module
public import TFIMCKG.ExteriorTiltedCubicMesh

/-! Specialize published common-clock/locality estimates to the exact
finite manuscript cubic path and its bounded physical source copies.
This is the only sampler used in the final tilted-defect assembly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_cubic_path_param_bound (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    max |disorderedManuscriptK K u| |disorderedManuscriptG g u|≤max K g := by
  have h1 := disorderedCubicPositive_range (2*u-1) (by linarith only [hu.2])
  have h2 := disorderedCubicPositive_range (1-2*u) (by linarith only [hu.1])
  unfold disorderedManuscriptK disorderedManuscriptG
  rw [abs_of_nonneg (mul_nonneg hK h1.1),abs_of_nonneg (mul_nonneg hg (sub_nonneg.mpr h2.2))]
  exact max_le ((mul_le_of_le_one_right hK h1.2).trans (le_max_left ..))
    ((mul_le_of_le_one_right hg (by linarith only [h2.1])).trans (le_max_right ..))

set_option maxHeartbeats 2500000 in
theorem exterior_tilted_cubic_transport_path
    (K g k C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hk : 0≤k) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hHeat : ∀u∈Icc (0:ℝ) 1,
      exteriorThermalHeatRate (disorderedManuscriptK K u) (disorderedManuscriptG g u)≤k) :
    ∃ m : ℕ,0<m ∧ 3*K≤(m:ℝ) ∧ 3*g≤(m:ℝ) ∧
    ∃ B a CL α TxM cₜ Aₜ : ℝ,0≤B ∧ 0<a ∧ 0≤CL ∧ 0<α ∧ 0≤TxM ∧ 0<cₜ ∧ 0≤Aₜ ∧
    ∀ (L : ℕ) (b : Boundary),
      let Kp := disorderedManuscriptK K
      let gp := disorderedManuscriptG g
      let Q u := hamiltonian L b (Kp u) (gp u)
      let hQ u := hamiltonian_isHermitian L b (Kp u) (gp u)
      let X := disorderedManuscriptSource (N:=L) (b:=b) K g m
      let Tx := exteriorTiltCubicTx (L:=L) (b:=b) K g k 2 m
      let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
      (∀q u,u∈Icc (0:ℝ) 1 → exteriorTiltAtPhysicalLPPL b (Kp u) (gp u)
        (disorderedManuscriptSourceAnchor m q) 2 (X q u) B a) ∧
      (∀q,ContinuousOn (Tx q) (Icc (0:ℝ) 1)) ∧
      (∀q u,u∈Icc (0:ℝ) 1 → ‖Tx q u‖≤TxM) ∧
      ∃ U : ℝ→ExteriorLROp (Site L),U 0=1 ∧
        (∀u∈Icc (0:ℝ) 1,HasDerivWithinAt U ((∑q,Tx q u)*U u) (Icc (0:ℝ) 1) u ∧
          star (U u)*U u=1 ∧ U u*star (U u)=1 ∧ U u (Ω 0)=Ω u) ∧
        exteriorLRBothOrientations L b U CL α ∧
        ∀ (i : Site L) (q : DisorderedManuscriptSourceLabel L b m) (u : ℝ),u∈Icc (0:ℝ) 1 →
          ‖exteriorTiltCLMComm (Tx q u) (U u*exteriorTiltVacuumComplement i*star (U u))‖≤
          Aₜ*Real.exp (-cₜ*Real.sqrt (Real.sqrt
            ((tfimCutGraph L b).dist i (disorderedManuscriptSourceAnchor m q):ℝ))) := by
  let M := max K g
  have hM : 0≤M := hK.trans (le_max_left ..)
  let hr : 0<(2:ℕ) := by decide
  obtain ⟨m,hm,hmK,hmg⟩ := disorderedManuscriptSource_copy_choice K g
  obtain ⟨B,a,hB,ha,hLPPL⟩ := disorderedManuscriptPathLPPL hK hg hC hξ hBG hDSS 2 hr
  obtain ⟨CL,α,hCL,hα,hFlow⟩ := exterior_tfim_gibbs_flow_locality (5*m) 2 hr M k B a hM hk hB ha
  obtain ⟨T,c,D,hT,hc,hD,hCut⟩ := exterior_tfim_transport_stretched_cut M k B a hM hk hB ha 2 hr
  let c' := c/Real.sqrt (Real.sqrt D)
  have hd : 0<D := lt_of_lt_of_le (by norm_num) hD
  have hc' : 0<c' := by unfold c'; positivity
  let β := min α c'/Real.sqrt (Real.sqrt 4)
  let A := 2*(T+2*T*CL)*Real.exp β
  refine ⟨m,hm,hmK,hmg,B,a,CL,α,T,β,A,hB,ha,hCL,hα,hT.le,by unfold β; positivity,
    by unfold A; positivity,?_⟩
  intro L b Kp gp Q hQ X Tx Ω
  let idx := disorderedManuscriptSourceAnchor (N:=L) (b:=b) m
  have hXh : ∀q u,u∈Icc (0:ℝ) 1 → (X q u).IsHermitian :=
    fun q u _=>disorderedManuscriptSource_hermitian K g m q u
  have hXs : ∀q u,u∈Icc (0:ℝ) 1 → X q u∈spinCutAlgebra (spinLightConeBall b (idx q) 2:Set (Site L)) :=
    fun q u _=>disorderedManuscriptSource_support K g m q u
  have hXn : ∀q u,u∈Icc (0:ℝ) 1 → ‖X q u‖≤1 :=
    disorderedManuscriptSource_norm K g hK hg.le m hm hmK hmg
  have hXc : ∀q,ContinuousOn (X q) (Icc (0:ℝ) 1) :=
    fun q=>(disorderedManuscriptSource_continuous K g m q).continuousOn
  have hDc (u : ℝ) (_ : u∈Icc (0:ℝ) 1) : HasDerivAt Q (∑q,X q u) u :=
    disorderedManuscriptSource_derivative K g m hm u
  have hKp : ContinuousOn Kp (Icc (0:ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun u=>(disorderedManuscriptK_deriv K u).continuousAt).continuousOn
  have hgp : ContinuousOn gp (Icc (0:ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun u=>(disorderedManuscriptG_deriv g u).continuousAt).continuousOn
  have hPar (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : max |Kp u| |gp u|≤M :=
    exterior_tilt_cubic_path_param_bound K g hK hg.le u hu
  have hLP := hLPPL L b idx X hXs hXn
  have hMlt : ∀v,(Finset.univ.filter fun q=>idx q=v).card≤5*m :=
    disorderedManuscriptSource_siteCount m
  obtain ⟨hTx,_,_,_⟩ := exterior_tfim_common_clock_path L b Kp gp idx 2 hr k B a hB ha
    X hXh hXs hXn hXc hHeat hDc hLP
  obtain ⟨U,hU0,hU,hLR⟩ := hFlow L b Kp gp idx X hMlt hKp hgp hXc hXh hXs hXn
    hPar hHeat hDc hLP
  let P q u ℓ := exteriorPhysicalQuarticCutApprox L b (Kp u) (gp u) k (idx q) 2 hr D
    ((show (1:ℝ)≤2 by norm_num).trans hD) ℓ (X q u)
  have hV q u : P q u 0=0 :=
    exterior_lr_physical_quartic_cut_zero L b (Kp u) (gp u) k (idx q) 2 hr D
      ((show (1:ℝ)≤2 by norm_num).trans hD) (X q u)
  have hCLM (q : DisorderedManuscriptSourceLabel L b m) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (ℓ : ℕ) :
      exteriorDoubledLocalCLM (spinLightConeBall b (idx q) ℓ:Set (Site L)) (P q u ℓ) ∧
      ‖Tx q u-P q u ℓ‖≤T*Real.exp (-c'*Real.sqrt (Real.sqrt (ℓ:ℝ))) := by
    have h := hCut (Kp u) (gp u) (hPar u hu) (hHeat u hu) L b (idx q)
      (X q u) (hXh q u hu) (hXs q u hu) (hXn q u hu) ℓ (hLP u hu q)
    refine ⟨h.1,h.2.trans_eq ?_⟩
    have he : (-c)*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))=-c'*Real.sqrt (Real.sqrt (ℓ:ℝ)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _)]
      unfold c'
      ring
    rw [he]
  refine ⟨fun q u hu=>hLP u hu q,hTx,?_,U,hU0,hU,hLR,?_⟩
  · intro q u hu
    have h := (hCLM q u hu 0).2
    simpa [hV q u] using h
  · intro i q u hu
    exact exterior_tilted_transport_distance_commutator b i (idx q) U (Tx q u) (P q u)
      (hV q u) CL α T c' u hCL hα hT.le hc' hLR hu (hU u hu).2.1
      (fun ℓ=>(hCLM q u hu ℓ).1) (fun ℓ=>(hCLM q u hu ℓ).2)

end TFIMCKG
