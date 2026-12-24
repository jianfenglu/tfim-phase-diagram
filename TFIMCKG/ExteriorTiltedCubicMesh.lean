module
public import TFIMCKG.ExteriorTiltedCubicFarActive

/-! Exact manuscript cubic path into the already-verified physical
mesh, with actual original labels, true finite source copies and a
physical exterior-field witness at every junction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

def exteriorTiltCubicTx {L : ℕ} {b : Boundary} (K g k : ℝ) (r₀ m : ℕ)
    (q : DisorderedManuscriptSourceLabel L b m) (u : ℝ) : ExteriorLROp (Site L) :=
  exteriorTiltPhysicalTx b (disorderedManuscriptK K u) (disorderedManuscriptG g u) k
    (disorderedManuscriptSourceAnchor m q) r₀ (disorderedManuscriptSource K g m q u)

def exteriorTiltCubicGroupedTx {L : ℕ} {b : Boundary} (K g k : ℝ) (r₀ m : ℕ)
    (j : CutTermLabel L b) (u : ℝ) : ExteriorLROp (Site L) :=
  ∑ q : Fin m,exteriorTiltCubicTx K g k r₀ m (j,q) u

def exteriorTiltPhysicalAnchor {L : ℕ} {b : Boundary} (j : CutTermLabel L b) : Site L :=
  (cutTermSupport_nonempty j).choose

theorem exterior_tilt_physical_anchor_card {L : ℕ} (b : Boundary) (v : Site L) :
    ((Finset.univ : Finset (CutTermLabel L b)).filter (fun j=>exteriorTiltPhysicalAnchor j=v)).card≤5 := by
  apply (Finset.card_le_card ?_).trans (card_cutTermLabel_incident b v)
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [←he]
  exact (cutTermSupport_nonempty j).choose_spec

theorem exterior_tilt_cubic_tx_star {L : ℕ} {b : Boundary} (K g k : ℝ) (r₀ m : ℕ)
    (q : DisorderedManuscriptSourceLabel L b m) (u : ℝ) :
    star (exteriorTiltCubicTx K g k r₀ m q u)=-(exteriorTiltCubicTx K g k r₀ m q u) := by
  unfold exteriorTiltCubicTx exteriorTiltPhysicalTx
  dsimp only
  apply exterior_transport_series_skew
  · apply exterior_normalized_source_selfadjoint
    unfold disorderedManuscriptSource
    exact cutTerm_isHermitian _ _ _
  · intro j
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (exteriorDoubledHeatEuclidean_symmetric _ _ (fun q=>pauliProposals_isHermitian L _)
        (fun q=>norm_pauliProposals_spectral_le ..) _)

theorem exterior_tilt_cubic_grouped_star {L : ℕ} {b : Boundary} (K g k : ℝ) (r₀ m : ℕ)
    (j : CutTermLabel L b) (u : ℝ)
    (h : ∀q : Fin m,star (exteriorTiltCubicTx K g k r₀ m (j,q) u)=
      -(exteriorTiltCubicTx K g k r₀ m (j,q) u)) :
    star (exteriorTiltCubicGroupedTx K g k r₀ m j u)=-(exteriorTiltCubicGroupedTx K g k r₀ m j u) := by
  unfold exteriorTiltCubicGroupedTx
  calc
    _ = ∑q : Fin m,star (exteriorTiltCubicTx K g k r₀ m (j,q) u) :=
      star_sum (R:=ExteriorLROp (Site L)) _ _
    _ = ∑q : Fin m,-(exteriorTiltCubicTx K g k r₀ m (j,q) u) :=
      Finset.sum_congr rfl fun q _=>h q
    _ = _ := Finset.sum_neg_distrib fun _=>_

theorem exterior_tilt_cubic_grouped_comm {L : ℕ} {b : Boundary} (K g k : ℝ) (r₀ m : ℕ)
    (j : CutTermLabel L b) (u : ℝ) (D : ExteriorLROp (Site L)) (a : ℝ)
    (h : ∀q : Fin m,‖exteriorTiltCLMComm (exteriorTiltCubicTx K g k r₀ m (j,q) u) D‖≤a) :
    ‖exteriorTiltCLMComm (exteriorTiltCubicGroupedTx K g k r₀ m j u) D‖≤(m:ℝ)*a := by
  unfold exteriorTiltCubicGroupedTx exteriorTiltCLMComm at *
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun q _=>h q)).trans_eq (by simp [nsmul_eq_mul]))

/-- Chosen before any lattice, radius, time or exterior field. -/
def exteriorTiltCubicTailConstant (a : ℝ) (ha : 0<a) : ℝ :=
  5*(exterior_tilt_inactive_shell_tail a ha).choose

theorem exterior_tilt_cubic_tail_constant_nonneg (a : ℝ) (ha : 0<a) :
    0≤exteriorTiltCubicTailConstant a ha := by
  unfold exteriorTiltCubicTailConstant
  exact mul_nonneg (by norm_num) (exterior_tilt_inactive_shell_tail a ha).choose_spec.1

set_option maxHeartbeats 2600000 in
theorem exterior_tilted_cubic_physical_mesh
    {L : ℕ} (b : Boundary) (i : Site L) (R ℓ r₀ m : ℕ) (hm : 0<m) (hR : 16*(ℓ+1)≤R)
    (K g k τ A E N : ℝ) (hτ : τ∈Icc (0:ℝ) 1) (hA : 0≤A) (hE : 0≤E) (hN : 0≤N)
    (U : ℝ→ExteriorLROp (Site L)) (hU₀ : U 0=1)
    (hUC : ∀u∈Icc (0:ℝ) 1,
      HasDerivWithinAt U ((∑q : DisorderedManuscriptSourceLabel L b m,
        exteriorTiltCubicTx K g k r₀ m q u)*U u) (Icc (0:ℝ) 1) u)
    (hTc : ∀q : DisorderedManuscriptSourceLabel L b m,ContinuousOn
      (exteriorTiltCubicTx K g k r₀ m q) (Icc (0:ℝ) 1))
    (cₜ Aₜ : ℝ) (hcₜ : 0<cₜ) (hAₜ : 0≤Aₜ)
    (hComm : ∀j : CutTermLabel L b,∀q : Fin m,∀u∈Icc (0:ℝ) 1,
      ‖exteriorTiltCLMComm (exteriorTiltCubicTx K g k r₀ m (j,q) u)
        (U u*exteriorTiltVacuumComplement i*star (U u))‖≤
        Aₜ*Real.exp (-cₜ*Real.sqrt (Real.sqrt ((tfimCutGraph L b).dist i (exteriorTiltPhysicalAnchor j):ℝ)))) :
    let W := 2*(ℓ+1)
    let n := exteriorTiltSlabCount R W
    let h := τ/(n:ℝ)
    let rad := exteriorTiltSlabRadius R W
    let B u := U u*exteriorTiltVacuumComplement i*star (U u)
    (∀ ρ : ℕ, R≤2*ρ → ρ≤R → ∀ t s : ℝ, t∈Icc (0:ℝ) 1 → s∈Icc (0:ℝ) 1 → s=t+h →
      ∀ F : ExteriorTiltPhysicalField b i (ρ+W),
      let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
      let C := exteriorTiltBoundaryLabels b i ρ ℓ
      let Q := exteriorTiltTrimHamiltonian J
        (exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g)) F.val s
      let hQ u := exterior_tilt_trim_hermitian J
        (exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g)) F.val s u
        F.property.1 (fun j v=>cutTerm_isHermitian (disorderedManuscriptK K v) (disorderedManuscriptG g v) j)
      let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
      ∀u∈Icc t s,∀j∈J,∀q : Fin m,
        ‖B u ((exteriorNormalizedGibbsSource (hQ u) (disorderedManuscriptSource K g m (j,q) u) -
            exteriorTiltCubicTx K g k r₀ m (j,q) u) (Ω u))‖≤
          (A+(if j∈C then E else 0))*‖B u (Ω u)‖+N) →
    let Cₜ := exteriorTiltCubicTailConstant cₜ hcₜ
    ∀F : ExteriorTiltPhysicalField b i R,
        ‖B τ (gaussianVectorizeEquiv _ (gibbsSqrt
          (hamiltonian L b (disorderedManuscriptK K τ) (disorderedManuscriptG g τ)+F.val)
          ((hamiltonian_isHermitian L b (disorderedManuscriptK K τ) (disorderedManuscriptG g τ)).add F.property.1)))‖≤
        (τ*(Cₜ*(m:ℝ)*Aₜ*Real.exp (-(cₜ/2)*Real.sqrt (Real.sqrt ((R/2:ℕ):ℝ)))+
          (m:ℝ)*20*(R:ℝ)*((R:ℝ)+1)*N))*
          Real.exp (τ*((m:ℝ)*(20*(R:ℝ)*((R:ℝ)+1)*A+
            20*((ℓ:ℝ)+1)*((R:ℝ)+1)*E))) := by
  intro W n h rad B hActive Cₜ
  let c := (exterior_tilt_inactive_shell_tail cₜ hcₜ).choose
  have hc : 0≤c := (exterior_tilt_inactive_shell_tail cₜ hcₜ).choose_spec.1
  have hTail := @(exterior_tilt_inactive_shell_tail cₜ hcₜ).choose_spec.2
  let far := Cₜ*(m:ℝ)*Aₜ*Real.exp (-(cₜ/2)*Real.sqrt (Real.sqrt ((R/2:ℕ):ℝ)))
  let a := (m:ℝ)*(20*(R:ℝ)*((R:ℝ)+1)*A+20*((ℓ:ℝ)+1)*((R:ℝ)+1)*E)
  let e := far+(m:ℝ)*20*(R:ℝ)*((R:ℝ)+1)*N
  have ha : 0≤a := by unfold a; positivity
  have hCt : 0≤Cₜ := exterior_tilt_cubic_tail_constant_nonneg cₜ hcₜ
  have hfar₀ : 0≤far := by unfold far; positivity
  have he : 0≤e := by unfold e; positivity
  have hW : 0<W := by unfold W; omega
  have hRw : 4*W≤R := by unfold W; omega
  let Kp := disorderedManuscriptK K
  let gp := disorderedManuscriptG g
  let T := exteriorTiltCubicGroupedTx (L:=L) (b:=b) K g k r₀ m
  let X (j : CutTermLabel L b) (u : ℝ) := cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j
  have hKp : Kp 0=0 := by norm_num [Kp,disorderedManuscriptK,disorderedCubicPositive]
  have hgp : gp 0=0 := by norm_num [gp,disorderedManuscriptG,disorderedCubicPositive,disorderedCubic]
  obtain ⟨hRad₀,_,hRad⟩ := exterior_tilt_mesh_radius R W hW
  obtain ⟨_,hh,hTime,_⟩ := exterior_tilt_mesh_time R W hW hRw τ hτ.1
  change (n:ℝ)*h=τ at hTime
  apply exterior_tilted_physical_mesh b i R W hW hRw Kp gp U hKp hgp hU₀ τ a e hτ.1 ha he
  intro l hl F
  let ρ := rad l
  let t := (l:ℝ)*h
  let s := t+h
  have hs : s=t+h := rfl
  have htime_s : ((l+1:ℕ):ℝ)*h=s := by unfold s t; push_cast; ring
  have hti : t∈Icc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity,?_⟩
    have hh' : (l:ℝ)≤n := by exact_mod_cast hl.le
    exact ((mul_le_mul_of_nonneg_right hh' hh).trans_eq hTime).trans hτ.2
  have hsi : s∈Icc (0:ℝ) 1 := by
    refine ⟨by unfold s; positivity,?_⟩
    have hh' : ((l+1:ℕ):ℝ)≤n := by exact_mod_cast Nat.succ_le_iff.mpr hl
    rw [←htime_s]
    exact ((mul_le_mul_of_nonneg_right hh' hh).trans_eq hTime).trans hτ.2
  have hts : Icc t (t+h)⊆Icc (0:ℝ) 1 := by
    rw [←hs]
    intro u hu
    exact ⟨hti.1.trans hu.1,hu.2.trans hsi.2⟩
  have hr₀ : R≤2*ρ := by unfold ρ; change R≤2*rad 0 at hRad₀; unfold rad exteriorTiltSlabRadius at *; omega
  have hr₁ : ρ≤R := by
    have hd := (hRad l hl).2
    have he := (hRad l hl).1
    change rad (l+1)≤R at hd
    change rad (l+1)=ρ+W at he
    omega
  have hEnd : rad (l+1)=ρ+W := (hRad l hl).1
  have hwρ : ℓ+1≤ρ := by omega
  let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
  let C := exteriorTiltBoundaryLabels b i ρ ℓ
  have hCJ : C⊆J := by unfold C exteriorTiltBoundaryLabels; exact Finset.filter_subset _ _
  let Q := exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F.val s
  let hQ u := exterior_tilt_trim_hermitian J (exteriorTiltPhysicalTerm Kp gp) F.val s u F.property.1
    (fun j v=>cutTerm_isHermitian (Kp v) (gp v) j)
  let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
  let z u := B u (Ω u)
  let G : ExteriorTiltPhysicalField b i (ρ+W) := ⟨F.val,F.property.1,by simpa only [←hEnd] using F.property.2⟩
  have hActs := hActive ρ hr₀ hr₁ t s hti hsi hs G
  have hAct (u : ℝ) (hu : u∈Icc t (t+h)) (j : CutTermLabel L b) (hj : j∈J) :
      ‖B u ((exteriorNormalizedGibbsSource (hQ u) (X j u)-T j u) (Ω u))‖≤
        ((m:ℝ)*A+(if j∈C then (m:ℝ)*E else 0))*‖z u‖+(m:ℝ)*N := by
    have hu' : u∈Icc t s := by simpa only [hs] using hu
    have h := exterior_tilt_phys_residual_copies_bound (hQ u) K g m hm j u
      (exteriorTiltCubicTx K g k r₀ m) (B u) (Ω u) ((A+(if j∈C then E else 0))*‖z u‖+N)
      (fun q=>hActs u hu' j hj q)
    refine h.trans_eq ?_
    by_cases hjc : j∈C <;> simp only [hjc,ite_true,ite_false] <;> ring
  have hTc' (j : CutTermLabel L b) (_ : j∈J) : ContinuousOn (T j) (Icc t (t+h)) :=
    (continuousOn_finsetSum _ fun q _=>hTc (j,q)).mono hts
  have hTs' (j : CutTermLabel L b) (u : ℝ) : star (T j u)=-T j u :=
    exterior_tilt_cubic_grouped_star K g k r₀ m j u (fun q=>exterior_tilt_cubic_tx_star K g k r₀ m (j,q) u)
  have hOut (u : ℝ) (hu : u∈Icc t (t+h)) :
      ‖exteriorTiltCLMComm (∑j∈Finset.univ\J,T j u) (B u)‖≤far := by
    have hh := hTail L b i exteriorTiltPhysicalAnchor 5 (exterior_tilt_physical_anchor_card b)
      (Finset.univ\J) (R/2) (B u) (fun j=>T j u) ((m:ℝ)*Aₜ) (by positivity)
      (fun j hj=>(show R/2≤ρ by omega).trans (exterior_tilted_inactive_anchor_far i ρ j
        (exteriorTiltPhysicalAnchor j) (cutTermSupport_nonempty j).choose_spec (Finset.mem_sdiff.mp hj).2))
      (fun j _=>(exterior_tilt_cubic_grouped_comm K g k r₀ m j u (B u) _ (fun q=>hComm j q u (hts hu))).trans_eq (by ring))
    exact hh.trans_eq (by unfold far Cₜ exteriorTiltCubicTailConstant; ring)
  have hUd (u : ℝ) (hu : u∈Icc t (t+h)) :
      HasDerivWithinAt U ((∑j,T j u)*U u) (Icc t (t+h)) u := by
    have hb := (hUC u (hts hu)).mono hts
    rw [Fintype.sum_prod_type] at hb
    exact hb
  have hlit := exterior_tilted_literal_slab_step J C hCJ (exteriorTiltPhysicalTerm Kp gp) X F.val U T
    (exteriorTiltVacuumComplement i) t h ‖z t‖ ((m:ℝ)*A) ((m:ℝ)*E) ((m:ℝ)*N) far hh
    (by positivity) (by positivity) (by positivity) hfar₀ F.property.1
    (fun j u=>cutTerm_isHermitian (Kp u) (gp u) j)
    (fun j _ u _=>exterior_tilt_phys_label_deriv K g j u)
    hTc' hTs' hUd
  have hh₁ : ‖z (t+h)‖≤(‖z t‖+h*(far+(J.card:ℝ)*((m:ℝ)*N)))*
      Real.exp (h*((J.card:ℝ)*((m:ℝ)*A)+(C.card:ℝ)*((m:ℝ)*E))) := by
    simpa only [hs] using hlit le_rfl hOut hAct
  obtain ⟨_,hRate,hForce⟩ := exterior_tilted_planar_slab_rates i ρ ℓ hwρ
    ((m:ℝ)*A) ((m:ℝ)*E) ((m:ℝ)*N) far (by positivity) (by positivity) (by positivity)
  have hrR : (ρ:ℝ)≤R := by exact_mod_cast hr₁
  have hra : (J.card:ℝ)*((m:ℝ)*A)+(C.card:ℝ)*((m:ℝ)*E)≤a := by
    apply hRate.trans
    calc
      _ ≤ 20*(R:ℝ)*((R:ℝ)+1)*((m:ℝ)*A)+20*((ℓ:ℝ)+1)*((R:ℝ)+1)*((m:ℝ)*E) := by gcongr
      _ = _ := by unfold a; ring
  have hre : far+(J.card:ℝ)*((m:ℝ)*N)≤e := by
    apply hForce.trans
    calc
      _ ≤ far+20*(R:ℝ)*((R:ℝ)+1)*((m:ℝ)*N) := by gcongr
      _ = _ := by unfold e; ring
  have hend := hh₁.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hre hh))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hra hh)) (Real.exp_pos _).le (by positivity))
  let Z (stop u : ℝ) := B u (gaussianVectorizeEquiv _ (gibbsSqrt
    (exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F.val stop u)
    (exterior_tilt_trim_hermitian J (exteriorTiltPhysicalTerm Kp gp) F.val stop u F.property.1
      (fun j v=>cutTerm_isHermitian (Kp v) (gp v) j))))
  change ‖Z (((l+1:ℕ):ℝ)*h) (((l+1:ℕ):ℝ)*h)‖≤(‖Z (((l+1:ℕ):ℝ)*h) t‖+h*e)*Real.exp (h*a)
  rw [htime_s]
  exact hend

end TFIMCKG
