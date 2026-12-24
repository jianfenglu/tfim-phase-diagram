module
public import TFIMCKG.CriticalTFIMDarkUniformInfluence
public import TFIMCKG.CriticalDissipativeCenterDuhamel
public import TFIMCKG.CriticalDissipativeTFIMRadiusMass

/-! A real observable comparison for arbitrary center sets. Its error
is exponential in the minimum distance of the omitted centers from
the input observable, uniformly over square sizes and boundaries. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator CStarAlgebra

set_option maxHeartbeats 2000000 in
theorem criticalTFIMDarkCenterObservable_uniform (K g : ℝ) :
    ∃ C κ a : ℝ,0≤C ∧ 0≤κ ∧ 0<a ∧ ∀ (L : ℕ) (b : Boundary)
      (S : Finset (Site L)) (y : Site L) (R : ℝ)
      (hS : ∀ z∉S,R≤((tfimCutGraph L b).dist z y:ℝ))
      (A : TFIMCellOp L) (hA : exteriorDoubledLocalCLM ({y}:Set (Site L)) A)
      (t : ℝ) (ht : 0≤t),
      ‖criticalDissipativeEndExp (t•criticalTFIMCenterAuxGen L b K g Finset.univ) A-
        criticalDissipativeEndExp (t•criticalTFIMCenterAuxGen L b K g S) A‖≤
        t*(C*‖A‖*Real.exp (κ*t-a*R)) := by
  obtain ⟨μ,κ,hμ,hκ,hProp⟩ := criticalTFIMDarkUniformInfluence K g
  obtain ⟨C,a,hC,ha,hErr⟩ := criticalTFIMDarkCutShell_error K g
  let m := min μ (a/2)
  have hm : 0<m := lt_min hμ (by linarith)
  have hma : m<a := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨U,hU,hRad⟩ := criticalTFIMRadiusShellMass_uniform C a m hC hma
  obtain ⟨V,hV,hTail⟩ := criticalTFIMCenterTail_uniform m hm
  refine ⟨2*U*V,κ,m/2,by positivity,hκ,by linarith,?_⟩
  intro L b S y R hS A hA t ht
  let ν (_ : Site L) := criticalGaussianPauliClockMeasure
  let N := exteriorLRBallSaturation (L:=L) b
  let J := criticalTFIMDarkCutMatrixFamily L b K g
  let Z (l : Site L×Fin N) := spinLightConeBall b l.1 (l.2.val+1)
  let Δ := criticalPhysicalShell ν J N
  let O : Finset (Site L×Fin N) := Sᶜ ×ˢ Finset.univ
  let D := criticalTFIMCenterAuxGen L b K g S
  let G := criticalTFIMCenterAuxGen L b K g Finset.univ
  let d (z : Site L) := ((tfimCutGraph L b).dist z y:ℝ)
  let B (j : Site L×Fin N) := (2*‖A‖)*criticalDissipativeWeight d m (Z j)
  have hSat (c : Site L) : criticalPhysicalCutGen ν J c N=
      criticalAuxDarkIntegralGenerator criticalGaussianPauliClockMeasure
        (fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g c p.1 p.2.1 p.2.2) := by
    unfold criticalPhysicalCutGen criticalAuxDarkIntegralGenerator
    apply integral_congr_ae
    exact ae_of_all _ fun p=>congrArg criticalAuxDarkJump
      (criticalTFIMDarkCutMatrixFamily_saturated L b K g c N le_rfl p)
  have hContract (u : ℝ) (hu : 0≤u) : ‖criticalDissipativeEndExp (u•G)‖≤1 := by
    change ‖criticalDissipativeEndExp (u•∑ x,criticalAuxDarkIntegralGenerator
      criticalGaussianPauliClockMeasure
      (fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g x p.1 p.2.1 p.2.2))‖≤_
    simp_rw [←hSat]
    exact criticalDissipativePairedSumIntegralExp_norm_le_one Finset.univ ν
      (fun x=>J x N)
      (fun x=>(criticalTFIMDarkCutMatrixFamily_integrable L b K g x N).1)
      (fun x=>(criticalTFIMDarkCutMatrixFamily_integrable L b K g x N).2.1)
      (fun x=>(criticalTFIMDarkCutMatrixFamily_integrable L b K g x N).2.2) u hu
  have hShell (c : Site L) : (∑ r : Fin N,Δ (c,r))=criticalPhysicalCutGen ν J c N := by
    let f (r : ℕ) := criticalPhysicalCutGen ν J c (r+1)-criticalPhysicalCutGen ν J c r
    have he (k : ℕ) : (∑ r∈Finset.range k,f r)=
        criticalPhysicalCutGen ν J c k-criticalPhysicalCutGen ν J c 0 := by
      induction k with
      | zero => rw [Finset.range_zero,Finset.sum_empty]; abel
      | succ k hk => rw [Finset.sum_range_succ,hk]; dsimp [f]; abel
    change (∑ r : Fin N,f r.val)=_
    rw [Fin.sum_univ_eq_sum_range f N,he,criticalPhysicalCutGen_zero ν J
      (criticalTFIMDarkCutMatrixFamily_zero L b K g)]
    abel
  have hSplit : D-G=-(∑ j∈O,Δ j) := by
    unfold O
    rw [Finset.sum_product]
    simp_rw [hShell,hSat]
    let F (c : Site L) :=
      criticalAuxDarkIntegralGenerator criticalGaussianPauliClockMeasure
        (fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g c p.1 p.2.1 p.2.2)
    have hg : (∑ c∈Sᶜ,F c)+(∑ c∈S,F c)=∑ c,F c := by
      have hd : Disjoint Sᶜ S := Finset.disjoint_left.mpr fun x ha hb =>
        (Finset.mem_compl.mp ha) hb
      have hu : Sᶜ ∪ S = Finset.univ := by rw [Finset.union_comm,Finset.union_compl]
      rw [←Finset.sum_union hd,hu]
    change (∑ c∈S,F c)-(∑ c,F c)=-(∑ c∈Sᶜ,F c)
    rw [←hg]
    abel
  have hFac (j : Site L×Fin N) (_ : j∈O) :
      Δ j*criticalPauliPairedInfluence (Z j)=Δ j :=
    criticalPhysicalShell_factor ν J N j (Z j)
      (fun k=>(criticalTFIMDarkCutMatrixFamily_integrable L b K g j.1 k).1)
      (ae_of_all _ fun p k hk=>criticalTFIMDarkCutMatrixFamily_support L b K g j.1 j.2.val k
        (by simp only [Finset.mem_insert,Finset.mem_singleton] at hk; omega) p)
  have hp (j : Site L×Fin N) (_ : j∈O) (u : ℝ) (hu : 0≤u) :
      ‖criticalPauliPairedInfluence (Z j) (criticalDissipativeEndExp (u•D) A)‖≤
        B j*Real.exp (κ*u) := by
    have hne : (Z j).Nonempty :=
      ⟨j.1,mem_spinLightConeBall_center b j.1 (Nat.succ_pos _)⟩
    apply (hProp L b S (Z j) hne y A hA u hu).trans
    have hw := criticalDissipativeWeight_antitone d (fun z=>by dsimp [d]; positivity)
      (Z j) (min_le_left μ (a/2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (Real.exp_nonneg _)
  have hSum : (∑ j∈O,‖Δ j‖*B j)≤(2*U*V)*‖A‖*Real.exp (-(m/2)*R) := by
    unfold O
    rw [Finset.sum_product]
    have hloc (z : Site L) :
        (∑ r : Fin N,‖Δ (z,r)‖*B (z,r))≤(2*‖A‖)*U*Real.exp (-m*d z) := by
      calc
        _ ≤ ∑ r : Fin N,(2*‖A‖)*
            ((C*Real.exp (-a*(r.val:ℝ)))*((2*(r.val:ℝ)+3)^2)*Real.exp (m*((r.val:ℝ)+1)))*
              Real.exp (-m*d z) := by
          apply Finset.sum_le_sum
          intro r _
          have hd : ‖Δ (z,r)‖≤C*Real.exp (-a*(r.val:ℝ)) := hErr L b z r.val
          have hw := criticalTFIMBallWeight_center_le b z y r.val m hm.le
          change ‖Δ (z,r)‖*((2*‖A‖)*criticalDissipativeWeight d m (Z (z,r)))≤_
          have hne : (Z (z,r)).Nonempty :=
            ⟨z,mem_spinLightConeBall_center b z (Nat.succ_pos _)⟩
          have hpos := mul_nonneg (by positivity : 0≤2*‖A‖)
            (criticalDissipativeWeight_pos d m (Z (z,r)) hne).le
          have hT := mul_le_mul hd (mul_le_mul_of_nonneg_left hw (by positivity))
            hpos (by positivity)
          exact hT.trans_eq (by dsimp [d]; ring)
        _ = (2*‖A‖)*(∑ r : Fin N,(C*Real.exp (-a*(r.val:ℝ)))*((2*(r.val:ℝ)+3)^2)*
            Real.exp (m*((r.val:ℝ)+1)))*Real.exp (-m*d z) := by
          rw [Finset.mul_sum,Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRad N) (by positivity)) (by positivity)
    calc
      _ ≤ ∑ z∈Sᶜ,(2*‖A‖)*U*Real.exp (-m*d z) := Finset.sum_le_sum fun z _=>hloc z
      _ = ((2*‖A‖)*U)*(∑ z∈Sᶜ,Real.exp (-m*d z)) := by rw [Finset.mul_sum]
      _ ≤ ((2*‖A‖)*U)*(V*Real.exp (-m/2*R)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hTail L b y R Sᶜ (fun z hz=>hS z (Finset.mem_compl.mp hz))
      _ = _ := by rw [neg_div]; ring
  have hB := criticalDissipativeCenterDuhamel_shells
    (E:=CriticalPairedOp (Site L)) D G A O Δ (fun j=>criticalPauliPairedInfluence (Z j))
    B t κ ht hκ hContract hSplit hFac hp
  exact hB.trans (by
    calc
      _ ≤ t*(((2*U*V)*‖A‖*Real.exp (-(m/2)*R))*Real.exp (κ*t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSum (Real.exp_nonneg _)) ht
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring)

end TFIMCKG
