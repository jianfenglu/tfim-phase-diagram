module
public import TFIMCKG.DisorderedObservationRelocation
public import TFIMCKG.DisorderedSeamTransferReadout
/-! Physical split of the relocated exterior block. The only
geometric premise is literal absence of a bond from the observation
region to the perturbation region: every touched bond lies in U. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator Kronecker

private theorem disorderedObservation_scalar_exp {B : Type*} [Fintype B] [DecidableEq B]
    (D : Matrix B B ℂ) (r t : ℝ) :
    exp (t • ((r:ℂ) • (1 : Matrix B B ℂ)+D)) =
      ((Real.exp (t*r):ℝ):ℂ) • exp (t • D) := by
  have hsm : t • ((r:ℂ) • (1 : Matrix B B ℂ)) = ((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ) := by
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  have hComm : Commute (((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ)) (t • D) := by
    rw [←Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  rw [smul_add,hsm,Matrix.exp_add_of_commute _ _ hComm]
  have he : exp (((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ)) =
      ((Real.exp (t*r):ℝ):ℂ) • (1 : Matrix B B ℂ) := by
    let +nondep : NormedAlgebra ℚ (Matrix B B ℂ) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=Matrix B B ℂ) ((t*r:ℝ):ℂ)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at h
    refine h.symm.trans ?_
    rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  rw [he,Matrix.smul_mul,one_mul]

variable {L : ℕ}

def disorderedObservationSites (U : Finset (Site L)) (P : Finset U) : Finset (Site L) :=
  (Pᶜ).image Subtype.val

def disorderedObservationEnergy (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K : ℝ) (w : SpinConfig P) (a : SpinConfig (SpinOutside P)) : ℝ :=
  disorderedInteriorWeight b U (disorderedObservationSites U P) K ((spinRegisterSplit P).symm (w,a))

def disorderedObservationOuterTransfer (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g t : ℝ) (V : SpinCutMatrix (SpinOutside U)) (w : SpinConfig P) :
    SpinCutMatrix (SpinOutside U) :=
  exp (t • disorderedExteriorBlock b U (disorderedObservationSites U P) K g V
    ((spinRegisterSplit P).symm (w,fun _=>false)))

theorem disorderedObservationPhysical_split (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (K g t : ℝ) (V : SpinCutMatrix (SpinOutside U)) (w : SpinConfig P) :
    disorderedObservationExteriorTransfer P
      (fun a=>exp (t • disorderedMeshDiagonal b U K g V a))
      (exp (t • disorderedMeshFlip (SpinOutside P) g)) w =
      disorderedPhysicalObservationTransfer g t (disorderedObservationEnergy b U P K w) ⊗ₖ
        disorderedObservationOuterTransfer b U P K g t V w := by
  ext x y
  rcases x with ⟨a,v⟩
  rcases y with ⟨a',v'⟩
  rw [disorderedObservationExteriorTransfer_entry,Matrix.kronecker_apply]
  have hExt :
      disorderedExteriorBlock b U (disorderedObservationSites U P) K g V
        ((spinRegisterSplit P).symm (w,a)) =
      disorderedExteriorBlock b U (disorderedObservationSites U P) K g V
        ((spinRegisterSplit P).symm (w,fun _=>false)) := by
    apply disorderedExteriorBlock_eq_of_agree_off
    intro z hz
    have hp : z∈P := by
      by_contra h
      exact hz (Finset.mem_image.mpr ⟨z,by simpa using h,rfl⟩)
    have hApply (c : SpinConfig (SpinOutside P)) : (spinRegisterSplit P).symm (w,c) z=w ⟨z,hp⟩ :=
      congrArg (fun p : SpinConfig P × SpinConfig (SpinOutside P)=>p.1 ⟨z,hp⟩)
        ((spinRegisterSplit P).apply_symm_apply (w,c))
    rw [hApply,hApply]
  rw [disorderedPhysical_diagonal_split b U _ hSep K g V,disorderedObservation_scalar_exp,hExt]
  unfold disorderedPhysicalObservationTransfer disorderedObservationOuterTransfer disorderedObservationEnergy
  rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  ring

theorem disorderedObservationEnergy_abs (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K : ℝ) (hK : 0≤K) (w : SpinConfig P) (a : SpinConfig (SpinOutside P)) :
    |disorderedObservationEnergy b U P K w a|≤
      K*((disorderedTouchedBonds b (disorderedObservationSites U P)).card:ℝ) := by
  unfold disorderedObservationEnergy disorderedInteriorWeight
  rw [abs_mul,abs_of_nonneg hK]
  apply mul_le_mul_of_nonneg_left _ hK
  refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
  have h (z : Bool) : |spin z|=1 := by cases z <;> norm_num [spin]
  simp [Finset.abs_prod,h,nsmul_eq_mul]

theorem disorderedObservationEnergy_agrees_collar (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (D : Finset P) (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (hD : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),∀ y : P,y.1.1∈e → y∈D)
    (K : ℝ) (w w' : SpinConfig P) (a : SpinConfig (SpinOutside P))
    (h : ∀ z∈D,w z=w' z) :
    disorderedObservationEnergy b U P K w a=disorderedObservationEnergy b U P K w' a := by
  unfold disorderedObservationEnergy disorderedInteriorWeight
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro z hz
  congr 1
  let x : U := ⟨z,hSep e he hz⟩
  have hOuter (s : SpinConfig U) :
      (disorderedMeshRegister U).symm ((fun _=>false),s) z=s x :=
    congrArg (fun p : SpinConfig (SpinOutside U)×SpinConfig U=>p.2 x)
      ((disorderedMeshRegister U).apply_symm_apply ((fun _=>false),s))
  rw [hOuter,hOuter]
  by_cases hx : x∈P
  · have hs (u : SpinConfig P) : (spinRegisterSplit P).symm (u,a) x=u ⟨x,hx⟩ :=
      congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>p.1 ⟨x,hx⟩)
        ((spinRegisterSplit P).apply_symm_apply (u,a))
    rw [hs,hs]
    exact h ⟨x,hx⟩ (hD e he ⟨x,hx⟩ hz)
  · have hs (u : SpinConfig P) : (spinRegisterSplit P).symm (u,a) x=a ⟨x,hx⟩ :=
      congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>p.2 ⟨x,hx⟩)
        ((spinRegisterSplit P).apply_symm_apply (u,a))
    rw [hs,hs]

end TFIMCKG
