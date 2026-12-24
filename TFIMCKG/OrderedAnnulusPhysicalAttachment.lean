module
public import TFIMCKG.OrderedAnnulusFreshFrontier
public import TFIMCKG.OrderedAnnulusAttachmentColor

/-! The attachment failure bound with the actual cyclic geometric
footprints. Each trial may inspect a much smaller fresh support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKUniformTrial_lower_rate {E V : Type*} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset E) (P : (E → Bool) → Prop) {p q : ℝ}
    (h : p ≤ q) (hq : orderedFKUniformTrial s d J S P q) :
    orderedFKUniformTrial s d J S P p := by
  intro A hA
  have hM : 0 ≤ orderedFKEventMass s d J A := by
    unfold orderedFKEventMass
    exact Finset.sum_nonneg (fun a _ => by split <;> simp [fkFreeBondMarginal_nonneg s d J hJ a])
  exact (mul_le_mul_of_nonneg_right h hM).trans (hq A hA)

theorem orderedAnnulusPhysicalAttachments_failure_le {j M w d R D : ℕ}
    (hR : 2*R < 2*j) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (A : (OrderedSquareMeshEdge j M → Bool) → Prop)
    (I : Finset (Fin (2*(4*j)))) (S : Fin (2*(4*j)) → Finset (OrderedSquareMeshEdge j M))
    (B : Fin (2*(4*j)) → (OrderedSquareMeshEdge j M → Bool) → Prop)
    (len : Fin (2*(4*j)) → ℕ)
    (hLen : ∀ i, len i+w+d ≤ R)
    (hBound : ∀ i ∈ I, len i ≤ D)
    (hFoot : ∀ i, S i ⊆ orderedAnnulusFootprintEdges j M w i.val (len i) d)
    (b₀ ζ : ℝ) (hb₀ : 0 ≤ b₀) (hζ : 0 ≤ ζ)
    (v : Fin (2*(4*j)) → ℝ) (hv₀ : ∀ i ∈ I, 0 ≤ v i)
    (hA : ∀ i ∈ I, ∀ e ∈ S i, orderedFKDoesNotRead A e)
    (hS : ∀ i ∈ I, orderedFKEventSupport (S i) (B i))
    (hP : ∀ i ∈ I, (b₀*Real.exp (-ζ*(D:ℝ)))*v i ≤ 1)
    (hTrial : ∀ i ∈ I, orderedFKUniformTrial (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (graphFKCoupling M (fun _ => K) g) (S i) (B i) (b₀*v i*Real.exp (-ζ*(len i:ℝ)))) :
    orderedFKEventMass (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (graphFKCoupling M (fun _ => K) g) (fun ω => A ω ∧ ∀ i ∈ I, ¬B i ω) ≤
    Real.exp (-(b₀*Real.exp (-ζ*(D:ℝ)))*((∑ i ∈ I,v i)/((2*(2*(2*R)+1):ℕ):ℝ))) *
      orderedFKEventMass (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (graphFKCoupling M (fun _ => K) g) A := by
  let κ := b₀*Real.exp (-ζ*(D:ℝ))
  have hKall := graphFKCoupling_nonneg (V:=OrderedRectSite (2*j) (2*j)) (E:=OrderedRectBond (2*j) (2*j))
    M (fun _ => K) g hg (fun _ => hK)
  have hOverlap (i k : Fin (2*(4*j))) (hik : i.val<k.val)
      (hh : ∃ e,e ∈ S i ∧ e ∈ S k) :
      k.val-i.val ≤ 2*(2*R) ∨ 2*(4*j)-(k.val-i.val) ≤ 2*(2*R) := by
    obtain ⟨e,he,he'⟩ := hh
    have hk := k.isLt
    have h := orderedAnnulusFootprint_overlap_distance hik (by omega) hR
      (hLen i) (hLen k) ⟨e,hFoot i he,hFoot k he'⟩
    omega
  apply orderedAnnulusAttachments_failure_le (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKCoupling M (fun _ => K) g) hKall (by omega : 2*(2*R)<4*j) A I S B hOverlap κ
    (mul_nonneg hb₀ (Real.exp_pos _).le) v hA hS hP
  intro i hi
  apply orderedFKUniformTrial_lower_rate _ _ _ hKall _ _ _ (hTrial i hi)
  have hL : (len i:ℝ) ≤ (D:ℝ) := by exact_mod_cast hBound i hi
  have hExp : Real.exp (-ζ*(D:ℝ)) ≤ Real.exp (-ζ*(len i:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr hζ))
  unfold κ
  rw [mul_comm _ (v i),← mul_assoc]
  rw [mul_comm (v i) b₀]
  exact mul_le_mul_of_nonneg_left hExp (mul_nonneg hb₀ (hv₀ i hi))

end TFIMCKG
