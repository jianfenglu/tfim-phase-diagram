module

public import TFIMCKG.NewResults.Wire.Box
public import TFIMCKG.NewResults.Wire.Disk
public import TFIMCKG.NewResults.Wire.Escape
public import TFIMCKG.NewResults.Target.Reach
public import TFIMCKG.NewResults.Load.Visitors

/-!
# Wiring a whole physical window

Appendix J.9.2, L5379–5381. This use of the box operation is
uniform in the periods and the time mesh. The output supplies
open vertical rods and connectivity inside the actual box.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {w n M r : ℕ} {K g : ℝ} {z : CylinderVertex w n} {U W : CylinderShape w n M}

abbrev window (M : ℕ) (z : CylinderVertex w n) (r : ℕ) :
    Set (GraphFKVertex (CylinderVertex w n) M) :=
  Prod.fst ⁻¹' centeredBox z r

abbrev law (K g : ℝ) (A : CylinderShape w n M → Prop) :=
  donorMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) A

theorem window_mono (M : ℕ) (z : CylinderVertex w n) {r s : ℕ} (h : r ≤ s) :
    window M z r ⊆ window M z s := Set.preimage_mono (centeredBox_mono z h)

theorem Same.agree (h : Same (disk z r) (ties z r) U W) :
    Agree (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U W (window M z r) := by
  rintro (⟨e,t⟩|⟨x,t⟩) he
  · refine h.space e (fun he' => ?_) t
    obtain ⟨hs,hd⟩ := (mem_ties z r e).mp he'
    exact he.elim (fun hn => hn ((mem_disk ..).mp hs)) (fun hn => hn ((mem_disk ..).mp hd))
  exact h.time x (fun hx => he.elim (fun hn => hn ((mem_disk ..).mp hx))
    (fun hn => hn ((mem_disk ..).mp hx))) t

variable [NeZero w] [NeZero n]

theorem Filled.solid (h : Filled (disk z r) (ties z r) U) :
    Solid (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z r) := by
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := n))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := n))
  let F := orderedAnnulusRegionMask s d (window M z r) U
  have hv (x) (hx : x ∈ disk z r) (i j : Fin (M+1)) :
      fkIntrinsicConnected s d F (x,i) (x,j) := by
    have hx' := (mem_disk ..).mp hx
    exact completeRod_connected _ _ _ (fun t => Bool.and_eq_true_iff.mpr
      ⟨h.1 x hx t,decide_eq_true ⟨hx',hx'⟩⟩) _ _
  have hstep (e) (he : e ∈ ties z r) :
      fkIntrinsicConnected s d F (cylinderSrc e,0) (cylinderDst e,0) := by
    obtain ⟨t,ht⟩ := h.2 e he
    obtain ⟨ha,hb⟩ := (mem_ties ..).mp he
    refine .trans _ _ _ (hv _ ha _ t) (.trans _ _ _ ?_ (hv _ hb t _))
    exact .rel _ _ ⟨.inl (e,t),Bool.and_eq_true_iff.mpr
      ⟨ht,decide_eq_true ⟨(mem_disk ..).mp ha,(mem_disk ..).mp hb⟩⟩,rfl,rfl⟩
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy
  have ax := (mem_disk z r x).mpr hx
  have ay := (mem_disk z r y).mpr hy
  refine ⟨hx,hy,.trans _ _ _ (hv x ax i 0) (.trans _ _ _ ?_ (hv y ay 0 j))⟩
  have hc := ties_connected z r x y ax ay
  change fkIntrinsicConnected s d F (x,0) (y,0)
  clear hx hy ax ay
  induction hc with
  | rel u v he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    exact hstep e (of_decide_eq_true he)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ha hb => exact .trans _ _ _ ha hb

def toll (K g : ℝ) (r : ℕ) :=
  price K g ^ (2 * (2*r+1)^2) * Real.exp (-4*g) ^ ((2*r+1)^2)

theorem toll_pos (hK : 0 < K) (g : ℝ) (r : ℕ) : 0 < toll K g r :=
  mul_pos (pow_pos (price_pos hK g) _) (pow_pos (Real.exp_pos _) _)

theorem wire_disk (hK : 0 < K) (hg : 0 < g) (hw : 2 ≤ w) (hn : 2 ≤ n) (hM : 1 ≤ M)
    (z : CylinderVertex w n) (r : ℕ) {A B : CylinderShape w n M → Prop}
    (hb : ∀ U W, A U →
      Agree (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U W (window M z r) →
      Solid (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) W (window M z r) →
      allVertical (disk z r) W → B W) :
    toll K g r * law K g A ≤ law K g B := by
  have hj := cylinderCoupling_nonneg (w := w) (h := n) hK.le hK.le hK.le
  have he (e) (he : e ∈ ties z r) := (mem_ties z r e).mp he
  refine le_trans ?_ (wire cylinderSrc cylinderDst hM hj hg hK
    (D := disk z r) (S := ties z r) (A := A) (B := B)
    (fun e h => ⟨(he e h).1,(he e h).2,ties_ne z r hw hn e h,ties_coupling z r K e h⟩)
    (fun U W h ha hf => hb U W h ha.agree hf.solid hf.1))
  refine mul_le_mul_of_nonneg_right ?_
    (donorMass_nonneg _ _ (graphFKCoupling_nonneg _ _ _ hg hj) A)
  have hp := price_pos hK g
  have h₁ : price K g ≤ 1 := (div_le_iff₀ (by have := gain_pos hK g; positivity :
    0 < 1 + gain K g)).mpr (by linarith)
  have h₂ : Real.exp (-4*g) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_le_mul (pow_le_pow_of_le_one hp.le h₁ (card_ties_le z r))
    (pow_le_pow_of_le_one (Real.exp_pos _).le h₂ (card_disk_le z r))
    (by positivity) (by positivity)

end TFIMCKG.Wire
