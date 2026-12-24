module
public import TFIMCKG.OrderedRectCanonicalSquare
public import TFIMCKG.OrderedLocalGhostIsometry
public import TFIMCKG.OrderedTwoFieldStrip

/-! Translate the actual local two-row comparison to the same
canonical quantum d_r at every good column. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

def orderedCanonicalLine (r : ℕ) (j : Fin (2*r+1)) : OrderedRectSite (2*r) (2*r) :=
  (j,(criticalBoxCenter r).2)

def orderedCanonicalLineResponse (r : ℕ) (K g t : ℝ) : ℝ :=
  orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r))
    (fun _ => K) (Sum.elim (fun _ => t) (fun _ => K)) g (criticalBoxCenter r) -
  orderedLocalGhostQuantumMean orderedRectBondSrc orderedRectBondDst (orderedCanonicalLine r)
    (fun _ => K) (fun _ => t) g (criticalBoxCenter r)

theorem orderedRectPhysicalChart_response_canonical {n h r xl yl : ℕ} {H : Type} [Fintype H]
    (line : H → OrderedRectSite n h) (j k : H) (K g t : ℝ) (hK : 0 < K) (hg : 0 < g)
    (S : OrderedRectSite n h → Prop) (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h)
    (hj : orderedRectInside xl (xl+2*r) yl (yl+2*r) (line j))
    (hk : ¬ orderedRectInside xl (xl+2*r) yl (yl+2*r) (line k))
    (hsep : ∀ x, orderedRectInside xl (xl+2*r) yl (yl+2*r) x → ¬ S x)
    (el : Fin (2*r+1) ≃ {p : H // orderedRectInside xl (xl+2*r) yl (yl+2*r) (line p)})
    (hl : ∀ u, orderedOffsetSquare r xl yl hxr.le hyr.le (orderedCanonicalLine r u) =
      line (el u).val)
    (hcenter : orderedOffsetSquare r xl yl hxr.le hyr.le (criticalBoxCenter r) = line j) :
    (orderedRectPhysicalChart line j k K hK S xl (xl+2*r) yl (yl+2*r) hxl hyl hj hk hsep).quantumResponse g t =
      orderedCanonicalLineResponse r K g t := by
  let ev := orderedOffsetSquareEquiv hxr.le hyr.le
  let ee := orderedOffsetInsideBondEquiv hxr.le hyr.le
  let ef := orderedOffsetFaceEquiv hxl hyl hxr hyr
  let L := fun p : {p : H // orderedRectInside xl (xl+2*r) yl (yl+2*r) (line p)} =>
    (⟨line p.1,p.2⟩ : OrderedRectCore (orderedRectInside xl (xl+2*r) yl (yl+2*r)))
  let N := fun e : OrderedRectMixedBond (orderedRectInside (n:=n) (h:=h) xl (xl+2*r) yl (yl+2*r)) =>
    (orderedRectMixedEndpoints e).1
  have he : orderedIncidenceIso ev ee orderedRectBondSrc orderedRectBondDst
      orderedRectInnerSrc orderedRectInnerDst := fun e =>
    Or.inl ⟨(orderedOffsetInsideBond_eq _ _ e).1.symm,(orderedOffsetInsideBond_eq _ _ e).2.symm⟩
  have hL (p) : ev (orderedCanonicalLine r p) = L (el p) := Subtype.ext (hl p)
  have hN (p : CriticalSquareExit r) : ev (criticalExitInner r p) = N (ef p) :=
    (orderedOffsetFaceEquiv_endpoints hxl hyl hxr hyr p).1.symm
  have hePlus : ∀ p, ev (Sum.elim (orderedCanonicalLine r) (criticalExitInner r) p) =
      Sum.elim L N ((Equiv.sumCongr el ef) p) := by rintro (p|p); exact hL p; exact hN p
  have hBPlus : ∀ p, (Sum.elim (fun _ => t) (fun _ => K) : Fin (2*r+1) ⊕ CriticalSquareExit r → ℝ) p =
      (Sum.elim (fun _ => t) (fun _ => K)) ((Equiv.sumCongr el ef) p) := by rintro (p|p) <;> rfl
  have hplus := orderedLocalGhostQuantumMean_iso ev ee (Equiv.sumCongr el ef)
    orderedRectBondSrc orderedRectBondDst orderedRectInnerSrc orderedRectInnerDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r)) (Sum.elim L N) he hePlus
    (fun _ => K) (fun _ => K) (Sum.elim (fun _ => t) (fun _ => K)) (Sum.elim (fun _ => t) (fun _ => K))
    (fun _ => rfl) hBPlus g hg (criticalBoxCenter r)
  have hfree := orderedLocalGhostQuantumMean_iso ev ee el
    orderedRectBondSrc orderedRectBondDst orderedRectInnerSrc orderedRectInnerDst
    (orderedCanonicalLine r) L he hL (fun _ => K) (fun _ => K)
    (fun _ => t) (fun _ => t) (fun _ => rfl) (fun _ => rfl) g hg (criticalBoxCenter r)
  have hc : ev (criticalBoxCenter r) = L ⟨j,hj⟩ := Subtype.ext hcenter
  rw [hc] at hplus hfree
  exact (congrArg₂ (· - ·) hplus hfree).symm

section RowGeometry

variable {n h w r x₀ a b : ℕ}

def orderedCanonicalLineIndex (j : OrderedFieldRowIndex w) (hj : j ∈ orderedFieldRowsGood w r)
    (u : Fin (2*r+1)) : OrderedFieldRowIndex w :=
  (j.1,⟨j.2.val-r+u.val,by
    have hgood := (orderedFieldRowsGood_iff j).mp hj
    have hu := u.isLt
    omega⟩)

theorem orderedCanonicalLineIndex_geometry
    (hw : x₀+w ≤ n) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (j : OrderedFieldRowIndex w) (hj : j ∈ orderedFieldRowsGood w r) :
    let line := orderedTwoFieldRows hw lo hi
    let xl := (line j).1.val-r
    let yl := (line j).2.val-r
    let P := orderedRectInside xl (xl+2*r) yl (yl+2*r)
    (∀ u, P (line (orderedCanonicalLineIndex j hj u))) ∧
      ∀ k, P (line k) → ∃ u, orderedCanonicalLineIndex j hj u = k := by
  dsimp only
  let line := orderedTwoFieldRows hw lo hi
  let xl := (line j).1.val-r
  let yl := (line j).2.val-r
  have hjx : (line j).1.val = x₀+j.2.val := rfl
  have hjy : r ≤ (line j).2.val := by
    by_cases hj : j.1 = true <;> simp [line,orderedTwoFieldRows,hj] <;> omega
  have hgood := (orderedFieldRowsGood_iff j).mp hj
  constructor
  · intro u
    have hu := u.isLt
    have h1 : (line (orderedCanonicalLineIndex j hj u)).1.val = x₀+j.2.val-r+u.val := by
      change x₀+(j.2.val-r+u.val) = _
      omega
    have h2 : (line (orderedCanonicalLineIndex j hj u)).2 = (line j).2 := rfl
    change orderedRectInside xl (xl+2*r) yl (yl+2*r) (line (orderedCanonicalLineIndex j hj u))
    simp only [orderedRectInside, xl, yl, h1, h2, hjx]
    omega
  · intro k hk
    have hkx : (line k).1.val = x₀+k.2.val := rfl
    have h_same : j.1 = k.1 := by
      by_contra hn
      have h1 := hk.2.2.1
      have h2 := hk.2.2.2
      change (line j).2.val-r ≤ (line k).2.val at h1
      change (line k).2.val ≤ (line j).2.val-r+2*r at h2
      by_cases hj' : j.1 = true <;> by_cases hk' : k.1 = true
      · exact hn (hj'.trans hk'.symm)
      · simp [line,orderedTwoFieldRows,hj',hk'] at h1
        omega
      · simp [line,orderedTwoFieldRows,hj',hk'] at h2
        omega
      · exact hn ((Bool.eq_false_of_not_eq_true hj').trans (Bool.eq_false_of_not_eq_true hk').symm)
    have h1 := hk.1
    have h2 := hk.2.1
    change (line j).1.val-r ≤ (line k).1.val at h1
    change (line k).1.val ≤ (line j).1.val-r+2*r at h2
    rw [hjx,hkx] at h1 h2
    let u : Fin (2*r+1) := ⟨k.2.val-(j.2.val-r),by omega⟩
    refine ⟨u,Prod.ext h_same (Fin.ext ?_)⟩
    change j.2.val-r+u.val = k.2.val
    dsimp [u]
    omega

def orderedCanonicalLineEquiv
    (hw : x₀+w ≤ n) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (j : OrderedFieldRowIndex w) (hj : j ∈ orderedFieldRowsGood w r) :
    let line := orderedTwoFieldRows hw lo hi
    let xl := (line j).1.val-r
    let yl := (line j).2.val-r
    Fin (2*r+1) ≃ {k : OrderedFieldRowIndex w // orderedRectInside xl (xl+2*r) yl (yl+2*r) (line k)} := by
  dsimp only
  have h := orderedCanonicalLineIndex_geometry hw lo hi hlo hlab hba hbhi j hj
  apply Equiv.ofBijective (fun u => ⟨orderedCanonicalLineIndex j hj u,h.1 u⟩)
  constructor
  · intro u v he
    have h := congrArg (fun z => z.1.2.val) he
    change j.2.val-r+u.val = j.2.val-r+v.val at h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro a
    obtain ⟨u,hu⟩ := h.2 a.1 a.2
    exact ⟨u,Subtype.ext hu⟩

end RowGeometry
end TFIMCKG
