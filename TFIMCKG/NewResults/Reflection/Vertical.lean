module

public import TFIMCKG.NewResults.Reflection.Winding
import TFIMCKG.NewResults.Charge.Detect

/-!
# Odd vertical winding of a charged projection

Appendix J.3, pp. 122–123, L4959 and L4986. Choose one root per occupied
component and lift the walks from that root to each mesh vertex. The
parity of the vertical period gives a sheet label. Nonzero charge forces
an open edge where the labels disagree with the twist. The two root
walks and that edge produce a projected loop with odd winding.
-/

public section
namespace TFIMCKG
open SpatialGrid

variable {w h M : ℕ} {P : CylinderShape w h M}

private theorem trace_bond_winding
    {e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M} (he : P e = true) :
    ∃ a b : ℤ, TraceWalk P (graphFKSrc cylinderSrc e).1 (graphFKDst cylinderDst e).1 a b ∧
      ((graphFKSrc cylinderSrc e).1.2.val : ℤ) + b = (graphFKDst cylinderDst e).1.2.val +
        (if transverseSwap w h M e then 1 else 0) * h := by
  rcases e with ⟨u | v, t⟩ | u
  · refine ⟨1, 0, .east u ⟨t, he⟩, ?_⟩
    change (u.2.val : ℤ) + 0 = u.2.val + 0 * h
    rw [zero_mul]
  · exact ⟨0, 1, .north v ⟨t, he⟩, finRotate_integer_step v.2⟩
  · refine ⟨0, 0, .nil _, ?_⟩
    change (u.1.2.val : ℤ) + 0 = u.1.2.val + 0 * h
    rw [zero_mul]

private theorem odd_of_sheet_mismatch {i j : ℤ} {s : Bool}
    (hn : decide (Odd i) ≠ (decide (Odd j) ^^ s)) :
    Odd (i + (if s then 1 else 0) - j) := by
  rw [Ne, Bool.eq_iff_iff] at hn
  cases s <;> simp [Int.odd_iff] at hn ⊢ <;> omega

/-- A binary cycle of nonzero transverse charge contains a projected
closed walk with odd vertical winding, even when the cycle is disconnected. -/
theorem exists_odd_vertical_trace [NeZero w] [NeZero h] {P : CylinderShape w h M}
    (hP : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ P) = 0)
    (hQ : seamCharge P (transverseSwap w h M) ≠ 0) :
    ∃ a n : ℤ, Odd n ∧ traceDisplacement P a (n * h) := by
  let root (x : GraphFKVertex (CylinderVertex w h) M) :=
    (oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P x).out.1
  have walks (x : GraphFKVertex (CylinderVertex w h) M) :
      ∃ a b n : ℤ, TraceWalk P (root x) x.1 a b ∧
        ((root x).2.val : ℤ) + b = x.1.2.val + n * h := by
    have hc : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P
        (oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P x).out x :=
      Quotient.exact (Quotient.out_eq
        (oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P x))
    obtain ⟨a, p⟩ := exists_projectedWalk_of_connected hc
    obtain ⟨b, q⟩ := p.trace
    obtain ⟨_, n, _, hn⟩ := q.winding_coordinates
    exact ⟨a, b, n, q, hn⟩
  choose a b n hw hn using walks
  have hf : ¬ fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) P (fun x => decide (Odd (n x))) :=
    fun hc => hQ ((fkTwistCompatible_iff_cycle _ _ _ _).mp ⟨_, hc⟩ P hP le_rfl)
  unfold fkTwistCompatible at hf
  push Not at hf
  obtain ⟨e, he, hd⟩ := hf
  let x := graphFKSrc cylinderSrc e
  let y := graphFKDst cylinderDst e
  have hr : root x = root y := by
    dsimp only [root, x, y]
    rw [oddPart_edge _ _ _ he]
  have px := hw x
  have hx := hn x
  rw [hr] at px hx
  obtain ⟨a', b', pe, hb⟩ := trace_bond_winding he
  have loop := (px.append pe).append (hw y).rev
  let t : ℤ := if transverseSwap w h M e then 1 else 0
  have hloop : b x + b' + -b y = (n x + t - n y) * h := by
    change (x.1.2.val : ℤ) + b' = y.1.2.val + t * h at hb
    rw [sub_mul, add_mul]
    linarith only [hx, hb, hn y]
  rw [hloop] at loop
  exact ⟨_, _, odd_of_sheet_mismatch hd, _, loop⟩

end TFIMCKG
