module

public import TFIMCKG.NewResults.Reflection.Vertical
public import TFIMCKG.NewResults.Reflection.Synchronized
import TFIMCKG.NewResults.Charge.Detect

/-!
# A charged witness for an odd projected walk

Appendix J.3.2, pp. 123–124, L4986 and L4996–5001. Put the occupied
spatial bonds of the projection on a single time slice. An odd vertical
walk obstructs consistent sheet labels there, so the cycle test supplies
a charged binary cycle. The witness only needs to preserve the spatial
bonds and rods used for synchronization.
-/

public section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {P Q : CylinderShape w h M}

private theorem TraceWalk.sheet_label {x y : CylinderVertex w h} {a b : ℤ}
    (p : TraceWalk P x y a b) (f : CylinderVertex w h → ZMod 2)
    (he : ∀ z, usesRowBond P z → f z = f ((rectangle w h).X z))
    (hn : ∀ z, usesColumnBond P z → f z = f ((rectangle w h).Y z) + binaryBit (wrap z.2)) :
    ∃ n : ℤ, (x.2.val : ℤ) + b = y.2.val + n * h ∧ f x = f y + n := by
  induction p with
  | east z hz =>
    refine ⟨0, ?_, by rw [Int.cast_zero, add_zero, he z hz]⟩
    change (z.2.val : ℤ) + 0 = z.2.val + 0 * h
    rw [zero_mul]
  | north z hz =>
    refine ⟨_, finRotate_integer_step z.2, ?_⟩
    rw [hn z hz, apply_ite Int.cast, Int.cast_one, Int.cast_zero, binaryBit]
  | nil z => exact ⟨0, by simp⟩
  | rev _ ih =>
    obtain ⟨n, hy, hf⟩ := ih
    refine ⟨-n, by rw [neg_mul]; omega, ?_⟩
    rw [hf, Int.cast_neg, add_neg_cancel_right]
  | append _ _ ih ih' =>
    obtain ⟨n, hy, hf⟩ := ih
    obtain ⟨m, hz, hg⟩ := ih'
    refine ⟨n+m, by rw [add_mul]; omega, ?_⟩
    rw [hf, hg, Int.cast_add, add_assoc, add_comm (m : ZMod 2)]

/-- An odd vertical winding gives a charged binary cycle supported on
the same spatial projection. Its time coordinates can differ from those
of the original bonds. -/
theorem exists_odd_projection_witness [NeZero w] [NeZero h] {P : CylinderShape w h M} {a n : ℤ}
    (hn : Odd n) (hP : traceDisplacement P a (n * h)) :
    ∃ Q : CylinderShape w h M,
      binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0 ∧
      seamCharge Q (transverseSwap w h M) ≠ 0 ∧
      (∀ x, visitsRod x Q → visitsRod x P) ∧
      (∀ x, usesRowBond Q x → usesRowBond P x) ∧
      (∀ x, usesColumnBond Q x → usesColumnBond P x) := by
  let U : CylinderShape w h M := fun
    | .inl (e,t) => decide (t = 0 ∧ ∃ u, P (.inl (e,u)) = true)
    | .inr _ => false
  have hw : ∃ Q : CylinderShape w h M,
      binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0 ∧
      Q ≤ U ∧ seamCharge Q (transverseSwap w h M) ≠ 0 := by
    by_contra! hall
    obtain ⟨s, hs⟩ := (fkTwistCompatible_iff_cycle _ _ _ _).mpr hall
    let f (z : CylinderVertex w h) := binaryBit (s (z,0))
    have he (z) (hz : usesRowBond P z) : f z = f ((rectangle w h).X z) := by
      have ht := hs (.inl (.inl z, 0)) (decide_eq_true ⟨rfl, hz⟩)
      exact congrArg binaryBit (ht.trans (Bool.xor_false _))
    have hv (z) (hz : usesColumnBond P z) :
        f z = f ((rectangle w h).Y z) + binaryBit (wrap z.2) := by
      have ht := hs (.inl (.inr z, 0)) (decide_eq_true ⟨rfl, hz⟩)
      exact (congrArg binaryBit ht).trans (binaryBit_xor _ _)
    obtain ⟨x, p⟩ := hP
    obtain ⟨m, hm, hf⟩ := p.sheet_label f he hv
    have hnm : n = m := mul_right_cancel₀ (Int.ofNat_ne_zero.mpr (NeZero.ne h)) (add_left_cancel hm)
    have hz : (m : ZMod 2) = 0 := add_left_cancel (hf.symm.trans (add_zero _).symm)
    exact (Int.not_odd_iff_even.mpr (ZMod.intCast_eq_zero_iff_even.mp hz)) (hnm ▸ hn)
  obtain ⟨Q, hQ, hle, hq⟩ := hw
  have hsub (e : CylinderEdge w h) (t : Fin (M+1)) (he : Q (.inl (e,t)) = true) :
      ∃ u, P (.inl (e,u)) = true := by
    have hu : decide (t = 0 ∧ ∃ u, P (.inl (e,u)) = true) = true :=
      Bool.le_iff_imp.mp (hle _) he
    exact (of_decide_eq_true hu).2
  refine ⟨Q, hQ, hq, ?_, fun x ⟨t, ht⟩ => hsub (.inl x) t ht,
    fun x ⟨t, ht⟩ => hsub (.inr x) t ht⟩
  rintro x ⟨t, ⟨e, v⟩ | v, he, hv⟩
  · obtain ⟨u, hu⟩ := hsub e v he
    refine ⟨u, .inl (e,u), hu, ?_⟩
    exact hv.imp (fun h => congrArg (·,u) (congrArg Prod.fst h))
      (fun h => congrArg (·,u) (congrArg Prod.fst h))
  · exact (Bool.false_ne_true (Bool.le_iff_imp.mp (hle (.inr v)) he)).elim

private theorem SyncWalk.lift_right {R : CylinderShape w h M}
    {x y u v : CylinderVertex w h} (p : SyncWalk P Q x u y v)
    (hv : ∀ z, visitsRod z Q → visitsRod z R)
    (hr : ∀ z, usesRowBond Q z → usesRowBond R z)
    (hc : ∀ z, usesColumnBond Q z → usesColumnBond R z) :
    SyncWalk P R x u y v := by
  induction p with
  | stay hx hu he => exact .stay hx (hv _ hu) he
  | left hx hu he => exact .left hx (hv _ hu) he
  | right hx hu he => exact .right hx (hr _ hu) he
  | up hx hu he => exact .up hx (hc _ hu) he
  | rev _ ih => exact ih.rev
  | append _ _ ih ih' => exact ih.append ih'

/-- Synchronize with a second projection using only its odd vertical walk. -/
theorem TraceWalk.synchronize_of_odd [NeZero w] [NeZero h] {P Q : CylinderShape w h M}
    {x y : CylinderVertex w h} {a b c n : ℤ} (p : TraceWalk P x y a b) (hx : visitsRod x P)
    (hn : Odd n) (hQ : traceDisplacement Q c (n * h)) :
    ∃ u v, SyncWalk P Q x u y v := by
  obtain ⟨R, hR, hq, hv, hr, hc⟩ := exists_odd_projection_witness hn hQ
  obtain ⟨u, v, q⟩ := p.synchronize hx hR hq
  exact ⟨u, v, q.lift_right hv hr hc⟩

end TFIMCKG
