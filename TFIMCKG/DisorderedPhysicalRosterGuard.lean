module
public import TFIMCKG.DisorderedRosterGuardCore
public import TFIMCKG.DisorderedRosterSpatial
/-! The material depth invariant makes the physical safety guard
inactive at actual scheduled, occupied slots. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {V X : Type*} [DecidableEq V]

theorem disorderedMaterial_internal_safe {b n k : ℕ} (L r r₀ : ℕ)
    (d : V→V→ℕ) (a₀ : V) (hR : 12*r₀≤r) (hn : n=r/(4*(L+1)))
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hS : disorderedRosterLabelRelation (fun a x=>d a₀ x≤r₀+a.2.1.val*(L+1)) s.labels)
    (u : DisorderedForestAddress b n k) (x : V)
    (hx : s.labels (disorderedMaterialOfInternal u)=some x) :
    d a₀ x+(L+1)≤r/3 := by
  have hj : (disorderedMaterialOfInternal u).2.1.val<n :=
    (disorderedDecodeAddress b n u.2).1.isLt
  calc
    _ ≤ (r₀+(disorderedMaterialOfInternal u).2.1.val*(L+1))+(L+1) :=
      Nat.add_le_add_right (hS _ _ hx) _
    _ = r₀+((disorderedMaterialOfInternal u).2.1.val+1)*(L+1) := by ring
    _ ≤ r₀+n*(L+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)) _
    _ ≤ _ := by simpa [hn] using disorderedStoppingRadius_budget r r₀ L hR

end TFIMCKG
