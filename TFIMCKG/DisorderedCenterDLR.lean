module
public import TFIMCKG.DisorderedCenterWeight
/-! Actual (not assumed) DLR identification of the centre-path marginal
of the physical finite Trotter Gibbs measure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B]
variable {m n : ℕ} [NeZero m]
local notation "T" => Fin (m*(n+1))
local notation "Fine" => (T→Bool)
private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

def disorderedCenterProject (x : V) (s : SpinConfig (T×V)) : Fine := fun t=>s (t,x)

def disorderedCenterChart (x : V) : (DisorderedCenterEnv V x (m*(n+1)) × Fine) ≃ SpinConfig (T×V) where
  toFun u := disorderedCenterConfig x u.1 u.2
  invFun s := (fun i=>s (i.1,i.2.1),disorderedCenterProject x s)
  left_inv := by
    intro u
    apply Prod.ext
    · funext j
      exact disorderedCenterConfig_off x _ _ j.1 j.2.1 j.2.2
    · funext t
      exact disorderedCenterConfig_center x _ _ t
  right_inv := by
    intro s
    funext i
    rcases i with ⟨t,y⟩
    by_cases h : y=x
    · subst y
      exact disorderedCenterConfig_center x _ _ t
    · exact disorderedCenterConfig_off x _ _ t y h

theorem disorderedCenterDLR (x : V) (src dst : B→V) (J : B→ℝ) (δ : ℝ) (hδ : 0<δ)
    (h : T×V→ℝ) :
    ∃ p : DisorderedCenterEnv V x (m*(n+1))→ℝ, disorderedFiniteLaw p ∧
      disorderedFiniteMarginal
        (disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst J δ h))
        (disorderedCenterProject x) =
        disorderedColumnMixture p δ (fun e=>disorderedCenterLocalField x e src dst J h) := by
  let C (e : DisorderedCenterEnv V x (m*(n+1))) :=
    disorderedCenterSpatialPrefactor x e src dst J h * disorderedCenterTemporalPrefactor x e δ
  have hC (e) : 0<C e := mul_pos (Real.exp_pos _) (disorderedCenterTemporalPrefactor_pos x e δ hδ)
  let W (z : DisorderedCenterEnv V x (m*(n+1))×Fine) :=
    disorderedPhysicalTrotterWeight src dst J δ h (disorderedCenterChart x z)
  let a (e : DisorderedCenterEnv V x (m*(n+1))) := disorderedCenterLocalField x e src dst J h
  have hW (e) (v : Fine) : W (e,v)=C e * disorderedColumnTiltedWeight δ (a e) v :=
    disorderedPhysicalTrotterWeight_center x e src dst J δ h v
  let joint (z : DisorderedCenterEnv V x (m*(n+1))×Fine) := W z/(∑ q,W q)
  let p := disorderedFiniteMarginal joint Prod.fst
  obtain ⟨hp,hpEq⟩ := disorderedColumnDLR_of_factor δ hδ a C hC W hW
  refine ⟨p,hp,?_⟩
  change _=disorderedColumnMixture p δ a
  rw [← show disorderedFiniteMarginal joint Prod.snd=disorderedColumnMixture p δ a from hpEq]
  funext v
  let q := disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst J δ h)
  unfold disorderedFiniteMarginal
  have hSum := Fintype.sum_equiv (disorderedCenterChart (m:=m) (n:=n) x) W
    (disorderedPhysicalTrotterWeight src dst J δ h) (fun _=>rfl)
  refine (Fintype.sum_equiv (disorderedCenterChart (m:=m) (n:=n) x)
    (fun z=>@ite ℝ (z.2=v) (Classical.propDecidable _) (joint z) 0)
    (fun s=>@ite ℝ (disorderedCenterProject x s=v) (Classical.propDecidable _) (q s) 0) ?_).symm
  intro z
  have hP : disorderedCenterProject x (disorderedCenterChart x z) = z.2 := by
    funext t
    exact disorderedCenterConfig_center x _ _ t
  by_cases he : z.2=v
  · simp only [he,hP,ite_true]
    dsimp [joint,q,disorderedSpinNormalized]
    rw [hSum]
  · simp [hP,he]
end TFIMCKG
