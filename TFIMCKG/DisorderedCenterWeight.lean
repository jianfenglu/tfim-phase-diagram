module
public import TFIMCKG.DisorderedColumnDLR
public import TFIMCKG.DisorderedTrotterIsingChart
/-! Exact centre-column weight obtained by conditioning on every other
physical spatial column. A bond touching the centre exactly once becomes
the signed longitudinal bridge field. Loops and all other bonds go into
the strictly positive exterior prefactor, which cancels conditionally. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B]
variable {m n : ℕ} [NeZero m]
local notation "T" => Fin (m*(n+1))
private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

abbrev DisorderedCenterEnv (V : Type*) (x : V) (N : ℕ) :=
  Fin N×{y : V // y≠x} → Bool

def disorderedCenterConfig (x : V) (e : DisorderedCenterEnv V x (m*(n+1))) (v : T→Bool)
    (i : T×V) : Bool :=
  if hi : i.2=x then v i.1 else e (i.1,⟨i.2,hi⟩)

def disorderedCenterRef (x : V) (e : DisorderedCenterEnv V x (m*(n+1))) := 
  disorderedCenterConfig x e (fun _=>false)

theorem disorderedCenterConfig_center (x : V) (e : DisorderedCenterEnv V x (m*(n+1))) (v : T→Bool) (t : T) :
    disorderedCenterConfig x e v (t,x)=v t := by simp [disorderedCenterConfig]

theorem disorderedCenterConfig_off (x : V) (e : DisorderedCenterEnv V x (m*(n+1))) (v : T→Bool)
    (t : T) (y : V) (hy : y≠x) :
    disorderedCenterConfig x e v (t,y)=e (t,⟨y,hy⟩) := by simp [disorderedCenterConfig,hy]

def disorderedCenterBondField (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (J : B→ℝ) (t : T) (b : B) : ℝ :=
  if src b=x ∧ dst b≠x then J b*spin (disorderedCenterRef x e (t,dst b))
  else if dst b=x ∧ src b≠x then J b*spin (disorderedCenterRef x e (t,src b)) else 0

def disorderedCenterLocalField (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (J : B→ℝ) (h : T×V→ℝ) (t : T) : ℝ :=
  h (t,x)+∑ b,disorderedCenterBondField x e src dst J t b

theorem disorderedCenterBondEnergy_split (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (J : B→ℝ) (t : T) (b : B) (v : T→Bool) :
    J b*spin (disorderedCenterConfig x e v (t,src b))*spin (disorderedCenterConfig x e v (t,dst b)) =
      (if src b=x ↔ dst b=x then
        J b*spin (disorderedCenterRef x e (t,src b))*spin (disorderedCenterRef x e (t,dst b))
      else 0) + disorderedCenterBondField x e src dst J t b * spin (v t) := by
  by_cases hs : src b=x <;> by_cases ht : dst b=x <;>
    simp [disorderedCenterBondField,disorderedCenterRef,disorderedCenterConfig,hs,ht] <;>
    cases v t <;> simp [spin] <;> ring <;> split <;> ring

def disorderedCenterSpatialPrefactor (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (J : B→ℝ) (h : T×V→ℝ) : ℝ :=
  Real.exp ((∑ t : T,∑ b,
      if src b=x ↔ dst b=x then
        J b*spin (disorderedCenterRef x e (t,src b))*spin (disorderedCenterRef x e (t,dst b))
      else 0) +
    ∑ i : T×V,if i.2=x then 0 else h i*spin (disorderedCenterRef x e i))

def disorderedCenterTemporalPrefactor (x : V) (e : DisorderedCenterEnv V x (m*(n+1))) (δ : ℝ) : ℝ :=
  ∏ t : T,∏ y : V, if y=x then 1 else transverseKernelFactor δ
    (disorderedCenterRef x e (t,y)) (disorderedCenterRef x e (t+1,y))

theorem disorderedCenterTemporalPrefactor_pos (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (δ : ℝ) (hδ : 0<δ) : 0<disorderedCenterTemporalPrefactor x e δ := by
  unfold disorderedCenterTemporalPrefactor
  apply Finset.prod_pos
  intro t _
  apply Finset.prod_pos
  intro y _
  by_cases hy : y=x
  · simp [hy]
  · rw [if_neg hy,transverseKernelFactor]
    split
    · exact Real.cosh_pos _
    · exact Real.sinh_pos_iff.mpr hδ

theorem disorderedCenterFieldSum (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (h : T×V→ℝ) (v : T→Bool) :
    (∑ i : T×V,h i*spin (disorderedCenterConfig x e v i)) =
      (∑ i : T×V,if i.2=x then 0 else h i*spin (disorderedCenterRef x e i)) +
      (∑ t : T,h (t,x)*spin (v t)) := by
  have he (i : T×V) : h i*spin (disorderedCenterConfig x e v i) =
      (if i.2=x then 0 else h i*spin (disorderedCenterRef x e i))+
      (if i.2=x then h (i.1,x)*spin (v i.1) else 0) := by
    rcases i with ⟨t,y⟩
    by_cases hy : y=x
    · subst y
      simp [disorderedCenterConfig_center]
    · simp [disorderedCenterConfig,disorderedCenterRef,hy]
  simp_rw [he,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp

theorem disorderedCenterTemporalProduct (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (δ : ℝ) (v : T→Bool) :
    (∏ t : T,∏ y : V,transverseKernelFactor δ
      (disorderedCenterConfig x e v (t,y)) (disorderedCenterConfig x e v (t+1,y))) =
      disorderedCenterTemporalPrefactor x e δ *
      ∏ t : T,disorderedSingleSpinTransfer δ (v t) (v (t+1)) := by
  unfold disorderedCenterTemporalPrefactor
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  have h (y : V) :
      transverseKernelFactor δ (disorderedCenterConfig x e v (t,y)) (disorderedCenterConfig x e v (t+1,y)) =
       (if y=x then 1 else transverseKernelFactor δ (disorderedCenterRef x e (t,y))
         (disorderedCenterRef x e (t+1,y))) *
       (if y=x then transverseKernelFactor δ (v t) (v (t+1)) else 1) := by
    by_cases hy : y=x
    · subst y; simp [disorderedCenterConfig_center]
    · simp [disorderedCenterConfig,disorderedCenterRef,hy]
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem disorderedPhysicalTrotterWeight_center (x : V) (e : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (J : B→ℝ) (δ : ℝ) (h : T×V→ℝ) (v : T→Bool) :
    disorderedPhysicalTrotterWeight src dst J δ h (disorderedCenterConfig x e v) =
      (disorderedCenterSpatialPrefactor x e src dst J h * disorderedCenterTemporalPrefactor x e δ) *
      disorderedColumnTiltedWeight δ (disorderedCenterLocalField x e src dst J h) v := by
  unfold disorderedPhysicalTrotterWeight disorderedColumnTiltedWeight disorderedCenterSpatialPrefactor
  rw [disorderedCenterTemporalProduct,disorderedCenterFieldSum]
  simp_rw [←Real.exp_sum,disorderedCenterBondEnergy_split x e src dst J,Finset.sum_add_distrib]
  unfold disorderedTimeFineField disorderedCenterLocalField
  simp_rw [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  simp_rw [Real.exp_add]
  ring

end TFIMCKG
