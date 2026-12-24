module
public import TFIMCKG.DisorderedPhysicalGridInfluence
/-! A prescribed finite spatial pin or outer collar contributes one
signed term J/N per crossing spatial bond on each time slice. This
proves both field brackets and the four-neighbor absolute budget. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedSignedSpatialField {V E T : Type*} [Fintype E] [DecidableEq V]
    (target : E→V) (q : ℝ) (pins : T→E→Bool) (i : T×V) : ℝ :=
  ∑ e,if target e=i.2 then q*spin (pins i.1 e) else 0

theorem disorderedSignedSpatialField_abs {V E T : Type*} [Fintype E] [DecidableEq V]
    (target : E→V) (q : ℝ) (hq : 0≤q) (pins : T→E→Bool) (i : T×V) :
    |disorderedSignedSpatialField target q pins i| ≤
      ((Finset.univ.filter (fun e : E=>target e=i.2)).card:ℝ)*q := by
  unfold disorderedSignedSpatialField
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [abs_ite,abs_zero,abs_mul,abs_of_nonneg hq,
    show ∀ a:Bool,|spin a|=1 by intro a;cases a <;> norm_num [spin],mul_one]
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem disorderedSignedSpatialField_coverage {V E T : Type*} [Fintype E] [Fintype T]
    [DecidableEq V] [DecidableEq T]
    (target : E→V) (q θ : ℝ) (h : T×V→ℝ) (i : T×V) :
    disorderedCrossingField (fun z : T×E=>(z.1,target z.2)) (fun _=>q) θ h i =
      h i+θ*((Finset.univ.filter (fun e : E=>target e=i.2)).card:ℝ)*q := by
  unfold disorderedCrossingField
  rw [Fintype.sum_prod_type]
  have hS (t : T) :
      (∑ e : E,if (t,target e)=i then q else 0)=
        if t=i.1 then ((Finset.univ.filter (fun e : E=>target e=i.2)).card:ℝ)*q else 0 := by
    by_cases ht : t=i.1
    · rw [if_pos ht]
      simp_rw [Prod.ext_iff,ht,true_and]
      rw [←Finset.sum_filter]
      simp [nsmul_eq_mul]
    · simp [Prod.ext_iff,ht]
  simp_rw [hS,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem disorderedSignedSpatialField_bracket {V E T : Type*} [Fintype E] [Fintype T]
    [DecidableEq V] [DecidableEq T]
    (target : E→V) (q : ℝ) (hq : 0≤q)
    (pins : T→E→Bool) (h : T×V→ℝ) (i : T×V) :
    disorderedCrossingField (fun z : T×E=>(z.1,target z.2)) (fun _=>q) (-1) h i ≤
        h i+disorderedSignedSpatialField target q pins i ∧
      h i+disorderedSignedSpatialField target q pins i ≤
        disorderedCrossingField (fun z : T×E=>(z.1,target z.2)) (fun _=>q) 1 h i := by
  rw [disorderedSignedSpatialField_coverage,disorderedSignedSpatialField_coverage]
  have hh := abs_le.mp (disorderedSignedSpatialField_abs target q hq pins i)
  constructor <;> linarith

variable {V B P E : Type*} [Fintype V] [DecidableEq V] [Fintype B] [Fintype P] [Fintype E]
variable {m n : ℕ} [NeZero m]
local notation "T" => Fin (m*(n+1))

theorem disorderedCenterSignedField_four (x : V) (env : DisorderedCenterEnv V x (m*(n+1)))
    (src dst : B→V) (pt : P→V) (et : E→V)
    (q : ℝ) (hq : 0≤q) (fixed : T→P→Bool) (outer : T→E→Bool) (t : T)
    (hDegree :
      (Finset.univ.filter (fun b : B=>(src b=x ∧ dst b≠x)∨(dst b=x ∧ src b≠x))).card+
      (Finset.univ.filter (fun p : P=>pt p=x)).card+
      (Finset.univ.filter (fun e : E=>et e=x)).card≤4) :
    |disorderedCenterLocalField x env src dst (fun _=>q)
      (fun i=>disorderedSignedSpatialField pt q fixed i+disorderedSignedSpatialField et q outer i) t|≤4*q := by
  let I := Finset.univ.filter (fun b : B=>(src b=x ∧ dst b≠x)∨(dst b=x ∧ src b≠x))
  let P₀ := Finset.univ.filter (fun p : P=>pt p=x)
  let E₀ := Finset.univ.filter (fun e : E=>et e=x)
  have hJ : |∑ b,disorderedCenterBondField x env src dst (fun _=>q) t b|≤(I.card:ℝ)*q := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (b : B) : |disorderedCenterBondField x env src dst (fun _=>q) t b|=
        if (src b=x ∧ dst b≠x)∨(dst b=x ∧ src b≠x) then q else 0 := by
      have hs (a : Bool) : |spin a|=1 := by cases a <;> norm_num [spin]
      by_cases h₁ : src b=x ∧ dst b≠x <;> by_cases h₂ : dst b=x ∧ src b≠x <;>
        simp [disorderedCenterBondField,h₁,h₂,abs_mul,abs_of_nonneg hq,hs]
    simp_rw [h]
    rw [←Finset.sum_filter]
    simp [I,nsmul_eq_mul]
  have hP := disorderedSignedSpatialField_abs pt q hq fixed (t,x)
  have hE := disorderedSignedSpatialField_abs et q hq outer (t,x)
  have hc : ((I.card:ℝ)+(P₀.card:ℝ)+(E₀.card:ℝ))≤4 := by
    exact_mod_cast hDegree
  unfold disorderedCenterLocalField
  apply (abs_add_le _ _).trans
  calc
    _ ≤ ((P₀.card:ℝ)*q+(E₀.card:ℝ)*q)+(I.card:ℝ)*q :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hP hE)) hJ
    _ = ((I.card:ℝ)+(P₀.card:ℝ)+(E₀.card:ℝ))*q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hq
end TFIMCKG
