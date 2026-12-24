module
public import TFIMCKG.OrderedFKMixedMarkUpper
public import TFIMCKG.OrderedFKPoissonCompare

/-! In the original physical Trotter law, each specified marked
cell costs O(1/(M+1)), including temporal deaths. Bounds apply
simultaneously to any finite set of distinct selected mesh cells. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

theorem orderedFK_tanh_le_twice {x : ℝ} (hx : 0≤x) : Real.tanh x≤2*x := by
  have hd : 0<Real.exp x+Real.exp (-x) := by positivity
  have h := Real.add_one_le_exp (-2*x)
  have hs : Real.exp (-2*x)*Real.exp x=Real.exp (-x) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq,div_le_iff₀ hd]
  have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [hs] at h₁
  have h₂ : 0≤(2*x)*Real.exp (-x) := by positivity
  nlinarith only [h₁,h₂]

def orderedFKMeshMarkBit {M : ℕ} : GraphFKEdge V E M→Bool
  | .inl _=>true
  | .inr _=>false

def orderedFKMeshMarkRate {M : ℕ} (J : E→ℝ) (g : ℝ) : GraphFKEdge V E M→ℝ
  | .inl (e,_)=>2*J e
  | .inr _=>4*g

theorem orderedFKMeshMarkUpper_rate (M : ℕ) (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (e : GraphFKEdge V E M) :
    orderedFKPrescribedMarkUpper (graphFKCoupling M J g e) (orderedFKMeshMarkBit e)≤
      orderedFKMeshMarkRate J g e / ((M:ℝ)+1) := by
  cases e with
  | inl p =>
    simp only [orderedFKPrescribedMarkUpper,orderedFKMeshMarkBit,if_true,graphFKCoupling,
      orderedFKMeshMarkRate,Nat.cast_add,Nat.cast_one]
    have h := Real.add_one_le_exp (-2*(J p.1/((M:ℝ)+1)))
    have he : -2*(J p.1/((M:ℝ)+1))=-(2*J p.1/((M:ℝ)+1)) := by ring
    rw [he] at h ⊢
    linarith only [h]
  | inr p =>
    have he := graphMeshTrotterOpen_temporal M J g hg p
    unfold graphMeshTrotterOpen at he
    have ht : Real.exp (-2*graphFKCoupling M J g (.inr p))=Real.tanh (g/((M:ℝ)+1)) := by
      linarith only [he]
    simp only [orderedFKPrescribedMarkUpper,orderedFKMeshMarkBit,Bool.false_eq_true,if_false,
      orderedFKMeshMarkRate,ht]
    have h := orderedFK_tanh_le_twice (div_nonneg hg.le (by positivity : (0:ℝ)≤(M:ℝ)+1))
    calc
      _ ≤ 2*(2*(g/((M:ℝ)+1))) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring

theorem orderedFKMesh_prescribedMarks_probability_le (M : ℕ) (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (S : Finset (GraphFKEdge V E M)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKPrescribedMarks S orderedFKMeshMarkBit w then 1 else 0)≤
      ∏ e∈S, orderedFKMeshMarkRate J g e / ((M:ℝ)+1) := by
  let i := graphFKSrc (M:=M) s
  let j := graphFKDst (M:=M) d
  let U := graphFKCoupling (V:=V) M J g
  have hU := graphFKCoupling_nonneg (V:=V) M J g hg hJ
  let P := orderedFKPrescribedMarks S orderedFKMeshMarkBit
  have hZreg : orderedFKEventMass i j U (fun _=>True)=fkFreePartition i j U := by
    simp [orderedFKEventMass,fkFreePartition]
  have hAvg : fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKPrescribedMarks S orderedFKMeshMarkBit w then (1:ℝ) else 0)=
        orderedFKEventMass i j U P / fkFreePartition i j U := by
    unfold fkFreeAverage orderedFKEventMass
    apply congrArg (· / fkFreePartition i j U)
    apply Finset.sum_congr (by ext w; simp)
    intro w _
    by_cases h : orderedFKPrescribedMarks S orderedFKMeshMarkBit w <;> simp [P,i,j,U,h]
  have hM := orderedFKEventMass_mixedMarks_le i j U hU (fun _=>True) S orderedFKMeshMarkBit
    (fun _ _ _ _=>Iff.rfl)
  simp only [true_and,hZreg] at hM
  rw [hAvg]
  apply (div_le_iff₀ (fkFreePartition_pos i j U hU)).2
  apply hM.trans
  apply mul_le_mul_of_nonneg_right _ (fkFreePartition_pos i j U hU).le
  apply Finset.prod_le_prod₀
  · intro e _
    exact orderedFKPrescribedMarkUpper_nonneg (hU e) _
  · intro e _
    exact orderedFKMeshMarkUpper_rate M J hJ g hg e

end TFIMCKG
