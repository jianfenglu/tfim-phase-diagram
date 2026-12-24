module
public import TFIMCKG.DisorderedWholePathInfluence
/-! Exact finite disintegration of a nonnegative pinned Gibbs law
into its normalized external marginal and the actual tilted centre
column. The exterior partition is retained in the mixing measure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {m n : ℕ} [NeZero m]
local notation "Fine" => (Fin (m*(n+1))→Bool)

theorem disorderedColumnDLR_of_factor {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (δ : ℝ) (hδ : 0<δ) (a : Ω→Fin (m*(n+1))→ℝ) (C : Ω→ℝ) (hC : ∀ e,0<C e)
    (W : Ω×Fine→ℝ) (hW : ∀ e v,W (e,v)=C e*disorderedColumnTiltedWeight δ (a e) v) :
    let joint := fun z : Ω×Fine => W z/(∑ q,W q)
    let p := disorderedFiniteMarginal joint Prod.fst
    disorderedFiniteLaw p ∧
      disorderedFiniteMarginal joint Prod.snd = disorderedColumnMixture p δ a := by
  intro joint p
  have hWpos (z : Ω×Fine) : 0<W z := by
    rw [hW]; exact mul_pos (hC _) (disorderedColumnWeight_pos δ hδ _ _)
  have hTot : 0<(∑ q,W q) := Finset.sum_pos (fun q _=>hWpos q)
    ⟨(Classical.choice inferInstance,fun _=>false),Finset.mem_univ _⟩
  have hJoint : disorderedFiniteLaw joint := by
    constructor
    · exact fun q=>div_nonneg (hWpos q).le hTot.le
    · unfold joint
      rw [←Finset.sum_div,div_self hTot.ne']
  have hRow (e : Ω) : p e=∑ v : Fine,joint (e,v) := by
    unfold p disorderedFiniteMarginal
    rw [Fintype.sum_prod_type]
    have h (x : Ω) : (∑ v : Fine,if x=e then joint (x,v) else 0)=
        if x=e then ∑ v : Fine,joint (x,v) else 0 := by
      by_cases hx : x=e <;> simp [hx]
    simp_rw [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hLaw : disorderedFiniteLaw p := by
    constructor
    · intro e;rw [hRow]; exact Finset.sum_nonneg (fun v _=>hJoint.1 _)
    · simp_rw [hRow,←Fintype.sum_prod_type]; exact hJoint.2
  refine ⟨hLaw,?_⟩
  have hPoint (e : Ω) (v : Fine) : joint (e,v)=p e*disorderedColumnLaw δ (a e) v := by
    rw [hRow]
    unfold joint disorderedColumnLaw
    simp_rw [hW,←Finset.sum_div,←Finset.mul_sum]
    have hZ : (∑ v : Fine,disorderedColumnTiltedWeight δ (a e) v) ≠0 :=
      (Finset.sum_pos (fun _ _=>disorderedColumnWeight_pos δ hδ _ _) ⟨fun _=>false,Finset.mem_univ _⟩).ne'
    field_simp
  funext v
  unfold disorderedFiniteMarginal disorderedColumnMixture
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single v]
  · simpa using hPoint e v
  · intro w _ hne
    simp [hne]
  · simp

end TFIMCKG
