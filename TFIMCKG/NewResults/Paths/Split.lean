module

public import TFIMCKG.NewResults.Paths.Chain
public import TFIMCKG.DisorderedWorldlineConditional

/-! Interior and exterior trajectory coordinates for L5908. The seam
matrix is the identity on the interior tensor factor, so all interior
pieces match. The exterior matrix is arbitrary. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m N : ℕ}

def meshJoin (S : Finset ι) (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N) :
    MeshChain ι m N := fun j => disorderedPathJoin S (u j) (v j)

def meshSplitEquiv (S : Finset ι) (m N : ℕ) :
    MeshChain ι m N ≃ MeshChain S m N × MeshChain (SpinOutside S) m N :=
  (Equiv.piCongrRight fun _ => disorderedPathJoinEquiv S N).trans
    (Equiv.arrowProdEquivProdArrow (Fin m) _ _)

theorem sum_meshJoin (S : Finset ι) (f : MeshChain ι m N → ℂ) :
    ∑ z, f z = ∑ v : MeshChain (SpinOutside S) m N, ∑ u, f (meshJoin S u v) := by
  rw [← Equiv.sum_comp (meshSplitEquiv S m N).symm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype ι] in
theorem meshEnds_join (S : Finset ι) (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N)
    (y : SpinConfig ι) (j : Fin (m+1)) :
    spinRegisterSplit S (meshEnds y (meshJoin S u v) j) =
      (meshEnds (spinRegisterSplit S y).1 u j, meshEnds (spinRegisterSplit S y).2 v j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [meshEnds]
  · simp [meshEnds, meshJoin, disorderedPathJoin]

theorem meshSeams_join (S : Finset ι) (V : SpinCutMatrix (SpinOutside S))
    (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig ι) :
    meshSeams (spinEmbedExterior S V) (meshJoin S u v) y x =
      meshSeams 1 u (spinRegisterSplit S y).1 (spinRegisterSplit S x).1 *
      meshSeams V v (spinRegisterSplit S y).2 (spinRegisterSplit S x).2 := by
  have he : meshEnds y (meshJoin S u v) (Fin.last m) = x ↔
      meshEnds (spinRegisterSplit S y).1 u (Fin.last m) = (spinRegisterSplit S x).1 ∧
      meshEnds (spinRegisterSplit S y).2 v (Fin.last m) = (spinRegisterSplit S x).2 := by
    rw [← (spinRegisterSplit S).injective.eq_iff, meshEnds_join, Prod.ext_iff]
  unfold meshSeams
  simp only [spinEmbedExterior_entries, meshEnds_join, he]
  simp only [meshJoin, disorderedPathJoin, Equiv.apply_symm_apply]
  rw [mul_mul_mul_comm _ _ (∏ j : Fin m, V _ _) _]
  split_ifs <;> simp_all
  rw [← Finset.prod_mul_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem meshRead_congr (B : Finset ι) {u v : MeshTrajectory ι N}
    (h : ∀ j (i : B), u j i = v j i) : meshRead B u = meshRead B v := by
  apply Prod.ext
  · funext i
    exact h _ _
  · funext j i
    simp only [meshRead, meshDiff, h]

omit [Fintype ι] in
/-- Decode each observed trajectory independently of all other sites. -/
def meshCode (B : Finset ι) (N : ℕ) : MeshTrajectory B N ≃ MeshRecord B N :=
  Equiv.ofBijective (fun z => (z (Fin.last N),
      fun j i => Bool.xor (z j.castSucc i) (z j.succ i))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro u v h
      obtain ⟨h₀,hd⟩ := Prod.mk.inj h
      funext t i
      induction t using Fin.reverseInduction with
      | last => exact congrFun h₀ i
      | cast j ih =>
        have hxor : Bool.xor (u j.castSucc i) (u j.succ i) =
            Bool.xor (v j.castSucc i) (v j.succ i) := congrFun (congrFun hd j) i
        rw [ih] at hxor
        exact Bool.xor_left_inj.mp hxor
    · simp only [MeshTrajectory, MeshRecord, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, pow_succ'])

omit [Fintype ι] in
theorem meshCode_read (B : Finset ι) (z : MeshTrajectory ι N) :
    (meshCode B N).symm (meshRead B z) = fun t (i : B) => z t i.val :=
  (meshCode B N).symm_apply_apply (fun t (i : B) => z t i.val)

/-- Read a subset of the interior without consulting the exterior array. -/
def meshInteriorRead {A S : Finset ι} (h : A ⊆ S) (u : MeshChain S m N) :
    Fin m → MeshRecord A N :=
  fun j => meshCode A N (fun t i => u j t ⟨i, h i.property⟩)

omit [Fintype ι] in
theorem meshRead_join_interior {A S : Finset ι} (h : A ⊆ S)
    (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N) :
    meshRead A ∘ meshJoin S u v = meshInteriorRead h u := by
  funext j
  apply (meshCode A N).symm.injective
  rw [Function.comp_apply, meshCode_read, meshInteriorRead, Equiv.symm_apply_apply]
  funext t i
  exact congrArg (fun p => p.1 ⟨i,h i.property⟩)
    ((spinRegisterSplit S).apply_symm_apply (u j t,v j t))

/-- Extend observed exterior values by a fixed spin. Only coordinates
on the ring will enter an interior transfer. -/
def meshProfile (S B : Finset ι) (w : Fin m → MeshRecord B N) :
    MeshChain (SpinOutside S) m N :=
  fun j t i => if hi : i.val ∈ B then (meshCode B N).symm (w j) t ⟨i,hi⟩ else false

omit [Fintype ι] in
theorem meshProfile_join (S B : Finset ι)
    (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N)
    (j : Fin m) (t : Fin (N+1)) (i : SpinOutside S) (hi : i.val ∈ B) :
    meshProfile S B (meshRead B ∘ meshJoin S u v) j t i = v j t i := by
  simp only [meshProfile, Function.comp_apply, meshCode_read, dite_eq_left hi]
  exact congrArg (fun p => p.2 i)
    ((spinRegisterSplit S).apply_symm_apply (u j t,v j t))

def meshExteriorRead (S B : Finset ι) (v : MeshChain (SpinOutside S) m N) :
    Fin m → MeshRecord B N :=
  meshRead B ∘ meshJoin S (fun _ _ _ => false) v

omit [Fintype ι] in
theorem meshRead_join_exterior {S B : Finset ι} (h : Disjoint B S)
    (u : MeshChain S m N) (v : MeshChain (SpinOutside S) m N) :
    meshRead B ∘ meshJoin S u v = meshExteriorRead S B v := by
  funext j
  refine meshRead_congr B fun t i => ?_
  let k : SpinOutside S := ⟨i.val, Finset.disjoint_left.mp h i.property⟩
  have H (z : MeshChain S m N) : meshJoin S z v j t i = v j t k :=
    congrArg (fun p => p.2 k) ((spinRegisterSplit S).apply_symm_apply (z j t, v j t))
  exact (H u).trans (H _).symm

end TFIMCKG
