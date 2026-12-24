module

public import TFIMCKG.NewResults.Queries.Mesh
public import TFIMCKG.NewResults.Paths.Return

/-!
# Evaluating a local test by the actual signed functional

After decoding a subset of the exterior rods it is immaterial how the
others are filled. This is used entry by entry with a common subset, so
the norm is bounded by the variation on this same subset (L.5, L.9).
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {m N L : ℕ} {A B S : Finset (Site L)} {ι : Type*}

/-- Restricting a record and then decoding agrees with decoding and
restricting all time slices. -/
theorem meshRecordRods_forget [DecidableEq ι] {A B : Finset ι} (hA : A ⊆ B)
    (w : Fin m → MeshRecord B N) (i : ↥A) :
    meshRecordRods A m N (meshForget hA ∘ w) i =
      meshRecordRods B m N w ⟨i,hA i.property⟩ := by
  funext j k
  have h : (meshCode A N).symm (meshForget hA (w j)) =
      fun t => meshRestrict hA ((meshCode B N).symm (w j) t) := by
    apply (meshCode A N).symm_apply_eq.mpr
    conv_lhs => rw [← (meshCode B N).apply_symm_apply (w j)]
    rfl
  exact congrFun (congrFun h k) i

def meshReadout (y₀ : MeshRod m N) (f : MeshQuery S B m N → ℂ) (w : Fin m → MeshRecord B N) :
    SpinCutMatrix (Site L) :=
  Matrix.of fun y x => f (meshQueryStart S y₀ w y x)

def meshQueryMap (S B : Finset (Site L)) (y₀ : MeshRod m N) (R E T : SpinCutMatrix (Site L)) :
    (MeshQuery S B m N → ℂ) →ₗ[ℝ] EuclideanSpace ℂ (MeshEndpoints L) where
  toFun f := gaussianVectorizeEquiv _ (signedMeshTest R (meshMark B E T) (meshReadout y₀ f))
  map_add' := by
    intro f g
    rw [← map_add]
    congr 1
    ext y x
    simp only [meshReadout, signedMeshTest, Matrix.sum_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Pi.add_apply, add_mul, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    rw [RingHom.id_apply, ← LinearMapClass.map_smul_of_tower, ← signedMeshTest_smul]
    rfl

theorem meshQueryMap_conditional (b : Boundary) (K g h : ℝ)
    (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (B : Finset (Site L)) (y₀ : MeshRod m N) (R E T : SpinCutMatrix (Site L))
    (hA : A ⊆ S) (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) :
    meshQueryMap S B y₀ R E T (resetKernel (meshQueryWeight b K g h S B) y₀ ∅
      (meshAddresses hA) (meshQueryTest B hA f)) =
    gaussianVectorizeEquiv _ (signedMeshTest R (meshMark B E T)
      (meshConditional b K g h hA f)) := by
  have eq : meshReadout y₀ (resetKernel (meshQueryWeight b K g h S B) y₀ ∅
      (meshAddresses hA) (meshQueryTest B hA f)) = meshConditional b K g h hA f := by
    funext w
    ext y x
    exact meshQueryTest_conditional b K g h hg hh hm hN y₀ hA f w y x
  change gaussianVectorizeEquiv _ (signedMeshTest R (meshMark B E T) (meshReadout y₀ _)) = _
  rw [eq]

theorem meshQueryMap_le (y₀ : MeshRod m N) (R E T : SpinCutMatrix (Site L)) (hA : A ⊆ B)
    {f : MeshQuery S B m N → ℂ} (hf : queryLocal (meshAddresses hA) f) :
    ‖meshQueryMap S B y₀ R E T f‖ ≤ signedMeshVariation m R (meshMark A E T (N := N)) := by
  let extend (v : Fin m → MeshRecord A N) (i : ↥B) :=
    if h : i.val ∈ A then meshRecordRods A m N v ⟨i,h⟩ else y₀
  let g (v : Fin m → MeshRecord A N) : SpinCutMatrix (Site L) :=
    Matrix.of fun y x => f ((y,x), extend v, fun _ => y₀)
  have eq : meshReadout y₀ f = fun w => g (meshForget hA ∘ w) := by
    funext w
    ext y x
    unfold meshReadout g
    simp only [Matrix.of_apply]
    refine hf.2 _ _ rfl rfl fun i hi => ?_
    have h := mem_meshAddresses.mp hi
    change meshRecordRods B m N w i = extend (meshForget hA ∘ w) i
    unfold extend
    rw [dite_eq_left h, meshRecordRods_forget]
  change ‖gaussianVectorizeEquiv _ (signedMeshTest R (meshMark B E T) (meshReadout y₀ f))‖ ≤ _
  rw [eq, meshMark_test_forget]
  exact signedMeshTest_le_variation _ _ _ (fun _ _ _ => hf.1 _)

/-- The smaller set and the original full ring are evaluated with the
same signed factors. The charge for a local test uses the better of the two. -/
theorem meshQueryMap_local (y₀ : MeshRod m N) (R E T : SpinCutMatrix (Site L))
    {U : Finset ↥B} {f : MeshQuery S B m N → ℂ} (hf : queryLocal U f) :
    ∃ A : Finset (Site L), A ⊆ B ∧ A.card = U.card ∧
      ‖meshQueryMap S B y₀ R E T f‖ ≤ signedMeshVariation m R (meshMark A E T (N := N)) := by
  let A := U.map (Function.Embedding.subtype (· ∈ B))
  have ha : A ⊆ B := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hU : meshAddresses ha = U := by
    ext i
    rw [mem_meshAddresses, Finset.mem_map]
    constructor
    · rintro ⟨j,hj,h⟩
      exact Subtype.ext (show j.val = i.val from h) ▸ hj
    exact fun hi => ⟨i,hi,rfl⟩
  refine ⟨A,ha,Finset.card_map _,meshQueryMap_le y₀ R E T ha ?_⟩
  rwa [hU]

/-- Interpolate the two bounds on the very same functional. The additive
term is carried through with coefficient one, including on an empty record. -/
theorem meshQueryMap_control (S B : Finset (Site L)) (y₀ : MeshRod m N) (R E T : SpinCutMatrix (Site L))
    {C a u D θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hcost : θ*C ≤ a) (hD : 0 ≤ D)
    (hcrude : ∀ A : Finset (Site L), signedMeshVariation m R (meshMark A E T (N := N)) ≤
      Real.exp (C * (A.card + 1)))
    (hfull : signedMeshVariation m R (meshMark B E T (N := N)) ≤ Real.exp (C+u) + D) :
    queryControl queryLocal a (Real.exp (C+(1-θ)*u)) D (meshQueryMap S B y₀ R E T) := by
  intro U f hf
  obtain ⟨A,hA,hcard,hle⟩ := meshQueryMap_local y₀ R E T hf
  have ha := hle.trans (hcrude A)
  rw [hcard] at ha
  have hb := (hle.trans (meshMark_variation_mono hA m N R E T)).trans hfull
  rw [← Real.exp_add]
  have hc := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) U.card)
  rcases le_total u (C * U.card) with h | h
  · refine hb.trans (add_le_add_left (Real.exp_le_exp.mpr ?_) D)
    linarith only [mul_le_mul_of_nonneg_left h hθ, hc]
  refine ha.trans ((Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right hD))
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ'), hc]

/-- The dual form of the query estimate needed to shrink one ring. The
test on A may use all global endpoints. Neither cost depends on their values. -/
theorem meshConditional_signed_control (b : Boundary) (o : Site L) (r : ℕ)
    (K g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (R E T : SpinCutMatrix (Site L)) {t : ℕ} {δ : ℝ} (ht : 1 ≤ t)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / (16 * (queryDegree t : ℝ)))
    (hshell : QueryShellControl b S (rodBoxRing b o r) t δ
      (meshQueryWeight b K g h S (rodBoxRing b o r) (m := m) (N := N)))
    {w : ℕ} {ε C D u θ : ℝ} (hw : ∀ k ≥ w, queryWeight (queryDegree t) t k ≤ Real.exp ε)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hcost : θ*C ≤ queryRate (queryDegree t)) (hD : 0 ≤ D)
    (hcrude : ∀ J : Finset (Site L), signedMeshVariation m R (meshMark J E T (N := N)) ≤
      Real.exp (C * (J.card + 1)))
    (hfull : signedMeshVariation m R (meshMark (rodBoxRing b o r) E T (N := N)) ≤
      Real.exp (C+u) + D)
    (hA : A ⊆ S) (hsep : ∀ i ∈ A, w ≤ r - rodBoxDistance b o i)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) (hf : ∀ v y x, ‖f v y x‖ ≤ 1) :
    ‖gaussianVectorizeEquiv _ (signedMeshTest R (meshMark (rodBoxRing b o r) E T)
      (meshConditional b K g h hA f))‖ ≤ Real.exp (C + (1-θ)*u + ε*A.card) + D := by
  let y₀ : MeshRod m N := fun _ _ => false
  have hC := meshQueryMap_control S (rodBoxRing b o r) y₀ R E T hθ hθ' hcost hD hcrude hfull
  have H := hshell.transfer (meshQueryWeight_nonneg b K g h hg hh S _) y₀ ht hδ hsmall
    hw (meshAddresses hA) (fun i hi => hsep _ (mem_meshAddresses.mp hi))
    (Real.exp_pos _).le hD _ hC _ (meshQueryTest_local _ hA f hf)
  rw [meshQueryMap_conditional b K g h hg hh hm hN, card_meshAddresses, ← Real.exp_add] at H
  exact H

end TFIMCKG
