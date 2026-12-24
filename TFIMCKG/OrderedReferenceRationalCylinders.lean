module
public import TFIMCKG.OrderedReferenceSplitMesh
public import Mathlib.Data.NNRat.Lemmas

/-! All finite rational-time observations fit in one verified mesh.
Hence the one actual tagged reference and the product of its two
physical restrictions have identical joint rational cylinder laws. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators NNReal NNRat

abbrev OrderedWorldlineRationalTime := {q : ℚ≥0 // q<1}

theorem orderedFiniteRationalTimes_commonMesh {I : Type*} [Fintype I]
    (q : I→OrderedWorldlineRationalTime) :
    ∃ M : ℕ, ∃ j : I→Fin (M+1),∀ i,orderedWorldlineStepTime M (j i)=((q i).1:ℝ) := by
  let D : ℕ := ∏ i,(q i).1.den
  have hD : 0<D := Finset.prod_pos (fun i _=>(q i).1.den_pos)
  let M := D-1
  have hM : M+1=D := by dsimp [M]; omega
  have hpt (i : I) : ∃ j : Fin (M+1), orderedWorldlineStepTime M j=((q i).1:ℝ) := by
    let u := (q i).1
    have hud : u.den∣D := Finset.dvd_prod_of_mem (fun j=>(q j).1.den) (Finset.mem_univ i)
    obtain ⟨l,hl⟩ := hud
    have hlpos : 0<l := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h,Nat.mul_zero] at hl
      omega
    have hnum : u.num<u.den := by
      have h : (u.num:ℚ≥0)/(u.den:ℚ≥0)<1 := by
        rw [u.num_div_den]
        exact (q i).2
      have hd : 0<(u.den:ℚ≥0) := by exact_mod_cast u.den_pos
      have := (div_lt_one hd).mp h
      exact_mod_cast this
    let j : Fin (M+1) := ⟨u.num*l,by rw [hM,hl]; exact Nat.mul_lt_mul_of_pos_right hnum hlpos⟩
    refine ⟨j,?_⟩
    unfold orderedWorldlineStepTime
    have he : (M:ℝ)+1=((u.den:ℝ)*(l:ℝ)) := by exact_mod_cast hM.trans hl
    change ((u.num*l:ℕ):ℝ)/((M:ℝ)+1)=(u:ℝ)
    rw [he,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast hlpos.ne'),
      show (u.num:ℝ)/(u.den:ℝ)=(u:ℝ) by simpa [NNRat.cast_def] using congrArg (fun x : ℚ≥0=>(x:ℝ)) u.num_div_den]
  exact ⟨M,fun i=>Classical.choose (hpt i),fun i=>Classical.choose_spec (hpt i)⟩

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass (A⊕B)]

def orderedWorldlineSeparatedPath
    (w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B) :
    (A⊕B)→ℝ→Bool :=
  Sum.elim (orderedPoissonWorldlinePath w.1) (orderedPoissonWorldlinePath w.2)

theorem orderedUniformPoissonReference_rationalCylinder_split
    {I : Type*} [Fintype I] (g : ℝ≥0) (site : I→A⊕B) (q : I→OrderedWorldlineRationalTime)
    (F : (I→Bool)→ℝ)
    (hI : Integrable (fun p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
      F (fun i=>orderedWorldlineSeparatedPath p (site i) ((q i).1:ℝ)))
      ((orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g))) :
    (∫ w,F (fun i=>orderedPoissonWorldlinePath w (site i) ((q i).1:ℝ))
      ∂orderedUniformPoissonWorldline (A⊕B) g) =
    (∫ p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B,
      F (fun i=>orderedWorldlineSeparatedPath p (site i) ((q i).1:ℝ))
      ∂(orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g)) := by
  obtain ⟨M,j,hj⟩ := orderedFiniteRationalTimes_commonMesh q
  let W := orderedWorldlineMeshWordJoin (A:=A) (B:=B) M
  let G := fun a => F (fun i=> W a (site i,j i))
  have hMesh (p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B) :
      G (orderedWorldlineRead orderedPoissonWorldlinePath M p.1,
         orderedWorldlineRead orderedPoissonWorldlinePath M p.2) =
        F (fun i=>orderedWorldlineSeparatedPath p (site i) ((q i).1:ℝ)) := by
    unfold G
    congr 1
    funext i
    cases h : site i with
    | inl x =>
      simp only [h,W,orderedWorldlineSeparatedPath,Sum.elim_inl]
      rw [orderedWorldlineMeshWordJoin_left M _ (x,j i)]
      simp [orderedWorldlineRead,hj]
    | inr x =>
      simp only [h,W,orderedWorldlineSeparatedPath,Sum.elim_inr]
      rw [orderedWorldlineMeshWordJoin_right M _ (x,j i)]
      simp [orderedWorldlineRead,hj]
  have hInt : Integrable (fun p : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
      G (orderedWorldlineRead orderedPoissonWorldlinePath M p.1,
         orderedWorldlineRead orderedPoissonWorldlinePath M p.2))
      ((orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g)) := by
    simpa only [hMesh] using hI
  have hs := orderedUniformPoissonMeshWord_split M g G hInt
  simpa only [G,W,Equiv.apply_symm_apply,orderedWorldlineRead,hj,hMesh] using hs

end TFIMCKG
