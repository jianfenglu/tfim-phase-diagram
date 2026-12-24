module
public import TFIMCKG.DisorderedPhysicalPathFunctional
public import TFIMCKG.DisorderedPhysicalLocalResponse
public import TFIMCKG.DisorderedPinnedGridInfluence
/-! Conditional reintegration for the actual complex physical path law.
Free sites are all the sites in the resampling ball not already pinned
by the current test. No monotonicity is assumed of the exterior
perturbation; independence is proved by the exact complex factorization. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Matrix

variable {L M : ℕ}
local notation "X" => (Fin (M+1)→Bool)

theorem disorderedPhysicalPathFunctional_resample
    (bnd : Boundary) (U : Finset (Site L)) (P : Finset U) (x : P)
    (T D : Finset U) (hT : ∀ y∈T,y∉P)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val),e⊆U)
    (K g : ℝ) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U))
    (baseline : U→X) (F : (U→X)→ℝ) (hF : disorderedSupported (insert x.1 T) F)
    (Q : (T→X)→(D→X)→X→ℝ)
    (hLink : ∀ (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)),
      let t := ((M:ℝ)+1)⁻¹
      let u := disorderedTransposePath (disorderedPathJoin P a b)
      disorderedFiniteMarginal
        (fun z=>disorderedWorldlineProb (disorderedPhysicalCondWeight bnd U P K g t) z b)
        (fun z j=>z j x) = Q (disorderedRestrict T u) (disorderedRestrict D u)) :
    disorderedPhysicalPathFunctional bnd U K g V M F=
    disorderedPhysicalPathFunctional bnd U K g V M
      (fun u=>disorderedResampleReadout Q (fun q a=>F (disorderedFillLocalTest T x.1 baseline q a))
        (disorderedRestrict T u) (disorderedRestrict D u)) := by
  let t := ((M:ℝ)+1)⁻¹
  let W := disorderedPhysicalCondWeight (M:=M) bnd U P K g t
  let C := disorderedPhysicalExteriorFactor (M:=M) bnd U P K g t V
  let w (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :=
    disorderedTransposePath (disorderedPathJoin P a b)
  let H (q : T→X) (v : X) := F (disorderedFillLocalTest T x.1 baseline q v)
  let f (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :=
    (F (w a b):ℂ)
  have hRest (a z : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      disorderedRestrict T (w a b)=disorderedRestrict T (w z b) := by
    funext y j
    change disorderedPathJoin P a b j y.1=disorderedPathJoin P z b j y.1
    let u : SpinOutside P := ⟨y.1,hT _ y.2⟩
    have he (v : Fin (M+1)→SpinConfig P) :
        disorderedPathJoin P v b j y.1=b j u :=
      congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.2 u)
        ((spinRegisterSplit P).apply_symm_apply (v j,b j))
    rw [he,he]
  have hCenter (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      w a b x.1=(fun j=>a j x) := by
    funext j
    exact congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.1 x)
      ((spinRegisterSplit P).apply_symm_apply (a j,b j))
  have hFTest (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      f a b=(H (disorderedRestrict T (w a b)) (fun j=>a j x):ℂ) := by
    change (F (w a b):ℂ)=(F (disorderedFillLocalTest T x.1 baseline
      (disorderedRestrict T (w a b)) (fun j=>a j x)):ℂ)
    congr 1
    apply hF
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · simpa only [disorderedFillLocalTest,ite_true] using hCenter a b
    · have hne : y≠x.1 := fun h=>hT y hy (h.symm ▸ x.2)
      simp [disorderedFillLocalTest,hne,hy,disorderedRestrict]
  have hCond (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      disorderedWorldlineCondition W f b=
      (disorderedResampleReadout Q H (disorderedRestrict T (w a b)) (disorderedRestrict D (w a b)):ℂ) := by
    unfold disorderedWorldlineCondition disorderedResampleReadout
    simp_rw [hFTest,←hRest a _ b,←Complex.ofReal_mul,←Complex.ofReal_sum]
    rw [← hLink a b,disorderedLawMean_marginal]
    rfl
  rw [disorderedPhysicalPathFunctional_split bnd U P hSep,
    disorderedPhysicalPathFunctional_split bnd U P hSep]
  change disorderedWorldlineAverage W C f=_
  rw [disorderedWorldlineAverage_reproduces W C
    (disorderedPhysicalCondWeight_Q_pos bnd U P K g t hg (by dsimp [t]; positivity)) f]
  congr 1
  funext a b
  exact hCond a b

end TFIMCKG
