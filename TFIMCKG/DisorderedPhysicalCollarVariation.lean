module
public import TFIMCKG.DisorderedPhysicalPathFunctional
public import TFIMCKG.DisorderedPinnedGridInfluence
/-! The second variation estimate on the original mesh. A bounded test
throughout a resampled region can be replaced exactly by a bounded
test on its outer collar, so only the collar cardinality is billed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Matrix

variable {L M : ℕ}
local notation "X" => (Fin (M+1)→Bool)

theorem disorderedPhysicalPathFunctional_collar_variation
    (bnd : Boundary) (U : Finset (Site L)) (P D : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val),e⊆U)
    (hD : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val),∀ y : U,
      y.1∈e → y∉P → y∈D)
    (K g : ℝ) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian)
    (F : (U→X)→ℝ) (hF : ∀ u,|F u|≤1) (hSup : disorderedSupported P F) :
    ‖disorderedPhysicalPathFunctional bnd U K g V M F‖≤Real.cosh g^D.card := by
  let t := ((M:ℝ)+1)⁻¹
  let W := disorderedPhysicalCondWeight (M:=M) bnd U P K g t
  let C := disorderedPhysicalExteriorFactor (M:=M) bnd U P K g t V
  let exterior (u : U→X) (j : Fin (M+1)) (z : SpinOutside P) : Bool := u z.1 j
  let w (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :=
     disorderedTransposePath (disorderedPathJoin P a b)
  let test (a : Fin (M+1)→SpinConfig P) := F (w a (fun _ _=>false))
  let next (u : U→X) := disorderedLawMean (fun a=>disorderedWorldlineProb W a (exterior u)) test
  have hExtract (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      exterior (w a b)=b := by
    funext j z
    exact congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.2 z)
      ((spinRegisterSplit P).apply_symm_apply (a j,b j))
  have hTest (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      F (w a b)=test a := by
    apply hSup
    intro y hy
    funext j
    have he (z : Fin (M+1)→SpinConfig (SpinOutside P)) : w a z y j=a j ⟨y,hy⟩ :=
      congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.1 ⟨y,hy⟩)
        ((spinRegisterSplit P).apply_symm_apply (a j,z j))
    rw [he,he]
  have hWpos (a b) : 0≤W a b :=
    disorderedPhysicalCondWeight_nonneg bnd U P K g t hg (by dsimp [t];positivity) a b
  have hQpos (b) : 0<disorderedWorldlineQ W b :=
    disorderedPhysicalCondWeight_Q_pos bnd U P K g t hg (by dsimp [t];positivity) b
  have hNext (u : U→X) : |next u|≤1 := by
    unfold next disorderedLawMean
    calc
      _ ≤ ∑ a,|disorderedWorldlineProb W a (exterior u)*test a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a,disorderedWorldlineProb W a (exterior u) := by
        apply Finset.sum_le_sum
        intro a _
        have hn := disorderedWorldlineProb_nonneg W hWpos a (exterior u)
        rw [abs_mul,abs_of_nonneg hn]
        exact mul_le_of_le_one_right hn (hF _)
      _ = 1 := disorderedWorldlineProb_sum W hQpos (exterior u)
  have hW (u v : U→X) (huv : ∀ y∈D,u y=v y) (a : Fin (M+1)→SpinConfig P) :
      W a (exterior u)=W a (exterior v) := by
    unfold W disorderedPhysicalCondWeight disorderedInteriorWeight
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 3
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.prod_congr rfl
    intro y hy
    congr 1
    let z : U := ⟨y,hSep e he hy⟩
    change (disorderedMeshRegister U).symm (fun _=>false,disorderedPathJoin P a (exterior u) j) y =
      (disorderedMeshRegister U).symm (fun _=>false,disorderedPathJoin P a (exterior v) j) y
    have fixInside (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
        (disorderedMeshRegister U).symm (fun _=>false,disorderedPathJoin P a b j) y=
          disorderedPathJoin P a b j z :=
      congrArg (fun p : SpinConfig (SpinOutside U) × SpinConfig U=>p.2 z)
        ((disorderedMeshRegister U).apply_symm_apply (fun _=>false,disorderedPathJoin P a b j))
    rw [fixInside,fixInside]
    by_cases hz : z∈P
    · have h (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
          disorderedPathJoin P a b j z=a j ⟨z,hz⟩ :=
        congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.1 ⟨z,hz⟩)
          ((spinRegisterSplit P).apply_symm_apply (a j,b j))
      rw [h,h]
    · have h (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
          disorderedPathJoin P a b j z=b j ⟨z,hz⟩ :=
        congrArg (fun q : SpinConfig P × SpinConfig (SpinOutside P)=>q.2 ⟨z,hz⟩)
          ((spinRegisterSplit P).apply_symm_apply (a j,b j))
      rw [h,h]
      exact congrFun (huv z (hD e he z hy hz)) j
  have hSupport : disorderedSupported D next := by
    intro u v huv
    unfold next disorderedLawMean disorderedWorldlineProb disorderedWorldlineQ
    simp_rw [hW u v huv]
  have hEq : disorderedPhysicalPathFunctional bnd U K g V M F =
      disorderedPhysicalPathFunctional bnd U K g V M next := by
    rw [disorderedPhysicalPathFunctional_split bnd U P hSep,disorderedPhysicalPathFunctional_split bnd U P hSep]
    let F₀ (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) := (F (w a b):ℂ)
    change disorderedWorldlineAverage W C F₀=_
    rw [disorderedWorldlineAverage_reproduces W C hQpos F₀]
    congr 1
    funext a b
    simp only [disorderedWorldlineCondition,F₀,hTest,next,disorderedLawMean,
      Complex.ofReal_sum,Complex.ofReal_mul]
    rw [show exterior (disorderedTransposePath (disorderedPathJoin P a b))=b from hExtract a b]
  rw [hEq]
  exact disorderedPhysicalPathFunctional_variation bnd U D K g hg V hV next hNext hSupport

end TFIMCKG
