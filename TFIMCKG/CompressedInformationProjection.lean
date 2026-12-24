module
public import TFIMCKG.ExteriorTiltOptimizer
import all TFIMCKG.EntropyFinite

/-! The faithful information projection onto the actual compressed outside
algebra, including the entire idle reference. An unbounded tilt matching
every exterior test exists and is the unique faithful free-energy minimizer.
No a priori boundedness of the Lagrange multiplier is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {s m : Type*} [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m] [Nonempty m]

def compressedTiltSpace (D B : Finset s) : Submodule ℝ (Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ) where
  carrier := {V|V.IsHermitian ∧ V.trace=0 ∧ compressedExterior D B V}
  zero_mem' := ⟨Matrix.isHermitian_zero,Matrix.trace_zero ..,fun _ _=>Commute.zero_left _⟩
  add_mem' := by
    intro A C ⟨hA,hT,hE⟩ ⟨hC,hU,hF⟩
    exact ⟨hA.add hC,by rw [Matrix.trace_add,hT,hU,add_zero],fun X hX=>(hE X hX).add_left (hF X hX)⟩
  smul_mem' := by
    intro r A ⟨hA,hT,hE⟩
    exact ⟨hA.smul (by simp [IsSelfAdjoint]),by rw [Matrix.trace_smul,hT,smul_zero],fun X hX=>(hE X hX).smul_left r⟩

def compressedMomentsMatch (D B : Finset s) (ρ γ : FaithfulDensityMatrix (SpinConfig D×m)) : Prop :=
  ∀A : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ,A.IsHermitian → compressedExterior D B A →
    ((ρ.matrix-γ.matrix)*A).trace.re=0

theorem compressedMomentsMatch_of_centered (D B : Finset s) (ρ γ : FaithfulDensityMatrix (SpinConfig D×m))
    (h : ∀A:compressedTiltSpace (m:=m) D B,((ρ.matrix-γ.matrix)*(A:Matrix _ _ ℂ)).trace.re=0) :
    compressedMomentsMatch D B ρ γ := by
  intro A hA hExt
  let d : ℝ := Fintype.card (SpinConfig D×m)
  have hd : d≠0 := by dsimp only [d];positivity
  let t := A.trace.re/d
  let Z := t • (1 : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ)
  have hZ : Z.IsHermitian := Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  have hE : compressedExterior D B Z := fun X _=>(Commute.one_left (physicalIdleEmbedding X)).smul_left t
  have htr : (A.trace.re:ℂ)=A.trace := by
    apply Complex.conj_eq_iff_re.mp
    change star A.trace=A.trace
    rw [← Matrix.trace_conjTranspose,hA.eq]
  have heq : Z.trace=A.trace := by
    rw [←htr]
    dsimp only [Z];rw [Matrix.trace_smul,Matrix.trace_one,Complex.real_smul]
    change ((A.trace.re/d:ℝ):ℂ)*(Fintype.card (SpinConfig D×m):ℂ)=(A.trace.re:ℂ)
    rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,show (A.trace.re / d * (Fintype.card (SpinConfig D×m):ℝ))=A.trace.re by exact div_mul_cancel₀ _ hd]
  have hmem : A-Z∈compressedTiltSpace (m:=m) D B :=
    ⟨hA.sub hZ,by rw [Matrix.trace_sub,heq,sub_self],fun X hX=>(hExt X hX).sub_left (hE X hX)⟩
  have hh := h ⟨A-Z,hmem⟩
  change ((ρ.matrix-γ.matrix)*(A-t • 1)).trace.re=0 at hh
  simpa only [mul_sub,Matrix.trace_sub,Complex.sub_re,Matrix.mul_smul,mul_one,Matrix.trace_smul,
    ρ.trace_one,γ.trace_one,sub_self,smul_zero,Complex.zero_re,sub_zero] using hh

/-- Exact form of Proposition 4.6 for a prescribed faithful *joint*
state: all exterior moments agree, Pythagoras holds for every faithful
competitor of that marginal, and equality determines the unique optimizer. -/
theorem compressedExterior_information_projection (D B : Finset s) (ρ : FaithfulDensityMatrix (SpinConfig D×m))
    {Q : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ} (hQ : Q.IsHermitian) :
    ∃V,∃hV : V.IsHermitian, compressedExterior D B V ∧
      let γ := gibbsDensity (Q+V) (hQ.add hV)
      let σ := gibbsDensity Q hQ
      compressedMomentsMatch D B ρ γ ∧
        ∀τ : FaithfulDensityMatrix (SpinConfig D×m), compressedMomentsMatch D B ρ τ →
        umegakiEntropy τ σ-umegakiEntropy γ σ=umegakiEntropy τ γ ∧
        umegakiEntropy γ σ≤umegakiEntropy τ σ ∧
        (umegakiEntropy γ σ=umegakiEntropy τ σ ↔ γ.matrix=τ.matrix) := by
  let S := compressedTiltSpace (m:=m) D B
  have hs (V) (h : V∈S) : V.IsHermitian ∧ V.trace=0 := ⟨h.1,h.2.1⟩
  obtain ⟨V,hmatch⟩ := exteriorTilt_exists_match ρ hQ S hs
  let F : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ := V.val
  have hF : F.IsHermitian := (hs _ V.2).1
  have hf : compressedExterior D B F := V.2.2.2
  refine ⟨F,hF,hf,?_⟩
  intro γ σ
  have hm : compressedMomentsMatch D B ρ γ := compressedMomentsMatch_of_centered D B ρ γ hmatch
  refine ⟨hm,?_⟩
  intro τ ht
  have h1 := hm F hF hf
  have h2 := ht F hF hf
  have h3 : ((τ.matrix-γ.matrix)*F).trace.re=0 := by
    simp only [sub_mul,Matrix.trace_sub,Complex.sub_re] at *
    linarith only [h1,h2]
  have he := (relativeEntropy_tilt_projection τ hQ hF h3).1
  change umegakiEntropy τ σ-umegakiEntropy γ σ=umegakiEntropy τ γ at he
  refine ⟨he,by linarith [umegakiEntropy_nonneg τ γ],?_⟩
  constructor
  · intro h;exact ((umegakiEntropy_eq_zero_iff τ γ).mp (by linarith)).symm
  · intro h; have h0 := (umegakiEntropy_eq_zero_iff τ γ).mpr h.symm;linarith

end TFIMCKG
