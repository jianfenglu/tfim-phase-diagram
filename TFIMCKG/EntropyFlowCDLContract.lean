module
public import TFIMCKG.EntropyFlowRotationDerivative
public import TFIMCKG.RegionalPairIntegral

/-! Precisely scoped citation interface for CDL Lemma C.3, equations
(C.27)--(C.28), unrescaled with n = 5. No global or transport entropy
bound is admitted through this interface. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-- One dimension-independent single-pair estimate. The time integrals
are separate because the positive product of the two scalar endpoint
norms factorizes its double integral. No site or Kraus label enters the
constant, and entropyEndpointIntegral supplies the power five. -/
def EntropyFlowCDLSinglePairBound (c : ℝ) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (Y H C : Matrix n n ℂ),
    Y.IsHermitian → ‖gaussianVectorizeEquiv n Y‖=1 → H.IsHermitian → Cᴴ=-C →
    let Ω := gibbsSqrt Q hQ
    ∀ D : (Matrix n n ℂ×Matrix n n ℂ)→L[ℝ]ℝ,
      HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω) →
      |D (H*Y*C-C*Y*H,H*Ω*C-C*Ω*H)|≤
        c*entropyEndpointIntegral hQ H Y*entropyEndpointIntegral hQ C Y

end TFIMCKG
