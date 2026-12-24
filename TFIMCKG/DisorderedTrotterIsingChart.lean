module
public import TFIMCKG.DisorderedIsingPinned
public import TFIMCKG.OrderedTrotterKernel
/-! Physical Trotter configurations are precisely finite ferromagnetic
space-time Ising configurations. The scalar transfer prefactor is
positive and disappears from normalized measures, with no assumption
on the signs of the pinned fields. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedTimeCoupling (δ : ℝ) : ℝ :=
  (Real.log (Real.cosh δ) - Real.log (Real.sinh δ))/2

def disorderedTimePrefactor (δ : ℝ) : ℝ :=
  Real.exp ((Real.log (Real.cosh δ) + Real.log (Real.sinh δ))/2)

theorem disorderedTimeCoupling_nonneg (δ : ℝ) (hδ : 0<δ) : 0≤disorderedTimeCoupling δ := by
  have hc : Real.sinh δ ≤ Real.cosh δ := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-δ)]
  exact div_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn
    (Real.sinh_pos_iff.mpr hδ) (Real.cosh_pos _) hc)) (by norm_num)

theorem disorderedTransfer_eq_Ising (δ : ℝ) (hδ : 0<δ) (a b : Bool) :
    transverseKernelFactor δ a b =
      disorderedTimePrefactor δ * Real.exp (disorderedTimeCoupling δ*spin a*spin b) := by
  unfold disorderedTimePrefactor disorderedTimeCoupling
  rw [←Real.exp_add]
  cases a <;> cases b <;> simp [transverseKernelFactor,spin] <;>
    first
      | rw [show (Real.log (Real.cosh δ) + Real.log (Real.sinh δ))/2 +
            (Real.log (Real.cosh δ) - Real.log (Real.sinh δ))/2 = Real.log (Real.cosh δ) by ring,
          Real.exp_log (Real.cosh_pos _)]
      | rw [show (Real.log (Real.cosh δ) + Real.log (Real.sinh δ))/2 -
            (Real.log (Real.cosh δ) - Real.log (Real.sinh δ))/2 = Real.log (Real.sinh δ) by ring,
          Real.exp_log (Real.sinh_pos_iff.mpr hδ)]
      | rw [show (Real.log (Real.cosh δ) + Real.log (Real.sinh δ))/2 +
            -((Real.log (Real.cosh δ) - Real.log (Real.sinh δ))/2) = Real.log (Real.sinh δ) by ring,
          Real.exp_log (Real.sinh_pos_iff.mpr hδ)]

section Lattice
variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V] {N : ℕ} [NeZero N]

abbrev DisorderedTrotterEdge (V B : Type*) (N : ℕ) :=
  ((Fin N × B) ⊕ (Fin N × V))

def disorderedTrotterSource (src : B→V) : DisorderedTrotterEdge V B N→Fin N×V
  | .inl (t,b) => (t,src b)
  | .inr (t,x) => (t,x)

def disorderedTrotterTarget (dst : B→V) : DisorderedTrotterEdge V B N→Fin N×V
  | .inl (t,b) => (t,dst b)
  | .inr (t,x) => (t+1,x)

def disorderedTrotterCoupling (J : B→ℝ) (δ : ℝ) : DisorderedTrotterEdge V B N→ℝ
  | .inl (_,b) => J b
  | .inr _ => disorderedTimeCoupling δ

theorem disorderedTrotterCoupling_nonneg (J : B→ℝ) (hJ : ∀ b,0≤J b)
    (δ : ℝ) (hδ : 0<δ) (e : DisorderedTrotterEdge V B N) :
    0≤disorderedTrotterCoupling J δ e := by
  cases e with
  | inl t => exact hJ t.2
  | inr _ => exact disorderedTimeCoupling_nonneg δ hδ

def disorderedPhysicalTrotterWeight (src dst : B→V) (J : B→ℝ) (δ : ℝ)
    (h : (Fin N×V)→ℝ) (s : SpinConfig (Fin N×V)) : ℝ :=
  ((∏ t : Fin N,∏ b,Real.exp (J b*spin (s (t,src b))*spin (s (t,dst b)))) *
    (∏ t : Fin N,∏ x : V,transverseKernelFactor δ (s (t,x)) (s (t+1,x)))) *
    Real.exp (∑ i,h i*spin (s i))

theorem disorderedPhysicalTrotterWeight_eq_Ising (src dst : B→V) (J : B→ℝ) (δ : ℝ)
    (hδ : 0<δ) (h : (Fin N×V)→ℝ) (s : SpinConfig (Fin N×V)) :
    disorderedPhysicalTrotterWeight src dst J δ h s =
      disorderedTimePrefactor δ^(N*Fintype.card V) *
      disorderedIsingWeight (disorderedTrotterSource src) (disorderedTrotterTarget dst)
        (disorderedTrotterCoupling J δ) h s := by
  unfold disorderedPhysicalTrotterWeight disorderedIsingWeight fkSpinWeight
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [disorderedTrotterSource,disorderedTrotterTarget,disorderedTrotterCoupling]
  simp_rw [disorderedTransfer_eq_Ising δ hδ,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,←pow_mul]
  rw [Nat.mul_comm (Fintype.card V) N]
  ring

theorem disorderedPhysicalTrotterLaw_eq_Ising (src dst : B→V) (J : B→ℝ) (δ : ℝ)
    (hδ : 0<δ) (h : (Fin N×V)→ℝ) :
    disorderedSpinNormalized (disorderedPhysicalTrotterWeight src dst J δ h) =
      disorderedSpinNormalized (disorderedIsingWeight (disorderedTrotterSource src)
        (disorderedTrotterTarget dst) (disorderedTrotterCoupling J δ) h) := by
  funext s
  unfold disorderedSpinNormalized
  simp_rw [disorderedPhysicalTrotterWeight_eq_Ising src dst J δ hδ h,←Finset.mul_sum]
  rw [mul_div_mul_left]
  exact (pow_pos (Real.exp_pos _) _).ne'

end Lattice
end TFIMCKG
