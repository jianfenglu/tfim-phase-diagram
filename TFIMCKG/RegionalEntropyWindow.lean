module
public import TFIMCKG.FaithfulRegionalEvolution
import all TFIMCKG.RegionalDuhamel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Entropy along the actual state semigroup, including the low-production
time selection in the short terminal window of Lemmas 5.7 and 5.8. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

omit [Nonempty n] in
theorem gaussianStateEvolution_hasDerivAt {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (ρ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s=>gaussianStateEvolution hQ p s ρ)
      (gaussianGenerator hQ p (gaussianStateEvolution hQ p t ρ)) t := by
  let L := (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap
  have he (s : ℝ) : gaussianStateEvolution hQ p s ρ=NormedSpace.exp (s • L) ρ := by
    rw [gaussianStateEvolution_eq_physical_exp];congr 2
  have hcomm : Commute (t • L) L := by
    change (t • L)*L=L*(t • L)
    ext1 A;change t • (L (L A))=L (t • L A)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) t (L A),map_smul]
    rfl
  have hc := DFunLike.congr_fun hcomm.exp_left.eq ρ
  change NormedSpace.exp (t • L) (L ρ)= L (NormedSpace.exp (t • L) ρ) at hc
  simp_rw [he]
  change HasDerivAt _ (L (NormedSpace.exp (t • L) ρ)) t
  rw [←hc]
  exact dExpEval_deriv L ρ t

theorem gaussianFaithfulEvolution_hasDerivWithinAt {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt (fun s=>(gaussianFaithfulEvolution hQ p hp ρ s).matrix)
      (gaussianGenerator hQ p (gaussianFaithfulEvolution hQ p hp ρ t).matrix) (Ici 0) t := by
  change HasDerivWithinAt (fun s=>gaussianStateEvolution hQ p (max 0 s) ρ.matrix)
    (gaussianGenerator hQ p (gaussianStateEvolution hQ p (max 0 t) ρ.matrix)) _ _
  rw [max_eq_right ht]
  exact (gaussianStateEvolution_hasDerivAt hQ p ρ.matrix t).hasDerivWithinAt.congr
    (fun x hx=>by rw [max_eq_right hx]) (by rw [max_eq_right ht])

theorem gaussianFaithfulEvolution_entropy_hasDerivWithinAt {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    {t : ℝ} (ht : 0≤t) :
    HasDerivWithinAt (fun s=>umegakiEntropy (gaussianFaithfulEvolution hQ p hp ρ s) (gibbsDensity Q hQ))
      (-gaussianEntropyProduction hQ p (gaussianFaithfulEvolution hQ p hp ρ t)) (Ici 0) t :=
  hasDerivWithinAt_umegakiEntropy_gaussian hQ p (gaussianFaithfulEvolution_hasDerivWithinAt hQ p hp ρ ht)

/-- The CKG entropy-production to regional Dirichlet-energy comparison is
explicit. No dynamical solution, differentiation, or integration oracle is
required. The clock interval may start at zero. -/
theorem gaussianFaithfulEvolution_exists_low_energy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (E : FaithfulDensityMatrix n→ℝ) (c : ℝ)
    (hE : ∀η,c*E η≤gaussianEntropyProduction hQ p η) {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    ∃s∈Ioo a b, (b-a)*(c*E (gaussianFaithfulEvolution hQ p hp ρ s)) ≤
      umegakiEntropy (gaussianFaithfulEvolution hQ p hp ρ a) (gibbsDensity Q hQ) ∧
      (b-a)*(c*E (gaussianFaithfulEvolution hQ p hp ρ s)) ≤
        Real.log (Fintype.card n : ℝ)+2*‖Q‖ := by
  let S := gaussianFaithfulEvolution hQ p hp ρ
  let D := fun s=>umegakiEntropy (S s) (gibbsDensity Q hQ)
  let I := fun s=>gaussianEntropyProduction hQ p (S s)
  have h (x : ℝ) (hx : 0≤x) : HasDerivWithinAt D (-I x) (Ici 0) x :=
    gaussianFaithfulEvolution_entropy_hasDerivWithinAt hQ p hp ρ hx
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope D (fun x=>-I x) hab
    (fun x hx=>(h x (ha.trans hx.1)).continuousWithinAt.mono (fun z hz=>ha.trans hz.1))
    (fun x hx=>(h x (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1)))
  have he := (eq_div_iff (sub_pos.mpr hab).ne').mp hm
  have hb := umegakiEntropy_nonneg (S b) (gibbsDensity Q hQ)
  have h₁ := mul_le_mul_of_nonneg_left (hE (S s)) (sub_pos.mpr hab).le
  have h₂ : (b-a)*(c*E (S s))≤D a := by
    change (b-a)*(c*E (S s))≤(b-a)*I s at h₁
    change 0≤D b at hb
    linarith
  exact ⟨s,hs,h₂,h₂.trans (umegakiEntropy_gibbsDensity_le_log_card_add_two_norm _ _ _)⟩

end TFIMCKG
