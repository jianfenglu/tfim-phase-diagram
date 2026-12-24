module
public import TFIMCKG.CriticalSeparatedGap
import all TFIMCKG.PhysicalCellSweep
/-! Compact-coupling uniformity of the literal site parent, physical sweep
and separated-signal test. The light-cone speed and Gaussian cut constants
use a common upper bound on both couplings before choosing the filter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Polynomial
open scoped BigOperators Matrix InnerProductSpace CStarAlgebra ComplexOrder
theorem criticalWindow_uniform_cut (M : ℝ) (hM : 0≤M) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧
      ∀ (K g : ℝ), max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (i : Site L) (r : ℕ), 0 < r →
        ‖tfimSiteParent L b K g i - tfimSiteCutParent L b K g i r‖ ≤
          C * Real.exp (-a * (r : ℝ)) := by
  let D := 2 + 10 * M
  let ν := 1 + 20 * M * Real.exp 1
  let a := Real.pi / (Real.pi + ν)
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D *
    ∫ t : ℝ, Real.exp (-t^2) * Real.exp (ν * |t|)
  let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
  let T := ∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi - a * ν) * |v|)
  let C := 6 * B * C₀ * F * T * Real.exp a
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have ha : 0 < a := div_pos Real.pi_pos (add_pos_of_pos_of_nonneg Real.pi_pos hν)
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hF : 0 ≤ F := integral_nonneg fun _ => mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg fun _ => by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, a, hC, ha, ?_⟩
  intro K g hmax L b i r hr
  let p (k : Fin 3) := pauliProposals L (i,k)
  let H := hamiltonian L b K g
  let Q := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  let hH : H.IsHermitian := hamiltonian_isHermitian L b K g
  let hQ : Q.IsHermitian := isHermitian_spinInteriorHamiltonian (bonds L b)
    (spinLightConeBall b i r) K g
  let d := C * Real.exp (-a * (r : ℝ))
  have hform (Y : SpinCutMatrix (Site L)) :
      |gaussianParentForm H p Y - gaussianParentForm Q p Y| ≤ d * gaussianHSNormSq Y := by
    have h := tfim_gaussianParent_site_cut_of_realTime L b K g (spinLightConeBall b i r)
      i Y (x:=(r:ℝ)-1) hD hν (fun k t => (tfim_pauli_realTimeCut_ball L b K g i r hr k t).trans (by
        dsimp only [D,ν]
        apply mul_le_mul (by linarith)
        · apply min_le_min le_rfl (Real.exp_le_exp.mpr ?_)
          gcongr
        · exact le_min zero_le_one (Real.exp_pos _).le
        · positivity))
    change _ ≤ (6 * B * C₀ * gaussianHSNormSq Y) * F *
      (T * Real.exp (-a * ((r:ℝ)-1))) at h
    have he : Real.exp (-a * ((r:ℝ)-1)) = Real.exp a * Real.exp (-a * (r:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    exact h.trans_eq (by dsimp [d, C]; ring)
  have h := gaussianVectorGenerator_norm_sub_of_parent hH hQ p
    (fun j => pauliProposals_isHermitian L (i,j)) (mul_nonneg hC (Real.exp_pos _).le) hform
  change ‖tfimSiteParent L b K g i - tfimSiteCutParent L b K g i r‖ ≤ d
  simp only [tfimSiteParent, tfimSiteCutParent, map_neg, neg_sub_neg]
  rw [norm_sub_rev]
  simpa only [map_sub] using h



theorem criticalWindow_uniform_sweep (M : ℝ) (hM : 0≤M) :
    ∃ B C a : ℝ, 0<B ∧ 0≤C ∧ 0<a ∧
      ∀ (K g : ℝ), max |K| |g|≤M → ∀ {L r : ℕ} (hr : 0<r) (hrL : r≤L) (b : Boundary) (l : List (SpinCellLabel L r)),
      let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
      let q := fun u => physicalCellUpdate hr hrL u k (tfimSiteParent L b K g)
      let s := fun u => physicalCellUpdate hr hrL u k (fun x => tfimSiteCutParent L b K g x r)
      let T := (l.map q).prod
      let U := (l.map s).prod
      let η := C * Real.exp (-a*(r:ℝ))
      (∀ u, 0 ≤ q u ∧ ‖q u‖ ≤ 1 ∧ 0 ≤ s u ∧ ‖s u‖ ≤ 1 ∧ ‖q u-s u‖ ≤ η) ∧
        ‖T-U‖ ≤ (l.length:ℝ)*η ∧ ‖star T*T - star U*U‖ ≤ 2*(l.length:ℝ)*η := by
  obtain ⟨D,hD,hd⟩ := tfimSiteParent_uniform_size_cut_pos
  obtain ⟨C,hA,hC,ha,h⟩ := criticalWindow_uniform_cut M hM
  let B := D+1
  have hB : 0<B := by dsimp [B]; linarith
  refine ⟨B,C/B,hA,hB,div_nonneg hC hB.le,ha,?_⟩
  intro K g hmax L r hr hrL b l
  let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hrL u k (tfimSiteParent L b K g)
  let s := fun u => physicalCellUpdate hr hrL u k (fun x => tfimSiteCutParent L b K g x r)
  let η := C/B*Real.exp (-hA*(r:ℝ))
  have hb (i : Site L) : ‖tfimSiteParent L b K g i‖ ≤ B ∧ ‖tfimSiteCutParent L b K g i r‖ ≤ B := by
    have hs := (hd L b K g i r).1
    dsimp [B]; constructor <;> linarith [norm_nonneg (tfimSiteParent L b K g i),norm_nonneg (tfimSiteCutParent L b K g i r)]
  have hq (u) : 0 ≤ q u ∧ ‖q u‖ ≤ 1 := physicalCellUpdate_pos_contraction hr hrL u hB _
    (fun x => (full_cut_positive L b K g x r).1) (fun x => (hb x).1)
  have hs (u) : 0 ≤ s u ∧ ‖s u‖ ≤ 1 := physicalCellUpdate_pos_contraction hr hrL u hB _
    (fun x => (full_cut_positive L b K g x r).2) (fun x => (hb x).2)
  have he (u) : ‖q u-s u‖ ≤ η := by
    apply (norm_physicalCellUpdate_sub hr hrL u hB _ _ _ (mul_nonneg hC (Real.exp_pos _).le)
      (fun x => h K g hmax L b x r hr)).trans_eq
    dsimp [η]; ring
  obtain ⟨ht,hu,he'⟩ := norm_orderedSweep_replace q s l (fun u => (hq u).2) (fun u => (hs u).2) η he
  refine ⟨fun u => ⟨(hq u).1,(hq u).2,(hs u).1,(hs u).2,he u⟩,he',?_⟩
  let T := (l.map q).prod
  let U := (l.map s).prod
  change ‖star T*T - star U*U‖ ≤ 2*(l.length:ℝ)*η
  have eqn : star T*T - star U*U = star T*(T-U)+star (T-U)*U := by rw [star_sub T U,mul_sub,sub_mul]; abel
  rw [eqn]
  calc
    _ ≤ ‖star T*(T-U)‖+‖star (T-U)*U‖ := norm_add_le ..
    _ ≤ ‖star T‖*‖T-U‖ + ‖star (T-U)‖*‖U‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ 1*‖T-U‖ + ‖T-U‖*1 := by rw [norm_star T,norm_star (T-U)]; gcongr
    _ ≤ _ := by change ‖T-U‖ ≤ _ at he'; linarith

theorem criticalWindow_uniform_gap_test (M : ℝ) (hM : 0≤M) :
    ∃ B C a : ℝ, 0<B ∧ 0≤C ∧ 0<a ∧ ∀ (K g : ℝ), max |K| |g|≤M → ∀ {L r : ℕ} (b : Boundary) (_hr : 0<r) (_hL : r≤L)
      (x y : Site L) (m : ℕ) (κ : ℝ) (_hκ₀ : 0≤κ) (_hκ₁ : κ≤1/8),
      let s := tfimSeparatedSignal L b K g x y
      let N := (L/r)^2
      let η := C*Real.exp (-a*(r:ℝ))
      0<s → m*(2*842+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x →
      sweepFilterFee N m η ≤ s/16 → (N:ℝ)*η≤1/16 →
      (2*Real.exp (-(m:ℝ)*Real.sqrt κ))^2≤κ*(s/2)^2 →
      tfimGaussianKMSGap L b K g ≤ 16*(B*(((2*r)^2:ℕ):ℝ))*(2*842^2*κ+(N:ℝ)*η) := by
  obtain ⟨B,C,a,hB,hC,ha,h⟩ := criticalWindow_uniform_sweep M hM
  refine ⟨B,C,a,hB,hC,ha,?_⟩
  intro K g hmax L r b hr hL x y m κ hκ₀ hκ₁ s N η hs hxy hΔ hn he
  let Ω := tfimGaussianGibbsVector L b K g
  let X := physicalMagneticRead x Ω
  let Y := physicalMagneticRead y Ω
  let Δ := sweepFilterFee N m η
  obtain ⟨c,hdepth,hcount,hnd,hall,hpar⟩ := exists_physical_sweep_schedule b hr hL
  let T := tfimCutSweep b hr hL K g B c
  have hq := fun u => ((h K g hmax hr hL b []).1 u).2.2
  have hxy' : m*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x := by rw [hdepth]; exact hxy
  obtain ⟨P,_,hsig,hvac,hloss⟩ := critical_physical_filter_at K g B C a κ b hr hL x y c hnd hpar m hxy' hκ₀ (by linarith) hq
  let V := (aeval (star T*T) P) Y
  let Z := T V
  let W := Z-(inner ℂ Ω Z) • Ω
  rw [hcount] at hsig hvac
  change ‖inner ℂ X V-inner ℂ X Y‖≤Δ at hsig
  change ‖inner ℂ Ω V‖≤Δ at hvac
  change ‖V‖^2-‖Z‖^2≤κ*‖V‖^2+(2*Real.exp (-(m:ℝ)*Real.sqrt κ))^2 at hloss
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hX : ‖X‖≤1 := ((physicalMagneticRead x).le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm x)
  have hsv : s≤‖V‖+Δ := by
    have hV : ‖inner ℂ X V‖ ≤ ‖V‖ := (norm_inner_le_norm ..).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg V))
    have H := norm_le_norm_sub_add (inner ℂ X Y) (inner ℂ X V)
    rw [norm_sub_rev] at H; change ‖inner ℂ X Y‖≤_; linarith
  obtain ⟨hT,hcenter⟩ := tfim_cut_sweep_center_at K g B η b hr hL c hq
  have hzv : ‖Z‖≤‖V‖ := (T.le_opNorm V).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg V))
  have hcen := hcenter V
  rw [hcount] at hcen
  change ‖inner ℂ Ω Z-inner ℂ Ω V‖≤(N:ℝ)*η*‖V‖ at hcen
  have hctr : ‖Z‖≤‖W‖+((N:ℝ)*η*‖V‖+Δ) := by
    have hΩZ := (norm_le_norm_sub_add (inner ℂ Ω Z) (inner ℂ Ω V)).trans (add_le_add hcen hvac)
    have hz := norm_le_norm_sub_add Z ((inner ℂ Ω Z) • Ω)
    rw [norm_smul,hΩ,mul_one] at hz
    exact hz.trans (add_le_add le_rfl hΩZ)
  let A := B*(((2*r)^2:ℕ):ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  have hcard : Fintype.card (SpinCellLabel L r)=N := by simp [N,SpinCellLabel,pow_two]
  have hR := tfim_cut_sweep_true_rayleigh_at K g B η b hr hL hB c hnd hall hq V
  rw [hcard] at hR
  change A⁻¹*tfimGaussianKMSGap L b K g*‖W‖^2≤(842:ℝ)^2*(‖V‖^2-‖Z‖^2)+(N:ℝ)*η*‖Z‖^2 at hR
  have hn0 : 0≤(N:ℝ)*η := by dsimp [η]; positivity
  have hh := critical_filter_quotient hs hΔ hκ₀ hκ₁ he hn0 hn (sq_nonneg (842:ℝ)) hsv (norm_nonneg Z) hzv hctr hloss hR
  have hfin := mul_le_mul_of_nonneg_left hh hA.le
  rwa [←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul,show A*(16*(2*842^2*κ+(N:ℝ)*η))=16*A*(2*842^2*κ+(N:ℝ)*η) by ring] at hfin
end TFIMCKG

