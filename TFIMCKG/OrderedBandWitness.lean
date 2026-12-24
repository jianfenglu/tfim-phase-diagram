module
public import TFIMCKG.OrderedWitnessGibbs
public import TFIMCKG.MagneticCenter

/-! Deterministic four-band crossing witness on the measured spins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
section Witness
variable {Block : Type*}
abbrev OrderedBlockLabels (Block : Type*) := Block → Option Bool

def monochromaticPath (labels : OrderedBlockLabels Block) (S : Set Block) (s : Bool) :=
  ∀ x ∈ S, labels x = some s

def orderedTwoOrientationSign (Horizontal Vertical : Set (Set Block))
    (labels : OrderedBlockLabels Block) (s : Bool) : Prop :=
  (∃ P ∈ Horizontal, monochromaticPath labels P s) ∧ (∃ P ∈ Vertical, monochromaticPath labels P s)

def orderedFourBandGood (Horizontal Vertical : Bool → Set (Set Block))
    (labels : OrderedBlockLabels Block) : Prop :=
  ∃ s : Bool, (∀ j : Bool, ∃ P ∈ Horizontal j, monochromaticPath labels P s) ∧
    (∀ j : Bool, ∃ P ∈ Vertical j, monochromaticPath labels P s)

def orderedCrossingWitness (Horizontal Vertical : Set (Set Block)) (labels : OrderedBlockLabels Block) : ℝ :=
  (if orderedTwoOrientationSign Horizontal Vertical labels true then 1 else 0) -
  (if orderedTwoOrientationSign Horizontal Vertical labels false then 1 else 0)

theorem orderedCrossingWitness_abs_le (Horizontal Vertical : Set (Set Block))
    (labels : OrderedBlockLabels Block) : |orderedCrossingWitness Horizontal Vertical labels| ≤ 1 := by
  unfold orderedCrossingWitness
  split <;> split <;> norm_num

def orderedFlipLabels (labels : OrderedBlockLabels Block) : OrderedBlockLabels Block :=
  fun x => (labels x).map Bool.not

private theorem monochromaticPath_flip (labels : OrderedBlockLabels Block) (S : Set Block) (s : Bool) :
    monochromaticPath (orderedFlipLabels labels) S s ↔ monochromaticPath labels S (!s) := by
  constructor
  · intro h x hx
    have hh := h x hx
    cases he : labels x with
    | none => simp [orderedFlipLabels,he] at hh
    | some b =>
      simp only [orderedFlipLabels,he,Option.map_some,Option.some.injEq] at hh
      rw [← hh,Bool.not_not]
  · intro h x hx
    simp [orderedFlipLabels,h x hx]

theorem orderedCrossingWitness_spinFlip (Horizontal Vertical : Set (Set Block))
    (labels : OrderedBlockLabels Block) :
    orderedCrossingWitness Horizontal Vertical (orderedFlipLabels labels) =
      -orderedCrossingWitness Horizontal Vertical labels := by
  have he (s : Bool) : orderedTwoOrientationSign Horizontal Vertical (orderedFlipLabels labels) s ↔
      orderedTwoOrientationSign Horizontal Vertical labels (!s) := by
    simp only [orderedTwoOrientationSign,monochromaticPath_flip]
  have ht := he true
  have hf := he false
  by_cases hp : orderedTwoOrientationSign Horizontal Vertical labels true <;>
  by_cases hm : orderedTwoOrientationSign Horizontal Vertical labels false <;>
    simp_all [orderedCrossingWitness]

theorem orderedTwoOrientationSign_unique (Horizontal Vertical : Set (Set Block))
    (hIntersect : ∀ P ∈ Horizontal, ∀ Q ∈ Vertical, ∃ x, x ∈ P ∧ x ∈ Q)
    (labels : OrderedBlockLabels Block) {a b : Bool}
    (ha : orderedTwoOrientationSign Horizontal Vertical labels a)
    (hb : orderedTwoOrientationSign Horizontal Vertical labels b) : a = b := by
  obtain ⟨P,hP,hpa⟩ := ha.1
  obtain ⟨Q,hQ,hqb⟩ := hb.2
  obtain ⟨x,hx,hy⟩ := hIntersect P hP Q hQ
  exact Option.some.inj ((hpa x hx).symm.trans (hqb x hy))

theorem orderedCrossingWitness_eq_spin (Horizontal Vertical : Set (Set Block))
    (hIntersect : ∀ P ∈ Horizontal, ∀ Q ∈ Vertical, ∃ x, x ∈ P ∧ x ∈ Q)
    (labels : OrderedBlockLabels Block) {s : Bool}
    (hs : orderedTwoOrientationSign Horizontal Vertical labels s) :
    orderedCrossingWitness Horizontal Vertical labels = spin s := by
  have hno : ¬ orderedTwoOrientationSign Horizontal Vertical labels (!s) := by
    intro ho
    have h := orderedTwoOrientationSign_unique Horizontal Vertical hIntersect labels hs ho
    cases s <;> contradiction
  cases s
  · have hn : ¬orderedTwoOrientationSign Horizontal Vertical labels true := hno
    simp [orderedCrossingWitness,spin,hs,hn]
  · have hn : ¬orderedTwoOrientationSign Horizontal Vertical labels false := hno
    simp [orderedCrossingWitness,spin,hs,hn]

def orderedUnionBands (F : Bool → Set (Set Block)) : Set (Set Block) := F false ∪ F true

theorem orderedFourBand_witness_stable (Horizontal Vertical : Bool → Set (Set Block))
    (hIntersect : ∀ P ∈ orderedUnionBands Horizontal, ∀ Q ∈ orderedUnionBands Vertical,
      ∃ x, x ∈ P ∧ x ∈ Q)
    (labels labels' : OrderedBlockLabels Block) (changed : Set Block)
    (hgood : orderedFourBandGood Horizontal Vertical labels)
    (hEq : ∀ x ∉ changed, labels' x = labels x)
    (hH : ∃ j, ∀ P ∈ Horizontal j, Disjoint P changed)
    (hV : ∃ j, ∀ P ∈ Vertical j, Disjoint P changed) :
    |orderedCrossingWitness (orderedUnionBands Horizontal) (orderedUnionBands Vertical) labels| = 1 ∧
    orderedCrossingWitness (orderedUnionBands Horizontal) (orderedUnionBands Vertical) labels' =
      orderedCrossingWitness (orderedUnionBands Horizontal) (orderedUnionBands Vertical) labels := by
  obtain ⟨s,hgs,hgt⟩ := hgood
  obtain ⟨j,hj⟩ := hH
  obtain ⟨k,hk⟩ := hV
  obtain ⟨P,hP,hps⟩ := hgs j
  obtain ⟨Q,hQ,hqs⟩ := hgt k
  have inUnion (F : Bool → Set (Set Block)) (j : Bool) (U : Set Block) (hU : U ∈ F j) :
      U ∈ orderedUnionBands F := by cases j <;> simp [orderedUnionBands,hU]
  have hp : P ∈ orderedUnionBands Horizontal := inUnion _ _ _ hP
  have hq : Q ∈ orderedUnionBands Vertical := inUnion _ _ _ hQ
  have h1 : orderedTwoOrientationSign (orderedUnionBands Horizontal) (orderedUnionBands Vertical) labels s :=
    ⟨⟨P,hp,hps⟩,⟨Q,hq,hqs⟩⟩
  have avoid (S : Set Block) (hS : Disjoint S changed) :
      monochromaticPath labels S s → monochromaticPath labels' S s := by
    intro h x hx
    have ht : x ∉ changed := fun hx' => Set.disjoint_left.mp hS hx hx'
    rw [hEq x ht]
    exact h x hx
  have h2 : orderedTwoOrientationSign (orderedUnionBands Horizontal) (orderedUnionBands Vertical) labels' s :=
    ⟨⟨P,hp,avoid P (hj P hP) hps⟩,⟨Q,hq,avoid Q (hk Q hQ) hqs⟩⟩
  rw [orderedCrossingWitness_eq_spin _ _ hIntersect _ h1,orderedCrossingWitness_eq_spin _ _ hIntersect _ h2]
  exact ⟨by cases s <;> norm_num [spin],rfl⟩
end Witness

section Born
variable {Block ι : Type*}

def orderedBlockMagnetization (blocks : Block → Finset ι) (z : SpinConfig ι) (x : Block) : ℝ :=
  ∑ s ∈ blocks x, spin (z s)

def orderedBlockSpinLabels (blocks : Block → Finset ι) (z : SpinConfig ι) :
    OrderedBlockLabels Block :=
  fun x => if 0 < orderedBlockMagnetization blocks z x then some true
    else if orderedBlockMagnetization blocks z x < 0 then some false else none

theorem orderedBlockSpinLabels_reverse (blocks : Block → Finset ι) (z : SpinConfig ι) :
    orderedBlockSpinLabels blocks (spinReverse ι z) = orderedFlipLabels (orderedBlockSpinLabels blocks z) := by
  funext x
  have he : orderedBlockMagnetization blocks (spinReverse ι z) x =
      -orderedBlockMagnetization blocks z x := by
    simp [orderedBlockMagnetization,spin_not]
  unfold orderedBlockSpinLabels orderedFlipLabels
  rw [he]
  rcases lt_trichotomy (orderedBlockMagnetization blocks z x) 0 with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · simp [h]
  · simp [h,not_lt_of_ge h.le]

def orderedFourBandBornGood (blocks : Block → Finset ι)
    (Horizontal Vertical : Bool → Set (Set Block)) : Set (SpinConfig ι) :=
  {z | orderedFourBandGood Horizontal Vertical (orderedBlockSpinLabels blocks z)}

def orderedFourBandBornWitness (blocks : Block → Finset ι)
    (Horizontal Vertical : Bool → Set (Set Block)) (z : SpinConfig ι) : ℝ :=
  orderedCrossingWitness (orderedUnionBands Horizontal) (orderedUnionBands Vertical)
    (orderedBlockSpinLabels blocks z)

def orderedTouchedBlocks (blocks : Block → Finset ι) (R : Set ι) : Set Block :=
  {i | ∃ s ∈ blocks i, s ∈ R}

theorem orderedFourBandBornWitness_stable (blocks : Block → Finset ι)
    (Horizontal Vertical : Bool → Set (Set Block)) (R : Set ι)
    (hIntersect : ∀ P ∈ orderedUnionBands Horizontal, ∀ Q ∈ orderedUnionBands Vertical,
      ∃ x, x ∈ P ∧ x ∈ Q)
    (hH : ∃ j, ∀ P ∈ Horizontal j, Disjoint P (orderedTouchedBlocks blocks R))
    (hV : ∃ j, ∀ P ∈ Vertical j, Disjoint P (orderedTouchedBlocks blocks R)) :
    stableOffRegion R (orderedFourBandBornGood blocks Horizontal Vertical)
      (orderedFourBandBornWitness blocks Horizontal Vertical) ∧
    (∀ z ∈ orderedFourBandBornGood blocks Horizontal Vertical,
      |orderedFourBandBornWitness blocks Horizontal Vertical z| = 1) := by
  have h (z w : SpinConfig ι) (hz : z ∈ orderedFourBandBornGood blocks Horizontal Vertical)
      (hw : agreeOffRegion R z w) :=
    orderedFourBand_witness_stable Horizontal Vertical hIntersect
      (orderedBlockSpinLabels blocks z) (orderedBlockSpinLabels blocks w)
      (orderedTouchedBlocks blocks R) hz (fun x hx => by
        have hsum : orderedBlockMagnetization blocks w x = orderedBlockMagnetization blocks z x := by
          unfold orderedBlockMagnetization
          apply Finset.sum_congr rfl
          intro s hs
          rw [hw s (fun hR => hx ⟨s,hs,hR⟩)]
        unfold orderedBlockSpinLabels
        rw [hsum]) hH hV
  constructor
  · intro z hz w hw
    exact (h z w hz hw).2.symm
  · intro z hz
    exact (h z z hz (fun _ _ => rfl)).1

theorem orderedFourBandBornWitness_centered (L : ℕ) (b : Boundary) (K g : ℝ)
    (blocks : Block → Finset (Site L)) (Horizontal Vertical : Bool → Set (Set Block)) :
    (gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) *
      Matrix.diagonal (fun z => (orderedFourBandBornWitness blocks Horizontal Vertical z : ℂ))).trace = 0 := by
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let ρ := gibbsState Q hQ
  let F := orderedFourBandBornWitness blocks Horizontal Vertical
  let W := fun z => ρ z z * (F z : ℂ)
  have hdiag (z : SpinConfig (Site L)) :
    (ρ * Matrix.diagonal (fun z => (F z : ℂ))) z z = W z := by
    simp [Matrix.mul_diagonal,W]
  have hf (z : SpinConfig (Site L)) : W (spinReverse _ z) = -W z := by
    unfold W F orderedFourBandBornWitness
    rw [show ρ (spinReverse _ z) (spinReverse _ z) = ρ z z from gibbsState_spinReverse_diag L b K g z,
      orderedBlockSpinLabels_reverse,orderedCrossingWitness_spinFlip]
    push_cast
    ring
  have he : (∑ z, W z) = -(∑ z, W z) := by
    calc
      _ = ∑ z, W (spinReverse (Site L) z) := (Equiv.sum_comp (spinReverse _) W).symm
      _ = _ := by simp [hf]
  simp only [Matrix.trace,Matrix.diag]
  change (∑ z, (ρ * Matrix.diagonal (fun z => (F z : ℂ))) z z) = 0
  simp_rw [hdiag]
  linear_combination he/2
end Born

theorem orderedSeparatedBands_one_missed {Block : Type*} (bands : Bool → Set (Set Block))
    (coord : Block → ℤ) (left right width : ℤ) (hgap : width < right-left)
    (hleft : ∀ P ∈ bands false, ∀ x ∈ P, coord x ≤ left)
    (hright : ∀ P ∈ bands true, ∀ x ∈ P, right ≤ coord x)
    (changed : Set Block)
    (hdiam : ∀ x ∈ changed, ∀ y ∈ changed, coord y - coord x ≤ width) :
    ∃ i : Bool, ∀ P ∈ bands i, Disjoint P changed := by
  by_contra h
  push Not at h
  obtain ⟨P,hP,hP'⟩ := h false
  obtain ⟨Q,hQ,hQ'⟩ := h true
  obtain ⟨x,hxp,hxc⟩ := Set.not_disjoint_iff.mp hP'
  obtain ⟨y,hyq,hyc⟩ := Set.not_disjoint_iff.mp hQ'
  linarith [hleft P hP x hxp,hright Q hQ y hyq,hdiam x hxc y hyc]

open scoped Matrix Matrix.Norms.L2Operator

theorem tfimFourBandBorn_rayleigh {Block : Type*} (L : ℕ) (b : Boundary) (K g : ℝ)
    (blocks : Block → Finset (Site L)) (Horizontal Vertical : Bool → Set (Set Block))
    (region : Site L → Set (Site L))
    (hIntersect : ∀ P ∈ orderedUnionBands Horizontal, ∀ Q ∈ orderedUnionBands Vertical,
      ∃ x, x ∈ P ∧ x ∈ Q)
    (hH : ∀ i, ∃ j, ∀ P ∈ Horizontal j, Disjoint P (orderedTouchedBlocks blocks (region i)))
    (hV : ∀ i, ∃ j, ∀ P ∈ Vertical j, Disjoint P (orderedTouchedBlocks blocks (region i)))
    (G T : Site L → Matrix (DoubledSpin (Site L)) (DoubledSpin (Site L)) ℂ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hSupport : ∀ i, doubledSupportedIn (region i) (T i))
    (hHerm : ∀ i, (G i).IsHermitian)
    (hNull : ∀ i, Matrix.toEuclideanCLM (𝕜 := ℂ) (G i) (orderedGibbsVector
      (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)) = 0)
    (hCutNorm : ∀ i, ‖T i‖ ≤ M) (hCutError : ∀ i, ‖G i-T i‖ ≤ ε)
    (hp : orderedGibbsBadMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
      (orderedFourBandBornGood blocks Horizontal Vertical) < 1) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := orderedGibbsBadMass Q hQ (orderedFourBandBornGood blocks Horizontal Vertical)
    sInf (orderedRayleighSet (∑ i, G i) (orderedGibbsVector Q hQ)) ≤
      2 * (Fintype.card (Site L) : ℝ) * (M*p + ε) / (1-p) := by
  classical
  apply orderedGibbsWitness_global_rayleigh_bound
    (hamiltonian_isHermitian L b K g) region (orderedFourBandBornGood blocks Horizontal Vertical)
    (orderedFourBandBornWitness blocks Horizontal Vertical) G T M ε hM hε
  · intro z
    exact orderedCrossingWitness_abs_le _ _ _
  · intro z hz
    obtain ⟨s,hhs,hvs⟩ := (show orderedFourBandGood Horizontal Vertical _ from hz)
    obtain ⟨P,hP,hPs⟩ := hhs false
    obtain ⟨Q,hQ,hQs⟩ := hvs false
    have hs : orderedTwoOrientationSign (orderedUnionBands Horizontal) (orderedUnionBands Vertical)
      (orderedBlockSpinLabels blocks z) s := ⟨⟨P,Or.inl hP,hPs⟩,⟨Q,Or.inl hQ,hQs⟩⟩
    unfold orderedFourBandBornWitness
    rw [orderedCrossingWitness_eq_spin _ _ hIntersect _ hs]
    cases s <;> norm_num [spin]
  · exact orderedFourBandBornWitness_centered L b K g blocks Horizontal Vertical
  · exact hSupport
  · intro i
    exact (orderedFourBandBornWitness_stable blocks Horizontal Vertical (region i) hIntersect (hH i) (hV i)).1
  · exact hHerm
  · exact hNull
  · exact hCutNorm
  · exact hCutError
  · exact hp
end TFIMCKG
