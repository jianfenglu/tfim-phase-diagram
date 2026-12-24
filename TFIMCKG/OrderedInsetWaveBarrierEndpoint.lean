module
public import TFIMCKG.OrderedInsetWaveBarrierData
public import TFIMCKG.OrderedPhysicalBornBottleneck
public import TFIMCKG.OrderedPhysicalRates

/-! Convert eventual physical closed-edge wave bounds into the
exponential slowdown of the original Gaussian CKG dynamics. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix ComplexOrder

def OrderedBornBandAxisCeiling (F : Bool→Bool→ℝ) (δ : ℝ) : Prop :=
  ∀ axis j,F axis j≤δ

abbrev OrderedInsetFourBandTailBound (L : ℕ) (b : Boundary) (K g : ℝ)
    (B w o : ℕ) (δ : ℝ) :=
  OrderedBornBandAxisCeiling (orderedInsetBandBornBad L b K g B w o) δ

theorem orderedInset_waveBarrier_tail
    (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (B w o : ℕ) (hw : 2≤w) (q : ℝ) (hq : 0≤q) (h3 : 3*q<1) (D : ℕ)
    (h : OrderedInsetWaveBarrierData L b K g B w o q D) :
    OrderedInsetFourBandTailBound L b K g B w o (((4*(4*w-1):ℕ):ℝ)*(3*q)^w/(1-3*q)) := by
  obtain ⟨Conf,hS,hR,hC,hW⟩ := h
  intro axis j
  exact orderedInset_concreteBand_Born_of_wave L b K g hg B w o hw q hq h3 D
    Conf hS hR hC axis j (hW axis j)

def orderedInsetFourBandGood (L B w o : ℕ) : Set (SpinConfig (Site L)) :=
  orderedFourBandBornGood (orderedMeasuredBlock L B (4*w) o)
    (orderedInsetHorizontalBand (4*w) w (3*w)) (orderedInsetVerticalBand (4*w) w (3*w))

theorem orderedBornFourBandBadMass_axis {Block ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ} (hQ : Q.IsHermitian)
    (blocks : Block→Finset ι) (H V : Set (Set Block)) (HB VB : Bool→Set (Set Block))
    (hH : ∀ j,HB j⊆H) (hV : ∀ j,VB j⊆V)
    (hI : ∀ P∈H,∀ R∈V,∃ x,x∈P∧x∈R) (δ : ℝ)
    (F : Bool→Bool→ℝ) (h : OrderedBornBandAxisCeiling F δ)
    (hF : ∀ axis j,orderedGibbsBadMass Q hQ
      (orderedBornBandSuccess blocks (if axis then VB j else HB j))=F axis j) :
    orderedGibbsBadMass Q hQ (orderedFourBandBornGood blocks HB VB)≤4*δ := by
  have hde : Classical.decEq ι = (inferInstance : DecidableEq ι) := by
    funext x y
    exact Subsingleton.elim _ _
  have hMassEq (S : Set (SpinConfig ι)) :
      @orderedGibbsBadMass ι _ (Classical.decEq ι) Q hQ S=orderedGibbsBadMass Q hQ S :=
    congrArg (fun d=>@orderedGibbsBadMass ι _ d Q hQ S) hde
  rw [←hMassEq (orderedFourBandBornGood blocks HB VB)]
  apply orderedBornFourBandBadMass hQ blocks H V HB VB hH hV hI δ
  · intro j
    rw [hMassEq]
    exact (hF false j).le.trans (h false j)
  · intro j
    rw [hMassEq]
    exact (hF true j).le.trans (h true j)

theorem orderedFullSquare_ballWitness_of_axis_tail {Block : Type*}
    (L : ℕ) (hL : 0<L) (b : Boundary) (K g δ : ℝ)
    (blocks : Block→Finset (Site L)) (H V : Set (Set Block))
    (HB VB : Bool→Set (Set Block)) (hH : ∀ j,HB j⊆H) (hV : ∀ j,VB j⊆V)
    (hI : ∀ P∈H,∀ R∈V,∃ x,x∈P∧x∈R)
    (hMh : ∀ i : Site L,∃ j,∀ P∈HB j,Disjoint P
      (orderedTouchedBlocks blocks (spinLightConeBall b i (L/1000))))
    (hMv : ∀ i : Site L,∃ j,∀ P∈VB j,Disjoint P
      (orderedTouchedBlocks blocks (spinLightConeBall b i (L/1000))))
    (F : Bool→Bool→ℝ) (hT : OrderedBornBandAxisCeiling F δ)
    (hF : ∀ axis j,orderedGibbsBadMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
      (orderedBornBandSuccess blocks (if axis then VB j else HB j))=F axis j) :
    HasOrderedBallWitness L b K g (L/1000) (4*δ) := by
  unfold HasOrderedBallWitness
  refine ⟨orderedFourBandBornGood blocks HB VB,orderedFullSquareBornWitness blocks H V,?_,?_,?_,?_,?_⟩
  · intro z
    exact orderedCrossingWitness_abs_le H V (orderedBlockSpinLabels blocks z)
  · let i : Site L := (⟨0,hL⟩,⟨0,hL⟩)
    exact (orderedFullSquareBornWitness_stable blocks H V HB VB (spinLightConeBall b i (L/1000))
      hH hV hI (hMh i) (hMv i)).2
  · exact orderedFullSquareBornWitness_centered L b K g blocks H V
  · intro i
    exact (orderedFullSquareBornWitness_stable blocks H V HB VB (spinLightConeBall b i (L/1000))
      hH hV hI (hMh i) (hMv i)).1
  · exact @orderedBornFourBandBadMass_axis Block (Site L) _ _ (hamiltonian L b K g)
      (hamiltonian_isHermitian L b K g) blocks H V HB VB hH hV hI δ F hT hF

def orderedInset_fourBand_ballWitness
    (L : ℕ) (hL : 0<L) (b : Boundary) (K g : ℝ) (B w o : ℕ) (δ : ℝ)
    (hGap : B*w+2*(L/1000)≤B*(3*w)) (hWrap : B*(4*w)+2*(L/1000)≤L)
    (h : OrderedInsetFourBandTailBound L b K g B w o δ) :=
  let q := 4*w
  let H := orderedInsetHorizontal q
  let V := orderedInsetVertical q
  let HB := orderedInsetHorizontalBand q w (3*w)
  let VB := orderedInsetVerticalBand q w (3*w)
  let blocks := orderedMeasuredBlock L B q o
  have hH : ∀ j,HB j⊆H := fun _ _ a=>a.1
  have hV : ∀ j,VB j⊆V := fun _ _ a=>a.1
  have hI := orderedInset_orthogonal_intersect q
  let hmH (i : Site L) : ∃ j,∀ P∈HB j,Disjoint P (orderedTouchedBlocks blocks
        (spinLightConeBall b i (L/1000))) :=
    orderedPhysicalBand_one_missed L B q o w (3*w) (L/1000) b i false H hGap hWrap
  let hmV (i : Site L) : ∃ j,∀ P∈VB j,Disjoint P (orderedTouchedBlocks blocks
        (spinLightConeBall b i (L/1000))) :=
    orderedPhysicalBand_one_missed L B q o w (3*w) (L/1000) b i true V hGap hWrap
  orderedFullSquare_ballWitness_of_axis_tail L hL b K g δ blocks H V HB VB hH hV hI hmH hmV
    (orderedInsetBandBornBad L b K g B w o) h (fun axis j=>rfl)

theorem orderedInset_eventually_exponential_ballWitness
    (b : Boundary) (K g : ℝ) (hg : 0<g)
    (B : ℕ) (hB : 0<B) (q : ℝ) (hq : 0<q) (h3 : 3*q<1) (D N : ℕ)
    (hWave : ∀ L≥N,OrderedInsetWaveBarrierData L b K g B (orderedInsetBandWidth L B) (L/4) q D) :
    ∃ P a : ℝ,0<P ∧ 0<a ∧ ∃ N' : ℕ,∀ L≥N',
      HasOrderedBallWitness L b K g (L/1000) (P*Real.exp (-(a*(L:ℝ)))) := by
  let u : ℝ := (32*(B:ℝ))⁻¹
  have hu : 0<u := by unfold u; positivity
  obtain ⟨P,a,hP,ha,hEnv⟩ := ordered_peierls_exponential_envelope q u 16 hq h3 hu (by norm_num)
  refine ⟨4*P,a,by positivity,ha,max N (32*B),?_⟩
  intro L hL
  let w := orderedInsetBandWidth L B
  let F := fun δ=>OrderedInsetFourBandTailBound L b K g B w (L/4) δ
  have hLB := (le_max_right N (32*B)).trans hL
  have hL0 : 0<L := by omega
  have hScale := orderedInsetConcrete_scale L B 0 hB hLB (by omega)
  obtain ⟨hw,hGap,hWrap,_,_,hWidth⟩ := hScale
  have huL : u*(L:ℝ)≤(w:ℝ) := by
    have hp : 0<32*(B:ℝ) := by positivity
    have h := (show (L:ℝ)≤(32:ℝ)*(B:ℝ)*(w:ℝ) by exact_mod_cast (by simpa [mul_assoc] using hWidth))
    unfold u
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hW : ((4*(4*w-1):ℕ):ℝ)≤16*(L:ℝ)^2 := by
    have hwL : w≤L := Nat.div_le_self _ _
    have h₁ : 4*(4*w-1)≤16*L := by omega
    have h₂ : (L:ℝ)≤(L:ℝ)^2 := by
      have hpos : (1:ℝ)≤(L:ℝ) := by exact_mod_cast hL0
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpos) (Nat.cast_nonneg L)]
    exact (show ((4*(4*w-1):ℕ):ℝ)≤16*(L:ℝ) by exact_mod_cast h₁).trans
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have hTail : F (P*Real.exp (-(a*(L:ℝ)))) := by
    have hTail₀ := orderedInset_waveBarrier_tail L b K g hg B w (L/4) hw q hq.le h3 D
      (hWave L ((le_max_left N (32*B)).trans hL))
    intro axis j
    exact (hTail₀ axis j).trans (hEnv L w _ huL hW)
  have h := orderedInset_fourBand_ballWitness L hL0 b K g B w (L/4) _
    hGap hWrap hTail
  simpa only [mul_assoc] using h

def OrderedGaussianExponentialSlowdown (b : Boundary) (K g : ℝ) : Prop :=
  ∃ D d : ℝ,0<D ∧ 0<d ∧ ∃ N : ℕ,∀ L≥N,
    let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
    let η := D*Real.exp (-(d*(L:ℝ)))
    tfimGaussianKMSGap L b K g ≤ η ∧
    (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
      α*umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
        (pauliProposals L) ρ) → α≤2*η) ∧
    (∀ t : ℝ,0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
          σ.matrix)/2≤1/4) → (Real.log 2/D)*Real.exp (d*(L:ℝ))≤t)

theorem tfim_CKG_exponential_slowdown_of_inset_wave
    (b : Boundary) (K g : ℝ) (hg : 0<g) (B : ℕ) (hB : 0<B)
    (q : ℝ) (hq : 0<q) (h3 : 3*q<1) (D N : ℕ)
    (hWave : ∀ L≥N,OrderedInsetWaveBarrierData L b K g B (orderedInsetBandWidth L B) (L/4) q D) :
    OrderedGaussianExponentialSlowdown b K g := by
  obtain ⟨P,a,hP,ha,N',hWitness⟩ :=
    orderedInset_eventually_exponential_ballWitness b K g hg B hB q hq h3 D N hWave
  exact tfim_ordered_CKG_three_rates_of_witness b K g P a ha hP.le N' hWitness

end TFIMCKG
