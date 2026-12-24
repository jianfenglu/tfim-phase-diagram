module
public import TFIMCKG.OrderedAnnulusWireInitialFrontier
public import TFIMCKG.OrderedAnnulusOneWireProfileFromReference
public import TFIMCKG.OrderedAnnulusWireColorCalibration
public import TFIMCKG.OrderedAnnulusReferenceFromFaces
public import TFIMCKG.OrderedAnnulusRadiusSchedule

/-! A single fixed reference and the physical face-bill threshold
supply every actual stage on the common annular schedule. This
statement keeps the elementary one-scale inequalities explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1000000

theorem orderedAnnulus_wire_all_radii_fixed_scale (B n : ℕ) (hBn : n≤B)
    (K g ζ D η : ℝ) (hK : 0<K) (hg : 0<g) (hζ : 0≤ζ) (hD : 0≤D)
    (hRate : 3*ζ*D≤1/8)
    (ref : OrderedAnnulusReferenceFromFaces K g ζ) :
    let w := ref.width
    let a := orderedAnnulusWindowSize D n
    let l := orderedAnnulusGapSize D n
    let d := ref.pad+ref.step+ref.n
    let R := l+w+d
    let N := orderedAnnulusRounds n w
    let j := orderedAnnulusStageRadius n w
    let b := min 1 (orderedAnnulusJoinPrefactor K g ζ w ref.pad ref.step (ref.depth+ref.y.val))
    let H := w+d+2
    let c₁ := b*Real.exp (-7*ζ)
    let c₂ := Real.exp (-2*K)
    let c₃ := (1-Real.exp (-1))*min (b*Real.exp (-7*ζ)/(24*(8*D+1+H))) 1
    let hB : ∀ i, j i≤B := fun i => (orderedAnnulusStageRadius_le_n n w i).trans hBn
    0<a → 80*w≤n → 20*(R+ref.pad+a+1)≤n →
    (1/c₁)^4≤(n:ℝ) → (1/c₂)^4≤(n:ℝ) → (1/c₃)^4≤(n:ℝ) →
    (∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
      (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
      (∑ i∈Finset.range N,
        orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
          (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
          (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0))≤η) →
    ∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
      (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
      orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        (fun w => if orderedAnnulusSquareFail B M n w then 1 else 0) ≤
      η+Real.exp (-((1/(8*(w:ℝ)))*Real.sqrt (n:ℝ)))*(((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g)) := by
  intro w a l d R N j b H c₁ c₂ c₃ hB ha hScale hRoom h₁ h₂ h₃ hBad
  let p : ℝ := (n:ℝ)^(-(1/2):ℝ)
  let u : ℝ := (n:ℝ)^(-(1/16):ℝ)
  have hw₁ : 1<w := ref.width_pos
  have hw : 0<w := by omega
  have hn : 1≤n := by omega
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hu₀ : 0≤u := Real.rpow_nonneg (by positivity) _
  have hu₁ : u≤1 :=
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (-(1/16):ℝ)≤0)).trans_eq (Real.rpow_zero _)
  have hp : p≤1 :=
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (-(1/2):ℝ)≤0)).trans_eq (Real.rpow_zero _)
  have hb : 0<b := lt_min (by norm_num) (orderedAnnulusJoinPrefactor_pos hK ..)
  have hb₁ : b≤1 := min_le_left _ _
  have hRts := orderedAnnulusWire_exact_common_rate (K:=K) (D:=D) (ζ:=ζ) (b:=b)
    w d hD hζ hb hRate hn h₁ h₂ h₃
  have hRad := orderedAnnulus_schedule_bounds n w hw hScale
  have hJN : n/2<j N := hRad.2.1
  have hJN' : j N≤n := orderedAnnulusStageRadius_le_n n w N
  have hAnti : Antitone j := orderedAnnulus_schedule_antitone n w
  have hj₀ : 0<j 0 := ((Nat.zero_le _).trans_lt hJN).trans_le (hAnti (Nat.zero_le _))
  have hDec := orderedAnnulus_stopping_exponential n N (by positivity) hn hRad.1
    (orderedAnnulus_schedule_rounds_real n w hw hScale)
  filter_upwards [ref.eventually_mesh,hBad] with M hRef hFaces
  intro G _ sW dW JW hJW
  have hBundles (i : ℕ) (hi : i<N) (x : OrderedAnnulusPhysicalProfile B M (j i))
      (hx : orderedAnnulusSquareGoodAt B M (j i) n a (hB i) x) :
      Nonempty (OrderedAnnulusPhysicalWireStageBundle B M (j i) (j (i+1)) n K g p sW dW JW x) := by
    have hStep := hRad.2.2.2.2 i hi
    have hjN : j N≤j i := hAnti hi.le
    have hj : 0<j i := by omega
    have hRD : l+w+d≤R := le_rfl
    have hR : 2*R<2*j i := by omega
    have hl : l<2*j i := by omega
    have hpF : ref.pad+ref.pad≤2*j i := by omega
    have hwF : w≤j i := by omega
    have haJ : a+1≤2*j i := by omega
    have haD : 2*a≤l := by change 2*a≤3*a+4; omega
    let fit := orderedAnnulusCenteredFit B (j i) (hB i)
    let old := orderedAnnulusSquareDecoded B M (j i) x
    have hSource := orderedAnnulus_namedJoinSupply_of_reference fit hj hl hpF ref.step_pos
      ref.depth_pos ref.depth_fit ref.width_pos hwF ref.x₁ ref.x₂ ref.y ref.horizontal
      ref.left_fit ref.right_fit K g hK.le hg ref.r ζ hζ ref.rate hRef old
    let de : ℕ × OrderedAnnulusPhysicalLabel B M (j i) x :=
      (0,Quotient.mk _ (((0,0):OrderedRectSite (2*B) (2*B)),0))
    have hStep' : j (i+1)=j i-w := hStep.2.2
    rw [hStep']
    exact orderedAnnulus_wire_bundle_of_named_supplier B M (j i) w n a l d R
      sW dW JW (fun f => (hJW f).le) (hB i) hj hStep.1 hw hwF ha haJ haD hR hRD
      K g p b ζ u hK.le hg hb.le hb₁ hζ hu₀ hu₁ hRts.1 hRts.2.1 hRts.2.2
      x hx de hSource
  let I : ℝ := (((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g))
  have hI : 0≤I := by unfold I; positivity
  have hEnd := orderedAnnulus_square_wire_finish B M n N a sW dW JW hJW K g p η I hK.le hg hp
    j hB hAnti hJN hJN' hBundles (hFaces G sW dW JW hJW)
    (orderedAnnulus_square_wire_initial B M (j 0) n hj₀ sW dW JW hJW K g hK.le hg)
  exact hEnd.trans (add_le_add (le_refl η) (mul_le_mul_of_nonneg_right hDec hI))

end TFIMCKG
