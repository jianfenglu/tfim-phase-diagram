module
public import TFIMCKG.OrderedAnnulusWireSliceNormalize
public import TFIMCKG.OrderedAnnulusFourFaceStages

/-! Final measure-dependent suppliers for the fixed-wire stopping bound.
Only the intrinsic face failure and the temporal-death proxy are
compared by monotonicity; the active label count itself is not. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators
set_option maxHeartbeats 900000

theorem orderedAnnulusFourFaces_bad_antitone (B M n j a : ℕ) (hB : j≤B) :
    Antitone (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then (1:ℝ) else 0) := by
  intro p q hpq
  have hGood : orderedAnnulusFourFaceGood B n j M a hB p →
      orderedAnnulusFourFaceGood B n j M a hB q := by
    intro hp i hi
    exact orderedMeshFaceArmAsCross_mono orderedRectBondSrc orderedRectBondDst
      (orderedAnnulusOutSource B j a i.2) (orderedAnnulusOutTarget B n j)
      (fun e => hpq (orderedAnnulusOutgoingBonds B j M (orderedAnnulusFaceRotation i.1) hB e)) (hp i hi)
  by_cases hp : orderedAnnulusFourFaceGood B n j M a hB p
  · simp [hp,hGood hp]
  · simp only [hp,not_false_eq_true,ite_true]
    split <;> norm_num

theorem orderedAnnulus_wire_bad_faces_free_upper {G : Type} [Fintype G]
    (B M n j a : ℕ) (hB : j≤B) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0<JW f)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
      (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
      (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) ≤
    orderedAnnulusSquareAverage B M K g
      (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) :=
  by
    let s := Sum.elim (orderedAnnulusSquareS B M) sW
    let d := Sum.elim (orderedAnnulusSquareD B M) dW
    let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
    let P (w : OES B M → Bool) : ℝ := if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0
    have hJ (e : OES B M ⊕ G) : 0≤J e := by
      rcases e with e|f
      · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
      · exact (hJW f).le
    have hZ := orderedFKWireSliceAllOpen_pos s d J hJ (fun f => hJW f)
    have h := orderedFKIntrinsicSlice_decreasing_le_free s d J hJ (fun _ => true) hZ P
      (orderedAnnulusFourFaces_bad_antitone B M n j a hB) (fun w => by unfold P; split <;> norm_num)
    have h₀ : orderedFKWireSliceAverage s d J P ≤ orderedAnnulusSquareAverage B M K g P := by
      unfold orderedFKWireSliceAverage orderedAnnulusSquareAverage
      exact h
    exact h₀


theorem orderedAnnulus_wire_bad_face_stage_physical
    (r : ℕ) (K g u m : ℝ) (hA : 0≤u) (hAK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ (B n N a : ℕ) (j : ℕ → ℕ) (hB : ∀ i, j i≤B),
      (A+1)*n≤B → (∀ i<N, j i<n ∧ a≤n-j i) → 0<a →
      ∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
        (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
        (∑ i ∈ Finset.range N,
          orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
            (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
            (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0)) ≤
          (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨A,c,C,hA₀,hc,hC,h⟩ := orderedAnnulus_four_face_stage_bad_physical r K g u m hA hAK hg hm hmag hI
  refine ⟨A,c,C,hA₀,hc,hC,?_⟩
  intro B n N a j hB hFit hRad ha
  filter_upwards [h B n N a j hB hFit hRad ha] with M hM
  intro G _ sW dW JW hJW
  exact (Finset.sum_le_sum (fun i _ => orderedAnnulus_wire_bad_faces_free_upper
    B M n (j i) a (hB i) sW dW JW hJW K g (hA.trans hAK.le) hg)).trans hM

end TFIMCKG
