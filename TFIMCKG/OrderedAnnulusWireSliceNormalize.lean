module
public import TFIMCKG.OrderedAnnulusPhysicalWireStage

/-! Normalize by the mass of the actual fixed all-open wire slice.
The two-arm failure is not compared between different wire laws. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

theorem orderedFKWireSlice_raw {E G V : Type*} [Fintype E] [Fintype G] [Fintype V]
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (b : G → Bool) (F : (E → Bool) → ℝ) :
    (∑ a : E ⊕ G → Bool, if orderedFKMatchesOutside b a then
      fkFreeBondMarginal s d J a * F (a ∘ Sum.inl) else 0) =
      ∑ a : E → Bool, fkBoundarySliceWeight s d J (a,b) * F a := by
  let e := Equiv.sumArrowEquivProdArrow E G Bool
  calc
    _ = ∑ z : (E → Bool) × (G → Bool),
        if z.2=b then fkBoundarySliceWeight s d J z * F z.1 else 0 := by
      apply Fintype.sum_equiv e
      intro w
      change (if orderedFKMatchesOutside b w then fkFreeBondMarginal s d J w * F (w ∘ Sum.inl) else 0) =
        if (w ∘ Sum.inr)=b then fkBoundarySliceWeight s d J (w ∘ Sum.inl,w ∘ Sum.inr) * F (w ∘ Sum.inl) else 0
      have he : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
        funext a
        cases a <;> rfl
      simp only [Function.comp_def] at he
      simp only [orderedFKMatchesOutside,fkBoundarySliceWeight,Function.comp_def,he]
      by_cases hw : (fun e : G => w (Sum.inr e))=b <;> simp [hw]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc
        simp [hc]
      · simp

def orderedFKWireSliceAverage {E G V : Type*} [Fintype E] [Fintype G] [Fintype V]
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (F : (E → Bool) → ℝ) : ℝ :=
  finiteSliceMean (fkBoundarySliceWeight s d J) (fun a => F a.1) (fun _ => true)

theorem orderedFKWireSliceAllOpen_pos {E G V : Type*} [Fintype E] [Fintype G] [Fintype V]
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e,0≤J e)
    (hWire : ∀ f : G,0<J (.inr f)) :
    0 < finiteSlicePartition (fkBoundarySliceWeight s d J) (fun _ => true) := by
  let q : E → Bool := fun _ => false
  have hQ : 0 < fkBoundarySliceWeight s d J (q,fun _ => true) := by
    unfold fkBoundarySliceWeight fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters]
    refine mul_pos (by positivity) ?_
    unfold fkBondWeight
    apply Finset.prod_pos
    rintro (e|f) _
    · exact Real.exp_pos _
    · change 0 < 1-Real.exp (-2*J (.inr f))
      rw [sub_pos,Real.exp_lt_one_iff]
      linarith only [hWire f]
  unfold finiteSlicePartition
  exact hQ.trans_le (Finset.single_le_sum (f := fun a => fkBoundarySliceWeight s d J (a,fun _ => true))
    (fun _ _ => fkFreeBondMarginal_nonneg s d J hJ _) (Finset.mem_univ q))

theorem orderedFKWireSliceAverage_indicator {E G V : Type*} [Fintype E] [Fintype G] [Fintype V]
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (P : (E → Bool) → Prop) :
    orderedFKWireSliceAverage s d J (fun a => if P a then 1 else 0) =
      orderedFKEventMass s d J (fun a => orderedFKMatchesOutside (fun _ => true) a ∧ P (a ∘ Sum.inl)) /
        finiteSlicePartition (fkBoundarySliceWeight s d J) (fun _ => true) := by
  unfold orderedFKWireSliceAverage finiteSliceMean
  apply congrArg₂ (· / ·) _ rfl
  calc
    _ = ∑ a : E → Bool, if P a then fkBoundarySliceWeight s d J (a,fun _ => true) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : P a <;> simp [ha]
    _ = _ := by
      have he := (orderedFKExteriorEvent_eq_mass s d J (fun _ => true) P).symm
      exact he

/-- Finish the fixed mesh estimate once all physical stage bundles, the
normalized initial frontier bill, and the normalized bad-face bill are supplied. -/
theorem orderedAnnulus_square_wire_finish {G : Type} [Fintype G]
    (B M n N a : ℕ) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0<JW f)
    (K g p η I : ℝ) (hK : 0≤K) (hg : 0<g) (hp : p≤1)
    (j : ℕ → ℕ) (hB : ∀ i, j i≤B) (hAnt : Antitone j)
    (hLast₀ : n/2<j N) (hLast₁ : j N≤n)
    (hBundle : ∀ i<N, ∀ x, orderedAnnulusSquareGoodAt B M (j i) n a (hB i) x →
      Nonempty (OrderedAnnulusPhysicalWireStageBundle B M (j i) (j (i+1)) n K g p sW dW JW x)) :
    let s := Sum.elim (orderedAnnulusSquareS B M) sW
    let d := Sum.elim (orderedAnnulusSquareD B M) dW
    let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
    (∑ i∈Finset.range N,orderedFKWireSliceAverage s d J
      (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0))≤η →
    orderedFKWireSliceAverage s d J (fun w => ((orderedAnnulusSquareCount B M (j 0) n w-1:ℕ):ℝ))≤I →
    orderedFKWireSliceAverage s d J (fun w => if orderedAnnulusSquareFail B M n w then 1 else 0)≤
      η+(1-p)^N*I := by
  intro s d J hFaces hInitial
  let b : G → Bool := fun _ => true
  let A := orderedFKMatchesOutside (E:=OES B M) b
  let Z := finiteSlicePartition (fkBoundarySliceWeight s d J) b
  have hJ (e : OES B M ⊕ G) : 0≤J e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact (hJW f).le
  have hZ : 0<Z := by
    unfold Z b
    convert orderedFKWireSliceAllOpen_pos s d J hJ (fun f => hJW f) using 2
  have hA (w : OES B M ⊕ G → Bool) : (∀ f : G,w (.inr f)=true) ↔ A w :=
    ⟨fun h => funext h,fun h f => congrFun h f⟩
  have hEqA : (fun w : OES B M ⊕ G → Bool => ∀ f : G,w (.inr f)=true)=A :=
    funext (fun w => propext (hA w))
  have hStop := orderedAnnulus_square_stopping_of_wire_bundles B M n N a sW dW JW
    (fun f => (hJW f).le) K g p hK hg hp j hB hAnt hBundle
  dsimp only at hStop
  have hStop' : orderedFKEventMass s d J (fun w => A w ∧ 2≤orderedAnnulusSquareCount B M (j N) n (w ∘ Sum.inl))≤
      (∑ i∈Finset.range N,orderedFKEventMass s d J
        (fun w => A w ∧ ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) (w ∘ Sum.inl))) +
      (1-p)^N*(∑ w, if A w then fkFreeBondMarginal s d J w *
        (((orderedAnnulusSquareCount B M (j 0) n (w ∘ Sum.inl))-1:ℕ):ℝ) else 0) := by
    simpa only [← hEqA] using hStop
  have hTerminal := orderedFKEventMass_mono s d J hJ
    (P:=fun w : OES B M ⊕ G → Bool => A w ∧ orderedAnnulusSquareFail B M n (w ∘ Sum.inl))
    (Q:=fun w => A w ∧ 2≤orderedAnnulusSquareCount B M (j N) n (w ∘ Sum.inl))
    (fun w h => ⟨h.1,orderedAnnulus_square_fail_count B M n (j N) hLast₀ hLast₁ _ h.2⟩)
  have h := div_le_div_of_nonneg_right (hTerminal.trans hStop') hZ.le
  rw [add_div,Finset.sum_div,mul_div_assoc] at h
  have hRaw := orderedFKWireSlice_raw s d J b
    (fun w => ((orderedAnnulusSquareCount B M (j 0) n w-1:ℕ):ℝ))
  have hRaw' :
      (∑ w, if A w then fkFreeBondMarginal s d J w *
        (((orderedAnnulusSquareCount B M (j 0) n (w ∘ Sum.inl))-1:ℕ):ℝ) else 0) =
      ∑ w, fkBoundarySliceWeight s d J (w,b) *
        (((orderedAnnulusSquareCount B M (j 0) n w)-1:ℕ):ℝ) := by
    unfold A
    convert hRaw using 2 <;> ext z <;> simp
  rw [hRaw'] at h
  have hObs (P : (OES B M → Bool) → Prop) :
      orderedFKEventMass s d J (fun w => A w ∧ P (w ∘ Sum.inl))/Z =
        orderedFKWireSliceAverage s d J (fun w => if P w then 1 else 0) := by
    unfold A Z b
    convert (orderedFKWireSliceAverage_indicator s d J P).symm using 2
    unfold finiteSlicePartition
    apply Finset.sum_congr (by ext z; simp)
    intro z _
    rfl
  rw [hObs (orderedAnnulusSquareFail B M n)] at h
  have hFs : (∑ i∈Finset.range N, orderedFKEventMass s d J
      (fun w => A w ∧ ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) (w ∘ Sum.inl))/Z) ≤ η := by
    refine le_trans (le_of_eq ?_) hFaces
    apply Finset.sum_congr rfl
    intro i _
    convert hObs (fun w => ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w) using 2
    funext w
    by_cases hw : orderedAnnulusFourFaceGood B n (j i) M a (hB i) w <;> simp [hw]
  have hI : (∑ w, fkBoundarySliceWeight s d J (w,b) *
      (((orderedAnnulusSquareCount B M (j 0) n w)-1:ℕ):ℝ))/Z ≤ I := by
    unfold orderedFKWireSliceAverage finiteSliceMean at hInitial
    unfold Z b
    convert hInitial using 2
    all_goals
      try unfold finiteSlicePartition
      apply Finset.sum_congr (by ext z; simp)
      intro z _
      rfl
  exact h.trans (add_le_add hFs (mul_le_mul_of_nonneg_left hI (pow_nonneg (sub_nonneg.mpr hp) N)))

end TFIMCKG
