module
public import TFIMCKG.OrderedAnnulusWireBoundarySuppliers

/-! The initial wired label bill is controlled by the closed temporal
bits on the genuine noncorner frontier. No independence of rod deaths
or monotonicity of the label count is asserted. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 950000

theorem orderedAnnulusWireSquare_antitone_le_free {G : Type} [Fintype G]
    (B M : ℕ) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0<JW f)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (F : (OES B M → Bool) → ℝ) (hF : Antitone F) (L : ℝ) (hL : 0<L) (hCap : ∀ w,F w≤L) :
    orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
      (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW) F ≤
      orderedAnnulusSquareAverage B M K g F := by
  letI : DecidableEq (OES B M) := Classical.decEq _
  let s := Sum.elim (orderedAnnulusSquareS B M) sW
  let d := Sum.elim (orderedAnnulusSquareD B M) dW
  let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
  let b : G → Bool := fun _ => true
  have hJ (e : OES B M ⊕ G) : 0≤J e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact (hJW f).le
  have hz : 0<finiteSlicePartition (fkBoundarySliceWeight s d J) b := by
    simpa only [b] using orderedFKWireSliceAllOpen_pos s d J hJ (fun f => hJW f)
  let f (a : OES B M → Bool) := F a / L
  have hf : Antitone f := fun _ _ hh => div_le_div_of_nonneg_right (hF hh) hL.le
  have hf₁ (w) : f w≤1 := (div_le_one hL).mpr (hCap w)
  have h := orderedFKIntrinsicSlice_decreasing_le_free s d J hJ b hz f hf hf₁
  have hSL :
      finiteSliceMean (fkBoundarySliceWeight s d J) (fun a => f a.1) b =
      orderedFKWireSliceAverage s d J F / L := by
    unfold finiteSliceMean orderedFKWireSliceAverage f
    have hh : (∑ a, fkBoundarySliceWeight s d J (a,b) * (F a / L)) =
          (∑ a, fkBoundarySliceWeight s d J (a,b)*F a)/L := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_div_assoc]
    rw [hh,div_right_comm]
    apply congrArg (· / L)
    unfold finiteSliceMean finiteSlicePartition
    apply congrArg₂ (· / ·)
    all_goals
      apply Finset.sum_congr (by ext z; simp)
      intro z _
      rfl
  have hFL : fkFreeAverage (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) f =
      orderedAnnulusSquareAverage B M K g F / L := by
    unfold fkFreeAverage orderedAnnulusSquareAverage f
    let W := fkFreeBondMarginal (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl)
    have hh : (∑ a,W a*(F a/L))=(∑ a,W a*F a)/L := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_div_assoc]
    change ((∑ a,W a*(F a/L))/(∑ a,W a))=((∑ a,W a*F a)/(∑ a,W a))/L
    rw [hh,div_right_comm]
  rw [hSL,hFL] at h
  exact (div_le_div_iff_of_pos_right hL).mp h

def orderedAnnulusInitialRodProxy (B M : ℕ) (F : Finset (OrderedRectSite (2*B) (2*B)))
    (w : OES B M → Bool) : ℝ :=
  ∑ x∈F, (1+(orderedAnnulusClockDeaths M x w:ℝ))

theorem orderedAnnulusInitialRodProxy_antitone (B M : ℕ) (F : Finset (OrderedRectSite (2*B) (2*B))) :
    Antitone (orderedAnnulusInitialRodProxy B M F) := by
  intro p q hpq
  apply Finset.sum_le_sum
  intro x _
  apply add_le_add_right
  apply Nat.cast_le.mpr
  unfold orderedAnnulusClockDeaths
  apply Finset.card_le_card
  intro t ht
  have hqt := (Finset.mem_filter.mp ht).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have hp := hpq (.inr (x,t))
  rw [hqt] at hp
  cases hh : p (.inr (x,t))
  · rfl
  · exact False.elim ((by decide : ¬((true:Bool)≤false)) (hh ▸ hp))

theorem orderedAnnulusInitialRodProxy_cap (B M : ℕ) (F : Finset (OrderedRectSite (2*B) (2*B)))
    (w : OES B M → Bool) : orderedAnnulusInitialRodProxy B M F w≤(F.card:ℝ)*((M:ℝ)+2) := by
  unfold orderedAnnulusInitialRodProxy
  calc
    _ ≤ ∑ _ ∈ F, ((M:ℝ)+2) := by
      apply Finset.sum_le_sum
      intro x _
      have hN : orderedAnnulusClockDeaths M x w≤M+1 := by
        unfold orderedAnnulusClockDeaths
        simpa only [Finset.card_univ,Fintype.card_fin] using
          Finset.card_le_card (Finset.filter_subset (s:=(Finset.univ : Finset (Fin (M+1))))
            (fun t => w (.inr (x,t))=false))
      have hR : (orderedAnnulusClockDeaths M x w:ℝ)≤(M:ℝ)+1 := by exact_mod_cast hN
      linarith
    _ = _ := by simp [mul_add]

theorem orderedAnnulusInitialRodProxy_average (B M : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (F : Finset (OrderedRectSite (2*B) (2*B))) :
    orderedAnnulusSquareAverage B M K g (orderedAnnulusInitialRodProxy B M F) ≤ (F.card:ℝ)*(1+2*g) := by
  letI : DecidableEq (OES B M) := Classical.decEq _
  let s := orderedAnnulusSquareS B M
  let d := orderedAnnulusSquareD B M
  let J := orderedAnnulusSquareK B M K g
  let W := fkFreeBondMarginal s d J
  let Z := fkFreePartition s d J
  have hJ : ∀ e,0≤J e := graphFKCoupling_nonneg M _ g hg (fun _ => hK)
  have hZ : 0<Z := fkFreePartition_pos s d J hJ
  change fkFreeAverage s d J (orderedAnnulusInitialRodProxy B M F)≤_
  unfold fkFreeAverage
  apply (div_le_iff₀ hZ).mpr
  change (∑ w,W w*orderedAnnulusInitialRodProxy B M F w)≤((F.card:ℝ)*(1+2*g))*Z
  unfold orderedAnnulusInitialRodProxy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _∈F,(1+2*g)*Z := by
      apply Finset.sum_le_sum
      intro x _
      have hd := orderedAnnulusClockDeaths_weighted M (@orderedRectBondSrc (2*B) (2*B))
        (@orderedRectBondDst (2*B) (2*B)) (fun _ => K) g (fun _ => hK) hg x (fun _ => True)
        (by intro t a c; exact Iff.rfl)
      have hd' : (∑ w,W w*(orderedAnnulusClockDeaths M x w:ℝ))≤(2*g)*Z := by
        simp only [ite_true,orderedFKEventMass] at hd
        convert hd using 1
        · apply Finset.sum_congr (by ext w; simp)
          intro w _
          rfl
        · apply congrArg ((2*g)*·)
          unfold Z fkFreePartition
          apply Finset.sum_congr (by ext w; simp)
          intro w _
          rfl
      simp_rw [mul_add,mul_one]
      rw [Finset.sum_add_distrib]
      change Z+(∑ w,W w*(orderedAnnulusClockDeaths M x w:ℝ))≤_
      nlinarith only [hd']
    _ = _ := by simp [mul_assoc]

theorem orderedAnnulus_square_wire_initial {G : Type} [Fintype G]
    (B M j n : ℕ) (hj : 0<j) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0<JW f)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
      (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
      (fun w => ((orderedAnnulusSquareCount B M j n w-1:ℕ):ℝ)) ≤
      ((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g) := by
  let F := orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j
  letI : DecidableEq (OES B M) := Classical.decEq _
  let s := Sum.elim (orderedAnnulusSquareS B M) sW
  let d := Sum.elim (orderedAnnulusSquareD B M) dW
  let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
  let b : G → Bool := fun _ => true
  have hJ (e : OES B M ⊕ G) : 0≤J e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact (hJW f).le
  have hCover : ∀ z : OVS B M, orderedAnnulusSquareFront B M j z → z.1∈F := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have hWhole : ∀ z∈F, ∀ t : Fin (M+1), orderedAnnulusSquareR B M j (z,t) := by
    intro z hz t
    exact (orderedAnnulusFrontierSites_radius hz).ge
  have hBound (w : OES B M → Bool) :
      ((orderedAnnulusSquareCount B M j n w-1:ℕ):ℝ)≤orderedAnnulusInitialRodProxy B M F w := by
    have hCard := orderedAnnulusInitialFrontier_card (@orderedRectBondSrc (2*B) (2*B))
      (@orderedRectBondDst (2*B) (2*B)) w (orderedAnnulusSquareR B M j)
      (orderedAnnulusSquareSource B M n) (orderedAnnulusSquareFront B M j) F hCover hWhole
    have hN : orderedAnnulusSquareCount B M j n w-1≤∑ u∈F,(1+orderedAnnulusClockDeaths M u w) :=
      (Nat.sub_le _ 1).trans hCard
    unfold orderedAnnulusInitialRodProxy
    exact_mod_cast hN
  have hDom : orderedFKWireSliceAverage s d J (fun w => ((orderedAnnulusSquareCount B M j n w-1:ℕ):ℝ))≤
      orderedFKWireSliceAverage s d J (orderedAnnulusInitialRodProxy B M F) := by
    unfold orderedFKWireSliceAverage finiteSliceMean
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg
      (fun v _ => fkFreeBondMarginal_nonneg s d J hJ _))
    apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_left (hBound v) (fkFreeBondMarginal_nonneg s d J hJ _)
  let L : ℝ := (F.card:ℝ)*((M:ℝ)+2)+1
  have hL : 0<L := by unfold L; positivity
  have hSup := orderedAnnulusWireSquare_antitone_le_free B M sW dW JW hJW K g hK hg
    (orderedAnnulusInitialRodProxy B M F) (orderedAnnulusInitialRodProxy_antitone B M F) L hL
    (fun w => (orderedAnnulusInitialRodProxy_cap B M F w).trans (by unfold L; linarith))
  have hC : (F.card:ℝ)≤((2*(2*B+2*B+2):ℕ):ℝ) := by
    exact_mod_cast orderedAnnulusFrontierSites_card (2*B) (2*B) (B,B) j hj
  exact hDom.trans (hSup.trans ((orderedAnnulusInitialRodProxy_average B M K g hK hg F).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))))

end TFIMCKG
