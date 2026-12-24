module
public import TFIMCKG.OrderedFKFaceReferenceStrip

/-! Full deterministic scale selection for the exposed-face spatial
supplier. The strip height and width are chosen as explicit affine
functions of the prescribed target row; a single margin multiplier
works for all lengths and heights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical Interval

private theorem orderedFace_strict_ratio (K τ : ℝ) (hK : 0 < K) (hτ : 0 < τ) :
    ∃ B : ℕ, 1 ≤ B ∧ 16*K ≤ τ*(B:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (16*K/τ)
  have hPos : 0 < (B:ℝ) := (div_pos (by positivity) hτ).trans hB
  have hB₁ : 1 ≤ B := by
    have h : 0 < B := by exact_mod_cast hPos
    omega
  exact ⟨B,hB₁,by linarith only [(div_lt_iff₀ hτ).mp hB]⟩

/-- The prescribed exposed row interval now satisfies the exponential
no-contact estimate of Lemma 3.5 in a free half-rectangle, with one
fixed corridor depth and margin multiplier. The remaining named
hypotheses are the equilibrium magnetization and line-response
suppliers used to prove the original wide-strip theorem. -/
theorem orderedFKRectFace_upperNoContact_scaleFit
    (r : ℕ) (K g u m : ℝ) (hA : 0 ≤ u) (hAK : u < K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, 1 ≤ A ∧
    ∀ (N H t a left : ℕ) (hd : 2*r+2 ≤ H)
      (μ : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H))
      (_ : @MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) μ),
      2*r+2 < t → 0 < a → a ≤ t → A*t ≤ left → left+A*t ≤ N → A*t ≤ H →
      orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g
        (orderedRectFaceOldMask N H (2*r+2)) (· ∈ (orderedRectFaceInterval left a).map (orderedRectFaceEmbed hd))
        (· ∈ orderedRectRowBand t 0 (N+1)) (fun _ => hA.trans hAK.le) hg.le ≤
        Real.exp (-((2*m^2*(K-u))/8)*(a:ℝ)) := by
  let τ := 2*m^2*(K-u)
  have hK : 0 < K := hA.trans_lt hAK
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨B,hB,hRate⟩ := orderedFace_strict_ratio K τ hK hτ
  let A := B*(r+4)+(2*r+4)
  have hA₁ : 1 ≤ A := by dsimp [A]; omega
  refine ⟨A,hA₁,?_⟩
  intro N H t a left hd μ hμ ht ha hAt hL hR hH
  let := μ
  let := hμ
  let x₀ := 1
  let y₀ := r+1
  let p := r+1
  let q := t-(r+1)
  let h := q+r+1
  let H₀ := y₀+h+r+1
  let base := t+r+3
  let n := B*base
  let N₀ := n+2
  let d := 2*r+2
  have ht₀ : 1 ≤ t := by omega
  have ht' : y₀+q = t := by dsimp [y₀,q]; omega
  have hd' : y₀+p = d := by dsimp [y₀,p,d]; omega
  have hSide0 : h+1 ≤ base := by dsimp [h,q,base]; omega
  have hr0 : r ≤ base := by dsimp [base]; omega
  have hn₀ : base ≤ n := by
    simpa only [one_mul] using Nat.mul_le_mul_right base hB
  have hw : a ≤ n+1 := by dsimp [base] at hn₀; omega
  have hBaseFit : base ≤ (r+4)*t := by
    have he : r+3 ≤ (r+3)*t := by
      simpa only [mul_one] using Nat.mul_le_mul_left (r+3) ht₀
    dsimp [base]
    rw [show r+4 = (r+3)+1 by omega, Nat.add_mul,one_mul]
    omega
  have hFitN : N₀ ≤ A*t := by
    have hMul : B*base ≤ B*((r+4)*t) := Nat.mul_le_mul_left B hBaseFit
    have h2 : 2 ≤ (2*r+4)*t := by
      have h2' : 2*r+4 ≤ (2*r+4)*t := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2*r+4) ht₀
      omega
    dsimp [N₀,n,A]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hFitH : H₀ ≤ A*t := by
    have hEq : H₀ = t+(2*r+2) := by dsimp [H₀,h,y₀] at *; omega
    have h' : 2*r+2 ≤ (2*r+2)*t := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2*r+2) ht₀
    have h'' : (2*r+3)*t ≤ A*t := Nat.mul_le_mul_right t (by dsimp [A]; omega)
    rw [hEq]
    apply le_trans _ h''
    rw [show 2*r+3 = (2*r+2)+1 by omega,Nat.add_mul,one_mul]
    omega
  have hCost : 4*K*(base:ℝ) ≤ τ*((n:ℝ)+1)/4 := by
    have h1 : 4*K ≤ τ*(B:ℝ)/4 := by linarith only [hRate]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (base:ℝ))
    have h3 : (n:ℝ) = (B:ℝ)*(base:ℝ) := by simp [n]
    rw [h3]
    nlinarith only [h2,hτ.le]
  have hSide : 4*K*((h+1:ℕ):ℝ) ≤ τ*((n:ℝ)+1)/4 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hSide0) (by positivity)).trans hCost
  have hWide : (4*(r:ℝ))*K ≤ τ*((n:ℝ)+1)/4 := by
    have hr : (r:ℝ) ≤ (base:ℝ) := by exact_mod_cast hr0
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*K)
    exact (show 4*(r:ℝ)*K ≤ 4*K*(base:ℝ) from by nlinarith only [h2]).trans hCost
  let : MeasurableSpace (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1)) := ⊤
  let : MeasurableSingletonClass (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1)) := ⟨fun _ => trivial⟩
  let : MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit)) := ⊤
  let : MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit)) :=
    ⟨fun _ => trivial⟩
  let : MeasurableSpace ((OrderedRectBond N₀ H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N₀ H₀ ⊕ Unit)) := ⊤
  let : MeasurableSingletonClass ((OrderedRectBond N₀ H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N₀ H₀ ⊕ Unit)) :=
    ⟨fun _ => trivial⟩
  let : MeasurableSpace (OrderedRectBond N₀ H₀ ⊕ OrderedRectSite N₀ H₀) := ⊤
  let : MeasurableSingletonClass (OrderedRectBond N₀ H₀ ⊕ OrderedRectSite N₀ H₀) := ⟨fun _ => trivial⟩
  have hL' : x₀+(n+1) ≤ left := by
    have hN := hFitN.trans hL
    dsimp [N₀,x₀] at *
    omega
  have hV : d-(y₀+p)+H₀ ≤ H := by rw [hd',Nat.sub_self,Nat.zero_add]; exact hFitH.trans hH
  have hFinal := orderedFKRectFace_upperNoContact_from_collared
    (n:=n) (h:=h) (N₀:=N₀) (H₀:=H₀) (x₀:=x₀) (y₀:=y₀) (r:=r)
    (by dsimp [x₀,N₀]; omega) (by dsimp [x₀]; omega)
    (by dsimp [H₀]; omega) (by dsimp [y₀]; omega)
    p q (by dsimp [p]; omega) (by dsimp [p,q]; omega) (by dsimp [h]; omega)
    a d left ha hw hd hd'.le hL'
    ((Nat.add_le_add_left hFitN _).trans hR) hV
    K g u m hA hAK hg hm (hmag n (h+1)) hI hSide hWide
  rw [hd',Nat.sub_self,Nat.zero_add,ht'] at hFinal
  exact hFinal

end TFIMCKG
