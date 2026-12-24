module
public import TFIMCKG.OrderedAnnulusSameRowReference
public import TFIMCKG.OrderedFKFaceFreeComplete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The single fixed joining rectangle for any prescribed positive
decay exponent. It is selected before the annular scale, using only
the original collared free-face equilibrium suppliers. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval
set_option maxHeartbeats 1000000

structure OrderedAnnulusReferenceFromFaces (K g ζ : ℝ) where
  n : ℕ
  h : ℕ
  step : ℕ
  pad : ℕ
  width : ℕ
  depth : ℕ
  x₁ : Fin (n+1)
  x₂ : Fin (n+1)
  y : Fin (h+1)
  r : ℝ
  step_pos : 0<step
  width_pos : 1<width
  depth_pos : 0<depth
  depth_fit : depth+h<width
  horizontal : x₂.val=x₁.val+step
  left_fit : x₁.val<pad
  right_fit : n<x₁.val+pad
  rate : Real.exp (-ζ*(step:ℝ))≤r
  eventually_mesh : ∀ᶠ M : ℕ in atTop,
    r≤orderedAnnulusMeshSeamRate (@orderedRectBondSrc n h) (@orderedRectBondDst n h)
      (fun _ => K) g (x₁,y) (x₂,y) M

private theorem orderedAnnulus_poly_exp_nat (ζ : ℝ) (hζ : 0<ζ) (e : ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ)^e * Real.exp (-ζ*(t:ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (e:ℝ) ζ hζ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  simpa only [Function.comp_def,Real.rpow_natCast] using h

theorem orderedAnnulus_reference_from_collared
    (r : ℕ) (K g u m ζ : ℝ) (hA : 0≤u) (hAK : u<K) (hg : 0<g) (hm : 0<m) (hζ : 0<ζ)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    Nonempty (OrderedAnnulusReferenceFromFaces K g ζ) := by
  obtain ⟨A,c,C,hA₀,hc,hFace⟩ := orderedFKRectFreeFace_exponential r K g u m hA hAK hg hm hmag hI
  let c₀ : ℝ := Real.exp (-4*g)/(64*(2*(A:ℝ)+1)^8)
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  have hExp := orderedAnnulus_poly_exp_nat (2*ζ) (by positivity) 8
  have hPoly : ∀ᶠ t : ℕ in atTop, (t:ℝ)^8*Real.exp (-(2*ζ)*(t:ℝ))<c₀ :=
    (tendsto_order.mp hExp).2 _ hc₀
  have hDecay : Tendsto (fun t : ℕ => C*Real.exp (-c*(t:ℝ))) atTop (𝓝 0) := by
    have hcst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have he := hcst.mul (orderedAnnulus_poly_exp_nat c hc 0)
    simpa only [pow_zero,one_mul,mul_zero] using he
  have hHalf : ∀ᶠ t : ℕ in atTop, C*Real.exp (-c*(t:ℝ))<1/2 :=
    (tendsto_order.mp hDecay).2 _ (by norm_num)
  have hExists : ∃ t : ℕ, 1≤t ∧ C*Real.exp (-c*(t:ℝ))<1/2 ∧
      (t:ℝ)^8*Real.exp (-(2*ζ)*(t:ℝ))<c₀ :=
    ((eventually_ge_atTop 1).and (hHalf.and hPoly)).exists
  obtain ⟨t,ht,hFail,htest⟩ := hExists
  let L := 2*A*t
  have hAt : t≤A*t := by simpa only [one_mul] using Nat.mul_le_mul_right t hA₀
  have hL : A*t+A*t=L := by unfold L; ring
  have htL : t≤L := by omega
  let : MeasurableSpace (OrderedRectBond L L ⊕ OrderedRectSite L L) := ⊤
  let : MeasurableSingletonClass (OrderedRectBond L L ⊕ OrderedRectSite L L) := ⟨fun _ => trivial⟩
  let JA : OrderedRectBond L L → ℝ := fun _ => K
  have hK : 0≤K := hA.trans hAK.le
  let P : OrderedRectSite L L → Prop := (·∈orderedRectBottomSources (orderedRectFaceInterval (A*t) t))
  let Q : OrderedRectSite L L → Prop := (·∈orderedRectRowBand t 0 (L+1))
  have hF : orderedCircleFaceArmFailure (@orderedRectBondSrc L L) (@orderedRectBondDst L L)
      JA (fun _=>hK) g hg.le P Q<1/2 :=
    (hFace L L t t (A*t) ⊤ inferInstance (by omega) le_rfl le_rfl hL.le (by omega)).trans_lt hFail
  obtain ⟨x,y,hx,hy,hxy⟩ := orderedAnnulusFace_to_plainSeam (@orderedRectBondSrc L L)
    (@orderedRectBondDst L L) JA (fun _=>hK) g hg P Q hF
  let p : ℝ := Real.exp (-2*g)/(8*(Fintype.card (OrderedRectSite L L × OrderedRectSite L L):ℝ))
  have hp : 0<p := by unfold p; positivity
  have hx₀ : x.2.val=0 := by
    change x∈orderedRectBottomSources (orderedRectFaceInterval (A*t) t) at hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    rw [← hi]
    rfl
  have hy₀ : y.2.val=t := (Finset.mem_filter.mp hy).2.1
  let a : OrderedRectSite (3*L) L := (⟨L,by omega⟩,x.1)
  let b : OrderedRectSite (3*L) L := (⟨L+2*t,by omega⟩,x.1)
  let : MeasurableSpace (OrderedRectBond (3*L) L ⊕ OrderedRectSite (3*L) L) := ⊤
  let : MeasurableSingletonClass (OrderedRectBond (3*L) L ⊕ OrderedRectSite (3*L) L) := ⟨fun _ => trivial⟩
  have hSmall := orderedAnnulusMeshSeamRate_eventually_lower (@orderedRectBondSrc L L)
    (@orderedRectBondDst L L) JA (fun _=>hK) g hg x y p hxy
  have hBig : ∀ᶠ M : ℕ in atTop,
      p*p≤orderedAnnulusMeshSeamRate (@orderedRectBondSrc (3*L) L) (@orderedRectBondDst (3*L) L)
        (fun _=>K) g a b M :=
    hSmall.mono fun M hM => orderedAnnulus_meshSeam_mirror_concat L t htL M K g p hK hg hp.le x y hx₀ hy₀ hM
  have hLimit := ge_of_tendsto (orderedAnnulusMeshSeamRate_tendsto (@orderedRectBondSrc (3*L) L)
    (@orderedRectBondDst (3*L) L) (fun _=>K) (fun _=>hK) g hg a b) hBig
  have hpExact : p*p = Real.exp (-4*g)/(64*((L:ℝ)+1)^8) := by
    unfold p
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [div_mul_div_comm,← Real.exp_add]
    congr 1 <;> ring
  have hL' : (L:ℝ)+1≤(2*(A:ℝ)+1)*(t:ℝ) := by
    have ht' : 1≤(t:ℝ) := by exact_mod_cast ht
    unfold L
    push_cast
    nlinarith only [ht']
  have hPow : ((L:ℝ)+1)^8≤((2*(A:ℝ)+1)*(t:ℝ))^8 :=
    pow_le_pow_left₀ (by positivity) hL' _
  have hSig : Real.exp (-ζ*((2*t:ℕ):ℝ))<p*p := by
    rw [hpExact]
    apply (lt_div_iff₀ (by positivity)).mpr
    have ht' := (lt_div_iff₀ (by positivity : 0<64*(2*(A:ℝ)+1)^8)).mp htest
    calc
      _ ≤ Real.exp (-ζ*((2*t:ℕ):ℝ))*(64*((2*(A:ℝ)+1)*(t:ℝ))^8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by norm_num)) (Real.exp_nonneg _)
      _ = ((t:ℝ)^8*Real.exp (-(2*ζ)*(t:ℝ)))*(64*(2*(A:ℝ)+1)^8) := by
        push_cast
        rw [mul_pow,show -ζ*(2*(t:ℝ))=-(2*ζ)*(t:ℝ) by ring]
        ring
      _ < _ := ht'
  let s := (Real.exp (-ζ*((2*t:ℕ):ℝ))+p*p)/2
  have hs₁ : Real.exp (-ζ*((2*t:ℕ):ℝ))≤s := by unfold s; linarith only [hSig]
  have hs₂ : s<p*p := by unfold s; linarith only [hSig]
  refine ⟨⟨3*L,L,2*t,3*L+1,L+2,1,a.1,b.1,a.2,s,?_,?_,?_,?_,?_,?_,?_,hs₁,?_⟩⟩
  · omega
  · omega
  · omega
  · omega
  · rfl
  · change L<3*L+1
    omega
  · change 3*L<L+(3*L+1)
    omega
  · exact orderedAnnulusMeshSeamRate_eventually_lower (@orderedRectBondSrc (3*L) L)
      (@orderedRectBondDst (3*L) L) (fun _=>K) (fun _=>hK) g hg a b s (hs₂.trans_le hLimit)

end TFIMCKG
