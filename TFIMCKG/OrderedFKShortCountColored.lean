module
public import TFIMCKG.OrderedFKShortCountLaplace

/-! The actual residue partition is sewn together without assuming
independence across colors. The bound is valid for any exterior
posterior, provided its within-color intersection inequalities hold. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators ENNReal

variable {Ω X I : Type*} [Fintype Ω] [Fintype I] [Nonempty I]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def orderedFKColorPart (S : Finset X) (color : X→I) (i : I) : Finset X :=
  S.filter (fun x=>color x=i)

theorem orderedFKColorPart_card (S : Finset X) (color : X→I) :
    (∑ i,(orderedFKColorPart S color i).card)=S.card := by
  simpa [orderedFKColorPart] using
    Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset I) color

theorem orderedFKCount_color_sum (S : Finset X) (color : X→I) (P : X→Ω→Prop) (ω : Ω) :
    (∑ i,orderedFKCount (orderedFKColorPart S color i) P ω)=orderedFKCount S P ω := by
  simp_rw [orderedFKCount_eq_indicator,orderedFKColorPart,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _=>by simp [Finset.sum_ite_eq])

theorem orderedFKShortCount_colored_tail
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (P : X→Ω→Prop) (S : Finset X) (color : X→I)
    (m : ℝ) (hm : 0≤m) (hm₁ : 3*m/4≤1)
    (hSep : ∀ i,∀ T⊆orderedFKColorPart S color i,
      orderedMeasuredEventMass w (fun ω=>∀ x∈T,¬P x ω)≤(1-3*m/4)^T.card) :
    orderedMeasuredEventMass w (fun ω=>orderedFKCount S P ω≤m*(S.card:ℝ)/2)≤
      Real.exp (-(m*(S.card:ℝ)/(40*(Fintype.card I:ℝ)))) := by
  let μ := orderedFKAtomicMeasure w
  let C (i : I) := orderedFKColorPart S color i
  let X₀ (i : I) (ω : Ω) := orderedFKCount (C i) P ω
  let z := m*(S.card:ℝ)/2
  let D : ℝ := Fintype.card I
  let t := 1/(4*D)
  have hD : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos
  have ht : 0≤t := by unfold t; positivity
  have hDt : D*t=1/4 := by unfold t; field_simp
  have hClass (i : I) :=
    orderedFKShortCount_class_laplace w hw P (C i) m hm hm₁ (hSep i)
  have hLocal : ∀ i∈(Finset.univ : Finset I),
      (∫⁻ ω,ENNReal.ofReal (Real.exp (-(((Finset.univ : Finset I).card:ℝ)*t*X₀ i ω))) ∂μ)≤
      ENNReal.ofReal (Real.exp (-(3*m/20*(C i).card))) := by
    intro i _
    simp only [Finset.card_univ]
    change (∫⁻ ω,ENNReal.ofReal (Real.exp (-(D*t*X₀ i ω))) ∂μ)≤_
    rw [hDt,orderedFKAtomic_lintegral w hw _ (fun x=>(Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [X₀,neg_mul] using hClass i
  have hMeasure : ∀ i∈(Finset.univ : Finset I),Measurable (X₀ i) :=
    fun _ _ => measurable_of_countable _
  have hBound := orderedArmColored_lower_tail μ Finset.univ Finset.univ_nonempty X₀ hMeasure
    (3*m/20) t z ht (fun i=>(C i).card) hLocal
  have hCard : (∑ i,((C i).card:ℝ))=(S.card:ℝ) := by exact_mod_cast orderedFKColorPart_card S color
  have hEq (ω : Ω) : (∑ i,X₀ i ω)=orderedFKCount S P ω :=
    orderedFKCount_color_sum S color P ω
  rw [Finset.card_univ,hCard] at hBound
  have he : t*z-(3*m/20*(S.card:ℝ))/(Fintype.card I:ℝ)=-(m*(S.card:ℝ)/(40*D)) := by
    unfold t z D
    ring
  have hL : μ {ω | orderedFKCount S P ω ≤ z} ≤
      ENNReal.ofReal (Real.exp (-(m*(S.card:ℝ)/(40*D)))) := by
    simpa only [hEq,he] using hBound
  rw [orderedFKAtomic_apply w hw] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hL

end TFIMCKG
