module
public import TFIMCKG.OrderedFKPinSetFugacity
public import TFIMCKG.OrderedFKWiredMeshMarkBounds

/-! Enlarge an all-plus pin set while keeping the physical marked
edges unchanged. Stronger wiring equals a monotone color-hit tilt
of the weaker quotient's actual free FK weight. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators
set_option linter.style.haveILetI false

variable {V E : Type} [Fintype V] [Fintype E]

def orderedFKPinSetRaw (s d : E→V) (J : E→ℝ) (P : Set V) (a : E→Bool) : ℝ :=
  (2:ℝ)^Nat.card (fkUnpinnedCluster s d a P)*fkBondWeight J a

def orderedFKPinSetMean (s d : E→V) (J : E→ℝ) (P : Set V) (f : (E→Bool)→ℝ) : ℝ :=
  (∑ a,orderedFKPinSetRaw s d J P a*f a)/(∑ a,orderedFKPinSetRaw s d J P a)

theorem orderedFKPinSetRaw_eq_pinned (s d : E→V) (J : E→ℝ) (P : Set V) (a : E→Bool) :
    orderedFKPinSetRaw s d J P a=fkPinnedBondWeight s d (Finset.univ.filter (·∈P)) ∅ J true a := by
  rw [fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty]
  have h : (↑(Finset.univ.filter (·∈P)):Set V)=P := by ext x; simp
  rw [h] ; rfl


theorem orderedFKPinSetMean_mono (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (P Q : Set V) (hP : P.Nonempty) (hPQ : P⊆Q)
    (f : (E→Bool)→ℝ) (hf : ∀ a,0≤f a) (hm : Monotone f) :
    orderedFKPinSetMean s d J P f≤orderedFKPinSetMean s d J Q f := by
  let c := orderedWireCollapse P
  letI : Fintype (OrderedWireQuotientVertex P) := Fintype.ofFinite _
  let u := c∘s
  let v := c∘d
  let T : Finset (OrderedWireQuotientVertex P) := Finset.univ.filter (·∈c '' Q)
  let W := fkFreeBondMarginal u v J
  let g := fun a=>orderedFKAllTrueColorProbability u v a (T : Set _)
  have hT : (T : Set (OrderedWireQuotientVertex P))=c '' Q := by ext x; simp [T]
  have hWP (a : E→Bool) : W a=2*orderedFKPinSetRaw s d J P a := by
    unfold W fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters,←Nat.card_eq_fintype_card]
    rw [orderedWireCollapse_fugacityFactor s d a P hP]
    unfold orderedFKPinSetRaw
    ring
  have hWQ (a : E→Bool) : orderedFKPinSetRaw s d J Q a=W a*g a := by
    rw [show W a*g a=fkPinnedBondWeight u v T ∅ J true a from
      (orderedFKAllTrue_weight u v J a T).symm]
    rw [fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty,hT]
    unfold orderedFKPinSetRaw
    rw [orderedWireCollapse_unpinnedCount_image s d a P Q hP hPQ]
  have hs : 0< ∑ a,W a := fkFreePartition_pos u v J hJ
  have hG (a : E→Bool) : 0<g a := by
    unfold g orderedFKAllTrueColorProbability
    positivity
  have hgP : 0<∑ a,W a*g a := by
    let a : E→Bool := fun _=>false
    have hA : 0<W a := by
      unfold W fkFreeBondMarginal
      rw [fkFreeBondWeight_eq_two_pow_clusters]
      apply mul_pos (by positivity)
      unfold fkBondWeight
      exact Finset.prod_pos (fun e _=>Real.exp_pos _)
    exact (mul_pos hA (hG a)).trans_le
      (Finset.single_le_sum (fun b _=>mul_nonneg (fkFreeBondMarginal_nonneg u v J hJ b) (hG b).le)
        (Finset.mem_univ a))
  have hFKG := fkFreeBondMarginal_fkg u v J hJ f g hf (fun a=>(hG a).le) hm
    (orderedFKAllTrueColorProbability_monotone u v (T : Set _))
  change (∑ a,W a*f a)*(∑ a,W a*g a)≤(∑ a,W a)*(∑ a,W a*(f a*g a)) at hFKG
  have hLeft : orderedFKPinSetMean s d J P f=(∑ a,W a*f a)/(∑ a,W a) := by
    unfold orderedFKPinSetMean
    simp_rw [hWP,mul_assoc,←Finset.mul_sum]
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  have hRight : orderedFKPinSetMean s d J Q f=(∑ a,W a*(f a*g a))/(∑ a,W a*g a) := by
    unfold orderedFKPinSetMean
    simp_rw [hWQ,mul_assoc,mul_comm (g _) (f _)]
  rw [hLeft,hRight]
  apply (div_le_div_iff₀ hs hgP).2
  simpa only [mul_comm (∑ a,W a) _] using hFKG

end TFIMCKG
