module
public import TFIMCKG.OrderedFKDyadicDecodedFiniteness
public import TFIMCKG.OrderedFKLocalExactStabilization

/-! From simultaneous monotone ordered dyadic codes and their exact
pointwise sup, obtain equality of local physical mark sets eventually.
This is a deterministic decoder consequence, not a coupling theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical

variable {Γ : Type}

theorem orderedFKDyadicBridgeMarks_eventually_exact
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hMono : Monotone Ck) (hLe : ∀ n,Ck n≤C)
    (hSup : ∀ z,C z=true → ∃ n,Ck n z=true)
    (hCk : ∀ n,OrderedFKDyadicConsistent isDeath (Ck n))
    (hEk : ∀ i a n k,∀ᶠ m in atTop,Ck i∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (a : Γ) (ha : isDeath a=false)
    (hNo : ∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a a 1 n) :
    ∀ᶠ n in atTop,orderedFKDecodedTimes isDeath (Ck n) a=orderedFKDecodedTimes isDeath C a := by
  let A (k : ℕ) := orderedFKDecodedTimes isDeath (Ck k) a
  let U := orderedFKDecodedTimes isDeath C a
  refine orderedFK_marksets_increasing_eventually_eq A
    (fun i j hij=>orderedFKDecode_monotone_bridge isDeath (Ck i) (Ck j) (hMono hij) a ha)
    U (orderedFKDecodedTimes_finite hNo) ?_
    (fun i=>orderedFKDecode_monotone_bridge isDeath (Ck i) C (hLe i) a ha)
  intro t ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp hNo
  obtain ⟨i,hi,hTi⟩ := ht N
  have hc : C (a,N,i.val)=true := by
    simpa [orderedFKCodeOccupied,ha] using hi
  obtain ⟨k,hk⟩ := hSup (a,N,i.val) hc
  have hOcc : Ck k∈orderedFKCodeOccupied isDeath a N i.val := by
    simpa [orderedFKCodeOccupied,ha] using hk
  obtain ⟨s,hs,hSi⟩ := orderedFKDecodedTimes_from_occupied isDeath (Ck k) (hCk k)
    a (hEk k a) N i.val i.isLt hOcc
  have hs' := orderedFKDecode_monotone_bridge isDeath (Ck k) C (hLe k) a ha hs
  have e : t=s := orderedFKDecodedTime_same_stableCell_eq ht hs' N i.val i.isLt hTi hSi hN
  exact ⟨k,e.symm ▸ hs⟩

theorem orderedFKDyadicDeathMarks_eventually_exact
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hMono : Monotone Ck) (hLe : ∀ n,Ck n≤C)
    (hSup : ∀ z,C z=true → ∃ n,Ck n z=true)
    (a : Γ) (ha : isDeath a=true) (hFinite : (orderedFKDecodedTimes isDeath (Ck 0) a).Finite) :
    ∀ᶠ n in atTop,orderedFKDecodedTimes isDeath (Ck n) a=orderedFKDecodedTimes isDeath C a := by
  let A (k : ℕ) := orderedFKDecodedTimes isDeath (Ck k) a
  let U := orderedFKDecodedTimes isDeath C a
  refine orderedFK_marksets_decreasing_eventually_eq A
    (fun i j hij=>orderedFKDecode_antitone_death isDeath (Ck i) (Ck j) (hMono hij) a ha)
    U hFinite (fun i=>orderedFKDecode_antitone_death isDeath (Ck i) C (hLe i) a ha) ?_
  intro t ht hU
  change ¬ ∀ n,∃ i : Fin (2^n), C∈orderedFKCodeOccupied isDeath a n i.val ∧
    t∈orderedFKDyadicCell n i.val at hU
  obtain ⟨n,hn⟩ := not_forall.mp hU
  obtain ⟨i,_,hTi⟩ := ht n
  have hbit : C (a,n,i.val)=true := by
    cases hi : C (a,n,i.val)
    · have ho : C∈orderedFKCodeOccupied isDeath a n i.val := by
        simpa [orderedFKCodeOccupied,ha] using hi
      exact (hn ⟨i,ho,hTi⟩).elim
    · rfl
  obtain ⟨k,hk⟩ := hSup (a,n,i.val) hbit
  refine ⟨k,fun ht' => ?_⟩
  have ho := orderedFKDecodedTime_cell_occupied ht' n i.val hTi
  simp [orderedFKCodeOccupied,ha,hk] at ho

theorem orderedFKDyadicLocalMarksets_eventually_exact
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hMono : Monotone Ck) (hLe : ∀ n,Ck n≤C)
    (hSup : ∀ z,C z=true → ∃ n,Ck n z=true)
    (hCk : ∀ n,OrderedFKDyadicConsistent isDeath (Ck n))
    (hEk : ∀ i a n k,∀ᶠ m in atTop,Ck i∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (S : Finset Γ)
    (hNo : ∀ a∈S,∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a a 1 n)
    (hFinite : ∀ a∈S,(orderedFKDecodedTimes isDeath (Ck 0) a).Finite) :
    ∀ᶠ n in atTop,∀ a∈S,orderedFKDecodedTimes isDeath (Ck n) a=orderedFKDecodedTimes isDeath C a := by
  refine (eventually_all_finset S).2 fun a ha=>?_
  cases hd : isDeath a
  · exact orderedFKDyadicBridgeMarks_eventually_exact isDeath Ck C hMono hLe hSup hCk hEk
      a hd (hNo a ha)
  · exact orderedFKDyadicDeathMarks_eventually_exact isDeath Ck C hMono hLe hSup
      a hd (hFinite a ha)

end TFIMCKG
