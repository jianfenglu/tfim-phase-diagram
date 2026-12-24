module
public import TFIMCKG.OrderedFKDyadicExactLocalLimit

/-! Exact local mark stabilization in a *decreasing* common wired
coupling follows by dualizing the code bits and the death classifier
together. It requires a genuine common coupling and the stated finite
decoded counts; weak convergence by itself is not such a coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical

variable {Γ : Type}

def orderedFKDyadicComplementCode (C : OrderedFKDyadicIndex Γ→Bool) :
    OrderedFKDyadicIndex Γ→Bool := fun z=> !C z

theorem orderedFKDyadicComplement_occupied
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a : Γ) (n i : ℕ) :
    orderedFKDyadicComplementCode C∈orderedFKCodeOccupied (fun z=> !isDeath z) a n i ↔
      C∈orderedFKCodeOccupied isDeath a n i := by
  change ((!C (a,n,i))= !(!isDeath a)) ↔ C (a,n,i)= !isDeath a
  cases C (a,n,i) <;> cases isDeath a <;> decide

theorem orderedFKDyadicComplement_decodedTimes
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a : Γ) :
    orderedFKDecodedTimes (fun z=> !isDeath z) (orderedFKDyadicComplementCode C) a =
      orderedFKDecodedTimes isDeath C a := by
  ext t
  simp only [orderedFKDecodedTimes,Set.mem_ofPred_eq,orderedFKDyadicComplement_occupied]

theorem orderedFKDyadicComplement_endpointEvent
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a : Γ) (n k m : ℕ) :
    orderedFKDyadicComplementCode C∈orderedFKDyadicEndpointEvent (fun z=> !isDeath z) a n k m ↔
      C∈orderedFKDyadicEndpointEvent isDeath a n k m := by
  simp only [orderedFKDyadicEndpointEvent,Set.mem_union,orderedFKDyadicComplement_occupied]

theorem orderedFKDyadicComplement_pairEvent
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (a b : Γ) (s n : ℕ) :
    orderedFKDyadicComplementCode C∈orderedFKDyadicPairEvent (fun z=> !isDeath z) a b s n ↔
      C∈orderedFKDyadicPairEvent isDeath a b s n := by
  simp only [orderedFKDyadicPairEvent,Set.mem_iUnion]
  refine exists_congr fun i=>?_
  by_cases h : (a,i.val)=(b,i.val+s)
  · simp [h]
  · simp only [h,ite_false,Set.mem_inter_iff,orderedFKDyadicComplement_occupied]

theorem orderedFKDyadicComplement_consistent
    (isDeath : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool)
    (hC : OrderedFKDyadicConsistent isDeath C) :
    OrderedFKDyadicConsistent (fun z=> !isDeath z) (orderedFKDyadicComplementCode C) := by
  intro a n i
  have h := congrArg Bool.not (hC a n i)
  cases hd : isDeath a <;>
    cases h0 : C (a,n+1,2*i) <;> cases h1 : C (a,n+1,2*i+1) <;>
    simpa [orderedFKDyadicComplementCode,hd,h0,h1] using h

/-- In a decreasing wired sequence, the physical bridge marks are
decreasing and the death marks are increasing. The latter require a
finite limiting count (from absent same-tag neighboring fine cells);
the former need only finite decoded count in the starting volume. -/
theorem orderedFKDyadicWiredLocalMarksets_eventually_exact
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hAnti : Antitone Ck) (hGe : ∀ n,C≤Ck n)
    (hInf : ∀ z,C z=false → ∃ n,Ck n z=false)
    (hCk : ∀ n,OrderedFKDyadicConsistent isDeath (Ck n))
    (hEk : ∀ i a n k,∀ᶠ m in atTop,Ck i∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (S : Finset Γ)
    (hNo : ∀ a∈S,isDeath a=true → ∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a a 1 n)
    (hFinite : ∀ a∈S,isDeath a=false → (orderedFKDecodedTimes isDeath (Ck 0) a).Finite) :
    ∀ᶠ n in atTop,∀ a∈S,orderedFKDecodedTimes isDeath (Ck n) a=orderedFKDecodedTimes isDeath C a := by
  let d' := fun a=> !isDeath a
  let c' := fun k=>orderedFKDyadicComplementCode (Ck k)
  let c := orderedFKDyadicComplementCode C
  have hrev {a b : Bool} (h : a≤b) : (!b)≤(!a) := by
    cases a <;> cases b
    · decide
    · decide
    · exact (by decide : ¬((true:Bool)≤false)) h |>.elim
    · decide
  have hM : Monotone c' := fun i j hij z=>hrev (hAnti hij z)
  have hL : ∀ n,c' n≤c := fun n z=>hrev (hGe n z)
  have hS : ∀ z,c z=true → ∃ n,c' n z=true := by
    intro z h
    have h0 : C z=false := by simpa [c,orderedFKDyadicComplementCode] using h
    obtain ⟨n,hn⟩ := hInf z h0
    exact ⟨n,by simp [c',orderedFKDyadicComplementCode,hn]⟩
  have hK (n : ℕ) : OrderedFKDyadicConsistent d' (c' n) :=
    orderedFKDyadicComplement_consistent isDeath (Ck n) (hCk n)
  have hE (i : ℕ) (a : Γ) (n k : ℕ) :
      ∀ᶠ m in atTop,c' i∉orderedFKDyadicEndpointEvent d' a n k m :=
    (hEk i a n k).mono fun m hm hmem=>
      hm ((orderedFKDyadicComplement_endpointEvent isDeath (Ck i) a n k m).mp hmem)
  apply (eventually_all_finset S).2
  intro a ha
  cases hd : isDeath a
  · have hf : (orderedFKDecodedTimes d' (c' 0) a).Finite := by
      change (orderedFKDecodedTimes (fun z=> !isDeath z) (orderedFKDyadicComplementCode (Ck 0)) a).Finite
      rw [orderedFKDyadicComplement_decodedTimes]
      exact hFinite a ha hd
    have h := orderedFKDyadicDeathMarks_eventually_exact d' c' c hM hL hS a
      (by simp [d',hd]) hf
    simpa only [d',c',c,orderedFKDyadicComplement_decodedTimes] using h
  · have hn : ∀ᶠ n in atTop,c∉orderedFKDyadicPairEvent d' a a 1 n :=
      (hNo a ha hd).mono fun n hm hmem=>
        hm ((orderedFKDyadicComplement_pairEvent isDeath C a a 1 n).mp hmem)
    have h := orderedFKDyadicBridgeMarks_eventually_exact d' c' c hM hL hS hK hE a
      (by simp [d',hd]) hn
    simpa only [d',c',c,orderedFKDyadicComplement_decodedTimes] using h

end TFIMCKG
