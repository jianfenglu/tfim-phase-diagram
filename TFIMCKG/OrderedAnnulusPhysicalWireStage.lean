module
public import TFIMCKG.OrderedAnnulusPhysicalProfile
public import TFIMCKG.OrderedAnnulusWireProjection

/-! The stopped recursion with literal old physical labels and a fixed
all-open wire context. Wiring never participates in intrinsic paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 800000

structure OrderedAnnulusPhysicalWireStageBundle {G : Type} [Fintype G]
    (B M j j' n : ℕ) (K g p : ℝ)
    (sW dW : G → OVS B M) (JW : G → ℝ)
    (x : OrderedAnnulusPhysicalProfile B M j) where
  Tests : Finset (OrderedAnnulusPhysicalLabel B M j x)
  Support : OrderedAnnulusPhysicalLabel B M j x → Finset (OES B M)
  Success : OrderedAnnulusPhysicalLabel B M j x → (OES B M → Bool) → Prop
  card_tests : Tests.card = (orderedAnnulusSquareActiveAt B M j n x).card-1
  fresh : ∀ k∈Tests, ∀ f∈Support k,
    ¬(orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M f) ∧
      orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M f))
  trial : ∀ k∈Tests, orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
    (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
    ((Support k).map (Function.Embedding.inl (β:=G))) (fun a => Success k (a ∘ Sum.inl)) p
  drop : ∀ ω, orderedAnnulusSquareRecorded B M j ω=x →
    orderedAnnulusSquareCount B M j' n ω ≤
      (orderedAnnulusSquareActiveAt B M j n x).card-(Tests.filter (fun k => Success k ω)).card

theorem orderedAnnulus_square_stopping_of_wire_bundles {G : Type} [Fintype G]
    (B M n N a : ℕ) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (K g p : ℝ) (hK : 0≤K) (hg : 0<g) (hp : p≤1)
    (j : ℕ → ℕ) (hB : ∀ i, j i≤B) (hAnt : Antitone j)
    (hBundle : ∀ i<N, ∀ x, orderedAnnulusSquareGoodAt B M (j i) n a (hB i) x →
      Nonempty (OrderedAnnulusPhysicalWireStageBundle B M (j i) (j (i+1)) n K g p sW dW JW x)) :
    let s := Sum.elim (orderedAnnulusSquareS B M) sW
    let d := Sum.elim (orderedAnnulusSquareD B M) dW
    let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
    let A (w : OES B M ⊕ G → Bool) := ∀ f : G, w (.inr f)=true
    orderedFKEventMass s d J (fun w => A w ∧ 2≤orderedAnnulusSquareCount B M (j N) n (w ∘ Sum.inl)) ≤
      (∑ i∈Finset.range N, orderedFKEventMass s d J
        (fun w => A w ∧ ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) (w ∘ Sum.inl))) +
      (1-p)^N*(∑ w, if A w then fkFreeBondMarginal s d J w *
        (((orderedAnnulusSquareCount B M (j 0) n (w ∘ Sum.inl))-1:ℕ):ℝ) else 0) := by
  dsimp only
  let s := Sum.elim (orderedAnnulusSquareS B M) sW
  let d := Sum.elim (orderedAnnulusSquareD B M) dW
  let J := Sum.elim (orderedAnnulusSquareK B M K g) JW
  let A (w : OES B M ⊕ G → Bool) := ∀ f : G, w (.inr f)=true
  let incl : OES B M ↪ OES B M ⊕ G := Function.Embedding.inl
  let X := fun i => OrderedAnnulusPhysicalProfile B M (j i)
  let instX : (i : ℕ) → Fintype (X i) := fun i => by
    change Fintype ({e : OES B M // orderedAnnulusSquareR B M (j i) (orderedAnnulusSquareS B M e) ∧
      orderedAnnulusSquareR B M (j i) (orderedAnnulusSquareD B M e)} → Bool)
    classical
    infer_instance
  let prof (i : ℕ) (w : OES B M ⊕ G → Bool) := orderedAnnulusSquareRecorded B M (j i) (w ∘ Sum.inl)
  let pre (i k : ℕ) (h : i<k) := orderedAnnulusPhysicalProject B M (j i) (j k) (hAnt h.le)
  let old (i : ℕ) (x : X i) := (orderedAnnulusSquareActiveAt B M (j i) n x).card
  let Good (i : ℕ) (x : X i) := i<N ∧ orderedAnnulusSquareGoodAt B M (j i) n a (hB i) x
  let L (i : ℕ) (x : X i) := OrderedAnnulusPhysicalLabel B M (j i) x
  let T (i : ℕ) (x : X i) : Finset (L i x) :=
    if h : Good i x then (hBundle i h.1 x h.2).some.Tests else ∅
  let S (i : ℕ) (x : X i) (k : L i x) : Finset (OES B M ⊕ G) :=
    if h : Good i x then ((hBundle i h.1 x h.2).some.Support k).map incl else ∅
  let Y (i : ℕ) (x : X i) (k : L i x) (w : OES B M ⊕ G → Bool) : Prop :=
    if h : Good i x then (hBundle i h.1 x h.2).some.Success k (w ∘ Sum.inl) else False
  have hJ (e : OES B M ⊕ G) : 0≤J e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ g hg (fun _ => hK) e
    · exact hJW f
  have hPre (i k : ℕ) (h : i<k) (w : OES B M ⊕ G → Bool) : pre i k h (prof k w)=prof i w :=
    orderedAnnulusPhysicalProject_actual B M (j i) (j k) (hAnt h.le) (w ∘ Sum.inl)
  have hC (i : ℕ) (x : X i) (hG : Good i x) : (T i x).card = old i x-1 := by
    simpa only [T,dite_eq_left hG,old] using (hBundle i hG.1 x hG.2).some.card_tests
  have hTrial (i : ℕ) (x : X i) (hG : Good i x) (k : L i x) (hk : k∈T i x) :
      orderedFKUniformTrial s d J (S i x k) (Y i x k) p := by
    let V := (hBundle i hG.1 x hG.2).some
    have hh : k∈V.Tests := by simpa only [T,dite_eq_left hG] using hk
    have hY : Y i x k = (fun w => V.Success k (w ∘ Sum.inl)) := by
      funext w
      simp only [Y,dite_eq_left hG,V]
    rw [hY,show S i x k=(V.Support k).map incl by simp only [S,dite_eq_left hG,V]]
    exact V.trial k hh
  have hRead (i : ℕ) (x : X i) (hG : Good i x) (k : L i x) (hk : k∈T i x)
      (e : OES B M ⊕ G) (he : e∈S i x k) :
      orderedFKDoesNotRead (fun a => prof i a=x) e ∧ orderedFKDoesNotRead A e := by
    let V := (hBundle i hG.1 x hG.2).some
    have hh : k∈V.Tests := by simpa only [T,dite_eq_left hG] using hk
    have hE : e∈(V.Support k).map incl := by simpa only [S,dite_eq_left hG] using he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hE
    have hUnread := orderedAnnulusRegionalProfile_unread (orderedAnnulusSquareS B M)
      (orderedAnnulusSquareD B M) (orderedAnnulusSquareR B M (j i)) f (V.fresh k hh f hf) x
    exact ⟨orderedFKWirePhysical_unread _ f hUnread,orderedFKWireContext_unread f⟩
  have hCnt (i : ℕ) (w : OES B M ⊕ G → Bool) :
      old i (prof i w)=orderedAnnulusSquareCount B M (j i) n (w ∘ Sum.inl) :=
    orderedAnnulusSquareActiveAt_card B M (j i) n (w ∘ Sum.inl)
  have hDrop (i : ℕ) (x : X i) (hG : Good i x) (w : OES B M ⊕ G → Bool)
      (_ : A w) (hw : prof i w=x) :
      old (i+1) (prof (i+1) w) ≤ old i x-((T i x).filter (fun k => Y i x k w)).card := by
    rw [hCnt]
    let V := (hBundle i hG.1 x hG.2).some
    have hF : ((T i x).filter (fun k => Y i x k w)) = V.Tests.filter (fun k => V.Success k (w ∘ Sum.inl)) := by
      ext k
      simp only [Finset.mem_filter,T,Y,dite_eq_left hG,V]
    rw [hF]
    exact V.drop (w ∘ Sum.inl) hw
  have h := @orderedAnnulus_profile_iteration_dependent _ _ _ _ s d J hJ X instX prof pre hPre old Good L T Y S A
    p hp hC hRead hTrial (by
      intro i x hG w hA hw
      convert hDrop i x hG w hA hw using 2
      congr 1
      ext k
      simp only [Finset.mem_filter]) N
  simp only [hCnt] at h
  have hBad :
      (∑ i∈Finset.range N,orderedFKEventMass s d J (fun w => A w ∧ ¬Good i (prof i w))) =
      ∑ i∈Finset.range N,orderedFKEventMass s d J
        (fun w => A w ∧ ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) (w ∘ Sum.inl)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (orderedFKEventMass s d J)
    funext w
    apply propext
    simp only [Good,Finset.mem_range.mp hi,true_and,prof,orderedAnnulusSquareGoodAt_actual]
  rw [hBad] at h
  exact h

end TFIMCKG
