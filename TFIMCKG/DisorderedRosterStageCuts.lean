module
public import TFIMCKG.DisorderedConcreteRosterWindows
/-! Stage checkpoints in the depth-ordered schedule. At a checkpoint
the pending material slots all belong to one generation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedDecodeAddress_encode (b n : ℕ)
    (j : Fin n) (a : Fin j.val→Fin b) :
    disorderedDecodeAddress b n (disorderedGWAddressOf b n j.val j.isLt a)=⟨j,a⟩ := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert a
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro a
      have h : (Fin.elim0 : Fin (0:ℕ)→Fin b)=a := funext (fun i=>Fin.elim0 i)
      rw [←h]
      rfl
    · intro a
      let p := disorderedDecodeAddress b n
        (disorderedGWAddressOf b n j'.val j'.isLt (Fin.tail a))
      have hp : p=⟨j',Fin.tail a⟩ := ih j' (Fin.tail a)
      change (⟨p.1.succ,Fin.cons (α:=fun _=>Fin b) (a (⟨0,Nat.succ_pos j'.val⟩ : Fin (j'.val+1))) p.2⟩ :
        Σ j : Fin (n+1),Fin j.val→Fin b)=⟨j'.succ,a⟩
      rw [hp]
      exact congrArg (Sigma.mk j'.succ) (Fin.cons_self_tail a)

theorem disorderedMaterial_internal_complete {b n k : ℕ}
    (a : DisorderedMaterialAddress b n k) (h : a.2.1.val<n) :
    ∃ u : DisorderedForestAddress b n k,disorderedMaterialOfInternal u=a := by
  rcases a with ⟨x,j,p⟩
  let j' : Fin n := ⟨j.val,h⟩
  refine ⟨(x,disorderedGWAddressOf b n j'.val j'.isLt p),?_⟩
  unfold disorderedMaterialOfInternal
  rw [disorderedDecodeAddress_encode b n j' p]
  rfl

theorem disorderedBreadthFirst_stageCut {N : ℕ} (depth : Fin N→ℕ) (hMono : Monotone depth)
    (j : ℕ) : ∃ t ≤ N,∀ i : Fin N,i.val<t ↔ depth i<j := by
  let good (t : ℕ) : Prop := t=N ∨ ∃ i : Fin N,i.val=t ∧ j ≤ depth i
  have hE : ∃ t,good t := ⟨N,Or.inl rfl⟩
  let t := Nat.find hE
  refine ⟨t,Nat.find_min' hE (Or.inl rfl),?_⟩
  intro i
  constructor
  · intro hi
    by_contra! h
    have hn : t ≤ i.val := Nat.find_min' hE (Or.inr ⟨i,rfl,h⟩)
    omega
  · intro hi
    by_contra! hn
    rcases Nat.find_spec hE with hx|⟨k,hk,hd⟩
    · change t=N at hx
      omega
    · have hki : k ≤ i := by exact (show k.val ≤ i.val by omega)
      exact (Nat.not_le_of_lt hi) (hd.trans (hMono hki))

theorem disorderedPending_stage_depth {b n k : ℕ}
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (t j : ℕ) (hj : j ≤ n)
    (hCut : ∀ i : Fin (Fintype.card (DisorderedForestAddress b n k)),
      i.val<t ↔ disorderedGWAddressDepth b n (e i).2<j)
    (a : DisorderedMaterialAddress b n k)
    (ha : disorderedRosterPending (disorderedActualSchedule b n k e) (fun a=>a.2.1.val=0) t a) :
    a.2.1.val=j := by
  have hLe : a.2.1.val ≤ j := by
    rcases ha.1 with hRoot|⟨l,hl,x,ch,hSc,i,hi⟩
    · omega
    · have hN : l<Fintype.card (DisorderedForestAddress b n k) := by
        unfold disorderedActualSchedule at hSc
        split at hSc
        · assumption
        · contradiction
      let q : Fin (Fintype.card (DisorderedForestAddress b n k)) := ⟨l,hN⟩
      have hc : ch=disorderedMaterialChild (e q) := by
        rw [←show q.val=l from rfl,disorderedActualSchedule_at] at hSc
        exact (congrArg Prod.snd (Option.some.inj hSc)).symm
      rw [hc] at hi
      rw [←hi,disorderedMaterial_child_depth]
      have hh := (hCut q).1 hl
      omega
  by_contra! hNe
  have hLt : a.2.1.val<j := by omega
  obtain ⟨u,hu⟩ := disorderedMaterial_internal_complete a (hLt.trans_le hj)
  let i := e.symm u
  have hUi : e i=u := e.apply_symm_apply u
  have hd : disorderedGWAddressDepth b n (e i).2<j := by
    rw [hUi,←disorderedMaterial_internal_depth,hu]
    exact hLt
  have hi : i.val<t := (hCut i).2 hd
  have hSc := disorderedActualSchedule_at b n k e i
  exact ha.2 i.val hi _ _ hSc (by rw [hUi,hu])

end TFIMCKG
