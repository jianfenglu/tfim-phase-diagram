module
public import TFIMCKG.DisorderedRosterWindowConstruction
/-! Concrete uniqueness of every padded parent slot and breadth-first
time-window freshness, proved from the fixed depth-ordered address list. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedDecodeAddress_injective (b n : ℕ) :
    Function.Injective (disorderedDecodeAddress b n) := by
  intro u v h
  rw [←disorderedDecodeAddress_roundtrip b n u,←disorderedDecodeAddress_roundtrip b n v,h]

private theorem disordered_childPath_parent {b n : ℕ}
    (p q : Σ j : Fin n,Fin j.val→Fin b) (i j : Fin b)
    (h : (⟨p.1.succ,Fin.snoc (α:=fun _=>Fin b) p.2 i⟩ :
          Σ l : Fin (n+1),Fin l.val→Fin b) =
        ⟨q.1.succ,Fin.snoc (α:=fun _=>Fin b) q.2 j⟩) :
    p=q := by
  rcases p with ⟨l,a⟩
  rcases q with ⟨l',a'⟩
  have hLL := congrArg Sigma.fst h
  have he : l=l' := Fin.succ_inj.mp hLL
  subst l'
  have hh : Fin.snoc (α:=fun _=>Fin b) a i=Fin.snoc (α:=fun _=>Fin b) a' j := by
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using h
  have hP : a=a' := by
    funext k
    simpa only [Fin.snoc_castSucc] using congrFun hh k.castSucc
  cases hP
  rfl

theorem disorderedMaterial_child_parent {b n k : ℕ}
    (u v : DisorderedForestAddress b n k) (i j : Fin b)
    (h : disorderedMaterialChild u i=disorderedMaterialChild v j) : u=v := by
  apply Prod.ext
  · exact congrArg (fun z : DisorderedMaterialAddress b n k=>z.1) h
  · apply disorderedDecodeAddress_injective b n
    exact disordered_childPath_parent _ _ i j (congrArg (fun z : DisorderedMaterialAddress b n k=>z.2) h)

theorem disorderedMaterial_internal_depth {b n k : ℕ} (u : DisorderedForestAddress b n k) :
    (disorderedMaterialOfInternal u).2.1.val=disorderedGWAddressDepth b n u.2 :=
  disorderedDecodeAddress_depth b n u.2

theorem disorderedMaterial_child_depth {b n k : ℕ} (u : DisorderedForestAddress b n k) (i : Fin b) :
    (disorderedMaterialChild u i).2.1.val=disorderedGWAddressDepth b n u.2+1 := by
  change (disorderedDecodeAddress b n u.2).1.val+1=_
  rw [disorderedDecodeAddress_depth]

theorem disorderedActualSchedule_exists {b n k : ℕ}
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (t : ℕ) (a : DisorderedMaterialAddress b n k) (ch : Fin b↪DisorderedMaterialAddress b n k)
    (h : disorderedActualSchedule b n k e t=some (a,ch)) :
    ∃ i : Fin (Fintype.card (DisorderedForestAddress b n k)),i.val=t ∧
      a=disorderedMaterialOfInternal (e i) ∧ ch=disorderedMaterialChild (e i) := by
  unfold disorderedActualSchedule at h
  split at h
  · rename_i ht
    have hEq := Option.some.inj h
    exact ⟨⟨t,ht⟩,rfl,(congrArg Prod.fst hEq).symm,(congrArg Prod.snd hEq).symm⟩
  · contradiction

theorem disorderedConcreteRosterWindows (b n k : ℕ)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (hOrder : Monotone (fun t=>disorderedGWAddressDepth b n (e t).2)) :
    let schedule := disorderedActualSchedule b n k e
    DisorderedRosterWindows schedule (disorderedRosterPending schedule (fun a=>a.2.1.val=0)) := by
  intro schedule
  apply disorderedRosterWindows_of_unique_parent
  · intro t a ch hs j
    obtain ⟨i,_,_,hc⟩ := disorderedActualSchedule_exists e t a ch hs
    rw [hc,disorderedMaterial_child_depth]
    omega
  · intro t t' a a' ch ch' hs hS j j' hj
    obtain ⟨i,hi,_,hc⟩ := disorderedActualSchedule_exists e t a ch hs
    obtain ⟨i',hi',_,hc'⟩ := disorderedActualSchedule_exists e t' a' ch' hS
    rw [hc,hc'] at hj
    exact hi.symm.trans ((congrArg Fin.val (e.injective (disorderedMaterial_child_parent _ _ j j' hj))).trans hi')
  · intro t t' a a' ch ch' hs hS j hj
    obtain ⟨i,hi,_,hc⟩ := disorderedActualSchedule_exists e t a ch hs
    obtain ⟨i',hi',ha',_⟩ := disorderedActualSchedule_exists e t' a' ch' hS
    rw [hc,ha'] at hj
    have he := congrArg (fun a : DisorderedMaterialAddress b n k=>a.2.1.val) hj
    rw [disorderedMaterial_child_depth,disorderedMaterial_internal_depth] at he
    by_contra! ht
    have hh : i' ≤ i := by exact (show i'.val ≤ i.val by omega)
    have hD := hOrder hh
    dsimp only at hD
    omega
end TFIMCKG
