module
public import TFIMCKG.ExteriorWeylBasis
public import TFIMCKG.ExteriorPhysicalWordClock

/-! A Walsh Weyl operator is an ordered product of at most one genuine
onsite proposal at each site; the only additional multiplier is a phase. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

variable {s : Type*} [Fintype s] [DecidableEq s]

def exteriorSubXor (F : Finset s) (a v : SpinConfig s) : SpinConfig s :=
  fun x=>if x∈F then a x ^^ v x else v x

def exteriorSubWalsh (F : Finset s) (b v : SpinConfig s) : ℂ :=
  ∏ x ∈ F, if b x then (spin (v x):ℂ) else 1

def exteriorSubWeyl (F : Finset s) (a b : SpinConfig s) : SpinCutMatrix s :=
  fun u v => if u=exteriorSubXor F a v then exteriorSubWalsh F b v else 0

theorem exterior_subxor_insert {F : Finset s} {x : s} (hx : x∉F)
    (a v : SpinConfig s) :
    exteriorSubXor (insert x F) a v=exteriorSubXor {x} a (exteriorSubXor F a v) := by
  funext y
  by_cases h : y=x
  · subst y; simp [exteriorSubXor,hx]
  · simp [exteriorSubXor,h]

theorem exterior_subWalsh_insert {F : Finset s} {x : s} (hx : x∉F)
    (a b v : SpinConfig s) :
    exteriorSubWalsh (insert x F) b v =
      exteriorSubWalsh {x} b (exteriorSubXor F a v)*exteriorSubWalsh F b v := by
  simp [exteriorSubWalsh,Finset.prod_insert hx,exteriorSubXor,hx]

theorem exterior_subWeyl_insert {F : Finset s} {x : s} (hx : x∉F)
    (a b : SpinConfig s) :
    exteriorSubWeyl (insert x F) a b=exteriorSubWeyl {x} a b * exteriorSubWeyl F a b := by
  classical
  ext u v
  let w := exteriorSubXor F a v
  simp only [Matrix.mul_apply,exteriorSubWeyl]
  rw [Finset.sum_eq_single w]
  · change (if u=exteriorSubXor (insert x F) a v then _ else _) =
      (if u=exteriorSubXor {x} a w then _ else _) * (if w=exteriorSubXor F a v then _ else _)
    rw [exterior_subxor_insert hx,exterior_subWalsh_insert hx a b v,if_pos rfl]
    by_cases h : u=exteriorSubXor {x} a w <;> simp [w,h]
  · intro w' _ h
    simp only [show w'≠exteriorSubXor F a v from h,if_false,mul_zero]
  · simp

theorem exterior_subWeyl_empty (a b : SpinConfig s) : exteriorSubWeyl ∅ a b=1 := by
  classical
  ext u v
  have he : exteriorSubXor ∅ a v=v := funext fun _=>by simp [exteriorSubXor]
  simp [exteriorSubWeyl,he,exteriorSubWalsh,Matrix.one_apply]

theorem exterior_subxor_singleton_false (x : s) (a v : SpinConfig s) (ha : a x=false) :
    exteriorSubXor {x} a v = v := by
  funext y
  by_cases h : y=x
  · subst y; simp [exteriorSubXor,ha]
  · simp [exteriorSubXor,h]

theorem exterior_subxor_singleton_true (x : s) (a v : SpinConfig s) (ha : a x=true) :
    exteriorSubXor {x} a v = flip x v := by
  funext y
  by_cases h : y=x
  · subst y; cases hv:v x <;> simp [exteriorSubXor,ha,hv]
  · rw [flip_apply_ne h]; simp [exteriorSubXor,h]

theorem exterior_subWeyl_singleton_false_false (x : s) (a b : SpinConfig s)
    (ha : a x=false) (hb : b x=false) : exteriorSubWeyl {x} a b=1 := by
  classical
  ext u v
  simp [exteriorSubWeyl,exteriorSubWalsh,exterior_subxor_singleton_false x a v ha,hb,Matrix.one_apply]

theorem exterior_subWeyl_singleton_false_true (x : s) (a b : SpinConfig s)
    (ha : a x=false) (hb : b x=true) : exteriorSubWeyl {x} a b=pauliZ x := by
  classical
  ext u v
  simp [exteriorSubWeyl,exteriorSubWalsh,exterior_subxor_singleton_false x a v ha,hb,pauliZ]

theorem exterior_subWeyl_singleton_true_false (x : s) (a b : SpinConfig s)
    (ha : a x=true) (hb : b x=false) : exteriorSubWeyl {x} a b=pauliX x := by
  classical
  ext u v
  simp [exteriorSubWeyl,exteriorSubWalsh,exterior_subxor_singleton_true x a v ha,hb,pauliX]

theorem exterior_subWeyl_singleton_true_true (x : s) (a b : SpinConfig s)
    (ha : a x=true) (hb : b x=true) : exteriorSubWeyl {x} a b=(-Complex.I) • pauliY x := by
  classical
  ext u v
  simp only [exteriorSubWeyl,exteriorSubWalsh,exterior_subxor_singleton_true x a v ha,
    Finset.prod_singleton,hb,if_true,Matrix.smul_apply,smul_eq_mul,pauliY]
  by_cases h : u=flip x v
  · simp only [if_pos h,neg_mul,mul_assoc,←mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul,neg_neg,one_mul]
  · simp [h]

theorem exterior_subWeyl_proposal_list (L : ℕ) (B F : Finset (Site L)) (hF : F⊆B)
    (a b : SpinConfig (Site L)) :
    ∃ c : ℂ, ‖c‖=1 ∧ ∃ l : List (B×Fin 3), l.length≤F.card ∧
      (l.map Prod.fst).Nodup ∧ (∀j∈l,j.1.1∈F) ∧
      exteriorSubWeyl F a b = c • (l.map (exteriorTFIMRegionalProposal L B)).prod := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1,norm_one,[],by simp,by simp,by simp,?_⟩
    simp [exterior_subWeyl_empty]
  | @insert x F hx ih =>
    obtain ⟨c,hc,l,hlen,hn,hm,he⟩ := ih (fun _ he=>hF (Finset.mem_insert_of_mem he))
    let X : B := ⟨x,hF (Finset.mem_insert_self _ _)⟩
    have help (z : Fin 3) (α : ℂ) (hα : ‖α‖=1)
        (h : exteriorSubWeyl {x} a b = α • exteriorTFIMRegionalProposal L B (X,z)) :
        ∃ c : ℂ, ‖c‖=1 ∧ ∃ l : List (B×Fin 3), l.length≤(insert x F).card ∧
          (l.map Prod.fst).Nodup ∧ (∀j∈l,j.1.1∈insert x F) ∧
          exteriorSubWeyl (insert x F) a b = c • (l.map (exteriorTFIMRegionalProposal L B)).prod := by
      refine ⟨α*c,by simp [norm_mul,hα,hc],(X,z)::l,?_,?_,?_,?_⟩
      · simp only [List.length_cons,Finset.card_insert_of_notMem hx]; omega
      · simp only [List.map_cons,List.nodup_cons]
        refine ⟨?_,hn⟩
        intro hX
        obtain ⟨j,hj,heq⟩ := List.mem_map.mp hX
        have ej : j.1.1=x := congrArg Subtype.val heq
        exact hx (ej ▸ hm j hj)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hh
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hm j hh)
      · rw [exterior_subWeyl_insert hx,h,he,List.map_cons,List.prod_cons,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    cases ha : a x <;> cases hb : b x
    · refine ⟨c,hc,l,hlen.trans (Finset.card_le_card (Finset.subset_insert _ _)),hn,
        fun j hj=>Finset.mem_insert_of_mem (hm j hj),?_⟩
      rw [exterior_subWeyl_insert hx,exterior_subWeyl_singleton_false_false x a b ha hb,one_mul,he]
    · apply help 2 1 norm_one
      change exteriorSubWeyl {x} a b=1 • pauliZ x
      simpa only [one_smul] using exterior_subWeyl_singleton_false_true x a b ha hb
    · apply help 0 1 norm_one
      change exteriorSubWeyl {x} a b=1 • pauliX x
      simpa only [one_smul] using exterior_subWeyl_singleton_true_false x a b ha hb
    · apply help 1 (-Complex.I) (by simp)
      change exteriorSubWeyl {x} a b=(-Complex.I) • pauliY x
      exact exterior_subWeyl_singleton_true_true x a b ha hb

theorem exterior_subWeyl_proposal_word (L : ℕ) (B : Finset (Site L))
    (a b : SpinConfig (Site L)) :
    ∃ c : ℂ, ‖c‖=1 ∧ ∃ m : ℕ, m≤B.card ∧ ∃ q : Fin m ↪ B×Fin 3,
      exteriorSubWeyl B a b =
        c • (List.ofFn fun j => exteriorTFIMRegionalProposal L B (q j)).prod := by
  obtain ⟨c,hc,l,hl,hn,_,he⟩ := exterior_subWeyl_proposal_list L B B (fun _ h=>h) a b
  have hnd : l.Nodup := List.Nodup.of_map Prod.fst hn
  let q : Fin l.length ↪ B×Fin 3 := ⟨l.get,hnd.injective_get⟩
  refine ⟨c,hc,l.length,hl,q,he.trans ?_⟩
  congr 2
  change l.map (exteriorTFIMRegionalProposal L B) =
    List.ofFn (exteriorTFIMRegionalProposal L B ∘ l.get)
  rw [←List.map_ofFn,List.ofFn_get]

def exteriorMaskExtension (B : Finset s) (a : SpinConfig B) : SpinConfig s :=
  fun x=>if h:x∈B then a ⟨x,h⟩ else false

theorem exterior_spinEmbedInterior_weyl (B : Finset s) (a b : SpinConfig B) :
    spinEmbedInterior B (exteriorWeyl a b)=
      exteriorSubWeyl B (exteriorMaskExtension B a) (exteriorMaskExtension B b) := by
  classical
  let e := spinRegisterSplit B
  ext u v
  rw [spinEmbedInterior_entries,Matrix.kronecker_apply,Matrix.one_apply]
  change (if (e u).1=exteriorSpinXor a (e v).1 then exteriorWalsh b (e v).1 else 0) *
      (if (e u).2=(e v).2 then 1 else 0) =
    (if u=exteriorSubXor B (exteriorMaskExtension B a) v then
      exteriorSubWalsh B (exteriorMaskExtension B b) v else 0)
  have hi : u=exteriorSubXor B (exteriorMaskExtension B a) v ↔
      (e u).1=exteriorSpinXor a (e v).1 ∧ (e u).2=(e v).2 := by
    constructor
    · intro h
      constructor
      · funext x
        have hx := congrFun h x.1
        simpa [e,spinRegisterSplit,exteriorSubXor,exteriorSpinXor,exteriorMaskExtension,x.2] using hx
      · funext x
        have hx := congrFun h x.1
        simpa [e,spinRegisterSplit,exteriorSubXor,x.2] using hx
    · rintro ⟨h₁,h₂⟩
      funext x
      by_cases hx : x∈B
      · have h := congrFun h₁ (⟨x,hx⟩ : B)
        simpa [e,spinRegisterSplit,exteriorSubXor,exteriorSpinXor,exteriorMaskExtension,hx] using h
      · have h := congrFun h₂ (⟨x,hx⟩ : SpinOutside B)
        simpa [e,spinRegisterSplit,exteriorSubXor,hx] using h
  have hW : exteriorWalsh b (e v).1 =
      exteriorSubWalsh B (exteriorMaskExtension B b) v := by
    unfold exteriorWalsh exteriorSubWalsh
    rw [← Finset.prod_attach B]
    apply Finset.prod_congr rfl
    intro x _
    simp [e,spinRegisterSplit,exteriorMaskExtension,x.2]
  simp only [hi,hW]
  by_cases h₁ : (e u).1=exteriorSpinXor a (e v).1 <;>
    by_cases h₂ : (e u).2=(e v).2 <;> simp [h₁,h₂]

end TFIMCKG
