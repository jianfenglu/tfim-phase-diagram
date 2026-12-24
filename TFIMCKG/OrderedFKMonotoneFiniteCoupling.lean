module
public import TFIMCKG.FiniteFKAssociation
public import TFIMCKG.DisorderedSpinMonotoneCoupling

/-! Same-uniform finite FK coupling for strictly positive couplings.
The spatial ordering comes from exact FK log-supermodularity;
strength ordering is the literal one-edge product factor. Padding
by edges of strength zero requires a separate compact limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

theorem orderedFKBondMarginal_strictPos
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0<J e) (a : E→Bool) :
    0<fkFreeBondMarginal s d J a := by
  unfold fkFreeBondMarginal
  rw [fkFreeBondWeight_eq_two_pow_clusters]
  refine mul_pos (by positivity) ?_
  unfold fkBondWeight
  apply Finset.prod_pos
  intro e he
  cases b : a e
  · simp [b,Real.exp_pos]
  · simp only [b,ite_true,sub_pos]
    exact Real.exp_lt_one_iff.mpr (by linarith [hJ e])

theorem orderedFKConditional_mask_mono
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0<J e) (e : E)
    (a b : E→Bool) (hab : a≤b) :
    disorderedSpinConditional (fkFreeBondMarginal s d J) e a≤
      disorderedSpinConditional (fkFreeBondMarginal s d J) e b := by
  let op (w : E→Bool) := Function.update w e true
  let cl (w : E→Bool) := Function.update w e false
  have hi : op a ⊓ cl b=cl a := by
    funext j
    by_cases h : j=e
    · subst j; simp [op,cl]
    · simp only [op,cl,Pi.inf_apply,Function.update_of_ne h]
      exact inf_eq_left.mpr (hab j)
  have hs : op a ⊔ cl b=op b := by
    funext j
    by_cases h : j=e
    · subst j; simp [op,cl]
    · simp only [op,cl,Pi.sup_apply,Function.update_of_ne h]
      exact sup_eq_right.mpr (hab j)
  have h := fkFreeBondMarginal_logsupermodular s d J (fun j=>(hJ j).le) (op a) (cl b)
  change fkFreeBondMarginal s d J (op a)*fkFreeBondMarginal s d J (cl b)≤
    fkFreeBondMarginal s d J (op a ⊓ cl b)*fkFreeBondMarginal s d J (op a ⊔ cl b) at h
  rw [hi,hs] at h
  unfold disorderedSpinConditional
  apply (div_le_div_iff₀
    (add_pos (orderedFKBondMarginal_strictPos s d J hJ (op a))
      (orderedFKBondMarginal_strictPos s d J hJ (cl a)))
    (add_pos (orderedFKBondMarginal_strictPos s d J hJ (op b))
      (orderedFKBondMarginal_strictPos s d J hJ (cl b)))).2
  change fkFreeBondMarginal s d J (op a)*
      (fkFreeBondMarginal s d J (op b)+fkFreeBondMarginal s d J (cl b))≤
    fkFreeBondMarginal s d J (op b)*
      (fkFreeBondMarginal s d J (op a)+fkFreeBondMarginal s d J (cl a))
  nlinarith only [h]

def orderedFKBondOffFactor (J : E→ℝ) (a : E→Bool) (e : E) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset E).erase e,
    if a j then 1-Real.exp (-2*J j) else Real.exp (-2*J j)

theorem orderedFKBondOffFactor_nonneg (J : E→ℝ) (hJ : ∀ j,0≤J j) (a : E→Bool) (e : E) :
    0≤orderedFKBondOffFactor J a e := by
  unfold orderedFKBondOffFactor
  apply Finset.prod_nonneg
  intro j hj
  cases c : a j
  · simp [c,Real.exp_nonneg]
  · simp only [c,ite_true,sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by linarith [hJ j])

theorem orderedFKBondWeight_update_eq (J : E→ℝ) (a : E→Bool) (e : E) (b : Bool) :
    fkBondWeight J (Function.update a e b)=
      orderedFKBondOffFactor J a e*(if b then 1-Real.exp (-2*J e) else Real.exp (-2*J e)) := by
  let F (j : E) : ℝ := if Function.update a e b j then 1-Real.exp (-2*J j) else Real.exp (-2*J j)
  change (∏ j,F j)=_
  rw [←Finset.prod_erase_mul _ F (Finset.mem_univ e)]
  have hE : (∏ j ∈ (Finset.univ : Finset E).erase e,F j)=orderedFKBondOffFactor J a e := by
    unfold orderedFKBondOffFactor
    apply Finset.prod_congr rfl
    intro j hj
    simp only [F,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hE]
  simp [F]

theorem orderedFKConditional_strength_mono (s d : E→V) (J K : E→ℝ)
    (hJ : ∀ e,0<J e) (hK : ∀ e,0<K e) (e : E) (he : J e≤K e) (a : E→Bool) :
    disorderedSpinConditional (fkFreeBondMarginal s d J) e a≤
      disorderedSpinConditional (fkFreeBondMarginal s d K) e a := by
  let op := Function.update a e true
  let cl := Function.update a e false
  have hp (W : E→ℝ) (hW : ∀ e,0<W e) :=
    add_pos (orderedFKBondMarginal_strictPos s d W hW op)
      (orderedFKBondMarginal_strictPos s d W hW cl)
  have hCross : fkFreeBondMarginal s d J op * fkFreeBondMarginal s d K cl ≤
      fkFreeBondMarginal s d K op * fkFreeBondMarginal s d J cl := by
    let C : (E→Bool)→ℝ := fun ω=>(2:ℝ)^Fintype.card (Quotient (fkClusterSetoid s d ω))
    unfold fkFreeBondMarginal
    simp_rw [fkFreeBondWeight_eq_two_pow_clusters]
    change (C op*fkBondWeight J op)*(C cl*fkBondWeight K cl)≤
      (C op*fkBondWeight K op)*(C cl*fkBondWeight J cl)
    simp only [op,cl,orderedFKBondWeight_update_eq,ite_true,ite_false,Bool.false_eq_true]
    have h : (1-Real.exp (-2*J e))*Real.exp (-2*K e)≤
        (1-Real.exp (-2*K e))*Real.exp (-2*J e) := by
      have he' : Real.exp (-2*K e)≤Real.exp (-2*J e) :=
        Real.exp_le_exp.mpr (by linarith)
      nlinarith only [he']
    have hPos : 0≤C op*C cl*orderedFKBondOffFactor J a e*orderedFKBondOffFactor K a e := by
      apply mul_nonneg _ (orderedFKBondOffFactor_nonneg K (fun j=>(hK j).le) a e)
      exact mul_nonneg (by unfold C; positivity) (orderedFKBondOffFactor_nonneg J (fun j=>(hJ j).le) a e)
    have H := mul_le_mul_of_nonneg_left h hPos
    convert H using 1 <;> ring
  unfold disorderedSpinConditional
  apply (div_le_div_iff₀ (hp J hJ) (hp K hK)).2
  change fkFreeBondMarginal s d J op*(fkFreeBondMarginal s d K op+fkFreeBondMarginal s d K cl)≤
    fkFreeBondMarginal s d K op*(fkFreeBondMarginal s d J op+fkFreeBondMarginal s d J cl)
  nlinarith only [hCross]

theorem orderedFKConditional_mono (s d : E→V) (J K : E→ℝ)
    (hJ : ∀ e,0<J e) (hK : ∀ e,0<K e) (h : J≤K) (e : E)
    (a b : E→Bool) (hab : disorderedSpinOrdered a b) :
    disorderedSpinConditional (fkFreeBondMarginal s d J) e a≤
      disorderedSpinConditional (fkFreeBondMarginal s d K) e b := by
  have hab' : a≤b := by
    intro j
    cases ha : a j <;> cases hb : b j
    · exact le_rfl
    · exact (by decide : (false:Bool)≤true)
    · exact False.elim (Bool.noConfusion (hb.symm.trans (hab j ha)))
    · exact le_rfl
  exact (orderedFKConditional_mask_mono s d J hJ e a b hab').trans
    (orderedFKConditional_strength_mono s d J K hJ hK e (h e) b)

theorem orderedFKFinite_monotone_coupling [Nonempty E]
    (s d : E→V) (J K : E→ℝ) (hJ : ∀ e,0<J e) (hK : ∀ e,0<K e) (h : J≤K) :
    ∃ π : DisorderedSpinPair E→ℝ,disorderedFiniteLaw π ∧
      disorderedFiniteMarginal π (fun z=>z.1.1)=disorderedSpinNormalized (fkFreeBondMarginal s d J) ∧
      disorderedFiniteMarginal π (fun z=>z.1.2)=disorderedSpinNormalized (fkFreeBondMarginal s d K) :=
  disorderedSpin_monotone_coupling (fkFreeBondMarginal s d J) (fkFreeBondMarginal s d K)
    (orderedFKBondMarginal_strictPos s d J hJ) (orderedFKBondMarginal_strictPos s d K hK)
    (orderedFKConditional_mono s d J K hJ hK h)

end TFIMCKG
