module
public import TFIMCKG.DisorderedIsingMonotone
/-! Exact finite pinning on an arbitrary subset of the spin graph. A
crossing bond contributes its actual signed longitudinal field on its
free endpoint; fully pinned terms cancel from the normalized law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

abbrev DisorderedFreeEdge (D : Finset V) (src dst : E→V) :=
  {e : E // src e∈D ∧ dst e∈D}

def disorderedFreeSrc (D : Finset V) (src dst : E→V) :
    DisorderedFreeEdge D src dst→D := fun e=>⟨src e.1,e.2.1⟩

def disorderedFreeDst (D : Finset V) (src dst : E→V) :
    DisorderedFreeEdge D src dst→D := fun e=>⟨dst e.1,e.2.2⟩

def disorderedPinnedFill (D : Finset V) (pins : SpinConfig V) (s : SpinConfig D) : SpinConfig V :=
  fun x=>if hx : x∈D then s ⟨x,hx⟩ else pins x

def disorderedPinnedField (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (pins : SpinConfig V) (x : D) : ℝ :=
  h x.1 + ∑ e, if src e=x.1 ∧ dst e∉D then J e*spin (pins (dst e))
    else if dst e=x.1 ∧ src e∉D then J e*spin (pins (src e)) else 0

def disorderedPinnedConstant (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (pins : SpinConfig V) : ℝ :=
  (∑ e, if src e∉D ∧ dst e∉D then J e*spin (pins (src e))*spin (pins (dst e)) else 0)
    + ∑ x, if x∉D then h x*spin (pins x) else 0

private theorem disorderedPinnedField_energy (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (pins : SpinConfig V) (s : SpinConfig D) :
    let A := disorderedPinnedFill D pins s
    (∑ e,J e*spin (A (src e))*spin (A (dst e))) + ∑ x,h x*spin (A x) =
      disorderedPinnedConstant D src dst J h pins +
      (∑ e : DisorderedFreeEdge D src dst,
        J e.1*spin (s (disorderedFreeSrc D src dst e))*spin (s (disorderedFreeDst D src dst e))) +
      ∑ x : D,disorderedPinnedField D src dst J h pins x*spin (s x) := by
  intro A
  let F := fun x : V=>h x*spin (A x)
  have hF : (∑ x,F x) = (∑ x : D,h x.1*spin (s x)) +
      (∑ x : V, if x∉D then h x*spin (pins x) else 0) := by
    have h₁ : (∑ x∈D,F x)=∑ x:D,h x.1*spin (s x) := by
      rw [Finset.sum_subtype D (fun _=>Iff.rfl)]
      apply Finset.sum_congr rfl
      intro x _
      simp [F,A,disorderedPinnedFill,x.2]
    have h₂ : (∑ x∈Dᶜ,F x)=∑ x : V, if x∉D then h x*spin (pins x) else 0 := by
      have hComp : (Finset.univ.filter fun x : V=>x∉D) = Dᶜ := by
        ext x
        simp
      rw [←hComp,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈D <;> simp [hx,F,A,disorderedPinnedFill]
    rw [←Finset.sum_add_sum_compl D F,h₁,h₂]
  let G (e : E) :=
    if hE : src e∈D ∧ dst e∈D then J e*spin (s ⟨src e,hE.1⟩)*spin (s ⟨dst e,hE.2⟩) else 0
  let H (e : E) (x : D) :=
    if src e=x.1 ∧ dst e∉D then J e*spin (pins (dst e))
    else if dst e=x.1 ∧ src e∉D then J e*spin (pins (src e)) else 0
  have hLoc (e : E) : J e*spin (A (src e))*spin (A (dst e)) =
      (if src e∉D ∧ dst e∉D then J e*spin (pins (src e))*spin (pins (dst e)) else 0) +
      G e + ∑ x:D,H e x*spin (s x) := by
    by_cases hs : src e∈D <;> by_cases hd : dst e∈D
    · simp [hs,hd,A,G,H,disorderedPinnedFill]
    · let i : D := ⟨src e,hs⟩
      have H' : ∑ x:D,H e x*spin (s x)=J e*spin (pins (dst e))*spin (s i) := by
        rw [Finset.sum_eq_single i]
        · simp [H,i,hd,hs]
        · intro x _ hx
          have h : src e≠x.1 := fun h=>hx (Subtype.ext h.symm)
          simp [H,h,hd,hs]
        · simp
      rw [H']
      simp [hs,hd,A,G,disorderedPinnedFill,i]
      ring
    · let i : D := ⟨dst e,hd⟩
      have H' : ∑ x:D,H e x*spin (s x)=J e*spin (pins (src e))*spin (s i) := by
        rw [Finset.sum_eq_single i]
        · simp [H,i,hs,hd]
        · intro x _ hx
          have h : dst e≠x.1 := fun h=>hx (Subtype.ext h.symm)
          simp [H,h,hd,hs]
        · simp
      rw [H']
      simp [hs,hd,A,G,disorderedPinnedFill,i]
    · have hs' (x : D) : src e≠x.1 := fun hx=>hs (hx ▸ x.2)
      have hd' (x : D) : dst e≠x.1 := fun hx=>hd (hx ▸ x.2)
      simp [hs,hd,A,G,H,disorderedPinnedFill,hs',hd']
  have hG : ∑ e,G e =
      ∑ e : DisorderedFreeEdge D src dst,
        J e.1*spin (s (disorderedFreeSrc D src dst e))*spin (s (disorderedFreeDst D src dst e)) := by
    let P := fun e : E=>src e∈D ∧ dst e∈D
    let F₁ (e : E) : ℝ := if hE : P e then J e*spin (s ⟨src e,hE.1⟩)*spin (s ⟨dst e,hE.2⟩) else 0
    have hsub : (∑ e∈Finset.univ.filter P,F₁ e)=
        ∑ e : DisorderedFreeEdge D src dst,F₁ e.1 :=
      Finset.sum_subtype (Finset.univ.filter P) (fun e=>by simp [P]) F₁
    unfold G
    change (∑ e,F₁ e)=_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P, hsub]
    have he : (∑ e ∈ Finset.univ.filter (fun e=>¬P e), F₁ e)=0 := by
      exact Finset.sum_eq_zero (fun e he=>dif_neg (Finset.mem_filter.mp he).2)
    rw [he,add_zero]
    exact Finset.sum_congr rfl (fun e _=>dif_pos e.2)
  simp_rw [hLoc,Finset.sum_add_distrib]
  rw [hG,hF,Finset.sum_comm]
  unfold disorderedPinnedConstant disorderedPinnedField
  simp_rw [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  abel

theorem disorderedPinnedWeight_split (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (pins : SpinConfig V) (s : SpinConfig D) :
    disorderedIsingWeight src dst J h (disorderedPinnedFill D pins s) =
      Real.exp (disorderedPinnedConstant D src dst J h pins) *
      disorderedIsingWeight (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
        (fun e=>J e.1) (disorderedPinnedField D src dst J h pins) s := by
  unfold disorderedIsingWeight fkSpinWeight
  rw [←Real.exp_sum,←Real.exp_sum,←Real.exp_add]
  rw [disorderedPinnedField_energy D src dst J h pins s]
  rw [Real.exp_add,Real.exp_add]
  ring

theorem disorderedPinnedLaw_eq (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (pins : SpinConfig V) :
    disorderedSpinNormalized (fun s : SpinConfig D=>
      disorderedIsingWeight src dst J h (disorderedPinnedFill D pins s)) =
      disorderedSpinNormalized
        (disorderedIsingWeight (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
          (fun e=>J e.1) (disorderedPinnedField D src dst J h pins)) := by
  funext s
  unfold disorderedSpinNormalized
  simp_rw [disorderedPinnedWeight_split D src dst J h pins]
  rw [←Finset.mul_sum,mul_div_mul_left]
  exact Real.exp_ne_zero _

theorem disorderedPinnedField_mono (D : Finset V) (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (hJ : ∀ e,0≤J e) {p q : SpinConfig V} (hpq : disorderedSpinOrdered p q) (x : D) :
    disorderedPinnedField D src dst J h p x≤disorderedPinnedField D src dst J h q x := by
  unfold disorderedPinnedField
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro e _
  have hs (v : V) : spin (p v)≤spin (q v) := by
    have hP := hpq v
    cases hp : p v <;> cases hq : q v <;> simp_all [spin]
  split_ifs <;> first | exact mul_le_mul_of_nonneg_left (hs _) (hJ e) | exact le_rfl

theorem disorderedPinned_monotone_coupling (D : Finset V) [Nonempty D]
    (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (hJ : ∀ e,0≤J e)
    (p q : SpinConfig V) (hpq : disorderedSpinOrdered p q) :
    ∃ π : DisorderedSpinPair D→ℝ, disorderedFiniteLaw π ∧
      disorderedFiniteMarginal π (fun z=>z.1.1)=disorderedSpinNormalized (fun s=>
        disorderedIsingWeight src dst J h (disorderedPinnedFill D p s)) ∧
      disorderedFiniteMarginal π (fun z=>z.1.2)=disorderedSpinNormalized (fun s=>
        disorderedIsingWeight src dst J h (disorderedPinnedFill D q s)) := by
  rw [disorderedPinnedLaw_eq D src dst J h p,disorderedPinnedLaw_eq D src dst J h q]
  exact disorderedIsing_monotone_coupling (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
    (fun e=>J e.1) (disorderedPinnedField D src dst J h p) (disorderedPinnedField D src dst J h q)
    (fun e=>hJ e.1) (disorderedPinnedField_mono D src dst J h hJ hpq)

end TFIMCKG
