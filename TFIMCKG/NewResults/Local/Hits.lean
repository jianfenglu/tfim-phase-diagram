module

public import TFIMCKG.NewResults.Local.Ray
public import TFIMCKG.NewResults.Local.Confined
public import TFIMCKG.NewResults.Currents.Visits

/-!
# Physical contacts in a shell

Appendix J.9.4, p. 141, L5409. A single charged component of the
closed graph supplies both contacts. The component and contact times
depend only on the parity graph. Completing two rods then gives a
connection with endpoints at time zero.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {w n M : ℕ}

/-- The parity graph itself joins the two rods within S. -/
def shellContacts (S A B : Set (CylinderVertex w n))
    (Q : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool)
    (a b : CylinderVertex w n) : Prop :=
  a ∈ S ∩ A ∧ b ∈ S ∩ B ∧
  ∃ P : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool, P ≤ Q ∧
    (∀ e, P e = true → (graphFKSrc cylinderSrc e).1 ∈ S ∧ (graphFKDst cylinderDst e).1 ∈ S) ∧
    ∃ i j, fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P (a,i) (b,j)

/-- Both contacting rods have been completed by the independent reserve. -/
def shellHit (S A B : Set (CylinderVertex w n))
    (Q ω : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool) : Prop :=
  ∃ a b, shellContacts S A B Q a b ∧ allVertical {a,b} ω

variable {A B S : Set (CylinderVertex w n)}
    {Q R ω : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
    {a b : CylinderVertex w n}

theorem shellContacts.congr (h : shellContacts S A B Q a b)
    (he : ∀ e, (graphFKSrc cylinderSrc e).1 ∈ S → (graphFKDst cylinderDst e).1 ∈ S → R e = Q e) :
    shellContacts S A B R a b := by
  obtain ⟨ha,hb,P,hle,hP,hc⟩ := h
  refine ⟨ha,hb,P,fun e => Bool.le_iff_imp.mpr fun hp => ?_,hP,hc⟩
  exact (he e (hP e hp).1 (hP e hp).2).trans (Bool.le_iff_imp.mp (hle e) hp)

theorem shellHit.offRods {T : Finset (CylinderVertex w n)} (h : ∀ a ∈ T, a ∉ S) :
    offRods T (shellHit S A B Q) := by
  intro r hr t ω b
  refine exists_congr fun a => exists_congr fun c => and_congr_right fun ht => ?_
  have hd : Disjoint T ({a,c} : Finset (CylinderVertex w n)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => h _ hi ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ht.1.1
    · exact ht.2.1.1
  exact offRods.allVertical hd r hr t ω b

variable [NeZero w] [NeZero n] {z : CylinderVertex w n}

theorem shellOdd.contacts (hw : 2 ≤ w) (hA : ChartArm z A) (hB : ChartArm z B)
    (hs : ∀ a ∈ S, OuterFree z a)
    (h : shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' S) (spatialSeam (radialCut z)) Q) :
    ∃ a b, shellContacts S A B Q a b := by
  obtain ⟨P,hle,hP,hS,hc⟩ := h
  rw [← partCharge_total (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)] at hc
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  let T := partEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P j
  have ht : T ≤ P := by
    intro e
    unfold T partEdges
    split <;> simp
  have hf (e) (he : T e = true) :
      OuterFree z (graphFKSrc cylinderSrc e).1 ∧ OuterFree z (graphFKDst cylinderDst e).1 := by
    have hp := hS e (Bool.le_iff_imp.mp (ht e) he)
    exact ⟨hs _ hp.1,hs _ hp.2⟩
  have he := partEdges_cycle _ _ _ hP j
  obtain ⟨a,i,ha,ha'⟩ := hA.meets_radial_spatial hw he hf hj
  obtain ⟨b,k,hb,hb'⟩ := hB.meets_radial_spatial hw he hf hj
  have haS := (hS _ (Bool.le_iff_imp.mp (ht _) ha)).1
  have hbS := (hS _ (Bool.le_iff_imp.mp (ht _) hb)).1
  exact ⟨_,_,⟨haS,ha'⟩,⟨hbS,hb'⟩,P,hle,hS,i,k,
    Quotient.exact ((partEdges_eq_true _ _ _ ha).1.trans (partEdges_eq_true _ _ _ hb).1.symm)⟩

omit [NeZero w] in
theorem shellHit.weld (hs : ∀ a ∈ S, a.2 ≠ cutLevel z) (h : shellHit S A B Q ω) :
    Weld z A B (Q ⊔ ω) := by
  obtain ⟨a,b,⟨ha,hb,P,hle,hP,i,j,hc⟩,hv⟩ := h
  let U := fun e => (Q ⊔ ω) e && decide (InChart z e)
  have hu : P ≤ U := by
    intro e
    refine Bool.le_iff_imp.mpr fun he => Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
    · exact Bool.le_iff_imp.mp ((hle.trans (le_sup_left : Q ≤ Q ⊔ ω)) e) he
    exact decide_eq_true ⟨hs _ (hP e he).1,hs _ (hP e he).2⟩
  have hv' : allVertical {a,b} (Q ⊔ ω) :=
    fun r hr t => Bool.le_iff_imp.mp ((show ω ≤ Q ⊔ ω from le_sup_right) _) (hv r hr t)
  refine ⟨a,ha.2,b,hb.2,hv',?_⟩
  have full : allVertical {a,b} U := by
    intro r hr t
    have hr' : r ∈ S := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact ha.1
      · exact hb.1
    exact Bool.and_eq_true_iff.mpr ⟨hv' r hr t,decide_eq_true ⟨hs _ hr',hs _ hr'⟩⟩
  let x (v) := decide (oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (a,0) =
    oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U v)
  have hx : fkColorCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U x := by
    intro e he
    simp only [x,oddPart_edge _ _ _ he]
  have he : x (a,0) = x (b,0) := calc
    x (a,0) = x (a,i) := full.color_eq hx (x := (a,0)) (y := (a,i)) (by simp) rfl
    _ = x (b,j) := fkIntrinsicConnected_color_eq hx (fkIntrinsicConnected_mono hu hc)
    _ = x (b,0) := full.color_eq hx (x := (b,j)) (y := (b,0)) (by simp) rfl
  exact Quotient.exact (of_decide_eq_true (he.symm.trans (decide_eq_true rfl)))

end TFIMCKG
