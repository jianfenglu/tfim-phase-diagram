module
public import TFIMCKG.FieldCutMagnetization
public import TFIMCKG.OrderedClassicalBorn
public import Mathlib.LinearAlgebra.Matrix.Reindex
/-! Exact elimination of the permanent plus ghost. Its pinned transverse
flip vanishes; all other Pauli flips survive. Thus the quantity entering the
thermodynamic order parameter is the trace for Q-v∑Z, with no extra spin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology Matrix Matrix.Norms.Operator BigOperators Classical

abbrev FieldPinned (V : Type*) := GraphPinned (∅:Finset (V⊕Unit)) (extraGraphGhostSet V) true

def fieldGhostConfigEquiv (V : Type*) : SpinConfig V ≃ FieldPinned V where
  toFun a := ⟨Sum.elim a (fun _=>true),⟨by simp,by
    intro x hx
    have h:x=Sum.inr ():=Finset.mem_singleton.mp hx
    subst x;rfl⟩⟩
  invFun z := fun x=>z.val (.inl x)
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext;funext x;cases x with
    | inl => rfl
    | inr t => cases t;exact (z.property.2 (.inr ()) (by simp [extraGraphGhostSet])).symm

@[simp] theorem fieldGhost_lift_site {V : Type*} (s:SpinConfig V) (x:V) :
    (fieldGhostConfigEquiv V s).val (.inl x)=s x := rfl
@[simp] theorem fieldGhost_lift_ghost {V : Type*} (s:SpinConfig V) (x:Unit) :
    (fieldGhostConfigEquiv V s).val (.inr x)=true := rfl

private theorem fieldGhostConfig_flip {V : Type*} [DecidableEq V] (x : V) (s:SpinConfig V) :
    (fieldGhostConfigEquiv V (flip x s)).val = flip (.inl x) (fieldGhostConfigEquiv V s).val := by
  funext y;cases y with
  | inl y =>
    by_cases h:y=x
    · subst y;simp
    · simp [flip_apply_ne h,flip_apply_ne (show Sum.inl y≠(Sum.inl x:V⊕Unit) by simpa)]
  | inr y => simp [flip_apply_ne]

private theorem fieldGhost_pauliX {V:Type*} [Fintype V] [DecidableEq V]
    (t s:SpinConfig V) :
    (∑z:V⊕Unit,pauliX z) (fieldGhostConfigEquiv V t).val (fieldGhostConfigEquiv V s).val =
      (∑x:V,pauliX x) t s := by
  let e:=fieldGhostConfigEquiv V
  have hl (x:V) : pauliX (Sum.inl x) (e t).val (e s).val = pauliX x t s := by
    have he: (e t).val=flip (.inl x) (e s).val ↔ t=flip x s := by
      rw [←fieldGhostConfig_flip]
      exact ⟨fun h=>e.injective (Subtype.ext h),fun h=>congrArg (fun w=>(e w).val) h⟩
    simp only [pauliX,he]
  have hr : pauliX (Sum.inr ()) (e t).val (e s).val = 0 := by
    apply ite_eq_right;intro he;have h:=congrFun he (.inr ());simp [e] at h
  change (∑z:V⊕Unit,pauliX z) (e t).val (e s).val = _
  simp only [Matrix.sum_apply,Fintype.sum_sum_type,Fintype.sum_unique,hl,hr,add_zero]

def tfimLongitudinalHamiltonian (L:ℕ) (b:Boundary) (K g v:ℝ) :=
  hamiltonian L b K g - (v:ℂ) • ∑x:Site L,pauliZ x

abbrev fieldGhostHamiltonian (L:ℕ) (b:Boundary) (K g v:ℝ) :=
  graphPinnedHamiltonian (ghostFieldGraphSrc (spinSpatialSrc (L:=L) (b:=b)) id)
    (ghostFieldGraphDst spinSpatialDst) (Sum.elim (fun _=>K) (fun _=>v)) g ∅
    (extraGraphGhostSet (Site L)) true

theorem fieldGhostHamiltonian_reindex (L:ℕ) (b:Boundary) (K g v:ℝ) :
    Matrix.reindexAlgEquiv ℂ ℂ (fieldGhostConfigEquiv (Site L)).symm
      (fieldGhostHamiltonian L b K g v) = tfimLongitudinalHamiltonian L b K g v := by
  let e:=fieldGhostConfigEquiv (Site L)
  have hb (s:SpinConfig (Site L)) :
      graphBondEnergy (ghostFieldGraphSrc (spinSpatialSrc (L:=L) (b:=b)) id)
        (ghostFieldGraphDst spinSpatialDst) (Sum.elim (fun _=>K) (fun _=>v)) (e s).val =
        K*bondSum b s + v*∑x:Site L,spin (s x) := by
    have h:=fkSpatialSpinWeight_eq_boltzmann L b K s
    unfold fkSpinWeight at h; rw [←Real.exp_sum] at h
    have h':=Real.exp_injective h
    unfold graphBondEnergy;rw [Fintype.sum_sum_type]
    change (∑j:SpinSpatialBond L b,K*spin (s (spinSpatialSrc j))*spin (s (spinSpatialDst j))) +
      (∑x:Site L,v*spin (s x)*spin true) = _
    exact congrArg₂ (·+·) h' (by simp [spin,Finset.mul_sum])
  ext t s
  change graphTFIM _ _ _ g (e t).val (e s).val = _
  simp only [tfimLongitudinalHamiltonian,hamiltonian,graphTFIM,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.diagonal_apply,smul_eq_mul]
  have hx : (∑z:Site L⊕Unit,@pauliX _ (Classical.decEq _) _ z) (e t).val (e s).val = (∑x:Site L,pauliX x) t s := by
    rw [show Classical.decEq (Site L⊕Unit) = (inferInstance : DecidableEq (Site L⊕Unit)) from Subsingleton.elim _ _]
    exact fieldGhost_pauliX t s
  simp only [Matrix.sum_apply] at hx ⊢
  have ht : (e t).val=(e s).val ↔ t=s := ⟨fun h=>e.injective (Subtype.ext h),fun h=>congrArg (fun z=>(e z).val) h⟩
  by_cases he:t=s
  · subst s;simp only [ite_eq_left,pauliZ,hb,Complex.ofReal_neg, Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]
    linear_combination (-(g:ℂ))*hx
  · simp only [ht,he,ite_false,zero_add,pauliZ,Finset.sum_const_zero,mul_zero,sub_zero]
    exact congrArg (fun z:ℂ => ((-g:ℝ):ℂ)*z) hx

def tfimLongitudinalFiniteMean (L:ℕ) (b:Boundary) (K g v:ℝ) (x:Site L) : ℝ :=
  ((gibbsWeight (tfimLongitudinalHamiltonian L b K g v) * pauliZ x).trace.re) /
    partitionFunction (tfimLongitudinalHamiltonian L b K g v)

theorem fieldGhost_quantumMean_eq (L:ℕ) (b:Boundary) (K g v:ℝ) (x:Site L) :
    ghostPinnedQuantumMean (spinSpatialSrc (L:=L) (b:=b)) spinSpatialDst id
      (fun _=>K) (fun _=>v) g x = tfimLongitudinalFiniteMean L b K g v x := by
  let G:=fieldGhostHamiltonian L b K g v
  let Q:=tfimLongitudinalHamiltonian L b K g v
  let e:=fieldGhostConfigEquiv (Site L)
  let f:=Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hf : Continuous f := by apply continuous_matrix;intro i j;exact (continuous_apply (e j)).comp (continuous_apply (e i))
  have hw : f (gibbsWeight G)=gibbsWeight Q := by
    unfold gibbsWeight
    calc
      _ = NormedSpace.exp (f (-G)) := NormedSpace.map_exp f.toAlgHom hf (-G)
      _ = _ := by rw [map_neg,show f G=Q from fieldGhostHamiltonian_reindex L b K g v]
  have hd (s:SpinConfig (Site L)) : gibbsWeight G (e s) (e s)=gibbsWeight Q s s :=
    congrArg (fun A:Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ=>A s s) hw
  have hz : partitionFunction G=partitionFunction Q := by
    unfold partitionFunction Matrix.trace
    congr 1
    exact (e.sum_comp (fun z=>gibbsWeight G z z)).symm.trans (Finset.sum_congr rfl fun s _=>hd s)
  have hn (s:SpinConfig (Site L)) : (gibbsWeight Q*pauliZ x) s s=gibbsWeight Q s s*(spin (s x):ℂ) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single s]
    · simp [pauliZ]
    · intro t _ h;simp [pauliZ,h]
    · simp
  change (∑z:FieldPinned (Site L),spin (z.val (.inl x))*(gibbsWeight G z z).re)/partitionFunction G = _
  unfold tfimLongitudinalFiniteMean
  change _=(gibbsWeight Q*pauliZ x).trace.re/partitionFunction Q
  rw [hz,←e.sum_comp (fun z=>spin (z.val (.inl x))*(gibbsWeight G z z).re)]
  congr 1
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl;intro s _
  change spin (s x)*(gibbsWeight G (e s) (e s)).re=((gibbsWeight Q*pauliZ x) s s).re
  rw [hd,hn,Complex.mul_re];simp;ring

theorem tfimLongitudinalFiniteMean_order (L:ℕ) (b:Boundary) {K P g g' v w:ℝ}
    (hK:0≤K) (hP:K≤P) (hg:0≤g) (hg':g≤g') (hv:0≤v) (hw:v≤w) (x:Site L) :
    tfimLongitudinalFiniteMean L b K g' v x ≤ tfimLongitudinalFiniteMean L b P g w x := by
  rw [←fieldGhost_quantumMean_eq,←fieldGhost_quantumMean_eq]
  exact ghostPinnedQuantumMean_parameter_order _ _ _ _ _ _ _ hg hg' (fun _=>hK) (fun _=>hP)
    (fun _=>hv) (fun _=>hw) _
end TFIMCKG
