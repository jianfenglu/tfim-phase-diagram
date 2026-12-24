module
public import TFIMCKG.FlagLightConeSignal
public import TFIMCKG.FlagLightConeGeometry
public import TFIMCKG.SpinMagneticEnergy
public import TFIMCKG.OrderedGapIdentity

/-! # The physical finite-propagation signal estimate for the TFIM parent
Original left-spin insertions act on *every* flag sector. For any independent
layer schedule narrower than the physical separation, all hypotheses of the
pruning estimate follow from the true CKG cutoff, the square lattice metric,
and the unperturbed full Gibbs vector. The constants are volume independent.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {L r : ℕ}

/-- Physical operator acting on every flag fiber (not just the vacuum corner). -/
def cellFlagAmplify (A : TFIMCellOp L) : CellFlagOp I L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun t : SpinConfig I => A (v t))
      map_add' := by intro a b; ext1 t; exact map_add A _ _
      map_smul' := by intro c a; ext1 t; exact map_smul A _ _ }

theorem cellFlagAmplify_norm_le (A : TFIMCellOp L) (ha : ‖A‖≤1) : ‖cellFlagAmplify (I:=I) A‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro v
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ v]
  refine Finset.sum_le_sum (fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _))

theorem cellFlagAmplify_vacuum (A : TFIMCellOp L) (w : TFIMCellHilbert L) :
    cellFlagAmplify (I:=I) A (cellFlagVacuum w) = cellFlagVacuum (A w) := by
  ext1 t
  change A (if t=(fun _ => false) then w else 0) = if _ then A w else 0
  split_ifs <;> simp

theorem cellFlagAmplify_reflect (A : TFIMCellOp L) (s : Finset I) :
    Commute (cellFlagAmplify A) (cellFlagReflect s) := by
  apply ContinuousLinearMap.ext; intro v; ext1 t
  change A (if ∀i∈s,t i=false then v t else -v t)= if _ then A (v t) else -A (v t)
  split_ifs <;> simp

theorem cellFlagGate_amplify {A q : TFIMCellOp L} (h : Commute q A) (i : I) :
    Commute (cellFlagGate i q) (cellFlagAmplify A) := by
  apply ContinuousLinearMap.ext; intro v; ext1 t
  change (if t i then -q (A (v t)) else q (A (v t))) + flagCofactor q (A (v (flip i t))) =
    A ((if t i then -q (v t) else q (v t))+flagCofactor q (v (flip i t)))
  have h1 := DFunLike.congr_fun h.eq (v t)
  have h2 := DFunLike.congr_fun (flagCofactor_commute h).eq (v (flip i t))
  change q (A (v t))=A (q (v t)) at h1
  change flagCofactor q (A (v (flip i t)))=A (flagCofactor q (v (flip i t))) at h2
  split_ifs <;> simp [map_add,h1,h2]

theorem cellFlagVacuum_norm (w : TFIMCellHilbert L) : ‖cellFlagVacuum (I:=I) w‖=‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ) w,cellFlagVacuum_inner]
  simp [cellFlagVacuum]

/-- Exact magnetic insertion in the CKG coordinate convention. -/
def physicalMagneticRead (x : Site L) : TFIMCellOp L := orderedParentCoordinateEquiv.symm (orderedMagneticSign x)

theorem physicalMagneticRead_norm (x : Site L) : ‖physicalMagneticRead x‖≤1 := by
  rw [← orderedParentCoordinateEquiv_norm]; simpa [physicalMagneticRead] using orderedMagneticSign_norm_le x

theorem physicalCellGate_magnetic_commute (b : Boundary) (hr : 0<r) (hL : r≤L) (K g k : ℝ)
    (u : SpinCellLabel L r) (x : Site L) (hx : x∉spinCellPadded b hr hL u) :
    Commute (physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)) (physicalMagneticRead x) := by
  apply (Commute.one_left _).sub_left; apply Commute.smul_left; apply Commute.sum_left
  intro z hz
  apply orderedParentCoordinateEquiv.injective
  rw [map_mul,map_mul,physicalMagneticRead]
  change _ * orderedParentCoordinateEquiv (orderedParentCoordinateEquiv.symm (orderedMagneticSign x)) =
    orderedParentCoordinateEquiv (orderedParentCoordinateEquiv.symm (orderedMagneticSign x)) * _
  rw [orderedParentCoordinateEquiv.apply_symm_apply]
  apply orderedMagneticSign_commutes_cut x (S:=(spinLightConeBall b z r : Set _))
  · exact fun h => hx (Finset.mem_biUnion.mpr ⟨z,hz,h⟩)
  · exact tfim_orderedCutParent_supported _ _ _ _ _ z (mem_spinLightConeBall_center b z hr)

/-- The light cone at a specified normalization, shared with soft detectability. -/
theorem tfim_physical_flag_light_cone_at (K g B C a : ℝ) {L r : ℕ} (hr : 0<r)
    (hL : r≤L) (b : Boundary) (x y : Site L) (p : List (FlagLayer (SpinCellLabel L r)))
    (par : ∀z∈p, flagLayerParallel (paddedCellTouch b hr hL) z)
    (far : p.length*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x)
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2 : ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤C*Real.exp (-a*(r:ℝ))) :
      let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
      let q := fun u => physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))
      let v := cellFlagVacuum (I:=SpinCellLabel L r) Ω
      let X := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead x)
      let Y := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead y)
      ‖inner ℂ (X v) (flagCircuit q (flagLayerWord p) (Y v)) - inner ℂ (X v) (Y v)‖ ≤
        2*((flagLayerWord p).length:ℝ)*Real.sqrt (2*C*Real.exp (-a*(r:ℝ))) := by
  let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
  let q := fun u => physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
  let full := fun u => physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
  let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))
  let v := cellFlagVacuum (I:=SpinCellLabel L r) Ω
  let X := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead x)
  let Y := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead y)
  let T := paddedCellTouch b hr hL
  let seed := fun u => y∈spinCellPadded b hr hL u
  have hq (u) : 0≤q u ∧ ‖q u‖≤1 := ⟨(h u).1,(h u).2.1⟩
  have hΩ : ‖Ω‖=1 := by
    change ‖gaussianVectorizeEquiv _ (gibbsSqrt _ _)‖=1
    rw [← orderedVectorSwap_gibbs,orderedVectorSwap.norm_map,orderedGibbsVector_norm]
  have he (i) : ‖(1-q i) Ω‖≤C*Real.exp (-a*(r:ℝ)) := by
    have hz : full i Ω=Ω := physicalFullCellUpdate_gibbsVector hr hL i b K g k
    have h' : (1-q i) Ω=(full i-q i) Ω := by change Ω-q i Ω=full i Ω-q i Ω; rw [hz]
    rw [h']
    refine ((full i-q i).le_opNorm Ω).trans ?_
    rw [hΩ,mul_one]; exact (h i).2.2
  have hvac (i) : ‖cellFlagGate i (q i) v-v‖ ≤ Real.sqrt (2*C*Real.exp (-a*(r:ℝ))) := by
    apply Real.le_sqrt_of_sq_le
    rw [cellFlagGate_vacuum_cost i (q i) (hq i).1 (hq i).2 Ω]
    have hrinner : (inner ℂ Ω ((1-q i) Ω)).re ≤ C*Real.exp (-a*(r:ℝ)) := by
      apply (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
      rw [hΩ,one_mul]; exact he i
    linarith
  change ‖inner ℂ (X v) (flagCircuit q (flagLayerWord p) (Y v)) - inner ℂ (X v) (Y v)‖ ≤ _
  refine flagCircuit_separated_signal seed T (fun i => Or.inl rfl) q (fun i => (hq i).1) (fun i => (hq i).2)
    ?_ X Y ?_ ?_ ?_ Ω ?_ ?_ (Real.sqrt (2*C*Real.exp (-a*(r:ℝ)))) (Real.sqrt_nonneg _) hvac (flagLayerWord p) ?_ ?_
  · intro i j hx; apply physicalCutCellUpdate_commute
    exact by_contra fun h' => hx (Or.inr h')
  · exact cellFlagAmplify_norm_le _ (physicalMagneticRead_norm x)
  · exact cellFlagAmplify_norm_le _ (physicalMagneticRead_norm y)
  · intro i hi
    exact cellFlagGate_amplify (physicalCellGate_magnetic_commute b hr hL K g k i y hi) i
  · rw [cellFlagVacuum_norm,hΩ]
  · change cellFlagsSupported ∅ ((cellFlagAmplify (physicalMagneticRead y)) v)
    rw [cellFlagAmplify_vacuum]
    exact flagsSupported_vacuum _ _
  · exact cellFlagAmplify_reflect _
  · intro i hi
    exact (cellFlagGate_amplify (physicalCellGate_magnetic_commute b hr hL K g k i x
      (flagReach_far_readout b hr hL x y p par far hi)) i).symm

/-- Matrix-element version of the propagation bound for every circuit of
parallel cell layers and global vacuum reflections, with physical separation
10r times layer depth plus 5r. The price counts individual gates/reflections.
For j walks at a fixed number of colors this is O(j N exp(-a r/2)). -/
theorem tfim_physical_flag_light_cone (K g : ℝ) :
    ∃ B C a : ℝ, 0<B ∧ 0≤C ∧ 0<a ∧ ∀{L r : ℕ} (hr : 0<r) (hL : r≤L) (b : Boundary)
      (x y : Site L) (p : List (FlagLayer (SpinCellLabel L r)))
      (_par : ∀z∈p, flagLayerParallel (paddedCellTouch b hr hL) z)
      (_far : p.length*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x),
      let k := (B * (((2*r)^2 : ℕ) : ℝ))⁻¹
      let q := fun u => physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))
      let v := cellFlagVacuum (I:=SpinCellLabel L r) Ω
      let X := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead x)
      let Y := cellFlagAmplify (I:=SpinCellLabel L r) (physicalMagneticRead y)
      ‖inner ℂ (X v) (flagCircuit q (flagLayerWord p) (Y v)) - inner ℂ (X v) (Y v)‖ ≤
        2*((flagLayerWord p).length:ℝ)*Real.sqrt (2*C*Real.exp (-a*(r:ℝ))) := by
  obtain ⟨B,C,a,hB,hC,ha,h⟩ := tfim_physical_cell_sweep K g
  refine ⟨B,C,a,hB,hC,ha,?_⟩
  intro L r hr hL b x y p par far
  exact tfim_physical_flag_light_cone_at K g B C a hr hL b x y p par far
    (fun u => ((h hr hL b []).1 u).2.2)
end TFIMCKG
