module

public import TFIMCKG.OrderedGraphPressure
public import TFIMCKG.OrderedStrip

/-! Literal pinned rectangles for the surface-tension estimate. The n+1 by h
interior has physical exterior neighbors above, below, and at the two sides.
There are no diagonal/corner edges and exactly 2h lateral pin bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Matrix Topology Classical

abbrev RectPinVertex (n h : ℕ) := (Fin (n+1) × Fin (h+2)) ⊕ (Bool × Fin h)
abbrev RectPinEdge (n h : ℕ) :=
  ((Fin (n+1) × Fin (h+1)) ⊕ (Fin n × Fin h)) ⊕ (Bool × Fin h)

def rectInteriorRow {h : ℕ} (j : Fin h) : Fin (h+2) := j.succ.castSucc

/-- Spatial nearest-neighbor edges, each counted exactly once. -/
def rectPinSrc {n h : ℕ} : RectPinEdge n h → RectPinVertex n h
  | .inl (.inl (x,j)) => .inl (x,j.castSucc)
  | .inl (.inr (x,j)) => .inl (x.castSucc,rectInteriorRow j)
  | .inr p => .inr p

def rectPinDst {n h : ℕ} : RectPinEdge n h → RectPinVertex n h
  | .inl (.inl (x,j)) => .inl (x,j.succ)
  | .inl (.inr (x,j)) => .inl (x.succ,rectInteriorRow j)
  | .inr (right,j) => .inl (if right then Fin.last n else 0, rectInteriorRow j)

def rectPinHeight {n h : ℕ} : RectPinVertex n h → ℕ
  | .inl (_,y) => y
  | .inr (_,y) => y.val+1

def rectPinBottom (n h : ℕ) : Finset (RectPinVertex n h) :=
  Finset.univ.filter (fun z => match z with
    | .inl (_,y) => y = 0
    | .inr _ => False)

def rectPinTop (n h : ℕ) : Finset (RectPinVertex n h) :=
  Finset.univ.filter (fun z => match z with
    | .inl (_,y) => y = Fin.last (h+1)
    | .inr _ => False)

def rectPinSides (n h : ℕ) : Finset (RectPinVertex n h) :=
  Finset.univ.filter (fun z => match z with
    | .inl _ => False
    | .inr _ => True)

def rectPinPositive (n h : ℕ) := rectPinTop n h ∪ rectPinSides n h

theorem rectPin_disjoint (n h : ℕ) : Disjoint (rectPinBottom n h) (rectPinPositive n h) := by
  rw [rectPinPositive,Finset.disjoint_union_right]
  constructor
  · apply Finset.disjoint_left.mpr
    rintro (⟨x,y⟩|p) hb ht
    · simp only [rectPinBottom,rectPinTop,Finset.mem_filter,Finset.mem_univ,true_and] at hb ht
      have he := congrArg Fin.val (hb.symm.trans ht)
      simp at he
    · simp [rectPinBottom] at hb
  · apply Finset.disjoint_left.mpr
    rintro (p|p) hb hs
    · simp [rectPinSides] at hs
    · simp [rectPinBottom] at hb

def rectPinColumn (n h : ℕ) (x : Fin (n+1)) (i : ℕ) : RectPinVertex n h :=
  .inl (x,⟨min i (h+1), by omega⟩)

def rectPinColumnEdges (n h : ℕ) : Fin (n+1) × Fin (h+1) ↪ RectPinEdge n h where
  toFun p := .inl (.inl p)
  inj' _ _ e := Sum.inl.inj (Sum.inl.inj e)

def rectCutCouplings (n h : ℕ) (k : ℝ) : RectPinEdge n h → ℝ
  | .inl _ => k
  | .inr _ => 0

theorem rectCutCouplings_nonneg (n h : ℕ) {k : ℝ} (hk : 0 ≤ k) (e : RectPinEdge n h) :
    0 ≤ rectCutCouplings n h k e := by cases e <;> simp [rectCutCouplings,hk]

/-- Compression with exterior pins, before cutting side bonds. This retains
the correct local fields from each incident fixed neighbor. -/
def rectPinnedPartition (n h : ℕ) (k g : ℝ) (v : Bool) : ℝ :=
  graphPinnedPartition rectPinSrc rectPinDst (fun _ => k) g (rectPinBottom n h) (rectPinPositive n h) v

/-- Actual pinned Gibbs partition with lateral bonds absent. The side vertices
are retained as isolated fixed spins (one basis choice; no trace factor). -/
def rectCutPinnedPartition (n h : ℕ) (k g : ℝ) (v : Bool) : ℝ :=
  graphPinnedPartition rectPinSrc rectPinDst (rectCutCouplings n h k) g
    (rectPinBottom n h) (rectPinPositive n h) v

def rectPinMean (n h : ℕ) (k g : ℝ) (z : RectPinVertex n h) : ℝ :=
  graphPinnedQuantumMean rectPinSrc rectPinDst (fun _ => k) g (rectPinBottom n h)
    (rectPinPositive n h) true (fun s => spin (s z))

theorem rectPinnedRatio_le_exp (n h : ℕ) (g : ℝ) (hg : 0 < g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a b, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i)) :
    rectPinnedPartition n h b g false / rectPinnedPartition n h b g true ≤
      Real.exp (-(2*((n:ℝ)+1)*m^2*(b-a))) := by
  have hmain := graphPinnedRatio_le_exp_of_columns
    (rectPinSrc (n := n) (h := h)) rectPinDst (fun _ => (1:ℝ)) (by simp) g hg
    (rectPinBottom n h) (rectPinPositive n h) (rectPin_disjoint n h) ha hab (h+1)
    (rectPinColumn n h) (rectPinColumnEdges n h)
    (fun x j => ⟨by
      change Sum.inl (x,j.castSucc) = rectPinColumn n h x j
      simp [rectPinColumn, Fin.ext_iff], by
      change Sum.inl (x,j.succ) = rectPinColumn n h x (j.val+1)
      simp [rectPinColumn, Fin.ext_iff, min_eq_left (show j.val+1 ≤ h+1 by omega)]⟩)
    (fun x => by
      have he : rectPinColumn n h x 0 = .inl (x,0) := by rfl
      rw [he]
      simp [rectPinBottom])
    (fun x => by
      apply Finset.mem_union_left
      have he : rectPinColumn n h x (h+1) = .inl (x,Fin.last (h+1)) := by
        unfold rectPinColumn
        exact congrArg (fun y : Fin (h+2) => Sum.inl (x,y)) (Fin.ext (by simp))
      rw [he]
      simp [rectPinTop])
    m 1 hm zero_le_one (fun _ => le_rfl)
    (fun k hk x i hi => by simpa only [mul_one, rectPinMean] using hmag k hk x i hi)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_one] at hmain
  unfold rectPinnedPartition
  rwa [show -((n:ℝ)+1)*(2*m^2)*(b-a) = -(2*((n:ℝ)+1)*m^2*(b-a)) by ring] at hmain

private def rectDeletedPotential (n h : ℕ) (k : ℝ) (s : SpinConfig (RectPinVertex n h)) : ℝ :=
  ∑ p : Bool × Fin h, k * spin (s (rectPinSrc (Sum.inr p : RectPinEdge n h))) *
    spin (s (rectPinDst (Sum.inr p : RectPinEdge n h)))

private theorem rectDeletedPotential_bound (n h : ℕ) (k : ℝ) (s : SpinConfig (RectPinVertex n h)) :
    |rectDeletedPotential n h k s| ≤ 2*|k| *h := by
  unfold rectDeletedPotential
  have hs (z : RectPinVertex n h) : |spin (s z)| = 1 := by cases s z <;> simp [spin]
  calc
    _ ≤ ∑ p : Bool × Fin h, |k * spin (s (rectPinSrc (Sum.inr p : RectPinEdge n h))) *
        spin (s (rectPinDst (Sum.inr p : RectPinEdge n h)))| := Finset.abs_sum_le_sum_abs ..
    _ = _ := by simp [abs_mul,hs,Fintype.card_prod]; ring

private theorem rectHamiltonian_cut_eq (n h : ℕ) (k g : ℝ) :
    graphTFIM rectPinSrc rectPinDst (rectCutCouplings n h k) g =
      graphTFIM rectPinSrc rectPinDst (fun (_ : RectPinEdge n h) => k) g +
      Matrix.diagonal (fun s => (rectDeletedPotential n h k s : ℂ)) := by
  unfold graphTFIM
  rw [add_right_comm, Matrix.diagonal_add]
  congr 2
  ext s
  unfold graphBondEnergy rectDeletedPotential
  simp only [Fintype.sum_sum_type,rectCutCouplings, zero_mul,Finset.sum_const_zero,add_zero]
  push_cast
  ring

theorem rectCutPinnedLogPartition_cost (n h : ℕ) (k g : ℝ) (v : Bool) :
    |Real.log (rectCutPinnedPartition n h k g v) - Real.log (rectPinnedPartition n h k g v)| ≤
      2*|k| *h := by
  let lo := rectPinBottom n h
  let hi := rectPinPositive n h
  let _ : Nonempty (GraphPinned lo hi v) := graphPinned_nonempty (rectPin_disjoint n h) v
  let A := graphPinnedHamiltonian rectPinSrc rectPinDst (fun (_ : RectPinEdge n h) => k) g lo hi v
  have hA : A.IsHermitian := (graphTFIM_isHermitian _ _ _ _).submatrix _
  change |Real.log (partitionFunction ((graphTFIM rectPinSrc rectPinDst (rectCutCouplings n h k) g).submatrix
    (Subtype.val : GraphPinned lo hi v → SpinConfig (RectPinVertex n h)) Subtype.val)) -
    Real.log (partitionFunction A)| ≤ 2*|k| *h
  rw [rectHamiltonian_cut_eq]
  have he : (graphTFIM rectPinSrc rectPinDst (fun (_ : RectPinEdge n h) => k) g +
      Matrix.diagonal (fun s => (rectDeletedPotential n h k s : ℂ))).submatrix
      (Subtype.val : GraphPinned lo hi v → SpinConfig (RectPinVertex n h)) Subtype.val =
      A + Matrix.diagonal (fun z => (rectDeletedPotential n h k z.1 : ℂ)) := by
    ext x y
    by_cases h : x = y
    · subst y; simp [A,graphPinnedHamiltonian,Matrix.submatrix_apply]
    · have h' : x.val ≠ y.val := fun he => h (Subtype.ext he)
      simp [A,graphPinnedHamiltonian,Matrix.submatrix_apply,h,h']
  rw [he]
  exact quantumLogPartition_diagonal_lipschitz A hA _ _ (fun z => rectDeletedPotential_bound n h k z.1)

theorem rectCutPinnedRatio_le_exp (n h : ℕ) (g : ℝ) (hg : 0 < g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a b, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i)) :
    rectCutPinnedPartition n h b g false / rectCutPinnedPartition n h b g true ≤
      Real.exp (4*|b| *h - 2*((n:ℝ)+1)*m^2*(b-a)) := by
  have hra := rectPinnedRatio_le_exp n h g hg ha hab m hm hmag
  have hpos (v : Bool) : 0 < rectPinnedPartition n h b g v :=
    graphPinnedPartition_pos _ _ _ _ _ _ (rectPin_disjoint n h) v
  have hcpos (v : Bool) : 0 < rectCutPinnedPartition n h b g v :=
    graphPinnedPartition_pos _ _ _ _ _ _ (rectPin_disjoint n h) v
  rw [← Real.log_le_iff_le_exp (div_pos (hpos false) (hpos true)),
    Real.log_div (hpos false).ne' (hpos true).ne'] at hra
  rw [← Real.log_le_iff_le_exp (div_pos (hcpos false) (hcpos true)),
    Real.log_div (hcpos false).ne' (hcpos true).ne']
  have hf := abs_le.mp (rectCutPinnedLogPartition_cost n h b g false)
  have ht := abs_le.mp (rectCutPinnedLogPartition_cost n h b g true)
  linarith [hf.2, ht.1]

end TFIMCKG
