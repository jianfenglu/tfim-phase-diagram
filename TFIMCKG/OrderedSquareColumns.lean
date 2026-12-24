module

public import TFIMCKG.OrderedPinColumns

/-! Vertical paths on the physical square with hard-pinned top and bottom rows. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

/-- Restrict the unlimited path index to the physical height; all positions
from 0 through H+1 are represented without truncation. -/
private def pinHeight (H k : ℕ) : Fin (H+2) :=
  ⟨min k (H+1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

private def verticalBond (H : ℕ) (x : Fin (H+2)) (k : Fin (H+1)) :
    {e // e ∈ bonds (H+2) .free} := by
  let u : Site (H+2) := (x,k.castSucc)
  let v : Site (H+2) := (x,k.succ)
  have huv : u ≠ v := by
    intro h
    have h' := congrArg (fun z : Site (H+2) => z.2.val) h
    dsimp [u,v] at h'
    omega
  refine ⟨{u,v}, Finset.mem_image.mpr ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, rfl⟩⟩
  simp [adjacent,huv,u,v,coordinateNeighbor]

/-- Distinct spatial columns and distinct time slices never charge the
same edge; time links and wrapped edges are not used. -/
private def verticalColumnEdges (H M : ℕ) :
    ((Fin (H+2) × Fin (M+1)) × Fin (H+1)) ↪ FKTrotterEdge (H+2) M .free where
  toFun p := Sum.inl (verticalBond H p.1.1 p.2,p.1.2)
  inj' := by
    rintro ⟨⟨x,t⟩,k⟩ ⟨⟨y,u⟩,l⟩ h
    have hp := Sum.inl.inj h
    have ht : t = u := congrArg Prod.snd hp
    have hb := congrArg (fun p : {e // e ∈ bonds (H+2) .free} × Fin (M+1) =>
      (p.1.1 : Set (Site (H+2)))) hp
    have hset : ({(x,k.castSucc),(x,k.succ)} : Set (Site (H+2))) =
        {(y,l.castSucc),(y,l.succ)} := by simpa [verticalBond] using hb
    rcases Set.pair_eq_pair_iff.mp hset with ⟨a,_⟩ | ⟨a,b⟩
    · have hxy : x = y := congrArg Prod.fst a
      have hkl : k = l := Fin.ext (congrArg (fun z : Site (H+2) => z.2.val) a)
      simp [ht,hxy,hkl]
    · have hk := congrArg (fun z : Site (H+2) => z.2.val) a
      have hl := congrArg (fun z : Site (H+2) => z.2.val) b
      simp at hk hl
      omega

private def squarePinPath (H M : ℕ) (c : Fin (H+2) × Fin (M+1)) (k : ℕ) :
    FKTrotterVertex (H+2) M := ((c.1, pinHeight H k), c.2)

private theorem squarePinPath_ends (H M : ℕ) (c : Fin (H+2) × Fin (M+1)) (k : Fin (H+1)) :
    let e := verticalColumnEdges H M (c,k)
    let x := squarePinPath H M c
    (fkTrotterSrc e = x k ∧ fkTrotterDst e = x (k+1 : ℕ)) ∨
      (fkTrotterDst e = x k ∧ fkTrotterSrc e = x (k+1 : ℕ)) := by
  let q := verticalBond H c.1 k
  have hb := congrArg (fun t : Finset (Site (H+2)) => (t : Set (Site (H+2))))
    (fkSpatialEdgePair_unordered q)
  have hset : ({(c.1,k.castSucc),(c.1,k.succ)} : Set (Site (H+2))) =
    {(fkSpatialEdgePair q).1,(fkSpatialEdgePair q).2} := by simpa [q,verticalBond] using hb
  have h₀ : pinHeight H k = k.castSucc := Fin.ext (min_eq_left (by omega))
  have h₁ : pinHeight H (k+1 : ℕ) = k.succ := Fin.ext (min_eq_left (by omega))
  dsimp only
  rcases Set.pair_eq_pair_iff.mp hset with ⟨a,b⟩ | ⟨a,b⟩
  · left
    change ((fkSpatialEdgePair q).1,c.2) = _ ∧ ((fkSpatialEdgePair q).2,c.2) = _
    simp [squarePinPath,h₀,h₁,a,b]
  · right
    change ((fkSpatialEdgePair q).2,c.2) = _ ∧ ((fkSpatialEdgePair q).1,c.2) = _
    simp [squarePinPath,h₀,h₁,a,b]

/-- The two concrete rows used in the free-square pinning estimate. -/
def squarePinBottom (H : ℕ) : Finset (Site (H+2)) :=
  Finset.univ ×ˢ {0}
def squarePinTop (H : ℕ) : Finset (Site (H+2)) :=
  Finset.univ ×ˢ {Fin.last (H+1)}

theorem squarePinRows_disjoint (H : ℕ) : Disjoint (squarePinBottom H) (squarePinTop H) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,y⟩ hb ht
  simp only [squarePinBottom,Finset.mem_product,Finset.mem_univ,Finset.mem_singleton,true_and] at hb
  simp only [squarePinTop,Finset.mem_product,Finset.mem_univ,Finset.mem_singleton,true_and] at ht
  have h := congrArg Fin.val (hb.symm.trans ht)
  simp at h

/-- Physical square-grid estimate at a finite mesh, conditional only on
the concrete positive plus-spin magnetization lower bound. The H+2 columns
on *each* slice supply the lower bound; exactly one factor of M+1 cancels
the temporal normalization. This theorem does not assert spontaneous
magnetization or the free-boundary rectangle crossing result. -/
theorem fkPinMeshMean_sub_ge_width (H M : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (lo hi : Finset (Site (H+2))) (hd : Disjoint lo hi)
    (hbot : squarePinBottom H ⊆ lo) (htop : squarePinTop H ⊆ hi)
    (m : ℝ) (hm : 0 < m) (hmag : ∀ z : FKTrotterVertex (H+2) M,
      m ≤ fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo) (fkPinColumns M hi)
        (fkTrotterCoupling (b := .free) K g) true (fun s => spin (s z))) :
    2*((H:ℝ)+2)*m^2 ≤ fkPinMeshMean (H+2) M .free K g lo hi true -
      fkPinMeshMean (H+2) M .free K g lo hi false := by
  classical
  let lo' := fkPinColumns M lo
  let hi' := fkPinColumns M hi
  have hdis : Disjoint lo' hi' := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,t⟩ hx hy
    exact Finset.disjoint_left.mp hd (show x ∈ lo by simpa [lo',fkPinColumns] using hx)
      (by simpa [hi',fkPinColumns] using hy)
  have hb (c : Fin (H+2) × Fin (M+1)) : squarePinPath H M c 0 ∈ lo' := by
    apply Finset.mem_product.mpr
    refine ⟨hbot ?_, Finset.mem_univ _⟩
    simp [squarePinPath, squarePinBottom,pinHeight, Fin.ext_iff]
  have ht (c : Fin (H+2) × Fin (M+1)) : squarePinPath H M c (H+1) ∈ hi' := by
    apply Finset.mem_product.mpr
    refine ⟨htop ?_, Finset.mem_univ _⟩
    simp [squarePinPath, squarePinTop,pinHeight, Fin.ext_iff]
  have Dpos (e : FKTrotterEdge (H+2) M .free) : 0 ≤ fkTrotterSpatialDirection e := by
    cases e <;> simp [fkTrotterSpatialDirection]; positivity
  have h := fkPinned_directionalEnergy_ge_columns fkTrotterSrc fkTrotterDst lo' hi' hdis
    (fkTrotterCoupling K g) fkTrotterSpatialDirection (fkTrotterCoupling_nonneg hK hg) Dpos
    (H+1) (squarePinPath H M) (verticalColumnEdges H M) (squarePinPath_ends H M) hb ht m
    ((M:ℝ)+1)⁻¹ hm (by positivity) (fun _ => le_rfl) (fun c k _ => hmag (squarePinPath H M c k))
  rw [show (Fintype.card (Fin (H+2) × Fin (M+1)) : ℝ) * ((M:ℝ)+1)⁻¹ * (2*m^2) =
      2*((H:ℝ)+2)*m^2 by
    simp [Fintype.card_prod, mul_assoc, (show (M:ℝ)+1 ≠ 0 by positivity)]
    field_simp] at h
  dsimp only [fkPinMeshMean]
  simp_rw [← fkDirectionalEnergy_spatial_eq_sliceAverage]
  exact h

/-- Surface-order *conditional* bound on the actual opposite/matching
quantum partition ratio. The hypothesis is a local one-point bound, not an
assumed crossing or interface estimate. Spatial volume is fixed before
taking the time-mesh limit. -/
theorem tfimPinnedPartitionRatio_le_exp_of_meshMag (H : ℕ) (g : ℝ) (hg : 0 < g)
    {k₀ k₁ : ℝ} (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k₁) (lo hi : Finset (Site (H+2)))
    (hd : Disjoint lo hi) (hbot : squarePinBottom H ⊆ lo) (htop : squarePinTop H ⊆ hi)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ᶠ M : ℕ in atTop, ∀ k ∈ Set.Icc k₀ k₁, ∀ z : FKTrotterVertex (H+2) M,
      m ≤ fkPinnedExpectation fkTrotterSrc fkTrotterDst (fkPinColumns M lo) (fkPinColumns M hi)
        (fkTrotterCoupling (b := .free) k g) true (fun s => spin (s z))) :
    tfimPinnedPartition (H+2) .free k₁ g lo hi false / tfimPinnedPartition (H+2) .free k₁ g lo hi true ≤
      Real.exp (-(2*((H:ℝ)+2)*m^2*(k₁-k₀))) := by
  let C := 2*((H:ℝ)+2)*m^2
  let P := fun (k : ℝ) v => tfimPinnedPartition (H+2) .free k g lo hi v
  have hP (k : ℝ) (v : Bool) : 0 < P k v := tfimPinnedPartition_pos _ _ _ _ _ _ hd _
  have hdiff : C*(k₁-k₀) ≤ Real.log (P k₁ true / P k₁ false) - Real.log (P k₀ true / P k₀ false) := by
    apply ge_of_tendsto ((fkPinMeshLogRatio_tendsto (H+2) .free k₁ g hg lo hi hd).sub
      (fkPinMeshLogRatio_tendsto (H+2) .free k₀ g hg lo hi hd))
    filter_upwards [hmag] with M hM
    let f := fun k => fkPinMeshLogRatio (H+2) M .free k g lo hi
    have hdis : Disjoint (fkPinColumns M lo) (fkPinColumns M hi) := by
      apply Finset.disjoint_left.mpr
      rintro ⟨x,t⟩ hx hy
      exact Finset.disjoint_left.mp hd (show x ∈ lo by simpa [fkPinColumns] using hx)
        (by simpa [fkPinColumns] using hy)
    have hf (k : ℝ) : HasDerivAt f (fkPinMeshMean (H+2) M .free k g lo hi true -
        fkPinMeshMean (H+2) M .free k g lo hi false) k :=
      hasDerivAt_fkTrotterPinnedLogRatio (H+2) M .free k g _ _ hdis
    have hle (k : ℝ) (hk' : k ∈ interior (Set.Icc k₀ k₁)) : C ≤ deriv f k := by
      have hk'' := interior_subset hk'
      rw [(hf k).deriv]
      exact fkPinMeshMean_sub_ge_width H M k g (hk₀.trans hk''.1) hg lo hi hd hbot htop m hm (hM k hk'')
    change C*(k₁-k₀) ≤ f k₁ - f k₀
    exact (convex_Icc k₀ k₁).mul_sub_le_image_sub_of_le_deriv
      (continuous_iff_continuousAt.mpr fun k => (hf k).continuousAt).continuousOn
      (fun k _ => (hf k).differentiableAt.differentiableWithinAt) hle k₀ ⟨le_rfl,hk⟩ k₁ ⟨hk,le_rfl⟩ hk
  have hbase := (tfimPinnedPartitionRatio_mem_Icc (H+2) .free k₀ g hk₀ hg lo hi hd).2
  change P k₀ false / P k₀ true ≤ 1 at hbase
  have hlog₀ : 0 ≤ Real.log (P k₀ true / P k₀ false) :=
    Real.log_nonneg ((one_le_div (hP _ _)).mpr ((div_le_one (hP _ _)).mp hbase))
  change P k₁ false / P k₁ true ≤ Real.exp (-(C*(k₁-k₀)))
  rw [← Real.log_le_iff_le_exp (div_pos (hP _ _) (hP _ _))]
  rw [Real.log_div (hP k₁ false).ne' (hP k₁ true).ne']
  rw [Real.log_div (hP k₁ true).ne' (hP k₁ false).ne'] at hdiff
  linarith

end TFIMCKG
