module
public import TFIMCKG.OrderedAnnulusEmbeddedRate

/-! Actual horizontal inset chains through translated physical
rectangles on the same periodic Trotter clock. Their probabilities
are paid under one arbitrary positive-mass exterior slice. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 900000

abbrev OrderedAnnulusRectEdge (N H M : ℕ) := GraphFKEdge (OrderedRectSite N H) (OrderedRectBond N H) M
abbrev OrderedAnnulusRectVertex (N H M : ℕ) := GraphFKVertex (OrderedRectSite N H) M

local instance (priority := high) orderedAnnulusRectEdgeClassical (N H M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge N H M) := Classical.decEq _

def orderedAnnulusRectSrc {N H M : ℕ} {G : Type*} (s : G → OrderedAnnulusRectVertex N H M) :
    OrderedAnnulusRectEdge N H M ⊕ G → OrderedAnnulusRectVertex N H M :=
  Sum.elim (graphFKSrc orderedRectBondSrc) s

def orderedAnnulusRectDst {N H M : ℕ} {G : Type*} (d : G → OrderedAnnulusRectVertex N H M) :
    OrderedAnnulusRectEdge N H M ⊕ G → OrderedAnnulusRectVertex N H M :=
  Sum.elim (graphFKDst orderedRectBondDst) d

def orderedAnnulusRectStrength (N H M : ℕ) {G : Type*}
    (K g : ℝ) (extJ : G → ℝ) : OrderedAnnulusRectEdge N H M ⊕ G → ℝ :=
  Sum.elim (graphFKCoupling M (fun _ => K) g) extJ

def orderedAnnulusSeamAnchor (N H M : ℕ) (x y step i : ℕ) : OrderedAnnulusRectVertex N H M :=
  ((Fin.ofNat (N+1) (x+i*step),Fin.ofNat (H+1) y),0)

theorem orderedAnnulusSeamAnchor_val {N H M : ℕ} (x y step i : ℕ)
    (hx : x+i*step ≤ N) (hy : y ≤ H) :
    (orderedAnnulusSeamAnchor N H M x y step i).1.1.val = x+i*step ∧
      (orderedAnnulusSeamAnchor N H M x y step i).1.2.val = y := by
  unfold orderedAnnulusSeamAnchor
  constructor <;> change _ % _ = _ <;> apply Nat.mod_eq_of_lt <;> omega

private theorem orderedAnnulusRect_translate_strength {n h N H M x₀ y₀ : ℕ}
    (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (K g : ℝ) (a : OrderedAnnulusRectEdge n h M) :
    graphFKCoupling (V:=OrderedRectSite n h) M (fun _ : OrderedRectBond n h => K) g a =
      graphFKCoupling (V:=OrderedRectSite N H) M (fun _ : OrderedRectBond N H => K) g
        (orderedRectTranslateMeshBonds M hx hy a) := by
  rcases a with a|a <;> rfl

theorem orderedAnnulusRect_translated_rate {n h N H M x₀ y₀ : ℕ}
    {G : Type*} [Fintype G]
    (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (S D : G → OrderedAnnulusRectVertex N H M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc S) (orderedAnnulusRectDst D) (orderedAnnulusRectStrength N H M K g J)) b)
    (A : (OrderedAnnulusRectEdge n h M → Bool) → Prop)
    (hA : ∀ ⦃v w⦄, v ≤ w → A v → A w) :
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g)) A ≤
      orderedFKWeightedEvent
        (fun w => fkBoundarySliceWeight (orderedAnnulusRectSrc S) (orderedAnnulusRectDst D)
          (orderedAnnulusRectStrength N H M K g J) (w,b))
        (fun w => A (w ∘ orderedRectTranslateMeshBonds M hx hy)) := by
  refine @orderedFKExteriorSlice_embedded_ge
    (OrderedAnnulusRectEdge n h M) (OrderedAnnulusRectVertex n h M)
    (OrderedAnnulusRectEdge N H M) (OrderedAnnulusRectVertex N H M) G
    inferInstance inferInstance inferInstance inferInstance inferInstance (orderedRectTranslateMeshSites M hx hy) (orderedRectTranslateMeshBonds M hx hy)
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (orderedAnnulusRectSrc S) (orderedAnnulusRectDst D) (graphFKCoupling M (fun _ => K) g)
    (orderedAnnulusRectStrength N H M K g J) ?_ ?_ ?_ b hb A hA
  · rintro (f|f)
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) f
    · exact hJ f
  · intro i
    exact Or.inl (orderedRectTranslateMesh_incidence M hx hy i)
  · intro i
    exact orderedAnnulusRect_translate_strength hx hy K g i

/-- For a horizontal side whose reference box fits the inset strip,
one repeated-seam connection per block gives the exact product
rate on the literal graph. The exterior may create arbitrary wiring,
but no external path is used for a successful chain. -/
theorem orderedAnnulusRect_straight_chain {n h N H M : ℕ}
    {G : Type*} [Fintype G]
    (x₀ y₀ step blocks : ℕ) (hx : x₀+blocks*step+n ≤ N) (hy : y₀+h ≤ H)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1)) (hStep : x₂.val = x₁.val+step)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (extS extD : G → OrderedAnnulusRectVertex N H M)
    (extJ : G → ℝ) (hJ : ∀ e, 0 ≤ extJ e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc extS) (orderedAnnulusRectDst extD)
      (orderedAnnulusRectStrength N H M K g extJ)) b)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hRef : ρ ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun w => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        w ((x₁,y),0) ((x₂,y),0))) :
    ρ^blocks ≤ orderedFKWeightedEvent
      (fun w => fkBoundarySliceWeight (orderedAnnulusRectSrc extS) (orderedAnnulusRectDst extD)
        (orderedAnnulusRectStrength N H M K g extJ) (w,b))
      (fun w => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
        (orderedAnnulusSeamAnchor N H M (x₀+x₁.val) (y₀+y.val) step 0)
        (orderedAnnulusSeamAnchor N H M (x₀+x₁.val) (y₀+y.val) step blocks)) := by

  let F := OrderedAnnulusRectEdge N H M
  let α := OrderedAnnulusRectVertex N H M
  let e := OrderedAnnulusRectEdge n h M
  let β := OrderedAnnulusRectVertex n h M
  let src := graphFKSrc (M:=M) (@orderedRectBondSrc n h)
  let dst := graphFKDst (M:=M) (@orderedRectBondDst n h)
  let S := orderedAnnulusRectSrc extS
  let D := orderedAnnulusRectDst extD
  let J := orderedAnnulusRectStrength N H M K g extJ
  let j : e → ℝ := graphFKCoupling M (fun _ => K) g
  let W := fun w => fkBoundarySliceWeight S D J (w,b)
  let Ref (z : e → Bool) := fkIntrinsicConnected src dst z ((x₁,y),0) ((x₂,y),0)
  let path := orderedAnnulusSeamAnchor N H M (x₀+x₁.val) (y₀+y.val) step
  have hAll (f : F ⊕ G) : 0 ≤ J f := by
    rcases f with f|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) f
    · exact hJ f
  have hFit (i) (hi : i < blocks) : x₀+i*step+n ≤ N := by
    have hm := Nat.mul_le_mul_right step hi.le
    omega
  let ev (i) (hi : i < blocks) : β ↪ α := orderedRectTranslateMeshSites M (hFit i hi) hy
  let ee (i) (hi : i < blocks) : e ↪ F := orderedRectTranslateMeshBonds M (hFit i hi) hy
  let A (i) (w : F → Bool) :=
    if hi : i < blocks then Ref (w ∘ ee i hi) else False
  have hAnchor₁ (i : ℕ) (hi : i < blocks) : ev i hi ((x₁,y),0) = path i := by
    refine Prod.ext ?_ (by rfl)
    refine Prod.ext ?_ ?_ <;> apply Fin.ext
    · have hi' : x₀+x₁.val+i*step ≤ N := by
        have hN := hFit i hi
        have h1 := x₁.isLt
        omega
      have hv := (orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ hi' (by have := y.isLt; omega)).1
      change x₀+i*step+x₁.val = (path i).1.1.val
      rw [show (path i).1.1.val = x₀+x₁.val+i*step from hv]
      omega
    · have hy' : y₀+y.val ≤ H := by have := y.isLt; omega
      change y₀+y.val = (path i).1.2.val
      exact ((orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ (by
        have hN := hFit i hi
        have := x₁.isLt
        omega) hy').2).symm
  have hAnchor₂ (i : ℕ) (hi : i < blocks) : ev i hi ((x₂,y),0) = path (i+1) := by
    refine Prod.ext ?_ (by rfl)
    refine Prod.ext ?_ ?_ <;> apply Fin.ext
    · have hi' : x₀+x₁.val+(i+1)*step ≤ N := by
        have hN := hFit i hi
        have h2 := x₂.isLt
        rw [Nat.add_mul,one_mul]
        omega
      have hv := (orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ hi' (by have := y.isLt; omega)).1
      change x₀+i*step+x₂.val = (path (i+1)).1.1.val
      rw [show (path (i+1)).1.1.val = x₀+x₁.val+(i+1)*step from hv,Nat.add_mul,one_mul]
      omega
    · have hy' : y₀+y.val ≤ H := by have := y.isLt; omega
      change y₀+y.val = (path (i+1)).1.2.val
      refine ((orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ ?_ hy').2).symm
      have hN := hFit i hi
      have h2 := x₂.isLt
      rw [Nat.add_mul,one_mul]
      omega
  have hA : ∀ i < blocks, ∀ ⦃v w⦄, v ≤ w → A i v → A i w := by
    intro i hi v w hv h0
    have h0' : Ref (v ∘ ee i hi) := by simpa [A,hi] using h0
    have h1' : Ref (w ∘ ee i hi) :=
      fkIntrinsicConnected_mono (fun z => hv (ee i hi z)) h0'
    simpa [A,hi] using h1'
  have hP (i) (hi : i < blocks) (w : F → Bool) (hw : A i w) :
      fkIntrinsicConnected (S ∘ Sum.inl) (D ∘ Sum.inl) w (path i) (path (i+1)) := by
    have h0 : Ref (w ∘ ee i hi) := by simpa [A,hi] using hw
    have h1 := orderedIntrinsicConnected_map_forward (ev i hi) (ee i hi)
      src dst (S ∘ Sum.inl) (D ∘ Sum.inl) _ w
      (orderedRectTranslateMesh_incidence M (hFit i hi) hy)
      (fun _ ho => ho) h0
    rw [hAnchor₁ i hi,hAnchor₂ i hi] at h1
    exact h1
  have hRate (i) (hi : i < blocks) : ρ ≤ orderedFKWeightedEvent W (A i) := by
    have hRefMono : ∀ ⦃a b : e → Bool⦄, a ≤ b → Ref a → Ref b := by
      intro a b hab h0
      exact fkIntrinsicConnected_mono hab h0
    have he := orderedAnnulusRect_translated_rate (hFit i hi) hy K g hK hg
      extS extD extJ hJ b hb Ref hRefMono
    have hEq : A i = (fun w => Ref (w ∘ ee i hi)) := by
      funext w
      simp [A,hi]
    rw [hEq]
    exact hRef.trans he
  have h := @orderedFKExteriorSlice_pathChain_ge F α G inferInstance inferInstance inferInstance S D J hAll b hb blocks path A
    hA hP (fun _ => ρ) (fun _ _ => hρ) hRate
  simpa [Finset.prod_const,Finset.card_range,S,D,J,path,orderedAnnulusRectSrc,
    orderedAnnulusRectDst,Function.comp_def] using h

end TFIMCKG
