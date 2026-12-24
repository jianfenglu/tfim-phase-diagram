module
public import TFIMCKG.CriticalOuterBonds
public import TFIMCKG.CriticalGhostIsometry

/-! The exterior ghost mean used in the shell estimate is the actual
larger free-square spin mean with the chosen exterior fields. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

instance {r R : ℕ} (h : r < R) : Fintype (criticalExteriorBond h) :=
  by unfold criticalExteriorBond; exact Fintype.ofFinite _

instance {r R : ℕ} (h : r < R) : Fintype (criticalSquareBoxComplement h) :=
  by unfold criticalSquareBoxComplement; exact Fintype.ofFinite _

theorem criticalCentered_outer_pinnedMean {r R : ℕ} (h : r < R)
    {H : Type*} [Fintype H] (fieldSite : H → criticalSquareBoxComplement h)
    (B : H → ℝ) (K g : ℝ) (hg : 0 < g)
    (x : Site (2*r+1) ⊕ criticalSquareBoxComplement h) :
    ghostPinnedQuantumMean
      (fkSplitBoundarySrc (spinSpatialSrc (b := .free)) criticalExteriorSrc (criticalExitInner r))
      (fkSplitBoundaryDst (spinSpatialDst (b := .free)) criticalExteriorDst (criticalExitExterior h))
      (Sum.inr ∘ fieldSite)
      (Sum.elim (Sum.elim (fun _ => K) (fun _ => K)) (fun _ => K)) B g x =
    ghostPinnedQuantumMean (spinSpatialSrc (b := .free)) spinSpatialDst
      (Subtype.val ∘ fieldSite) (fun _ => K) B g (criticalSplitSiteEquiv h x) := by
  apply ghostPinnedQuantumMean_iso (criticalSplitSiteEquiv h) (criticalSplitBondEquiv h)
       _ _ _ _ (Sum.inr ∘ fieldSite) _ _ B g hg
  · rintro ((e|e)|e) <;> rfl
  · exact criticalSplitBond_incidence h

def criticalExteriorPlusSite {r R : ℕ} (h : r < R)
    (e : CriticalSquareExit R) : criticalSquareBoxComplement h :=
  ⟨criticalExitInner R e, by
    intro hIn
    have hRange := (criticalCenteredEmbedding_range_iff h _).mp hIn
    have hBoundary := criticalExitInner_on_boundary R e
    simp only [criticalBoxBoundary] at hBoundary
    omega⟩

/-- Physical finite free square with exterior neighbors pinned plus. A corner
has two equal contributions, one for each distinct outward bond. -/
def criticalPlusSquareMean (R : ℕ) (K g : ℝ) (x : Site (2*R+1)) : ℝ :=
  ghostPinnedQuantumMean (spinSpatialSrc (b := .free)) spinSpatialDst
    (criticalExitInner R) (fun _ => K) (fun _ => K) g x

theorem criticalCentered_outer_plusMean {r R : ℕ} (h : r < R)
    (K g : ℝ) (hg : 0 < g) (x : Site (2*r+1) ⊕ criticalSquareBoxComplement h) :
    ghostPinnedQuantumMean
      (fkSplitBoundarySrc (spinSpatialSrc (b := .free)) criticalExteriorSrc (criticalExitInner r))
      (fkSplitBoundaryDst (spinSpatialDst (b := .free)) criticalExteriorDst (criticalExitExterior h))
      (Sum.inr ∘ criticalExteriorPlusSite h)
      (Sum.elim (Sum.elim (fun _ => K) (fun _ => K)) (fun _ => K)) (fun _ => K) g x =
      criticalPlusSquareMean R K g (criticalSplitSiteEquiv h x) :=
  criticalCentered_outer_pinnedMean h _ _ K g hg x

def criticalSquareDSS (r : ℕ) (K g : ℝ) : Prop :=
  ∀ (M : ℕ) (v : GraphFKVertex (Site (2*r+1)) M) (t : ℝ)
    (F : GraphFKVertex (Site (2*r+1)) M → ℝ), 0 ≤ t →
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=.free))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F + fkSingleSiteField v t) (criticalBoxCenter r,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=.free))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (F - fkSingleSiteField v t) (criticalBoxCenter r,0) ≤
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=.free))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v t) (criticalBoxCenter r,0) -
      fkSpinFieldMean (graphFKSrc (spinSpatialSrc (b:=.free))) (graphFKDst spinSpatialDst)
        (graphFKCoupling M (fun _ => K) g) (fkSingleSiteField v (-t)) (criticalBoxCenter r,0)

def criticalExteriorRadius (r n : ℕ) : ℕ := r + 1 + n

theorem criticalExteriorRadius_gt (r n : ℕ) : r < criticalExteriorRadius r n := by
  unfold criticalExteriorRadius
  omega

def criticalOuterMarked {r R : ℕ} (h : r < R) : Option (CriticalSquareExit r) → Site (2*R+1) :=
  fun i => i.elim (criticalCenteredEmbedding h (criticalBoxCenter r)) (criticalExitOuter h)

/-- Only cited finite signed-field comparison and the ordinary ordered
plus-square thermodynamic limit remain as statistical-mechanics inputs. -/
theorem criticalSquareExit_of_actual_plusLimit (r : ℕ) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hDSS : criticalSquareDSS r K g)
    (m : ℝ) (hm : 0 < m)
    (hlim : ∀ i : Option (CriticalSquareExit r), Tendsto (fun n =>
      criticalPlusSquareMean (criticalExteriorRadius r n) K g
        (criticalOuterMarked (criticalExteriorRadius_gt r n) i))
      atTop (𝓝 m)) :
    1 ≤ K * Real.exp (2*g) * ∑ i : CriticalSquareExit r,
      criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) := by
  let R := criticalExteriorRadius r
  let h := criticalExteriorRadius_gt r
  refine criticalQuantumShell_of_outerLimits (2*r+1) .free K g hK hg (criticalBoxCenter r)
    (criticalExitInner r) (fun n => criticalSquareBoxComplement (h n))
    (fun n => criticalExteriorBond (h n)) (fun n => CriticalSquareExit (R n))
    (fun _ => criticalExteriorSrc) (fun _ => criticalExteriorDst)
    (fun n => criticalExitExterior (h n)) (fun n => criticalExteriorPlusSite (h n))
    (fun _ _ => K) (fun _ _ => K) (fun _ _ => hK) (fun _ _ => hK) hDSS m hm ?_
  intro q
  refine (hlim q).congr (fun n => ?_)
  rw [criticalCentered_outer_plusMean (h n) K g hg]
  cases q <;> rfl

/-- From the two named equilibrium inputs on actual plus squares,
derive the static input for the critical endpoint rates. -/
theorem criticalFreeShell_of_actual_plusLimit (K g : ℝ)
    (hK : 0 < K) (hg : 0 < g)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 K)) (hk₀ : ∀ j, 0 ≤ k j)
    (hDSS : ∀ r j, criticalSquareDSS r (k j) g)
    (m : ℕ → ℝ) (hm : ∀ j, 0 < m j)
    (hlim : ∀ r j (i : Option (CriticalSquareExit r)), Tendsto (fun n =>
      criticalPlusSquareMean (criticalExteriorRadius r n) (k j) g
        (criticalOuterMarked (criticalExteriorRadius_gt r n) i))
      atTop (𝓝 (m j))) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  refine criticalFreeShell_of_ordered_exit_sums K g hK k hk (fun r _ => ?_)
  exact Filter.Eventually.of_forall fun j =>
    criticalSquareExit_of_actual_plusLimit r (k j) g (hk₀ j) hg
      (hDSS r j) (m j) (hm j) (hlim r j)

end TFIMCKG
