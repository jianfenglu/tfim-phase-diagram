module
public import TFIMCKG.OrderedFiniteContourPeierls
public import TFIMCKG.OrderedTrotterLimit
public import TFIMCKG.OrderedMeasuredBandGraph

/-! Transfer the *joint* one-step contour estimate from the actual
finite Trotter wave to the actual Born conditional law. Keeping
the normalizer on both sides avoids conditional weak convergence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

def orderedFiniteWaveEventMass (L : ℕ) (b : Boundary) (K g : ℝ) (M : ℕ)
    (P : SpinConfig (Site L)→Prop) : ℝ :=
  fkJointSpinAverage (fkTrotterSrc (M:=M) (b:=b)) fkTrotterDst (fkTrotterCoupling K g)
    (fun s : FKTrotterVertex L M→Bool => if P (fkTrotterSeam s) then 1 else 0)

def orderedPhysicalBornWeight (L : ℕ) (b : Boundary) (K g : ℝ) (z : SpinConfig (Site L)) : ℝ :=
  orderedGibbsMass _ (hamiltonian_isHermitian L b K g) z

theorem orderedFiniteWaveEventMass_tendsto (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (P : SpinConfig (Site L)→Prop) :
    Tendsto (fun M : ℕ => orderedFiniteWaveEventMass L b K g M P) atTop
      (𝓝 (orderedMeasuredEventMass (orderedPhysicalBornWeight L b K g) P)) := by
  have h := fkTrotterSeamExpectation_tendsto L b K g hg (fun s => if P s then 1 else 0)
  have he : (∑ z, (if P z then (1:ℝ) else 0) *
      orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) z) =
        orderedMeasuredEventMass (orderedPhysicalBornWeight L b K g) P := by
    unfold orderedMeasuredEventMass orderedPhysicalBornWeight
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : P s <;> simp [hs]
  rw [← he]
  exact h

theorem orderedBorn_cond_from_wave_joint (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (A F : SpinConfig (Site L)→Prop) (δ : ℝ)
    (hWave : ∀ᶠ M : ℕ in atTop, orderedFiniteWaveEventMass L b K g M (fun s => F s ∧ A s) ≤
      δ * orderedFiniteWaveEventMass L b K g M A)
    (hA : 0<orderedMeasuredEventMass (orderedPhysicalBornWeight L b K g) A) :
    orderedMeasuredCondMass (orderedPhysicalBornWeight L b K g) A F≤δ := by
  have hF := orderedFiniteWaveEventMass_tendsto L b K g hg (fun s => F s ∧ A s)
  have hC := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).mul
    (orderedFiniteWaveEventMass_tendsto L b K g hg A)
  exact (div_le_iff₀ hA).mpr (le_of_tendsto_of_tendsto hF hC hWave)

theorem orderedBornBandBadMass_eq_event (L : ℕ) (b : Boundary) (K g : ℝ)
    (Good : Set (SpinConfig (Site L))) :
    orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g) Good=
      orderedMeasuredEventMass (orderedPhysicalBornWeight L b K g) (fun z => z∉Good) := by
  unfold orderedGibbsBadMass orderedMeasuredEventMass orderedPhysicalBornWeight
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z∈Good <;> simp [h]

theorem orderedBorn_band_contours_from_finite_wave {E : Type*}
    (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0<g)
    (Good : Set (SpinConfig (Site L))) (Closed : E→SpinConfig (Site L)→Prop)
    (N Klen M H : ℕ) (q : ℝ) (hq : 0≤q) (h3 : 3*q<1)
    (F : ℕ→Finset (Finset E)) (Conf : E→Finset E)
    (hCover : ∀ ω,ω∉Good→∃ k∈Finset.Ico N Klen,∃ C∈F k,∀ e∈C,Closed e ω)
    (hF : ∀ k∈Finset.Ico N Klen,(F k).card≤M*3^k)
    (hSize : ∀ k∈Finset.Ico N Klen,∀ C∈F k,k≤C.card)
    (hSelf : ∀ e,e∈Conf e) (hSym : ∀ e f,e∈Conf f↔f∈Conf e) (hCard : ∀ e,(Conf e).card≤H)
    (hWave : ∀ e (T : Finset E), e∉T → (∀ f∈T,f∉Conf e) →
      ∀ᶠ τ : ℕ in atTop,
        orderedFiniteWaveEventMass L b K g τ (fun z => Closed e z ∧ ∀ f∈T,Closed f z) ≤
          q^H*orderedFiniteWaveEventMass L b K g τ (fun z => ∀ f∈T,Closed f z)) :
    orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g) Good≤(M:ℝ)*(3*q)^N/(1-3*q) := by
  let w := orderedPhysicalBornWeight L b K g
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  have hw (s : SpinConfig (Site L)) : 0≤w s := orderedGibbsMass_nonneg hQ s
  have hw₁ : (∑ s,w s)≤1 := (orderedGibbsMass_sum hQ).le
  have hq₁ : q≤1 := by linarith
  rw [orderedBornBandBadMass_eq_event]
  apply orderedMeasured_no_cross_contour_sum w hw Closed N Klen M q hq h3 F _ hCover hF hSize
  apply orderedMeasured_closed_contour_cond_cost w hw hw₁ Closed Conf H q hq hq₁ hSelf hSym hCard
  intro e T hT hSep hA
  exact orderedBorn_cond_from_wave_joint L b K g hg _ _ _ (hWave e T hT hSep) hA

end TFIMCKG
