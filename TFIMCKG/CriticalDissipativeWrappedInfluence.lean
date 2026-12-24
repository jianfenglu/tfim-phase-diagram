module
public import TFIMCKG.CriticalDissipativePhysicalShells

/-! The generic heat wrapper is definally the Banach-algebra exponential
while avoiding expensive reconstruction of the physical norm instances. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory NormedSpace
open scoped Classical Topology BigOperators Interval
variable {E α ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem criticalDissipativeInfluence_wrapped
    {V : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (D : CriticalDissipativeEnd E) (M R : ι→CriticalDissipativeEnd E)
    (Δ : α→CriticalDissipativeEnd E) (target : α→ι)
    (X : ι→Finset V) (hX : ∀ i,(X i).Nonempty)
    (r : V→ℝ) (μ κ : ℝ) (hμ : 0≤μ) (hκ : 0≤κ)
    (d : α→ℝ)
    (hD : ∀ j x,x∈X (target j) → ∀y∈X (target j),r x-r y≤d j)
    (hRows : ∀x,∑ j,(if x∈X (target j) then
      (2*‖Δ j‖)*((X (target j)).card:ℝ)*Real.exp (μ*d j) else 0)≤κ)
    (B : E) (Y : Finset V) (hr : ∀x∈Y,r x=0)
    (hInit : ∀ i,Disjoint (X i) Y → M i B=0) (hM : ∀i,‖M i‖≤2)
    (hComm : ∀i,Commute (M i) (R i))
    (hContract : ∀i (t : ℝ),0≤t → ‖criticalDissipativeEndExp (t • R i)‖≤1)
    (hSplit : ∀i,D-R i=∑ j∈(Finset.univ.filter fun j=>¬Disjoint (X i) (X (target j))),Δ j)
    (hFactor : ∀j,Δ j*M (target j)=Δ j)
    (i : ι) (t : ℝ) (ht : 0≤t) :
    ‖M i (criticalDissipativeEndExp (t • D) B)‖≤(2*‖B‖)*criticalDissipativeWeight r μ (X i)*Real.exp (κ*t) :=
  criticalDissipativeInfluence_of_contractive_complements
    D M R Δ target X hX r μ κ hμ hκ d hD hRows B Y hr hInit hM hComm hContract hSplit hFactor i t ht

end TFIMCKG
