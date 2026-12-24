module
public import TFIMCKG.OrderedInsetConcretePeierls

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def OrderedInsetWaveBarrierData (L : ℕ) (b : Boundary) (K g : ℝ)
    (B w o : ℕ) (q : ℝ) (D : ℕ) : Prop :=
  ∃ Conf : Sym2 (OrderedMeasuredBoard (4*w))→Finset (Sym2 (OrderedMeasuredBoard (4*w))),
    (∀ e,e∈Conf e) ∧
    (∀ e f,e∈Conf f↔f∈Conf e) ∧
    (∀ e,(Conf e).card≤D) ∧
    ∀ axis j,OrderedInsetBandSeparatedWave L b K g B w o q D Conf axis j

end TFIMCKG
