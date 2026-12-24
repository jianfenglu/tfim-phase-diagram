module

public import TFIMCKG.NewResults.Lane.Base
public import TFIMCKG.NewResults.Annulus.Hard

/-!
# Translated coordinates of an arm

Appendix J.8.4, p. 137, L5341. Measure each coordinate from a freely chosen
origin on the square torus. Swapping the axes exchanges the two directions.
-/

@[expose] public section
namespace TFIMCKG.Lane

variable {L : ℕ} [NeZero L]

/-- Longitudinal coordinate in a translated chart. -/
def axis (o : CylinderVertex L L) (i : Bool) (v : CylinderVertex L L) : ℕ :=
  if i then (v.2 - o.2).val else (v.1 - o.1).val

end TFIMCKG.Lane
