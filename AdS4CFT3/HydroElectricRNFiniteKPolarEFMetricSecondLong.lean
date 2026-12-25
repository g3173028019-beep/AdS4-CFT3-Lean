import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSlope
/-!
# Second derivative of the EF longitudinal shift

This derivative is the only second metric derivative entering
the direct off-diagonal radial and spatial Einstein rows.
It depends on the actual third metric invariant derivative
and the second electric invariant derivative, with no division
by the blackening factor.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def phiAuxDD (b:Background) (j:EFInvariantJet) (φddd vdd:ℂ):ℂ:=
  (-3*b.Hd*b.Hdd/b.H^2+2*b.Hd^3/b.H^3)*j.φ+
  2*(b.Hdd/b.H-b.Hd^2/b.H^2)*j.φd+b.Hd/b.H*j.φdd+
  4*vdd/b.H-8*j.vd*b.Hd/b.H^2-4*j.v*b.Hdd/b.H^2+
  8*j.v*b.Hd^2/b.H^3+φddd

def efVZDD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd:ℂ):ℂ:=
  k*(b.fpp*b.x+2*b.fp)/b.K*phiAux b j+
  2*k*(b.fp*b.x+b.f)/b.K*phiAuxD b j+
  b.f*k*b.x/b.K*phiAuxDD b j φddd vdd-
  k*j.φ-2*(b.w/b.q+k*b.x)*j.φd-
  (b.w*b.x/b.q+k*b.x^2/2)*j.φdd

/-- The spatial and mixed Einstein equations only use the
vz second derivative. The other five entries can be arbitrary
actual second-derivative values; this helper records precisely
which entry is relevant to those equations. -/
def efLongSecond (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd:ℂ)
    (dd:EFComponents):EFComponents:=
  {dd with vz:=efVZDD b k j φddd vdd}

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
