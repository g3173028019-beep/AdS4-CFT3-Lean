import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellOnShell
/-!
# First radial derivative of the complete regular metric readout

Differentiation of the six regular EF fields is separated from
the curvature contractions. The coefficients are exact rational
RN functions with H≠0; there is no division by f. Thus these
formulas can be used for actual radial C² profiles and at the
horizon, where f vanishes.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def factorD (b:Background):ℂ:=8*b.x/b.q^2

def phiAux (b:Background) (j:EFInvariantJet):ℂ:=
  b.Hd/b.H*j.φ+4*j.v/b.H+j.φd

def phiAuxD (b:Background) (j:EFInvariantJet):ℂ:=
  (b.Hdd/b.H-b.Hd^2/b.H^2)*j.φ+b.Hd/b.H*j.φd+
  4*j.vd/b.H-4*j.v*b.Hd/b.H^2+j.φdd

def vvPhiDCoef (b:Background) (k:ℂ):ℂ:=
  2*efFrequency b k*b.x/b.K-2*b.f*radialFactor b/b.H

def vvPhiCoef (b:Background) (k:ℂ):ℂ:=
  2*efFrequency b k/b.K+b.x*(1+(b.K+4*b.a*b.x^2)/b.H)-
    2*b.f*radialFactor b*b.Hd/b.H^2

def vvVCoef (b:Background):ℂ:= -4*b.x^2/b.H-8*b.f*radialFactor b/b.H^2

def vvVDCoef (b:Background):ℂ:=8*b.f*b.x/(b.H*b.K)

def vvPhiDCoefD (b:Background) (k:ℂ):ℂ:=
  2*efFrequency b k/b.K-2*(b.fp*radialFactor b+b.f*factorD b)/b.H+
    2*b.f*radialFactor b*b.Hd/b.H^2

def vvPhiCoefD (b:Background):ℂ:=
  1+(b.K+4*b.a*b.x^2)/b.H+
    b.x*(8*b.a*b.x/b.H-(b.K+4*b.a*b.x^2)*b.Hd/b.H^2)-
    2*((b.fp*radialFactor b+b.f*factorD b)*b.Hd+b.f*radialFactor b*b.Hdd)/b.H^2+
    4*b.f*radialFactor b*b.Hd^2/b.H^3

def vvVCoefD (b:Background):ℂ:=
  -8*b.x/b.H+4*b.x^2*b.Hd/b.H^2-
    8*(b.fp*radialFactor b+b.f*factorD b)/b.H^2+
    16*b.f*radialFactor b*b.Hd/b.H^3

def vvVDCoefD (b:Background):ℂ:=
  8*(b.fp*b.x+b.f)/(b.H*b.K)-8*b.f*b.x*b.Hd/(b.H^2*b.K)

def efVVPartD (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ):ℂ:=
  vvPhiDCoefD b k*j.φd+vvPhiDCoef b k*j.φdd+
  vvPhiCoefD b*j.φ+vvPhiCoef b k*j.φd+
  vvVCoefD b*j.v+vvVCoef b*j.vd+
  vvVDCoefD b*j.vd+vvVDCoef b*vdd

def efUUD (b:Background) (j:EFInvariantJet) (φddd vdd:ℂ):ℂ:=
  2/b.K*j.φdd+2*b.x/b.K*φddd+
  (-4*factorD b/b.H+4*radialFactor b*b.Hd/b.H^2)*j.φd+
  (4/b.K-4*radialFactor b/b.H)*j.φdd-
  (16/(b.H*b.q^2)-16*b.x*b.Hd/(b.H^2*b.q^2))*j.φ-
  16*b.x/(b.H*b.q^2)*j.φd+
  (16/(b.H*b.K)-16*b.x*b.Hd/(b.H^2*b.K))*j.vd+
  16*b.x/(b.H*b.K)*vdd

def efVUD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd:ℂ):ℂ:=
  efVVPartD b k j vdd/2+(b.fp*efUU b j+b.f*efUUD b j φddd vdd)/2-
    b.x*phiAux b j-b.x^2/2*phiAuxD b j

def efVVD (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd:ℂ):ℂ:=
  -(2*b.x*(b.fp/2+efFrequency b k)+b.x^2*b.fpp/2)*j.φ-
    b.x^2*(b.fp/2+efFrequency b k)*j.φd+
    b.fp*efVVPart b k j+b.f*efVVPartD b k j vdd

def efVZD (b:Background) (k:ℂ) (j:EFInvariantJet):ℂ:=
  k*(b.fp*b.x+b.f)/b.K*phiAux b j+
  b.f*k*b.x/b.K*phiAuxD b j-
  (b.w/b.q+k*b.x)*j.φ-(b.w*b.x/b.q+k*b.x^2/2)*j.φd

def efReadoutD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd:ℂ):EFComponents:=
  ⟨efVVD b k j vdd,efVUD b k j φddd vdd,efUUD b j φddd vdd,efVZD b k j,
    efGaugeVD b k j vdd,-vdd/b.K⟩

/-- The splitting into four coefficients agrees exactly with
the already established gauge-invariant EF metric formula. -/
lemma vvPart_split (b:Background) (k:ℂ) (j:EFInvariantJet):
    efVVPart b k j=vvPhiDCoef b k*j.φd+vvPhiCoef b k*j.φ+
      vvVCoef b*j.v+vvVDCoef b*j.vd:=rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
