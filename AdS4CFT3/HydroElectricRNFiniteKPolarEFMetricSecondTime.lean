import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSecondLong
/-!
# Second derivative of the regular EF time-time metric field

The time components of the full Einstein equations contain
the second derivative of h_vv. The rational coefficient
second derivatives below are finite at the future horizon and
make the exact off-shell differentiated invariant equations
visible without dividing by f.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def backgroundFppD (b:Background):ℂ:= -2*b.Hd+8*b.a*b.x
def factorDD (b:Background):ℂ:=8/b.q^2
def fR (b:Background):ℂ:=b.f*radialFactor b
def fRD (b:Background):ℂ:=b.fp*radialFactor b+b.f*factorD b
def fRDD (b:Background):ℂ:=b.fpp*radialFactor b+2*b.fp*factorD b+b.f*factorDD b

/-- Second derivative of a numerator divided by H. -/
def quotientHDD (b:Background) (N Nd Ndd:ℂ):ℂ:=
  Ndd/b.H-2*Nd*b.Hd/b.H^2-N*b.Hdd/b.H^2+2*N*b.Hd^2/b.H^3

/-- Second derivative of a numerator divided by H². -/
def quotientH2DD (b:Background) (N Nd Ndd:ℂ):ℂ:=
  Ndd/b.H^2-4*Nd*b.Hd/b.H^3-2*N*b.Hdd/b.H^3+6*N*b.Hd^2/b.H^4

def vvPhiDCoefDD (b:Background):ℂ:= -2*quotientHDD b (fR b) (fRD b) (fRDD b)

def vvPhiCoefDD (b:Background):ℂ:=
  let M:=b.K+4*b.a*b.x^2
  let Md:=8*b.a*b.x
  2*(Md/b.H-M*b.Hd/b.H^2)+b.x*quotientHDD b M Md (8*b.a)-
    2*quotientH2DD b ((fR b)*b.Hd) ((fRD b)*b.Hd+(fR b)*b.Hdd)
      ((fRDD b)*b.Hd+2*(fRD b)*b.Hdd)

def vvVCoefDD (b:Background):ℂ:=
  -4*quotientHDD b (b.x^2) (2*b.x) 2-
    8*quotientH2DD b (fR b) (fRD b) (fRDD b)

def vvVDCoefDD (b:Background):ℂ:=
  8/b.K*quotientHDD b (b.f*b.x) (b.fp*b.x+b.f) (b.fpp*b.x+2*b.fp)

def efVVPartDD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd vddd:ℂ):ℂ:=
  vvPhiDCoefDD b*j.φd+2*vvPhiDCoefD b k*j.φdd+vvPhiDCoef b k*φddd+
  vvPhiCoefDD b*j.φ+2*vvPhiCoefD b*j.φd+vvPhiCoef b k*j.φdd+
  vvVCoefDD b*j.v+2*vvVCoefD b*j.vd+vvVCoef b*vdd+
  vvVDCoefDD b*j.vd+2*vvVDCoefD b*vdd+vvVDCoef b*vddd

def efVVDD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd vddd:ℂ):ℂ:=
  -(2*(b.fp/2+efFrequency b k)+2*b.x*b.fpp+b.x^2*backgroundFppD b/2)*j.φ-
  2*(2*b.x*(b.fp/2+efFrequency b k)+b.x^2*b.fpp/2)*j.φd-
  b.x^2*(b.fp/2+efFrequency b k)*j.φdd+
  b.fpp*efVVPart b k j+2*b.fp*efVVPartD b k j vdd+
  b.f*efVVPartDD b k j φddd vdd vddd

def efTimeLongSecond (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd vdd vddd:ℂ)
    (dd:EFComponents):EFComponents:=
  {dd with vv:=efVVDD b k j φddd vdd vddd,vz:=efVZDD b k j φddd vdd}

def invariantAlphaD (b:Background):ℂ:=8*b.a*(b.fp/b.H-b.f*b.Hd/b.H^2)
def invariantBetaD (b:Background):ℂ:=
  -(b.K+b.fpp)/b.H+(b.K*b.x+b.fp)*b.Hd/b.H^2+
    2*(b.fp*b.Hd+b.f*b.Hdd)/b.H^2-4*b.f*b.Hd^2/b.H^3

def efPResidualD (b:Background) (k:ℂ) (j:EFInvariantJet) (φddd:ℂ):ℂ:=
  b.f*φddd+(2*b.fp-2*efFrequency b k)*j.φdd+b.fpp*j.φd-
  (b.α+b.Hd*b.β)*j.φd-
  (invariantAlphaD b+b.Hdd*b.β+b.Hd*invariantBetaD b)*j.φ-
  4*b.β*j.vd-4*invariantBetaD b*j.v

def efVResidualD (b:Background) (k:ℂ) (j:EFInvariantJet) (vdd vddd:ℂ):ℂ:=
  b.f*vddd+(2*b.fp-2*efFrequency b k)*vdd+b.fpp*j.vd-
  b.α*j.vd-invariantAlphaD b*j.v-
  b.a*((b.Hd*b.β+b.H*invariantBetaD b+b.fpp)*j.φ+
    (b.H*b.β+b.fp-2*efFrequency b k)*j.φd)-
  2*b.a*(b.fp*j.φd+b.f*j.φdd)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
