import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalC2
/-!
# True EF Maxwell displacement in the regular six-component gauge

Maxwell's densitized contravariant field is conformally invariant
in four bulk dimensions. For the regular EF metric, the barred
background determinant is -1. Its first volume variation is
one half of tr(G⁻¹ h); the inverse variation is -G⁻¹ h G⁻¹.
The definitions below use both terms, as well as the entire
linearized exterior derivative of the physical gauge potential.
No inverse blackening factor occurs in this calculation.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def barredEFInverse (f:ℂ) (i j:Fin 4):ℂ:=
  if (i=0∧j=1)∨(i=1∧j=0) then -1 else
  if i=1∧j=1 then f else
  if i=j∧(i=2∨i=3) then 1 else 0

def efMatMul (X Y:Fin 4→Fin 4→ℂ) (i j:Fin 4):ℂ:=
  ∑l:Fin 4,X i l*Y l j

def efMetricPert (e:EFComponents) (i j:Fin 4):ℂ:=
  invariantMetricMatrix e i j

def efInversePert (f:ℂ) (e:EFComponents) (i j:Fin 4):ℂ:=
  -efMatMul (efMatMul (barredEFInverse f) (efMetricPert e)) (barredEFInverse f) i j

def efVolumePert (f:ℂ) (e:EFComponents):ℂ:=
  (∑i:Fin 4,efMatMul (barredEFInverse f) (efMetricPert e) i i)/2

lemma efVolumePert_eq (f:ℂ) (e:EFComponents):
    efVolumePert f e= -e.vu+f*e.uu/2:=by
  simp [efVolumePert,efMatMul,barredEFInverse,efMetricPert,invariantMetricMatrix,
    Fin.sum_univ_four]
  ring

/-- EF background barred inverse is exact, also at f=0. -/
lemma barredEF_inverse (b:Background) (i j:Fin 4):
    efMatMul (barEF b) (barredEFInverse b.f) i j=(if i=j then 1 else 0):=by
  fin_cases i <;> fin_cases j <;>
    simp [efMatMul,barredEFInverse,barEF,Fin.sum_univ_four]

/-- F_vu=a in the scaled physical Maxwell convention. -/
def efFieldBackground (a:ℂ) (i j:Fin 4):ℂ:=
  if i=0∧j=1 then a else if i=1∧j=0 then -a else 0

def efGaugePartialJet (s k:ℂ) (e d:EFComponents) (i j:Fin 4):ℂ:=
  if i=0 then s*invariantMaxwellVector e j else
  if i=1 then invariantMaxwellVector d j else
  if i=2 then k*invariantMaxwellVector e j else 0

def efFieldPert (s k:ℂ) (e d:EFComponents) (i j:Fin 4):ℂ:=
  efGaugePartialJet s k e d i j-efGaugePartialJet s k e d j i

/-- Variation of √(-g) F^{ij}, computed with the exact EF inverse
and density variation. Scaling the original potential by μ has
no effect on the vanishing of its linearized Maxwell equations. -/
def efDensityPert (a f s k:ℂ) (e d:EFComponents) (i j:Fin 4):ℂ:=
  let W:=barredEFInverse f
  let D:=efInversePert f e
  let F:=efFieldBackground a
  efMatMul (efMatMul W (efFieldPert s k e d)) W i j+
  efMatMul (efMatMul D F) W i j+
  efMatMul (efMatMul W F) D i j+
  efVolumePert f e*efMatMul (efMatMul W F) W i j

def efDensVU (a f s:ℂ) (e d:EFComponents):ℂ:=
  d.gaugeV-s*e.gaugeU-a*e.vu+a*f*e.uu/2
def efDensVZ (k:ℂ) (e:EFComponents):ℂ:=k*e.gaugeU
def efDensUZ (a f k:ℂ) (e:EFComponents):ℂ:=
  -a*e.vz+k*e.gaugeV-k*f*e.gaugeU

def efDensityMatrix (p q r:ℂ) (i j:Fin 4):ℂ:=
  if i=0∧j=1 then p else if i=1∧j=0 then -p else
  if i=0∧j=2 then q else if i=2∧j=0 then -q else
  if i=1∧j=2 then r else if i=2∧j=1 then -r else 0

theorem ef_density_components (a f s k:ℂ) (e d:EFComponents) (i j:Fin 4):
    efDensityPert a f s k e d i j=
      efDensityMatrix (efDensVU a f s e d) (efDensVZ k e) (efDensUZ a f k e) i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [efDensityPert,efMatMul,efInversePert,efVolumePert_eq,barredEFInverse,
      efMetricPert,invariantMetricMatrix,efGaugePartialJet,invariantMaxwellVector,
      efFieldPert,efFieldBackground,efDensityMatrix,efDensVU,efDensVZ,efDensUZ,
      Fin.sum_univ_four] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
