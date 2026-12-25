import AdS4CFT3.HydroElectricRNFiniteKPolarEFGaugeTrajectory
/-!
# Explicit linearized Lie derivative in the ingoing EF chart

Coordinates are ordered (v,u,z,y), with background metric
u^{-2}[-f dv²−2 dv du+dz²+dy²]. Mixed Schwarzschild perturbations
are first pulled back under t=v+depth and rephased. The scaled
metric perturbation changes by the actual coordinate formula for
L_ξ g, including the derivative of u^{-2}. The Maxwell change is
L_ξ A+dχ in the background EF gauge A=a(1-u)dv (scaled by μ).
The algebraic component formulas used in the preceding proof
are recovered from these full tensor formulas, including
vanishing spatial and radial-longitudinal components.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def barEF (b:Background) (i j:Fin 4):ℂ:=
  if i=0 ∧ j=0 then -b.f else
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1 else
  if i=j ∧ (i=2 ∨ i=3) then 1 else 0

def barEFD (b:Background) (i j:Fin 4):ℂ:=
  if i=0 ∧ j=0 then -b.fp else 0

/-- The Schwarzschild radial-gauge tensor pulled to EF by dt=dv+du/f.
The overall inverse optical phase factor is supplied separately. -/
def rawEFMetric (b:Background) (p:State) (i j:Fin 4):ℂ:=
  if i=0 ∧ j=0 then -b.f*p.T else
  if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -p.T else
  if i=1 ∧ j=1 then -p.T/b.f else
  if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then p.X else
  if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then p.X/b.f else
  if i=2 ∧ j=2 then p.S-p.Y else
  if i=3 ∧ j=3 then p.Y else 0

def gaugeVector (b:Background) (p:State) (k:ℂ) (i:Fin 4):ℂ:=
  if i=0 then shiftTime b p k else
  if i=1 then shiftRadial b p else
  if i=2 then shiftLong b p k else 0
def gaugeVectorRadialD (b:Background) (p:State) (k:ℂ) (i:Fin 4):ℂ:=
  if i=0 then shiftedTimeSlope b p k else
  if i=1 then shiftedRadialSlope b p k else
  if i=2 then shiftedLongSlope b p k else 0

def fourierPartial (b:Background) (p:State) (k:ℂ) (i j:Fin 4):ℂ:=
  if i=0 then efFrequency b k*gaugeVector b p k j else
  if i=1 then gaugeVectorRadialD b p k j else
  if i=2 then k*gaugeVector b p k j else 0

/-- Coordinate Lie derivative of the conformally rescaled metric.
The actual u^{-2} conformal factor has been differentiated. -/
def metricLieEF (b:Background) (p:State) (k:ℂ) (i j:Fin 4):ℂ:=
  gaugeVector b p k 1*barEFD b i j-
    2/b.x*gaugeVector b p k 1*barEF b i j+
    ∑ l:Fin 4,(barEF b l j*fourierPartial b p k i l+
      barEF b i l*fourierPartial b p k j l)

def metricAfterGauge (b:Background) (p:State) (k:ℂ) (i j:Fin 4):ℂ:=
  rawEFMetric b p i j+metricLieEF b p k i j

lemma metricAfterGauge_vv (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 0 0=transformedVV b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four,transformedVV]
  try ring

lemma metricAfterGauge_vu (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 0 1=transformedVU b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four,transformedVU]
  try ring

lemma metricAfterGauge_uu (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 1 1=transformedUU b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four,transformedUU]
  try ring

lemma metricAfterGauge_vz (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 0 2=transformedVZ b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four,transformedVZ]
  try ring

lemma metricAfterGauge_yy (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 3 3=p.Y-2*shiftRadial b p/b.x:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four]
  try ring

lemma metricAfterGauge_zz (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 2 2=p.S-p.Y-2*shiftRadial b p/b.x+2*k*shiftLong b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four]
  try ring

lemma metricAfterGauge_uz (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 1 2=p.X/b.f+shiftedLongSlope b p k-k*shiftTime b p k:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four]
  try ring

lemma metricAfterGauge_yCross (b:Background) (p:State) (k:ℂ):
    metricAfterGauge b p k 0 3=0 ∧ metricAfterGauge b p k 1 3=0 ∧
    metricAfterGauge b p k 2 3=0:=by
  simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
    gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four]
    
lemma metricAfterGauge_symmetric (b:Background) (p:State) (k:ℂ) (i j:Fin 4):
    metricAfterGauge b p k i j=metricAfterGauge b p k j i:=by
  -- Direct finite-coordinate reflection retains the symbolic background.
  fin_cases i <;> fin_cases j <;>
    simp [metricAfterGauge,rawEFMetric,metricLieEF,barEF,barEFD,fourierPartial,
      gaugeVector,gaugeVectorRadialD,Fin.sum_univ_four] <;>ring

def EFMaxwellBackground (b:Background) (i:Fin 4):ℂ:=
  if i=0 then b.a*(1-b.x) else 0
def rawEFMaxwell (b:Background) (p:State) (i:Fin 4):ℂ:=
  if i=0 then p.t else if i=1 then p.t/b.f else if i=2 then p.l else 0

/-- Scaled Maxwell gauge scalar, with common inverse optical phase. -/
def maxwellGaugeScalar (b:Background) (p:State) (k:ℂ):ℂ:=
  k/b.K*p.l-b.a*(1-b.x)*shiftTime b p k

def maxwellGaugeScalarD (b:Background) (p:State) (k:ℂ):ℂ:=
  k/b.K*((first b p).l+efFrequency b k/b.f*p.l)+
    b.a*shiftTime b p k-b.a*(1-b.x)*shiftedTimeSlope b p k

def maxwellGaugePartial (b:Background) (p:State) (k:ℂ) (i:Fin 4):ℂ:=
  if i=0 then efFrequency b k*maxwellGaugeScalar b p k else
  if i=1 then maxwellGaugeScalarD b p k else
  if i=2 then k*maxwellGaugeScalar b p k else 0

def maxwellLieEF (b:Background) (p:State) (k:ℂ) (i:Fin 4):ℂ:=
  (if i=0 then -b.a*shiftRadial b p else 0)+
    ∑ l:Fin 4,EFMaxwellBackground b l*fourierPartial b p k i l

def maxwellAfterGauge (b:Background) (p:State) (k:ℂ) (i:Fin 4):ℂ:=
  rawEFMaxwell b p i+maxwellLieEF b p k i+maxwellGaugePartial b p k i

lemma maxwellAfterGauge_v (b:Background) (N:Nonzero b) (p:State) (k:ℂ)
    (K:k^2= -b.K):maxwellAfterGauge b p k 0=transformedGaugeV b p:=by
  simp [maxwellAfterGauge,rawEFMaxwell,maxwellLieEF,EFMaxwellBackground,fourierPartial,
    gaugeVector,maxwellGaugePartial,maxwellGaugeScalar,Fin.sum_univ_four,transformedGaugeV]
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [Background.K,State.W,efFrequency] at *
  field_simp [a0,q0]
  ring_nf
  rw [K]
  try ring

lemma maxwellAfterGauge_u (b:Background) (N:Nonzero b) (p:State) (k:ℂ)
    (K:k^2= -b.K):maxwellAfterGauge b p k 1=transformedGaugeU b p k:=by
  simp [maxwellAfterGauge,rawEFMaxwell,maxwellLieEF,EFMaxwellBackground,fourierPartial,
    gaugeVectorRadialD,maxwellGaugePartial,maxwellGaugeScalarD,Fin.sum_univ_four,transformedGaugeU]
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [Background.K,State.W,efFrequency] at *
  field_simp [a0,q0,f0]
  ring_nf
  rw [K]
  try ring

lemma maxwellAfterGauge_z (b:Background) (N:Nonzero b) (p:State) (k:ℂ)
    (K:k^2= -b.K):maxwellAfterGauge b p k 2=0:=by
  simp [maxwellAfterGauge,rawEFMaxwell,maxwellLieEF,EFMaxwellBackground,fourierPartial,
    gaugeVector,maxwellGaugePartial,maxwellGaugeScalar,Fin.sum_univ_four]
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases N with ⟨a0,q0,x0,f0,H0⟩
  dsimp [Background.K] at *
  field_simp [a0,q0]
  ring_nf
  rw [K]
  try ring

lemma maxwellAfterGauge_y (b:Background) (p:State) (k:ℂ):
    maxwellAfterGauge b p k 3=0:=by
  simp [maxwellAfterGauge,rawEFMaxwell,maxwellLieEF,EFMaxwellBackground,fourierPartial,
    gaugeVector,maxwellGaugePartial,Fin.sum_univ_four]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
