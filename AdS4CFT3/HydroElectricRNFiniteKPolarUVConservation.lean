import AdS4CFT3.HydroElectricRNFiniteKPolarUVTaylorCore
/-!
# Covariant holographic Ward equations in the original raw RN normalization

After conversion from Schwarzschild radial gauge to Fefferman–Graham
coordinates, the coefficient multiplying the boundary stress tensor
is 3/(2 κ²) (AdS radius set to one). In the RN normalization
R+6−F² of the bulk action, the Maxwell flux coefficient is 2/κ².
The ratio of current to stress coefficients is consequently 4/3.

This module keeps the standard AdS/CFT renormalized one-point dictionary
as a physical input, and derives the complete source-dependent
linearized boundary conservation equations from the original component
normal coefficients. The conversion of the metric x³ coefficients
is included explicitly: z²/x² = 1 + (1+a)x³/3 + o(x³).
This accounts for their required local boundary-frame corrections.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def UVData.mass (b:UVData):ℂ:=1+b.a
def UVData.xxSource (b:UVData):ℂ:=b.S-b.Y

structure FGNormal where
  tt : ℂ
  tx : ℂ
  xx : ℂ
  yy : ℂ

/-- Variation of the covariant Fefferman–Graham z³ coefficient. -/
def fgCovariantVariation (b:UVData):FGNormal:=
  ⟨-t3 b+2*b.mass/3*b.T,x3 b+b.mass/3*b.X,
    s3 b-y3 b+b.mass/3*b.xxSource,y3 b+b.mass/3*b.Y⟩

structure MixedStressVariation where
  tt : ℂ
  tx : ℂ
  xt : ℂ
  xx : ℂ
  yy : ℂ

/-- Include the variation of the inverse boundary metric used
to raise the first index of the background FG coefficient.
The background mixed diagonal coefficients are (−2m/3,m/3,m/3). -/
def mixedStressVariation (b:UVData):MixedStressVariation:=
  let g:=fgCovariantVariation b
  ⟨-g.tt+2*b.mass/3*b.T,-g.tx+b.mass/3*b.X,
    g.tx+2*b.mass/3*b.X,g.xx-b.mass/3*b.xxSource,g.yy-b.mass/3*b.Y⟩

theorem mixed_stress_exact (b:UVData):
    (mixedStressVariation b).tt=t3 b ∧
    (mixedStressVariation b).tx= -x3 b ∧
    (mixedStressVariation b).xt=x3 b+b.mass*b.X ∧
    (mixedStressVariation b).xx=s3 b-y3 b ∧
    (mixedStressVariation b).yy=y3 b:=by
  unfold mixedStressVariation fgCovariantVariation
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;>ring

/-- In units of the Maxwell flux coefficient, equilibrium density is μ;
the variation of the inverse boundary metric contributes the two
terms −μ T and −μ X to the contravariant response. -/
def currentTimeVariation (b:UVData):ℂ:= -rawAt1 b-b.μ*b.T
def currentSpaceVariation (b:UVData):ℂ:=rawAx1 b-b.μ*b.X

/-- The determinant variation is half the mixed metric trace. -/
def volumeVariation (b:UVData):ℂ:= (b.S+b.T)/2

def currentDivergence (b:UVData):ℂ:=
  -I*b.w*(currentTimeVariation b+b.μ*volumeVariation b)+I*b.q*currentSpaceVariation b

theorem covariant_current_conserved (b:UVData) (R:UVRelations b):currentDivergence b=0:=by
  have h:=(raw_component_Ward b R).1
  unfold currentDivergence currentTimeVariation currentSpaceVariation volumeVariation
  linear_combination (norm:=ring) I*h

/-- The background connection contractions in the two longitudinal
stress Ward equations must be retained. They are +i m w S/2 for
energy and +i m q T/2 for spatial momentum. -/
def connectionEnergy (b:UVData):ℂ:= I*b.mass*b.w*b.S/2
def connectionMomentum (b:UVData):ℂ:= I*b.mass*b.q*b.T/2

def energyDivergence (b:UVData):ℂ:=
  -I*b.w*(mixedStressVariation b).tt+I*b.q*(mixedStressVariation b).xt+
    connectionEnergy b

def momentumDivergence (b:UVData):ℂ:=
  -I*b.w*(mixedStressVariation b).tx+I*b.q*(mixedStressVariation b).xx+
    connectionMomentum b

def electricForce (b:UVData):ℂ:= I*b.μ*(b.q*b.atSource+b.w*b.axSource)

theorem covariant_stress_energy (b:UVData) (R:UVRelations b):energyDivergence b=0:=by
  have h:=raw_component_Ward b R
  have t:=mixed_stress_exact b
  unfold energyDivergence connectionEnergy UVData.mass
  rw [t.1,t.2.2.1]
  unfold UVData.mass
  linear_combination (norm:=ring) I*h.2.2.1-I*b.w*h.2.2.2

theorem covariant_stress_momentum (b:UVData) (R:UVRelations b):
    momentumDivergence b=4*b.ν/3*I*(b.q*b.atSource+b.w*b.axSource):=by
  have h:=raw_component_Ward b R
  have t:=mixed_stress_exact b
  unfold momentumDivergence connectionMomentum UVData.mass
  rw [t.2.1,t.2.2.2.1]
  linear_combination (norm:=ring) -I*h.2.1+I*b.q*h.2.2.2

/-- Tracelessness of the renormalized mixed stress variation
is the original radial Einstein trace equation. -/
theorem covariant_stress_trace (b:UVData) (R:UVRelations b):
    (mixedStressVariation b).tt+(mixedStressVariation b).xx+(mixedStressVariation b).yy=0:=by
  obtain ⟨t,_,_,x,y⟩:=mixed_stress_exact b
  rw [t,x,y]
  linear_combination (norm:=ring) (raw_component_Ward b R).2.2.2

/-- The raw μ normalization yields the exact Lorentz-force coefficient
with a=μ² and the RN Maxwell/stress flux normalization ratio 4/3.
All four covariant Ward equations then hold simultaneously. -/
theorem holographic_conservation (b:UVData) (R:UVRelations b) (A:b.a=b.μ^2)
    (cT cJ:ℂ) (N:cJ=4/3*cT):
    cJ*currentDivergence b=0 ∧ cT*energyDivergence b=0 ∧
    cT*momentumDivergence b=cJ*electricForce b ∧
    cT*((mixedStressVariation b).tt+(mixedStressVariation b).xx+
      (mixedStressVariation b).yy)=0:=by
  rw [covariant_current_conserved b R,covariant_stress_energy b R,
    covariant_stress_momentum b R,covariant_stress_trace b R]
  have nu:b.ν=b.μ:=by unfold UVData.ν;rw [A];field_simp [R.μ0]
  rw [nu,N]
  unfold electricForce
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- The temporal and spatial mixed energy flux are not each other's
negative in the presence of a metric shift. The exact contact arises
from symmetry of the lower-index stress and the nonzero equilibrium
energy and pressure. -/
theorem mixed_flux_contact (b:UVData):
    (mixedStressVariation b).tx+(mixedStressVariation b).xt=b.mass*b.X:=by
  obtain ⟨_,x,t,_,_⟩:=mixed_stress_exact b
  rw [x,t]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
