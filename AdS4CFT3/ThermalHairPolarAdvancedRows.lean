import AdS4CFT3.ThermalHairPolarOpticalConjugation
import AdS4CFT3.ThermalHairPolarAdvancedMetric
import AdS4CFT3.ThermalHairPolarCoupledRadialPair

/-!
# Regular coupled wave rows at a nonextremal compact horizon

The scalar–metric forcing seems singular when H=e^{zτ}X/S is substituted.
The actual radial KG background identity cancels the apparent pole:
  [r²Sφ′(log DS)′−Dr²V′]/S = r²φ′D′/D−r²φ″−2rφ′.
Thus neither ingoing wave equation contains an explicit inverse power
of S. This reduction uses the original varying finite-hair scalar and
does not assume that a local coupled solution has already been constructed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def regularMix (D P : ℝ→ℝ) (r : ℝ) :=
  r^2*P r*(deriv D r/D r)-r^2*deriv P r-2*r*P r

theorem regular_mix_identity {D S P : ℝ→ℝ} {r vp : ℝ} (s : DifferentiableAt ℝ S r)
    (p : DifferentiableAt ℝ P r) (sp : S r≠0)
    (back : HasDerivAt (baseFlux S P) (D r*r^2*vp) r) :
    scalarMetricCoupling D S P vp r=S r*regularMix D P r := by
  have j:=((((hasDerivAt_id' r).fun_pow 2).fun_mul s.hasDerivAt).fun_mul p.hasDerivAt).unique back
  unfold scalarMetricCoupling logDensitySlope baseFlux regularMix
  rw [←j]
  field_simp [sp]; ring

def advancedScalar (D S P : ℝ→ℝ) (X v : ℝ→ℂ) (z : ℂ) (coupling lam vpp r : ℝ) :=
  advancedWave S z v r-
    ((D r:ℂ)*((lam:ℂ)+(r:ℂ)^2*(vpp:ℂ))+
      4*(coupling:ℂ)*(r:ℂ)^2*(S r:ℂ)*(P r:ℂ)^2)*v r+
    (regularMix D P r:ℂ)*X r

def advancedAngular (D S P : ℝ→ℝ) (X c v : ℝ→ℂ) (z : ℂ) (coupling lam vp r : ℝ) :=
  advancedWave S z c r-(D r:ℂ)*((lam:ℂ)+2)*c r-
    (1-(r:ℂ)*((deriv D r : ℝ):ℂ)/(D r:ℂ))*X r+
    (2*(coupling:ℂ)*(D r:ℂ)*(r:ℂ)^2*(vp:ℂ)-4*(coupling:ℂ)*(r:ℂ)*(S r:ℂ)*(P r:ℂ))*v r

theorem advanced_scalar_row {R r : ℝ} {D S P τ : ℝ→ℝ} {X v : ℝ→ℂ} {z : ℂ}
    (G : Clock R S τ) (e : R<r) (s : DifferentiableAt ℝ S r) (p : DifferentiableAt ℝ P r)
    (vd : ∀ t,R<t → DifferentiableAt ℝ v t) (mom : DifferentiableAt ℝ (polarMomentum S v) r)
    (coupling lam vp vpp : ℝ) (back : HasDerivAt (baseFlux S P) (D r*r^2*vp) r) :
    reducedKG D S P (staticH S τ z X) (Jost.staticField z τ v) z coupling lam vp vpp r=
      Jost.clockFactor z τ r*advancedScalar D S P X v z coupling lam vpp r := by
  have w:=G.wave_identity (z:=z) vd e mom
  unfold staticWavePart at w
  unfold reducedKG probeKG advancedScalar
  rw [regular_mix_identity s p (G.speed r e) back]
  unfold staticH Jost.staticField at *
  push_cast
  linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr (G.speed r e)] <;> ring) w

theorem advanced_angular_row {R r : ℝ} {D S P τ : ℝ→ℝ} {X v c : ℝ→ℂ} {z : ℂ}
    (G : Clock R S τ) (e : R<r) (cd : ∀ t,R<t → DifferentiableAt ℝ c t)
    (mom : DifferentiableAt ℝ (polarMomentum S c) r) (coupling lam vp : ℝ) :
    reducedAngular D S P (staticH S τ z X) (Jost.staticField z τ c) (Jost.staticField z τ v)
      z coupling lam vp r=Jost.clockFactor z τ r*advancedAngular D S P X c v z coupling lam vp r := by
  have w:=G.wave_identity (z:=z) cd e mom
  unfold staticWavePart at w
  unfold reducedAngular advancedAngular staticH Jost.staticField at *
  linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr (G.speed r e)] <;> ring) w

#print axioms advanced_scalar_row
#print axioms advanced_angular_row
end AdS4CFT3.Scalar.Thermal.Polar
