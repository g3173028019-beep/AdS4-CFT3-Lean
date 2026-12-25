import AdS4CFT3.HydroElectricRNDyonicPolarIntertwiner
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Gauge-invariant Schwarzschild master and the true EJL Robin source

The polynomial polar unknown Z is regular in EF coordinates; the
published master is Φ=exp(−sτ)Z/(K+c u), not Z. The coefficient below
is the Chandrasekhar form of the EJL potential, divided by f. The
conversion is made only where the gauge-invariant chart and f are
regular. At u=0 the c/K part of the Robin operator cancels the
derivative of the metric-dependent denominator exactly.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical

def covValue (K c u z:ℂ):ℂ:=z/shift K c u
def covSlope (K c u z w:ℂ):ℂ:=w/shift K c u-c*z/(shift K c u)^2
def potentialPlus (K c b u:ℂ):ℂ:=
  2*c^2*Fc u/(shift K c u)^2+c*(2*b-Fp u)/shift K c u

lemma quotient_derivative {K c:ℂ} {Z:ℝ→ℂ} {u:ℝ} {w:ℂ}
    (d:shift K c u≠0) (dz:HasDerivAt Z w u):
    HasDerivAt (fun v:ℝ=>covValue K c v (Z v)) (covSlope K c u (Z u) w) u:=by
  apply (dz.fun_div (shiftD K c u) d).congr_deriv
  unfold covSlope;field_simp [d] <;> ring

theorem covariant_flux {K c b s:ℂ} {Z W:ℝ→ℂ} {u:ℝ} {acc:ℂ}
    (d:shift K c u≠0) (dz:HasDerivAt Z (W u) u) (dw:HasDerivAt W acc u)
    (polar:partner K c b s u (Z u) (W u) acc=0):
    HasDerivAt (fun v:ℝ=>Fc v*covSlope K c v (Z v) (W v))
      (2*s*covSlope K c u (Z u) (W u)+potentialPlus K c b u*covValue K c u (Z u)) u:=by
  have g:=shiftD K c u
  have h:=((dw.fun_div g d).fun_sub ((dz.const_mul c).fun_div (g.fun_pow 2) (pow_ne_zero 2 d)))
  apply ((fder u).fun_mul h).congr_deriv
  unfold covValue covSlope potentialPlus;unfold partner at polar
  field_simp [d]
  linear_combination (norm:=ring) (shift K c u)^2*polar

def phaseMaster (τ Z:ℝ→ℂ) (K c s:ℂ) (u:ℝ):ℂ:=Complex.exp (-s*τ u)*covValue K c u (Z u)
def phaseFlux (τ Z W:ℝ→ℂ) (K c s:ℂ) (u:ℝ):ℂ:=
  Complex.exp (-s*τ u)*(Fc u*covSlope K c u (Z u) (W u)-s*covValue K c u (Z u))

theorem schwarzschild_master {K c b s:ℂ} {τ Z W:ℝ→ℂ} {u:ℝ} {acc:ℂ}
    (fn:Fc u≠0) (d:shift K c u≠0) (depth:HasDerivAt τ (Fc u)⁻¹ u)
    (dz:HasDerivAt Z (W u) u) (dw:HasDerivAt W acc u)
    (polar:partner K c b s u (Z u) (W u) acc=0):
    HasDerivAt (phaseMaster τ Z K c s) (phaseFlux τ Z W K c s u/Fc u) u ∧
    HasDerivAt (phaseFlux τ Z W K c s)
      ((s^2/Fc u+potentialPlus K c b u)*phaseMaster τ Z K c s u) u:=by
  have e:=(depth.const_mul (-s)).cexp
  have y:=quotient_derivative d dz
  have f:=covariant_flux d dz dw polar
  constructor
  · apply (e.fun_mul y).congr_deriv
    unfold phaseFlux;field_simp [fn];ring
  · apply (e.fun_mul (f.fun_sub (y.const_mul s))).congr_deriv
    unfold phaseMaster;field_simp [fn];ring

theorem holographic_robin {K c s:ℂ} {τ Z W:ℝ→ℂ} (k:K≠0)
    (origin:τ 0=0) (t:HasDerivAt τ 1 0) (z:HasDerivAt Z (W 0) 0):
    phaseMaster τ Z K c s 0=Z 0/K ∧
    c/K*phaseMaster τ Z K c s 0+deriv (phaseMaster τ Z K c s) 0=(W 0-s*Z 0)/K:=by
  have d:shift K c 0≠0:=by simpa [shift] using k
  have diff:=(((t.const_mul (-s)).cexp).fun_mul (quotient_derivative d z))
  have val:phaseMaster τ Z K c s 0=Z 0/K:=by simp [phaseMaster,covValue,origin,shift]
  refine ⟨val,?_⟩
  rw [val,show deriv (phaseMaster τ Z K c s) 0=_ from diff.deriv]
  simp only [origin,mul_zero,Complex.exp_zero,mul_one,one_mul]
  unfold covValue covSlope shift;push_cast;field_simp [k];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical
