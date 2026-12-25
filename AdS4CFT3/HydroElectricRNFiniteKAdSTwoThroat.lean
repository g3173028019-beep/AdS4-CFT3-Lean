import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Near-extremal finite-momentum axial master coefficients of AdS₂×R²

With a=3−ε κ, u=1−ε R and s=ε S, the compact inverse-radius
lapse divided by ε² converges to F₂(R)=κR+6R². The entire
second-order master operator, including its signed real charge
eigenvalue, has the corresponding scaled coefficient limit.
The extremal masses are determined by the actual axial potential
at u=1, not by substituting the homogeneous tensor mass at k≠0.
-/
noncomputable section
open Real Filter Set Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def nearCharge (ε κ:ℝ):ℝ:=3-ε*κ
def nearRadius (ε R:ℝ):ℝ:=1-ε*R
def throatMetric (ε κ R:ℝ):ℝ:=
  κ*R+(6-3*ε*κ)*R^2+ε*(-8+3*ε*κ)*R^3+ε^2*(3-ε*κ)*R^4
def throatPrime (ε κ R:ℝ):ℝ:=
  κ+2*(6-3*ε*κ)*R+3*ε*(-8+3*ε*κ)*R^2+4*ε^2*(3-ε*κ)*R^3
def throatSecond (ε κ R:ℝ):ℝ:=
  2*(6-3*ε*κ)+6*ε*(-8+3*ε*κ)*R+12*ε^2*(3-ε*κ)*R^2
def F2 (κ R:ℝ):ℝ:=κ*R+6*R^2
def F2p (κ R:ℝ):ℝ:=κ+12*R

theorem exact_scaled_lapse (ε κ R:ℝ):
    f (nearCharge ε κ) (nearRadius ε R)=ε^2*throatMetric ε κ R ∧
    -fp (nearCharge ε κ) (nearRadius ε R)=ε*throatPrime ε κ R:=by
  unfold f fp nearCharge nearRadius throatMetric throatPrime
  constructor <;>ring

theorem exact_extreme_factor (u:ℝ):f 3 u=(1-u)^2*(1+2*u+3*u^2):=by
  unfold f;ring

lemma throat_derivative (ε κ R:ℝ):
    HasDerivAt (throatMetric ε κ) (throatPrime ε κ R) R:=by
  unfold throatMetric throatPrime
  apply ((((hasDerivAt_id' R).const_mul κ).fun_add ((hasDerivAt_id' R).fun_pow 2 |>.const_mul (6-3*ε*κ))).fun_add
    ((hasDerivAt_id' R).fun_pow 3 |>.const_mul (ε*(-8+3*ε*κ))) |>.fun_add
    ((hasDerivAt_id' R).fun_pow 4 |>.const_mul (ε^2*(3-ε*κ)))).congr_deriv
  ring

lemma throat_second (ε κ R:ℝ):
    HasDerivAt (throatPrime ε κ) (throatSecond ε κ R) R:=by
  unfold throatPrime throatSecond
  apply (((((hasDerivAt_const R κ).fun_add ((hasDerivAt_id' R).const_mul (2*(6-3*ε*κ)))).fun_add
    ((hasDerivAt_id' R).fun_pow 2 |>.const_mul (3*ε*(-8+3*ε*κ)))).fun_add
    ((hasDerivAt_id' R).fun_pow 3 |>.const_mul (4*ε^2*(3-ε*κ))))).congr_deriv
  ring

theorem throat_coefficient_limits (κ R:ℝ):
    Tendsto (fun ε=>throatMetric ε κ R) (𝓝 0) (𝓝 (F2 κ R)) ∧
    Tendsto (fun ε=>throatPrime ε κ R) (𝓝 0) (𝓝 (F2p κ R)) ∧
    Tendsto (fun ε=>throatSecond ε κ R) (𝓝 0) (𝓝 12):=by
  have A:Continuous (fun ε=>throatMetric ε κ R):=by unfold throatMetric;fun_prop
  have B:Continuous (fun ε=>throatPrime ε κ R):=by unfold throatPrime;fun_prop
  have C:Continuous (fun ε=>throatSecond ε κ R):=by unfold throatSecond;fun_prop
  refine ⟨?_,?_,?_⟩
  · simpa [throatMetric,F2] using A.continuousAt.tendsto (x:=0)
  · have h:throatPrime 0 κ R=F2p κ R:=by unfold throatPrime F2p;ring
    rw [←h];exact B.continuousAt.tendsto
  · have h:throatSecond 0 κ R=12:=by unfold throatSecond;ring
    rw [←h];exact C.continuousAt.tendsto

theorem two_dimensional_curvature (κ R:ℝ):
    -deriv (fun R=>deriv (F2 κ) R) R= -12:=by
  have e:∀v,deriv (F2 κ) v=F2p κ v:=by
    intro v
    have q:=throat_derivative 0 κ v
    have h:(throatMetric 0 κ)=F2 κ:=by funext v;unfold throatMetric F2;ring
    have e:throatPrime 0 κ v=F2p κ v:=by unfold throatPrime F2p;ring
    simpa only [h,e] using q.deriv
  rw [funext e]
  have q:=throat_second 0 κ R
  simpa [throatPrime,throatSecond,F2p] using congrArg Neg.neg q.deriv

theorem horizon_shifted_form (κ R:ℝ):F2 κ R=6*((R+κ/12)^2-(κ/12)^2):=by
  unfold F2;ring

lemma F2_pos {κ R:ℝ} (hk:0≤κ) (hr:0<R):0<F2 κ R:=by unfold F2;positivity

def throatVplus (ε κ K R:ℝ):ℝ:=V (nearCharge ε κ) K (rootP (nearCharge ε κ) K) (nearRadius ε R)
def throatVminus (ε κ K R:ℝ):ℝ:=V (nearCharge ε κ) K (rootM (nearCharge ε κ) K) (nearRadius ε R)

theorem throat_potential_limits (κ K R:ℝ):
    Tendsto (fun ε=>throatVplus ε κ K R) (𝓝 0) (𝓝 (V 3 K (rootP 3 K) 1)) ∧
    Tendsto (fun ε=>throatVminus ε κ K R) (𝓝 0) (𝓝 (V 3 K (rootM 3 K) 1)):=by
  have A:Continuous (fun ε=>throatVplus ε κ K R):=by unfold throatVplus nearCharge nearRadius rootP c0 V;fun_prop
  have B:Continuous (fun ε=>throatVminus ε κ K R):=by unfold throatVminus nearCharge nearRadius rootM c0 V;fun_prop
  exact ⟨by simpa [throatVplus,nearCharge,nearRadius] using A.continuousAt.tendsto (x:=0),
    by simpa [throatVminus,nearCharge,nearRadius] using B.continuousAt.tendsto (x:=0)⟩

def scaledOp (F Fp W:ℝ) (s H D DD:ℂ):ℂ:=
  (F:ℂ)*DD+(Fp:ℂ)*D-(s^2/(F:ℂ)+(W:ℂ))*H

/-- The complete rescaled differential coefficients converge on each
positive finite throat radius. No convergence of selected global
solutions or exchange of the T→0 and ω→0 limits is asserted. -/
theorem scaled_operator_limit_plus {κ R:ℝ} (hk:0≤κ) (hr:0<R) (K:ℝ) (s H D DD:ℂ):
    Tendsto (fun ε=>scaledOp (throatMetric ε κ R) (throatPrime ε κ R) (throatVplus ε κ K R) s H D DD)
      (𝓝 0) (𝓝 (scaledOp (F2 κ R) (F2p κ R) (V 3 K (rootP 3 K) 1) s H D DD)):=by
  obtain ⟨A,B,_⟩:=throat_coefficient_limits κ R
  have F:=Complex.continuous_ofReal.continuousAt.tendsto.comp A
  have Fp:=Complex.continuous_ofReal.continuousAt.tendsto.comp B
  have W:=Complex.continuous_ofReal.continuousAt.tendsto.comp (throat_potential_limits κ K R).1
  have f0:(F2 κ R:ℂ)≠0:=ofReal_ne_zero.mpr (F2_pos hk hr).ne'
  exact ((F.mul_const DD).add (Fp.mul_const D)).sub (((tendsto_const_nhds.div F f0).add W).mul_const H)

theorem scaled_operator_limit_minus {κ R:ℝ} (hk:0≤κ) (hr:0<R) (K:ℝ) (s H D DD:ℂ):
    Tendsto (fun ε=>scaledOp (throatMetric ε κ R) (throatPrime ε κ R) (throatVminus ε κ K R) s H D DD)
      (𝓝 0) (𝓝 (scaledOp (F2 κ R) (F2p κ R) (V 3 K (rootM 3 K) 1) s H D DD)):=by
  obtain ⟨A,B,_⟩:=throat_coefficient_limits κ R
  have F:=Complex.continuous_ofReal.continuousAt.tendsto.comp A
  have Fp:=Complex.continuous_ofReal.continuousAt.tendsto.comp B
  have W:=Complex.continuous_ofReal.continuousAt.tendsto.comp (throat_potential_limits κ K R).2
  have f0:(F2 κ R:ℂ)≠0:=ofReal_ne_zero.mpr (F2_pos hk hr).ne'
  exact ((F.mul_const DD).add (Fp.mul_const D)).sub (((tendsto_const_nhds.div F f0).add W).mul_const H)

end AdS4CFT3.Planar.Hydro.FiniteKStability
