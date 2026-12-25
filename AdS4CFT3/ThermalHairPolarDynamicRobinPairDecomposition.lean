import AdS4CFT3.ThermalHairPolarDynamicRobinReducedTrace
import AdS4CFT3.ThermalHairPolarDynamicRobinReference

/-!
# Exact corrected real Robin pair energy in the physical raw chart

The complete pair energy separates into the gravitation
momentum, gravitation shift, mixed shift, and scalar
renormalized normal, retaining the full actual nonlinear scalar
correction and the running reciprocal-log Robin term. The
scalar energy is expressed at the physical BF weight, so the
strong Robin boundary trace controls it directly.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex ComplexConjugate

def originalRobinPair (q:Data) (r theta:ℝ) (z:ℂ) (u:Quad) (gravMom:ℂ):ℝ:=
  (conj u.grav*(gravMom+(aHat q/r:ℝ)*u.grav+(r*cHat q:ℝ)*u.scalar)+
    conj u.scalar*(scalarRobinReduced r q.d (originalS r q) (originalZ r q)
      (originalP r q) (originalB r q) q.gamma q.lam z u+
        (r*cHat q:ℝ)*u.grav+
        (r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar)).re

theorem robin_scalar_energy_scale (q:Data) (r theta:ℝ) (z:ℂ) (u:Quad) (rp:0<r):
    (conj u.scalar*(scalarRobinReduced r q.d (originalS r q) (originalZ r q)
      (originalP r q) (originalB r q) q.gamma q.lam z u+
      (r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar))=
    conj (reducedBFValue r u)*(scalarRobinReduced r q.d (originalS r q) (originalZ r q)
      (originalP r q) (originalB r q) q.gamma q.lam z u/(realBFWeight r:ℂ)+
      ((extraBhat q+robinBhat q theta:ℝ):ℂ)*reducedBFValue r u):=by
  have wn:((realBFWeight r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (realBFWeight_positive rp).ne'
  have eq:((realBFWeight r:ℝ):ℂ)^2=(r:ℂ)^3:=by exact_mod_cast realBFWeight_square rp
  unfold reducedBFValue
  rw [map_mul,Complex.conj_ofReal]
  push_cast
  field_simp [wn]
  ring_nf
  rw [eq] <;> ring

theorem original_Robin_pair_exact (q:Data) (r theta:ℝ) (z:ℂ) (u:Quad) (gravMom:ℂ)
    (rp:0<r) (fp:0<q.F) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    originalRobinPair q r theta z u gravMom=
      (conj u.grav*gravMom).re+aHat q/r*normSq u.grav+
      2*r*cHat q*(conj u.grav*u.scalar).re+
      (conj (reducedBFValue r u)*((2*q.gamma*q.F:ℝ)*
        (rawBFNormal q r u-(theta:ℂ)*reducedBFValue r u)+scalarRobinNormalError q r z u+
        (extraBhat q:ℂ)*reducedBFValue r u)).re:=by
  let S:=scalarRobinReduced r q.d (originalS r q) (originalZ r q) (originalP r q)
    (originalB r q) q.gamma q.lam z u
  let Y:=reducedBFValue r u
  have readout:=scalar_Robin_scaled_readout r q z u rp fp tn h
  have scalar:=robin_scalar_energy_scale q r theta z u rp
  have e:(conj u.scalar*(S+(r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar))=
      conj Y*((2*q.gamma*q.F:ℝ)*(rawBFNormal q r u-(theta:ℂ)*Y)+
        scalarRobinNormalError q r z u+(extraBhat q:ℂ)*Y):=by
    rw [scalar]
    change conj Y*(S/(realBFWeight r:ℂ)+(extraBhat q+robinBhat q theta:ℝ)*Y)=_
    rw [readout]
    unfold robinBhat
    push_cast
    ring
  unfold originalRobinPair
  change (conj u.grav*(gravMom+(aHat q/r:ℝ)*u.grav+(r*cHat q:ℝ)*u.scalar)+
    conj u.scalar*(S+(r*cHat q:ℝ)*u.grav+
      (r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar)).re=_
  rw [show conj u.scalar*(S+(r*cHat q:ℝ)*u.grav+
      (r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar)=
      conj u.scalar*(S+ (r^3*(extraBhat q+robinBhat q theta):ℝ)*u.scalar)+
        conj u.scalar*(r*cHat q:ℝ)*u.grav by ring,e]
  dsimp only [Y]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    zero_mul,mul_zero,sub_zero,add_zero]
  ring

#print axioms original_Robin_pair_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
