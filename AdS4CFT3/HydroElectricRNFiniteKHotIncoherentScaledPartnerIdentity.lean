import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPolarScaledArithmetic
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentScaledFactorAlgebra
import AdS4CFT3.HydroElectricRNFiniteKHotSoundDarbouxLimitsCore
/-!
# Exact finite-K negative-root scaled partner factors

The formulas are identities at each nonzero physical K,
not asymptotic expansions. For p=c₊, q=(p−c₀)/K,
j=(G₋+γ)/K, r=s/K, the true negative-root partner
numerator is K times incoherentScaledNum and its
physical Robin denominator is K² times
incoherentScaledDen. This isolates the actual diffusive
scale and preserves the exact special-factor degeneracy.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotShearHydro HotDarboux HomogeneousStatic

theorem exact_negative_scaled_partner_factors {a K:ℝ} (ha:0<a) (K0:0<K) (s G:ℂ):
    let p:ℂ:=(rootP a K:ℂ)
    let k:ℂ:=(K:ℂ)
    let q:ℂ:=(p-(c0 a:ℂ))/k
    let j:ℂ:=(G+(gamma a:ℂ))/k
    let r:ℂ:=s/k
    k*incoherentScaledNum a p q j=
      (b K (rootM a K):ℂ)+(rootM a K/K:ℝ)-G∧
    k^2*incoherentScaledDen a p q j r=
      (b K (rootM a K):ℂ)*G-k/2-s^2:=by
  let p:ℂ:=(rootP a K:ℂ)
  let k:ℂ:=(K:ℂ)
  let q:ℂ:=(p-(c0 a:ℂ))/k
  let j:ℂ:=(G+(gamma a:ℂ))/k
  let r:ℂ:=s/k
  have k0:k≠0:=ofReal_ne_zero.mpr K0.ne'
  have p0:p≠0:=ofReal_ne_zero.mpr
    (lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le K0.le).2.1).ne'
  have a0:(a:ℂ)≠0:=ofReal_ne_zero.mpr ha.ne'
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have B:(b K (rootM a K):ℂ)=k*(-p/(8*(a:ℂ))):=by
    have h:((b K (rootM a K)/K:ℝ):ℂ)= -(rootP a K:ℂ)/(8*(a:ℂ)):=by
      exact_mod_cast minus_b_ratio ha K0
    push_cast at h
    exact ((div_eq_iff k0).mp h).trans (mul_comm _ _)
  have C:((rootM a K/K:ℝ):ℂ)= -4*(a:ℂ)/p:=by
    change ((rootM a K/K:ℝ):ℂ)= -4*(a:ℂ)/(rootP a K:ℂ)
    exact_mod_cast minus_shift_ratio ha K0
  change k*(-p/(8*(a:ℂ))+(gamma a:ℂ)*((p-(c0 a:ℂ))/k)/p-(G+(gamma a:ℂ))/k)=
      (b K (rootM a K):ℂ)+((rootM a K/K:ℝ):ℂ)-G∧
    k^2*(-p/(8*(a:ℂ))*((G+(gamma a:ℂ))/k)+((p-(c0 a:ℂ))/k)/(2*(c0 a:ℂ))-(s/k)^2)=
      (b K (rootM a K):ℂ)*G-k/2-s^2
  exact negative_scaled_factor_algebra (s:=s) (G:=G) k0 p0 a0 c0nz (gamma_eq_c0 a) B C

theorem scaled_negative_partner_equation {a K:ℝ} (ha:0<a) (K0:0<K) (s G P:ℂ)
    (H:((b K (rootM a K):ℂ)*G-(K:ℂ)/2-s^2)*P=
      (b K (rootM a K):ℂ)+(rootM a K/K:ℝ)-G):
    let p:ℂ:=(rootP a K:ℂ)
    let k:ℂ:=(K:ℂ)
    let q:ℂ:=(p-(c0 a:ℂ))/k
    let j:ℂ:=(G+(gamma a:ℂ))/k
    let r:ℂ:=s/k
    incoherentScaledDen a p q j r*(k*P)=incoherentScaledNum a p q j:=by
  let p:ℂ:=(rootP a K:ℂ)
  let k:ℂ:=(K:ℂ)
  let q:ℂ:=(p-(c0 a:ℂ))/k
  let j:ℂ:=(G+(gamma a:ℂ))/k
  let r:ℂ:=s/k
  have k0:k≠0:=ofReal_ne_zero.mpr K0.ne'
  obtain ⟨N,D⟩:=exact_negative_scaled_partner_factors ha K0 s G
  change k*incoherentScaledNum a p q j=_ at N
  change k^2*incoherentScaledDen a p q j r=_ at D
  exact negative_scaled_product_cancel k0 D N H

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
