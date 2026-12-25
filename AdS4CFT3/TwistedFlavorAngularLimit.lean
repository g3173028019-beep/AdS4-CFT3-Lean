import AdS4CFT3.TwistedFlavorAngularBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The isolated angular normalization contributes zero at N^(3/2), at
fixed strictly split chemical potentials, for genuine finite-rank roots.
The radial Schur determinant is deliberately not discarded. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic Filter
open scoped Matrix Topology

theorem angular_log_squeeze (C:ℝ)(hc:0≤C)(f:ℕ→ℝ)
    (h:∀N:ℕ,1≤f N ∧ f N≤(1+(N:ℝ)^2*C/2)^N):
    Tendsto (fun N:ℕ=>Real.log (f N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hs:Tendsto (fun n:ℕ=>Real.sqrt n) atTop atTop:=Real.tendsto_sqrt_atTop.comp hn
  have g:Tendsto (fun n:ℝ=>Real.log n/Real.sqrt n) atTop (𝓝 0):=by
    simpa only [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  have H:Tendsto (fun n:ℕ=>Real.log n/Real.sqrt n) atTop (𝓝 0):=g.comp hn
  have hc':Tendsto (fun n:ℕ=>Real.log (1+C/2)/Real.sqrt n) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hs
  have up:Tendsto (fun n:ℕ=>Real.log (1+C/2)/Real.sqrt n+2*(Real.log n/Real.sqrt n)) atTop (𝓝 0):=by
    simpa using hc'.add (H.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have NN:0<(N:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt hN)
    exact div_nonneg (Real.log_nonneg (h N).1) (mul_nonneg NN.le (Real.sqrt_nonneg _))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have NN:0<(N:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have N1:1≤(N:ℝ):=by exact_mod_cast hN
    have ss:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.2 NN
    have cpos:0<1+C/2:=by linarith
    have M:1+(N:ℝ)^2*C/2≤(1+C/2)*(N:ℝ)^2:=by nlinarith
    have lg:=Real.log_le_log (by linarith [(h N).1]) (h N).2
    rw [Real.log_pow] at lg
    have lg2:=Real.log_le_log (show 0<1+(N:ℝ)^2*C/2 by positivity) M
    rw [Real.log_mul cpos.ne' (pow_ne_zero _ NN.ne'),Real.log_pow] at lg2
    calc
      _≤((N:ℝ)*Real.log (1+(N:ℝ)^2*C/2))/((N:ℝ)*Real.sqrt N):=
        div_le_div_of_nonneg_right lg (by positivity)
      _=Real.log (1+(N:ℝ)^2*C/2)/Real.sqrt N:=by field_simp
      _≤(Real.log (1+C/2)+2*Real.log N)/Real.sqrt N:=by
        apply div_le_div_of_nonneg_right _ ss.le
        simpa using lg2
      _=_:=by ring

theorem genuine_angular_subleading {p:Region}(ha:0<p.α)(hb:0<p.β)(t η:ℝ)
    (w:(N:ℕ)→Point N)(S:∀N,State p t η (w N)):
    Tendsto (fun N:ℕ=>Real.log (normalizedAngular (fun i j=>coeff p (dif (w N) i j))).det /
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply angular_log_squeeze (3/(cosFloor p)^2) (by positivity)
  intro N
  exact genuine_angular_polynomial ha hb (S N)

#print axioms genuine_angular_subleading
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
