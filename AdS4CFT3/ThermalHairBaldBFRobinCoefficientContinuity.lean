import AdS4CFT3.ThermalHairBaldBFZeroBalancedFinitePart
import Mathlib.Topology.Order.Basic

/-!
# Continuity of the exact unit-radius BF Robin coefficient at the static threshold

The logarithmic coefficient K and its finite response are defined by
convergent coefficient sequences. Their tail estimates are uniform
on every bounded window of nonnegative real growth exponents.
Thus the static value at z=0 is the genuine right-continuous limiting
value, including harmonics with complex-conjugate Gauss parameters.
No special-function continuity across an unspecified logarithmic
branch is invoked.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

def growthK (lam z : ℝ):=logCoefficient (cpar z) (productPar lam z)
def growthB (lam z : ℝ):=finiteCoefficient (cpar z) (productPar lam z)
def couplingRatio (lam μ z : ℝ):=growthB lam z/(2*growthK lam z)+log μ

theorem param_continuous_c : Continuous cpar:=by unfold cpar;fun_prop
theorem param_continuous_q (lam : ℝ):Continuous (productPar lam):=by unfold productPar;fun_prop

theorem weighted_param_continuous {lam z₀ : ℝ} (lp : 0<lam) (zp : 0≤z₀) (n : ℕ):
    ContinuousAt (fun z=>weighted (cpar z) (productPar lam z) n) z₀:=by
  have cp:0<cpar z₀:=by linarith [(physical_params lp zp).1]
  have C:=param_continuous_c.continuousAt (x:=z₀)
  have Q:=(param_continuous_q lam).continuousAt (x:=z₀)
  induction n with
  | zero=>unfold weighted;exact Q.div C cp.ne'
  | succ n ih=>
    have e:0<((n+1:ℕ):ℝ)+cpar z₀:=by positivity
    have h:((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+cpar z₀)≠0:=mul_ne_zero (by positivity) e.ne'
    dsimp only [weighted]
    exact ih.mul (continuousAt_const.add (Q.div (continuousAt_const.mul (continuousAt_const.add C)) h))

theorem upper_bound_K {c q : ℝ} (cp : 1≤c) (qp : 0<q):
    logCoefficient c q≤q*exp q:=by
  apply ciSup_le
  intro n
  apply (bounded_weighted cp qp n).trans
  have t:q*(1-1/((n+1:ℕ):ℝ))≤q:=mul_le_of_le_one_right qp.le (sub_le_self _ (by positivity))
  have a:q/c≤q:=div_le_self qp.le cp
  exact mul_le_mul a (exp_le_exp.mpr t) (exp_pos _).le qp.le

theorem window_bound_q {lam z₀ z : ℝ} (zp : 0≤z) (h : z≤z₀+1) :
    productPar lam z≤productPar lam (z₀+1):=by
  unfold productPar
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤z+z₀+3 by linarith)]

theorem growthK_window_bound {lam z₀ z : ℝ} (lp : 0<lam) (zp : 0≤z) (h : z≤z₀+1):
    let Q:=productPar lam (z₀+1)
    growthK lam z≤Q*exp Q:=by
  have p:=physical_params lp zp
  have e:=window_bound_q (lam:=lam) zp h
  exact (upper_bound_K p.1 p.2).trans (mul_le_mul e (exp_le_exp.mpr e) (exp_pos _).le (p.2.le.trans e))

theorem uniform_tail_window {lam z₀ z : ℝ} (lp : 0<lam) (zp : 0≤z) (h : z≤z₀+1) (n : ℕ):
    let Q:=productPar lam (z₀+1)
    |growthK lam z-weighted (cpar z) (productPar lam z) n|≤Q*exp Q*Q/((n+1:ℕ):ℝ):=by
  let Q:=productPar lam (z₀+1)
  have p:=physical_params lp zp
  obtain ⟨a,b⟩:=sharp_tail_bound p.1 p.2 n
  unfold growthK
  rw [abs_of_nonneg a]
  apply b.trans
  exact div_le_div_of_nonneg_right (mul_le_mul (growthK_window_bound lp zp h) (window_bound_q (lam:=lam) zp h)
    p.2.le (mul_nonneg (p.2.le.trans (window_bound_q (lam:=lam) zp h)) (exp_pos _).le)) (by positivity)

theorem growthK_continuousWithin {lam z₀ : ℝ} (lp : 0<lam) (zp : 0≤z₀):
    ContinuousWithinAt (growthK lam) (Ici 0) z₀:=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let Q:=productPar lam (z₀+1)
  have qpos:0<Q:=(physical_params lp (by linarith : 0≤z₀+1)).2
  obtain ⟨N,hN⟩:=exists_nat_gt (3*(Q*exp Q*Q)/ε)
  have bound:Q*exp Q*Q/((N+1:ℕ):ℝ)<ε/3:=by
    apply (div_lt_iff₀ (show 0<((N+1:ℕ):ℝ) by positivity)).mpr
    have e:3*(Q*exp Q*Q)<(N:ℝ)*ε:=(div_lt_iff₀ ep).mp hN
    push_cast;nlinarith
  have near:∀ᶠ z in 𝓝 z₀,z<z₀+1:=Iio_mem_nhds (lt_add_one z₀)
  have t:∀ᶠ z in 𝓝[Ici 0]z₀,z<z₀+1:=near.filter_mono nhdsWithin_le_nhds
  have p:∀ᶠ z in 𝓝[Ici 0]z₀,0≤z:=self_mem_nhdsWithin
  have v : ∀ᶠ z in 𝓝[Ici 0]z₀,dist (weighted (cpar z) (productPar lam z) N) (weighted (cpar z₀) (productPar lam z₀) N)<ε/3:=
    (Metric.tendsto_nhds.mp ((weighted_param_continuous lp zp N).tendsto.mono_left nhdsWithin_le_nhds)) _ (by linarith)
  filter_upwards [t,p,v] with z hz₁ hz₂ hv
  have A:=uniform_tail_window lp hz₂ hz₁.le N
  have B:=uniform_tail_window lp zp (le_of_lt (lt_add_one z₀)) N
  have z₁:dist (growthK lam z) (weighted (cpar z) (productPar lam z) N)<ε/3:=by
    rw [Real.dist_eq];exact A.trans_lt bound
  have z₂:dist (weighted (cpar z₀) (productPar lam z₀) N) (growthK lam z₀)<ε/3:=by
    rw [dist_comm,Real.dist_eq];exact B.trans_lt bound
  exact (dist_triangle _ _ _).trans_lt (by
    have T:=dist_triangle (weighted (cpar z) (productPar lam z) N) (weighted (cpar z₀) (productPar lam z₀) N) (growthK lam z₀)
    linarith)

theorem growthB_continuousWithin {lam z₀ : ℝ} (lp : 0<lam) (zp : 0≤z₀):
    ContinuousWithinAt (growthB lam) (Ici 0) z₀:=by
  let Q:=productPar lam (z₀+1)
  have Qp:0<Q:=(physical_params lp (by linarith : 0≤z₀+1)).2
  have K:=growthK_continuousWithin lp zp
  have major:Summable (fun n : ℕ=>Q*exp Q*Q/((n+1:ℕ):ℝ)^2):=by
    simpa only [div_eq_mul_inv,one_mul] using summable_square_tail.mul_left (Q*exp Q*Q)
  have J:Tendsto (fun z=>∑'n : ℕ,remainderCoeff (cpar z) (productPar lam z) n) (𝓝[Ici 0]z₀)
    (𝓝 (∑'n : ℕ,remainderCoeff (cpar z₀) (productPar lam z₀) n)):=by
    apply tendsto_tsum_of_dominated_convergence major
    · intro n
      have B:=((weighted_param_continuous lp zp n).tendsto.mono_left nhdsWithin_le_nhds).sub K.tendsto
      exact B.div_const _
    · have near:∀ᶠ z in 𝓝 z₀,z<z₀+1:=Iio_mem_nhds (lt_add_one z₀)
      have t:∀ᶠ z in 𝓝[Ici 0]z₀,z<z₀+1:=near.filter_mono nhdsWithin_le_nhds
      have p:∀ᶠ z in 𝓝[Ici 0]z₀,0≤z:=self_mem_nhdsWithin
      filter_upwards [t,p] with z h zp' n
      have a:=abs_remainder_bound (physical_params lp zp').1 (physical_params lp zp').2 n
      rw [Real.norm_eq_abs]
      apply a.trans
      exact div_le_div_of_nonneg_right (mul_le_mul (growthK_window_bound lp zp' h.le) (window_bound_q (lam:=lam) zp' h.le)
        (physical_params lp zp').2.le (mul_nonneg Qp.le (exp_pos _).le)) (by positivity)
  exact J.const_add 1

theorem coupling_continuousOn (lam μ : ℝ) (lp : 0<lam):ContinuousOn (couplingRatio lam μ) (Ici 0):=by
  intro z zp
  have p:=physical_params lp zp
  have n:2*growthK lam z≠0:=mul_ne_zero (by norm_num) (logCoefficient_positive p.1 p.2).ne'
  exact (((growthB_continuousWithin lp zp).div ((growthK_continuousWithin lp zp).const_mul 2) n).add continuousWithinAt_const)

#print axioms growthK_continuousWithin
#print axioms growthB_continuousWithin
#print axioms coupling_continuousOn
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
