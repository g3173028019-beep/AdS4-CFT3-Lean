import AdS4CFT3.MellinFlatUnitarity
/-! # Exact angular moments of the eleven-dimensional two-particle measure
The legs with a D⁶R⁴ vertex insert the quadratic scattering angle of the
second on-shell pair. We integrate that tensor rather than assuming a
forward/averaged value. -/
namespace AdS4CFT3.MellinFlatHigherMoments
open Real MeasureTheory Set Filter Finset MellinFlatPoleMaster MellinFlatUnitarity
noncomputable section
def inner (θ ρ:ℝ):=∫φ,|sin φ|^7*(1-angle θ φ ρ^2) ∂ray (2*π)
def outer (k:ℕ)(ρ:ℝ):=∫θ,sin θ^k*inner θ ρ ∂ray π
theorem sine9:(∫φ,|sin φ|^9 ∂ray (2*π))=512/315:=by
  let f:=fun x:ℝ=>|sin x|^9
  have c:Continuous f:=by fun_prop
  have e:(∫x in 0..π,f x)=∫x in 0..π,sin x^9:=by
    apply intervalIntegral.integral_congr
    intro x hx;rw [uIcc_of_le pi_pos.le] at hx;simp [f,abs_of_nonneg (sin_nonneg_of_mem_Icc hx)]
  have j:=intervalIntegral.integral_comp_add_right (a:=0) (b:=π) f π
  have j':(∫x in π..2*π,f x)=(∫x in 0..π,f x):=by simpa only [zero_add,two_mul,f,sin_add_pi,abs_neg] using j.symm
  change (∫x,f x ∂ray (2*π))=_
  rw [ray_int (by positivity),←intervalIntegral.integral_add_adjacent_intervals (b:=π) (c.intervalIntegrable ..) (c.intervalIntegrable ..),j',e,
    show 9=2*4+1 by decide,integral_sin_pow_odd]
  norm_num [Finset.prod_range_succ]
theorem linear:(∫φ,|sin φ|^7*cos φ ∂ray (2*π))=0:=by
  let f:=fun x:ℝ=>|sin x|^7*cos x
  have c:Continuous f:=by fun_prop
  have j:=intervalIntegral.integral_comp_add_right (a:=0) (b:=π) f π
  have j':(∫x in π..2*π,f x)= -(∫x in 0..π,f x):=by
    simpa only [zero_add,two_mul,f,sin_add_pi,cos_add_pi,abs_neg,mul_neg,intervalIntegral.integral_neg] using j.symm
  change (∫x,f x ∂ray (2*π))=_
  rw [ray_int (by positivity),←intervalIntegral.integral_add_adjacent_intervals (b:=π) (c.intervalIntegrable ..) (c.intervalIntegrable ..),j'];ring
theorem quadratic:(∫φ,|sin φ|^7*cos φ^2 ∂ray (2*π))=64/315:=by
  have e (x:ℝ):|sin x|^7*cos x^2=|sin x|^7-|sin x|^9:=by
    rw [show (9:ℕ)=7+2 by decide,pow_add,sq_abs,cos_sq'];ring
  have i (n:ℕ):Integrable (fun φ:ℝ=>|sin φ|^n) (ray (2*π)):=ci (by positivity) (by fun_prop)
  simp_rw [e];rw [integral_sub (i 7) (i 9),absolute_area,sine9];norm_num
set_option maxHeartbeats 650000 in
theorem inner_eq (θ ρ:ℝ):inner θ ρ=
    (64/35)*(1-cos θ^2*cos ρ^2)-(64/315)*sin θ^2*sin ρ^2:=by
  have e (x:ℝ): |sin x|^7*(1-angle θ x ρ^2)=
    (1-cos θ^2*cos ρ^2)*|sin x|^7-
    (2*cos θ*cos ρ*sin θ*sin ρ)*(|sin x|^7*cos x)-
    (sin θ^2*sin ρ^2)*(|sin x|^7*cos x^2):=by unfold angle;ring
  have i:Integrable (fun φ:ℝ=>|sin φ|^7) (ray (2*π)):=ci (by positivity) ((continuous_sin.abs.pow 7).continuousOn)
  have j:Integrable (fun φ:ℝ=>|sin φ|^7*cos φ) (ray (2*π)):=ci (by positivity) (((continuous_sin.abs.pow 7).mul continuous_cos).continuousOn)
  have k:Integrable (fun φ:ℝ=>|sin φ|^7*cos φ^2) (ray (2*π)):=ci (by positivity) (((continuous_sin.abs.pow 7).mul (continuous_cos.pow 2)).continuousOn)
  let c:=1-cos θ^2*cos ρ^2
  let d:=2*cos θ*cos ρ*sin θ*sin ρ
  let g:=sin θ^2*sin ρ^2
  have t₁:=integral_sub ((i.const_mul c).sub (j.const_mul d)) (k.const_mul g)
  have t₂:=integral_sub (i.const_mul c) (j.const_mul d)
  simp only [Pi.sub_apply] at t₁ t₂
  unfold inner;simp_rw [e];rw [t₁,t₂];dsimp only [c,d,g]
  simp only [integral_const_mul,absolute_area,linear,quadratic];ring
def sk (k:ℕ):ℝ:=∫x,sin x^k ∂ray π
theorem outer_eq (k:ℕ)(ρ:ℝ):outer k ρ=(64/35)*(1-cos ρ^2)*sk k+
    (64/35*cos ρ^2-64/315*sin ρ^2)*sk (k+2):=by
  have e (x:ℝ):sin x^k*inner x ρ=(64/35*(1-cos ρ^2))*sin x^k+
      (64/35*cos ρ^2-64/315*sin ρ^2)*sin x^(k+2):=by
    rw [inner_eq,cos_sq',pow_add];ring
  unfold outer;simp_rw [e];rw [integral_add (ci pi_pos.le (by fun_prop)) (ci pi_pos.le (by fun_prop))]
  simp only [integral_const_mul,sk]
theorem sks:sk 6=5*π/16 ∧ sk 8=35*π/128 ∧ sk 10=63*π/256 ∧ sk 12=231*π/1024:=by
  unfold sk;simp only [ray_int pi_pos.le]
  rw [show 6=2*3 by decide,show 8=2*4 by decide,show 10=2*5 by decide,show 12=2*6 by decide,
    integral_sin_pow_even,integral_sin_pow_even,integral_sin_pow_even,integral_sin_pow_even]
  norm_num [prod_range_succ];constructor <;>(try constructor) <;>(try constructor) <;>ring
theorem angles (ρ:ℝ):
    outer 6 ρ=π*(65-2*cos ρ^2)/126 ∧ outer 8 ρ=9*π/20 ∧ outer 10 ρ=π*(97+2*cos ρ^2)/240:=by
  obtain ⟨a,b,c,d⟩:=sks
  simp only [outer_eq,show 6+2=8 by decide,show 8+2=10 by decide,show 10+2=12 by decide,a,b,c,d]
  rw [show sin ρ^2=1-cos ρ^2 by linarith [sin_sq_add_cos_sq ρ]]
  constructor <;>(try constructor) <;>ring
#print axioms angles
end
end AdS4CFT3.MellinFlatHigherMoments
