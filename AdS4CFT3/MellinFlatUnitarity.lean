import AdS4CFT3.MellinFlatReal
/-! # The 11-dimensional two-particle cut with a physical R⁴ tree vertex

Starting from Alday–Chester–Raj, arXiv:2005.07175, Eq. (4.27), compute
the two angular integrals for R|R⁴ and R⁴|R⁴. We keep the Wilson coefficient
and Lorentzian cut orientation visible. Collinear configurations are removed
only after proving they are measure zero. -/
namespace AdS4CFT3.MellinFlatUnitarity
open Real MeasureTheory Set Filter MellinFlatPoleMaster
noncomputable section
def leg (s v:ℝ):= -s/2*(1-v)
def angle (θ φ ρ:ℝ):=cos θ*cos ρ+sin θ*cos φ*sin ρ
def off (s x:ℝ):=x*(s+x)
/-- The massless 11d tree ratio A_R⁴/A_R = η stu/384. -/
def tree (η s x:ℝ):= -η*s*off s x/384
def integrand (s ρ η:ℝ)(double:Bool)(θ φ:ℝ):ℝ:=
  let x:=leg s (cos θ)
  let y:=leg s (-angle θ φ ρ)
  sin θ^8*|sin φ|^7/(s*off s x*off s y)*(if double then tree η s x else 1)*tree η s y
def angular (s ρ η:ℝ)(double:Bool):=∫θ,(∫φ,integrand s ρ η double θ φ ∂ray (2*π)) ∂ray π
theorem off_leg (s v:ℝ):off s (leg s v)= -s^2*(1-v^2)/4:=by unfold off leg;ring
theorem noncoll {θ ρ φ:ℝ}(hθ:θ∈Ioo 0 π)(hρ:ρ∈Ioo 0 π)(hφ:φ∈Ioo 0 (2*π))(hne:φ≠π):
    -1<angle θ φ ρ ∧ angle θ φ ρ<1:=by
  have st:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2;have sr:=sin_pos_of_pos_of_lt_pi hρ.1 hρ.2
  have sf:sin φ≠0:=by
    rcases lt_or_gt_of_ne hne with a|a
    · exact (sin_pos_of_pos_of_lt_pi hφ.1 a).ne'
    · have g:=sin_pos_of_pos_of_lt_pi (show 0<φ-π by linarith) (show φ-π<π by linarith [hφ.2])
      rw [show φ=(φ-π)+π by ring,sin_add_pi];exact neg_ne_zero.mpr g.ne'
  have c:=sin_sq_add_cos_sq φ
  have u:cos φ<1:=by nlinarith [sq_pos_of_ne_zero sf,cos_le_one φ]
  have l:-1<cos φ:=by nlinarith [sq_pos_of_ne_zero sf,neg_one_le_cos φ]
  have e:=lt_of_lt_of_le (mul_lt_mul_of_pos_right u (mul_pos st sr)) (le_refl _)
  have f:=mul_lt_mul_of_pos_right l (mul_pos st sr)
  have b:=neg_one_le_cos (θ+ρ);have a:=cos_le_one (θ-ρ);rw [cos_add] at b;rw [cos_sub] at a
  unfold angle;constructor <;>linarith only [b,a,e,f]
theorem point {s θ ρ φ:ℝ}(hs:0<s)(hθ:θ∈Ioo 0 π)(hρ:ρ∈Ioo 0 π)(hφ:φ∈Ioo 0 (2*π))(hp:φ≠π)(η:ℝ):
    integrand s ρ η false θ φ=η/(96*s^2)*sin θ^6*|sin φ|^7 ∧
    integrand s ρ η true θ φ=η^2*s/384^2*sin θ^8*|sin φ|^7:=by
  obtain ⟨a,b⟩:=noncoll hθ hρ hφ hp
  have prod:0<(1-angle θ φ ρ)*(1+angle θ φ ρ):=mul_pos (by linarith) (by linarith)
  have cy:1-(-angle θ φ ρ)^2≠0:=by nlinarith only [prod]
  have ss:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have cx:1-cos θ^2=sin θ^2:=by linarith [sin_sq_add_cos_sq θ]
  have ey:=off_leg s (-angle θ φ ρ)
  have zy:off s (leg s (-angle θ φ ρ))≠0:=by rw [ey];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hs.ne')) cy) (by norm_num)
  have ex:off s (leg s (cos θ))= -s^2*sin θ^2/4:=by rw [off_leg,cx]
  unfold integrand tree;simp only [Bool.false_eq_true,if_false,if_true,mul_one,ex]
  generalize eu:off s (leg s (-angle θ φ ρ))=Y at zy ⊢
  constructor <;>field_simp [hs.ne',ss.ne',zy] <;>ring
theorem absolute_area:(∫φ,|sin φ|^7 ∂ray (2*π))=64/35:=by
  let f:=fun x:ℝ=>|sin x|^7
  have c:Continuous f:=by fun_prop
  have e:(∫x in 0..π,f x)=∫x in 0..π,sin x^7:=by
    apply intervalIntegral.integral_congr
    intro x hx;rw [uIcc_of_le pi_pos.le] at hx;simp [f,abs_of_nonneg (sin_nonneg_of_mem_Icc hx)]
  have j:=intervalIntegral.integral_comp_add_right (a:=0) (b:=π) f π
  have j':(∫x in π..2*π,f x)=(∫x in 0..π,f x):=by
    simpa only [zero_add,two_mul,f,sin_add_pi,abs_neg] using j.symm
  change (∫x,f x ∂ray (2*π))=_
  rw [ray_int (by positivity),←intervalIntegral.integral_add_adjacent_intervals (b:=π) (c.intervalIntegrable ..) (c.intervalIntegrable ..),j',e,
    show 7=2*3+1 by decide,integral_sin_pow_odd]
  norm_num [Finset.prod_range_succ]
theorem measured {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(η:ℝ):
    angular s ρ η false=η*π/(168*s^2) ∧ angular s ρ η true=η^2*π*s/294912:=by
  have reduce (d:Bool)(f:ℝ→ℝ)(hf:∀θ,θ∈Ioo 0 π→∀φ,φ∈Ioo 0 (2*π)→φ≠π→integrand s ρ η d θ φ=f θ*|sin φ|^7):
      angular s ρ η d=(∫θ,f θ ∂ray π)*(64/35):=by
    unfold angular;rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) π) measurableSet_Ioo] with θ hθ
    rw [←absolute_area,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) (2*π)) measurableSet_Ioo,ae_restrict_of_ae (s:=Ioo (0:ℝ) (2*π)) (volume.ae_ne π)] with φ hφ hp
    exact hf θ hθ φ hφ hp
  have m:=reduce false (fun θ=>η/(96*s^2)*sin θ^6) (fun _ hθ _ hφ hp=>(point hs hθ hρ hφ hp η).1)
  have p:=reduce true (fun θ=>η^2*s/384^2*sin θ^8) (fun _ hθ _ hφ hp=>(point hs hθ hρ hφ hp η).2)
  rw [m,p,integral_const_mul,integral_const_mul,ray_int pi_pos.le,ray_int pi_pos.le,
    show 6=2*3 by decide,show 8=2*4 by decide,integral_sin_pow_even,integral_sin_pow_even]
  norm_num [Finset.prod_range_succ];constructor <;>ring
/-- Disc divided by -i; the sign is the orientation in Eq. (4.27). -/
def cut (s t ρ η:ℝ)(double:Bool):ℝ:=
  (if double then 1 else 2)*s^7*sqrt s*t*(-s-t)/393216*angular s ρ η double
theorem coefficients {s ρ:ℝ}(hs:0<s)(hρ:ρ∈Ioo 0 π)(η t:ℝ):
    cut s t ρ η false = -2*η*π*s^5*sqrt s*t*(s+t)/66060288 ∧
    cut s t ρ η true = -2*η^2*π*s^8*sqrt s*t*(s+t)/231928233984:=by
  obtain ⟨a,b⟩:=measured hs hρ η
  unfold cut;rw [a,b];norm_num;constructor <;>field_simp [hs.ne'] <;>ring
#print axioms measured
#print axioms coefficients
end
end AdS4CFT3.MellinFlatUnitarity
