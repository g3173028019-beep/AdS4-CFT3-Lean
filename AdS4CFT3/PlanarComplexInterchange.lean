import AdS4CFT3.PlanarComplexMoments
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Exchange the frequency series with both radial integrations
This identifies the holomorphic moment operators with the original real-axis
Volterra kernel, including the nonzero boundary-flux integral. -/
noncomputable section
namespace AdS4CFT3.Planar.ComplexMode
open Real Complex Filter Set MeasureTheory DC
open scoped Topology
lemma geometric_interchange {u v:ℝ}(le:u≤v){T:ℕ→ℝ→ℂ}{F:ℝ→ℂ}{g:ℝ→ℝ}{z:ℂ}(r:‖z‖≤1/2)
    (m:∀n,Measurable (T n))(I:IntervalIntegrable g volume u v)(B:∀n t,t∈Ioc u v→‖T n t‖≤g t)
    (E:∀t,t∈Ioc u v→HasSum (fun n:ℕ=>z^n*T n t) (F t)):
    HasSum (fun n:ℕ=>z^n*∫t in u..v,T n t) (∫t in u..v,F t):=by
  have geom:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)
  have h:=intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=volume) (a:=u) (b:=v) (F:=fun n t=>z^n*T n t) (f:=F)
    (fun n t=>(1/2:ℝ)^n*g t) (fun n=>((m n).const_mul _).aestronglyMeasurable)
    (fun n=>ae_of_all _ (fun t h=>by rw [uIoc_of_le le] at h;rw [norm_mul,norm_pow];exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) r n) (B n t h) (norm_nonneg _) (by positivity)))
    (ae_of_all _ (fun t _=>geom.mul_right (g t)))
    (by simp only [tsum_mul_right];exact I.const_mul _) (ae_of_all _ (fun t h=>E t (by simpa only [uIoc_of_le le] using h)))
  simpa only [intervalIntegral.integral_const_mul] using h
def kernelSum(a:ℝ)(z:ℂ)(Y:Space)(v r:ℝ):ℂ:=(weight a v r:ℂ)*Complex.exp (2*z*(lag a v r:ℂ)*I)*DC.lift Y (ray v r)
lemma point_sum{a:ℝ}(ht:a<3)(z:ℂ)(Y:Space)(v r:ℝ):
    HasSum (fun n:ℕ=>(z/(radius a:ℂ))^n*kernel a n Y v r) (kernelSum a z Y v r):=by
  have R:(radius a:ℂ)≠0:=by exact_mod_cast (rad_pos ht).ne'
  let L:ℂ:=(2*radius a*lag a v r:ℝ)*I
  let P:ℂ:=2*z*(lag a v r:ℂ)*I
  have eq:(z/(radius a:ℂ))*L=P:=by dsimp [L,P];push_cast;field_simp [R] <;> ring
  have e:=((NormedSpace.expSeries_div_hasSum_exp P).mul_left (weight a v r:ℂ)).mul_right (DC.lift Y (ray v r))
  rw [←Complex.exp_eq_exp_ℂ] at e
  have k:(fun n:ℕ=>(z/(radius a:ℂ))^n*kernel a n Y v r)=(fun n:ℕ=>(weight a v r:ℂ)*(P^n/(n.factorial:ℂ))*DC.lift Y (ray v r)):=by
    funext n;unfold kernel coeff;rw [←eq,mul_pow];dsimp only [L];ring
  rw [k];exact e
lemma inner_sum{a:ℝ}(ha:0≤a)(ht:a<3){z:ℂ}(hw:‖z/(radius a:ℂ)‖≤1/2)(Y:Space)(v:ℝ):
    HasSum (fun n:ℕ=>(z/(radius a:ℂ))^n*inner a n Y v) (∫r in (0:ℝ)..1,kernelSum a z Y v r):=by
  unfold inner
  apply geometric_interchange (u:=(0:ℝ)) (v:=(1:ℝ)) (z:=z/(radius a:ℂ)) (T:=fun n r=>kernel a n Y v r) (g:=fun r=>(gain a*‖Y‖)*envelope r) (F:=kernelSum a z Y v) zero_le_one hw
  · intro n
    have m:Measurable (fun r:ℝ=>(v,r)):=measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (kernel_m ht n Y).comp m
  · exact env_int.const_mul (gain a*‖Y‖)
  · intro n t h;exact boundk ha ht h n Y v
  · intro r _;exact point_sum ht z Y v r
lemma affine_change(v:ℝ)(J:ℝ→ℂ):((1-v:ℝ):ℂ)*(∫r in (0:ℝ)..1,J (ray v r))=∫t in v..1,J t:=by
  have c:=intervalIntegral.smul_integral_comp_sub_mul (a:=(0:ℝ)) (b:=1) J (1-v) 1
  simpa only [Complex.real_smul,ray,mul_comm (1-v),one_mul,zero_mul,mul_one,mul_zero,sub_zero,sub_sub_cancel] using c
lemma ratio_phase {a v r:ℝ}(hv:v∈Ico (0:ℝ) 1)(hr:r∈Ioc (0:ℝ) 1)(ω:ℝ):
    Complex.exp (2*(ω:ℂ)*(lag a v r:ℂ)*I)=(phase a ω v)⁻¹*phase a ω (ray v r):=by
  obtain ⟨ord,hi⟩:=ray_range hv hr
  have T:ray v r∈Ico (0:ℝ) 1:=⟨hv.1.trans ord,hi⟩
  rw [lag,if_pos ⟨hv,hr⟩,ext,if_pos T,ext,if_pos hv,phase,if_pos hv,phase,if_pos T]
  push_cast;rw [←Complex.exp_neg,←Complex.exp_add];congr 1;ring
lemma true_inner{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space)(v:ℝ):
    (∫r in (0:ℝ)..1,kernelSum a ω Y v r)=Vsource a ω Y v:=by
  by_cases hv:v∈Ico (0:ℝ) 1
  · have z:= (hp ha ht).trans_le (bound ha hv.2.le)
    have np:0<normF a v:=(slope_pos ht).trans_le (lower ht hv.1 hv.2.le)
    let K:ℂ:=(phase a ω v)⁻¹/((zeroMode a v^2*normF a v:ℝ):ℂ)
    have ch:(∫r in (0:ℝ)..1,kernelSum a ω Y v r)=K*(∫r in (0:ℝ)..1,integrand a ω Y (ray v r)):=by
      rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr_ae;apply ae_of_all
      intro r hr;rw [uIoc_of_le zero_le_one] at hr
      unfold kernelSum weight;rw [if_pos hv,ratio_phase hv hr];unfold integrand;dsimp only [K];push_cast;ring
    rw [ch,Vsource,if_pos hv,tail,←affine_change v (integrand a ω Y)];dsimp only [K];rw [fac];push_cast
    field_simp [show (1:ℂ)-(v:ℂ)≠0 by exact_mod_cast (sub_pos.mpr hv.2).ne'] <;> ring
  · simp only [kernelSum,Vsource,weight,if_neg hv,Complex.ofReal_zero,zero_mul,intervalIntegral.integral_zero]
lemma real_flux {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ)(Y:Space):Vsource a ω Y 0=tail a ω Y 0:=by
  norm_num [Vsource,zeroMode]
set_option maxHeartbeats 500000 in
lemma outer_sum {a u ω:ℝ}(ha:0≤a)(ht:a<3)(hu:u∈Icc (0:ℝ) 1)(hw:‖(ω:ℂ)/(radius a:ℂ)‖≤1/2)(Y:Space):
    HasSum (fun n:ℕ=>((ω:ℂ)/(radius a:ℂ))^n*outer a n Y u) (V a ω Y u):=by
  apply geometric_interchange hu.2 hw (fun n=>inner_m ht n Y) (g:=fun _=>(2*gain a)*‖Y‖) intervalIntegrable_const
    (fun n t _=>inner_bound ha ht n Y t)
  intro t _;rw [←true_inner ha ht ω Y t];exact inner_sum ha ht hw Y t
end AdS4CFT3.Planar.ComplexMode
