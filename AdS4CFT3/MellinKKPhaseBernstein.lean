import AdS4CFT3.MellinEvenKKR4Physical
import AdS4CFT3.JacobiNorm
import Mathlib.Analysis.SpecialFunctions.Bernstein
/-! # The exact beta-binomial origin of the even-KK phase-space measure

Prior to multiplication by the spherical-harmonic multiplicity, the
discrete pair of half-Gamma factors is exactly a Beta(3/2,3/2) mixture
of binomial laws. Bernstein's approximation theorem yields convergence
against *every* continuous angular observable, not only individual moments. -/
namespace AdS4CFT3.MellinKKPhaseBernstein
open Finset Real Set Filter MeasureTheory MellinEvenKKConvolution
open scoped unitInterval Topology
noncomputable section
def clamp (x:ℝ):I:=Set.projIcc 0 1 zero_le_one x
theorem clampp {x:ℝ}(h:x∈Set.Icc 0 1): (clamp x:ℝ)=x:=by unfold clamp;rw [Set.projIcc_of_mem _ h]
def kernel (x:ℝ):ℝ:=sqrt x*sqrt (1-x)
def integ (f:C(I,ℝ)):ℝ:=∫x in (0:ℝ)..1,kernel x*f (clamp x)
theorem cont (f:C(I,ℝ)):Continuous (fun x=>kernel x*f (clamp x)):=by
  exact (Real.continuous_sqrt.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).mul
    (f.continuous.comp (continuous_projIcc (h:=zero_le_one)))
theorem lip:LipschitzWith 1 integ:=by
  apply LipschitzWith.of_dist_le_mul;intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,integ]
  rw [←intervalIntegral.integral_sub ((cont f).intervalIntegrable _ _) ((cont g).intervalIntegrable _ _)]
  have z:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun x=>kernel x*f (clamp x)-kernel x*g (clamp x)) (C:=‖f-g‖) (by
      intro x hx;rw [←mul_sub,norm_mul]
      have a:x∈Set.Ioc (0:ℝ) 1:=by simpa using hx
      have h₁:sqrt x≤1:=by simpa using sqrt_le_sqrt a.2
      have h₂:sqrt (1-x)≤1:=by simpa using sqrt_le_sqrt (by linarith [a.1]:1-x≤1)
      have h:‖kernel x‖≤1:=by
        rw [kernel,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        simpa using mul_le_mul h₁ h₂ (sqrt_nonneg _) (by norm_num:0≤(1:ℝ))
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by
        rw [one_mul];exact ContinuousMap.norm_coe_le_norm (f-g) (clamp x)))
  simpa using z
def P (N j:ℕ):ℝ:=(H j:ℝ)*(H (N-j):ℝ)*8/(((N:ℝ)+1)*(N+2))
theorem binomial (N j:ℕ)(hj:j≤N):P N j=8/π*integ (bernstein N j):=by
  let l:=N-j
  have eq:j+l=N:=by dsimp[l];omega
  have b:=JacobiNorm.beta_integral (u:=(j:ℝ)+3/2) (v:=(l:ℝ)+3/2) (by positivity) (by positivity)
  have val:integ (bernstein N j)=(N.choose j:ℝ)*
      (Real.Gamma ((j:ℝ)+3/2)*Real.Gamma ((l:ℝ)+3/2)/Real.Gamma ((j:ℝ)+3/2+(l+3/2))):=by
    rw [←b,←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro x hx
    have h:x∈Set.Icc (0:ℝ) 1:=by simpa using hx
    simp only [kernel,bernstein_apply,clampp h]
    have u (a:ℕ)(s:ℝ)(hs:0≤s):sqrt s*s^a=s^((a:ℝ)+3/2-1):=by
      rw [sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_add_of_nonneg hs (by norm_num) (Nat.cast_nonneg _)]
      congr 1;ring
    rw [←u j x h.1,←u l (1-x) (by linarith [h.2])]
    dsimp [l];ring
  rw [val,MellinEvenKKR4Physical.gh (j+1) (by push_cast;ring),
    MellinEvenKKR4Physical.gh (l+1) (by push_cast;ring),MellinEvenKKR4Physical.gf (N+2)
      (by rw [←eq];push_cast;ring)]
  have c:(N.choose j:ℝ)*(j.factorial:ℝ)*(l.factorial:ℝ)=N.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold P H MellinEvenKKR4Sum.f;push_cast
  rw [show (N+2).factorial=(N+2)*((N+1)*N.factorial) by rw [Nat.factorial_succ (N+1),Nat.factorial_succ]];push_cast
  rw [show N-j=l by rfl]
  field_simp [pi_pos.ne',(show (j.factorial:ℝ)≠0 by positivity),(show (l.factorial:ℝ)≠0 by positivity),
    (show (N.factorial:ℝ)≠0 by positivity),(show (N:ℝ)+1≠0 by positivity),(show (N:ℝ)+2≠0 by positivity)]
  rw [←c];ring_nf <;> rw [sq_sqrt pi_pos.le] <;> ring
def discrete (N:ℕ)(f:C(I,ℝ)):ℝ:=∑j:Fin (N+1),P N j*f (bernstein.z j)
theorem exact_mixture (N:ℕ)(f:C(I,ℝ)):discrete N f=8/π*integ (bernsteinApproximation N f):=by
  unfold discrete
  have b (j:Fin (N+1)):P N j=8/π*integ (bernstein N j):=binomial N j j.is_le
  simp_rw [b,mul_assoc];rw [←mul_sum];congr 1
  unfold integ bernsteinApproximation
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,smul_eq_mul,ContinuousMap.mul_apply,mul_sum]
  rw [intervalIntegral.integral_finsetSum (by
    intro j _;exact (((Real.continuous_sqrt.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)) : Continuous kernel).mul (((bernstein N j).continuous.comp (continuous_projIcc (h:=zero_le_one))).mul continuous_const))).intervalIntegrable _ _)]
  apply sum_congr rfl;intro j _;rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr;intro x hx;ring
theorem weak (f:C(I,ℝ)):Tendsto (fun N=>discrete N f) atTop (𝓝 (8/π*integ f)):=by
  simp only [exact_mixture]
  exact tendsto_const_nhds.mul (lip.continuous.continuousAt.tendsto.comp (bernsteinApproximation_uniform f))
#print axioms weak
end
end AdS4CFT3.MellinKKPhaseBernstein
