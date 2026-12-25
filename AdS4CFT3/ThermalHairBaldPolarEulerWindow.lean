import AdS4CFT3.ThermalEquation
import AdS4CFT3.ThermalRetarded

/-!
# The exact massless hyperbolic polar Einstein master as an Euler integral

With x=1/r and t=x² the gravitational master divided by its horizon
factor solves Gauss's equation with *fixed* c=1/2. Thus the known Euler
integral controls every compact nonconstant harmonic, including the
small hyperbolic eigenvalues 0<λ<1/4 and λ=1/4. Those modes cannot be
represented by a real principal-series momentum. We prove the positive
Gamma domain and identify the genuine boundary data of this solution;
this file alone does not yet reconstruct the Einstein fields.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Complex Set Filter
open scoped Topology

def rootShift (lam : ℝ) : ℂ :=if lam≤1/4 then (Real.sqrt (1/4-lam):ℂ) else I*(Real.sqrt (lam-1/4):ℂ)
def a (lam : ℝ) (z : ℂ) :=(z+1/2+rootShift lam)/2
def b (lam : ℝ) (z : ℂ) :=(z+1/2-rootShift lam)/2

theorem root_square (lam : ℝ) : (rootShift lam)^2=1/4-(lam:ℂ) :=by
  unfold rootShift
  split_ifs with h
  · rw [←Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h)];push_cast;rfl
  · have h':0≤lam-1/4:=sub_nonneg.mpr (le_of_not_ge h)
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt h'];push_cast;ring

theorem compact_range {lam : ℝ} (lp : 0<lam) : 0≤(rootShift lam).re ∧ (rootShift lam).re<1/2 :=by
  unfold rootShift;split_ifs with h
  · simp only [Complex.ofReal_re]
    exact ⟨Real.sqrt_nonneg _,(Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
  · simp [Complex.mul_re]

theorem products (lam : ℝ) (z : ℂ) :
    a lam z+b lam z=z+1/2 ∧ 4*(a lam z*b lam z)=z*(z+1)+(lam:ℂ) :=by
  dsimp [a,b];constructor
  · ring
  · linear_combination (norm:=ring) -(root_square lam)

theorem parameter_domain {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    0<(a lam z).re ∧ 0<(b lam z).re :=by
  obtain ⟨lo,hi⟩:=compact_range lp
  dsimp [a,b];simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.one_re]
  constructor <;> linarith

def shape (lam : ℝ) (z : ℂ) :=eulerMode (a lam z) (b lam z) (1/2)

theorem horizon_shape {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    shape lam z 1≠0 :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  rw [shape,euler_horizon,Complex.betaIntegral_eq_Gamma_mul_div]
  · apply div_ne_zero
    · exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)) (Complex.Gamma_ne_zero_of_re_pos B)
    · apply Complex.Gamma_ne_zero_of_re_pos;simp;linarith
  · simp;linarith
  · exact B

theorem true_gauss {lam u : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (up : 0<u) :
    (u:ℂ)*(1-u)*deriv (deriv (shape lam z)) u+
      (1/2-(z+3/2)*(u:ℂ))*deriv (shape lam z) u-
      ((z*(z+1)+(lam:ℂ))/4)*shape lam z u=0 :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  have h:=euler_gauss A.le B (by norm_num : (0:ℝ)<1/2) up
  change (u:ℂ)*(1-u)*deriv (deriv (shape lam z)) u+
      (1-((1/2:ℝ):ℂ)-(a lam z+b lam z+1)*(u:ℂ))*deriv (shape lam z) u-
      a lam z*b lam z*shape lam z u=0 at h
  rw [(products lam z).1] at h
  push_cast at h
  linear_combination (norm:=ring) h+((shape lam z u)/4)*(products lam z).2

theorem shape_jets {lam u : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (up : 0<u) :
    DifferentiableAt ℝ (shape lam z) u ∧ DifferentiableAt ℝ (deriv (shape lam z)) u :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  obtain ⟨m,n⟩:=euler_jets A.le B (by norm_num : (0:ℝ)<1/2) up
  exact ⟨m.differentiableAt,n.differentiableAt⟩

def AUV (lam : ℝ) (z : ℂ) :=sourceDatum (a lam z) (b lam z) (1/2)
def BUV (lam : ℝ) (z : ℂ) :=responseDatum (a lam z) (b lam z) (1/2)
def ratio (lam : ℝ) (z : ℂ) :=(Gamma (a lam z)*Gamma (b lam z))/(Gamma (a lam z+1/2)*Gamma (b lam z+1/2))

theorem exact_UV_ratio {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    AUV lam z≠0 ∧ BUV lam z≠0 ∧ AUV lam z/BUV lam z= -(ratio lam z)/2 :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  have s:AUV lam z≠0:=sourceDatum_ne B (by norm_num)
  have h:=beta_quotient A B (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  change BUV lam z/AUV lam z=_ at h
  push_cast at h
  have n : (-(1/2):ℂ)≠0:=by norm_num
  have g:=Complex.Gamma_add_one _ n
  rw [show (-(1/2):ℂ)+1=1/2 by ring] at g
  have ga:=Complex.Gamma_ne_zero_of_re_pos A;have gb:=Complex.Gamma_ne_zero_of_re_pos B
  have ga':=Complex.Gamma_ne_zero_of_re_pos (show 0<(a lam z+1/2).re by simp;linarith)
  have gb':=Complex.Gamma_ne_zero_of_re_pos (show 0<(b lam z+1/2).re by simp;linarith)
  have gp:=Complex.Gamma_ne_zero_of_re_pos (show 0<((1/2):ℂ).re by norm_num)
  have gneg:Gamma (-(1/2):ℂ)= -2*Gamma (1/2):=by linear_combination (norm:=ring) 2*g
  rw [gneg] at h
  have k:BUV lam z/AUV lam z= -2*((Gamma (a lam z+1/2)*Gamma (b lam z+1/2))/(Gamma (a lam z)*Gamma (b lam z))):=by
    rw [h];field_simp [gp,ga,gb] <;> ring
  have t:BUV lam z≠0:=by
    intro e;rw [e,zero_div] at k
    exact (mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero ga' gb') (mul_ne_zero ga gb))) k.symm
  refine ⟨s,t,?_⟩
  unfold ratio
  have invert {A B G H : ℂ} (an : A≠0) (bn : B≠0) (gn : G≠0) (hn : H≠0)
      (E : B/A= -2*(H/G)) : A/B= -(G/H)/2 :=by
    field_simp [an,bn,gn,hn] at E ⊢
    linear_combination (norm:=ring) E
  exact invert s t (mul_ne_zero ga gb) (mul_ne_zero ga' gb') k

#print axioms true_gauss
#print axioms exact_UV_ratio
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
