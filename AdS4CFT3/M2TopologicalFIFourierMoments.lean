import Mathlib.Analysis.Real.Pi.Bounds
import AdS4CFT3.M2TwoMassLaplaceStrip
import AdS4CFT3.M2AllLevelOriginalTwoMass
/-! # Uniform directional moments of the actual two-mass Fourier integral
Both original ABJM sphere masses are Fourier phases in the integrable
two-copy representation. The following estimates include their unbounded
Cartan moment insertions, not just the bare Cauchy factors. A true
directional Hessian can consequently be evaluated at each finite rank
and level before any strong-coupling limit is taken. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset M2AllRankOrdered
variable {n:ℕ}

def dualTail (q:Vec n):ℝ:=‖dualSingle q‖*exp |total q|
def probe (a b:ℝ)(w:DVec n):ℝ:=a*total w.1+b*total w.2
def pairKernel (a:ℝ)(ρ:Perm n)(w:DVec n):ℂ:=
  dualW w*chars (relFreq a ρ.symm w.1) w.2
def rayTerm (a:ℝ)(ρ:Perm n)(A B:ℝ)(j:ℕ)(u:ℝ)(w:DVec n):ℂ:=
  pairKernel a ρ w*char u (probe A B w)*((probe A B w:ℂ)*Complex.I)^j
def rayMoment (n:ℕ)(a A B:ℝ)(j:ℕ)(u:ℝ):ℂ:=
  ∑ρ:Perm n,sgn ρ*∫w:DVec n,rayTerm a ρ A B j u w

theorem dual_tail_integrable (n:ℕ):Integrable (@dualTail n):=by
  let c:ℝ:=2*π
  let q:ℝ:=1/c
  have cpos:0<c:=by dsimp [c];positivity
  have qpos:0<q:=by dsimp [q];positivity
  have qsmall:q<1/2:=by dsimp [q,c];apply (div_lt_iff₀ (by positivity)).mpr;linarith [pi_gt_three]
  let κ:ℝ:=(1-2*q)*c
  have kp:0<κ:=mul_pos (by linarith) cpos
  have int:Integrable (fun x:ℝ=>2*boltz (κ*x)):=
    ((integrable_comp_mul_left_iff boltz (R:=κ) kp.ne').2 boltz_integrable).const_mul 2
  have nn(x:ℝ):0<boltz x:=inv_pos.mpr (mul_pos (by norm_num) (cosh_pos _))
  have bound(x:ℝ):exp |x| *(fourierWeight x)≤2*boltz (κ*x):=by
    have h:=microscopic_tail_scale q (c*x) qpos.le qsmall
    rw [abs_mul,abs_of_pos cpos,show q*(c*|x|)=|x| by dsimp [q];field_simp [cpos.ne']] at h
    simpa only [fourierWeight,κ,mul_assoc,c] using h
  have H:Integrable (fun x:Vec n=>∏i:Fin n,(2*boltz (κ*x i))):=
    Integrable.fintype_prod (f:=fun (_:Fin n) x=>2*boltz (κ*x)) (fun _=>int)
  have C:Continuous (@dualTail n):=by
    unfold dualTail dualSingle total;fun_prop (disch:=intros;positivity)
  apply H.mono' C.aestronglyMeasurable;apply Filter.Eventually.of_forall;intro x
  have hs:|total x|≤∑i,|x i|:=abs_sum_le_sum_abs x univ
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤dualTail x from mul_nonneg (norm_nonneg _) (exp_pos _).le)]
  calc
    _ ≤ ‖dualSingle x‖*exp (∑i,|x i|):=mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (norm_nonneg _)
    _ = ∏i:Fin n,exp |x i| *fourierWeight (x i):=by
      simp only [dualSingle,norm_prod,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (nn _),fourierWeight,prod_mul_distrib,←Real.exp_sum];ring
    _ ≤ _:=prod_le_prod₀ (fun i _=>mul_nonneg (exp_pos _).le (nn _).le) (fun i _=>bound _)

theorem absolute_ray_bound (A B:ℝ)(j:ℕ):∃C:ℝ,0≤C∧∀a (ρ:Perm n)(u:ℝ)(w:DVec n),
    ‖rayTerm a ρ A B j u w‖≤C*(dualTail w.1*dualTail w.2):=by
  let M:=max |A| |B|
  have lo:0≤M:=(abs_nonneg A).trans (le_max_left _ _)
  refine ⟨M^j*(j.factorial:ℝ),mul_nonneg (pow_nonneg lo j) (by positivity),fun a ρ u w=>?_⟩
  let s:=|total w.1|+|total w.2|
  have sp:0≤s:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  have v:|probe A B w|≤M*s:=by
    calc
      _ ≤ |A*total w.1|+|B*total w.2|:=abs_add_le _ _
      _=|A| *|total w.1|+|B| *|total w.2|:=by rw [abs_mul,abs_mul]
      _≤M*|total w.1|+M*|total w.2|:=add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _=M*s:=by dsimp [s];ring
  have P:s^j≤exp s*(j.factorial:ℝ):=(div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp s sp j)
  have b:|probe A B w| ^j≤M^j*((j.factorial:ℝ)*exp s):=by
    calc
      _≤(M*s)^j:=pow_le_pow_left₀ (abs_nonneg _) v _
      _≤_:=by rw [mul_pow,mul_comm (j.factorial:ℝ)];gcongr
  have expEq:exp s=exp |total w.1| *exp |total w.2|:=exp_add _ _
  simp only [rayTerm,pairKernel,chars,norm_mul,norm_pow,norm_prod,char_norm,prod_const_one,one_mul,mul_one,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,dualW,dualTail]
  calc _≤(‖dualSingle w.1‖*‖dualSingle w.2‖)*(M^j*((j.factorial:ℝ)*exp s)):=
          mul_le_mul_of_nonneg_left b (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       _=_:=by rw [expEq];ring

theorem physical_ray_spatial (a:ℝ)(ρ:Perm n)(A B:ℝ)(j:ℕ)(u:ℝ):Continuous (rayTerm a ρ A B j u):=by
  unfold rayTerm pairKernel probe chars relFreq char total dualW dualSingle;fun_prop

theorem actual_ray_absolute (a:ℝ)(ρ:Perm n)(A B:ℝ)(j:ℕ)(u:ℝ):Integrable (rayTerm a ρ A B j u):=by
  obtain ⟨C,_,bound⟩:=absolute_ray_bound (n:=n) A B j
  have hi:Integrable (fun w:DVec n=>dualTail w.1*dualTail w.2):=by
    rw [Measure.volume_eq_prod];exact (dual_tail_integrable n).mul_prod (dual_tail_integrable n)
  exact (hi.const_mul C).mono' (physical_ray_spatial _ _ _ _ _ _).aestronglyMeasurable
    (.of_forall (bound a ρ u))

theorem physical_ray_first (a:ℝ)(ρ:Perm n)(A B:ℝ)(j:ℕ)(u:ℝ)(w:DVec n):
    HasDerivAt (fun s=>rayTerm a ρ A B j s w) (rayTerm a ρ A B (j+1) u w) u:=by
  have q:=(((hasDerivAt_id' u).mul_const (probe A B w)).ofReal_comp.mul_const Complex.I).cexp
  have h:=(q.const_mul (pairKernel a ρ w)).mul_const (((probe A B w:ℂ)*Complex.I)^j)
  apply h.congr_deriv;simp only [rayTerm,char,pow_succ];push_cast;ring

theorem integrated_directional_moments (a:ℝ)(A B:ℝ)(j:ℕ)(u:ℝ):
    HasDerivAt (rayMoment n a A B j) (rayMoment n a A B (j+1) u) u:=by
  obtain ⟨C,_,bound⟩:=absolute_ray_bound (n:=n) A B (j+1)
  have hi:Integrable (fun w:DVec n=>dualTail w.1*dualTail w.2):=by
    rw [Measure.volume_eq_prod];exact (dual_tail_integrable n).mul_prod (dual_tail_integrable n)
  apply HasDerivAt.fun_sum;intro ρ _
  apply HasDerivAt.const_mul
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t w=>rayTerm a ρ A B j t w) (F':=fun t w=>rayTerm a ρ A B (j+1) t w)
    (s:=Set.univ) (μ:=volume) (bound:=fun w:DVec n=>C*(dualTail w.1*dualTail w.2))
    (univ_mem (f:=𝓝 u)) (.of_forall (fun t=>(physical_ray_spatial a ρ A B j t).aestronglyMeasurable))
    (actual_ray_absolute a ρ A B j u) (physical_ray_spatial a ρ A B (j+1) u).aestronglyMeasurable
    (.of_forall (fun w t _=>bound a ρ t w)) (hi.const_mul C)
    (.of_forall (fun w t _=>physical_ray_first a ρ A B j t w))).2

#print axioms dual_tail_integrable
#print axioms integrated_directional_moments
end AdS4CFT3.MassGas.TwoSource

