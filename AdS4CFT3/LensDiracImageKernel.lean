import AdS4CFT3.LensDiracSupertrace
import AdS4CFT3.LensDiracGrowth
import AdS4CFT3.SignedMellinContinuation
/-! Exact smoothly regularized signed cylinder kernel of each twisted
lens Dirac operator. The trivial deck element has zero supercharacter;
the nontrivial images are nonsingular even at zero cylinder length. -/
noncomputable section
namespace AdS4CFT3.LensDiracImageKernel
open Gravity LensReynolds LensDiracCharacter LensDiracMolien LensDiracSupertrace RPSevenMellinSum
open Asymptotics Filter Set
open scoped Topology BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def x (u:ℝ):ℂ:=(Real.exp (-u):ℂ)
def tail (k:ℕ) [NeZero k] (t:ℤ) (u:ℝ):ℂ:=(1+x u)*images k t (x u)
def kernel (k:ℕ) [NeZero k] (t:ℤ) (u:ℝ):ℂ:=(Real.exp (-(7/2:ℝ)*u):ℂ)*tail k t u
theorem x_smooth:Differentiable ℝ x:=Complex.ofRealCLM.differentiable.comp (Real.differentiable_exp.comp differentiable_neg)
theorem apart {v:ℂ} (hn:‖v‖=1) (he:v≠1) (u:ℝ):1-v*x u≠0:=by
  intro h;have eq:v*x u=1:=(sub_eq_zero.mp h).symm
  have hh:=congrArg norm eq
  rw [norm_mul,hn,one_mul,norm_one] at hh
  have h':x u=1:=by
    change ‖(Real.exp (-u):ℂ)‖=1 at hh
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hh
    unfold x;exact_mod_cast hh
  rw [h',mul_one] at eq;exact he eq

theorem one_image (g:Circle) (t:ℤ):Differentiable ℝ (fun u=>numerator g t*denom g (x u)):=by
  by_cases h:(g:ℂ)=1
  · simp [numerator,h]
  · have hi:(g:ℂ)⁻¹≠1:=by simpa using h
    have h₁ (u:ℝ):1-(g:ℂ)*x u≠0:=apart (Circle.norm_coe g) h u
    have h₂ (u:ℝ):1-(g:ℂ)⁻¹*x u≠0:=apart (by simp) hi u
    have da:Differentiable ℝ (fun u:ℝ=>1-(g:ℂ)*x u):=(differentiable_const _).sub ((differentiable_const _).mul x_smooth)
    have db:Differentiable ℝ (fun u:ℝ=>1-(g:ℂ)⁻¹*x u):=(differentiable_const _).sub ((differentiable_const _).mul x_smooth)
    have pa:Differentiable ℝ (fun u:ℝ=>(1:ℂ)/(1-(g:ℂ)*x u)^4):=(differentiable_const (1:ℂ)).div (da.pow 4) (fun u=>pow_ne_zero 4 (h₁ u))
    have pb:Differentiable ℝ (fun u:ℝ=>(1:ℂ)/(1-(g:ℂ)⁻¹*x u)^4):=(differentiable_const (1:ℂ)).div (db.pow 4) (fun u=>pow_ne_zero 4 (h₂ u))
    unfold denom;exact (differentiable_const (numerator g t)).mul (pa.mul pb)

theorem smooth (k:ℕ) [NeZero k] (t:ℤ):Differentiable ℝ (kernel k t):=by
  have hi:Differentiable ℝ (fun u:ℝ=>images k t (x u)):=by
    unfold images Finset.expect
    exact (Differentiable.fun_sum fun g _=>one_image g.val t).const_smul _
  have h₀:Differentiable ℝ (fun u:ℝ=>(Real.exp (-(7/2:ℝ)*u):ℂ)):=by fun_prop
  exact h₀.mul (((differentiable_const _).add x_smooth).mul hi)

theorem img_at_zero (k:ℕ) [NeZero k] (t:ℤ):ContinuousAt (images k t) 0:=by
  unfold images Finset.expect
  apply ContinuousAt.const_smul
  unfold denom;fun_prop (disch:=norm_num)

theorem decay (k:ℕ) [NeZero k] (t:ℤ):kernel k t =O[atTop] (fun u:ℝ=>Real.exp (-1*u)):=by
  have hx:Tendsto x atTop (𝓝 0):=by
    change Tendsto (Complex.ofReal ∘ (fun u:ℝ=>Real.exp (-u))) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  have ht:Tendsto (tail k t) atTop (𝓝 ((1+(0:ℂ))*images k t 0)):=((tendsto_const_nhds (x:=(1:ℂ))).add hx).mul ((img_at_zero k t).tendsto.comp hx)
  obtain ⟨C,hC⟩:=isBigO_iff.mp (isBigO_const_of_tendsto ht (one_ne_zero:(1:ℝ)≠0))
  apply isBigO_iff.mpr;refine ⟨max C 0,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hC] with u hu hc
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),neg_one_mul]
  simp only [norm_one,mul_one] at hc
  rw [mul_comm (max C 0)];apply mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hc.trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le

theorem series (k:ℕ) [NeZero k] (t:ℤ) {u:ℝ} (hu:0<u):HasSum (fun d:ℕ=>imbalance k t d*(Real.exp (-(mass d*u)):ℂ)) (kernel k t u):=by
  have hz:‖x u‖<1:=by rw [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff];linarith
  have h:=(signed_series k t hz).mul_left ((Real.exp (-(7/2:ℝ)*u)):ℂ)
  convert h using 1
  · funext d
    have e:Real.exp (-(mass d*u))=Real.exp (-(7/2:ℝ)*u)*Real.exp (-u)^d:=by rw [←Real.exp_nat_mul,←Real.exp_add];unfold mass;congr 1;ring
    rw [e,Complex.ofReal_mul,Complex.ofReal_pow];unfold x;ring
  · rfl

def data (k:ℕ) [NeZero k] (t:ℤ):SignedMellinContinuation.Data:={a:=imbalance k t,K:=kernel k t,smooth:=smooth k t,decay:=decay k t,series:=fun _=>series k t,bound:=LensDiracGrowth.absolute k t}

end AdS4CFT3.LensDiracImageKernel
#print axioms AdS4CFT3.LensDiracImageKernel.data
