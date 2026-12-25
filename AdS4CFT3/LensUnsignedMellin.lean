import AdS4CFT3.LensUnsignedSeries
import AdS4CFT3.LensDiracImageKernel
/-! Smooth nonidentity deck images of the unsigned cylinder trace.
The normalized correction is an actual Mellin continuation with zero
value at s=0, not an assumed local heat coefficient. -/
noncomputable section
namespace AdS4CFT3.LensUnsignedMellin
open Gravity LensReynolds LensUnsignedSeries LensDiracCharacter LensDiracMolien LensDiracSupertrace LensDiracBasis RPSevenMellinSum
open Asymptotics Filter Set
open scoped Topology BigOperators
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k
abbrev X:=LensDiracImageKernel.x
def tail (k:ℕ) [NeZero k] (t:ℤ) (u:ℝ):ℂ:=(1-X u)*trimmed k t (X u)/2
def kernel (k:ℕ) [NeZero k] (t:ℤ) (u:ℝ):ℂ:=(Real.exp (-(7/2:ℝ)*u):ℂ)*tail k t u

theorem bounded (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):‖correction k t d‖≤|coefficient d|:=by
  have he:|coefficient d|=(8:ℝ)*(d+6).choose 6:=by
    unfold coefficient;rw [RPSevenDirac.standard];push_cast;simp [abs_mul,abs_pow]
  have a:=LensDiracGrowth.bound k t d false;have b:=LensDiracGrowth.bound k t d true
  have c:sumN k t d≤16*(d+6).choose 6:=by unfold sumN;omega
  have c':(sumN k t d:ℝ)≤16*(d+6).choose 6:=by exact_mod_cast c
  have hk:1≤(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk':0<(k:ℝ):=lt_of_lt_of_le zero_lt_one hk
  have hB:0≤(16:ℝ)*(d+6).choose 6:=by positivity
  have dB:=div_le_self hB hk;have hD:=div_nonneg hB hk'.le
  have z:correction k t d=(((((sumN k t d:ℝ)-16*(d+6).choose 6/(k:ℝ))/2):ℝ):ℂ):=by simp [correction,model]
  rw [z,Complex.norm_real,Real.norm_eq_abs,abs_le,he];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (sumN k t d)]

theorem img_smooth (g:Circle) (t:ℤ):Differentiable ℝ (fun u=>termNum g t*denom g (X u)):=by
  by_cases h:(g:ℂ)=1
  · simp [termNum,h]
  · have hn:numerator g 0≠0:=by unfold numerator;exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ (Circle.coe_ne_zero _))) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))
    have eq:(fun u:ℝ=>termNum g t*denom g (X u))=fun u:ℝ=>(termNum g t/numerator g 0)*(numerator g 0*denom g (X u)):=by funext u;field_simp
    rw [eq];exact (differentiable_const _).mul (LensDiracImageKernel.one_image g 0)
theorem smooth (k:ℕ) [NeZero k] (t:ℤ):Differentiable ℝ (kernel k t):=by
  have hi:Differentiable ℝ (fun u:ℝ=>trimmed k t (X u)):=by
    unfold trimmed Finset.expect;exact (Differentiable.fun_sum fun g _=>img_smooth g.val t).const_smul _
  have h₀:Differentiable ℝ (fun u:ℝ=>(Real.exp (-(7/2:ℝ)*u):ℂ)):=by fun_prop
  exact h₀.mul ((((differentiable_const _).sub LensDiracImageKernel.x_smooth).mul hi).div_const 2)

theorem trim_cont (k:ℕ) [NeZero k] (t:ℤ):ContinuousAt (trimmed k t) 0:=by
  unfold trimmed Finset.expect;apply ContinuousAt.const_smul;unfold denom;fun_prop (disch:=norm_num)
theorem decay (k:ℕ) [NeZero k] (t:ℤ):kernel k t =O[atTop] (fun u:ℝ=>Real.exp (-1*u)):=by
  have hx:Tendsto X atTop (𝓝 0):=by
    change Tendsto (Complex.ofReal ∘ (fun u:ℝ=>Real.exp (-u))) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  have ht:Tendsto (tail k t) atTop (𝓝 (((1:ℂ)-0)*trimmed k t 0/2)):=
    (((tendsto_const_nhds (x:=(1:ℂ))).sub hx).mul ((trim_cont k t).tendsto.comp hx)).div_const 2
  obtain ⟨C,hC⟩:=isBigO_iff.mp (isBigO_const_of_tendsto ht (one_ne_zero:(1:ℝ)≠0))
  apply isBigO_iff.mpr;refine ⟨max C 0,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hC] with u hu hc
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),neg_one_mul]
  simp only [norm_one,mul_one] at hc
  rw [mul_comm (max C 0)];exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hc.trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le
theorem series (k:ℕ) [NeZero k] (t:ℤ) {u:ℝ} (hu:0<u):HasSum (fun d:ℕ=>correction k t d*(Real.exp (-(mass d*u)):ℂ)) (kernel k t u):=by
  have hz:‖X u‖<1:=by rw [X,LensDiracImageKernel.x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff];linarith
  have h:=(corrected k t hz).mul_left ((Real.exp (-(7/2:ℝ)*u)):ℂ)
  convert h using 1
  · funext d
    have e:Real.exp (-(mass d*u))=Real.exp (-(7/2:ℝ)*u)*Real.exp (-u)^d:=by rw [←Real.exp_nat_mul,←Real.exp_add];unfold mass;congr 1;ring
    rw [e,Complex.ofReal_mul,Complex.ofReal_pow];unfold X LensDiracImageKernel.x;ring
  · rfl
theorem at_zero (k:ℕ) [NeZero k] (t:ℤ):kernel k t 0=0:=by simp [kernel,tail,X,LensDiracImageKernel.x]
def data (k:ℕ) [NeZero k] (t:ℤ):SignedMellinContinuation.Data:={a:=correction k t,K:=kernel k t,smooth:=smooth k t,decay:=decay k t,series:=fun _=>series k t,bound:=bounded k t}

end AdS4CFT3.LensUnsignedMellin
#print axioms AdS4CFT3.LensUnsignedMellin.data
