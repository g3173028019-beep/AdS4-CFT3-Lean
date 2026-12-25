import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
/-! # Circular displacement kernel by Abel regularization
Here the circle has total Haar mass one, t=φ/(2π). The physical measure dφ
has total mass 2π. The counterterm scheme is fixed by the Abel limit of
the even analytic kernel; it kills both global dilation and translation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk.Fourier
open AddCircle Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology
abbrev T:=AddCircle (1:ℝ)
def ch (k:ℤ)(t:T):ℂ:=AddCircle.fourier k t
lemma ch_norm(k:ℤ)(t:T):‖ch k t‖=1:=Circle.norm_coe _
lemma ch_pow(k:ℤ)(m:ℕ)(t:T):ch k t^m=ch (k*(m:ℤ)) t:=by
  induction m with
  | zero=>simp [ch,AddCircle.fourier_zero]
  | succ m h=>rw [pow_succ,h,Nat.cast_succ,mul_add,mul_one];exact AddCircle.fourier_add.symm
def A(a:ℝ)(j:ℕ):ℝ:=((j+3).choose 3:ℝ)*a^(j+2)
def hKernel(a:ℝ)(k:ℤ)(t:T):ℂ:=let z:ℂ:=a*ch k t;z^2/(1-z)^4
def evenKernel(a:ℝ)(t:T):ℂ:=(1/2:ℂ)*(hKernel a 1 t+hKernel a (-1) t)
lemma summableA {a:ℝ}(ha:0≤a)(h1:a<1):Summable (A a):=by
  have h:= (hasSum_choose_mul_geometric_of_norm_lt_one 3 (r:=a) (by simpa [Real.norm_eq_abs,abs_of_nonneg ha] using h1)).mul_right (a^2)
  apply h.summable.congr;intro j;unfold A;rw [pow_add];ring
lemma expansion {a:ℝ}(ha:0≤a)(h1:a<1)(k:ℤ)(t:T):
    HasSum (fun j:ℕ=>ch (k*((j:ℤ)+2)) t*(A a j:ℂ)) (hKernel a k t):=by
  let z:ℂ:=(a:ℂ)*ch k t
  have hz:‖z‖<1:=by simpa [z,norm_mul,ch_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using h1
  have h:=(hasSum_choose_mul_geometric_of_norm_lt_one 3 hz).mul_right (z^2)
  convert h using 1
  · ext j;rw [show (j:ℤ)+2=((j+2:ℕ):ℤ) by push_cast;ring,←ch_pow]
    unfold A;push_cast;unfold z;rw [mul_pow,mul_pow,pow_add,pow_add];ring
  · unfold hKernel;ring
lemma ch_cont(k:ℤ):Continuous (ch k):=(AddCircle.fourier k).continuous
lemma interior {a:ℝ}(ha:0≤a)(h1:a<1)(k:ℤ)(t:T):1-(a:ℂ)*ch k t≠0:=by
  intro h;have v:=congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,ch_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at v
  linarith
lemma kernel_cont {a:ℝ}(ha:0≤a)(h1:a<1)(k:ℤ):Continuous (hKernel a k):=by
  have c:Continuous (fun t:T=>(a:ℂ)*ch k t):=continuous_const.mul (ch_cont k)
  exact (c.pow 2).div ((continuous_const.sub c).pow 4) (fun t=>pow_ne_zero 4 (interior ha h1 k t))
/-- Project an absolutely convergent one-sided expansion with actual normalized Haar integral. -/
lemma project {a:ℝ}(ha:0≤a)(h1:a<1)(k e:ℤ):
    AddCircle.fourierCoeff (hKernel a k) e=∑'j:ℕ,if k*((j:ℤ)+2)=e then (A a j:ℂ) else 0:=by
  let term(t:T)(j:ℕ):ℂ:=ch (-e) t*(ch (k*((j:ℤ)+2)) t*(A a j:ℂ))
  have integral(j:ℕ):(∫t:T,term t j ∂haarAddCircle)=(if k*((j:ℤ)+2)=e then (A a j:ℂ) else 0):=by
    rw [show (∫t:T,term t j ∂haarAddCircle)=AddCircle.fourierCoeff (fun t:T=>(A a j:ℂ)*AddCircle.fourier (k*((j:ℤ)+2)) t) e by
      unfold AddCircle.fourierCoeff term ch;apply integral_congr_ae;filter_upwards with t;simp only [smul_eq_mul];ring,
      AddCircle.fourierCoeff_const_mul,AddCircle.fourierCoeff_fourier,Pi.single_apply]
    split_ifs <;> simp_all
  calc AddCircle.fourierCoeff (hKernel a k) e=∫t:T,∑'j:ℕ,term t j ∂haarAddCircle:=by
        unfold AddCircle.fourierCoeff;apply integral_congr_ae;filter_upwards with t
        exact ((expansion ha h1 k t).mul_left (ch (-e) t)).tsum_eq.symm
       _=∑'j:ℕ,∫t:T,term t j ∂haarAddCircle:=by
        symm;apply integral_tsum_of_summable_integral_norm
        · intro j;apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
          exact (ch_cont (-e)).mul ((ch_cont _).mul continuous_const)
        · convert summableA ha h1 using 1;ext j
          have hA:0≤A a j:=by unfold A;positivity
          simp [term,norm_mul,ch_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
       _=_:=by simp_rw [integral]
lemma even_coeff {a:ℝ}(ha:0≤a)(h1:a<1)(e:ℤ):
    AddCircle.fourierCoeff (evenKernel a) e=
    (1/2:ℂ)*((∑'j:ℕ,if (j:ℤ)+2=e then (A a j:ℂ) else 0)+(∑'j:ℕ,if -((j:ℤ)+2)=e then (A a j:ℂ) else 0)):=by
  unfold evenKernel;rw [AddCircle.fourierCoeff_const_mul]
  have s:=congrFun (AddCircle.fourierCoeff_add
    ((kernel_cont ha h1 1).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((kernel_cont ha h1 (-1)).integrable_of_hasCompactSupport (.of_compactSpace _))) e
  change AddCircle.fourierCoeff (hKernel a 1+hKernel a (-1)) e=_ at s
  change (1/2:ℂ)*AddCircle.fourierCoeff (hKernel a 1+hKernel a (-1)) e=_
  rw [s];simp [project ha h1]
def weight(n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)^2-1)/12
lemma even_symm {a:ℝ}(ha:0≤a)(h1:a<1)(e:ℤ):
    AddCircle.fourierCoeff (evenKernel a) (-e)=AddCircle.fourierCoeff (evenKernel a) e:=by
  rw [even_coeff ha h1,even_coeff ha h1]
  simp_rw [show ∀j:ℕ,((j:ℤ)+2= -e)↔ -((j:ℤ)+2)=e by intro j;omega,
    show ∀j:ℕ,(-((j:ℤ)+2)= -e)↔(j:ℤ)+2=e by intro j;omega];ring
lemma choose3(n:ℕ):6*(((n+3).choose 3):ℝ)=((n:ℝ)+1)*(n+2)*(n+3):=by
  have h:6*((n+3).choose 3)=(n+1)*(n+2)*(n+3):=by
    simpa [Nat.descFactorial_succ,Nat.factorial_succ,mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose (n+3) 3).symm
  exact_mod_cast h
theorem spectrum {a:ℝ}(ha:0≤a)(h1:a<1)(n:ℕ):
    AddCircle.fourierCoeff (evenKernel a) (n:ℤ)=(↑(a^n*weight n):ℂ):=by
  rw [even_coeff ha h1]
  simp_rw [if_neg ((show ∀j:ℕ,-((j:ℤ)+2)≠(n:ℤ) by intro j;omega) _)];simp only [tsum_zero,add_zero]
  cases n with
  | zero=>simp_rw [if_neg ((show ∀j:ℕ,(j:ℤ)+2≠((0:ℕ):ℤ) by intro j;omega) _)];simp [weight]
  | succ n=>cases n with
    | zero=>simp_rw [if_neg ((show ∀j:ℕ,(j:ℤ)+2≠((1:ℕ):ℤ) by intro j;omega) _)];norm_num [weight]
    | succ m=>
      simp_rw [show ∀j:ℕ,((j:ℤ)+2=(m.succ.succ:ℤ))↔j=m by intro j;omega];rw [tsum_ite_eq]
      calc (1/2:ℂ)*(A a m:ℂ)=((1/2*A a m:ℝ):ℂ):=by push_cast;ring
           _=_:=by
             congr 1;unfold A weight;push_cast
             have H:(((m+3).choose 3):ℝ)=((m:ℝ)+1)*(m+2)*(m+3)/6:=by linarith [choose3 m]
             rw [H];ring
end AdS4CFT3.Renyi.Disk.Fourier
