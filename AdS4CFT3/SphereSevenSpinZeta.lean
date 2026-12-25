import AdS4CFT3.LensUnsignedSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
/-! The identity deck image: meromorphic continuation of the complete
round S⁷ |Dirac| zeta and an actual proof that it vanishes at zero.
A half-integer Hurwitz zeta of even parity suffices. -/
noncomputable section
namespace AdS4CFT3.SphereSevenSpinZeta
open LensUnsignedSeries RPSevenMellinSum HurwitzZeta
def half : UnitAddCircle:=((1/2:ℝ):UnitAddCircle)
def H (s:ℂ):ℂ:=hurwitzZetaEven half s
def w (n:ℕ):ℂ:=(n:ℂ)+1/2
def P (x:ℂ):ℂ:=(x^6-35/4*x^4+259/16*x^2-225/64)/45
def sphereZ (s:ℂ):ℂ:=(H (s-6)-35/4*H (s-4)+259/16*H (s-2)-225/64*H s)/45

theorem half_sum {s:ℂ} (hs:1<s.re):HasSum (fun n:ℕ=>1/(w n)^s) (H s):=by
  have h:=hasSum_nat_hurwitzZetaEven_of_mem_Icc (show (1/2:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) hs
  convert h using 1
  · funext n;unfold w;push_cast;rw [show (n:ℂ)+1-1/2=(n:ℂ)+1/2 by ring];ring
  · rfl
theorem half_zero:H 0=0:=by
  have hn:half≠0:=by
    apply (AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num : (1/2:ℝ)∈Set.Ico 0 1)).not.mpr;norm_num
  rw [H,hurwitzZetaEven_apply_zero,if_neg hn]
theorem half_negative (j:ℕ):H (-2*((j:ℂ)+1))=0:=hurwitzZetaEven_neg_two_mul_nat_add_one half j
theorem zero:sphereZ 0=0:=by
  have h2:=half_negative 0;have h4:=half_negative 1;have h6:=half_negative 2
  norm_num at h2 h4 h6;unfold sphereZ;simp [half_zero,h2,h4,h6]
theorem regular {s:ℂ} (h1:s≠1) (h3:s≠3) (h5:s≠5) (h7:s≠7):DifferentiableAt ℂ sphereZ s:=by
  have h (c:ℂ) (hc:s-c≠1):DifferentiableAt ℂ (fun z=>H (z-c)) s:=
    (differentiableAt_hurwitzZetaEven half hc).comp s (differentiableAt_id.sub_const c)
  have a:=h 6 (by intro e;apply h7;linear_combination e)
  have b:=h 4 (by intro e;apply h5;linear_combination e)
  have c:=h 2 (by intro e;apply h3;linear_combination e)
  exact (((a.sub (b.const_mul (35/4))).add (c.const_mul (259/16))).sub ((differentiableAt_hurwitzZetaEven half h1).const_mul (225/64))).div_const 45

theorem degeneracy (d:ℕ):P (w (d+3))=model d:=by
  have a:=congrArg (fun j:ℕ=>(j:ℂ)) (Nat.ascFactorial_eq_factorial_mul_choose d 6)
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at a
  unfold P w model;push_cast;linear_combination (1/45:ℂ)*a

theorem shifted_sum {s:ℂ} (hs:7<s.re) (j:ℕ) (hj:j≤6):
    HasSum (fun n:ℕ=>(w n)^j/(w n)^s) (H (s-(j:ℂ))):=by
  have h:1<(s-(j:ℂ)).re:=by
    rw [Complex.sub_re,Complex.natCast_re]
    have he:(j:ℝ)≤6:=by exact_mod_cast hj
    linarith
  convert half_sum h using 1;funext n
  have hn:w n≠0:=by
    intro z;have e:=congrArg Complex.re z;simp [w] at e;linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Complex.cpow_sub s (j:ℂ) hn,Complex.cpow_natCast];simp [div_eq_mul_inv,mul_comm]

theorem series {s:ℂ} (hs:7<s.re):HasSum (fun d:ℕ=>model d*(1/(mass d:ℂ))^s) (sphereZ s):=by
  have h:HasSum (fun n:ℕ=>P (w n)/(w n)^s) (sphereZ s):=by
    have h6:=shifted_sum hs 6 (by decide);have h4:=shifted_sum hs 4 (by decide)
    have h2:=shifted_sum hs 2 (by decide);have h0:=half_sum (s:=s) (by linarith)
    convert (((h6.sub (h4.mul_left (35/4))).add (h2.mul_left (259/16))).sub (h0.mul_left (225/64))).mul_right (1/45) using 1
    · funext n;unfold P;ring
    · unfold sphereZ;norm_num;ring
  have ht:=(hasSum_nat_add_iff' 3).mpr h
  have hz:(∑i∈Finset.range 3,P (w i)/(w i)^s)=0:=by norm_num [Finset.sum_range_succ,w,P]
  rw [hz,sub_zero] at ht;convert ht using 1
  funext d;rw [degeneracy,show w (d+3)=(mass d:ℂ) by unfold w mass;push_cast;ring]
  rw [one_div,Complex.inv_cpow_ofReal_nonneg (mass_pos d).le];ring

end AdS4CFT3.SphereSevenSpinZeta
#print axioms AdS4CFT3.SphereSevenSpinZeta.series
#print axioms AdS4CFT3.SphereSevenSpinZeta.zero
