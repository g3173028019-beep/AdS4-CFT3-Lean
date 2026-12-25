import AdS4CFT3.RPSevenDirac
import Mathlib.Analysis.SpecificLimits.Normed
/-! Signed cylinder trace for the two spin structures on RP⁷. It is a
sum over the polynomial Dirac-mode multiplicities proved in the preceding
module. Both the convergent trace and its Abel limit are derived, rather
than reading a tabulated eta value. -/
noncomputable section
namespace AdS4CFT3.RPSevenCylinderTrace
open RPSevenDirac Filter Set
open scoped Topology

theorem geometric (x:ℝ) (h:‖x‖<1):HasSum (fun d=>(signed 0 d:ℝ)*x^d) (-8/(1+x)^7):=by
  have hm:‖-x‖<1:=by simpa using h
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 6 hm).mul_left (-8)
  convert H using 1
  · funext d;rw [standard];push_cast;rw [←neg_one_mul x,mul_pow];ring
  · rw [sub_neg_eq_add];ring

theorem cylinder (R t:ℝ) (hR:0<R) (ht:0<t):HasSum
    (fun d:ℕ=>(signed 0 d:ℝ)*Real.exp (-((d:ℝ)+7/2)*t/R))
    (-8*Real.exp (-(7/2:ℝ)*t/R)/(1+Real.exp (-t/R))^7):=by
  have h:‖Real.exp (-t/R)‖<1:=by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff];exact div_neg_of_neg_of_pos (neg_neg_of_pos ht) hR
  have H:=(geometric _ h).mul_right (Real.exp (-(7/2:ℝ)*t/R))
  convert H using 1
  · funext n;rw [mul_assoc,←Real.exp_nat_mul,←Real.exp_add];congr 2;ring
  · ring

theorem opposite (R t:ℝ) (hR:0<R) (ht:0<t):HasSum
    (fun d:ℕ=>(signed 1 d:ℝ)*Real.exp (-((d:ℝ)+7/2)*t/R))
    (8*Real.exp (-(7/2:ℝ)*t/R)/(1+Real.exp (-t/R))^7):=by
  convert (cylinder R t hR ht).neg using 1
  · funext d;rw [alternate,Int.cast_neg];ring
  · ring

def trace (q:ℤ) (R t:ℝ):ℝ:=∑' d:ℕ,(signed q d:ℝ)*Real.exp (-((d:ℝ)+7/2)*t/R)

theorem abel_limit (R:ℝ) (hr:0<R):
    Tendsto (trace 0 R) (𝓝[>]0) (𝓝 (-1/16:ℝ)) ∧ Tendsto (trace 1 R) (𝓝[>]0) (𝓝 (1/16:ℝ)):=by
  have H (a:ℝ):Continuous fun t:ℝ=>a*Real.exp (-(7/2:ℝ)*t/R)/(1+Real.exp (-t/R))^7:=by
    have h₁ : Continuous (fun t:ℝ=>a*Real.exp (-(7/2:ℝ)*t/R)):=by fun_prop
    have h₂ : Continuous (fun t:ℝ=>(1+Real.exp (-t/R))^7):=by fun_prop
    exact h₁.div h₂ (fun t=>pow_ne_zero _ (ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))
  constructor
  · have e:=((H (-8)).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    suffices Tendsto (trace 0 R) (𝓝[>]0) (𝓝 ((-8:ℝ)*Real.exp (-(7/2:ℝ)*0/R)/(1+Real.exp (-0/R))^7)) by norm_num at this ⊢; exact this
    apply e.congr';filter_upwards [self_mem_nhdsWithin] with t ht;exact (cylinder R t hr ht).tsum_eq.symm
  · have e:=((H 8).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    suffices Tendsto (trace 1 R) (𝓝[>]0) (𝓝 ((8:ℝ)*Real.exp (-(7/2:ℝ)*0/R)/(1+Real.exp (-0/R))^7)) by norm_num at this ⊢; exact this
    apply e.congr';filter_upwards [self_mem_nhdsWithin] with t ht;exact (opposite R t hr ht).tsum_eq.symm

end AdS4CFT3.RPSevenCylinderTrace
#print axioms AdS4CFT3.RPSevenCylinderTrace.abel_limit

