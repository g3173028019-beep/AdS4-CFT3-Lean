import AdS4CFT3.SphereFlowCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! Summing the actual discrete S³ half-integer resolvent, including the
removable point ν=1/2. The finitely shifted Mittag--Leffler sum retains its
moving endpoint and only then sends the cutoff to infinity. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

def dropDensity (s:ℝ):ℝ:=if s=1/2 then 1/12 else π/6*s*(1/4-s^2)*tan (π*s)
def finiteSlope (m:ℕ)(s:ℝ):ℝ:=s^2/3+∑k∈Finset.range m,remSlope (halfLevel k) s

private def cotPair (x:ℝ)(k:ℕ):ℝ:=1/(x-((k:ℝ)+1))+1/(x+((k:ℝ)+1))

private theorem cot_real_limit {x:ℝ}(H:(x:ℂ)∈Complex.integerComplement):
    Tendsto (fun n:ℕ=>∑k∈Finset.range n,cotPair x k) atTop (𝓝 (π*cot (π*x)-1/x)):=by
  rw[←tendsto_ofReal_iff]
  simpa only[Function.comp_apply,Complex.ofReal_sum,cotPair,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_cot,cotTerm] using (tendsto_logDeriv_euler_cot_sub H)

private theorem halfInteger_not_integer {s:ℝ}(hs:0<s)(hS:s<1)(hx:s≠1/2):((s+1/2:ℝ):ℂ)∈Complex.integerComplement:=by
  rw[Complex.mem_integerComplement_iff];rintro ⟨n,en⟩
  have E:((n:ℤ):ℝ)=s+1/2:=by simpa using congrArg Complex.re en
  have a:0<(n:ℝ):=by linarith
  have b:(n:ℝ)<2:=by linarith
  have an:(0:ℤ)<n:=by exact_mod_cast a
  have bn:n<(2:ℤ):=by exact_mod_cast b
  have nn:n=1:=by omega
  rw[nn] at E;norm_num at E;apply hx;linarith

private theorem shifted_sum (x:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(1/(x-((k:ℝ)+2))+1/(x+((k:ℝ)+1))))=
    (∑k∈Finset.range N,cotPair x k)-1/(x-1)+1/(x-((N:ℝ)+1)):=by
  induction N with
  | zero=>simp
  | succ n ih=>rw[Finset.sum_range_succ,Finset.sum_range_succ,ih];unfold cotPair;push_cast;rw[show (n:ℝ)+1+1=(n:ℝ)+2 by ring];ring

private theorem moving_edge (x:ℝ):Tendsto (fun n:ℕ=>1/(x-((n:ℝ)+1))) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>(n:ℝ)+(1-x)) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have V:=(tendsto_inv_atTop_zero.comp H).neg
  apply (show Tendsto (fun n:ℕ=> -((n:ℝ)+(1-x))⁻¹) atTop (𝓝 0) by simpa using V).congr
  intro n;rw[show x-((n:ℝ)+1)= -((n:ℝ)+(1-x)) by ring,one_div,inv_neg]

theorem finiteSlope_half {N:ℕ}:finiteSlope N (1/2)=1/12:=by norm_num[finiteSlope,remSlope]
theorem finiteSlope_zero {N:ℕ}:finiteSlope N 0=0:=by simp[finiteSlope,remSlope]

/-- The full-window physical derivative, including its separately computed
value 1/12 at the removable pole. -/
theorem finiteSlope_limit {s:ℝ}(hs:0≤s)(hS:s<1):
    Tendsto (fun N=>finiteSlope N s) atTop (𝓝 (dropDensity s)):=by
  by_cases zero:s=0
  · subst s;simpa[finiteSlope_zero,dropDensity] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop:Filter ℕ)))
  by_cases half:s=1/2
  · subst s;simp only[finiteSlope_half,dropDensity,if_pos rfl];exact tendsto_const_nhds
  let x:=s+1/2
  let w:= -s*(1/4-s^2)/6
  have hp:0<s:=lt_of_le_of_ne hs (Ne.symm zero)
  have hc:=cot_real_limit (halfInteger_not_integer hp hS half)
  have hq:0<x:=by dsimp[x];linarith
  have hq1:x-1≠0:=by unfold x;intro h;apply half;linarith
  have W (k:ℕ):remSlope (halfLevel k) s=w*(1/(x-((k:ℝ)+2))+1/(x+((k:ℝ)+1))):=by
    have a:0<halfLevel k-s:=by unfold halfLevel;linarith[Nat.cast_nonneg (α:=ℝ) k]
    have b:0<halfLevel k+s:=by unfold halfLevel;linarith[Nat.cast_nonneg (α:=ℝ) k]
    rw[show x-((k:ℝ)+2)= -(halfLevel k-s) by unfold x halfLevel;ring,show x+((k:ℝ)+1)=halfLevel k+s by unfold x halfLevel;ring]
    unfold w remSlope;rw[sq_sub_sq];field_simp[a.ne',b.ne'] <;> ring
  have E (N:ℕ):finiteSlope N s=s^2/3+w*((∑k∈Finset.range N,cotPair x k)-1/(x-1)+1/(x-((N:ℝ)+1))):=by
    unfold finiteSlope;simp_rw[W];rw[←Finset.mul_sum,shifted_sum]
  have S:Tendsto (fun N:ℕ=>(∑k∈Finset.range N,cotPair x k)-1/(x-1)+1/(x-((N:ℝ)+1))) atTop (𝓝 (π*cot (π*x)-1/x-1/(x-1))):=by
    simpa only[add_zero] using (hc.sub_const (1/(x-1))).add (moving_edge x)
  have Q:cot (π*x)= -tan (π*s):=by unfold x;rw[show π*(s+1/2)=π*s+π/2 by ring,cot_eq_cos_div_sin,cos_add_pi_div_two,sin_add_pi_div_two,tan_eq_sin_div_cos];ring
  have Z:s^2/3+w*(π*cot (π*x)-1/x-1/(x-1))=dropDensity s:=by
    rw[dropDensity,if_neg half,Q];unfold w;field_simp[hq.ne',hq1];dsimp[x];ring
  rw[←Z];exact (((S.const_mul w).const_add (s^2/3)).congr (fun N=>(E N).symm))

theorem dropDensity_pos {s:ℝ}(hs:0<s)(hS:s<1):0<dropDensity s:=by
  by_cases H:s=1/2
  · simp[dropDensity,H]
  rw[dropDensity,if_neg H]
  rcases lt_or_gt_of_ne H with h|h
  · have ts:=tan_pos_of_pos_of_lt_pi_div_two (show 0<π*s by positivity) (show π*s<π/2 by nlinarith [mul_pos pi_pos (sub_pos.mpr h)])
    have a:0<1/4-s^2:=by nlinarith[mul_pos (sub_pos.mpr h) (show 0<1/2+s by linarith)]
    positivity
  · have as:0<sin (π*s):=sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith[mul_pos pi_pos (sub_pos.mpr hS)])
    have ac:cos (π*s)<0:=cos_neg_of_pi_div_two_lt_of_lt (by nlinarith[mul_pos pi_pos (sub_pos.mpr h)]) (by nlinarith[mul_pos pi_pos (sub_pos.mpr hS),pi_pos])
    have atn:tan (π*s)<0:=by rw[tan_eq_sin_div_cos];exact div_neg_of_pos_of_neg as ac
    have a:1/4-s^2<0:=by nlinarith[mul_pos (sub_pos.mpr h) (show 0<s+1/2 by linarith)]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) a) atn

#print axioms finiteSlope_limit
#print axioms dropDensity_pos
end
end AdS4CFT3.Scalar.SphereFlow
