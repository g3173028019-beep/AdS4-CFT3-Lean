import AdS4CFT3.TwistedVacuumCurvatures
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Positive short-range potential and explicit integrable majorants
The cumulative crossing force is bounded by an exponential *uniformly
right up to either angular wall*. Local angular derivatives are bounded
by a second exponential with the local cosine-clearance constant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Set Filter MeasureTheory
open scoped Topology
def maj:ℝ:=2*Real.pi*Real.exp 1+8
theorem maj_pos:0<maj:=by unfold maj;positivity
theorem ell_exp_bound (s:ℝ){a:ℝ}(ha:angle a):ell s a≤maj*Real.exp (-s):=by
  rcases le_or_gt s 1 with sm|lg
  · have u:ell s a<2*Real.pi:=by unfold ell;linarith [Real.neg_pi_div_two_lt_arctan (Real.sinh s/Real.cos a)]
    have e:1≤Real.exp 1*Real.exp (-s):=by rw [←Real.exp_add];exact Real.one_le_exp (by linarith)
    unfold maj;nlinarith [mul_le_mul_of_nonneg_left e (show 0≤2*Real.pi by positivity),Real.exp_pos (-s)]
  · have ex:=Real.exp_pos s
    have ex2:2≤Real.exp s*Real.exp s:=by rw [←Real.exp_add];linarith [Real.add_one_le_exp (s+s)]
    have he:2*Real.exp (-s)≤Real.exp s:=by
      rw [Real.exp_neg,←div_eq_mul_inv];exact (div_le_iff₀ ex).mpr ex2
    have sh:Real.exp s/4≤Real.sinh s:=by rw [Real.sinh_eq];linarith
    have sh0:0<Real.sinh s:=by linarith
    have c:=Real.cos_pos_of_mem_Ioo ha
    have iv:=Real.arctan_inv_of_pos (div_pos sh0 c)
    rw [inv_div] at iv
    have e:ell s a=2*Real.arctan (Real.cos a/Real.sinh s):=by unfold ell;linarith
    rw [e];have h:=Real.arctan_le_self (div_nonneg c.le sh0.le)
    have d:Real.cos a/Real.sinh s≤4/Real.exp s:=by
      apply (div_le_div_iff₀ sh0 ex).mpr
      linarith [mul_le_mul_of_nonneg_right (Real.cos_le_one a) ex.le]
    have E:8/Real.exp s≤maj*Real.exp (-s):=by
      rw [Real.exp_neg,div_eq_mul_inv];apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ex.le);unfold maj;linarith [mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) Real.pi_pos) (Real.exp_pos 1)]
    linarith [show 2*(4/Real.exp s)=8/Real.exp s by ring]
theorem cross_bound {m a:ℝ}(m0:0<m)(cm:m≤Real.cos a)(ha:angle a)(s:ℝ):|crossK s a|≤(4/m^2)*Real.exp (-s):=by
  have cosh:=Real.cosh_pos s;have c:=Real.cos_pos_of_mem_Ioo ha
  have id:delta s a=Real.cos a^2*Real.cosh s^2+Real.sin a^2*Real.sinh s^2:=by
    unfold delta;linear_combination -(Real.cosh s)^2*(Real.sin_sq_add_cos_sq a)+(Real.sin a)^2*(Real.cosh_sq_sub_sinh_sq s)
  have h20:m^2*Real.cosh s^2≤delta s a:=by
    rw [id];apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    gcongr
  have num:2*|Real.sinh s| * |Real.sin a|≤2*Real.cosh s:=by
    calc
      _≤2*Real.cosh s*1:=by gcongr;exact (Real.abs_sinh_lt_cosh s).le;exact Real.abs_sin_le_one _
      _=_:=mul_one _
  have h:|crossK s a|≤2/(m^2*Real.cosh s):=by
    rw [crossK,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (delta_pos s ha),abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply (div_le_div_iff₀ (delta_pos s ha) (by positivity)).mpr
    calc
      _≤(2*Real.cosh s)*(m^2*Real.cosh s):=mul_le_mul_of_nonneg_right num (by positivity)
      _=2*(m^2*Real.cosh s^2):=by ring
      _≤_:=by linarith
  have ex:=Real.exp_pos s
  have ch:Real.exp s≤2*Real.cosh s:=by rw [Real.cosh_eq];linarith [Real.exp_pos (-s)]
  apply h.trans;rw [Real.exp_neg,←div_eq_mul_inv,div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left ch (sq_nonneg m)]
theorem ell_cont (a:ℝ):Continuous (fun s=>ell s a):=by unfold ell;fun_prop
theorem ell_int (s:ℝ){a:ℝ}(h:angle a):IntegrableOn (fun x=>ell x a) (Ioi s):=by
  apply ((integrableOn_exp_neg_Ioi s).const_mul maj).mono' (ell_cont a).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_pos (ell_pos x h)];exact ell_exp_bound x h)
def potential (s a:ℝ):ℝ:=∫x in Ioi s,ell x a
theorem potential_bounds (s:ℝ){a:ℝ}(ha:angle a):0≤potential s a ∧ potential s a≤maj*Real.exp (-s):=by
  constructor
  · exact integral_nonneg fun x=>(ell_pos x ha).le
  · have H:=integral_mono (ell_int s ha) ((integrableOn_exp_neg_Ioi s).const_mul maj) (fun x=>ell_exp_bound x ha)
    simpa only [potential,integral_const_mul,integral_exp_neg_Ioi] using H
#print axioms potential_bounds
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

