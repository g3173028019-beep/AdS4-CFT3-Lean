import AdS4CFT3.ThermalRobinBand
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Slope

/-! Uniform polynomial lower growth for the true off-axis Euler Γ-ratio.
An integer shift through floor(y) factors incurs at most an exp(−s)
loss; Bohr–Mollerup log-convexity then supplies the sharp growth order.
This avoids postulating uniform complex Stirling error estimates. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma ratioR_power_lower {s x:ℝ}(S:0<s)(X:1<x):(x-1)^s≤ratioR s x:=by
  let u:=x-1;have P:0<u:=sub_pos.mpr X;have Q:0<x:=by linarith
  have W:0<x+s:=add_pos Q S
  have E:u+1=x:=by unfold u;ring
  have H:=Real.convexOn_log_Gamma.slope_mono_adjacent (x:=u) (y:=x) (z:=x+s) P W (by unfold u;linarith) (by linarith)
  simp only[Function.comp_apply] at H
  have F:Real.log (Real.Gamma x)-Real.log (Real.Gamma u)=Real.log u:=by rw[←E,Real.Gamma_add_one P.ne',Real.log_mul P.ne' (Real.Gamma_pos_of_pos P).ne'];ring
  rw[F,show x-u=1 by unfold u;ring,div_one,add_sub_cancel_left] at H
  rw[←Real.log_le_log_iff (Real.rpow_pos_of_pos P _) (ratioR_pos S Q),Real.log_rpow P,ratioR,Real.log_div (Real.Gamma_pos_of_pos W).ne' (Real.Gamma_pos_of_pos Q).ne']
  linarith only [(le_div_iff₀ S).mp H]
lemma vertFactor_lower {s x y:ℝ}(S:0<s)(X:0<x)(Y:0<y):Real.exp (-(s/y))≤vertFactor s x y:=by
  let z:=vertical x y;have N:y≤‖z‖:=by simpa only[z,vertical_im,abs_of_pos Y] using Complex.abs_im_le_norm (vertical x y)
  have T:‖vertical (x+s) y‖≤‖z‖+s:=by rw[←vertical_add];simpa only[z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S] using norm_add_le (vertical x y) (s:ℂ)
  have E:‖z‖+s≤‖z‖*(s/y+1):=by field_simp[Y.ne'];nlinarith only[mul_nonneg S.le (sub_nonneg.mpr N)]
  have P:0<‖vertical (x+s) y‖:=norm_pos_iff.mpr (re_pos_ne (by rw[vertical_re];positivity))
  rw[vertFactor,norm_div,Real.exp_neg,inv_eq_one_div];apply (div_le_div_iff₀ (Real.exp_pos _) P).mpr
  simpa only[one_mul,mul_comm (Real.exp _) ‖z‖] using (T.trans (E.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (norm_nonneg _))))
lemma product_lower {s y:ℝ}(S:0<s)(Y:0<y)(n:ℕ){x:ℝ}(X:0<x):
    Real.exp (-(n:ℝ)*(s/y))≤‖interlaceProd s (vertical x y) n‖:=by
  induction n generalizing x with
  | zero=>simp [interlaceProd]
  | succ n IH=>
    rw[interlace_next,norm_mul,vertical_one,vertical_add,Nat.cast_succ,show -((n:ℝ)+1)*(s/y)= -(s/y)+ -(n:ℝ)*(s/y) by ring,Real.exp_add]
    exact mul_le_mul (vertFactor_lower S X Y) (IH (add_pos X zero_lt_one)) (Real.exp_pos _).le (norm_nonneg _)
lemma ratioC_transverse_lower {s x y:ℝ}(S:0<s)(X:0<x)(Y:4≤y):
    Real.exp (-s)*(y/2)^s≤‖ratioC s (vertical x y)‖:=by
  let n:=⌊y⌋₊;have Y0:0<y:=by linarith
  have N:(n:ℝ)≤y:=Nat.floor_le Y0.le;have NY:y<(n:ℝ)+1:=Nat.lt_floor_add_one y
  have XN:1<x+n:=by linarith
  have E:Real.exp (-s)≤‖interlaceProd s (vertical x y) n‖:=by
    apply le_trans (Real.exp_le_exp.mpr ?_) (product_lower S Y0 n X)
    have V:=mul_le_mul_of_nonneg_right N (div_nonneg S.le Y0.le);field_simp[Y0.ne'] at V ⊢;linarith
  have R:(y/2)^s≤‖ratioC s (vertical (x+n) y)‖:=by
    apply (Real.rpow_le_rpow ((by linarith : 0≤y/2)) (show y/2≤x+n-1 by linarith) S.le).trans
    exact (ratioR_power_lower S XN).trans (by simpa only[vertical_re] using ratioC_mod (z:=vertical (x+n) y) (by rw[vertical_re];linarith) S)
  rw[vertProd_ratio S n X y];exact mul_le_mul E R (Real.rpow_nonneg ((by linarith : 0≤y/2)) _) (norm_nonneg _)
lemma ratioC_normal_lower {s x:ℝ}(S:0<s)(X:2≤x)(y:ℝ):
    (x/2)^s≤‖ratioC s (vertical x y)‖:=by
  apply (Real.rpow_le_rpow (by linarith : 0≤x/2) (show x/2≤x-1 by linarith) S.le).trans
  exact (ratioR_power_lower S (by linarith)).trans (by simpa only[vertical_re] using ratioC_mod (z:=vertical x y) (by rw[vertical_re];linarith) S)
def thermalUVscale (s:ℝ):ℝ:= -mixedPref s*(Real.exp (-s)/(4:ℝ)^s)^2
lemma thermalUVscale_pos {s:ℝ}(S:0<s)(U:s<1):0<thermalUVscale s:=mul_pos (neg_pos.mpr (mixedPref_neg S U)) (sq_pos_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)))
/-- The true Euclidean response grows at least like max(k,γ)^{2s},
uniformly in all directions including large Matsubara and momentum
simultaneously. -/
theorem thermal_UV_growth {s g k:ℝ}(S:0<s)(U:s<1)(G:0≤g)(K:0≤k)(L:8≤max k g):
    thermalUVscale s*(max k g)^(2*s)≤ -euclidRobin s k g:=by
  let x:=abscissa s g;let y:=k/2;let q:=max k g;have X:0<x:=by unfold x abscissa;linarith
  have Q:0<q:=by change 8≤q at L;linarith
  have J:Real.exp (-s)*(q/4)^s≤‖ratioC s (vertical x y)‖:=by
    rcases le_total g k with T|T
    · have E:q=k:=max_eq_left T;change 8≤q at L;rw[E] at L ⊢
      rw[show k/4=y/2 by unfold y;ring];exact ratioC_transverse_lower S X (show 4≤y by unfold y;linarith)
    · have E:q=g:=max_eq_right T;change 8≤q at L;rw[E] at L ⊢
      have H:2≤x:=by unfold x abscissa;linarith
      apply (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith : 0≤g/4) _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr S.le))).trans
      exact (Real.rpow_le_rpow (by linarith) (show g/4≤x/2 by unfold x abscissa;linarith) S.le).trans (ratioC_normal_lower S H y)
  rw[euclidRobin,shifted_vert,neg_mul_eq_neg_mul];change thermalUVscale s*q^(2*s)≤ -mixedPref s*‖ratioC s (vertical x y)‖^2
  rw[thermalUVscale,mul_assoc,show 2*s=s*(2:ℕ) by push_cast;ring,Real.rpow_mul_natCast Q.le,←mul_pow]
  rw[Real.div_rpow Q.le (by norm_num : (0:ℝ)≤4)] at J
  rw[show Real.exp (-s)/4^s*q^s=Real.exp (-s)*(q^s/4^s) by ring]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr J) (neg_nonneg.mpr (mixedPref_neg S U).le)
#print axioms thermal_UV_growth
end
end AdS4CFT3.Scalar.Thermal
