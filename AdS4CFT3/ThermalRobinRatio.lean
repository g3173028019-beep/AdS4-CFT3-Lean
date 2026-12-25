import AdS4CFT3.ThermalQuasinormal
import AdS4CFT3.JacobiNorm

/-! Sharp lower bounds for the gamma ratios appearing in the thermal Robin
boundary determinant. Euler's positive beta measure proves both strict growth
in the real shift and uniform control at non-real momenta. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def ratioR (s x:ℝ):ℝ:=Real.Gamma (x+s)/Real.Gamma x
def ratioC (s:ℝ)(z:ℂ):ℂ:=Complex.Gamma (z+(s:ℂ))/Complex.Gamma z
def rbWeight (x s u:ℝ):ℝ:=u^(x-1)*(1-u)^(s-1)
def rbMass (x s:ℝ):ℝ:=Real.Gamma x*Real.Gamma s/Real.Gamma (x+s)
lemma rbMass_pos {x s:ℝ}(X:0<x)(S:0<s):0<rbMass x s:=by unfold rbMass;exact div_pos (mul_pos (Real.Gamma_pos_of_pos X) (Real.Gamma_pos_of_pos S)) (Real.Gamma_pos_of_pos (add_pos X S))
lemma ratioR_pos {s x:ℝ}(S:0<s)(X:0<x):0<ratioR s x:=div_pos (Real.Gamma_pos_of_pos (add_pos X S)) (Real.Gamma_pos_of_pos X)
lemma rbMass_eval {x s:ℝ}(X:0<x)(S:0<s):(∫u in Ioo (0:ℝ) 1,rbWeight x s u)=rbMass x s:=by
  have D:=AdS4CFT3.JacobiNorm.beta_integral X S;rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at D;exact D
lemma rbWeight_int {x s:ℝ}(X:0<x)(S:0<s):IntegrableOn (rbWeight x s) (Ioo 0 1):=Integrable.of_integral_ne_zero (by rw[rbMass_eval X S];exact (rbMass_pos X S).ne')
lemma rbMass_anti {x y s:ℝ}(X:0<x)(H:x<y)(S:0<s):rbMass y s<rbMass x s:=by
  have Y:=X.trans H;have A:=rbWeight_int X S;have B:=rbWeight_int Y S
  have AI:IntervalIntegrable (rbWeight x s) volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (A.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have BI:IntervalIntegrable (rbWeight y s) volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (B.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have D:=intervalIntegral.intervalIntegral_pos_of_pos_on (AI.sub BI) (fun u hu=>show 0<rbWeight x s u-rbWeight y s u from sub_pos.mpr (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt hu.1 hu.2 (by linarith)) (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _))) zero_lt_one
  rw[intervalIntegral.integral_sub AI BI,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,rbMass_eval X S,rbMass_eval Y S] at D;linarith
lemma ratioR_as_beta {x s:ℝ}(X:0<x)(S:0<s):ratioR s x=Real.Gamma s/rbMass x s:=by
  unfold ratioR rbMass;field_simp [(Real.Gamma_pos_of_pos X).ne',(Real.Gamma_pos_of_pos S).ne',(Real.Gamma_pos_of_pos (add_pos X S)).ne']
lemma ratioR_mono {s x y:ℝ}(S:0<s)(X:0<x)(H:x<y):ratioR s x<ratioR s y:=by
  rw[ratioR_as_beta X S,ratioR_as_beta (X.trans H) S];exact div_lt_div_of_pos_left (Real.Gamma_pos_of_pos S) (rbMass_pos (X.trans H) S) (rbMass_anti X H S)
lemma rbMass_zero {s:ℝ}(S:0<s):Tendsto (fun x=>rbMass x s) atTop (𝓝 0):=by
  have T:Tendsto (fun x=>∫u in Ioo (0:ℝ) 1,rbWeight x s u) atTop (𝓝 (∫_ in Ioo (0:ℝ) 1,(0:ℝ))):=by
    apply tendsto_integral_filter_of_dominated_convergence (rbWeight 1 s) _ _ (rbWeight_int zero_lt_one S)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have H:0<u ∧ u<1:=hu
      have A: Tendsto (fun x:ℝ=>u^(x-1)) atTop (𝓝 0):=(tendsto_rpow_atTop_of_base_lt_one u (by linarith [H.1]) H.2).comp (show Tendsto (fun x:ℝ=>x-1) atTop atTop from tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id)
      simpa only[rbWeight,zero_mul] using A.mul_const ((1-u)^(s-1))
    · exact Eventually.of_forall fun x=>by unfold rbWeight;fun_prop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx;filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have H:0<u ∧ u<1:=hu
      rw[rbWeight,rbWeight,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.rpow_pos_of_pos H.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr H.2) _))]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge H.1 H.2.le (by linarith)) (Real.rpow_pos_of_pos (sub_pos.mpr H.2) _).le
  rw[integral_zero] at T;apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using rbMass_eval hx S
lemma ratioR_top {s:ℝ}(S:0<s):Tendsto (ratioR s) atTop atTop:=by
  have H:Tendsto (fun x=>rbMass x s) atTop (𝓝[>]0):=tendsto_nhdsWithin_iff.mpr ⟨rbMass_zero S,(eventually_gt_atTop (0:ℝ)).mono fun _ hx=>rbMass_pos hx S⟩
  have Q:= (tendsto_inv_nhdsGT_zero.comp H).const_mul_atTop (Real.Gamma_pos_of_pos S)
  apply Q.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx;rw[ratioR_as_beta hx S,div_eq_mul_inv];rfl

def unitBeta (z:ℂ)(s u:ℝ):ℂ:=posPower (z-1) u*Complex.ofReal ((1-u)^(s-1))
lemma unitBeta_eval (z:ℂ)(s:ℝ):(∫u in Ioo (0:ℝ) 1,unitBeta z s u)=Complex.betaIntegral z (s:ℂ):=by
  rw[Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];apply setIntegral_congr_fun measurableSet_Ioo;intro u hu
  dsimp only;rw[unitBeta,posPower_cpow _ hu.1,←posPower_real _ (sub_pos.mpr hu.2),posPower_cpow _ (sub_pos.mpr hu.2)];push_cast;rfl
lemma unitBeta_norm (z:ℂ)(s:ℝ){u:ℝ}(H:u∈Ioo 0 1):‖unitBeta z s u‖=rbWeight z.re s u:=by
  rw[unitBeta,norm_mul,posPower_norm _ H.1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr H.2) _)];rfl
lemma beta_mod_bound {z:ℂ}{s:ℝ}(Z:0<z.re)(S:0<s):‖Complex.betaIntegral z (s:ℂ)‖≤rbMass z.re s:=by
  rw[←unitBeta_eval,←rbMass_eval Z S];exact norm_integral_le_of_norm_le (rbWeight_int Z S) (ae_restrict_mem measurableSet_Ioo |>.mono fun _ H=>(unitBeta_norm z s H).le)
lemma ratioC_mod {z:ℂ}{s:ℝ}(Z:0<z.re)(S:0<s):ratioR s z.re≤‖ratioC s z‖:=by
  have NZ:=Complex.Gamma_ne_zero_of_re_pos Z
  have W:0<(z+(s:ℂ)).re:=by simpa only[Complex.add_re,Complex.ofReal_re] using add_pos Z S
  have C:ratioC s z*Complex.betaIntegral z (s:ℂ)=Complex.Gamma (s:ℂ):=by
    unfold ratioC;rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ Z (by simpa using S)];field_simp[NZ,Complex.Gamma_ne_zero_of_re_pos W]
  have N:=congrArg norm C;rw[norm_mul,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos S)] at N
  rw[ratioR_as_beta Z S];apply (div_le_iff₀ (rbMass_pos Z S)).mpr
  rw[←N];exact mul_le_mul_of_nonneg_left (beta_mod_bound Z S) (norm_nonneg _)

#print axioms ratioC_mod
#print axioms ratioR_top
end
end AdS4CFT3.Scalar.Thermal
