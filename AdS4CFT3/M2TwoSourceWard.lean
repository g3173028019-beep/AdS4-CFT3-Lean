import AdS4CFT3.M2MassiveRadial
/-! # Nonabelian Ward for the actual two-source Fredholm integral in the full strip
The complex FI character is not assumed bounded when Im t ≠ 0. The shifted sech
one-particle tails dominate all polynomial insertions strictly inside the strip. -/
namespace AdS4CFT3.M2TwoSourceWard
noncomputable section
open Finset MeasureTheory Real MvPolynomial M2RankThreeMeasure M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2AllRankMomentMap M2ColorTestAlgebra M2NonabelianWard M2MassiveWick M2MassiveRadial
open scoped BigOperators
variable {n:ℕ}
def phase (t:ℂ)(z:Cfg n):ℂ:=Complex.exp (-Complex.I*t*(MassGas.total z))
def slope (t:ℂ):ℂ:= -Complex.I*t
def damp (u:ℝ)(z:Cfg n):ℝ:=exp (-(energyMass u z))
lemma damp_cont (u:ℝ)(n:ℕ):Continuous (@damp n u):=by
  exact continuous_exp.comp (((MassGas.RealMass.delta_cont u 1).comp (continuous_const_smul (2:ℝ))).neg)
lemma damp_pos (u:ℝ)(z:Cfg n):0<damp u z:=exp_pos _
lemma damp_le (u:ℝ)(z:Cfg n):damp u z≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (MassGas.RealMass.delta_nonneg ..))
lemma phase_cont (t:ℂ)(n:ℕ):Continuous (@phase n t):=Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp MassGas.total_cont))
lemma phase_norm (t:ℂ)(z:Cfg n):‖phase t z‖=exp (t.im*MassGas.total z):=by simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
lemma tilt_int {b:ℝ}(hb:|b|<1):Integrable (fun z:Cfg n=>exp (b*MassGas.total z)*weight z):=by
  have f:Integrable (fun x:ℝ=>exp (b*x)*S x):=by
    have h:Integrable (fun x:ℝ=>(8*π)*MassGas.Tilt.particle 1 b (2*x)):=((MassGas.Tilt.particle_int (by decide:0<1) hb).comp_mul_left' (by norm_num:(2:ℝ)≠0)).const_mul _
    apply h.congr;apply Filter.Eventually.of_forall;intro x
    simp [MassGas.Tilt.particle,QuantumGas.weight,QuantumGas.boltz,S,show b*(2*x)/2=b*x by ring,pi_ne_zero];field_simp;ring
  have H:=Integrable.fin_nat_prod (fun _:Fin n=>f)
  apply H.congr;apply Filter.Eventually.of_forall;intro z
  simp [weight,MassGas.total,prod_mul_distrib,←exp_sum,Finset.mul_sum]
def kernel (u:ℝ)(t:ℂ)(F:Cb n)(z:Cfg n):ℂ:=phase t z*((weight z*damp u z*F z:ℝ):ℂ)
lemma absolute (u:ℝ){t:ℂ}(ht:|t.im|<1)(F:Cb n):Integrable (kernel u t F):=by
  apply ((tilt_int (n:=n) ht).mul_const ‖F‖).mono' ((phase_cont t n).mul (Complex.continuous_ofReal.comp ((weight_cont.mul (damp_cont u n)).mul F.continuous))).aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro z
  change ‖phase t z*((weight z*damp u z*F z:ℝ):ℂ)‖≤exp (t.im*MassGas.total z)*weight z*‖F‖
  rw [norm_mul,phase_norm,Complex.norm_real,norm_mul,norm_mul,Real.norm_of_nonneg (weight_pos z).le,Real.norm_of_nonneg (damp_pos u z).le,mul_assoc]
  calc _ ≤ exp (t.im*MassGas.total z)*(weight z*(1*‖F‖)):=by gcongr <;>first |exact (weight_pos z).le|exact damp_le ..|exact F.norm_coe_le_norm _
       _ = _:=by ring
def un (u:ℝ)(t:ℂ)(ht:|t.im|<1):Cb n→ₗ[ℝ]ℂ where
  toFun F:=∫z:Cfg n,kernel u t F z
  map_add' F G:=by
    have e(z:Cfg n):kernel u t (F+G) z=kernel u t F z+kernel u t G z:=by simp [kernel,mul_add]
    simp_rw [e];rw [integral_add (absolute u ht F) (absolute u ht G)]
  map_smul' r F:=by
    have e(z:Cfg n):kernel u t (r • F) z=(r:ℂ)*kernel u t F z:=by simp [kernel,smul_eq_mul];ring
    simp_rw [e];rw [integral_const_mul];rfl
def obs (u:ℝ)(P:Pol n):Pol n→ₗ[ℝ]Cb n:=(LinearMap.mulLeft ℝ (quant P)).comp (bounded u).toLinearMap
lemma obs_eval (u:ℝ)(P Q:Pol n)(z:Cfg n):obs u P Q z=atPoint z P*ev u z Q:=by change quant P z*bounded u Q z=_;rw [point,bounded_ev]
def corrB (u:ℝ)(i:Fin n):Cb n:=(2:ℝ) • (∑j:Fin n,eb i j) - ∑j:Fin n,(mvar u (.inr (i,j))-mvar u (.inr (j,i)))
lemma corrB_eval (u:ℝ)(i:Fin n)(z:Cfg n):corrB u i z=correction u z i:=by
  simp [corrB,correction,row,skewEdge,mvar,shiftedArg,eb,smul_eq_mul] <;>rfl
def flux (u:ℝ)(i:Fin n)(P Q:Pol n):Cb n:=obs u (divP i P) Q+obs u P (shift i Q)+corrB u i*obs u P Q
lemma dphase (t:ℂ)(i:Fin n)(z:Cfg n)(r:ℝ):HasDerivAt (fun v=>phase t (Function.update z i v))
    (slope t*phase t (Function.update z i r)) r:=by
  have h:=((M2RealFIWard.sum_deriv i z r).ofReal_comp.const_mul (slope t)).cexp
  simpa [phase,slope,mul_comm] using h
lemma ddamp (u:ℝ)(i:Fin n)(z:Cfg n)(r:ℝ):HasDerivAt (fun v=>damp u (Function.update z i v))
    ((correction u (Function.update z i r) i)*damp u (Function.update z i r)) r:=by
  convert ((dmass u i z r).neg.exp) using 1 <;>first |rfl | (simp [damp];ring)
lemma real_flux (u:ℝ)(i:Fin n)(P Q:Pol n)(z:Cfg n)(r:ℝ):
    HasDerivAt (fun v=>weight (Function.update z i v)*damp u (Function.update z i v)*obs u P Q (Function.update z i v))
      (weight (Function.update z i r)*damp u (Function.update z i r)*flux u i P Q (Function.update z i r)) r:=by
  convert (((M2RealFIWard.real_deriv P i z r).mul (massive_deriv u i Q z r)).mul (ddamp u i z r)) using 1
  · funext v;simp only [Pi.mul_apply,obs_eval];ring
  · simp only [flux,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,corrB_eval,obs_eval,Pi.mul_apply];ring
theorem ibp (u:ℝ)(t:ℂ)(ht:|t.im|<1)(i:Fin n)(P Q:Pol n):
    un u t ht (flux u i P Q)= -(slope t)*un u t ht (obs u P Q):=by
  let F:=obs u P Q;let D:=flux u i P Q
  have hf:=absolute u ht F;have hd:=absolute u ht D
  have h: (∫z:Cfg n,kernel u t D z+slope t*kernel u t F z)=0:=by
    apply M2RealFIWard.complex_zero i (kernel u t F) _ hf (hd.add (hf.const_mul _))
    intro z r
    change HasDerivAt (fun v=>kernel u t F (Function.update z i v)) (kernel u t D (Function.update z i r)+slope t*kernel u t F (Function.update z i r)) r
    convert (dphase t i z r).mul (real_flux u i P Q z r).ofReal_comp using 1 <;>first |rfl| (simp only [kernel,F,D,Pi.mul_apply];ring)
  rw [integral_add hd (hf.const_mul _),integral_const_mul] at h
  change (∫z:Cfg n,kernel u t D z)= -(slope t)*(∫z:Cfg n,kernel u t F z);linear_combination h
lemma source_der (z:Cfg n)(i:Fin n):atPoint z (divP i (source n))=atPoint z (source n)*score z i:=by
  by_cases hz:Function.Injective z
  · simpa using source_div z hz i (1:Pol n)
  · have h₀:atPoint z (source n)=0:=by simp [source,det_collision z hz]
    rw [h₀,zero_mul];simpa using collision_div z hz i (1:Pol n)
theorem cancellation (u:ℝ){B:Test n}(h:Cov B):obs u (source n) (M2NonabelianWard.residual B)=
    -(∑i:Fin n,flux u i (source n) (val (B i i))):=by
  ext z
  simp only [BoundedContinuousFunction.neg_apply,BoundedContinuousFunction.sum_apply,flux,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.mul_apply,obs_eval,corrB_eval,source_der]
  by_cases hz:Function.Injective z
  · rw [M2MassiveRadial.radial u h z hz,mul_neg,Finset.mul_sum];congr 1
    apply sum_congr rfl;intro i _;unfold sample;ring
  · have h₀:atPoint z (source n)=0:=by simp [source,det_collision z hz]
    simp [h₀]
def localObs (u:ℝ)(t:ℂ)(ht:|t.im|<1):Pol n→ₗ[ℝ]ℂ:=(un u t ht).comp (obs u (source n))
lemma local_ward (u:ℝ)(t:ℂ)(ht:|t.im|<1){B:Test n}(h:Cov B):
    (∑i:Fin n,∑j:Fin n,localObs u t ht (val (mu i j*B j i)))=(slope t-1)*(∑i:Fin n,localObs u t ht (val (B i i))):=by
  have e:=congrArg (un u t ht) (cancellation u h)
  simp only [map_neg,map_sum,ibp,neg_mul,sum_neg_distrib,neg_neg,←Finset.mul_sum] at e
  have eq:localObs u t ht (M2NonabelianWard.residual B)=slope t*(∑i:Fin n,localObs u t ht (val (B i i))):=e
  simp only [M2NonabelianWard.residual,map_add,map_sum] at eq
  linear_combination eq
#print axioms ibp
#print axioms local_ward
lemma phys (d:ℝ)(t:ℂ)(p:Pol n)(x:Cfg n):integrand d t p x=
    (((8*π)⁻¹^n:ℝ):ℂ)*kernel (d/2) t (obs (d/2) (source n) p) (half x):=by
  have sh:(2:ℝ) • half x=x:=by funext i;simp [half]
  have th:MassGas.total (half x)=MassGas.total x/2:=by simp [MassGas.total,half_apply,←Finset.sum_div]
  have ph:phase t (half x)=Complex.exp (-Complex.I*t*(MassGas.total x)/2):=by
    unfold phase;rw [th,Complex.ofReal_div,Complex.ofReal_ofNat];congr 1;ring
  simp only [integrand,MassGas.Double.parts (by decide:0<1),MassGas.RealMass.masked,MassGas.RealMass.delta_a_abs,physical_weight,kernel,ph,damp,energyMass,sh,obs_eval,Complex.ofReal_mul];ring
def jac (n:ℕ):ℂ:=((8*π)⁻¹^n*|((1/2:ℝ)^Module.finrank ℝ (Cfg n))⁻¹|:ℝ)/(n.factorial:ℂ)
lemma raw_scale (d:ℝ)(t:ℂ)(ht:|t.im|<1)(x:E n):raw d t x=jac n*localObs (d/2) t ht (val x):=by
  unfold raw;simp_rw [phys];rw [integral_const_mul]
  change (((8*π)⁻¹^n:ℝ):ℂ)*(∫z:Cfg n,kernel (d/2) t (obs (d/2) (source n) (val x)) ((1/2:ℝ) • z))/_=_
  rw [Measure.integral_comp_smul volume _,Complex.real_smul];simp only [jac,Complex.ofReal_mul]
  change _=(_*_/ _)*(∫z:Cfg n,kernel (d/2) t (obs (d/2) (source n) (val x)) z);ring
/-- The full two-source identity. The real adjoint mass drops out of the gauge character;
the FI source stays. This holds before division by Z, including at actual zeros. -/
theorem actual (d:ℝ)(t:ℂ)(ht:|t.im|<1){B:Test n}(b:Cov B):
    (∑i:Fin n,∑j:Fin n,raw d t (mu i j*B j i))=(-1-Complex.I*t)*(∑i:Fin n,raw d t (B i i)):=by
  simp only [raw_scale d t ht,←Finset.mul_sum,local_ward (d/2) t ht b,slope];ring
theorem actual_normalized (d:ℝ)(t:ℂ)(ht:|t.im|<1)(hz:MassGas.Mixed.fredholm 1 n d t≠0){B:Test n}(b:Cov B):
    (∑i:Fin n,∑j:Fin n,correlation d t hz (mu i j*B j i))=(-1-Complex.I*t)*(∑i:Fin n,correlation d t hz (B i i)):=by
  simp only [correlation,←Finset.sum_div,actual d t ht b];ring
#print axioms actual
#print axioms actual_normalized

end
end AdS4CFT3.M2TwoSourceWard
