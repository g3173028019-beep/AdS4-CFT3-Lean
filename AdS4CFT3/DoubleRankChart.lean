import AdS4CFT3.TwoSourceOriginal
import AdS4CFT3.MassGasTwoExact
/-! # Actual rank-two canonical integral at two independent real masses
After the certified center/difference Jacobian the shifted interaction
is not the massless tanh² kernel; its denominator retains both roots. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma parts {k n:ℕ} (hk:0<k) (d:ℝ) (t:ℂ) (x:Vec n):
    Mixed.fredIntegrand k d t x=Complex.exp (-Complex.I*t*(total x)/2)*(RealMass.masked |d/2| k x:ℝ):=by
  have H:=Mixed.fred_identity hk 0 d x
  simp [Mixed.fredIntegrand,Mixed.mask,Tilt.maskedMinor,RealMass.masked] at H
  unfold Mixed.fredIntegrand RealMass.masked;push_cast
  linear_combination Complex.exp (-Complex.I*t*(total x)/2)*H
def shape (k:ℕ) (a s t:ℝ):=(sinh (t/k))^2/((cosh (t/k))^2+sinh a^2)/(cosh s+cosh t)
lemma chart {k:ℕ} (hk:0<k) (d s t:ℝ):
    RealMass.masked |d/2| k (Two.xy s t)=Two.scale k/(cosh (d/2))^2*shape k (d/2) s t:=by
  let x:=Two.xy s t
  have hp (f:Fin 2→Fin 2→ℝ):pairProd f=f 0 1:=by simp [pairProd,Finset.prod_filter,Fin.prod_univ_two]
  unfold RealMass.masked;rw [RealMass.delta_a_abs,←RealMass.mask_eq,Two.minor_chart hk]
  unfold Mirror.mask Mirror.pairWeight;rw [hp]
  have he:Mirror.scaled k (Two.xy s t) 0-Mirror.scaled k (Two.xy s t) 1=2*(t/k):=by
    simp [Mirror.scaled,Two.xy];ring
  rw [he];unfold Mirror.h Two.shape shape
  rw [show 2*(t/(k:ℝ))/2=t/k by ring,tanh_eq_sinh_div_cosh]
  have hc:0<(cosh (t/k))^2+sinh (d/2)^2:=by positivity
  have hB:0<1+sinh (d/2)^2*(cosh (t/k)^2)⁻¹:=by positivity
  field_simp [hc.ne',hB.ne',(cosh_pos _).ne',show cosh s+cosh t≠0 by positivity] <;> ring
theorem partition_shape {k:ℕ} (hk:0<k) (d t:ℝ):
    Mixed.fredholm k 2 d (t:ℂ)=((Two.scale k/(cosh (d/2))^2:ℝ):ℂ)*
    (∫s:ℝ,char (-t) s*((∫y:ℝ,shape k (d/2) s y:ℝ):ℂ)):=by
  let F(x:Vec 2):=twist (-t/2) x*(RealMass.masked |d/2| k x:ℝ)
  have he(x:Vec 2):Mixed.fredIntegrand k d (t:ℂ) x=F x:=by
    rw [parts hk];unfold F twist char;push_cast;congr 2;ring
  have hc:Continuous F:=(twist_cont _).mul (Complex.continuous_ofReal.comp (RealMass.masked_cont hk _ _))
  have hi:Integrable F:=by
    apply (RealMass.masked_int hk |d/2| 2).mono' hc.aestronglyMeasurable
    exact .of_forall fun x=>by simp [F,twist_norm,Real.norm_eq_abs,abs_of_nonneg (RealMass.masked_nonneg hk _ _)]
  have h(s y:ℝ):F (Two.xy s y)=((Two.scale k/(cosh (d/2))^2:ℝ):ℂ)*(char (-t) s*(shape k (d/2) s y:ℂ)):=by
    have hh:twist (-t/2) (Two.xy s y)=char (-t) s:=by unfold twist char;congr 3;simp [total,Fin.sum_univ_two,Two.xy];ring
    unfold F;rw [hh,chart hk];push_cast;ring
  unfold Mixed.fredholm;simp_rw [he];rw [Two.center_integral F hi hc];simp_rw [h,integral_const_mul,integral_complex_ofReal]
  norm_num [Nat.factorial] <;> ring
end AdS4CFT3.MassGas.Double
