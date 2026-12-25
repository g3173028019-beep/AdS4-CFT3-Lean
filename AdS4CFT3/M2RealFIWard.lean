import AdS4CFT3.M2NonabelianWard
import AdS4CFT3.RealMassModel
/-! # All real FI parameters: exact nonabelian quantum moment-map identity
The microscopic FI factor is a unit-modulus Fourier character, not a positive
density. Positivity of its *normalization* is established separately via the
checked Fourier-mirror one-mass representation. -/
namespace AdS4CFT3.M2RealFIWard
noncomputable section
open Finset MeasureTheory Real M2GasLoopAlgebra M2GasLoopIBP M2GasLoopIntegral M2GasCenterShift M2AllRankMomentMap M2ColorTestAlgebra M2NonabelianWard
open scoped BigOperators
variable {n:ℕ}
def eta (d:ℝ):ℂ:=(d:ℂ)*Complex.I
def Wt (d:ℝ)(p:Pol n)(z:Cfg n):ℂ:=MassGas.twist d z*((weight z*atPoint z p:ℝ):ℂ)
lemma wt_int (d:ℝ)(p:Pol n):Integrable (Wt d p):=by
  have h:Integrable (fun z:Cfg n=>weight z*atPoint z p):=by simpa only [point] using weighted_int (quant p)
  have c:Continuous (fun z:Cfg n=>atPoint z p):=by simp_rw [←point];exact (quant p).continuous
  apply h.norm.mono' ((MassGas.twist_cont d).mul (Complex.continuous_ofReal.comp (weight_cont.mul c))).aestronglyMeasurable
  exact .of_forall fun z=>by simp [Wt,norm_mul]
lemma sum_deriv (i:Fin n)(z:Cfg n)(r:ℝ):HasDerivAt (fun t=>MassGas.total (Function.update z i t)) 1 r:=by
  have h:=HasDerivAt.fun_sum (u:=@univ (Fin n) _) (fun j _=>coordinate i j z r)
  simpa [MassGas.total,d] using h
lemma twist_deriv (d:ℝ)(i:Fin n)(z:Cfg n)(r:ℝ):HasDerivAt (fun t=>MassGas.twist d (Function.update z i t))
    (eta d*MassGas.twist d (Function.update z i r)) r:=by
  have h:=((((sum_deriv i z r).const_mul d).ofReal_comp).mul_const Complex.I).cexp
  simpa [MassGas.twist,Oscillatory.char,eta,mul_comm,mul_left_comm] using h
lemma real_deriv (p:Pol n)(i:Fin n)(z:Cfg n)(r:ℝ):
    HasDerivAt (fun t=>weight (Function.update z i t)*atPoint (Function.update z i t) p)
        (weight (Function.update z i r)*atPoint (Function.update z i r) (divP i p)) r:=by
  convert (dweight i z r).mul (deriv_eval i p z r) using 1
  simp [divP,t];ring
/-- Real and imaginary componentwise version of the full coordinate-divergence theorem. -/
lemma complex_zero (i:Fin n)(F G:Cfg n→ℂ)(hF:Integrable F)(hG:Integrable G)
    (h:∀z:Cfg n,∀r:ℝ,HasDerivAt (fun t=>F (Function.update z i t)) (G (Function.update z i r)) r):
    (∫z:Cfg n,G z)=0:=by
  apply Complex.ext
  · rw [show (∫z:Cfg n,G z).re=∫z:Cfg n,(G z).re from (integral_re hG).symm]
    exact coordinate_zero i _ _ hF.re hG.re fun z r=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h z r)
  · rw [show (∫z:Cfg n,G z).im=∫z:Cfg n,(G z).im from (integral_im hG).symm]
    exact coordinate_zero i _ _ hF.im hG.im fun z r=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h z r)
theorem FI_ibp (d:ℝ)(p:Pol n)(i:Fin n):
    (∫z:Cfg n,Wt d (divP i p) z)= -(eta d)*(∫z:Cfg n,Wt d p z):=by
  have r:=wt_int d (divP i p);have s:Integrable (fun z=>eta d*Wt d p z):=(wt_int d p).const_mul _
  have h:(∫z:Cfg n,(Wt d (divP i p) z+eta d*Wt d p z))=0:=by
    apply complex_zero i (Wt d p) _ (wt_int d p) (r.add s)
    intro z x
    change HasDerivAt (fun t=>Wt d p (Function.update z i t)) (Wt d (divP i p) (Function.update z i x)+eta d*Wt d p (Function.update z i x)) x
    convert (twist_deriv d i z x).mul (real_deriv p i z x).ofReal_comp using 1 <;>first | rfl | (simp only [Wt,Pi.add_apply,Pi.mul_apply];ring)
  rw [integral_add r s,integral_const_mul] at h;linear_combination h
def un (d:ℝ):Pol n→ₗ[ℝ]ℂ where
  toFun p:=∫z:Cfg n,Wt d p z
  map_add' p q:=by
    have e(z:Cfg n):Wt d (p+q) z=Wt d p z+Wt d q z:=by simp [Wt,map_add,mul_add]
    simp_rw [e];rw [integral_add (wt_int d p) (wt_int d q)]
  map_smul' r p:=by
    have e(z:Cfg n):Wt d (r • p) z=(r:ℂ)*Wt d p z:=by simp [Wt,map_smul,smul_eq_mul];ring
    simp_rw [e];rw [integral_const_mul];rfl
lemma un_radial (d:ℝ){B:Test n}(h:Cov B):
    un d (source n*residual B)=eta d*(∑i:Fin n,un d (source n*val (B i i))):=by
  let p(i:Fin n):=source n*val (B i i)
  have e(z:Cfg n):Wt d (source n*residual B) z= -(∑i:Fin n,Wt d (divP i (p i)) z):=by
    simp [Wt,weighted h,p,Finset.mul_sum]
  change (∫z:Cfg n,Wt d (source n*residual B) z)=_
  simp_rw [e];rw [integral_neg,integral_finsetSum _ fun i _=>wt_int d (divP i (p i))]
  simp only [FI_ibp,neg_mul,Finset.sum_neg_distrib,neg_neg,←Finset.mul_sum];rfl
def canonical (d:ℝ)(p:Pol n):ℂ:=∫x:Cfg n,MassGas.twist (d/2) x*
    ((QuantumGas.minor 1 x*atPoint (half x) p:ℝ):ℂ)
def pref (n:ℕ):ℂ:=((8*π)⁻¹^n*|((1/2:ℝ)^Module.finrank ℝ (Cfg n))⁻¹|:ℝ)
lemma half_twist (d:ℝ)(x:Cfg n):MassGas.twist d (half x)=MassGas.twist (d/2) x:=by
  have h:MassGas.total (half x)=MassGas.total x/2:=by simp [MassGas.total,half_apply,←Finset.sum_div]
  unfold MassGas.twist Oscillatory.char;rw [h,show d*(MassGas.total x/2)=d/2*MassGas.total x by ring]
lemma canonical_eq (d:ℝ)(p:Pol n):canonical d p=pref n*un d (source n*p):=by
  have e(x:Cfg n):MassGas.twist (d/2) x*((QuantumGas.minor 1 x*atPoint (half x) p:ℝ):ℂ)=
      (((8*π)⁻¹^n:ℝ):ℂ)*Wt d (source n*p) ((1/2:ℝ) • x):=by
    rw [physical_weight,←half_twist];change _=(((8*π)⁻¹^n:ℝ):ℂ)*Wt d (source n*p) (half x)
    simp only [Wt,map_mul,Complex.ofReal_mul];ring
  unfold canonical;simp_rw [e];rw [integral_const_mul,Measure.integral_comp_smul volume (Wt d (source n*p)),Complex.real_smul]
  simp only [pref,Complex.ofReal_mul,un,LinearMap.coe_mk,AddHom.coe_mk];ring
theorem canonical_family (d:ℝ){B:Test n}(h:Cov B):
    (∑i:Fin n,∑j:Fin n,canonical d (val (mu i j*B j i)))=(eta d-1)*(∑i:Fin n,canonical d (val (B i i))):=by
  have hh:=un_radial d h
  simp only [M2NonabelianWard.residual,mul_add,Finset.mul_sum,map_add,map_sum] at hh
  rw [←Finset.mul_sum] at hh
  simp only [canonical_eq,←Finset.mul_sum]
  linear_combination pref n*hh
lemma partition_eq (d:ℝ)(n:ℕ):canonical d (1:Pol n)=(n.factorial:ℂ)*MassGas.partition 1 n (-d):=by
  simp [canonical,MassGas.partition,Nat.factorial_ne_zero]
theorem nonzero (d:ℝ)(n:ℕ):canonical d (1:Pol n)≠0:=by
  rw [partition_eq,MassGas.RealMass.physical_partition (by decide:0<1)]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n) (by exact_mod_cast (MassGas.RealMass.Zpos (by decide:0<1) _ n).ne')
def normalized (ζ:ℝ)(b:E n):ℂ:=canonical (-2*ζ) (val b)/canonical (-2*ζ) (1:Pol n)
theorem normalized_unit (ζ:ℝ)(n:ℕ):normalized ζ (1:E n)=1:=by
  have h:val (1:E n)=1:=by change M2FramingWick.down (rep (1:E n) 1)=_;have o:rep (1:E n)=(1:End n):=map_one rep;rw [o];exact map_one M2FramingWick.down
  rw [normalized,h,div_self (nonzero _ _)]
/-- In the printed convention x=−πσ and ε₁=2, ζ=i(1/2+ε₂/ε₁) forces
ε₂=−1−2iζ. This is the exact coefficient extracted from the normalized integral. -/
theorem actual_FI (ζ:ℝ){B:Test n}(h:Cov B):
    (∑i:Fin n,∑j:Fin n,normalized ζ (mu i j*B j i))=
      (-1-2*(ζ:ℂ)*Complex.I)*(∑i:Fin n,normalized ζ (B i i)):=by
  simp only [normalized,←Finset.sum_div,canonical_family (-2*ζ) h,eta,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat];ring
#print axioms FI_ibp
#print axioms nonzero
#print axioms actual_FI

end
end AdS4CFT3.M2RealFIWard
