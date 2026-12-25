import AdS4CFT3.MellinInversionLegendre
/-! # Exact real inversion of the full crossed R × R⁴ [0040] discontinuity
In the coordinate x=(1−z̄)/z̄ the supplied crossed gravitational cut is a
quartic polynomial plus √x arctan√x times another quartic. The integral is
computed against the actual Stieltjes block, not fitted to target OPE data. -/
namespace AdS4CFT3.MellinInversionIntegral
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionFubini MellinInversionLegendre
noncomputable section
def sign (n:ℕ):ℚ:=(-1)^n
def P (m:ℕ):ℚ:=∑i∈range 7,(sign m*c i)/((i:ℚ)+m+1)^2
def Q (m:ℕ):ℚ:=∑i∈range 7,(sign m*c i)*H (i+m)/(2*((i:ℚ)+m)+1)
def W (m:ℕ):ℚ:=∑i∈range 7,(sign m*c i)/(3*(2*((i:ℚ)+m)+1))
def u (m:ℕ)(x:ℝ):=x^m*st 0 x
def v (m:ℕ)(x:ℝ):=x^m*st 0 x*MellinInversionFubini.theta x
theorem u_eq (m:ℕ)(hm:m<6):u m=ᵐ[nu] fun x=>∑i∈range 7,((sign m:ℝ)*(c i:ℝ))*sub (i+m) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [u,shift m (by omega) hx,subtracted m hm hx,mul_sum]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;ring
theorem v_eq (m:ℕ)(hm:m<6):v m=ᵐ[nu] fun x=>∑i∈range 7,((sign m:ℝ)*(c i:ℝ))*ang (i+m) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [v,shift m (by omega) hx,monomials m hx,mul_sum,sum_mul]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;unfold ang;ring
theorem ui (m:ℕ)(hm:m<6):Integrable (u m) nu:=
  (integrable_finsetSum _ (fun i _=>(pure_int (i+m)).const_mul ((sign m:ℝ)*(c i:ℝ)))).congr (u_eq m hm).symm
theorem vi (m:ℕ)(hm:m<6):Integrable (v m) nu:=
  (integrable_finsetSum _ (fun i _=>(angular_int (i+m)).const_mul ((sign m:ℝ)*(c i:ℝ)))).congr (v_eq m hm).symm
theorem up (m:ℕ)(hm:m<6):∫x,u m x ∂nu=(P m:ℝ):=by
  rw [integral_congr_ae (u_eq m hm),integral_finsetSum _ (fun i _=>(pure_int _).const_mul _)]
  simp only [integral_const_mul,pure,P,Rat.cast_sum,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Nat.cast_add]
  apply sum_congr rfl;intro i _;ring
theorem vp (m:ℕ)(hm:m<6):∫x,v m x ∂nu=(Q m:ℝ)+(W m:ℝ)*π^2:=by
  rw [integral_congr_ae (v_eq m hm),integral_finsetSum _ (fun i _=>(angular_int _).const_mul _)]
  simp only [integral_const_mul,angular,Q,W,Rat.cast_sum,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add]
  rw [sum_mul,←sum_add_distrib];apply sum_congr rfl;intro i _;field_simp <;>ring
def p (n:Fin 5):ℚ:=![35,2730,22428,50160,32175] n
def q (n:Fin 5):ℚ:=![35,805,4032,6765,3575] n
def cut (x:ℝ):ℝ:=(∑i:Fin 5,(p i:ℝ)*x^i.val)+9*(∑i:Fin 5,(q i:ℝ)*x^i.val)*x*MellinInversionFubini.theta x
def coeff:ℚ:=∑i:Fin 5,(p i*P i.val+9*q i*Q (i.val+1))
def coeffPi:ℚ:=∑i:Fin 5,9*q i*W (i.val+1)
theorem arithmetic:coeff=20761/3920 ∧ coeffPi=272640/1062347:=by decide +kernel
theorem protect:∫x,st 0 x*cut x ∂nu=20761/3920+(272640/1062347)*π^2:=by
  have eq (x:ℝ):st 0 x*cut x=∑i:Fin 5,((p i:ℝ)*u i.val x+(9*(q i:ℝ))*v (i.val+1) x):=by
    simp only [cut,u,v,pow_succ,mul_add,sum_add_distrib,mul_sum,sum_mul]
    congr 1 <;>apply sum_congr rfl <;>intro i _ <;>ring
  simp_rw [eq];rw [integral_finsetSum _ (fun i _=>((ui i.val (by omega)).const_mul _).add ((vi (i.val+1) (by omega)).const_mul _))]
  have rowi (i:Fin 5):(∫x,(p i:ℝ)*u i.val x+9*(q i:ℝ)*v (i.val+1) x ∂nu)=
      (p i:ℝ)*(P i.val:ℝ)+9*(q i:ℝ)*((Q (i.val+1):ℝ)+(W (i.val+1):ℝ)*π^2):=by
    rw [integral_add ((ui i.val (by omega)).const_mul _) ((vi (i.val+1) (by omega)).const_mul _),integral_const_mul,integral_const_mul,up _ (by omega),vp _ (by omega)]
  simp_rw [rowi]
  have E:(∑i:Fin 5,((p i:ℝ)*(P i.val:ℝ)+9*(q i:ℝ)*((Q (i.val+1):ℝ)+(W (i.val+1):ℝ)*π^2)))=(coeff:ℝ)+(coeffPi:ℝ)*π^2:=by
    simp only [coeff,coeffPi,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,sum_mul,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [E,arithmetic.1,arithmetic.2];push_cast;ring
#print axioms protect
end
end AdS4CFT3.MellinInversionIntegral
