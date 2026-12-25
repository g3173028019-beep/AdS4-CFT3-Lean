import AdS4CFT3.MellinInversionSequence
/-! # All-spin, absolutely convergent lightcone inversion for polynomial-arctan cuts
A single rational finite sum applies to several ABJM crossed channels.
The lightcone kernel and its exact Jacobian are explicit. -/
namespace AdS4CFT3.MellinInversionTower
open Real MeasureTheory Set Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionFamily MellinInversionSequence
open MellinInversionCrossed (zz jac)
noncomputable section
def cut {d:ℕ}(p q:Fin d→ℚ)(x:ℝ):ℝ:=(∑i:Fin d,(p i:ℝ)*x^i.val)+9*(∑i:Fin d,(q i:ℝ)*x^i.val)*x*MellinInversionFubini.theta x
def aa {d:ℕ}(n:ℕ)(p q:Fin d→ℚ):ℚ:=∑i:Fin d,(p i*P n i.val+9*q i*Q n (i.val+1))
def bb {d:ℕ}(n:ℕ)(q:Fin d→ℚ):ℚ:=∑i:Fin d,9*q i*W n (i.val+1)
theorem row {d n:ℕ}(p q:Fin d→ℚ)(x:ℝ):st n 0 x*cut p q x=
    ∑i:Fin d,((p i:ℝ)*u n i.val x+(9*(q i:ℝ))*v n (i.val+1) x):=by
  simp only [cut,u,v,pow_succ,mul_add,sum_add_distrib,mul_sum,sum_mul]
  congr 1 <;>apply sum_congr rfl <;>intro i _ <;>ring
theorem converges {d n:ℕ}(p q:Fin d→ℚ)(hn:d<n):Integrable (fun x=>st n 0 x*cut p q x) nu:=by
  simp_rw [row];apply integrable_finsetSum;intro i _
  exact ((ui n i.val (by omega)).const_mul _).add ((vi n (i.val+1) (by omega)).const_mul _)
theorem moments {d n:ℕ}(p q:Fin d→ℚ)(hn:d<n):∫x,st n 0 x*cut p q x ∂nu=(aa n p q:ℝ)+(bb n q:ℝ)*π^2:=by
  simp_rw [row];rw [integral_finsetSum _ (fun i _=>((ui n i.val (by omega)).const_mul _).add ((vi n (i.val+1) (by omega)).const_mul _))]
  have rowi (i:Fin d):(∫x,(p i:ℝ)*u n i.val x+9*(q i:ℝ)*v n (i.val+1) x ∂nu)=
      (p i:ℝ)*(P n i.val:ℝ)+9*(q i:ℝ)*((Q n (i.val+1):ℝ)+(W n (i.val+1):ℝ)*π^2):=by
    rw [integral_add ((ui n i.val (by omega)).const_mul _) ((vi n (i.val+1) (by omega)).const_mul _),integral_const_mul,integral_const_mul,up n _ (by omega),vp n _ (by omega)]
  simp_rw [rowi];simp only [aa,bb,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,sum_mul,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
def block (n:ℕ)(z:ℝ):=z^n*(∫t,t^n*(1-t)^n/(1-z+z*t)^(n+1) ∂mu)
theorem block_eq (n:ℕ){x:ℝ}(hx:0<x):zz x*block n (zz x)=E n x:=by
  unfold block E;rw [←integral_const_mul,←integral_const_mul];apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have t':0<t:=ht.1;have d:0<zz x:=by unfold zz;positivity
  have g:1-zz x+zz x*t=zz x*(x+t):=by unfold zz;field_simp;ring
  rw [g,mul_pow,pow_succ (zz x) n];field_simp <;>ring
theorem physical {d n:ℕ}(p q:Fin d→ℚ)(hn:d<n)(D:ℝ→ℝ)(hD:∀x,0<x→D (zz x)=cut p q x):
    ∫z,block n z/z*D z ∂mu=(aa n p q:ℝ)+(bb n q:ℝ)*π^2:=by
  rw [jac,←moments p q hn];apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp:0<x:=hx;have hz:0<zz x:=by unfold zz;positivity
  rw [hD _ hp,←physicalEuler n hp,←block_eq n hp];field_simp
#print axioms physical
end
end AdS4CFT3.MellinInversionTower
