import AdS4CFT3.TwistedABJMAllCyclicSheets
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Actual vector-multiplet Weyl measure on every cyclic Bethe fixed sector
Within a single d-fold cluster the product excluding the distinguished
sheet is d. Between different clusters the primitive root product is the
ordinary vector factor of the powered eigenvalues. Both effects must be
retained; naive substitution of the lower-rank Vandermonde loses
d^(dm) per gauge node. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}{J:Type*}[Fintype J]

theorem sheet_unit_power (hω:IsPrimitiveRoot ω d)(s:Fin d):(ω^s.val)^d=1:=by
  rw [←pow_mul,Nat.mul_comm,pow_mul,hω.pow_eq_one,one_pow]

theorem linear_ratio_orbit (hω:IsPrimitiveRoot ω d)(hd:0<d)(a:ℂ)(s:Fin d):
    (∏t:Fin d,(a-ω^t.val/ω^s.val))=a^d-1:=by
  have eq(t:Fin d):ω^t.val/ω^s.val=sheet ω t ((ω^s.val)⁻¹):=rfl
  simp only [eq,all_linear_factors hω hd,inv_pow, sheet_unit_power hω,inv_one]

theorem internal_vector_factor (hω:IsPrimitiveRoot ω d)(hd:0<d)(s:Fin d):
    (∏t∈univ.erase s,(1-ω^t.val/ω^s.val))=(d:ℂ):=by
  let f(z:ℂ):ℂ:=∏t∈univ.erase s,(z-ω^t.val/ω^s.val)
  have nz:ω^s.val≠0:=pow_ne_zero _ (hω.ne_zero hd.ne')
  have eq:(fun z:ℂ=>z^d-1)=(fun z=>(z-1)*f z):=by
    funext z;rw [←linear_ratio_orbit hω hd z s,←mul_prod_erase univ _ (mem_univ s),div_self nz]
  have fd:DifferentiableAt ℂ f 1:=by unfold f;fun_prop
  have hL:=((hasDerivAt_pow d (1:ℂ)).sub_const 1).deriv
  have hR:=(((hasDerivAt_id' (1:ℂ)).sub_const 1).mul fd.hasDerivAt).deriv
  rw [eq] at hL
  change deriv ((fun z:ℂ=>z-1)*f) 1=_ at hL
  rw [hR] at hL
  simpa only [sub_self,zero_mul,add_zero,one_mul,one_pow,mul_one] using hL

def vectorEntry [DecidableEq J](x:J→ℂ)(i j:J):ℂ:=if j=i then 1 else 1-x j/x i
def vectorWeyl [DecidableEq J](x:J→ℂ):ℂ:=∏i:J,∏j:J,vectorEntry x i j

theorem block_vector_row (hω:IsPrimitiveRoot ω d)(hd:0<d)(u:J→ℂ)(nz:∀i,u i≠0)
    (i j:J)(s:Fin d): (∏t:Fin d,vectorEntry (spread ω u) (i,s) (j,t))=
      (if j=i then (d:ℂ) else 1)*vectorEntry (quotientPoint d u) i j:=by
  by_cases e:j=i
  · subst j
    have self:vectorEntry (spread ω u) (i,s) (i,s)=1:=by simp [vectorEntry]
    rw [←mul_prod_erase univ _ (mem_univ s),self,one_mul]
    simp only [ite_true,vectorEntry,ite_true,mul_one]
    rw [←internal_vector_factor hω hd s];apply prod_congr rfl;intro t ht
    have ne:t≠s:=(mem_erase.mp ht).1
    simp only [Prod.mk.injEq,true_and,ne,ite_false,spread,sheet]
    rw [mul_div_mul_right _ _ (nz i)]
  · have entry(t:Fin d):vectorEntry (spread ω u) (i,s) (j,t)=1-sheet ω t (u j/sheet ω s (u i)):=by
      simp [vectorEntry,e,spread,sheet,div_eq_mul_inv,mul_assoc]
    calc
      _=∏t:Fin d,(1-sheet ω t (u j/sheet ω s (u i))):=prod_congr rfl (fun t _=>entry t)
      _=1-(u j/sheet ω s (u i))^d:=by rw [all_linear_factors hω hd,one_pow]
      _=_:=by simp only [div_pow,forget_sheet hω,vectorEntry,quotientPoint,e,ite_false,one_mul]

theorem full_vector_row (hω:IsPrimitiveRoot ω d)(hd:0<d)(u:J→ℂ)(nz:∀i,u i≠0)(p:J×Fin d):
    (∏q:J×Fin d,vectorEntry (spread ω u) p q)=(d:ℂ)*∏j:J,vectorEntry (quotientPoint d u) p.1 j:=by
  rcases p with ⟨i,s⟩;rw [Fintype.prod_prod_type]
  simp only [block_vector_row hω hd u nz,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,ite_true]

theorem actual_Weyl_power (hω:IsPrimitiveRoot ω d)(hd:0<d)(u:J→ℂ)(nz:∀i,u i≠0):
    vectorWeyl (spread ω u:J×Fin d→ℂ)=(d:ℂ)^(Fintype.card J*d)*vectorWeyl (quotientPoint d u)^d:=by
  unfold vectorWeyl;simp only [full_vector_row hω hd u nz,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_prod,Fintype.card_fin]
  congr 1;rw [Fintype.prod_prod_type];simp only [prod_const,card_univ,Fintype.card_fin,Finset.prod_pow]

theorem both_gauge_nodes_Weyl (hω:IsPrimitiveRoot ω d)(hd:0<d)(u v:J→ℂ)(nu:∀i,u i≠0)(nv:∀j,v j≠0):
    vectorWeyl (spread ω u:J×Fin d→ℂ)*vectorWeyl (spread ω v:J×Fin d→ℂ)=
      (d:ℂ)^(2*(Fintype.card J*d))*(vectorWeyl (quotientPoint d u)*vectorWeyl (quotientPoint d v))^d:=by
  rw [actual_Weyl_power hω hd u nu,actual_Weyl_power hω hd v nv,two_mul,pow_add,mul_pow];ring

#print axioms internal_vector_factor
#print axioms both_gauge_nodes_Weyl
end AdS4CFT3.Twisted.CyclicSector
