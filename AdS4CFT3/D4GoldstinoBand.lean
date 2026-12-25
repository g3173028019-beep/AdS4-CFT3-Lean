import AdS4CFT3.D4GoldstinoProfiles
import AdS4CFT3.CP2ChargedSplit
/-! Exact identification of the fundamental/antifundamental SU(3)
profiles with the j=0, |E|=1/2 biform eigenfields, not only with their
dimension. Both three-component polarization spaces are exhausted. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoBand
open CP2OneForm ProjectiveBiform D4FermionModes
open CP2FormBand (Bi H)
open D4GoldstinoProfiles (Z bar dot cross normed)
open MvPolynomial
def lo (a:Z):P:=∑i,a i • z i
def hi (a:Z):P:=∑i,a i • w i
def val (x:Z):P→+*ℂ:=eval (Sum.elim x (bar x))
theorem low_mem (a:Z):lo a∈Bi 1 0:=by
 apply (Bi 1 0).sum_mem;intro i _
 apply (Bi 1 0).smul_mem
 simpa [Bi,biSpace,biWeight,mem_weightedHomogeneousSubmodule] using (isWeightedHomogeneous_X ℂ (biWeight 2) (Sum.inl (β:=Fin 3) i))
theorem high_mem (a:Z):hi a∈Bi 0 1:=by
 apply (Bi 0 1).sum_mem;intro i _
 apply (Bi 0 1).smul_mem
 simpa [Bi,biSpace,biWeight,mem_weightedHomogeneousSubmodule] using (isWeightedHomogeneous_X ℂ (biWeight 2) (Sum.inr (α:=Fin 3) i))
def low : Z→ₗ[ℂ]H 1 0 where
 toFun a:=⟨⟨lo a,low_mem a⟩,mixed_axis_trace_zero 2 (low_mem a) (Or.inr rfl)⟩
 map_add' a b:=by apply Subtype.ext;apply Subtype.ext;simp [lo,add_smul,Finset.sum_add_distrib]
 map_smul' c a:=by apply Subtype.ext;apply Subtype.ext;simp [lo,smul_smul,Finset.smul_sum]
def high : Z→ₗ[ℂ]H 0 1 where
 toFun a:=⟨⟨hi a,high_mem a⟩,mixed_axis_trace_zero 2 (high_mem a) (Or.inl rfl)⟩
 map_add' a b:=by apply Subtype.ext;apply Subtype.ext;simp [hi,add_smul,Finset.sum_add_distrib]
 map_smul' c a:=by apply Subtype.ext;apply Subtype.ext;simp [hi,smul_smul,Finset.smul_sum]
theorem lo_deriv (a:Z) (i:Fin 3):dz i (lo a)=C (a i):=by
 fin_cases i <;> simp [lo,dz,Fin.sum_univ_three,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,pderiv_X,Pi.single_apply]
theorem hi_deriv (a:Z) (i:Fin 3):dw i (hi a)=C (a i):=by
 fin_cases i <;> simp [hi,dw,Fin.sum_univ_three,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,pderiv_X,Pi.single_apply]
theorem parameters : Function.Bijective low ∧ Function.Bijective high:=by
 have L:Function.Injective low:=by
  intro a b E;funext i
  have H:=congrArg (fun u:H 1 0=>dz i u.val.val) E
  change dz i (lo a)=dz i (lo b) at H
  rw [lo_deriv,lo_deriv] at H;exact C_injective (σ:=MixedIndex 2) ℂ H
 have U:Function.Injective high:=by
  intro a b E;funext i
  have H:=congrArg (fun u:H 0 1=>dw i u.val.val) E
  change dw i (hi a)=dw i (hi b) at H
  rw [hi_deriv,hi_deriv] at H;exact C_injective (σ:=MixedIndex 2) ℂ H
 have d:Module.finrank ℂ Z=3:=by rw [Module.finrank_pi_fintype];simp
 have l:Module.finrank ℂ Z=Module.finrank ℂ (H 1 0):=by have H:=CP2ChargedBand.harmonic 1 0;omega
 have u:Module.finrank ℂ Z=Module.finrank ℂ (H 0 1):=by have H:=CP2ChargedBand.harmonic 0 1;omega
 letI:AddCommGroup (H 1 0):=Module.addCommMonoidToAddCommGroup ℂ
 letI:AddCommGroup (H 0 1):=Module.addCommMonoidToAddCommGroup ℂ
 exact ⟨⟨L,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=low) l).mp L⟩,
        ⟨U,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=high) u).mp U⟩⟩
theorem low_val (x a:Z):val x (lo a)=dot x a:=by simp [lo,val,dot,MvPolynomial.smul_eq_C_mul,mul_comm]
theorem high_val (x a:Z):val x (hi a)=dot (bar x) a:=by simp [hi,val,dot,MvPolynomial.smul_eq_C_mul,mul_comm]
theorem plus (x a:Z):
 ((fun i=>val x ((upper false (E2 false true 0) (high a)).2.1 i)),
  val x (upper false (E2 false true 0) (high a)).2.2)=D4GoldstinoProfiles.plus x a:=by
 apply Prod.ext
 · funext i;change val x (curl (hi a) i)=cross x a i
   fin_cases i <;> simp [curl,hi_deriv,val,cross]
 · change val x ((E2 false true 0-h1 false) • hi a)=_
   norm_num [E2,h1,D4FermionRR.gradeMass];exact high_val _ _
theorem minus (x a:Z) (hx:normed x):
 (val x (lower true (E0 true false 0) (low a)).1,
 (fun i=>val x ((lower true (E0 true false 0) (low a)).2.1 i)))=D4GoldstinoProfiles.minus x a:=by
 apply Prod.ext
 · change val x ((E0 true false 0-h1 true) • lo a)=_
   norm_num [E0,h1,D4FermionRR.gradeMass];exact congrArg Neg.neg (low_val _ _)
 · funext i;change val x (grad 1 (lo a) i)=_
   have R:val x rho=1:=by simpa [normed,rho,mixedRadius,val,dot,mul_comm] using hx
   change _=a i-dot x a*bar x i
   simp only [grad,map_sub,map_mul,map_one,R,lo_deriv,low_val,one_mul,Nat.cast_one]
   simp only [val,eval_C,eval_X,Sum.elim_inr];ring
end AdS4CFT3.D4GoldstinoBand
#print axioms AdS4CFT3.D4GoldstinoBand.parameters
#print axioms AdS4CFT3.D4GoldstinoBand.plus
#print axioms AdS4CFT3.D4GoldstinoBand.minus
