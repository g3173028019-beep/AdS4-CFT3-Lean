import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
import AdS4CFT3.TwistedABJMFiniteCollisionRows
/-! # Generic finite limits exclude a full single-chirality perfect matching
At positive level and trivial (or finite-order) topological fugacity,
the exact Cartan determinant equation forbids any finite nonzero
limiting spectrum in a generic balanced chemical chamber from
having a complete pairing of lower to upper gauge labels along
chiral numerator divisors only, or denominator divisors only.
This is independent of the relative vanishing rates and remains
valid at same-node Weyl collisions. It is stronger than checking
the individual four-cycle normalization of a fully covered graph. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem two_value_product_counts {ι:Type*}(s:Finset ι)(f:ι→ℂ)(a b:ℂ)
    (H:∀i∈s,f i=a∨f i=b):
    ∃m n:ℕ,m+n=s.card∧(∏i∈s,f i)=a^m*b^n:=by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,n,C,E⟩:=ih (fun j hj=>H j (mem_insert_of_mem hj))
    rcases H i (mem_insert_self _ _) with A|B
    · refine ⟨m+1,n,?_,?_⟩
      · rw [card_insert_of_notMem hi,←C];omega
      · rw [prod_insert hi,E,A,pow_succ];ring
    · refine ⟨m,n+1,?_,?_⟩
      · rw [card_insert_of_notMem hi,←C];omega
      · rw [prod_insert hi,E,B,pow_succ];ring

theorem generic_numerator_power_product_ne_one {Y:Flavors}
    (M:BalancedMonomialOnly Y){m n k:ℕ}(mn:0<m+n)(hk:0<k):
    (Y 2^m*Y 3^n)^k≠1:=by
  intro E
  let e:Fin 4→ℤ:= ![0,0,(m*k:ℕ),(n*k:ℕ)]
  have P:(∏a:Fin 4,Y a^e a)=1:=by
    rw [Fin.prod_univ_four]
    change Y 0^(0:ℤ)*Y 1^(0:ℤ)*Y 2^((m*k:ℕ):ℤ)*Y 3^((n*k:ℕ):ℤ)=1
    simpa only [zpow_zero,one_mul,zpow_natCast,mul_pow,pow_mul] using E
  have A:=M e P 0
  have B:=M e P 2
  have A':(n*k:ℕ)=0:=by exact_mod_cast (show ((n*k:ℕ):ℤ)=0 from by simpa [e] using A.symm)
  have B':(m*k:ℕ)=n*k:=by exact_mod_cast (show ((m*k:ℕ):ℤ)=((n*k:ℕ):ℤ) from by simpa [e] using B)
  have hm:m=0:=(Nat.mul_eq_zero.mp (B'.trans A')).resolve_right (Nat.ne_of_gt hk)
  have hn:n=0:=(Nat.mul_eq_zero.mp A').resolve_right (Nat.ne_of_gt hk)
  omega

theorem generic_denominator_power_product_ne_one {Y:Flavors}
    (M:BalancedMonomialOnly Y){m n k:ℕ}(mn:0<m+n)(hk:0<k):
    (Y 0^m*Y 1^n)^k≠1:=by
  intro E
  let e:Fin 4→ℤ:= ![(m*k:ℕ),(n*k:ℕ),0,0]
  have P:(∏a:Fin 4,Y a^e a)=1:=by
    rw [Fin.prod_univ_four]
    change Y 0^((m*k:ℕ):ℤ)*Y 1^((n*k:ℕ):ℤ)*Y 2^(0:ℤ)*Y 3^(0:ℤ)=1
    simpa only [zpow_zero,mul_one,zpow_natCast,mul_pow,pow_mul] using E
  have A:=M e P 0
  have B:=M e P 1
  have A':m*k=0:=by exact_mod_cast (show ((m*k:ℕ):ℤ)=0 from by simpa [e] using A)
  have B':n*k=0:=by exact_mod_cast (show ((n*k:ℕ):ℤ)=0 from by simpa [e] using B)
  have hm:m=0:=(Nat.mul_eq_zero.mp A').resolve_right (Nat.ne_of_gt hk)
  have hn:n=0:=(Nat.mul_eq_zero.mp B').resolve_right (Nat.ne_of_gt hk)
  omega

theorem generic_numerator_matching_impossible {ι:Type*}[Fintype ι][Nonempty ι]
    {Y:Flavors}(M:BalancedMonomialOnly Y){k r:ℕ}(hk:0<k)(hr:0<r)
    {τ:ℂ}(T:τ^r=1){ξ η:ι→ℂ}(nx:∀i,ξ i≠0)
    (σ:Equiv.Perm ι)
    (det:(∏i,ξ i)^k=τ^(Fintype.card ι)*(∏i,η i)^k)
    (E:∀i,edgeNum Y (ξ i) (η (σ i))=0):False:=by
  classical
  have each(i:ι):∃w:ℂ,(w=Y 2∨w=Y 3)∧ξ i=w*η (σ i):=by
    rcases mul_eq_zero.mp (E i) with H|H
    · exact ⟨Y 2,Or.inl rfl,sub_eq_zero.mp H⟩
    · exact ⟨Y 3,Or.inr rfl,sub_eq_zero.mp H⟩
  choose f H F using each
  obtain ⟨m,n,C,P⟩:=two_value_product_counts univ f (Y 2) (Y 3) (fun i _=>H i)
  have V:(∏i,ξ i)=(Y 2^m*Y 3^n)*(∏i,η i):=by
    rw [←P]
    calc
      (∏i,ξ i)=(∏i,f i*η (σ i)):=prod_congr rfl (fun i _=>F i)
      _=_:=by rw [prod_mul_distrib,Equiv.prod_comp σ η]
  have nz:(∏i,η i)≠0:=by
    intro E
    rw [E,mul_zero] at V
    exact (prod_ne_zero_iff.mpr (fun i _=>nx i)) V
  rw [V,mul_pow] at det
  have D:=mul_right_cancel₀ (pow_ne_zero k nz) det
  have R:(Y 2^m*Y 3^n)^(k*r)=1:=by
    rw [pow_mul,D,←pow_mul,Nat.mul_comm (Fintype.card ι) r,pow_mul,T,one_pow]
  exact generic_numerator_power_product_ne_one M
    (by rw [C,card_univ];exact Fintype.card_pos) (Nat.mul_pos hk hr) R

theorem generic_denominator_matching_impossible {ι:Type*}[Fintype ι][Nonempty ι]
    {Y:Flavors}(M:BalancedMonomialOnly Y){k r:ℕ}(hk:0<k)(hr:0<r)
    {τ:ℂ}(T:τ^r=1){ξ η:ι→ℂ}(nx:∀i,ξ i≠0)
    (σ:Equiv.Perm ι)
    (det:(∏i,ξ i)^k=τ^(Fintype.card ι)*(∏i,η i)^k)
    (E:∀i,edgeDen Y (ξ i) (η (σ i))=0):False:=by
  classical
  have each(i:ι):∃w:ℂ,(w=Y 0∨w=Y 1)∧η (σ i)=w*ξ i:=by
    rcases mul_eq_zero.mp (E i) with H|H
    · exact ⟨Y 0,Or.inl rfl,(sub_eq_zero.mp H).symm⟩
    · exact ⟨Y 1,Or.inr rfl,(sub_eq_zero.mp H).symm⟩
  choose f H F using each
  obtain ⟨m,n,C,P⟩:=two_value_product_counts univ f (Y 0) (Y 1) (fun i _=>H i)
  have V:(∏i,η i)=(Y 0^m*Y 1^n)*(∏i,ξ i):=by
    rw [←P,←Equiv.prod_comp σ η,←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>F i)
  rw [V,mul_pow,←mul_assoc] at det
  have nz: (∏i,ξ i)≠0:=prod_ne_zero_iff.mpr (fun i _=>nx i)
  have D:1=τ^(Fintype.card ι)*(Y 0^m*Y 1^n)^k:=by
    apply mul_right_cancel₀ (pow_ne_zero k nz)
    simpa using det
  have R: (Y 0^m*Y 1^n)^(k*r)=1:=by
    have E:=congrArg (fun z:ℂ=>z^r) D
    rw [one_pow,mul_pow,←pow_mul (τ),Nat.mul_comm (Fintype.card ι) r,pow_mul,T,one_pow,one_mul,←pow_mul] at E
    exact E.symm
  exact generic_denominator_power_product_ne_one M
    (by rw [C,card_univ];exact Fintype.card_pos) (Nat.mul_pos hk hr) R

#print axioms generic_numerator_matching_impossible
#print axioms generic_denominator_matching_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
