import AdS4CFT3.TwistedABJMRepeatedRootLogConditions
/-! # Positive level forbids complete two-node Weyl collision
A matter-regular quotient zero cannot have every eigenvalue at
both nodes repeated. The actual first-jet constraints for each
collided lower and upper label have opposite signs in the common
all-pair matter score, while each has the same positive Chern-Simons
diagonal k. Summing both gives 2Nk=0, impossible at positive rank
and level. In particular at rank two the two nodes cannot both
have a repeated root. A single-node rank-two collision is not
excluded by this identity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def EveryRootRepeated(x:Fin N→ℂ):Prop:=
  ∀i:Fin N,∃j:Fin N,i≠j∧x i=x j

theorem quotient_zero_not_every_root_repeated {k:ℕ}{τ:ℂ}{Y:Flavors}
    (hk:0<k)(hN:0<N)(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    ¬(EveryRootRepeated (lowerTuple z)∧EveryRootRepeated (upperTuple z)):=by
  intro H
  have L(i:Fin N):(k:ℂ)=∑j:Fin N,tangentEdge Y (upperTuple z j/lowerTuple z i):=by
    obtain ⟨j,ne,eq⟩:=H.1 i
    exact lower_repeated_root_true_log_condition ny B z R Q ne eq
  have U(j:Fin N):(k:ℂ)=-∑i:Fin N,tangentEdge Y (upperTuple z j/lowerTuple z i):=by
    obtain ⟨i,ne,eq⟩:=H.2 j
    exact upper_repeated_root_true_log_condition ny B z R Q ne eq
  have l:(N:ℂ)*(k:ℂ)=∑i:Fin N,∑j:Fin N,tangentEdge Y (upperTuple z j/lowerTuple z i):=by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_congr (rfl:(univ:Finset (Fin N))=univ) (fun i _=>L i)
  have u:(N:ℂ)*(k:ℂ)= -∑i:Fin N,∑j:Fin N,tangentEdge Y (upperTuple z j/lowerTuple z i):=by
    rw [sum_comm,←sum_neg_distrib]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_congr (rfl:(univ:Finset (Fin N))=univ) (fun j _=>U j)
  have Z:(N:ℂ)*(k:ℂ)=0:=by linear_combination (l+u)/2
  exact (mul_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hk.ne')) Z

theorem rank_two_noninjective_every_repeated (x:Fin 2→ℂ)(h:¬Function.Injective x):
    EveryRootRepeated x:=by
  have eq:x 0=x 1:=by
    by_contra ne
    apply h
    intro a b E
    fin_cases a <;> fin_cases b <;> simp_all
  intro i
  fin_cases i
  · exact ⟨1,by decide,eq⟩
  · exact ⟨0,by decide,eq.symm⟩

theorem rank_two_quotient_at_least_one_node_distinct {k:ℕ}{τ:ℂ}{Y:Flavors}
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 2)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    Function.Injective (lowerTuple z)∨Function.Injective (upperTuple z):=by
  by_contra! H
  exact quotient_zero_not_every_root_repeated hk (by decide) ny B z R Q
    ⟨rank_two_noninjective_every_repeated _ H.1,rank_two_noninjective_every_repeated _ H.2⟩

#print axioms quotient_zero_not_every_root_repeated
#print axioms rank_two_quotient_at_least_one_node_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
