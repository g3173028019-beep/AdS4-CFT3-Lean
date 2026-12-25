import AdS4CFT3.TwistedABJMStarImplicitSystem
/-! # The resolved V collision gives original regular rank-two ABJM vacua
The zero-set of the desingularized system is not used as a substitute
for the original BAE. On the punctured mass neighborhood we check all
four original physical rows, each Weyl distinctness condition, and
each chiral numerator and denominator separately. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

def physicalLow(p:CollisionSpace):Fin 2→ℂ:=![D.cy p.2/D.rA p,D.cy p.2/D.rB p]
def physicalHigh(p:CollisionSpace):Fin 2→ℂ:=![D.cy p.2,D.cz p.2]

theorem determinant_resolved (p:CollisionSpace)(C:D.fC p=0):
    D.cy p.2^k=D.τ^2*(D.rA p*D.rB p*D.cz p.2)^k:=by
  have E:Complex.exp (p.2 2)=((D.rA p*D.rB p)/(D.a*D.b))^k:=sub_eq_zero.mp C
  calc
    _=D.τ*(D.a*D.b)^k*(Complex.exp (p.2 2)*Complex.exp (p.2 3)):=by rw [D.cy_power,D.yPower,Complex.exp_add]
    _=D.τ*(D.rA p*D.rB p)^k*Complex.exp (p.2 3):=by
      rw [E,div_pow];field_simp [pow_ne_zero k (mul_ne_zero D.na D.nb)]
    _=_:=by
      rw [show (D.rA p*D.rB p*D.cz p.2)^k=(D.rA p*D.rB p)^k*D.cz p.2^k from mul_pow _ _ _,D.cz_power]
      linear_combination -(D.τ*(D.rA p*D.rB p)^k*Complex.exp (p.2 3))*D.zPower

theorem spectator_row_resolved (p:CollisionSpace)(E:D.fD p=0):
    D.τ*(D.cz p.2^k*(actualRatio D.a D.b p.1 (D.sA p)*actualRatio D.a D.b p.1 (D.sB p)))=1:=by
  have h:Complex.exp (p.2 3)*actualRatio D.a D.b p.1 (D.sA p)*actualRatio D.a D.b p.1 (D.sB p)=1:=sub_eq_zero.mp E
  rw [D.cz_power];linear_combination h + D.zPower*(Complex.exp (p.2 3)*actualRatio D.a D.b p.1 (D.sA p)*actualRatio D.a D.b p.1 (D.sB p))

private theorem physical_ratio_rows (p:CollisionSpace)(RA:D.rA p≠0)(RB:D.rB p≠0):
    D.physicalHigh p 0/D.physicalLow p 0=D.rA p ∧
    D.physicalHigh p 0/D.physicalLow p 1=D.rB p ∧
    D.physicalHigh p 1/D.physicalLow p 0=D.sA p ∧
    D.physicalHigh p 1/D.physicalLow p 1=D.sB p:=by
  constructor
  · change D.cy p.2/(D.cy p.2/D.rA p)=D.rA p;field_simp [RA,D.cy_ne]
  constructor
  · change D.cy p.2/(D.cy p.2/D.rB p)=D.rB p;field_simp [RB,D.cy_ne]
  constructor
  · change D.cz p.2/(D.cy p.2/D.rA p)=D.cz p.2*D.rA p/D.cy p.2;field_simp [RA,D.cy_ne]
  · change D.cz p.2/(D.cy p.2/D.rB p)=D.cz p.2*D.rB p/D.cy p.2;field_simp [RB,D.cy_ne]

theorem resolved_system_solves_all_original_rows (p:CollisionSpace)(T:p.1≠0)
    (NA:D.nA p.2≠0)(NB:D.nB p.2≠0)(RA:D.rA p≠0)(RB:D.rB p≠0)
    (H:D.system p=0):
    solutions k D.τ (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p):=by
  have FA:D.fA p=0:=congrFun H 0
  have FB:D.fB p=0:=congrFun H 1
  have FC:D.fC p=0:=congrFun H 2
  have FD:D.fD p=0:=congrFun H 3
  obtain ⟨A0,B0,A1,B1⟩:=D.physical_ratio_rows p RA RB
  let M:=matter (pairedMass D.a D.b p.1)
  let y:=D.cy p.2;let z:=D.cz p.2
  let a:=D.rA p;let b:=D.rB p
  have EA:M a*M (D.sA p)=(a/y)^k:=by
    rw [show M a=firstLink D.a D.b p.1 (D.nA p.2) from firstLink_is_original D.na D.nb T NA,
      show M (D.sA p)=actualRatio D.a D.b p.1 (D.sA p) from microscopic_ratio_identity D.na D.nb _ _]
    exact sub_eq_zero.mp FA
  have EB:M b*M (D.sB p)=(b/y)^k:=by
    rw [show M b=secondLink D.a D.b p.1 (D.nB p.2) from secondLink_is_original D.na D.nb T NB,
      show M (D.sB p)=actualRatio D.a D.b p.1 (D.sB p) from microscopic_ratio_identity D.na D.nb _ _]
    exact sub_eq_zero.mp FB
  have SD:D.τ*(z^k*(M (D.sA p)*M (D.sB p)))=1:=by
    unfold M;rw [microscopic_ratio_identity D.na D.nb,microscopic_ratio_identity D.na D.nb]
    exact D.spectator_row_resolved p FD
  have Det:y^k=D.τ^2*(a*b*z)^k:=D.determinant_resolved p FC
  constructor
  · intro i;fin_cases i
    · change lowRow k (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p) 0=1
      unfold lowRow;rw [Fin.prod_univ_two,A0,A1]
      change (y/a)^k*(M a*M (D.sA p))=1
      rw [EA,←mul_pow];field_simp [RA,D.cy_ne];rw [div_self (mul_ne_zero (D.cy_ne _) RA),one_pow]
    · change lowRow k (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p) 1=1
      unfold lowRow;rw [Fin.prod_univ_two,B0,B1]
      change (y/b)^k*(M b*M (D.sB p))=1
      rw [EB,←mul_pow];field_simp [RB,D.cy_ne];rw [div_self (mul_ne_zero (D.cy_ne _) RB),one_pow]
  · intro j;fin_cases j
    · change highRow k D.τ (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p) 0=1
      unfold highRow;rw [Fin.prod_univ_two,A0,B0]
      change D.τ*(y^k*(M a*M b))=1
      calc
        _=(D.τ*(y^k*(M a*M b)))*(D.τ*(z^k*(M (D.sA p)*M (D.sB p)))):=by rw [SD,mul_one]
        _=D.τ^2*y^k*z^k*((M a*M (D.sA p))*(M b*M (D.sB p))):=by ring
        _=D.τ^2*(a*b*z)^k/y^k:=by rw [EA,EB];simp only [div_pow,mul_pow];field_simp [pow_ne_zero k (D.cy_ne _)] <;>ring
        _=1:=by rw [←Det,div_self (pow_ne_zero _ (D.cy_ne _))]
    · change highRow k D.τ (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p) 1=1
      unfold highRow;rw [Fin.prod_univ_two,A1,B1];exact SD

private theorem original_matter_nonzero_on_solution (Y:Flavors)(x y:Fin 2→ℂ)
    (H:solutions k D.τ Y x y)(i j:Fin 2):matter Y (y j/x i)≠0:=by
  intro E;have h:=H.1 i
  unfold lowRow at h
  have z:(∏q:Fin 2,matter Y (y q/x i))=0:=Finset.prod_eq_zero (Finset.mem_univ j) E
  rw [z,mul_zero] at h;exact zero_ne_one h

theorem genuine_collision_solution_regular (p:CollisionSpace)(T:p.1≠0)
    (NA:D.nA p.2≠0)(NB:D.nB p.2≠0)(RA:D.rA p≠0)(RB:D.rB p≠0)
    (AB:D.rA p≠D.b)(BA:D.rB p≠D.a)
    (SAa:D.sA p≠D.a)(SAb:D.sA p≠D.b)(SBa:D.sB p≠D.a)(SBb:D.sB p≠D.b)
    (H:D.system p=0):
    configurationRegular (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p):=by
  have sol:=D.resolved_system_solves_all_original_rows p T NA NB RA RB H
  obtain ⟨A0,B0,A1,B1⟩:=D.physical_ratio_rows p RA RB
  refine ⟨?_,?_,?_⟩
  · intro i;fin_cases i
    · exact div_ne_zero (D.cy_ne _) RA
    · exact div_ne_zero (D.cy_ne _) RB
  · intro j;fin_cases j
    · exact D.cy_ne _
    · exact D.cz_ne _
  · intro i j
    have nm:=D.original_matter_nonzero_on_solution _ _ _ sol i j
    have nr:numerator (pairedMass D.a D.b p.1) (D.physicalHigh p j/D.physicalLow p i)≠0:=by
      intro e;unfold matter at nm;rw [e,zero_div,mul_zero] at nm;exact nm rfl
    refine ⟨nr,?_⟩
    rw [actual_pair_denominator]
    fin_cases i <;>fin_cases j
    · change (D.a-D.physicalHigh p 0/D.physicalLow p 0)*(D.b-D.physicalHigh p 0/D.physicalLow p 0)≠0
      rw [A0];exact mul_ne_zero (resolvedA_self_not_zero D.na T NA) (sub_ne_zero.mpr AB.symm)
    · change (D.a-D.physicalHigh p 1/D.physicalLow p 0)*(D.b-D.physicalHigh p 1/D.physicalLow p 0)≠0
      rw [A1];exact mul_ne_zero (sub_ne_zero.mpr SAa.symm) (sub_ne_zero.mpr SAb.symm)
    · change (D.a-D.physicalHigh p 0/D.physicalLow p 1)*(D.b-D.physicalHigh p 0/D.physicalLow p 1)≠0
      rw [B0];exact mul_ne_zero (sub_ne_zero.mpr BA.symm) (resolvedB_self_not_zero D.nb T NB)
    · change (D.a-D.physicalHigh p 1/D.physicalLow p 1)*(D.b-D.physicalHigh p 1/D.physicalLow p 1)≠0
      rw [B1];exact mul_ne_zero (sub_ne_zero.mpr SBa.symm) (sub_ne_zero.mpr SBb.symm)

theorem actual_roots_at_origin:
    D.physicalLow (0,0)=![D.y₀/D.a,D.y₀/D.b] ∧
      D.physicalHigh (0,0)=![D.y₀,D.z₀]:=by
  simp [physicalLow,physicalHigh]

theorem distinct_initial_roots:
    D.y₀/D.a≠D.y₀/D.b ∧ D.y₀≠D.z₀:=by
  constructor
  · intro E;apply D.distinct
    have eq: D.y₀*D.b=D.y₀*D.a:=(div_eq_div_iff D.na D.nb).mp E
    exact (mul_left_cancel₀ D.ny eq).symm
  · intro E;apply D.specAa
    rw [←E];field_simp [D.ny]

#print axioms resolved_system_solves_all_original_rows
#print axioms genuine_collision_solution_regular
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

