import AdS4CFT3.TwistedFlavorFullPolynomial
/-! # Antiunitary node exchange on every physical four-flavor edge
The topological fugacity is set to one only when the rows are exchanged;
the edge identities themselves are independent of it. The balance
product is used for the unphased scattering and matter, not for the
sign of the score: two numerator contributions give +1 each and two
denominator contributions −1 each. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Abelian Physical

structure PhysicalPhase (Y:Four):Prop where
  circle : ∀j,starRingEnd ℂ (Y j)*Y j=1
  balanced : Y 0*Y 1*Y 2*Y 3=1

def expFour (D:Fin 4→ℝ):Four:=fun j=>Complex.exp ((D j:ℂ)*I)
theorem physical_unit_simplex (D:Fin 4→ℝ)(tot:∑j,D j=2*Real.pi): PhysicalPhase (expFour D):=by
  constructor
  · intro j;unfold expFour;rw [←Complex.exp_conj,←Complex.exp_add];simp [map_mul]
  · have e:(D 0:ℂ)+(D 1:ℂ)+(D 2:ℂ)+(D 3:ℂ)=2*(Real.pi:ℂ):=by
      rw [Fin.sum_univ_four] at tot;exact_mod_cast tot
    unfold expFour;rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,
      show (D 0:ℂ)*I+(D 1:ℂ)*I+(D 2:ℂ)*I+(D 3:ℂ)*I=(2*(Real.pi:ℂ))*I by linear_combination I*e]
    exact Complex.exp_two_pi_mul_I

theorem phase_nz {Y:Four}(h:PhysicalPhase Y)(j:Fin 4):Y j≠0:=
  right_ne_zero_of_mul (show starRingEnd ℂ (Y j)*Y j≠0 by rw [h.circle];norm_num)

private theorem chirality_flip {y:ℂ}(u:starRingEnd ℂ y*y=1)(a b:ℂ):
    starRingEnd ℂ (a-y*b)= -(starRingEnd ℂ y)*(starRingEnd ℂ b-y*starRingEnd ℂ a):=by
  simp only [map_sub,map_mul];linear_combination -(starRingEnd ℂ a)*u

private theorem inverse_chirality_flip {y:ℂ}(u:starRingEnd ℂ y*y=1)(a b:ℂ):
    starRingEnd ℂ (y*a-b)= -(starRingEnd ℂ y)*(y*starRingEnd ℂ b-starRingEnd ℂ a):=by
  simp only [map_sub,map_mul];linear_combination (starRingEnd ℂ b)*u

private theorem conj_balance {Y:Four}(h:PhysicalPhase Y):
    starRingEnd ℂ (Y 0)*starRingEnd ℂ (Y 1)*starRingEnd ℂ (Y 2)*starRingEnd ℂ (Y 3)=1:=by
  simpa using congrArg (starRingEnd ℂ) h.balanced

theorem matter_node_exchange {Y:Four}(h:PhysicalPhase Y)(x t:ℂ):
    starRingEnd ℂ ((t-Y 0*x)*(t-Y 1*x)*(x-Y 2*t)*(x-Y 3*t))=
      ((starRingEnd ℂ x-Y 0*starRingEnd ℂ t)*(starRingEnd ℂ x-Y 1*starRingEnd ℂ t)*
      (starRingEnd ℂ t-Y 2*starRingEnd ℂ x)*(starRingEnd ℂ t-Y 3*starRingEnd ℂ x)):=by
  simp only [map_mul,chirality_flip (h.circle _)]
  linear_combination ((starRingEnd ℂ x-Y 0*starRingEnd ℂ t)*(starRingEnd ℂ x-Y 1*starRingEnd ℂ t)*
    (starRingEnd ℂ t-Y 2*starRingEnd ℂ x)*(starRingEnd ℂ t-Y 3*starRingEnd ℂ x))*(conj_balance h)

theorem scattering_node_exchange {Y:Four}(h:PhysicalPhase Y){x t:ℂ}(xn:x≠0)(tn:t≠0):
    starRingEnd ℂ (scattering Y (t/x))=scattering Y (starRingEnd ℂ x/starRingEnd ℂ t):=by
  let L:=starRingEnd ℂ (Y 0)*starRingEnd ℂ (Y 1)
  have ln:L≠0:=mul_ne_zero ((map_ne_zero _).mpr (phase_nz h 0)) ((map_ne_zero _).mpr (phase_nz h 1))
  have nn:starRingEnd ℂ (numEdge Y x t)=L*numEdge Y (starRingEnd ℂ t) (starRingEnd ℂ x):=by
    unfold numEdge L;simp only [map_mul,chirality_flip (h.circle _)]
    have unit:starRingEnd ℂ (Y 0)*starRingEnd ℂ (Y 1)*(Y 0*Y 1)=1:=by
      calc _=(starRingEnd ℂ (Y 0)*Y 0)*(starRingEnd ℂ (Y 1)*Y 1):=by ring
           _=1:=by rw [h.circle,h.circle,mul_one]
    linear_combination ((starRingEnd ℂ t-Y 2*starRingEnd ℂ x)*(starRingEnd ℂ t-Y 3*starRingEnd ℂ x))*
      ((conj_balance h)-unit)
  have dd:starRingEnd ℂ (denEdge Y x t)=L*denEdge Y (starRingEnd ℂ t) (starRingEnd ℂ x):=by
    unfold denEdge L;simp only [map_mul,inverse_chirality_flip (h.circle _)];ring
  rw [edge_fraction Y xn,map_div₀,nn,dd,mul_div_mul_left _ _ ln,edge_fraction Y ((map_ne_zero _).mpr tn)]

def scoreAt (Y:Four)(x t:ℂ):ℂ:=
  -(Y 2*t)/(x-Y 2*t)+(-(Y 3*t)/(x-Y 3*t))+t/(Y 0*x-t)+t/(Y 1*x-t)
theorem score_edge (Y:Four){x t:ℂ}(xn:x≠0):score Y (t/x)=scoreAt Y x t:=by
  have A(c:ℂ):1-c*(t/x)=(x-c*t)/x:=by field_simp
  have B(c:ℂ):c-t/x=(c*x-t)/x:=by field_simp
  unfold score logPrime scoreAt;rw [A,A,B,B]
  simp only [div_div_eq_mul_div]
  simp only [div_eq_mul_inv];field_simp [xn] <;> ring

theorem edge_regular_four {Y:Four}{x t:ℂ}(xn:x≠0)(rg:reg Y (t/x)):
    x-Y 2*t≠0 ∧ x-Y 3*t≠0 ∧ Y 0*x-t≠0 ∧ Y 1*x-t≠0:=by
  have A(c:Fin 4):x-Y c*t=x*(1-Y c*(t/x)):=by field_simp [xn]
  have B(c:Fin 4):Y c*x-t=x*(Y c-t/x):=by field_simp [xn]
  exact ⟨by rw [A];exact mul_ne_zero xn (left_ne_zero_of_mul rg.1),
    by rw [A];exact mul_ne_zero xn (right_ne_zero_of_mul rg.1),
    by rw [B];exact mul_ne_zero xn (left_ne_zero_of_mul rg.2),
    by rw [B];exact mul_ne_zero xn (right_ne_zero_of_mul rg.2)⟩

private theorem num_score_flip {y x t:ℂ}(u:starRingEnd ℂ y*y=1)(h:x-y*t≠0):
    starRingEnd ℂ (-(y*t)/(x-y*t))+
      (-(y*starRingEnd ℂ x)/(starRingEnd ℂ t-y*starRingEnd ℂ x))=1:=by
  have e:=chirality_flip u x t
  have non:(-(starRingEnd ℂ y))*(starRingEnd ℂ t-y*starRingEnd ℂ x)≠0:=e ▸ ((map_ne_zero _).mpr h)
  have den:=right_ne_zero_of_mul non;have cy:=left_ne_zero_of_mul non
  simp only [map_div₀,map_neg,map_mul,e]
  rw [show -(starRingEnd ℂ y*starRingEnd ℂ t)=(-starRingEnd ℂ y)*(starRingEnd ℂ t) by ring,
    mul_div_mul_left _ _ cy];field_simp [den];ring

private theorem den_score_flip {y x t:ℂ}(u:starRingEnd ℂ y*y=1)(h:y*x-t≠0):
    starRingEnd ℂ (t/(y*x-t))+
      starRingEnd ℂ x/(y*starRingEnd ℂ t-starRingEnd ℂ x)= -1:=by
  have e:=inverse_chirality_flip u x t
  have non:(-(starRingEnd ℂ y))*(y*starRingEnd ℂ t-starRingEnd ℂ x)≠0:=e ▸ ((map_ne_zero _).mpr h)
  have den:=right_ne_zero_of_mul non;have cy:=left_ne_zero_of_mul non
  let v:=y*starRingEnd ℂ t-starRingEnd ℂ x
  have f:starRingEnd ℂ t/((-(starRingEnd ℂ y))*v)=(-y*starRingEnd ℂ t)/v:=by
    calc _=((-(starRingEnd ℂ y))*(-y*starRingEnd ℂ t))/((-(starRingEnd ℂ y))*v):=by
             congr 1;linear_combination -(starRingEnd ℂ t)*u
         _=_:=mul_div_mul_left _ _ cy
  rw [map_div₀,e,f];unfold v;rw [←add_div];apply (div_eq_iff den).mpr;ring

theorem score_node_exchange {Y:Four}(h:PhysicalPhase Y){x t:ℂ}(xn:x≠0)(tn:t≠0)(rg:reg Y (t/x)):
    starRingEnd ℂ (score Y (t/x))= -score Y (starRingEnd ℂ x/starRingEnd ℂ t):=by
  rw [score_edge Y xn,score_edge Y ((map_ne_zero _).mpr tn)]
  obtain ⟨a,b,c,d⟩:=edge_regular_four xn rg
  have n:=num_score_flip (h.circle 2) a;have m:=num_score_flip (h.circle 3) b
  have p:=den_score_flip (h.circle 0) c;have q:=den_score_flip (h.circle 1) d
  unfold scoreAt;simp only [map_sub,map_add]
  linear_combination n+m+p+q

#print axioms scattering_node_exchange
#print axioms score_node_exchange
#print axioms matter_node_exchange
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
