import AdS4CFT3.TwistedABJMStarGenericHandleLimit
/-! # Strict common phase of the compact singular competing sector
For unitary reciprocal seed fugacities, the rank-two V branch's
microscopic limiting handle is a strictly positive real number.
The two separately divergent tangent edges produce positive
rescaled determinant; the two chiral quadratic coefficients each
have positive boundary signs. This is a genuine sign statement
about the collateral singular sector, not a positivity assumption
for arbitrary other Bethe vacua off the reciprocal surface. -/
noncomputable section
open scoped Classical Matrix Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix

def unitGap (u:ℂ):ℝ:=‖1-u‖^2

theorem unitGap_positive {u:ℂ}(h:u≠1):0<unitGap u:=
  sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))
theorem unitGap_complex (u:ℂ):(unitGap u:ℂ)=(1-u)*(1-conj u):=by
  rw [unitGap,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sub,map_one]

theorem unitary_gap_ratio {u:ℂ}(H:‖u‖=1):
    (u-1)^2/u= -(unitGap u:ℂ):=by
  have nz:u≠0:=by intro e;rw [e,norm_zero] at H;exact zero_ne_one H
  rw [unitGap_complex,←Complex.inv_eq_conj H]
  field_simp [nz] <;>ring

theorem unitary_four_chiral_positive {a b r:ℂ}(A:‖a‖=1)(B:‖b‖=1)(R:‖r‖=1):
    relativeChiral a b 0 r=((unitGap (r/a)*unitGap (r/b):ℝ):ℂ):=by
  have nz(z:ℂ)(h:‖z‖=1):z≠0:=by intro e;rw [e,norm_zero] at h;exact zero_ne_one h
  have cA:conj (r/a)=a/r:=by rw [←Complex.inv_eq_conj (by rw [norm_div,R,A,div_one]),inv_div]
  have cB:conj (r/b)=b/r:=by rw [←Complex.inv_eq_conj (by rw [norm_div,R,B,div_one]),inv_div]
  rw [Complex.ofReal_mul,unitGap_complex,unitGap_complex,cA,cB]
  simp only [relativeChiral,neg_zero,Complex.exp_zero,mul_one]
  field_simp [nz a A,nz b B,nz r R] <;>ring

theorem unitary_pair_vector_positive (x:Fin 2→ℂ)(X:∀i,‖x i‖=1):
    vectorWeyl x=(unitGap (x 1/x 0):ℂ):=by
  rw [physical_pair_weyl_vector,unitGap_complex,←Complex.inv_eq_conj (by rw [norm_div,X,X,div_one]),inv_div]

namespace CollisionData
variable {k:ℕ}(D:CollisionData k)
theorem compact_star_seed_roots (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ‖D.y₀‖=1 ∧ ‖D.z₀‖=1:=by
  constructor
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.pos.ne').mp
    rw [←norm_pow,D.yPower,norm_mul,norm_pow,norm_mul,A,B,T,mul_one,one_pow,mul_one]
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) D.pos.ne').mp
    have h:=congrArg norm D.zPower
    simpa only [norm_mul,T,one_mul,norm_pow,norm_one] using h

theorem compact_star_boundary_handle_one_positive_phase (A:‖D.a‖=1)(B:‖D.b‖=1)(T:‖D.τ‖=1):
    ∃R:ℝ,0<R ∧ D.extendedHandle (0,0)=(R:ℂ):=by
  obtain ⟨Y,Z⟩:=D.compact_star_seed_roots A B T
  let fa:ℂ:=(D.a/D.y₀)^k
  let fb:ℂ:=(D.b/D.y₀)^k
  let α:=unitGap fa;let β:=unitGap fb;let γ:=unitGap (D.a/D.b)
  have faU:‖fa‖=1:=by simp [fa,norm_div,A,Y]
  have fbU:‖fb‖=1:=by simp [fb,norm_div,B,Y]
  have ABU:‖D.a/D.b‖=1:=by rw [norm_div,A,B,div_one]
  have αp:0<α:=unitGap_positive (sub_ne_zero.mp D.normalA)
  have βp:0<β:=unitGap_positive (sub_ne_zero.mp D.normalB).symm
  have γp:0<γ:=unitGap_positive (fun h=>D.distinct ((div_eq_one_iff_eq D.nb).mp h))
  obtain ⟨NA,NB,UA,UB⟩:=D.initial_normal_scales
  have ea: (D.nA 0)^2/(1+D.nA 0)= -(α:ℂ):=by
    rw [D.nA_zero];change (fa-1)^2/(1+(fa-1))=_
    rw [show 1+(fa-1)=fa by ring];exact unitary_gap_ratio faU
  have eb: (D.nB 0)^2/(1-D.nB 0)= -(β:ℂ):=by
    rw [D.nB_zero];change (1-fb)^2/(1-(1-fb))=_
    rw [show 1-(1-fb)=fb by ring,show (1-fb)^2=(fb-1)^2 by ring]
    exact unitary_gap_ratio fbU
  have eg:(D.a-D.b)^2/(D.a*D.b)= -(γ:ℂ):=by
    rw [←unitary_gap_ratio ABU];field_simp [D.na,D.nb] <;>ring
  have eaC:(D.a-D.b)^2*(1+D.nA 0)/(D.a*D.b*(D.nA 0)^2)=((γ/α:ℝ):ℂ):=by
    calc
      _=((D.a-D.b)^2/(D.a*D.b))/((D.nA 0)^2/(1+D.nA 0)):=by
        field_simp [D.na,D.nb,NA,UA] <;>ring
      _=_:=by rw [eg,ea,neg_div_neg_eq,Complex.ofReal_div]
  have ebC:(D.a-D.b)^2*(1-D.nB 0)/(D.a*D.b*(D.nB 0)^2)=((γ/β:ℝ):ℂ):=by
    calc
      _=((D.a-D.b)^2/(D.a*D.b))/((D.nB 0)^2/(1-D.nB 0)):=by
        field_simp [D.na,D.nb,NB,UB] <;>ring
      _=_:=by rw [eg,eb,neg_div_neg_eq,Complex.ofReal_div]
  let r:=D.sA (0,0);let s:=D.sB (0,0)
  have rU:‖r‖=1:=by simp [r,sA_zero,norm_div,norm_mul,Z,A,Y]
  have sU:‖s‖=1:=by simp [s,sB_zero,norm_div,norm_mul,Z,B,Y]
  let C₁:=unitGap (r/D.a)*unitGap (r/D.b)
  let C₂:=unitGap (s/D.a)*unitGap (s/D.b)
  have C₁p:0<C₁:=mul_pos (unitGap_positive (fun z=>D.specAa (by simpa only [r,sA_zero] using (div_eq_one_iff_eq D.na).mp z)))
    (unitGap_positive (fun z=>D.specAb (by simpa only [r,sA_zero] using (div_eq_one_iff_eq D.nb).mp z)))
  have C₂p:0<C₂:=mul_pos (unitGap_positive (fun z=>D.specBa (by simpa only [s,sB_zero] using (div_eq_one_iff_eq D.na).mp z)))
    (unitGap_positive (fun z=>D.specBb (by simpa only [s,sB_zero] using (div_eq_one_iff_eq D.nb).mp z)))
  let x:=D.physicalLow (0,0);let y:=D.physicalHigh (0,0)
  have XU(i:Fin 2):‖x i‖=1:=by
    unfold x;rw [D.actual_roots_at_origin.1];fin_cases i
    · change ‖D.y₀/D.a‖=1;rw [norm_div,Y,A,div_one]
    · change ‖D.y₀/D.b‖=1;rw [norm_div,Y,B,div_one]
  have YU(j:Fin 2):‖y j‖=1:=by
    unfold y;rw [D.actual_roots_at_origin.2];fin_cases j
    · exact Y
    · exact Z
  let Vx:=unitGap (x 1/x 0);let Vy:=unitGap (y 1/y 0)
  have xsep:x 0≠x 1:=by unfold x;rw [D.actual_roots_at_origin.1];exact D.distinct_initial_roots.1
  have ysep:y 0≠y 1:=by unfold y;rw [D.actual_roots_at_origin.2];exact D.distinct_initial_roots.2
  have nzx:x 0≠0:=by intro h;have H:=XU 0;rw [h,norm_zero] at H;exact zero_ne_one H
  have nzy:y 0≠0:=by intro h;have H:=YU 0;rw [h,norm_zero] at H;exact zero_ne_one H
  have vx:0<Vx:=unitGap_positive (fun z=>xsep.symm ((div_eq_one_iff_eq nzx).mp z))
  have vy:0<Vy:=unitGap_positive (fun z=>ysep.symm ((div_eq_one_iff_eq nzy).mp z))
  let coeff:ℝ:=(((k:ℝ)^2*α*β)^2*((γ/α)*C₁*(γ/β)*C₂))/(Vx*Vy)^2
  have kp:0<(k:ℝ):=by exact_mod_cast D.pos
  have cp:0<coeff:=by unfold coeff;positivity
  refine ⟨coeff,cp,?_⟩
  unfold extendedHandle
  rw [D.star_boundary_determinant,ea,eb,D.star_boundary_chirals,eaC,ebC,
    unitary_four_chiral_positive A B rU,unitary_four_chiral_positive A B sU,
    unitary_pair_vector_positive x XU,unitary_pair_vector_positive y YU]
  change ((k:ℂ)^2*(-(α:ℂ))*(-(β:ℂ)))^2*
      (((γ/α:ℝ):ℂ)*(C₁:ℂ)*((γ/β:ℝ):ℂ)*(C₂:ℂ))/((Vx:ℂ)*(Vy:ℂ))^2=_
  unfold coeff;push_cast;ring

#print axioms compact_star_boundary_handle_one_positive_phase
end CollisionData
end AdS4CFT3.Twisted.CyclicSector.Star

