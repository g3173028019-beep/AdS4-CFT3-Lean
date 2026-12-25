import AdS4CFT3.M2CherednikGeneratedPBW
import AdS4CFT3.M2CherednikWeylCoordinates
import AdS4CFT3.M2DunklFiniteSphericalState
/-! # Exact finite-N sphere projection in PBW coordinates
The physical sandwich eAe is detected by independent left and right
actions of every Weyl permutation. Its normal coefficients are constant
in the terminal label and transform by simultaneous relabeling of both
position and momentum. This is not a statement about the sphere trace. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged compressed relabel)
variable {N:ℕ}

def saturated (A:Coefficients N):Prop:=∀g:Group N,∀b:Exponent N,A (g,b)=A (1,b)
def simultaneous (A:Coefficients N):Prop:=∀h:Group N,∀b:Exponent N,
  A (1,transported h b)=relabel h (A (1,b))

theorem actual_right_projector (g:Group N):averaged N*permOp g=averaged N:=by
  change (((Fintype.card (Group N):ℂ)⁻¹) • ∑h:Group N,permOp h)*_=_
  rw [smul_mul_assoc,Finset.sum_mul]
  simp_rw [←perm_product]
  exact congrArg ((Fintype.card (Group N):ℂ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulRight g) (fun h:Group N=>permOp h))

theorem actual_left_projector (g:Group N):permOp g*averaged N=averaged N:=by
  apply LinearMap.ext;intro F
  exact M2DunklFinite.averaging_is_symmetric F g

theorem fixed_right_average (A:Op N)(h:∀g:Group N,A*permOp g=A):A*averaged N=A:=by
  change A*(((Fintype.card (Group N):ℂ)⁻¹) • ∑h:Group N,permOp h)=_
  rw [mul_smul_comm,Finset.mul_sum];simp only [h,Finset.sum_const,Finset.card_univ,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ M2DunklFinite.cardinal_unit,one_smul]

theorem fixed_left_average (A:Op N)(h:∀g:Group N,permOp g*A=A):averaged N*A=A:=by
  change (((Fintype.card (Group N):ℂ)⁻¹) • ∑h:Group N,permOp h)*A=_
  rw [smul_mul_assoc,Finset.sum_mul];simp only [h,Finset.sum_const,Finset.card_univ,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ M2DunklFinite.cardinal_unit,one_smul]

theorem compressed_iff_bifixed (T:Op N):compressed T=T ↔
    (∀g:Group N,T*permOp g=T) ∧ (∀g:Group N,permOp g*T=T):=by
  constructor
  · intro eq;constructor
    · intro g;calc
        T*permOp g=compressed T*permOp g:=by rw [eq]
        _=compressed T:=by unfold compressed;rw [mul_assoc,actual_right_projector]
        _=T:=eq
    · intro g;calc
        permOp g*T=permOp g*compressed T:=by rw [eq]
        _=compressed T:=by unfold compressed;rw [←mul_assoc,←mul_assoc,actual_left_projector]
        _=T:=eq
  · rintro ⟨hr,hl⟩;unfold compressed;rw [fixed_left_average T hl,fixed_right_average T hr]

theorem right_fixed_iff (c:ℂ)(A:Coefficients N):
    (∀g:Group N,normalAction N c A*permOp g=normalAction N c A) ↔ saturated A:=by
  simp_rw [right_weyl_coordinates,(faithful_normal_order c).eq_iff]
  constructor
  · intro h g b
    have e:=push_right_value g A 1 b
    rw [h g,one_mul] at e;exact e
  · intro h g;apply Finsupp.ext;intro u
    obtain ⟨⟨q,b⟩,rfl⟩:=(rightLabel g).surjective u
    change rightCoeffs g A (q*g,b)=A (q*g,b)
    rw [push_right_value];exact (h q b).trans (h (q*g) b).symm

theorem left_fixed_iff (c:ℂ)(A:Coefficients N)(right:saturated A):
    (∀g:Group N,permOp g*normalAction N c A=normalAction N c A) ↔ simultaneous A:=by
  simp_rw [left_weyl_coordinates,(faithful_normal_order c).eq_iff]
  constructor
  · intro h g b
    have e:=push_left_value g A 1 b
    rw [h g,mul_one,right g] at e;exact e
  · intro h g;apply Finsupp.ext;intro u
    obtain ⟨⟨q,b⟩,rfl⟩:=(leftLabel g).surjective u
    change leftCoeffs g A (g*q,momentumPerm g b)=A (g*q,momentumPerm g b)
    rw [←transport_is_rename,push_left_value,right q,right (g*q),h]

theorem physical_pbw_criterion (c:ℂ)(A:Coefficients N):
    compressed (normalAction N c A)=normalAction N c A ↔ saturated A ∧ simultaneous A:=by
  rw [compressed_iff_bifixed,right_fixed_iff]
  exact and_congr_right (fun h=>left_fixed_iff c A h)

#print axioms physical_pbw_criterion
end AdS4CFT3.M2CherednikPBW
