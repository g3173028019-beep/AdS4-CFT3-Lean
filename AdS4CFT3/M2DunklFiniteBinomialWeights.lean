import AdS4CFT3.M2DunklFiniteTrueWeylCoefficient
/-! # Binomial factors in the physical normalization of mixed M2 currents
Replacing a formal-source coefficient by a normalized symmetrized
mixed trace changes the cubic leading contact and the one-trace
quantum contact by different ratios. All ratios below follow from
ordinary finite Weyl-word multiplicities, not a large-rank limit. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite

theorem twice_changed_binomial (d a:ℕ):
    (d+1).choose (a+2)*(a+2)*(a+1)=(d+1)*(d.choose a*(d-a)):=by
  rw [←Nat.add_one_mul_choose_eq d (a+1),mul_assoc,Nat.choose_succ_right_eq]

theorem triple_changed_binomial (a b:ℕ):
    (a+b).choose a*(a+b+1)*(a+b+2)*(a+b+3)=
      (a+b+3).choose a*(b+1)*(b+2)*(b+3):=by
  let n:=a+b
  have stepRow (k:ℕ):((n+k).choose a)*(n+k+1)=((n+k+1).choose a)*(b+k+1):=by
    rw [Nat.choose_mul_succ_eq,show n+k+1-a=b+k+1 by unfold n;omega]
  have h0:=stepRow 0;have h1:=stepRow 1;have h2:=stepRow 2
  dsimp only [n,Nat.add_zero] at h0 h1 h2
  calc
    _=((a+b+1).choose a*(a+b+2))*(b+1)*(a+b+3):=by rw [h0];ring
    _=((a+b+2).choose a*(a+b+3))*(b+1)*(b+2):=by rw [h1];ring
    _=_:=by rw [h2];ring

theorem binomial_unit {d j:ℕ}(h:j≤d):(d.choose j:ℂ)≠0:=by
  exact_mod_cast (Nat.choose_pos h).ne'

theorem cubic_leading_normalization (a b:ℕ):
    (((a+b+3).choose a:ℂ)⁻¹)*
      (3*((a:ℂ)+b+3)*((Fintype.card (Places (a+b+2)):ℂ)⁻¹/2*((a:ℂ)+1)*(a+2)))*
       ((a+b+4).choose (a+2):ℂ)=3*((b:ℂ)+3):=by
  have hp:=congrArg (fun z:ℕ=>(z:ℂ)) (twice_changed_binomial (a+b+3) a)
  rw [show a+b+3-a=b+3 by omega] at hp
  have hc:=congrArg (fun z:ℕ=>(z:ℂ)) (exact_number_of_placements (a+b+2))
  push_cast at hp hc
  have hz:=binomial_unit (show a≤a+b+3 by omega)
  have k:=places_card_nonzero (a+b+2)
  rw [show a+b+3+1=a+b+4 by omega] at hp
  have chooseRow:((a:ℂ)+1)*(a+2)*((a+b+4).choose (a+2):ℂ)=
      ((a:ℂ)+b+4)*(((a+b+3).choose a:ℂ)*((b:ℂ)+3)):=by linear_combination hp
  have measure:((a:ℂ)+b+3)*(a+b+4)=2*(Fintype.card (Places (a+b+2)):ℂ):=by linear_combination -hc
  calc
    _=(((a+b+3).choose a:ℂ)⁻¹*3*((a:ℂ)+b+3)*(Fintype.card (Places (a+b+2)):ℂ)⁻¹/2)*
        (((a:ℂ)+1)*(a+2)*((a+b+4).choose (a+2):ℂ)):=by ring
    _=(((a+b+3).choose a:ℂ)⁻¹*((a+b+3).choose a:ℂ))*(3/2)*
        ((((a:ℂ)+b+3)*(a+b+4))*(Fintype.card (Places (a+b+2)):ℂ)⁻¹)*((b:ℂ)+3):=by
          rw [chooseRow];ring
    _=_:=by rw [inv_mul_cancel₀ hz,measure,mul_assoc (2:ℂ),mul_inv_cancel₀ k];ring

theorem cubic_single_normalization (a b:ℕ)(sigma:ℂ):
    (((a+b+3).choose a:ℂ)⁻¹)*(sigma*(((a:ℂ)+b+3)*(a+b+2)*(a+b+1))/4)*
      ((a+b).choose a:ℂ)=sigma*(((b:ℂ)+3)*(b+2)*(b+1))/4:=by
  have h:=congrArg (fun z:ℕ=>(z:ℂ)) (triple_changed_binomial a b)
  push_cast at h
  have hz:=binomial_unit (show a≤a+b+3 by omega)
  have chooseRow:(((a:ℂ)+b+3)*(a+b+2)*(a+b+1))*((a+b).choose a:ℂ)=
      ((a+b+3).choose a:ℂ)*(((b:ℂ)+3)*(b+2)*(b+1)):=by linear_combination h
  calc
    _=(sigma/4)*(((a+b+3).choose a:ℂ)⁻¹*
      ((((a:ℂ)+b+3)*(a+b+2)*(a+b+1))*((a+b).choose a:ℂ))):=by ring
    _=_:=by rw [chooseRow,←mul_assoc (((a+b+3).choose a:ℂ)⁻¹),inv_mul_cancel₀ hz];ring

#print axioms cubic_leading_normalization
#print axioms cubic_single_normalization
end AdS4CFT3.M2DunklFinite
