import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
/-!
# Depth-length ratios of the physical leading collinear weight

At fixed target spin J, different radial and higher ancestor
spin weights share the same leading weight. Both shift ratios
follow from exchanging finite rising ladders and the original
4^J factor; the remaining product lengths depend only on the
radial depth or spin displacement, not the large spin itself.
-/
namespace AdS4CFT3.MellinOddKKRelativeSpinSource
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
noncomputable section

def radial (A:ℚ) (J q:ℕ):ℚ:=
  poch (A+J) q*poch (A+1/2) q/(poch A q*poch (A+J+1/2) q)

def spin (A:ℚ) (J k:ℕ):ℚ:=
  poch (A+J) (2*k)/(16^k*poch (A+J+1/2) (2*k))

theorem swap {A:ℚ} (hA:0<A) (J q:ℕ):
    poch (A+q) J=poch A J*poch (A+J) q/poch A q:=by
  have P:poch A q≠0:=(positive hA _).ne'
  apply (eq_div_iff P).2
  have H:poch A q*poch (A+q) J=poch A J*poch (A+J) q:=by
    rw [←append,←append,Nat.add_comm]
  linear_combination H

theorem weight_radial {A:ℚ} (hA:0<A) (J q:ℕ):
    weight (A+q) J=weight A J*radial A J q:=by
  unfold weight radial
  rw [show A+q+1/2=(A+1/2)+q by ring,swap hA,swap (by positivity:0<A+1/2)]
  have P:poch A q≠0:=(positive hA _).ne'
  have Q:poch (A+1/2) q≠0:=(positive (by positivity) _).ne'
  have R:poch (A+1/2) J≠0:=(positive (by positivity) _).ne'
  have S:poch (A+J+1/2) q≠0:=(positive (by positivity) _).ne'
  rw [show A+1/2+(J:ℚ)=A+J+1/2 by ring]
  field_simp [P,Q,R,S] <;> ring

theorem weight_spin {A:ℚ} (hA:0<A) (J k:ℕ):
    weight A (J+2*k)=weight A J*spin A J k:=by
  unfold weight spin
  rw [append A J (2*k),append (A+1/2) J (2*k),pow_add,pow_mul]
  norm_num only [show (4:ℚ)^2=16 by norm_num]
  rw [show A+1/2+(J:ℚ)=A+J+1/2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem weight_pos {A:ℚ} (hA:0<A) (J:ℕ):0<weight A J:=by
  unfold weight
  exact div_pos (positive hA _) (mul_pos (by positivity) (positive (by positivity) _))

#print axioms weight_radial
#print axioms weight_spin
end
end AdS4CFT3.MellinOddKKRelativeSpinSource
