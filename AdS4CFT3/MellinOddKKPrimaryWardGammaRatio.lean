import AdS4CFT3.MellinOddKKCollinearDirectIncoming
import AdS4CFT3.MellinOddKKDescendantColumnProfile
/-!
# Absolute amputation of the threshold Ward head in gamma ratios

The unamputated Taylor coefficients carry the shifted factors
(A)_J/(A+1/2)_J. The true external Ward numerator removes the two
integer shifts. The result is the positive function
J! (p/2)_J / ((1/2)_J ((p+1)/2)_J). No division at p=1 or
at a formal zero of a charge factor is performed.
-/
namespace AdS4CFT3.MellinOddKKPrimaryWardGammaRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKChargeReadout (a₀ ward₀ head₀)
open MellinOddKKCollinearDirectIncoming (weight)
noncomputable section

def core (x:ℚ) (J:ℕ):ℚ:=(J.factorial:ℚ)*poch x J/(poch (1/2) J*poch (x+1/2) J)
def angle (x:ℚ) (J:ℕ):ℚ:=(x+J)*(x+J+1)/((x+1/2+J)*(x+1/2+J+1))
def scalar (p:ℚ):ℚ:=128*(p+1)*(p-1)/(3*(p+2)*p)

theorem ward (p:ℚ) (J:ℕ):ward₀ p J=scalar p*angle (p/2) J:=by
  unfold ward₀ scalar angle
  rw [show p+2*(J:ℚ)=2*(p/2+J) by ring,
    show 2*(p/2+J)+2=2*(p/2+J+1) by ring,
    show 2*(p/2+J)+1=2*(p/2+1/2+J) by ring,
    show 2*(p/2+J)+3=2*(p/2+1/2+J+1) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem poch_two (x:ℚ):poch x 2=x*(x+1):=by norm_num [poch];ring

theorem lift {x:ℚ} (h:0<x) (J:ℕ):
    poch (x+2) J=poch x J*((x+J)*(x+J+1)/(x*(x+1))):=by
  have D:=MellinOddKKDescendantColumnProfile.quotient h 2 J
  simp only [Nat.cast_ofNat,poch_two] at D
  rw [(div_eq_iff (positive h _).ne').mp D];ring

theorem angle_shift {x:ℚ} (hx:0<x) (J:ℕ):
    poch (x+2) J/poch ((x+1/2)+2) J=poch x J/poch (x+1/2) J*(angle x J/angle x 0):=by
  rw [lift hx,lift (by positivity:0<x+1/2)];unfold angle
  simp only [Nat.cast_zero,add_zero]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem amplitude {p:ℚ} (hp:1<p) (J:ℕ):
    weight (a₀ p) J/head₀ p 0 J=core (p/2) J:=by
  let x:=p/2
  have hx:0<x:=by dsimp [x];linarith
  have A:a₀ p=x+2:=by unfold x a₀;ring
  have Sp:scalar p≠0:=by unfold scalar;positivity [sub_pos.mpr hp,show 0<p by linarith]
  have w (j:ℕ):angle x j≠0:=by unfold angle;positivity
  have P:poch (1/2) J≠0:=(positive (by norm_num) _).ne'
  have G:weight (a₀ p) J=(poch x J/poch (x+1/2) J)*(angle x J/angle x 0)/4^J:=by
    unfold weight;rw [A,show x+2+1/2=(x+1/2)+2 by ring,←angle_shift hx]
    ring
  rw [G];unfold head₀ core
  simp only [Nat.cast_zero,mul_zero,add_zero,Nat.zero_add,Nat.zero_mul,ward]
  change ((poch x J/poch (x+1/2) J)*(angle x J/angle x 0)/(4:ℚ)^J)/
      (poch (1/2) J*(scalar p*angle x J)/((4:ℚ)^J*J.factorial*(scalar p*angle x 0)))=
      (J.factorial:ℚ)*poch x J/(poch (1/2) J*poch (x+1/2) J)
  field_simp [w 0,w J,Sp,P,(positive (by positivity:0<x+1/2) J).ne',
    show (J.factorial:ℚ)≠0 by positivity] <;> ring

#print axioms amplitude
end
end AdS4CFT3.MellinOddKKPrimaryWardGammaRatio
