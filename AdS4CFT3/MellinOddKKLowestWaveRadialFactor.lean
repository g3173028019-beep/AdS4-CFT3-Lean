import AdS4CFT3.MellinOddKKGeneralRadialShellRatio
import AdS4CFT3.MellinOddKKCenteredBetaMoments
/-!
# Exact relative radial coefficient in binomial lowest-wave form

The original two negative rising factors of the r-th radial
coefficient reflect into a positive complementary ladder and
the binomial d choose r, with the original (-1)^r retained.
This is a genuine normalization identity, not a cancellation
of absolute values.
-/
namespace AdS4CFT3.MellinOddKKLowestWaveRadialFactor
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (reflected positive)
open MellinOddKKCenteredBetaMoments (one_poch)
open MellinOddKKGeneralRadialShellRatio (radialFactor)
noncomputable section

theorem negative (d r:ℕ) (h:r≤d):
    poch (-(d:ℚ)) r=(-1:ℚ)^r*(d.choose r:ℚ)*(r.factorial:ℚ):=by
  let D:=d-r
  have E:-(d:ℚ)=1-(1+(D:ℚ))-r:=by unfold D;rw [Nat.cast_sub h];ring
  have A:poch (1+(D:ℚ)) r=(d.choose r:ℚ)*(r.factorial:ℚ):=by
    have T:poch 1 D*poch (1+(D:ℚ)) r=poch 1 d:=by
      rw [←append,show D+r=d by unfold D;omega]
    rw [one_poch,one_poch] at T
    have C:((d.choose r:ℕ):ℚ)*(r.factorial:ℚ)*(D.factorial:ℚ)=d.factorial:=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have D0:(D.factorial:ℚ)≠0:=by positivity
    apply (mul_right_inj' D0).mp
    linear_combination T-C
  rw [E,reflected,A]
  ring

theorem exact {A:ℚ} (hA:1/2<A) (J d r:ℕ) (R:r≤d) (H:2*d≤J):
    radialFactor A J d r=(-1:ℚ)^r*(d.choose r:ℚ)*poch (2*A+J-1/2+((d-r:ℕ):ℚ)) r/
      poch (1/2+J-r) r:=by
  have X:3/2-2*A-J-d=1-(2*A+J-1/2+((d-r:ℕ):ℚ))-r:=by
    rw [Nat.cast_sub R];ring
  unfold radialFactor
  rw [X,reflected,negative d r R]
  have E:(-1:ℚ)^r*(-1)^r=1:=by rw [←mul_pow];norm_num
  have F:(r.factorial:ℚ)≠0:=by positivity
  have K:(r:ℚ)≤J:=by exact_mod_cast (show r≤J by omega)
  have P:poch (1/2+J-r) r≠0:=(positive (by linarith) _).ne'
  let s:ℚ:=(-1)^r
  let u:=poch (2*A+J-1/2+((d-r:ℕ):ℚ)) r
  let c:ℚ:=d.choose r
  let f:ℚ:=r.factorial
  let v:=poch (1/2+J-r) r
  have E':s*s=1:=E
  have F':f≠0:=F
  change s*(s*u)*(s*c*f)/(v*f)=s*c*u/v
  calc
    _=((s*s)*s*c*u*f)/(v*f):=by congr 1 <;> ac_rfl
    _=(s*c*u)*f/(v*f):=by rw [E',one_mul]
    _=_:=mul_div_mul_right _ _ F' 

#print axioms exact
end
end AdS4CFT3.MellinOddKKLowestWaveRadialFactor
