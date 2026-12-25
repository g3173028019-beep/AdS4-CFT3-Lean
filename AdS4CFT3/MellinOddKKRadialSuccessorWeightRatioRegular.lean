import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRadial
import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioScale
import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioRegularEnvelope
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-!
# Depth-independent physical radial-successor weight in regular support

Combine the three actually verified original radial, four-leg scale
and regular envelope ratios. The total coefficient is independent
of the inward depth. The physical clipped raw-envelope ratio is not
a premise here and clipped support is not asserted by this theorem.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section

def successorK (A:ℚ) (J:ℕ):ℚ:=
    (J:ℚ)*(J-1)*(A-1/2)*(A+J-1/2)/
      (A*((J:ℚ)-3/2)*((J:ℚ)-1/2)*(A+J-1))

-- Clear products of abstract nonzero factors before instantiating the
-- physical affine factors; no inverse of an expanded polynomial is left.
theorem abstract_prefactors (a x y e t z r j1 j2 u v:ℚ)
    (ha:a≠0) (hy:y≠0) (he:e≠0) (ht:t≠0) (hr:r≠0) (h1:j1≠0) (h2:j2≠0):
    (4*a^2*x/(e*t*y))*((-t)*e*z/(r*j1*j2))*(u*v/(4*a^3))=
      -(u*v*x/(a*j1*j2*y))*z/r:=by
  field_simp [ha,hy,he,ht,hr,h1,h2] <;> ring

theorem prefactors {A J e r:ℚ} (HA:1/2<A) (HJ:2≤J) (HE:0≤e) (HR:0≤r):
    (4*A^2*(A+J-1/2)/((e+1)*(2*A+J+e-1/2)*(A+J-1)))*
    ((3/2-2*A-J-(e+1))*(e+1)*(J-r-3/2)/((r+1)*(J-3/2)*(J-1/2)))*
    (J*(J-1)*(A-1/2)/(4*A^3)) =
      -(J*(J-1)*(A-1/2)*(A+J-1/2)/(A*(J-3/2)*(J-1/2)*(A+J-1)))*
        (J-r-3/2)/(r+1):=by
  have AP:0<A:=by linarith
  have EX:0<e+1:=by linarith
  have TX:0<2*A+J+e-1/2:=by linarith
  have AX:0<A+J-1:=by linarith
  have RX:0<r+1:=by linarith
  have J1:0<J-3/2:=by linarith
  have J2:0<J-1/2:=by linarith
  rw [show 3/2-2*A-J-(e+1)=-(2*A+J+e-1/2) by ring]
  exact abstract_prefactors A (A+J-1/2) (A+J-1) (e+1)
    (2*A+J+e-1/2) (J-r-3/2) (r+1) (J-3/2) (J-1/2)
    (J*(J-1)) (A-1/2) AP.ne' AX.ne' EX.ne' TX.ne' RX.ne' J1.ne' J2.ne' 

attribute [local irreducible] clipped radialFactor scaleFactor

theorem regular_weight_shift {A:ℚ} (HA:1/2<A) (J e r:ℕ)
    (HJ:2*(r+1)≤J) (Hreg:2*(e+1)≤J):
    clipped A J (e+1)*radialFactor A J (e+1) (r+1)*scaleFactor A J (r+1)=
      (-successorK A J*((J:ℚ)-r-3/2)/(r+1))*
        (clipped (A+1) (J-2) e*radialFactor (A+1) (J-2) e r*scaleFactor (A+1) (J-2) r):=by
  let kc:ℚ:=4*A^2*(A+J-1/2)/(((e:ℚ)+1)*(2*A+J+e-1/2)*(A+J-1))
  let kr:ℚ:=(3/2-2*A-J-((e:ℚ)+1))*((e:ℚ)+1)*((J:ℚ)-r-3/2)/
    (((r:ℚ)+1)*((J:ℚ)-3/2)*((J:ℚ)-1/2))
  let ks:ℚ:=(J:ℚ)*(J-1)*(A-1/2)/(4*A^3)
  let C:=clipped (A+1) (J-2) e
  let R:=radialFactor (A+1) (J-2) e r
  let S:=scaleFactor (A+1) (J-2) r
  have H2:2≤J:=by omega
  have AP:0<A:=by linarith
  have Cshift:clipped A J (e+1)=kc*C:=by
    unfold kc C clipped
    rw [if_pos Hreg,if_pos (by omega:2*e≤J-2)]
    exact regular_envelope_shift HA J e Hreg
  have E:kc*kr*ks=
      -successorK A J*((J:ℚ)-r-3/2)/(r+1):=by
    unfold kc kr ks successorK
    exact prefactors HA (by exact_mod_cast H2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Cshift,radial_shift A J (e+1) r HJ (by omega),scale_shift AP J r H2]
  simp only [Nat.cast_succ]
  change (kc*C)*(kr*R)*(ks*S)=
    (-successorK A J*((J:ℚ)-r-3/2)/(r+1))*(C*R*S)
  calc
    _=(kc*kr*ks)*(C*R*S):=by ac_rfl
    _=_:=by rw [E]

-- Direct kernel check of the new physical regular identity.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
