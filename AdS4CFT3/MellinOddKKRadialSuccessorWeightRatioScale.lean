import AdS4CFT3.MellinOddKKGeneralRadialShellRatio
/-!
# Exact four-leg scale component of the physical radial-successor shift

Peel the first two original falling spin factors and one original
rising charge factor. No division by a falling factorial or physical
angular readout is required, so possible zero angular contributions
are retained.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (poch_front positive)
open MellinOddKKGeneralRadialShellRatio (scaleFactor)
noncomputable section

theorem falling_shift (J r:ℕ) (HJ:2≤J):
    J.descFactorial (2*(r+1))=J*(J-1)*(J-2).descFactorial (2*r):=by
  calc
    _=((J-2)+1+1).descFactorial (2*r+1+1):=by
      rw [show J-2+1+1=J by omega,show 2*r+1+1=2*(r+1) by omega]
    _=(J-2+1+1)*((J-2+1)*(J-2).descFactorial (2*r)):=by
      rw [Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ]
    _=_:=by rw [show J-2+1+1=J by omega,show J-2+1=J-1 by omega];ring

theorem scale_shift {A:ℚ} (HA:0<A) (J r:ℕ) (HJ:2≤J):
    scaleFactor A J (r+1)=
      ((J:ℚ)*((J:ℚ)-1)*(A-1/2)/(4*A^3))*
        scaleFactor (A+1) (J-2) r:=by
  have P:poch (A+1) r≠0:=(positive (by positivity) _).ne'
  have F:(4:ℚ)^r≠0:=pow_ne_zero _ (by norm_num)
  unfold scaleFactor
  rw [falling_shift J r HJ,poch_front (A-1/2) r,poch_front A r,pow_succ,
    show A-1/2+1=A+1-1/2 by ring]
  simp only [Nat.cast_mul,Nat.cast_sub (by omega:1≤J),Nat.cast_one]
  field_simp [HA.ne',P,F] <;> ring

-- Direct kernel compile, no independent transitive axiom diagnostic.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
