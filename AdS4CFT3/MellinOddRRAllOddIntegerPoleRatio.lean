import AdS4CFT3.MellinOddRROddSevenCollinearInverse
/-!
# Integer reciprocal-pole projector factors without repeated factorial expansion

The exact outer RR finite mixture uses integer positive
starting parameters. Ratios of their rising factors reduce
to one neighboring factorial product via the established
ascending-factorial shift. This is valid for every spin
and every actual finite mixture component.
-/
namespace AdS4CFT3.MellinOddRRAllOddIntegerPoleRatio
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKCenteredBetaMoments (one_poch)
open MellinOddRROddSevenCollinearInverse (factorial_rise)
noncomputable section

theorem factorial_extension (a d:ℕ):
    ((a+d).factorial:ℚ)=(a.factorial:ℚ)*poch (a+1) d:=by
  rw [←one_poch,←one_poch,append]
  rw [add_comm]

theorem ratio (a b J:ℕ) (H:a≤b+1):
    poch ((a:ℚ)+1) J/poch ((b:ℚ)+1) (J+1)=
      (b.factorial:ℚ)/((a.factorial:ℚ)*poch ((J:ℚ)+a+1) (b+1-a)):=by
  rw [factorial_rise,factorial_rise]
  have E:b+(J+1)=(a+J)+(b+1-a):=by omega
  rw [E,factorial_extension (a+J) (b+1-a)]
  have F:((a+J:ℕ):ℚ)+1=(J:ℚ)+a+1:=by push_cast;ring
  rw [F]
  field_simp (disch:=first | positivity | exact (MellinOddKKPrimaryAngularNormalization.positive (by positivity) _).ne') <;> ring

#print axioms ratio
end
end AdS4CFT3.MellinOddRRAllOddIntegerPoleRatio
