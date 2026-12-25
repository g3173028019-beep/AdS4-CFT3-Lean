import AdS4CFT3.MellinOddKKValidatedFingerprints
/-!
# Kernel-certified first descendant-subtracted scalar charge fingerprint

Here the twist-zero scalar and spin-two ancestor certificates are used
before reducing the first genuinely radial row. This tests nontrivial
descendant subtraction on the indeterminate external charge, not a list
of special integer charges. The decision procedure is kernel reduction;
no native oracle axiom is introduced.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialFingerprint
open Filter Asymptotics
open MellinOddKKChargeCircuit MellinChargeGermCertificate MellinChargePolynomialKernel
open MellinOddKKValidatedFingerprints
open MellinOddKKChargeReadout (spectrum primary_read)
open MellinOddKKChargeValuation (oddCharge oddCharge_atTop radialAngularPower)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 32000 in
theorem firstRadial : (primary Entry.charge 1 0).rf=
    ⟨[-20/3,4/3,13/3,1],[7/2,9/2,1]⟩:=by
  rw [primary]
  simp only [finSum,Fin.val_last,Fin.val_castSucc,Nat.sub_zero,Nat.zero_add]
  simp only [div_rf,sub_rf,add_rf,mul_rf,base,spinTwo]
  decide +kernel

theorem charge_formula : ∀ᶠ p:ℚ in atTop,
    spectrum p 1 0=2*(p-1)*(p+2)*(3*p+10)/(3*(p+1)*(2*p+7)) := by
  have v:=Entry.result _ firstRadial
  filter_upwards [v,eventually_gt_atTop (0:ℚ)] with p hp pos
  simp only [primary_read,Entry.charge_val,eval] at hp
  rw [hp]
  field_simp (disch:=positivity);ring

/-- The first radial mixed coefficient grows linearly with unit slope.
This is genuinely a primary, with the spin-two ancestor removed. -/
theorem large_charge :
    (fun b=>spectrum (oddCharge b) 1 0) ~[atTop] (fun b=>oddCharge b) := by
  have law:=MellinOddKKChargeReadout.large_odd 1 0
  have e:radialAngularPower 1 0=some (1,1):=by
    unfold radialAngularPower MellinOddKKChargeValuation.row
    rw [firstRadial];decide +kernel
  rw [e] at law
  simpa using law.2

#print axioms charge_formula
#print axioms large_charge
end AdS4CFT3.MellinOddKKFirstRadialFingerprint
