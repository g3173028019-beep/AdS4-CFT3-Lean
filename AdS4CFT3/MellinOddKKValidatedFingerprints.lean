import AdS4CFT3.MellinOddKKChargeReadout
/-!
# First kernel-reduced symbolic OPE fingerprints

These certificates evaluate the charge program at an indeterminate,
not at finite samples of p. All denominator and numerator coefficients are
checked with reduction in Lean's kernel. The closed functions are then
transported to the unoptimized four-index primary and to its cofinal
physical odd-charge lattice. These small rows also fix the normalization
against which larger symbolic results can be compared.
-/
namespace AdS4CFT3.MellinOddKKValidatedFingerprints
open Filter
open MellinOddKKChargeCircuit MellinChargeGermCertificate MellinChargePolynomialKernel
open MellinOddKKChargeReadout (spectrum primary_read)
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

@[simp] theorem add_rf (a b:Entry) : (a+b).rf=plusR a.rf b.rf:=rfl
@[simp] theorem sub_rf (a b:Entry) : (a-b).rf=plusR a.rf (negR b.rf):=rfl
@[simp] theorem mul_rf (a b:Entry) : (a*b).rf=timesR a.rf b.rf:=rfl
@[simp] theorem div_rf (a b:Entry) : (a/b).rf=divR a.rf b.rf:=rfl

theorem base : (primary Entry.charge 0 0).rf=⟨[1],[1]⟩ := by
  rw [primary]
  decide +kernel

theorem spinTwo : (primary Entry.charge 0 1).rf=⟨[0,16/3,8/3],[3,4,1]⟩:=by
  rw [primary]
  simp only [finSum,Fin.val_last]
  rw [primary]
  decide +kernel

/-- Scalar threshold and spin-two primary as rational functions with
known coefficients. The underlying analytic block normalization is
included in the finite circuit. -/
theorem first_rows :
    (∀ᶠ p:ℚ in atTop,spectrum p 0 0=1) ∧
    (∀ᶠ p:ℚ in atTop,spectrum p 0 1=8*p*(p+2)/(3*(p+1)*(p+3))) := by
  constructor
  · have v:=Entry.result _ base
    filter_upwards [v] with p hp
    simpa [primary_read,eval] using hp
  · have v:=Entry.result _ spinTwo
    filter_upwards [v,eventually_gt_atTop (0:ℚ)] with p hp pos
    simp only [primary_read,Entry.charge_val,eval] at hp
    rw [hp]
    field_simp (disch:=positivity);ring

#print axioms first_rows
end AdS4CFT3.MellinOddKKValidatedFingerprints
