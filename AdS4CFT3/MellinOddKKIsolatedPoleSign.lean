import AdS4CFT3.MellinOddKKSignedThresholdAudit
/-!
# Absolute single-channel test with independent Barnes normalizations

The first visible odd mixed pole is at s=7 in [0040], not s=3.
The zeros at 3 and 5 are already included in the ancillary polynomial.
At this pole no lower *long* descendant subtraction is possible.
The Barnes angular factor and actual positive scalar superblock head
take its residue to the physical OPE normalization. All π powers and
the distinction between an OPE coefficient and its doubled odd dDisc
are kept; there is no adjustable overall normalization.
-/
namespace AdS4CFT3.MellinOddKKIsolatedPoleSign
open Real
open MellinOddKKSignedThresholdAudit (raw_tree raw_loop halfG source superHead visible cut)
noncomputable section

def barnes:ℝ:=Gamma (7/2)^4/Gamma 7
def integrated:ℝ:=3*visible*barnes/(π^2*superHead)

theorem barnes_value : barnes=1125*π^2/65536 := by
  have G7:Gamma 7=720:=by convert! Gamma_nat_eq_factorial 6 using 1 <;> norm_num
  unfold barnes;rw [halfG.2.1,G7]
  rw [show (15*sqrt π/8:ℝ)^4=(15/8:ℝ)^4*(sqrt π^2)^2 by ring,
    sq_sqrt pi_nonneg]
  ring

theorem isolated_loop : integrated=1828915200 := by
  unfold integrated
  rw [raw_loop.2.2.2,barnes_value,raw_tree.2.2.2]
  field_simp [pi_ne_zero] <;> ring

/-- Sign consistency is internal to the original Mellin sources,
while literal insertion of the published positive +576 fails. -/
theorem distinguish :
    cut (source/superHead) (-3628800) (8/7)=integrated ∧
    cut 576 (-3628800) (8/7)= -integrated ∧ integrated>0 := by
  rw [isolated_loop,MellinOddKKSignedThresholdAudit.literal_comparison.2.1,
    MellinOddKKSignedThresholdAudit.literal_comparison.2.2]
  norm_num

/-- Unstripped amplitude: one original loop OPE uses π² C₄; crossing
an odd power contributes another factor two to the dDisc. The same
dimensionless rational may consequently be quoted in dDisc units
2π² C₄. Confusing the two conventions alters a factor of two, not a
sign. This remains a threshold check, not an all-twist correction. -/
theorem two_observables (C:ℝ) (hC:0<C) :
    (π^2*C*integrated)/(π^2*C)=1828915200 ∧
    (2*(π^2*C*integrated))/(2*π^2*C)=1828915200 ∧
    (π^2*C*integrated)>0 := by
  rw [isolated_loop]
  constructor
  · field_simp [pi_ne_zero,hC.ne']
  constructor
  · field_simp [pi_ne_zero,hC.ne']
  · positivity
#print axioms distinguish
end
end AdS4CFT3.MellinOddKKIsolatedPoleSign
