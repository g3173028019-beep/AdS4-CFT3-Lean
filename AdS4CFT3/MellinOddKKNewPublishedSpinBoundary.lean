import AdS4CFT3.MellinOddKKNineteenSpectralTable
import AdS4CFT3.MellinOddKKTwentyOneTenMassTable
import AdS4CFT3.MellinOddKKIsolatedPoleSign
/-!
# Eighteen and twenty fresh out-of-sample ACR comparisons

Only m+J/2=8 or 9 appears here. The 70 previously checked signed
published data are *not* repeated. The ancillary supplies general q=0
and q=1 treeOPEForm and a separate p=3,q=2 formula; it supplies no
comparable value for most of the new measured triangle. In particular
the ninth scalar residual is tested by *the loop*, not claimed to be
directly published in this tree-level table.
-/
namespace AdS4CFT3.MellinOddKKNewPublishedSpinBoundary
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (f h gravity)
open MellinOddKKNineteenSpectralTable (coefficient)
open MellinOddKKTwentyOneSourceGrid (grid3 grid5 grid7)

/-- Literal convention of the general notebook, not the special
aliases at p=9,11 multiplied by factors extraneous to treeOPEForm. -/
def row0 (b J:ℕ):ℚ:=let p:=oddCharge b
  (-1)^(b+2)*2^(2*b+7)*p^2*f J*h (J+b+1)/(h J*f (J+b+1))
def row1 (b J:ℕ):ℚ:=let p:=oddCharge b;let j:ℚ:=J
  (-1)^(b+2)*2^(2*b+6)*p*(p-1)*(p+2)*(1+2*j)*(10+3*p+2*j*(5+j+p))*f J*h (J+b+2)/
    ((7+2*j+2*p)*h (J+2)*f (J+b+2))
def row2p3 (J:ℕ):ℚ:=let j:ℚ:=J
  768*(1+2*j)*(5451+7400*j+3140*j^2+480*j^3+24*j^4)/
    ((1+j)*(2+j)*(3+j)*(15+2*j)*(17+2*j))

abbrev ten:=MellinOddKKTwentyOneTenMassTable.readout

def Boundary (O:ℕ→ℕ→ℕ→ℚ) (d:ℕ):Prop:=
  (∀b:Fin (d+1),row0 b.val (2*(d-b.val))= -(gravity b.val*O b.val 0 (d-b.val))) ∧
  (∀b:Fin d,row1 b.val (2*(d-1-b.val))= -(gravity b.val*O b.val 1 (d-1-b.val))) ∧
  row2p3 (2*(d-2))= -(gravity 0*O 0 2 (d-2))
instance (O:ℕ→ℕ→ℕ→ℚ) (d:ℕ):Decidable (Boundary O d):=by unfold Boundary;infer_instance

theorem ninth : Boundary coefficient 8:=by decide +kernel
theorem tenth : Boundary ten 9:=by decide +kernel

/-- Independently measured raw s=7 determines the relative convention
for any convention that is *assumed common*. These 38 new entries,
some non-scalar and with alternating external charge, actually satisfy
that calibrated convention. This is not a universal sign theorem. -/
theorem calibrated (c:ℝ)
    (first:MellinOddKKSignedThresholdAudit.cut (c*576) (-3628800) (8/7)=
      MellinOddKKIsolatedPoleSign.integrated):
    c= -1 ∧ Boundary coefficient 8 ∧ Boundary ten 9:=by
  have E:=MellinOddKKSignedThresholdAudit.unique_conversion c
  rw [MellinOddKKIsolatedPoleSign.distinguish.1] at E
  exact ⟨E.mp first,ninth,tenth⟩

theorem fresh_counts : (8+1)+8+1=18 ∧ (9+1)+9+1=20:=by decide
#print axioms calibrated
end AdS4CFT3.MellinOddKKNewPublishedSpinBoundary
