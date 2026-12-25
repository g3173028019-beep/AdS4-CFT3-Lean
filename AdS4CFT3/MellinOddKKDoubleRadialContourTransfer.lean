import AdS4CFT3.MellinOddKKSecondSpinTransfer
import AdS4CFT3.MellinOddKKFirstRadialTransferTable
/-!
# Attaching the independently normalized crossed-contour threshold

The radial weights are computed with the Mellin source normalized at
spin zero. If the leading same-spin charge is measured by the two
crossed Einstein contours, the whole first- and second-radial band
can be read in that signed normalization. The factor two multiplying
the second wave is physical here: it is the factorial in the raw
radial moment, not a change in the Einstein coupling.
-/
namespace AdS4CFT3.MellinOddKKDoubleRadialContourTransfer
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKConnectedRadialNormalization (raw)

theorem twice_weight {p:ℚ} (hp:1<p) {l:ℕ} (d:l≤4) :
    2*table p 2 l=MellinOddKKSecondSpinTransfer.transfer (2*(l:ℚ)) p*table p 0 l := by
  have fp:=MellinOddKKFirstRadialTransferTable.threshold_positive (p:=p) hp (l:=l) (by omega)
  have H:=MellinOddKKSecondSpinTransfer.finite_band hp d
  change (2:ℚ)*table p 2 l/table p 0 l=_ at H
  exact (div_eq_iff fp.ne').1 H

theorem signed {p A B:ℚ} (hp:1<p) (A0:A≠0) {l:ℕ} (d:l≤4)
    (contour:spectrum p 0 l=B/A) (known:∀q,q≤2→spectrum p q l=table p q l) :
    A*spectrum p 1 l=B*MellinOddKKFirstRadialSpinTransfer.transfer (2*(l:ℚ)) p ∧
    2*(A*spectrum p 2 l)=B*MellinOddKKSecondSpinTransfer.transfer (2*(l:ℚ)) p := by
  have Z:A*table p 0 l=B:=by rw [←known 0 (by decide),contour];field_simp [A0]
  have F:=MellinOddKKFirstRadialTransferTable.factor hp (l:=l) (by omega)
  have G:=twice_weight hp d
  rw [known 1 (by decide),known 2 (by decide),←Z,F]
  exact ⟨by ring,by linear_combination A*G⟩

/-- Recover the second connected invariant directly from independently
restored signed coefficients; any common nonzero supergravity coupling
cancels, as does the alternating physical scalar phase. -/
theorem contrast {A B R S f g:ℚ} (a:A≠0) (b:B≠0) (one:A*R=B*f) (two:2*(A*S)=B*g) :
    2*(A*S/B)-(A*R/B)^2=g-f^2 := by
  have H:A*R/B=f:=(div_eq_iff b).2 (by linarith only [one])
  have K:2*(A*S/B)=g:=by field_simp [b];linear_combination two
  rw [H,K]
#print axioms signed
end AdS4CFT3.MellinOddKKDoubleRadialContourTransfer
