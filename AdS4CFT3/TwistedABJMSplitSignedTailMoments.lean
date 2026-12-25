import AdS4CFT3.TwistedABJMContinuumBothSplitCoefficients
/-! # Signed diagonal moments of the actual outer-cell saddle
Separating the two diagonal source measures from the corresponding
disk integrals avoids imposing a tail rate on microscopic holonomies.
The residual sign is fixed by each physical chamber wall. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open Real

def upperTailMoment (D:Charges)(μ:ℝ):ℝ:=
  (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,(rightCell D μ u).2.1*(rightCell D μ u).2.2.2)
def lowerTailMoment (D:Charges)(μ:ℝ):ℝ:=
  (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,(leftCell D μ u).2.1*(leftCell D μ u).2.2.2)

theorem upper_tail_moment_exact {D:Charges}(H:D.positive)(μ:ℝ):
    upperTailMoment D μ=μ^3*(D.b-D.a)/(6*D.a^2*D.b^2*(D.a+D.c)*(D.a+D.d)):=by
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold upperTailMoment rightCell
  simp only
  rw [affineBilinearIntegral]
  unfold bilinearMoment tD tC R
  field_simp [ha.ne',hb.ne',(add_pos ha hc).ne',(add_pos ha hd).ne'] <;>ring

theorem lower_tail_moment_exact {D:Charges}(H:D.positive)(μ:ℝ):
    lowerTailMoment D μ=μ^3*(D.d-D.c)/(6*D.c^2*D.d^2*(D.a+D.c)*(D.b+D.c)):=by
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold lowerTailMoment leftCell
  simp only
  rw [affineBilinearIntegral]
  unfold bilinearMoment tA tB L
  field_simp [hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne'] <;>ring

theorem continuum_tail_moments_nonnegative {D:Charges}(H:D.positive)(O:D.ordered){μ:ℝ}(M:0≤μ):
    0≤upperTailMoment D μ ∧ 0≤lowerTailMoment D μ:=by
  rw [upper_tail_moment_exact H,lower_tail_moment_exact H]
  rcases H with ⟨ha,hb,hc,hd⟩
  rcases O with ⟨A,B⟩
  exact ⟨div_nonneg (mul_nonneg (pow_nonneg M _) (sub_nonneg.mpr A)) (by positivity),
    div_nonneg (mul_nonneg (pow_nonneg M _) (sub_nonneg.mpr B)) (by positivity)⟩

theorem actual_tail_force_residual {D:Charges}(H:D.positive)(μ u:ℝ):
    residual D (rightCell D μ u).1 (rightCell D μ u).2.1 (rightCell D μ u).2.2.1 =
      (rightCell D μ u).2.2.2 ∧
    residual D (leftCell D μ u).1 (leftCell D μ u).2.1 (leftCell D μ u).2.2.1 =
      -(leftCell D μ u).2.2.2:=by
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold residual rightCell leftCell mix tA tB tC tD L R
  unfold sum e
  constructor <;>
    field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring

#print axioms upper_tail_moment_exact
#print axioms lower_tail_moment_exact
#print axioms actual_tail_force_residual
end AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

