import AdS4CFT3.TwistedABJMSplitSignedTailMoments
import AdS4CFT3.TwistedABJMIndependentSplitWallLimit
/-! # Orienting the actual continuum signed walls
The upper-t coordinate corresponds to the *lower* q angle. The
continuum destination for the first-split negative force measure
is therefore the positive residual on the right cell. The
two wall measures have opposite supports; the interior residual
is identically zero. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open Real
theorem physical_wall_angle_orientation {D:Charges}(S:D.sum=2*π):
    (D.a+D.b-D.c-D.d)/4-D.a=αSplit D-π/2 ∧
    (D.a+D.b-D.c-D.d)/4+D.c=π/2-βSplit D:=by
  unfold sum at S
  unfold αSplit βSplit
  constructor <;>linarith

theorem interior_cell_continuum_residual_zero {D:Charges}(H:D.positive)(μ u:ℝ):
    residual D (midCell D μ u).1 (midCell D μ u).2.1 (midCell D μ u).2.2=0:=by
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold residual midCell mix tB tC L R e sum
  field_simp [(add_pos ha hc).ne',(add_pos hb hc).ne',(add_pos ha hd).ne',hb.ne',hd.ne'] <;>ring

theorem actual_signed_wall_profiles {D:Charges}(H:D.positive){μ:ℝ}(M:0≤μ){u:ℝ}(U:0≤u)(V:u≤1):
    max (residual D (rightCell D μ u).1 (rightCell D μ u).2.1 (rightCell D μ u).2.2.1) 0=
      (rightCell D μ u).2.2.2 ∧
    max (-(residual D (rightCell D μ u).1 (rightCell D μ u).2.1 (rightCell D μ u).2.2.1)) 0=0 ∧
    max (-(residual D (leftCell D μ u).1 (leftCell D μ u).2.1 (leftCell D μ u).2.2.1)) 0=
      (leftCell D μ u).2.2.2 ∧
    max (residual D (leftCell D μ u).1 (leftCell D μ u).2.1 (leftCell D μ u).2.2.1) 0=0:=by
  obtain ⟨Rr,Lr⟩:=actual_tail_force_residual H μ u
  obtain ⟨ha,hb,hc,hd⟩:=H
  have R:0≤(rightCell D μ u).2.2.2:=by
    unfold rightCell mix
    simp only
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr V) (by norm_num))
      (mul_nonneg U (div_nonneg M ha.le))
  have L:0≤(leftCell D μ u).2.2.2:=by
    unfold leftCell mix
    simp only
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr V) (div_nonneg M hc.le))
      (mul_nonneg U (by norm_num))
  rw [Rr,Lr,neg_neg,max_eq_left R,max_eq_left L,max_eq_right (neg_nonpos.mpr R),max_eq_right (neg_nonpos.mpr L)]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms actual_signed_wall_profiles
#print axioms interior_cell_continuum_residual_zero
end AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

