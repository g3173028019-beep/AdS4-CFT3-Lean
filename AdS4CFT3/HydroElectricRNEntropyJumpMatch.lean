import AdS4CFT3.HydroElectricRNViscousDictionary
import AdS4CFT3.HydroNonlinearRNShockEntropyProbe
import AdS4CFT3.HydroNonlinearRNCharacteristicMap

/-!
# Microscopic sound width versus the independent nonlinear RN area jump

The exact ideal-order front jump and the resolved dissipative weak wave
are constructed differently. Their entropy agrees through the first
nonvanishing cubic term. This matching does not purport to realize a
finite-gradient nonlinear bulk shock as a closed Einstein geometry.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous
open Ideal

theorem advection_coefficient {c : ℝ} (cs : c^2=1/2) : HasDerivAt (Ideal.velocity c) (1/2) 0 := by
  have p:|c|<1 := (sq_lt_sq.mp (by rw [cs]; norm_num : c^2<(1:ℝ)^2)).trans_eq (abs_one)
  have h:=Ideal.velocity_gradient p 0
  simpa [Ideal.velocitySlope,cs] using h

/-- The difference between the point-supported entropy atom and the
integrated resolved profile is smaller than the cubic signal itself. -/
theorem resolved_matches_jump {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3)
    {u P R : ℕ→ℝ} (up : ∀n,0<u n) (ut : Tendsto u atTop (𝓝 0))
    (J : ∀n,JumpSolution Q r (collisionContrast (u n)) (P n) (R n)) :
    Tendsto (fun n=>(Channel.possibleAtom Q r (u n) (P n) (R n) 0-
      ∫x:ℝ,localEntropy (shear r) (RN.horizonTemp Q r) (u n) (damping Q r) x)/(u n)^3) atTop (𝓝 0) := by
  have a:=universal_atom qp rp hot up ut J
  have z:=a.sub (tendsto_const_nhds (x:=RN.pressure Q r/(4*RN.horizonTemp Q r)))
  rw [sub_self] at z; apply z.congr; intro n
  rw [(rn_width_entropy rp hot (up n)).2]
  field_simp [(up n).ne']; ring

/-- The two inverse measurements are different. The jump determines a
thermodynamic quotient; width times incident amplitude determines the
physical sound damping read independently from the radial pole. -/
theorem width_reads_damping {Q r d : ℝ} (rp : 0<r) (dp : 0<d) :
    d*frontWidth d (damping Q r)/8=damping Q r ∧
    3*(1+Q^2)*r*d*frontWidth d (damping Q r)=4 := by
  unfold frontWidth; constructor
  · field_simp [dp.ne']
  · rw [(real_damping rp).1]; field_simp [rp.ne',dp.ne',show 1+Q^2≠0 by positivity]; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous
