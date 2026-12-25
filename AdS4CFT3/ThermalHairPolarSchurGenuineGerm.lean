import AdS4CFT3.ThermalHairPolarGeometricSchurRegion
import AdS4CFT3.ThermalHairPolarSeedADMConstraints

/-!
# A single physical reconstruction slab works on an open complex frequency disk

The closed half-plane estimate for the real geometry does not by
itself give an open disk at oscillatory frequencies. Evaluate the
physical quadratic as the same Banach-algebra Schur element, including
the removable horizon value, and use openness of the unit group.
The common neighborhood can cross the real-frequency axis; it is
independent of the matching radius within the closed seed slab.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency ConstraintLift
open scoped Topology

theorem physical_schur_value {R t : ℝ} {P : SlabChart R t} {x : Domain R t} {d s Z p b : ℂ}
    (A : PhysicalCoeffs P x d s Z p b) (γ lam z : ℂ) (rn : (x:ℂ)≠0) :
    schur P.toChart γ lam z x=ConstraintLift.gap x d s Z p γ lam z :=by
  change ((1/2:ℂ)*(lam*P.lapse x*(P.invRadius x)^2)+z*P.invRadius x)*(P.redshift x+2*z)-
    2*z*P.speed x*((P.invRadius x)^2-γ*(P.profile x)^2)=_
  rw [A.lapse,A.inverse,A.redshift,A.speed,A.slope]
  dsimp only [ConstraintLift.gap];field_simp [rn] <;> ring

theorem unit_value_nonzero {X : Type*} [TopologicalSpace X] (f : Path X) (h : IsUnit f) (x : X) : f x≠0 :=by
  have e:=congrArg (fun p : Path X=>p x) (Ring.mul_inverse_cancel f h)
  change f x*Ring.inverse f x=1 at e
  intro o;rw [o,zero_mul] at e;exact zero_ne_one e

theorem local_rank_disk {R t b k d₀ p₀ p₁ l B₀ U₀ γ lam : ℝ} {d s Z p pot M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot M) (G : HorizonMetric R b k d s)
    (rt : R<t) (tb : t≤b) (D : ArealDensity R γ d s Z p) (gp : 0≤γ) (lp : 0<lam)
    (energy : ∀r,R<r → 0<enthalpy Z s r) {z₀ : ℂ} (hz : 0≤z₀.re) :
    ∀ᶠ z in 𝓝 z₀,∀r∈Ioo R t,ConstraintLift.gap r (d r) (s r) (Z r) (p r) γ lam z≠0 :=by
  let Q:=canonicalSlab H G
  let P:=restrictChart tb Q
  have e (x : Domain R t) (h : R<x.val):PhysicalCoeffs P x (d x) (s x) (Z x) (p x) (pot x):=by
    rw [D.redshift x h];exact true_shrunken_coeffs H G tb x h
  have n:∀x,schur P.toChart γ lam z₀ x≠0:=by
    intro x
    rcases x.property.1.eq_or_lt with h|h
    · have eq:restrictPoint tb x=horizonPoint G.interval.le:=Subtype.ext h.symm
      change schur Q.toChart γ lam z₀ (restrictPoint tb x)≠0;rw [eq]
      apply true_schur_horizon H.radius H.gravity H.lapseTipPos lp hz Q G.interval.le γ rfl (realClosed_tip H.lapseTip H.lapseCont) G.speedTip
      change G.speedPrime _+G.speed _*G.densitySlope _=(k:ℂ)
      unfold horizonPoint;rw [G.primeTip,G.speedTip,zero_mul,add_zero]
    · rw [physical_schur_value (e x h) γ lam z₀ (ofReal_ne_zero.mpr (H.radius.trans h).ne')]
      exact (gap_positive_sector (H.radius.trans h) (H.lapse x h) (H.speed x h) (energy x h) gp lp hz).2
  filter_upwards [chart_window n] with z U r er
  let x:Domain R t:=⟨r,Ioo_subset_Icc_self er⟩
  have co:=physical_schur_value (e x er.1) γ lam z (ofReal_ne_zero.mpr (H.radius.trans er.1).ne')
  exact co ▸ unit_value_nonzero (schur P.toChart γ lam z) U x

#print axioms local_rank_disk
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
