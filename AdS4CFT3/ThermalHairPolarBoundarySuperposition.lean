import AdS4CFT3.ThermalHairPolarOrderedBoundaryData

/-!
# Actual boundary trace and incoming trace maps on the geometric polarizations

The six limiting equations follow by linearity on physical radial fields.
Only eventual exterior differentiability is used in transporting the BF
normal; its derivative does not commute with arbitrary functions merely
because their formal values were combined.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Ingoing Filter Set
open scoped Topology

def combine (a b : ℂ) (f g : ℝ→ℂ) (r : ℝ) := a*f r+b*g r
def superpose (a b : ℂ) (u v : ℝ→Vec) (r : ℝ) := a • u r+b • v r

theorem normal_combine {f g : ℝ→ℂ} {r : ℝ} (F : DifferentiableAt ℝ f r) (G : DifferentiableAt ℝ g r) (a b : ℂ) :
    physicalNormal (combine a b f g) r=a*physicalNormal f r+b*physicalNormal g r := by
  have J:HasDerivAt (combine a b f g) (a*deriv f r+b*deriv g r) r:=(F.hasDerivAt.const_mul a).fun_add (G.hasDerivAt.const_mul b)
  unfold physicalNormal;rw [J.deriv];dsimp [combine];ring

theorem StrongBF.superposition {μ : ℝ} {f g : ℝ→ℂ} {A B X Y : ℂ} (F : StrongBF μ f A B) (G : StrongBF μ g X Y)
    (D : ∀ᶠ r in atTop,DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r) (a b : ℂ) :
    StrongBF μ (combine a b f g) (a*A+b*X) (a*B+b*Y) := by
  constructor
  · apply ((F.response.const_mul a).add (G.response.const_mul b)).congr'
    filter_upwards with r;dsimp [weighted,combine];ring
  · apply (show Tendsto (fun r : ℝ=>a*((qCutScaleLog μ r:ℂ)*(physicalNormal f r-A))+
      b*((qCutScaleLog μ r:ℂ)*(physicalNormal g r-X))) atTop (𝓝 0) by
      simpa only [mul_zero,zero_add] using (F.slope.const_mul a).add (G.slope.const_mul b)).congr'
    filter_upwards [D] with r h;rw [normal_combine h.1 h.2];ring

theorem BoundaryData.superposition {μ : ℝ} {u v : ℝ→Vec} {m n A B X Y : ℂ}
    (U : BoundaryData μ u m A B) (V : BoundaryData μ v n X Y)
    (D : ∀ᶠ r in atTop,DifferentiableAt ℝ (fun t=>u t 3) r ∧ DifferentiableAt ℝ (fun t=>v t 3) r) (a b : ℂ) :
    BoundaryData μ (superpose a b u v) (a*m+b*n) (a*A+b*X) (a*B+b*Y) := by
  refine ⟨?_,?_,(U.angular.const_mul a).add (V.angular.const_mul b),U.scalar.superposition V.scalar D a b⟩
  · simpa only [superpose,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_add] using (U.timeMetric.const_mul a).add (V.timeMetric.const_mul b)
  · simpa only [superpose,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,zero_add] using (U.shift.const_mul a).add (V.shift.const_mul b)

theorem combined_horizon {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z A B C E : ℂ} {u v : ℝ→Vec}
    (U : GlobalSeed g γ R lam D S φ τ z A B u) (V : GlobalSeed g γ R lam D S φ τ z C E v) (a b : ℂ) :
    Tendsto (fun r=>projectActual S τ z (superpose a b u v) r 0) (𝓝[>]R) (𝓝 (a*A+b*C)) ∧
    Tendsto (fun r=>projectActual S τ z (superpose a b u v) r 1) (𝓝[>]R) (𝓝 (a*B+b*E)) := by
  constructor
  · apply ((U.traces.1.const_mul a).add (V.traces.1.const_mul b)).congr'
    filter_upwards with r;change a*(u r 2/_)+b*(v r 2/_)=(a*(u r 2)+b*(v r 2))/_;ring
  · apply ((U.traces.2.const_mul a).add (V.traces.2.const_mul b)).congr'
    filter_upwards with r;change a*(u r 3/_)+b*(v r 3/_)=(a*(u r 3)+b*(v r 3))/_;ring

theorem combined_ode {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z A B C E : ℂ} {u v : ℝ→Vec}
    (U : GlobalSeed g γ R lam D S φ τ z A B u) (V : GlobalSeed g γ R lam D S φ τ z C E v)
    (a b : ℂ) {r : ℝ} (p : R<r) :
    let w:=superpose a b u v
    HasDerivAt w (dyn g γ lam D S φ z r (w r)) r := by
  have h:=U.radial r p;have k:=V.radial r p
  dsimp only
  rw [←original_matrix]
  change HasDerivAt _ (evolutionOperator _ _ _ _ _ _ _ r (a • u r+b • v r)) r
  rw [map_add,map_smul,map_smul,original_matrix,original_matrix]
  apply hasDerivAt_pi.mpr;intro i
  exact ((hasDerivAt_pi.mp h i).const_mul a).fun_add ((hasDerivAt_pi.mp k i).const_mul b)

theorem combined_full {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z A B C E : ℂ} {u v : ℝ→Vec}
    (BG : QPolarBackData g γ R D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r)
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (U : GlobalSeed g γ R lam D S φ τ z A B u) (V : GlobalSeed g γ R lam D S φ τ z C E v) (a b : ℂ) :
    let w:=superpose a b u v
    SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  let c:=R+1
  have h:R<c:=lt_add_one _
  apply reconstructed_slice BG Z P PP (fun t e=>combined_ode U V a b e) h
  have x:=U.kernel c h;have y:=V.kernel c h
  change initialForm _ (a • u c+b • v c)=0
  rw [map_add,map_smul,map_smul];change a*einsteinCurrent _ _ _ _ _ _ _ u c+b*einsteinCurrent _ _ _ _ _ _ _ v c=0
  rw [x,y];ring

#print axioms combined_full
end AdS4CFT3.Scalar.Thermal.Polar.UV
