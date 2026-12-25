import AdS4CFT3.BulkDiskMaxwellFourierStress

/-!
# Pair energies are actual additive wedge integrals

The geometry of the polar wedge has moving transverse endpoint
sqrt(R²−z²). Continuous analytic density representatives ensure
integrability of all three iterated integrals on this domain,
including the conformal UV endpoint. This justifies linearity in the
two quadratic stress contributions and the phase-pair interpretation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.Fourier

def diskIntegral (R : ℝ) (f : ℝ→ℝ→ℝ→ℝ) :=
  ∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,f z ρ φ

theorem angular_cont {f : ℝ→ℝ→ℝ→ℝ} (C : Continuous (fun p:(ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2)) :
    Continuous (fun p:ℝ×ℝ=>∫φ in (0:ℝ)..2*π,f p.1 p.2 φ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun p:ℝ×ℝ=>f p.1 p.2) C 0 (2*π)

theorem polar_cont {f : ℝ→ℝ→ℝ→ℝ} (C : Continuous (fun p:(ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2)) (R : ℝ) :
    Continuous (fun z=>∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,f z ρ φ) := by
  have R0 : Continuous (crossRadius R) := by unfold crossRadius; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀:=0) (μ:=volume)
    (f:=fun z ρ=>∫φ in (0:ℝ)..2*π,f z ρ φ) (angular_cont C) R0

theorem diskIntegral_add (R : ℝ) {f g : ℝ→ℝ→ℝ→ℝ}
    (F : Continuous (fun p:(ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2))
    (G : Continuous (fun p:(ℝ×ℝ)×ℝ=>g p.1.1 p.1.2 p.2)) :
    diskIntegral R (fun z ρ φ=>f z ρ φ+g z ρ φ)=diskIntegral R f+diskIntegral R g := by
  have rayC (u : ℝ→ℝ→ℝ→ℝ) (U : Continuous (fun p:(ℝ×ℝ)×ℝ=>u p.1.1 p.1.2 p.2)) (z ρ : ℝ) :
      Continuous (u z ρ) := by
    have P : Continuous (fun φ:ℝ=>((z,ρ),φ)):=continuous_const.prodMk continuous_id
    exact U.comp P
  have mid (u : ℝ→ℝ→ℝ→ℝ) (U : Continuous (fun p:(ℝ×ℝ)×ℝ=>u p.1.1 p.1.2 p.2)) (z : ℝ) :
      Continuous (fun ρ:ℝ=>∫φ in (0:ℝ)..2*π,u z ρ φ) := by
    have P : Continuous (fun ρ:ℝ=>(z,ρ)):=continuous_const.prodMk continuous_id
    exact (angular_cont U).comp P
  have H (z ρ : ℝ) :
      (∫φ in (0:ℝ)..2*π,f z ρ φ+g z ρ φ)=(∫φ in (0:ℝ)..2*π,f z ρ φ)+(∫φ in (0:ℝ)..2*π,g z ρ φ) :=
    intervalIntegral.integral_add ((rayC f F z ρ).intervalIntegrable _ _) ((rayC g G z ρ).intervalIntegrable _ _)
  have V (z : ℝ) :
      (∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,f z ρ φ+g z ρ φ)=
      (∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,f z ρ φ)+
      (∫ρ in (0:ℝ)..crossRadius R z,∫φ in (0:ℝ)..2*π,g z ρ φ) := by
    simp_rw [H]; exact intervalIntegral.integral_add ((mid f F z).intervalIntegrable _ _) ((mid g G z).intervalIntegrable _ _)
  unfold diskIntegral; simp_rw [V]; exact intervalIntegral.integral_add ((polar_cont F R).intervalIntegrable _ _) ((polar_cont G R).intervalIntegrable _ _)

theorem diskIntegral_congr {R : ℝ} (rp : 0<R) {f g : ℝ→ℝ→ℝ→ℝ}
    (H : ∀z>0,∀ρ φ,f z ρ φ=g z ρ φ) : diskIntegral R f=diskIntegral R g := by
  unfold diskIntegral; apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le rp.le] at Z
  apply intervalIntegral.integral_congr; intro ρ _
  exact intervalIntegral.integral_congr (fun φ _=>H z Z.1 ρ φ)

def smoothDensity (g2 R a k θ x : ℝ) (z ρ φ : ℝ) :=
  π/(2*g2*R)*(ρ*(R^2-z^2-ρ^2))*a^2*(cos (phase k θ (x+ρ*cos φ))^2+sinh (k*z)^2)

theorem smooth_density_cont (g2 R a k θ x : ℝ) :
    Continuous (fun p:(ℝ×ℝ)×ℝ=>smoothDensity g2 R a k θ x p.1.1 p.1.2 p.2) := by
  unfold smoothDensity phase; fun_prop

theorem smooth_readout {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (a k θ x y : ℝ) :
    diskEnergy L g2 R a k θ x y=diskIntegral R (smoothDensity g2 R a k θ x) := by
  apply diskIntegral_congr rp; intro z Z ρ φ; rw [actual_density LP Z g rp,measured_square]; unfold smoothDensity; ring

theorem independent_pair {L g2 R : ℝ} (LP : 0<L) (g : 0<g2) (rp : 0<R) (a k θ x y : ℝ) :
    pairEnergy L g2 R a k θ x y=diskEnergy L g2 R a k θ x y+diskEnergy L g2 R a k (θ+π/2) x y := by
  rw [smooth_readout LP g rp,smooth_readout LP g rp,←diskIntegral_add R (smooth_density_cont ..) (smooth_density_cont ..)]
  apply diskIntegral_congr rp; intro z Z ρ φ; unfold pairKernel; rw [actual_density LP Z g rp,actual_density LP Z g rp,
    measured_square,measured_square]; unfold smoothDensity; ring

#print axioms independent_pair
end AdS4CFT3.BulkDiskModular.Maxwell.Fourier
