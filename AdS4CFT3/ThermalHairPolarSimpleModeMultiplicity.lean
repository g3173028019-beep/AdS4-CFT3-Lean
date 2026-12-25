import AdS4CFT3.ThermalHairPolarGlobalCharacteristicIff
import AdS4CFT3.ThermalHairPolarFinitePoleOrder

/-!
# Geometric multiplicity of a regular finite-hair simple mode

At a simple characteristic zero the original two horizon amplitudes
span exactly one source-free polarization. This is geometric
multiplicity of the physical incoming problem; the previously
obtained rank-one pole residue instead concerns observed boundary
directions. Repeated characteristic zeros are not asserted simple.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex

def SpectralMatrix.nullTip (M : SpectralMatrix) (z c v : ℂ) :=
  drive (M.m₀ z) (M.m₁ z) c v=0 ∧ drive (M.j₀ z) (M.j₁ z) c v=0

theorem row_forces_collinear {A B c v u w : ℂ} (p : A*c+B*v=0) (q : A*u+B*w=0) (nonzero : A≠0 ∨ B≠0) :
    c*w-v*u=0:=by
  rcases nonzero with a|b
  · exact (mul_eq_zero.mp (show A*(c*w-v*u)=0 by linear_combination w*p-v*q)).resolve_left a
  · exact (mul_eq_zero.mp (show B*(c*w-v*u)=0 by linear_combination c*q-u*p)).resolve_left b

theorem SpectralMatrix.simple_null_line {M : SpectralMatrix} {z d : ℂ} (J : M.IsAnalyticAt z)
    (zero : M.det z=0) (derivative : HasDerivAt M.det d z) (nz : d≠0) :
    ∃c v : ℂ,(c≠0 ∨ v≠0) ∧ M.nullTip z c v ∧ ∀u w : ℂ,M.nullTip z u w ↔ ∃t : ℂ,u=t*c ∧ w=t*v :=by
  obtain ⟨c,v,n,p,q⟩:=homogeneous_horizon (M:=M.m₀ z) (N:=M.m₁ z) (A:=M.j₀ z) (B:=M.j₁ z) zero
  have rank:=SpectralMatrix.nonzero_adjugate J derivative nz
  refine ⟨c,v,n,⟨p,q⟩,?_⟩;intro u w
  dsimp [drive] at p q
  constructor
  · rintro ⟨x,y⟩
    have det:c*w-v*u=0:=by
      by_cases m:M.m₀ z≠0 ∨ M.m₁ z≠0
      · exact row_forces_collinear p x m
      · push Not at m
        apply row_forces_collinear q y;by_contra! h;exact rank ⟨m.1,m.2,h.1,h.2⟩
    rcases n with a|b
    · refine ⟨u/c,by field_simp,?_⟩;field_simp;linear_combination det
    · refine ⟨w/v,?_,by field_simp⟩;field_simp;linear_combination -det
  · rintro ⟨t,rfl,rfl⟩;constructor <;> dsimp [drive]
    · linear_combination t*p
    · linear_combination t*q

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem simple_regular_mode_unique_polarization (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    (κ : ℝ) {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    ∀M∈({fixedMatrix U V,mixedMatrix U V κ μ}:Set SpectralMatrix),M.det z=0 →
      ∀d : ℂ,HasDerivAt M.det d z → d≠0 → ∃c v : ℂ,(c≠0 ∨ v≠0) ∧ M.nullTip z c v ∧
        ∀u w : ℂ,M.nullTip z u w ↔ ∃t : ℂ,u=t*c ∧ w=t*v :=by
  have u:=(H.global_channel_physical F gp lp 1 0 hz).1;have v:=(H.global_channel_physical F gp lp 0 1 hz).1
  dsimp only
  intro M member zero d j n
  apply SpectralMatrix.simple_null_line _ zero j n
  rcases member with e|e
  · subst M;exact ⟨u.m,v.m,u.alpha,v.alpha⟩
  · have eq:=mem_singleton_iff.mp e;subst M
    exact ⟨u.m,v.m,(BoundaryChannels.all_stress_analytic u γ lam 0 0 κ μ).2.2,(BoundaryChannels.all_stress_analytic v γ lam 0 0 κ μ).2.2⟩

end StationaryHair
#print axioms StationaryHair.simple_regular_mode_unique_polarization
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
