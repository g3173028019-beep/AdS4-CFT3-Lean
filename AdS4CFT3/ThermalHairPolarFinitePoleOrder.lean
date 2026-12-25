import AdS4CFT3.ThermalHairPolarGlobalMeromorphicStress
import AdS4CFT3.ThermalHairPolarSpectralPoleResidue
import Mathlib.Analysis.Analytic.Order

/-!
# A common finite upper bound on the pole order of all polar outputs

At every interior growth exponent the physical source determinant
has finite analytic order. Multiplying the *whole* response vector
by exactly that power of z-z₀ gives a holomorphic extension, for
every choice of both sources, in either quantization. The order of
an individual observation may be smaller; equality of its pole
order with the determinant multiplicity is not assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

theorem SpectralMatrix.pole_order_bound {M : SpectralMatrix} {z : ℂ} (J : M.IsAnalyticAt z)
    (isolated : ∀ᶠ q in 𝓝[≠]z,M.det q≠0) {U V : ℂ→Cell} (u : AnalyticAt ℂ U z) (v : AnalyticAt ℂ V z) :
    analyticOrderAt M.det z≠⊤ ∧ ∀a b : ℂ,∃G : ℂ→Cell,AnalyticAt ℂ G z ∧
      ∀ᶠ q in 𝓝[≠]z,G q=(q-z)^analyticOrderNatAt M.det z • M.tensor U V a b q :=by
  have nt:analyticOrderAt M.det z≠⊤:=by
    intro top
    have zero:∀ᶠ q in 𝓝[≠]z,M.det q=0:=(analyticOrderAt_eq_top.mp top).filter_mono nhdsWithin_le_nhds
    obtain ⟨q,f,y⟩:=(isolated.and zero).exists;exact f y
  obtain ⟨f,j,n,e⟩:=(SpectralMatrix.det_analytic J).analyticOrderAt_ne_top.mp nt
  refine ⟨nt,?_⟩;intro a b
  refine ⟨fun q=>(f q)⁻¹ • M.numerator U V a b q,(j.inv n).smul (M.numerator_analytic J u v a b),?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (a:=z) (s:={z}ᶜ)] with q eq qz
  have nonzero:q-z≠0:=sub_ne_zero.mpr qz
  rw [M.genuine_Cramer,eq,smul_smul]
  change (f q)⁻¹ • _=_ 
  congr 1
  simp [smul_eq_mul,mul_inv_rev,nonzero,mul_assoc,mul_left_comm,mul_comm]

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

def finiteLaurent (M : SpectralMatrix) (U V : ℂ→Cell) (z : ℂ) : Prop:=
  analyticOrderAt M.det z≠⊤ ∧ ∀a b : ℂ,∃G : ℂ→Cell,AnalyticAt ℂ G z ∧ ∀ᶠ q in 𝓝[≠]z,
    G q=(q-z)^analyticOrderNatAt M.det z • M.tensor U V a b q

theorem both_finite_pole_orders (F : GeometricRates d s Z φ p) (gp : 0<γ) (lp : 0<lam)
    (mp : 0<μ) (κ : ℝ) (A B : ℂ) {z : ℂ} (hz : 0<z.re) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    finiteLaurent (fixedMatrix U V) (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) z ∧
    finiteLaurent (mixedMatrix U V κ μ) (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) z:=by
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  have u:=(H.global_channel_physical F gp.le lp 1 0 hz).1;have v:=(H.global_channel_physical F gp.le lp 0 1 hz).1
  have d:(fixedMatrix U V).IsAnalyticAt z:=⟨u.m,v.m,u.alpha,v.alpha⟩
  have a:=BoundaryChannels.all_stress_analytic u γ lam A B κ μ;have b:=BoundaryChannels.all_stress_analytic v γ lam A B κ μ
  have m:(mixedMatrix U V κ μ).IsAnalyticAt z:=⟨u.m,v.m,a.2.2,b.2.2⟩
  have e:=H.global_isolated_source_zeros F gp lp mp κ hz
  exact ⟨SpectralMatrix.pole_order_bound d (e.mono fun _ q=>q.1) a.1 b.1,
    SpectralMatrix.pole_order_bound m (e.mono fun _ q=>q.2) a.2.1 b.2.1⟩

end StationaryHair
#print axioms StationaryHair.both_finite_pole_orders
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
