import AdS4CFT3.ThermalHairPolarPhysicalSingularSpectrum

/-!
# A characteristic source zero has a nonzero ordinary exterior field

The advanced horizon data could be mistaken for mere formal labels,
particularly where the stationary optical phase decays to zero. One
of the two physical ordinary bulk components is nevertheless nonzero
on a whole sufficiently small punctured exterior collar, even there.
A characteristic zero thus supplies a homogeneous Dirichlet or real
Robin solution with a genuine nonzero bulk field, not an arbitrary
assignment at the singular horizon point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

theorem Ingoing.nontrivial_collar {R : ℝ} {d s Z p phase : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {t : Advanced} (W : Ingoing R d s Z p γ lam z w phase a t)
    (n : t.size≠0 ∨ t.matter≠0) :
    (∀ᶠ r : ℝ in 𝓝[>]R, w r 2≠0) ∨ (∀ᶠ r : ℝ in 𝓝[>]R, w r 3≠0) :=by
  rcases n with c|v
  · left
    have e:Tendsto (fun r=>(a r).size) (𝓝[>]R) (𝓝 t.size):=tendsto_pi_nhds.mp W.regular 0
    filter_upwards [W.state,W.nonzero,e.eventually (eventually_ne_nhds c)] with r y p s
    rw [y];exact mul_ne_zero p s
  · right
    have e:Tendsto (fun r=>(a r).matter) (𝓝[>]R) (𝓝 t.matter):=tendsto_pi_nhds.mp W.regular 1
    filter_upwards [W.state,W.nonzero,e.eventually (eventually_ne_nhds v)] with r y p s
    rw [y];exact mul_ne_zero p s

namespace Window.StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem physical_eigenmode_in_the_exterior (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam) (mp : 0<μ)
    {z : ℂ} (hz : 0<z.re) (κ : ℝ) :
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    let Q:=fun (α β : ℂ) (w : ℝ→Cell) => ∃h j a t,
      TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
        (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z 0 h j α β w a t
    let bulk:=fun (w : ℝ→Cell)=>(∀ᶠ r : ℝ in 𝓝[>]R,w r 2≠0) ∨ (∀ᶠ r : ℝ in 𝓝[>]R,w r 3≠0)
    ((fixedMatrix U V).det z=0 → ∃w β,bulk w ∧ Q 0 β w) ∧
    ((mixedMatrix U V κ μ).det z=0 → ∃w α,bulk w ∧ Q α ((κ:ℂ)*α) w) :=by
  have D:=H.zero_has_physical_mode F gp lp mp hz κ
  constructor
  · intro zero
    obtain ⟨w,a,t,β,n,h,j,E⟩:=D.1 zero
    exact ⟨w,β,E.horizon.nontrivial_collar n,h,j,a,t,E⟩
  · intro zero
    obtain ⟨w,a,t,α,n,h,j,E⟩:=D.2 zero
    exact ⟨w,α,E.horizon.nontrivial_collar n,h,j,a,t,E⟩

end Window.StationaryHair
#print axioms Window.StationaryHair.physical_eigenmode_in_the_exterior
end AdS4CFT3.Scalar.Thermal.Polar.Flux
