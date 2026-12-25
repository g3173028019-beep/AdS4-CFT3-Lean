import AdS4CFT3.ThermalHairSchwarzConstructedStableResponse
import AdS4CFT3.ThermalHairPolarGlobalMeromorphicStress

/-!
# One genuine holomorphic response on the vacuum stability domain

Glue the local incoming coordinates first and only then invert their
physical boundary sources. Consequently the holomorphic stress
functions at two different growth exponents are not independently
chosen analytic continuations. On the bald hyperbolic branch the
spectral region excludes all nonreal growing Robin poles, and all
Dirichlet poles outside the strict cold, slow, low-harmonic interval.
In the temperature/angular uniform sector the single global Dirichlet
response is holomorphic on the whole open half-plane.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window Frequency
open scoped Topology

private theorem remove_bald_potential {R γ lam μ g : ℝ} {z : ℂ} {P : Sources}
    (q : Realized R γ lam (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>quarticPrime g 0) (fun _=>quarticHessian g 0)
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (optical R) z P) : VacuumPlane R γ lam μ z P:=by
  simpa only [VacuumPlane,quarticPrime,quarticHessian,zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,add_zero] using q

private theorem plane_region_named {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (mp : 0<μ) {z : ℂ} (hz : 0<z.re) (U V : BoundaryChannels)
    (q : VacuumPlane R γ lam μ z (realizedSources U V μ z)) :
    (∀κ : ℝ,(mixedMatrix U V κ μ).det z=0 → z.im=0) ∧
      ((fixedMatrix U V).det z=0 → z.im=0 ∧ z.re^2<1/2-lam ∧ 4*lam+9*R^2<6) :=by
  have reg:=source_pencil_region (γ:=γ) (z:=z) (P:=realizedSources U V μ z) rp hot lp mp hz q
  exact ⟨fun κ zero=>reg.1 κ zero,fun zero=>reg.2 zero⟩

theorem canonical_growth_region {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0≤γ)
    (lp : 0<lam) (mp : 0<μ) (g : ℝ) {z : ℂ} (hz : 0<z.re) :
    let H:=exactStationary rp hot g γ
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    (∀κ : ℝ,(mixedMatrix U V κ μ).det z=0 → z.im=0) ∧
      ((fixedMatrix U V).det z=0 → z.im=0 ∧ z.re^2<1/2-lam ∧ 4*lam+9*R^2<6) :=by
  let H:=exactStationary rp hot g γ
  let P:=realizedSources (H.normalizedChannel lam 1 0) (H.normalizedChannel lam 0 1) μ z
  have q:VacuumPlane R γ lam μ z P:=remove_bald_potential (g:=g) (H.global_plane (physical_rates R) gp lp mp hz)
  exact plane_region_named rp hot lp mp hz (H.normalizedChannel lam 1 0) (H.normalizedChannel lam 0 1) q

def dirichletDomain (R lam : ℝ) : Set ℂ:=
  {z | 0<z.re ∧ (z.im≠0 ∨ 1/2≤lam+z.re^2 ∨ 6≤4*lam+9*R^2)}

def splitGrowthDomain : Set ℂ:={z | 0<z.re ∧ z.im≠0}

theorem vacuum_domain_global_stress {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0<γ)
    (lp : 0<lam) (mp : 0<μ) (g κ : ℝ) (A B m j : ℂ) :
    let H:=exactStationary rp hot g γ
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    let Y:=(fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j
    let W:=(mixedMatrix U V κ μ).tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j
    (AnalyticOnNhd ℂ Y (dirichletDomain R lam) ∧ ∀z∈dirichletDomain R lam,
      ∃K : BoundaryChannels,AtFrequency R g γ lam μ (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) z K ∧
        K.m z=m ∧ K.alpha z=j ∧ K.dirFields γ lam A B μ z=Y z) ∧
    (AnalyticOnNhd ℂ W splitGrowthDomain ∧ ∀z∈splitGrowthDomain,
      ∃K : BoundaryChannels,AtFrequency R g γ lam μ (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (optical R) z K ∧
        K.m z=m ∧ K.source κ μ z=j ∧ K.mixFields γ lam A B κ μ z=W z) :=by
  let H:=exactStationary rp hot g γ
  let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
  have G:=(H.global_meromorphic_stress (physical_rates R) gp lp mp κ A B m j).2.2
  have D (z : ℂ) (h : z∈dirichletDomain R lam) : (fixedMatrix U V).det z≠0:=by
    intro zero
    obtain ⟨im,slow,cold⟩:=(canonical_growth_region rp hot gp.le lp mp g h.1).2 zero
    rcases h.2 with n|q|r
    · exact n im
    · linarith
    · linarith
  have M (z : ℂ) (h : z∈splitGrowthDomain) : (mixedMatrix U V κ μ).det z≠0:=
    fun zero=>h.2 ((canonical_growth_region rp hot gp.le lp mp g h.1).1 κ zero)
  exact ⟨⟨fun z h=>((G z h.1).2.2 (D z h)).1, fun z h=>((G z h.1).2.2 (D z h)).2⟩,
    ⟨fun z h=>((G z h.1).2.1 (M z h)).1,fun z h=>((G z h.1).2.1 (M z h)).2⟩⟩

theorem uniform_holomorphic_dirichlet {R γ lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0<γ)
    (lp : 0<lam) (mp : 0<μ) (g : ℝ) (stable : 1/2≤lam ∨ 6≤4*lam+9*R^2) (A B m j : ℂ) :
    let H:=exactStationary rp hot g γ
    let U:=H.normalizedChannel lam 1 0;let V:=H.normalizedChannel lam 0 1
    AnalyticOnNhd ℂ ((fixedMatrix U V).tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j)
      {z : ℂ|0<z.re} :=by
  apply (vacuum_domain_global_stress rp hot gp lp mp g 0 A B m j).1.1.mono
  intro z p
  refine ⟨p,Or.inr ?_⟩
  rcases stable with a|b
  · exact Or.inl (by nlinarith [sq_nonneg z.re])
  · exact Or.inr b

#print axioms canonical_growth_region
#print axioms vacuum_domain_global_stress
#print axioms uniform_holomorphic_dirichlet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
