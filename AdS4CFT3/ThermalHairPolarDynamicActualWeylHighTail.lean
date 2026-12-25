import AdS4CFT3.ThermalHairPolarDynamicAnalyticIncomingSource

/-!
# The actual high-growth tail has no Dirichlet poles and at most one Robin root

The exact finite real Dirichlet growth bound supplies a
pole-free half-line on the growing axis. On this entire
half-line the physical scalar Weyl response is strictly
decreasing. Every real Robin parameter therefore has at
most one positive growth frequency there (possibly none).
No unproved asymptotic value of χ at infinity is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Complex

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_high_real_Weyl_tail (B:WeylBackground P):
    ∃a:ℝ,0<a∧(∀r>a,C.dirichletDet (r:ℂ)≠0)∧
      StrictAntiOn (fun r:ℝ=>(C.response (r:ℂ)).re) (Ioi a):=by
  obtain ⟨K,K0,cut⟩:=B.dirichlet_real_growth_cutoff
  let a:=K+1
  have ap:0<a:=by dsimp [a];linarith
  have noPole(r:ℝ)(hr:a<r):C.dirichletDet (r:ℂ)≠0:=by
    have p:0<r:=ap.trans hr
    have high:K<r^2:=by dsimp [a] at hr;nlinarith [sq_nonneg K]
    exact (C.dirichlet_free_iff B p).mp (cut r p high)
  refine ⟨a,ap,noPole,?_⟩
  intro x hx y hy xy
  let b:=y+1
  have ab:a<b:=hy.trans (lt_add_one y)
  have band:=C.actual_weyl_band B ap.le ab (fun r hr=>noPole r hr.1)
  exact (band.strict_antitone B) ⟨hx,xy.trans (lt_add_one y)⟩ ⟨hy,lt_add_one y⟩ xy

include C in
theorem actual_high_tail_robin_at_most_one (B:WeylBackground P):
    ∃a:ℝ,0<a∧∀κ x y:ℝ,a<x→a<y→RealRobinMode P κ (x:ℂ)→RealRobinMode P κ (y:ℂ)→x=y:=by
  obtain ⟨a,ap,D,anti⟩:=C.actual_high_real_Weyl_tail B
  refine ⟨a,ap,?_⟩
  intro κ x y hx hy X Y
  have e(r:ℝ)(hr:a<r)(W:RealRobinMode P κ (r:ℂ)):(C.response (r:ℂ)).re=κ:=by
    have p:=ap.trans hr
    have eq: C.response (r:ℂ)=(κ:ℂ):=
      (real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B p).mpr (D r hr))
        (C.response_solved p (D r hr))).mp W
    simpa only [eq,Complex.ofReal_re]
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have less:=anti hx hy h
    change (C.response (y:ℂ)).re<(C.response (x:ℂ)).re at less
    rw [e y hy Y,e x hx X] at less
    exact lt_irrefl _ less
  · have less:=anti hy hx h
    change (C.response (x:ℂ)).re<(C.response (y:ℂ)).re at less
    rw [e x hx X,e y hy Y] at less
    exact lt_irrefl _ less

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_high_tail_robin_at_most_one
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
