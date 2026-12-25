import AdS4CFT3.ThermalHairPolarDynamicActualWeylHighLimit

/-!
# All Robin couplings that are unstable in a genuine Dirichlet-free sector

The growing susceptibility is strictly decreasing and has
actual lower tail −∞. Without assuming a nonsingular
static limit, its range is precisely the open lower ray
determined by its supremum (possibly all of ℝ). This
characterizes the physical unstable coupling set and
the monotone eigenfrequency, including divergent static
response. A finite static value is not assumed here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology
namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_robin_growing_range (B:WeylBackground P)
    (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (κ:ℝ):
    (∃!z:ℂ,0<z.re∧RealRobinMode P κ z)↔
    ∃r:ℝ,0<r∧κ<(C.response (r:ℂ)).re:=by
  have anti:=C.actual_positive_axis_weyl_strict_antitone B free
  constructor
  · rintro ⟨z,⟨zp,W⟩,_⟩
    have zi:=B.robin_growth_is_real zp W
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    have Z:RealRobinMode P κ (z.re:ℂ):=by rw [eq];exact W
    have key: (C.response (z.re:ℂ)).re=κ:=(C.actual_positive_axis_robin_iff B free zp).mp Z
    have hp : 0 < z.re/2 := by positivity
    have hr : z.re/2 < z.re := by linarith
    refine ⟨z.re/2,hp,?_⟩
    rw [←key]
    exact anti hp zp hr
  · rintro ⟨x,hx,X⟩
    have right:=C.actual_finite_hair_response_high_tail_atBot B bgQ
    obtain ⟨y,xy,Y⟩:=((eventually_gt_atTop x).and (right.eventually (eventually_lt_atBot κ))).exists
    have yp:=hx.trans xy
    let b:ℝ:=y+1
    let W:=C.actual_weyl_band B (a:=0) (b:=b) le_rfl (yp.trans (lt_add_one y)) (fun r hr=>free r hr.1)
    obtain ⟨r,hr,_⟩:=W.robin_exists_between B ⟨hx,xy.trans (lt_add_one y)⟩
      ⟨yp,lt_add_one y⟩ xy X Y
    have rp:=hx.trans hr.1.1
    refine ⟨r,⟨rp,hr.2⟩,?_⟩
    intro z hz
    have zi:=B.robin_growth_is_real hz.1 hz.2
    have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
    have Z:RealRobinMode P κ (z.re:ℂ):=by rw [eq];exact hz.2
    have E: (C.response (z.re:ℂ)).re=(C.response (r:ℂ)).re:=
      ((C.actual_positive_axis_robin_iff B free hz.1).mp Z).trans
        ((C.actual_positive_axis_robin_iff B free rp).mp hr.2).symm
    have equal:z.re=r:=by
      by_contra ne
      rcases lt_or_gt_of_ne ne with e|e
      · exact (anti hz.1 rp e).ne E.symm
      · exact (anti rp hz.1 e).ne E
    rw [←eq,equal]

theorem actual_growing_robin_exponents_reverse_coupling
    (B:WeylBackground P) (free:∀r:ℝ,0<r→C.dirichletDet (r:ℂ)≠0)
    {κ₁ κ₂:ℝ} (lt:κ₁<κ₂) {z₁ z₂:ℂ}
    (p₁:0<z₁.re) (p₂:0<z₂.re)
    (W₁:RealRobinMode P κ₁ z₁) (W₂:RealRobinMode P κ₂ z₂):
    z₂.re<z₁.re:=by
  have i₁:=B.robin_growth_is_real p₁ W₁
  have i₂:=B.robin_growth_is_real p₂ W₂
  have e₁:(z₁.re:ℂ)=z₁:=by apply Complex.ext <;> simp [i₁]
  have e₂:(z₂.re:ℂ)=z₂:=by apply Complex.ext <;> simp [i₂]
  have A₁:RealRobinMode P κ₁ (z₁.re:ℂ):=by rwa [e₁]
  have A₂:RealRobinMode P κ₂ (z₂.re:ℂ):=by rwa [e₂]
  have E₁:=(C.actual_positive_axis_robin_iff B free p₁).mp A₁
  have E₂:=(C.actual_positive_axis_robin_iff B free p₂).mp A₂
  have anti:=C.actual_positive_axis_weyl_strict_antitone B free
  by_contra! h
  rcases h.eq_or_lt with eq|strict
  · rw [eq,E₂] at E₁
    exact lt.ne E₁.symm
  · have E:=anti p₁ p₂ strict
    change (C.response (z₂.re:ℂ)).re < (C.response (z₁.re:ℂ)).re at E
    rw [E₁,E₂] at E
    exact lt.not_gt E

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_robin_growing_range
#print axioms AnalyticIncomingSource.actual_growing_robin_exponents_reverse_coupling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
