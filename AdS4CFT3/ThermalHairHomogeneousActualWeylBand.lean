import AdS4CFT3.ThermalHairHomogeneousActualSimpleRobin

/-!
# Actual homogeneous pole-free Weyl bands and physical Robin crossings

Where the physical Dirichlet coefficient is nonzero on a positive
real interval, the exact strong BF scalar response is strictly
decreasing. The true fixed real Robin source zero is precisely the
crossing with the prescribed real coupling. This is the λ=0 genuine
Einstein–KG channel, not the λ>0 multiple-column determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_Weyl_band_strict_antitone
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a b:ℝ} (ap:0≤a) (free:∀r∈Ioo a b,J.α (r:ℂ)≠0):
    StrictAntiOn (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (Ioo a b):=by
  let f:=actualDirichletResponse J.α J.β
  have D(r:ℝ)(hr:r∈Ioo a b):HasDerivAt (fun t:ℝ=>(f (t:ℂ)).re) (deriv f (r:ℂ)).re r:=
    (J.actual_Weyl_response_analytic B T (ap.trans_lt hr.1) (free r hr)).differentiableAt.hasDerivAt.real_of_complex
  apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
  · intro r hr
    exact (D r hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(D r hr).deriv]
    exact J.actual_Weyl_derivative_strict_negative B T (ap.trans_lt hr.1) (free r hr)

theorem ActualHomogeneousJostData.actual_Robin_source_iff_Weyl
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n κ:ℝ} (np:0<n) (an:J.α (n:ℂ)≠0):
    actualRobinSource κ J.α J.β (n:ℂ)=0↔
      (actualDirichletResponse J.α J.β (n:ℂ)).re=κ:=by
  constructor
  · intro h
    have e:actualDirichletResponse J.α J.β (n:ℂ)=(κ:ℂ):=by
      apply (div_eq_iff an).mpr
      exact (sub_eq_zero.mp h).symm
    rw [e,Complex.ofReal_re]
  · intro h
    have e:actualDirichletResponse J.α J.β (n:ℂ)=(κ:ℂ):=
      Complex.ext h (J.actual_Weyl_real_growth_axis B T np)
    exact sub_eq_zero.mpr ((div_eq_iff an).mp e).symm

theorem ActualHomogeneousJostData.actual_Weyl_band_Robin_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a b κ:ℝ} (ap:0≤a) (free:∀r∈Ioo a b,J.α (r:ℂ)≠0)
    {x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b)
    (X:actualRobinSource κ J.α J.β (x:ℂ)=0)
    (Y:actualRobinSource κ J.α J.β (y:ℂ)=0):x=y:=by
  have M:=J.actual_Weyl_band_strict_antitone B T ap free
  have Xr:=(J.actual_Robin_source_iff_Weyl B T (ap.trans_lt hx.1) (free x hx)).mp X
  have Yr:=(J.actual_Robin_source_iff_Weyl B T (ap.trans_lt hy.1) (free y hy)).mp Y
  exact M.injOn hx hy (Xr.trans Yr.symm)

theorem ActualHomogeneousJostData.actual_Weyl_band_Robin_crossing
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a b κ:ℝ} (ap:0≤a) (free:∀r∈Ioo a b,J.α (r:ℂ)≠0)
    {r s:ℝ} (rr:r∈Ioo a b) (ss:s∈Ioo a b) (rs:r<s)
    (high:κ<(actualDirichletResponse J.α J.β (r:ℂ)).re)
    (low:(actualDirichletResponse J.α J.β (s:ℂ)).re<κ):
    ∃!t:ℝ,t∈Ioo a b∧actualRobinSource κ J.α J.β (t:ℂ)=0:=by
  let F:=fun t:ℝ=>(actualDirichletResponse J.α J.β (t:ℂ)).re
  have sub:Icc r s⊆Ioo a b:=fun t ht=>⟨rr.1.trans_le ht.1,ht.2.trans_lt ss.2⟩
  have C:ContinuousOn F (Icc r s):=by
    intro t ht
    have A:=J.actual_Weyl_response_analytic B T (ap.trans_lt (sub ht).1) (free t (sub ht))
    exact (Complex.continuous_re.continuousAt.comp
      (A.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨t,ht,e⟩:=intermediate_value_Icc' rs.le C ⟨low.le,high.le⟩
  have R:actualRobinSource κ J.α J.β (t:ℂ)=0:=
    (J.actual_Robin_source_iff_Weyl B T (ap.trans_lt (sub ht).1) (free t (sub ht))).mpr e
  refine ⟨t,⟨sub ht,R⟩,?_⟩
  intro y hy
  exact J.actual_Weyl_band_Robin_unique B T ap free hy.1 (sub ht) hy.2 R

#print axioms ActualHomogeneousJostData.actual_Weyl_band_strict_antitone
#print axioms ActualHomogeneousJostData.actual_Weyl_band_Robin_crossing
end AdS4CFT3.Scalar.Thermal.Homogeneous
