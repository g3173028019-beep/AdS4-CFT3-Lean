import AdS4CFT3.ThermalHairHomogeneousRealBFRatioUV
import AdS4CFT3.ThermalHairHomogeneousActualSpectralResponse
import AdS4CFT3.ThermalHairHomogeneousBFRatioTailUpper
import AdS4CFT3.ThermalHairHomogeneousRobinHighExpression

/-!
# True homogeneous finite-hair Robin spectrum has bounded growth

At large real n, the actual positive BF Riccati ratio obeys
y(n)<n/sqrt(n²-C), while y'≤r/S. The actual curvature rate
r/S−1/r=O(r^-3) shows y−log(r/mu)+D/r² is decreasing along
the UV tail. Its true strong BF limit is Re(beta)/Re(alpha).
Consequently

    Re(beta)/Re(alpha)
      ≤ n/sqrt(n²-C) - log(n/mu) + D/n² --> -infinity

as n→∞. This supplies a true bound on all positive-real
Dirichlet and arbitrary fixed real Robin growth poles, in
addition to offaxis exclusion. It is an upper spectral bound,
not a claim the low-frequency growing spectrum is empty or
the independent static thermal charge has been fixed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_Robin_growth_quantitative {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} {C D a n:ℝ} (Cp:0<C) (Dp:0≤D) (ap:max P.R 1<a)
    (lower:∀r>P.R,-C≤actualHomogeneousDeformedPotential P r)
    (rate:∀r≥a,‖r/P.s r-1/r‖≤2*D/r^3)
    (np:a≤n) (nc:C<n^2)
    {ψ η b c:ℝ→ℂ} {α β cH:ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η)
    (A:HomogeneousAdvancedTrace P.R P.s τ (n:ℂ) ψ η b c P.R cH)
    (F:HomogeneousBFTrace P.mu P.s ψ η α β):
    0<α.re∧β.re/α.re<
      n/Real.sqrt (n^2-C)-Real.log (n/P.mu)+D/n^2:=by
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  have n0:0<n:=a0.trans_le np
  obtain ⟨pos,barrier,dy⟩:=actual_homogeneous_large_growth_BF_ratio B T n0 Cp nc lower H A
  have mass(r:ℝ)(hr:P.R<r):0<n^2+actualHomogeneousDeformedPotential P r:=by linarith [lower r hr]
  have alpha:=actual_positive_weighted_normal_alpha B H T.speed mass pos F
  let x:=fun r=>(homogeneousBFValue ψ r).re
  let w:=fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re
  let y:=homogeneousRealBFRatio x w
  have rows:=actual_homogeneous_real_parts_BF_pair B H
  have Diff(r:ℝ)(hr:a≤r):DifferentiableAt ℝ y r:=by
    have rr:=ar.trans_le hr
    exact (real_BF_ratio_jet rows rr (T.radius.trans rr) (T.speed r rr) (pos r rr).2).differentiableAt
  have Deriv(r:ℝ)(hr:a≤r):deriv y r≤1/r+2*D/r^3:=by
    have rr:=ar.trans_le hr
    have q:r/P.s r-1/r≤‖r/P.s r-1/r‖:=by
      rw [Real.norm_eq_abs];exact le_abs_self _
    have e: r/P.s r-1/r≤2*D/r^3:=q.trans (rate r hr)
    exact (dy r rr).trans (by linarith)
  have uv:=actual_homogeneous_real_BF_ratio_limit B T F alpha
  have cmp:=real_BF_ratio_tail_upper a0 B.mupos Dp Diff Deriv uv n np
  exact ⟨alpha,cmp.trans_lt (by have h:=barrier n (ar.trans_le np); linarith)⟩

theorem actual_homogeneous_all_growth_bounded {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (F:ActualHomogeneousResponseFamily P τ) (κ:ℝ):
    ∃N:ℝ,0<N∧∀z∈openLaplace,
      (F.α z=0∨actualRobinSource κ F.α F.β z=0)→z.im=0∧z.re<N:=by
  obtain ⟨C,Cp,CB⟩:=actual_homogeneous_deformed_global_bound P T B
  let C':=C+1
  have C'p:0<C':=by dsimp [C'];linarith
  have lower(r:ℝ)(hr:P.R<r):-C'≤actualHomogeneousDeformedPotential P r:=by
    have h:=CB r hr
    rw [Real.norm_eq_abs] at h
    have q:-(actualHomogeneousDeformedPotential P r)≤C:=(neg_le_abs _).trans h
    dsimp [C']
    linarith
  obtain ⟨D,a,Dp,ap,rate⟩:=actual_BF_metric_weight_tail_rate B T
  have atB:=actual_homogeneous_Robin_bound_expression_atBot (C:=C') (D:=D) B.mupos
  obtain ⟨b,bb⟩:=eventually_atTop.mp (atB.eventually (eventually_lt_atBot κ))
  let N:=max (max a b) (Real.sqrt C'+1)
  have Np:0<N:=zero_lt_one.trans_le ((le_add_of_nonneg_left (Real.sqrt_nonneg C')).trans (le_max_right _ _))
  refine ⟨N,Np,?_⟩
  intro z zp source
  have im:z.im=0:=by
    by_contra ne
    obtain ⟨d,r⟩:=F.no_nonreal_growth z (show z∈closedLaplace from (show 0<z.re from zp).le) ne
    exact source.elim d (r κ)
  refine ⟨im,?_⟩
  by_contra! high
  have za:a≤z.re:=(le_max_left a b).trans ((le_max_left _ _).trans high)
  have zb:b≤z.re:=(le_max_right a b).trans ((le_max_left _ _).trans high)
  have zs:Real.sqrt C'+1≤z.re:=(le_max_right _ _).trans high
  have nc:C'<z.re^2:=by nlinarith [Real.sq_sqrt C'p.le,Real.sqrt_nonneg C']
  have e:z=(z.re:ℂ):=by apply Complex.ext <;> simp [im]
  have data:=F.physical z (show z∈closedLaplace from (show 0<z.re from zp).le)
  have H:=actual_homogeneous_real_optical_rows B data.1
  rw [e] at H data
  obtain ⟨alpha,ratio⟩:=actual_homogeneous_Robin_growth_quantitative B T C'p Dp ap lower
    (fun r hr=>(rate r hr).2) za nc H data.2.1 data.2.2
  have cmp:=ratio.trans (bb z.re zb)
  rcases source with d|d
  · rw [e] at d
    rw [d,Complex.zero_re] at alpha
    exact (lt_irrefl _ alpha)
  · rw [e] at d
    unfold actualRobinSource at d
    have f:=congrArg Complex.re (sub_eq_zero.mp d).symm
    simp [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at f
    rw [f] at cmp
    have eq:κ*(F.α (z.re:ℂ)).re/(F.α (z.re:ℂ)).re=κ:=by field_simp [alpha.ne']
    rw [eq] at cmp
    exact (lt_irrefl _ cmp)

#print axioms actual_homogeneous_Robin_growth_quantitative
#print axioms actual_homogeneous_all_growth_bounded
end AdS4CFT3.Scalar.Thermal.Homogeneous
