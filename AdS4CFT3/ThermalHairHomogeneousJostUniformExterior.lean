import AdS4CFT3.ThermalHairHomogeneousJostCommonTip
import AdS4CFT3.ThermalHairHomogeneousBoundedOpticalClock

/-!
# A common actual optical-field bound for all n in the compact [0,1] window

The finite exterior segment uses the original nonextremal Jost
common slab solution bound and the actual bounded optical clock.
The whole UV tail uses the true BF resonance-subtracted pair,
uniform integrable row bound, and a uniform base norm obtained
from finite-radius relative spectral continuity on the compact
real interval. The physical log bound |L|≤sqrt(r) transforms
bounded BF variables into a common bound on psi itself. Thus
the exterior part of the true static/growing cross-Wronskian
comparison has one finite bound, independent of n→0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.UniformBoundary
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem smallGrowthWindow_compact:IsCompact smallGrowthWindow:=
  isCompact_Icc.image Complex.continuous_ofReal

theorem ActualHomogeneousJostData.uniform_BF_tail_norm
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀z∈smallGrowthWindow,∀r≥a,
      ‖familySubtraction P J.ψ J.η r z‖+‖familyNormal P J.ψ J.η r z‖≤C:=by
  obtain ⟨D,a,Dp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T 1 zero_le_one
  have a0:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  let base:=fun z:ℂ=>Complex.normSq (familySubtraction P J.ψ J.η a z)+
    Complex.normSq (familyNormal P J.ψ J.η a z)
  have C:=homogeneous_finite_BF_rows_continuous (P:=P) (J.finite_continuity ar).1 (J.finite_continuity ar).2
  have cont:ContinuousOn base closedLaplace:=
    (Complex.continuous_normSq.continuousOn.comp C.1 (mapsTo_univ _ _)).add
      (Complex.continuous_normSq.continuousOn.comp C.2 (mapsTo_univ _ _))
  have sub:smallGrowthWindow⊆closedLaplace:=fun z hz=>(smallGrowthWindow_closed z hz).1
  obtain ⟨Kb,KB⟩:=smallGrowthWindow_compact.bddAbove_image (cont.mono sub)
  let K:=max 0 Kb
  have Kp:0≤K:=le_max_left _ _
  have Kbound(z:ℂ)(hz:z∈smallGrowthWindow):base z≤K:=
    (KB (mem_image_of_mem base hz)).trans (le_max_right _ _)
  let M:=K*Real.exp (4*D/a)+2
  have Mp:0≤M:=by dsimp [M];positivity
  refine ⟨M,a,Mp,ap,?_⟩
  intro z hz r hr
  have rows:=J.real_rows B T (smallGrowthWindow_closed z hz).1
  have F(t:ℝ)(ht:a≤t):HasDerivAt (fun t=>familySubtraction P J.ψ J.η t z)
      (familyValueDerivative P J.ψ J.η t z) t:=
    (actual_homogeneous_subtracted_BF_rows B rows (ar.trans_le ht)).1
  have N(t:ℝ)(ht:a≤t):HasDerivAt (fun t=>familyNormal P J.ψ J.η t z)
      (familySlopeDerivative P J.ψ J.η t z) t:=
    (actual_homogeneous_subtracted_BF_rows B rows (ar.trans_le ht)).2
  have G(t:ℝ)(ht:a≤t):‖familyValueDerivative P J.ψ J.η t z‖≤D/t^2*
      (‖familySubtraction P J.ψ J.η t z‖+‖familyNormal P J.ψ J.η t z‖)∧
      ‖familySlopeDerivative P J.ψ J.η t z‖≤D/t^2*
      (‖familySubtraction P J.ψ J.η t z‖+‖familyNormal P J.ψ J.η t z‖):=
    row t ht z (smallGrowthWindow_closed z hz).2 _ _
  have q:=actual_two_trace_tail_norm_bound a0 Dp Kp F N G (Kbound z hz) r hr
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at q
  unfold M
  nlinarith [sq_nonneg (‖familySubtraction P J.ψ J.η r z‖-1),
    sq_nonneg (‖familyNormal P J.ψ J.η r z‖-1)]

theorem ActualHomogeneousJostData.uniform_optical_tail_bound
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ∃K a:ℝ,0≤K∧max P.R 1<a∧∀z∈smallGrowthWindow,∀r≥a,‖J.ψ z r‖≤K:=by
  obtain ⟨C,b,Cp,bp,H⟩:=J.uniform_BF_tail_norm B T
  obtain ⟨d,db⟩:=eventually_atTop.mp (actual_BF_log_sqrt_bound B.mupos)
  let a:=max b d
  have ap:max P.R 1<a:=bp.trans_le (le_max_left _ _)
  refine ⟨C,a,Cp,ap,?_⟩
  intro z hz r hr
  have r1:1≤r:=((le_max_right P.R 1).trans ap.le).trans hr
  have rp:0<r:=zero_lt_one.trans_le r1
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr r1
  have sp:0<Real.sqrt r:=Real.sqrt_pos.mpr rp
  have Lb:=db r ((le_max_right _ _).trans hr)
  have Q:=H z hz r ((le_max_left _ _).trans hr)
  have e:(Real.sqrt r:ℂ)*J.ψ z r=familySubtraction P J.ψ J.η r z+
      dynBFLog P.mu r*familyNormal P J.ψ J.η r z:=by
    unfold familySubtraction homogeneousBFSubtracted familyNormal homogeneousBFValue
    ring
  have normE:=norm_add_le (familySubtraction P J.ψ J.η r z)
    (dynBFLog P.mu r*familyNormal P J.ψ J.η r z)
  rw [←e,norm_mul,Complex.norm_real,Real.norm_of_nonneg sp.le,norm_mul] at normE
  have cmp:‖familySubtraction P J.ψ J.η r z‖+
      ‖dynBFLog P.mu r‖*‖familyNormal P J.ψ J.η r z‖≤Real.sqrt r*C:=by
    calc
      _ ≤ Real.sqrt r*‖familySubtraction P J.ψ J.η r z‖+
          Real.sqrt r*‖familyNormal P J.ψ J.η r z‖:=
        add_le_add (by nlinarith [mul_nonneg (sub_nonneg.mpr s1) (norm_nonneg (familySubtraction P J.ψ J.η r z))])
          (mul_le_mul_of_nonneg_right Lb (norm_nonneg _))
      _ = Real.sqrt r*(‖familySubtraction P J.ψ J.η r z‖+‖familyNormal P J.ψ J.η r z‖):=by ring
      _ ≤ _ :=mul_le_mul_of_nonneg_left Q sp.le
  exact le_of_mul_le_mul_left (normE.trans cmp) sp

theorem ActualHomogeneousJostData.uniform_exterior_optical_field
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a:ℝ} (ar:P.R<a):
    ∃K:ℝ,0≤K∧∀n:ℝ,0≤n→n≤1→∀r≥a,|(J.ψ (n:ℂ) r).re|≤K:=by
  obtain ⟨D,b,Dp,bp,tail⟩:=J.uniform_optical_tail_bound B T
  have br:P.R<b:=(le_max_left P.R 1).trans_lt bp
  obtain ⟨H,_,Hp,_,slab,_⟩:=J.common_slab_h_bound br
  obtain ⟨τmax,upper⟩:=actual_optical_clock_upper_bound B J
  let K:=max D (b*Real.exp (max 0 τmax)*H)
  refine ⟨K,Dp.trans (le_max_left _ _),?_⟩
  intro n np n1 r hr
  have rr:P.R<r:=ar.trans_le hr
  rcases le_total b r with hb|hb
  · exact ((Complex.abs_re_le_norm _).trans (tail _ (smallGrowthWindow_real np n1) r hb)).trans (le_max_left _ _)
  · have hbound:=slab _ (smallGrowthWindow_real np n1) r ⟨rr.le,hb⟩
    have phase:n*τ r ≤ max 0 τmax:=
      calc
        _ ≤ n*max 0 τmax:=mul_le_mul_of_nonneg_left ((upper r rr).trans (le_max_right _ _)) np
        _ ≤ 1*max 0 τmax:=mul_le_mul_of_nonneg_right n1 (le_max_left _ _)
        _ = _ :=one_mul _
    have hψ:‖J.ψ (n:ℂ) r‖≤b*Real.exp (max 0 τmax)*H:=by
      unfold ψ scalar h masterField Jost.staticField Jost.clockFactor
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re]
      simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Real.norm_of_nonneg (T.radius.trans rr).le]
      rw [←mul_assoc]
      have ep:=Real.exp_le_exp.mpr phase
      exact mul_le_mul (mul_le_mul hb ep (Real.exp_nonneg _) (T.radius.trans br).le)
        hbound (norm_nonneg _) (mul_nonneg (T.radius.trans br).le (Real.exp_nonneg _))
    exact ((Complex.abs_re_le_norm _).trans hψ).trans (le_max_right _ _)

#print axioms ActualHomogeneousJostData.uniform_BF_tail_norm
#print axioms ActualHomogeneousJostData.uniform_exterior_optical_field
end AdS4CFT3.Scalar.Thermal.Homogeneous
