import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualHessian
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientTrueFixedRadiusChartCurve

/-! # True source-free near-bald physical thermodynamic Hessian positivity

At a realized nonzero free-quotient hairy saddle close to the bald
centre, retain the exact physical measured two-control response
K=2+a²Q and χ=χ₀+log(1−a²c)/2+a²P. The original positive
canonical quartic B_can=B₄−γ(1+4L)²/4 implies both the positive
fixed-entropy scalar curvature and positive true full Hessian
determinant. The actual state/source observations and physical
reciprocity, not separately postulated thermodynamic second
derivatives, give strict positive definiteness. Nearby actual
physical curves then imply a true strict local thermodynamic
minimum in extensive coordinates. This is a thermodynamic
stability statement, not nonlinear Lorentzian bulk stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem actual_near_bald_source_free_free_quotient_hessian_positive
    {N vol G γ c₀ χ₀ κ B₄ L:ℝ}
    (Np:0<N) (vp:0<vol) (gp:0<G) (g0:0≤γ)
    (Bcan:0<B₄-γ*(1+4*L)^2/4)
    {P Q H:(ℝ×ℝ)→ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (HC:ContDiffAt ℝ 1 H (0,c₀))
    (Pslice:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Qslice:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    let Φ:=freeQuotientPhysicalHorizonChart H
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→0<1-z.1^2*z.2→
      κ=freeQuotientMeasuredRatio P χ₀ z→
      ∀(F S:(ℝ×ℝ)→(ℝ×ℝ)) (E:(ℝ×ℝ)→ℝ),
      ∀O:GenuineHorizonChartObservation N F S E (Φ z),
      DifferentiableAt ℝ F (Φ z)→DifferentiableAt ℝ S (Φ z)→DifferentiableAt ℝ E (Φ z)→
      (∀ᶠ w in 𝓝 z,F (Φ w)=freeQuotientMeasuredSources P Q χ₀ κ w)→
      (∀ᶠ w in 𝓝 z,S (Φ w)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart w))→
      O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)→
      O.u≠0∧O.response.σ≠0∧O.response.αa≠0∧
        ∀s t:ℝ,s≠0∨t≠0→0<O.response.quadratic s t:=by
  let Φ:=freeQuotientPhysicalHorizonChart H
  have Bp:0<B₄:=by
    have h:0≤γ*(1+4*L)^2/4:=by positivity
    linarith
  have sign:=free_quotient_fixed_entropy_coeff_negative_near_bald Bp PD Pslice
  have minor:=actual_canonical_quartic_positive_minor Bcan PD QD Pslice Qslice
  have C:ContinuousAt (fun z:ℝ×ℝ=>(z.1^2,z.2)) (0,c₀):=by fun_prop
  have rt:Tendsto (fun z:ℝ×ℝ=>(z.1^2,z.2)) (𝓝 ((0:ℝ),c₀)) (𝓝 ((0:ℝ),c₀)):=by simpa using C.tendsto
  filter_upwards [sign,minor,rt.eventually (PD.eventually (by norm_num)),
    rt.eventually (QD.eventually (by norm_num)),HC.eventually (by norm_num)] with z sign0 minor0 dp dq dh
  rcases z with ⟨a,c⟩
  intro an pos zero F S E O FD SD ED Fread Sread recip
  have HD:=dh.differentiableAt (by norm_num)
  have PF:=dp.differentiableAt (by norm_num)
  have QF:=dq.differentiableAt (by norm_num)
  have D:=actual_free_quotient_fixed_entropy_curvature_from_chart an pos HD PF zero O FD SD ED Fread Sread
  have curv:0<O.response.hαα:=by
    rw [D.2]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Np)
      (sq_pos_of_ne_zero an)) sign0
  have ΦD:DifferentiableAt ℝ Φ (a,c):=(free_quotient_physical_horizon_chart_fderiv HD pos).differentiableAt
  exact actual_free_quotient_state_hessian_positive_from_measured_sources vp gp an pos PF QF zero minor0
    O ΦD FD SD Fread Sread Np curv recip

theorem actual_near_bald_source_free_free_quotient_equilibrium_minimum
    {N vol G γ c₀ χ₀ κ B₄ L:ℝ}
    (Np:0<N) (vp:0<vol) (gp:0<G) (g0:0≤γ)
    (Bcan:0<B₄-γ*(1+4*L)^2/4)
    {P Q H:(ℝ×ℝ)→ℝ}
    (PD:ContDiffAt ℝ 1 P (0,c₀)) (QD:ContDiffAt ℝ 1 Q (0,c₀))
    (HC:ContDiffAt ℝ 1 H (0,c₀))
    (Pslice:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L)
    (Qslice:∀ᶠ c in 𝓝 c₀,Q (0,c)=2*c+γ*(1+4*L)):
    let Φ:=freeQuotientPhysicalHorizonChart H
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→0<1-z.1^2*z.2→
      κ=freeQuotientMeasuredRatio P χ₀ z→
      ∀(F S:(ℝ×ℝ)→(ℝ×ℝ)) (E:(ℝ×ℝ)→ℝ),
      ∀O:GenuineHorizonChartObservation N F S E (Φ z),
      ContDiffAt ℝ 1 F (Φ z)→ContDiffAt ℝ 1 S (Φ z)→ContDiffAt ℝ 1 E (Φ z)→
      (∀ᶠ w in 𝓝 z,F (Φ w)=freeQuotientMeasuredSources P Q χ₀ κ w)→
      (∀ᶠ w in 𝓝 z,S (Φ w)=rawAmplitudeRadiusStateChart vol G (freeQuotientAmplitudeRadiusChart w))→
      O.response.σ*O.response.ta=O.response.N*(O.response.αa*O.response.jJ-O.response.αJ*O.response.ja)→
      (∀ᶠ w in 𝓝 (Φ z),Nonempty (GenuineHorizonChartObservation N F S E w))→
      let U:=physicalHorizonEnergyChart N E F S
      ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (S (Φ z))=Φ z∧ContDiffAt ℝ 1 g (S (Φ z))∧
        (∀ᶠ w in 𝓝 (Φ z),g (S w)=w)∧(∀ᶠ y in 𝓝 (S (Φ z)),S (g y)=y)∧
        (∀ᶠ y in 𝓝 (S (Φ z)),y≠S (Φ z)→U (Φ z)<U (g y)-physicalEnergyWork (F (Φ z)) N (y-S (Φ z))):=by
  let Φ:=freeQuotientPhysicalHorizonChart H
  filter_upwards [actual_near_bald_source_free_free_quotient_hessian_positive
    Np vp gp g0 Bcan PD QD HC Pslice Qslice] with z nearby
  intro an pos zero F S E O FD SD ED Fr Sr rec obs
  obtain ⟨un,sn,an',Q⟩:=nearby an pos zero F S E O (FD.differentiableAt (by norm_num))
    (SD.differentiableAt (by norm_num)) (ED.differentiableAt (by norm_num)) Fr Sr rec
  obtain ⟨g,gx,gc,l,r,_,_,minimum⟩:=O.actual_state_chart_minimum_from_genuine_physical_curves
    un sn an' FD SD ED obs Q
  exact ⟨g,gx,gc,l,r,minimum⟩

#print axioms actual_near_bald_source_free_free_quotient_hessian_positive
#print axioms actual_near_bald_source_free_free_quotient_equilibrium_minimum
end AdS4CFT3.Scalar.Thermal.Homogeneous
