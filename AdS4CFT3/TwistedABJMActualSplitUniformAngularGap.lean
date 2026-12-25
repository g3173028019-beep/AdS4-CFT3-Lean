import AdS4CFT3.TwistedABJMActualSplitUniformStrictSlope
import AdS4CFT3.TwistedABJMActualSplitPhysicalCommonOffset
/-! # True uniformly coercive angular chord at fixed radial separation

The Cauchy-Riemann derivative identifies the derivative of the
original real matter row with the actual imaginary radial slope.
For strict doublets the combined slope estimate turns the true
physical kernel into a uniformly strongly concave angular function.
No spacing, angular wall margin, or continuum samples are assumed.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Complex
variable {a b α:ℝ}

theorem actual_split_real_matter_angle_deriv(P:actualSplitNaturalParameters a b)
    (A:α∈actualSplitAllowedAngles a b)(t:ℝ):
    HasDerivAt (actualSplitRealMatter a b t) (2*Real.pi*actualSplitPhysicalSlopeWeight a b α t) α:=by
  let s:=actualFixedAngleLogPoint α t
  let g:=actualSplitNaturalSlope a b s
  have H:=actual_split_natural_log_deriv a b P s ((actual_split_allowed_angle_strip a b t α).mpr A)
  have F:HasDerivAt (fun u:ℂ=>(t:ℂ)+u*I) I (α:ℂ):=
    by simpa only [one_mul] using ((hasDerivAt_id' (α:ℂ)).mul_const I).const_add (t:ℂ)
  have D:HasDerivAt (fun u:ℂ=>actualSplitNaturalLogEdge a b ((t:ℂ)+u*I)) (g*I) (α:ℂ):=by
    change HasDerivAt (actualSplitNaturalLogEdge a b) g ((t:ℂ)+(α:ℂ)*I) at H
    exact H.comp (α:ℂ) F
  have E:HasDerivAt (fun u:ℝ=>(actualSplitNaturalLogEdge a b (actualFixedAngleLogPoint u t)).re)
      (g*I).re α:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt α D.comp_ofReal
  convert E using 1
  · rfl
  · unfold actualSplitPhysicalSlopeWeight
    change 2*Real.pi*(-g.im/(2*Real.pi))=(g*I).re
    rw [Complex.mul_re,Complex.I_re,Complex.I_im]
    field_simp [Real.pi_ne_zero]
    <;>ring

theorem actual_split_uniform_angular_concavity(P:actualSplitNaturalParameters a b)
    (A:a<Real.pi/2)(B:b<Real.pi/2)(t:ℝ):
    ConcaveOn ℝ (actualSplitAllowedAngles a b)
      (fun α=>actualSplitJointPairPotential a b t α+
        actualSplitUniformSlopeFloor a b*Real.exp (-|t|)/2*α^2):=by
  let m:=actualSplitUniformSlopeFloor a b*Real.exp (-|t|)
  let F(α:ℝ):=actualSplitJointPairPotential a b t α+m/2*α^2
  let G(α:ℝ):= -actualSplitRealMatter a b t α/(2*Real.pi)+m*α
  have Z:(0:ℝ)∈actualSplitAllowedAngles a b:=⟨by linarith [P.2.2.1],P.1⟩
  have W:Convex ℝ (actualSplitAllowedAngles a b):=convex_Ioo _ _
  have D(α:ℝ)(V:α∈actualSplitAllowedAngles a b):HasDerivAt F (G α) α:=by
    have H:=actual_split_joint_pair_angle_deriv a b P t α Z V
    have K:=((hasDerivAt_id' α).pow 2).const_mul (m/2)
    convert H.add K using 1
    · ring
  have E(α:ℝ)(V:α∈actualSplitAllowedAngles a b):
      HasDerivAt G (m-actualSplitPhysicalSlopeWeight a b α t) α:=by
    have H:=((actual_split_real_matter_angle_deriv P V t).neg).div_const (2*Real.pi)
    have K:HasDerivAt (fun u:ℝ=>m*u) m α:=by simpa using (hasDerivAt_id' α).const_mul m
    convert H.add K using 1
    · field_simp [Real.pi_ne_zero]
      ring
  have C:ContinuousOn F (actualSplitAllowedAngles a b):=
    fun α V=>(D α V).continuousAt.continuousWithinAt
  have Q:ContinuousOn G (actualSplitAllowedAngles a b):=
    fun α V=>(E α V).continuousAt.continuousWithinAt
  have Anti:AntitoneOn G (actualSplitAllowedAngles a b):=
    antitoneOn_of_deriv_nonpos W Q
      (fun α V=>(E α (interior_subset V)).differentiableAt.differentiableWithinAt)
      (fun α V=>by
        rw [(E α (interior_subset V)).deriv]
        exact sub_nonpos.mpr (actual_split_uniform_slope_exp_floor P A B (interior_subset V) t))
  have M:AntitoneOn (deriv F) (interior (actualSplitAllowedAngles a b)):=by
    intro α V β U h
    rw [(D α (interior_subset V)).deriv,(D β (interior_subset U)).deriv]
    exact Anti (interior_subset V) (interior_subset U) h
  exact M.concaveOn_of_deriv W C (fun α V=>(D α (interior_subset V)).differentiableAt.differentiableWithinAt)

theorem actual_split_uniform_kernel_midpoint_gap(P:actualSplitNaturalParameters a b)
    (A:a<Real.pi/2)(B:b<Real.pi/2)(t α β:ℝ)
    (V:α∈actualSplitAllowedAngles a b)(W:β∈actualSplitAllowedAngles a b):
    (actualSplitPhysicalKernel a b α t+actualSplitPhysicalKernel a b β t)/2+
      actualSplitUniformSlopeFloor a b*Real.exp (-|t|)/8*(α-β)^2≤
        actualSplitPhysicalKernel a b ((α+β)/2) t:=by
  have C:=actual_split_uniform_angular_concavity P A B t
  have J:=C.2 V W (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at J
  rw [show (1/2:ℝ)*α+1/2*β=(α+β)/2 by ring] at J
  have M: (α+β)/2∈actualSplitAllowedAngles a b:=⟨by linarith [V.1,W.1],by linarith [V.2,W.2]⟩
  rw [←actual_split_physical_pair_common_exact P V,←actual_split_physical_pair_common_exact P W,
    ←actual_split_physical_pair_common_exact P M]
  nlinarith only [J]

#print axioms actual_split_real_matter_angle_deriv
#print axioms actual_split_uniform_kernel_midpoint_gap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
