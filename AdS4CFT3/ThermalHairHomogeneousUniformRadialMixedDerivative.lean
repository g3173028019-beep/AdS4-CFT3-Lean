import AdS4CFT3.ThermalHairHomogeneousUniformRadialPrimitive

/-! # Uniform local profile commutation, requiring only first parameter jets

Let F(s,r) be the actual nonlinear family, with its radial
derivative on a nonsingular interval represented by Q(s),
a Banach-differentiable continuous profile. A parameter
derivative at one radial point determines the whole first
parameter variation through the primitive of Q′.
In particular the mixed radial/parameter derivatives exist
and commute even when F has no joint second derivative.
The conclusion is valid for both the complex physical
master-field convention and the original real areal chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory
open scoped Topology Interval

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem uniform_radial_parameter_variation
    {l h t u:ℝ} (U:u∈Ioo l h)
    {F:ℝ→ℝ→E} {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)} {v0:E}
    (P:HasDerivAt (fun s=>F s u) v0 t)
    (D:HasDerivAt Q Q1 t)
    (H:∀ᶠ s in 𝓝 t,∀x∈Ioo l h,
      HasDerivAt (F s) (uniformRadialReadout (U.1.trans U.2).le (Q s) x) x):
    ∀x∈Ioo l h,HasDerivAt (fun s=>F s x)
      (v0+uniformRadialPrimitiveCLM (U.1.trans U.2).le u x Q1) t:=by
  let L: l≤h:=(U.1.trans U.2).le
  intro x X
  have subset:uIcc u x⊆Ioo l h:=by
    intro r hr
    exact ⟨lt_of_lt_of_le (lt_min U.1 X.1) hr.1,lt_of_le_of_lt hr.2 (max_lt U.2 X.2)⟩
  have repr:∀ᶠ s in 𝓝 t,F s x=F s u+uniformRadialPrimitiveCLM L u x (Q s):=by
    filter_upwards [H] with s Hs
    have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr=>Hs r (subset hr)) ((uniformRadialReadout_continuous L (Q s)).intervalIntegrable u x)
    rw [uniformRadialPrimitive_apply,J]
    abel
  exact (P.add (uniformRadialPrimitive_parameter_jet L u x D)).congr_of_eventuallyEq repr

theorem uniform_radial_parameter_mixed_jet
    {l h t u:ℝ} (U:u∈Ioo l h)
    {F:ℝ→ℝ→E} {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)} {v0:E}
    (P:HasDerivAt (fun s=>F s u) v0 t)
    (D:HasDerivAt Q Q1 t)
    (H:∀ᶠ s in 𝓝 t,∀x∈Ioo l h,
      HasDerivAt (F s) (uniformRadialReadout (U.1.trans U.2).le (Q s) x) x):
    HasDerivAt (fun x=>deriv (fun s=>F s x) t)
      (uniformRadialReadout (U.1.trans U.2).le Q1 u) u∧
    HasDerivAt (fun s=>deriv (F s) u)
      (uniformRadialReadout (U.1.trans U.2).le Q1 u) t:=by
  let L:l≤h:=(U.1.trans U.2).le
  have V:=uniform_radial_parameter_variation U P D H
  constructor
  · apply ((uniformRadialPrimitive_radial_jet L u u Q1).const_add v0).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds U] with x X
    exact (V x X).deriv
  · have D':HasDerivAt (fun s=>uniformRadialReadout L (Q s) u) (uniformRadialReadout L Q1 u) t:=
      by simpa only [uniformRadialReadout,Function.comp_def,ContinuousMap.evalCLM_apply] using
        (ContinuousMap.evalCLM ℝ (uniformRadialClamp L u) : C(Icc l h,E)→L[ℝ] E).hasFDerivAt.comp_hasDerivAt t D
    apply D'.congr_of_eventuallyEq
    filter_upwards [H] with s Hs
    exact (Hs u U).deriv

theorem uniform_radial_parameter_mixed_commute
    {l h t u:ℝ} (U:u∈Ioo l h)
    {F:ℝ→ℝ→E} {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)} {v0:E}
    (P:HasDerivAt (fun s=>F s u) v0 t)
    (D:HasDerivAt Q Q1 t)
    (H:∀ᶠ s in 𝓝 t,∀x∈Ioo l h,
      HasDerivAt (F s) (uniformRadialReadout (U.1.trans U.2).le (Q s) x) x):
    deriv (fun s=>deriv (F s) u) t=deriv (fun x=>deriv (fun s=>F s x) t) u:=by
  obtain ⟨A,B⟩:=uniform_radial_parameter_mixed_jet U P D H
  exact B.deriv.trans A.deriv.symm

#print axioms uniform_radial_parameter_mixed_jet
#print axioms uniform_radial_parameter_mixed_commute
end AdS4CFT3.Scalar.Thermal.Homogeneous
