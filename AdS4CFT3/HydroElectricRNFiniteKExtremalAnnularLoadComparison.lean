import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularUV
/-!
# Dependence of true extremal radial solutions on their physical load

For fixed nonzero causal frequency and two bounded load
functions, an arbitrary common load cap gives a single
weighted rate. Subtracting the exact integral equations
and estimating the load difference in the same weighted
norm yields a Lipschitz dependence on the actual load,
not merely continuity of coefficients in the ODE.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal AdS4CFT3.Scalar.Thermal Jost

def differenceLoad (A B:ExtremalLoadData) (ρ:ℝ) (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ):ExtremalLoadData:=
  ⟨A.V-B.V,ρ,R,A.continuous.sub B.continuous,D⟩

lemma inner_load_difference (A B:ExtremalLoadData) {ρ:ℝ} (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ)
    {s:ℂ} (S:s∈closedRight) (W:Bool) {Y:ℝ→ℂ} (C:Continuous Y) (x:ℝ):
    inner 0 1 (annularWeight W s) (differenceLoad A B ρ R D).V Y x=
      inner 0 1 (annularWeight W s) A.V Y x-inner 0 1 (annularWeight W s) B.V Y x:=by
  have int (E:ExtremalLoadData):IntervalIntegrable (driving 0 1 (annularWeight W s) E.V Y) volume 0 x:=by
    cases W
    · exact (onePatch (E.patch S)).driver_integrable C _ _
    · exact (E.patch S).driver_integrable C _ _
  unfold Jost.inner
  rw [←intervalIntegral.integral_sub (int A) (int B)]
  congr 1
  funext y
  unfold driving trim differenceLoad
  split_ifs <;> simp <;>ring

lemma single_load_difference (A B:ExtremalLoadData) {ρ:ℝ} (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ)
    {s:ℂ} (S:s∈closedRight) {Y:ℝ→ℂ} (C:Continuous Y) (x:ℝ):
    singleAction s (w 3 s) (differenceLoad A B ρ R D).V Y x=
      singleAction s (w 3 s) A.V Y x-singleAction s (w 3 s) B.V Y x:=by
  unfold singleAction
  rw [show inner 0 1 (fun _=>1) (differenceLoad A B ρ R D).V Y x=
    inner 0 1 (fun _=>1) A.V Y x-inner 0 1 (fun _=>1) B.V Y x from inner_load_difference A B R D S false C x,
    show inner 0 1 (w 3 s) (differenceLoad A B ρ R D).V Y x=
    inner 0 1 (w 3 s) A.V Y x-inner 0 1 (w 3 s) B.V Y x from inner_load_difference A B R D S true C x]
  ring

lemma annular_solution_common_norm (A:ExtremalLoadData) {s H:ℂ} (S:s∈closedPuncturedRight)
    {r:ℝ} (r0:0<r) (con:A.M/(‖s‖*r)≤1/2)
    {Y:ℝ→ℂ} (T:SingleSolves s (w 3 s) A.V H Y):
    ‖encode 0 1 r Y T.continuous‖≤2*‖H‖:=by
  let P:=A.patch S.1
  have s0:s≠0:=by simpa using S.2
  let g:=encode 0 1 r Y T.continuous
  have E:singleStep P s0 H r g=g:=single_encode_fixed P s0 T r
  have K:=singleStep_dist P s0 H r0 g 0
  rw [E,dist_eq_norm,dist_zero_right] at K
  have K':‖g-singleStep P s0 H r 0‖≤(1/2:ℝ)*‖g‖:=
    K.trans (mul_le_mul_of_nonneg_right con (norm_nonneg _))
  have bnd:‖singleStep P s0 H r 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x
    rw [single_step_zero_ext A S.1 s0,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg r0.le (sub_nonneg.mpr x.property.1)))
  have R:=norm_le_norm_sub_add g (singleStep P s0 H r 0)
  change ‖g‖≤_
  linarith

theorem actual_annular_load_difference (A B:ExtremalLoadData) {ρ:ℝ} (R:0≤ρ)
    (D:∀x∈Ioc (0:ℝ) 1,‖A.V x-B.V x‖≤ρ) {s:ℂ} (S:s∈closedPuncturedRight)
    {r:ℝ} (r0:0<r) (a:A.M/(‖s‖*r)≤1/2) (b:B.M/(‖s‖*r)≤1/2)
    (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ‖annularSelected A H s x-annularSelected B H s x‖≤
      4*ρ*‖H‖/(‖s‖*r)*weight r 0 x:=by
  have s0:s≠0:=by simpa using S.2
  let Y:=annularSelected A H s
  let Z:=annularSelected B H s
  have YA:SingleSolves s (w 3 s) A.V H Y:=annular_selected_spec A H S
  have ZB:SingleSolves s (w 3 s) B.V H Z:=annular_selected_spec B H S
  let F:=encode 0 1 r Y YA.continuous
  let G:=encode 0 1 r Z ZB.continuous
  have gcap:‖G‖≤2*‖H‖:=annular_solution_common_norm B S r0 b ZB
  have subcap:‖F-G‖≤(1/2:ℝ)*‖F-G‖+ρ/(‖s‖*r)*(2*‖H‖):=by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    have HH:∀v∈Ioc (0:ℝ) 1,‖Y v-Z v‖≤‖F-G‖*weight r 0 v:=by
      intro v V
      have E:‖Y v/(weight r 0 v:ℂ)-Z v/(weight r 0 v:ℂ)‖≤‖F-G‖:=
        (F-G).norm_coe_le_norm ⟨v,⟨V.1.le,V.2⟩⟩
      rw [←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at E
      exact (div_le_iff₀ (weight_pos ..)).mp E
    have GG:∀v∈Ioc (0:ℝ) 1,‖Z v‖≤2*‖H‖*weight r 0 v:=by
      intro v V
      have J:‖Z v/(weight r 0 v:ℂ)‖≤2*‖H‖:=(G.norm_coe_le_norm ⟨v,⟨V.1.le,V.2⟩⟩).trans gcap
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at J
      exact (div_le_iff₀ (weight_pos ..)).mp J
    have E:=single_weighted_small (A.patch S.1) s0 (norm_nonneg (F-G)) r0 y.property HH
    have L:=single_weighted_small ((differenceLoad A B ρ R D).patch S.1) s0
      (show 0≤2*‖H‖ by positivity) r0 y.property GG
    change ‖Y y/(weight r 0 y:ℂ)-Z y/(weight r 0 y:ℂ)‖≤_
    rw [←sub_div,YA.equation y y.property,ZB.equation y y.property,add_sub_add_left_eq_sub]
    have dec:singleAction s (w 3 s) A.V Y y-singleAction s (w 3 s) B.V Z y=
      singleAction s (w 3 s) A.V (Y-Z) y+singleAction s (w 3 s) (differenceLoad A B ρ R D).V Z y:=by
      rw [single_sub (A.patch S.1) s YA.continuous ZB.continuous,single_load_difference A B R D S.1 ZB.continuous]
      ring
    rw [dec,add_div]
    exact (norm_add_le _ _).trans (add_le_add (E.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) L)
  have normbound:‖F-G‖≤4*ρ*‖H‖/(‖s‖*r):=by
    have e:4*ρ*‖H‖/(‖s‖*r)=2*(ρ/(‖s‖*r)*(2*‖H‖)):=by ring
    rw [e]
    linarith
  have J:‖Y x/(weight r 0 x:ℂ)-Z x/(weight r 0 x:ℂ)‖≤4*ρ*‖H‖/(‖s‖*r):=
    ((F-G).norm_coe_le_norm ⟨x,X⟩).trans normbound
  rw [←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at J
  exact (div_le_iff₀ (weight_pos ..)).mp J

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
