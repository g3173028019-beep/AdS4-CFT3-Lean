import AdS4CFT3.DiskQESAngularInfiniteCubicMeanPrimitive
import AdS4CFT3.DiskQESAngularFinitePhysicalGraph

/-!
# Actual finite-energy regular axisymmetric component of the cubic correction

The true mean nonlinear source produces a genuine radial
graph, not just a weak zero-frequency label. Its radial
slope is the actual mean physical current divided by the
Jacobi radial weight; this slope is differentiable in the
interior. The radial primitive has finite axis height and
actual physical UV anchoring, with its radial quadratic
energy bounded by the leading uniform energy cube. This
is the exact regular radial component of the cubic
response produced by the infinite mixed leading phases.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance cubicMeanGraphDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def actualCubicMeanGraph (h : ℝ→ℝ→ℝ) (t _φ : ℝ) := actualCubicMeanPrimitive h t

theorem actual_cubic_mean_graph_radial {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (actualCubicMeanGraph (infiniteClosedGraph n α j)) t φ=actualCubicMeanSlope (infiniteClosedGraph n α j) t :=
  (actual_cubic_mean_primitive_derivative H α T).deriv

theorem actual_cubic_mean_graph_angular (h : ℝ→ℝ→ℝ) (t φ : ℝ):
    graphAngular (actualCubicMeanGraph h) t φ=0:=deriv_const _ _

theorem actual_cubic_mean_graph_jets {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    InteriorGraphJets (actualCubicMeanGraph (infiniteClosedGraph n α j)) := by
  let h:=infiniteClosedGraph n α j
  constructor
  · intro t T φ;exact (actual_cubic_mean_primitive_derivative H α T).differentiableAt
  · intro t T φ;exact differentiableAt_const _
  · intro t T φ
    apply (infinite_actual_cubic_mean_slope_derivative H.smooth α T).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact actual_cubic_mean_graph_radial H α X φ
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>actual_cubic_mean_graph_angular h x φ)
  · intro t T φ
    exact (differentiableAt_const (c:=actualCubicMeanSlope h t)).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>actual_cubic_mean_graph_radial H α T x)
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>actual_cubic_mean_graph_angular h t x)

theorem actual_cubic_mean_graph_periodic (h : ℝ→ℝ→ℝ):
    CirclePeriodicGraph (actualCubicMeanGraph h):=fun _ _=>rfl

theorem actual_cubic_mean_slope_uv_bound {h : ℝ→ℝ→ℝ} {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (H : t≤1/2):
    ‖diskCubicMeanSlope h t‖≤2*(B*sqrt (2*B))*t^3 := by
  rw [disk_cubic_mean_slope_on_chart h T,Real.norm_eq_abs]
  have E:0<1-t^2:=Renyi.Disk.gap T.1.le T.2
  have P:sqrt (radialWeight t)=sqrt (1-t^2)/t:=by unfold radialWeight ang;rw [sqrt_div E.le,sqrt_sq T.1.le]
  have G:(1/2:ℝ)≤sqrt (1-t^2):=by
    have A:((1/2:ℝ))^2≤1-t^2:=by nlinarith only [mul_nonneg T.1.le (sub_nonneg.mpr H),H,T.1]
    have L:=sqrt_le_sqrt A
    rwa [sqrt_sq (by norm_num : 0≤(1/2:ℝ))] at L
  have L:0≤t^3*(B*sqrt (2*B)):=mul_nonneg (pow_nonneg T.1.le 3) (mul_nonneg B0 (sqrt_nonneg _))
  calc
    _≤t^2*B*sqrt (2*B)/sqrt (radialWeight t):=(actual_cubic_mean_slope_energy_bound B0 D T).1
    _=t^3*(B*sqrt (2*B))/sqrt (1-t^2):=by rw [P];field_simp [T.1.ne',(sqrt_pos.mpr E).ne'] <;>ring
    _≤t^3*(B*sqrt (2*B))/(1/2):=div_le_div_of_nonneg_left L (by norm_num) G
    _=_:=by ring

theorem actual_cubic_mean_primitive_uv {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,|actualCubicMeanPrimitive (infiniteClosedGraph n α j) t|≤C*t^3 := by
  let h:=infiniteClosedGraph n α j
  let B:=infinitePhysicalEnergySup a b c M
  have B0:0≤B:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let K:=2*(B*sqrt (2*B))
  have K0:0≤K:=by positivity
  have C0:Continuous (actualCubicMeanPrimitive h):=actual_cubic_mean_primitive_continuous H α
  obtain ⟨M0,L⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1) C0.continuousOn
  let C:=max K (8*|M0|)
  have C0:0≤C:=K0.trans (le_max_left _ _)
  refine ⟨C,C0,?_⟩
  intro t T
  by_cases E:t≤1/2
  · have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=K*t^3)
      (f:=diskCubicMeanSlope h) (fun x X=>by
        rw [uIoc_of_le T.1] at X
        have U:x∈Ioo (0:ℝ) 1:=⟨X.1,X.2.trans_lt (E.trans_lt (by norm_num))⟩
        have F:=actual_cubic_mean_slope_uv_bound B0 (fun x X=>actual_infinite_quad_uniform_bound H α X) U (X.2.trans E)
        exact F.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ U.1.le X.2 3) K0))
    rw [sub_zero,abs_of_nonneg T.1,Real.norm_eq_abs] at A
    unfold actualCubicMeanPrimitive infinitePhysicalClamp;rw [min_eq_right T.2,max_eq_right T.1]
    calc
      _≤K*t^3*t:=A
      _≤K*t^3:=by nlinarith only [mul_le_mul_of_nonneg_left T.2 (mul_nonneg K0 (pow_nonneg T.1 3))]
      _≤C*t^3:=mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg T.1 3)
  · have Q:(1/2:ℝ)^3≤t^3:=pow_le_pow_left₀ (by norm_num) (le_of_lt (lt_of_not_ge E)) 3
    have W:=L t T
    rw [Real.norm_eq_abs] at W
    calc
      _≤|M0|:=W.trans (le_abs_self _)
      _≤8*|M0| * t^3:=by nlinarith only [mul_le_mul_of_nonneg_left Q (mul_nonneg (by norm_num : (0:ℝ)≤8) (abs_nonneg M0))]
      _≤C*t^3:=mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg T.1 3)

theorem actual_cubic_mean_graph_physical {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    PhysicalFiniteGraph (actualCubicMeanGraph (infiniteClosedGraph n α j)) := by
  let h:=infiniteClosedGraph n α j
  let g:=actualCubicMeanGraph h
  let B:=infinitePhysicalEnergySup a b c M
  have B0:0≤B:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have R:measuredGraphR g=ᵐ[diskMeasure] fun x=>diskCubicMeanSlope h x.1:=by
    filter_upwards [ae_actual_depth] with x X
    unfold measuredGraphR g
    rw [actual_cubic_mean_graph_radial H α X,disk_cubic_mean_slope_on_chart h X]
  have A:measuredGraphA g=fun _=>0:=funext fun x=>actual_cubic_mean_graph_angular h x.1 x.2
  have M1:AEMeasurable (measuredGraphR g) diskMeasure:=
    ((disk_cubic_mean_slope_measurable H.smooth α).comp measurable_fst).aemeasurable.congr R.symm
  have M2:AEMeasurable (measuredGraphA g) diskMeasure:=by rw [A];exact aemeasurable_const
  have Q:Integrable (fullQuad (measuredGraphR g) (measuredGraphA g)) diskMeasure:=by
    apply (integrable_const (B^3)).mono'
    · have W:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=(by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
      have V:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=(by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
      exact ((((W.mul (M1.pow_const (2:ℕ))).add (V.mul (M2.pow_const (2:ℕ)))).div_const 2)).aestronglyMeasurable
    · filter_upwards [ae_actual_depth,R] with x X E
      have J:0≤fullQuad (measuredGraphR g) (measuredGraphA g) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      have L:radialWeight x.1*(actualCubicMeanSlope h x.1)^2≤2*B^3*x.1^4:=
        (actual_cubic_mean_slope_energy_bound B0 (fun x X=>actual_infinite_quad_uniform_bound H α X) X).2
      have U:x.1^4≤1:=pow_le_one₀ X.1.le X.2.le
      rw [Real.norm_of_nonneg J]
      unfold fullQuad quadratic
      rw [E,disk_cubic_mean_slope_on_chart h X,A]
      simp only [pow_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero]
      nlinarith only [L,mul_le_mul_of_nonneg_left U (pow_nonneg B0 3)]
  exact ⟨actual_cubic_mean_graph_jets H α,(actual_cubic_mean_primitive_continuous H α).measurable.comp measurable_fst,
    M1,M2,Q,by obtain ⟨c,C0,L⟩:=actual_cubic_mean_primitive_uv H α;exact ⟨c,C0,fun t X φ=>L t X⟩⟩

#print axioms actual_cubic_mean_graph_physical
end AdS4CFT3.DiskQES.Angular
