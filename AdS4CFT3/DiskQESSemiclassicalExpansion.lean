import AdS4CFT3.DiskQESShapeMinimum

/-!
# From the exact regulated graph area to the semiclassical QES expansion

For finite Jacobi energy the exact counterterm-cancelled area of a
normal graph has the asserted second variation *after integration*.
The rationalized density is dominated uniformly by the integrable
Jacobi density, even at the conformal boundary and the symmetry
axis. An independent first shape derivative of the bulk entropy is
then the sole matter premise in the generalized-entropy expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def relArea (g q : ℝ→ℝ) (η : ℝ) := ∫t in (0:ℝ)..1,subDensity t (η*g t) (η*q t)
def damped (η t u : ℝ) := 2*u/(1+sqrt (1+2*η^2*t^2*u))
def relGeneralized (bulk : ℝ→ℝ) (g q : ℝ→ℝ) (eps : ℝ) := relArea g q eps/eps+(bulk eps-bulk 0)

theorem jacobi_polar {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ) : K t p q=2*t^2*quadratic t p q := by
  unfold K quadratic radialWeight angularWeight
  field_simp [T.1.ne',(ang_pos T).ne'] <;> ring

theorem area_damped {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (η p q : ℝ) :
    subDensity t (η*p) (η*q)=η^2*damped η t (quadratic t p q) := by
  have H : K t (η*p) (η*q)=η^2*K t p q := by unfold K <;> ring
  have S : gramRoot t (η*p) (η*q)=sqrt (1+2*η^2*t^2*quadratic t p q) := by
    unfold gramRoot; rw [H,jacobi_polar T]; congr 1 <;> ring
  rw [exact_second_difference T p q η,S,jacobi_polar T]; unfold damped
  have D : (1+sqrt (1+2*η^2*t^2*quadratic t p q))≠0 := by positivity
  field_simp [D,T.1.ne'] <;> ring

theorem damping_bounds {u : ℝ} (U : 0≤u) (η t : ℝ) : 0≤damped η t u ∧ damped η t u≤u := by
  have s : 1≤sqrt (1+2*η^2*t^2*u) := by
    have H : 0≤2*η^2*t^2*u := by positivity
    calc (1:ℝ)=sqrt (1:ℝ) := sqrt_one.symm
         _≤sqrt (1+2*η^2*t^2*u) := sqrt_le_sqrt (by linarith only [H])
  unfold damped
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0<1+sqrt (1+2*η^2*t^2*u))).mpr
    nlinarith only [mul_nonneg U (sub_nonneg.mpr s)]

theorem damped_cont (η : ℝ) : Continuous (fun x:ℝ×ℝ=>damped η x.1 x.2) := by
  unfold damped; fun_prop (disch:=first | positivity | intro x; positivity)

theorem area_integrated_Hessian {g q : ℝ→ℝ}
    (I : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1) :
    Tendsto (fun η:ℝ=>relArea g q η/η^2) (𝓝[≠] (0:ℝ)) (𝓝 (jacobiArea g q)) := by
  let Q:=fun t=>quadratic t (g t) (q t)
  have H : Tendsto (fun η:ℝ=>∫t in (0:ℝ)..1,damped η t (Q t)) (𝓝 (0:ℝ)) (𝓝 (jacobiArea g q)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=fun η t=>damped η t (Q t)) Q
    · apply Eventually.of_forall; intro η
      have M : AEMeasurable Q (volume.restrict (uIoc (0:ℝ) 1)) := (intervalIntegrable_iff.mp I).aestronglyMeasurable.aemeasurable
      exact ((damped_cont η).measurable.comp_aemeasurable (aemeasurable_id.prodMk M)).aestronglyMeasurable
    · apply Eventually.of_forall; intro η; apply ae_of_all; intro t T
      rw [uIoc_of_le zero_le_one] at T
      obtain ⟨N,B⟩:=damping_bounds (quadratic_nonneg (Ioc_subset_Icc_self T) (g t) (q t)) η t
      rw [Real.norm_eq_abs,abs_of_nonneg N]; exact B
    · exact I
    · apply ae_of_all; intro t _
      have C : Continuous (fun η:ℝ=>damped η t (Q t)) := by unfold damped; fun_prop (disch:=first | positivity | intro x; positivity)
      change Tendsto _ _ (𝓝 (Q t))
      have F : damped 0 t (Q t)=Q t := by unfold damped; norm_num <;> ring
      have M0 : Tendsto (fun η=>damped η t (Q t)) (𝓝 (0:ℝ)) (𝓝 (damped 0 t (Q t))) := C.continuousAt.tendsto
      rw [F] at M0; exact M0
  apply (H.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with η O
  have nz : η≠0 := by simpa using O
  have E : relArea g q η=η^2*(∫t in (0:ℝ)..1,damped η t (Q t)) := by
    unfold relArea; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro t T
    rw [uIoo_of_le zero_le_one] at T; exact area_damped T _ _ _
  rw [E]; field_simp [nz]

/-- The matter hypothesis is a genuine bulk-entropy derivative along the
chosen physical shape path. Its value is not computed from area data. -/
theorem generalized_expansion {j h g q bulk : ℝ→ℝ} (H : FixedRay h g q)
    (matter : HasDerivAt bulk (∫t in (0:ℝ)..1,j t*h t) 0) :
    Tendsto (fun eps=>relGeneralized bulk g q eps/eps) (𝓝[≠] (0:ℝ)) (𝓝 (shapeScore j h g q)) := by
  have M : Tendsto (fun eps:ℝ=>(bulk eps-bulk 0)/eps) (𝓝[≠] (0:ℝ)) (𝓝 (∫t in (0:ℝ)..1,j t*h t)) := by
    apply matter.tendsto_slope.congr; intro x; rw [_root_.slope_def_field,sub_zero]
  have S:=(area_integrated_Hessian H.finite).add M
  apply S.congr'; filter_upwards [self_mem_nhdsWithin] with eps O
  have Z : eps≠0 := by simpa using O
  unfold relGeneralized; field_simp [Z] <;> ring

theorem vacuum_loop_order {j : ℝ→ℝ} (J : Continuous j) {bulk : ℝ→ℝ}
    (matter : HasDerivAt bulk (∫t in (0:ℝ)..1,j t*displacement j t) 0) :
    Tendsto (fun eps=>relGeneralized bulk (slope j) (fun _=>0) eps/eps) (𝓝[>] (0:ℝ)) (𝓝 (baseScore j)) :=
  (generalized_expansion (minimizing_ray J) matter).mono_left (nhdsGT_le_nhdsNE 0)

#print axioms area_integrated_Hessian
#print axioms generalized_expansion
end AdS4CFT3.DiskQES
