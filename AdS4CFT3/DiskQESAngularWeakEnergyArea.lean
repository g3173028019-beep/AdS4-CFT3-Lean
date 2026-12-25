import AdS4CFT3.DiskQESAngularInfiniteWeakHeightCorrection

/-!
# Actual finite-area defect on the completed physical gradient space

The exact geometric area defect is a function of the two
true weighted graph derivatives. Its rationalized density
extends to the complete gradient Hilbert space using the
actual L² representatives. The density is bounded by the
quadratic density and is 1-Lipschitz as a function of that
nonnegative density. Thus the extension is integrable and
agrees with the original actual physical area of every
smooth physical graph. It is not a proof of pointwise
physical-z cutoff control for a merely weak height.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def weakJacobiDensity (v : DiskEnergyHilbert) (x : ℝ×ℝ) := ((v 0 x)^2+(v 1 x)^2)/2

def weakPhysicalAreaDensity (v : DiskEnergyHilbert) (x : ℝ×ℝ) :=damped 1 x.1 (weakJacobiDensity v x)

def weakPhysicalAreaDefect (v : DiskEnergyHilbert) :=∫x,weakPhysicalAreaDensity v x ∂diskMeasure

theorem weak_jacobi_density_nonneg (v : DiskEnergyHilbert) (x : ℝ×ℝ):0≤weakJacobiDensity v x:=by
  unfold weakJacobiDensity;positivity

theorem weak_jacobi_density_integrable (v : DiskEnergyHilbert):Integrable (weakJacobiDensity v) diskMeasure :=
  (((Lp.memLp (v 0)).integrable_sq).add ((Lp.memLp (v 1)).integrable_sq)).div_const 2

theorem weak_physical_area_integrable (v : DiskEnergyHilbert):Integrable (weakPhysicalAreaDensity v) diskMeasure := by
  have I:=weak_jacobi_density_integrable v
  apply I.mono'
  · exact ((damped_cont 1).measurable.comp_aemeasurable (measurable_fst.aemeasurable.prodMk I.aemeasurable)).aestronglyMeasurable
  · exact ae_of_all _ fun x=>by
      obtain ⟨A,B⟩:=damping_bounds (weak_jacobi_density_nonneg v x) 1 x.1
      unfold weakPhysicalAreaDensity;rw [Real.norm_of_nonneg A];exact B

theorem physical_weak_jacobi_density_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    weakJacobiDensity (diskEnergyVector H)=ᵐ[diskMeasure] fullQuad (measuredGraphR h) (measuredGraphA h) := by
  have R:((diskEnergyVector H) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have A:((diskEnergyVector H) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  filter_upwards [R,A,ae_actual_depth] with x R0 A0 X
  have P:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold weakJacobiDensity
  rw [R0,A0]
  unfold physicalWeightedR physicalWeightedA fullQuad quadratic
  rw [mul_pow,mul_pow,sq_sqrt P,sq_sqrt W]

theorem weak_physical_area_agrees_actual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    weakPhysicalAreaDefect (diskEnergyVector H)=fullAreaDefect (measuredGraphR h) (measuredGraphA h) 1 := by
  unfold weakPhysicalAreaDefect fullAreaDefect
  apply integral_congr_ae
  filter_upwards [physical_weak_jacobi_density_exact H,ae_actual_depth] with x E X
  unfold weakPhysicalAreaDensity;rw [E]
  have A:=area_damped X 1 (measuredGraphR h x) (measuredGraphA h x)
  simpa only [one_pow,one_mul,fullQuad] using A.symm

theorem physical_damped_one_rationalized {t u : ℝ} (T : 0<t) (U : 0≤u):
    damped 1 t u=(sqrt (1+2*t^2*u)-1)/t^2 := by
  let w:=sqrt (1+2*t^2*u)
  have S:0≤1+2*t^2*u:=by positivity
  have A:w^2=1+2*t^2*u:=sq_sqrt S
  have N:1+w≠0:=by dsimp [w];positivity
  have E:damped 1 t u=2*u/(1+w):=by unfold damped w;simp only [one_pow,mul_one]
  rw [E]
  change 2*u/(1+w)=(w-1)/t^2
  field_simp [N,T.ne']
  nlinarith only [A]

theorem physical_damped_one_lipschitz {t u v : ℝ} (T : 0<t) (U : 0≤u) (V : 0≤v):
    |damped 1 t u-damped 1 t v|≤|u-v| := by
  let A:=sqrt (1+2*t^2*u)
  let B:=sqrt (1+2*t^2*v)
  have A1:1≤A:=by
    unfold A
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (show 0≤2*t^2*u by positivity))
  have B1:1≤B:=by
    unfold B
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (show 0≤2*t^2*v by positivity))
  have A2:A^2=1+2*t^2*u:=sq_sqrt (by positivity)
  have B2:B^2=1+2*t^2*v:=sq_sqrt (by positivity)
  have S:0<A+B:=by linarith only [A1,B1]
  have E:A-B=(2*t^2*(u-v))/(A+B):=by
    apply (eq_div_iff S.ne').mpr
    nlinarith only [A2,B2]
  have F:damped 1 t u-damped 1 t v=2*(u-v)/(A+B):=by
    rw [physical_damped_one_rationalized T U,physical_damped_one_rationalized T V]
    change (A-1)/t^2-(B-1)/t^2=_
    rw [show (A-1)/t^2-(B-1)/t^2=(A-B)/t^2 by ring,E]
    field_simp [T.ne',S.ne']
  rw [F,abs_div,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_of_pos S]
  exact (div_le_iff₀ S).mpr (by nlinarith only [mul_nonneg (show 0≤A+B-2 by linarith only [A1,B1]) (abs_nonneg (u-v))])

theorem weak_physical_area_density_lipschitz (u v : DiskEnergyHilbert):
    ∀ᵐx ∂diskMeasure,|weakPhysicalAreaDensity u x-weakPhysicalAreaDensity v x|≤|weakJacobiDensity u x-weakJacobiDensity v x| := by
  filter_upwards [ae_actual_depth] with x X
  exact physical_damped_one_lipschitz X.1 (weak_jacobi_density_nonneg u x) (weak_jacobi_density_nonneg v x)

#print axioms weak_physical_area_agrees_actual
#print axioms weak_physical_area_density_lipschitz
end AdS4CFT3.DiskQES.Angular
