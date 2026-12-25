import AdS4CFT3.VaidyaDiskMovingFamily
import AdS4CFT3.VaidyaDiskThinShell

/-!
# Removing the UV cutoff from the first variation of the moving disk

All derivatives are taken with the physical cutoff still in place.
The geometric perimeter of a fixed rim is independent of amplitude.
The retarded radial integrand is integrable up to z=0 for a bounded
measurable source, so the derivatives converge as the rim approaches
the AdS conformal boundary. This does not silently exchange the UV
limit and the amplitude derivative of a nonlinear entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk

theorem response_integrable {R : ℝ} (P : 0<R) (t : ℝ) {m : ℝ→ℝ} (M : Measurable m)
    {B : ℝ} (H : ∀v∈Icc (t-R) t,|m v|≤B) :
    IntervalIntegrable (fun z=>m (t-z)*weight R z) volume 0 R := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le P.le).mpr
  have C := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) P.le).mp
    (intervalIntegrable_const (c:=B*R^2))
  apply C.mono' (show Measurable (fun z=>m (t-z)*weight R z) by unfold weight; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) R) measurableSet_Ioc] with z Z
  have V : t-z∈Icc (t-R) t := ⟨by linarith [Z.2],by linarith [Z.1]⟩
  simpa only [Real.norm_eq_abs,vacuum_quotient P] using quotient_bound P ⟨Z.1.le,Z.2⟩ (H _ V) 0

theorem radial_cutoff_to_response {R : ℝ} (P : 0<R) (t : ℝ) {m : ℝ→ℝ}
    (I : IntervalIntegrable (fun z=>m (t-z)*weight R z) volume 0 R) :
    Tendsto (fun a=>∫z in R*sin a..R,m (t-z)*weight R z) (𝓝[>] (0:ℝ)) (𝓝 (retardedResponse R t m)) := by
  have J : IntegrableOn (fun z=>m (t-z)*weight R z) (uIcc (0:ℝ) R) := by
    rw [uIcc_of_le P.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le P.le).mp I
  have C := (intervalIntegral.continuousOn_primitive_interval_left J) 0 (left_mem_uIcc (a:=(0:ℝ)) (b:=R))
  have lim : Tendsto (fun a:ℝ=>R*sin a) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [sin_zero,mul_zero] using ((continuous_sin.const_mul R).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply C.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,?_⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pi_pos)] with a (A : a∈Ioi (0:ℝ)) (B : a∈Iio π)
  rw [uIcc_of_le P.le]; exact ⟨mul_nonneg P.le (sin_pos_of_pos_of_lt_pi A B).le,by simpa using mul_le_mul_of_nonneg_left (sin_le_one a) P.le⟩

/-- Regularity conditions for one physical cut. Each item either
describes the actual embedding, or is an analytic domination condition;
none assumes an HRT derivative, extremal-area value, or shell solution. -/
structure RegularCut (F : PolarFamily) (R t a : ℝ) (M : ℝ→ℝ) where
  jets : FamilyJets F a
  vacuum : F.Vacuum R t
  fixed : F.FixedRim a
  shape_int : IntervalIntegrable (jets.shape R) volume a (π/2)
  field_int : IntervalIntegrable (fieldRate R t M) volume a (π/2)
  continuity : ∀ᵐ s ∂volume.restrict (Ioc a (π/2)),ContinuousAt (fun η=>M (F.T η s-F.z η s)) 0
  neighborhood : Set ℝ
  nbhd : neighborhood∈𝓝 (0:ℝ)
  bound : ℝ→ℝ
  measurable : ∀ᶠ η in 𝓝 (0:ℝ),AEStronglyMeasurable (F.density M η) (volume.restrict (Ioc a (π/2)))
  base : IntegrableOn (F.density M 0) (Ioc a (π/2))
  lipschitz : ∀ᵐ s ∂volume.restrict (Ioc a (π/2)),LipschitzOnWith (Real.nnabs (bound s)) (fun η=>F.density M η s) neighborhood
  integrable : IntegrableOn bound (Ioc a (π/2))

theorem physical_derivatives_converge {R : ℝ} (P : 0<R) (t : ℝ) (M : ℝ→ℝ)
    (I : IntervalIntegrable (fun z=>M (t-z)*weight R z) volume 0 R)
    (F : ℝ→PolarFamily) (C : ∀ᶠ a in 𝓝[>] (0:ℝ),Nonempty (RegularCut (F a) R t a M)) :
    Tendsto (fun a=>deriv ((F a).area M a) 0) (𝓝[>] (0:ℝ)) (𝓝 (retardedResponse R t M)) := by
  apply (radial_cutoff_to_response P t I).congr'
  filter_upwards [C,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<π/2 by linarith only [pi_pos]))] with a ⟨D⟩ (a0 : a∈Ioi (0:ℝ)) (a1 : a∈Iio (π/2))
  exact (regulated_moving_area_response P ⟨a0,(show a<π/2 from a1).le⟩ D.vacuum D.jets D.fixed M D.shape_int D.field_int
    D.continuity D.nbhd D.measurable D.base D.lipschitz D.integrable).deriv.symm

theorem moving_thin_shell_profile {R : ℝ} (P : 0<R) (t : ℝ) (F : ℝ→PolarFamily)
    (C : ∀ᶠ a in 𝓝[>] (0:ℝ),Nonempty (RegularCut (F a) R t a shell)) :
    Tendsto (fun a=>deriv ((F a).area shell a) 0) (𝓝[>] (0:ℝ)) (𝓝 (primitiveWeight R (depth R t))) := by
  rw [←retarded_shell_exact P t]
  exact physical_derivatives_converge P t shell (response_integrable P t measurable_shell (fun v _=>shell_unit_bound v)) F C

#print axioms physical_derivatives_converge
#print axioms moving_thin_shell_profile
end AdS4CFT3.VaidyaDisk
