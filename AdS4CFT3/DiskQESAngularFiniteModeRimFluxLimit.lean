import AdS4CFT3.DiskQESAngularFiniteModeRimHardySharp
import Mathlib.Analysis.Calculus.LHopital

/-!
# Actual finite-energy mode flux and normalizable rim coefficient

For a true Jacobi response with zero rim height, the
normalizable t³ coefficient follows from the genuine
limit of its radial current p u′. An integrable actual
derivative of the shifted current guarantees a finite
physical rim limit by the ordinary compact fundamental
theorem and continuous endpoint primitive. The conversion
from flux limit to height coefficient is the actual
l'Hôpital theorem, with exact factor 1/3. The source
moment A is assumed to vanish at the rim, as already
proved for the actual leading cubic current.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_integrable_current_rim_limit {F G : ℝ→ℝ} {b : ℝ}
    (B : 0<b) (D : ∀t∈Ioo (0:ℝ) b,HasDerivAt F (G t) t)
    (I : IntervalIntegrable G volume 0 b) :
    ∃ℓ:ℝ,Tendsto F (𝓝[>] (0:ℝ)) (𝓝 ℓ) := by
  let c:=b/2
  have C:0<c:=by dsimp [c];linarith only [B]
  have CB:c<b:=by dsimp [c];linarith only [B]
  have J:IntervalIntegrable G volume 0 c:=I.mono_set (by rw [uIcc_of_le C.le,uIcc_of_le B.le];exact Icc_subset_Icc_right CB.le)
  let h:=fun t=>∫x in (0:ℝ)..t,G x
  have HC:ContinuousOn h (Icc (0:ℝ) c):=by
    simpa only [uIcc_of_le C.le] using intervalIntegral.continuousOn_primitive_interval' J
      (a:=(0:ℝ)) left_mem_uIcc
  have T:Tendsto h (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have A:Tendsto h (𝓝[Icc (0:ℝ) c] 0) (𝓝 (h 0)):=HC 0 ⟨le_rfl,C.le⟩
    have B0:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) c] 0:=by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT C) Ioo_subset_Icc_self))
    simpa only [h,intervalIntegral.integral_same] using A.mono_left B0
  refine ⟨F c-h c,?_⟩
  have E:∀t∈Ioo (0:ℝ) c,F t=F c-h c+h t:=by
    intro t T0
    have A0:∀x∈uIcc t c,x∈Ioo (0:ℝ) b:=by
      rw [uIcc_of_le T0.2.le]
      exact fun x X=>⟨T0.1.trans_le X.1,X.2.trans_lt CB⟩
    have K:IntervalIntegrable G volume t c:=I.mono_set (by
      rw [uIcc_of_le T0.2.le,uIcc_of_le B.le]
      exact Icc_subset_Icc T0.1.le CB.le)
    have L:(∫x in t..c,G x)=F c-F t:=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X=>D x (A0 x X)) K
    have K0:IntervalIntegrable G volume 0 t:=J.mono_set (by rw [uIcc_of_le T0.1.le,uIcc_of_le C.le];exact Icc_subset_Icc_right T0.2.le)
    have M:=intervalIntegral.integral_add_adjacent_intervals K0 K
    change h t+(∫x in t..c,G x)=h c at M
    linarith only [L,M]
  have L0:=T.const_add (F c-h c)
  rw [add_zero] at L0
  apply L0.congr'
  filter_upwards [Ioo_mem_nhdsGT C] with t T0
  exact (E t T0).symm

theorem actual_flux_normalizable_height_coefficient {u : ℝ→ℝ} (U : radialC2 u)
    (H : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0)) {ℓ : ℝ}
    (F : Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ)):
    Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) := by
  have G:Continuous (fun t:ℝ=>ang t):=by unfold ang;fun_prop
  have G0:Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1):=by
    change Tendsto (fun t:ℝ=>1-t^2) (𝓝[>] (0:ℝ)) (𝓝 1)
    simpa [ang] using G.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have Z:Tendsto (fun t=>deriv u t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=by
    have L:=F.div G0 (by norm_num)
    rw [div_one] at L
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change radialWeight t*deriv u t/ang t=deriv u t/t^2
    unfold radialWeight
    field_simp [T.1.ne',(ang_pos T).ne'] <;>ring
  refine ⟨Z,?_⟩
  have V:Tendsto (fun t=>deriv u t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)):=by
    apply (Z.div_const 3).congr
    intro t;ring
  have K:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have K0:=K.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at K0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>(U t T).1.hasDerivAt) _ _ H K0 V
  · intro t T
    convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

#print axioms actual_integrable_current_rim_limit
#print axioms actual_flux_normalizable_height_coefficient
end AdS4CFT3.DiskQES.Angular
