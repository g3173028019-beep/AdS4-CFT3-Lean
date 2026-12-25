import AdS4CFT3.HydroElectricRNShearContourViscosity
import Mathlib.Analysis.Calculus.DSlope
/-!
# Removing the apparent Euclidean pole in the physical finite-k shear contour

The subtraction point k is inside the causal analytic domain. Dividing
the difference of the physical viscosity amplitudes by s−k therefore
has a unique analytic value at k, not a pole or a free finite contact.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Planar.Hydro.Spectral

def finiteKernel {a:ℝ} (hot:a<3) (k:ℝ) (s:ℂ):ℂ:=
  -(k:ℂ)^2*dslope (viscosityAmplitude hot) (k:ℂ) s/((k:ℂ)+s)

theorem finite_geometry {a k:ℝ} (hot:a<3) (kp:0<k):
    ContinuousOn (finiteKernel hot k) Quarter.half ∧ DifferentiableOn ℂ (finiteKernel hot k) Quarter.inside:=by
  have A:=amplitude_analytic hot (s:=(k:ℂ)) kp
  have setmem:Quarter.half∈𝓝 (k:ℂ):=(Complex.continuous_re.tendsto (k:ℂ)).eventually_const_le kp
  refine ⟨(continuousOn_const.mul ((continuousOn_dslope setmem).mpr ⟨amplitude_continuous hot,A.differentiableAt⟩)).div
    (continuousOn_const.add continuousOn_id) (fun z p=>(right_distance p kp).2),?_⟩
  intro s hs
  have D:AnalyticAt ℂ (dslope (viscosityAmplitude hot) (k:ℂ)) s:=analyticAt_dslope.mpr (amplitude_analytic hot hs)
  exact ((analyticAt_const.mul D).div (analyticAt_const.add analyticAt_id) (right_distance (le_of_lt hs) kp).2).differentiableAt.differentiableWithinAt

theorem finite_quotient {a k:ℝ} (hot:a<3) {s:ℂ} (sk:s≠(k:ℂ)):
    finiteKernel hot k s=(k:ℂ)^2*(viscosityAmplitude hot s-viscosityAmplitude hot (k:ℂ))/((k:ℂ)^2-s^2):=by
  unfold finiteKernel;rw [dslope_of_ne _ sk,slope_def_field,
    show (k:ℂ)^2-s^2= -((s-(k:ℂ))*((k:ℂ)+s)) by ring];simp [div_eq_mul_inv,mul_inv_rev];ring

theorem real_off_anchor {a k x:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (xp:0≤x) (n:x≠k):
    (finiteKernel hot k (x:ℂ)).im=0:=by
  rw [finite_quotient hot (by exact_mod_cast n)]
  simp [Complex.div_im,Complex.mul_im,amplitude_real an hot xp,amplitude_real an hot kp.le,←Complex.ofReal_pow,←Complex.ofReal_sub]

theorem real_anchor {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    ∀x:ℝ,0≤x→(finiteKernel hot k (x:ℂ)).im=0:=by
  intro x xp;by_cases e:x=k
  · subst x
    have c:ContinuousWithinAt (fun t:ℝ=>finiteKernel hot k (t:ℂ)) (Ioi k) k:=
      ((finite_geometry hot kp).1 (k:ℂ) kp.le).comp (Complex.continuous_ofReal.continuousAt.continuousWithinAt)
        (fun t ht=>by change 0≤t;exact kp.le.trans (le_of_lt ht))
    have h:=Complex.continuous_im.continuousAt.tendsto.comp c
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr';filter_upwards [self_mem_nhdsWithin] with t ht using
      (real_off_anchor an hot kp (kp.le.trans (le_of_lt ht)) (ne_of_gt ht)).symm
  · exact real_off_anchor an hot kp xp e

theorem finite_tail {a k:ℝ} (an:0≤a) (hot:a<3) (kp:0<k):
    ∃C≥0,∃B,Rectangle.QuadraticTail (finiteKernel hot k) C B:=by
  obtain ⟨C,cn,B,bp,H⟩:=Darboux.uniform_contact_decay an hot
  let A:=‖(uvCoefficient a:ℂ)‖
  let V:=‖viscosityAmplitude hot (k:ℂ)‖
  let M:=C+A+V
  have mn:0≤M:=add_nonneg (add_nonneg cn (norm_nonneg _)) (norm_nonneg _)
  refine ⟨2*k^2*M,by positivity,max B (2*k),?_⟩;intro s hs large
  have big:B≤‖s‖:=(le_max_left ..).trans large
  have ns:0<‖s‖:=zero_lt_one.trans_le (bp.trans big)
  have ka:‖(k:ℂ)‖=k:=by simp [abs_of_pos kp]
  have twice:2*k≤‖s‖:=(le_max_right ..).trans large
  have sk:s≠(k:ℂ):=by intro z;rw [z,ka] at twice;linarith
  have small:‖s‖/2≤‖s-(k:ℂ)‖:=by have h:=norm_sub_norm_le s (k:ℂ);rw [ka] at h;linarith
  have d:=mul_le_mul small (right_distance hs kp).1 ns.le (norm_nonneg _)
  have upper:‖vacuumSubtracted hot s‖≤C+A:=by
    calc ‖vacuumSubtracted hot s‖≤‖(uvCoefficient a:ℂ)-vacuumSubtracted hot s‖+‖(uvCoefficient a:ℂ)‖:=by
            simpa only [sub_add_cancel] using norm_add_le (vacuumSubtracted hot s-(uvCoefficient a:ℂ)) (uvCoefficient a:ℂ) |>.trans_eq (by rw [norm_sub_rev])
         _≤C+A:=add_le_add ((H s hs big).trans (div_le_self cn (bp.trans big))) le_rfl
  have n:‖viscosityAmplitude hot s-viscosityAmplitude hot (k:ℂ)‖≤M:=by
    apply (norm_sub_le ..).trans;apply add_le_add _ le_rfl
    rw [viscosityAmplitude,if_neg (norm_pos_iff.mp ns),norm_div];exact (div_le_self (norm_nonneg _) (bp.trans big)).trans upper
  have dd:0<‖s-(k:ℂ)‖*‖(k:ℂ)+s‖:=(mul_pos (half_pos ns) ns).trans_le d
  rw [finite_quotient hot sk,show (k:ℂ)^2-s^2= -((s-(k:ℂ))*((k:ℂ)+s)) by ring,
    norm_div,norm_mul,norm_pow,ka,norm_neg,norm_mul]
  calc _≤k^2*M/(‖s-(k:ℂ)‖*‖(k:ℂ)+s‖):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n (sq_nonneg k)) dd.le
       _≤k^2*M/((‖s‖/2)*‖s‖):=div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) mn) (mul_pos (half_pos ns) ns) d
       _=_:=by ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
