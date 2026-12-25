import AdS4CFT3.HydroElectricRNHomogeneousEFComplete
import AdS4CFT3.HydroElectricRNHomogeneousEFShearKinematics
/-! Whole homogeneous tensor coordinate residual after reflections. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

theorem actual_tensor_Einstein_all {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (apos:0<a) (hot:a<3) (s0:s≠0) (A:RegularEF a 0 (c0 a) s Y D)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    residual (homogeneousBackground a u) s (tensorField a s Y D u)
      (tensorSlope Y D u) (tensorSecond a s Y D u) i j=0:=by
  let b:=homogeneousBackground a u
  let e:=tensorField a s Y D u
  let d:=tensorSlope Y D u
  let dd:=tensorSecond a s Y D u
  have a0:b.a≠0:=ofReal_ne_zero.mpr apos.ne'
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have R:residual b s e d dd 1 2=0:=by
    rw [residual_uz b s e d dd a0 x0]
    simp [radialVector,d,dd,tensorSlope,tensorSecond]
  have W:residual b s e d dd 0 2=0:=by
    rw [residual_vz b s e d dd a0 x0 (homogeneous_background_RN a u)]
    simp [radialVector,e,d,dd,tensorField,tensorSlope,tensorSecond]
  have T:residual b s e d dd 2 2=0:=by
    rw [residual_zz b s e d dd a0 x0 (homogeneous_background_RN a u)]
    have Q:shearWave b s e d dd=0:=by
      unfold shearWave e d dd tensorField tensorSlope tensorSecond
      rw [show b.fp=(fp a u:ℂ) from homogeneous_background_fp a u]
      exact actual_tensor_wave apos.le hot s0 A U
    rw [Q,neg_zero,zero_div]
  have YY:residual b s e d dd 3 3=0:=by rw [residual_yy_reflect b s e d dd a0 x0,T,neg_zero]
  obtain ⟨F₁,F₂⟩:=residual_vector_reflect b s e d dd a0 x0
  have rev₁:=F₁.trans W
  have rev₂:=F₂.trans R
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩:=residual_other b s e d dd a0 x0
  change residual b s e d dd i j=0
  fin_cases i <;> fin_cases j <;>assumption

theorem actual_homogeneous_tensor {a:ℝ} {s:ℂ} (apos:0<a) (hot:a<3)
    (S:0≤s.re) (s0:s≠0) (H0:ℂ):
    ∃Y D:ℝ→ℂ,
      RegularEF a 0 (c0 a) s Y D∧tensorH a s Y D 0=H0∧
      (∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
        HasDerivAt (fun x=>metric (tensorField a s Y D x) i j)
          (metric (tensorSlope Y D u) i j) u∧
        HasDerivAt (fun x=>metric (tensorSlope Y D x) i j)
          (metric (tensorSecond a s Y D u) i j) u∧
        residual (homogeneousBackground a u) s (tensorField a s Y D u)
          (tensorSlope Y D u) (tensorSecond a s Y D u) i j=0):=by
  obtain ⟨Y,D,A,src,_⟩:=HomogeneousShear.actual_homogeneous_shear_master apos.le hot S s0 (s*H0)
  refine ⟨Y,D,A,?_,?_⟩
  · unfold tensorH
    rw [src]
    simp [f,s0]
  · intro u U i j
    exact ⟨tensor_metricD s0 A U i j,tensor_metricDD apos.le hot A U i j,
      actual_tensor_Einstein_all apos hot s0 A U i j⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
