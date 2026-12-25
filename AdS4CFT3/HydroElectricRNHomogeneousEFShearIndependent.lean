import AdS4CFT3.HydroElectricRNHomogeneousEFShearKinematics
/-!
# Actual homogeneous tensor source and true independent equation

The nonzero-frequency inverse Darboux map is an actual field
construction, not solely a formal radial identity. The
arbitrary UV tensor source fixes the original master source
m(0)=s H₀. Its true first/second derivatives satisfy the
original directly contracted EF traceless Einstein equation,
and the actual tensor Maxwell disturbance is identically zero.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous

lemma tensor_uv {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (s0:s≠0) (R:ℂ) (Y0:Y 0=s*R):
    tensorH a s Y D 0=R:=by
  unfold tensorH
  simp [f,Y0]
  field_simp [s0]

lemma tensor_residual_zz {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (apos:0<a) (hot:a<3) (s0:s≠0) (A:RegularEF a 0 (c0 a) s Y D)
    {u:ℝ} (U:u∈Ioo 0 1):
    residual (homogeneousBackground a u) s (tensorField a s Y D u)
      (tensorSlope Y D u) (tensorSecond a s Y D u) 2 2=0:=by
  rw [residual_zz _ _ _ _ _ (ofReal_ne_zero.mpr apos.ne')
    (ofReal_ne_zero.mpr U.1.ne') (homogeneous_background_RN a u)]
  have W:=actual_tensor_wave apos.le hot s0 A U
  unfold shearWave tensorField tensorSlope tensorSecond
  rw [homogeneous_background_fp]
  change -( (f a u:ℂ)*tensorHdd a s Y D u+
    ((fp a u:ℂ)-2*s-2*(f a u:ℂ)/(u:ℂ))*tensorHd Y D u+
      2*s/(u:ℂ)*tensorH a s Y D u)/2=0
  rw [W,neg_zero,zero_div]

lemma tensor_maxwell_zero {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (u:ℝ) (i j:Fin 4):
    densityPert a (f a u:ℂ) s (tensorField a s Y D u) (tensorSlope Y D u) i j=0:=by
  rw [density_components]
  simp only [tensorField,tensorSlope,mul_zero,neg_zero,sub_zero,add_zero]
  fin_cases i <;>fin_cases j <;>simp [efDensityMatrix]

theorem actual_homogeneous_tensor_independent {a:ℝ} {s:ℂ}
    (apos:0<a) (hot:a<3) (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃Y D:ℝ→ℂ,RegularEF a 0 (c0 a) s Y D∧tensorH a s Y D 0=R∧
      (∀u∈Ioo (0:ℝ) 1,
        HasDerivAt (tensorH a s Y D) (tensorHd Y D u) u∧
        HasDerivAt (tensorHd Y D) (tensorHdd a s Y D u) u∧
        residual (homogeneousBackground a u) s (tensorField a s Y D u)
          (tensorSlope Y D u) (tensorSecond a s Y D u) 2 2=0)∧
      (∀u,∀i j:Fin 4,densityPert a (f a u:ℂ) s
        (tensorField a s Y D u) (tensorSlope Y D u) i j=0):=by
  obtain ⟨Y,D,A,Y0,_⟩:=HomogeneousShear.actual_homogeneous_shear_master apos.le hot S s0 (s*R)
  refine ⟨Y,D,A,tensor_uv s0 R Y0,?_,?_⟩
  · intro u U
    exact ⟨tensorH_deriv s0 A U,tensorHd_deriv apos.le hot A U,
      tensor_residual_zz apos hot s0 A U⟩
  · intro u i j;exact tensor_maxwell_zero u i j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
