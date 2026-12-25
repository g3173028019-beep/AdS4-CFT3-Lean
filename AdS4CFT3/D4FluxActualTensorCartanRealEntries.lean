import AdS4CFT3.D4FluxActualTensorCartanBilinearRotation

/-! # The actual Cartesian plane matrix is real and unitary

The true two-plane matrix has real sine/cosine entries in
the selected real basis and identity elsewhere. Combining
actual column bilinear orthogonality, already proved from
the genuine dual null metric, with reality gives the
original Cartesian Hermitian column Gram identity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanRealEntries
open D4FluxActualTensorCartanPlaneAction (planeEntry)
open D4FluxActualTensorCartanBilinearRotation (actual_plane_column_orthogonal)
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn own_even_cov own_odd_cov other_even_cov other_odd_cov)
open D4FluxActualNullCoframeTransform (Coframe realCov evenAxis oddAxis plane positive axis_cases)
open D4FluxActualTensorNullCoordinates (realCov_eval)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem realCov_star (i j:Axis):star (realCov i j)=realCov i j:=by
  rw [realCov_eval]
  split <;>simp

theorem plane_entry_real (a:Fin 4) (t:ℝ) (i j:Axis):star (planeEntry a t i j)=planeEntry a t i j:=by
  unfold planeEntry
  have J:=axis_cases j
  by_cases P:positive j
  · rw [if_pos P] at J
    rw [←J]
    by_cases D:plane j=a
    · rw [D,own_even_cov]
      simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,realCov_star]
      simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.star_def,Complex.conj_ofReal]
    · rw [other_even_cov a (plane j) t D,realCov_star]
  · rw [if_neg P] at J
    rw [←J]
    by_cases D:plane j=a
    · rw [D,own_odd_cov]
      simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,realCov_star]
      simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.star_def,Complex.conj_ofReal]
    · rw [other_odd_cov a (plane j) t D,realCov_star]

theorem actual_plane_hermitian_column (a:Fin 4) (t:ℝ) (i j:Axis):
    (∑r:Axis,star (planeEntry a t r i)*planeEntry a t r j)=if i=j then 1 else 0:=by
  simp only [plane_entry_real,actual_plane_column_orthogonal]

end D4FluxActualTensorCartanRealEntries
#print axioms AdS4CFT3.D4FluxActualTensorCartanRealEntries.actual_plane_hermitian_column
