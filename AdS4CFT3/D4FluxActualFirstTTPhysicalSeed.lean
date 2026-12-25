import AdS4CFT3.D4FluxActualTensorNullHighestMode
import AdS4CFT3.D4FluxActualTensorFreundRubinMass

/-! # Concrete first physical internal TT scalar mode on the actual sphere

The explicit null-covector tensor square is genuinely
homogeneous degree two and TT. At the third coordinate pole
its first diagonal component is exactly one, certifying
that restriction does not erase it. Apply the checked
local TT Freund–Rubin residual to this actual nonzero mode.
The mode has m²L²=4 and standard Δ=4, without using the
SO(8) rank-two representation character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFirstTTPhysicalSeed
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorNullHighestMode (wave actual_mode A linear u v pole)
open D4FluxActualTensorIntrinsicConnection (ev)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere axis complexify)
open D4FluxActualTensorFreundRubinMass (residual physical_mode massSq delta)
open MvPolynomial

theorem sphere_pole:complexify (axis 2).1=pole:=by
  funext a
  by_cases H:a=2 <;>simp [complexify,axis,pole,H]
theorem first_value:ev (axis 2) (wave (0,0))=1:=by
  rw [ev,sphere_pole]
  simp [wave,A,linear,pole,u,v,Fin.sum_univ_succ,Fin.ofNat]
theorem nonzero_spherical:∃x:Sphere,∃ij:Axis×Axis,ev x (wave ij)≠0:=
  ⟨axis 2,(0,0),by rw [first_value];norm_num⟩
theorem actual_first_KG (L:ℝ) (hL:0 < L) (phi boxphi:ℂ):
    (∀x:Sphere,∀ij:Axis×Axis,residual wave (2*L) phi boxphi x ij=0)↔
      boxphi=(4/(L:ℂ)^2)*phi:=by
  rw [physical_mode actual_mode (2*L) (by positivity) phi boxphi nonzero_spherical]
  have N:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  push_cast
  norm_num
  have E:(16:ℂ)/(2*(L:ℂ))^2=4/(L:ℂ)^2:=by field_simp [N];ring
  rw [E]
theorem first_boundary_mass:massSq 2=4∧delta 2=4:=by norm_num [massSq,delta]
end D4FluxActualFirstTTPhysicalSeed
#print axioms AdS4CFT3.D4FluxActualFirstTTPhysicalSeed.actual_first_KG
