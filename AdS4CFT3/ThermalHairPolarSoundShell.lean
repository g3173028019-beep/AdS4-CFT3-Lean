import AdS4CFT3.ThermalHairPolarExceptionalWitness

/-!
# Kinematic denominator and analytic continuation at a compact sound value

The Ward denominator cannot vanish inside the growth half-plane.
At its two boundary roots, if a chosen family already has holomorphic
stress and load, the undivided equation determines the finite current
from a load derivative. This is a conditional continuation calculation,
not an assumption that a physical Robin determinant is holomorphic or
nonzero there.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Complex Filter Real Set
open scoped Topology

def soundFactor (lam : ℝ) (z : ℂ) := (lam:ℂ)+2*z^2

theorem sound_root_characterization {lam : ℝ} (p : 0<lam) (z : ℂ) :
    soundFactor lam z=0 ↔ z.re=0 ∧ z.im^2=lam/2 := by
  constructor
  · intro eq
    have rr:=congrArg Complex.re eq;have ii:=congrArg Complex.im eq
    simp [soundFactor,pow_two,Complex.mul_re,Complex.mul_im] at rr ii
    have h:z.re=0 ∨ z.im=0:=mul_eq_zero.mp (by nlinarith [ii] : z.re*z.im=0)
    rcases h with h|h
    · refine ⟨h,?_⟩;rw [h] at rr;nlinarith
    · rw [h] at rr;nlinarith [sq_nonneg z.re]
  · rintro ⟨h,e⟩
    apply Complex.ext <;> simp [soundFactor,pow_two,Complex.mul_re,Complex.mul_im,h] <;> nlinarith

theorem sound_regular_halfplane {lam : ℝ} (p : 0<lam) {z : ℂ} (positive : 0<z.re) :
    soundFactor lam z≠0 := fun eq=>positive.ne' ((sound_root_characterization p z).mp eq).1

theorem sound_jet (lam : ℝ) (z : ℂ) : HasDerivAt (soundFactor lam) (4*z) z := by
  apply ((((hasDerivAt_id' z).fun_pow 2).const_mul 2).const_add (lam:ℂ)).congr_deriv
  ring

theorem regular_load_quotient {lam : ℝ} {z : ℂ} (p : 0<lam) (r : 0<z.re)
    {L : ℂ→ℂ} {D : ℂ} (ld : HasDerivAt L D z) :
    HasDerivAt (fun u=>u*L u/soundFactor lam u)
      (((L z+z*D)*soundFactor lam z-z*L z*(4*z))/(soundFactor lam z)^2) z := by
  simpa only [one_mul,id_eq] using (((hasDerivAt_id' z).fun_mul ld).fun_div (sound_jet lam z) (sound_regular_halfplane p r))

theorem removable_sound_current {lam : ℝ} {zc : ℂ} (p : 0<lam) (shell : soundFactor lam zc=0)
    {L J : ℂ→ℂ} {dL dJ : ℂ} (l : HasDerivAt L dL zc) (j : HasDerivAt J dJ zc)
    (ward : (fun z=>soundFactor lam z*J z)=ᶠ[𝓝 zc] (fun z=>z*L z)) :
    L zc=0 ∧ J zc=dL/4 := by
  have n:zc≠0:=by rintro rfl;have h:=(sound_root_characterization p 0).mp shell;simp at h;linarith
  have val:=ward.self_of_nhds;change soundFactor lam zc*J zc=zc*L zc at val
  rw [shell,zero_mul] at val
  have zero: L zc=0:=(mul_eq_zero.mp val.symm).resolve_left n
  have a:=(sound_jet lam zc).fun_mul j;have b:=(hasDerivAt_id' zc).fun_mul l
  have e:=(a.congr_of_eventuallyEq ward.symm).unique b
  rw [zero,shell] at e
  refine ⟨zero,?_⟩
  apply (eq_div_iff (by norm_num : (4:ℂ)≠0)).mpr
  apply mul_left_cancel₀ n
  linear_combination (norm:=ring) e

#print axioms sound_root_characterization
#print axioms removable_sound_current
end AdS4CFT3.Scalar.Thermal.Polar.UV

