import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic
/-!
# Simultaneous Fourier reduction of the two-variable sphere kernel

The six contact Gamma functions come in three positive beta pairs,
with frequencies x, y, and x+y. Opening the last transform changes
two integrations into a single beta integral. This argument does not
analytically continue a real-parameter Barnes lemma in a second
complex contour variable. The Fubini swaps use absolute L¹ bounds.
-/
namespace AdS4CFT3.MellinContactDoubleFourier
open Real MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
def phase (x y:ℝ):ℂ := Complex.exp ((-2*π*x*y:ℝ)*Complex.I)

theorem phase_norm (x y:ℝ):‖phase x y‖=1:=Complex.norm_exp_ofReal_mul_I _

theorem phase_add (z x y:ℝ):phase z (x+y)=phase z x*phase z y := by
  unfold phase;rw [← Complex.exp_add];congr 1;push_cast;ring

theorem phase_symm (z x:ℝ):phase z x=phase x z := by
  unfold phase;congr 2;push_cast;ring

theorem formula (f:ℝ→ℂ) (w:ℝ):𝓕 f w=∫v,phase v w*f v:=by
  rw [Real.fourier_real_eq_integral_exp_smul];rfl

theorem translated (f h:ℝ→ℂ) (cf:Continuous f) (ch:Continuous h)
    (hf:Integrable f) (hh:Integrable h) (y:ℝ) :
    (∫x,f x*𝓕 h (x+y))=∫z,phase z y*(h z*𝓕 f z):=by
  let F (x z:ℝ):=f x*(phase z (x+y)*h z)
  have absolute : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (hf.norm.mul_prod hh.norm).mono'
    · change AEStronglyMeasurable (fun w:ℝ×ℝ=>f w.1*(phase w.2 (w.1+y)*h w.2)) _
      unfold phase;fun_prop
    · filter_upwards with w
      change ‖f w.1*(phase w.2 (w.1+y)*h w.2)‖≤‖f w.1‖*‖h w.2‖
      simp only [norm_mul,phase_norm,one_mul,le_refl]
  calc
    _=∫x,∫z,F x z:=by
      apply integral_congr_ae (.of_forall ?_);intro x
      rw [formula,←integral_const_mul]
    _=∫z,∫x,F x z:=integral_integral_swap absolute
    _=_:=by
      apply integral_congr_ae (.of_forall ?_);intro z
      rw [formula,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae (.of_forall ?_);intro x
      dsimp [F];rw [phase_add,phase_symm z x];ring

def triangle (f g h:ℝ→ℂ):ℂ:=∫y,g y*(∫x,f x*𝓕 h (x+y))

theorem collapse (f g h:ℝ→ℂ) (cf:Continuous f) (cg:Continuous g) (ch:Continuous h)
    (hf:Integrable f) (hg:Integrable g) (hh:Integrable h)
    (cproduct:Continuous (fun z=>h z*𝓕 f z)) (product:Integrable (fun z=>h z*𝓕 f z)):
    triangle f g h=∫z,(h z*𝓕 f z)*𝓕 g z:=by
  unfold triangle
  simp_rw [translated f h cf ch hf hh,←formula]
  have E:=translated g (fun z=>h z*𝓕 f z) cg cproduct hg product 0
  simpa [phase] using E

#print axioms translated
#print axioms collapse
end
end AdS4CFT3.MellinContactDoubleFourier
