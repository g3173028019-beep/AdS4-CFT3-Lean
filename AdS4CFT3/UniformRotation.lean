import AdS4CFT3.EuclideanRotations
import AdS4CFT3.AngularCasimir
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact

/-! Polynomial restrictions are differentiable along rotations in the Banach
space C(Sⁿ,ℂ) itself. This stronger (uniform) derivative permits transport to
L² without exchanging a merely pointwise derivative with an integral. -/
noncomputable section
namespace AdS4CFT3.UniformRotation
open MvPolynomial SphereInvariance EuclideanRotations AngularCasimir

theorem alg_eval_deriv {A ι : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [Algebra ℂ A] [Fintype ι]
    (p : P ι) (g : ι → ℝ → A) (v : ι → A) (t : ℝ) (hg : ∀ j, HasDerivAt (g j) (v j) t) :
    HasDerivAt (fun u : ℝ => aeval (fun j => g j u) p)
      (∑ j, v j * aeval (fun k => g k t) (pderiv j p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp only [pderiv_C,map_zero,mul_zero,Finset.sum_const_zero,aeval_C];exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,mul_add,Finset.sum_add_distrib];exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hg i)
    simp only [map_mul,aeval_X,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib] at *
    convert h using 1
    simp [pderiv_X,Pi.single_apply,Finset.sum_ite_eq,←Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev U (ι : Type*) [Fintype ι] := C(S (V ι),ℂ)

def xCoord (a : ι) : U ι := ⟨fun x => (x.val a : ℂ),
  Complex.continuous_ofReal.comp ((PiLp.proj (𝕜:=ℝ) 2 _ a).continuous.comp continuous_subtypeVal)⟩
def realPoly : P ι →ₐ[ℂ] U ι := aeval xCoord

def moved (i j : ι) (t : ℝ) (a : ι) : U ι := if i=j then xCoord a else
  if a=i then Real.cos t • xCoord i - Real.sin t • xCoord j else
  if a=j then Real.sin t • xCoord i + Real.cos t • xCoord j else xCoord a

def velocity (i j a : ι) : U ι := (if a=j then xCoord i else 0) - (if a=i then xCoord j else 0)

theorem moved_zero (i j a : ι) : moved i j 0 a = xCoord a := by
  by_cases hi : a=i <;> by_cases hj : a=j <;> by_cases he : i=j <;> simp_all [moved]

set_option backward.isDefEq.respectTransparency false in
theorem moved_deriv (i j a : ι) : HasDerivAt (fun t => moved i j t a) (velocity i j a) 0 := by
  by_cases he : i=j
  · subst j;simp only [moved,eq_self,ite_true,velocity,sub_self];exact hasDerivAt_const _ _
  · by_cases hi : a=i
    · subst a
      simpa [moved,velocity,he] using ((Real.hasDerivAt_cos 0).smul_const (xCoord i)).fun_sub ((Real.hasDerivAt_sin 0).smul_const (xCoord j))
    · by_cases hj : a=j
      · subst a
        simpa [moved,velocity,he,Ne.symm he] using ((Real.hasDerivAt_sin 0).smul_const (xCoord i)).fun_add ((Real.hasDerivAt_cos 0).smul_const (xCoord j))
      · simp [moved,velocity,he,hi,hj];exact hasDerivAt_const _ _

theorem velocity_evaluation (i j : ι) (p : P ι) :
    ∑ a, velocity i j a * realPoly (pderiv a p) = realPoly (planeRotation i j p) := by
  simp only [velocity,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,planeRotation,map_sub,map_mul,realPoly,aeval_X]

def orbitPoly (i j : ι) (p : P ι) (t : ℝ) : U ι := aeval (moved i j t) p

theorem orbit_hasDerivAt (i j : ι) (p : P ι) :
    HasDerivAt (orbitPoly i j p) (realPoly (planeRotation i j p)) 0 := by
  have h := alg_eval_deriv p (fun a t => moved i j t a) (velocity i j) 0 (moved_deriv i j)
  simp only [moved_zero] at h
  change HasDerivAt (orbitPoly i j p) (∑ a, velocity i j a * realPoly (pderiv a p)) 0 at h
  rw [velocity_evaluation] at h;exact h

theorem moved_value (i j : ι) (t : ℝ) (a : ι) (s : S (V ι)) :
    moved i j t a s = xCoord a (onSphere (plane i j t) s) := by
  change _ = (plane i j t s.val a : ℂ)
  rw [plane_apply];unfold moved row
  split_ifs <;> simp [xCoord,Complex.real_smul]

theorem orbit_agrees (i j : ι) (p : P ι) (t : ℝ) :
    orbitPoly i j p t = (realPoly p).comp (onSphere (plane i j t)).toContinuousMap := by
  apply ContinuousMap.ext;intro s
  let e := ContinuousMap.evalAlgHom ℂ ℂ s
  let f := ContinuousMap.evalAlgHom ℂ ℂ (onSphere (plane i j t) s)
  change e (aeval (moved i j t) p) = f (aeval xCoord p)
  rw [comp_aeval_apply,comp_aeval_apply]
  apply congrArg (fun g : ι → ℂ => aeval g p)
  funext a;exact moved_value i j t a s

@[simp] theorem orbit_zero (i j : ι) (p : P ι) : orbitPoly i j p 0 = realPoly p := by
  unfold orbitPoly realPoly;rw [show moved i j 0=xCoord from funext (moved_zero i j)]

end AdS4CFT3.UniformRotation
