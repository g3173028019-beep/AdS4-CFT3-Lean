import AdS4CFT3.SphereSpinConnection
import Mathlib.Analysis.Complex.RealDeriv

/-! The round Clifford Leibniz identity with actual curve derivatives.
Tangency is differentiated and the orthogonal projection identified.
This avoids treating an algebraic identity in formal jets as a differential
theorem. -/
noncomputable section
namespace AdS4CFT3.SphereSpinDerivatives
open HopfClifford SphereSpinConnection

theorem dot_derivative {n y : ℝ → Vec} {nd yd : Vec} {t : ℝ}
    (hn : HasDerivAt n nd t) (hy : HasDerivAt y yd t) :
    HasDerivAt (fun s => dot (n s) (y s)) (dot nd (y t)+dot (n t) yd) t := by
  simp only [dot,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hn i).fun_mul (hasDerivAt_pi.mp hy i))

theorem dot_smul_left (a : ℝ) (n x : Vec) : dot (a • n) x=a*dot n x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem actual_projection (R : ℝ) {n y : ℝ → Vec} {x yd : Vec} {t : ℝ}
    (hn : HasDerivAt n (R⁻¹ • x) t) (hy : HasDerivAt y yd t)
    (hT : ∀ s, dot (n s) (y s)=0) :
    projectedDerivative R (n t) x (y t) yd = yd-dot (n t) yd • n t := by
  have h := (dot_derivative hn hy).deriv
  simp_rw [hT] at h
  simp only [deriv_const'] at h
  rw [dot_smul_left] at h
  have e : dot (n t) yd= -(dot x (y t)/R) := by rw [div_eq_inv_mul];linarith
  rw [e,neg_smul,sub_neg_eq_add];rfl

theorem gamma_derivative (a : Axis) {v : ℝ → Spinor} {vd : Spinor} {t : ℝ}
    (hv : HasDerivAt v vd t) : HasDerivAt (fun s => gamma a (v s)) (gamma a vd) t := by
  apply hasDerivAt_pi.mpr;intro S
  exact (hasDerivAt_pi.mp hv (toggle a.1 S)).const_mul (phase a*(oscSign a S:ℂ))

theorem slash_at (u : Vec) (v : Spinor) (s : State) : (slash u v) s=∑ i, (u i:ℂ)*(gamma i v s) := by
  simp only [slash, LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem slash_derivative {n : ℝ → Vec} {v : ℝ → Spinor} {nd : Vec} {vd : Spinor} {t : ℝ}
    (hn : HasDerivAt n nd t) (hv : HasDerivAt v vd t) :
    HasDerivAt (fun s => slash (n s) (v s)) (slash nd (v t)+slash (n t) vd) t := by
  apply hasDerivAt_pi.mpr;intro S
  simp only [Pi.add_apply,slash_at,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hn i).ofReal_comp.fun_mul
    (hasDerivAt_pi.mp (gamma_derivative i hv) S))

theorem intrinsic_derivative {n y : ℝ → Vec} {v : ℝ → Spinor} {nd yd : Vec} {vd : Spinor} {t : ℝ}
    (hn : HasDerivAt n nd t) (hy : HasDerivAt y yd t) (hv : HasDerivAt v vd t) :
    HasDerivAt (fun s => intrinsic (n s) (y s) (v s))
      ((slash nd*slash (y t)+slash (n t)*slash yd) (v t)+intrinsic (n t) (y t) vd) t := by
  simpa only [intrinsic,Module.End.mul_apply,LinearMap.add_apply,map_add,add_assoc]
    using slash_derivative hn (slash_derivative hy hv)

def nabla (R : ℝ) (n x : Vec) (v vd : Spinor) := vd+connectionTerm R n x v

theorem curve_spin_Leibniz (R : ℝ) (hR : R≠0) {n y : ℝ → Vec} {v : ℝ → Spinor}
    {x yd : Vec} {vd : Spinor} {t : ℝ} (hn : HasDerivAt n (R⁻¹ • x) t)
    (hy : HasDerivAt y yd t) (hv : HasDerivAt v vd t)
    (hun : dot (n t) (n t)=1) (htx : dot (n t) x=0) (hty : ∀ s, dot (n s) (y s)=0) :
    ∃ w, HasDerivAt (fun s => intrinsic (n s) (y s) (v s)) w t ∧
      nabla R (n t) x (intrinsic (n t) (y t) (v t)) w =
        intrinsic (n t) (yd-dot (n t) yd • n t) (v t) + intrinsic (n t) (y t) (nabla R (n t) x (v t) vd) := by
  refine ⟨_,intrinsic_derivative hn hy hv,?_⟩
  rw [←actual_projection R hn hy hty]
  have hh := LinearMap.congr_fun (spin_Leibniz R hR (n t) x (y t) yd hun htx (hty t)) (v t)
  simp only [LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply] at hh
  simp only [nabla,map_add,LinearMap.add_apply,Module.End.mul_apply]
  rw [←hh];abel

end AdS4CFT3.SphereSpinDerivatives
#print axioms AdS4CFT3.SphereSpinDerivatives.curve_spin_Leibniz
