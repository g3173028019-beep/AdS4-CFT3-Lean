import AdS4CFT3.MonopoleAngularRotation
import AdS4CFT3.TwistedCircleProduct
/-! The actual helical S²×S¹ identification.  Removing the unitary
angular phase identifies its quasi-periodic circle sections with the
ordinary periodic ones.  The KK frequency shifts by ε(2j−l), with
no ad hoc shift to the verified round eigenvalue. -/
noncomputable section
namespace AdS4CFT3.TwistedHelicalCircle
open Complex OneLoop.MatrixModes MonopoleAngularRotation TwistedCircleProduct
def twist (β ε:ℝ) (w:ℤ) (t:ℝ):ℂ:=exp (-I*(ε:ℂ)*w*t/(β:ℂ))
def wave (β ε:ℝ) (w k:ℤ) (t:ℝ):ℂ:=twist β ε w t*AddCircle.fourier k (t:AddCircle β)
theorem unitary (β ε:ℝ) (w:ℤ) (t:ℝ):‖twist β ε w t‖=1:=by
  unfold twist;rw [show -I*(ε:ℂ)*w*t/(β:ℂ)=(( -ε*(w:ℝ)*t/β:ℝ):ℂ)*I by push_cast;ring,Complex.norm_exp_ofReal_mul_I]
theorem boundary {β:ℝ} (h:0<β) (ε:ℝ) (w:ℤ) (t:ℝ):twist β ε w (t+β)=twist β ε w t*(Circle.exp ε:ℂ)^(-w):=by
  unfold twist;rw [Circle.coe_exp,←Complex.exp_mul_intCast,←exp_add];congr 1
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr h.ne'];ring
theorem wave_boundary {β:ℝ} (h:0<β) (ε:ℝ) (w k:ℤ) (t:ℝ):wave β ε w k (t+β)=(Circle.exp ε:ℂ)^(-w)*wave β ε w k t:=by
  unfold wave;rw [boundary h]
  have eq:((t+β:ℝ):AddCircle β)=(t:AddCircle β):=by simp
  rw [eq];ring
def Quasi (β ε:ℝ) (w:ℤ) (f:ℝ→ℂ):Prop:=∀t,f (t+β)=(Circle.exp ε:ℂ)^(-w)*f t
theorem strip {β:ℝ} (h:0<β) (ε:ℝ) (w:ℤ) (f:ℝ→ℂ):Quasi β ε w f ↔ Function.Periodic (fun t=>(twist β ε w t)⁻¹*f t) β:=by
  constructor
  · intro hf t;dsimp only;rw [hf t,boundary h];field_simp [twist,exp_ne_zero,Circle.coe_ne_zero] <;>ring
  · intro hg t;have H:=hg t;change (twist β ε w (t+β))⁻¹*f (t+β)=(twist β ε w t)⁻¹*f t at H
    rw [boundary h] at H
    have a:twist β ε w t≠0:=exp_ne_zero _
    have b:(Circle.exp ε:ℂ)^(-w)≠0:=zpow_ne_zero _ (Circle.coe_ne_zero _)
    field_simp [a,b] at H ⊢;linear_combination H

theorem wave_eigen {β:ℝ} [Fact (0<β)] (ε:ℝ) (u:ℂ) (w k:ℤ) (t:ℝ):
    operator β u (wave β ε w k) t=eigen β (u+(ε:ℂ)*w) k*wave β ε w k t:=by
  have dt:HasDerivAt (twist β ε w) ((-I*(ε:ℂ)*w/(β:ℂ))*twist β ε w t) t:=by
    have h:HasDerivAt (fun x:ℂ=>exp ((-I*(ε:ℂ)*w/(β:ℂ))*x)) (exp ((-I*(ε:ℂ)*w/(β:ℂ))*(t:ℂ))*(-I*(ε:ℂ)*w/(β:ℂ))) (t:ℂ):=
      (Complex.hasDerivAt_exp _).comp _ (hasDerivAt_const_mul _)
    convert h.comp_ofReal using 1
    · ext x;unfold twist;congr 1;ring
    · unfold twist;rw [show -I*(ε:ℂ)*w*(t:ℂ)/(β:ℂ)=(-I*(ε:ℂ)*w/(β:ℂ))*(t:ℂ) by ring];ring
  have d:=dt.mul (AddCircle.hasDerivAt_fourier β k t)
  rw [operator,show deriv (wave β ε w k) t=_ from d.deriv,eigen,wave];ring
theorem helix {β:ℝ} (h:0<β) (ε:ℝ) (k:ℤ) (l:ℕ) (r j:Fin (l+1)) (q:S3) (t:ℝ):
    wave β ε (angular l j.val) k (t+β)*Y l (r,j) (act (Circle.exp ε) q)=
      wave β ε (angular l j.val) k t*Y l (r,j) q:=by
  rw [wave_boundary h,spectator,zpow_neg];field_simp [zpow_ne_zero _ (Circle.coe_ne_zero _)] <;>ring
end AdS4CFT3.TwistedHelicalCircle
#print axioms AdS4CFT3.TwistedHelicalCircle.wave_eigen
#print axioms AdS4CFT3.TwistedHelicalCircle.helix
