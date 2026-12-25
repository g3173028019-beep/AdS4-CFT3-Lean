import AdS4CFT3.S3AngularCopies
import AdS4CFT3.S3SmoothFrame
/-! The actual right Hopf circle and its spin-weighted quaternion
matrix coefficients. Sections of charge w obey f(qg)=g^{-w}f(q).
The two S² spin components at monopole number p carry weights p−1
and p+1 in this convention. -/
noncomputable section
namespace AdS4CFT3.MonopoleHopf
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes Complex
open scoped Quaternion ComplexConjugate BigOperators
def fiber (g:Circle):H:=⟨(g:ℂ).re,0,0,(g:ℂ).im⟩
theorem norm_fiber (g:Circle):‖fiber g‖=1:=by
  have e:Quaternion.normSq (fiber g)=1:=by simpa [fiber,Quaternion.normSq_def',Complex.normSq_apply,pow_two] using Circle.normSq_coe g
  rw [Quaternion.normSq_eq_norm_mul_self] at e;nlinarith [norm_nonneg (fiber g)]
theorem fiber_mul (g h:Circle):fiber (g*h)=fiber g*fiber h:=by
  ext <;> simp [fiber,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Complex.mul_re,Complex.mul_im] <;> ring
theorem fiber_one:fiber 1=1:=by ext <;> simp [fiber]
def orbit (g:Circle) (q:S3):S3:=⟨q.val*fiber g,by
  have h:‖q.val‖=1:=by simpa [S3,Metric.mem_sphere] using q.property
  change dist (q.val*fiber g) 0=1;rw [dist_zero_right,norm_mul,norm_fiber,h,mul_one]⟩
theorem fiber_linear (g:Circle):fiber g=(g:ℂ).re • (1:H)+(g:ℂ).im • axis 2:=by
  ext <;> simp [fiber,axis]
theorem inv_re_im (g:Circle):(g:ℂ)⁻¹=((g:ℂ).re:ℂ)-(g:ℂ).im*I:=by
  rw [←Circle.coe_inv,Circle.coe_inv_eq_conj];apply Complex.ext <;> simp

theorem columns (x y:ℂ) (q:H) (g:Circle):
    aCL x y (q*fiber g)=(g:ℂ)⁻¹*aCL x y q ∧ bCL x y (q*fiber g)=(g:ℂ)*bCL x y q:=by
  have ha: aCL x y (q*axis 2)= -I*aCL x y q:=(column_axes x y q 2).1
  have hb: bCL x y (q*axis 2)= I*bCL x y q:=(column_axes x y q 2).2
  rw [fiber_linear,mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  simp only [map_add,map_smul,Complex.real_smul,ha,hb,inv_re_im]
  constructor
  · ring
  · nth_rw 3 [←Complex.re_add_im (g:ℂ)];ring

def Charged (w:ℤ) (f:H→ℂ):Prop:=∀q g,f (q*fiber g)=(g:ℂ)^(-w)*f q
theorem mode_char (x y:ℂ) (r s:ℕ):Charged ((r:ℤ)-s) (mode x y r s):=by
  intro q g;rw [mode,(columns x y q g).1,(columns x y q g).2,mode]
  simp only [neg_sub,zpow_sub₀ (Circle.coe_ne_zero _),zpow_natCast,mul_pow,inv_pow,div_eq_mul_inv];ring
def poly {n:ℕ} (w:Fin n→ℂ) (r s:ℕ):H→ℂ:=weighted w (fun i=>mode 1 (node i) r s)
theorem poly_char {n:ℕ} (w:Fin n→ℂ) (r s:ℕ):Charged ((r:ℤ)-s) (poly w r s):=by
  intro q g;unfold poly weighted;simp_rw [mode_char 1 _ r s q g];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem poly_spectator {l:ℕ} (m r:Fin (l+1)):poly (OneLoop.MatrixModes.weight l m.val) r.val (l-r.val)=physicalY m r:=rfl

end AdS4CFT3.MonopoleHopf
#print axioms AdS4CFT3.MonopoleHopf.poly_char
