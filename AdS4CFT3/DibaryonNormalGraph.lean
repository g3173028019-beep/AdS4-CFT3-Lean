import AdS4CFT3.DibaryonModuliWZ
import AdS4CFT3.DibaryonDBIInertia
/-! The full normal graph of an arbitrary (not necessarily holomorphic)
charged section over a wrapped projective hyperplane. Exact pullback
metric for its independent horizontal spatial jets. -/
noncomputable section
set_option maxHeartbeats 650000
namespace AdS4CFT3.DibaryonNormalGraph
open DibaryonHyperplanes DibaryonModuliMotion DibaryonModuliWZ DibaryonDBIInertia ToricLift ToricProjective Complex
open scoped ComplexConjugate LinearAlgebra.Projectivization
def lift {x:Mods} (F:Frame x) (w:E 2) (a:ℂ):E 3:=(F.coord w).val+a • F.n
theorem gram {x:Mods} (F:Frame x) (w y:E 2) (a b:ℂ):
    inner ℂ (lift F w a) (lift F y b)=inner ℂ w y+conj a*b:=by
  have H:inner ℂ F.n (F.coord y).val=0:=by rw [←inner_conj_symm,F.perp,map_zero]
  rw [lift,lift,inner_add_left,inner_add_right,inner_add_right,inner_smul_right,
    inner_smul_left,inner_smul_left,inner_smul_right,F.perp,H,shell_inner,
    inner_self_eq_norm_sq_to_K,F.unit];simp
theorem unit_norm {x:Mods} (F:Frame x) (w:E 2) (hw:‖w‖=1) (a:ℂ):
    ‖lift F w a‖^2=1+‖a‖^2:=by
  have h:=gram F w w a a
  have k:((‖lift F w a‖:ℝ):ℂ)^2=1+((‖a‖:ℝ):ℂ)^2:=by simpa [inner_self_eq_norm_sq_to_K,hw,conj_self] using h
  exact_mod_cast k
theorem nonzero {x:Mods} (F:Frame x) (w:E 2) (hw:‖w‖=1) (a:ℂ):lift F w a≠0:=by
  intro e;have h:=unit_norm F w hw a;rw [e,norm_zero] at h;nlinarith [sq_nonneg ‖a‖]
theorem lift_smul {x:Mods} (F:Frame x) (u:ℂ) (w:E 2) (a:ℂ):lift F (u • w) (u*a)=u • lift F w a:=by
  rw [lift,lift,map_smul,smul_add,mul_smul];rfl
/-- U(1)-equivariance of the complex normal displacement. The argument
uses normalized frames only; an extension elsewhere is irrelevant. -/
def Section (f:E 2→ℂ):Prop:=∀w:E 2,‖w‖=1→∀g:Circle,f ((g:ℂ) • w)=(g:ℂ)*f w
def point {x:Mods} (F:Frame x) (r:ℝ) (f:E 2→ℂ) (w:E 2) (hw:‖w‖=1):P 3:=
  Projectivization.mk ℂ (lift F w ((r:ℂ)*f w)) (nonzero F w hw _)
theorem descends {x:Mods} (F:Frame x) (r:ℝ) (f:E 2→ℂ) (hf:Section f) (w:E 2) (hw:‖w‖=1) (g:Circle)
    (hn:‖(g:ℂ) • w‖=1):point F r f ((g:ℂ) • w) hn=point F r f w hw:=by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2;refine ⟨(g:ℂ),?_⟩
  rw [hf _ hw g,mul_left_comm (r:ℂ) (g:ℂ),lift_smul]
def metric (z u v:E 3):ℂ:=inner ℂ u v/(‖z‖^2:ℝ)-conj (inner ℂ z u)*inner ℂ z v/(‖z‖^2:ℝ)^2
theorem pair {x:Mods} (F:Frame x) (w u v:E 2) (hw:‖w‖=1) (hu:inner ℂ w u=0) (hv:inner ℂ w v=0)
    (a b c:ℂ) (r:ℝ):
    metric (lift F w ((r:ℂ)*a)) (lift F u ((r:ℂ)*b)) (lift F v ((r:ℂ)*c))=
      inner ℂ u v/(1+r^2*‖a‖^2:ℝ)+(r^2:ℂ)*(conj b*c)/(1+r^2*‖a‖^2:ℝ)^2:=by
  have d:1+((r:ℂ)^2)*(‖a‖:ℂ)^2≠0:=by exact_mod_cast (by positivity : 0<(1+r^2*‖a‖^2:ℝ)).ne'
  have Norm:‖(r:ℂ)*a‖^2=r^2*‖a‖^2:=by rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [metric,unit_norm F w hw,Norm,gram,gram,gram,hu,hv,zero_add,zero_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj];push_cast
  field_simp [d]
  have e:a*conj a=(‖a‖:ℂ)^2:=Complex.mul_conj' a
  linear_combination -((r:ℂ)^4*conj b*c)*e
end AdS4CFT3.DibaryonNormalGraph
#print axioms AdS4CFT3.DibaryonNormalGraph.descends
#print axioms AdS4CFT3.DibaryonNormalGraph.pair
