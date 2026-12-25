import AdS4CFT3.DibaryonModuliMotion
import AdS4CFT3.DibaryonModuliMoment
import AdS4CFT3.WrappedD4
/-! Bosonic quadratic DBI inertia for the wrapped-dibaryon collective
coordinate with vanishing invariant worldvolume flux and dimensionless
global AdS time. Relativistic density and an honest uniform fourth-order
remainder are retained; this is not an all-string quantum Hamiltonian. -/
noncomputable section
namespace AdS4CFT3.DibaryonDBIInertia
open DibaryonModuliMotion DibaryonModuliMoment DibaryonAngularAverage DibaryonHyperplanes ToricGram ToricLift ToricVolume Complex Matrix TypeIIAScales
open scoped BigOperators ComplexConjugate
def size (c:Fin 3→ℂ):ℝ:=‖(WithLp.toLp 2 (fun i=>conj (c i)):E 2)‖^2
theorem size_sum (c:Fin 3→ℂ):size c=∑i,‖c i‖^2:=by rw [size,EuclideanSpace.norm_sq_eq];simp
theorem test_inner (c:Fin 3→ℂ) (w:E 2):test c w=inner ℂ (WithLp.toLp 2 (fun i=>conj (c i)):E 2) w:=by
  rw [PiLp.inner_apply];unfold test;apply Finset.sum_congr rfl;intro i _
  change c i*w i=w i*conj (conj (c i));rw [Complex.conj_conj,mul_comm]
theorem bound (c:Fin 3→ℂ) (w:E 2) (hw:‖w‖=1):‖test c w‖^2 ≤ size c:=by
  rw [test_inner,size];apply pow_le_pow_left₀ (norm_nonneg _) _ 2;simpa only [hw,mul_one] using (norm_inner_le_norm (WithLp.toLp 2 (fun i=>conj (c i)):E 2) w (𝕜:=ℂ))
theorem conj_self (z:ℂ):conj z*z=(‖z‖^2:ℝ):=by rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
theorem complex_size (c:Fin 3→ℂ):(∑i,conj (c i)*c i)=(size c:ℂ):=by rw [size_sum,Complex.ofReal_sum];simp only [conj_self]
abbrev Spatial:=Fin 2⊕Fin 2
/-- After factorizing R², g_tt/R²=−1/4+ε²v². Normal velocities
are orthogonal to the complete spatial tangent block (see cross_term). -/
def world (t:Vec 2) (R ε v2:ℝ):Matrix (Fin 1⊕Spatial) (Fin 1⊕Spatial) ℝ:=
  Matrix.fromBlocks (Matrix.diagonal (fun _:Fin 1=>R^2*(-1/4+ε^2*v2))) 0 0 ((R^2) • ToricGram.metric t)
theorem cross_term {x:Mods} (F:Frame x) (c:Fin 3→ℂ) (w V:E 2):
    (inner ℂ (F.coord V).val (normal F c w)).re=0:=by rw [horizontal];rfl
theorem lorentz_det (t:Vec 2) (R ε v2:ℝ):
    (world t R ε v2).det=(1-4*ε^2*v2)*(world t R 0 v2).det:=by
  simp only [world,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal,Fin.prod_univ_one];ring
theorem volume_ratio (t:Vec 2) (R ε v2:ℝ) (h:4*ε^2*v2 ≤ 1):
    Real.sqrt |(world t R ε v2).det|=Real.sqrt (1-4*ε^2*v2)*Real.sqrt |(world t R 0 v2).det|:=by
  rw [lorentz_det,abs_mul,abs_of_nonneg (sub_nonneg.mpr h),Real.sqrt_mul (sub_nonneg.mpr h)]
def dbi (v2 ε:ℝ):ℝ:= -Real.sqrt (1-4*ε^2*v2)
theorem remainder (u ε:ℝ) (hu:0 ≤ u) (h:4*ε^2*u ≤ 1):
    0 ≤ dbi u ε-(-1+2*ε^2*u) ∧ dbi u ε-(-1+2*ε^2*u) ≤ 8*ε^4*u^2:=by
  let s:=Real.sqrt (1-4*ε^2*u)
  have sq:s^2=1-4*ε^2*u:=Real.sq_sqrt (sub_nonneg.mpr h)
  have nn:0 ≤ s:=Real.sqrt_nonneg _
  have up:s ≤ 1:=by nlinarith [mul_nonneg (sq_nonneg ε) hu]
  have lo:0 ≤ 1-s:=by linarith
  have d:1-s ≤ 4*ε^2*u:=by nlinarith [mul_nonneg nn lo]
  have e:dbi u ε-(-1+2*ε^2*u)=(1-s)^2/2:=by change -s-_= _;nlinarith [sq]
  rw [e];constructor
  · positivity
  · have B:=pow_le_pow_left₀ lo d 2;nlinarith only [B]
theorem uniform (c:Fin 3→ℂ) (ε:ℝ) (hs:4*ε^2*size c ≤ 1) (w:E 2) (hw:‖w‖=1):
    0 ≤ dbi (‖test c w‖^2) ε-(-1+2*ε^2*‖test c w‖^2) ∧
    dbi (‖test c w‖^2) ε-(-1+2*ε^2*‖test c w‖^2) ≤ 8*ε^4*(size c)^2:=by
  have h:=bound c w hw
  have h0:0 ≤ ‖test c w‖^2:=sq_nonneg _
  have r:=remainder _ ε h0 ((mul_le_mul_of_nonneg_left h (by positivity :0 ≤ 4*ε^2)).trans hs)
  exact ⟨r.1,r.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (by positivity))⟩
/-- Actual integrated coefficient of ε² in the expansion of the DBI
Lagrangian. Static negative sign is included in dbi. -/
def quad {k N:ℕ} (v:Data k N) (c:Fin 3→ℂ):ℝ:=
  2*WrappedD4.energy v.R v.ls v.gs 0*(form c c).re/cp2
theorem coefficient {k N:ℕ} [NeZero k] (v:Data k N) (c:Fin 3→ℂ):quad v c=(N:ℝ)/3*size c:=by
  rw [quad,WrappedD4.neutral,moment,complex_size,←Complex.ofReal_mul,Complex.ofReal_re,volume_two]
  field_simp [Real.pi_ne_zero];ring
end AdS4CFT3.DibaryonDBIInertia
#print axioms AdS4CFT3.DibaryonDBIInertia.lorentz_det
#print axioms AdS4CFT3.DibaryonDBIInertia.uniform
#print axioms AdS4CFT3.DibaryonDBIInertia.coefficient
