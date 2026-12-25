import AdS4CFT3.D4FluxPseudoscalarKKTowers

/-! # Linearized eleven-dimensional Maxwell–Chern–Simons equation on a 3-form mode

The product rules are used before projecting: for δA=φY the two pieces
of δF have bidegrees (1,3) and (0,4). Their Hodge stars have product
signs − and + respectively, and taking the exterior derivative yields
(3,5) and (4,4) equations. Background F=f vol₄ contributes only to (4,4).
We leave the internal de Rham operators and Hodge map as typed linear maps,
requiring d²=0 rather than representing the internal curl eigenvalues twice.
The sphere metric scales * on 3-forms by R and on 4-forms by 1/R. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeFormLinearizedMaxwell
variable {V W Z A:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup A] [Module ℝ A]
/-- V,W,Z are the spaces of internal three-, four-, five-forms. -/
structure Internal (V W Z:Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z] where
  d₃:V→ₗ[ℝ]W
  d₄:W→ₗ[ℝ]Z
  star:V≃ₗ[ℝ]W
  bianchi:∀Y,d₄ (d₃ Y)=0
def curl (M:Internal V W Z):V→ₗ[ℝ]V:=M.star.symm.toLinearMap.comp M.d₃
def star₃ (M:Internal V W Z) (R:ℝ):V→ₗ[ℝ]W:=R • M.star.toLinearMap
def star₄ (M:Internal V W Z) (R:ℝ):W→ₗ[ℝ]V:=R⁻¹ • M.star.symm.toLinearMap
theorem inverse (M:Internal V W Z) {R:ℝ} (H:R≠0) (Y:V):star₄ M R (star₃ M R Y)=Y := by
  simp [star₃,star₄,smul_smul,H]
/-- The first coefficient is a component of *_4 dφ and the second is φ. -/
def star_parts (M:Internal V W Z) (R g φ:ℝ) (Y:V):W×V:=
  (-g • star₃ M R Y,φ • star₄ M R (M.d₃ Y))
/-- Horizontal top derivative of *_4 dφ has coefficient □φ; its vertical
derivative has the Koszul factor (−1)^3. The purely horizontal derivative
of the (4,3) term vanishes in four external dimensions. -/
def residual (M:Internal V W Z) (R f g φ box:ℝ) (Y:V):Z×W:=
  (-M.d₄ (star_parts M R g φ Y).1,
    (star_parts M R box φ Y).1+M.d₃ (star_parts M R g φ Y).2+(f*φ) • M.d₃ Y)
theorem components (M:Internal V W Z) (R f g φ box:ℝ) (Y:V):
    residual M R f g φ box Y=(g • M.d₄ (star₃ M R Y),
      -box • star₃ M R Y+φ • M.d₃ (star₄ M R (M.d₃ Y))+(f*φ) • M.d₃ Y) := by
  simp [residual,star_parts]
theorem nonzero_coclosed (M:Internal V W Z) {κ:ℝ} (K:κ≠0) (Y:V) (E:curl M Y=κ • Y):
    M.d₄ (M.star Y)=0 := by
  have D:M.d₃ Y=κ • M.star Y:=by
    have h:=congrArg M.star E;simpa [curl] using h
  have B:=M.bianchi Y;rw [D,map_smul] at B;exact (smul_eq_zero.mp B).resolve_left K
theorem gauge_zero (M:Internal V W Z) (d₂:A→ₗ[ℝ]V) (exactness:∀v,M.d₃ (d₂ v)=0) (v:A):curl M (d₂ v)=0:=by simp [curl,exactness]
theorem nonexact (M:Internal V W Z) (d₂:A→ₗ[ℝ]V) (exactness:∀v,M.d₃ (d₂ v)=0)
    (κ:ℝ) (K:κ≠0) (Y:V) (N:Y≠0) (E:curl M Y=κ • Y):Y∉LinearMap.range d₂ := by
  rintro ⟨v,rfl⟩;rw [gauge_zero M d₂ exactness] at E;exact N ((smul_eq_zero.mp E.symm).resolve_left K)
theorem vertical (M:Internal V W Z) {R:ℝ} (R₀:R≠0) (f g φ box:ℝ) (Y:V):
    star₄ M R (residual M R f g φ box Y).2=
    -box • Y+(φ/R^2) • curl M (curl M Y)+(f*φ/R) • curl M Y := by
  rw [components];simp only [star₃,star₄,Prod.snd,map_add,map_smul,LinearMap.smul_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,smul_add,smul_smul,curl,LinearMap.comp_apply]
  congr 2 <;> congr 1 <;>field_simp <;>ring
theorem reduce (M:Internal V W Z) {R:ℝ} (R₀:R≠0) (g φ box κ:ℝ) (K:κ≠0) (Y:V) (N:Y≠0)
    (E:curl M Y=κ • Y):
    residual M R (6/R) g φ box Y=0 ↔box=φ*(κ^2+6*κ)/R^2 := by
  have c:=nonzero_coclosed M K Y E
  have first:(residual M R (6/R) g φ box Y).1=0:=by simp [components,star₃,c]
  have a:Function.Injective (star₄ M R):=by
    intro x y h;change R⁻¹ • M.star.symm x=R⁻¹ • M.star.symm y at h
    exact M.star.symm.injective ((smul_right_injective _ (inv_ne_zero R₀)) h)
  have second:star₄ M R (residual M R (6/R) g φ box Y).2=(-box+φ*(κ^2+6*κ)/R^2) • Y:=by
    rw [vertical M R₀,E,map_smul,E];simp only [smul_smul,←add_smul];congr 1;field_simp;ring
  rw [Prod.ext_iff];simp only [first,Prod.fst_zero,Prod.snd_zero,true_and]
  rw [←a.eq_iff,map_zero,second,smul_eq_zero,or_iff_left N]
  constructor <;>intro H <;>linarith
theorem physical_mode (M:Internal V W Z) {L:ℝ} (L₀:0<L) (g φ box:ℝ) (p:ℕ) (h:Bool) (Y:V) (N:Y≠0)
    (E:curl M Y=D4FluxPseudoscalarKKTowers.frequency p h • Y):
    residual M (2*L) (6/(2*L)) g φ box Y=0 ↔
    L^2*box=D4FluxPseudoscalarKKTowers.mass p h*φ := by
  have K:D4FluxPseudoscalarKKTowers.frequency p h≠0:=by
    have P:0<(p:ℝ)+4:=by positivity
    cases h with
    | false=>exact neg_ne_zero.mpr P.ne'
    | true=>exact P.ne'
  rw [reduce M (by positivity) g φ box _ K Y N E,D4FluxPseudoscalarKKTowers.shifted_curl]
  have NL:L≠0:=L₀.ne'
  constructor <;>intro H <;>field_simp at H ⊢ <;>nlinarith
end AdS4CFT3.D4FluxThreeFormLinearizedMaxwell
#print axioms AdS4CFT3.D4FluxThreeFormLinearizedMaxwell.physical_mode
