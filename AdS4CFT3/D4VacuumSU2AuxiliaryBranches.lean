import AdS4CFT3.D4VacuumNonabelianAuxiliary

/-! # Nonperturbative auxiliary branches in a concrete two-color sector

Take three anti-Hermitian Pauli generators, normalized so their
cyclic commutator is twice the third. A curvature-dual and an
auxiliary field proportional to this frame turn the *exact* local
CS+VEV equation into a real quadratic, not its usual Gaussian
truncation. Both roots, their merger, and the absence of a real
root above threshold are proved within this isotropic sector.
No claim about other anisotropic solutions or quantum poles. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSU2AuxiliaryBranches
open Matrix Complex
open D4VacuumCSTransgression (One)
open D4VacuumNonabelianAuxiliary (magnetic residual)
open D4VacuumHiggsGaugeMetric (Skew)
open D4VacuumEnhancedCommutators (comm)
abbrev M:=ABJM.ColorMatrix 2
def E0 : M:=!![0,1;-1,0]
def E1 : M:=!![0,I;I,0]
def E2 : M:=!![I,0;0,-I]
def frame : One 2:=![E0,E1,E2]

theorem skew_frame : Skew frame := by
  intro i;fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [frame,E0,E1,E2,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]

theorem cross : comm E0 E1=(2:ℝ) • E2 ∧ comm E1 E2=(2:ℝ) • E0 ∧ comm E2 E0=(2:ℝ) • E1 := by
  refine ⟨?_,?_,?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [D4VacuumEnhancedCommutators.comm,E0,E1,E2,Matrix.smul_apply,Complex.real_smul,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring

theorem genuine : frame≠0 := by
  intro h;have e:=congrArg (fun F:One 2=>F 0 0 1) h
  change (1:ℂ)=0 at e;norm_num at e

theorem self_cross : magnetic frame=(2:ℝ) • frame := by
  funext i;fin_cases i
  · exact cross.2.1
  · exact cross.2.2
  · exact cross.1

theorem reduces (κ v f b:ℝ) : residual κ v (f • frame) (b • frame)=
    (2*v^2*b+κ*(f+2*b^2)) • frame := by
  rw [D4VacuumNonabelianAuxiliary.residual,D4VacuumNonabelianAuxiliary.magnetic_scale,self_cross]
  simp only [smul_smul,smul_add,add_smul];module

theorem stationary (κ v f b:ℝ) : residual κ v (f • frame) (b • frame)=0 ↔
    2*v^2*b+κ*(f+2*b^2)=0 := by rw [reduces,smul_eq_zero];simp [genuine]

def disc (κ v f:ℝ) := v^4-2*κ^2*f
def plus (κ v f:ℝ) := (-v^2+Real.sqrt (disc κ v f))/(2*κ)
def minus (κ v f:ℝ) := (-v^2-Real.sqrt (disc κ v f))/(2*κ)

theorem discriminant {κ:ℝ} (h:κ≠0) (v f b:ℝ) :
    residual κ v (f • frame) (b • frame)=0 ↔ (2*κ*b+v^2)^2=disc κ v f := by
  rw [stationary,disc]
  constructor
  · intro e;linear_combination 2*κ*e
  · intro e
    have z:κ*(2*v^2*b+κ*(f+2*b^2))=0:=by linear_combination e/2
    exact (mul_eq_zero.mp z).resolve_left h

theorem roots {κ:ℝ} (h:κ≠0) {v f:ℝ} (d:0≤disc κ v f) (b:ℝ) :
    residual κ v (f • frame) (b • frame)=0 ↔ b=plus κ v f ∨ b=minus κ v f := by
  rw [discriminant h,← Real.sq_sqrt d,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (e|e)
    · left;unfold plus;field_simp [h];linarith
    · right;unfold minus;field_simp [h];linarith
  · rintro (rfl|rfl)
    · left;unfold plus;field_simp [h];ring
    · right;unfold minus;field_simp [h];ring

theorem excluded {κ:ℝ} (h:κ≠0) {v f:ℝ} (d:disc κ v f<0) (b:ℝ) :
    residual κ v (f • frame) (b • frame)≠0 := by
  intro E;have G:=(discriminant h _ _ _).mp E;nlinarith [sq_nonneg (2*κ*b+v^2)]

theorem collision {κ:ℝ} (h:κ≠0) {v f:ℝ} (d:0≤disc κ v f) :
    plus κ v f=minus κ v f ↔ disc κ v f=0 := by
  unfold plus minus;constructor
  · intro e
    have E:= (div_left_inj' (mul_ne_zero (by norm_num) h)).mp e
    have z:Real.sqrt (disc κ v f)=0:=by linarith
    nlinarith [Real.sq_sqrt d]
  · intro e;simp [e]

theorem regular_form {κ v f:ℝ} (h:κ≠0) (v0:v≠0) (d:0≤disc κ v f) :
    plus κ v f= -κ*f/(v^2+Real.sqrt (disc κ v f)) := by
  have p:0<v^2+Real.sqrt (disc κ v f):=by positivity
  unfold plus;field_simp [h,p.ne']
  have D:=Real.sq_sqrt d;unfold disc at D ⊢;linear_combination D

theorem at_zero {κ v:ℝ} (h:κ≠0) :
    plus κ v 0=0 ∧ minus κ v 0= -v^2/κ := by
  have s:Real.sqrt (disc κ v 0)=v^2:=by
    rw [disc,mul_zero,sub_zero,show v^4=(v^2)^2 by ring,Real.sqrt_sq (sq_nonneg v)]
  rw [plus,minus,s];constructor <;> field_simp [h] <;> ring

/-- The Gaussian answer is not either branch at this ordinary
nonzero curvature; no numerical approximation is used. -/
theorem sample : (residual 1 1 ((3/8:ℝ) • frame) ((-1/4:ℝ) • frame)=0) ∧
    residual 1 1 ((3/8:ℝ) • frame) ((-3/4:ℝ) • frame)=0 ∧
    residual 1 1 ((3/8:ℝ) • frame) ((-3/16:ℝ) • frame)≠0 := by
  refine ⟨(stationary _ _ _ _).mpr (by norm_num),(stationary _ _ _ _).mpr (by norm_num),?_⟩
  intro e;have t:=(stationary _ _ _ _).mp e;norm_num at t

end AdS4CFT3.D4VacuumSU2AuxiliaryBranches
#print axioms AdS4CFT3.D4VacuumSU2AuxiliaryBranches.roots
#print axioms AdS4CFT3.D4VacuumSU2AuxiliaryBranches.sample
