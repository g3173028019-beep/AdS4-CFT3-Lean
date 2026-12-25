import AdS4CFT3.D4CollectiveHiggsGram

/-! # Off-diagonal gauge kinetic pencil and its exceptional phase fiber

Vary the actual diagonal ABJM scalar matrices along independent
left/right off-diagonal anti-Hermitian generators. Their squared
kinetic norm determines the Hermitian 2×2 Higgs matrix H, with no
assumed mass formula. Multiplication by the CS sign matrix
J=diag(1,-1) yields (J H)²=Δ I for the same invariant Δ appearing
in the Berenstein–Trancanelli perturbative mass polynomial. On
the nonzero Hopf-phase locus J H is a *nonzero nilpotent*, not the
zero matrix. Squaring the first-order pencil cannot be used to
infer two independent massless polarizations there. The physical
normalization/curvature shift of the scalar spectrum is a
separate standard input; no interacting pole is asserted. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveHiggsPencil
open Matrix Complex
open D4CollectiveSupercurrentColor (F Color)
open D4CollectiveCSDiagonalVacua (V vacuum mixingWitness aligned)
open D4CollectiveCurvatureWard (act)
open D4CollectiveHiggsGram (gap radius overlap star_norm)

def total (a b : V) := radius a+radius b
def matrix (a b : V) : Color :=
  !![(total a b:ℂ), -2*star (overlap a b); -2*overlap a b,(total a b:ℂ)]
def csSign : Color := !![1,0;0,-1]
def pencil (a b : V) := csSign*matrix a b

/-- Direct Hilbert-Schmidt norm of the broken-gauge variation. -/
def tangent (a b : V) (u w : ℂ) (i : F) :=
  act (mixingWitness u) (mixingWitness w) (vacuum a b i)

theorem tangent_block (a b : V) (u w : ℂ) (i : F) :
    tangent a b u w i=!![0,u*b i-a i*w; -(star u*a i-b i*star w),0] := by
  ext j k
  simp only [tangent,act,vacuum,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases j <;> fin_cases k <;> simp [mixingWitness] <;> ring

def energy (a b : V) (u w : ℂ) : ℝ :=
  ∑ i,(normSq (u*b i-a i*w)+normSq (star u*a i-b i*star w))

theorem energy_is_norm (a b : V) (u w : ℂ) :
    (energy a b u w:ℂ)=∑ i,((tangent a b u w i).conjTranspose*tangent a b u w i).trace := by
  unfold energy;push_cast;apply Finset.sum_congr rfl;intro i _
  rw [tangent_block]
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Matrix.conjTranspose_apply,star_norm];ring

theorem energy_nonneg (a b : V) (u w : ℂ) : 0≤energy a b u w :=
  Finset.sum_nonneg fun i _=>add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem hessian (a b : V) (u w : ℂ) :
    (energy a b u w:ℂ)=star u*((matrix a b) 0 0*u+(matrix a b) 0 1*w)+
      star w*((matrix a b) 1 0*u+(matrix a b) 1 1*w) := by
  simp [energy,matrix,total,radius,overlap,Fin.sum_univ_four,star_norm]
  ring

theorem hermitian (a b : V) : (matrix a b).conjTranspose=matrix a b := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [matrix,Matrix.conjTranspose_apply]

theorem pencil_block (a b : V) : pencil a b=
    !![(total a b:ℂ),-2*star (overlap a b);2*overlap a b,-(total a b:ℂ)] := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [pencil,csSign,matrix,Matrix.mul_apply,Fin.sum_univ_two]

theorem det_hessian (a b : V) : (matrix a b).det=(gap a b:ℂ) := by
  simp [Matrix.det_fin_two,matrix,gap,total,star_norm];ring

theorem sign_square (a b : V) : pencil a b*pencil a b=(gap a b:ℂ) • (1:Color) := by
  rw [pencil_block];ext i j;fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,gap,total,star_norm] <;> ring

/-- Ordinary kinetic eigenvalues (not frequencies of the CS
first-order problem) and CS roots must not be interchanged. -/
theorem shifted_det (a b : V) (x : ℝ) :
    (matrix a b-(x:ℂ) • (1:Color)).det=
      (((x-total a b)-2*‖overlap a b‖)*((x-total a b)+2*‖overlap a b‖):ℝ) := by
  rw [show ((x-total a b)-2*‖overlap a b‖)*((x-total a b)+2*‖overlap a b‖)=
    (x-total a b)^2-4*normSq (overlap a b) by
      rw [Complex.normSq_eq_norm_sq];ring]
  simp [Matrix.det_fin_two,matrix,star_norm,smul_eq_mul];ring

theorem kinetic_roots (a b : V) (x : ℝ) : (matrix a b-(x:ℂ) • (1:Color)).det=0 ↔
    x=total a b+2*‖overlap a b‖ ∨ x=total a b-2*‖overlap a b‖ := by
  rw [shifted_det,Complex.ofReal_eq_zero,mul_eq_zero]
  constructor
  · rintro (h|h)
    · left;linarith
    · right;linarith
  · rintro (h|h)
    · left;linarith
    · right;linarith

theorem cs_det (a b : V) (z : ℂ) :
    (pencil a b-z • (1:Color)).det=z^2-(gap a b:ℂ) := by
  rw [pencil_block];simp [Matrix.det_fin_two,gap,total,star_norm,smul_eq_mul];ring

theorem cs_roots (a b : V) (z : ℂ) : (pencil a b-z • (1:Color)).det=0 ↔ z^2=gap a b := by
  rw [cs_det,sub_eq_zero]

theorem matrix_vanishes (a b : V) : pencil a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have q:=congrFun (congrFun h 0) 0
    have e:total a b=0:=by simpa [pencil_block] using q
    have A:=D4CollectiveHiggsGram.radius_nonnegative a
    have B:=D4CollectiveHiggsGram.radius_nonnegative b
    unfold total at e
    exact ⟨(D4CollectiveHiggsGram.radius_zero a).mp (by linarith),
      (D4CollectiveHiggsGram.radius_zero b).mp (by linarith)⟩
  · rintro ⟨rfl,rfl⟩;ext i j;fin_cases i <;> fin_cases j <;> simp [pencil_block,total,radius,overlap]

theorem exactly_nilpotent (a b : V) : pencil a b*pencil a b=0 ↔ aligned a b := by
  rw [sign_square,← D4CollectiveHiggsGram.signature]
  constructor
  · intro h;have e:=congrFun (congrFun h 0) 0
    simpa using e
  · intro h;rw [h];simp

theorem overlap_aligned {a b : V} {c : ℂ} (h : ∀ i,b i=c*a i) :
    overlap a b=c*(radius a:ℂ) := by
  unfold overlap radius
  simp only [h,Complex.ofReal_sum,star_norm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem nilpotent_action {a b : V} {c : ℂ} (e : star c*c=1) (h : ∀ i,b i=c*a i)
    (u w : ℂ) :
    pencil a b*ᵥ![u,w]=(2*(radius a:ℂ)*(u-star c*w)) • ![1,c] := by
  have n:normSq c=1:=by
    apply Complex.ofReal_injective;rw [star_norm,e];norm_num
  have rb:radius b=radius a:=by
    rw [show b=fun i=>c*a i from funext h,D4CollectiveHiggsGram.homogeneous_radius,n,one_mul]
  rw [pencil_block,overlap_aligned h]
  funext i;fin_cases i <;> simp [total,rb,Matrix.mulVec,dotProduct,Fin.sum_univ_two,smul_eq_mul]
  · ring
  · change (starRingEnd ℂ) c*c=1 at e
    linear_combination 2*(radius a:ℂ)*w*e

end AdS4CFT3.D4CollectiveHiggsPencil
#print axioms AdS4CFT3.D4CollectiveHiggsPencil.hessian
#print axioms AdS4CFT3.D4CollectiveHiggsPencil.sign_square
#print axioms AdS4CFT3.D4CollectiveHiggsPencil.nilpotent_action
