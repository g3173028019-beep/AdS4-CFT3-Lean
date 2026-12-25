import AdS4CFT3.ABJM

/-! # Linearizing the genuine finite-rank ABJM sextic potential

The archived finite-N potential is a squared norm of the projected
hermitian three-bracket. We retain its actual scalar matrices and its
antilinear slot, and expand the full bracket on Y+tZ over real t.
The trace projection has no kernel on three-index tensors in four
flavors (with the normalization 2Υ). Consequently the positive
quadratic variation at a vacuum is zero exactly when the full
linearized three-bracket vanishes, not merely one trace equation.
No assumption of diagonal *fluctuations* is made. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMatterVariation
open Matrix
open ABJM (ColorMatrix threeBracket normalizedPotential hilbertSchmidtSq twiceUpsilon)
abbrev F := Fin 4
abbrev Field (n : ℕ) := F→ColorMatrix n
abbrev Tensor (n : ℕ) := F→F→F→ColorMatrix n

def raw {n : ℕ} (Y : Field n) : Tensor n := fun b c d=>threeBracket (Y c) (Y d) (Y b)

def tangent {n : ℕ} (Y Z : Field n) : Tensor n := fun b c d=>
  threeBracket (Z c) (Y d) (Y b)+threeBracket (Y c) (Z d) (Y b)+threeBracket (Y c) (Y d) (Z b)

def trace {n : ℕ} (T : Tensor n) (d : F) := ∑ b,T b b d

def component {n : ℕ} (T : Tensor n) (b c d : F) :=
  2 • T b c d-(if b=c then trace T d else 0)+(if b=d then trace T c else 0)

def project (n : ℕ) : Tensor n→ₗ[ℝ]Tensor n where
  toFun:=component
  map_add' A B:=by
    have tr (i : F):trace (A+B) i=trace A i+trace B i:=by
      simp only [trace,Pi.add_apply,Finset.sum_add_distrib]
    funext b c d
    change component (A+B) b c d=component A b c d+component B b c d
    simp only [component,tr,Pi.add_apply,two_nsmul];split_ifs <;> abel
  map_smul' a T:=by
    have tr (i : F):trace (a • T) i=a • trace T i:=by
      simp only [trace,Pi.smul_apply,Finset.smul_sum]
    funext b c d
    change component (a • T) b c d=a • component T b c d
    simp only [component,tr,Pi.smul_apply,two_nsmul];split_ifs <;> simp [smul_sub,smul_add]

theorem actual_tensor {n : ℕ} (Y : Field n) (b c d : F) :
    project n (raw Y) b c d=twiceUpsilon Y b c d := rfl

theorem contraction {n : ℕ} (T : Tensor n) (d : F) :
    (∑ b,project n T b b d)= -trace T d := by
  change (∑ b,component T b b d)=_
  simp only [component,ite_true,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_ite_eq',Finset.mem_univ]
  change 2 • trace T d-4 • trace T d+trace T d=_
  abel

theorem projected_zero {n : ℕ} (T : Tensor n) : project n T=0 ↔ T=0 := by
  constructor
  · intro h
    have tr (d : F):trace T d=0:=by
      have e:=contraction T d;rw [h] at e;simpa using e.symm
    funext b c d
    have e:=congrFun (congrFun (congrFun h b) c) d
    change component T b c d=0 at e
    simp only [component,tr,ite_self,sub_zero,add_zero,two_nsmul] at e
    change T b c d=0
    ext i j
    have z:=congrFun (congrFun e i) j
    change T b c d i j+T b c d i j=0 at z
    change T b c d i j=0
    linear_combination z/2
  · rintro rfl;exact map_zero _

/-- Exact cubic expansion, not a truncated formal ansatz. The
coefficient of t² is the linearization with background/variation
interchanged. -/
theorem cubic {n : ℕ} (Y Z : Field n) (t : ℝ) :
    raw (Y+t • Z)=raw Y+t • tangent Y Z+t^2 • tangent Z Y+t^3 • raw Z := by
  funext b c d
  simp only [raw,tangent,Pi.add_apply,Pi.smul_apply,threeBracket,star_add,star_smul,star_trivial,
    add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub]
  module

theorem actual_expansion {n : ℕ} (Y Z : Field n) (t : ℝ) :
    project n (raw (Y+t • Z))=project n (raw Y)+t • project n (tangent Y Z)+
      t^2 • project n (tangent Z Y)+t^3 • project n (raw Z) := by
  rw [cubic];simp

theorem raw_zero {n : ℕ} (Y : Field n) : normalizedPotential Y=0 ↔ raw Y=0 := by
  rw [ABJM.potential_zero_iff_triples];constructor
  · intro h;funext b c d;exact h c d b
  · intro h c d b;exact congrFun (congrFun (congrFun h b) c) d

def size {n : ℕ} (T : Tensor n) : ℝ :=
  ∑ b,∑ c,∑ d,hilbertSchmidtSq (T b c d)

theorem actual_potential {n : ℕ} (Y : Field n) :
    normalizedPotential Y=size (project n (raw Y)) := rfl

theorem size_nonnegative {n : ℕ} (T : Tensor n) : 0≤size T :=
  Finset.sum_nonneg fun b _=>Finset.sum_nonneg fun c _=>Finset.sum_nonneg fun d _=>
    ABJM.hilbertSchmidtSq_nonneg (T b c d)

theorem size_zero {n : ℕ} (T : Tensor n) : size T=0 ↔ T=0 := by
  constructor
  · intro h;funext b c d
    change T b c d=0
    apply (ABJM.hilbertSchmidtSq_eq_zero_iff _).mp
    have hb:=(Finset.sum_eq_zero_iff_of_nonneg (fun b _=>Finset.sum_nonneg fun c _=>
      Finset.sum_nonneg fun d _=>ABJM.hilbertSchmidtSq_nonneg (T b c d))).mp h b (Finset.mem_univ b)
    have hc:=(Finset.sum_eq_zero_iff_of_nonneg (fun c _=>Finset.sum_nonneg
      fun d _=>ABJM.hilbertSchmidtSq_nonneg (T b c d))).mp hb c (Finset.mem_univ c)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _=>ABJM.hilbertSchmidtSq_nonneg _)).mp hc d (Finset.mem_univ d)
  · rintro rfl;simp [size,hilbertSchmidtSq]

def quadratic {n : ℕ} (Y Z : Field n) := size (project n (tangent Y Z))

theorem quadratic_zero {n : ℕ} (Y Z : Field n) : quadratic Y Z=0 ↔ tangent Y Z=0 := by
  rw [quadratic,size_zero,projected_zero]

theorem size_smul {n : ℕ} (t : ℝ) (T : Tensor n) : size (t • T)=t^2*size T := by
  simp [size,hilbertSchmidtSq,Finset.mul_sum,Complex.real_smul,Complex.normSq_mul,
    pow_two,Complex.normSq_ofReal]

/-- A factorization of the actual finite-rank potential valid for
every t, even at t=0 and at singular vacuum strata. -/
theorem vacuum_factorization {n : ℕ} {Y : Field n} (v : normalizedPotential Y=0) (Z : Field n) (t : ℝ) :
    normalizedPotential (Y+t • Z)=t^2*size (project n (tangent Y Z)+
      t • project n (tangent Z Y)+t^2 • project n (raw Z)) := by
  rw [actual_potential,actual_expansion,(raw_zero Y).mp v,map_zero,zero_add,← size_smul]
  congr 1
  simp only [smul_add,smul_smul]
  rw [← pow_two,← pow_succ']

end AdS4CFT3.D4VacuumMatterVariation
#print axioms AdS4CFT3.D4VacuumMatterVariation.vacuum_factorization
#print axioms AdS4CFT3.D4VacuumMatterVariation.quadratic_zero
