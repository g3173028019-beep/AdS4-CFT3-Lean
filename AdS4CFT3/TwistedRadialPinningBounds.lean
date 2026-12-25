import AdS4CFT3.TwistedCollectiveCompliance
/-!
# Uniform radial coercivity from one angular bulk site

For the paired Hessian the Schur block is L + B A⁻¹ Bᵀ, where L is a
radial graph Laplacian. A wall pole can make some diagonal entries of A
exponential in the rank: a global bound on A is the wrong criterion.
Instead use just one bulk site b at which A_bb and the squared norm of
B's column are controlled. The column sum Bᵀ1=k1 pins the collective
translation, while a connected radial comparison controls fluctuations
from an arbitrary root a. Every estimate is quantitative and applies
to noncommuting blocks.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset CollectiveCompliance
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sqMass (x : ι→ℝ) : ℝ := ∑ i,x i^2

def anchored (a : ι) (x : ι→ℝ) : ι→ℝ := fun i => x i-x a

def columnMass (B : Matrix ι ι ℝ) (b : ι) : ℝ := ∑ j,(B j b)^2

def schur (L B A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  L+B*A⁻¹*B.transpose

def energy (L : Matrix ι ι ℝ) (x : ι→ℝ) : ℝ := x ⬝ᵥ (L *ᵥ x)

theorem schur_energy (L B A : Matrix ι ι ℝ) (x : ι→ℝ) :
    energy (schur L B A) x = energy L x + compliance A (B.transpose *ᵥ x) := by
  rw [energy,schur,Matrix.add_mulVec,dotProduct_add,←Matrix.mulVec_mulVec,
    ←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x B]
  simp only [energy,compliance,Matrix.mulVec_transpose]

theorem compliance_nonnegative (A : Matrix ι ι ℝ) (hA : A.PosDef) (q : ι→ℝ) :
    0≤compliance A q := by
  simpa [compliance] using hA.inv.posSemidef.dotProduct_mulVec_nonneg q

theorem anchor_mass_upper (a : ι) (x : ι→ℝ) :
    sqMass x ≤ 2*sqMass (anchored a x)+2*(Fintype.card ι:ℝ)*(x a)^2 := by
  calc
    sqMass x ≤ ∑ j,(2*(anchored a x j)^2+2*(x a)^2) := by
      exact sum_le_sum fun j _ => by dsimp [anchored]; nlinarith [sq_nonneg (x j-2*x a)]
    _ = _ := by simp [sqMass,sum_add_distrib,←Finset.mul_sum]; ring

theorem column_cauchy (B : Matrix ι ι ℝ) (b : ι) (x : ι→ℝ) :
    ((B.transpose *ᵥ x) b)^2 ≤ columnMass B b*sqMass x := by
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => B j b) x

theorem column_split (B : Matrix ι ι ℝ) (a b : ι) (x : ι→ℝ) (k : ℝ)
    (charge : ∑ j,B j b=k) :
    (B.transpose *ᵥ x) b = k*x a + (B.transpose *ᵥ anchored a x) b := by
  simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,anchored,mul_sub,
    sum_sub_distrib,←Finset.sum_mul,charge]
  ring

/-- The exact coercivity constant uses *one* angular diagonal. The
anchor a of the graph comparison need not equal the good angular site b. -/
def pinningCost (N : ℕ) (k C D M : ℝ) : ℝ :=
  2*C + 4*(N:ℝ)/k^2*(D+M*C)

theorem one_site_coercivity (L B A : Matrix ι ι ℝ) (hA : A.PosDef)
    (a b : ι) {k C : ℝ} (hk : k≠0) (hC : 0≤C) (charge : ∑ j,B j b=k)
    (hL : ∀ x,0≤energy L x) (gap : ∀ x,sqMass (anchored a x)≤C*energy L x)
    (x : ι→ℝ) :
    sqMass x ≤ pinningCost (Fintype.card ι) k C (A b b) (columnMass B b) *
      energy (schur L B A) x := by
  let m := (B.transpose *ᵥ x) b
  let r := (B.transpose *ᵥ anchored a x) b
  let E := energy (schur L B A) x
  let D := A b b
  let M := columnMass B b
  have sp : m=k*x a+r := column_split B a b x k charge
  have M0 : 0≤M := sum_nonneg fun _ _ => sq_nonneg _
  have D0 : 0≤D := by
    have pos : 0<A b b := hA.diag_pos
    simpa [D] using pos.le
  have lE : energy L x ≤ E := by
    change _ ≤ energy (schur L B A) x
    rw [schur_energy]
    exact le_add_of_nonneg_right (compliance_nonnegative _ hA _)
  have cE : compliance A (B.transpose *ᵥ x) ≤ E := by
    change _ ≤ energy (schur L B A) x
    rw [schur_energy]; exact le_add_of_nonneg_left (hL x)
  have mass : sqMass (anchored a x) ≤ C*E := (gap _).trans (by gcongr)
  have r2 : r^2 ≤ M*(C*E) := (column_cauchy B b _).trans (mul_le_mul_of_nonneg_left mass M0)
  have m2 : m^2 ≤ D*E := (single_site_lower hA (B.transpose *ᵥ x) b).trans
    (mul_le_mul_of_nonneg_left cE D0)
  have k2 : k^2*(x a)^2 ≤ 2*(D+M*C)*E := by
    rw [←mul_pow,show k*x a=m-r by linarith only [sp]]
    nlinarith only [m2,r2,sq_nonneg (m+r)]
  have xa : (x a)^2 ≤ (2*(D+M*C)*E)/k^2 :=
    (le_div_iff₀ (sq_pos_of_ne_zero hk)).2 (by simpa [mul_comm] using k2)
  calc
    _ ≤ 2*sqMass (anchored a x)+2*(Fintype.card ι:ℝ)*(x a)^2 := anchor_mass_upper a x
    _ ≤ 2*(C*E)+2*(Fintype.card ι:ℝ)*((2*(D+M*C)*E)/k^2) := by gcongr
    _ = _ := by dsimp only [pinningCost,D,M,E];ring

theorem angular_floor_upper (A : Matrix ι ι ℝ) (hA : A.PosDef) {u : ℝ}
    (hu : 0<u) (floor : ∀ z,u*sqMass z≤energy A z) (q : ι→ℝ) :
    compliance A q ≤ sqMass q/u := by
  have H := diagonal_upper hA (fun _ => u) (fun _ => hu)
    (fun z => by simpa [energy,sqMass,←Finset.mul_sum] using floor z) q
  simpa [sqMass,Finset.sum_div] using H

theorem schur_upper (L B A : Matrix ι ι ℝ) (hA : A.PosDef) {u U : ℝ}
    (hu : 0<u) (floor : ∀ z,u*sqMass z≤energy A z)
    (upper : ∀ x,energy L x≤U*sqMass x) (x : ι→ℝ) :
    energy (schur L B A) x ≤ (U+(∑ b,columnMass B b)/u)*sqMass x := by
  have m : sqMass (B.transpose *ᵥ x) ≤ (∑ b,columnMass B b)*sqMass x := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun b _ => column_cauchy B b x
  have ac := (angular_floor_upper A hA hu floor (B.transpose *ᵥ x)).trans
    (div_le_div_of_nonneg_right m hu.le)
  rw [schur_energy]
  calc
    _ ≤ U*sqMass x + ((∑ b,columnMass B b)*sqMass x)/u := add_le_add (upper x) ac
    _ = _ := by ring

#print axioms one_site_coercivity
#print axioms schur_upper
end AdS4CFT3.Twisted.RadialPinning
