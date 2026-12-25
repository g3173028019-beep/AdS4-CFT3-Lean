import AdS4CFT3.D4VacuumAuxiliaryMaxwell

/-! # Nonlinear auxiliary field equation and the commuting-curvature test

Retain the cubic auxiliary interaction in the opposite-level CS
difference at the occupied stack (spacetime divergence separately
identified). Vary actual unrestricted compact anti-Hermitian
color matrices. The often-used Gaussian elimination solves the
full auxiliary equation **if and only if the three curvature-dual
matrices commute**, for nonzero level coefficient and VEV. This
holds at all finite ranks, without diagonalizing the curvature. -/
noncomputable section
namespace AdS4CFT3.D4VacuumNonabelianAuxiliary
open Matrix Complex
open ABJM (ColorMatrix)
open D4VacuumEnhancedCommutators (comm)
open D4VacuumCSTransgression (One I3 cyclic alternating)
open D4VacuumHiggsGaugeMetric
open D4VacuumAuxiliaryMaxwell (quadratic cubic maxwell stationaryB)
def mixed {n : ℕ} (H B : One n) := (cyclic fun i j k=>alternating (H i) (B j) (B k)).re
def magnetic {n : ℕ} (B : One n) : One n :=
  ![comm (B 1) (B 2),comm (B 2) (B 0),comm (B 0) (B 1)]
def bulk {n : ℕ} (κ v:ℝ) (F B:One n) :=quadratic κ v F B+4*κ*cubic B
def residual {n : ℕ} (κ v:ℝ) (F B:One n) :=(2*v^2) • B+κ • (F+magnetic B)

theorem alt_scale_l {n : ℕ} (r:ℝ) (A B C:ColorMatrix n) :
    alternating (r • A) B C=(r:ℂ)*alternating A B C := by
  simp [alternating,D4VacuumCSTransgression.pair,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]
theorem alt_scale_m {n : ℕ} (r:ℝ) (A B C:ColorMatrix n) :
    alternating A (r • B) C=(r:ℂ)*alternating A B C := by
  rw [D4VacuumCSTransgression.alt_cycle2,alt_scale_l,D4VacuumCSTransgression.alt_cycle B]
theorem alt_scale_r {n : ℕ} (r:ℝ) (A B C:ColorMatrix n) :
    alternating A B (r • C)=(r:ℂ)*alternating A B C := by
  rw [D4VacuumCSTransgression.alt_cycle,alt_scale_l,D4VacuumCSTransgression.alt_cycle2 C]

theorem cubic_scale {n : ℕ} (r:ℝ) (B:One n) : cubic (r • B)=r^3*cubic B := by
  simp only [cubic,Pi.smul_apply,alt_scale_l,alt_scale_m,alt_scale_r,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero];ring

theorem cubic_along {n : ℕ} (B H:One n) (t:ℝ) :
    cubic (B+t • H)=cubic B+t*mixed H B+t^2*mixed B H+t^3*cubic H := by
  simp only [cubic,mixed,cyclic,Pi.add_apply,Pi.smul_apply,D4VacuumCSTransgression.alt_add_l,
    D4VacuumCSTransgression.alt_add_m,D4VacuumCSTransgression.alt_add_r,alt_scale_l,alt_scale_m,
    alt_scale_r,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re]
  simp only [D4VacuumCSTransgression.alt_cycle,D4VacuumCSTransgression.alt_cycle2];ring

theorem cubic_deriv {n : ℕ} (B H:One n) :
    deriv (fun t:ℝ=>cubic (B+t • H)) 0=mixed H B := by
  rw [funext (cubic_along B H)]
  have d:=((hasDerivAt_id' (0:ℝ)).mul_const (mixed H B)).const_add (cubic B)
  have q:=(hasDerivAt_pow 2 (0:ℝ)).mul_const (mixed B H)
  have s:=(hasDerivAt_pow 3 (0:ℝ)).mul_const (cubic H)
  simpa [Pi.add_def] using ((d.add q).add s).deriv

theorem mixed_skew {n : ℕ} {H:One n} (h:Skew H) (B:One n) : mixed H B= -dot3 H (magnetic B) := by
  simp only [mixed,cyclic,alternating,D4VacuumCSTransgression.pair,dot3,Fin.sum_univ_three,hs,
    h 0,h 1,h 2,neg_mul,Matrix.trace_neg,Complex.neg_re,Complex.add_re,
    show magnetic B 0=comm (B 1) (B 2) from rfl,show magnetic B 1=comm (B 2) (B 0) from rfl,
    show magnetic B 2=comm (B 0) (B 1) from rfl];ring

theorem magnetic_skew {n : ℕ} {B:One n} (h:Skew B) : Skew (magnetic B) := by
  have C (i j:I3):star (comm (B i) (B j))= -comm (B i) (B j):=by
    simp [D4VacuumEnhancedCommutators.comm,h i,h j]
  intro i;fin_cases i
  · exact C 1 2
  · exact C 2 0
  · exact C 0 1

theorem residual_skew {n : ℕ} (κ v:ℝ) {F B:One n} (f:Skew F) (b:Skew B) : Skew (residual κ v F B) := by
  intro i;simp only [residual,Pi.add_apply,Pi.smul_apply,star_add,star_smul,star_trivial,
    f i,b i,magnetic_skew b i,smul_neg,← neg_add]

theorem equation {n : ℕ} (κ v:ℝ) (F B H:One n) (h:Skew H) :
    deriv (fun t:ℝ=>bulk κ v F (B+t • H)) 0= -4*dot3 (residual κ v F B) H := by
  have Q:=funext (D4VacuumAuxiliaryMaxwell.energy_along κ v F B H)
  have K:=funext (cubic_along B H)
  have q:DifferentiableAt ℝ (fun t:ℝ=>quadratic κ v F (B+t • H)) 0:=by rw [Q];fun_prop
  have c:DifferentiableAt ℝ (fun t:ℝ=>cubic (B+t • H)) 0:=by rw [K];fun_prop
  have d:=q.hasDerivAt.add (c.hasDerivAt.const_mul (4*κ))
  have result:=d.deriv
  rw [D4VacuumAuxiliaryMaxwell.derivative,cubic_deriv,mixed_skew h] at result
  unfold bulk
  rw [show (fun t:ℝ=>quadratic κ v F (B+t • H)+4*κ*cubic (B+t • H))=
    (fun t=>quadratic κ v F (B+t • H))+(fun t=>4*κ*cubic (B+t • H)) from rfl,result]
  simp only [residual,dot3_add_l,dot3_scale_l,symm3 H F,symm3 H (magnetic B)]
  ring

theorem stationary_iff {n : ℕ} (κ v:ℝ) {F B:One n} (f:Skew F) (b:Skew B) :
    (∀ H,Skew H → deriv (fun t:ℝ=>bulk κ v F (B+t • H)) 0=0) ↔ residual κ v F B=0 := by
  constructor
  · intro E
    have z:=E _ (residual_skew κ v f b)
    rw [equation _ _ _ _ _ (residual_skew κ v f b),self3] at z
    exact (norm_zero _).mp (by linarith)
  · intro z H h;rw [equation _ _ _ _ _ h,z];simp [dot3,hs]

theorem magnetic_scale {n : ℕ} (r:ℝ) (B:One n) : magnetic (r • B)=r^2 • magnetic B := by
  have C (i j:I3):comm (r • B i) (r • B j)=r^2 • comm (B i) (B j):=by
    simp only [D4VacuumEnhancedCommutators.comm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,smul_sub]
  funext i;fin_cases i
  · exact C 1 2
  · exact C 2 0
  · exact C 0 1

theorem gaussian_defect {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F:One n) :
    residual κ v F (stationaryB κ v F)= (κ^3/(4*v^4)) • magnetic F := by
  simp only [residual,stationaryB,magnetic_scale,smul_smul,smul_add]
  have s:2*v^2 * -(κ/(2*v^2))= -κ:=by field_simp [h]
  rw [s,neg_smul,← add_assoc,neg_add_cancel,zero_add]
  congr 1;ring

theorem gaussian_exact {n : ℕ} {κ v:ℝ} (k:κ≠0) (h:v≠0) (F:One n) :
    residual κ v F (stationaryB κ v F)=0 ↔ magnetic F=0 := by
  rw [gaussian_defect κ h,smul_eq_zero];simp [k,h]

theorem commuting_iff {n : ℕ} (F:One n) : magnetic F=0 ↔ ∀ i j,Commute (F i) (F j) := by
  constructor
  · intro e
    have A:Commute (F 1) (F 2):=(D4VacuumEnhancedCommutators.comm_zero ..).mp (congrFun e 0)
    have B:Commute (F 2) (F 0):=(D4VacuumEnhancedCommutators.comm_zero ..).mp (congrFun e 1)
    have C:Commute (F 0) (F 1):=(D4VacuumEnhancedCommutators.comm_zero ..).mp (congrFun e 2)
    intro i j;fin_cases i <;> fin_cases j <;> first | exact Commute.refl _ | exact A | exact B | exact C | exact A.symm | exact B.symm | exact C.symm
  · intro H;funext i;fin_cases i
    · exact (D4VacuumEnhancedCommutators.comm_zero ..).mpr (H 1 2)
    · exact (D4VacuumEnhancedCommutators.comm_zero ..).mpr (H 2 0)
    · exact (D4VacuumEnhancedCommutators.comm_zero ..).mpr (H 0 1)

theorem cubic_correction {n : ℕ} (κ:ℝ) {v:ℝ} (h:v≠0) (F:One n) :
    bulk κ v F (stationaryB κ v F)=maxwell κ v F-κ^4/(2*v^6)*cubic F := by
  rw [bulk,D4VacuumAuxiliaryMaxwell.value κ h,stationaryB,cubic_scale];ring

end AdS4CFT3.D4VacuumNonabelianAuxiliary
#print axioms AdS4CFT3.D4VacuumNonabelianAuxiliary.stationary_iff
#print axioms AdS4CFT3.D4VacuumNonabelianAuxiliary.gaussian_exact
