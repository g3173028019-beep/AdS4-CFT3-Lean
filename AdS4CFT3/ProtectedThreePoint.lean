import AdS4CFT3.BoundaryLegendre
import AdS4CFT3.StarTriangle
import AdS4CFT3.STUContact

/-! # A separated protected three-point function from the supersymmetric boundary cubic

The physical action and source convention are those of Freedman–Pilch–Pufu–Warner,
published JHEP 06 (2017) 053, §§2,8, doi:10.1007/JHEP06(2017)053. No scalar bulk
cubic vertex is inserted. The nonzero correlator comes from the finite SUSY
boundary term after alternate quantization. This is a classical supergravity
calculation for the N=8 stress multiplet, not a proof of finite-N duality. -/
namespace AdS4CFT3.ProtectedThreePoint
open CFT MeasureTheory Real BoundaryLegendre
noncomputable section
abbrev Mat := Matrix (Fin 8) (Fin 8) ℝ

/-- Real symmetric traceless polarizations of the 35_v operator. -/
structure Polar where
  val : Mat
  symm : val.IsSymm
  traceless : val.trace=0

def orient (X Y Z : Mat) := (X*Y*Z).trace+(X*Z*Y).trace

/-- Polarization of tr(A³), with all six mixed permutations included. -/
def polarized (X Y Z : Mat) := Matrix.trace ((X+Y+Z)^3-(X+Y)^3-(X+Z)^3-(Y+Z)^3+X^3+Y^3+Z^3)

theorem polarize (X Y Z : Mat) : polarized X Y Z=3*orient X Y Z := by
  have eqn : (X+Y+Z)^3-(X+Y)^3-(X+Z)^3-(Y+Z)^3+X^3+Y^3+Z^3 =
    X*Y*Z+X*Z*Y+Y*X*Z+Y*Z*X+Z*X*Y+Z*Y*X := by noncomm_ring
  rw [polarized,eqn]
  simp only [Matrix.trace_add,orient]
  linarith [Matrix.trace_mul_cycle X Y Z,Matrix.trace_mul_cycle Y Z X,
    Matrix.trace_mul_cycle X Z Y,Matrix.trace_mul_cycle Z Y X]

theorem scaled (u v w : ℝ) (X Y Z : Mat) :
    polarized (u • X) (v • Y) (w • Z)=3*(u*v*w)*orient X Y Z := by
  rw [polarize];simp only [orient,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul];ring

/-- The stated SUSY counterterm coefficient is physical input; its mixed
source response, Euclidean integrals and all combinatorial factors are derived. -/
def grav (L G : ℝ) := L^2/(8*π*G)
def leg (C : ℝ) (x a : E3) (X : Mat) := ((-2/C)*kernel x a) • X
def two (L G C : ℝ) (a b : E3) (X Y : Polar) :=
  grav L G/C^2*kernel a b*((X.val*Y.val).trace+(Y.val*X.val).trace)
def three (L G C : ℝ) (a b c : E3) (X Y Z : Polar) :=
  grav L G/(6*sqrt 2)*∫ x,polarized (leg C x a X.val) (leg C x b Y.val) (leg C x c Z.val)

def c₂ (L G C : ℝ) := L^2/(8*π^3*G*C^2)
def c₃ (L G C : ℝ) := -L^2/(16*sqrt 2*π^4*G*C^3)

theorem two_kernel {L G C : ℝ} (hG : G≠0) (hC : C≠0) {a b : E3} (hab : a≠b) (X Y : Polar) :
    two L G C a b X Y = c₂ L G C*(X.val*Y.val).trace/dist a b^2 := by
  rw [two,Matrix.trace_mul_comm Y.val X.val];unfold grav kernel c₂
  field_simp [hG,hC,pi_pos.ne',(dist_pos.mpr hab).ne'] <;> ring

theorem mixed_density (C : ℝ) (a b c x : E3) (X Y Z : Mat) :
    polarized (leg C x a X) (leg C x b Y) (leg C x c Z) =
      (3*(-2/C)^3/(2*π^2)^3*orient X Y Z)*StarTriangle.triple a b c x := by
  unfold leg;rw [scaled]
  simp only [kernel,StarTriangle.triple,div_eq_mul_inv,mul_inv_rev,←inv_pow]
  ring

theorem integrable_density {C : ℝ} {a b c : E3} (hab : a≠b) (hbc : b≠c) (hca : c≠a) (X Y Z : Mat) :
    Integrable (fun x=>polarized (leg C x a X) (leg C x b Y) (leg C x c Z)) := by
  simp_rw [mixed_density];exact (StarTriangle.integrable hab hbc hca).const_mul _

/-- Separated-point, properly tensor-polarized correlator. This is obtained
from the actual boundary integral, not from the conformal Ward shape. -/
theorem three_kernel {L G C : ℝ} (hG : G≠0) (hC : C≠0) {a b c : E3}
    (hab : a≠b) (hbc : b≠c) (hca : c≠a) (X Y Z : Polar) :
    three L G C a b c X Y Z = c₃ L G C*orient X.val Y.val Z.val/StarTriangle.edges a b c := by
  unfold three
  simp_rw [mixed_density]
  rw [integral_const_mul,StarTriangle.integral hab hbc hca]
  unfold grav c₃
  have he : StarTriangle.edges a b c≠0 := by exact mul_ne_zero (mul_ne_zero (dist_pos.mpr hab).ne' (dist_pos.mpr hbc).ne') (dist_pos.mpr hca).ne'
  field_simp [pi_pos.ne',hG,hC,he,show sqrt 2≠0 by positivity] <;>ring

/-- The Ward invariant does not depend on how the alternate source was scaled. -/
theorem ward_ratio {L G C : ℝ} (hL : L≠0) (hG : G≠0) (hC : C≠0) :
    (c₃ L G C)^2/(c₂ L G C)^3=32/STUContact.bootstrapCT L G := by
  unfold c₃ c₂ STUContact.bootstrapCT Stress.central
  field_simp [pi_pos.ne',hL,hG,hC,show sqrt 2≠0 by positivity]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

def canonicalC : ℝ := -1/sqrt 2
theorem canonicalC_ne : canonicalC≠0 := by unfold canonicalC;positivity

/-- In the physical source convention C=-1/√2 these are exactly the boundary
stress-multiplet coefficients (published eqs. 2.23, 2.26–2.27). -/
theorem canonical {L G : ℝ} (hG : G≠0) :
    c₂ L G canonicalC=STUContact.bootstrapCT L G/(128*π^2) ∧
    c₃ L G canonicalC=STUContact.bootstrapCT L G/(256*π^3) := by
  unfold c₂ c₃ canonicalC STUContact.bootstrapCT Stress.central
  constructor <;> field_simp [pi_pos.ne',hG,show sqrt 2≠0 by positivity] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

/-- For N=8 ABJM (k=1,2), flux-quantized classical coefficients. The
gravitation-side computation retains k explicitly; it does not assert enhanced
N=8 symmetry for other k or compare a finite-N local CFT with tree gravity. -/
theorem flux_normalized {k N : ℕ} {R ell : ℝ} (hk : 0<k) (hR : 0<R) (he : 0<ell)
    (hf : (6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N) :
    let L:=R/2;let G:=Gravity.reducedNewton ell R k
    c₂ L G canonicalC=sqrt (2*(k:ℝ)*(N:ℝ)^3)/(6*π^3) ∧
    c₃ L G canonicalC=sqrt (2*(k:ℝ)*(N:ℝ)^3)/(12*π^4) := by
  dsimp only
  rw [(canonical (Gravity.reducedNewton_pos he hR hk).ne').1,
    (canonical (Gravity.reducedNewton_pos he hR hk).ne').2,STUContact.bootstrapCT,
    Stress.m2_stress_coefficient hk hR he hf]
  constructor <;> field_simp [pi_pos.ne'] <;>ring

#print axioms three_kernel
#print axioms ward_ratio
#print axioms flux_normalized
end
end AdS4CFT3.ProtectedThreePoint
