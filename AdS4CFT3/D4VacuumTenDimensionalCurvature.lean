import AdS4CFT3.D4VacuumHiggsCovariantKinetic
import AdS4CFT3.D4VacuumSevenYangMills

/-! # Ten-dimensional curvature packaging of the leading bosonic terms

With the rescaling X=cΦ, the positive gauge, scalar-gradient and
commutator-square magnitudes derived in the Higgs expansion carry
one common coefficient c²/2 multiplying the *ordered* square of
a ten-dimensional curvature. This curvature is constructed from
an anti-Hermitian connection (Cμ,iΦI) with vanishing internal
derivatives, not postulated as three independent slots. Positive
contractions are used here; Lorentzian action signs and fermions
are not claimed. -/
noncomputable section
namespace AdS4CFT3.D4VacuumTenDimensionalCurvature
open Matrix Complex
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumCSTransgression (I3 One Jet curvature)
open D4VacuumHiggsCovariantKinetic (RealFields adj adjointKinetic)
open D4VacuumSevenYangMills (Direction yangMills sq)
open D4VacuumEnhancedCommutators (comm)
open D4VacuumHiggsGaugeMetric (dual len)
abbrev Ten:=I3 ⊕ Direction
theorem ten_count : Fintype.card Ten=10 := by decide

def connection {n : ℕ} (C:One n) (Φ:RealFields n) : Ten→ColorMatrix n
  | .inl m=>C m
  | .inr i=>I • Φ i

/-- All internal partial derivatives vanish in the reduction.
The external derivatives of the Higgs scalars are kept. -/
def jet {n : ℕ} (D:Jet n) (dΦ:I3→RealFields n) : Ten→Ten→ColorMatrix n
  | .inl m,.inl l=>D m l
  | .inl m,.inr i=>I • dΦ m i
  | .inr _,_=>0

def fieldStrength {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (a b:Ten) :=
  jet D dΦ a b-jet D dΦ b a+comm (connection C Φ a) (connection C Φ b)

theorem ext_ext {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (m l:I3) :
    fieldStrength C D Φ dΦ (.inl m) (.inl l)=curvature C D m l := rfl

theorem ext_int {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (m:I3) (i:Direction) :
    fieldStrength C D Φ dΦ (.inl m) (.inr i)=I • adj (C m) (Φ i) (dΦ m i) := by
  simp only [fieldStrength,jet,connection,adj,D4VacuumEnhancedCommutators.comm,sub_zero,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub]

theorem antisymmetric {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (a b:Ten) :
    fieldStrength C D Φ dΦ b a= -fieldStrength C D Φ dΦ a b := by
  unfold fieldStrength D4VacuumEnhancedCommutators.comm;abel

theorem int_ext {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (m:I3) (i:Direction) :
    fieldStrength C D Φ dΦ (.inr i) (.inl m)= -(I • adj (C m) (Φ i) (dΦ m i)) := by
  rw [antisymmetric,ext_int]

theorem int_int {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) (i j:Direction) :
    fieldStrength C D Φ dΦ (.inr i) (.inr j)= -comm (Φ i) (Φ j) := by
  simp only [fieldStrength,jet,connection,D4VacuumEnhancedCommutators.comm,sub_self,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,I_mul_I,neg_one_smul];abel

theorem curv_square {n : ℕ} (C:One n) (D:Jet n) :
    (∑ m,∑ l,hilbertSchmidtSq (curvature C D m l))=2*len (dual C D) := by
  have diag (i:I3):curvature C D i i=0:=by simp [curvature,D4VacuumCSTransgression.curl,D4VacuumEnhancedCommutators.comm]
  have flip (i j:I3):curvature C D j i= -curvature C D i j:=by
    unfold curvature D4VacuumCSTransgression.curl D4VacuumEnhancedCommutators.comm;abel
  simp only [Fin.sum_univ_three,diag,D4VacuumEnhancedQuarticAction.hs_zero,len,
    show dual C D 0=curvature C D 1 2 from rfl,show dual C D 1=curvature C D 2 0 from rfl,
    show dual C D 2=curvature C D 0 1 from rfl,flip 0 1,flip 1 2,flip 2 0,
    D4VacuumEnhancedQuarticAction.hs_neg];ring

def curvatureNorm {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) :=
  ∑ a:Ten,∑ b:Ten,hilbertSchmidtSq (fieldStrength C D Φ dΦ a b)

theorem blocks {n : ℕ} (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) :
    curvatureNorm C D Φ dΦ=2*len (dual C D)+2*adjointKinetic C Φ dΦ+yangMills Φ := by
  have imagNorm (A:ColorMatrix n):hilbertSchmidtSq (I • A)=hilbertSchmidtSq A:=by
    rw [D4VacuumHiggsQuadratures.hs_scale];simp
  simp only [curvatureNorm,Fintype.sum_sum_type,ext_ext,ext_int,int_ext,int_int,
    D4VacuumEnhancedQuarticAction.hs_neg,imagNorm,Finset.sum_add_distrib,curv_square,
    yangMills,D4VacuumSevenYangMills.sq,adjointKinetic]
  rw [Finset.sum_comm (f:=fun i m=>hilbertSchmidtSq (adj (C m) (Φ i) (dΦ m i)))]
  ring

theorem scalar_rescale {n : ℕ} (c:ℝ) (Φ:RealFields n) :
    yangMills (c • Φ)=c^4*yangMills Φ := by
  simp only [yangMills,D4VacuumSevenYangMills.sq,Pi.smul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  have e:comm (c • Φ i) (c • Φ j)=(c^2:ℝ) • comm (Φ i) (Φ j):=by
    simp only [D4VacuumEnhancedCommutators.comm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,pow_two]
  rw [e]
  change hilbertSchmidtSq (((c^2:ℝ):ℂ) • comm (Φ i) (Φ j))=_
  rw [D4VacuumHiggsQuadratures.hs_scale,Complex.normSq_ofReal];ring

theorem derivative_rescale {n : ℕ} (c:ℝ) (C:One n) (Φ:RealFields n) (dΦ:I3→RealFields n) :
    adjointKinetic C (c • Φ) (c • dΦ)=c^2*adjointKinetic C Φ dΦ := by
  simp only [adjointKinetic,Pi.smul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro m _;apply Finset.sum_congr rfl;intro i _
  have e:adj (C m) (c • Φ i) (c • dΦ m i)=c • adj (C m) (Φ i) (dΦ m i):=by
    simp only [adj,D4VacuumEnhancedCommutators.comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]
  rw [e]
  change hilbertSchmidtSq ((c:ℂ) • adj (C m) (Φ i) (dΦ m i))=_
  rw [D4VacuumHiggsQuadratures.hs_scale,Complex.normSq_ofReal];ring

theorem reduced_bosonic {n : ℕ} {c:ℝ} (h:c≠0) (C:One n) (D:Jet n) (Φ:RealFields n) (dΦ:I3→RealFields n) :
    c^2*len (dual C D)+adjointKinetic C (c • Φ) (c • dΦ)+yangMills (c • Φ)/(2*c^2)=
      c^2/2*curvatureNorm C D Φ dΦ := by
  rw [blocks,scalar_rescale,derivative_rescale];field_simp [h]

end AdS4CFT3.D4VacuumTenDimensionalCurvature
#print axioms AdS4CFT3.D4VacuumTenDimensionalCurvature.reduced_bosonic
