import AdS4CFT3.D4VacuumHiggsScaling

/-! # Sharp nonlinear witnesses at two colors

A single nonnormal transverse fluctuation has an exactly quartic
cost proportional to its normality commutator, although the whole
Hessian is zero. Shifting the transverse perturbation by a radial
identity component produces a nonzero quintic term: the normalized
Higgs limit cannot in general converge faster than 1/v. All entries
below are true finite matrix fields, not numerical eigenvalue tests. -/
noncomputable section
namespace AdS4CFT3.D4VacuumFiniteVEVExamples
open Matrix
open ABJM (ColorMatrix hilbertSchmidtSq normalizedPotential)
open D4VacuumMatterVariation (Field raw)
open D4VacuumEnhancedCommutators (axis comm)
open D4VacuumHiggsMomentMap (mu)
open D4VacuumEnhancedQuarticAction (holEnergy radialEnergy moment)
open D4VacuumFlatDirectionOrders (quartic)
open D4VacuumHiggsScaling (full quintic)
def one {n : ℕ} (A:ColorMatrix n) : Field n := fun p=>if p=1 then A else 0
def moved {n : ℕ} (c:ℝ) (A:ColorMatrix n) : Field n :=c • axis n+one A

theorem one_raw {n : ℕ} (A:ColorMatrix n) : raw (one A)=0 := by
  funext k i j
  by_cases k1:k=1 <;> by_cases i1:i=1 <;> by_cases j1:j=1 <;>
    simp [raw,ABJM.threeBracket,one,k1,i1,j1]

theorem one_vac {n : ℕ} (A:ColorMatrix n) : normalizedPotential (one A)=0 :=
  (D4VacuumMatterVariation.raw_zero _).mpr (one_raw A)

theorem coordinates {n : ℕ} (A:ColorMatrix n) :
    holEnergy (one A)=0 ∧ radialEnergy (one A)=0 ∧ moment (one A)=mu A := by
  simp [holEnergy,radialEnergy,moment,D4VacuumEnhancedQuarticAction.hol,D4VacuumEnhancedQuarticAction.rad,
    D4VacuumEnhancedQuarticAction.mixed,D4VacuumEnhancedCommutators.comm,mu,one,Fin.sum_univ_three,
    D4VacuumEnhancedQuarticAction.hs_zero]

theorem quartic_one {n : ℕ} (A:ColorMatrix n) :
    quartic (axis n) (one A)=6*hilbertSchmidtSq (mu A) := by
  obtain ⟨h,r,m⟩:=coordinates A
  rw [D4VacuumHiggsMomentMap.positive_action,h,r,m];ring

theorem odd_one {n : ℕ} (A:ColorMatrix n) : quintic (one A)=0 := by
  simp [quintic,D4VacuumFlatDirectionOrders.cubicTensor,one_raw,D4VacuumHiggsScaling.tensorInner,
    D4VacuumHiggsGaugeMetric.hs]

theorem full_one {n : ℕ} (v:ℝ) (A:ColorMatrix n) :
    full v (one A)=6*v^2*hilbertSchmidtSq (mu A) := by
  rw [D4VacuumHiggsScaling.exact,← D4VacuumSevenYangMills.full_quartic,quartic_one,odd_one,one_vac];ring

theorem full_shifted {n : ℕ} (v c:ℝ) (A:ColorMatrix n) :
    full v (moved c A)=6*(v+c)^2*hilbertSchmidtSq (mu A) := by
  have e:v • axis n+moved c A=(v+c) • axis n+one A:=by rw [moved,add_smul,add_assoc]
  unfold full;rw [e];exact full_one _ _

theorem shifted_coefficients {n : ℕ} (c:ℝ) (A:ColorMatrix n) :
    quartic (axis n) (moved c A)=6*hilbertSchmidtSq (mu A) ∧
    quintic (moved c A)=12*c*hilbertSchmidtSq (mu A) ∧
    normalizedPotential (moved c A)=6*c^2*hilbertSchmidtSq (mu A) := by
  have e (v:ℝ):v^2*quartic (axis n) (moved c A)+v*quintic (moved c A)+normalizedPotential (moved c A)=
      6*(v+c)^2*hilbertSchmidtSq (mu A):=by
    rw [D4VacuumSevenYangMills.full_quartic,← D4VacuumHiggsScaling.exact,full_shifted]
  have z:=e 0;have p:=e 1;have m:=e (-1)
  constructor
  · linarith only [z,p,m]
  · constructor <;> linarith only [z,p,m]

def raising : ColorMatrix 2 := !![0,1;0,0]
theorem raising_norm : hilbertSchmidtSq (mu raising)=2 := by
  norm_num [hilbertSchmidtSq,mu,D4VacuumEnhancedCommutators.comm,raising,Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Complex.normSq_apply]

theorem sharp (c:ℝ) : quintic (moved c raising)=24*c := by
  rw [(shifted_coefficients c raising).2.1,raising_norm];ring

theorem finite_radius (v c:ℝ) : full v (moved c raising)=12*(v+c)^2 := by
  rw [full_shifted,raising_norm];ring

theorem no_curve : ¬D4VacuumTangentCone.IsVelocity (axis 2) (one raising) := by
  rw [← D4VacuumEnhancedVelocity.quartic_iff_curve,quartic_one,raising_norm];norm_num

end AdS4CFT3.D4VacuumFiniteVEVExamples
#print axioms AdS4CFT3.D4VacuumFiniteVEVExamples.finite_radius
