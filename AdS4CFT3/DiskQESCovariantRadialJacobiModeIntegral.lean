import AdS4CFT3.DiskQESCovariantRadialJacobiModeDensity
import AdS4CFT3.DiskQESAngularPhaseOrthogonality

/-! # Actual angular integration of the coupled Jacobi density

At every physical depth the explicit cosine/sine products
integrate exactly over the genuine complete angular circle.
Distinct integer frequencies and orthogonal real phases
are annihilated, while each positive equal-frequency
same-phase density reduces to π times the literal sum
of the radial and angular coupled normal forms.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialModeJacobiDensity (t h p a:ℝ) (g k g' k':ℝ→ℝ):ℝ :=
  radialScaledHessianPair t h p a (actualModeRadialJet g k t) (actualModeRadialJet g' k' t)

def angularModeJacobiDensity (t h p a:ℝ) (q n:ℕ) (g k g' k':ℝ→ℝ):ℝ :=
  radialScaledHessianPair t h p a (actualModeAngularJet q g k t) (actualModeAngularJet n g' k' t)

def actualPhaseJacobiDensity (t h p a:ℝ) (q n:ℕ) (β γ:ℝ) (g k g' k':ℝ→ℝ) (φ:ℝ):ℝ :=
  radialScaledHessianPair t h p a
    (actualScaledNormalJet (compactPhaseTrial q β g) (compactPhaseTrial q β k) (t,φ))
    (actualScaledNormalJet (compactPhaseTrial n γ g') (compactPhaseTrial n γ k') (t,φ))

theorem actual_phase_jacobi_angular_integral {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    (t h p a:ℝ) (q n:ℕ) (β γ:ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),actualPhaseJacobiDensity t h p a q n β γ g k g' k' φ)=
      radialModeJacobiDensity t h p a g k g' k'*phasedCosineFactor q n β γ+
      angularModeJacobiDensity t h p a q n g k g' k'*phasedSineFactor q n β γ:=by
  let R:=radialModeJacobiDensity t h p a g k g' k'
  let A:=angularModeJacobiDensity t h p a q n g k g' k'
  let f:=fun φ:ℝ=>R*(cos ((q:ℝ)*φ+β)*cos ((n:ℝ)*φ+γ))
  let j:=fun φ:ℝ=>A*(sin ((q:ℝ)*φ+β)*sin ((n:ℝ)*φ+γ))
  have F:Continuous f:=by unfold f;fun_prop
  have J:Continuous j:=by unfold j;fun_prop
  have E:actualPhaseJacobiDensity t h p a q n β γ g k g' k'=fun φ=>f φ+j φ:=by
    funext φ
    unfold actualPhaseJacobiDensity
    have E0:=actual_radial_jacobi_phase_pair_density G K G' K' q n β γ (t,φ) h p a
    dsimp only at E0
    rw [E0]
    unfold f j R A radialModeJacobiDensity angularModeJacobiDensity
    ring
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π),E,
    intervalIntegral.integral_add (F.intervalIntegrable _ _) (J.intervalIntegrable _ _)]
  unfold f j
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    phased_cosine_product,phased_sine_product]

theorem actual_phase_jacobi_angular_orthogonal {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    (t h p a:ℝ) (q n:ℕ) (β γ:ℝ) (Q:0<q)
    (O:q≠n ∨ cos (β-γ)=0):
    (∫φ in Ioc (0:ℝ) (2*π),actualPhaseJacobiDensity t h p a q n β γ g k g' k' φ)=0:=by
  rw [actual_phase_jacobi_angular_integral G K G' K']
  unfold phasedCosineFactor phasedSineFactor
  rcases O with H|H
  · simp [H]
  · by_cases E:q=n
    · subst n
      simp [Q.ne',H]
    · simp [E]

theorem actual_phase_jacobi_same_mode_angular {g k g' k':ℝ→ℝ}
    (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) (G':ContDiff ℝ 2 g') (K':ContDiff ℝ 2 k')
    (t h p a:ℝ) (q:ℕ) (β:ℝ) (Q:0<q):
    (∫φ in Ioc (0:ℝ) (2*π),actualPhaseJacobiDensity t h p a q q β β g k g' k' φ)=
      π*(radialModeJacobiDensity t h p a g k g' k'+angularModeJacobiDensity t h p a q q g k g' k'):=by
  rw [actual_phase_jacobi_angular_integral G K G' K']
  simp only [phasedCosineFactor,phasedSineFactor,ite_true,Q.ne',ite_false,sub_self,cos_zero,mul_one]
  ring

#print axioms actual_phase_jacobi_same_mode_angular
end AdS4CFT3.DiskQES.Covariant
