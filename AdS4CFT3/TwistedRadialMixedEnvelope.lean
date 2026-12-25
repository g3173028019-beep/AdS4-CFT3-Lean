import AdS4CFT3.TwistedRadialDeterminantSqueeze
/-!
# Upper control of the radial determinant from the physical drift

For B = k I - diag(row R) - R the phase drift R is antisymmetric, so
R_ii=0 exactly. An off-diagonal complex-score cap controls B without
using any self dissipation. The angular floor can consequently coexist
with arbitrarily large self pole heights. Here the constants are kept
explicit in dimension, level and the radial spacing regulator.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset
open scoped Matrix

def drift {N : ℕ} (k : ℝ) (R : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  k • (1 : Matrix (Fin N) (Fin N) ℝ)-diagonal (fun i => ∑ j,R i j)-R

def driftCap (N : ℕ) (k M : ℝ) : ℝ := |k|+(N:ℝ)*M+M

theorem real_diagonal_zero {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (anti : ∀ i j,R j i = -R i j) (i : Fin N) : R i i=0 := by
  linarith only [anti i i]

theorem drift_entry {N : ℕ} (k : ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (anti : ∀ i j,R j i = -R i j) {M : ℝ} (m0 : 0≤M)
    (bound : ∀ i j,i≠j → |R i j|≤M) (i j : Fin N) :
    |drift k R i j|≤driftCap N k M := by
  have all' (a b : Fin N) : |R a b|≤M := by
    by_cases e:a=b
    · subst b;simpa [real_diagonal_zero R anti] using m0
    · exact bound a b e
  have row : |∑ l,R i l|≤(N:ℝ)*M := by
    have tri := (Finset.abs_sum_le_sum_abs (fun l => R i l) univ).trans
      (sum_le_sum (s:=univ) (fun l _ => all' i l))
    simpa using tri
  by_cases e : i=j
  · subst j
    simp [drift,real_diagonal_zero R anti]
    have tri := abs_sub (k:ℝ) (∑ j,R i j)
    change |k-∑ j,R i j|≤|k|+(N:ℝ)*M+M
    linarith
  · simp [drift,Matrix.diagonal_apply,Matrix.one_apply,e]
    exact (all' i j).trans (by unfold driftCap; linarith [abs_nonneg k, mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) m0])

theorem column_bound {N : ℕ} (k : ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (anti : ∀ i j,R j i = -R i j) {M : ℝ} (m0 : 0≤M)
    (bound : ∀ i j,i≠j → |R i j|≤M) (i : Fin N) :
    columnMass (drift k R) i ≤ (N:ℝ)*(driftCap N k M)^2 := by
  calc
    _ ≤ ∑ _ : Fin N,(driftCap N k M)^2 := by
      apply sum_le_sum
      intro j _
      simpa using pow_le_pow_left₀ (abs_nonneg _) (drift_entry k R anti m0 bound j i) 2
    _ = _ := by simp

theorem total_drift_bound {N : ℕ} (k : ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (anti : ∀ i j,R j i = -R i j) {M : ℝ} (m0 : 0≤M)
    (bound : ∀ i j,i≠j → |R i j|≤M) :
    (∑ i,columnMass (drift k R) i) ≤ (N:ℝ)^2*(driftCap N k M)^2 := by
  have e := sum_le_sum (s:=univ) (fun i _ => column_bound k R anti m0 bound i)
  calc
    _ ≤ _ := e
    _ = _ := by simp;ring

def spectralCap (N : ℕ) (k M u : ℝ) : ℝ :=
  2*(N:ℝ)*M + (N:ℝ)^2*(driftCap N k M)^2/u

theorem radial_det_upper {N : ℕ} (L R A : Matrix (Fin N) (Fin N) ℝ) (k : ℝ)
    (hA : A.PosDef) (Spos : (schur L (drift k R) A).PosDef)
    (anti : ∀ i j,R j i= -R i j) (Y : Fin N→Fin N→ℝ)
    (graph : ∀ v,energy L v=graphEnergy Y v) {M u : ℝ} (hM : 0≤M) (hu : 0<u)
    (offY : ∀ i j,i≠j → Y i j≤M) (offR : ∀ i j,i≠j → |R i j|≤M)
    (floor : ∀ z,u*sqMass z ≤ energy A z) :
    (schur L (drift k R) A).det ≤ (spectralCap N k M u)^N := by
  apply (det_window _ Spos.isHermitian (lo:=(0:ℝ)) (hi:=spectralCap N k M u)
    le_rfl (fun v => by
      simpa [energy] using Spos.posSemidef.dotProduct_mulVec_nonneg v) ?_).2
  intro v
  have E := schur_upper L (drift k R) A hA hu floor
    (fun x => (graph x).symm ▸ graphEnergy_upper Y hM offY x) v
  exact E.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (total_drift_bound k R anti hM offR) hu.le))
    (sum_nonneg (fun i _ => sq_nonneg (v i))))

#print axioms radial_det_upper
end AdS4CFT3.Twisted.RadialPinning
