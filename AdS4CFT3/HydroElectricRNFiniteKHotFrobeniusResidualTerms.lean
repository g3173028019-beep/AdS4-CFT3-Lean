import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesShift
/-!
# Exact coefficientwise residual of the genuine transformed RN horizon operator
The true convergent field and derivative sums are denoted
T,U,V. Zero-shifting them accounts for each x factor in
F y''+(F_x+2s)y'−V_h y. The resulting actual series
residual coefficient is the previously derived exact
three-term recurrence, so it is zero at every index,
including the special zero-padded first three terms.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobResidualTerm (a K c:ℝ) (s H x:ℂ) (n:ℕ):ℂ:=
  let T:=frobTerm a K c s H x
  let U:=frobFirstTerm a K c s H x
  let W:=frobSecondTerm a K c s H x
  ((hotKappa a:ℂ)+2*s)*U n+
  (hotKappa a:ℂ)*x*zeroShiftN 1 W n+
  2*(hotF₂ a:ℂ)*x*zeroShiftN 1 U n+
  (hotF₂ a:ℂ)*x^2*zeroShiftN 2 W n+
  3*(hotF₃ a:ℂ)*x^2*zeroShiftN 2 U n+
  (hotF₃ a:ℂ)*x^3*zeroShiftN 3 W n+
  4*(hotF₄ a:ℂ)*x^3*zeroShiftN 3 U n+
  (hotF₄ a:ℂ)*x^4*zeroShiftN 4 W n-
  (hotV₀ a K c:ℂ)*T n-(hotV₁ a c:ℂ)*x*zeroShiftN 1 T n-
    (hotV₂ a:ℂ)*x^2*zeroShiftN 2 T n

lemma frob_residual_zero_index {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ):
    frobResidualTerm a K c s H x 0=0:=by
  have E:=frobCoeff_first_equation a K c s H (frobDen_ne_zero hot S (by norm_num:0<1))
  simp [frobResidualTerm,zeroShiftN,zeroShift,frobTerm,frobFirstTerm] 
  simp [frobDen,frobA] at E
  linear_combination (norm:=ring) E

lemma frob_residual_one_index {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ):
    frobResidualTerm a K c s H x 1=0:=by
  have E:=frobCoeff_second_equation a K c s H (frobDen_ne_zero hot S (by norm_num:0<2))
  simp [frobResidualTerm,zeroShiftN,zeroShift,frobTerm,frobFirstTerm,frobSecondTerm]
  simp [frobDen,frobA,frobB] at E
  linear_combination (norm:=ring) x*E

lemma frob_residual_two_index {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ):
    frobResidualTerm a K c s H x 2=0:=by
  have E:=frobCoeff_recurrence a K c s H 0 (frobDen_ne_zero hot S (by norm_num:0<3))
  simp [frobResidualTerm,zeroShiftN,zeroShift,frobTerm,frobFirstTerm,frobSecondTerm]
  simp [frobDen,frobA,frobB,frobC] at E
  linear_combination (norm:=ring) x^2*E

lemma frob_residual_three_index {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ):
    frobResidualTerm a K c s H x 3=0:=by
  have E:=frobCoeff_recurrence a K c s H 1 (frobDen_ne_zero hot S (by norm_num:0<4))
  simp [frobResidualTerm,zeroShiftN,zeroShift,frobTerm,frobFirstTerm,frobSecondTerm]
  simp [frobDen,frobA,frobB,frobC] at E
  linear_combination (norm:=ring) x^3*E

lemma frob_residual_general_index {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ) (n:ℕ):
    frobResidualTerm a K c s H x (n+4)=0:=by
  have E:=frobCoeff_recurrence a K c s H (n+2)
    (frobDen_ne_zero hot S (by omega:0<n+2+3))
  simp only [frobResidualTerm,zeroShiftN,zeroShift,id_eq,frobTerm,frobFirstTerm,frobSecondTerm]
  have N:(n+2+3:ℕ)=n+5:=by omega
  rw [N] at E
  have N2:(n+2+2:ℕ)=n+4:=by omega
  have N3:(n+2+1:ℕ)=n+3:=by omega
  rw [N2,N3] at E
  simp only [frobDen,frobA,frobB,frobC,Nat.cast_add,Nat.cast_ofNat] at E ⊢
  simp only [pow_add]
  linear_combination (norm:=ring) x^(n+4)*E

theorem frob_residual_coefficient_zero {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H x:ℂ):
    ∀n:ℕ,frobResidualTerm a K c s H x n=0
  | 0 => frob_residual_zero_index hot S H x
  | 1 => frob_residual_one_index hot S H x
  | 2 => frob_residual_two_index hot S H x
  | 3 => frob_residual_three_index hot S H x
  | n+4 => frob_residual_general_index hot S H x n

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
