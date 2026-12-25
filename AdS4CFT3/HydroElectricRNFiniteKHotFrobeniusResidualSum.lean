import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusResidualTerms
import Mathlib.Data.Fin.VecNotation
/-!
# Summed actual regular-singular RN differential equation
Every one of the eleven residual terms is a scalar times
a zero-padded convergent field or derivative series.
The finite sum/tsum interchange is justified by actual
summability. Each coefficient is zero by the genuine
RN recurrence, so the summed ODE residual vanishes on
the entire complex x disk of convergence.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobResidualFamily (a K c:ℝ) (s H x:ℂ) : Fin 11→ℕ→ℂ:=
  let T:=frobTerm a K c s H x
  let U:=frobFirstTerm a K c s H x
  let W:=frobSecondTerm a K c s H x
  ![fun n=>((hotKappa a:ℂ)+2*s)*U n,
    fun n=>(hotKappa a:ℂ)*x*zeroShiftN 1 W n,
    fun n=>2*(hotF₂ a:ℂ)*x*zeroShiftN 1 U n,
    fun n=>(hotF₂ a:ℂ)*x^2*zeroShiftN 2 W n,
    fun n=>3*(hotF₃ a:ℂ)*x^2*zeroShiftN 2 U n,
    fun n=>(hotF₃ a:ℂ)*x^3*zeroShiftN 3 W n,
    fun n=>4*(hotF₄ a:ℂ)*x^3*zeroShiftN 3 U n,
    fun n=>(hotF₄ a:ℂ)*x^4*zeroShiftN 4 W n,
    fun n=> -(hotV₀ a K c:ℂ)*T n,
    fun n=> -(hotV₁ a c:ℂ)*x*zeroShiftN 1 T n,
    fun n=> -(hotV₂ a:ℂ)*x^2*zeroShiftN 2 T n]

lemma frob_residual_family_sum (a K c:ℝ) (s H x:ℂ) (n:ℕ):
    (∑i:Fin 11,frobResidualFamily a K c s H x i n)=frobResidualTerm a K c s H x n:=by
  unfold frobResidualFamily frobResidualTerm
  simp [Fin.sum_univ_succ]
  ring

theorem frob_residual_family_summable {a K c:ℝ} (hot:a<3) {s H x:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c) (i:Fin 11):
    Summable (frobResidualFamily a K c s H x i):=by
  obtain ⟨T,U,W⟩:=frob_actual_series_summable hot S X (H:=H)
  fin_cases i
  · exact U.mul_left _
  · exact (zeroShiftN_summable W 1).mul_left _
  · exact (zeroShiftN_summable U 1).mul_left _
  · exact (zeroShiftN_summable W 2).mul_left _
  · exact (zeroShiftN_summable U 2).mul_left _
  · exact (zeroShiftN_summable W 3).mul_left _
  · exact (zeroShiftN_summable U 3).mul_left _
  · exact (zeroShiftN_summable W 4).mul_left _
  · exact T.mul_left _
  · exact (zeroShiftN_summable T 1).mul_left _
  · exact (zeroShiftN_summable T 2).mul_left _

theorem frob_residual_tsum_zero {a K c:ℝ} (hot:a<3) {s H x:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c):
    (∑i:Fin 11,∑'n:ℕ,frobResidualFamily a K c s H x i n)=0:=by
  rw [←Summable.tsum_finsetSum (fun i _=>frob_residual_family_summable hot S X i)]
  calc
    _=∑'n:ℕ,frobResidualTerm a K c s H x n:=tsum_congr (frob_residual_family_sum a K c s H x)
    _=∑'_:ℕ,(0:ℂ):=tsum_congr (frob_residual_coefficient_zero hot S H x)
    _=0:=tsum_zero

theorem frob_actual_complex_ODE {a K c:ℝ} (hot:a<3) {s H x:ℂ}
    (S:s∈frobDisk a) (X:‖x‖≤frobRadius a K c):
    ((hotKappa a:ℂ)*x+(hotF₂ a:ℂ)*x^2+(hotF₃ a:ℂ)*x^3+(hotF₄ a:ℂ)*x^4)*
      frobSecond a K c s H x+
    ((hotKappa a:ℂ)+2*(hotF₂ a:ℂ)*x+3*(hotF₃ a:ℂ)*x^2+
      4*(hotF₄ a:ℂ)*x^3+2*s)*frobFirst a K c s H x-
    ((hotV₀ a K c:ℂ)+(hotV₁ a c:ℂ)*x+(hotV₂ a:ℂ)*x^2)*frobField a K c s H x=0:=by
  obtain ⟨TS,US,WS⟩:=frob_actual_series_summable (H:=H) hot S X
  have Z:=frob_residual_tsum_zero (H:=H) hot S X
  unfold frobResidualFamily at Z
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,tsum_mul_left,
    zeroShiftN_tsum TS,zeroShiftN_tsum US,zeroShiftN_tsum WS] at Z
  unfold frobField frobFirst frobSecond
  linear_combination (norm:=ring) Z

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
