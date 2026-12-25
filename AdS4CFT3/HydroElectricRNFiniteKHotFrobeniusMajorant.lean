import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusDenominator
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNumerators
/-!
# Uniform geometric majorant for the true hot Frobenius recurrence
On the whole closed disk |s|≤κ/4 the denominators are
bounded below by κn²/2 and numerator coefficients are
bounded above by Q_j n². Hence the three-component
recursion has a geometric majorant independent of s.
The resulting convergent analytic horizon series has a
positive radius, uniformly across the physical causal axis.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def frobGrowth (a K c:ℝ):ℝ:=
  1+2*(frobQ₁ a K c+frobQ₂ a c+frobQ₃ a)/hotKappa a

lemma frobGrowth_ge_one {a:ℝ} (hot:a<3) (K c:ℝ):1≤frobGrowth a K c:=by
  have Q1:=frobQ₁_nonneg a K c
  have Q2:=frobQ₂_nonneg a c
  have Q3:=frobQ₃_nonneg a
  have P:=frob_kappa_pos hot
  unfold frobGrowth
  have R:0≤2*(frobQ₁ a K c+frobQ₂ a c+frobQ₃ a)/hotKappa a:=by positivity
  linarith

lemma frobGrowth_pos {a:ℝ} (hot:a<3) (K c:ℝ):0<frobGrowth a K c:=
  zero_lt_one.trans_le (frobGrowth_ge_one hot K c)

lemma frob_next_bound {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a)
    {n:ℕ} (N:0<n) {X Y Z:ℂ} {T:ℝ} (T0:0≤T)
    (A:‖X‖≤T) (B:‖Y‖≤T) (C:‖Z‖≤T):
    ‖(frobA a K c n*X+frobB a c n*Y+frobC a n*Z)/frobDen a s n‖≤
      frobGrowth a K c*T:=by
  have Q1:=frobQ₁_nonneg a K c
  have Q2:=frobQ₂_nonneg a c
  have Q3:=frobQ₃_nonneg a
  have kp:=frob_kappa_pos hot
  have nr:0<(n:ℝ):=by exact_mod_cast N
  let M:=frobQ₁ a K c+frobQ₂ a c+frobQ₃ a
  have M0:0≤M:=by unfold M;positivity
  have Z1:‖frobA a K c n*X‖≤frobQ₁ a K c*(n:ℝ)^2*T:=by
    rw [norm_mul]
    exact mul_le_mul (frobA_norm_bound a K c N) A (norm_nonneg _) (by positivity)
  have Z2:‖frobB a c n*Y‖≤frobQ₂ a c*(n:ℝ)^2*T:=by
    rw [norm_mul]
    exact mul_le_mul (frobB_norm_bound a c N) B (norm_nonneg _) (by positivity)
  have Z3:‖frobC a n*Z‖≤frobQ₃ a*(n:ℝ)^2*T:=by
    rw [norm_mul]
    exact mul_le_mul (frobC_norm_bound a N) C (norm_nonneg _) (by positivity)
  have Sum:‖frobA a K c n*X+frobB a c n*Y+frobC a n*Z‖≤M*(n:ℝ)^2*T:=by
    let x:=frobA a K c n*X
    let y:=frobB a c n*Y
    let z:=frobC a n*Z
    have E:‖x+y+z‖≤‖x+y‖+‖z‖:=norm_add_le _ _
    have F:‖x+y‖≤‖x‖+‖y‖:=norm_add_le _ _
    have G:‖x+y+z‖≤‖x‖+‖y‖+‖z‖:=E.trans (add_le_add F le_rfl)
    calc
      _≤‖frobA a K c n*X‖+‖frobB a c n*Y‖+‖frobC a n*Z‖:=G
      _≤frobQ₁ a K c*(n:ℝ)^2*T+frobQ₂ a c*(n:ℝ)^2*T+
          frobQ₃ a*(n:ℝ)^2*T:=add_le_add (add_le_add Z1 Z2) Z3
      _=M*(n:ℝ)^2*T:=by unfold M;ring
  have D:=frobDen_norm_lower hot S N
  have lower:0<hotKappa a*(n:ℝ)^2/2:=by positivity
  have X0:0≤M*(n:ℝ)^2*T:=by positivity
  rw [norm_div]
  calc
    _≤M*(n:ℝ)^2*T/‖frobDen a s n‖:=div_le_div_of_nonneg_right Sum (norm_nonneg _)
    _≤M*(n:ℝ)^2*T/(hotKappa a*(n:ℝ)^2/2):=div_le_div_of_nonneg_left X0 lower D
    _=2*M/hotKappa a*T:=by
      field_simp [kp.ne',nr.ne'] <;>ring
    _≤frobGrowth a K c*T:=by
      apply mul_le_mul_of_nonneg_right _ T0
      unfold frobGrowth M
      linarith

theorem frob_state_geometric_majorant {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a) (H:ℂ):
    ∀n:ℕ,‖(frobState a K c s H n).1‖≤‖H‖*frobGrowth a K c^n∧
      ‖(frobState a K c s H n).2.1‖≤‖H‖*frobGrowth a K c^n∧
      ‖(frobState a K c s H n).2.2‖≤‖H‖*frobGrowth a K c^n:=by
  have G:=frobGrowth_ge_one hot K c
  have gp:=frobGrowth_pos hot K c
  intro n
  induction n with
  |zero=>simp [frobState]
  |succ n ih=>
    obtain ⟨A,B,C⟩:=ih
    let T:=‖H‖*frobGrowth a K c^n
    have T0:0≤T:=by unfold T;positivity
    have X:=frob_next_bound (K:=K) (c:=c) hot S (Nat.succ_pos n) T0 A B C
    have E:frobGrowth a K c*T=‖H‖*frobGrowth a K c^(n+1):=by
      unfold T
      rw [pow_succ]
      ring
    have U:T≤‖H‖*frobGrowth a K c^(n+1):=by
      rw [←E]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right G T0
    refine ⟨?_,A.trans U,B.trans U⟩
    rw [←E]
    exact X

theorem frob_coeff_geometric_majorant {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a)
    (H:ℂ) (n:ℕ):‖frobCoeff a K c s H n‖≤‖H‖*frobGrowth a K c^n:=
  (frob_state_geometric_majorant hot S H n).1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
