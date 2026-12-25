import AdS4CFT3.DiskQESAngularStateResponseSpectralStrength

/-!
# Source-linear positive Fourier height envelope
Young's inequality is used with the actual force scale,
not a fixed additive inverse-square allowance. The true
total weighted mode energy control yields a linear bound
in the source norm for the absolutely summed square-root
energy envelope. It is therefore stable in the vanishing
source limit as required of the Jacobi response operator.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular

def positiveReciprocalSquareSum : ℝ := ∑'q:ℕ+,1/(q.val:ℝ)^2

theorem positive_reciprocal_square_summable : Summable (fun q:ℕ+=>1/(q.val:ℝ)^2) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective Subtype.val_injective

theorem positive_reciprocal_square_nonneg : 0≤positiveReciprocalSquareSum :=
  tsum_nonneg fun q=>by positivity

theorem scaled_positive_frequency_young {e a : ℝ} (E : 0≤e) (A : 0<a) (q : ℕ+):
    sqrt e≤((q.val:ℝ)^2*e/a+a/(q.val:ℝ)^2)/2 := by
  have Q:0<(q.val:ℝ):=Nat.cast_pos.mpr q.pos
  have K:=sq_nonneg ((q.val:ℝ)*sqrt e-a/(q.val:ℝ))
  have H:((q.val:ℝ)*sqrt e-a/(q.val:ℝ))^2=
      (q.val:ℝ)^2*e-2*a*sqrt e+a^2/(q.val:ℝ)^2:=by
    rw [sub_sq,mul_pow,sq_sqrt E]
    field_simp [Q.ne'] <;>ring
  rw [H] at K
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply le_of_mul_le_mul_left _ A
  have Y:a*((q.val:ℝ)^2*e/a+a/(q.val:ℝ)^2)=(q.val:ℝ)^2*e+a^2/(q.val:ℝ)^2:=by
    field_simp [A.ne',Q.ne'] <;>ring
  rw [Y]
  nlinarith only [K]

theorem positive_frequency_pair_scaled_sqrt_strength (e f : ℕ+→ℝ) (E : ∀q,0≤e q) (F : ∀q,0≤f q)
    (S : Summable (fun q:ℕ+=>(q.val:ℝ)^2*(e q+f q))) {a c : ℝ} (A : 0≤a) (C : 0≤c)
    (B : (∑'q:ℕ+,(q.val:ℝ)^2*(e q+f q))≤c*a^2):
    (∑'q:ℕ+,(sqrt (e q)+sqrt (f q)))≤(c/2+positiveReciprocalSquareSum)*a := by
  by_cases A0:a=0
  · subst a
    have B0:(∑'q:ℕ+,(q.val:ℝ)^2*(e q+f q))≤0:=by simpa using B
    have L:∀q:ℕ+,e q=0∧f q=0:=by
      intro q
      have U:∀i:ℕ+,0≤(i.val:ℝ)^2*(e i+f i):=fun i=>mul_nonneg (sq_nonneg _) (add_nonneg (E i) (F i))
      have M: (q.val:ℝ)^2*(e q+f q)≤0:=(S.le_tsum q (fun i _=>U i)).trans B0
      have Q:0<(q.val:ℝ)^2:=sq_pos_of_pos (Nat.cast_pos.mpr q.pos)
      have P:e q+f q≤0:=nonpos_of_mul_nonpos_right M Q
      constructor <;> linarith only [E q,F q,P]
    simp only [(fun q=>(L q).1),(fun q=>(L q).2),sqrt_zero,add_zero,tsum_zero,mul_zero,le_refl]
  have A1:0<a:=lt_of_le_of_ne A (Ne.symm A0)
  have U:=positive_frequency_pair_sqrt_energy_summable e f E F S
  have R:=positive_reciprocal_square_summable.mul_left a
  have V:=((S.div_const a).div_const 2).add R
  have M:=U.tsum_le_tsum (g:=fun q:ℕ+=>((q.val:ℝ)^2*(e q+f q)/a)/2+a*(1/(q.val:ℝ)^2))
    (fun q=>by
      have H:=scaled_positive_frequency_young (E q) A1 q
      have J:=scaled_positive_frequency_young (F q) A1 q
      have Z:((q.val:ℝ)^2*(e q+f q)/a)/2+a*(1/(q.val:ℝ)^2)=
        ((q.val:ℝ)^2*e q/a+a/(q.val:ℝ)^2)/2+((q.val:ℝ)^2*f q/a+a/(q.val:ℝ)^2)/2:=by ring
      rw [Z]
      exact add_le_add H J) V
  rw [Summable.tsum_add ((S.div_const a).div_const 2) R,tsum_div_const,tsum_div_const,tsum_mul_left] at M
  have X:=div_le_div_of_nonneg_right B A
  have Y:c*a^2/a=c*a:=by field_simp [A0] <;>ring
  rw [Y] at X
  change (∑'q:ℕ+,(sqrt (e q)+sqrt (f q)))≤(c/2+positiveReciprocalSquareSum)*a
  change (∑'q:ℕ+,(sqrt (e q)+sqrt (f q)))≤(∑'q:ℕ+,(q.val:ℝ)^2*(e q+f q))/a/2+a*positiveReciprocalSquareSum at M
  calc
    _≤_:=M
    _≤c*a/2+a*positiveReciprocalSquareSum:=add_le_add (div_le_div_of_nonneg_right X (by norm_num : (0:ℝ)≤2)) le_rfl
    _=_:=by ring

#print axioms positive_frequency_pair_scaled_sqrt_strength
end AdS4CFT3.DiskQES.Angular
