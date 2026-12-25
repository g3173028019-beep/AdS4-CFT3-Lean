import AdS4CFT3.DiskQESNonradialHarmonicCrossEntropy

/-!
# Full physical angular orthogonality for arbitrary nonnegative modes

The cubic corrected finite graph contains many integer output
frequencies, including zero and one. The full-circle angular
projection treats zero cosine norm correctly, sine zero identically,
and all unmatched modes orthogonal. These are the exact measures
needed for the arbitrary finite mixed entropy weak pairing.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Harmonic

theorem integer_cosine_mean {n : ℤ} (N : n≠0):
    ∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)=0 := by
  have A:(n.natAbs:ℝ)=|(n:ℝ)|:=by rw [Nat.cast_natAbs,Int.cast_abs]
  have B:0<n.natAbs:=Int.natAbs_pos.mpr N
  have E:(fun φ:ℝ=>cos ((n:ℝ)*φ))=fun φ=>cos ((n.natAbs:ℝ)*φ):=by
    funext φ;rw [A]
    by_cases H:0≤(n:ℝ)
    · rw [abs_of_nonneg H]
    · rw [abs_of_neg (lt_of_not_ge H),neg_mul,cos_neg]
  rw [E];exact nonzero_cosine_mean B

theorem arbitrary_cosine_product (n m : ℕ):
    (∫φ in (0:ℝ)..2*π,cos ((n:ℝ)*φ)*cos ((m:ℝ)*φ))=
      if n=m then (if n=0 then 2*π else π) else 0 := by
  by_cases E:n=m
  · subst m
    by_cases Z:n=0
    · subst n;simp
    · have P:0<n:=Nat.pos_of_ne_zero Z
      rw [if_pos rfl,if_neg Z]
      simpa only [pow_two] using cosine_square_mean P
  · rw [if_neg E]
    have A:(n:ℤ)+(m:ℤ)≠0:=by omega
    have B:(n:ℤ)-(m:ℤ)≠0:=by omega
    have F:(fun φ:ℝ=>cos ((n:ℝ)*φ)*cos ((m:ℝ)*φ))=
      fun φ=>(cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ)+cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ))/2:=by
      funext φ;push_cast
      rw [add_mul,sub_mul,cos_add,cos_sub];ring
    have C:Continuous (fun φ:ℝ=>cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ)):=by fun_prop
    have D:Continuous (fun φ:ℝ=>cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ)):=by fun_prop
    have HA:=integer_cosine_mean A
    have HB:=integer_cosine_mean B
    push_cast at HA HB
    rw [F,intervalIntegral.integral_div,intervalIntegral.integral_add (C.intervalIntegrable _ _) (D.intervalIntegrable _ _)]
    push_cast
    rw [HA,HB,zero_add,zero_div]

theorem arbitrary_sine_product (n m : ℕ):
    (∫φ in (0:ℝ)..2*π,sin ((n:ℝ)*φ)*sin ((m:ℝ)*φ))=
      if n=m ∧ 0<n then π else 0 := by
  by_cases E:n=m
  · subst m
    by_cases Z:n=0
    · subst n;simp
    · have P:0<n:=Nat.pos_of_ne_zero Z
      rw [if_pos ⟨rfl,P⟩]
      simpa only [pow_two] using sine_square_mean P
  · rw [if_neg (fun H=>E H.1)]
    have A:(n:ℤ)+(m:ℤ)≠0:=by omega
    have B:(n:ℤ)-(m:ℤ)≠0:=by omega
    have F:(fun φ:ℝ=>sin ((n:ℝ)*φ)*sin ((m:ℝ)*φ))=
      fun φ=>(cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ)-cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ))/2:=by
      funext φ;push_cast
      rw [add_mul,sub_mul,cos_add,cos_sub];ring
    have C:Continuous (fun φ:ℝ=>cos ((((n:ℤ)+(m:ℤ)):ℝ)*φ)):=by fun_prop
    have D:Continuous (fun φ:ℝ=>cos ((((n:ℤ)-(m:ℤ)):ℝ)*φ)):=by fun_prop
    have HA:=integer_cosine_mean A
    have HB:=integer_cosine_mean B
    push_cast at HA HB
    rw [F,intervalIntegral.integral_div,intervalIntegral.integral_sub (D.intervalIntegrable _ _) (C.intervalIntegrable _ _)]
    push_cast
    rw [HB,HA,sub_self,zero_div]

#print axioms arbitrary_cosine_product
#print axioms arbitrary_sine_product
end AdS4CFT3.DiskQES.Harmonic
