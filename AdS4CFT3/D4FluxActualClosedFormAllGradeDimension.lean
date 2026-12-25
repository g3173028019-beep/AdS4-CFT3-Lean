import AdS4CFT3.D4FluxActualClosedFormRankRecurrence

/-! # Closed formula for every actual joint differential form rank

The four-piece harmonic recurrence already determines the true
dimensions uniquely. Verify the familiar dimension-eight
closed/coclosed form polynomials against the actual recurrence,
including the exterior grade-zero/eight boundary and the
coefficient degree-zero exception. The grade-four result is
the sum of both physical S⁷ three-form curl helicities. It is
derived from actual differential rank, not postulated from
the conventional SO(8) table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualClosedFormAllGradeDimension
open D4FluxActualClosedFormRankRecurrence

def choosePoly (x:ℚ):ℚ:=(x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)*(x+7)/5040
theorem choose_seven (n:ℕ):((n+7).choose 7:ℚ)=choosePoly n:=by
  have H:=Nat.descFactorial_eq_factorial_mul_choose (n+7) 7
  have E:(n+7).descFactorial 7=(n+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)*(n+7):=by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,
      show n+7-6=n+1 by omega,show n+7-5=n+2 by omega,show n+7-4=n+3 by omega,
      show n+7-3=n+4 by omega,show n+7-2=n+5 by omega,show n+7-1=n+6 by omega,
      Nat.sub_zero,mul_one]
    ring
  rw [E] at H
  have Q:=congrArg (fun n:ℕ=>(n:ℚ)) H
  push_cast at Q
  norm_num [Nat.factorial] at Q
  unfold choosePoly
  linarith
def harmonicPoly (x:ℚ):ℚ:=(x+1)*(x+2)*(x+3)^2*(x+4)*(x+5)/360
theorem harmonic_rank_rat (n p:ℕ):(harmonicRank n p:ℚ)=harmonicPoly n*((8:ℕ).choose p:ℚ):=by
  unfold harmonicRank
  by_cases H:n < 2
  · interval_cases n <;>norm_num [harmonicPoly,Nat.choose_eq_zero_of_lt]
  · obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
    rw [Nat.cast_mul,Nat.cast_sub (Nat.choose_le_choose _ (by omega)),
      show m+2+5=m+7 by omega,choose_seven,choose_seven]
    push_cast
    unfold choosePoly harmonicPoly
    ring

/-- A single polynomial by exterior grade, with both outer grades
having a degree-zero scalar exception. -/
def candidate (x:ℚ) (p:ℕ):ℚ:=
  match p with
  | 0|8=>if x=0 then 1 else 0
  | 1|7=>2*(x+4)^2*(x+2)*(x+3)*(x+5)*(x+6)/720
  | 2|6=>2*(x+4)^2*(x+1)*(x+3)*(x+5)*(x+7)/120
  | 3|5=>2*(x+4)^2*(x+1)*(x+2)*(x+6)*(x+7)/48
  | 4=>2*(x+1)*(x+2)*(x+3)*(x+5)*(x+6)*(x+7)/36
  | _=>0

theorem candidate_initial (p:ℕ) (hp:p≤8):candidate 0 p=((8:ℕ).choose p:ℚ):=by
  interval_cases p <;>norm_num [candidate,Nat.choose]
theorem candidate_first (p:ℕ) (hp:1≤p) (hpmax:p≤7):
    harmonicPoly 1*((8:ℕ).choose p:ℚ)=
      candidate 1 p+candidate 0 (p+1)+candidate 0 (p-1):=by
  interval_cases p <;>norm_num [candidate,harmonicPoly,Nat.choose]
theorem candidate_second (m p:ℕ) (hp:1≤p) (hpmax:p≤7):
    harmonicPoly ((m:ℚ)+2)*((8:ℕ).choose p:ℚ)=
      candidate ((m:ℚ)+2) p+candidate ((m:ℚ)+1) (p+1)+
      candidate ((m:ℚ)+1) (p-1)+candidate (m:ℚ) p:=by
  have N:(m:ℚ)+1≠0:=by positivity
  interval_cases p <;>norm_num [candidate,harmonicPoly,Nat.choose,N] <;>ring

theorem dimension_all (n p:ℕ) (hp:p≤8):(jointRank n p:ℚ)=candidate n p:=by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n IH=>
    rcases n with _|n
    · rw [initial]
      exact (candidate_initial p hp).symm
    · by_cases H0:p=0
      · subst p
        rw [bottom _ (by omega)]
        simp [candidate] <;> positivity
      by_cases H8:p=8
      · subst p
        rw [top _ (by omega)]
        simp [candidate] <;> positivity
      have hp1:1≤p:=by omega
      have hp7:p≤7:=by omega
      rcases n with _|m
      · have A:=congrArg (fun k:ℕ=>(k:ℚ)) (first_order p hp1 hp7)
        push_cast at A
        rw [harmonic_rank_rat,IH 0 (by omega) (p+1) (by omega),IH 0 (by omega) (p-1) (by omega)] at A
        have B:=candidate_first p hp1 hp7
        norm_num at A ⊢
        linarith
      · have A:=congrArg (fun k:ℕ=>(k:ℚ)) (second_order m p hp1 hp7)
        push_cast at A
        rw [harmonic_rank_rat,IH (m+1) (by omega) (p+1) (by omega),
          IH (m+1) (by omega) (p-1) (by omega),IH m (by omega) p hp] at A
        change (jointRank (m+2) p:ℚ)=candidate ((m+2:ℕ):ℚ) p
        push_cast at A ⊢
        have B:=candidate_second m p hp1 hp7
        linarith

theorem middle_rank (n:ℕ):(jointRank n 4:ℚ)=
    2*((n:ℚ)+1)*(n+2)*(n+3)*(n+5)*(n+6)*(n+7)/36:=by
  rw [dimension_all n 4 (by omega)]
  rfl
end D4FluxActualClosedFormAllGradeDimension
#print axioms AdS4CFT3.D4FluxActualClosedFormAllGradeDimension.dimension_all
#print axioms AdS4CFT3.D4FluxActualClosedFormAllGradeDimension.middle_rank
