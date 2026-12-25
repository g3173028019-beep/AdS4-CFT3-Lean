import AdS4CFT3.D4FluxHalfBPSLaguerreMeasure

/-! # Radial size as an observable of the reduced half-BPS M2 oscillator

Compute the matrix of multiplication by the rescaled radius squared,
not just the energy spectrum. In dμ=r dr the normalized matrix has
diagonal 2n+1 and the two nearest-neighbor entries −n and −(n+1).
The minus signs refer to the convention L_n(0)=1; flipping successive
one-particle phases changes them, but not the transition probabilities.
The finite-band selection and virial expectation follow from the actual
radial integral, without assuming a three-term Laguerre recurrence. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSRadiusTransitions
open MeasureTheory Set
open D4FluxHalfBPSRadialLaguerre (coeff wave)
open D4FluxHalfBPSLaguerreGram (mono monomial_value)
open D4FluxHalfBPSLaguerreMeasure (moment weighted)
def entry (n m j:ℕ):ℝ:=coeff m j*mono n (j+1)
def band (n m:ℕ):ℝ:=∑j∈Finset.range (m+1),entry n m j
def measured (n m:ℕ):ℝ:=∫x in Ioi (0:ℝ),x*weighted n m x
theorem expand (n m:ℕ) (x:ℝ):
    x*weighted n m x=∑j∈Finset.range (m+1),∑i∈Finset.range (n+1),
      (coeff m j*coeff n i)*moment (j+1+i) x :=by
  rw [D4FluxHalfBPSLaguerreMeasure.expand,D4FluxHalfBPSLaguerreMeasure.doubleSum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  simp only [moment,pow_add,pow_one];ring
theorem integral (n m:ℕ):measured n m=band n m :=by
  simp_rw [measured,expand]
  have S (j i:ℕ):IntegrableOn (fun x=>(coeff m j*coeff n i)*moment (j+1+i) x) (Ioi 0):=
    (D4FluxHalfBPSLaguerreMeasure.exists_moment _).const_mul _
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>S j i))]
  unfold band;apply Finset.sum_congr rfl;intro j _
  rw [integral_finsetSum _ (fun i _=>S j i),entry,mono,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;rw [integral_const_mul,D4FluxHalfBPSLaguerreMeasure.true_moment];ring
theorem symmetric (n m:ℕ):band n m=band m n :=by
  rw [←integral,←integral];unfold measured
  apply setIntegral_congr_fun measurableSet_Ioi;intro x _;unfold weighted;ring
theorem cutoff (n m j:ℕ) (H:j+1<n):entry n m j=0:=by
  simp [entry,monomial_value,Nat.choose_eq_zero_of_lt H]
theorem outside (n m:ℕ) (H:m+1<n):band n m=0:=by
  unfold band;apply Finset.sum_eq_zero;intro j J;exact cutoff n m j (by have:=Finset.mem_range.mp J;omega)
theorem parity (n:ℕ):((-1:ℝ)^n)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
theorem diagonal_term (n:ℕ):entry n n n=((n:ℝ)+1)^2 :=by
  have F:(n.factorial:ℝ)≠0:=by positivity
  calc _=((n:ℝ)+1)^2*((-1:ℝ)^n)^2:=by
         simp only [entry,coeff,monomial_value,Nat.choose_self,Nat.choose_succ_self_right,
           Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one];field_simp [F] <;>ring
       _=_:=by rw [parity];ring
theorem prior_term (n:ℕ):entry (n+1) (n+1) n= -((n:ℝ)+1)^2 :=by
  have F:(n.factorial:ℝ)≠0:=by positivity
  calc _= -((n:ℝ)+1)^2*((-1:ℝ)^n)^2:=by
         simp only [entry,coeff,monomial_value,Nat.choose_self,Nat.choose_succ_self_right,
           Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];field_simp [F] <;>ring
       _=_:=by rw [parity];ring
theorem raising_term (n:ℕ):entry (n+1) n n= -((n:ℝ)+1) :=by
  have F:(n.factorial:ℝ)≠0:=by positivity
  calc _= -((n:ℝ)+1)*((-1:ℝ)^n)^2:=by
         simp only [entry,coeff,monomial_value,Nat.choose_self,Nat.factorial_succ,
           Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];field_simp [F] <;>ring
       _=_:=by rw [parity];ring
theorem diagonal (n:ℕ):band n n=2*(n:ℝ)+1:=by
  cases n with
  | zero=>norm_num [band,diagonal_term]
  | succ n=>
    rw [band,Finset.sum_range_succ,Finset.sum_range_succ]
    have z:(∑j∈Finset.range n,entry (n+1) (n+1) j)=0:=by
      apply Finset.sum_eq_zero;intro j J;exact cutoff _ _ _ (by have:=Finset.mem_range.mp J;omega)
    rw [z,prior_term,diagonal_term];push_cast;ring
theorem raising (m:ℕ):band (m+1) m= -((m:ℝ)+1):=by
  rw [band,Finset.sum_range_succ,raising_term]
  have z:(∑j∈Finset.range m,entry (m+1) m j)=0:=by
    apply Finset.sum_eq_zero;intro j J;exact cutoff _ _ _ (by have:=Finset.mem_range.mp J;omega)
  rw [z,zero_add]
def physical (n m:ℕ):ℝ:=2*∫r in Ioi (0:ℝ),r^3*wave n r*wave m r
theorem normalized (n m:ℕ):physical n m=band n m:=by
  rw [physical,←integral_const_mul,←integral,measured]
  have E:=integral_comp_rpow_Ioi_of_pos (g:=fun x=>x*weighted n m x) (by norm_num:0<(2:ℝ))
  rw [←E];apply setIntegral_congr_fun measurableSet_Ioi;intro r _
  norm_num [Real.rpow_two,D4FluxHalfBPSLaguerreMeasure.square_substitution,smul_eq_mul];ring
theorem matrix (n m:ℕ):physical n m=
    if n=m then 2*(n:ℝ)+1 else if n=m+1 then -(n:ℝ) else if m=n+1 then -(m:ℝ) else 0 :=by
  rw [normalized]
  by_cases E:n=m
  · subst m;simp [diagonal]
  by_cases U:n=m+1
  · subst n;simp [raising]
  by_cases L:m=n+1
  · subst m;rw [symmetric,raising];simp [U]
  simp only [E,U,L,ite_false]
  rcases lt_trichotomy n m with T|T|T
  · rw [symmetric];exact outside _ _ (by omega)
  · contradiction
  · exact outside _ _ (by omega)
end AdS4CFT3.D4FluxHalfBPSRadiusTransitions
#print axioms AdS4CFT3.D4FluxHalfBPSRadiusTransitions.matrix
