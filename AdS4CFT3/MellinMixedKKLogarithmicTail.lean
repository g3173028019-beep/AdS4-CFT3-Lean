import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# Large derivative order of the true 11D charge profile

The optical interior contains a logarithm at x=0; its signature is an
algebraic, not exponential, falloff of the *inward* Taylor coefficients.
The positive moment recurrence gives n cₙ→1 with a fully discrete finite
bound. This is a statement about increasing order after the continuum
edge profile has been fixed, not about exchanging a large-twist and
large-derivative limit for the CFT.
-/
namespace AdS4CFT3.MellinMixedKKLogarithmicTail
open Real Filter Finset
open scoped Topology
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPositiveEdgeData (recurrence)
noncomputable section

/-- Error of the coefficients relative to the singular logarithmic part
−log(1−h), whose nth coefficient for n>0 is 1/n. -/
def err (n:ℕ) : ℝ := n*jet n - 1

/-- Recursion retains the small inhomogeneous term. Dropping it would
incorrectly predict exponential convergence of n cₙ to one. -/
theorem step {n:ℕ} (hn:0<n) :
    err (n+1)=
      (((n:ℝ)+1)^2 / ((n:ℝ)*(2*n+3)))*err n + 1/((n:ℝ)*(2*n+3)) := by
  have h:=recurrence n
  have pos:0<(n:ℝ):=by exact_mod_cast hn
  unfold err;push_cast
  field_simp (disch:=positivity)
  linear_combination (n:ℝ)*((n:ℝ)+1)*h

/-- A stable contraction inequality holds from the third derivative
onward. This comparison uses the exact finite recurrence. -/
theorem comparison {n:ℕ} (hn:3≤n) :
    (((n:ℝ)+1)^2/((n:ℝ)*(2*n+3)))*(1/(n:ℝ)) + 1/((n:ℝ)*(2*n+3))
      ≤ 1/((n:ℝ)+1) := by
  have p:(3:ℝ)≤n:=by exact_mod_cast hn
  obtain ⟨u,hu,eq⟩:∃u:ℝ,0≤u ∧ (n:ℝ)=u+3:=⟨(n:ℝ)-3,by linarith,by ring⟩
  rw [eq]
  field_simp (disch:=positivity)
  nlinarith [sq_nonneg u,pow_nonneg hu 3]

theorem finite_order (n:ℕ) (hn:3≤n) : |err n|≤1/(n:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨_,_,_,h,_,_⟩:=MellinMixedKKInwardJets.first_six
    norm_num [err,h]
  | succ n hn ih =>
    have pos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    rw [step (by omega)]
    calc
      _ ≤ |((n:ℝ)+1)^2/((n:ℝ)*(2*n+3))*err n|+|1/((n:ℝ)*(2*n+3))| := abs_add_le .. 
      _ ≤ (((n:ℝ)+1)^2/((n:ℝ)*(2*n+3)))*(1/(n:ℝ))+1/((n:ℝ)*(2*n+3)) := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤((n:ℝ)+1)^2/((n:ℝ)*(2*n+3))),
          abs_of_nonneg (by positivity : 0≤1/((n:ℝ)*(2*n+3)))]
        exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity : 0≤((n:ℝ)+1)^2/((n:ℝ)*(2*n+3)))) le_rfl
      _ ≤ _ := by push_cast;exact comparison hn

theorem normalized_limit : Tendsto (fun n:ℕ=>(n:ℝ)*jet n) atTop (𝓝 1) := by
  have top:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim:Tendsto err atTop (𝓝 0):=(tendsto_zero_iff_abs_tendsto_zero err).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
     (.of_forall fun _=>abs_nonneg _) ((eventually_ge_atTop 3).mono fun n hn=>finite_order n hn))
  have :=lim.add_const 1
  simpa only [err,sub_add_cancel,zero_add] using this

/-- A concrete lower obstruction to exponentially small inward coefficients. -/
theorem physical_bar (n:ℕ) (hn:3≤n) :
    1/(n:ℝ)-1/(n:ℝ)^2 ≤ jet n ∧ jet n ≤ 1/(n:ℝ)+1/(n:ℝ)^2 := by
  have pos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  obtain ⟨lo,hi⟩:=abs_le.mp (finite_order n hn)
  unfold err at lo hi
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    field_simp (disch:=positivity) at lo ⊢;nlinarith
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    field_simp (disch:=positivity) at hi ⊢;nlinarith

#print axioms normalized_limit
end
end AdS4CFT3.MellinMixedKKLogarithmicTail
