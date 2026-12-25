import AdS4CFT3.TwistedPairedWeight
import AdS4CFT3.TwistedSaddleCount
/-! # Positive trial and positive finite-sector bounds
The phase theorem covers the actual open trial. On an entire conjugate-paired
family, the finite entropy window for the absolute Bethe sum now also holds
for the original complex sum. The full solution set need not be paired. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset RadialBethe
set_option maxHeartbeats 70000
theorem trial_conj (N i:ℕ):starRingEnd ℂ (openX true N i)=openX false N i:=by
  have e:I*trialU false (N+1) (i+1)=starRingEnd ℂ (I*trialU true (N+1) (i+1))+2*(Real.pi:ℂ)*I:=by
    apply Complex.ext <;>simp [trialU,holonomy,cartanPhase,symU,symV,Complex.mul_re,Complex.mul_im] <;>ring
  unfold openX trialX;rw [e,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,Complex.exp_conj]
theorem trial_paired (N:ℕ):paired (fun i:Fin N=>openX true N i)=trialPoint N:=by
  have e:(fun i:Fin N=>starRingEnd ℂ (openX true N i))=(fun i:Fin N=>openX false N i):=funext (fun i=>trial_conj N i)
  exact congrArg (fun b:Fin N→ℂ=>Sum.elim (fun i:Fin N=>openX true N i) b) e
theorem trial_handle_exact (N:ℕ):handleAt 1 (trialPoint N)=universalWeight N:=by
  let M:=fun i j:ℕ=>(openX false N j-I*openX true N i)*(openX true N i-I*openX false N j)
  have m(i j:Fin N):matterAt (trialPoint N) i j=M i j:=rfl
  have v(i j:Fin N):vectorAt (trialPoint N) i j=vectorFac N i j:=by
    change (if i=j then 1 else _)=if (i:ℕ)=(j:ℕ) then 1 else _
    by_cases h:i=j
    · simp only [h,ite_true]
    · rw [if_neg h,if_neg (fun e=>h (Fin.ext e))];rfl
  have two (g:ℕ→ℕ→ℂ):(∏i:Fin N,∏j:Fin N,g i j)=∏i∈range N,∏j∈range N,g i j:=by
    have one (i:Fin N):(∏j:Fin N,g i j)=∏j∈range N,g i j:=Fin.prod_univ_eq_prod_range _ _
    simp_rw [one];exact Fin.prod_univ_eq_prod_range (fun i=>∏j∈range N,g i j) _
  have m1:(∏i:Fin N,∏j:Fin N,matterAt (trialPoint N) i j)=∏i∈range N,∏j∈range N,M i j:=by
    calc
      _=∏i:Fin N,∏j:Fin N,M i j:=Finset.prod_congr rfl (fun i _=>Finset.prod_congr rfl (fun j _=>m i j))
      _=_:=two M
  have v1:(∏i:Fin N,∏j:Fin N,vectorAt (trialPoint N) i j)=∏i∈range N,∏j∈range N,vectorFac N i j:=by
    calc
      _=∏i:Fin N,∏j:Fin N,vectorFac N i j:=Finset.prod_congr rfl (fun i _=>Finset.prod_congr rfl (fun j _=>v i j))
      _=_:=two _
  unfold handleAt universalWeight;rw [m1,v1]
  have c:cartanAt (trialPoint N)=∏i∈range N,(openX true N i*openX false N i)^N:=
    Fin.prod_univ_eq_prod_range (fun i=>(openX true N i*openX false N i)^N) N
  rw [c];rfl
theorem trial_positive (N:ℕ):universalWeight N=(‖universalWeight N‖:ℝ) ∧ 0<(universalWeight N).re:=by
  let x:=fun i:Fin N=>openX true N i
  have e:=paired_nonnegative 1 x (fun i=>open_nonzero true N i)
  rw [show paired x=trialPoint N from trial_paired N,trial_handle_exact] at e
  have nz:=full_weight_regular N
  have eq:universalWeight N=(‖universalWeight N‖:ℝ):=by rw [e,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨eq,?_⟩;rw [eq,Complex.ofReal_re];exact norm_pos_iff.mpr nz
theorem paired_window {α:Type*}[Fintype α]{N k:ℕ}(x:α→Fin N→ℂ)(hx:∀a i,x a i≠0)(w:α)
    (best:∀a,‖handleAt k (paired (x a))‖≤‖handleAt k (paired (x w))‖)(nz:0<‖handleAt k (paired (x w))‖)
    {A:ℝ}(bound:(Fintype.card α:ℝ)≤Real.exp A):
    0≤Real.log ‖∑a,handleAt k (paired (x a))‖-Real.log ‖handleAt k (paired (x w))‖ ∧
    Real.log ‖∑a,handleAt k (paired (x a))‖-Real.log ‖handleAt k (paired (x w))‖≤A:=by
  rw [no_cancellation k univ x (fun a _=>hx a)];exact absolute_window _ w best nz bound
#print axioms trial_positive
#print axioms paired_window
end AdS4CFT3.Twisted.AlgebraicBethe
