import AdS4CFT3.TwistedOrbitConjugation
import AdS4CFT3.TwistedGeneralLevelRegular
import AdS4CFT3.TwistedActualHandleLimit
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # All-orbit counting, positive absolute growth and exact phase budget
At every rank the all-orbit absolute sum dominates the counted genuine
black-hole branch. The unexpanded signed sum equals the absolute sum
minus twice the total squared imaginary part of the finite handle amplitudes.
Only the latter can produce exponential cancellation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset Filter Set
open scoped Topology
theorem orbit_card_bounds (N k:ℕ)(hN:0<N)(hk:0<k):
    k≤Nat.card (ActiveOrbit N k) ∧ Nat.card (ActiveOrbit N k)*N.factorial^2≤(2*N+(k+1))^(2*N):=by
  classical
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  obtain ⟨x,S,D⟩:=Chamber.Homotopy.level_active_orbits N k hN hk
  let f:=fun a=>mkOrbit (x a) (S a).1 (S a).2
  have inj:Function.Injective f:=by
    intro a b e;have q:orbit (x a)=orbit (x b):=congrArg Subtype.val e
    have mem:x a∈orbit (x a):=⟨(Equiv.refl _,Equiv.refl _),by funext u;cases u <;>rfl⟩
    rw [q] at mem;obtain ⟨h,eq⟩:=mem;apply D a b (Equiv.refl _,Equiv.refl _) h
    apply Eq.trans _ eq.symm;funext u;cases u <;>rfl
  have C:=Nat.card_le_card_of_injective _ inj
  rw [Complex.card_rootsOfUnity] at C
  exact ⟨C,by simpa only [Nat.card_eq_fintype_card] using all_orbit_box_bound hk chosen (fun O=>(chosen_spec O).1) (fun O=>(chosen_spec O).2.1) chosen_distinct⟩
theorem orbit_card_subextensive {k:ℕ}(hk:0<k):Tendsto (fun N=>Real.log (Nat.card (ActiveOrbit N k))/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply subextensive_count (k:=k+1);filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN;exact (orbit_card_bounds N k hN hk).2
def imaginaryMass (N k:ℕ)(hk:0<k):ℝ:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  exact ∑O:ActiveOrbit N k,(spectralAmp k (chosen O)).im^2
theorem full_phase_budget {N k:ℕ}(hk:0<k):orbitTotal N k hk=((orbitAbs N k hk-2*imaginaryMass N k hk:ℝ):ℂ):=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  have real: (orbitTotal N k hk).im=0:=by
    have b:=congrArg Complex.im (orbitTotal_real (N:=N) hk);simp only [Complex.conj_im] at b;linarith
  apply Complex.ext
  · simp only [Complex.ofReal_re];unfold orbitTotal orbitAbs imaginaryMass;rw [Complex.re_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl;intro q _;rw [handle_as_square,norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re];ring
  · simpa only [Complex.ofReal_im] using real
theorem full_absolute_lower {N k:ℕ}(hk:0<k){z:Point N}(h:z∈solutionSet N k)(a:handleAt k z≠0):
    ‖handleAt k z‖≤orbitAbs N k hk:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  unfold orbitAbs;rw [←orbit_weight_mk z h a]
  exact Finset.single_le_sum (fun q _=>norm_nonneg (handleAt k (chosen q))) (mem_univ (mkOrbit z h a))
theorem complete_signed_upper (N k:ℕ)(hk:0<k):‖orbitTotal N k hk‖≤orbitAbs N k hk:=by
  letI:Fintype (ActiveOrbit N k):=@Fintype.ofFinite _ (active_finite hk)
  exact norm_sum_le _ _
namespace Chamber.Homotopy
open Real AdS4CFT3.TwistedContinuumCertificate
theorem all_absolute_attains_gravity (a:ℝ)(ha:a<4*Real.pi^2*rho0/3):∀ᶠ N:ℕ in atTop,a<Real.log (orbitAbs N 1 (by decide))/scaleV N:=by
  filter_upwards [(genuine_handle_limit genuineVacuum genuineVacuum_state).eventually (eventually_gt_nhds ha)] with N H
  have P:=hol_positive (genuineVacuum_state N)
  have w:handleAt 1 (hol (genuineVacuum N))≠0:=by intro e;rw [e] at P;simpa using P
  have W:=full_absolute_lower (by decide:0<1) (endpoint_solution (genuineVacuum_state N)) w
  exact H.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.mpr w) W) (by unfold scaleV;positivity))
end Chamber.Homotopy
#print axioms orbit_card_subextensive
#print axioms full_phase_budget
#print axioms Chamber.Homotopy.all_absolute_attains_gravity
end AdS4CFT3.Twisted.AlgebraicBethe
