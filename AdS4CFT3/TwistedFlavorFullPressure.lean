import AdS4CFT3.TwistedFlavorFullWilsonSelection
/-! # Uniform absolute-pressure reduction for the complete four-flavor sum
The full absolute pressure differs from the pressure of the largest
actual handle by a rigorously subextensive amount. No a priori
largest-vacuum bound and no phase matching are used. For the signed
sum the missing term is an exact coherence factor: removing it would
incorrectly turn an absolute result into a black-hole index theorem. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Filter Abelian Physical
open scoped Topology

def signedTotal (N k:ℕ)(τ:ℂ)(Y:Four)(hk:0<k)(yn:∀j,Y j≠0):ℂ:=
  withInsertion (N:=N) (τ:=τ) hk yn (fun _=>1) 1
def normBudget (N k:ℕ)(τ:ℂ)(Y:Four)(hk:0<k)(yn:∀j,Y j≠0):NNReal:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact ∑q:Orbit N k τ Y,‖weight q‖₊
def largest (N k:ℕ)(τ:ℂ)(Y:Four)(hk:0<k)(yn:∀j,Y j≠0):NNReal:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact univ.sup (fun q:Orbit N k τ Y=>‖weight q‖₊)

theorem individual_le_peak {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(q:Orbit N k τ Y):
    ‖weight q‖₊≤largest N k τ Y hk yn:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact Finset.le_sup (f:=fun q=>‖weight q‖₊) (mem_univ q)

theorem absolute_sandwich {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    largest N k τ Y hk yn≤normBudget N k τ Y hk yn ∧
    normBudget N k τ Y hk yn≤(Nat.card (Orbit N k τ Y):NNReal)*largest N k τ Y hk yn:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  constructor
  · apply Finset.sup_le;intro q _
    exact single_le_sum (f:=fun q=>‖weight q‖₊) (fun _ _=>bot_le) (mem_univ q)
  · unfold normBudget
    calc ∑q:Orbit N k τ Y,‖weight q‖₊≤∑_:Orbit N k τ Y,largest N k τ Y hk yn:=
           sum_le_sum (fun q _=>individual_le_peak hk yn q)
         _=(Nat.card (Orbit N k τ Y):NNReal)*largest N k τ Y hk yn:=by
           simp [Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem signed_le_absolute {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    ‖signedTotal N k τ Y hk yn‖≤(normBudget N k τ Y hk yn:ℝ):=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  simpa [signedTotal,withInsertion,normBudget] using
    (norm_sum_le (univ:Finset (Orbit N k τ Y)) (fun q=>weight q))

theorem finite_log_gap {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    let A:ℝ:=normBudget N k τ Y hk yn;let M:ℝ:=largest N k τ Y hk yn
    0≤Real.log A-Real.log M ∧ Real.log A-Real.log M≤Real.log (Nat.card (Orbit N k τ Y)):=by
  classical
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  intro A M
  have bounds:=absolute_sandwich (N:=N) (τ:=τ) hk yn
  have lo:M≤A:=by exact_mod_cast bounds.1
  have hi:A≤(Nat.card (Orbit N k τ Y):ℝ)*M:=by exact_mod_cast bounds.2
  by_cases n:Nonempty (Orbit N k τ Y)
  · let q:=Classical.choice n
    have p:0<M:=(norm_pos_iff.mpr (rep_spec q).2.1).trans_le (by exact_mod_cast individual_le_peak hk yn q)
    have a:0<A:=p.trans_le lo
    have c:0<(Nat.card (Orbit N k τ Y):ℝ):=by
      rw [Nat.card_eq_fintype_card];exact_mod_cast Fintype.card_pos_iff.mpr n
    have b:=Real.log_le_log a hi;rw [Real.log_mul c.ne' p.ne'] at b
    exact ⟨sub_nonneg.mpr (Real.log_le_log p lo),by linarith only [b]⟩
  · letI:IsEmpty (Orbit N k τ Y):=not_nonempty_iff.mp n
    simp [A,M,normBudget,largest]

/-- Uniform in the fugacities themselves: even explicit rank dependence
does not induce an entropy of order N^(3/2). This is an equality of
leading *absolute* pressures only, with no claim that the largest
handle is the canonical one. -/
theorem absolute_minus_largest_subleading {k:ℕ}(hk:0<k)(τ:ℕ→ℂ)(Y:ℕ→Four)(yn:∀N j,Y N j≠0):
    Tendsto (fun N:ℕ=>(Real.log (normBudget N k (τ N) (Y N) hk (yn N):ℝ)-
      Real.log (largest N k (τ N) (Y N) hk (yn N):ℝ))/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply squeeze_zero' _ _ (actual_ensemble_entropy (τ:=τ) hk yn)
  · exact Eventually.of_forall (fun N=>div_nonneg (finite_log_gap (N:=N) (τ:=τ N) hk (yn N)).1 (by positivity))
  · exact Eventually.of_forall (fun N=>div_le_div_of_nonneg_right (finite_log_gap (N:=N) (τ:=τ N) hk (yn N)).2 (by positivity))

def retained (N k:ℕ)(τ:ℂ)(Y:Four)(hk:0<k)(yn:∀j,Y j≠0):ℝ:=
  ‖signedTotal N k τ Y hk yn‖/(normBudget N k τ Y hk yn:ℝ)

theorem retained_bounds {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    0≤retained N k τ Y hk yn ∧ retained N k τ Y hk yn≤1:=by
  unfold retained
  have a:0≤(normBudget N k τ Y hk yn:ℝ):=NNReal.coe_nonneg _
  by_cases e:(normBudget N k τ Y hk yn:ℝ)=0
  · simp [e]
  · exact ⟨div_nonneg (norm_nonneg _) a,(div_le_one (lt_of_le_of_ne a (Ne.symm e))).mpr (signed_le_absolute hk yn)⟩

theorem exact_phase_defect {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(nonzero:signedTotal N k τ Y hk yn≠0):
    Real.log ‖signedTotal N k τ Y hk yn‖=
      Real.log (normBudget N k τ Y hk yn:ℝ)+Real.log (retained N k τ Y hk yn):=by
  have p:=norm_pos_iff.mpr nonzero;have a:=p.trans_le (signed_le_absolute hk yn)
  unfold retained;rw [Real.log_div p.ne' a.ne'];ring

#print axioms absolute_minus_largest_subleading
#print axioms exact_phase_defect
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
