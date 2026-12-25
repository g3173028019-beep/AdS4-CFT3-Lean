import AdS4CFT3.TwistedFlavorDoubleCoverPositiveReal
import AdS4CFT3.TwistedFlavorRankOneOriginalFibres
/-! # No phase cancellation in the entire order-two-fixed rank-two sector
At physical relative topological fugacity one the ratio of the two
reduced rank-one holonomies is a root of unity, not just a nonzero
complex number. This gives node-conjugation up to a common phase on
every reduced root and proves strict positivity of every active
rank-two fixed weight. At a nongeneric fugacity the fixed support may
be empty; the statement of positivity keeps track of that possibility. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

theorem reduced_rank_one_projective {k:ℕ}{Y:Four}{v:Point 1}(hk:0<k)
    (nz:∀u,v u≠0)(sol:∀u,fourRows k 1 Y v u=1):ProjectiveReal v:=by
  let x:=v (low 0)
  let y:=v (high 0)
  let r:=y/x
  have xn:x≠0:=nz _
  have yn:y≠0:=nz _
  have rk:r^k=1:=((FiniteBethe.diagonal_factorization (scattering Y) k xn).mp ((One.original_rows_iff k Y v).mp sol)).2
  have normrk:‖r‖^k=1:=by simpa only [norm_pow,norm_one] using congrArg norm rk
  have ur:‖r‖=1:=(pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp normrk
  have ci:starRingEnd ℂ r*r=1:=by rw [Complex.conj_mul',ur];norm_num
  have yr:y=x*r:=by dsimp [r];field_simp [xn]
  have ys:starRingEnd ℂ y*r=starRingEnd ℂ x:=by
    conv_lhs => rw [yr,map_mul,mul_assoc,ci,mul_one]
  let c:=starRingEnd ℂ y/x
  have cn:c≠0:=div_ne_zero (by simpa only [ne_eq,map_eq_zero] using yn) xn
  have loweq:c*x=starRingEnd ℂ y:=div_mul_cancel₀ _ xn
  have hieq:c*y=starRingEnd ℂ x:=by
    calc c*y=starRingEnd ℂ y*r:=by dsimp [c,r];ring
         _=_:=ys
  refine ⟨c,cn,congrArg supportOrbit ?_⟩
  funext u;cases u with
  | inl i=>fin_cases i;exact loweq.symm
  | inr j=>fin_cases j;exact hieq.symm

theorem every_fixed_two_color_positive {k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(q:Fixed 1 k 1 Y):
    ∃a:ℝ,0<a ∧ weight q.val=(a:ℂ):=by
  obtain ⟨z,nz,R,sol,base,odd,on⟩:=(fixed_iff_original_cover hk (phase_nz h) q.val).mp q.property
  have proj:=reduced_rank_one_projective (v:=squarePoint z) hk (fun u=>pow_ne_zero _ (nz u)) sol
  have act:fourHandle (2*k) 1 Y (liftPoint z)≠0:=(original_cover_active_iff nz R sol base).mpr odd
  obtain ⟨a,p,pos⟩:=projectively_real_cover_positive (by decide:0<1) hk h nz R sol act proj
  have w:=every_weighted_rep (by omega:0<2*k) (phase_nz h) on
  exact ⟨a,p,w.2.1.symm.trans pos⟩

def fixedBudget {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):ℝ:=by
  letI:Fintype (Fixed m k 1 Y):=fixedFinite hk (phase_nz h)
  exact ∑q:Fixed m k 1 Y,‖weight q.val‖

theorem exact_fixed_two_color_phase {k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    fixedSectorSum (m:=1) (τ:=1) hk (phase_nz h)=(fixedBudget (m:=1) hk h:ℂ):=by
  letI:Fintype (Fixed 1 k 1 Y):=fixedFinite hk (phase_nz h)
  unfold fixedSectorSum fixedBudget
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro q _
  obtain ⟨a,p,e⟩:=every_fixed_two_color_positive hk h q
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]

theorem rank_two_fixed_budget_pos_iff {k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    0<fixedBudget (m:=1) hk h ↔ Nonempty (Fixed 1 k 1 Y):=by
  letI:Fintype (Fixed 1 k 1 Y):=fixedFinite hk (phase_nz h)
  unfold fixedBudget
  constructor
  · intro pos;by_contra empty
    haveI:IsEmpty (Fixed 1 k 1 Y):=not_nonempty_iff.mp empty
    simp only [univ_eq_empty,sum_empty,lt_self_iff_false] at pos
  · intro nonempty;letI:=nonempty
    apply Finset.sum_pos _ univ_nonempty
    intro q _
    obtain ⟨a,p,e⟩:=every_fixed_two_color_positive hk h q
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p];exact p

#print axioms reduced_rank_one_projective
#print axioms exact_fixed_two_color_phase
#print axioms rank_two_fixed_budget_pos_iff
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
