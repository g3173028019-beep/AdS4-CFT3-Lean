import AdS4CFT3.ThermalHairPolarCanonicalRadical
import AdS4CFT3.ThermalHairPolarFluxUVScalar

/-!
# Boundary stress/scalar traces distinguish physical constrained polar data

No future-horizon condition is imposed on the *dual* test waves; these
must range over ordinary opposite-frequency constrained Cauchy data.
Conservation of the true ADM form and its five-trace UV limit turn
nondegeneracy at one interior radius into a boundary uniqueness theorem.
This is the step needed to distinguish a genuine pole in some physical
output from cancellation of a particular component.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Canonical
open Set Filter Complex
open scoped Topology

structure Observed (z : ℂ) (log weight s : ℝ→ℂ) (w : ℝ→Cell) (m h j α β : ℂ) : Prop where
  metric : MetricTrace z w m h j
  scalar : BFPacket log weight s w α β
  small : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0)

/-- Standard interior Cauchy completeness on the opposite-frequency constraint
plane, and extraction of its AdS asymptotic coefficients. There is deliberately
no horizon incoming or boundary-source normalization premise on the dual data. -/
def ExteriorDual (R a : ℝ) (d s Z p b M log weight : ℝ→ℂ) (γ lam z : ℂ) :=
  ∀v : Cell,diagonal a (d a) (s a) (Z a) (p a) (b a) γ lam (-z) v=0 →
    ∃y : ℝ→Cell,y a=v ∧ OnShell R d s Z p b M γ lam (-z) y ∧
      ∃n k l f g : ℂ,Observed (-z) log weight s y n k l f g

theorem zero_five_at_boundary {R a : ℝ} {d s Z p b M log weight : ℝ→ℂ} {γ lam z : ℂ}
    (ra : R<a) (dn : d a≠0) (gn : γ≠0) (ln : lam≠0) (lp : lam+2≠0) (zn : z≠0)
    (G : Background R d s Z p b) (I : MetricInfinity d s Z p) (K : Scale log weight)
    (dual : ExteriorDual R a d s Z p b M log weight γ lam z) {w : ℝ→Cell}
    (E : OnShell R d s Z p b M γ lam z w) (O : Observed z log weight s w 0 0 0 0 0) : w a=0 := by
  have rn:=Complex.ofReal_ne_zero.mpr (G.radius.trans ra).ne'
  apply nondegenerate_on_physical rn dn (G.positiveSpeed a ra) ln lp zn gn (Z a) (p a) (b a) (E.hamiltonian a ra)
  intro v hv
  obtain ⟨y,y₀,Y,n,k,l,f,g,H⟩:=dual v hv
  have sn:∀ᶠ r in atTop,s r≠0:=(eventually_gt_atTop R).mono (fun r e=>G.positiveSpeed r e)
  have u:=entire_UV_value (γ:=γ) (lam:=lam) I K sn zn O.metric H.metric O.scalar H.scalar O.small H.small
  have v0:Tendsto (value d s Z p γ lam z w y) atTop (𝓝 0):=by
    simpa [boundaryValue,gravityLimit] using u
  have c:(value d s Z p γ lam z w y)=ᶠ[atTop] fun _=>value d s Z p γ lam z w y a:=by
    filter_upwards [eventually_gt_atTop R] with r er using current_const G E Y zn er ra
  have d0:=tendsto_nhds_unique (tendsto_const_nhds.congr' c.symm) v0
  simpa only [value,y₀] using d0

theorem fixed_ensemble_visible {R a : ℝ} {d s Z p b M log weight : ℝ→ℂ} {γ lam z : ℂ}
    (ra : R<a) (dn : d a≠0) (gn : γ≠0) (ln : lam≠0) (lp : lam+2≠0) (zn : z≠0)
    (G : Background R d s Z p b) (I : MetricInfinity d s Z p) (K : Scale log weight)
    (dual : ExteriorDual R a d s Z p b M log weight γ lam z) {w : ℝ→Cell}
    (E : OnShell R d s Z p b M γ lam z w) (nonzero : w a≠0) {h j β : ℂ}
    (O : Observed z log weight s w 0 h j 0 β) :
    h/2≠0 ∨ -(j+z*h)/2≠0 ∨ 2*γ*β≠0 := by
  by_contra! e
  have h0:h=0:=(div_eq_zero_iff.mp e.1).resolve_right (by norm_num)
  have b0:β=0:=(mul_eq_zero.mp e.2.2).resolve_left (mul_ne_zero (by norm_num) gn)
  have j0:j=0:=by have k:=e.2.1;rw [h0,mul_zero,add_zero] at k;linear_combination -2*k
  rw [h0,j0,b0] at O
  exact nonzero (zero_five_at_boundary ra dn gn ln lp zn G I K dual E O)

theorem mixed_ensemble_visible {R a : ℝ} {d s Z p b M log weight : ℝ→ℂ} {γ lam z : ℂ}
    (ra : R<a) (dn : d a≠0) (gn : γ≠0) (ln : lam≠0) (lp : lam+2≠0) (zn : z≠0)
    (G : Background R d s Z p b) (I : MetricInfinity d s Z p) (K : Scale log weight)
    (dual : ExteriorDual R a d s Z p b M log weight γ lam z) {w : ℝ→Cell}
    (E : OnShell R d s Z p b M γ lam z w) (nonzero : w a≠0) {h j α β κ : ℂ}
    (O : Observed z log weight s w 0 h j α β) (fixed : κ*α-β=0) :
    h/2≠0 ∨ -(j+z*h)/2≠0 ∨ 2*γ*α≠0 := by
  by_contra! e
  have h0:h=0:=(div_eq_zero_iff.mp e.1).resolve_right (by norm_num)
  have a0:α=0:=(mul_eq_zero.mp e.2.2).resolve_left (mul_ne_zero (by norm_num) gn)
  have j0:j=0:=by have k:=e.2.1;rw [h0,mul_zero,add_zero] at k;linear_combination -2*k
  have b0:β=0:=by rw [a0,mul_zero,zero_sub,neg_eq_zero] at fixed;exact fixed
  rw [h0,j0,a0,b0] at O
  exact nonzero (zero_five_at_boundary ra dn gn ln lp zn G I K dual E O)

#print axioms zero_five_at_boundary
#print axioms mixed_ensemble_visible
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Canonical
