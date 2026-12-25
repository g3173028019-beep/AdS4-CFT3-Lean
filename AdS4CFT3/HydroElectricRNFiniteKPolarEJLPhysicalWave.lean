import AdS4CFT3.HydroElectricRNFiniteKPolarEJLAppendix
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantUniqueness
/-!
# Actual Schwarzschild coupled invariant wave (EJL A.3–A.4)

Undo the regular EF phase on the coupled metric/electric
invariants. The canonical radial momenta are multiplied
by the same true optical phase. The resulting strongly
differentiable fields satisfy the independently verified
published EJL coupled equations on every open exterior point,
including the electric invariant's derivative coupling.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

structure CoupledSchwarz (a K:ℝ) (s:ℂ) (ψ ψd p v vd q:ℝ→ℂ):Prop where
  psiDeriv:∀u∈Ioo (0:ℝ) 1,HasDerivAt ψ (ψd u) u
  electricDeriv:∀u∈Ioo (0:ℝ) 1,HasDerivAt v (vd u) u
  psiMomentum:∀u∈Ioo (0:ℝ) 1,p u=(f a u:ℂ)*ψd u
  electricMomentum:∀u∈Ioo (0:ℝ) 1,q u=(f a u:ℂ)*vd u
  psiEquation:∀u∈Ioo (0:ℝ) 1,HasDerivAt p
    ((s^2/(f a u:ℂ)+(ejlV a K u:ℂ))*ψ u-
      (ejlC4Normalized a K u:ℂ)*v u) u
  electricEquation:∀u∈Ioo (0:ℝ) 1,HasDerivAt q
    ((s^2/(f a u:ℂ)+(invariantAlpha a K u:ℂ))*v u-
      (a:ℂ)*(ejlC2Normalized a K u:ℂ)*ψ u+2*(a:ℂ)*(f a u:ℂ)*ψd u) u

lemma sch_field_deriv {a u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1)
    (A:HasDerivAt Y (D u) u):
    HasDerivAt (fieldSch a s Y) (slopeSch a s Y D u) u:=by
  apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul A).congr_deriv
  unfold slopeSch;ring

lemma sch_mom_eq {a u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (F:f a u≠0):momSch a s Y D u=(f a u:ℂ)*slopeSch a s Y D u:=by
  unfold momSch preMomentum slopeSch
  push_cast
  field_simp [ofReal_ne_zero.mpr F] <;>ring

theorem coupled_schwarz_physical {a K:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    {ψ ψd v vd:ℝ→ℂ}
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd):
    CoupledSchwarz a K s (fieldSch a s ψ) (slopeSch a s ψ ψd) (momSch a s ψ ψd)
      (fieldSch a s v) (slopeSch a s v vd) (momSch a s v vd):=by
  constructor
  · intro u U
    obtain ⟨_,_,p,_,_,_,_,_⟩:=A.pairEquation u U
    exact sch_field_deriv ha hot U p
  · intro u U
    obtain ⟨_,_,_,_,v,_,_,_⟩:=A.pairEquation u U
    exact sch_field_deriv ha hot U v
  · intro u U
    exact sch_mom_eq (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  · intro u U
    exact sch_mom_eq (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  · intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    obtain ⟨A₁,A₂,A₃,A₄⟩:=actual_ejl_couplings ha hot K0 U
    rw [A₁,A₂] at L
    have F:HasDerivAt (preMomentum a s ψ ψd)
        (s*ψd u+(ejlV a K u:ℂ)*ψ u-(ejlC4Normalized a K u:ℂ)*v u) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul pd).fun_sub (p.const_mul s)).congr_deriv
      push_cast at L
      linear_combination (norm:=ring) L
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul F).congr_deriv
    unfold fieldSch preMomentum
    push_cast
    field_simp [ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'] <;> ring
  · intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    obtain ⟨A₁,A₂,A₃,A₄⟩:=actual_ejl_couplings ha hot K0 U
    rw [A₃,A₄] at M
    have Q:HasDerivAt (preMomentum a s v vd)
        (s*vd u+(invariantAlpha a K u:ℂ)*v u-
          (a:ℂ)*(ejlC2Normalized a K u:ℂ)*ψ u+
          2*(a:ℂ)*((f a u:ℂ)*ψd u-s*ψ u)) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul bd).fun_sub (b.const_mul s)).congr_deriv
      push_cast at M
      linear_combination (norm:=ring) M
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul Q).congr_deriv
    unfold fieldSch preMomentum slopeSch
    push_cast
    field_simp [ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'] <;> ring

/-- Actual global regular invariant pair realizes the EJL
Schwarzschild coupled physical ODE. The true optical phase
is normalized at the boundary, and the EF fields have the full
physical normal-coefficient UV readout. -/
theorem PhysicalFamily.actual_EJL_coupled_wave (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (F.normal S M A) ψ ψd v vd ∧
      CoupledSchwarz F.a F.K s (fieldSch F.a s ψ) (slopeSch F.a s ψ ψd) (momSch F.a s ψ ψd)
        (fieldSch F.a s v) (slopeSch F.a s v vd) (momSch F.a s v vd) ∧
      Tendsto (fieldSch F.a s ψ) (𝓝[>](0:ℝ)) (𝓝 (ψ 0)) ∧
      Tendsto (fieldSch F.a s v) (𝓝[>](0:ℝ)) (𝓝 (v 0)):=by
  obtain ⟨ψ,ψd,v,vd,L,U⟩:=F.actual_coupled_invariants S M A
  refine ⟨ψ,ψd,v,vd,U,coupled_schwarz_physical F.apos.le F.hot F.Kpos L,?_,?_⟩
  · change Tendsto (fun u=>phase F.a s u*ψ u) _ _
    simpa only [one_mul] using (phase_boundary F.apos.le F.hot s).mul (end_left L.psiC)
  · change Tendsto (fun u=>phase F.a s u*v u) _ _
    simpa only [one_mul] using (phase_boundary F.apos.le F.hot s).mul (end_left L.vC)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

