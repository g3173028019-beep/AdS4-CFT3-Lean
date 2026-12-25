import AdS4CFT3.HydroElectricRNFiniteKPolarComponentIVP
import AdS4CFT3.HydroElectricRNFiniteKPolarEJLPhysicalWave
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-!
# Actual C¹ invariant forcing for the component reconstruction IVP

The original polar gauge invariants of the true global ingoing
solution are sufficiently regular throughout the open exterior
for component reconstruction. Their EF second derivatives are
continuous by the evaluated rational coupling matrix; the true
optical phase then gives C¹ physical Φ,A,A′ forcing. This joins
the local component existence theorem to actual, rather than
arbitrary, causal holographic source data.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

lemma c1_of_continuous_slope {Y D:ℝ→ℂ} {u:ℝ} (U:u∈Ioo 0 1)
    (A:∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (D x) x)
    (C:ContinuousOn D (Ioo 0 1)):ContDiffAt ℝ 1 Y u:=by
  have L:ContDiffOn ℝ 1 Y (Ioo 0 1):=by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    constructor
    · exact fun x X=>(A x X).differentiableAt.differentiableWithinAt
    · apply C.congr
      intro x X
      exact (A x X).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn x X)
  exact L.contDiffAt (Ioo_mem_nhds U.1 U.2)

def psiForce (a K:ℝ) (s:ℂ) (ψ ψd v:ℝ→ℂ) (u:ℝ):ℂ:=
  (((invariantAlpha a K u+(c0 a-8*a*u)*invariantBeta a K u:ℝ):ℂ)*ψ u+
    (4*invariantBeta a K u:ℝ)*v u-((fp a u:ℂ)-2*s)*ψd u)/(f a u:ℂ)
def vForce (a K:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  (((a*invariantDen a K u*invariantBeta a K u:ℝ):ℂ)*ψ u+
    (invariantAlpha a K u:ℂ)*v u+
    (a:ℂ)*(2*(f a u:ℂ)*ψd u+((fp a u:ℂ)-2*s)*ψ u)-
    ((fp a u:ℂ)-2*s)*vd u)/(f a u:ℂ)

lemma actual_invariant_forces {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K)
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt ψ (ψd u) u ∧ HasDerivAt v (vd u) u ∧
    HasDerivAt ψd (psiForce a K s ψ ψd v u) u ∧
    HasDerivAt vd (vForce a K s ψ ψd v vd u) u:=by
  obtain ⟨Z,W,p,pd,b,bd,L,M⟩:=A.pairEquation u U
  obtain ⟨A₁,A₂,A₃,A₄⟩:=actual_coupled_coefficients ha hot K0 ⟨U.1.le,U.2.le⟩
  rw [A₁,A₂] at L
  rw [A₃,A₄] at M
  have fn:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  refine ⟨p,b,pd.congr_deriv ?_,bd.congr_deriv ?_⟩
  · unfold psiForce
    apply (eq_div_iff fn).mpr
    linear_combination (norm:=ring) L
  · unfold vForce
    apply (eq_div_iff fn).mpr
    linear_combination (norm:=ring) M

lemma invariant_coeff_continuous {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K):
    ContinuousOn (fun u=>(invariantAlpha a K u:ℂ)) (Ioo 0 1) ∧
    ContinuousOn (fun u=>(invariantBeta a K u:ℂ)) (Ioo 0 1) :=by
  have F:Continuous (f a):=continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv a u).continuousAt)
  have D:Continuous (fp a):=by
    unfold fp
    exact ((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul (continuous_id.pow 3)))
  have C:Continuous (invariantDen a K):=by
    unfold invariantDen
    exact (continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))
  constructor <;>intro u U
  · have H:invariantDen a K u≠0:=(invariant_den_positive ha hot K0 ⟨U.1.le,U.2.le⟩).ne'
    apply ContinuousAt.continuousWithinAt
    unfold invariantAlpha
    exact Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.add ((continuousAt_const.mul F.continuousAt).div C.continuousAt H))
  · have H:invariantDen a K u≠0:=(invariant_den_positive ha hot K0 ⟨U.1.le,U.2.le⟩).ne'
    apply ContinuousAt.continuousWithinAt
    unfold invariantBeta
    exact Complex.continuous_ofReal.continuousAt.comp
      ((((continuousAt_const.mul continuousAt_id).add D.continuousAt).neg.div C.continuousAt H).add
        (((continuousAt_const.mul F.continuousAt).mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
          (C.continuousAt.pow 2) (pow_ne_zero 2 H)))

theorem invariant_pair_c1 {a K:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K)
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    ContDiffAt ℝ 1 ψ u ∧ ContDiffAt ℝ 1 v u ∧
    ContDiffAt ℝ 1 ψd u ∧ ContDiffAt ℝ 1 vd u:=by
  have pc:=A.psiC.mono Ioo_subset_Icc_self
  have qc:=A.psiSlopeC.mono Ioo_subset_Icc_self
  have vc:=A.vC.mono Ioo_subset_Icc_self
  have dc:=A.vSlopeC.mono Ioo_subset_Icc_self
  obtain ⟨ac,bc⟩:=invariant_coeff_continuous ha hot K0
  have fC:ContinuousOn (fun x=>(f a x:ℂ)) (Ioo 0 1):=
    (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv a u).continuousAt))).continuousOn
  have fpC:ContinuousOn (fun x=>(fp a x:ℂ)) (Ioo 0 1):=
    (Complex.continuous_ofReal.comp (show Continuous (fp a) by unfold fp; exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul (continuous_id.pow 3)))).continuousOn
  have hC:ContinuousOn (fun x=>(invariantDen a K x:ℂ)) (Ioo 0 1):=
    (Complex.continuous_ofReal.comp (show Continuous (invariantDen a K) by unfold invariantDen; exact (continuous_const.add (continuous_const.mul continuous_id)).sub (continuous_const.mul (continuous_id.pow 2)))).continuousOn
  have fn:∀x∈Ioo (0:ℝ) 1,(f a x:ℂ)≠0:=fun x X=>ofReal_ne_zero.mpr
    (exterior_positive ha hot ⟨X.1.le,X.2⟩).ne'
  have cc:ContinuousOn (fun x:ℝ=>(c0 a:ℂ)-8*(a:ℂ)*x) (Ioo 0 1):=
    continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.const_mul (8*(a:ℂ)))
  have pC:ContinuousOn (psiForce a K s ψ ψd v) (Ioo 0 1):=by
    unfold psiForce
    push_cast
    exact ((((ac.add (cc.mul bc)).mul pc).add
      ((bc.const_mul 4).mul vc)).sub ((fpC.sub continuousOn_const).mul qc)).div fC fn
  have vC:ContinuousOn (vForce a K s ψ ψd v vd) (Ioo 0 1):=by
    unfold vForce
    push_cast
    exact ((((((hC.const_mul (a:ℂ)).mul bc).mul pc).add (ac.mul vc)).add
      ((((fC.const_mul 2).mul qc).add ((fpC.sub continuousOn_const).mul pc)).const_mul (a:ℂ))).sub
      ((fpC.sub continuousOn_const).mul dc)).div fC fn
  exact ⟨c1_of_continuous_slope U (fun x X=>(actual_invariant_forces ha hot K0 A X).1) qc,
    c1_of_continuous_slope U (fun x X=>(actual_invariant_forces ha hot K0 A X).2.1) dc,
    c1_of_continuous_slope U (fun x X=>(actual_invariant_forces ha hot K0 A X).2.2.1) pC,
    c1_of_continuous_slope U (fun x X=>(actual_invariant_forces ha hot K0 A X).2.2.2) vC⟩

lemma phase_c1 {a:ℝ} (ha:0≤a) (hot:a<3) (s:ℂ) {u:ℝ} (U:u∈Ioo 0 1):
    ContDiffAt ℝ 1 (phase a s) u:=by
  have d:∀x∈Ioo (0:ℝ) 1,HasDerivAt (phase a s) (-s/(f a x:ℂ)*phase a s x) x:=
    fun x X=>(phaseD ha hot ⟨X.1.le,X.2⟩ s).congr_deriv (by rw [ofReal_inv];ring)
  have C:ContinuousOn (phase a s) (Ioo 0 1):=fun x X=>(d x X).continuousAt.continuousWithinAt
  have fC:ContinuousOn (fun x=>(f a x:ℂ)) (Ioo 0 1):=
    (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr (fun u=>(fp_is_deriv a u).continuousAt))).continuousOn
  exact c1_of_continuous_slope U d
    ((continuousOn_const.div fC (fun x X=>ofReal_ne_zero.mpr
      (exterior_positive ha hot ⟨X.1.le,X.2⟩).ne')).mul C)

theorem physical_invariant_forcing_c1 {a K ν:ℝ} {s:ℂ}
    {ψ ψd v vd:ℝ→ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    ContDiffAt ℝ 1 (fun x=>fieldSch a s ψ x/(K:ℂ)) u ∧
    ContDiffAt ℝ 1 (fun x=>fieldSch a s v x/((K:ℂ)*(ν:ℂ))) u ∧
    ContDiffAt ℝ 1 (fun x=>slopeSch a s v vd x/((K:ℂ)*(ν:ℂ))) u:=by
  obtain ⟨p,b,pd,bd⟩:=invariant_pair_c1 ha hot K0 A U
  have C:=phase_c1 ha hot s U
  have fC:ContDiffAt ℝ 1 (fun x=>(f a x:ℂ)) u:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp u
      ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 3))).add (contDiffAt_const.mul (contDiffAt_id.pow 4)))
  have fn:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  refine ⟨?_,?_,?_⟩
  · exact (C.mul p).div_const _
  · exact (C.mul b).div_const _
  · have F:ContDiffAt ℝ 1 (fun x:ℝ=>(((f a x)⁻¹:ℝ):ℂ)) u:=by
      rw [show (fun x:ℝ=>(((f a x)⁻¹:ℝ):ℂ))=(fun x:ℝ=>(f a x:ℂ))⁻¹ by
        funext x; exact ofReal_inv (f a x)]
      exact fC.inv fn
    exact (C.mul (bd.sub ((contDiffAt_const.mul F).mul b))).div_const _

 /-- For the actual physical invariants and any fixed interior
component initial value, there is a true local component solution
of the original invariant/constraint equations. -/
theorem PhysicalFamily.actual_local_component (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources) {u:ℝ} (U:u∈Ioo 0 1) (p:ComponentVector):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (F.normal S M A) ψ ψd v vd ∧
      ∃g:ℝ→ComponentVector, g u=p ∧ ∃ε>0, Ioo (u-ε) (u+ε)⊆Ioo (0:ℝ) 1 ∧
      ∀x∈Ioo (u-ε) (u+ε),
        HasDerivAt g (transportVector F.a F.K F.μ F.q (F.w s)
          (fun t=>fieldSch F.a s ψ t/(F.K:ℂ))
          (fun t=>fieldSch F.a s v t/((F.K:ℂ)*(F.μ:ℂ)))
          (fun t=>slopeSch F.a s v vd t/((F.K:ℂ)*(F.μ:ℂ))) x (g x)) x:=by
  obtain ⟨ψ,ψd,v,vd,L,T⟩:=F.actual_coupled_invariants S M A
  obtain ⟨C,D,E⟩:=physical_invariant_forcing_c1 (ν:=F.μ) F.apos.le F.hot F.Kpos L U
  obtain ⟨g,g0,r,R,Y,H⟩:=physical_local_component_ivp F.μpos F.hot F.q0 U C D E p
  exact ⟨ψ,ψd,v,vd,L,T,g,g0,r,R,Y,fun x X=>(H x X).1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

