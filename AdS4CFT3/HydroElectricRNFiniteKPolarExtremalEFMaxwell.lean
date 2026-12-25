import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFBackground
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellConservation
/-!
# Actual all four extremal EF Maxwell divergence equations

This exterior statement uses the true extremal invariant second
derivatives only. It independently identifies the entire actual
covariant Maxwell displacement and its true radial derivative.
No assumption on fourth derivatives or hot family is needed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

def extremeEFDensity (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ) (i j:Fin 4):ℂ:=
  let A:=extremeEFInput F s ψ ψd v vd
  efDensityPert A.a (A.f u) A.s A.k (A.output u)
    (efMaxwellSlope A u (extremeVdd F s ψ ψd v vd u)) i j

lemma extremeEFDensity_eq (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    extremeEFDensity F s ψ ψd v vd u i j=
      efDensityMatrix (-v u/(F.K:ℂ)) (-F.k/(F.K:ℂ)^2*vd u)
        (F.k*s/(F.K:ℂ)^2*v u) i j:=by
  let A:=extremeEFInput F s ψ ψd v vd
  have J:=extreme_ef_point_jets F S s0 L U
  obtain ⟨P,V⟩:=extreme_ef_residuals F S s0 L U
  have K:(A.b u).K=(F.K:ℂ):=extreme_ef_k F s ψ ψd v vd
  have k:A.k^2= -(A.b u).K:=by rw [K];exact F.k_sq
  have m:=density_vu_onshell (A.b u) A.k (A.j u) (extremeVdd F s ψ ψd v vd u)
    J.a0 J.q0 (ofReal_ne_zero.mpr U.1.ne') J.H0 P V
  have n:=density_vz_invariant (A.b u) A.k (A.j u)
  have p:=density_uz_invariant (A.b u) A.k (A.j u) J.a0 J.q0 J.H0 k
  unfold extremeEFDensity
  rw [ef_density_components]
  change efDensityMatrix (efDensVU A.a (A.f u) A.s (A.output u) (efMaxwellSlope A u _))
    (efDensVZ A.k (A.output u)) (efDensUZ A.a (A.f u) A.k (A.output u)) i j=_
  change efDensVU A.a (A.f u) A.s (A.output u) (efMaxwellSlope A u _)= -A.v u at m
  change efDensVZ A.k (A.output u)= -A.k/(A.b u).K*(A.j u).vd at n
  change efDensUZ A.a (A.f u) A.k (A.output u)=A.k*A.s/(A.b u).K*(A.j u).v at p
  have freq:A.s=s:=extreme_ef_s F s ψ ψd v vd
  rw [m,n,p,K,freq]
  have e0: -A.v u= -v u/(F.K:ℂ):=by
    change - (v u/(F.K:ℂ))= -v u/(F.K:ℂ)
    ring
  have e1:-A.k/(F.K:ℂ)*(A.j u).vd= -F.k/(F.K:ℂ)^2*vd u:=by
    change -F.k/(F.K:ℂ)*(vd u/(F.K:ℂ))=_
    ring
  have e2:A.k*s/(F.K:ℂ)*(A.j u).v= F.k*s/(F.K:ℂ)^2*v u:=by
    change F.k*s/(F.K:ℂ)*(v u/(F.K:ℂ))=_
    ring
  rw [e0,e1,e2]


structure ExtremeEFMaxwellOn (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  trueGaugeD:∀u∈Ioo (0:ℝ) 1,∀i:Fin 4,
    let A:=extremeEFInput F s ψ ψd v vd
    HasDerivAt (fun x=>invariantMaxwellVector (A.output x) i)
      (invariantMaxwellVector (efMaxwellSlope A u (extremeVdd F s ψ ψd v vd u)) i) u
  divergence:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Jd:ℂ,
    HasDerivAt (fun x=>extremeEFDensity F s ψ ψd v vd x 1 j) Jd u∧
      s*extremeEFDensity F s ψ ψd v vd u 0 j+
        Jd+F.k*extremeEFDensity F s ψ ψd v vd u 2 j=0

theorem extreme_ef_maxwell_on (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd):
    ExtremeEFMaxwellOn F s ψ ψd v vd:=by
  constructor
  · intro u U i
    exact efMaxwellSlope_actual (extreme_ef_point_jets F S s0 L U) i
  · intro u U j
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    let Jd:=efDensityMatrix (-vd u/(F.K:ℂ)) 0
      (F.k*s/(F.K:ℂ)^2*vd u) 1 j
    refine ⟨Jd,?_,?_⟩
    · have E:(fun x=>extremeEFDensity F s ψ ψd v vd x 1 j)=ᶠ[𝓝 u] fun x=>
          efDensityMatrix (-v x/(F.K:ℂ)) (-F.k/(F.K:ℂ)^2*vd x)
            (F.k*s/(F.K:ℂ)^2*v x) 1 j:=by
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
        exact extremeEFDensity_eq F S s0 L X 1 j
      exact (densityRadial_deriv (s:=s) (k:=F.k) (K:=(F.K:ℂ)) D j).congr_of_eventuallyEq E
    · rw [extremeEFDensity_eq F S s0 L U 0 j,extremeEFDensity_eq F S s0 L U 2 j]
      exact densityDivergence_zero (ofReal_ne_zero.mpr F.Kpos.ne') F.k_sq j


theorem ExtremePhysicalFamily.actual_extremal_EF_Maxwell (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s G) M (F.normalFromPair s M G ψ v) ψ ψd v vd ∧
      UVWard 3 F.q (F.w s) M G (F.normalFromPair s M G ψ v) ∧
      ExtremeEFMaxwellOn F s ψ ψd v vd:=by
  obtain ⟨ψ,ψd,v,vd,L,B,W⟩:=F.actual_coupled_extremal S s0 M G
  exact ⟨ψ,ψd,v,vd,L,B,W,extreme_ef_maxwell_on F S s0 L⟩
end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
