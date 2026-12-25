import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFPointJets
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFMaxwell
/-!
# Genuine static extremal longitudinal EF Maxwell divergence

The actual static decaying invariant fields yield the
same direct covariant density matrix, with zero temporal
frequency and no artificial continuous horizon derivative.
The exact actual radial Maxwell displacement derivative
is then obtained from the genuine v derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

lemma static_EFDensity_eq (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    extremeEFDensity F 0 ψ ψd v vd u i j=
      efDensityMatrix (-v u/(F.K:ℂ)) (-F.k/(F.K:ℂ)^2*vd u) 0 i j:=by
  let A:=extremeEFInput F 0 ψ ψd v vd
  have J:=static_ef_point_jets F L U
  obtain ⟨P,V⟩:=static_ef_residuals F L U
  have K:(A.b u).K=(F.K:ℂ):=extreme_ef_k F 0 ψ ψd v vd
  have k:A.k^2= -(A.b u).K:=by rw [K];exact F.k_sq
  have m:=density_vu_onshell (A.b u) A.k (A.j u) (extremeVdd F 0 ψ ψd v vd u)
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
  have freq:A.s=0:=extreme_ef_s F 0 ψ ψd v vd
  rw [m,n,p,K,freq]
  have e0: -A.v u= -v u/(F.K:ℂ):=by
    change - (v u/(F.K:ℂ))= -v u/(F.K:ℂ);ring
  have e1:-A.k/(F.K:ℂ)*(A.j u).vd= -F.k/(F.K:ℂ)^2*vd u:=by
    change -F.k/(F.K:ℂ)*(vd u/(F.K:ℂ))=_;ring
  rw [e0,e1]
  simp

theorem static_ef_maxwell_on (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd):
    ExtremeEFMaxwellOn F 0 ψ ψd v vd:=by
  constructor
  · intro u U i
    exact efMaxwellSlope_actual (static_ef_point_jets F L U) i
  · intro u U j
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    let Jd:=efDensityMatrix (-vd u/(F.K:ℂ)) 0 0 1 j
    refine ⟨Jd,?_,?_⟩
    · have E:(fun x=>extremeEFDensity F 0 ψ ψd v vd x 1 j)=ᶠ[𝓝 u] fun x=>
          efDensityMatrix (-v x/(F.K:ℂ)) (-F.k/(F.K:ℂ)^2*vd x)
            (F.k*0/(F.K:ℂ)^2*v x) 1 j:=by
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
        simpa using static_EFDensity_eq F L X 1 j
      have H:HasDerivAt (fun x=>efDensityMatrix (-v x/(F.K:ℂ)) (-F.k/(F.K:ℂ)^2*vd x)
          (F.k*0/(F.K:ℂ)^2*v x) 1 j) Jd u:=by
        simpa [Jd] using densityRadial_deriv (s:=0) (k:=F.k) (K:=(F.K:ℂ)) D j
      exact H.congr_of_eventuallyEq E
    · rw [static_EFDensity_eq F L U 0 j,static_EFDensity_eq F L U 2 j]
      simpa [Jd] using densityDivergence_zero (s:=0) (ofReal_ne_zero.mpr F.Kpos.ne') F.k_sq j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
