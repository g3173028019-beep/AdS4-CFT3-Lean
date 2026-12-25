import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFC2
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellConservation
/-!
# True physical Maxwell interior equations on analytically continued polar modes
The supplied fourth graph fixes the true displacement and radial derivatives.
No sign restriction on the continued frequency is needed.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma continued_physical_ef_point_jets (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMaxwellPointJets (physicalEFInput F s ψ ψd v vd) u (physicalVdd F s ψ ψd v vd u):=by
  let A:=physicalEFInput F s ψ ψd v vd
  have R:=R4.second
  have L:=R4.second.pair
  obtain ⟨_,_,P,_,V,_,_,_⟩:=L.pairEquation u U
  obtain ⟨fD,HD,_,_⟩:=quad_background_coeffs F s ψ ψd v vd U
  have fD':(A.b u).fp=(fp F.a u:ℂ):=fD
  have HD':(A.b u).Hd=(invariantDenD F.a u:ℂ):=HD
  refine ⟨ofReal_ne_zero.mpr F.apos.ne',ofReal_ne_zero.mpr F.q0,
    ofReal_ne_zero.mpr (invariant_den_positive F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩).ne',
    ?_,?_,?_,P.div_const _,(R.phiSecondD u U).div_const _,V.div_const _,(R.vSecondD u U).div_const _⟩
  · rw [fD']
    exact (fp_is_deriv F.a u).ofReal_comp
  · rw [HD']
    exact (invariantDen_deriv F.a F.K u).ofReal_comp
  · have D:HasDerivAt (fun x:ℝ=>(invariantDenD F.a x:ℂ)) (-8*(F.a:ℂ)) u:=by
      unfold invariantDenD
      push_cast
      apply ((hasDerivAt_const u (c0 F.a:ℂ)).fun_sub
        (Complex.ofRealCLM.hasDerivAt.const_mul (8*(F.a:ℂ)))).congr_deriv
      simp
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (quad_background_coeffs F s ψ ψd v vd X).2.1


lemma continued_physical_ef_residuals (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalEFInput F s ψ ψd v vd
    efPResidual (A.b u) A.k (A.j u)=0∧
    efVResidual (A.b u) A.k (A.j u) (physicalVdd F s ψ ψd v vd u)=0:=by
  let A:=physicalEFInput F s ψ ψd v vd
  let b:=A.b u
  have R:=R4.second
  have L:=R4.second.pair
  obtain ⟨p2,v2,_,pD,_,vD,P,V⟩:=L.pairEquation u U
  have pE:invariantPhiSecond F.a F.K s ψ ψd v vd u=p2:=(R.phiSecondD u U).unique pD
  have vE:invariantVSecond F.a F.K s ψ ψd v vd u=v2:=(R.vSecondD u U).unique vD
  obtain ⟨C₁,C₂,C₃,C₄⟩:=actual_coupled_coefficients F.apos.le F.hot F.Kpos ⟨U.1.le,U.2.le⟩
  rw [C₁,C₂] at P
  rw [C₃,C₄] at V
  obtain ⟨Fp,Hd,α,β⟩:=quad_background_coeffs F s ψ ψd v vd U
  have Fp':b.fp=(fp F.a u:ℂ):=Fp
  have Hd':b.Hd=(invariantDenD F.a u:ℂ):=Hd
  have α':b.α=(invariantAlpha F.a F.K u:ℝ):=α
  have β':b.β=(invariantBeta F.a F.K u:ℝ):=β
  have f':b.f=(f F.a u:ℂ):=rfl
  have H':b.H=(invariantDen F.a F.K u:ℂ):=rfl
  have a':b.a=(F.a:ℂ):=rfl
  have s':efFrequency b A.k=s:=physical_ef_s F s ψ ψd v vd
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  change efPResidual b A.k (A.j u)=0∧efVResidual b A.k (A.j u) (physicalVdd F s ψ ψd v vd u)=0
  constructor
  · unfold efPResidual
    rw [Fp',Hd',α',β',f',s']
    change (f F.a u:ℂ)*(invariantPhiSecond F.a F.K s ψ ψd v vd u/(F.K:ℂ))+
      ((fp F.a u:ℂ)-2*s)*(ψd u/(F.K:ℂ))-
      ((invariantAlpha F.a F.K u:ℂ)+(invariantDenD F.a u:ℂ)*(invariantBeta F.a F.K u:ℂ))*
        (ψ u/(F.K:ℂ))-4*(invariantBeta F.a F.K u:ℂ)*(v u/(F.K:ℂ))=0
    rw [pE]
    unfold invariantDenD
    push_cast at P ⊢
    field_simp [K0]
    linear_combination (norm:=ring) P
  · unfold efVResidual
    rw [Fp',α',β',f',s',H',a']
    change (f F.a u:ℂ)*(invariantVSecond F.a F.K s ψ ψd v vd u/(F.K:ℂ))+
      ((fp F.a u:ℂ)-2*s)*(vd u/(F.K:ℂ))-(invariantAlpha F.a F.K u:ℂ)*(v u/(F.K:ℂ))-
      (F.a:ℂ)*((invariantDen F.a F.K u:ℂ)*(invariantBeta F.a F.K u:ℂ)+(fp F.a u:ℂ)-2*s)*
        (ψ u/(F.K:ℂ))-2*(F.a:ℂ)*(f F.a u:ℂ)*(ψd u/(F.K:ℂ))=0
    rw [vE]
    push_cast at V ⊢
    field_simp [K0]
    linear_combination (norm:=ring) V


lemma continued_actualEFDensity_eq (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R4:PhysicalFourth F s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    actualEFDensity F s ψ ψd v vd u i j=
      efDensityMatrix (-v u/(F.K:ℂ)) (-F.spatialWave/(F.K:ℂ)^2*vd u)
        (F.spatialWave*s/(F.K:ℂ)^2*v u) i j:=by
  let A:=physicalEFInput F s ψ ψd v vd
  have J:=continued_physical_ef_point_jets F R4 U
  obtain ⟨P,V⟩:=continued_physical_ef_residuals F R4 U
  have K:(A.b u).K=(F.K:ℂ):=physical_ef_k F s ψ ψd v vd
  have k:A.k^2= -(A.b u).K:=physical_ef_wave_square F s ψ ψd v vd u
  have m:=density_vu_onshell (A.b u) A.k (A.j u) (physicalVdd F s ψ ψd v vd u)
    J.a0 J.q0 (ofReal_ne_zero.mpr U.1.ne') J.H0 P V
  have n:=density_vz_invariant (A.b u) A.k (A.j u)
  have p:=density_uz_invariant (A.b u) A.k (A.j u) J.a0 J.q0 J.H0 k
  unfold actualEFDensity
  rw [ef_density_components]
  change efDensityMatrix (efDensVU A.a (A.f u) A.s (A.output u) (efMaxwellSlope A u _))
    (efDensVZ A.k (A.output u)) (efDensUZ A.a (A.f u) A.k (A.output u)) i j=_
  change efDensVU A.a (A.f u) A.s (A.output u) (efMaxwellSlope A u _)= -A.v u at m
  change efDensVZ A.k (A.output u)= -A.k/(A.b u).K*(A.j u).vd at n
  change efDensUZ A.a (A.f u) A.k (A.output u)=A.k*A.s/(A.b u).K*(A.j u).v at p
  have s0:A.s=s:=physical_ef_s F s ψ ψd v vd
  rw [m,n,p,K,s0]
  have e0: -A.v u= -v u/(F.K:ℂ):=by
    change - (v u/(F.K:ℂ))= -v u/(F.K:ℂ)
    ring
  have e1:-A.k/(F.K:ℂ)*(A.j u).vd= -F.spatialWave/(F.K:ℂ)^2*vd u:=by
    change -F.spatialWave/(F.K:ℂ)*(vd u/(F.K:ℂ))=_
    ring
  have e2:A.k*s/(F.K:ℂ)*(A.j u).v= F.spatialWave*s/(F.K:ℂ)^2*v u:=by
    change F.spatialWave*s/(F.K:ℂ)*(v u/(F.K:ℂ))=_
    ring
  rw [e0,e1,e2]


theorem continued_actual_ef_maxwell_on (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ}
    (R4:PhysicalFourth F s ψ ψd v vd):
    ActualEFMaxwellOn F s ψ ψd v vd:=by
  have L:=R4.second.pair
  constructor
  · intro u U i
    exact efMaxwellSlope_actual (continued_physical_ef_point_jets F R4 U) i
  · intro u U j
    obtain ⟨_,_,_,_,D,_,_,_⟩:=L.pairEquation u U
    let Jd:=efDensityMatrix (-vd u/(F.K:ℂ)) 0
      (F.spatialWave*s/(F.K:ℂ)^2*vd u) 1 j
    refine ⟨Jd,?_,?_⟩
    · have E:(fun x=>actualEFDensity F s ψ ψd v vd x 1 j)=ᶠ[𝓝 u] fun x=>
          efDensityMatrix (-v x/(F.K:ℂ)) (-F.spatialWave/(F.K:ℂ)^2*vd x)
            (F.spatialWave*s/(F.K:ℂ)^2*v x) 1 j:=by
        filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
        exact continued_actualEFDensity_eq F R4 X 1 j
      exact (densityRadial_deriv (s:=s) (k:=F.spatialWave) (K:=(F.K:ℂ)) D j).congr_of_eventuallyEq E
    · rw [continued_actualEFDensity_eq F R4 U 0 j,continued_actualEFDensity_eq F R4 U 2 j]
      exact densityDivergence_zero (ofReal_ne_zero.mpr F.Kpos.ne') F.spatialWave_square j


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
