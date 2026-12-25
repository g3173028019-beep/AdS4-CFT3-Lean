import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalInvariantSecond
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalCoupledUV
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellPhysical
/-! Actual extremal EF background, denominators and invariant point jets. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat
lemma extreme_invariant_den_positive {K u:ℝ} (K0:0<K) (U:u∈Icc 0 1):
    0 < invariantDen 3 K u:=by
  unfold invariantDen c0
  nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]

def extremeEFInput (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):EFReadoutInput:=
  ⟨3,F.q,F.w s,F.k,fun u=>(f 3 u:ℂ),fun u=>(invariantDen 3 F.K u:ℂ),
    fun u=>ψ u/(F.K:ℂ),fun u=>ψd u/(F.K:ℂ),
    fun u=>invariantPhiSecond 3 F.K s ψ ψd v vd u/(F.K:ℂ),
    fun u=>v u/(F.K:ℂ),fun u=>vd u/(F.K:ℂ)⟩


theorem extreme_coupled_coefficients {K u:ℝ} (K0:0<K)
    (U:u∈Icc 0 1):
    ppCoeff 3 K (rootP 3 K) (rootM 3 K) u=
      (invariantAlpha 3 K u+(c0 3-8*3*u)*invariantBeta 3 K u:ℝ) ∧
    pvCoeff 3 K (rootP 3 K) (rootM 3 K) u=(4*invariantBeta 3 K u:ℝ) ∧
    vpCoeff 3 K (rootP 3 K) (rootM 3 K) u=(3*invariantDen 3 K u*invariantBeta 3 K u:ℝ) ∧
    vvCoeff 3 K (rootP 3 K) (rootM 3 K) u=(invariantAlpha 3 K u:ℝ):=by
  have ha:0≤(3:ℝ):=by norm_num
  have ce:(rootP 3 K)≠(rootM 3 K):=(roots_order ha K0.le).2.2.ne'
  have s:rootP 3 K+rootM 3 K=c0 3:=by rw [root_sum];rfl
  have c:=denom_positive ha (by norm_num: (3:ℝ)≤3) K0 (roots ha K0.le).1 U
  have e:=denom_positive ha (by norm_num: (3:ℝ)≤3) K0 (roots ha K0.le).2 U
  exact coupled_interpolation ce s (root_product ha K0.le) (roots ha K0.le).1
    (roots ha K0.le).2 (c.1.trans_le c.2).ne' (e.1.trans_le e.2).ne'
    (extreme_invariant_den_positive K0 U).ne'


lemma extreme_background_coeffs (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) {u:ℝ}
    (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    (A.b u).fp=(fp 3 u:ℂ) ∧
    (A.b u).Hd=(invariantDenD 3 u:ℂ) ∧
    (A.b u).α=(invariantAlpha 3 F.K u:ℝ) ∧
    (A.b u).β=(invariantBeta 3 F.K u:ℝ):=by
  have E:=invariantDen_background 3 F.K u
  have H0:invariantDen 3 F.K u≠0:=(extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne'
  have qK:(3:ℂ)*(F.q:ℂ)^2=(F.K:ℂ):=F.K_eq.symm
  have x0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have L:(fp 3 u:ℂ)+(u:ℂ)*(invariantDen 3 F.K u:ℂ)=(F.K:ℂ)*(u:ℂ):=by exact_mod_cast E.1
  have M:(invariantDen 3 F.K u:ℂ)-(u:ℂ)*(invariantDenD 3 u:ℂ)=
      (F.K:ℂ)+4*(3:ℂ)*(u:ℂ)^2:=by exact_mod_cast E.2
  dsimp [extremeEFInput,EFReadoutInput.b,Background.fp,Background.Hd,Background.α,Background.β,Background.K]
  rw [qK]
  have Fp:(u:ℂ)*((F.K:ℂ)-(invariantDen 3 F.K u:ℂ))=(fp 3 u:ℂ):=by linear_combination -L
  have Hd:((invariantDen 3 F.K u:ℂ)-(F.K:ℂ))/(u:ℂ)-4*(3:ℂ)*(u:ℂ)=
      (invariantDenD 3 u:ℂ):=by
    field_simp [x0]
    linear_combination (norm:=ring) M
  refine ⟨Fp,Hd,?_,?_⟩
  · unfold invariantAlpha
    push_cast
    ring
  · rw [Fp,Hd]
    unfold invariantBeta invariantDenD
    push_cast
    ring

def extremeVdd (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  invariantVSecond 3 F.K s ψ ψd v vd u/(F.K:ℂ)

lemma extreme_ef_k (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (extremeEFInput F s ψ ψd v vd).K=(F.K:ℂ):=F.K_eq.symm

lemma extreme_ef_s (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):
    (extremeEFInput F s ψ ψd v vd).s=s:=by
  change -F.k*F.w s/(F.q:ℂ)=s
  unfold ExtremePhysicalFamily.k
  calc
    _= -I*(F.μ:ℂ)*F.w s:=by field_simp [ofReal_ne_zero.mpr F.q0] <;>ring
    _=s:=F.frequency s

lemma extreme_ef_point_jets (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    EFMaxwellPointJets (extremeEFInput F s ψ ψd v vd) u (extremeVdd F s ψ ψd v vd u):=by
  let A:=extremeEFInput F s ψ ψd v vd
  have R:=extremal_invariant_second_regular F.Kpos S s0 L
  obtain ⟨_,_,P,_,V,_,_,_⟩:=L.pairEquation u U
  obtain ⟨fD,HD,_,_⟩:=extreme_background_coeffs F s ψ ψd v vd U
  have fD':(A.b u).fp=(fp 3 u:ℂ):=fD
  have HD':(A.b u).Hd=(invariantDenD 3 u:ℂ):=HD
  refine ⟨by norm_num [extremeEFInput],ofReal_ne_zero.mpr F.q0,
    ofReal_ne_zero.mpr (extreme_invariant_den_positive F.Kpos ⟨U.1.le,U.2.le⟩).ne',
    ?_,?_,?_,P.div_const _,(R.phiSecondD u U).div_const _,V.div_const _,(R.vSecondD u U).div_const _⟩
  · rw [fD']
    exact (fp_is_deriv 3 u).ofReal_comp
  · rw [HD']
    exact (invariantDen_deriv 3 F.K u).ofReal_comp
  · have D:HasDerivAt (fun x:ℝ=>(invariantDenD 3 x:ℂ)) (-8*(3:ℂ)) u:=by
      unfold invariantDenD
      push_cast
      apply ((hasDerivAt_const u (c0 3:ℂ)).fun_sub
        (Complex.ofRealCLM.hasDerivAt.const_mul (8*(3:ℂ)))).congr_deriv
      simp
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (extreme_background_coeffs F s ψ ψd v vd X).2.1

lemma extreme_ef_residuals (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeEFInput F s ψ ψd v vd
    efPResidual (A.b u) A.k (A.j u)=0∧
    efVResidual (A.b u) A.k (A.j u) (extremeVdd F s ψ ψd v vd u)=0:=by
  let A:=extremeEFInput F s ψ ψd v vd
  let b:=A.b u
  have R:=extremal_invariant_second_regular F.Kpos S s0 L
  obtain ⟨p2,v2,_,pD,_,vD,P,V⟩:=L.pairEquation u U
  have pE:invariantPhiSecond 3 F.K s ψ ψd v vd u=p2:=(R.phiSecondD u U).unique pD
  have vE:invariantVSecond 3 F.K s ψ ψd v vd u=v2:=(R.vSecondD u U).unique vD
  obtain ⟨C₁,C₂,C₃,C₄⟩:=extreme_coupled_coefficients F.Kpos ⟨U.1.le,U.2.le⟩
  rw [C₁,C₂] at P
  rw [C₃,C₄] at V
  obtain ⟨Fp,Hd,α,β⟩:=extreme_background_coeffs F s ψ ψd v vd U
  have Fp':b.fp=(fp 3 u:ℂ):=Fp
  have Hd':b.Hd=(invariantDenD 3 u:ℂ):=Hd
  have α':b.α=(invariantAlpha 3 F.K u:ℝ):=α
  have β':b.β=(invariantBeta 3 F.K u:ℝ):=β
  have f':b.f=(f 3 u:ℂ):=rfl
  have H':b.H=(invariantDen 3 F.K u:ℂ):=rfl
  have a':b.a=(3:ℂ):=rfl
  have s':efFrequency b A.k=s:=extreme_ef_s F s ψ ψd v vd
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  change efPResidual b A.k (A.j u)=0∧efVResidual b A.k (A.j u) (extremeVdd F s ψ ψd v vd u)=0
  constructor
  · unfold efPResidual
    rw [Fp',Hd',α',β',f',s']
    change (f 3 u:ℂ)*(invariantPhiSecond 3 F.K s ψ ψd v vd u/(F.K:ℂ))+
      ((fp 3 u:ℂ)-2*s)*(ψd u/(F.K:ℂ))-
      ((invariantAlpha 3 F.K u:ℂ)+(invariantDenD 3 u:ℂ)*(invariantBeta 3 F.K u:ℂ))*
        (ψ u/(F.K:ℂ))-4*(invariantBeta 3 F.K u:ℂ)*(v u/(F.K:ℂ))=0
    rw [pE]
    unfold invariantDenD
    push_cast at P ⊢
    field_simp [K0]
    linear_combination (norm:=ring) P
  · unfold efVResidual
    rw [Fp',α',β',f',s',H',a']
    change (f 3 u:ℂ)*(invariantVSecond 3 F.K s ψ ψd v vd u/(F.K:ℂ))+
      ((fp 3 u:ℂ)-2*s)*(vd u/(F.K:ℂ))-(invariantAlpha 3 F.K u:ℂ)*(v u/(F.K:ℂ))-
      (3:ℂ)*((invariantDen 3 F.K u:ℂ)*(invariantBeta 3 F.K u:ℂ)+(fp 3 u:ℂ)-2*s)*
        (ψ u/(F.K:ℂ))-2*(3:ℂ)*(f 3 u:ℂ)*(ψd u/(F.K:ℂ))=0
    rw [vE]
    push_cast at V ⊢
    field_simp [K0]
    linear_combination (norm:=ring) V

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
