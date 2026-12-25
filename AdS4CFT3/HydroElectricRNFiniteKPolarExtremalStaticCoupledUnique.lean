import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticCoupled
/-!
# Static coupled extremal no-extra-solution theorem

Every actual static coupled invariant field in the genuine
decaying throat class diagonalizes into the two actual
static Robin masters. The true positive static energy then
excludes any further coupled source response, without a
strong ordinary horizon-slope assumption.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def staticMakeMomentum (c:ℝ) (ψ ψd vd:ℝ→ℂ) (u:ℝ):ℂ:=
  (f 3 u:ℂ)*makeSlope 3 c ψ ψd vd u

lemma static_uv_cont_limit {F:ℝ→ℂ} (C:ContinuousOn F (Ico 0 1)):
    Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F 0)):=
  (C 0 (by norm_num)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self)))

lemma static_master_end_data {K c e:ℝ} {ψ ψd v vd:ℝ→ℂ}
    (A:StaticInvariantPair K c e ψ ψd v vd) (r:ℝ):
    Tendsto (makeMaster 3 r ψ v) (𝓝[>](0:ℝ)) (𝓝 (makeMaster 3 r ψ v 0)) ∧
    Tendsto (staticMakeMomentum r ψ ψd vd) (𝓝[>](0:ℝ)) (𝓝 (staticMakeMomentum r ψ ψd vd 0)) ∧
    Tendsto (makeMaster 3 r ψ v) (𝓝[<](1:ℝ)) (𝓝 0) ∧
    Tendsto (staticMakeMomentum r ψ ψd vd) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have mc:Continuous (mixing 3 r):=continuous_iff_continuousAt.mpr
    (fun u=>(mixing_deriv 3 r u).continuousAt)
  have fc:Continuous (fun u:ℝ=>(f 3 u:ℂ)):=continuous_iff_continuousAt.mpr
    (fun u=>(fp_is_deriv 3 u).ofReal_comp.continuousAt)
  have Y:ContinuousOn (makeMaster 3 r ψ v) (Ico 0 1):=
    (mc.continuousOn.mul A.psiC).add A.vC
  have D:ContinuousOn (makeSlope 3 r ψ ψd vd) (Ico 0 1):=
    ((A.psiC.const_mul _).add (mc.continuousOn.mul A.psiSlopeC)).add A.vSlopeC
  have P:ContinuousOn (staticMakeMomentum r ψ ψd vd) (Ico 0 1):=fc.continuousOn.mul D
  refine ⟨static_uv_cont_limit Y,static_uv_cont_limit P,?_,?_⟩
  · unfold makeMaster
    simpa only [mul_zero,zero_add] using ((end_right mc.continuousOn).mul A.psiIR).add A.vIR
  · have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
      simpa [f] using (fp_is_deriv 3 1).ofReal_comp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    have W:Tendsto (fun u=> -(3:ℂ)*(f 3 u:ℂ)*ψ u+
      mixing 3 r u*((f 3 u:ℂ)*ψd u)+(f 3 u:ℂ)*vd u) (𝓝[<](1:ℝ)) (𝓝 0):=by
      simpa only [mul_zero,zero_add] using (((F.const_mul (-(3:ℂ))).mul A.psiIR).add
        ((end_right mc.continuousOn).mul A.psiMomentumIR)).add A.vMomentumIR
    have E:(fun u=> -(3:ℂ)*(f 3 u:ℂ)*ψ u+
      mixing 3 r u*((f 3 u:ℂ)*ψd u)+(f 3 u:ℂ)*vd u)=ᶠ[𝓝[<](1:ℝ)] staticMakeMomentum r ψ ψd vd:=by
      filter_upwards [] with u
      unfold staticMakeMomentum makeSlope
      norm_num <;>ring
    exact W.congr' E

theorem static_invariant_to_master {K c e:ℝ} {ψ ψd v vd:ℝ→ℂ}
    (ce:c≠e) (A:StaticInvariantPair K c e ψ ψd v vd):
    StaticOuterRegular K c (makeMaster 3 c ψ v) (makeSlope 3 c ψ ψd vd) (staticMakeMomentum c ψ ψd vd)∧
    StaticOuterRegular K e (makeMaster 3 e ψ v) (makeSlope 3 e ψ ψd vd) (staticMakeMomentum e ψ ψd vd):=by
  have WP (r:ℝ) (diag:∀u∈Ioo (0:ℝ) 1,∀z w:ℂ,
      mixing 3 r u*(ppCoeff 3 K c e u*z+pvCoeff 3 K c e u*w)+
        vpCoeff 3 K c e u*z+vvCoeff 3 K c e u*w=
          (potential 3 K r u:ℂ)*(mixing 3 r u*z+w)):
      StaticOuterRegular K r (makeMaster 3 r ψ v) (makeSlope 3 r ψ ψd vd) (staticMakeMomentum r ψ ψd vd):=by
    obtain ⟨U,V,I,J⟩:=static_master_end_data A r
    refine ⟨?_,U,V,I,J⟩
    constructor
    · intro u U
      obtain ⟨_,_,p,_,vD,_,_,_⟩:=A.pairEquation u U
      exact master_deriv p vD
    · intro u U;rfl
    · intro u U
      obtain ⟨z,w,p,pD,vD,vDD,L,M⟩:=A.pairEquation u U
      have j:=master_second (a:=3) (c:=r) p pD vDD
      apply ((fp_is_deriv 3 u).ofReal_comp.fun_mul j).congr_deriv
      have H:=diag u U (ψ u) (v u)
      unfold makeSecond makeSlope makeMaster
      norm_num at L M ⊢
      linear_combination (norm:=ring) mixing 3 r u*L+M+H
  exact ⟨WP c (fun u _ z w=>(diagonal_algebra (a:=3) (K:=K) (u:=u) ce z w 0).1),
    WP e (fun u _ z w=>(diagonal_algebra (a:=3) (K:=K) (u:=u) ce z w 0).2)⟩

theorem static_coupled_fields_unique {K ν:ℝ} {h z:ℂ}
    (K0:0<K) {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:StaticInvariantPair K (rootP 3 K) (rootM 3 K) ψ ψd v vd)
    (B:StaticInvariantPair K (rootP 3 K) (rootM 3 K) Ψ Ψd V Vd)
    (H:ψd 0-0*ψ 0+(3*(1+(3:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0= -(K:ℂ)*h/2)
    (Z:vd 0-0*v 0= -(K:ℂ)*(ν:ℂ)*z)
    (H₂:Ψd 0-0*Ψ 0+(3*(1+(3:ℂ))/(K:ℂ))*Ψ 0+4/(K:ℂ)*V 0= -(K:ℂ)*h/2)
    (Z₂:Vd 0-0*V 0= -(K:ℂ)*(ν:ℂ)*z):
    EqOn ψ Ψ (Ico 0 1)∧EqOn v V (Ico 0 1):=by
  let c:=rootP 3 K
  let e:=rootM 3 K
  have ce:c≠e:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  have sum:c+e=3*(1+3):=root_sum 3 K
  have prod:c*e= -4*3*K:=root_product (by norm_num:0≤(3:ℝ)) K0.le
  have rt:=roots (by norm_num:0≤(3:ℝ)) K0.le
  obtain ⟨A₁,A₂⟩:=static_invariant_to_master ce A
  obtain ⟨B₁,B₂⟩:=static_invariant_to_master ce B
  have srcP:staticMakeMomentum c ψ ψd vd 0+((c/K:ℝ):ℂ)*makeMaster 3 c ψ v 0=
    staticMakeMomentum c Ψ Ψd Vd 0+((c/K:ℝ):ℂ)*makeMaster 3 c Ψ V 0:=by
    simpa [robin,staticMakeMomentum,f] using
      (invariant_to_robin K0.ne' sum prod H Z).trans (invariant_to_robin K0.ne' sum prod H₂ Z₂).symm
  have sm:e+c=3*(1+3):=by rw [add_comm,sum]
  have pr:e*c= -4*3*K:=by rw [mul_comm,prod]
  have srcM:staticMakeMomentum e ψ ψd vd 0+((e/K:ℝ):ℂ)*makeMaster 3 e ψ v 0=
    staticMakeMomentum e Ψ Ψd Vd 0+((e/K:ℝ):ℂ)*makeMaster 3 e Ψ V 0:=by
    simpa [robin,staticMakeMomentum,f] using
      (invariant_to_robin K0.ne' sm pr H Z).trans (invariant_to_robin K0.ne' sm pr H₂ Z₂).symm
  have P:=(static_outer_unique K0 rt.1 A₁ B₁ srcP).1
  have N:=(static_outer_unique K0 rt.2 A₂ B₂ srcM).1
  have eq:EqOn ψ Ψ (Ico 0 1):=by
    intro u U
    have p:=P U
    have q:=N U
    unfold makeMaster at p q
    have E:gap c e*(ψ u-Ψ u)=0:=by
      rw [←mixing_gap 3 c e u]
      linear_combination (norm:=ring) p-q
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (gap_ne ce))
  refine ⟨eq,?_⟩
  intro u U
  have J:=P U
  unfold makeMaster at J
  rw [eq U] at J
  exact add_left_cancel J

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
