import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantBoundary
/-!
# No extra regular solutions in the coupled polar invariant system

The u-dependent inverse basis used to construct the genuine
electric RN metric/Maxwell invariants is reversible on the
whole exterior. Every strong coupled invariant pair obeying
the physical source rows produces two genuine polar masters,
so their closed-causal Robin uniqueness proves uniqueness of
the coupled fields and their boundary normal densities.
-/
noncomputable section
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def makeMaster (a c:ℝ) (ψ v:ℝ→ℂ) (u:ℝ):ℂ:=mixing a c u*ψ u+v u
def makeSlope (a c:ℝ) (ψ ψd vd:ℝ→ℂ) (u:ℝ):ℂ:=
  -(a:ℂ)*ψ u+mixing a c u*ψd u+vd u
def makeSecond (a c u:ℝ) (ψd:ℝ→ℂ) (ψdd vdd:ℂ):ℂ:=
  -2*(a:ℂ)*ψd u+mixing a c u*ψdd+vdd

lemma master_deriv {a c u:ℝ} {ψ ψd v vd:ℝ→ℂ}
    (P:HasDerivAt ψ (ψd u) u) (V:HasDerivAt v (vd u) u):
    HasDerivAt (makeMaster a c ψ v) (makeSlope a c ψ ψd vd u) u:=by
  exact (((mixing_deriv a c u).mul P).add V).congr_deriv (by unfold makeSlope;ring)

lemma master_second {a c u:ℝ} {ψ ψd vd:ℝ→ℂ} {ψdd vdd:ℂ}
    (P:HasDerivAt ψ (ψd u) u) (D:HasDerivAt ψd ψdd u) (V:HasDerivAt vd vdd u):
    HasDerivAt (makeSlope a c ψ ψd vd) (makeSecond a c u ψd ψdd vdd) u:=by
  exact (((P.const_mul (-(a:ℂ))).add ((mixing_deriv a c u).mul D)).add V).congr_deriv
    (by unfold makeSecond;ring)

lemma diagonal_algebra {a K c e u:ℝ} (ce:c≠e)
    (ψ v ψd:ℂ):
    mixing a c u*(ppCoeff a K c e u*ψ+pvCoeff a K c e u*v)+
      vpCoeff a K c e u*ψ+vvCoeff a K c e u*v=
        (potential a K c u:ℂ)*(mixing a c u*ψ+v) ∧
    mixing a e u*(ppCoeff a K c e u*ψ+pvCoeff a K c e u*v)+
      vpCoeff a K c e u*ψ+vvCoeff a K c e u*v=
        (potential a K e u:ℂ)*(mixing a e u*ψ+v):=by
  have n:=gap_ne ce
  have g:=mixing_gap a c e u
  unfold ppCoeff pvCoeff vpCoeff vvCoeff
  constructor <;>field_simp [n]
  · linear_combination (norm:=ring) (potential a K c u:ℂ)*(mixing a c u*ψ+v)*g
  · linear_combination (norm:=ring) (potential a K e u:ℂ)*(mixing a e u*ψ+v)*g

theorem invariant_to_master {a K c e:ℝ} {s:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (ce:c≠e) (A:InvariantPair a K c e s ψ ψd v vd):
    Regular a K c s (makeMaster a c ψ v) (makeSlope a c ψ ψd vd) ∧
    Regular a K e s (makeMaster a e ψ v) (makeSlope a e ψ ψd vd):=by
  have MC:∀r:ℝ,Continuous (mixing a r):=
    fun r=>continuous_iff_continuousAt.mpr (fun u=>(mixing_deriv a r u).continuousAt)
  have Y:∀r:ℝ,ContinuousOn (makeMaster a r ψ v) (Icc 0 1):=
    fun r=>((MC r).continuousOn.mul A.psiC).add A.vC
  have D:∀r:ℝ,ContinuousOn (makeSlope a r ψ ψd vd) (Icc 0 1):=
    fun r=>((A.psiC.const_mul _).add ((MC r).continuousOn.mul A.psiSlopeC)).add A.vSlopeC
  constructor
  · refine ⟨Y c,D c,?_⟩
    intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    have H:=(diagonal_algebra (a:=a) (K:=K) (u:=u) ce (ψ u) (v u) (ψd u)).1
    refine ⟨makeSecond a c u ψd ψdd vdd,master_deriv p b,master_second p pd bd,?_⟩
    unfold makeSecond makeSlope makeMaster
    linear_combination (norm:=ring) mixing a c u*L+M+H
  · refine ⟨Y e,D e,?_⟩
    intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    have H:=(diagonal_algebra (a:=a) (K:=K) (u:=u) ce (ψ u) (v u) (ψd u)).2
    refine ⟨makeSecond a e u ψd ψdd vdd,master_deriv p b,master_second p pd bd,?_⟩
    unfold makeSecond makeSlope makeMaster
    linear_combination (norm:=ring) mixing a e u*L+M+H

lemma invariant_to_robin {a K ν c e:ℝ} {s h z:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (K0:K≠0) (sum:c+e=3*(1+a)) (prod:c*e= -4*a*K)
    (H:ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0= -(K:ℂ)*h/2)
    (Z:vd 0-s*v 0= -(K:ℂ)*(ν:ℂ)*z):
    robin K c s (makeMaster a c ψ v) (makeSlope a c ψ ψd vd)=
      (K:ℂ)*(-(c:ℂ)*h/8-(ν:ℂ)*z) :=by
  have k:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0
  have S:(c:ℂ)+(e:ℂ)=3*(1+(a:ℂ)):=by exact_mod_cast sum
  have P:(c:ℂ)*(e:ℂ)=-4*(a:ℂ)*(K:ℂ):=by exact_mod_cast prod
  unfold robin makeMaster makeSlope mixing
  push_cast
  field_simp [k] at H ⊢
  linear_combination (norm:=ring) 4*(c:ℂ)*H+32*(K:ℂ)*Z+8*(c:ℂ)*ψ 0*S-8*ψ 0*P

/-- Uniqueness at arbitrary closed causal s follows from the
true master BVP, with no extra assumption about the invariants'
UV endpoint derivative or algebraically special frequencies. -/
theorem coupled_fields_unique {a K ν:ℝ} {s h z:ℂ} (ha:0<a) (hot:a<3)
    (K0:0<K) (causal:0≤s.re)
    {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd)
    (B:InvariantPair a K (rootP a K) (rootM a K) s Ψ Ψd V Vd)
    (H:ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0= -(K:ℂ)*h/2)
    (Z:vd 0-s*v 0= -(K:ℂ)*(ν:ℂ)*z)
    (H₂:Ψd 0-s*Ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*Ψ 0+4/(K:ℂ)*V 0= -(K:ℂ)*h/2)
    (Z₂:Vd 0-s*V 0= -(K:ℂ)*(ν:ℂ)*z):
    EqOn ψ Ψ (Icc 0 1) ∧ EqOn v V (Icc 0 1):=by
  let c:=rootP a K
  let e:=rootM a K
  have ce:c≠e:=(roots_order ha.le K0.le).2.2.ne'
  have rootsum:c+e=3*(1+a):=root_sum a K
  have rootprod:c*e= -4*a*K:=root_product ha.le K0.le
  have sm:e+c=3*(1+a):=by rw [add_comm,rootsum]
  have pr:e*c= -4*a*K:=by rw [mul_comm,rootprod]
  obtain ⟨A₁,A₂⟩:=invariant_to_master ce A
  obtain ⟨B₁,B₂⟩:=invariant_to_master ce B
  obtain ⟨Y,D,_,_,uniqP⟩:=actual_robin ha.le hot K0 (roots ha.le K0.le).1 causal (sourcePlus a K ν h z)
  obtain ⟨X,Q,_,_,uniqM⟩:=actual_robin ha.le hot K0 (roots ha.le K0.le).2 causal (sourceMinus a K ν h z)
  have p:= (uniqP _ _ A₁ (invariant_to_robin K0.ne' rootsum rootprod H Z)).trans
    (uniqP _ _ B₁ (invariant_to_robin K0.ne' rootsum rootprod H₂ Z₂)).symm
  have m:= (uniqM _ _ A₂ (invariant_to_robin K0.ne' sm pr H Z)).trans
    (uniqM _ _ B₂ (invariant_to_robin K0.ne' sm pr H₂ Z₂)).symm
  have same:EqOn ψ Ψ (Icc 0 1):=by
    intro u U
    have P:=p U
    have M:=m U
    unfold makeMaster at P M
    have H:(gap c e)*(ψ u-Ψ u)=0:=by
      rw [←mixing_gap a c e u]
      linear_combination (norm:=ring) P-M
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (gap_ne ce))
  refine ⟨same,?_⟩
  intro u U
  have P:=p U
  unfold makeMaster at P
  rw [same U] at P
  exact add_left_cancel P

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

