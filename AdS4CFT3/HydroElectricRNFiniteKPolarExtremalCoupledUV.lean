import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRegularInverse
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantUniqueness
/-!
# Actual coupled extremal charged physical invariant BVP

At a=3 and K>0 both true polar masters have an invertible
nonzero-frequency Robin problem. The same exact two-master
transform and full electric/metric UV dictionary then give a
genuine coupled physical pair, all arbitrary independent UV
sources and all true normal-coefficient Ward rows.
No hot-family coercivity or a zero-temperature limit is used.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

structure ExtremePhysicalFamily where
  μ:ℝ
  q:ℝ
  μ0:0<μ
  μsq:μ^2=3
  q0:q≠0

def ExtremePhysicalFamily.K (F:ExtremePhysicalFamily):ℝ:=(F.μ*F.q)^2
lemma ExtremePhysicalFamily.Kpos (F:ExtremePhysicalFamily):0<F.K:=
  sq_pos_of_ne_zero (mul_ne_zero F.μ0.ne' F.q0)
def ExtremePhysicalFamily.w (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=I*s/(F.μ:ℂ)
def ExtremePhysicalFamily.k (F:ExtremePhysicalFamily):ℂ:=I*(F.μ:ℂ)*(F.q:ℂ)
def ExtremePhysicalFamily.h (F:ExtremePhysicalFamily) (s:ℂ) (M:MetricSources):ℂ:=
  invMetric 3 F.q (F.w s) M
def ExtremePhysicalFamily.z (F:ExtremePhysicalFamily) (s:ℂ) (A:ElectricSources):ℂ:=
  invElectric 3 F.q (F.w s) A

lemma ExtremePhysicalFamily.K_eq (F:ExtremePhysicalFamily):(F.K:ℂ)=3*(F.q:ℂ)^2:=by
  unfold ExtremePhysicalFamily.K
  push_cast
  have h:(F.μ:ℂ)^2=3:=by exact_mod_cast F.μsq
  linear_combination (norm:=ring) h*(F.q:ℂ)^2
lemma ExtremePhysicalFamily.k_sq (F:ExtremePhysicalFamily):F.k^2= -(F.K:ℂ):=by
  unfold ExtremePhysicalFamily.k ExtremePhysicalFamily.K
  push_cast
  linear_combination (norm:=ring) I_sq*(F.μ:ℂ)^2*(F.q:ℂ)^2
lemma ExtremePhysicalFamily.frequency (F:ExtremePhysicalFamily) (s:ℂ):
    -I*(F.μ:ℂ)*F.w s=s:=by
  unfold ExtremePhysicalFamily.w
  field_simp [ofReal_ne_zero.mpr F.μ0.ne']
  linear_combination (norm:=ring) -s*I_sq

def ExtremePhysicalFamily.normalFromPair (F:ExtremePhysicalFamily) (s:ℂ)
    (M:MetricSources) (A:ElectricSources) (ψ v:ℝ→ℂ):NormalCoefficients:=
  let E:ℂ:= -ψ 0/3+4*M.yy
  let J:ℂ:=(-v 0+3*(F.K:ℂ)*M.yy-3*(F.K:ℂ)/2*M.tt)/((F.μ:ℂ)*(F.K:ℂ))
  wardReadout 3 F.q (F.w s) M A E J

lemma ExtremePhysicalFamily.normal_pair_readout (F:ExtremePhysicalFamily) (s:ℂ)
    (M:MetricSources) (A:ElectricSources) (ψ v:ℝ→ℂ):
    let P:=F.normalFromPair s M A ψ v
    ψ 0= -3*(P.tt-4*M.yy) ∧
      v 0= -(F.μ:ℂ)*(F.K:ℂ)*P.a_t+3*(F.K:ℂ)*M.yy-3*(F.K:ℂ)/2*M.tt :=by
  unfold ExtremePhysicalFamily.normalFromPair wardReadout
  dsimp only
  constructor
  · ring
  · field_simp [ofReal_ne_zero.mpr F.μ0.ne',ofReal_ne_zero.mpr F.Kpos.ne'] <;>ring

/-- The true coupled extremal invariant solution and the associated
normal-coefficient readout for arbitrary physical source vector. -/
theorem ExtremePhysicalFamily.actual_coupled_extremal (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) (M:MetricSources) (A:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd∧
      CoupledUV 3 F.K F.μ s (F.h s M) (F.z s A) M (F.normalFromPair s M A ψ v) ψ ψd v vd∧
      UVWard 3 F.q (F.w s) M A (F.normalFromPair s M A ψ v):=by
  have rt:=roots (by norm_num:0≤(3:ℝ)) F.Kpos.le
  have ce:(rootP 3 F.K)≠(rootM 3 F.K):=(roots_order (by norm_num:0≤(3:ℝ)) F.Kpos.le).2.2.ne'
  obtain ⟨Hp,Y,D,P,Rp,_,_⟩:=ext_actual_global_regular F.Kpos rt.1 S s0
    (sourcePlus 3 F.K F.μ (F.h s M) (F.z s A))
  obtain ⟨Hm,X,Q,N,Rm,_,_⟩:=ext_actual_global_regular F.Kpos rt.2 S s0
    (sourceMinus 3 F.K F.μ (F.h s M) (F.z s A))
  let ψ:=invPsi (rootP 3 F.K) (rootM 3 F.K) Y X
  let ψd:=invPsi (rootP 3 F.K) (rootM 3 F.K) D Q
  let v:=invV 3 (rootP 3 F.K) (rootM 3 F.K) Y X
  let vd:=invSlopeV 3 (rootP 3 F.K) (rootM 3 F.K) Y D X Q
  have R:=global_invariant_pair ce P N
  have B:=source_rows_coupled F.Kpos.ne' ce (root_sum 3 F.K)
    (root_product (by norm_num:0≤(3:ℝ)) F.Kpos.le)
    (show robin F.K (rootP 3 F.K) s Y D=sourcePlus 3 F.K F.μ (F.h s M) (F.z s A) from Rp)
    (show robin F.K (rootM 3 F.K) s X Q=sourceMinus 3 F.K F.μ (F.h s M) (F.z s A) from Rm)
  have G:=F.normal_pair_readout s M A ψ v
  refine ⟨ψ,ψd,v,vd,R,?_,?_⟩
  · exact ⟨B.1,B.2,by norm_num; linear_combination G.1,G.2⟩
  · unfold ExtremePhysicalFamily.normalFromPair
    exact ward_readout_spec (ofReal_ne_zero.mpr F.q0) _ _ _ _

/-- Arbitrary strong coupled extremal fields with the two true UV
source rows agree on the whole compact exterior. -/
theorem extreme_coupled_unique {K ν:ℝ} {s h z:ℂ}
    (K0:0<K) (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd Ψ Ψd V Vd:ℝ→ℂ}
    (A:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd)
    (B:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s Ψ Ψd V Vd)
    (H:ψd 0-s*ψ 0+(3*(1+(3:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0= -(K:ℂ)*h/2)
    (Z:vd 0-s*v 0= -(K:ℂ)*(ν:ℂ)*z)
    (H₂:Ψd 0-s*Ψ 0+(3*(1+(3:ℂ))/(K:ℂ))*Ψ 0+4/(K:ℂ)*V 0= -(K:ℂ)*h/2)
    (Z₂:Vd 0-s*V 0= -(K:ℂ)*(ν:ℂ)*z):
    EqOn ψ Ψ (Icc 0 1)∧EqOn v V (Icc 0 1):=by
  let c:=rootP 3 K
  let e:=rootM 3 K
  have ce:c≠e:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.2.ne'
  have sum:c+e=3*(1+3):=root_sum 3 K
  have prod:c*e= -4*3*K:=root_product (by norm_num:0≤(3:ℝ)) K0.le
  have rts:=roots (by norm_num:0≤(3:ℝ)) K0.le
  obtain ⟨A₁,A₂⟩:=invariant_to_master ce A
  obtain ⟨B₁,B₂⟩:=invariant_to_master ce B
  have p:=arbitrary_extremal_regular_unique K0 rts.1 S s0 A₁ B₁
    ((invariant_to_robin K0.ne' sum prod H Z).trans (invariant_to_robin K0.ne' sum prod H₂ Z₂).symm)
  have sm:e+c=3*(1+3):=by rw [add_comm,sum]
  have pr:e*c= -4*3*K:=by rw [mul_comm,prod]
  have m:=arbitrary_extremal_regular_unique K0 rts.2 S s0 A₂ B₂
    ((invariant_to_robin K0.ne' sm pr H Z).trans (invariant_to_robin K0.ne' sm pr H₂ Z₂).symm)
  have same:EqOn ψ Ψ (Icc 0 1):=by
    intro u U
    have P:=p U
    have M:=m U
    unfold makeMaster at P M
    have H:(gap c e)*(ψ u-Ψ u)=0:=by
      rw [←mixing_gap 3 c e u]
      linear_combination (norm:=ring) P-M
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (gap_ne ce))
  refine ⟨same,?_⟩
  intro u U
  have P:=p U
  unfold makeMaster at P
  rw [same U] at P
  exact add_left_cancel P

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
