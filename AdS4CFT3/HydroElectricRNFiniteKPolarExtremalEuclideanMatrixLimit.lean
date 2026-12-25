import AdS4CFT3.HydroElectricRNFiniteKExtremalPolarEuclideanMatching
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullResponseMatrix
/-!
# Exact extremal longitudinal Euclidean normal-matrix continuity

Both physical finite-K Robin traces have now been matched
to the true static decaying branches. At fixed K the exact
EJL energy–charge normal matrix is affine in these two
complex traces. Its four coefficients and its response to
every fixed invariant source therefore converge to their
true static values, including the local charge contact.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma response_trace_continuity (K ν c e:ℂ) {p m:ℝ→ℂ} {P M:ℂ}
    (Hp:Tendsto p (𝓝[>](0:ℝ)) (𝓝 P)) (Hm:Tendsto m (𝓝[>](0:ℝ)) (𝓝 M)):
    let R:=fun r:ℝ=>Longitudinal.response 3 K ν c e (p r) (m r)
    let S:=Longitudinal.response 3 K ν c e P M
    Tendsto (fun r=>(R r).energyMetric) (𝓝[>](0:ℝ)) (𝓝 S.energyMetric)∧
    Tendsto (fun r=>(R r).energyElectric) (𝓝[>](0:ℝ)) (𝓝 S.energyElectric)∧
    Tendsto (fun r=>(R r).densityMetric) (𝓝[>](0:ℝ)) (𝓝 S.densityMetric)∧
    Tendsto (fun r=>(R r).densityElectric) (𝓝[>](0:ℝ)) (𝓝 S.densityElectric)∧
    (∀h z:ℂ,Tendsto (fun r=>(R r).energy h z) (𝓝[>](0:ℝ)) (𝓝 (S.energy h z))∧
      Tendsto (fun r=>(R r).charge h z-3/(2*ν*K)*h) (𝓝[>](0:ℝ))
        (𝓝 (S.charge h z-3/(2*ν*K)*h))):=by
  dsimp [Longitudinal.response]
  have E1:=((Hp.const_mul c).sub (Hm.const_mul e)).const_mul (K/(6*(c-e)))
  have E2:=(Hp.sub Hm).const_mul (4*K*ν/(3*(c-e)))
  have E3:=((Hm.sub Hp).const_mul (c*e/(8*ν*(c-e)))).const_add (3/(2*ν*K))
  have E4:=((Hm.const_mul c).sub (Hp.const_mul e)).div_const (c-e)
  refine ⟨E1,E2,E3,E4,?_⟩
  intro h z
  unfold Readout.energy Readout.charge
  exact ⟨(E1.mul_const h).add (E2.mul_const z),
    ((E3.mul_const h).add (E4.mul_const z)).sub_const (3/(2*ν*K)*h)⟩

theorem actual_extremal_longitudinal_Euclidean_matrix_limit {K ν:ℝ} (K0:0<K)
    {Xp Ep Pp Xm Em Pm Zp Sp Qp Zm Sm Qm:ℝ→ℂ}
    (A:AxialStaticRegular K (rootP 3 K) Xp Ep Pp) (As:Xp 0=1)
    (B:AxialStaticRegular K (rootM 3 K) Xm Em Pm) (Bs:Xm 0=1)
    (C:StaticOuterRegular K (rootP 3 K) Zp Sp Qp) (Cs:Qp 0+((rootP 3 K/K:ℝ):ℂ)*Zp 0=1)
    (T:StaticOuterRegular K (rootM 3 K) Zm Sm Qm) (Ts:Qm 0+((rootM 3 K/K:ℝ):ℂ)*Zm 0=1)
    {Yp Dp Ym Dm Up Jp Um Jm:ℝ→ℝ→ℂ}
    (Ap:∀r:ℝ,0<r→RegularEF 3 K (rootP 3 K) (r:ℂ) (Yp r) (Dp r)∧Yp r 0=1)
    (Am:∀r:ℝ,0<r→RegularEF 3 K (rootM 3 K) (r:ℂ) (Ym r) (Dm r)∧Ym r 0=1)
    (P:∀r:ℝ,0<r→Regular 3 K (rootP 3 K) (r:ℂ) (Up r) (Jp r)∧robin K (rootP 3 K) (r:ℂ) (Up r) (Jp r)=1)
    (M:∀r:ℝ,0<r→Regular 3 K (rootM 3 K) (r:ℂ) (Um r) (Jm r)∧robin K (rootM 3 K) (r:ℂ) (Um r) (Jm r)=1):
    let R:=fun r:ℝ=>Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Up r 0) (Um r 0)
    let S:=Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ) (Zp 0) (Zm 0)
    Tendsto (fun r=>(R r).energyMetric) (𝓝[>](0:ℝ)) (𝓝 S.energyMetric)∧
    Tendsto (fun r=>(R r).energyElectric) (𝓝[>](0:ℝ)) (𝓝 S.energyElectric)∧
    Tendsto (fun r=>(R r).densityMetric) (𝓝[>](0:ℝ)) (𝓝 S.densityMetric)∧
    Tendsto (fun r=>(R r).densityElectric) (𝓝[>](0:ℝ)) (𝓝 S.densityElectric)∧
    (∀h z:ℂ,Tendsto (fun r=>(R r).energy h z) (𝓝[>](0:ℝ)) (𝓝 (S.energy h z))∧
      Tendsto (fun r=>(R r).charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h) (𝓝[>](0:ℝ))
        (𝓝 (S.charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h))):=by
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  exact response_trace_continuity (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ)
    (actual_Euclidean_polar_UV_limit K0 rp A As C Cs Ap P)
    (actual_Euclidean_polar_UV_limit K0 rm B Bs T Ts Am M)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
