import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalOriginalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFBackground
import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalRegular
/-!
# Exact extremal original-to-EF physical gauge equivalence

True extremal master second derivatives and genuine
quadrature derivatives give the exact rephased invariant
jet. The original source-normalized Schwarzschild profile
then transforms to the same physical regular EF component
readout, for all sixteen tensor and four one-form coordinates.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat
lemma ext_schwarz_second_from_EF {u:ℝ} {s DD:ℂ} {Y D:ℝ→ℂ}
    (U:u∈Ioo 0 1)
    (Yd:HasDerivAt Y (D u) u) (YD:HasDerivAt D DD u):
    HasDerivAt (slopeSch 3 s Y D)
      (phase 3 s u*(DD-2*s/(f 3 u:ℂ)*D u+
        ((s^2+s*(fp 3 u:ℂ))/(f 3 u:ℂ)^2)*Y u)) u:=by
  have p0:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have W:HasDerivAt (fun x=>s/(f 3 x:ℂ))
      (-s*(fp 3 u:ℂ)/(f 3 u:ℂ)^2) u:=by
    apply ((hasDerivAt_const u s).fun_div ((fp_is_deriv 3 u).ofReal_comp) p0).congr_deriv
    ring
  have J:= (ext_phaseD ⟨U.1.le,U.2⟩ s).mul (YD.sub (W.mul Yd))
  have E:∀x:ℝ,slopeSch 3 s Y D x=phase 3 s x*(D x-s/(f 3 x:ℂ)*Y x):=by
    intro x
    unfold slopeSch
    push_cast
    ring
  apply (J.congr_of_eventuallyEq (Eventually.of_forall E)).congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  push_cast
  field_simp [p0]
  ring

def extremeEFJet (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):EFInvariantJet:=
  ⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),invariantPhiSecond 3 F.K s ψ ψd v vd u/(F.K:ℂ),
    v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩

theorem extreme_ef_rephased_jet (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeQuadInput F s ψ ψd v vd
    rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.k
      (inversePhase 3 s u)=extremeEFJet F s ψ ψd v vd u:=by
  let A:=extremeQuadInput F s ψ ψd v vd
  let P2:=invariantPhiSecond 3 F.K s ψ ψd v vd u
  have O:=extreme_quad_input_ok F L
  have V:=extremal_invariant_second_regular F.Kpos S s0 L
  obtain ⟨_,_,Yd,_,_,_,_,_⟩:=L.pairEquation u U
  have HD:HasDerivAt A.Φd
      (phase 3 s u*(P2-2*s/(f 3 u:ℂ)*ψd u+
        ((s^2+s*(fp 3 u:ℂ))/(f 3 u:ℂ)^2)*ψ u)/(F.K:ℂ)) u:=
    (ext_schwarz_second_from_EF U Yd (V.phiSecondD u U)).div_const _
  have HA:HasDerivAt A.Φd ((quadProfile A z).d u).Φd u:=quadrature_phi_second O z U
  have E:((quadProfile A z).d u).Φd=
      phase 3 s u*(P2-2*s/(f 3 u:ℂ)*ψd u+
        ((s^2+s*(fp 3 u:ℂ))/(f 3 u:ℂ)^2)*ψ u)/(F.K:ℂ):=
    HA.deriv.symm.trans HD.deriv
  have eS:=extreme_ef_s F s ψ ψd v vd
  have eP:((A.b u).fp)=(fp 3 u:ℂ):=(extreme_background_coeffs F s ψ ψd v vd U).1
  have N:f 3 u≠0:=(ext_f_pos ⟨U.1.le,U.2⟩).ne'
  change rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.k
    (inversePhase 3 s u)=⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),P2/(F.K:ℂ),v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩
  exact rephase_jet_data (A.b u) ((quadProfile A z).p u) F.k
    rfl eS eP rfl rfl rfl rfl E N F.Kpos.ne'

theorem extreme_EF_gauge_equivalence (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {ψ ψd v vd:ℝ→ℂ} (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeQuadInput F s ψ ψd v vd
    let P:=quadProfile A z
    let E:=(extremeEFInput F s ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase 3 s u*metricAfterGauge (A.b u) (P.p u) F.k i j) ∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase 3 s u*maxwellAfterGauge (A.b u) (P.p u) F.k i):=by
  let A:=extremeQuadInput F s ψ ψd v vd
  let P:=quadProfile A z
  have O:=extreme_quad_input_ok F L
  have C:=quad_compatible O z U
  have K:=show (F.k)^2= -(A.b u).K from by
    have k0:(A.b u).K=(F.K:ℂ):=extreme_ef_k F s ψ ψd v vd
    rw [k0];exact F.k_sq
  have e:=extreme_ef_rephased_jet F S s0 L z U
  have E:(extremeEFInput F s ψ ψd v vd).output u=
      efReadout (A.b u) F.k (extremeEFJet F s ψ ψd v vd u):=rfl
  dsimp only
  rw [E,←e]
  exact ⟨rephased_metric_matrix_all _ (O.nonzero U) _ _ _ K C.1 C.2,
    rephased_maxwell_vector_all _ (O.nonzero U) _ _ _ K C.1 C.2⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
