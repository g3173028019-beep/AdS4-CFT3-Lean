import AdS4CFT3.ThermalQuotientFreeEnergy

/-! The physical control variable is the prescribed mixed coupling, not
the auxiliary bulk source. Invert its measured response on the
bifurcating interval and take limits in the actual control variable. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qGapParam (δ:ℝ):ℝ:=if H:δ∈Ioo (0:ℝ) (qDeficit qWindow) then Classical.choose (qDeficit_parameter H.1 H.2).exists else 0
lemma qGap_spec {δ:ℝ}(H:δ∈Ioo (0:ℝ) (qDeficit qWindow)):qGapParam δ∈Ioo 0 qWindow ∧ qDeficit (qGapParam δ)=δ:=by
  rw[qGapParam,dif_pos H];exact Classical.choose_spec (qDeficit_parameter H.1 H.2).exists
lemma qGap_near:∀ᶠ δ:ℝ in 𝓝[>]0,δ∈Ioo (0:ℝ) (qDeficit qWindow):=by
  filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds qDeficit_end)] with δ D E using ⟨D,E⟩
lemma qGap_lim:Tendsto qGapParam (𝓝[>]0) (𝓝 0):=by
  have L:Tendsto (fun δ:ℝ=>(8/qQuarticOverlap)*δ) (𝓝[>]0) (𝓝 0):=by simpa using (continuous_const.mul continuous_id).continuousAt (x:=(0:ℝ)) |>.continuousWithinAt.tendsto (s:=Ioi 0) (f:=fun δ:ℝ=>(8/qQuarticOverlap)*δ)
  apply squeeze_zero' _ _ L
  · filter_upwards[qGap_near] with δ H using (qGap_spec H).1.1.le
  · filter_upwards[qGap_near] with δ H
    obtain ⟨T,E⟩:=qGap_spec H;have B:=qDeficit_growth (left_mem_Icc.mpr qWindow_pos.le) (show qGapParam δ∈Icc 0 qWindow from ⟨T.1.le,T.2.le⟩) T.1.le
    rw[qDeficit_zero,E,sub_zero,sub_zero] at B
    have N:qGapParam δ*qQuarticOverlap≤8*δ:=by linarith
    calc
      _≤(8*δ)/qQuarticOverlap:=(le_div_iff₀ qQuartic_positive).mpr N
      _=_:=by ring

def qCondensate (g δ:ℝ):ℝ:=Real.sqrt (qGapParam δ/g)
lemma qCondensate_facts {g δ:ℝ}(G:0<g)(H:δ∈Ioo (0:ℝ) (qDeficit qWindow)):
    0<qCondensate g δ ∧ g*(qCondensate g δ)^2=qGapParam δ ∧ qSmall (qGapParam δ):=by
  have T:=(qGap_spec H).1;unfold qCondensate
  refine ⟨Real.sqrt_pos.mpr (div_pos T.1 G),?_,qSmall_of_window ⟨T.1.le,T.2.le⟩⟩
  rw[Real.sq_sqrt (div_nonneg T.1.le G.le)];field_simp[G.ne']
lemma qCondensate_robin {g δ:ℝ}(μ:ℝ)(G:0<g)(H:δ∈Ioo (0:ℝ) (qDeficit qWindow)):
    qBeta μ (qCondensate g δ) (g*(qCondensate g δ)^2)=(qCritical μ-δ)*qCondensate g δ:=by
  rw[landau_boundary_equation,(qCondensate_facts G H).2.1,qRobinBranch,(qGap_spec H).2];ring
/-- The true external-coupling exponent is one half; the amplitude is
set by the actual bulk quartic overlap, with no analytic ansatz. -/
theorem condensate_critical_amplitude {g:ℝ}(G:0<g):
    Tendsto (fun δ:ℝ=>qCondensate g δ/Real.sqrt δ) (𝓝[>]0) (𝓝 (1/Real.sqrt (g*qQuarticOverlap))):=by
  have J:=qCoeff_critical.comp qGap_lim
  have L:Tendsto (fun δ:ℝ=>1/Real.sqrt (g*qBranchCoeff (qGapParam δ))) (𝓝[>]0) (𝓝 (1/Real.sqrt (g*qQuarticOverlap))):=tendsto_const_nhds.div ((J.const_mul g).sqrt) (Real.sqrt_pos.mpr (mul_pos G qQuartic_positive)).ne'
  apply L.congr';filter_upwards[qGap_near] with δ H
  obtain ⟨T,E⟩:=qGap_spec H;have P:=qCoeff_pos (qSmall_of_window ⟨T.1.le,T.2.le⟩)
  change qGapParam δ*qBranchCoeff (qGapParam δ)=δ at E
  rw[qCondensate,←Real.sqrt_div (div_nonneg T.1.le G.le),one_div,←Real.sqrt_inv]
  congr 1;field_simp[G.ne',P.ne',H.1.ne'];nlinarith
#print axioms condensate_critical_amplitude
end
end AdS4CFT3.Scalar.Thermal
