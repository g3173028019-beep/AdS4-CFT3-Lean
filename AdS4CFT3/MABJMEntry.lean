import AdS4CFT3.MABJMRunningF
/-! Any differentiable parametrization with the actual unstable
IR eigenvector enters the open physical chamber. This verifies the
geometric input to the unstable-manifold construction independently
of invoking a generic local unstable-manifold theorem. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem positive_right_of_deriv {f:ℝ→ℝ}{d:ℝ}
    (h0:f 0=0)(hd:HasDerivAt f d 0)(hp:0<d):
    ∀ᶠ z in 𝓝[>] (0:ℝ),0<f z:=by
  have h:= (uv_slope h0 hd).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [h.eventually (eventually_gt_nhds hp),self_mem_nhdsWithin] with z hz hz0
  exact (div_pos_iff.mp hz).elim And.left (fun h=>False.elim (not_lt_of_ge hz0.le h.2))

theorem unstable_curve_enters {T X:ℝ→ℝ}
    (t0:T 0=warner)(x0:X 0=1/3)
    (dt:HasDerivAt T 1 0)(dx:HasDerivAt X raySlope 0):
    ∀ᶠ z in 𝓝[>] (0:ℝ),T z∈Ioo warner 0 ∧ X z∈Ioo 0 (nullcline (T z)):=by
  have ht0:(T 0-warner)=0:=by rw [t0];ring
  have hT:=positive_right_of_deriv ht0 (dt.sub_const warner) (by norm_num)
  have tlim:Tendsto T (𝓝[>] (0:ℝ)) (𝓝 warner):=by
    simpa [t0] using dt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:=Ioi 0))
  have xlim:Tendsto X (𝓝[>] (0:ℝ)) (𝓝 (1/3)):=by
    simpa [x0] using dx.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:=Ioi 0))
  have nD:HasDerivAt nullcline (-2*(1+warner)/(1-warner)^3) (T 0):=by
    rw [t0];exact nullcline_deriv (by linarith [warner_range.2])
  have gap:HasDerivAt (fun z=>nullcline (T z)-X z)
    (-2*(1+warner)/(1-warner)^3-raySlope) 0:=by
    convert (nD.comp 0 dt).fun_sub dx using 1 <;> first | rfl | ring
  have g0:nullcline (T 0)-X 0=0:=by rw [t0,x0,nullcline_Warner];ring
  have gg:=positive_right_of_deriv g0 gap (sub_pos.mpr unstable_enters_chamber.1)
  filter_upwards [hT,tlim.eventually (eventually_lt_nhds warner_range.2),
    xlim.eventually (eventually_gt_nhds (by norm_num:0<(1/3:ℝ))),gg] with z a b c d
  exact ⟨⟨by linarith,b⟩,⟨c,by linarith⟩⟩

#print axioms unstable_curve_enters
end AdS4CFT3.MABJM
