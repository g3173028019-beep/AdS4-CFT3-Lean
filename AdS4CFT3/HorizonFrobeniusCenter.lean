import AdS4CFT3.HorizonFrobeniusInfall
/-! # Nondegenerate central UV flux of the actual complex Frobenius solution -/
noncomputable section
open Real Complex Set Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.Frob
open Master
lemma along_real {K:ℝ}(w:Window ((Darboux.special K:ℝ):ℂ) (K:ℂ)):
 ev (Darboux.special K) K 0= -2*Darboux.special K*(K+3):=by
  have e:=Darboux.uvA (odd w) (Yone ..) (Yc w) (Pc w)
  simpa [ev,Darboux.x,Darboux.delta] using e
lemma starW:Window (Paths.star:ℂ) (-3:ℂ):=by norm_num [Window,Paths.star]
lemma c_ev {u:ℝ}(h:u∈Ico (0:ℝ) 1):ev Paths.star (-3) u=0:=by
  have sp:Darboux.special (-3)=Paths.star:=by norm_num [Darboux.special,Paths.star]
  have ws:Window (↑(Darboux.special (-3)):ℂ) (↑(-3:ℝ):ℂ):=by rw[sp];norm_cast at *;exact starW
  have val:ev Paths.star (-3) 0=0:=by simpa [sp] using along_real ws
  have d(v:ℝ)(hv:v∈Ico (0:ℝ) 1):HasDerivAt (ev Paths.star (-3)) 0 v:=by
    have hh:= (finite (s:=Paths.star) (K:=-3) (by simpa using starW)).yd v hv
    simpa [ep,Darboux.one,Darboux.x,sp] using hh
  exact (Paths.constant (convex_Ico 0 1) d h (by norm_num)).trans val
lemma c_mom{u:ℝ}(h:u∈Ico (0:ℝ) 1):P Paths.star (-3) u=OddK.beta u*Y Paths.star (-3) u:=by
  have e:=c_ev h
  have f:ev Paths.star (-3) u= -3*(1-u)^2*(gg u*P Paths.star (-3) u-(u+2)*Y Paths.star (-3) u):=by
    unfold ev Darboux.even Darboux.special Paths.star den ff gg;ring
  rw[f] at e
  have b:=((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr h.2).ne')))
  unfold OddK.beta;field_simp [(gg_pos u).ne'];linear_combination b
theorem c_value{u:ℝ}(h:u∈Ico (0:ℝ) 1):Y Paths.star (-3) u=OddK.core u:=by
  have w:Window (↑Paths.star:ℂ) (↑(-3:ℝ):ℂ):=by simpa using starW
  have d(v:ℝ)(hv:v∈Ico (0:ℝ) 1):HasDerivAt (fun t=>Y Paths.star (-3) t/OddK.core t) 0 v:=by
    apply ((YD w ⟨hv.1,hv.2.le⟩).fun_div (OddK.coreD v) (Real.exp_pos _).ne').congr_deriv;rw[c_mom hv];ring
  have c:ContinuousAt (fun t=>Y Paths.star (-3) t/OddK.core t) 1:=(YD w (by norm_num)).continuousAt.div (OddK.coreC.continuousAt) (Real.exp_pos _).ne'
  have l:Tendsto (fun t=>Y Paths.star (-3) t/OddK.core t) (𝓝[<]1) (𝓝 1):=by simpa only [Yone,OddK.core1,div_one] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have a:Tendsto (fun _:ℝ=>Y Paths.star (-3) u/OddK.core u) (𝓝[<]1) (𝓝 1):=
    l.congr' (SoundK.left_dom.mono fun v hv=>Paths.constant (convex_Ico 0 1) d ⟨hv.1.le,hv.2⟩ h)
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp (tendsto_nhds_unique tendsto_const_nhds a)
def realM(s K:ℝ):=K*P s K 0-3*Y s K 0
theorem cM:realM Paths.star (-3)= -9*OddK.core 0:=by
  have h:(0:ℝ)∈Ico 0 1:=by norm_num
  rw[realM,c_mom h,c_value h];norm_num [OddK.beta,gg] <;> ring
end AdS4CFT3.Planar.Hor.Frob
