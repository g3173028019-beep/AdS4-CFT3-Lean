import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundQNM
/-!
# Both hot holographic acoustic QNMs at the same small momentum
The two leading sound frequencies are ±i/√2 times ε.
The verified complex attenuation roots exist simultaneously,
are distinct for sufficiently small ε, and have damping
coefficient Γ=1/[6(1+a)]. This is a pair of actual polar
response poles with genuine normalizable regular fields.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

def soundEllPlus:ℂ:=I/(Real.sqrt 2:ℝ)
def soundEllMinus:ℂ:= -soundEllPlus

lemma sound_ell_plus_sq:soundEllPlus^2= -1/2:=by
  have H:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  unfold soundEllPlus
  rw [div_pow,I_sq,H]
lemma sound_ell_minus_sq:soundEllMinus^2= -1/2:=by rw [soundEllMinus,neg_sq,sound_ell_plus_sq]
lemma sound_ell_plus_re:soundEllPlus.re=0:=by
  unfold soundEllPlus
  rw [show I/((Real.sqrt 2:ℝ):ℂ)=I*((Real.sqrt 2)⁻¹:ℝ) by rw [div_eq_mul_inv,ofReal_inv]]
  simp [mul_re]
lemma sound_ell_minus_re:soundEllMinus.re=0:=by simp [soundEllMinus,sound_ell_plus_re]

lemma sound_ell_diff_pos:0<‖soundEllPlus-soundEllMinus‖:=by
  apply norm_pos_iff.mpr
  rw [soundEllMinus,sub_neg_eq_add,←two_mul]
  exact mul_ne_zero (by norm_num) (acoustic_ell_ne sound_ell_plus_sq)

lemma acoustic_fixed_disk_difference_bound {a r:ℝ} {p q:ℂ}
    (P:p∈ball (soundQNMCenter a) r) (Q:q∈ball (soundQNMCenter a) r):
    ‖p-q‖<2*r:=by
  have P':‖p-soundQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using P
  have Q':‖q-soundQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using Q
  have E:p-q=(p-soundQNMCenter a)-(q-soundQNMCenter a):=by ring
  rw [E]
  exact (norm_sub_le _ _).trans_lt (by linarith)

theorem actual_hot_sound_pair_distinct {a r:ℝ} (r0:0<r):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∀dp∈ball (soundQNMCenter a) r,∀dm∈ball (soundQNMCenter a) r,
      soundContinuedFrequency ε soundEllPlus dp≠soundContinuedFrequency ε soundEllMinus dm:=by
  have E:Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have R:0<‖soundEllPlus-soundEllMinus‖/(2*r):=div_pos sound_ell_diff_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin,E.eventually (Iio_mem_nhds R)] with ε Ep Es
  have e:0<ε:=Ep
  intro dp Dp dm Dm F
  unfold soundContinuedFrequency at F
  have H:=mul_left_cancel₀ (ofReal_ne_zero.mpr e.ne') F
  have Z:soundEllPlus-soundEllMinus= -(dp-dm)*(ε:ℂ):=by
    linear_combination (norm:=ring) H
  have Norm:=congrArg norm Z
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e] at Norm
  have B:=acoustic_fixed_disk_difference_bound Dp Dm
  have T:(2*r)*ε<‖soundEllPlus-soundEllMinus‖:=by
    rw [mul_comm]
    exact (lt_div_iff₀ (show 0<2*r by positivity)).mp Es
  nlinarith [mul_lt_mul_of_pos_right B e]

theorem actual_hot_sound_two_poles {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r<soundAttenuation a):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃dp∈ball (soundQNMCenter a) r,∃dm∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let sP:=soundContinuedFrequency ε soundEllPlus dp
      let sM:=soundContinuedFrequency ε soundEllMinus dm
      sP≠sM∧sP.re<0∧sM.re<0∧
      meromorphicOrderAt (soundContinuedPolar a K ha.le hot) sP=(-1)∧
      meromorphicOrderAt (soundContinuedPolar a K ha.le hot) sM=(-1)∧
      (∃Y D:ℝ→ℂ,Regular a K (rootP a K) sP Y D∧robin K (rootP a K) sP Y D=0∧Y 0≠0)∧
      (∃Y D:ℝ→ℂ,Regular a K (rootP a K) sM Y D∧robin K (rootP a K) sM Y D=0∧Y 0≠0):=by
  filter_upwards [actual_hot_sound_QNM ha hot r0 rh sound_ell_plus_sq sound_ell_plus_re,
    actual_hot_sound_QNM ha hot r0 rh sound_ell_minus_sq sound_ell_minus_re,
    actual_hot_sound_pair_distinct (a:=a) r0] with ε P M X
  obtain ⟨dp,Dp,Pn,Pu,FP,PM,OP,UniqueP⟩:=P
  obtain ⟨dm,Dm,Mn,Mu,FM,MM,OM,UniqueM⟩:=M
  obtain ⟨YP,DP,AP,BP,_,NP⟩:=FP
  obtain ⟨YM,DM,AM,BM,_,NM⟩:=FM
  exact ⟨dp,Dp,dm,Dm,X dp Dp dm Dm,Pn,Mn,OP,OM,⟨YP,DP,AP,BP,NP⟩,⟨YM,DM,AM,BM,NM⟩⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
