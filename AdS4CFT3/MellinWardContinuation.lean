import AdS4CFT3.MellinWardKinematics
import AdS4CFT3.MellinWardBootstrap
/-! # Analytic continuation to the bootstrap sampling grid
Only the *reduced* equation is evaluated on even external Gamma poles.
Continuity from genuinely nonintegral s,t,u proves these six samples are
necessary for every solution of Ward on the generic Mellin sheet. -/
namespace AdS4CFT3.MellinWardContinuation
open Filter MellinWard MellinWardAnsatz MellinWardAlgebra MellinWardBootstrap
open MellinGrid MellinPole MellinShift MellinSpin Real
open scoped Topology
noncomputable section
def move (a δ:ℝ):ℂ:=(a:ℂ)+(δ:ℂ)*Complex.I
theorem nonint {s:ℂ} (h:s.im≠0):good s:=by intro i he;apply h;rw [he];simp
theorem moved (a d:ℝ) (hd:0<d):good (move a d):=by apply nonint;simpa [move] using hd.ne'
theorem reflected (a b d:ℝ) (hd:0<d):good (4-move a d-move b d):=by
  apply nonint;simp [move,Complex.sub_im];linarith
@[fun_prop] theorem fn_cont {s:ℂ} (h:Regular s):ContinuousAt fn s:=(F_holomorphic h).continuousAt.div_const _
macro "atEven" : tactic => `(tactic| (norm_num [move] <;>
  solve | (convert! regularEven (-7) using 1 <;>norm_num) |
    (convert! regularEven (-6) using 1 <;>norm_num) | (convert! regularEven (-5) using 1 <;>norm_num) |
    (convert! regularEven (-4) using 1 <;>norm_num) | (convert! regularEven 2 using 1 <;>norm_num) |
    (convert! regularEven 3 using 1 <;>norm_num) | (convert! regularEven 4 using 1 <;>norm_num) |
    (convert! regularEven 5 using 1 <;>norm_num)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem continuous_grid (q:Par ℂ) (b:ℂ) (T:ℝ) (h:T=8 ∨ T=10):
    ContinuousAt (fun δ:ℝ=>ward₀ (shape q fn) (move 8 δ) (move T δ) b) 0:=by
  rcases h with rfl|rfl <;>simp only [ward₀,shape,a00,a10,a11,a20,vbar,gbar,r10,r11,r20,move] <;>
    fun_prop (disch:= atEven)

theorem global_unique (q:Par ℂ) (h:∀s t b:ℂ,good s→good t→good (4-s-t)→ward₀ (shape q fn) s t b=0):
    q=phys q.sc :=by
  have atGrid (T:ℝ) (hT:T=8 ∨ T=10) (b:ℂ) : ward₀ (shape q fn) 8 (T:ℂ) b=0:=by
    let W (d:ℝ):=ward₀ (shape q fn) (move 8 d) (move T d) b
    have hc:ContinuousAt W 0:=continuous_grid q b T hT
    have H:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact (h _ _ b (moved 8 d hd) (moved T d hd) (reflected 8 T d hd)).symm
    have H0:=tendsto_nhds_unique (hc.continuousWithinAt.tendsto (s:=Set.Ioi 0)) H
    simpa only [W,move,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_ofNat] using H0
  exact unique q (by simpa using atGrid 8 (Or.inl rfl)) (by simpa using atGrid 10 (Or.inr rfl))
#print axioms global_unique
end
end AdS4CFT3.MellinWardContinuation
