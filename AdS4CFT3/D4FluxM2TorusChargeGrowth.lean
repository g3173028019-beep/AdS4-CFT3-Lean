import AdS4CFT3.D4FluxM2TorusFiniteCharges

/-! # The Hopf charge of the positive-winding family is unbounded

Uniformly on the last unit of log radius before the outer equator,
A(x) ≥ exp(−1/(2w)); this follows from the actual maximal logarithmic
slope of the radial first integral, not a guessed profile shape. The
factor r³/(1+r²) in the canonical density then implies exponentially
growing integrated charge as the outer radius grows. This proves that
large flux is available, separately from interpolation between shapes. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusChargeGrowth
open Real Set MeasureTheory
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusSmoothSheets (height height_pos)
open D4FluxM2TorusCanonicalDensities
open D4FluxM2TorusFiniteCharges (charge integrable_paired)
open D4FluxM2TorusNoether (J)
def loss (w:ℝ):ℝ:=exp (-(1/(2*w)))
theorem log_growth {w:ℝ} (h:0<w) {x y:ℝ} (xy:x≤y) :
    shape w y-shape w x≤(y-x)/(2*w) := by
  rcases xy.lt_or_eq with lt|rfl
  · obtain ⟨c,_,p⟩:=exists_hasDerivAt_eq_slope (shape w) (D4FluxM2TorusFirstIntegral.slope w)
      lt (shape_continuous w).continuousOn (fun c _=>shape_jet h c)
    have S:D4FluxM2TorusFirstIntegral.slope w c≤1/(2*w):=by
      unfold D4FluxM2TorusFirstIntegral.slope
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_pos h (show 0<2*w+1 by linarith)]
    rw [p,div_le_iff₀ (sub_pos.mpr lt)] at S;convert S using 1 <;> ring
  · simp
theorem cap {w C:ℝ} (h:0<w) (W:Window w C) {x:ℝ} (l:W.hi-1≤x) (u:x≤W.hi) :
    loss w≤amplitude w C x := by
  rw [loss,amplitude,exp_le_exp];have d:=log_growth h u;rw [W.high] at d
  have a:(W.hi-x)/(2*w)≤1/(2*w):=div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith
theorem cap_density {w C:ℝ} (h:0<w) (W:Window w C) {x:ℝ} (i:shape w x<C)
    (l:W.hi-1≤x) (u:x≤W.hi) (lo:0≤x) : exp (W.hi-1)*(loss w)^2≤paired J w C x := by
  let r:=exp x;let A:=amplitude w C x
  have r1:1≤r:=Real.one_le_exp_iff.mpr lo
  have rp:0<r:=exp_pos _;have ap:0<A:=exp_pos _
  have a0:0<loss w:=exp_pos _
  have hp:=height_pos i
  have h1:height w C x≤1:=by
    unfold height;rw [Real.sqrt_le_iff];constructor <;> nlinarith [sq_nonneg (amplitude w C x)]
  have g0:=D4FluxM2TorusCalibration.positive_g r
  have radial:r/2≤r^3/D4FluxM2TorusCalibration.g r:=by
    rw [le_div_iff₀ g0];unfold D4FluxM2TorusCalibration.g
    nlinarith [mul_nonneg rp.le (sub_nonneg.mpr (one_le_pow₀ r1 (n:=2)))]
  have pref:2≤2*(w+1/2)/w:=by rw [le_div_iff₀ h];linarith
  have n:0≤jNum w C x:=by unfold jNum;positivity [D4FluxM2TorusCalibration.positive_g (exp x)]
  have atx:r*A^2≤jNum w C x:=by
    calc
      r*A^2=(2*(r/2))*A^2:=by ring
      _≤(2*(w+1/2)/w*(r^3/D4FluxM2TorusCalibration.g r))*A^2:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul pref radial (by positivity) (le_trans (by norm_num) pref)) (sq_nonneg _)
      _=_:=by unfold r A jNum;ring
  calc
    _≤r*A^2:=mul_le_mul (Real.exp_le_exp.mpr l) (pow_le_pow_left₀ a0.le (cap h W l u) 2)
      (sq_nonneg _) rp.le
    _≤jNum w C x:=atx
    _≤jNum w C x/height w C x:=(le_div_iff₀ hp).mpr (mul_le_of_le_one_right n h1)
    _≤paired J w C x:=by rw [paired,(both_J h i).1,(both_J h i).2];linarith [div_nonneg n hp.le]
theorem end_bound {w C:ℝ} (h:0<w) (W:Window w C) (wide:pivot w<W.hi-1) (large:1≤W.hi) :
    exp (W.hi-1)*(loss w)^2≤charge W J := by
  have l:W.lo<W.hi-1:=(D4FluxM2TorusFoldIntegrability.pivot_inside h W).1.trans wide
  have u:W.hi-1<W.hi:=by linarith
  have j:=(integrable_paired h W).1
  have jl:=j.mono_set (c:=W.lo) (d:=W.hi-1) (by rw [uIcc_of_le l.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc le_rfl u.le)
  have ju:=j.mono_set (c:=W.hi-1) (d:=W.hi) (by rw [uIcc_of_le u.le,uIcc_of_le W.gap.le];exact Icc_subset_Icc l.le le_rfl)
  have p:=intervalIntegral.intervalIntegral_pos_of_pos_on jl
    (fun x hx=>positive_J h ((W.inside _).mpr ⟨hx.1,hx.2.trans u⟩)) l
  have B:=intervalIntegral.integral_mono_on_of_le_Ioo u.le
    (intervalIntegrable_const (c:=exp (W.hi-1)*(loss w)^2)) ju
    (fun x hx=> cap_density h W ((W.inside _).mpr ⟨l.trans hx.1,hx.2⟩) hx.1.le hx.2.le (by linarith [hx.1]))
  rw [intervalIntegral.integral_const,smul_eq_mul,show W.hi-(W.hi-1)=1 by ring,one_mul] at B
  rw [charge,←intervalIntegral.integral_add_adjacent_intervals jl ju];linarith
theorem unbounded {w:ℝ} (h:0<w) (B:ℝ) :
    ∃(C:ℝ)(W:Window w C), B<charge W J := by
  have d:0<(loss w)^2:=sq_pos_of_pos (exp_pos _)
  let y:=max (pivot w+2) (max 2 (B/(loss w)^2+1))
  have py:pivot w+2≤y:=le_max_left ..
  have large:2≤y:=((le_max_left ..).trans (le_max_right ..))
  have byy:B/(loss w)^2+1≤y:=((le_max_right ..).trans (le_max_right ..))
  have pY:pivot w<y:=by linarith
  have pc:shape w (pivot w)<shape w y:=(branches h).2 self_mem_Ici (show pivot w≤y from pY.le) pY
  obtain ⟨W⟩:=D4FluxM2TorusTopology.window h pc
  have eq:W.hi=y:=by
    rcases (W.roots y).mp rfl with lo|hi
    · linarith [(D4FluxM2TorusFoldIntegrability.pivot_inside h W).1]
    · exact hi.symm
  have b:B<exp (W.hi-1)*(loss w)^2:=by
    apply (div_lt_iff₀ d).mp
    rw [eq];linarith [Real.add_one_le_exp (y-1)]
  exact ⟨_,W,b.trans_le (end_bound h W (by rw [eq];linarith) (by rw [eq];linarith))⟩
end AdS4CFT3.D4FluxM2TorusChargeGrowth
#print axioms AdS4CFT3.D4FluxM2TorusChargeGrowth.unbounded
