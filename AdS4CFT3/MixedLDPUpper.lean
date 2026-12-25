import AdS4CFT3.MixedLDPLower
/-! # Global upper bound and a good, nonquadratic rate
The rate is even and increases with |x|, hence the two optimized tails
already control arbitrary closed sets (in fact, arbitrary outer sets). -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas MeasureTheory Real Set Filter
open scoped Topology
lemma Ici_upper {k:ℕ} (hk:0<k) (m:ℝ) {x ε:ℝ} (hx:0≤x) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,P k n m 0 (Ici x)≤exp ((-I (amp k m) x+ε)*Tilt.size n):=by
  let r:=amp k m
  let w:=η r x
  have hr:=amp_pos hk m
  have hw:|w|<1:=strip_eta hr x
  have hw0:0≤w:=div_nonneg hx (rad_pos hr x).le
  have H:=(exposed hr x).2
  exact chernoff hk m (by norm_num) hw measurableSet_Ici
    (fun y hy=>mul_le_mul_of_nonneg_left hy (show 0≤w-0 by linarith))
    (by change B r w-B r 0-(w-0)*x< -I r x+ε;change w*x-(B r w-B r 0)=_ at H;linarith)
lemma Iic_upper {k:ℕ} (hk:0<k) (m:ℝ) {x ε:ℝ} (hx:x≤0) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,P k n m 0 (Iic x)≤exp ((-I (amp k m) x+ε)*Tilt.size n):=by
  let r:=amp k m
  let w:=η r x
  have hr:=amp_pos hk m
  have hw:|w|<1:=strip_eta hr x
  have hw0:w≤0:=div_nonpos_of_nonpos_of_nonneg hx (rad_pos hr x).le
  have H:=(exposed hr x).2
  exact chernoff hk m (by norm_num) hw measurableSet_Iic
    (fun y hy=>mul_le_mul_of_nonpos_left hy (show w-0≤0 by linarith))
    (by change B r w-B r 0-(w-0)*x< -I r x+ε;change w*x-(B r w-B r 0)=_ at H;linarith)
lemma good {r:ℝ} (hr:0<r) (b:ℝ):IsCompact {x:ℝ | I r x≤b}:=by
  have hc:Continuous (I r):=by unfold I rad;fun_prop
  apply (isCompact_Icc (α:=ℝ) (a:=-(r+b)) (b:=r+b)).of_isClosed_subset (isClosed_le hc continuous_const)
  intro x hx
  have h:rad r x≤r+b:=by change rad r x-r≤b at hx;linarith
  have hl:|x|≤rad r x:=by nlinarith only [rad_sq r x,rad_pos hr x,sq_abs x,abs_nonneg x,sq_nonneg r]
  exact abs_le.mp (hl.trans h)
theorem upper {k:ℕ} (hk:0<k) (m:ℝ) {E:Set ℝ} {b ε:ℝ}
    (hE:∀x∈E,b≤I (amp k m) x) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,P k n m 0 E≤exp ((-b+ε)*Tilt.size n):=by
  let r:=amp k m
  have hr:=amp_pos hk m;have h0:|(0:ℝ)|<1:=by norm_num
  by_cases hb:b≤0
  · exact .of_forall fun n=>(P_le hk n m h0 E).trans (one_le_exp_iff.mpr (mul_nonneg (by linarith) (by unfold Tilt.size;positivity)))
  have hbp:0<b:=lt_of_not_ge hb
  let q:=sqrt (b*(b+2*r))
  have hq:0<q:=by unfold q;positivity
  have hq2:q^2=b*(b+2*r):=sq_sqrt (by positivity)
  have hu:rad r q=b+r:=by
    apply (sq_eq_sq₀ (rad_pos hr q).le (by positivity)).mp
    rw [rad_sq,hq2];ring
  have hIq:I r q=b:=by rw [I,hu];ring
  have hIm:I r (-q)=b:=by simpa only [I,rad,neg_sq] using hIq
  have hsub:E⊆Ici q∪Iic (-q):=by
    intro x hx;have H:=hE x hx
    change b≤rad r x-r at H
    have hx2:(b+r)^2≤(rad r x)^2:=by apply pow_le_pow_left₀ (by positivity);linarith
    have hab:q≤|x|:=by nlinarith only [hx2,rad_sq r x,hq2,sq_abs x,abs_nonneg x,hq]
    rcases le_abs.mp hab with H|H
    · exact Or.inl H
    · exact Or.inr (by change x≤ -q;linarith)
  have hR:=Ici_upper hk m hq.le (show 0<ε/2 by positivity)
  have hL:=Iic_upper hk m (neg_nonpos.mpr hq.le) (show 0<ε/2 by positivity)
  change ∀ᶠ n:ℕ in atTop,P k n m 0 (Ici q)≤exp ((-I r q+ε/2)*Tilt.size n) at hR
  change ∀ᶠ n:ℕ in atTop,P k n m 0 (Iic (-q))≤exp ((-I r (-q)+ε/2)*Tilt.size n) at hL
  rw [hIq] at hR;rw [hIm] at hL
  have hinf:Tendsto (fun n=>exp ((ε/2)*Tilt.size n)) atTop atTop:=
    tendsto_exp_atTop.comp (size_inf.const_mul_atTop (by positivity))
  filter_upwards [hR,hL,hinf.eventually (eventually_ge_atTop (2:ℝ))] with n hR hL h2
  apply (P_mono hk n m h0 hsub).trans ((P_union hk n m h0 _ _).trans ((add_le_add hR hL).trans _))
  rw [←two_mul,show (-b+ε)*Tilt.size n=(ε/2)*Tilt.size n+(-b+ε/2)*Tilt.size n by ring,exp_add]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
end AdS4CFT3.MassGas.LDP
