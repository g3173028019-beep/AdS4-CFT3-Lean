import AdS4CFT3.TwistedForceLog
/-! # One logarithmic Bethe-force row with a slowly moving angular phase
The entire finite row is retained; its real or imaginary logarithm has
the local Fourier value at every fixed interior quantile. This also
applies to the left row, where the angular slope is negative. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Finset Filter Set
open scoped Topology
def phaseRow (F:ℝ→ℝ→ℝ)(D κ θ h:ℝ)(m:ℕ):ℝ:=
  h*∑j∈range m,F (θ+κ*h*sample h j) (-D*sample h j)
def rowAmp (S:ℝ→ℝ)(κ θ h:ℝ)(n j:ℕ):ℝ:=S (n*(θ+κ*h*sample h j))
def rowY (D h:ℝ)(j:ℕ):ℝ:=D*sample h j
private theorem row_modes {S:ℝ→ℝ}{F:ℝ→ℝ→ℝ}(H:∀φ s,s<0→HasSum (fun n:ℕ=>S (n*φ)/(n:ℝ)*Real.exp (n*s)) (F φ s))
    {D h:ℝ}(hD:0<D)(hh:0<h)(κ θ:ℝ)(m:ℕ):
    phaseRow F D κ θ h m=∑'n:ℕ,movingMode h m (rowAmp S κ θ h n) (rowY D h) n/(n:ℝ):=by
  have hn (j:ℕ): -D*sample h j<0:=by unfold sample;exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hD) (by positivity)
  have hp (n:ℕ): movingMode h m (rowAmp S κ θ h n) (rowY D h) n/(n:ℝ)=
      h*∑j∈range m,S (n*(θ+κ*h*sample h j))/(n:ℝ)*Real.exp (n*(-D*sample h j)):=by
    unfold movingMode rowAmp rowY;rw [mul_div_assoc,Finset.sum_div];congr 1
    apply Finset.sum_congr rfl;intro j _;rw [show (n:ℝ)*(-D*sample h j)= -(n:ℝ)*(D*sample h j) by ring];ring
  unfold phaseRow;simp_rw [hp];rw [tsum_mul_left,Summable.tsum_finsetSum (fun j _=>(H _ _ (hn j)).summable)]
  congr 1;apply Finset.sum_congr rfl;intro j _;exact (H _ _ (hn j)).tsum_eq.symm
theorem local_row_limit {S:ℝ→ℝ}{F:ℝ→ℝ→ℝ}
    (H:∀φ s,s<0→HasSum (fun n:ℕ=>S (n*φ)/(n:ℝ)*Real.exp (n*s)) (F φ s))
    (hs:Continuous S)(hb:∀a,|S a|≤1)(hl:∀a b,|S a-S b|≤|a-b|){D κ θ:ℝ}(hD:0<D)
    {ψ h:ℕ→ℝ}{m:ℕ→ℕ}(hψ:Tendsto ψ atTop (𝓝 θ))
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>phaseRow F D κ (ψ N) (h N) (m N)) atTop
      (𝓝 ((1/D)*(∑'n:ℕ,S (n*θ)/(n:ℝ)^2))):=by
  rw [←tsum_mul_left]
  let term:=fun (N n:ℕ)=>movingMode (h N) (m N) (rowAmp S κ (ψ N) (h N) n) (rowY D (h N)) n/(n:ℝ)
  have tlim (n:ℕ):Tendsto (fun N=>term N n) atTop (𝓝 (1/D*(S (n*θ)/(n:ℝ)^2))):=by
    by_cases hn:n=0
    · simp [hn,term]
    · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
      let base:=fun N=>S (n*ψ N)*meshMass (n*D) (h N) (m N)
      have hbase:Tendsto base atTop (𝓝 (S (n*θ)*(1/(n*D)))):=
        (hs.continuousAt.tendsto.comp (hψ.const_mul _)).mul (mesh_limit (mul_pos hr hD) hh hm)
      let C:=driftMajor n D (n*|κ|) 1 0
      have hz:Tendsto (fun N=>h N*C) atTop (𝓝 0):=by simpa using (tendsto_nhdsWithin_iff.1 hh).1.mul_const C
      have he:Tendsto (fun N=>movingMode (h N) (m N) (rowAmp S κ (ψ N) (h N) n) (rowY D (h N)) n-base N)
          atTop (𝓝 0):=by
        apply squeeze_zero_norm' _ hz
        filter_upwards [(tendsto_nhdsWithin_iff.1 hh).2] with N hh'
        have hhp:0<h N:=hh'
        rw [Real.norm_eq_abs];apply le_trans (b:=h N*driftMajor n D (n*|κ|) |S (n*ψ N)| 0)
        · apply moving_mode_error hhp hhp.le hr hD le_rfl (by positivity) le_rfl
          · intro _ _;rfl
          · intro _ _;simp [rowY]
          · intro j hj;unfold rowAmp
            calc
              _≤|(n:ℝ)*(ψ N+κ*h N*sample (h N) j)-n*ψ N|:=hl _ _
              _= _:=by
                have hj':0≤sample (h N) j:=by unfold sample;positivity
                rw [show (n:ℝ)*(ψ N+κ*h N*sample (h N) j)-n*ψ N=n*κ*h N*sample (h N) j by ring]
                simp only [abs_mul,abs_of_pos hr,abs_of_pos hhp,abs_of_nonneg hj']
        · simp [C,driftMajor]
      have hh':=(he.add hbase).div_const (n:ℝ);simp only [sub_add_cancel,zero_add] at hh'
      convert hh' using 1;ring
  have bound (N:ℕ)(hh':0<h N)(n:ℕ):‖term N n‖≤(1/D)/(n:ℝ)^2:=by
    by_cases hn:n=0
    · simp [term,hn]
    · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
      unfold term;rw [Real.norm_eq_abs,abs_div,abs_of_pos hr]
      calc
        _≤(1/((n:ℝ)*D))/n:=by
          apply div_le_div_of_nonneg_right _ hr.le
          apply moving_bounded hh' hr hD zero_le_one
          · intro _ _;exact hb _
          · intro _ _;rfl
        _= _:=by ring
  have hsum:Summable (fun n:ℕ=>(1/D)/(n:ℝ)^2):=by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_nat_pow.mpr (by decide:1<2)).mul_left (1/D)
  apply (tendsto_tsum_of_dominated_convergence hsum tlim
    ((tendsto_nhdsWithin_iff.1 hh).2.mono fun N hN=>bound N hN)).congr'
  filter_upwards [(tendsto_nhdsWithin_iff.1 hh).2] with N hN;exact (row_modes H hD hN _ _ _).symm
theorem real_row_limit {D κ θ:ℝ}(hD:0<D)(hw:θ∈Set.Icc 0 (2*Real.pi))
    {ψ h:ℕ→ℝ}{m:ℕ→ℕ}(hψ:Tendsto ψ atTop (𝓝 θ))
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>phaseRow realLog D κ (ψ N) (h N) (m N)) atTop (𝓝 (gp 1 Real.pi θ/(2*D))):=by
  have r:=local_row_limit (F:=realLog) (κ:=κ) (fun _ _ hs=>real_log_series hs) Real.continuous_cos
    Real.abs_cos_le_one Real.abs_cos_sub_cos_le hD hψ hh hm
  rw [(di_fourier hw.1 hw.2).tsum_eq] at r;convert r using 1;ring
theorem im_row_limit {D κ θ:ℝ}(hD:0<D)
    {ψ h:ℕ→ℝ}{m:ℕ→ℕ}(hψ:Tendsto ψ atTop (𝓝 θ))
    (hh:Tendsto h atTop (𝓝[>] 0))(hm:Tendsto (fun N=>h N*(m N:ℝ)) atTop atTop):
    Tendsto (fun N=>phaseRow logSlope D κ (ψ N) (h N) (m N)) atTop
      (𝓝 ((1/D)*(∑'n:ℕ,Real.sin (n*θ)/(n:ℝ)^2))):=
  local_row_limit (fun _ _ hs=>log_series hs) Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le hD hψ hh hm
#print axioms real_row_limit
end AdS4CFT3.Twisted.RadialBethe

