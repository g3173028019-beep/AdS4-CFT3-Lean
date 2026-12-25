import AdS4CFT3.TwistedABJMActualPrincipalRadialCDF
/-! # Macroscopic equality of the two real radial empirical CDFs

Uniform true finite-rank bound with explicit real constant:
D_N≤2B_N/(1−e⁻¹)+2k+5 before normalization. For fixed physical
integer level and cross-node shell population ≤B_*√N, both
opposing normalized radial empirical distributions differ by
a quantity tending to zero uniformly in arbitrary rank-dependent
real thresholds. This is an actual discrete large-N matching
statement under a quantified density hypothesis, not an assumption
of paired eigenvalues or an assertion of continuum root existence.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter
variable {N k:ℕ}

theorem actual_principal_opposite_node_radial_cdf_real_budget(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (i0:Fin N)(w:CoeffPoint N)(P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T:-Real.pi≤η.im∧η.im≤Real.pi)(W:w∈actualPrincipalCanonicalVacua k η θ i0)
    (R:actualLogChartDistinct w){B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(t:ℝ):
    |(actualRadialCDFCount (fun i:Fin N=>(w (.inl i)).re) t:ℝ)-
      (actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re) t:ℝ)|≤
      actualPrincipalQuantileError B+2*(k:ℝ)+5:=by
  let a:=actualPrincipalCDFQuantileBudget k B
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have a0:0≤a:=by unfold a actualPrincipalCDFQuantileBudget actualPrincipalQuantileError;positivity
  let C:=⌈a⌉₊
  have E:=actual_principal_opposite_node_radial_cdf_uniform hk η θ i0 w P Bal T W R B0 H C (Nat.le_ceil _) t
  have F:(C:ℝ)<a+1:=Nat.ceil_lt_add_one a0
  unfold a actualPrincipalCDFQuantileBudget at F
  linarith

def actualNormalizedOppositeCDFDifference(w:CoeffPoint N)(t:ℝ):ℝ:=
  |(actualRadialCDFCount (fun i:Fin N=>(w (.inl i)).re) t:ℝ)-
    (actualRadialCDFCount (fun j:Fin N=>(w (.inr j)).re) t:ℝ)|/(N:ℝ)

set_option maxHeartbeats 700000 in
theorem actual_principal_opposite_node_radial_cdf_large_rank(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (w:(N:ℕ)→CoeffPoint N)(P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T:-Real.pi≤η.im∧η.im≤Real.pi)
    (W:∀N,0<N→∃i0:Fin N,w N∈actualPrincipalCanonicalVacua k η θ i0)
    (R:∀N,0<N→actualLogChartDistinct (w N))(B:ℕ→ℝ){Bstar:ℝ}(B0:0≤Bstar)
    (H:∀N,0<N→0≤B N∧B N≤Bstar*Real.sqrt N∧actualRadialRowShellPopulationBound (w N) (B N))
    (t:ℕ→ℝ):
    Tendsto (fun N=>actualNormalizedOppositeCDFDifference (w N) (t N)) atTop (𝓝 0):=by
  let C:=2*Bstar/(1-Real.exp (-1))
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have L1:=((tendsto_const_nhds (x:=C)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have L2:=((tendsto_const_nhds (x:=2*(k:ℝ)+5)).div_atTop tendsto_natCast_atTop_atTop)
  have Lim:Tendsto (fun N:ℕ=>C/Real.sqrt N+(2*(k:ℝ)+5)/(N:ℝ)) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,zero_add] using L1.add L2
  refine squeeze_zero' (.of_forall fun _=>div_nonneg (abs_nonneg _) (by positivity)) ?_ Lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  obtain ⟨i0,V⟩:=W N hN
  obtain ⟨B_N,BS,D⟩:=H N hN
  have E:=actual_principal_opposite_node_radial_cdf_real_budget hk η θ i0 (w N) P Bal T V (R N hN) B_N D (t N)
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have r0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos_of_pos n0
  have U:actualPrincipalQuantileError (B N)≤C*Real.sqrt N:=by
    unfold actualPrincipalQuantileError C
    calc
      _≤2*(Bstar*Real.sqrt N/(1-Real.exp (-1))):=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right BS den.le) (by norm_num)
      _=_:=by ring
  calc
    _≤(actualPrincipalQuantileError (B N)+2*(k:ℝ)+5)/(N:ℝ):=div_le_div_of_nonneg_right E n0.le
    _≤(C*Real.sqrt N+(2*(k:ℝ)+5))/(N:ℝ):=div_le_div_of_nonneg_right (by linarith) n0.le
    _=_:=by
      rw [add_div]
      congr 1
      have S:=Real.sq_sqrt n0.le
      field_simp [n0.ne',r0.ne']
      rw [S]

#print axioms actual_principal_opposite_node_radial_cdf_real_budget
#print axioms actual_principal_opposite_node_radial_cdf_large_rank
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
