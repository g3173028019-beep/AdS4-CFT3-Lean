import AdS4CFT3.MellinEvenMixedRatio
/-! # Both physical Kaluza–Klein bins of the mixed noncontact loop

ACR 2107.10274v4 and 2207.11138v3 ancillary Mellin amplitudes have
independently identical projected *even-pole* masters after stripping
their one R⁴ Wilson factor. The digamma curvature remainder survives
at every finite even shell, but vanishes after flat scaling. The full
unorbifolded mixed dDisc (even log² + odd square-root) has twice the
single-bin weight with one Wilson rescaling: the k=1/k=2 ratio is
2^(5/3), not 2^(7/3) of the R⁴ square. Comparisons here are integrated. -/
namespace AdS4CFT3.MellinMixedKKOptical
open Real Filter Finset MellinEvenKKR4Physical MellinEvenKKR4Sum MellinEvenMixedRatio
open MellinOddKKR4 MellinUnorbifoldedOptical MellinOddKKAllOPE MellinKKPhaseAbsolute
open scoped Topology
noncomputable section
/-- The separate k=2 [0040] digamma coefficient from 3dnotebook.nb
(sha256 bea8df9e56f5d419430017003549592936ba26e164c008c46ac977857bf70511);
the other surviving coefficient is the same written polynomial (notebook). -/
theorem orbifold_master (s:ℂ):-8192*(s/2-2)*(s/2-1)*(5*s*(7*s*(9*s/2-49)/2+586)/2-1536)/105=
    MellinEvenMixedLoop.HC s ∧ MellinOddMixedLoop.notebook s=MellinOddMixedLoop.poly s:=by
  unfold MellinEvenMixedLoop.HC MellinEvenMixedLoop.J MellinOddMixedLoop.notebook MellinOddMixedLoop.poly MellinOddMixedLoop.quart
  constructor <;>ring
theorem hf_small (r:ℕ):MellinTwistFourOPE.hf r≤f r:=by
  induction r with
  | zero=>norm_num [MellinTwistFourOPE.hf,f]
  | succ r ih=>
    rw [MellinDescendantWeights.hf_succ,MellinKKPhaseGrowth.fs]
    exact mul_le_mul (by linarith) ih (MellinEvenKKR4Sum.hp r).le (by positivity)
theorem small (r:ℕ):0≤correction r ∧ correction r≤1:=by
  let x:ℚ:=r
  have h:=hp r;have z:=fp r;have nn:0≤x:=Nat.cast_nonneg _
  have cmp:(MellinTwistFourOPE.hf r)^2≤(f r)^2:=pow_le_pow_left₀ h.le (hf_small r) 2
  have pol:9*(2*x+1)*(2*x+3)≤224*(x+1)^2*(x+2)^2*(x+3)*(x+4):=by
    apply sub_nonneg.mp;ring_nf;positivity
  unfold correction;dsimp only
  constructor
  · positivity
  · have v:=mul_le_mul cmp pol (by positivity) (sq_nonneg _)
    apply (div_le_iff₀ (by positivity)).2
    dsimp only [x] at v
    linear_combination v
def X (r:ℕ):ℝ:=(ch r)⁻¹
theorem invlim:Tendsto X atTop (𝓝 0):=by
  apply tendsto_inv_atTop_zero.comp
  exact (tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop (by norm_num:0<(2:ℝ))).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))
theorem curvature:Tendsto (fun r=>(correction r:ℝ)/(ch r)^2) atTop (𝓝 0):=by
  apply squeeze_zero (fun r=>div_nonneg (by exact_mod_cast (small r).1) (sq_nonneg _))
    (fun r=>show (correction r:ℝ)/(ch r)^2≤1/(ch r)^2 from div_le_div_of_nonneg_right (by exact_mod_cast (small r).2) (sq_nonneg _))
  simpa [X,one_div,inv_pow] using invlim.pow 2
theorem numerator:Tendsto (fun r=>(112*(correction r:ℝ)+(d r:ℝ))/(ch r)^2) atTop (𝓝 (5/2)):=by
  have term (m:ℕ):(112*(correction m:ℝ)+(d m:ℝ))/(ch m)^2=
      112*((correction m:ℝ)/(ch m)^2)+(5/2+25/2*X m+3*X m^2):=by
    unfold d X ch;push_cast;field_simp [show 2*(m:ℝ)+2≠0 by positivity] <;>ring
  simp only [term];simpa using (curvature.const_mul 112).add
    (((tendsto_const_nhds (x:=(5/2:ℝ))).add (invlim.const_mul (25/2))).add ((invlim.pow 2).const_mul 3))
theorem mass:Tendsto (fun r=>(MellinEvenKKConvolution.weight r:ℝ)/(ch r)^8) atTop (𝓝 (5/1024)):=by
  have e (m:ℕ): (MellinEvenKKConvolution.weight m:ℝ)/(ch m)^8=
      5/1024*(∏i∈range 8,shift ((i:ℝ)-1) m):=by
    norm_num [MellinEvenKKConvolution.weight,ch,shift,prod_range_succ]
    field_simp [show 2*(m:ℝ)+2≠0 by positivity] <;>ring
  simp only [e];simpa using (tendsto_const_nhds (x:=(5/1024:ℝ))).mul
    (tendsto_finsetProd (s:=range 8) (fun i _=>limit ((i:ℝ)-1)))
def scaled (r:ℕ):ℝ:=((112*(correction r:ℝ)+(d r:ℝ))/(ch r)^2)/
  (56*π^2*C₄ 1*((MellinEvenKKConvolution.weight r:ℝ)/(ch r)^8))
theorem scaled_limit:Tendsto scaled atTop (𝓝 (64/(7*π^2*C₄ 1))):=by
  have v:=numerator.div ((tendsto_const_nhds (x:=(56*π^2*C₄ 1))).mul mass) (by positivity [MellinOddMixedOptical.cp]:56*π^2*C₄ 1*(5/1024)≠0)
  change Tendsto scaled atTop (𝓝 ((5/2)/(56*π^2*C₄ 1*(5/1024)))) at v;convert v using 2 <;>ring
theorem square (r:ℕ):evenDD r 1=π^2*(C₄ 1)^2/2*(factor r:ℝ)*(MellinEvenKKConvolution.weight r:ℝ):=by
  have e:evenDD r 1=4*π^2*coefficient 1 r:=by
    unfold evenDD coefficient;rw [mul_sum];apply sum_congr rfl;intro b _;simp
  rw [e,physical];push_cast;ring
def evenMixed (r:ℕ):ℝ:=DD r/(freeΓ (ch 0) (ch r)*(ch r)^17)
theorem finite (r:ℕ):evenMixed r=even r 1*scaled r:=by
  unfold evenMixed even scaled;rw [MellinEvenMixedRatio.total,square];push_cast
  have w:0<(MellinEvenKKConvolution.weight r:ℝ):=by unfold MellinEvenKKConvolution.weight;push_cast;positivity
  field_simp [pi_ne_zero,MellinOddMixedOptical.cp.ne',w.ne',(pos r).ne'] <;>ring
theorem absolute:Tendsto evenMixed atTop (𝓝 (2*π*C₄ 1/63)):=by
  simp_rw [show evenMixed=fun r=>even r 1*scaled r by funext r;exact finite r]
  have v:=(even_limit 1).mul scaled_limit;rw [halfcut,MellinOddMixedOptical.one] at v
  convert v using 2;field_simp [pi_ne_zero,MellinOddMixedOptical.cp.ne'] <;>ring
/-- Common even spectral shape, normalized with the single Wilson
coefficient belonging to the specified lens-space theory. -/
def normalizedEven (k:ℝ)(r:ℕ):ℝ:=C₄ k/C₄ 1*evenMixed r
theorem orbifold:Tendsto (normalizedEven 2) atTop (𝓝 (2*π*C₄ 2/63)):=by
  have v:=absolute.const_mul (C₄ 2/C₄ 1)
  change Tendsto (normalizedEven 2) atTop (𝓝 ((C₄ 2/C₄ 1)*(2*π*C₄ 1/63))) at v
  convert v using 2;field_simp [MellinOddMixedOptical.cp.ne'] <;>ring
theorem round:Tendsto (fun r=>evenMixed r+MellinOddMixedOptical.normalized r) atTop (𝓝 (4*π*C₄ 1/63)):=by
  convert absolute.add MellinOddMixedOptical.absolute using 2 <;>ring
theorem comparison:Tendsto (fun r=>evenMixed r+MellinOddMixedOptical.normalized r-dy (5/3)*normalizedEven 2 r)
    atTop (𝓝 0):=by
  have v:=round.sub (orbifold.const_mul (dy (5/3)))
  change Tendsto _ _ (𝓝 (4*π*C₄ 1/63-dy (5/3)*(2*π*C₄ 2/63))) at v
  have e:4*π*C₄ 1/63-dy (5/3)*(2*π*C₄ 2/63)=0:=by
    rw [MellinKKBothBulkOptical.wilson,show (5/3:ℝ)=1+2/3 by norm_num,MellinOddKKAllOPE.add,
      show dy 1=2 by norm_num [dy]];ring
  rw [e] at v;exact v
#print axioms absolute
#print axioms comparison
end
end AdS4CFT3.MellinMixedKKOptical
