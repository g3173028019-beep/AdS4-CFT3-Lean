import AdS4CFT3.TwistedChannel
/-! # The entire imaginary finite Bethe potential on a trial cloud
The classical complex CS term, all diagonal dilogarithms, both triangular
orderings of all four species, and the integer-branch term are included.
The result is the leading functional on a supplied regular profile; this
is not a proof that finite Bethe roots lie on or converge to that profile. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset MeasureTheory
open scoped Topology
def four (D:Charges)(f:ℝ→ℝ):ℝ:=f D.c+f D.d-f (2*Real.pi-D.a)-f (2*Real.pi-D.b)
def bare (D:Charges)(a T:ℝ):ℝ:=four D (fun δ=>radial (a+δ) T)
def bulkPair (D:Charges)(a b T:ℝ):ℝ:=
  bare D a (-T)+bare D b T-(4*Real.pi-D.sum)*T
theorem exact_branch_removal (D:Charges)(a b T:ℝ):
    bulkPair D a b T=four D (fun δ=>twoBody (a+δ) (b+δ) T):=by
  unfold bulkPair bare four twoBody Charges.sum;ring
def orderedSum (N:ℕ)(f:ℕ→ℕ→ℝ):ℝ:=(1/((N:ℝ)*Real.sqrt N))*
  ∑i∈range N,∑l∈range (neighbours N i),f i (i+l+1)
private theorem four_sum (D:Charges)(F:ℝ→ℕ→ℕ→ℝ)(N:ℕ):
    orderedSum N (fun i j=>four D (fun δ=>F δ i j))=four D (fun δ=>orderedSum N (F δ)):=by
  unfold orderedSum four;simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib];ring
def offDiagonal (D:Charges)(X u v:ℝ→ℝ)(N:ℕ):ℝ:=orderedSum N (fun i j=>
  bulkPair D (v (origin N j)-u (origin N i)) (v (origin N i)-u (origin N j)) (gap X N i j))
theorem off_channels (D:Charges)(X u v:ℝ→ℝ)(N:ℕ):
    offDiagonal D X u v N=four D (fun δ=>channel X u v δ N):=by
  unfold offDiagonal;simp_rw [exact_branch_removal];apply four_sum
def diagonal (D:Charges)(u v:ℝ→ℝ)(N:ℕ):ℝ:=(1/((N:ℝ)*Real.sqrt N))*
  ∑i∈range N,bare D (v (origin N i)-u (origin N i)) 0
def zetaTwo:ℝ:=∑'n:ℕ,1/(n:ℝ)^2
private theorem radial_zero_bound (θ:ℝ):|radial θ 0|≤zetaTwo:=by
  rw [inside (le_refl 0),←Real.norm_eq_abs]
  apply tsum_of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide:1<2)).hasSum
  intro n;unfold liTerm;simp only [mul_zero,Real.exp_zero,mul_one,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  gcongr;exact Real.abs_sin_le_one _
private theorem diag_bound (D:Charges)(s:ℝ):|bare D s 0|≤4*zetaTwo:=by
  unfold bare four
  calc
    _≤(|radial (s+D.c) 0|+|radial (s+D.d) 0|)+|radial (s+(2*Real.pi-D.a)) 0|+|radial (s+(2*Real.pi-D.b)) 0|:=by
      have hs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
      dsimp only
      linarith [hs (radial (s+D.c) 0+radial (s+D.d) 0-radial (s+(2*Real.pi-D.a)) 0) (radial (s+(2*Real.pi-D.b)) 0),hs (radial (s+D.c) 0+radial (s+D.d) 0) (radial (s+(2*Real.pi-D.a)) 0),abs_add_le (radial (s+D.c) 0) (radial (s+D.d) 0)]
    _≤ _:=by linarith [radial_zero_bound (s+D.c),radial_zero_bound (s+D.d),radial_zero_bound (s+(2*Real.pi-D.a)),radial_zero_bound (s+(2*Real.pi-D.b))]
theorem diagonal_small (D:Charges)(u v:ℝ→ℝ):Tendsto (diagonal D u v) atTop (𝓝 0):=by
  have hh:Tendsto (fun N=>scaleN N*(4*zetaTwo)) atTop (𝓝 0):=by simpa using (tendsto_nhdsWithin_iff.1 scaleN_limit).1.mul_const (4*zetaTwo)
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold diagonal;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<1/((N:ℝ)*Real.sqrt N) by positivity)]
  calc
    _≤(1/((N:ℝ)*Real.sqrt N))*∑i∈range N,|bare D (v (origin N i)-u (origin N i)) 0|:=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _≤(1/((N:ℝ)*Real.sqrt N))*∑i∈range N,4*zetaTwo:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity);apply Finset.sum_le_sum;intro i hi;exact diag_bound _ _
    _= _:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,scaleN];field_simp
def finiteBethePotential (D:Charges)(X u v:ℝ→ℝ)(N:ℕ):ℝ:=
  csNormalized N X u v+diagonal D u v N+offDiagonal D X u v N
structure BetheProfile (D:Charges)(u v:ℝ→ℝ)(Lu Lv:ℝ):Prop where
  lpos:0≤Lu ∧ 0≤Lv
  ucont:ContinuousOn u (Set.Icc 0 1)
  vcont:ContinuousOn v (Set.Icc 0 1)
  uslope:rightLip u Lu
  vslope:rightLip v Lv
  windowC:WeylWindow u v D.c
  windowD:WeylWindow u v D.d
  windowA:WeylWindow u v (2*Real.pi-D.a)
  windowB:WeylWindow u v (2*Real.pi-D.b)
theorem full_functional {Q:Charges}{X d u v:ℝ→ℝ}{c K Lu Lv:ℝ}
    (H:Cloud X d c K)(hX:ContinuousOn X (Set.Icc 0 1))(P:BetheProfile Q u v Lu Lv):
    Tendsto (finiteBethePotential Q X u v) atTop
      (𝓝 ((∫q:ℝ in Set.Ico 0 1,X q*(v q-u q))+
        ∫q:ℝ in Set.Ico 0 1,bethePoly Q (v q-u q)/d q)):=by
  let f:=fun δ q:ℝ=>g 1 Real.pi (ang u v δ q q)/d q
  have hlim (δ:ℝ)(W:WeylWindow u v δ):Tendsto (channel X u v δ) atTop
      (𝓝 (∫q:ℝ in Set.Ico 0 1,f δ q)):=channel_limit H P.lpos.1 P.lpos.2 P.ucont P.vcont P.uslope P.vslope W
  have hint (δ:ℝ):IntegrableOn (f δ) (Set.Ico 0 1):=by
    have hc:ContinuousOn (f δ) (Set.Icc 0 1):=by
      have ha:ContinuousOn (fun q=>ang u v δ q q) (Set.Icc 0 1):=(P.vcont.sub P.ucont).add continuousOn_const
      have hg:Continuous (g 1 Real.pi):=by unfold g;fun_prop
      exact (hg.comp_continuousOn ha).div H.slope (fun x hx=>(H.pos.trans_le (H.floorSlope x hx)).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hv:=(hlim _ P.windowC).add (hlim _ P.windowD) |>.sub (hlim _ P.windowA) |>.sub (hlim _ P.windowB)
  have val:(∫q:ℝ in Set.Ico 0 1,bethePoly Q (v q-u q)/d q)=four Q (fun δ=>∫q:ℝ in Set.Ico 0 1,f δ q):=by
    have Hcd:IntegrableOn (fun q=>f Q.c q+f Q.d q) (Set.Ico 0 1):=(hint _).add (hint _)
    have Hcda:IntegrableOn (fun q=>f Q.c q+f Q.d q-f (2*Real.pi-Q.a) q) (Set.Ico 0 1):=Hcd.sub (hint _)
    trans ∫q:ℝ in Set.Ico 0 1,f Q.c q+f Q.d q-f (2*Real.pi-Q.a) q-f (2*Real.pi-Q.b) q
    · apply setIntegral_congr_fun measurableSet_Ico;intro q hq;dsimp only [f,ang]
      rw [←branch_kernel];unfold normalizedAngles;ring_nf
    · unfold four;rw [integral_sub Hcda (hint _),integral_sub Hcd (hint _),integral_add (hint _) (hint _)]
  have hh:=((cs_limit hX P.ucont P.vcont).add (diagonal_small Q u v)).add hv
  rw [add_zero] at hh;rw [val]
  apply hh.congr;intro N;rw [finiteBethePotential,off_channels];rfl
#print axioms full_functional
end AdS4CFT3.Twisted.RadialBethe

