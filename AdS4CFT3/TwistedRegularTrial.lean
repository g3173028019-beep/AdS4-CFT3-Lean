import AdS4CFT3.TwistedBetheProduct
/-! # A globally regular large-rank trial for the actual rational ABJM BAEs
Use exactly N holonomies in each gauge group, with open symmetric quantiles
(j+1)/(N+1). No diagonal hits the matter cut and no same-group eigenvalues
coincide. Removing the discarded endpoint from a finite rational product
costs D(z)→1 at every fixed interior quantile, including z→∞. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set Finset
open scoped Topology
def openX (s:Bool)(N j:ℕ):ℂ:=trialX s (N+1) (j+1)
def openRatio (s:Bool)(N i j:ℕ):ℂ:=if s then openX false N j/openX true N i else openX false N i/openX true N j
def openProduct (s:Bool)(N i:ℕ):ℂ:=openX s N i*∏j∈range N,FiniteBethe.hyper (openRatio s N i j)
def openBin (N:ℕ)(t:ℝ):ℕ:=bin (N+1) t-1
theorem open_nonzero (s:Bool)(N i:ℕ):openX s N i≠0:=Complex.exp_ne_zero _
theorem open_pole_free (s:Bool){i j N:ℕ}(hi:i<N)(hj:j<N):
    1-I*openRatio s N i j≠0 ∧ 1+I*openRatio s N i j≠0:=
  regular_pair s (Nat.succ_lt_succ hi) (Nat.succ_pos _) (Nat.succ_lt_succ hj)
private theorem normTrialX (s:Bool)(N j:ℕ):‖trialX s N j‖=Real.exp (-(Real.sqrt N)*symX (origin N j)):=by
  unfold trialX trialU holonomy;rw [Complex.norm_exp];simp [Complex.mul_re]
theorem open_injective (s:Bool)(N:ℕ):Function.Injective (openX s N):=by
  intro a b h
  have hpos:0<(N:ℝ)+1:=by positivity
  have hes:0<Real.sqrt ((N:ℝ)+1):=by positivity
  have hnorm:=congrArg norm h;change ‖trialX s (N+1) (a+1)‖=‖trialX s (N+1) (b+1)‖ at hnorm
  rw [normTrialX,normTrialX,Real.exp_eq_exp] at hnorm
  unfold symX origin at hnorm;push_cast at hnorm
  have he:=mul_left_cancel₀ (neg_ne_zero.mpr hes.ne') hnorm
  have hD:Real.sqrt 2*Real.pi≠0:=by positivity
  have hf:=mul_left_cancel₀ hD he
  have hg:=sub_left_inj.mp hf
  have hr:((a:ℝ)+1)=((b:ℝ)+1):= (div_left_inj' hpos.ne').mp hg
  exact_mod_cast (add_right_cancel hr)
theorem remove_endpoint (s:Bool)(N i:ℕ):
    betheProduct s (N+1) (i+1)=openProduct s N i*FiniteBethe.hyper (trialRatio s (N+1) (i+1) 0):=by
  unfold betheProduct openProduct;rw [Finset.prod_range_succ'];change _=trialX s (N+1) (i+1)*(∏j∈range N,FiniteBethe.hyper (trialRatio s (N+1) (i+1) (j+1)))*_;ring
private def rat (z:ℂ):ℂ:=(1-z)^2/(1+z)^2
private theorem rat_inv {z:ℂ}(hz:z≠0):rat z⁻¹=rat z:=by
  unfold rat
  rw [show 1-z⁻¹=(z-1)/z by field_simp,show 1+z⁻¹=(z+1)/z by field_simp,div_pow,div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hz)]
  rw [show (z-1)^2=(1-z)^2 by ring,add_comm z 1]
private theorem zero_radius {t:ℝ}(ht:t∈Set.Ioo 0 1):Tendsto (fun N=>signedRadius N (bin N t) 0) atTop atTop:=by
  have hq:=origin_limit (show t∈Set.Ico 0 1 from ⟨ht.1.le,ht.2⟩)
  have hD:0<symSpacing:=by unfold symSpacing;positivity
  have e:=(hq.const_mul symSpacing).pos_mul_atTop (mul_pos hD ht.1) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact e.congr (fun N=>by unfold signedRadius symSpacing symX;simp only [origin,Nat.cast_zero,zero_div,Function.comp_def];ring)
theorem discarded_along {r i:ℕ→ℕ}(radius:Tendsto (fun n=>signedRadius (r n) (i n) 0) atTop atTop)(s:Bool):
    Tendsto (fun N=>FiniteBethe.hyper (trialRatio s (r N) (i N) 0)) atTop (𝓝 1):=by
  let Z:=fun N=>I*trialRatio s (r N) (i N) 0
  have normZ (N:ℕ):‖Z N‖=Real.exp (pairT s (r N) (i N) 0):=by
    dsimp only [Z];rw [fugacity_pair,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have zne (N:ℕ):Z N≠0:=norm_pos_iff.mp ((normZ N) ▸ Real.exp_pos _)
  have hz:Tendsto (fun N=>if s then (Z N)⁻¹ else Z N) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e:=Real.tendsto_exp_neg_atTop_nhds_zero.comp radius
    cases s <;>simp only [ite_false,ite_true,Bool.false_eq_true,norm_inv,normZ,pairT,←Real.exp_neg] <;>exact e
  have Hr:ContinuousAt rat 0:=by unfold rat;fun_prop (disch:=norm_num)
  have e:=Hr.tendsto.comp hz
  have R:rat 0=1:=by norm_num [rat]
  rw [R] at e
  exact e.congr (fun N=>by cases s <;>simp only [Function.comp_apply,ite_false,ite_true,Bool.false_eq_true,rat_inv (zne N)] <;>rfl)
theorem discarded_approaches_one {t:ℝ}(ht:t∈Set.Ioo 0 1)(s:Bool):
    Tendsto (fun N=>FiniteBethe.hyper (trialRatio s N (bin N t) 0)) atTop (𝓝 1):=discarded_along (zero_radius ht) s
theorem regular_trial_bethe {t:ℝ}(ht:t∈Set.Ioo 0 1)(s:Bool):
    Tendsto (fun N=>openProduct s N (openBin N t)) atTop (𝓝 1):=by
  have add1:=tendsto_add_atTop_nat 1
  have htop:=(multiplicative_residual ht s).comp add1
  have hdel:=(discarded_approaches_one ht s).comp add1
  have hdiv:=htop.div hdel one_ne_zero
  simp only [div_one,Function.comp_def] at hdiv
  apply hdiv.congr'
  filter_upwards [add1.eventually (interior_bin ht),hdel.eventually_ne one_ne_zero] with N H hne
  have E:openBin N t+1=bin (N+1) t:=Nat.sub_add_cancel H.1
  change betheProduct s (N+1) (bin (N+1) t)/FiniteBethe.hyper (trialRatio s (N+1) (bin (N+1) t) 0)=_
  rw [←E,remove_endpoint];apply mul_div_cancel_right₀;simpa only [Function.comp_def,←E] using hne
#print axioms open_pole_free
#print axioms open_injective
#print axioms regular_trial_bethe
end AdS4CFT3.Twisted.RadialBethe
