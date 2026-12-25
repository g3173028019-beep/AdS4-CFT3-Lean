import AdS4CFT3.TwistedVacuumExpCloud
import AdS4CFT3.TwistedVacuumWallMass
/-! # Exact Bethe force controls the pairwise chiral pole
The favorable and adverse signs of a fixed gauge row cannot both
approach a chiral wall. The adverse force is uniformly exponentially
decaying. Hence even for an arbitrary o(N) population of rows the sum
of the *absolute*, potentially singular chiral forces is o(N√N). -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem A_nonnegative {s y:ℝ}(ha:angle y)(hp:0≤y):0≤A s y:=by
  have z:angle 0:=by constructor <;>linarith [Real.pi_pos]
  have E:=(A_increasing s).monotoneOn z ha hp
  have hz:A s 0=0:=by unfold A;rw [Real.sin_zero,add_zero,sub_zero,div_self (Real.cosh_pos s).ne',Real.log_one]
  rw [hz] at E;exact E
theorem force_decay_band (s:ℝ){y:ℝ}(lo:0≤y)(hi:y≤Real.pi/4):A s y≤2*wallSlope*exp (-|s|):=by
  have ab:angle y:=by constructor <;>linarith [Real.pi_pos]
  have si:sin y≤sin (Real.pi/4):=Real.strictMonoOn_sin.monotoneOn (by constructor <;>linarith [Real.pi_pos]) (by constructor <;>linarith [Real.pi_pos]) hi
  have q:sin (Real.pi/4)<1:=by rw [←Real.sin_pi_div_two];apply Real.strictMonoOn_sin <;>first |constructor <;>linarith [Real.pi_pos] |linarith [Real.pi_pos]
  have sign:0≤sin (Real.pi/4):=Real.sin_nonneg_of_mem_Icc ⟨by positivity,by linarith [Real.pi_pos]⟩
  have sy:0≤sin y:=Real.sin_nonneg_of_mem_Icc ⟨lo,by linarith [Real.pi_pos]⟩
  obtain ⟨pp,pn⟩:=A_factors_pos s ab
  have nd:0<(1-sin (Real.pi/4))*cosh s:=mul_pos (sub_pos.mpr q) (cosh_pos s)
  have d:(1-sin (Real.pi/4))*cosh s≤cosh s-sin y:=by nlinarith [mul_le_mul_of_nonneg_right (Real.one_le_cosh s) sign]
  have eh:exp |s|≤2*cosh s:=by rw [←Real.cosh_abs s,Real.cosh_eq];linarith [Real.exp_pos (-|s|)]
  have h:A s y≤2/((1-sin (Real.pi/4))*cosh s):=by
    unfold A;calc
      _≤(cosh s+sin y)/(cosh s-sin y)-1:=log_le_sub_one_of_pos (div_pos pp pn)
      _=2*sin y/(cosh s-sin y):=by field_simp [pn.ne'] <;>ring
      _≤_:=div_le_div₀ (by norm_num) (by linarith [Real.sin_le_one y]) nd d
  apply h.trans;unfold wallSlope;rw [Real.exp_neg]
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos |s|)).mpr
  rw [div_mul_eq_mul_div,←mul_div_assoc]
  apply (div_le_div_iff₀ nd (sub_pos.mpr q)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right eh (sub_pos.mpr q).le]
theorem favorable_row {N:ℕ}(f s:Fin N→ℝ)(ff:allowed f)(i:Fin N)(fi:0≤f i):
    (∑j,|A (s j) (f i+f j)|)≤(∑j,A (s j) (f i+f j))+4*wallSlope*∑j,exp (-|s j|):=by
  have p(j:Fin N):|A (s j) (f i+f j)|≤A (s j) (f i+f j)+4*wallSlope*exp (-|s j|):=by
    have ha:=allowed_pair ff i j
    by_cases h:0≤f i+f j
    · rw [abs_of_nonneg (A_nonnegative ha h)];linarith [mul_pos (mul_pos (by norm_num : 0<(4:ℝ)) wallSlope_pos) (exp_pos (-|s j|))]
    · have g:0≤-(f i+f j):=by linarith
      have gu:-(f i+f j)≤Real.pi/4:=by linarith [(ff j).1]
      have hz:=force_decay_band (s j) g gu;rw [A_odd] at hz
      have neg:=A_nonnegative (s:=s j) (y:=-(f i+f j)) (by constructor <;>linarith [ha.1,ha.2]) g;rw [A_odd] at neg
      rw [abs_of_nonpos (by linarith)];linarith
  have z:=sum_le_sum (s:=univ) (fun j _=>p j);simpa only [sum_add_distrib,←mul_sum] using z
theorem force_row_total {N:ℕ}{w:Point N}(S:State 1 w)(i:Fin N):
    (∑j,|A (rpart w i-rpart w j) (apart w i+apart w j)|)≤|rpart w i|+4*wallSlope*∑j,exp (-|rpart w i-rpart w j|):=by
  let s:=fun j=>rpart w i-rpart w j;let a:=apart w
  have eq:=real_eq S i;rw [one_mul] at eq;change rpart w i=∑j,A (s j) (a i+a j) at eq
  rcases le_or_gt 0 (a i) with h|h
  · have z:=favorable_row a s (angles S) i h;rw [←eq] at z;exact z.trans (add_le_add (le_abs_self _) le_rfl)
  · let f:=fun j=> -a j
    have ff:allowed f:=fun j=>⟨by dsimp [f,a];linarith [(angles S j).2],by dsimp [f,a];linarith [(angles S j).1]⟩
    have neg(j):A (s j) (f i+f j)= -A (s j) (a i+a j):=by dsimp [f];rw [←neg_add,A_odd]
    have z:=favorable_row f s ff i (neg_nonneg.mpr h.le)
    simp_rw [neg,abs_neg] at z;rw [sum_neg_distrib,←eq] at z;exact z.trans (add_le_add (neg_le_abs _) le_rfl)
def markForce {N:ℕ}(U:Finset (Fin N))(w:Point N):ℝ:=(∑i∈U,∑j,|A (rpart w i-rpart w j) (apart w i+apart w j)|)/((N:ℝ)*sqrt N)
theorem mark_force_bound {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N)(U:Finset (Fin N)):
    markForce U w≤Λ*markMass U+(4/Real.pi)*exteriorLoss w+4*wallSlope*markExp U w:=by
  let x:=radialX w;let r:=rpart w;let u:=sqrt (N:ℝ)
  have up:0<u:=Real.sqrt_pos.mpr (by exact_mod_cast np)
  have iq(i:Fin N):|x i|≤Λ+(4/Real.pi)*penalty (x i):=by unfold penalty;rw [show 4/Real.pi*(Real.pi/4*max (|x i|-Λ) 0)=max (|x i|-Λ) 0 by field_simp [Real.pi_ne_zero]];linarith [le_max_left (|x i|-Λ) 0]
  have xs:=sum_le_sum (s:=U) (fun i _=>iq i);simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at xs
  have outside:=sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _=>penalty_nonneg (x i))
  have xr:(∑i∈U,|r i|)/((N:ℝ)*u)≤Λ*markMass U+(4/Real.pi)*exteriorLoss w:=by
    have eq:(∑i∈U,|r i|)/u=∑i∈U,|x i|:=by rw [Finset.sum_div];apply sum_congr rfl;intro i _;unfold x radialX;rwa [abs_div,abs_of_pos up]
    have cmp:∑i∈U,|x i|≤(U.card:ℝ)*Λ+(4/Real.pi)*∑i,penalty (x i):=by linarith only [xs,mul_le_mul_of_nonneg_left outside (show 0≤4/Real.pi by positivity)]
    have h:=div_le_div_of_nonneg_right cmp (Nat.cast_nonneg (α:=ℝ) N);rw [←eq] at h
    unfold markMass exteriorLoss;change _≤Λ*((U.card:ℝ)/N)+(4/Real.pi)*((∑i,penalty (x i))/N)
    apply le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
  have row:=sum_le_sum (s:=U) (fun i _=>force_row_total S i)
  simp only [sum_add_distrib,←mul_sum] at row
  have eb:(∑i∈U,∑j,exp (-|r i-r j|))=∑i,∑j,if i∈U then exp (-|r i-r j|) else 0:=by
    have t(i:Fin N):(∑j,if i∈U then exp (-|r i-r j|) else 0)=if i∈U then ∑j,exp (-|r i-r j|) else 0:=by by_cases h:i∈U <;>simp [h]
    simp_rw [t];rw [←sum_filter];simp
  have H:=div_le_div_of_nonneg_right row (show 0≤(N:ℝ)*u by positivity)
  rw [add_div,mul_div_assoc] at H
  change markForce U w≤(∑i∈U,|r i|)/((N:ℝ)*u)+4*wallSlope*((∑i∈U,∑j,exp (-|r i-r j|))/((N:ℝ)*u)) at H
  rw [eb] at H;exact H.trans (add_le_add xr le_rfl)
theorem sparse_force_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Finset (Fin N))(van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>markForce (U N) (w N)) atTop (𝓝 0):=by
  apply squeeze_zero' (.of_forall fun N=>div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>abs_nonneg _) (by positivity)) ((eventually_gt_atTop (0:ℕ)).mono (fun N np=>mark_force_bound (S N) np (U N))) _
  simpa using ((van.const_mul Λ).add ((actual_exterior_loss_limit w S).const_mul (4/Real.pi))).add ((sparse_exp_limit w S U van).const_mul (4*wallSlope))
#print axioms force_row_total
#print axioms sparse_force_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

