import AdS4CFT3.TwistedFlavorVectorDiskControl
import AdS4CFT3.TwistedFlavorHandleWindowBound
/-!
# Global cost of the genuine finite-rank Weyl regulator

A quasipolynomial separation is enough for a quadratic logarithmic
bound on each exponentially localized disk log. The multiplier is
common to all colors and multiplies the *actual* pair cloud rather than
N². Constants depend only on the fixed chemical potentials and level.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.RadialPinning

def logProfile (n:ℕ) : ℝ := (1+Real.log (n:ℝ))^2

def chargeScale (W L A:ℝ) (n:ℕ) : ℝ := W*excludedScale n L A/((n:ℝ)+1)

theorem logProfile_one {n:ℕ} (hn:0<n) : 1≤logProfile n := by
  have m : 1≤(n:ℝ) := by exact_mod_cast hn
  unfold logProfile
  nlinarith only [Real.log_nonneg m,sq_nonneg (Real.log (n:ℝ))]

theorem charge_scale_pos {W L A:ℝ} (wp:0<W) (lp:0<L) (ap:0<A) {n:ℕ} (hn:0<n) :
    0<chargeScale W L A n := by
  have np:0<(n:ℝ):=by exact_mod_cast hn
  unfold chargeScale excludedScale;positivity

theorem log_regulator {W L A:ℝ} (wp:0<W) (lp:0<L) (a1:1≤A) :
    ∃ C:ℝ,0<C ∧ ∀ {n:ℕ},0<n → diskUpper (chargeScale W L A n)≤C*logProfile n := by
  let γ:=Real.log gain
  let T:=2*Real.log 2-Real.log chordConstant-Real.log W-Real.log L
  let H:=(2+γ⁻¹)*(1+Real.log A)
  let K:=|T|+1+H
  have gp:0<γ:=Real.log_pos gain_gt_one
  have aa:=Real.log_nonneg a1
  have hpos:0<H:=by unfold H;positivity
  have kpos:0<K:=by unfold K;positivity
  refine ⟨farConstant+4*Real.exp 1*K,add_pos farConstant_pos (by positivity),?_⟩
  intro n hn
  let x:=Real.log (n:ℝ)
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have np:=zero_lt_one.trans_le n1
  have ap:=zero_lt_one.trans_le a1
  have xp:0≤x:=Real.log_nonneg n1
  have P:=logProfile_one hn
  have W0:=charge_scale_pos wp lp ap hn
  have d0:0<(A*(n:ℝ))^rounds n:=pow_pos (mul_pos ap np) _
  have npos:0<(n:ℝ)+1:=by positivity
  have lnum:Real.log ((n:ℝ)+1)≤Real.log 2+x := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) np.ne']
    exact Real.log_le_log npos (by linarith)
  have loge:Real.log (chordConstant*chargeScale W L A n)=
      Real.log chordConstant+Real.log W+Real.log L-(rounds n:ℝ)*(Real.log A+x)-Real.log ((n:ℝ)+1) := by
    rw [Real.log_mul chordConstant_pos.ne' W0.ne',chargeScale,excludedScale,
      Real.log_div (mul_pos wp (div_pos lp d0)).ne' npos.ne',
      Real.log_mul wp.ne' (div_pos lp d0).ne',Real.log_div lp.ne' d0.ne',
      Real.log_pow,Real.log_mul ap.ne' np.ne']
    dsimp only [x];ring
  have cap:(rounds n:ℝ)≤(2+γ⁻¹)*(1+x) := by
    have e:=round_cap hn
    change _≤x/γ+2 at e
    rw [div_eq_mul_inv] at e
    nlinarith only [e,xp,inv_nonneg.mpr gp.le]
  have add:Real.log A+x≤(1+Real.log A)*(1+x) := by
    nlinarith only [mul_nonneg aa xp]
  have pr:=mul_le_mul cap add (add_nonneg aa xp) (show 0≤(2+γ⁻¹)*(1+x) by positivity)
  have prod:(rounds n:ℝ)*(Real.log A+x)≤H*logProfile n := by
    apply pr.trans_eq;unfold H logProfile x;ring
  have xp2:x≤logProfile n := by unfold logProfile;change x≤(1+x)^2;nlinarith [sq_nonneg x]
  have tt:T≤|T| *logProfile n := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) P)
  have budget:Real.log 2-Real.log (chordConstant*chargeScale W L A n)≤K*logProfile n := by
    rw [loge];unfold K
    dsimp only [T] at tt
    linarith only [tt,prod,lnum,xp2]
  have X:=max_le (mul_nonneg kpos.le (zero_le_one.trans P)) budget
  have m:=mul_le_mul_of_nonneg_left X (show 0≤4*Real.exp 1 by positivity)
  have f:=le_mul_of_one_le_right farConstant_pos.le P
  unfold diskUpper;linarith only [m,f]

theorem finite_cloud_upper {N k:ℕ} {p:Region} {η μ:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) (mp:0<μ)
    (spacing:∀ i j,i≠j→μ≤colorDistance w i j) :
    diskPairSum p w≤diskUpper μ*pairCloud (rpart w) := by
  let f:=fun (i j:Fin N)=>Real.exp (-|rpart w j-rpart w i|)
  have up:0≤diskUpper μ := add_nonneg farConstant_pos.le
    (mul_nonneg (by positivity) (le_max_left ..))
  have E:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ.erase i)
    (fun j hj=>pressure_upper_from_spacing hk S mp (ne_of_mem_erase hj).symm (spacing i j (ne_of_mem_erase hj).symm)))
  change diskPairSum p w≤ ∑ i,∑ j∈univ.erase i,diskUpper μ*f i j at E
  apply E.trans
  rw [pairCloud,mul_sum]
  apply sum_le_sum;intro i _
  rw [mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>mul_nonneg up (Real.exp_pos _).le)

#print axioms log_regulator
#print axioms finite_cloud_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
