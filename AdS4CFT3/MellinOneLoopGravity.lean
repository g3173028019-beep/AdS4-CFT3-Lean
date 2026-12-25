import AdS4CFT3.MellinOneLoopMonodromy
import AdS4CFT3.MellinTwistFourSpectrum
/-! # One-loop holographic highest-log information fixed by tree gravity
The coupling coordinate is g=1/(π² c_T). At twist two the Y11 projection
is fixed exactly spin-by-spin, independently of unknown one-loop local terms.
At twist four the unsquared tree mean implies a lower bound plus a positive
spectral variance, rather than an unjustified equality. -/
namespace AdS4CFT3.MellinOneLoopGravity
open Real Finset MellinAllSpin MellinLongSpectrum MellinOneLoopMonodromy MellinTwistFourOPE
noncomputable section
def highest (j:ℕ):ℝ:=let x:ℝ:=j
  16384*(2*x+3)*(2*x+7)/((N (j+2):ℝ)*(x+1)*(x+2)*(x+3)*(x+4))
theorem fixed (j:ℕ)(hj:Even j):conversion j*(coefficient j)^2/4=highest j:=by
  rw [show conversion j*(coefficient j)^2/4=(conversion j*coefficient j)*coefficient j/4 by ring,
      match_spectrum j hj,closed j hj]
  unfold highest coefficient;push_cast
  have hn:(N (j+2):ℝ)≠0:=by exact_mod_cast N_ne (j+2)
  field_simp <;>ring
theorem level_positive (n:ℕ){U:ℝ}(hU:0<U):level n (log U:ℂ)=(U:ℂ)^n:=by
  unfold level;rw [Complex.exp_natCast_mul,←Complex.ofReal_exp,exp_log hU]
/-- True monodromy at the physical Euclidean argument U>0. The O(g²)
dimension shift and the O(g),O(g²) OPE corrections b,c,η are arbitrary. -/
theorem twist_two (j:ℕ)(hj:Even j){U:ℝ}(hU:0<U)(b c η:ℂ):
    dd (fun L=>level 1 L*jet (2*(conversion j:ℂ)) b c (coefficient j:ℂ) η L) (log U:ℂ)=
      (U:ℂ)*(4*(π:ℂ)^2*(highest j:ℂ)):=by
  rw [actual,level_positive 1 hU,pow_one,←fixed j hj];push_cast;ring
theorem scalar : highest 0=7168/3:=by norm_num [highest,N,Nat.choose]
theorem variance {I:Type*}[Fintype I](a γ:I→ℝ)(m:ℝ):
    ∑ i,a i*(γ i-m)^2=(∑ i,a i*γ i^2)-2*m*(∑ i,a i*γ i)+m^2*(∑ i,a i):=by
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
def raw₂ (j:ℕ)(second:ℝ):ℝ:=
  ((w j:ℝ)*second+(d j:ℝ)*(long₂ j:ℝ)^2-(e j:ℝ)*(long₂ (j+2):ℝ)^2)/4
/-- At twist four the tree-only part is corrected by exactly a nonnegative
variance times the physical descendant coefficient. This includes both
lower-twist contributions to the *projected* one-loop highest log. -/
theorem twist_four {I:Type*}[Fintype I](j:ℕ)(hj:Even j)(a γ:I→ℝ)(ha:∀i,0≤a i)
    (free:∑ i,a i=(a4 j:ℝ))
    (tree:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*(∑ i,a i*γ i)+
      (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)):
    let m:ℝ:=mean₄ j
    raw₂ j (∑ i,a i*γ i^2)=raw₂ j ((a4 j:ℝ)*m^2)+(w j:ℝ)/4*(∑ i,a i*(γ i-m)^2) ∧
    raw₂ j ((a4 j:ℝ)*m^2)≤raw₂ j (∑ i,a i*γ i^2):=by
  dsimp
  have ht:=MellinTwistFourSpectrum.average j hj a γ free tree
  rw [free] at ht
  have ht':=(div_eq_iff (by exact_mod_cast (MellinTwistFourSpectrum.positive j).2.ne')).mp ht
  have v:=variance a γ (mean₄ j)
  rw [free,ht'] at v
  have eq:raw₂ j (∑ i,a i*γ i^2)=raw₂ j ((a4 j:ℝ)*(mean₄ j:ℝ)^2)+(w j:ℝ)/4*(∑ i,a i*(γ i-(mean₄ j:ℝ))^2):=by
    unfold raw₂;linear_combination -(w j:ℝ)/4*v
  refine ⟨eq,?_⟩;rw [eq];apply le_add_of_nonneg_right
  have hw:(0:ℝ)<w j:=by exact_mod_cast (MellinTwistFourSpectrum.positive j).1
  exact mul_nonneg (by positivity) (sum_nonneg (fun i _=>mul_nonneg (ha i) (sq_nonneg _)))
#print axioms twist_two
#print axioms twist_four
end
end AdS4CFT3.MellinOneLoopGravity
