import AdS4CFT3.ThermalMorseRegularity
import AdS4CFT3.ThermalCuspFull
import Mathlib.Analysis.Calculus.Taylor

/-! Smoothness of pre-existing sheets and the Taylor tangent that will
be subtracted directly from the full physical phase at a new threshold. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

def onsetPhase (s ref:ℝ)(N:ℕ)(δ:ℝ):ℝ:=phaseTrace s (matEdge s N-δ) ref
def onsetBase (s:ℝ)(N:ℕ)(δ:ℝ):ℝ:=lowerSheets s N (matEdge s N-δ)
lemma plWeight_smooth : ContDiff ℝ ∞ plWeight:=by
  unfold plWeight;simp_rw[Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch:=exact fun x=>(Real.cosh_pos _).ne')
lemma indexVol_smooth : ContDiff ℝ ∞ indexVol:=by
  rw[contDiff_infty_iff_deriv];exact ⟨fun x=>(indexVol_d x).differentiableAt,by rw[show deriv indexVol=plWeight from funext (fun p=>(indexVol_d p).deriv)];exact plWeight_smooth⟩
lemma older_open {s:ℝ}(S:0<s)(U:s<1){N:ℕ}{n:ℤ}(H:n∈Finset.Ioo (-(N:ℤ)) (N:ℤ)):
    matEdge s N<matEdge s |(n:ℝ)|:=by
  have T:=Finset.mem_Ioo.mp H
  have Z:|n|<(N:ℤ):=abs_lt.mpr T
  have V:|(n:ℝ)|<(N:ℝ):=by exact_mod_cast Z
  exact (matEdge_anti S U) (show |(n:ℝ)|∈Ici (0:ℝ) from abs_nonneg (n:ℝ)) (show (N:ℝ)∈Ici (0:ℝ) from Nat.cast_nonneg (α:=ℝ) N) V
lemma lowerSheets_smooth {s:ℝ}(S:0<s)(U:s<1)(N:ℕ):ContDiffAt ℝ ∞ (lowerSheets s N) (matEdge s N):=by
  have V:ContDiffAt ℝ ∞ (fun κ=>∑n∈Finset.Ioo (-(N:ℤ)) (N:ℤ),indexVol (sliceCut s |(n:ℝ)| κ)) (matEdge s N):=by
    apply ContDiffAt.sum;intro n M
    exact indexVol_smooth.contDiffAt.comp _ (sliceCut_analytic S U (abs_nonneg _) (older_open S U M)).contDiffAt
  exact V.div_const _
lemma onsetBase_smooth {s:ℝ}(S:0<s)(U:s<1)(N:ℕ):ContDiffAt ℝ ∞ (onsetBase s N) 0:=by
  have H:ContDiffAt ℝ ∞ (lowerSheets s N) (matEdge s N-(0:ℝ)):=by rw[sub_zero];exact lowerSheets_smooth S U N
  exact H.comp (g:=lowerSheets s N) (f:=fun δ=>matEdge s N-δ) 0 (by fun_prop)

/-- A C² Taylor tangent leaves o(δ^(3/2)); only a germ of C² at zero is
required. This will apply to genuinely moving lower-channel cuts. -/
lemma smooth_tangent {f:ℝ→ℝ}(H:ContDiffAt ℝ 2 f 0):
    Tendsto (fun δ:ℝ=>(f δ-f 0-δ*deriv f 0)/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 0):=by
  obtain ⟨a,b,⟨A,B⟩,V⟩:=mem_nhds_iff_exists_Ioo_subset.mp (H.eventually (by decide))
  let c:=b/2;have C:0<c:=half_pos B
  have W:ContDiffOn ℝ 2 f (Icc 0 c):=fun x X=>(V (show x∈Ioo a b from ⟨A.trans_le X.1, X.2.trans_lt (half_lt_self B)⟩)).contDiffWithinAt
  obtain ⟨K,Y⟩:=exists_taylor_mean_remainder_bound (n:=1) W
  have F:derivWithin f (Icc 0 c) 0=deriv f 0:=(H.differentiableAt (by norm_num)).derivWithin (uniqueDiffOn_Icc C 0 (left_mem_Icc.mpr C.le))
  have E(x:ℝ):taylorWithinEval f 1 (Icc 0 c) 0 x=f 0+x*deriv f 0:=by
    rw[show 1=(0:ℕ)+1 from rfl,taylorWithinEval_succ,taylor_within_zero_eval];simp [F,iteratedDerivWithin_one]
  let r:ℝ→ℝ:=fun x=>f x-f 0-x*deriv f 0
  let h:ℝ→ℝ:=fun x=>if x≤c then r x else 0
  have Z:=quadratic_vs_cusp (f:=h) (C:=max K 0) (fun x X=>by
    by_cases L:x≤c
    · rw[show h x=r x from ite_eq_left L];have J:=Y x ⟨X.le,L⟩;rw[E,sub_zero] at J
      change ‖f x-f 0-x*deriv f 0‖≤_;rw[sub_sub]
      exact J.trans (by rw[mul_comm];exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    · rw[show h x=0 from ite_eq_right L,norm_zero];exact mul_nonneg (sq_nonneg _) (le_max_right _ _))
  apply Z.congr';filter_upwards [Ioo_mem_nhdsGT C] with x X
  rw[show h x=r x from ite_eq_left X.2.le]
#print axioms lowerSheets_smooth
end
end AdS4CFT3.Scalar.Thermal
