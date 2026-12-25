import AdS4CFT3.HydroElectricRNFiniteKActualIRLink
/-!
# Positivity of the true generic RN throat ingoing field at real Laplace parameter

With δ≥1 in the actual two axial IR branches and μ≥0 real,
the Gauss coefficients are strictly positive. Their actual
absolutely convergent radial sum is real and positive. Thus the
physical unit-horizon near-extreme AdS₂ wave has no node anywhere
in the open throat, without assuming a sign of an unnormalized
UV-to-IR matching coefficient.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom

def realFac (d μ:ℝ) (n:ℕ):ℝ:=(d+(n:ℝ))*(d+μ+(n:ℝ))/((1+(n:ℝ))*(1+μ+(n:ℝ)))
def realCoeff (d μ:ℝ):ℕ→ℝ
  | 0=>1
  | n+1=>realFac d μ n*realCoeff d μ n
def realSeries (d μ x:ℝ):ℝ:=∑'n,realCoeff d μ n*x^n

lemma factored_real_coeff (d μ:ℝ) (n:ℕ):
    coeff d (μ:ℂ) n=(realCoeff d μ n:ℂ):=by
  induction n with
  | zero=>simp [coeff,realCoeff]
  | succ n ih=>
    rw [coeff,realCoeff,ih]
    unfold fac realFac
    push_cast;ring

lemma realCoeff_pos {d μ:ℝ} (D:0<d) (M:0≤μ) (n:ℕ):0<realCoeff d μ n:=by
  induction n with
  | zero=>simp [realCoeff]
  | succ n ih=>rw [realCoeff];unfold realFac;positivity

lemma realSeries_summable {d μ x:ℝ} (M:0≤μ) (X:|x|<1):
    Summable (fun n=>realCoeff d μ n*x^n):=by
  have Q:=series_summable d (μ:=(μ:ℂ)) (by simpa using M) 0 X
  have B:=Complex.reCLM.summable Q
  convert B using 1
  funext n
  change realCoeff d μ n*x^n=(coeff d (μ:ℂ) n*(x:ℂ)^n).re
  rw [factored_real_coeff]
  norm_cast

theorem realSeries_cast {d μ x:ℝ} (M:0≤μ) (X:|x|<1):
    series d (μ:ℂ) 0 x=(realSeries d μ x:ℂ):=by
  unfold series realSeries
  have Q:=Complex.ofRealCLM.map_tsum (realSeries_summable (d:=d) M X)
  change (↑(∑' n:ℕ,realCoeff d μ n*x^n):ℂ)=∑'n:ℕ,((realCoeff d μ n*x^n:ℝ):ℂ) at Q
  rw [Q]
  apply tsum_congr
  intro n;change coeff d (μ:ℂ) n*(x:ℂ)^n=_
  rw [factored_real_coeff];push_cast;rfl

theorem realSeries_positive {d μ x:ℝ} (D:0<d) (M:0≤μ) (X:x∈Ico 0 1):
    1≤realSeries d μ x:=by
  have hx:|x|<1:=by simpa [abs_of_nonneg X.1] using X.2
  have Q:Summable (fun n:ℕ=>realCoeff d μ n*x^n):=realSeries_summable M hx
  have T:0≤∑'n:ℕ,realCoeff d μ (n+1)*x^(n+1):=
    tsum_nonneg (fun n=>mul_nonneg (realCoeff_pos D M _).le (pow_nonneg X.1 _))
  unfold realSeries
  rw [Q.tsum_eq_zero_add]
  rw [pow_zero,mul_one,show realCoeff d μ 0=1 from rfl]
  exact le_add_of_nonneg_right T

theorem actual_real_IR_positive {κ R s d:ℝ} (K:0<κ) (H:0<R) (S:0≤s) (D:0<d):
    (radialWave κ d (s:ℂ) R).im=0 ∧ 0<(radialWave κ d (s:ℂ) R).re:=by
  have X:=tipCoord_range K H
  have m:0≤2*s/κ:=by positivity
  have mu:μT κ (s:ℂ)=((2*s/κ:ℝ):ℂ):=by unfold μT;push_cast;rfl
  have t:=realSeries_positive D m ⟨X.1.le,X.2⟩
  have a:amp d ((2*s/κ:ℝ):ℂ) (tipCoord κ R)=
    (Real.exp (((2*s/κ)/2)*Real.log (tipCoord κ R)+d*Real.log (1-tipCoord κ R)):ℂ):=by
    rw [ofReal_exp];unfold amp;push_cast;ring_nf
  unfold radialWave localWave
  rw [mu,a,realSeries_cast m (by simpa [abs_of_pos X.1] using X.2)]
  rw [←ofReal_mul]
  simp only [ofReal_im,ofReal_re,true_and]
  exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le t)

theorem both_RN_IR_positive {κ R s K:ℝ} (hκ:0<κ) (hR:0<R) (hs:0≤s) (hK:0≤K):
    0<(radialWave κ (dimP K) (s:ℂ) R).re ∧
      0<(radialWave κ (dimM K) (s:ℂ) R).re:=by
  have q:=dimensions_real hK
  exact ⟨(actual_real_IR_positive hκ hR hs (by linarith [q.1])).2,
    (actual_real_IR_positive hκ hR hs (by linarith [q.2.1])).2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom
