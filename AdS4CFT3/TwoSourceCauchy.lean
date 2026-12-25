import AdS4CFT3.TwoSourceOriginal
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
/-! # Original hyperbolic Vandermonde integrand for two complex shifts
An identity theorem for finite-dimensional holomorphic determinants inside
the pole-free strip. This does not continue *any* thermodynamic limit. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Filter Set Real
open scoped Topology
def vander {n:ℕ} (x:Vec n):ℝ:=pairProd (fun i j=>2*sinh ((x j-x i)/2))
def ratio {n:ℕ} (d:ℂ) (z:DVec n):ℂ:=
  ((vander z.1*vander z.2:ℝ):ℂ)*∏i,∏j,entry d (z.1 i-z.2 j)
lemma ratio_real {n:ℕ} (d:ℝ) (z:DVec n):det (d:ℂ) z=ratio (d:ℂ) z:=by
  have h(σ:Perm n):linked (d:ℂ) σ z=links σ (move d z):=by
    unfold linked links;simp_rw [real_entry]
    apply Finset.prod_congr rfl;intro i _;unfold link move;dsimp;congr 2;ring
  rw [det_sum];simp_rw [h,←hyperRatio_sum]
  rw [moved_ratio];simp [ratio,vander,real_entry]
lemma cosh_nz {z:ℂ} (h:|z.im|<π/2):Complex.cosh z≠0:=by
  have he:(Complex.cosh z).re=cosh z.re*cos z.im:=by
    calc _=(Complex.cosh ((z.re:ℂ)+(z.im:ℂ)*Complex.I)).re:=congrArg (fun t:ℂ=>(Complex.cosh t).re) (Complex.re_add_im z).symm
         _=_:=by rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I];simp [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re]
  have hp:0<(Complex.cosh z).re:=he ▸ mul_pos (cosh_pos _) (cos_pos_of_mem_Ioo (abs_lt.mp h))
  intro hz;rw [hz,Complex.zero_re] at hp;exact hp.false
lemma entry_analytic {d:ℂ} (h:|d.im|<π) (x:ℝ):AnalyticAt ℂ (fun t=>entry t x) d:=by
  have hh:|(((x:ℂ)+d)/2).im|<π/2:=by simp [Complex.div_ofNat_im,abs_div];linarith
  have hz:2*Complex.cosh (((x:ℂ)+d)/2)≠0:=mul_ne_zero (by norm_num) (cosh_nz hh)
  unfold entry boltzC;fun_prop (disch:=assumption)
lemma complex_cauchy {n:ℕ} {d:ℂ} (hd:|d.im|<π) (z:DVec n):det d z=ratio d z:=by
  let S:Set ℂ:={u| |u.im|<π}
  have hc:IsPreconnected S:=by
    have hs:S={u:ℂ | -π<u.im} ∩ {u:ℂ | u.im<π}:=by ext u;change |u.im|<π ↔ -π<u.im ∧ u.im<π;exact abs_lt
    rw [hs];exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hdet:AnalyticOnNhd ℂ (fun t=>det t z) S:=by
    intro t ht;have h(x:ℝ):=entry_analytic ht x
    simp only [det_sum,linked];fun_prop
  have hrat:AnalyticOnNhd ℂ (fun t=>ratio t z) S:=by
    intro t ht;have h(x:ℝ):=entry_analytic ht x
    unfold ratio;fun_prop
  have hf:∃ᶠ r:ℝ in 𝓝[≠] 0,det (r:ℂ) z=ratio (r:ℂ) z:=.of_forall fun r=>ratio_real r z
  have hF:∃ᶠ t:ℂ in 𝓝[≠] 0,det t z=ratio t z:=by
    rw [frequently_iff_seq_forall] at hf ⊢
    obtain ⟨y,hy,hh⟩:=hf
    refine ⟨fun n=>(y n:ℂ),?_,hh⟩
    rw [tendsto_nhdsWithin_iff] at hy ⊢
    refine ⟨?_,?_⟩
    · change Tendsto (Complex.ofReal ∘ y) atTop (𝓝 (Complex.ofReal 0));exact Complex.continuous_ofReal.continuousAt.tendsto.comp hy.1
    · simpa using hy.2
  exact (hdet.eqOn_of_preconnected_of_frequently_eq hrat hc (z₀:=(0:ℂ)) (by simp [S,pi_pos]) hF) hd
/-- The two determinants are the ordinary squared real Vandermonde and two
independently mass-shifted matter products even at coincident eigenvalues. -/
def microscopic (k n:ℕ) (d e:ℂ) (eps:ℝ):ℂ:=
  originalPref n*∫z:DVec n,posW (csLevel k) eps z*(ratio d z*ratio e z)
theorem microscopic_eq {k n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π):
    microscopic k n d e=original k n d e:=by
  funext eps;unfold microscopic original
  simp_rw [complex_cauchy hd,complex_cauchy he]
end AdS4CFT3.MassGas.Mixed
