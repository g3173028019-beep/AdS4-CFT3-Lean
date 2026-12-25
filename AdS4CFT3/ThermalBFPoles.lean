import AdS4CFT3.ThermalBFUnivalence
import AdS4CFT3.ThermalRobinOnset

/-! Complete saturated-BF mixed retarded pole classification, in terms
of the true ingoing radial log datum. A Gaussian mode criterion, not a
claim of nonlinear endpoint stability. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology
noncomputable section

def bfMixed (k κ μ:ℝ)(w:ℂ):ℂ:=((κ:ℂ)-bfScheme k w μ)⁻¹
theorem bf_pole_order {k μ κ:ℝ}{w:ℂ}(W:0<w.im)(H:bfScheme k w μ=(κ:ℂ)):meromorphicOrderAt (bfMixed k κ μ) w= -1:=by
  let f:ℂ→ℂ:=fun z=>(κ:ℂ)-bfScheme k z μ
  have A:AnalyticAt ℂ f w:=analyticAt_const.sub (bfScheme_analytic k μ W)
  have F:f w=0:=sub_eq_zero.mpr H.symm
  have Q:HasDerivAt f (-(bfVelocity k w)) w:=(bfScheme_jet k μ W).const_sub _
  have V:bfVelocity k w≠0:=by intro P;have J:=bfVelocity_im_pos k W;rw[P,Complex.zero_im] at J;exact lt_irrefl _ J
  have N:deriv f w≠0:=Q.deriv ▸ neg_ne_zero.mpr V
  change meromorphicOrderAt (f⁻¹) w= -1
  rw[meromorphicOrderAt_inv,A.meromorphicOrderAt_eq,A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero F N];rfl
lemma bf_pole_free {k μ κ:ℝ}{w:ℂ}(W:0<w.im)(H:bfScheme k w μ≠(κ:ℂ)):
    AnalyticAt ℂ (bfMixed k κ μ) w:=(analyticAt_const.sub (bfScheme_analytic k μ W)).inv (sub_ne_zero.mpr H.symm)
theorem bf_UHP_mode {k μ κ:ℝ}(M:0<μ):
    (∃!w:ℂ,0<w.im ∧ bfScheme k w μ=(κ:ℂ)) ↔ κ<bfEuclid k 0+Real.log μ:=by
  constructor
  · rintro ⟨w,⟨W,H⟩,_⟩;have F:=bf_real_root_axis W H
    have E:bfScheme k (imaginaryMode w.im) μ=(κ:ℂ):=F ▸ H
    rw[bfScheme,bf_imaginary,←Complex.ofReal_add,Complex.ofReal_inj] at E
    have Q:=bf_time_strict k (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) W.le W;linarith
  · intro H;obtain ⟨g,⟨G,Q⟩,_⟩:=(bf_imaginary_root M).mpr H
    have W:0<(imaginaryMode g).im:=by rwa[imaginary_im]
    exact ⟨imaginaryMode g,⟨W,Q⟩,fun w V=>bf_univalent k μ V.1 W (V.2.trans Q.symm)⟩
/-- For Λ≤1/4 the mixed response is analytic everywhere in the entire
upper half-plane, every k≥0. For Λ>1/4 there is one finite cutoff p:
below it exactly one simple, purely imaginary pole; above or on it
analyticity throughout. No instability on another complex-frequency ray. -/
theorem sharp_bf_thermal_poles {μ κ:ℝ}(M:0<μ):
    (bfScale μ κ≤1/4→∀k≥0,∀w:ℂ,0<w.im→AnalyticAt ℂ (bfMixed k κ μ) w) ∧
    (1/4<bfScale μ κ→∃p:ℝ,0<p ∧ bfEuclid p 0+Real.log μ=κ ∧ ∀k≥0,
      (k<p→∃!w:ℂ,0<w.im ∧ w=imaginaryMode w.im ∧ bfScheme k w μ=(κ:ℂ) ∧ meromorphicOrderAt (bfMixed k κ μ) w= -1) ∧
      (p≤k→∀w:ℂ,0<w.im→AnalyticAt ℂ (bfMixed k κ μ) w)):=by
  have free(k:ℝ)(T:bfEuclid k 0+Real.log μ≤κ)(w:ℂ)(W:0<w.im):AnalyticAt ℂ (bfMixed k κ μ) w:=by
    apply bf_pole_free W;intro H
    have U:∃!v:ℂ,0<v.im ∧ bfScheme k v μ=(κ:ℂ):=⟨w,⟨W,H⟩,fun v V=>bf_univalent k μ V.1 W (V.2.trans H.symm)⟩
    exact (not_lt.mpr T) ((bf_UHP_mode M).mp U)
  constructor
  · intro L k K;have H:=not_lt.mp (mt (bfScale_threshold M).mp (not_lt.mpr L));rw[←bfEuclid_origin] at H
    exact free _ ((add_le_add_left ((bf_space_anti (g:=0) le_rfl) (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) K K) _).trans H)
  · intro H;obtain ⟨p,⟨P,Q⟩,_⟩:=bf_cut_exists M H;refine ⟨p,P,Q,?_⟩;intro k K;constructor
    · intro X;have T:κ<bfEuclid k 0+Real.log μ:=by rw[←Q];exact add_lt_add_left ((bf_space_strict (g:=0) le_rfl) K P.le X) _
      obtain ⟨w,⟨W,F⟩,U⟩:=(bf_UHP_mode M).mpr T
      refine ⟨w,⟨W,bf_real_root_axis W F,F,bf_pole_order W F⟩,?_⟩;rintro v ⟨V,_,G,_⟩;exact U _ ⟨V,G⟩
    · intro X;apply free;rw[←Q];exact add_le_add_left (bf_space_anti (g:=0) le_rfl P.le K X) _
#print axioms sharp_bf_thermal_poles
end
end AdS4CFT3.Scalar.Thermal
