import AdS4CFT3.ThermalHairShearFiniteFrequency

/-!
# A common AdS transfer estimate for all nearby odd-channel frequencies

For fixed, unrestricted real radial label q the second reduced radial
coefficient splits into a q² piece and z² times a single time-weight
profile. Both are integrable with the r² asymptotics already proved.
Consequently the boundary limit can be taken uniformly on bounded
frequency windows; no smallness of q is invoked.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter MeasureTheory
open scoped Topology

variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

lemma zero_master (R q : ℝ) (z : ℂ) (D S : ℝ→ℝ) : Master R q z D S (fun _=>0) := by
  refine ⟨fun _ _=>differentiableAt_const _,?_⟩
  intro r _
  have e:flux S (fun _=>0)=(fun _=>0):=by funext x; simp [flux,Jost.momentum]
  rw [e,mul_zero]; exact hasDerivAt_const r (0:ℂ)

lemma frequency_split (R q : ℝ) (D S : ℝ→ℝ) (z : ℂ) (r : ℝ) :
    betaUV R q z D S r=betaUV R q 0 D S r+z^2*betaUV R 0 1 D S r := by
  unfold betaUV waveLoad; push_cast; ring

theorem shear_spectral_envelope (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    {Ω : Set ℂ} {Z : ℝ} (B : ∀ z∈Ω,0≤z.re ∧ ‖z‖≤Z) :
    ∃ d : ℝ,∃ cap : ℝ→ℝ,R<d ∧
    (∀ z∈Ω,Jost.Transfer d (alphaUV R S) (betaUV R q z D S) (Y R S (staticShear G q 1 z)) (J R S (staticShear G q 1 z))) ∧
    (∀ x,0≤cap x) ∧ IntegrableOn cap (Ioi d) ∧
    ∀ z∈Ω,∀ x,d<x → Jost.coeffCap (alphaUV R S) (betaUV R q z D S) x≤cap x := by
  obtain ⟨d0,r0,T0⟩:=U.transfer (zero_master R q 0 D S)
  obtain ⟨d1,r1,T1⟩:=U.transfer (zero_master R 0 1 D S)
  obtain ⟨_,top⟩:=height_boundary U.radius U.speed U.positive U.unit
  obtain ⟨b,hb⟩:=eventually_atTop.mp (top.eventually (eventually_gt_atTop 0))
  let d:=max d0 (max d1 b)
  have e0:d0≤d:=le_max_left ..; have e1:d1≤d:=(le_max_left ..).trans (le_max_right ..)
  have eb:b≤d:=(le_max_right ..).trans (le_max_right ..)
  have rd:R<d:=r0.trans_le e0
  let A:=alphaUV R S; let V:=betaUV R q 0 D S; let W:=betaUV R 0 1 D S
  let cap:=fun x=>‖A x‖+(‖V x‖+Z^2*‖W x‖)
  have IA:=T0.intA.mono_set (Ioi_subset_Ioi e0)
  have IV:=T0.intB.mono_set (Ioi_subset_Ioi e0)
  have IW:=T1.intB.mono_set (Ioi_subset_Ioi e1)
  have Q (z : ℂ) (hz : z∈Ω) : Jost.Transfer d A (betaUV R q z D S) (Y R S (staticShear G q 1 z)) (J R S (staticShear G q 1 z)):=by
    have H:=incoming_master G q 1 (B z hz).1
    have n (x : ℝ) (e : d<x) : height R S x≠0:=(show 0<height R S x from hb x (eb.trans e.le)).ne'
    have sp:betaUV R q z D S=(fun r=>V r+z^2*W r):=funext (frequency_split R q D S z)
    refine ⟨fun x e=>H.Y_jet U (rd.trans e) (n x e),fun x e=>H.J_jet U (rd.trans e) (n x e),
      T0.coeffA.mono (Ioi_subset_Ioi e0),?_,IA,?_⟩
    · rw [sp]; exact (T0.coeffB.mono (Ioi_subset_Ioi e0)).add ((T1.coeffB.mono (Ioi_subset_Ioi e1)).const_mul _)
    · rw [sp]; exact IV.add (IW.const_mul _)
  refine ⟨d,cap,rd,Q,fun x=>add_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))),
    IA.norm.add (IV.norm.add (IW.norm.const_mul (Z^2))),?_⟩
  intro z hz x _
  change ‖A x‖+‖betaUV R q z D S x‖≤‖A x‖+(‖V x‖+Z^2*‖W x‖)
  apply add_le_add_right
  rw [frequency_split]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (B z hz).2 2) (norm_nonneg _)) _

#print axioms shear_spectral_envelope
end AdS4CFT3.Scalar.Thermal.Shear
