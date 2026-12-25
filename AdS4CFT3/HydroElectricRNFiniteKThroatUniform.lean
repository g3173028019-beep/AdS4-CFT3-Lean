import AdS4CFT3.HydroElectricRNFiniteKThroatComparison
import Mathlib.Topology.UniformSpace.HeineCantor
/-!
# Uniform convergence of the actual near-extreme RN ingoing field

The physical EF mode with horizon amplitude one converges, after
scaling R=(1−u)/ε and s_RN=εs, to the actual regular hypergeometric
AdS₂ amplitude. This holds on any fixed compact throat slab,
including the future horizon; the derivative convergence holds
with the natural R weight. The signed master root may depend on
ε continuously. No UV normalization or large-R matching is supplied.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def epsCap (κ T:ℝ):ℝ:=min 1 (min (3/κ) (1/T))

lemma cap_pos {κ T:ℝ} (H:0<κ) (B:0<T):0<epsCap κ T:=by
  unfold epsCap;positivity

lemma cap_bounds {ε κ T:ℝ} (H:0<κ) (B:0<T) (E:ε≤epsCap κ T):
    ε*κ≤3 ∧ ε*T≤1:=by
  unfold epsCap at E
  exact ⟨(le_div_iff₀ H).mp (E.trans ((min_le_right _ _).trans (min_le_left _ _))),
    (le_div_iff₀ B).mp (E.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

def rect (κ T:ℝ):Set (ℝ×ℝ):=Icc 0 (epsCap κ T) ×ˢ Icc 0 T

lemma rect_compact (κ T:ℝ):IsCompact (rect κ T):=isCompact_Icc.prod isCompact_Icc

lemma uniform_G {κ T:ℝ} (H:0<κ) (B:0<T) {e:ℝ×ℝ} (E:e∈rect κ T):
    κ/3≤scaledG e.1 κ e.2:=by
  rcases E with ⟨E,R⟩
  rcases E.1.eq_or_lt with Z|P
  · rw [←Z]
    unfold scaledG
    simp only [zero_mul,sub_zero,zero_pow (by norm_num:2≠0)]
    nlinarith [R.1]
  · have M:=cap_bounds H B E.2
    exact scaled_positive P H M.1 R.1 ((mul_le_mul_of_nonneg_left R.2 P.le).trans M.2)

lemma compact_coefficients {κ T K:ℝ} (H:0<κ) (B:0<T) {c:ℝ→ℝ} (CC:Continuous c):
    ∃b p l:ℝ,0≤b ∧ 0≤p ∧ 0≤l ∧ ∀e∈rect κ T,
      |1+V (nearCharge e.1 κ) K (c e.1) (nearRadius e.1 e.2)/scaledG e.1 κ e.2|≤b ∧
      |scaledGp e.1 κ e.2/scaledG e.1 κ e.2|≤p ∧ |1/scaledG e.1 κ e.2|≤l:=by
  let G:=fun e:ℝ×ℝ=>scaledG e.1 κ e.2
  let P:=fun e:ℝ×ℝ=>scaledGp e.1 κ e.2
  let W:=fun e:ℝ×ℝ=>V (nearCharge e.1 κ) K (c e.1) (nearRadius e.1 e.2)
  have GC:Continuous G:=by unfold G scaledG;fun_prop
  have PC:Continuous P:=by unfold P scaledGp;fun_prop
  have WC:Continuous W:=by unfold W V nearCharge nearRadius;fun_prop
  have GN:∀e∈rect κ T,G e≠0:=fun e E=>((div_pos H (by norm_num)).trans_le (uniform_G H B E)).ne'
  have bC : ContinuousOn (fun e:ℝ×ℝ=>|1+W e/G e|) (rect κ T):=
    (continuousOn_const.add (WC.continuousOn.div GC.continuousOn GN)).abs
  have pC : ContinuousOn (fun e:ℝ×ℝ=>|P e/G e|) (rect κ T):=
    (PC.continuousOn.div GC.continuousOn GN).abs
  have lC : ContinuousOn (fun e:ℝ×ℝ=>|1/G e|) (rect κ T):=
    (continuousOn_const.div GC.continuousOn GN).abs
  obtain ⟨b,hb⟩:=(rect_compact κ T).bddAbove_image bC
  obtain ⟨p,hp⟩:=(rect_compact κ T).bddAbove_image pC
  obtain ⟨l,hl⟩:=(rect_compact κ T).bddAbove_image lC
  refine ⟨max 0 b,max 0 p,max 0 l,le_max_left _ _,le_max_left _ _,le_max_left _ _,?_⟩
  intro e E
  exact ⟨(hb ⟨e,E,rfl⟩).trans (le_max_right _ _),(hp ⟨e,E,rfl⟩).trans (le_max_right _ _),
    (hl ⟨e,E,rfl⟩).trans (le_max_right _ _)⟩

lemma residual_continuous {κ T K d:ℝ} {s:ℂ} {c:ℝ→ℝ} (H:0<κ) (S:0≤s.re)
    (CC:Continuous c):
    ContinuousOn (fun e:ℝ×ℝ=>residual e.1 κ K (c e.1) d s e.2) (rect κ T):=by
  have Y:=ref_smooth H d S T
  have map:MapsTo (fun e:ℝ×ℝ=>e.2) (rect κ T) (Icc 0 T):=fun e E=>E.2
  have F:Continuous (fun e:ℝ×ℝ=>throatMetric e.1 κ e.2):=by unfold throatMetric;fun_prop
  have P:Continuous (fun e:ℝ×ℝ=>throatPrime e.1 κ e.2):=by unfold throatPrime;fun_prop
  have Vc:Continuous (fun e:ℝ×ℝ=>V (nearCharge e.1 κ) K (c e.1) (nearRadius e.1 e.2)):=by
    unfold V nearCharge nearRadius;fun_prop
  unfold residual
  exact ((F.ofReal.continuousOn.mul (Y.2.2.comp continuous_snd.continuousOn map)).add
    ((P.ofReal.continuousOn.add continuousOn_const).mul (Y.2.1.comp continuous_snd.continuousOn map))).sub
    (Vc.ofReal.continuousOn.mul (Y.1.comp continuous_snd.continuousOn map))

lemma residual_uniform_small {κ T K d:ℝ} {s:ℂ} {c:ℝ→ℝ}
    (H:0<κ) (B:0<T) (S:0≤s.re) (CC:Continuous c)
    (mass:V 3 K (c 0) 1=6*localMass d) {M:ℝ} (M0:0<M):
    ∃δ>0,∀ε,0<ε→ε<δ→ε≤epsCap κ T→∀R∈Icc 0 T,
      normSq (residual ε κ K (c ε) d s R)≤M^2:=by
  have U:UniformContinuousOn (fun e:ℝ×ℝ=>residual e.1 κ K (c e.1) d s e.2) (rect κ T):=
    (rect_compact κ T).uniformContinuousOn_of_continuous (residual_continuous H S CC)
  obtain ⟨δ,δ0,D⟩:=Metric.uniformContinuousOn_iff.mp U M M0
  refine ⟨δ,δ0,?_⟩
  intro ε E L C R X
  have p:(ε,R)∈rect κ T:=⟨⟨E.le,C⟩,X⟩
  have q:((0:ℝ),R)∈rect κ T:=⟨⟨le_rfl,(cap_pos H B).le⟩,X⟩
  have e:dist (ε,R) (0,R)<δ:=by simpa [dist_prod_same_right,Real.dist_eq,abs_of_pos E] using L
  have h:=D (ε,R) p (0,R) q e
  change dist (residual ε κ K (c ε) d s R) (residual 0 κ K (c 0) d s R)<M at h
  rw [residual_at_zero H X.1 S mass,dist_zero_right] at h
  rw [←Complex.sq_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) h.le 2

/-- Actual convergence in weighted norm on every finite throat slab.
The quantification over ε includes its positivity and physical
charge range; no asymptotic endpoint value is taken by formal fiat. -/
theorem actual_inner_limit {κ T K d:ℝ} {s:ℂ} {c:ℝ→ℝ}
    (H:0<κ) (B:0<T) (S:0≤s.re) (CC:Continuous c)
    (mass:V 3 K (c 0) 1=6*localMass d) {η:ℝ} (η0:0<η):
    ∃δ>0,∀ε (E:0<ε),ε<δ→∀(A:ε*κ≤3),∀R∈Icc 0 T,
      energy R (scaledY ε κ K (c ε) s E H A S R-refY κ d s R)
        (scaledD ε κ K (c ε) s E H A S R-refD κ d s R)<η:=by
  obtain ⟨b,p,l,b0,p0,l0,bounds⟩:=compact_coefficients (K:=K) H B CC
  let C:=2*b^2+2*p+1
  have C0:0<C:=by dsimp [C];positivity
  let L:ℝ:=(Real.exp (C*T)-1)*(2*l^2)/C
  have L0:0≤L:=by
    dsimp [L];positivity [Real.one_le_exp (mul_nonneg C0.le B.le)]
  let M:ℝ:=min 1 (η/(L+1))
  have M0:0<M:=by dsimp [M];positivity
  have M1:M≤1:=min_le_left _ _
  have small:M≤η/(L+1):=min_le_right _ _
  have mm:M^2≤M:=by nlinarith [mul_nonneg M0.le (sub_nonneg.mpr M1)]
  have ml:M*(L+1)≤η:=(le_div_iff₀ (by positivity)).mp small
  have Lm:L*M^2<η:=by
    have Q:=mul_le_mul_of_nonneg_left mm L0
    nlinarith only [Q,ml,M0]
  obtain ⟨δ,δ0,rem⟩:=residual_uniform_small H B S CC mass M0
  refine ⟨min δ (epsCap κ T),lt_min δ0 (cap_pos H B),?_⟩
  intro ε E εD A R X
  have ecap:=le_of_lt (lt_of_lt_of_le εD (min_le_right _ _))
  have ef:=cap_bounds H B ecap
  have rem':∀r∈Ioo 0 T,normSq (residual ε κ K (c ε) d s r)≤M^2:=
    fun r rH=>rem ε E (εD.trans_le (min_le_left _ _)) ecap r ⟨rH.1.le,rH.2.le⟩
  have B':∀r∈Ioo 0 T,
      |1+V (nearCharge ε κ) K (c ε) (nearRadius ε r)/scaledG ε κ r|≤b ∧
      |scaledGp ε κ r/scaledG ε κ r|≤p ∧ |1/scaledG ε κ r|≤l:=
    fun r rH=>bounds (ε,r) ⟨⟨E.le,ecap⟩,⟨rH.1.le,rH.2.le⟩⟩
  have Z:=scaled_error_bound E H A S ef.2 B C0 M0.le
    (show 2*b^2+2*p≤C by dsimp [C];linarith) B' rem' X
  apply Z.trans_lt
  have h:Real.exp (C*R)-1≤Real.exp (C*T)-1:=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left X.2 C0.le)) _
  calc (Real.exp (C*R)-1)*(2*l^2*M^2)/C≤
        (Real.exp (C*T)-1)*(2*l^2*M^2)/C:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) C0.le
    _=L*M^2:=by dsimp [L];ring
    _<η:=Lm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
