import AdS4CFT3.TwistedFlavorTwoColorMarks
/-! # The microscopic pair voltage may be frozen on every finite annulus
This is strong enough for both log-disk channels at once: no factorization
of finite Bethe marks, regular radial lattice, or removal of the saturated
macroscopic tails is assumed.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem physical_chart_distance {N:ℕ} (w:Point N) (i j:Fin N) :
    |position w j-position w i|=diskDist w i j/sqrt N := by
  unfold position diskDist;rw [←sub_div,neg_sub_neg,abs_div,abs_of_nonneg (sqrt_nonneg _)]

theorem frozen_band_transfer {k:ℕ} (hk:0<k) {p:Region} {η u v:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (up:0<u) (uv:u≤v)
    (w:∀N,Point N) (S:∀N,State p (levelTime k hk) η (w N))
    {F:(ℝ×ℝ)×ℝ→ℝ} (fc:ContinuousOn F (windowBox (sortedD p η) u v)) :
    Tendsto (fun N=>markedBand η u v (w N) F-frozenBand (sortedD p η) k u v (w N) F)
      atTop (𝓝 0) := by
  let D:=sortedD p η;let W:=chartRadius D k;let K:=windowBox D u v
  let C:=1+|squaredProfile D k*probeMoment (v+1)|
  have endp:0<v+1:=by linarith
  have cp:0<C:=by dsimp [C];positivity
  have H:=sorted_pos h;have ord:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have compact:IsCompact K:=window_compact D u v
  obtain ⟨B,bd⟩:=compact.bddAbove_image fc.abs
  let B':=2*(|B|+1)
  have bp:0<B':=by dsimp [B'];positivity
  have globe(z z':(ℝ×ℝ)×ℝ)(hz:z∈K)(hz':z'∈K):|F z-F z'|≤B':=by
    have b:=bd (mem_image_of_mem _ hz);have b':=bd (mem_image_of_mem _ hz')
    have a:=abs_sub (F z) (F z');dsimp [B'];linarith only [a,b,b',le_abs_self B]
  have gram:=genuine_quadratic_pair_law hk ha hb h endp w S
  have gcap:=gram.eventually_lt_const (show squaredProfile D k*probeMoment (v+1)<C by dsimp [C];linarith only [le_abs_self (squaredProfile D k*probeMoment (v+1))])
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let e:=ε/(4*C)
  have em:0<e:=div_pos ep (by positivity)
  obtain ⟨γ,gp,uniform⟩:=Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous fc) e em
  have gh:0<γ/3:=by linarith
  have pc:=voltage_cont H ord (k:=k)
  obtain ⟨a,ap,fine⟩:=Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (-W) W) pc.continuousOn) (γ/3) gh
  have sn:Tendsto (fun N:ℕ=>sqrt (N:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have shrink:Tendsto (fun N:ℕ=>v/sqrt N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop sn
  have rare:=true_angular_pair_outliers hk ha hb h endp gh w S
  have thin:Tendsto (fun N=>2*B'*thinGram (w N) (v+1) (gaugeBad D k η (γ/3) (w N))) atTop (𝓝 0):=by
    simpa using rare.const_mul (2*B')
  filter_upwards [eventually_gt_atTop (0:ℕ),gcap,shrink.eventually_lt_const ap,thin.eventually_lt_const (half_pos ep)] with N hn gN sizeN thinN
  let bad:=gaugeBad D k η (γ/3) (w N)
  let x:=position (w N);let m:=voltage η (w N);let z:=phaseLevel D k
  let s:=diskDist (w N)
  have gm(i j:Fin N)(active:u<s i j)(hi:s i j≤v):((m i,m j),s i j)∈K :=
    ⟨⟨voltage_inside (S N) i,voltage_inside (S N) j⟩,active.le,hi⟩
  have pm(i j:Fin N)(active:u<s i j)(hi:s i j≤v):((z (x i),z (x i)),s i j)∈K :=
    ⟨⟨(level_point H kp _).angle,(level_point H kp _).angle⟩,active.le,hi⟩
  have good(i j:Fin N)(gi:i∉bad)(gj:j∉bad)(lo:u<s i j)(hi:s i j≤v):
      |F ((m i,m j),s i j)-F ((z (x i),z (x i)),s i j)|≤e := by
    have I:=good_mark gi;have J:=good_mark gj
    have close:dist (x j) (x i)<a:=by
      rw [Real.dist_eq,physical_chart_distance]
      exact (div_le_div_of_nonneg_right hi (sqrt_nonneg _)).trans_lt sizeN
    have mid:=fine (x j) J.1 (x i) I.1 close
    rw [Real.dist_eq] at mid
    have ex:|m j-z (x i)|<γ:=by
      apply (abs_sub_le (m j) (z (x j)) _).trans_lt
      have ej:=J.2;change |m j-z (x j)|<γ/3 at ej
      change |z (x j)-z (x i)|<γ/3 at mid;linarith only [ej,mid,gp]
    have ey:|m i-z (x i)|<γ:=by have ei:=I.2;change |m i-z (x i)|<γ/3 at ei;linarith
    have ds:dist ((m i,m j),s i j) ((z (x i),z (x i)),s i j)<γ:=by
      simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_lt_iff];exact ⟨⟨ey,ex⟩,gp⟩
    exact (by simpa only [Real.dist_eq] using (uniform _ (gm i j lo hi) _ (pm i j lo hi) ds).le)
  have b:=frozen_mark_error_bound hk hn up uv (S N) F bad bp.le em.le
    (fun i j lo hi=>globe _ _ (gm i j lo hi) (pm i j lo hi)) good
  rw [Real.dist_eq,sub_zero]
  have first:=mul_le_mul_of_nonneg_left gN.le (show 0≤2*e by positivity)
  have eh:2*e*C=ε/2:=by dsimp [e];field_simp [cp.ne'];ring
  linarith only [b,thinN,first,eh]
#print axioms frozen_band_transfer
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
