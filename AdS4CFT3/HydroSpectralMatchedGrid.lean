import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Uniform matching of monotone frequency profiles from calibrated rays

The two response curves are decreasing in frequency. If for every level
strictly between zero and the static cap (except possibly one plateau)
there is a moving frequency at which both curves approach that level,
their maximum possible mismatch vanishes. No derivative, equicontinuity,
or convergence of the frequency sequence itself is required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
open Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.MatchedGrid

theorem between_away {a b : ℝ} (h : a<b) (p : ℝ) : ∃t:ℝ,a<t ∧ t<b ∧ t≠p := by
  obtain ⟨s,as',sb⟩:=exists_between h
  by_cases e:s=p
  · obtain ⟨t,at',ts⟩:=exists_between as'
    exact ⟨t,at',ts.trans sb,e ▸ ts.ne⟩
  · exact ⟨s,as',sb,e⟩

/-- Simultaneous decreasing order rules out a sign reversal in the
difference from an independent sample at one and the same frequency. -/
theorem consistent_order {F G : ℝ → ℝ} (fa : AntitoneOn F (Ici 0)) (ga : AntitoneOn G (Ici 0))
    {x y : ℝ} (xp : 0≤x) (yp : 0≤y) (f : F x<F y) (g : G y<G x) : False := by
  rcases le_total x y with h|h
  · exact (not_le_of_gt f) (fa xp yp h)
  · exact (not_le_of_gt g) (ga yp xp h)

theorem calibrations_match {F G : ℕ → ℝ → ℝ} {A : ℕ → ℝ} {M P : ℝ}
    (fa : ∀n,AntitoneOn (F n) (Ici 0)) (ga : ∀n,AntitoneOn (G n) (Ici 0))
    (fb : ∀n x,0≤x→F n x∈Icc 0 (A n)) (gb : ∀n x,0≤x→G n x∈Icc 0 M)
    (cap : Tendsto A atTop (𝓝 M))
    (level : ∀t:ℝ,0<t→t<M→t≠P→∃y:ℕ → ℝ,(∀n,0≤y n) ∧
      Tendsto (fun n=>F n (y n)) atTop (𝓝 t) ∧ Tendsto (fun n=>G n (y n)) atTop (𝓝 t))
    (x : ℕ → ℝ) (xp : ∀n,0≤x n) : Tendsto (fun n=>F n (x n)-G n (x n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto; intro ns hs
  let d:=fun n:ℕ=>(F (ns n) (x (ns n)),G (ns n) (x (ns n)))
  let K: Set (ℝ×ℝ):=Icc 0 (M+1) ×ˢ Icc 0 M
  have ck:IsCompact K := isCompact_Icc.prod isCompact_Icc
  have ev:∀ᶠ n:ℕ in atTop,d n∈K := by
    filter_upwards [(cap.comp hs).eventually_lt_const (lt_add_one M)] with n h
    have B:=fb (ns n) _ (xp (ns n))
    exact ⟨⟨B.1,B.2.trans h.le⟩,gb (ns n) _ (xp (ns n))⟩
  obtain ⟨b,hb,ms,strict,t⟩:=ck.tendsto_subseq' ev.frequently
  let j:=fun n:ℕ=>ns (ms n)
  have jg:Tendsto j atTop atTop := hs.comp strict.tendsto_atTop
  have l:Tendsto (fun n=>F (j n) (x (j n))) atTop (𝓝 b.1) := (continuous_fst.tendsto b).comp t
  have r:Tendsto (fun n=>G (j n) (x (j n))) atTop (𝓝 b.2) := (continuous_snd.tendsto b).comp t
  have L:b.1∈Icc 0 M :=
    ⟨hb.1.1,le_of_tendsto_of_tendsto' l (cap.comp jg) (fun n=>(fb (j n) _ (xp (j n))).2)⟩
  have R:b.2∈Icc 0 M := hb.2
  have eq:b.1=b.2 := by
    rcases lt_trichotomy b.1 b.2 with lo|e|hi
    · obtain ⟨v,v₁,v₂,off⟩:=between_away lo P
      obtain ⟨y,yp,f,g⟩:=level v (L.1.trans_lt v₁) (v₂.trans_le R.2) off
      have cmp₁:=l.eventually_lt (f.comp jg) v₁
      have cmp₂:=(g.comp jg).eventually_lt r v₂
      obtain ⟨n,e₁,e₂⟩:=(cmp₁.and cmp₂).exists
      exact False.elim (consistent_order (fa (j n)) (ga (j n)) (xp _) (yp _) e₁ e₂)
    · exact e
    · obtain ⟨v,v₁,v₂,off⟩:=between_away hi P
      obtain ⟨y,yp,f,g⟩:=level v (R.1.trans_lt v₁) (v₂.trans_le L.2) off
      have cmp₁:=r.eventually_lt (g.comp jg) v₁
      have cmp₂:=(f.comp jg).eventually_lt l v₂
      obtain ⟨n,e₁,e₂⟩:=(cmp₁.and cmp₂).exists
      exact False.elim (consistent_order (ga (j n)) (fa (j n)) (xp _) (yp _) e₁ e₂)
  exact ⟨ms,by simpa only [eq,sub_self] using l.sub r⟩

end AdS4CFT3.Planar.Hydro.Spectral.MatchedGrid
