import AdS4CFT3.TwistedFlavorKKT
/-! # Global physical-coordinate BHZ profile
Both tails may collapse. Half-open physical intervals permit exact gluing
without assuming either strict flavor ordering or a nonzero tail length. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Charges Set MeasureTheory
def pull (a b t:ℝ):ℝ:=(t-a)/(b-a)
theorem pull_mem {a b t:ℝ}(l:a≤t)(r:t<b):pull a b t∈Icc 0 1:=by
  unfold pull;have p:0<b-a:=sub_pos.mpr (l.trans_lt r);exact ⟨div_nonneg (sub_nonneg.mpr l) p.le,(div_le_one p).mpr (by linarith)⟩
theorem mix_pull {a b t:ℝ}(l:a≤t)(r:t<b):mix a b (pull a b t)=t:=by
  unfold pull mix;field_simp [(sub_pos.mpr (l.trans_lt r)).ne'];ring
structure Site where
  r:ℝ
  w:ℝ
  v:ℝ
def siteL (D:Charges)(μ u:ℝ):Site:=let c:=leftCell D μ u;⟨c.2.1,c.2.2.1,-D.c⟩
def siteM (D:Charges)(μ u:ℝ):Site:=let c:=midCell D μ u;⟨c.2.1,c.2.2,c.2.2/c.2.1⟩
def siteR (D:Charges)(μ u:ℝ):Site:=let c:=rightCell D μ u;⟨c.2.1,c.2.2.1,D.a⟩
def site (D:Charges)(μ t:ℝ):Site:=
  if t<tA D μ then ⟨0,0,-D.c⟩ else if t<tB D μ then siteL D μ (pull (tA D μ) (tB D μ) t)
  else if t<tC D μ then siteM D μ (pull (tB D μ) (tC D μ) t)
  else if t<tD D μ then siteR D μ (pull (tC D μ) (tD D μ) t) else ⟨0,0,D.a⟩
def rho (D:Charges)(μ t:ℝ):ℝ:=(site D μ t).r
def flow (D:Charges)(μ t:ℝ):ℝ:=(site D μ t).w
def phase (D:Charges)(μ t:ℝ):ℝ:=(site D μ t).v
theorem site_kkt {D:Charges}(H:D.positive){μ:ℝ}(hμ:0<μ)(t:ℝ):KKT D μ t (rho D μ t) (phase D μ t):=by
  unfold rho phase site
  split_ifs with A B C T
  · exact outsideL H A.le
  · let u:=pull (tA D μ) (tB D μ) t
    have p:=pull_mem (le_of_not_gt A) B
    have E:=leftKKT H hμ p
    change KKT D μ (mix (tA D μ) (tB D μ) u) _ _ at E
    rw [show mix (tA D μ) (tB D μ) u=t from mix_pull (le_of_not_gt A) B] at E;exact E
  · let u:=pull (tB D μ) (tC D μ) t
    have E:=midKKT H hμ (pull_mem (le_of_not_gt B) C)
    change KKT D μ (mix (tB D μ) (tC D μ) u) _ _ at E
    rw [show mix (tB D μ) (tC D μ) u=t from mix_pull (le_of_not_gt B) C] at E;exact E
  · let u:=pull (tC D μ) (tD D μ) t
    have E:=rightKKT H hμ (pull_mem (le_of_not_gt C) T)
    change KKT D μ (mix (tC D μ) (tD D μ) u) _ _ at E
    rw [show mix (tC D μ) (tD D μ) u=t from mix_pull (le_of_not_gt C) T] at E;exact E
  · exact outsideR H (le_of_not_gt T)
theorem mid_r_pos {D:Charges}(H:D.positive){μ u:ℝ}(hμ:0<μ)(hu:u∈Icc 0 1):0<(midCell D μ u).2.1:=by
  rcases H with ⟨a,b,c,d⟩;have l:0<L D μ:=by unfold L;positivity
  have rr:0<R D μ:=by unfold R;positivity
  change 0<mix (L D μ) (R D μ) u
  rcases lt_or_ge u 1 with z|z
  · unfold mix;exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr z) l) (mul_nonneg hu.1 rr.le)
  · rw [le_antisymm hu.2 z];simp [mix,rr]
theorem rho_phase {D:Charges}(H:D.positive){μ:ℝ}(hμ:0<μ)(t:ℝ):rho D μ t*phase D μ t=flow D μ t:=by
  unfold rho phase flow site;split_ifs with A B C T
  · simp
  · exact (mul_comm ..).trans (left_bae_data H μ _).1.symm
  · simp only [siteM];field_simp [(mid_r_pos H hμ (pull_mem (le_of_not_gt B) C)).ne']
  · exact (mul_comm ..).trans (right_bae_data H μ _).1.symm
  · simp
def affPiece (a b:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=(Ico a b).indicator (fun t=>f (pull a b t))
theorem affPiece_int {a b:ℝ}(hab:a≤b)(f:ℝ→ℝ):
    (∫t:ℝ,affPiece a b f t)=(b-a)*(∫u in (0:ℝ)..1,f u):=by
  rcases eq_or_lt_of_le hab with rfl|ab
  · simp [affPiece]
  · have z: b-a≠0:=(sub_pos.mpr ab).ne'
    unfold affPiece;rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le ab.le]
    unfold pull
    change (∫x in a..b,(fun y=>f (y/(b-a))) (x-a))=_
    rw [intervalIntegral.integral_comp_sub_right (fun y=>f (y/(b-a))) a,intervalIntegral.integral_comp_div f z]
    simp [z,smul_eq_mul]
theorem affPiece_integrable (a b:ℝ){f:ℝ→ℝ}(hf:Continuous f):Integrable (affPiece a b f):=by
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  have he:Continuous (fun t=>f (pull a b t)):=hf.comp (by unfold pull;fun_prop)
  exact (he.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
#print axioms site_kkt
#print axioms affPiece_int
end AdS4CFT3.Twisted.FlavorCertificate
