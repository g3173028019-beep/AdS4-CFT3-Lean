import AdS4CFT3.RenyiRNDisplacement
/-! # A concrete nonperturbative charged domain, not an implicit horizon predicate
Every q>0 and |η|≤1/2 lies on the smooth outer part needed for the theorem.
At every q>1 this range realizes both sides of the charged displacement
crossing, with a nonzero regular gravitational mode on each side. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.RN
open General Real Filter Set
open scoped Topology
lemma safe {q η:ℝ}(hq:0<q)(a:η^2≤1/4):
    0<Chemical.disc q η ∧ 1/2<Chemical.R q η ∧ 0≤1+(Chemical.R q η)^2-η^2:=by
  have g:0<1-η^2:=by linarith
  have d:0<Chemical.disc q η:=by unfold Chemical.disc;positivity
  have comp:(3*q/2)^2<Chemical.disc q η:=by unfold Chemical.disc;nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr a)]
  have w:3*q/2<sqrt (Chemical.disc q η):=by
    by_contra! u;have v:=sq_le_sq₀ (sqrt_nonneg (Chemical.disc q η)) (show 0≤3*q/2 by positivity)
    have r:=v.mpr u;rw [sq_sqrt d.le] at r;linarith
  refine ⟨d,?_,by nlinarith [sq_nonneg (Chemical.R q η)]⟩
  unfold Chemical.R;apply (lt_div_iff₀ (by positivity)).mpr;linarith
theorem no_auxiliary_geometry {q η L G:ℝ}(hq:0<q)(a:η^2≤1/4)(hL:L≠0)(hG:0<G):
    ∃y:ℝ→ℝ,Dirichlet (Chemical.R q η) (Chemical.M q η) (Chemical.Q q η) y ∧
      ∃!β:ℝ,UVcoefficient y β ∧ Comparison q L G (Chemical.M q η) β (threshold q η):=by
  obtain ⟨d,h,z⟩:=safe hq a
  exact ⟨_,physical (chemBolt hq d.le h z),physical_crossing hq d.le h z hL hG⟩
theorem two_sides {q L G:ℝ}(hq:1<q)(hL:L≠0)(hG:0<G):
    (∃y:ℝ→ℝ,∃β:ℝ,Dirichlet (Chemical.R q 0) (Chemical.M q 0) (Chemical.Q q 0) y ∧ UVcoefficient y β ∧
      12*Twist.weight q L G (Chemical.M q 0)/π<FGgeneral q L G (Chemical.M q 0) β) ∧
    (∃y:ℝ→ℝ,∃β:ℝ,Dirichlet (Chemical.R q (1/2)) (Chemical.M q (1/2)) (Chemical.Q q (1/2)) y ∧ UVcoefficient y β ∧
      FGgeneral q L G (Chemical.M q (1/2)) β<12*Twist.weight q L G (Chemical.M q (1/2))/π):=by
  have hq0:=zero_lt_one.trans hq
  obtain ⟨y,dy,b,⟨u,c⟩,_⟩:=no_auxiliary_geometry (η:=0) hq0 (by norm_num) hL hG
  obtain ⟨y',dy',β,⟨uv,c'⟩,_⟩:=no_auxiliary_geometry (η:=1/2) hq0 (by norm_num) hL hG
  have branch:Chemical.branch q=(1-q)/(2*q):=by unfold Chemical.branch h;field_simp [hq0.ne'];ring
  have nz:Chemical.branch q≠0:=by rw [branch];exact div_ne_zero (sub_ne_zero.mpr (ne_of_lt hq)) (by positivity)
  have eq:threshold q (1/2)=(1-2*q)/(4*q^2):=by unfold threshold;rw [branch];field_simp [hq0.ne'] <;> ring
  exact ⟨⟨y,b,dy,u,c.2.1.mpr (by simpa [threshold] using sq_pos_of_ne_zero nz)⟩,
    ⟨y',β,dy',uv,c'.2.2.mpr (by rw [eq];exact div_neg_of_neg_of_pos (by linarith) (by positivity))⟩⟩
end AdS4CFT3.Renyi.Shape.RN
