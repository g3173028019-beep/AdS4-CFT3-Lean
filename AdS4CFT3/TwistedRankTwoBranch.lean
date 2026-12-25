import AdS4CFT3.TwistedRankTwoRadial
/-! # Uniqueness and an exact isolating interval for the positive rank-two branch
This uniqueness is for the reciprocal-conjugate radial branch r≥3 only;
it is not a count of all rank-two Bethe vacua. Interval endpoints below are
exact rational numbers, with signs certified by integer arithmetic. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
open Set
def ratioR (r:ℝ):ℝ:=(A r-B r)/(A r+B r)
theorem ratio_deriv {r:ℝ}(h:3≤r):HasDerivAt ratioR (16*r*(r^4+1)^3/(A r+B r)^2) r:=by
  have a:HasDerivAt A (8*r^7-24*r^3) r:=by
    convert (((hasDerivAt_id' r).pow 8).sub (((hasDerivAt_id' r).pow 4).const_mul 6)).add_const 1 using 1
    · funext y;simp [A] <;>ring
    · norm_num;ring
  have b:HasDerivAt B (24*r^5-8*r) r:=by
    convert ((((hasDerivAt_id' r).pow 6).const_mul 4).sub (((hasDerivAt_id' r).pow 2).const_mul 4)) using 1
    · funext y;simp [B] <;>ring
    · norm_num;ring
  have ⟨pb,pdiff⟩:=positive_ab h
  have d:A r+B r≠0:=by linarith
  apply ((a.sub b).div (a.add b) d).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,A,B];ring
theorem ratio_monotone:StrictMonoOn ratioR (Ici 3):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici 3) (fun r hr=>(ratio_deriv hr).continuousAt.continuousWithinAt)
  intro r hr;have H:3≤r:=interior_subset hr;rw [(ratio_deriv H).deriv]
  have ⟨pb,pdiff⟩:=positive_ab H
  have d:0<A r+B r:=by linarith
  have rpos:0<r:=by linarith
  exact div_pos (by positivity) (sq_pos_of_pos d)
theorem radial_unique {r s:ℝ}(hr:3≤r)(hs:3≤s)(fr:eqn r=0)(fs:eqn s=0):r=s:=by
  have rr (a:ℝ)(ha:3≤a):0<ratioR a:=by unfold ratioR;have ⟨pb,pd⟩:=positive_ab ha;exact div_pos pd (by linarith)
  have rising {a b:ℝ}(ha:3≤a)(hb:3≤b)(hlt:a<b):a*(ratioR a)^2<b*(ratioR b)^2:=by
    apply mul_lt_mul_of_pos_of_nonneg' hlt (sq_le_sq' (by linarith [rr a ha,rr b hb]) (ratio_monotone ha hb hlt).le) (sq_pos_of_pos (rr a ha)) (by linarith)
  have e:r*(ratioR r)^2=1:=root_fixed hr fr
  have f:s*(ratioR s)^2=1:=root_fixed hs fs
  rcases lt_trichotomy r s with z|e'|z
  · linarith [rising hr hs z]
  · exact e'
  · linarith [rising hs hr z]
theorem certified_root:∃!r:ℝ,r∈Icc (3634145/1000000:ℝ) (3634146/1000000) ∧ eqn r=0:=by
  let l:ℝ:=3634145/1000000;let u:ℝ:=3634146/1000000
  have c:Continuous eqn:=by unfold eqn A B;fun_prop
  have h0:0∈Icc (eqn l) (eqn u):=by norm_num [eqn,A,B,l,u]
  obtain ⟨r,hr,h⟩:=intermediate_value_Icc (show l≤u by norm_num [l,u]) c.continuousOn h0
  refine ⟨r,⟨hr,h⟩,?_⟩;intro y hy
  exact radial_unique (le_trans (by norm_num [l]: (3:ℝ)≤l) hy.1.1) (le_trans (by norm_num [l]: (3:ℝ)≤l) hr.1) hy.2 h
#print axioms certified_root
end AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
