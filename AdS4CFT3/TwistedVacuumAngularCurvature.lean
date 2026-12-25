import AdS4CFT3.TwistedVacuumTangents
/-! # Microscopic coercivity of the Bethe angular kernel
A genuine angle may be arbitrarily close to a wall. Only the comparison
angle is assumed a fixed distance from both walls. On the middle quarter
of the segment enough positive curvature remains to quantify the tangent
defect, uniformly for interactions at distance at most one. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set
def localCurv (η:ℝ):ℝ:=2*Real.sin (η/4)/(Real.cosh 1)^2
theorem localCurv_pos {η:ℝ}(ep:0<η)(eb:η≤Real.pi/2):0<localCurv η:=by
  unfold localCurv;exact div_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))) (sq_pos_of_pos (Real.cosh_pos 1))
theorem curvature_compact {s y η:ℝ}(hs:|s|≤1)(ep:0<η)(eb:η≤Real.pi/2)(hy:|y|≤Real.pi/2-η/4):
    localCurv η≤pureK s y:=by
  have ay:angle y:=by have z:=abs_le.mp hy;constructor <;>linarith [z.1,z.2]
  have co:Real.sin (η/4)≤Real.cos y:=by
    have h:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]:Real.pi/2-η/4≤Real.pi) hy
    rwa [Real.cos_pi_div_two_sub,Real.cos_abs] at h
  have p:0<Real.sin (η/4):=Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have b:Real.cosh s≤Real.cosh 1:=Real.cosh_le_cosh.mpr (by simpa using hs)
  have d:delta s y≤Real.cosh 1^2:=by unfold delta;nlinarith [sq_nonneg (Real.sin y),mul_nonneg (sub_nonneg.mpr b) (add_nonneg (Real.cosh_pos 1).le (Real.cosh_pos s).le)]
  have large:2*Real.sin (η/4)≤2*Real.cosh s*Real.cos y:=by nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh s)) (Real.cos_pos_of_mem_Ioo ay).le]
  unfold localCurv pureK;apply (div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos 1)) (delta_pos s ay)).mpr
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (mul_le_mul_of_nonneg_right large (sq_nonneg _))
def angularDefect (s q p:ℝ):ℝ:=potential s q-A s q*(p-q)-potential s p
theorem angularDefect_nonneg (s:ℝ){q p:ℝ}(hq:angle q)(hp:angle p):0≤angularDefect s q p:=by
  unfold angularDefect;linarith [support_a s hq hp]
theorem angularDefect_strong {s q p η:ℝ}(hs:|s|≤1)(hq:angle q)(hp:angle p)(ep:0<η)(inside:|p|≤Real.pi/2-η):
    localCurv η/8*(p-q)^2≤angularDefect s q p:=by
  have eb:η≤Real.pi/2:=by linarith [abs_nonneg p]
  let v:=p-q;let z:=fun t:ℝ=>q+t*v;let h:=fun t:ℝ=>A s (z t)*v
  have affine (t:ℝ):z t=(1-t)*q+t*p:=by unfold z v;ring
  have az(t:ℝ)(ht:t∈Set.Icc 0 1):angle (z t):=by
    rw [affine];exact (convex_Ioo (-(Real.pi/2)) (Real.pi/2)) hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have cz(t:ℝ)(ht:t∈Set.Icc (1/4:ℝ) (1/2)):|z t|≤Real.pi/2-η/4:=by
    have xt:0≤t:=by linarith [ht.1]
    have yt:0≤1-t:=by linarith [ht.2]
    have aq:|q|≤Real.pi/2:=(abs_lt.mpr hq).le
    rw [affine];apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,abs_of_nonneg xt,abs_of_nonneg yt]
    have za:=mul_le_mul_of_nonneg_left aq yt;have zb:=mul_le_mul_of_nonneg_left inside xt
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) ep.le]
  have deriv(t:ℝ)(ht:t∈Set.Icc 0 1):HasDerivAt h (pureK s (z t)*v^2) t:=by
    have d:HasDerivAt z v t:=by simpa [z] using (((hasDerivAt_id' t).mul_const v).const_add q)
    apply (((deriv_A_a s (az t ht)).comp t d).mul_const v).congr_deriv;ring
  have mean(l r:ℝ)(lt:l<r)(ll:0≤l)(rr:r≤1):
      ∃c∈Set.Ioo l r,h r-h l=pureK s (z c)*v^2*(r-l):=by
    have U:Set.Icc l r⊆Set.Icc 0 1:=Set.Icc_subset_Icc ll rr
    obtain ⟨c,hc,he⟩:=exists_hasDerivAt_eq_slope h (fun t=>pureK s (z t)*v^2) lt
      (fun t ht=>(deriv t (U ht)).continuousAt.continuousWithinAt) (fun t ht=>deriv t (U ⟨ht.1.le,ht.2.le⟩))
    exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp he).symm⟩
  obtain ⟨u,hu,U⟩:=mean 0 (1/4) (by norm_num) le_rfl (by norm_num)
  obtain ⟨t,ht,T⟩:=mean (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have nz:0≤pureK s (z u)*v^2:=mul_nonneg (pure_pos s (az u ⟨hu.1.le,by linarith [hu.2]⟩)).le (sq_nonneg _)
  have lc:=mul_le_mul_of_nonneg_right (curvature_compact hs ep eb (cz t ⟨ht.1.le,ht.2.le⟩)) (sq_nonneg v)
  have half:localCurv η/4*v^2≤h (1/2)-h 0:=by linarith [U,T]
  have zm:z 0=q:=by simp [z]
  have hm:=az (1/2) (by constructor <;>norm_num)
  have s1:=support_a s hq hm;have s2:=support_a s hm hp
  have one:z (1/2)-q=v/2:=by unfold z;ring
  have two:p-z (1/2)=v/2:=by unfold z v;ring
  rw [one] at s1;rw [two] at s2
  dsimp only [h] at half;rw [zm] at half
  unfold angularDefect;change localCurv η/8*v^2≤potential s q-A s q*v-potential s p
  linarith
#print axioms angularDefect_strong
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

