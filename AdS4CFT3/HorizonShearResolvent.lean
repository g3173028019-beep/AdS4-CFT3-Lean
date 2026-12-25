import AdS4CFT3.HorizonShearContraction
import Mathlib.Topology.MetricSpace.Contracting
/-! # Joint dependence of the regular shear solution, without a spectral assumption -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hor.OddK
open SoundK
lemma potential_bound{K:ℝ}(h:allowed K)(v:DC.Dom):‖K-3*(v:ℝ)‖≤7:=by
  rw [Real.norm_eq_abs];apply abs_le.2;constructor <;> linarith [h.1,h.2,v.property.1,v.property.2]
lemma local_change{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hK:allowed K)(Y:X)(u v:ℝ):
    ‖integrand s K u Y v-integrand t J u Y v‖≤((7/2)*‖s-t‖+(1/2)*‖K-J‖)*‖Y‖:=by
  let a:=kernel s u v
  let b:=kernel t u v
  let d:=K-3*(DC.clip v:ℝ)
  have a1:‖a-b‖≤(1/2)*‖s-t‖:=theta_lip hs ht (le_max_left ..)
  have b1:‖b‖≤1/2:=by rw [Real.norm_eq_abs];exact (abs_of_nonneg (show 0≤b from (theta_bound ht (le_max_left ..)).1)).le.trans (theta_bound ht (le_max_left ..)).2
  have eq:integrand s K u Y v-integrand t J u Y v=
      gain u v*((a-b)*d+b*(K-J))*Green.atom Y v:=by unfold integrand a b d;ring
  have d1:‖d‖≤7:=potential_bound hK _
  have p:‖(a-b)*d+b*(K-J)‖≤(7/2)*‖s-t‖+(1/2)*‖K-J‖:=by
    apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    calc _ ≤ ((1/2)*‖s-t‖)*7+(1/2)*‖K-J‖:=by gcongr
         _ = _:=by ring
  have gn:‖gain u v‖≤1:=by rw [Real.norm_of_nonneg (show 0≤gain u v from (Real.exp_pos _).le)];exact gain_le ..
  rw[eq,norm_mul,norm_mul]
  calc _ ≤ (1*((7/2)*‖s-t‖+(1/2)*‖K-J‖))*‖Y‖:=by gcongr;exact Green.atom_le ..
       _ = _:=by ring
lemma Tchange{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hK:allowed K)(hJ:allowed J)(Y:X):
  ‖T s hs K Y-T t ht J Y‖≤((7/2)*‖s-t‖+(1/2)*‖K-J‖)*‖Y‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖T s hs K Y u - T t ht J Y u‖≤_
  rw[form,form,←intervalIntegral.integral_sub (intG hs hK ..) (intG ht hJ ..)]
  have z:=intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun v=>integrand s K u Y v-integrand t J u Y v) (a:=(u:ℝ)) (b:=1) (fun v _=>local_change hs ht hK Y u v)
  rw [abs_of_nonneg (sub_nonneg.mpr u.property.2)] at z
  exact z.trans (mul_le_of_le_one_right (by positivity) (by linarith [u.property.1]))
def phi(s:ℝ)(hs:1≤s)(K:ℝ)(Y:X):X:=w+T s hs K Y
lemma contraction{s K:ℝ}(hs:1≤s)(hK:allowed K):ContractingWith (1/2:ℝ≥0) (phi s hs K):=by
  refine ⟨by norm_num,?_⟩;apply LipschitzWith.of_dist_le_mul;intro Y Z;rw [dist_eq_norm,dist_eq_norm]
  have eq:phi s hs K Y-phi s hs K Z=T s hs K (Y-Z):=by unfold phi;rw[←tsub hs hK];abel
  rw [eq];apply (opnorm hs hK _).trans;exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
open Classical in
def H(s K:ℝ):X:=if z:1≤s ∧ allowed K then (contraction z.1 z.2).fixedPoint (phi s z.1 K) else w
lemma fixed{s K:ℝ}(hs:1≤s)(hk:allowed K):phi s hs K (H s K)=H s K:=by
  unfold H;rw [dif_pos ⟨hs,hk⟩];exact (contraction hs hk).fixedPoint_isFixedPt
lemma Hnorm{s K:ℝ}(hs:1≤s)(hk:allowed K):‖H s K‖≤2:=by
  have b:=norm_add_le w (T s hs K (H s K))
  change ‖phi s hs K (H s K)‖≤_ at b;rw [fixed hs hk] at b;linarith [wnorm,opnorm hs hk (H s K)]
lemma Hchange{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hk:allowed K)(hj:allowed J):
  ‖H s K-H t J‖≤16*(‖s-t‖+‖K-J‖):=by
  have z:‖H t J-phi s hs K (H t J)‖=‖T s hs K (H t J)-T t ht J (H t J)‖:=by
    nth_rw 1 [←fixed ht hj]
    have e:phi t ht J (H t J)-phi s hs K (H t J)= -(T s hs K (H t J)-T t ht J (H t J)):=by unfold phi;abel
    rw [e,norm_neg]
  have q:dist (H t J) (H s K)≤dist (H t J) (phi s hs K (H t J))/(1-(1/2:ℝ)):=by
    rw [show H s K=(contraction hs hk).fixedPoint (phi s hs K) by simp [H,hs,hk] ]
    exact (contraction hs hk).dist_fixedPoint_le (H t J)
  rw [←dist_eq_norm,dist_comm];simp only [dist_eq_norm,z] at q ⊢
  have p:((7/2)*‖s-t‖+(1/2)*‖K-J‖)*‖H t J‖≤((7/2)*‖s-t‖+(1/2)*‖K-J‖)*2:=
    mul_le_mul_of_nonneg_left (Hnorm ht hj) (by positivity)
  have c:‖T s hs K (H t J)-T t ht J (H t J)‖≤((7/2)*‖s-t‖+(1/2)*‖K-J‖)*2:=(Tchange hs ht hk hj _).trans p
  norm_num at q;nlinarith [norm_nonneg (s-t),norm_nonneg (K-J),c]
def Z(s K:ℝ):X:=⟨fun u=>H s K u/weight u,by unfold weight;fun_prop (disch:=intro u;exact (Real.exp_pos _).ne')⟩
lemma winv(u:DC.Dom):1/weight u≤Real.exp 8:=by
  unfold weight;rw[one_div,←Real.exp_neg];apply Real.exp_le_exp.mpr;linarith [u.property.1]
lemma Zbound{s K:ℝ}(hs:1≤s)(hk:allowed K):‖Z s K‖≤2*Real.exp 8:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖H s K u/weight u‖≤_
  rw [norm_div,Real.norm_of_nonneg (wpos _).le,div_eq_mul_inv]
  exact mul_le_mul ((H s K).norm_coe_le_norm u |>.trans (Hnorm hs hk)) (by simpa using winv u) (inv_nonneg.mpr (wpos _).le) (by norm_num)
lemma Zchange{s t K J:ℝ}(hs:1≤s)(ht:1≤t)(hk:allowed K)(hj:allowed J):
 ‖Z s K-Z t J‖≤(16*Real.exp 8)*(‖s-t‖+‖K-J‖):=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖H s K u/weight u-H t J u/weight u‖≤_
  rw [←sub_div,norm_div,Real.norm_of_nonneg (wpos _).le,div_eq_mul_inv]
  have h:‖H s K u-H t J u‖≤‖H s K-H t J‖:=(H s K-H t J).norm_coe_le_norm u
  calc _ ≤ (16*(‖s-t‖+‖K-J‖))*Real.exp 8:=mul_le_mul (h.trans (Hchange hs ht hk hj)) (by simpa using winv u) (inv_nonneg.mpr (wpos _).le) (by positivity)
       _ = _:=by ring
end AdS4CFT3.Planar.Hor.OddK
