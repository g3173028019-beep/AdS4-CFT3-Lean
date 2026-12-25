import AdS4CFT3.TwistedFlavorCancellation
import AdS4CFT3.TwistedFlavorHandleShape
import AdS4CFT3.TwistedFlavorTopological
import AdS4CFT3.TwistedUniversalFlavorQuartic
/-! # Genuine finite-rank lifting of the universal entropy-functional flat branch
The continuum *shape* along Δ=(π/2+a,π/2-a,π/2+a,π/2-a) is constant.
The complete N=1 index is instead 4 cos² a at k=1 and 2 k^6 cos(2a)
at every k≥3. At a=π/4 and 8∤k all k² Bethe solutions are regular with
individually nonzero weight, yet for k≥3 they cancel exactly. A continuum
functional is not an assertion of a large-N limit at these unequal
fugacities. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
open Complex Finset Physical AdS4CFT3.RankOneBF AdS4CFT3.Twisted.UniversalFlavor
def unitaryMass (s a b:ℝ):Mass:=raw ((s:ℂ)*I) ((a:ℂ)*I) ((b:ℂ)*I)
def angularY (s a b:ℝ):Four:=fug (unitaryMass s a b)
theorem angular_closed {k:ℕ}(hk:3≤k)(s a b:ℝ):fullOdd k 1 (angularY s a b)=
    (k:ℂ)^6*(4*(Real.cos a:ℂ)*(Real.cos b:ℂ)-2):=by
  let z:=(s:ℂ)*I;let α:=(a:ℂ)*I;let β:=(b:ℂ)*I
  have e:angularY s a b=dress (Complex.exp z) (splitY α β):=(dress_mass z α β).symm
  obtain ⟨p,q,_,_⟩:=split_invariants α β
  have P:(angularY s a b 0+angularY s a b 1)*(angularY s a b 2+angularY s a b 3)= -4*(Real.cos a:ℂ)*(Real.cos b:ℂ):=by
    rw [e];change (Complex.exp z*splitY α β 0+Complex.exp z*splitY α β 1)*(splitY α β 2/Complex.exp z+splitY α β 3/Complex.exp z)=_
    rw [←mul_add,←add_div,p,q];dsimp only [α,β,Physical.gap]
    rw [show ∀x:ℂ,1+(x-1)=x by intros;ring,show ∀x:ℂ,1+(x-1)=x by intros;ring,Complex.cosh_mul_I,Complex.cosh_mul_I,←Complex.ofReal_cos,←Complex.ofReal_cos]
    field_simp [Complex.exp_ne_zero];linear_combination 4*(Real.cos a:ℂ)*(Real.cos b:ℂ)*Complex.I_sq
  rw [genus_three_large_level (Y:=angularY s a b) hk (fug_nz _) (balanced_fug _),P];ring
theorem flat_rank_one {k:ℕ}(hk:3≤k)(a:ℝ):fullOdd k 1 (angularY 0 a a)=2*(k:ℂ)^6*(Real.cos (2*a):ℂ):=by
  rw [angular_closed hk,Real.cos_two_mul];push_cast;ring
theorem flat_level_one (a:ℝ):fullOdd 1 1 (angularY 0 a a)=4*(Real.cos a:ℂ)^2:=by
  let u:=(a:ℂ)*I;let Y:=angularY 0 a a
  have E:Y=splitY u u:=by simp [Y,angularY,unitaryMass,splitY,u]
  obtain ⟨p,q,r,s⟩:=split_invariants u u
  have f(v w:ℂ)(sum:v+w=2*I*(1+Physical.gap u))(pr:v*w= -1):(1-v)*(1-w)= -2*I*(Real.cos a:ℂ):=by
    rw [show (1-v)*(1-w)=1-(v+w)+v*w by ring,sum,pr];unfold Physical.gap u;rw [Complex.cosh_mul_I,←Complex.ofReal_cos];ring
  change fullOdd 1 1 Y=_;rw [genus_three_level_one (Y:=Y) (fug_nz _),E,mul_assoc ((1-_)*(1-_)),f _ _ p r,f _ _ q s]
  linear_combination -(4*(Real.cos a:ℂ)^2)*Complex.I_sq
theorem flat_level_two (a:ℝ):fullOdd 2 1 (angularY 0 a a)=256*(Real.cos a:ℂ)^2:=by
  let u:=(a:ℂ)*I;let Y:=angularY 0 a a
  have E:Y=splitY u u:=by simp [Y,angularY,unitaryMass,splitY,u]
  obtain ⟨p,q,r,s⟩:=split_invariants u u
  change fullOdd 2 1 Y=_;rw [genus_three_level_two (Y:=Y) (fug_nz _) (balanced_fug _),E,p,q,r,s]
  unfold Physical.gap u;rw [Complex.cosh_mul_I,←Complex.ofReal_cos];linear_combination -(256*(Real.cos a:ℂ)^2)*Complex.I_sq
def flatY:Four:=angularY 0 (Real.pi/4) (Real.pi/4)
theorem flat_zero {k:ℕ}(hk:3≤k):fullOdd k 1 flatY=0:=by
  rw [flatY,flat_rank_one hk,show 2*(Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_two];simp
private theorem octic (j:Fin 4):IsPrimitiveRoot (flatY j) 8:=by
  let a:=((Real.pi/4:ℝ):ℂ)*I
  have eq:flatY=splitY a a:=by simp [flatY,angularY,unitaryMass,splitY,a]
  have H:Complex.exp (((Real.pi/2:ℝ):ℂ)*I)=I:=by push_cast;exact Complex.exp_pi_div_two_mul_I
  obtain ⟨p,q,r,s⟩:=split_components a a
  have rp:IsPrimitiveRoot (I*Complex.exp a) 8:=by
    rw [←H,←Complex.exp_add]
    convert Complex.isPrimitiveRoot_exp_of_coprime 3 8 (by decide) (by decide) using 2
    dsimp [a];push_cast;ring
  have rq:IsPrimitiveRoot (I*Complex.exp (-a)) 8:=by
    rw [←H,←Complex.exp_add]
    convert Complex.isPrimitiveRoot_exp_of_coprime 1 8 (by decide) (by decide) using 2
    dsimp [a];push_cast;ring
  rw [eq];fin_cases j
  · change IsPrimitiveRoot (splitY a a 0) 8;rw [p];exact rp
  · change IsPrimitiveRoot (splitY a a 1) 8;rw [q];exact rq
  · change IsPrimitiveRoot (splitY a a 2) 8;rw [r];exact rp
  · change IsPrimitiveRoot (splitY a a 3) 8;rw [s];exact rq
theorem flat_regular {k:ℕ}(h:¬8∣k){r:ℂ}(unit:r^k=1):reg flatY r:=by
  have ax(j:Fin 4):(flatY j)^k≠1:=fun e=>h (((octic j).pow_eq_one_iff_dvd k).mp e)
  have n(j:Fin 4):1-flatY j*r≠0:=by
    intro E;have eq:flatY j*r=1:=by linear_combination -E
    have K:=congrArg (fun x:ℂ=>x^k) eq;rw [mul_pow,unit,one_pow,mul_one] at K;exact ax j K
  have d(j:Fin 4):flatY j-r≠0:=fun e=>ax j ((congrArg (fun x:ℂ=>x^k) (sub_eq_zero.mp e)).trans unit)
  exact ⟨mul_ne_zero (n 2) (n 3),mul_ne_zero (d 0) (d 1)⟩
theorem flat_count {k:ℕ}(hk:0<k)(h:¬8∣k):rootCount k flatY=k^2:=by
  classical
  let w:=unitRoot k;have W:w^k=1:=(Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one
  have r(j:ℕ):reg flatY (w^j):=flat_regular h (by rw [←pow_mul,Nat.mul_comm j k,pow_mul,W,one_pow])
  unfold rootCount;change (∑j∈range k,if reg flatY (w^j) then (lifts k flatY (w^j)).card else 0)=_
  calc
    _=∑_j∈range k,k:=by apply sum_congr rfl;intro j _;rw [if_pos (r j)];exact lifts_number (Y:=flatY) hk (fug_nz _) (r j)
    _=_:=by simp [pow_two]
theorem flat_weight_nonzero {k:ℕ}(hk:0<k)(h:¬8∣k){r x:ℂ}(u:r^k=1)(X:x∈lifts k flatY r):
    FiniteBethe.IsRoot (scattering flatY) k x (x*r) ∧ residue k flatY x (x*r)≠0:=by
  have R:=flat_regular h u;obtain ⟨xn,root⟩:=(lift_equation hk (fug_nz _) R u).1 X
  have rn:r≠0:=by intro e;rw [e,zero_pow hk.ne'] at u;exact zero_ne_one u
  refine ⟨root,?_⟩;rw [residue_ratio xn rn,eval_poly]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hk.ne'))) (div_ne_zero (mul_ne_zero R.2 R.1) (pow_ne_zero _ rn))
theorem same_shape_and_cancellation {k:ℕ}(hk:3≤k)(h:¬8∣k):
    entropyShape (angular (Real.pi/2) (Real.pi/4) (Real.pi/4))=2*Real.pi ∧ rootCount k flatY=k^2 ∧ fullOdd k 1 flatY=0:=by
  have a:|Real.pi/4|<Real.pi/2:=by rw [abs_of_pos (by positivity)];linarith [Real.pi_pos]
  refine ⟨?_,flat_count (by omega) h,flat_zero hk⟩;rw [(flat_angle_iff a a).2 (Or.inl rfl)];ring
#print axioms flat_rank_one
#print axioms same_shape_and_cancellation
#print axioms flat_weight_nonzero
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Abelian
