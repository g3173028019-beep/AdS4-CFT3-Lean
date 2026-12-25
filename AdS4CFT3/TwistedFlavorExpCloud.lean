import AdS4CFT3.TwistedVacuumExpCloud
import AdS4CFT3.TwistedFlavorPotentialLimit
/-! # Uniform exponential two-color crowd bounds on every physical flavor chamber
Use one fixed zero-voltage competitor of the original true minimax.  Its
four-channel interaction controls each compact positive window.  Finite
translation of that window then controls even the unbounded radial tail. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
def cloudC (p:Region)(η a:ℝ):ℝ:=cloudFactor a*(9/(2*V p 3 η))
theorem compact_probe {p:Region}{η s:ℝ}(h:Independent.allowed p η)(hs:0≤s):
    probe 3 s≤9/(2*V p 3 η)*V p s η:=by
  have vp:=V_positive h 3;have vs:=V_positive h s;rw [probe_eval (by norm_num) hs]
  have vp':0<2*V p 3 η:=by linarith
  rcases le_total s 3 with lo|hi
  · rw [max_eq_left (sub_nonneg.mpr lo)]
    have order:V p 3 η≤V p s η:=(strict_decrease h).antitone lo
    have bd:(3-s)^2≤9:=by nlinarith [mul_nonneg hs (show 0≤6-s by linarith)]
    have c:9/(2*V p 3 η)*V p 3 η=9/2:=by field_simp [vp.ne']
    exact (show (3-s)^2/2≤9/2 by linarith).trans (c ▸ mul_le_mul_of_nonneg_left order (div_nonneg (by norm_num) vp'.le))
  · rw [max_eq_right (sub_nonpos.mpr hi)];norm_num;positivity
theorem actual_flavor_cloud {N k:ℕ}(hk:0<k)(hn:0<N){p:Region}{η a:ℝ}(h:Independent.allowed p η)(ap:0<a){w:Point N}(S:Baryonic.State p (levelTime k hk) η w):
    (∑i,∑j,exp (-a*|rpart w i-rpart w j|))/((N:ℝ)*sqrt N)≤cloudC p η a*vacuumValue k p η w:=by
  let d:=fun i j:Fin N=>|rpart w i-rpart w j|;let scale:ℝ:=(N:ℝ)*sqrt N
  let c:=9/(2*V p 3 η);have c0:0≤c:=by unfold c;have v:=V_positive h 3;positivity
  have f0:0≤cloudFactor a:=by unfold cloudFactor;exact div_nonneg (by norm_num) (sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ap)).le)
  have g:=exp_cloud_bound (rpart w) ap
  have q:(∑i,∑j,probe 3 (d i j))≤c*(∑i,∑j,V p (d i j) η):=by
    simp only [mul_sum];exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>compact_probe h (abs_nonneg _)))
  have V0:=true_test hk hn S (fun _=>0) (fun _=>by obtain ⟨a,_,c,_⟩:=sorted_pos h;exact ⟨neg_nonpos.mpr c.le,a.le⟩)
  simp only [mul_zero,sum_const_zero,zero_div,zero_add,add_zero,sub_zero] at V0
  have scaled:(∑i,∑j,V p (d i j) η)/scale≤vacuumValue k p η w:=V0
  have qs:0≤scale:=by unfold scale;positivity
  calc
    _≤(cloudFactor a*(c*(∑i,∑j,V p (d i j) η)))/scale:=div_le_div_of_nonneg_right (g.trans (mul_le_mul_of_nonneg_left q f0)) qs
    _=cloudC p η a*((∑i,∑j,V p (d i j) η)/scale):=by unfold cloudC c;ring
    _≤_:=mul_le_mul_of_nonneg_left scaled (mul_nonneg f0 c0)
theorem bounded_cloud {k:ℕ}(hk:0<k){p:Region}{η a:ℝ}(h:Independent.allowed p η)(ap:0<a)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)):
    ∃C:ℝ,∀ᶠ N:ℕ in atTop,(∑i,∑j,exp (-a*|rpart (w N) i-rpart (w N) j|))/((N:ℝ)*sqrt N)≤C:=by
  let C:=cloudC p η a;let H:=2*μk (sortedD p η) k/3
  have lim:= (genuine_flavor_limit hk h w S).const_mul C
  refine ⟨C*H+1,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),lim.eventually_lt_const (show C*H<C*H+1 by linarith)] with N hn e
  exact (actual_flavor_cloud hk hn h ap (S N)).trans e.le
#print axioms actual_flavor_cloud
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
