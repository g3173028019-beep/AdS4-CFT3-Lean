import AdS4CFT3.HorizonBranchGraph
import AdS4CFT3.HorizonShearCenter
/-! # Bounded continuation of the actual traces outside a neighborhood
The clamps coincide with the physical coordinates near (K,x)=(-3,0),
and only let us use a global contraction theorem to solve the graph. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Arcs
open Graph OddK
def cage(a b:ℝ)(h:a≤b)(u:ℝ):ℝ:=↑(projIcc a b h u)
lemma cage_mem(a b:ℝ)(h:a≤b)(u:ℝ):cage a b h u∈Icc a b:=(projIcc a b h u).property
lemma cage_id {a b u:ℝ}(h:a≤b)(hu:u∈Icc a b):cage a b h u=u:=by unfold cage;rw [projIcc_of_mem h hu]
lemma cage_diff{a b:ℝ}(h:a≤b)(u v:ℝ):‖cage a b h u-cage a b h v‖≤‖u-v‖:=by
  have d:dist (projIcc a b h u) (projIcc a b h v)≤dist u v:=by simpa using (LipschitzWith.projIcc h).dist_le_mul u v
  exact d
lemma cage_norm{a b:ℝ}(h:a≤b)(u:ℝ):‖cage a b h u‖≤‖a‖+‖b‖:=by
  have d:=cage_mem a b h u
  rw [Real.norm_eq_abs];apply abs_le.mpr;constructor
  · linarith [d.1,neg_abs_le a,norm_nonneg b,Real.norm_eq_abs a]
  · linarith [d.2,le_abs_self b,norm_nonneg a,Real.norm_eq_abs b]
lemma cage_lip {f:ℝ→ℝ→ℝ}{a b:ℝ}(h:a≤b)(F:BoundedLip f):BoundedLip (fun k x=>cage a b h (f k x)):=by
  obtain ⟨C,cp,cb,cl⟩:=F
  refine ⟨C+(‖a‖+‖b‖),by positivity,fun k x=>by linarith [cage_norm h (f k x)],?_⟩
  intro k x j y;apply (cage_diff h _ _).trans;apply (cl ..).trans
  exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg a,norm_nonneg b]) (by positivity)
def kc(k x:ℝ):=cage (-4) (-2) (by norm_num) k
def xc(k x:ℝ):=cage (-1) 1 (by norm_num) x
def raw(k x:ℝ):=(kc k x*kc k x)*(1/6)+xc k x
def sc(k x:ℝ):=cage 1 2 (by norm_num) (raw k x)
lemma k_mem(k x:ℝ):allowed (kc k x):=cage_mem .. 
lemma s_mem(k x:ℝ):sc k x∈Icc (1:ℝ) 2:=cage_mem ..
lemma k_lip:BoundedLip kc:=by
  refine ⟨6,by norm_num,fun k x=>by have z:=cage_norm (a:=-4) (b:=-2) (by norm_num) k;norm_num [Real.norm_eq_abs] at z;exact z,?_⟩
  intro k x j y;apply (cage_diff (by norm_num : (-4:ℝ)≤ -2) k j).trans
  nlinarith [norm_nonneg (k-j),norm_nonneg (x-y)]
lemma x_lip:BoundedLip xc:=by
  refine ⟨2,by norm_num,fun k x=>by have z:=cage_norm (a:=-1) (b:=1) (by norm_num) x;norm_num [Real.norm_eq_abs] at z;exact z,?_⟩
  intro k x j y;apply (cage_diff (by norm_num : (-1:ℝ)≤1) x y).trans
  nlinarith [norm_nonneg (k-j),norm_nonneg (x-y)]
lemma s_lip:BoundedLip sc:=cage_lip (by norm_num) (bound_add (bound_mul (bound_mul k_lip k_lip) (bound_const (1/6))) x_lip)
def freq(k x:ℝ):=Darboux.special k+x
def InBox(k x:ℝ):Prop:=allowed k ∧ x∈Icc (-1:ℝ) 1 ∧ freq k x∈Icc (1:ℝ) 2
lemma kc_id{k x:ℝ}(h:InBox k x):kc k x=k:=cage_id _ h.1
lemma sc_id{k x:ℝ}(h:InBox k x):sc k x=freq k x:=by
  have e:raw k x=freq k x:=by unfold raw;rw[kc_id h,show xc k x=x from cage_id _ h.2.1];unfold freq Darboux.special;ring
  unfold sc;rw[e];exact cage_id _ h.2.2
lemma core_box:InBox (-3) 0:=by norm_num [InBox,allowed,freq,Darboux.special]
lemma freq_core:freq (-3) 0=Paths.star:=by norm_num [freq,Darboux.special,Paths.star]
def ext(F:ℝ→ℝ→ℝ)(k x:ℝ):=F (sc k x) (kc k x)
lemma ext_lip{F:ℝ→ℝ→ℝ}{U V:ℝ}(hu:0≤U)(hv:0≤V)
 (B:∀{s k:ℝ},1≤s→allowed k→‖F s k‖≤U)
 (D:∀{s t k j:ℝ},1≤s→1≤t→allowed k→allowed j→‖F s k-F t j‖≤V*(‖s-t‖+‖k-j‖)):
 BoundedLip (ext F):=by
  obtain ⟨S,sp,_,sd⟩:=s_lip;obtain ⟨K,kp,_,kd⟩:=k_lip
  refine ⟨U+V*(S+K),by positivity,fun k x=>by exact (B (s_mem k x).1 (k_mem k x)).trans (by nlinarith [mul_nonneg hv (add_nonneg sp kp)]),?_⟩
  intro k x j y;apply (D (s_mem k x).1 (s_mem j y).1 (k_mem k x) (k_mem j y)).trans
  calc _ ≤ V*(S*(‖k-j‖+‖x-y‖)+K*(‖k-j‖+‖x-y‖)):=mul_le_mul_of_nonneg_left (add_le_add (sd k x j y) (kd k x j y)) hv
       _ ≤ _:=by nlinarith [mul_nonneg hu (add_nonneg (norm_nonneg (k-j)) (norm_nonneg (x-y)))]
lemma ext_id{F:ℝ→ℝ→ℝ}{k x:ℝ}(h:InBox k x):ext F k x=F (freq k x) k:=by rw[ext,sc_id h,kc_id h]
end AdS4CFT3.Planar.Hor.Arcs
