import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
/-! # A transverse continuous zero or pole arc from a Lipschitz boundary trace
If R is bounded jointly Lipschitz, K=K₀+xR(K,x) defines a unique local
continuous graph, and K′(0)=R(K₀,0). No unproved smoothness of the
resolvent or formal two-variable Taylor expansion is needed. -/
noncomputable section
open Filter Set Real
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hor.Graph
def BoundedLip(f:ℝ→ℝ→ℝ):Prop:=∃C:ℝ,0≤C ∧ (∀k x,‖f k x‖≤C) ∧
  ∀k x l y,‖f k x-f l y‖≤C*(‖k-l‖+‖x-y‖)
lemma BoundedLip.cont {f:ℝ→ℝ→ℝ}(h:BoundedLip f):
    Continuous (fun p:ℝ×ℝ=>f p.1 p.2):=by
  obtain ⟨C,c,b,l⟩:=h
  apply (LipschitzWith.of_dist_le_mul (K:=⟨2*C,by positivity⟩) ?_).continuous
  rintro ⟨k,x⟩ ⟨j,y⟩
  change ‖f k x-f j y‖≤2*C*max (dist k j) (dist x y)
  rw [dist_eq_norm,dist_eq_norm];apply (l ..).trans
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖k-j‖ ‖x-y‖) c,mul_le_mul_of_nonneg_left (le_max_right ‖k-j‖ ‖x-y‖) c]
lemma bound_add {f g:ℝ→ℝ→ℝ}(a:BoundedLip f)(b:BoundedLip g):
    BoundedLip (fun k x=>f k x+g k x):=by
  obtain ⟨A,ap,ab,al⟩:=a;obtain ⟨B,bp,bb,bl⟩:=b
  refine ⟨A+B,by positivity,fun k x=>(norm_add_le ..).trans (add_le_add (ab ..) (bb ..)),?_⟩
  intro k x l y;rw [show f k x+g k x-(f l y+g l y)=(f k x-f l y)+(g k x-g l y) by ring]
  exact (norm_add_le ..).trans ((add_le_add (al ..) (bl ..)).trans_eq (by ring))
lemma bound_neg {f:ℝ→ℝ→ℝ}(a:BoundedLip f):BoundedLip (fun k x=> -f k x):=by
  obtain ⟨A,ap,ab,al⟩:=a;refine ⟨A,ap,fun k x=>by simpa using ab k x,?_⟩
  intro k x l y;rw [show -f k x - -f l y= -(f k x-f l y) by ring,norm_neg];exact al ..
lemma bound_mul {f g:ℝ→ℝ→ℝ}(a:BoundedLip f)(b:BoundedLip g):
  BoundedLip (fun k x=>f k x*g k x):=by
  obtain ⟨A,ap,ab,al⟩:=a;obtain ⟨B,bp,bb,bl⟩:=b
  refine ⟨2*A*B,by positivity,?_,?_⟩
  · intro k x;rw [norm_mul];apply (mul_le_mul (ab ..) (bb ..) (norm_nonneg _) ap).trans;nlinarith [mul_nonneg ap bp]
  · intro k x l y
    rw [show f k x*g k x-f l y*g l y=(f k x-f l y)*g k x+f l y*(g k x-g l y) by ring]
    apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    calc _ ≤ (A*(‖k-l‖+‖x-y‖))*B+A*(B*(‖k-l‖+‖x-y‖)):=by gcongr <;> first | exact al .. | exact bl .. | exact ab .. | exact bb ..
         _ = _:=by ring
lemma bound_const(c:ℝ):BoundedLip (fun _ _=>c):=by refine ⟨‖c‖,norm_nonneg _,fun _ _=>le_rfl,?_⟩;intro k x l y;simp;positivity
lemma bound_inv {f:ℝ→ℝ→ℝ}(h:BoundedLip f)(p:∀k x,1≤f k x):BoundedLip (fun k x=>1/f k x):=by
  obtain ⟨A,ap,ab,al⟩:=h
  refine ⟨1+A,by positivity,?_,?_⟩
  · intro k x;rw [Real.norm_of_nonneg (by have:=p k x;positivity)];have v:=p k x
    apply (div_le_iff₀ (by linarith)).2;nlinarith [mul_nonneg ap (show 0≤f k x by linarith)]
  · intro k x l y;have F:=p k x;have G:=p l y
    have e:1/f k x-1/f l y= -(f k x-f l y)/(f k x*f l y):=by field_simp [show f k x≠0 by linarith,show f l y≠0 by linarith] <;> ring
    rw[e,norm_div,norm_neg,Real.norm_of_nonneg (show 0≤f k x*f l y by positivity)]
    have one:1≤f k x*f l y:=one_le_mul_of_one_le_of_one_le F G
    apply (div_le_self (norm_nonneg _) one).trans;apply (al ..).trans
    gcongr <;> linarith
structure Arc(f:ℝ→ℝ→ℝ)(k₀:ℝ) where
  r:ℝ
  rpos:0<r
  k:ℝ→ℝ
  center:k 0=k₀
  fixed:∀x,|x|<r→k x=k₀+x*f (k x) x
  unique:∀x,|x|<r→∀j,j=k₀+x*f j x→j=k x
  cont:ContinuousOn k (Ioo (-r) r)
  tangent:HasDerivAt k (f k₀ 0) 0
theorem exists_arc {f:ℝ→ℝ→ℝ}(b:BoundedLip f)(k₀:ℝ):Nonempty (Arc f k₀):=by
  have cf:=b.cont;obtain ⟨C,hC,bf,lf⟩:=b
  let r:=1/(2*(C+1))
  have rp:0<r:=by unfold r;positivity
  have half(x:ℝ)(h:|x|<r):|x| * C≤1/2:=by
    have z:= (lt_div_iff₀ (show 0<2*(C+1) by positivity)).mp h
    nlinarith [abs_nonneg x]
  let T:=fun x k:ℝ=>k₀+x*f k x
  have con(x:ℝ)(h:|x|<r):ContractingWith (1/2:ℝ≥0) (T x):=by
    refine ⟨by norm_num,?_⟩;apply LipschitzWith.of_dist_le_mul;intro k l
    have e:T x k-T x l=x*(f k x-f l x):=by unfold T;ring
    rw[dist_eq_norm,dist_eq_norm,e,norm_mul]
    have L:=lf k x l x;simp only [sub_self,norm_zero,add_zero] at L
    calc _ ≤ ‖x‖*(C*‖k-l‖):=mul_le_mul_of_nonneg_left L (norm_nonneg _)
         _ ≤ _:=by rw [←mul_assoc];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _);exact half x h
  let k:=fun x:ℝ=>if h:|x|<r then (con x h).fixedPoint (T x) else k₀
  have eq(x:ℝ)(h:|x|<r):k x=k₀+x*f (k x) x:=by
    dsimp only [k];rw[dif_pos h];exact (con x h).fixedPoint_isFixedPt.symm
  have ko:k 0=k₀:=by simpa using eq 0 (by simpa using rp)
  have cu:ContinuousOn k (Ioo (-r) r):=by
    apply (LipschitzOnWith.of_dist_le_mul (K:=⟨2*(r*C+C),by positivity⟩) ?_).continuousOn
    intro x hx y hy
    have X:=abs_lt.mpr hx;have Y:=abs_lt.mpr hy
    have d:k x-k y=x*(f (k x) x-f (k y) y)+(x-y)*f (k y) y:=by
      linear_combination (norm:=ring) eq x X-eq y Y
    have a:‖k x-k y‖≤‖x‖*(C*(‖k x-k y‖+‖x-y‖))+‖x-y‖*C:=by
      conv_lhs=>rw[d]
      apply (norm_add_le ..).trans;rw[norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (lf ..) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (bf ..) (norm_nonneg _))
    have b₁:=mul_le_mul_of_nonneg_right (half x X) (norm_nonneg (k x-k y))
    have b₂:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right X.le hC) (norm_nonneg (x-y))
    change ‖k x-k y‖≤2*(r*C+C)*‖x-y‖;rw [Real.norm_eq_abs x] at a
    nlinarith
  have hc:ContinuousAt k 0:=cu.continuousAt (Ioo_mem_nhds (by linarith) rp)
  refine ⟨⟨r,rp,k,ko,eq,?_,cu,?_⟩⟩
  · intro x hx j hj;dsimp only [k];rw[dif_pos hx];exact (con x hx).fixedPoint_unique hj.symm
  · apply hasDerivAt_iff_tendsto_slope.mpr
    have t:Tendsto (fun x=>f (k x) x) (𝓝[≠](0:ℝ)) (𝓝 (f k₀ 0)):=by
      have c:ContinuousAt (fun x:ℝ=>f (k x) x) 0:=cf.continuousAt.comp (f:=fun x:ℝ=>(k x,x)) (hc.prodMk continuousAt_id)
      simpa only [ko] using c.tendsto.mono_left nhdsWithin_le_nhds
    apply t.congr'
    have er:∀ᶠ x:ℝ in 𝓝[≠](0:ℝ),x∈Ioo (-r) r:=mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) rp)
    filter_upwards [er,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with x hx hn
    have px:x≠0:=hn
    rw [slope_def_field,ko];field_simp [px];linear_combination (norm:=ring) -(eq x (abs_lt.mpr hx))
end AdS4CFT3.Planar.Hor.Graph
