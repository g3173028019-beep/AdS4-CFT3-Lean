import AdS4CFT3.TwistedBaryonicState
import AdS4CFT3.TwistedIndependentEscape
/-! # A uniform radial no-escape bound as the third flavor varies
The driving phase is a_i−δ/2. If η lies strictly between the two physical
walls, the whole segment δ∈[min(0,η),max(0,η)] retains a positive
margin. Using variable cap cuts, the exact phase tail excludes both
runaway shells. No assumption that η is small compared with α or β. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open Complex Finset Set Chamber Chamber.Homotopy Independent
def lowTarget (η:ℝ):ℝ:=min 0 η
def highTarget (η:ℝ):ℝ:=max 0 η
def clearance (p:Split)(η:ℝ):ℝ:=min (upper p-highTarget η) (lowTarget η-lower p)/4
theorem segment {s:ℝ}(h:s∈Set.Icc 0 1)(η:ℝ):s*η∈Set.Icc (lowTarget η) (highTarget η):=by
  rcases le_total 0 η with n|n
  · simp only [lowTarget,highTarget,min_eq_left n,max_eq_right n,Set.mem_Icc];exact ⟨mul_nonneg h.1 n,mul_le_of_le_one_left n h.2⟩
  · simp only [lowTarget,highTarget,min_eq_right n,max_eq_left n,Set.mem_Icc];constructor <;>nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (neg_nonneg.mpr n),mul_nonpos_of_nonneg_of_nonpos h.1 n]
theorem bounds3 {p:Split}{η:ℝ}(h:allowed p η):0<clearance p η ∧
    4*clearance p η≤upper p-highTarget η ∧ 4*clearance p η≤lowTarget η-lower p:=by
  have E:=bounds p
  have A:highTarget η<upper p:=max_lt E.2 h.2
  have B:lower p<lowTarget η:=lt_min E.1 h.1
  unfold clearance;exact ⟨div_pos (lt_min (sub_pos.mpr A) (sub_pos.mpr B)) (by norm_num),by linarith [min_le_left (upper p-highTarget η) (lowTarget η-lower p)],by linarith [min_le_right (upper p-highTarget η) (lowTarget η-lower p)]⟩
/-- Uniform centering interval; neither it nor the physical strip has to contain zero. -/
def bandMargin (p:Region)(A B:ℝ):ℝ:=min (upper p-B) (A-lower p)/4
theorem margin_on {p:Region}{A B:ℝ}(hL:lower p<A)(hR:B<upper p):
    0<bandMargin p A B ∧ 4*bandMargin p A B≤upper p-B ∧ 4*bandMargin p A B≤A-lower p:=by
  unfold bandMargin
  exact ⟨div_pos (lt_min (sub_pos.mpr hR) (sub_pos.mpr hL)) (by norm_num),
    by linarith [min_le_left (upper p-B) (A-lower p)],by linarith [min_le_right (upper p-B) (A-lower p)]⟩
theorem bandCaps {p:Region}{A B:ℝ}(hL:lower p<A)(hR:B<upper p)(hAB:A≤B):
    ∃C:ℝ,0≤C ∧ (∀{q},allowed p q→q≤upper p-bandMargin p A B→∀s,radK p s q≤C) ∧
      (∀{q},allowed p q→lower p+bandMargin p A B≤q→∀s,-C≤radK p s q):=by
  have G:=margin_on hL hR
  let H:=upper p-bandMargin p A B;let L:=lower p+bandMargin p A B
  have H0:allowed p H:=by unfold H;constructor <;>linarith [G.1,G.2.1]
  have L0:allowed p L:=by unfold L;constructor <;>linarith [G.1,G.2.2]
  let V:=Real.log (1+(a p+b p)/(b p-Real.sin H));let T:=Real.log (1+(a p+b p)/(a p+Real.sin L))
  let C:=max 0 (max V T)
  have ac:V≤C:=(le_max_left V T).trans (le_max_right ..)
  have vc:T≤C:=(le_max_right V T).trans (le_max_right ..)
  exact ⟨C,le_max_left ..,fun {_} q e s=>(param_upper H0 q e s).trans ac,fun {_} q e s=>(neg_le_neg vc).trans (param_lower L0 q e s)⟩
private theorem forceLarge {N:ℕ}{p:Region}{A B δ t C:ℝ}{w:Point N}(hL:lower p<A)(hR:B<upper p)(hd:δ∈Set.Icc A B)
    (hC:0≤C)(up:∀{q},allowed p q→q≤upper p-bandMargin p A B→∀s,radK p s q≤C)
    (lo:∀{q},allowed p q→lower p+bandMargin p A B≤q→∀s,-C≤radK p s q)(ht:t∈Set.Icc 0 1)(S:State p t δ w)(i:Fin N):
    ((N:ℝ)*C<rpart w i→bandMargin p A B≤apart w i-δ/2) ∧ ((N:ℝ)*C< -rpart w i→bandMargin p A B≤ -(apart w i-δ/2)):=by
  have G:=margin_on hL hR;have CN:0≤(N:ℝ)*C:=by positivity
  constructor
  · intro r;by_contra! h
    have bnd(j:Fin N):radK p (rpart w i-rpart w j) (apart w i+apart w j)≤C:=up (halfOk S i j) (by linarith [(angles S j).2,hd.2,G.2.1]) _
    have E:=sum_le_sum (s:=univ) (fun j _=>bnd j);simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
    rw [radialEq S i] at r;linarith [(mul_le_mul_of_nonneg_left E ht.1).trans (mul_le_of_le_one_left CN ht.2)]
  · intro r;by_contra! h
    have bnd(j:Fin N): -C≤radK p (rpart w i-rpart w j) (apart w i+apart w j):=lo (halfOk S i j) (by linarith [(angles S j).1,hd.1,G.2.2]) _
    have E:=sum_le_sum (s:=univ) (fun j _=>bnd j);simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at E
    rw [radialEq S i] at r;nlinarith [mul_le_mul_of_nonneg_left E ht.1,mul_le_of_le_one_left CN ht.2]
theorem radialBoundOn (N:ℕ)(p:Region){A B:ℝ}(hL:lower p<A)(hR:B<upper p)(hAB:A≤B):
    ∃R:ℝ,0≤R ∧ ∀{t δ:ℝ}{w:Point N},t∈Set.Icc 0 1→δ∈Set.Icc A B→State p t δ w→∀i,|rpart w i|≤R:=by
  obtain ⟨C,hC,up,lo⟩:=bandCaps hL hR hAB
  have bp:0<bandMargin p A B:=(margin_on hL hR).1
  let ε:=bandMargin p A B/(2*((N:ℝ)+1))
  have ep:0<ε:=by dsimp [ε];positivity
  have small:(N:ℝ)*ε<bandMargin p A B:=by dsimp [ε];rw [←mul_div_assoc,div_lt_iff₀ (by positivity)];nlinarith [mul_nonneg (Nat.cast_nonneg N:(0:ℝ)≤N) bp.le]
  obtain ⟨D,d,tail⟩:=phase_tail p ep
  refine ⟨(N:ℝ)*C+N*D,by positivity,?_⟩;intro t δ w ht hd S
  have row(i:Fin N):apart w i-δ/2+t*∑j,splitEdge p w i j=0:=by
    unfold splitEdge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];exact angleEq S i
  have anti(i j:Fin N):splitEdge p w i j= -splitEdge p w j i:=by
    have rev:signI i j= -signI j i:=by unfold signI;ring
    unfold splitEdge;rw [rev,add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),phase_odd (halfOk S i j)];ring
  have T(i j:Fin N)(h:D≤rpart w i-rpart w j): -ε≤splitEdge p w i j:=by
    have sb: -1≤signI i j:=by unfold signI;split_ifs <;>norm_num
    unfold splitEdge;linarith [tail _ h _ (halfOk S i j),mul_le_mul_of_nonneg_left sb Real.pi_pos.le]
  have U:=one_sided_cap (r:=rpart w) (φ:=fun i=>apart w i-δ/2) d bp ep.le small ht.1 ht.2 row anti (fun i=>(forceLarge hL hR hd hC up lo ht S i).1) T
  have V:=one_sided_cap (r:=fun i=> -rpart w i) (φ:=fun i=> -(apart w i-δ/2)) (f:=fun i j=> -splitEdge p w i j) d bp ep.le small ht.1 ht.2
    (fun i=>by rw [sum_neg_distrib];linear_combination -(row i)) (fun i j=>by linarith [anti i j])
    (fun i=>(forceLarge hL hR hd hC up lo ht S i).2) (fun i j h=>by rw [anti i j,neg_neg];exact T j i (by linarith))
  intro i;exact abs_le.mpr ⟨by linarith [V i],U i⟩
theorem radialBound (N:ℕ)(p:Split){η:ℝ}(hη:allowed p η):
    ∃R:ℝ,0≤R ∧ ∀{t δ:ℝ}{w:Point N},t∈Set.Icc 0 1→δ∈Set.Icc (lowTarget η) (highTarget η)→State p t δ w→∀i,|rpart w i|≤R:=
  radialBoundOn N p (lt_min (bounds p).1 hη.1) (max_lt (bounds p).2 hη.2) ((min_le_left 0 η).trans (le_max_left 0 η))
#print axioms radialBoundOn
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic

