import AdS4CFT3.TwistedFlavorRadial
/-! # The split chiral poles repel all fixed-rank physical homotopy zeros
Near the positive angular boundary, it is the *translated* diagonal force
A(0,2a+m), not the unshifted A(0,2a), that diverges. The other member of the
pair and all off-diagonal forces are uniformly bounded from below there.
No clearance at vanishing homotopy time, or uniformity as the flavor
parameter approaches the end of its physical interval, is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Filter Set Chamber Chamber.Homotopy
open scoped Topology
private theorem pole_control {N:ℕ}{m:ℝ}(hp:0≤m)(hm:m<Real.pi/2){r a:Fin N→ℝ}{δ t R:ℝ}
    (hd:0<δ)(ht:δ≤t)(hR:0≤R)(b:∀i,r i≤R)(ha:∀i,a i∈Set.Ioo (-height m) (height m))
    (eq:∀i,r i=t*(∑j,forceA m (r i-r j) (a i+a j)))(i:Fin N)(hi:height m/2≤a i):
    A 0 (2*a i+m)≤2*(R/δ+(N:ℝ)*radialCap m)+radialCap m:=by
  have half:2*height m+m=Real.pi/2:=by unfold height;ring
  have hgt:0<height m:=by unfold height;linarith
  have lo(j:Fin N): -radialCap m≤A (r i-r j) (a i+a j-m) ∧ -radialCap m≤A (r i-r j) (a i+a j+m):=by
    obtain ⟨v,u⟩:=shifted_angles hp (ha i) (ha j)
    have e: -height m<a j:=(ha j).1
    exact ⟨lowerA hp hm v (by unfold capAngle;linarith),lowerA hp hm u (by unfold capAngle;linarith)⟩
  have hl(j:Fin N):0≤forceA m (r i-r j) (a i+a j)+radialCap m:=by unfold forceA;linarith [(lo j).1,(lo j).2]
  have V:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>forceA m (r i-r j) (a i+a j)+radialCap m)
    (fun j _=>hl j) (Finset.mem_univ i)
  simp only [sub_self,←two_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  have hsum:(∑j,forceA m (r i-r j) (a i+a j))≤R/t:=by apply (le_div_iff₀ (hd.trans_le ht)).mpr;rw [mul_comm,←eq i];exact b i
  have hdiv:R/t≤R/δ:=div_le_div_of_nonneg_left hR hd ht
  have y:= (lo i).1;rw [sub_self,←two_mul] at y
  unfold forceA at V hsum;linarith [cap_pos hp hm]
private theorem cutoff {m:ℝ}(hm:m<Real.pi/2)(M:ℝ):∃b:ℝ,height m/2≤b ∧ b<height m ∧ ∀x∈Set.Ioo b (height m),M<A 0 (2*x+m):=by
  have hgt:0<height m:=by unfold height;linarith
  have half:height m+m/2=Real.pi/4:=by unfold height;ring
  have e:∀ᶠ x in 𝓝[<] (Real.pi/4),M<A 0 (2*x):=diagonal_diverges.eventually (eventually_gt_atTop M)
  obtain ⟨v,hv,S⟩:=Metric.mem_nhdsWithin_iff.mp e
  let b:=max (height m/2) (height m-v)
  refine ⟨b,le_max_left ..,max_lt (by linarith) (by linarith),?_⟩
  intro x hx
  rw [show 2*x+m=2*(x+m/2) by ring]
  apply S;refine ⟨?_,by change x+m/2<Real.pi/4;linarith [hx.2]⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith [hx.2])]
  have he:height m-v≤b:=le_max_right ..;linarith [hx.1]
theorem angularClearance (N:ℕ){m δ:ℝ}(hp:0≤m)(hm:m<Real.pi/2)(hd:0<δ):
    ∃b:ℝ,0≤b ∧ b<height m ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc δ 1→mState m t w→∀i,|apart w i|≤b:=by
  obtain ⟨R,hR,bnd⟩:=radialBound N hp hm
  obtain ⟨b,b0,b1,thr⟩:=cutoff hm (2*(R/δ+(N:ℝ)*radialCap m)+radialCap m)
  have hgt:0<height m:=by unfold height;linarith
  refine ⟨b,by linarith,b1,?_⟩;intro t w h S i
  have rb:=bnd (t:=t) (w:=w) ⟨hd.le.trans h.1,h.2⟩ S
  have nr(j:Fin N): -rpart w j=t*(∑l,forceA m (-rpart w j- -rpart w l) (-apart w j+ -apart w l)):=by
    have e(l:Fin N):forceA m (-rpart w j- -rpart w l) (-apart w j+ -apart w l)= -forceA m (rpart w j-rpart w l) (apart w j+apart w l):=by
      rw [show -rpart w j- -rpart w l= -(rpart w j-rpart w l) by ring,show -apart w j+ -apart w l= -(apart w j+apart w l) by ring,forceA_even,forceA_odd]
    simp_rw [e,sum_neg_distrib];linear_combination -(stateRadial hp S j)
  apply abs_le.mpr;constructor
  · by_contra! bad
    have Q:=pole_control hp hm (r:=fun i=> -rpart w i) (a:=fun i=> -apart w i) hd h.1 hR (fun j=>by linarith [(abs_le.mp (rb j)).1])
      (fun j=>⟨by linarith [(stateAngles hp S j).2],by linarith [(stateAngles hp S j).1]⟩) nr i (by linarith)
    have H:=thr (-apart w i) ⟨by linarith,by linarith [(stateAngles hp S i).1]⟩;linarith
  · by_contra! bad
    have Q:=pole_control hp hm hd h.1 hR (fun j=>(abs_le.mp (rb j)).2) (stateAngles hp S) (stateRadial hp S) i (by linarith)
    linarith [thr (apart w i) ⟨bad,(stateAngles hp S i).2⟩]
#print axioms angularClearance
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

