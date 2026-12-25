import AdS4CFT3.TwistedHomotopyCap
/-! # Uniform angular clearance of true zeros on positive-time subintervals
The bounded radial equations and the one-sided estimates on off-diagonal
terms force the divergent diagonal strictly away from both angular walls.
This estimate is required only for t≥δ>0. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Filter Set
open scoped Topology
private theorem self_control {N:ℕ}{r a:Fin N→ℝ}{δ t R:ℝ}(hd:0<δ)(ht:δ≤t)(hR:0≤R)(b:∀i,r i≤R)
    (ha:∀i,a i∈Set.Ioo (-(Real.pi/4)) (Real.pi/4))(eq:∀i,r i=t*(∑j,A (r i-r j) (a i+a j)))
    (i:Fin N)(hi:Real.pi/8≤a i):A 0 (2*a i)≤R/δ+(N:ℝ)*cap:=by
  have hl(j:Fin N): -cap≤A (r i-r j) (a i+a j):=by
    apply A_floor
    · constructor <;>linarith [(ha i).1,(ha i).2,(ha j).1,(ha j).2]
    · linarith [(ha j).1,Real.pi_pos]
  have V:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>A (r i-r j) (a i+a j)+cap)
    (fun j _=>by linarith [hl j]) (Finset.mem_univ i)
  simp only [sub_self,←two_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  have hsum:(∑j,A (r i-r j) (a i+a j))≤R/t:=by apply (le_div_iff₀ (hd.trans_le ht)).mpr;rw [mul_comm,←eq i];exact b i
  have hdiv:R/t≤R/δ:=div_le_div_of_nonneg_left hR hd ht
  linarith [cap_nonneg]
private theorem wall_threshold (M:ℝ):∃b:ℝ,Real.pi/8≤b ∧ b<Real.pi/4 ∧ ∀x∈Set.Ioo b (Real.pi/4),M<A 0 (2*x):=by
  have e:∀ᶠ x in 𝓝[<] (Real.pi/4),M<A 0 (2*x):=diagonal_diverges.eventually (eventually_gt_atTop M)
  obtain ⟨v,hv,S⟩:=Metric.mem_nhdsWithin_iff.mp e
  let b:=max (Real.pi/8) (Real.pi/4-v)
  refine ⟨b,le_max_left ..,max_lt (by linarith [Real.pi_pos]) (by linarith),?_⟩
  intro x hx;apply S
  refine ⟨?_,hx.2⟩;rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith [hx.2])]
  have he:Real.pi/4-v≤b:=le_max_right ..;linarith [hx.1]
theorem uniform_angular_clearance (N:ℕ){δ:ℝ}(hd:0<δ):
    ∃b:ℝ,0≤b ∧ b<Real.pi/4 ∧ ∀{t:ℝ}{w:Point N},t∈Set.Icc δ 1→State t w→∀i,|apart w i|≤b:=by
  obtain ⟨R,hR,bnd⟩:=finite_radial_bound N
  obtain ⟨b,b0,b1,thr⟩:=wall_threshold (R/δ+(N:ℝ)*cap)
  refine ⟨b,by linarith [Real.pi_pos],b1,?_⟩
  intro t w h S i
  have rb:=bnd (t:=t) (w:=w) ⟨hd.le.trans h.1,h.2⟩ S
  have nr(j:Fin N): -rpart w j=t*(∑l,A (-rpart w j- -rpart w l) (-apart w j+ -apart w l)):=by
    have e(l:Fin N):A (-rpart w j- -rpart w l) (-apart w j+ -apart w l)= -A (rpart w j-rpart w l) (apart w j+apart w l):=by
      rw [show -rpart w j- -rpart w l= -(rpart w j-rpart w l) by ring,show -apart w j+ -apart w l= -(apart w j+apart w l) by ring,A_even,A_odd]
    simp_rw [e,sum_neg_distrib];linear_combination -(real_eq S j)
  apply abs_le.mpr;constructor
  · by_contra! bad
    have Q:=self_control (r:=fun i=> -rpart w i) (a:=fun i=> -apart w i) hd h.1 hR (fun j=>by linarith [(abs_le.mp (rb j)).1])
      (fun j=>⟨by linarith [(angles S j).2],by linarith [(angles S j).1]⟩) nr i (by linarith)
    have H:=thr (-apart w i) ⟨by linarith,by linarith [(angles S i).1]⟩;linarith
  · by_contra! bad
    have Q:=self_control hd h.1 hR (fun j=>(abs_le.mp (rb j)).2) (angles S) (real_eq S) i (by linarith)
    linarith [thr (apart w i) ⟨bad,(angles S i).2⟩]
#print axioms uniform_angular_clearance
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
