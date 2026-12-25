import AdS4CFT3.TwistedFlavorSplitResponse
import AdS4CFT3.TwistedFlavorMagneticShift
/-! # The SU(2) flux shift is the split logarithmic force of the true vacuum
Keep the original positive weights at the physical gauge holonomies and
fluxes. All half-fugacity norms cancel in this *relative* response; no
continuum manipulation of the chiral poles is needed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic Physical RadialBethe
open AdS4CFT3.TwistedCircleProduct AdS4CFT3.TwistedChiralFactor AdS4CFT3.TwistedABJMMatter
open scoped Topology
def physicalSplits (p:Region)(η:ℝ):Fin 4→ℝ:=
  ![Real.pi/2+η+p.α,Real.pi/2+η-p.α,Real.pi/2-η+p.β,Real.pi/2-η-p.β]
theorem physicalSplits_y (p:Region)(η:ℝ):physicalY (physicalSplits p η)=fug (fullMass p η):=by
  obtain ⟨a,b,c,d⟩:=chargeEntries p η;funext i;fin_cases i;exacts [a.symm,b.symm,c.symm,d.symm]
def splitFlux (n:Fin 4→ℤ)(m:ℤ):Fin 4→ℤ:=![n 0+m,n 1-m,n 2,n 3]
theorem splitFlux_preserves (n:Fin 4→ℤ)(m:ℤ):∑i,splitFlux n m i=∑i,n i:=by simp [Fin.sum_univ_four,splitFlux]
def flipRatio (F:Fin 4→ℝ)(v:ℂ):ℂ:=weight (v+liftΔ F 1)/weight (v+liftΔ F 0)
theorem split_factor {F:Fin 4→ℝ}{v:ℂ}(h:Reg (liftΔ F) v)(n:Fin 4→ℤ)(d m:ℤ):
    matter d (splitFlux n m) (liftΔ F) v=(flipRatio F v)^m*matter d n (liftΔ F) v:=by
  change factor d (n 0+m) _*factor d (n 1-m) _*factor (-d) (n 2) _*factor (-d) (n 3) _=_
  unfold matter flipRatio
  rw [show n 1-m=n 1+(-m) by ring,chiral_shift h.1,chiral_shift h.2.1,div_zpow,zpow_neg,neg_neg]
  simp only [div_eq_mul_inv];ring
theorem split_ratio_eq {N:ℕ}{F:Fin 4→ℝ}{z:Point N}(R:regularFour (physicalY F) (hol z))(q:Fin N→Fin N→ℤ)(n:Fin 4→ℤ)(m:ℤ):
    chirals F q (splitFlux n m) z/chirals F q n z=(∏i,∏j,flipRatio F (gaugeDif z i j))^m:=by
  apply (div_eq_iff (chirals_nz R q n)).mpr
  unfold chirals
  have reg(i j):Reg (liftΔ F) (gaugeDif z i j):=matter_regular (by rw [inv_fug_gauge];exact R i j)
  simp only [split_factor (reg _ _) n _ m,Finset.prod_mul_distrib,Finset.prod_zpow]
theorem node_of_fug (u:ℂ):1-fugacity u=node u.re (-u.im):=by
  unfold fugacity node;congr 1
  rw [phase_exp,Strip.phaseM,Strip.imShift,Complex.ofReal_exp,←Complex.exp_add]
  congr 1;apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im]
theorem log_ring_weight {u:ℂ}(H:AdS4CFT3.TwistedCircleProduct.regular u):Real.log ‖weight u‖= -u.im/2+realLog u.re (-u.im):=by
  have h:1-fugacity u≠0:=by intro e;exact off_poles H (by simp [weight,e])
  rw [weight,norm_div,Real.log_div (norm_ne_zero_iff.mpr (half_ne _)) (norm_ne_zero_iff.mpr h),half,Complex.norm_exp,Real.log_exp,node_of_fug]
  simp only [realLog,Complex.div_ofNat_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub];ring
theorem mirror_log (x t:ℝ):realLog (2*Real.pi-x) t=realLog x t:=by
  have s:‖node (2*Real.pi-x) t‖^2=‖node x t‖^2:=by rw [node_square,node_square];simp [Real.cos_sub]
  have n:‖node (2*Real.pi-x) t‖=‖node x t‖:=by nlinarith [norm_nonneg (node (2*Real.pi-x) t),norm_nonneg (node x t)]
  simp only [realLog,n]
theorem diff_inside {a b:ℝ}(A:a∈Ioo 0 (2*Real.pi))(B:b∈Ioo 0 (2*Real.pi))(t:ℝ):
    realLog a t-realLog b t=realLog a (-|t|)-realLog b (-|t|):=by
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h,neg_neg]
  · rw [abs_of_nonneg h]
    have nz {x:ℝ}(h:x∈Ioo 0 (2*Real.pi)):= (Complex.mem_slitPlane_iff_arg.mp (nSlit_public h (-t))).2
    rw [real_log_reflection (nz A),real_log_reflection (nz B)];ring
theorem gauge_parts {N:ℕ}{p:Region}{t η:ℝ}{w:Point N}(S:Baryonic.State p t η w)(k:ℕ)(i j:Fin N):
    (gaugeDif (physicalPoint k η w) i j).re=apart w i+apart w j-η ∧ (gaugeDif (physicalPoint k η w) i j).im=rpart w j-rpart w i:=by
  change (-Complex.I*(w (low i)+levelShift k-Strip.imShift (η/2))-(-Complex.I*(w (high j)+levelShift k- -Strip.imShift (η/2)))).re=_ ∧
    (-Complex.I*(w (low i)+levelShift k-Strip.imShift (η/2))-(-Complex.I*(w (high j)+levelShift k- -Strip.imShift (η/2)))).im=_
  rw [Baryonic.highEq S j];simp [apart,rpart,bar,period,Strip.imShift,Complex.mul_re,Complex.mul_im];constructor <;>ring
theorem split_state_reg {N k:ℕ}{p:Region}{η:ℝ}{w:Point N}(hk:0<k)(S:Baryonic.State p (levelTime k hk) η w):
    regularFour (physicalY (physicalSplits p η)) (hol (physicalPoint k η w)):=by
  let F:=physicalSplits p η
  have eq:=Baryonic.physical_equations hk S
  obtain ⟨x,xp,xh⟩:=Baryonic.positiveHandle hk S
  rw [←physicalSplits_y] at xh eq
  have nz:fourHandle k 1 (physicalY F) (hol (physicalPoint k η w))≠0:=by change fourHandle k 1 (physicalY (physicalSplits p η)) _≠0;rw [xh];exact Complex.ofReal_ne_zero.mpr xp.ne'
  exact (activeConsequences (fun i=>Complex.exp_ne_zero _) (fun _=>Complex.exp_ne_zero _) nz eq).1
theorem flip_log {N k:ℕ}{p:Region}{η:ℝ}{w:Point N}(hk:0<k)(S:Baryonic.State p (levelTime k hk) η w)(i j:Fin N):
    Real.log ‖flipRatio (physicalSplits p η) (gaugeDif (physicalPoint k η w) i j)‖=
      -alphaSlope p (orderedGap (rpart w) i j) (apart w i+apart w j):=by
  let q:=apart w i+apart w j;let v:=gaugeDif (physicalPoint k η w) i j
  let F:=physicalSplits p η;let Z:=hol (physicalPoint k η w)
  have Q:=Baryonic.halfOk S i j;have U:=phase_window Q
  have R:regularFour (physicalY F) Z:=split_state_reg hk S
  have L:Reg (liftΔ F) v:=matter_regular (by change Abelian.reg (physicalY F) (fugacity (gaugeDif (physicalPoint k η w) i j))⁻¹;rw [inv_fug_gauge];exact R i j)
  have part:=gauge_parts S k i j
  have X:(v+liftΔ F 0).re=2*Real.pi-aMinus p q:=by change v.re+(Real.pi/2+η+p.α)=_;have vr:v.re=q-η:=part.1;rw [vr];unfold aMinus;ring
  have Y:(v+liftΔ F 1).re=2*Real.pi-aPlus p q:=by change v.re+(Real.pi/2+η-p.α)=_;have vr:v.re=q-η:=part.1;rw [vr];unfold aPlus;ring
  have I'(l:Fin 4):(v+liftΔ F l).im=v.im:=by simp [liftΔ]
  change Real.log ‖flipRatio F v‖=_
  rw [flipRatio,norm_div,Real.log_div (norm_ne_zero_iff.mpr (off_poles L.2.1)) (norm_ne_zero_iff.mpr (off_poles L.1)),log_ring_weight L.1,log_ring_weight L.2.1,
    X,Y,I',I',mirror_log,mirror_log]
  have t:=diff_inside U.2.2.2 U.2.2.1 (-v.im)
  change realLog (aPlus p q) _-realLog (aMinus p q) _=_ at t
  have gap:orderedGap (rpart w) i j=|v.im|:=by have vi:v.im=rpart w j-rpart w i:=part.2;rw [ordered_dist (strict_order hk S).antitone,vi,abs_sub_comm]
  rw [abs_neg] at t;unfold alphaSlope;rw [gap];change _= -(realLog (aMinus p q) _-realLog (aPlus p q) _);linarith
#print axioms split_ratio_eq
#print axioms flip_log
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
