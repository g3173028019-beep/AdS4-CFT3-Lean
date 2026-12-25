import AdS4CFT3.TwistedFlavorStiffFloor
import AdS4CFT3.TwistedFlavorSplitTangent
/-! # Individual chiral curvatures and a uniform positive total
The singular wall modes are allowed to grow without a cutoff. On every
compact subset of the strictly split flavor simplex, the full angular
Hessian controls exp(−s) uniformly in the actual admissible angle. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Chamber Chamber.Homotopy Independent RadialBethe
open scoped Topology
def polyDen (r θ:ℝ):ℝ:=1+r^2-2*r*cos θ
def shapeK (r θ:ℝ):ℝ:=sin θ/polyDen r θ
theorem chiral_log_deriv {θ:ℝ}(h:θ∈Ioo 0 (2*π))(t:ℝ):
    HasDerivAt (fun x=>realLog x t) (-(exp t)*shapeK (exp t) θ) θ:=by
  let r:=exp t
  have H:HasDerivAt (polyDen r) (2*r*sin θ) θ:=by
    exact (((Real.hasDerivAt_cos θ).const_mul (2*r)).const_sub (1+r^2)).congr_deriv (by ring)
  have nz:‖node θ t‖≠0:=norm_ne_zero_iff.mpr (Complex.mem_slitPlane_iff_arg.mp (nSlit_public h t)).2
  have eq:‖node θ t‖^2=polyDen r θ:=node_square θ t
  have nd:polyDen r θ≠0:=eq ▸ pow_ne_zero 2 nz
  have F:(fun x:ℝ=>realLog x t)=(fun x=> -Real.log (polyDen r x)/2):=by
    funext x;rw [show polyDen r x=‖node x t‖^2 from (node_square x t).symm,Real.log_pow];unfold realLog;norm_num;ring
  rw [F];apply (((H.log nd).neg).div_const 2).congr_deriv;unfold shapeK;change _= -r*(sin θ/polyDen r θ);ring
theorem rad_q_deriv {p:Region}{q:ℝ}(h:Independent.allowed p q)(s:ℝ):
    HasDerivAt (radK p s) (Vcurv p q s) q:=by
  let I:=Complex.I
  have d:HasDerivAt (fun z:ℂ=>logChi p ((s:ℂ)-z*I)) (coeff p (sa s q)*(-I)) (q:ℂ):=by
    apply ((log_deriv (sa_window h s)).comp (q:ℂ) (((hasDerivAt_id' (q:ℂ)).mul_const I).const_sub (s:ℂ))).congr_deriv;ring
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt q d.comp_ofReal).neg.congr_deriv
  change -((coeff p (sa s q)*(-Complex.I)).re)= -((coeff p (sa s q)).im)
  simp [Complex.mul_re]
theorem shape_sum {p:Region}{q:ℝ}(h:Independent.allowed p q)(s:ℝ):
    exp (-s)*channels p q (shapeK (exp (-s)))=Vcurv p q s:=by
  let r:=exp (-s)
  have der(f:ℝ→ℝ)(d:HasDerivAt f (-1) q)(H:f q∈Ioo 0 (2*π)):
      HasDerivAt (fun x=>realLog (f x) (-s)) (r*shapeK r (f q)) q:=by
    apply ((chiral_log_deriv H (-s)).comp q d).congr_deriv;dsimp [r];ring
  have cp:HasDerivAt (cPlus p) (-1) q:=((hasDerivAt_id' q).const_sub (π/2)).add_const _
  have cm:HasDerivAt (cMinus p) (-1) q:=((hasDerivAt_id' q).const_sub (π/2)).sub_const _
  have am:HasDerivAt (aMinus p) (-1) q:=((hasDerivAt_id' q).const_sub (3*π/2)).sub_const _
  have ap:HasDerivAt (aPlus p) (-1) q:=((hasDerivAt_id' q).const_sub (3*π/2)).add_const _
  obtain ⟨A,B,C,D⟩:=phase_window h
  have H:HasDerivAt (fun x=>channels p x (fun θ=>realLog θ (-s))) (r*channels p q (shapeK r)) q:=by
    apply ((((der _ cp A).add (der _ cm B)).sub (der _ am C)).sub (der _ ap D)).congr_deriv
    unfold channels;ring
  have eq:(fun x=>channels p x (fun θ=>realLog θ (-s)))=ᶠ[𝓝 q] radK p s:=by
    filter_upwards [isOpen_Ioo.mem_nhds h] with x hx;exact modulus_force hx s
  exact (H.congr_of_eventuallyEq eq.symm).unique (rad_q_deriv h s)
def safe (δ:ℝ)(p:Region):Prop:=δ≤p.α ∧ δ≤p.β ∧ p.α+p.β≤π-δ
def stiffC (δ:ℝ):ℝ:=sin δ*(2*sin (δ/2)^2)*sin δ^2/70
theorem stiffC_pos {δ:ℝ}(d:0<δ)(u:δ<π/2):0<stiffC δ:=by
  have l:=Real.sin_pos_of_pos_of_lt_pi d (by linarith [Real.pi_pos]);have m:=Real.sin_pos_of_pos_of_lt_pi (by linarith:0<δ/2) (by linarith [Real.pi_pos]:δ/2<π)
  unfold stiffC;positivity
private theorem cos_abs_bound {δ u:ℝ}(d:0<δ)(h:u∈Icc δ (π-δ)):|cos u|≤cos δ:=by
  have C:=Real.strictAntiOn_cos.antitoneOn (show δ∈Icc 0 π from ⟨d.le,by linarith [h.1,h.2]⟩) (show u∈Icc 0 π from ⟨d.le.trans h.1,by linarith [h.2]⟩) h.1
  have D:=Real.strictAntiOn_cos.antitoneOn (show u∈Icc 0 π from ⟨d.le.trans h.1,by linarith [h.2]⟩) (show π-δ∈Icc 0 π from ⟨by linarith [h.1,h.2],by linarith⟩) h.2
  simp only [Real.cos_pi_sub] at D;exact abs_le.mpr ⟨by linarith,C⟩
private theorem cos_sym_floor {u z:ℝ}(z0:0≤z)(zu:z≤π)(h:|u|≤z):cos z≤cos u:=by
  have co:=Real.strictAntiOn_cos.antitoneOn (show |u|∈Icc 0 π from ⟨abs_nonneg _,h.trans zu⟩) (show z∈Icc 0 π from ⟨z0,zu⟩) h
  simpa only [Real.cos_abs] using co
theorem safe_shape_floor {δ:ℝ}(d:0<δ)(du:δ<π/2){p:Region}(hp:safe δ p){q s:ℝ}(hq:Independent.allowed p q)(hs:0≤s):
    stiffC δ≤channels p q (shapeK (exp (-s))):=by
  have c0:0≤cos δ:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],du.le⟩
  have sd:0<sin δ:=Real.sin_pos_of_pos_of_lt_pi d (by linarith [Real.pi_pos])
  have sh:0<sin (δ/2):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have a':|a p|≤cos δ:=cos_abs_bound d ⟨hp.1,by linarith [hp.2.2,p.β0]⟩
  have b':|b p|≤cos δ:=cos_abs_bound d ⟨hp.2.1,by linarith [hp.2.2,p.α0]⟩
  have m:sin δ^2≤1+a p*b p:=by
    have H:=mul_le_mul a' b' (abs_nonneg _) c0
    rw [←abs_mul] at H;nlinarith only [(abs_le.mp H).1,Real.sin_sq_add_cos_sq δ]
  have u:sin δ≤cos q:=by
    have lo:=hq.1;have hi:=hq.2;unfold lower at lo;unfold upper at hi
    have Z:=cos_sym_floor (z:=π/2-δ) (by linarith) (by linarith [Real.pi_pos]) (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2.1]⟩:|q|≤π/2-δ)
    simpa only [Real.cos_pi_div_two_sub] using Z
  have G(x:ℝ)(v:|x|≤(π-δ)/2):sin (δ/2)≤cos x:=by
    have C:=cos_sym_floor (z:=(π-δ)/2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) v
    rwa [show (π-δ)/2=π/2-δ/2 by ring,Real.cos_pi_div_two_sub] at C
  have l:=G ((p.α+p.β)/2) (abs_le.mpr ⟨by linarith [p.α0,p.β0,Real.pi_pos],by linarith [hp.2.2]⟩)
  have r:=G ((p.α-p.β)/2) (abs_le.mpr ⟨by linarith [hp.2.2,p.α0],by linarith [hp.2.2,p.β0]⟩)
  have aB:2*sin (δ/2)^2≤a p+b p:=by
    rw [a,b,Real.cos_add_cos];nlinarith only [mul_le_mul l r sh.le (sh.le.trans l)]
  have floor:=genuine_curv_floor hq (sq_nonneg (sin δ)) (by nlinarith [Real.sin_sq_add_cos_sq δ,sq_nonneg (cos δ)]) m hs
  rw [←shape_sum hq s] at floor
  have cf:stiffC δ≤cos q*(a p+b p)*(sin δ)^2/70:=by
    unfold stiffC;exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul u aB (by positivity) (sd.le.trans u)) (sq_nonneg _)) (by norm_num)
  have E:0<exp (-s):=exp_pos _
  exact le_of_mul_le_mul_left (calc exp (-s)*stiffC δ≤exp (-s)*(cos q*(a p+b p)*sin δ^2/70):=mul_le_mul_of_nonneg_left cf E.le
                                    _≤_:=by simpa only [mul_comm _ (exp (-s))] using floor) E
#print axioms safe_shape_floor
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
