import AdS4CFT3.TwistedFlavorPrincipal
import AdS4CFT3.TwistedDilogAngle
/-! # Exact principal-dilog interaction for all four positive chemical potentials
The canonical pair potential is normalized by actual radial dilogarithms,
rather than by an arbitrary integration constant. Its two real first
derivatives are the original Bethe forces. The common strictly signed
complex secant proves the convex radial and concave angular tangent bounds. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Set Chamber Chamber.Homotopy Independent RadialBethe
def V (p:Region)(s q:ℝ):ℝ:=channels p q (fun θ=>radial θ (-s))
def chemical (p:Region)(η:ℝ):Charges:=⟨Real.pi/2+η+p.α,Real.pi/2+η-p.α,Real.pi/2-η+p.β,Real.pi/2-η-p.β⟩
theorem physical_bare (p:Region)(η q t:ℝ):bare (chemical p η) (η-q) t=V p (-t) q:=by
  unfold bare four chemical V channels cPlus cMinus aMinus aPlus
  simp only [neg_neg];try dsimp only
  rw [show η-q+(Real.pi/2-η+p.β)=Real.pi/2-q+p.β by ring,
    show η-q+(Real.pi/2-η-p.β)=Real.pi/2-q-p.β by ring,
    show η-q+(2*Real.pi-(Real.pi/2+η+p.α))=3*Real.pi/2-q-p.α by ring,
    show η-q+(2*Real.pi-(Real.pi/2+η-p.α))=3*Real.pi/2-q+p.α by ring]
theorem V_t {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):HasDerivAt (fun x=>V p x q) (phK p s q-Real.pi) s:=by
  obtain ⟨A,B,C,D⟩:=phase_window h
  have der{θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):HasDerivAt (fun x:ℝ=>radial θ (-x)) (-logSlope θ (-s)) s:=by
    simpa only [Function.comp_def,mul_neg,mul_one] using (radial_t H (-s)).comp s (hasDerivAt_id' s).neg
  have E:=(((der A).add (der B)).sub (der C)).sub (der D)
  exact E.congr_deriv (by have e:=phase_force h s;unfold channels at e;linarith)
theorem V_q {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):HasDerivAt (V p s) (-radK p s q) q:=by
  obtain ⟨A,B,C,D⟩:=phase_window h
  have chain (f:ℝ→ℝ)(d:HasDerivAt f (-1) q)(H:f q∈Ioo 0 (2*Real.pi)):
      HasDerivAt (fun x=>radial (f x) (-s)) (-realLog (f q) (-s)) q:=by
    simpa only [Function.comp_def,mul_neg,mul_one] using (radial_angle H (-s)).comp q d
  have cp:HasDerivAt (cPlus p) (-1) q:=((hasDerivAt_id' q).const_sub (Real.pi/2)).add_const _
  have cm:HasDerivAt (cMinus p) (-1) q:=((hasDerivAt_id' q).const_sub (Real.pi/2)).sub_const _
  have am:HasDerivAt (aMinus p) (-1) q:=((hasDerivAt_id' q).const_sub (3*Real.pi/2)).sub_const _
  have ap:HasDerivAt (aPlus p) (-1) q:=((hasDerivAt_id' q).const_sub (3*Real.pi/2)).add_const _
  have E:=(((chain _ cp A).add (chain _ cm B)).sub (chain _ am C)).sub (chain _ ap D)
  exact E.congr_deriv (by have e:=modulus_force h s;unfold channels at e;linarith)
/-- Unwrapped radial branch in the full four-chemical-potential problem. -/
theorem bare_branch {p:Region}{q:ℝ}(h:allowed p q)(η t:ℝ):
    bare (chemical p η) (η-q) t=V p |t| q+2*Real.pi*max t 0:=by
  rw [physical_bare];rcases le_or_gt t 0 with m|m
  · rw [abs_of_nonpos m,max_eq_right m,mul_zero,add_zero]
  rw [abs_of_nonneg m.le,max_eq_left m.le]
  obtain ⟨A,B,C,D⟩:=phase_window h
  have eq{θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):radial θ t=radial θ (-t)+(Real.pi-θ)*t:=by
    rw [continued_branch H.1 H.2 m.le,inside (neg_nonpos.mpr m.le)]
  change radial (cPlus p q) (- -t)+radial (cMinus p q) (- -t)-radial (aMinus p q) (- -t)-radial (aPlus p q) (- -t)=radial (cPlus p q) (-t)+radial (cMinus p q) (-t)-radial (aMinus p q) (-t)-radial (aPlus p q) (-t)+2*Real.pi*t
  rw [neg_neg,eq A,eq B,eq C,eq D]
  unfold cPlus cMinus aMinus aPlus;ring
theorem radial_mono {p:Region}{q:ℝ}(h:allowed p q):StrictMono (fun s=>phK p s q):=by
  intro x y lt
  have U:=secant (sa_window h x) (sa_window h y)
  have D:sa y q-sa x q=((y-x:ℝ):ℂ):=by unfold sa;push_cast;ring
  have E:=congrArg Complex.im U.1;rw [D,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add] at E
  unfold phK;have Z:=mul_pos U.2 (sub_pos.mpr lt);nlinarith
theorem angular_mono (p:Region)(s:ℝ):StrictMonoOn (radK p s) (Ioo (lower p) (upper p)):=by
  intro x hx y hy xy
  have U:=secant (sa_window (p:=p) hx s) (sa_window (p:=p) hy s)
  have D:sa s y-sa s x= -((y-x:ℝ):ℂ)*I:=by unfold sa;push_cast;ring
  have E:=congrArg Complex.re U.1;rw [D,Complex.sub_re] at E
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,neg_zero,sub_zero,zero_add,zero_sub] at E
  unfold radK;have Z:=mul_pos U.2 (sub_pos.mpr xy);nlinarith
theorem radial_tangent {p:Region}{q:ℝ}(h:allowed p q)(s t:ℝ):
    V p s q+(phK p s q-Real.pi)*(t-s)≤V p t q:=by
  exact ordered_tangent_support (U:=univ) inferInstance (fun x _=>V_t h x) (fun x _ y _ v=>sub_le_sub_right ((radial_mono h).monotone v) _) (mem_univ s) (mem_univ t)
theorem angular_tangent {p:Region}{q a:ℝ}(h:allowed p q)(b:allowed p a)(s:ℝ):
    V p s a≤V p s q-radK p s q*(a-q):=by
  have e:=ordered_tangent_support (f:=fun x=> -V p s x) (g:=radK p s) (U:=Ioo (lower p) (upper p)) inferInstance
    (fun x hx=>by simpa only [Pi.neg_def,neg_neg] using (V_q (p:=p) hx s).neg) (angular_mono p s).monotoneOn h b
  linarith
#print axioms bare_branch
#print axioms radial_tangent
#print axioms angular_tangent
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

