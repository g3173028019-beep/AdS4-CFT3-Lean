import AdS4CFT3.MellinFlatCutDictionary
import AdS4CFT3.MellinFlatHigherCuts
/-! # Crossing completion and the flat inverse image at order c_T^{-10/3}

At fixed nonforward 2→2 kinematics only the s-channel piece can have a
jump there. The inferred Mellin quantity here is its *highest flat symbol*,
not the complete finite-radius R|D⁶R⁴ amplitude. -/
namespace AdS4CFT3.MellinFlatHigherDictionary
open Real Complex Set Filter MellinFlatMatching MellinFlatSheets MellinFlatSymbol
open scoped Topology
noncomputable section
def N:ℝ:=π/231928233984
def weight {K:Type*}[Field K](η ζ u t v:K):=
  η^2*u^7+ζ/105*(63*u^7+8*t*v*u^5)
def piece (s t v η ζ:ℂ):ℂ:= -(N:ℂ)*s*t*v*weight η ζ (-s) t v*root (-s)
def all (s t v η ζ:ℂ):=piece s t v η ζ+piece t v s η ζ+piece v s t η ζ
theorem crossing (s t v η ζ:ℂ):all s t v η ζ=all t s v η ζ ∧ all s t v η ζ=all s v t η ζ:=by
  unfold all piece weight;constructor <;>ring
/-- Independent bosonic null-polarization tensor for crossing-covariant Mellin symbols. -/
def tensor {K:Type*}[CommRing K](s t v x y z:K):=(t*v*x+s*t*y+s*v*z)^2
def symM (s t v x y z η ζ:ℂ):ℂ:=(CS:ℂ)*tensor s t v x y z*
  (weight η ζ (-s) t v*root (-s)+weight η ζ (-t) v s*root (-t)+weight η ζ (-v) s t*root (-v))
theorem mellin_crossing (s t v x y z η ζ:ℂ):
    symM s t v x y z η ζ=symM t s v z y x η ζ ∧
    symM s t v x y z η ζ=symM s v t x z y η ζ:=by
  unfold symM tensor weight;constructor <;>ring
/-- Penedones directly sends the proposed crossing-related highest symbols
to the continuous 11d threshold amplitude; no division at zero polarization. -/
theorem inverse_flat (s t v x y z η ζ:ℂ):
    -(fluxSquare:ℂ)*s*t*v*symM s t v x y z η ζ=tensor s t v x y z*all s t v η ζ:=by
  have h:=congrArg (fun r:ℝ=>(r:ℂ)) weights.2
  change ((fluxSquare*CS:ℝ):ℂ)=(N:ℂ) at h;push_cast at h
  unfold symM all piece;rw [←h];ring
def coeff (u:ℂ)(η ζ t:ℝ):ℂ:= -(N:ℂ)*(-u)*t*(u-t)*weight (η:ℂ) ζ u t (u-t)
def reg (u:ℂ)(η ζ t:ℝ)(Q:ℂ→ℂ):=piece t (u-t) (-u) η ζ+piece (u-t) (-u) t η ζ+Q u
theorem split (u:ℂ)(η ζ t:ℝ)(Q:ℂ→ℂ):all (-u) t (u-t) η ζ+Q u=coeff u η ζ t*root u+reg u η ζ t Q:=by
  unfold all reg;rw [show piece (-u) t (u-t) η ζ=coeff u η ζ t*root u by simp [piece,coeff]];ring
set_option maxHeartbeats 700000 in
theorem regular {s t:ℝ}(hw: -s-t<0)(η ζ:ℝ){Q:ℂ→ℂ}(hq:ContinuousAt Q (-(s:ℂ))):
    ContinuousAt (fun u:ℂ=>reg u η ζ t Q) (-(s:ℂ)):=by
  have slit: -(-(s:ℂ)-(t:ℂ))∈Complex.slitPlane:=by apply Complex.mem_slitPlane_iff.2;left;simp;linarith
  have c:ContinuousAt (fun u:ℂ=>root (-(u-t))) (-(s:ℂ)):=by
    have w:ContinuousAt (fun u:ℂ=> -(u-(t:ℂ))) (-(s:ℂ)):=(continuousAt_id.sub_const (t:ℂ)).neg
    have cl:ContinuousAt (fun u:ℂ=>Complex.log (-(u-(t:ℂ)))) (-(s:ℂ)):=ContinuousAt.comp (f:=fun u:ℂ=> -(u-(t:ℂ))) (continuousAt_clog slit) w
    exact (cl.div_const 2).cexp
  unfold reg piece weight;fun_prop
set_option maxHeartbeats 650000 in
theorem edges {s t:ℝ}(hs:0<s)(hw:-s-t<0)(η ζ:ℝ){Q:ℂ→ℂ}(hq:ContinuousAt Q (-(s:ℂ))):
    let f:=fun u:ℂ=>all (-u) t (u-t) η ζ+Q u
    let A:=coeff (-(s:ℂ)) η ζ t*(Real.sqrt s:ℂ)*I
    let R:=reg (-(s:ℂ)) η ζ t Q
    Tendsto f (𝓝[{z:ℂ|0≤z.im}] (-(s:ℂ))) (𝓝 (A+R)) ∧ Tendsto f (𝓝[{z:ℂ|z.im<0}] (-(s:ℂ))) (𝓝 (-A+R)):=by
  dsimp only;have c:ContinuousAt (fun u:ℂ=>coeff u η ζ t) (-(s:ℂ)):=by unfold coeff weight;fun_prop
  have r:=regular hw η ζ hq
  simp_rw [split];constructor
  · rw [mul_assoc];exact (c.continuousWithinAt.tendsto.mul (upper hs)).add r.continuousWithinAt.tendsto
  · rw [show -(coeff (-(s:ℂ)) η ζ t*(↑(Real.sqrt s):ℂ)*I)=coeff (-(s:ℂ)) η ζ t*(-((↑(Real.sqrt s):ℂ)*I)) by ring]
    exact (c.continuousWithinAt.tendsto.mul (lower hs)).add r.continuousWithinAt.tendsto
theorem physical {s t ρ:ℝ}(hs:0<s)(ht:t<0)(hw:-s-t<0)(hρ:ρ∈Ioo 0 π)
    (gr:s^2*Real.cos ρ^2=(t-(-s-t))^2)(η ζ:ℝ)(Q:ℂ→ℂ)(hq:ContinuousAt Q (-(s:ℂ))):
    ∃lo hi:ℂ,
    Tendsto (fun u:ℂ=>all (-u) t (u-t) η ζ+Q u) (𝓝[{z:ℂ|0≤z.im}] (-(s:ℂ))) (𝓝 lo) ∧
    Tendsto (fun u:ℂ=>all (-u) t (u-t) η ζ+Q u) (𝓝[{z:ℂ|z.im<0}] (-(s:ℂ))) (𝓝 hi) ∧
    hi-lo= -I*((MellinFlatUnitarity.cut s t ρ η true+MellinFlatHigherCuts.cut .einstein s t ρ η ζ:ℝ):ℂ):=by
  obtain ⟨a,b⟩:=edges hs hw η ζ hq;refine ⟨_,_,a,b,?_⟩
  rw [MellinFlatHigherCuts.both_sectors hs hρ t η ζ,(MellinFlatUnitarity.coefficients hs hρ 1 t).2,
    (MellinFlatHigherCuts.crossed_symbol hs.ne' (t:=t) (u:=-s-t) (by ring) gr).1]
  unfold coeff N weight;push_cast;field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;>ring
#print axioms inverse_flat
#print axioms physical
end
end AdS4CFT3.MellinFlatHigherDictionary
