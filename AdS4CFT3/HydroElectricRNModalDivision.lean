import AdS4CFT3.HydroElectricRNRadialWKB

/-!
# Finite-order division with a controlled current, not just a formal series

A cubic approximation for the logarithmic boundary current implies a
fifth-order approximation for the retarded master coefficient even on
tangential paths. This proof keeps track of division by the *actual*
Robin source, not the polynomial expansion of its inverse.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
namespace Transfer

def localCurrent (a k m t : ℂ) := -k/2*t+m/4*t^2+(k^2/8-a)*t^3

def masterJet (a k m t : ℂ) := -k*t-m*t^2+k^2/2*t^3+3*k*m/4*t^4-(3*k^3/8+a*k)*t^5

def reducedSource (B k w t : ℂ) := 1+B*t+k/2*t^2-B*t^2*w

def reducedResponse (B k m w t : ℂ) := -k*t-(k*B+m)*t^2+k*t^2*w

def sixthTail (B k m a t : ℂ) :=
  (16*B*a*k-2*B*m^2-3*k^2*m)/8+
    t*((16*B*a*m-6*B*k^2*m+8*a*k^2+3*k^4)/16+
    t*(B*k*(4*k^3+3*m^2)/16+t*(-B*a*k*m+t*(B*k*(8*a-k^2)*(8*a+3*k^2)/64))))

/-- An exact identity with the error `w - localCurrent` still arbitrary.
The two extra powers of t in front of the error come from source mixing. -/
theorem perturbed_rational {B k m : ℂ} (h : B*m=k^2/2) (a w t : ℂ) :
    reducedResponse B k m w t-reducedSource B k w t*masterJet a k m t=
      t^6*sixthTail B k m a t+t^2*(k+B*masterJet a k m t)*(w-localCurrent a k m t) := by
  unfold reducedResponse reducedSource masterJet sixthTail localCurrent
  linear_combination (norm:=ring) (t^3-k*t^5/2)*h

/-- The filter may describe a continuous ray, a discrete set of
frequencies, or an arbitrary sequence approaching infinity. -/
theorem rational_remainder {ι : Type*} {l : Filter ι} {B k m : ℂ}
    (h : B*m=k^2/2) (a : ℂ) {t w : ι → ℂ} (small : Tendsto t l (𝓝 0))
    (tn : ∀ᶠ i in l,t i≠0)
    (err : Tendsto (fun i=>(w i-localCurrent a k m (t i))/(t i)^3) l (𝓝 0)) :
    Tendsto (fun i=>(reducedResponse B k m (w i) (t i)/reducedSource B k (w i) (t i)-
      masterJet a k m (t i))/(t i)^5) l (𝓝 0) := by
  have lc : Tendsto (fun i=>localCurrent a k m (t i)) l (𝓝 0) := by
    have j:Continuous (localCurrent a k m) := by unfold localCurrent; fun_prop
    simpa [localCurrent,Function.comp_def] using (j.tendsto 0).comp small
  have mc : Tendsto (fun i=>masterJet a k m (t i)) l (𝓝 0) := by
    have j:Continuous (masterJet a k m) := by unfold masterJet; fun_prop
    simpa [masterJet,Function.comp_def] using (j.tendsto 0).comp small
  have ct : Tendsto (fun i=>sixthTail B k m a (t i)) l (𝓝 (sixthTail B k m a 0)) := by
    have j:Continuous (sixthTail B k m a) := by unfold sixthTail; fun_prop
    exact (j.tendsto 0).comp small
  have wt : Tendsto w l (𝓝 0) := by
    have E:=(err.mul (small.pow 3)).add lc
    simp only [zero_mul,add_zero] at E; apply E.congr'
    filter_upwards [tn] with i n; field_simp [n]; ring
  have dt:Tendsto (fun i=>reducedSource B k (w i) (t i)) l (𝓝 1) := by
    have j:Continuous (fun x : Prod ℂ ℂ =>reducedSource B k x.1 x.2) := by unfold reducedSource; fun_prop
    simpa only [Function.comp_def,reducedSource,mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero]
      using (j.tendsto (0,0)).comp (wt.prodMk_nhds small)
  have mt:=((small.mul ct).add (((tendsto_const_nhds (x:=k)).add (mc.const_mul B)).mul err)).div dt (by norm_num)
  simp only [zero_mul,mul_zero,add_zero,zero_div] at mt
  apply mt.congr'
  filter_upwards [tn,dt.eventually_ne (by norm_num : (1:ℂ)≠0)] with i n d
  let z:=t i; let w':=w i; let D:=reducedSource B k w' z; let N:=reducedResponse B k m w' z
  let M:=masterJet a k m z; let c:=localCurrent a k m z; let r:=sixthTail B k m a z
  have E : N-D*M=z^6*r+z^2*(k+B*M)*(w'-c) := perturbed_rational h a w' z
  change (z*r+(k+B*M)*((w'-c)/z^3))/D=(N/D-M)/z^5
  have nz:z≠0 := n; have nd:D≠0 := d
  calc _=(z^6*r+z^2*(k+B*M)*(w'-c))/(D*z^5) := by field_simp [nz,nd]
       _=(N-D*M)/(D*z^5) := by rw [E]
       _=_ := by field_simp [nz,nd]

/-- A concrete fourth-order bound suffices for the little-o cubic
hypothesis in the response theorem, with no rate assumed of t→0. -/
theorem third_negligible {ι : Type*} {l : Filter ι} {t e : ι → ℂ} {A : ℝ}
    (small : Tendsto t l (𝓝 0)) (tn : ∀ᶠ i in l,t i≠0)
    (bound : ∀ᶠ i in l,‖e i‖≤A*‖t i‖^4) :
    Tendsto (fun i=>e i/(t i)^3) l (𝓝 0) := by
  have v:Tendsto (fun i=>A*‖t i‖) l (𝓝 0) := by simpa using small.norm.const_mul A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ v
  filter_upwards [tn,bound] with i n h
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr n) 3)]
  exact h.trans_eq (by ring)

end Transfer
end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
