import AdS4CFT3.DistantDiskFLMGamma

/-!
# Bulk-to-boundary cancellation in the distant-disk FLM dictionary

At inverse separation x=1/D the scalar Euclidean AdS propagator has
a leading power of half the chordal variable times the regular
hypergeometric factor (normalized to one at zero). The normalization
and two arbitrary interior probe depths cancel only after combining
both twist-defect responses and the *two* propagators exchanged.
The remaining genuine real modular integral fixes the coefficient.
Replica analytic continuation, the leading scalar bilinear OPE and
a subleading remainder are explicit physical inputs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DistantDiskFLM

def chordCore (z Z x : ℝ) := z*Z/(1+(z^2+Z^2)*x^2)
def halfChord (z Z x : ℝ) := chordCore z Z x*x^2
def propagator (d c z Z : ℝ) (h : ℝ→ℝ) (x : ℝ) := c*(halfChord z Z x)^d*h ((2*halfChord z Z x)^2)
def twistFactor (d c r z : ℝ) := (2*r)^(2*d)/(c*z^(2*d))
def exchange (N : ℕ) (d c r R z Z : ℝ) (h : ℝ→ℝ) (x : ℝ) :=
  (N:ℝ)/2*(∫s:ℝ,kernel d s)*twistFactor d c r z*twistFactor d c R Z*(propagator d c z Z h x)^2

theorem chord_cont (z Z : ℝ) : Continuous (chordCore z Z) := by
  unfold chordCore; fun_prop (disch:=intro t; positivity)

theorem scaled_propagator {d c z Z : ℝ} (zp : 0<z) (Zp : 0<Z) {h : ℝ→ℝ}
    (H : ContinuousAt h 0) (H0 : h 0=1) :
    Tendsto (fun x=>propagator d c z Z h x/x^(2*d)) (𝓝[>] 0) (𝓝 (c*(z*Z)^d)) := by
  let g:=chordCore z Z
  have C : Continuous g := chord_cont _ _
  have pos (x:ℝ) : 0<g x := div_pos (mul_pos zp Zp) (by positivity)
  have powC : Continuous (fun x=>g x^d) := continuous_iff_continuousAt.mpr (fun x=>C.continuousAt.rpow_const (Or.inl (pos x).ne'))
  have B : Continuous (fun x=>(2*halfChord z Z x)^2) := (((C.mul (continuous_id.pow 2)).const_mul 2).pow 2)
  have J : ContinuousAt (fun x=>h ((2*halfChord z Z x)^2)) 0 := by
    apply H.comp_of_eq B.continuousAt; simp [halfChord]
  have T:=((powC.const_mul c).continuousAt.mul J).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have a0 : g 0=z*Z := by simp [g,chordCore]
  have b0 : halfChord z Z 0=0 := by simp [halfChord]
  change Tendsto _ _ (𝓝 (c*g 0^d*h ((2*halfChord z Z 0)^2))) at T
  rw [a0,b0,mul_zero,zero_pow two_ne_zero,H0,mul_one] at T; apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  unfold propagator; change c*g x^d*h _=c*(g x*x^2)^d*h _/x^(2*d)
  rw [mul_rpow (pos _).le (sq_nonneg _),←rpow_two x,←rpow_mul xp.le]; field_simp [(rpow_pos_of_pos xp (2*d)).ne']

theorem depths_cancel {d c r R z Z : ℝ} (cp : c≠0) (rp : 0<r) (Rp : 0<R) (zp : 0<z) (Zp : 0<Z) :
    twistFactor d c r z*twistFactor d c R Z*(c*(z*Z)^d)^2=(4:ℝ)^(2*d)*(r*R)^(2*d) := by
  have A (x:ℝ) (xp:0<x) : (x^d)^2=x^(2*d) := by rw [←rpow_two,←rpow_mul xp.le,mul_comm d 2]
  have B : ((2:ℝ)^(2*d))^2=4^(2*d) := by rw [←rpow_two,←rpow_mul (by norm_num : 0≤(2:ℝ)),
    show (4:ℝ)=2^(2:ℝ) by norm_num [rpow_two],←rpow_mul (by norm_num : 0≤(2:ℝ))]; congr 1; ring
  unfold twistFactor; rw [mul_rpow zp.le Zp.le,mul_rpow (by norm_num : 0≤(2:ℝ)) rp.le,
    mul_rpow (by norm_num : 0≤(2:ℝ)) Rp.le,mul_rpow rp.le Rp.le,mul_pow,mul_pow,A z zp,A Z Zp,←B]
  field_simp [cp,(rpow_pos_of_pos zp (2*d)).ne',(rpow_pos_of_pos Zp (2*d)).ne'] <;> ring

theorem exchange_limit {d c r R z Z : ℝ} (cp : c≠0) (rp : 0<r) (Rp : 0<R) (zp : 0<z) (Zp : 0<Z)
    {h : ℝ→ℝ} (H : ContinuousAt h 0) (H0 : h 0=1) (N : ℕ) :
    Tendsto (fun x=>exchange N d c r R z Z h x/x^(4*d)) (𝓝[>] 0)
      (𝓝 ((N:ℝ)*coefficient d*(r*R)^(2*d))) := by
  let K:=(N:ℝ)/2*(∫s:ℝ,kernel d s)*twistFactor d c r z*twistFactor d c R Z
  have J:=((scaled_propagator (d:=d) (c:=c) zp Zp H H0).pow 2).const_mul K
  have E : K*(c*(z*Z)^d)^2=(N:ℝ)*coefficient d*(r*R)^(2*d) := by
    unfold K coefficient
    linear_combination ((N:ℝ)/2*(∫s:ℝ,kernel d s))*depths_cancel (d:=d) cp rp Rp zp Zp
  rw [E] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
  have P : (x^(2*d))^2=x^(4*d) := by rw [←rpow_two,←rpow_mul xp.le]; congr 1; ring
  change K*(propagator d c z Z h x/x^(2*d))^2=K*(propagator d c z Z h x)^2/x^(4*d)
  rw [div_pow,P]; ring

theorem leading_scalar_FLM {d c r R z Z : ℝ} (D : 0≤d) (cp : c≠0) (rp : 0<r) (Rp : 0<R) (zp : 0<z) (Zp : 0<Z)
    {h I : ℝ→ℝ} (H : ContinuousAt h 0) (H0 : h 0=1) (N : ℕ)
    (OPE : Tendsto (fun x=>(I x-exchange N d c r R z Z h x)/x^(4*d)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x=>I x/x^(4*d)) (𝓝[>] 0)
      (𝓝 ((N:ℝ)*(sqrt π*Gamma (2*d+1)/(4*Gamma (2*d+3/2)))*(r*R)^(2*d))) := by
  have J:=OPE.add (exchange_limit (d:=d) cp rp Rp zp Zp H H0 N)
  rw [zero_add,gamma_formula D] at J
  apply J.congr; intro x; ring

#print axioms exchange_limit
#print axioms leading_scalar_FLM
end AdS4CFT3.DistantDiskFLM
