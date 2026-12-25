import AdS4CFT3.DistantDiskFLMImageKG
import AdS4CFT3.DistantDiskFLMBulkExchange

/-!
# Exact Δ=1 and Δ=2 bulk propagators supplying the FLM disk exchange

The two conformally coupled AdS₄ quantizations are not obtained by
merely replacing Δ in a boundary power law: the Neumann sum keeps the
leading flat image pole while the Dirichlet difference cancels it.
The two exact kernels share H(ξ²)=1/(1−ξ²) but have different
normalizations and powers. Here they replace the unspecified regular
bulk factor in the disk calculation by actual Green functions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.Images
open DistantDiskFLM

def centerDen (r z a : ℝ) := r^2+z^2+a^2
def invariant (r z a : ℝ) := z*a/centerDen r z a
def physical (σ L r z a : ℝ) := z*a/(4*π^2*L^2)*flatImage σ a r z
def normN (L : ℝ) := 1/(2*π^2*L^2)
def normD (L : ℝ) := 1/(π^2*L^2)
def dressing (y : ℝ) := 1/(1-y)

theorem true_chord {r z a : ℝ} (rp : 0<r) (zp : 0<z) (ap : 0<a) :
    0 < invariant r z a ∧ 2*invariant r z a<1 := by
  have P : 0<centerDen r z a := by unfold centerDen; positivity
  refine ⟨div_pos (mul_pos zp ap) P,?_⟩
  unfold invariant; rw [mul_div_assoc',div_lt_one P]; unfold centerDen
  nlinarith only [sq_pos_of_pos rp,sq_nonneg (z-a)]

theorem denominator_split (r z a : ℝ) :
    denom r z a=centerDen r z a-2*(z*a) ∧ denom r z (-a)=centerDen r z a+2*(z*a) := by
  unfold denom centerDen; constructor <;> ring

private theorem channel_algebra {w B q m k : ℝ} (w0 : w≠0) (b0 : B≠0) (m0 : m≠0) (k0 : k≠0)
    (plus : m+k=2*B) (minus : k-m=4*q) (D : 1-(2*(q/B))^2=m*k/B^2) :
    q/(4*w)*(m⁻¹+k⁻¹)=1/(2*w)*(q/B)*(1/(1-(2*(q/B))^2)) ∧
    q/(4*w)*(m⁻¹-k⁻¹)=1/w*(q/B)^2*(1/(1-(2*(q/B))^2)) := by
  have N : m⁻¹+k⁻¹=(m+k)/(m*k) := by field_simp [m0,k0] <;> ring
  have F : m⁻¹-k⁻¹=(k-m)/(m*k) := by field_simp [m0,k0]
  rw [D,N,F,plus,minus]
  constructor <;> field_simp [w0,b0,m0,k0] <;> ring

theorem image_factorization {r z a L : ℝ} (rp : 0<r) (zp : 0<z) (ap : 0<a) (lp : 0<L) :
    physical 1 L r z a=normN L*invariant r z a*dressing ((2*invariant r z a)^2) ∧
    physical (-1) L r z a=normD L*(invariant r z a)^2*dressing ((2*invariant r z a)^2) := by
  let B:=centerDen r z a; let q:=z*a
  have bp : 0<B := by unfold B centerDen; positivity
  obtain ⟨A,C⟩:=denominator_split r z a
  have d1 : B-2*q≠0 := A ▸ (denominator_pos rp z a).ne'
  have d2 : B+2*q≠0 := C ▸ (denominator_pos rp z (-a)).ne'
  have P : π^2*L^2≠0 := by positivity
  have E : 1-(2*(q/B))^2=(B-2*q)*(B+2*q)/B^2 := by field_simp [bp.ne']; ring
  have K:=channel_algebra P bp.ne' d1 d2 (by ring) (by ring) E
  unfold physical flatImage pole normN normD dressing; rw [A,C]
  simpa only [B,q,invariant,mul_assoc 4 (π^2) (L^2),mul_assoc 2 (π^2) (L^2),one_mul,neg_one_mul,←sub_eq_add_neg] using K

theorem inverse_separation_chord {x z a : ℝ} (xp : 0<x) :
    halfChord z a x=invariant x⁻¹ z a := by
  have d : 1+(z^2+a^2)*x^2≠0 := by positivity
  have c : centerDen x⁻¹ z a≠0 := by unfold centerDen; positivity
  unfold halfChord chordCore invariant; field_simp [xp.ne',d,c]; unfold centerDen
  field_simp [xp.ne'] <;> ring

theorem dressing_regular : ContinuousAt dressing 0 ∧ dressing 0=1 := by
  have C : ContinuousAt (fun x:ℝ=>1-x) 0 := continuousAt_const.sub continuousAt_id
  exact ⟨continuousAt_const.div C (by change (1:ℝ)-0≠0; norm_num),by norm_num [dressing]⟩

theorem true_propagators {L z a x : ℝ} (lp : 0<L) (zp : 0<z) (ap : 0<a) (xp : 0<x) :
    physical 1 L x⁻¹ z a=propagator 1 (normN L) z a dressing x ∧
    physical (-1) L x⁻¹ z a=propagator 2 (normD L) z a dressing x := by
  obtain ⟨N,D⟩:=image_factorization (inv_pos.mpr xp) zp ap lp
  unfold propagator; rw [inverse_separation_chord xp,rpow_one,rpow_two]
  exact ⟨N,D⟩

def physicalExchange (N : ℕ) (σ d c L r R z a x : ℝ) :=
  (N:ℝ)/2*(∫s:ℝ,kernel d s)*twistFactor d c r z*twistFactor d c R a*(physical σ L x⁻¹ z a)^2

theorem evaluated_quantizations {L r R z a : ℝ} (lp : 0<L) (rp : 0<r) (Rp : 0<R) (zp : 0<z) (ap : 0<a) (N : ℕ) :
    Tendsto (fun x=>physicalExchange N 1 1 (normN L) L r R z a x/x^4) (𝓝[>] 0) (𝓝 ((N:ℝ)*(4/15)*(r*R)^2)) ∧
    Tendsto (fun x=>physicalExchange N (-1) 2 (normD L) L r R z a x/x^8) (𝓝[>] 0) (𝓝 ((N:ℝ)*(64/315)*(r*R)^4)) := by
  have N0 : normN L≠0 := by unfold normN; positivity
  have D0 : normD L≠0 := by unfold normD; positivity
  have A:=exchange_limit (d:=1) N0 rp Rp zp ap dressing_regular.1 dressing_regular.2 N
  have B:=exchange_limit (d:=2) D0 rp Rp zp ap dressing_regular.1 dressing_regular.2 N
  rw [m2_minus_two.1,show 2*(1:ℝ)=2 by norm_num,rpow_two] at A
  rw [m2_minus_two.2,show 2*(2:ℝ)=(4:ℕ) by norm_num,rpow_natCast] at B
  constructor
  · apply A.congr'; filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
    unfold physicalExchange exchange; rw [(true_propagators lp zp ap xp).1]; norm_num [rpow_natCast]
  · apply B.congr'; filter_upwards [self_mem_nhdsWithin] with x (xp:0<x)
    unfold physicalExchange exchange; rw [(true_propagators lp zp ap xp).2]; norm_num [rpow_natCast]

#print axioms image_factorization
#print axioms evaluated_quantizations
end AdS4CFT3.DistantDiskFLM.Images
