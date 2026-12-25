import AdS4CFT3.ExchangeAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # One-channel boundary bootstrap and the contact ambiguity
Two candidate exchanges with the same signed cutting relation differ by
an even function. Analyticity away from a negative-energy pole set
disjoint from its reflection makes the difference entire, without
considering its assigned values on that set. Complex UV falloff then
implies uniqueness by Liouville. No rational ansatz or finite pole order
is assumed. Positive-ray data alone is not postulated to determine a
function of *all* kinematic variables; the statement is at fixed A,B. -/

namespace AdS4CFT3.ExchangeBootstrap
open Filter Set Bornology MeasureTheory
open scoped Topology Asymptotics
noncomputable section

private def patch (S : Set ℂ) (d : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z∈S then d (-z) else d z

/-- Remove possible singularities of the *difference* of two solutions
by reflecting into a regular neighbourhood, without assuming poles are
simple or meromorphic to begin with. -/
private theorem patched_entire {S : Set ℂ} (hS : IsClosed S)
    (hsep : ∀ z∈S, -z∉S) {d : ℂ → ℂ}
    (hd : ∀ z∉S, DifferentiableAt ℂ d z)
    (he : ∀ z, z∉S → -z∉S → d z=d (-z)) : Differentiable ℂ (patch S d) := by
  intro z
  by_cases hz : z∈S
  · have hn := hsep z hz
    have hz' : ∀ᶠ t in 𝓝 z, -t∉S :=
      (show Tendsto (fun t : ℂ => -t) (𝓝 z) (𝓝 (-z)) from continuous_neg.continuousAt)
        (hS.isOpen_compl.mem_nhds hn)
    apply ((hd (-z) hn).comp z (differentiableAt_id.neg)).congr_of_eventuallyEq
    filter_upwards [hz'] with t ht
    change patch S d t=d (-t)
    by_cases h : t∈S
    · simp [patch,h]
    · simpa [patch,h] using he t h ht
  · apply (hd z hz).congr_of_eventuallyEq
    filter_upwards [hS.isOpen_compl.mem_nhds hz] with t ht
    change t∉S at ht
    simp [patch,ht]

private theorem patch_outside {S : Set ℂ} (hS : IsCompact S) (d : ℂ → ℂ) :
    patch S d =ᶠ[cocompact ℂ] d := by
  filter_upwards [hS.compl_mem_cocompact] with t ht
  change t∉S at ht
  simp [patch,ht]

/-- For equal cuts, under a polynomial UV bound, the full ambiguity is a
polynomial of bounded degree which is even. This is local in external
variables other than the channel momentum. -/
theorem cut_difference_polynomial {S : Set ℂ} (hS : IsCompact S)
    (hsep : ∀ z∈S, -z∉S) (f g : ℂ → ℂ)
    (hf : ∀ z∉S, DifferentiableAt ℂ f z) (hg : ∀ z∉S, DifferentiableAt ℂ g z)
    (hcut : ∀ z, z∉S → -z∉S → f z-f (-z)=g z-g (-z)) {n : ℕ}
    (hUV : (fun z => f z-g z) =O[cobounded ℂ] (fun z => z^n)) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ (∀ z, p.eval z=p.eval (-z)) ∧
      ∀ z∉S, f z-g z=p.eval z := by
  let d : ℂ → ℂ := fun z => f z-g z
  have he (z : ℂ) (hz : z∉S) (hn : -z∉S) : d z=d (-z) := by
    dsimp only [d]; linear_combination hcut z hz hn
  have hd := patched_entire hS.isClosed hsep (fun z hz => (hf z hz).sub (hg z hz)) he
  have hco : d =ᶠ[cobounded ℂ] patch S d := by
    rw [Metric.cobounded_eq_cocompact]; exact (patch_outside hS d).symm
  have hgrowth : (patch S d) =O[cobounded ℂ] (fun z : ℂ => z^n) :=
    hUV.congr' hco Filter.EventuallyEq.rfl
  obtain ⟨p,hdeg,peq⟩ := hd.exists_eq_polynomial_eval_of_isBigO_pow hgrowth
  refine ⟨p,hdeg,?_,?_⟩
  · intro z
    refine (congrFun peq z).symm.trans (?_ : patch S d z=p.eval (-z))
    apply Eq.trans _ (congrFun peq (-z))
    by_cases hz : z∈S
    · have hn := hsep z hz
      simp [patch,hz,hn,d]
    · by_cases hn : -z∈S
      · simp [patch,hz,hn,d]
      · simpa [patch,hz,hn] using he z hz hn
  · intro z hz
    have h := congrFun peq z
    simpa [patch,d,hz] using h

/-- With UV falloff there is no even contact ambiguity. Equality is only
asserted away from the excised set, rather than at field-totalized poles. -/
theorem cut_uniqueness {S : Set ℂ} (hS : IsCompact S) (hsep : ∀ z∈S, -z∉S)
    (f g : ℂ → ℂ) (hf : ∀ z∉S, DifferentiableAt ℂ f z)
    (hg : ∀ z∉S, DifferentiableAt ℂ g z)
    (hcut : ∀ z, z∉S → -z∉S → f z-f (-z)=g z-g (-z))
    (hUV : Tendsto (fun z => f z-g z) (cocompact ℂ) (𝓝 0)) :
    ∀ z∉S, f z=g z := by
  let d : ℂ → ℂ := fun z => f z-g z
  have he (z : ℂ) (hz : z∉S) (hn : -z∉S) : d z=d (-z) := by
    dsimp only [d]; linear_combination hcut z hz hn
  have hd := patched_entire hS.isClosed hsep (fun z hz => (hf z hz).sub (hg z hz)) he
  have hlim : Tendsto (patch S d) (cocompact ℂ) (𝓝 0) :=
    hUV.congr' (patch_outside hS d).symm
  have zero := hd.eq_const_of_tendsto_cocompact hlim
  intro z hz
  have hh := congrFun zero z
  apply sub_eq_zero.mp
  simpa [patch,d,hz] using hh

/-- Possible poles of the exchange as a function of C at fixed positive
external energy sums A,B. -/
def poleSet (A B : ℝ) : Set ℂ := {-(A:ℂ),-(B:ℂ)}

private theorem pole_compact (A B : ℝ) : IsCompact (poleSet A B) :=
  ((Set.finite_singleton (-(B:ℂ))).insert (-(A:ℂ))).isCompact

private theorem pole_sign {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    ∀ z∈poleSet A B, -z∉poleSet A B := by
  intro z hz hn
  simp only [poleSet,Set.mem_insert_iff,Set.mem_singleton_iff] at hz hn
  rcases hz with rfl|rfl <;> rcases hn with h|h <;>
    have hr := congrArg Complex.re h <;> simp at hr <;> linarith

private theorem not_pole_iff {A B : ℝ} {z : ℂ} :
    z∉poleSet A B ↔ (A:ℂ)+z≠0 ∧ (B:ℂ)+z≠0 := by
  simp only [poleSet,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
  constructor <;> intro ⟨h,k⟩
  · exact ⟨fun h' => h (by linear_combination h'),fun k' => k (by linear_combination k')⟩
  · exact ⟨fun h' => h (by linear_combination h'),fun k' => k (by linear_combination k')⟩

/-- Explicit known RHS involving only the two signed quartic contacts. -/
def cutData (A B z : ℂ) : ℂ := -(1/(2*z))*
  (ExchangeAnalytic.vertex A z-ExchangeAnalytic.vertex A (-z))*
  (ExchangeAnalytic.vertex B z-ExchangeAnalytic.vertex B (-z))

/-- Boundary bootstrap data independent of the bulk answer. -/
structure BoundaryData (A B : ℝ) (f : ℂ → ℂ) : Prop where
  smooth : ∀ z∉poleSet A B, DifferentiableAt ℂ f z
  cut : ∀ z, z∉poleSet A B → -z∉poleSet A B → f z-f (-z)=cutData A B z
  uv : Tendsto f (cocompact ℂ) (𝓝 0)

private theorem shifted_inverse_limit (a : ℂ) :
    Tendsto (fun z : ℂ => (a+z)⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_cobounded.comp (tendsto_const_add_cobounded a)

/-- Existence: the actual integrated bulk exchange obeys all the
boundary constraints, including complex rather than only real UV falloff. -/
theorem bulk_solves {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    BoundaryData A B (ExchangeAnalytic.exchange A B) := by
  have hAB : (A:ℂ)+B≠0 := by
    norm_cast; linarith
  constructor
  · intro z hz
    obtain ⟨ha,hb⟩ := not_pole_iff.mp hz
    unfold ExchangeAnalytic.exchange
    fun_prop (disch := exact mul_ne_zero (mul_ne_zero hAB ha) hb)
  · intro z hz hn
    obtain ⟨ha,hb⟩ := not_pole_iff.mp hz
    obtain ⟨ha',hb'⟩ := not_pole_iff.mp hn
    by_cases h0 : z=0
    · simp [h0,cutData]
    · exact ExchangeAnalytic.channel_cut hAB ha ha' hb hb' h0
  · have h := ((shifted_inverse_limit (A:ℂ)).mul (shifted_inverse_limit (B:ℂ))).const_mul
      ((A:ℂ)+B)⁻¹
    change Tendsto (fun z : ℂ => 1/(((A:ℂ)+B)*((A:ℂ)+z)*((B:ℂ)+z))) (cocompact ℂ) (𝓝 0)
    simpa [one_div,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using h

/-- Boundary reconstruction of this stripped exchange at every regular
complex channel energy, without using a rational ansatz for f. -/
theorem reconstruct {A B : ℝ} (hA : 0<A) (hB : 0<B) {f : ℂ → ℂ}
    (hf : BoundaryData A B f) :
    ∀ z∉poleSet A B, f z=ExchangeAnalytic.exchange A B z := by
  have hg := bulk_solves hA hB
  exact cut_uniqueness (pole_compact A B) (pole_sign hA hB) f _ hf.smooth hg.smooth
    (fun z hz hn => (hf.cut z hz hn).trans (hg.cut z hz hn).symm) (by simpa using hf.uv.sub hg.uv)

/-- Identity continuation of signed cuts. Agreement on any positive real
interval abutting 0 fixes the entire regular double-sided domain, not
only that real slice. Both sign choices are used; this is not a claim
that unsigned observations determine analytic phases. -/
theorem ray_cuts_extend {S : Set ℂ} (hS : S.Finite) (h0 : (0:ℂ)∉S)
    (f g : ℂ→ℂ) (hf : ∀ z∉S,DifferentiableAt ℂ f z)
    (hg : ∀ z∉S,DifferentiableAt ℂ g z) {r : ℝ} (hr : 0<r)
    (hd : ∀ t : ℝ, 0<t → t<r → f t-f (-(t:ℂ))=g t-g (-(t:ℂ))) :
    ∀ z, z∉S → -z∉S → f z-f (-z)=g z-g (-z) := by
  let bad := S∪(fun z : ℂ => -z)⁻¹' S
  let U := badᶜ
  have hneg : ((fun z : ℂ => -z)⁻¹' S).Finite := hS.preimage (fun _ _ _ _ h => neg_injective h)
  have hfin : bad.Finite := hS.union hneg
  have hopen : IsOpen U := hfin.isClosed.isOpen_compl
  have hconn : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).2
  have reg {z : ℂ} : z∈U ↔ z∉S ∧ -z∉S := by simp [U,bad]
  have an (w : ℂ→ℂ) (hw : ∀ z∉S,DifferentiableAt ℂ w z) :
      AnalyticOnNhd ℂ (fun z => w z-w (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    have h := reg.mp hz
    exact ((hw z h.1).sub ((hw (-z) h.2).comp z (differentiableAt_id.neg))).differentiableWithinAt
  have hbase : (0:ℂ)∈U := reg.mpr ⟨h0,by simpa using h0⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ),f z-f (-z)=g z-g (-z) := by
    have hm : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx
        change (x:ℂ)≠0
        exact_mod_cast (show 0<x from hx).ne'
    apply hm.frequently
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht ht'
    exact hd t ht ht'
  have he := (an f hf).eqOn_of_preconnected_of_frequently_eq (an g hg) hconn hbase hfreq
  exact fun z hz hn => he (reg.mpr ⟨hz,hn⟩)

/-- At fixed A,B>0 it suffices to supply the signed cut from *any*
real interval (0,r) contained in (0,min(A,B)). The genuinely convergent
integrals of the four quartic contact factors then reconstruct the
single-channel bulk exchange at all regular complex C. -/
theorem from_radial_cuts {A B r : ℝ} (hr : 0<r) (ha : r≤A) (hb : r≤B)
    (f : ℂ→ℂ) (hsmooth : ∀ z∉poleSet A B,DifferentiableAt ℂ f z)
    (huv : Tendsto f (cocompact ℂ) (𝓝 0))
    (hdata : ∀ t : ℝ, 0<t → t<r →
      f t-f (-(t:ℂ))= -(1/(2*(t:ℂ)))*
        ((∫ z in Ioi (0:ℝ),ExchangeAnalytic.leg A z*ExchangeAnalytic.leg t z)-
         (∫ z in Ioi (0:ℝ),ExchangeAnalytic.leg A z*ExchangeAnalytic.leg (-(t:ℂ)) z))*
        ((∫ z in Ioi (0:ℝ),ExchangeAnalytic.leg B z*ExchangeAnalytic.leg t z)-
         (∫ z in Ioi (0:ℝ),ExchangeAnalytic.leg B z*ExchangeAnalytic.leg (-(t:ℂ)) z))) :
    ∀ z∉poleSet A B, f z=ExchangeAnalytic.exchange A B z := by
  have hA := hr.trans_le ha
  have hB := hr.trans_le hb
  have H := bulk_solves hA hB
  have hfin : (poleSet A B).Finite := (Set.finite_singleton (-(B:ℂ))).insert (-(A:ℂ))
  have h0 : (0:ℂ)∉poleSet A B := by
    simp [poleSet,hA.ne',hB.ne']
  have he := ray_cuts_extend hfin h0 f _ hsmooth H.smooth hr (fun t ht ht' =>
    (hdata t ht ht').trans (ExchangeAnalytic.cut_into_radial_vertices ht (ht'.trans_le ha) (ht'.trans_le hb)).symm)
  exact reconstruct hA hB ⟨hsmooth,fun z hz hn => (he z hz hn).trans (H.cut z hz hn),huv⟩

#print axioms cut_difference_polynomial
#print axioms reconstruct
#print axioms from_radial_cuts
end
end AdS4CFT3.ExchangeBootstrap
