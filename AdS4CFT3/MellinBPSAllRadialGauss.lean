import AdS4CFT3.MellinBPSFlatContiguousWeights
import AdS4CFT3.MellinBPSRadialGaussMass
/-!
# Full absolute oscillator strength for every physical 11d exchange

Neither vertex is required to furnish a positive Euler parameter.
First reach the beta strip (0,1] in finitely many steps, then use
the proved endpoint difference with its vanishing boundary term.
Thus positive, eventually signed and exactly truncated families all
give the same positive integrated Gamma ratio. This is independent
of the signs of individual polarized cubic OPE products.
-/
namespace AdS4CFT3.MellinBPSAllRadialGauss
open Filter Finset Real
open scoped Topology
open MellinBPSFlatContiguousWeights (coef difference telescope decay sums surface)
open MellinBPSFlatEulerSum (weight beta)
open MellinBPSRadialGaussMass (gauss)
open MellinAllBPSPhysicalTower (shift centre ratio)
open MellinAllBPSExchangeSupport (Weights transmits)
open MellinAllBPSExchangeResidue (radial)
open MellinAllBPSHighEnergyRay (mass)
noncomputable section

theorem contiguous {a b c:ℝ} (A:a≤1/2) (B:b+1≤1) (C:5/2≤c):
    (c-b-1)*(∑'m,coef a b c m)=(c-a-b-1)*(∑'m,coef a (b+1) c m):=by
  have F:Summable (coef a b c):=(sums (decay A (le_trans (by linarith:b≤b+1) B) C)).of_abs
  have G:Summable (coef a (b+1) c):=(sums (decay A B C)).of_abs
  have L:=((F.hasSum.mul_left (c-b-1)).sub (G.hasSum.mul_left (c-a-b-1))).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have R:=surface (decay A B C)
  have LL:Tendsto (fun n:ℕ=>(a+n)*coef a (b+1) c n) atTop
      (𝓝 ((c-b-1)*(∑'m,coef a b c m)-(c-a-b-1)*(∑'m,coef a (b+1) c m))):=by
    apply L.congr'
    filter_upwards with n;exact telescope a b c (by linarith) n
  exact sub_eq_zero.mp (tendsto_nhds_unique LL R)

theorem positive {a b c:ℝ} (A:a≤1/2) (B:b≤1) (C:5/2≤c) (hb:0<b):
    ∑'m,coef a b c m=gauss a b c:=by
  have v:0<c-b:=by linarith
  have E (m:ℕ):coef a b c m=weight a b (c-b) m:=by
    induction m with
    | zero=>rw [coef,MellinBPSFlatEulerSum.initial _ hb v]
    | succ m ih=>rw [coef,MellinBPSFlatEulerSum.step _ hb v,ih,show b+(c-b)=c by ring]
  have S:Summable (fun n=>|weight a b (c-b) n|):=by
    simpa only [←E] using sums (decay A B C)
  simp_rw [E]
  rw [(MellinBPSFlatEulerSum.endpoint hb v (by linarith) S).tsum_eq]
  unfold beta gauss
  have g0:Gamma b≠0:=(Gamma_pos_of_pos hb).ne'
  have g1:Gamma c≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have g2:Gamma (c-a)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have g3:Gamma (c-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  rw [show b+(c-b-a)=c-a by ring,show b+(c-b)=c by ring,show c-b-a=c-a-b by ring]
  field_simp [g0,g1,g2,g3] <;> ring

theorem lower {a b c:ℝ} (A:a≤1/2) (B:b+1≤1) (C:5/2≤c):
    (c-b-1)*gauss a b c=(c-a-b-1)*gauss a (b+1) c:=by
  have x:0<c-a-b-1:=by linarith
  have y:0<c-b-1:=by linarith
  unfold gauss
  rw [show c-a-(b+1)=c-a-b-1 by ring,show c-(b+1)=c-b-1 by ring,
    show c-a-b=(c-a-b-1)+1 by ring,Gamma_add_one x.ne',
    show c-b=(c-b-1)+1 by ring,Gamma_add_one y.ne']
  field_simp [y.ne',(Gamma_pos_of_pos y).ne',(Gamma_pos_of_pos (by linarith:0<c-a)).ne'] <;> ring

theorem every {a b c:ℝ} (A:a≤1/2) (B:b≤1) (C:5/2≤c):
    ∑'m,coef a b c m=gauss a b c:=by
  have inside:∃n:ℕ,0<b+n ∧ b+n≤1:=by
    by_cases h:0<b
    · exact ⟨0,by simpa using h,by simpa using B⟩
    · refine ⟨⌊-b⌋₊+1,?_,?_⟩
      · push_cast;linarith [Nat.lt_floor_add_one (-b)]
      · push_cast;linarith [Nat.floor_le (show 0≤ -b by linarith)]
  obtain ⟨n,L,U⟩:=inside
  induction n generalizing b with
  | zero=>apply positive A B C;simpa using L
  | succ n ih=>
    push_cast at L U
    have B':b+1≤1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have G:=ih (b:=b+1) B' (by linarith) (by linarith)
    have K:=contiguous A B' C
    rw [G,←lower A B' C] at K
    exact mul_left_cancel₀ (show c-b-1≠0 by linarith) K

theorem physical {k:Weights} {p:ℕ} (hp:transmits k p):
    mass k p=radial k p 0*gauss (shift k.a k.b p) (shift k.c k.d p) (centre p):=by
  let a:=shift k.a k.b p;let b:=shift k.c k.d p;let c:=centre p
  have H (m:ℕ):radial k p m=radial k p 0*coef a b c m:=by
    induction m with
    | zero=>simp [coef]
    | succ m ih=>rw [MellinAllBPSPhysicalTower.step,ih,coef];unfold ratio a b c;ring
  obtain ⟨A,B,C⟩:=MellinAllBPSPhysicalTower.ends_bound hp
  unfold mass
  calc
    _=∑'m,radial k p 0*coef a b c m:=tsum_congr H
    _=_:=by
      rw [tsum_mul_left,every (a:=a) (b:=b) (c:=c) A (by unfold b;linarith) C]

#print axioms every
#print axioms physical
end
end AdS4CFT3.MellinBPSAllRadialGauss
