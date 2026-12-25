import AdS4CFT3.MellinAllBPSPhysicalTower
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Genuine Laurent residues of the all-charge tree exchange

At a given half-integral energy several multiplets can meet the same
pole with different descendant levels. The residue of the sum is the
*sum* of these actual surviving contributions. This neither assumes
positivity of mixed channels nor asserts a pole when they cancel.
In particular, counting allowed trajectories is not pole detection.
-/
namespace AdS4CFT3.MellinAllBPSMeromorphicExchange
open Real Filter Set Finset
open scoped Topology
open MellinAllBPSExchangeSupport (Weights low high transmits)
open MellinAllBPSExchangeResidue (radial residue scale ends K angular)
open MellinAllBPSPhysicalTower (absolute_radial complex_absolute term pole tower)
noncomputable section

def energy (p m:ℕ):ℝ:=(p:ℝ)/2+2*m

theorem real_pole (p m:ℕ):pole p m=(energy p m:ℂ):=by
  unfold pole energy;push_cast;rfl

theorem same {p q m n:ℕ}:pole p m=pole q n ↔ p+4*m=q+4*n:=by
  rw [real_pole,real_pole,Complex.ofReal_inj]
  unfold energy
  constructor
  · intro a
    exact_mod_cast (show (p:ℝ)+4*m=(q:ℝ)+4*n by linarith)
  · intro a
    have A:(p:ℝ)+4*m=(q:ℝ)+4*n:=by exact_mod_cast a
    linarith

def keep (k:Weights) (p:ℕ) (P:ℕ→Prop) [DecidablePred P] (n:ℕ) (s:ℂ):ℂ:=
  if P n then term k p n s else 0

def part (k:Weights) (p:ℕ) (P:ℕ→Prop) [DecidablePred P] (s:ℂ):ℂ:=
  ∑'n,keep k p P n s

theorem kept_sum {k:Weights} {p:ℕ} (hp:transmits k p) (P:ℕ→Prop) [DecidablePred P] (s:ℂ):
    Summable (fun m=>keep k p P m s):=by
  apply Summable.of_norm_bounded (complex_absolute hp s)
  intro m;unfold keep;split_ifs <;> simp

/-- The finitely many low exchanges are separated from the absolutely
normal high-energy tail. This applies also when s is one of the removed
poles, which is needed to take its actual Laurent coefficient. -/
theorem analytic_part {k:Weights} {p:ℕ} (hp:transmits k p) (P:ℕ→Prop) [DecidablePred P]
    (s:ℂ) (reg:∀m,P m→s≠pole p m):DifferentiableAt ℂ (part k p P) s:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (‖s‖+2)
  have repr:part k p P=fun z:ℂ=>∑m∈range N,keep k p P m z+∑'m,keep k p P (m+N) z:=by
    funext z;exact ((kept_sum hp P z).sum_add_tsum_nat_add N).symm
  rw [repr]
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum;intro m hm
    change DifferentiableAt ℂ (fun z=>if P m then term k p m z else 0) s
    by_cases h:P m
    · simp only [if_pos h,term];fun_prop (disch:=exact sub_ne_zero.mpr (reg m h))
    · simp [keep,h] <;> fun_prop
  · have far (m:ℕ) (z:ℂ) (hz:z∈Metric.ball s 1):1≤‖z-pole p (m+N)‖:=by
      have H:=norm_sub_norm_le z s
      rw [Metric.mem_ball,dist_eq_norm] at hz
      rw [norm_sub_rev]
      have K:=Complex.re_le_norm (pole p (m+N)-z)
      have E:(pole p (m+N)).re=(p:ℝ)/2+2*((m:ℝ)+N):=by
        rw [real_pole,Complex.ofReal_re];unfold energy;push_cast;rfl
      rw [Complex.sub_re,E] at K
      linarith [Complex.re_le_norm z,Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) m]
    have S:Summable (fun m:ℕ=>|radial k p (m+N)|):=
      (absolute_radial hp).comp_injective (i:=fun m:ℕ=>m+N) (by intro a b eq;change a+N=b+N at eq;omega)
    have H:DifferentiableOn ℂ (fun z:ℂ=>∑'m,keep k p P (m+N) z) (Metric.ball s 1):=by
      refine Complex.differentiableOn_tsum_of_summable_norm S ?_ Metric.isOpen_ball ?_
      · intro m z hz
        change DifferentiableWithinAt ℂ (fun t=>if P (m+N) then term k p (m+N) t else 0) (Metric.ball s 1) z
        by_cases h:P (m+N)
        · simp only [if_pos h,term]
          apply DifferentiableWithinAt.div (differentiableWithinAt_const _) (differentiableWithinAt_id.sub_const _)
          intro ne;have V:=far m z hz;rw [ne,norm_zero] at V;linarith
        · simp [keep,h] <;> fun_prop
      · intro m z hz
        by_cases h:P (m+N)
        · simp only [keep,if_pos h,term,norm_div,Complex.norm_real,Real.norm_eq_abs]
          exact div_le_self (abs_nonneg _) (far m z hz)
        · simp [keep,h]
    exact H.differentiableAt (Metric.ball_mem_nhds _ (by norm_num))

theorem holomorphic {k:Weights} {p:ℕ} (hp:transmits k p) (s:ℂ) (reg:∀m,s≠pole p m):
    DifferentiableAt ℂ (tower k p) s:=by
  have E:tower k p=part k p (fun _=>True):=by funext z;simp [tower,part,keep]
  rw [E];exact analytic_part hp _ s (fun m _=>reg m)

theorem principal {k:Weights} {p:ℕ} (hp:transmits k p) (j:ℕ):
    Tendsto (fun s:ℂ=>(s-pole p j)*tower k p s) (𝓝[≠] pole p j) (𝓝 (radial k p j:ℂ)):=by
  let rem:=part k p (fun m=>m≠j)
  have split (z:ℂ):tower k p z=term k p j z+rem z:=by
    simpa only [tower,rem,part,keep,ite_not] using ((complex_absolute hp z).of_norm.tsum_eq_add_tsum_ite j)
  have reg:DifferentiableAt ℂ rem (pole p j):=by
    apply analytic_part hp
    intro m ne eq;have :=same.mp eq;omega
  have G:ContinuousAt (fun z:ℂ=>(z-pole p j)*rem z) (pole p j):=
    (continuousAt_id.sub continuousAt_const).mul reg.continuousAt
  have Z:Tendsto (fun z:ℂ=>(z-pole p j)*rem z) (𝓝[≠] pole p j) (𝓝 0):=by
    simpa only [sub_self,zero_mul] using (G.continuousWithinAt (s:={pole p j}ᶜ)).tendsto
  have V:=Z.const_add (radial k p j:ℂ)
  rw [add_zero] at V;apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h:z-pole p j≠0:=sub_ne_zero.mpr hz
  rw [split,term,mul_add];field_simp [h]

def hit (p L:ℕ):Prop:=p≤L ∧ (L-p)%4=0
instance (p L:ℕ):Decidable (hit p L):=by unfold hit;infer_instance
def mass (k:Weights) (p L:ℕ):ℝ:=if hit p L then radial k p ((L-p)/4) else 0

theorem hit_iff (p L:ℕ):hit p L ↔ ∃m,p+4*m=L:=by
  unfold hit;constructor
  · rintro ⟨h,h'⟩;exact ⟨(L-p)/4,by omega⟩
  · rintro ⟨m,hm⟩;omega

theorem any_energy {k:Weights} {p:ℕ} (hp:transmits k p) (L:ℕ):
    Tendsto (fun s:ℂ=>(s-pole L 0)*tower k p s) (𝓝[≠] pole L 0) (𝓝 (mass k p L:ℂ)):=by
  by_cases h:hit p L
  · have eq:pole p ((L-p)/4)=pole L 0:=by apply same.mpr;unfold hit at h;omega
    rw [←eq,mass,if_pos h];exact principal hp _
  · have r:∀m,pole L 0≠pole p m:=by
      intro m e;apply h;exact (hit_iff p L).mpr ⟨m,by have :=same.mp e;omega⟩
    have H:ContinuousAt (fun s:ℂ=>(s-pole L 0)*tower k p s) (pole L 0):=
      (continuousAt_id.sub continuousAt_const).mul (holomorphic hp _ r).continuousAt
    simpa only [mass,if_neg h,Complex.ofReal_zero,sub_self,zero_mul] using
      (H.continuousWithinAt (s:={pole L 0}ᶜ)).tendsto

def legs (k:Weights):Finset ℕ:=(range (high k+1)).filter (transmits k)
theorem live (k:Weights) (p:ℕ):p∈legs k ↔ transmits k p:=by
  simp only [legs,mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h=>⟨by have :=h.2.1;omega,h⟩⟩

def coupling (N:ℝ) (k:Weights) (p i j:ℕ) (t u:ℝ):ℝ:=
  K k p i j t u*scale N k*angular k p i j*
    ((-1:ℝ)^(i+j+(p-low k)/2)/((i.factorial:ℝ)*j.factorial*ends k p))

def color (N:ℝ) (k:Weights) (p i j:ℕ) (t u:ℝ) (s:ℂ):ℂ:=
  ∑'m,((residue N k p m i j t u:ℝ):ℂ)/(s-pole p m)

theorem original_color (N:ℝ) (k:Weights) (p i j:ℕ) (t u:ℝ) (s:ℂ):
    color N k p i j t u s=(coupling N k p i j t u:ℂ)*tower k p s:=by
  unfold color tower
  rw [←tsum_mul_left];apply tsum_congr;intro m
  have R:residue N k p m i j t u=coupling N k p i j t u*radial k p m:=rfl
  rw [R,Complex.ofReal_mul];unfold term;ring

/-- Full original fixed-polarization channel at shell s=L/2.
Multiple live exchanges hitting L are *added*, not assigned to an
arbitrary one. This identity continues to hold at true cancellations
and when an allowed trajectory has already terminated. -/
theorem channel_residue (N:ℝ) (k:Weights) (i j L:ℕ) (t u:ℝ):
    Tendsto (fun s:ℂ=>(s-pole L 0)*(∑p∈legs k,color N k p i j t u s))
      (𝓝[≠] pole L 0) (𝓝 (∑p∈legs k,(coupling N k p i j t u:ℂ)*(mass k p L:ℂ))):=by
  have F (s:ℂ) (p:ℕ):(s-pole L 0)*color N k p i j t u s=
      (coupling N k p i j t u:ℂ)*((s-pole L 0)*tower k p s):=by rw [original_color];ring
  simp only [Finset.mul_sum,F]
  apply tendsto_finsetSum;intro p hp
  exact (any_energy ((live k p).mp hp) L).const_mul _

#print axioms analytic_part
#print axioms principal
#print axioms channel_residue
end
end AdS4CFT3.MellinAllBPSMeromorphicExchange
