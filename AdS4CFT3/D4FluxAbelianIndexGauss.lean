import AdS4CFT3.D4FluxAbelianIndexOneLoop

/-! # Two-node CS projection and the cyclic lens-orbifold index

A rank-one CS pair of levels (k,−k) first enforces equal GNO
charges through the common gauge angle. The second, relative,
Haar integral projects the complete one-loop coefficient to
matter charge km, keeping both flavor fugacities. Summing the
finitely many possible magnetic sectors at any order is precisely
the cyclic average of the unprojected free-multiplet determinant.
These are identities of the ordinary localized ABJM index,
coefficientwise; no restriction to the holomorphic scalar ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxAbelianIndexGauss
open MeasureTheory
open RankOneBF (T μ ch cs common_holonomy ch_neg ch_mean rootMean roots mean_character)
open D4FluxAbelianAllOrderFock (degree electric electric_bound sign spin State)
open D4FluxAbelianIndexOneLoop (determinant shell coefficient)
def weight {d:ℕ} (r s:ℂ) (v:State d):ℂ:=sign v*spin r s v
def index (d k:ℕ) (m:ℤ) (r s:ℂ):ℂ:=
  ∑v∈shell d,if electric v=(k:ℤ)*m then weight r s v else 0
def relative (d k:ℕ) (m:ℤ) (r s:ℂ):ℂ:=
  ∫t:T,ch ((k:ℤ)*m) t*(determinant d r s (-t)).coeff d ∂μ
theorem fixed_sector (d k:ℕ) (m:ℤ) (r s:ℂ):relative d k m r s=index d k m r s := by
  have expand (t:T):ch ((k:ℤ)*m) t*(determinant d r s (-t)).coeff d=
      ∑v∈shell d,weight r s v*ch ((k:ℤ)*m+ -electric v) t:=by
    rw [coefficient,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro v _;rw [ch_neg,AddCircle.fourier_add];unfold weight;ring
  unfold relative index;simp_rw [expand]
  rw [integral_finsetSum _ (fun v _=>((ch ((k:ℤ)*m+ -electric v)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)]
  apply Finset.sum_congr rfl;intro v _
  rw [integral_const_mul,ch_mean];split_ifs <;>simp_all <;>omega
theorem two_nodes (d k:ℕ) [NeZero k] (m t:ℤ) (r s:ℂ) (letters:ℤ→T→ℂ)
    (F:∀x,letters 0 x=(determinant d r s (-x)).coeff d):
    (∫x:T,∫y:T,cs k m t y x*letters (m-t) x ∂μ ∂μ)=
      if m=t then index d k m r s else 0 := by
  simp_rw [common_holonomy];by_cases h:m=t
  · subst t;simp only [ite_true,F];exact fixed_sector d k m r s
  · simp [h]
theorem finite_support (d k:ℕ) (m:ℤ) (r s:ℂ) (h:(d:ℤ)<abs ((k:ℤ)*m)):index d k m r s=0 := by
  unfold index;apply Finset.sum_eq_zero;intro v hv
  have deg:degree v=d:=(Finset.mem_filter.mp hv).2
  have b:=electric_bound v;rw [deg] at b
  have ne:electric v≠(k:ℤ)*m:=by intro e;rw [e] at b;omega
  simp [ne]
def cyclic (d k:ℕ) (r s:ℂ) (x:T):ℂ:=rootMean k x (fun y=>(determinant d r s y).coeff d)
theorem cyclic_project (d k:ℕ) [NeZero k] (r s:ℂ) (x:T):
    cyclic d k r s x=∑v∈shell d,if (k:ℤ)∣electric v then weight r s v*ch (electric v) x else 0 := by
  unfold cyclic rootMean;simp_rw [coefficient]
  rw [Finset.sum_comm,Finset.mul_sum];apply Finset.sum_congr rfl;intro v _
  simp only [←Finset.mul_sum];rw [mul_left_comm,←rootMean,mean_character];split_ifs <;>simp [weight]
def fluxes (d k:ℕ):Finset ℤ:=(shell d).image (fun v=>electric v/(k:ℤ))
theorem weighted_sectors (d k:ℕ) [NeZero k] (r s:ℂ) (x:T):
    (∑m∈fluxes d k,index d k m r s*ch ((k:ℤ)*m) x)=cyclic d k r s x := by
  classical
  rw [cyclic_project];unfold index;simp_rw [Finset.sum_mul];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v hv
  have kn:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  by_cases eq:(k:ℤ)∣electric v
  · rw [if_pos eq];obtain ⟨p,hp⟩:=eq
    have only (m:ℤ):electric v=(k:ℤ)*m ↔m=p:=by
      rw [hp];constructor
      · intro e;exact (mul_left_cancel₀ kn e).symm
      · rintro rfl;rfl
    rw [Finset.sum_eq_single p]
    · simp [hp]
    · intro m hm notp;simp [(only m).not.mpr notp]
    · intro hp';exfalso;apply hp';apply Finset.mem_image.mpr
      refine ⟨v,hv,?_⟩;rw [hp,Int.mul_ediv_cancel_left _ kn]
  · rw [if_neg eq];apply Finset.sum_eq_zero;intro m _
    have n:electric v≠(k:ℤ)*m:=fun e=>eq ⟨m,e⟩
    simp [n]
end AdS4CFT3.D4FluxAbelianIndexGauss
#print axioms AdS4CFT3.D4FluxAbelianIndexGauss.two_nodes
#print axioms AdS4CFT3.D4FluxAbelianIndexGauss.weighted_sectors
