import AdS4CFT3.TwistedABJMActualSplitPhysicalCellRecovery
import Mathlib.Analysis.Convex.Jensen
import AdS4CFT3.TwistedABJMActualSplitPhysicalCommonOffset
/-! # Sharp recovery on a trial lattice with arbitrary variable microscopic marks

The true K is concave in its physical angle on the entire
strict natural interval. Periodically pair a finite trial
lattice of m sites, using the positive two-arm upper estimate
K(s d,alpha)+K(s(m-d),alpha), d the cyclic displacement.
For each cyclic displacement the exact arithmetic mean of
the paired marks is the full cell angular mean. Concavity
therefore bounds the genuine variable-mark trial energy by
m K(0,mean)+m mass(K(mean))/s. No local angular continuity,
wall clearance uniformity, or constant actual marks is assumed.
This is the matching uniform-in-marks recovery building block
for the minimax continuum functional.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
open AdS4CFT3.Twisted
variable {a b:ℝ}

theorem actual_split_physical_kernel_angle_concave(P:actualSplitNaturalParameters a b)(t:ℝ):
    ConcaveOn ℝ (actualSplitAllowedAngles a b) (fun α=>actualSplitPhysicalKernel a b α t):=by
  have H:=actual_split_joint_pair_angle_concave a b P t (actual_split_physical_zero_allowed P)
  refine ⟨H.1,?_⟩
  intro x X y Y c d c0 d0 E
  have Z:=H.1 X Y c0 d0 E
  have I:=H.2 X Y c0 d0 E
  have K(q:ℝ)(Q:q∈actualSplitAllowedAngles a b):
      actualSplitPhysicalKernel a b q t=actualSplitJointPairPotential a b t q-max t 0+actualSplitPhysicalBulkOffset a b 0:=
    (actual_split_physical_pair_common_exact P Q t).symm
  simp only [smul_eq_mul] at Z I ⊢
  rw [K _ X,K _ Y,K _ Z]
  let C:= -max t 0+actualSplitPhysicalBulkOffset a b 0
  have T:=add_le_add I (show C≤C from le_rfl)
  convert T using 1
  · unfold C
    linear_combination (-max t 0+actualSplitPhysicalBulkOffset a b 0)*E
  · unfold C;ring

def actualSplitMarkedMean{m:ℕ}(δ:Fin m→ℝ):ℝ:=(∑i:Fin m,δ i)/(m:ℝ)

theorem actual_split_marked_mean_allowed{m:ℕ}(hm:0<m)(δ:Fin m→ℝ)
    (OK:∀i,δ i∈actualSplitAllowedAngles a b):actualSplitMarkedMean δ∈actualSplitAllowedAngles a b:=by
  have m0:0<(m:ℝ):=by exact_mod_cast hm
  have L:=Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin m))) ⟨⟨0,hm⟩,mem_univ _⟩
    (f:=fun _=>-b) (g:=δ) (fun i _=>(OK i).1)
  have U:=Finset.sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin m))) ⟨⟨0,hm⟩,mem_univ _⟩
    (f:=δ) (g:=fun _=>a) (fun i _=>(OK i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at L U
  change -b<actualSplitMarkedMean δ∧actualSplitMarkedMean δ<a
  unfold actualSplitMarkedMean
  exact ⟨(lt_div_iff₀ m0).mpr (by linarith),(div_lt_iff₀ m0).mpr (by linarith)⟩

theorem actual_split_marked_permuted_kernel_jensen{m:ℕ}(hm:0<m)
    (P:actualSplitNaturalParameters a b)(δ:Fin m→ℝ)(OK:∀i,δ i∈actualSplitAllowedAngles a b)
    (σ:Equiv.Perm (Fin m))(t:ℝ):
    (∑i:Fin m,actualSplitPhysicalKernel a b ((δ i+δ (σ i))/2) t)≤
      (m:ℝ)*actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) t:=by
  have m0:0<(m:ℝ):=by exact_mod_cast hm
  let w(i:Fin m):ℝ:=(m:ℝ)⁻¹
  let f(i:Fin m):ℝ:=(δ i+δ (σ i))/2
  have H:∀i∈(univ:Finset (Fin m)),0≤w i:=fun _ _=>by unfold w;positivity
  have S:(∑i:Fin m,w i)=1:=by simp [w,nsmul_eq_mul,m0.ne']
  have R:∀i∈(univ:Finset (Fin m)),f i∈actualSplitAllowedAngles a b:=by
    intro i _
    exact ⟨by dsimp [f];linarith [(OK i).1,(OK (σ i)).1],
      by dsimp [f];linarith [(OK i).2,(OK (σ i)).2]⟩
  have E:∑i:Fin m,δ (σ i)=∑i:Fin m,δ i:=Equiv.sum_comp σ δ
  have Q:(∑i:Fin m,w i*f i)=actualSplitMarkedMean δ:=by
    have Z:(∑i:Fin m,(δ i+δ (σ i))/2)=∑i:Fin m,δ i:=by
      rw [←Finset.sum_div,Finset.sum_add_distrib,E]
      ring
    unfold w f actualSplitMarkedMean
    rw [←Finset.mul_sum,Z]
    ring
  have J:∑i:Fin m,w i*actualSplitPhysicalKernel a b (f i) t≤
      actualSplitPhysicalKernel a b (∑i:Fin m,w i*f i) t:=
    (actual_split_physical_kernel_angle_concave P t).le_map_sum H S R
  rw [Q] at J
  simp only [w,←Finset.mul_sum] at J
  rw [←div_eq_inv_mul,div_le_iff₀ m0] at J
  simpa only [f,mul_comm] using J

theorem actual_split_periodic_distance_upper{m:ℕ}[NeZero m]
    (P:actualSplitNaturalParameters a b){α:ℝ}(A:α∈actualSplitAllowedAngles a b)
    {s:ℝ}(s0:0<s)(i j:Fin m):
    actualSplitPhysicalKernel a b α (s*((i+j).val:ℝ)-s*(i.val:ℝ))≤
      actualSplitPhysicalKernel a b α (s*(j.val:ℝ))+
        actualSplitPhysicalKernel a b α (s*((m:ℝ)-(j.val:ℝ))):=by
  have I:i.val<m:=i.isLt
  have J:j.val<m:=j.isLt
  rw [Fin.val_add]
  by_cases H:i.val+j.val<m
  · rw [Nat.mod_eq_of_lt H,Nat.cast_add,show s*((i.val:ℝ)+(j.val:ℝ))-s*(i.val:ℝ)=s*(j.val:ℝ) by ring]
    exact le_add_of_nonneg_right (actual_split_physical_kernel_bounds P A _).1
  · have E:(i.val+j.val)%m=i.val+j.val-m:=by
      have V:i.val+j.val<2*m:=by omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [E,Nat.cast_sub (by omega),Nat.cast_add,
      show s*((i.val:ℝ)+(j.val:ℝ)-(m:ℝ))-s*(i.val:ℝ)= -(s*((m:ℝ)-(j.val:ℝ))) by ring]
    have F:actualSplitPhysicalKernel a b α (-(s*((m:ℝ)-(j.val:ℝ))))=
        actualSplitPhysicalKernel a b α (s*((m:ℝ)-(j.val:ℝ))):=by simp [actualSplitPhysicalKernel]
    rw [F]
    exact le_add_of_nonneg_left (actual_split_physical_kernel_bounds P A _).1

theorem actual_split_periodic_marked_pair_upper{m:ℕ}(hm:0<m)
    (P:actualSplitNaturalParameters a b)(δ:Fin m→ℝ)(OK:∀i,δ i∈actualSplitAllowedAngles a b)
    {s:ℝ}(s0:0<s):
    (∑i:Fin m,∑j:Fin m,actualSplitPhysicalKernel a b ((δ i+δ j)/2) (s*(j.val:ℝ)-s*(i.val:ℝ)))≤
      (m:ℝ)*(∑j:Fin m,(actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) (s*(j.val:ℝ))+
        actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) (s*((m:ℝ)-(j.val:ℝ))))):=by
  letI : NeZero m := ⟨hm.ne'⟩
  let K(i j:Fin m):ℝ:=actualSplitPhysicalKernel a b ((δ i+δ j)/2) (s*(j.val:ℝ)-s*(i.val:ℝ))
  let V(i j:Fin m):ℝ:=actualSplitPhysicalKernel a b ((δ i+δ (i+j))/2) (s*(j.val:ℝ))+
      actualSplitPhysicalKernel a b ((δ i+δ (i+j))/2) (s*((m:ℝ)-(j.val:ℝ)))
  have E(i:Fin m):(∑j:Fin m,K i j)=(∑j:Fin m,K i (i+j)):=(Equiv.sum_comp (Equiv.addLeft i) (K i)).symm
  have F(i j:Fin m):K i (i+j)≤V i j:=by
    have A:((δ i+δ (i+j))/2)∈actualSplitAllowedAngles a b:=
      ⟨by linarith [(OK i).1,(OK (i+j)).1],by linarith [(OK i).2,(OK (i+j)).2]⟩
    exact actual_split_periodic_distance_upper P A s0 i j
  have G(j:Fin m):(∑i:Fin m,V i j)≤(m:ℝ)*
      (actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) (s*(j.val:ℝ))+
        actualSplitPhysicalKernel a b (actualSplitMarkedMean δ) (s*((m:ℝ)-(j.val:ℝ)))):=by
    have U:=actual_split_marked_permuted_kernel_jensen hm P δ OK (Equiv.addRight j) (s*(j.val:ℝ))
    have W:=actual_split_marked_permuted_kernel_jensen hm P δ OK (Equiv.addRight j) (s*((m:ℝ)-(j.val:ℝ)))
    unfold V
    rw [Finset.sum_add_distrib,mul_add]
    exact add_le_add U W
  change (∑i:Fin m,∑j:Fin m,K i j)≤_
  calc
    _=∑i:Fin m,∑j:Fin m,K i (i+j):=Finset.sum_congr rfl fun i _=>E i
    _≤∑i:Fin m,∑j:Fin m,V i j:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>F i j
    _=∑j:Fin m,∑i:Fin m,V i j:=Finset.sum_comm
    _≤_:=by rw [Finset.mul_sum];exact Finset.sum_le_sum fun j _=>G j

#print axioms actual_split_periodic_marked_pair_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
