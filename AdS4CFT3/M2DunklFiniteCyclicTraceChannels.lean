import AdS4CFT3.M2DunklFinitePeriodKernels
import AdS4CFT3.M2DunklFinitePlacementTriangle
import AdS4CFT3.M2DunklFinitePowerTraceDrift
/-! # Cyclic cancellation in the genuine finite-rank trace ring
Triple traces need not be independent. They do obey cyclic symmetry
because these are multiplication operators; that symmetry alone
cancels the putative three-body tail in the cubic-period census.
No rank restriction or character-table inversion is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial TraceCensus
variable {N:ℕ}
def rotated {m:ℕ}(p:Places m):Places m:=
  ⟨(⟨middle p,by have h:=fills_all_gaps p;omega⟩,p.val.1),by
    change middle p+front p≤m;have h:=fills_all_gaps p;omega⟩

theorem rotation_legs {m:ℕ}(p:Places m):
    front (rotated p)=middle p ∧ middle (rotated p)=back p ∧ back (rotated p)=front p:=by
  refine ⟨rfl,?_,rfl⟩;change m-middle p-front p=back p;have h:=fills_all_gaps p;omega

theorem rotation_cube {m:ℕ}(p:Places m):rotated (rotated (rotated p))=p:=by
  apply Subtype.ext;apply Prod.ext <;>apply Fin.ext
  · change front (rotated (rotated (rotated p)))=front p
    rw [(rotation_legs _).1,(rotation_legs _).2.1,(rotation_legs _).2.2]
  · change back (rotated (rotated (rotated p)))=back p
    rw [(rotation_legs _).2.2,(rotation_legs _).1,(rotation_legs _).2.1]

def cyclicCut (m:ℕ):Equiv.Perm (Places m) where
  toFun:=rotated
  invFun:=fun p=>rotated (rotated p)
  left_inv:=rotation_cube
  right_inv:=rotation_cube

def tripleValue (N:ℕ)(s t u:ℕ):Wave N:=powerSum N s*powerSum N t*powerSum N u
def tripleChannel (N m:ℕ)(f:ℕ→ℕ→ℕ→ℂ):Wave N:=
  ∑p:Places m,C (f (front p) (middle p) (back p))*tripleValue N (front p) (middle p) (back p)

theorem cyclic_channel (m:ℕ)(f:ℕ→ℕ→ℕ→ℂ):
    tripleChannel N m (fun s t u=>f t u s)=tripleChannel N m f:=by
  have h:=Equiv.sum_comp (cyclicCut m) (fun p:Places m=>C (f (front p) (middle p) (back p))*
    tripleValue N (front p) (middle p) (back p))
  change (∑p:Places m,C (f (front (rotated p)) (middle (rotated p)) (back (rotated p)))*
     tripleValue N (front (rotated p)) (middle (rotated p)) (back (rotated p)))=_ at h
  simp only [(rotation_legs _).1,(rotation_legs _).2.1,(rotation_legs _).2.2] at h
  unfold tripleChannel;rw [←h];apply Finset.sum_congr rfl;intro p _;unfold tripleValue;ring

theorem cyclic_null_channel (m:ℕ)(f:ℕ→ℕ→ℕ→ℂ)
    (h:∀s t u,s+t+u=m→f s t u+f t u s+f u s t=0):
    tripleChannel N m f=0:=by
  have one:=cyclic_channel (N:=N) m f
  have two:=cyclic_channel (N:=N) m (fun s t u=>f t u s)
  have zero:tripleChannel N m f+tripleChannel N m (fun s t u=>f t u s)+
      tripleChannel N m (fun s t u=>f u s t)=0:=by
    unfold tripleChannel;rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero;intro p _
    rw [←add_mul,←add_mul,←map_add,←map_add,h _ _ _ (fills_all_gaps p),map_zero,zero_mul]
  change tripleChannel N m (fun s t u=>f u s t)=_ at two
  rw [two,one] at zero
  have z:(3:Wave N)*tripleChannel N m f=0:=by linear_combination zero
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

def tripleRemainder (m:ℕ)(s t u:ℕ):ℂ:=
  ((m:ℂ)+3)*(m+4)-6*cubicTripleWeight s t u

theorem actual_triple_tail_vanishes (m:ℕ):tripleChannel N m (tripleRemainder m)=0:=by
  apply cyclic_null_channel;intro s t u h;unfold tripleRemainder
  subst m;push_cast;linear_combination cyclic_triple_residual s t u

#print axioms actual_triple_tail_vanishes
end AdS4CFT3.M2DunklFinite
