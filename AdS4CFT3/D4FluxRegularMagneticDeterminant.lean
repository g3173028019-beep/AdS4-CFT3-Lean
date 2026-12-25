import AdS4CFT3.D4FluxCriticalGNOOscillators
import AdS4CFT3.D4FluxSeparatedScalarTrace

/-! # The localized determinant at a regular nonzero matched GNO charge

When all magnetic eigenvalues are distinct and none vanishes, both
gauge groups break to the Cartan. The saturated determinant has no
Weyl roots. In each of its N diagonal entries two matter scalars
remain, chosen by the sign of that eigenvalue. This is an equality
of the actual polynomials in the retained color angles and flavor
fugacities, not a postulated factorization of a BPS Hilbert space. -/
noncomputable section
namespace AdS4CFT3.D4FluxRegularMagneticDeterminant
open MeasureTheory
open RankOneBF (ch)
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost maxOcc letter)
open D4FluxAnyRankResidualWeylIntegral (Color Root)
open D4FluxIndexHaarProjection (Holonomy character at_edge)
open D4FluxAbelianAllOrderFock (Local cap deg includeAtom fermion flav charge1)
open D4FluxSaturatedMagneticDeterminant (selected slack factors)
open D4FluxCriticalGNOOscillators (classification active)
open D4FluxUnitChargeScalarPair (boson)
open D4FluxSeparatedScalarTrace (line det)
def orientation {n:ℕ} (m:Flux n) (i:Fin n):Bool:=decide (0<m i)
def sign {n:ℕ} (m:Flux n) (i:Fin n):ℤ:=if orientation m i then 1 else -1
def flavor {n:ℕ} (m:Flux n) (r s:ℂ) (i:Fin n):ℂ:=if orientation m i then r else s
def scalar (d:ℕ) (o b:Bool):Local d:=(o,false,b,0)
theorem different (d:ℕ) (o:Bool):scalar d o false≠scalar d o true:=by simp [scalar]
theorem with_sign {n:ℕ} (m:Flux n) (i:Fin n) (Z:m i≠0) (o:Bool):
    ((0<m i ∧ o=true) ∨ (m i<0 ∧ o=false)) ↔o=orientation m i := by
  by_cases P:0<m i
  · have N:¬m i<0:=by omega
    simp [orientation,P,N]
  · have N:m i<0:=by omega
    simp [orientation,P,N]
theorem matched {n d:ℕ} (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0)
    (i j:Fin n) (a:Local d):
    slack m m (.inl (i,j,a))=0 ↔ j=i ∧ ∃b:Bool,a=scalar d (orientation m i) b := by
  rcases a with ⟨o,f,b,u⟩
  rw [D4FluxCriticalGNOOscillators.matter]
  change (m i=m j ∧ f=false ∧ u.val=0 ∧ ((0<m i ∧ o=true) ∨ (m i<0 ∧ o=false))) ↔ _
  rw [with_sign m i (Z i)]
  constructor
  · rintro ⟨e,rfl,h,rfl⟩;have U:u=0:=Fin.ext h;subst u;exact ⟨(I e).symm,b,rfl⟩
  · rintro ⟨rfl,c,e⟩;simp [scalar] at e;rcases e with ⟨rfl,rfl,rfl,rfl⟩;simp
theorem root_absent {n d:ℕ} (m:Flux n) (I:Function.Injective m) (a:Root n):
    slack (d:=d) m m (.inr a)≠0 := by
  intro e;apply a.property;apply I;simpa only [ite_self] using (D4FluxCriticalGNOOscillators.adjoint m m a).1 e
theorem gauge_factor {n:ℕ} (d:ℕ) (m:Flux n) (i:Fin n) (b:Bool) (r s:ℂ) (x:Holonomy (Color n)):
    (∑j,entry m m r s x (.inl (i,i,scalar d (orientation m i) b)) j)=
      boson d ((if b then flavor m r s i else (flavor m r s i)⁻¹) * ch (sign m i) (x (true,i)-x (false,i))) := by
  rw [D4FluxIndexWeylRelabel.factor]
  cases O:orientation m i <;>
    simp [D4FluxIndexWeylRelabel.ordinaryFactor,boson,scalar,entry,maxOcc,cost,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,
      cap,deg,includeAtom,fermion,flav,charge1,D4FluxAbelianIndexOneLoop.kind,sign,flavor,O,at_edge]
open Classical in
theorem at_pair {n:ℕ} (d:ℕ) (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0) (i j:Fin n) (r s:ℂ) (x:Holonomy (Color n)):
    (∏a:Local d,if slack m m (.inl (i,j,a))=0 then ∑u,entry m m r s x (.inl (i,j,a)) u else 1)=
    if j=i then line d (sign m) (flavor m r s) x i else 1 := by
  classical
  by_cases E:j=i
  · subst j;rw [if_pos rfl]
    let S:Finset (Local d):={scalar d (orientation m i) true,scalar d (orientation m i) false}
    have A (b:Bool):slack m m (.inl (i,i,scalar d (orientation m i) b))=0:=(matched m I Z _ _ _).2 ⟨rfl,b,rfl⟩
    rw [←Finset.prod_subset (Finset.subset_univ S)]
    · simp [S,A,gauge_factor,line,different,Ne.symm (different d (orientation m i))]
    · intro a _ ne;have H:slack m m (.inl (i,i,a))≠0:=by
        intro e;obtain ⟨b,rfl⟩:=((matched m I Z _ _ _).1 e).2;cases b <;>simp [S] at ne
      rw [if_neg H]
  · rw [if_neg E];apply Finset.prod_eq_one;intro a _
    rw [if_neg (fun e=>E ((matched m I Z _ _ _).mp e).1)]
theorem determinant {n:ℕ} (d:ℕ) (m:Flux n) (I:Function.Injective m) (Z:∀i,m i≠0) (r s:ℂ) (x:Holonomy (Color n)):
    selected (d:=d) m m r s x=det d (sign m) (flavor m r s) x := by
  classical
  simp only [selected,Fintype.prod_sum_type,factors,Fintype.prod_prod_type,at_pair d m I Z,root_absent m I,ite_false,
    Finset.prod_ite_eq',Finset.mem_univ,ite_true,Finset.prod_const_one,mul_one,det]
end AdS4CFT3.D4FluxRegularMagneticDeterminant
#print axioms AdS4CFT3.D4FluxRegularMagneticDeterminant.determinant
