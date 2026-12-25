import AdS4CFT3.D4FluxGaugeCenterSelection
import AdS4CFT3.D4FluxPauliWindowFour

/-! # The doubled-grade-four compact determinant at zero magnetic charge

Every bifundamental weight keeps both independently charged SU(2) flavor
polarizations. At this grade the derivative descendants begin too high, but
the undifferentiated fermions do not. Their one-particle weights carry the
opposite flavor doublet at a fixed color orientation. The formula below is
for the coefficient of the original two-node localization polynomial and
not a replacement defined by counting singlets in a free scalar ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxQuarticColorDeterminant
open Polynomial (C X)
open RankOneBF (T ch)
open D4FluxNonabelianOrdinaryIndexShell (Flux cost loop entry maxOcc letter)
open D4FluxIndexHaarProjection (Holonomy probability character edge at_edge)
open D4FluxAnyRankResidualWeylIntegral (Color density)
open D4FluxAbelianAllOrderFock (Local includeAtom cap deg charge1 fermion flav)
open D4FluxPerturbativeColorPolynomials (Matter oneLine adjoints)
open D4FluxCubicBosonFermionShell (pauli)
open D4FluxUnitChargeScalarPair (boson)
open D4FluxGaugeCenterSelection (Covariant distribution)
open D4FluxPauliWindowFour (Through multiply transitive reflexive discard products)
abbrev Osc (n:ℕ):=Fin n×Fin n×Bool
def orientation (o:Bool):ℤ:=if o then 1 else -1
def w {n:ℕ} (o:Bool) (u:ℂ) (a:Osc n) (x:Holonomy (Color n)):ℂ:=
  (if a.2.2 then u else u⁻¹)*character (edge (true,a.2.1) (false,a.1) (orientation o)) x
def scalars {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=distribution 4 Finset.univ (w o u) x
def fermions {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=∏a:Osc n,pauli (w o u a x)
def spin {n:ℕ} (o:Bool) (u:ℂ) (x:Holonomy (Color n)):ℂ:=∑a:Osc n,w o u a x
def B {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)):=scalars true r x*scalars false s x
def F {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)):=spin true s x+spin false r x
theorem cell {n d:ℕ} (r s:ℂ) (i j:Fin n) (a:Local d) (x:Holonomy (Color n)):
    oneLine r s x (i,j,a)=D4FluxAbelianIndexOneLoop.line a r s (x (true,j)-x (false,i)) := by
  rw [oneLine,D4FluxIndexWeylRelabel.factor,D4FluxAbelianIndexOneLoop.range_line]
  simp [D4FluxIndexWeylRelabel.ordinaryFactor,maxOcc,cost,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,
    at_edge,D4FluxAbelianIndexOneLoop.amp]
def shortened {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)) (a:Matter n 4):Polynomial ℂ:=
  let o:=a.2.2.1
  let f:=a.2.2.2.1
  let v:Osc n:=(a.1,a.2.1,a.2.2.2.2.1)
  if a.2.2.2.2.2=0 then
    if f then pauli (w o (if o then s else r) v x) else boson 4 (w o (if o then r else s) v x)
  else 1
theorem discard_derivatives {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)) (a:Matter n 4):
    Through 4 (oneLine r s x a) (shortened r s x a) := by
  rcases a with ⟨i,j,o,f,b,h⟩;rw [cell];fin_cases h
  · cases f
    · change Through 4 (D4FluxAbelianIndexOneLoop.line (d:=4) (o,false,b,0) _ _ _) _
      rw [D4FluxCubicBosonFermionShell.scalar_atom 4];simp only [shortened,ite_true,Bool.false_eq_true,ite_false,w,at_edge,orientation]
      exact reflexive _ _
    · rw [D4FluxAbelianIndexOneLoop.fermion_line _ (by rfl)]
      cases o <;>cases b <;>simp [shortened,pauli,w,at_edge,orientation,includeAtom,deg,flav,charge1,fermion,reflexive]
  · cases f
    · rw [D4FluxAbelianIndexOneLoop.boson_line _ (by rfl)]
      simp [shortened,deg,fermion,includeAtom,Finset.sum_range_succ,reflexive]
    · rw [D4FluxAbelianIndexOneLoop.fermion_line _ (by rfl)]
      change Through 4 (1-C _*X^7) 1
      exact discard (by decide) _
theorem regroup {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)):
    (∏a:Matter n 4,shortened r s x a)=B r s x*(fermions true s x*fermions false r x) := by
  change (∏a:Fin n×Fin n×Bool×Bool×Bool×Fin 2,shortened r s x a)=_
  simp only [B,scalars,distribution,fermions,Fintype.prod_prod_type,Fintype.prod_bool,Fin.prod_univ_two,
    shortened,ite_true,ite_false,Bool.false_eq_true,(by decide : (1:Fin 2)≠0),mul_one]
  simp only [Finset.prod_mul_distrib];ac_rfl
theorem matter {n:ℕ} (r s:ℂ) (x:Holonomy (Color n)):
    Through 4 (∏a:Matter n 4,oneLine r s x a) (B r s x*pauli (F r s x)) := by
  apply transitive (products _ _ _ (fun a _=>discard_derivatives r s x a))
  rw [regroup];apply multiply (reflexive _ _)
  exact transitive (multiply (D4FluxPauliWindowFour.collective Finset.univ _) (D4FluxPauliWindowFour.collective Finset.univ _)) (D4FluxPauliWindowFour.pairs _ _)
theorem actual (n:ℕ) (r s:ℂ) (x:Holonomy (Color n)):
    (loop 4 (0:Flux n) 0 r s x).coeff 4=density x*((B r s x).coeff 4-F r s x*(B r s x).coeff 1) := by
  rw [loop,Fintype.prod_sum_type,adjoints,mul_comm,Polynomial.coeff_C_mul];congr 1
  change (∏a:Matter n 4,oneLine r s x a).coeff 4=_
  rw [matter r s x 4 le_rfl,D4FluxPauliWindowFour.subtract]
theorem w_charge {n:ℕ} (o:Bool) (u:ℂ) (a:Osc n):Covariant (orientation o) (w o u a):=
  D4FluxGaugeCenterSelection.scalar (D4FluxGaugeCenterSelection.edge_charge _ _ _) _
theorem grade_charge {n:ℕ} (o:Bool) (j:ℕ) (u:ℂ):
    Covariant ((j:ℤ)*orientation o) (fun x:Holonomy (Color n)=>(scalars o u x).coeff j) :=
  D4FluxGaugeCenterSelection.graded 4 j Finset.univ _ _ (fun a _=>w_charge o u a)
theorem spin_charge {n:ℕ} (o:Bool) (u:ℂ):Covariant (orientation o) (spin (n:=n) o u):=by
  intro a x;unfold spin;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;exact w_charge o u i a x
end AdS4CFT3.D4FluxQuarticColorDeterminant
#print axioms AdS4CFT3.D4FluxQuarticColorDeterminant.actual
