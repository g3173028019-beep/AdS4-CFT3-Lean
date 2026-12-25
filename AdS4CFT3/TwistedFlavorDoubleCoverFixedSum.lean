import AdS4CFT3.TwistedFlavorDoubleCoverSpectralDescent
import AdS4CFT3.TwistedFlavorDoubleCoverDetCost
/-! # Exact finite-rank recursion for a whole physical vacuum sector
The sum here is over ALL order-two-center-fixed active Weyl orbits, not
only a distinguished covering root. It is bijective with reduced active
Weyl orbits whose odd Jacobian does not vanish on a square-root
representative. The center action on the complementary sector is not
discarded. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical
def OddAdmissible {m k:ℕ}{τ:ℂ}{Y:Four}(o:Orbit m k τ (squareY Y)):Prop:=
  ∃z:Point m,o.val=supportOrbit (squarePoint z) ∧ (oddJac k Y z).det≠0
def Admissible (m k:ℕ)(τ:ℂ)(Y:Four):={o:Orbit m k τ (squareY Y)//OddAdmissible o}
def oddSeed {m k:ℕ}{τ:ℂ}{Y:Four}(o:Admissible m k τ Y):Point m:=o.property.choose
theorem odd_seed_data {m k:ℕ}{τ:ℂ}{Y:Four}(o:Admissible m k τ Y):
    o.val.val=supportOrbit (squarePoint (oddSeed o)) ∧ (oddJac k Y (oddSeed o)).det≠0:=o.property.choose_spec

theorem every_preimage_admissible {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    {q:Fixed m k τ Y}{o:Orbit m k τ (squareY Y)}(d:Descends q o):OddAdmissible o:=by
  obtain ⟨z,qo,oo⟩:=d
  have s:=every_weighted_rep hk (fun i=>pow_ne_zero _ (yn i)) oo
  have b:=every_weighted_rep (by omega:0<2*k) yn qo
  have nz(u:Cartan m):z u≠0:=by intro e;apply s.2.2.2.1 u;change z u^2=0;rw [e];norm_num
  exact ⟨z,oo,(original_cover_active_iff nz s.2.2.2.2.1 s.1 s.2.2.1).mp b.2.2.1⟩

theorem from_odd_seed {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    (o:Orbit m k τ (squareY Y)){z:Point m}(oo:o.val=supportOrbit (squarePoint z))(odd:(oddJac k Y z).det≠0):
    ∃q:Fixed m k τ Y,q.val.val=supportOrbit (liftPoint z) ∧ Descends q o:=by
  have s:=every_weighted_rep hk (fun i=>pow_ne_zero _ (yn i)) oo
  have nz(u:Cartan m):z u≠0:=by intro e;apply s.2.2.2.1 u;change z u^2=0;rw [e];norm_num
  let q:=mk (liftPoint z) ((original_cover_iff k τ Y z).mpr s.1)
      ((original_cover_active_iff nz s.2.2.2.2.1 s.1 s.2.2.1).mpr odd)
  exact ⟨⟨q,original_rep_is_lift_fixed (z:=z) rfl⟩,rfl,z,rfl,oo⟩

def reduceFixed {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(q:Fixed m k τ Y):Admissible m k τ Y:=
  ⟨(fixed_descends hk yn q).choose,every_preimage_admissible hk yn (fixed_descends hk yn q).choose_spec⟩
theorem reduction_certificate {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(q:Fixed m k τ Y):
    Descends q (reduceFixed hk yn q).val:=(fixed_descends hk yn q).choose_spec
theorem full_sector_bijection {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    Function.Bijective (reduceFixed (m:=m) (τ:=τ) hk yn):=by
  constructor
  · intro q r eq
    have a:=reduction_certificate hk yn q
    rw [eq] at a
    exact single_valued_ascent hk yn a (reduction_certificate hk yn r)
  · intro o
    obtain ⟨q,_,d⟩:=from_odd_seed hk yn o.val (odd_seed_data o).1 (odd_seed_data o).2
    exact ⟨q,Subtype.ext (single_valued_descent hk yn (reduction_certificate hk yn q) d)⟩
def fixedEquiv {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):Fixed m k τ Y≃Admissible m k τ Y:=
  Equiv.ofBijective (reduceFixed hk yn) (full_sector_bijection hk yn)

theorem any_reduced_rep_weight {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)
    {q:Fixed m k τ Y}{o:Orbit m k τ (squareY Y)}{z:Point m}
    (d:Descends q o)(oo:o.val=supportOrbit (squarePoint z))(odd:(oddJac k Y z).det≠0):
    weight q.val=weight o^2*(detRatio k Y z)^2:=by
  obtain ⟨r,shape,rd⟩:=from_odd_seed hk yn o oo odd
  have eq:=single_valued_ascent hk yn d rd;subst r
  have s:=every_weighted_rep hk (fun i=>pow_ne_zero _ (yn i)) oo
  have b:=every_weighted_rep (by omega:0<2*k) yn shape
  have nz(u:Cartan m):z u≠0:=by intro e;apply s.2.2.2.1 u;change z u^2=0;rw [e];norm_num
  have sr:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1:=s.1
  have wd:fourHandle k τ (squareY Y) (squarePoint z)=weight o:=s.2.1
  rw [←b.2.1,original_handle_recursion nz s.2.2.2.2.1 sr,wd,on_solution_jac sr];rfl

def fixedFinite {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0):Fintype (Fixed m k τ Y):=by
  letI :Finite (Orbit (m+m) (2*k) τ Y):=finite_support (by omega) yn
  unfold Fixed;exact Fintype.ofFinite _
def admissibleFinite {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0):Fintype (Admissible m k τ Y):=by
  letI :Finite (Orbit m k τ (squareY Y)):=finite_support hk (fun i=>pow_ne_zero _ (yn i))
  unfold Admissible;exact Fintype.ofFinite _

def fixedSectorSum {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):ℂ:=by
  letI:Fintype (Fixed m k τ Y):=fixedFinite hk yn
  exact ∑q:Fixed m k τ Y,weight q.val

def reducedSectorSum {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):ℂ:=by
  letI:Fintype (Admissible m k τ Y):=admissibleFinite hk yn
  exact ∑o:Admissible m k τ Y,weight o.val^2*(detRatio k Y (oddSeed o))^2

theorem exact_fixed_sector_sum {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    fixedSectorSum (m:=m) (τ:=τ) hk yn=reducedSectorSum (m:=m) (τ:=τ) hk yn:=by
  letI:Fintype (Fixed m k τ Y):=fixedFinite hk yn
  letI:Fintype (Admissible m k τ Y):=admissibleFinite hk yn
  let E:Fixed m k τ Y≃Admissible m k τ Y:=fixedEquiv hk yn
  let f:=fun o:Admissible m k τ Y=>weight o.val^2*(detRatio k Y (oddSeed o))^2
  have row(q:Fixed m k τ Y):weight q.val=f (E q):=any_reduced_rep_weight hk yn (reduction_certificate hk yn q)
    (odd_seed_data (E q)).1 (odd_seed_data (E q)).2
  change (∑q:Fixed m k τ Y,weight q.val)=∑o:Admissible m k τ Y,f o
  simp_rw [row];exact Equiv.sum_comp E f

#print axioms full_sector_bijection
#print axioms exact_fixed_sector_sum
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

