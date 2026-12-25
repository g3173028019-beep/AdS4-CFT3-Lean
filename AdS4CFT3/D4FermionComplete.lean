import AdS4CFT3.D4FermionModes
import AdS4CFT3.CP2ChargedComplete
/-! All signed polynomial fermion modes together are dense in the full
L² spin^c field of each normal chirality. The middle horizontal grade
and the charged scalar/top sections are exhausted separately. -/
noncomputable section
namespace AdS4CFT3.D4FermionComplete
open CP2OneForm D4FermionModes CP2ChargedComplete
open CP2FormBand (H)
open CP2FormL2 (U VecL Horizontal)
open ProjectiveSectionL2 (poly sector block all_tests charged charge_orthogonal)
abbrev FL:=U × VecL × U
def z0 : U→L[ℂ]FL:=ContinuousLinearMap.inl ℂ _ _
def z1 : VecL→L[ℂ]FL:=(ContinuousLinearMap.inr ℂ _ _).comp (ContinuousLinearMap.inl ℂ _ _)
def z2 : U→L[ℂ]FL:=(ContinuousLinearMap.inr ℂ _ _).comp (ContinuousLinearMap.inr ℂ _ _)
def ev (x:Field):FL:=(poly 2 x.1,evalV x.2.1,poly 2 x.2.2)
theorem low_ev (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b):ev (lower o e f)=
 (e-h1 o) • z0 (poly 2 f.val.val)+z1 (G f):=by
 apply Prod.ext
 · change poly 2 ((e-h1 o) • f.val.val)=(e-h1 o) • poly 2 f.val.val+0;rw [map_smul,add_zero]
 · apply Prod.ext
   · change G f=(e-h1 o) • (0:VecL)+G f;simp
   · change poly 2 0=(e-h1 o) • (0:U)+0;simp
theorem up_ev (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b):ev (upper o e f)=
 (e-h1 o) • z2 (poly 2 f.val.val)+z1 (C f):=by
 apply Prod.ext
 · change poly 2 0=(e-h1 o) • (0:U)+0;simp
 · apply Prod.ext
   · change C f=(e-h1 o) • (0:VecL)+C f;simp
   · change poly 2 ((e-h1 o) • f.val.val)=(e-h1 o) • poly 2 f.val.val+0;rw [map_smul,add_zero]
theorem pair_span {X:Type*} [AddCommGroup X] [Module ℂ X] {W:Submodule ℂ X} {u v:X} {d p m:ℂ}
 (ne:p≠m) (hp:(p-d) • u+v∈W) (hm:(m-d) • u+v∈W):u∈W ∧ v∈W:=by
 have mul:(p-m) • u∈W:=by
  convert W.sub_mem hp hm using 1;module
 have first:u∈W:=by
  have h:=W.smul_mem (p-m)⁻¹ mul;simpa [smul_smul,sub_ne_zero.mpr ne] using h
 refine ⟨first,?_⟩
 simpa using W.sub_mem hp (W.smul_mem (p-d) first)
theorem distinct (o:Bool) (j:ℕ):E0 o true j≠E0 o false j ∧ E2 o true j≠E2 o false j:=by
 have r (u v:ℕ) (h:0<u+v):((j:ℂ)+u/2)≠(-(j:ℂ)-v/2):=by
  intro f;have e:=congrArg Complex.re f;push_cast at e;simp at e
  have hv:(0:ℝ)<(u:ℝ)+v:=by exact_mod_cast h
  linarith [Nat.cast_nonneg (α:=ℝ) j]
 cases o <;> constructor
 · exact r 3 5 (by decide)
 · exact r 1 5 (by decide)
 · exact r 5 1 (by decide)
 · exact r 5 3 (by decide)
theorem line_dense (q:ℤ) {W:Submodule ℂ FL} (w:IsClosed (W:Set FL)) (F:U→L[ℂ]FL)
 (Hh:∀a b (f:H a b),(a:ℤ)-b=q→F (poly 2 f.val.val)∈W) (u:U) (hu:u∈sector 2 q):F u∈W:=by
 let L:sector 2 q→L[ℂ]FL:=F.comp (sector 2 q).subtypeL
 let N:=W.comap L.toLinearMap
 have nc:IsClosed (N:Set (sector 2 q)):=w.preimage L.continuous
 letI:CompleteSpace N:=nc.completeSpace_coe
 have full:N=⊤:=by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr;intro x hx;change x=0;apply Subtype.ext;apply all_tests 2 x.val
  intro a b f;by_cases e:(a:ℤ)-b=q
  · let v:sector 2 q:=⟨poly 2 f.val.val,e ▸ charged 2 f.val.property⟩
    have h:v∈N:=Hh a b f e
    exact (Submodule.mem_orthogonal' _ _).mp hx v h
  · exact charge_orthogonal 2 (Ne.symm e) x.property (charged 2 f.val.property)
 have z:(⟨u,hu⟩:sector 2 q)∈N:=by rw [full];trivial
 exact z
def r (o:Bool):ℕ:=if o then 0 else 1
def physical (o:Bool) (x:FL):Prop:=x.1∈sector 2 (n o:ℤ) ∧ Horizontal x.2.1 ∧
 equivariant (r o) x.2.1 ∧ x.2.2∈sector 2 (-(ns o:ℤ))
theorem full (o:Bool) (W:Submodule ℂ FL) (w:IsClosed (W:Set FL))
 (low:∀j sign (f:H (j+n o) j),ev (lower o (E0 o sign j) f)∈W)
 (up:∀j sign (g:H j (j+ns o)),ev (upper o (E2 o sign j) g)∈W)
 (x:FL) (hx:physical o x):x∈W:=by
 have A (j) (f:H (j+n o) j):z0 (poly 2 f.val.val)∈W ∧ z1 (G f)∈W:=
  pair_span (distinct o j).1 (low_ev _ _ _ ▸ low j true f) (low_ev _ _ _ ▸ low j false f)
 have B (j) (g:H j (j+ns o)):z2 (poly 2 g.val.val)∈W ∧ z1 (C g)∈W:=
  pair_span (distinct o j).2 (up_ev _ _ _ ▸ up j true g) (up_ev _ _ _ ▸ up j false g)
 have u:z0 x.1∈W:=by
  apply line_dense (n o:ℤ) w z0 _ _ hx.1
  intro a b f e;have E:a=b+n o:=by omega
  subst a;exact (A _ f).1
 have t:z2 x.2.2∈W:=by
  apply line_dense (-(ns o:ℤ)) w z2 _ _ hx.2.2.2
  intro a b f e;have E:b=a+ns o:=by omega
  subst b;exact (B _ f).1
 have m:z1 x.2.1∈W:=by
  let M:=W.comap z1.toLinearMap
  have c:IsClosed (M:Set VecL):=w.preimage z1.continuous
  change x.2.1∈M
  cases o with
  | false=>exact twist_minus_two M c (fun j f=>(A j f).2) (fun j f=>(B j f).2) _ hx.2.2.1 hx.2.1
  | true=>exact twist_minus_one M c (fun j f=>(A j f).2) (fun j f=>(B j f).2) _ hx.2.2.1 hx.2.1
 have e:z0 x.1+z1 x.2.1+z2 x.2.2=x:=by
  rcases x with ⟨x0,xm,x2⟩;change ((x0,0,0)+(0,xm,0)+(0,0,x2):FL)=(x0,xm,x2);simp
 rw [←e];exact W.add_mem (W.add_mem u m) t
end AdS4CFT3.D4FermionComplete
#print axioms AdS4CFT3.D4FermionComplete.full
