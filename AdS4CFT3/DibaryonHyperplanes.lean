import AdS4CFT3.ProjectiveHyperplane
/-! Actual moduli of linear wrapped CP² branes in CP³: hyperplanes
are projective dual covectors, not an assumed collective-coordinate count.
A CP¹ pencil of such branes sweeps each point off its base CP¹ once. -/
noncomputable section
namespace AdS4CFT3.DibaryonHyperplanes
open ToricLift ToricProjective Module
open scoped LinearAlgebra.Projectivization
abbrev Dual4:=Module.Dual ℂ (E 3)
abbrev Mods:=ℙ ℂ Dual4
def ker (x:Mods):Submodule ℂ (E 3):=Projectivization.lift (fun f:{g:Dual4//g≠0}=>f.val.ker) (by
  intro f g a h;have A:a≠0:=by intro e;rw [e,zero_smul] at h;exact f.property h
  rw [h];ext w;change a*g.val w=0 ↔ g.val w=0;simp [A]) x
@[simp] theorem ker_mk (f:Dual4) (h:f≠0):ker (Projectivization.mk ℂ f h)=f.ker:=rfl
theorem surj (f:Dual4) (hf:f≠0):Function.Surjective f:=surjective_of_ne_zero_of_finrank_eq_one (K:=ℂ) (by simp) hf
theorem ker_unique : Function.Injective ker:=by
  intro x y h;induction x using Projectivization.ind with | h f hf =>
    induction y using Projectivization.ind with | h g hg =>
      rw [ker_mk,ker_mk] at h
      obtain ⟨v,hv⟩:=surj g hg 1
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2;refine ⟨f v,?_⟩
      ext w;have z:w-(g w) • v∈g.ker:=by change g _=0;simp [hv]
      rw [←h] at z;change f (w-g w • v)=0 at z
      simp only [map_sub,map_smul,smul_eq_mul] at z;change f v*g w=f w;linear_combination -z
theorem ker_codim (x:Mods):finrank ℂ (E 3 ⧸ ker x)=1:=by
  induction x using Projectivization.ind with | h f hf =>
    rw [ker_mk,(f.quotKerEquivRange).finrank_eq,LinearMap.range_eq_top.mpr (surj f hf),finrank_top,Module.finrank_self]
theorem all_hyperplanes (W:Submodule ℂ (E 3)) (h:finrank ℂ (E 3 ⧸ W)=1):∃! x:Mods,ker x=W:=by
  let e:(E 3 ⧸ W) ≃ₗ[ℂ] ℂ:=LinearEquiv.ofFinrankEq _ _ (by simpa using h)
  let f:Dual4:=e.toLinearMap.comp W.mkQ
  have hs:Function.Surjective f:=e.surjective.comp W.mkQ_surjective
  have nz:f≠0:=by intro eq;obtain ⟨v,hv⟩:=hs 1;rw [eq] at hv;exact zero_ne_one hv
  have base:ker (Projectivization.mk ℂ f nz)=W:=by rw [ker_mk];ext v;change e (W.mkQ v)=0 ↔ v∈W;rw [EmbeddingLike.map_eq_zero_iff];exact Submodule.Quotient.mk_eq_zero _
  exact ⟨Projectivization.mk ℂ f nz,base,fun y hy=>ker_unique (hy.trans base.symm)⟩
def pencilMap:E 1→ₗ[ℂ] Dual4 where
  toFun l:={
    toFun:=fun z=>l 0*z 1-l 1*z 0
    map_add':=fun v w=>by change l 0*(v 1+w 1)-l 1*(v 0+w 0)=(l 0*v 1-l 1*v 0)+(l 0*w 1-l 1*w 0);ring
    map_smul':=fun a v=>by change l 0*(a*v 1)-l 1*(a*v 0)=a*(l 0*v 1-l 1*v 0);ring}
  map_add' l m:=by ext v;change (l 0+m 0)*v 1-(l 1+m 1)*v 0=(l 0*v 1-l 1*v 0)+(m 0*v 1-m 1*v 0);ring
  map_smul' a l:=by ext v;change (a*l 0)*v 1-(a*l 1)*v 0=a*(l 0*v 1-l 1*v 0);ring
theorem pencil_injective:Function.Injective pencilMap:=by
  intro l m h
  have e₀:=congrArg (fun f:Dual4=>f (WithLp.toLp 2 ![1,0,0,0])) h
  have e₁:=congrArg (fun f:Dual4=>f (WithLp.toLp 2 ![0,1,0,0])) h
  change l 0*0-l 1*1=m 0*0-m 1*1 at e₀;change l 0*1-l 1*0=m 0*1-m 1*0 at e₁
  apply PiLp.ext;intro i;fin_cases i <;> simp_all
def pencil:P 1→Mods:=Projectivization.map _ pencil_injective
theorem incidence_mk (l:E 1) (hl:l≠0) (z:E 3):z∈ker (pencil (Projectivization.mk ℂ l hl)) ↔ l 0*z 1=l 1*z 0:=by
  change l 0*z 1-l 1*z 0=0 ↔ _;exact sub_eq_zero
def pair (z:E 3):E 1:=WithLp.toLp 2 ![z 0,z 1]
theorem unique_ruling (z:E 3) (hz:pair z≠0):∃! x:P 1,z∈ker (pencil x):=by
  refine ⟨Projectivization.mk ℂ (pair z) hz,(incidence_mk _ _ _).2 (mul_comm _ _),?_⟩
  intro x;induction x using Projectivization.ind with | h l hl =>
    intro H;rw [incidence_mk] at H;apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    by_cases h:z 0=0
    · have h1:z 1≠0:=by intro h1;apply hz;apply PiLp.ext;intro i;fin_cases i;exact h;exact h1
      have L:l 0=0:=by rw [h,mul_zero,mul_eq_zero] at H;exact H.resolve_right h1
      refine ⟨l 1/z 1,?_⟩;apply PiLp.ext;intro i;fin_cases i
      · change (l 1/z 1)*z 0=l 0;rw [h,L,mul_zero]
      · change (l 1/z 1)*z 1=l 1;field_simp
    · refine ⟨l 0/z 0,?_⟩;apply PiLp.ext;intro i;fin_cases i
      · change (l 0/z 0)*z 0=l 0;field_simp
      · change (l 0/z 0)*z 1=l 1;field_simp;linear_combination H
theorem base_locus (z:E 3) (h:pair z=0) (x:P 1):z∈ker (pencil x):=by
  induction x using Projectivization.ind with | h l hl =>
    rw [incidence_mk,show z 0=0 from congrArg (fun v:E 1=>v 0) h,show z 1=0 from congrArg (fun v:E 1=>v 1) h,mul_zero,mul_zero]
def fiberVector (l:E 1) (w:E 2):E 3:=WithLp.toLp 2 ![l 0*w 0,l 1*w 0,w 1,w 2]
theorem actual_fiber (l:E 1) (hl:l≠0):Set.range (fiberVector l)=(ker (pencil (Projectivization.mk ℂ l hl)):Set (E 3)):=by
  ext z;constructor
  · rintro ⟨w,rfl⟩;apply (incidence_mk l hl _).2;change l 0*(l 1*w 0)=l 1*(l 0*w 0);ring
  · intro H;change z∈ker _ at H;rw [incidence_mk] at H
    by_cases h:l 0=0
    · have B:l 1≠0:=by intro e;apply hl;apply PiLp.ext;intro i;fin_cases i;exact h;exact e
      have Z:z 0=0:=by rw [h,zero_mul,eq_comm,mul_eq_zero] at H;exact H.resolve_left B
      refine ⟨WithLp.toLp 2 ![z 1/l 1,z 2,z 3],?_⟩
      apply PiLp.ext;intro i;fin_cases i
      · change l 0*(z 1/l 1)=z 0;rw [h,Z,zero_mul]
      · change l 1*(z 1/l 1)=z 1;field_simp
      · rfl
      · rfl
    · refine ⟨WithLp.toLp 2 ![z 0/l 0,z 2,z 3],?_⟩
      apply PiLp.ext;intro i;fin_cases i
      · change l 0*(z 0/l 0)=z 0;field_simp
      · change l 1*(z 0/l 0)=z 1;field_simp;linear_combination -H
      · rfl
      · rfl
end AdS4CFT3.DibaryonHyperplanes
#print axioms AdS4CFT3.DibaryonHyperplanes.all_hyperplanes
#print axioms AdS4CFT3.DibaryonHyperplanes.unique_ruling
#print axioms AdS4CFT3.DibaryonHyperplanes.actual_fiber
