import AdS4CFT3.CP2ChargedBand
import AdS4CFT3.CP2FormSplit
/-! The complete finite horizontal filtration in arbitrary bidegree, not
only Hopf-neutral one-forms. Each step constructs actual spinor partners
using the Chern gradient and the primitive curl. -/
noncomputable section
namespace AdS4CFT3.CP2ChargedSplit
open CP2OneForm CP2ChargedBand ProjectiveBiform MvPolynomial
open CP2FormBand (Bi H)
open CP2FormSplit (Rv radialR TR SR Tadd Sadd radialAdd squeeze rho_ne)
abbrev Triple (a b:ℕ):=Level a b × H (a+1) b × H a (b+2)
def insert (a b:ℕ) (x:Triple a b):V:=Rv (val x.1)+grad (a+1) x.2.1.val.val+curl x.2.2.val.val
theorem insert_horizontal (a b:ℕ) (x:Triple a b):radial (insert a b x)=0:=by
 simp [insert,radialAdd,radialR,horizontal,grad_horizontal x.2.1.val.property,curl_horizontal]
private theorem addwise (m:ℕ) (v v':V) (f f' g g':P):
 Rv (v+v')+grad m (f+f')+curl (g+g')=(Rv v+grad m f+curl g)+(Rv v'+grad m f'+curl g'):=by
 funext i;fin_cases i <;> simp [Rv,grad,curl,mul_add,add_mul,Matrix.vecHead,Matrix.vecTail] <;> ring
private theorem smulwise (m:ℕ) (a:ℂ) (v:V) (f g:P):
 Rv (a • v)+grad m (a • f)+curl (a • g)=a • (Rv v+grad m f+curl g):=by
 funext i;fin_cases i <;> simp [Rv,grad,curl,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,Matrix.vecHead,Matrix.vecTail] <;> ring
def step (a b:ℕ):Triple a b→ₗ[ℂ]Level (a+1) (b+1) where
 toFun x:=⟨fun i=>⟨insert a b x i,(Bi (a+1) (b+1)).add_mem ((Bi (a+1) (b+1)).add_mem
    (mixed_raise_mem 2 (x.1.val i).property) (gmem a b x.2.1.val i)) (cmem a (b+1) x.2.2.val i)⟩,
    Subtype.ext (insert_horizontal a b x)⟩
 map_add' x y:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  exact congrFun (addwise (a+1) (val x.1) (val y.1) x.2.1.val.val y.2.1.val.val x.2.2.val.val y.2.2.val.val) i
 map_smul' z x:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  exact congrFun (smulwise (a+1) z (val x.1) x.2.1.val.val x.2.2.val.val) i
theorem vanish0 (b:ℕ) (v:Level 0 b):v=0:=by
 haveI:Module.Finite ℂ (Bi 0 b):=biSpace_finite 2 0 b
 haveI:Module.Finite ℂ (Raw 0 b):=inferInstanceAs (Module.Finite ℂ (Fin 3 → Bi 0 b))
 have E:=rank 0 b
 haveI:Subsingleton (Level 0 b):=(Module.finrank_zero_iff (R:=ℂ) (M:=Level 0 b)).mp (by simpa using E)
 exact Subsingleton.elim _ _
theorem Tzero (a:ℕ) (v:Level a 0):T (val v)=0:=by
 apply Finset.sum_eq_zero;intro i _;apply MvPolynomial.ext;intro u
 simp only [dw,MvPolynomial.coeff_pderiv,MvPolynomial.coeff_zero]
 have Z:(v.val i).val.coeff (u+Finsupp.single (.inr i) 1)=0:=by
  by_contra nz;have H:=(v.val i).property nz
  simp only [map_add,Finsupp.weight_single,one_smul] at H
  have e:=congrArg Prod.snd H;change (Finsupp.weight (biWeight 2) u).2+1=0 at e;omega
 simpa [val,ambient,Z]
theorem step_zero (a b:ℕ):∀x:Triple a b,step a b x=0→x=0:=by
 rintro ⟨v,f,g⟩ h
 have E:Rv (val v)+grad (a+1) f.val.val+curl g.val.val=0:=congrArg val h
 have A:=congrArg T E;have B:=congrArg S E
 simp only [Tadd,TR,horizontal,zero_add,gsing,Tcurl,add_zero] at A
 simp only [Sadd,SR,Sgrad,add_zero,csing] at B
 have T0:T 0=0:=by simp [T]
 have S0:S 0=0:=by simp [S]
 rw [T0] at A;rw [S0] at B
 let c:ℂ:=((a:ℂ)+1)*(b+2);let d:ℂ:=((a:ℂ)+2)*(b+2)
 have hc:c≠0:=by dsimp [c];exact_mod_cast Nat.mul_ne_zero (Nat.succ_ne_zero a) (by omega : b+2≠0)
 have hd:d≠0:=by dsimp [d];exact_mod_cast Nat.mul_ne_zero (by omega:a+2≠0) (by omega:b+2≠0)
 have t:rho*T (val v)=c • f.val.val:=by
  simp only [c,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_one,map_natCast,map_ofNat];push_cast at A;linear_combination A
 have s:rho*S (val v)=d • g.val.val:=by
  simp only [d,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat];push_cast at B;linear_combination B
 have ff:f.val.val=0:=by
  cases b with
  | zero=>rw [Tzero,mul_zero] at t;exact (smul_eq_zero.mp t.symm).resolve_left hc
  | succ b=>exact (squeeze hc (Tmem v) f.property t).1
 have gg:g.val.val=0:=by
  cases a with
  | zero=>rw [vanish0 b v] at s
          have z:S (val (0:Level 0 b))=0:=S0
          rw [z,mul_zero] at s;exact (smul_eq_zero.mp s.symm).resolve_left hd
  | succ a=>exact (squeeze hd (Smem v) g.property s).1
 have f0:f=0:=Subtype.ext (Subtype.ext ff)
 have g0:g=0:=Subtype.ext (Subtype.ext gg)
 subst f;subst g
 have V0:v=0:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  have h:=congrFun E i
  simp [Rv,grad,curl] at h
  fin_cases i <;> simp [Rv,grad,curl,Pi.zero_apply] at h <;> exact h.resolve_left rho_ne
 simp [V0]
instance (a b:ℕ):Module.Finite ℂ (Bi a b):=biSpace_finite 2 a b
instance (a b:ℕ):Module.Finite ℂ (Raw a b):=inferInstanceAs (Module.Finite ℂ (Fin 3→Bi a b))
instance (a b:ℕ):Module.Finite ℂ (Level a b):=inferInstanceAs (Module.Finite ℂ ↥(LinearMap.ker (radMap a b)))
instance (a b:ℕ):Module.Finite ℂ (H a b):=inferInstanceAs (Module.Finite ℂ ↥(ProjectiveBiform.harmonicBiforms 2 a b))
instance (a b:ℕ):Module.Free ℂ (H a b):=by
 letI:AddCommGroup (H a b):=Module.addCommMonoidToAddCommGroup ℂ
 exact Module.Free.of_divisionRing ℂ _
instance (a b:ℕ):Module.Free ℂ (Level a b):=by
 letI:AddCommGroup (Level a b):=Module.addCommMonoidToAddCommGroup ℂ
 exact Module.Free.of_divisionRing ℂ _
theorem bijective (a b:ℕ):Function.Bijective (step a b):=by
 letI:AddCommGroup (H (a+1) b × H a (b+2)):=Module.addCommMonoidToAddCommGroup ℂ
 have inj:Function.Injective (step a b):=by
  intro x y h;apply sub_eq_zero.mp;apply step_zero a b;rw [map_sub,h,sub_self]
 have r:Module.finrank ℂ (Triple a b)=Module.finrank ℂ (Level (a+1) (b+1)):=by
  change Module.finrank ℂ (_×(_×_))=_
  rw [Module.finrank_prod,Module.finrank_prod];exact increment a b
 letI:AddCommGroup (Triple a b):=Module.addCommMonoidToAddCommGroup ℂ
 letI:AddCommGroup (Level (a+1) (b+1)):=Module.addCommMonoidToAddCommGroup ℂ
 exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℂ) (f:=step a b) r).mp inj⟩
end AdS4CFT3.CP2ChargedSplit
#print axioms AdS4CFT3.CP2ChargedSplit.bijective
