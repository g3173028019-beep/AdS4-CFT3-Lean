import AdS4CFT3.CP2FormBand
/-! Explicit extension by one frequency level. The radial summand is the
old form space, since ρ=1 on S⁵. Horizontal gradients and primitive
curls are constructed from genuine trace-free polynomial spaces. -/
noncomputable section
namespace AdS4CFT3.CP2FormSplit
open CP2FormBand CP2OneForm ProjectiveBiform MvPolynomial
def Rv (v:V):V:=fun i=>rho*v i
theorem radialR (v:V):radial (Rv v)=rho*radial v:=by
 simp [radial,Rv,Finset.mul_sum,mul_left_comm]
theorem TR (v:V):T (Rv v)=radial v+rho*T v:=by
 simp [T,Rv,pderiv_mul,(pderiv_mixedRadius 2 _).2,radial,Finset.sum_add_distrib,Finset.mul_sum,mul_comm,add_comm]
theorem SR (v:V):S (Rv v)=rho*S v:=by simp [S,Rv,pderiv_mul,(pderiv_mixedRadius 2 _).1];ring
theorem Tadd (v u:V):T (v+u)=T v+T u:=by simp [T,Finset.sum_add_distrib]
theorem Sadd (v u:V):S (v+u)=S v+S u:=by simp [S];ring
theorem radialAdd (v u:V):radial (v+u)=radial v+radial u:=by simp [radial,mul_add,Finset.sum_add_distrib]
abbrev Triple (m:ℕ):=Level m × H (m+1) (m+1) × H m (m+3)
def insert (m:ℕ) (x:Triple m):V:=Rv (val x.1)+grad (m+1) x.2.1.val.val+curl x.2.2.val.val
theorem insert_horizontal (m:ℕ) (x:Triple m):radial (insert m x)=0:=by
 simp [insert,radialAdd,radialR,horizontal,grad_horizontal x.2.1.val.property,curl_horizontal]
private theorem addwise (m:ℕ) (v v':V) (f f' g g':P):
 Rv (v+v')+grad m (f+f')+curl (g+g')=(Rv v+grad m f+curl g)+(Rv v'+grad m f'+curl g'):=by
 funext i;fin_cases i <;> simp [Rv,grad,curl,mul_add,add_mul,Matrix.vecHead,Matrix.vecTail] <;> ring
private theorem smulwise (m:ℕ) (a:ℂ) (v:V) (f g:P):
 Rv (a • v)+grad m (a • f)+curl (a • g)=a • (Rv v+grad m f+curl g):=by
 funext i;fin_cases i <;> simp [Rv,grad,curl,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,Matrix.vecHead,Matrix.vecTail] <;> ring
def step (m:ℕ):Triple m→ₗ[ℂ]Level (m+1) where
 toFun x:=⟨fun i=>⟨insert m x i,(Bi (m+1) (m+2)).add_mem ((Bi (m+1) (m+2)).add_mem
    (mixed_raise_mem 2 (x.1.val i).property) (grad_mem m x.2.1.val i)) (curl_mem m x.2.2.val i)⟩,
    Subtype.ext (insert_horizontal m x)⟩
 map_add' x y:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  exact congrFun (addwise (m+1) (val x.1) (val y.1) x.2.1.val.val y.2.1.val.val x.2.2.val.val y.2.2.val.val) i
 map_smul' a x:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  exact congrFun (smulwise (m+1) a (val x.1) x.2.1.val.val x.2.2.val.val) i
theorem cancel_trace {a b:ℕ} {q:P} (hq:q∈Bi a b) (h:mixedTrace 2 (rho*q)=0):q=0:=
 biform_fischer_injective 2 a b 0 q hq (by simpa using h)
theorem squeeze {a b:ℕ} {q f:P} {c:ℂ} (hc:c≠0) (hq:q∈Bi a b)
 (hf:mixedTrace 2 f=0) (e:rho*q=c • f):f=0 ∧ q=0:=by
 have z:=cancel_trace hq (show mixedTrace 2 (rho*q)=0 by rw [e,map_smul,hf,smul_zero])
 rw [z,mul_zero] at e
 exact ⟨(smul_eq_zero.mp e.symm).resolve_left hc,z⟩
theorem rho_ne:rho≠0:=by
 intro hz;have e:=congrArg (MvPolynomial.eval (fun _:MixedIndex 2=>(1:ℂ))) hz
 norm_num [rho,mixedRadius,Fin.sum_univ_three] at e
theorem no_prior_zero (v:Level 0):v=0:=by
 haveI:Module.Finite ℂ (Bi 0 1):=biSpace_finite 2 0 1
 haveI:Module.Finite ℂ (Raw 0):=inferInstanceAs (Module.Finite ℂ (Fin 3 → Bi 0 1))
 haveI:Subsingleton (Level 0):=(Module.finrank_zero_iff (R:=ℂ) (M:=Level 0)).mp empty_rank
 exact Subsingleton.elim _ _
theorem step_zero (m:ℕ):∀x:Triple m,step m x=0→x=0:=by
 rintro ⟨v,f,g⟩ h
 have E:Rv (val v)+grad (m+1) f.val.val+curl g.val.val=0:=congrArg val h
 have A:=congrArg T E;have B:=congrArg S E
 simp only [Tadd,TR,horizontal,zero_add,(scalar_singular (m+1) f).1,
      (primitive_singular m g).1,add_zero] at A
 simp only [Sadd,SR,(scalar_singular (m+1) f).2,add_zero,(primitive_singular m g).2] at B
 have T0:T 0=0:=by simp [T]
 have S0:S 0=0:=by simp [S]
 rw [T0] at A;rw [S0] at B
 let c:ℂ:=((m:ℂ)+1)*(m+1+2);let d:ℂ:=((m:ℂ)+2)*(m+3)
 have hc:c≠0:=by dsimp [c];exact_mod_cast Nat.mul_ne_zero (Nat.succ_ne_zero m) (by omega : m+1+2≠0)
 have hd:d≠0:=by dsimp [d];exact_mod_cast Nat.mul_ne_zero (by omega:m+2≠0) (by omega:m+3≠0)
 have t:rho*T (val v)=c • f.val.val:=by
  simp only [c,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_one,map_natCast,map_ofNat];push_cast at A;linear_combination A
 have s:rho*S (val v)=d • g.val.val:=by
  simp only [d,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat];linear_combination B
 have ff:f.val.val=0:=(squeeze hc (T_mem v) f.property t).1
 have gg:g.val.val=0:=by
  cases m with
  | zero=>rw [no_prior_zero v] at s
          have z:S (val (0:Level 0))=0:=S0
          rw [z,mul_zero] at s;exact (smul_eq_zero.mp s.symm).resolve_left hd
  | succ m=>exact (squeeze hd (S_mem v) g.property s).1
 have f0:f=0:=Subtype.ext (Subtype.ext ff)
 have g0:g=0:=Subtype.ext (Subtype.ext gg)
 subst f;subst g
 have V0:v=0:=by
  apply Subtype.ext;funext i;apply Subtype.ext
  have h:=congrFun E i
  simp [Rv,grad,curl] at h
  fin_cases i <;> simp [Rv,grad,curl,Pi.zero_apply] at h <;> exact h.resolve_left rho_ne
 simp [V0]
theorem step_inj (m:ℕ):Function.Injective (step m):=by
 intro x y h;apply sub_eq_zero.mp;apply step_zero m
 rw [map_sub,h,sub_self]
end AdS4CFT3.CP2FormSplit
#print axioms AdS4CFT3.CP2FormSplit.step_inj
