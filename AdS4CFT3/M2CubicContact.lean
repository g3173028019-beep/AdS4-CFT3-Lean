import AdS4CFT3.M2RankThreeCubic
/-! # The Weyl contact of two primitive cubic protected currents
The quartic term is explicitly six-shuffle Weyl ordering, not an inferred normal ordering. -/
namespace AdS4CFT3.M2CubicContact
noncomputable section
variable {A:Type*} [Ring A] [Algebra ℝ A]
def quartic (x y:A):A:=(1/6:ℝ) • (x*(x*(y*y))+x*(y*(x*y))+x*(y*(y*x))+y*(x*(x*y))+y*(x*(y*x))+y*(y*(x*x)))
def m (x y:A) (h:ℝ) (i j k:ℕ):A:=h^k • (x^i*y^j)
lemma y_power (x y:A) (h:ℝ) (hc:x*y-y*x=h • (1:A)) (n:ℕ):
    y*x^(n+1)=x^(n+1)*y-(((n+1:ℕ):ℝ)*h) • x^n:=by
  have hy:y*x=x*y-h • (1:A):=by rw [←hc];abel
  induction n with
  | zero=>simpa using hy
  | succ n ih=>
    calc
      _=(y*x^(n+1))*x:=by rw [pow_succ x (n+1),mul_assoc]
      _=(x^(n+1)*y-(((n+1:ℕ):ℝ)*h) • x^n)*x:=by rw [ih]
      _=x^(n+1)*(y*x)-(((n+1:ℕ):ℝ)*h) • x^(n+1):=by rw [sub_mul,smul_mul_assoc,←pow_succ,mul_assoc]
      _=_:=by rw [hy,mul_sub,mul_smul_comm,mul_one,←mul_assoc,←pow_succ]
              push_cast;module
lemma lx (x y:A) (h:ℝ) (i j k:ℕ):x*m x y h i j k=m x y h (i+1) j k:=by
  rw [m,m,mul_smul_comm,←mul_assoc,←pow_succ']
lemma lyz (x y:A) (h:ℝ) (j k:ℕ):y*m x y h 0 j k=m x y h 0 (j+1) k:=by
  simp only [m,pow_zero,one_mul,mul_smul_comm,←pow_succ']
lemma ly (x y:A) (h:ℝ) (hc:x*y-y*x=h • (1:A)) (i j k:ℕ):
    y*m x y h (i+1) j k=m x y h (i+1) (j+1) k - ((i+1:ℕ):ℝ) • m x y h i j (k+1):=by
  simp only [m,mul_smul_comm,←mul_assoc,y_power _ _ _ hc,sub_mul,smul_mul_assoc,smul_sub,smul_smul]
  rw [mul_assoc,←pow_succ',pow_succ];congr 2;ring
lemma m0 (x y:A) (h:ℝ):m x y h 0 0 0=1:=by simp [m]
def walk (x y:A) (h:ℝ):List Bool→A
| []=>m x y h 0 0 0
| true::l=>x*walk x y h l
| false::l=>y*walk x y h l
lemma pair_normal (x y:A) (h:ℝ) (hc:x*y-y*x=h • (1:A)):
    quartic x y=m x y h 2 2 0-(2:ℝ) • m x y h 1 1 1+(1/2:ℝ) • m x y h 0 0 2:=by
  have he:quartic x y=(1/6:ℝ) • (
    walk x y h [true,true,false,false]+walk x y h [true,false,true,false]+walk x y h [true,false,false,true]+
    walk x y h [false,true,true,false]+walk x y h [false,true,false,true]+walk x y h [false,false,true,true]):=by
    simp [quartic,walk,m0]
  rw [he];simp only [walk,mul_sub,mul_add,mul_smul_comm,lx,ly _ _ _ hc,lyz,smul_smul]
  norm_num1;module
lemma cube_normal (x y:A) (h:ℝ) (hc:x*y-y*x=h • (1:A)):
    x^3*y^3-y^3*x^3=(9:ℝ) • m x y h 2 2 1-(18:ℝ) • m x y h 1 1 2+(6:ℝ) • m x y h 0 0 3:=by
  have he:x^3*y^3-y^3*x^3=walk x y h [true,true,true,false,false,false]-walk x y h [false,false,false,true,true,true]:=by simp [walk,m0];noncomm_ring
  rw [he];simp only [walk,mul_sub,mul_add,mul_smul_comm,lx,ly _ _ _ hc,lyz,smul_smul]
  norm_num1;module
theorem cubic_weyl (x y:A) (h:ℝ) (hc:x*y-y*x=h • (1:A)):
    x^3*y^3-y^3*x^3=(9*h) • quartic x y+((3/2:ℝ)*h^3) • (1:A):=by
  rw [cube_normal _ _ _ hc,pair_normal _ _ _ hc];simp only [m,pow_zero,pow_one,one_mul,mul_one,one_smul];module
open M2MatrixWard M2CubicPrimitive M2RankThreeCubic MesonPolarization
abbrev Row:=ℤ×List (Color 3)
def stencil (t:Term):List Row:=
  let a:=t.1.1
  let b:=t.1.2.1
  let c:=t.1.2.2
  let n:=t.2
  [(n,[a,b,c]),(-n,[a,b]),(-n,[a,c]),(-n,[b,c]),(n,[a]),(n,[b]),(n,[c])]
/-- Keep the displayed finite polarization certificate atomic when a kernel conversion
compares operators; its unfolding equation is available explicitly for the integer census. -/
opaque rowCertificate : {r:List Row // r=labels.flatMap stencil}:=⟨labels.flatMap stencil,rfl⟩
def rows:List Row:=rowCertificate.val
lemma rows_spec:rows=labels.flatMap stencil:=rowCertificate.property
def coef (r:Row):ℝ:=r.1/54
def linearSymbol (r:List (Color 3)):P 3:=(r.map MvPolynomial.X).sum
def symbol (l:List Row):P 3:=(l.map (fun t=>coef t • (linearSymbol t.2)^3)).sum
lemma polar (x y z:P 3) (w:ℝ):
  w • (x+y+z)^3+(-w) • (x+y)^3+(-w) • (x+z)^3+(-w) • (y+z)^3+w • x^3+w • y^3+w • z^3=(6*w) • (x*y*z):=by
  simp only [Algebra.smul_def,map_mul,map_neg,map_ofNat];ring
lemma stencil_poly (t:Term):symbol (stencil t)=polyT t:=by
  rcases t with ⟨⟨a,b,c⟩,w⟩
  simp only [symbol,stencil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,linearSymbol,add_zero,coef,Int.cast_neg,neg_div]
  let x:P 3:=MvPolynomial.X a
  let y:P 3:=MvPolynomial.X b
  let z:P 3:=MvPolynomial.X c
  calc _=(6*((w:ℝ)/54)) • (x*y*z):=by simpa only [add_assoc,x,y,z] using polar x y z ((w:ℝ)/54)
       _=_:=by rw [show 6*((w:ℝ)/54)=w/9 by ring];simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,polyT,coeffT];dsimp [x,y,z];ring
lemma symbol_flat (l:List Term):symbol (l.flatMap stencil)=poly l:=by
  induction l with
  | nil=>simp [symbol,poly]
  | cons t ts ih=>
    change symbol (stencil t++ts.flatMap stencil)=polyT t+poly ts
    rw [show ∀a b,symbol (a++b)=symbol a+symbol b by intro a b;simp [symbol],stencil_poly,ih]
theorem primitive_cubes:primitive 3=symbol rows:=by rw [literal,rows_spec,symbol_flat]
open scoped IsMulCommutative
def pSite (z:Config 3) (p:Spinor):Subalgebra ℝ (Op 3):=Algebra.adjoin ℝ (Set.range (M z p))
local instance (z:Config 3) (p:Spinor):IsMulCommutative (pSite z p):=by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨c,rfl⟩ _ ⟨d,rfl⟩ _
  apply sub_eq_zero.mp
  rw [M,M,elementary];simp [jump,field,skew,mul_comm p.1 p.2]
def siteX (z:Config 3) (p:Spinor) (c:Color 3):pSite z p:=⟨M z p c,Algebra.subset_adjoin (Set.mem_range_self _)⟩
def bind (z:Config 3) (p:Spinor):P 3→ₐ[ℝ]pSite z p:=MvPolynomial.aeval (siteX z p)
def quant (z:Config 3) (p:Spinor):P 3→ₐ[ℝ]Op 3:=(pSite z p).val.comp (bind z p)
@[simp] lemma quant_X (z:Config 3) (p:Spinor) (c:Color 3):quant z p (MvPolynomial.X c)=M z p c:=by simp [quant,bind,siteX]
def lin (z:Config 3) (p:Spinor) (l:List (Color 3)):Op 3:=(l.map (M z p)).sum
lemma lin_eq (z:Config 3) (p:Spinor) (l:List (Color 3)):quant z p (linearSymbol l)=lin z p l:=by
  rw [linearSymbol,map_list_sum,lin,List.map_map];apply congrArg List.sum;apply List.map_congr_left;intro c _;exact quant_X _ _ _
def centered (z:Config 3) (p:Spinor):Op 3:=quant z p (primitive 3)
lemma actual_trace (z:Config 3) (p:Spinor):centered z p=((trPower (fun i j=>siteX z p (i,j)) 3:pSite z p):Op 3):=by
  change ((bind z p (trPower (generic 3) 3):pSite z p):Op 3)=_
  apply congrArg (fun x:pSite z p=>(x:Op 3))
  let T:M2CubicPrimitive.Mat 3 (pSite z p):=fun i j=>siteX z p (i,j)
  have ht:(generic 3).map (bind z p).toRingHom=T:=by ext i j;simp [generic,T,bind,Matrix.map_apply]
  exact (map_trPower (bind z p) (generic 3) 3).trans (congrArg (fun B:M2CubicPrimitive.Mat 3 (pSite z p)=>trPower B 3) ht)
def book (l:List Row) (f:Row→A):A:=(l.map (fun r=>coef r • f r)).sum
@[simp] lemma book_nil (f:Row→A):book [] f=0:=rfl
lemma book_cons (r:Row) (l:List Row) (f:Row→A):book (r::l) f=coef r • f r+book l f:=rfl
theorem actual_cubes (z:Config 3) (p:Spinor):centered z p=book rows (fun r=>(lin z p r.2)^3):=by
  rw [centered,primitive_cubes,symbol,map_list_sum,book,List.map_map]
  apply congrArg List.sum;apply List.map_congr_left;intro r _;simp [Function.comp_def,lin_eq]
def overlaps (a b:List (Color 3)):ℤ:=(a.map (fun c=>((b.count c.swap:ℕ):ℤ))).sum
lemma atomic (z:Config 3) (p q:Spinor) (c d:Color 3):M z p c*M z q d-M z q d*M z p c=
    (if d=c.swap then 2*skew p q else 0) • (1:Op 3):=by
  rw [M,M,elementary];simp [jump,field,Prod.swap]
theorem linear_contact (z:Config 3) (p q:Spinor) (a b:List (Color 3)):
    lin z p a*lin z q b-lin z q b*lin z p a=(2*skew p q*(overlaps a b:ℤ)) • (1:Op 3):=by
  have one (c:Color 3):M z p c*lin z q b-lin z q b*M z p c=
      (2*skew p q*(b.count c.swap:ℕ)) • (1:Op 3):=by
    induction b with
    | nil=>simp [lin]
    | cons d ds ih=>
      change _*(M z q d+lin z q ds)-(M z q d+lin z q ds)*_=_
      rw [mul_add,add_mul,add_sub_add_comm,atomic,ih,←add_smul]
      by_cases he:d=c.swap <;>simp [he,List.count_cons,eq_comm] <;>ring
  induction a with
  | nil=>simp [lin,overlaps]
  | cons c cs ih=>
    change (M z p c+lin z p cs)*_-_*(M z p c+lin z p cs)=_
    rw [mul_add,add_mul,add_sub_add_comm,one,ih,←add_smul]
    simp [overlaps,mul_add]
lemma book_add (l:List Row) (f g:Row→A):book l (fun r=>f r+g r)=book l f+book l g:=by
  induction l with | nil=>simp | cons t l ih=>simp only [book_cons,smul_add,ih];abel
lemma book_smul (l:List Row) (s:ℝ) (f:Row→A):book l (fun r=>s • f r)=s • book l f:=by
  induction l with | nil=>simp | cons t l ih=>simp only [book_cons,ih,smul_add,smul_smul];rw [mul_comm]
def bracket (x y:A):A:=x*y-y*x
lemma rbook (x:A) (l:List Row) (f:Row→A):bracket x (book l f)=book l (fun r=>bracket x (f r)):=by
  induction l with
  | nil=>simp [bracket]
  | cons t l ih=>simp only [book_cons,bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub] at *;rw [←ih];abel
lemma lbook (x:A) (l:List Row) (f:Row→A):bracket (book l f) x=book l (fun r=>bracket (f r) x):=by
  induction l with
  | nil=>simp [bracket]
  | cons t l ih=>simp only [book_cons,bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_sub] at *;rw [←ih];abel
def doubleBook (f:Row→Row→A):A:=book rows (fun a=>book rows (f a))
lemma double_expand (f g:Row→A):bracket (book rows f) (book rows g)=doubleBook (fun r t=>bracket (f r) (g t)):=by
  rw [lbook];simp_rw [rbook];rfl
lemma double_add (f g:Row→Row→A):doubleBook (fun a b=>f a b+g a b)=doubleBook f+doubleBook g:=by unfold doubleBook;simp_rw [book_add]
lemma double_smul (s:ℝ) (f:Row→Row→A):doubleBook (fun a b=>s • f a b)=s • doubleBook f:=by unfold doubleBook;simp_rw [book_smul]
def momentZ (l:List Row) (g:Row→ℤ):ℤ:=(l.map (fun t=>t.1*g t)).sum
def thirdDot:ℤ:=momentZ rows (fun a=>momentZ rows (fun b=>overlaps a.2 b.2^3))
lemma recoverZ (l:List Row) (g:Row→ℤ) (x:A):book l (fun t=>(g t:ℝ) • x)=((momentZ l g:ℤ)/54:ℝ) • x:=by
  induction l with
  | nil=>simp [momentZ]
  | cons t l ih=>
    change coef t • (g t:ℝ) • x+book l (fun r=>(g r:ℝ) • x)=((↑(t.1*g t+momentZ l g):ℝ)/54) • x
    rw [ih,smul_smul,←add_smul];unfold coef;push_cast;congr 1;ring
lemma double_Z (x:A):doubleBook (fun a b=>(overlaps a.2 b.2:ℝ)^3 • x)=(thirdDot/2916:ℝ) • x:=by
  unfold doubleBook
  have inner (a:Row):book rows (fun b=>(overlaps a.2 b.2:ℝ)^3 • x)=
      (momentZ rows (fun b=>(overlaps a.2 b.2)^3):ℝ) • ((1/54:ℝ) • x):=by
    simp only [←Int.cast_pow,recoverZ,smul_smul];congr 1;ring
  have scal (d:ℤ):((d:ℝ)/54)*(1/54)=(d:ℝ)/2916:=by ring
  simp_rw [inner];rw [recoverZ,smul_smul,scal];rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
theorem contact_count:thirdDot=19440:=by unfold thirdDot;rw [rows_spec];decide +kernel
def quarticForm (f g:List (Color 3)→A):A:=doubleBook (fun a b=>(overlaps a.2 b.2:ℝ) • quartic (f a.2) (g b.2))
def quarticCurrent (z:Config 3) (p q:Spinor):Op 3:=quarticForm (lin z p) (lin z q)
lemma central_val (v:A):doubleBook (fun a b=>(overlaps a.2 b.2:ℝ)^3 • v)=(20/3:ℝ) • v:=by
  calc
    _=(thirdDot/2916:ℝ) • v:=double_Z v
    _=(((19440:ℤ):ℝ)/2916) • v:=congrArg (fun n:ℤ=>((n:ℝ)/2916) • v) contact_count
    _=_:=by congr 1;norm_num
attribute [local irreducible] rows book doubleBook
/-- Exact centered cubic-current operator commutator, at *every* eigenvalue configuration
and every real polarization: a Weyl-symmetrized quartic plus an 80-times-cube central contact.
No power of the level, eigenvalue density, or unspecified fit parameter is absorbed into 80. -/
theorem primitive_contact (z:Config 3) (p q:Spinor):
    centered z p*centered z q-centered z q*centered z p=
      (18*skew p q) • quarticCurrent z p q+(80*skew p q^3) • (1:Op 3):=by
  unfold quarticCurrent quarticForm
  change bracket (centered z p) (centered z q)=_
  rw [actual_cubes,actual_cubes,double_expand]
  have elt (a b:Row):bracket ((lin z p a.2)^3) ((lin z q b.2)^3)=
      (18*skew p q) • ((overlaps a.2 b.2:ℝ) • quartic (lin z p a.2) (lin z q b.2))+
      (12*skew p q^3) • ((overlaps a.2 b.2:ℝ)^3 • (1:Op 3)):=by
    rw [bracket,cubic_weyl _ _ _ (linear_contact z p q a.2 b.2)];module
  have base (d:ℝ) (v:Op 3):(12*d^3) • ((20/3:ℝ) • v)=(80*d^3) • v:=by
    rw [smul_smul];apply congrArg (fun s:ℝ=>s • v);ring
  simp_rw [elt]
  rw [double_add,double_smul,double_smul,central_val,base]
#print axioms cubic_weyl
#print axioms primitive_contact
end
end AdS4CFT3.M2CubicContact
