import AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell

/-! # Independent Cartan Gauss projection for all separated magnetic colors

A rank-N regular magnetic background leaves N independent pairs
of color angles. At ground level the two active polarizations on
each occupied pair share a sign σᵢ=±1. The product-angle Fourier
integral of their net charge vanishes unless the *individual*
occupancy equals the specified charge pᵢ. This is stronger than
the common-electromagnetic or total-charge constraint and applies
unchanged to mixed-sign backgrounds. -/
noncomputable section
namespace AdS4CFT3.D4FluxSeparatedColorGauss
open MeasureTheory
open RankOneBF (ch T)
open D4FluxIndexHaarProjection (Holonomy Weight character mean probability char_add)
open D4FluxAnyRankResidualWeylIntegral (Color)
def diagonal {n:ℕ} (s q:Fin n→ℤ):Weight (Color n):=fun c=>if c.1 then s c.2*q c.2 else -(s c.2*q c.2)
def phase {n:ℕ} (s q:Fin n→ℤ) (x:Holonomy (Color n)):ℂ:=
  ∏i,ch (s i*q i) (x (true,i)-x (false,i))
theorem fourier {n:ℕ} (s q:Fin n→ℤ) (x:Holonomy (Color n)):
    phase s q x=character (diagonal s q) x := by
  simp only [phase,RankOneBF.ch_sub,Finset.prod_mul_distrib,character,Fintype.prod_prod_type,Fintype.prod_bool,diagonal,
    Bool.false_eq_true,ite_false,ite_true]
theorem zero {n:ℕ} (s q:Fin n→ℤ) (S:∀i,s i≠0):diagonal s q=0 ↔ q=0 := by
  constructor
  · intro H;funext i;have e:=congrFun H (true,i);change s i*q i=0 at e;exact (mul_eq_zero.mp e).resolve_left (S i)
  · rintro rfl;funext c;simp [diagonal]
theorem add {n:ℕ} (s p q:Fin n→ℤ) (x:Holonomy (Color n)):phase s (p+q) x=phase s p x*phase s q x := by
  simp only [phase,Pi.add_apply,mul_add,AddCircle.fourier_add,Finset.prod_mul_distrib]
theorem cancel {n:ℕ} (s p q:Fin n→ℤ) (S:∀i,s i≠0):
    (∫x,phase s (-p) x*phase s q x ∂probability (Color n))=if q=p then 1 else 0 := by
  rw [←show (fun x=>phase s (-p+q) x)=fun x=>phase s (-p) x*phase s q x from funext (add s (-p) q)]
  simp_rw [fourier];rw [mean]
  by_cases eqn:q=p
  · subst q;have d:diagonal s 0=0:=(zero s 0 S).2 rfl;simp [d]
  · have N:diagonal s (-p+q)≠0:=by
      intro z;have e: -p+q=0:=(zero _ _ S).mp z;apply eqn
      calc q=p+(-p+q):=by abel
           _=p:=by rw [e,add_zero]
    simp [N,eqn]
abbrev Occup (n d:ℕ):=Fin n→Fin (d+1)×Fin (d+1)
def localDegree {n d:ℕ} (a:Occup n d) (i:Fin n):ℕ:=(a i).1.val+(a i).2.val
def degree {n d:ℕ} (a:Occup n d):ℕ:=∑i,localDegree a i
def amount {n d:ℕ} (a:Occup n d):Fin n→ℤ:=fun i=>(localDegree a i:ℤ)
def amplitude {n d:ℕ} (r:Fin n→ℂ) (a:Occup n d):ℂ:=∏i,r i^(a i).1.val*(r i)⁻¹^(a i).2.val
def natural {n:ℕ} (p:Fin n→ℕ):Fin n→ℤ:=fun i=>(p i:ℤ)
theorem balance {n d:ℕ} (a:Occup n d) (p:Fin n→ℕ):amount a=natural p ↔∀i,localDegree a i=p i := by
  constructor
  · intro e i;have u:=congrFun e i;change ((localDegree a i:ℕ):ℤ)=(p i:ℤ) at u;exact_mod_cast u
  · intro e;funext i;change ((localDegree a i:ℕ):ℤ)=(p i:ℤ);exact_mod_cast e i
theorem shell {n d:ℕ} (a:Occup n d) (p:Fin n→ℕ) (e:amount a=natural p):degree a=∑i,p i := by
  simp only [degree,(balance a p).mp e]
theorem projected {n d:ℕ} (s:Fin n→ℤ) (p:Fin n→ℕ) (S:∀i,s i≠0) (r:Fin n→ℂ) (a:Occup n d):
    (∫x,phase s (-(natural p)) x*(amplitude r a*phase s (amount a) x) ∂probability (Color n))=
     if ∀i,localDegree a i=p i then amplitude r a else 0 := by
  classical
  simp_rw [mul_left_comm (phase s (-(natural p)) _) (amplitude r a)]
  rw [integral_const_mul,cancel _ _ _ S];by_cases H:∀i,localDegree a i=p i <;>simp [H,balance]
end AdS4CFT3.D4FluxSeparatedColorGauss
#print axioms AdS4CFT3.D4FluxSeparatedColorGauss.projected
