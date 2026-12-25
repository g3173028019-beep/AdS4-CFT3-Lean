import AdS4CFT3.TwistedFlavorPotentialLimit
import AdS4CFT3.TwistedPhysicalFlavorSimplex
/-! # The actual magnetic Bethe potential on the entire positive Δ-simplex
The input order of the four original chirals is preserved in both the
finite BAE and the finite dilogarithms. Neither tail must be nonzero.
This is the known BHZ square-root coefficient, now reached from the
actual isolated finite Bethe solutions rather than a continuum ansatz. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic Physical RadialBethe
open scoped Topology
def fromFour (F:Fin 4→ℝ):Charges:=⟨F 0,F 1,F 2,F 3⟩
def realPairs (D E:Charges):Prop:=((D.a=E.a ∧ D.b=E.b) ∨ (D.a=E.b ∧ D.b=E.a)) ∧
  ((D.c=E.c ∧ D.d=E.d) ∨ (D.c=E.d ∧ D.d=E.c))
theorem Delta_relabel (F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    realPairs (chemical (physicalRegion F pos total) (physicalMean F)) (fromFour F):=by
  have S:F 0+F 1+F 2+F 3=2*Real.pi:=by simpa only [Fin.sum_univ_four] using total
  unfold realPairs chemical physicalRegion physicalMean fromFour;dsimp;constructor
  · rcases le_total (F 1) (F 0) with h|h
    · left;rw [abs_of_nonneg (sub_nonneg.mpr h)];constructor <;>ring
    · right;rw [abs_of_nonpos (sub_nonpos.mpr h)];constructor <;>ring
  · rcases le_total (F 3) (F 2) with h|h
    · left;rw [abs_of_nonneg (sub_nonneg.mpr h)];constructor <;>linarith
    · right;rw [abs_of_nonpos (sub_nonpos.mpr h)];constructor <;>linarith
theorem prod_relabel {D E:Charges}(P:realPairs D E):D.prod=E.prod:=by
  rcases P.1 with ⟨a,b⟩|⟨a,b⟩ <;>rcases P.2 with ⟨c,d⟩|⟨c,d⟩ <;>simp only [Charges.prod,a,b,c,d] <;>ring
theorem bare_relabel {D E:Charges}(P:realPairs D E)(a t:ℝ):bare D a t=bare E a t:=by
  rcases P.1 with ⟨l,r⟩|⟨l,r⟩ <;>rcases P.2 with ⟨c,d⟩|⟨c,d⟩ <;>simp only [bare,four,l,r,c,d] <;>ring
theorem physical_relabel_potential {D E:Charges}(P:realPairs D E){N:ℕ}(k:ℕ)(w:Point N):physical D k w=physical E k w:=by
  unfold physical raw;simp only [bare_relabel P]
theorem full_simplex_limit (k:ℕ)(hk:0<k)(F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    ∃z:∀N,Point N,
    (∀N,let Z:=hol (z N);let Y:=physicalY F;
      (∀u,fourRows k 1 Y Z u=1) ∧ regularFour Y Z ∧ separated Z ∧
      (ordinaryFour k 1 Y Z).det≠0 ∧ IsolatedAt (fourSolutions N k 1 Y) Z ∧ ∃H:ℝ,0<H ∧ fourHandle k 1 Y Z=(H:ℂ)) ∧
    Tendsto (fun N=>physical (fromFour F) k (z N)/((N:ℝ)*Real.sqrt N)) atTop
      (𝓝 (2*Real.sqrt (2*(k:ℝ)*(∏i,F i))/3)):=by
  let p:=physicalRegion F pos total;let η:=physicalMean F
  have rel:realPairs (chemical p η) (fromFour F):=Delta_relabel F pos total
  obtain ⟨h,perm⟩:=Baryonic.physical_relabel F pos total
  obtain ⟨z,A,L⟩:=on_physical_chamber hk p (η:=η) h;refine ⟨z,?_,?_⟩
  · intro N Z Y;obtain ⟨_,_,rows,_,_,_,_,H,hp,hv⟩:=A N
    have r:∀u,fourRows k 1 Y Z u=1:=by rw [←permRows perm];exact rows
    have v:fourHandle k 1 Y Z=(H:ℂ):=by rw [←permHandle perm];exact hv
    have g:=activeConsequences (k:=k) (N:=N) (Y:=Y) (z:=Z) (fun i=>Complex.exp_ne_zero _) (fun _=>Complex.exp_ne_zero _) (by rw [v,Complex.ofReal_ne_zero];exact hp.ne') r
    exact ⟨r,g.1,g.2.1,g.2.2.1,g.2.2.2,H,hp,v⟩
  · have prod:(sortedD p η).prod=∏i,F i:=by
      have same:(sortedD p η).prod=(chemical p η).prod:=by unfold sortedD chemical Charges.prod;dsimp;ring
      rw [same,prod_relabel rel,Fin.prod_univ_four];rfl
    have val:2*μk (sortedD p η) k/3=2*Real.sqrt (2*(k:ℝ)*(∏i,F i))/3:=by
      unfold μk price;rw [prod,←Real.sqrt_mul (Nat.cast_nonneg k),show (k:ℝ)*(2*∏i,F i)=2*(k:ℝ)*(∏i,F i) by ring]
    simp only [physical_relabel_potential rel,val] at L;exact L
#print axioms full_simplex_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
