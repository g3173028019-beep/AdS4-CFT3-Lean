import AdS4CFT3.TwistedFaedoGenusThreeComparison
/-! # Converse in the original archive's variables
No extra regular non-Weyl-coincident solution of the archive's own
multiplicative equations can evade the two-orbit classification by a
change of labels. The two genus-three weights really exhaust the
localization sum here. The finite-rank tie is not a large-rank theorem.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Finset
open AdS4CFT3.Twisted.AlgebraicBethe AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical

def archiveVacuum (z:Point 2) : Prop :=
  (∀v,z v≠0) ∧ separated z ∧ regularFour fourI z ∧ ∀v,fourRows 1 1 fourI z v=1

theorem archive_reg_iff {x t:ℂ} (xn:x≠0):
    Abelian.reg fourI (t/x) ↔ x-I*t≠0 ∧ x+I*t≠0 := by
  have a:1-I*(t/x)=(x-I*t)/x:=by field_simp [xn]
  have b:I-t/x=(I*(x+I*t))/x:=by field_simp [xn];ring_nf;rw [I_sq];ring
  change (1-I*(t/x))*(1-I*(t/x))≠0 ∧ (I-t/x)*(I-t/x)≠0 ↔ _
  rw [a,b];simp only [mul_ne_zero_iff,div_ne_zero_iff,and_self]
  have i:I≠0:=I_ne_zero;tauto

theorem archive_is_raw {z:Point 2} (A:archiveVacuum z) :
    Raw (z (low 0)) (z (low 1)) (z (high 0)) (z (high 1)) := by
  obtain ⟨nz,sep,reg,rows⟩:=A
  have rr(i j:Fin 2):z (low i)-I*z (high j)≠0 ∧ z (low i)+I*z (high j)≠0:=(archive_reg_iff (nz _)).mp (reg i j)
  have eq(i j:Fin 2):Abelian.scattering fourI (z (high j)/z (low i))=sct (z (low i)) (z (high j)):=
    (match_scattering (nz _) (rr i j).1 (rr i j).2).1
  have l(i:Fin 2):z (low i)*sct (z (low i)) (z (high 0))*sct (z (low i)) (z (high 1))=1:=by
    have h:=rows (low i);change (z (low i))^1*(∏j,Abelian.scattering fourI (z (high j)/z (low i)))=1 at h
    simpa only [Fin.prod_univ_two,pow_one,eq,mul_assoc] using h
  have r(j:Fin 2):z (high j)*sct (z (low 0)) (z (high j))*sct (z (low 1)) (z (high j))=1:=by
    have h:=rows (high j);change 1*((z (high j))^1*(∏i,Abelian.scattering fourI (z (high j)/z (low i))))=1 at h
    simpa only [Fin.prod_univ_two,pow_one,eq,mul_assoc,one_mul] using h
  refine ⟨sep.1.ne (by decide: (0:Fin 2)≠1),sep.2.ne (by decide:(0:Fin 2)≠1),l 0,l 1,r 0,r 1,?_⟩
  intro a ha b hb
  rcases (show a=z (low 0) ∨ a=z (low 1) by simpa using ha) with rfl|rfl <;>
    rcases (show b=z (high 0) ∨ b=z (high 1) by simpa using hb) with rfl|rfl
  exacts [rr 0 0,rr 0 1,rr 1 0,rr 1 1]

theorem raw_is_archive {x X t T:ℂ} (A:Raw x X t T):archiveVacuum (pack x X t T):=by
  let z:=pack x X t T
  obtain ⟨ux,ut,_,_,_⟩:=raw_chambers A
  have xx:=mul_ne_zero_iff.mp (show x*X≠0 by rw [ux];norm_num)
  have tt:=mul_ne_zero_iff.mp (show t*T≠0 by rw [ut];norm_num)
  have nz(v:Cartan 2):z v≠0:=by
    rcases v with i|i <;>fin_cases i
    exacts [xx.1,xx.2,tt.1,tt.2]
  refine ⟨nz,⟨?_,?_⟩,?_,original_rows_from_fixture A⟩
  · intro i j e;fin_cases i <;>fin_cases j <;>first | rfl | exact (A.separateX e).elim | exact (A.separateX e.symm).elim
  · intro i j e;fin_cases i <;>fin_cases j <;>first | rfl | exact (A.separateT e).elim | exact (A.separateT e.symm).elim
  · intro i j;apply (archive_reg_iff (nz _)).mpr;apply A.regular
    · fin_cases i <;>simp [z,pack,low]
    · fin_cases j <;>simp [z,pack,high]

theorem pack_unfold (z:Point 2):pack (z (low 0)) (z (low 1)) (z (high 0)) (z (high 1))=z:=by
  funext i;rcases i with i|i <;>fin_cases i <;>rfl

theorem every_original_weight {z:Point 2} (A:archiveVacuum z):fourHandle 1 1 fourI z=192:=by
  have e:=original_rank_two_genus_three_weight (archive_is_raw A)
  rwa [pack_unfold] at e

def sameClass (z w:Point 2):Prop:=
  ((z (low 0)=w (low 0) ∧ z (low 1)=w (low 1)) ∨ (z (low 0)=w (low 1) ∧ z (low 1)=w (low 0))) ∧
  ((z (high 0)=w (high 0) ∧ z (high 1)=w (high 1)) ∨ (z (high 0)=w (high 1) ∧ z (high 1)=w (high 0)))

theorem original_two_orbit_power_sum :
    ∃A B:Point 2,archiveVacuum A ∧ archiveVacuum B ∧ ¬sameClass A B ∧
      (∀V,archiveVacuum V → sameClass V A ∨ sameClass V B) ∧
      ∀h:ℕ,(fourHandle 1 1 fourI A)^h+(fourHandle 1 1 fourI B)^h=2*192^h := by
  obtain ⟨x,X,t,T,y,Y,u,U,P,M,other,_,_,_,all⟩:=full_two_vacuum_cancellation (0:ℤ)
  let A:=pack x X t T;let B:=pack y Y u U
  have a:archiveVacuum A:=raw_is_archive P;have b:archiveVacuum B:=raw_is_archive M
  refine ⟨A,B,a,b,?_,?_,?_⟩
  · intro same;rcases same.1 with ⟨aa,bb⟩|⟨aa,bb⟩
    · change x=y at aa;change X=Y at bb;exact other (aa ▸ bb ▸ rfl)
    · change x=Y at aa;change X=y at bb;apply other;rw [aa,bb,add_comm]
  · intro V v;exact all _ _ _ _ (archive_is_raw v)
  · intro h;rw [every_original_weight a,every_original_weight b];ring

#print axioms original_two_orbit_power_sum
end AdS4CFT3.Twisted.FaedoSphere
