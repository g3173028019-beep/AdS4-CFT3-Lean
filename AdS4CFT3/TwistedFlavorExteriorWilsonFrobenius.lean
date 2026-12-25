import AdS4CFT3.TwistedFlavorExteriorWilsonAlgebra
import AdS4CFT3.TwistedFlavorFullWilsonSelection
/-! # The original Bethe trace gives a nondegenerate full-support Wilson pairing
Each Weyl projector is an insertion built from genuine characters. Its
one-point function is exactly the corresponding complex handle power.
The trace pairing has no kernel other than the physical vanishing
ideal. This proof works even when the uninserted signed partition
function happens to vanish; it never divides by the partition function. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Abelian Physical

theorem physical_ideal_radical {N k:ℕ}{τ:ℂ}{Y:Four}:
    (vanishingIdeal N k τ Y).IsRadical:=by
  intro P mem
  obtain ⟨n,pow⟩:=Ideal.mem_radical_iff.mp mem
  rw [actual_vanishing_ideal] at pow ⊢
  intro q;have e:=pow q;rw [MvPolynomial.eval_pow] at e;exact eq_zero_of_pow_eq_zero e

def betheTrace {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(P:Insertion N):ℂ:=
  withInsertion (τ:=τ) hk yn (fun z=>MvPolynomial.eval (exteriorAt z) P) h

theorem trace_genuine {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(P:Insertion N):
    letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
    betheTrace (τ:=τ) hk yn h P=∑q:Orbit N k τ Y,evaluation P q*(weight q)^h:=rfl

theorem trace_projected {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(P:Insertion N)(p:Orbit N k τ Y):
    betheTrace (τ:=τ) hk yn h (P*projector hk yn p)=evaluation P p*(weight p)^h:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  rw [trace_genuine]
  simp only [map_mul,Pi.mul_apply,point_projector,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp

theorem trace_of_point_projector {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(p:Orbit N k τ Y):
    betheTrace (τ:=τ) hk yn h (projector hk yn p)=(weight p)^h:=by
  simpa only [one_mul,map_one,Pi.one_apply] using trace_projected hk yn h 1 p

theorem physical_frobenius_nondegenerate {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(P:Insertion N):
    (∀Q:Insertion N,betheTrace (τ:=τ) hk yn h (P*Q)=0) ↔ P∈vanishingIdeal N k τ Y:=by
  rw [actual_vanishing_ideal]
  constructor
  · intro all q
    have e:=all (projector hk yn q)
    rw [trace_projected] at e
    exact (mul_eq_zero.mp e).resolve_right (zpow_ne_zero _ (rep_spec q).2.1)
  · intro all Q
    letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
    rw [trace_genuine];apply sum_eq_zero;intro q _
    rw [map_mul,Pi.mul_apply,actual_evaluation,all,zero_mul,zero_mul]

theorem physical_uninserted_trace {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0):
    betheTrace (N:=N) (τ:=τ) hk yn 1 1=withInsertion (N:=N) (τ:=τ) hk yn (fun _=>1) 1:=by
  unfold betheTrace;congr 1;funext z;exact map_one _

/-- No arbitrary normalization of the Weyl residues: the diagonal
pairing in the primitive idempotents is literally diagonal(H^h). -/
theorem primitive_metric {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)(h:ℤ)(p q:Orbit N k τ Y):
    betheTrace (τ:=τ) hk yn h (projector hk yn p*projector hk yn q)=if q=p then weight q^h else 0:=by
  rw [trace_projected,point_projector];split_ifs <;>ring

#print axioms physical_ideal_radical
#print axioms physical_frobenius_nondegenerate
#print axioms primitive_metric
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
