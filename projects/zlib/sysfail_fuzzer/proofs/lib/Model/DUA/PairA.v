(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
Import ListNotations.
Open Scope Z_scope.

Section PairA. Context {rc : runConstT}.
Variable RESV : list (Z * Z).


Variable OWN_A : list (aptr * Z) -> PStateA -> Model -> Prop.
 
Variable RXcap_A : list (bptr * aptr * Z) -> Z -> Prop.

Definition triple_A : Type := (bptr * aptr * Z)%type.
Definition pXA (X : list triple_A) : list bptr := map (fun b => fst (fst b)) X.
Definition qXA (X : list triple_A) : list (aptr * Z) := map (fun b => (snd (fst b), snd b)) X.



Definition RXP_A (X : list triple_A) : PState -> Model -> PStateA -> Model -> Prop := fun s1 mo1 s2 mo2 =>
  OWN (pXA X) (fun _ _ => True) s1 mo1 /\ OWN_A (qXA X) s2 mo2
  /\ ps_so s1 = psa_so s2 /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
 

 
Definition own_a_laws : Prop :=
  (forall X s mo, OWN_A X s mo -> minv (ModelX.strip mo) /\ m_halted mo = None)
  /\ (forall X s mo v, OWN_A X s mo -> OWN_A X (set_so_psa v s) mo)
  /\ (forall X Y s mo, Permutation X Y -> OWN_A X s mo -> OWN_A Y s mo).

#[local] Notation rsimPA := (rsim nstep nstep nexit nexit PhiP PhiPA).

 
Definition malloc_pairQ_A_stmt : Prop :=
  forall X n, 0 <= n <= REQMAXD -> RXcap_A X n -> rsimPA (RXP_A X) (raw_malloc n) (amallocD RESV n) (QM RXP_A X n).

 
Definition free_pair_A_stmt : Prop :=
  forall X p q n, rsimPA (RXP_A ((p, q, n) :: X)) (raw_free p) (afreeD q) (fun _ _ => RXP_A X).
End PairA.
