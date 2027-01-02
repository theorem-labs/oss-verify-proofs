(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad STree Stdio AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
Record PStateA := mkPSA {
  psa_m  : astate;
  psa_so : stdout_st
}.
Definition set_ma (v : astate) (s : PStateA) : PStateA := mkPSA v (psa_so s).
Definition set_so_psa (v : stdout_st) (s : PStateA) : PStateA := mkPSA (psa_m s) v.

Lemma psa_get_set : forall v s, psa_so (set_so_psa v s) = v. Proof. intros v [? ?]; reflexivity. Qed.
Lemma psa_set_set : forall v w s, set_so_psa v (set_so_psa w s) = set_so_psa v s. Proof. intros v w [? ?]; reflexivity. Qed.
Lemma psa_set_get : forall s, set_so_psa (psa_so s) s = s. Proof. intros [? ?]; reflexivity. Qed.

Local Notation MA := (Monad.M PStateA).

Section CANSEC1. Context {rc : runConstT}.
Variable RESV : list (Z * Z).         

 


Fixpoint amembed {R} (t : AM R) : MA R :=
  match t with
  | SRet r => fun s => Ret (Ok (r, s))
  | SVis e k => fun s => ebind (aev_tree ATOP e) (fun z => amembed (k z) s)
  end.



Definition amallocD (n : Z) : MA (option aptr) :=
  s <- mget ;;
  '(st', r) <- amembed (amalloc ATOP RESV (psa_m s) n) ;;
  mupd (set_ma st') ;;;
  match r with Some p => mret (Some p) | None => munr end.

Definition afreeD (p : aptr) : MA unit :=
  s <- mget ;;
  st' <- amembed (afree (psa_m s) (Some p)) ;;
  mupd (set_ma st').
End CANSEC1.
