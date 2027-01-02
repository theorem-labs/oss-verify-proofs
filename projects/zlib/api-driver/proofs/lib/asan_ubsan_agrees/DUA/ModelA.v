(*           (ASan row, piece 7b' of                         ; trial, union library e1/envuni): the ASan side-2
   program state and its allocator actions, for DslSpec.DriverD.main_modelD / DslSpec.RSimD.runD_zlib_R side 2.
   Part D's side 1 is Spec.PState with Malloc.ProgDeps.raw_malloc / raw_free over mallocng's model; side 2 is the same
   driver text over the ASan allocator model (Spec.AsanCtrl.amalloc / afree, the model the relocated contracts
   AsanW.AMalloc_iface.amalloc_stmt / afree_stmt refine). DEFINITIONS ONLY: the relation and the pair lemmas are
   stated in DUA/PairA.v as Props. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad STree Stdio AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(** side 2's program state: the ASan allocator's model state and the stdout model (no brk: the ASan allocator maps) *)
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
Variable RESV : list (Z * Z).        (* the reserved ranges the large path avoids (AMalloc_iface.aresv_ok) *)

(** an ASan-model computation as a side-2 action (the model's syscalls are the itree's nodes) *)
(* node by node, like Malloc/ProgDeps.membed: the same nodes and decoders as AsanEmbed.aembed (aev_tree), with the
   program state threaded unchanged *)
Fixpoint amembed {R} (t : AM R) : MA R :=
  match t with
  | SRet r => fun s => Ret (Ok (r, s))
  | SVis e k => fun s => ebind (aev_tree ATOP e) (fun z => amembed (k z) s)
  end.

(** malloc / free at side 2. The model answers None only above 2^40 or when a mapping fails; the machine contract
    (amalloc_post: None => False) dies there instead of returning NULL, so the action is undefined on None
    (Monad.munr): the lockstep's PhiP / NF guard and the request bound REQMAXD keep runs off it. *)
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
