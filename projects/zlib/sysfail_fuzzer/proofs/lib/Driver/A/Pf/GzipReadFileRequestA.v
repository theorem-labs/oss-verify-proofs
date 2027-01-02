(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticCallA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Definition result g n (d:ds) := GzLoadKitP.load_run (S (Z.to_nat n)) (GzStateS.gz_fd g) n []
  (DslZlibS.zt_sys (DState.d_t d)) 0.
Definition last_read g n d := fst (fst (fst (result g n d))).

 
Local Ltac select_state selected term :=
  let rec restrict term :=
    let binders:=eval hnf in term in
    lazymatch binders with
    | forall d:ds, @?body d => exact (forall d:ds, selected d -> body d)
    | forall x:?ty, @?body x =>
        let arg:=fresh "arg" in refine (forall arg:ty, _);
        restrict constr:(body arg)
    end in restrict term.

Definition on {rc:runConstT} (resv:list (Z*Z)) (D:Z) (g:GzStateS.gzst) (n:Z) (selected:ds->Prop) : Prop.
Proof. select_state selected constr:(GzipReadStaticCallA.at_handle resv D g n). Defined.

Definition on_pinned {rc:runConstT} (resv:list (Z*Z)) (D:Z) (g:GzStateS.gzst) (n:Z) (selected:ds->Prop) : Prop.
Proof. select_state selected constr:(GzipReadStaticCallA.at_handle_pinned resv D g n). Defined.

Lemma join {rc:runConstT} resv D g n selected :
  (forall d,selected d \/ ~selected d) ->
  on resv D g n selected -> on resv D g n (fun d=>~selected d) -> GzipReadStaticCallA.at_handle resv D g n.
Proof.
  intros decide hit miss p addr count width fuel sfuel enough senough L R d.
  destruct (decide d) as [yes|no].
  - exact (hit p addr count width fuel sfuel enough senough L R d yes).
  - exact (miss p addr count width fuel sfuel enough senough L R d no).
Qed.

Lemma restrict {rc:runConstT} resv D g n (P Q:ds->Prop) :
  (forall d,Q d -> P d) -> on resv D g n P -> on resv D g n Q.
Proof. intros imply run p a b width f sf fuel sfuel L R d selected;exact (run p a b width f sf fuel sfuel L R d (imply d selected)). Qed.

Lemma total {rc:runConstT} resv D g n (P:ds->Prop) :
  (forall d,P d) -> on resv D g n P -> GzipReadStaticCallA.at_handle resv D g n.
Proof. intros every run p a b width f sf fuel sfuel L R d;exact (run p a b width f sf fuel sfuel L R d (every d)). Qed.

Lemma join_pinned {rc:runConstT} resv D g n selected :
  (forall d,selected d \/ ~selected d) ->
  on_pinned resv D g n selected -> on_pinned resv D g n (fun d=>~selected d) -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros decide hit miss p addr count width fuel sfuel enough senough L R d.
  destruct (decide d) as [yes|no].
  - exact (hit p addr count width fuel sfuel enough senough L R d yes).
  - exact (miss p addr count width fuel sfuel enough senough L R d no).
Qed.

Lemma restrict_pinned {rc:runConstT} resv D g n (P Q:ds->Prop) :
  (forall d,Q d -> P d) -> on_pinned resv D g n P -> on_pinned resv D g n Q.
Proof. intros imply run p a b width f sf fuel sfuel L R d selected;exact (run p a b width f sf fuel sfuel L R d (imply d selected)). Qed.

Lemma total_pinned {rc:runConstT} resv D g n (P:ds->Prop) :
  (forall d,P d) -> on_pinned resv D g n P -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof. intros every run p a b width f sf fuel sfuel L R d;exact (run p a b width f sf fuel sfuel L R d (every d)). Qed.


Lemma add_pin {rc:runConstT} resv D g n (P:ds->Prop) : on resv D g n P -> on_pinned resv D g n P.
Proof.
  intros native p addr count width f sf fuel skip L R d selected st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1
    a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B pinned.
  exact (native p addr count width f sf fuel skip L R d selected st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1
    a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B).
Qed.
