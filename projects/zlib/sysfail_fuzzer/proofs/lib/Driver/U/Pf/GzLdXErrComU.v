(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS DslZlibS GzPathS GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipEofU.
Import ListNotations.
Open Scope Z_scope.

Lemma gz_error_h_set_ho : forall (garb : Z -> Z -> Z) (n : Z) (X : option (N * list Z)) (g : gzst) (err : Z)
    (msg : option (list Z)) (gh : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) (gz_set_have n (gz_set_out X g)) err msg gh
  = Prog.mbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh)
      (fun r => Prog.MRet (gz_set_have n (gz_set_out X (fst r)), snd r)).
Proof.
  intros garb n X g err msg gh.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind, ZIface.sret.
  change (gz_msg_freed (gz_set_have n (gz_set_out X g))) with (gz_msg_freed g).
  change (gz_msg_size (gz_set_have n (gz_set_out X g))) with (gz_msg_size g).
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|];
    cbn [ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc ZHooksS.tramp_free ZHooksS.tramp_alloc Prog.mbind fst snd];
    unfold gz_error_m, ZHooksS.tramp_alloc;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [Prog.mbind fst snd option_map]; reflexivity.
Qed.

 
Lemma gz_error_h_ho : forall (garb : Z -> Z -> Z) (g g2 : gzst) (err : Z) (msg : option (list Z)) (gh gh2 : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g2, gh2) ->
  gz_have g2 = gz_have g /\ gz_out g2 = gz_out g.
Proof.
  intros garb g g2 err msg gh gh2 H.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind, ZIface.sret in H.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|];
    cbn [ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc ZHooksS.tramp_free ZHooksS.tramp_alloc Prog.mbind fst snd] in H;
    unfold ZHooksS.tramp_alloc in H; repeat match type of H with context [if ?c then _ else _] => destruct c end;
    cbn [Prog.mbind fst snd option_map] in H; injection H as <- _; unfold gz_error_m;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
    split; reflexivity.
Qed.

 
Lemma gz_set_ho_self : forall g, gz_set_have (gz_have g) (gz_set_out (gz_out g) g) = g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma gz_set_ho_ho : forall n n' X Y g,
  gz_set_have n (gz_set_out X (gz_set_have n' (gz_set_out Y g))) = gz_set_have n (gz_set_out X g).
Proof. intros n n' X Y g. destruct g. reflexivity. Qed.

 
Lemma gz_blks_set_ho : forall n g b x y, gz_out g = Some (b, x) ->
  gz_blks (gz_set_have n (gz_set_out (Some (b, y)) g)) = gz_blks g.
Proof. intros n g b x y H. destruct g. cbn in H. subst. reflexivity. Qed.
Lemma gz_path_ok_set_ho : forall n X g, GzPathS.gz_path_ok g -> GzPathS.gz_path_ok (gz_set_have n (gz_set_out X g)).
Proof. intros n X g H. destruct g. exact H. Qed.
Lemma gz_msg_freed_set_ho : forall n X g, gz_msg_freed (gz_set_have n (gz_set_out X g)) = gz_msg_freed g.
Proof. intros n X g. destruct g. reflexivity. Qed.

 
Lemma err_h_fields : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') ->
  gz_strm a = gz_strm g /\ gz_in a = gz_in g /\ gz_avail_in a = gz_avail_in g /\ gz_fd a = gz_fd g
  /\ gz_have a = gz_have g /\ gz_out a = gz_out g /\ gz_next a = gz_next g /\ gz_size a = gz_size g.
Proof.
  intros garb g err msg gh a gh' E.
  destruct (GzSkipEofU.eof_err_h_alloc garb g err msg gh a gh' E) as (alloc & -> & _).
  unfold gz_error_m, gz_set_errmsg. destruct msg; [destruct (err =? ZIface.Z_MEM_ERROR); [| destruct alloc]|];
    repeat split; reflexivity.
Qed.

Lemma rhinv_errm : forall g err msg alloc,
  In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; Z_MEM_ERROR] ->
  GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc HE R.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  assert (EM : forall e mm, In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR;
                                  ZIface.Z_DATA_ERROR; Z_MEM_ERROR] ->
            GzReadM.gz_rhinv (gz_set_errmsg e mm g)).
  { intros e mm He. unfold GzReadM.gz_rhinv.
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|]. split; [exact R10|].
    split; [exact R11|]. split; [exact R12|]. split; [exact R13|]. split; [exact R14|]. split; [exact R15|].
    split; [exact R16|]. split; [exact R17|]. split; [exact He | exact R19]. }
  assert (MEM : In Z_MEM_ERROR [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR;
                                ZIface.Z_DATA_ERROR; Z_MEM_ERROR])
    by (cbn; tauto).
  unfold gz_error_m. destruct msg; [destruct (err =? Z_MEM_ERROR); [| destruct alloc]|]; apply EM; assumption.
Qed.

Lemma errm_msgok : forall g s alloc, GzReadRun.gz_msgok (gz_error_m g ZIface.Z_ERRNO (Some s) alloc).
Proof.
  intros g s alloc. unfold GzReadRun.gz_msgok, gz_error_m. destruct alloc; cbn; [intros H; discriminate H | reflexivity].
Qed.
