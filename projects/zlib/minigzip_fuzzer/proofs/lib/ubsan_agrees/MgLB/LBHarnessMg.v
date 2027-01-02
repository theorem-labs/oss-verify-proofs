(** * MgLB.LBHarnessMg — minigzip's harness at the live budget (       , 2026-11-03; H_NOMEM P4; gzio's GzLB/LBHarness)

    One LLVMFuzzerTestOneInput ([MgHarness.mg_fuzz_one] at the plain record [gr_opsMg]) from [QIp Y] back to [QIp Y],
    where [Y] is the adapter's list (the driver's buffer and the payload copy: [yok0]).  The FILE calls are
    MgLB/LBStdio's.  The gz calls are taken over an abstract handle invariant [HV Y f] (the live list is [f]'s blocks
    over [Y]) with the five facts        's P2 gives (its LBHandle port's [hinv] with the mode hidden):
    - [HGZOPEN] (gzopen from [QIp Y] gives [HV Y (Some g)] or [QIp Y]), [HGZWRITE], [HGZREAD], [HGZCLOSE] (back to
      [QIp Y]);
    - [HV_frame] (an action that keeps every [QIp X] keeps [HV Y f], with any pure fact of its result),
      [HV_fopen] / [HV_fclose] (a FILE opened or closed while a handle is open moves its block in or out of [Y]).
    [Y] grows by at most one FILE under a handle ([yok]: 4 blocks, the adapter's bytes plus 4096).  The harness:
    - file_compress: fopen IN "rb", gzopen OUT on [fbl fin ++ Y], the fread / gzwrite loop, fclose(in) under the
      handle, gzclose, unlink ([file_compress_LS]);
    - file_uncompress: gzopen OUT "rb" on [Y], fopen IN "wb" under the handle, the gzread / fwrite loop, fclose(out)
      under the handle, gzclose, unlink ([file_uncompress_LS]);
    - the call: the input's write, the two above, the read-back loop ([mg_fuzz_one_LS]).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzProg GzOpenMg GzOblMg GzStrerrorW GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBBaseW LBStdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Lemma szsum_fbl : forall fl Y, szsumG (map gpz (fbl fl ++ Y)) = FILE_BLOCK + szsumG (map gpz Y).
Proof. intros fl Y. reflexivity. Qed.

Lemma fbl_ptr : forall f f', mf_ptr f' = mf_ptr f -> fbl f' = fbl f.
Proof. intros f f' E. unfold fbl. rewrite E. reflexivity. Qed.

(** The adapter's list, and the lists a handle may sit on. *)
Definition yok0 (Y : list (gptr * Z)) : Prop :=
  (length Y <= 2)%nat /\ Forall (fun yb => 0 <= snd yb) Y /\ szsumG (map gpz Y) <= 2 * (MAX_INPUT + 1).
Definition yok (Y : list (gptr * Z)) : Prop :=
  (length Y <= 4)%nat /\ Forall (fun yb => 0 <= snd yb) Y /\ szsumG (map gpz Y) <= 2 * (MAX_INPUT + 1) + 4096.
Definition yokf (Y : list (gptr * Z)) : Prop :=
  (length Y <= 3)%nat /\ Forall (fun yb => 0 <= snd yb) Y /\ szsumG (map gpz Y) + FILE_BLOCK <= 2 * (MAX_INPUT + 1) + 4096.

Lemma yok_of0 : forall Y, yok0 Y -> yok Y.
Proof. intros Y (A & B & C). split; [lia|]. split; [exact B| lia]. Qed.

Lemma yokf_of0 : forall Y, yok0 Y -> yokf Y.
Proof. intros Y (A & B & C). split; [lia|]. split; [exact B| unfold FILE_BLOCK; lia]. Qed.

Lemma yok_fbl0 : forall fl Y, yok0 Y -> yok (fbl fl ++ Y).
Proof.
  intros fl Y (A & B & C). split; [cbn [length app fbl]; lia|].
  split; [constructor; [cbn; unfold FILE_BLOCK; lia| exact B]|]. rewrite szsum_fbl. unfold FILE_BLOCK. lia.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma room_file0 : forall Y, yok0 Y -> mal_okP Y FILE_BLOCK.
Proof.
  intros Y (A & B & C). apply mal_okP_of; [lia| exact B| unfold SUMMAX_G; change (2 ^ 24) with 16777216; lia|
    unfold FILE_BLOCK, MAX_INPUT; lia].
Qed.

Lemma mg_error_LS : forall X msg, mspecLS LBUDGET (QIp X) (mg_error msg) (fun _ => QIp X).
Proof. intros X msg. unfold mg_error. apply stderr_fprintf_LS. Qed.

Lemma mg_unlink_LS : forall X p, mspecLS LBUDGET (QIp X) (mg_unlink p) (fun _ => QIp X).
Proof. intros X p. unfold mg_unlink. apply g_unlinkatW_LS. Qed.

Lemma mg_fopen_at_LS : forall X p wr,
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ mal_okP X FILE_BLOCK) (mg_fopen_at p wr)
    (fun r => QIp (match r with inl f => fbl f | inr _ => [] end ++ X)).
Proof. intros X p wr. unfold mg_fopen_at. apply mg_fopen_LS. Qed.

Lemma massert_LS : forall (P : assn GSt) b, mspecLS LBUDGET P (massert b) (fun _ => P).
Proof. intros P b. unfold massert. destruct b; [apply mspecLS_ret; auto| apply mspecLS_munr]. Qed.

(** The one path minigzip hands gzopen fits the handle's copy (        00:01Z: LBHandle's hshape keeps
    [zlen path <= 4096], as gzio's does). *)
Lemma out_name_len : zlen OUT_NAME <= 4096.
Proof. vm_compute. intro H. discriminate H. Qed.

Section Harness.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

(** The handle invariant and        's P2 facts about it. *)
Variable HV : list (gptr * Z) -> option G -> assn GSt.
Hypothesis HGZOPEN : forall Y p m, yok Y -> zlen p <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen gops p m) (fun r => match r with None => QIp Y | Some g => HV Y (Some g) end).
Hypothesis HGZWRITE : forall Y f buf len,
  mspecLS LBUDGET (HV Y f) (gzwrite gops gfuel f buf len) (fun r => HV Y (fst r)).
Hypothesis HGZREAD : forall Y f len,
  mspecLS LBUDGET (HV Y f) (gzread gops gfuel f len) (fun r => HV Y (fst (fst r))).
Hypothesis HGZCLOSE : forall Y f, mspecLS LBUDGET (HV Y f) (gzclose gops gfuel f) (fun _ => QIp Y).
Hypothesis HV_frame : forall {A} (m : Monad.M GSt A) (P : A -> Prop) Y f,
  (forall X, mspecLS LBUDGET (QIp X) m (fun r s mo => QIp X s mo /\ P r)) ->
  mspecLS LBUDGET (HV Y f) m (fun r s mo => HV Y f s mo /\ P r).
Hypothesis HV_fopen : forall Y f p wr, yokf Y ->
  mspecLS LBUDGET (HV Y f) (mg_fopen_at p wr)
    (fun r => match r with inl fl => HV (fbl fl ++ Y) f | inr _ => HV Y f end).
Hypothesis HV_fclose : forall Y f fl, mspecLS LBUDGET (HV (fbl fl ++ Y) f) (mg_fclose fl) (fun _ => HV Y f).

(** A frame action under the handle (no pure fact). *)
Lemma HV_frame0 : forall {A} (m : Monad.M GSt A) Y f,
  (forall X, mspecLS LBUDGET (QIp X) m (fun _ => QIp X)) -> mspecLS LBUDGET (HV Y f) m (fun _ => HV Y f).
Proof.
  intros A m Y f H. eapply mspecLS_post; [apply (HV_frame m (fun _ => True))|].
  - intros X. eapply mspecLS_post; [apply H|]. intros a s mo HQ. split; [exact HQ| exact I].
  - intros a s mo [HH _]. exact HH.
Qed.

(** ** gz_compress *)

Lemma compress_loop_LS : forall n Y fin out,
  mspecLS LBUDGET (HV (fbl fin ++ Y) out) (mg_compress_loop gops gfuel n fin out)
    (fun r s mo => HV (fbl fin ++ Y) (snd r) s mo /\ mf_ptr (fst r) = mf_ptr fin).
Proof.
  induction n as [|n IH]; intros Y fin out; cbn [mg_compress_loop]; [apply mspecLS_munr|].
  eapply mspecLS_bind; [apply (HV_frame _ (fun r => mf_ptr (snd r) = mf_ptr fin)); intros X; apply mg_fread_LSp|].
  intros [bs fin']. cbn [snd]. apply mspecLS_pure. intros Ef.
  destruct (zlen bs =? 0); [apply mspecLS_ret; intros s mo H; split; [exact H| exact Ef]|].
  eapply mspecLS_bind; [apply HGZWRITE|]. intros [out' r]. cbn [fst].
  eapply mspecLS_seq; [apply massert_LS|]. intros ?u.
  eapply mspecLS_seq with (R := HV (fbl fin ++ Y) out').
  { destruct (r =? zlen bs); [apply mspecLS_ret; auto| apply HV_frame0; intros X; apply mg_error_LS]. }
  intros _. rewrite <- (fbl_ptr fin fin' Ef).
  eapply mspecLS_post; [apply IH|]. intros [fin'' out''] s mo [H E]. cbn [fst snd] in *.
  split; [exact H| congruence].
Qed.

Lemma gz_compress_LS : forall n Y fin out,
  mspecLS LBUDGET (HV (fbl fin ++ Y) out) (mg_gz_compress gops gfuel n fin out) (fun _ => QIp Y).
Proof.
  intros n Y fin out. unfold mg_gz_compress.
  eapply mspecLS_bind; [apply compress_loop_LS|]. intros [fin' out']. cbn [fst snd]. apply mspecLS_pure. intros Ef.
  eapply mspecLS_bind; [rewrite <- (fbl_ptr fin fin' Ef); apply HV_fclose|]. intros ?u.
  eapply mspecLS_bind; [apply HGZCLOSE|]. intros [?u rc]. cbv beta iota.
  destruct (rc =? Z_OK); [apply mspecLS_ret; auto| apply mg_error_LS].
Qed.

Lemma file_compress_LS : forall n Y mode, yok0 Y ->
  mspecLS LBUDGET (QIp Y) (mg_file_compress gops gfuel gm_strerrorW n mode) (fun _ => QIp Y).
Proof.
  intros n Y mode HY. unfold mg_file_compress.
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply mg_fopen_at_LS| intros s mo H; split; [exact H| apply room_file0; exact HY]]|].
  intros [fin|e]; cbn [app].
  2: { eapply mspecLS_seq; [apply mg_perror_LS|]. intros ?u. apply mspecLS_ret. auto. }
  eapply mspecLS_bind; [apply HGZOPEN; [apply yok_fbl0; exact HY| exact out_name_len]|]. intros [g|].
  2: { eapply mspecLS_seq; [apply stderr_fprintf_LS|]. intros ?u.
       eapply mspecLS_bind; [apply mg_fclose_LS|]. intros ?u. apply mspecLS_ret. auto. }
  eapply mspecLS_seq; [apply gz_compress_LS|]. intros ?u.
  eapply mspecLS_bind; [apply mg_unlink_LS|]. intros ?u. apply mspecLS_ret. auto.
Qed.

(** ** gz_uncompress *)

Lemma uncompress_loop_LS : forall n Y fin out,
  mspecLS LBUDGET (HV (fbl out ++ Y) fin) (mg_uncompress_loop gops gfuel n fin out)
    (fun r s mo => HV (fbl out ++ Y) (fst r) s mo /\ mf_ptr (snd r) = mf_ptr out).
Proof.
  induction n as [|n IH]; intros Y fin out; cbn [mg_uncompress_loop]; [apply mspecLS_munr|].
  eapply mspecLS_bind; [apply HGZREAD|]. intros [[fin' len] bs]. cbn [fst].
  destruct (len <? 0).
  { destruct (gzerror fin') as [msg err]. cbv beta iota.
    eapply mspecLS_seq; [apply massert_LS|]. intros ?u.
    eapply mspecLS_seq; [apply HV_frame0; intros X; apply mg_error_LS|]. intros ?u.
    apply mspecLS_ret. intros s mo H. split; [exact H| reflexivity]. }
  destruct (len =? 0); [apply mspecLS_ret; intros s mo H; split; [exact H| reflexivity]|].
  eapply mspecLS_seq; [apply massert_LS|]. intros ?u.
  eapply mspecLS_bind; [apply (HV_frame _ (fun r => mf_ptr (snd r) = mf_ptr out)); intros X; apply mg_fwrite_LSp|].
  intros [w out']. cbn [snd]. apply mspecLS_pure. intros Eo.
  destruct (w =? len).
  - rewrite <- (fbl_ptr out out' Eo). eapply mspecLS_post; [apply IH|]. intros [fin'' out''] s mo [H E].
    cbn [fst snd] in *. split; [exact H| congruence].
  - eapply mspecLS_seq; [apply HV_frame0; intros X; apply mg_error_LS|]. intros ?u.
    apply mspecLS_ret. intros s mo H. split; [exact H| exact Eo].
Qed.

Lemma gz_uncompress_LS : forall n Y fin out,
  mspecLS LBUDGET (HV (fbl out ++ Y) fin) (mg_gz_uncompress gops gfuel n fin out) (fun _ => QIp Y).
Proof.
  intros n Y fin out. unfold mg_gz_uncompress, mg_gzu_tail, mg_gzu_end.
  eapply mspecLS_bind; [apply uncompress_loop_LS|]. intros [fin' out']. cbn [fst snd]. apply mspecLS_pure. intros Eo.
  eapply mspecLS_bind; [rewrite <- (fbl_ptr out out' Eo); apply HV_fclose|]. intros r.
  eapply mspecLS_seq with (R := HV Y fin').
  { destruct (r =? 0); [apply mspecLS_ret; auto| apply HV_frame0; intros X; apply mg_error_LS]. }
  intros _. eapply mspecLS_bind; [apply HGZCLOSE|]. intros [?u rc]. cbv beta iota.
  destruct (rc =? Z_OK); [apply mspecLS_ret; auto| apply mg_error_LS].
Qed.

Lemma file_uncompress_LS : forall n Y, yok0 Y ->
  mspecLS LBUDGET (QIp Y) (mg_file_uncompress gops gfuel gm_strerrorW n) (fun _ => QIp Y).
Proof.
  intros n Y HY. unfold mg_file_uncompress.
  eapply mspecLS_bind; [apply HGZOPEN; [apply yok_of0; exact HY| exact out_name_len]|]. intros [g|].
  2: { eapply mspecLS_seq; [apply stderr_fprintf_LS|]. intros ?u. apply mspecLS_ret. auto. }
  eapply mspecLS_bind; [apply HV_fopen; apply yokf_of0; exact HY|]. intros [out|e].
  - eapply mspecLS_seq; [apply gz_uncompress_LS|]. intros ?u.
    eapply mspecLS_bind; [apply mg_unlink_LS|]. intros ?u. apply mspecLS_ret. auto.
  - eapply mspecLS_seq; [apply HV_frame0; intros X; apply mg_perror_LS|]. intros ?u.
    eapply mspecLS_bind; [apply HGZCLOSE|]. intros ?u. apply mspecLS_ret. auto.
Qed.

(** ** One call *)

Lemma check_loop_LS : forall n d X f off,
  mspecLS LBUDGET (QIp X) (mg_check_loop n d f off) (fun r s mo => QIp X s mo /\ mf_ptr r = mf_ptr f).
Proof.
  induction n as [|n IH]; intros d X f off; cbn [mg_check_loop]; [apply mspecLS_munr|].
  eapply mspecLS_bind; [apply mg_fread_LSp|]. intros [bs f']. cbn [snd]. apply mspecLS_pure. intros Ef.
  destruct (zlen bs =? 0); [apply mspecLS_ret; intros s mo H; split; [exact H| exact Ef]|].
  eapply mspecLS_seq; [apply massert_LS|]. intros ?u.
  eapply mspecLS_post; [apply IH|]. intros r s mo [H E]. split; [exact H| congruence].
Qed.

Theorem mg_fuzz_one_LS : forall Y d, yok0 Y ->
  mspecLS LBUDGET (QIp Y) (mg_fuzz_one gops gfuel gm_strerrorW d) (fun _ => QIp Y).
Proof.
  intros Y d HY. unfold mg_fuzz_one.
  destruct (_ || _); [apply mspecLS_ret; auto|]. cbv zeta.
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply mg_fopen_at_LS| intros s mo H; split; [exact H| apply room_file0; exact HY]]|].
  intros [f|e]; cbn [app].
  2: { eapply mspecLS_seq; [apply mg_perror_LS|]. intros ?u. apply mspecLS_ret. auto. }
  eapply mspecLS_bind; [apply mg_fwrite_LSp|]. intros [w f']. cbn [snd]. apply mspecLS_pure. intros Ef.
  eapply mspecLS_seq with (R := QIp (fbl f ++ Y)).
  { destruct (w =? zlen d); [apply mspecLS_ret; auto| apply mg_error_LS]. }
  intros _. rewrite <- (fbl_ptr f f' Ef).
  eapply mspecLS_bind; [apply mg_fclose_LS|]. intros r.
  eapply mspecLS_seq with (R := QIp Y).
  { destruct (r =? 0); [apply mspecLS_ret; auto| apply mg_error_LS]. }
  intros _. eapply mspecLS_bind; [apply (file_compress_LS _ Y _ HY)|]. intros rc.
  (* mgz-ag1: the fixed harness (20a1fa55) reads back only after file_uncompress returned 0 *)
  cbv beta. destruct (rc =? 0); [| apply mspecLS_ret; auto].
  eapply mspecLS_bind; [apply (file_uncompress_LS _ Y HY)|]. intros ru.
  cbv beta. destruct (ru =? 0); [| apply mspecLS_ret; auto].
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply mg_fopen_at_LS| intros s mo H; split; [exact H| apply room_file0; exact HY]]|].
  intros [g|e]; cbn [app].
  2: { eapply mspecLS_seq; [apply mg_perror_LS|]. intros ?u. apply mspecLS_ret. auto. }
  eapply mspecLS_bind; [apply check_loop_LS|]. intros g'. apply mspecLS_pure. intros Eg.
  rewrite <- (fbl_ptr g g' Eg).
  eapply mspecLS_bind; [apply mg_fclose_LS|]. intros r2.
  eapply mspecLS_seq with (R := QIp Y).
  { destruct (r2 =? 0); [apply mspecLS_ret; auto| apply mg_error_LS]. }
  intros _. apply mspecLS_ret. auto.
Qed.

End Harness.

End WithCeiling.
