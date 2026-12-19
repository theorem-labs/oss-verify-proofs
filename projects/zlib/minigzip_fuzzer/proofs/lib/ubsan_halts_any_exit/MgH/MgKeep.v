(** * MgH.MgKeep — minigzip S2 (       ): what the stdio model's calls keep of the files a read handle reads.

    [keepsM P c]: every result of [c] (a leaf of its tree, Lib/ITreeLeaf's [tleaf]) leaves the state related to
    the start by [P].  For [P] a preorder it composes through [mbind], [mloop], and holds for [mret], [mget],
    [msys], [mpick], [munr].  At [P := rd_keepW] (every fd reading a held file still does) it holds for        's
    [mg_fwrite], [mg_fclose] and for [mg_error]: writes and closes never take a held file away
    (GzBridgesWW's [write_rd_keepW], GzBridgesOW's [close_rd_keepW]).  The bridges from        's raw statements
    to MgCallees' shapes take these through [implM_reach]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree ITreeLeaf Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnvW GzStdioMg GzBridgesF GzBridgesOW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesWW GzWrOkW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section K.
Context {St : Type}.
Variable P : St -> St -> Prop.
Hypothesis Prefl : forall s, P s s.
Hypothesis Ptrans : forall s1 s2 s3, P s1 s2 -> P s2 s3 -> P s1 s3.

Definition keepsM {A} (c : @M St A) : Prop := forall s a s', tleaf (c s) (Ok (a, s')) -> P s s'.

Lemma keepsM_ret : forall {A} (a : A), keepsM (mret a).
Proof. intros A a s b s' H. cbn in H. injection H as _ <-. apply Prefl. Qed.

Lemma keepsM_unr : forall {A}, keepsM (@munr St A).
Proof. intros A s a s' H. cbn in H. discriminate H. Qed.

Lemma keepsM_bind : forall {A B} (c : @M St A) (k : A -> @M St B),
  keepsM c -> (forall a, keepsM (k a)) -> keepsM (mbind c k).
Proof.
  intros A B c k Hc Hk s b s'' H. unfold mbind in H. apply tleaf_ebind in H. destruct H as ([a s'] & H1 & H2).
  cbn [fst snd] in H2. exact (Ptrans _ _ _ (Hc _ _ _ H1) (Hk a _ _ _ H2)).
Qed.

Lemma keepsM_get : keepsM mget.
Proof. intros s a s' H. cbn in H. injection H as _ <-. apply Prefl. Qed.

Lemma keepsM_sys : forall {A} n (dec : resp -> option A), keepsM (msys n dec).
Proof.
  intros A n dec s a s' H. unfold msys, enode in H. cbn [tleaf] in H. destruct H as [rsp H].
  destruct (dec rsp); cbn in H; [injection H as _ <-; apply Prefl| discriminate H].
Qed.

Lemma keepsM_upd : forall f, (forall s, P s (f s)) -> keepsM (mupd f).
Proof. intros f Hf s a s' H. cbn in H. injection H as _ <-. apply Hf. Qed.

Lemma keepsM_loop : forall {X R} fuel (body : X -> @M St (X + R)) x,
  (forall x, keepsM (body x)) -> keepsM (mloop fuel body x).
Proof.
  intros X R fuel. induction fuel as [|f IH]; intros body x Hb; cbn [mloop]; [apply keepsM_unr|].
  apply keepsM_bind; [apply Hb|]. intros [x'|r]; [apply IH; exact Hb| apply keepsM_ret].
Qed.

Lemma keepsM_pick : forall n, keepsM (mpick n).
Proof. intros n s a s' H. cbn in H. destruct H as [bs H]. injection H as _ <-. apply Prefl. Qed.
End K.

Section G.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Notation kR := (keepsM rd_keepW).

Lemma kR_ret : forall {A} (a : A), kR (mret a).
Proof. intros A a. exact (keepsM_ret rd_keepW rd_keepW_refl a). Qed.

Lemma kR_unr : forall {A}, kR (@munr GSt A).
Proof. intros A. exact (keepsM_unr rd_keepW). Qed.

Lemma kR_bind : forall {A B} (c : M GSt A) (k : A -> M GSt B), kR c -> (forall a, kR (k a)) -> kR (mbind c k).
Proof. intros A B c k. exact (keepsM_bind rd_keepW rd_keepW_trans c k). Qed.

Lemma kR_sys : forall {A} n (dec : resp -> option A), kR (@msys GSt A n dec).
Proof. intros A n dec. exact (keepsM_sys rd_keepW rd_keepW_refl n dec). Qed.

Lemma kR_lift : forall {A} (c : M PState A), kR (lift c).
Proof.
  intros A c s a s' H. unfold lift in H. apply tleaf_ebind in H. destruct H as ([a0 p] & _ & H2). cbn in H2.
  injection H2 as _ <-. intros fd Hf. unfold rd_file, gfd in *. cbn [gs_fds gs_fs set_p]. exact Hf.
Qed.

Lemma kR_free : forall o, kR (g_free o).
Proof. intros [p|]; [apply kR_lift| apply kR_ret]. Qed.

Lemma kR_close : forall fd, kR (g_sys_close fd).
Proof.
  intros fd. unfold g_sys_close. destruct (_ || _); [| apply kR_unr].
  apply kR_bind; [apply kR_sys|]. intros v. destruct (v =? 0); [| apply kR_ret].
  apply kR_bind; [| intros; apply kR_ret].
  apply (keepsM_upd rd_keepW). intros s. exact (close_rd_keepW fd 0 s).
Qed.

Lemma writev_resW_keep : forall s fd bs r s', writev_resW s fd bs = Some (r, s') -> rd_keepW s s'.
Proof.
  (* #2049 (       m10): [rd_file] holds of every fd (an inode always has bytes; GzM/MReadG p6g3), so
     [rd_keepW] holds of every pair of ghosts *)
  intros s fd bs r s' _ fd' _ i off _. reflexivity.
Qed.

Lemma kR_writevFW : forall fd bufs, kR (g_sys_writevFW fd bufs).
Proof.
  intros fd bufs s r s' H. unfold g_sys_writevFW in H. unfold mbind at 1 in H. apply tleaf_ebind in H.
  destruct H as ([s0 s1] & H1 & H2). cbn in H1. injection H1 as <- <-. cbn [fst snd] in H2.
  destruct (_ && _ && _ && _ && _); [| cbn in H2; discriminate H2].
  lazymatch type of H2 with context [writev_resW ?a ?b ?c] => destruct (writev_resW a b c) as [[r0 s2]|] eqn:E end;
    [| cbn in H2; discriminate H2].
  unfold mbind in H2. apply tleaf_ebind in H2. destruct H2 as ([v s3] & H3 & H4). cbn [fst snd] in H4.
  pose proof (keepsM_sys (fun x y : GSt => x = y) (fun x => eq_refl) _ _ s v s3 H3) as E3. cbn beta in E3. subst s3.
  apply tleaf_ebind in H4. destruct H4 as ([u s4] & H5 & H6). cbn in H5. injection H5 as _ <-. cbn [fst snd] in H6.
  cbn in H6. injection H6 as _ <-. exact (writev_resW_keep _ _ _ _ _ E).
Qed.

Lemma kR_wvF : forall fd b s, kR (mg_wvF fd b s).
Proof.
  intros fd b s. unfold mg_wvF. apply kR_bind; [apply kR_writevFW|]. intros r. destruct (_ =? _); [apply kR_ret| apply kR_unr].
Qed.

Lemma kR_fwrite : forall f bs, kR (mg_fwrite f bs).
Proof.
  intros f bs. unfold mg_fwrite. destruct (_ <? _); [| apply kR_ret].
  apply kR_bind; [apply kR_wvF| intros; apply kR_ret].
Qed.

Lemma kR_fclose : forall f, kR (mg_fclose f).
Proof.
  intros f. unfold mg_fclose. apply kR_bind.
  - destruct (_ =? 0); [apply kR_ret|]. destruct (mf_wr f); [apply kR_wvF| apply kR_unr].
  - intros _. apply kR_bind; [apply kR_close|]. intros r. apply kR_bind; [apply kR_free| intros; apply kR_ret].
Qed.

Lemma kR_stdio_writev : forall fd buf s, kR (@stdio_writev GSt fd buf s).
Proof.
  intros fd buf s. unfold stdio_writev. apply (keepsM_loop rd_keepW rd_keepW_refl rd_keepW_trans). intros iovs.
  unfold wv_body. apply kR_bind; [apply kR_sys|]. intros k. destruct (_ =? _); apply kR_ret.
Qed.

Lemma kR_stderr_pieces : forall ps buf, kR (@stderr_pieces GSt buf ps).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply kR_ret|].
  destruct (_ <? _); [apply kR_bind; [apply kR_stdio_writev| intros; apply IH]| apply IH].
Qed.

Lemma kR_error : forall msg, kR (mg_error msg).
Proof.
  intros msg. unfold mg_error, stderr_fprintf. apply kR_bind; [apply kR_stderr_pieces| intros; apply kR_stdio_writev].
Qed.

(** fwrite's result: the whole buffer. *)
Lemma fwrite_res : forall f bs s r s', tleaf (mg_fwrite f bs s) (Ok (r, s')) -> fst r = zlen bs.
Proof.
  intros f bs s r s' H. unfold mg_fwrite in H. destruct (_ <? _).
  - unfold mbind in H. apply tleaf_ebind in H. destruct H as ([u s1] & _ & H2). cbn in H2. injection H2 as <- _.
    reflexivity.
  - cbn in H. injection H as <- _. reflexivity.
Qed.

End G.
