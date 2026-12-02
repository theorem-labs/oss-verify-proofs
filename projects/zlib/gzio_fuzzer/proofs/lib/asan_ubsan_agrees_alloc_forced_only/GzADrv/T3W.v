(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzADrv Require Import DrvTW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section T3.
(** One call of the reference: its result, the fd table and file system it leaves and the rest of the word, from the
    payload, the fd table, the file system and the word ([None]: undefined). *)
Variable gc : list Z -> list (word * FdEntry) -> Fs -> list bool -> option (Z * list (word * FdEntry) * Fs * list bool).
(** The fd table every call starts from (the driver's: GzCanon's [fds_std], DrvDefs' [fds0]). *)
Variable fds_c : list (word * FdEntry).
(** The file systems calls start on (the name premises). *)
Variable FSOK : Fs -> Prop.
(** The payloads calls take (bytes: every payload is a suffix of the input file's bytes). *)
Variable DOK : list Z -> Prop.
Hypothesis DOK_payload : forall data : list byte, DOK (payload_of (map bv_unsigned data)).
Hypothesis GC_TOT : forall d FS w, DOK d -> FSOK FS -> exists r FS' w', gc d fds_c FS w = Some (r, fds_c, FS', w').
Hypothesis GC_KEEP : forall d FS w r fds' FS' w', DOK d -> FSOK FS -> gc d fds_c FS w = Some (r, fds', FS', w') ->
  FSOK FS'.
(** A call reads a prefix of its word: the same outcome with any rest after the bits it read. *)
Hypothesis GC_SPLIT : forall d FS w r fds' FS' w', DOK d -> FSOK FS -> gc d fds_c FS w = Some (r, fds', FS', w') ->
  forall w2, exists w1, gc d fds_c FS w1 = Some (r, fds', FS', w2).
Hypothesis GC_01 : forall d FS w r fds' FS' w', DOK d -> gc d fds_c FS w = Some (r, fds', FS', w') -> r = 0 \/ r = -1.

(** GzEq/GzRef's [gz_calls] over [gc], word for word. *)
Fixpoint gzc (d : list Z) (n : nat) (fds : list (word * FdEntry)) (fs : Fs) (w : list bool)
    : option (list Z * list (word * FdEntry) * Fs * list bool) :=
  match n with
  | O => Some ([], fds, fs, w)
  | S n' =>
      match gc d fds fs w with
      | Some (r, fds1, fs1, w1) =>
          match gzc d n' fds1 fs1 w1 with
          | Some (rs, fds2, fs2, w2) => Some (r :: rs, fds2, fs2, w2)
          | None => None
          end
      | None => None
      end
  end.

(** One call's result and file system, by its word (DRV's [rc_of_w] / [fs_of_w] at the reference). *)
Definition rc_c (d : list Z) (FS : Fs) (w : list bool) : Z :=
  match gc d fds_c FS w with Some (r, _, _, _) => r | None => 0 end.
Definition fs_c (d : list Z) (FS : Fs) (w : list bool) : Fs :=
  match gc d fds_c FS w with Some (_, _, FS', _) => FS' | None => FS end.

(** The results of [n] calls, one word each. *)
Fixpoint rcsW (d : list Z) (n : nat) (FS : Fs) (ws : list (list bool)) : list Z :=
  match n with O => [] | S n' => rc_c d FS (hd [] ws) :: rcsW d n' (fs_c d FS (hd [] ws)) (tl ws) end.

Lemma rc_fs_c : forall d FS w r FS' w', gc d fds_c FS w = Some (r, fds_c, FS', w') -> rc_c d FS w = r /\ fs_c d FS w = FS'.
Proof. intros d FS w r FS' w' H. unfold rc_c, fs_c. rewrite H. split; reflexivity. Qed.

Lemma gz_linesW_rcs : forall d n FS ws, gz_linesW rc_c fs_c d n FS ws = concat (map dec_line (rcsW d n FS ws)).
Proof.
  intros d n. induction n as [|n IH]; intros FS ws; [reflexivity|]. cbn [gz_linesW rcsW map concat]. rewrite IH. reflexivity.
Qed.

Lemma rcsW_01 : forall d n FS ws, DOK d -> FSOK FS -> Forall (fun r => r = 0 \/ r = -1) (rcsW d n FS ws).
Proof.
  intros d n FS ws HD. revert FS ws. induction n as [|n IH]; intros FS ws HFS; [constructor|]. cbn [rcsW].
  destruct (GC_TOT d FS (hd [] ws) HD HFS) as (r & FS1 & w1 & Hc). destruct (rc_fs_c _ _ _ _ _ _ Hc) as [-> ->].
  constructor; [exact (GC_01 _ _ _ _ _ _ _ HD Hc)|]. exact (IH FS1 (tl ws) (GC_KEEP _ _ _ _ _ _ _ HD HFS Hc)).
Qed.

(** The calls of any list of words are those of one word. *)
Lemma calls_of_words : forall d n FS, DOK d -> FSOK FS -> forall ws, exists w w',
  gzc d n fds_c FS w = Some (rcsW d n FS ws, fds_c, fs_iterW fs_c d n FS ws, w').
Proof.
  intros d n FS HD. revert FS. induction n as [|n IH]; intros FS HFS ws; [exists [], []; reflexivity|].
  destruct (GC_TOT d FS (hd [] ws) HD HFS) as (r & FS1 & w1 & Hc).
  pose proof (GC_KEEP _ _ _ _ _ _ _ HD HFS Hc) as HFS1.
  destruct (IH FS1 HFS1 (tl ws)) as (w2 & w2' & H2).
  destruct (GC_SPLIT _ _ _ _ _ _ _ HD HFS Hc w2) as (w0 & H0).
  exists w0, w2'. cbn [gzc rcsW fs_iterW]. rewrite H0, H2.
  destruct (rc_fs_c _ _ _ _ _ _ Hc) as [-> ->]. reflexivity.
Qed.

(** The calls of one word are those of the list of what each call leaves of it. *)
Lemma words_of_calls : forall d n FS w rs fds' FS' w', DOK d -> FSOK FS -> gzc d n fds_c FS w = Some (rs, fds', FS', w') ->
  exists ws, rs = rcsW d n FS ws /\ FS' = fs_iterW fs_c d n FS ws /\ fds' = fds_c.
Proof.
  intros d n FS w rs fds' FS' w' HD. revert FS w rs fds' FS' w'. induction n as [|n IH]; intros FS w rs fds' FS' w' HFS H.
  - cbn in H. injection H as <- <- <- <-. exists []. split; [reflexivity| split; reflexivity].
  - cbn [gzc] in H. destruct (GC_TOT d FS w HD HFS) as (r & FS1 & w1 & Hc). rewrite Hc in H.
    destruct (gzc d n fds_c FS1 w1) as [[[[rs1 fds2] FS2] w2]|] eqn:H1; [| discriminate H].
    injection H as <- <- <- <-.
    destruct (IH FS1 w1 rs1 fds2 FS2 w2 (GC_KEEP _ _ _ _ _ _ _ HD HFS Hc) H1) as (ws & E1 & E2 & E3).
    exists (w :: ws). cbn [rcsW fs_iterW hd tl]. destruct (rc_fs_c _ _ _ _ _ _ Hc) as [-> ->].
    split; [rewrite E1; reflexivity| split; [exact E2| exact E3]].
Qed.

(* ------------------------------------------------------------------------- *)
(* canonG's trace function over Spec/Canon's names                           *)
(* ------------------------------------------------------------------------- *)

(** GzCanon's [exit_of]: 0, or 78 if a call returned anything but 0 or -1, or 0 when bit 15 of the config word asks
    for the allocation count. *)
Definition exitW (data rcs : list Z) : Z :=
  if Z.testbit (znth data 0 + znth data 1 * 256) 15 then 0
  else if existsb (fun r => negb ((r =? 0) || (r =? -1))) rcs then 78 else 0.

Lemma exitW_01 : forall data rcs, Forall (fun r => r = 0 \/ r = -1) rcs -> exitW data rcs = 0.
Proof.
  intros data rcs H. unfold exitW. destruct (Z.testbit _ 15); [reflexivity|].
  replace (existsb (fun r => negb ((r =? 0) || (r =? -1))) rcs) with false; [reflexivity|].
  symmetry. apply Bool.not_true_iff_false. intros E. apply existsb_exists in E as (r & Hin & Hr).
  rewrite Forall_forall in H. destruct (H r Hin) as [-> | ->]; discriminate Hr.
Qed.

(** canonG's file branch: the header checks, then the calls on one word. *)
Definition ctW_file (data : list Z) (fs : Fs) (w : list bool) : option (ctrace * Fs) :=
  let len := zlength data in
  if 67108864 <=? len then Some (mkCT 2 msg_too_big 2, fs)
  else if len <? 6 then Some (mkCT 2 msg_short_hdr 2, fs)
  else if len <? 6 + cfg_len data then Some (mkCT 2 msg_cfg_overrun 2, fs)
  else match gzc (payload_of data) (cfg_calls data) fds_c fs w with
       | Some (rcs, _, fs', _) => Some (mkCTc [(1, concat (map dec_line rcs))] (exitW data rcs), fs')
       | None => None
       end.

(** canonG's run: the driver's branches, [ok] the driver's open answered. *)
Definition ctW (argv : list (list Z)) (fs : Fs) (ok : bool) (w : list bool) : option (ctrace * Fs) :=
  if negb (Z.of_nat (length argv) =? 2) then Some (mkCT 2 (msg_usage (nth 0 argv [])) 2, fs)
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path fs else OCFail) with
    | OCFail => Some (mkCT 2 (msg_cannot_open path) 2, fs)
    | OCDir => Some (mkCT 2 (msg_read_error path) 2, fs)
    | OCFile data => ctW_file (map bv_unsigned data) fs w
    end.

(** [ctW]'s trace set: the prefixes of its runs, over the open bit and one word (canonG's shape). *)
Definition ctWT (argv : list (list Z)) (fs : Fs) : list event -> Prop :=
  fun tr => exists ok w r, ctW argv fs ok w = Some r /\ is_prefix tr (gz_eventsW r).


Lemma cfg_calls_pos : forall data, (1 <= cfg_calls data)%nat.
Proof. intros data. unfold cfg_calls. pose proof (Z.land_nonneg (if 0 <? cfg_len data then znth data 2 else 0) 3). lia. Qed.

(** The file branch, one list of words against one word: the same events. *)
Lemma file_words_word : forall data fs, DOK (payload_of data) -> FSOK fs -> forall ws, exists w r,
  ctW_file data fs w = Some r /\ gz_eventsW r = gz_eventsW (gz_file_traceW rc_c fs_c data fs ws).
Proof.
  intros data fs HD HFS ws. unfold ctW_file, gz_file_traceW. cbv zeta.
  destruct (67108864 <=? zlength data); [exists [], (mkCT 2 msg_too_big 2, fs); split; reflexivity|].
  destruct (zlength data <? 6); [exists [], (mkCT 2 msg_short_hdr 2, fs); split; reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [exists [], (mkCT 2 msg_cfg_overrun 2, fs); split; reflexivity|].
  destruct (calls_of_words (payload_of data) (cfg_calls data) fs HD HFS ws) as (w & w' & H).
  exists w. rewrite H. eexists. split; [reflexivity|].
  rewrite (exitW_01 data _ (rcsW_01 _ _ _ ws HD HFS)).
  pose proof (cfg_calls_pos data) as P. destruct (cfg_calls data) as [|k] eqn:Ek; [lia|].
  unfold gz_eventsW, ct_events. cbn [fst snd ct_chunks ct_code gz_call_chunksW].
  rewrite gz_linesW_rcs. cbn [rcsW map concat evws fst snd]. unfold evw. rewrite map_app. reflexivity.
Qed.

Lemma file_word_words : forall data fs w r, DOK (payload_of data) -> FSOK fs -> ctW_file data fs w = Some r -> exists ws,
  gz_eventsW r = gz_eventsW (gz_file_traceW rc_c fs_c data fs ws).
Proof.
  intros data fs w r HD HFS H. unfold ctW_file, gz_file_traceW in *. cbv zeta in *.
  destruct (67108864 <=? zlength data); [injection H as <-; exists []; reflexivity|].
  destruct (zlength data <? 6); [injection H as <-; exists []; reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [injection H as <-; exists []; reflexivity|].
  destruct (gzc (payload_of data) (cfg_calls data) fds_c fs w) as [[[[rcs fds'] fs'] w']|] eqn:Hg; [| discriminate H].
  injection H as <-.
  destruct (words_of_calls _ _ _ _ _ _ _ _ HD HFS Hg) as (ws & -> & -> & _).
  exists ws. rewrite (exitW_01 data _ (rcsW_01 _ _ _ ws HD HFS)).
  pose proof (cfg_calls_pos data) as P. destruct (cfg_calls data) as [|k] eqn:Ek; [lia|].
  unfold gz_eventsW, ct_events. cbn [fst snd ct_chunks ct_code gz_call_chunksW].
  rewrite gz_linesW_rcs. cbn [rcsW map concat evws fst snd]. unfold evw. rewrite map_app. reflexivity.
Qed.

(** T3's core: DRV's trace set at the reference is the union over the open bit and one word of [ctW]'s traces. *)
Theorem T_gzW_ctW : forall argvb fs, FSOK fs -> forall tr,
  T_gzW rc_c fs_c argvb fs tr <-> exists ok w r, ctW (argv_Z argvb) fs ok w = Some r /\ is_prefix tr (gz_eventsW r).
Proof.
  intros argvb fs HFS tr. unfold T_gzW, gz_ctrace_ofW, ctW. split.
  - intros (ok & ws & Hp). exists ok.
    destruct (negb (Z.of_nat (length (argv_Z argvb)) =? 2)); [exists []; eexists; split; [reflexivity| exact Hp]|]. cbv zeta in *.
    destruct (if ok then open_class (nth 1 (argv_Z argvb) []) fs else OCFail) as [| |data].
    + exists []. eexists. split; [reflexivity| exact Hp].
    + exists []. eexists. split; [reflexivity| exact Hp].
    + destruct (file_words_word (map bv_unsigned data) fs (DOK_payload data) HFS ws) as (w & r & H1 & H2).
      exists w, r. split; [exact H1| rewrite H2; exact Hp].
  - intros (ok & w & r & H & Hp). exists ok.
    destruct (negb (Z.of_nat (length (argv_Z argvb)) =? 2)); [injection H as <-; exists []; exact Hp|]. cbv zeta in *.
    destruct (if ok then open_class (nth 1 (argv_Z argvb) []) fs else OCFail) as [| |data].
    + injection H as <-. exists []. exact Hp.
    + injection H as <-. exists []. exact Hp.
    + destruct (file_word_words (map bv_unsigned data) fs w r (DOK_payload data) HFS H) as (ws & E). exists ws. rewrite <- E. exact Hp.
Qed.

End T3.
