(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITreeFO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Export RelSpec.
(*           (#2049): gzio's file relations, as the round-trip donor exports them *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Export RelSpecF.
(*           h6a: the driver open's relation (minigzip p5h1's OpenShort, md5          there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Export OpenShort.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OpenGuard.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Definition areg (ms : machine_state) (r : bv 5) : word := reg_get (ms_regs ms) r.
Lemma in_a0_si : forall segs ms x8, in_arg (sys_input segs ms x8) 0 = areg ms 10.
Proof. reflexivity. Qed.
Lemma in_a1_si : forall segs ms x8, in_arg (sys_input segs ms x8) 1 = areg ms 11.
Proof. reflexivity. Qed.
Lemma in_a2_si : forall segs ms x8, in_arg (sys_input segs ms x8) 2 = areg ms 12.
Proof. reflexivity. Qed.
Lemma in_a3_si : forall segs ms x8, in_arg (sys_input segs ms x8) 3 = areg ms 13.
Proof. reflexivity. Qed.
Lemma in_a4_si : forall segs ms x8, in_arg (sys_input segs ms x8) 4 = areg ms 14.
Proof. reflexivity. Qed.
Lemma in_a5_si : forall segs ms x8, in_arg (sys_input segs ms x8) 5 = areg ms 15.
Proof. reflexivity. Qed.
Lemma in_mem_si : forall segs ms x8, in_mem (sys_input segs ms x8) = ms_read_byte ms.
Proof. reflexivity. Qed.
Lemma in_wmem_si : forall segs ms x8, in_wmem (sys_input segs ms x8) = ms_writable_byte segs ms.
Proof. reflexivity. Qed.

Definition bytes_in (mp : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) <= 2^64 /\
  forall i, (i < length bs)%nat -> mp (wa (a + Z.of_nat i)) = nth_error bs i.

Lemma ms_read_byte_mrd : forall segs ms a,
  ms_rom ms = seg_rom segs -> ms_read_byte ms a = mrd segs (ms_mem ms) a.
Proof. intros segs ms a H. unfold ms_read_byte, mrd. rewrite H. reflexivity. Qed.

Lemma bytes_at_in : forall segs ms a bs,
  ms_rom ms = seg_rom segs -> bytes_at segs (ms_mem ms) a bs -> bytes_in (ms_read_byte ms) a bs.
Proof.
  intros segs ms a bs Hrom (Ha & Hl & H). split; [lia|]. split; [lia|].
  intros i Hi. rewrite (ms_read_byte_mrd segs) by exact Hrom. apply H. exact Hi.
Qed.

Lemma bytes_in_app : forall mp a bs1 bs2,
  bytes_in mp a (bs1 ++ bs2) <-> bytes_in mp a bs1 /\ bytes_in mp (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros mp a bs1 bs2. unfold bytes_in. rewrite length_app. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i) with (a + Z.of_nat (length bs1 + i)) by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_in_cons : forall mp a b bs,
  bytes_in mp a (b :: bs) -> mp (wa a) = Some b /\ bytes_in mp (a + 1) bs.
Proof.
  intros mp a b bs H. change (b :: bs) with ([b] ++ bs) in H. apply bytes_in_app in H as [H1 H2].
  split; [|exact H2]. destruct H1 as (_ & _ & H1). specialize (H1 0%nat ltac:(cbn; lia)).
  rewrite Z.add_0_r in H1. exact H1.
Qed.

Lemma read_bytes_aux_bytes_in : forall bs mp a,
  bytes_in mp a bs -> read_bytes_aux mp (wa a) (length bs) = Some bs.
Proof.
  induction bs as [|b bs IH]; intros mp a H; [reflexivity|].
  apply bytes_in_cons in H as [Hb H]. cbn [read_bytes_aux length]. rewrite Hb.
  rewrite wa_succ, (IH _ _ H). reflexivity.
Qed.

Lemma word_to_nat_of_nat : forall n, Z.of_nat n < 2^64 -> word_to_nat (Z_to_bv 64 (Z.of_nat n)) = n.
Proof. intros. unfold word_to_nat. rewrite unsigned_lit by lia. lia. Qed.

Lemma read_bytes_map_bytes_in : forall bs mp a,
  bytes_in mp a bs -> Z.of_nat (length bs) < 2^64 ->
  read_bytes_map mp (wa a) (Z_to_bv 64 (Z.of_nat (length bs))) = Some bs.
Proof.
  intros bs mp a H Hl. rewrite read_bytes_map_eq. rewrite word_to_nat_of_nat by exact Hl.
  apply read_bytes_aux_bytes_in, H.
Qed.

(* LPS read_cstr_aux tests access_okb a 1 at EVERY byte (State.v l.1551-1566),
   so both lemmas take the TASK_SIZE bound; the two texts are the simdjson donor's ( Lib/Nodes.v l.139-180)
   verbatim. *)
Lemma read_cstr_aux_bytes_in : forall str fuel mp a,
  (length str < fuel)%nat -> ~ In (Z_to_bv 8 0) str ->
  (a + Z.of_nat (length str) < TASK_SIZE)%Z ->
  bytes_in mp a (str ++ [Z_to_bv 8 0]) ->
  read_cstr_aux mp (wa a) fuel = CstrOk str.
Proof.
  induction str as [|b str IH]; intros fuel mp a Hf Hnz Hlo H.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb _].
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb. reflexivity.
  - destruct fuel as [|fuel]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _).
    cbn [app] in H. apply bytes_in_cons in H as [Hb H].
    cbn [length] in Hlo.
    assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
    assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
    rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne, wa_succ. rewrite (IH fuel mp (a + 1)); [reflexivity| cbn in Hf; lia | | lia |exact H].
    intro Hin. apply Hnz. right. exact Hin.
Qed.

Lemma read_cstr_aux_toolong_bytes_in : forall fuel str mp a,
  (fuel <= length str)%nat -> ~ In (Z_to_bv 8 0) str ->
  (fuel <> 0%nat -> a + Z.of_nat fuel <= TASK_SIZE)%Z ->
  bytes_in mp a str ->
  read_cstr_aux mp (wa a) fuel = CstrTooLong.
Proof.
  induction fuel as [|fuel IH]; intros str mp a Hf Hnz Hlo H; [reflexivity|].
  specialize (Hlo ltac:(lia)).
  destruct str as [|b str]; [cbn in Hf; lia|]. pose proof H as (Ha0 & _ & _). apply bytes_in_cons in H as [Hb H].
  assert (Hwa : bv_unsigned (wa a) = a) by (apply wa_unsigned; unfold TASK_SIZE in Hlo; lia).
  assert (Hacc : access_okb (wa a) 1 = true) by (rewrite access_okb_one, Hwa; apply Z.ltb_lt; lia).
  rewrite (read_cstr_aux_accepted _ _ _ Hacc). rewrite Hb.
  assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
  { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
  rewrite Hne, wa_succ. rewrite (IH str mp (a + 1)); [reflexivity| cbn in Hf; lia | | intros _; lia |exact H].
  intro Hin. apply Hnz. right. exact Hin.
Qed.

Definition iovec_bytes (iovs : list (word * word)) : list byte :=
  flat_map (fun p => le8 (fst p) ++ le8 (snd p)) iovs.

Lemma length_iovec_bytes : forall iovs, length (iovec_bytes iovs) = (16 * length iovs)%nat.
Proof.
  induction iovs as [|[b l] iovs IH]; [reflexivity|]. cbn [iovec_bytes flat_map fst snd].
  rewrite !length_app, !length_le8. unfold iovec_bytes in IH. rewrite IH. cbn [length]. lia.
Qed.

Lemma read_u64_bytes_in : forall mp a v,
  bytes_in mp a (le8 v) -> read_u64 mp (wa a) = Some v.
Proof.
  intros mp a v H. unfold read_u64.
  pose proof (read_bytes_map_bytes_in _ _ _ H ltac:(rewrite length_le8; cbn; lia)) as R. rewrite length_le8 in R.
  change (Z.of_nat 8) with 8 in R. rewrite R. rewrite le_bytes_to_word_le8. reflexivity.
Qed.

Lemma wa_add : forall a (k : word), (wa a + k)%bv = wa (a + bv_unsigned k).
Proof. intros. rewrite <- (Z_to_bv_bv_unsigned k) at 1. unfold wa. apply lit_add_lit. Qed.

Lemma wa_unsigned_id : forall w : word, wa (bv_unsigned w) = w.
Proof. intros. unfold wa. apply Z_to_bv_bv_unsigned. Qed.

Lemma copy_iovecs_aux_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs ->
  copy_iovecs_aux mp (wa a) (length iovs) = ImpOk iovs.
Proof.
  induction iovs as [|[b l] iovs IH]; intros bufs mp a H HF; [reflexivity|].
  inversion HF as [|iov bs iovs' bufs' [Hl Hlen] HF' E1 E2]; subst.
  cbn [iovec_bytes flat_map fst snd] in H. rewrite <- app_assoc in H.
  apply bytes_in_app in H as [H1 H]. apply bytes_in_app in H as [H2 H3].
  rewrite !length_le8 in H2. rewrite !length_le8 in H3.
  cbn [copy_iovecs_aux length]. unfold read_iovec_entry. rewrite (read_u64_bytes_in _ _ _ H1).
  rewrite !wa_add. change (bv_unsigned (8%bv : word)) with 8. change (bv_unsigned (16%bv : word)) with 16.
  replace (a + Z.of_nat 8) with (a + 8) in H2 by lia. rewrite (read_u64_bytes_in _ _ _ H2).
  cbn [snd] in Hl. subst l. rewrite unsigned_lit by lia.
  replace (2 ^ 63 <=? Z.of_nat (length bs)) with false by (symmetry; apply Z.leb_gt; lia).
  replace (a + Z.of_nat 8 + Z.of_nat 8) with (a + 16) in H3 by lia.
  unfold iovec_bytes in IH. rewrite (IH _ _ _ H3 HF'). reflexivity.
Qed.

Lemma iovs_access_okb_of : forall iovs (bufs : list (list byte)),
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  iovs_access_okb iovs = true.
Proof.
  intros iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  unfold iovs_access_okb in *. cbn [forallb fst snd]. rewrite IH, andb_true_r.
  cbn [snd] in Hl. subst l. cbn [fst] in Hb. rewrite unsigned_lit by lia. apply access_okb_of_le; [lia| exact Hb].
Qed.

Lemma import_iovecs_bytes_in : forall iovs (bufs : list (list byte)) mp a,
  bytes_in mp a (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs ->
  (1 <= length iovs <= 1024)%nat ->
  a + 16 * Z.of_nat (length iovs) <= TASK_SIZE ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT ->
  import_iovecs mp (wa a) (Z_to_bv 64 (Z.of_nat (length iovs))) = ImpOk iovs.
Proof.
  intros iovs bufs mp a H HF Hn Ha Hmax. pose proof H as (Ha0 & _ & _).
  assert (HF' : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63) iovs bufs).
  { clear -HF. induction HF as [|x y l l' (H1 & H2 & _) _ IH]; constructor; auto. }
  pose proof (copy_iovecs_aux_bytes_in iovs bufs mp a H HF') as Hcopy.
  unfold import_iovecs. unfold bv_eqb. rewrite !unsigned_lit by lia.
  destruct (Z.eqb_spec (Z.of_nat (length iovs)) 1) as [E1|N1].
  -
    replace (negb (access_okb (wa a) 16)) with false
      by (symmetry; rewrite (access_okb_of_le (wa a) 16); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    destruct iovs as [|[b l] [|? ?]]; try (cbn in E1; lia).
    inversion HF as [|iov bs iovs' bufs' (Hl & Hlen & Hb) HF2 E2 E3]; subst.
    cbn [copy_iovecs_aux length] in Hcopy.
    destruct (read_iovec_entry mp (wa a)) as [b' l'| |] eqn:Er; try discriminate.
    cbn in Hcopy. injection Hcopy as <- <-.
    cbn [fst snd] in Hl, Hb |- *. subst. rewrite unsigned_lit by lia.
    inversion HF2; subst. cbn [concat] in Hmax. rewrite app_nil_r in Hmax.
    rewrite Z.min_l by lia.
    match goal with |- context [access_okb ?bb _] =>
      rewrite (access_okb_of_le bb (Z.of_nat (length bs))); [reflexivity|lia|exact Hb]
    end.
  - replace (Z.of_nat (length iovs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (IOV_MAX <? Z.of_nat (length iovs)) with false by (symmetry; apply Z.ltb_ge; unfold IOV_MAX; lia).
    replace (negb (access_okb (wa a) (16 * Z.of_nat (length iovs)))) with false
      by (symmetry; rewrite (access_okb_of_le (wa a)); [reflexivity|lia|]; rewrite wa_unsigned by (unfold TASK_SIZE in *; lia); lia).
    rewrite word_to_nat_of_nat by lia. rewrite Hcopy. rewrite (iovs_access_okb_of iovs bufs HF). reflexivity.
Qed.

Definition iov_ok (mp : word -> option byte) (iov : word * word) (bs : list byte) : Prop :=
  snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^64 /\ bytes_in mp (bv_unsigned (fst iov)) bs.

Lemma gather_iovecs_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> gather_iovecs mp iovs = Some (concat bufs).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [gather_iovecs fst snd] in *. subst l.
  rewrite <- (wa_unsigned_id b). rewrite (read_bytes_map_bytes_in _ _ _ Hb Hlen). rewrite IH. reflexivity.
Qed.

Lemma iovs_total_ok : forall mp iovs bufs,
  Forall2 (iov_ok mp) iovs bufs -> iovs_total iovs = Z.of_nat (length (concat bufs)).
Proof.
  intros mp iovs bufs H. induction H as [|[b l] bs iovs bufs (Hl & Hlen & Hb) _ IH]; [reflexivity|].
  cbn [iovs_total fst snd concat] in *. subst l. rewrite length_app, IH.
  rewrite unsigned_lit by lia. lia.
Qed.

Lemma read_bytes_aux_wr_at : forall segs m a n k,
  wr_at segs m a n -> Z.of_nat k <= n ->
  exists w, read_bytes_aux (wview segs m) (wa a) k = Some w.
Proof.
  intros segs m a n k W Hk. destruct W as (Ha & Hn & H). revert a n Ha Hn H Hk.
  induction k as [|k IH]; intros a n Ha Hn H Hk; cbn [read_bytes_aux]; [eexists; reflexivity|].
  destruct (wview segs m (wa a)) eqn:E.
  2:{ exfalso. apply (H 0); [lia|]. rewrite Z.add_0_r. exact E. }
  rewrite wa_succ.
  destruct (IH (a + 1) (n - 1)) as [w Hw]; try lia.
  { intros i Hi. replace (a + 1 + i) with (a + (1 + i)) by lia. apply H. lia. }
  rewrite Hw. eexists; reflexivity.
Qed.

Inductive node : Type :=
| NWritev (fd : Z) (bufs : list (list byte))
| NOpen (path : list byte)
| NRead (fd : Z) (buf : Z) (count : Z)
| NClose (fd : Z)
| NIoctl (fd : Z) (req : Z)
| NSetTid
| NExit (code : Z)
| NBrk (req : Z)
| NMmap (addr len prot flags : Z)
| NMunmap (addr len : Z)
| NMprotect (addr len prot : Z)
(*           (          , lps #2049): the round-trip donor's eight nodes below, in the donor's order, before
   NFstat and NGetcwd; [nsafe] is False for all eight (the round trip never issues them). *)
(* gzio (port-small,           ): the file syscalls of gzio_fuzzer's harness and gz layer.
   [NOpenF path fl]: openat(AT_FDCWD, path, fl, mode) at one of the write-create words ([wcreate_word]);
   [NWriteF fd bs]: write(fd, buf, |bs|) to a file fd, from the bytes [bs] at any buffer; [NLseek fd off whence]; [NFcntl fd]:
   fcntl(fd, F_SETFD, arg); [NUnlinkat path rmdir]: unlinkat(AT_FDCWD, path, 0 or AT_REMOVEDIR); [NCloseNeg]:
   close(-1), the harness's close of a failed mkstemp (the kernel sees fd 0xffffffff). *)
| NOpenF (path : list byte) (fl : Z)
| NWriteF (fd : Z) (bs : list byte)
| NLseek (fd off whence : Z)
| NFcntl (fd : Z)
| NUnlinkat (path : list byte) (rmdir : bool)
| NCloseNeg
(*         (          ,           option (i)): [NWriteR fd n]: write(fd, buf, n) that lps refuses from the fd entry
   and the count alone, before it reads a byte (EBADF; an append fd's EINVAL position or EFBIG cap): no bytes, so
   no buffer contents and no mapping are needed (gzclose_w's retry on a stale buffer,     's write_spec_r).  Last
   in the type, so proofs with one bullet per constructor gain one bullet at the end. *)
| NWriteR (fd n : Z)
(*                (          , road (A) A1,                      M1): [NMadvise addr len advice]: madvise(addr, len,
   advice), NMunmap's style; ASan's quarantine drain flushes a secondary chunk's shadow with it (MADV_DONTNEED)
   before the unmap.                    's                (         's LN1).  Last in the type, as NWriteR was. *)
| NMadvise (addr len advice : Z)
| NFstat (fd : Z) (statbuf : Z)
| NGetcwd (buf : Z) (size : Z)
(*           h6a (          ,                  (c)): [NOpenR path]: the DRIVER main's openat(AT_FDCWD,
   path, O_RDONLY) (0x8000 at the ecall), a walk that follows a final link.  NOpen above is the v5 harness's
   no-follow stream open (open_v5_flags; a final link answers -ELOOP) and carries no flag word, so it cannot
   state this walk.  The at_node / nstep / nsafe texts and the facts are the minigzip hub's NOpen ones
   (           edition p5h1, Lib/Nodes.v         ), renamed.  Last in the type. *)
| NOpenR (path : list byte)
(*                   (nw1): the dsl lineage's NWrite (write(2) of a byte list on fd 1 / 2), last in the type. *)
| NWrite (fd : Z) (bs : list byte).

Definition pure_input (no : Z) (args : list word) : SyscallInput :=
  mkInput (Z_to_bv 64 no) args (fun _ => None) (fun _ => None).

Definition node_input (n : node) : option SyscallInput :=
  match n with
  | NBrk req => Some (pure_input 214 [Z_to_bv 64 req])
  | NMmap addr len prot flags =>
      Some (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags; Z_to_bv 64 (-1); Z_to_bv 64 0])
  | NMunmap addr len => Some (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len])
  | NMprotect addr len prot => Some (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot])
  | NMadvise addr len advice => Some (pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 advice])
  | _ => None
  end.

(*        (nw1): the dsl lineage's write bounds, used by NWrite's at_node. *)
Definition max_write : Z := 67108864.
Definition max_read : Z := 16777216.

Section AtNode.
Variable segs : list Segment.

Definition at_node (n : node) (ms : machine_state) : Prop :=
  match n with
  | NWritev fd bufs =>
      ms_svc_pending ms = Some (Z_to_bv 64 66) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) /\
      (1 <= length bufs <= 1024)%nat /\
      Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 /\
      exists iovs : list (word * word),
        bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) /\
        Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                               bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                               bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs
  | NOpen path =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      open_v5_flags (areg ms 12) /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      (* lps : read_cstr_aux tests access_okb at every byte, so the NUL lies below
         TASK_SIZE (APPENDED; the simdjson donor Lib/Nodes.v l.489-490) *)
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NRead fd buf count =>
      ms_svc_pending ms = Some (Z_to_bv 64 63) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 buf /\
      areg ms 12 = Z_to_bv 64 count /\
      0 < count <= 0x7ffff000 /\
      buf + count <= 0x800000000000 /\
      wr_at segs (ms_mem ms) buf count
  | NClose fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd
  | NIoctl fd req =>
      ms_svc_pending ms = Some (Z_to_bv 64 29) /\
      0 <= fd <= 2 /\ req = 21523 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 req
  | NSetTid =>
      ms_svc_pending ms = Some (Z_to_bv 64 96)
  | NExit code =>
      (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94)) /\
      areg ms 10 = Z_to_bv 64 code
  | NBrk req =>
      ms_svc_pending ms = Some (Z_to_bv 64 214) /\
      areg ms 10 = Z_to_bv 64 req
  | NMmap addr len prot flags =>
      ms_svc_pending ms = Some (Z_to_bv 64 222) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\
      areg ms 12 = Z_to_bv 64 prot /\ areg ms 13 = Z_to_bv 64 flags /\
      areg ms 14 = Z_to_bv 64 (-1) /\ areg ms 15 = Z_to_bv 64 0
  | NMunmap addr len =>
      ms_svc_pending ms = Some (Z_to_bv 64 215) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len
  | NMprotect addr len prot =>
      ms_svc_pending ms = Some (Z_to_bv 64 226) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\ areg ms 12 = Z_to_bv 64 prot
  | NOpenF path fl =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      areg ms 12 = Z_to_bv 64 fl /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])
  | NWriteF fd bs =>
      ms_svc_pending ms = Some (Z_to_bv 64 64) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs)) /\
      (1 <= length bs)%nat /\ Z.of_nat (length bs) <= MAX_RW_COUNT /\
      ms_rom ms = seg_rom segs /\
      exists buf, areg ms 11 = Z_to_bv 64 buf /\
        0 <= buf /\ buf + Z.of_nat (length bs) <= 0x800000000000 /\
        bytes_at segs (ms_mem ms) buf bs
  | NLseek fd off whence =>
      ms_svc_pending ms = Some (Z_to_bv 64 62) /\
      3 <= fd < 2^32 /\ 0 <= whence <= 2 /\
      areg ms 10 = Z_to_bv 64 fd /\ areg ms 11 = Z_to_bv 64 off /\ areg ms 12 = Z_to_bv 64 whence
  | NFcntl fd =>
      ms_svc_pending ms = Some (Z_to_bv 64 25) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\ areg ms 11 = F_SETFD
  | NUnlinkat path rmdir =>
      ms_svc_pending ms = Some (Z_to_bv 64 35) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      areg ms 12 = Z_to_bv 64 (if rmdir then AT_REMOVEDIR else 0) /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])
  | NCloseNeg =>
      ms_svc_pending ms = Some (Z_to_bv 64 57) /\
      areg ms 10 = Z_to_bv 64 (-1)
  | NWriteR fd n =>
      ms_svc_pending ms = Some (Z_to_bv 64 64) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 n /\
      1 <= n <= MAX_RW_COUNT /\
      exists buf, areg ms 11 = Z_to_bv 64 buf /\ 0 <= buf /\ buf + n <= 0x800000000000
  | NMadvise addr len advice =>
      ms_svc_pending ms = Some (Z_to_bv 64 233) /\
      areg ms 10 = Z_to_bv 64 addr /\ areg ms 11 = Z_to_bv 64 len /\ areg ms 12 = Z_to_bv 64 advice
  | NFstat fd statbuf =>
      ms_svc_pending ms = Some (Z_to_bv 64 80) /\
      3 <= fd < 2^32 /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 11 = Z_to_bv 64 statbuf /\
      statbuf + STAT_SIZE <= 0x800000000000 /\
      wr_at segs (ms_mem ms) statbuf STAT_SIZE
  | NGetcwd buf size =>
      ms_svc_pending ms = Some (Z_to_bv 64 17) /\
      areg ms 10 = Z_to_bv 64 buf /\
      areg ms 11 = Z_to_bv 64 size /\
      0 < size <= 4096 /\
      buf + size <= 0x800000000000 /\
      wr_at segs (ms_mem ms) buf size
  | NOpenR path =>
      ms_svc_pending ms = Some (Z_to_bv 64 56) /\
      areg ms 10 = Z_to_bv 64 (-100) /\
      Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\
      ~ In (Z_to_bv 8 0) path /\
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) /\
      bv_unsigned (areg ms 11) + Z.of_nat (length path) < 0x800000000000
  | NWrite fd bs =>
      ms_svc_pending ms = Some (Z_to_bv 64 64) /\
      (fd = 1 \/ fd = 2) /\
      areg ms 10 = Z_to_bv 64 fd /\
      areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs)) /\
      1 <= Z.of_nat (length bs) <= max_write /\
      bv_unsigned (areg ms 11) + Z.of_nat (length bs) <= TASK_SIZE /\   (* [comment removed for export] *)
      ms_rom ms = seg_rom segs /\
      bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) bs
  end.

End AtNode.

Ltac at_node_red :=
  cbn [at_node]; unfold areg; cbn [ms_regs ms_svc_pending ms_rom ms_mem MSsvc MS];
  repeat match goal with
  | |- context [reg_get ?R ?r] =>
      let p := eval vm_compute in (bv_key r) in
      let R' := eval hnf in R in
      change (reg_get R r) with (match tget p R' with Some v => v | None => w0 end);
      cbv beta iota delta [tget]
  end.

Ltac split_spine :=
  lazymatch goal with
  | |- _ /\ _ => split; [|split_spine]
  | |- _ => idtac
  end.

Definition eff0 (r : word) : resp := mkEffect r [] [].
Definition efferr (e : Z) : resp := eff0 (errno_ret e).

Definition strip (eff : resp) : resp :=
  mkEffectU (eff_ret eff) (eff_writes eff) (eff_zeros eff) (eff_unmaps eff) (eff_copies eff) [].

Lemma nret_strip : forall ms eff, nret ms (strip eff) = nret ms eff.
Proof. reflexivity. Qed.

Lemma strip_mkEffect : forall r ws zs, strip (mkEffect r ws zs) = mkEffect r ws zs.
Proof. reflexivity. Qed.

Lemma strip_with_copyins : forall R eff, strip (with_copyins R eff) = strip eff.
Proof. reflexivity. Qed.

Lemma strip_strip : forall eff, strip (strip eff) = strip eff.
Proof. reflexivity. Qed.

(** fstat answers through [check_fstat], whose input dependence is whether the destination bytes are
    writable ([check_fstat_wmem]); the node relation reads it at an input whose every byte is writable. *)
Definition fstat_in0 : SyscallInput :=
  mkInput (Z_to_bv 64 80) [] (fun _ => None) (fun _ => Some (Z_to_bv 8 0)).

(** getcwd: the injected -ENOMEM, or the deterministic answer for the working directory. *)
Definition getcwd_rel (buf size : Z) (mo : Model) (eff : resp) : Prop :=
  eff = efferr ENOMEM \/
  (if Nat.ltb path_max (getcwd_len (m_cwd mo)) then eff = efferr ENAMETOOLONG
   else if (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z then eff = efferr ERANGE
   else eff = mkEffect (Z_to_bv 64 (Z.of_nat (getcwd_len (m_cwd mo))))
                       (delivered_writes (Z_to_bv 64 buf) (getcwd_bytes (m_cwd mo))) []).

(** fstat is modeled on an open descriptor of an opened kind whose stat pin is usable. *)
Definition fstat_safe (mo : Model) (fd : word) : Prop :=
  exists e id ok, fd_lookup (m_fds mo) fd = Some e /\ open_pin mo fd e = Some (id, ok) /\ usable_stat_pin mo id ok.

Definition open_result (mo : Model) (ent : FdEntry) (eff : resp) (mo' : Model) : Prop :=
  (exists e, In e openat_errnos /\ eff = efferr e /\ mo' = mo)
  \/ (let fd := alloc_fd (m_fds mo) in
      fd_lookup (m_fds mo) fd = None /\ eff = eff0 fd /\
      mo' = with_fds (fd_insert (m_fds mo) fd ent) mo).

(*            gzio's write / lseek relations of the nodes below,         's #2049 text (                   ). *)
(** R1 (       's vendored lps): the bytes an append of [bs] delivers on a file of [data] bytes, below the
    size cap: all of them, or the prefix that ends at the cap ([ReadWrite.append_count] at the count |bs|). *)
(* route (i) L1: model c0dd863a has no append size cap, so an append delivers ALL of [bs]; the name stays so the
   statements that use it keep their text. *)
Definition append_cut (data bs : list byte) : list byte := bs.

Lemma append_cut_fits : forall data bs,
  (Z.of_nat (length data) + Z.of_nat (length bs) <= append_max_bytes)%Z -> append_cut data bs = bs.
Proof. intros data bs H. reflexivity. Qed.

Lemma append_cut_nonempty : forall data bs,
  length bs <> 0%nat -> length (append_cut data bs) <> 0%nat.
Proof. intros data bs Hne. exact Hne. Qed.

(** gzio: write(fd, buf, |bs|) ([RelSpecF.write_filew_outcome], [RelSpecF.write_filea_outcome]); a closed,
    read-only or directory fd is -EBADF.  R1 (       's vendored lps): an append on a file at lps's size cap
    is -EFBIG, and one that straddles it delivers the prefix that ends there ([RelSpecF.append_cut]); the node
    takes 1 <= |bs| ([at_node]). *)
Definition write_res (fd : Z) (bs : list byte) (mo : Model) (eff : resp) (mo' : Model) : Prop :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (m_fds mo) k with
  | None | Some (FdFile _ _) | Some (FdDir _) => eff = efferr EBADF /\ mo' = mo
  | Some (FdFileW p off) =>
      (* #2049: the inode's bytes, and the FdFileW arm's position test *)
      let data := fs_ino_data (m_fs mo) p in
          if rw_pos_einvalb off (Z.of_nat (length bs)) then eff = efferr EINVAL /\ mo' = mo
          else
          eff = eff0 (len_word bs) /\
          mo' = with_fds (fd_insert (m_fds mo) k (FdFileW p (off + len_word bs)))
                         (with_fs (fs_set_ino_data (m_fs mo) p (file_write data off bs)) mo)
  | Some (FdFileA p off) =>
      let data := fs_ino_data (m_fs mo) p in
          (* #2049: [nsafe] keeps an append below the size cap, so no -EFBIG and no cut here *)
          if rw_pos_einvalb off (Z.of_nat (length bs)) then eff = efferr EINVAL /\ mo' = mo
          else eff = eff0 (len_word (append_cut data bs)) /\
               mo' = with_fds (fd_insert (m_fds mo) k (FdFileA p (append_new_pos data (append_cut data bs) off)))
                              (with_fs (fs_set_ino_data (m_fs mo) p
                                          (file_write data (len_word data) (append_cut data bs))) mo)
  | Some _ => False
  end.

(**         (NWriteR): the errno lps answers an [n]-byte write on [fd] with, when it refuses it from the fd entry
    and the count alone ([write_res]'s refused arms, before any byte is read); [None] when lps would write. *)
Definition wref_errno (fd n : Z) (mo : Model) : option Z :=
  match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
  | None | Some (FdFile _ _) | Some (FdDir _) => Some EBADF
  | Some (FdFileA p off) =>
      (* #2049: the position test; an append at the size cap ([append_efbigb]) is not a node of this hub *)
      if rw_pos_einvalb off n then Some EINVAL
      else None
  | Some _ => None
  end.

(** gzio: lseek on a file fd ([RelSpecF.lseek_file_outcome]); a closed fd is -EBADF. *)
Definition lseek_res (fd off whence : Z) (mo : Model) (eff : resp) (mo' : Model) : Prop :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (m_fds mo) k with
  | None => eff = efferr EBADF /\ mo' = mo
  | Some e =>
      match fe_file e with
      | Some (p, cur) =>
          let data := fs_ino_data (m_fs mo) p in
              match lseek_base (Z_to_bv 64 whence) cur (len_word data) with
              | Some base =>
                  match lseek_dest base (Z_to_bv 64 off) with
                  | None => eff = efferr EINVAL /\ mo' = mo
                  | Some r => eff = eff0 r /\ mo' = with_fds (fd_insert (m_fds mo) k (fe_at e r)) mo
                  end
              | None => False
              end
      | None => False
      end
  end.

Definition nstep (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NWritev fd bufs =>
      mo' = mo /\
      let bs := concat bufs in
      (bs = [] /\ eff = eff0 (Z_to_bv 64 0) /\ evs = [])
      \/ (exists k, (1 <= k <= length bs)%nat /\
                    eff = eff0 (Z_to_bv 64 (Z.of_nat k)) /\
                    evs = map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))
  | NOpen path =>
      evs = [] /\ open_rel path mo eff mo'
  | NRead fd buf count =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some (FdDir _) => eff = efferr EISDIR /\ mo' = mo
      | Some (FdFile p off) =>
          if rw_pos_einvalb off count then eff = efferr EINVAL /\ mo' = mo
          else
              let bs := file_read (fs_ino_data (m_fs mo) p) off (Z_to_bv 64 count) in
              eff = mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [] /\
              mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo
      | Some _ => False
      end
  | NClose fd =>
      evs = [] /\ 3 <= fd < 2^32 /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo
      end
  | NIoctl fd req => evs = [] /\ eff = efferr ENOTTY /\ mo' = mo
  | NSetTid =>
      evs = [] /\ exists t, eff = eff0 t /\
      match m_tid mo with
      | Some t0 => t = t0 /\ mo' = mo
      | None => 0 < bv_unsigned t < PID_MAX_ENVELOPE /\ mo' = with_tid t mo
      end
  | NFstat fd statbuf =>
      exists e, strip e = eff /\ check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 statbuf) e mo = CheckOk mo' evs
  | NGetcwd buf size => evs = [] /\ mo' = mo /\ getcwd_rel buf size mo eff
  | NOpenR path => evs = [] /\ orel0x path mo eff mo'
  | NExit _ => False
  | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ =>
      evs = [] /\
      match node_input n with
      | Some i => syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff
      | None => False
      end
  | NOpenF path fl => wcreate_res (Z.ldiff fl open_ignored_flags) path mo (Ok eff mo' evs)
  | NWriteF fd bs => evs = [] /\ write_res fd bs mo eff mo'
  | NLseek fd off whence => evs = [] /\ lseek_res fd off whence mo eff mo'
  | NFcntl fd =>
      evs = [] /\ mo' = mo /\
      eff = match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
            | None => efferr EBADF
            | Some _ => eff0 (Z_to_bv 64 0)
            end
  | NUnlinkat path rmdir => unlink_res rmdir path mo (Ok eff mo' evs)
  | NCloseNeg =>
      evs = [] /\
      match fd_lookup (m_fds mo) (Z_to_bv 64 (2^32 - 1)) with
      | None => eff = efferr EBADF /\ mo' = mo
      | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 (2^32 - 1))) mo
      end
  | NWriteR fd n => evs = [] /\ mo' = mo /\ exists e, wref_errno fd n mo = Some e /\ eff = efferr e
  | NWrite fd bs =>
      exists k, 1 <= k <= Z.of_nat (length bs) /\
      eff = eff0 (Z_to_bv 64 k) /\ mo' = mo /\
      evs = map (WriteEv (Z_to_bv 64 fd)) (firstn (Z.to_nat k) bs)
  end.

Definition nexit (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  match n with
  | NExit c => code = bv_and (Z_to_bv 64 c) (Z_to_bv 64 255) /\ mo' = with_halted code mo
  | _ => False
  end.

Definition minv (mo : Model) : Prop :=
  fd_lookup (m_fds mo) (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) /\
  fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) /\
  (forall k c, fd_lookup (m_fds mo) k = Some (FdChannel c) -> bv_unsigned k < 3) /\
  fs_lookup (m_fs mo) (m_cwd mo) = Some EDir /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileW p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileA p off)) /\
  (forall k p off, fd_lookup (m_fds mo) k <> Some (FdFileRW p off)) /\
  (forall t, m_tid mo = Some t -> 0 < bv_unsigned t < PID_MAX_ENVELOPE) /\
  (forall k s, fd_lookup (m_fds mo) k <> Some (FdSocket s)) /\
  (forall k i w, fd_lookup (m_fds mo) k <> Some (FdPipe i w)) /\
  (forall k rd wr, fd_lookup (m_fds mo) k = Some (FdDevNull rd wr) -> wr = false) /\
  (forall k rd wr, fd_lookup (m_fds mo) k = Some (FdUrandom rd wr) -> wr = false) /\
  m_vm_lazy mo = [] /\
  m_vm_materialized mo = [] /\
  (* LPS adds four fd kinds (State.v l.3268-3271), excluded like the others,
     and the launch fact m_channel_reader that writev reads (pinned true by Run.valid_input, l.4606; no node step
     writes it), carried as the simdjson donor carries it ( Lib/Nodes.v l.685). APPENDED, so every pattern
     that names a prefix of minv keeps its meaning. *)
  (forall k i s st, fd_lookup (m_fds mo) k <> Some (FdStream i s st)) /\
  (forall k c, fd_lookup (m_fds mo) k <> Some (FdEventfd c)) /\
  (forall k f, fd_lookup (m_fds mo) k <> Some (FdDgram f)) /\
  files_cappedb (m_fs mo) = true /\
  m_channel_reader mo = true.

(* the launch fact in_channel_reader inp = true is a premise now (Run.valid_input
   pins it at , Run.v l.4606), as in the simdjson donor ( Lib/Nodes.v l.718-721). *)
Lemma minv_init : forall reserved brk mbase sp lim inp,
  in_channel_reader inp = true -> valid_image inp ->
  minv (init_model reserved brk mbase sp lim inp).
Proof.
  intros reserved brk mbase sp lim inp Hrdr Hvi.
  destruct Hvi as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
  unfold minv. rewrite m_fds_init_model, m_fs_init_model, m_tid_init_model.
  replace (m_channel_reader (init_model reserved brk mbase sp lim inp)) with (in_channel_reader inp) by reflexivity.
  repeat split; try reflexivity; try (intros; discriminate); try exact Hrdr; try exact Hcap; try exact Hcwd.
  all: first
    [ intros k c H; cbn [fd_lookup] in H;
      destruct (bv_eqb (Z_to_bv 64 0) k) eqn:E0; [apply bv_eqb_eq in E0; subst k; vm_compute; reflexivity|];
      destruct (bv_eqb (Z_to_bv 64 1) k) eqn:E1; [apply bv_eqb_eq in E1; subst k; vm_compute; reflexivity|];
      destruct (bv_eqb (Z_to_bv 64 2) k) eqn:E2; [apply bv_eqb_eq in E2; subst k; vm_compute; reflexivity|];
      discriminate
    | intros k; intros * H; cbn [fd_lookup] in H;
      destruct (bv_eqb (Z_to_bv 64 0) k); [discriminate|];
      destruct (bv_eqb (Z_to_bv 64 1) k); [discriminate|];
      destruct (bv_eqb (Z_to_bv 64 2) k); discriminate ].
Qed.

Definition munmap_safe_b (addr len : word) (h : VmMaps) : bool :=
  if negb (Z.eqb (bv_unsigned addr mod page_size) 0) || w_is0 len then true
  else
    let nZ := page_round_up_Z (bv_unsigned len) in
    if (TASK_SIZE <? bv_unsigned addr + nZ) then true
    else
      let n := Z_to_bv 64 nZ in
      map_has (vm_maps h) addr n || munmap_free_ok h addr nZ.

Definition mprotect_safe_b (addr len prot : word) (h : VmMaps) : bool :=
  if mprotect_grows_conflict_b prot then true
  else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
  else if w_is0 len then true
  else if (two_pow_64 <=? bv_unsigned addr + page_round_up_Z (bv_unsigned len)) then true
  else if mprotect_modeled_b prot then
    let nZ := page_round_up_Z (bv_unsigned len) in
    let n := Z_to_bv 64 nZ in
    (map_contains (vm_noaccess h) addr n && map_contains (vm_maps h) addr n)
    || (map_contains (vm_maps h) addr n && region_free (vm_noaccess h) addr n)
  else false.

(* LPS answers EINVAL to a misaligned offset
   unconditionally (Checks/Sys/Mm/Mmap.v check_mmap l.92-93; mmap_pglen_ok_b is gone from lps), so that arm is [true].
   The decline premise of the modeled / noaccess arms is carried by [nsafe] (below), as in the simdjson donor
   (the proof repository , projects/simdjson/fuzz_parser/proofs/lib/Lib/Nodes.v l.798-822). *)
Definition mmap_safe_b (addr len prot flags fd off : word) (h : VmMaps) : bool :=
  negb (mmap_noreserve_b flags) &&
  (if negb (mmap_off_aligned_b off) then true
   else if negb (mmap_anon_b flags) then false
   else if w_is0 len then mmap_plain_anon_b flags
   else if mmap_modeled_b prot flags off then true
   else if mmap_noaccess_b prot flags off then true
   else if mmap_fixed_noaccess_b prot flags off then
     let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if (two_pow_64 <=? bv_unsigned addr + nZ) then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top h) then false
     else if negb (Z.eqb (bv_unsigned addr mod page_size) 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else (region_free (vm_reserved h) addr n && map_contains (vm_maps h) addr n)
          || region_free (vm_reserved h ++ vm_maps h) addr n
          || region_free (vm_reserved h) addr n
   else false).

(* the donor's terminus lemma, verbatim (simdjson Lib/Nodes.v l.802-809):
   a NULL hint is never declined. *)
Lemma place_declined_b_null : forall kb h nZ,
  place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold place_declined_b. cbv zeta.
  assert (G0 : hint_address (Z_to_bv 64 0) = 0%Z).
  { unfold hint_address, page_round_down_Z. rewrite unsigned_lit by lia. reflexivity. }
  rewrite G0. reflexivity.
Qed.

(*           h6a: minigzip p5h1's [ores_safe] / [ores_safe_modeled] (Lib/Nodes.v 334be72a), as is *)
Definition ores_safe (r : Fs.Resolved) : Prop :=
  match r with
  | Fs.ROutside | Fs.RParent _ _ => False
  | Fs.RFound _ (Fs.EDev _) => False
  | _ => True
  end.

Lemma ores_safe_modeled : forall r, ores_safe r -> res_modeled r.
Proof. intros r H. destruct r as [k e| | | | | |]; [destruct e|..]; cbn in *; tauto. Qed.

Definition nsafe (n : node) (mo : Model) : Prop :=
  match n with
  | NOpen path =>
      path <> [] /\ (forall b, In b path -> bv_eqb b path_slash_byte = false) /\
      (length path < path_max)%nat /\ at_outside (m_cwd mo) path = false /\ lowest_fd_none (m_fds mo) = false
  | NRead fd _ _ =>
      match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
      | Some (FdDevNull _ _) | Some (FdUrandom _ _) => False
      | _ => True
      end
  | NFstat fd _ => fstat_safe mo (Z_to_bv 64 fd)
  | NGetcwd _ _ => True
  | NOpenR path =>
      (path = [] \/ (path_max <= length path)%nat) \/
      (path <> [] /\ (length path < path_max)%nat /\ proc_self_fd path = None /\
      res_modeled (ores_of 0 mo path) /\ lowest_fd_none (m_fds mo) = false)
  | NMmap addr len prot flags =>
      mmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                  (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (m_vmmaps mo) = true
      (* [check_mmap] answers
         unmodeled for a hint the model declines ([Mmap.place_declined_b]); ARM-SPECIFIC: the modeled and noaccess
         arms only, no MAP_FIXED arm. *)
      /\ (mmap_modeled_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true \/
          mmap_noaccess_b (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true ->
          place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
            (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false)
  | NMunmap addr len => munmap_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (m_vmmaps mo) = true
  | NMprotect addr len prot =>
      mprotect_safe_b (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (m_vmmaps mo) = true
      (* [check_mprotect]
         answers unmodeled for a range meeting the vDSO pair (Checks/Sys/Mm/Mprotect.v l.32-37);
         [mprotect_safe_b] sees only the VmMaps. APPENDED. *)
      /\ region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo)))
           (Z_to_bv 64 addr) (Z_to_bv 64 (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))) = true
  (*            the round trip never issues the gzio file nodes nor madvise; their facts are vacuous *)
  | NOpenF _ _ | NWriteF _ _ | NLseek _ _ _ | NFcntl _ | NUnlinkat _ _ | NCloseNeg | NWriteR _ _ | NMadvise _ _ _ => False
  | _ => True
  end.

Section Generic.
Variable segs : list Segment.

Lemma sstep_svc_inv : forall ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep segs (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
                  X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = None /\
                  materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\
                  evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_halted mo' = Some code /\
                  evs = evs0 ++ [ExitEv code (Fs.fs_observe (m_fs mo'))] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\ m_killed mo' = Some sig /\
                  evs = evs0 ++ [KillEv sig (Fs.fs_observe (m_fs mo'))] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto.
  - right; left. eexists _, _, _. eauto 6.
  - right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

Lemma killed_not_running : forall mo sig, m_killed mo = Some sig -> m_halted mo <> None.
Proof. intros mo sig Hk Hh. rewrite (m_killed_of_m_halted_none mo Hh) in Hk. discriminate. Qed.

Definition node_facts (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma minv_lazy : forall mo, minv mo -> m_vm_lazy mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))))))))). Qed.

Lemma minv_materialized : forall mo, minv mo -> m_vm_materialized mo = [].
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))))))))))). Qed.

(* the reader conjunct (the last of minv) *)
Lemma minv_reader : forall mo, minv mo -> m_channel_reader mo = true.
Proof. intros mo H. unfold minv in H. tauto. Qed.

Definition vm_backed_bytes (h : VmMaps) : Z := live_bytes (vm_backed_maps h).

Lemma node_kit : forall ms mo n,
  node_facts ms mo n -> m_halted mo = None ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo' /\ sstep segs (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _]. congruence.
    + exfalso. pose proof (Hc _ _ _ Hsp) as Hn. destruct (Hpres _ _ _ Hn) as [Hh'' _].
      exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp). rewrite nret_strip.
    eapply sstep_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + exists (strip eff), mo', evs. apply Hc. exact Hr.
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit : forall ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep segs (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (Fs.fs_observe (m_fs mo))])
  /\ sstep segs (mkCfg ms mo) [ExitEv code (Fs.fs_observe (m_fs mo))] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst. destruct (sstep_svc_inv _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code' & Hsp & Hh' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hh'. discriminate.
    + apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & ->). cbn in Hh'. inversion Hh'; subst.
      split; reflexivity.
    + exfalso. apply Hchar in Hsp. apply Ok_inj in Hsp as (_ & -> & _). cbn in Hk'. discriminate.
    + exfalso. apply Hchar in Hsp. discriminate Hsp.
  - change [ExitEv code (Fs.fs_observe (m_fs mo))] with ([] ++ [ExitEv code (Fs.fs_observe (m_fs (with_halted code mo)))]).
    eapply sstep_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

(* -------------------------------------------------------------------------
   The same kits over the filtered relation [Run.sstep_cfg] (forced-only port).  A syscall step of
   [sstep_cfg] is an [sstep] step whose outcome is not a spurious refusal; soundness is therefore only
   asked of non-spurious outcomes, and progress picks a non-spurious outcome by excluded middle
   ([FOCore.nonspurious_outcome_exists]).
   ------------------------------------------------------------------------- *)

Lemma in_sysno_si : forall ms x8, in_sysno (sys_input segs ms x8) = x8.
Proof. reflexivity. Qed.

Lemma sstep_cfg_svc_inv : forall cfg ms mo x8 evs X,
  ms_svc_pending ms = Some x8 -> sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  (exists eff mo' mo'', syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = Some mo'' /\
     X = SNext (mkCfg (nret ms eff) mo''))
  \/ (exists eff mo' evs0, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff /\ m_halted mo' = None /\
     materialize_model_accesses mo' (syscall_effect_accesses eff) = None /\ evs = [] /\ X = SError)
  \/ (exists eff mo' evs0 code, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_halted mo' = Some code /\ m_killed mo' = None /\
     evs = evs0 ++ [ExitEv code (Fs.fs_observe (m_fs mo'))] /\ X = SNext (mkCfg ms mo'))
  \/ (exists eff mo' evs0 sig, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs0) /\
     m_killed mo' = Some sig /\ evs = evs0 ++ [KillEv sig (Fs.fs_observe (m_fs mo'))] /\ X = SNext (mkCfg ms mo'))
  \/ (syscall_spec (sys_input segs ms x8) mo Unmodeled /\ evs = [] /\ X = SError).
Proof.
  intros cfg ms mo x8 evs X Hsvc Hst. inversion Hst; subst; try congruence;
    match goal with H : ms_svc_pending ms = Some ?x |- _ => rewrite Hsvc in H; inversion H; subst end.
  - left. eexists _, _, _. eauto 7.
  - right; left. eexists _, _, _. eauto 7.
  - right; right; left. eexists _, _, _, _. eauto 6.
  - right; right; right; left. eexists _, _, _, _. eauto.
  - right; right; right; right. auto.
Qed.

(** [node_facts] over the filtered relation at the zlib re-issue's configuration: soundness is asked of
    non-spurious outcomes only, completeness also returns that the outcome is not spurious, and every
    outcome keeps the process running (so an exit or kill arm cannot hide behind the filter). *)
Definition node_facts_fo (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff -> nstep n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Lemma node_kit_cfg : forall ms mo n,
  node_facts_fo ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_cfg_svc_inv _ _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hns & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hns & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & Hk' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. congruence.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp & Hns). rewrite nret_strip.
    eapply sstep_cfg_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hns | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

Lemma exit_kit_cfg : forall cfg ms mo x8 code,
  ms_svc_pending ms = Some x8 -> m_halted mo = None ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <->
     o = Ok (eff0 (Z_to_bv 64 0)) (with_halted code mo) []) ->
  (forall evs X, sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted code mo)) /\ evs = [ExitEv code (Fs.fs_observe (m_fs mo))])
  /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (Fs.fs_observe (m_fs mo))] (SNext (mkCfg ms (with_halted code mo))).
Proof.
  intros cfg ms mo x8 code Hsvc Hh Hchar. split.
  - intros evs X Hst.
    exact (proj1 (exit_kit ms mo x8 code Hsvc Hh Hchar) evs X (sstep_cfg_sub segs cfg _ _ _ Hst)).
  - change [ExitEv code (Fs.fs_observe (m_fs mo))] with ([] ++ [ExitEv code (Fs.fs_observe (m_fs (with_halted code mo)))]).
    eapply sstep_cfg_exit; [exact Hh|exact Hsvc| |reflexivity|reflexivity].
    apply Hchar. reflexivity.
Qed.

(** A node whose syscall the forced-only configuration does not filter keeps its unfiltered facts. *)
Lemma node_facts_fo_of_node_facts : forall ms mo n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_facts ms mo n -> node_facts_fo ms mo n.
Proof.
  intros ms mo n Hon (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc _. exact (Hsnd _ _ _ Hc).
  - intros rsp mo' evs HP. destruct (Hcpl _ _ _ HP) as (eff & Hst & Hc).
    exists eff. split; [exact Hst|]. split; [exact Hc|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - exact Hpres.
Qed.

End Generic.

(** The filter reads the input through its number, its first argument and the outcomes the spec
    admits: two inputs that agree on those (the machine's and the node's) filter alike. *)
Lemma spurious_iff_of_checks : forall cfg i1 i2 m eff,
  in_sysno i1 = in_sysno i2 -> in_arg i1 0 = in_arg i2 0 ->
  (forall e, check_syscall i1 e m = check_syscall i2 e m) ->
  spurious_refusal_cfg cfg i1 m eff <-> spurious_refusal_cfg cfg i2 m eff.
Proof.
  intros cfg i1 i2 m eff Hno Ha0 Hc.
  unfold spurious_refusal_cfg, injected_family_off, refusal_b. rewrite Hno, Ha0.
  split; intros (H1 & H2 & (eff' & m' & evs' & Hs & Hr)); (split; [exact H1|]); (split; [exact H2|]);
    exists eff', m', evs'; (split; [| exact Hr]); apply check_syscall_ok_iff;
    [rewrite <- Hc | rewrite Hc]; apply check_syscall_ok_iff; exact Hs.
Qed.

Lemma w_is0_lit : forall z, 0 <= z < 2^64 -> w_is0 (Z_to_bv 64 z) = (z =? 0).
Proof. intros z Hz. unfold w_is0, bv_eqb. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma close_ebadf_outcome : forall fd i m o,
  fd_lookup (m_fds m) fd = None ->
  close_spec fd i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd i m o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma set_tid_known_outcome : forall i m t0 o,
  m_tid m = Some t0 ->
  set_tid_address_spec i m o <-> o = Ok (mkEffect t0 [] []) m [].
Proof.
  intros i m t0 o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Htid. split; reflexivity.
Qed.

Lemma exit_outcome : forall code i m o,
  exit_spec code i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_halted (bv_and code (Z_to_bv 64 255)) m) [].
Proof.
  intros code i m o. unfold exit_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma syscall_spec_93 : forall i m o,
  bv_unsigned (in_sysno i) = 93%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_94 : forall i m o,
  bv_unsigned (in_sysno i) = 94%Z ->
  syscall_spec i m o <-> exit_spec (in_arg i 0) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma read_ebadf_outcome : forall fd buf count i m o,
  fd_lookup (m_fds m) fd = None ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o Hlk. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Section PerNode.
Variable segs : list Segment.

Lemma facts_det : forall ms mo n x8 E mo1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> o = Ok E mo1 evs1) ->
  (forall rsp mo' evs, nstep n mo rsp mo' evs <-> (rsp = strip E /\ mo' = mo1 /\ evs = evs1)) ->
  m_halted mo1 = None -> minv mo1 ->
  node_facts segs ms mo n.
Proof.
  intros ms mo n x8 E mo1 evs1 Hsvc Hchar Hn Hh1 Hm1. exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->). apply Hn. repeat split; reflexivity.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). auto.
Qed.

Lemma fd_lookup_filter : forall fds fd k, bv_eqb fd k = false ->
  fd_lookup (List.filter (fun p => negb (bv_eqb (fst p) fd)) fds) k = fd_lookup fds k.
Proof.
  induction fds as [|[k' e] fds IH]; intros fd k Hne; [reflexivity|].
  cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E; cbn [negb fd_lookup].
  - apply bv_eqb_eq in E; subst k'. rewrite Hne. apply IH. exact Hne.
  - rewrite IH by exact Hne. reflexivity.
Qed.

Lemma fd_lookup_insert : forall fds fd e k,
  fd_lookup (fd_insert fds fd e) k = if bv_eqb fd k then Some e else fd_lookup fds k.
Proof.
  intros. unfold fd_insert. cbn [fd_lookup]. destruct (bv_eqb fd k) eqn:E; [reflexivity|].
  apply fd_lookup_filter. exact E.
Qed.

Lemma fd_lookup_remove : forall fds fd k,
  fd_lookup (fd_remove fds fd) k = if bv_eqb fd k then None else fd_lookup fds k.
Proof.
  intros. unfold fd_remove. destruct (bv_eqb fd k) eqn:E.
  - apply bv_eqb_eq in E; subst k. induction fds as [|[k' e] fds IH]; [reflexivity|].
    cbn [List.filter fst]. destruct (bv_eqb k' fd) eqn:E'; cbn [negb fd_lookup]; [exact IH|].
    rewrite E'. exact IH.
  - apply fd_lookup_filter. exact E.
Qed.

Lemma minv_with_fds : forall mo fds',
  minv mo ->
  fd_lookup fds' (Z_to_bv 64 0) = Some (FdChannel (Z_to_bv 64 0)) ->
  fd_lookup fds' (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup fds' (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  (forall k e, fd_lookup fds' k = Some e ->
     fd_lookup (m_fds mo) k = Some e \/
     match e with FdDir _ => True | FdFile _ _ => True
                | FdDevNull _ wr => wr = false | FdUrandom _ wr => wr = false | _ => False end) ->
  minv (with_fds fds' mo).
Proof.
  intros mo fds' (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd)
    H0 H1 H2 Hnew.
  unfold minv.
  change (m_fds (with_fds fds' mo)) with fds'. change (m_fs (with_fds fds' mo)) with (m_fs mo).
  change (m_cwd (with_fds fds' mo)) with (m_cwd mo).
  change (m_tid (with_fds fds' mo)) with (m_tid mo). change (m_vm_lazy (with_fds fds' mo)) with (m_vm_lazy mo).
  change (m_vm_materialized (with_fds fds' mo)) with (m_vm_materialized mo).
  change (m_channel_reader (with_fds fds' mo)) with (m_channel_reader mo).
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|].
  split; [|split; [exact MF|split; [|split; [|split; [|split; [exact MT|split; [|split; [|split; [|split; [|split; [exact ML|split; [exact MM|split; [|split; [|split; [|split; [exact MAn|exact MRd]]]]]]]]]]]]]]]].
  all: intros k; intros * Hk; destruct (Hnew _ _ Hk) as [H|H];
    [ first [ exact (MC _ _ H) | exact (MW _ _ _ H) | exact (MA _ _ _ H) | exact (MR _ _ _ H) | exact (MS _ _ H)
            | exact (MP _ _ _ H) | exact (MN _ _ _ H) | exact (MU _ _ _ H) | exact (MSt _ _ _ _ H)
            | exact (MEv _ _ H) | exact (MDg _ _ H) ]
    | first [ exact H | destruct H ] ].
Qed.

Lemma minv_open_insert : forall mo ent,
  minv mo ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  match ent with FdDir _ => True | FdFile _ _ => True
               | FdDevNull _ wr => wr = false | FdUrandom _ wr => wr = false | _ => False end ->
  minv (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
Proof.
  intros mo ent Hminv Hfree Hent. pose proof Hminv as (M0 & M1 & M2 & _).
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (Hne : forall k e, fd_lookup (m_fds mo) k = Some e -> bv_eqb fd k = false).
  { intros k e Hk. destruct (bv_eqb fd k) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k e. rewrite fd_lookup_insert. destruct (bv_eqb fd k).
  - intros H. inversion H; subst. right. exact Hent.
  - intros H. left. exact H.
Qed.

(** A stat pin and a dropped descriptor pin change no conjunct of [minv]. *)
Lemma minv_statpin : forall id sp mo, minv mo -> minv (with_statpin id sp mo).
Proof. intros id sp mo H. exact H. Qed.

Lemma minv_unpin : forall n mo, minv mo -> minv (with_fd_unpinned n mo).
Proof. intros n mo H. exact H. Qed.

Lemma minv_cwd : forall mo, minv mo -> fs_lookup (m_fs mo) (m_cwd mo) = Some EDir.
Proof. intros mo H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))). Qed.

Lemma open_rel_minv : forall mo path rsp mo',
  minv mo -> m_halted mo = None -> open_rel path mo rsp mo' -> m_halted mo' = None /\ minv mo'.
Proof.
  intros mo path rsp mo' Hminv Hh [(e & _ & _ & ->) | Hr]; [auto|].
  unfold resolved_rel in Hr.
  destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    try contradiction; try (destruct Hr as [_ ->]; auto).
  all: destruct Hr as [(e & _ & _ & ->) | (Hf & _ & ->)]; [auto|]; cbn iota; split; [exact Hh|].
  - exact (minv_open_insert mo (FdFile ino (Z_to_bv 64 0)) Hminv Hf I).
  - exact (minv_open_insert mo (FdDir k) Hminv Hf I).
  - exact (minv_open_insert (with_fd_unpinned (alloc_fd (m_fds mo)) mo) (FdDevNull true false)
             (minv_unpin _ _ Hminv) Hf eq_refl).
  - exact (minv_open_insert (with_fd_unpinned (alloc_fd (m_fds mo)) mo) (FdUrandom true false)
             (minv_unpin _ _ Hminv) Hf eq_refl).
Qed.

(** fstat changes the model by at most one stat pin. *)
Lemma check_fstat_shape : forall i fd sb eff mo mo' evs,
  check_fstat i fd sb eff mo = CheckOk mo' evs -> mo' = mo \/ exists id sp, mo' = with_statpin id sp mo.
Proof.
  intros i fd sb eff mo mo' evs H. unfold check_fstat in H.
  destruct (fd_lookup (m_fds mo) fd) as [e|];
    [|apply check_ret_only_ok_iff in H as (_ & -> & _); left; reflexivity].
  destruct e; try discriminate H;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end;
  first [ discriminate H
        | apply check_ret_only_ok_iff in H as (_ & -> & _); left; reflexivity
        | apply check_fstat_deliver_gen_ok in H as (bs & _ & _ & _ & _ & _ & ->);
          unfold file_pin_after, pinned_after, dir_pin_after;
          repeat match goal with |- context [if ?b then _ else _] => destruct b end;
          first [left; reflexivity | right; eexists _, _; reflexivity] ].
Qed.

Lemma minv_update_file : forall mo k p off off',
  minv mo -> fd_lookup (m_fds mo) k = Some (FdFile p off) ->
  minv (with_fds (fd_insert (m_fds mo) k (FdFile p off')) mo).
Proof.
  intros mo k p off off' Hminv Hk. pose proof Hminv as (M0 & M1 & M2 & MC & MF & _).
  assert (Hne : forall k' c, fd_lookup (m_fds mo) k' = Some (FdChannel c) -> bv_eqb k k' = false).
  { intros k' c Hk'. destruct (bv_eqb k k') eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst k'. congruence. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_insert;
    rewrite ?(Hne _ _ M0), ?(Hne _ _ M1), ?(Hne _ _ M2); try assumption.
  intros k' e. rewrite fd_lookup_insert. destruct (bv_eqb k k').
  - intros H. inversion H; subst. right. exact I.
  - intros H. left. exact H.
Qed.

Lemma minv_remove : forall mo fd, minv mo -> 3 <= fd < 2^32 ->
  minv (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
Proof.
  intros mo fd Hminv Hfd. pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hne : forall z, 0 <= z < 3 -> bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z) = false).
  { intros z Hz. unfold bv_eqb. rewrite !unsigned_lit by lia. apply Z.eqb_neq. lia. }
  apply minv_with_fds; [exact Hminv| | | |]; rewrite ?fd_lookup_remove; rewrite ?Hne by lia; try assumption.
  intros k e. rewrite fd_lookup_remove. destruct (bv_eqb _ k); [discriminate|]. intros H. left. exact H.
Qed.

Lemma m_fds_with_tid : forall mo t, m_fds (with_tid t mo) = m_fds mo. Proof. reflexivity. Qed.
Lemma m_fs_with_tid : forall mo t, m_fs (with_tid t mo) = m_fs mo. Proof. reflexivity. Qed.
Lemma m_tid_with_tid : forall mo t, m_tid (with_tid t mo) = Some t. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_tid : forall mo t, m_vm_lazy (with_tid t mo) = m_vm_lazy mo. Proof. reflexivity. Qed.

Lemma m_vm_materialized_with_tid : forall mo t, m_vm_materialized (with_tid t mo) = m_vm_materialized mo. Proof. reflexivity. Qed.

Lemma minv_with_tid : forall mo t, minv mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> minv (with_tid t mo).
Proof.
  intros mo t (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd) Ht.
  unfold minv.
  rewrite m_fds_with_tid, m_fs_with_tid, m_tid_with_tid, m_vm_lazy_with_tid, m_vm_materialized_with_tid.
  change (m_channel_reader (with_tid t mo)) with (m_channel_reader mo).
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [|split; [exact MS| split; [exact MP| split; [exact MN| split; [exact MU| split; [exact ML| split; [exact MM|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]]]]]].
  intros t' Heq. inversion Heq; subst. lia.
Qed.

Lemma std_chan : forall mo fd, minv mo -> (fd = 1 \/ fd = 2) ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel (Z_to_bv 64 fd)) /\
  w_is0 (Z_to_bv 64 fd) = false.
Proof.
  intros mo fd (M0 & M1 & M2 & _) [-> | ->]; split; first [exact M1 | exact M2 | reflexivity].
Qed.

Lemma minv_fd_cases : forall mo k e,
  minv mo -> fd_lookup (m_fds mo) k = Some e ->
  (exists c, e = FdChannel c /\ bv_unsigned k < 3) \/ (exists p, e = FdDir p) \/
  (exists p off, e = FdFile p off) \/ (exists rd, e = FdDevNull rd false) \/ (exists rd, e = FdUrandom rd false).
Proof.
  intros mo k e (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & _) Hk.
  destruct e as [c|p off|p off|p off|p off|p|s|i w|rd wr|rd wr|si sside sst|ectx|fam].
  - left. exists c. split; [reflexivity| exact (MC _ _ Hk)].
  - right; right; left. exists p, off. reflexivity.
  - exfalso. exact (MW _ _ _ Hk).
  - exfalso. exact (MA _ _ _ Hk).
  - exfalso. exact (MR _ _ _ Hk).
  - right; left. exists p. reflexivity.
  - exfalso. exact (MS _ _ Hk).
  - exfalso. exact (MP _ _ _ Hk).
  - right; right; right; left. exists rd. rewrite (MN _ _ _ Hk). reflexivity.
  - right; right; right; right. exists rd. rewrite (MU _ _ _ Hk). reflexivity.
  - exfalso. exact (MSt _ _ _ _ Hk).
  - exfalso. exact (MEv _ _ Hk).
  - exfalso. exact (MDg _ _ Hk).
Qed.

Lemma close_facts : forall ms mo fd,
  at_node segs (NClose fd) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NClose fd).
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0) Hminv Hh.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) mo o <->
                         close_spec (Z_to_bv 64 fd) (sys_input segs ms (Z_to_bv 64 57)) mo o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []);
      [exact Hsvc | | | exact Hh | apply minv_remove; [exact Hminv| exact Hfd]].
    + intros o. rewrite Hd. apply (close_outcome _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_det ms mo _ (Z_to_bv 64 57) (mkEffect (errno_ret EBADF) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite Hd. apply (close_ebadf_outcome _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma ioctl_facts : forall ms mo fd req,
  at_node segs (NIoctl fd req) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NIoctl fd req).
Proof.
  intros ms mo fd req (Hsvc & Hfd & Hreq & Ha0 & Ha1) Hminv Hh. subst req.
  pose proof Hminv as (M0 & M1 & M2 & _).
  assert (Hl : exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)).
  { assert (fd = 0 \/ fd = 1 \/ fd = 2) as [-> | [-> | ->]] by lia; eexists; eassumption. }
  destruct Hl as [e Hlk].
  apply (facts_det ms mo _ (Z_to_bv 64 29) (mkEffect (errno_ret ENOTTY) [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
  - intros o. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hlk); [intros ? ?; discriminate|]. vm_compute. reflexivity.
  - intros rsp mo' evs. cbn [nstep]. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma set_tid_facts : forall ms mo,
  at_node segs NSetTid ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo NSetTid.
Proof.
  intros ms mo Hsvc Hminv Hh.
  destruct (m_tid mo) as [t0|] eqn:Htid.
  - apply (facts_det ms mo _ (Z_to_bv 64 96) (mkEffect t0 [] []) mo []); [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. rewrite syscall_spec_96 by reflexivity. apply (set_tid_known_outcome _ _ _ _ Htid).
    + intros rsp mo' evs. cbn [nstep]. rewrite Htid. unfold eff0. rewrite strip_mkEffect. split.
      * intros (-> & t & -> & -> & ->). repeat split; reflexivity.
      * intros (-> & -> & ->). split; [reflexivity|]. exists t0. repeat split; reflexivity.
  - exists (Z_to_bv 64 96). split; [exact Hsvc|].
    assert (Hchar : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 96)) mo o <->
              exists t, (0 < bv_unsigned t < PID_MAX_ENVELOPE) /\ o = Ok (mkEffect t [] []) (with_tid t mo) []).
    { intros o. rewrite syscall_spec_96 by reflexivity. apply (set_tid_fresh_outcome _ _ _ Htid). }
    split; [|split; [|split]].
    + intros eff mo' evs Hsp. apply Hchar in Hsp as (t & Ht & Hsp). apply Ok_inj in Hsp as (-> & -> & ->).
      cbn [nstep]. rewrite Htid. split; [reflexivity|]. exists t. rewrite strip_mkEffect. unfold eff0. auto.
    + intros rsp mo' evs Hn. cbn [nstep] in Hn. rewrite Htid in Hn. destruct Hn as (-> & t & -> & Ht & ->).
      exists (mkEffect t [] []). split; [reflexivity|]. apply Hchar. exists t. auto.
    + intros Hsp. apply Hchar in Hsp as (t & _ & Hsp). discriminate Hsp.
    + intros rsp mo' evs Hn. cbn [nstep] in Hn. rewrite Htid in Hn. destruct Hn as (-> & t & -> & Ht & ->).
      split; [exact Hh|]. apply minv_with_tid; assumption.
Qed.

Lemma exit_char : forall ms mo c x8,
  at_node segs (NExit c) ms -> ms_svc_pending ms = Some x8 ->
  forall o, syscall_spec (sys_input segs ms x8) mo o <->
    o = Ok (eff0 (Z_to_bv 64 0)) (with_halted (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) mo) [].
Proof.
  intros ms mo c x8 [Hsvc Ha0] Hx8 o.
  destruct Hsvc as [Hsvc|Hsvc]; rewrite Hsvc in Hx8; inversion Hx8; subst.
  - rewrite syscall_spec_93 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
  - rewrite syscall_spec_94 by reflexivity. rewrite in_a0_si, Ha0. apply exit_outcome.
Qed.

End PerNode.

Section PerNode2.
Variable segs : list Segment.

Lemma AT_FDCWD32_eq : fd32 (Z_to_bv 64 (-100)) = AT_FDCWD32.
Proof. reflexivity. Qed.

(** openat on #2049: the read-only, no-follow open of a one-component name, resolved from the working
    directory ([RelSpec.open_rel]). *)
Lemma open_facts : forall ms mo path,
  at_node segs (NOpen path) ms -> minv mo -> m_halted mo = None -> nsafe (NOpen path) mo ->
  node_facts segs ms mo (NOpen path).
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo) Hminv Hh (Hne & Hsl & Hlen & Hout & Hfree).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
  { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
  pose proof (minv_cwd mo Hminv) as Hcwd.
  pose proof (no_slash_procfd path Hne Hsl) as Hpfd.
  assert (Hmodl : res_modeled (open_res_of mo path)).
  { unfold open_res_of, open_md. pose proof (one_component_local (m_fs mo) (m_cwd mo) path Hne Hsl Hout Hcwd) as L.
    destruct (Fs.wr_res _) as [k e| | | | | |]; cbn in L |- *; tauto. }
  exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs H. apply Hsp in H.
    destruct (openat_v5_sound _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree _ _ _ H) as [-> Hr].
    cbn [nstep]. split; [reflexivity|exact Hr].
  - intros rsp mo' evs (-> & Hr).
    destruct (openat_v5_complete _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree _ _ Hmodl Hr) as (eff & <- & H).
    exists eff. split; [reflexivity|]. apply Hsp. exact H.
  - intros H. apply Hsp in H. exact (openat_v5_modeled _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree Hmodl H).
  - intros rsp mo' evs (_ & Hr). exact (open_rel_minv mo path rsp mo' Hminv Hh Hr).
Qed.

(*           h6a: minigzip p5h1's orel0_minv and open_facts (Lib/Nodes.v 334be72a), the node renamed *)
Lemma orel0_minv : forall p mo rsp mo',
  minv mo -> m_halted mo = None -> res_modeled (ores_of 0 mo p) -> orel 0 p mo rsp mo' ->
  m_halted mo' = None /\ minv mo'.
Proof.
  intros p mo rsp mo' Hminv Hh Hs [(e & _ & _ & ->) | Hr]; [auto|].
  unfold oarm_rel in Hr. rewrite Z.eqb_refl in Hr.
  revert Hs Hr. generalize (ores_of 0 mo p) as r. intros r Hs Hr.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn in Hs; try contradiction; cbn [resolved_rel] in Hr; try (destruct Hr as [_ ->]; auto; fail).
  all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (Hf & _ & ->)]; [auto|].
  all: split; [exact Hh|]; cbv iota.
  all: first [ apply minv_open_insert; [exact Hminv|exact Hf|exact I]
             | apply (minv_open_insert (with_fd_unpinned (alloc_fd (m_fds mo)) mo)); [exact Hminv|exact Hf|reflexivity] ].
Qed.

Lemma open_r_facts : forall ms mo path,
  at_node segs (NOpenR path) ms -> minv mo -> m_halted mo = None -> nsafe (NOpenR path) mo ->
  node_facts segs ms mo (NOpenR path).
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo) Hminv Hh Hns.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  destruct Hns as [Hshort | (Hne & Hlen & Hpfd & Hsafe & Hfree)].
  - (*          h1: the empty name and a name of path_max bytes or more: getname's own answers ([OpenShort]) *)
    assert (HE : exists E, ((read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong /\ E = ENAMETOOLONG)
                           \/ (read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk [] /\ E = ENOENT))
                          /\ forall rsp mo', orel0x path mo rsp mo' <-> oshort E mo rsp mo').
    { destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hl].
      - exists ENAMETOOLONG. split.
        + left. split; [|reflexivity]. unfold read_cstr. rewrite Hmem.
          apply (read_cstr_aux_toolong_bytes_in path_max path);
            [exact Hlong|exact Hnz|intros _; unfold TASK_SIZE; lia|].
          apply bytes_in_app in Hin as [Hin _]. exact Hin.
        + intros rsp mo'. unfold orel0x.
          replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; exact Hlong). reflexivity.
      - destruct Hshort as [-> | Hl']; [|lia]. exists ENOENT. split.
        + right. split; [|reflexivity]. unfold read_cstr. rewrite Hmem.
          apply (read_cstr_aux_bytes_in [] path_max);
            [apply Nat.ltb_lt; reflexivity|exact Hnz|unfold TASK_SIZE; lia|exact Hin].
        + intros rsp mo'. reflexivity. }
    destruct HE as (E & HE & Hrel).
    exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split]].
    + intros eff mo' evs H. apply Hsp in H.
      destruct (openat_short_sound _ _ _ i mo E Hfl HE _ _ _ H) as [-> Hr].
      cbn [nstep]. split; [reflexivity|]. exact (proj2 (Hrel _ _) Hr).
    + intros rsp mo' evs (-> & Hr). apply (proj1 (Hrel _ _)) in Hr.
      destruct (openat_short_complete AT_FDCWD32 _ _ i mo E Hfl HE _ _ Hr) as (eff & <- & H).
      exists eff. split; [reflexivity|]. apply Hsp. exact H.
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ i mo E Hfl HE H).
    + intros rsp mo' evs (_ & Hr). apply (proj1 (Hrel _ _)) in Hr. destruct Hr as [_ ->]. auto.
  - assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
    assert (Hw : oword 0 = true) by reflexivity.
    pose proof Hsafe as Hmodl.
    assert (Hrel : forall rsp mo', orel0x path mo rsp mo' <-> orel 0 path mo rsp mo')
      by (intros rsp mo'; apply orel0x_plain; assumption).
    exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split]].
    + intros eff mo' evs H. apply Hsp in H.
      destruct (openat_o_sound _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree _ _ _ H) as [-> Hr].
      cbn [nstep]. split; [reflexivity| exact (proj2 (Hrel _ _) Hr)].
    + intros rsp mo' evs (-> & Hr). apply (proj1 (Hrel _ _)) in Hr.
      destruct (openat_o_complete _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree _ _ Hmodl Hr) as (eff & <- & H).
      exists eff. split; [reflexivity|]. apply Hsp. exact H.
    + intros H. apply Hsp in H. exact (openat_o_modeled _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree Hmodl H).
    + intros rsp mo' evs (_ & Hr). apply (proj1 (Hrel _ _)) in Hr. exact (orel0_minv path mo rsp mo' Hminv Hh Hsafe Hr).
Qed.

Lemma wr_at_read_bytes_map : forall ms a n (len : word),
  wr_at segs (ms_mem ms) a n -> bv_unsigned len <= n ->
  exists w, read_bytes_map (ms_writable_byte segs ms) (Z_to_bv 64 a) len = Some w.
Proof.
  intros ms a n len W Hlen. rewrite read_bytes_map_eq. unfold ms_writable_byte.
  pose proof (bv_unsigned_in_range 64 len).
  destruct (read_bytes_aux_wr_at segs (ms_mem ms) a n (word_to_nat len) W ltac:(unfold word_to_nat; lia)) as [w Hw].
  exists w. exact Hw.
Qed.

Lemma access_okb_wr : forall buf count,
  0 <= buf -> 0 < count -> buf + count <= TASK_SIZE ->
  access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true.
Proof.
  intros buf count Hb Hc Hbc. unfold TASK_SIZE in *. apply access_okb_of_le; rewrite ?unsigned_lit; unfold TASK_SIZE; lia.
Qed.

Lemma read_facts : forall ms mo fd buf count,
  at_node segs (NRead fd buf count) ms -> minv mo -> m_halted mo = None -> nsafe (NRead fd buf count) mo ->
  node_facts segs ms mo (NRead fd buf count).
Proof.
  intros ms mo fd buf count (Hsvc & Hfd & Ha0 & Ha1 & Ha2 & Hcnt & Hbuf & W) Hminv Hh Hsafe.
  pose proof W as (Hb0 & Hc0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 63)).
  assert (Hsp : forall o, syscall_spec i mo o <-> read_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o).
  { intros o. subst i. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true).
  { apply access_okb_wr; unfold TASK_SIZE; lia. }
  assert (Hcu : bv_unsigned (Z_to_bv 64 count) = count) by (rewrite unsigned_lit; lia).
  cbn [nsafe] in Hsafe.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases mo _ _ Hminv Hlk) as [(c & -> & Hk) | [(dp & ->) | [(p & off & ->) | [(rd & ->) | (rd & ->)]]]];
      try contradiction.
    + exfalso. rewrite unsigned_lit in Hk by lia. lia.
    + apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EISDIR) [] []) mo []);
        [exact Hsvc | | | exact Hh | exact Hminv].
      * intros o. fold i. rewrite Hsp. apply (read_dir_outcome _ _ _ _ _ _ _ Hlk Hacc).
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
    + destruct (rw_pos_einvalb off count) eqn:Hpos.
      * apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EINVAL) [] []) mo []);
          [exact Hsvc | | | exact Hh | exact Hminv].
        -- intros o. fold i. rewrite Hsp. apply (read_file_einval_outcome _ _ _ _ _ _ p off Hlk Hacc).
           rewrite Hcu. exact Hpos.
        -- intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hpos. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
      * set (d := fs_ino_data (m_fs mo) p).
        set (bs := file_read d off (Z_to_bv 64 count)).
        assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
        { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia).
          apply Z_to_bv_bv_unsigned. }
        assert (Hlen : Z.of_nat (length bs) <= count).
        { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
        destruct (wr_at_read_bytes_map ms buf count (len_word bs) W) as [w Hw].
        { unfold len_word. rewrite unsigned_lit; lia. }
        assert (Hpos' : rw_pos_einvalb off (bv_unsigned (Z_to_bv 64 count)) = false) by (rewrite Hcu; exact Hpos).
        apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [])
                 (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo) []);
          [exact Hsvc | | | exact Hh | eapply minv_update_file; eassumption].
        -- intros o. fold i. rewrite Hsp.
           pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i mo o p off d w
                         Hlk Hacc Hpos' eq_refl) as R.
           rewrite Hcl in R. apply R. subst i. rewrite in_wmem_si. exact Hw.
        -- intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hpos. rewrite strip_mkEffect. fold d. fold bs. tauto.
  - apply (facts_det segs ms mo _ (Z_to_bv 64 63) (mkEffect (errno_ret EBADF) [] []) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp. apply (read_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
Qed.

Lemma syscall_spec_80 : forall i m o, bv_unsigned (in_sysno i) = 80%Z ->
  syscall_spec i m o <-> fstat_spec (fd32 (in_arg i 0)) (in_arg i 1) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma read_bytes_aux_all : forall k a, exists w, read_bytes_aux (fun _ : word => Some (Z_to_bv 8 0)) a k = Some w.
Proof.
  induction k as [|k IH]; intros a; cbn [read_bytes_aux]; [eexists; reflexivity|].
  match goal with |- context [read_bytes_aux ?mp ?a' k] => destruct (IH a') as [w Hw]; rewrite Hw end.
  eexists. reflexivity.
Qed.

Lemma fstat_in0_total : forall a n, exists w, read_bytes_map (in_wmem fstat_in0) a n = Some w.
Proof. intros a n. rewrite read_bytes_map_eq. apply read_bytes_aux_all. Qed.

(** [check_fstat] reads its input only through whether the destination is writable. *)
Lemma check_fstat_wmem : forall i i' fd sb e m,
  (exists w, read_bytes_map (in_wmem i) sb (Z_to_bv 64 STAT_SIZE) = Some w) ->
  (exists w, read_bytes_map (in_wmem i') sb (Z_to_bv 64 STAT_SIZE) = Some w) ->
  check_fstat i fd sb e m = check_fstat i' fd sb e m.
Proof.
  intros i i' fd sb e m [w1 H1] [w2 H2]. unfold check_fstat.
  destruct (fd_lookup (m_fds m) fd) as [[]|]; try reflexivity;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir;
  rewrite ?H1, ?H2; reflexivity.
Qed.

Lemma fstat_facts : forall ms mo fd sb,
  at_node segs (NFstat fd sb) ms -> minv mo -> m_halted mo = None -> nsafe (NFstat fd sb) mo ->
  node_facts segs ms mo (NFstat fd sb).
Proof.
  intros ms mo fd sb (Hsvc & Hfd & Ha0 & Ha1 & Hlo & W) Hminv Hh (e & id & ok & Hlk & Hpin & Hus).
  pose proof W as (Hb0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 80)).
  assert (Hfd32 : fd32 (Z_to_bv 64 fd) = Z_to_bv 64 fd) by (rewrite fd32_id by (rewrite unsigned_lit; lia); reflexivity).
  assert (Hsp : forall o, syscall_spec i mo o <-> fstat_spec (Z_to_bv 64 fd) (Z_to_bv 64 sb) i mo o).
  { intros o. subst i. rewrite syscall_spec_80 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1, Hfd32.
    reflexivity. }
  assert (Hw : exists w, read_bytes_map (in_wmem i) (Z_to_bv 64 sb) (Z_to_bv 64 STAT_SIZE) = Some w).
  { subst i. rewrite in_wmem_si. apply (wr_at_read_bytes_map ms sb STAT_SIZE). exact W.
    unfold STAT_SIZE. rewrite unsigned_lit; lia. }
  assert (Hck : forall e', check_fstat i (Z_to_bv 64 fd) (Z_to_bv 64 sb) e' mo =
                           check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 sb) e' mo)
    by (intros e'; apply check_fstat_wmem; [exact Hw | apply fstat_in0_total]).
  assert (Hacc : access_okb (Z_to_bv 64 sb) STAT_SIZE = true).
  { replace STAT_SIZE with (bv_unsigned (Z_to_bv 64 STAT_SIZE)) by (unfold STAT_SIZE; rewrite unsigned_lit; lia).
    apply access_okb_wr; unfold TASK_SIZE, STAT_SIZE in *; lia. }
  exists (Z_to_bv 64 80). split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs H. apply Hsp in H. apply check_fstat_complete_ok in H. rewrite Hck in H.
    cbn [nstep]. exists eff. split; [reflexivity|exact H].
  - intros rsp mo' evs (e' & <- & H). exists e'. split; [reflexivity|]. apply Hsp.
    apply check_fstat_sound_ok. rewrite Hck. exact H.
  - intros H. destruct Hw as [w Hw].
    assert (Hlk' : fd_lookup (m_fds mo) (fd32 (in_arg i 0)) = Some e).
    { subst i. rewrite in_a0_si, Ha0, Hfd32. exact Hlk. }
    assert (Hpin' : open_pin mo (fd32 (in_arg i 0)) e = Some (id, ok)).
    { subst i. rewrite in_a0_si, Ha0, Hfd32. exact Hpin. }
    assert (Hacc' : access_okb (in_arg i 1) STAT_SIZE = true) by (subst i; rewrite in_a1_si, Ha1; exact Hacc).
    assert (Hw' : read_bytes_map (in_wmem i) (in_arg i 1) (Z_to_bv 64 STAT_SIZE) = Some w)
      by (subst i; rewrite in_a1_si, Ha1; exact Hw).
    exact (proj1 (mapped_stat_in_domain i mo e id ok w eq_refl Hlk' Hpin' Hacc' Hw' Hus) H).
  - intros rsp mo' evs (e' & _ & H). destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id' & sp & ->)].
    + auto.
    + split; [exact Hh|]. apply minv_statpin. exact Hminv.
Qed.

(** getcwd (17): exact through [check_getcwd] at a destination writable for the whole size (the node's
    [wr_at]); the access test then passes, and the partial-copy decline cannot fire. *)
Lemma syscall_spec_17 : forall i m o, bv_unsigned (in_sysno i) = 17%Z ->
  syscall_spec i m o <-> getcwd_spec (in_arg i 0) (in_arg i 1) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

(** An OK answer of a getcwd error branch is the injected ENOMEM or the branch's own errno, with the model and
    the events unchanged, and nothing else. *)
Lemma getcwd_alt_iff : forall det eff m m' evs,
  check_getcwd_alt det eff m = CheckOk m' evs <->
  (m' = m /\ evs = [] /\ (eff = efferr ENOMEM \/ eff = efferr det)).
Proof.
  intros det eff m m' evs. split.
  - intros H. unfold check_getcwd_alt in H.
    destruct eff as [ret ws zs us cs cis].
    destruct ws; [|discriminate H]. destruct zs; [|discriminate H]. destruct us; [|discriminate H].
    destruct cs; [|discriminate H]. destruct cis; [|discriminate H].
    revert H. cbv beta iota.
    destruct (bv_eqb ret (errno_ret det) || errno_ret_in getcwd_errnos ret) eqn:E; intros H; [|discriminate H].
    inversion H; subst. split; [reflexivity|]. split; [reflexivity|].
    apply orb_true_iff in E. destruct E as [E|E].
    + right. apply bv_eqb_eq in E. subst ret. reflexivity.
    + left. apply errno_ret_in_true in E. destruct E as (e & HIn & ->). cbn [getcwd_errnos In] in HIn.
      destruct HIn as [<-|[]]. reflexivity.
  - intros (-> & -> & [-> | ->]); unfold efferr, eff0, check_getcwd_alt;
      cbn [errno_ret_in existsb getcwd_errnos];
      rewrite ?bv_eqb_refl, ?Bool.orb_true_l, ?Bool.orb_true_r, ?Bool.orb_true_l; reflexivity.
Qed.

Lemma getcwd_bytes_length : forall c, length (getcwd_bytes c) = getcwd_len c.
Proof. intros c. unfold getcwd_bytes, getcwd_len. rewrite length_app. cbn [length]. lia. Qed.

Lemma strip_efferr : forall e, strip (efferr e) = efferr e.
Proof. reflexivity. Qed.

(** writes_eqb is reflexive. *)
Lemma writes_eqb_refl : forall l, writes_eqb l l = true.
Proof. intros l. apply writes_eqb_eq. reflexivity. Qed.

(** The getcwd checker at a destination that is writable for the whole size, read through [getcwd_rel]. *)
Lemma check_getcwd_rel : forall i buf size eff mo m' evs,
  0 <= buf -> 0 < size <= 4096 -> buf + size <= TASK_SIZE ->
  (forall n : word, bv_unsigned n <= size -> exists w, read_bytes_map (in_wmem i) (Z_to_bv 64 buf) n = Some w) ->
  (check_getcwd i (Z_to_bv 64 buf) (Z_to_bv 64 size) eff mo = CheckOk m' evs <->
   (m' = mo /\ evs = [] /\ strip eff = eff /\ getcwd_rel buf size mo eff)).
Proof.
  intros i buf size eff mo m' evs Hb Hs Hbs Hrd.
  assert (Hsu : bv_unsigned (Z_to_bv 64 size) = size) by (rewrite unsigned_lit; lia).
  unfold check_getcwd, getcwd_rel. cbv zeta. rewrite Hsu.
  destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))) eqn:E1.
  { rewrite getcwd_alt_iff. split.
    - intros (-> & -> & [-> | ->]); (repeat split); first [left; reflexivity | right; reflexivity].
    - intros (-> & -> & _ & H). split; [reflexivity|]. split; [reflexivity|]. exact H. }
  apply Nat.ltb_ge in E1. unfold path_max in E1.
  destruct (size <? Z.of_nat (getcwd_len (m_cwd mo)))%Z eqn:E2.
  { rewrite getcwd_alt_iff. split.
    - intros (-> & -> & [-> | ->]); (repeat split); first [left; reflexivity | right; reflexivity].
    - intros (-> & -> & _ & H). split; [reflexivity|]. split; [reflexivity|]. exact H. }
  apply Z.ltb_ge in E2.
  assert (Hacc : access_okb (Z_to_bv 64 buf) (Z.of_nat (getcwd_len (m_cwd mo))) = true).
  { pose proof (access_okb_wr buf (Z.of_nat (getcwd_len (m_cwd mo)))) as A.
    rewrite unsigned_lit in A by lia. apply A; unfold TASK_SIZE in *; unfold getcwd_len in *; lia. }
  rewrite Hacc. cbn [negb].
  destruct (Hrd (len_word (getcwd_bytes (m_cwd mo)))) as [w Hw].
  { unfold len_word. rewrite getcwd_bytes_length. rewrite unsigned_lit by lia. lia. }
  rewrite Hw. split.
  - intros H. destruct eff as [ret ws zs us cs cis].
    destruct zs; [|destruct ws; discriminate H]. destruct us; [|destruct ws; discriminate H].
    destruct cs; [|destruct ws; discriminate H]. destruct cis; [|destruct ws; discriminate H].
    destruct ws as [|w0 ws].
    + revert H. cbv beta iota.
      destruct (errno_ret_in getcwd_errnos ret) eqn:E; intros H; [|discriminate H].
      injection H as Hm He. subst m' evs. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      left. apply errno_ret_in_true in E. destruct E as (e & HIn & ->). cbn [getcwd_errnos In] in HIn.
      destruct HIn as [<-|[]]. reflexivity.
    + revert H. cbv beta iota.
      match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:E end; intros H; [|discriminate H].
      injection H as Hm He. subst m' evs. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      right. apply andb_true_iff in E. destruct E as [Er Ew]. apply bv_eqb_eq in Er. apply writes_eqb_eq in Ew.
      rewrite Er, Ew. reflexivity.
  - intros (-> & -> & _ & [-> | ->]).
    + unfold efferr, eff0. cbv beta iota. cbn [errno_ret_in existsb getcwd_errnos]. rewrite bv_eqb_refl.
      reflexivity.
    + rewrite getcwd_delivered_writes. cbv beta iota. rewrite bv_eqb_refl, writes_eqb_refl. reflexivity.
Qed.

(** getcwd: sound, complete, never unmodeled at the node, and the model is unchanged. *)
Lemma getcwd_facts : forall ms mo buf size,
  at_node segs (NGetcwd buf size) ms -> minv mo -> m_halted mo = None -> nsafe (NGetcwd buf size) mo ->
  node_facts segs ms mo (NGetcwd buf size).
Proof.
  intros ms mo buf size (Hsvc & Ha0 & Ha1 & Hsz & Hbs & W) Hminv Hh _.
  pose proof W as (Hb0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 17)).
  assert (Hsp : forall o, syscall_spec i mo o <-> getcwd_spec (Z_to_bv 64 buf) (Z_to_bv 64 size) i mo o).
  { intros o. subst i. rewrite syscall_spec_17 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1. reflexivity. }
  assert (Hrd : forall n : word, bv_unsigned n <= size ->
                exists w, read_bytes_map (in_wmem i) (Z_to_bv 64 buf) n = Some w).
  { intros n Hn. subst i. rewrite in_wmem_si. exact (wr_at_read_bytes_map ms buf size n W Hn). }
  assert (Hbs' : buf + size <= TASK_SIZE) by (unfold TASK_SIZE; lia).
  assert (Hc : forall eff m' evs, syscall_spec i mo (Ok eff m' evs) <->
                 (m' = mo /\ evs = [] /\ strip eff = eff /\ getcwd_rel buf size mo eff)).
  { intros eff m' evs. rewrite Hsp. split.
    - intros H. apply check_getcwd_complete_ok in H.
      exact (proj1 (check_getcwd_rel i buf size eff mo m' evs Hb0 Hsz Hbs' Hrd) H).
    - intros H. apply check_getcwd_sound_ok.
      exact (proj2 (check_getcwd_rel i buf size eff mo m' evs Hb0 Hsz Hbs' Hrd) H). }
  exists (Z_to_bv 64 17). split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs H. apply Hc in H. destruct H as (-> & -> & Hst & Hr). cbn [nstep]. rewrite Hst.
    split; [reflexivity|]. split; [reflexivity|]. exact Hr.
  - intros rsp mo' evs (-> & -> & Hr). exists rsp.
    assert (Hst : strip rsp = rsp).
    { unfold getcwd_rel in Hr. destruct Hr as [-> | Hr]; [reflexivity|]. revert Hr.
      repeat match goal with |- (if ?c then _ else _) -> _ => destruct c end; intros ->; reflexivity. }
    split; [exact Hst|]. apply Hc. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hst|exact Hr].
  - intros H. apply Hsp in H.
    pose proof (check_getcwd_complete_unmodeled i (Z_to_bv 64 buf) (Z_to_bv 64 size) mo (efferr ENOMEM) H) as U.
    assert (K : check_getcwd i (Z_to_bv 64 buf) (Z_to_bv 64 size) (efferr ENOMEM) mo = CheckOk mo []).
    { apply (proj2 (check_getcwd_rel i buf size (efferr ENOMEM) mo mo [] Hb0 Hsz Hbs' Hrd)).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. left; reflexivity. }
    rewrite K in U. discriminate U.
  - intros rsp mo' evs (_ & -> & _). split; [exact Hh | exact Hminv].
Qed.

End PerNode2.

Section PerNode3.
Variable segs : list Segment.

Lemma iovs_ok_of_at : forall ms iovs bufs,
  ms_rom ms = seg_rom segs ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs ->
  Z.of_nat (length (concat bufs)) < 2^63 ->
  Forall2 (iov_ok (ms_read_byte ms)) iovs bufs /\
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\ Z.of_nat (length bs) < 2^63 /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= TASK_SIZE) iovs bufs.
Proof.
  intros ms iovs bufs Hrom H. induction H as [|iov bs iovs bufs (Hl & Htop & Hb) _ IH]; intros Hlen; [split; constructor|].
  cbn [concat] in Hlen. rewrite length_app in Hlen.
  destruct IH as [IH1 IH2]; [lia|]. split; constructor.
  - split; [exact Hl|]. split; [lia|]. eapply bytes_at_in; eassumption.
  - exact IH1.
  - split; [exact Hl|]. split; [lia| unfold TASK_SIZE; exact Htop].
  - exact IH2.
Qed.

Lemma writev_facts : forall ms mo fd bufs,
  at_node segs (NWritev fd bufs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWritev fd bufs).
Proof.
  intros ms mo fd bufs (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & iovs & Hiov & Hbufs) Hminv Hh.
  unfold MAX_RW_COUNT in Htot.
  destruct (iovs_ok_of_at _ _ _ Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  destruct (std_chan mo fd Hminv Hfd) as [Hfdl Hw].
  set (i := sys_input segs ms (Z_to_bv 64 66)).
  set (bs := concat bufs).
  assert (Hsp : forall o, syscall_spec i mo o <->
            writev_spec (Z_to_bv 64 fd) (areg ms 11) (Z_to_bv 64 (Z.of_nat (length iovs))) i mo o).
  { intros o. subst i. rewrite syscall_spec_66 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2, Hleq.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Himp : import_iovecs (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { rewrite Hcnt32. subst i. rewrite in_mem_si. rewrite <- (wa_unsigned_id (areg ms 11)).
    pose proof (bytes_at_in _ _ _ _ Hrom Hiov) as Hin.
    apply (import_iovecs_bytes_in iovs bufs); [exact Hin| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  assert (Htotal : iovs_total iovs = Z.of_nat (length bs)) by (subst bs; eapply iovs_total_ok; exact Hok).
  assert (Hg : gather_iovecs (in_mem i) iovs = Some bs) by (subst i bs; rewrite in_mem_si; apply gather_iovecs_ok; exact Hok).
  set (CA := import_iovecs_accesses (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  destruct bs as [|b0 bs'] eqn:Ebs.
  -
    apply (facts_det segs ms mo _ (Z_to_bv 64 66) (with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])) mo []);
      [exact Hsvc | | | exact Hh | exact Hminv].
    + intros o. fold i. rewrite Hsp.
      apply (writev_chan_zero_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs Hfdl Hw Himp).
      rewrite Htotal. reflexivity.
    + intros rsp mo' evs. cbn [nstep]. fold bs. rewrite Ebs. rewrite strip_with_copyins, strip_mkEffect. unfold eff0.
      split.
      * intros [-> [(_ & -> & ->) | (k & Hk & _)]]; [repeat split; reflexivity| cbn in Hk; lia].
      * intros (-> & -> & ->). split; [reflexivity|]. left. repeat split; reflexivity.
  -
    rewrite <- Ebs in *.
    assert (Hbs1 : (1 <= Z.of_nat (length bs))) by (rewrite Ebs; cbn [length]; lia).
    assert (Hchar : forall o, syscall_spec i mo o <->
              exists k, (1 <= k <= length bs)%nat /\
                o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
                       mo (map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))).
    { intros o. rewrite Hsp.
      apply (writev_chan_outcome _ _ _ i mo o (Z_to_bv 64 fd) iovs bs Hfdl Hw (minv_reader mo Hminv) Himp); [|exact Hg|exact Hbs1].
      rewrite Htotal. unfold MAX_RW_COUNT. subst bs. lia. }
    exists (Z_to_bv 64 66). split; [exact Hsvc|]. split; [|split; [|split]].
    + intros eff mo' evs Hs. apply Hchar in Hs as (k & Hk & Hs). apply Ok_inj in Hs as (-> & -> & ->).
      cbn [nstep]. fold bs. split; [reflexivity|]. right. exists k. split; [exact Hk|]. split; reflexivity.
    + intros rsp mo' evs [-> [(Hnil & _) | (k & Hk & -> & ->)]].
      { exfalso. fold bs in Hnil. rewrite Ebs in Hnil. discriminate. }
      exists (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k)).
      split; [reflexivity|]. apply Hchar. exists k. fold bs in Hk. split; [exact Hk| reflexivity].
    + intros Hs. apply Hchar in Hs as (k & _ & Hs). discriminate Hs.
    + intros rsp mo' evs [-> _]. auto.
Qed.

End PerNode3.

Section PerNode4.
Variable segs : list Segment.

Definition vm_only (m m' : Model) : Prop :=
  m_fds m' = m_fds m /\ m_fs m' = m_fs m /\ m_halted m' = m_halted m /\
  m_tid m' = m_tid m /\ m_stdin m' = m_stdin m /\ (m_vm_lazy m = [] -> m_vm_lazy m' = [])
  /\ (m_vm_materialized m = [] -> m_vm_materialized m' = [])
  /\ alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m)
  (* the launch fact minv now carries (appended; prefix patterns keep their meaning) *)
  /\ m_channel_reader m' = m_channel_reader m
  (* the vDSO pair sits under vdso_top, read off the kernel build,
     vm_mmap_base and alloc_top (State.v l.3466-3483); the donor carries the same two ( l.1822-1823). *)
  /\ m_kernel m' = m_kernel m /\ vm_mmap_base (m_vmmaps m') = vm_mmap_base (m_vmmaps m)
  /\ m_cwd m' = m_cwd m
  (* the stat pins: a memory step makes no stat answer (the harness's v6 file pass reads them at fstat).
     APPENDED, so every pattern that names a prefix of vm_only keeps its meaning. *)
  /\ m_statpins m' = m_statpins m.

Lemma vm_only_refl : forall m, vm_only m m.
Proof. intros m. repeat split; auto. Qed.

Lemma vm_only_trans : forall a b c, vm_only a b -> vm_only b c -> vm_only a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13)
    (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
  unfold vm_only. rewrite B1, B2, B3, B4, B5, B8, B9, B10, B11, B12, B13. repeat split; auto.
Qed.

Lemma vm_only_alloc_top : forall m m', vm_only m m' -> alloc_top (m_vmmaps m') = alloc_top (m_vmmaps m).
Proof. intros m m' H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.

(* the vDSO pair is the same before and after any vm_only step. *)
Lemma vm_only_vdso : forall m m', vm_only m m' ->
  m_kernel m' = m_kernel m /\ vdso_top (m_vmmaps m') = vdso_top (m_vmmaps m).
Proof.
  intros m m' (_ & _ & _ & _ & _ & _ & _ & HA & _ & HK & HB & _). split; [exact HK|].
  unfold vdso_top, mmap_top. rewrite HA, HB. reflexivity.
Qed.

Lemma vm_only_with_vmmaps : forall h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) -> vm_only m (with_vmmaps h m).
Proof. intros h m H Hb. repeat split; auto. unfold alloc_top. rewrite m_vmmaps_with_vmmaps, H. reflexivity. Qed.

Lemma vm_only_vm_forget_range : forall lo hi m, vm_only m (vm_forget_range lo hi m).
Proof.
  intros lo hi m. unfold vm_only, vm_forget_range, with_vm_backing.
  cbn [m_fds m_fs m_halted m_tid m_stdin m_vm_lazy m_vm_materialized m_fd m_fsys m_proc m_io m_vm fdst_table vmst_lazy vmst_materialized].
  repeat split; try reflexivity.
  - intros H. change (vmst_lazy (m_vm m)) with (m_vm_lazy m). rewrite H. reflexivity.
  - intros H. change (vmst_materialized (m_vm m)) with (m_vm_materialized m). rewrite H. reflexivity.
Qed.

Lemma vm_only_forget_vm_ranges : forall rs m, vm_only m (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros m; cbn [forget_vm_ranges].
  - apply vm_only_refl.
  - eapply vm_only_trans; [apply vm_only_vm_forget_range| apply IH].
Qed.

Lemma vm_only_with_brk_next : forall m req r, vm_only m (with_brk_next m req r).
Proof.
  intros m req r. unfold with_brk_next. eapply vm_only_trans; [apply vm_only_with_vmmaps| apply vm_only_forget_vm_ranges]. all: reflexivity.
Qed.

Lemma vm_only_with_mmap_backing : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_backing flags a n m).
Proof. intros flags a n m H. unfold with_mmap_backing. rewrite H. apply vm_only_refl. Qed.

Lemma vm_only_with_mmap_replacement : forall flags a n m,
  mmap_noreserve_b flags = false -> vm_only m (with_mmap_replacement flags a n m).
Proof.
  intros flags a n m H. unfold with_mmap_replacement.
  eapply vm_only_trans; [apply vm_only_vm_forget_range| apply vm_only_with_mmap_backing; exact H].
Qed.

Lemma vm_only_with_mmap_destroyed : forall a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m (with_mmap_destroyed a n h m).
Proof.
  intros a n h m H Hb. unfold with_mmap_destroyed.
  eapply vm_only_trans; [apply vm_only_with_vmmaps; [exact H| exact Hb]| apply vm_only_vm_forget_range].
Qed.

Lemma vm_only_mprotect_model_next : forall m a n, vm_only m (mprotect_model_next m a n).
Proof. intros m a n. unfold mprotect_model_next. apply vm_only_with_vmmaps; reflexivity. Qed.

Lemma minv_vm_only : forall mo mo', vm_only mo mo' -> minv mo -> minv mo'.
Proof.
  intros mo mo' (Hf & Hs & _ & Ht & _ & Hl & Hm & _ & Hrd & _ & _ & Hcw & _)
    (M0 & M1 & M2 & MC & MF & MW & MA & MR & MT & MS & MP & MN & MU & ML & MM & MSt & MEv & MDg & MAn & MRd).
  unfold minv. rewrite Hf, Hs, Ht, Hrd, Hcw.
  split; [exact M0|]. split; [exact M1|]. split; [exact M2|]. split; [exact MC|]. split; [exact MF|].
  split; [exact MW|]. split; [exact MA|]. split; [exact MR|]. split; [exact MT|]. split; [exact MS|]. split; [exact MP|]. split; [exact MN|]. split; [exact MU| split; [exact (Hl ML)| split; [exact (Hm MM)|
    split; [exact MSt| split; [exact MEv| split; [exact MDg| split; [exact MAn| exact MRd]]]]]]].
Qed.

Ltac crush_check H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

Lemma vmo_with_vmmaps : forall m0 h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_vmmaps h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_vmmaps; assumption]. Qed.
Lemma vmo_vm_forget_range : forall m0 lo hi m, vm_only m0 m -> vm_only m0 (vm_forget_range lo hi m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_vm_forget_range]. Qed.
Lemma vmo_forget_vm_ranges : forall m0 rs m, vm_only m0 m -> vm_only m0 (forget_vm_ranges rs m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_forget_vm_ranges]. Qed.
Lemma vmo_with_brk_next : forall m0 m req r, vm_only m0 m -> vm_only m0 (with_brk_next m req r).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_brk_next]. Qed.
Lemma vmo_with_mmap_backing : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_backing flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_backing; assumption]. Qed.
Lemma vmo_with_mmap_replacement : forall m0 flags a n m,
  mmap_noreserve_b flags = false -> vm_only m0 m -> vm_only m0 (with_mmap_replacement flags a n m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_replacement; assumption]. Qed.
Lemma vmo_with_mmap_destroyed : forall m0 a n h m,
  vm_init_sp h = vm_init_sp (m_vmmaps m) -> vm_mmap_base h = vm_mmap_base (m_vmmaps m) ->
  vm_only m0 m -> vm_only m0 (with_mmap_destroyed a n h m).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_with_mmap_destroyed; assumption]. Qed.
Lemma vmo_mprotect_model_next : forall m0 m a n, vm_only m0 m -> vm_only m0 (mprotect_model_next m a n).
Proof. intros. eapply vm_only_trans; [eassumption| apply vm_only_mprotect_model_next]. Qed.

(* also closes the vm_mmap_base side condition (same shape as vm_init_sp). *)
Ltac vmo_sp :=
  cbv beta delta [mmap_fixed_destroyed_next mmap_fixed_noaccess_span_next mmap_fixed_rw_next
                  mmap_fixed_rw_span_next brk_model_next];
  cbn [vm_init_sp vm_mmap_base];
  first [ reflexivity
        | rewrite ?m_vmmaps_with_vmmaps; cbn [vm_init_sp vm_mmap_base]; reflexivity ].

Ltac vmo :=
  lazymatch goal with
  | |- vm_only ?m ?m => apply vm_only_refl
  | |- vm_only _ (with_vmmaps _ _) => apply vmo_with_vmmaps; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (vm_forget_range _ _ _) => apply vmo_vm_forget_range; vmo
  | |- vm_only _ (forget_vm_ranges _ _) => apply vmo_forget_vm_ranges; vmo
  | |- vm_only _ (with_brk_next _ _ _) => apply vmo_with_brk_next; vmo
  | |- vm_only _ (with_mmap_backing _ _ _ _) => apply vmo_with_mmap_backing; [assumption| vmo]
  | |- vm_only _ (with_mmap_replacement _ _ _ _) => apply vmo_with_mmap_replacement; [assumption| vmo]
  | |- vm_only _ (with_mmap_destroyed _ _ _ _) => apply vmo_with_mmap_destroyed; [vmo_sp| vmo_sp| vmo]
  | |- vm_only _ (mprotect_model_next _ _ _) => apply vmo_mprotect_model_next; vmo
  | |- vm_only _ _ => apply vm_only_refl
  end.

Ltac vm_only_done := split; [ vmo | split; reflexivity ].

Lemma check_brk_shape : forall req eff m m' evs,
  check_brk req eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros req eff m m' evs H. unfold check_brk in H. crush_check H; vm_only_done. Qed.

Lemma check_mmap_shape : forall addr len prot flags fd off eff m m' evs,
  mmap_noreserve_b flags = false ->
  check_mmap addr len prot flags fd off eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros Hnr H. unfold check_mmap, check_mmap_fixed_overflow in H. crush_check H; vm_only_done. Qed.

Lemma check_munmap_shape : forall addr len eff m m' evs,
  check_munmap addr len eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_munmap in H. crush_check H; vm_only_done. Qed.

Lemma check_mprotect_shape : forall addr len prot eff m m' evs,
  check_mprotect addr len prot eff m = CheckOk m' evs -> vm_only m m' /\ evs = [] /\ eff_copyins eff = [].
Proof. intros until evs; intros H. unfold check_mprotect in H. crush_check H; vm_only_done. Qed.

End PerNode4.

Ltac dispatch L :=
  rewrite L by reflexivity;
  rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si, ?in_a3_si, ?in_a4_si, ?in_a5_si.

Ltac dispatch_pure L :=
  rewrite L by reflexivity; cbn [in_arg in_args nth pure_input].

Section PerNode5.
Variable segs : list Segment.

Ltac no_unm :=
  repeat first [ apply check_ret_only_no_unmodeled
               | discriminate
               | match goal with |- (match ?x with _ => _ end) <> _ => destruct x end
               | progress cbv zeta beta iota ].

Lemma munmap_safe_no_unmodeled : forall addr len eff m,
  munmap_safe_b addr len (m_vmmaps m) = true -> check_munmap addr len eff m <> CheckUnmodeled.
Proof.
  intros addr len eff m. unfold munmap_safe_b, check_munmap.
  destruct (negb _ || w_is0 len); [intros _; apply check_ret_only_no_unmodeled|]. cbv zeta.
  destruct (TASK_SIZE <? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (map_has _ _ _); [intros _; no_unm|]. cbn [orb]. intros ->. apply check_ret_only_no_unmodeled.
Qed.

Lemma mprotect_safe_no_unmodeled : forall addr len prot eff m,
  mprotect_safe_b addr len prot (m_vmmaps m) = true ->
  (* the donor's vDSO premise (simdjson l.1969) *)
  region_free (vdso_reserved (m_kernel m) (vdso_top (m_vmmaps m))) addr (Z_to_bv 64 (page_round_up_Z (bv_unsigned len))) = true ->
  check_mprotect addr len prot eff m <> CheckUnmodeled.
Proof.
  intros addr len prot eff m Hs Hv. revert Hs. unfold mprotect_safe_b, check_mprotect.
  destruct (mprotect_grows_conflict_b prot); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (w_is0 len); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (two_pow_64 <=? _); [intros _; apply check_ret_only_no_unmodeled|].
  destruct (mprotect_modeled_b prot); [|discriminate]. cbn [negb]. cbv zeta.
  rewrite Hv. cbn [negb].
  destruct (map_contains (vm_noaccess _) _ _ && map_contains _ _ _); [intros _; no_unm|].
  cbn [orb]. intros ->. no_unm.
Qed.

Lemma mmap_safe_no_unmodeled : forall addr len prot flags fd off eff m,
  (* the donor's ARM-SPECIFIC decline premise (simdjson l.2019-2027);
     LPS carries the guard in the [mmap_modeled_b] and [mmap_noaccess_b] arms only. *)
  (mmap_modeled_b prot flags off = true \/ mmap_noaccess_b prot flags off = true ->
   place_declined_b (m_kernel m) (m_vmmaps m) addr (page_round_up_Z (bv_unsigned len)) = false) ->
  mmap_safe_b addr len prot flags fd off (m_vmmaps m) = true ->
  check_mmap addr len prot flags fd off eff m <> CheckUnmodeled.
Proof.
  intros addr len prot flags fd off eff m Hdecl. unfold mmap_safe_b, check_mmap.
  destruct (mmap_noreserve_b flags); [discriminate|]. cbn [negb andb].
  destruct (mmap_off_aligned_b off); cbn [negb].
  2:{ intros _. apply check_ret_only_no_unmodeled. }
  destruct (mmap_anon_b flags); cbn [negb]; [|discriminate].
  destruct (w_is0 len).
  { intros ->. apply check_ret_only_no_unmodeled. }
  destruct (mmap_modeled_b prot flags off) eqn:Emod;
    [rewrite (Hdecl (or_introl eq_refl)); cbv iota beta; intros _; no_unm|].
  destruct (mmap_noaccess_b prot flags off) eqn:Enoa;
    [rewrite (Hdecl (or_intror eq_refl)); cbv iota beta; intros _; no_unm|].
  assert (Hfixed : forall X Y Z : check_result,
    X <> CheckUnmodeled -> Y <> CheckUnmodeled -> Z <> CheckUnmodeled ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     let n := Z_to_bv 64 nZ in
     if two_pow_64 <=? bv_unsigned addr + nZ then true
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then false
     else if negb (bv_unsigned addr mod page_size =? 0) then true
     else if negb (0 <? bv_unsigned addr) then false
     else region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n
          || region_free (vm_reserved (m_vmmaps m)) addr n) = true ->
    (let nZ := page_round_up_Z (bv_unsigned len) in
     if two_pow_64 <=? bv_unsigned addr + nZ then check_mmap_fixed_overflow addr nZ eff m
     else if negb (bv_unsigned addr + nZ <=? alloc_top (m_vmmaps m)) then CheckUnmodeled
     else if negb (bv_unsigned addr mod page_size =? 0) then check_ret_only eff (errno_ret EINVAL) m []
     else if negb (0 <? bv_unsigned addr) then CheckUnmodeled
     else let n := Z_to_bv 64 nZ in
          if region_free (vm_reserved (m_vmmaps m)) addr n && map_contains (vm_maps (m_vmmaps m)) addr n then X
          else if region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) addr n then Y
          else if region_free (vm_reserved (m_vmmaps m)) addr n then Z
          else CheckUnmodeled) <> CheckUnmodeled).
  { intros X Y Z HX HY HZ. cbv zeta.
    destruct (two_pow_64 <=? _); [intros _; apply check_mmap_fixed_overflow_no_unmodeled|].
    destruct (negb (_ <=? alloc_top _)); [discriminate|].
    destruct (negb (bv_unsigned addr mod page_size =? 0)); [intros _; apply check_ret_only_no_unmodeled|].
    destruct (negb (0 <? bv_unsigned addr)); [discriminate|].
    destruct (region_free (vm_reserved (m_vmmaps m)) addr _ && map_contains _ _ _); [intros _; exact HX|].
    destruct (region_free (vm_reserved (m_vmmaps m) ++ _) addr _); [intros _; exact HY|].
    cbn [orb]. intros ->. exact HZ. }
  destruct (mmap_fixed_noaccess_b prot flags off); [|discriminate].
  apply Hfixed; no_unm.
Qed.

Lemma mmap_safe_noreserve : forall addr len prot flags fd off h,
  mmap_safe_b addr len prot flags fd off h = true -> mmap_noreserve_b flags = false.
Proof.
  intros. unfold mmap_safe_b in H. destruct (mmap_noreserve_b flags); [discriminate|reflexivity].
Qed.

Lemma strip_id : forall eff, eff_copyins eff = [] -> strip eff = eff.
Proof. intros [r ws zs us cs ci] H. cbn in H. subst. reflexivity. Qed.

Lemma mm_facts : forall ms mo n i x8 (chk : resp -> check_result),
  node_input n = Some i ->
  (forall eff mo' evs, nstep n mo eff mo' evs <->
     (evs = [] /\ (syscall_spec i mo (Ok eff mo' evs) /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff))) ->
  ms_svc_pending ms = Some x8 -> minv mo -> m_halted mo = None ->
  in_sysno (sys_input segs ms x8) = in_sysno i -> in_arg (sys_input segs ms x8) 0 = in_arg i 0 ->
  (forall eff, check_syscall (sys_input segs ms x8) eff mo = chk eff) ->
  (forall eff, check_syscall i eff mo = chk eff) ->
  (forall eff, chk eff <> CheckUnmodeled) ->
  (forall eff mo' evs, chk eff = CheckOk mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = []) ->
  node_facts_fo segs ms mo n.
Proof.
  intros ms mo n i x8 chk Hi Hn Hsvc Hminv Hh Hno Ha0 Hc1 Hc2 Hnu Hshape.
  assert (Hsp : forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff
                            <-> spurious_refusal_cfg alloc_forced_cfg i mo eff).
  { intros eff. apply spurious_iff_of_checks; [exact Hno | exact Ha0 |]. intros e. rewrite Hc1, Hc2. reflexivity. }
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hs0 Hns. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & -> & Hci). rewrite (strip_id _ Hci).
    apply Hn. split; [reflexivity|]. split.
    + apply check_syscall_ok_iff. rewrite Hc2. exact Hs0.
    + intros Hs. apply Hns. apply Hsp. exact Hs.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 Hnsp]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (_ & _ & Hci). exists rsp. split; [apply strip_id; exact Hci|]. split.
    + apply check_syscall_ok_iff. rewrite Hc1. exact Hs0.
    + intros Hs. apply Hnsp. apply Hsp. exact Hs.
  - intros Hs0. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs0. rewrite Hc1 in Hs0.
    exact (Hnu _ Hs0).
  - intros eff mo' evs Hs0. apply check_syscall_ok_iff in Hs0. rewrite Hc1 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). destruct Hv as (_ & _ & -> & _). exact Hh.
  - intros rsp mo' evs Hns. apply Hn in Hns as [-> [Hs0 _]]. apply check_syscall_ok_iff in Hs0. rewrite Hc2 in Hs0.
    destruct (Hshape _ _ _ Hs0) as (Hv & _ & _). split.
    + destruct Hv as (_ & _ & -> & _). exact Hh.
    + eapply minv_vm_only; eassumption.
Qed.

Lemma brk_facts : forall ms mo req,
  at_node segs (NBrk req) ms -> minv mo -> m_halted mo = None -> nsafe (NBrk req) mo -> node_facts_fo segs ms mo (NBrk req).
Proof.
  intros ms mo req (Hsvc & Ha0) Hminv Hh _.
  eapply (mm_facts ms mo (NBrk req) _ _ (fun eff => check_brk (Z_to_bv 64 req) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_brk. rewrite Ha0. reflexivity.
  - intros eff. dispatch_pure check_syscall_brk. reflexivity.
  - intros [r ws zs us cs ci]. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate]. destruct (_ && _); discriminate.
  - intros eff mo' evs. apply check_brk_shape.
Qed.

Lemma mmap_facts : forall ms mo addr len prot flags,
  at_node segs (NMmap addr len prot flags) ms -> minv mo -> m_halted mo = None -> nsafe (NMmap addr len prot flags) mo ->
  node_facts_fo segs ms mo (NMmap addr len prot flags).
Proof.
  intros ms mo addr len prot flags (Hsvc & Ha0 & Ha1 & Ha2 & Ha3 & Ha4 & Ha5) Hminv Hh Hsafe.
  pose proof (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hsafe)) as Hnr.
  eapply (mm_facts ms mo (NMmap addr len prot flags) _ _
            (fun eff => check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
                                   (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mmap. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity.
  - intros eff. dispatch_pure check_syscall_mmap. reflexivity.
  - intros eff. exact (mmap_safe_no_unmodeled _ _ _ _ _ _ eff mo (proj2 Hsafe) (proj1 Hsafe)).
  - intros eff mo' evs. apply check_mmap_shape. exact Hnr.
Qed.

Lemma munmap_facts : forall ms mo addr len,
  at_node segs (NMunmap addr len) ms -> minv mo -> m_halted mo = None -> nsafe (NMunmap addr len) mo ->
  node_facts_fo segs ms mo (NMunmap addr len).
Proof.
  intros ms mo addr len (Hsvc & Ha0 & Ha1) Hminv Hh Hsafe.
  eapply (mm_facts ms mo (NMunmap addr len) _ _
            (fun eff => check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_munmap. rewrite Ha0, Ha1. reflexivity.
  - intros eff. dispatch_pure check_syscall_munmap. reflexivity.
  - intros eff. apply munmap_safe_no_unmodeled. exact Hsafe.
  - intros eff mo' evs. apply check_munmap_shape.
Qed.

Lemma mprotect_facts : forall ms mo addr len prot,
  at_node segs (NMprotect addr len prot) ms -> minv mo -> m_halted mo = None -> nsafe (NMprotect addr len prot) mo ->
  node_facts_fo segs ms mo (NMprotect addr len prot).
Proof.
  intros ms mo addr len prot (Hsvc & Ha0 & Ha1 & Ha2) Hminv Hh [Hsafe Hv].
  eapply (mm_facts ms mo (NMprotect addr len prot) _ _
            (fun eff => check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo));
    [reflexivity | intros; cbn [nstep node_input]; tauto | exact Hsvc | exact Hminv | exact Hh
    | reflexivity | rewrite in_a0_si; exact Ha0 | | | |].
  - intros eff. dispatch check_syscall_mprotect. rewrite Ha0, Ha1, Ha2. reflexivity.
  - intros eff. dispatch_pure check_syscall_mprotect. reflexivity.
  - intros eff. apply mprotect_safe_no_unmodeled; [exact Hsafe | exact Hv].
  - intros eff mo' evs. apply check_mprotect_shape.
Qed.

End PerNode5.

(*                   (nw1): NWrite's lemmas. The helpers, write_check and its four lemmas are the dsl lineage's
   Lib/Nodes.v text (391b2387) byte for byte but for rstrip -> strip and the check rewrite inlined; write_facts is
   restated in this file's relational node_facts. *)
Section PerNodeW.
Variable segs : list Segment.

(* [comment removed for export] *)
Lemma sysno_lit : forall segs ms K, 0 <= K < 2^64 ->
  bv_unsigned (in_sysno (sys_input segs ms (Z_to_bv 64 K))) = K.
Proof. intros. rewrite in_sysno_si. apply unsigned_lit. assumption. Qed.

Lemma readable_bytes_aux_bytes_in : forall bs mp a,
  bytes_in mp a bs -> readable_bytes_aux mp (wa a) (length bs) = bs.
Proof.
  intros. apply readable_bytes_aux_full, read_bytes_aux_bytes_in. assumption.
Qed.

Lemma readable_bytes_bytes_in : forall bs mp a,
  bytes_in mp a bs -> Z.of_nat (length bs) < 2^64 ->
  readable_bytes mp (wa a) (Z_to_bv 64 (Z.of_nat (length bs))) = bs.
Proof.
  intros. apply readable_bytes_full, read_bytes_map_bytes_in; assumption.
Qed.

(* [comment removed for export] *)

Lemma TASK_SIZE_val : TASK_SIZE = 0x800000000000.
Proof. reflexivity. Qed.

Lemma MAX_RW_COUNT_val : MAX_RW_COUNT = 0x7ffff000.
Proof. reflexivity. Qed.

Lemma max_write_lt : max_write < MAX_RW_COUNT /\ max_read < MAX_RW_COUNT /\ MAX_RW_COUNT < TASK_SIZE /\ TASK_SIZE = 2^47.
Proof. repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma access_okb_below : forall (buf : word) n, 0 <= n -> bv_unsigned buf + n <= TASK_SIZE -> access_okb buf n = true.
Proof.
  intros buf n Hn H. unfold access_okb. pose proof (bv_unsigned_in_range 64 buf).
  apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

(* [comment removed for export] *)

(*        (nw1): the dsl lineage's std_chan, whose fd is the 32-bit fd word check_write reads; renamed. *)
Lemma std_chan32 : forall mo fd, minv mo -> (fd = 1 \/ fd = 2) ->
  fd_lookup (m_fds mo) (fd32 (Z_to_bv 64 fd)) = Some (FdChannel (Z_to_bv 64 fd)) /\
  w_is0 (Z_to_bv 64 fd) = false.
Proof.
  intros mo fd (M0 & M1 & M2 & _) [-> | ->]; split; first [exact M1 | exact M2 | reflexivity].
Qed.

Definition write_check (fd : Z) (buf : word) (bs : list byte) (eff : resp) (mo : Model) : check_result :=
  match eff with
  | mkEffectU ret [] [] [] [] copyins =>
      if (1 <=? bv_unsigned ret) && (bv_unsigned ret <=? Z.of_nat (length bs))
      then if access_ranges_eqb copyins [(buf, Z.to_nat (bv_unsigned ret))]
           then CheckOk mo (map (WriteEv (Z_to_bv 64 fd)) (firstn (Z.to_nat (bv_unsigned ret)) bs))
           else CheckReject
      else CheckReject
  | _ => CheckReject
  end.

Lemma write_check_spec : forall ms mo fd bs eff,
  at_node segs (NWrite fd bs) ms -> minv mo ->
  check_syscall (sys_input segs ms (Z_to_bv 64 64)) eff mo = write_check fd (areg ms 11) bs eff mo.
Proof.
  intros ms mo fd bs eff (Hsvc & Hfd & Ha0 & Ha2 & Hlen & Htop & Hrom & Hbs) Hminv.
  pose proof max_write_lt as (W1 & W2 & W3 & W4).
  rewrite check_syscall_write by (apply sysno_lit; lia); rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si. unfold check_write. rewrite Ha0, Ha2, in_mem_si.
  destruct (std_chan32 mo fd Hminv Hfd) as [-> Hw]. rewrite Hw, (minv_reader mo Hminv).
  unfold modeled_rw_range. rewrite (access_okb_below (areg ms 11)) by (rewrite ?unsigned_lit by lia; lia).
  rewrite orb_true_r. cbn [negb].
  rewrite w_is0_lit by lia. replace (Z.of_nat (length bs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold write_source. rewrite rw_count_clamp_small by (rewrite unsigned_lit by lia; lia). rewrite unsigned_lit by lia.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  rewrite !(readable_bytes_bytes_in bs) by (first [eapply bytes_at_in; eassumption | lia]).
  replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  (*        (nw3): #2049's check_write adds a dead -EFAULT arm (fault_in_first_copyb at got = want is false) *)
  destruct eff as [ret ws zs us cs ci]; destruct ws; destruct zs; destruct us; destruct cs; cbv iota beta; try reflexivity.
  unfold write_check. cbv iota beta. unfold fault_in_first_copyb. rewrite Z.ltb_irrefl. cbn [andb]. rewrite andb_false_r.
  reflexivity.
Qed.

Lemma write_check_ok : forall fd buf bs eff mo mo' evs,
  write_check fd buf bs eff mo = CheckOk mo' evs ->
  nstep (NWrite fd bs) mo (strip eff) mo' evs /\ eff_copyins eff = [(buf, Z.to_nat (bv_unsigned (eff_ret eff)))].
Proof.
  intros fd buf bs [ret ws zs us cs ci] mo mo' evs H. unfold write_check in H. cbn [nstep strip eff_ret eff_writes eff_zeros eff_unmaps eff_copies eff_copyins]. unfold eff0.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
  destruct (Z.leb_spec0 1 (bv_unsigned ret)); [|discriminate].
  destruct (Z.leb_spec0 (bv_unsigned ret) (Z.of_nat (length bs))); [|discriminate]. cbn [andb] in H.
  destruct (access_ranges_eqb ci _) eqn:E; [|discriminate]. apply access_ranges_eqb_eq in E. subst ci.
  inversion H; subst. split; [|reflexivity].
  exists (bv_unsigned ret). rewrite Z_to_bv_bv_unsigned. repeat split; try lia.
Qed.

Lemma write_check_complete : forall fd buf bs eff mo mo' evs,
  Z.of_nat (length bs) < 2^64 ->
  nstep (NWrite fd bs) mo eff mo' evs ->
  exists effk, write_check fd buf bs effk mo = CheckOk mo' evs /\ strip effk = eff.
Proof.
  intros fd buf bs eff mo mo' evs Hlen (k & Hk & -> & -> & ->).
  exists (mkEffectU (Z_to_bv 64 k) [] [] [] [] [(buf, Z.to_nat k)]). split; [|reflexivity].
  unfold write_check. rewrite unsigned_lit by lia.
  replace (1 <=? k) with true by (symmetry; apply Z.leb_le; lia).
  replace (k <=? Z.of_nat (length bs)) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  rewrite (proj2 (access_ranges_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma write_check_no_unmodeled : forall fd buf bs eff mo, write_check fd buf bs eff mo <> CheckUnmodeled.
Proof.
  intros fd buf bs [ret ws zs us cs ci] mo. unfold write_check.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
  destruct (_ && _); [destruct (access_ranges_eqb _ _)|]; discriminate.
Qed.

Lemma write_facts : forall ms mo fd bs,
  at_node segs (NWrite fd bs) ms -> minv mo -> m_halted mo = None -> node_facts segs ms mo (NWrite fd bs).
Proof.
  intros ms mo fd bs Hat Hminv Hh. exists (Z_to_bv 64 64). split; [exact (proj1 Hat)|].
  pose proof max_write_lt as (W1 & W2 & W3 & W4). pose proof Hat as (_ & _ & _ & _ & Hlen & _).
  split; [|split; [|split]].
  - intros eff mo' evs Hs. apply check_syscall_ok_iff in Hs. rewrite (write_check_spec _ _ _ _ _ Hat Hminv) in Hs.
    exact (proj1 (write_check_ok _ _ _ _ _ _ _ Hs)).
  - intros rsp mo' evs HP.
    destruct (write_check_complete fd (areg ms 11) bs rsp mo mo' evs ltac:(lia) HP) as (effk & Hck & Hst).
    exists effk. split; [exact Hst|]. apply check_syscall_ok_iff. rewrite (write_check_spec _ _ _ _ _ Hat Hminv). exact Hck.
  - intros Hs. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs.
    rewrite (write_check_spec _ _ _ _ _ Hat Hminv) in Hs. exact (write_check_no_unmodeled _ _ _ _ _ Hs).
  - intros rsp mo' evs (k & _ & _ & -> & _). auto.
Qed.

End PerNodeW.

(** The allocation nodes read through their checkers.  Since the forced-only port the node relation also
    says the outcome is not a spurious refusal of the node's input ([munmap] injects nothing, so its
    reading is unchanged). *)
Lemma nstep_brk_iff : forall req mo eff mo' evs,
  nstep (NBrk req) mo eff mo' evs <->
  (check_brk (Z_to_bv 64 req) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 214 [Z_to_bv 64 req]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_brk.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mmap_iff : forall addr len prot flags mo eff mo' evs,
  mmap_noreserve_b (Z_to_bv 64 flags) = false ->
  nstep (NMmap addr len prot flags) mo eff mo' evs <->
  (check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
              (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 222 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot; Z_to_bv 64 flags;
                           Z_to_bv 64 (-1); Z_to_bv 64 0]) mo eff).
Proof.
  intros until evs; intros Hnr. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mmap.
  split; [tauto|]. intros [H Hns].
  split; [exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ Hnr H)))| auto].
Qed.

(* at LPS munmap (215) has an injected arm in the alloc family
   (Run.v alloc_mark_sysnos_dispatched, munmap_budget_refused_b), so under alloc_forced_cfg its node
   relation carries the not-spurious conjunct like brk / mmap / mprotect (the donor's shape, simdjson
   l.2237-2244). *)
Lemma nstep_munmap_iff : forall addr len mo eff mo' evs,
  nstep (NMunmap addr len) mo eff mo' evs <->
  (check_munmap (Z_to_bv 64 addr) (Z_to_bv 64 len) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 addr; Z_to_bv 64 len]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_munmap.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mprotect_iff : forall addr len prot mo eff mo' evs,
  nstep (NMprotect addr len prot) mo eff mo' evs <->
  (check_mprotect (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 226 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 prot]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_mprotect.
  split; [tauto|]. intros [H Hns]. split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))| auto].
Qed.

Lemma nstep_mm_vm_only : forall n mo eff mo' evs,
  match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
  nstep n mo eff mo' evs -> vm_only mo mo' /\ evs = [] /\ eff_copyins eff = [].
Proof.
  intros n mo eff mo' evs Hn H. destruct n; try contradiction.
  - apply nstep_brk_iff in H. destruct H as [H _]. eapply check_brk_shape; exact H.
  - apply nstep_mmap_iff in H; [|exact Hn]. destruct H as [H _]. eapply check_mmap_shape; [exact Hn| exact H].
  - apply nstep_munmap_iff in H. destruct H as [H _]. eapply check_munmap_shape; exact H.
  - apply nstep_mprotect_iff in H. destruct H as [H _]. eapply check_mprotect_shape; exact H.
Qed.

(* the two lemmas take the decline as a premise, as the donor's do (simdjson 
   l.2297-2307); a NULL-hint caller discharges it with [place_declined_b_null]. *)
Lemma nsafe_mmap_rw : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

Lemma nsafe_mmap_none : forall addr len mo,
  place_declined_b (m_kernel mo) (m_vmmaps mo) (Z_to_bv 64 addr)
    (page_round_up_Z (bv_unsigned (Z_to_bv 64 len))) = false ->
  nsafe (NMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof.
  intros addr len mo Hdecl. cbn [nsafe]. split; [|intros _; exact Hdecl].
  unfold mmap_safe_b. destruct (w_is0 (Z_to_bv 64 len)); reflexivity.
Qed.

(* the NULL-hint forms, which is what zlib's and musl's calls are. *)
Lemma nsafe_mmap_rw_null : forall len mo,
  nsafe (NMmap 0 len (PROT_READ + PROT_WRITE) (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_rw. apply place_declined_b_null. Qed.

Lemma nsafe_mmap_none_null : forall len mo,
  nsafe (NMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANONYMOUS)) mo.
Proof. intros len mo. apply nsafe_mmap_none. apply place_declined_b_null. Qed.

Lemma alloc_fd_range : forall mo,
  minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096.
Proof.
  intros mo (M0 & M1 & M2 & _) Hfree. pose proof (alloc_fd_le (m_fds mo)) as Hle.
  set (fd := alloc_fd (m_fds mo)) in *.
  assert (H : forall z e, fd_lookup (m_fds mo) (Z_to_bv 64 z) = Some e -> 0 <= z < 2^64 -> bv_unsigned fd <> z).
  { intros z e Hz Hr E. rewrite <- (Z_to_bv_bv_unsigned fd), E in Hfree. congruence. }
  pose proof (H 0 _ M0 ltac:(lia)). pose proof (H 1 _ M1 ltac:(lia)). pose proof (H 2 _ M2 ltac:(lia)).
  pose proof (bv_unsigned_in_range 64 fd). lia.
Qed.

(*            the donor's [openf_facts] / [unlinkat_facts] (GzH/GzioNodesFO names them); [nsafe] is False
   for these nodes in this hub, so they hold vacuously. *)
Section PerNodeF.
Variable segs : list Segment.

Lemma openf_facts : forall ms mo path fl,
  at_node segs (NOpenF path fl) ms -> minv mo -> m_halted mo = None -> nsafe (NOpenF path fl) mo ->
  node_facts segs ms mo (NOpenF path fl).
Proof. intros ms mo path fl _ _ _ Hs. exact (False_ind _ Hs). Qed.

Lemma unlinkat_facts : forall ms mo path rmdir,
  at_node segs (NUnlinkat path rmdir) ms -> minv mo -> m_halted mo = None -> nsafe (NUnlinkat path rmdir) mo ->
  node_facts segs ms mo (NUnlinkat path rmdir).
Proof. intros ms mo path rmdir _ _ _ Hs. exact (False_ind _ Hs). Qed.

End PerNodeF.

Definition no_noreserve (n : node) : Prop :=
  match n with NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false
             | NOpenF _ _ | NWriteF _ _ | NLseek _ _ _ | NFcntl _ | NUnlinkat _ _ | NCloseNeg | NWriteR _ _ | NMadvise _ _ _ => False | _ => True end.

Lemma minv_preserved_gen : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> no_noreserve n ->
  (forall p, n = NOpenR p -> p <> [] -> (length p < path_max)%nat -> res_modeled (ores_of 0 mo p)) ->
  nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe Hop H.
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_halted mo' = None /\ minv mo').
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    split; [destruct Hv as (_ & _ & -> & _); exact Hh | eapply minv_vm_only; eassumption]. }
  destruct n; cbn [nstep] in H; try exact (False_ind _ Hsafe).
  - destruct H as (-> & _); auto.
  - destruct H as [_ H]. exact (open_rel_minv mo path eff mo' Hminv Hh H).
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|s|pi pw|rd wr|rd wr|si sside sst|ectx|fam]|] eqn:Hlk; try contradiction.
    + destruct (rw_pos_einvalb off count); [destruct H as [_ ->]; auto|]. destruct H as [_ ->].
      split; [exact Hh|]. eapply minv_update_file; eassumption.
    + destruct H as [_ ->]. auto.
    + destruct H as [_ ->]. auto.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; [|auto].
    split; [exact Hh|]. apply minv_remove; assumption.
  - destruct H as (_ & _ & ->); auto.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; auto.
    split; [exact Hh|]. apply minv_with_tid; assumption.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hsafe.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
  - destruct H as (e & _ & H). destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id & sp & ->)].
    + auto.
    + split; [exact Hh|]. apply minv_statpin. exact Hminv.
  - destruct H as (_ & -> & _). auto.
  - (*           h6a: NOpenR, minigzip p5h1's NOpen case *)
    destruct H as [_ H]. destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
    + apply orel0x_plain in H; [|exact Hne|exact Hl].
      exact (orel0_minv path mo eff mo' Hminv Hh (Hop path eq_refl Hne Hl) H).
    + destruct (orel0x_short path mo eff mo' Hs H) as [-> _]. auto.
  - (*        (nw1): NWrite *) destruct H as (k & _ & _ & -> & _). auto.
Qed.

Lemma nsafe_no_noreserve : forall n mo, nsafe n mo -> no_noreserve n.
Proof.
  intros n mo H. destruct n; cbn [nsafe no_noreserve] in H |- *;
    first [exact I | exact (False_ind _ H) | eapply mmap_safe_noreserve; exact (proj1 H)].
Qed.

(*           h6a: minigzip p5h1's nsafe_open_modeled, the node renamed *)
Lemma nsafe_openr_modeled : forall p mo, nsafe (NOpenR p) mo -> p <> [] -> (length p < path_max)%nat ->
  res_modeled (ores_of 0 mo p).
Proof.
  intros p mo Hs Hne Hl. cbn [nsafe] in Hs.
  destruct Hs as [[Hs|Hs] | (_ & _ & _ & Hs & _)]; [congruence| lia| exact Hs].
Qed.

Lemma minv_preserved : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nsafe n mo -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hminv Hh Hsafe H.
  apply (minv_preserved_gen n mo eff mo' evs Hminv Hh (nsafe_no_noreserve n mo Hsafe)); [|exact H].
  intros p -> Hne Hl. exact (nsafe_openr_modeled p mo Hsafe Hne Hl).
Qed.

(* no node step changes the kernel build (the malloc ledger reads it
   through the vDSO pair). Same case split as minv_preserved_gen. *)
Lemma nstep_kernel : forall n mo eff mo' evs,
  nsafe n mo -> nstep n mo eff mo' evs -> m_kernel mo' = m_kernel mo.
Proof.
  intros n mo eff mo' evs Hsafe H. pose proof (nsafe_no_noreserve n mo Hsafe) as Hnr.
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_kernel mo' = m_kernel mo).
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    exact (proj1 (vm_only_vdso _ _ Hv)). }
  destruct n; cbn [nstep] in H; try exact (False_ind _ Hsafe).
  - destruct H as (-> & _); reflexivity.
  - destruct H as [_ H]. destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|].
    unfold resolved_rel in Hr.
    destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      try contradiction; try (destruct Hr as [_ ->]; reflexivity).
    all: destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity.
  - destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|s|pi pw|rd wr|rd wr|si sside sst|ectx|fam]|] eqn:Hlk; try contradiction.
    + destruct (rw_pos_einvalb off count); destruct H as [_ ->]; reflexivity.
    + destruct H as [_ ->]. reflexivity.
    + destruct H as [_ ->]. reflexivity.
  - destruct H as (_ & Hfd & H). destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity.
  - destruct H as (_ & _ & ->); reflexivity.
  - destruct H as (_ & t & _ & Ht). destruct (m_tid mo); destruct Ht as [Hr ->]; reflexivity.
  - destruct H.
  - apply (Hmm (NBrk req) I). cbn [nstep]. exact H.
  - apply (Hmm (NMmap addr len prot flags)); [| cbn [nstep]; exact H]. exact Hnr.
  - apply (Hmm (NMunmap addr len) I). cbn [nstep]. exact H.
  - apply (Hmm (NMprotect addr len prot) I). cbn [nstep]. exact H.
  - destruct H as (e & _ & H). destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id & sp & ->)]; reflexivity.
  - destruct H as (_ & -> & _). reflexivity.
  - (*           h6a: NOpenR *)
    destruct H as [_ H]. destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
    + apply orel0x_plain in H; [|exact Hne|exact Hl].
      destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|].
      unfold oarm_rel in Hr. rewrite Z.eqb_refl in Hr.
      destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
        cbn [resolved_rel] in Hr; try contradiction; try (destruct Hr as [_ ->]; reflexivity).
      all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity.
    + destruct (orel0x_short path mo eff mo' Hs H) as [-> _]. reflexivity.
  - (*        (nw1): NWrite *) destruct H as (k & _ & _ & -> & _). reflexivity.
Qed.

(** The non-allocation nodes' syscalls are not filtered under the forced-only configuration: none is an
    injecting arm except [openat], whose family (fs) stays may-fail. *)
Lemma nonalloc_family_on : forall segs n ms x8,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> ms_svc_pending ms = Some x8 ->
  injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false.
Proof.
  intros segs n ms x8 Hn Hat Hsvc. unfold injected_family_off. rewrite in_sysno_si.
  destruct n; try contradiction; cbn [at_node] in Hat;
    first [ rewrite (proj1 Hat) in Hsvc | rewrite Hat in Hsvc ]; injection Hsvc as <-; reflexivity.
Qed.

Lemma nonalloc_facts_fo : forall segs n ms mo,
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ | NMadvise _ _ _ | NExit _ => False | _ => True end ->
  at_node segs n ms -> node_facts segs ms mo n -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hn Hat Hf. apply node_facts_fo_of_node_facts; [| exact Hf].
  intros x8 Hsvc. exact (nonalloc_family_on segs n ms x8 Hn Hat Hsvc).
Qed.

Lemma all_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo -> node_facts_fo segs ms mo n.
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe. destruct n; try contradiction; try exact (False_ind _ Hsafe).
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply writev_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply open_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply read_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply close_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply ioctl_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply set_tid_facts; assumption].
  - apply brk_facts; assumption.
  - apply mmap_facts; assumption.
  - apply munmap_facts; assumption.
  - apply mprotect_facts; assumption.
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply fstat_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply getcwd_facts; assumption].
  - refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply open_r_facts; assumption].
  -                    refine (nonalloc_facts_fo segs _ ms mo _ Hat _); [exact I | apply write_facts; assumption].
Qed.

Definition exit_code (c : Z) : word := bv_and (Z_to_bv 64 c) (Z_to_bv 64 255).

Lemma exit_node_facts_fo : forall segs ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (Fs.fs_observe (m_fs mo))])
  /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) [ExitEv (exit_code c) (Fs.fs_observe (m_fs mo))]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros segs ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs alloc_forced_cfg ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts : forall segs n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep n mo eff mo' evs).
Proof.
  intros segs n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_cfg segs ms mo n (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

(** The node relation is sound and complete for the FILTERED step relation at the zlib re-issue's
    configuration (memory forced-only); it replaces the unfiltered [nodes_sound] of the patch-04 tree. *)
Theorem nodes_sound_fo : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | | | | | | | | | | | | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | | | | | | | | | | | | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_fo segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.

(** Forced-only port: a refusal outcome of an allocation node, beside a non-refusal outcome of the same
    input, is not a node step — the node relation removes it as a spurious refusal.  This is the one fact
    the patch-04 proofs read off the patched errno lists ([mmap_errnos_when] of a [*_refusable] test);
    each use supplies the non-refusal outcome (the GRANT) of its arm. *)
Lemma nstep_refusal_no_grant : forall n i mo eff mo' evs eff2 mo2 evs2,
  node_input n = Some i -> nstep n mo eff mo' evs ->
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i mo (eff_ret eff) = true ->
  syscall_spec i mo (Ok eff2 mo2 evs2) -> refusal_b i mo (eff_ret eff2) = false -> False.
Proof.
  intros n i mo eff mo' evs eff2 mo2 evs2 Hi Hst Hoff Hr Hs2 Hnr2.
  destruct n; cbn [node_input] in Hi; try discriminate; injection Hi as <-; cbn [nstep node_input] in Hst;
    destruct Hst as (_ & _ & Hns);
    apply Hns; (split; [exact Hoff|]); (split; [exact Hr|]); exists eff2, mo2, evs2; split; assumption.
Qed.
