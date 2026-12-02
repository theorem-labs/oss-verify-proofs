(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import TrapK TrapKR MuslOpenGB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation open_ignored_flags := LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags.

(* ------------------------------------------------------------------------- *)
(* Flag words, bytes, answers                                                *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_words : forall md cl ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  In (gz_oflag md cl ex nb) GZ_OPEN_WORDS.
Proof.
  intros md cl ex nb Hmd. destruct Hmd as [-> | [-> | ->]]; destruct cl, ex, nb; vm_compute;
    repeat (first [ left; reflexivity | right ]).
Qed.

Lemma gz_words_range : forall fl, In fl GZ_OPEN_WORDS -> 0 <= fl < 2 ^ 32.
Proof. intros fl H. cbn [GZ_OPEN_WORDS In] in H. repeat destruct H as [<- | H]; [ .. | contradiction ]; lia. Qed.

Lemma gz_words_lf : forall fl, In fl GZ_OPEN_WORDS -> Z.lor fl O_LARGEFILE = fl.
Proof. intros fl H. cbn [GZ_OPEN_WORDS In] in H. repeat destruct H as [<- | H]; [ .. | contradiction ]; reflexivity. Qed.

Lemma gz_bytes_bytes_of : forall path, gz_bytes (path ++ [0]) = bytes_of path ++ [Z_to_bv 8 0].
Proof. intros path. unfold gz_bytes, bytes_of. rewrite map_app. reflexivity. Qed.

Lemma bytes_of_nz : forall path, Forall (fun c => 0 < c < 256) path -> ~ In (Z_to_bv 8 0) (bytes_of path).
Proof.
  intros path F H. unfold bytes_of in H. apply in_map_iff in H as (c & Ec & Hc).
  rewrite Forall_forall in F. specialize (F c Hc).
  apply (f_equal bv_unsigned) in Ec. rewrite !Z_to_bv_unsigned in Ec. unfold bv_wrap, bv_modulus in Ec.
  change (2 ^ Z.of_N 8) with 256 in Ec. rewrite Z.mod_small in Ec by lia. rewrite Z.mod_0_l in Ec by lia. lia.
Qed.

(** An open node's step: a plain return with no event. *)
Lemma open_node_shape : forall p fl mo rsp mo1, nstep (open_node p fl) mo rsp mo1 [] -> exists r, rsp = mkEffect r [] [].
Proof.
  intros p fl mo rsp mo1 H. unfold open_node in H. destruct (Z.ldiff fl open_ignored_flags =? 0).
  - destruct (open_nstep_shape _ _ _ _ H) as (E & _). exact E.
  - cbn [nstep] in H. destruct (wcreate_res_ok_shape _ _ _ _ _ _ H) as (_ & E & _). exact E.
Qed.

(** An fd from openat: below 2^31, and in the fd range c_open's fcntl needs. *)
Lemma fd_ok_range : forall v, 3 <= v <= 4096 -> fd_rangeb v = true.
Proof. intros v Hv. unfold fd_rangeb. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. Qed.

(** A byte inside the owned blocks' footprint is in one of them (the ASan tree's GzWriteB has the same lemma, [outside_fp_in_w]). *)
Lemma outside_fp_in_o : forall (O : list (gptr * Z)) a, ~ outside (fp_of gaddr O) a ->
  exists pn, In pn O /\ gaddr (fst pn) <= a < gaddr (fst pn) + snd pn.
Proof.
  induction O as [|[q k] O IH]; intros a H; cbn [fp_of map fst snd outside] in H.
  - exfalso. exact (H I).
  - destruct (Z_le_dec (gaddr q) a) as [H1|H1]; [destruct (Z_lt_dec a (gaddr q + k)) as [H2|H2]|].
    + exists (q, k). split; [left; reflexivity | cbn; lia].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
    + destruct (IH a) as (pn & Hin & Hp); [intros Ho; apply H; split; [lia | exact Ho]|].
      exists pn. split; [right; exact Hin | exact Hp].
Qed.

(** open's machine state at its openat trap ([openG_walkA]'s end). *)
Definition og_svc (fl usp P : Z) (gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m5 : mem) : machine_state :=
  MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz P) t1 t2 (wz fl) (wz D_iface.SSP_GUARD)
             (wz (-100)) (wz P) (wz fl) (wz (omode fl)) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs).

Lemma og_svc_regs : forall fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5,
  let ms := og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 in
  ms_svc_pending ms = Some (wz 56) /\ areg ms 10 = wz (-100) /\ areg ms 11 = wz P /\ areg ms 12 = wz fl
  /\ ms_rom ms = seg_rom bsegs /\ ms_mem ms = m5.
Proof. intros. repeat split; reflexivity. Qed.

(** The trap's node at a gz word, from the path's bytes. *)
Lemma og_at_node : forall fl usp P path gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5,
  In fl GZ_OPEN_WORDS -> 0 <= P < 2 ^ 64 ->
  (* the name's end below TASK_SIZE: the conjunct Lib/Nodes' at_node appends to its NOpen / NOpenF arms
     (the linux-process-semantics model); the users supply it from their own stack facts *)
  P + Z.of_nat (length path) < 0x800000000000 -> cstr bsegs m5 P path ->
  at_node bsegs (open_node (bytes_of path) fl)
    (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5).
Proof.
  intros until m5. intros Hfl HP HN [BA FA].
  destruct (og_svc_regs fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5)
    as (Hsvc & Ha0 & Ha1 & Ha2 & Hrom & Hmem).
  pose proof (gz_words_range fl Hfl) as Rfl.
  assert (Hb : bytes_at bsegs (ms_mem (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5))
                 (bv_unsigned (areg (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5) 11))
                 (bytes_of path ++ [Z_to_bv 8 0])).
  { rewrite Hmem, Ha1, unsigned_lit by lia. rewrite <- gz_bytes_bytes_of. exact BA. }
  assert (Hn : bv_unsigned (areg (og_svc fl usp P gp tp t1 t2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m5) 11)
                 + Z.of_nat (length (bytes_of path)) < 0x800000000000).
  { rewrite Ha1, unsigned_lit by lia. unfold bytes_of. rewrite length_map. exact HN. }
  unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:Hrd.
  - split; [exact Hsvc|]. split; [exact Ha0|].
    split; [rewrite Ha2, unsigned_lit by lia; apply Z.eqb_eq; exact Hrd|].
    split; [exact (bytes_of_nz path FA)|]. split; [exact Hrom|]. split; [exact Hb | exact Hn].
  - split; [exact Hsvc|]. split; [exact Ha0|]. split; [exact Ha2|].
    split; [exact (bytes_of_nz path FA)|]. split; [exact Hrom|]. split; [exact Hb | exact Hn].
Qed.

Lemma pc_b3d58 : (Z_to_bv 64 0xb8598 + Z_to_bv 64 4)%bv = Z_to_bv 64 0xb859c.
Proof. apply lit_add_lit. Qed.

(** fcntl(fd, F_SETFD, _)'s answers: a plain return with no event. *)
Lemma fcntl_node_shape : forall fd mo rsp mo1, nstep (NFcntl fd) mo rsp mo1 [] -> exists r, rsp = mkEffect r [] [].
Proof.
  intros fd mo rsp mo1 H. cbn [nstep] in H. destruct H as (_ & _ & ->).
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); eexists; reflexivity.
Qed.
