(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from proofs/omx-clap-core/fuzz_preset/lib/Reusable/YjMemnormMainB.v, with its module paths changed; 6 of its 37 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 as omx-clap-core/fuzz_preset's copy of this file (the hand-off state of the run's own CONFIG_RSEQ flag from B/YB01r.v; the start-up invariant, argH0, E0 and wrap_mem at the revision's launch input and mmap base); internal commit ids in comments replaced by public commits or removed. *)
(* CARRIED from fuzz_preset proofs/omx-clap-core/fuzz_preset/lib/Reusable/YjMemnormMainB.v, sha256 5195e792978c4c6601fdafd5659863b0b539cc202f657ec0b4891db4e214665e.
   Changes: the module prefixes OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib ->
   OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib (4 occurrences) and OSSVerify.omx_clap_core.fuzz_preset.images ->
   OSSVerify.plugin_hostd.fuzz_reply.images (1 occurrence); the image-B modules YD1v, YB12, YB1h, YB13, YB01, YF0m,
   YD1g, YD2i, YD1d, YD1e and YD1f are required from lib.B (fuzz_reply keeps image B's start-up there, fuzz_preset in
   lib/Reusable), so the Require Import list is split by directory in the same order, as in lib/B/YD1f.v; and the two
   licence lines removed. The body is otherwise unchanged. *)
(* Theorem Labs, 2026-10: fuzz_preset, route R1 (a Theorem Labs lane) at main, image B (asan-ubsan, pin sha256
   f8f98a95bc52...): the twin of lib/A/AjMemnormMainA.v over image B's names. The walk's own mem at main is the
   UNRESTRICTED overlay FULL: tfib_AR_init (YD1f.v:257-269) concludes `AR TSEGS B ly init_state (YD2i.W1 ...) FULL model`,
   and every program text's fpre / afn_pre_x (YCbqG.v:193) takes ARx ... W regs mem at that position. The hidden set
   w_H W is applied only when a walk READS (YG0n.aview segs (w_H W) mem := mbyte segs (mrestrict (w_H W) mem),
   YG0n.v:18-19); it is never part of mem. So the fact here is memnorm of FULL itself: the walks' aj_memnorm entry law
   (aj_memnorm m := Lib.Mem.mem_inv segs m /\ MemNorm.task_mem segs m, the body of YAjMemnorm.memnorm). It is
   YA0j.ho_memnorm, from the start-up invariant YA02.SINV0 through YA02.SINV0_mn, converted by YAkMemnormJ.memnorm_kit_j.
   The restricted form, where a runner segment needs it, follows by YAkMemnorm.memnorm_mrestrict at that segment
   (YSRrMemnorm), not here. A leaf: it requires YAjMemnorm.v (and so lib/Lib/LiaTwx2.v), which no kit file may.
   rule 24: no function proved. rule 24: proves no function (kind: segment lemma). *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import AsanUbsan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YD1v.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK11 YP09 YK00 YK04 YA0i YA0n YK0g YK0c YK0d YK0e YK0f YK09 YA01 YA0c YA0e YA0d YA02 YA0j.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB12 YB1h YB13 YB01r.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YG00 YG01 YG0f YG0v YG0n YG0r YG0b.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YF0m.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YM05 YD1h.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YD1g YD2i YD1d YD1e YD1f.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YAkMemnorm YAjMemnorm YAkMemnormJ.
Import ListNotations.
Import AX2. Import AX2B. Import AX2S. Import APC. Import APG. Import APSG.
Open Scope Z_scope.
Section c. Context {fx : YK11.FPState}.
Theorem tfib_memnorm_at_main_B : forall (B : asyms) (HB : TfibSyms B) (sp : word) (rdraw : EntryDraw) (brk mbase : word) (inp : ProcInput)
(Hsp : valid_sp sp) (Hva : valid_argv (in_argv inp)),
valid_envp (in_envp inp) -> entry_stack_fits sp (in_argv inp) (in_envp inp) ->
forall (h : nat) (ch : acs) (E : env) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model),
HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch ->
cs_ok TSEGS TFIB YA02.LIMIT (YA02.TOP sp)
(YA02.SINV0 TSEGS TPH sp rdraw brk mbase
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)
  AsanUbsan.M.init_pc)
(YA02.argH0 sp rdraw
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) (in_fs inp) E ch R FULL model ->
(forall n, (n < NX0G)%nat -> ev E n = ev (YA02.E0 sp rdraw brk
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) n) ->
(forall a, YA02.argH0 sp rdraw
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp) E a = true ->
FULL a = wrap_mem inp mbase TPH (Z_to_bv 64 (Z.of_N AsanUbsan.M.init_pc)) sp rdraw a) ->
forall {rc : YM05.RunCeil}, YM05.ceil_of_top (bv_unsigned sp - stack_max_size) ->
YAjMemnorm.memnorm TSEGS FULL.
Proof.
intros B HB sp rdraw brk mbase inp Hsp Hva Hve Hfit h ch E R FULL model Hch HC HE HM rc Hceil.
apply YAkMemnormJ.memnorm_kit_j.
eapply ho_memnorm; [exact (YA02.SINV0_mn TSEGS TPH sp rdraw brk mbase
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)
  AsanUbsan.M.init_pc) | exact HC].
Qed.
End c.
