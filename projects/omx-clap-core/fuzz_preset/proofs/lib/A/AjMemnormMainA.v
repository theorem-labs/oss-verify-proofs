(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the input-owned, top-anchored launch stack; the start-up certificate per CONFIG_RSEQ flag with states computed in the build). *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: 1 line number in comments corrected. *)
(* Theorem Labs, 2026-10: fuzz_preset, route R1 (a Theorem Labs lane) at main, image A. The walk's own mem at main is the
   UNRESTRICTED overlay FULL: tfib_AR_init (AD1f.v:257-269) concludes `AR TSEGS B ly init_state (AD2i.W1 ...) FULL model`,
   and every text's fpre / afn_pre_x (PRH_Base.v:1004, YCbqG.v:360) takes ARx ... W regs mem at that position. The
   hidden set w_H W is applied only when a walk READS (YG0n.aview segs (w_H W) mem := mbyte segs (mrestrict (w_H W)
   mem), YG0n.v:18-19); it is never part of mem. So the fact here is memnorm of FULL itself: the walks' aj_memnorm entry
   law (aj_memnorm m := Lib.Mem.mem_inv segs m /\ MemNorm.task_mem segs m, the body of YAjMemnorm.memnorm). It is
   YA0j.ho_memnorm, from the start-up invariant YA02.SINV0 through YA02.SINV0_mn, converted by YAkMemnormJ.memnorm_kit_j.
   The restricted form, where a runner segment needs it, follows by YAkMemnorm.memnorm_mrestrict at that segment
   (YSRrMemnorm), not here. A leaf: it requires YAjMemnorm.v (and so lib/Lib/LiaTwx2.v), which no kit file may.
   rule 24: no function proved. rule 24: proves no function (kind: segment lemma). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.omx_clap_core.fuzz_preset.images Require Import Asan.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AD1v.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YP09 YK00 YK04 YA0i YA0n YK0g YK0c YK0d YK0e YK0f YK09 YA01 YA0c YA0e YA0d YA02 YA0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AB12 AB1h AB13 AB01r.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG01 YG0f YG0v YG0n YG0r YG0b.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AF0m.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05 YD1h.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A Require Import AD1g AD2i AD1d AD1e AD1f.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YAkMemnorm YAjMemnorm YAkMemnormJ.
Import ListNotations.
Import AX2. Import AX2B. Import AX2S. Import APC. Import APG. Import APSG.
Open Scope Z_scope.
Section c. Context {fx : YK11.FPState}.
Theorem tfib_memnorm_at_main : forall (B : asyms) (HB : TfibSyms B) (sp : word) (rdraw : EntryDraw) (brk mbase : word) (inp : ProcInput)
(Hsp : valid_sp sp) (Hva : valid_argv (in_argv inp)),
valid_envp (in_envp inp) -> entry_stack_fits sp (in_argv inp) (in_envp inp) ->
forall (h : nat) (ch : acs) (E : env) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model),
HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch ->
cs_ok TSEGS TFIB YA02.LIMIT (YA02.TOP sp)
(YA02.SINV0 TSEGS TPH sp rdraw brk mbase
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)
  Asan.M.init_pc)
(YA02.argH0 sp rdraw
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) (in_fs inp) E ch R FULL model ->
(forall n, (n < NX0G)%nat -> ev E n = ev (YA02.E0 sp rdraw brk
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) n) ->
(forall a, YA02.argH0 sp rdraw
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp) E a = true ->
FULL a = wrap_mem inp mbase TPH (Z_to_bv 64 (Z.of_N Asan.M.init_pc)) sp rdraw a) ->
forall {rc : YM05.RunCeil}, YM05.ceil_of_top (bv_unsigned sp - stack_max_size) ->
YAjMemnorm.memnorm TSEGS FULL.
Proof.
intros B HB sp rdraw brk mbase inp Hsp Hva Hve Hfit h ch E R FULL model Hch HC HE HM rc Hceil.
apply YAkMemnormJ.memnorm_kit_j.
eapply ho_memnorm; [exact (YA02.SINV0_mn TSEGS TPH sp rdraw brk mbase
  (in_argv inp) (in_envp inp) (in_image_fs inp) (in_stdin inp) (in_uid inp) (in_gid inp) (in_hwcap inp) (in_groups inp) (in_net inp) (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)
  Asan.M.init_pc) | exact HC].
Qed.
End c.
