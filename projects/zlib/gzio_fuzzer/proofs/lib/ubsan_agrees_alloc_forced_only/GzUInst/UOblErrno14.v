(* SPDX-License-Identifier: MIT *)
(** * GzUInst.UOblErrno14 — the 1.4 read kit's image floor and errno laws at the U instance

    GzInst/GzOblRead's [gm_law_img] / [g_errno_cell] / [g_errno_write] (plain 1.4) at [usegs] and the U [genv]
    (GzUInst/UEnv, the 1.4 U bridge layer, whose [genv] holds errno's cell exactly as plain's does).  The 1.4 U read
    kit (GzU/UPAvailKit) takes [law_img] at 0x43000 (U's GLOBALS_TOP; the UBSan image ends at 0x42ca0) and
    GzU/UErrno14's two laws as section hypotheses; these discharge them for [genv]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UErrno14.
Import ListNotations.
Open Scope Z_scope.

Section Img.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The 1.4 U read kit's [law_img]: the stack's low bound at or above U's GLOBALS_TOP (0x43000). *)
Lemma uo_law_img43 : forall c s m O sp tp lo, genv c s m O sp tp lo -> 0x63000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. pose proof (g_lo_img c s m O sp tp lo E) as L. pose proof (g_sp_bound c s m O sp tp lo E).
  unfold GLOBALS_TOP in L. lia.
Qed.

(** zlib 1.4: errno's cell (tp - 164) at [genv]: it exists, lies apart from the free stack and from every owned
    block (tp is the image's RATP, below GLOBALS_TOP <= lo). *)
Lemma ug_errno_cell : UErrno14.errno_cell_lawU gaddr genv.
Proof.
  intros c s m O sp tp lo E.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & (errv & ERRC) & TP & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split; [exists errv; exact ERRC|].
  split; [rewrite TPr; unfold RATP; lia|].
  split; [rewrite TPr; unfold RATP, GLOBALS_TOP in *; lia|].
  apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
  rewrite TPr. unfold RATP, GLOBALS_TOP in *. lia.
Qed.

(** zlib 1.4: writes in the free stack, the owned blocks and errno's cell keep [genv] and frame the caller with
    nothing ([genv_munch_e], and [genv_sys]'s frame argument with the owned blocks added). *)
Lemma ug_errno_write : UErrno14.errno_write_lawU gaddr genv gframe.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI' ERR'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e with (s' := s);
      [exact E| exact MU| exact WM| exact MI'| | | | lia| lia| exact ERR'| reflexivity| apply ghost_keep_eq; reflexivity].
    + constructor; [left; cbn [fst]; exact LOC|]. constructor.
      * right; left. cbn [fst snd]. rewrite TPr.
        unfold RATP, RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      * apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). right; right.
        exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
    + intros a Ha. cbn [outside]. split; [| split].
      * unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * rewrite TPr. unfold RATP, RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
        destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
        unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
    + destruct (stk_split usegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
      exact (stk_wmono_g _ _ _ _ ST1 WM).
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_eq; reflexivity]]].
    intros a Ha Hk' _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia.
    pose proof (gkept_own c s m O sp tp lo a E Ha Hk') as (O1 & O2).
    cbn [outside]. split; [exact O1|]. split; [| exact O2].
    rewrite TPr. intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
    + unfold RATP, GLOBALS_TOP in *. lia.
    + destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
      unfold RATP, GLOBALS_TOP in *. lia.
    + unfold gstatic, RERRNO, RATP in *. lia.
Qed.
(** UBSan 1.4: __errno_location's result checks (non-NULL, 4-aligned): tp = RATP at [genv]. *)
Lemma ug_errno_ptr : UErrno14.errno_ptr_lawU genv.
Proof.
  intros c s m O sp tp lo E.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  rewrite TPr. unfold RATP. split; [lia| reflexivity].
Qed.
End Img.
