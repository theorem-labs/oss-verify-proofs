(** * GzInst.GzErrnoW — zlib 1.4's errno laws at minigzip's instance (             S1, 2026-11-12)

    zlib 1.4's gz_load and gz_comp store 0 into errno before each read / write and read it back after
    ([GzP.GzErrno14]): every 1.4 walk of gz_avail, gz_comp, gz_zero, gz_write .. takes [errno_cell_law],
    [errno_write_law] and (the error arms) [errno_at_law] as section hypotheses, to be proved ONCE at the instance.
    Here they are, for minigzip:
    - [g_errno_cell] / [g_errno_write] at [genv] / [gframe]: gzio's GzInst/GzOblRead's two lemmas of 2026-11-08
      (       ), word for word (the errno cell is [genv]'s own; tp is the image's RATP);
    - [gW_errno_cell] / [gW_errno_write] at the W triple ([genvW] = [genv] at the cleaned ghost + the locale cell,
      which lies apart from errno's cell, the free stack and every owned block);
    - [gW_errno_at]: GzBridgesRW's [errno_atW] is the word in errno's cell (RERRNO = RATP - 164). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd Layout Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Import RMallocRep RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzEnv GzMem GzBridgesF GzBrLib GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzErrno14.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ErrnoW.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** errno's cell (tp - 164) at [genv]: it exists, lies apart from the free stack and from every owned block (tp is
    the image's RATP, below GLOBALS_TOP <= lo). *)
Lemma g_errno_cell : GzErrno14.errno_cell_law gaddr genv.
Proof.
  intros c s m O sp tp lo E.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & (errv & ERRC) & TP & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split; [exists errv; exact ERRC|].
  split; [rewrite TPr; unfold RATP; lia|].
  split; [rewrite TPr; unfold RATP, GLOBALS_TOP in *; lia|].
  apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
  rewrite TPr. unfold RATP in *. lia.
Qed.

(** Writes in the free stack, the owned blocks and errno's cell keep [genv] and frame the caller with nothing
    ([genv_munch_e], and [genv_sys]'s frame argument with the owned blocks added). *)
Lemma g_errno_write : GzErrno14.errno_write_law gaddr genv gframe.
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
    + destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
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

(** The same at the W triple. *)
Lemma gW_errno_cell : GzErrno14.errno_cell_law gaddr genvW.
Proof. intros c s m O sp tp lo [E _]. exact (g_errno_cell c (gclean s) m O sp tp lo E). Qed.

Lemma gW_errno_write : GzErrno14.errno_write_law gaddr genvW gframeW.
Proof.
  intros c s m m' O sp sp' tp lo [E L] Hsp MU WM MI' ERR'.
  destruct (g_errno_write c (gclean s) m m' O sp sp' tp lo E Hsp MU WM MI' ERR') as [E' F'].
  split.
  - split; [exact E'|].
    (* the locale cell lies outside the free stack, errno's cell and every owned block ([GzEnvW.loc_own]) *)
    unfold loc_cell in *.
    apply (rw_cells_agree_munch m m' LOCALE_CELL [C8 (wz GLOBAL_LOCALE)] _ L MU WM).
    intros a Ha. cbn [cells_size csize] in Ha.
    pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _ & TP & _).
    assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
    cbn [outside]. split; [unfold LOCALE_CELL, RATP, GLOBALS_TOP in *; lia|].
    split; [rewrite TPr; unfold LOCALE_CELL, RATP in *; lia|].
    apply (disjoint_outside _ LOCALE_CELL 8); [| lia].
    apply disjoint_from_Forall. apply Forall_forall. intros iv Hiv.
    destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
    destruct (genv_block c (gclean s) m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & K).
    unfold LOCALE_CELL, RATP in *. lia.
  - apply (gframeW_of c s s m m' sp [] F'); [reflexivity| reflexivity| exact (rd_keepW_refl s)].
Qed.

(** GzBridgesRW's [errno_atW] is the word in errno's cell. *)
Lemma gW_errno_at : GzErrno14.errno_at_law genvW GzBridgesRW.errno_atW.
Proof.
  intros c s m O sp tp lo e [E _] H. unfold GzBridgesRW.errno_atW in H.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _).
  replace (bv_unsigned tp + -164) with RERRNO; [exact H|].
  rewrite TP, unsigned_lit by (unfold RATP; lia). unfold RERRNO, RATP. reflexivity.
Qed.

End ErrnoW.
