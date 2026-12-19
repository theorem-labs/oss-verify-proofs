(** * MgU.GzInst.GzErrnoWU — zlib 1.4's errno laws at minigzip's UBSan instance MU (S6, 2026-11-13; a PROPOSAL for
      S3's tree: the MU twin of S1's plain GzInst/GzErrnoW, same proofs at MU's GzEnv / GzEnvW)

    zlib 1.4's gz_load and gz_comp store 0 into errno before each read / write and read it back after: every 1.4 MU
    walk (GzU/UGzComp, GzU/UGzCompE, MgU/GzR/PAvail ..) takes GzU/UErrno14's laws as section hypotheses, to be proved
    ONCE at the instance.  Here they are, for minigzip at MU:
    - [gU_errno_cell] / [gU_errno_write] at MU's [genv] / [gframe] (the errno cell is [genv]'s own; tp is the
      image's RATP);
    - [gWU_errno_cell] / [gWU_errno_write] at the W triple ([genvW] = [genv] at the cleaned ghost + the locale cell);
    - [gWU_errno_ptr]: UBSan's checks of __errno_location's result: tp above 164 and 4-aligned;
    - [gWU_errno_at]: MU's GzBridgesRW [errno_atW] is the word in errno's cell (RERRNO = RATP - 164).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzMem GzBrLib GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ErrnoWU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** errno's cell (tp - 164) at [genv]: it exists, lies apart from the free stack and from every owned block (tp is
    the image's RATP, below GLOBALS_TOP <= lo). *)
Lemma gU_errno_cell : UErrno14.errno_cell_lawU gaddr genv.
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

(** Writes in the free stack, the owned blocks and errno's cell keep [genv] and frame the caller with nothing. *)
Lemma gU_errno_write : UErrno14.errno_write_lawU gaddr genv gframe.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI' ERR'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e with (s' := s);
      [exact E| exact MU| exact WM| exact MI'| | | | lia| lia| exact ERR'| reflexivity| apply ghost_keep_eq; reflexivity].
    + constructor; [left; cbn [fst]; exact LOC|]. constructor.
      * right; left. cbn [fst snd]. rewrite TPr.
        unfold RATP, RERRNO, MgU.MallocP.RMallocRep.RLIBC, RCTX, RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP. lia.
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

(** The same at the W triple. *)
Lemma gWU_errno_cell : UErrno14.errno_cell_lawU gaddr genvW.
Proof. intros c s m O sp tp lo [E _]. exact (gU_errno_cell c (gclean s) m O sp tp lo E). Qed.

Lemma gWU_errno_write : UErrno14.errno_write_lawU gaddr genvW gframeW.
Proof.
  intros c s m m' O sp sp' tp lo [E L] Hsp MU WM MI' ERR'.
  destruct (gU_errno_write c (gclean s) m m' O sp sp' tp lo E Hsp MU WM MI' ERR') as [E' F'].
  split.
  - split; [exact E'|].
    (* the locale cell lies outside the free stack, errno's cell and every owned block *)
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

(** UBSan's checks of __errno_location's result (NULL, 4-alignment): tp is the image's RATP. *)
Lemma gWU_errno_ptr : UErrno14.errno_ptr_lawU genvW.
Proof.
  intros c s m O sp tp lo [E _].
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _).
  rewrite TP, unsigned_lit by (unfold RATP; lia). unfold RATP. split; [lia| reflexivity].
Qed.

(** MU's GzBridgesRW [errno_atW] is the word in errno's cell. *)
Lemma gWU_errno_at : UErrno14.errno_at_lawU genvW GzBridgesRW.errno_atW.
Proof.
  intros c s m O sp tp lo e [E _] H. unfold GzBridgesRW.errno_atW in H.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TP & _).
  replace (bv_unsigned tp + -164) with RERRNO; [exact H|].
  rewrite TP, unsigned_lit by (unfold RATP; lia). unfold RERRNO, RATP. reflexivity.
Qed.

End ErrnoWU.
