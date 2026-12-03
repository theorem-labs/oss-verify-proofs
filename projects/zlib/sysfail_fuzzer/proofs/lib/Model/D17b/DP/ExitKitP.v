(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require Import DPImg StdioFiles RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require RDriver_ctx RDriver_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition exit_kitP (m : word -> option byte) : Prop :=
  (exists tid, 0 < tid < 4194304 /\ RDriver_ctx.RSTAT tid m) /\ stderr_file m.

 
Definition exit_kit_cellsP (a : Z) : Prop := RDriver_ctx.rstat_addr a \/ RDriver_ctx.stderr_addr a.

Lemma stderr_file_magreeP : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, RDriver_ctx.stderr_addr a -> P a) -> stderr_file m -> stderr_file m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & H). exists flags, mode, e, wend, tail.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold RDriver_ctx.stderr_addr. cbn in Ha. lia.
Qed.

 
Lemma exit_kitP_frame : forall m m', exit_kitP m -> magree psegs exit_kit_cellsP m m' -> exit_kitP m'.
Proof.
  intros m m' [(tid & TR & RS) SE] AG. split; [exists tid; split; [exact TR|]|].
  - eapply (RDriver_ctx.RSTAT_agree tid _ m m' AG); [| exact RS]. intros a Ha. left. exact Ha.
  - eapply (stderr_file_magreeP _ m m' AG); [| exact SE]. intros a Ha. right. exact Ha.
Qed.

Lemma exit_kitP_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, exit_kit_cellsP a -> outside W a) ->
  exit_kitP m -> exit_kitP m'.
Proof.
  intros W m m' MU WM HW K. apply (exit_kitP_frame m m' K).
  intros a Ha HC. exact (magree_of_munch psegs W m m' MU WM a Ha (HW a HC)).
Qed.

 
Lemma exit_kit_cells_imgP : forall a, exit_kit_cellsP a ->
  RDriver_iface.PRELRO_LO <= a < AddrP.img_hi /\ ~ (RDriver_iface.PLIB_W_LO <= a < RDriver_iface.PLIB_W_HI) /\ ~ ralloc_static a
  /\ ~ (RSTDOUT <= a < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Proof.
  intros a [Ha|Ha]; unfold RDriver_ctx.rstat_addr, RDriver_ctx.stderr_addr in Ha;
    unfold RDriver_iface.PRELRO_LO, RDriver_iface.PLIB_W_LO, RDriver_iface.PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
Qed.
