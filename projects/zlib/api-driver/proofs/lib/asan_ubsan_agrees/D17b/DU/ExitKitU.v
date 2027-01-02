(*         (Part D,           ;             's exit-kit ruling                         ): the libc exit cells that
   DU/Exit.exit_spec needs and that MemInvUc does not carry: the arm_stmtUx premise [exit_kitU] (unit-d's ArmStmtU r2
   Requires this file, so it must not Require ArmStmtU or anything above it).
   The cells are those of RDriver_ctx.pat_exit_intro, the spine's own way to exit_spec: RSTAT at some tid (builtin_tls's
   tid, exit_lock = 0, the fini GOT / array, __finalized = 0, ofl_head = 0, dummy_file = 0, __stdout_used,
   __stderr_used, main's stderr GOT pair) and the stderr FILE. exit_spec's two other cell premises, the __libc head and
   the canary cells, are allocator statics (ralloc_static, inside ulib_w, so presU does not keep them). They come from
   RHEAP, which MemInvUc carries (RDriver_kit.RHEAP_libc_head / RHEAP_ssp), as in pat_exit_intro. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg StdioFiles RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_ctx.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the premise *)
Definition exit_kitU (m : word -> option byte) : Prop :=
  (exists tid, 0 < tid < 4194304 /\ RDriver_ctx.RSTAT tid m) /\ stderr_file m.

(** the byte addresses it reads *)
Definition exit_kit_cellsU (a : Z) : Prop := RDriver_ctx.rstat_addr a \/ RDriver_ctx.stderr_addr a.

Lemma stderr_file_magree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, RDriver_ctx.stderr_addr a -> P a) -> stderr_file m -> stderr_file m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & H). exists flags, mode, e, wend, tail.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold RDriver_ctx.stderr_addr. cbn in Ha. lia.
Qed.

(** the frame law, in DrvAgree's [magree] form (equal bytes and kept writability on the cells): what presU, and
    munch + wmono through [magree_of_munch], give *)
Lemma exit_kitU_frame : forall m m', exit_kitU m -> magree psegs exit_kit_cellsU m m' -> exit_kitU m'.
Proof.
  intros m m' [(tid & TR & RS) SE] AG. split; [exists tid; split; [exact TR|]|].
  - eapply (RDriver_ctx.RSTAT_agree tid _ m m' AG); [| exact RS]. intros a Ha. left. exact Ha.
  - eapply (stderr_file_magree _ m m' AG); [| exact SE]. intros a Ha. right. exact Ha.
Qed.

Lemma exit_kitU_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, exit_kit_cellsU a -> outside W a) ->
  exit_kitU m -> exit_kitU m'.
Proof.
  intros W m m' MU WM HW K. apply (exit_kitU_frame m m' K).
  intros a Ha HC. exact (magree_of_munch psegs W m m' MU WM a Ha (HW a HC)).
Qed.

(** where the cells lie, over plain addresses: image data below img_hi, apart from the library-writable statics (dsl.c's
    statics [d_fa_n, d_environ), the allocator's, the stdout FILE and its buffer): ArmStmtU's ulib_w, unfolded *)
Lemma exit_kit_cells_img : forall a, exit_kit_cellsU a ->
  AddrU.seg2_lo <= a < AddrU.img_hi /\ ~ (AddrU.d_fa_n <= a < AddrU.d_environ) /\ ~ ralloc_static a
  /\ ~ (RSTDOUT <= a < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Proof.
  intros a [Ha|Ha]; unfold RDriver_ctx.rstat_addr, RDriver_ctx.stderr_addr in Ha;
    unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
Qed.
