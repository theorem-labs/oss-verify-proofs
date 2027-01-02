(*                      (              writer;                          ):                           = a CUT TWIN (   ) of the
   PLACED DUA r2 text                          md5                                 , by relabel_au r14 (                 , TOOLS         ) then a cut:
   it holds EXACTLY rw_cons, rw_at_eq, rw_of_cell8, rw_of_cell4, mapped_sub' (what AU ZiKillA1 uses, its .glob R lines), plus
   the two local items they need (the mem abbreviation and the helper lemma wr_at_of_mapped), statements and proofs word for
   word. The deflateSetDictionary walk asdA_body_ok (Section Proof) and evtF_of_mstepsF_mkR / rw_split1 / shadow_of_div are
   NOT here (no AU twin of them: the full AU A_sdbF would walk deflateSetDictionary / fill_window, which differ AU vs ASan);
   the Requires of the not-placed SetDict6aC / SetDict6aD / AsanCalleeFk6a / Ck6aProofF and the aliases SDC / SDD go with
   them. r14 REVIEW: 3 x REVIEW-ZLIB, all inside the cut-away walk. *)
(*              (ASan deflate, deflateSetDictionary): the proof of A_sdbStmt.asdA_body: D6A/SetDict6aD.sd_loopsA's
   E1 run, carried onto the walk's machine state (mkst over mkFP F fc is MS; the end registers as a full tree, CkP's
   rfull), with its premises from the statement's (the frame's slot 176 and its mapped spill slots from the head's
   asdA_frame) and its post turned into what the tail pieces read: the E1 cells as rw_cells (written bytes are
   mapped, so writable), the frame from the head's cells outside the body's write set and the body's own spills.
   zlib 1.4 (                 ): the frame is 304 bytes, the E1 run takes its first 200 with strm at slot 192
   (mmap-port's 1.4 SetDict6aD.sd_loopsA, entry registers s2 / s7 / s9 / s10 / s11, exit s8); the head's frame is
   A_sdStmt.asdA_fwframe (slot 80 = pv + 8); the body leaves the slots 48 .. 88 and 192 .. 304 alone and spills the
   tail's 88 .. 112 (SetDict6aC.TSL). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a FillWin6aA FillWinF6aK SetDict6aA AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt A_sdtStmt A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.
Module SKA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.

(** kit cells: one cell then the rest, and the same cells at an equal address *)
Lemma rw_cons : forall (m : mem) A c cs,
  rw_cells psegs m A [c] -> rw_cells psegs m (A + Z.of_nat (csize c)) cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. apply (proj2 (SK.rw_cells_app psegs m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r.
  split; assumption.
Qed.
Lemma rw_at_eq : forall (m : mem) A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs E H. subst B. exact H. Qed.

(** mapped bytes are writable *)
Lemma wr_at_of_mapped : forall (m : mem) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegs m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

(** an E1 cell on mapped bytes is a kit cell *)
Lemma rw_of_cell8 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C8 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.
Lemma rw_of_cell4 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C4 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma mapped_sub' : forall (m : mem) a n a' n', MemRel.mapped m a n -> a <= a' -> a' + n' <= a + n ->
  MemRel.mapped m a' n'.
Proof. intros m a n a' n' H H1 H2 x Hx. apply H. lia. Qed.
