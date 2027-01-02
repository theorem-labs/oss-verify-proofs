(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                                 LOFIT back to 1.3.1's         (reloc_lits had moved it as an address). From           *)
(** * W5D.DrvTRunA1 — DRAFT r0 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

    target_run's implM walk, part 1: the loop invariant and the memory-transfer lemmas it reads.
    - [CLXN]: W5A's CLX without its errno cell.  The harness may write errno (a refused open: musl's __syscall_ret),
      so errno cannot be one of the statics the harness call keeps (G1's rcX_st), and nothing after target_run reads
      it (VPR / FPR / FWR / EXIT / FREE take no errno premise).
    - [TCTXL]: A's TCTX (W5D/A/D_trdefs) in LO-FORM: the stack floor [lo] is fixed at target_run's entry and every
      window fact is stated against it.  The harness call's post (RtEnvAX's env) does not keep rt_sp0, so TCTX's
      `stk (rt_sp0 - STACK_WIN) ..` cannot be re-established after a call; env gives `rt_sp0 Σ - STACK_WIN_X <= lo`
      and `stk lo sp` at the fixed floor, which is all call_ok needs.  The live blocks are an inclusion (env gives
      incl, not A's exact `lk ++ tr_live`).
    - [wkeep]: writability kept on a set (frameAX's per-byte keep, RtEnvAX r9b conj 1), and the cell transfers. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Writability kept on a set, and the cell transfers *)
Definition wkeep (P : Z -> Prop) (m m' : mem) : Prop :=
  forall a : word, P (bv_unsigned a) -> wview asegs m a <> None -> wview asegs m' a <> None.

Lemma wkeep_of_wmono : forall P m m', wmono asegs m m' -> wkeep P m m'.
Proof. intros P m m' WM a _ H. exact (WM a H). Qed.

Lemma wkeep_sub : forall (P Q : Z -> Prop) m m', wkeep P m m' -> (forall x, Q x -> P x) -> wkeep Q m m'.
Proof. intros P Q m m' H HQ a Ha. exact (H a (HQ _ Ha)). Qed.

Lemma wr_at_keep : forall m m' a n, wr_at asegs m a n -> wkeep (fun x => a <= x < a + n) m m' -> wr_at asegs m' a n.
Proof.
  intros m m' a n (H0 & H1 & H) WK. split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply WK; [| exact (H i Hi)]. unfold wa. rewrite unsigned_lit by lia. lia.
Qed.

Lemma rw_cells_keep : forall m m' a cs, rw_cells asegs m a cs ->
  agree_on (fun x => a <= x < a + Z.of_nat (cells_size cs)) m m' ->
  wkeep (fun x => a <= x < a + Z.of_nat (cells_size cs)) m m' -> rw_cells asegs m' a cs.
Proof.
  intros m m' a cs [Hc Hw] HA WK. split; [exact (cells_at_agree asegs m m' a cs Hc HA)|].
  exact (wr_at_keep m m' a _ Hw WK).
Qed.

Lemma stk_keep : forall m m' lo hi, stk asegs m lo hi -> agree_on (fun x => lo <= x < hi) m m' ->
  wkeep (fun x => lo <= x < hi) m m' -> stk asegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) HA WK. split; [exact H0|]. split; [exact H1|].
  intros a Ha. destruct (H a Ha) as [Hw (b & Hr)].
  assert (Ea : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
  split; [apply WK; [rewrite Ea; exact Ha| exact Hw]|].
  exists b. unfold mrd in *. rewrite (HA (wa a)); [exact Hr| rewrite Ea; exact Ha].
Qed.

(** ** 2. CLXN: CLX without errno *)
Section ClxN.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.

Definition CLXN (XE : mem -> Prop) (so : stdout_st) (m : mem) : Prop :=
  OUT_rep so m /\ ERR_rep m /\ XE m /\ LIB m /\ (exists g, ro_cells asegs m SSP_GUARD [C8 g])
  /\ stk asegs m g_read_stage (g_read_stage + 65536) /\ (exists v, rw_cells asegs m TR_INIT [C1 v]).

Lemma CLXN_of_CLX : forall XE so m, CLX OUT_rep ERR_rep XE LIB so m -> CLXN XE so m.
Proof.
  intros XE so m (H1 & H2 & H3 & H4 & H5 & _ & H7 & H8).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H7| exact H8].
Qed.

(** the bytes CLXN reads beside its XENV side (given on its own): the stdio and libc statics, the driver statics but
    errno *)
Definition CLXN_FP (x : Z) : Prop :=
  in_ranges IO_FP x \/ in_ranges LIB_FP x
  \/ (SSP_GUARD <= x < SSP_GUARD + 8) \/ (g_read_stage <= x < g_read_stage + 65536) \/ (TR_INIT <= x < TR_INIT + 1).

(** CLXN moves to any memory that keeps its bytes and the writability of its writable cells, with the new
    memory's own XENV-side predicate *)
Lemma CLXN_keep : forall (XE XE' : mem -> Prop) so m m',
  CLXN XE so m -> agree_on CLXN_FP m m' -> wkeep CLXN_FP m m' -> XE' m' -> CLXN XE' so m'.
Proof using OUT_loc ERR_loc LIB_loc.
  intros XE XE' so m m' (H1 & H2 & H3 & H4 & (g & SG) & RS & (l & LT)) AG WK X'.
  assert (AGW : forall (W : list (Z * Z)), (forall x, in_ranges W x -> CLXN_FP x) ->
                  forall a : word, in_ranges W (bv_unsigned a) -> m' a = m a).
  { intros W HW a Ha. apply AG. exact (HW _ Ha). }
  split; [apply (OUT_loc so m m' H1); apply AGW; intros x Hx; left; exact Hx|].
  split; [apply (ERR_loc m m' H2); apply AGW; intros x Hx; left; exact Hx|].
  split; [exact X'|].
  split; [apply (LIB_loc m m' H4); apply AGW; intros x Hx; right; left; exact Hx|].
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); eapply agree_sub; [exact AG|];
          intros x Hx; cbn [cells_size csize] in Hx; right; right; left; lia|].
  split; [apply (stk_keep m m' _ _ RS); [eapply agree_sub; [exact AG|]| eapply wkeep_sub; [exact WK|]];
          intros x Hx; right; right; right; left; exact Hx|].
  exists l. apply (rw_cells_keep m m' _ _ LT); [eapply agree_sub; [exact AG|]| eapply wkeep_sub; [exact WK|]];
    intros x Hx; cbn [cells_size csize] in Hx; right; right; right; right; lia.
Qed.
End ClxN.

(** ** 3. TCTXL: A's TCTX in lo-form, with CLXN and the live blocks as an inclusion *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.

(** the driver's room between its fixed floor and target_run's sp (TPRE gives rt_sp0 - STACK_WIN + 2^20 <= usp; the
    floor rounds rt_sp0 - STACK_WIN up to 8) *)
Definition LOFIT : Z := (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x37780)%Z).

Section Ctx.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable LIB : mem -> Prop.

Definition TCTXL (XE : mem -> Prop) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ CLXN OUT_rep ERR_rep LIB XE so m
  /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ tr_frame m (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7
  /\ stk asegs m lo (usp - 160) /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo mod 8 = 0 /\ lo + LOFIT <= usp - 160
  /\ SEGTOP_A <= lo /\ usp mod 16 = 0 /\ usp + 16 <= USTACK_TOP
  /\ incl (tr_live plen owned buf cap) (rt_live RT Σ) /\ List.NoDup (tr_live plen owned buf cap)
  /\ rt_frames RT Σ = [] /\ rt_vsh RT Σ = []
  /\ plen = Z.of_nat (length payload) /\ plen < 2^29 /\ bytes_at asegs m d payload
  /\ (plen = 0 -> d = TR_EMPTY /\ owned = 0) /\ (0 < plen -> d = owned) /\ 0 < cap.
End Ctx.
