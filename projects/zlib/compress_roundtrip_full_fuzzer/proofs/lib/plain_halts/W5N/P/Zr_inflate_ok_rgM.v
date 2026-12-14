(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                           md5                                 ; 3-way merged with                          (N4 + N6 + W6); module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* [RG] merged by git merge-file          base = unit-d's r6 W5R/P/Zr_inflate_ok_fl.v, ours = W5N/P/Zr_inflate_ok_fl.v (N4 + N6 + W6), theirs = this file; 2 conflicts resolved by hand (headers; the Requires: theirs' rg chain plus N6's Zn_infl_harms). *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                          md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* unit-d            (W6 restate,          ): copy of                           md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (4 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (          s1, the inflate totals lift): Zr_inflate_ok_rg.v md5                                  over Zr_inflate_top_rgM, proving Zr_infl_rgM.inflate_stmtGR_PM (no total bounds), by                       with                       NEW file. *)
(* unit-d            (M0 inflate / the streaming bridge): inflate on a stream at every flush 0..4, window 15, in REGION
   form (Zr_infl_rg.inflate_stmtGR_P): inflate_okGR_P from Zr_inflate_top_rg.top_stmtR, the assembly of
   Zr_inflate_ok_fl.inflate_okGR_fl with the input at P and the room at Q. NEW file. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Stdio plain_halts.Spec.Prog asan_agrees.Spec.ZTarget plain_halts.Spec.Target asan_agrees.Spec.ZApi asan_agrees.Spec.ZHarness plain_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.F_fwrite.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zg_zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_infl_arms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_infl_arms_have.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_itab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_updwin_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_leave2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_infl_top_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_inflate_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_inflate_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zg_inflate_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Zr_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_infl_fl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_infl_rg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_infl_rgM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zr_inflate_top_rgM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zn_infl_harms.   (* [N6] the gzip header's nine arms *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZProg asan_agrees.Z.ZIface asan_agrees.Z.InflateState asan_agrees.Z.InflateArms asan_agrees.Z.Inflate asan_agrees.Z.HarnessSmall asan_agrees.Z.RefInflateSafeD asan_agrees.Z.RefInflateSafeTY. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZG Require Import RefInflateEqS. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.RefInflate_runA asan_agrees.Z.RefUpdWin1 asan_agrees.Z.RefInflateRel. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZG Require Import RefInflateEqB InflateFrameIn. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZG Require Import ZTaintI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section OK.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis INFFAST : inflate_fast_stmt.
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.
  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.

  Theorem inflate_okGR_PM : inflate_stmtGR_PM R.
  Proof using CE__ RN__ MALLOC HFRAME HBR HND HBD INFFAST ADLER32 UPDW_HAVE UPDW_BLOCK R ER.
    unfold inflate_stmtGR_PM. intros fl. intros until canary.
    intros HFL ENV PUB ZR INC CARR CBYT INU UARR LUC RTI1 RTIB RTI2 RNO RTO1 RTO2 SEPCU SIF LOSP SP16 FRM0 -> ->.
    pose proof (arms_okg_of fl HFL inflate_table_proof INFFAST ADLER32) as ARMS.
    pose proof (harms_ok_all fl) as HARMS.   (* [N6] *)
    rewrite ER in ZR. destruct ZR as (s_a & L0 & w' & sp' & ES & EL & HW & HR & HI & HA & HP).
    destruct (iblocks_inv _ _ _ _ _ _ _ _ _ _ EL) as (-> & -> & EAs & EAw).   (* [N4] window sizes in the block lists *)
    (* [N4] PATIq's window bits (8..15, or the header window 0), top_stmtR's HWBR; [N6] PATIq0 (its window-0 disjunct
       at every wrap 5..7, [N4b]) or a gzip header's PATIqh (8..15) *)
    assert (HWBR : 8 <= is_wbits s_a <= 15 \/ (is_flags s_a = -1 /\ is_window_blk s_a = None /\ is_wsize s_a = 0
                      /\ ((is_mode s_a = HEAD /\ is_wbits s_a = 0) \/ (is_mode s_a = BAD /\ (is_wbits s_a = 0 \/ 16 <= is_wbits s_a <= 23))))).
    { destruct HP as [(_ & [RW|RW] & _)|(_ & RW & _)];   (* [N4b] *) [left; exact RW| right; exact (proj2 RW)| left; exact RW]. }   (* [N7] *)
    assert (HWBW : w <> None -> 8 <= is_wbits s_a <= 15).   (* [N4] a window: 8..15 *)
    { intros NE. destruct HWBR as [RW|(_ & NW & _)]; [exact RW| exfalso; apply NE; apply HW; exact NW]. }
    rewrite EL in ENV. rewrite EAs in *.
    apply (IREPq_relay m L0 s_a _ P Q) in HR. rewrite ES, EAs in HR. destruct HR as [HZQ HIST].
    unfold the_zapi in *. cbn [i_total_in i_total_out zinst] in *.
    pose proof (ZIface.zlength_nonneg inp) as LN.
    eapply (top_stmtR MALLOC HFRAME HBR HND HBD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S P Q inp old is
              w Aw sp_ As p1 p2 lo B errv canary s_a (il_Aw L0) (ZIface.zlength inp) aout fl);
      try eassumption; try reflexivity; try lia.
  Qed.
End OK.
End WithCeiling0.
