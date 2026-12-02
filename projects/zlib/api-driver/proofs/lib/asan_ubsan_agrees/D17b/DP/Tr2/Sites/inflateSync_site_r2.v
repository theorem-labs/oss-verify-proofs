(*                              SITE inflateSync_site_r2 (        R3, R7,    ; the     's word       ), from 11-15
   D17b/DP/Sp/P_syncO.v l.476-757 (the call ZSYNC : ZiStmt2DP.inflateSync_stmtP srep_inf, l.126 / ZiStmt2DP.v l.325, with the
   interims SREP_INF_CUR l.117, SREP_INF_CUR_FRAME l.118, SREP_INF_TIN_P l.123, and the LibRepP re-file of the slot over the
   freed window, l.691-757), carried to r2 over the FREE librep / hp (R7: no librepP). Shape of          's
   inflateSetDictionary_siteP_r2 (             ,       ).
   THE SITE: inflateSync(s) called from an inlined arm at sp = SPF (r2 arm 22: the jal at target_run+0x1010, ra target_run+0x1014)
   on the stream of a K_INF slot [slot] (a0 = the slot's address word pv as V holds it), whose cursor the arm has set to
   next_in = inp, avail_in = zlength inb (the bytes [inb] staged in dsl.c's sc_in payload: the statics cell PDSL_STATICS + 8
   holds inp); the relation [MemInvPc] holds at the call (the cursor stores are the arm's; the cursor law LibRepCur_r2 carries
   the relation across them). Model: [zliftD .. (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d]
   = ((ist', zr), d') (ZiStmt2DP.inflateSync_stmtP's model; Op22_r2.op_inf_sync_r2's call).
   POST (what the 11-15 arm held after its re-file, l.558-757, without the inflateSyncPoint step r2 does not make): back at ra,
   a0 = zr_rc zr, callee-saved kept; d' is d with the freed window [fr] (none or one id) removed from the table and the counter
   advanced by at most 2 (ZiStmt2DP's zi_hook_post with nb = []); the relation holds at the new memory for d' with the slot
   re-filed as {K_INF, ZO_inf (zr_strm zr) ist', hnv} (ZArmsGen hstore), over the SAME V cell record [c]; everything at /
   above SPF outside V is unchanged (presP .. (winVP F)); the consumed count is within the input, and the two cells the arm
   reads back for its note hold avail_in = zlength inb - zr_consumed zr (the 11-15 zi_cursors post) and total_in =
   zs_total_in (zr_strm zr) (the 11-15 SREP_INF_TIN_P at the post's stream). Nothing stronger than the 11-15 facts at that
   point. Use as a Section Hypothesis named inflateSync_site_r2 : inflateSync_site_r2_stmt librep hp. Owner:        (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_INFLATESYNC_r2 : Z := AddrP.f_inflateSync.
(** schedule ticks inflateSync may consume (ZiStmt2DP.ZI2_TICKS = 2; 1.4's hooked inflateSync allocates nothing, the bound is
    the 11-15 one, l.722 [mf 2]) *)
Definition ZIS_TICKS_r2 : Z := 2.

Section ISyncSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition inflateSync_site_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (inp : Z) (inb : list Z)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegs m (PDSL_STATICS + 8) [C8 (wz inp)] ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrP.o_z_stream__next_in) [C8 (wz inp)] ->
      rw_cells psegs m (nthN slot (pws c) 0 + AddrP.o_z_stream__avail_in) [C4 (wz (zlength inb))] ->
      d_alloc_n d + ZIS_TICKS_r2 < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte)
                  (fr : list N),
             ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZIS_TICKS_r2
             /\ (length fr <= 1)%nat
             /\ MemInvPc librep hp F
                  (sd_h d' (set_nthN slot (d_h d') {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st' m' c
             /\ presP F (winVP F) m m'
             /\ 0 <= zr_consumed zr <= zlength inb
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrP.o_z_stream__avail_in) [C4 (wz (zlength inb - zr_consumed zr))]
             /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrP.o_z_stream__total_in) [C8 (wz (zs_total_in (zr_strm zr)))]
             /\ 0 <= zs_total_in (zr_strm zr) < 2^64)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) x11 x12
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_INFLATESYNC_r2) fc None m (seg_rom psegs)).
End ISyncSite.
