(*                              SITE keep_cur_defO_stmt_r2, UBSan (DU) twin (        R3,    ,    ,    ,    ; owner of the
   proof:       , as the plain one). The text is            's plain                                       (        ; 11-15
   D17b/DP/Sp/A_keepcurO_stmt.v l.85-111 keep_cur_defO_stmt, plain arm 10's KEEP_CUR, P_dpushO.v l.439) with ONLY the
   vocabulary roots changed (D17b.DP -> D17b.DU in the From lines, AddrP -> AddrU), made by          's              ; its
   imports are the DU twins du/keep_cur_infO_stmt_r2 (keepO_postC_r2), du/keep_siteO_stmt_r2 and du/LibRepCurDef_r2 (zs_curwR).
   UBSan arm 10 calls keep(V, K_ZBUF, sc_out, produced) at target_run+0x1618 (ra target_run+0x161c) and then clears the four
   cursors at target_run+0x161c .. +0x1628 (sd zero,0(s4) ; sw zero,8(s4) ; sd zero,24(s4) ; sw zero,32(s4)).
   11-15 UBSan twin of the fact:                      's KEEP_CUR (INTERIM ledger KEEP_DEAD_CUR; statement only read).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_cur_defO_stmt_r2.
   Use as a Section Hypothesis named keep_cur_defO_stmt_r2 : keep_cur_defO_stmt_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import keep_siteO_stmt_r2 LibRepCurDef_r2 keep_cur_infO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD ZArmsD DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section KeepCurDefO.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** THE K_DEF FORM (plain arm 10): keep(V, kind, psrc, |bs|) called from an inlined arm at sp = SPF while slot [slot] holds the
      deflate stream at [pv] (A_keepcurO_stmt.v l.85-111) *)
  Definition keep_cur_defO_stmt_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block)
           (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F ->
      (* the opened relation at m (keep_siteO_stmt_r2's premises, word for word) *)
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
      stk psegs m (ac_lo F) (ac_sp F) ->
      dinv d -> d_pc d <= d_fe d ->
      (* the arguments *)
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      (* the pushing stream's slot *)
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
      implM psegs (keepD raw_malloc raw_free kind bs d) st
        (keepO_postC_r2 librep hp F d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + P_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_A) fc None m (seg_rom psegs)).
End KeepCurDefO.
