(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import keep_siteOSU LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section KeepCurInfOSU.
  Context {rc : runConstT}.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).



  Definition keepO_postC_SU (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (m : mem) (LA : list block) (pv : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ MINVC F (snd r) st' m' c'
      /\ rw_cells psegsUS m' sp frame
      /\ presSU F (winVSU F) m m'
      /\ dinv (snd r) /\ mf (0 + GZCLOSE_TICKS_S) d (snd r)

      /\ (exists ni ai no ao : Z, zs_curwR m' pv (Z_to_bv 64 ni) (Z_to_bv 64 ai) (Z_to_bv 64 no) (Z_to_bv 64 ao))
      /\ (forall m'' : mem,
            munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m' m'' -> wmono psegsUS m' m'' ->
            mem_inv psegsUS m'' -> zs_curwR m'' pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) ->
            MINVC F (snd r) st' m'' c' /\ presSU F (winVSU F) m m'').



  Definition keep_cur_infOSU_stmt : Prop :=
    KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU ->
    hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->
    forall (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block)
           (slot : N) (z : zstrm) (ist : inflate_state) (hn pv : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F ->

      VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      librep m d (pws c) LA LBL ->
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
      TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
      mem_inv psegsUS m -> stk psegsUS m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
      ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->

      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - SU_DS_FRAME ->
      ac_lo F + KEEP_DEPTH_SU GZCLOSE_STACK_SU <= sp ->
      dinv d -> d_pc d <= d_fe d ->

      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegsUS m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->

      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      implM psegsUS (keepD raw_malloc raw_free kind bs d) st
        (keepO_postC_SU F sp frame d m LA pv x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_SU) fc None m (seg_rom psegsUS)).
End KeepCurInfOSU.
