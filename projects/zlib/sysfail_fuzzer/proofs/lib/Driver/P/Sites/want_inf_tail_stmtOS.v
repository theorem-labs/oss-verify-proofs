(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepGrant_r2 want_inf_site_stmtOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


Definition S_WI_RET_INIT : Z := (addr! (AddrPS.f_want_inf + 0x120)).


Definition wi_frameS (scr : list byte) (nw : word) (x1 x8 x9 x18 x19 x20 : word) : list cell :=
  [CB 8 scr; C8 nw; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].


#[local] Abbreviation KILLDS := (DslZlibDS.z_killS (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free)
                                  (ZArmsD.zkillD_gz raw_malloc raw_free)).


Definition wi_create_kS (wb : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj (option ZArmsGen.infh) :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  match os with
  | Some st =>
      if zr_rc zr =? Z_OK then
        let n := wb + WB_BIAS in
        slot <- DslPrimD.dsl_hput DslZlib.Lz KILLDS K_INF (Some (ZO_inf (zr_strm zr) st)) n ;;
        ret (Some (slot, n, zr_strm zr, st))
      else ret None
  | None => ret None
  end.

Section WantInfTailOS.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).



  Definition want_inf_tail_stmtOS_stmt : Prop :=
    LR_FRAME_lawS librep -> LR_VM_lawS librep -> LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    KILL_S_stmt KD KI KG librep hp ->
    hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    forall (F : actxS) (sp : Z) (frame : list cell) (d0 d3 : DS) (st : PState) (m0 m : mem) (c : vmc) (ar : list (bptr * Z))
           (pb : bptr) (hn : Z) (scr : list byte) (wb : Z)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F -> MemInvSc (librepG librep) hp F d3 st m c ->
      dinv d3 -> d_pc d3 <= d_fe d3 -> d_alloc_n d3 + ZI_TICKS_S < 2^31 -> d_out_bytes d3 + 239 < 2^63 ->
      presS F (hnWinOS_i F hn) m0 m -> mf 0 d0 d3 ->

      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME ->
      ac_lo F + WI_DEPTH_S <= sp ->

      stk psegsS m (ac_lo F) (sp + -64) ->
      rw_cells psegsS m (sp + -64) (wi_frameS scr (Z_to_bv 64 0) x1 x8 x9 x18 x19 x20) ->
      (hn = 0 \/ (ac_sp F - S_DS_FRAME <= hn /\ hn + 8 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF
                  /\ sp + Z.of_nat (cells_size frame) <= hn /\ hn mod 8 = 0 /\ exists w0, rw_cells psegsS m hn [C8 w0])) ->

      d_arena d3 = (pb, 128) :: ar -> rw_cells psegsS m (mv_arena c + 16) ZiStmtDP.fresh_zstream_cells' ->
      -15 <= wb <= 47 -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
      d_alloc_n d3 + (1 + GzCloseM.GZCLOSE_TICKS_S) < 2^31 ->
      implM psegsS (wi_create_kS wb d3) st
        (wiA_postOS librep hp F sp frame d0 m0 hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR (wz S_WI_RET_INIT) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz hn)
                 (wz (mv_arena c + 16)) (wz (mv_arena c + 16)) (wz wb) (wz ZiStmtDP.P_ZLIB_VERSION_STR') (wz 112) x14 x15 x16 x17
                 (wz (ac_sp F + S_V_OFF)) (wz wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz ZiStmtDP.P_INFLATEINIT2_) fc None m (seg_rom psegsS)).
End WantInfTailOS.
