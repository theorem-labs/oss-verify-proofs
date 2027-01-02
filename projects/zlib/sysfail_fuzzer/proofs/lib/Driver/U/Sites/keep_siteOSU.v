(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_KEEP_SU : Z := AddrUS.f_keep.

Section KeepOSU.
  Context {rc : runConstT}.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).



  Definition KEEP_DEPTH_SU : Z := Z.max (48 + ZALLOC_STACK) (HPUT_DEPTH_SU GZCLOSE_STACK_SU).



  Definition keepO_postSU (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (m : mem) (LA : list block)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ MINVC F (snd r) st' m' c'
      /\ rw_cells psegsUS m' sp frame
      /\ presSU F (winVSU F) m m'
      /\ dinv (snd r) /\ mf GZCLOSE_TICKS_S d (snd r).

  Definition keep_siteOSU_stmt : Prop :=
    KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU ->
    hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->


    (forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
       pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU (keep_viewSU librep bs pv)
         kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs))) ->
    LR_FRAME_lawSU librep ->
    forall (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
           (kind : Z) (bs : list Z) (psrc : Z) (bsrc : block)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F ->

      MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->

      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - SU_DS_FRAME ->
      ac_lo F + KEEP_DEPTH_SU <= sp ->
      dinv d -> d_pc d <= d_fe d ->

      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegsUS m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      blk_addr bsrc + 16 <= psrc -> psrc + zlength bs <= blk_addr bsrc + blk_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      implM psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD raw_malloc raw_free kind bs d) st
        (keepO_postSU F sp frame d m LA x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz psrc) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_SU) fc None m (seg_rom psegsUS)).

  

  Definition keep_siteOSU_static_stmt : Prop :=
    KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU ->
    hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU ->


    (forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
       pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU (keep_viewSU librep bs pv)
         kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs))) ->
    LR_FRAME_lawSU librep ->
    forall (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
           (kind : Z) (bs : list Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F ->

      MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->

      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - SU_DS_FRAME ->
      ac_lo F + KEEP_DEPTH_SU <= sp ->
      dinv d -> d_pc d <= d_fe d ->

      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs <= Z.of_N DslZlibS.SC_IO ->
      bytes_at psegsUS m SU_SC_IO (to_bytes bs) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
      implM psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD raw_malloc raw_free kind bs d) st
        (keepO_postSU F sp frame d m LA x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz SU_SC_IO) (wz (zlength bs)) x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_KEEP_SU) fc None m (seg_rom psegsUS)).
End KeepOSU.
