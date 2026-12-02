(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition SU_DSL_HPUT : Z := AddrUS.f_dsl_hput.

Section HputSU.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KILLS := (DslZlibDS.z_killS zkill_def zkill_inf zkill_gz).



  Definition HPUT_DEPTH_SU : Z := 48 + Z.max KILL_STACK_SU GZCLOSE_STACK_SU.


  Record pend_lawsSU (P : mem -> DS -> list Z -> list block -> list block -> Prop) (kind : Z) (o : DslZlibS.zobj) (pv n : Z)
      : Prop := mkPendLawsSU {
    plsu_pv : 0 < pv < 2^64;
    plsu_frame : LR_FRAME_lawSU P;
    plsu_vm : LR_VM_lawSU P;
    plsu_kinds : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv P hp;
    plsu_clear : forall m d ps LA LBL i, P m d ps LA LBL -> kill_noneS (h_p (nthN i (d_h d) h_empty)) = true ->
        P m (hclr i d) (set_nthN i ps 0) LA LBL;
    plsu_kill : KILL_SU_stmt zkill_def zkill_inf zkill_gz P hp GZCLOSE_STACK_SU;
    plsu_file : forall m d ps LA LBL i, P m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        librep m (sd_h d (set_nthN i (d_h d) (hput_eS kind o n))) (set_nthN i ps pv) LA LBL
  }.


  Definition hput_postSU (F : actxSU) (d : DS) (m : mem) (sp : Z) (frame : list cell) (kind : Z) (o : DslZlibS.zobj) (pv n : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : N * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc' /\ MemInvSUc librep hp F d' st' m' c' /\ rw_cells psegsUS m' sp frame /\ presSU F (winVSU F) m m'
        /\ slot = Z.to_N (fst (u8DS d) mod 16)
        /\ kill_frame_gz (hclr slot (snd (u8DS d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_eS kind o n)) /\ dinv d'
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv.



  Definition hput_siteSU_stmt : Prop :=
    forall (P : mem -> DS -> list Z -> list block -> list block -> Prop) (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc)
      (kind : Z) (o : DslZlibS.zobj) (pv n : Z) (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pend_lawsSU P kind o pv n ->
    suactx_ok F -> MemInvSUc P hp F d st m c -> dinv d ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME ->
    ac_lo F + HPUT_DEPTH_SU <= sp ->
    kind_okS kind o -> (forall g, o = ZO_gz g -> GzBoundS.gz_runU (d_steps d) g) ->
    0 <= n < 2^64 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    hbytes_ok (hput_eS kind o n) ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
    implM psegsUS (DslPrimD.dsl_hput DslZlib.Lz KILLS kind (Some o) n d) st
      (hput_postSU F d m sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz pv) (wz n) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SU_DSL_HPUT) fc None m (seg_rom psegsUS)).
End HputSU.
