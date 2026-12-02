(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SysZeroSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  #[local] Abbreviation TGT_e e0 :=
    (@zlib_targetS_e PState bptr raw_malloc ps_so set_so_ps zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0).

   
  

   
   
  Definition t_sconstSU (A L : Z) (content config : list Z) : suconst :=
    SUCONST (nth 0 config 0) (A + 2) L (A + 6 + L) (zlength content - 6 - L) (seed_ofSU (nth 1 config 0)).
  Definition frag_T_stmtSU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (st : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
       
      RHEAP st LB m -> In (p, A, cap) LB ->
      bytes_at psegsUS m A (DrvAgree.zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
      bitmap = hdr_bitmap L content -> trun_cells1 m bitmap -> SysZeroSU.SYSZ m ->
      rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
      rw_cells psegsUS m RERRNO [C4 errv] -> errno0_ok errv -> ~ RMallocE.rbrk_untried st ->
      mem_inv psegsUS m -> frm0 fc ->
      stdout_file m (ps_so st) ->
      tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
      ExitKitUS.exit_kitSU m ->
      let config := hdr_config L content in
      let payload := hdr_payload L content in
      let F := ACTXSU (bv_unsigned sp - SU_TR_FRAME) (bv_unsigned gp) (p, A, cap) LB (A + 6 + L) (A + 2) lo AB
                      (t_sconstSU A L content config) in
      let c0 := nth 0 config 0 in
      let K := SPCSU payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) in
      let sv := SVRSU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
      evt psegsUS
        (fun ms' => exists (s10v : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word)
                           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : pslotsSU),
             ms' = MS (hregsSU F 0 s10v x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31) FR' (wz SU_REPEAT_HEAD)
                      fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ RepHeadPSU F (init_dstate (TGT_e (bv_unsigned errv)) bitmap config payload) st m'
             /\ sprivSU F s sv m' /\ slots_invSU F K s /\ flags_slotsSU s false /\ spctx_okSU F K
             /\ presSU F (winSpSU F) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz PTARGET_RUN) fc None m (seg_rom psegsUS)).
End FragsSU.
