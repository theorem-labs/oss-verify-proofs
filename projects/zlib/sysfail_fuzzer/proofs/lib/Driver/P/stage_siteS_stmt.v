(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame ArmStmtS.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section StageSiteS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation MINVC := (MemInvSc librep hp).

  

  Definition stageP_post (F : actxS) (d : DS) (c : vmc) (m : mem) (sp D cap : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (st : PState)
      : list Z * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(inb, d') := r in
      exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem) (c' : vmc),
        ms' = MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz (zlength inb)) y11 y12 y13 y14 y15 y16 y17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegsS)
        /\ st' = st /\ MINVC F d' st m' c' /\ mv_h c' = mv_h c /\ mv_arena c' = mv_arena c
        /\ dkeep d d' /\ mf 0 d d' /\ dinv d'
        /\ zlength inb <= cap /\ Forall (fun b => 0 <= b < 256) inb /\ bytes_at psegsS m' D (to_bytes inb)
        /\ munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 168, ac_sp F + S_V_OFF + 176);
                  (D, D + cap); (sp - STAGE_DEPTHP, sp)] m m'
        /\ wmono psegsS m m' /\ presS F (winVS F) m m'.

  

  Definition stage_siteS_stmt : Prop :=
    forall F (d : DS) st m c (sp D : Z) (i : nat) (kind : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MINVC F d st m c -> dinv d ->
    (i < 3)%nat -> rw_cells psegsS m (PDSL_STATICS + 8 + 8 * Z.of_nat i) [C8 (Z_to_bv 64 D)] -> 0 <= D < 2^64 ->
    (kind = K_RAW \/ kind = K_ZBUF) ->
    ac_lo F + STAGE_DEPTHP <= sp -> sp <= ac_sp F - S_DS_FRAME -> sp mod 8 = 0 ->
    implM psegsS (stageD (St:=PState) (ptr:=bptr) (scr_cap i) kind d) st
      (stageP_post F d c m sp D (Z.of_N (scr_cap i)) x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc st)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz D) (wz (Z.of_N (scr_cap i))) (wz kind) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_STAGE_BYTES) fc None m (seg_rom psegsS)).

   
  Definition stage_siteS_io_stmt : Prop :=
    forall F (d : DS) st m c (sp : Z) (junk : list byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MINVC F d st m c -> dinv d ->
    rw_cells psegsS m S_SC_IO [CB (Z.to_nat (Z.of_N SC_IO_CAP + 1)) junk] ->
    ac_lo F + STAGE_DEPTHP <= sp -> sp <= ac_sp F - S_DS_FRAME -> sp mod 8 = 0 ->
    implM psegsS (stageD (St:=PState) (ptr:=bptr) SC_IO_CAP K_RAW d) st
      (stageP_post F d c m sp S_SC_IO (Z.of_N SC_IO_CAP) x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc st)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz S_SC_IO) (wz (Z.of_N SC_IO_CAP)) (wz K_RAW) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_STAGE_BYTES) fc None m (seg_rom psegsS)).
End StageSiteS.
