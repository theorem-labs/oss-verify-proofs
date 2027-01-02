(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition S_DSL_HGET0 : Z := AddrPS.f_dsl_hget.

 
Definition hget0_pcS (d : DS) : Z := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d.

 
Definition hget0_a0S (c : vmc) (r : option (N * handle DslZlibS.zobj)) : Z :=
  match r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end.

Section Hget0SiteS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

  Definition hget0_postS (F : actxS) (kind : Z) (d : DS) (st : PState) (c : vmc) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) : option (N * handle DslZlibS.zobj) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (y13 y14 y15 y16 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (hget0_a0S c (fst r))) (wz kind) (wz 0) y13 y14 y15 y16
                   x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsS)
      /\ st' = st /\ snd r = sd_pc d (hget0_pcS d)
      /\ MemInvSc librep hp F (snd r) st' m' (set_pc c (hget0_pcS d))
      /\ 0 <= hget0_a0S c (fst r) < 2^64
      /\ match fst r with
         | None => True
         | Some (slot, e) => (slot < 16)%N /\ e = nthN slot (d_h d) h_empty /\ h_kind e = kind /\ h_p e <> None
                             /\ hp (h_p e) (hget0_a0S c (fst r)) /\ 0 < hget0_a0S c (fst r)
         end
      /\ munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m' /\ wmono psegsS m m' /\ presS F (winVS F) m m'.

  Definition hget0_siteS_body : Prop :=
    forall F (d : DS) st m c (kind : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvSc librep hp F d st m c -> In kind [K_RAW; K_ZBUF; K_DEF; K_INF; K_GZ; K_FD] ->
    implM psegsS (dsl_hget Lz kind d) st
      (hget0_postS F kind d st c m x1 x2 x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz kind) (wz 0) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz S_DSL_HGET0) fc None m (seg_rom psegsS)).
End Hget0SiteS.

 
Definition hget0_siteS_stmt {rc : runConstT} : Prop :=
  forall (gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
         (gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
         (gz_rhinv gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
         (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop),
    LR_FRAME_lawS librep -> LR_VM_lawS librep -> LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    LR_HP_NZ_lawS hp -> hget0_siteS_body librep hp.
