(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section HgetNSiteSU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

  Definition hgetN_postSU (F : actxSU) (sp kind : Z) (d : DS) (st : PState) (c : vmc) (m : mem) (sA : Z) (sold : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) : option (N * handle DslZlibS.zobj) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (y1 y11 y12 y13 y14 y15 : word) (m' : mem),
      ms' = MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9
                   (wz (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end)) y11 y12 y13 y14 y15
                   x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS)
      /\ st' = st /\ snd r = sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)
      /\ MemInvSUc librep hp F (snd r) st' m' (set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
      /\ 0 <= (match fst r with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) < 2^64
      /\ match fst r with
         | None => rw_cells psegsUS m' sA [C8 sold]
         | Some (slot, e) => (slot < 16)%N /\ e = nthN slot (d_h d) h_empty /\ h_kind e = kind /\ h_p e <> None
                             /\ hp (h_p e) (nthN slot (pws c) 0) /\ 0 < nthN slot (pws c) 0
                             /\ rw_cells psegsUS m' sA [C8 (wz (h_n e))]
         end
      /\ munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sA, sA + 8); (sp - 32, sp)] m m' /\ wmono psegsUS m m'
      /\ presSU F (winArmSU F) m m'.

  Definition hgetN_siteSU_body : Prop :=
    forall F (d : DS) st m c (kind sp sA : Z) (sold : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c -> In kind [K_RAW; K_ZBUF; K_DEF; K_INF; K_GZ; K_FD] ->
    ac_lo F + 32 <= sp -> sp <= ac_sp F - SU_DS_FRAME ->
    ac_sp F - SU_DS_FRAME <= sA -> sA + 8 <= ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF -> sA mod 8 = 0 ->
    rw_cells psegsUS m sA [C8 sold] ->
    implM psegsUS (dsl_hget Lz kind d) st
      (hgetN_postSU F sp kind d st c m sA sold x1 x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
         x30 x31 FR fc)
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz kind) (wz sA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz hget0_siteSU.SU_DSL_HGET0) fc None m (seg_rom psegsUS)).
End HgetNSiteSU.



Definition hgetN_siteSU_stmt {rc : runConstT} : Prop :=
  forall (gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
         (gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
         (gz_rhinv gz_whinv : (word -> option byte) -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
         (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop),
    LR_FRAME_lawSU librep -> LR_VM_lawSU librep -> LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
    LR_HP_NZ_lawSU hp -> hgetN_siteSU_body librep hp.
