(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZtLawsU.    
Open Scope Z_scope.
Import ListNotations.
#[local] Abbreviation mem := (word -> option byte).
Section TSyncTU.
   
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Variable hrepH : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
   
  Definition TSYNC_TU : Prop :=
    forall (m m' : mem) t LA HA id g', trep m t LA HA -> ZtLawsU.ihdr_apart LA -> In id (map fst (DslZlibS.zt_heads t)) ->
      (DslZlibS.zt_ihdr t = id -> In id (map fst (DslZlibS.zt_ibufs t))) ->
      ZtLawsU.bufs_kept (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
      hrepH m' HA id g' ->
      (forall a, tfp t LA HA a -> (forall r, In r (ZtRepU.head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
                 m' (wa a) = m (wa a)) ->
      trep m' (ZtLawsU.put_sync t id g') LA HA.
End TSyncTU.
