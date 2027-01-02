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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.    
Open Scope Z_scope.
Import ListNotations.
#[local] Abbreviation mem := (word -> option byte).
Section HReadTU.
   
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp  : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
   
  Variable hrepH : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
   
  Definition HREAD_TU : Prop :=
    forall (m : mem) t LA HA id, trep m t LA HA -> In id (map fst (DslZlibS.zt_heads t)) ->
      let g := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
      hrepH m HA id g
      /\ (forall r, In r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_ranges HA (id, g)) ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.in_lib_arena LA (fst r) (snd r))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.ranges_apart
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_ranges HA (id, g))
      /\ (forall r a, In r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_ranges HA (id, g)) ->
            fst r <= a < fst r + snd r -> tfp t LA HA a /\ hfp t LA HA id a)
      /\ (forall g' a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtLawsU.bufs_kept g g' ->
            tfp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtLawsU.put_sync t id g') LA HA a -> tfp t LA HA a).
End HReadTU.
