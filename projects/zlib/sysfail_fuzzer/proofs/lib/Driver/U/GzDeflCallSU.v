(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzDeflCallU.
  Context {rc : runConstT}.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.

  

  Definition gz_deflate_stmtU : Prop :=
    forall (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      gz_defrep m L pv z ds -> GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 ->
      zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      zs_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      Z_NO_FLUSH <= flush <= Z_BLOCK ->
       
      (inb <> [] -> 0 < inp) -> 0 <= inp ->
      (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> inp + zlength inb < 2^63 -> outp + out_cap <= 2^63 ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflate_gm gz_header_zero ds (mkZCall inb out_cap z) flush in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => gz_defrep m' L pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                         (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                                   CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATE) fc None m (seg_rom psegsUS)).

  

  Definition gz_deflateReset_stmtU : Prop :=
    forall (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv ni ai no ao : Z) (z : zstrm) (ds : deflate_state),
      gz_defrep m L pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      zs_cursors m pv ni ai no ao ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => gz_defrep m' L pv (zr_strm zr) ds' /\ zs_cursors m' pv ni ai no ao) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATERESET) fc None m (seg_rom psegsUS)).
End GzDeflCallU.
