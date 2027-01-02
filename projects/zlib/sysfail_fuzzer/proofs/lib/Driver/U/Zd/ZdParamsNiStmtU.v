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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition TREP_spU (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : Prop := DslZlibS.zt_heads t = [].

Section StmtNiU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

  

  Definition deflateParams_stmtU_ni (ni : Z) : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv level strategy outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      zs_cursors m pv ni 0 outp out_cap ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_flush ds level strategy = false
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_d2 ds level strategy = false ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_c1 ds level strategy = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      (forall m' : mem, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      DeflateHdrpDef.HDRP (hd_lookup (zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l ->
               Z.land (gzh_extra_len (hd_lookup (zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflateParams_pm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds (mkZCall [] out_cap z) level strategy in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv ni 0 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ zlength (zr_output zr) <= out_cap /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPARAMS) fc None m (seg_rom psegsUS)).

   
  Lemma deflateParams_stmtU_ni_0 : deflateParams_stmtU_ni 0 = deflateParams_stmtU srep_def trep.
  Proof. reflexivity. Qed.
End StmtNiU.
