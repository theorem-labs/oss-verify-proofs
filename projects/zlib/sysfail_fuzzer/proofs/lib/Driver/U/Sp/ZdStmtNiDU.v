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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module S2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.

#[local] Abbreviation mem := (word -> option byte).

Section ZdStmtNiDU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

   
  #[local] Notation gzh_of t ds := (hd_lookup (zt_heads t) (ds_gzhead ds)).

  

  Definition deflate_stmtU_e : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      inb = [] ->
      srep_def m L HA pv z ds -> trep m t LA HA -> S2.zd_pre m lo sp ra fc -> S2.stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      S2.zs_cursors m pv inp (zlength inb) outp out_cap ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (gzh_of t ds) ds (zlength inb) out_cap flush = false ->
       
      0 <= inp -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> inp + zlength inb < 2^63 -> outp + out_cap <= 2^63 ->
      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      (forall m' : mem, munch (S2.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflate_gm (gzh_of t ds) ds (mkZCall inb out_cap z) flush in
           S2.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (S2.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ S2.zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                         (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 S2.U_DEFLATE) fc None m (seg_rom psegsUS)).

  

  Definition deflate_stmtU_eg : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      inb = [] ->
      srep_def m L HA pv z ds -> trep m t LA HA -> S2.zd_pre m lo sp ra fc -> S2.stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      S2.zs_cursors m pv inp (zlength inb) outp out_cap ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (gzh_of t ds) ds (zlength inb) out_cap flush = false ->
      0 <= inp ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      (forall m' : mem, munch (S2.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflate_gm (gzh_of t ds) ds (mkZCall inb out_cap z) flush in
           S2.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (S2.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ S2.zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                         (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 S2.U_DEFLATE) fc None m (seg_rom psegsUS)).

   
  Lemma deflate_stmtU_e_of_eg : deflate_stmtU_eg -> deflate_stmtU_e.
  Proof.
    unfold deflate_stmtU_eg, deflate_stmtU_e.
    intros G L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo pv flush inp outp out_cap inb z ds junk
           INB SR TR PRE SAP UR ATL PVI CUR OUT OC OIMG O0 OSP FL GB I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD HNUL HF.
    exact (G L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo pv flush inp outp out_cap inb z ds junk
             INB SR TR PRE SAP UR ATL PVI CUR OUT OC OIMG O0 OSP FL GB I0
             (fun a Ha => conj (proj1 (OAP a Ha)) (proj1 (proj2 (OAP a Ha)))) SP63 PV63 OUT63 HD HNUL HF).
  Qed.
End ZdStmtNiDU.
