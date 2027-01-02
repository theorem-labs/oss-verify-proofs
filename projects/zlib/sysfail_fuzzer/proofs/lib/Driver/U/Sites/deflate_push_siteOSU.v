(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateGz.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepDef2_r2.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition SU_DEFLATE : Z := AddrUS.f_deflate.
 
Definition DEFLATE_DEPTH_SU : Z := 16384.

Section DeflatePushSiteOSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

  


  Definition deflate_push_siteOSU_stmt : Prop :=
    forall (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word)
           (i : N) (z : zstrm) (ds : deflate_state) (hn : Z) (inb : list Z) (cap flush sin sout : Z)
           (sp : Z) (frame : list cell)
           (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop),
      LR_SLOT_DEF_lawSU librep srep_def -> LR_BLKS_lawSU librep -> LR_ZTINV_lawSU librep ->
      LR_DEF_HN_SET_stmt librep ->
      suactx_ok F -> MemInvSUcNL hp F d s m c LA LBL errv -> librep m d (pws c) LA LBL -> dinv d ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
      rw_cells psegsUS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsUS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
      0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
      zs_curwR m (nthN i (pws c) 0) (Z_to_bv 64 sin) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 sout) (Z_to_bv 64 cap) ->
      bytes_at psegsUS m sin (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      0 <= cap <= 16384 -> 0 <= flush <= 6 ->
      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - SU_DS_FRAME ->
      ac_lo F + DEFLATE_DEPTH_SU <= sp ->
      gp = Z_to_bv 64 (ac_gp F) -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32),
         let '(ds', zr) := DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb cap z) flush in
         frm0 fc' -> -2^31 <= zr_rc zr < 2^31 ->
         0 <= zr_consumed zr <= zlength inb -> 0 <= zlength (zr_output zr) <= cap ->
         Forall (fun b => 0 <= b < 256) (zr_output zr) ->
         MemInvSUcNL hp F d s m' c LA LBL errv ->
         librep m' (sd_h d (set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn DEF_USED |}))
                (pws c) LA LBL ->
         zs_curwR m' (nthN i (pws c) 0) (Z_to_bv 64 (sin + zr_consumed zr)) (Z_to_bv 64 (zlength inb - zr_consumed zr))
                  (Z_to_bv 64 (sout + zlength (zr_output zr))) (Z_to_bv 64 (cap - zlength (zr_output zr))) ->
         bytes_at psegsUS m' sout (to_bytes (zr_output zr)) ->
         rw_cells psegsUS m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsUS m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
         rw_cells psegsUS m' sp frame ->
         presSU F (fun _ => False) m m' ->
         evt psegsUS Q (MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          FR (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (nthN i (pws c) 0)) (Z_to_bv 64 flush)
                            a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       FR (Z_to_bv 64 SU_DEFLATE) fc None m (seg_rom psegsUS)).
End DeflatePushSiteOSU.
