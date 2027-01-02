(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition gzdi_win (pv : Z) (a : Z) : Prop := pv + 16 <= a < pv + 24 \/ pv + 40 <= a < pv + 112.



Definition zdcXW (pv : Z) (a : Z) : Prop := gzdi_win pv a \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

Section ZcHkStmtSUW.
  Context {rc : runConstT}.

  

  Definition deflateInit2_zcSUW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word) (junk0 junk1 : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdStmtDU.ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDU.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZdStmtDU.ZSTRM_SIZE ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= ab)) ->
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsUS (ZHooksS.zliftZC raw_malloc raw_free req_zc G0
                     (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             

             /\ d' = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t d'))))
                                         (nb ++ d_blocks d)) (d_alloc_n d')
             /\ (DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) \/ DslZlibS.zt_errno (d_t d') = DslZlibS.ENOMEM)
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDU.ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried
             /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdcXW pv) m m'
             /\ wr_at psegsUS m' pv ZdStmtDU.ZSTRM_SIZE
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, ZdRepU.srep_def_h ZRepU.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml)
                 (Z_to_bv 64 st0) (Z_to_bv 64 ZdStmtDU.U_ZLIB_VERSION_STR) (Z_to_bv 64 ZdStmtDU.ZSTRM_SIZE)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZdStmtDU.U_DEFLATEINIT2_) fc None m (seg_rom psegsUS)).
End ZcHkStmtSUW.
