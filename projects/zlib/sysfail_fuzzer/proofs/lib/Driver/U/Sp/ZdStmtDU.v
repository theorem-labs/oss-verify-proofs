(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZdStmtDU to the zlib scripted driver library. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition U_DEFLATEINIT2_ : Z := AddrUS.f_deflateInit2_.
Definition U_DEFLATEPENDING : Z := AddrUS.f_deflatePending.
Definition U_DEFLATEBOUND : Z := AddrUS.f_deflateBound.
 
Definition U_ZLIB_VERSION_STR : Z := AddrUS.d_lit_zlib_version.    
 
Definition U_FA_ZALLOC_HOOK' : Z := AddrUS.f_fa_zalloc_hook.
Definition U_FA_ZFREE_HOOK' : Z := AddrUS.f_fa_zfree_hook.
 
Definition ZD_STACK_U : Z := 16384.
 
Definition ZD_TICKS : Z := 5.
 
Definition ZSTRM_SIZE : Z := 112.

 
Definition fresh_zstream_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'); C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZdStmtDU.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

  

  Definition zdiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE) \/ HookU.hook_X a.

  

  Definition deflateInit2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv fresh_zstream_cells -> pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE ->
      

      ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE <= ab)) ->
       
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)    
                              
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                           
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                        /\ rw_cells psegsUS m' (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                 (Z_to_bv 64 U_ZLIB_VERSION_STR) (Z_to_bv 64 ZSTRM_SIZE) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_DEFLATEINIT2_) fc None m (seg_rom psegsUS)).

  

  Definition deflatePending_stmtU : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
      srep_def m L HA pv z ds ->
      mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rw_cells psegsUS m pendc [C4 jp] -> rw_cells psegsUS m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
      bv_unsigned sp <= pendc -> bv_unsigned sp <= bitsc -> (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
      (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      evt psegsUS
        (fun ms' => let '(rcv, pending, bits) := deflatePending14_m ds in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
             /\ munch [(pendc, pendc + 4); (bitsc, bitsc + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegsUS m m'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
             

             /\ rw_cells psegsUS m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
             /\ rw_cells psegsUS m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPENDING) fc None m (seg_rom psegsUS)).

  

  Definition deflateBound_stmtU : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv slen : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc -> 0 <= slen < 2^32 ->
      evt psegsUS
        (fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen))
                              a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ 0 <= deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen < 2^64
             /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegsUS m m'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 slen) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEBOUND) fc None m (seg_rom psegsUS)).

   
  Record zd_libDU : Prop := mkZdLibDU {
    zd_init2 : deflateInit2_stmtU;
    zd_pending : deflatePending_stmtU;
    zd_bound : deflateBound_stmtU
  }.
End ZdStmtDU.
