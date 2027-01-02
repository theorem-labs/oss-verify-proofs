(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZdStmtDP to the zlib scripted driver library. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition hook_XP (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrPS.d_fa_n <= a < AddrPS.d_fa_n + AddrPS.dz_fa_n).

 
Definition zmsgP (msg : Z) : option Z :=
  if msg =? MSG_NULL then Some 0
  else if msg =? MSG_ERR Z_NEED_DICT then Some AddrPS.d_lit_zerr_need_dictionary
  else if msg =? MSG_ERR Z_STREAM_END then Some AddrPS.d_lit_zerr_stream_end
  else if msg =? MSG_ERR Z_ERRNO then Some AddrPS.d_lit_zerr_file_error
  else if msg =? MSG_ERR Z_STREAM_ERROR then Some AddrPS.d_lit_zerr_stream_error
  else if msg =? MSG_ERR Z_DATA_ERROR then Some AddrPS.d_lit_zerr_data_error
  else if msg =? MSG_ERR Z_MEM_ERROR then Some AddrPS.d_lit_zerr_insufficient_memory
  else if msg =? MSG_ERR Z_BUF_ERROR then Some AddrPS.d_lit_zerr_buffer_error
  else if msg =? MSG_ERR (-6) then Some AddrPS.d_lit_zerr_incompatible_version
  else if (10 <=? msg) && (msg <=? 27) then Some (ZRepP.zlit_addrP msg)    
  else None.

 
Definition P_DEFLATEINIT2_ : Z := AddrPS.f_deflateInit2_.
Definition P_DEFLATEPENDING : Z := AddrPS.f_deflatePending.
Definition P_DEFLATEBOUND : Z := AddrPS.f_deflateBound.
 
Definition P_ZLIB_VERSION_STR : Z := AddrPS.d_lit_zlib_version.    
 
Definition P_FA_ZALLOC_HOOK' : Z := AddrPS.f_fa_zalloc_hook.
Definition P_FA_ZFREE_HOOK' : Z := AddrPS.f_fa_zfree_hook.
 
Definition ZD_STACK_P : Z := 16384.
 
Definition ZD_TICKS : Z := 5.
 
Definition ZSTRM_SIZE : Z := 112.

 
Definition fresh_zstream_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 P_FA_ZALLOC_HOOK'); C8 (Z_to_bv 64 P_FA_ZFREE_HOOK'); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZdStmtDP.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

  

  Definition zdiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE) \/ hook_XP a.

  

  Definition deflateInit2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m -> ArmStmtS.prelro_cells0 m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsS m pv fresh_zstream_cells -> pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE ->
      

      ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE <= ab)) ->
       
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)    
                              
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                           
                          /\ exists ma, zmsgP (zs_msg (zr_strm zr)) = Some ma
                                        /\ rw_cells psegsS m' (pv + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                 (Z_to_bv 64 P_ZLIB_VERSION_STR) (Z_to_bv 64 ZSTRM_SIZE) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_DEFLATEINIT2_) fc None m (seg_rom psegsS)).

  

  Definition deflatePending_stmtP : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
      srep_def m L HA pv z ds ->
      mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rw_cells psegsS m pendc [C4 jp] -> rw_cells psegsS m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
      bv_unsigned sp <= pendc -> bv_unsigned sp <= bitsc -> (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
      (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      evt psegsS
        (fun ms' => let '(rcv, pending, bits) := deflatePending14_m ds in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
             /\ munch [(pendc, pendc + 4); (bitsc, bitsc + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegsS m m'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp)
             

             /\ rw_cells psegsS m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
             /\ rw_cells psegsS m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_DEFLATEPENDING) fc None m (seg_rom psegsS)).

  

  Definition deflateBound_stmtP : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv slen : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc -> 0 <= slen < 2^32 ->
      evt psegsS
        (fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen))
                              a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ 0 <= deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen < 2^64
             /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegsS m m'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 slen) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_DEFLATEBOUND) fc None m (seg_rom psegsS)).

   
  Record zd_libDP : Prop := mkZdLibDP {
    zd_init2 : deflateInit2_stmtP;
    zd_pending : deflatePending_stmtP;
    zd_bound : deflateBound_stmtP
  }.
End ZdStmtDP.
