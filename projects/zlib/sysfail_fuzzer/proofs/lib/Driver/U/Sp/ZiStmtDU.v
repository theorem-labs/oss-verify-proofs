(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZiStmtDU to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.    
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition U_INFLATEINIT2_ : Z := AddrUS.f_inflateInit2_.
Definition U_INFLATEPRIME_ : Z := AddrUS.f_inflatePrime.
Definition U_INFLATEGETDICTIONARY : Z := AddrUS.f_inflateGetDictionary.
Definition U_INFLATEMARK_ : Z := AddrUS.f_inflateMark.
Definition U_INFLATERESET : Z := AddrUS.f_inflateReset.
 
Definition U_ZLIB_VERSION_STR' : Z := AddrUS.d_lit_zlib_version.    
 
Definition U_FA_ZALLOC_HOOK'' : Z := AddrUS.f_fa_zalloc_hook.
Definition U_FA_ZFREE_HOOK'' : Z := AddrUS.f_fa_zfree_hook.


Definition ZI_STACK_U : Z := 16384.
 
Definition ZI_TICKS : Z := 1.
 
Definition ZSTRM_SIZE' : Z := 112.

 
Definition fresh_zstream_cells' : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 U_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZiStmtDU.
  Context {rc : runConstT}.
   
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

  

  Definition ziiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE') \/ HookU.hook_X a.

  

  Definition inflateInit2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
       
      -2^31 <= wb < 2^31 ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                              /\ srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsUS m' pv fresh_zstream_cells'
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegsUS m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 U_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEINIT2_) fc None m (seg_rom psegsUS)).

  

  Definition zi_pure_pre (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (z : zstrm) (ist : inflate_state)
      (m : mem) (errv ra sp tp : word) (fc : bv 32) : Prop :=
    srep_inf m L HA pv z ist /\ RHEAP st LB m /\ rw_cells psegsUS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsUS m
    /\ stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47
    /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 < pv /\ pv mod 8 = 0 /\ rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE'
    /\ (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB).

  Definition zi_pure_post (X : Z -> Prop) (st : PState) (LB : list block) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (m : mem)
      (rv : Z) (z' : zstrm) (ist' : inflate_state) : machine_state -> Prop :=
    fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ RHEAP st LB m' /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) X m m'
      /\ srep_inf m' L HA pv z' ist'.

   
  Definition X_none : Z -> Prop := fun _ => False.
  Definition X_state (L : N -> option block) (ist : inflate_state) : Z -> Prop := fun a => fp_blks L (inf_blks ist) a.
  Definition X_strm_state (L : N -> option block) (pv : Z) (ist : inflate_state) : Z -> Prop := fun a => fp_strm pv a \/ fp_blks L (inf_blks ist) a.

   
  Definition inflatePrime_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv bits value : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc -> -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      evt psegsUS
        (fun ms' => let '(ist', rcv) := InflateApi2.inflatePrime_m ist bits value in
           -2^31 <= rcv < 2^31 /\ zi_pure_post (X_state L ist) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rcv z ist' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEPRIME_) fc None m (seg_rom psegsUS)).

  

  Definition inflateGetDictionary_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv dict dlp : Z) (z : zstrm) (ist : inflate_state) (junk : list byte) (jl : word),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      rw_cells psegsUS m dict [CB (Z.to_nat 32768) junk] ->
      0 < dict -> (dict + 32768 <= RERRNO \/ RERRNO + 4 <= dict) -> (dict + 32768 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dict) ->
      dict + 32768 <= lo ->
      rw_cells psegsUS m dlp [C4 jl] -> dlp mod 4 = 0 -> dlp + 4 <= ab ->
      bv_unsigned sp <= dlp -> (dlp + 4 <= dict \/ dict + 32768 <= dlp) -> (dict + 32768 <= pv \/ pv + ZSTRM_SIZE' <= dict) ->
      (dlp + 4 <= pv \/ pv + ZSTRM_SIZE' <= dlp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ (dict <= a < dict + 32768)) ->
      

      is_whave ist <= 32768 ->
      evt psegsUS
        (fun ms' => let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ Forall (fun b => 0 <= b < 256) dd /\ zlength dd <= 32768
             /\ munch [(dict, dict + 32768); (dlp, dlp + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegsUS m m'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsUS m' dict [CB (Z.to_nat 32768) (to_bytes dd ++ skipn (length dd) junk)]
             /\ rw_cells psegsUS m' dlp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
             /\ srep_inf m' L HA pv z ist)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dict) (Z_to_bv 64 dlp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEGETDICTIONARY) fc None m (seg_rom psegsUS)).

   
  Definition inflateMark_stmtU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      evt psegsUS
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_pure_post X_none st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m (InflateApi2.inflateMark_m ist) z ist ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEMARK_) fc None m (seg_rom psegsUS)).

   
  

  

   
  Record zi_libDU : Prop := mkZiLibDU {
    zi_init2 : inflateInit2_stmtU;
    zi_prime : inflatePrime_stmtU;
    zi_getdict : inflateGetDictionary_stmtU;
    zi_mark : inflateMark_stmtU
  }.
End ZiStmtDU.
