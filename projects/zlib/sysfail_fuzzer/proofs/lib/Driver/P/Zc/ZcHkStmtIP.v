(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiEndWalkP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition ziicX (pv : Z) (a : Z) : Prop := (pv + 12 <= a < pv + ZiStmtDP.ZSTRM_SIZE') \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

Section ZcHkStmtIP.
  Context {rc : runConstT}.



  Definition inflateInit__zcP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word)
           (fc : bv 32) (lo ab pv : Z) (errv nin : word) (junk1 junk2 : list byte),
      RHEAP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->   Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->

      rw_cells psegsS m pv [C8 nin; C4 (Z_to_bv 64 0); CB 52 junk1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                           CB 24 junk2] ->
      pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= ab)) ->
      pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      implM psegsS (zliftZC raw_malloc raw_free req_zc G0
                     (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'


             /\ d' = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t d'))))
                                         (nb ++ d_blocks d)) (d_alloc_n d')
             /\ (DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d) \/ DslZlibS.zt_errno (d_t d') = DslZlibS.ENOMEM)
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziicX pv) m m'
             /\ wr_at psegsS m' pv ZiStmtDP.ZSTRM_SIZE'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)




                              /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv
                                   (zr_strm zr) ist
                              /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_inflateInit_) fc None m (seg_rom psegsS)).



  Definition inflateEnd_hkP (hk : ZRepP.hook_kind) (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (HA : Z -> option Z)
           (s : inflate_state) (z : zstrm) (pv : Z),
      ZiRepP.srep_inf_h hk m (LibBlkMap.bmap (d_blocks d) LBL) HA pv z s ->
      RHEAP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiEndWalkP.IE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rclient_range (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) (bv_unsigned sp) pv ZiStmtDP.ZSTRM_SIZE' -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= lo \/ bv_unsigned sp <= pv) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk' => Inflate.inflateEnd_m hk' s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ zr = zret0 z Z_OK
             /\ d' = sd_alloc_n (sd_blocks d (LibBlkMap.brems (ZiEndWalkP.ie_frees s) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsS m' (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 0)]
             /\ rpres (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrPS.o_z_stream__state <= a < pv + AddrPS.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_inflateEnd) fc None m (seg_rom psegsS)).





  Definition inflateEnd_hkP_e (hk : ZRepP.hook_kind) (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (HA : Z -> option Z)
           (s : inflate_state) (z : zstrm) (pv : Z),
      ZiRepP.srep_inf_h hk m (LibBlkMap.bmap (d_blocks d) LBL) HA pv z s ->
      RHEAP st (LB ++ LBL) m -> LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsS m RERRNO [C4 errv] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiEndWalkP.IE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rclient_range (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) (bv_unsigned sp) pv ZiStmtDP.ZSTRM_SIZE' -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= lo \/ bv_unsigned sp <= pv) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk' => Inflate.inflateEnd_m hk' s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st')) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried
             /\ frm0 fc' /\ zr = zret0 z Z_OK
             /\ d' = sd_alloc_n (sd_blocks d (LibBlkMap.brems (ZiEndWalkP.ie_frees s) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsS m' (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 0)]
             /\ rpres (LB ++ LibBlkMap.lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrPS.o_z_stream__state <= a < pv + AddrPS.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_inflateEnd) fc None m (seg_rom psegsS)).
End ZcHkStmtIP.
