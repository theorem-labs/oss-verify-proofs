(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU ZiStmtDU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import hput_siteSU.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepGrant_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZMD := (MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
Definition INFLATEINIT2_DEPTH_SU : Z := ZiStmtDU.ZI_STACK_U.

Section InflateInit2SiteOSU.
  Context {rc : runConstT}.
   
  Variable zkill_def : zstrm -> deflate_state -> ZMD unit.
  Variable zkill_inf : zstrm -> inflate_state -> ZMD unit.
  Variable zkill_gz : GzStateS.gzst -> ZMD unit.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    

   
  Definition iinit_postSU (F : actxSU) (sp : Z) (frame : list cell) (d : DS) (m : mem) (c : vmc) (pv n : Z)
      (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : (option inflate_state * ZRet) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
        /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
        /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
        /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
        /\ presSU F (fun _ => False) m m'
        /\ rw_cells psegsUS m' sp frame    
        /\ match os with
           | Some ist => zr_rc zr = Z_OK /\ is_head ist = 0
                         /\ exists P : mem -> DS -> list Z -> list block -> list block -> Prop,
                              pend_lawsSU zkill_def zkill_inf zkill_gz gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU P K_INF (ZO_inf (zr_strm zr) ist) pv n
                              /\ MemInvSUc P hp F d' st' m' c
           | None => zr_rc zr <> Z_OK /\ nb = [] /\ MemInvSUc librep hp F d' st' m' c
                     /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                   /\ rw_cells psegsUS m' (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
           end.

  

  Definition inflateInit2_siteOSU_stmt : Prop :=
    forall (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (pv wb : Z) (sp : Z) (frame : list cell)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      suactx_ok F -> MemInvSUc (librepG librep) hp F d st m c -> dinv d ->
       
      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F ->
      sp mod 16 = 0 -> sp <= ac_sp F - SU_DS_FRAME -> ac_lo F + INFLATEINIT2_DEPTH_SU <= sp ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
       
      (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
      pv = mv_arena c + 16 -> rw_cells psegsUS m pv ZiStmtDU.fresh_zstream_cells' ->
      -2^31 <= wb < 2^31 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      a0 = Z_to_bv 64 pv -> a1 = Z_to_bv 64 wb -> a2 = Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR' -> a3 = Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE' ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (iinit_postSU F sp frame d m c pv (wb + WB_BIAS) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
        (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz ZiStmtDU.U_INFLATEINIT2_) fc None m (seg_rom psegsUS)).
End InflateInit2SiteOSU.
