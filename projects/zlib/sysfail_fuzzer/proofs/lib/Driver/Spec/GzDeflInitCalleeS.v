(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

 
Definition GZ_DEFLATEINIT2_TICKS : Z := 5.

 
Definition gzdi_win (pv : Z) (a : Z) : Prop := pv + 16 <= a < pv + 24 \/ pv + 40 <= a < pv + 112.

Section GzDeflInitCallee.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
   
  Variables (f_deflateInit2 ver_S DINIT_STACK_S : Z).

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  

  Definition gzdi_res (pv : Z) (d d' : DS) (LBL LBL' : list block) (m' : mem) (os : option DeflateState.deflate_state)
      (zr : ZIface.ZRet) : Prop :=
    match os with
    | Some ds =>
        ZIface.zr_rc zr = ZIface.Z_OK
        /\ gz_defrep m' (bmapS (DState.d_blocks d') LBL') pv (ZIface.zr_strm zr) ds
        /\ ZdRdiBlkDefU.dsk_blk ds
        /\ DeflateState.ds_gzhead ds = 0
        /\ (forall b, In b (gz_def_blks ds) ->
              DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d'
              /\ exists k, bmapS (DState.d_blocks d') LBL' b = Some k /\ In k LBL')
        /\ exists j1 j2 : list byte,
             rw_cells psegsS m' (pv + 16) [CB 8 j1] /\ rw_cells psegsS m' (pv + 40) [CB 72 j2]
    | None =>
        ZIface.zr_rc zr <> ZIface.Z_OK /\ LBL' = LBL
        /\ exists j1 j2 : list byte,
             rw_cells psegsS m' (pv + 16) [CB 8 j1] /\ rw_cells psegsS m' (pv + 40) [CB 72 j2]
    end.

  

  Definition dinit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (pv lo B : Z)
      (m : mem) (d : DS) : (option DeflateState.deflate_state * ZIface.ZRet) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(r, d') := res in let '(os, zr) := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (ZIface.zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom psegsS)
        /\ -2^31 <= ZIface.zr_rc zr < 2^31
        /\ cpost sp tp LB LBL (gzdi_win pv) lo m st' d' m' LBL' fc' B
        /\ GzCallP.gz_bkeep d d' LBL (fun _ => False)
        /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
        /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + GZ_DEFLATEINIT2_TICKS
        /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
        /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
        /\ gzdi_res pv d d' LBL LBL' m' os zr.

   
   
   
  Definition dinit_gz_spec_zS_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (pv level strategy lo B : Z) (junk0 junk1 : list byte),
       
      rw_cells psegsS m pv [CB 64 junk0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv ->
      (exists k, In k (LB ++ LBL) /\ blk_addr k <= pv /\ pv + 112 <= blk_addr k + blk_size k) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
      cpre DINIT_STACK_S GZ_DEFLATEINIT2_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS
        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0) level 8 31 8 strategy)
           d) st
        (dinit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL pv lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz 31) (wz 8) (wz strategy) (wz ver_S) (wz 112)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz f_deflateInit2) fc None m (seg_rom psegsS)).
End GzDeflInitCallee.
