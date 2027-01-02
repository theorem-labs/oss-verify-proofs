(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzReadPW2C.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variables f_gz_avail f_gz_look f_gz_decomp f_gz_fetch : Z.
  Variables GZAVAIL_DEPTH_S GZLOOK_DEPTH_S GZDECOMP_DEPTH_S GZFETCH_DEPTH_S : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rd_contractBK :=
    (GzReadPW2.rd_contractBK (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
       rclientS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation rd_hpostW2 := (GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep).
  #[local] Abbreviation blk_mkeep := GzReadPW2.blk_mkeep.
  #[local] Abbreviation rd_contractBKD :=
    (GzReadPW2.rd_contractBKD (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
       rclientS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation rd_contractBKDH :=
    (GzReadPW2.rd_contractBKDH (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
       rclientS bmapS gz_defrep gz_infrep).

   
  #[local] Abbreviation rdo_contractBKDH :=
    (GzReadPW2.rdo_contractBKDH (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
       rclientS bmapS gz_defrep gz_infrep).

   
  Definition gz_avail_stmtPW2 : Prop :=
    forall p g a1 a2,
      rdo_contractBKDH GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g)
        fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
        (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_how g <> COPY)
        (fun _ => True)
        (fun _ _ _ => True) GzReadP.no_buf
        snd (fun _ _ => True)
        (fun r m L m' L' => rd_hpostW2 snd p r m' L' /\ blk_mkeep g (snd r) L L'
            
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).

   
  Definition gz_look_stmtPW2 : Prop :=
    forall p g a1 a2,
      rd_contractBKDH GZLOOK_DEPTH_S GzReadP.GZLOOK_TICKS_S f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ gz_how g = LOOK
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadPW2.rd_f2s g)
        (fun _ _ _ => True) GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => rd_hpostW2 snd p r m' L' /\ blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  

  Definition gz_decomp_out_stmtPW2 : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rd_contractBKDH GZDECOMP_DEPTH_S GzReadPW2.GZDECOMP_TICKS_W f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadPW2.rd_f2s g)
        (fun m L _ => exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsS m (p + 160) [C8 (wz (blk_addr k))] /\ rw_cells psegsS m (p + 168) [C4 (wz (2 * gz_size g))])
        GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => rd_hpostW2 snd p r m' L' /\ blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

   
  Definition gz_fetch_stmtPW2 : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rd_contractBKDH GZFETCH_DEPTH_S GzReadPW2.GZFETCH_TICKS_W f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadPW2.rd_f2s g)
        (fun _ _ _ => True) GzReadP.no_buf
        snd (fun r d' => GzReadPW2.rd_f2s (snd r) d')
        (fun r L m' L' => rd_hpostW2 snd p r m' L' /\ blk_mkeep g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).
End GzReadPW2C.
