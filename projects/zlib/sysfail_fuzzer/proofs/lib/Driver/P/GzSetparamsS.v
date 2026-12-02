(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition GZSETPARAMS_TICKS : Z := 16.

Section GzSetparams.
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
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
   
  Variable strerror_m : Z -> list Z.
   
  Variable f_gzsetparams : Z.
  Variable GZSETPARAMS_STACK_S : Z.

   
  Definition gzsetparams_z (g : gzst) (level strategy : Z) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) strerror_m g level strategy).

   
  Definition gzsp_handle (m : mem) (bl : list (N * (bptr * Z))) (LBL : list block) (p : Z) (g : gzst) : Prop :=
    GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) m (bmapS bl LBL) p g
    /\ GzStateP.gz_in_heap (bmapS bl LBL) g LBL.

  

  Definition gzsetparams_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block)
      (bl : list (N * (bptr * Z))) (p : Z) (g : gzst) (lo : Z) (m : mem) (B : Z) (d : DS)
      : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (GzStateP.gzfp (bmapS bl LBL) p g) lo m st' d' m' LBL' fc' B
      /\ GzCallP.gz_bkeep d d' LBL (GzStateP.gzfp (bmapS bl LBL) p g)    
      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'                           
      /\ gzsp_handle m' (DState.d_blocks d') LBL' p g'.

   
  Definition gzsetparams_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : gzst) (level strategy lo B : Z),
      bv_unsigned a0 = p ->
      0 < p ->
      bv_signed a1 = level -> gz_s32 level -> bv_signed a2 = strategy -> gz_s32 strategy ->
      gzsp_handle m (DState.d_blocks d) LBL p g ->
      GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZSETPARAMS_STACK_S GZSETPARAMS_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzsetparams_z g level strategy d) st
        (gzsetparams_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL (DState.d_blocks d) p g lo m B d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gzsetparams) fc None m (seg_rom psegsS)).
End GzSetparams.
