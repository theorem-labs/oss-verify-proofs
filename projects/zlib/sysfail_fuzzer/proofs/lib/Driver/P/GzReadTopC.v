(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP AddrPS GzZrW2 GzZrC0 GzZrC1 GzZrC1b GzZrC9a
  GzReadTopW1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section ReadExit.
  Context {rc : runConstT}.

  

  Lemma rd_exit : forall (D T : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word)
      (fc0 : bv 32) (lo B : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
      (Xk X : Z -> Prop) (v : Z) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (ra' t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' t3 t4 t5 t6 : word) (F' : bvmap 5 word)
      (QF : mem -> list block -> Prop),
    GzZrC0.ZCPRE D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 48 <= D ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL0 Xk lo m1 stF dF mF LBLF fcF B ->
    rw_cells PS mF (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra) ->
    (forall a, Xk a -> X a \/ bv_unsigned sp - 48 <= a < bv_unsigned sp) ->
    GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 dF LBL0 LBLF ->
    -2^31 <= v < 2^31 -> QF mF LBLF ->
    evt PS (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F'' : bvmap 5 word)
                (fc' : bv 32) (m' : mem) (LBL' : list block),
              ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                            s8 s9 s10 s11 t3' t4' t5' t6') F'' (ret_pc ra) fc' None m' (seg_rom PS)
              /\ GzZrC1.ZCPOSTC sp tp LB LBL0 X lo m0 stF dF m' LBL' fc' B
              /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 dF LBL0 LBL'
              /\ QF m' LBL')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 v) s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3'
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrPS.f_gzread + 248)) fcF None mF (seg_rom PS)).
  Proof.
    intros D T m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xk X v mF stF dF LBLF
      fcF ra' t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' t3 t4 t5 t6 F' QF PRE HD MU1 WM1 CP FR HX LK Hv HQ.
    destruct (GzZrC1b.zcpre_mem D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    rewrite Espk in STF.
    pose proof (bv_unsigned_in_range _ sp) as SPU. unfold bv_modulus in SPU. cbn in SPU.
    apply (GzReadTopW1.rdt_exit ra s0 s1 s2 s3 ra' gp tp t0 t1 t2 s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F' fcF mF (bv_unsigned sp) lo v j _ Hv FR STF ltac:(lia) ltac:(lia)).
    intros STE.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [rewrite Z_to_bv_bv_unsigned; reflexivity|].
    split.
    - apply (GzZrC9a.zpost_wf D T m0 st0 d0 LB LBL0 ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc0 fcF lo B m1 mF mF Xk
               X stF dF LBLF PRE).
      + rewrite Espk. lia.
      + intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
      + exact WM1.
      + exact CP.
      + intros x _ _. reflexivity.
      + apply wmono_refl.
      + exact MIF.
      + rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
        cbn [GzZrW2.zfr cells_size csize] in STK.
        replace (bv_unsigned sp - 48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in STK by lia.
        exact STK.
      + intros a Ha. rewrite Espk. exact (HX a Ha).
    - split; [exact LK| exact HQ].
  Qed.
End ReadExit.
