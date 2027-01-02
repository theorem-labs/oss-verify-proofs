(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Lemma wa_uE : forall a, 0 <= a < 2^64 -> bv_unsigned (Mem.wa a) = a.
Proof. intros a Ha. unfold Mem.wa. apply unsigned_lit. lia. Qed.

 
Lemma cells_keepE : forall (m m' : mem) (l h A : Z) (cs : list cell),
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' -> rw_cells psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> a < l \/ h <= a) -> rw_cells psegsUS m' A cs.
Proof.
  intros m m' l h A cs MU WM RW HR.
  apply (DrvAgree.rw_cells_magree psegsUS (fun a => a < l \/ h <= a) m m' A cs); [| exact RW | exact HR].
  intros a Ha Hp. split; [| apply WM].
  apply MU. cbn [Frame.outside]. rewrite wa_uE by exact Ha. split; [lia | exact I].
Qed.

Section DcEntryU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis GZ_RHEAP_FRAME : GzCallP.GZ_RHEAP_FRAME psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : GzCallP.GZ_RAUXV_FRAME psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : GzCallP.GZ_PRELRO_FRAME psegsUS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS
                                   RATPS prelro0S).
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Lemma dentryU : forall (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc0 : bv 32) (lo B p : Z) (g : gzst) (had : Z) (P : machine_state -> Prop),
    cpre Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 96 <= Dz -> 0 <= Tz ->
    0 < p -> p mod 8 = 0 -> p + 248 <= 2^47 ->
    gzrep psegsUS gz_defrep gz_infrep m0 (Lof d0 LBL0) p g -> gz_in_heap (Lof d0 LBL0) g (LB ++ LBL0) ->
    -2^31 <= had < 2^31 -> rw_cells psegsUS m0 (p + 168) [C4 (wz had)] ->
    (forall (m1 : mem) (j : list byte),
       Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1 -> Frame.wmono psegsUS m0 m1 -> mem_inv psegsUS m1 ->
       stk psegsUS m1 lo (bv_unsigned sp + -96) ->
       rw_cells psegsUS m1 (bv_unsigned sp + -96)
         [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       (forall ra' : word, bv_unsigned ra' mod 2 = 0 ->
          cpre (Dz - 96) 0 m1 st0 d0 LB LBL0 ra' (wz (bv_unsigned sp + -96)) tp fc0 lo B) ->
       gzrep psegsUS gz_defrep gz_infrep m1 (Lof d0 LBL0) p g ->
       rw_cells psegsUS m1 (p + 168) [C4 (wz had)] ->
       evt psegsUS P (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz 0) (wz 0) a1 a2 a3 a4 a5 a6 a7
                              (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
                              s10 s11 t3 t4 t5 t6)
                         F (wz GzDecompWalkU.GD_60) fc0 None m1 (seg_rom psegsUS))) ->
    evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (wz AddrUS.f_gz_decomp) fc0 None m0 (seg_rom psegsUS)).
  Proof using GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
    FDH FIH.
    intros Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 F fc0 lo B p g had P PRE HDz HTz Hp HP8 HPH REP HEAP HR CA HP.
    pose proof PRE as [DP XP].
    destruct DP as (RH0 & _ & _ & _ & _ & (_ & ST0 & HLO & MI0 & _) & _ & _ & HAT & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
     
    assert (FPB : forall a, gzfp (Lof d0 LBL0) p g a -> 0 <= a /\ a + 1 <= ATOP).
    { intros a [Ha|(b & k & Hb & _ & Hk & Ha)].
      - destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no' & ao' & q1 & q2 & q3 & q4 &
                         (k & Ek & Eka & Hks) & _).
        destruct HEAP as (_ & HIN & _).
        destruct (HIN (gz_self g) (or_introl eq_refl)) as (k' & Ek' & Hk'). rewrite Ek in Ek'. injection Ek' as <-.
        destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL0) m0 k RH0 Hk') as (B1 & B2 & B3). lia.
      - destruct HEAP as (_ & HIN & _).
        destruct (HIN b Hb) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
        destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL0) m0 k RH0 Hk') as (B1 & B2 & B3). lia. }
    assert (SPB : p + 248 <= ATOP).
    { assert (H : gzfp (Lof d0 LBL0) p g (p + 247)) by (left; lia).
      destruct (FPB (p + 247) H). lia. }
    rewrite <- (Z_to_bv_bv_unsigned sp) at 1.
    apply (GzDecompWalkU.gd_pro P (bv_unsigned sp) lo p had m0 F fc0 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 MI0 ST0); [lia | lia | lia | exact HP8 | exact HR | lia
      | exact CA |].
    intros m1 j MU WM MI1 ST1 FR1.
    assert (MU' : Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1)
      by (replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact MU).
    apply (HP m1 j MU' WM MI1 ST1 FR1).
    - intros ra' Hra.
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
      apply (GzDpostSeqP.gz_call_pre_push psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_TLS_BELOW
               Dz Tz (Dz - 96) 0 m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 (bv_unsigned sp - 96) lo B PRE);
        [lia | lia | lia | lia | replace (bv_unsigned sp - (bv_unsigned sp - 96)) with 96 by lia; reflexivity | lia
        | exact Hra | exact MU' | exact WM | exact MI1 |].
      replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST1.
    - apply (GzStateP.gzrep_agree psegsUS gz_defrep gz_infrep m0 m1 (Lof d0 LBL0) (Lof d0 LBL0) p g FDH FIH REP WM
               (fun b _ => eq_refl)).
      intros a Ha. destruct (FPB a Ha) as (A0 & A1). apply MU'. cbn [Frame.outside].
      rewrite wa_uE by lia. split; [lia | exact I].
    - apply (cells_keepE m0 m1 (bv_unsigned sp - 96) (bv_unsigned sp) (p + 168) _ MU' WM CA).
      intros a Ha. cbn in Ha. lia.
  Qed.
End DcEntryU.
