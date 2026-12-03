(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunS GzRunFacts GzRdSFuel GzReadFuelSPf GzReadDecompB GzReadDecompBPf GzReadFacts
  GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRocDSU GzHandleSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadLoopInv1bU GzReadBstoreU GzReadCopyDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadProgFactsU GzReadModelFactsU GzReadTopU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation TURN := GzReadLoopInvU.TURN_stmt.
#[local] Abbreviation LOOPM f fuel lenl acc g :=
  (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
               fuel f lenl acc g).

Section AsmPiecesU.
  Context {rc : runConstT}.
   
  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).
  #[local] Abbreviation ra1 := (Z_to_bv 64 0).

   
  Hypothesis PRE0 : GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 80 <= Dr.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis HTr0 : 0 <= Tr.
  Hypothesis MI1 : mem_inv PS m1.
  Hypothesis ST1 : stk PS m1 lo (bv_unsigned sp + -80).
  Hypothesis H_G0IN : GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0).
  Hypothesis HPRL : forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.
   
  Hypothesis H_DUL : GzReadDecompB.gz_decomp_user_runPdL_stmtB.
  Hypothesis H_DUS : GzReadDecompB.gz_decomp_user_runPdS_stmtB.

   
   
  Hypothesis H_PRE1 : GzReadLoopInvU.ZCPREU (rc:=rc) (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

  Lemma asm_spb : bv_unsigned sp <= B.
  Proof using PRE0. destruct PRE0 as ((_ & _ & _ & _ & HSPB & _) & _). exact HSPB. Qed.

  Lemma asm_store : GzReadLoopInvU.INV_STORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using PRE0 HDr H_PRE1.
    exact (GzReadLoopInv1bU.rl1_inv_store Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 m1 PRE0 HDr ra1 H_PRE1).
  Qed.

  Lemma asm_bapart : GzReadLoopInvU.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using PRE0 HDr H_ENTRY.
    exact (GzReadLoopInv1bU.rl1_bapart Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 m1 f PRE0 HDr H_ENTRY).
  Qed.

  Lemma asm_nstore : GzReadLoopInvU.INV_NSTORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using PRE0 H_ENTRY.
    exact (GzReadBstoreU.rl1_inv_nstore Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f H_ENTRY asm_spb).
  Qed.

  Lemma asm_callee : GzReadLoopInvU.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using PRE0 HDr H_PRE1 H_ENTRY H_G0IN HPRL.
    exact (GzReadLoopInv1bU.rl1_inv_callee Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
             s0 s1 s2 s3 s4 s5 s6 m1 f PRE0 HDr ra1 H_PRE1 H_ENTRY H_G0IN
             (GzReadBstoreU.rl1_pre_bstore Dr d0 LB LBL0 sp tp lo B p g0 b len f H_ENTRY HPRL)).
  Qed.

   
  Hypothesis H_LOADK : GzReadLoopInvU.LOADK_HYP_U (rc:=rc).

  Lemma asm_copyd_load : GzReadLoopInvU.COPYD_LOAD_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using PRE0 HDr H_PRE1 H_ENTRY H_G0IN HPRL H_LOADK.
    exact (GzReadCopyDU.copyd_load_okU Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
             H_ENTRY asm_spb HPRL
             (GzReadLoopInv1bU.rl1_inv_buf_client Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 m1 f PRE0 HDr H_ENTRY)
             H_LOADK asm_callee asm_bapart asm_nstore).
  Qed.

   
  Hypothesis H_THAVE : TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                         GzReadLoopInvU.C_HAVE.
  Hypothesis H_TEOF : TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                        GzReadLoopInvU.C_EOF.
  Hypothesis H_TFETCH : TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                          GzReadLoopInvU.C_FETCH.
  Hypothesis H_TGZIPD : TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                          GzReadLoopInvU.C_GZIPD.
  Hypothesis H_EXIT : GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_SKIPOK : GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Hypothesis H_INIT : GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_PGRP : GzReadLoopInvU.PGRP_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
   
  Hypothesis H_BUFJOIN : forall (m : mem) (acc : list Z),
    GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk].

   
  

  Definition asm_kc (fuel : nat) (lenl : Z) (acc : list Z) (r : Z * list Z * gzst) : GH -> SMG (list Z * gzst) :=
    fun hk => let '(rc1, bytes, g1) := r in
      if Z.of_nat (length bytes) <=? lenl
      then GzReadLoopInvU.PROG f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1 hk
      else ZIface.sret (acc, g1).

  Lemma asm_kc_run : forall fuel lenl acc r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (asm_kc fuel lenl acc r) (gz_blks (snd r)) (fun _ _ => True).
  Proof using H_DUL H_DUS.
    intros fuel lenl acc [[rc1 bytes] g1] (RH & RW). cbn [snd] in *. unfold asm_kc. cbv beta iota.
    destruct (Z.of_nat (length bytes) <=? lenl) eqn:EB.
    - apply Z.leb_le in EB.
      apply (GzRunFacts.gz_runL_weaken 8 8 8 8 ZHooksD.G0 _ (gz_blks g1) (fun r kept => GzReadRun.rrelW g1 r kept)
               (fun _ _ => True) ltac:(lia) ltac:(lia) (fun _ _ _ => I)).
      exact (GzReadProgFactsU.rp_prog_run H_DUL H_DUS f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1
               ltac:(lia) RH RW).
    - apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
  Qed.

  Lemma asm_kc_lfr : forall fuel lenl acc r, GzRunFacts.gz_lfr ZHooksD.G0 (asm_kc fuel lenl acc r).
  Proof using Type.
    intros fuel lenl acc [[rc1 bytes] g1]. unfold asm_kc. cbv beta iota.
    destruct (Z.of_nat (length bytes) <=? lenl).
    - exact (GzReadProgFactsU.rp_prog_lfr f fuel lenl acc (Z.of_nat (length bytes)) bytes (rc1 =? -1) g1).
    - apply GzRunFacts.gz_lfr_ret.
  Qed.

   
  Lemma asm_run_eq : forall {A} (m m' : GH -> SMG A) (d : DS) (st : PState) Q ms,
    m HK0 (ZHooksS.gs0 d) = m' HK0 (ZHooksS.gs0 d) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
  Proof using Type.
    intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
  Qed.

  Lemma asm_tcopyd : TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
                       GzReadLoopInvU.C_COPYD.
  Proof using PRE0 HDr H_PRE1 H_ENTRY H_G0IN HPRL H_LOADK H_DUL H_DUS H_PGRP.
    intros fuel HLOOP acc g d st LBL fc m ms HI HLP HFU HTB HC HMS.
    pose proof HC as (HV & HNE & HNL & HSZ & HCO).
    destruct HFU as (FJ & HRP).
    pose proof FJ as ((RH & MO) & RW & W & CP & QB).
    pose proof (CP HCO) as A0.
    set (lenl := len - Z.of_nat (length acc)) in *.
    assert (L0 : 0 <= Z.min lenl 4294967295) by lia.
    assert (T1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
    assert (T2 : negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false).
    { destruct (gz_eof g =? 0) eqn:E1; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:E2; [|reflexivity].
      exfalso. apply HNE. split; [apply Z.eqb_neq; exact E1 | apply Z.eqb_eq; exact E2]. }
    assert (T3 : (gz_how g =? LOOK) || (Z.min lenl 4294967295 <? 2 * gz_size g) = false).
    { apply orb_false_iff. split; [apply Z.eqb_neq; exact HNL | apply Z.ltb_ge; exact HSZ]. }
    assert (T4 : (gz_how g =? COPY) = true) by (apply Z.eqb_eq; exact HCO).
     
    assert (EM : GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) HK0
                   (S fuel) f lenl acc g (ZHooksS.gs0 d)
                 = ZIface.sbind (GzReadM.gz_load_m strerr gzerr HK0 g (Z.min lenl 4294967295))
                     (fun r => asm_kc fuel lenl acc r HK0) (ZHooksS.gs0 d)).
    { cbn [GzReadM.gz_read_loop]. cbv beta iota zeta. rewrite T1, T2, T3, T4. unfold ZIface.sbind.
      destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g (Z.min lenl 4294967295) (gz_blks g) L0 MO
                  (GzReadM.gz_rhinv_path g RH) (Permutation_refl _) (ZHooksS.gs0 d) W)
        as ([[rc1 bytes] g1] & gh1 & es & EL & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & LB2)).
      cbv beta in EL. cbn [fst snd] in LB2. rewrite EL. cbn [Prog.mbind fst snd].
      unfold asm_kc. cbv beta iota.
      rewrite (proj2 (Z.leb_le (Z.of_nat (length bytes)) lenl) ltac:(lia)). reflexivity. }
    apply (asm_run_eq _ (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min lenl 4294967295))
                                    (fun r => asm_kc fuel lenl acc r hk)) d st _ ms EM).
    assert (HTB' : GzReadLoopInvU.TICKB d0
                     (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (Z.min lenl 4294967295))
                                  (fun r => asm_kc fuel lenl acc r hk)) d).
    { destruct HTB as (rF & ghF & EW & TF). exists rF, ghF. split; [|exact TF].
      cbv beta in EW |- *. rewrite <- EM. exact EW. }
    refine (asm_copyd_load _ (asm_kc fuel lenl acc) _ 8 8 (fun r => gz_blks (snd r)) (fun _ _ _ => True)
              (asm_kc_run fuel lenl acc) (asm_kc_lfr fuel lenl acc) ltac:(lia) acc g d st LBL fc m ms _ HI HLP HC HMS
              HTB').
    intros rc1 bytes g1 d1 st1 LBL1 fc1 m' ms1 gh1 EL A1 A2 A3 A4 A5 PI PM TB1.
    destruct (GzReadFuelSPf.gz_load_fl ZHooksD.G0 strerr g _ (ZHooksS.gs0 d) ((rc1, bytes), g1) gh1
                (GzReadFuelSPf.sysok_of_wf _ W) L0 EL) as (_ & _ & LF1 & LB2 & LD).
    cbn [fst snd] in LF1, LB2, LD.
    destruct (GzReadFacts.gz_load_m_keeps strerr _ _ g _ (ZHooksS.gs0 d) rc1 bytes g1 gh1 EL)
      as (RC & _ & _ & _ & _ & _ & K7).
    assert (EB : (Z.of_nat (length bytes) <=? lenl) = true) by (apply Z.leb_le; lia).
    unfold asm_kc in TB1 |- *. cbv beta iota in TB1 |- *. rewrite EB in TB1 |- *.
    apply (H_PGRP fuel HLOOP acc bytes rc1 g1 d1 st1 LBL1 fc1 m' ms1 PI HLP RC PM); [|exact TB1].
     
    intros HLT HR0.
    destruct (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g (Z.min lenl 4294967295) (gz_blks g) L0 MO
                (GzReadM.gz_rhinv_path g RH) (Permutation_refl _) (ZHooksS.gs0 d) W)
      as ([[rc' bytes'] g1'] & gh1' & es & EL' & _ & _ & _ & _ & _ & _ & _ & _ & W1 & (_ & MO1 & CE & _)).
    cbv beta in EL'. rewrite EL in EL'. injection EL' as J1 J2 J3 J4. subst rc' bytes' g1' gh1'.
    cbn [fst snd] in MO1, CE.
    pose proof (K7 RH) as RH1.
    pose proof CE as CE0.
    destruct CE as (_ & _ & _ & _ & _ & _ & _ & _ & CA & _ & CH & _ & CW & _).
    assert (QG : GzReadFuelSPf.qm g1 gh1 = GzReadFuelSPf.qm g (ZHooksS.gs0 d) - 2 * Z.of_nat (length bytes))
      by (unfold GzReadFuelSPf.qm; rewrite LD, CA; lia).
    assert (FJ1 : GzReadFuelSPf.fj g1 gh1).
    { split; [exact (conj RH1 MO1)|]. split; [exact (GzReadFuelSPf.rdW_core g1 g CE0 RW)|].
      split; [exact W1|]. split; [intros _; rewrite CA; exact A0|].
      pose proof (GzReadFuelSPf.qm_nonneg g (ZHooksS.gs0 d) RH). lia. }
    assert (GS : ZHooksS.gs_sys (ZHooksS.gs0 d1) = ZHooksS.gs_sys gh1) by exact A4.
    set (gx := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + Z.of_nat (length bytes)) (gz_skip g1) g1).
    assert (JX : GzReadFuelSPf.fj gx gh1) by exact (GzReadFuelSPf.xfer_pos_fj g1 gh1 _ FJ1).
    split.
    - destruct JX as (X1 & X2 & X3 & X4 & X5). split; [exact X1|]. split; [exact X2|].
      split; [rewrite GS; exact X3|]. split; [exact X4|]. unfold GzReadFuelSPf.qm in *. rewrite GS. exact X5.
    - assert (RE : GzReadFuelSPf.rphi (lenl - Z.of_nat (length bytes)) gx (ZHooksS.gs0 d1)
                   = 4 * (lenl - Z.of_nat (length bytes)) + GzReadFuelSPf.fm g1 gh1 + 3 * GzReadFuelSPf.hz g1
                     + 3 * GzReadFuelSPf.ez g1).
      { unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite GS. reflexivity. }
      rewrite RE.
      assert (FW0 : GzReadFuelSPf.fw g = 0) by (unfold GzReadFuelSPf.fw; rewrite HCO; reflexivity).
      assert (FW1 : GzReadFuelSPf.fw g1 = 0) by (unfold GzReadFuelSPf.fw; rewrite CW, HCO; reflexivity).
      assert (HZ : GzReadFuelSPf.hz g = 1) by (unfold GzReadFuelSPf.hz; rewrite HV; reflexivity).
      assert (HZ1 : GzReadFuelSPf.hz g1 = 1) by (unfold GzReadFuelSPf.hz; rewrite CH, HV; reflexivity).
      assert (EZ : GzReadFuelSPf.ez g = 1).
      { unfold GzReadFuelSPf.ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
        apply andb_true_iff in X as (X1 & X2). apply negb_true_iff in X2. exfalso. apply HNE.
        split; [apply Z.eqb_neq; exact X2 | apply Z.eqb_eq; exact X1]. }
      assert (EZ1 : 0 <= GzReadFuelSPf.ez g1 <= 1)
        by (unfold GzReadFuelSPf.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
      unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm in HRP |- *. rewrite QG, FW1, HZ1. rewrite FW0, HZ, EZ in HRP.
      destruct bytes as [|b0 bs].
      + assert (EF : gz_eof g1 <> 0).
        { refine (GzReadFuelSPf.gz_load_eof ZHooksD.G0 strerr g _ (ZHooksS.gs0 d) ((rc1, []), g1) gh1
                    (GzReadFuelSPf.sysok_of_wf _ W) L0 EL _ eq_refl). cbn [fst]. lia. }
        assert (EZ0 : GzReadFuelSPf.ez g1 = 0).
        { unfold GzReadFuelSPf.ez. rewrite CA, A0. cbn.
          destruct (gz_eof g1 =? 0) eqn:Y; [apply Z.eqb_eq in Y; contradiction | reflexivity]. }
        rewrite EZ0. cbn [length Z.of_nat] in *. lia.
      + cbn [length] in *. lia.
  Qed.

   
  Lemma asm_piecesU :
    TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE
    /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF
    /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH
    /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_COPYD
    /\ TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD
    /\ GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
    /\ GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
    /\ GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
    /\ (forall (m : mem) (acc : list Z),
          GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk])
    /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
          GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True))
    /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
          GzRunFacts.gz_runL 7 7 ZHooksD.G0
            (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk)) (gz_blks g)
            (fun _ _ => True))
    /\ (forall g : gzst,
          GzRunFacts.gz_lfr ZHooksD.G0
            (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadModelFactsU.TAIL len r hk)))
    /\ (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
          GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.FUELR f len g d).
  Proof using PRE0 HDr H_PRE1 H_ENTRY H_G0IN HPRL H_LOADK H_DUL H_DUS H_THAVE H_TEOF H_TFETCH H_TGZIPD H_EXIT H_SKIPOK
    H_INIT H_PGRP H_BUFJOIN.
    refine (conj H_THAVE (conj H_TEOF (conj H_TFETCH (conj asm_tcopyd (conj H_TGZIPD (conj H_EXIT (conj H_SKIPOK
              (conj H_INIT (conj H_BUFJOIN (conj _ (conj _ (conj _ _)))))))))))).
    - exact (GzReadModelFactsU.rmfU_looprun len f H_DUL H_DUS).
    - exact (GzReadModelFactsU.rmfU_ltrun len f H_DUL H_DUS).
    - exact (GzReadModelFactsU.rmfU_ltlfr len f).
    - exact (GzReadModelFactsU.rmfU_fueli Dr d0 LB LBL0 sp tp lo B p g0 b len f H_ENTRY).
  Qed.
End AsmPiecesU.

Section AsmTopU.
  Context {rc : runConstT}.

   
  Definition RD_ENTRYU (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word)
      (fc0 : bv 32) (lo B p : Z) (g0 : gzst) (b len : Z) (m1 : mem) (f : nat) : Prop :=
    GzReadLoopInvU.ZCPREU (rc:=rc) Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B /\ 80 <= Dr
    /\ Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m0 m1 /\ Frame.wmono PS m0 m1
    /\ GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f
    /\ 0 <= Tr /\ mem_inv PS m1 /\ stk PS m1 lo (bv_unsigned sp + -80)
    /\ GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0)
    /\ (forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
          (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb).

   
  Hypothesis H_THAVE : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_HAVE.
  Hypothesis H_TEOF : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF.
  Hypothesis H_TFETCH : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_FETCH.
  Hypothesis H_TGZIPD : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    TURN (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_GZIPD.
  Hypothesis H_EXIT : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_SKIPOK : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    GzReadLoopInvU.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Hypothesis H_INIT : forall Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    GzReadLoopInvU.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_PGRP : forall Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    GzReadLoopInvU.PGRP_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
   
  Hypothesis H_PUSH : forall Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f,
    RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f ->
    GzReadLoopInvU.ZCPREU (rc:=rc) (Dr - 80) 0 m1 st0 d0 LB LBL0 (Z_to_bv 64 0) (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc0
      lo B.
   
  Hypothesis H_LOADK : GzReadLoopInvU.LOADK_HYP_U (rc:=rc).
   
  Hypothesis H_BUFJOIN : forall (b len : Z) (m : mem) (acc : list Z),
    GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk].
   
  Hypothesis H_AFTER_MAIN : GzReadTopU.RC_AFTER_MAIN_U (rc:=rc).
  Hypothesis H_AFTER_SKIP : GzReadTopU.RC_AFTER_SKIP_U (rc:=rc).
  Hypothesis H_LEN0 : GzReadTopU.RD_LEN0_U (rc:=rc).

   
  Lemma rd_piecesU : GzReadTopU.RD_PIECES_U (rc:=rc).
  Proof using H_THAVE H_TEOF H_TFETCH H_TGZIPD H_EXIT H_SKIPOK H_INIT H_PGRP H_PUSH H_LOADK H_BUFJOIN.
    unfold GzReadTopU.RD_PIECES_U.
    intros Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
           PRE0 HDr MU1 WM1 HEN HTr0 MI1 ST1 HG0 HPRL.
    assert (RE : RD_ENTRYU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f)
      by exact (conj PRE0 (conj HDr (conj MU1 (conj WM1 (conj HEN (conj HTr0 (conj MI1 (conj ST1 (conj HG0 HPRL))))))))).
    eapply (asm_piecesU Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f).
    all: first
      [ exact PRE0 | exact HDr | exact HEN | exact HG0 | exact HPRL | exact H_LOADK
      | exact GzReadDecompBPf.gz_decomp_user_runPdL_B | exact GzReadDecompBPf.gz_decomp_user_runPdS_B
      | exact (H_PUSH Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len m1 f RE)
      | exact (H_THAVE Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_TEOF Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_TFETCH Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_TGZIPD Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_EXIT Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_SKIPOK Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_INIT Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f RE)
      | exact (H_PGRP Dr Tr m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f RE)
      | exact (H_BUFJOIN b len) ].
  Qed.

   
  Theorem gz_read_U : GzReadTopU.GZ_READ_U (rc:=rc).
  Proof using H_THAVE H_TEOF H_TFETCH H_TGZIPD H_EXIT H_SKIPOK H_INIT H_PGRP H_PUSH H_LOADK H_BUFJOIN H_AFTER_MAIN
    H_AFTER_SKIP H_LEN0.
    exact (GzReadTopU.gz_read_topU rd_piecesU H_AFTER_MAIN H_AFTER_SKIP H_LEN0
             GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B).
  Qed.
End AsmTopU.
