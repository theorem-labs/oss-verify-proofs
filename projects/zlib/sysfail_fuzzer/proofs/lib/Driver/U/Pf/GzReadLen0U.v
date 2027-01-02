(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 ZliftSKitP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzReadFrameHU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require WStr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU GzReadLoopInvU GzReadLoopInv1bU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Lemma rl0_munch1_word : forall (m m' : mem) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.

Lemma rl0_magree_of_munch1 : forall (m m' : mem) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' ->
  DrvAgree.magree psegsUS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

Lemma rl0_implM : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  Exec.evt psegsUS (Q (r, d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                          (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

Lemma rl0_cb0_nil : forall (m : mem) b (junk : list byte), rw_cells psegsUS m b [CB 0 junk] -> junk = [].
Proof.
  intros m b junk ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as [WF _].
  destruct junk; [reflexivity| discriminate WF].
Qed.

 
Definition l0_ret (lo : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ Frame.munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m' /\ Frame.wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' lo (bv_unsigned sp).

Lemma grd_len0UZ : forall (lo SP : Z)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsUS m lo SP -> lo <= SP - 80 -> mem_inv psegsUS m ->
  Exec.evt psegsUS (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
      ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS)
      /\ Frame.munch [(SP + -80, SP)] m m' /\ Frame.wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SP)
    (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_read) fc None m (seg_rom psegsUS)).
Proof.
  intros until m. intros STK LO MI.
  apply (GzReadWalkU.gr_pro0 _ SP lo m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 MI STK LO).
  intros m' j MU WM MI' ST' FR.
  apply GzReadWalkU.gr_1b4.
  apply (GzReadWalkU.gr_epi _ SP lo j ra s0 s1 s2 s3 s4 s5 s6 m' F fc); [exact MI' | exact ST' | lia | exact FR |].
  intros ST2. apply Exec.evt_done.
  exists t0, t1, t2, a1, (Z_to_bv 64 0), a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'| exact ST2].
Qed.

Lemma grd_len0U : forall (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> mem_inv psegsUS m ->
  Exec.evt psegsUS (l0_ret lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_gz_read) fc None m (seg_rom psegsUS)).
Proof.
  intros until m. intros STK LO MI.
  pose proof (grd_len0UZ lo (bv_unsigned sp) ra gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m STK LO MI) as H.
  rewrite Z_to_bv_bv_unsigned in H. exact H.
Qed.

Section ReadLen0.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZREAD_DEPTH_S : Z.

  Hypothesis HDR : 80 <= GZREAD_DEPTH_S.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  Hypothesis BMAP_IN : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

  Lemma rl0_callpost : forall (D TICKS k : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B q : Z) (X : Z -> Prop),
    bv_unsigned sp = q -> 0 <= k <= D ->
    @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < q - k \/ q <= a) m m' ->
    Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st d m' LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS k m m' st d LB LBL ra sp tp fc lo B q X Hq Hk Hpre Uq MA WM MI' ST'. subst q.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [|exact (conj (conj HFRM HBRK) (conj HND HIDS))].
    split; [exact MI'|]. split; [exact ST'|].
    split; [apply (GZ_RAUXV_FRAME m m' B HAUX WM); intros x Hx; apply Uq; lia|].
    split; [apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m' HR WM); intros x Hx; apply Uq; lia|].
    split; [exact HL|].
    split; [apply (GZ_RPRES_STK (LB ++ LBL) lo (bv_unsigned sp) _ m m' HATOP
                     (fun k Hk => proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hk))) WM);
            intros x Hx; apply Uq; lia|].
    split; [apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m' _ MA); [| exact HSYS];
            intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
    split; [apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
    split; [apply (GZ_SCHED_FRAME m m' d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
    exact (fun k Hk => or_introl Hk).
  Qed.

  Lemma rl0_reppost : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (lo q k : Z),
    0 <= p -> 0 <= k -> ATOP <= lo -> lo <= q - k -> q < 2^64 ->
    RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m L p g ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    Frame.wmono psegsUS m m' ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m' L p g.
  Proof using FDH FIH GZ_RHEAP_BELOW.
    intros m m' L p g st LB lo q k Hp H0k HATOP Hlo Hq HR HIH Hrep Uq WM.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (_ & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha. apply Uq. rewrite wa_unsigned.
      + destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (_ & _ & HBk). lia.
      + destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.

  Lemma gz_read_len0U : forall (p : Z) (g : gzst) (a1 a2 : word) (b : Z) (f sf : nat)
      (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop),
    (forall x, hpre x -> GzReadM.gz_rhinv x /\ GzReadRun.gz_wq x /\ GzReadRun.gz_ui x
                         /\ (GzStateS.gz_how x = GzStateS.COPY -> GzStateS.gz_avail_in x = 0)) ->
    (forall m L tp, xpre m L tp -> exists junk, rw_cells psegsUS m b [CB 0 junk]) ->
    bv_unsigned a2 = 0 ->
    GzReadPW2.rd_contractBKD (rc:=rc) psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_S GzReadP.GZREAD_TICKS_S AddrUS.f_gz_read
      (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 0 g)
      (fun r => Z.of_nat (length (fst r))) p g a1 a2 hpre dpre xpre (GzReadP.in_buf b 0)
      (fun r L m' L' => GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p r m' L'
         /\ GzReadP.buf_bytes psegsUS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat 0) junk]) /\ Z.of_nat (length (fst r)) <= 0).
  Proof using BMAP_IN FDH FIH GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME
              HDR.
    intros p g a1 a2 b f sf hpre dpre xpre HP HX Ha2.
    unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hh _ Hx _ _.
    destruct Hargs as (Ha0 & -> & ->).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    destruct (HP g Hh) as (HRH & HWQ & HUI & HCP).
    destruct (HX m L tp Hx) as (junk & HJ).
    apply rl0_implM with (r := (@nil Z, g)); [reflexivity|].
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre0).
    destruct Hdpre as (HR & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    destruct Hxpre0 as (_ & _ & _ & _ & HB47 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    assert (Ea2 : a2 = Z_to_bv 64 0) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
    subst a2.
    eapply Exec.evt_mono.
    { exact (grd_len0U lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m HSTK ltac:(lia) HMI). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                & Ems & MU & WM & MI' & ST').
    subst ms'. cbv beta iota.
    set (q := bv_unsigned sp) in *.
    assert (Uq : forall x : word, (bv_unsigned x < q + -80 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x0 Hx0; exact (rl0_munch1_word m m' (q + -80) q x0 MU Hx0)).
    pose proof (rl0_magree_of_munch1 m m' (q + -80) q MU WM) as MA.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (rl0_callpost GZREAD_DEPTH_S GzReadP.GZREAD_TICKS_S 80 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl
                     ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [unfold GzCallP.gz_lkeep; intros x0 e k4 _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    assert (HJ' : rw_cells psegsUS m' b [CB 0 junk]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MA HJ). cbn [cells_size csize]. intros a Ha. lia. }
    pose proof (rl0_cb0_nil m b junk HJ) as Ej. subst junk.
    split.
    { split; [split|].
      - exact (rl0_reppost m m' L p g st (LB ++ LBL) lo q 80 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia)
                 HR HIH Hrep Uq WM).
      - exact HRH.
      - exact (conj HWQ (conj HUI HCP)). }
    split; [exact HJ'|].
    split; [intros b0 _ _; reflexivity|].
    split; [exists []; exact HJ'|].
    cbn. lia.
  Qed.

  Lemma gz_read_len0BU : forall (TICKS : Z) (p : Z) (g : gzst) (a1 a2 : word) (b : Z) (f sf : nat)
      (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop),
    (forall x, hpre x -> GzReadM.gz_rhinv x /\ GzReadRun.gz_wq x /\ GzReadRun.gz_ui x
                         /\ (GzStateS.gz_how x = GzStateS.COPY -> GzStateS.gz_avail_in x = 0)) ->
    (forall m L tp, xpre m L tp -> exists junk, rw_cells psegsUS m b [CB 0 junk]) ->
    bv_unsigned a2 = 0 ->
    GzReadPW2.rd_contractBKDB (rc:=rc) psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_S TICKS AddrUS.f_gz_read
      (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 0 g)
      (fun r => Z.of_nat (length (fst r))) p g a1 a2 hpre dpre xpre (GzReadP.in_buf b 0) (fun r => snd r)
      (fun r L m' L' => GzReadPW2.rd_hpostW2 psegsUS gz_defrep gz_infrep snd p r m' L'
         /\ GzReadP.buf_bytes psegsUS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat 0) junk]) /\ Z.of_nat (length (fst r)) <= 0).
  Proof using BMAP_IN FDH FIH GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME
              HDR.
    intros TICKS p g a1 a2 b f sf hpre dpre xpre HP HX Ha2.
    unfold GzReadPW2.rd_contractBKDB, GzReadPW2.rdo_contractBKDB.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hh _ Hx _ _.
    destruct Hargs as (Ha0 & -> & ->).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    destruct (HP g Hh) as (HRH & HWQ & HUI & HCP).
    destruct (HX m L tp Hx) as (junk & HJ).
    apply rl0_implM with (r := (@nil Z, g)); [reflexivity|].
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre0).
    destruct Hdpre as (HR & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    destruct Hxpre0 as (_ & _ & _ & _ & HB47 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    assert (Ea2 : a2 = Z_to_bv 64 0) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
    subst a2.
    eapply Exec.evt_mono.
    { exact (grd_len0U lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m HSTK ltac:(lia) HMI). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                & Ems & MU & WM & MI' & ST').
    subst ms'. cbv beta iota.
    set (q := bv_unsigned sp) in *.
    assert (Uq : forall x : word, (bv_unsigned x < q + -80 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x0 Hx0; exact (rl0_munch1_word m m' (q + -80) q x0 MU Hx0)).
    pose proof (rl0_magree_of_munch1 m m' (q + -80) q MU WM) as MA.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (rl0_callpost GZREAD_DEPTH_S TICKS 80 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl
                     ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [unfold GzCallP.gz_lkeep; intros x0 e k4 _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    split.
    { destruct HIH as (NDb & HIN & INJ). split; [exact NDb|]. split; [| exact INJ].
      intros b0 Hb0. destruct (HIN b0 Hb0) as (k & Ek & _). exists k. split; [exact Ek| exact (BMAP_IN _ _ _ _ Ek)]. }
    split; [intros x0 e Lx; left; exact Lx|].
    assert (HJ' : rw_cells psegsUS m' b [CB 0 junk]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MA HJ). cbn [cells_size csize]. intros a Ha. lia. }
    pose proof (rl0_cb0_nil m b junk HJ) as Ej. subst junk.
    split.
    { split; [split|].
      - exact (rl0_reppost m m' L p g st (LB ++ LBL) lo q 80 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia)
                 HR HIH Hrep Uq WM).
      - exact HRH.
      - exact (conj HWQ (conj HUI HCP)). }
    split; [exact HJ'|].
    split; [intros b0 _ _; reflexivity|].
    split; [exists []; exact HJ'|].
    cbn. lia.
  Qed.
End ReadLen0.

 
Section ReadLen0C.
  Context {rc : runConstT}.
  Lemma gz_read_len0BUC : forall (D TICKS : Z), 80 <= D ->
    forall (p : Z) (g : gzst) (a1 a2 : word) (b : Z) (f sf : nat)
      (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop),
    (forall x, hpre x -> GzReadM.gz_rhinv x /\ GzReadRun.gz_wq x /\ GzReadRun.gz_ui x
                         /\ (GzStateS.gz_how x = GzStateS.COPY -> GzStateS.gz_avail_in x = 0)) ->
    (forall m L tp, xpre m L tp -> exists junk, rw_cells psegsUS m b [CB 0 junk]) ->
    bv_unsigned a2 = 0 ->
    GzReadPW2.rd_contractBKDB (rc:=rc) psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC D TICKS AddrUS.f_gz_read
      (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 0 g)
      (fun r => Z.of_nat (length (fst r))) p g a1 a2 hpre dpre xpre (GzReadP.in_buf b 0) (fun r => snd r)
      (fun r L m' L' => GzReadPW2.rd_hpostW2 psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC snd p r m' L'
         /\ GzReadP.buf_bytes psegsUS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (exists junk, rw_cells psegsUS m' b [CB (Z.to_nat 0) junk]) /\ Z.of_nat (length (fst r)) <= 0).
  Proof.
    intros D TICKS HD.
    apply gz_read_len0BU.
    all: first [ exact HD | exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rheap_belowU
               | exact GzCallConcU.gzc_rpres_stkU | exact GzCallConcU.gzc_rauxv_frameU
               | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU
               | exact GzReadFrameHU.gz_defrepC_heap_frame | exact GzReadFrameHU.gz_infrepC_heap_frame
               | exact LibBlkMap.bmap_In ].
  Qed.
End ReadLen0C.

 
Lemma rtu_ncell : forall (m : mem) (q : Z) (j : list byte) (rest : list cell),
  rw_cells psegsUS m q (CB 16 j :: rest) -> exists w12 : word, rw_cells psegsUS m (q + 12) [C4 w12].
Proof.
  intros m q j rest H.
  change (CB 16 j :: rest) with ([CB 16 j] ++ rest) in H.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [H1 _].
  pose proof H1 as ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as [LJ _].
  exists (le_bytes_to_word (skipn 12 j)).
  assert (L4 : length (skipn 12 j) = 4%nat) by (rewrite length_skipn; lia).
  assert (H2 : rw_cells psegsUS m q [CB 12 (firstn 12 j); C4 (le_bytes_to_word (skipn 12 j))]).
  { apply (GzReadBridgeU.rw_cells_rebytes _ _ _ _ H1).
    - cbn [cells_wf cell_wf]. rewrite length_firstn. repeat split; lia.
    - cbn [cells_bytes cbytes]. rewrite (WStr.le4_of_bytes _ L4). rewrite !app_nil_r. apply firstn_skipn. }
  change [CB 12 (firstn 12 j); C4 (le_bytes_to_word (skipn 12 j))]
    with ([CB 12 (firstn 12 j)] ++ [C4 (le_bytes_to_word (skipn 12 j))]) in H2.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H2) as [_ H3].
  replace (q + 12) with (q + Z.of_nat (cells_size [CB 12 (firstn 12 j)])) by (cbn; lia). exact H3.
Qed.

Section TurnKit.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
  #[local] Abbreviation INVK := (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVR := (@GzReadLoopInvU.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_NSTORE : @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.

   
  Lemma rtu_ncell_inv : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    exists w12 : word, rw_cells PS m (bv_unsigned sp + -80 + 12) [C4 w12].
  Proof using Type.
    intros m st d LBL fc g IK.
    destruct (GzReadLoopInv1bU.rl1_inv_frame Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (j & FR).
    exact (rtu_ncell m _ j _ FR).
  Qed.

   
  Lemma rtu_nstore_invr : forall (m m' : mem) st d LBL fc g acc (w : word),
    INVR m st d LBL fc g acc -> Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ (bv_unsigned sp - 68 <= bv_unsigned x < bv_unsigned sp - 64) -> m' x = m x) ->
    rw_cells PS m' (bv_unsigned sp - 68) [C4 w] ->
    INVR m' st d LBL fc g acc.
  Proof using H_ENTRY H_NSTORE.
    intros m m' st d LBL fc g acc w (IK & RH & BU & PO & BA) WM MI AG NC.
    pose proof H_ENTRY as (P0 & PM8 & P248 & IMG & LOSP & SP63 & (LEN0 & LENM) & B0 & B64 & BNS & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    refine (conj (H_NSTORE m m' st d LBL fc g w IK WM MI AG NC) (conj _ (conj _ (conj PO BA)))).
    - destruct RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
      refine (conj _ (conj HEAP (conj RHE (conj RW (conj CPY (conj F2 (conj EA HSZ))))))).
      pose proof (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                    m st d LBL fc g IK) as (_ & RHP & _ & _).
      assert (D0 : 0 <= GzRocDSU.GZFETCH_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (HT0 : DState.d_alloc_n d + 0 < 2^31).
      { apply (GzReadLoopInv1bU.rl1_inv_tick Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                 m st d LBL fc g _ IK HTW).
        unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
      pose proof (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                    m st d LBL fc g 0 0 (Z_to_bv 64 0) IK ltac:(lia) ltac:(lia) ltac:(lia) HT0
                    ltac:(vm_compute; reflexivity)) as CP.
      destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & _ & _ & _ & _ & HAT & _).
      apply (rl0_reppost GzCallConcU.gzc_RHEAPU GzRepsC.gz_defrepC GzRepsC.gz_infrepC
               GzCallConcU.gzc_rheap_belowU GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
               m m' _ p g st (LB ++ LBL) lo (bv_unsigned sp - 64) 16); try lia; [exact RHP | exact HEAP | exact REP | | exact WM].
      intros x Hx. apply AG. lia.
    - destruct BU as (BB & (junk & JR) & LE).
      assert (MG : DrvAgree.magree PS (GzReadP.in_buf b len) m m').
      { intros a Hr Ha. split; [| apply WM]. apply AG. rewrite wa_unsigned by lia.
        pose proof (BNSTK a Ha) as NA. lia. }
      split; [| split; [exists junk| exact LE]].
      + apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MG BB). intros a Ha. cbn in Ha. unfold GzReadP.in_buf. lia.
      + apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MG JR). intros a Ha. cbn in Ha. unfold GzReadP.in_buf. lia.
  Qed.
End TurnKit.
