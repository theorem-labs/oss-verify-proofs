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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegTP.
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
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsS m m' ->
  DrvAgree.magree psegsS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

 
Lemma rl0_implM : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  Exec.evt psegsS (Q (r, d) st) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                          (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Lemma rl0_cb0_nil : forall (m : mem) b (junk : list byte), rw_cells psegsS m b [CB 0 junk] -> junk = [].
Proof.
  intros m b junk ((WF & _) & _). cbn [cells_wf cell_wf] in WF. destruct WF as [WF _].
  destruct junk; [reflexivity| discriminate WF].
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
   
  Hypothesis HDR : 112 <= GZREAD_DEPTH_S.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
   
  Hypothesis BMAP_IN : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

  Lemma rl0_callpost : forall (D TICKS k : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B q : Z) (X : Z -> Prop),
    bv_unsigned sp = q -> 0 <= k <= D ->
    @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    DrvAgree.magree psegsS (fun a => a < q - k \/ q <= a) m m' ->
    Frame.wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo q ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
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
    split; [apply (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent _ m m' _ MA); [| exact HSYS];
            intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
    split; [apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
    split; [apply (GZ_SCHED_FRAME m m' d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
    exact (fun k Hk => or_introl Hk).
  Qed.

  Lemma rl0_reppost : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (lo q k : Z),
    0 <= p -> 0 <= k -> ATOP <= lo -> lo <= q - k -> q < 2^64 ->
    RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsS gz_defrep gz_infrep m L p g ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    Frame.wmono psegsS m m' ->
    GzReadP.rep psegsS gz_defrep gz_infrep m' L p g.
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
    exact (gzrep_agree psegsS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.

   
  Lemma gz_read_len0P : forall (p : Z) (g : gzst) (a1 a2 : word) (b : Z) (f sf : nat)
      (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop),
    (forall x, hpre x -> GzReadM.gz_rhinv x /\ GzReadRun.gz_wq x /\ GzReadRun.gz_ui x
                         /\ (GzStateS.gz_how x = GzStateS.COPY -> GzStateS.gz_avail_in x = 0)) ->
    (forall m L tp, xpre m L tp -> exists junk, rw_cells psegsS m b [CB 0 junk]) ->
    bv_unsigned a2 = 0 ->
    GzReadPW2.rd_contractBKD (rc:=rc) psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_S GzReadP.GZREAD_TICKS_S AddrPS.f_gz_read
      (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 0 g)
      (fun r => Z.of_nat (length (fst r))) p g a1 a2 hpre dpre xpre (GzReadP.in_buf b 0)
      (fun r L m' L' => GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep snd p r m' L'
         /\ GzReadP.buf_bytes psegsS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (exists junk, rw_cells psegsS m' b [CB (Z.to_nat 0) junk]) /\ Z.of_nat (length (fst r)) <= 0).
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
    { exact (GzReadSegTP.grd_len0T lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m HSTK ltac:(lia) ltac:(lia) HMI). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                & Ems & MU & WM & MI' & ST' & _).
    subst ms'. cbv beta iota.
    set (q := bv_unsigned sp) in *.
    assert (Uq : forall x : word, (bv_unsigned x < q - 112 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x0 Hx0; exact (rl0_munch1_word m m' (q - 112) q x0 MU Hx0)).
    pose proof (rl0_magree_of_munch1 m m' (q - 112) q MU WM) as MA.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (rl0_callpost GZREAD_DEPTH_S GzReadP.GZREAD_TICKS_S 112 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl
                     ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [unfold GzCallP.gz_lkeep; intros x0 e k4 _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    assert (HJ' : rw_cells psegsS m' b [CB 0 junk]).
    { apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MA HJ). cbn [cells_size csize]. intros a Ha. lia. }
    pose proof (rl0_cb0_nil m b junk HJ) as Ej. subst junk.
    split.
    { split; [split|].
      - exact (rl0_reppost m m' L p g st (LB ++ LBL) lo q 112 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia)
                 HR HIH Hrep Uq WM).
      - exact HRH.
      - exact (conj HWQ (conj HUI HCP)). }
    split; [exact HJ'|].
    split; [intros b0 _ _; reflexivity|].
    split; [exists []; exact HJ'|].
    cbn. lia.
  Qed.

  

  Lemma gz_read_len0B : forall (TICKS : Z) (p : Z) (g : gzst) (a1 a2 : word) (b : Z) (f sf : nat)
      (hpre : gzst -> Prop) (dpre : DS -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop),
    (forall x, hpre x -> GzReadM.gz_rhinv x /\ GzReadRun.gz_wq x /\ GzReadRun.gz_ui x
                         /\ (GzStateS.gz_how x = GzStateS.COPY -> GzStateS.gz_avail_in x = 0)) ->
    (forall m L tp, xpre m L tp -> exists junk, rw_cells psegsS m b [CB 0 junk]) ->
    bv_unsigned a2 = 0 ->
    GzReadPW2.rd_contractBKDB (rc:=rc) psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_S TICKS AddrPS.f_gz_read
      (fun hk => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f 0 g)
      (fun r => Z.of_nat (length (fst r))) p g a1 a2 hpre dpre xpre (GzReadP.in_buf b 0) (fun r => snd r)
      (fun r L m' L' => GzReadPW2.rd_hpostW2 psegsS gz_defrep gz_infrep snd p r m' L'
         /\ GzReadP.buf_bytes psegsS b (fst r) m' /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (exists junk, rw_cells psegsS m' b [CB (Z.to_nat 0) junk]) /\ Z.of_nat (length (fst r)) <= 0).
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
    { exact (GzReadSegTP.grd_len0T lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m HSTK ltac:(lia) ltac:(lia) HMI). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                & Ems & MU & WM & MI' & ST' & _).
    subst ms'. cbv beta iota.
    set (q := bv_unsigned sp) in *.
    assert (Uq : forall x : word, (bv_unsigned x < q - 112 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x0 Hx0; exact (rl0_munch1_word m m' (q - 112) q x0 MU Hx0)).
    pose proof (rl0_magree_of_munch1 m m' (q - 112) q MU WM) as MA.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (rl0_callpost GZREAD_DEPTH_S TICKS 112 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl
                     ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [unfold GzCallP.gz_lkeep; intros x0 e k4 _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    split.
    { destruct HIH as (NDb & HIN & INJ). split; [exact NDb|]. split; [| exact INJ].
      intros b0 Hb0. destruct (HIN b0 Hb0) as (k & Ek & _). exists k. split; [exact Ek| exact (BMAP_IN _ _ _ _ Ek)]. }
    split; [intros x0 e Lx; left; exact Lx|].
    assert (HJ' : rw_cells psegsS m' b [CB 0 junk]).
    { apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MA HJ). cbn [cells_size csize]. intros a Ha. lia. }
    pose proof (rl0_cb0_nil m b junk HJ) as Ej. subst junk.
    split.
    { split; [split|].
      - exact (rl0_reppost m m' L p g st (LB ++ LBL) lo q 112 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia)
                 HR HIH Hrep Uq WM).
      - exact HRH.
      - exact (conj HWQ (conj HUI HCP)). }
    split; [exact HJ'|].
    split; [intros b0 _ _; reflexivity|].
    split; [exists []; exact HJ'|].
    cbn. lia.
  Qed.
End ReadLen0.
