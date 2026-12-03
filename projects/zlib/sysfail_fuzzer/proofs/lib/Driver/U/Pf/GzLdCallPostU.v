(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzCstoreP ZliftSKitP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section CallPost.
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
  Local Notation SB := AddrUS.d_fabsent.
  Hypothesis HC : GzCstoreP.GZ_RHEAP_CSTORE psegsUS SB RHEAP RATPS rclientS.
  Hypothesis HA : GzCstoreP.GZ_RAUXV_CSTORE psegsUS SB RHEAP rauxv_okS RATPS rclientS.
  Hypothesis HB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis HAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis HM : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis HRX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis HRB : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis HSF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis HSB : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis HSD : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis HSAT : GzCallP.GZ_SCHED_APART_TSYS SB sched_fp RATPS.
  Hypothesis HTB : GzCallP.GZ_TSYS_BELOW SB RATPS.

   
  Definition chg (D : Z) (sp tp : word) (LB : list block) (X : Z -> Prop) (B : Z) (a : Z) : Prop :=
    (bv_unsigned sp - D <= a < bv_unsigned sp) \/ GzCallP.gz_tsys SB tp a
    \/ (X a /\ (rclientS LB (bv_unsigned sp) a \/ GzCallP.gz_in_blks LB a) /\ ~ GzCallP.gz_xsys SB sched_fp tp a /\ a < B).

  Lemma call_post_stores : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop) (m' : mem) (s' : SysState.sysS) (e' : Z),
    0 <= D ->
    GzCallP.gz_call_pre psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
    TrampSysStmt.sys_cells psegsUS SB m' s' -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    (forall x : word, ~ chg D sp tp (LB ++ LBL) X B (bv_unsigned x) -> m' x = m x) ->
    GzCallP.gz_call_post psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m st
      (ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d) m' LBL fc B.
  Proof using HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X m' s' e' HD Hpre WM MI ST SC EC U.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (ZliftSKitP.zexit_fields (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d)
      as (ZS & ZE & ZA & ZB & ZS32 & ZC & _ & _).
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick] in ZS, ZE, ZA.
    set (d' := ZliftSKitP.zexit _ d) in *.
     
    assert (UC : forall x : word, ~ rclientS (LB ++ LBL) lo (bv_unsigned x) ->
                   ~ GzCallP.gz_tsys SB tp (bv_unsigned x) -> m' x = m x).
    { intros x NC NT. apply U. intros [Hf | [Ht | (_ & [Hc | Hb] & _ & _)]].
      - apply NC. apply HAB. lia.
      - exact (NT Ht).
      - apply NC. apply (HM (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp) lo); [exact Hc | lia | intros H; exact H].
      - apply NC. exact (HB _ _ _ Hb). }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [| split; [split; [exact HFRM | exact HBRK] |]].
    - split; [exact MI|]. split; [exact ST|].
      split.
      {  
        apply (HA st (LB ++ LBL) lo m m' B HATOP HAUX HR WM).
        intros x [(NC & NT) | HxB].
        - subst tp. exact (UC x NC NT).
        - apply U. intros [Hf | [Ht | (_ & _ & _ & Hlt)]].
          + lia.
          + subst tp. pose proof (HTB _ Ht) as HT. lia.
          + lia. }
      split.
      {  
        apply (HC st (LB ++ LBL) lo m m' HATOP HR WM). intros x NC NT. subst tp. exact (UC x NC NT). }
      split; [rewrite ZB; exact HL|].
      split.
      {  
        apply (HRX (LB ++ LBL) lo (bv_unsigned sp) _ m m' HATOP); [| exact WM |].
        - intros k Hk. exact (proj2 (proj2 (HRB st (LB ++ LBL) m k HR Hk))).
        - intros x Hx NX. apply U. intros [Hf | [Ht | (HX & _ & _ & _)]].
          + apply Hx. lia.
          + apply NX. right. unfold GzCallP.gz_xsys. unfold GzCallP.gz_tsys in Ht. tauto.
          + apply NX. left. exact HX. }
      split; [rewrite ZS; exact SC|].
      split; [rewrite ZE; exact EC|].
      split.
      {  
        apply (HSD m' d d'); [| exact ZS32 | rewrite ZA; reflexivity | exact ZC].
        apply (HSF m m' d HSCH WM). intros x Hx. apply U.
        intros [Hf | [Ht | (_ & _ & NX & _)]].
        + pose proof (HSB _ Hx). lia.
        + subst tp. exact (HSAT _ Hx Ht).
        + apply NX. unfold GzCallP.gz_xsys. right. right. exact Hx. }
      intros k Hk. left. exact Hk.
    - split; [rewrite ZB; exact HND|]. rewrite ZB, ZA. exact HIDS.
  Qed.

   
  Hypothesis HTLSB : GzDpostSeqP.GZ_TLS_BELOW RATPS.
  Hypothesis HTLSC : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.

  

  Lemma callee_pre_stores : forall (D TICKS D' TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp sp' tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop) (m' : mem) (s' : SysState.sysS) (e' : Z),
    0 <= D -> 0 <= D' -> bv_unsigned sp - D <= bv_unsigned sp' - D' -> bv_unsigned sp' <= bv_unsigned sp ->
    bv_unsigned sp' mod 16 = 0 -> bv_unsigned ra' mod 2 = 0 -> TICKS' <= TICKS ->
    GzCallP.gz_call_pre psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
    TrampSysStmt.sys_cells psegsUS SB m' s' -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    (forall x : word, ~ chg D sp tp (LB ++ LBL) X B (bv_unsigned x) -> m' x = m x) ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
    prelro0S m' ->
    GzCallP.gz_call_pre psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D' TICKS' m' st
      (ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d) LB LBL ra' sp'
      tp fc lo B.
  Proof using HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB HTLSB HTLSC.
    intros D TICKS D' TICKS' m st d LB LBL ra ra' sp sp' tp fc lo B X m' s' e' HD HD' HDD HSPP H16 HRA HTK Hpre WM MI ST
      SC EC U NXL PR.
    pose proof (call_post_stores D TICKS m st d LB LBL ra sp tp fc lo B X m' s' e' HD Hpre WM MI ST SC EC U) as CP.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (ZliftSKitP.zexit_fields (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d)
      as (ZS & ZE & ZA & ZB & ZS32 & ZC & _ & _).
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick] in ZS, ZE, ZA.
    set (d' := ZliftSKitP.zexit _ d) in *.
    destruct CP as (CPd & _).
    destruct CPd as (_ & _ & CAUX & CR & CL & _ & CSYS & CERR & CSCH & _).
     
    assert (LOC : GzCallP.gz_locale_ok psegsUS m' tp).
    { destruct HLOC as (H48 & L & c & HL1 & HL2 & HROM). split; [exact H48|].
      pose proof HL2 as [HL2w (HL2a & HL2b & _)].
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL2w) in HL2b.
      cbn [cells_size csize] in HL2b.
      pose proof HL1 as [HL1w (HT0 & HT1 & _)].
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL1w) in HT1.
      cbn [cells_size csize] in HT1.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) HROM) as (c' & HC').
      exists L, c'. split; [| split; [exact HC' | exact HROM]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m' _ _ HL1). cbn [cells_size csize]. intros i Hi.
      apply U. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by (clear - HT0 HT1 Hi; lia).
      subst tp. pose proof HTLSB as TB. unfold GzDpostSeqP.GZ_TLS_BELOW in TB.
      intros [Hf | [Ht | (HX & _)]].
      - clear - Hf TB HATOP HLOD Hi. lia.
      - destruct (HTLSC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as (_ & NX). apply NX.
        unfold GzCallP.gz_xsys. unfold GzCallP.gz_tsys in Ht. tauto.
      - exact (NXL (Z.of_nat i) ltac:(lia) HX). }
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre.
    split.
    - split; [exact CR|]. split; [exact CL|]. split; [rewrite ZB; exact HND|]. split; [exact CAUX|].
      split; [clear - HSPB HSPP; lia|].
      split.
      { split; [exact CSYS|].
        split; [exact (proj1 (Frame.stk_split psegsUS m' lo (bv_unsigned sp') (bv_unsigned sp) ST
                                ltac:(clear - HLOD HDD HD' HSPP; lia)))|].
        split; [clear - HLOD HDD; lia|]. split; [exact MI|].
        split; [destruct HSAP as [Hs|Hs]; [left | right]; clear - Hs HDD HSPP; lia | exact HTP]. }
      split.
      { split; [exact CERR|]. split; [destruct HEAP1 as [He|He]; [left | right]; clear - He HDD HSPP; lia | exact HEAP2]. }
      split; [exact CSCH|]. split; [exact HATOP | exact HBRK].
    - split; [exact HTPE|]. split; [exact H16|]. split; [exact HRA|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [exact PR|]. split; [exact LOC|].
      split; [rewrite ZS32; exact HSCHB|]. split; [rewrite ZA; exact HAN0|].
      split; [rewrite ZA; clear - HANT HTK; lia|]. split; [rewrite ZC; exact HCFG|].
      rewrite ZB, ZA. exact HIDS.
  Qed.
End CallPost.
