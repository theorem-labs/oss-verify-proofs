(** inflate_fl_sync (g-residue,       's        piece 2): the J6U call theorem for an inflate() entry in SYNC mode.
    The Section is ICall6's Section INF as it stands, with SAFE replaced by SAFES (no LXS4, whose live_mode excludes
    SYNC). The machine walk is InflSyncE6.sync_call6; this file only wraps it as ICall6 wraps inflate_call6: the context
    cvF, its ictx, and the entry memory CMEM_entry (                  , their LXS4 uses replaced by the window bits of
    SRNGq). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u CalleeAdlerAny6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 Callee6i Itab6u UpdWin6 InflA_LenF InflA_Cl3
     InflArms6 Infl6 Infl6B Infl6C IfSpec6 IfFast6 IRep6 IInit6 ITok6 InffastClPinvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Callee6c Callee6cB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv InflatePadOk.   (*        PAD_OBLIV *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflSyncE6.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.

(**        (the lift's SYNC case, 10-30): the model at a SYNC entry. inflateStateCheck passes SYNC and the loop's first
    dispatch is arm_SYNC (return Z_STREAM_ERROR), so the state and the call come back as they went in *)
Lemma dispatch_sync : forall iv fl w, is_mode (w_s w) = SYNC -> dispatch iv fl w = ARet Z_STREAM_ERROR w.
Proof. intros iv fl w H. unfold dispatch, abind, gs. cbv beta iota. rewrite H. reflexivity. Qed.

Lemma inflate_p_sync : forall iv ans s zc fl, is_mode s = SYNC -> 0 <= zc_avail_out zc ->
  inflate_p iv ans s zc fl = ((s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR), None).
Proof.
  intros iv ans s zc fl HS HNO. unfold inflate_p. cbv zeta.
  replace (inflateStateCheck s) with false by (unfold inflateStateCheck; rewrite HS; reflexivity).
  replace (is_mode s =? TYPE) with false by (rewrite HS; reflexivity).
  cbv beta iota. unfold inf_loop. rewrite iterZ_step.
  - cbv beta. rewrite dispatch_sync by (cbn [LOAD wset_r w_s]; exact HS). reflexivity.
  - cbn [LOAD wset_r w_c icall_of_zcall ic_avail_in ic_avail_out]. pose proof (zlength_nonneg (zc_input zc)). lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section INF.
  (* ICall6's Section INF, as it stands *)
  Hypothesis FFOKc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_LenF.ffok_stmt.
  Hypothesis FASTOKc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_LenF.fastok_stmt.
  Hypothesis CLPINVc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
  Hypothesis CBC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
  Hypothesis LL1C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll2c_stmt.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis POSTC : postc_stmt.
  Hypothesis ASKWB : askwb_stmt.
  Local Abbreviation CRC6 := (crc32_run6j_rl ROM6u rom_local6u_ok).
  Local Abbreviation CRCN6 := (crc32_null_run6j_ok ROM6u).
  Variables (regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff : Z).
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q). Local Abbreviation WB := (ip_w q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis G10 : getr regs 10 = zw strm.
  Hypothesis G11 : getr regs 11 = zw f.
  Hypothesis G2 : getr regs 2 = zw sp.
  Hypothesis G1 : getr regs 1 = zw ra.
  Hypothesis RA : ra_ok ra.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis HTOP : FL_IMG_TOP <= zcl.
  Hypothesis BOK : blocks_ok mem zcl (iblocks q (2 ^ is_wbits s)).
  Hypothesis IC : rod6_clear mem.
  Hypothesis STRM0 : 0 < strm.
  Hypothesis STRM47 : strm + 112 <= 2 ^ 47.
  Hypothesis STRM8 : strm mod 8 = 0.
  Hypothesis INP0 : IPAD < inp.
  Hypothesis OUTP0 : 0 < outp.
  Hypothesis SOKf : store_ok RSX mem (Z_to_bv 64 (sp - FL_FRA)) (Z.to_nat FL_FRA) = true.
  Hypothesis SOKz : store_ok RSX mem (Z_to_bv 64 strm) 112%nat = true.
  Hypothesis SOKo : store_ok RSX mem (Z_to_bv 64 outp) (Z.to_nat NO) = true.
  Hypothesis AP : all_apart ((sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
  Hypothesis IMG : forall a k, In (a, k) [(sp - FL_FRA, FL_FRA); (strm, 112); (outp, NO); (inp - IPAD, n + IPAD)] -> a + k <= FL_RO_LO \/ FL_IMG_TOP <= a.
  Hypothesis BI : inp + n < 2 ^ 63.
  Hypothesis BO : outp + NO < 2 ^ 63.
  Hypothesis NO31 : NO < 2 ^ 31.
  Hypothesis N31 : n + IPAD < 2 ^ 31.
  Hypothesis IR : FL_IREP mem q s.
  Hypothesis WIFF : WB = 0 <-> is_window_blk s = None.
  Hypothesis HLD : holds RSX mem inp input.
  (*        PAD_OBLIV: the 4 bytes below inp are pd (a SYNC call reads none of them) *)
  Variable pd : list Z.
  Hypothesis HPAD : holds RSX mem (inp - IPAD) pd.
  Hypothesis PADB : InflatePadOk.pad_bytes pd.
  Hypothesis ZS : izs_cells FL_MSGA mem strm inp n outp NO (zc_strm zc) p fa ff.
  Hypothesis ZDT : cell s6u_segs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).   (*        (data_type, 10-30) *)
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  (*                SAFE (FL_ISAFE, with LXS4) replaced by *)
  Hypothesis SAFES : UIc s /\ zcall_ok zc /\ is_mode s = SYNC /\ - 1 <= zs_msg (zc_strm zc) <= 27 /\ 0 <= f <= 6.

  (* the window bits, from SRNGq (ICall6.wb_pow reads them from LXS4) *)
  Lemma wb_pow : 0 <= is_wbits s <= 23 /\ 1 <= 2 ^ is_wbits s <= 2 ^ 23.
  Proof.
    destruct SAFES as (U & _). pose proof (sr_wb s (proj1 (proj1 U))) as H.
    split; [exact H|]. split; [change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia | apply Z.pow_le_mono_r; lia].
  Qed.

  (* from here to CMEM_entry: ICall6's text, with SAFES for SAFE *)
  Definition cvF : icv :=
    ICV sp regs strm p (inp - IPAD) outp WB (n + IPAD) NO (arr_len (is_window s)) f (zs_total_out (zc_strm zc)) fa ff 0 0.

  Lemma consts : FL_ZCALLOC = AddrU.f_zcalloc /\ FL_ZCFREE = AddrU.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrU.img_hi /\ FL_RO_LO = AddrU.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 464 /\ FL_ZWD = 320.
  Proof. repeat split. Qed.

  Lemma st_facts : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrU.img_lo \/ AddrU.img_hi <= WB)
                   /\ store_ok RSX mem (Z_to_bv 64 WB) (Z.to_nat (2 ^ is_wbits s)) = true).
  Proof.
    pose proof BOK as B. unfold blocks_ok, iblocks in B. apply Forall_cons_iff in B as [BS BW]. cbn [fst snd] in BS.
    unfold blk_okz, FL_ISTATE_N, FL_WIN_N, FL_IMG_TOP in BS, BW. destruct BS as (A16 & P1 & PZ & PIM & SOP).
    repeat (split; [assumption|]). intros HWB.
    destruct (Z.eqb_spec WB 0) as [E|E]; [exfalso; exact (HWB E)|].
    apply Forall_inv in BW. cbn [fst snd] in BW. destruct BW as (W16 & W1 & WZ & WIM & SOW). repeat split; assumption.
  Qed.

  Lemma ap_facts : sep (sp - 1024) 1024 strm 112 /\ sep (sp - 1024) 1024 outp NO /\ sep (sp - 1024) 1024 (inp - IPAD) (n + IPAD) /\ sep (sp - 1024) 1024 p 7176
    /\ sep strm 112 outp NO /\ sep strm 112 (inp - IPAD) (n + IPAD) /\ sep strm 112 p 7176
    /\ sep outp NO (inp - IPAD) (n + IPAD) /\ sep outp NO p 7176 /\ sep (inp - IPAD) (n + IPAD) p 7176
    /\ (WB <> 0 -> sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s)).
  Proof.
    pose proof AP as A. unfold iblocks, FL_FRA, FL_ISTATE_N, FL_WIN_N in A.
    destruct (Z.eqb_spec WB 0) as [E|E]; cbn [all_apart apart_from_all app] in A; unfold ExSmallIface.apart, sep in *.
    - destruct A as ((A1 & A2 & A3 & A4 & _) & (A5 & A6 & A7 & _) & (A8 & A9 & _) & (A10 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros X. exfalso. exact (X E).
    - destruct A as ((A1 & A2 & A3 & A4 & A4' & _) & (A5 & A6 & A7 & A7' & _) & (A8 & A9 & A9' & _) & (A10 & A10' & _) & (A11 & _) & _).
      repeat match goal with |- _ /\ _ => split end; try assumption. intros _. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  Lemma maps : mapped mem (sp - 464) 464 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB _]. pose proof (zlength_nonneg input) as N0.
    assert (KTOP : FL_IMG_TOP = AddrU.img_hi) by reflexivity. assert (KRO : FL_RO_LO = AddrU.img_lo) by reflexivity.
    assert (KFRA : FL_FRA = 1024) by reflexivity. rewrite KTOP in HTOP. rewrite KFRA in HZC, SOKf.
    destruct SAFES as (_ & ZC & _). pose proof (zcall_NO zc ZC) as HNO.
    split; [| split; [| split; [| split]]].
    - intros x Hx. apply (mapped_of_store_ok6u mem (sp - 1024) 1024); [lia| lia| lia| lia | exact SOKf | lia].
    - intros x Hx. apply (mapped_of_store_ok6u mem strm 112); [lia| lia| lia| | exact SOKz | exact Hx].
      specialize (IMG strm 112 ltac:(right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros x Hx. apply (mapped_of_store_ok6u mem p 7176); [lia| lia| lia| exact PIM| exact SOP | exact Hx].
    - intros HNO' x Hx. apply (mapped_of_store_ok6u mem outp NO); [lia| lia| lia| | exact SOKo | exact Hx].
      specialize (IMG outp NO ltac:(right; right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros HWB x Hx. destruct (W HWB) as (W1 & W16 & WZ & WIM & SOW).
      pose proof wb_pow as (_ & Hpw).
      apply (mapped_of_store_ok6u mem WB (2 ^ is_wbits s)); [lia| lia| lia| exact WIM| exact SOW | exact Hx].
  Qed.

  Lemma wn_facts : (WB = 0 -> arr_len (is_window s) = 0) /\ (WB <> 0 -> arr_len (is_window s) = (2 ^ is_wbits s)).
  Proof.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG). destruct SAFES as (U & _).
    split; [| exact WL].
    intros E. destruct U as ((SR & _ & WS) & _). rewrite (proj1 WIFF E) in WS. exact (proj1 WS).
  Qed.

  Lemma ictx_cvF : ictx cvF.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB RA2]. pose proof (zlength_nonneg input) as N0.
    pose proof ap_facts as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & AW).
    pose proof wn_facts as [WN0 WN1].
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct SAFES as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO. destruct ZC as (_ & _ & _ & _ & Zto & _).
    rewrite KTOP in HTOP. rewrite KFRA in HZC.
    pose proof (IMG strm 112 ltac:(right; left; reflexivity)) as IMGz.
    pose proof (IMG outp NO ltac:(right; right; left; reflexivity)) as IMGo.
    pose proof (IMG (inp - IPAD) (n + IPAD) ltac:(right; right; right; left; reflexivity)) as IMGi. rewrite KTOP, KRO in IMGz, IMGo, IMGi.
    pose proof (ICall6.ret_ok_ra ra RA) as RET. change (Z_to_bv 64 ra) with (zw ra) in RET. rewrite <- G1 in RET.
    assert (Hfa : 0 <= fa < 2 ^ 64 /\ 0 <= ff < 2 ^ 64) by (clear - FA FF; lia).
    pose proof wb_pow as (_ & Hpw).
    assert (HW : (arr_len (is_window s) = 0 /\ WB = 0)
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrU.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
    clear BOK AP IR WIFF HLD HPAD ZS IMG SOP SOKf SOKz SOKo IC W AW WN0 WN1 U LX4 Hpw.
    unfold cvF. remember (arr_len (is_window s)) as WN eqn:EWN. clear EWN.
    Local Ltac wcase HW t0 t1 := destruct HW as [(EWN & EWB) | (EWN & WNB & W1 & W16 & WZ & WIM & B1 & B2 & B3 & B4 & B5)]; [rewrite ?EWN, ?EWB; t0 | rewrite ?EWN; t1].
    constructor; cbn [cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq];
      unfold offimg, IMG6_TOP, INF_FRAME, INF_SCRATCH, sep; unfold sep in *;
      [ exact RET
      | clear - HZC HTOP SP47 SP16; lia
      | clear - STRM0 STRM47 STRM8; lia
      | clear - P1 PZ HZC SP47 P16; lia
      | clear - INP0 BI N0 N31; lia
      | clear - OUTP0 BO HNO NO31; lia
      | wcase HW ltac:(clear; lia) ltac:(split; [clear - W1; lia|]; split; [clear - WZ HZC SP47 WNB; lia|]; right; split; [exact WNB|]; split; [exact W1 | exact W16])
      | exact Hf
      | exact Zto
      | clear - Hfa; lia
      | exact I
      | exact IMGz
      | exact PIM
      | intros _; exact IMGi
      | intros _; exact IMGo
      | wcase HW ltac:(clear; lia) ltac:(exact WIM)
      | clear - A1; lia
      | clear - A4; lia
      | intros _; clear - A3; lia
      | intros _; clear - A2; lia
      | wcase HW ltac:(clear - HZC HTOP; lia) ltac:(clear - B1; lia)
      | clear - A7; lia
      | clear - A6; lia
      | clear - A5; lia
      | wcase HW ltac:(clear - STRM0; lia) ltac:(clear - B2; lia)
      | intros _; clear - A10; lia
      | intros _; clear - A9; lia
      | wcase HW ltac:(clear - P1; lia) ltac:(clear - B5; lia)
      | clear - A8; lia
      | intros _; wcase HW ltac:(clear - INP0; lia) ltac:(clear - B4; lia)
      | intros _; wcase HW ltac:(clear - OUTP0; lia) ltac:(clear - B3; lia)
      | exact SP47
      | clear - PZ HZC; lia ].
  Qed.

  Lemma CMEM_entry : CMEM cvF s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) mem.
  Proof.
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & W). pose proof (zlength_nonneg input) as N0.
    pose proof wn_facts as [WN0 WN1]. pose proof maps as (MF & MZ & MP & MO & MW).
    destruct SAFES as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96). unfold cell8, cell4 in *.
    constructor; cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input
                      icall_of_zcall ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    - exact IC.
    - change (cv_hd cvF) with 0. rewrite (iset_head_id0 s (InflA_Head3.sr_head s (proj1 (proj1 U)))). exact SC.
    - exact L1.
    - exact L2.
    - exact L3.
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). exact (WC E).
    - (*        PAD_OBLIV: the pad pd below inp (HPAD), then the input (HLD) *)
      intros i Hi. destruct (Z_lt_le_dec i IPAD) as [Lo|Hi4].
      + rewrite InflatePadOk.arr_get_padp_lo by (clear - Hi Lo; lia).
        destruct PADB as (PL & _). assert (ZL : zlength pd = 4) by (unfold zlength; rewrite PL; reflexivity).
        pose proof (ICall6.holds_cells mem (inp - IPAD) pd ltac:(clear - INP0; lia) ltac:(rewrite ZL; clear - BI INP0 N0; lia) HPAD i ltac:(rewrite ZL; clear - Hi Lo; lia)) as P.
        cbv beta in P. exact P.
      + rewrite InflatePadObliv.arr_get_padp by (clear - Hi4; lia). rewrite arr_get_pad4.
        rewrite ICall6.arr_get_of_list by (clear - Hi Hi4; lia).
        pose proof (ICall6.holds_cells mem inp input ltac:(clear - INP0; lia) ltac:(clear - BI; lia) HLD (i - IPAD) ltac:(clear - Hi Hi4; lia)) as P.
        replace (inp - IPAD + 1 * i) with (inp + 1 * (i - IPAD)) by (clear; lia). exact P.
    - intros i Hi. exfalso. clear - Hi. lia.
    - unfold izs6. cbn [cvF cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 256 - 208) with (sp - 464) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

  (**       's statement (      ) *)
  Theorem inflate_fl_sync :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte),
      frame_mod mem mem' [(Z_to_bv 64 (sp - FL_IFR), FL_IFR)]
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 Z_STREAM_ERROR /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra   (*        (the lift's SYNC case, 10-30): ra back at the exit *)
      /\ rkeep regs regs' FL_KEEP.
  Proof.
    destruct SAFES as (U & ZC & HS & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof U as (UR0 & _ & _ & _). pose proof UR0 as (_ & (Bb & Bh) & _).
    pose proof consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    pose proof (zlength_nonneg input) as N0.
    assert (HFA : 0 < cv_fa cvF) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvF) by (cbn; clear - FF; lia).
    destruct (sync_call6 cvF ictx_cvF s (InflatePadObliv.cpad pd (cpad (icall_of_zcall zc))) mem CMEM_entry HS Bb
                ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia)
                ltac:(cbn; unfold zlength; lia) ltac:(cbn; reflexivity) ltac:(cbn; reflexivity) ltac:(cbn; reflexivity)
                HFA HFF G2 G10 G11)
      as (R' & M' & RUN & A10 & A2 & Hkeep & A3 & A4 & Hg & HE).
    cbn [cvF cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in RUN, Hkeep, A2, A3, A4, HE.
    exists R', M'.
    split.
    { split; [| exact Hg].
      intros a Hout. apply HE. cbn [outside] in Hout. destruct Hout as [H1 _]. unfold in_rng in H1.
      change (Z_to_bv 64) with zw in H1. rewrite KIFR in H1. rewrite KTOP in HTOP. rewrite KFRA in HZC.
      rewrite u_zw_small in H1 by (clear - HZC HTOP SP47; lia). unfold INF_FRAME, INF_SCRATCH. clear - H1. lia. }
    split; [rewrite G1 in RUN; exact RUN|].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Hkeep 1%bv (in_eq _ _)); exact G1|].
    intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
    destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Hkeep. cbn [In]. clear - Hrg. tauto.
  Qed.

  (**        (the lift's SYNC case, 10-30): ICall6.inflate_fl_R's conclusion at a SYNC entry, SAFES for SAFE. The model
      returns the entry state and stream with Z_STREAM_ERROR, nothing consumed or written (inflate_p_sync); the machine
      (inflate_fl_sync) writes only its 464-byte frame, so the entry's cells carry over *)
  Theorem inflate_fl_R_sync : forall ans,
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in let r := snd (fst (inflate_p ivar_16 ans s zc f)) in
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra
      /\ rkeep regs regs' FL_KEEP
      /\ (   nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n
          /\ FL_IREP mem' q s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ (WB = 0 <-> is_window_blk s' = None)
          /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).
  Proof.
    intros ans _. cbv zeta.
    pose proof SAFES as (U & ZC & HS & MSG & Hf).
    pose proof (zcall_NO zc ZC) as HNO. pose proof (zlength_nonneg input) as N0.
    rewrite (inflate_p_sync ivar_16 ans s zc f HS ltac:(lia)). cbn [fst snd].
    destruct inflate_fl_sync as (R' & M' & (FM1 & FMg) & RUN & A10 & A2 & A1 & AK).
    pose proof ap_facts as (A_fz & _ & _ & A_fp & _ & _ & _ & _ & _ & _ & A_W).
    pose proof st_facts as (P1 & P16 & PZ & PIM & SOP & WF).
    pose proof consts as (_ & _ & KFRA & _ & _ & _ & _ & KIFR & _).
    rewrite KFRA in HZC.
    (* the frame as franges; every entry cell lies below it or above sp *)
    assert (Hag : agree_out [(sp - 464, 464)] mem M').
    { intros x Hx. apply FM1. cbn [outside]. split; [| exact I]. intros Hin. apply Hx. unfold in_rng in Hin.
      change (Z_to_bv 64) with zw in Hin. rewrite KIFR in Hin. rewrite u_zw_small in Hin by lia.
      cbn [in_franges]. left. lia. }
    assert (DJ : forall a k, (sp <= a \/ a + k <= sp - 1024) -> disj_franges [(sp - 464, 464)] a k).
    { intros a k Ha x Hx [Hin|Hin]; [lia | exact Hin]. }
    unfold sep in A_fz, A_fp.
    exists R', M', 0.
    split; [lia|].
    split.
    { split; [| exact FMg]. intros a Hout. apply FM1. cbn [outside] in Hout |- *. destruct Hout as [H1 _].
      split; [exact H1 | exact I]. }
    split; [exact RUN|].
    split; [cbn [zr_rc zret_of_icall]; exact A10|].
    split; [exact A2|]. split; [exact A1|]. split; [exact AK|].
    cbn [zret_of_icall zr_output zr_consumed zr_strm icall_of_zcall ic_next_in ic_outbuf ic_next_out zstrm_of_icall
         ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
    split; [rewrite arr_slice_length; reflexivity|].
    split; [lia|].
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    split.
    { unfold FL_IREP, ISREP6. split; [| exact (conj MR RG)].
      split.
      { unfold is6_scalars in *.
        eapply (fields_agree_out s6u_segs _ mem M' _ is6_layout _ is6_SIZE SC is6_layout_within Hag);
          [apply DJ; unfold is6_SIZE; lia | lia | unfold is6_SIZE; lia]. }
      split; [eapply (cells_agree_out s6u_segs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L1]|].
      split; [eapply (cells_agree_out s6u_segs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L2]|].
      split; [eapply (cells_agree_out s6u_segs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia | exact L3]|].
      split; [| exact (conj WI WL)].
      intros HW. pose proof (WL HW) as EL. destruct (A_W HW) as (B1 & _). destruct (WF HW) as (W1 & W16 & WZ & _).
      unfold sep in B1. rewrite EL.
      eapply (cells_agree_out s6u_segs _ mem M'); [exact Hag | apply DJ; lia | cbn; lia | lia | lia |].
      rewrite <- EL. exact (WC HW). }
    rewrite !Z.add_0_r, !Z.sub_0_r.
    unfold izs_cells in ZS |- *. unfold cell8, cell4 in ZS |- *. cbn [zs_total_in zs_total_out zs_adler zs_msg].
    split; [| split; [unfold holds; reflexivity|]; split; [exact WIFF|]].
    - destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96).
      repeat match goal with |- _ /\ _ => split end.
      all: match goal with
           | |- rdn _ _ (Z_to_bv 64 ?a) ?w = Some (Z_to_le_bytes _ ?v) =>
               change (cell s6u_segs M' a w v); apply (cell_agree_out s6u_segs [(sp - 464, 464)] mem M' a w v Hag);
               [apply DJ | | | unfold cell; assumption]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
           end.
    - apply (cell_agree_out s6u_segs [(sp - 464, 464)] mem M' (strm + 88) 4 _ Hag);
        [apply DJ | | | exact ZDT]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.
End INF.
End FXG.
