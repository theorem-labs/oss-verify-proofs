(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ICall6h to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/ICall6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
                                                                 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u CalleeAdlerAny6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 Callee6i Itab6u UpdWin6 InflA_LenF InflA_Cl3 InflArms6 Infl6 Infl6B Infl6C IfSpec6 IfFast6 IRep6 IInit6 ITok6 InffastClPinvU.                                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC InflCallC.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflWb0.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcWb0.                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Callee6c Callee6cB.                                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.                                     
Import InflLv Infl6A.                                     
Import ListNotations.
Local Open Scope Z_scope.
                                  
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflHdS InflHdLoop InflHdArms6 InflHd6C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflHd6R InflHd6W.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import ICall6.                                                        
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition cvWh (R0 : bvmap 5 word) (sp : Z) (q : iptrs) (inp outp : Z) (zc : ZCall) (f : Z) (WB WN : Z) (fa ff hp : Z) : icv :=
  ICV sp R0 (ip_strm q) (ip_p q) (inp - IPAD) outp WB (zlength (zc_input zc) + IPAD) (zc_avail_out zc) WN f (zs_total_out (zc_strm zc)) fa ff 0 hp.

Definition TWFH (R0 RW : bvmap 5 word) (q : iptrs) (inp outp : Z) (s : inflate_state) (zc : ZCall) (f fa ff sz : Z) (M : word -> option byte)
           (hp : Z) (hb : hbufs) (hd : gz_header) : Prop :=
  exists (sp : Z) (s0 : inflate_state) (cx : icall) (rx : iregs) (L0 : Z),
    let sx := iset_length s0 L0 in
    let v := cvWh R0 sp q inp outp zc f 0 0 fa ff hp in
    let cp := cpad cx in let rp := rpad rx in
    getr R0 2 = zw sp
                                      
    /\ inflateStateCheck s = false
    /\ inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW s0 cx rx)
    /\ (L0 = is_length s0 \/ (InflateHmBridge.live_mode (is_mode s0) = false /\ 0 <= L0 < 2 ^ 32))
    /\ fst (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)) = SLeave
    /\ whd (fst (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))) 0 = wpad (mkW sx cx rx)
    /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
    /\ LX v (mkW sx cp rp) /\ (is_wbits sx = is_wbits s \/ is_wbits s = 0) /\ sz = 2 ^ is_wbits sx /\ 8 <= is_wbits sx /\ SRNGq sx /\ RINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) rp /\ CINV (zlength (zc_input zc) + IPAD) (zc_avail_out zc) cp /\ is_wsize sx = 0
    /\ UIc s /\ zcall_ok zc /\ LXS s /\ - 1 <= zs_msg (zc_strm zc) <= 27
    /\ ip_w q = 0 /\ is_window_blk s = None /\ arr_len (is_window s) = 0
                                      
    /\ ictx v /\ IRANGES q
                                      
    /\ WSTR v sx rp RW /\ getr RW 3 = getr R0 3 /\ getr RW 4 = getr R0 4
                                      
    /\ LMEMC v (mkW (sL (sR sx rp) (cR cp rp) rp) (cL v (sR sx rp) (cR cp rp) rp) rp) M
                                                                                                                                  
    /\ UWC sp (ip_p q) (ip_strm q) (outp + ir_put rp) rp (bv_unsigned (getr RW 21)) M
    /\ mapped M (sp - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH) /\ mapped M (ip_strm q) 112 /\ mapped M (ip_p q) 7176
    /\ mapped M outp (zc_avail_out zc)
                                                                  
    /\ hp <> 0 /\ hctx6 v hb hd /\ ZiHdKept.hfit hd
    /\ hrep6 M hp hb (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))) /\ ZiHdKept.hrel hd (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))).

                                                                                  
Lemma hrun_length : forall u W, whd u 0 = wpad W -> is_length (w_s u) = is_length (w_s W).
Proof. intros u W E. exact (f_equal (fun w => is_length (w_s w)) E). Qed.

                                                                                                                    
Lemma leave_granted : forall v sx cx rx b g,
  leave_need (cv_flush v) (sR sx rx) (cR cx rx) rx = true -> is_window_blk sx = None ->
  8 <= is_wbits sx <= 23 -> is_wsize sx = 0 -> 0 <= is_wnext sx -> 0 <= is_whave sx ->
  ir_in rx = cv_NI v - IPAD -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  fst (inf_leave_p (Some (b, g)) (cv_flush v) (mkW sx cx rx))
  = (uwc (uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g) (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx),
     zret_of_icall (cL v (sR sx rx) (cR cx rx) rx) (retv v (cv_flush v) rx)).
Proof.
  intros v sx cx rx b g LN EWB Hwbits Hws Hwn Hwh Hin Bout.
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r]. rewrite LN.
  pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
  pose proof (cR_fields cx rx) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
  rewrite Y15, EWB. cbn [fst snd].
  rewrite Q6, Q3, Q4. rewrite (wrap32_id (ir_out rx - ir_left rx)) by lia.
  pose proof (uw_fresh_fields (sR sx rx) b g) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20).
  rewrite (uw_core_eq (uw_fresh (sR sx rx) b g) (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)
             ltac:(rewrite F8, Y6; lia) ltac:(rewrite F9, Y11; left; exact Hws)
             ltac:(rewrite F11, F9, Y13, Y11; split; [exact Hwn | intros E; exfalso; exact (E Hws)])
             ltac:(rewrite F10, F9, Y12, Y11; split; [exact Hwh | intros E; exfalso; exact (E Hws)]) ltac:(lia)).
  pose proof (uwc_fields (uw_fresh (sR sx rx) b g) (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as U. cbv zeta in U.
  destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
  rewrite (leave_tail_eq v (cv_flush v) (uwc (uw_fresh (sR sx rx) b g) (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) (cR cx rx) rx
             Q1 Q4 Q3 Hin Bout).
  pose proof (sL_uwc v (uw_fresh (sR sx rx) b g) (cR cx rx) rx (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as [E1 E2].
  rewrite E1, E2, sL_uw_fresh, cL_uw_fresh. reflexivity.
Qed.

Section INFH.
                                                                                                              
  Hypothesis FFOKc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_LenF.ffok_stmt.
  Hypothesis FASTOKc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_LenF.fastok_stmt.
  Hypothesis CLPINVc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
  Hypothesis CBC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
  Hypothesis LL1C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
  Hypothesis LL2C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_ClS.InflA_LenlensS.ll2c_stmt.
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
  Variables (hp : Z) (hb : hbufs) (hd : gz_header).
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
  Hypothesis IR : FL_IREP mem q (iset_head s hp).
  Hypothesis WIFF : WB = 0 <-> is_window_blk s = None.
  Hypothesis HLD : holds RSX mem inp input.
  Hypothesis HPAD : holds RSX mem (inp - IPAD) [0; 0; 0; 0].
  Hypothesis ZS : izs_cells FL_MSGA mem strm inp n outp NO (zc_strm zc) p fa ff.
  Hypothesis ZDT : cell s6u_segs mem (strm + 88) 4 (zs_data_type (zc_strm zc)).                                  
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis SAFE : FL_ISAFE s zc f.

                                                                                                  
  Lemma wb_pow_h : 0 <= is_wbits s <= 23 /\ 1 <= 2 ^ is_wbits s <= 2 ^ 23.                                
  Proof.
    destruct SAFE as (_ & _ & LX4 & _). destruct LX4 as (_ & Hwb & _).
    assert (H : 0 <= is_wbits s <= 23) by (destruct Hwb as [[E _]|E]; lia).
    split; [exact H|]. split; [change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia | apply Z.pow_le_mono_r; lia].
  Qed.

                                    
  Definition cvFh : icv :=
    ICV sp regs strm p (inp - IPAD) outp WB (n + IPAD) NO (arr_len (is_window s)) f (zs_total_out (zc_strm zc)) fa ff 0 hp.
                                                                                                                     
  Hypothesis HP0 : hp <> 0.
  Hypothesis HCTX : hctx6 cvFh hb hd.
  Hypothesis HFIT : ZiHdKept.hfit hd.
  Hypothesis HREP : hrep6 mem hp hb hd.
  Hypothesis WCL0 : WCL s.                                                                               
                                                                                                            
  Definition hregs6 (g : gz_header) : list (word * Z) :=
    (Z_to_bv 64 hp, 80) :: ((match gzh_extra g with Some l => [(Z_to_bv 64 (hb_x hb), zlength l)] | None => [] end)
      ++ (match gzh_name g with Some l => [(Z_to_bv 64 (hb_n hb), zlength l)] | None => [] end)
      ++ (match gzh_comment g with Some l => [(Z_to_bv 64 (hb_c hb), zlength l)] | None => [] end)).

  Lemma consts_h : FL_ZCALLOC = AddrUS.f_zcalloc /\ FL_ZCFREE = AddrUS.f_zcfree /\ FL_FRA = 1024 /\ FL_IMG_TOP = AddrUS.img_hi /\ FL_RO_LO = AddrUS.img_lo
                 /\ FL_ISTATE_N = 7176 /\ FL_WIN_N = 32768 /\ FL_IFR = 464 /\ FL_ZWD = 320.
  Proof. repeat split. Qed.

                                    
  Lemma st_facts_h : 0 < p /\ p mod 16 = 0 /\ p + 7176 <= zcl /\ (p + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= p)
    /\ store_ok RSX mem (Z_to_bv 64 p) (Z.to_nat 7176) = true
    /\ (WB <> 0 -> 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= AddrUS.img_lo \/ AddrUS.img_hi <= WB)
                   /\ store_ok RSX mem (Z_to_bv 64 WB) (Z.to_nat (2 ^ is_wbits s)) = true).
  Proof.
    pose proof BOK as B. unfold blocks_ok, iblocks in B. apply Forall_cons_iff in B as [BS BW]. cbn [fst snd] in BS.
    unfold blk_okz, FL_ISTATE_N, FL_WIN_N, FL_IMG_TOP in BS, BW. destruct BS as (A16 & P1 & PZ & PIM & SOP).
    repeat (split; [assumption|]). intros HWB.
    destruct (Z.eqb_spec WB 0) as [E|E]; [exfalso; exact (HWB E)|].
    apply Forall_inv in BW. cbn [fst snd] in BW. destruct BW as (W16 & W1 & WZ & WIM & SOW). repeat split; assumption.
  Qed.

                                    
  Lemma ap_facts_h : sep (sp - 1024) 1024 strm 112 /\ sep (sp - 1024) 1024 outp NO /\ sep (sp - 1024) 1024 (inp - IPAD) (n + IPAD) /\ sep (sp - 1024) 1024 p 7176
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

                                    
  Lemma maps_h : mapped mem (sp - 464) 464 /\ mapped mem strm 112 /\ mapped mem p 7176 /\ (0 < NO -> mapped mem outp NO)
    /\ (WB <> 0 -> mapped mem WB (2 ^ is_wbits s)).
  Proof.
    pose proof st_facts_h as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB _]. pose proof (zlength_nonneg input) as N0.
    assert (KTOP : FL_IMG_TOP = AddrUS.img_hi) by reflexivity. assert (KRO : FL_RO_LO = AddrUS.img_lo) by reflexivity.
    assert (KFRA : FL_FRA = 1024) by reflexivity. rewrite KTOP in HTOP. rewrite KFRA in HZC, SOKf.
    destruct SAFE as (_ & ZC & _). pose proof (zcall_NO zc ZC) as HNO.
    split; [| split; [| split; [| split]]].
    - intros x Hx. apply (mapped_of_store_ok6u mem (sp - 1024) 1024); [lia| lia| lia| lia | exact SOKf | lia].
    - intros x Hx. apply (mapped_of_store_ok6u mem strm 112); [lia| lia| lia| | exact SOKz | exact Hx].
      specialize (IMG strm 112 ltac:(right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros x Hx. apply (mapped_of_store_ok6u mem p 7176); [lia| lia| lia| exact PIM| exact SOP | exact Hx].
    - intros HNO' x Hx. apply (mapped_of_store_ok6u mem outp NO); [lia| lia| lia| | exact SOKo | exact Hx].
      specialize (IMG outp NO ltac:(right; right; left; reflexivity)). rewrite KTOP, KRO in IMG. exact IMG.
    - intros HWB x Hx. destruct (W HWB) as (W1 & W16 & WZ & WIM & SOW).
      pose proof wb_pow_h as (_ & Hpw).
      apply (mapped_of_store_ok6u mem WB (2 ^ is_wbits s)); [lia| lia| lia| exact WIM| exact SOW | exact Hx].
  Qed.

                                    
  Lemma wn_facts_h : (WB = 0 -> arr_len (is_window s) = 0) /\ (WB <> 0 -> arr_len (is_window s) = (2 ^ is_wbits s)).
  Proof.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG). destruct SAFE as (U & _).
    split; [| exact WL].
    intros E. destruct U as ((SR & _ & WS) & _). rewrite (proj1 WIFF E) in WS. exact (proj1 WS).
  Qed.

  Lemma ictx_cvFh : ictx cvFh.
  Proof.
    pose proof st_facts_h as (P1 & P16 & PZ & PIM & SOP & W). pose proof RA as [RAB RA2]. pose proof (zlength_nonneg input) as N0.
    pose proof ap_facts_h as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & AW).
    pose proof wn_facts_h as [WN0 WN1].
    pose proof consts_h as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct SAFE as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO. destruct ZC as (_ & _ & _ & _ & Zto & _).
    rewrite KTOP in HTOP. rewrite KFRA in HZC.
    pose proof (IMG strm 112 ltac:(right; left; reflexivity)) as IMGz.
    pose proof (IMG outp NO ltac:(right; right; left; reflexivity)) as IMGo.
    pose proof (IMG (inp - IPAD) (n + IPAD) ltac:(right; right; right; left; reflexivity)) as IMGi. rewrite KTOP, KRO in IMGz, IMGo, IMGi.
    pose proof (ret_ok_ra ra RA) as RET. change (Z_to_bv 64 ra) with (zw ra) in RET. rewrite <- G1 in RET.
    assert (Hfa : 0 <= fa < 2 ^ 64 /\ 0 <= ff < 2 ^ 64) by (clear - FA FF; lia).
                                      
    pose proof wb_pow_h as (_ & Hpw).
    assert (HW : (arr_len (is_window s) = 0 /\ WB = 0)
                 \/ (arr_len (is_window s) = (2 ^ is_wbits s) /\ 0 < (2 ^ is_wbits s) <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0 /\ WB + (2 ^ is_wbits s) <= zcl /\ (WB + (2 ^ is_wbits s) <= 65536 \/ AddrUS.img_hi <= WB)
                     /\ sep (sp - 1024) 1024 WB (2 ^ is_wbits s) /\ sep strm 112 WB (2 ^ is_wbits s) /\ sep outp NO WB (2 ^ is_wbits s) /\ sep (inp - IPAD) (n + IPAD) WB (2 ^ is_wbits s) /\ sep p 7176 WB (2 ^ is_wbits s))).
    { destruct (Z.eq_dec WB 0) as [E|E]; [left; split; [exact (WN0 E) | exact E] | right].
      destruct (W E) as (W1 & W16 & WZ & WIM & SOW). destruct (AW E) as (B1 & B2 & B3 & B4 & B5).
      split; [exact (WN1 E)|]. split; [clear - Hpw; lia|]. repeat match goal with |- _ /\ _ => split end; assumption. }
                                      
    clear BOK AP IR WIFF HLD HPAD ZS IMG SOP SOKf SOKz SOKo IC W AW WN0 WN1 U LX4 Hpw.
    unfold cvFh. remember (arr_len (is_window s)) as WN eqn:EWN. clear EWN.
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
      | intros _; left; exact IMGo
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
                                    
                                    
                                    
  Lemma CMEM_entry_h : CMEM cvFh s (cpad (icall_of_zcall zc)) mem.
  Proof.
    pose proof st_facts_h as (P1 & P16 & PZ & PIM & SOP & W). pose proof (zlength_nonneg input) as N0.
    pose proof wn_facts_h as [WN0 WN1]. pose proof maps_h as (MF & MZ & MP & MO & MW).
    destruct SAFE as (U & ZC & LX4 & MSG & Hf). pose proof (zcall_NO zc ZC) as HNO.
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    destruct ZS as (C0 & C8 & C16 & C24 & C32 & C40 & C48 & C56 & C64 & C72 & C80 & C96). unfold cell8, cell4 in *.
    constructor; cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cpad icset_next_in icset_input
                      icall_of_zcall ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    - exact IC.
    - change (cv_hd cvFh) with hp. exact SC.
    - exact L1.
    - exact L2.
    - exact L3.
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). exact (WC E).
    -                                                                            
      intros i Hi. rewrite arr_get_pad4.
      destruct (Z_lt_le_dec i IPAD) as [Lo|Hi4].
      + unfold arr_of_list, parr_of_list. rewrite (arr_get_upd input _ 0 (i - IPAD) 0), arr_get_make.
        replace (0 <=? i - IPAD) with false by (symmetry; apply Z.leb_gt; clear - Lo; lia). cbn [andb].
        pose proof (holds_cells mem (inp - IPAD) [0; 0; 0; 0] ltac:(clear - INP0; lia) ltac:(change (zlength [0; 0; 0; 0]) with 4; clear - BI INP0 N0; lia) HPAD i ltac:(change (zlength [0; 0; 0; 0]) with 4; clear - Hi Lo; lia)) as P.
        cbv beta in P. destruct (Z.to_nat i) as [|[|[|[|[|k]]]]]; exact P.
      + rewrite arr_get_of_list by (clear - Hi Hi4; lia).
        pose proof (holds_cells mem inp input ltac:(clear - INP0; lia) ltac:(clear - BI; lia) HLD (i - IPAD) ltac:(clear - Hi Hi4; lia)) as P.
        replace (inp - IPAD + 1 * i) with (inp + 1 * (i - IPAD)) by (clear; lia). exact P.
    - intros i Hi. exfalso. clear - Hi. lia.
    - unfold izs6. cbn [cvFh cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq cpad icset_next_in icset_input icall_of_zcall ic_next_in ic_avail_in ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_msg ic_data_type].
      rewrite !Z.add_0_r. replace (inp - IPAD + (0 + IPAD)) with inp by (clear; lia). unfold FL_MSGA in C48. unfold cell.
      repeat match goal with |- _ /\ _ => split end; assumption.
    - unfold INF_FRAME, INF_SCRATCH. replace (sp - 256 - 208) with (sp - 464) by lia. exact MF.
    - exact MZ.
    - exact MP.
    - destruct (Z.eq_dec NO 0) as [E|E]; [intros x Hx; exfalso; clear - Hx E; lia | apply MO; clear - E HNO; lia].
    - intros HWN. assert (E : WB <> 0) by (intros E; apply HWN; exact (WN0 E)). rewrite (WN1 E). exact (MW E).
  Qed.

                                    
                                    
  Definition HLOOP6 : hloop_stmt :=
    InflHdArms6.hloop6 memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok CRC6 CRCN6 itable_run6_ok inflate_fast_spec6_holds FFOKc FASTOKc GFOB FFRAME CLPINVc
      CBC LL1C LL2C DISPATCH.
  Local Notation CALL6H := (InflHd6R.inflate_call6h cvFh ictx_cvFh memcpy_run6u_ok ROM6u ROM6_of_rod6 adler32_any_run6u_ok HLOOP6 DISPATCH ENTRYC PADC CRC6).
                                    
  Local Notation CALLW6H := (InflHd6W.inflate_callW6h cvFh ictx_cvFh ROM6u ROM6_of_rod6 adler32_any_run6u_ok HLOOP6 DISPATCH ENTRYC PADC ASKWB CRC6).

                                    

  Lemma frame_of_call_h : forall (g : gz_header) (Mg M' : word -> option byte) (put' : Z),
    hrep6 Mg hp hb g ->                                                                                           
    0 <= put' <= NO ->
    (forall x, mem x <> None -> M' x <> None) ->
    (forall x : word,
        ~ (sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp) -> ~ (p <= bv_unsigned x < p + 7176) ->
        ~ (strm <= bv_unsigned x < strm + 112) -> ~ (outp <= bv_unsigned x < outp + put') ->
        ~ (arr_len (is_window s) <> 0 /\ WB <= bv_unsigned x < WB + arr_len (is_window s)) ->
        ~ hfp6 hp hb g (bv_unsigned x) ->
        M' x = mem x) ->
    frame_mod mem M' (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, put') :: wz (iblocks q (2 ^ is_wbits s)))
                      ++ hregs6 g).
  Proof.
    intros g Mg M' put' HREPg Hput Hg HE. pose proof st_facts_h as (P1 & P16 & PZ & PIM & SOP & W). pose proof wn_facts_h as [WN0 WN1].
    destruct SAFE as (U & ZC & _). pose proof (zcall_NO zc ZC) as HNO. pose proof (zlength_nonneg input) as N0.
    pose proof consts_h as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD). rewrite KTOP in HTOP. rewrite KFRA in HZC.
    split; [| exact Hg].
    intros a Hout. apply outside_app in Hout. destruct Hout as [Hout Hh]. apply HE; unfold INF_FRAME, INF_SCRATCH; unfold iblocks, FL_IFR, FL_ISTATE_N, FL_WIN_N in Hout;
      cbn [outside wz map fst snd app] in Hout; unfold in_rng in Hout; change (Z_to_bv 64) with zw in Hout;
      pose proof (u64_range a) as Ha.
    - destruct Hout as [H1 _]. rewrite u_zw_small in H1 by (clear - HZC HTOP SP47; lia). clear - H1. lia.
    - destruct Hout as (_ & _ & _ & H4 & _). rewrite u_zw_small in H4 by (clear - P1 PZ HZC SP47; lia). clear - H4. lia.
    - destruct Hout as (_ & H2 & _). rewrite u_zw_small in H2 by (clear - STRM0 STRM47; lia). clear - H2. lia.
    - destruct Hout as (_ & _ & H3 & _). rewrite u_zw_small in H3 by (clear - OUTP0 BO HNO; lia). clear - H3. lia.
    - destruct (Z.eqb_spec WB 0) as [E|E].
      + rewrite (WN0 E). clear. lia.
      + cbn [outside map fst snd] in Hout. destruct Hout as (_ & _ & _ & _ & H5 & _). destruct (W E) as (W1 & _ & WZ & _).
        unfold in_rng in H5. change (Z_to_bv 64) with zw in H5.
        rewrite u_zw_small in H5 by (clear - W1 WZ HZC SP47; lia). rewrite (WN1 E). clear - H5. lia.
    -                             
      intros Hf. pose proof HREPg as HR6. unfold hrep6 in HR6.
      destruct HR6 as (H0 & _ & H80 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & X1 & X2 & X3).
      unfold hregs6 in Hh. cbn [outside] in Hh. destruct Hh as (Hh0 & Hh). apply outside_app in Hh. destruct Hh as (Hx & Hh).
      apply outside_app in Hh. destruct Hh as (Hn & Hc). unfold in_rng in Hh0. change (Z_to_bv 64) with zw in Hh0, Hx, Hn, Hc.
      unfold hfp6 in Hf. destruct Hf as [Hf|[Hf|[Hf|Hf]]].
      + apply Hh0. rewrite u_zw_small by (clear - H0 H80; lia). exact Hf.
      + destruct (gzh_extra g) as [l|]; [| contradiction]. cbn [outside obuf6 obuf_in] in Hx, X1, Hf. destruct Hx as (Hx & _).
        apply Hx. unfold in_rng. destruct X1 as (Xp & Xb & _). rewrite u_zw_small by (clear - Xp Xb; pose proof (zlength_nonneg l); lia). exact Hf.
      + destruct (gzh_name g) as [l|]; [| contradiction]. cbn [outside obuf6 obuf_in] in Hn, X2, Hf. destruct Hn as (Hn & _).
        apply Hn. unfold in_rng. destruct X2 as (Xp & Xb & _). rewrite u_zw_small by (clear - Xp Xb; pose proof (zlength_nonneg l); lia). exact Hf.
      + destruct (gzh_comment g) as [l|]; [| contradiction]. cbn [outside obuf6 obuf_in] in Hc, X3, Hf. destruct Hc as (Hc & _).
        apply Hc. unfold in_rng. destruct X3 as (Xp & Xb & _). rewrite u_zw_small by (clear - Xp Xb; pose proof (zlength_nonneg l); lia). exact Hf.
  Qed.

  Lemma post_of_CMEM_h : forall ans (M' : word -> option byte) (cf : icall) (sh : inflate_state),
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in
    iset_length sh 0 = iset_length s' 0 ->
    CMEM cvFh sh cf M' -> LXS sh -> (is_wbits sh = is_wbits s \/ is_wbits s = 0) -> CCUR cvFh cf -> 0 <= ic_next_out cf <= NO ->
    FL_IREP M' q (iset_head sh hp)
    /\ izs_cells FL_MSGA M' strm (inp + (ic_next_in cf - IPAD)) (n - (ic_next_in cf - IPAD)) (outp + ic_next_out cf) (NO - ic_next_out cf) (zstrm_of_icall cf) p fa ff
    /\ holds RSX M' outp (arr_slice (ic_outbuf cf) 0 (ic_next_out cf))
    /\ (WB = 0 <-> is_window_blk sh = None)
    /\ cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf)).                                  
  Proof.
    intros ans M' cf sh HA. cbv zeta. intros BR HM' HXS Ewb HCC Hput.
    pose proof st_facts_h as (P1 & P16 & PZ & PIM & SOP & W). pose proof wn_facts_h as [WN0 WN1].
    destruct SAFE as (U & ZC & LX4 & MSG & Hf).
    destruct IR as ((SC & L1 & L2 & L3 & WC & WI & WL) & MR & RG).
    assert (HN4 : n + IPAD < 2 ^ 32) by (clear - N31; lia).
    pose proof WCL0 as WC0.                            
    pose proof (POSTC ivar_16 ans s zc f U ZC HN4 WC0) as U'.
    destruct (inflate_p ivar_16 ans s zc f) as [[s' z'] asked] eqn:EP. cbn [fst snd] in HA, BR, U' |- *.
    assert (Eblk : is_window_blk sh = is_window_blk s') by exact (f_equal is_window_blk BR).
    assert (Ewin : is_window sh = is_window s') by exact (f_equal is_window BR).
    assert (Ewbs : is_wbits sh = is_wbits s') by exact (f_equal is_wbits BR).
    assert (Emd : is_mode sh = is_mode s') by exact (f_equal is_mode BR).
    assert (BLK : (WB = 0 <-> is_window_blk sh = None)).
    { rewrite Eblk. destruct (Z.eq_dec WB 0) as [E|E].
      - pose proof (inflate_p_blk_none DISPATCH ENTRYC PADC ans s zc f U ZC HN4 WC0 (proj1 WIFF E)) as X. rewrite EP in X. cbn [fst snd] in X.
        split; [intros _; exact (X HA) | intros _; exact E].
      - assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
        pose proof (inflate_p_blk DISPATCH ENTRYC PADC ans s zc f U ZC HN4 WC0 Hb) as X. rewrite EP in X. cbn [fst snd] in X. destruct X as [_ X].
        split; [intros X0; exfalso; exact (E X0) | intros X0; exfalso; exact (X X0)]. }
    assert (WL' : WB <> 0 -> arr_len (is_window sh) = 2 ^ is_wbits sh).
    { rewrite Ewin, Ewbs. intros E. destruct U' as ((SR' & _ & WS') & _).
      destruct (is_window_blk s') as [b|] eqn:EB; [| exfalso; exact (E (proj2 BLK Eblk))].
      destruct WS' as [L' _]. exact L'. }
    pose proof wb_pow_h as (_ & Hpw).
    destruct HM' as [Rod' Sc' Lens' Work' Codes' Win' In' Out' Zs' _ _ _ _ _].
    cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd] in *.
    assert (DT' : cell s6u_segs M' (strm + 88) 4 (zs_data_type (zstrm_of_icall cf))).                                  
    { pose proof Zs' as Zd. unfold izs6 in Zd. cbn [cv_ZP] in Zd. destruct Zd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt). exact Zdt. }
    split; [| split; [| split; [| split; [exact BLK| exact DT']]]].
    -                                   
      split; [| split; [| exact RG]].
      + split; [exact Sc'|]. split; [exact Lens'|]. split; [exact Work'|]. split; [exact Codes'|].
        split; [| split; [exact BLK | exact WL']].
        intros E. destruct Ewb as [Ewb|Ewb0].
        2:{ exfalso. assert (Hb : is_window_blk s <> None) by (intros X; exact (E (proj2 WIFF X))).
            apply Hb. apply (InfcWb0.win0 s WCL0); [destruct LX4 as (Lw & _); clear - Lw Ewb0; lia | exact Ewb0]. }
        try change (is_window (iset_head sh hp)) with (is_window sh). try change (is_wbits (iset_head sh hp)) with (is_wbits sh).
        rewrite (WL' E), Ewb. rewrite <- (WN1 E). apply Win'. rewrite (WN1 E). clear - Hpw; lia.
      + change (is_mode (iset_head sh hp)) with (is_mode sh). rewrite Emd. destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
    -                                   
      unfold izs6 in Zs'. cbn [cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq] in Zs'.
      destruct Zs' as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold CCUR in HCC. cbn [cvFh cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg]. unfold cell in *.
      rewrite Z.add_0_r in Z0.
      replace (inp + (ic_next_in cf - IPAD)) with (inp - IPAD + ic_next_in cf) by (clear; lia).
      replace (n - (ic_next_in cf - IPAD)) with (ic_avail_in cf) by (clear - Q3; lia).
      replace (NO - ic_next_out cf) with (ic_avail_out cf) by (clear - Q6; lia).
      repeat match goal with |- _ /\ _ => split end; assumption.
    -                                   
      pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl.
      apply cells_holds; [clear - OUTP0; lia | rewrite Hl; clear - BO Hput; lia |].
      rewrite Hl. replace (Z.max 0 (ic_next_out cf)) with (ic_next_out cf) by (clear - Hput; lia).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.Itab6u.cells_extf; [exact Out'|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.

  Theorem inflate_fl_Rh : forall ans,
    snd (inflate_p ivar_16 ans s zc f) = None ->
    let s' := fst (fst (inflate_p ivar_16 ans s zc f)) in let r := snd (fst (inflate_p ivar_16 ans s zc f)) in
    let hd' := snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd))) in
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z) (sh : inflate_state),
      InflateHmBridge.brel (sh, r) (s', r)
      /\ 0 <= nout <= NO
      /\ frame_mod mem mem' (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
                             ++ hregs6 hd')                                          
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp
      /\ getr regs' 1 = Z_to_bv 64 ra                                                                                  
      /\ rkeep regs regs' FL_KEEP
      /\ (                                                               
          nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n                                                                         
          /\ FL_IREP mem' q (iset_head sh hp)
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ (WB = 0 <-> is_window_blk sh = None)
          /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r)))
      /\ hrep6 mem' hp hb hd' /\ ZiHdKept.hrel hd hd'                                  
      /\ is_length sh = is_length (w_s (fst (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd))))).           
  Proof.
    intros ans HA. cbv zeta.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts_h as (KA & KF & _).
    assert (HFA : 0 < cv_fa cvFh) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvFh) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    pose proof (CALL6H s zc mem ans hb hd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF CMEM_entry_h G2 G10 G11 HP0 HCTX HFIT HREP HA) as X.
    cbv zeta in X. cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in X.
    destruct X as (R' & M' & put' & sh & BR & RUN & A10 & A2 & Hkeep & A3 & A4 & Hput & Hg & HE & POST & HRf & HKf & HLf).
    exists R', M', put', sh.
    split; [exact BR|].
    split; [exact Hput|].
    split; [exact (frame_of_call_h _ M' M' put' HRf Hput Hg HE)|].
    split; [rewrite G1 in RUN; exact RUN|].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Hkeep 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Hkeep. cbn [In]. clear - Hrg. tauto. }
    split; [| split; [exact HRf | split; [exact HKf | exact HLf]]].
    destruct POST as (cf & Ezf & Eput & HM' & HXS' & Ewb' & MSG' & HCC).
    pose proof (post_of_CMEM_h ans M' cf sh HA (proj1 BR) HM' HXS' Ewb' HCC ltac:(rewrite Eput; exact Hput)) as (IR' & ZS' & HLD' & BLK' & DT').
    rewrite Ezf. cbn [zret_of_icall zr_consumed zr_output zr_strm zr_rc cunpad icset_next_in ic_next_in ic_outbuf ic_next_out]. rewrite Eput.
    unfold CCUR in HCC. cbn [cvFh cv_NI cv_NO] in HCC. destruct HCC as (Q1 & Q2 & Q3 & _).
    split; [rewrite arr_slice_length; clear - Hput; lia|].
    split; [clear - Q1 Q2 Q3; lia|].
    rewrite Eput in ZS', HLD'.
    split; [exact IR'|]. split; [exact ZS'|]. split; [exact HLD'|]. split; [exact BLK' | exact DT'].
  Qed.

  Lemma cvFh_cvWh : WB = 0 -> arr_len (is_window s) = 0 -> cvFh = cvWh regs sp q inp outp zc f 0 0 fa ff hp.
  Proof. intros E1 E2. unfold cvFh, cvWh. rewrite E1, E2. reflexivity. Qed.

  Theorem inflate_fl_Wh : forall ans sz,
    snd (inflate_p ivar_16 ans s zc f) = Some sz ->
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z),
      0 <= nout <= NO
      /\ frame_mod mem mem' (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks q (2 ^ is_wbits s)))
                             ++ hregs6 (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))))           
      /\ (WB = 0 /\
          msteps RSX (mkst regs (Z_to_bv 64 FL_A_INFLATE) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 FL_A_ZW) mem' (seg_rom RSX))
          /\ getr regs' 13 = Z_to_bv 64 fa /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz /\ getr regs' 12 = Z_to_bv 64 1
          /\ getr regs' 2 = Z_to_bv 64 (sp - FL_ZWD) /\ getr regs' 3 = getr regs 3 /\ getr regs' 4 = getr regs 4
          /\ TWFH regs regs' q inp outp s zc f fa ff sz mem' hp hb hd).
  Proof.
    intros ans sz HA.
    destruct SAFE as (U & ZC & LX4 & MSG & Hf) eqn:ESAFE. clear ESAFE.
    pose proof consts_h as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    assert (HFA : 0 < cv_fa cvFh) by (cbn; clear - FA; lia).
    assert (HFF : 0 < cv_ff cvFh) by (cbn; clear - FF; lia).
    assert (HXS : LXS s) by exact LX4.
    assert (HA' : snd (inflate_p ivar_16 ans s zc (cv_flush cvFh)) <> None) by (cbn; rewrite HA; discriminate).
    pose proof (CALLW6H s zc mem ans hb hd eq_refl eq_refl eq_refl eq_refl U WCL0 ZC HXS MSG HFA HFF CMEM_entry_h G2 G10 G11 HP0 HCTX HFIT HREP HA') as X.
    cbn [cv_flush cvFh] in X.
    destruct X as (R' & M' & s0 & cx & rx & L0 & EQL & RL0 & EST & EL0 & LN & EWB & EWN & PI & HX & Ewb & W8x & (SR & RIv & CIv & Hws0) & RUN & WS & Hg & HE & HRf & HKf).
    set (sx := iset_length s0 L0) in *.
    cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in EWN, HE.
    pose proof wn_facts_h as [WN0 WN1].
    assert (EWB0 : WB = 0) by (destruct (Z.eq_dec WB 0) as [E|E]; [exact E | exfalso; pose proof (WN1 E) as X; rewrite EWN in X; pose proof wb_pow_h as (_ & Hpw); lia]).
    pose proof RIv as RIx. unfold RINV in RIx. cbn [cvFh cv_NI cv_NO rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
    exists R', M', (ir_put rx).
    split; [exact Hput|].
    split.
    { apply (frame_of_call_h _ M' M' (ir_put rx) HRf Hput Hg). intros x N1 N2 N3 N4 N5 N6. apply HE; assumption. }
    pose proof HX as HXx. unfold LX in HXx. cbn [w_s w_c w_r] in HXx. destruct HXx as (Xwrap & Xwbits & _).
    assert (Hchk : inflateStateCheck s = false).
    { destruct U as ((SRs & _) & _). unfold SRNGq in SRs. destruct SRs as (Smode & _). destruct LX4 as (_ & _ & Llv & _).
      unfold inflateStateCheck. unfold live_mode, HEAD, MEM, SYNC, FLAGS, HCRC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Smode Llv; lia. }
    assert (Esz : sz = 2 ^ is_wbits sx) by exact (inflate_p_asked ans s zc f s0 cx rx sz Hchk EQL ltac:(change (is_wbits s0) with (is_wbits sx); destruct (proj1 Xwbits); lia) HA).
    split; [exact EWB0|].
    split; [exact RUN|].
                                                                                                                          
    destruct WS as (W13 & W10 & W11 & W12 & W2 & W8 & W9 & W18 & W19 & W23 & W27 & W3 & W4 & HM' & F8 & F16 & F24 & F32 & F40 & F48 & F56).
    cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in W13, W10, W11, W12, W2, W8, W9, W18, W19, W23, W27, W3, W4, F8, F16, F24, F32, F40, F48, F56.
    unfold INF_FRAME in W2, F8, F16, F24, F32, F40, F48, F56.
    split; [exact W13|]. split; [exact W10|]. split; [unfold uw_ws in W11; rewrite <- Esz in W11; exact W11|]. split; [exact W12|].
    split; [rewrite KZWD; replace (sp - 320) with (sp - 256 - 64) by (clear; lia); exact W2|].
    split; [exact W3|]. split; [exact W4|].
                                      
    pose proof (cvFh_cvWh EWB0 EWN) as EV.
    exists sp, s0, cx, rx, L0. cbv zeta. rewrite <- EV.
    split; [exact G2|]. split; [exact Hchk|]. split; [exact EQL|]. split; [exact RL0|]. split; [exact EST|]. split; [exact EL0|]. split; [exact LN|]. split; [exact EWB|].
    split; [exact HX|]. split; [exact Ewb|]. split; [exact Esz|]. split; [exact W8x|]. split; [exact SR|]. split; [exact RIv|]. split; [exact CIv|]. split; [exact Hws0|].
    split; [exact U|]. split; [exact ZC|]. split; [exact LX4|]. split; [exact MSG|].
    split; [exact EWB0|]. split; [exact (proj1 WIFF EWB0)|]. split; [exact EWN|].
    split; [exact ictx_cvFh|]. split; [destruct IR as (_ & _ & RG); exact RG|].
    split.
    { unfold WSTR. cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq]. unfold INF_FRAME.
      repeat match goal with |- _ /\ _ => split end; assumption. }
    split; [exact W3|]. split; [exact W4|].
    split; [exact (LMEMC_of _ _ _ HM')|].
    split; [unfold UWC, INF_FRAME; repeat match goal with |- _ /\ _ => split end; assumption|].
    pose proof (lm_map_f _ _ _ HM') as Mf. pose proof (lm_map_Z _ _ _ HM') as Mz. pose proof (lm_map_S _ _ _ HM') as Ms. pose proof (lm_map_P _ _ _ HM') as Mp.
    cbn [cvFh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Mf, Mz, Ms, Mp.
    split; [exact Mf|]. split; [exact Mz|]. split; [exact Ms|]. split; [exact Mp|].
    split; [exact HP0|]. split; [exact HCTX|]. split; [exact HFIT|]. split; [exact HRf | exact HKf].
  Qed.
End INFH.
End FXG.
