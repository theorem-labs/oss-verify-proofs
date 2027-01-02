(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ICall6Bhp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/ICall6B.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import ICall6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import FlInf6p.    
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPSImg.psegsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdSp InflHd1p InflHdLoopp InflHd6Cp ICall6Bp ICall6hp.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section INBH.
   
  Variables (R0 RW regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff w sz : Z) (b : blk).
  Variables (hp : Z) (hb : hbufs) (hd : gz_header).    
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis HT : TWFH R0 RW q inp outp s zc f fa ff sz mem hp hb hd.
   
  Hypothesis WAP : forall x, hfp6 hp hb hd x -> ~ (w <= x < w + sz).
  Hypothesis RK : rkeep RW regs FL_KEEP.
  Hypothesis G2 : getr R0 2 = zw sp.
  Hypothesis G1 : getr R0 1 = zw ra.
  Hypothesis G11 : getr R0 11 = zw f.
  Hypothesis P10 : getr regs 10 = zw w.
  Hypothesis P2 : getr regs 2 = zw (sp - FL_ZWD).
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis IC : rod6p_clear mem.    
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis BW : blk_okz RSX mem FL_IMG_TOP zcl w sz.    
  Hypothesis AP : all_apart ((w, sz) :: (sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
   
  Hypothesis POSTC : postc_stmt.
  Hypothesis MEMCPY6 : memcpy_run6p.    

   
  Definition cvBh : icv := cvWh R0 sp q inp outp zc f w sz fa ff hp.

  

  Lemma inflate_fl_inbh_tail_B :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    let sx : inflate_state := iset_length s0 L0 in
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (RG : IRANGES q),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (s' : inflate_state),
    forall (M5 : word -> option byte),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (U' : UIc s'),
    forall (BR5 : iset_length s5 0 = iset_length s' 0),
    forall (Hput : 0 <= ir_put rx <= NO),
    ir_put rx = zlength (arr_slice (ic_outbuf cf) 0 (ic_next_out cf)) /\ - (4) <= ic_next_in cf <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + ic_next_in cf) (n - ic_next_in cf) (outp + ir_put rx) (NO - ir_put rx) (zstrm_of_icall cf) p fa ff /\ holds RSX M5 outp (arr_slice (ic_outbuf cf) 0 (ic_next_out cf)) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zstrm_of_icall cf)).
  Proof.
    intros s0 cx rx L0 sx Esz RG Hpw CP0 W1 WZ g sF F8 F18 cf Hwbs s5 s' M5 CM5 Hno5 HCC5 U' BR5 Hput.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    unfold CCUR in HCC5. cbn [cvBh cvWh cv_NI cv_NO cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in HCC5. destruct HCC5 as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    rewrite Hno5.
    split; [rewrite arr_slice_length; clear - Hput; lia|].
    split; [rewrite <- Hno5 in *; clear - V1 V2 V3; lia|].
     
    pose proof (uwc_fields sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) as UF. cbv zeta in UF. fold s5 in UF.
    destruct UF as (_ & _ & _ & _ & _ & U6 & _ & _ & _ & _ & U11).
    assert (Hblk5 : is_window_blk s5 = Some b) by (rewrite U11; exact F18).
    assert (Hwl5 : arr_len (is_window s5) = sz).
    { destruct U' as ((SR' & _ & WS') & _).
      assert (Eb5 : is_window_blk s' = Some b) by (rewrite <- Hblk5; exact (eq_sym (f_equal is_window_blk BR5))).
      assert (Ew5 : is_window s5 = is_window s') by exact (f_equal is_window BR5).
      assert (Ewb5 : is_wbits s5 = is_wbits s') by exact (f_equal is_wbits BR5).
      rewrite Eb5 in WS'. destruct WS' as [L' _]. rewrite Ew5, L', <- Ewb5, U6, F8, Hwbs. exact (eq_sym Esz). }
    destruct CM5 as [Rod5 Sc5 Lens5 Work5 Codes5 Win5 In5 Out5 Zs5 _ _ _ _ _].
    cbn [cvBh cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd] in *.
    split.
    {  
      unfold FL_IREP, ISREP6p, IRANGES. cbn [ip_p ip_strm ip_w]. unfold FL_ISTATE_N, FL_WIN_N.
      split; [| split].
      - split; [exact Sc5|]. split; [exact Lens5|]. split; [exact Work5|]. split; [exact Codes5|].
        split; [intros _; try change (is_window (iset_head s5 hp)) with (is_window s5); rewrite Hwl5; apply Win5; clear - Hpw; lia|].
        split; [change (is_window_blk (iset_head s5 hp)) with (is_window_blk s5); rewrite Hblk5; split; [intros E; exfalso; clear - E W1; lia | intros E; discriminate E]|].
        intros _; try change (is_window (iset_head s5 hp)) with (is_window s5); try change (is_wbits (iset_head s5 hp)) with (is_wbits s5);
        rewrite U6, F8, Hwbs, Hwl5; exact Esz.
      - change (is_mode (iset_head s5 hp)) with (is_mode s5). rewrite (f_equal is_mode BR5 : is_mode s5 = is_mode s').
        destruct U' as ((SR' & _) & _). destruct SR' as (Smode' & _). exact Smode'.
      - unfold IRANGES, FL_ISTATE_N, FL_WIN_N in RG. clear - RG W1 WZ HZC SP47 Hpw. lia. }
    split.
    {  
      unfold izs6p in Zs5. cbn [cvBh cvWh cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Zs5.
      destruct Zs5 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      replace (inp - IPAD + (ic_next_in cf + IPAD)) with (inp + ic_next_in cf) in Z0 by (clear; lia).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg]. unfold cell in *.
      rewrite Z.add_0_r in Z0. rewrite Hno5 in Z24.
      replace (n - ic_next_in cf) with (ic_avail_in cf) by (clear - V3; lia).
      replace (NO - ir_put rx) with (ic_avail_out cf) by (rewrite <- Hno5; clear - V6; lia).
      repeat match goal with |- _ /\ _ => split end; assumption. }
    split; [| unfold izs6p in Zs5; cbn [cvBh cvWh cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Zs5;
              destruct Zs5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); exact Zdt].    
     
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ir_put rx)) as Hl.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    rewrite <- Hno5. eapply cells_extf; [exact Out5|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.

  

  Lemma inflate_fl_inbh_tail_A :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (s' : inflate_state),
    forall (Es' : iset_length s' L0 = s5),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (U' : UIc s'),
    forall (BR5 : iset_length s5 0 = iset_length s' 0),
    forall (Hput : 0 <= ir_put rx <= NO),
    getr R5 10 = Z_to_bv 64 (zr_rc (zret_of_icall cf (retv cvBh f rx))) /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ - (4) <= zr_consumed (zret_of_icall cf (retv cvBh f rx)) <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed (zret_of_icall cf (retv cvBh f rx))) (n - zr_consumed (zret_of_icall cf (retv cvBh f rx))) (outp + ir_put rx) (NO - ir_put rx) (zr_strm (zret_of_icall cf (retv cvBh f rx))) p fa ff /\ holds RSX M5 outp (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm (zret_of_icall cf (retv cvBh f rx))))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 sx EL0 Esz RG HCTXw HRf HKf Hpw CP0 W1 WZ g M1 EQ1 sF F2 F8 F18 cf Hwbs s5 s' Es' R5 M5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 U' BR5 Hput.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    cbn [zret_of_icall zr_rc zr_consumed zr_output zr_strm].
    split; [exact A10|]. split; [exact A2|].
    split; [rewrite (Asv 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]]; [exact A3 | exact A4 |]. apply Asv. cbn [In]. clear - Hrg. tauto. }
    split; [| split; [| split; [exact HKf|]]].
    3: {  
      rewrite <- Es', InflateHmBridge.is_length_len, (hrun_length _ _ EL0). exact (eq_sym (InflateHmBridge.is_length_len s0 L0)). }
    2: {  
      apply (hrep6_agree [(sp - INF_FRAME - INF_SCRATCH, INF_FRAME + INF_SCRATCH); (p, 7176); (w, sz)] mem M5 hp hb _ HRf).
      - intros x Hx. cbn [in_franges] in Hx.
        rewrite (HE5 x); [| intros Y; apply Hx; left; unfold INF_FRAME, INF_SCRATCH in *; lia
                          | intros Y; apply Hx; right; left; exact Y | intros Y; apply Hx; right; right; left; exact Y].
        apply EQ1. intros Y; apply Hx. right; left. lia.
      - intros x Hx. apply Hg5. subst M1. apply wbytes_grows. exact Hx.
      - intros x Hin Hfp. pose proof (hfp6_hrel hp hb hd _ mem HKf HRf x Hfp) as Hfp0.
        destruct HCTXw as (HCf & _). destruct (HCf x Hfp0) as (N1 & N2 & _). pose proof (WAP x Hfp0) as N7.
        cbn [in_franges] in Hin. cbn [cvWh cv_sp cv_S] in N1, N2.
        destruct Hin as [A|[A|[A|[]]]]; [apply N1; unfold INF_FRAME, INF_SCRATCH in *; lia | exact (N2 A) | exact (N7 A)]. }
     
    exact (inflate_fl_inbh_tail_B s0 cx rx L0 Esz RG Hpw CP0 W1 WZ F8 F18 Hwbs s' M5 CM5 Hno5 HCC5 U' BR5 Hput).
  Qed.

  

  Lemma inflate_fl_inbh_tail_D :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (Csp : IMG6P_TOP + 224 + 192 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0),
    forall (CS : 0 < p /\ p + 7176 < 2 ^ 63 /\ p mod 16 = 0),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    forall (R1 : bvmap 5 word),
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (Hms0 : msteps RSX (mkst regs (Z_to_bv 64 pc6p_zb) mem s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)),
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (s' : inflate_state),
    forall (Es' : iset_length s' L0 = s5),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (Hms5 : msteps RSX (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom) (mkst R5 (zw ra) M5 s6p_rom)),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (U' : UIc s'),
    forall (BR5 : iset_length s5 0 = iset_length s' 0),
    forall (Hput : 0 <= ir_put rx <= NO),
    (forall o : Z, 0 <= o < sz -> g o = mbyte mem (w + o)) /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst R5 (Z_to_bv 64 ra) M5 (seg_rom RSX)) /\ 0 <= ir_put rx <= NO /\ frame_mod mem M5 (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, ir_put rx) :: wz (iblocks {| ip_strm := strm; ip_p := p; ip_w := w |} sz)) ++ hregs6 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2) /\ getr R5 10 = Z_to_bv 64 (zr_rc (zret_of_icall cf (retv cvBh f rx))) /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ - (4) <= zr_consumed (zret_of_icall cf (retv cvBh f rx)) <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed (zret_of_icall cf (retv cvBh f rx))) (n - zr_consumed (zret_of_icall cf (retv cvBh f rx))) (outp + ir_put rx) (NO - ir_put rx) (zr_strm (zret_of_icall cf (retv cvBh f rx))) p fa ff /\ holds RSX M5 outp (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm (zret_of_icall cf (retv cvBh f rx))))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 sx EL0 Esz RG HCTXw HRf HKf Hpw Csp CS CP0 W1 WZ g R1 M1 Hms0 EQ1 sF F2 F8 F18 cf Hwbs s5 s' Es' R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 U' BR5 Hput.
    unfold IMG6P_TOP in Csp.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    split; [intros o _; reflexivity|].
    split; [eapply msteps_trans; [exact Hms0 | exact Hms5]|].
    split; [exact Hput|].
    split.
    {  
      split.
      - intros a Hout. pose proof (u64_range a) as Ha.
        unfold iblocks, FL_IFR, FL_ISTATE_N, FL_WIN_N in Hout. cbn [ip_p ip_w ip_strm] in Hout.
        replace (w =? 0) with false in Hout by (symmetry; apply Z.eqb_neq; clear - W1; lia).
        cbn [outside wz map fst snd app] in Hout. unfold in_rng in Hout. change (Z_to_bv 64) with zw in Hout.
        destruct Hout as (H1 & H2 & H3 & H4 & H5 & _).
        rewrite u_zw_small in H1 by (clear - Csp; lia). rewrite u_zw_small in H4 by (clear - CS; lia). rewrite u_zw_small in H5 by (clear - W1 WZ HZC SP47 Hpw; lia).
        rewrite (HE5 a); [| unfold INF_FRAME, INF_SCRATCH; clear - H1; lia | clear - H4; lia | clear - H5; lia].
        apply EQ1. clear - H4. lia.
      - intros x Hx. apply Hg5. subst M1. apply wbytes_grows. exact Hx. }
     
    exact (inflate_fl_inbh_tail_A s0 cx rx L0 EL0 Esz RG HCTXw HRf HKf Hpw CP0 W1 WZ EQ1 F2 F8 F18 Hwbs s' Es' R5 M5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 U' BR5 Hput).
  Qed.

  

  Lemma inflate_fl_inbh_tail_C :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    forall (RL0 : L0 = is_length s0 \/ InflateHmBridge.live_mode (is_mode s0) = false /\ 0 <= L0 < 2 ^ 32),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (Csp : IMG6P_TOP + 224 + 192 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0),
    forall (CS : 0 < p /\ p + 7176 < 2 ^ 63 /\ p mod 16 = 0),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    forall (Rpt0 : 0 <= ir_put rx),
    forall (Rlf0 : 0 <= ir_left rx),
    forall (Rpl : ir_put rx + ir_left rx = NO),
    forall (R1 : bvmap 5 word),
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (Hms0 : msteps RSX (mkst regs (Z_to_bv 64 pc6p_zb) mem s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)),
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (s' : inflate_state),
    forall (Es' : iset_length s' L0 = s5),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (Hms5 : msteps RSX (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom) (mkst R5 (zw ra) M5 s6p_rom)),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (LEN0 : is_length s' = is_length s0),
    forall (MOD0 : is_mode s' = is_mode s0 \/ is_mode s' = MEM),
    forall (U' : UIc s'),
    InflateHmBridge.brel (s5, zret_of_icall cf (retv cvBh f rx)) (s', zret_of_icall cf (retv cvBh f rx)) /\ (forall o : Z, 0 <= o < sz -> g o = mbyte mem (w + o)) /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst R5 (Z_to_bv 64 ra) M5 (seg_rom RSX)) /\ 0 <= ir_put rx <= NO /\ frame_mod mem M5 (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, ir_put rx) :: wz (iblocks {| ip_strm := strm; ip_p := p; ip_w := w |} sz)) ++ hregs6 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2) /\ getr R5 10 = Z_to_bv 64 (zr_rc (zret_of_icall cf (retv cvBh f rx))) /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ - (4) <= zr_consumed (zret_of_icall cf (retv cvBh f rx)) <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed (zret_of_icall cf (retv cvBh f rx))) (n - zr_consumed (zret_of_icall cf (retv cvBh f rx))) (outp + ir_put rx) (NO - ir_put rx) (zr_strm (zret_of_icall cf (retv cvBh f rx))) p fa ff /\ holds RSX M5 outp (zr_output (zret_of_icall cf (retv cvBh f rx))) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm (zret_of_icall cf (retv cvBh f rx))))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 RL0 sx EL0 Esz RG HCTXw HRf HKf Hpw Csp CS CP0 W1 WZ g Rpt0 Rlf0 Rpl R1 M1 Hms0 EQ1 sF F2 F8 F18 cf Hwbs s5 s' Es' R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 LEN0 MOD0 U'.
    unfold IMG6P_TOP in Csp.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    assert (BR5 : iset_length s5 0 = iset_length s' 0) by (rewrite <- Es'; reflexivity).
    split.
    { rewrite <- Es'. apply InflateHmBridge.brel_len. destruct RL0 as [EL | (D & LL)].
      - left. rewrite LEN0. exact EL.
      - right. split; [| exact LL]. apply InflateHmBridge.dead_live.
        destruct MOD0 as [Em | Em]; rewrite Em; [exact D | reflexivity]. }
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
     
    exact (inflate_fl_inbh_tail_D s0 cx rx L0 EL0 Esz RG HCTXw HRf HKf Hpw Csp CS CP0 W1 WZ R1 Hms0 EQ1 F2 F8 F18 Hwbs s' Es' R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 U' BR5 Hput).
  Qed.

  

  Lemma inflate_fl_inbh_tail_F :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    forall (RL0 : L0 = is_length s0 \/ InflateHmBridge.live_mode (is_mode s0) = false /\ 0 <= L0 < 2 ^ 32),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (U : UIc s),
    forall (ZC : zcall_ok zc),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (Csp : IMG6P_TOP + 224 + 192 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0),
    forall (CS : 0 < p /\ p + 7176 < 2 ^ 63 /\ p mod 16 = 0),
    forall (CI0 : 0 < inp - 4 /\ inp - 4 + (n + 4) < 2 ^ 63 /\ 4 <= n + 4 < 2 ^ 31),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    forall (Rpt0 : 0 <= ir_put rx),
    forall (Rlf0 : 0 <= ir_left rx),
    forall (Rpl : ir_put rx + ir_left rx = NO),
    forall (R1 : bvmap 5 word),
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (Hms0 : msteps RSX (mkst regs (Z_to_bv 64 pc6p_zb) mem s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)),
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (s' : inflate_state),
    forall (r' : ZRet),
    forall (asked : option Z),
    forall (EP : inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |} = (s', r', asked)),
    forall (EQP : (iset_length s' L0, r') = (s5, zret_of_icall cf (retv cvBh f rx))),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (Hms5 : msteps RSX (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom) (mkst R5 (zw ra) M5 s6p_rom)),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (EIPg : inflate_p ivar_16 (Some (b, g)) s zc f = lvres (Some (b, g)) f SLeave {| w_s := s0; w_c := cx; w_r := rx |}),
    forall (LEN0 : is_length s' = is_length s0),
    forall (MOD0 : is_mode s' = is_mode s0 \/ is_mode s' = MEM),
    forall (WCs : WCL s),
    InflateHmBridge.brel (s5, r') (s', r') /\ (forall o : Z, 0 <= o < sz -> g o = mbyte mem (w + o)) /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst R5 (Z_to_bv 64 ra) M5 (seg_rom RSX)) /\ 0 <= ir_put rx <= NO /\ frame_mod mem M5 (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, ir_put rx) :: wz (iblocks {| ip_strm := strm; ip_p := p; ip_w := w |} sz)) ++ hregs6 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2) /\ getr R5 10 = Z_to_bv 64 (zr_rc r') /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output r') /\ - (4) <= zr_consumed r' <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed r') (n - zr_consumed r') (outp + ir_put rx) (NO - ir_put rx) (zr_strm r') p fa ff /\ holds RSX M5 outp (zr_output r') /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm r'))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 RL0 sx EL0 Esz U ZC RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ g Rpt0 Rlf0 Rpl R1 M1 Hms0 EQ1 sF F2 F8 F18 cf Hwbs s5 s' r' asked EP EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 EIPg LEN0 MOD0 WCs.
    unfold IMG6P_TOP in Csp.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    pose proof (POSTC ivar_16 (Some (b, g)) s zc f U ZC ltac:(clear - CI0; lia) WCs) as U'. rewrite EIPg in U'. cbn [lvres] in U'.
    rewrite EP in U'. cbn [fst snd] in U'.
    injection EQP as Es' Er'. subst r'. fold cf.
     
     
    exact (inflate_fl_inbh_tail_C s0 cx rx L0 RL0 EL0 Esz RG HCTXw HRf HKf Hpw Csp CS CP0 W1 WZ Rpt0 Rlf0 Rpl R1 Hms0 EQ1 F2 F8 F18 Hwbs s' Es' R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 LEN0 MOD0 U').
  Qed.

  

  Lemma inflate_fl_inbh_tail_E :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    forall (RL0 : L0 = is_length s0 \/ InflateHmBridge.live_mode (is_mode s0) = false /\ 0 <= L0 < 2 ^ 32),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (U : UIc s),
    forall (ZC : zcall_ok zc),
    forall (HXS : LXS s),
    forall (Hblk : is_window_blk s = None),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (Csp : IMG6P_TOP + 224 + 192 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0),
    forall (CS : 0 < p /\ p + 7176 < 2 ^ 63 /\ p mod 16 = 0),
    forall (CI0 : 0 < inp - 4 /\ inp - 4 + (n + 4) < 2 ^ 63 /\ 4 <= n + 4 < 2 ^ 31),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    forall (Rpt0 : 0 <= ir_put rx),
    forall (Rlf0 : 0 <= ir_left rx),
    forall (Rpl : ir_put rx + ir_left rx = NO),
    forall (R1 : bvmap 5 word),
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (Hms0 : msteps RSX (mkst regs (Z_to_bv 64 pc6p_zb) mem s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)),
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (EQP : (iset_length (inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |}).1.1 L0, (inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |}).1.2) = (s5, zret_of_icall cf (retv cvBh f rx))),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (Hms5 : msteps RSX (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom) (mkst R5 (zw ra) M5 s6p_rom)),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    forall (EIPg : inflate_p ivar_16 (Some (b, g)) s zc f = lvres (Some (b, g)) f SLeave {| w_s := s0; w_c := cx; w_r := rx |}),
    forall (LEN0 : is_length (inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |}).1.1 = is_length s0),
    forall (MOD0 : is_mode (inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |}).1.1 = is_mode s0 \/ is_mode (inf_leave_p (Some (b, g)) f {| w_s := s0; w_c := cx; w_r := rx |}).1.1 = MEM),
    InflateHmBridge.brel (s5, (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) ((inflate_p ivar_16 (Some (b, g)) s zc f).1.1, (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ (forall o : Z, 0 <= o < sz -> g o = mbyte mem (w + o)) /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst R5 (Z_to_bv 64 ra) M5 (seg_rom RSX)) /\ 0 <= ir_put rx <= NO /\ frame_mod mem M5 (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, ir_put rx) :: wz (iblocks {| ip_strm := strm; ip_p := p; ip_w := w |} sz)) ++ hregs6 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2) /\ getr R5 10 = Z_to_bv 64 (zr_rc (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ - (4) <= zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2 <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) (n - zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) (outp + ir_put rx) (NO - ir_put rx) (zr_strm (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) p fa ff /\ holds RSX M5 outp (zr_output (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm (inflate_p ivar_16 (Some (b, g)) s zc f).1.2))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 RL0 sx EL0 Esz U ZC HXS Hblk RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ g Rpt0 Rlf0 Rpl R1 M1 Hms0 EQ1 sF F2 F8 F18 cf Hwbs s5 EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 EIPg LEN0 MOD0.
    unfold IMG6P_TOP in Csp.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
    rewrite EIPg. cbn [lvres].
    destruct (inf_leave_p (Some (b, g)) f (mkW s0 cx rx)) as [[s' r'] asked] eqn:EP. cbn [fst snd] in EQP, LEN0, MOD0 |- *.
    assert (WCs : WCL s).    
    { intros W0. pose proof HXS as (Lw & Lwb & _). split; [clear - Lw W0; lia|].
      split; [clear - Lwb W0; lia | exact Hblk]. }
     
    exact (inflate_fl_inbh_tail_F s0 cx rx L0 RL0 EL0 Esz U ZC RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ Rpt0 Rlf0 Rpl R1 Hms0 EQ1 F2 F8 F18 Hwbs s' r' asked EP EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 EIPg LEN0 MOD0 WCs).
  Qed.

  

  Lemma inflate_fl_inbh_tail :
    forall (s0 : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (L0 : Z),
    forall (Hchk : inflateStateCheck s = false),
    forall (EQL : inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, {| w_s := s0; w_c := cx; w_r := rx |})),
    forall (RL0 : L0 = is_length s0 \/ InflateHmBridge.live_mode (is_mode s0) = false /\ 0 <= L0 < 2 ^ 32),
    let sx : inflate_state := iset_length s0 L0 in
    forall (EL0 : whd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1 0 = wpad {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (Esz : sz = 2 ^ is_wbits sx),
    forall (U : UIc s),
    forall (ZC : zcall_ok zc),
    forall (HXS : LXS s),
    forall (Hblk : is_window_blk s = None),
    forall (RG : IRANGES q),
    forall (HCTXw : hctx6 (cvWh R0 sp q inp outp zc f 0 0 fa ff hp) hb hd),
    forall (HRf : hrep6 mem hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (HKf : ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2),
    forall (Hpw : 2 ^ 8 <= sz <= 2 ^ 23),
    forall (Csp : IMG6P_TOP + 224 + 192 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0),
    forall (CS : 0 < p /\ p + 7176 < 2 ^ 63 /\ p mod 16 = 0),
    forall (CI0 : 0 < inp - 4 /\ inp - 4 + (n + 4) < 2 ^ 63 /\ 4 <= n + 4 < 2 ^ 31),
    forall (CP0 : 0 < outp /\ outp + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31),
    forall (W1 : 0 < w),
    forall (WZ : w + sz <= zcl),
    let g : Z -> Z := fun o : Z => mbyte mem (w + o) in
    forall (Rpt0 : 0 <= ir_put rx),
    forall (Rlf0 : 0 <= ir_left rx),
    forall (Rpl : ir_put rx + ir_left rx = NO),
    forall (R1 : bvmap 5 word),
    let M1 : word -> option byte := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w) in
    forall (Hms0 : msteps RSX (mkst regs (Z_to_bv 64 pc6p_zb) mem s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom)),
    forall (EQ1 : forall x : word, ~ p + 88 <= bv_unsigned x < p + 96 -> M1 x = mem x),
    let sF : inflate_state := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g in
    forall (F2 : is_last sF = is_last (sL (sR sx rx) (cR cx rx) rx)),
    forall (F8 : is_wbits sF = is_wbits (sL (sR sx rx) (cR cx rx) rx)),
    forall (F18 : is_window_blk sF = Some b),
    let cf : icall := cL cvBh (sR sx rx) (cR cx rx) rx in
    forall (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx),
    let s5 : inflate_state := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx) in
    forall (EQP : (inf_leave_p (Some (b, g)) f {| w_s := sx; w_c := cx; w_r := rx |}).1 = (s5, zret_of_icall cf (retv cvBh f rx))),
    forall (R5 : bvmap 5 word),
    forall (M5 : word -> option byte),
    forall (Hms5 : msteps RSX (mkst R1 (Z_to_bv 64 pc6p_uwj) M1 s6p_rom) (mkst R5 (zw ra) M5 s6p_rom)),
    forall (A10 : getr R5 10 = zw (retv cvBh f (rpad rx))),
    forall (A2 : getr R5 2 = zw sp),
    forall (Asv : forall rg : reg, In rg [1%bv; 9%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 8%bv; 27%bv; 26%bv] -> getr R5 rg = getr R0 rg),
    forall (A3 : getr R5 3 = getr R0 3),
    forall (A4 : getr R5 4 = getr R0 4),
    forall (Hg5 : forall x : word, M1 x <> None -> M5 x <> None),
    forall (HE5 : forall x : word, ~ sp - INF_FRAME - INF_SCRATCH <= bv_unsigned x < sp -> ~ p <= bv_unsigned x < p + 7176 -> ~ w <= bv_unsigned x < w + sz -> M5 x = M1 x),
    forall (CM5 : CMEM cvBh s5 (cpad cf) M5),
    forall (Hno5 : ic_next_out cf = ir_put rx),
    forall (HCC5 : CCUR cvBh (cpad cf)),
    InflateHmBridge.brel (s5, (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) ((inflate_p ivar_16 (Some (b, g)) s zc f).1.1, (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ (forall o : Z, 0 <= o < sz -> g o = mbyte mem (w + o)) /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst R5 (Z_to_bv 64 ra) M5 (seg_rom RSX)) /\ 0 <= ir_put rx <= NO /\ frame_mod mem M5 (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, ir_put rx) :: wz (iblocks {| ip_strm := strm; ip_p := p; ip_w := w |} sz)) ++ hregs6 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2) /\ getr R5 10 = Z_to_bv 64 (zr_rc (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ getr R5 2 = Z_to_bv 64 sp /\ getr R5 1 = Z_to_bv 64 ra /\ rkeep R0 R5 FL_KEEP /\ (ir_put rx = zlength (zr_output (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ - (4) <= zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2 <= n /\ FL_IREP M5 {| ip_strm := strm; ip_p := p; ip_w := w |} (iset_head s5 hp) /\ izs_cells FL_MSGA M5 strm (inp + zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) (n - zr_consumed (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) (outp + ir_put rx) (NO - ir_put rx) (zr_strm (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) p fa ff /\ holds RSX M5 outp (zr_output (inflate_p ivar_16 (Some (b, g)) s zc f).1.2) /\ cell RSX M5 (strm + 88) 4 (zs_data_type (zr_strm (inflate_p ivar_16 (Some (b, g)) s zc f).1.2))) /\ hrep6 M5 hp hb (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ ZiHdKept.hrel hd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.2 /\ is_length s5 = is_length (w_s (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)).2.1).
  Proof.
    intros s0 cx rx L0 Hchk EQL RL0 sx EL0 Esz U ZC HXS Hblk RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ g Rpt0 Rlf0 Rpl R1 M1 Hms0 EQ1 sF F2 F8 F18 cf Hwbs s5 EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5.
    unfold IMG6P_TOP in Csp.
    pose proof ICall6p.consts as (_ & _ & KFRA & _). rewrite KFRA in HZC. clear KFRA.    
     
    assert (EIPg : inflate_p ivar_16 (Some (b, g)) s zc f = lvres (Some (b, g)) f SLeave (mkW s0 cx rx)).
    { rewrite (inflate_p_W1M ivar_16 (Some (b, g)) s zc f Hchk), EQL. reflexivity. }
    pose proof (lvres_len (Some (b, g)) f SLeave (mkW s0 cx rx) L0) as ELV.
    change (InflateHmBridge.wl (mkW s0 cx rx) L0) with (mkW sx cx rx) in ELV. cbn [lvres] in ELV.
    rewrite ELV in EQP. cbn [fst snd] in EQP.
    pose proof (lvres_length (Some (b, g)) f SLeave (mkW s0 cx rx)) as LEN0. cbn [lvres w_s] in LEN0.
    pose proof (lvres_mode (Some (b, g)) f SLeave (mkW s0 cx rx)) as MOD0. cbn [lvres w_s] in MOD0.
     
    exact (inflate_fl_inbh_tail_E s0 cx rx L0 RL0 EL0 Esz U ZC HXS Hblk RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ Rpt0 Rlf0 Rpl R1 Hms0 EQ1 F2 F8 F18 Hwbs EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5 EIPg LEN0 MOD0).
  Qed.

  Theorem inflate_fl_inbh :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z) (g : Z -> Z) (sh : inflate_state),
      let s' := fst (fst (inflate_p ivar_16 (Some (b, g)) s zc f)) in let r := snd (fst (inflate_p ivar_16 (Some (b, g)) s zc f)) in
      InflateHmBridge.brel (sh, r) (s', r)
      /\ (forall o, 0 <= o < sz -> g o = mbyte mem (w + o))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ 0 <= nout <= NO
      /\ frame_mod mem mem' (((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks (IP strm p w) sz))
                             ++ hregs6 hp hb (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))))    
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ (    
          nout = zlength (zr_output r) /\ - IPAD <= zr_consumed r <= n                               
          /\ FL_IREP mem' (IP strm p w) (iset_head sh hp)
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ cell DPSImg.psegsS mem' (strm + 88) 4 (zs_data_type (zr_strm r)))    
      /\ hrep6 mem' hp hb (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd)))) /\ ZiHdKept.hrel hd (snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd))))
      /\ is_length sh = is_length (w_s (fst (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd))))).    
  Proof.
    pose proof ICall6p.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
     
    destruct HT as (sp0 & s0 & cx & rx & L0 & T). cbv zeta in T.
    destruct T as (Gsp & Hchk & EQL & RL0 & EST & EL0 & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp & HP0 & HCTXw & HFIT & HRf & HKf).
    set (sx := iset_length s0 L0) in *.
     
    assert (Hwbx : 8 <= is_wbits sx <= 23).
    { pose proof HX as HX9. unfold LX in HX9. cbn [w_s w_c w_r] in HX9. destruct HX9 as (_ & (HwX & _) & _). destruct HwX; lia. }
    assert (Hpw : 2 ^ 8 <= sz <= 2 ^ 23) by (rewrite Esz; split; apply Z.pow_le_mono_r; lia).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp.
     
    pose proof BW as BW'. unfold blk_okz, FL_WIN_N, FL_IMG_TOP in BW'. destruct BW' as (W16 & W1 & WZ & WIM & SOW).
    rewrite KFRA in HZC.
     
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp HZC SP47 W1 WZ Hpw; lia). exact E. }
    subst sp0.
     
    pose proof AP as A. unfold iblocks, FL_FRA, FL_ISTATE_N, FL_WIN_N in A. rewrite HW0 in A. cbn [Z.eqb app all_apart apart_from_all] in A.
    destruct A as ((AWF & AWZ & AWO & AWI & AWP & _) & _). unfold ExSmallIface.apart in AWF, AWZ, AWO, AWI, AWP.
    pose proof (mapped_of_store_ok6p mem w sz ltac:(clear - W1; lia) ltac:(clear - Hpw; lia) ltac:(clear - WZ HZC SP47 Hpw; lia) WIM SOW) as MWB0.
    change (forall x : word, w <= bv_unsigned x < w + sz -> mem x <> None) with (mapped mem w sz) in MWB0.
    assert (Hrod : rod6p_clear mem).
    { exact IC. }
     
    set (g := fun o : Z => mbyte mem (w + o)).
    pose proof (cells_mbyte mem w sz ltac:(clear - W1; lia) ltac:(clear - Hpw; lia) ltac:(clear - WZ HZC SP47 Hpw; lia) MWB0) as ZWC.
     
    assert (C' : ictx cvBh).
    { destruct C. cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in *.
      constructor; cbn [cvBh cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq]; try assumption.
      all: unfold offimg, sep, IMG6P_TOP, INF_FRAME, INF_SCRATCH; try exact WIM.
      all: try (clear - W1 WZ HZC SP47 W16 Hpw; lia).
      all: try (clear - AWF; lia). all: try (clear - AWZ; lia). all: try (clear - AWP; lia).
      all: try (intros _; clear - AWI; lia). all: try (intros _; clear - AWO; lia).
      all: match goal with |- ?G => idtac "ICTXB-LEFT" G end. }
     
     
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q21 & Q25 & Q20).
    cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q21, Q25, Q20.
    unfold INF_FRAME in Q2.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold).
    pose proof HX as HXx. unfold LX in HXx. cbn [w_s w_c w_r cvWh cv_NI rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HXx. destruct HXx as (Xwrap & Xwbits & Xlive & Xflags & Xin & Xret & Xmsg & Xhd).
    pose proof (srng_win sx SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
     
    destruct (zb_store regs mem p w P10 ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(clear - W1 WZ HZC SP47 Hpw; lia) ltac:(clear - CS; lia) ltac:(clear - CS; lia) Ms)
      as (R1 & Hms0 & Hfr0).
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 w)) in *.
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    set (sF := uw_fresh (sL (sR sx rx) (cR cx rx) rx) b g).
    pose proof (uw_fresh_fields (sL (sR sx rx) (cR cx rx) rx) b g) as F. cbv zeta in F. fold sF in F.
    destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20).
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws).
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    pose proof (cR_fields cx rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    pose proof (cL_fields cvBh (sR sx rx) (cR cx rx) rx) as (J1 & J2 & J3 & J4 & J5 & J6 & J7).
    assert (Hwbs : is_wbits (sL (sR sx rx) (cR cx rx) rx) = is_wbits sx) by (rewrite Gwb, Y6; reflexivity).
     
    unfold LMEMC in HMC. cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r] in HMC.
    change (ir_put (rpad rx)) with (ir_put rx) in HMC.
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc). unfold INF_FRAME in Lfr, Loutc.
    unfold INF_FRAME, INF_SCRATCH in Mf.
    assert (HM1 : LMEM cvBh (mkW sF (cL cvBh (sR sx (rpad rx)) (cR (cpad cx) (rpad rx)) (rpad rx)) (rpad rx)) M1).
    { apply LMEM_ofC; cbn [cvBh cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq].
      - unfold LMEMC. cbn [cvBh cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r].
        change (ir_put (rpad rx)) with (ir_put rx).
        split.
        { subst sF. rewrite iset_head_uw_fresh.
          unfold is6_scalars. rewrite is6p_vals_uw_fresh. subst M1.
          exact (is6_upd_window mem p (ISP strm 0) _ w Lsc ltac:(clear - CS; lia) ltac:(unfold is6_SIZE; clear - CS; lia)). }
        split; [rewrite F14; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Llens); cbn; clear - CS; lia|].
        split; [rewrite F15; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Lwork); cbn; clear - CS; lia|].
        split; [rewrite F16; subst M1; apply (cells_write_other _ _ _ _ _ _ _ _ _ Lcodes); cbn; clear - CS; lia|].
        split.
        { intros _ i Hi. rewrite F17, Hwbs, (shl32_1_pow (is_wbits sx)) by lia.
          unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8, g. replace (0 + i) with i by (clear; lia). subst M1.
          apply (cells_write_other _ _ _ _ _ _ _ _ _ ZWC); [cbn; clear; lia | clear - W1 WZ HZC SP47 Hpw; lia | clear - W1 WZ HZC SP47 Hpw; lia | clear - CS; lia | cbn; clear - CS; lia | | exact Hi].
          cbn. clear - AWP. lia. }
        split.
        { subst M1. pose proof (ic_d_SI _ C) as D. cbn [cvWh cv_S cv_I0 cv_NI] in D. unfold sep in D.
          apply (cells_write_other _ _ _ _ _ _ _ _ _ Lin); cbn; clear - CS CI0 D; lia. }
        split.
        { subst M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
          apply (cells_write_other _ _ _ _ _ _ _ _ _ Lout); cbn; pose proof (ic_d_SP _ C) as D; cbn [cvWh cv_S cv_P0 cv_NO] in D; unfold sep in D; clear - CS CP0 D Rpt0 Rpl Rlf0 E0; lia. }
        split; [subst M1; pose proof (ic_d_ZS _ C) as D; cbn [cvWh cv_ZP cv_S] in D; unfold sep in D;
                apply (izs6p_other _ C' mem _ (p + 88) (Z_to_le_bytes 8 w)); [exact Lzs | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia]|].
        split.
        { apply (iframe6p_local _ mem M1); cbn [cvBh cvWh cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
          intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia).
          pose proof (ic_d_fS _ C) as D. cbn [cvWh cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D. clear - Hz D. lia. }
        subst M1. unfold INF_FRAME. pose proof (ic_d_fS _ C) as D. cbn [cvWh cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D.
        apply cell_write_other; [eassumption | clear - Csp; lia | cbn; clear - Csp; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia].
      - subst M1. pose proof (ic_o_S _ C) as D. cbn [cvWh cv_S] in D. unfold offimg, IMG6P_TOP in D.
        apply rod6p_store; [exact Hrod | clear - CS; lia | cbn; clear - CS; lia | cbn; unfold ROD6P_LO, ROD6P_HI; clear - D; lia].
      - unfold INF_FRAME, INF_SCRATCH. intros x Hx. subst M1. apply wbytes_grows. exact (Mf x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Mz x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Ms x Hx).
      - intros x Hx. subst M1. apply wbytes_grows. exact (Mp x Hx).
      - intros _ x Hx. subst M1. apply wbytes_grows. exact (MWB0 x Hx). }
     
     
    assert (HF1 : UWF cvBh M1 (cv_S cvBh) (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx)).
    { unfold UWF. cbn [cvBh cvWh cv_sp]. unfold UWC, INF_FRAME in HUW. unfold INF_FRAME. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6).
      pose proof (ic_d_fS _ C) as D. cbn [cvWh cv_sp cv_S] in D. unfold sep, INF_FRAME, INF_SCRATCH in D.
      subst M1. repeat match goal with |- _ /\ _ => split end;
        (apply cell_write_other; [eassumption | clear - Csp; lia | cbn; clear - Csp; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - D; lia]). }
     
    pose proof (leave_granted cvBh sx cx rx b g LN EWB ltac:(exact Hwbx) Hws0
                  ltac:(clear - Wwn; lia) ltac:(clear - Wwh; lia) ltac:(cbn [cvBh cvWh cv_NI]; clear - Xin; lia)
                  ltac:(clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia)) as EQP.
    fold sF in EQP. cbn [cvBh cvWh cv_flush] in EQP.
     
    assert (HXB : LX cvBh (mkW sx (cpad cx) (rpad rx))).
    { pose proof HX as HX0. unfold LX in HX0 |- *. cbn [w_s w_c w_r cvBh cvWh cv_NI cv_WN] in HX0 |- *.
      destruct HX0 as (A1 & (A2 & _) & A3). split; [exact A1|]. split; [| exact A3].
      split; [exact A2|]. right. split; [lia | exact Esz]. }
     
    destruct (inflate_resume6p cvBh C' MEMCPY6
                sx (cpad cx) (rpad rx) sF R1 M1 (outp + ir_put rx) (ir_out rx - ir_left rx)
                ltac:(cbn [cvBh cvWh cv_WN]; unfold uw_ws; exact Esz) SR RIv CIv HXB Hws0
                ltac:(intros fd Hfd; cbn [In] in Hfd;
                      destruct Hfd as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]; first [assumption | apply uw_fresh_back])
                ltac:(cbn [cvBh cvWh cv_WN]; rewrite Esz, F17, Hwbs, <- (shl32_1_pow (is_wbits sx)) by lia; apply arr_len_fresh) HM1 eq_refl eq_refl
                ltac:(split; [| split; [cbn [cvBh cvWh cv_WB]; rewrite (Hfr0 10%bv); exact P10 | exact HF1]];
                      unfold uw_regs; cbn [cvBh cvWh cv_S cv_sp cv_P0]; unfold INF_FRAME; rewrite !Hfr0;
                      split; [rewrite (EQW 8%bv ltac:(inl)); exact Q8|]; split; [rewrite (EQW 9%bv ltac:(inl)); exact Q9|];
                      split; [rewrite (EQW 19%bv ltac:(inl)); exact Q19 | rewrite P2, KZWD; apply f_equal; clear; lia])
                ltac:(rewrite (Hfr0 21%bv), (EQW 21%bv ltac:(inl)); exact Q21)
                ltac:(rewrite (Hfr0 25%bv), (EQW 25%bv ltac:(inl)); exact Q25)
                ltac:(rewrite (Hfr0 3%bv), (EQW 3%bv ltac:(inl)); cbn [cvBh cvWh cv_R0]; exact W3)
                ltac:(rewrite (Hfr0 4%bv), (EQW 4%bv ltac:(inl)); cbn [cvBh cvWh cv_R0]; exact W4))
      as (R5 & M5 & Hms5 & A10 & A2 & Asv & A3 & A4 & Hg5 & HE5 & CM5 & HXS5 & Hmsg5 & Hno5 & HCC5).
    cbv zeta in CM5, HXS5.
     
    assert (Ecf : cL cvBh (sR sx (rpad rx)) (cR (cpad cx) (rpad rx)) (rpad rx) = cpad (cL cvBh (sR sx rx) (cR cx rx) rx))
      by (rewrite cR_pad; apply cL_pad).
    rewrite Ecf in CM5, Hno5, HCC5, Hmsg5.
    change (uwc sF (ic_outbuf (cpad cx)) (ir_put (rpad rx)) (ir_out (rpad rx) - ir_left (rpad rx)))
      with (uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in CM5, HXS5.
    cbn [cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in Hno5, Hmsg5.
    cbn [cvBh cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Hms5, A10, A2, Asv, A3, A4, HE5, Hno5, Hmsg5.
    rewrite G1 in Hms5.
    set (cf := cL cvBh (sR sx rx) (cR cx rx) rx) in *.
    set (s5 := uwc sF (ic_outbuf cx) (ir_put rx) (ir_out rx - ir_left rx)) in *.
     
    exists R5, M5, (ir_put rx), g, s5.
    cbv zeta.
     
    exact (inflate_fl_inbh_tail s0 cx rx L0 Hchk EQL RL0 EL0 Esz U ZC HXS Hblk RG HCTXw HRf HKf Hpw Csp CS CI0 CP0 W1 WZ Rpt0 Rlf0 Rpl R1 Hms0 EQ1 F2 F8 F18 Hwbs EQP R5 M5 Hms5 A10 A2 Asv A3 A4 Hg5 HE5 CM5 Hno5 HCC5).
  Qed.
End INBH.
End FXG.
