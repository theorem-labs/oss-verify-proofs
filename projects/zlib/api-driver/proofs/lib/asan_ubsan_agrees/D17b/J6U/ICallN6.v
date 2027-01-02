(*           (Part D, unit E,           ): inflate's DENIED-grant path on the dsl image. updatewindow's
   ZALLOC(strm, 1 << wbits, 1) returned NULL (dsl.c's fa_zalloc_hook denies a grant on its fault schedule; efl's
   calloc never failed, so example_flush had no walk of this): updatewindow stores the NULL window and returns 1, and
   inflate sets mode = MEM and returns Z_MEM_ERROR.
   In this build the leave's totals / check / data_type are stored BEFORE the updatewindow call (as in the dsl model,
   InflateHead.inf_leave_h; efl's HarnessFacts.inf_leave_p follows zlib's source order and skips them on this path), so
   the post is stated over the walk's leave state sL / cL, not over inflate_p: state = iset_mode (sL ..) MEM, result =
   zret_of_icall (cL ..) Z_MEM_ERROR, which is inf_leave_h's None branch.
   Pieces: uw_null6 (updatewindow + 0x70 -> its return into inflate), lv_R1 (inflate's MEM branch -> its epilogue),
   Infl6A.epi_run; inflate_fl_denied composes them from ICall6.TWF (the state inflate_fl_W hands over at the call). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Callee6i. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import UpdWin6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Infl6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Infl6C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IRep6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import ITok6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlGen6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlInf6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadObliv.   (*        PAD_OBLIV *)
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Denied.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation spi := (cv_sp v - INF_FRAME).

  (** updatewindow + 0x70 (the store of ZALLOC's result into state->window) with a0 = NULL: the store, the taken
      `beqz a0`, `mv a0, s2` (s2 = 1), the epilogue (ra, s0 .. s5 from the 64-byte frame at spi - 64), `ret`. *)
  Lemma uw_null6 : forall (R : bvmap 5 word) (M : word -> option byte) (f8 f9 f18 f19 f20 f21 : Z),
    (*                    this lemma walks UPDATEWINDOW, whose registers 1.4 did not move (my carry had renamed them
       with inflate's map): s3 = state, s2 = 1, and the epilogue restores s0 .. s5 *)
    getr R 10 = zw 0 -> getr R 19 = zw (cv_S v) -> getr R 18 = zw 1 -> getr R 2 = zw (spi - 64) ->
    UWF v M f8 f9 f18 f19 f20 f21 -> mapped M (cv_S v) 7176 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_zb) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 pc6_uw_ret) (wbytes M (zw (cv_S v + 88)) (Z_to_le_bytes 8 0)) s6u_rom)
      /\ getr R1 10 = zw 1 /\ getr R1 2 = zw spi
      /\ getr R1 8 = zw f8 /\ getr R1 9 = zw f9 /\ getr R1 18 = zw f18 /\ getr R1 19 = zw f19
      /\ getr R1 20 = zw f20 /\ getr R1 21 = zw f21
      /\ (forall rg, reg_in rg [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M f8 f9 f18 f19 f20 f21 G10 G19 G18 G2 HU MS.
    open_ictx C. unfold mapped in MS. unfold UWF, INF_FRAME in *. unfold INF_FRAME in G2.
    destruct HU as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    replace (cv_sp v - 256 - 8) with (cv_sp v - 256 - 64 + 56) in Q1 by lia.
    replace (cv_sp v - 256 - 16) with (cv_sp v - 256 - 64 + 48) in Q2 by lia.
    replace (cv_sp v - 256 - 24) with (cv_sp v - 256 - 64 + 40) in Q3 by lia.
    replace (cv_sp v - 256 - 32) with (cv_sp v - 256 - 64 + 32) in Q4 by lia.
    replace (cv_sp v - 256 - 40) with (cv_sp v - 256 - 64 + 24) in Q5 by lia.
    replace (cv_sp v - 256 - 48) with (cv_sp v - 256 - 64 + 16) in Q6 by lia.
    replace (cv_sp v - 256 - 56) with (cv_sp v - 256 - 64 + 8) in Q7 by lia.
    symex s6u_segs (CFG [] [] [ELit pc6_uw_ret] [pc6_uw_ret] []) 16%nat [true]
      [RVal (ELit pc6_uw_ret); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0); (18, ELit 1)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
      NoRegions [cv_sp v - 256 - 64; cv_S v; f8 mod 2 ^ 64; f9 mod 2 ^ 64; f18 mod 2 ^ 64; f19 mod 2 ^ 64;
                 f20 mod 2 ^ 64; f21 mod 2 ^ 64] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6_zb) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN1" G end.
    exists R1.
    split; [by_run Hms1|].
    symex_reg HR1 (10%bv : reg) as E10. symex_reg HR1 (2%bv : reg) as E2.
    symex_reg HR1 (8%bv : reg) as E8. symex_reg HR1 (9%bv : reg) as E9. symex_reg HR1 (18%bv : reg) as E18.
    symex_reg HR1 (19%bv : reg) as E19. symex_reg HR1 (20%bv : reg) as E20. symex_reg HR1 (21%bv : reg) as E21.
    split; [exact E10|]. split; [rewrite E2; f_equal; lia|].
    split; [rewrite E8; apply zw_neg_mod|]. split; [rewrite E9; apply zw_neg_mod|].
    split; [rewrite E18; apply zw_neg_mod|]. split; [rewrite E19; apply zw_neg_mod|].
    split; [rewrite E20; apply zw_neg_mod|]. split; [rewrite E21; apply zw_neg_mod|].
    fr_weak Hfr1.
  Qed.

  (** inflate + 0x2744 (updatewindow's return) with a0 = 1: `beqz a0` falls through, mode = 16209 + 1 = MEM into
      state->mode (s11 = the state), a0 = Z_MEM_ERROR, jump to the epilogue (pc6_ret). *)
  Lemma lv_R1 : forall (R : bvmap 5 word) (M : word -> option byte),
    iframe6 v M -> getr R 2 = zw (cv_sp v - 256) -> getr R 10 = zw 1 -> getr R 8 = zw (cv_S v) ->
    mapped M (cv_S v) 7176 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 pc6_ret) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16210)) s6u_rom)
      /\ getr R1 10 = zw (-4) /\ getr R1 2 = zw (cv_sp v - 256)
      /\ (forall rg : reg, reg_in rg [10; 11; 12]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M HF G2 G10 G27 MS.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr. unfold mapped in MS.
    symex s6u_segs (CFG [] [] [] [pc6_ret] []) 10%nat [false] [RVal (ELit 16209); RVal (EVar 34%nat)]
      [(2, EVar 32%nat); (10, ELit 1); (8, EVar 33%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 7)] NoRegions
      [cv_sp v - 256; cv_S v; cv_flush v] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN2" G end.
    exists R1. split; [by_run Hms1|].
    symex_reg HR1 (10%bv : reg) as Q10. symex_reg HR1 (2%bv : reg) as Q2.
    split; [exact Q10|]. split; [exact Q2|].
    fr_weak Hfr1.
  Qed.
End Denied.
End FXG.

Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** The whole denied call, from updatewindow + 0x70 (FL_A_ZB, where inflate_fl_W's TWF hands over with the hook's
    a0 = NULL) to inflate's return. *)
Section DEN.
  Variables (R0 RW regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp fa ff sz : Z).   (* E9z (      ): sz = the asked window size (TWF) *)
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q).
  Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

  Hypothesis HT : TWF R0 RW q inp outp s zc f fa ff sz mem.
  Hypothesis RK : rkeep RW regs FL_KEEP.
  Hypothesis G2 : getr R0 2 = zw sp.
  Hypothesis G1 : getr R0 1 = zw ra.
  Hypothesis P10 : getr regs 10 = zw 0.
  Hypothesis P2 : getr regs 2 = zw (sp - FL_ZWD).
  Hypothesis SP0 : 0 <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.

  (** The walk context at the call (cvW with no window, as in TWF). *)
  Definition cvD : icv := cvW R0 sp q inp outp zc f 0 0 fa ff.

  Theorem inflate_fl_denied :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (sx : inflate_state) (cx : icall) (rx : iregs),
      let s' := iset_mode (sL (sR sx rx) (cR cx rx) rx) MEM in
      let r := zret_of_icall (cL cvD (sR sx rx) (cR cx rx) rx) Z_MEM_ERROR in
      inf_loop ivar_16 f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx)
      /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ frame_mod mem mem' (wz (iblocks q (2 ^ is_wbits s)))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ 0 <= ir_put rx <= NO /\ zlength (zr_output r) = ir_put rx /\ - IPAD <= zr_consumed r <= n                               
      /\ FL_IREP mem' q s'
      /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + ir_put rx) (NO - ir_put rx)
                   (zr_strm r) p fa ff
      /\ holds RSX mem' outp (zr_output r)
      /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r)).   (*        (data_type, 10-30) *)
  Proof.
    pose proof ICall6.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct HT as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.   (*        PAD_OBLIV: TWF's pad pd *)
    destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp.
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp SP0 SP47; lia). exact E. }
    subst sp0. fold cvD in C, HX, WR, HMC.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q23 & Q27).   (*                    1.4's WSTR names x23 and x27 *)
    cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q23, Q27.
    pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold).
    (* E9p (      ): the leave's icall on the padded record is the model's, padded; its state is the model's *)
    assert (Ecf : cL cvD (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx) = InflatePadObliv.cpad pd (cpad (cL cvD (sR sx rx) (cR cx rx) rx)))
      by (rewrite cR_padq; apply cL_padq).
    pose proof (CCUR_cLR cvD sx (InflatePadObliv.cpad pd (cpad cx)) (rpad rx) CIv RIv) as HCC. rewrite Ecf in HCC.
    unfold CCUR in HCC. cbn [cvD cvW cv_NI cv_NO InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in HCC.
    rewrite Ecf in HMC.
    change (sL (sR sx (rpad rx)) (cR (InflatePadObliv.cpad pd (cpad cx)) (rpad rx)) (rpad rx)) with (sL (sR sx rx) (cR cx rx) rx) in HMC.
    destruct HCC as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    set (cf := cL cvD (sR sx rx) (cR cx rx) rx) in *.
    set (sf := sL (sR sx rx) (cR cx rx) rx) in *.
    pose proof (cL_fields cvD (sR sx rx) (cR cx rx) rx) as (J1 & J2 & J3 & J4 & J5 & J6 & J7). fold cf in J1, J2, J3, J4, J5, J6, J7.
    pose proof (cR_fields cx rx) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    pose proof (sL_fields (sR sx rx) (cR cx rx) rx) as (Gb & Gl & Gm & Gw & Gwb & Gf & Ghd & Gwin & Gblk & Gws). fold sf in Gblk.
    pose proof (sR_fields sx rx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
    assert (Hno : ic_next_out cf = ir_put rx) by (rewrite J1, K3; reflexivity).
    (* the memory facts at the call *)
    unfold LMEMC in HMC. cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r] in HMC.
    rewrite (iset_head_id0 sf) in HMC by (unfold sf; rewrite sL_head; exact (InflA_Head3.sr_head sx SR)).
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc & Lleftc).
    unfold INF_FRAME, INF_SCRATCH in Mf.
    pose proof (ic_d_fS _ C) as DfS. cbn [cvD cvW cv_sp cv_S] in DfS. unfold sep, INF_FRAME, INF_SCRATCH in DfS.
    pose proof (ic_d_ZS _ C) as DZS. cbn [cvD cvW cv_ZP cv_S] in DZS. unfold sep in DZS.
    pose proof (ic_d_SP _ C) as DSP. cbn [cvD cvW cv_S cv_P0 cv_NO] in DSP. unfold sep in DSP.
    (* 1. updatewindow's NULL path *)
    (* zlib 1.4 (                 ): the saved s0..s5 are S, pend, ZP, bits, out - left, s5 (J6U/ITok6 UWC); updatewindow's
       epilogue gives S back in x8, which is what the MEM branch needs *)
    assert (HU : UWF cvD mem (cv_S cvD) (outp + ir_put rx) strm (ir_bits rx) (ir_out rx - ir_left rx) (bv_unsigned (getr RW 21))).
    { unfold UWF. cbn [cvD cvW cv_sp]. unfold UWC in HUW. exact HUW. }
    destruct (uw_null6 cvD C regs mem _ _ _ _ _ _ P10
                ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(rewrite (EQW 18%bv ltac:(inl)); exact Q18)
                ltac:(rewrite P2, KZWD; cbn [cvD cvW cv_sp]; unfold INF_FRAME; f_equal; clear; lia) HU Ms)
      as (R1 & Hms1 & A10 & A2 & A8 & _ & _ & _ & _ & _ & Afr).
    cbn [cvD cvW cv_sp cv_S] in Hms1, A2. unfold INF_FRAME in A2.
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 0)) in *.
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 2. inflate's MEM branch *)
    assert (HF1 : iframe6 cvD M1).
    { apply (iframe6_local _ mem M1); cbn [cvD cvW cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    assert (MS1 : mapped M1 p 7176) by (intros x Hx; subst M1; apply wbytes_grows; exact (Ms x Hx)).
    destruct (lv_R1 cvD C R1 M1 HF1 ltac:(cbn [cvD cvW cv_sp]; exact A2) A10
                A8 MS1)
      as (R2 & Hms2 & B10 & B2 & Bfr).
    cbn [cvD cvW cv_S] in Hms2.
    set (M2 := wbytes M1 (zw (p + 8)) (Z_to_le_bytes 4 16210)) in *.
    assert (EQ2 : forall x : word, ~ (p + 8 <= bv_unsigned x < p + 12) -> M2 x = M1 x).
    { intros x Hx. subst M2. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 3. the epilogue *)
    assert (HF2 : iframe6 cvD M2).
    { apply (iframe6_local _ M1 M2); cbn [cvD cvW cv_sp cv_R0]; [exact HF1 | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ2. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    destruct (epi_run cvD C R2 M2 (-4) HF2 ltac:(rewrite B2; cbn [cvD cvW cv_sp]; reflexivity) B10)
      as (R3 & Hms3 & E10 & E2 & Esv & E3 & E4).
    cbn [cvD cvW cv_sp cv_R0] in Hms3, E2, Esv. rewrite G1 in Hms3.
    exists R3, M2, sx, cx, rx. cbv zeta. fold cf sf.
    split; [exact EQL|]. split; [exact LN|]. split; [exact EWB|].
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split.
    { (* only the two state scalars were written *)
      split.
      - intros a Hout. pose proof (u64_range a) as Ha.
        unfold iblocks, FL_ISTATE_N in Hout. rewrite HW0 in Hout. cbn [Z.eqb outside wz map fst snd app] in Hout.
        unfold in_rng in Hout. change (Z_to_bv 64) with zw in Hout.
        destruct Hout as (H1 & _). rewrite u_zw_small in H1 by (clear - CS; lia).
        rewrite EQ2 by (clear - H1; lia). apply EQ1. clear - H1. lia.
      - intros x Hx. subst M2 M1. apply wbytes_grows, wbytes_grows. exact Hx. }
    cbn [zret_of_icall zr_rc zr_consumed zr_output zr_strm].
    split; [exact E10|]. split; [exact E2|].
    split; [rewrite (Esv 1%bv (in_eq _ _)); exact G1|].
    split.
    { intros rg Hrg. unfold FL_KEEP in Hrg. cbn [In] in Hrg.
      destruct Hrg as [<-|[<-|Hrg]].
      - rewrite E3, (Bfr 3%bv eq_refl), (Afr 3%bv eq_refl), (EQW 3%bv ltac:(inl)). exact W3.
      - rewrite E4, (Bfr 4%bv eq_refl), (Afr 4%bv eq_refl), (EQW 4%bv ltac:(inl)). exact W4.
      - apply Esv. cbn [In]. clear - Hrg. tauto. }
    assert (Hput : 0 <= ir_put rx <= NO) by (clear - Rpt0 Rlf0 Rpl; lia).
    split; [exact Hput|].
    split; [rewrite Hno, arr_slice_length; clear - Hput; lia|].
    split; [clear - V1 V2 V3; lia|].
    split.
    { (* FL_IREP: the leave state with mode = MEM, window NULL *)
      unfold FL_IREP, ISREP6, IRANGES. rewrite HW0. unfold FL_ISTATE_N, FL_WIN_N.
      split; [| split].
      - split.
        { subst M2 M1. apply (is6_upd_mode _ p (ISP strm 0) sf 16210); [| clear - CS; lia | unfold is6_SIZE; clear - CS; lia].
          exact (is6_upd_window mem p (ISP strm 0) sf 0 Lsc ltac:(clear - CS; lia) ltac:(unfold is6_SIZE; clear - CS; lia)). }
        cbn [is_lens is_work is_codes is_window is_window_blk iset_mode].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Llens | ..] | ..]; cbn; clear - CS; lia|].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Lwork | ..] | ..]; cbn; clear - CS; lia|].
        split; [subst M2 M1; apply cells_write_other; [apply cells_write_other; [exact Lcodes | ..] | ..]; cbn; clear - CS; lia|].
        split; [intros X; exfalso; apply X; reflexivity|].
        split; [split; [intros _; rewrite Gblk, Y15; exact EWB | intros _; reflexivity]|].
        intros X; exfalso; apply X; reflexivity.
      - cbn [is_mode iset_mode]. unfold HEAD, MEM, SYNC. clear; lia.
      - unfold IRANGES, FL_ISTATE_N, FL_WIN_N in RG. rewrite HW0 in RG. exact RG. }
    split.
    { (* the stream: untouched since the call (the leave stored it before updatewindow) *)
      unfold izs6 in Lzs. cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs.
      destruct Lzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      replace (inp - IPAD + (ic_next_in cf + IPAD)) with (inp + ic_next_in cf) in Z0 by (clear; lia).
      unfold izs_cells, cell8, cell4, FL_MSGA. cbn [zstrm_of_icall zs_total_in zs_total_out zs_adler zs_msg].
      rewrite Z.add_0_r in Z0. rewrite Hno in Z24.
      replace (n - ic_next_in cf) with (ic_avail_in cf) by (clear - V3; lia).
      replace (NO - ir_put rx) with (ic_avail_out cf) by (rewrite <- Hno; clear - V6; lia).
      subst M2 M1.
      repeat match goal with |- _ /\ _ => split end;
        (apply cell_write_other; [apply cell_write_other; [eassumption | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]). }
    split; [| unfold izs6 in Lzs; cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs;
              destruct Lzs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); subst M2 M1;
              apply cell_write_other; [apply cell_write_other; [exact Zdt | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]].   (*        (data_type, 10-30) *)
    (* the output written so far *)
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl. rewrite Hno in Hl |- *.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    assert (Lout2 : cells s6u_segs M2 outp 1 1 (ir_put rx) (arr_get (ic_outbuf cf))).
    { subst M2 M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
      apply cells_write_other; [apply cells_write_other; [exact Lout | ..] | ..].
      all: cbn; clear - CS CP0 DSP E0 Hput; lia. }
    eapply cells_extf; [exact Lout2|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.
End DEN.
End FXG.
