(*         P2-B: J6U/ICallN6 on the plain image (                    ). *)
(* sizeof_args: 7160 -> 7176 (zl14-85kb) *)
(*         P2-B: J6U/ICallN6.v ported to the plain image by renames (                ). *)
(*           (Part D, unit E, 2026-10-27): inflate's DENIED-grant path on the dsl image. updatewindow's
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Infl6Cp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import IRep6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import ITok6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import FlGen6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import FlInf6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import ICall6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflatePadObliv.   (*        PAD_OBLIV *)
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := DPImg.psegs.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Section Denied.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation spi := (cv_sp v - INF_FRAME).

  (** updatewindow + 0x50 (the store of ZALLOC's result into state->window) with a0 = NULL: the store, the taken
      `beqz a0` to + 0xfc, `mv a0, s2` (s2 = 1), the epilogue (ra, s0 .. s4 from the 48-byte frame at spi - 48), `ret`. *)
  Lemma uw_null6p : forall (R : bvmap 5 word) (M : word -> option byte) (f8 f9 f18 f19 f20 : Z),
    getr R 10 = zw 0 -> getr R 19 = zw (cv_S v) -> getr R 18 = zw 1 -> getr R 2 = zw (spi - 48) ->
    UWF v M f8 f9 f18 f19 f20 -> mapped M (cv_S v) 7176 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_zb) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 pc6p_uw_ret) (wbytes M (zw (cv_S v + 88)) (Z_to_le_bytes 8 0)) s6p_rom)
      /\ getr R1 10 = zw 1 /\ getr R1 2 = zw spi
      /\ getr R1 8 = zw f8 /\ getr R1 9 = zw f9 /\ getr R1 18 = zw f18 /\ getr R1 19 = zw f19 /\ getr R1 20 = zw f20
      /\ (forall rg, reg_in rg [1; 2; 8; 9; 10; 18; 19; 20]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M f8 f9 f18 f19 f20 G10 G19 G18 G2 HU MS.
    open_ictx C. unfold mapped in MS. unfold UWF, INF_FRAME in *. unfold INF_FRAME in G2.
    destruct HU as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    replace (cv_sp v - 224 - 8) with (cv_sp v - 224 - 48 + 40) in Q1 by lia.
    replace (cv_sp v - 224 - 16) with (cv_sp v - 224 - 48 + 32) in Q2 by lia.
    replace (cv_sp v - 224 - 24) with (cv_sp v - 224 - 48 + 24) in Q3 by lia.
    replace (cv_sp v - 224 - 32) with (cv_sp v - 224 - 48 + 16) in Q4 by lia.
    replace (cv_sp v - 224 - 40) with (cv_sp v - 224 - 48 + 8) in Q5 by lia.
    symex DPImg.psegs (CFG [] [] [ELit pc6p_uw_ret] [pc6p_uw_ret] []) 16%nat [true]
      [RVal (ELit pc6p_uw_ret); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(2, EVar 32%nat); (19, EVar 33%nat); (10, ELit 0); (18, ELit 1)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64)]
      NoRegions [cv_sp v - 224 - 48; cv_S v; f8 mod 2 ^ 64; f9 mod 2 ^ 64; f18 mod 2 ^ 64; f19 mod 2 ^ 64; f20 mod 2 ^ 64] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_zb) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN1" G end.
    exists R1.
    split; [by_run Hms1|].
    symex_reg HR1 (10%bv : reg) as E10. symex_reg HR1 (2%bv : reg) as E2.
    symex_reg HR1 (8%bv : reg) as E8. symex_reg HR1 (9%bv : reg) as E9. symex_reg HR1 (18%bv : reg) as E18.
    symex_reg HR1 (19%bv : reg) as E19. symex_reg HR1 (20%bv : reg) as E20.
    split; [exact E10|]. split; [rewrite E2; f_equal; lia|].
    split; [rewrite E8; apply zw_neg_mod|]. split; [rewrite E9; apply zw_neg_mod|].
    split; [rewrite E18; apply zw_neg_mod|]. split; [rewrite E19; apply zw_neg_mod|].
    split; [rewrite E20; apply zw_neg_mod|].
    fr_weak Hfr1.
  Qed.

  (** inflate + 0x1c8c (updatewindow's return) with a0 = 1: `mv ra, s2`, the flush reload, `beqz a0` falls through,
      mode = 16209 + 1 = MEM into state->mode (s9 = the state), s4 = Z_MEM_ERROR, `j` to the epilogue (pc6p_ret). *)
  Lemma lv_R1p : forall (R : bvmap 5 word) (M : word -> option byte),
    (* s1 (zlib 1.4): inflate()'s registers, rotated: the state pointer is s0 (x8), the return code s5 (x21) *)
    iframe6p v M -> getr R 2 = zw (cv_sp v - 224) -> getr R 10 = zw 1 -> getr R 8 = zw (cv_S v) ->
    mapped M (cv_S v) 7176 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 pc6p_ret) (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16210)) s6p_rom)
      /\ getr R1 21 = zw (-4) /\ getr R1 2 = zw (cv_sp v - 224)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 21]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M HF G2 G10 G25 MS.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr. unfold mapped in MS.
    symex DPImg.psegs (CFG [] [] [] [pc6p_ret] []) 10%nat [false] [RVal (EVar 34%nat); RVal (ELit 16209)]
      [(2, EVar 32%nat); (10, ELit 1); (8, EVar 33%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 7)] NoRegions
      [cv_sp v - 224; cv_S v; cv_flush v] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6p_uw_ret) M s6p_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTN2" G end.
    exists R1. split; [by_run Hms1|].
    symex_reg HR1 (21%bv : reg) as Q20. symex_reg HR1 (2%bv : reg) as Q2.
    split; [exact Q20|]. split; [exact Q2|].
    fr_weak Hfr1.
  Qed.
End Denied.
End FXG.

Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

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
  Hypothesis RAr : 0 <= ra < 2 ^ 64.   (*         2026-11-02 (gzio P5): the exit is ra & -2, for any ra *)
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
      inf_loop ivar_ref f (W1M s (icall_of_zcall zc)) = (SLeave, mkW sx cx rx)
      /\ leave_need f (sR sx rx) (cR cx rx) rx = true /\ is_window_blk sx = None
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 (Z.land ra (-2))) mem' (seg_rom RSX))
      /\ frame_mod mem mem' (wz (iblocks q (2 ^ is_wbits s)))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ 0 <= ir_put rx <= NO /\ zlength (zr_output r) = ir_put rx /\ - IPAD <= zr_consumed r <= n
      /\ FL_IREP mem' q s'
      /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + ir_put rx) (NO - ir_put rx)
                   (zr_strm r) p fa ff
      /\ holds RSX mem' outp (zr_output r)
      /\ cell DPImg.psegs mem' (strm + 88) 4 (zs_data_type (zr_strm r)).   (*        (data_type, 10-30) *)
  Proof.
    pose proof ICall6p.consts as (KA & KF & KFRA & KTOP & KRO & KIS & KWN & KIFR & KZWD).
    destruct HT as (sp0 & sx & cx & rx & pd & T). cbv zeta in T.   (*        PAD_OBLIV: TWF's pad pd *)
    destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp).
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    cbn [cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CS, CZP, CI0, CP0.
    unfold IMG6P_TOP, INF_FRAME, INF_SCRATCH in Csp.
    assert (Esp : sp0 = sp).
    { pose proof (f_equal bv_unsigned (eq_trans (eq_sym Gsp) G2)) as E. rewrite !u_zw_small in E by (clear - Csp SP0 SP47; lia). exact E. }
    subst sp0. fold cvD in C, HX, WR, HMC.
    assert (EQW : forall r : reg, In r FL_KEEP -> getr regs r = getr RW r) by (intros r Hr; exact (RK r Hr)).
    destruct WR as (Q13 & Q10 & Q11 & Q12 & Q2 & Q8 & Q9 & Q18 & Q19 & Q20 & Q24 & Q25).
    cbn [cvD cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Q13, Q10, Q11, Q12, Q2, Q8, Q9, Q18, Q19, Q20, Q24, Q25.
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
    rewrite (iset_head_id0 sf) in HMC by (unfold sf; rewrite sL_head; exact (sr_head6p sx SR)).
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & _ & Lin & Lout & Lzs & Lfr & Loutc).
    unfold INF_FRAME, INF_SCRATCH in Mf.
    pose proof (ic_d_fS _ C) as DfS. cbn [cvD cvW cv_sp cv_S] in DfS. unfold sep, INF_FRAME, INF_SCRATCH in DfS.
    pose proof (ic_d_ZS _ C) as DZS. cbn [cvD cvW cv_ZP cv_S] in DZS. unfold sep in DZS.
    pose proof (ic_d_SP _ C) as DSP. cbn [cvD cvW cv_S cv_P0 cv_NO] in DSP. unfold sep in DSP.
    (* 1. updatewindow's NULL path *)
    (* s1 (zlib 1.4): updatewindow's frame holds inflate()'s s0 .. s4 = S, ret, have, left, out - left; its epilogue
       gives the state pointer back in s0 (A8), which the MEM branch needs *)
    assert (HU : UWF cvD mem p (ir_ret rx mod 2 ^ 64) (ir_have rx) (ir_left rx) (ir_out rx - ir_left rx)).
    { unfold UWF. cbn [cvD cvW cv_sp]. unfold UWC in HUW. exact HUW. }
    destruct (uw_null6p cvD C regs mem _ _ _ _ _ P10
                ltac:(rewrite (EQW 19%bv ltac:(inl)); exact Q19) ltac:(rewrite (EQW 18%bv ltac:(inl)); exact Q18)
                ltac:(rewrite P2, KZWD; cbn [cvD cvW cv_sp]; unfold INF_FRAME; f_equal; clear; lia) HU Ms)
      as (R1 & Hms1 & A10 & A2 & A8 & _ & _ & _ & _ & Afr).
    cbn [cvD cvW cv_sp cv_S] in Hms1, A2. unfold INF_FRAME in A2.
    set (M1 := wbytes mem (zw (p + 88)) (Z_to_le_bytes 8 0)) in *.
    assert (EQ1 : forall x : word, ~ (p + 88 <= bv_unsigned x < p + 96) -> M1 x = mem x).
    { intros x Hx. subst M1. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 2. inflate's MEM branch *)
    assert (HF1 : iframe6p cvD M1).
    { apply (iframe6p_local _ mem M1); cbn [cvD cvW cv_sp cv_R0]; [exact Lfr | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ1. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    assert (MS1 : mapped M1 p 7176) by (intros x Hx; subst M1; apply wbytes_grows; exact (Ms x Hx)).
    destruct (lv_R1p cvD C R1 M1 HF1 ltac:(cbn [cvD cvW cv_sp]; exact A2) A10
                ltac:(cbn [cvD cvW cv_S]; exact A8) MS1)
      as (R2 & Hms2 & B20 & B2 & Bfr).
    cbn [cvD cvW cv_S] in Hms2.
    set (M2 := wbytes M1 (zw (p + 8)) (Z_to_le_bytes 4 16210)) in *.
    assert (EQ2 : forall x : word, ~ (p + 8 <= bv_unsigned x < p + 12) -> M2 x = M1 x).
    { intros x Hx. subst M2. apply wbytes_inside; [clear - CS; lia | cbn; clear - CS; lia | cbn; clear - Hx; lia]. }
    (* 3. the epilogue *)
    assert (HF2 : iframe6p cvD M2).
    { apply (iframe6p_local _ M1 M2); cbn [cvD cvW cv_sp cv_R0]; [exact HF1 | clear - Csp; lia | clear - Csp; lia |].
      intros z Hz. apply EQ2. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by (clear - Hz Csp; lia). clear - Hz DfS. lia. }
    destruct (epi_run cvD C R2 M2 (-4) HF2 ltac:(rewrite B2; cbn [cvD cvW cv_sp]; reflexivity) B20)
      as (R3 & Hms3 & E10 & E2 & Esv & E3 & E4).
    cbn [cvD cvW cv_sp cv_R0] in Hms3, E2, Esv. rewrite G1, u_zw_small in Hms3 by exact RAr.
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
      unfold FL_IREP, ISREP6p, IRANGES. rewrite HW0. unfold FL_ISTATE_N, FL_WIN_N.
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
      unfold izs6p in Lzs. cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs.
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
    split; [| unfold izs6p in Lzs; cbn [cvD cvW cv_ZP cv_S cv_I0 cv_P0 cv_fa cv_ff cv_opq InflatePadObliv.cpad cpad icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Lzs;
              destruct Lzs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Zdt); subst M2 M1;
              apply cell_write_other; [apply cell_write_other; [exact Zdt | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]
                                 | clear - CZP; lia | cbn; clear - CZP; lia | clear - CS; lia | cbn; clear - CS; lia | cbn; clear - DZS; lia]].   (*        (data_type, 10-30) *)
    (* the output written so far *)
    pose proof (arr_slice_length (ic_outbuf cf) 0 (ic_next_out cf)) as Hl. rewrite Hno in Hl |- *.
    apply cells_holds; [clear - CP0; lia | rewrite Hl; clear - CP0 Hput; lia |].
    rewrite Hl. replace (Z.max 0 (ir_put rx)) with (ir_put rx) by (clear - Hput; lia).
    assert (Lout2 : cells DPImg.psegs M2 outp 1 1 (ir_put rx) (arr_get (ic_outbuf cf))).
    { subst M2 M1. destruct (Z.eq_dec (ir_put rx) 0) as [E0|E0]; [rewrite E0; intros i Hi; exfalso; clear - Hi; lia|].
      apply cells_write_other; [apply cells_write_other; [exact Lout | ..] | ..].
      all: cbn; clear - CS CP0 DSP E0 Hput; lia. }
    eapply cells_extf; [exact Lout2|]. intros i Hi. cbn beta. symmetry. apply nth_arr_slice0. exact Hi.
  Qed.
End DEN.
End FXG.
