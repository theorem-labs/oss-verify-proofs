(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ICall6BAny to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/ICall6B.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u Callee6u CalleeKits6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Itab6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import UpdWin6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflArms6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Infl6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Infl6B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import Infl6C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IfSpec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IfFast6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IRep6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IInit6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import ITok6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import ICall6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadObliv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import ICall6B.
                                                                                                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6Any.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation RSX := Segs6u.s6u_segs.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

                                                                                                                            
                                                                                                  
Lemma TWF_repad : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M : word -> option byte),
  ICall6Any.TWFQ R0 RW q inp outp s zc f fa ff sz M -> mapped M (inp - IPAD) IPAD ->
  ICall6Any.TWF R0 RW q inp outp s zc f fa ff sz M.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M (M0 & HT & AG & _) HMP.
  pose proof HT as HT0. destruct HT0 as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C & _ & _ & _ & _ & _ & _ & Mf & _).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_I0 _ C) as CI0.
  pose proof (ic_d_fI _ C) as DfI. pose proof (ic_d_ZI _ C) as DZI. pose proof (ic_d_SI _ C) as DSI. pose proof (ic_d_IP _ C) as DIP.
  cbn [ICall6Any.cvW cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq] in Csp, CI0, DfI, DZI, DSI, DIP.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp, DfI, Mf.
  pose proof (zlength_nonneg (zc_input zc)) as N0.
  specialize (DfI ltac:(clear - N0; lia)). specialize (DSI ltac:(clear - N0; lia)). unfold sep in DfI, DZI, DSI, DIP.
  assert (Esp : bv_unsigned (getr R0 2) = sp) by (rewrite Gsp; apply u_zw_small; clear - Csp; lia).
  set (pd' := map (fun i => wrap8 (mbyte M (inp - IPAD + i))) [0; 1; 2; 3]).
  assert (Epd : forall i, 0 <= i < IPAD -> nth (Z.to_nat i) pd' 0 = wrap8 (mbyte M (inp - IPAD + i))).
  { intros i Hi. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3) as [-> | [-> | [-> | ->]]] by (clear - Hi; lia); reflexivity. }
  apply (ICall6Any.twf_local_gen R0 RW q inp outp s zc f fa ff sz M0 M pd'); cbv zeta; rewrite ?Esp; [| | | | exact HT].
  - intros a Ha. symmetry. apply AG. unfold FL_ZWD, FL_ISTATE_N in Ha.
    destruct Ha as [H|[H|[H|[H|H]]]]; [clear - H DfI N0 | clear - H DSI N0 | clear - H DZI N0 | clear - H DIP N0 | clear - H]; lia.
  - intros a Ha. unfold FL_IFR, FL_ZWD in Ha. rewrite <- (AG a ltac:(clear - Ha DfI N0; lia)). apply Mf. clear - Ha. lia.
  - intros i Hi. rewrite (Epd i Hi). pose proof (wrap8_range (mbyte M (inp - IPAD + i))) as R8. clear - R8. lia.
  - pose proof (cells_mbyte M (inp - IPAD) IPAD ltac:(clear - CI0; lia) ltac:(lia) ltac:(clear - CI0 N0; lia) HMP) as CM.
    intros i Hi. specialize (CM i Hi). cbv beta in CM |- *. rewrite (Epd i Hi). exact CM.
Qed.

                                                                                                                                  
Lemma granted_consumed : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M : word -> option byte) b g,
  ICall6Any.TWFQ R0 RW q inp outp s zc f fa ff sz M ->
  0 <= zr_consumed (snd (fst (inflate_p ivar_16 (Some (b, g)) s zc f))).
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M b g (M0 & HT & _ & NN).
  destruct HT as (sp & sx & cx & rx & pd & T). cbv zeta in T.
  destruct T as (Gsp & Hchk & EQL & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG & HW0 & Hblk & Hwl & C & _).
  assert (Hwbx : 8 <= is_wbits sx <= 23).
  { pose proof HX as HX9. unfold LX in HX9. cbn [w_s w_c w_r] in HX9. destruct HX9 as (_ & (HwX & _) & _). destruct HwX; lia. }
  pose proof HX as HXx. unfold LX in HXx.
  cbn [w_s w_c w_r ICall6Any.cvW cv_NI rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HXx.
  destruct HXx as (Xwrap & Xwbits & Xlive & Xflags & Xin & Xret & Xmsg & Xhd).
  pose proof (srng_win sx SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx.
  destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & Rin & Rout & Routp & Rbits & Rhold).
  pose proof (ic_P0 _ C) as CP0. cbn [ICall6Any.cvW cv_P0 cv_NO] in CP0.
  pose proof (inflate_p_granted (ICall6Any.cvW R0 sp q inp outp zc f 0 0 fa ff) s zc sx cx rx b g Hchk EQL LN EWB Hwbx Hws0
                ltac:(clear - Wwn; lia) ltac:(clear - Wwh; lia) ltac:(cbn [ICall6Any.cvW cv_NI]; clear - Xin; lia)
                ltac:(clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia)) as [EQP _].
  cbn [ICall6Any.cvW cv_flush] in EQP. rewrite EQP. cbn [fst snd zret_of_icall zr_consumed].
  rewrite (proj1 (proj2 (proj2 (proj2 (cL_fields _ _ _ _))))), (proj1 (proj2 (cR_fields _ _))).
  exact (NN sx cx rx EQL).
Qed.

Section INBQ.
  Variables (R0 RW regs : bvmap 5 word) (mem : word -> option byte) (q : iptrs) (s : inflate_state) (zc : ZCall) (f : Z).
  Variables (sp ra inp outp zcl fa ff w sz : Z) (b : blk).
  Local Abbreviation p := (ip_p q). Local Abbreviation strm := (ip_strm q).
  Local Abbreviation input := (zc_input zc). Local Abbreviation n := (zlength (zc_input zc)). Local Abbreviation NO := (zc_avail_out zc).

                                                                                                     
  Hypothesis HTQ : ICall6Any.TWFQ R0 RW q inp outp s zc f fa ff sz mem.
  Hypothesis HMP : mapped mem (inp - IPAD) IPAD.
                                                                   
  Hypothesis RK : rkeep RW regs FL_KEEP.
  Hypothesis G2 : getr R0 2 = zw sp.
  Hypothesis G1 : getr R0 1 = zw ra.
  Hypothesis G11 : getr R0 11 = zw f.
  Hypothesis P10 : getr regs 10 = zw w.
  Hypothesis P2 : getr regs 2 = zw (sp - FL_ZWD).
  Hypothesis HZC : zcl + FL_FRA <= sp.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis IC : rod6_clear mem.
  Hypothesis FA : 0 < fa < 2 ^ 64.
  Hypothesis FF : 0 < ff < 2 ^ 64.
  Hypothesis BW : blk_okz RSX mem FL_IMG_TOP zcl w sz.
  Hypothesis AP : all_apart ((w, sz) :: (sp - FL_FRA, FL_FRA) :: (strm, 112) :: (outp, NO) :: (inp - IPAD, n + IPAD) :: iblocks q (2 ^ is_wbits s)).
  Hypothesis POSTC : postc_stmt.

  Theorem inflate_fl_inbQ :
    exists (regs' : bvmap 5 word) (mem' : word -> option byte) (nout : Z) (g : Z -> Z),
      let s' := fst (fst (inflate_p ivar_16 (Some (b, g)) s zc f)) in let r := snd (fst (inflate_p ivar_16 (Some (b, g)) s zc f)) in
      (forall o, 0 <= o < sz -> g o = mbyte mem (w + o))
      /\ msteps RSX (mkst regs (Z_to_bv 64 FL_A_ZB) mem (seg_rom RSX)) (mkst regs' (Z_to_bv 64 ra) mem' (seg_rom RSX))
      /\ 0 <= nout <= NO
      /\ frame_mod mem mem' ((Z_to_bv 64 (sp - FL_IFR), FL_IFR) :: (Z_to_bv 64 strm, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks (IP strm p w) sz))
      /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp /\ getr regs' 1 = Z_to_bv 64 ra /\ rkeep R0 regs' FL_KEEP
      /\ (   nout = zlength (zr_output r) /\ 0 <= zr_consumed r <= n                                                       
          /\ FL_IREP mem' (IP strm p w) s'
          /\ izs_cells FL_MSGA mem' strm (inp + zr_consumed r) (n - zr_consumed r) (outp + nout) (NO - nout) (zr_strm r) p fa ff
          /\ holds RSX mem' outp (zr_output r)
          /\ cell s6u_segs mem' (strm + 88) 4 (zs_data_type (zr_strm r))).
  Proof.
                                                                                              
    assert (HT : TWF R0 RW q inp outp s zc f fa ff sz mem) by exact (TWF_repad R0 RW q inp outp s zc f fa ff sz mem HTQ HMP).
    pose proof (inflate_fl_inb R0 RW regs mem q s zc f sp ra inp outp zcl fa ff w sz b) as X.
    repeat match type of X with ?A -> _ => specialize (X ltac:(assumption)) end.
    destruct X as (regs' & mem' & nout & g & X). exists regs', mem', nout, g. cbv zeta in X |- *.
    destruct X as (Hg & Hms & Hn & Hfm & H10 & H2 & H1 & HK & Hno & (Hc1 & Hc2) & Hrest).
    split; [exact Hg|]. split; [exact Hms|]. split; [exact Hn|]. split; [exact Hfm|].
    split; [exact H10|]. split; [exact H2|]. split; [exact H1|]. split; [exact HK|].
    split; [exact Hno|]. split; [| exact Hrest].
    split; [exact (granted_consumed R0 RW q inp outp s zc f fa ff sz mem b g HTQ) | exact Hc2].
  Qed.
End INBQ.
End FXG.
