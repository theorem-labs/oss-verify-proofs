(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipOutputLenF5aAU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_LenF.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipFastOutputModel GzipOutputMemory.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipFastPadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateOrigin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflatePad InflatePadObliv.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbFast InflateInv InflateInvC InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePHead InfcFastOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InffastModel InffastSafe IfShape.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk InffastGfastOb InffastFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflFfHead. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflA_Len3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastCtx. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import MsgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastPost. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipFastImage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6AF Require Import GzipFastSpecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_LenF1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLenF4aAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma ret_ok_iaf_A : ret_ok (zw iaf_A).
Proof. unfold ret_ok, iaf_A. vm_compute. reflexivity. Qed.

Lemma icset_cursors_factsA : forall c nx hv pt lf,
  let c' := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c pt) lf) nx) hv in
  ic_next_in c' = nx /\ ic_avail_in c' = hv /\ ic_next_out c' = pt /\ ic_avail_out c' = lf
  /\ ic_input c' = ic_input c /\ ic_outbuf c' = ic_outbuf c /\ ic_msg c' = ic_msg c
  /\ ic_total_in c' = ic_total_in c /\ ic_total_out c' = ic_total_out c /\ ic_adler c' = ic_adler c
  /\ ic_data_type c' = ic_data_type c.
Proof. intros. destruct c. repeat split; reflexivity. Qed.

                                                           
Local Ltac unhide H := let T := type of H in lazymatch T with lhd ?P => let A := fresh "U" in assert (A : P) by exact H end.
Local Ltac hide H := let T := type of H in change (lhd T) in H.

Section Call.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis IFF : inflate_fast_spec6aF RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

  Lemma iaf_call : forall s c r M R1,
    GzipInflateOrigin.origin NI NO WN TOT0 (mkW s c r) ->
    pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->                                                         
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflA_Len3.len_facts (iaU v) s c -> LMEMA v (mkW s c r) M ->
    getr R1 1 = zw iaf_A -> getr R1 2 = zw CSP -> getr R1 10 = zw ZP -> getr R1 11 = zw (ir_out r) ->
    let w1 := inflate_fast (RESTORE (mkW s c r)) in
    exists R2 m',
      mstepsF s6a_segs RNG
        (mkst R1 (zw AddrAUS.f_inflate_fast)
              (lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r)) s6a_rom)
        (mkst R2 (zw iaf_A) m' s6a_rom)
      /\ getr R2 2 = zw CSP
      /\ (forall k : reg, In k if_kept -> getr R2 k = getr R1 k)
      /\ LMEMA v w1 m' /\ MFRAMEAN v (ir_put r) (ic_next_out (w_c w1)) M m'
      /\ cells s6a_segs m' P0 1 1 (ic_next_out (w_c w1)) (arr_get (ic_outbuf (w_c w1)))
      /\ w_r w1 = r /\ (is_mode (w_s w1) = LEN \/ is_mode (w_s w1) = TYPE \/ is_mode (w_s w1) = BAD)
      /\ 0 <= is_bits (w_s w1) < 8 /\ 0 <= is_hold (w_s w1) < 2 ^ is_bits (w_s w1)
      /\ pinvc NI NO WN TOT0 (LOAD w1)
      /\ (same_blocksA s (w_s w1) /\ is_wrap (w_s w1) = is_wrap s /\ is_wbits (w_s w1) = is_wbits s
          /\ is_flags (w_s w1) = is_flags s /\ is_havedict (w_s w1) = is_havedict s
          /\ (ic_msg (w_c w1) = ic_msg c \/ lf_msg_ok (Some (ic_msg (w_c w1))))).
  Proof using C FP IFF.
    intros s c r M R1 origin HP Hmode Hh6 Hl258 Hbt8 HD HM A1 A2 A10 A11. cbv zeta.
    pose proof HP as HP0. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflArmLib6.open_pinv HP0. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflArmLib6.open_rinv RI. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflArmLib6.open_cinv CI.
    clear PS PX PB PC WI CR.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE, IA_CSTK in *.
    assert (Hput : 0 <= ir_put r <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HNO : 0 < NO) by (clear - Rpt0 Rpl Hl258; lia).
    assert (HNI : 0 < NI) by (clear - Rnx0 Rnh Hh6; lia).
    specialize (Am_P HNO).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (P47 : P0 + NO <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (I47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (lmemA_restore v s c r M C HM Hput ltac:(clear - Rnx0 Rnh Rhv0; lia)
                  ltac:(clear - Rnx0 Rhv0 Rnh PNI; lia) ltac:(clear - Rpt0 Rlf0 Rpl PNO; lia)) as HM1.
    set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *.
    set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r))
                 (ir_have r)) in *.
    change (RESTORE (mkW s c r)) with (mkW sR cR r) in HM1 |- *.
    destruct (icset_cursors_factsA c (ir_next r) (ir_have r) (ir_put r) (ir_left r))
      as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    fold cR in K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11.
    set (M1 := lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r)) in *.
    pose proof (la_zs _ _ _ HM1) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    cbn [w_c] in Z0, Z8, Z16, Z24, Z32, Z40, Zm, Z56, Z64, Z72, Z80, Z96, Z88.
    set (ob := mem_obA M1 P0 NO).
    set (cM := icset_outbuf cR ob).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflArmLib6.icset_outbuf_facts cR ob) as Fo. fold cM in Fo.
    destruct Fo as (Fo1 & Fo2 & Fo3 & Fo4 & Fo5 & Fo6 & Fo7 & Fo8 & Fo9 & Fo10 & Fo11).
    assert (Hobl : arr_len ob = NO) by (subst ob; apply mem_obA_len).
    assert (Hobb : forall i, 0 <= i < arr_len ob -> 0 <= arr_get ob i < 256)
      by (intros i Hi; subst ob; rewrite mem_obA_get; apply mbyteA_range).
    assert (Hobc : cells s6a_segs M1 P0 1 1 (arr_len ob) (arr_get ob)).
    { rewrite Hobl. subst ob. apply mem_obA_cells; [exact (la_map_P _ _ _ HM1) | clear - CP1; lia | clear - CP2; lia]. }
    assert (Hagree : forall i, 0 <= i < ir_put r -> arr_get ob i = arr_get (ic_outbuf c) i).
    { intros i Hi. subst ob. rewrite <- K6.
      apply (mem_obA_prefix M1 P0 NO (ir_put r) (arr_get (ic_outbuf cR)) (la_out _ _ _ HM1));
        [| exact (la_map_P _ _ _ HM1) | clear - Hput; lia | clear - CP1; lia | clear - CP2; lia | exact Hi].
      intros j Hj. rewrite K6. apply Coutb. clear - Hj Hput; lia. }
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CIc & (extL & TL & HextL) & Hlofs & (extD & TD & HextD) & Hdofs).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflCtx6.cv_WN iaU] in Hwl, Hws, Hwb.
    hide CW3. hide Hws.
    pose proof SR as X; unfold SRNGq in X.
    destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sws & Swh & Swn & _ & _ & _ & _ & _ & Slc & Sdc & Slb & Sdb & _ & _
                   & _ & _ & _ & (_ & _ & Scodes) & Ssane & _).
    destruct (tab_ok_root _ _ _ _ TL) as (RtL & _ & _). destruct (tab_ok_root _ _ _ _ TD) as (RtD & _ & _).
                                                                                                             
    assert (DcZ : ZP + 112 <= CSP - 272 \/ CSP <= ZP).
    { pose proof (ptw_iv ZP 112 (CSP - 272) 272 ltac:(lia) ltac:(lia)
                    (fun x Hx Hc => proj1 (ia_d_sZ v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))) as X. clear - X. lia. }
    hide DcZ.
    assert (DcS : S + 7176 <= CSP - 272 \/ CSP <= S).
    { pose proof (ptw_iv S 7176 (CSP - 272) 272 ltac:(lia) ltac:(lia)
                    (fun x Hx Hc => proj1 (ia_d_sS v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))) as X. clear - X. lia. }
    hide DcS.
    assert (DcI : I0 + NI <= CSP - 272 \/ CSP <= I0).
    { pose proof (ptw_iv I0 NI (CSP - 272) 272 HNI ltac:(lia)
                    (fun x Hx Hc => proj1 (ia_d_sI v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))) as X. clear - X. lia. }
    hide DcI.
    assert (DcP : P0 + NO <= CSP - 272 \/ CSP <= P0).
    { pose proof (ptw_iv P0 NO (CSP - 272) 272 HNO ltac:(lia)
                    (fun x Hx Hc => proj1 (ia_d_sP v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))) as X. clear - X. lia. }
    hide DcP.
    assert (DcW : WB + WN <= CSP - 272 \/ CSP <= WB).
    { pose proof CW3 as X0. unfold lhd in X0.
      destruct X0 as [(E1 & E2) | (E1 & E2 & E3)]; [rewrite E1, E2; clear - CC1; lia|].
      pose proof (ptw_iv WB WN (CSP - 272) 272 ltac:(clear - E1; lia) ltac:(lia)
                    (fun x Hx Hc => proj1 (ia_d_sW v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))) as X. clear - X. lia. }
    hide DcW.
    pose proof (ia_d_ZS v C) as DZS. pose proof (ia_d_ZI v C) as DZI. pose proof (ia_d_ZO v C) as DZO.
    pose proof (ia_d_ZW v C) as DZW. pose proof (ia_d_SI v C HNI) as DSI. pose proof (ia_d_SP v C HNO) as DSP.
    pose proof (ia_d_SW v C) as DSW. pose proof (ia_d_IP v C) as DIP. pose proof (ia_d_PW v C HNO) as DPW.
    unfold sep in DZS, DZI, DZO, DZW, DSI, DSP, DSW, DIP, DPW.
    hide DZS; hide DZI; hide DZO; hide DZW; hide DSI; hide DSP; hide DSW; hide DIP; hide DPW.
                                                                   
    pose proof (ia_d_fC v C) as DfC. unfold IA_CSTK in DfC. hide DfC.
    assert (DfP : P0 + NO <= FA \/ sp <= P0).
    { pose proof (ptw_iv P0 NO FA (sp - FA) HNO ltac:(clear - Fa1; lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sP v C x Hx)) ltac:(clear - Hc; lia))) as X. clear - X. lia. }
    hide DfP.
    assert (DfZ : ZP + 112 <= FA \/ sp <= ZP).
    { pose proof (ptw_iv ZP 112 FA (sp - FA) ltac:(lia) ltac:(clear - Fa1; lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sZ v C x Hx)) ltac:(clear - Hc; lia))) as X. clear - X. lia. }
    hide DfZ.
    assert (DfS : S + 7176 <= FA \/ sp <= S).
    { pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(clear - Fa1; lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sS v C x Hx)) ltac:(clear - Hc; lia))) as X. clear - X. lia. }
    hide DfS.
    pose proof (ia_o_Z v C) as OZ. pose proof (ia_o_S v C) as OS. pose proof (ia_o_P v C HNO) as OP.
    assert (CS8 : S mod 8 = 0) by (clear - CS3; Z.to_euclidean_division_equations; lia).
    assert (EsR : is_codes sR = is_codes s /\ is_window sR = is_window s /\ is_hold sR = ir_hold r
                  /\ is_bits sR = ir_bits r /\ is_lens sR = is_lens s /\ is_work sR = is_work s)
      by (subst sR; destruct s; repeat split; reflexivity).
    destruct EsR as (Ecd & Ewin & Ehd & Ebi & Elns & Ewk).
    assert (EsR' : is_wsize sR = is_wsize s /\ is_whave sR = is_whave s /\ is_wnext sR = is_wnext s
                   /\ is_lenbits sR = is_lenbits s /\ is_distbits sR = is_distbits s /\ is_sane sR = is_sane s
                   /\ is_lencode sR = is_lencode s /\ is_distcode sR = is_distcode s)
      by (subst sR; destruct s; repeat split; reflexivity).
    destruct EsR' as (Ews & Ewh & Ewn & Elb & Edb & Esa & Elc & Edc).
                                     
    destruct origin as (prefix & [s0 c0 r0] & eq_state & PI0).
    change (mkW s c r = mkW s0 (cpad prefix (padc c0)) (padr r0)) in eq_state.
    injection eq_state as Es0 Ec0 Er0. subst s0.
    assert (Q : ir_next r = ir_next r0 + 4 /\ ir_have r = ir_have r0 /\ ir_put r = ir_put r0
                /\ ir_left r = ir_left r0 /\ ir_hold r = ir_hold r0 /\ ir_bits r = ir_bits r0 /\ ir_out r = ir_out r0)
      by (rewrite Er0; destruct r0; repeat split; reflexivity).
    destruct Q as (Qn & Qh & Qp & Ql & Qhd & Qb & Qo).
    assert (QCi : ic_input c = arr_padp prefix (arr_pad4 (ic_input c0))) by (rewrite Ec0; destruct c0; reflexivity).
    assert (QCo : ic_outbuf c = ic_outbuf c0) by (rewrite Ec0; destruct c0; reflexivity).
    pose proof PI0 as (_ & LR0 & _). apply LRNGq_iff in LR0. destruct LR0 as (_ & CI0 & RI0 & _ & _).
    destruct CI0 as (ClP & _ & _ & _ & _ & _ & _ & _ & CinbP & _). destruct RI0 as (Rn0 & _).
    set (cR0 := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c0 (ir_put r0))
                  (ir_left r0)) (ir_next r0)) (ir_have r0)).
    set (cM0 := icset_outbuf cR0 ob).
    destruct (icset_cursors_factsA c0 (ir_next r0) (ir_have r0) (ir_put r0) (ir_left r0))
      as (L1 & L2 & L3 & L4 & L5 & L6 & _).
    fold cR0 in L1, L2, L3, L4, L5, L6.
    pose proof (InflArmLib6.icset_outbuf_facts cR0 ob) as G. fold cM0 in G.
    destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & _).
    assert (H4 : 4 < NI) by lia.
    assert (PRE : iff_pre s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP M1 (CSP - 272) (zw iaf_A)
                    (iset_head sR (ca_hd v)) cM0 r0 ZP S (I0 + 4) P0 WB).
    { pose proof if6a_RO as HRO. unfold LFIX6a, DFIX6a, ROD6a_LO, ROD6a_HI, IMG6a_TOP in *.
      constructor; cbn [iset_head is_codes is_window is_hold is_bits is_wsize is_whave is_wnext is_lenbits is_distbits
                        is_sane is_lencode is_distcode].
      - exact ret_ok_iaf_A.
      - rewrite G1, L1. replace (I0 + 4 + ir_next r0) with (I0 + ic_next_in cR) by (rewrite K1; lia). exact Z0.
      - rewrite G2, L2, <- Qh, <- K2. exact Z8.
      - rewrite G3, L3, <- Qp, <- K3. exact Z24.
      - rewrite G4, L4, <- Ql, <- K4. exact Z32.
      - exact Z56.
      - exact (la_sc _ _ _ HM1).
      - rewrite Ecd. exact (la_codes _ _ _ HM1).
      - intros i Hi. rewrite Ecd. exact (Scodes i Hi).
      - rewrite Ewin, Hwl. destruct (Z.eq_dec WN 0) as [E0|E0]; [rewrite E0; intros i Hi; lia|].
        exact (la_win _ _ _ HM1 E0).
      - intros i Hi. rewrite Ewin. rewrite Ewin, Hwl in Hi. exact (Hwb i Hi).
      - rewrite G5, L5, ClP. apply (GzipFastPadAU.physical_input _ _ _ _ prefix). pose proof (la_in _ _ _ HM1) as input. cbn [w_c] in input. now rewrite K5, QCi in input.
      - intros i Hi. rewrite G5, L5. rewrite G5, L5, ClP in Hi. exact (CinbP i Hi).
      - rewrite G6. exact Hobc.
      - rewrite G6. exact Hobb.
      - intros x Hx. apply (la_rod _ _ _ HM1). unfold RODA_LO, RODA_HI. lia.
      - exact HRO.
      - lia.
      - lia.
      - lia.
      - rewrite G5, L5, ClP. lia.
      - rewrite G6, Hobl. lia.
      - rewrite Ewin, Hwl. unhide CW3. lia.
      - right. change (AddrAUS.d_sc_io <= ZP); clear - OZ;lia.
      - right. change (AddrAUS.d_sc_io <= S); clear - OS;lia.
      - intros _. right. exact OP.
      - unfold sep. unhide DcZ. lia.
      - unfold sep. unhide DcS. lia.
      - rewrite G5, L5, ClP. unfold sep. unhide DcI. lia.
      - rewrite G6, Hobl. unfold sep. unhide DcP. lia.
      - rewrite Ewin, Hwl. unfold sep. unhide DcW. lia.
      - rewrite G6, Hobl. unfold sep. unhide DZO. lia.
      - rewrite G6, Hobl. unfold sep. unhide DSP. lia.
      - rewrite G6, Hobl, G5, L5, ClP. unfold sep. unhide DIP. lia.
      - rewrite G6, Hobl, Ewin, Hwl. unfold sep. unhide DPW. lia.
      - unfold sep. unhide DZS. lia.
      - rewrite G5, L5, ClP. unfold sep. unhide DZI. lia.
      - rewrite Ewin, Hwl. unfold sep. unhide DZW. lia.
      - rewrite G5, L5, ClP. unfold sep. unhide DSI. lia.
      - rewrite Ewin, Hwl. unfold sep. unhide DSW. lia.
      - intros x Hx. apply (la_map_cs _ _ _ HM1). unfold IA_CSTK. lia.
      - rewrite G6, Hobl. exact (la_map_P _ _ _ HM1).
      - exact (la_map_Z _ _ _ HM1).
      - exact (la_map_S _ _ _ HM1).
      - split; [exact CZ3 | exact CS8].
      - split; [lia|]. rewrite Ewin, Hwl. intros HW. unhide CW3. lia.
      - rewrite G1, G2, G5, L1, L2, L5, ClP. lia.
      - rewrite G3, G4, G6, L3, L4, Hobl. lia.
      - rewrite G3, G4, L3, L4. lia.
      - rewrite G6, Hobl. lia.
      - rewrite Ehd, Ebi. exact Rhold.
      - rewrite Ebi. exact Rbits.
      - rewrite Ews, Ewh, Ewn. unhide Hws. unhide CW3. lia.
      - rewrite Elb, Edb. lia.
      - rewrite Esa. lia.
      - rewrite Elc. revert Slc. destruct (is_lencode s); intros X; first [exact I | lia].
      - rewrite Edc. revert Sdc. destruct (is_distcode s); intros X; first [exact I | lia]. }
                           
    pose proof (la_sh _ _ _ HM1) as (ShS & ShZ & ShI & ShP & ShW & ShLf & ShDf & _ & _ & ShStk).
    pose proof (la_rt _ _ _ HM1) as Hrt.
    assert (Hsb : shbase_ok s6a_segs M1) by (destruct Hrt as (Hsb & _); exact Hsb).
    assert (Rsh : forall P L, (In (P, L) (ia_objs v) \/ ((P, L) = (I0 + 4, NI - 4) /\ 4 < NI)
                                \/ ((P, L) = (P0, NO) /\ 0 < NO) \/ ((P, L) = (WB, WN) /\ 0 < WN)) ->
                  rng RNG (shadow_of P) (Z.of_nat (nshz P L))) by exact (fa_sh v RNG FP).
    assert (Ro : forall P L, In (P, L) (ia_objs v) -> rng RNG P L) by exact (fa_obj v RNG FP).
    assert (Hok : ff_ok (iset_head sR (ca_hd v)) cM0 r0 = true).
    { rewrite InflFfHead.ff_ok_head. unfold sR, cM0, cR0. rewrite Qhd, Qb.
      exact (InfcFfOk.ffokc _ _ _ _ s c0 r0 ob
        (GzipInflateOrigin.fast_bounds _ _ _ _ _ PI0 ltac:(cbn [w_r]; lia))
        Hmode ltac:(lia) ltac:(lia) Hobl ltac:(intros i Hi; rewrite <- QCo; apply Hagree; lia)
        ltac:(rewrite <- Hobl; exact Hobb)). }
    pose proof IFF as IF. unfold inflate_fast_spec6aF, inflate_fast_spec_atF in IF.
    destruct (IF M1 (CSP - 272) (zw iaf_A) (iset_head sR (ca_hd v)) cM0 r0 ZP S (I0 + 4) P0 WB R1 PRE Hsb ShS ShZ
                ltac:(rewrite G5, L5, ClP; exact (ShI H4)) ltac:(rewrite G6, Hobl; exact (ShP HNO))
                ltac:(cbn [iset_head is_window]; rewrite Ewin, Hwl; exact ShW)
                ShLf ShDf
                ltac:(clear - Am_C; unfold amem_rng, IA_CSTK in *; lia) Am_Z Am_S
                ltac:(rewrite G5, L5, ClP; clear - Am_I H4; unfold amem_rng in *; lia) ltac:(rewrite G6, Hobl; exact Am_P)
                ltac:(cbn [iset_head is_window]; rewrite Ewin, Hwl; exact Am_W) Am_lf Am_df
                ltac:(apply (rng_sub RNG CS IA_CSTK); [apply Ro; unfold ia_objs; cbn [In]; repeat (first [left; reflexivity | right]) | unfold IA_CSTK; lia
                                                     | lia])
                ltac:(apply Ro; unfold ia_objs; cbn [In]; repeat (first [left; reflexivity | right])) ltac:(apply Ro; unfold ia_objs; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(rewrite G5, L5, ClP; exact (fa_in v RNG FP H4))
                ltac:(rewrite G6, Hobl; exact (fa_out v RNG FP HNO))
                ltac:(cbn [iset_head is_window]; rewrite Ewin, Hwl; exact (fa_win v RNG FP))
                ltac:(apply (rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact (fa_img v RNG FP) | unfold LFIX6a; lia
                                                         | unfold LFIX6a; lia])
                ltac:(apply (rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact (fa_img v RNG FP) | unfold DFIX6a; lia
                                                         | unfold DFIX6a; lia])
                (fa_img v RNG FP)
                ltac:(apply Rsh; left; unfold ia_objs; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(apply Rsh; left; unfold ia_objs; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(rewrite G5, L5, ClP; apply Rsh; right; left; split; [reflexivity | exact H4])
                ltac:(rewrite G6, Hobl; apply Rsh; right; right; left; split; [reflexivity | exact HNO])
                ltac:(cbn [iset_head is_window]; rewrite Ewin, Hwl; intros HW;
                      apply Rsh; right; right; right; split; [reflexivity | exact HW])
                ltac:(apply (rng_sub _ _ _ _ _ (fa_shimg v RNG FP)); vm_compute; congruence)
                ltac:(apply (rng_sub _ _ _ _ _ (fa_shimg v RNG FP)); vm_compute; congruence)
                ltac:(rewrite <- Qo; clear - Rout Rlf0 PNO; lia) A1 ltac:(replace (CSP - 272 + 272) with CSP by lia; exact A2) A10 ltac:(rewrite <- Qo; exact A11) Hok)
      as (R2 & m' & Hms & B2 & Bkept & POST). clear IF.
    assert (back : cpad prefix (padc cM0) = cM).
    { unfold cM, cR, cM0, cR0. rewrite Ec0, Qn, Qh, Qp, Ql. destruct c0; reflexivity. }
    pose proof (GzipFastPadAU.fast_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ prefix POST) as padded.
    rewrite GzipFastPadAU.fast_result in padded by (rewrite G1, L1; lia).
    rewrite back, <- Er0 in padded. clear POST. rename padded into POST.
    clear G1 G2 G3 G4 G5 G6.
    unfold FPOST in POST. cbv zeta in POST.
    change (inflate_fast (mkW (iset_head sR (ca_hd v)) cM r)) with (inflate_fast (InflatePHead.whd (mkW sR cM r) (ca_hd v))) in POST.
    rewrite InflatePHead.hob_inflate_fast in POST. unfold InflatePHead.whd in POST. cbn [w_s w_c w_r] in POST.
    destruct POST as (Pr & Pin & (Pti & Pto & Pad & Pdt) & Plen & Pb & Pcells & Pz0 & Pz8 & Pz24 & Pz32 & Psc & Pmsg & Pag
                      & Pgrow & Pnin & Pnout & Phold & Pbits & untouched).
    cbn [iset_head is_hold is_bits] in Phold, Pbits.
    rewrite Fo6, Hobl in Plen, Pb, Pcells, Pnout, Pag, untouched. rewrite Fo5 in Pin, Pnin. rewrite K5, Cil in Pnin.
                          
    destruct (InfcFastOk.fastok _ _ _ _ s c r HP Hmode Hh6 Hl258 Hbt8) as (HG & HPI1 & Hb8).
    change (RESTORE (mkW s c r)) with (mkW sR cR r) in HPI1, Hb8.
    assert (HG' : ffG (mkW sR cM r) = true).
    { unfold cM. rewrite (InffastGfastOb.gfast_ob sR cR ob r ltac:(rewrite Hobl, K6, Col; reflexivity)
                            ltac:(rewrite K3, K6; exact Hagree)). exact HG. }
    assert (Hceq : ceq cR cM).
    { unfold ceq, agree_below. rewrite Fo6, K3, K6, Hobl, Col. split; [reflexivity|]. split; [reflexivity|]. exact Hagree. }
    destruct (inflate_fast_rel sR cR cM r Hceq HG') as (Es & Er & Hceq' & Elen).
    destruct (lf_shape_msg sR cR r) as (fh & fb & om & ob1 & fi & fo & ai & ao & omsg & Hom & Homsg & Es1 & Er1 & Ec1).
    pose proof (InffastFrame.fframe sR cM r) as FR. cbv zeta in FR.
    pose proof (GzipFastOutputModel.fframe sR cM r) as changes. cbv zeta in changes.
    remember (inflate_fast (mkW sR cM r)) as w2 eqn:Ew2 in *.
    remember (inflate_fast (mkW sR cR r)) as w1 eqn:Ew1 in *.
    destruct w1 as [s1 c1 r1]. destruct w2 as [s2 c2 r2]. cbn [w_s w_c w_r] in *. subst r2 s2 r1.
    destruct Hceq' as [Ec2 [Elen2 Hag2]].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.InflArmLib6.icset_outbuf_facts c1 (ic_outbuf c2)) as G. rewrite <- Ec2 in G.
    destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
    rewrite G1 in Pz0, Pnin. rewrite G2 in Pz8. rewrite G3 in Pz24, Pnout. rewrite G4 in Pz32. rewrite G5 in Pin.
    rewrite G7 in Pti. rewrite G8 in Pto. rewrite G9 in Pad. rewrite G10 in Pdt. rewrite G11 in Pmsg.
    rewrite Fo7 in Pti. rewrite Fo8 in Pto. rewrite Fo9 in Pad. rewrite Fo10 in Pdt.
    rewrite Fo3, Fo6 in FR. destruct FR as (FRle & FRlen & FRget). rewrite G3 in FRle, FRget.
    rewrite Fo3, Fo6 in changes. destruct changes as (_ & _ & absent). rewrite G3 in absent.
    assert (Eflds : is_lens s1 = is_lens s /\ is_work s1 = is_work s /\ is_codes s1 = is_codes s
                    /\ is_window s1 = is_window s
                    /\ is_self_blk s1 = is_self_blk s /\ is_window_blk s1 = is_window_blk s /\ is_wbits s1 = is_wbits s
                    /\ is_hold s1 = fh /\ is_bits s1 = fb
                    /\ (is_mode s1 = LEN \/ is_mode s1 = TYPE \/ is_mode s1 = BAD)
                    /\ (is_wrap s1 = is_wrap s /\ is_flags s1 = is_flags s /\ is_havedict s1 = is_havedict s)).
    { rewrite Es1. clear - Hom Hmode. subst sR. destruct om as [md|].
      - assert (Hmd : md = TYPE \/ md = BAD)
          by (destruct Hom as [X|[X|X]]; [discriminate X | injection X as <-; left; reflexivity
                                          | injection X as <-; right; reflexivity]).
        destruct s; cbn; repeat split; try reflexivity. right; exact Hmd.
      - destruct s; cbn in Hmode |- *; repeat split; try reflexivity. left; exact Hmode. }
    destruct Eflds as (El1 & Ewk1 & Ecd1 & Ewin1 & Esb1 & Ewb1 & Ewbits1 & Efh & Efb & Hmd1 & (Ewr1 & Efl1 & Ehd1)).
    hide Hmd1.
    assert (Hmsg1 : ic_msg c1 = ic_msg c \/ lf_msg_ok (Some (ic_msg c1))).
    { rewrite Ec1. rewrite <- K7. clear - Homsg. destruct omsg as [mg|];
        [right; match goal with |- lf_msg_ok (Some ?x) => replace x with mg by (destruct cR; reflexivity) end; exact Homsg
        | left; destruct cR; reflexivity]. }
    clear Hom Homsg. hide Hmsg1. hide Pmsg.
    rewrite Efb in Pbits, Phold. rewrite Efh in Phold.
                                                                       
    assert (TA : forall a (w : nat) x, cell s6a_segs M1 a w x -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
              (a + Z.of_nat w <= CSP - 272 \/ CSP <= a) -> (a + Z.of_nat w <= P0 \/ P0 + NO <= a) ->
              (a + Z.of_nat w <= ZP \/ ZP + 12 <= a) -> (a + Z.of_nat w <= ZP + 24 \/ ZP + 36 <= a)
              -> (a + Z.of_nat w <= ZP + 48 \/ ZP + 56 <= a) ->
              (a + Z.of_nat w <= S + 8 \/ S + 12 <= a) -> (a + Z.of_nat w <= S + 96 \/ S + 108 <= a) ->
              cell s6a_segs m' a w x).
    { clear - Pag. intros a w x Hc Ha Hw D1 D2 D3 D4 D5 D6 D7.
      apply (cell_agree_out s6a_segs _ M1 m' a w x Pag); [| exact Ha | exact Hw | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }
    assert (TAs : forall P st (w : nat) n f, cells s6a_segs M1 P st w n f -> Z.of_nat w <= st -> 0 <= P ->
              P + st * n <= 2 ^ 64 ->
              (P + st * n <= CSP - 272 \/ CSP <= P) -> (P + st * n <= P0 \/ P0 + NO <= P) ->
              (P + st * n <= ZP \/ ZP + 56 <= P) -> (P + st * n <= S + 8 \/ S + 108 <= P) ->
              cells s6a_segs m' P st w n f).
    { clear - Pag. intros P st w n f Hc Hwst HP HPn D1 D2 D3 D4.
      apply (cells_agree_out s6a_segs _ M1 m' P st w n f Pag); [| exact Hwst | exact HP | exact HPn | exact Hc].
      intros y Hy. unfold FFall. cbn [in_franges]. lia. }
    assert (HFF : forall x : Z, in_franges (FFall (CSP - 272) P0 NO ZP S) x ->
                  (CS <= x < CSP) \/ (P0 <= x < P0 + NO) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)).
    { intros x Hx. unfold FFall in Hx. cbn [in_franges] in Hx. unfold IA_CSTK.
      destruct Hx as [Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[]]]]]]]]; lia. }
                              
    assert (HM2 : LMEMA v (mkW s1 c1 r) m').
    { apply (lmemA_xgen v (mkW sR cR r) (mkW s1 c1 r) M1 m' (FFall (CSP - 272) P0 NO ZP S) C HM1 Pag Pgrow);
        cbn [w_s w_c w_r].
      - intros x b present. destruct (in_franges_dec (FFall (CSP-272) P0 NO ZP S) (bv_unsigned x)) as [changed|same].
        + eapply (GzipOutputMemory.allowed s6a_segs M1 x (la_inv _ _ _ HM1)).
          destruct (HFF _ changed) as [stack|[out|[stream|state]]].
          * eapply GzipOutputMemory.mapped_writable; [exact (la_map_cs _ _ _ HM1)|unfold IA_CSTK in *;lia].
          * exact (GzipDecompStaticOutputAU.permission _ _ _ (la_map_P _ _ _ HM1) x out).
          * eapply GzipOutputMemory.mapped_writable; [exact (la_map_Z _ _ _ HM1)|exact stream].
          * eapply GzipOutputMemory.mapped_writable; [exact (la_map_S _ _ _ HM1)|exact state].
        + rewrite (Pag x same) in present;exact (la_inv _ _ _ HM1 x b present).
      - exact (ia_rd_x_ffall v C HNO).
      - eapply stk_shz0_agree; [exact Pag | | exact ShStk].
        intros y Hy Hin. destruct (HFF y Hin) as [H|[H|[H|H]]].
        + exact (no_shadow_inS CS IA_CSTK CS IA_CSTK y Am_C Am_C ltac:(unfold IA_CSTK; lia)
                   ltac:(unfold IA_CSTK in *; lia) Hy).
        + exact (no_shadow_inS P0 NO CS IA_CSTK y Am_P Am_C ltac:(unfold IA_CSTK; lia) H Hy).
        + exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) H Hy).
        + exact (no_shadow_inS S 7176 CS IA_CSTK y Am_S Am_C ltac:(unfold IA_CSTK; lia) H Hy).
      - rewrite Pin. exact K5.
      - intros _. rewrite Ewin1, Ewin. reflexivity.
      - unfold izsA, GzipOutputCtxAU.izsA, InflCtx6a.izsA. rewrite Pti, Pto, Pad, Pdt.
        split; [exact Pz0|]. split; [exact Pz8|].
        unhide DcZ. unhide DZO. unhide DZS.
        split; [apply (TA _ _ _ Z16); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split; [exact Pz24|]. split; [exact Pz32|].
        split; [apply (TA _ _ _ Z40); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split.
        { pose proof Pmsg as Pm0. unfold lhd in Pm0.
          destruct Pm0 as [(Emsg & Pm) | (p & Pm & Pok)];
            [exists ma; split; [| rewrite Emsg; exact Zok] | exists p; exact (conj Pm Pok)].
          set (F' := [(CSP - 272, 272); (P0, NO); (ZP, 12); (ZP + 24, 12); (S + 8, 4); (S + 96, 12)]).
          apply (cell_agree_out s6a_segs F' M1 m' (ZP + 48) 8 ma).
          - intros x Hx. subst F'. cbn [in_franges] in Hx.
            destruct (Z_lt_le_dec (bv_unsigned x) (ZP + 48)) as [Hl|Hl];
              [| destruct (Z_lt_le_dec (bv_unsigned x) (ZP + 56)) as [Hl'|Hl']].
            + apply Pag. unfold FFall. cbn [in_franges]. lia.
            + apply Pm. lia.
            + apply Pag. unfold FFall. cbn [in_franges]. lia.
          - intros y Hy Hin. subst F'. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
          - lia.
          - cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
          - exact Zm. }
        split; [apply (TA _ _ _ Z56); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split; [apply (TA _ _ _ Z64); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split; [apply (TA _ _ _ Z72); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split; [apply (TA _ _ _ Z80); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        split; [apply (TA _ _ _ Z96); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
        apply (TA _ _ _ Z88); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
      - unfold LFIX6a, DFIX6a in Psc. exact Psc.
      - rewrite El1, <- Elns. pose proof (la_lens _ _ _ HM1) as X. cbn [w_s] in X.
        unhide DcS. unhide DSP. unhide DZS. apply (TAs _ _ _ _ _ X); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
      - rewrite Ewk1, <- Ewk. pose proof (la_work _ _ _ HM1) as X. cbn [w_s] in X.
        unhide DcS. unhide DSP. unhide DZS. apply (TAs _ _ _ _ _ X); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
      - rewrite Ecd1, <- Ecd. pose proof (la_codes _ _ _ HM1) as X. cbn [w_s] in X.
        unhide DcS. unhide DSP. unhide DZS. apply (TAs _ _ _ _ _ X); cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
      - intros i Hi. rewrite <- (Hag2 i ltac:(lia)). apply Pcells. lia.
      - pose proof (la_putc _ _ _ HM1) as X. cbn [w_r] in X.
        unhide DfC. unhide DfP. unhide DfZ. unhide DfS.
        apply (TA _ _ _ X). all: cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. 9: lia. 8: lia. 7: lia. 6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia.
      - pose proof (la_nextc _ _ _ HM1) as X. cbn [w_r] in X.
        unhide DfC. unhide DfP. unhide DfZ. unhide DfS.
        apply (TA _ _ _ X). all: cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. 9: lia. 8: lia. 7: lia. 6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia.
      - pose proof (la_outc _ _ _ HM1) as X. cbn [w_r] in X.
        unhide DfC. unhide DfP. unhide DfZ. unhide DfS.
        apply (TA _ _ _ X). all: cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. 9: lia. 8: lia. 7: lia. 6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia.
      - pose proof (la_retc _ _ _ HM1) as X. cbn [w_r] in X.
        unhide DfC. unhide DfP. unhide DfZ. unhide DfS.
        apply (TA _ _ _ X). all: cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. 9: lia. 8: lia. 7: lia. 6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia.
                                                                                          
      - pose proof (la_leftc _ _ _ HM1) as X. cbn [w_r] in X.
        unhide DfC. unhide DfP. unhide DfZ. unhide DfS.
        apply (TA _ _ _ X). all: cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. 9: lia. 8: lia. 7: lia. 6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia. }
                                                      
    assert (MF1 : MFRAMEAN v (ir_put r) (ir_put r) M M1).
    { subst M1. unfold lf_mem1.
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24))
               (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32)) (Z_to_le_bytes 4 (ir_left r))) (zw ZP)
               (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (ZP + 8)) (Z_to_le_bytes 4 (ir_have r))) (zw (S + 96))
               (Z_to_le_bytes 8 (ir_hold r)))); [| mfw].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24))
               (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32)) (Z_to_le_bytes 4 (ir_left r))) (zw ZP)
               (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (ZP + 8)) (Z_to_le_bytes 4 (ir_have r)))); [| mfw].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes (wbytes (wbytes M (zw (ZP + 24))
               (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32)) (Z_to_le_bytes 4 (ir_left r))) (zw ZP)
               (Z_to_le_bytes 8 (I0 + ir_next r)))); [| mfw].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes (wbytes M (zw (ZP + 24))
               (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32)) (Z_to_le_bytes 4 (ir_left r)))); [| mfw].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 (P0 + ir_put r)))); mfw. }
    assert (MF2 : MFRAMEAN v (ir_put r) (ic_next_out c1) M1 m').
    { split; [exact FRle|]. split; [exact Pgrow|].
      intros x N1 N2 N3 N4 N5 N6 N7.
      destruct (Z_lt_le_dec (bv_unsigned x) P0) as [Hlo|Hlo];
        [| destruct (Z_lt_le_dec (bv_unsigned x) (P0 + NO)) as [Hin|Hhi]].
      - apply Pag. unfold FFall. cbn [in_franges]. unfold IA_CSTK in N3. lia.
      - set (i := bv_unsigned x - P0).
        assert (Hi : 0 <= i < NO /\ (i < ir_put r \/ ic_next_out c1 <= i)) by (subst i; lia).
        apply untouched;[subst i;lia|]. change (GzipFastWrites.binding (ic_outbuf c2) i=None).
        rewrite (absent i (proj2 Hi));unfold ob, mem_obA;apply GzipFastWrites.empty.
      - apply Pag. unfold FFall. cbn [in_franges]. unfold IA_CSTK in N3. lia. }
    exists R2, m'.
    split; [unfold A6a_INFLATE_FAST in Hms; exact Hms|].
    split; [replace CSP with (CSP - 272 + 272) by lia; exact B2|].
    split; [exact Bkept|].
    split; [exact HM2|].
    split; [cbn [w_c]; exact (MFRAMEAN_trans v _ _ _ _ _ _ MF1 MF2)|].
    split; [cbn [w_c]; intros i Hi; rewrite <- (Hag2 i Hi); apply Pcells; lia|].
    split; [reflexivity|]. split; [exact Hmd1|]. rewrite Efb, Efh. split; [exact Pbits|]. split; [exact Phold|].
    split; [exact HPI1|].
    unfold same_blocksA. rewrite Esb1, Ewb1, Ewbits1, Ewr1, Efl1, Ehd1.
    split; [repeat split; reflexivity|]. do 4 (split; [reflexivity|]). exact Hmsg1.
  Qed.
End Call.
End FXG.
