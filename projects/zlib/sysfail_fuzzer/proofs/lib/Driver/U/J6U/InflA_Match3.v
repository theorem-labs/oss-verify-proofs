(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflA_Match3 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6U/InflA_Match3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Match2. Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflA_Match2.InflA_Match1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflA_Match2.
Import ListNotations.
Local Open Scope Z_scope.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms := symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx; symex_closed decl; lazymatch ms with | mkst ?regs ?pcw ?mem ?rom => let pcz := lazymatch pcw with | zw ?z => z | Z_to_bv 64 ?z => z | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in let nv := symex_len pvals in let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in let ss0 := constr:(entry_state pcz pins vbx nv sok) in let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in lazymatch res with | (?ss1, ?scs) => let scsr := eval vm_compute in (rev scs) in let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in let Hsc := fresh "Hsc" in let Hpins := fresh "Hpins" in let Hvb := fresh "Hvb" in let Hfb := fresh "Hfb" in let Hsok := fresh "Hsok" in let Hinv := fresh "Hinv" in assert (Hsc : scs_denot segs mem EE scsr); [ idtac | let Hsc0 := fresh "Hsc0" in assert (Hsc0 : scs_denot segs mem EE scs) by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc); clear Hsc; rename Hsc0 into Hsc; assert (Hpins : pins_ok EE regs pins); [ idtac | assert (Hvb : vb_goals EE vbx); [ idtac | let fbv := eval vm_compute in (c_fb C) in assert (Hfb : fb_goals EE fbv); [ idtac | assert (Hsok : rg_goals segs mem EE sok); [ idtac | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom ss1 scs ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ]) Hsc Hpins Hvb Hfb Hsok) as (R & HR & Hfr & Hinv & Hms); clear Hsc Hpins Hvb Hfb Hsok; let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr; cbn [s_regs s_pc s_log] in HR, Hms, Hinv; symex_cbn_in Hms; symex_pc_lit_in Hms ] ] ] ] ] end end. Local Ltac arm_openP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := let pins := eval vm_compute in (P ++ xpins) in let vb := eval vm_compute in (arm_vb ++ xvb) in let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in symex_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms. Local Ltac arm_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms := arm_openP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms. Local Ltac ob_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto. Local Ltac ob_pins := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto. Local Ltac ob_fb := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto. Local Ltac ob_sok := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition match_facts (v : icv) (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  is_sane s = 1 /\ 1 <= is_length s <= 258 /\ 1 <= is_offset s <= 32768
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ arr_len (is_window s) = cv_WN v /\ (is_wsize s = 0 \/ is_wsize s = cv_WN v)
  /\ (forall i, 0 <= i < cv_WN v -> 0 <= arr_get (is_window s) i < 256)
  /\ RINV (cv_NI v) (cv_NO v) r /\ CINV (cv_NI v) (cv_NO v) c.

Lemma match_facts_of_pinv : forall v s c r,
  is_mode s = MATCH -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> match_facts v s c r.
Proof.
  intros v s c r Hmode HP. open_pinv HP.
  pose proof (sr_sane s SR) as Hsane. pose proof (sinv_match s PS Hmode) as [Hlen Hoff]. pose proof (sinv_wcur s PS) as [Hwh Hwn].
  pose proof WI as WI'. unfold WINV in WI'. cbn [w_s] in WI'. destruct WI' as (Hwl & _ & _ & Hws).
  pose proof (sr_winb s SR) as Hwb. rewrite Hwl in Hwb.
  unfold match_facts. repeat (split; [assumption|]). exact CI.
Qed.

Section MatchWinWrap.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma match_win_wrap_lo : forall s c r R M,
    is_mode s = MATCH ->
    ENTRY v (mkW s c r) R M -> match_facts v s c r ->
    ir_left r <> 0 -> ir_out r - ir_left r < is_offset s -> is_offset s - (ir_out r - ir_left r) <= is_whave s ->
    is_wnext s < is_offset s - (ir_out r - ir_left r) ->
    is_offset s - (ir_out r - ir_left r) - is_wnext s < is_length s ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_MATCH ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HE HP HL0 HLT HBW HWR HSEL. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    destruct HP as (Hsane & Hlen & Hoff & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hcp : 0 <= ir_out r - ir_left r <= ir_put r) by (clear - Rout Routp; lia).
    rewrite (arm_MATCH_eq s c r Hsane) by (first [clear - Hcp Hput CP0; lia | clear - Hoff; lia | clear - Hwn; lia | clear - Rlf0 Rpl Rpt0 CP0; lia | clear - Hlen; lia]).
    pose proof (is6_offset_h _ _ _ _ Msc) as C96. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_whave_h _ _ _ _ Msc) as C64. pose proof (is6_wnext_h _ _ _ _ Msc) as C68. pose proof (is6_wsize_h _ _ _ _ Msc) as C60.
    pose proof (is6_window _ _ _ _ Msc) as C72. cbn [q_window] in C72.
    pose proof (is6_sane_h _ _ _ _ Msc) as C7144. rewrite Hsane in C7144.
    open_frame Mfr.
    destruct (Z.eqb_spec (ir_left r) 0) as [L0|L0]; [exfalso; clear - L0 HL0; lia|].
    unfold msel.
    destruct (Z.ltb_spec (ir_out r - ir_left r) (is_offset s)) as [LT|GE]; [| exfalso; clear - GE HLT; lia].
       
      set (cw := is_offset s - (ir_out r - ir_left r)) in *.
      assert (Hcw : 1 <= cw <= 32768) by (subst cw; clear - LT Hcp Hoff; lia).
      destruct (Z.ltb_spec (is_whave s) cw) as [BW|BW]; [exfalso; clear - BW HBW; lia|].
       
      assert (Ews : is_wsize s = cv_WN v) by (destruct Hws as [W0|W1]; [exfalso; rewrite W0 in Hwh; clear - Hwh BW Hcw; lia| exact W1]).
      assert (EWN : 0 < cv_WN v) by (clear - Ews Hwh BW Hcw; lia).
      rewrite Ews in C60. rewrite Ews.
      assert (HWB : 0 < cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ cv_WN v <= 2 ^ 23)
        by (destruct CWB as (W0 & W1 & [[Z1 _] | (W3 & W2 & _)]); [exfalso; clear - Z1 EWN; lia | clear - W1 W2 W3; lia]).
       
      assert (WIN : forall (i copy : Z) R1,
        0 <= i -> 1 <= copy <= is_length s -> i + copy <= cv_WN v ->
        msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom)
               (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x2244))) (wbytes (wbytes M (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r - mclamp r copy))) (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - mclamp r copy))) s6u_rom) ->
        (forall rg, reg_in rg [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R1 rg = getr R rg) ->
        getr R1 11 = zw (cv_WB v + i) -> getr R1 13 = zw (cv_WB v + i) -> getr R1 12 = zw (mclamp r copy) -> getr R1 14 = zw (cv_P0 v + ir_put r) ->
        exists R' M' pc',
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
          /\ arm_post v (mkW s c r) M
               (let '(ob, put', _, _) := match_copy (is_window s) (ic_outbuf c, ir_put r, FWin i, mclamp r copy) in
                ARun tt (mkW (if is_length s - mclamp r copy =? 0 then iset_mode (iset_length s (is_length s - mclamp r copy)) LEN else iset_length s (is_length s - mclamp r copy))
                             (icset_outbuf c ob) (irset_put (irset_left r (ir_left r - mclamp r copy)) put'))) R' M' pc').
      { intros i copy R1 Hi Hcopy Hic Hms1 Hfr1 A11 A13 A12 A14.
        assert (Hcpy : 1 <= mclamp r copy <= is_length s /\ mclamp r copy <= ir_left r /\ mclamp r copy <= copy)
          by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) copy) as [Q|Q]; clear - L0 Hcopy Rlf0 Q; lia).
        pose proof (match_tail v C s c r R M R1 (FWin i) (mclamp r copy) Hmode (proj1 Hcpy) (proj1 (proj2 Hcpy)) (proj2 Hlen) HM HRC HX HF HV RI CI Hwl Hwb
                      ltac:(cbn; clear - Hi Hic Hcpy; lia) Hfr1 A11 A13 A12 A14) as T.
        cbv zeta in T. destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin i, mclamp r copy)) as [[[ob put'] fr'] c'].
        destruct T as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST]. }
      destruct (Z.ltb_spec (is_wnext s) cw) as [NW_WR|NW_WR]; [| exfalso; clear - NW_WR HWR; subst cw; lia].
        set (c2 := cw - is_wnext s) in *.
        assert (Hc2 : 1 <= c2 <= 32768 /\ c2 <= cw /\ c2 <= cv_WN v) by (subst c2; clear - NW_WR Hcw Hwn Hwh BW Ews; lia).
        cbv beta iota.
        destruct (Z_lt_le_dec c2 (is_length s)) as [CL1|CL1]; [ | exfalso; clear - CL1 HSEL; try subst c2; try subst cw; lia ].
* replace (if is_length s <? c2 then is_length s else c2) with c2 by (destruct (Z.ltb_spec (is_length s) c2); lia).
          destruct (Z_lt_le_dec c2 (ir_left r)) as [CL2|CL2].
          -- idtac.
          arm_open ilMS 50%nat [false; false; true; false; true; false; true; true] [RVal (EVar 39%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 50%nat); RVal (EVar 49%nat); RVal (EVar 48%nat)] (@nil (Z * expr)) [(45%nat, 32769); (46%nat, 8388609); (47%nat, 8388609); (48%nat, 259); (49%nat, 2 ^ 63); (50%nat, 8388609)] v r [is_offset s; is_whave s; is_wnext s; is_length s; cv_WB v; cv_WN v] NoVals F0
            (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          6: try arm_side. 5: try arm_side. 4: try arm_side. 3: try arm_side. 2: try arm_side. 1: try arm_side.
          all: try ub_ptr_side.
          symex_reg HR1 (11%bv : reg) as B11. symex_reg HR1 (13%bv : reg) as B13. symex_reg HR1 (12%bv : reg) as B12. symex_reg HR1 (14%bv : reg) as B14.
          apply (WIN (cv_WN v - c2) c2 R1); [clear - Hc2 Hcw NW_WR Hwn Hwh Ews; lia | clear - Hlen Hc2 Hcw CL1; lia | clear - Hc2 Hcw NW_WR Hwn Hwh Ews CL1 Hlen; lia
            | replace (mclamp r c2) with c2 by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) c2); lia);
              rewrite <- (le4_szwrap (is_length s - c2)); rewrite <- (szwrap32_small (ir_left r - c2)) by (clear - CL2 Rlf0 Rpl Rpt0 CP0 Hlen Hc2 Hcw CL1 L0; lia); first [ by_run Hms1 | match goal with |- ?G => idtac "W1RUN" G end; match type of Hms1 with ?T => idtac "HMS" T end ]
            | fr_weak Hfr1
            | rewrite B11; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B13; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | replace (mclamp r c2) with c2 by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) c2); lia); rewrite B12; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B14; f_equal; lia ].
          -- idtac.
          arm_open ilMS 50%nat [false; false; true; false; true; false; true; false] [RVal (EVar 39%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 50%nat); RVal (EVar 49%nat); RVal (EVar 48%nat)] (@nil (Z * expr)) [(45%nat, 32769); (46%nat, 8388609); (47%nat, 8388609); (48%nat, 259); (49%nat, 2 ^ 63); (50%nat, 8388609)] v r [is_offset s; is_whave s; is_wnext s; is_length s; cv_WB v; cv_WN v] NoVals F0
            (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          6: try arm_side. 5: try arm_side. 4: try arm_side. 3: try arm_side. 2: try arm_side. 1: try arm_side.
          all: try ub_ptr_side.
          symex_reg HR1 (11%bv : reg) as B11. symex_reg HR1 (13%bv : reg) as B13. symex_reg HR1 (12%bv : reg) as B12. symex_reg HR1 (14%bv : reg) as B14.
          apply (WIN (cv_WN v - c2) c2 R1); [clear - Hc2 Hcw NW_WR Hwn Hwh Ews; lia | clear - Hlen Hc2 Hcw CL1; lia | clear - Hc2 Hcw NW_WR Hwn Hwh Ews CL1 Hlen; lia
            | replace (mclamp r c2) with (ir_left r) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) c2); lia);
              rewrite <- (le4_szwrap (is_length s - (ir_left r))); replace (ir_left r - (ir_left r)) with 0 by lia; first [ by_run Hms1 | match goal with |- ?G => idtac "W2RUN" G end; match type of Hms1 with ?T => idtac "HMS" T end ]
            | fr_weak Hfr1
            | rewrite B11; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B13; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | replace (mclamp r c2) with (ir_left r) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) c2); lia); rewrite B12; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B14; f_equal; lia ].
  Qed.

  Lemma match_win_wrap_hi : forall s c r R M,
    is_mode s = MATCH ->
    ENTRY v (mkW s c r) R M -> match_facts v s c r ->
    ir_left r <> 0 -> ir_out r - ir_left r < is_offset s -> is_offset s - (ir_out r - ir_left r) <= is_whave s ->
    is_wnext s < is_offset s - (ir_out r - ir_left r) ->
    is_length s <= is_offset s - (ir_out r - ir_left r) - is_wnext s ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_MATCH ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HE HP HL0 HLT HBW HWR HSEL. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    destruct HP as (Hsane & Hlen & Hoff & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hcp : 0 <= ir_out r - ir_left r <= ir_put r) by (clear - Rout Routp; lia).
    rewrite (arm_MATCH_eq s c r Hsane) by (first [clear - Hcp Hput CP0; lia | clear - Hoff; lia | clear - Hwn; lia | clear - Rlf0 Rpl Rpt0 CP0; lia | clear - Hlen; lia]).
    pose proof (is6_offset_h _ _ _ _ Msc) as C96. pose proof (is6_length_h _ _ _ _ Msc) as C92.
    pose proof (is6_whave_h _ _ _ _ Msc) as C64. pose proof (is6_wnext_h _ _ _ _ Msc) as C68. pose proof (is6_wsize_h _ _ _ _ Msc) as C60.
    pose proof (is6_window _ _ _ _ Msc) as C72. cbn [q_window] in C72.
    pose proof (is6_sane_h _ _ _ _ Msc) as C7144. rewrite Hsane in C7144.
    open_frame Mfr.
    destruct (Z.eqb_spec (ir_left r) 0) as [L0|L0]; [exfalso; clear - L0 HL0; lia|].
    unfold msel.
    destruct (Z.ltb_spec (ir_out r - ir_left r) (is_offset s)) as [LT|GE]; [| exfalso; clear - GE HLT; lia].
       
      set (cw := is_offset s - (ir_out r - ir_left r)) in *.
      assert (Hcw : 1 <= cw <= 32768) by (subst cw; clear - LT Hcp Hoff; lia).
      destruct (Z.ltb_spec (is_whave s) cw) as [BW|BW]; [exfalso; clear - BW HBW; lia|].
       
      assert (Ews : is_wsize s = cv_WN v) by (destruct Hws as [W0|W1]; [exfalso; rewrite W0 in Hwh; clear - Hwh BW Hcw; lia| exact W1]).
      assert (EWN : 0 < cv_WN v) by (clear - Ews Hwh BW Hcw; lia).
      rewrite Ews in C60. rewrite Ews.
      assert (HWB : 0 < cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ cv_WN v <= 2 ^ 23)
        by (destruct CWB as (W0 & W1 & [[Z1 _] | (W3 & W2 & _)]); [exfalso; clear - Z1 EWN; lia | clear - W1 W2 W3; lia]).
       
      assert (WIN : forall (i copy : Z) R1,
        0 <= i -> 1 <= copy <= is_length s -> i + copy <= cv_WN v ->
        msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom)
               (mkst R1 (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x2244))) (wbytes (wbytes M (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r - mclamp r copy))) (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - mclamp r copy))) s6u_rom) ->
        (forall rg, reg_in rg [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R1 rg = getr R rg) ->
        getr R1 11 = zw (cv_WB v + i) -> getr R1 13 = zw (cv_WB v + i) -> getr R1 12 = zw (mclamp r copy) -> getr R1 14 = zw (cv_P0 v + ir_put r) ->
        exists R' M' pc',
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
          /\ arm_post v (mkW s c r) M
               (let '(ob, put', _, _) := match_copy (is_window s) (ic_outbuf c, ir_put r, FWin i, mclamp r copy) in
                ARun tt (mkW (if is_length s - mclamp r copy =? 0 then iset_mode (iset_length s (is_length s - mclamp r copy)) LEN else iset_length s (is_length s - mclamp r copy))
                             (icset_outbuf c ob) (irset_put (irset_left r (ir_left r - mclamp r copy)) put'))) R' M' pc').
      { intros i copy R1 Hi Hcopy Hic Hms1 Hfr1 A11 A13 A12 A14.
        assert (Hcpy : 1 <= mclamp r copy <= is_length s /\ mclamp r copy <= ir_left r /\ mclamp r copy <= copy)
          by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) copy) as [Q|Q]; clear - L0 Hcopy Rlf0 Q; lia).
        pose proof (match_tail v C s c r R M R1 (FWin i) (mclamp r copy) Hmode (proj1 Hcpy) (proj1 (proj2 Hcpy)) (proj2 Hlen) HM HRC HX HF HV RI CI Hwl Hwb
                      ltac:(cbn; clear - Hi Hic Hcpy; lia) Hfr1 A11 A13 A12 A14) as T.
        cbv zeta in T. destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin i, mclamp r copy)) as [[[ob put'] fr'] c'].
        destruct T as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] | exact HPOST]. }
      destruct (Z.ltb_spec (is_wnext s) cw) as [NW_WR|NW_WR]; [| exfalso; clear - NW_WR HWR; subst cw; lia].
        set (c2 := cw - is_wnext s) in *.
        assert (Hc2 : 1 <= c2 <= 32768 /\ c2 <= cw /\ c2 <= cv_WN v) by (subst c2; clear - NW_WR Hcw Hwn Hwh BW Ews; lia).
        cbv beta iota.
        destruct (Z_lt_le_dec c2 (is_length s)) as [CL1|CL1]; [ exfalso; clear - CL1 HSEL; try subst c2; try subst cw; lia | ].
        * replace (if is_length s <? c2 then is_length s else c2) with (is_length s) by (destruct (Z.ltb_spec (is_length s) c2); lia).
          destruct (Z_lt_le_dec (is_length s) (ir_left r)) as [CL2|CL2].
          -- idtac.
          arm_open ilMS 50%nat [false; false; true; false; true; false; false; true] [RVal (EVar 39%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 50%nat); RVal (EVar 49%nat); RVal (EVar 48%nat)] (@nil (Z * expr)) [(45%nat, 32769); (46%nat, 8388609); (47%nat, 8388609); (48%nat, 259); (49%nat, 2 ^ 63); (50%nat, 8388609)] v r [is_offset s; is_whave s; is_wnext s; is_length s; cv_WB v; cv_WN v] NoVals F0
            (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          5: try arm_side. 4: try arm_side. 3: try arm_side. 2: try arm_side. 1: try arm_side.
          all: try ub_ptr_side.
          symex_reg HR1 (11%bv : reg) as B11. symex_reg HR1 (13%bv : reg) as B13. symex_reg HR1 (12%bv : reg) as B12. symex_reg HR1 (14%bv : reg) as B14.
          apply (WIN (cv_WN v - c2) (is_length s) R1); [clear - Hc2 Hcw NW_WR Hwn Hwh Ews; lia | clear - Hlen Hc2 Hcw CL1; lia | clear - Hc2 Hcw NW_WR Hwn Hwh Ews CL1 Hlen; lia
            | replace (mclamp r (is_length s)) with (is_length s) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia);
              replace (is_length s - (is_length s)) with 0 by lia; rewrite <- (szwrap32_small (ir_left r - (is_length s))) by (clear - CL2 Rlf0 Rpl Rpt0 CP0 Hlen Hc2 Hcw CL1 L0; lia); first [ by_run Hms1 | match goal with |- ?G => idtac "W3RUN" G end; match type of Hms1 with ?T => idtac "HMS" T end ]
            | fr_weak Hfr1
            | rewrite B11; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B13; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | replace (mclamp r (is_length s)) with (is_length s) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia); rewrite B12; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B14; f_equal; lia ].
          -- idtac.
          arm_open ilMS 50%nat [false; false; true; false; true; false; false; false] [RVal (EVar 39%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 50%nat); RVal (EVar 49%nat); RVal (EVar 48%nat)] (@nil (Z * expr)) [(45%nat, 32769); (46%nat, 8388609); (47%nat, 8388609); (48%nat, 259); (49%nat, 2 ^ 63); (50%nat, 8388609)] v r [is_offset s; is_whave s; is_wnext s; is_length s; cv_WB v; cv_WN v] NoVals F0
            (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) R1 HR1 Hfr1 Hms1. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
          5: try arm_side. 4: try arm_side. 3: try arm_side. 2: try arm_side. 1: try arm_side.
          all: try ub_ptr_side.
          symex_reg HR1 (11%bv : reg) as B11. symex_reg HR1 (13%bv : reg) as B13. symex_reg HR1 (12%bv : reg) as B12. symex_reg HR1 (14%bv : reg) as B14.
          apply (WIN (cv_WN v - c2) (is_length s) R1); [clear - Hc2 Hcw NW_WR Hwn Hwh Ews; lia | clear - Hlen Hc2 Hcw CL1; lia | clear - Hc2 Hcw NW_WR Hwn Hwh Ews CL1 Hlen; lia
            | replace (mclamp r (is_length s)) with (ir_left r) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia);
              rewrite <- (le4_szwrap (is_length s - (ir_left r))); replace (ir_left r - (ir_left r)) with 0 by lia; first [ by_run Hms1 | match goal with |- ?G => idtac "W4RUN" G end; match type of Hms1 with ?T => idtac "HMS" T end ]
            | fr_weak Hfr1
            | rewrite B11; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B13; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | replace (mclamp r (is_length s)) with (ir_left r) by (unfold mclamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia); rewrite B12; f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
            | rewrite B14; f_equal; lia ].
  Qed.

  Lemma match_win_wrap : forall s c r R M,
    is_mode s = MATCH ->
    ENTRY v (mkW s c r) R M -> match_facts v s c r ->
    ir_left r <> 0 -> ir_out r - ir_left r < is_offset s -> is_offset s - (ir_out r - ir_left r) <= is_whave s ->
    is_wnext s < is_offset s - (ir_out r - ir_left r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrUS.f_inflate + 0x213c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_MATCH ivar_16 (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HE HP HL0 HLT HBW HWR.
    destruct (Z_lt_le_dec (is_offset s - (ir_out r - ir_left r) - is_wnext s) (is_length s)) as [HSEL|HSEL].
    - exact (match_win_wrap_lo s c r R M Hmode HE HP HL0 HLT HBW HWR HSEL).
    - exact (match_win_wrap_hi s c r R M Hmode HE HP HL0 HLT HBW HWR HSEL).
  Qed.
End MatchWinWrap.
End FXG.
