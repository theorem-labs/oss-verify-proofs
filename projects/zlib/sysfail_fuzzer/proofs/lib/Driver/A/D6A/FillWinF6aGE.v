(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FillWinF6aGE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/FillWin6uD.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6aE FillWin6aAE FillWinF6aCE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FillWinF6aPE FillWinF6aBE FillWinF6aSE FillWinF6aRE FillWinF6aFE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aKE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_true_InA : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseA : forall (r : reg) l1 l2,
  reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.


Definition fw_clobA : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_preE s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aAE.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aAE.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aAE.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aAE.LREGSA S sp).
Definition LREGSB (R : bvmap 5 word) : Prop :=
  getr R 2 = zw (sp + -320) /\ getr R 9 = zw (S + 180)
  /\ getr R 18 = zw 2147450880 /\ getr R 19 = zw (S + 172) /\ getr R 20 = zw (S + 5932)
  /\ getr R 23 = zw (S + 80) /\ getr R 24 = zw ((S + 96) / 2 ^ 3 + 2147450880)
  /\ getr R 25 = zw S /\ getr R 26 = zw (S + 88) /\ getr R 27 = zw (S + 128)
  /\ getr R 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 30 = zw (S + 120) /\ getr R 31 = zw (S + 112).
Local Abbreviation FWX := (FillWin6aAE.FWX S sp).
Local Abbreviation BSI := FillWin6uA.BSI.
Local Abbreviation moreof := (FillWinF6aBE.moreof ds).

Local Abbreviation pro_runA :=
  (FillWinF6aPE.pro_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM HLFimg).
Local Abbreviation h_noslideA :=
  (FillWinF6aBE.h_noslideA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM HLFimg).
Local Abbreviation slide_runA :=
  (FillWinF6aSE.slide_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY HLFimg).
Local Abbreviation rb_exitA := (FillWinF6aCE.rb_exitA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg).
Local Abbreviation hw_runA :=
  (FillWinF6aFE.hw_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMSET HLFimg).
Local Abbreviation epiA := (FillWinF6aFE.epiA mem S sp p zp ds ra regs0 ROM RNG Hret HFW HF HD2 PV2 HAM).

Local Ltac open_fw := open_fwpreE HFW; unfold FW_STK in *.

Lemma read_buf_bsA : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsA : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  lazymatch goal with |- context [fill_window_insert n ?s2 (str + 1)] =>
    destruct (IH s2 (str + 1)) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsA : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsA n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fill_window_body_BSIA : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold FillWin6uA.BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    {
      subst s7. unfold fw_slide. cbv zeta. unfold slide_hash, set_slid. dsred. destruct (_ <? _); dsred; lia. }
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bsA s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bsA s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

Lemma fill_window_high_wfA : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bsA : forall s,
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.



Lemma avail0_of : forall s, fw_wf ws hs s -> cs_input (ds_strm s) = cs_input (ds_strm ds) -> cs_avail_in (ds_strm s) = 0.
Proof.
  intros s HW Ein. open_fw.
  pose proof (wf_ni _ _ _ HW) as N0. pose proof (wf_ai _ _ _ HW) as A0. pose proof (wf_inlen _ _ _ HW) as L0.
  rewrite Ein in L0. clear - N0 A0 L0 LIL. lia.
Qed.

 
Lemma body_brk : forall s, fw_wf ws hs s -> CSTL s -> ds_lookahead s < MIN_LOOKAHEAD -> snd (fill_window_body s ws) = true.
Proof.
  intros s HW HK Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aBE.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) ltac:(rewrite Hmore; unfold FillWinF6aBE.moreof; lia))
      as (HW7 & (KI7 & _) & _).
    cbv beta iota zeta. rewrite (avail0_of _ HW7 (eq_trans KI7 Kin)). reflexivity.
  - cbv beta iota zeta. rewrite (avail0_of s HW Kin). reflexivity.
Qed.

Lemma body_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R (if brk then ((waddr! (AddrAS.f_fill_window + 0x920)) : word)
                          else ((waddr! (AddrAS.f_fill_window + 0x77c)) : word)) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ FWX m'
    /\ (if brk then LREGSA R else LREGSB R /\ getr R 12 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aBE.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - destruct (slide_runA regs m s HRI HW HK HL ltac:(lia))
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & A8 & A22 & Hfr1).
    cbv zeta in HRI1, HK1.
    set (s7 := slide_hash (FillWin6aAE.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWinF6aBE.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6aAE.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWinF6aBE.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWinF6aBE.moreof; rewrite wrap32_id by lia; lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + destruct (rb_exitA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A8 ltac:(unfold FillWinF6aBE.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + exfalso. exact (A0 (avail0_of s7 HW7 (eq_trans (proj1 HC7) Kin))).
  - destruct (h_noslideA regs m s HRI HW HK HL ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HX1 & HL1 & A8 & A22 & Hfr1).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + destruct (rb_exitA R1 m1 s (moreof s) HRI1 HW HK HL1 A8 ltac:(unfold FillWinF6aBE.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + exfalso. exact (A0 (avail0_of s HW Kin)).
Qed.

Lemma loop_runA : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrAS.f_fill_window + 0x920)) : word) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ BSI s' /\ FWX m' /\ LREGSA R
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runA regs m s HRI HW HK HL HBS Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIA s HW Hlook HBS) as HBB.
  pose proof (body_brk s HW HK Hlook) as Hbrk.
  destruct (fill_window_body s ws) as [s1 brk].
  cbn [snd] in Hbrk.
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HX1|]. split; [exact HL1 | exact Hfr1].
  - exfalso. discriminate Hbrk.
Qed.

Theorem fill_window_correctA :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', mstepsF s6a_segs RNG (mkst regs0 ((waddr! AddrAS.f_fill_window) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r fw_clobA = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  intros H1 H2 H10 HBS. pose proof (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. pose proof (fp_lookE _ _ _ _ _ _ _ _ _ _ _ HFW) as Hlook.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (pro_runA H1 H2 H10) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hfr1).
  destruct (loop_runA 263%nat R1 m1 ds HRI1 HW HK1 HL1 HBS Hlook
              ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HW2 & HB2 & HX2 & HL2 & Hfr2).
  destruct (hw_runA R2 m2 _ HRI2 HW2 HK2 HX2 HL2) as (R3 & m3 & Hms3 & HRI3 & B2 & Hfr3).
  destruct (epiA R3 m3 _ HRI3 B2)
    as (R4 & Hms4 & C2 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & Hfr4).
  exists R4, m3.
  split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [exact C2|].
  split.
  { intros r Hr.
    destruct (reg_in r FillWinF6aFE.restoredA) eqn:E.
    - apply reg_in_true_InA in E. cbn [In FillWinF6aFE.restoredA] in E.
      destruct E as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]];
        first [ rewrite C1; symmetry; exact H1 | rewrite C2; symmetry; exact H2 | assumption ].
    - pose proof (reg_in_app_falseA r fw_clobA FillWinF6aFE.restoredA Hr E) as Hbig.
      rewrite (Hfr4 r E).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hbig]; reflexivity. }
  destruct HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & _ & _ & Hag3 & Hgr3 & Hrom3).
  unfold fill_window. cbv zeta.
  split; [exact Hz3|].
  split; [apply fill_window_high_wfA; exact HW2|].
  split.
  { revert HK2. unfold FillWin6aAE.CSTL, fill_window_high. cbv zeta.
    destruct (_ <? _); [|tauto]. destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto|].
    destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto | tauto]. }
  split.
  { unfold FillWin6uA.BSI in *. destruct (fill_window_high_bsA (fill_window_loop 263 ds ws)) as [E1 E2].
    rewrite E1, E2. exact HB2. }
  split; [exact Hag3|]. split; [exact Hgr3 | exact Hrom3].
Qed.

End Walk.
End FXG.
