(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipOutputLvR3aAU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/Infl6B.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Infl6B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv4a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputFrameFootprintAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR1aAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma icset_data_type_fieldsA : forall c m,
  ic_next_in (icset_data_type c m) = ic_next_in c /\ ic_avail_in (icset_data_type c m) = ic_avail_in c
  /\ ic_next_out (icset_data_type c m) = ic_next_out c /\ ic_avail_out (icset_data_type c m) = ic_avail_out c
  /\ ic_input (icset_data_type c m) = ic_input c /\ ic_outbuf (icset_data_type c m) = ic_outbuf c
  /\ ic_total_in (icset_data_type c m) = ic_total_in c /\ ic_total_out (icset_data_type c m) = ic_total_out c
  /\ ic_msg (icset_data_type c m) = ic_msg c /\ ic_adler (icset_data_type c m) = ic_adler c
  /\ ic_data_type (icset_data_type c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section LvR3.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Definition needvA (s : inflate_state) (r : iregs) : bool :=
    negb (is_wsize s =? 0)
    || (negb (ir_out r - ir_left r =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

   
  

  Lemma lv_T4A : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                        (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r <= NO ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_bits s < 64 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_last s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
    exists R' bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv2a.lv2_K) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv4a.lv4_D) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 88)) bs) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ bs = Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icset_data_type c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s)) r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 88)) bs)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 72) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 19]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M C FP HM Hput Hb Hl Hm G9 G18 G25.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_bits _ _ _ _ _ _ _ Sc) as CB. pose proof (isl_mode _ _ _ _ _ _ _ Sc) as CM.
    pose proof (isl_last _ _ _ _ _ _ _ Sc) as CL0.
    assert (CL : cell s6a_segs M (S + 12) 4 (is_last s mod 2 ^ 32)).
    { eapply cell_mod; [exact CL0 | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
     
    destruct (ia_lv4_dt M R FA ZP S (is_bits s) (is_last s mod 2 ^ 32) (is_mode s) flush RNG G9 G18 G25
                ltac:(lia) ltac:(lia) ltac:(lia) Hb ltac:(apply Z.mod_pos_bound; lia) Hm ltac:(lia) ltac:(lia) ltac:(lia)
                DZS AmF Am_Z Am_S ZZ ZS
                ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                CB CL CM (la_map_Z _ _ _ HM) Rf Rz Rs Rzsh Rsh)
      as (R' & dt & MS & Edt & B10 & B12 & B19 & Fr).
    assert (Edt' : dt = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s).
    { rewrite Edt. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv. f_equal. f_equal. f_equal.
      destruct (Z.eqb_spec (is_last s mod 2 ^ 32) 0) as [E|E]; destruct (Z.eqb_spec (is_last s) 0) as [E'|E'];
        try reflexivity; exfalso.
      - apply E'. pose proof (Z.mod_pos_bound (is_last s) (2 ^ 32) ltac:(lia)). Z.div_mod_to_equations. lia.
      - apply E. rewrite E'. reflexivity. }
    rewrite Edt' in MS. clear Edt.
    exists R', (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s)). split; [exact MS|]. split; [reflexivity|].
    split.
    { pose proof (icset_data_type_fieldsA c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      pose proof (la_zs _ _ _ HM) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
      cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
      assert (HZ : izsA v (wbytes M (zw (ZP + 88)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s))) (icset_data_type c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s))).
      { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
        split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
        split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
        split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
        split; [cwo; exact Y96 | apply cell_write_same; [lia | cbn; lia]]. }
      pose proof (lmemA_zw v (mkW s c r) (icset_data_type c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s)) M (wbytes M (zw (ZP + 88)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Infl6B.dtv s))) C HM
                    ltac:(intros x Hx; rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia); reflexivity)
                    ltac:(intros x Hx; apply wbytes_grows; exact Hx) ltac:(cbn [w_r]; exact Hput)
                    ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K.
      cbn [wset_c w_s w_r] in K. exact K. }
    split; [exact B10|]. split; [exact B12|]. split; [exact B19 | exact Fr].
  Qed.

   
  

  Lemma lv_T5A : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                        (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r <= NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 72) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) ->
    (needvA s r = true ->
       exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_updatewindow) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_RU /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r)
         /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 21]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q))
    /\ (needvA s r = false ->
       exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
         /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)).
  Proof using.
    intros RNG s c r R M C FP HM Hput Hno Hlo Hout Hws Hm Hhv G9 G18 G25 G10 G12 G19 G26 G17.
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (isl_wsize _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as CWS.
    pose proof (la_zs _ _ _ HM) as (_ & _ & _ & Y24 & _). cbn [w_c] in Y24. rewrite Hno in Y24.
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    assert (C416 : cell s6a_segs M (FA + 416) 8 (shadow_of (ZP + 24))) by (fs Fsl).
     
    pose proof (ia_lv5_callw M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush
                  (ir_have r) RNG
                  G9 G18 G25 G10 G12 G19 G26 G17 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) Hhv ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lw.
    pose proof (ia_lv5_skipo M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G10 G12 G19 G26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lo.
    pose proof (ia_lv5_skipm M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G10 G12 G19 G26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lm.
    pose proof (ia_lv5_callf M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush
                  (ir_have r) RNG
                  G9 G18 G25 G10 G12 G19 G26 G17 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) Hhv ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lf.
    pose proof (ia_lv5_callm M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush
                  (ir_have r) RNG
                  G9 G18 G25 G10 G12 G19 G26 G17 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) Hhv ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lcm.
    pose proof (ia_lv5_skipc M R FA ZP S (P0 + ir_put r) (ir_left r) (ir_out r) (is_wsize s) (is_mode s) flush RNG
                  G9 G18 G25 G10 G12 G19 G26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  Hws Hm ltac:(lia) ltac:(lia) ltac:(lia) DZS AmF Am_Z Am_S ZZ CWS C416 C424 C496 Y24 Rf Rz Rs Rzsh) as Lc.
    unfold lv5_call_post in Lw, Lf, Lcm.
    unfold needvA, BAD, CHECK, Z_FINISH.
    destruct (Z.eqb_spec (is_wsize s) 0) as [W|W]; cbn [negb orb].
    - destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [O|O]; cbn [negb andb].
      + split; [intros Hc; discriminate Hc|]. intros _. destruct (Lo W ltac:(lia)) as (R' & MS & Fr).
        exists R'. split; [exact MS | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
      + destruct (Z.ltb_spec (is_mode s) 16209) as [B|B]; cbn [andb].
        * destruct (Z.eqb_spec flush 4) as [F|F]; cbn [negb orb].
          -- destruct (Z.ltb_spec (is_mode s) 16206) as [K|K]; cbn [orb].
             ++ split; [| intros Hc; discriminate Hc]. intros _. exact (Lcm W ltac:(lia) ltac:(lia) F).
             ++ split; [intros Hc; discriminate Hc|]. intros _. exact (Lc W ltac:(lia) ltac:(lia) F).
          -- rewrite orb_true_r. split; [| intros Hc; discriminate Hc]. intros _. exact (Lf W ltac:(lia) ltac:(lia) F).
        * split; [intros Hc; discriminate Hc|]. intros _. destruct (Lm W ltac:(lia) ltac:(lia)) as (R' & MS & Fr).
          exists R'. split; [exact MS | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
    - split; [| intros Hc; discriminate Hc]. intros _. exact (Lw W).
  Qed.
End LvR3.
End FXG.
