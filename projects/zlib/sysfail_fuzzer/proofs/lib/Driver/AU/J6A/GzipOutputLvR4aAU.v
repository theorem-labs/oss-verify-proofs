(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputFrameFootprintAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputLvR1aAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section LvR4.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

   
  Definition retvA (r : iregs) : Z :=
    if (((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
       && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

   
  

  Lemma lv_T6A : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (rtw : Z) (R : bvmap 5 word)
                        (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rtw)) M ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r <= NI -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret r < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret r) ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (retvA r) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 12; 26]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G17 G19 G26.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & _).
    pose proof (ia_sep_facts v C) as (_ & _ & _ & _ & _ & _ & Fa1 & Fa2 & Fa3 & Csp & _).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r ir_out irset_ret] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r ir_left irset_ret] in C496.
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (G26' : getr R 26 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact G26).
    assert (Ebuf : bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)
                   = ((((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
                      && (ir_ret r =? Z_OK))).
    {  
      assert (EW : (wrap32 (NI - 4 - ir_have r) =? 0) = (NI - 4 - ir_have r =? 0)).
      { rewrite wrap32_mod.
        destruct (Z.eqb_spec ((NI - 4 - ir_have r) mod 2 ^ 32) 0) as [E|E];
          destruct (Z.eqb_spec (NI - 4 - ir_have r) 0) as [E'|E']; try reflexivity; exfalso;
          [apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity]. }
      unfold bufc, Z_FINISH, Z_OK. rewrite EW.
      destruct (Z.eqb_spec (NI - 4) (ir_have r)); destruct (Z.eqb_spec (NI - 4 - ir_have r) 0); try lia;
      destruct (Z.eqb_spec (ir_out r) (ir_left r)); destruct (Z.eqb_spec (ir_out r - ir_left r) 0); try lia;
      destruct (Z.eqb_spec (ir_ret r mod 2 ^ 64) 0) as [E|E]; destruct (Z.eqb_spec (ir_ret r) 0) as [E'|E'];
      try reflexivity; exfalso;
      first [ apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity ]. }
    destruct (bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)) eqn:B.
    -  
      destruct (ia_lv6_buf M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G17 G19 G26' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) C424 C496 Rf B) as (R' & MS & B26 & Fr).
      exists R'. split; [exact MS|]. split; [|exact Fr].
      rewrite B26. unfold retvA. rewrite <- Ebuf. reflexivity.
    - destruct (ia_lv6_keep M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G17 G19 G26' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) C424 C496 Rf B) as (R' & MS & Fr).
      exists R'. split; [exact MS|]. split; [|intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
      rewrite (Fr 26%bv eq_refl). unfold retvA. rewrite <- Ebuf. exact G26.
  Qed.

   
  

  Lemma lv_T6okA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (rtw : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret r rtw)) M ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r <= NI -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret r < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret r) ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (retvA r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G10 G21 G19 G26.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK. pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
     
    destruct (ia_lv6_ok M R FA S FK (ir_have r) 0 RNG G9 G10 G21 ltac:(lia) ltac:(lia) CFK ltac:(lia)
                ltac:(lia) ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                (la_map_S _ _ _ HM) Rf Rs Rsh eq_refl) as (R1 & MS1 & B1 & B17 & Fr1).
    destruct (lv_T6A RNG s c r rtw R1 M C FP HM Hlo Hout Hhv Hret ltac:(rewrite (Fr1 9%bv eq_refl); exact G9)
                B17 ltac:(rewrite (Fr1 19%bv eq_refl); exact G19)
                ltac:(rewrite (Fr1 26%bv eq_refl); exact G26)) as (R2 & MS2 & B26 & Fr2).
    exists R2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact B26|]. split; [rewrite (Fr2 1%bv eq_refl); exact B1|].
    intros q Hq. rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
    apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

   
  Lemma lv_T6fA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                         (M : word -> option byte) (rv : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r < 2 ^ 31 ->
    0 <= rv < 2 ^ 64 -> rv <> 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv6a.lv6_E) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM) c r) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_MEM_ERROR /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rv C FP HM Hput Hhv Hrv Hrv0 G9 G10 G21.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv6_fail M R FA S FK (ir_have r) rv RNG G9 G10 G21 ltac:(lia) ltac:(lia) CFK Hhv Hrv
                ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                (la_map_S _ _ _ HM) Rf Rs Rsh Hrv0)
      as (R' & MS & B26 & B1 & B17 & Fr).
    exists R'. split; [exact MS|].
    split; [exact (lmemA_upd_mode v (mkW s c r) M MEM C HM ltac:(cbn [w_r]; exact Hput))|].
    split; [rewrite B26; reflexivity|]. split; [exact B1 | exact Fr].
  Qed.
End LvR4.
End FXG.
