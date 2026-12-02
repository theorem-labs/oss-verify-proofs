(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 b9fe353f09273973f41f201118f4ce1f *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 22: the pkzip phase as one lemma (+0x318 ..
   +0x334): while heap_len < 2 a forced node (BtA_2's blocks) against the model's build_tree_loop2 (U's BuildTree6u_2
   L2); U's BuildTree6u_2c.c_phase. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation PKREGS := (BtA_2.PKREGS S sa t).
Local Abbreviation DREGS := (BtA_3.DREGS S sa t).

(* the registers the phase may change: c_dispA's, the set-up's and the iteration's *)
Definition CLOBPK : list reg := [5; 6; 7; 10; 12; 13; 14; 19; 21; 22; 27; 31]%bv.

Local Ltac fw Hfr := let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity.

(* the d phase's registers when heap_len >= 2 at once: c_dispA set x12 *)
Lemma dregs_disp : forall R regs hl mc FBa, getr R 12 = zw hl -> L1REGS regs E mc -> P2REGS regs FBa ->
  (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r) -> DREGS R hl mc FBa.
Proof.
  intros R regs hl mc FBa P12 (P5 & P6 & P7 & P31 & _ & P27 & P19 & P13 & P11 & P28 & P26 & P15)
         (Q9 & Q18 & Q16 & Q20 & Q24 & Q30 & Q25 & Q29) Hf.
  unfold BtA_3.DREGS. repeat split; first [exact P12 | rewrite Hf by reflexivity; assumption].
Qed.

(* ... and after the forced nodes: the iteration's PKREGS, max_code in x27, the rest from the phase's entry *)
Lemma dregs_pk : forall R regs hl mc mc0 FBa, PKREGS R hl mc -> getr R 27 = zw mc -> L1REGS regs E mc0 ->
  P2REGS regs FBa -> (forall r : reg, reg_in r CLOBPK = false -> getr R r = getr regs r) -> DREGS R hl mc FBa.
Proof.
  intros R regs hl mc mc0 FBa (K12 & K21 & K13 & K14 & K6 & K7 & K31 & K19 & K11 & K28 & K26 & K18 & K16 & K20 & K9)
         K27 (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15)
         (Q9 & Q18 & Q16 & Q20 & Q24 & Q30 & Q25 & Q29) Hf.
  unfold BtA_3.DREGS. repeat split; first [assumption | rewrite Hf by reflexivity; assumption].
Qed.

Lemma pk_phaseA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * BtA_2.slenA t)) ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (shadow_of AddrA.d__dist_code) 425 ->
  0 <= HL <= E -> (mc = -1 /\ HL = 0 \/ 0 <= mc < E /\ 1 <= HL) ->
  arr_len FC = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  L1REGS regs E mc -> P2REGS regs FBa ->
  exists R m' FC2 HP2 HL2 DP2 OL2 SL2 mc2,
    BuildTree6u_2.L2 t (U FC DL HP HL HM DP BC OL SL MC) mc = (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC, mc2)
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x318)) : word) m s6a_rom)
               (mkst R ((waddr! (AddrA.f_build_tree + 0x334)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC)
    /\ DREGS R HL2 mc2 FBa
    /\ 2 <= HL2 <= E /\ 0 <= mc2 < E
    /\ arr_len FC2 = tsize t /\ arr_len HP2 = 573 /\ arr_len DP2 = 573
    /\ 0 <= OL2 < 2 ^ 64 /\ 0 <= SL2 < 2 ^ 64
    /\ (forall r : reg, reg_in r CLOBPK = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa HC HZ HLOC HZT HRI HRT Hhl Hinv LFC LHP LDP ROL RSL
         HR0 HP0.
  pose proof (BuildTree6u_1.elems_range t) as He. pose proof (BuildTree6u_1.tsize_elems t) as Hte.
  assert (W64 : forall z, 0 <= wrap64 z < 2 ^ 64) by (intros z; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
  assert (FRT : forall (R1 R2 : bvmap 5 word) rs,
            (forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr rs r) ->
            (forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr R1 r) ->
            forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr rs r).
  { intros R1 R2 rs H1 H2 r Hr. rewrite (H2 r Hr). exact (H1 r Hr). }
  destruct (BtA_2.c_dispA F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC mc
              HC HZ ltac:(lia) HR0) as (R0 & Hms0 & P12 & Hfr0).
  destruct (Z.ltb_spec HL 2) as [Chl|Chl].
  2: { (* heap_len >= 2 already: straight to the d phase *)
    replace (HL <? 2) with false in Hms0 by (symmetry; apply Z.ltb_ge; lia).
    exists R0, m, FC, HP, HL, DP, OL, SL, mc.
    split; [apply (BuildTree6u_2.L2_ge2 S); lia|].
    split; [exact Hms0|]. split; [exact HC|].
    split; [exact (dregs_disp R0 regs HL mc FBa P12 HR0 HP0 Hfr0)|].
    split; [lia|]. split; [lia|]. split; [exact LFC|]. split; [exact LHP|]. split; [exact LDP|].
    split; [exact ROL|]. split; [exact RSL|]. fw Hfr0. }
  destruct (BtA_2.c_setupA F mem0 mem S p PBL ds ra sp sa t RNG HH R0 regs m1 m _ Fv FBa HL mc
              HC HLOC P12 HR0 HP0 Hfr0) as (R1 & Hms1 & HK1 & Hfr1).
  assert (F01 : forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr regs r)
    by (apply (FRT R0 R1 regs); [fw Hfr0 | fw Hfr1]).
  assert (M01 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x318)) : word) m s6a_rom)
                  (mkst R1 ((waddr! (AddrA.f_build_tree + 0x13b4)) : word) m s6a_rom)).
  { eapply mstepsF_trans; [|exact Hms1]. replace (HL <? 2) with true in Hms0 by (symmetry; apply Z.ltb_lt; lia).
    exact Hms0. }
  clear Hms0 Hms1 Hfr0 Hfr1.
  destruct (Z.eq_dec HL 1) as [Chl1|Chl1].
  - (* heap_len = 1: one forced node *)
    subst HL. assert (Hmc : 0 <= mc < E) by lia.
    rewrite (BuildTree6u_2.L2_hl1 S ds t DL HM BC MC). unfold BuildTree6u_2.l2node.
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m FC DL HP 1 HM DP BC OL SL MC mc
                HC HZ ltac:(lia) ltac:(lia) HK1) as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (Z.ltb_spec mc 2) as [Cm|Cm].
    + replace (mc <? 2) with true in HC2, HI2 |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m2 FC DL (arr_set HP (1 + 1) (mc + 1)) 1 HM
                  DP BC OL SL MC (mc + 1) (mc + 1) HC2 HZ ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m1 m3 _ DL _ 1 HM _ BC OL SL MC (mc + 1) (mc + 1)
                  Fv FBa HC3 HZ HLOC HZT HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H27 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(BuildTree6u_2.stree_Len_dl t).
      eexists R4, m4, _, _, 2, _, _, _, (mc + 1). split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 (mc + 1) mc FBa HK4 H27 HR0 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
    + replace (mc <? 2) with false in HC2, HI2 |- * by (symmetry; apply Z.ltb_ge; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m2 FC DL (arr_set HP (1 + 1) 0) 1 HM
                  DP BC OL SL MC 0 mc HC2 HZ ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m1 m3 _ DL _ 1 HM _ BC OL SL MC 0 mc
                  Fv FBa HC3 HZ HLOC HZT HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H27 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(BuildTree6u_2.stree_Len_dl t).
      eexists R4, m4, _, _, 2, _, _, _, mc. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 mc mc FBa HK4 H27 HR0 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
  - (* heap_len = 0: two forced nodes, 0 and 1 *)
    assert (HL = 0) by lia. subst HL. assert (mc = -1) by lia. subst mc.
    rewrite (BuildTree6u_2.L2_hl0 S ds t DL HM BC MC).
    destruct (BtA_2.c_i1nA F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m FC DL HP HM DP BC OL SL MC HC HZ HK1)
      as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m2 FC DL (arr_set HP 1 0) 0 HM
                DP BC OL SL MC 0 0 HC2 HZ ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
      as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m1 m3 _ DL _ 0 HM _ BC OL SL MC 0 0
                Fv FBa HC3 HZ HLOC HZT HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
      as (R4 & m4 & Hms4 & HC4 & HK4 & H27 & Hfr4).
    change (0 + 1 <? 2) with true in Hms4. cbv iota in Hms4.
    assert (RSL1 : 0 <= (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) 0) else SL) < 2 ^ 64)
      by (destruct (stree_has t); [apply W64 | exact RSL]).
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R4 m1 m4 _ DL _ 1 HM _ BC _ _ MC 0
                HC4 HZ ltac:(lia) ltac:(lia) HK4) as (R5 & m5 & Hms5 & HC5 & HI5 & Hfr5).
    change (0 <? 2) with true in HC5, HI5. cbv iota in HC5, HI5. change (0 + 1) with 1 in HC5, HI5.
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R5 m1 m5 _ DL _ 1 HM
                _ BC _ _ MC 1 1 HC5 HZ ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite arr_len_set; exact LFC)
                ltac:(rewrite arr_len_set; exact LDP) HI5)
      as (R6 & m6 & Hms6 & HC6 & HJ6 & Hfr6).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R6 m1 m6 _ DL _ 1 HM _ BC _ _ MC 1 1
                Fv FBa HC6 HZ HLOC HZT HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) (W64 _) RSL1 HJ6)
      as (R7 & m7 & Hms7 & HC7 & HK7 & H27' & Hfr7).
    change (1 + 1 <? 2) with false in Hms7. cbv iota in Hms7. change (1 + 1) with 2 in HC7, HK7.
    rewrite ?(BuildTree6u_2.stree_Len_dl t).
    eexists R7, m7, _, _, 2, _, _, _, 1. split; [reflexivity|].
    split.
    { eapply mstepsF_trans; [exact M01|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
      exact Hms7. }
    split; [exact HC7|].
    assert (F07 : forall r : reg, reg_in r CLOBPK = false -> getr R7 r = getr regs r).
    { apply (FRT R6 R7 regs); [|fw Hfr7]. apply (FRT R5 R6 regs); [|fw Hfr6]. apply (FRT R4 R5 regs); [|fw Hfr5].
      apply (FRT R3 R4 regs); [|fw Hfr4]. apply (FRT R2 R3 regs); [|fw Hfr3]. apply (FRT R1 R2 regs); [exact F01 | fw Hfr2]. }
    split; [exact (dregs_pk R7 regs 2 1 (-1) FBa HK7 H27' HR0 HP0 F07)|].
    split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
    split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL1]|].
    exact F07.
Qed.

End Walk.
End FXG.
