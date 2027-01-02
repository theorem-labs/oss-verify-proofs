(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word) (sp sa : Z).
Variable (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.tree_id).
Variable (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p).
Local Abbreviation T := (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff t).
Local Abbreviation E := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.sd_elems t).
Local Abbreviation U := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.BuildTreeModel.bt_upd ds t).

Hypothesis HH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.L1REGS S sa t).
Local Abbreviation P2REGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.P2REGS S t).
Local Abbreviation LOC2 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.LOC2 S sa t).
Local Abbreviation PKREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.PKREGS S sa t).
Local Abbreviation DREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_3.DREGS S sa t).



Definition CLOBPK : list reg := [5; 6; 7; 10; 11; 12; 14; 15; 16; 17; 18; 19; 21; 22; 23; 28; 29; 30; 31]%bv.

Local Ltac fw Hfr := let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in_sub; [|exact Hr]; reflexivity.

 
Lemma dregs_disp : forall R regs hl mc mc0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw hl -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw mc -> L1REGS regs E mc0 ->
  P2REGS regs ->
  (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.CLOBDISP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r) -> DREGS R hl mc.
Proof using.
  intros R regs hl mc mc0 P11 P23
         (L17 & L16 & L10 & L6 & L7 & L15 & L14 & L5 & L28 & L29 & L30 & L31 & L18 & L19 & L27 & L9 & L1)
         (Q20 & Q25 & Q13 & Q12) Hf.
  unfold BtA_3.DREGS. repeat split; first [assumption | rewrite Hf by reflexivity; assumption].
Qed.

 
Lemma dregs_pk : forall R regs hl mc, PKREGS R hl mc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw mc -> P2REGS regs ->
  (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBPK = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r) -> DREGS R hl mc.
Proof using.
  intros R regs hl mc (K11 & K14 & K21 & KB) K23 (Q20 & Q25 & Q13 & Q12) Hf.
  unfold BtA_2.PKB in KB.
  destruct KB as (B15 & B16 & B10 & B17 & B5 & B7 & B28 & B29 & B30 & B31 & B18 & B1 & B13 & B9 & B27).
  unfold BtA_3.DREGS. repeat split; first [assumption | rewrite Hf by reflexivity; assumption].
Qed.



Lemma pk_phaseA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t) (4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.slenA t)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (AddrAUS.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= HL <= E -> (mc = -1 /\ HL = 0 \/ 0 <= mc < E /\ 1 <= HL) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP = 573 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DP = 573 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  L1REGS regs E mc -> P2REGS regs ->
  exists R mb m' FC2 HP2 HL2 DP2 OL2 SL2 mc2,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.L2 t (U FC DL HP HL HM DP BC OL SL MC) mc = (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC, mc2)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x3e0)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x614)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI mb m' (U FC2 DL HP2 HL2 HM DP2 BC OL2 SL2 MC)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mb S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE /\ LOC mb Fv FBa /\ LOC2 mb
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t) (4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.slenA t))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE); (sa, 376)] m mb
    /\ DREGS R HL2 mc2
    /\ 2 <= HL2 <= E /\ 0 <= mc2 < E
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len FC2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP2 = 573 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DP2 = 573
    /\ 0 <= OL2 < 2 ^ 64 /\ 0 <= SL2 < 2 ^ 64
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBPK = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HH ra mem.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa HC HZ HLOC HZT HRI HRT Hhl Hinv LFC LHP LDP ROL RSL
         HR0 HP0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t) as He. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.tsize_elems t) as Hte.
  assert (W64 : forall z, 0 <= wrap64 z < 2 ^ 64) by (intros z; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range).
  assert (FRT : forall (R1 R2 : bvmap 5 word) rs,
            (forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr rs r) ->
            (forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr R1 r) ->
            forall r : reg, reg_in r CLOBPK = false -> getr R2 r = getr rs r).
  { intros R1 R2 rs H1 H2 r Hr. rewrite (H2 r Hr). exact (H1 r Hr). }
   
  destruct (BtA_2.c_dispA F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa
              HC HZ HLOC ltac:(lia) Hinv HR0 HP0)
    as (R0 & mb & Hms0 & HCb & HZb & HLb & HL2b & P11 & P21 & P29 & P31 & P23 & AGb & Hfr0).
   
  assert (HZTb : STP R6a t <> 0 -> shz0 s6a_segs mb (STP R6a t) (4 * BtA_2.slenA t)).
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= BtA_2.slenA t) by (unfold BtA_2.slenA; destruct t; lia).
    pose proof HC as (_ & _ & HAG0 & _).
    assert (Z2 : shz0 s6a_segs m (STP R6a t) (4 * BtA_2.slenA t)).
    { apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
      apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                              | unfold amem_rng, SHB; lia | lia]. }
    apply (shz0_agree s6a_segs _ m mb _ _ AGb); [| exact Z2].
    pose proof (bta_amS _ _ _ _ _ _ _ _ _ _ _ HH) as HAS'.
    pose proof (bta_amF _ _ _ _ _ _ _ _ _ _ _ HH) as HAF'.
    pose proof (bta_sa _ _ _ _ _ _ _ _ _ _ _ HH) as Hsa'.
    apply shadow_disj_list; [| unfold amem_rng, SHB; lia | lia].
    apply Forall_cons; [exact HAS'|].
    apply Forall_cons;
      [cbn [fst snd];
       unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, SHB, HIGHMEM_LO in *; lia|].
    apply Forall_nil. }
  destruct (Z.ltb_spec HL 2) as [Chl|Chl].
  2: {  
    replace (HL <? 2) with false in Hms0, P23 by (symmetry; apply Z.ltb_ge; lia).
    exists R0, mb, mb, FC, HP, HL, DP, OL, SL, mc.
    split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.L2_ge2 S); lia|].
    split; [exact Hms0|]. split; [exact HCb|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
    split; [exact HZTb|]. split; [exact AGb|].
    split; [exact (dregs_disp R0 regs HL mc mc P11 P23 HR0 HP0 Hfr0)|].
    split; [lia|]. split; [lia|]. split; [exact LFC|]. split; [exact LHP|]. split; [exact LDP|].
    split; [exact ROL|]. split; [exact RSL|]. fw Hfr0. }
  destruct (BtA_2.c_setupA F mem0 mem S p PBL ds ra sp sa t RNG HH R0 regs mb HL mc P11 P21 P29 P31 HR0 HP0 Hfr0)
    as (R1 & Hms1 & HK1 & Hfr1).
  assert (F01 : forall r : reg, reg_in r CLOBPK = false -> getr R1 r = getr regs r)
    by (apply (FRT R0 R1 regs); [fw Hfr0 | fw Hfr1]).
  assert (M01 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAUS.f_build_tree + 0x3e0)) : word) m s6a_rom)
                  (mkst R1 ((waddr! (AddrAUS.f_build_tree + 0x45c)) : word) mb s6a_rom)).
  { eapply mstepsF_trans; [|exact Hms1]. replace (HL <? 2) with true in Hms0 by (symmetry; apply Z.ltb_lt; lia).
    exact Hms0. }
  clear Hms0 Hms1 Hfr0 Hfr1 P23.
  destruct (Z.eq_dec HL 1) as [Chl1|Chl1].
  -  
    subst HL. assert (Hmc : 0 <= mc < E) by lia.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.L2_hl1 S ds t DL HM BC MC). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.l2node.
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 mb mb FC DL HP 1 HM DP BC OL SL MC mc Fv FBa
                HCb HZb HLb ltac:(lia) ltac:(lia) HK1) as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (Z.ltb_spec mc 2) as [Cm|Cm].
    + replace (mc <? 2) with true in HC2, HI2 |- * by (symmetry; apply Z.ltb_lt; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP (1 + 1) (mc + 1)) 1 HM
                  DP BC OL SL MC (mc + 1) (mc + 1) HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 1 HM _ BC OL SL MC (mc + 1) (mc + 1)
                  Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.stree_Len_dl t).
      eexists R4, mb, m4, _, _, 2, _, _, _, (mc + 1). split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
      split; [exact HZTb|]. split; [exact AGb|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 (mc + 1) HK4 H23 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
    + replace (mc <? 2) with false in HC2, HI2 |- * by (symmetry; apply Z.ltb_ge; lia). cbv iota beta in HC2, HI2 |- *.
      destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP (1 + 1) 0) 1 HM
                  DP BC OL SL MC 0 mc HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
        as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
      destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 1 HM _ BC OL SL MC 0 mc
                  Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
        as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
      change (1 + 1 <? 2) with false in Hms4. cbv iota in Hms4. change (1 + 1) with 2 in HC4, HK4.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.stree_Len_dl t).
      eexists R4, mb, m4, _, _, 2, _, _, _, mc. split; [reflexivity|].
      split; [eapply mstepsF_trans; [exact M01 | eapply mstepsF_trans; [exact Hms2 | eapply mstepsF_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HC4|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
      split; [exact HZTb|]. split; [exact AGb|].
      assert (F04 : forall r : reg, reg_in r CLOBPK = false -> getr R4 r = getr regs r)
        by (apply (FRT R3 R4 regs); [apply (FRT R2 R3 regs); [apply (FRT R1 R2 regs); [exact F01 | fw Hfr2] | fw Hfr3]
                                    | fw Hfr4]).
      split; [exact (dregs_pk R4 regs 2 mc HK4 H23 HP0 F04)|].
      split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
      split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL]|].
      exact F04.
  -  
    assert (HL = 0) by lia. subst HL. assert (mc = -1) by lia. subst mc.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.L2_hl0 S ds t DL HM BC MC).
    destruct (BtA_2.c_i1nA F mem0 mem S p PBL ds ra sp sa t RNG HH R1 mb mb FC DL HP HM DP BC OL SL MC Fv FBa
                HCb HZb HLb HK1)
      as (R2 & m2 & Hms2 & HC2 & HI2 & Hfr2).
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m2 FC DL (arr_set HP 1 0) 0 HM
                DP BC OL SL MC 0 0 HC2 HZb ltac:(lia) ltac:(lia) ltac:(lia) LFC LDP HI2)
      as (R3 & m3 & Hms3 & HC3 & HJ3 & Hfr3).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 mb m3 _ DL _ 0 HM _ BC OL SL MC 0 0
                Fv FBa HC3 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) ROL RSL HJ3)
      as (R4 & m4 & Hms4 & HC4 & HK4 & H23 & Hfr4).
    change (0 + 1 <? 2) with true in Hms4. cbv iota in Hms4.
    assert (RSL1 : 0 <= (if stree_has t then wrap64 (SL - arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stree_dl t) 0) else SL) < 2 ^ 64)
      by (destruct (stree_has t); [apply W64 | exact RSL]).
    destruct (BtA_2.c_i1A F mem0 mem S p PBL ds ra sp sa t RNG HH R4 mb m4 _ DL _ 1 HM _ BC _ _ MC 0 Fv FBa
                HC4 HZb HLb ltac:(lia) ltac:(lia) HK4) as (R5 & m5 & Hms5 & HC5 & HI5 & Hfr5).
    change (0 <? 2) with true in HC5, HI5. cbv iota in HC5, HI5. change (0 + 1) with 1 in HC5, HI5.
    destruct (BtA_2.c_i2aA F mem0 mem S p PBL ds ra sp sa t RNG HH R5 mb m5 _ DL _ 1 HM
                _ BC _ _ MC 1 1 HC5 HZb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite arr_len_set; exact LFC)
                ltac:(rewrite arr_len_set; exact LDP) HI5)
      as (R6 & m6 & Hms6 & HC6 & HJ6 & Hfr6).
    destruct (BtA_2.c_i2A F mem0 mem S p PBL ds ra sp sa t RNG HH R6 mb m6 _ DL _ 1 HM _ BC _ _ MC 1 1
                Fv FBa HC6 HZb HLb HL2b HZTb HRI HRT ltac:(lia) ltac:(lia) ltac:(lia) (W64 _) RSL1 HJ6)
      as (R7 & m7 & Hms7 & HC7 & HK7 & H23' & Hfr7).
    change (1 + 1 <? 2) with false in Hms7. cbv iota in Hms7. change (1 + 1) with 2 in HC7, HK7.
    rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_2.stree_Len_dl t).
    eexists R7, mb, m7, _, _, 2, _, _, _, 1. split; [reflexivity|].
    split.
    { eapply mstepsF_trans; [exact M01|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
      exact Hms7. }
    split; [exact HC7|]. split; [exact HZb|]. split; [exact HLb|]. split; [exact HL2b|].
    split; [exact HZTb|]. split; [exact AGb|].
    assert (F07 : forall r : reg, reg_in r CLOBPK = false -> getr R7 r = getr regs r).
    { apply (FRT R6 R7 regs); [|fw Hfr7]. apply (FRT R5 R6 regs); [|fw Hfr6]. apply (FRT R4 R5 regs); [|fw Hfr5].
      apply (FRT R3 R4 regs); [|fw Hfr4]. apply (FRT R2 R3 regs); [|fw Hfr3]. apply (FRT R1 R2 regs); [exact F01 | fw Hfr2]. }
    split; [exact (dregs_pk R7 regs 2 1 HK7 H23' HP0 F07)|].
    split; [lia|]. split; [lia|]. rewrite !arr_len_set. split; [exact LFC|]. split; [exact LHP|].
    split; [exact LDP|]. split; [apply W64|]. split; [destruct (stree_has t); [apply W64 | exact RSL1]|].
    exact F07.
Qed.

End Walk.
End FXG.
