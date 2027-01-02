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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_18. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_19.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1.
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

Local Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation GCF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.GCF S sa t).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation FBM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.FBM.
Local Abbreviation CIN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation GCB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.GCB S sa t).

 
Definition CLOBGC : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Lemma c_phaseGA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> GCF m1 Fv FBa MC ->
  (forall i, 0 <= i < 16 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get BC i < 65536) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len BC = 16 -> 0 <= MC < E ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get DL i < 65536) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  (forall i, 0 <= i <= MC -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get DL i <= 15) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  FBF FBa -> FBM m FBa ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 2976) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa ->
  exists R m' FC',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.gen_codes (U FC DL HP HL HM DP BC OL SL MC) t MC = U FC' DL HP HL HM DP BC OL SL MC
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x1544)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x1830)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CIN FBa m' m' (U FC' DL HP HL HM DP BC OL SL MC)
    /\ GCF m' Fv FBa MC /\ FBM m' FBa /\ GCB R FBa MC
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBGC = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HH ra mem.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa HC HZ HLG RBC LBC Hmc RDL LDL Hlen LFC HFB0 HFM
         P21 P27 P9.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t) as He.
  destruct (BtA_18.c_pro1A F mem0 mem S p PBL ds ra sp sa t RNG HH regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa MC
              HC HZ HLG RBC LBC ltac:(lia) HFB0 HFM P21 P27 P9)
    as (R1 & m2 & Hms1 & HC1 & HZ1 & HPRE & HNS & HLG1 & HFM1 & HR1 & HAG1 & Hfr1).
  destruct (BtA_18.c_pro2A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m2 m2 FC DL HP HL HM DP BC OL SL MC Fv FBa MC
              HC1 HZ1 HPRE HNS HLG1 RBC LBC ltac:(lia) HFB0 HFM1 HR1)
    as (R2 & m3 & Hms2 & HC2 & HNC & HNS2 & HLG2 & HFM2 & HR2 & Hfr2).
  destruct (NC_spec BC RBC) as (LNC & _).
  pose proof (BtA_19.loop_runA F mem0 mem S p PBL ds ra sp sa t RNG HH DL HP HL HM DP BC OL SL MC Fv FBa MC
                Hmc RDL LDL Hlen HFB0 (Datatypes.S (Z.to_nat MC)) 0 R2 m2 m3 FC (NC BC) eq_refl) as LR.
  lazymatch type of LR with ?G -> _ => assert (HG : G) end.
  { unfold BtA_19.GI9. split; [exact HC2|]. split; [exact LFC|]. split; [exact HNS2|]. split; [exact HFM2|].
    split; [| exact HLG2].
    split; [exact HNC|]. split; [exact LNC|]. intros i Hi. apply NC_range; [exact RBC | exact Hi]. }
  destruct (LR HG HZ1 HR2 ltac:(lia) ltac:(lia)) as (R3 & m4 & a3 & nc3 & Hms3 & E3 & HG3 & HGB3 & Hfr3).
  destruct HG3 as (HC3 & _ & _ & HFM3 & _ & HLG3).
  pose proof HC3 as (HB3 & HRC3 & HAG3 & MF3).
  assert (HAG3' : agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m2 m4).
  { apply (agree_out_weaken _ _ m2 m4 HAG3). intros x Hx. cbn [in_franges BtA_18.GC] in *. tauto. }
  exists R3, m4, a3.
  split.
  { unfold gen_codes. rewrite bt_bl_count. fold (NC BC).
    replace (Z.to_nat (MC + 1)) with (Datatypes.S (Z.to_nat MC)) by lia. exact E3. }
  split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
  split; [split; [exact HB3 | split; [exact HRC3 | split; [apply agree_out_refl | exact MF3]]]|].
  split; [exact HLG3|].
  split; [exact HFM3|].
  split; [exact HGB3|].
  split; [exact (agree_out_trans _ _ _ _ HAG1 HAG3')|].
  intros r Hr.
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
