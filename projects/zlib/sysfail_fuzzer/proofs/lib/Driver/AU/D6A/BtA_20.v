(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate BtA_20 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Lmatch6u_run.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_10. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_11. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_18.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require SymSplitF6a.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtSepA.    
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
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

Let HLb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff t /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t <= 2904 /\ 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t <= 573 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.toff_tsize t.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_2.LOC2 S sa t).
Local Abbreviation LOC3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_3.LOC3 S sa t).
Local Abbreviation LOCP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_10.LOCP S sa).
Local Abbreviation LOCZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_11.LOCZ S sa).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE.
Proof using HH RNG ra ds mem. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof using HH RNG sp ra ds PBL p mem mem0 F. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HH sa sp ra ds PBL p mem mem0 F. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

 
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz S 5968 PB PBL) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  let APF := fresh "AP_FS" in assert (APF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (sp - 4608) 4608 S 5968) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  let APP := fresh "AP_FP" in assert (APP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (sp - 4608) 4608 PB PBL) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
 
Local Ltac bt3_shape :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges _ _ _ => idtac "BT3-SH sf"
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ _ _ => idtac "BT3-SH rng"
  | |- _ \/ _ => idtac "BT3-SH or"
  | |- _ /\ _ => idtac "BT3-SH and"
  | |- (_ <= _)%Z => idtac "BT3-SH le"
  | |- (_ < _)%Z => idtac "BT3-SH lt"
  | |- _ => idtac "BT3-SH other"
  end.


Local Ltac scm :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => first [ solve [assumption] | solve [sep_fast] | bt_side_closer ]
  end.


Local Ltac go_fast :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo 0%nat (_ \/ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; sep_fast] | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo 3%nat (forall _, _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]]
            | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo 4%nat (0 <= _ / 2 ^ 3 + _ /\ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; sh_top] | (SymSplitF6a.symF_go; scm) ]
  | |- _ => (SymSplitF6a.symF_go; scm)
  end.


Local Ltac k_zb v := lazymatch v with ?u + _ => k_zb u | ?u - _ => k_zb u | _ => v end.
Local Ltac k_one := first [ (vm_compute; discriminate) | lia ].
Local Ltac k_acc :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | ?X / 2 ^ 3 + _ =>
          let bX := k_zb X in
          match goal with
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ((?P + ?L - 1) / 2 ^ 3 - ?P / 2 ^ 3 + 1) |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
              let HX := fresh "HX" in assert (HX : P <= X /\ X < P + L) by (split; lia);
              clear - HX; Z.div_mod_to_equations; lia
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ?len |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              match goal with HM : P mod _ = 0 |- _ =>
                eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
                let HX := fresh "HX" in assert (HX : P <= X /\ X < P + 8 * len) by (split; lia);
                clear - HX HM; Z.div_mod_to_equations; lia
              end
          end
      | _ =>
          let bA := k_zb A in
          match goal with
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R ?lo _ |- _ =>
              let bl := k_zb lo in constr_eq bl bA;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | split; lia]
          end
      end
  end.
Local Ltac k_mod8 :=
  first [ assumption
        | lazymatch goal with |- ?b mod 8 = 0 =>
            match goal with H : b mod 32 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end end ].
Local Ltac k_sep_shsh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?c1 <= ?b / 2 ^ 3 + _ \/ ?b / 2 ^ 3 + ?c3 <= ?x / 2 ^ 3 + ?c2 =>
      let bx := k_zb x in
      match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := k_zb a in constr_eq ba bx;
        let HH := fresh "HH" in
        assert (HH : x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2)
          by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.shsh_sep _ _ _ _ _ _ _ _ H);
              [slin | k_mod8 | slin | reflexivity | reflexivity]);
        clear - HH; lia
      end
  end.
Local Ltac k_sep := first [ sep_fast | k_sep_shsh ].
Local Ltac k_kit :=
  lazymatch goal with
  | |- _ \/ _ => k_sep
  | |- forall _, _ => intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]
  | |- 0 <= _ / 2 ^ 3 + _ /\ _ => sh_top
  | |- (_ /\ _) /\ _ /\ _ => split; [split; blia | split; [lia | sto_fast]]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ _ => cbv beta iota; symex_cbn; bt_nf; bt_vfix; k_acc
  end.
Local Ltac go_k := solve [unfold SymSplitF6a.symF_todo; k_kit].
Local Ltac go_o := SymSplitF6a.symF_go; scm.
 
Local Ltac go_s :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo ?k ?G =>
      change G;
      lazymatch k with
      | 5%nat => cbv beta iota; symex_cbn
      | 4%nat => try (split; [lia|]); try (split; [lia|])
      | _ => idtac
      end
  end.
Local Ltac bt_run_open C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run_open C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.

 
Lemma spill_keep18 : forall m1 m a v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 376 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 a 8 v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a 8 v.
Proof using HH RNG sp ra ds PBL p mem mem0 F. intros m1 m a v HAG H1 H2 HC. eapply BtA_1.spill_keep; eassumption. Qed.

 
Lemma wrap16_sx_addkA : forall a k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap 16 a + k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 (a + k).
Proof using sa S.
  intros a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

 
Lemma bc_readA : forall m BC i a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (S + 2976) 2 2 16 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get BC) -> 0 <= i < 16 ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get BC i < 65536 -> a = S + 2976 + 2 * i ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.LmatchModel.pb BC i.
Proof using sa.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.

Lemma shrd_k : forall m a x k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x) 1 k -> 0 <= k < 8 -> a = x / 2 ^ 3 + 2147450880 ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof using sa S.
  intros m a x k Hc Hk ->. rewrite <- shadow_of_div. exists (Z_to_le_bytes 1 k). split; [exact Hc|].
  rewrite bytes_le_to_Z_of_Z. apply Z.mod_small. cbn. lia.
Qed.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF] in T in symex_recast H T'.



Local Ltac vclose :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf;
            first [ eapply bc_readA;
                    [ eassumption | lia
                    | first [ lia | match goal with H : forall i, 0 <= i < 16 -> _ |- _ => apply H; lia end ]
                    | lia ]
                  | bt_vfix; rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApi6a.BR6a F mem0 S p PBL).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation CIN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation FBM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.FBM.
Local Abbreviation GCF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_18.GCF S sa t).

 
Definition SAV (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 8))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 9)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 18))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 19)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 48) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 20))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 56) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 21)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 64) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 22))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 72) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 23)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 80) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 24))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 88) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 25)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 96) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 26))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sp - 104) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 27)).

 
Definition RESTORED (R regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 18
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 21 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 22
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 24 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 26
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 27.



Definition VBe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64);
   (50%nat, 2 ^ 64); (51%nat, 2 ^ 63)].
Definition EPP : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35) 3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880)); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34); (8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36)].
Definition ERD : list (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 39); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 40); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 41); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 42); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 44);
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 45); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 46); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 47); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 48); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 49); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 50)].
Definition btCe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat] [] [].
 
Definition EPCLOB : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Local Ltac ep_reads :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A) 8 = Some bs /\ bytes_le_to_Z bs = bv_unsigned ?w =>
      match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs _ ?A' 8 (bv_unsigned w) |- _ =>
        replace A with A' by lia; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_read_at; [exact H | rewrite Z.mod_small; [reflexivity | ]];
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.u64_range w); cbn; lia end
  end.

 
 
Local Ltac open_ep HC HFB0 FBa :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in MS, MP;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz S 5968 PB PBL) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  let APF := fresh "AP_FS" in assert (APF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (sp - 4608) 4608 S 5968) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  let APP := fresh "AP_FP" in assert (APP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (sp - 4608) 4608 PB PBL) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa';
  let H32 := fresh "H32" in let Himg := fresh "Himg" in let HAFB := fresh "HAFB" in
  let Ap1 := fresh "Ap1" in let Ap2 := fresh "Ap2" in let Ap3 := fresh "Ap3" in let Ap4 := fresh "Ap4" in
  let Ap5 := fresh "Ap5" in let HFB := fresh "HFB" in let HFBs := fresh "HFBs" in let RFB := fresh "RFB" in
  let RFBs := fresh "RFBs" in
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs);
  let BFB := fresh "BFB" in
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in X; lia);
  let BFBd := fresh "BFBd" in
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia);
  let AW := fresh "AP_FbW" in
  assert (AW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]);
  let AF := fresh "AP_FbF" in
  assert (AF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (SHF FBa) 12 FBa 96)
    by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]);
  let AS := fresh "AP_FbS" in
  assert (AS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz (SHF FBa) 12 S 5968)
    by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.shadow_apz FBa 96 S 5968 12); [exact HAFB | exact HAS5 | lia | lia]).

Local Ltac oth_e HFf HFB HFBs :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in *; lia | bt_apz_lia | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE; bt_apz_lia
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFf | lia | lia]
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFB | lia | lia]
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFBs | lia | lia] ].

Local Ltac k_oth_e HFf HFB HFBs :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges _ _ _ =>
      first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFf | lia | lia]
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFB | lia | lia]
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.sub_franges_mono; [exact HFBs | lia | lia] ]
  | |- _ \/ _ => first [ solve [sep_apz] | oth_e HFf HFB HFBs ]
  | |- _ => oth_e HFf HFB HFBs
  end.

 
Local Ltac br_oth HB M oth :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      br_oth HB M1 oth;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBT" in
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth)); clear H1
      end
  | _ => let H := fresh "HBT" in pose proof HB as H
  end.



Local Ltac k_cnt M := lazymatch M with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 _ _ => let n := k_cnt M1 in constr:(Datatypes.S n) | _ => constr:(O) end.
Local Ltac k_peel k M := lazymatch k with O => M | Datatypes.S ?k' => lazymatch M with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 _ _ => k_peel k' M1 end end.
Local Ltac br_oth2 HB Mstop M oth :=
  tryif constr_eq M Mstop then (let H := fresh "HBT" in pose proof HB as H)
  else
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?a) ?bs =>
      br_oth2 HB Mstop M1 oth;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBT" in
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth)); clear H1
      end
  end.
Local Ltac br_oth_rng HB0 M lo hi oth :=
  let n := k_cnt M in
  let a := eval compute in (Nat.sub n (Nat.min lo n)) in
  let b := eval compute in (Nat.sub n (Nat.min hi n)) in
  tryif constr_eq a b then idtac
  else
    let Ma := k_peel a M in let Mb := k_peel b M in
    lazymatch lo with
    | O => br_oth2 HB0 Ma Mb oth
    | _ => match goal with Hc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ Ma _ |- _ => br_oth2 Hc Ma Mb oth end
    end.

 
Local Ltac cell_e :=
  repeat (first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); try assumption.

Lemma ep_realA : forall regs regs0 m1 m Xs FBa mc,
  CIN FBa m1 m Xs -> GCF m 0 FBa mc -> FBF FBa -> FBM m FBa -> SAV m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra ->
  FBa = sa - 96 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (SHF FBa) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x1830)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ BRm m' Xs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.trees_rod_clearA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(SHF FBa, 12); (FBa, 8)] m m'
    /\ (forall i, 0 <= i < 12 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' (SHF FBa + i) 1 0)
    /\ RESTORED R regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r EPCLOB = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using Htt HRF Hsa HAF HAS Hcf HLb HH ds mem.
  intros regs regs0 m1 m Xs FBa mc HC HLG HFB0 (MFB & MFS) HSV Hra0 Hreal P28 P9 P8.
  pose proof HLG as (C184 & C280 & C160 & C304 & C168 & C256 & C272 & C240 & C176 & _).
  pose proof HSV as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
  open_ep HC HFB0 FBa.
  pose proof (bta_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret.
  pose proof (u64_range (getr regs0 1)). pose proof (u64_range (getr regs0 8)). pose proof (u64_range (getr regs0 9)).
  pose proof (u64_range (getr regs0 18)). pose proof (u64_range (getr regs0 19)). pose proof (u64_range (getr regs0 20)).
  pose proof (u64_range (getr regs0 21)). pose proof (u64_range (getr regs0 22)). pose proof (u64_range (getr regs0 23)).
  pose proof (u64_range (getr regs0 24)). pose proof (u64_range (getr regs0 25)). pose proof (u64_range (getr regs0 26)).
  pose proof (u64_range (getr regs0 27)).
  bt_run_open btCe VBe 120%nat [true] (RVal (EVar 35) :: RVal (EVar 37) :: ERD) EPP
      [S; T; sa; FBa; sp; 0; bv_unsigned (getr regs0 1); bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27); 0]
      (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  98-119: go_k.
  95-97: go_k.
  94: go_o.
  93: go_k.
  92: go_o.
  88-91: go_k.
  87: go_o.
  86: go_o.
  85: go_o.
  84: go_o.
  83: go_o.
  82: go_o.
  81: go_o.
  80: go_o.
  79: go_k.
  78: go_o.
  77: go_o.
  76: go_o.
  71-75: go_o.
  70: go_k.
  69: go_o.
  64-68: go_k.
  21-63: go_o.
  8-20: go_s.
  7: go_o.
  6: go_k.
  4-5: go_o.
  3: go_k.
  1-2: go_o.
  all: try ep_reads.
  all: lazymatch goal with | H : mstepsF _ _ _ _ |- _ => idtac | |- _ => idtac "LEFT-EP" end.
  assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
    by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]).
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 0%nat 4%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 4%nat 8%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 8%nat 12%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 12%nat 16%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 16%nat 20%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 20%nat 24%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 24%nat 28%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 28%nat 32%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 32%nat 36%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 36%nat 40%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 40%nat 44%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 44%nat 48%nat ltac:(k_oth_e HFf HFB HFBs) end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [rewrite Hra0 in Hms; rewrite ER in Hms; exact Hms|]; clear Hms;
          split; [exact HB2|]; clear HB2
      end
  end.
  split.
  { apply (trees_rod_clearA_wr _ _ HRC).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFS; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFS; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    apply wr_ok_refl. }
  split; [intros x Hx; repeat (apply wbytes_grows); apply MF; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in Hx; exact Hx|].
  split.
  { do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ])).
    apply agree_out_refl. }
  split.
  { intros i Hi.
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
                 \/ i = 11) by lia.
    destruct Ei as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]].
    12: cell_e.
    11: cell_e.
    10: cell_e.
    9: cell_e.
    8: cell_e.
    7: cell_e.
    6: cell_e.
    5: cell_e.
    4: cell_e.
    3: cell_e.
    2: cell_e.
    1: cell_e. }
  split; [unfold RESTORED; bt_regs_of HR Hfr|].
  all: try (apply zw_u).
  split; [bt_reg1 HR Hfr; try (apply zw_u) | bt_fr_weak Hfr].
Qed.

 


Definition FKE (m : word -> option byte) (FBa flagp : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FBa 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FBa 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz FBa 128 (sp - 4608) 4608 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz PB PBL (SHF FBa) 16
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F (SHF FBa) 16 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SHF FBa) 16 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (SHF FBa) 16
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (FBa + 120) 8 flagp
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng flagp 1 /\ AddrAUS.img_hi <= flagp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F flagp 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG flagp 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m flagp 1
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz S 5968 flagp 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz PB PBL flagp 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz flagp 1 (sp - 4608) 4608 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz flagp 1 FBa 128.

Lemma ep_fakeA : forall regs regs0 m1 m Xs FBa mc flagp,
  CIN FBa m1 m Xs -> GCF m FBa FBa mc -> FBF FBa -> FBM m FBa -> FKE m FBa flagp -> SAV m regs0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (SHF FBa) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x1830)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ BRm m' Xs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.trees_rod_clearA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(SHF FBa, 16); (FBa, 8); (flagp, 1)] m m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' flagp 1 0
    /\ RESTORED R regs0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r EPCLOB = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using Htt HRF Hsa HAF HAS Hcf HLb HH ds mem.
  intros regs regs0 m1 m Xs FBa mc flagp HC HLG HFB0 (MFB & MFS) HFK HSV Hra0 P28 P9 P8.
  pose proof HLG as (C184 & C280 & C160 & C304 & C168 & C256 & C272 & C240 & C176 & _).
  pose proof HSV as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
  pose proof HFK as (HA128 & RFK & APKW & APKP & HFK16 & RFK16 & MFK16 & CFL & HAL & HIL & HFL & RFL & MFL & APLS & APLP
                     & APLW & APLF).
  open_ep HC HFB0 FBa.
  assert (APK16W : apz (SHF FBa) 16 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 128 (sp - 4608) 4608 16); [exact HA128 | exact HAF5 | lia | lia]).
  assert (APK16F : apz (SHF FBa) 16 FBa 128)
    by (apply (shadow_apz FBa 128 FBa 128 16); [exact HA128 | exact HA128 | lia | lia]).
  assert (APK16S : apz (SHF FBa) 16 S 5968)
    by (apply (shadow_apz FBa 128 S 5968 16); [exact HA128 | exact HAS5 | lia | lia]).
  assert (APK16L : apz (SHF FBa) 16 flagp 1)
    by (apply (shadow_apz FBa 128 flagp 1 16); [exact HA128 | exact HAL | lia | lia]).
  assert (BFL : 0 <= flagp /\ flagp + 1 <= 2 ^ 47) by (clear - HAL; unfold amem_rng, SHB, HIGHMEM_LO in HAL; lia).
  pose proof (bta_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret.
  pose proof (u64_range (getr regs0 1)). pose proof (u64_range (getr regs0 8)). pose proof (u64_range (getr regs0 9)).
  pose proof (u64_range (getr regs0 18)). pose proof (u64_range (getr regs0 19)). pose proof (u64_range (getr regs0 20)).
  pose proof (u64_range (getr regs0 21)). pose proof (u64_range (getr regs0 22)). pose proof (u64_range (getr regs0 23)).
  pose proof (u64_range (getr regs0 24)). pose proof (u64_range (getr regs0 25)). pose proof (u64_range (getr regs0 26)).
  pose proof (u64_range (getr regs0 27)).
  bt_run_open btCe VBe 160%nat [false] (RVal (EVar 35) :: RVal (EVar 37) :: RVal (EVar 51) :: ERD) EPP
      [S; T; sa; FBa; sp; FBa; bv_unsigned (getr regs0 1); bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27); flagp]
      (stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0)) RNG.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  117-136: go_k.
  106-116: go_k.
  105: go_o.
  104: go_k.
  103: go_o.
  99-102: go_k.
  98: go_o.
  97: go_o.
  96: go_o.
  95: go_o.
  94: go_o.
  93: go_o.
  92: go_o.
  91: go_o.
  90: go_o.
  89: go_o.
  88: go_o.
  87: go_o.
  86: go_o.
  85: go_o.
  84: go_o.
  83: go_o.
  82: go_o.
  75-81: go_o.
  74: go_k.
  73: go_o.
  68-72: go_k.
  25-67: go_o.
  12-24: go_s.
  9-11: go_k.
  7-8: go_o.
  6: go_k.
  4-5: go_o.
  3: go_k.
  1-2: go_o.
  all: try ep_reads.
  all: lazymatch goal with | H : mstepsF _ _ _ _ |- _ => idtac | |- _ => idtac "LEFT-EP" end.
  assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
    by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]).
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 0%nat 4%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 4%nat 8%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 8%nat 12%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 12%nat 16%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 16%nat 20%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 20%nat 24%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 24%nat 28%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 28%nat 32%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 32%nat 36%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 36%nat 40%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 40%nat 44%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with | mstepsF _ _ _ (mkst ?R _ ?M _) => br_oth_rng HB M 44%nat 48%nat ltac:(first [ k_oth_e HFf HFB HFK16 | k_oth_e HFf HFB HFL ]) end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [rewrite Hra0 in Hms; rewrite ER in Hms; exact Hms|]; clear Hms;
          split; [exact HB2|]; clear HB2
      end
  end.
  split.
  { apply (trees_rod_clearA_wr _ _ HRC).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 6 (try (apply wr_ok_wbytes;
                           [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                               rewrite ?length_Z_to_le_bytes in Hx;
                               cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                               lazymatch type of Hx with
                               | context [FBa] => first [apply MFB; lia | apply MFK16; lia | apply MFL; lia | apply MS; lia | apply MP; lia | apply MF; lia]
                               | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               | _ => first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFK16; lia | apply MFL; lia]
                               end
                             | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    apply wr_ok_refl. }
  split; [intros x Hx; repeat (apply wbytes_grows); apply MF; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in Hx; exact Hx|].
  split.
  { do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    do 6 (try (apply agree_out_wbytes;
                           [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes;
                               first [ apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_here; cbn; lia
                                     | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                                       cbn; lia ] ])).
    apply agree_out_refl. }
  split; [cell_e|].
  split; [unfold RESTORED; bt_regs_of HR Hfr|].
  all: try (apply zw_u).
  split; [bt_reg1 HR Hfr; try (apply zw_u) | bt_fr_weak Hfr].
Qed.

End Walk.
End FXG.
