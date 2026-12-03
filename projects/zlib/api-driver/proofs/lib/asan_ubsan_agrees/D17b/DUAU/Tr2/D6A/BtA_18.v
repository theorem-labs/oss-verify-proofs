




































From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtSepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp sa : Z).
Variable (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_id).
Variable (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation T := (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t).
Local Abbreviation E := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.sd_elems t).
Local Abbreviation U := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd ds t).

Hypothesis HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 2904 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t <= 573 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff_tsize t.

Local Abbreviation GB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.GB S sa).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.LOC2 S sa t).
Local Abbreviation LOC3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_3.LOC3 S sa t).
Local Abbreviation LOCP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_10.LOCP S sa).
Local Abbreviation LOCZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_11.LOCZ S sa).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HH RNG ra ds mem. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof using HH RNG sp ra ds PBL p mem mem0 F. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HH sa sp ra ds PBL p mem mem0 F. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.


Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz S 5968 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APF := fresh "AP_FS" in assert (APF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 S 5968) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  let APP := fresh "AP_FP" in assert (APP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (sp - 4608) 4608 PB PBL) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4608) 4608) by exact HRF;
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
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges _ _ _ => idtac "BT3-SH sf"
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => idtac "BT3-SH rng"
  | |- _ \/ _ => idtac "BT3-SH or"
  | |- _ /\ _ => idtac "BT3-SH and"
  | |- (_ <= _)%Z => idtac "BT3-SH le"
  | |- (_ < _)%Z => idtac "BT3-SH lt"
  | |- _ => idtac "BT3-SH other"
  end.


Local Ltac scm :=
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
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
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | ?X / 2 ^ 3 + _ =>
          let bX := k_zb X in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ((?P + ?L - 1) / 2 ^ 3 - ?P / 2 ^ 3 + 1) |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
              let HX := fresh "HX" in assert (HX : P <= X /\ X < P + L) by (split; lia);
              clear - HX; Z.div_mod_to_equations; lia
          end
      | _ =>
          let bA := k_zb A in
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R ?lo _ |- _ =>
              let bl := k_zb lo in constr_eq bl bA;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | split; lia]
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
      match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := k_zb a in constr_eq ba bx;
        let HH := fresh "HH" in
        assert (HH : x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2)
          by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.shsh_sep _ _ _ _ _ _ _ _ H);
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
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => cbv beta iota; symex_cbn; bt_nf; bt_vfix; k_acc
  end.
Local Ltac go_k := solve [unfold SymSplitF6a.symF_todo; k_kit].
Local Ltac go_o := SymSplitF6a.symF_go; scm.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m s6a_rom) R HR Hfr Hms
  end.


Lemma spill_keep18 : forall m1 m a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 376 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 a 8 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 8 v.
Proof using HH RNG sp ra ds PBL p mem mem0 F. intros m1 m a v HAG H1 H2 HC. eapply BtA_1.spill_keep; eassumption. Qed.


Lemma wrap16_sx_addkA : forall a k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 16 a + k) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (a + k).
Proof using sa S.
  intros a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.


Lemma bc_readA : forall m BC i a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (S + 2976) 2 2 16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC) -> 0 <= i < 16 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536 -> a = S + 2976 + 2 * i ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC i.
Proof using sa.
  intros m BC i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small s6a_segs m (S + 2976) 2 2 16 (arr_get BC) i Hc Hi). cbn. lia.
Qed.

Lemma shrd_k : forall m a x k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x) 1 k -> 0 <= k < 8 -> a = x / 2 ^ 3 + 2147450880 ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof using sa S.
  intros m a x k Hc Hk ->. rewrite <- shadow_of_div. exists (Z_to_le_bytes 1 k). split; [exact Hc|].
  rewrite bytes_le_to_Z_of_Z. apply Z.mod_small. cbn. lia.
Qed.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF] in T in symex_recast H T'.



Local Ltac vclose :=
  lazymatch goal with
  | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _ |- _ => fail
  | |- _ => bt_nf;
            first [ eapply bc_readA;
                    [ eassumption | lia
                    | first [ lia | match goal with H : forall i, 0 <= i < 16 -> _ |- _ => apply H; lia end ]
                    | lia ]
                  | bt_vfix; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; rewrite ?Z.mod_small by lia;
                    first [ bt_apz_lia | sh_sep | split; bt_div_lia0 | symexF_acc_hook0 ] ]
  end.
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).



Definition FBF (FBa : Z) : Prop :=
  FBa mod 32 = 0 /\ AddrAU.img_hi <= FBa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FBa 96
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz S 5968 FBa 96 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz PB PBL FBa 96 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz FBa 96 sa 376
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz S 5968 (SHF FBa) 12 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz PB PBL (SHF FBa) 12
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F FBa 96 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F (SHF FBa) 12
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FBa 96 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SHF FBa) 12.
Definition FBM (m : word -> option byte) (FBa : Z) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m FBa 96 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (SHF FBa) 12.


Definition GC (FBa : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (FBa + 32, 32)].
Definition CIN (FBa : Z) (m1 m : word -> option byte) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  BRm m X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (GC FBa) m1 m
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a)
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a.


Definition NCX (m : word -> option byte) (FBa : Z) (nc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) : Prop :=
  forall i, 1 <= i <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (FBa + 32 + 2 * i) 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get nc i).
Definition NSH (m : word -> option byte) (FBa : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SHF FBa + 4) 1 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SHF FBa + 5) 1 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SHF FBa + 6) 1 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SHF FBa + 7) 1 0.

Lemma nsh_read : forall m FBa x a, NSH m FBa -> FBa mod 32 = 0 -> 0 <= FBa -> FBa + 32 <= x < FBa + 64 ->
  a = x / 2 ^ 3 + 2147450880 ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof using.
  intros m FBa x a (N4 & N5 & N6 & N7) H32 H0 Hx ->.
  assert (E : x / 2 ^ 3 = FBa / 2 ^ 3 + 4 \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 5 \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 6
              \/ x / 2 ^ 3 = FBa / 2 ^ 3 + 7) by (clear - H32 H0 Hx; Z.div_mod_to_equations; lia).
  destruct E as [E|[E|[E|E]]]; rewrite E; rewrite <- Z.add_assoc, (Z.add_comm _ 2147450880), Z.add_assoc;
    (eapply (cell_read_at s6a_segs m _ 1 0 0); [eassumption | reflexivity]).
Qed.


Definition PRE9 (m : word -> option byte) (FBa : Z) (BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (k : Z) : Prop :=
  forall i, 1 <= i < k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (FBa + 32 + 2 * i) 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.GenCodesModel.NC BC) i).

Lemma PRE9_write : forall m FBa BC (k : nat) a0 v',
  (forall i, 0 <= i < 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536) -> 0 <= FBa -> FBa + 96 <= 2 ^ 64 ->
  PRE9 m FBa BC (Z.of_nat k) -> (1 <= k <= 15)%nat -> a0 = FBa + 32 + 2 * Z.of_nat k ->
  v' mod 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.GenCodesModel.gcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC) k mod 2 ^ 16 ->
  PRE9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) (Z_to_le_bytes 2 v')) FBa BC (Z.of_nat k + 1).
Proof using sa S.
  intros m FBa BC k a0 v' RBC H0 H1 Hnc Hk -> Ev. unfold PRE9 in *.
  intros i Hi. destruct (Z.eq_dec i (Z.of_nat k)) as [->|Hne].
  - replace (Z_to_le_bytes 2 v') with (Z_to_le_bytes 2 (arr_get (NC BC) (Z.of_nat k))).
    { apply cell_write_same; cbn; lia. }
    apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16). rewrite Ev.
    rewrite (proj2 (NC_spec BC RBC) k) by lia.
    rewrite (gcode_ext (pb BC) (arr_get BC)) by (intros q Hq; unfold pb; apply Z.mod_small; apply RBC; lia).
    rewrite wrap16_mod. apply Z.mod_mod. lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). apply Hnc. lia.
Qed.


Lemma eqm_addA : forall M a a' b b', M <> 0 -> a mod M = a' mod M -> b mod M = b' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using. intros M a a' b b' HM Ha Hb. rewrite (Z.add_mod a b M HM), (Z.add_mod a' b' M HM), Ha, Hb. reflexivity. Qed.
Lemma eqm_add_commA : forall M a a' b b', M <> 0 -> a mod M = b' mod M -> b mod M = a' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using. intros M a a' b b' HM Ha Hb. rewrite (Z.add_comm a' b'). apply eqm_addA; assumption. Qed.
Lemma eqm_mulA : forall M a a' c, M <> 0 -> a mod M = a' mod M -> (a * c) mod M = (a' * c) mod M.
Proof using. intros M a a' c HM Ha. rewrite (Z.mul_mod a c M HM), (Z.mul_mod a' c M HM), Ha. reflexivity. Qed.
Lemma eqm_sx16A : forall a a', a mod 2 ^ 16 = a' mod 2 ^ 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 16 a mod 2 ^ 16 = a' mod 2 ^ 16.
Proof using sa S. intros a a' Ha. rewrite szwrap_eqm by lia. exact Ha. Qed.

Ltac eqm16A :=
  first [ reflexivity
        | apply eqm_sx16A; eqm16A
        | apply eqm_mulA; [lia | eqm16A]
        | apply eqm_addA; [lia | solve [eqm16A] | solve [eqm16A]]
        | apply eqm_add_commA; [lia | solve [eqm16A] | solve [eqm16A]] ].




Definition GCB (R : bvmap 5 word) (FBa mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FBa + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SHF FBa) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (FBa + 32) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147483647 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa.
Definition HREGS (R : bvmap 5 word) (FBa mc n : Z) : Prop := GCB R FBa mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n.

Local Ltac cregs HR Hfr := unfold HREGS, GCB; bt_regs_of HR Hfr.

Lemma shz_keep3 : forall m m' FBa, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FBa 96 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz (S / 2 ^ 3 + 2147450880) 746 (SHF FBa) 12 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HAS HS8 HH RNG sa sp ra ds PBL p mem mem0 F.
  intros m m' FBa HAG HAFB HAP HZ.
  apply (shz0_agree s6a_segs _ m m' S dsl_SIZE HAG); [| exact HZ].
  pose proof HAS as HAS'. pose proof HS8 as HS8'.
  assert (HA2 : amem_rng (FBa + 32) 32) by (unfold amem_rng in *; lia).
  pose proof (shadow_rng_apart S dsl_SIZE S dsl_SIZE HAS HAS ltac:(unfold dsl_SIZE; lia)) as D1.
  pose proof (shadow_rng_apart (FBa + 32) 32 S dsl_SIZE HA2 HAS ltac:(unfold dsl_SIZE; lia)) as D2.
  assert (EN : Z.of_nat (nshz S dsl_SIZE) = 746 /\ shadow_of S = S / 2 ^ 3 + 2147450880).
  { pose proof HAS' as X. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X.
    unfold nshz, shadow_of, SHB, dsl_SIZE. rewrite !Z.shiftr_div_pow2 by lia.
    split; [| reflexivity]. clear - HS8' X. rewrite Z2Nat.id; Z.div_mod_to_equations; lia. }
  destruct EN as (EN1 & EN2).
  intros y Hy [H|[H|[H|[]]]].
  - exact (D1 y Hy (or_introl H)).
  - exact (D2 y Hy (or_introl H)).
  - rewrite EN1, EN2 in Hy. cbn [fst snd] in H. unfold apz in HAP. lia.
Qed.



Local Ltac oth_c HFf HFB HFBs :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in *; lia | bt_apz_lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE; bt_apz_lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.sub_franges_mono; [exact HFf | lia | lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.sub_franges_mono; [exact HFB | lia | lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.sub_franges_mono; [exact HFBs | lia | lia] ].


Local Ltac ag3 :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
              first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE; cbn; lia
                    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia
                    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia ] ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.


Local Ltac cell_c :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); try assumption.






Definition GCF (m : word -> option byte) (Fv FBa mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 184) 8 (SHF FBa) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 280) 8 ((S + 2976) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 160) 8 (FBa + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 304) 8 T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 168) 8 mc
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 256) 8 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 272) 8 (2 ^ 64 - 1 - T)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 240) 8 FBa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 176) 8 Fv /\ LOCZ m.


Lemma GCF_keep : forall m1 m Fv FBa mc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> GCF m1 Fv FBa mc -> GCF m Fv FBa mc.
Proof using Hsa HH RNG sp ra ds PBL p mem mem0 F.
  intros m1 m Fv FBa mc HAG HL. pose proof Hsa as Hsa'.
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & HZ).
  unfold BtA_11.LOCZ in HZ. repeat (let X := fresh "Z" in destruct HZ as (X & HZ)).
  unfold GCF, BtA_11.LOCZ. repeat split; (eapply spill_keep18; [exact HAG | lia | lia | eassumption]).
Qed.


Lemma GCF_keep_out : forall m m' FBa Fv mc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz FBa 96 sa 376 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FBa 96 -> GCF m Fv FBa mc -> GCF m' Fv FBa mc.
Proof using Hsa HAF Hcf HH RNG sp ra ds PBL p mem mem0 F.
  intros m m' FBa Fv mc HAG Ap3 HAFB HL.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'. pose proof HAF as HAF'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS, HAF'.
  assert (AW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF | lia | lia]).
  assert (Ho : forall a v, sa <= a -> a + 8 <= sa + 376 -> cell s6a_segs m a 8 v -> cell s6a_segs m' a 8 v).
  { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m m' a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[H|[H|[]]]]; cbn [fst snd] in H; unfold apz, dsl_SIZE in *; lia. }
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & HZ).
  unfold BtA_11.LOCZ in HZ. repeat (let X := fresh "Z" in destruct HZ as (X & HZ)).
  unfold GCF, BtA_11.LOCZ. repeat split; (apply Ho; [lia | lia | assumption]).
Qed.


Lemma GCF_keep_nc : forall m m' FBa Fv mc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FBa + 32, 32)] m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz FBa 96 sa 376 -> GCF m Fv FBa mc -> GCF m' Fv FBa mc.
Proof using Hsa HAF Hcf HH RNG sp ra ds PBL p mem mem0 F.
  intros m m' FBa Fv mc HAG Ap3 HL. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). pose proof HAF as HAF'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in Hsp', HAF'.
  unfold amem_rng, SHB, HIGHMEM_LO in HAF'.
  assert (Ho : forall a v, sa <= a -> a + 8 <= sa + 376 -> cell s6a_segs m a 8 v -> cell s6a_segs m' a 8 v).
  { intros a v Ha1 Ha2 Hc. apply (cell_agree_out s6a_segs _ m m' a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[]]; cbn [fst snd] in H; unfold apz in *; lia. }
  destruct HL as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & HZ).
  unfold BtA_11.LOCZ in HZ. repeat (let X := fresh "Z" in destruct HZ as (X & HZ)).
  unfold GCF, BtA_11.LOCZ. repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

Definition G7 (BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) : Z :=
  (((((((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 0 * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 1) * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 2) * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 3) * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 4) * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 5)
     * 2 ^ 1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb BC 6) * 2 ^ 1).




Definition P1REGS (R : bvmap 5 word) (FBa mc : Z) (BC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (G7 BC) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FBa + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SHF FBa)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa.

Definition CH1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x163c)).
Definition btCc1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [CH1] [].

Definition VBc0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 600); (37%nat, 2 ^ 32)].



Definition CRD1 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2976)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 32));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2978)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2978)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2980)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2980)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2982)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2982)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2984)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2984)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 4));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2986)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2986)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2988)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2988)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 6))].
Definition CLOBC1 : list reg := [10; 11; 28; 29; 30; 31]%bv.


Local Ltac locz_lit :=
  repeat match goal with
         | H : context [S + 2976 + ?k] |- _ =>
             let k' := eval cbv in (2976 + k) in replace (S + 2976 + k) with (S + k') in H by lia
         end.


Local Ltac bd_sh BS c :=
  let H := fresh "BD" in
  assert (H : 0 <= (S + c) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).

Local Ltac br_fwd_base HB :=
  let H := fresh "HBT" in
  lazymatch type of HB with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd _ _ _ _ _ _ _ _ _ _ _ _) => pose proof HB as H
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL _ ?s =>
      lazymatch goal with
      | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd _ ?t _ _ _ _ _ _ _ _ _ _] =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.BRT_start sg AL AD AB F mem0 S p PBL s t _ HB) as H
      end
  end.
Local Ltac br_fwd_step M oth :=
  lazymatch goal with
  | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.BuildTreeModel.bt_upd _ _ _ _ _ _ _ _ _ _ _ _),
    HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH ?F ?S ?p ?PBL,
    HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges ?F ?S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE |- _ =>
      lazymatch M with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs] =>
          let H2 := fresh "HBT" in
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.BRT_other sg AL AD AB F mem0 S p PBL HL _ _ M1 _ _ _ _ _ _ _ _ _ _ a bs H1) as H2;
          specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth));
          clear H1
      end
  end.
Lemma c_pro1A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> GCF m1 Fv FBa mc ->
  (forall i, 0 <= i < 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len BC = 16 -> 0 <= mc < 600 ->
  FBF FBa -> FBM m FBa ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2976) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1544)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x163c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CIN FBa m' m' (U FC DL HP HL HM DP BC OL SL MC) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE
    /\ PRE9 m' FBa BC 8 /\ NSH m' FBa /\ GCF m' Fv FBa mc /\ FBM m' FBa
    /\ P1REGS R FBa mc BC
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBC1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using fx F mem0 mem S p PBL ds ra sp sa t RNG HH.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HLG RBC LBC Hmc HFB0 (MFB & MFS)
         P21 P27 P9.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (GCF_keep m1 m Fv FBa mc HAG0 HLG) as HLGm.
  pose proof HLGm as (C184 & C280 & C160 & C304 & C168 & C256 & C272 & C240 & C176 & HLZ).
  unfold BtA_11.LOCZ in HLZ. repeat (let X := fresh "Z" in destruct HLZ as (X & HLZ)). locz_lit.
  clear HAG0.
  open_ci HC HZ.
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  assert (AP_SSh : apz (S / 2 ^ 3 + 2147450880) 746 (SHF FBa) 12).
  { pose proof HS8 as X1. pose proof H32 as X2. pose proof Ap1 as X3. pose proof BS as X4. pose proof Himg as X5.
    clear - X1 X2 X3 X4 X5. unfold apz in *. destruct X3; [left | right]; Z.div_mod_to_equations; lia. }
  assert (AP_FbW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  assert (AP_FbS : apz (SHF FBa) 12 S 5968)
    by (apply (shadow_apz FBa 96 S 5968 12); [exact HAFB | exact HAS5 | lia | lia]).
  pose proof (RBC 0 ltac:(lia)) as Rb0.
  bd_sh BS 2976. bd_sh BS 2978. bd_sh BS 2980. bd_sh BS 2982. bd_sh BS 2984. bd_sh BS 2986. bd_sh BS 2988.
  run_open btCc1 VBc0 160%nat [false; false; false; false; false; false; false]
      CRD1 [(21, EAdd (EVar 32) (ELit 2976)); (27, ELit 2147450880); (9, EVar 34)]
      [S; T; sa; FBa; mc; 0] FC DL HP DP BC.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  140-141: go_k.
  139: go_o.
  138: go_k.
  137: go_o.
  135-136: go_k.
  134: go_o.
  133: go_k.
  132: go_o.
  130-131: go_k.
  129: go_o.
  128: go_k.
  127: go_o.
  125-126: go_k.
  124: go_o.
  123: go_k.
  122: go_o.
  120-121: go_k.
  119: go_o.
  118: go_k.
  117: go_o.
  115-116: go_k.
  112-114: go_o.
  111: go_k.
  110: go_o.
  109: go_k.
  108: go_o.
  106-107: go_k.
  104-105: go_o.
  103: go_o.
  102: go_o.
  100-101: go_o.
  98-99: go_o.
  96-97: go_o.
  94-95: go_o.
  91-93: go_o.
  89-90: go_o.
  83-88: go_k.
  81-82: go_o.
  80: go_k.
  78-79: go_o.
  77: go_k.
  76: go_o.
  71-75: go_k.
  52-70: go_o.
  50-51: go_k.
  45-49: go_o.
  43-44: go_k.
  38-42: go_o.
  36-37: go_k.
  31-35: go_o.
  29-30: go_k.
  24-28: go_o.
  22-23: go_k.
  20-21: go_o.
  19: go_k.
  14-18: go_o.
  12-13: go_k.
  11: go_o.
  10: go_k.
  8-9: go_o.
  7: go_k.
  5-6: go_o.
  4: go_k.
  1-3: go_o.
  all: try vclose.
  all: lazymatch goal with | H : mstepsF _ _ _ _ |- _ => idtac | |- _ => idtac "LEFT-P1" end.
  assert (AP_FbF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]).
  br_fwd_base HB.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms
      end
  end.
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ ?M _ |- _ =>
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ] | ] | ]
  end.
  1: split; [ apply (trees_rod_clearA_wr _ _ HRC) | ].
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: apply wr_ok_refl.
  1: split; [ apply agree_out_refl
         | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ].
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ ?M _ |- _ =>
          assert (AGM : agree_out [(S, dsl_SIZE); (FBa + 32, 32); (SHF FBa + 4, 4)] m M) by ag3
  end.
  split; [exact (shz_keep3 m _ FBa AGM HAFB AP_SSh HSZ)|].
  split.
  { change 8 with (Z.of_nat 7 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 7) with (Z.of_nat 6 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 6) with (Z.of_nat 5 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 5) with (Z.of_nat 4 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 4) with (Z.of_nat 3 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 3) with (Z.of_nat 2 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    change (Z.of_nat 2) with (Z.of_nat 1 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16A].
    intros j Hj. lia. }
  split; [unfold NSH; repeat split|].
  1: solve [cell_c].
  1: solve [cell_c].
  1: solve [cell_c].
  1: solve [cell_c].
  split; [exact (GCF_keep_out m _ FBa Fv mc AGM Ap3 HAFB HLGm)|].
  split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
  split; [unfold P1REGS; bt_regs_of HR Hfr|].
  all: try (unfold G7; bt_nf; reflexivity).
  split; [exact AGM | bt_fr_weak Hfr].
Qed.
Lemma G7_range : forall BC, 0 <= G7 BC < 2 ^ 32.
Proof using sa S.
  intros BC. assert (H : forall i, 0 <= pb BC i < 65536) by (intros i; unfold pb; apply Z.mod_pos_bound; lia).
  pose proof (H 0). pose proof (H 1). pose proof (H 2). pose proof (H 3). pose proof (H 4). pose proof (H 5).
  pose proof (H 6). unfold G7. change (2 ^ 1) with 2. lia.
Qed.


Lemma shz_keep_cin : forall m1 m FBa X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FBa 96 -> CIN FBa m1 m X ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof using HAS HH RNG sa ra ds mem.
  intros m1 m FBa X HAFB (_ & _ & HAG & _) HZ.
  apply (shz0_agree s6a_segs _ m1 m S dsl_SIZE HAG); [| exact HZ].
  apply shadow_disj_list; [| exact HAS | unfold dsl_SIZE; lia].
  pose proof HAS as X1. unfold GC.
  repeat (apply Forall_cons; [cbn [fst snd]; unfold amem_rng, dsl_SIZE in *; lia|]). apply Forall_nil.
Qed.




Definition CH : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1760)).
Definition btCc2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [CH] [].
Definition CLOBC : list reg := [10; 11; 12; 13; 14; 15; 16]%bv.


Definition CRD2 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2990)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2990)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 7));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2992)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2992)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 8));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2994)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2994)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 9));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2996)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2996)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 10));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2998)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2998)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 11));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3000)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3000)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 12));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3002)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3002)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 13));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3004)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3004)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 14));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

Lemma c_pro2A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc,
  CIN FBa m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  PRE9 m FBa BC 8 -> NSH m FBa -> GCF m Fv FBa mc ->
  (forall i, 0 <= i < 16 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get BC i < 65536) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len BC = 16 -> 0 <= mc < 600 ->
  FBF FBa -> FBM m FBa -> P1REGS regs FBa mc BC ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x163c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1760)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CIN FBa m1 m' (U FC DL HP HL HM DP BC OL SL MC)
    /\ NCX m' FBa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.GenCodesModel.NC BC) /\ NSH m' FBa /\ GCF m' Fv FBa mc /\ FBM m' FBa
    /\ HREGS R FBa mc 0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBC = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using fx F mem0 mem S p PBL ds ra sp sa t RNG HH.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa mc HC HZ HPRE HNS HLG RBC LBC Hmc HFB0 (MFB & MFS) HR0.
  pose proof HLG as (C184 & C280 & C160 & C304 & C168 & C256 & C272 & C240 & C176 & HLZ).
  unfold BtA_11.LOCZ in HLZ. repeat (let X := fresh "Z" in destruct HLZ as (X & HLZ)). locz_lit.
  pose proof (shz_keep_cin m1 m FBa _ (proj1 (proj2 (proj2 HFB0))) HC HZ) as HSZ0.
  destruct HC as (HB & HRC & HAG & MF).
  unfold mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in MF.
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP.
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB)
    as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc).
  clear Hsc Har.
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP.
  assert (AP_SP : apz S 5968 PB PBL) by (unfold apz; lia).
  assert (AP_FS : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia).
  assert (AP_FP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia).
  clear HD HfS HfP.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47)
    by (pose proof HAF as X;
        unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia).
  assert (HAS5 : amem_rng S 5968) by exact HAS. assert (HAS5' : amem_rng S 5968) by exact HAS.
  assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF.
  assert (HRS5 : rng RNG S 5968) by exact HRS. assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  pose proof HRSd2 as HRSd. pose proof HS8 as HS8'. pose proof Htt as Htt'. pose proof Hsa as Hsa'.
  assert (HSZ : shz0 s6a_segs m S 5968) by exact HSZ0.
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  assert (AP_FbW : apz (SHF FBa) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  assert (AP_FbF : apz (SHF FBa) 12 FBa 96)
    by (apply (shadow_apz FBa 96 FBa 96 12); [exact HAFB | exact HAFB | lia | lia]).
  pose proof HR0 as (P10 & P31 & P28 & P29 & P30 & P27 & P9).
  pose proof (G7_range BC) as HG7.
  bd_sh BS 2990. bd_sh BS 2992. bd_sh BS 2994. bd_sh BS 2996. bd_sh BS 2998. bd_sh BS 3000. bd_sh BS 3002.
  bd_sh BS 3004.
  Opaque G7.
  run_open btCc2 VBc0 160%nat [false; false; false; false; false; false; false; false; false; false]
      CRD2 [(10, EVar 37); (31, EAdd (EVar 35) (ELit 32)); (30, EVar 36); (9, EVar 34)]
      [S; T; sa; FBa; mc; G7 BC] FC DL HP DP BC.
  Transparent G7.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  135: go_o.
  133-134: go_k.
  132: go_o.
  131: go_k.
  130: go_o.
  128-129: go_k.
  127: go_o.
  126: go_k.
  125: go_o.
  123-124: go_k.
  122: go_o.
  121: go_k.
  120: go_o.
  118-119: go_k.
  117: go_o.
  116: go_k.
  115: go_o.
  113-114: go_k.
  112: go_o.
  111: go_k.
  110: go_o.
  108-109: go_k.
  107: go_o.
  106: go_k.
  105: go_o.
  103-104: go_k.
  102: go_o.
  101: go_k.
  100: go_o.
  98-99: go_k.
  97: go_o.
  96: go_k.
  92-95: go_o.
  89-91: go_o.
  87-88: go_o.
  80-86: go_k.
  78-79: go_o.
  77: go_k.
  76: go_o.
  75: go_k.
  74: go_o.
  69-73: go_k.
  46-68: go_o.
  45: go_k.
  40-44: go_o.
  39: go_k.
  34-38: go_o.
  33: go_k.
  28-32: go_o.
  27: go_k.
  22-26: go_o.
  21: go_k.
  16-20: go_o.
  15: go_k.
  13-14: go_o.
  12: go_k.
  9-11: go_o.
  8: go_k.
  7: go_o.
  6: go_k.
  1-5: go_o.
  all: try vclose.
  all: lazymatch goal with | H : mstepsF _ _ _ _ |- _ => idtac | |- _ => idtac "LEFT-P2" end.
  br_fwd_base HB.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => br_fwd_step M ltac:((rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [ solve [sep_apz] | oth_c HFf HFB HFBs ])) end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms
      end
  end.
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ ?M _ |- _ =>
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ] | ] | ]
  end.
  1: split; [ apply (trees_rod_clearA_wr _ _ HRC) | ].
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: (apply wr_ok_wbytes;
                                             [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                                 rewrite ?length_Z_to_le_bytes in Hx;
                                                 cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                                                 first [apply MS; lia | apply MP; lia | apply MF; lia
                                                       | apply MFB; lia | apply MFS; lia]
                                               | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
  1: apply wr_ok_refl.
  1: split; [ unfold GC;
                                              repeat (apply agree_out_wbytes;
                                                      [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                                        | rewrite ?length_Z_to_le_bytes;
                                                          apply sub_franges_later; apply sub_franges_here; cbn; lia ]);
                                              exact HAG
         | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ].
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ ?M _ |- _ =>
          assert (AGN : agree_out [(FBa + 32, 32)] m M)
            by (repeat (apply agree_out_wbytes;
                        [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                          | rewrite ?length_Z_to_le_bytes; apply sub_franges_here; cbn; lia ]);
                apply agree_out_refl)
  end.
  split.
  { intros i Hi. apply (fun H : PRE9 _ FBa BC 16 => H i ltac:(lia)).
    change 16 with (Z.of_nat 15 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 15) with (Z.of_nat 14 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 14) with (Z.of_nat 13 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 13) with (Z.of_nat 12 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 12) with (Z.of_nat 11 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 11) with (Z.of_nat 10 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 10) with (Z.of_nat 9 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    change (Z.of_nat 9) with (Z.of_nat 8 + 1).
    apply PRE9_write; [exact RBC | lia | lia | | lia | cbn; lia | bt_nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; unfold G7; eqm16A].
    exact HPRE. }
  split; [unfold NSH in *; destruct HNS as (N4 & N5 & N6 & N7); repeat split|].
  1: solve [cell_c].
  1: solve [cell_c].
  1: solve [cell_c].
  1: solve [cell_c].
  split; [exact (GCF_keep_nc m _ FBa Fv mc AGN Ap3 HLG)|].
  split; [split; intros x Hx; repeat (apply wbytes_grows); first [apply MFB; exact Hx | apply MFS; exact Hx]|].
  split; [cregs HR Hfr|].
  all: try (f_equal; rewrite ?Z.mod_small by lia; lia).
  bt_fr_weak Hfr.
Qed.
End Walk.
End FXG.
