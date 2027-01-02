




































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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BtA_18 () := KReplay.lz_vm "##?fI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E16MemRel9!s7$_outC<!ssZ4D17b4DUAU3Tr23D6A5BtA_12GBC>!szl6!sz$83FXG4Walk3GCF!v^25Logic3and!vW/!sA-2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xk>Z!xF?1Z01!t&<2le!sB<3sub!yEG1!x]f4cell!xXn6Segs6a8s6a_segs!u[=addK!{U;3nat!vy/!sE7!vz=3div!sC=powC:!ufZ8ZlibSpec6zmodel9TreeModel4toff!vfo!{D$14LOCZK!{<<1!|^~<spill_keep18C4!vm&9micromega9SatDivModCZ_mod_nonneg!s,&!x&<4list01I!sw5:ZM!s1';!w{%!uG$!}q4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF1K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#8B:1!wO=bool!#>/-!sF81!tZA=!tZ0C!z?<4find".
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
  ltac2:(KReplay.run1z (kr_t_BtA_18 ()) [] "#+jMp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;Q10Q11Q15O1O1O1pB1!t1$9Q19g002]S1:Q!s%$g003;g004Hp,1Sp,2saO2f4f3O3g005\S1;f5f3f2f1O4p,3Hsag007;S1<g007VS1=!sl%80S1>!sf$g008PS1?Q!tc%@O2S1Ag008nS1BO3Q!s`$9LS1Cg009hS1Dp,2spQ1?g00:ES1EQ!s%9!up&FO1S1GO1S1H!uT%O1S1IO1O2!u5&Q1C!s0$Q!t$,!vi2Q1G!s_'JO1S1K!s4$2!s$%!to%:jS1Lg00<2S1Mf7g00=MS1N!t#&!sw/!tn+2!tq+OO1S1PO1S1QO1S1R!t;'SO2S1Tg00=jS1UQ!s%7g00>I!uN'!uV,VQ1Ng00>hS1Wf4g00?ES1X!tW'!tE&Y!s6$!vH'O2S1ZO2!ut7!s%A!wC8!tb4!s$AS1[O2O5Q1<Q1LQ1Mf7Q!v[>!{-$\!sd/]O2S1^Q!un$Q1W!sc$1S!uB7EQ!v~'!s$+2S1_Q!ur%[O2S1`!tWF!s%%!x#$aO1S1bO1S1cO1S1dO1S1eO1S1fO2S1g!tc%f4Q1@!uYH!u\+!}i$h!uZ,i!s,%jO2S1k!s|%p,1Sg00?bp,1t!u@%l!vdIa!v\/mO2S1nQ1Vf3!sdC8O1S1o!s]%pO2S1q!tX$B!uOI!wz&S1r!s,%sO2S1t!sh$D!s%$XQ!zT&!t6$u!zM&3O1O2Q1lO2S1v!t8=KO1S1wO2S1xQ1Vf4!tbI!}-$y!t^%z!s,%{O2S1|Q1Vf5O5g00A:S1}!#5G'f7O3!~['!~c,;f7f6f5f4O4f1!tC&9Q1T!zR+f6!yz,!th/:Q!zw&`!s<2!yP'7!yP4:Q!xo&l!s<2!x2$6!s;2!wh6:Q!w<&v!s<2!vW$7!s;2!v$$8O5Q!u{/:!u{7!s[';!uJ8;!uJ,8!uJ4;!uJ8;!uJ&7!s;2!uJ6;!uJ8;!uJ&8!s;2!uJ$9!uJ2;!uJ3Q1;f;f:f9f8O4f0!se&=!uT8>!uT,;!uT4>!uT8>!uT&:!s;2!uT6>!uT8>!uT&;!s;2!uT$<!uT2>!uT5!sY'?!u2,<!u24?!u28?!u2&;!s;2!u26?!u28?!u2&<!s;2!u2$=!u22?!u21Q1;f?f>f=f<!w^-A!u<,>!u<4B!u<8B!u<&>!s;2!u<6B!u<8B!u<&?!s;2!u<$@!u<2B!u<3!sW'C!tk8C!tk&?!s;2!tk6C!tk8C!tk&@!s;2!tk$A!tk2C!tk/Q1;fCfBfAf@!w#-E!tu8F!tu&B!s;2!tu6F!tu8F!tu&C!s;2!tu$D!tu2F!tu1!sU'G!tS&!sj0G!tS8G!tS8G!tS&D!s;2!tS$E!tS2G!tS,Q1;fGfFfEfD!vH-I!t]&E!st/J!t]8J!t]8J!t]&G!s;2!t]$H!t]2J!t]/!sS'K!t<8K!t<8K!t<&H!s;2!t<$I!t<2K!t<'Q1;fKfJfIfH!uq-M!tF8N!tF8N!tF&K!s;2!tF$L!tF2N!tF,!sQ'O!s|8O!s|&L!s;2!s|$M!s|2O!s|%Q1;fOfNfMfL!uB-Q!t-8R!t-&O!s;2!t-$P!t-2R!t-'!sO'S!sd&P!sd/S!sd&Q!sd2SO3!tj%SfRfQfP!tj-U!sn&R!sn/V!sn&T!sn2V!sn%!sM'W!sM&U!sM2WO3Q1;fWfVfUfT!t;-Y!sW&W!sW2ZO3!s|,[!#BB2e!#B,$~O2S20!vf$NQ1_Q1YO2S21!u-/[!#B}8!#Np+22O2S23!sk'WQ21!#I%,24!ssF!#N1$hO1S25!#F|,26O2S27!tm-?Q14O1O2S28!s}F!s%%FO1S29O1S2:O1S2;O1S2<!t-%=O2S2>!u0-8!u0/?!u0I6!u$/@O2S2A!u$12!#O0+S2B!u5%C!v4K2BO1S2D!t2/EO2S2F!u+-C!u+/G!t$H29!sx/HO2S2I!u+15O1S2JO2S2K!sx=iO1S2LO2S2M!t^-K!t^/N!u`IE!u`&O!tf/PO2S2Q!tf1a!v_%R!s}=rO1S2SO2S2!#IY+Q2R!tc/U!yTH2DO1S2VO1S2WO1S2X!td%!|2$Z!td0!wg$2S2[!s~=JO1S2\O2S2]!td-[!td/^!tdE!|-%S2_!s,%`O2S2a!tY19!tY%b!ssFOO1S2c!w4'dO2S2e!tk-b!tk/f!sv=oO1S2gO2S2h!wr16O1S2iO2S2j!sd=zO1S2kO2S2l!tJ-j!tJ/m!sd<2<O1S2nO2S2o!u}15!u}%p!sa=_O1S2qO2S2r!tG-p!tG/s!sd=XO1S2tO2S2u!uk1b!tG%v!sa=;O1S2wO2S2x!tG-v!tG/y!vN=dO1S2zO2S2{!tG1y!tG%|!sa=cO1S2}O2S2~!tG-|!tG-30!sd:uO2S31!w%1VO1S32O2S33!s\9!sC%4!t:,33!t:/5!vA=WO1S36O2S3!#8M0!zl$2S3!#8M9!z'$39!t?-!#7x-3:!t?:@O2S3;!t71:!t7%<O5!t45JO2S3=!t4-<!t4/>O5!#G-+!s$MQ1;f[fZfYfX!#=u,]Q!#=6$!#='0^Q!#<_$!#<L0^Q!#;s$!#;c0^Q!#;%$!#:n0^Q!#:E$!#:$0^Q!#9O$!#9<0^Q!#8k$!#8X0^Q!#8C$!#800^Q!#7W$!#7G0^Q!#72$!#6w0^Q!#6E$!#650^Q!#5x$!#5e0^Q!#5>$!#5-0^Q!#4_$!#4L0^Q!#47$!#3|0^Q!#3g$!#3T0^Q!#3?$!#3/0^Q!~r%!~_1^Q!~J%!~:1^Q!}}%!}j1^Q!}U%!}E1^Q!}0%!|u1^Q!|h%!|U1^Q!|H%!|51^Q!{x%!{h1^Q!{[%!{H1^Q!{;%!{'-^Q!zv%!zc]!t''_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA8_!zA5_!zA`Q1;f_f^f]f\!#5|,a!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK8b!zK5b!zKb!t%'c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%8c!z%5c!z%^Q1;fcfbfaf`!#5L,e!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z38f!z35f!z3`!t#'g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi8g!yi5g!yi\Q1;fgfffefd!#4t,i!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys8j!ys5j!ys^!s}'k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ8k!yQ5k!yQZQ1;fkfjfifh!#4D,m!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[8n!y[5n!y[\!s{'o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y98o!y95o!y9XQ1;fofnfmfl!#3l,q!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC8r!yC5r!yCZ!sy's!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy8s!xy5s!xyVQ1;fsfrfqfp!#3<,u!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'8v!y'5v!y'X!sw'w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa8w!xa5w!xaTQ1;fwfvfuft!~d-y!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk8z!xk5z!xkV!su'{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI8{!xI5{!xIRQ1;f{fzfyfx!~4-}!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS8~!xS5~!xST!ss&p+01@!x47!s?&!x75!s?&!x:5!s?&!x=5!s?&!x@5!s?&!xC5!s?&!xF5!s?&!xI5!s?&!xL5!s?&!xO5!s?&!xR5!s?&!xU5!s?&!xX5!s?%!x[6!s?&!x^5!s?&!xa5!s?&!xd5!s?&!xg2!s<&!xjNQ1;!s[$f~f}f|!~@,p+01B!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw;C!xw8C!xwR!sw-D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO;D!xO8D!xON!~F&Dp+01Cp+01Bp+01A!~O1F!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe;G!xe8G!xeP!su-H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x4;H!x48H!x4L!}q&Hp+01Gp+01Fp+01E!}q1J!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ;K!xJ8K!xJN!ss-L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq;L!wq8L!wqJ!};&Lp+01Kp+01Jp+01I!};1N!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/;O!x/8O!x/L!sq-P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV;P!wV8P!wVH!|]&Pp+01Op+01Np+01M!|]1R!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl;S!wl8S!wlJ!so-T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;;T!w;8T!w;F!|#&T!wk$p+01Rp+01Q!|#1V!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ;W!wQ8W!wQH!sm-X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx;X!vx8X!vxD!{I&X!wN$p+01Vp+01U!{I1Z!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w6;[!w68[!w6F!sk-\!v];\!v];\!v];\!v];\!v];\!v];\!v];\!v];\!v];\!v];\!v]8\!v]B!zk&\!w1$p+01Zp+01Y!zk1^!vs;_!vs;_!vs;_!vs;_!vs;_!vs;_!vs;_!vs;_!vs;_!vs;_!vs8!${BB!si0`!vB;`!vB;`!vB;`!vB;`!vB;`!vB;`!vB;`!vB;`!vB;`!vB8`!vB@!z5&`!vl$p+01^p+01]!z51b!vX;c!vX;c!vX;c!vX;c!vX;c!vX;c!vX;c!vX;c!vX;c!vX8!$sh@!sg0d!v#;d!v#;d!v#;d!v#;d!v#;d!v#;d!v#;d!v#;d!v#8d!v#>!yW&d!vO$p+01bp+01a!yW1f!v=;g!v=;g!v=;g!v=;g!v=;g!v=;g!v=;g!v=;g!v=8!$l0>!se0h!ud;h!ud;h!ud;h!ud;h!ud;h!ud;h!ud;h!ud8h!ud<!xy&h!v2$p+01fp+01e!xy1j!uz;k!uz;k!uz;k!uz;k!uz;k!uz;k!uz;k!uz8!$dJ<!sc0l!uI;l!uI;l!uI;l!uI;l!uI;l!uI;l!uI8l!uI:!xC&l!um$p+01jp+01i!xC1n!u_;o!u_;o!u_;o!u_;o!u_;o!u_;o!u_8!$\^:!sa/20!u-:20!u-:20!u-:20!u-:20!u-:20!u-720!u-8!we%20!uP$!wQ$p+01m!we022!uD;3!uD;3!uD;3!uD;3!uD;3!uD83!uD:!s_-4!tk;4!tk;4!tk;4!tk;4!tk84!tk6!w/&4!u3$!vs$p+021!w/16!u%;7!u%;7!u%;7!u%;7!u%87!u%8!s]-8!tP;8!tP;8!tP;8!tP88!tP4!vQ&8!tn$!v=$p+025!vQ1:!tf;;!tf;;!tf;;!tf8;!tf6!s[-<!t5;<!t5;<!t58<!t52!us&<!tQ$!u_$p+029!us1>!tK;?!tK;?!tK8?!tK4!sY-!$=,:2!$=,72!$=,0!u=&@!t4$!u%$p+02=!u=1B!t0;!$8>72!$8>0!sW0!$3F72!$3F-!t_&D!so$!tK$p+02!$2~02F!sm8!$-N-S3?g00BQS3@!sG/!&3L,p+02E!%\6-A!uS2G!&-[,S3B!sB3!&&?%!sm&@O2S3CO5S3D!sO3!%~g'S3E!sB3nQ1V!ue$O5S3F!sD3!%y4'S3G!sB3!%w4'S3H!sB3x!s|&EO5S3I!sD3|!sD&FO5S3J!sD2!%^<+S3K!sB3!%OZ'S3L!sB3!{N$28O5S3M!sB3!%3v'S3N!sB3!$~t'S3O!sB3!$rJ'S3P!sB3!$fP'S3Q!sB3!$[-'S3R!sB3!$P<'S3S!sB3!$E;'S3T!sB3!$:-'S3U!sB3!$/W'S3V!sB3!#}^'S3W!sB3!#tC'S3X!sB3!#k^'S3Y!sB3!#cW'S3Z!sB3!#\-'S3[!sB3!#U;'S3\!sB3!#N~'S3]!sB3!#IG'S3^!sB3!#DF'S3_!sB3!#?{'S3`!sB2!#<6+S3a!sB3!#9#'S3b!sB3!#6N'S3c!sB3!#4S'S3d!sB3!#36'S3eQ3?O2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2g00BlS49p+02H!uE%1TQ3Ap+02Cg00DTS4:p,1S!%jH$4;Q1CQ1Bp,1SO2!s2%!s@$!s1&1>!sR+O2!&QW$!&Q]%4<Q4:!%kj,4=!sp'!&OE&!sf$@!s1,A!sh3>!&QK$EES4?g00EeS4@O1g00FQS4AQ!s3&G1Q1:f!ut$Bg00GOS4CQ1:!sB%mS4Dg00HQS4E!s;'I<S4Fg00I[S4GQ4Gg00J;S4Hg00J[S4I!tD%KFQ1:Q1!vj$Jg00KiS4Kg00LPS4LQ1:Q!s<$M3S4M!sO$SO2O3S4NO4g00MVS4OO7g00N6Q!tH&Q4HO2S4Pg00NXf0f2g00OJg00OdS4Qg00PDS4RO2Q1=Q!s6%df0f2O2Q4RO3dg00QP!t8$Bf1O3O4S4Si204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$Cf0Q1Nf0!u6$S4T!wI$123f0!wn%1i247__arith!sk$4i256__sat9!s6$5i267!s6$10!s7$6Q4;Q4<Q4=Q!x/$Q4?!wp$Q!wx&Q4BQ!wg&Q4D!v;,FQ!wS$Q4HQ!wI$Q!w+&NQ!w#%!zM%UO3Q4K!sB'J!sB&!&#w2Q!&#o,4V!w_%WO4Q4OO7Q4PQ4S!vP%!vD%!v;%!v3/Q1NQ4T!{N&Nf0Q4VO2S4X!v<4!v1%!v#%!ut%p+02>O8Q3@Q3BQ48Q!|y1^Q1`!|y$!vDlJ!v-7]!uj%Y!ujN!xw+]O2S4Z!uaF!xWrYQ!xL+!wrTZ!wr%!whL:!wh&DQ47!wh2gQ3C!wh~!wh'f!wh%[!whWfO2S4\!wh~!wh:[!wh^\!whR6!wh&EQ46!wh2kQ1l!wh~!wh'j!wh%]!whWjO2S4^!wh~!wh:]!wh^^!whR2!wh&FQ45!wh2np!#N4'!wj~:Q1m!wj%_!wjWmO2S4`!wj~!wj:_!wj^`!wjQ1n!wj&GQ44!wj2qQ1B!wh~!wh'p!wh%a!whWpO2S4b!wh~!wh:a!wh^b!whRj!wh&HQ43!wh2tQ1v!wh~!wh's!wh%c!whWsO2S4d!wh~!wh:c!wh^d!whRf!wh&IQ42!wh2xp+02E!wj~!wj'w!wj%e!wjWwO2S4f!wj~!wj:e!wj^f!wjRb!wj&JQ41!wj2|p+02F!wj~!wj'{!wj%g!wjW{O2S4h!wj~!wj:g!wj^h!wjR^!wj&KQ40!wj120Q21!wh~!wh'~!wh%i!whW~O2S4j!wh~!wh:i!wh^j!whRZ!wh&LQ3~!wh23Q!#t|$!wh~1:Q22!wh%k!whV22O2S4l!wh~!wh:k!wh^l!whRV!wh&MQ3}!wh27Q!#v;$!wh~1:Q26!wh%m!whW6O2S4n!wh~!wh:m!wh^n!whRR!wh&NQ3|!wh2>Q!#ul$!wh~1:Q2=!wh%o!whW=O2S4p!wh~!wh:o!wh^p!whRN!wh&OQ3{!wh2AQ2!#[B~!#[B%2@!wh%q!whW@O2S4r!wh~!wh:q!wh^r!whRJ!wh&PQ3z!wh2FQ2G!wh~!wh'E!wh%s!whWEO2S4t!wh~!wh:s!wh^t!whRF!wh&QQ3y!wh2IQ2K!wh~!wh'H!wh%u!whWHO2S4v!wh~!wh:u!wh^v!whRB!wh&RQ3x!wh2MQ2N!wh~!wh'L!wh%w!whWLO2S4x!wh~!wh:w!wh^x!whNf}!we&SQ3w!we2QQ2R!we~!we'P!we%y!weWPO2S4z!we~!we:y!we^z!weOy!we&TQ3v!we2TQ2U!we~!we'!$#5%{!weWSO2S4|!we~!we:{!we^|!weOu!we&UQ3u!we2ZQ2[!we~!we'Y!we%}!weWYO2S4~!we~!we:}!we^~!weOq!we&VQ3t!we2]Q2^!we~!we'\!we$50!weW\O2S51!we~!we950!we]51!weOm!we&WQ3s!we2aQ2b!we~!we'`!we%2!weW`O2S53!we~!we:2!we^3!weOi!we&XQ3r!we2eQ2f!we~!we'd!we%4!weWdO2S55!we~!we:4!we^5!weOe!we&YQ3q!we2hQ2j!we~!we'g!we%6!weWgO2S57!we~!we:6!we^7!weOa!we&ZQ3p!we2lQ2m!we~!we'k!we%8!weWkO2S59!we~!we:8!we^9!weO]!we&[Q3o!we2oQ2p!we~!we'n!we%:!weWnO2S5;!we~!we::!we^;!weOY!we&\Q3n!we2rQ2s!we~!we'q!we%<!weWqO2S5=!we~!we:<!we^=!weOU!we&]Q3m!we2uQ2!$2K~!$2K%2t!we%>!weWtO2S5?!we~!we:>!we^?!weOQ!we&^Q3l!we2xQ2y!we~!we'!$2F$5@!weWwO2S5A!we~!we:@!we^A!weOM!we&_Q3k!we2{Q2|!we~!we'z!we%B!weWzO2S5C!we~!we:B!we^C!weOI!we&`Q3j!we2~Q30!we~!we'}!we%D!weW}O2S5E!we~!we:D!we^E!weOE!we&aQ3i!we131Q33!we~!we&1u!we%F!weV1uO2S5G!we~!we:F!we^G!weOA!we&bQ3h!we24Q35!we~!we&3!$6z$5H!weV32O2S5I!we~!we:H!we^I!weO=!we&cQ3g!we27Q3!$6w~!$6w%3!$6w$5J!weW6O2S5K!we~!we:J!we^K!weO9!we&dQ3f!we29Q3:!#9r~!#9r%i!we%L!#9rViO2S5M!we~!we:L!we^M!weO5!we&eQ3?!we2;Q3<!#9r~!#9r%!$6q$5N!#9rV@O2S5O!we~!we:N!we^O!weO1O!$tU13=Q3>!w\~!uO$S5P!|;WJO2S5Q!wT~!wT:P!wT^Q!wTO0O8O4!s$i!%:^%Gp!$XQ&Ep+02DO4ei272HZ!tw$7i283Z25!s3$8f1f0O2n21110!s#$12!s/&!sS'93Z24!s3$9!sSE:3Z23!s3$:!sSE;3Z!v[&;!sSE<3Z2!%$X$<!sSE=3Z2!s3%=!sSE>3Z19!s3$>!sSE?3Z18!s3$?!sSE@3Z17!s3$@!sSEA3Z16!s3$A!sSEB3Z1!x0%B!sSEC3Z1!x0%C!sSED3Z1!x0%D!sSEE3Z1!x0%E!sSEF3Z1!x0%F!sSEG3Z1!s3%G!sSEH2Z!x/%H!sREI2Z!x-%I!sREJ2Z!x,%J!sREK2Z!x+%K!sREL2Z!x'%L!sREM2Z!x&%M!sREN2Z!x%%N!sREO2Z!x$%O!sREP2Z!x#%P!sREQ2Z!s2%Q!sRER1!#4A$R!sQES2C!xQ%S!sR'00!sR3i2T1H!sK$Ti2U2C!xV%U!sW=!sR'V2C!xV%V!tWBTi2W2C!xV%W!s~+!sR<X2C!xV%X!sREY2C!xV%Y!sREZ2C!xV%Z!sRE[2C!xV%[!uRE\2C!xV%\!sR=i2]4Hsa'pB212]i2^2HL!sZ$^i2_3HAG!s3$_i2`2mc!s2$`i2a3FBa!s3$ai2b2Fv!s2$bi2c1m!s1$ci2d2m!tK%do").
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
