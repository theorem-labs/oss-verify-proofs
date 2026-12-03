(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1 BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition slenA (t : tree_id) : Z := match t with TL => 288 | TD => 30 | TB => 1 end.

Lemma stree_has_STPA : forall t, stree_has t = true <-> STP R6a t <> 0.
Proof. intros t. destruct t; cbn; split; intros; try congruence; lia. Qed.

Lemma STP_rodA : forall t, STP R6a t <> 0 ->
  AddrAS.d_static_ltree <= STP R6a t /\ STP R6a t + 2 + 4 * slenA t <= (addr! (AddrAS.d_static_dtree + 0x80)) /\ STP R6a t mod 2 = 0.
Proof. intros t. unfold slenA. destruct t; cbn; intros; repeat split; try lia; reflexivity. Qed.

Lemma stree_dl_boundA : forall t n, 0 <= n < slenA t -> 0 <= arr_get (BuildTree6u_1.stree_dl t) n < 16.
Proof.
  intros t n Hn. unfold BuildTree6u_1.stree_dl. destruct t.
  - pose proof (static_ltree_dl_bound n). lia.
  - pose proof (static_dtree_dl_bound n). lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma stree_cellsA : forall t m, trees_rod_clearA m -> STP R6a t <> 0 ->
  cells s6a_segs m (STP R6a t + 2) 4 2 (slenA t) (arr_get (BuildTree6u_1.stree_dl t)).
Proof.
  intros t m HRC Hst. unfold BuildTree6u_1.stree_dl, slenA. destruct t; cbn [TreesRod.STP].
  - exact (proj2 (static_ltree_cellsA s6a_segs m trodA_ok6a HRC)).
  - exact (proj2 (static_dtree_cellsA s6a_segs m trodA_ok6a HRC)).
  - exfalso. apply Hst. reflexivity.
Qed.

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

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.

Definition PK0 : Z := (addr! (AddrAS.f_build_tree + 0x1378)).
Definition D0 : Z := (addr! (AddrAS.f_build_tree + 0x334)).
Definition btCd : cfg := CFG FB [] [EVar 1%nat] [PK0; D0] [].

Definition VBd : bounds := [(32%nat, 2 ^ 63); (33%nat, 600)].

Lemma c_dispA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC mc,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= HL < 600 ->
  L1REGS regs E mc ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x318)) : word) m s6a_rom)
            (mkst R (if HL <? 2 then ((waddr! (AddrAS.f_build_tree + 0x1378)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m s6a_rom)
    /\ getr R 12 = zw HL
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC mc HC HZ Hhl HR0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  destruct (Z.ltb_spec HL 2) as [Ch|Ch].
  - run btCd VBd 20%nat [true; false] [RVal (ELit 0); RVal (EVar 33)]
        [(11, EAdd (EVar 32) (ELit 5300)); (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880));
         (26, ELit 2147450880)]
        [S; HL] FC DL HP DP BC.
    bt_blk_nomem Hms ltac:(split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]).
  - run btCd VBd 20%nat [true; true] [RVal (ELit 0); RVal (EVar 33)]
        [(11, EAdd (EVar 32) (ELit 5300)); (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880));
         (26, ELit 2147450880)]
        [S; HL] FC DL HP DP BC.
    bt_blk_nomem Hms ltac:(split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]).
Qed.

Definition PKREGS (R : bvmap 5 word) (hl mc : Z) : Prop :=
  getr R 12 = zw hl /\ getr R 21 = zw mc /\ getr R 13 = zw (S + 3008) /\ getr R 14 = zw 2 /\ getr R 6 = zw 1
  /\ getr R 7 = zw ((S + 5912) / 2 ^ 3 + 2147450880) /\ getr R 31 = zw (S + 5308)
  /\ getr R 19 = zw ((S + 5920) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300)
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880 /\ getr R 18 = zw T
  /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912) /\ getr R 9 = zw sa.

Definition PKS : Z := (addr! (AddrAS.f_build_tree + 0x13b4)).
Definition btCs : cfg := CFG FB [] [EVar 1%nat] [PKS] [].

Definition VBs : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32)].
Definition CLOBS : list reg := [5; 6; 7; 10; 13; 14; 19; 21; 31]%bv.

Lemma c_setupA : forall regs regs0 m1 m X Fv FBa hl mc,
  CI m1 m X -> LOC m1 Fv FBa -> getr regs 12 = zw hl -> L1REGS regs0 E mc -> P2REGS regs0 FBa ->
  (forall r : reg, reg_in r [10; 12]%bv = false -> getr regs r = getr regs0 r) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1378)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word) m s6a_rom)
    /\ PKREGS R hl mc
    /\ (forall r : reg, reg_in r CLOBS = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X Fv FBa hl mc HC HL0 P12 HR0 HP0 Hf0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  destruct HR0 as (P5 & P6 & P7 & P31 & P12' & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  destruct HP0 as (Q9 & Q18 & Q16 & Q20 & Q24 & Q30 & Q25 & Q29).
  clear P12'.
  repeat match goal with H : getr regs0 ?r = _ |- _ => rewrite <- (Hf0 r eq_refl) in H end.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  bt_run btCs VBs 30%nat (@nil bool)
      [RVal (EAdd (EVar 32) (ELit 2047)); RVal (EAdd (EVar 32) (ELit 5920)); RVal (EVar 32)]
      [(9, EVar 33); (15, ELit 4); (20, EAdd (EVar 32) (ELit 5912)); (26, ELit 2147450880)]
      [S; sa; T; STP R6a t] (stF (tree_fc ds t) (tree_dl ds t) (ds_heap ds) (ds_depth ds) (ds_bl_count ds)) RNG.
  bt_blk_nomem Hms ltac:(split; [unfold PKREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

Lemma node_lt2A : forall mc, -1 <= mc < 2 -> Z.land (0 - (if mc <? 2 then 1 else 0)) (szwrap 32 (mc + 1)) = mc + 1.
Proof.
  intros mc H. rewrite (proj2 (Z.ltb_lt mc 2) (proj2 H)). change (0 - 1) with (-1). rewrite Z.land_m1_l.
  apply szwrap_small; lia.
Qed.
Lemma node_ge2A : forall mc, 2 <= mc -> Z.land (0 - (if mc <? 2 then 1 else 0)) (szwrap 32 (mc + 1)) = 0.
Proof. intros mc H. rewrite (proj2 (Z.ltb_ge mc 2) H). apply Z.land_0_l. Qed.

Definition I2REGS (R : bvmap 5 word) (node mc' : Z) : Prop :=
  getr R 10 = zw node /\ getr R 27 = zw mc' /\ getr R 13 = zw (S + 3008) /\ getr R 14 = zw 2 /\ getr R 6 = zw 1
  /\ getr R 7 = zw ((S + 5912) / 2 ^ 3 + 2147450880) /\ getr R 31 = zw (S + 5308)
  /\ getr R 19 = zw ((S + 5920) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300)
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880 /\ getr R 18 = zw T
  /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912) /\ getr R 9 = zw sa.

Definition PKI1 : Z := (addr! (AddrAS.f_build_tree + 0x13fc)).
Definition btCi1 : cfg := CFG FB [] [EVar 1%nat] [PKI1] [].

Definition VBi1 : bounds := [(32%nat, 2 ^ 63); (33%nat, 600); (34%nat, 600)].
Definition PPi1 : list (Z * expr) :=
  [(12, EVar 33); (21, EVar 34); (13, EAdd (EVar 32) (ELit 3008)); (14, ELit 2); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880)].
Definition CLOBI1 : list reg := [10; 12; 22; 27]%bv.

Local Ltac ceq :=
  first [ reflexivity
        | f_equal; first [ lia | rewrite szwrap_small by lia; lia
                         | rewrite BuildTree6u_2.node_lt2 by lia; reflexivity
                         | rewrite BuildTree6u_2.node_ge2 by lia; reflexivity
                         | rewrite node_lt2A by lia; reflexivity | rewrite node_ge2A by lia; reflexivity ] ].

Lemma c_i1A : forall regs m1 m FC DL HP hl HM DP BC OL SL MC mc,
  CI m1 m (U FC DL HP hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= hl < 2 -> 0 <= mc < 600 ->
  PKREGS regs hl mc ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x13fc)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set HP (hl + 1) (if mc <? 2 then mc + 1 else 0)) (hl + 1) HM DP BC OL SL MC)
    /\ I2REGS R (if mc <? 2 then mc + 1 else 0) (if mc <? 2 then mc + 1 else mc)
    /\ (forall r : reg, reg_in r CLOBI1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC mc HC HZ Hhl Hmc HR0.
  open_ci HC HZ.
  destruct HR0 as (P12 & P21 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  destruct (Z.ltb_spec mc 2) as [Cm|Cm].
  - run btCi1 VBi1 30%nat [true; false; false] [RVal (ELit 0); RVal (ELit 0)] PPi1 [S; hl; mc] FC DL HP DP BC.
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        br_fwdT HB M [KHl; KHeap (hl + 1)] ltac:(bt_oth HFf);
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceq
                            | split; [ bt_rod_tower HRC MS MP MF
                                     | split; [ bt_ag_tower HAG
                                              | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
        end
    end.
    split; [unfold I2REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr].
    all: f_equal; first [rewrite BuildTree6u_2.node_lt2 by lia; reflexivity | rewrite BuildTree6u_2.node_ge2 by lia; reflexivity].
  - run btCi1 VBi1 30%nat [false; false; false] [RVal (ELit 0); RVal (ELit 0)] PPi1 [S; hl; mc] FC DL HP DP BC.
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        br_fwdT HB M [KHl; KHeap (hl + 1)] ltac:(bt_oth HFf);
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceq
                            | split; [ bt_rod_tower HRC MS MP MF
                                     | split; [ bt_ag_tower HAG
                                              | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
        end
    end.
    split; [unfold I2REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr].
    all: f_equal; first [rewrite BuildTree6u_2.node_lt2 by lia; reflexivity | rewrite BuildTree6u_2.node_ge2 by lia; reflexivity].
Qed.

Definition PPi1n : list (Z * expr) :=
  [(12, ELit 0); (21, ELit 18446744073709551615); (13, EAdd (EVar 32) (ELit 3008)); (14, ELit 2);
   (11, EAdd (EVar 32) (ELit 5300)); (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880));
   (26, ELit 2147450880)].

Lemma c_i1nA : forall regs m1 m FC DL HP HM DP BC OL SL MC,
  CI m1 m (U FC DL HP 0 HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  PKREGS regs 0 (-1) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x13fc)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set HP 1 0) 1 HM DP BC OL SL MC)
    /\ I2REGS R 0 0
    /\ (forall r : reg, reg_in r CLOBI1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP HM DP BC OL SL MC HC HZ HR0.
  open_ci HC HZ.
  destruct HR0 as (P12 & P21 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  run btCi1 VBi1 30%nat [true; false; false] [RVal (ELit 0); RVal (ELit 0)] PPi1n [S] FC DL HP DP BC.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M [KHl; KHeap 1] ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try ceq
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
      end
  end.
  split; [unfold I2REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr].
Qed.

Definition btCi2 : cfg := CFG FB [] [EVar 1%nat] [PKS; D0] [].

Definition VBi2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 64);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)].
Definition PPi2 : list (Z * expr) :=
  [(10, EVar 34); (18, EVar 33); (6, ELit 1); (31, EAdd (EVar 32) (ELit 5308));
   (7, EAdd (EShr (EAdd (EVar 32) (ELit 5912)) 3) (ELit 2147450880)); (20, EAdd (EVar 32) (ELit 5912)); (16, EVar 39);
   (19, EAdd (EShr (EAdd (EVar 32) (ELit 5920)) 3) (ELit 2147450880)); (9, EVar 40);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (26, ELit 2147450880); (14, ELit 2); (27, EVar 36)].
Definition CLOBI2 : list reg := [10; 12; 21; 22]%bv.

Local Ltac ceq2 :=
  first [ reflexivity
        | bt_nf; rewrite ?(BuildTree6u_2.stree_pb S t) by lia;
          rewrite ?BuildTree6u_2.wrap64_mod_add, ?BuildTree6u_2.wrap64_mod_sub; first [reflexivity | f_equal; lia] ].

Local Ltac fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceq2
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | split; [unfold PKREGS; bt_regs_of HR Hfr | split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]] ]
      end
  end.

Definition PKI2 : Z := (addr! (AddrAS.f_build_tree + 0x1430)).
Definition btCi2a : cfg := CFG FB [] [EVar 1%nat] [PKI2] [].
Definition PPi2a : list (Z * expr) :=
  [(10, EVar 34); (18, EVar 33); (6, ELit 1); (31, EAdd (EVar 32) (ELit 5308)); (26, ELit 2147450880)].
Definition CLOBI2a : list reg := [10; 12; 21; 22]%bv.

Definition J2REGS (R : bvmap 5 word) (node mc' : Z) : Prop :=
  getr R 21 = zw (4 * node) /\ getr R 27 = zw mc' /\ getr R 13 = zw (S + 3008) /\ getr R 14 = zw 2 /\ getr R 6 = zw 1
  /\ getr R 7 = zw ((S + 5912) / 2 ^ 3 + 2147450880) /\ getr R 31 = zw (S + 5308)
  /\ getr R 19 = zw ((S + 5920) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300)
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880 /\ getr R 18 = zw T
  /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912) /\ getr R 9 = zw sa.

Lemma c_i2aA : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc',
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 -> arr_len FC = tsize t -> arr_len DP = 573 ->
  I2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x13fc)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m' s6a_rom)
    /\ CI m1 m' (U (arr_set FC node (wrap16 1)) DL HP (hl + 1) HM (arr_set DP node (wrap8 0)) BC OL SL MC)
    /\ J2REGS R node mc'
    /\ (forall r : reg, reg_in r CLOBI2a = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' HC HZ Hhl Hmc Hnode LFC LDP HR0.
  open_ci HC HZ.
  destruct HR0 as (P10 & P27 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  run btCi2a VBi2 30%nat [false; false] [RVal (ELit 0); RVal (ELit 0)] PPi2a
      [S; T; node; hl; mc'; 0; 0; 0; sa] FC DL HP DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KFc node; KDepth node]
    ltac:(split; [unfold J2REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

Definition PPi2b : list (Z * expr) :=
  [(21, EShl (EVar 34) 2); (7, EAdd (EShr (EAdd (EVar 32) (ELit 5912)) 3) (ELit 2147450880));
   (20, EAdd (EVar 32) (ELit 5912)); (16, EVar 39);
   (19, EAdd (EShr (EAdd (EVar 32) (ELit 5920)) 3) (ELit 2147450880)); (9, EVar 40);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (26, ELit 2147450880); (14, ELit 2); (27, EVar 36)].

Lemma c_i2A_zl : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  STP R6a t = 0 -> hl + 1 < 2 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * slenA t)) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (shadow_of AddrAS.d__dist_code) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m s6a_rom)
            (mkst R (if hl + 1 <? 2 then ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (wrap64 (OL - 1))
                   (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ getr R 27 = zw mc'
    /\ (forall r : reg, reg_in r CLOBI2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa CsP ChP HC HZ HL0 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.

  let v := eval vm_compute in (shadow_of AddrAS.d__dist_code) in change (shadow_of AddrAS.d__dist_code) with v in HRIs.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0.
  open_ci HC HZ.
  destruct HR0 as (P21 & P27 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAS.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAS.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs].
  - replace (stree_has t) with false
      by (symmetry; destruct (stree_has t) eqn:Es; [exfalso; exact (proj1 (stree_has_STPA t) Es Cs) | reflexivity]).
    clear HZT'.
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch].
    + run btCi2 VBi2 40%nat [false; true; false; true]
          [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW].
    + exfalso; clear - ChP Ch; lia.
  - exfalso; exact (Cs CsP).
Qed.

Lemma c_i2A_zg : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  STP R6a t = 0 -> 2 <= hl + 1 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * slenA t)) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (shadow_of AddrAS.d__dist_code) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m s6a_rom)
            (mkst R (if hl + 1 <? 2 then ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (wrap64 (OL - 1))
                   (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ getr R 27 = zw mc'
    /\ (forall r : reg, reg_in r CLOBI2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa CsP ChP HC HZ HL0 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.

  let v := eval vm_compute in (shadow_of AddrAS.d__dist_code) in change (shadow_of AddrAS.d__dist_code) with v in HRIs.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0.
  open_ci HC HZ.
  destruct HR0 as (P21 & P27 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAS.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAS.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs].
  - replace (stree_has t) with false
      by (symmetry; destruct (stree_has t) eqn:Es; [exfalso; exact (proj1 (stree_has_STPA t) Es Cs) | reflexivity]).
    clear HZT'.
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch].
    + exfalso; clear - ChP Ch; lia.
    + run btCi2 VBi2 40%nat [false; true; false; false]
          [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW].
  - exfalso; exact (Cs CsP).
Qed.

Lemma c_i2A_nl : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  STP R6a t <> 0 -> hl + 1 < 2 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * slenA t)) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (shadow_of AddrAS.d__dist_code) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m s6a_rom)
            (mkst R (if hl + 1 <? 2 then ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (wrap64 (OL - 1))
                   (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ getr R 27 = zw mc'
    /\ (forall r : reg, reg_in r CLOBI2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa CsP ChP HC HZ HL0 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.

  let v := eval vm_compute in (shadow_of AddrAS.d__dist_code) in change (shadow_of AddrAS.d__dist_code) with v in HRIs.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0.
  open_ci HC HZ.
  destruct HR0 as (P21 & P27 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAS.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAS.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs].
  - exfalso; exact (CsP Cs).
  - replace (stree_has t) with true by (symmetry; apply (proj2 (stree_has_STPA t)); exact Cs).
    pose proof (stree_cellsA t m HRC Cs) as Cstl. pose proof (HZT' Cs) as HZTm. clear HZT'.
    pose proof (STP_rodA t Cs) as (Hstr1 & Hstr2 & Hstr4).
    assert (Hsl : 3 <= slenA t) by (unfold slenA; destruct t; cbn in Cs; lia).
    pose proof (stree_dl_boundA t) as Rstl.
    assert (Hnsl : 0 <= node < BuildTree6u_2.slen t)
      by (replace (BuildTree6u_2.slen t) with (slenA t) by (unfold slenA, BuildTree6u_2.slen; destruct t; reflexivity); lia).
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch].
    + run btCi2 VBi2 40%nat [false; false; false; false; false; true]
          [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 6 (EVar 34)); RVal (EAdd (EVar 32) (ELit 5920)); RVal (EVar 38); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KStatW].
    + exfalso; clear - ChP Ch; lia.
Qed.

Lemma c_i2A_ng : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  STP R6a t <> 0 -> 2 <= hl + 1 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * slenA t)) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (shadow_of AddrAS.d__dist_code) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m s6a_rom)
            (mkst R (if hl + 1 <? 2 then ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (wrap64 (OL - 1))
                   (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ getr R 27 = zw mc'
    /\ (forall r : reg, reg_in r CLOBI2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa CsP ChP HC HZ HL0 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.

  let v := eval vm_compute in (shadow_of AddrAS.d__dist_code) in change (shadow_of AddrAS.d__dist_code) with v in HRIs.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0) as (C120 & C144 & C152 & C128 & C64 & C56 & C88 & C96 & C104).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0.
  open_ci HC HZ.
  destruct HR0 as (P21 & P27 & P13 & P14 & P6 & P7 & P31 & P19 & P11 & P28 & P26 & P18 & P16 & P20 & P9).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAS.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAS.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs].
  - exfalso; exact (CsP Cs).
  - replace (stree_has t) with true by (symmetry; apply (proj2 (stree_has_STPA t)); exact Cs).
    pose proof (stree_cellsA t m HRC Cs) as Cstl. pose proof (HZT' Cs) as HZTm. clear HZT'.
    pose proof (STP_rodA t Cs) as (Hstr1 & Hstr2 & Hstr4).
    assert (Hsl : 3 <= slenA t) by (unfold slenA; destruct t; cbn in Cs; lia).
    pose proof (stree_dl_boundA t) as Rstl.
    assert (Hnsl : 0 <= node < BuildTree6u_2.slen t)
      by (replace (BuildTree6u_2.slen t) with (slenA t) by (unfold slenA, BuildTree6u_2.slen; destruct t; reflexivity); lia).
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch].
    + exfalso; clear - ChP Ch; lia.
    + run btCi2 VBi2 40%nat [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 6 (EVar 34)); RVal (EAdd (EVar 32) (ELit 5920)); RVal (EVar 38); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KStatW].
Qed.

Lemma c_i2A : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> LOC m1 Fv FBa ->
  (STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * slenA t)) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (shadow_of AddrAS.d__dist_code) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x1430)) : word) m s6a_rom)
            (mkst R (if hl + 1 <? 2 then ((waddr! (AddrAS.f_build_tree + 0x13b4)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0x334)) : word)) m' s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (wrap64 (OL - 1))
                   (if stree_has t then wrap64 (SL - arr_get (BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ getr R 27 = zw mc'
    /\ (forall r : reg, reg_in r CLOBI2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa.
  destruct (Z.eq_dec (STP R6a t) 0) as [E1|E1]; destruct (Z_lt_le_dec (hl + 1) 2) as [E2|E2].
  - exact (c_i2A_zl regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa E1 E2).
  - exact (c_i2A_zg regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa E1 E2).
  - exact (c_i2A_nl regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa E1 E2).
  - exact (c_i2A_ng regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa E1 E2).
Qed.

End Walk.
End FXG.
