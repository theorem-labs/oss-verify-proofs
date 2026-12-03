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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1 BuildTree6u_2 BuildTree6u_pq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac clear_nonarith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | _ \/ _ => fail | _ <> _ => fail
             | _ => lazymatch type of T with Prop => clear H end
             end
         end.
Local Ltac bt_div_lia0 ::=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           clear_nonarith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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
Local Ltac run_sym C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in let vbv := eval vm_compute in vb in let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_close := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end.

Section Sm.
Variables (FC DL : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h hl := (U FC DL h hl HM DP BC OL SL MC).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Lemma lor_even1'' : forall k, Z.lor (2 * k) 1 = 2 * k + 1.
Proof using S sa.
  intros k.
  assert (L : Z.land (2 * k) 1 = 0).
  { replace 1 with (Z.ones 1) by reflexivity. rewrite Z.land_ones by lia. rewrite Z.pow_1_r.
    rewrite Z.mul_comm. apply Z.mod_mul. lia. }
  rewrite <- (Z.lxor_lor _ _ L). rewrite <- (Z.add_nocarry_lxor _ _ L). reflexivity.
Qed.

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : BuildTree6u_pq.PQ _ _ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i))
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i))
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

Definition SCOM (R : bvmap 5 word) (node : Z) : Prop :=
  getr R 14 = zw (T + 4 * node) /\ getr R 22 = zw ((T + 4 * node) / 2 ^ 3 + 2147450880)
  /\ getr R 15 = zw (S + 5308 + node) /\ getr R 5 = zw ((S + 5308 + node) / 2 ^ 3 + 2147450880)
  /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).

Definition SHA (R : bvmap 5 word) (hl' node j k : Z) : Prop :=
  SCOM R node /\ getr R 21 = zw j /\ getr R 16 = zw hl' /\ getr R 19 = zw k.

Definition SMA (R : bvmap 5 word) (node j' k : Z) : Prop :=
  SCOM R node /\ getr R 17 = zw j' /\ getr R 21 = zw j' /\ getr R 19 = zw k.

Definition SXA (R : bvmap 5 word) (node k : Z) : Prop :=
  getr R 14 = zw (S + 3008 + 4 * k) /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).

Definition SP0 : list (Z * expr) :=
  [(14, EAdd (EVar 33) (EMul (ELit 4) (EVar 35)));
   (22, EAdd (EShr (EAdd (EVar 33) (EMul (ELit 4) (EVar 35))) 3) (ELit 2147450880));
   (15, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35));
   (5, EAdd (EShr (EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35)) 3) (ELit 2147450880));
   (29, EVar 35); (13, EAdd (EVar 32) (ELit 3012));
   (6, EAdd (EShr (EAdd (EVar 32) (ELit 3012)) 3) (ELit 2147450880)); (12, ELit 1);
   (7, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (26, ELit 2147450880);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (9, EVar 38); (24, EAdd (EVar 32) (ELit 5304));
   (30, EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880))].

Definition VBs3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 600);
   (38%nat, 2 ^ 63)].

Local Ltac sregs HR Hfr := bt_regs_of HR Hfr; try (f_equal; f_equal; f_equal; lia).

Definition SI : Z := (addr! (AddrAS.f_build_tree + 0xb40)).
Definition btCs0 : cfg := CFG FB [] [EVar 1%nat] [SI] [].

Lemma s_proA : forall regs m hl' node,
  0 <= hl' < 600 -> 0 <= node < tsize t ->
  BtA_6.N3QREGS S sa t regs hl' node ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb38)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
    /\ SHA R hl' node 2 1
    /\ (forall r : reg, reg_in r [19; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m hl' node Hhl Hnode HR0.
  destruct HR0 as ((P16 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30 & P22 & P15 & P5)
                   & P14).
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Htt as Htt'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold BT_FRAME6a in Hsp'.
  run btCs0 VBs3 10%nat (@nil bool) (@nil (option expr))
      (SP0 ++ [(16, EVar 37)]) [S; T; 0; node; 0; hl'; sa] (tree_fc ds t) (tree_dl ds t) (ds_heap ds) (ds_depth ds) (ds_bl_count ds).
  bt_blk_nomem Hms ltac:(split; [unfold SHA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
Qed.

Definition SS : Z := (addr! (AddrAS.f_build_tree + 0xc0c)).
Definition btCs1 : cfg := CFG FB [] [EVar 1%nat] [SS] [].
Definition PPs1 : list (Z * expr) := SP0 ++ [(21, EVar 34); (16, EVar 37); (19, EVar 36)].
Definition CLOBS1 : list reg := [1; 10; 16; 17; 21; 23; 25]%bv.

Lemma s_hA_c1 : forall regs m1 m h hl' node j k,
  j < hl' -> arr_get FC (arr_get h (j + 1)) < arr_get FC (arr_get h j) ->
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
    /\ SMA R node (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBS1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j k CjP P1 HC HZ HPQ HLh HR0 Hk Hjk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as ((P14 & P22 & P15 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30)
                   & P21 & P16 & P19).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl') as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (lor_even1'' k) as Hor. rewrite <- Hjk in Hor.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [BuildTree6u_1.stF]; exact Vj1).
    unfold BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + run btCs1 VBs3 40%nat [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EVar 34)))]
          PPs1 [S; T; j; node; k; hl'; sa] FC DL h DP BC.
      bt_blk_nomem Hms ltac:(split; [unfold SMA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
    + exfalso; clear - P1 C1; lia.
  - exfalso; clear - CjP Cj; lia.
Qed.

Lemma s_hA_c2 : forall regs m1 m h hl' node j k,
  j < hl' -> arr_get FC (arr_get h j) <= arr_get FC (arr_get h (j + 1)) -> arr_get FC (arr_get h (j + 1)) = arr_get FC (arr_get h j) ->
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
    /\ SMA R node (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBS1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j k CjP P1 P2 HC HZ HPQ HLh HR0 Hk Hjk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as ((P14 & P22 & P15 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30)
                   & P21 & P16 & P19).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl') as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (lor_even1'' k) as Hor. rewrite <- Hjk in Hor.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [BuildTree6u_1.stF]; exact Vj1).
    unfold BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + exfalso; clear - P1 C1; lia.
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * destruct (Z.leb_spec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [C3|C3].
        -- run btCs1 VBs3 50%nat [false; false; false; false; false; true; false; false; false; true]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPs1 [S; T; j; node; k; hl'; sa] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold SMA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
        -- run btCs1 VBs3 50%nat [false; false; false; false; false; true; false; false; false; false]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPs1 [S; T; j; node; k; hl'; sa] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold SMA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
      * exfalso; exact (C2 P2).
  - exfalso; clear - CjP Cj; lia.
Qed.

Lemma s_hA_n2 : forall regs m1 m h hl' node j k,
  j < hl' -> arr_get FC (arr_get h j) <= arr_get FC (arr_get h (j + 1)) -> arr_get FC (arr_get h (j + 1)) <> arr_get FC (arr_get h j) ->
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
    /\ SMA R node (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBS1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j k CjP P1 P2 HC HZ HPQ HLh HR0 Hk Hjk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as ((P14 & P22 & P15 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30)
                   & P21 & P16 & P19).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl') as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (lor_even1'' k) as Hor. rewrite <- Hjk in Hor.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [BuildTree6u_1.stF]; exact Vj1).
    unfold BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + exfalso; clear - P1 C1; lia.
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * exfalso; exact (P2 C2).
      * run btCs1 VBs3 40%nat [false; false; false; false; false; true; true]
            [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34)))]
            PPs1 [S; T; j; node; k; hl'; sa] FC DL h DP BC.
        bt_blk_nomem Hms ltac:(split; [unfold SMA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
  - exfalso; clear - CjP Cj; lia.
Qed.

Lemma s_hA_ge : forall regs m1 m h hl' node j k,
  hl' <= j ->
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
    /\ SMA R node (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBS1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j k CjP HC HZ HPQ HLh HR0 Hk Hjk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as ((P14 & P22 & P15 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30)
                   & P21 & P16 & P19).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl') as [Cj|Cj]; cbn [andb].
  - exfalso; clear - CjP Cj; lia.
  - run_sym btCs1 VBs3 20%nat [true] (@nil (option expr)) PPs1 [S; T; j; node; k; hl'; sa] FC DL h DP BC.
    all: run_close.
    bt_blk_nomem Hms ltac:(split; [unfold SMA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
Qed.

Lemma s_hA : forall regs m1 m h hl' node j k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
    /\ SMA R node (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBS1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j k.
  destruct (Z_lt_le_dec j hl') as [E|E]; [| exact (s_hA_ge regs m1 m h hl' node j k E)].
  destruct (Z_lt_le_dec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [E1|E1]; [exact (s_hA_c1 regs m1 m h hl' node j k E E1) |].
  destruct (Z.eq_dec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [E2|E2]; [exact (s_hA_c2 regs m1 m h hl' node j k E E1 E2) | exact (s_hA_n2 regs m1 m h hl' node j k E E1 E2)].
Qed.

Definition SX : Z := (addr! (AddrAS.f_build_tree + 0xd90)).
Definition btCs2 : cfg := CFG FB [] [EVar 1%nat] [SI; SX] [].
Definition PPs2 : list (Z * expr) := SP0 ++ [(17, EVar 34); (21, EVar 34); (19, EVar 36)].
Definition CLOBS2 : list reg := [10; 14; 16; 17; 19; 21; 23]%bv.

Local Ltac ceqs := first [ reflexivity | f_equal; bt_nf; bt_vfix; first [reflexivity | lia] ].
Local Ltac fins Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqs
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.
Local Ltac fins0 Hms HB HRC HAG MF tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | tregs ]
  end.

Lemma s_mA : forall regs m1 m h hl' node j' k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SMA regs node j' k -> 1 <= k < j' -> j' <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xc0c)) : word) m s6a_rom)
            (mkst R (if BuildTree6u_pq.smal FC DP node (arr_get h j') then ((waddr! (AddrAS.f_build_tree + 0xd90)) : word)
                     else if 2 * j' <=? hl' then ((waddr! (AddrAS.f_build_tree + 0xb40)) : word)
                     else ((waddr! (AddrAS.f_build_tree + 0xd90)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (if BuildTree6u_pq.smal FC DP node (arr_get h j') then h else arr_set h k (arr_get h j')) hl')
    /\ (if BuildTree6u_pq.smal FC DP node (arr_get h j') then SXA R node k
        else if 2 * j' <=? hl' then SHA R hl' node (2 * j') j' else SXA R node j')
    /\ (forall r : reg, reg_in r CLOBS2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node j' k HC HZ HPQ HLh HR0 Hk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as ((P14 & P22 & P15 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30)
                   & P17 & P21 & P19).
  node h j' Vj Rj PFj PDj.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC node = arr_get FC node)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP node = arr_get DP node)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC node) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - run btCs2 VBs3 40%nat [false; false; false; true; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
         RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0)]
        PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
    fins0 Hms HB HRC HAG MF ltac:(split; [unfold SXA; sregs HR Hfr | bt_fr_weak Hfr]).
  - destruct (Z.eqb_spec (arr_get FC node) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP node) (arr_get DP (arr_get h j'))) as [C3|C3].
      * run btCs2 VBs3 50%nat [false; false; false; false; false; false; false; true; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
             RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0)]
            PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
        fins0 Hms HB HRC HAG MF ltac:(split; [unfold SXA; sregs HR Hfr | bt_fr_weak Hfr]).
      * destruct (Z.leb_spec (2 * j') hl') as [C4|C4].
        -- run btCs2 VBs3 60%nat [false; false; false; false; false; false; false; false; false; false; true]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
              PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
           fins Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold SHA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
        -- run btCs2 VBs3 60%nat [false; false; false; false; false; false; false; false; false; false; false; false]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0)]
              PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
           fins Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold SXA; sregs HR Hfr | bt_fr_weak Hfr]).
    + destruct (Z.leb_spec (2 * j') hl') as [C4|C4].
      * run btCs2 VBs3 60%nat [false; false; false; false; true; false; false; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
            PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
        fins Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold SHA, SCOM; sregs HR Hfr | bt_fr_weak Hfr]).
      * run btCs2 VBs3 60%nat [false; false; false; false; true; false; false; false; false]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0)]
            PPs2 [S; T; j'; node; k; hl'; sa] FC DL h DP BC.
        fins Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold SXA; sregs HR Hfr | bt_fr_weak Hfr]).
Qed.

End Sm.
End Walk.
End FXG.
