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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Local Lemma b6_apz_in2 : forall a n b m x e y f, apz a n b m -> a <= x -> e <= a + n -> b <= y -> f <= b + m ->
  e <= y \/ f <= x.
Proof. unfold apz. intros. lia. Qed.
Local Lemma b6_apz_in2' : forall a n b m x e y f, apz b m a n -> a <= x -> e <= a + n -> b <= y -> f <= b + m ->
  e <= y \/ f <= x.
Proof. unfold apz. intros. lia. Qed.
Local Lemma b6_shpt_sep : forall a n b l x y e c1 c2, amem_rng a n -> amem_rng b l -> a <= x < a + n -> b <= y ->
  e <= b + l -> c2 = SHB -> c1 = c2 + 1 -> x / 2 ^ 3 + c1 <= y \/ e <= x / 2 ^ 3 + c2.
Proof. unfold amem_rng, SHB, HIGHMEM_LO. intros. subst. Z.div_mod_to_equations. lia. Qed.
Local Lemma b6_sh_top_bnd : forall x c c', 0 <= x -> x < 2 ^ 47 -> c = SHB -> c' = c + 1 ->
  0 <= x / 2 ^ 3 + c /\ x / 2 ^ 3 + c' <= 2 ^ 64.
Proof. unfold SHB. intros. subst. Z.div_mod_to_equations. lia. Qed.
Local Lemma b6_shsh_sep : forall a n b m x c1 c2 c3, apz a n b m -> a <= x < a + n -> b mod 8 = 0 -> 8 * (c3 - c2) <= m ->
  c2 = SHB -> c1 = c2 + 1 -> x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2.
Proof. unfold apz, SHB. intros. subst. Z.div_mod_to_equations. lia. Qed.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition slenA (t : tree_id) : Z := match t with TL => 288 | TD => 30 | TB => 1 end.

Lemma stree_has_STPA : forall t, stree_has t = true <-> STP R6a t <> 0.
Proof using. intros t. destruct t; cbn; split; intros; try congruence; lia. Qed.

Lemma STP_rodA : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 ->
  AddrAU.d_static_ltree <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t + 2 + 4 * slenA t <= (AddrAU.d_static_dtree + 0x80) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t mod 2 = 0.
Proof using. intros t. unfold slenA. destruct t; cbn; intros; repeat split; try lia; reflexivity. Qed.

Lemma stree_dl_boundA : forall t n, 0 <= n < slenA t -> 0 <= arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) n < 16.
Proof using.
  intros t n Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl. destruct t.
  - pose proof (static_ltree_dl_bound n). lia.
  - pose proof (static_dtree_dl_bound n). lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma stree_cellsA : forall t m, trees_rod_clearA m -> STP R6a t <> 0 ->
  cells s6a_segs m (STP R6a t + 2) 4 2 (slenA t) (arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t)).
Proof using.
  intros t m HRC Hst. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl, slenA. destruct t; cbn [TreesRod.STP].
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
Let Hcf : call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S sa t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S t).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof using HH. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof using HH. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.
(* an access to a shadow byte of the state, from the state shadow's rng fact HRSd2 in ONE
   step with a cleared division lia (the acc hook tries it first; its old whole-context tries stay the fallback) *)
Lemma b6_acc_shS : forall x, S <= x < S + 5968 -> acc_in RNG (zw (x / 2 ^ 3 + 2147450880), 1%nat).
Proof using HLb.
  intros x Hx. eapply (rng_acc_litZ _ _ _ _ _ _ HRSd2); [reflexivity | lia | clear - Hx; Z.div_mod_to_equations; lia].
Qed.
Lemma b2_acc_shST : forall x, AddrAU.d_static_ltree <= x < AddrAU.d_static_dtree + 0x80 ->
  rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 -> acc_in RNG (zw (x / 2 ^ 3 + 2147450880), 1%nat).
Proof using.
  intros x Hx H. eapply (rng_acc_litZ _ _ _ _ _ _ H);
    [reflexivity | clear - Hx; Z.div_mod_to_equations; lia | clear - Hx; Z.div_mod_to_equations; lia].
Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in MF;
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
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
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
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa';
  let HRsa := fresh "HRsa" in assert (HRsa : rng RNG (sa + 176) 200) by (apply (rng_sub _ _ _ _ _ HRF5); clear - Hsa'; lia).   (* the kit's spill-window fact *)

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
Local Ltac scm := match goal with | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.
Local Ltac zbase v := lazymatch v with ?u + _ => zbase u | ?u - _ => zbase u | _ => v end.
Local Ltac slin := first [ apply Z.le_refl | lia ].
Local Ltac sep_apz :=
  try unfold dsl_SIZE;
  lazymatch goal with
  | |- ?e <= ?y \/ ?f <= ?x =>
      let bx := zbase x in let bY := zbase y in
      first [ match goal with H : apz ?a _ ?b _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (b6_apz_in2 _ _ _ _ _ _ _ _ H); slin end
            | match goal with H : apz ?b _ ?a _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (b6_apz_in2' _ _ _ _ _ _ _ _ H); slin end ]
  end.
Local Ltac sep_sh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + _ <= ?b / 2 ^ 3 + _ \/ _ =>
      let bx := zbase x in
      match goal with H : apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := zbase a in constr_eq ba bx;
        eapply (b6_shsh_sep _ _ _ _ _ _ _ _ H); [slin | assumption | slin | reflexivity | reflexivity] end
  | |- ?x / 2 ^ 3 + _ <= ?y \/ _ =>
      let bx := zbase x in let bY := zbase y in
      match goal with Ha : amem_rng ?a _ |- _ =>
        let ba := zbase a in constr_eq ba bx;
        match goal with Hb : amem_rng ?b _ |- _ =>
          let bb := zbase b in constr_eq bb bY;
          eapply (b6_shpt_sep _ _ _ _ _ _ _ _ _ Ha Hb); [slin | slin | slin | reflexivity | reflexivity] end end
  end.
Local Ltac sep_fast := first [ sep_sh | sep_apz ].
Local Ltac sh_top := eapply b6_sh_top_bnd; [lia | lia | reflexivity | reflexivity].
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?A, _) =>
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          first [ solve [apply b6_acc_shS; lia] |
                  solve [eapply b2_acc_shST; [lia | eassumption]] |
          match goal with H : rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
            lazymatch X with context [Y] => eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | bt_div_lia0] end end ]
      | _ =>
          let bA := zbase A in
          match goal with H : rng RNG ?lo _ |- _ => let bl := zbase lo in constr_eq bl bA;
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia] end
      end
  end.
Local Ltac symexF_acc_hook0 ::= first [ acc_fast | bt_acc_hook ].
Local Ltac bt_side_closer ::=
  try solve [ assumption
            | sep_fast
            | bt_nf; bt_vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; bt_nf; lia | reflexivity
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | sh_rd
            | sh_sep
            | bt_nf; symex_read_auto
            | bt_nf; bt_vfix; symex_read_auto
            | bt_nf; bt_vfix; symex_store_auto
            | bt_nf; bt_vfix; symex_sok_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]
            | symexF_acc
            | bt_apz_lia
            | bt_apz_div
            | bt_div_lia0 ].
Local Ltac go_fast :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo 0%nat (_ \/ _) =>
      first [ solve [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo; sep_fast] | (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm) ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo 3%nat (forall _, _) =>
      first [ solve [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo; intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]]
            | (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm) ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo 4%nat (0 <= _ / 2 ^ 3 + _ /\ _) =>
      first [ solve [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo; sh_top] | (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm) ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_todo _ _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm
  end.

Lemma tree_evenA : forall x, 0 <= x -> (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + x * 2 ^ 2) mod 2 ^ 1 = 0.
Proof using HS8.
  intros x Hx. pose proof HS8 as H8. pose proof toff_mod4 as H4.
  change (2 ^ 2) with 4. change (2 ^ 1) with 2. clear - H8 H4 Hx. Z.div_mod_to_equations. lia.
Qed.

(* the two spills of the dispatch (the both image, l.131699-      ): the tree's address (re-loaded behind each call
   of pqdownheap) and &opt_len *)
Definition LOC2 (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 304) 8 T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sa + 288) 8 (S + 5912).

Local Ltac cell_tower :=
  repeat (first [ lazymatch goal with
                  | |- cell _ (wbytes _ (zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply cell_write_same_eqmA;
                      [reflexivity | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                  end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ]
                | apply cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ] ]).

(* ---------------- the dispatch after the heap-build loop: f + 0x3e0 ---------------- *)
(* the both image (l.131689-      , l.131829): heap_len's shadow check and read, the two spills, then heap_len < 2
   falls into the two-code loop's set-up (f + 0x414), else the walk passes `mv s7,a4` and enters the d phase at
   f + 0x614 *)
Definition PK0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x414)).
Definition D0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)).
Definition btCd : cfg := CFG FB [] [EVar 1%nat] [PK0; D0] [].
(* EVar 32 S, 33 HL, 34 sa, 35 T, 36 max_code *)
Definition VBd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 600); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 600)].
Definition PPd : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 4096); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)].
Definition PPdk : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := PPd ++ [(14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].
Definition CLOBDISP : list reg := [10; 11; 12; 21; 23; 29; 31]%bv.

(* the dispatch's end on either path: the invariant restarted on the new memory, the cells, the registers *)
(* disp_fin in one-step sentences; disp_fin1 = its br_fwdT, disp_fin2 = its exists and
   CI conjunct, the rest at the call sites, word for word *)
Local Ltac disp_fin1 Hms HB HFf :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => br_fwdT HB M [KOther; KOther] ltac:(bt_oth HFf)
  end.
Local Ltac disp_fin2 Hms HRC MS MP MF :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
      end
  end.
Local Ltac disp_fin Hms HR Hfr HB HRC MS MP MF HFf HSZ AGW m tmc :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M [KOther; KOther] ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          assert (AGM : agree_out [(S, dsl_SIZE); (sa, 376)] m M)
            by (repeat (apply agree_out_wbytes;
                        [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                          | rewrite ?length_Z_to_le_bytes;
                            first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                                  | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
                apply agree_out_refl);
          split; [ apply (shz0_agree s6a_segs _ m _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ];
                   apply shadow_disj_list; [exact AGW | exact HAS | unfold dsl_SIZE; lia] |];
          split; [ unfold LOC; repeat split;
                   repeat (first [ apply cell_write_other;
                                   [ | lia | cbn; lia | lia
                                   | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                                   | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                                     first [lia | bt_apz_lia] ] ]); assumption |];
          split; [ unfold LOC2; repeat split; cell_tower |];
          split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|];
          split; [cbv iota; tmc|];
          split; [exact AGM | bt_fr_weak Hfr]
      end
  end.

Lemma c_dispA : forall regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> 0 <= HL < 600 ->
  (mc = -1 /\ HL = 0 \/ 0 <= mc < E /\ 1 <= HL) ->
  L1REGS regs E mc -> P2REGS regs ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x3e0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if HL <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x414)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m' m' (U FC DL HP HL HM DP BC OL SL MC) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE
    /\ LOC m' Fv FBa /\ LOC2 m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw HL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5300) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
    /\ (if HL <? 2 then True else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (sa, 376)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBDISP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC mc Fv FBa HC HZ HL0 Hhl Hinv HR0 HP0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  clear HAG0.
  open_ci HC HZ.
  assert (AGW : Forall (fun r => amem_rng (fst r) (snd r)) [(S, dsl_SIZE); (sa, 376)]).
  { pose proof HAS as X1. pose proof HAF as X2. unfold amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
    repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P17 & P16 & P10 & P6 & P7 & P15 & P14 & P5 & P28 & P29 & P30 & P31 & P18 & P19 & P27 & P9 & P1).
  destruct HP0 as (Q20 & Q25 & Q13 & Q12).
  destruct (Z.ltb_spec HL 2) as [Ch|Ch].
    (* site S1: the run opened, one sentence per assert, last goal first *)
  - run_open btCd VBd 20%nat [true; false]
        [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32) (ELit 5300)); RVal (EVar 33); RVal (EVar 32)]
        PPd [S; HL; sa; T; 0] FC DL HP DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    12: (go_fast).
    11: (go_fast).
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (go_fast).
    2: (go_fast).
    1: (go_fast).
    disp_fin1 Hms HB HFf.
    disp_fin2 Hms HRC MS MP MF.
    1: lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ ?M _ _ /\ _ =>
         assert (AGM : agree_out [(S, dsl_SIZE); (sa, 376)] m M)
           by (repeat (apply agree_out_wbytes;
                       [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                         | rewrite ?length_Z_to_le_bytes;
                           first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                                 | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
               apply agree_out_refl) end.
    1: split; [ apply (shz0_agree s6a_segs _ m _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ];
                apply shadow_disj_list; [exact AGW | exact HAS | unfold dsl_SIZE; lia] |].
    1: split.
    1: unfold LOC.
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption.
    1: split; [ unfold LOC2; repeat split; cell_tower |].
    1: split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|].
    1: split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|].
    1: split; [cbv iota; exact I|].
    1: split; [exact AGM | bt_fr_weak Hfr].
    (* site S2: the run opened, one sentence per assert, last goal first *)
  - run_open btCd VBd 20%nat [true; true]
        [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32) (ELit 5300)); RVal (EVar 33); RVal (EVar 32)]
        PPdk [S; HL; sa; T; mc] FC DL HP DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    12: (go_fast).
    11: (go_fast).
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (go_fast).
    2: (go_fast).
    1: (go_fast).
    disp_fin1 Hms HB HFf.
    disp_fin2 Hms HRC MS MP MF.
    1: lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ ?M _ _ /\ _ =>
         assert (AGM : agree_out [(S, dsl_SIZE); (sa, 376)] m M)
           by (repeat (apply agree_out_wbytes;
                       [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                         | rewrite ?length_Z_to_le_bytes;
                           first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                                 | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
               apply agree_out_refl) end.
    1: split; [ apply (shz0_agree s6a_segs _ m _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ];
                apply shadow_disj_list; [exact AGW | exact HAS | unfold dsl_SIZE; lia] |].
    1: split.
    1: unfold LOC.
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: split; [repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption|].
    1: repeat (first [ apply cell_write_other; [ | lia | cbn; lia | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; first [lia | bt_apz_lia] ] ]); assumption.
    1: split; [ unfold LOC2; repeat split; cell_tower |].
    1: split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|].
    1: split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|].
    1: split; [cbv iota; bt_reg1 HR Hfr|].
    1: split; [exact AGM | bt_fr_weak Hfr].
Qed.

(* ---------------- the two-code loop's set-up, f + 0x414 .. f + 0x45c ---------------- *)
(* the loop's registers that no trip changes (the both image, l.131702-      ): &heap and its complement,
   &static_len, the complement of the static tree's address, 2, 572, 1, the shadow address of &opt_len, &depth and
   its complement, the shadow address of &static_len, the tree, the static tree, sa, the shadow base *)
Definition PKB (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 3008) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5920) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 572 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5912) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5308) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 5308) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5920) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880.

(* the registers at the loop's head, f + 0x45c: heap_len, max_code, &heap_len, and PKB *)
Definition PKREGS (R : bvmap 5 word) (hl mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5300) /\ PKB R.

Definition PKS : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)).
Definition btCs : cfg := CFG FB [] [EVar 1%nat] [PKS] [].
(* EVar 32 S, 33 T, 34 the static tree *)
Definition VBs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 32)].
Definition PPs : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2047)); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 4);
   (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912)); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].
Definition CLOBS : list reg := [5; 6; 7; 10; 12; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

(* regs0: the registers at c_dispA's entry, of which the dispatch changes CLOBDISP only *)
Lemma c_setupA : forall regs regs0 (m : word -> option byte) hl mc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5300) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S ->
  L1REGS regs0 E mc -> P2REGS regs0 ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBDISP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 r) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x414)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ PKREGS R hl mc
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBS = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HLb.
  intros regs regs0 m hl mc P11 P21 P29 P31 HR0 HP0 Hf0.
  destruct HR0 as (P17 & P16 & P10 & P6 & P7 & P15 & P14 & P5 & P28 & P29' & P30 & P31' & P18 & P19 & P27 & P9 & P1).
  destruct HP0 as (Q20 & Q25 & Q13 & Q12).
  clear P17 P16 P10 P6 P7 P15 P5 P28 P29' P30 P31' P18 P19 Q12.
  repeat match goal with H : getr regs0 ?r = _ |- _ => rewrite <- (Hf0 r eq_refl) in H end.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Htt as Htt'.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47)
    by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  time "c_setup run" (bt_run btCs VBs 24%nat [true] (@nil (option expr)) PPs [S; T; STP R6a t]
      (stF (tree_fc ds t) (tree_dl ds t) (ds_heap ds) (ds_depth ds) (ds_bl_count ds)) RNG).
  bt_blk_nomem Hms ltac:(split; [unfold PKREGS, PKB; bt_regs_of HR Hfr; try (f_equal; f_equal; lia) | bt_fr_weak Hfr]).
Qed.

(* ---------------- one iteration, part 1 (f + 0x45c .. f + 0x4c4): max_code, ++heap_len, heap[heap_len] = node ---------------- *)
Lemma node_lt2A : forall mc, -1 <= mc < 2 -> Z.land (0 - (if mc <? 2 then 1 else 0)) (szwrap 32 (mc + 1)) = mc + 1.
Proof using S sa.
  intros mc H. rewrite (proj2 (Z.ltb_lt mc 2) (proj2 H)). change (0 - 1) with (-1). rewrite Z.land_m1_l.
  apply szwrap_small; lia.
Qed.
Lemma node_ge2A : forall mc, 2 <= mc -> Z.land (0 - (if mc <? 2 then 1 else 0)) (szwrap 32 (mc + 1)) = 0.
Proof using. intros mc H. rewrite (proj2 (Z.ltb_ge mc 2) H). apply Z.land_0_l. Qed.

(* the registers after part 1, f + 0x4c4: node, max_code, 4 * node, &tree[node], and PKB *)
Definition I2REGS (R : bvmap 5 word) (node mc' : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw node /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * node) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (T + 4 * node) /\ PKB R.

Definition PKI1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x4c4)).
Definition btCi1 : cfg := CFG FB [] [EVar 1%nat] [PKI1] [].
(* EVar 32 S, 33 heap_len, 34 max_code, 35 sa, 36 T *)
Definition VBi1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 600); (34%nat, 600); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63)].
Definition PPi1 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008));
   (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1))); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5300)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].
Definition CLOBI1 : list reg := [11; 12; 14; 19; 22]%bv.

Local Ltac ceq :=
  first [ reflexivity
        | f_equal; first [ lia | rewrite szwrap_small by lia; lia
                         | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.node_lt2 by lia; reflexivity
                         | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.node_ge2 by lia; reflexivity
                         | rewrite node_lt2A by lia; reflexivity | rewrite node_ge2A by lia; reflexivity ] ].

(* a register that holds the node, or 4 * node, or &tree[node], computed through the mask *)
Local Ltac nodereg :=
  f_equal; rewrite ?node_lt2A by lia; rewrite ?node_ge2A by lia;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.node_lt2 by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.node_ge2 by lia;
  repeat (rewrite (szwrap_small 32) by lia); first [reflexivity | lia].

Local Ltac i1_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try ceq
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |]
      end
  end;
  split; [unfold I2REGS, PKB; bt_regs_of HR Hfr; try nodereg | bt_fr_weak Hfr].

Lemma c_i1A : forall regs m1 m FC DL HP hl HM DP BC OL SL MC mc Fv FBa,
  CI m1 m (U FC DL HP hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa ->
  0 <= hl < 2 -> 0 <= mc < 600 ->
  PKREGS regs hl mc ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x4c4)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set HP (hl + 1) (if mc <? 2 then mc + 1 else 0)) (hl + 1) HM DP BC OL SL MC)
    /\ I2REGS R (if mc <? 2 then mc + 1 else 0) (if mc <? 2 then mc + 1 else mc)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC mc Fv FBa HC HZ HL0 Hhl Hmc HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  clear HAG0.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P11 & P14 & P21 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  destruct (Z.ltb_spec mc 2) as [Cm|Cm].
    (* site S3: the run opened, one sentence per assert, last goal first *)
  - run_open btCi1 VBi1 30%nat [true; false; true; true; false]
        [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
        PPi1 [S; hl; mc; sa; T] FC DL HP DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    11: (go_fast).
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (go_fast).
    2: (go_fast).
    1: (go_fast).
    i1_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (hl + 1)].
    (* site S4: the run opened, one sentence per assert, last goal first *)
  - run_open btCi1 VBi1 30%nat [false; false; true; true; false]
        [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
        PPi1 [S; hl; mc; sa; T] FC DL HP DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    11: (go_fast).
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    10: (go_fast).
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    9: (go_fast).
    8: (go_fast).
    7: (go_fast).
    6: (go_fast).
    5: (go_fast).
    4: (go_fast).
    3: (go_fast).
    2: (go_fast).
    1: (go_fast).
    i1_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (hl + 1)].
Qed.

(* the same with max_code = -1 (no symbol had a frequency: heap_len = 0): node 0, max_code 0 *)
Definition PPi1n : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 18446744073709551615); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008));
   (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1))); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5300)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].

Lemma c_i1nA : forall regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa,
  CI m1 m (U FC DL HP 0 HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa ->
  PKREGS regs 0 (-1) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x4c4)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set HP 1 0) 1 HM DP BC OL SL MC)
    /\ I2REGS R 0 0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa HC HZ HL0 HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  clear HAG0.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P11 & P14 & P21 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  (* site S5: the run opened, one sentence per assert, last goal first *)
  run_open btCi1 VBi1 30%nat [true; false; true; true; false]
      [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0)]
      PPi1n [S; 0; 0; sa; T] FC DL HP DP BC.
  6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: (go_fast).
  3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
  2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
  1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: (go_fast).
  3: (go_fast).
  2: (go_fast).
  1: (go_fast).
  i1_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap 1].
Qed.

(* ---------------- one iteration, part 2 (f + 0x4c4 ..): the node's Freq, depth, opt_len, static_len, the test ---------------- *)
Definition btCi2 : cfg := CFG FB [] [EVar 1%nat] [PKS; D0] [].
(* EVar 32 S, 33 T, 34 node, 35 heap_len before, 36 max_code, 37 opt_len, 38 static_len, 39 the static tree, 40 sa *)
Definition VBi2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 64);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)].
Definition CLOBI2 : list reg := [11; 12; 14; 21; 23]%bv.

Local Ltac ceq2 :=
  first [ reflexivity
        | bt_nf; rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.stree_pb S t) by lia;
          rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.wrap64_mod_add, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.wrap64_mod_sub; first [reflexivity | f_equal; lia] ].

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
                 | split; [unfold PKREGS, PKB; bt_regs_of HR Hfr | split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]] ]
      end
  end.

Definition PKI2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)).
Definition btCi2a : cfg := CFG FB [] [EVar 1%nat] [PKI2] [].
Definition PPi2a : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) 2)); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) 2); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (28, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (7, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572);
   (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)); (31, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1))); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].
Definition CLOBI2a : list reg := [11; 12; 21]%bv.

Definition J2REGS (R : bvmap 5 word) (node mc' : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw node /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * node) /\ PKB R.

Lemma c_i2aA : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc',
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573 ->
  I2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x4c4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 1)) DL HP (hl + 1) HM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 0)) BC OL SL MC)
    /\ J2REGS R node mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' HC HZ Hhl Hmc Hnode LFC LDP HR0.
  open_ci HC HZ.
  destruct HR0 as (P19 & P22 & P14 & P11 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  pose proof (tree_evenA node ltac:(lia)) as TEV.
  (* site S6: the run opened, one sentence per assert, last goal first *)
  run_open btCi2a VBi2 27%nat [true; true; true; false; true; true; false] [RVal (ELit 0); RVal (ELit 0)] PPi2a
      [S; T; node; hl; mc'; 0; 0; 0; sa] FC DL HP DP BC.
  6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: (go_fast).
  3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
  2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
  1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
  10: (go_fast).
  9: (go_fast).
  8: (go_fast).
  7: (go_fast).
  6: (go_fast).
  5: (go_fast).
  4: (go_fast).
  3: (go_fast).
  2: (go_fast).
  1: (go_fast).
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KFc node; KDepth node]
    ltac:(split; [unfold J2REGS, PKB; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* part 2b, f + 0x52c ..: opt_len--, static_len -= the static tree's Len, heap_len's reload and the test *)
Definition PPi2b : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) 2); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (29, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 39) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5920)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5920));
   (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 40); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)].

Lemma c_i2A_zl : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t = 0 -> hl + 1 < 2 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if hl + 1 <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL - 1))
                   (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.stree_has t then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (SL - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs0 Ch0 HC HZ HL0 HL2 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  destruct HL2 as (C304a & C288a).
  assert (C288 : cell s6a_segs m (sa + 288) 8 (S + 5912))
    by (eapply BtA_1.spill_keep with (1 := HH); [exact HAG0 | lia | lia | exact C288a]).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0 C304a C288a.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P19 & P22 & P14 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAU.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAU.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs]; [clear Cs0 | exfalso; exact (Cs Cs0)].
  - replace (stree_has t) with false
      by (symmetry; destruct (stree_has t) eqn:Es; [exfalso; exact (proj1 (stree_has_STPA t) Es Cs) | reflexivity]).
    clear HZT'.
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch]; [clear Ch0 | exfalso; clear - Ch0 Ch; lia].
      (* site S7: the run opened, one sentence per assert, last goal first *)
    + run_open btCi2 VBi2 21%nat [true; true; false; true]
          [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 5300)); RVal (EAdd (EVar 32) (ELit 5912)); RVal (EVar 37);
           RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (go_fast).
      2: (go_fast).
      1: (go_fast).
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW].
Qed.

Lemma c_i2A_zg : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t = 0 -> 2 <= hl + 1 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if hl + 1 <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL - 1))
                   (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.stree_has t then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (SL - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs0 Ch0 HC HZ HL0 HL2 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  destruct HL2 as (C304a & C288a).
  assert (C288 : cell s6a_segs m (sa + 288) 8 (S + 5912))
    by (eapply BtA_1.spill_keep with (1 := HH); [exact HAG0 | lia | lia | exact C288a]).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0 C304a C288a.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P19 & P22 & P14 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAU.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAU.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs]; [clear Cs0 | exfalso; exact (Cs Cs0)].
  - replace (stree_has t) with false
      by (symmetry; destruct (stree_has t) eqn:Es; [exfalso; exact (proj1 (stree_has_STPA t) Es Cs) | reflexivity]).
    clear HZT'.
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch]; [exfalso; clear - Ch0 Ch; lia | clear Ch0].
      (* site S8: the run opened, one sentence per assert, last goal first *)
    + run_open btCi2 VBi2 22%nat [true; true; false; false]
          [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 5300)); RVal (EAdd (EVar 32) (ELit 5912)); RVal (EVar 37);
           RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (go_fast).
      2: (go_fast).
      1: (go_fast).
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW].
Qed.

Lemma c_i2A_nl : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> hl + 1 < 2 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if hl + 1 <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL - 1))
                   (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.stree_has t then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (SL - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs0 Ch0 HC HZ HL0 HL2 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  destruct HL2 as (C304a & C288a).
  assert (C288 : cell s6a_segs m (sa + 288) 8 (S + 5912))
    by (eapply BtA_1.spill_keep with (1 := HH); [exact HAG0 | lia | lia | exact C288a]).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0 C304a C288a.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P19 & P22 & P14 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAU.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAU.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs]; [exfalso; exact (Cs0 Cs) | clear Cs0].
  - replace (stree_has t) with true by (symmetry; apply (proj2 (stree_has_STPA t)); exact Cs).
    pose proof (stree_cellsA t m HRC Cs) as Cstl. pose proof (HZT' Cs) as HZTm. clear HZT'.
    pose proof (STP_rodA t Cs) as (Hstr1 & Hstr2 & Hstr4).
    assert (Hsl : 3 <= slenA t) by (unfold slenA; destruct t; cbn in Cs; lia).
    pose proof (stree_dl_boundA t) as Rstl.
    assert (Hnsl : 0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen t)
      by (replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen t) with (slenA t) by (unfold slenA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen; destruct t; reflexivity); lia).
    assert (STEV : (STP R6a t + node * 2 ^ 2) mod 2 ^ 1 = 0)
      by (change (2 ^ 2) with 4; change (2 ^ 1) with 2; clear - Hstr4 Hnode; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch]; [clear Ch0 | exfalso; clear - Ch0 Ch; lia].
      (* site S9: the run opened, one sentence per assert, last goal first *)
    + run_open btCi2 VBi2 38%nat [true; false; true; true; false; true; false; true]
          [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 5300)); RVal (EAdd (EVar 32) (ELit 5912)); RVal (EVar 37);
           RVal (ELit 0); RVal (ELit 0); RVal (EApp1 6 (EVar 34)); RVal (EVar 38);
           RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      19: (go_fast).
      18: (go_fast).
      17: (go_fast).
      16: (go_fast).
      15: (go_fast).
      14: (go_fast).
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      24: (go_fast).
      23: (go_fast).
      22: (go_fast).
      21: (go_fast).
      20: (go_fast).
      19: (go_fast).
      18: (go_fast).
      17: (go_fast).
      16: (go_fast).
      15: (go_fast).
      14: (go_fast).
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (go_fast).
      2: (go_fast).
      1: (go_fast).
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KStatW].
Qed.

Lemma c_i2A_ng : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> 2 <= hl + 1 ->
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if hl + 1 <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL - 1))
                   (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.stree_has t then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (SL - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs0 Ch0 HC HZ HL0 HL2 HZT HRI HRIs Hhl Hmc Hnode ROL RSL HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  destruct HL2 as (C304a & C288a).
  assert (C288 : cell s6a_segs m (sa + 288) 8 (S + 5912))
    by (eapply BtA_1.spill_keep with (1 := HH); [exact HAG0 | lia | lia | exact C288a]).
  assert (HZT' : STP R6a t <> 0 -> shz0 s6a_segs m (STP R6a t) (4 * slenA t)).
  { intros Hs. pose proof (STP_rodA t Hs) as (Q1 & Q2 & _). pose proof (HZT Hs) as Z1.
    assert (Hsl : 1 <= slenA t) by (unfold slenA; destruct t; lia).
    apply (shz0_agree s6a_segs GB m1 m _ _ HAG0); [| exact Z1].
    apply shadow_disj_list; [exact (BtA_1.GB_am F mem0 mem S p PBL ds ra sp sa RNG HH)
                            | unfold amem_rng, SHB; lia | lia]. }
  clear HZT HAG0 C304a C288a.
  open_ci HC HZ.
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  destruct HR0 as (P19 & P22 & P14 & PB).
  destruct PB as (P15 & P16 & P10 & P17 & P5 & P7 & P28 & P29 & P30 & P31 & P18 & P1 & P13 & P9 & P27).
  destruct (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as (RT & _).
  cbn [tr_lo tr_hi R6a] in RT.
  assert (AP_ST : apz S 5968 AddrAU.d__dist_code 3392) by (unfold apz; lia). clear RT.
  assert (HAT : amem_rng AddrAU.d__dist_code 3392) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
  destruct (Z.eqb_spec (STP R6a t) 0) as [Cs|Cs]; [exfalso; exact (Cs0 Cs) | clear Cs0].
  - replace (stree_has t) with true by (symmetry; apply (proj2 (stree_has_STPA t)); exact Cs).
    pose proof (stree_cellsA t m HRC Cs) as Cstl. pose proof (HZT' Cs) as HZTm. clear HZT'.
    pose proof (STP_rodA t Cs) as (Hstr1 & Hstr2 & Hstr4).
    assert (Hsl : 3 <= slenA t) by (unfold slenA; destruct t; cbn in Cs; lia).
    pose proof (stree_dl_boundA t) as Rstl.
    assert (Hnsl : 0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen t)
      by (replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen t) with (slenA t) by (unfold slenA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.slen; destruct t; reflexivity); lia).
    assert (STEV : (STP R6a t + node * 2 ^ 2) mod 2 ^ 1 = 0)
      by (change (2 ^ 2) with 4; change (2 ^ 1) with 2; clear - Hstr4 Hnode; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec (hl + 1) 2) as [Ch|Ch]; [exfalso; clear - Ch0 Ch; lia | clear Ch0].
      (* site S10: the run opened, one sentence per assert, last goal first *)
    + run_open btCi2 VBi2 39%nat [true; false; true; true; false; true; false; false]
          [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 5300)); RVal (EAdd (EVar 32) (ELit 5912)); RVal (EVar 37);
           RVal (ELit 0); RVal (ELit 0); RVal (EApp1 6 (EVar 34)); RVal (EVar 38);
           RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 35) (ELit 1))]
          PPi2b [S; T; node; hl; mc'; OL; SL; STP R6a t; sa] FC DL HP DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      19: (go_fast).
      18: (go_fast).
      17: (go_fast).
      16: (go_fast).
      15: (go_fast).
      14: (go_fast).
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      24: (go_fast).
      23: (go_fast).
      22: (go_fast).
      21: (go_fast).
      20: (go_fast).
      19: (go_fast).
      18: (go_fast).
      17: (go_fast).
      16: (go_fast).
      15: (go_fast).
      14: (go_fast).
      13: (go_fast).
      12: (go_fast).
      11: (go_fast).
      10: (go_fast).
      9: (go_fast).
      8: (go_fast).
      7: (go_fast).
      6: (go_fast).
      5: (go_fast).
      4: (go_fast).
      3: (go_fast).
      2: (go_fast).
      1: (go_fast).
      fin2 Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KStatW].
Qed.

Lemma c_i2A : forall regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa,
  CI m1 m (U FC DL HP (hl + 1) HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  0 <= hl < 2 -> 0 <= mc' < E -> 0 <= node <= 2 ->
  0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  J2REGS regs node mc' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x52c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if hl + 1 <? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x45c)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x614)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL HP (hl + 1) HM DP BC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OL - 1))
                   (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.stree_has t then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (SL - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stree_dl t) node) else SL) MC)
    /\ PKREGS R (hl + 1) mc' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa.
  destruct (Z.eq_dec (STP R6a t) 0) as [Cs|Cs]; destruct (Z_lt_le_dec (hl + 1) 2) as [Ch|Ch].
  - exact (c_i2A_zl regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs Ch).
  - exact (c_i2A_zg regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs Ch).
  - exact (c_i2A_nl regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs Ch).
  - exact (c_i2A_ng regs m1 m FC DL HP hl HM DP BC OL SL MC node mc' Fv FBa Cs Ch).
Qed.

End Walk.
End FXG.
