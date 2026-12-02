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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_5.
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

(* the both image: the sp at the calls of pqdownheap (part 5's RMREGS names it) *)
Variable (SPq : Z).

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation LOCM := (BtA_5.LOCM S sa).
Local Abbreviation RMREGS := (BtA_5.RMREGS S sa t SPq).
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

(* any spill slot survives a stretch that writes the state and the callee's window only *)
Lemma spill_keep2 : forall m1 m a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 376 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 a 8 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 8 v.
Proof using HH. intros m1 m a v HAG H1 H2 HC. eapply BtA_1.spill_keep; eassumption. Qed.

Lemma LOC2_keep : forall m1 m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> LOC2 m1 -> LOC2 m.
Proof using Hsa.
  intros m1 m HAG (C1 & C2). pose proof Hsa as Hsa'.
  split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

Lemma LOCM_keep2 : forall m1 m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> LOCM m1 -> LOCM m.
Proof using Hsa.
  intros m1 m HAG (C1 & C2). pose proof Hsa as Hsa'.
  split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

Lemma tree_evenB : forall x, 0 <= x -> (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + x * 2 ^ 2) mod 2 ^ 1 = 0.
Proof using HS8.
  intros x Hx. pose proof HS8 as H8. pose proof toff_mod4 as H4.
  change (2 ^ 2) with 4. change (2 ^ 1) with 2. clear - H8 H4 Hx. Z.div_mod_to_equations. lia.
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

Local Ltac regfix :=
  try solve [ f_equal; f_equal; f_equal; lia
            | f_equal; bt_nf; bt_vfix;
              rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
              repeat (rewrite Z.mod_small by lia);
              ltb_tf; zlit_logic; first [reflexivity | lia] ].

Lemma wrap16_sx_add1 : forall a b, wrap16 (a + szwrap 16 b) = wrap16 (a + b).
Proof using S sa.
  intros a b. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Lemma wrap16_sx_add2 : forall a b, wrap16 (szwrap 16 a + b) = wrap16 (b + a).
Proof using S sa. intros a b. rewrite Z.add_comm. apply wrap16_sx_add1. Qed.

(* EVar 32 S, 33 T, 34 the block's own (heap_max / heap_len), 35 n, 36 node, 37 sa, 38 m, 39 elems *)
Definition VBn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 63);
   (38%nat, 600); (39%nat, 600)].

(* ---------------- f + 0x780 .. f + 0x7f8: m = heap[1], heap[          ] = n ---------------- *)
Definition NX2 : Z := (addr! (AddrAU.f_build_tree + 0x7f8)).
Definition btCn1 : cfg := CFG FB [] [EVar 1%nat] [NX2] [].
Definition NP1 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3012)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37);
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3012)); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)].
(* behind the first heap store: part 5's RMREGS and m (in x13), the tree (in x17), 572 (in x5) *)
Definition N1REGS (R : bvmap 5 word) (node n m_ : Z) : Prop :=
  RMREGS R node n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw m_ /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 572.
Definition CLOBN1 : list reg := [5; 10; 11; 12; 13; 17]%bv.

Lemma n_1A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n Fv FBa,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  LOCM m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h 1 < 573 -> 3 <= HM <= 573 ->
  RMREGS regs node n ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x780)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x7f8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h (HM - 1) n) hl (HM - 1) DP BC OL SL MC)
    /\ N1REGS R node n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get h 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBN1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n Fv FBa HC HZ HL0 HL2 HLM HLh Hnode Hn Hm Hhm HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOC2_keep m1 m HAG0 HL2) as (C304 & C288).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as (P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2).
  assert (V1 : hv h 1 = arr_get h 1) by (apply hv_get; lia).
  assert (BSH : 0 <= (S + 5304) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  assert (E32 : szwrap 32 (HM + -1) = HM + -1) by (apply szwrap32_small; lia).
  (* site S1: the run opened, one sentence per assert, last goal first; the run's own tail after scm in each, and once on the main goal *)
  run_open btCn1 VBn 40%nat [false; false; true; false; true; true; false]
      [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EApp1 2 (ELit 1)); RVal (EAdd (EVar 32) (ELit 5304)); RVal (EVar 34); RVal (EVar 33);
       RVal (ESub (ELit 18446744073709551615) (EAdd (EVar 32) (ELit 3008))); RVal (ELit 0)]
      NP1 [S; T; HM; n; node; sa; 0; 0] FC DL h DP BC.
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  18: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  17: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  16: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  15: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  14: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  13: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  12: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  12: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
  18: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  17: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  16: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  15: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  14: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  13: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  12: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  3: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  2: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  1: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold N1REGS, BtA_5.RMREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* ---------------- f + 0x7f8 .. f + 0x86c: heap[          ] = m ---------------- *)
Definition NX3 : Z := (addr! (AddrAU.f_build_tree + 0x86c)).
Definition btCn2 : cfg := CFG FB [] [EVar 1%nat] [NX3] [].
Definition NP2 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3008)); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33);
   (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38)].
Definition N2REGS (R : bvmap 5 word) (node n m_ : Z) : Prop :=
  N1REGS R node n m_ /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (T + 4 * n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0.
Definition CLOBN2 : list reg := [10; 11; 12; 14]%bv.

Lemma n_2A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOCM m1 ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= m_ < 600 -> 2 <= HM <= 572 ->
  N1REGS regs node n m_ ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x7f8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x86c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h (HM - 1) m_) hl (HM - 1) DP BC OL SL MC)
    /\ N2REGS R node n m_
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBN2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa HC HZ HL0 HLM Hnode Hn Hm Hhm HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as ((P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2) & P13 & P17 & P5).
  assert (BSH : 0 <= (S + 5304) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  assert (E32 : szwrap 32 (HM + -1) = HM + -1) by (apply szwrap32_small; lia).
  (* site S2: the run opened, one sentence per assert, last goal first; the run's own tail after scm in each, and once on the main goal *)
  run_open btCn2 VBn 40%nat [false; true; false; true; true; false]
      [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32) (ELit 5304)); RVal (EVar 34);
       RVal (ESub (ELit 18446744073709551615) (EAdd (EVar 32) (ELit 3008))); RVal (ELit 0)]
      NP2 [S; T; HM; n; node; sa; m_; 0] FC DL h DP BC.
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
  15: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  14: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  13: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  12: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
  14: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  13: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  12: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  11: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  10: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  9: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  8: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  7: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  6: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  5: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  4: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  3: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  2: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  1: (try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; go_fast; try rewrite !E32 in *; try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia; lazymatch goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end).
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold N2REGS, N1REGS, BtA_5.RMREGS; bt_regs_of HR Hfr; regfix | bt_fr_weak Hfr]).
Qed.

(* ---------------- f + 0x86c .. the callee's entry: the node's Freq, depth, the two Dad links, heap[1] = node,
   the call's arguments and the jal ---------------- *)
Definition NCALL : Z := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap).
Definition NRET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xa08)).
Definition btCn3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [NCALL] [].
Definition NP3 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35) 2));
   (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38); (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) 2)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36) 2));
   (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 572); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5308)); (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36);
   (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3012)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 3012))].
Definition CLOBN3 : list reg := [1; 10; 11; 12; 13; 14; 15]%bv.

Local Ltac ceqn :=
  first [ reflexivity
        | f_equal; bt_nf; bt_vfix;
          first [ reflexivity | lia | rewrite wrap16_sx_add1; reflexivity | rewrite wrap16_sx_add2; reflexivity
                | rewrite wrap16_sx_add1; f_equal; lia
                | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax;
                  repeat match goal with |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b) end;
                  repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [reflexivity | f_equal; lia | lia] ] ].

Local Ltac finn2a Hms :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M; split; [exact Hms|]; clear Hms; split; [split|]
  end.
Local Ltac finn2b :=
  lazymatch goal with |- BR _ _ _ _ _ _ _ _ _ ?M _ =>
    lazymatch goal with HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ => eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqn end
  end.
(* finn in two sentences, finn1 = its br_fwdT, finn2 = the rest word for word *)
Local Ltac finn1 Hms HB HFf ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => br_fwdT HB M ks ltac:(bt_oth HFf)
  end.
Local Ltac finn2 Hms HR Hfr HRC HAG MS MP MF tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqn
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.

(* n_3A's Qed cut at its case split: two ADDED Section lemmas n_3A_lt / n_3A_ge
   (n_3A's statement with the case as a premise; n_3A's proof with the other branch closed); n_3A from the two *)
Lemma n_3A_lt : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP m_ < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP n ->
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOCM m1 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= n < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= m_ < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  N2REGS regs node n m_ ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x86c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC m_)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h 1 node) hl HM
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP n m_ + 1))) BC OL SL MC)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NRET)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBN3 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa R30P HC HZ HL0 HLM RFC RDP LFC LDP LDL Hnode Hn Hm HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as (((P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2) & P13 & P17 & P5)
                   & P12 & P10 & P14).
  assert (PFn : pb FC n = arr_get FC n)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PFm : pb FC m_ = arr_get FC m_)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDn : wb DP n = arr_get DP n)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  assert (PDm : wb DP m_ = arr_get DP m_)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  pose proof (RDP n ltac:(lia)) as Rdn. pose proof (RDP m_ ltac:(lia)) as Rdm.
  pose proof (RFC n ltac:(lia)) as Rfn. pose proof (RFC m_ ltac:(lia)) as Rfm.
  pose proof (tree_evenB n ltac:(lia)) as TEVn.
  pose proof (tree_evenB m_ ltac:(lia)) as TEVm.
  pose proof (tree_evenB node ltac:(lia)) as TEVnode.
  destruct (Z.ltb_spec (arr_get DP m_) (arr_get DP n)) as [Cd|Cd].
    (* site S3: the run opened, one sentence per assert, last goal first *)
  - run_open btCn3 VBn 130%nat
        [true; true; true; true; true; true; true; true; false; false; false; true; true; false; true; true; false;
         true; true; true; false; false; false; false]
        [RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 38)); RVal (ELit 0);
         RVal (EApp1 0 (EVar 35)); RVal (ESub (ELit 18446744073709551615) (EAdd (EVar 32) (ELit 5308)));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 32)]
        NP3 [S; T; 0; n; node; sa; m_; E] FC DL h DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    28: (go_fast).
    27: (go_fast).
    26: (go_fast).
    25: (go_fast).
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
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    26: (go_fast).
    25: (go_fast).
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
    59: (go_fast).
    58: (go_fast).
    57: (go_fast).
    56: (go_fast).
    55: (go_fast).
    54: (go_fast).
    53: (go_fast).
    52: (go_fast).
    51: (go_fast).
    50: (go_fast).
    49: (go_fast).
    48: (go_fast).
    47: (go_fast).
    46: (go_fast).
    45: (go_fast).
    44: (go_fast).
    43: (go_fast).
    42: (go_fast).
    41: (go_fast).
    40: (go_fast).
    39: (go_fast).
    38: (go_fast).
    37: (go_fast).
    36: (go_fast).
    35: (go_fast).
    34: (go_fast).
    33: (go_fast).
    32: (go_fast).
    31: (go_fast).
    30: (go_fast).
    29: (go_fast).
    28: (go_fast).
    27: (go_fast).
    26: (go_fast).
    25: (go_fast).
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
    finn1 Hms HB HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1].
    finn2a Hms.
    1: finn2b.
    1: split; [bt_rod_tower HRC MS MP MF|].
    1: split; [bt_ag_tower HAG|].
    1: intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx.
    1: split; [repeat split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
  - exfalso; clear - R30P Cd; lia.
Qed.

Lemma n_3A_ge : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP m_ ->
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOCM m1 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= n < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= m_ < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  N2REGS regs node n m_ ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x86c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC m_)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h 1 node) hl HM
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP n m_ + 1))) BC OL SL MC)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NRET)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBN3 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa R30P HC HZ HL0 HLM RFC RDP LFC LDP LDL Hnode Hn Hm HR0.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as (((P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2) & P13 & P17 & P5)
                   & P12 & P10 & P14).
  assert (PFn : pb FC n = arr_get FC n)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PFm : pb FC m_ = arr_get FC m_)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDn : wb DP n = arr_get DP n)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  assert (PDm : wb DP m_ = arr_get DP m_)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  pose proof (RDP n ltac:(lia)) as Rdn. pose proof (RDP m_ ltac:(lia)) as Rdm.
  pose proof (RFC n ltac:(lia)) as Rfn. pose proof (RFC m_ ltac:(lia)) as Rfm.
  pose proof (tree_evenB n ltac:(lia)) as TEVn.
  pose proof (tree_evenB m_ ltac:(lia)) as TEVm.
  pose proof (tree_evenB node ltac:(lia)) as TEVnode.
  destruct (Z.ltb_spec (arr_get DP m_) (arr_get DP n)) as [Cd|Cd].
  - exfalso; clear - R30P Cd; lia.
    (* site S4: the run opened, one sentence per assert, last goal first *)
  - run_open btCn3 VBn 130%nat
        [true; true; true; true; true; true; true; true; false; false; false; true; true; false; true; true; false;
         false; true; true; false; false; false; false]
        [RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 38)); RVal (ELit 0);
         RVal (EApp1 0 (EVar 35)); RVal (ESub (ELit 18446744073709551615) (EAdd (EVar 32) (ELit 5308)));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 32)]
        NP3 [S; T; 0; n; node; sa; m_; E] FC DL h DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    28: (go_fast).
    27: (go_fast).
    26: (go_fast).
    25: (go_fast).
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
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    26: (go_fast).
    25: (go_fast).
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
    59: (go_fast).
    58: (go_fast).
    57: (go_fast).
    56: (go_fast).
    55: (go_fast).
    54: (go_fast).
    53: (go_fast).
    52: (go_fast).
    51: (go_fast).
    50: (go_fast).
    49: (go_fast).
    48: (go_fast).
    47: (go_fast).
    46: (go_fast).
    45: (go_fast).
    44: (go_fast).
    43: (go_fast).
    42: (go_fast).
    41: (go_fast).
    40: (go_fast).
    39: (go_fast).
    38: (go_fast).
    37: (go_fast).
    36: (go_fast).
    35: (go_fast).
    34: (go_fast).
    33: (go_fast).
    32: (go_fast).
    31: (go_fast).
    30: (go_fast).
    29: (go_fast).
    28: (go_fast).
    27: (go_fast).
    26: (go_fast).
    25: (go_fast).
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
    finn1 Hms HB HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1].
    finn2a Hms.
    1: finn2b.
    1: split; [bt_rod_tower HRC MS MP MF|].
    1: split; [bt_ag_tower HAG|].
    1: intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx.
    1: split; [repeat split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
Qed.

Lemma n_3A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOCM m1 ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get DP i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len FC = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DP = 573 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  0 <= node < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= n < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> 0 <= m_ < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t ->
  N2REGS regs node n m_ ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x86c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC n + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get FC m_)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 node)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set h 1 node) hl HM
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.dmax DP n m_ + 1))) BC OL SL MC)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NRET)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBN3 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRF HRS HS8 Hcf Hsa.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa.
  destruct (Z_lt_le_dec (arr_get DP m_) (arr_get DP n)) as [R30P|R30P].
  - exact (n_3A_lt regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa R30P).
  - exact (n_3A_ge regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ Fv FBa R30P).
Qed.

End Walk.
End FXG.
