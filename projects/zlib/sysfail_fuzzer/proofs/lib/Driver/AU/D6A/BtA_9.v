(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate BtA_9 to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBuildTree4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require PqDownHeapB6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_pq.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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


Hypothesis HPQD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.PqDownHeapB6a.pqdownheap_run6aB.

Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.



Variable (SPq : Z).
Hypothesis HSPq : sa - 96 <= SPq <= sa.

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation LOCM := (BtA_5.LOCM S sa).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t SPq).
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t).



Definition CLOBE : list reg :=
  [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 23; 25; 26; 28; 29; 30; 31]%bv.
 
Local Ltac frc H r Hr := rewrite (H r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

 
Section Ml.
Variables (BC : arr) (OL SL MC : Z).
Local Abbreviation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).

Lemma pq_flatA : forall FC DL HP HL HM DP k,
  pqdownheap (W6 FC DL HP HL HM DP) t k = W6 FC DL (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t k)) HL HM DP.
Proof using.
  intros. rewrite (pqdownheap_shape (W6 FC DL HP HL HM DP) t k) at 1. rewrite bt_set_heap. reflexivity.
Qed.

Definition RNGA (FC DP : arr) : Prop :=
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
  /\ arr_len FC = tsize t /\ arr_len DP = 573.

Lemma RNGA_set : forall FC DP node a b, RNGA FC DP -> 0 <= node < tsize t ->
  RNGA (arr_set FC node (wrap16 a)) (arr_set DP node (wrap8 b)).
Proof using.
  intros FC DP node a b (RF & RD & LF & LD) Hn.
  split; [|split; [|split; [rewrite arr_len_set; exact LF | rewrite arr_len_set; exact LD]]].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb FC _); cbn [andb];
      [pose proof (wrap16_range' a); lia | apply RF; exact Hi..].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb DP _); cbn [andb];
      [rewrite wrap8_mod'; apply Z.mod_pos_bound; lia | apply RD; exact Hi..].
Qed.



Lemma tripA : forall regs m1 m FC DL h hl HM DP node Fv FBa,
  CI m1 m (W6 FC DL h hl HM DP) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 ->
  LOC m1 Fv FBa -> LOC2 m1 -> LOCM m1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_pq.PQ t hl h -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len h = 573 ->
  RNGA FC DP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  2 <= hl <= 572 -> 3 <= HM <= 573 -> 0 <= node < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  MREGS regs hl node ->
  let n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get h 1 in
  let HP2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.pqdownheap (W6 FC DL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set h 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get h hl)) (hl - 1) HM DP) t 1) in
  let m_ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get HP2 1 in
  let FC' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set FC node (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get FC n + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get FC m_)) in
  let DL' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set DL m_ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 node)) n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 node) in
  let HP3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node in
  let DP' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set DP node (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax DP n m_ + 1)) in
  let tr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.pqdownheap (W6 FC' DL' HP3 (hl - 1) (HM - 2) DP') t 1 in
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x708)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if 1 <? hl - 1 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x708)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xb64)) : word)) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W6 FC' DL' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_heap tr) (hl - 1) (HM - 2) DP')
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_pq.PQ t (hl - 1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_heap tr) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_heap tr) = 573
    /\ MREGS R (hl - 1) (node + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 5304)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBE = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HH HPQD HSPq Htt mem ra.
  intros regs m1 m FC DL h hl HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL Hhl Hhm Hnode HR0. cbv zeta.
  pose proof HRN as (RFC & RDP & LFC & LDP).
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Rn : 0 <= arr_get h 1 < tsize t) by (apply HPQ; lia).
   
  destruct (BtA_5.rm_runB F mem0 mem S p PBL ds ra sp sa t RNG HH HPQD FC DL HM DP BC OL SL MC SPq HSPq
              RFC RDP LFC LDP regs m1 m h hl node Fv FBa HC HZ HSB HL0 HLM HPQ HLh Hhl ltac:(lia) HR0)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  set (HP2 := ds_heap (pqdownheap (W6 FC DL (arr_set h 1 (arr_get h hl)) (hl - 1) HM DP) t 1)) in *.
  assert (Rm : 0 <= arr_get HP2 1 < tsize t) by (apply HP1; lia).
   
  destruct (BtA_6.n_1A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R1 m1 m2 FC DL HP2 (hl - 1) HM DP BC OL SL MC
              node (arr_get h 1) Fv FBa HC1 HZ HL0 HL2 HLM HL1 ltac:(lia) ltac:(lia) ltac:(lia) Hhm HR1)
    as (R2 & m3 & Hms2 & HC2 & HR2 & Hfr2).
  destruct (BtA_6.n_2A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R2 m1 m3 FC DL
              (arr_set HP2 (HM - 1) (arr_get h 1)) (hl - 1) (HM - 1) DP BC OL SL MC node (arr_get h 1) (arr_get HP2 1)
              Fv FBa HC2 HZ HL0 HLM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HR2)
    as (R3 & m4 & Hms3 & HC3 & HR3 & Hfr3).
  replace (HM - 1 - 1) with (HM - 2) in HC3 by lia.
  destruct (BtA_6.n_3A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R3 m1 m4 FC DL
              (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) (hl - 1) (HM - 2) DP BC OL SL MC
              node (arr_get h 1) (arr_get HP2 1) Fv FBa HC3 HZ HL0 HLM RFC RDP LFC LDP LDL Hnode Rn Rm HR3)
    as (R4 & m5 & Hms4 & HC4 & (A10 & A11 & A12 & A1) & Hfr4).
  set (FC' := arr_set FC node (wrap16 (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1)))) in *.
  set (DL' := arr_set (arr_set DL (arr_get HP2 1) (wrap16 node)) (arr_get h 1) (wrap16 node)) in *.
  set (HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) 1 node) in *.
  set (DP' := arr_set DP node (wrap8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1))) in *.
  pose proof (RNGA_set FC DP node (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1))
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1) HRN Hnode) as HRN'.
  fold FC' DP' in HRN'. destruct HRN' as (RFC' & RDP' & LFC' & LDP').
  assert (HL3 : arr_len HP3 = 573) by (unfold HP3; rewrite !arr_len_set; exact HL1).
  assert (HPQ3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_pq.PQ t (hl - 1) HP3).
  { unfold HP3. intros i Hi. rewrite !arr_get_set.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; try lia; apply HP1; lia. }
   
  destruct HR3 as (((P23 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P9 & P2) & P13 & P17 & P5)
                   & Q12 & Q10 & Q14).
  assert (HX4 : BtA_7.SXREGS S sa t SPq R4 node).
  { unfold BtA_7.SXREGS.
    repeat split;
      lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr4 r eq_refl); assumption end. }
   
  destruct (BtA_7.s_runB F mem0 mem S p PBL ds ra sp sa t RNG HH HPQD FC' DL' (HM - 2) DP' BC OL SL MC SPq HSPq
              RFC' RDP' LFC' LDP' R4 m1 m5 HP3 (hl - 1) node Fv FBa HC4 HZ HSB HL0 HL2 HPQ3 HL3
              ltac:(lia) ltac:(lia) A10 A11 A12 A1 HX4)
    as (R5 & m6 & Hms5 & HC5 & HP5 & HL5 & HR5 & H10 & Hfr5).
  exists R5, m6. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  split; [exact HC5|]. split; [exact HP5|]. split; [exact HL5|]. split; [exact HR5|]. split; [exact H10|].
  intros r Hr. frc Hfr5 r Hr. frc Hfr4 r Hr. frc Hfr3 r Hr. frc Hfr2 r Hr. exact (Hfr1 r ltac:(eapply reg_in_sub; [|exact Hr]; reflexivity)).
Qed.

Section Trip.
Variables (FC DL HP : arr) (HL HM : Z) (DP : arr) (node : Z).
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax DP n m_ + 1)).
Definition tripS : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma tripS_flat : tripS = W6 FC' DL' (ds_heap tripS) (HL - 1) (HM - 2) DP'.
Proof using. unfold tripS. apply pq_flatA. Qed.

Lemma L4_stepA : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f tripS t (node + 1) else tripS.
Proof using.
  

  intros f. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt4_unfold.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s3. unfold SMALLEST. autorewrite with btupd.
  rewrite (pq_flatA FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP).
  fold HP1. fold HP2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s5. autorewrite with btupd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s8. autorewrite with btupd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s9. autorewrite with btupd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s10. autorewrite with btupd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s12. unfold SMALLEST. autorewrite with btupd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.l1_bt_s13. unfold SMALLEST.
  unfold tripS. subst n m_ FC' DL' HP3 DP'. fold HP1. fold HP2.
  rewrite pqdownheap_heap_len, bt_heap_len. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax.
  replace (HM - 1 - 1) with (HM - 2) by lia. reflexivity.
Qed.
End Trip.

 
Lemma e_loopA : forall f regs m1 m FC DL HP HL HM DP node Fv FBa,
  CI m1 m (W6 FC DL HP HL HM DP) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 ->
  LOC m1 Fv FBa -> LOC2 m1 -> LOCM m1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_pq.PQ t HL HP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP = 573 ->
  RNGA FC DP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  MREGS regs HL node ->
  2 <= HL -> 2 * HL - 1 <= HM <= 573 -> 0 <= node -> node + HL <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t ->
  HL - 1 <= Z.of_nat f ->
  exists R m' FC' DL' HP' HM' DP',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.build_tree_loop4 f (W6 FC DL HP HL HM DP) t node = W6 FC' DL' HP' 1 HM' DP'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x708)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xb64)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W6 FC' DL' HP' 1 HM' DP') /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_pq.PQ t 1 HP' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP' = 573
    /\ RNGA FC' DP' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t
    /\ MREGS R 1 (node + HL - 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 5304) /\ HM' = HM - 2 * (HL - 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBE = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HH HPQD HSPq Htt mem ra.
  induction f as [|f IH];
    intros regs m1 m FC DL HP HL HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL HRE Hhl Hhm Hn0 Hnh Hf; [lia|].
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Hhl572 : HL <= 572) by lia.
  rewrite L4_stepA.
  destruct (tripA regs m1 m FC DL HP HL HM DP node Fv FBa HC HZ HSB HL0 HL2 HLM HPQ HLh HRN LDL
              ltac:(lia) ltac:(lia) ltac:(lia) HRE)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & H10 & Hfr1).
  pose proof (RNGA_set FC DP node
                (arr_get FC (arr_get HP 1)
                 + arr_get FC (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1))
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_5.dmax DP (arr_get HP 1)
                   (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1) + 1)
                HRN ltac:(lia)) as HRN1.
  assert (LDL1 : arr_len (arr_set (arr_set DL
             (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1)
             (wrap16 node)) (arr_get HP 1) (wrap16 node)) = tsize t) by (rewrite !arr_len_set; exact LDL).
  destruct (Z.leb_spec 2 (HL - 1)) as [C|C].
  - replace (1 <? HL - 1) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    rewrite (tripS_flat FC DL HP HL HM DP node).
    destruct (IH R1 m1 m2 _ _ _ (HL - 1) (HM - 2) _ (node + 1) Fv FBa HC1 HZ HSB HL0 HL2 HLM HP1 HL1 HRN1 LDL1 HR1 C
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m3 & FC' & DL' & HP' & HM' & DP' & E2 & Hms2 & HC2 & HP2 & HLh2 & HRN2 & LDL2 & HR2 & H102 & EHM & Hfr2).
    exists R2, m3, FC', DL', HP', HM', DP'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HP2|]. split; [exact HLh2|]. split; [exact HRN2|]. split; [exact LDL2|].
    split; [replace (node + HL - 1) with (node + 1 + (HL - 1) - 1) by lia; exact HR2|].
    split; [exact H102|].
    split; [lia|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (1 <? HL - 1) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    assert (EHL : HL = 2) by lia.
    rewrite (tripS_flat FC DL HP HL HM DP node). unfold tripS. replace (HL - 1) with 1 in * by lia.
    eexists R1, m2, _, _, _, (HM - 2), _. split; [reflexivity|].
    split; [exact Hms1|]. split; [exact HC1|]. split; [exact HP1|]. split; [exact HL1|].
    split; [exact HRN1|]. split; [exact LDL1|].
    split; [replace (node + HL - 1) with (node + 1) by lia; exact HR1|].
    split; [exact H10|].
    split; [lia | exact Hfr1].
Qed.

End Ml.

End Walk.
End FXG.
