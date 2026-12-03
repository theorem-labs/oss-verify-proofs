(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_unregl.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 15 of its 87 lines of code are new or changed and 91 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/X_unregl.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small D_kit X_xdefs X_unregi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation UNREG_W :=
  [(XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI); (0x601b00%Z, 0x601b01%Z); (0x601b01%Z, 0x601b03%Z)] (only parsing).

(* a hypothesis whose type is the goal's, up to the bytes the goal leaves open, found by head: eassumption (and a
   whole-type pattern H : ?P |- ?P) compares other hypotheses by conversion, which unfolds rw_cells / stk over the
   memory image and does not finish *)
Ltac xunreg_assumption :=
  match goal with
  | H : stk asegs ?mm ?a ?b |- stk asegs ?mm ?a ?b => exact H
  | H : rw_cells asegs ?mm ?a [C1 _] |- rw_cells asegs ?mm ?a [C1 _] => exact H
  | H : rw_cells asegs ?mm ?a ?cs |- rw_cells asegs ?mm ?a ?cs => exact H
  | H : ro_cells asegs ?mm ?a ?cs |- ro_cells asegs ?mm ?a ?cs => exact H
  | H : mem_inv asegs ?mm |- mem_inv asegs ?mm => exact H
  | H : Forall ?f ?l |- Forall ?f ?l => exact H
  end.

Definition unreg_loop_post (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra' s0' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (o1' o2' o3' : byte),
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0' (Z_to_bv 64 0x160fa8) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 2) (Z_to_bv 64 0x1b365) (Z_to_bv 64 0xcbd90) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xcccf0)
                  (Z_to_bv 64 0xc7fc8) (Z_to_bv 64 0xccd30) (Z_to_bv 64 0xccc78) (Z_to_bv 64 0xcf478) (Z_to_bv 64 0)
                  t3' t4' t5' t6')
             F (Z_to_bv 64 0x44eb0) fc None m' (seg_rom asegs)
    /\ munch UNREG_W m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' XS1_LO XS1_HI /\ stk asegs m' XS2_LO XS2_HI /\ stk asegs m' XS3_LO XS3_HI
    /\ rw_cells asegs m' 0x601b00 [C1 o1'] /\ rw_cells asegs m' 0x601b01 [C1 o2'] /\ rw_cells asegs m' 0x601b02 [C1 o3'].

Lemma unreg_loop : forall (gs : list gdesc) (K : Z)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sp : word) F (fc : fcsr0) (m : mem) (o1 o2 o3 : byte),
  Forall (fun g => gd_okb g = true) gs -> Z.of_nat (length gs) = K -> 1 <= K <= 78 ->
  gds_at m (0xcbd90 - 64 * K) gs ->
  rw_cells asegs m 0xd0158 [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m 0xcecdc [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m 0xccc90 [C4 (Z_to_bv 64 1)] ->
  ro_cells asegs m 0xcf478 [C8 (Z_to_bv 64 0x7fff8000)] ->
  ro_cells asegs m 0x161020 [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells asegs m 0xc7fc8 [C8 (Z_to_bv 64 0xbf604)] ->
  stk asegs m XS1_LO XS1_HI -> stk asegs m XS2_LO XS2_HI -> stk asegs m XS3_LO XS3_HI ->
  rw_cells asegs m 0x601b00 [C1 o1] -> rw_cells asegs m 0x601b01 [C1 o2] -> rw_cells asegs m 0x601b02 [C1 o3] ->
  mem_inv asegs m ->
  evt asegs (unreg_loop_post sp gp tp F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0x160fa8) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1b365) (Z_to_bv 64 (0xcbd90 - 64 * K)) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xcccf0)
             (Z_to_bv 64 0xc7fc8) (Z_to_bv 64 0xccd30) (Z_to_bv 64 0xccc78) (Z_to_bv 64 0xcf478) (Z_to_bv 64 K)
             t3 t4 t5 t6)
        F (Z_to_bv 64 0x44cac) fc None m (seg_rom asegs)).
Proof.
  induction gs as [|g gs IH]; intros K ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sp F fc m o1 o2 o3
    OK LEN HK GDS AI CP RG SHC THR RMS SC1 SC2 SC3 O1 O2 O3 MI.
  { cbn in LEN. lia. }
  inversion OK as [|g0 gs0 OKg OKgs]. subst g0 gs0.
  destruct GDS as (REC & GDS).
  destruct (gd_okb_spec g OKg) as (B0 & B8 & S8 & S8m & BT & ST8 & INS & ODR & Z1 & Z2 & Z3 & Z4 & Z5).
  cbn [length] in LEN.
  destruct g as [beg size srz name modn dyn loc odr]. cbn [gd_beg gd_size gd_srz gd_name gd_mod gd_dyn gd_loc gd_odr] in *.
  unfold gd_cells in REC. cbn [gd_beg gd_size gd_srz gd_name gd_mod gd_dyn gd_loc gd_odr] in REC.
  pose proof (munch_refl UNREG_W m) as MU0. pose proof (wmono_refl asegs m) as WM0.
  unfold SHB in INS.
  call (unreg_iter_head (0xcbd90 - 64 * K) K beg srz); [exact REC| exact AI| exact CP| exact RG| exact SHC| exact THR| exact RMS
        | exact SC1| exact SC2| exact SC3| exact INS| lia| lia| lia| lia| lia| lia| lia| lia| lia| exact MI|].
  call (unreg_iter_tail (0xcbd90 - 64 * K) K odr); [exact REC| exact O1| exact O2| exact O3| exact ODR| lia| lia| lia| assumption|].
  destruct (Z.eqb_spec K 1) as [EK|NK].
  - assert (GS0 : gs = []) by (destruct gs; [reflexivity| cbn [length] in LEN; lia]). subst gs.
    rewrite EK in *.
    apply evt_done. unfold unreg_loop_post.
    do 18 eexists. do 3 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
    split; [xunreg_assumption|]. split; [xunreg_assumption|]. split; [xunreg_assumption|].
    split; [xunreg_assumption|]. split; xunreg_assumption.
  - replace (0xcbd90 - 64 * K + 64) with (0xcbd90 - 64 * (K - 1)) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
      replace pc with 281772 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]) end.
    eapply evt_cut.
    + eapply (IH (K - 1)); try xunreg_assumption; try lia.
      replace (0xcbd90 - 64 * (K - 1)) with (0xcbd90 - 64 * K + 64) by lia.
      apply (gds_at_agree gs m _ _ GDS). apply (agree_of_munch _ _ _ _ MU0). intros xa Hxa. cbn [outside]. lia.
    + intros ms' PO. apply evt_done. unfold unreg_loop_post in PO |- *.
      destruct PO as (ra' & s0' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      o1' & o2' & o3' & E & MU' & WM' & MI' & R).
      exists ra', s0', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', o1', o2', o3'.
      split; [exact E|]. split; [| split; [| split; [exact MI'| exact R]]].
      * eapply munch_trans; [exact MU0| exact MU'].
      * eapply wmono_trans; [exact WM0| exact WM'].
Qed.

