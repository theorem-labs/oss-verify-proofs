(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/X_unregl.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/X_unregl.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ae988db450e36e5a6942be1155a96147 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_unregi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation UNREG_W :=
  [(XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI); (0x5fc800%Z, 0x5fc801%Z); (0x5fc801%Z, 0x5fc803%Z)] (only parsing).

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
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0' (Z_to_bv 64 0x15bca8) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 2) (Z_to_bv 64 0x1b309) (Z_to_bv 64 (symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals))) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc79f0)
                  (Z_to_bv 64 0xc30a8) (Z_to_bv 64 0xc7a30) (Z_to_bv 64 0xc7978) (Z_to_bv 64 0xca178) (Z_to_bv 64 0)
                  t3' t4' t5' t6')
             F (Z_to_bv 64 0x44608) fc None m' (seg_rom asegs)
    /\ munch UNREG_W m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' XS1_LO XS1_HI /\ stk asegs m' XS2_LO XS2_HI /\ stk asegs m' XS3_LO XS3_HI
    /\ rw_cells asegs m' 0x5fc800 [C1 o1'] /\ rw_cells asegs m' 0x5fc801 [C1 o2'] /\ rw_cells asegs m' 0x5fc802 [C1 o3'].

Lemma unreg_loop : forall (gs : list gdesc) (K : Z)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sp : word) F (fc : fcsr0) (m : mem) (o1 o2 o3 : byte),
  Forall (fun g => gd_okb g = true) gs -> Z.of_nat (length gs) = K -> 1 <= K <= 63 ->
  gds_at m ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K) gs ->
  rw_cells asegs m 0xcae58 [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m 0xc99dc [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m 0xc7990 [C4 (Z_to_bv 64 1)] ->
  ro_cells asegs m 0xca178 [C8 (Z_to_bv 64 0x7fff8000)] ->
  ro_cells asegs m 0x15bd20 [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells asegs m 0xc30a8 [C8 (Z_to_bv 64 0xba648)] ->
  stk asegs m XS1_LO XS1_HI -> stk asegs m XS2_LO XS2_HI -> stk asegs m XS3_LO XS3_HI ->
  rw_cells asegs m 0x5fc800 [C1 o1] -> rw_cells asegs m 0x5fc801 [C1 o2] -> rw_cells asegs m 0x5fc802 [C1 o3] ->
  mem_inv asegs m ->
  evt asegs (unreg_loop_post sp gp tp F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0x15bca8) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1b309) (Z_to_bv 64 ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K)) (Z_to_bv 64 (2^61)) (Z_to_bv 64 0xc79f0)
             (Z_to_bv 64 0xc30a8) (Z_to_bv 64 0xc7a30) (Z_to_bv 64 0xc7978) (Z_to_bv 64 0xca178) (Z_to_bv 64 K)
             t3 t4 t5 t6)
        F (Z_to_bv 64 0x44404) fc None m (seg_rom asegs)).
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
  call (unreg_iter_head ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K) K beg srz); [exact REC| exact AI| exact CP| exact RG| exact SHC| exact THR| exact RMS
        | exact SC1| exact SC2| exact SC3| exact INS| lia| lia| lia| lia| lia| lia| lia| lia| lia| exact MI|].
  call (unreg_iter_tail ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K) K odr); [exact REC| exact O1| exact O2| exact O3| exact ODR| lia| lia| lia| assumption|].
  destruct (Z.eqb_spec K 1) as [EK|NK].
  - assert (GS0 : gs = []) by (destruct gs; [reflexivity| cbn [length] in LEN; lia]). subst gs.
    rewrite EK in *.
    apply evt_done. unfold unreg_loop_post.
    do 18 eexists. do 3 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
    split; [xunreg_assumption|]. split; [xunreg_assumption|]. split; [xunreg_assumption|].
    split; [xunreg_assumption|]. split; xunreg_assumption.
  - replace ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K + 64) with ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * (K - 1)) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
      replace pc with 279556 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]) end.
    eapply evt_cut.
    + eapply (IH (K - 1)); try xunreg_assumption; try lia.
      replace ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * (K - 1)) with ((symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)) - 64 * K + 64) by lia.
      apply (gds_at_agree gs m _ _ GDS). apply (agree_of_munch _ _ _ _ MU0). intros xa Hxa. cbn [outside]. lia.
    + intros ms' PO. apply evt_done. unfold unreg_loop_post in PO |- *.
      destruct PO as (ra' & s0' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      o1' & o2' & o3' & E & MU' & WM' & MI' & R).
      exists ra', s0', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', o1', o2', o3'.
      split; [exact E|]. split; [| split; [| split; [exact MI'| exact R]]].
      * eapply munch_trans; [exact MU0| exact MU'].
      * eapply wmono_trans; [exact WM0| exact WM'].
Qed.

