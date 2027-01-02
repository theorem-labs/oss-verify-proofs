(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/X_unregl.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta ae988db450e36e5a6942be1155a96147 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_unregi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation UNREG_W :=
  [(XS1_LO, XS1_HI); (XS2_LO, XS2_HI); (XS3_LO, XS3_HI); (0x5f9c00%Z, 0x5f9c01%Z); (0x5f9c01%Z, 0x5f9c03%Z)] (only parsing).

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
    ms' = MS (mkR ra' sp gp tp t0' t1' t2' s0' (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE)) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 2) (Z_to_bv 64 (symaddr (RtSymsA.sec_rodata + 0xb029))) (Z_to_bv 64 (symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals))) (Z_to_bv 64 (2^61)) (Z_to_bv 64 (symaddr Symbols.Asan.s_allow_after_dynamic_init))
                  (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE)) (Z_to_bv 64 0xc4e30) (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE)) (Z_to_bv 64 0xc7578) (Z_to_bv 64 0)
                  t3' t4' t5' t6')
             F (Z_to_bv 64 (symaddr (Symbols.Asan.s___asan_unregister_globals + 0x3c0)%Z)) fc None m' (seg_rom asegs)
    /\ munch UNREG_W m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' XS1_LO XS1_HI /\ stk asegs m' XS2_LO XS2_HI /\ stk asegs m' XS3_LO XS3_HI
    /\ rw_cells asegs m' 0x5f9c00 [C1 o1'] /\ rw_cells asegs m' 0x5f9c01 [C1 o2'] /\ rw_cells asegs m' (symaddr Symbols.Asan.s___odr_asan_gen__length_code) [C1 o3'].

Lemma unreg_loop : forall (gs : list gdesc) (K : Z)
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sp : word) F (fc : fcsr0) (m : mem) (o1 o2 o3 : byte),
  Forall (fun g => gd_okb g = true) gs -> Z.of_nat (length gs) = K -> 1 <= K <= 63 ->
  gds_at m ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K) gs ->
  rw_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL11asan_initedE) [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL17can_poison_memoryE) [C1 (Z_to_bv 8 1)] ->
  ro_cells asegs m (symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x18)%Z) [C4 (Z_to_bv 64 1)] ->
  ro_cells asegs m 0xc7578 [C8 (Z_to_bv 64 0x7fff8000)] ->
  ro_cells asegs m (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x78)%Z) [C8 (Z_to_bv 64 0xffffffffffffffff)] ->
  ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_memset))] ->
  stk asegs m XS1_LO XS1_HI -> stk asegs m XS2_LO XS2_HI -> stk asegs m XS3_LO XS3_HI ->
  rw_cells asegs m 0x5f9c00 [C1 o1] -> rw_cells asegs m 0x5f9c01 [C1 o2] -> rw_cells asegs m (symaddr Symbols.Asan.s___odr_asan_gen__length_code) [C1 o3] ->
  mem_inv asegs m ->
  evt asegs (unreg_loop_post sp gp tp F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE)) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 (symaddr (RtSymsA.sec_rodata + 0xb029))) (Z_to_bv 64 ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K)) (Z_to_bv 64 (2^61)) (Z_to_bv 64 (symaddr Symbols.Asan.s_allow_after_dynamic_init))
             (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE)) (Z_to_bv 64 0xc4e30) (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE)) (Z_to_bv 64 0xc7578) (Z_to_bv 64 K)
             t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s___asan_unregister_globals + 0x1bc)%Z)) fc None m (seg_rom asegs)).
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
  call (unreg_iter_head ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K) K beg srz); [exact REC| exact AI| exact CP| exact RG| exact SHC| exact THR| exact RMS
        | exact SC1| exact SC2| exact SC3| exact INS| lia| lia| lia| lia| lia| lia| lia| lia| lia| exact MI|].
  call (unreg_iter_tail ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K) K odr); [exact REC| exact O1| exact O2| exact O3| exact ODR| lia| lia| lia| assumption|].
  destruct (Z.eqb_spec K 1) as [EK|NK].
  - assert (GS0 : gs = []) by (destruct gs; [reflexivity| cbn [length] in LEN; lia]). subst gs.
    rewrite EK in *.
    apply evt_done. unfold unreg_loop_post.
    do 18 eexists. do 3 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [assumption|].
    split; [xunreg_assumption|]. split; [xunreg_assumption|]. split; [xunreg_assumption|].
    split; [xunreg_assumption|]. split; xunreg_assumption.
  - replace ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K + 64) with ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * (K - 1)) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
      replace pc with 278980 by (destruct (Z.eqb_spec K 1); [contradiction| reflexivity]) end.
    eapply evt_cut.
    + eapply (IH (K - 1)); try xunreg_assumption; try lia.
      replace ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * (K - 1)) with ((symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)) - 64 * K + 64) by lia.
      apply (gds_at_agree gs m _ _ GDS). apply (agree_of_munch _ _ _ _ MU0). intros xa Hxa. cbn [outside]. lia.
    + intros ms' PO. apply evt_done. unfold unreg_loop_post in PO |- *.
      destruct PO as (ra' & s0' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      o1' & o2' & o3' & E & MU' & WM' & MI' & R).
      exists ra', s0', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', o1', o2', o3'.
      split; [exact E|]. split; [| split; [| split; [exact MI'| exact R]]].
      * eapply munch_trans; [exact MU0| exact MU'].
      * eapply wmono_trans; [exact WM0| exact WM'].
Qed.

