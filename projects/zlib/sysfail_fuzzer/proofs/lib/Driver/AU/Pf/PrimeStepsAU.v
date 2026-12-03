(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.
Ltac kmem9A K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAUS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAUS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| idtac ..] end end end end.

Section SA9Walk.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB SFB : Z).      

  Lemma sa9_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 (wz (FB+464)) (wz (FB+480)) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_def) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              x10 x11 x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA9_ENTRY, SA9_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 6 zstep.
    kmem9A K m; eassumption.
  Qed.

  Lemma byte_entry (Q:machine_state->Prop) (RNG:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9
           x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA9_RET_WD) fc None m (seg_rom psegsAUS)).
  Proof. intro K;unfold SA9_RET_WD,SA9_RET_U8 in *;do 3 zstep;exact K. Qed.

  Lemma short_entry (Q:machine_state->Prop) (RNG:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9
           x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x10 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA9_RET_U8) fc None m (seg_rom psegsAUS)).
  Proof. intro K;unfold SA9_RET_U8,SA9_RET_U16 in *;do 3 zstep;exact K. Qed.
  Lemma sa9_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (b58 b60 : bv 8) (w1 w2 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> 0 <= SFB -> SFB + 64 <= 2^64 -> (SFB + 64 <= FB \/ FB + 512 <= SFB) ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SFB + 58) [C1 b58] -> rw_cells psegsAUS m (FB + 464) [C4 w1] ->
    rw_cells psegsAUS m (SFB + 60) [C1 b60] -> rw_cells psegsAUS m (FB + 480) [C4 w2] ->
    rng RNG (SFB + 58) 1 -> rng RNG (FB + 464) 4 -> rng RNG (SFB + 60) 1 -> rng RNG (FB + 480) 4 ->
    (forall m', munch [(SFB + 58, SFB + 59); (FB + 464, FB + 468); (SFB + 60, SFB + 61); (FB + 480, FB + 484)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 58) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m' (FB + 464) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (SFB + 60) [C1 (Z_to_bv 8 4)] -> rw_cells psegsAUS m' (FB + 480) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 (wz 2) (wz (FB + 464)) (wz (FB + 480)) x10 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_NTEST) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 (wz (FB + 464)) (wz (FB + 480)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_U16) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 S0 S1' AP MI C58 L1 C60 L2 R58 RL1 R60 RL2 K. unfold SA9_RET_U16, SA9_NTEST in *.
    pose proof (munch_refl [(SFB + 58, SFB + 59); (FB + 464, FB + 468); (SFB + 60, SFB + 61); (FB + 480, FB + 484)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    do 7 zstep.
    repeat rewrite Z.add_0_r.
    kmem9A K m;eassumption.
  Qed.
  Lemma sa9_n : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_BAIL) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_PEND) x2 x3 x4 x5 x6 x7 x8 x9
                              (wz pv) x22 x23 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_NTEST) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros range zero some;unfold SA9_NTEST,SA9_BAIL,SA9_RET_PEND in *.
    zstep;destruct (Z.eq_dec pv 0) as [->|nonzero].
    - brF_t B0;exact (zero eq_refl).
    - brF_f B0;do 4 zstep;exact (some nonzero).
  Qed.
  Lemma sa9_bail : forall (Q : machine_state -> Prop) (RNG : footprint) (b58 b60 : bv 8) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (SFB + 58) [C1 b58] -> rw_cells psegsAUS m (SFB + 60) [C1 b60] ->
    rng RNG (SFB + 58) 1 -> rng RNG (SFB + 60) 1 ->
    (forall m', munch [(SFB + 58, SFB + 59); (SFB + 60, SFB + 61)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 58) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAUS m' (SFB + 60) [C1 (Z_to_bv 8 (-8))] ->
       forall y10 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              y10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB)
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_BAIL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1' MI C58 C60 R58 R60 K. unfold SA9_BAIL, SAU_DEPI in *.
    pose proof (munch_refl [(SFB + 58, SFB + 59); (SFB + 60, SFB + 61)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    zstep.
     
    first [ replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac ].
     
    do 3 zstep.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    repeat match goal with H : rw_cells psegsAUS _ _ [C1 _] |- _ => first [rewrite E8a in H | rewrite E8b in H] end.
    kmem9A K m;eassumption.
  Qed.
  Lemma sa9_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv hnv pend : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> 0 <= FB -> FB + 512 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
    rw_cells psegsAUS m (S1 + 112) [CB 8 (le8 (wz hnv))] -> rw_cells psegsAUS m (FB + 464) [C4 (wz pend)] ->
    rng RNG (S1 + 112) 8 -> rng RNG (FB + 464) 4 ->
    let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
    (need = true ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_RESET) x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 (wz (FB + 464)) x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS))) ->
    (need = false -> forall y10 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              y10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 (wz (FB + 464)) x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                            FR (wz SA9_RET_HSET) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 (wz (FB + 464)) x23 x24 (wz pv) x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_PEND) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB F0 F1 HNR PDR C112 CP RH RP need KR KJ.
    unfold SA9_RET_PEND, SA9_RET_RESET, SA9_RET_HSET in *.
     
    zstep. zstep. zstep.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A09_walk.bit8_byte1U9 hnv) by lia.
    destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
    - brF_f B0. try clear B0.
       
      zstep. zstep. repeat rewrite Z.add_0_r.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A09_walk.sx32_eqb0P9 pend) by lia.
      destruct (Z.eq_dec pend 0) as [P0|P1].
      + subst pend. brF_t B1. try clear B1.
        eapply KJ. unfold need. rewrite ?U0. reflexivity.
      + brF_f B1. try clear B1.
         
        zstep. zstep.
        eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
    - brF_t B0. try clear B0.
      zstep. zstep.
      eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
  Qed.

  Lemma after_reset (Q:machine_state->Prop) (RNG:footprint) (rcz hnv pv:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31:word) :
    0<=S1 -> S1+120<=2^64 -> S1 mod 8=0 -> -2^31<=rcz<2^31 -> 0<=hnv<2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (S1+112) [C8 (wz hnv)] -> rng RNG (S1+112) 8 ->
    (rcz<>0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz rcz) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31) FR (wz SA9_BAIL) fc None m (seg_rom psegsAUS))) ->
    (rcz=0 -> evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_HSET) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           x27 (wz 3) (wz pv) (wz pv) (wz (Z.land hnv (-257))) x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz rcz) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 (wz pv) x26 x27 x28 x29 x30 x31) FR (wz SA9_RET_RESET) fc None m (seg_rom psegsAUS)).
  Proof. intros s0 top eight rr hr mi cell fr nz zero. unfold SA9_RET_RESET,SA9_BAIL,SA9_RET_HSET in *.
    zstep. destruct (Z.eq_dec rcz 0) as [->|notzero].
    - brF_f B0. do 7 zstep. rewrite ?(land_m257A hnv hr). exact (zero eq_refl).
    - brF_t_by B0 ltac:(first [lia|apply (SA_A13_walk.land64_nz13 rcz);[lia|exact notzero|exact B0]]).
      exact (nz notzero). Qed.
  Lemma sa9_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (b:Z) (w1 w2 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x27 x28 x29 x30 x31 : word),
    0<=b<256 -> 0 <= FB -> FB + 512 <= 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 464) [C4 w1] -> rw_cells psegsAUS m (FB + 480) [C4 w2] ->
    rng RNG (FB + 464) 4 -> rng RNG (FB + 480) 4 ->
    (forall m', munch [(FB + 464, FB + 468); (FB + 480, FB + 484)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 464) [C4 (wz 0)] -> rw_cells psegsAUS m' (FB + 480) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_PRIME) x2 x3 x4 x5 x6 x7 x8 x9
                              x25 (wz (b mod 18)) x24 x13 x14 x15 x16 x17 x18 x19
                              x20 (wz (b mod 18)) (wz (FB + 464)) (wz (FB + 480)) x24 x25 (wz b) x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_deflatePrime) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 (wz (FB + 464)) (wz (FB + 480)) x24 x25 (wz b) x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_HSET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros b_range F0 F1 MI L1 L2 RL1 RL2 K. unfold SA9_RET_HSET, SA9_RET_PRIME in *.
    pose proof (munch_refl [(FB + 464, FB + 468); (FB + 480, FB + 484)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 14 zstep.
    repeat rewrite Z.add_0_r.
    rewrite ?(SU_A09_walk.mod18_u9 b b_range).
    kmem9A K m;eassumption.
  Qed.
  Lemma sa9_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_PEND2) x2 x3 x4 x5 x6 x7 x8 x9
                              x25 x22 x23 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x10 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_deflatePending) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA9_RET_PRIME) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA9_RET_PRIME, SA9_RET_PEND2 in *.
    do 5 zstep.
    exact K.
  Qed.
  Lemma sa9_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (pd pb : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> 0 <= pd < 2^31 -> 0 <= pb < 2^31 ->
    rw_cells psegsAUS m (FB + 464) [C4 (wz pd)] -> rw_cells psegsAUS m (FB + 480) [C4 (wz pb)] ->
    rng RNG (FB + 464) 4 -> rng RNG (FB + 480) 4 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA9_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9
                              (wz vA) (wz SA9_FMT) x21 x24 x26 (wz pd) (wz pb) x17 x18 x19
                              x20 x21 (wz (FB + 464)) (wz (FB + 480)) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                              x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                              x20 x21 (wz (FB + 464)) (wz (FB + 480)) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA9_RET_PEND2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 PDR PBR L1 L2 RL1 RL2 K. unfold SA9_RET_PEND2, SA9_RET_NOTE, SA9_FMT in *.
    do 9 zstep.
    rewrite ?(sx32_small pd) by lia. rewrite ?(sx32_small pb) by lia.
    repeat rewrite Z.add_0_r.
    exact K.
  Qed.

  Lemma sa9_s9 (Q:machine_state->Prop) (RNG:footprint) (rcz:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31:word) :
  -2^31<=rcz<2^31 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 x24 x25 (wz rcz) x27 x28 x29 x30 x31) FR (wz SA9_BAIL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
           x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 x21 x22 x23 x24 x25 (wz rcz) x27 x28 x29 x30 x31) FR (wz SA9_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof. intros rr K;unfold SA9_RET_NOTE,SA9_BAIL in *;zstep;rewrite ?(SU_A09_walk.snez_rcU9 rcz) by lia;exact K. Qed.
End SA9Walk.
