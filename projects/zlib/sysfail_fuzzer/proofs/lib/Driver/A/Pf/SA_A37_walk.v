(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_wdefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Ltac rn37A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
Lemma snez_rc37A : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

Lemma snez_rc37B : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? Z.land rcz 18446744073709551615) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. apply snez_rc37A. exact R.
Qed.

Section SA37Walk.
  Context {rc : runConstT}.

   
  Lemma sa37_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA37_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA37_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA37_ENTRY, SA37_RET_HGET in *.
     
    do 4 zstep.
    first [exact K | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa37_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 38) [C1 sb] -> rng RNG (SFB + 38) 1 ->
    (forall m', munch [(SFB + 38, SFB + 39)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 38) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA37_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA37_RET_GZB) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA37_RET_GZB, SA37_ERR2 in *.
    pose proof (munch_refl [(SFB + 38, SFB + 39)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 3 zstep.
    rn37A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 38) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa37_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 512 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 304) [C4 w] ->
    rng RNG (FB + 304) 4 ->
    (forall m', munch [(FB + 304, FB + 308)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 304) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA37_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 304)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz (FB + 304)) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz (FB + 304)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA37_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA37_ERR2, SA37_RET_GZERR in *.
    pose proof (munch_refl [(FB + 304, FB + 308)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn37A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 304) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa37_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 512 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 64 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 304) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 38) [C1 sb] ->
    rng RNG (FB + 304) 4 -> rng RNG (SFB + 38) 1 ->
    (forall m', munch [(SFB + 38, SFB + 39)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 38) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA37_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA37_FMT) x21 x24 (wz e) x15
                                 x16 x17 x18 (wz SFB) (wz vA) x21 x22 (wz (FB + 304)) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_note) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) (wz vA) x21 x22 (wz (FB + 304)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA37_RET_GZERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA37_RET_GZERR, SA37_RET_NOTE, SA37_FMT in *.
    pose proof (munch_refl [(SFB + 38, SFB + 39)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 2 zstep.
     
    first [replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac "noNEG8"].
     
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn37A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 38) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CS1 | rewrite E8b in CS1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "NOTEGOAL"; match type of CS1 with ?T => idtac "CS1:" T end;
            match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa37_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA37_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC K. unfold SA37_RET_NOTE, SA_DEPI in *.
     
    do 2 zstep.
    first [rewrite (snez_rc37A rcz RC) | rewrite (snez_rc37B rcz RC)
          | idtac "TAILPRE"; match goal with |- ?G => idtac G end; fail 1].
    first [exact K | idtac "TAILGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA37Walk.

 
Lemma sa37_entry_arm : SA_ARM_ENTRY 37 = SA37_ENTRY.
Proof. vm_compute. reflexivity. Qed.
