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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA55_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x2928)).
Definition SA55_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x2938)).     
Definition SA55_RET_GZD : Z := (addr! (AddrAS.f_dsl_step + 0x294c)).      
Definition SA55_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x2958)).         
Definition SA55_RET_GZERR : Z := (addr! (AddrAS.f_dsl_step + 0x2968)).    
Definition SA55_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x2988)).     
Definition SA55_FMT : Z := AddrAS.d___str__119.                            

Lemma sa55_entry_arm : SA_ARM_ENTRY 55 = SA55_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
Ltac rn55A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA55Walk.
  Context {rc : runConstT}.

   
  Lemma sa55_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA55_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA55_ENTRY, SA55_RET_HGET in *.
    zrun_toA K.
  Qed.

  

  Lemma sa55_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv FB : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA55_RET_GZD) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz (FB + 48)) (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzdirect) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR K0 KC. unfold SA55_RET_HGET, SA55_RET_GZD, SA_DEPI in *.
    zrun_brA.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zrun_toA (K0 eq_refl).
    - brF_t B0. try clear B0. zrun_toA (KC PNZ).
  Qed.

  

  Lemma sa55_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 6) [C1 sb] -> rng RNG (SFB + 6) 1 ->
    (forall m', munch [(SFB + 6, SFB + 7)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 6) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA55_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_RET_GZD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA55_RET_GZD, SA55_ERR2 in *.
    pose proof (munch_refl [(SFB + 6, SFB + 7)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 3 zstep.
    rn55A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 6) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa55_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 48) [C4 w] ->
    rng RNG (FB + 48) 4 ->
    (forall m', munch [(FB + 48, FB + 52)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 48) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA55_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 48)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA55_ERR2, SA55_RET_GZERR in *.
    pose proof (munch_refl [(FB + 48, FB + 52)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn55A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 48) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa55_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 48) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 6) [C1 sb] ->
    rng RNG (FB + 48) 4 -> rng RNG (SFB + 6) 1 ->
    (forall m', munch [(SFB + 6, SFB + 7)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 6) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA55_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA55_FMT) x23 (wz e) x14 x15
                                 x16 x17 x18 (wz SFB) (wz vA) (wz (FB + 48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_note) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) (wz vA) (wz (FB + 48)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_RET_GZERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA55_RET_GZERR, SA55_RET_NOTE, SA55_FMT in *.
    pose proof (munch_refl [(SFB + 6, SFB + 7)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 2 zstep.
     
    first [replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac "noNEG8"].
     
    do 6 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn55A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 6) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CS1 | rewrite E8b in CS1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "NOTEGOAL"; match type of CS1 with ?T => idtac "CS1:" T end; fail 1].
  Qed.

   
  Lemma sa55_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA55_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA55_RET_NOTE, SA_DEPI in *.
    zrun_toA K.
  Qed.
End SA55Walk.
