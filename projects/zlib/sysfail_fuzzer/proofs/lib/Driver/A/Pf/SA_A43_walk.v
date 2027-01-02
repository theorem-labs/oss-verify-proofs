(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA43_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x418)).
Definition SA43_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x428)).    
Definition SA43_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x434)).     
Definition SA43_RET_GETS : Z := (addr! (AddrAS.f_dsl_step + 0x474)).    
Definition SA43_RET_ERR : Z := (addr! (AddrAS.f_dsl_step + 0x494)).     
Definition SA43_RET_EOF : Z := (addr! (AddrAS.f_dsl_step + 0x4a8)).     
Definition SA43_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x4c8)).    
Definition SA43_RET_SL : Z := (addr! (AddrAS.f_dsl_step + 0x4d8)).      
Definition SA43_RET_REP : Z := (addr! (AddrAS.f_dsl_step + 0x4b80)).    
Definition SA43_SCIO : Z := AddrAS.d_sc_io.                              
Definition SA43_FMT : Z := AddrAS.d___str__97.       
Definition SA43_LINE : Z := AddrAS.d___str__98.      
 
Definition SA43_BND : Z := 32769.

Lemma sa43_entry_arm : SA_ARM_ENTRY 43 = SA43_ENTRY.
Proof. vm_compute. reflexivity. Qed.



Lemma bnd43A : forall u B M C, 0 <= u < 65536 -> B = 32769 -> M = 2^64 -> C = 2^64 - 32769 ->
  bv_swrap 32 (u + Z.land ((Z.b2z (u <? B) + -1) mod M) C) = u mod SA43_BND.
Proof.
  intros u B M C U -> -> ->. unfold SA43_BND.
  assert (SW : forall X, bv_swrap 32 X = (X + 2147483648) mod 4294967296 - 2147483648) by (intros X; reflexivity).
  rewrite SW.
  destruct (Z.ltb_spec u 32769) as [L|L]; cbn [Z.b2z].
  - replace (Z.land ((1 + -1) mod 2^64) (2^64 - 32769)) with 0 by reflexivity.
    rewrite Z.add_0_r. rewrite (Z.mod_small (u + 2147483648) 4294967296) by lia.
    rewrite (Z.mod_small u 32769) by lia. lia.
  - replace (Z.land ((0 + -1) mod 2^64) (2^64 - 32769)) with (2^64 - 32769) by reflexivity.
    replace ((u + (2^64 - 32769) + 2147483648) mod 4294967296) with (u - 32769 + 2147483648).
    + replace (u mod 32769) with (u - 32769).
      * lia.
      * apply (Z.mod_unique_pos u 32769 1 (u - 32769)); lia.
    + apply (Z.mod_unique_pos (u + (2^64 - 32769) + 2147483648) 4294967296 4294967296 (u - 32769 + 2147483648)); lia.
Qed.

Ltac bnd43_fix u UR :=
  lazymatch goal with |- context [bv_swrap 32 (u + Z.land ((Z.b2z (u <? ?B) + -1) mod ?M) ?C)] =>
    rewrite (bnd43A u B M C UR eq_refl eq_refl eq_refl) end.

Section SA43Walk.
  Context {rc : runConstT}.

   
  Lemma sa43_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA43_ENTRY, SA43_RET_HGET in *.
    zrun_toA K.
  Qed.

   
  Lemma sa43_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (pw : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 pw x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 pw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA43_RET_HGET, SA43_RET_U16 in *.
    zrun_toA K.
  Qed.

   
  Lemma sa43_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (ev s7w s8w s9w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA43_FMT) s8w s9w s7w ev x16 x17
                              x18 x19 (wz vA) x21 x22 s7w s8w s9w x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 ev x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 s7w s8w s9w x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_EOF) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA43_RET_EOF, SA43_RET_NOTE, SA43_FMT in *.
    zrun_toA K.
  Qed.

   
  Lemma sa43_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (q : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= q < 2^64 ->
    (q = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (q <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_SL) x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz q) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f___interceptor_trampoline_strlen) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz q) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros QR K0 KS. unfold SA43_RET_NOTE, SA43_RET_SL, SA_DEPI in *.
    zrun_brA.
    destruct (Z.eq_dec q 0) as [QZ|QNZ].
    - subst q. brF_f B0. try clear B0. zrun_toA (K0 eq_refl).
    - brF_t B0. try clear B0. zrun_toA (KS QNZ).
  Qed.

   
  Lemma sa43_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (sw lw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA43_LINE) (wz 0) sw lw x15 x16 x17
                              x18 x19 (wz vA) sw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 lw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) sw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_SL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA43_RET_SL, SA43_RET_REP, SA43_LINE in *.
    zrun_toA K.
  Qed.

   
  Lemma sa43_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_REP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA43_RET_REP, SA_DEPI in *.
    zrun_toA K.
  Qed.

  

  Lemma sa43_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB pv u : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= u < 65536 -> 0 <= FB -> FB + 208 < 2^64 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA43_RET_GETS) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz SA43_SCIO) (wz (u mod SA43_BND))
                                 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 (wz pv) (wz (FB + 208)) (wz (u mod SA43_BND))
                                 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR UR F0 F1 K0 KC. unfold SA43_RET_U16, SA43_RET_GETS, SA43_SCIO, SA43_BND, SA_DEPI in *.
    zrun_brA.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zrun_toA (K0 eq_refl).
    - brF_t B0. try clear B0.
       
      zrun_toA_fix (KC PNZ) ltac:(first [bnd43_fix u UR]).
  Qed.
End SA43Walk.
