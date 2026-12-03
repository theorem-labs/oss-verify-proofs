(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA52_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x2e04)).
Definition SA52_RET_HGET : Z := (addr! (AddrAUS.f_dsl_step + 0x2e14)).    
Definition SA52_RET_TELL : Z := (addr! (AddrAUS.f_dsl_step + 0x2e1c)).    
Definition SA52_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x2e34)).    
Definition SA52_FMT : Z := AddrAUS.d___str__117.                           

Lemma sa52_entry_arm : SAU_ARM_ENTRY 52 = SA52_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
Lemma srl63_signA : forall v, -2^63 <= v < 2^63 -> Z.shiftr (v mod 2^64) 63 = (if v <? 0 then 1 else 0).
Proof.
  intros v R. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec v 0).
  - rewrite <- (Z.mod_add v 1 (2^64)) by lia. rewrite Z.mod_small by lia.
    replace (v + 1 * 2^64) with (1 * 2^63 + (v + 2^63)) by lia.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (v + 2^63)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

Section SA52Walk.
  Context {rc : runConstT}.

   
  Lemma sa52_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA52_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA52_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA52_ENTRY, SA52_RET_HGET in *.
    zrun_toA K.
  Qed.

   
  Lemma sa52_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA52_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gztell) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA52_RET_HGET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR K0 KC. unfold SA52_RET_HGET, SA52_RET_TELL, SAU_DEPI in *.
    zrun_brA.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_t B0. try clear B0. zrun_toA (K0 eq_refl).
    - brF_f B0. try clear B0. zrun_toA (KC PNZ).
  Qed.

   
  Lemma sa52_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (r : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA52_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA52_FMT) r
                              x13 x14 x15 x16 x17 x18 x19 x20 r x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA52_RET_TELL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA52_RET_TELL, SA52_RET_NOTE, SA52_FMT in *.
    zrun_toA K.
  Qed.

   
  Lemma sa52_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^63 <= v < 2^63 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if v <? 0 then 1 else 0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz v) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA52_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VR K. unfold SA52_RET_NOTE, SAU_DEPI in *.
    zrun_toA_fix K ltac:(
      first [ rewrite (srl63_signA v VR)
            | match goal with |- context [Z.shiftr ?t 63] =>
                replace (Z.shiftr t 63) with (if v <? 0 then 1 else 0)
                  by (rewrite <- (srl63_signA v VR); f_equal;
                      first [ reflexivity
                            | change (2^64) with (2^64); reflexivity
                            | rewrite Z.land_ones by lia; reflexivity ])
              end ]).
  Qed.
End SA52Walk.
