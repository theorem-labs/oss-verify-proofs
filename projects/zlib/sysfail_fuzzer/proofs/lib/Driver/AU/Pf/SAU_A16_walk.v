(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SAU16_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x968)).
Definition SAU16_RET_WI : Z := (addr! (AddrAUS.f_dsl_step + 0x974)).      
Definition SAU16_SDBASE : Z := (addr! (AddrAUS.d_sc_dict - 544)).        
Definition SAU16_RET_STAGE : Z := (addr! (AddrAUS.f_dsl_step + 0x9a0)).   
Definition SAU16_RET_ISD : Z := (addr! (AddrAUS.f_dsl_step + 0x9b4)).     
Definition SAU16_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x9d0)).    
Definition SAU16_RET_MSG : Z := (addr! (AddrAUS.f_dsl_step + 0x9dc)).     
Definition SAU16_EXIT : Z := (addr! (AddrAUS.f_dsl_step + 0x3c1c)).       
Definition SAU16_FMT : Z := AddrAUS.d___str__59.       

Lemma sa16_entry_arm : SAU16_ENTRY = SAU_ARM_ENTRY 16.
Proof. vm_compute. reflexivity. Qed.
Lemma sa16_exit_depi : SAU16_EXIT = SAU_DEPI.
Proof. vm_compute. reflexivity. Qed.

 
Lemma snez_rc16A : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

Section SAU16Walk.
  Context {rc : runConstT}.
   
  Lemma sa16_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    (evtF psegsAUS RNG Q (MS (mkR (wz SAU16_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU16_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU16_ENTRY, SAU16_RET_WI in *.
    do 3 zstep. exact K.
  Qed.

  

  Lemma sa16_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv sdict : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    0 <= sdict < 2^64 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (pv = 0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> sdict = 0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sdict) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SAU16_SDBASE) x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> sdict <> 0 -> evtF psegsAUS RNG Q (MS (mkR (wz SAU16_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz sdict) (wz 32768) (wz 1) x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) (wz SAU16_SDBASE) x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU16_RET_WI) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR SDR MI SD RIMG K0 K1 KC.
    unfold SAU16_RET_WI, SAU16_RET_STAGE, SAU16_SDBASE, SAU_DEPI in *.
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      zstep. zstep. zstep.
      destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
      + subst sdict. brF_f B1. try clear B1. zstep. exact (K1 PNZ eq_refl).
      + brF_t B1. try clear B1.
        do 5 zstep. exact (KC PNZ DNZ).
  Qed.

  

  Lemma sa16_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv sdict n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    0 <= sdict < 2^64 ->
    0 <= n <= 32768 ->
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz sdict)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (evtF psegsAUS RNG Q (MS (mkR (wz SAU16_RET_ISD) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sdict) (wz n) x13 x14 x15 x16 x17 x18 x19 x20 (wz n) (wz pv) (wz SAU16_SDBASE) x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz AddrAUS.f_inflateSetDictionary) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) (wz SAU16_SDBASE) x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU16_RET_STAGE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR SDR NR MI SD RIMG K.
    unfold SAU16_RET_STAGE, SAU16_RET_ISD, SAU16_SDBASE in *.
    do 5 zstep.
    rewrite Z.add_0_r, (swrap32_id n) by lia.
    exact K.
  Qed.

  

  Lemma sa16_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (n rcw : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    (evtF psegsAUS RNG Q (MS (mkR (wz SAU16_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SAU16_FMT) n rcw x14 x15 x16 x17 x18 x19 x20 n x22 rcw x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 n x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU16_RET_ISD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU16_RET_ISD, SAU16_RET_NOTE, SAU16_FMT in *.
    do 7 zstep. exact K.
  Qed.

   
  Lemma sa16_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (pvw : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    (evtF psegsAUS RNG Q (MS (mkR (wz SAU16_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) pvw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 pvw x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 pvw x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
        FR (wz SAU16_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU16_RET_NOTE, SAU16_RET_MSG in *.
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa16_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 (wz rcz) x24 x25 x26 x27 x28 x29 x30 x31)
        FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz rcz) x24 x25 x26 x27 x28 x29 x30 x31)
        FR (wz SAU16_RET_MSG) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC K. unfold SAU16_RET_MSG, SAU_DEPI in *.
    do 3 zstep.
    rewrite (snez_rc16A rcz RC).
    exact K.
  Qed.

End SAU16Walk.
