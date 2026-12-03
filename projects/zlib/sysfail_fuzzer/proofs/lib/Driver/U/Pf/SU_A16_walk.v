(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S16_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x634)).
Definition S16_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x640)).      
Definition S16_SDBASE : Z := (addr! (AddrUS.d_sc_dict + 980)).        
Definition S16_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x66c)).   
Definition S16_RET_ISD : Z := (addr! (AddrUS.f_dsl_step + 0x680)).     
Definition S16_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x69c)).    
Definition S16_RET_MSG : Z := (addr! (AddrUS.f_dsl_step + 0x6a8)).     
Definition S16_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S16_FMT : Z := AddrUS.a_dsl_step_15.       

 
Lemma ss16_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S16_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_want_inf) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S16_ENTRY, S16_RET_WI in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma ss16_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
   
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S16_EXIT) fc None m (seg_rom psegsUS))) ->
   
  (pv <> 0 -> sdict = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 S16_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S16_EXIT) fc None m (seg_rom psegsUS))) ->
   
  (pv <> 0 -> sdict <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S16_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 sdict)
                       (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 S16_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SDR MI SD KS0 KS1 KC.
  unfold S16_RET_WI, S16_RET_STAGE, S16_EXIT, S16_SDBASE in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. br_f B1. try clear B1.   zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.



Lemma ss16_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S16_RET_ISD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                    (Z_to_bv 64 n) x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S16_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_inflateSetDictionary) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S16_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR SDR NR MI SD K.
  unfold S16_RET_STAGE, S16_RET_ISD, S16_SDBASE in *.
   
  zstep. zstep. zstep. zstep. zstep.
   
  rewrite Z.add_0_r, (swrap32_id n) by lia. exact K.
Qed.



Lemma ss16_s3 : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S16_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n x8 (Z_to_bv 64 S16_FMT) n rc x14 x15 x16 x17
                    x18 rc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n rc x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_RET_ISD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S16_RET_ISD, S16_RET_NOTE, S16_FMT in *.
  do 7 zstep. exact K.
Qed.

 
Lemma ss16_s4 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S16_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 pv x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_note_msg) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S16_RET_NOTE, S16_RET_MSG in *.
  do 3 zstep. exact K.
Qed.

 
Lemma snez_rc : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ss16_s5 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S16_RET_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S16_RET_MSG, S16_EXIT in *.
   
  zstep. zstep.
  rewrite (snez_rc rcz RC).    
  exact K.
Qed.
