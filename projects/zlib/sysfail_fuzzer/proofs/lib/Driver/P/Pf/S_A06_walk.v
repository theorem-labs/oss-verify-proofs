(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S6P_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1268)).
Definition S6P_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0x1274)).      
Definition S6P_SDBASE : Z := AddrPS.p_dsl_step__127c.    
Definition S6P_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x12a0)).   
Definition S6P_RET_DSD : Z := (addr! (AddrPS.f_dsl_step + 0x12b4)).     
Definition S6P_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x12d4)).    
Definition S6P_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).       
Definition S6P_FMT : Z := AddrPS.a_dsl_step_27.       

 
Lemma ps6_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S6P_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_want_def) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S6P_ENTRY, S6P_RET_WD in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma ps6_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m AddrPS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
   
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S6P_EXIT) fc None m (seg_rom psegsS))) ->
   
  (pv <> 0 -> sdict = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 S6P_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S6P_EXIT) fc None m (seg_rom psegsS))) ->
   
  (pv <> 0 -> sdict <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S6P_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 sdict)
                       (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 S6P_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR SDR MI SD KS0 KS1 KC.
  unfold S6P_RET_WD, S6P_RET_STAGE, S6P_EXIT, S6P_SDBASE in *.
   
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



Lemma ps6_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegsS m ->
  rw_cells psegsS m AddrPS.d_sc_dict [C8 (Z_to_bv 64 sdict)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S6P_RET_DSD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                    (Z_to_bv 64 n) x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S6P_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_deflateSetDictionary) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 S6P_SDBASE) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR SDR NR MI SD K.
  unfold S6P_RET_STAGE, S6P_RET_DSD, S6P_SDBASE in *.
   
  zstep. zstep. zstep. zstep. zstep.
   
  rewrite Z.add_0_r, (swrap32_id n) by lia. exact K.
Qed.



Lemma ps6_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (n rc aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (pv + AddrPS.o_z_stream__adler) [C8 aw] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S6P_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n x8 (Z_to_bv 64 S6P_FMT) n rc aw x15 x16 x17
                    rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n rc x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_RET_DSD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR MI AD K. unfold S6P_RET_DSD, S6P_RET_NOTE, S6P_FMT in *.
  do 8 zstep. exact K.
Qed.

 
Lemma snez_rc6p : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ps6_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S6P_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S6P_RET_NOTE, S6P_EXIT in *.
   
  zstep. zstep.
  rewrite (snez_rc6p rcz RC).
   
  zstep. exact K.
Qed.
