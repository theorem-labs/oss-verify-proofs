(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

 
Definition S45_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).           
Definition S45_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x15cc)).       
Definition S45_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x15dc)).    
Definition S45_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x15f8)).   
Definition S45_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x1640)).    
Definition S45_RD0 : Z := (addr! (AddrPS.f_dsl_step + 0x2560)).         
Definition S45_RET_FLAG0 : Z := (addr! (AddrPS.f_dsl_step + 0x2568)).   
Definition S45_D0 : Z := (addr! (AddrPS.f_dsl_step + 0x2c10)).          
Definition S45_D1 : Z := (addr! (AddrPS.f_dsl_step + 0x2c14)).          
Definition S45_RET_FWRITE : Z := (addr! (AddrPS.f_dsl_step + 0x2c4c)).  
Definition S45_SC_IO : Z := AddrPS.d_sc_io.      
Definition S45_RET_GZERR : Z := (addr! (AddrPS.f_dsl_step + 0x2c64)).   
Definition S45_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2c88)).    
Definition S45_FMT : Z := AddrPS.a_dsl_step_72.   

 
Lemma divu_wz : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 -> mul_div M_DIVU (wz a) (wz b) = wz (a / b).
Proof.
  intros a b Ha Hb. rewrite SeqExec.m_divu by (rewrite unsigned_lit by lia; lia).
  unfold SeqExec.v_divu. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Section Arm45Segs.

   
  Lemma s_a45_c0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz S45_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz 5) (wz 0) x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_dsl_hget) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_ENTRY) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold S45_ENTRY, S45_RET_HGET in *. do 4 zstep. exact K. Qed.

   
  Lemma s_a45_c1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz S45_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz S45_SC_IO) (wz 32768) (wz 1) x14 x15 x16 x17
                          x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_stage_bytes) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_RET_HGET) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold S45_RET_HGET, S45_RET_STAGE, S45_SC_IO in *. do 7 zstep. exact K. Qed.

   
  Lemma s_a45_c3z : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x10 (wz 0) x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_D0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_RET_FLAG) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold S45_RET_FLAG, S45_D0 in *.
    zstep. zstep. first [br_f G; try clear G | if_false]. zstep. exact K.
  Qed.

   
  Lemma s_a45_c3d : forall (Q : machine_state -> Prop) (n size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^64 -> 0 < size < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz (n / size)) x10 (wz size) (wz 1)
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz n) x20 (wz size) x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz S45_RET_FLAG) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros NR SR K. unfold S45_RET_FLAG, S45_D1 in *.
    zstep. zstep. first [br_t G; try clear G | if_true]. do 3 zstep. rewrite (divu_wz n size NR SR). exact K.
  Qed.

   
  Lemma s_a45_r0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz S45_RET_FLAG0) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_RD0) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold S45_RD0, S45_RET_FLAG0 in *. do 2 zstep. exact K. Qed.

   
  Lemma s_a45_r1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x10 (wz 0) (wz 0) x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_RET_FLAG0) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold S45_RET_FLAG0, S45_D1 in *. do 4 zstep. exact K. Qed.

   
  Lemma s_a45_d0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz 0) x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_D0) fc None m (seg_rom psegsS)).
  Proof. intros until x31. intros K. unfold S45_D0, S45_D1 in *. zstep. exact K. Qed.

   
  Lemma s_a45_d1n : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_EXIT) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold S45_D1, S45_EXIT in *.
    zstep. first [br_t G; try clear G | if_true]. exact K.
  Qed.

  

  Lemma s_a45_d1o : forall (Q : machine_state -> Prop) (f ov : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < f < 2^64 -> 0 < ov < 2^64 ->
    evt psegsS Q (MS (mkR (wz S45_RET_FWRITE) x2 x3 x4 x5 x6 x7 x8 x9 (wz S45_SC_IO) (wz 4294967297) (wz 4294967296) (wz f) x14
                          x15 x16 x17 (wz f) x19 (wz ov) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz f) x19 (wz ov) x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros FR OR K. unfold S45_D1, S45_RET_FWRITE, S45_SC_IO in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    do 8 zstep. exact K.
  Qed.

  

  Lemma s_a45_d1v : forall (Q : machine_state -> Prop) (f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < f < 2^64 ->
    evt psegsS Q (MS (mkR (wz S45_RET_FWRITE) x2 x3 x4 x5 x6 x7 x8 x9 (wz S45_SC_IO) x21 x19 (wz f) x14
                          x15 x16 x17 (wz f) x19 (wz 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gzfwrite) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz f) x19 (wz 0) x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz S45_D1) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros FR K. unfold S45_D1, S45_RET_FWRITE, S45_SC_IO in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    do 6 zstep. exact K.
  Qed.

   
  Lemma s_a45_d2 : forall (Q : machine_state -> Prop) (SP r ov : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= r < 2^64 -> 0 <= ov < 2^64 ->
    mem_inv psegsS m -> rw_cells psegsS m (SP + 112) [C4 w0] ->
    (forall (m' : word -> option byte),
       rw_cells psegsS m' (SP + 112) [C4 (wz 0)] -> munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' ->
       mem_inv psegsS m' ->
       evt psegsS Q (MS (mkR (wz S45_RET_GZERR) (wz SP) x3 x4 x5 x6 x7 x8 (wz r) x18 (wz (SP + 112)) x12 x13 x14 x15 x16 x17
                             x18 x19 (wz ov) x21 x22 (wz (Z.lor ov r)) x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrPS.f_gzerror) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz ov) x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_RET_FWRITE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SP0 SPB RR OR MI W0 K. unfold S45_RET_FWRITE, S45_RET_GZERR in *.
    pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    do 6 zstep. eapply K; eassumption.
  Qed.

  

  Lemma s_a45_d3 : forall (Q : machine_state -> Prop) (SP e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= e < 2^31 -> rw_cells psegsS m (SP + 112) [C4 (wz e)] ->
    evt psegsS Q (MS (mkR (wz S45_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 x9 x8 (wz S45_FMT) x21 x19 x20 x9 (wz e) x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz S45_RET_GZERR) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SP0 SPB ER CE K. unfold S45_RET_GZERR, S45_RET_NOTE, S45_FMT in *.
    do 9 zstep. rewrite (sx32_small e ER). exact K.
  Qed.

   
  Lemma s_a45_d4a : forall (Q : machine_state -> Prop) (r v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= r < 2^64 -> 0 < v < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (Z.b2z (r <? 1))) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 (wz v) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_EXIT) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz r) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz v) x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz S45_RET_NOTE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR VR K. unfold S45_RET_NOTE, S45_EXIT in *.
    zstep. first [br_t G; try clear G | if_true]. do 2 zstep. exact K.
  Qed.

  

  Lemma s_a45_d4b : forall (Q : machine_state -> Prop) (nit s6 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= nit < 2^64 -> (s6 = 0 \/ s6 = 1) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (Z.land s6 (Z.b2z (0 <? nit)))) (wz (Z.b2z (0 <? nit))) x11 x12 x13
                          x14 x15 x16 x17 x18 (wz nit) x20 x21 (wz s6) (wz 0) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_EXIT) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz nit) x20 x21 (wz s6) (wz 0) x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_RET_NOTE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros NR S6 K. unfold S45_RET_NOTE, S45_EXIT in *.
    zstep. first [br_f G; try clear G | if_false]. do 3 zstep. exact K.
  Qed.
End Arm45Segs.
