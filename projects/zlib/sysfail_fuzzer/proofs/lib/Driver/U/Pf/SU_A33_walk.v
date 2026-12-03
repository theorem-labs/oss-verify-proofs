(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SU33_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x7c0)).
Definition SU33_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0x7c8)).      
Definition SU33_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0x7d4)).      
Definition SU33_RET_OPEN : Z := (addr! (AddrUS.f_dsl_step + 0x844)).     
Definition SU33_RET_NOTE_N : Z := (addr! (AddrUS.f_dsl_step + 0x24d8)).  
Definition SU33_RET_NOTE_P : Z := (addr! (AddrUS.f_dsl_step + 0x870)).   
Definition SU33_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).    
Definition SU33_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition SU33_FMT : Z := AddrUS.a_dsl_step_17.    

 
Lemma z256_check33 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Ltac byte_mod33 b n H :=
  match goal with |- context [Z.land ?e 255] =>
    lazymatch e with context [b] => idtac end;
    lazymatch e with b => fail | _ => idtac end;
    let e' := constr:(Z.land e 255) in
    let P := eval pattern b in e' in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = x mod n) by (apply z256_check33; vm_compute; reflexivity);
      replace e' with (b mod n) by (symmetry; exact (E b H)); clear E
    end
  end.

 
Ltac flag_bits33 a b H :=
  match goal with |- context [Z.lor ?g a] =>
    lazymatch g with context [b] => idtac end;
    let P := eval pattern b in g in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = SysArmsS.fd_open_flags 0 (Z.land x 63))
        by (apply z256_check33; vm_compute; reflexivity);
      replace g with (SysArmsS.fd_open_flags 0 (Z.land b 63)) by (symmetry; exact (E b H)); clear E
    end
  end.

Lemma fd_open_flags_lor33 : forall acc fb, Z.lor (SysArmsS.fd_open_flags 0 fb) acc = SysArmsS.fd_open_flags acc fb.
Proof. intros acc fb. unfold SysArmsS.fd_open_flags. rewrite Z.lor_0_l. apply Z.lor_comm. Qed.

 
Lemma bv_swrap_small32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z R. apply bv_swrap_small.
  assert (H : bv_half_modulus 32 = 2^31) by (vm_compute; reflexivity). rewrite H. lia.
Qed.
Lemma signed_lit33 : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. rewrite Z_to_bv_signed. apply bv_swrap_small.
  assert (H : bv_half_modulus 64 = 2^63) by (vm_compute; reflexivity). rewrite H. lia.
Qed.

 
Lemma su33_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU33_ENTRY, SU33_RET_U8A in *.
  zstep. zstep. exact K.
Qed.

 
Lemma su33_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU33_RET_U8A, SU33_RET_U8B in *.
  do 3 zstep. exact K.
Qed.



Lemma su33_s2 : forall (Q : machine_state -> Prop) (TP b1 b2 : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  164 < TP < 2^64 -> (TP + -164) mod 4 = 0 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (TP + -164) [C4 w] ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     rw_cells psegsUS m' (TP + -164) [C4 (Z_to_bv 64 0)] -> munch [(TP + -164, TP + -164 + 4)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_OPEN) x2 x3 (Z_to_bv 64 TP) x5 x6 x7 x8 (Z_to_bv 64 (TP + -164))
                       (Z_to_bv 64 (SysArmsS.fd_open_flags (b1 mod 3) (Z.land b2 63))) y11 y12 y13 x14 x15 x16 x17
                       (Z_to_bv 64 b1) (Z_to_bv 64 (Z.land b2 63)) (Z_to_bv 64 (b1 mod 3))
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_tramp_sysm_open) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 (Z_to_bv 64 TP) x5 x6 x7 x8 x9 (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 b1) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros TPR TPA B1 B2 MI CW K. unfold SU33_RET_U8B, SU33_RET_OPEN in *.
  assert (L3 : Z.land (TP + -164) 3 = 0)
    by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; exact TPA).
  pose proof (munch_refl [(TP + -164, TP + -164 + 4)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  zstep. zstep.
  zstep.
  zstep. first [ br_t G; try clear G | br_f G; try clear G | Step.if_true | Step.if_false | fail ].
  zstep. zstep. zstep.
  rewrite L3. first [ br_t G; try clear G | br_f G; try clear G | Step.if_true | Step.if_false | fail ].
  do 9 zstep.
  do 9 zstep.
  zstep.
  zstep.
  byte_mod33 b1 3 B1.
  flag_bits33 (b1 mod 3) b2 B2.
  rewrite fd_open_flags_lor33.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 _ _ _ CW MU WM MI) end.
Qed.

 
Lemma su33_s3n : forall (Q : machine_state -> Prop) (TP r e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= r < 0 -> -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (TP + -164) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_NOTE_N) x2 x3 (Z_to_bv 64 TP) x5 x6 x7 x8 (Z_to_bv 64 (TP + -164))
                    x8 (Z_to_bv 64 SU33_FMT) x20 x19 (Z_to_bv 64 r) (Z_to_bv 64 e) x16 x17
                    (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 (Z_to_bv 64 TP) x5 x6 x7 x8 (Z_to_bv 64 (TP + -164)) (Z_to_bv 64 r) x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_OPEN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR ER MI CE K. unfold SU33_RET_OPEN, SU33_RET_NOTE_N, SU33_FMT in *.
  zstep. zstep.
  first [ br_f G; try clear G | br_t G; try clear G | fail ].
  zstep. zstep. first [ rewrite (sx32_small e ER) | idtac ].
  do 7 zstep.
  exact K.
Qed.

 
Lemma su33_s3p : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^31 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_NOTE_P) x2 x3 x4 x5 x6 x7 x8 x9
                    x8 (Z_to_bv 64 SU33_FMT) x20 x19 (Z_to_bv 64 r) (Z_to_bv 64 0) x16 x17
                    (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_OPEN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR K. unfold SU33_RET_OPEN, SU33_RET_NOTE_P, SU33_FMT in *.
  zstep. zstep.
  first [ br_t G; try clear G | br_f G; try clear G | fail ].
  do 8 zstep.
  exact K.
Qed.

 
Lemma su33_s4n : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_NOTE_N) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU33_RET_NOTE_N, SU33_EXIT in *.
  do 3 zstep. exact K.
Qed.



Lemma su33_s4p : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^31 - 1 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU33_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 6) (Z_to_bv 64 (r + 1))
                    (Z_to_bv 64 r) x14 x15 x16 x17 (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hput) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_NOTE_P) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR K. unfold SU33_RET_NOTE_P, SU33_RET_HPUT in *.
  zstep.
  rewrite (bv_swrap_small32 (r + 1)) by lia.
  zstep.
  assert (LT : bv_lts (Z_to_bv 64 (r + 1)) (Z_to_bv 64 r) = false).
  { first [ (unfold bv_lts; rewrite !signed_lit33 by lia; apply Z.ltb_ge; lia)
          | (unfold bv_lts; rewrite !signed_lit33 by lia; destruct (Z.ltb_spec (r + 1) r); [lia| reflexivity])
          | (unfold bv_lts; rewrite !signed_lit33 by lia; apply bool_decide_eq_false_2; lia) ]. }
  rewrite LT. cbn [negb].
  do 5 zstep.
  exact K.
Qed.

 
Lemma su33_s5 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU33_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU33_RET_HPUT, SU33_EXIT in *.
  do 2 zstep. exact K.
Qed.
