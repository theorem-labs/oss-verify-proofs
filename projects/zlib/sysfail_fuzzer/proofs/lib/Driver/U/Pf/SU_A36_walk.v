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

Definition S36_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x4d4)).
Definition S36_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0x4dc)).     
Definition S36_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x508)).    
Definition S36_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0x2660)).    
Definition S36_RET_U8C : Z := (addr! (AddrUS.f_dsl_step + 0x2680)).    
Definition S36_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0x2688)).       
Definition S36_RET_BM : Z := (addr! (AddrUS.f_dsl_step + 0x2698)).     
Definition S36_RET_GZD : Z := (addr! (AddrUS.f_dsl_step + 0x26a4)).    
Definition S36_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x26c8)).   
Definition S36_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).   
Definition S36_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S36_FMT : Z := AddrUS.a_dsl_step_67.    

 
Definition fd_src1 (b : Z) : Z := if b mod 16 <? 3 then b mod 16 + 67 else b mod 16.
Definition fd_src3 (b : Z) : Z := b mod 64 + 3.

 
Lemma z256_check36 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Ltac byte_eq b H :=
  lazymatch goal with |- ?l = ?r =>
    let F := eval pattern b in l in
    let G := eval pattern b in r in
    lazymatch F with ?f b => lazymatch G with ?g b =>
      exact (z256_check36 f g ltac:(vm_compute; reflexivity) b H)
    end end
  end.

 
Lemma ss36_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S36_ENTRY, S36_RET_U8A in *.
  do 2 zstep. exact K.
Qed.



Lemma ss36_s1 : forall (Q : machine_state -> Prop) (SP b : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  (b mod 4 = 0 -> forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 4)) x8
                       (Z_to_bv 64 6) (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m' (seg_rom psegsUS))) ->
  (b mod 4 = 1 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 4)) x8
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS))) ->
  (b mod 4 = 2 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 4)) (Z_to_bv 64 2)
                       x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (-1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsUS))) ->
  (b mod 4 = 3 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 4)) x8
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B MI CW K0 K1 K2 K3.
  unfold S36_RET_U8A, S36_RET_HGET, S36_RET_U8B, S36_RET_U8C, S36_JOIN in *.
  zstep.
  replace (Z.land b 3) with (b mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
  assert (S4 : b mod 4 = 0 \/ b mod 4 = 1 \/ b mod 4 = 2 \/ b mod 4 = 3) by (pose proof (Z.mod_pos_bound b 4); lia).
  destruct S4 as [E|[E|[E|E]]]; rewrite E in *.
  - zstep. zstep. br_t Bg. zstep. br_t Bz.
    pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 5 zstep.
    match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K0 eq_refl m0 CW MU WM MI) end.
  - zstep. zstep. br_t Bg. zstep. br_f Bz. do 3 zstep. exact (K1 eq_refl).
  - zstep. zstep. br_f Bg. do 3 zstep. br_f Bn. do 2 zstep. exact (K2 eq_refl).
  - zstep. zstep. br_f Bg. do 3 zstep. br_t Bn. do 2 zstep. exact (K3 eq_refl).
Qed.



Lemma ss36_h : forall (Q : machine_state -> Prop) (SP r fd : Z) (hi : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 -> -2^31 <= fd < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 fd); C4 hi] ->
  (r = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_EXIT) fc None m (seg_rom psegsUS))) ->
  (r <> 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 fd) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR FR MI CF KS KF. unfold S36_RET_HGET, S36_EXIT, S36_JOIN in *.
  zstep.
  destruct (Z.eq_dec r 0) as [RZ|RNZ].
  - subst r. br_t Br. do 2 zstep. exact (KS eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia).
    zstep. rewrite (sx32_small fd FR). zstep. exact (KF RNZ).
Qed.



Lemma ss36_u1 : forall (Q : machine_state -> Prop) (SP b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 ->
  (forall y10 y11 y18 : word, y18 = Z_to_bv 64 (fd_src1 b) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 x12 x13 x14 x15 x16 x17
                       y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B K. unfold S36_RET_U8B, S36_JOIN in *.
  do 6 zstep.
  eapply K. f_equal. unfold fd_src1. byte_eq b B.
Qed.

 
Lemma ss36_u3 : forall (Q : machine_state -> Prop) (SP b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 ->
  (forall y18 : word, y18 = Z_to_bv 64 (fd_src3 b) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_U8C) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B K. unfold S36_RET_U8C, S36_JOIN in *.
  do 2 zstep.
  eapply K. f_equal. unfold fd_src3. byte_eq b B.
Qed.

 
Lemma ss36_j : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_BM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128))
                    (Z_to_bv 64 (SP + 80)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_build_mode) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S36_JOIN, S36_RET_BM in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss36_bm : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_GZD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (SP + 128))
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzdopen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_BM) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S36_RET_BM, S36_RET_GZD in *.
  do 3 zstep. exact K.
Qed.



Lemma ss36_gd : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S36_FMT) x9 x18
                    (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 (Z.b2z (0 <? p))) x16 x17
                    x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_GZD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P K. unfold S36_RET_GZD, S36_RET_NOTE, S36_FMT in *.
  do 9 zstep. exact K.
Qed.



Lemma ss36_n : forall (Q : machine_state -> Prop) (SP p rw : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 -> 0 <= rw < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 rw)] ->
  (p = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S36_EXIT) fc None m (seg_rom psegsUS))) ->
  (p <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S36_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 p)
                       (Z_to_bv 64 (rw + Z.b2z (rw <? 1))) x14 x15 x16 x17
                       x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_hput) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P RW MI CR KL KH. unfold S36_RET_NOTE, S36_EXIT, S36_RET_HPUT in *.
  zstep.
  destruct (Z.eq_dec p 0) as [PZ|PNZ].
  - subst p. br_t Br. do 2 zstep. exact (KL eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia).
    zstep. rewrite (sx32_small rw ltac:(lia)).
    do 7 zstep. exact (KH PNZ).
Qed.

 
Lemma ss36_hp : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S36_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S36_RET_HPUT, S36_EXIT in *.
  do 2 zstep. exact K.
Qed.
