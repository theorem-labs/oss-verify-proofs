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

Definition S58_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x98c)).
Definition S58_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x9a0)).    
Definition S58_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x9ac)).      
Definition S58_RET_GZC : Z := (addr! (AddrUS.f_dsl_step + 0x2780)).    
Definition S58_FORGET : Z := (addr! (AddrUS.f_dsl_step + 0x2784)).     
Definition S58_RET_GZR1 : Z := (addr! (AddrUS.f_dsl_step + 0x9f4)).    
Definition S58_RET_GZR3 : Z := (addr! (AddrUS.f_dsl_step + 0x29b4)).   
Definition S58_RET_GZW : Z := (addr! (AddrUS.f_dsl_step + 0x2d58)).    
Definition S58_RET_SF : Z := (addr! (AddrUS.f_dsl_step + 0x2794)).     
Definition S58_TAIL : Z := (addr! (AddrUS.f_dsl_step + 0x2d68)).       
Definition S58_RET_NFDS : Z := (addr! (AddrUS.f_dsl_step + 0x2d6c)).   
Definition S58_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2d8c)).   
Definition S58_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S58_FMT : Z := AddrUS.a_dsl_step_79.    

 
Lemma z256_check58 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.



Ltac byte_mod3_58 b H :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with _ - _ => idtac end;
    lazymatch e with context [6148914691236517206] => idtac end;
    let P := eval pattern b in e in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = x mod 3) by (apply z256_check58; vm_compute; reflexivity);
      replace e with (b mod 3) by (symmetry; exact (E b H)); clear E
    end
  end.

 
Lemma snez_rc58 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ss58_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8
                       (Z_to_bv 64 5) (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S58_ENTRY, S58_RET_HGET in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma ss58_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S58_RET_HGET, S58_RET_U8 in *.
  do 3 zstep. exact K.
Qed.



Lemma ss58_s2 : forall (Q : machine_state -> Prop) (SP pv b hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 -> 0 <= hn < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hn)] ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S58_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 3 = 0 -> forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_GZC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 pv)
                       y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzclose) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 3 = 1 -> hn = 1 -> forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_GZR1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) (Z_to_bv 64 pv)
                       y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29
                       x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzclose_r) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 3 = 1 -> hn <> 1 -> forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_GZR3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) (Z_to_bv 64 pv)
                       y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29
                       x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzclose_r) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 3 = 2 -> forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_GZW) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv)
                       y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29
                       x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzclose_w) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV B HN MI CH KN K0 K1 K3 K2.
  unfold S58_RET_U8, S58_EXIT, S58_RET_GZC, S58_RET_GZR1, S58_RET_GZR3, S58_RET_GZW in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t Br. do 2 zstep. exact (KN eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia).
    do 4 zstep.
    zstep. zstep. zstep.
    byte_mod3_58 b B.
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as VR.
    zstep. destruct (Z.eq_dec (b mod 3) 0) as [V0|NV0].
    + rewrite V0. br_f Bv. do 3 zstep. exact (K0 PNZ V0 _ _).
    + br_t_by Bv ltac:(Z.div_mod_to_equations; lia).
      zstep. zstep. zstep.
      destruct (Z.eq_dec (b mod 3) 1) as [V1|NV1].
      * rewrite V1. br_t Bo.
        zstep. destruct (Z.eq_dec hn 1) as [H1|NH1].
        -- subst hn. br_t Bh. do 2 zstep. exact (K1 PNZ V1 eq_refl _ _).
        -- br_f_by Bh ltac:(Z.div_mod_to_equations; lia).
           zstep. zstep. br_f Bs. do 2 zstep. exact (K3 PNZ V1 NH1 _ _).
      * assert (V2 : b mod 3 = 2) by lia. rewrite V2. br_f Bo.
        zstep. zstep. br_t Bs. do 2 zstep. exact (K2 PNZ V2 _ _).
Qed.

 
Lemma ss58_j9f4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_GZC) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_GZR1) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_RET_GZR1, S58_RET_GZC in *. zstep. exact K. Qed.

 
Lemma ss58_r0 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17 x18 r x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_FORGET) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_GZC) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_RET_GZC, S58_FORGET in *. zstep. exact K. Qed.

 
Lemma ss58_fg : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_SF) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) x18 x13 x14 x15 x16 x17 x18 x19
                    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_slot_forget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_FORGET) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_FORGET, S58_RET_SF in *. do 4 zstep. exact K. Qed.

 
Lemma ss58_fr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 1) x19 x20 x21 x22 x23 x24
                    x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_TAIL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_SF) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_RET_SF, S58_TAIL in *. do 2 zstep. exact K. Qed.

 
Lemma ss58_r3 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) r x20 x21 x22 x23 x24 x25
                    x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_TAIL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_GZR3) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_RET_GZR3, S58_TAIL in *. do 3 zstep. exact K. Qed.



Lemma ss58_rw : forall (Q : machine_state -> Prop) (r : word) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 ->
  (hn = 2 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17 x18 r (Z_to_bv 64 hn) x21
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S58_FORGET) fc None m (seg_rom psegsUS))) ->
  (hn <> 2 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) r
                       (Z_to_bv 64 hn) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S58_TAIL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 hn) x21 x22 x23 x24
                    x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_GZW) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros HR K1 K2. unfold S58_RET_GZW, S58_FORGET, S58_TAIL in *.
  do 3 zstep.
  destruct (Z.eq_dec hn 2) as [->|NE].
  - br_t Br. exact (K1 eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia). zstep. exact (K2 NE).
Qed.

 
Lemma ss58_t : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_nfds) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_TAIL) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_TAIL, S58_RET_NFDS in *. zstep. exact K. Qed.



Lemma ss58_nf : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S58_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S58_FMT) x9 x19 x18 x10 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                    x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_NFDS) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S58_RET_NFDS, S58_RET_NOTE, S58_FMT in *. do 8 zstep. exact K. Qed.

 
Lemma ss58_x : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24
                    x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S58_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S58_RET_NOTE, S58_EXIT in *.
  zstep. rewrite (snez_rc58 rcz RC). exact K.
Qed.
