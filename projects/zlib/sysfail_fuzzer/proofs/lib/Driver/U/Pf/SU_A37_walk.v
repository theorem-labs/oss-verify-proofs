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

Definition S37_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x284)).
Definition S37_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x294)).    
Definition S37_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x2a0)).      
Definition S37_LOAD : Z := (addr! (AddrUS.f_dsl_step + 0x2f8)).        
Definition S37_RET_GZB : Z := (addr! (AddrUS.f_dsl_step + 0x308)).     
Definition S37_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x324)).   
Definition S37_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1d90)).   
Definition S37_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S37_TAB : Z := AddrUS.d_dsl_step__sizes.    
Definition S37_FMT : Z := AddrUS.a_dsl_step_9.         

 
Lemma z256_check37 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Ltac byte_mod37 b n H :=
  match goal with |- context [Z.land ?e 255] =>
    lazymatch e with context [b] => idtac end;
    lazymatch e with b => fail | _ => idtac end;
    let e' := constr:(Z.land e 255) in
    let P := eval pattern b in e' in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = x mod n) by (apply z256_check37; vm_compute; reflexivity);
      replace e' with (b mod n) by (symmetry; exact (E b H)); clear E
    end
  end.

 
Lemma ss37_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S37_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S37_ENTRY, S37_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss37_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S37_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S37_RET_HGET, S37_RET_U8 in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss37_s2 : forall (Q : machine_state -> Prop) (SP pv b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S37_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> forall y10 y11 y12 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 (Z_to_bv 64 (S37_TAB + 4 * (b mod 21))) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S37_LOAD) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV B K0 KC. unfold S37_RET_U8, S37_EXIT, S37_LOAD, S37_TAB in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
     
    do 9 zstep.
    do 3 zstep.
    do 3 zstep.
    do 2 zstep.
    zstep.
    byte_mod37 b 21 B.
    rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
    pose proof (Z.mod_pos_bound b 21 ltac:(lia)) as SB.
    zstep. br_t_by Bw ltac:(Z.div_mod_to_equations; lia).
    replace (b mod 21 * 4 + AddrUS.d_dsl_step__sizes) with (AddrUS.d_dsl_step__sizes + 4 * (b mod 21)) by lia.
    exact (KC PNZ _ _ _).
Qed.

 
Lemma ss37_ld : forall (Q : machine_state -> Prop) (SP pv sel v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sel < 21 -> mem_inv psegsUS m ->
  ro_cells psegsUS m (S37_TAB + 4 * sel) [C4 (Z_to_bv 64 v)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S37_RET_GZB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (sx32 (Z_to_bv 64 v)) (Z_to_bv 64 pv)
                    (sx32 (Z_to_bv 64 v)) x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 (Z_to_bv 64 (S37_TAB + 4 * sel)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzbuffer) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 (Z_to_bv 64 (S37_TAB + 4 * sel)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_LOAD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SR MI RO K. unfold S37_LOAD, S37_RET_GZB, S37_TAB in *.
   
  remember (AddrUS.d_dsl_step__sizes + 4 * sel) as TA eqn:ETA.
  do 4 zstep. exact K.
Qed.



Lemma ss37_s3 : forall (Q : machine_state -> Prop) (SP sel : Z) (rc pv w x9 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sel < 21 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S37_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 pv rc (Z_to_bv 64 (S37_TAB + 4 * sel)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    pv x19 (Z_to_bv 64 (S37_TAB + 4 * sel)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_RET_GZB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SR MI CW K. unfold S37_RET_GZB, S37_RET_GZERR, S37_TAB in *.
  zstep. br_t_by Bn ltac:(Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss37_s4 : forall (Q : machine_state -> Prop) (SP e : Z) (szw rc pv x20 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S37_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 szw x8 (Z_to_bv 64 S37_FMT) szw rc
                    (Z_to_bv 64 e) x15 x16 x17 pv rc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 szw x10 x11 x12 x13 x14 x15 x16 x17
                    pv rc x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S37_RET_GZERR, S37_RET_NOTE, S37_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 8 zstep. exact K.
Qed.

 
Lemma snez_rc37 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  assert (P : 0 < rcz mod 18446744073709551616).
  { pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
Qed.

 
Lemma ss37_s5 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15
                    x16 x17 x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S37_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S37_RET_NOTE, S37_EXIT in *.
  zstep. zstep.
  rewrite (snez_rc37 rcz RC).
  exact K.
Qed.
