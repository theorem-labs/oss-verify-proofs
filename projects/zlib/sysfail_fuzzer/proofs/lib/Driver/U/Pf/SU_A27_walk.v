(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_A27_walk to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition SU27_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x514)).       
Definition SU27_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0x51c)).    
Definition SU27_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0x530)).     
Definition SU27_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x548)).    
Definition SU27_RET_U16A : Z := (addr! (AddrUS.f_dsl_step + 0x56c)).    
Definition SU27_RET_U16B : Z := (addr! (AddrUS.f_dsl_step + 0x584)).    
Definition SU27_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0x5bc)).     
Definition SU27_CAP : Z := (addr! (AddrUS.f_dsl_step + 0x26e8)).        
Definition SU27_RET_ZAL : Z := (addr! (AddrUS.f_dsl_step + 0x26f8)).    
Definition SU27_RET_CPY : Z := (addr! (AddrUS.f_dsl_step + 0x2748)).    
Definition SU27_FLIP : Z := (addr! (AddrUS.f_dsl_step + 0x275c)).       
Definition SU27_FILL : Z := (addr! (AddrUS.f_dsl_step + 0x3058)).       
Definition SU27_KIND : Z := (addr! (AddrUS.f_dsl_step + 0x307c)).       
Definition SU27_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x30c4)).   
Definition SU27_RET_REP : Z := (addr! (AddrUS.f_dsl_step + 0x30e0)).    
Definition SU27_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).   
Definition SU27_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition SU27_ZBUF : Z := AddrUS.a_dsl_step_93.    
Definition SU27_RAW : Z := AddrUS.a_dsl_step_94.     
Definition SU27_FMT : Z := AddrUS.a_dsl_step_95.     
Definition SU27_OUT : Z := AddrUS.a_dsl_step_23.     

 
Definition su27_newn (mode off sn : Z) : Z := if mode =? 1 then (if off =? 0 then 1 else off) else sn.
Definition su27_lenc (l16m off sn : Z) : Z := if l16m <? sn - off then l16m + 1 else sn - off.
Definition su27_m5 (mode len : Z) : Z := if mode =? 2 then len else 0.
Definition su27_kstr (fl : Z) : Z := if fl =? 0 then SU27_RAW else SU27_ZBUF.

 
Lemma su27_evt_eq : forall (Q : machine_state -> Prop) (s s' : machine_state), evt psegsUS Q s -> s = s' -> evt psegsUS Q s'.
Proof. intros Q s s' H E. subst s'. exact H. Qed.

 
Lemma su27_byte_eq : forall f g : Z -> Z, zforallb 256 0 (fun x => f x =? g x) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof. intros f g H b Hb. apply Z.eqb_eq. exact (byte_cases (fun x => f x =? g x) H b Hb). Qed.

Lemma su27_remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma su27_le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma su27_land_ones_l : forall x, 0 <= x < 2^64 -> Z.land 18446744073709551615 x = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma su27_land_ones_r : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. rewrite Z.land_comm. apply su27_land_ones_l. exact Hx. Qed.

 
Ltac su27_zfix :=
  unfold su27_newn, su27_lenc, su27_m5, su27_kstr, SU27_RAW, SU27_ZBUF in *;
  repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end;
  cbv beta iota delta [Z.b2z];
  repeat match goal with |- context [Z.land ?k ?x] =>
    let k' := eval vm_compute in k in tryif constr_eq k k' then fail else change k with k' end;
  repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
  rewrite ?su27_land_ones_l, ?su27_land_ones_r, ?Z.land_0_l, ?Z.land_0_r by lia;
  lia.

 
Ltac su27_meq :=
  first [ reflexivity
        | f_equal; try reflexivity;
          try (cbv beta delta [mkR]);
          repeat (match goal with |- TNode _ _ _ = TNode _ _ _ => f_equal | |- Some _ = Some _ => f_equal end);
          try reflexivity;
          try (lazymatch goal with |- Z_to_bv 64 _ = Z_to_bv 64 _ => f_equal; su27_zfix end) ].

Ltac su27_close K := eapply su27_evt_eq; [exact K| su27_meq].
Ltac su27_closem K :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m0 _) => eapply su27_evt_eq; [eapply (K m0); eassumption| su27_meq] end.

 
Ltac su27_bytefix b Hb g :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with context [b] => idtac end;
    lazymatch e with b => fail | _ => idtac end;
    let P := eval pattern b in e in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : f b = g b) by (apply (su27_byte_eq f g); [vm_compute; reflexivity| exact Hb]);
      cbv beta in E; rewrite E; clear E
    end
  end.

 
Lemma su27_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU27_ENTRY, SU27_RET_FLAG in *.
  do 2 zstep. su27_close K.
Qed.

 
Lemma su27_s1 : forall (Q : machine_state -> Prop) (SP fl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  fl = 0 \/ fl = 1 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (fl + 1)) (Z_to_bv 64 fl) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FL K. unfold SU27_RET_FLAG, SU27_RET_U8A in *.
  destruct FL as [-> | ->]; do 5 zstep; su27_close K.
Qed.

 
Lemma su27_s2 : forall (Q : machine_state -> Prop) (SP : Z) (mbw w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x18 (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17 x18 x19 mbw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 mbw x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold SU27_RET_U8A, SU27_RET_HGET in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 6 zstep.
  su27_closem K.
Qed.



Lemma su27_s3 : forall (Q : machine_state -> Prop) (SP pv sn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sn < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 sn)] ->
  (pv = 0 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sn = 0 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 sn) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 pv) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sn <> 0 -> evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_U16A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 pv) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_u16) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV SN MI CS K0 K1 K. unfold SU27_RET_HGET, SU27_RET_U16A, SU27_EXIT in *.
  do 2 zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. zstep. su27_close (K0 eq_refl).
  - br_t_by B0 ltac:(Z.div_mod_to_equations; lia).
    do 3 zstep.
    destruct (Z.eq_dec sn 0) as [SZ|SNZ].
    + subst sn. br_f B1. zstep. su27_close (K1 PNZ eq_refl).
    + br_t_by B1 ltac:(Z.div_mod_to_equations; lia).
      do 2 zstep. su27_close (K PNZ SNZ).
Qed.



Lemma su27_s4 : forall (Q : machine_state -> Prop) (SP sn o16 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < sn < 2^64 -> 0 <= o16 < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 sn)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_U16B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 o16) x22 x23 x24 (Z_to_bv 64 sn) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_u16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 o16) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_U16A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SN O16 MI CS K. unfold SU27_RET_U16A, SU27_RET_U16B in *.
  do 2 zstep. br_t_by B0 ltac:(Z.div_mod_to_equations; lia).
  do 3 zstep. su27_close K.
Qed.



Lemma su27_s5 : forall (Q : machine_state -> Prop) (SP sn mb o16 l16 : Z) (w72 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  0 < sn < 2^64 -> 0 <= mb < 256 -> 0 <= o16 < 2^64 -> 0 <= l16 < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 sn)] -> rw_cells psegsUS m (SP + 72) [C8 w72] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 72) [C8 (Z_to_bv 64 l16)] -> munch [(SP + 72, SP + 80)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 mb) (Z_to_bv 64 (o16 mod sn)) (Z_to_bv 64 (mb mod 3)) (Z_to_bv 64 sn) x24 (Z_to_bv 64 sn) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 l16) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 mb) (Z_to_bv 64 o16) x22 x23 x24 (Z_to_bv 64 sn) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_U16B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SN MB O16 L16 MI CS C72 K. unfold SU27_RET_U16B, SU27_RET_U8B in *.
  pose proof (munch_refl [(SP + 72, SP + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 3 zstep. br_t_by B0 ltac:(Z.div_mod_to_equations; lia).
  do 4 zstep.
  do 3 zstep.
  su27_bytefix mb MB (fun x : Z => x mod 3).
  zstep. rewrite (su27_remu_lit o16 sn) by lia.
  do 2 zstep.
  su27_closem K.
Qed.



Lemma su27_s6 : forall (Q : machine_state -> Prop) (SP sn xb mode off : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < sn < 2^64 -> 0 <= xb < 256 -> 0 <= mode < 3 -> 0 <= off < sn ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 sn)] ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (su27_newn mode off sn)) (Z_to_bv 64 off) (Z_to_bv 64 mode) x23 x24 (Z_to_bv 64 (2^16)) (Z_to_bv 64 xb) (Z_to_bv 64 sn) x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_CAP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 xb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 off) (Z_to_bv 64 mode) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SN XB MD OFF MI CS K. unfold SU27_RET_U8B, SU27_CAP in *.
  do 5 zstep.
  destruct (Z.eq_dec mode 1) as [M1|M1].
  - subst mode. br_f B0. do 3 zstep. su27_close K.
  - br_t_by B0 ltac:(Z.div_mod_to_equations; lia). do 2 zstep. su27_close K.
Qed.

 
Lemma su27_s6t : forall (Q : machine_state -> Prop) (SP nn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  0 <= nn < 2^64 ->
  (2^16 < nn -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 x23 x24 (Z_to_bv 64 (2^16)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_EXIT) fc None m (seg_rom psegsUS))) ->
  (nn <= 2^16 -> evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_ZAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 nn) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 x23 x24 (Z_to_bv 64 (2^16)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_zalloc) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 x23 x24 (Z_to_bv 64 (2^16)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_CAP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros NN KS KZ. unfold SU27_CAP, SU27_EXIT, SU27_RET_ZAL in *.
  zstep.
  destruct (Z_lt_le_dec (2^16) nn) as [CAP|CAP].
  - br_t B0. su27_close (KS CAP).
  - br_f B0. do 3 zstep. su27_close (KZ CAP).
Qed.



Lemma su27_s7 : forall (Q : machine_state -> Prop) (SP C nn sn pv xb l16 : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x27 x28 x29 x30 x31 : word),
  0 <= C < 2^64 -> 1 <= nn < 2^64 -> 0 < sn < 2^64 -> 0 <= xb < 256 -> 0 <= l16 < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 72) [C8 (Z_to_bv 64 l16)] ->
  (C = 0 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 C) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 (Z_to_bv 64 sn) (Z_to_bv 64 pv) (Z_to_bv 64 (2^16)) (Z_to_bv 64 xb) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_EXIT) fc None m (seg_rom psegsUS))) ->
  (C <> 0 -> evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_CPY) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (xb mod 255)) (Z_to_bv 64 C) (Z_to_bv 64 pv) (Z_to_bv 64 nn) (Z_to_bv 64 C) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 (Z_to_bv 64 (l16 mod sn)) (Z_to_bv 64 pv) (Z_to_bv 64 C) (Z_to_bv 64 xb) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_memcpy) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 C) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 nn) x21 x22 (Z_to_bv 64 sn) (Z_to_bv 64 pv) (Z_to_bv 64 (2^16)) (Z_to_bv 64 xb) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_ZAL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CR NN SN XB L16 MI C72 K0 K. unfold SU27_RET_ZAL, SU27_EXIT, SU27_RET_CPY in *.
  zstep.
  destruct (Z.eq_dec C 0) as [CZ|CNZ].
  - subst C. br_t B0. su27_close (K0 eq_refl).
  - br_f_by B0 ltac:(Z.div_mod_to_equations; lia).
    do 5 zstep.
    do 5 zstep.
    do 2 zstep. rewrite (su27_remu_lit l16 sn) by lia.
    zstep.
    su27_bytefix xb XB (fun x : Z => x mod 255).
    do 2 zstep. br_f_by B1 ltac:(Z.div_mod_to_equations; lia).
    do 4 zstep.
    su27_close (K CNZ).
Qed.



Lemma su27_s8 : forall (Q : machine_state -> Prop) (SP mk0 mode l16m : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= mk0 < 255 -> 0 <= mode < 3 -> 0 <= l16m < 2^63 ->
  (mode = 2 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mk0 + 1)) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 mode) (Z_to_bv 64 l16m) (Z_to_bv 64 (l16m + 1)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_FILL) fc None m (seg_rom psegsUS))) ->
  (mode = 1 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mk0 + 1)) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 mode) (Z_to_bv 64 l16m) (Z_to_bv 64 (l16m + 1)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_KIND) fc None m (seg_rom psegsUS))) ->
  (mode = 0 -> evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (mk0 + 1)) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 mode) (Z_to_bv 64 l16m) (Z_to_bv 64 (l16m + 1)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_FLIP) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mk0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 mode) (Z_to_bv 64 l16m) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_CPY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MK MD LM K2 K1 K0. unfold SU27_RET_CPY, SU27_FILL, SU27_KIND, SU27_FLIP in *.
  do 4 zstep.
  destruct (Z.eq_dec mode 2) as [M2|M2].
  - subst mode. br_t B0. su27_close (K2 eq_refl).
  - br_f_by B0 ltac:(Z.div_mod_to_equations; lia). zstep.
    destruct (Z.eq_dec mode 1) as [M1|M1].
    + subst mode. br_t B1. su27_close (K1 eq_refl).
    + assert (M0 : mode = 0) by lia. subst mode. br_f B1. su27_close (K0 eq_refl).
Qed.



Lemma su27_s8f : forall (Q : machine_state -> Prop) (SP C off sn l16m : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x26 x28 x29 x30 x31 : word),
  0 < C -> C + sn < 2^64 -> 0 <= off < sn -> 0 <= l16m < sn ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_KIND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (C + off)) (Z_to_bv 64 (su27_lenc l16m off sn)) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 off) x22 (Z_to_bv 64 l16m) (Z_to_bv 64 (su27_lenc l16m off sn)) (Z_to_bv 64 C) x26 (Z_to_bv 64 sn) x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_fill) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 off) x22 (Z_to_bv 64 l16m) (Z_to_bv 64 (l16m + 1)) (Z_to_bv 64 C) x26 (Z_to_bv 64 sn) x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_FILL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CP CS OFF LM K. unfold SU27_FILL, SU27_KIND in *.
  zstep. rewrite (lxor_ones64 C) by lia. zstep. br_f B0.
  do 2 zstep.
  destruct (Z_lt_le_dec l16m (sn - off)) as [LT|GE].
  - br_t B1. do 4 zstep. su27_close K.
  - br_f B1. do 5 zstep. su27_close K.
Qed.



Lemma su27_s8x : forall (Q : machine_state -> Prop) (SP C off nn mask : Z) (bs : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  0 < C -> C + nn < 2^64 -> 0 <= off < nn -> 1 <= mask <= 255 -> mem_inv psegsUS m ->
  rw_cells psegsUS m C [CB (Z.to_nat nn) bs] -> length bs = Z.to_nat nn ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' C [CB (Z.to_nat nn)
       (upd bs (Z.to_nat off) (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) bs (Z_to_bv 8 0))) mask)))] ->
     munch [(C, C + nn)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     forall y10 y11 : word, evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mask) y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 off) x22 x23 x24 (Z_to_bv 64 C) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_KIND) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mask) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 off) x22 x23 x24 (Z_to_bv 64 C) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_FLIP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CP CN OFF MK MI CPY SL K. unfold SU27_FLIP, SU27_KIND in *.
  pose proof (munch_refl [(C, C + nn)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. rewrite (lxor_ones64 C) by lia. zstep. br_f B0. zstep.
  pose proof (u8arr_of_rw_cells _ _ _ _ _ CPY) as DA.
  destruct (nth_error_in bs off ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
  pose proof (u8arr_read psegsUS _ C bs off bb (wa (C + off)) DA NB ltac:(lia) eq_refl) as RD.
  zstep. cbn beta.
  zstep.
  pose proof (u8arr_store_ok psegsUS _ _ _ off (wa (C + off)) DA ltac:(lia) eq_refl) as SOK.
  pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.
  pose proof (lxor_byte (bv_unsigned bb) mask ltac:(lia) ltac:(lia)) as XR.
  zstep. rewrite su27_le1_lit by lia.
  pose proof (u8arr_write psegsUS _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mask)) DA ltac:(lia)) as DA2. clear DA CPY RD. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY. rewrite upd_length, SL in CPY. clear DA2.
  zstep.
  rewrite (nth_error_nth _ _ _ NB) in K.
  su27_closem K.
Qed.



Lemma su27_s9 : forall (Q : machine_state -> Prop) (SP fl mode sn off len8 mask : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  fl = 0 \/ fl = 1 -> 0 <= mode < 3 -> 0 <= len8 < 2^64 -> 0 <= sn < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 sn)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mask) x8 (Z_to_bv 64 SU27_FMT) (Z_to_bv 64 (su27_kstr fl)) (Z_to_bv 64 mode) (Z_to_bv 64 sn) (Z_to_bv 64 off) (Z_to_bv 64 (su27_m5 mode len8)) (Z_to_bv 64 mask) x18 (Z_to_bv 64 fl) x20 (Z_to_bv 64 off) (Z_to_bv 64 mode) x23 (Z_to_bv 64 len8) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mask) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 fl) x20 (Z_to_bv 64 off) (Z_to_bv 64 mode) x23 (Z_to_bv 64 len8) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_KIND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FL MD L8 SN MI CS K. unfold SU27_KIND, SU27_RET_NOTE in *.
  assert (MC : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  zstep.
  destruct FL as [-> | ->].
  - br_t B0. do 2 zstep.
    destruct MC as [-> | [-> | ->]]; do 12 zstep; su27_close K.
  - br_f B0. do 3 zstep.
    destruct MC as [-> | [-> | ->]]; do 12 zstep; su27_close K.
Qed.

 
Lemma su27_s10 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU27_OUT) (Z_to_bv 64 0) x25 x20 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU27_RET_NOTE, SU27_RET_REP in *.
  do 7 zstep. su27_close K.
Qed.

 
Lemma su27_s11 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU27_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x18 x25 x20 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_hput) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_REP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU27_RET_REP, SU27_RET_HPUT in *.
  do 6 zstep. su27_close K.
Qed.

 
Lemma su27_s12 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU27_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU27_RET_HPUT, SU27_EXIT in *.
  do 2 zstep. su27_close K.
Qed.
