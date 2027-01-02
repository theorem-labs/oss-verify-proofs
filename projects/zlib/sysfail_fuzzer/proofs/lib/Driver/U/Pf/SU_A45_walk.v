(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_A45_walk to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_apopulate.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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

Definition S45_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1b18)).
Definition S45_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x1b28)).     
Definition S45_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x1b44)).    
Definition S45_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1b50)).       
Definition S45_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0x1b74)).     
Definition S45_RET_GZFW : Z := (addr! (AddrUS.f_dsl_step + 0x2878)).     
Definition S45_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x2890)).    
Definition S45_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x28b4)).     
Definition S45_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition S45_SCIO : Z := AddrUS.d_sc_io.           
Definition S45_FMT : Z := AddrUS.a_dsl_step_69.      
Definition S45_K17 : Z := AddrUS.a_dsl_step_45.      
Definition S45_K17V : Z := (2^64 + 16) / 17.         

 
Lemma k17_cell45 : forall m, mem_inv psegsUS m -> ro_cells psegsUS m S45_K17 [C8 (Z_to_bv 64 S45_K17V)].
Proof.
  intros m MI. unfold S45_K17, S45_K17V.
  split; [cbn; repeat split; try reflexivity; try exact I; try lia
         | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
           apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]].
Qed.

 
Lemma z256_check45 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Lemma ss45_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S45_ENTRY, S45_RET_HGET in *.
  do 4 zstep. exact K.
Qed.



Lemma ss45_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S45_SCIO)
                    (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S45_RET_HGET, S45_RET_STAGE, S45_SCIO in *.
  do 7 zstep. exact K.
Qed.

 
Lemma ss45_s2 : forall (Q : machine_state -> Prop) (SP : Z) (nw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    nw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 nw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S45_RET_STAGE, S45_RET_U8 in *.
  do 3 zstep. exact K.
Qed.



Lemma ss45_s3 : forall (Q : machine_state -> Prop) (SP b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 -> mem_inv psegsUS m -> ro_cells psegsUS m S45_K17 [C8 (Z_to_bv 64 S45_K17V)] ->
  (forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 y11 y12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 (b mod 17)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B MI CK K. unfold S45_RET_U8, S45_RET_FLAG, S45_K17, S45_K17V in *.
  do 7 zstep.
   
  match goal with |- context [Z_to_bv 64 (Z.land b 255 - ?r)] =>
    let e := constr:(Z.land b 255 - r) in
    let P := eval pattern b in e in
    lazymatch P with ?f b =>
      let E := fresh "E" in
      assert (E : forall x, 0 <= x < 256 -> f x = x mod 17) by (apply z256_check45; vm_compute; reflexivity);
      replace e with (b mod 17) by (symmetry; exact (E b B)); clear E
    end
  end.
  do 2 zstep.
  apply K.
Qed.

 
Lemma divu_lit45 : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (B : 0 <= x / y <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.



Lemma ss45_s4 : forall (Q : machine_state -> Prop) (SP pv n sz f : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= n <= 32768 -> 0 <= sz < 17 -> 0 <= f <= 1 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (if sz =? 0 then n else n / sz)) (Z_to_bv 64 pv) (Z_to_bv 64 sz) (Z_to_bv 64 f)
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S45_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_GZFW) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S45_SCIO)
                       (Z_to_bv 64 (if f =? 0 then sz else 4294967297))
                       (Z_to_bv 64 (if f =? 0 then (if sz =? 0 then n else n / sz) else 4294967296))
                       (Z_to_bv 64 pv) x14 x15 x16 x17
                       (Z_to_bv 64 (if sz =? 0 then n else n / sz)) (Z_to_bv 64 pv) (Z_to_bv 64 sz) (Z_to_bv 64 f)
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzfwrite) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV NB SB FB K0 KC. unfold S45_RET_FLAG, S45_EXIT, S45_RET_GZFW, S45_SCIO in *.
  zstep.
  zstep.
  destruct (Z.eq_dec sz 0) as [SZ|SZ].
  - subst sz. br_t Bz.
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    + subst pv. br_f Bp. zstep. exact (K0 eq_refl).
    + br_t_by Bp ltac:(Z.div_mod_to_equations; lia).
      zstep.
      destruct (Z.eq_dec f 0) as [FZ|FNZ].
      * subst f. br_t Bf. do 6 zstep. exact (KC PNZ).
      * assert (F1 : f = 1) by lia. subst f.
        br_f_by Bf ltac:(Z.div_mod_to_equations; lia). do 8 zstep. exact (KC PNZ).
  - br_f_by Bz ltac:(Z.div_mod_to_equations; lia).
    zstep.
    rewrite (divu_lit45 n sz) by lia.
    rewrite (proj2 (Z.eqb_neq sz 0) SZ) in K0.
    rewrite (proj2 (Z.eqb_neq sz 0) SZ) in KC.
    assert (DB : 0 <= n / sz <= n) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]).
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    + subst pv. br_f Bp. zstep. exact (K0 eq_refl).
    + br_t_by Bp ltac:(Z.div_mod_to_equations; lia).
      zstep.
      destruct (Z.eq_dec f 0) as [FZ|FNZ].
      * subst f. br_t Bf. do 6 zstep. exact (KC PNZ).
      * assert (F1 : f = 1) by lia. subst f.
        br_f_by Bf ltac:(Z.div_mod_to_equations; lia). do 8 zstep. exact (KC PNZ).
Qed.



Lemma ss45_s5 : forall (Q : machine_state -> Prop) (SP f rcz : Z) (pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= f <= 1 -> 0 <= rcz < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) pv
                       (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15 x16 x17 x18 pv x20 (Z_to_bv 64 f) (Z_to_bv 64 (Z.lor f rcz))
                       x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 (Z_to_bv 64 f) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_GZFW) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FB RB MI CW K. unfold S45_RET_GZFW, S45_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 6 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss45_s6 : forall (Q : machine_state -> Prop) (SP e : Z) (rc niw szw fw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S45_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 S45_FMT) szw niw
                    fw rc (Z_to_bv 64 e) x17 niw x19 szw fw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    niw x19 szw fw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S45_RET_GZERR, S45_RET_NOTE, S45_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 8 zstep. exact K.
Qed.

 
Lemma lor1_nz45 : forall x, Z.lor 1 x <> 0.
Proof.
  intros x E.
  assert (T : Z.testbit (Z.lor 1 x) 0 = Z.testbit 0 0) by (rewrite E; reflexivity).
  rewrite Z.lor_spec in T. cbn in T. discriminate T.
Qed.

 
Lemma land_snez45 : forall sz ni, 0 <= sz -> 0 <= ni ->
  Z.land (Z.b2z (0 <? sz)) (Z.b2z (0 <? ni)) = if negb (sz =? 0) && negb (ni =? 0) then 1 else 0.
Proof.
  intros sz ni S N.
  destruct (Z.eqb_spec sz 0) as [E1|SZ]; destruct (Z.eqb_spec ni 0) as [E2|NZ]; cbn [negb andb];
    [ subst sz ni; reflexivity
    | subst sz; reflexivity
    | subst ni; rewrite (proj2 (Z.ltb_lt 0 sz)) by lia; reflexivity
    | rewrite (proj2 (Z.ltb_lt 0 sz)), (proj2 (Z.ltb_lt 0 ni)) by lia; reflexivity ].
Qed.

 
Lemma seqz_rc45 : forall rcz, 0 <= rcz -> Z.b2z (rcz <? 1) = if (rcz =? 0) && true then 1 else 0.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  rewrite (proj2 (Z.ltb_ge rcz 1)) by lia. reflexivity.
Qed.



Lemma ss45_s7 : forall (Q : machine_state -> Prop) (SP f rcz sz ni : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= f <= 1 -> 0 <= rcz < 2^64 -> 0 <= sz < 17 -> 0 <= ni <= 32768 ->
  (forall y10 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8
                       (Z_to_bv 64 (if (rcz =? 0) && ((f =? 1) || (negb (sz =? 0) && negb (ni =? 0))) then 1 else 0))
                       y10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 ni) x19 (Z_to_bv 64 sz) x21 (Z_to_bv 64 (Z.lor f rcz))
                       x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S45_EXIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 ni) x19 (Z_to_bv 64 sz) x21 (Z_to_bv 64 (Z.lor f rcz)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S45_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FB RB SB NB K. unfold S45_RET_NOTE, S45_EXIT in *.
  zstep.
  destruct (Z.eq_dec f 0) as [FZ|FNZ].
  - subst f. rewrite Z.lor_0_l.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    + subst rcz. br_f Bs. do 4 zstep.
      rewrite (land_snez45 sz ni) by lia.
      apply K.
    + br_t_by Bs ltac:(Z.div_mod_to_equations; lia). do 2 zstep.
      rewrite (proj2 (Z.ltb_ge rcz 1)) by lia.
      rewrite (proj2 (Z.eqb_neq rcz 0) RNZ) in K.
      apply K.
  - assert (F1 : f = 1) by lia. subst f.
    br_t_by Bs ltac:(exact (lor1_nz45 rcz Bs)).
    do 2 zstep.
    first [ rewrite (seqz_rc45 rcz) by lia | (match goal with |- ?G => idtac "SS45_S7_1" G end; fail) ].
    apply K.
Qed.
