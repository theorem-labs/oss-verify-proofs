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

Definition S44_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x6ac)).
Definition S44_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x6bc)).     
Definition S44_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x6d8)).    
Definition S44_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0x6e4)).     
Definition S44_RET_GZW : Z := (addr! (AddrUS.f_dsl_step + 0x714)).      
Definition S44_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x728)).    
Definition S44_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x748)).     
Definition S44_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S44_SCIO : Z := AddrUS.d_sc_io.           
Definition S44_FMT : Z := AddrUS.a_dsl_step_16.      

 
Lemma ss44_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S44_ENTRY, S44_RET_HGET in *.
  do 4 zstep. exact K.
Qed.



Lemma ss44_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S44_SCIO)
                    (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S44_RET_HGET, S44_RET_STAGE, S44_SCIO in *.
  do 7 zstep. exact K.
Qed.

 
Lemma ss44_s2 : forall (Q : machine_state -> Prop) (SP : Z) (nw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 nw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 nw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S44_RET_STAGE, S44_RET_FLAG in *.
  do 3 zstep. exact K.
Qed.

 
Lemma swrap32_small44 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 (z + 0) = z.
Proof.
  intros z R. rewrite Z.add_0_r. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 `div` 2) with (2 ^ 31). lia.
Qed.



Lemma ss44_s3 : forall (Q : machine_state -> Prop) (SP pv f n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= f <= 1 -> 0 <= n <= 32768 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 n) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S44_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_GZW) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 S44_SCIO)
                       (Z_to_bv 64 (if f =? 0 then n else - 2^31)) x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 f) (Z_to_bv 64 (Z.lor f n)) x22 x23 x24 x25 x26 x27 x28
                       x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzwrite) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) (Z_to_bv 64 n) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV FB NB K0 KC. unfold S44_RET_FLAG, S44_EXIT, S44_RET_GZW, S44_SCIO in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    do 3 zstep.
    zstep.
    destruct (Z.eq_dec f 0) as [FZ|FNZ].
    + subst f. br_t Bf. do 5 zstep.
      rewrite (swrap32_small44 n) by lia.
      exact (KC PNZ).
    + assert (F1 : f = 1) by lia. subst f.
      br_f_by Bf ltac:(Z.div_mod_to_equations; lia). do 6 zstep.
      exact (KC PNZ).
Qed.



Lemma ss44_s4 : forall (Q : machine_state -> Prop) (SP : Z) (rc pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_GZW) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S44_RET_GZW, S44_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss44_s5 : forall (Q : machine_state -> Prop) (SP e : Z) (rc nw fw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S44_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 S44_FMT) nw fw
                    rc (Z_to_bv 64 e) x16 x17 x18 nw fw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    x18 nw fw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S44_RET_GZERR, S44_RET_NOTE, S44_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 7 zstep. exact K.
Qed.

 
Lemma land_rc44 : forall rcz sv, -2^31 <= rcz < 2^31 -> 0 <= sv ->
  Z.land (Z.b2z (rcz mod 18446744073709551616 <? 1)) (Z.b2z (0 <? sv)) = if (rcz =? 0) && negb (sv =? 0) then 1 else 0.
Proof.
  intros rcz sv R S.
  assert (E1 : (rcz mod 18446744073709551616 <? 1) = (rcz =? 0)).
  { destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
    apply Z.ltb_ge.
    pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)) as B.
    destruct (Z.eq_dec (rcz mod 18446744073709551616) 0) as [E|E]; [|lia].
    exfalso. apply NZ. apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
  assert (E2 : (0 <? sv) = negb (sv =? 0)).
  { destruct (Z.eqb_spec sv 0) as [->|NZ]; [reflexivity|]. apply Z.ltb_lt. lia. }
  rewrite E1, E2. destruct (rcz =? 0), (sv =? 0); reflexivity.
Qed.

 
Lemma ss44_s6 : forall (Q : machine_state -> Prop) (SP rcz sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 -> 0 <= sv < 2^63 ->
  (forall y10 : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8
                       (Z_to_bv 64 (if (rcz =? 0) && negb (sv =? 0) then 1 else 0)) y10 x11 x12 x13 x14 x15
                       x16 x17 x18 x19 x20 (Z_to_bv 64 sv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S44_EXIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 (Z_to_bv 64 sv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S44_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC SV K. unfold S44_RET_NOTE, S44_EXIT in *.
  do 5 zstep.
  rewrite (land_rc44 rcz sv RC ltac:(lia)).
  apply K.
Qed.
