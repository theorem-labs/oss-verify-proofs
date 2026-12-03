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

Definition S49_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xa8c)).
Definition S49_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0xa9c)).     
Definition S49_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0xaa8)).       
Definition S49_RET_GZFL : Z := (addr! (AddrUS.f_dsl_step + 0xae0)).     
Definition S49_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0xaf4)).    
Definition S49_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1d90)).    
Definition S49_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S49_FMT : Z := AddrUS.a_dsl_step_21.      

 
Lemma z256_check49 : forall (f g : Z -> Z), forallb (fun b => f b =? g b) (map Z.of_nat (seq 0 256)) = true ->
  forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b R. apply Z.eqb_eq. rewrite forallb_forall in H. apply H.
  apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia.
Qed.

 
Lemma ss49_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S49_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S49_ENTRY, S49_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss49_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S49_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S49_RET_HGET, S49_RET_U8 in *.
  do 3 zstep. exact K.
Qed.



Lemma ss49_s2 : forall (Q : machine_state -> Prop) (SP pv b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S49_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> forall y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S49_RET_GZFL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 9 - 1))
                       (Z_to_bv 64 pv) (Z_to_bv 64 (b mod 9 - 1)) y12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzflush) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV B K0 KC. unfold S49_RET_U8, S49_EXIT, S49_RET_GZFL in *.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. zstep. br_f Bp. zstep. exact (K0 eq_refl).
  - zstep. br_t_by Bp ltac:(Z.div_mod_to_equations; lia).
    do 12 zstep.
     
    first [
      match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
        let e0 := constr:(Z.land e 255 + -1) in
        let P := eval pattern b in e0 in
        lazymatch P with ?f b =>
          let E := fresh "E" in
          assert (E : forall x, 0 <= x < 256 -> f x = x mod 9 - 1) by (apply z256_check49; vm_compute; reflexivity);
          replace e0 with (b mod 9 - 1) by (symmetry; exact (E b B)); clear E
        end
      end;
      apply (KC PNZ)
    | (match goal with |- ?G => idtac "SS49_S2_GOAL" G end; fail) ].
Qed.

 
Lemma ss49_s3 : forall (Q : machine_state -> Prop) (SP : Z) (r pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S49_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv
                       (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15 x16 x17 pv r x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_RET_GZFL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S49_RET_GZFL, S49_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss49_s4 : forall (Q : machine_state -> Prop) (SP e : Z) (fl r : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S49_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 fl x8 (Z_to_bv 64 S49_FMT) fl r
                    (Z_to_bv 64 e) x15 x16 x17 x18 r x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 fl x10 x11 x12 x13 x14 x15 x16 x17
                    x18 r x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S49_RET_GZERR, S49_RET_NOTE, S49_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 8 zstep. exact K.
Qed.

 
Lemma ss49_s5 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= rcz < 2^64 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13
                    x14 x15 x16 x17 x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S49_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RB K. unfold S49_RET_NOTE, S49_EXIT in *.
  assert (EB : Z.b2z (0 <? rcz) = (if rcz =? 0 then 0 else 1)).
  { destruct (Z.eqb_spec rcz 0) as [E|E]; [subst rcz; reflexivity|].
    rewrite (proj2 (Z.ltb_lt 0 rcz)) by lia. reflexivity. }
  do 2 zstep.
  first [ (rewrite EB; exact K)
        | (match goal with |- ?G => idtac "SS49_S5_GOAL" G end;
           match type of K with ?T => idtac "SS49_S5_K" T end; fail) ].
Qed.
