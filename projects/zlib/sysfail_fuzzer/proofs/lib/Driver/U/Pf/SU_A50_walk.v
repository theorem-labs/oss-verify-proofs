(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition SU50_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x118)).        
Definition SU50_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x12c)).     
Definition SU50_RET_U8A : Z := (addr! (AddrUS.f_dsl_step + 0x138)).      
Definition SU50_RET_U8B : Z := (addr! (AddrUS.f_dsl_step + 0x144)).      
Definition SU50_RET_U16 : Z := (addr! (AddrUS.f_dsl_step + 0x150)).      
Definition SU50_IDX : Z := (addr! (AddrUS.f_dsl_step + 0x154)).          
Definition SU50_CALL : Z := (addr! (AddrUS.f_dsl_step + 0x2d04)).        
Definition SU50_NEG : Z := (addr! (AddrUS.f_dsl_step + 0x2d00)).         
Definition SU50_MIN : Z := (addr! (AddrUS.f_dsl_step + 0x1cc)).          
Definition SU50_TELLC : Z := (addr! (AddrUS.f_dsl_step + 0x2cdc)).       
Definition SU50_RET_TELL : Z := (addr! (AddrUS.f_dsl_step + 0x2cec)).    
Definition SU50_X16 : Z := (addr! (AddrUS.f_dsl_step + 0x2cd4)).         
Definition SU50_NX16 : Z := (addr! (AddrUS.f_dsl_step + 0x2cfc)).        
Definition SU50_RET_SEEK : Z := (addr! (AddrUS.f_dsl_step + 0x2d14)).    
Definition SU50_RET_ERR : Z := (addr! (AddrUS.f_dsl_step + 0x2d28)).     
Definition SU50_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2d48)).    
Definition SU50_SKIP : Z := (addr! (AddrUS.f_dsl_step + 0x84)).          
Definition SU_SK_HGET : Z := AddrUS.f_dsl_hget.
Definition SU_SK_U8 : Z := AddrUS.f_dsl_u8.
Definition SU_SK_U16 : Z := AddrUS.f_dsl_u16.
Definition SU_SK_TELL : Z := AddrUS.f_gztell.
Definition SU_SK_SEEK : Z := AddrUS.f_gzseek.
Definition SU_SK_ERR : Z := AddrUS.f_gzerror.
Definition SU_SK_NOTE : Z := AddrUS.f_dsl_note.
Definition SU_FMT_GZ_SEEK : Z := AddrUS.a_dsl_step_78.                   
Definition SU50_N_OFF : Z := 128.                                        
Definition SU50_E_OFF : Z := 80.                                         

Lemma SU50_ENTRY_arm : SU50_ENTRY = SU_ARM_ENTRY 50.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su50_s0 : forall (Q : machine_state -> Prop) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m (sp + 128) [C8 w] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (sp + 128) [C8 (Z_to_bv 64 0)] -> munch [(sp + 128, sp + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5)
                      (Z_to_bv 64 (sp + 128)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_SK_HGET) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CQ MI K. unfold SU50_ENTRY, SU50_RET_HGET, SU_SK_HGET in *.
  pose proof (munch_refl [(sp + 128, sp + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s1 : forall (Q : machine_state -> Prop) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_U8A) x2 x3 x4 x5 x6 x7 x8 pv x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SK_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_RET_HGET, SU50_RET_U8A, SU_SK_U8 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s2 : forall (Q : machine_state -> Prop) (b1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 b1 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SK_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 b1 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_U8A) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_RET_U8A, SU50_RET_U8B, SU_SK_U8 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s3 : forall (Q : machine_state -> Prop) (b2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 b2 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SK_U16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 b2 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_U8B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_RET_U8B, SU50_RET_U16, SU_SK_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s4 : forall (Q : machine_state -> Prop) (pv : Z) (mg : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) mg x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) mg x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU50_IDX) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) mg x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_U16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KS KC. unfold SU50_RET_U16, SU50_IDX, SU_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B0. try clear B0.
     
    zstep. zstep. exact (KS eq_refl).
  - br_f B0. try clear B0. exact (KC PNZ).
Qed.



Definition su50_os (b fl : Z) : Z := let o := b mod 6 in if (fl =? 1) && (4 <=? o) then o - 4 else o.

Lemma su50_os_range : forall b fl, 0 <= su50_os b fl <= 5.
Proof.
  intros b fl. unfold su50_os. pose proof (Z.mod_pos_bound b 6 ltac:(lia)).
  destruct ((fl =? 1) && (4 <=? b mod 6)) eqn:E; [apply andb_prop in E as [_ E]; apply Z.leb_le in E|]; lia.
Qed.



Lemma su50_s5 : forall (Q : machine_state -> Prop) (sp b1 b2 mg n pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= mg < 65536 -> 0 <= n < 2^64 ->
  rw_cells psegsUS m (sp + 128) [C8 (Z_to_bv 64 n)] -> mem_inv psegsUS m ->
  (forall (pc : Z) (y10 y11 y12 y13 : word),
     (su50_os b2 (if n =? 2 then 1 else 0) = 0 /\ pc = SU50_CALL
      \/ su50_os b2 (if n =? 2 then 1 else 0) = 1 /\ pc = SU50_NEG
      \/ su50_os b2 (if n =? 2 then 1 else 0) = 2 /\ pc = SU50_MIN
      \/ su50_os b2 (if n =? 2 then 1 else 0) = 3 /\ pc = SU50_TELLC
      \/ su50_os b2 (if n =? 2 then 1 else 0) = 4 /\ pc = SU50_X16
      \/ su50_os b2 (if n =? 2 then 1 else 0) = 5 /\ pc = SU50_NX16) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) y10 y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 mg) (Z_to_bv 64 (Z.land b1 3)) (Z_to_bv 64 b2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 pc) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 mg) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 b1) (Z_to_bv 64 b2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_IDX) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B1 B2 MG NR CQ MI K.
  unfold SU50_IDX in *.
   
  do 10 zstep.
  do 11 zstep.
  rewrite ?(unsigned_lit b1), ?(unsigned_lit b2), ?(unsigned_lit mg), ?(unsigned_lit n) by lia.
  set (fl := Z.b2z ((n + -2) mod 18446744073709551616 <? 1)) in *.
  assert (FL : fl = if n =? 2 then 1 else 0).
  { unfold fl. destruct (Z.eqb_spec n 2) as [->|NE]; [reflexivity|].
    rewrite (proj2 (Z.ltb_ge _ _)); [reflexivity|]. Z.div_mod_to_equations. lia. }
  assert (FL01 : fl = 0 \/ fl = 1) by (rewrite FL; destruct (n =? 2); [right|left]; reflexivity).
  clearbody fl. rewrite <- FL in K.
   
  match goal with |- context [Z_to_bv 64 (Z.land ?e1 255 + Z.land ?e2 18446744073709551612)] =>
    let Fb := (eval pattern b2 in (Z.land e1 255 + Z.land e2 18446744073709551612)) in
    lazymatch Fb with ?f _ =>
      destruct FL01 as [F0|F1];
      [ (pose proof (byte_cases (fun x => Z.eqb (f x mod 18446744073709551616) (su50_os x fl mod 18446744073709551616))
                       ltac:(rewrite F0; vm_compute; reflexivity) b2 B2) as EOS)
      | (pose proof (byte_cases (fun x => Z.eqb (f x mod 18446744073709551616) (su50_os x fl mod 18446744073709551616))
                       ltac:(rewrite F1; vm_compute; reflexivity) b2 B2) as EOS) ];
      cbv beta in EOS; apply Z.eqb_eq in EOS; rewrite (Z_to_bv_eqm _ _ EOS)
    end
  end.
  all: pose proof (su50_os_range b2 fl) as OR.
  all: unfold SU50_CALL, SU50_NEG, SU50_MIN, SU50_TELLC, SU50_X16, SU50_NX16 in K.
  all: destruct (Z.eq_dec (su50_os b2 fl) 0) as [O|O0];
         [rewrite O in *; zstep; br_t B0; try clear B0; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
          exact (K _ _ _ _ _ ltac:(left; split; [reflexivity| reflexivity]))|].
  all: destruct (Z.eq_dec (su50_os b2 fl) 1) as [O|O1];
         [rewrite O in *; zstep; br_t B0; try clear B0; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
          exact (K _ _ _ _ _ ltac:(right; left; split; [reflexivity| reflexivity]))|].
  all: destruct (Z.eq_dec (su50_os b2 fl) 2) as [O|O2];
         [rewrite O in *; zstep; br_t B0; try clear B0; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
          exact (K _ _ _ _ _ ltac:(right; right; left; split; [reflexivity| reflexivity]))|].
  all: destruct (Z.eq_dec (su50_os b2 fl) 3) as [O|O3];
         [rewrite O in *; zstep; br_t B0; try clear B0; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
          exact (K _ _ _ _ _ ltac:(right; right; right; left; split; [reflexivity| reflexivity]))|].
  all: destruct (Z.eq_dec (su50_os b2 fl) 4) as [O|O4];
         [rewrite O in *; zstep; br_t B0; try clear B0; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
          exact (K _ _ _ _ _ ltac:(right; right; right; right; left; split; [reflexivity| reflexivity]))|].
  all: assert (O : su50_os b2 fl = 5) by lia.
  all: rewrite O in *; zstep; br_f B0; try clear B0; zstep.
  all: exact (K _ _ _ _ _ ltac:(right; right; right; right; right; split; [reflexivity| reflexivity])).
Qed.

 

 
Lemma su50_o1 : forall (Q : machine_state -> Prop) (mg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (- mg)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 mg) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_NEG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_NEG, SU50_CALL in *.
   
  zstep.
  replace (Z_to_bv 64 (0 - mg mod 18446744073709551616)) with (Z_to_bv 64 (- mg))
    by (apply Z_to_bv_eqm; Z.div_mod_to_equations; lia).
  exact K.
Qed.

 
Lemma su50_o2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (- 2^63)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_MIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_MIN, SU50_CALL in *.
   
  zstep. zstep. zstep.
  replace (Z_to_bv 64 9223372036854775808) with (Z_to_bv 64 (- 2^63)) by (apply Z_to_bv_eqm; vm_compute; reflexivity).
  exact K.
Qed.

 
Lemma su50_o3 : forall (Q : machine_state -> Prop) (wh : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= wh < 4 ->
  (wh <> 1 -> forall y10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 wh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS))) ->
  (wh = 1 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 x9 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 wh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_SK_TELL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 wh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_TELLC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros WR KN KT. unfold SU50_TELLC, SU50_CALL, SU50_RET_TELL, SU_SK_TELL in *.
   
  zstep. zstep.
  destruct (Z.eq_dec wh 1) as [W1|W1].
  - subst wh. br_f B0. try clear B0.
     
    zstep. zstep. exact (KT eq_refl).
  - br_t B0. try clear B0. exact (KN W1 _).
Qed.

 
Lemma su50_o3b : forall (Q : machine_state -> Prop) (t : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= t < 2^63 ->
  (t <= 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 t) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS))) ->
  (0 < t -> forall y10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 (2^63 - 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 t) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_TELL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros TR KL KG. unfold SU50_RET_TELL, SU50_CALL in *.
   
  zstep.
  destruct (Z_le_gt_dec t 0) as [TL|TG].
  - br_t B0. try clear B0. exact (KL TL).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep.
    replace (Z_to_bv 64 9223372036854775807) with (Z_to_bv 64 (2^63 - 1)) by reflexivity.
    exact (KG ltac:(lia) _).
Qed.

 
Lemma su50_o4 : forall (Q : machine_state -> Prop) (mg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= mg < 65536 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (16 * mg)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 mg) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_X16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MG K. unfold SU50_X16, SU50_CALL in *.
   
  zstep. zstep.
  rewrite ?(unsigned_lit mg) by lia.
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with context [Z.shiftl] =>
      rewrite (Z_to_bv_eqm e (16 * mg)) by (rewrite ?Z.shiftl_mul_pow2 by lia; Z.div_mod_to_equations; lia) end end.
  exact K.
Qed.

 
Lemma su50_o5 : forall (Q : machine_state -> Prop) (mg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= mg < 65536 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (- (16 * mg))) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 mg) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_NX16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MG K. unfold SU50_NX16, SU50_CALL in *.
   
  zstep. zstep.
  rewrite ?(unsigned_lit mg) by lia.
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with context [Z.shiftl] =>
      rewrite (Z_to_bv_eqm e (- (16 * mg))) by (rewrite ?Z.shiftl_mul_pow2 by lia; Z.div_mod_to_equations; lia) end end.
  exact K.
Qed.

 
Lemma su50_srl63_sign : forall v, -2^63 <= v < 2^63 -> Z.shiftr (v mod 2^64) 63 = (if v <? 0 then 1 else 0).
Proof.
  intros v R. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec v 0).
  - rewrite <- (Z.mod_add v 1 (2^64)) by lia. rewrite Z.mod_small by lia.
    replace (v + 1 * 2^64) with (1 * 2^63 + (v + 2^63)) by lia.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (v + 2^63)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

 
Lemma su50_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_SEEK) x2 x3 x4 x5 x6 x7 x8 x9 x9 x18 x19 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SK_SEEK) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_CALL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU50_CALL, SU50_RET_SEEK, SU_SK_SEEK in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s7 : forall (Q : machine_state -> Prop) (sp : Z) (r w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m (sp + 80) [C4 w] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (sp + 80) [C4 (Z_to_bv 64 0)] -> munch [(sp + 80, sp + 84)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x9 (Z_to_bv 64 (sp + 80))
                      x12 x13 x14 x15 x16 x17 x18 x19 r x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_SK_ERR) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_SEEK) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CQ MI K. unfold SU50_RET_SEEK, SU50_RET_ERR, SU_SK_ERR in *.
  pose proof (munch_refl [(sp + 80, sp + 84)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s8 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsUS m (sp + 80) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU50_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU_FMT_GZ_SEEK)
                   x19 x18 x20 (Z_to_bv 64 e) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_SK_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_ERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros IE CQ K. unfold SU50_RET_ERR, SU50_RET_NOTE, SU_SK_NOTE, SU_FMT_GZ_SEEK in *.
   
  zstep. rewrite (sx32_small e IE).
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su50_s9 : forall (Q : machine_state -> Prop) (v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= v < 2^63 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if v <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 v) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 v) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU50_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros VR K. unfold SU50_RET_NOTE, SU_DEPI in *.
   
  zstep.
  first [ rewrite (su50_srl63_sign v VR)
        | match goal with |- context [Z.shiftr ?t 63] =>
            replace (Z.shiftr t 63) with (if v <? 0 then 1 else 0)
              by (rewrite <- (su50_srl63_sign v VR); f_equal;
                  first [ reflexivity
                        | change 18446744073709551616 with (2^64); reflexivity
                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
          end ].
   
  zstep. exact K.
Qed.
