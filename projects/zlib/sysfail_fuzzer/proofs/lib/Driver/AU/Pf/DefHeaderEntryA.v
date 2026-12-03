(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition entry : Z := addr! (AddrAUS.f_dsl_step+0x20cc).
Definition returned : Z := addr! (AddrAUS.f_dsl_step+0x20dc).
Definition reset : Z := addr! (AddrAUS.f_dsl_step+0x2110).
Definition clear : Z := addr! (AddrAUS.f_dsl_step+0x2118).
Definition allocate : Z := addr! (AddrAUS.f_dsl_step+0x2138).
Lemma at_opcode : entry=SAU_ARM_ENTRY 8.
Proof. vm_compute;reflexivity. Qed.
Section Steps.
Context {rc:runConstT}.
Variables (Q:machine_state->Prop)(R:footprint)(m:mem)(fr:bvmap 5 word)(fc:bv 32).
Lemma start s1 (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) w :
  0<=s1 -> s1+224<=2^47 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (s1+112) [C8 w] -> ExecF.rng R (s1+112) 8 ->
  (forall mx,munch [(s1+112,s1+120)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    rw_cells psegsAUS mx (s1+112) [C8(wz 0)] ->
    evtFA psegsAUS R Q (MS (mkR (wz returned) x2 x3 x4 x5 x6 x7 x8 (wz s1)
       x27 (wz (s1+112)) x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_want_def) fc None mx (seg_rom psegsAUS))) ->
  evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
       x10 x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros lo hi mi old range next. unfold entry,returned in *.
  pose proof (munch_refl [(s1+112,s1+120)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
  do 4 zstep. eapply next;eassumption.
Qed.
Lemma select s1 ptr hn (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=s1 -> s1+224<=2^47 -> 0<=ptr<2^64 -> 0<=hn<2^64 ->
  rw_cells psegsAUS m (s1+112) [C8(wz hn)] -> ExecF.rng R (s1+112) 8 ->
  (ptr=0 -> evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
       (wz ptr) x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 (wz 2) x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (ptr<>0 -> (Z.land hn 256=0 \/ Z.land hn 240<80) -> forall a0 a1:word,evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
       a0 a1 x12 x13 x14 x15 x16 x17
       x18 x19 x20 (wz 2) (wz 0) (wz ptr) x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz allocate) fc None m (seg_rom psegsAUS))) ->
  (ptr<>0 -> Z.land hn 256<>0 -> 80<=Z.land hn 240 -> evtFA psegsAUS R Q (MS (mkR (wz reset) x2 x3 x4 x5 x6 x7 x8 (wz s1)
       (wz ptr) (wz 80) x12 x13 x14 x15 x16 x17
       x18 x19 x20 (wz 2) (wz 0) (wz ptr) x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS))) ->
  evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
       (wz ptr) x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31) fr (wz returned) fc None m (seg_rom psegsAUS)).
Proof.
  intros lo hi pr hnr cell range null direct rewind. unfold returned,reset,allocate,SAU_DEPI in *.
  zrun_brA. destruct (Z.eq_dec ptr 0) as [zero|nonzero].
  - subst ptr. brF_f B. try clear B. zstep. exact (null eq_refl).
  - brF_t B. try clear B.
    pose proof (SU_A08_walk.land_lt_pow2U8 hn 256 9 ltac:(lia) ltac:(lia) ltac:(lia)) as mask256.
    zrun_brA. destruct (Z.eq_dec (Z.land hn 256) 0) as [unused|used].
    + brF_t B. apply (direct nonzero (or_introl unused)).
    + brF_f B. try clear B.
      pose proof (SU_A08_walk.land_lt_pow2U8 hn 240 8 ltac:(lia) ltac:(lia) ltac:(lia)) as mask240.
      zrun_brA. destruct (Z_lt_le_dec (Z.land hn 240) 80) as [early|ready].
      * brF_t B. apply (direct nonzero (or_intror early)).
      * brF_f B. try clear B. specialize (rewind nonzero used ready). zrun_toA rewind.
Qed.
End Steps.
