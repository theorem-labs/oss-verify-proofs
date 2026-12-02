(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_tailA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A16_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Lemma seqz_mark21A : forall mark, -2^63 <= mark < 2^63 ->
  Z.b2z (Z.lxor (mark mod 18446744073709551616) 18446744073709486080 <? 1) = (if mark =? - 65536 then 1 else 0).
Proof.
  intros mark R. destruct (Z.eqb_spec mark (- 65536)) as [E|NE].
  - subst mark. vm_compute. reflexivity.
  - change 18446744073709551616 with (2^64).
    assert (U : 0 <= mark mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (NU : mark mod 2^64 <> 18446744073709486080).
    { intros H. apply NE. destruct (Z.lt_ge_cases mark 0).
      - rewrite <- (Z.mod_add mark 1 (2^64)) in H by lia. rewrite Z.mod_small in H by lia. lia.
      - rewrite Z.mod_small in H by lia. lia. }
    assert (NN : 0 <= Z.lxor (mark mod 2^64) 18446744073709486080) by (apply Z.lxor_nonneg; lia).
    assert (NZ : Z.lxor (mark mod 2^64) 18446744073709486080 <> 0) by (intros H; apply NU; apply Z.lxor_eq_0_iff; exact H).
    destruct (Z.ltb_spec (Z.lxor (mark mod 2^64) 18446744073709486080) 1); [lia| reflexivity].
Qed.

Definition A21_ENTRY : Z := (addr! (AddrA.f_target_run + 0x13c4)).        
Definition A21_RET_WI : Z := (addr! (AddrA.f_target_run + 0x13d0)).       
Definition A21_RET_MARK : Z := (addr! (AddrA.f_target_run + 0x13dc)).     
Definition A21_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x13f4)).     
Definition A21_SKIP : Z := (addr! (AddrA.f_target_run + 0x2ba0)).         
Definition A_FMT_inf_queryA : Z := AddrA.d___str__64.                    

Lemma A21_SKIP_eq : A21_SKIP = A_A16_walk.A16_SKIP.
Proof. reflexivity. Qed.

Section Seg21.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

  


   
  Lemma a21A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A21_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A21_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A21_ENTRY, A21_RET_WI in *.
     
    zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma a21A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A21_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A21_RET_MARK) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateMark) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR KS KC.
    unfold A21_RET_WI, A21_SKIP, A21_RET_MARK in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13d0))) by (cbn; lia).
     
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. exact (KC P1).
  Qed.

   
  Lemma a21A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A21_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_inf_queryA) mw
                              x13 x14 x15 x16 x17 mw x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) mw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_MARK)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A21_RET_MARK, A21_RET_NOTE, A_FMT_inf_queryA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13dc))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma a21A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (mark : Z) (shw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^63 <= mark < 2^63 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rng RNG (S1 + 456) 8 ->
    (forall y10 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz mark) x19 x20 x21 shw x23 (wz (if mark =? - 65536 then 1 else 0)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_T_TAIL) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz mark) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A21_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MR S0 S1H C456 R456 K. unfold A21_RET_NOTE, A_T_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x13f4))) by (cbn; lia).
     
    zstep. zstep. zstep.
    rewrite (seqz_mark21A mark MR).
     
    zstep. zstep. zstep. eapply K.
  Qed.
End Seg21.
