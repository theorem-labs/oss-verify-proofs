(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S19_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x17dc)).
Definition S19_RA_WI : Z := (addr! (AddrPS.f_dsl_step + 0x17e8)).
Definition S19_RA_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x2584)).
Definition S19_RA_IPRIME : Z := (addr! (AddrPS.f_dsl_step + 0x25a0)).

Lemma S19_ENTRY_eq : S_ARM_ENTRY 19 = S19_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma s19_w0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S19_RA_WI) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_want_inf) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S19_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S19_ENTRY, S19_RA_WI in *.
   
  zstep. zstep. zstep. exact K.
Qed.

Lemma s19_w1 : forall (Q : machine_state -> Prop) (sp vA pv : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= vA -> vA + 648 <= 2^64 -> VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= vA ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> 0 <= pv < 2^64 ->
  let b := fst (obyte (mv_frame_end v) payload (mv_pc v)) in
  let pc2 := snd (obyte (mv_frame_end v) payload (mv_pc v)) in
  (forall (m' : word -> option byte) (y11 y12 : word),
     VAT psegsS m' vA (set_pc v pc2) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S19_RA_U16) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) y11 y12
                          x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 (b mod 19 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_U16) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S19_RA_WI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros VI VB V WF MI PB PL PLO PCFE FEPL PVR. cbv zeta. intros K.
  unfold S19_RA_WI, S19_RA_U16, S_DSL_U16 in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  assert (J : forall m2 (y10 y11 y12 : word),
    VAT psegsS m2 vA (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) -> u8ro psegsS m2 (mv_prog v) payload ->
    munch [(vA + 16, vA + 24)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y10 y11 y12 x13 x14 x15 x16 x17
                         (Z_to_bv 64 pv) (Z_to_bv 64 (fst (obyte (mv_frame_end v) payload (mv_pc v)) mod 19 - 1)) x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x257c))) fc None m2 (seg_rom psegsS))).
  { intros m2 y10 y11 y12 V2 PB2 MU2 WM2 MI2.
     
    zstep. zstep. eapply K; [exact V2| exact PB2| exact MU2| exact WM2| exact MI2]. }
  vat_open V.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_f Br. clear Br.
    assert (OB : obyte (mv_frame_end v) payload (mv_pc v) = (zbyte_at payload (mv_pc v), mv_pc v + 1))
      by (unfold obyte; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [reflexivity| lia]).
    rewrite OB in J. cbn [fst snd] in J.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb0 & NB & ZB).
    pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
     
    zstep. zstep. zstep. zstep.
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb0 (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
     
    zstep. do 8 zstep.
    rewrite <- ?ZB.
    set (bb := zbyte_at payload (mv_pc v)) in *.
     
    match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
      let Fb := (eval pattern bb in (Z.land e 255)) in
      lazymatch Fb with ?f _ =>
        pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 19)) ltac:(vm_compute; reflexivity) bb BR0) as E19;
        cbv beta in E19; apply Z.eqb_eq in E19; rewrite E19
      end
    end.
     
    zstep.
    eapply J; [vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    assert (OB : obyte (mv_frame_end v) payload (mv_pc v) = (0, mv_pc v))
      by (unfold obyte; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [lia| reflexivity]).
    rewrite OB in J. cbn [fst snd] in J.
     
    zstep.
    eapply J; [| exact PB| exact MU| exact WM| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

Lemma s19_w2 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
   
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S19_RA_IPRIME) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x19 x10 x13 x14 x15 x16 x17
                          (Z_to_bv 64 pv) x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_inflatePrime) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S19_RA_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S19_RA_U16, S19_RA_IPRIME, S_DEPI in *.
   
  zstep. destruct (Z.eq_dec pv 0) as [P0|PNZ].
  - br_f Br. clear Br.   zstep. apply KS. exact P0.
  - br_t Br. clear Br.  
    zstep. zstep. zstep. zstep. zstep. apply KC. exact PNZ.
Qed.

Definition S19_RA_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a1c)).    
Definition S_FMT_IPRIME : Z := AddrPS.a_dsl_step_58.                     



Lemma s19_w3 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S19_RA_NOTE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 S_FMT_IPRIME) x19 x20
                        (Z_to_bv 64 rcz) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S19_RA_IPRIME) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S19_RA_IPRIME, S19_RA_NOTE, S_FMT_IPRIME in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma land64_nz : forall r, -2^31 <= r < 2^31 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0) as [LT|GE].
  - rewrite <- (Z.mod_unique r (2^64) (-1) (r + 2^64)) by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

 
Lemma s19_w4 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S19_RA_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S19_RA_NOTE, S_DEPI in *.
   
  zstep. zstep.
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz rcz ltac:(lia) NE) as NZ. change 18446744073709551615 with (Z.ones 64) in NZ.
    rewrite Z.land_ones in NZ by lia.
    pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)).
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.
