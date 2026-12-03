(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S27_RA_ZALLOC : Z := (addr! (AddrPS.f_dsl_step + 0x30d4)).

Lemma s27_w4 : forall (Q : machine_state -> Prop) (sp vA o16 l16 sn mode : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 ->
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= sp ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  0 <= o16 < 2^64 -> 0 <= l16 < 2^64 -> 0 < sn < 2^64 -> 0 <= mode < 256 ->
  let b := fst (obyte (mv_frame_end v) payload (mv_pc v)) in
  let pc3 := snd (obyte (mv_frame_end v) payload (mv_pc v)) in
  let off := o16 mod sn in let newn := newn_of mode off sn in
   
  (forall (m' : word -> option byte) (y10 y11 y12 y13 : word), 65536 < newn ->
     VAT psegsS m' vA (set_pc v pc3) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y10 y11 y12 y13 x14 x15 x16 x17
                          x18 (Z_to_bv 64 mode) x20 (Z_to_bv 64 newn) (Z_to_bv 64 (mask_of b)) (Z_to_bv 64 off) x24 x25 (Z_to_bv 64 l16)
                          (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y12 y13 : word), newn <= 65536 ->
     VAT psegsS m' vA (set_pc v pc3) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_ZALLOC) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA) (Z_to_bv 64 newn)
                          y12 y13 x14 x15 x16 x17
                          x18 (Z_to_bv 64 mode) x20 (Z_to_bv 64 newn) (Z_to_bv 64 (mask_of b)) (Z_to_bv 64 off) x24 x25 (Z_to_bv 64 l16)
                          (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 l16) x11 x12 x13 x14 x15 x16 x17
                        x18 (Z_to_bv 64 mode) x20 (Z_to_bv 64 o16) x22 x23 x24 x25 x26 (Z_to_bv 64 sn) x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_U16B) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SVA VB V WF MI PB PL PLO PCFE FEPL O16R L16R SNR MR. cbv zeta. intros KA KB.
  unfold S27_RA_U16B, S27_RA_ZALLOC, S_DEPI in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof (Z.mod_pos_bound o16 sn ltac:(lia)) as OFR.
   
  assert (J : forall m2 (y11 y12 y13 : word),
     VAT psegsS m2 vA (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) -> u8ro psegsS m2 (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 1) y11 y12 y13 x14 x15 x16 x17
                          x18 (Z_to_bv 64 mode) x20 (Z_to_bv 64 o16) (Z_to_bv 64 (mask_of (fst (obyte (mv_frame_end v) payload (mv_pc v)))))
                          x23 x24 x25 (Z_to_bv 64 l16) (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x30a8))) fc None m2 (seg_rom psegsS))).
  { intros m2 y11 y12 y13 V2 PB2 MU2 WM2 MI2.
     
    zstep. rewrite remu_lit by lia.
     
    zstep.
    assert (JN : forall nv : Z, nv = newn_of mode (o16 mod sn) sn ->
      evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 1) y11 y12 y13 x14 x15 x16 x17
                           x18 (Z_to_bv 64 mode) x20 (Z_to_bv 64 nv) (Z_to_bv 64 (mask_of (fst (obyte (mv_frame_end v) payload (mv_pc v)))))
                           (Z_to_bv 64 (o16 mod sn)) x24 x25 (Z_to_bv 64 l16) (Z_to_bv 64 sn) x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x30c0))) fc None m2 (seg_rom psegsS))).
    2:{ destruct (Z.eq_dec mode 1) as [M1|MN1].
        - br_t Br. clear Br.   zstep. zstep. apply JN. unfold newn_of. rewrite M1, Z.eqb_refl.
          destruct (Z.eqb_spec (o16 mod sn) 0) as [O0|ON0]; destruct (Z.ltb_spec (o16 mod sn) 1); cbn [Z.b2z]; lia.
        - br_f Br. clear Br.   zstep. zstep. apply JN. unfold newn_of. rewrite (proj2 (Z.eqb_neq mode 1) MN1). reflexivity. }
    intros nv EN.
    assert (NR : 0 <= nv < 2^64) by (rewrite EN; unfold newn_of; destruct (mode =? 1); [destruct (o16 mod sn =? 0)|]; lia).
    rewrite <- EN in KA, KB.
     
    zstep. zstep. destruct (Z.lt_ge_cases 65536 nv) as [C1|C1].
    - br_t Br. clear Br. eapply KA; [exact C1| exact V2| exact PB2| exact MU2| exact WM2| exact MI2].
    - br_f Br. clear Br.   zstep. zstep. zstep.
      eapply KB; [exact C1| exact V2| exact PB2| exact MU2| exact WM2| exact MI2]. }
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - br_t Br. clear Br.
    assert (OB : obyte (mv_frame_end v) payload (mv_pc v) = (zbyte_at payload (mv_pc v), mv_pc v + 1))
      by (unfold obyte; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [reflexivity| lia]).
    rewrite OB in J. cbn [fst snd] in J.
     
    zstep. zstep. zstep. zstep.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) bb (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    pose proof (zbyte_at_range payload (mv_pc v)) as BR.
     
    zstep. cbn beta. rewrite <- ZB. zstep. zstep. zstep.
    assert (L255 : Z.land (zbyte_at payload (mv_pc v)) 255 = zbyte_at payload (mv_pc v))
      by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite L255.
    destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 255) as [E255|N255].
    + br_t Br. clear Br.   zstep. zstep.
      assert (MK : mask_of (zbyte_at payload (mv_pc v)) = 1) by (unfold mask_of; rewrite E255; reflexivity).
      rewrite MK in J. eapply J; [vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
    + br_f Br. clear Br.   zstep. zstep.
      assert (MK : mask_of (zbyte_at payload (mv_pc v)) = zbyte_at payload (mv_pc v) + 1)
        by (unfold mask_of; destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) 255); [contradiction| reflexivity]).
      rewrite MK in J. eapply J; [vat_close; exact V| exact PB| exact MU| exact WM| exact MI].
  - br_f Br. clear Br.
    assert (OB : obyte (mv_frame_end v) payload (mv_pc v) = (0, mv_pc v))
      by (unfold obyte; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [lia| reflexivity]).
    rewrite OB in J. cbn [fst snd] in J. change (mask_of 0) with 1 in J.
     
    zstep.
    eapply J; [| exact PB| exact MU| exact WM| exact MI].
    replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

Definition S27_RA_MEMCPY : Z := (addr! (AddrPS.f_dsl_step + 0x30f0)).

 


 
Lemma s27_w5 : forall (Q : machine_state -> Prop) (q p newn l16 sn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x28 x29 x30 x31 : word),
  0 <= q < 2^64 -> 0 <= l16 < 2^64 -> 0 < sn < 2^64 ->
   
  (q = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 newn)
                          x22 x23 x24 (Z_to_bv 64 p) (Z_to_bv 64 l16) (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (q <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_MEMCPY) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (l16 mod sn + 1)) (Z_to_bv 64 q) (Z_to_bv 64 p)
                          (Z_to_bv 64 newn) x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 newn) x22 x23 (Z_to_bv 64 q) (Z_to_bv 64 p)
                          (Z_to_bv 64 (l16 mod sn)) (Z_to_bv 64 sn) x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_memcpy) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 newn)
                        x22 x23 x24 (Z_to_bv 64 p) (Z_to_bv 64 l16) (Z_to_bv 64 sn) x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_ZALLOC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros QR LR SNR KN KC. unfold S27_RA_ZALLOC, S27_RA_MEMCPY, S_DEPI in *.
  pose proof (Z.mod_pos_bound l16 sn ltac:(lia)) as LMR.
   
  zstep. destruct (Z.eq_dec q 0) as [Q0|QNZ].
  - br_t Br. clear Br. apply KN. exact Q0.
  - br_f Br. clear Br.
     
    zstep. zstep. rewrite remu_lit by lia. zstep. zstep. zstep. zstep.
    apply KC. exact QNZ.
Qed.
