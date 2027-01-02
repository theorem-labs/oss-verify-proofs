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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S27_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x4e4)).
Definition S27_RA_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x4ec)).
Definition S27_RA_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x1f64)).

 
Lemma mode_magic2 : forall b, 0 <= b < 256 ->
  Z.land (bv_swrap 32 (bv_swrap 32 (b - Z.shiftr (b * 171) 9) mod 18446744073709551616
                       - Z.shiftl (Z.shiftr (b * 171) 9) 1 mod 18446744073709551616) mod 18446744073709551616) 255 = b mod 3.
Proof.
  intros b Hb. rewrite !Z.shiftr_div_pow2, !Z.shiftl_mul_pow2 by lia. change (2 ^ 9) with 512. change (2 ^ 1) with 2.
  rewrite (div3_magic b Hb).
  rewrite (swrap32_id (b - b / 3)) by lia.
  rewrite (Z.mod_small (b - b / 3)) by lia. rewrite (Z.mod_small (b / 3 * 2)) by lia.
  rewrite (swrap32_id (b - b / 3 - b / 3 * 2)) by lia. rewrite (Z.mod_small (b - b / 3 - b / 3 * 2)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite (Z.mod_small _ (2 ^ 8)) by lia. lia.
Qed.

 
 
 
Lemma s27_w0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S27_ENTRY, S27_RA_FLAG in *.
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma s27_w1 : forall (Q : machine_state -> Prop) (sp vA fv : Z) (v : vmc) (payload : list byte) (sw : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 ->
  VAT psegsS m vA v -> vmc_wf v -> mem_inv psegsS m ->
  u8ro psegsS m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= sp ->
  mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
  rw_cells psegsS m (sp + 112) [C8 sw] -> 0 <= fv < 2 ->
  let b := fst (obyte (mv_frame_end v) payload (mv_pc v)) in
  let pc2 := snd (obyte (mv_frame_end v) payload (mv_pc v)) in
  (forall (m' : word -> option byte),
     VAT psegsS m' vA (set_pc v pc2) -> rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 0)] -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24); (sp + 112, sp + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_HGET) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 vA)
                          (Z_to_bv 64 (fv + 1)) (Z_to_bv 64 (sp + 112)) x13 x14 x15 x16 x17
                          (Z_to_bv 64 (fv + 1)) (Z_to_bv 64 (b mod 3)) (Z_to_bv 64 fv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_hget) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SVA VB V WF MI PB PL PLO PCFE FEPL SS FVR. cbv zeta. intros K.
  unfold S27_RA_FLAG, S27_RA_HGET in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R5.
  unfold zu64 in R1, R2, R5.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24); (sp + 112, sp + 120)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  assert (J : forall m2 (s2w y10 y11 y12 : word), s2w = Z_to_bv 64 (fv + 1) ->
    VAT psegsS m2 vA (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) -> rw_cells psegsS m2 (sp + 112) [C8 sw] ->
    u8ro psegsS m2 (mv_prog v) payload ->
    munch [(vA + 16, vA + 24); (sp + 112, sp + 120)] m m2 -> wmono psegsS m m2 -> mem_inv psegsS m2 ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 y10 y11 y12 x13 x14 x15 x16 x17
                         s2w (Z_to_bv 64 (fst (obyte (mv_frame_end v) payload (mv_pc v)) mod 3)) (Z_to_bv 64 fv)
                         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x1f50))) fc None m2 (seg_rom psegsS))).
  { intros m2 s2w y10 y11 y12 ES2 V2 SS2 PB2 MU2 WM2 MI2. subst s2w.
    vat_open V2.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [vat_close; exact V2| exact SS2| exact PB2| exact MU2| exact WM2| exact MI2]. }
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
     
    zstep. cbn beta. rewrite <- ZB. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    first [rewrite mode_magic by lia| rewrite mode_magic2 by lia].
     
    zstep.
    eapply J; [| vat_close; exact V| exact SS| exact PB| exact MU| exact WM| exact MI].
    destruct FVR as [F0 F1]. assert (FV : fv = 0 \/ fv = 1) by lia. destruct FV as [-> | ->]; vm_compute; reflexivity.
  - br_f Br. clear Br.
    assert (OB : obyte (mv_frame_end v) payload (mv_pc v) = (0, mv_pc v))
      by (unfold obyte; destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [lia| reflexivity]).
    rewrite OB in J. cbn [fst snd] in J.
     
    zstep. zstep.
    change (Z_to_bv 64 0) with (Z_to_bv 64 (0 mod 3) : word).
    eapply J; [| | exact SS| exact PB| exact MU| exact WM| exact MI].
    + destruct FVR as [F0 F1]. assert (FV : fv = 0 \/ fv = 1) by lia. destruct FV as [-> | ->]; vm_compute; reflexivity.
    + replace (set_pc v (mv_pc v)) with v by (destruct v; reflexivity). vat_close. exact V.
Qed.

Definition S27_RA_U16A : Z := (addr! (AddrPS.f_dsl_step + 0x1f88)).
Definition S27_RA_U16B : Z := (addr! (AddrPS.f_dsl_step + 0x1f94)).

 
Lemma S27_ENTRY_eq : S_ARM_ENTRY 27 = S27_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 


 
Lemma s27_w2 : forall (Q : machine_state -> Prop) (sp vA p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C8 (Z_to_bv 64 n)] -> 0 <= p < 2^64 -> 0 <= n < 2^64 ->
   
  (forall y27 : word, p = 0 \/ n = 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (p <> 0 -> n <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_U16A) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 vA)
                          x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 (Z_to_bv 64 n) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SN PR NR KS KU. unfold S27_RA_HGET, S27_RA_U16A, S_DEPI, S_DSL_U16 in *.
   
  zstep. zstep. destruct (Z.eq_dec p 0) as [P0|PNZ].
  - br_f Br. clear Br.   zstep. apply KS. left; exact P0.
  - br_t Br. clear Br.  
    zstep. zstep. destruct (Z.eq_dec n 0) as [N0|NNZ].
    + br_f Br. clear Br.   zstep. apply KS. right; exact N0.
    + br_t Br. clear Br.  
      zstep. zstep. zstep. apply KU; [exact PNZ| exact NNZ].
Qed.

 
 
 
Lemma s27_w3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_U16B) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S27_RA_U16A) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S27_RA_U16A, S27_RA_U16B, S_DSL_U16 in *.
  zstep. zstep. zstep. exact K.
Qed.
