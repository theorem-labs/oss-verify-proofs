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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Lemma snez_int_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

Lemma sext_smallA : forall x, 0 <= x < 2^31 -> bv_swrap 32 (x + 0) = x.
Proof.
  intros x Hx. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31).
  change (bv_modulus 32) with (2^32). rewrite Z.mod_small by lia. lia.
Qed.

Definition A16_ENTRY : Z := (addr! (AddrA.f_target_run + 0xb24)).        
Definition A16_RET_WI : Z := (addr! (AddrA.f_target_run + 0xb30)).       
Definition A16_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0xb5c)).    
Definition A16_RET_SET : Z := (addr! (AddrA.f_target_run + 0xb74)).      
Definition A16_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0xb94)).     
Definition A16_RET_NM : Z := (addr! (AddrA.f_target_run + 0xba0)).       
Definition A16_SKIP : Z := (addr! (AddrA.f_target_run + 0x2ba0)).        
Definition A16_P524 : Z := AddrA.p_target_run__524.                      
Definition A_FMT_inf_setdictA : Z := AddrA.d___str__57.                  

Section Seg16.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

  


   
  Lemma sdA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A16_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_ENTRY, A16_RET_WI in *.
     
    zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma sdA_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A16_P524)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A16_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A16_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz D) (wz 32768) (wz 1)
                                 x14 x15 x16 x17 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DR S0 S1H CP CD RP RIMG KS KC.
    unfold A16_RET_WI, A16_SKIP, A16_RET_STAGE, A16_P524 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb30))) by (cbn; lia).
     
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. brF_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. exact (KC P1).
  Qed.

  

  Lemma sdA_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^31 -> 0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A16_P524)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A16_RET_SET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz D) (wz n) x13 x14 x15
                              x16 x17 (wz pv) (wz n) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_inflateSetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR DR S0 S1H CP CD RP RIMG K.
    unfold A16_RET_STAGE, A16_RET_SET, A16_P524 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb5c))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (sext_smallA n) by lia. exact K.
  Qed.

  

  Lemma sdA_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw nw opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_inf_setdictA) nw rcw
                              x14 x15 x16 x17 x18 nw rcw opw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 nw opw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_SET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_RET_SET, A16_RET_NOTE, A_FMT_inf_setdictA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb74))) by (cbn; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma sdA_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_RET_NOTE, A16_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb94))) by (cbn; lia).
     
    zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma sdA_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (shw opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 opw opw shw x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_T_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) opw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H C456 R456 K. unfold A16_RET_NM, A_T_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xba0))) by (cbn; lia).
     
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
       
      zstep. zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma sdA_skip : forall (RNG : footprint) (Q : machine_state -> Prop) (op B160 : Z) (shw : word) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AddrA.img_hi <= vA -> vA + VSIZE <= 2^64 -> VAT psegs m vA v -> vmc_wf v -> rng RNG vA VSIZE -> mem_inv psegs m ->
    0 <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
    rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (vA + 104))] ->
    rw_cells psegs m (S1 + 456) [C8 shw] ->
    rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
    rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 A_FNV_PRIME)] ->
    0 <= op < 256 -> mv_n_skip v + 1 < 2^64 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (acct_vmcA v op 2) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (tregs S1 vA x1 x3 x4 x5 x6 x7 x8 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 shw x23
                    (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (tregs S1 vA x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                                x24 x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL416 SL456 SL520 SL528 OB B3 K.
    unfold tregs in *. unfold VSIZE in *.
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_digest v WF) as R1. pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R4.
    unfold A16_SKIP, A_T_JOIN. vat_open V0. unfold A_FNV_PRIME in *.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End Seg16.
