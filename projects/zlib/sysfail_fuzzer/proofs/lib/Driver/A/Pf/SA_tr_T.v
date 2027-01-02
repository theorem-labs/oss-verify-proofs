(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SA_T_ENTRY : Z := (addr! (AddrAS.f_target_run + 0)).
Definition SA_T0_END : Z := (addr! (AddrAS.f_target_run + 0x48)).

 
Definition t0_wrSA (SPE : Z) : list (Z * Z) := [(SPE - SA_TR_FRAME, SPE)].

 
Lemma land_m32_u64A : forall x, 0 <= x < 2^64 -> Z.land x (2^64 - 32) = Z.land x (-32).
Proof.
  intros x H. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 64) as [L | G].
  - f_equal. change (2^64 - 32) with ((-32) mod 2^64). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite <- (Z.mod_small x (2^64)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section TrT0.
Context {rc : runConstT}.

 

Lemma SA_tr_T0 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE : Z)
    (w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SA_TR_FRAME <= SPE -> AddrAS.img_hi <= SPE - SA_TR_FRAME -> SPE <= 2^47 ->
  ExecF.rng RNG (SPE - SA_TR_FRAME) SA_TR_FRAME ->
  rw_cells psegsAS m (SPE - SA_TR_FRAME) [C8 w0] ->
  rw_cells psegsAS m (SPE - SA_TR_SAVES) (sa_saves_cells j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1) ->
  mem_inv psegsAS m ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SPE - SA_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAS m' (SPE - SA_TR_SAVES) (sa_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     munch (t0_wrSA SPE) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sa_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 (sa_tr_s1 SPE))
                x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_T0_END) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_ENTRY) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros S00 S0 S1B RFR C0 SAV MI K.
  pose proof (munch_refl (t0_wrSA SPE) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold t0_wrSA, SA_T_ENTRY, SA_T0_END, SA_TR_FRAME, SA_TR_SAVES, sa_saves_cells in *.
  replace (SPE - 512) with (SPE + -512) in * by lia.
  replace (SPE - 104) with (SPE + -104) in * by lia.
   
  zstep. zstep.
   
  do 13 zstep.
   
  zstep. zstep. zstep.
  match goal with |- context [Z.land (SPE + -512) ?c] =>
    replace (Z.land (SPE + -512) c) with (sa_tr_s1 SPE)
      by (unfold sa_tr_s1, SA_TR_FRAME; change c with (2^64 - 32); rewrite land_m32_u64A by lia; f_equal; lia)
  end.
  eapply K; eassumption.
Qed.
End TrT0.



Definition t0f_wrSA (SPE : Z) : list (Z * Z) :=
  [(SPE - SA_TR_FRAME, SPE - SA_TR_FRAME + 8); (SPE - SA_TR_SAVES, SPE)].

Section TrT0f.
Context {rc : runConstT}.

Lemma SA_tr_T0f : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE : Z)
    (w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SA_TR_FRAME <= SPE -> AddrAS.img_hi <= SPE - SA_TR_FRAME -> SPE <= 2^47 ->
  ExecF.rng RNG (SPE - SA_TR_FRAME) SA_TR_FRAME ->
  rw_cells psegsAS m (SPE - SA_TR_FRAME) [C8 w0] ->
  rw_cells psegsAS m (SPE - SA_TR_SAVES) (sa_saves_cells j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1) ->
  mem_inv psegsAS m ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SPE - SA_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAS m' (SPE - SA_TR_SAVES) (sa_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     munch (t0f_wrSA SPE) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sa_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 (sa_tr_s1 SPE))
                x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_T0_END) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_ENTRY) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros S00 S0 S1B RFR C0 SAV MI K.
  pose proof (munch_refl (t0f_wrSA SPE) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold t0f_wrSA, SA_T_ENTRY, SA_T0_END, SA_TR_FRAME, SA_TR_SAVES, sa_saves_cells in *.
  replace (SPE - 512) with (SPE + -512) in * by lia.
  replace (SPE - 104) with (SPE + -104) in * by lia.
  zstep. zstep.
  do 13 zstep.
  zstep. zstep. zstep.
  match goal with |- context [Z.land (SPE + -512) ?c] =>
    replace (Z.land (SPE + -512) c) with (sa_tr_s1 SPE)
      by (unfold sa_tr_s1, SA_TR_FRAME; change c with (2^64 - 32); rewrite land_m32_u64A by lia; f_equal; lia)
  end.
  eapply K; eassumption.
Qed.
End TrT0f.



Definition SA_T_SM_RA : Z := (addr! (AddrAS.f_target_run + 0x7c)).
Definition SA_SM5 : Z := (addr! (AddrAS.f___asan_stack_malloc_5 + 0)).

 
Lemma sa_tr_wordsT1 : AddrAS.p_target_run__54 + (-324) = SA_TR_SHB_GOT /\ AddrAS.p_target_run__58 + (-240) = SA_TR_UAR_GOT.
Proof. vm_compute. split; reflexivity. Qed.

 
Definition t1_wrSA (SP : Z) : list (Z * Z) := [(SP + 208, SP + 224)].

Section TrT1.
Context {rc : runConstT}.

 


Lemma SA_tr_T1 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP : Z)
    (j208 j216 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= SP -> SP + 224 <= 2^47 -> ExecF.rng RNG SP 224 ->
  rw_cells psegsAS m (SP + 208) [C8 j208; C8 j216] ->
  rw_cells psegsAS m SA_TR_UAR_GOT [C8 (Z_to_bv 64 A_UAR)] -> rw_cells psegsAS m A_UAR [C4 (Z_to_bv 64 1)] ->
  rw_cells psegsAS m SA_TR_SHB_GOT [C8 (Z_to_bv 64 A_SHVAR)] -> rw_cells psegsAS m A_SHVAR [C8 (Z_to_bv 64 SHB)] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SP + 208) [C8 x12; C8 x13] ->
     munch (t1_wrSA SP) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_SM_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 SA_TR_FKN) (Z_to_bv 64 A_SHVAR) (Z_to_bv 64 1) x13 x14 x15 x16 x17
                (Z_to_bv 64 SHB) x19 x20 x11 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_SM5) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T0_END) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros S0 S1B RS SL1 G1 FL G2 SB MI RIMG K.
  pose proof sa_tr_wordsT1 as (W1 & W2).
  pose proof (munch_refl (t1_wrSA SP) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold t1_wrSA, SA_T0_END, SA_T_SM_RA, SA_SM5, SA_TR_UAR_GOT, SA_TR_SHB_GOT, A_UAR, A_SHVAR, SA_TR_FKN in *.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  zstep. rewrite (sx32_small 1) by lia.
  zstep. zstep.
   
  zstep. brF_f Br. clear Br.
  zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT1.



Definition SA_T_SHL : Z := (addr! (AddrAS.f_target_run + 0xe0)).

 
Lemma sa_tr_wordsT2 : AddrAS.p_target_run__b4 + 1226 = SA_TR_DESC /\ AddrAS.p_target_run__b8 + (-184) = SA_TARGET_RUN.
Proof. vm_compute. split; reflexivity. Qed.

 
Definition t2_wrSA (SP FB : Z) : list (Z * Z) := [(SP + 376, SP + 384); (FB, FB + 24)].

Section TrT2.
Context {rc : runConstT}.

 


Lemma SA_tr_T2 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP FB : Z)
    (jfr h0 h1 h2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= SP -> SP + 384 <= 2^47 -> ExecF.rng RNG SP 384 ->
  AddrAS.img_hi <= FB -> FB + 24 <= 2^47 -> ExecF.rng RNG FB 24 ->
  (FB + 24 <= SP + 376 \/ SP + 384 <= FB) ->
  rw_cells psegsAS m (SP + 376) [C8 jfr] ->
  rw_cells psegsAS m FB [C8 h0; C8 h1; C8 h2] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SP + 376) [C8 (Z_to_bv 64 FB)] ->
     rw_cells psegsAS m' FB sa_tr_fkhdr_cells ->
     munch (t2_wrSA SP FB) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (-15)) (Z_to_bv 64 SA_TR_DESC) (Z_to_bv 64 SA_TARGET_RUN) x13 x14 x15 x16 x17
                (Z_to_bv 64 SHB) x19 x20 x21 (Z_to_bv 64 FB) (Z_to_bv 64 (shadow_of FB)) x24 x25 (Z_to_bv 64 FB) x27
                x28 x29 x30 x31)
           F (Z_to_bv 64 SA_T_SHL) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 FB) x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 SHB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_SM_RA) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros S0 S1B RS F0 F1B RF D1 SL HD MI RIMG K.
  pose proof sa_tr_wordsT2 as (W3 & W4).
  pose proof (munch_refl (t2_wrSA SP FB) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (FNZ : FB <> 0) by lia.
  unfold t2_wrSA, SA_T_SM_RA, SA_T_SHL, sa_tr_fkhdr_cells, SA_DS_MAGIC, SA_TR_DESC, SA_TARGET_RUN, shadow_of, SHB in *.
   
  zstep. zstep. zstep.
  zstep. brF_t Br. clear Br.
   
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
  zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT2.



Definition SA_T_F8_RA : Z := (addr! (AddrAS.f_target_run + 0x100)).
Definition SA_SET_F8 : Z := (addr! (AddrAS.f___asan_set_shadow_f8 + 0)).

 
Lemma byte_m15SA : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))) = Z_to_bv 8 (-15).
Proof. apply bv_eq. reflexivity. Qed.

 
Local Ltac sb_doneSA k v SH :=
  let SHn := fresh "SHn" in
  let HSt := fresh "HSt" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAS _ _ _ k _
                (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v)))) SH eq_refl eq_refl I) as SHn;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAS _ _ _ k _ 1%nat SH eq_refl eq_refl) as HSt;
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 v)) in SHn;
  let z := eval compute in (Z.of_nat k) in change (Z.of_nat k) with z in *;
  clear SH; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in SHn; rename SHn into SH.

Section TrT3.
Context {rc : runConstT}.

 

Lemma SA_tr_T3 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (b0 b1 b2 b3 : bv 8) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= SF -> SF + 4 <= 2^47 ->
  rw_cells psegsAS m SF [C1 b0; C1 b1; C1 b2; C1 b3] ->
  mem_inv psegsAS m -> ExecF.rng RNG SF 4 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' SF sa_tr_sh_hd_cells ->
     munch [(SF, SF + 4)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_F8_RA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SF + 4)) (Z_to_bv 64 81) x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 (Z_to_bv 64 (SF + 4)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_SET_F8) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-15)) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_SHL) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SA_T_F8_RA, SA_SET_F8, SA_T_SHL, sa_tr_sh_hd_cells, sa_tr_sh_hd in *. cbn [repeat map] in K.
  rewrite <- byte_m15SA in K.
  pose proof (munch_refl [(SF, SF + 4)] m) as MU2. pose proof (wmono_refl psegsAS m) as WM2.
   
  zstep. sb_doneSA 0%nat (-15) SH.
  zstep. sb_doneSA 1%nat (-15) SH.
  zstep. sb_doneSA 2%nat (-15) SH.
  zstep. sb_doneSA 3%nat (-15) SH.
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT3.
 
Definition SA_T_00_RA : Z := (addr! (AddrAS.f_target_run + 0x1f4)).
Definition SA_T4_MID : Z := (addr! (AddrAS.f_target_run + 0x17c)).
Definition SA_SET_00 : Z := (addr! (AddrAS.f___asan_set_shadow_00 + 0)).

 
Lemma byte_m14SA : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))) = Z_to_bv 8 (-14).
Proof. apply bv_eq. reflexivity. Qed.
Lemma byte_m8SA : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))) = Z_to_bv 8 (-8).
Proof. apply bv_eq. reflexivity. Qed.
Lemma byte_m13SA : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-13))) = Z_to_bv 8 (-13).
Proof. apply bv_eq. reflexivity. Qed.

 
Local Ltac sb_atSA k v SH B A :=
  let SHn := fresh "SHn" in
  let HSt := fresh "HSt" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAS _ _ _ k _
                (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v)))) SH eq_refl eq_refl I) as SHn;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAS _ _ _ k _ 1%nat SH eq_refl eq_refl) as HSt;
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 v)) in SHn;
  let z := eval compute in (Z.of_nat k) in
  (change (Z.of_nat k) with z in *; replace (B + z) with A in * by lia);
  clear SH; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in SHn; rename SHn into SH.

Section TrT4.
Context {rc : runConstT}.

 

Lemma SA_tr_T4a : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= SF -> SF + 140 <= 2^47 ->
  rw_cells psegsAS m (SF + 85)
    [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7; C1 c8; C1 c9; C1 c10; C1 c11; C1 c12; C1 c13; C1 c14; C1 c15; C1 c16; C1 c17; C1 c18; C1 c19; C1 c20; C1 c21; C1 c22; C1 c23; C1 c24; C1 c25; C1 c26; C1 c27; C1 c28; C1 c29; C1 c30; C1 c31; C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
  mem_inv psegsAS m -> ExecF.rng RNG (SF + 85) 55 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SF + 85)
       [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c24; C1 c25; C1 c26; C1 c27; C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
     munch [(SF + 85, SF + 140)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-13)) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 (Z_to_bv 64 (SF + 4)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_T4_MID) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 (Z_to_bv 64 (SF + 4)) x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_F8_RA) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SA_T4_MID, SA_T_F8_RA in *.
  pose proof (munch_refl [(SF + 85, SF + 140)] m) as MU2. pose proof (wmono_refl psegsAS m) as WM2.
  zstep. zstep. zstep.
  zstep. sb_atSA 4%nat (-14) SH (SF + 85) (SF + 89).
  zstep. sb_atSA 5%nat (-14) SH (SF + 85) (SF + 90).
  zstep. sb_atSA 6%nat (-14) SH (SF + 85) (SF + 91).
  zstep. sb_atSA 7%nat (-14) SH (SF + 85) (SF + 92).
  zstep. sb_atSA 0%nat (-14) SH (SF + 85) (SF + 85).
  zstep. sb_atSA 1%nat (-14) SH (SF + 85) (SF + 86).
  zstep. sb_atSA 2%nat (-14) SH (SF + 85) (SF + 87).
  zstep. sb_atSA 3%nat (-14) SH (SF + 85) (SF + 88).
  zstep. sb_atSA 12%nat (-14) SH (SF + 85) (SF + 97).
  zstep. sb_atSA 13%nat (-14) SH (SF + 85) (SF + 98).
  zstep. sb_atSA 14%nat (-14) SH (SF + 85) (SF + 99).
  zstep. sb_atSA 15%nat (-14) SH (SF + 85) (SF + 100).
  zstep. sb_atSA 8%nat (-14) SH (SF + 85) (SF + 93).
  zstep. sb_atSA 9%nat (-14) SH (SF + 85) (SF + 94).
  zstep. sb_atSA 10%nat (-14) SH (SF + 85) (SF + 95).
  zstep. sb_atSA 11%nat (-14) SH (SF + 85) (SF + 96).
  zstep. sb_atSA 20%nat (-8) SH (SF + 85) (SF + 105).
  zstep. sb_atSA 21%nat (-8) SH (SF + 85) (SF + 106).
  zstep. sb_atSA 22%nat (-8) SH (SF + 85) (SF + 107).
  zstep. sb_atSA 23%nat (-8) SH (SF + 85) (SF + 108).
  zstep. sb_atSA 16%nat (-14) SH (SF + 85) (SF + 101).
  zstep. sb_atSA 17%nat (-8) SH (SF + 85) (SF + 102).
  zstep. sb_atSA 18%nat (-8) SH (SF + 85) (SF + 103).
  zstep. sb_atSA 19%nat (-8) SH (SF + 85) (SF + 104).
  zstep. sb_atSA 28%nat (-8) SH (SF + 85) (SF + 113).
  zstep. sb_atSA 29%nat (-8) SH (SF + 85) (SF + 114).
  zstep. sb_atSA 30%nat (-8) SH (SF + 85) (SF + 115).
  zstep. sb_atSA 31%nat (-8) SH (SF + 85) (SF + 116).
  eapply K; eassumption.
Qed.

 
Lemma SA_tr_T4b : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= SF -> SF + 140 <= 2^47 ->
  rw_cells psegsAS m (SF + 85)
    [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c24; C1 c25; C1 c26; C1 c27; C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))); C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
  mem_inv psegsAS m -> ExecF.rng RNG (SF + 85) 55 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SF + 85) (sa_tr_sh_tl_cells) ->
     munch [(SF + 85, SF + 140)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_00_RA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SF + 4)) (Z_to_bv 64 81) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 (Z_to_bv 64 (SF + 4)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_SET_00) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-13)) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) x24 (Z_to_bv 64 (SF + 4)) x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T4_MID) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  unfold SA_T_00_RA, SA_SET_00, SA_T4_MID, sa_tr_sh_tl_cells, sa_tr_sh_tl in *. cbn [repeat map app] in K.
  rewrite <- byte_m14SA, <- byte_m8SA, <- byte_m13SA in K.
  pose proof (munch_refl [(SF + 85, SF + 140)] m) as MU2. pose proof (wmono_refl psegsAS m) as WM2.
  zstep. sb_atSA 24%nat (-8) SH (SF + 85) (SF + 109).
  zstep. sb_atSA 25%nat (-8) SH (SF + 85) (SF + 110).
  zstep. sb_atSA 26%nat (-8) SH (SF + 85) (SF + 111).
  zstep. sb_atSA 27%nat (-8) SH (SF + 85) (SF + 112).
  zstep. sb_atSA 36%nat (-8) SH (SF + 85) (SF + 121).
  zstep. sb_atSA 37%nat (-8) SH (SF + 85) (SF + 122).
  zstep. sb_atSA 38%nat (-8) SH (SF + 85) (SF + 123).
  zstep. sb_atSA 39%nat (-8) SH (SF + 85) (SF + 124).
  zstep. sb_atSA 32%nat (-8) SH (SF + 85) (SF + 117).
  zstep. sb_atSA 33%nat (-8) SH (SF + 85) (SF + 118).
  zstep. sb_atSA 34%nat (-8) SH (SF + 85) (SF + 119).
  zstep. sb_atSA 35%nat (-8) SH (SF + 85) (SF + 120).
  zstep. sb_atSA 44%nat (-8) SH (SF + 85) (SF + 129).
  zstep. sb_atSA 45%nat (-8) SH (SF + 85) (SF + 130).
  zstep. sb_atSA 46%nat (-8) SH (SF + 85) (SF + 131).
  zstep. sb_atSA 47%nat (-13) SH (SF + 85) (SF + 132).
  zstep. sb_atSA 40%nat (-8) SH (SF + 85) (SF + 125).
  zstep. sb_atSA 41%nat (-8) SH (SF + 85) (SF + 126).
  zstep. sb_atSA 42%nat (-8) SH (SF + 85) (SF + 127).
  zstep. sb_atSA 43%nat (-8) SH (SF + 85) (SF + 128).
  zstep. sb_atSA 48%nat (-13) SH (SF + 85) (SF + 133).
  zstep. sb_atSA 49%nat (-13) SH (SF + 85) (SF + 134).
  zstep. sb_atSA 50%nat (-13) SH (SF + 85) (SF + 135).
  zstep. sb_atSA 51%nat (-13) SH (SF + 85) (SF + 136).
  zstep. sb_atSA 52%nat (-13) SH (SF + 85) (SF + 137).
  zstep. sb_atSA 53%nat (-13) SH (SF + 85) (SF + 138).
  zstep. sb_atSA 54%nat (-13) SH (SF + 85) (SF + 139).
  zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
End TrT4.



Definition SA_T_AE_RA : Z := (addr! (AddrAS.f_target_run + 0x284)).
Definition SA_AE : Z := (addr! (AddrAS.f_tramp_alloc_extend + 0)).

 
Lemma sa_tr_wordsT5 : AddrAS.p_target_run__1f4 + 1276 = SA_RNG_XOR_A.
Proof. vm_compute. reflexivity. Qed.

 
Definition t5_wrSA (SP : Z) : list (Z * Z) :=
  [(SP + 64, SP + 72); (SP + 80, SP + 88); (SP + 192, SP + 200); (SP + 224, SP + 232)].

 
Local Ltac brc_f := lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (if ?c then ?x else ?y) _ _ _ _) =>
      replace (if c then x else y) with y by reflexivity end.
Local Ltac brc_t := lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ (if ?c then ?x else ?y) _ _ _ _) =>
      replace (if c then x else y) with x by reflexivity end.

Section TrT5.
Context {rc : runConstT}.

 




Lemma SA_tr_T5 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP cfgA Lc : Z)
    (j64 j80 j192 j224 : word) (c0 c1 : bv 8) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= cfgA -> cfgA + 2 <= 2^47 -> 0 <= Lc <= 2^26 ->
  (cfgA + 2 <= SP \/ SP + 232 <= cfgA) ->
  (shadow_of cfgA + 1 <= SP \/ SP + 232 <= shadow_of cfgA) ->
  (shadow_of (cfgA + 1) + 1 <= SP \/ SP + 232 <= shadow_of (cfgA + 1)) ->
  AddrAS.img_hi <= SP -> SP + 232 <= 2^47 ->
  rw_cells psegsAS m (SP + 64) [C8 j64] -> rw_cells psegsAS m (SP + 80) [C8 j80] ->
  rw_cells psegsAS m (SP + 192) [C8 j192] -> rw_cells psegsAS m (SP + 224) [C8 j224] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m cfgA [C1 c0; C1 c1] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m (shadow_of cfgA) [C1 (Z_to_bv 8 0)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m (shadow_of (cfgA + 1)) [C1 (Z_to_bv 8 0)] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG SP 232 -> ExecF.rng RNG cfgA 2 ->
  ExecF.rng RNG (shadow_of cfgA) 1 -> ExecF.rng RNG (shadow_of (cfgA + 1)) 1 ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte) (a2' s4' v224 : word),
     rw_cells psegsAS m' (SP + 64) [C8 x25] -> rw_cells psegsAS m' (SP + 80) [C8 x22] ->
     rw_cells psegsAS m' (SP + 192) [C8 (Z_to_bv 64 cfgA)] -> rw_cells psegsAS m' (SP + 224) [C8 v224] ->
     v224 = Z_to_bv 64 (if Lc <? 2 then SA_RNG_XOR else Z.lxor (bv_unsigned c1) SA_RNG_XOR) ->
     s4' = Z_to_bv 64 (Z.shiftr (if Lc =? 0 then 0 else bv_unsigned c0) 2) ->
     munch (t5_wrSA SP) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_AE_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (if Lc <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2)) a2'
                x13 x14 x15 x16 x17
                (Z_to_bv 64 SHB) (Z_to_bv 64 (if Lc =? 0 then 0 else bv_unsigned c0)) s4' (Z_to_bv 64 Lc) x22
                x23 (Z_to_bv 64 cfgA) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_AE) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 SHB) x19 x20 (Z_to_bv 64 Lc) x22 x23 (Z_to_bv 64 cfgA) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_00_RA) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros C0 CB47 LC DCF DS0 DS1 S0 S1B SL64 SL80 SL192 SL224 CB SH0 SH1 MI RS RC RSH0 RSH1 RIMG K.
  pose proof sa_tr_wordsT5 as W0.
  pose proof (munch_refl (t5_wrSA SP) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold t5_wrSA, SA_T_00_RA, SA_RNG_XOR_A in *. unfold SA_T_AE_RA, SA_AE in K.
  unfold shadow_of in DS0, DS1, SH0, SH1, RSH0, RSH1.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec Lc 0) as [E0|N0].
  -  
    brF_t K0. clear K0. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t K1. clear K1.
    zstep. zstep. zstep.
    subst Lc. eapply K; try eassumption; reflexivity.
  - brF_f K0. clear K0.
     
    zstep. zstep.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAS _ _ _ 0%nat _ SH0 eq_refl) as RD0.
    cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD0. rewrite Z.add_0_r in RD0.
    zstep. zstep. first [brF_t K2; clear K2 | brc_t].
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAS _ _ _ 0%nat _ CB eq_refl) as RD1.
    cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD1. rewrite Z.add_0_r in RD1.
    zstep. zstep. zstep.
    destruct (Z.eq_dec Lc 1) as [E1|N1].
    + brF_t K3. clear K3. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
      zstep. zstep. zstep. zstep. zstep. zstep. brF_t K4. clear K4.
      zstep. zstep. zstep.
      subst Lc. eapply K; try eassumption; reflexivity.
    + brF_f K3. clear K3.
       
      zstep. zstep. zstep.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAS _ _ _ 0%nat _ SH1 eq_refl) as RD2.
      cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD2. rewrite Z.add_0_r in RD2.
      zstep. zstep. first [brF_t K5; clear K5 | brc_t].
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells_read psegsAS _ _ _ 1%nat _ CB eq_refl) as RD3.
      cbn [csize cbytes Z.of_nat Pos.of_succ_nat] in RD3.
      zstep. clear CB SH0 SH1 RC RSH0 RSH1 DCF DS0 DS1.
      zstep. zstep. zstep. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec Lc 2) as [E2|N2].
      * brF_t K6. clear K6.
        zstep. zstep. zstep.
        subst Lc. eapply K; try eassumption; reflexivity.
      * brF_f K6. clear K6.
         
        zstep. zstep. zstep. zstep.
        rewrite (proj2 (Z.eqb_neq Lc 0) N0), (proj2 (Z.ltb_ge Lc 3) ltac:(lia)), (proj2 (Z.ltb_ge Lc 2) ltac:(lia)) in K.
        eapply K; try eassumption; reflexivity.
Qed.
End TrT5.



Definition SA_T6_MID : Z := (addr! (AddrAS.f_target_run + 0x2b4)).

 
Lemma sa_tr_wordsT6 :
  AddrAS.p_target_run__284 + (-1252) = AddrAS.d_dsl_alloc_armed /\
  AddrAS.p_target_run__2a8 + (-1256) = AddrAS.d_fa_ready /\
  AddrAS.p_target_run__308 + 1080 = SA_FNV_BASIS_A /\
  AddrAS.p_target_run__324 + (-1348) = SA_IHDR /\
  AddrAS.p_target_run__334 + (-1140) = SA_FMT_SHORT /\
  AddrAS.p_target_run__338 + (-1080) = SA_FMT_ALLOCS /\
  AddrAS.p_target_run__33c + 836 = SA_FMT_UNKNOWN /\
  AddrAS.p_target_run__340 + (-1676) = SA_VOP_TABLE.
Proof. vm_compute. repeat split. Qed.

 
Definition t6_wrSA (SP : Z) : list (Z * Z) :=
  [(SP + 40, SP + 352); (AddrAS.d_dsl_alloc_armed, AddrAS.d_dsl_alloc_armed + 1);
   (AddrAS.d_fa_ready, AddrAS.d_fa_ready + 1)].



Definition t6_slotsSA (Fk X Lc : Z) (q56 q64 q80 q192 q208 q216 q224 q320 : word) : list cell :=
  [C8 (Z_to_bv 64 (Fk + 128)); C8 (Z_to_bv 64 (Fk + 112)); C8 q56; C8 q64; C8 (Z_to_bv 64 Fk); C8 q80;
   C8 (Z_to_bv 64 SA_FMT_UNKNOWN); C8 (Z_to_bv 64 SA_VOP_TABLE); C8 (Z_to_bv 64 SA_FMT_ALLOCS); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 SA_ZSZ_A); C8 (Z_to_bv 64 SA_ZSZ_B); C8 (Z_to_bv 64 (Fk + 48));
   C8 (Z_to_bv 64 SA_ZCAP_B); C8 (Z_to_bv 64 SA_ZCAP_A); C8 (Z_to_bv 64 SA_IHDR);
   C8 (Z_to_bv 64 (Z.shiftl 1024 (Z.land (Z.shiftr X 2) 6 mod 64))); C8 (Z_to_bv 64 (Z.land (Z.shiftr X 2) 1));
   C8 (Z_to_bv 64 (Z.land X 3 + 1));
   C8 q192; C8 (Z_to_bv 64 Lc); C8 q208; C8 q216; C8 q224; C8 (Z_to_bv 64 (Z.land X 3));
   C8 (Z_to_bv 64 (Fk + 136)); C8 (Z_to_bv 64 (Fk + 120)); C8 (Z_to_bv 64 (Fk + 816)); C8 (Z_to_bv 64 SA_FMT_SHORT);
   C8 (Z_to_bv 64 SA_SCW_BASE); C8 (Z_to_bv 64 SA_SCD_BASE); C8 (Z_to_bv 64 SA_SCO_BASE); C8 (Z_to_bv 64 SA_SCI_BASE);
   C8 (Z_to_bv 64 SA_ZCAP_C); C8 (Z_to_bv 64 SA_ZSZ_C); C8 q320;
   C8 (Z_to_bv 64 (Fk + 208)); C8 (Z_to_bv 64 SA_ZCAP_CMP); C8 (Z_to_bv 64 SA_FNV_PRIME)].

Section TrT6.
Context {rc : runConstT}.

 
Lemma SA_tr_T6b : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP Fk X Lc : Z)
    (q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224
     q240 q248 q256 q264 q272 q280 q288 q296 q304 q312 q320 q328 q336 q344 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x22 x23 x24 x27 x28 x29 x30 x31 : word),
  0 <= X < 256 -> AddrAS.img_hi <= SP -> SP + 352 <= 2^47 -> ExecF.rng RNG SP 352 ->
  rw_cells psegsAS m (SP + 40)
    [C8 q40; C8 q48; C8 q56; C8 q64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120; C8 q128; C8 q136;
     C8 q144; C8 q152; C8 q160; C8 q168; C8 q176; C8 q184; C8 q192; C8 q200; C8 q208; C8 q216; C8 q224;
     C8 (Z_to_bv 64 (Z.land X 3)); C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280; C8 q288; C8 q296; C8 q304;
     C8 q312; C8 q320; C8 q328; C8 q336; C8 q344] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' : word),
     rw_cells psegsAS m' (SP + 40) (t6_slotsSA Fk X Lc q56 q64 q80 q192 q208 q216 q224 q320) ->
     munch [(SP + 40, SP + 352)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 t0' t1' t2' x8 (Z_to_bv 64 SP) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                x18 (Z_to_bv 64 X) s4' (Z_to_bv 64 Lc) (Z_to_bv 64 SA_FNV_BASIS) x23 (Z_to_bv 64 (Fk + 608))
                (Z_to_bv 64 (Fk + 32)) (Z_to_bv 64 (Fk + 224)) (Z_to_bv 64 1) t3' t4' t5' x31)
           F (Z_to_bv 64 SA_REPEAT_HEAD) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 (Z_to_bv 64 (Z.land (Z.shiftr X 2) 6))
             (Z_to_bv 64 1024) x13 x14 x15 x16 x17
             x18 (Z_to_bv 64 X) (Z_to_bv 64 (Z.shiftr X 2)) (Z_to_bv 64 Lc) x22 x23 x24 (Z_to_bv 64 (Fk + 32))
             (Z_to_bv 64 Fk) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T6_MID) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros X0 S0 S1B RS FRM MI RIMG K.
  pose proof sa_tr_wordsT6 as (_ & _ & W3 & W4 & W5 & W6 & W7 & W8).
  pose proof (munch_refl [(SP + 40, SP + 352)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold t6_slotsSA, SA_T6_MID, SA_REPEAT_HEAD, SA_FNV_BASIS_A, SA_FNV_BASIS, SA_IHDR, SA_FMT_SHORT, SA_FMT_ALLOCS,
    SA_FMT_UNKNOWN, SA_VOP_TABLE, SA_SCW_BASE, SA_SCD_BASE, SA_SCO_BASE, SA_SCI_BASE, SA_ZSZ_A, SA_ZSZ_B, SA_ZSZ_C,
    SA_ZCAP_A, SA_ZCAP_B, SA_ZCAP_C, SA_ZCAP_CMP, SA_FNV_PRIME in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep.
  eapply K; eassumption.
Qed.

 
Lemma SA_tr_T6 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP Fk X Lc : Z)
    (q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224
     q232 q240 q248 q256 q264 q272 q280 q288 q296 q304 q312 q320 q328 q336 q344 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    (armed far : bv 8),
  0 <= X < 256 -> AddrAS.img_hi <= SP -> SP + 352 <= 2^47 -> ExecF.rng RNG SP 352 ->
  rw_cells psegsAS m (SP + 40)
    [C8 q40; C8 q48; C8 q56; C8 q64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120; C8 q128; C8 q136;
     C8 q144; C8 q152; C8 q160; C8 q168; C8 q176; C8 q184; C8 q192; C8 q200; C8 q208; C8 q216; C8 q224;
     C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280; C8 q288; C8 q296; C8 q304;
     C8 q312; C8 q320; C8 q328; C8 q336; C8 q344] ->
  rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 armed] -> rw_cells psegsAS m AddrAS.d_fa_ready [C1 far] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' : word),
     rw_cells psegsAS m' (SP + 40) (t6_slotsSA Fk X Lc q56 q64 q80 q192 q208 q216 q224 q320) ->
     rw_cells psegsAS m' AddrAS.d_dsl_alloc_armed [C1 (if bv_unsigned armed =? 0 then armed else Z_to_bv 8 0)] ->
     rw_cells psegsAS m' AddrAS.d_fa_ready [C1 (if bv_unsigned armed =? 0 then far else Z_to_bv 8 1)] ->
     munch (t6_wrSA SP) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 t0' t1' t2' x8 (Z_to_bv 64 SP) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                x18 (Z_to_bv 64 X) s4' (Z_to_bv 64 Lc) (Z_to_bv 64 SA_FNV_BASIS) x23 (Z_to_bv 64 (Fk + 608))
                (Z_to_bv 64 (Fk + 32)) (Z_to_bv 64 (Fk + 224)) (Z_to_bv 64 1) t3' t4' t5' x31)
           F (Z_to_bv 64 SA_REPEAT_HEAD) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (Z_to_bv 64 X) (Z_to_bv 64 (Z.shiftr X 2)) (Z_to_bv 64 Lc) x22 x23 x24 x25 (Z_to_bv 64 Fk)
             x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_AE_RA) fc None m (seg_rom psegsAS)).
Proof.
  intros until far. intros X0 S0 S1B RS FRM AR FA MI RIMG K.
  pose proof sa_tr_wordsT6 as (W1 & W2 & _).
  unfold SA_T_AE_RA, t6_wrSA in *.
  pose proof (munch_refl [(SP + 40, SP + 352); (AddrAS.d_dsl_alloc_armed, AddrAS.d_dsl_alloc_armed + 1);
                          (AddrAS.d_fa_ready, AddrAS.d_fa_ready + 1)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
   
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_read psegsAS _ _ _ 0%nat _ AR eq_refl) as RDA.
  cbn [csize cbytes Z.of_nat] in RDA. rewrite Z.add_0_r in RDA.
  zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (bv_unsigned armed) 0) as [A0|A1].
  -  
    brF_t K0. clear K0.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => change pc with SA_T6_MID end.
    eapply (SA_tr_T6b RNG Q SP Fk X Lc); [exact X0| exact S0| exact S1B| exact RS| exact FRM| exact MI| exact RIMG| ].
    clear FRM MI. intros m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' FRM MU2 WM2 MI.
    pose proof (rw_cells_transport psegsAS _ _ _ _ _ AR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as AR'. clear AR. rename AR' into AR.
    pose proof (rw_cells_transport psegsAS _ _ _ _ _ FA MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA'. clear FA. rename FA' into FA.
    assert (SUB : sub_fp [(SP + 40, SP + 352)]
                    [(SP + 40, SP + 352); (AddrAS.d_dsl_alloc_armed, AddrAS.d_dsl_alloc_armed + 1);
                     (AddrAS.d_fa_ready, AddrAS.d_fa_ready + 1)])
      by (intros ?x (Hx & _); split; [exact Hx| exact I]).
    pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MU2)) as MUn. clear MU SUB. rename MUn into MU.
    pose proof (wmono_trans psegsAS _ _ _ WM WM2) as WMn. clear WM. rename WMn into WM.
    rewrite (proj2 (Z.eqb_eq _ 0) A0) in K.
    eapply K; [exact FRM| exact AR| exact FA| exact MU| exact WM| exact MI].
  -  
    brF_f K0. clear K0.
    zstep.
    lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAS _ _ _ 0%nat _ (C1 (Z_to_bv 8 0)) AR eq_refl eq_refl I) as Hn;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAS _ _ _ 0%nat _ 1%nat AR eq_refl eq_refl) as HSt;
      change (Z.of_nat 0%nat) with 0 in *; change (cbytes (C1 (Z_to_bv 8 0))) with bs in Hn;
      clear AR; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in Hn; rename Hn into AR
    | _ => idtac
    end.
     
    zstep. zstep.
    zstep.
    lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAS _ _ _ 0%nat _ (C1 (Z_to_bv 8 1)) FA eq_refl eq_refl I) as Hn;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAS _ _ _ 0%nat _ 1%nat FA eq_refl eq_refl) as HSt;
      change (Z.of_nat 0%nat) with 0 in *; change (cbytes (C1 (Z_to_bv 8 1))) with bs in Hn;
      clear FA; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in Hn; rename Hn into FA
    | _ => idtac
    end.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => change pc with SA_T6_MID end.
    eapply (SA_tr_T6b RNG Q SP Fk X Lc); [exact X0| exact S0| exact S1B| exact RS| exact FRM| exact MI| exact RIMG| ].
    clear FRM MI. intros m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s4' t3' t4' t5' FRM MU2 WM2 MI.
    pose proof (rw_cells_transport psegsAS _ _ _ _ _ AR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as AR'. clear AR. rename AR' into AR.
    pose proof (rw_cells_transport psegsAS _ _ _ _ _ FA MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA'. clear FA. rename FA' into FA.
    assert (SUB : sub_fp [(SP + 40, SP + 352)]
                    [(SP + 40, SP + 352); (AddrAS.d_dsl_alloc_armed, AddrAS.d_dsl_alloc_armed + 1);
                     (AddrAS.d_fa_ready, AddrAS.d_fa_ready + 1)])
      by (intros ?x (Hx & _); split; [exact Hx| exact I]).
    pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MU2)) as MUn. clear MU SUB. rename MUn into MU.
    pose proof (wmono_trans psegsAS _ _ _ WM WM2) as WMn. clear WM. rename WMn into WM.
    rewrite (proj2 (Z.eqb_neq _ 0) A1) in K.
    eapply K; [exact FRM| exact AR| exact FA| exact MU| exact WM| exact MI].
Qed.
End TrT6.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a AsanSetShF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKeepKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.



Section TrCalls.
Context {rc : runConstT}.

 
Lemma SA_tr_F8call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop)
    (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (dst n : Z),
  0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m dst n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> ExecF.rng RNG dst n ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(dst, dst + n)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m' dst (dst + n)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0xf8) ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_F8_RA) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 dst) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           FR (Z_to_bv 64 SA_T_F8_RA) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR (Z_to_bv 64 SA_T_F8_RA) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 SA_SET_F8) fc None m (seg_rom psegsAS)).
Proof.
  intros until n. intros D0 N0 DN MP RT MI RIMG RD K.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.setshA_spec _ _
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanSetShF6a.set_shadow_f8_run6aF
              RNG (Z_to_bv 64 SA_T_F8_RA) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m dst n);
      [exact D0| exact N0| exact DN| exact MP| exact RT| exact MI| reflexivity| reflexivity| exact RIMG| exact RD]. }
  intros ms P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.setshA_post in P.
  destruct P as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM
                 & MI' & FIL).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SA_T_F8_RA); [| unfold SA_T_F8_RA; lia| reflexivity].
  eapply K; eassumption.
Qed.

 
Lemma SA_tr_00call : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop)
    (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (dst n : Z),
  0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m dst n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.rt_real_memset m ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> ExecF.rng RNG dst n ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(dst, dst + n)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m' dst (dst + n)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_00_RA) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 dst) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           FR (Z_to_bv 64 SA_T_00_RA) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR (Z_to_bv 64 SA_T_00_RA) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 SA_SET_00) fc None m (seg_rom psegsAS)).
Proof.
  intros until n. intros D0 N0 DN MP RT MI RIMG RD K.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.setshA_spec _ _
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanSetShF6a.set_shadow_00_run6aF
              RNG (Z_to_bv 64 SA_T_00_RA) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m dst n);
      [exact D0| exact N0| exact DN| exact MP| exact RT| exact MI| reflexivity| reflexivity| exact RIMG| exact RD]. }
  intros ms P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKeepKitSA.setshA_post in P.
  destruct P as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM
                 & MI' & FIL).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SA_T_00_RA); [| unfold SA_T_00_RA; lia| reflexivity].
  eapply K; eassumption.
Qed.
End TrCalls.
