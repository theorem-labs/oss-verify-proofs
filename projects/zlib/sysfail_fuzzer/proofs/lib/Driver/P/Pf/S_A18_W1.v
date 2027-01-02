(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S18_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x12d8)).
Definition S18_RA_WI : Z := (addr! (AddrPS.f_dsl_step + 0x12e8)).
Definition S18_RA_ZH : Z := (addr! (AddrPS.f_dsl_step + 0x1304)).
Definition S18_RA_U1 : Z := (addr! (AddrPS.f_dsl_step + 0x1318)).
Definition S18_RA_U2 : Z := (addr! (AddrPS.f_dsl_step + 0x1344)).

Lemma S18_ENTRY_eq : S_ARM_ENTRY 18 = S18_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma s18_w0 : forall (Q : machine_state -> Prop) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C8 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C8 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 120)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_WI) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (sp + 112)) x12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_want_inf) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HN MI K. unfold S18_ENTRY, S18_RA_WI in *.
  pose proof (munch_refl [(sp + 112, sp + 120)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep.
  eapply K; [exact HN| exact MU| exact WM| exact MI].
Qed.

Lemma s18_w1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_ZH) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                          x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_WI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KZ. unfold S18_RA_WI, S18_RA_ZH, S_DEPI in *.
   
  zstep. zstep. destruct (Z.eq_dec pv 0) as [P0|PNZ].
  - br_f Br. clear Br.   zstep. apply KS. exact P0.
  - br_t Br. clear Br.  
    zstep. zstep. zstep. zstep. apply KZ. exact PNZ.
Qed.

Lemma s18_w2 : forall (Q : machine_state -> Prop) (hv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hv < 2^64 ->
  (hv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (hv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_U1) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 hv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_ZH) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HVR KS KU. unfold S18_RA_ZH, S18_RA_U1, S_DEPI, S_DSL_U16 in *.
   
  zstep. destruct (Z.eq_dec hv 0) as [H0|HNZ].
  - br_f Br. clear Br.   zstep. apply KS. exact H0.
  - br_t Br. clear Br.  
    zstep. zstep. zstep. apply KU. exact HNZ.
Qed.

 
Lemma mulhu_div_IH : forall x C d e, 0 <= x < 65536 -> 0 < d -> d * C = 2^64 + e -> 0 <= e -> e * (65536 / d) + (d - 1) * C < 2^64 ->
  Z.shiftr (x * C) 64 = x / d.
Proof.
  intros x C d e X D DC E B. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x d ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x d D) as MB.
  assert (QB : 0 <= x / d <= 65536 / d) by (split; [apply Z.div_pos; lia| apply Z.div_le_mono; lia]).
  assert (CP : 0 < C) by nia.
  symmetry. apply Z.div_unique with (r := e * (x / d) + C * (x mod d)).
  - left. split; [nia|].
    assert (B1 : e * (x / d) <= e * (65536 / d)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (B2 : C * (x mod d) <= C * (d - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (C * (d - 1)) with ((d - 1) * C) in B2 by ring. lia.
  - rewrite DM at 1.
    replace ((d * (x / d) + x mod d) * C) with ((x / d) * (d * C) + C * (x mod d)) by ring.
    rewrite DC. ring.
Qed.

 
Lemma mod257_S : forall x, 0 <= x < 65536 ->
  x - Z.lor (Z.shiftl (Z.shiftr (x * 71777214294589696) 64 mod 18446744073709551616) 8 mod 18446744073709551616)
            (Z.shiftr (x * 71777214294589696) 64 mod 18446744073709551616)
  = x mod 257.
Proof.
  intros x X.
  rewrite (mulhu_div_IH x 71777214294589696 257 256) by lia.
  pose proof (Z.div_mod x 257 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x 257 ltac:(lia)) as MB.
  assert (QB : 0 <= x / 257 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (x / 257)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. rewrite (Z.mod_small (x / 257 * 256)) by lia.
  rewrite lor_bytes by lia. lia.
Qed.

Lemma s18_w3 : forall (Q : machine_state -> Prop) (u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 0 <= u < 65536 ->
  (forall (y11 y12 : word),
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_U2) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u mod 257)) x8 y11 y12 x13 x14 x15 x16 x17
                          x18 x19 (Z_to_bv 64 65535) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_U1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI UR K. unfold S18_RA_U1, S18_RA_U2, S_DSL_U16 in *.
   
  do 9 zstep.
  assert (LU : Z.land u 65535 = u) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite !LU. rewrite (mod257_S u) by lia.
   
  zstep. zstep. apply K.
Qed.

Definition S18_RA_U3 : Z := (addr! (AddrPS.f_dsl_step + 0x1368)).

 
Lemma mod129_S : forall x, 0 <= x < 65536 ->
  (x - Z.shiftr (x * 142998016075267842) 64 mod 18446744073709551616) mod 18446744073709551616
  - Z.shiftl (Z.shiftr (x * 142998016075267842) 64 mod 18446744073709551616) 7 mod 18446744073709551616
  = x mod 129.
Proof.
  intros x X.
  rewrite (mulhu_div_IH x 142998016075267842 129 2) by lia.
  pose proof (Z.div_mod x 129 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x 129 ltac:(lia)) as MB.
  assert (QB : 0 <= x / 129 < 512) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (x / 129)) by lia. rewrite (Z.mod_small (x - x / 129)) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 7) with 128. rewrite (Z.mod_small (x / 129 * 128)) by lia. lia.
Qed.

Lemma s18_w4 : forall (Q : machine_state -> Prop) (u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 0 <= u < 65536 ->
  (forall (y11 y12 : word),
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_U3) x2 x3 x4 x5 x6 x7 x8 x9 x8 y11 y12 x13 x14 x15 x16 x17
                          x18 x19 (Z_to_bv 64 65535) (Z_to_bv 64 (u mod 129)) x22 (Z_to_bv 64 142998016075267842)
                          x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 65535)
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_U2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI UR K. unfold S18_RA_U2, S18_RA_U3, S_DSL_U16 in *.
   
  do 7 zstep.
  assert (LU : Z.land u 65535 = u) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite !LU. rewrite (mod129_S u) by lia.
   
  zstep. zstep. apply K.
Qed.

Definition S18_RA_ZE : Z := (addr! (AddrPS.f_dsl_step + 0x138c)).

 
Lemma cmaxq_S : forall x, 0 <= x < 65536 ->
  Z.shiftl (Z.shiftr (x * 142998016075267842) 64 mod 18446744073709551616) 7 + Z.shiftr (x * 142998016075267842) 64
  = 129 * (x / 129).
Proof.
  intros x X.
  rewrite (mulhu_div_IH x 142998016075267842 129 2) by lia.
  assert (QB : 0 <= x / 129 < 512) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite (Z.mod_small (x / 129)) by lia. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 7) with 128. lia.
Qed.

Definition S18_J1 : Z := (addr! (AddrPS.f_dsl_step + 0x2f70)).    

Lemma s18_w5 : forall (Q : machine_state -> Prop) (u e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 65536 -> 0 <= e < 257 ->
   
  (forall y10 : word, e = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e) y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 0)
                          x21 (Z_to_bv 64 u) (Z_to_bv 64 (129 * (u / 129))) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 S18_J1) fc None m (seg_rom psegsS))) ->
   
  (e <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S18_RA_ZE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e) x8 (Z_to_bv 64 e) x12 x13 x14 x15 x16 x17
                          x18 x19 (Z_to_bv 64 65535) x21 (Z_to_bv 64 u) (Z_to_bv 64 (129 * (u / 129))) x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e) (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 65535)
                        x21 x22 (Z_to_bv 64 142998016075267842) x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_U3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR ER KZ KA. unfold S18_RA_U3, S18_RA_ZE, S18_J1 in *.
   
  do 4 zstep.
  assert (LU : Z.land u 65535 = u) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite !LU. rewrite (cmaxq_S u) by lia.
   
  zstep. destruct (Z.eq_dec e 0) as [E0|EN0].
  - br_f Br. clear Br.   zstep. zstep. eapply KZ. exact E0.
  - br_t Br. clear Br.   zstep. zstep. zstep. apply KA. exact EN0.
Qed.

Lemma s18_w6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x10
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_J1) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S18_RA_ZE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S18_RA_ZE, S18_J1 in *.
   
  zstep. zstep. exact K.
Qed.
