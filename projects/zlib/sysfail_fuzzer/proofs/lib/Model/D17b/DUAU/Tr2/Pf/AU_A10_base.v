(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Definition P10_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1c38)).         
Definition P10_RET_WD : Z := (addr! (AddrAU.f_target_run + 0x1c48)).        
Definition P10_SCO : Z := (addr! (AddrAU.f_target_run + 0x1c68)).           
Definition P10_RET_STAGE : Z := (addr! (AddrAU.f_target_run + 0x1c8c)).     
Definition P10_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x1c98)).
Definition P10_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0x1ca4)).
Definition P10_RET_U8C : Z := (addr! (AddrAU.f_target_run + 0x1cb0)).
Definition P10_J1 : Z := (addr! (AddrAU.f_target_run + 0x1cfc)).            
Definition P10_J2 : Z := (addr! (AddrAU.f_target_run + 0x1d4c)).            
Definition P10_J2B : Z := (addr! (AddrAU.f_target_run + 0x1dd0)).           
Definition P10_J3 : Z := (addr! (AddrAU.f_target_run + 0x1de8)).            
Definition P10_RET_DEFLATE : Z := (addr! (AddrAU.f_target_run + 0x1df8)).   
Definition P10_RET_HSET : Z := (addr! (AddrAU.f_target_run + 0x1e18)).      
Definition P10_J4 : Z := (addr! (AddrAU.f_target_run + 0x1e38)).            
Definition P10_J5 : Z := (addr! (AddrAU.f_target_run + 0x1e4c)).            
Definition P10_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x1e80)).      
Definition P10_RET_REPORT : Z := (addr! (AddrAU.f_target_run + 0x1ea0)).    
Definition P10_RET_NC : Z := (addr! (AddrAU.f_target_run + 0x1eac)).        
Definition P10_RET_MSG : Z := (addr! (AddrAU.f_target_run + 0x1eb8)).       
Definition P10_RET_KEEP : Z := (addr! (AddrAU.f_target_run + 0x1ecc)).      
Definition P10_J6 : Z := (addr! (AddrAU.f_target_run + 0x1f00)).            
Definition P10_J7 : Z := (addr! (AddrAU.f_target_run + 0x1f2c)).            
Definition P10_RCX : Z := (addr! (AddrAU.f_target_run + 0x30a8)).           
Definition P10_S8 : Z := (addr! (AddrAU.f_target_run + 0x34f0)).            
Definition P10_CLAMP : Z := (addr! (AddrAU.f_target_run + 0x35e4)).         
Definition P10_SCI_BASE : Z := AddrAU.p_target_run__4fc.                    
Definition P10_SCO_BASE : Z := AddrAU.p_target_run__504.                    
Definition P10_FLUSHES : Z := AddrAU.d_dsl_step__flushes.                    
Definition P10_RCMAP : Z := AddrAU.d_switch__table__target_run.              
Definition P10_FMT_PUSH : Z := AddrAU.d___str__52.    
Definition P10_STR_PUSH : Z := AddrAU.d___str__94.    

Lemma p10_sc_bases : P10_SCI_BASE + 1192 = AddrAU.d_sc_in /\ P10_SCO_BASE + 1216 = AddrAU.d_sc_out.
Proof. vm_compute. split; reflexivity. Qed.

 
Abbreviation z5 := ([Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0] : list byte).

 
Lemma au10_sxb0 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. reflexivity. Qed.
Lemma au10_sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.
Lemma au10_lbu_hn : forall hn,
  zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (Z_to_bv 64 hn)))))) = Z_to_bv 64 (hn mod 256).
Proof.
  intros hn. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.le8_Z_to_bv. cbn [skipn Z_to_le_bytes firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. reflexivity.
Qed.
Lemma au10_zx32 : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma au10_sx32 : forall v, 0 <= v < 2^31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold sx32. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit by lia.
  rewrite swrap32_id by lia. reflexivity.
Qed.
 
Lemma au10_prod : forall cap ao, 0 <= ao <= cap -> cap < 2^31 ->
  (bv_swrap 32 (cap - ao) mod 18446744073709551616) mod 4294967296 = cap - ao.
Proof. intros cap ao H1 H2. rewrite swrap32_id by lia. rewrite !Z.mod_small by lia. reflexivity. Qed.
 
Lemma au10_lorA : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite swrap32_id by lia. rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.
 
Lemma au10_lor_low : forall a b n, 0 <= n -> 0 <= a < 2^n -> Z.lor (b * 2^n) a = b * 2^n + a.
Proof.
  intros a b n Hn Ha.
  assert (L : Z.land (b * 2^n) a = 0).
  { replace a with (Z.land (Z.ones n) a) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. reflexivity.
Qed.


Lemma au10_cap16385 : forall u, 0 <= u < 65536 ->
  (bv_swrap 32 (u - Z.lor (Z.shiftl (Z.shiftr ((u * 65533) mod 18446744073709551616) 30) 14 mod 18446744073709551616)
                         (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((u * 65533) mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536 = u mod 16385.
Proof.
  intros u U.
  rewrite (Z.mod_small (u * 65533) 18446744073709551616) by lia.
  assert (W : bv_wrap 32 (u * 65533) = u * 65533).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. lia. }
  rewrite W.
  pose proof (Z.div_mod u 16385 ltac:(lia)) as E2. pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as R2.
  assert (Q : Z.shiftr (u * 65533) 30 = u / 16385).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824.
    pose proof (Z.div_mod (u * 65533) 1073741824 ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (u * 65533) 1073741824 ltac:(lia)) as R1.
    set (q1 := (u * 65533) / 1073741824) in *. set (r1 := (u * 65533) mod 1073741824) in *.
    set (q2 := u / 16385) in *. set (r2 := u mod 16385) in *. lia. }
  rewrite Q.
  set (q := u / 16385) in *. set (r := u mod 16385) in *.
  assert (QR : 0 <= q <= 3) by lia.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2^14) with 16384.
  rewrite (Z.mod_small (q * 16384) 18446744073709551616) by lia.
  change 16384 with (2^14). rewrite au10_lor_low by lia. change (2^14) with 16384.
  replace (u - (q * 16384 + q)) with r by lia.
  rewrite (swrap32_id r) by lia. rewrite !Z.mod_small by lia. reflexivity.
Qed.
 
Lemma au10_cap16385b : forall u, 0 <= u < 65536 ->
  (bv_swrap 32 (u - Z.lor (Z.shiftl (Z.shiftr (u * 65533) 30) 14 mod 18446744073709551616)
                         (bv_swrap 32 (Z.shiftr (bv_wrap 32 (u * 65533)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536 = u mod 16385.
Proof.
  intros u U. pose proof (au10_cap16385 u U) as E.
  rewrite (Z.mod_small (u * 65533) 18446744073709551616) in E by lia. exact E.
Qed.
 
Ltac au10_cap uu UR :=
  match goal with |- context [Z_to_bv 64 (?e mod 65536)] =>
    lazymatch e with context [uu] => idtac end;
    let E := fresh "E16" in
    assert (E : e mod 65536 = uu mod 16385)
      by (first [ apply au10_cap16385b; exact UR | apply au10_cap16385; exact UR ]);
    rewrite E; clear E
  end.
 
Ltac au10_mod7 bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

 
Ltac au10_probe tag :=
  idtac "AU10-PROBE"; idtac tag;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ ?mm _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

 
Lemma au10_shr8 : forall a j, 0 <= a -> a mod 8 = 0 -> 0 <= j -> Z.shiftr (a + 8 * j) 3 = Z.shiftr a 3 + j.
Proof.
  intros a j A0 A8 J0. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. lia.
Qed.
Lemma au10_shr_8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.shiftr (a + 8) 3 = Z.shiftr a 3 + 1.
Proof. intros a A0 A8. pose proof (au10_shr8 a 1 A0 A8 ltac:(lia)) as E. rewrite Z.mul_1_r in E. exact E. Qed.
Lemma au10_shr_24 : forall a, 0 <= a -> a mod 8 = 0 -> Z.shiftr (a + 24) 3 = Z.shiftr a 3 + 3.
Proof. intros a A0 A8. exact (au10_shr8 a 3 A0 A8 ltac:(lia)). Qed.
Lemma au10_shr_32 : forall a, 0 <= a -> a mod 8 = 0 -> Z.shiftr (a + 32) 3 = Z.shiftr a 3 + 4.
Proof. intros a A0 A8. exact (au10_shr8 a 4 A0 A8 ltac:(lia)). Qed.



Lemma au10_lts_small : forall a k, 0 <= a < 2^62 -> 0 <= k < 2^62 -> a < k ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 k) = true.
Proof.
  intros a k Ha Hk Hl. unfold bv_lts.
  assert (U1 : bv_unsigned (Z_to_bv 64 a) = a)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Lemma au10_land7 : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma au10_z5_read : forall m SH i, u8ro psegs m SH z5 -> 0 <= i < 5 ->
  ov_read_bytes psegs m (wa (SH + i)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m SH i U I.
  assert (N : nth_error z5 (Z.to_nat i) = Some (Z_to_bv 8 0)).
  { assert (C : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
    destruct C as [->|[->|[->|[->| ->]]]]; reflexivity. }
  exact (u8ro_read psegs m SH z5 i (Z_to_bv 8 0) (wa (SH + i)) U N ltac:(lia) eq_refl).
Qed.
