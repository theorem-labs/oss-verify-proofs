(* pc-inflate (Part D B-lib,           ): the small inflate API calls of ZiStmtDU.zi_libDU on the concrete srep_inf
   (ZiRepU r3), on the graded UBSan build. Each call opens srep_inf (the SEQ twin and its exact cells), walks the call,
   and closes the post. This file: the shared opening; the read-only calls (inflateCodesUsed, inflateSyncPoint); the
   scalar writes (inflateUndermine, inflateValidate, inflatePrime), over ZiUpdU's write lemmas. inflatePrime needs
   srep_inf r4's `is_bits < 64 /\ is_hold < 2 ^ is_bits` (                   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiEndWalkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiEndWalkUProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiLawsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the shared opening: the twin, its exact part, and the cells every API prologue reads.
    zlib 1.4 (       (b)): the twin's relation is ZiSeqR.SEQr (SEQ and the same requested pair); [srep_inf_open_r]
    gives both parts, for the calls that build a new representation; [srep_inf_open] the SEQ alone, as before. *)
Lemma srep_inf_open_r : forall (m : mem) L HA pv z ist, ZiRepU.srep_inf m L HA pv z ist ->
  exists st' S W h, (InflateIeq.SEQ ist st' /\ ZiSeqR.rqp st' = ZiSeqR.rqp ist) /\ ZiRepU.srep_inf_at m L HA pv z st' S W h
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook 0)
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode ist))]
  /\ wr_at psegs m S 7176
  /\ S mod 8 = 0 /\ (0 < S /\ (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S)) /\ S + 7176 <= 2^47
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64 /\ HEAD <= is_mode ist <= SYNC.
Proof.
  intros m L HA pv z ist (st' & (SQ & RQ) & S & W & h & SAt). exists st', S, W, h.
  split; [exact (conj SQ RQ)|]. split; [exact SAt|].
  destruct (ZiUpdU.seq_core3 ist st' SQ) as (EMD & _ & _).
  destruct SAt as (ZSr & _ & SC & _ & _ & RG & _ & WRb & _ & IV).
  destruct ZSr as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof (IS6.is6_strm _ _ _ _ SC) as CSTRM. pose proof (IS6.is6_mode _ _ _ _ SC) as CMODE.
  cbn [ISLayout.q_strm is_mode iset_head] in CSTRM, CMODE. unfold Segs6u.s6u_segs in CSTRM, CMODE. rewrite EMD in CMODE.
  destruct WRb as (WRS & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in WRS.
  destruct IV as (S8 & SLO & SHI & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SHI.
  destruct RG as (MR & _). rewrite EMD in MR.
  split; [apply ZiEndWalkUProof.zs4_cells_split; split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]|].
  split; [apply ZiEndWalkUProof.strm_mode_split; split;
          [eapply ZiUpdU.cell_rw_C8; [rewrite Z.add_0_r in CSTRM; exact CSTRM| exact WRS| lia| lia]
          | eapply ZiUpdU.cell_rw_C4; [exact CMODE| exact WRS| lia| lia]]|].
  split; [exact WRS|]. split; [exact S8|]. split; [exact SLO|]. split; [exact SHI|]. split; [exact PV0|]. split; [exact PV8|]. split; [exact PVH| exact MR].
Qed.

Lemma srep_inf_open : forall (m : mem) L HA pv z ist, ZiRepU.srep_inf m L HA pv z ist ->
  exists st' S W h, InflateIeq.SEQ ist st' /\ ZiRepU.srep_inf_at m L HA pv z st' S W h
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook 0)
  /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (is_mode ist))]
  /\ wr_at psegs m S 7176
  /\ S mod 8 = 0 /\ (0 < S /\ (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S)) /\ S + 7176 <= 2^47
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64 /\ HEAD <= is_mode ist <= SYNC.
Proof.
  intros m L HA pv z ist SR. destruct (srep_inf_open_r _ _ _ _ _ _ SR) as (st' & S & W & h & (SQ & _) & REST).
  exists st', S, W, h. split; [exact SQ| exact REST].
Qed.

(** (next - codes) >> 2 on a 4-byte-aligned offset *)
Lemma sra_quad : forall n, 0 <= n <= 2^60 -> Z.shiftr (bv_signed (Z_to_bv 64 (4 * n))) 2 = n.
Proof.
  intros n H. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2^64 `div` 2) with (2^63).
  replace ((4 * n + 2^63) mod 2^64 - 2^63) with (4 * n) by (rewrite Z.mod_small by lia; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^2) with 4. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
Qed.

(** addw on two small ints *)
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite Z.mod_small by lia. lia.
Qed.

(** inflatePrime's value: [li -1 ; sll n ; not ; and value] is value's low n bits; [sllw b ; slli 32 ; srli 32] shifts
    them up by b inside 32 bits *)
Lemma zext_swrap32 : forall z, Z.land (Z.land (bv_swrap 32 z) 18446744073709551615) 4294967295 = z mod 2^32.
Proof.
  intros z. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite <- Znumtheory.Zmod_div_mod; [| lia| lia| exists (2^32); reflexivity].
  rewrite Zminus_mod_idemp_l. replace (z + 2^31 - 2^31) with z by ring. reflexivity.
Qed.

Lemma low_mask : forall n, 0 <= n < 64 ->
  Z.lxor (Z.land (Z.shiftl 18446744073709551615 (Z.land n 63)) 18446744073709551615) 18446744073709551615 = Z.ones n.
Proof.
  intros n H. replace (Z.land n 63) with n.
  2:{ change 63 with (Z.ones 6). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
  change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, Z.land_spec.
  rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.lt_ge_cases i n) as [L|L].
  - rewrite Z.shiftl_spec_low by lia. cbn [andb]. rewrite (proj2 (Z.ltb_lt i 64)) by lia. rewrite (proj2 (Z.ltb_lt i n)) by lia.
    reflexivity.
  - rewrite Z.shiftl_spec_high by lia. rewrite Z.testbit_ones_nonneg by lia. rewrite (proj2 (Z.ltb_ge i n)) by lia.
    destruct (Z.lt_ge_cases i 64) as [L'|L'].
    + rewrite (proj2 (Z.ltb_lt (i - n) 64)) by lia. rewrite (proj2 (Z.ltb_lt i 64)) by lia. reflexivity.
    + rewrite (proj2 (Z.ltb_ge i 64)) by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma low_bits_64 : forall v n, 0 <= n <= 64 -> Z.land (Z.land v 18446744073709551615) (Z.ones n) = Z.land v (Z.ones n).
Proof.
  intros v n H. change 18446744073709551615 with (Z.ones 64). rewrite <- Z.land_assoc. f_equal.
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec. rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.lt_ge_cases i n); [rewrite (proj2 (Z.ltb_lt i n)), (proj2 (Z.ltb_lt i 64)) by lia; reflexivity|].
  rewrite (proj2 (Z.ltb_ge i n)) by lia. apply andb_false_r.
Qed.

Lemma prime_val : forall value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftl (Z.land (Z.land value 18446744073709551615)
            (Z.lxor (Z.land (Z.shiftl 18446744073709551615 (Z.land n 63)) 18446744073709551615) 18446744073709551615))
          (b mod 32))) 18446744073709551615) 4294967295
  = Z.shiftl (Z.land value (Z.ones n)) b.
Proof.
  intros value n b N B BN. rewrite zext_swrap32, low_mask, low_bits_64 by lia. rewrite (Z.mod_small b 32) by lia.
  rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P1 : 0 <= value mod 2 ^ n < 2 ^ n) by (apply Z.mod_pos_bound; lia).
  assert (P2 : 2 ^ n * 2 ^ b = 2 ^ (n + b)) by (rewrite Z.pow_add_r; lia).
  assert (P3 : 2 ^ (n + b) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  assert (P4 : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  apply Z.mod_small. nia.
Qed.

(** zlib 1.4: the masked value is sign-extended from 32 bits (sext.w) and shifted as a 64-bit word (sll) *)
Lemma prime_val14 : forall value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 ->
  Z.shiftl (Z.land (bv_swrap 32 (Z.land (Z.land value 18446744073709551615)
            (Z.lxor (Z.land (Z.shiftl 18446744073709551615 (Z.land n 63)) 18446744073709551615) 18446744073709551615) + 0))
          18446744073709551615) (Z.land b 63)
  = Z.shiftl (Z.land value (Z.ones n)) b.
Proof.
  intros value n b N B BN. rewrite low_mask, low_bits_64 by lia. rewrite Z.add_0_r.
  replace (Z.land b 63) with b by (change 63 with (Z.ones 6); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  f_equal.
  assert (P0 : 2 ^ n <= 65536) by (change 65536 with (2 ^ 16); apply Z.pow_le_mono_r; lia).
  assert (P1 : 0 <= Z.land value (Z.ones n) < 65536).
  { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound value (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)). lia. }
  set (v := Z.land value (Z.ones n)) in *.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 `div` 2) with 2147483648.
  rewrite (Z.mod_small (v + 2147483648) 4294967296) by lia. replace (v + 2147483648 - 2147483648) with v by ring.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small.
  change (2 ^ 64) with 18446744073709551616. lia.
Qed.

(** the new hold stays below 2^(bits + n) *)
Lemma prime_hold : forall hold value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 -> 0 <= hold < 2 ^ b ->
  0 <= hold + Z.shiftl (Z.land value (Z.ones n)) b < 2 ^ (b + n).
Proof.
  intros hold value n b N B BN H. rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P1 : 0 <= value mod 2 ^ n < 2 ^ n) by (apply Z.mod_pos_bound; lia).
  assert (P2 : 2 ^ b * 2 ^ n = 2 ^ (b + n)) by (rewrite Z.pow_add_r; lia).
  assert (P4 : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

(** a beqz on a sign-extended int: the stepper's [Z.land x (2^64 - 1)] is [x mod 2^64] *)
Ltac land_ones_lia K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia); lia.

(** seqz of a sign-extended u32 load *)
Lemma seqz_sx32 : forall v, 0 <= v < 2^32 -> Z.b2z (bv_unsigned (sx32 (Z_to_bv 64 v)) <? 1) = if v =? 0 then 1 else 0.
Proof.
  intros v Hv. destruct (Z.eq_dec v 0) as [->|NZ]; [rewrite Stdio_pure.sx32_small by lia; reflexivity|].
  assert (E : bv_unsigned (sx32 (Z_to_bv 64 v)) mod 2^32 = v).
  { unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
    change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia. }
  pose proof (bv_unsigned_in_range _ (sx32 (Z_to_bv 64 v))) as R. change (bv_modulus 64) with (2^64) in R.
  rewrite (proj2 (Z.eqb_neq _ _) NZ). destruct (bv_unsigned (sx32 (Z_to_bv 64 v)) <? 1) eqn:L; [|reflexivity].
  apply Z.ltb_lt in L. exfalso. assert (Z0 : bv_unsigned (sx32 (Z_to_bv 64 v)) = 0) by lia.
  rewrite Z0, Z.mod_0_l in E by lia. lia.
Qed.

Section ApiU.
  Context {rc : runConstT}.

  (** inflateCodesUsed: next - codes, read-only *)
  (*           FORCED drop (lines 203-559 of r2a's text): codesused_U, syncpoint_U, undermine_U, validate14_eq, validate_U: inflateCodesUsed / inflateSyncPoint / inflateUndermine / inflateValidate are not linked on r2, and       's D17b/DU/Tr2/Sp/ZiStmtDU (   ) has no such entries (statement types gone); no text uses them *)
  Lemma pure_post_same : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab (m : mem) rv z ist
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) fc errv,
    frm0 fc -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ZiRepU.srep_inf m L HA pv z ist ->
    zi_pure_post ZiRepU.srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rv z ist
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None m (seg_rom psegs)).
  Proof.
    intros. unfold zi_pure_post. do 17 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [apply rpres_refl| eassumption].
  Qed.

  (** inflatePrime: bits / hold. The two store paths (bits < 0: both zero; 0 < bits <= 16 and bits + state->bits <= 32:
      the value's low bits above the old ones) write [S + 96, S + 108); the others leave the memory *)
  Theorem prime_U : inflatePrime_stmtU ZiRepU.srep_inf.
  Proof.
    unfold inflatePrime_stmtU. intros until ist. intros PRE BR VR.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (srep_inf_open_r _ _ _ _ _ _ SR) as (st' & S & W & h & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    assert (EBT : is_bits st' = is_bits ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    assert (EHL : is_hold st' = is_hold ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _).
    pose proof (IS6.is6_bits _ _ _ _ SC) as CBT. pose proof (IS6.is6_hold _ _ _ _ SC) as CHL.
    unfold Segs6u.s6u_segs in CBT, CHL. cbn [is_bits is_hold iset_head] in CBT, CHL.
    assert (BTC : rw_cells psegs m (S + 104) [C4 (Z_to_bv 64 (is_bits st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CBT| exact WRS| lia| lia]).
    assert (HLC : rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (is_hold st'))]) by (eapply ZiUpdU.cell_rw_C8; [exact CHL| exact WRS| lia| lia]).
    clear CBT CHL.
    assert (BHR : 0 <= is_bits st' < 64 /\ 0 <= is_hold st' < 2 ^ is_bits st').
    { pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold ZiRepU.isk_ranges in RG. decompose [and] RG. split; lia. }
    destruct BHR as (BR64 & HLR).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
    pose proof (munch_refl [(S + 96, S + 108)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR. unfold ZI_STACK_U in LOSP.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    assert (ESB : is_self_blk st' = is_self_blk ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & _) & _). rewrite ESB in GS.
    destruct (ZiUpdU.struct_blk L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & BR4).
    assert (RR : rclient_range LB (bv_unsigned sp) S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RR ltac:(lia) ltac:(lia)) as (DE & DA).
    assert (WOK : rclient_write_ok LB (S + 96, S + 108)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (RPRES : hide (forall m0 : mem, munch [(S + 96, S + 108)] m m0 -> wmono psegs m m0 -> rpres LB (bv_unsigned sp) (X_state L ist) m m0)).
    { intros m0 MU0 WM0. eapply rpres_of_munch'; [exact MU0| exact WM0|]. intros a Ha HC HX. cbn [outside]. split; [|exact I].
      intros Hin. apply HX. unfold X_state.
      apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a); [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia]. }
    assert (SREP : hide (forall (m0 : mem) vh vb, (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m0 (wa x) = m (wa x)) ->
                     wmono psegs m m0 -> MemRel.cell psegs m0 (S + 96) 8 vh -> MemRel.cell psegs m0 (S + 104) 4 vb ->
                     0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
                     ZiRepU.srep_inf m0 L HA pv z (iset_bits (iset_hold ist vh) vb))).
    { intros m0 vh vb AG WM0 CH CB H1 H2 H3. unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz.
      exists (iset_bits (iset_hold st' vh) vb). split; [split; [apply ZiUpdU.seq_upd_hold_bits; exact SQ| exact RQ]|].
      exists S, W, h.
      eapply ZiUpdU.srep_inf_at_upd with (a := S + 96) (k := 12);
        [exact SAt| exact AG| exact WM0| lia| lia| left; lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
        | eapply ZiUpdU.is6_set_hold_bits; [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia| exact AG| exact CH| exact CB]
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| |].
      - apply ZiUpdU.isk_ranges_hold_bits; [pose proof SAt as (_ & _ & _ & _ & _ & RG & _); exact RG| exact H1| exact H2| exact H3].
      - apply ZiUpdU.isk_inv_hold_bits. pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV). exact IV. }
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
    zstep. zstep. bt B6.
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkUProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
    (* beqz a1 (bits = 0) *)
    zstep.
    destruct (Z.eq_dec bits 0) as [N0|N0].
    - br_t_by B8 ltac:(land_ones_lia B8).
      (* li a0,0 ; ret *)
      zstep. zstep. apply evt_done.
      replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_OK)
        by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_eq bits 0) N0); reflexivity).
      cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh.
      eapply pure_post_same; eassumption.
    - br_f_by B8 ltac:(land_ones_lia B8).
      (* bltz a1 *)
      zstep.
      destruct (Z_lt_le_dec bits 0) as [NG|NG].
      + br_t_by B9 ltac:(land_ones_lia B9).
        (* li a0,0 ; sd zero,96(a4) ; sw zero,104(a4) ; ret *)
        zstep. zstep. zstep. zstep. apply evt_done.
        replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist 0) 0, Z_OK)
          by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_lt bits 0) NG); reflexivity).
        cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
        pose proof (ZiUpdU.munch_one_ag (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ BTC) as CB.
        change (bv_unsigned (Z_to_bv 64 0)) with 0 in CH, CB.
        unfold zi_pure_post. do 17 eexists.
        split; [reflexivity|]. split; [exact FRM|].
        split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
        split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
        split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
        apply SREP; [exact AG| exact WM| exact CH| exact CB| lia| lia| reflexivity].
      + br_f_by B9 ltac:(land_ones_lia B9).
        (* li a3,16 ; bltu a3,a1 (bits > 16: Z_STREAM_ERROR) *)
        zstep. zstep.
        destruct (Z_lt_le_dec 16 bits) as [G16|G16].
        * bt B10.
          zstep. apply evt_done.
          replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
            by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                  (proj2 (Z.ltb_lt 16 bits) G16); reflexivity).
          cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
          eapply pure_post_same; eassumption.
        * bf B10.
          (* lw a5 = state->bits ; addw a3,a5,a1 ; li a6,32 ; bltu a6,a3 *)
          zstep. rewrite (Stdio_pure.sx32_small (is_bits st')) by lia.
          zstep. rewrite (swrap32_small (is_bits st' + bits)) by lia.
          zstep. zstep.
          destruct (Z_lt_le_dec 32 (is_bits st' + bits)) as [G32|G32].
          -- bt B11.
             zstep. apply evt_done.
             replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
               by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_lt 32 (is_bits st' + bits)) G32); reflexivity).
             cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
             eapply pure_post_same; eassumption.
          -- bf B11.
             (* li a0,63 ; bltu a0,a5 (UBSan: state->bits > 63, trap) *)
             zstep. zstep. bf B12.
             (* li a0,0 ; li a6,-1 ; sll a1,a6,a1 ; ld a6 = hold ; not a1 ; and a1,a2,a1 ; sext.w a1 ; sll a1,a1,a5 ;
                add a1,a6,a1 *)
             zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             rewrite (prime_val14 value bits (is_bits st')) by lia.
             (* sd a1,96(a4) ; sw a3,104(a4) ; ret *)
             zstep. zstep. zstep. apply evt_done.
             set (vh := is_hold st' + Z.shiftl (Z.land value (Z.ones bits)) (is_bits st')).
             replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist vh) (is_bits st' + bits), Z_OK)
               by (unfold InflateApi2.inflatePrime_m, vh; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_ge 32 (is_bits st' + bits)) G32), EHL; reflexivity).
             cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
             pose proof (prime_hold (is_hold st') value bits (is_bits st') ltac:(lia) ltac:(lia) ltac:(lia) HLR) as VHR. fold vh in VHR.
             assert (VH64 : 2 ^ (is_bits st' + bits) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
             pose proof (ZiUpdU.munch_one_ag (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
             pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ BTC) as CB.
             rewrite unsigned_lit in CH, CB by lia.
             unfold zi_pure_post. do 17 eexists.
             split; [reflexivity|]. split; [exact FRM|].
             split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
             split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
             split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
             split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
             apply SREP; [exact AG| exact WM| exact CH| exact CB| lia| lia| lia].
  Qed.
End ApiU.
