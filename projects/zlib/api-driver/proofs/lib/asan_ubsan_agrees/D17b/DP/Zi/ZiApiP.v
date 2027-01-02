(*         (Part D,           ): the small inflate API calls of ZiStmtDP.zi_libDP on the concrete srep_inf (ZiRepP), on
   the set-16 PLAIN build: inflateCodesUsed, inflateSyncPoint (read-only), inflateUndermine, inflateValidate,
   inflatePrime (scalar writes), the twin of pc-inflate's               Made by                                the plain
   code is U's minus UBSan's alignment checks (and prime's shift check); validate's plain tail loads the wrap word first.
   The shared opening is mmap-port's ZiApiKitP.srep_inf_openP; the writes go through        's DP/Zi/ZiUpdP. NEW. *)
(*                      (      G10, r2):     re-points (LibRepP -> D17b.DP.Tr2, ZiStmtDP -> D17b.DP.Tr2.Sp) and the FORCED
   drop of codesused_P, syncpoint_P, undermine_P, validate_P (+ validate14_eqPa): r2 links none of those four entry points
   (note in Section ApiP). Only prime_P remains of the five calls. *)
(*                      (         's G10 speed helper,      /     (2),     (3)): SPEED-ONLY SUPERSEDES of          's
   018fd638 (                   row l.345, 2.358 s u). Statements unchanged; the only changes are in prime_P, each a
   lia over its own facts (clear -) in place of a lia over the whole context: the last branch's
   `rewrite unsigned_lit in CH, CB by lia` (split in two) and the three side goals of its final `apply SREP`; and the
   refuted sides of the four branch steps br_t_by / br_f_by B8, B9 (the bits = 0 and bits < 0 tests). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.   (*      ZiStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiEndWalkP ZiEndWalkPProof ZiLawsP ZiUpdP ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** (next - codes) >> 2 on a 4-byte-aligned offset *)
Lemma sra_quadPa : forall n, 0 <= n <= 2^60 -> Z.shiftr (bv_signed (Z_to_bv 64 (4 * n))) 2 = n.
Proof.
  intros n H. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2^64 `div` 2) with (2^63).
  replace ((4 * n + 2^63) mod 2^64 - 2^63) with (4 * n) by (rewrite Z.mod_small by lia; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^2) with 4. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
Qed.

(** addw on two small ints *)
Lemma swrap32_smallPa : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite Z.mod_small by lia. lia.
Qed.

(** inflatePrime's value: [li -1 ; sll n ; not ; and value] is value's low n bits; [sllw b ; slli 32 ; srli 32] shifts
    them up by b inside 32 bits *)
Lemma zext_swrap32Pa : forall z, Z.land (Z.land (bv_swrap 32 z) 18446744073709551615) 4294967295 = z mod 2^32.
Proof.
  intros z. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite <- Znumtheory.Zmod_div_mod; [| lia| lia| exists (2^32); reflexivity].
  rewrite Zminus_mod_idemp_l. replace (z + 2^31 - 2^31) with z by ring. reflexivity.
Qed.

Lemma low_maskPa : forall n, 0 <= n < 64 ->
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

Lemma low_bits_64Pa : forall v n, 0 <= n <= 64 -> Z.land (Z.land v 18446744073709551615) (Z.ones n) = Z.land v (Z.ones n).
Proof.
  intros v n H. change 18446744073709551615 with (Z.ones 64). rewrite <- Z.land_assoc. f_equal.
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec. rewrite !Z.testbit_ones_nonneg by lia.
  destruct (Z.lt_ge_cases i n); [rewrite (proj2 (Z.ltb_lt i n)), (proj2 (Z.ltb_lt i 64)) by lia; reflexivity|].
  rewrite (proj2 (Z.ltb_ge i n)) by lia. apply andb_false_r.
Qed.

Lemma prime_valPa : forall value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftl (Z.land (Z.land value 18446744073709551615)
            (Z.lxor (Z.land (Z.shiftl 18446744073709551615 (Z.land n 63)) 18446744073709551615) 18446744073709551615))
          (b mod 32))) 18446744073709551615) 4294967295
  = Z.shiftl (Z.land value (Z.ones n)) b.
Proof.
  intros value n b N B BN. rewrite zext_swrap32Pa, low_maskPa, low_bits_64Pa by lia. rewrite (Z.mod_small b 32) by lia.
  rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P1 : 0 <= value mod 2 ^ n < 2 ^ n) by (apply Z.mod_pos_bound; lia).
  assert (P2 : 2 ^ n * 2 ^ b = 2 ^ (n + b)) by (rewrite Z.pow_add_r; lia).
  assert (P3 : 2 ^ (n + b) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  assert (P4 : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  apply Z.mod_small. nia.
Qed.

(** zlib 1.4's inflatePrime (ZiApiU.prime_val14's text): [li -1 ; sll n ; not ; and value ; sext.w ; sll b] *)
Lemma prime_val14Pa : forall value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 ->
  Z.shiftl (Z.land (bv_swrap 32 (Z.land (Z.land value 18446744073709551615)
            (Z.lxor (Z.land (Z.shiftl 18446744073709551615 (Z.land n 63)) 18446744073709551615) 18446744073709551615) + 0))
          18446744073709551615) (Z.land b 63)
  = Z.shiftl (Z.land value (Z.ones n)) b.
Proof.
  intros value n b N B BN. rewrite low_maskPa, low_bits_64Pa by lia. rewrite Z.add_0_r.
  replace (Z.land b 63) with b by (change 63 with (Z.ones 6); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  f_equal.
  assert (P0 : 2 ^ n <= 65536) by (change 65536 with (2 ^ 16); apply Z.pow_le_mono_r; lia).
  assert (P1 : 0 <= Z.land value (Z.ones n) < 65536).
  { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound value (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)). lia. }
  set (v := Z.land value (Z.ones n)) in *.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
  change (Z.div 4294967296 2) with 2147483648.
  rewrite (Z.mod_small (v + 2147483648) 4294967296) by lia. replace (v + 2147483648 - 2147483648) with v by ring.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small.
  change (2 ^ 64) with 18446744073709551616. lia.
Qed.

(** the new hold stays below 2^(bits + n) *)
Lemma prime_holdPa : forall hold value n b, 1 <= n <= 16 -> 0 <= b -> b + n <= 32 -> 0 <= hold < 2 ^ b ->
  0 <= hold + Z.shiftl (Z.land value (Z.ones n)) b < 2 ^ (b + n).
Proof.
  intros hold value n b N B BN H. rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P1 : 0 <= value mod 2 ^ n < 2 ^ n) by (apply Z.mod_pos_bound; lia).
  assert (P2 : 2 ^ b * 2 ^ n = 2 ^ (b + n)) by (rewrite Z.pow_add_r; lia).
  assert (P4 : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

(** a beqz on a sign-extended int: the stepper's [Z.land x (2^64 - 1)] is [x mod 2^64] *)
Ltac land_ones_liaPa K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia); lia.

(** seqz of a sign-extended u32 load *)
Lemma seqz_sx32Pa : forall v, 0 <= v < 2^32 -> Z.b2z (bv_unsigned (sx32 (Z_to_bv 64 v)) <? 1) = if v =? 0 then 1 else 0.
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

(** [andi -5 ; sw] on the sign-extended int the plain build loads with lw (validate's tail) *)
Lemma and_path_valPa : forall w,
  bv_unsigned (Z_to_bv 64 (Z.land (Z.land w 18446744073709551615) 18446744073709551611)) mod 2^32
  = Z.land w (Z.lnot 4) mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  replace 18446744073709551611 with (Z.lnot 4 mod 2^64) by reflexivity.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.land_spec. rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** the branch-free wrap word of the plain inflateValidate at 1.4 (`seqz a2,a0 ; or a0,a0,4 ; add a2,a2,-1 ;
    and a0,a2,a0`): for a nonzero wrap the mask is all ones and the word is wrap | 4 *)
Lemma seqz_or_valPa : forall w, w <> 0 -> -2^31 <= w < 2^31 ->
  bv_unsigned (Z_to_bv 64 (Z.land (Z.land (Z.b2z (Z.land w 18446744073709551615 <? 1) + -1) 18446744073709551615)
                                  (Z.lor (Z.land w 18446744073709551615) 4))) mod 2^32
  = Z.lor w 4 mod 2^32.
Proof.
  intros w W0 WR.
  assert (E : (Z.land w 18446744073709551615 <? 1) = false).
  { apply Z.ltb_ge. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    change (2^64) with 18446744073709551616. change (2^31) with 2147483648 in WR.
    first [lia | (Z.div_mod_to_equations; lia)]. }
  rewrite E. cbn [Z.b2z]. change (Z.land (0 + -1) 18446744073709551615) with (Z.ones 64).
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_comm (Z.ones 64)), !Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn. destruct (Z.lt_ge_cases n 32) as [Lt|Ge].
  - repeat first [rewrite Z.mod_pow2_bits_low by lia | rewrite Z.lor_spec]. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Section ApiP.
  Context {rc : runConstT}.

  (*                      (      G10, FORCED,             /    ): r2 does not link inflateCodesUsed, inflateSyncPoint,
     inflateUndermine or inflateValidate, and       's Tr2/Sp ZiStmtDP (the one r2 copy,    ) has no statement for them
     (its zi_libDP holds zi_init2, zi_prime, zi_getdict, zi_mark). So the four theorems of r2a's text here are dropped:
     codesused_P, syncpoint_P, undermine_P, and validate_P with its row lemma validate14_eqPa (r2a l.193-535, theorems at
     l.194, 236, 284, 380). No other text uses them. prime_P and the rest are unchanged. *)

  (** a call that leaves the memory as it is: zi_pure_post at m (the state and the z_stream unchanged) *)
  Lemma pure_post_samePa : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab (m : mem) rv z ist
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) fc errv,
    frm0 fc -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ZiRepP.srep_inf m L HA pv z ist ->
    zi_pure_post ZiRepP.srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rv z ist
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None m (seg_rom psegs)).
  Proof.
    intros. unfold zi_pure_post. do 17 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [apply rpres_refl| eassumption].
  Qed.

  (** inflatePrime: bits / hold. The two store paths (bits < 0: both zero; 0 < bits <= 16 and bits + state->bits <= 32:
      the value's low bits above the old ones) write [S + 96, S + 108); the others leave the memory *)
  Theorem prime_P : inflatePrime_stmtP ZiRepP.srep_inf.
  Proof.
    unfold inflatePrime_stmtP. intros until ist. intros PRE BR VR.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiKitP.srep_inf_openP_r _ _ _ _ _ _ SR) as (st' & S & W & h & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    assert (EBT : is_bits st' = is_bits ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    assert (EHL : is_hold st' = is_hold ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & SC & _).
    pose proof (IS6P.is6_bits _ _ _ _ SC) as CBT. pose proof (IS6P.is6_hold _ _ _ _ SC) as CHL. cbn [is_bits is_hold iset_head] in CBT, CHL.
    assert (BTC : rw_cells psegs m (S + 104) [C4 (Z_to_bv 64 (is_bits st'))]) by (eapply ZiUpdP.cell_rw_C4Pu; [exact CBT| exact WRS| lia| lia]).
    assert (HLC : rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (is_hold st'))]) by (eapply ZiUpdP.cell_rw_C8Pu; [exact CHL| exact WRS| lia| lia]).
    clear CBT CHL.
    assert (BHR : 0 <= is_bits st' < 64 /\ 0 <= is_hold st' < 2 ^ is_bits st').
    { pose proof SAt as (_ & _ & _ & _ & _ & RG & _). unfold ZiRepP.isk_ranges in RG. decompose [and] RG. split; lia. }
    destruct BHR as (BR64 & HLR).
    apply ZiEndWalkPProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkPProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR.
    pose proof (munch_refl [(S + 96, S + 108)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR. unfold ZI_STACK_P in LOSP.
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    assert (ESB : is_self_blk st' = is_self_blk ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & _) & _). rewrite ESB in GS.
    destruct (ZiUpdP.struct_blkPu L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & BR4).
    assert (RR : rclient_range LB (bv_unsigned sp) S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RR ltac:(lia) ltac:(lia)) as (DE & DA).
    assert (WOK : rclient_write_ok LB (S + 96, S + 108)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (RPRES : hide (forall m0 : mem, munch [(S + 96, S + 108)] m m0 -> wmono psegs m m0 -> rpres LB (bv_unsigned sp) (X_state L ist) m m0)).
    { intros m0 MU0 WM0. eapply rpres_of_munch'; [exact MU0| exact WM0|]. intros a Ha HC HX. cbn [outside]. split; [|exact I].
      intros Hin. apply HX. unfold X_state.
      apply (ZRepLawsP.grant_in L (is_self_blk ist) S ZiRepP.IS_SIZE a); [exact GS| apply ZiLawsP.in_inf_self| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia]. }
    assert (SREP : hide (forall (m0 : mem) vh vb, (forall x, 0 <= x < 2^64 -> x < S + 96 \/ S + 96 + 12 <= x -> m0 (wa x) = m (wa x)) ->
                     wmono psegs m m0 -> MemRel.cell psegs m0 (S + 96) 8 vh -> MemRel.cell psegs m0 (S + 104) 4 vb ->
                     0 <= vh < 2^64 -> 0 <= vb < 64 -> vh < 2 ^ vb ->
                     ZiRepP.srep_inf m0 L HA pv z (iset_bits (iset_hold ist vh) vb))).
    { intros m0 vh vb AG WM0 CH CB H1 H2 H3. unfold ZiRepP.srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x, ZiRepP.srep_inf_x_hz.
      exists (iset_bits (iset_hold st' vh) vb). split; [split; [apply ZiUpdP.seq_upd_hold_bitsPu; exact SQ| exact RQ]|].
      exists S, W, h.
      eapply ZiUpdP.srep_inf_at_updPu with (a := S + 96) (k := 12);
        [exact SAt| exact AG| exact WM0| lia| lia| left; lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia
        | eapply ZiUpdP.is6_set_hold_bitsPu; [exact SC| lia| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE; lia| exact AG| exact CH| exact CB]
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| |].
      - apply ZiUpdP.isk_ranges_hold_bitsPu; [pose proof SAt as (_ & _ & _ & _ & _ & RG & _); exact RG| exact H1| exact H2| exact H3].
      - apply ZiUpdP.isk_inv_hold_bitsPu. pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV). exact IV. }
    zstep. zstep. zstep. bf B0.
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4.
    zstep. zstep. bt B6.
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkPProof.swrap_mode_e (is_mode ist)) by lia. rewrite (ZiEndWalkPProof.mode_ltu_e (is_mode ist)) by lia. bf B7.
    (* beqz a1 (bits = 0) *)
    zstep.
    destruct (Z.eq_dec bits 0) as [N0|N0].
    - br_t_by B8 ltac:(clear - B8 N0 BR; land_ones_liaPa B8).
      (* li a0,0 ; ret *)
      zstep. zstep. apply evt_done.
      replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_OK)
        by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_eq bits 0) N0); reflexivity).
      cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh.
      eapply pure_post_samePa; eassumption.
    - br_f_by B8 ltac:(clear - B8 N0 BR; land_ones_liaPa B8).
      (* bltz a1 *)
      zstep.
      destruct (Z_lt_le_dec bits 0) as [NG|NG].
      + br_t_by B9 ltac:(clear - B9 NG BR; land_ones_liaPa B9).
        (* li a0,0 ; sd zero,80(a4) ; sw zero,88(a4) ; ret *)
        zstep. zstep. zstep. zstep. apply evt_done.
        replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist 0) 0, Z_OK)
          by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_lt bits 0) NG); reflexivity).
        cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
        pose proof (ZiUpdP.munch_one_agPu (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ BTC) as CB.
        change (bv_unsigned (Z_to_bv 64 0)) with 0 in CH, CB.
        unfold zi_pure_post. do 17 eexists.
        split; [reflexivity|]. split; [exact FRM|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
        split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
        split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
        apply SREP; [exact AG| exact WM| exact CH| exact CB| lia| lia| reflexivity].
      + br_f_by B9 ltac:(clear - B9 NG BR; land_ones_liaPa B9).
        (* li a3,16 ; bltu a3,a1 (bits > 16: Z_STREAM_ERROR) *)
        zstep. zstep.
        destruct (Z_lt_le_dec 16 bits) as [G16|G16].
        * bt B10.
          zstep. apply evt_done.
          replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
            by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                  (proj2 (Z.ltb_lt 16 bits) G16); reflexivity).
          cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
          eapply pure_post_samePa; eassumption.
        * bf B10.
          (* lw a5 = state->bits ; addw a3,a5,a1 ; li a6,32 ; bltu a6,a3 *)
          zstep. rewrite (Stdio_pure.sx32_small (is_bits st')) by lia.
          zstep. rewrite (swrap32_smallPa (is_bits st' + bits)) by lia.
          zstep. zstep.
          destruct (Z_lt_le_dec 32 (is_bits st' + bits)) as [G32|G32].
          -- bt B11.
             zstep. apply evt_done.
             replace (InflateApi2.inflatePrime_m ist bits value) with (ist, Z_STREAM_ERROR)
               by (unfold InflateApi2.inflatePrime_m; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_lt 32 (is_bits st' + bits)) G32); reflexivity).
             cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh.
             eapply pure_post_samePa; eassumption.
          -- bf B11.
             (* zlib 1.4: li a0,0 ; li a6,-1 ; sll a1,a6,a1 ; ld a6 = hold ; not a1 ; and a1,a2,a1 ; sext.w a1 ;
                sll a1,a1,a5 ; add a1,a6,a1 *)
             zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             rewrite (prime_val14Pa value bits (is_bits st')) by lia.
             (* sd a1,96(a4) ; sw a3,104(a4) ; ret *)
             zstep. zstep. zstep. apply evt_done.
             set (vh := is_hold st' + Z.shiftl (Z.land value (Z.ones bits)) (is_bits st')).
             replace (InflateApi2.inflatePrime_m ist bits value) with (iset_bits (iset_hold ist vh) (is_bits st' + bits), Z_OK)
               by (unfold InflateApi2.inflatePrime_m, vh; rewrite CK, (proj2 (Z.eqb_neq bits 0) N0), (proj2 (Z.ltb_ge bits 0) NG),
                     (proj2 (Z.ltb_ge 16 bits) G16), <- EBT, (proj2 (Z.ltb_ge 32 (is_bits st' + bits)) G32), EHL; reflexivity).
             cbv beta iota. split; [unfold Z_OK; lia|]. unfold hide in ERRh, RPRES, SREP.
             pose proof (prime_holdPa (is_hold st') value bits (is_bits st') ltac:(lia) ltac:(lia) ltac:(lia) HLR) as VHR. fold vh in VHR.
             assert (VH64 : 2 ^ (is_bits st' + bits) <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
             pose proof (ZiUpdP.munch_one_agPu (S + 96) 12 m m1 ltac:(replace (S + 96 + 12) with (S + 108) by lia; exact MU)) as AG.
             pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HLC) as CH. pose proof (CellBridge.rw_cells_C4_cell psegs _ _ _ BTC) as CB.
             (*           speed fix (    (2)): the two side goals by lia over their own facts, not the whole context *)
             rewrite unsigned_lit in CH by (clear - VHR VH64; unfold vh in *; lia).
             rewrite unsigned_lit in CB by (clear - BR64 G32 NG; lia).
             unfold zi_pure_post. do 17 eexists.
             split; [reflexivity|]. split; [exact FRM|].
             split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [exact WOK| constructor]]|].
             split; [eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]|].
             split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| constructor; [cbn [fst snd]; lia| constructor]]|].
             split; [exact MI|]. split; [exact ST|]. split; [exact (RPRES m1 MU WM)|].
             apply SREP; [exact AG| exact WM| exact CH| exact CB
                         | clear - VHR VH64; unfold vh in *; lia| clear - BR64 G32 NG; lia| clear - VHR; unfold vh in *; lia].
  Qed.
End ApiP.
