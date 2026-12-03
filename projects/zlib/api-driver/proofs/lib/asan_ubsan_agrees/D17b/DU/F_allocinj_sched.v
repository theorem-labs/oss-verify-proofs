(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memcpy Startup_B RMallocRep F_allocinj.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(** a branch on two literals (the armed byte just loaded; deny's 0/1 verdict after [destruct]) *)
Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.


(** the inlined [       ]'s index arithmetic on the machine (i =       is a u32, [lw] sign-extends it) *)
Lemma sx32_u32_gt31 : forall n, 0 <= n < 2^32 -> (31 < bv_unsigned (sx32 (Z_to_bv 64 n)) <-> 32 <= n).
Proof.
  intros n Hn. unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

Lemma aef_kexpr : forall n, 32 <= n < 2^32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (bv_swrap 32 n + -32) 18446744073709551615)) 3) = (n - 32) / 8.
Proof.
  intros n Hn. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  ZBridge.mlia.
Qed.

(** bit 0 of a 32-bit sign-wrapped, 64-bit-masked value is bit 0 of the value *)
Lemma bit0_swrap_land : forall y, 0 <= y -> Z.land (Z.land (bv_swrap 32 y) 18446744073709551615) 1 = Z.b2z (Z.testbit y 0).
Proof.
  intros y Hy. rewrite Z.bit0_odd. change 18446744073709551615 with (Z.ones 64).
  match goal with |- Z.land ?a 1 = _ => change (Z.land a 1) with (Z.land a (Z.ones 1)) end.
  rewrite !Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  pose proof (Zmod_odd y) as O. destruct (Z.odd y); cbn [Z.b2z]; ZBridge.mlia.
Qed.

(** the [i < 32] exit: [(bits32 >> i) & 1] as compiled (lw sign-extends bits32 and i; srlw; andi) *)
Lemma aef_val_lo : forall bits n, 0 <= bits < 2^32 -> 0 <= n < 32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 bits)))) (bv_unsigned (sx32 (Z_to_bv 64 n)) mod 32)))
                 18446744073709551615) 1
  = Z.b2z (Z.testbit bits n).
Proof.
  intros bits n HB HN.
  replace (bv_unsigned (sx32 (Z_to_bv 64 n)) mod 32) with n.
  2:{ unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    first [ solve [ clear - HN HB; ZBridge.mlia ] | ZBridge.mlia ]. }   (*      mlia over n's bound only (3.2 s u over the context) *)
  replace (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 bits)))) with bits.
  2:{ unfold sx32. rewrite (unsigned_lit bits) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    first [ solve [ clear - HN HB; ZBridge.mlia ] | ZBridge.mlia ]. }   (*      mlia over n's bound only (3.2 s u over the context) *)
  rewrite bit0_swrap_land by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_spec by lia. rewrite Z.add_0_l. reflexivity.
Qed.

(** the [i >= 32] exit: [(ext[k] >> j) & 1], j = i & 7 (lbu; andi 7; srlw; andi 1) *)
Lemma aef_val_hi : forall e n, 0 <= e < 256 -> 0 <= n < 2^32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 8 e))) (Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 7 mod 32)))
                 18446744073709551615) 1
  = Z.b2z (Z.testbit e (n mod 8)).
Proof.
  intros e n HEe HN.
  replace (Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 7 mod 32) with (n mod 8).
  2:{ change 7 with (Z.ones 3). rewrite Z.land_ones by lia. unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    first [ solve [ clear - HN HB; ZBridge.mlia ] | ZBridge.mlia ]. }   (*      mlia over n's bound only (3.2 s u over the context) *)
  replace (bv_wrap 32 (bv_unsigned (Z_to_bv 8 e))) with e.
  2:{ rewrite (unsigned_lit8 _ HEe). unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. ZBridge.mlia. }
  rewrite bit0_swrap_land by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_spec by lia. rewrite Z.add_0_l. reflexivity.
Qed.

(* ================================================================= *)
(** **                (       , 25 insns, leaf, [       ] inlined): ONE schedule tick and its verdict =                                   
       read off the statics (armed; bits32 = [bits];       = [n]; ext_len = |ext|;         = ext ++ rest) *)
(* ================================================================= *)

Definition aef_deny_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bits n : Z) (ext : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.b2z (DslState.aef_bit bits ext n))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(PAEF_BLOCK + 8, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))].

Lemma aef_alloc_deny_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits n : Z) (ext : list Z) (rest : list byte),
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 1)] ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 n)] ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength ext))] ->
  rw_cells psegs m PAEF_EXT [CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
  (0 <= bits < 2^32)%Z -> (0 <= n < 2^32)%Z -> Forall (fun e => 0 <= e < 256)%Z ext ->
  mem_inv psegs m ->
  evt psegs (aef_deny_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bits n ext m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_deny_entry) fc None m (seg_rom psegs)).
Proof.
  intros until rest. intros AR NC EL EXT HB HN HE MI.
  unfold paef_deny_entry, PAEF_BLOCK, PAEF_EXT in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_bits32%Z in NC by reflexivity end.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (munch_refl [(AddrU.d_aef_armed + 8, AddrU.d_aef_armed + 12)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  (*     (             ,            ): the 4096-byte cell's size by change, not cbn (2.5 s u) *)
  pose proof (rw_cells_bound _ _ _ _ EXT) as BX. change (cells_size [CB 4096 (map (Z_to_bv 8) ext ++ rest)]) with 4096%nat in BX.
  assert (LX : length (map (Z_to_bv 8) ext ++ rest) = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  rewrite length_app, length_map in LX.
  (* the post's counter cell, whichever exit *)
  assert (NCX : forall m', rw_cells psegs m' AddrU.d_aef_bits32 [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (bv_swrap 32 n + 1))] ->
                          rw_cells psegs m' (AddrU.d_aef_armed + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))]).
  { intros m' H. apply (rw_cells_C4_eq psegs m' _ [C4 (Z_to_bv 64 bits)] (Z_to_bv 64 (bv_swrap 32 n + 1))); [| exact H].
    rewrite !Z_to_bv_unsigned, DslBytes.m32_mod. unfold DslBytes.two32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    first [ solve [ clear - HN HB; ZBridge.mlia ] | ZBridge.mlia ]. }   (*      mlia over n's bound only (3.2 s u over the context) *)
  lstep. lstep. lstep. lstep. if_lit.
  lstep. lstep. lstep. lstep.
  lstep. if_cases K; zify_cond K.
  - (* 32 <= i: the extension bytes *)
    apply (proj1 (sx32_u32_gt31 n HN)) in K.
    lstep. lstep. lstep. rewrite (aef_kexpr n) by lia.
    set (k := (n - 32) / 8) in *. assert (HK : 0 <= k < 2^29) by (subst k; ZBridge.mlia).
    assert (ABIT : DslState.aef_bit bits ext n = if (Z.to_N k <? DslBytes.lengthN ext)%N then Z.testbit (DslBytes.nthN (Z.to_N k) ext 0) (n mod 8) else false).
    { unfold DslState.aef_bit. replace (n <? 32) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta. fold k.
      replace ((n - 32) mod 8) with (n mod 8) by ZBridge.mlia. reflexivity. }
    lstep. if_cases K2; zify_cond K2.
    + (* k >= ext_len: return 0 *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      lstep. lstep.
      rewrite KitFacts.lengthN_length in ABIT. replace (Z.to_N k <? N.of_nat (length ext))%N with false in ABIT by (symmetry; apply N.ltb_ge; lia).
      unfold aef_deny_post, PAEF_BLOCK. rewrite ABIT. cbn [Z.b2z]. finish2. all: try eassumption. apply NCX; assumption.
    + (* k < ext_len: read ext[k] *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      lstep. lstep.
      replace (Z_to_bv 64 (AddrU.d_aef_ext + k) : word) with (wa (AddrU.d_aef_ext + k)) by reflexivity.
      pose proof (rw_cells_bytes_at _ _ _ _ EXT) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      assert (RD : ov_read_bytes psegs m0 (wa (AddrU.d_aef_ext + k)) 1 = Some [Z_to_bv 8 (znth ext k)]).
      { rewrite (bytes_at_read psegs m0 AddrU.d_aef_ext _ k 1 BA) by (rewrite ?length_app, ?length_map; lia).
        f_equal. rewrite skipn_app. rewrite skipn_map. rewrite firstn_app. rewrite length_map, length_skipn, length_map.
        replace (1 - (length ext - Z.to_nat k))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
        unfold znth. destruct (Z.ltb_spec k 0); [lia|].
        destruct (skipn (Z.to_nat k) ext) as [|c tl] eqn:E.
        - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
        - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat k)), <- (nth_skipn _ ext 0 0%Z), E. reflexivity. }
      assert (CR : 0 <= znth ext k < 256).
      { unfold znth. destruct (Z.ltb_spec k 0); [lia|]. apply (proj1 (List.Forall_forall _ _) HE). apply nth_In. lia. }
      lstep. lstep. lstep. lstep. lstep. lstep.
      rewrite (aef_val_hi (znth ext k) n CR HN).
      rewrite KitFacts.lengthN_length, KitFacts.nthN_nth in ABIT.
      replace (Z.to_N k <? N.of_nat (length ext))%N with true in ABIT by (symmetry; apply N.ltb_lt; lia).
      replace (nth (N.to_nat (Z.to_N k)) ext 0) with (znth ext k) in ABIT by (unfold znth; destruct (Z.ltb_spec k 0); [lia|]; rewrite Z_N_nat; reflexivity).
      unfold aef_deny_post, PAEF_BLOCK. rewrite ABIT. finish2. all: try eassumption. apply NCX; assumption.
  - (* i < 32: the 32-bit word *)
    assert (K' : n < 32) by (destruct (Z.lt_ge_cases n 32) as [L|L]; [exact L | exfalso; pose proof (proj2 (sx32_u32_gt31 n HN) L); lia]).
    lstep. lstep. lstep. lstep. lstep.
    rewrite (aef_val_lo bits n HB ltac:(lia)).
    unfold aef_deny_post, PAEF_BLOCK. unfold DslState.aef_bit. replace (n <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
    finish2. all: try eassumption. apply NCX; assumption.
Qed.

(* ================================================================= *)
(** **                      (       ) = [j malloc]: one silent step onto musl malloc's entry (DP/RMalloc_iface.RMALLOC_SYM        )
       with every register as at the call; the caller then applies [RMalloc_iface.rmalloc_stmt] (implM over Spec/Malloc.raw_malloc). *)
(* ================================================================= *)
Lemma aef_alloc_raw_malloc_step : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 AddrU.f_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_raw_malloc_entry) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI.
  unfold paef_raw_malloc_entry. lstep. apply evt_done. reflexivity.
Qed.

(* ================================================================= *)
(** **            (       , 19 insns; frame 16): the GATE zlib's zcalloc goes through —
         [if (              ()) { errno = ENOMEM; return NULL; } return malloc(size);]
       stated up to the two exits: DENIED -> back at the caller with a0 = NULL and errno = 12; GRANTED -> standing on malloc's entry
       (a tail call: ra/sp are the caller's, a0 = size) where [RMalloc_iface.rmalloc_stmt] takes over.  The tick is
       [                   ]'s. *)
(* ================================================================= *)
Definition AEF_MALLOC_DEPTH : Z := 16.

Definition aef_malloc_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (size : word) (bits n : Z) (ext : list Z) (lo : Z) (errv : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    munch [(bv_unsigned sp - AEF_MALLOC_DEPTH, bv_unsigned sp); (PAEF_BLOCK + 8, PAEF_BLOCK + 12); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))]
    /\ if DslState.aef_bit bits ext n
       then ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 z64 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (ret_pc ra) fc None m' (seg_rom psegs)
            /\ rw_cells psegs m' (errno_addr tp) [C4 (Z_to_bv 64 12)]
       else ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 size a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 AddrU.f_malloc) fc None m' (seg_rom psegs)
            /\ rw_cells psegs m' (errno_addr tp) [C4 errv].

Lemma aef_malloc_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits n : Z) (ext : list Z) (rest : list byte) (lo : Z) (errv : word),
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 1)] ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 n)] ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength ext))] ->
  rw_cells psegs m PAEF_EXT [CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
  (0 <= bits < 2^32)%Z -> (0 <= n < 2^32)%Z -> Forall (fun e => 0 <= e < 256)%Z ext ->
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEF_MALLOC_DEPTH)%Z -> (AddrU.img_hi <= lo)%Z ->
  tp = Z_to_bv 64 RATP -> rw_cells psegs m (errno_addr tp) [C4 errv] ->
  mem_inv psegs m ->
  evt psegs (aef_malloc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 bits n ext lo errv m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_malloc_entry) fc None m (seg_rom psegs)).
Proof.
  intros until errv. intros AR NC EL EXT HB HN HE ST LO LOLO -> ERR MI.
  unfold paef_malloc_entry, AEF_MALLOC_DEPTH, RATP, PAEF_BLOCK, PAEF_EXT in *.
  replace (bv_unsigned (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xc8)))) with (addr! (AddrU.d_builtin_tls + 0xc8))%Z in * by (symmetry; apply unsigned_lit; lia). cbn [Z.add Z.opp] in ERR.
  match type of ERR with rw_cells _ _ ?A _ => replace A with (addr! (AddrU.d_builtin_tls + 0x24))%Z in ERR by reflexivity end.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_bits32%Z in NC by reflexivity end.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_aef_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrU.d_aef_armed + 8, AddrU.d_aef_armed + 12); (RERRNO, RERRNO + 4)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM. unfold RERRNO in MU.
  carve_frame 16%nat ST.
  lstep. lstep.
  lstep. lstep. lstep.
  eapply evt_cut.
  { eapply aef_alloc_deny_spec; unfold PAEF_BLOCK, PAEF_EXT;
      [exact AR | cbn [Z.add]; exact NC | cbn [Z.add]; exact EL | exact EXT | exact HB | exact HN | exact HE | eassumption]. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD & -> & MU1 & WM1 & MI1 & NC1).
  rewrite (ret_pc_even (addr! (AddrU.f_aef_malloc + 0x14))) by (cbn; lia).
  unfold PAEF_BLOCK in MU1, NC1. cbn [Z.add] in NC1.
  (*     (             ,            ): the extension cell's size as the literal Z.to_nat 4096, where the transport's
     size cbn stops (it computed Pos.of_succ_nat over the unary 4096: up to 2.9 s u) *)
  change (CB 4096 (map (Z_to_bv 8) ext ++ rest)) with (CB (Z.to_nat 4096) (map (Z_to_bv 8) ext ++ rest)) in EXT.
  clear NC. lazymatch type of MU1 with munch _ ?mm mD => transport_after_call psegs mm mD MU1 WM1 end. clear MU1 WM1.
  lstep.
  destruct (DslState.aef_bit bits ext n) eqn:BIT; cbn [Z.b2z].
  - (* denied: errno = ENOMEM; return NULL *)
    if_lit.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    release_frame FR ST (bv_unsigned sp).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      apply evt_done; unfold aef_malloc_post, AEF_MALLOC_DEPTH, PAEF_BLOCK; rewrite BIT;
      replace (bv_unsigned (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xc8)))) with (addr! (AddrU.d_builtin_tls + 0xc8))%Z by (symmetry; apply unsigned_lit; lia);
      replace ((addr! (AddrU.d_builtin_tls + 0xc8)) + -164)%Z with (addr! (AddrU.d_builtin_tls + 0x24))%Z by reflexivity;
      do 14 eexists; exists mm;
      split; [|split; [|split; [|split; [|split; [|split; [reflexivity|]]]]]]
    end.
    all: try eassumption.
    all: eapply munch_weaken; [| eassumption]; unfold sub_fp; cbn [outside]; intros; lia.
  - (* granted: tail call malloc(size) *)
    if_lit.
    lstep. lstep. lstep. lstep. lstep.
    release_frame FR ST (bv_unsigned sp).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      apply evt_done; unfold aef_malloc_post, AEF_MALLOC_DEPTH, PAEF_BLOCK; rewrite BIT;
      replace (bv_unsigned (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xc8)))) with (addr! (AddrU.d_builtin_tls + 0xc8))%Z by (symmetry; apply unsigned_lit; lia);
      replace ((addr! (AddrU.d_builtin_tls + 0xc8)) + -164)%Z with (addr! (AddrU.d_builtin_tls + 0x24))%Z by reflexivity;
      do 14 eexists; exists mm;
      split; [|split; [|split; [|split; [|split; [|split; [reflexivity|]]]]]]
    end.
    all: try eassumption.
    all: eapply munch_weaken; [| eassumption]; unfold sub_fp; cbn [outside]; intros; lia.
Qed.
