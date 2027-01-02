(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_allocinjDenyA.v (       , md5                                 ) by           's               (10      -> tramp_ data renames, the image bound and length from AddrA) +             ; claim                      The walked function: 11-15                = r2 tramp_alloc_deny (entry DAImg.paef_deny_entry), 25 instructions each, the same code up to the renamed data addresses (objdump diff, AsanW/cmp/deny.*.s). *)
(* pc-inflate (ASan (B), the hooks):                on the set-16 dsl ASan image ([a1115], 25 insns, a leaf with no
   shadow checks: its statics are packed locals of            ), in the footprint form:               's
                       replayed through FpKitA. The body has U's shape instruction for instruction
   (asanB/A-aefdeny.s), so the walk and its arithmetic lemmas are U's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).

(** a branch on a literal condition (the armed byte just loaded) *)
Local Ltac ifF_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

(** U's arithmetic of the inlined [       ] (                the same instructions) *)
Lemma sx32_u32_gt31A : forall n, 0 <= n < 2^32 -> (31 < bv_unsigned (sx32 (Z_to_bv 64 n)) <-> 32 <= n).
Proof.
  intros n Hn. unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

(** (ASan's stepper keeps lw's sign extension as [bv_unsigned (sx32 ..)], where U's showed [bv_swrap 32 n]) *)
Lemma aef_kexprA : forall n, 32 <= n < 2^32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (bv_unsigned (sx32 (Z_to_bv 64 n)) + -32) 18446744073709551615)) 3) = (n - 32) / 8.
Proof.
  intros n Hn. unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

Lemma bit0_swrap_landA : forall y, 0 <= y -> Z.land (Z.land (bv_swrap 32 y) 18446744073709551615) 1 = Z.b2z (Z.testbit y 0).
Proof.
  intros y Hy. rewrite Z.bit0_odd. change 18446744073709551615 with (Z.ones 64).
  match goal with |- Z.land ?a 1 = _ => change (Z.land a 1) with (Z.land a (Z.ones 1)) end.
  rewrite !Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  pose proof (Zmod_odd y) as O. destruct (Z.odd y); cbn [Z.b2z]; ZBridge.mlia.
Qed.

Lemma aef_val_loA : forall bits n, 0 <= bits < 2^32 -> 0 <= n < 32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 bits)))) (bv_unsigned (sx32 (Z_to_bv 64 n)) mod 32)))
                 18446744073709551615) 1
  = Z.b2z (Z.testbit bits n).
Proof.
  intros bits n HB HN.
  replace (bv_unsigned (sx32 (Z_to_bv 64 n)) mod 32) with n.
  2:{ unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z. ZBridge.mlia. }
  replace (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 bits)))) with bits.
  2:{ unfold sx32. rewrite (unsigned_lit bits) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z. ZBridge.mlia. }
  rewrite bit0_swrap_landA by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_spec by lia. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma aef_val_hiA : forall e n, 0 <= e < 256 -> 0 <= n < 2^32 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 8 e))) (Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 7 mod 32)))
                 18446744073709551615) 1
  = Z.b2z (Z.testbit e (n mod 8)).
Proof.
  intros e n HEe HN.
  replace (Z.land (bv_unsigned (sx32 (Z_to_bv 64 n))) 7 mod 32) with (n mod 8).
  2:{ change 7 with (Z.ones 3). rewrite Z.land_ones by lia. unfold sx32. rewrite (unsigned_lit n) by lia. rewrite Z_to_bv_unsigned.
      unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
      change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z. ZBridge.mlia. }
  replace (bv_wrap 32 (bv_unsigned (Z_to_bv 8 e))) with e.
  2:{ rewrite (unsigned_lit8 _ HEe). unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. ZBridge.mlia. }
  rewrite bit0_swrap_landA by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_spec by lia. rewrite Z.add_0_l. reflexivity.
Qed.

(** ONE schedule tick and its verdict =                             read off the statics (armed; bits32 = [bits];
          = [n]; ext_len = |ext|;         = ext ++ rest); only the tick cell changes *)
Definition aef_deny_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bits n : Z) (ext : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.b2z (DslState.aef_bit bits ext n))) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(PAEF_BLOCK + 8, PAEF_BLOCK + 12)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))].

Section DenyA.
Context {rc : runConstT}.

Lemma aef_alloc_deny_specA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits n : Z) (ext : list Z) (rest : list byte),
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 1)] ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 n)] ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength ext))] ->
  rw_cells psegs m PAEF_EXT [CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
  0 <= bits < 2^32 -> 0 <= n < 2^32 -> Forall (fun e => 0 <= e < 256) ext ->
  mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  evtF psegs RNG (aef_deny_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bits n ext m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_deny_entry) fc None m (seg_rom psegs)).
Proof.
  intros until rest. intros AR NC EL EXT HB HN HE MI RIMG.
  unfold paef_deny_entry, PAEF_BLOCK, PAEF_EXT in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrA.d_tramp_bits32 in NC by reflexivity end.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrA.d_tramp_ext_len in EL by reflexivity end.
  pose proof (munch_refl [(AddrA.d_tramp_armed + 8, AddrA.d_tramp_armed + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (*     (          ): the 11-15 text took BX from rw_cells_bound and normalised it with cbn [cells_size csize Nat.add]
     (2.3 s u: the unary 4096 + 0); BX is used only as a fact for lia, so it is stated here directly, in the same shape *)
  assert (BX : (0 <= AddrA.d_tramp_ext /\ AddrA.d_tramp_ext + Z.of_nat 4096 <= 2^64)%Z) by lia.
  assert (LX : length (map (Z_to_bv 8) ext ++ rest) = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  rewrite length_app, length_map in LX.
  (* the post's counter cell, whichever exit *)
  assert (NCX : forall m', rw_cells psegs m' AddrA.d_tramp_bits32
                            [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))] ->
                          rw_cells psegs m' (AddrA.d_tramp_armed + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))]).
  { intros m' H. apply (rw_cells_C4_eq psegs m' _ [C4 (Z_to_bv 64 bits)] (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))); [| exact H].
    unfold sx32. rewrite (unsigned_lit n) by lia. rewrite !Z_to_bv_unsigned, DslBytes.m32_mod. unfold DslBytes.two32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
    (*     (2) (          ): the 11-15 text ran mlia over the whole context here (3.9 s u); it needs only n's range *)
    clear - HN. ZBridge.mlia. }
  zstep. zstep. zstep. zstep. ifF_lit.
  zstep. zstep. zstep. zstep.
  zstep. if_cases K; zify_cond K.
  - (* 32 <= i: the extension bytes *)
    apply (proj1 (sx32_u32_gt31A n HN)) in K.
    zstep. zstep. zstep. rewrite (aef_kexprA n) by lia.
    set (k := (n - 32) / 8) in *. assert (HK : 0 <= k < 2^29) by (subst k; ZBridge.mlia).
    assert (ABIT : DslState.aef_bit bits ext n = if (Z.to_N k <? DslBytes.lengthN ext)%N then Z.testbit (DslBytes.nthN (Z.to_N k) ext 0) (n mod 8) else false).
    { unfold DslState.aef_bit. replace (n <? 32) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta. fold k.
      replace ((n - 32) mod 8) with (n mod 8) by ZBridge.mlia. reflexivity. }
    zstep. if_cases K2; zify_cond K2.
    + (* k >= ext_len: return 0 *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      rewrite KitFacts.lengthN_length in ABIT. replace (Z.to_N k <? N.of_nat (length ext))%N with false in ABIT by (symmetry; apply N.ltb_ge; lia).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. cbn [Z.b2z]. finish2. all: try eassumption. apply NCX; assumption.
    + (* k < ext_len: read ext[k] *)
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      replace (Z_to_bv 64 (AddrA.d_tramp_ext + k) : word) with (wa (AddrA.d_tramp_ext + k)) by reflexivity.
      pose proof (rw_cells_bytes_at _ _ _ _ EXT) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      assert (RD : ov_read_bytes psegs m0 (wa (AddrA.d_tramp_ext + k)) 1 = Some [Z_to_bv 8 (znth ext k)]).
      { rewrite (bytes_at_read psegs m0 AddrA.d_tramp_ext _ k 1 BA) by (rewrite ?length_app, ?length_map; lia).
        f_equal. rewrite skipn_app. rewrite skipn_map. rewrite firstn_app. rewrite length_map, length_skipn, length_map.
        replace (1 - (length ext - Z.to_nat k))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
        unfold znth. destruct (Z.ltb_spec k 0); [lia|].
        destruct (skipn (Z.to_nat k) ext) as [|c tl] eqn:E.
        - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
        - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat k)), <- (nth_skipn _ ext 0 0%Z), E. reflexivity. }
      assert (CR : 0 <= znth ext k < 256).
      { unfold znth. destruct (Z.ltb_spec k 0); [lia|]. apply (proj1 (List.Forall_forall _ _) HE). apply nth_In. lia. }
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (aef_val_hiA (znth ext k) n CR HN).
      rewrite KitFacts.lengthN_length, KitFacts.nthN_nth in ABIT.
      replace (Z.to_N k <? N.of_nat (length ext))%N with true in ABIT by (symmetry; apply N.ltb_lt; lia).
      replace (nth (N.to_nat (Z.to_N k)) ext 0) with (znth ext k) in ABIT by (unfold znth; destruct (Z.ltb_spec k 0); [lia|]; rewrite Z_N_nat; reflexivity).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. finish2. all: try eassumption. apply NCX; assumption.
  - (* i < 32: the 32-bit word *)
    assert (K' : n < 32) by (destruct (Z.lt_ge_cases n 32) as [L|L]; [exact L | exfalso; pose proof (proj2 (sx32_u32_gt31A n HN) L); lia]).
    zstep. zstep. zstep. zstep. zstep.
    rewrite (aef_val_loA bits n HB ltac:(lia)).
    unfold aef_deny_postA, PAEF_BLOCK. unfold DslState.aef_bit. replace (n <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
    finish2. all: try eassumption. apply NCX; assumption.
Qed.

End DenyA.
