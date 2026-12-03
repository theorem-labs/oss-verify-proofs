(*            (shared C5               , rules                ):                                   ,                 11-15 text                                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_allocinjDenyA.v (b5 (                ), seat of             ,           ), handed in in
                    NOT BUILT when handed in. How it was made, in the words of its draft header:
   b5 DRAFT, UNBUILT: the NON-WALK part of the both twin of                          under the split by name (made by                  ); the walk is in A_allocinjDenyAW.v *)
(* pc-inflate (ASan (B), the hooks):                on the set-16 dsl ASan image (       , 25 insns, a leaf with no
   shadow checks: its statics are packed locals of            ), in the footprint form:               's
                       replayed through FpKitA. The body has U's shape instruction for instruction
   (asanB/A-aefdeny.s), so the walk and its arithmetic lemmas are U's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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