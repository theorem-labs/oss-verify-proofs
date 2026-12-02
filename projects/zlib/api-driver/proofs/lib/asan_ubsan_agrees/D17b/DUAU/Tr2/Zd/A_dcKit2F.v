(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/A_dcKit2F.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts (A_dcOkStmt's numbers and register files follow in a second and third step:                         ,                         )
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ASan arm 12's DCOPY, layer A, r0           ): the kit of A_dcStmt.adcA_ok's walk (four __asan_memcpy in a
   row): a pair of all_apartA's ranges, and the facts a memcpy's munch (its destination, the stack window below the
   frame and that window's shadow) leaves alone. Every disjunction a lemma needs is a premise under [id], so a walk
   keeps them hidden from the stepper's lia and passes them by [exact]. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** two ranges of an all_apartA list, the earlier first *)
Lemma apart_nthA : forall l i j a n b k, ZdRepA.all_apartA l -> nth_error l i = Some (a, n) ->
  nth_error l j = Some (b, k) -> (i < j)%nat -> a + n <= b \/ b + k <= a.
Proof.
  induction l as [|[x y] r IH]; intros i j a n b k AP Hi Hj Lt; [destruct i; discriminate|].
  destruct AP as [FA AP]. destruct j as [|j']; [lia|]. destruct i as [|i'].
  - cbn [nth_error] in Hi, Hj. injection Hi as E1 E2. subst x y.
    rewrite Forall_forall in FA. specialize (FA (b, k) (nth_error_In r j' Hj)). cbn [fst snd] in FA. exact FA.
  - cbn [nth_error] in Hi, Hj. eapply IH; [exact AP| exact Hi| exact Hj| lia].
Qed.

Lemma nshz_valD : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [lia|]. Z.div_mod_to_equations. lia.
Qed.

(** a run of cells inside a region [R0, R1) of application memory, apart from the memcpy's destination and from the
    stack window *)
Lemma rw_mcA : forall (m m' : mem) A cs R0 R1 D n spw spc SVW,
  rw_cells psegs m A cs -> munch [(D, D + n); (spw, spc); (SVW, SVW + 512)] m m' -> wmono psegs m m' ->
  R0 <= A -> A + Z.of_nat (cells_size cs) <= R1 ->
  id ((0 <= R0 /\ R1 <= 2147450880) \/ (17594333495296 <= R0 /\ R1 <= 2 ^ 47)) ->
  id (R1 <= D \/ D + n <= R0) -> id (R1 <= spw \/ spc <= R0) ->
  id (2147450880 <= SVW /\ SVW + 512 <= 17594333495296) ->
  rw_cells psegs m' A cs.
Proof.
  intros m m' A cs R0 R1 D n spw spc SVW H MU WM L0 L1 AM AD AS SV. unfold id in *.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from].
  repeat split; try exact I; lia.
Qed.

(** the same, the apart fact the other way round (the region after the destination in all_apartA's list) *)
Lemma rw_mcB : forall (m m' : mem) A cs R0 R1 D n spw spc SVW,
  rw_cells psegs m A cs -> munch [(D, D + n); (spw, spc); (SVW, SVW + 512)] m m' -> wmono psegs m m' ->
  R0 <= A -> A + Z.of_nat (cells_size cs) <= R1 ->
  id ((0 <= R0 /\ R1 <= 2147450880) \/ (17594333495296 <= R0 /\ R1 <= 2 ^ 47)) ->
  id (D + n <= R0 \/ R1 <= D) -> id (R1 <= spw \/ spc <= R0) ->
  id (2147450880 <= SVW /\ SVW + 512 <= 17594333495296) ->
  rw_cells psegs m' A cs.
Proof.
  intros m m' A cs R0 R1 D n spw spc SVW H MU WM L0 L1 AM AD AS SV.
  eapply rw_mcA; [exact H| exact MU| exact WM| exact L0| exact L1| exact AM| | exact AS| exact SV].
  unfold id in *. lia.
Qed.

(** a run of cells in a region [R0, R1) apart from the region [N0, N1) a store munch lies in *)
Lemma rw_inA : forall (m m' : mem) A cs R0 R1 a b N0 N1,
  rw_cells psegs m A cs -> munch [(a, b)] m m' -> wmono psegs m m' ->
  R0 <= A -> A + Z.of_nat (cells_size cs) <= R1 -> N0 <= a -> b <= N1 ->
  id (N1 <= R0 \/ R1 <= N0) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs R0 R1 a b N0 N1 H MU WM L0 L1 La Lb AP. unfold id in AP.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from].
  repeat split; try exact I; lia.
Qed.

(** the shadow of a range below 2^47, across a store munch inside an application-memory region *)
Lemma shz0_inA : forall (m m' : mem) X k a b N0 N1,
  shz0 psegs m X k -> munch [(a, b)] m m' -> 0 <= X -> 0 < k -> X + k <= 2 ^ 47 -> N0 <= a -> b <= N1 ->
  id ((0 <= N0 /\ N1 <= 2147450880) \/ (17594333495296 <= N0 /\ N1 <= 2 ^ 47)) -> shz0 psegs m' X k.
Proof.
  intros m m' X k a b N0 N1 H MU X0 K0 XH La Lb AM. unfold id in AM.
  unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H| exact MU|].
  rewrite repeat_length. rewrite nshz_valD by lia.
  unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  cbn [disjoint_from]. Z.div_mod_to_equations. repeat split; try exact I; lia.
Qed.

(** the lengths the walk computes: lw then sll 33 / srl 32 (2 * x), sll 34 / srl 32 (4 * x) *)
Lemma ux_sxA : forall x, 0 <= x < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 x)) = x.
Proof. intros x Hx. rewrite Stdio_pure.sx32_small by lia. apply unsigned_lit. lia. Qed.

Lemma ux_zxA : forall x, 0 <= x < 2 ^ 32 ->
  bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32 (Z_to_bv 64 x)) = x.
Proof.
  intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32. rewrite (unsigned_lit x) by lia.
  rewrite Z.mod_small by lia. apply unsigned_lit. lia.
Qed.

Lemma sl33_sr32A : forall x, 0 <= x < 2 ^ 30 -> Z.shiftr (Z.land (Z.shiftl x 33) 18446744073709551615) 32 = 2 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by (change (2 ^ 33) with 8589934592; change (2 ^ 64) with 18446744073709551616; nia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 33) with (2 * 2 ^ 32). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

Lemma sl34_sr32A : forall x, 0 <= x < 2 ^ 29 -> Z.shiftr (Z.land (Z.shiftl x 34) 18446744073709551615) 32 = 4 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by (change (2 ^ 34) with 17179869184; change (2 ^ 64) with 18446744073709551616; nia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 34) with (4 * 2 ^ 32). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(** the shadow of an application-memory range, apart from the stack window *)
Lemma shz0_mcA : forall (m m' : mem) X k D n sp SVW,
  shz0 psegs m X k -> munch [(D, D + n); (sp - 160 - 4096, sp - 160); (SVW, SVW + 512)] m m' ->
  0 <= X -> 0 < k -> id (amem_rng X k) -> id (amem_rng D n) ->
  id (SVW = Z.shiftr (sp - 160 - 4096) 3 + 2147450880) -> sp mod 16 = 0 ->
  17594333495296 <= sp - 160 - 4096 -> sp <= 2 ^ 47 ->
  id (X + k <= sp - 160 - 4096 \/ sp - 160 <= X) -> shz0 psegs m' X k.
Proof.
  intros m m' X k D n sp SVW H MU X0 K0 AX AD ESVW SP16 SPL SPH SEP. unfold id in *.
  unfold shz0, u8ro in *. eapply bytes_at_transport; [exact H| exact MU|].
  rewrite repeat_length. rewrite nshz_valD by lia. subst SVW.
  unfold shadow_of, amem_rng, HIGHMEM_LO, SHB in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  cbn [disjoint_from]. Z.div_mod_to_equations. repeat split; try exact I; lia.
Qed.

(** the frame, above the stack window *)
Lemma fr_mcA : forall (m m' : mem) cs sp lo D n SVW,
  rw_cells psegs m (sp - 160) cs -> munch [(D, D + n); (sp - 160 - 4096, sp - 160); (SVW, SVW + 512)] m m' ->
  wmono psegs m m' -> Z.of_nat (cells_size cs) = 160 -> lo + 160 + 4096 <= sp -> 0 <= n ->
  id (D + n <= lo \/ sp <= D) -> SVW + 512 <= sp - 160 -> rw_cells psegs m' (sp - 160) cs.
Proof.
  intros m m' cs sp lo D n SVW H MU WM SZ LO N0 AD SV. unfold id in AD.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite SZ. cbn [disjoint_from].
  repeat split; try exact I; lia.
Qed.

(** bytes in shadow memory below the stack window's shadow or above it *)
Lemma u8ro_mcA : forall (m m' : mem) A bs D n spw spc SVW,
  u8ro psegs m A bs -> munch [(D, D + n); (spw, spc); (SVW, SVW + 512)] m m' ->
  2147450880 <= A -> A + Z.of_nat (length bs) <= 17594333495296 -> 17594333495296 <= spw ->
  id (amem_rng D n) -> id (A + Z.of_nat (length bs) <= SVW \/ SVW + 512 <= A) -> u8ro psegs m' A bs.
Proof.
  intros m m' A bs D n spw spc SVW H MU A0 A1 SW AD AV. unfold id, amem_rng, HIGHMEM_LO, SHB in *.
  unfold u8ro in *. eapply bytes_at_transport; [exact H| exact MU|]. cbn [disjoint_from].
  repeat split; try exact I; lia.
Qed.
