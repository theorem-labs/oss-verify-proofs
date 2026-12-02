(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SysCellsP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CatExec.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma desc_cells_size : forall d, cells_size (desc_cells d) = 24%nat.
Proof. reflexivity. Qed.

Lemma concat_desc_cells_size : forall l, cells_size (concat (map desc_cells l)) = (24 * length l)%nat.
Proof.
  induction l as [|d l IH]; [reflexivity|].
  cbn [map concat length]. rewrite cells_size_app, IH, desc_cells_size. lia.
Qed.

Lemma map_C4_size : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat.
Proof.
  induction l as [|v l IH]; [reflexivity|]. cbn [map length cells_size csize]. rewrite IH. lia.
Qed.

Lemma swrap32_eqL : forall z, bv_swrap 32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. reflexivity. Qed.

 
Lemma sx32_u32_val : forall a, 0 <= a < 2 ^ 32 ->
  bv_unsigned (sx32 (Z_to_bv 64 a)) = if a <? 2 ^ 31 then a else a - 2 ^ 32 + 2 ^ 64.
Proof.
  intros a Ha. unfold sx32. rewrite !unsigned_lit_wrap, swrap32_eqL.
  destruct (Z.ltb_spec a (2 ^ 31)); change (2 ^ 64) with 18446744073709551616 in *;
    change (2 ^ 32) with 4294967296 in *; change (2 ^ 31) with 2147483648 in *;
    Z.div_mod_to_equations; nia.
Qed.

 
Lemma sx32_u32_lt : forall a b, 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 ->
  (bv_unsigned (sx32 (Z_to_bv 64 a)) < bv_unsigned (sx32 (Z_to_bv 64 b)) <-> a < b).
Proof.
  intros a b Ha Hb. rewrite (sx32_u32_val a Ha), (sx32_u32_val b Hb).
  destruct (Z.ltb_spec a (2 ^ 31)); destruct (Z.ltb_spec b (2 ^ 31)); lia.
Qed.

 
Lemma sx32_u32_low : forall a, 0 <= a < 2 ^ 32 -> Z.land (bv_unsigned (sx32 (Z_to_bv 64 a))) 4294967295 = a.
Proof.
  intros a Ha. rewrite (sx32_u32_val a Ha). change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia.
  destruct (Z.ltb_spec a (2 ^ 31)); [apply Z.mod_small; lia |].
  change (2 ^ 64) with (4294967296 * 2 ^ 32). replace (a - 2 ^ 32 + 4294967296 * 2 ^ 32) with (a + (4294967296 - 1) * 2 ^ 32) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

 
Lemma fd_range_test : forall fd, - 2 ^ 31 <= fd < 2 ^ 31 ->
  (18446744073709551552 <= Z.land (bv_swrap 32 (Z.land fd 18446744073709551615 + -67)) 18446744073709551615
   <-> 3 <= fd < 67).
Proof.
  intros fd H. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite swrap32_eqL.
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in H.
  split; intro K; Z.div_mod_to_equations; lia.
Qed.

 
Lemma fd_range_test' : forall fd, - 2 ^ 31 <= fd < 2 ^ 31 ->
  (18446744073709551552 <= Z.land (bv_swrap 32 (fd + -67)) 18446744073709551615 <-> 3 <= fd < 67).
Proof.
  intros fd H. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. rewrite swrap32_eqL.
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in H.
  split; intro K; Z.div_mod_to_equations; lia.
Qed.

 
Lemma slot_off_eq : forall fd, 3 <= fd < 67 ->
  Z.land (Z.shiftl (Z.land (bv_swrap 32 (fd + -3)) 18446744073709551615) 5) 18446744073709551615 -
  Z.land (Z.shiftl (Z.land (bv_swrap 32 (fd + -3)) 18446744073709551615) 3) 18446744073709551615 = 24 * (fd - 3).
Proof.
  intros fd H. rewrite swrap32_eqL. rewrite (Z.mod_small (fd + -3 + 2147483648)) by lia.
  replace (fd + -3 + 2147483648 - 2147483648) with (fd - 3) by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small (fd - 3)) by lia. rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite !Z.mod_small by lia. lia.
Qed.

 
Lemma land_ones_eq_small : forall x c, - 2 ^ 31 <= x < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  (Z.land x 18446744073709551615 = c <-> x = c).
Proof.
  intros x c Hx Hc. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intro H1; [| subst; apply Z.mod_small; lia].
  change (2 ^ 64) with 18446744073709551616 in H1. Z.div_mod_to_equations. lia.
Qed.

 
Lemma rwc_at : forall segs m A A' cs, A = A' -> rw_cells segs m A cs -> rw_cells segs m A' cs.
Proof. intros segs m A A' cs E H. subst. exact H. Qed.

 
Lemma sys_cells_wf : forall segs B m s, sys_cells segs B m s -> sys_wf s.
Proof. intros segs B m s (_ & _ & _ & _ & _ & W). exact W. Qed.

 
Lemma of_nat_1M : Z.of_nat 1048576 = 1048576.
Proof. vm_compute. reflexivity. Qed.



Lemma sys_cells_magree : forall segs B P m m' s,
  magree segs P m m' -> (forall a, PLAN_TAB B <= a < SYS_END B -> P a) ->
  sys_cells segs B m s -> sys_cells segs B m' s.
Proof.
  intros segs B P m m' s HM HP (H0 & H1 & H2 & H3 & (junk & H4) & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  assert (SZ1 : cells_size ([C8 (Z_to_bv 64 (s_size s))] ++ map (fun v => C4 (Z_to_bv 64 v)) (s_len s)
                 ++ map (fun v => C4 (Z_to_bv 64 v)) (s_pos s) ++ map (fun v => C4 (Z_to_bv 64 v)) (s_calls s)
                 ++ concat (map desc_cells (s_fds s))) = 1616%nat).
  { rewrite !cells_size_app, !map_C4_size, concat_desc_cells_size, LL, LP, LC, LF. reflexivity. }
  refine (conj (rw_cells_magree segs P m m' _ _ HM H0 _)
         (conj (rw_cells_magree segs P m m' _ _ HM H1 _)
         (conj (rw_cells_magree segs P m m' _ _ HM H2 _)
         (conj (rw_cells_magree segs P m m' _ _ HM H3 _)
         (conj (ex_intro _ junk (rw_cells_magree segs P m m' _ _ HM H4 _)) WF0))))).
  - intros a Ha. apply HP. cbn [cells_size csize] in Ha. lia.
  - intros a Ha. apply HP. rewrite SZ1 in Ha. lia.
  - intros a Ha. apply HP. cbn [cells_size csize] in Ha. lia.
  - intros a Ha. apply HP. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. lia.
  - intros a Ha. apply HP. cbn [cells_size csize] in Ha. lia.
Qed.

Lemma skipn_nth_cons : forall {A : Type} (l : list A) k d, (k < length l)%nat -> skipn k l = nth k l d :: skipn (S k) l.
Proof.
  intros A l. induction l as [|x l IH]; intros k d H; [cbn in H; lia|].
  destruct k as [|k]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.

 
Lemma sys_cells_slot : forall segs B m s i,
  sys_wf s -> 0 <= i < NFD ->
  sys_cells segs B m s <->
  (rw_cells segs m B [C1 (Z_to_bv 8 (b2z (s_absent s)))] /\
   rw_cells segs m (B + 8) [C8 (Z_to_bv 64 (s_size s))] /\
   rw_cells segs m (B + 16) (map (fun v => C4 (Z_to_bv 64 v)) (s_len s)) /\
   rw_cells segs m (B + 40) (map (fun v => C4 (Z_to_bv 64 v)) (s_pos s)) /\
   rw_cells segs m (B + 64) (map (fun v => C4 (Z_to_bv 64 v)) (s_calls s)) /\
   rw_cells segs m (B + 88) (concat (map desc_cells (firstn (Z.to_nat i) (s_fds s)))) /\
   rw_cells segs m (B + 88 + 24 * i) (desc_cells (fd_slot s i)) /\
   rw_cells segs m (B + 88 + 24 * (i + 1)) (concat (map desc_cells (skipn (S (Z.to_nat i)) (s_fds s)))) /\
   rw_cells segs m (PLAN_TAB B) [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))] /\
   rw_cells segs m (FBYTES B) [CB 1048576 (map (Z_to_bv 8) (s_bytes s))] /\
   (exists junk, rw_cells segs m (SINK B) [CB 4096 junk]) /\
   sys_wf s).
Proof.
  intros segs B m s i WF Hi.
  pose proof WF as WF0.
  destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ).
  unfold NFD in *. change (Z.to_nat 64) with 64%nat in LF.
  assert (SPLIT : s_fds s = firstn (Z.to_nat i) (s_fds s) ++ fd_slot s i :: skipn (S (Z.to_nat i)) (s_fds s)).
  { unfold fd_slot. rewrite <- (firstn_skipn (Z.to_nat i) (s_fds s)) at 1. f_equal.
    apply skipn_nth_cons. lia. }
  assert (LPRE : length (firstn (Z.to_nat i) (s_fds s)) = Z.to_nat i) by (rewrite firstn_length_le; lia).
  unfold sys_cells.
  rewrite SPLIT at 1.
  rewrite map_app, concat_app. cbn [map concat].
   
  rewrite (rw_cells_app segs m).
  rewrite (rw_cells_app segs m).
  rewrite (rw_cells_app segs m).
  rewrite (rw_cells_app segs m).
  rewrite (rw_cells_app segs m).
  rewrite (rw_cells_app segs m).
  cbn [cells_size csize]. rewrite !map_C4_size, LL, LP, LC.
  rewrite ?cells_size_app, ?concat_desc_cells_size, ?desc_cells_size, ?LPRE.
  replace (B + 8 + Z.of_nat 8) with (B + 16) by lia.
  replace (B + 16 + Z.of_nat (4 * 6)) with (B + 40) by lia.
  replace (B + 40 + Z.of_nat (4 * 6)) with (B + 64) by lia.
  replace (B + 64 + Z.of_nat (4 * 6)) with (B + 88) by lia.
  replace (B + 88 + Z.of_nat (24 * Z.to_nat i)) with (B + 88 + 24 * i) by lia.
  replace (B + 88 + 24 * i + Z.of_nat 24) with (B + 88 + 24 * (i + 1)) by lia.
  split.
  - intros (C0 & ((C8c & (CL & (CP & (CC & (CPRE & (CD & CPOST)))))) & CT & CBY & CS & W)).
    refine (conj C0 (conj (rwc_at _ _ _ _ _ _ C8c) (conj (rwc_at _ _ _ _ _ _ CL) (conj (rwc_at _ _ _ _ _ _ CP)
           (conj (rwc_at _ _ _ _ _ _ CC) (conj (rwc_at _ _ _ _ _ _ CPRE) (conj (rwc_at _ _ _ _ _ _ CD)
           (conj (rwc_at _ _ _ _ _ _ CPOST) (conj CT (conj CBY (conj CS W))))))))))); lia.
  - intros (C0 & C8c & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & CS & W).
    refine (conj C0 (conj (conj (rwc_at _ _ _ _ _ _ C8c) (conj (rwc_at _ _ _ _ _ _ CL) (conj (rwc_at _ _ _ _ _ _ CP)
           (conj (rwc_at _ _ _ _ _ _ CC) (conj (rwc_at _ _ _ _ _ _ CPRE) (conj (rwc_at _ _ _ _ _ _ CD)
           (rwc_at _ _ _ _ _ _ CPOST))))))) (conj CT (conj CBY (conj CS W))))); lia.
Qed.
