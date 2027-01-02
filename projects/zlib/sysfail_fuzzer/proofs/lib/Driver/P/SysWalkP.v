(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SysWalkP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcAGlue.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma list6 : forall (l : list Z), length l = 6%nat -> exists x0 x1 x2 x3 x4 x5, l = [x0; x1; x2; x3; x4; x5].
Proof.
  intros l H. do 6 (destruct l as [|? l]; [cbn in H; lia|]). destruct l; [|cbn in H; lia].
  do 6 eexists. reflexivity.
Qed.

Lemma land_ones_range : forall x, 0 <= Z.land x 18446744073709551615 < 2 ^ 64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma Z_to_bv_land_ones : forall x, Z_to_bv 64 (Z.land x 18446744073709551615) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_mod. lia.
Qed.

Lemma Z_to_bv_unsigned_id : forall (b : bv 64), Z_to_bv 64 (bv_unsigned b) = b.
Proof.
  intros b. first [apply Z_to_bv_bv_unsigned
                  | apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range].
Qed.



Lemma sys_cells_set_slot : forall segs B P m m' s i d',
  sys_wf s -> 0 <= i < NFD -> desc_ok d' ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B + 88 + 24 * i <= a < B + 88 + 24 * i + 24) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' (B + 88 + 24 * i) (desc_cells d') ->
  sys_cells segs B m' (set_slot s i d').
Proof.
  intros segs B P m m' s i d' WF Hi OK HM HP SC SD.
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in *. change (Z.to_nat 64) with 64%nat in LF.
  assert (HL : (Z.to_nat i < length (s_fds s))%nat) by (rewrite LF; lia).
  assert (WF' : sys_wf (set_slot s i d')) by (apply sys_wf_set_slot; [unfold NFD; exact Hi | exact WF | exact OK]).
  assert (Hi' : 0 <= i < NFD) by (unfold NFD; exact Hi).
  apply (proj1 (sys_cells_slot segs B m s i WF Hi')) in SC.
  destruct SC as (CA & CSZ & CL & CP & CC & CPRE & _ & CPOST & CT & CBY & (junk & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (set_slot s i d') i WF' Hi')).
  rewrite (firstn_set_slot s i d' HL), (skipn_set_slot s i d' HL), (fd_slot_set_slot s i d' (proj1 Hi) HL).
  cbn [set_slot with_fds s_absent s_size s_len s_pos s_calls s_tab s_bytes].
  assert (LPRE : length (firstn (Z.to_nat i) (s_fds s)) = Z.to_nat i) by (rewrite firstn_length_le; lia).
  assert (LPOST : length (skipn (S (Z.to_nat i)) (s_fds s)) = (64 - S (Z.to_nat i))%nat) by (rewrite length_skipn; lia).
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj (rw_cells_magree segs P m m' _ _ HM CA _)
         (conj (rw_cells_magree segs P m m' _ _ HM CSZ _)
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj (rw_cells_magree segs P m m' _ _ HM CP _)
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj SD
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj (rw_cells_magree segs P m m' _ _ HM CBY _)
         (conj (ex_intro _ junk (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LP in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, LPRE in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, LPOST in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

 

 
Lemma rw_cells_same_bytes : forall segs m A cs cs',
  cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells segs m A cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' W Bq Sq [[_ H1] H2]. split; [split |].
  - exact W.
  - rewrite Bq. exact H1.
  - rewrite Sq. exact H2.
Qed.

Lemma mod64_mod32 : forall x, (x mod 2 ^ 64) mod 2 ^ 32 = x mod 2 ^ 32.
Proof.
  intros x. change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma le4_low : forall x y, x mod 2 ^ 32 = y mod 2 ^ 32 -> Mem.le4 (Z_to_bv 64 x) = Mem.le4 (Z_to_bv 64 y).
Proof.
  intros x y H. unfold Mem.le4. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- (Mem.Z_to_le_bytes_mod 4 (x mod 2 ^ 64) 32) by lia.
  rewrite <- (Mem.Z_to_le_bytes_mod 4 (y mod 2 ^ 64) 32) by lia.
  rewrite !mod64_mod32, H. reflexivity.
Qed.

Lemma rw_cells_C4_low : forall segs m A pre post x y, x mod 2 ^ 32 = y mod 2 ^ 32 ->
  rw_cells segs m A (pre ++ C4 (Z_to_bv 64 x) :: post) -> rw_cells segs m A (pre ++ C4 (Z_to_bv 64 y) :: post).
Proof.
  intros segs m A pre post x y H R. refine (rw_cells_same_bytes segs m A _ _ _ _ _ R).
  - destruct R as [[W _] _]. apply cells_wf_app in W. apply cells_wf_app. destruct W as [W1 [_ W2]].
    split; [exact W1 | split; [exact I | exact W2]].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite (le4_low x y H). reflexivity.
  - rewrite !cells_size_app. reflexivity.
Qed.

 
Lemma rw_cells_CB1_C1 : forall segs m A b, rw_cells segs m A [CB 1 [b]] -> rw_cells segs m A [C1 b].
Proof.
  intros segs m A b R. refine (rw_cells_same_bytes segs m A _ _ _ _ _ R); [cbn; tauto | reflexivity | reflexivity].
Qed.

 
Lemma nth_concat_rows : forall (tab : list (list Z)) k j,
  Forall (fun t => length t = 256%nat) tab -> (k < length tab)%nat -> (j < 256)%nat ->
  nth (256 * k + j) (concat tab) 0 = nth j (nth k tab []) 0.
Proof.
  induction tab as [|t tab IH]; intros k j HF Hk Hj; [cbn in Hk; lia |].
  inversion HF as [| ? ? Ht HF']; subst. cbn [concat].
  destruct k as [| k].
  - rewrite app_nth1 by lia. reflexivity.
  - rewrite app_nth2 by lia. rewrite Ht. replace (256 * S k + j - 256)%nat with (256 * k + j)%nat by lia.
    cbn [nth]. apply IH; [exact HF' | cbn in Hk; lia | exact Hj].
Qed.

Lemma firstn1_skipn : forall {A : Type} (l : list A) k d, (k < length l)%nat -> firstn 1 (skipn k l) = [nth k l d].
Proof. intros A l k d H. rewrite (skipn_nth_cons l k d H). reflexivity. Qed.

 
Lemma zext_byte : forall x, 0 <= x < 256 -> Z_to_bv 64 (bv_unsigned (Z_to_bv 8 x)) = Z_to_bv 64 x.
Proof.
  intros x Hx. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. exact Hx.
Qed.

 
Lemma tick_low : forall p, 0 <= p < 2 ^ 32 ->
  (bv_unsigned (sx32 (Z_to_bv 64 p)) + 1) mod 2 ^ 32 = m32 (p + 1) mod 2 ^ 32.
Proof.
  intros p Hp. rewrite (sx32_u32_val p Hp). unfold m32. rewrite Z.mod_mod by lia.
  destruct (p <? 2 ^ 31); [reflexivity |].
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma sys_cells_counts : forall segs B P m m' s p c,
  sys_wf (with_counts s p c) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B + 40 <= a < B + 88) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' (B + 40) (map (fun v => C4 (Z_to_bv 64 v)) p) ->
  rw_cells segs m' (B + 64) (map (fun v => C4 (Z_to_bv 64 v)) c) ->
  sys_cells segs B m' (with_counts s p c).
Proof.
  intros segs B P m m' s p c WF' HM HP SC HPp HPc.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (CA & CSZ & CL & CP & CC & CPRE & CD & CPOST & CT & CBY & (junk & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (with_counts s p c) 0 WF' H0)).
  cbn [with_counts s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes].
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in LF. change (Z.to_nat 64) with 64%nat in LF.
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj (rw_cells_magree segs P m m' _ _ HM CA _)
         (conj (rw_cells_magree segs P m m' _ _ HM CSZ _)
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj HPp
         (conj HPc
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj (rw_cells_magree segs P m m' _ _ HM CD _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj (rw_cells_magree segs P m m' _ _ HM CBY _)
         (conj (ex_intro _ junk (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size in Ha.
    replace (length (firstn (Z.to_nat 0) (s_fds s))) with 0%nat in Ha by reflexivity. exfalso. lia.
  - intros a Ha. rewrite desc_cells_size in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, length_skipn, LF in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.
