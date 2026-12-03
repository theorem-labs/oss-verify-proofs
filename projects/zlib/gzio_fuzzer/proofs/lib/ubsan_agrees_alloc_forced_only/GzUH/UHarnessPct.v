(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The cell after the loop's first [i] rounds: '%' made '!' below [i]. *)
Definition pct_upto (i : nat) (l : list Z) : list Z := no_percent (firstn i l) ++ skipn i l.

Lemma pct_upto_0 : forall l, pct_upto 0 l = l.
Proof. reflexivity. Qed.

Lemma pct_upto_cons : forall i y l, pct_upto (S i) (y :: l) = (if y =? 37 then 33 else y) :: pct_upto i l.
Proof. reflexivity. Qed.

Lemma pct_upto_length : forall i l, length (pct_upto i l) = length l.
Proof.
  induction i as [|i IH]; intros [|y l]; try reflexivity.
  rewrite pct_upto_cons. cbn [length]. rewrite IH. reflexivity.
Qed.

Lemma pct_upto_nth : forall i l, (i < length l)%nat -> nth_error (pct_upto i l) i = Some (nth i l 0).
Proof.
  induction i as [|i IH]; intros [|y l] H; cbn [length] in H; try lia; [reflexivity|].
  rewrite pct_upto_cons. cbn [nth_error nth]. apply IH. lia.
Qed.

Lemma pct_upto_S : forall i l, (i < length l)%nat ->
  pct_upto (S i) l = upd (pct_upto i l) i (if nth i l 0 =? 37 then 33 else nth i l 0).
Proof.
  induction i as [|i IH]; intros [|y l] H; cbn [length] in H; try lia; [reflexivity|].
  rewrite !pct_upto_cons. cbn [upd nth]. f_equal. apply IH. lia.
Qed.

Lemma upd_nth_same : forall {X} (l : list X) i x, nth_error l i = Some x -> upd l i x = l.
Proof.
  intros X l. induction l as [|y l IH]; intros [|i] x H; cbn [nth_error] in H; try discriminate.
  - injection H as ->. reflexivity.
  - cbn [upd]. f_equal. apply IH. exact H.
Qed.

Lemma map_upd : forall {X Y} (f : X -> Y) (l : list X) i x, map f (upd l i x) = upd (map f l) i (f x).
Proof.
  intros X Y f l. induction l as [|y l IH]; intros [|i] x; cbn [upd map]; try reflexivity.
  f_equal. apply IH.
Qed.

(** The loop at 0x1724c (UBSan's check that the index a0 is below ~cell; lbu a3, 0(a2); a3 == '%' ? sb '!' :
    skip; a0++, a2++; until a0 == s6): from round [i] with a0 = i, a2 = A + i and s6 = n, it leaves at 0x172a4
    with every '%' among the cell's first [n] bytes made '!', its writes inside [L, H). *)
Lemma pct_loop : forall (j i n : nat) (P : machine_state -> Prop) (m0 m : mem) (A L H : Z) (l : list Z) (na : word)
    (ra sp gp tp t0 t1 t2 s0v s1v a3 a4 a5 a6 a7 s2v s3v s4v s5v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (i + S j = n)%nat -> (n <= length l)%nat -> Forall (fun c => 0 <= c < 256) l ->
  L <= A -> A + Z.of_nat n <= H -> H < 2 ^ 63 -> 0 <= L -> Z.of_nat n < 2 ^ 32 -> 2 ^ 63 <= bv_unsigned na ->
  u8arr usegs m A (gz_bytes (pct_upto i l)) -> mem_inv usegs m -> munch [(L, H)] m0 m -> wmono usegs m0 m ->
  (forall (m' : mem) (a3' a4' : word), u8arr usegs m' A (gz_bytes (pct_upto n l)) -> mem_inv usegs m' ->
     munch [(L, H)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz (Z.of_nat n)) na (wz (A + Z.of_nat n)) a3' a4' a5 a6 a7
                          s2v s3v s4v s5v (wz (Z.of_nat n)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x173b4) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz (Z.of_nat i)) na (wz (A + Z.of_nat i)) a3 a4 a5 a6 a7
                       s2v s3v s4v s5v (wz (Z.of_nat n)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x17390) fc None m (seg_rom usegs)).
Proof.
  induction j as [|j IH]; intros i n P m0 m A L H l na ra sp gp tp t0 t1 t2 s0v s1v a3 a4 a5 a6 a7 s2v s3v s4v s5v
    s7v s8v s9v s10v s11v t3 t4 t5 t6 F fc HN HL LR HLA HAH HH HL0 HN32 HNA U MI MU WM K.
  all: assert (Hi : (i < length l)%nat) by lia.
  all: assert (BR : 0 <= nth i l 0 < 256) by (rewrite Forall_forall in LR; apply LR; apply nth_In; lia).
  all: assert (NTH : nth_error (gz_bytes (pct_upto i l)) (Z.to_nat (Z.of_nat i)) = Some (Z_to_bv 8 (nth i l 0)))
         by (rewrite Nat2Z.id; unfold gz_bytes; rewrite nth_error_map, pct_upto_nth by exact Hi; reflexivity).
  all: pose proof (u8arr_read usegs m A _ (Z.of_nat i) _ (wa (A + Z.of_nat i)) U NTH ltac:(lia) eq_refl) as RD.
  all: assert (LEN : length (gz_bytes (pct_upto i l)) = length l)
         by (unfold gz_bytes; rewrite length_map, pct_upto_length; reflexivity).
  (* UBSan's check of the index against ~cell *)
  all: step.
  all: if_cases K0; zify_cond K0; [exfalso; rewrite ?Z.mod_small in K0 by lia; lia |].
  all: step. all: step. all: step.
  all: rewrite (zxb_wz (nth i l 0)) by lia.
  all: if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  (* the byte is not '%': the cell stays; the byte is '%': '!' in its place *)
  all: lazymatch goal with
    | K1 : _ <> 37 |- _ =>
      assert (PS : pct_upto (S i) l = pct_upto i l)
        by (rewrite pct_upto_S by exact Hi; replace (nth i l 0 =? 37) with false by (symmetry; apply Z.eqb_neq; exact K1);
            apply upd_nth_same; apply pct_upto_nth; exact Hi);
      rewrite <- PS in U; clear PS RD NTH
    | K1 : _ = 37 |- _ =>
      step;
      pose proof (u8arr_store_ok usegs m A _ (Z.of_nat i) (wa (A + Z.of_nat i)) U ltac:(rewrite LEN; lia) eq_refl)
        as SOK;
      step;
      change (write_to_mem m (wz (A + Z.of_nat i)) (le1 (wz 33)))
        with (write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]);
      pose proof (u8arr_write usegs m A _ (Z.of_nat i) (Z_to_bv 8 (bv_unsigned (wz 33))) U ltac:(rewrite LEN; lia))
        as U1;
      pose proof (munch_write [(L, H)] m0 m (A + Z.of_nat i) [Z_to_bv 8 (bv_unsigned (wz 33))] MU
                    ltac:(lia) ltac:(cbn [length]; lia) ltac:(cbn [inside]; left; cbn [length]; lia)) as MU1;
      pose proof (wmono_write usegs m0 m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] WM) as WM1;
      pose proof (mem_inv_store usegs m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] MI SOK) as MI1;
      assert (PS : upd (gz_bytes (pct_upto i l)) (Z.to_nat (Z.of_nat i)) (Z_to_bv 8 (bv_unsigned (wz 33)))
                   = gz_bytes (pct_upto (S i) l))
        by (rewrite Nat2Z.id, pct_upto_S by exact Hi; rewrite K1; cbn [Z.eqb Pos.eqb];
            unfold gz_bytes; rewrite map_upd; reflexivity);
      rewrite PS in U1;
      clear U MU WM MI SOK RD NTH PS;
      set (m1 := write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]) in *;
      clearbody m1
    end.
  (* a0++, a2++, then the test against s6 *)
  all: step. all: step. all: step.
  all: try rewrite (unsigned_lit (Z.of_nat i)) by lia.
  all: try rewrite (unsigned_lit (A + Z.of_nat i)) by lia.
  all: replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
  all: replace (A + Z.of_nat i + 1) with (A + Z.of_nat (S i)) by lia.
  all: if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  all: try (exfalso; lia).
  (* the last round: the exit; another round: the loop's next *)
  all: first
    [ assert (EN : n = S i) by lia; rewrite EN in K |- *; eapply K; eassumption
    | eapply (IH (S i) n P m0); try eassumption; lia ].
Qed.

(** The loop from its first round (a0 = 0, a2 = A). *)
Lemma pct_loop0 : forall (j n : nat) (P : machine_state -> Prop) (m0 m : mem) (A L H : Z) (l : list Z) (na : word)
    (ra sp gp tp t0 t1 t2 s0v s1v a3 a4 a5 a6 a7 s2v s3v s4v s5v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (S j = n)%nat -> (n <= length l)%nat -> Forall (fun c => 0 <= c < 256) l ->
  L <= A -> A + Z.of_nat n <= H -> H < 2 ^ 63 -> 0 <= L -> Z.of_nat n < 2 ^ 32 -> 2 ^ 63 <= bv_unsigned na ->
  u8arr usegs m A (gz_bytes l) -> mem_inv usegs m -> munch [(L, H)] m0 m -> wmono usegs m0 m ->
  (forall (m' : mem) (a3' a4' : word), u8arr usegs m' A (gz_bytes (pct_upto n l)) -> mem_inv usegs m' ->
     munch [(L, H)] m0 m' -> wmono usegs m0 m' ->
     evt usegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz (Z.of_nat n)) na (wz (A + Z.of_nat n)) a3' a4' a5 a6 a7
                          s2v s3v s4v s5v (wz (Z.of_nat n)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x173b4) fc None m' (seg_rom usegs))) ->
  evt usegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz 0) na (wz A) a3 a4 a5 a6 a7
                       s2v s3v s4v s5v (wz (Z.of_nat n)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x17390) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HN HL LR HLA HAH HH HL0 HN32 HNA U MI MU WM K.
  replace (wz A) with (wz (A + Z.of_nat 0)) by (f_equal; lia).
  replace (wz 0) with (wz (Z.of_nat 0)) by reflexivity.
  eapply (pct_loop j 0 n P m0 m A L H l na); try eassumption; try lia.
  all: rewrite pct_upto_0; exact U.
Qed.

(** 11/4's helpers: the cell after the memset and the copy is the model's zero-filled cell; the format the loop
    leaves has no '%' (GzH/HarnessPct's text). *)
Lemma Forall_firstn_l : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof.
  intros P n. induction n as [|n IH]; intros [|x l] H; cbn [firstn]; try constructor.
  - inversion H; assumption.
  - apply IH. inversion H; assumption.
Qed.

Lemma firstn_S_nth : forall k (l : list Z), (k < length l)%nat -> firstn (S k) l = firstn k l ++ [nth k l 0].
Proof.
  induction k as [|k IH]; intros [|x l] H; cbn [length] in H; try lia; [reflexivity|].
  cbn [firstn nth app]. f_equal. apply IH. lia.
Qed.

Lemma cell_zero_vla : forall (d1 : list Z) (sz : Z) (nn szn : nat) (r : list byte),
  1 <= sz -> Z.of_nat szn = sz -> Z.of_nat nn = (if zlen d1 <? sz then zlen d1 else sz - 1) ->
  firstn szn (firstn nn d1 ++ map bv_unsigned (firstn (szn - nn) (skipn nn (repeat (Z_to_bv 8 0) szn)) ++ r))
  = vla_bytes (vla_peek sz d1) [].
Proof.
  intros d1 sz nn szn r Hsz Hszn Hnn.
  assert (Hle : (nn <= length d1)%nat /\ (nn <= szn - 1)%nat).
  { unfold zlen in Hnn. destruct (Z.ltb_spec (Z.of_nat (length d1)) sz); lia. }
  rewrite hp_skipn_repeat, hp_firstn_repeat, map_app, map_repeat.
  replace (Nat.min (szn - nn) (szn - nn)) with (szn - nn)%nat by lia.
  replace (bv_unsigned (Z_to_bv 8 0)) with 0 by reflexivity.
  rewrite firstn_app, firstn_all2 by (rewrite length_firstn; lia). rewrite length_firstn.
  replace (Nat.min nn (length d1)) with nn by lia.
  rewrite firstn_app, repeat_length, (firstn_all2 (repeat 0 (szn - nn))) by (rewrite repeat_length; lia).
  replace (szn - nn - (szn - nn))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
  unfold vla_bytes, vla_peek. cbv zeta. cbn [v_size v_copy app].
  replace (Z.to_nat (if sz <=? zlen d1 then sz - 1 else zlen d1)) with nn
    by (unfold zlen in *; destruct (Z.leb_spec sz (Z.of_nat (length d1))), (Z.ltb_spec (Z.of_nat (length d1)) sz); lia).
  replace (1 <=? sz) with true by (symmetry; apply Z.leb_le; lia).
  rewrite firstn_app, (firstn_all2 (n := Z.to_nat (sz - 1)) (firstn nn d1)) by (rewrite length_firstn; lia).
  rewrite length_firstn.
  replace (Nat.min nn (length d1)) with nn by lia.
  rewrite hp_firstn_repeat. rewrite <- app_assoc. f_equal.
  replace (Nat.min (Z.to_nat (sz - 1) - nn) (Z.to_nat (sz - 1))) with (Z.to_nat (sz - 1) - nn)%nat by lia.
  replace (szn - nn)%nat with ((Z.to_nat (sz - 1) - nn) + 1)%nat by lia.
  rewrite repeat_app. reflexivity.
Qed.

Lemma skipn_nth_cons : forall k (l : list Z), (k < length l)%nat -> skipn k l = nth k l 0 :: skipn (S k) l.
Proof.
  induction k as [|k IH]; intros [|x l] H; cbn [length] in H; try lia; [reflexivity|].
  cbn [skipn nth]. apply IH. lia.
Qed.

Lemma firstn_pct_upto : forall (cz : list Z) (szn : nat),
  (1 <= szn <= length cz)%nat -> nth (szn - 1) cz 0 = 0 ->
  firstn szn (pct_upto (szn - 1) cz) = no_percent (firstn szn cz).
Proof.
  intros cz szn H H0. unfold pct_upto.
  assert (LN : length (no_percent (firstn (szn - 1) cz)) = (szn - 1)%nat)
    by (unfold no_percent; rewrite length_map, length_firstn; lia).
  rewrite firstn_app, LN, (firstn_all2 (n := szn) (no_percent (firstn (szn - 1) cz))) by lia.
  replace (szn - (szn - 1))%nat with 1%nat by lia.
  assert (RS : firstn (S (szn - 1)) cz = firstn (szn - 1) cz ++ [nth (szn - 1) cz 0]) by (apply firstn_S_nth; lia).
  replace (S (szn - 1)) with szn in RS by lia. rewrite RS.
  rewrite (skipn_nth_cons (szn - 1) cz) by lia. cbn [firstn].
  unfold no_percent. rewrite map_app. cbn [map]. rewrite H0. reflexivity.
Qed.

Lemma lit_run_nopct : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt ->
  PrintfModel.lit_run (fmt ++ [0]) = fmt.
Proof.
  induction fmt as [|c f IH]; intros H; [reflexivity|].
  inversion H as [|? ? [Hc H37] Hf]; subst.
  cbn [app PrintfModel.lit_run].
  replace ((c =? 0) || (c =? 37)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia).
  rewrite IH by exact Hf. reflexivity.
Qed.

Lemma pass1_nopct : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt -> zlen fmt <= 2147483647 ->
  PrintfModel.pass1_ok (fmt ++ [0]) = true.
Proof.
  intros fmt H L. unfold PrintfModel.pass1_ok. rewrite lit_run_nopct by exact H.
  replace (skipn (length fmt) (fmt ++ [0])) with [0] by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  replace (Prelim.zlength fmt <=? PrintfModel.INT_MAX) with true; [reflexivity|].
  symmetry. apply Z.leb_le. unfold PrintfModel.INT_MAX. unfold zlen in L.
  unfold Prelim.zlength. lia.
Qed.

Lemma no_percent_range : forall l, Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256 /\ c <> 37) (no_percent l).
Proof.
  intros l H. unfold no_percent. induction H as [|x l Hx Hl IH]; cbn [map]; constructor; [|exact IH].
  destruct (Z.eqb_spec x 37); lia.
Qed.

Lemma upto_nul_nopct : forall l, Forall (fun c => 0 <= c < 256 /\ c <> 37) l ->
  Forall (fun c => 0 < c < 256 /\ c <> 37) (upto_nul l).
Proof.
  induction l as [|x l IH]; intros H; [constructor|].
  inversion H as [|? ? Hx Hl]; subst.
  cbn [upto_nul]. destruct (Z.eqb_spec x 0); [constructor|]. constructor; [lia | apply IH; exact Hl].
Qed.

Lemma nth_firstn_lt : forall i n (l : list Z), (i < n)%nat -> nth i (firstn n l) 0 = nth i l 0.
Proof.
  induction i as [|i IH]; intros [|n] [|x l] H; cbn [firstn nth]; try lia; try reflexivity.
  apply IH. lia.
Qed.

(** The model's zero-filled cell ends with its NUL. *)
Lemma vla_bytes_last : forall (v : vla), 1 <= v_size v ->
  nth (Z.to_nat (v_size v) - 1) (vla_bytes v []) 0 = 0 /\ length (vla_bytes v []) = Z.to_nat (v_size v).
Proof.
  intros v H1. unfold vla_bytes. cbv zeta.
  replace (1 <=? v_size v) with true by (symmetry; apply Z.leb_le; lia).
  assert (LF : length (firstn (Z.to_nat (v_size v - 1)) (v_copy v ++ [] ++ repeat 0 (Z.to_nat (v_size v - 1))))
               = Z.to_nat (v_size v - 1))
    by (rewrite length_firstn, !length_app, repeat_length; cbn [length]; lia).
  split.
  - rewrite app_nth2 by lia. rewrite LF. replace (Z.to_nat (v_size v) - 1 - Z.to_nat (v_size v - 1))%nat with 0%nat by lia.
    reflexivity.
  - rewrite length_app, LF. cbn [length]. lia.
Qed.
