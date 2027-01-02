(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate GzRdOpsRdUP to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzReadM GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac brboth K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K
  end.

 
Lemma rd_zx32_small : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x Hx. unfold zx32.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with 18446744073709551616; lia).
  rewrite Z.mod_small by lia. reflexivity.
Qed.

 
Lemma rd_swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap. change (bv_half_modulus 32) with 2147483648.
  rewrite bv_wrap_small by (change (bv_modulus 32) with 4294967296; lia). lia.
Qed.

 
Lemma rd_signed64_small : forall x, 0 <= x < 2^63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x Hx. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap.
  change (bv_half_modulus 64) with 9223372036854775808.
  rewrite (bv_wrap_small 64 x) by (change (bv_modulus 64) with 18446744073709551616; lia).
  rewrite bv_wrap_small by (change (bv_modulus 64) with 18446744073709551616; lia). lia.
Qed.



Lemma rd_skipn_nth : forall {A} (l : list A) j d, (j < length l)%nat -> skipn j l = nth j l d :: skipn (S j) l.
Proof.
  intros A l. induction l as [|x l IH]; intros j d H; cbn in H; [lia|].
  destruct j as [|j]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma rd_firstn_add : forall {A} (l : list A) a b, firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A l a. revert l. induction a as [|a IH]; intros l b; [reflexivity|].
  destruct l as [|x l]; [destruct b; reflexivity|]. cbn [Nat.add firstn skipn app]. f_equal. apply IH.
Qed.

Lemma rd_firstn_one : forall {A} (l : list A) d, (0 < length l)%nat -> firstn 1 l = [nth 0 l d].
Proof. intros A [|x l] d H; cbn in *; [lia | reflexivity]. Qed.

Lemma rd_firstn_snoc : forall {A} (l : list A) j d, (j < length l)%nat -> firstn (S j) l = firstn j l ++ [nth j l d].
Proof.
  intros A l j d H. replace (S j) with (j + 1)%nat by lia. rewrite rd_firstn_add. f_equal.
  rewrite (rd_skipn_nth l j d) by exact H. reflexivity.
Qed.

 
Lemma rd_slide_cut : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  firstn (w - k) o = firstn (n - k - 1) o ++ [nth (n - k - 1) o d] ++ firstn (w - n - 1) (skipn (n - k) o)
                     ++ [nth (w - k - 1) o d].
Proof.
  intros A o w n k d Lo Hk Hn.
  replace (w - k)%nat with ((n - k - 1) + (S ((w - n - 1) + 1)))%nat by lia.
  rewrite rd_firstn_add. f_equal.
  rewrite (rd_skipn_nth o (n - k - 1) d) by lia. cbn [firstn]. cbn [app]. f_equal.
  replace (S (n - k - 1)) with (n - k)%nat by lia.
  rewrite rd_firstn_add. f_equal.
  rewrite skipn_skipn. rewrite (rd_skipn_nth o ((w - n - 1) + (n - k)) d) by lia. cbn [firstn].
  f_equal. f_equal. lia.
Qed.

 
Lemma rd_slide_pre : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  firstn (w - S k) o = firstn (n - k - 1) o ++ [nth (n - k - 1) o d] ++ firstn (w - n - 1) (skipn (n - k) o).
Proof.
  intros A o w n k d Lo Hk Hn.
  replace (w - S k)%nat with ((n - k - 1) + (S (w - n - 1)))%nat by lia.
  rewrite rd_firstn_add. f_equal.
  rewrite (rd_skipn_nth o (n - k - 1) d) by lia. cbn [firstn app]. f_equal.
  replace (S (n - k - 1)) with (n - k)%nat by lia. reflexivity.
Qed.

Lemma rd_slide_tail : forall {A} (o : list A) (n k : nat) (d : A), (k < n)%nat -> (n <= length o)%nat ->
  firstn (S k) (skipn (n - S k) o) = nth (n - k - 1) o d :: firstn k (skipn (n - k) o).
Proof.
  intros A o n k d Hk Hn.
  replace (n - S k)%nat with (n - k - 1)%nat by lia.
  rewrite (rd_skipn_nth o (n - k - 1) d) by lia. cbn [firstn]. f_equal.
  replace (S (n - k - 1)) with (n - k)%nat by lia. reflexivity.
Qed.

 
Lemma rd_ltu_small : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> bv_ltu (Z_to_bv 64 x) (Z_to_bv 64 y) = (x <? y).
Proof.
  intros x y Hx Hy. unfold bv_ltu.
  rewrite !Z_to_bv_unsigned, !bv_wrap_small by (change (bv_modulus 64) with 18446744073709551616; lia). reflexivity.
Qed.



Lemma rd_split2 : forall m A cs1 cs2, rw_cells DPSImg.psegsS m A (cs1 ++ cs2) ->
  rw_cells DPSImg.psegsS m A cs1 /\ rw_cells DPSImg.psegsS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.
Lemma rd_join2 : forall m A cs1 cs2, rw_cells DPSImg.psegsS m A cs1 ->
  rw_cells DPSImg.psegsS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells DPSImg.psegsS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [Lt|Ge]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.
Lemma rd_cells_base : forall m A B cs, rw_cells DPSImg.psegsS m A cs -> A = B -> rw_cells DPSImg.psegsS m B cs.
Proof. intros m A B cs H E. subst B. exact H. Qed.

 
Lemma rd_split2_tail_empty : forall m A cs B, rw_cells DPSImg.psegsS m A cs -> B = A + Z.of_nat (cells_size cs) ->
  rw_cells DPSImg.psegsS m B [CB 0 []].
Proof.
  intros m A cs B H E. subst B.
  assert (H2 : rw_cells DPSImg.psegsS m A (cs ++ [CB 0 []])).
  { eapply rw_cells_recast; [exact H | | |].
    - apply cells_wf_app. split; [destruct H as [[Hwf _] _]; exact Hwf | cbn; split; [reflexivity | exact I]].
    - rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - rewrite cells_size_app. cbn [cells_size csize]. lia. }
  exact (proj2 (rd_split2 _ _ _ _ H2)).
Qed.

 
Lemma rd_slide_recut : forall m (A : Z) (o : list byte) (w n k : nat) (d : byte), length o = w -> (k < n)%nat -> (n < w)%nat ->
  rw_cells DPSImg.psegsS m A [CB (w - k) (firstn (w - k) o)] ->
  rw_cells DPSImg.psegsS m A [CB (n - k - 1) (firstn (n - k - 1) o); C1 (nth (n - k - 1) o d);
                              CB (w - n - 1) (firstn (w - n - 1) (skipn (n - k) o)); C1 (nth (w - k - 1) o d)].
Proof.
  intros m A o w n k d Lo Hk Hn H. eapply rw_cells_recast; [exact H | | |].
  - cbn [cells_wf cell_wf]. rewrite !length_firstn, length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite (rd_slide_cut o w n k d Lo Hk Hn). reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rd_slide_rejoin_pre : forall m (A : Z) (o : list byte) (w n k : nat) (d : byte), length o = w -> (k < n)%nat -> (n < w)%nat ->
  rw_cells DPSImg.psegsS m A [CB (n - k - 1) (firstn (n - k - 1) o); C1 (nth (n - k - 1) o d);
                              CB (w - n - 1) (firstn (w - n - 1) (skipn (n - k) o))] ->
  rw_cells DPSImg.psegsS m A [CB (w - S k) (firstn (w - S k) o)].
Proof.
  intros m A o w n k d Lo Hk Hn H. eapply rw_cells_recast; [exact H | | |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite (rd_slide_pre o w n k d Lo Hk Hn). reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rd_slide_rejoin_tail : forall m (A : Z) (o : list byte) (w n k : nat) (d : byte), length o = w -> (k < n)%nat -> (n < w)%nat ->
  rw_cells DPSImg.psegsS m A [C1 (nth (n - k - 1) o d); CB k (firstn k (skipn (n - k) o))] ->
  rw_cells DPSImg.psegsS m A [CB (S k) (firstn (S k) (skipn (n - S k) o))].
Proof.
  intros m A o w n k d Lo Hk Hn H. eapply rw_cells_recast; [exact H | | |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite (rd_slide_tail o n k d Hk) by lia. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma rd_slide_lastcut : forall m (A : Z) (o : list byte) (w n : nat) (d : byte), length o = w -> (0 < n)%nat -> (n < w)%nat ->
  rw_cells DPSImg.psegsS m A [CB (w - n) (firstn (w - n) o)] ->
  rw_cells DPSImg.psegsS m A [CB (w - n - 1) (firstn (w - n - 1) o); C1 (nth (w - n - 1) o d)].
Proof.
  intros m A o w n d Lo Hn0 Hn H. eapply rw_cells_recast; [exact H | | |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    replace (w - n)%nat with (S (w - n - 1)) by lia. rewrite (rd_firstn_snoc o (w - n - 1) d) by lia.
    replace (S (w - n - 1) - 1)%nat with (w - n - 1)%nat by lia. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rd_slide_final : forall m (A : Z) (o : list byte) (w n : nat) (c : byte), length o = w -> (n < w)%nat ->
  rw_cells DPSImg.psegsS m A [CB (w - n - 1) (firstn (w - n - 1) o); C1 c; CB n (firstn n o)] ->
  rw_cells DPSImg.psegsS m A [CB w (firstn (w - n - 1) o ++ [c] ++ firstn n o)].
Proof.
  intros m A o w n c Lo Hn H. eapply rw_cells_recast; [exact H | | |].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_firstn. cbn [length]. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Section RdU.
  Context {rc : runConstT}.

  

  Lemma gzungetc_entry48_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a1 = p -> 0 < p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_how g < 2^31 -> -2^31 <= gz_have g < 2^31 -> ~ (gz_how g = 0 /\ gz_have g = 0) ->
    stk DPSImg.psegsS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv DPSImg.psegsS m ->
    (forall (m1 : mem) (a0' a1' : word),
       munch [(q - 32, q)] m m1 -> Frame.wmono DPSImg.psegsS m m1 -> mem_inv DPSImg.psegsS m1 ->
       stk DPSImg.psegsS m1 lo (q - 32) -> rw_cells DPSImg.psegsS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
       evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc None m1 (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzungetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha1 Hp0 Hmode Hc L1 L2 L3 L4 HW HH HNL ST LOq Q64 HAP MI HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Ea1 : a1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Ea1.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. br_f K0.
    zstep. zstep. zstep. zstep. zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_how g)) by lia. zstep. brboth K1.
    - rewrite <- Ea1. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR].
    - zstep. rewrite (sx32_small (gz_have g)) by lia. zstep. brboth K2.
      + rewrite <- Ea1. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR].
      + exfalso. zify_cond K1. zify_cond K2. apply HNL. lia.
  Qed.

  

  Lemma gzungetc_look_call_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a1 = p -> 0 < p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_how g = 0 -> gz_have g = 0 ->
    stk DPSImg.psegsS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv DPSImg.psegsS m ->
    (forall (m1 : mem) (a1' : word),
       munch [(q - 32, q)] m m1 -> Frame.wmono DPSImg.psegsS m m1 -> mem_inv DPSImg.psegsS m1 ->
       stk DPSImg.psegsS m1 lo (q - 32) -> rw_cells DPSImg.psegsS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
       evt DPSImg.psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a1 a1' a2 a3
                                    a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrPS.f_gz_look) fc None m1 (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzungetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha1 Hp0 Hmode Hc L1 L2 L3 L4 HW HH ST LOq Q64 HAP MI HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HW, HH in Hc. unfold GZ_READ in Hc.
    assert (Ea1 : a1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Ea1.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. br_f K0.
    zstep. zstep. zstep. zstep. zstep. zstep. brc.
    zstep. zstep. brc.
    zstep. zstep. brc.
    zstep. zstep.
    rewrite <- Ea1. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR].
  Qed.

  

  Lemma gzungetc_serious_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 -> gz_again g = 0 -> gz_size g = 0 ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a1' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HE HE0 HE5 HAG HSZ ST FR LOq Q64 HAP MI HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HAG, HSZ in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. rewrite (sx32_small (gz_err g)) by lia. zstep. br_f K1.
    zstep. br_f K2.
    zstep. zstep. brc.
    zstep. zstep. brc.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| reflexivity].
  Qed.

   
  Lemma gzungetc_pass68_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 -> -2^31 <= gz_size g < 2^31 ->
    ~ (gz_err g <> 0 /\ gz_err g <> -5 /\ gz_again g = 0 /\ gz_size g = 0) ->
    (forall a0' a1',
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HE HA HS HNR HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. rewrite (sx32_small (gz_err g)) by lia. zstep. brboth K1.
    - rewrite <- Es1. apply HP.
    - zstep. brboth K2.
      + rewrite <- Es1. apply HP.
      + zstep. rewrite (sx32_small (gz_again g)) by lia. zstep. brboth K3.
        * rewrite <- Es1. apply HP.
        * zstep. rewrite (sx32_small (gz_size g)) by lia. zstep. brboth K4.
          -- exfalso. zify_cond K1. zify_cond K2. zify_cond K3. zify_cond K4. apply HNR. lia.
          -- rewrite <- Es1. apply HP.
  Qed.

   
  Lemma gzungetc_err_call_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_again g < 2^31 -> gz_again g <> 0 ->
    (forall a1' a2' : word, a1' = Z_to_bv 64 0 -> a2' = Z_to_bv 64 0 ->
       evt DPSImg.psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) sp gp tp t0 t1 t2 s0 s1 s1 a1' a2' a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HA HA0 HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. rewrite (sx32_small (gz_again g)) by lia. zstep. br_f K1.
    zstep. zstep. zstep. zstep.
    rewrite <- Es1. eapply HP; reflexivity.
  Qed.

   
  Lemma gzungetc_noagain_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_again g = 0 ->
    (forall a0' : word,
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HAG HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HAG in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. brc.
    rewrite <- Es1. apply HP.
  Qed.

   
  Lemma gzungetc_noskip_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_skip g = 0 ->
    (forall a0' : word,
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HSK HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HSK in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. brc.
    rewrite <- Es1. apply HP.
  Qed.

   
  Lemma gzungetc_cneg_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (P : machine_state -> Prop),
    bv_signed s0 < 0 ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1 a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hc0 ST FR LOq Q64 MI HP.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    assert (Hlt : bv_lts s0 (Z_to_bv 64 0) = true).
    { unfold bv_lts. apply Z.ltb_lt. change (bv_signed (Z_to_bv 64 0)) with 0. exact Hc0. }
    zstep. rewrite Hlt. cbv iota.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| reflexivity].
  Qed.

  

  Lemma gzungetc_pushe_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b : byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = 0 -> 0 < gz_size g <= 65536 -> 0 <= oa ->
    rw_cells DPSImg.psegsS m (oa + 2 * gz_size g - 1) [C1 b] ->
    oa + 2 * gz_size g <= lo -> lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo ->
    (oa + 2 * gz_size g <= p \/ p + 248 <= oa + 2 * gz_size g - 1) ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a1' a2' : word),
       munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa + 2 * gz_size g - 1, oa + 2 * gz_size g)] m m' ->
       Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g))
                                      pa ma ia oa (oa + (2 * gz_size g - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells DPSImg.psegsS m' (oa + 2 * gz_size g - 1) [C1 (Z_to_bv 8 (bv_unsigned s0))] ->
       a0' = s0 ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2' a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 336)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HSZ HO0 Hb HOB LOq Q64 HP0 HAP HOP ST FR MI HP.
    replace (oa + 2 * gz_size g - 1) with (oa + 2 * gz_size g + -1) in HP by lia.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HHV in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    assert (E2 : Z.shiftr (Z.shiftl (bv_unsigned (sx32 (Z_to_bv 64 (gz_size g)))) 33 mod 18446744073709551616) 32
                 = 2 * gz_size g).
    { rewrite (sx32_small (gz_size g)) by lia. rewrite Z_to_bv_unsigned, bv_wrap_small
        by (change (bv_modulus 64) with 18446744073709551616; lia).
      rewrite Z.shiftl_mul_pow2 by lia. change (2^33) with 8589934592.
      rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296.
      replace (gz_size g * 8589934592) with ((2 * gz_size g) * 4294967296) by lia.
      rewrite Z.div_mul by lia. reflexivity. }
    replace (oa + 2 * gz_size g - 1) with (oa + 2 * gz_size g + -1) in Hb, HOP by lia.
    pose proof (munch_refl [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa + 2 * gz_size g + -1, oa + 2 * gz_size g)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite E2.
    zstep. zstep. zstep. zstep.
    

    change (le1 s0) with [Z_to_bv 8 (bv_unsigned s0)].
    mem_after_store_opt.
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| | eassumption | reflexivity].
     
    lazymatch goal with H : rw_cells _ ?mm p _ |- rw_cells _ ?mm p _ => rename H into HcW end.
    unfold gz_cells, gz_next_live, gz_rd, pick.
    cbn [gz_have gz_next gz_pos gz_mode gz_again gz_past gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_past].
    rewrite Hmode. cbn [Z.ltb Z.compare]. unfold GZ_READ.
    replace (oa + (2 * gz_size g - 1)) with (oa + 2 * gz_size g + -1) by lia.
    replace (gz_pos g - 1) with (gz_pos g + -1) by lia.
    exact HcW.
  Qed.

   
  Lemma gzungetc_have0_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    0 <= bv_signed s0 -> gz_have g = 0 ->
    (forall a1' : word,
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 336)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 Hc0 HHV HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HHV in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    assert (Hge : bv_lts s0 (Z_to_bv 64 0) = false).
    { unfold bv_lts. apply Z.ltb_ge. change (bv_signed (Z_to_bv 64 0)) with 0. exact Hc0. }
    zstep. rewrite Hge. cbv iota.
    zstep. zstep. brc.
    rewrite <- Es1. apply HP.
  Qed.

  

  Lemma gzungetc_test_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    0 <= bv_signed s0 -> 0 < gz_have g < 2^31 -> 0 < gz_size g <= 65536 ->
    (gz_have g = 2 * gz_size g -> forall a0' a1' a2' : word,
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 292)) fc None m (seg_rom DPSImg.psegsS))) ->
    (gz_have g <> 2 * gz_size g -> forall a0' a1' a2' : word, a0' = Z_to_bv 64 (2 * gz_size g) -> a1' = Z_to_bv 64 (gz_have g) ->
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 376)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 Hc0 HHV HSZ HPF HPR.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    replace (0 <? gz_have g) with true in Hc by (symmetry; apply Z.ltb_lt; lia).
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    assert (Hge : bv_lts s0 (Z_to_bv 64 0) = false).
    { unfold bv_lts. apply Z.ltb_ge. change (bv_signed (Z_to_bv 64 0)) with 0. exact Hc0. }
    assert (E3 : bv_swrap 32 (Z.shiftl (bv_unsigned (sx32 (Z_to_bv 64 (gz_size g)))) 1) = 2 * gz_size g).
    { rewrite (sx32_small (gz_size g)) by lia.
      rewrite Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with 18446744073709551616; lia).
      rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite rd_swrap32_small by lia. lia. }
    assert (E4 : bv_swrap 32 (gz_have g + 0) = gz_have g) by (rewrite Z.add_0_r; apply rd_swrap32_small; lia).
    zstep. rewrite Hge. cbv iota.
    zstep. zstep. rewrite (rd_zx32_small (gz_have g)) by lia. br_f K1.
    zstep. zstep. zstep. zstep. rewrite E3, E4. brboth K2.
    - rewrite <- Es1. eapply HPR; [| reflexivity | reflexivity]. intros E. zify_cond K2. lia.
    - rewrite <- Es1. apply HPF. zify_cond K2. lia.
  Qed.

  

  Lemma gzungetc_full_serious_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a1' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 292)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HE HE0 HE5 ST FR LOq Q64 HAP MI HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. rewrite (sx32_small (gz_err g)) by lia. zstep. br_f K1.
    zstep. zstep. br_t K2.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| reflexivity].
  Qed.

  

  Lemma gzungetc_full_err_call_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_err g = 0 \/ gz_err g = -5 ->
    (forall a1' a2' : word, a1' = Z_to_bv 64 (-3) -> a2' = Z_to_bv 64 AddrPS.a_gzungetc_1 ->
       evt DPSImg.psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 328)) sp gp tp t0 t1 t2 s0 s1 s1 a1' a2' a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 292)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HE HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    destruct HE as [HE|HE]; rewrite HE in Hc.
    - zstep. zstep. brc.
      do 5 zstep.
      rewrite <- Es1. eapply HP; reflexivity.
    - zstep. zstep. brc. zstep. zstep. brc.
      do 5 zstep.
      rewrite <- Es1. eapply HP; reflexivity.
  Qed.

   
  Lemma gzungetc_after_full_err_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (P : machine_state -> Prop),
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1 a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 328)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros ST FR LOq Q64 MI HP.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| reflexivity].
  Qed.

  

  Lemma gzungetc_push_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b : byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    0 < gz_have g < 2^31 - 1 -> 0 < gz_next g -> gz_next g + gz_have g <= 2 * gz_size g -> gz_size g <= 65536 ->
    a1 = Z_to_bv 64 (gz_have g) -> 0 <= oa ->
    rw_cells DPSImg.psegsS m (oa + gz_next g - 1) [C1 b] ->
    oa + 2 * gz_size g <= lo -> lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo ->
    (oa + gz_next g <= p \/ p + 248 <= oa + gz_next g - 1) ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a1' a2' a3' a4' : word),
       munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa + gz_next g - 1, oa + gz_next g)] m m' ->
       Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))
                                      pa ma ia oa (oa + (gz_next g - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells DPSImg.psegsS m' (oa + gz_next g - 1) [C1 (Z_to_bv 8 (bv_unsigned s0))] ->
       a0' = s0 ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2' a3' a4' a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 376)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HNX HNH HSZ Ea1 HO0 Hb HOB LOq Q64 HP0 HAP HOP ST FR MI HP.
    subst a1.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    replace (0 <? gz_have g) with true in Hc by (symmetry; apply Z.ltb_lt; lia).
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    replace (oa + gz_next g - 1) with (oa + gz_next g + -1) in Hb, HOP, HP by lia.
    pose proof (munch_refl [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa + gz_next g + -1, oa + gz_next g)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. zstep. br_f K1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    change (le1 s0) with [Z_to_bv 8 (bv_unsigned s0)].
    mem_after_store_opt.
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| | eassumption | reflexivity].
    lazymatch goal with H : rw_cells _ ?mm p _ |- rw_cells _ ?mm p _ => rename H into HcW end.
    unfold gz_cells, gz_next_live, gz_rd, pick.
    cbn [gz_have gz_next gz_pos gz_mode gz_again gz_past gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_past].
    rewrite Hmode. unfold GZ_READ.
    replace (0 <? gz_have g + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (oa + (gz_next g - 1)) with (oa + gz_next g + -1) by lia.
    replace (gz_pos g - 1) with (gz_pos g + -1) by lia.
    exact HcW.
  Qed.

  


   
  Lemma gzungetc_skipent_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    0 < gz_skip g < 2^63 ->
    (forall a0' s2' : word, a0' = Z_to_bv 64 (gz_skip g) -> s2' = Z_to_bv 64 (-1) ->
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HSK HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. br_f K1.
    zstep. zstep.
    rewrite <- Es1. eapply HP; reflexivity.
  Qed.

  

  Lemma gzungetc_skiphave_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    0 < gz_have g < 2^31 -> 0 < gz_skip g < 2^63 -> a0 = Z_to_bv 64 (gz_skip g) -> mem_inv DPSImg.psegsS m ->
    (gz_skip g <= gz_have g -> forall (m' : mem) (a0' a1' a2' a3' a4' : word),
       munch [(p, p + 24); (p + 112, p + 120)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' ->
       rw_cells DPSImg.psegsS m' p (gz_cells (GzReadM.gz_set_xfer (gz_have g - gz_skip g) (gz_next g + gz_skip g) (gz_pos g + gz_skip g) 0 g)
                                      pa ma ia oa (oa + (gz_next g + gz_skip g)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m' (seg_rom DPSImg.psegsS))) ->
    (gz_have g < gz_skip g -> forall (m' : mem) (a0' a1' a2' a3' a4' : word), a0' = Z_to_bv 64 (gz_skip g - gz_have g) ->
       munch [(p, p + 24); (p + 112, p + 120)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' ->
       rw_cells DPSImg.psegsS m' p (gz_cells (GzReadM.gz_set_xfer 0 (gz_next g + gz_have g) (gz_pos g + gz_have g) (gz_skip g - gz_have g) g)
                                      pa ma ia oa (oa + (gz_next g + gz_have g)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HSK Ea0 MI HPD HPL. subst a0.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    replace (0 <? gz_have g) with true in Hc by (symmetry; apply Z.ltb_lt; lia).
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    pose proof (munch_refl [(p, p + 24); (p + 112, p + 120)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. rewrite (rd_zx32_small (gz_have g)) by lia. br_f K1.
    zstep. zstep.
    destruct (Z_lt_ge_dec (gz_skip g) (gz_have g)) as [HLT|HGE].
    -  
      assert (Hlt : bv_lts (Z_to_bv 64 (gz_skip g)) (Z_to_bv 64 (gz_have g)) = true).
      { unfold bv_lts. apply Z.ltb_lt. rewrite !rd_signed64_small by lia. exact HLT. }
      rewrite Hlt. cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small (gz_skip g)) by lia. rewrite (rd_swrap32_small (gz_have g - gz_skip g)) by lia.
      replace (gz_skip g + - gz_skip g) with 0 by lia.
      zstep. zstep. zstep. zstep. zstep. brc.
      rewrite <- Es1. eapply HPD; [lia | exact MU | exact WM | exact MI |].
      lazymatch goal with H : rw_cells _ ?mm p _ |- rw_cells _ ?mm p _ => rename H into HcW end.
      unfold gz_cells, gz_next_live, gz_rd, pick.
      cbn [gz_have gz_next gz_pos gz_skip gz_mode gz_set_x GzReadM.gz_set_xfer gz_set_skip gz_set_pos gz_set_next gz_set_have].
      rewrite Hmode. unfold GZ_READ.
      replace (oa + (gz_next g + gz_skip g)) with (oa + gz_next g + gz_skip g) by lia.
      destruct (0 <? gz_have g - gz_skip g); exact HcW.
    -  
      assert (Hge : bv_lts (Z_to_bv 64 (gz_skip g)) (Z_to_bv 64 (gz_have g)) = false).
      { unfold bv_lts. apply Z.ltb_ge. rewrite !rd_signed64_small by lia. lia. }
      rewrite Hge. cbv iota.
      zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small (gz_have g)) by lia. rewrite Z.sub_diag.
      rewrite (rd_swrap32_small 0) by lia.
      destruct (Z.eq_dec (gz_skip g) (gz_have g)) as [EQ|NE].
      +  
        replace (gz_skip g + - gz_have g) with 0 by lia.
        zstep. zstep. zstep. zstep. zstep. brc.
        rewrite <- Es1. eapply HPD; [lia | exact MU | exact WM | exact MI |].
        lazymatch goal with H : rw_cells _ ?mm p _ |- rw_cells _ ?mm p _ => rename H into HcW end.
        unfold gz_cells, gz_next_live, gz_rd, pick.
        cbn [gz_have gz_next gz_pos gz_skip gz_mode gz_set_x GzReadM.gz_set_xfer gz_set_skip gz_set_pos gz_set_next gz_set_have].
        rewrite Hmode. unfold GZ_READ. rewrite EQ, Z.sub_diag.
        replace (oa + (gz_next g + gz_have g)) with (oa + gz_next g + gz_have g) by lia.
        destruct (0 <? 0); exact HcW.
      +  
        zstep. zstep. zstep. zstep. zstep. br_f K2.
        rewrite <- Es1. eapply HPL; [lia | f_equal; lia | exact MU | exact WM | exact MI |].
        lazymatch goal with H : rw_cells _ ?mm p _ |- rw_cells _ ?mm p _ => rename H into HcW end.
        unfold gz_cells, gz_next_live, gz_rd, pick.
        cbn [gz_have gz_next gz_pos gz_skip gz_mode gz_set_x GzReadM.gz_set_xfer gz_set_skip gz_set_pos gz_set_next gz_set_have].
        rewrite Hmode. unfold GZ_READ.
        replace (oa + (gz_next g + gz_have g)) with (oa + gz_next g + gz_have g) by lia.
        replace (gz_skip g - gz_have g) with (gz_skip g + - gz_have g) by lia.
        destruct (0 <? 0); exact HcW.
  Qed.

  

  Lemma gzungetc_skipfetch_call_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = 0 -> -2^31 <= gz_eof g < 2^31 -> -2^31 <= gz_avail_in g < 2^31 -> (gz_eof g = 0 \/ gz_avail_in g <> 0) ->
    (forall a1' : word,
       evt DPSImg.psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 244)) sp gp tp t0 t1 t2 s0 s1 s1 a1' a2 a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrPS.f_gz_fetch) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HEF HAI HNE HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HHV in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_eof g)) by lia. zstep. brboth K1.
    - zstep. zstep. rewrite <- Es1. apply HP.
    - zstep. rewrite (sx32_small (gz_avail_in g)) by lia. zstep. brboth K2.
      + exfalso. zify_cond K1. zify_cond K2. destruct HNE; lia.
      + zstep. zstep. rewrite <- Es1. apply HP.
  Qed.

  

  Lemma gzungetc_after_fetch_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p frc : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    a0 = Z_to_bv 64 frc -> (frc = 0 \/ frc = -1) -> s2 = Z_to_bv 64 (-1) ->
    0 <= gz_have g < 2^31 -> 0 <= gz_skip g < 2^63 ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv DPSImg.psegsS m ->
    (frc = -1 -> gz_have g = 0 -> forall (m' : mem) (a0' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1 a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    (~ (frc = -1 /\ gz_have g = 0) -> gz_skip g <> 0 -> forall a0' : word, a0' = Z_to_bv 64 (gz_skip g) ->
       evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS))) ->
    (~ (frc = -1 /\ gz_have g = 0) -> gz_skip g = 0 -> forall a0' : word,
       evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 244)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 Ea0 HRC Es2 HHV HSK ST FR LOq Q64 HAP MI HPX HPC HPD.
    subst a0 s2.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    assert (Hrest : ~ (frc = -1 /\ gz_have g = 0) -> forall a0x : word,
      evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 p) a0x a1 a2 a3 a4 a5 a6
                                   a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 (AddrPS.f_gzungetc + 256)) fc None m (seg_rom DPSImg.psegsS))).
    { intros HNX a0x. zstep. zstep. brboth K1.
      - rewrite <- Es1. eapply HPC; [exact HNX | intros E; zify_cond K1; lia | reflexivity].
      - rewrite <- Es1. apply HPD; [exact HNX | zify_cond K1; lia]. }
    destruct HRC as [-> | ->].
    - zstep. brc. apply Hrest. intros [E _]. discriminate E.
    - zstep. brc. zstep. rewrite (sx32_small (gz_have g)) by lia. zstep. brboth K2.
      + zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
        apply evt_done. replace (q - 32 + 32) with q by lia.
        eapply HPX; [reflexivity | zify_cond K2; lia | exact MU | exact WM | exact MI | exact ST | reflexivity].
      + apply Hrest. intros [_ E]. zify_cond K2. lia.
  Qed.

  

  Lemma gzungetc_skipeof_nomsg_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = 0 -> -2^31 <= gz_eof g < 2^31 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    -2^31 <= gz_how g < 2^31 -> -2^31 <= gz_err g < 2^31 -> ~ (gz_how g = 2 /\ gz_err g = 0) ->
    (forall a0' a1' : word,
       evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HEF HE0 HAI HW HE HNM HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HHV, HAI in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_eof g)) by lia. zstep. br_f K1.
    zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_how g)) by lia. zstep. zstep. brboth K2.
    - rewrite <- Es1. apply HP.
    - zstep. rewrite (sx32_small (gz_err g)) by lia. zstep. brboth K3.
      + rewrite <- Es1. apply HP.
      + exfalso. zify_cond K2. zify_cond K3. apply HNM. lia.
  Qed.

  

  Lemma gzungetc_skipeof_err_call_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = 0 -> -2^31 <= gz_eof g < 2^31 -> gz_eof g <> 0 -> gz_avail_in g = 0 -> gz_how g = 2 -> gz_err g = 0 ->
    (forall a1' a2' : word, a1' = Z_to_bv 64 (-5) -> a2' = Z_to_bv 64 AddrPS.a_gzungetc_2 ->
       evt DPSImg.psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) sp gp tp t0 t1 t2 s0 s1 s1 a1' a2' a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 HHV HEF HE0 HAI HW HE HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd, HHV, HAI, HW, HE in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_eof g)) by lia. zstep. br_f K1.
    zstep. zstep. brc.
    zstep. zstep. zstep. brc.
    zstep. zstep. brc.
    do 5 zstep.
    rewrite <- Es1. eapply HP; reflexivity.
  Qed.

  

  Lemma gzungetc_skipeof_tail_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo -> mem_inv DPSImg.psegsS m ->
    (0 <= bv_signed s0 -> forall (m' : mem) (a0' : word),
       munch [(q - 32, q); (p + 92, p + 96); (p + 112, p + 120)] m m' -> Frame.wmono DPSImg.psegsS m m' ->
       mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo (q - 32) ->
       rw_cells DPSImg.psegsS m' (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))
                                      pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 268)) fc None m' (seg_rom DPSImg.psegsS))) ->
    (bv_signed s0 < 0 -> forall (m' : mem) (a0' : word),
       munch [(q - 32, q); (p + 92, p + 96); (p + 112, p + 120)] m m' -> Frame.wmono DPSImg.psegsS m m' ->
       mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))
                                      pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1 a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode Hc L1 L2 L3 L4 ST FR LOq Q64 HP0 HAP MI HPP HPN.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    pose proof (munch_refl [(q - 32, q); (p + 92, p + 96); (p + 112, p + 120)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. zstep. zstep. zstep.
    lazymatch goal with H : rw_cells _ ?mm p _ |- _ => rename H into HcW end.
    destruct (Z_lt_ge_dec (bv_signed s0) 0) as [Hn|Hp].
    - assert (Hlt : bv_lts s0 (Z_to_bv 64 0) = true).
      { unfold bv_lts. apply Z.ltb_lt. change (bv_signed (Z_to_bv 64 0)) with 0. exact Hn. }
      rewrite Hlt. cbn [negb]. cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. replace (q - 32 + 32) with q by lia.
      eapply HPN; [exact Hn | exact MU | exact WM | exact MI | exact ST | | reflexivity].
      unfold gz_cells, gz_next_live, gz_rd, pick.
      cbn [gz_have gz_next gz_pos gz_skip gz_past gz_mode gz_set_past GzReadM.gz_set_xfer gz_set_skip gz_set_x
           gz_set_pos gz_set_next gz_set_have].
      rewrite Hmode. unfold GZ_READ. exact HcW.
    - assert (Hge : bv_lts s0 (Z_to_bv 64 0) = false).
      { unfold bv_lts. apply Z.ltb_ge. change (bv_signed (Z_to_bv 64 0)) with 0. lia. }
      rewrite Hge. cbn [negb]. cbv iota.
      rewrite <- Es1. eapply HPP; [lia | exact MU | exact WM | exact MI | exact ST | exact FR |].
      unfold gz_cells, gz_next_live, gz_rd, pick.
      cbn [gz_have gz_next gz_pos gz_skip gz_past gz_mode gz_set_past GzReadM.gz_set_xfer gz_set_skip gz_set_x
           gz_set_pos gz_set_next gz_set_have].
      rewrite Hmode. unfold GZ_READ. exact HcW.
  Qed.

  

  Lemma gzungetc_slide_loop : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (o : list byte) (w n : nat)
      (d : byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    length o = w -> (n < w)%nat -> Z.of_nat w <= 131072 ->
    0 <= oa -> oa + Z.of_nat w <= lo -> lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo ->
    (oa + Z.of_nat w <= p \/ p + 248 <= oa) ->
    (forall (m' : mem) (a0' a1' a2' a3' : word),
       munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m0 m' -> Frame.wmono DPSImg.psegsS m0 m' -> mem_inv DPSImg.psegsS m' ->
       stk DPSImg.psegsS m' lo (q - 32) -> rw_cells DPSImg.psegsS m' (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
       rw_cells DPSImg.psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells DPSImg.psegsS m' oa [CB (w - n) (firstn (w - n) o)] ->
       rw_cells DPSImg.psegsS m' (oa + Z.of_nat (w - n)) [CB n (firstn n o)] ->
       a0' = Z_to_bv 64 (oa + Z.of_nat (w - n)) ->
       evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (AddrPS.f_gzungetc + 532)) fc None m' (seg_rom DPSImg.psegsS))) ->
    forall (j k : nat) (m : mem) (a0 a1 a2 a3 : word),
    (n - k)%nat = S j -> a2 = Z_to_bv 64 (oa + Z.of_nat (n - k)) -> a0 = Z_to_bv 64 (oa + Z.of_nat (w - k)) ->
    munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m0 m -> Frame.wmono DPSImg.psegsS m0 m ->
    mem_inv DPSImg.psegsS m ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells DPSImg.psegsS m oa [CB (w - k) (firstn (w - k) o)] ->
    rw_cells DPSImg.psegsS m (oa + Z.of_nat (w - k)) [CB k (firstn k (skipn (n - k) o))] ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 504)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Hs1 Hmode L1 L2 L3 L4 Lo Hnw Hw HO0 HOB LOq Q64 HP0 HAP HOP HX.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned).
    intros j. induction j as [|j IH]; intros k m a0 a1 a2 a3 Ej Ea2 Ea0 MU WM MI ST FR Hc HPre HTl.
    all: subst a0 a2; assert (Hk : (k < n)%nat) by lia.
    all: unfold gz_cells, c4, c8, pick, gz_next_live in Hc; rewrite Hmode, Hrd in Hc; unfold GZ_READ in Hc; rewrite Es1.
    all: apply (rd_slide_recut m oa o w n k d Lo Hk Hnw) in HPre.
    all: remember (nth (n - k - 1) o d) as bs eqn:Ebs; remember (nth (w - k - 1) o d) as bd eqn:Ebd.
    all: destruct (rd_split2 _ _ [CB (n - k - 1) (firstn (n - k - 1) o)] _ HPre) as [F1 R1];
         destruct (rd_split2 _ _ [C1 bs] _ R1) as [F2 R2];
         destruct (rd_split2 _ _ [CB (w - n - 1) (firstn (w - n - 1) (skipn (n - k) o))] _ R2) as [F3 F4];
         cbn [cells_size csize] in F2, F3, F4; clear HPre R1 R2.
     
    all: remember (Z.of_nat (n - k)) as znk eqn:Enk in *; remember (Z.of_nat (w - k)) as zwk eqn:Ewk in *.
    all: apply (rd_cells_base _ _ (oa + znk + -1)) in F2; [| lia].
    all: apply (rd_cells_base _ _ (oa + znk)) in F3; [| lia].
    all: apply (rd_cells_base _ _ (oa + zwk + -1)) in F4; [| lia].
    all: zstep; zstep.
    all: change (le1 (Z_to_bv 64 (bv_unsigned bs))) with (le1 (zxb bs)); rewrite le1_zxb.
    all: mem_after_store_opt.
    all: zstep; zstep; zstep; zstep; zstep.
    all: rewrite rd_ltu_small by lia.
    all: subst bs bd.
    all: apply (rd_cells_base _ _ (oa + znk + -1 + Z.of_nat (cells_size [C1 (nth (n - k - 1) o d)]))) in F3;
         [| cbn [cells_size csize]; lia].
    all: pose proof (rd_join2 _ _ _ _ F2 F3) as J23.
    all: apply (rd_cells_base _ _ (oa + Z.of_nat (cells_size [CB (n - k - 1) (firstn (n - k - 1) o)]))) in J23;
         [| cbn [cells_size csize]; lia].
    all: pose proof (rd_join2 _ _ _ _ F1 J23) as J123; cbn [app] in J123;
         pose proof (rd_slide_rejoin_pre _ _ o w n k d Lo Hk Hnw J123) as NP.
    all: apply (rd_cells_base _ _ (oa + zwk + -1 + Z.of_nat (cells_size [C1 (nth (n - k - 1) o d)]))) in HTl;
         [| cbn [cells_size csize]; lia].
    all: pose proof (rd_join2 _ _ _ _ F4 HTl) as J4T;
         cbn [app] in J4T;
         pose proof (rd_slide_rejoin_tail _ _ o w n k d Lo Hk Hnw J4T) as NT;
         clear F1 F2 F3 F4 J23 J123 J4T HTl.
    -  
      replace (oa <? oa + znk + -1) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
      assert (Ek : S k = n) by lia.
      rewrite Ek in NP, NT. rewrite Nat.sub_diag in NT. cbn [skipn] in NT.
      rewrite <- Es1.
      eapply HX; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact NP | | ].
      + unfold gz_cells, c4, c8, pick, gz_next_live. rewrite Hmode, Hrd. unfold GZ_READ. exact Hc.
      + eapply rd_cells_base; [exact NT | lia].
      + f_equal. lia.
    -  
      replace (oa <? oa + znk + -1) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      rewrite <- Es1.
      eapply (IH (S k)); [lia | f_equal; lia | f_equal; lia | exact MU | exact WM | exact MI | exact ST | exact FR | |
                          exact NP | ].
      + unfold gz_cells, c4, c8, pick, gz_next_live. rewrite Hmode, Hrd. unfold GZ_READ. exact Hc.
      + eapply rd_cells_base; [exact NT | lia].
  Qed.

  

  Lemma gzungetc_slide_exit_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (o : list byte) (w n : nat)
      (d : byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = Z.of_nat n -> (0 < n)%nat -> (n < w)%nat -> length o = w -> Z.of_nat w <= 131072 ->
    a0 = Z_to_bv 64 (oa + Z.of_nat (w - n)) ->
    0 <= oa -> oa + Z.of_nat w <= lo -> lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo ->
    (oa + Z.of_nat w <= p \/ p + 248 <= oa) ->
    munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m0 m -> Frame.wmono DPSImg.psegsS m0 m ->
    mem_inv DPSImg.psegsS m ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    rw_cells DPSImg.psegsS m oa [CB (w - n) (firstn (w - n) o)] ->
    rw_cells DPSImg.psegsS m (oa + Z.of_nat (w - n)) [CB n (firstn n o)] ->
    (forall (m' : mem) (a0' a1' a2' : word),
       munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m0 m' -> Frame.wmono DPSImg.psegsS m0 m' ->
       mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g))
                                      pa ma ia oa (oa + (Z.of_nat (w - n) - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells DPSImg.psegsS m' oa [CB w (firstn (w - n - 1) o ++ [Z_to_bv 8 (bv_unsigned s0)] ++ firstn n o)] ->
       a0' = s0 ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2' a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 532)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P.
    intros Hs1 Hmode Hc L1 L2 L3 L4 HHV Hn0 Hnw Lo Hw Ea0 HO0 HOB LOq Q64 HP0 HAP HOP MU WM MI ST FR HPre HTl HP.
    subst a0.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    replace (0 <? gz_have g) with true in Hc by (symmetry; apply Z.ltb_lt; lia).
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    apply (rd_slide_lastcut m oa o w n d Lo Hn0 Hnw) in HPre.
    destruct (rd_split2 _ _ [CB (w - n - 1) (firstn (w - n - 1) o)] _ HPre) as [F1 F2].
    cbn [cells_size csize] in F2. clear HPre.
    remember (Z.of_nat (w - n)) as zwn eqn:Ewn in *.
    apply (rd_cells_base _ _ (oa + zwn + -1)) in F2; [| lia].
    zstep. rewrite (sx32_small (gz_have g)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    change (le1 s0) with [Z_to_bv 8 (bv_unsigned s0)].
    mem_after_store_opt.
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    apply (rd_cells_base _ _ (oa + zwn + -1 + Z.of_nat (cells_size [C1 (Z_to_bv 8 (bv_unsigned s0))]))) in HTl;
      [| cbn [cells_size csize]; lia].
    pose proof (rd_join2 _ _ _ _ F2 HTl) as J2T.
    apply (rd_cells_base _ _ (oa + Z.of_nat (cells_size [CB (w - n - 1) (firstn (w - n - 1) o)]))) in J2T;
      [| cbn [cells_size csize]; lia].
    pose proof (rd_join2 _ _ _ _ F1 J2T) as J12T. cbn [app] in J12T.
    pose proof (rd_slide_final _ _ o w n _ Lo Hnw J12T) as NB.
    eapply HP; [exact MU | exact WM | exact MI | exact ST | | exact NB | reflexivity].
    unfold gz_cells, gz_next_live, gz_rd, pick.
    cbn [gz_have gz_next gz_pos gz_mode gz_again gz_past gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_past].
    rewrite Hmode. unfold GZ_READ.
    replace (0 <? gz_have g + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (oa + (zwn - 1)) with (oa + zwn + -1) by lia.
    replace (gz_pos g - 1) with (gz_pos g + -1) by lia.
    exact Hc.
  Qed.

  

  Lemma gzungetc_slide_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (o : list byte) (w n : nat)
      (d : byte) (P : machine_state -> Prop),
    bv_unsigned s1 = p -> gz_mode g = GZ_READ ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_have g = Z.of_nat n -> 2 * gz_size g = Z.of_nat w -> (0 < n)%nat -> (n < w)%nat -> length o = w ->
    Z.of_nat w <= 131072 -> gz_next g = 0 ->
    a0 = Z_to_bv 64 (2 * gz_size g) -> a1 = Z_to_bv 64 (gz_have g) ->
    0 <= oa -> oa + Z.of_nat w <= lo -> lo <= q - 32 -> 0 <= q < 2^64 -> 0 < p -> p + 248 <= lo ->
    (oa + Z.of_nat w <= p \/ p + 248 <= oa) ->
    stk DPSImg.psegsS m lo (q - 32) -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    mem_inv DPSImg.psegsS m -> rw_cells DPSImg.psegsS m oa [CB w o] ->
    (forall (m' : mem) (a0' a1' a2' a3' a4' : word),
       munch [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m m' -> Frame.wmono DPSImg.psegsS m m' ->
       mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (Z.of_nat (w - n) - 1) (gz_pos g - 1) g))
                                      pa ma ia oa (oa + (Z.of_nat (w - n) - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells DPSImg.psegsS m' oa [CB w (firstn (w - n - 1) o ++ [Z_to_bv 8 (bv_unsigned s0)] ++ firstn n o)] ->
       a0' = s0 ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1' a2' a3' a4' a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrPS.f_gzungetc + 376)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P.
    intros Hs1 Hmode Hc L1 L2 L3 L4 HN HW Hn0 Hnw Lo Hw HNX Ea0 Ea1 HO0 HOB LOq Q64 HP0 HAP HOP ST FR MI Hbuf HP.
    subst a0 a1. pose proof Hc as Hc0.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    replace (0 <? gz_have g) with true in Hc by (symmetry; apply Z.ltb_lt; lia).
    rewrite HNX, Z.add_0_r in Hc.
    assert (Es1 : s1 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es1.
    assert (Hq : bv_eqb (Z_to_bv 64 oa) (Z_to_bv 64 oa) = true) by (unfold bv_eqb; apply Z.eqb_refl).
    zstep. zstep. zstep. rewrite Hq. cbv iota.
    zstep. zstep. zstep. zstep. zstep.
    rewrite rd_ltu_small by lia. replace (oa <? oa + gz_have g) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [negb]. cbv iota.
    rewrite (Z.mod_small (2 * gz_size g)) by lia.
    pose proof (munch_refl [(q - 32, q); (p, p + 24); (p + 92, p + 96); (oa, oa + Z.of_nat w)] m) as MU.
    pose proof (wmono_refl DPSImg.psegsS m) as WM.
    assert (HT0 : rw_cells DPSImg.psegsS m (oa + Z.of_nat (w - 0)) [CB 0 (firstn 0 (skipn (n - 0) o))]).
    { cbn [firstn]. apply (rd_split2_tail_empty m oa [CB w o]); [exact Hbuf | cbn [cells_size csize]; lia]. }
    assert (HP0' : rw_cells DPSImg.psegsS m oa [CB (w - 0) (firstn (w - 0) o)]).
    { replace (w - 0)%nat with w by lia. rewrite firstn_all2 by lia. exact Hbuf. }
    rewrite <- Es1.
    eapply gzungetc_slide_loop with (ra0 := ra0) (sv0 := sv0) (sv1 := sv1) (sv2 := sv2) (m0 := m) (lo := lo) (p := p)
      (g := g) (pa := pa) (ma := ma) (ia := ia) (oa := oa) (nx := nx) (st0 := st0) (jk := jk) (hw := hw) (ef := ef)
      (rs := rs) (fn := fn) (ni := ni) (no := no) (ao := ao) (pad1 := pad1) (pad2 := pad2) (zr1 := zr1) (zr2 := zr2)
      (o := o) (w := w) (n := n) (d := d) (j := (n - 1)%nat) (k := 0%nat);
      [exact Hs1 | exact Hmode | exact L1 | exact L2 | exact L3 | exact L4 | exact Lo | exact Hnw | exact Hw | exact HO0 |
       exact HOB | exact LOq | exact Q64 | exact HP0 | exact HAP | exact HOP | | lia | f_equal; lia | f_equal; lia |
       exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc0 | exact HP0' | exact HT0].
    intros m' a0' a1' a2' a3' MU' WM' MI' ST' FR' Hc' NP NT Ea0'.
    eapply gzungetc_slide_exit_machine with (ra0 := ra0) (sv0 := sv0) (sv1 := sv1) (sv2 := sv2) (m0 := m) (lo := lo)
      (p := p) (g := g) (pa := pa) (ma := ma) (ia := ia) (oa := oa) (nx := nx) (st0 := st0) (jk := jk) (hw := hw)
      (ef := ef) (rs := rs) (fn := fn) (ni := ni) (no := no) (ao := ao) (pad1 := pad1) (pad2 := pad2) (zr1 := zr1)
      (zr2 := zr2) (o := o) (w := w) (n := n) (d := d);
      [exact Hs1 | exact Hmode | exact Hc' | exact L1 | exact L2 | exact L3 | exact L4 | exact HN | exact Hn0 | exact Hnw |
       exact Lo | exact Hw | exact Ea0' | exact HO0 | exact HOB | exact LOq | exact Q64 | exact HP0 | exact HAP | exact HOP |
       exact MU' | exact WM' | exact MI' | exact ST' | exact FR' | exact NP | exact NT |].
    intros m'' b0 b1 b2. exact (HP m'' b0 b1 b2 a3' (Z_to_bv 64 oa)).
  Qed.
End RdU.
