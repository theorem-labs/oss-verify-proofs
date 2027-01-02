(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzAvailPfU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcAGlue.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts.
Import ListNotations.
Open Scope Z_scope.

Lemma rw_cells_rebytes : forall m A cs cs', rw_cells psegsUS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma skipn_nth_cons : forall {X} (l : list X) (i : nat) (d : X), (i < length l)%nat -> skipn i l = nth i l d :: skipn (S i) l.
Proof.
  intros X l. induction l as [|h t IH]; intros i d Hi; cbn in Hi; [lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma rw_cells_cut1 : forall m A n (bs : list byte) i, rw_cells psegsUS m A [CB n bs] -> (i < n)%nat ->
  rw_cells psegsUS m A [CB i (firstn i bs); C1 (nth i bs (Z_to_bv 8 0)); CB (n - i - 1) (skipn (S i) bs)].
Proof.
  intros m A n bs i C Hi. pose proof C as [[Hw _] _]. cbn [cells_wf cell_wf] in Hw. destruct Hw as [Hl _].
  eapply rw_cells_rebytes; [exact C| |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. cbn [app].
    rewrite <- (skipn_nth_cons bs i (Z_to_bv 8 0)) by lia. apply firstn_skipn.
Qed.

Lemma rw_cells_split2 : forall m A cs1 cs2, rw_cells psegsUS m A (cs1 ++ cs2) ->
  rw_cells psegsUS m A cs1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.

Lemma rw_cells_join2 : forall m A cs1 cs2, rw_cells psegsUS m A cs1 ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

Lemma rw_cells_three : forall m A n (bs : list byte) i, rw_cells psegsUS m A [CB n bs] -> (i < n)%nat ->
  rw_cells psegsUS m A [CB i (firstn i bs)]
  /\ rw_cells psegsUS m (A + Z.of_nat i) [C1 (nth i bs (Z_to_bv 8 0))]
  /\ rw_cells psegsUS m (A + Z.of_nat i + 1) [CB (n - i - 1) (skipn (S i) bs)].
Proof.
  intros m A n bs i C Hi. pose proof (rw_cells_cut1 m A n bs i C Hi) as C3.
  destruct (rw_cells_split2 m A [CB i (firstn i bs)] _ C3) as [P1 P23].
  cbn [cells_size csize] in P23. rewrite Nat.add_0_r in P23.
  destruct (rw_cells_split2 m _ [C1 (nth i bs (Z_to_bv 8 0))] _ P23) as [P2 P3].
  cbn [cells_size csize] in P3. split; [exact P1|]. split; [exact P2|]. exact P3.
Qed.

Lemma rw_cells_glue3 : forall m A n (l1 : list byte) b (l2 : list byte) i, (i < n)%nat ->
  rw_cells psegsUS m A [CB i l1] -> rw_cells psegsUS m (A + Z.of_nat i) [C1 b] ->
  rw_cells psegsUS m (A + Z.of_nat i + 1) [CB (n - i - 1) l2] ->
  rw_cells psegsUS m A [CB n (l1 ++ b :: l2)].
Proof.
  intros m A n l1 b l2 i Hi P1 P2 P3.
  pose proof P1 as [[W1 _] _]. pose proof P3 as [[W3 _] _]. cbn [cells_wf cell_wf] in W1, W3.
  destruct W1 as [L1 _]. destruct W3 as [L3 _].
  assert (P23 : rw_cells psegsUS m (A + Z.of_nat i) ([C1 b] ++ [CB (n - i - 1) l2]))
    by (apply rw_cells_join2; [exact P2| cbn [cells_size csize]; exact P3]).
  assert (P123 : rw_cells psegsUS m A ([CB i l1] ++ ([C1 b] ++ [CB (n - i - 1) l2])))
    by (apply rw_cells_join2; [exact P1| cbn [cells_size csize]; rewrite Nat.add_0_r; exact P23]).
  eapply rw_cells_rebytes; [exact P123| |].
  - cbn [cells_wf cell_wf]. rewrite length_app. cbn [length]. split; [lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
Qed.

 
Lemma fwd_copy_snoc : forall (n : nat) (l : list Z) (s d : nat),
  GzReadM.fwd_copy l s d (S n) = GzReadM.upd_at (GzReadM.fwd_copy l s d n) (d + n) (nth (s + n) (GzReadM.fwd_copy l s d n) 0).
Proof.
  induction n as [|n IH]; intros l s d.
  - cbn [GzReadM.fwd_copy]. rewrite !Nat.add_0_r. reflexivity.
  - change (GzReadM.fwd_copy l s d (S (S n)))
      with (GzReadM.fwd_copy (GzReadM.upd_at l d (nth s l 0)) (S s) (S d) (S n)).
    rewrite IH. change (GzReadM.fwd_copy l s d (S n))
      with (GzReadM.fwd_copy (GzReadM.upd_at l d (nth s l 0)) (S s) (S d) n).
    replace (S d + n)%nat with (d + S n)%nat by lia. replace (S s + n)%nat with (s + S n)%nat by lia. reflexivity.
Qed.

Lemma zbytes_upd_at : forall (l : list Z) (k : nat) (v : Z), (k < length l)%nat ->
  GzStateP.zbytes (GzReadM.upd_at l k v)
  = firstn k (GzStateP.zbytes l) ++ Z_to_bv 8 v :: skipn (S k) (GzStateP.zbytes l).
Proof.
  intros l. unfold GzStateP.zbytes. induction l as [|h t IH]; intros k v Hk; cbn in Hk; [lia|].
  destruct k as [|k]; cbn [GzReadM.upd_at map firstn skipn app]; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma swrap32_small : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small; [lia|]. split; [|]; Z.div_mod_to_equations; lia.
Qed.

Lemma sub_fp_one : forall A n d, A <= d -> d + 1 <= A + n -> sub_fp [(d, d + 1)] [(A, A + n)].
Proof. intros A n d H1 H2 x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. Qed.

Lemma zbytes_nth : forall (l : list Z) (i : nat), nth i (GzStateP.zbytes l) (Z_to_bv 8 0) = Z_to_bv 8 (nth i l 0).
Proof. intros l i. unfold GzStateP.zbytes. apply map_nth. Qed.

Lemma zbytes_length : forall l, length (GzStateP.zbytes l) = length l.
Proof. intros l. unfold GzStateP.zbytes. apply length_map. Qed.

 
Lemma gz_avail_copy_loop : forall (Q : machine_state -> Prop) (j : nat) (m mI : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (inA q ai k : Z) (L0 : list Z),
  j = Z.to_nat (ai - k) ->
  rw_cells psegsUS m inA [CB (length L0) (GzStateP.zbytes (GzReadM.fwd_copy L0 (Z.to_nat q) 0 (Z.to_nat k)))] ->
  mem_inv psegsUS m -> munch [(inA, inA + Z.of_nat (length L0))] mI m -> wmono psegsUS mI m ->
  1 <= inA -> 1 <= q -> 0 <= k < ai -> ai <= 65536 -> q + ai <= Z.of_nat (length L0) ->
  inA + Z.of_nat (length L0) < 2 ^ 64 ->
  (forall (m' : word -> option byte) (t0 t1 a1 a2 a5 a6 a7 : word),
     rw_cells psegsUS m' inA [CB (length L0) (GzStateP.zbytes (GzReadM.fwd_copy L0 (Z.to_nat q) 0 (Z.to_nat ai)))] ->
     mem_inv psegsUS m' -> munch [(inA, inA + Z.of_nat (length L0))] mI m' -> wmono psegsUS mI m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 t0 t1 x7 x8 x9 x10 a1 a2 (Z_to_bv 64 1) (Z_to_bv 64 2) a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xa4))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (ai - k)) (Z_to_bv 64 (inA + k)) (Z_to_bv 64 1)
                       (Z_to_bv 64 2) (Z_to_bv 64 (inA + q + k)) (Z_to_bv 64 (inA + q + k)) (Z_to_bv 64 (inA + k))
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0x78))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q j. induction j as [|j IH];
    intros m mI F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      inA q ai k L0 Hj C MI MU0 WM0 H1 H2 H3 H4 H5 H6 K; [lia|].
  remember (GzReadM.fwd_copy L0 (Z.to_nat q) 0 (Z.to_nat k)) as Lk eqn:ELk.
  assert (LL : length Lk = length L0) by (subst Lk; exact (GzReadFacts.fwd_copy_length _ _ _ _)).
   
  zstep. zstep. br_f_by B1 ltac:(lia). zstep. zstep. br_f_by B2 ltac:(lia).
   
  destruct (rw_cells_three m inA (length L0) (GzStateP.zbytes Lk) (Z.to_nat (q + k)) C ltac:(lia)) as (_ & LD & _).
  replace (inA + q + k) with (inA + Z.of_nat (Z.to_nat (q + k))) by lia.
  remember (inA + Z.of_nat (Z.to_nat (q + k))) as sk eqn:Esk.
  zstep. zstep. zstep. zstep.
   
  destruct (rw_cells_three m inA (length L0) (GzStateP.zbytes Lk) (Z.to_nat k) C ltac:(lia)) as (P1 & P2 & P3).
  clear C LD.
  replace (inA + k) with (inA + Z.of_nat (Z.to_nat k)) by lia.
  remember (inA + Z.of_nat (Z.to_nat k)) as dk eqn:Edk.
  pose proof (munch_refl [(dk, dk + 1)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep.
  match goal with |- context [le1 (Z_to_bv 64 (bv_unsigned ?B))] =>
    pose proof (le1_zxb B) as EB; unfold zxb in EB; rewrite EB; clear EB end.
  mem_after_store.
   
  zstep. zstep.
  rewrite swrap32_small by lia.
  rename m0 into m1.
  assert (C1 : rw_cells psegsUS m1 inA
                 [CB (length L0) (GzStateP.zbytes (GzReadM.fwd_copy L0 (Z.to_nat q) 0 (Z.to_nat (k + 1))))]).
  { rewrite Z2Nat.inj_add, Nat.add_1_r, fwd_copy_snoc by lia. rewrite <- ELk. cbn [Nat.add].
    rewrite zbytes_upd_at by lia.
    rewrite zbytes_nth in *.
    replace (Z.to_nat q + Z.to_nat k)%nat with (Z.to_nat (q + k)) by lia.
    apply (rw_cells_glue3 m1 inA (length L0) _ _ _ (Z.to_nat k)); [lia| assumption| subst dk; assumption| subst dk; assumption]. }
   
  assert (MU1 : munch [(inA, inA + Z.of_nat (length L0))] mI m1) by exact MU0.
  assert (WM1 : wmono psegsUS mI m1) by exact WM0.
  destruct (Z.eq_dec (ai - k + -1) 0) as [Z0|NZ].
  -  
    br_f_by B3 ltac:(lia).
    replace (k + 1) with ai in C1 by lia.
    apply K; assumption.
  -  
    br_t_by B3 ltac:(lia).
    replace (ai - k + -1) with (ai - (k + 1)) by lia.
    subst dk sk. replace (inA + Z.of_nat (Z.to_nat k) + 1) with (inA + (k + 1)) by lia.
    replace (inA + Z.of_nat (Z.to_nat (q + k)) + 1) with (inA + q + (k + 1)) by lia.
    replace (inA + q + k + 1) with (inA + q + (k + 1)) by lia.
    apply (IH m1 mI F fc) with (L0 := L0); try assumption; lia.
Qed.
Print Assumptions gz_avail_copy_loop.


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

Local Lemma land7_mod8U : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
Local Lemma zx32_u32 : forall v, 0 <= v < 2 ^ 32 -> bv_unsigned (zx32 (Z_to_bv 64 v)) = v.
Proof.
  intros v H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

 
Lemma gz_avail_err_path : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p lo : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  stk psegsUS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - 32 -> mem_inv psegsUS m ->
  0 < p -> p mod 8 = 0 -> p + 248 <= lo ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gz_s32 (gz_err g) -> gz_err g <> 0 -> gz_err g <> -5 ->
  (forall (m' : word -> option byte) (y11 y12 : word),
     munch [(bv_unsigned x2 - 32, bv_unsigned x2)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned x2) ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! AddrUS.f_gz_avail)) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p lo g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ST LO MI P0 P8 PLO HC E32 E0 E5 K.
  unfold gz_s32 in E32.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells in B1. cbn [cells_size csize c4 c8] in B1.
  unfold gz_cells, c4, c8 in HC.
  assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
   
  assert (C32 : lo <= bv_unsigned x2 - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
  destruct (stk_carve psegsUS m lo (bv_unsigned x2) 32 ST C32) as [ST32 (junk & FRJ)].
  change (Z.of_nat 32) with 32 in ST32, FRJ.
  replace (bv_unsigned x2 - 32) with (bv_unsigned x2 + -32) in ST32, FRJ by lia.
  pose proof (rw_cells_split_CB psegsUS m (bv_unsigned x2 + -32) [] 32 junk [] [12; 4; 8; 8]%nat FRJ ltac:(reflexivity))
    as FR.
  cbn [mk_CB_cells app] in FR. clear FRJ.
  pose proof (munch_refl [(bv_unsigned x2 - 32, bv_unsigned x2)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. br_f_by B0' ltac:(lia).
  match goal with |- ?G => idtac "E1" end.
   
  zstep. rewrite (sx32_small (gz_err g)) by lia || idtac.
  zstep. br_f_by B1' ltac:(lia).
  zstep. zstep. br_t_by B2' ltac:(lia).
  match goal with |- ?G => idtac "E2" end.
   
  zstep. zstep. zstep. zstep. zstep.
  match goal with H : stk _ ?mm _ ?hi |- _ => idtac "STK" mm hi end.
  match goal with H : munch _ _ ?mm |- _ => idtac "MU" mm end.
  eapply K; [exact MU | exact WM | exact MI | exact ST].
Qed.

 
Lemma gz_avail_ok_path : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p lo : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  stk psegsUS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - 32 -> mem_inv psegsUS m ->
  0 < p -> p mod 8 = 0 -> p + 248 <= lo -> gz_rd g = true ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gz_s32 (gz_err g) -> gz_s32 (gz_eof g) -> (gz_err g = 0 \/ gz_err g = -5) ->
  (gz_eof g <> 0 -> forall (m' : word -> option byte) (y11 y12 : word),
     munch [(bv_unsigned x2 - 32, bv_unsigned x2)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned x2) ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  (gz_eof g = 0 -> forall (m' : word -> option byte) (y11 y12 : word),
     munch [(bv_unsigned x2 - 32, bv_unsigned x2)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned x2 + -32) ->
     (exists j1 j2, rw_cells psegsUS m' (bv_unsigned x2 + -32) [CB 12 j1; CB 4 j2; C8 x8; C8 x1]) ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -32)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 x13 x14
                          x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0x54))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! AddrUS.f_gz_avail)) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p lo g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ST LO MI P0 P8 PLO RD HC E32 F32 EOK
    KE K54.
  unfold gz_s32 in E32, F32.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells in B1. cbn [cells_size csize c4 c8] in B1.
  unfold gz_cells, c4, c8 in HC.
  assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
  assert (C32 : lo <= bv_unsigned x2 - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
  destruct (stk_carve psegsUS m lo (bv_unsigned x2) 32 ST C32) as [ST32 (junk & FRJ)].
  change (Z.of_nat 32) with 32 in ST32, FRJ.
  replace (bv_unsigned x2 - 32) with (bv_unsigned x2 + -32) in ST32, FRJ by lia.
  pose proof (rw_cells_split_CB psegsUS m (bv_unsigned x2 + -32) [] 32 junk [] [12; 4; 8; 8]%nat FRJ ltac:(reflexivity))
    as FR.
  cbn [mk_CB_cells app] in FR. clear FRJ.
  pose proof (munch_refl [(bv_unsigned x2 - 32, bv_unsigned x2)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep. br_f_by B0' ltac:(lia).
  zstep. rewrite (sx32_small (gz_err g)) by lia || idtac.
  match goal with |- ?G => idtac "O1" end.
   
  zstep.
  destruct EOK as [E0|E5].
  - br_t_by B1' ltac:(lia).
    zstep. rewrite RD. cbn [pick]. rewrite (sx32_small (gz_eof g)) by lia || idtac. zstep.
    destruct (Z.eq_dec (gz_eof g) 0) as [F0|F0].
    + br_t_by B3' ltac:(lia).
      eapply K54; [exact F0 | exact MU | exact WM | exact MI | exact ST32 | eexists _, _; eassumption | exact HC].
    + br_f_by B3' ltac:(lia). zstep. zstep. zstep. zstep. zstep.
      eapply KE; [exact F0 | exact MU | exact WM | exact MI | exact ST].
  - br_f_by B1' ltac:(lia). zstep. zstep. br_f_by B2' ltac:(lia).
    zstep. rewrite RD. cbn [pick]. rewrite (sx32_small (gz_eof g)) by lia || idtac. zstep.
    destruct (Z.eq_dec (gz_eof g) 0) as [F0|F0].
    + br_t_by B3' ltac:(lia).
      eapply K54; [exact F0 | exact MU | exact WM | exact MI | exact ST32 | eexists _, _; eassumption | exact HC].
    + br_f_by B3' ltac:(lia). zstep. zstep. zstep. zstep. zstep.
      eapply KE; [exact F0 | exact MU | exact WM | exact MI | exact ST].
Qed.

 
Lemma gz_avail_a4_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 sp' x3 x4 x5 x6 x7 x8 x9 y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  0 <= gz_avail_in g <= gz_size g -> gz_size g <= 65536 -> 0 < ia -> ia + gz_size g < 2 ^ 64 ->
  (forall (a2 a4 : word), bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
     a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xd8))) sp' x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9
                          (Z_to_bv 64 p) (Z_to_bv 64 (ia + gz_avail_in g)) a2 (Z_to_bv 64 (bv_unsigned sp' + 12)) a4
                          x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! AddrUS.f_gz_load)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 sp' x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xa4))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 sp' x3 x4 x5 x6 x7 x8 x9 y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC HA HS HI HW K.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells in B1. cbn [cells_size csize c4 c8] in B1.
  unfold gz_cells, c4, c8 in HC.
   
  zstep. zstep. zstep. zstep. br_f_by B1' ltac:(lia).
  match goal with |- ?G => idtac "A1" end.
   
  zstep. zstep. zstep. zstep.
  pose proof (Z.mod_pos_bound (gz_avail_in g) 4294967296 ltac:(lia)) as MB.
  rewrite (Z.mod_small (gz_avail_in g) 4294967296) in * by lia.
  replace (0 <? ia) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (gz_avail_in g + ia <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [Z.b2z Z.lxor].
  br_f_by B2' ltac:(lia).
   
  zstep. rewrite (sx32_small (gz_size g)) by lia || idtac.
  zstep. zstep. zstep. zstep.
  replace (gz_avail_in g + ia) with (ia + gz_avail_in g) by lia.
  rewrite (zx32_u32 (gz_avail_in g)) by lia. rewrite swrap32_small by lia.
  apply K.
  - rewrite (unsigned_lit (gz_size g - gz_avail_in g)) by lia. apply Z.mod_small. lia.
  -  
    rewrite (sx32_small (gz_size g - gz_avail_in g)) by lia. reflexivity.
Qed.



Lemma gz_avail_54_a4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 sp' x3 x4 x5 x6 x7 x8 x9 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (L0 : list Z),
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m ia [CB (length L0) (zbytes L0)] -> mem_inv psegsUS m ->
  0 < ia -> ia + Z.of_nat (length L0) < 2 ^ 64 -> Z.of_nat (length L0) = gz_size g ->
  0 <= gz_avail_in g <= gz_size g -> gz_size g <= 65536 ->
  (0 < gz_avail_in g -> exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= gz_size g) ->
  (ia + gz_size g <= p \/ p + 248 <= ia) ->
  (forall (m' : word -> option byte) (t0 t1 a1 a2 a3 a4 a5 a6 a7 : word),
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' ia [CB (length L0) (zbytes (GzReadFacts.gz_avail_ii g L0))] ->
     mem_inv psegsUS m' -> munch [(ia, ia + Z.of_nat (length L0))] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (mkR x1 sp' x3 x4 t0 t1 x7 x8 x9 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xa4))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 sp' x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0x54))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 sp' x3 x4 x5 x6 x7 x8 x9 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L0 HC CIN MI HI HW HL HA HS HQ AP K.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells in B1. cbn [cells_size csize c4 c8] in B1.
  pose proof HC as HC0. unfold gz_cells, c4, c8 in HC.
  pose proof (munch_refl [(ia, ia + Z.of_nat (length L0))] m) as MU0. pose proof (wmono_refl psegsUS m) as WM0.
   
  zstep. rewrite (sx32_small (gz_avail_in g)) by lia || idtac. zstep.
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0|A0].
  - br_t_by B1' ltac:(lia).
    assert (E : GzReadFacts.gz_avail_ii g L0 = L0)
      by (unfold GzReadFacts.gz_avail_ii; rewrite A0; reflexivity).
    eapply K; [exact HC0| rewrite E; exact CIN| exact MI| exact MU0| exact WM0].
  - br_f_by B1' ltac:(lia).
    destruct (HQ ltac:(lia)) as (q & EQ & Q0 & Q1).
     
    replace (gz_avail_in g =? 0) with false in HC by (symmetry; apply Z.eqb_neq; exact A0).
    rewrite EQ in HC. cbn [gz_ptr_val] in HC.
    zstep. zstep. zstep.
    destruct (Z.eq_dec q 0) as [Q00|Q00].
    + br_t_by B2' ltac:(lia).
      assert (E : GzReadFacts.gz_avail_ii g L0 = L0).
      { unfold GzReadFacts.gz_avail_ii. replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
        rewrite EQ, Q00. reflexivity. }
      eapply K; [exact HC0| rewrite E; exact CIN| exact MI| exact MU0| exact WM0].
    + br_f_by B2' ltac:(lia).
       
      zstep. zstep. zstep. zstep.
      pose proof (gz_avail_copy_loop Q (Z.to_nat (gz_avail_in g)) m m F fc x1 sp' x3 x4 x5 x6 x7 x8 x9
                    (Z_to_bv 64 p) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ia q (gz_avail_in g) 0 L0) as LP.
      rewrite Z.sub_0_r, !Z.add_0_r in LP.
      apply LP; [reflexivity| exact CIN| exact MI| exact MU0| exact WM0| lia| lia| lia| lia| lia| lia|].
      intros m' t0 t1 a1 a2 a5 a6 a7 C' MI' MU' WM'.
      assert (HC' : rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
      { eapply rw_cells_transport; [exact HC0| exact MU'| exact WM'|].
        unfold gz_cells. cbn [cells_size csize c4 c8 disjoint_from]. split; [lia| exact I]. }
      assert (E : GzReadFacts.gz_avail_ii g L0 = GzReadM.fwd_copy L0 (Z.to_nat q) 0 (Z.to_nat (gz_avail_in g))).
      { unfold GzReadFacts.gz_avail_ii. replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
        rewrite EQ. replace (q =? 0) with false by (symmetry; apply Z.eqb_neq; exact Q00). reflexivity. }
      eapply K; [exact HC'| rewrite E; exact C'| exact MI'| exact MU'| exact WM'].
Qed.



Lemma gz_avail_tail : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p rc got lo : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 j1 : list byte),
  stk psegsUS m lo (bv_unsigned x2 + -32) -> lo <= bv_unsigned x2 - 32 -> mem_inv psegsUS m ->
  0 < p -> p + 248 <= lo ->
  rw_cells psegsUS m (bv_unsigned x2 + -32) [CB 12 j1; C4 (Z_to_bv 64 got); C8 x8; C8 x1] ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  (rc = 0 \/ rc = -1) -> 0 <= got -> 0 <= gz_avail_in g -> gz_avail_in g + got < 2 ^ 31 ->
  (rc = -1 -> forall (y11' : word),
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) y11' y12 y13 y14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  (rc = 0 -> forall (m' : word -> option byte) (y11' y12' y13' : word),
     munch [(p + 136, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 ia); C4 (Z_to_bv 64 (gz_avail_in g + got))] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11' y12' y13' y14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xd8))) (Z_to_bv 64 (bv_unsigned x2 + -32)) x3 x4
                       x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 rc) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xd8))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 p rc got lo g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 j1 ST LO MI P0 PLO FR HC RC G0 A0 AG
    KM K0.
  pose proof (rw_cells_bound psegsUS _ _ _ HC) as [B0 B1]. unfold gz_cells in B1. cbn [cells_size csize c4 c8] in B1.
  pose proof (rw_cells_bound psegsUS _ _ _ FR) as [F0 F1]. cbn [cells_size csize] in F1.
  unfold gz_cells, c4, c8 in HC.
   
  zstep. zstep. zstep.
  destruct RC as [R0|R1]; subst rc.
  - br_f_by B1' ltac:(lia).
     
    zstep. zstep. rewrite (sx32_small got) by lia || idtac.
    zstep. rewrite (sx32_small (gz_avail_in g)) by lia || idtac. zstep. zstep.
    pose proof (munch_refl [(p + 136, p + 148)] m) as MUW. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep.
     
    match goal with H : rw_cells _ ?mm p ?CS |- _ =>
      pose proof (rw_cells_split2 mm p (firstn 26 CS) (skipn 26 CS)
                    ltac:(rewrite firstn_skipn; exact H)) as [_ REST]
    end.
    cbn [firstn skipn cells_size csize Nat.add] in REST.
    match type of REST with rw_cells _ ?mm _ ?CS =>
      pose proof (rw_cells_split2 mm _ (firstn 2 CS) (skipn 2 CS)
                    ltac:(rewrite firstn_skipn; exact REST)) as [CUR _]
    end.
    cbn [firstn skipn] in CUR. change (Z.of_nat 136) with 136 in CUR.
     
    zstep. zstep. zstep. zstep.
    eapply K0; [reflexivity| exact MUW| exact WM| exact MI| exact CUR].
  - br_t_by B1' ltac:(lia).
    zstep. zstep. zstep. zstep.
    apply KM. reflexivity.
Qed.


 
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Bytes Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP ZliftSKitP ZliftThenP GzDpostSeqP GzRepInP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.


#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Lemma in_out_neA : forall (g : gzst) (bi : N) (s : list Z) (bo : N) (oo : list Z),
  NoDup (gz_blks g) -> gz_in g = Some (bi, s) -> gz_out g = Some (bo, oo) -> bi <> bo.
Proof.
  intros g bi s bo oo ND Hi Ho E. subst bo. unfold gz_blks in ND. rewrite Hi, Ho in ND.
  cbn [app] in ND.
  apply list_relations.list.NoDup_cons_1_2 in ND. apply list_relations.list.NoDup_cons_1_2 in ND.
  apply (list_relations.list.NoDup_cons_1_1 _ _ ND). apply list_elem_of_In. left. reflexivity.
Qed.



#[local] Ltac run_stepK E :=
  revert E;
  match goal with
  | |- Prog.mbind ?X _ = _ -> _ =>
      let ER := fresh "ER" in
      destruct X as [[?v ?st]|? ?|?|?] eqn:ER; cbn [Prog.mbind fst snd]; intros E; [|discriminate E..]
  end.
#[local] Ltac sret_inK E := unfold ZIface.sret in E; cbv beta in E.
Lemma gz_load_m_strm_how : forall (strerror_m : Z -> list Z) (G : Type) (hk : ZHooksS.gzhooks G) (g : gzst) (len : Z)
    (gh : G) (rc : Z) (bytes : list Z) (g1 : gzst) (gh' : G),
  GzReadM.gz_load_m strerror_m (@GzErrorS.gz_error_h) hk g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  gz_strm g1 = gz_strm g /\ gz_how g1 = gz_how g.
Proof.
  intros strerror_m G hk g len gh rc bytes g1 gh' E. unfold GzReadM.gz_load_m, ZIface.sbind in E.
  run_stepK E. destruct v. run_stepK E. destruct v as [ret bs].
  destruct (ret <? 0); cbv beta in E.
  - run_stepK E. destruct (v =? SysState.EAGAIN); cbv beta in E.
    + destruct (negb (length bs =? 0)%nat); cbv beta in E.
      * sret_inK E. injection E as <- _ <- _. split; reflexivity.
      * run_stepK E. sret_inK E. injection E as <- _ <- _.
        match goal with ER : @GzErrorS.gz_error_h _ _ _ _ _ _ = Prog.MRet (?w, _) |- _ =>
          destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ ER) as [alloc ->] end.
        unfold gz_error_m. destruct (_ =? _); [|destruct alloc]; split; reflexivity.
    + run_stepK E. sret_inK E. injection E as <- _ <- _.
      match goal with ER : @GzErrorS.gz_error_h _ _ _ _ _ _ = Prog.MRet (?w, _) |- _ =>
        destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ ER) as [alloc ->] end.
      unfold gz_error_m. destruct (_ =? _); [|destruct alloc]; split; reflexivity.
  - destruct (ret =? 0); sret_inK E; injection E as <- _ <- _; split; reflexivity.
Qed.

 
Lemma avail_upd_at_bytes : forall (l : list Z) (i : nat) (v : Z), Forall (fun c => 0 <= c < 256) l -> 0 <= v < 256 ->
  Forall (fun c => 0 <= c < 256) (GzReadM.upd_at l i v).
Proof.
  induction l as [|h t IH]; intros i v Hl Hv; [constructor|].
  destruct i as [|k]; cbn [GzReadM.upd_at]; inversion Hl; subst.
  - constructor; assumption.
  - constructor; [assumption| apply IH; assumption].
Qed.
Lemma avail_nth_bytes : forall (l : list Z) (i : nat), Forall (fun c => 0 <= c < 256) l -> 0 <= nth i l 0 < 256.
Proof.
  intros l i Hl. destruct (Nat.lt_ge_cases i (length l)) as [Hi|Hi].
  - rewrite Forall_forall in Hl. apply Hl. apply nth_In. exact Hi.
  - rewrite nth_overflow by exact Hi. lia.
Qed.
Lemma avail_fwd_copy_bytes : forall (n : nat) (l : list Z) (s d : nat), Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256) (GzReadM.fwd_copy l s d n).
Proof.
  induction n as [|k IH]; intros l s d Hl; cbn [GzReadM.fwd_copy]; [exact Hl|].
  apply IH. apply avail_upd_at_bytes; [exact Hl| apply avail_nth_bytes; exact Hl].
Qed.
Lemma avail_ii_bytes : forall (g : gzst) (ii : list Z), Forall (fun c => 0 <= c < 256) ii ->
  Forall (fun c => 0 <= c < 256) (GzReadFacts.gz_avail_ii g ii).
Proof.
  intros g ii H. unfold GzReadFacts.gz_avail_ii.
  destruct (gz_avail_in g =? 0); [exact H|].
  destruct (gz_next_in g) as [q|q]; cbv beta iota; try (destruct (q =? 0));
    first [exact H | apply avail_fwd_copy_bytes; exact H].
Qed.

 
Lemma avail_implMU : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt psegsUS (Q (r, d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                           (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Lemma avail_slice_length : forall (X : list Z) (lo hi : Z), 0 <= lo <= hi -> hi <= Z.of_nat (length X) ->
  length (gz_slice X lo hi) = Z.to_nat (hi - lo).
Proof. intros X lo hi H0 H1. unfold gz_slice. rewrite firstn_length_le; [reflexivity|]. rewrite length_skipn. lia. Qed.
Lemma avail_slice_nth : forall (X : list Z) (lo hi : Z) (j : nat), 0 <= lo <= hi -> hi <= Z.of_nat (length X) ->
  (j < Z.to_nat (hi - lo))%nat -> nth j (gz_slice X lo hi) 0 = nth (Z.to_nat lo + j) X 0.
Proof.
  intros X lo hi j H0 H1 Hj. unfold gz_slice. rewrite nth_firstn.
  replace (j <? Z.to_nat (hi - lo))%nat with true by (symmetry; apply Nat.ltb_lt; exact Hj).
  rewrite nth_skipn. reflexivity.
Qed.
Lemma avail_slice_agree : forall (X Y : list Z) (lo hi : Z), 0 <= lo <= hi ->
  hi <= Z.of_nat (length X) -> hi <= Z.of_nat (length Y) ->
  (forall i, (Z.to_nat lo <= i < Z.to_nat hi)%nat -> nth i X 0 = nth i Y 0) -> gz_slice X lo hi = gz_slice Y lo hi.
Proof.
  intros X Y lo hi H0 HX HY HE. apply nth_ext with (d := 0) (d' := 0).
  - rewrite !avail_slice_length by lia. reflexivity.
  - intros j Hj. rewrite avail_slice_length in Hj by lia. rewrite !avail_slice_nth by lia. apply HE. lia.
Qed.
Lemma avail_slice_inv : forall (X Y : list Z) (lo hi : Z) (i : nat), 0 <= lo <= hi ->
  hi <= Z.of_nat (length X) -> hi <= Z.of_nat (length Y) ->
  gz_slice X lo hi = gz_slice Y lo hi -> (Z.to_nat lo <= i < Z.to_nat hi)%nat -> nth i X 0 = nth i Y 0.
Proof.
  intros X Y lo hi i H0 HX HY E Hi.
  pose proof (avail_slice_nth X lo hi (i - Z.to_nat lo) H0 HX ltac:(lia)) as A.
  pose proof (avail_slice_nth Y lo hi (i - Z.to_nat lo) H0 HY ltac:(lia)) as B2.
  rewrite E in A. replace (Z.to_nat lo + (i - Z.to_nat lo))%nat with i in A, B2 by lia. congruence.
Qed.



Lemma avail_ii_agree : forall (g : gzst) (L1 L2 : list Z),
  length L1 = length L2 -> 0 <= gz_avail_in g ->
  (0 < gz_avail_in g -> exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= Z.of_nat (length L1)) ->
  gz_slice L1 (fst (gz_in_live g)) (snd (gz_in_live g)) = gz_slice L2 (fst (gz_in_live g)) (snd (gz_in_live g)) ->
  firstn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L1)
    = firstn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L2)
  /\ gz_slice (GzReadFacts.gz_avail_ii g L1) (fst (gz_in_live g)) (snd (gz_in_live g))
     = gz_slice (GzReadFacts.gz_avail_ii g L2) (fst (gz_in_live g)) (snd (gz_in_live g)).
Proof.
  intros g L1 L2 HL HA HQ HS. unfold GzReadFacts.gz_avail_ii. unfold gz_in_live in HS |- *.
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0].
  - rewrite A0. replace (Z.to_nat 0) with 0%nat by reflexivity. split; [reflexivity|].
    destruct (gz_next_in g); reflexivity.
  - destruct (HQ ltac:(lia)) as (q & EQ & Q0 & Q1). rewrite EQ in HS |- *.
    replace (gz_avail_in g =? 0) with false in HS |- * by (symmetry; apply Z.eqb_neq; exact A0).
    cbn [fst snd] in HS |- *.
    destruct (Z.eqb_spec q 0) as [Q00|Q00].
    + subst q. split; [| exact HS].
      unfold gz_slice in HS. replace (0 + gz_avail_in g - 0) with (gz_avail_in g) in HS by lia.
      replace (Z.to_nat 0) with 0%nat in HS by reflexivity. exact HS.
    + split.
      * rewrite (GzReadFacts.fwd_copy_firstn0 L1 (Z.to_nat q) (Z.to_nat (gz_avail_in g)) ltac:(lia)).
        rewrite (GzReadFacts.fwd_copy_firstn0 L2 (Z.to_nat q) (Z.to_nat (gz_avail_in g)) ltac:(lia)).
        unfold gz_slice in HS. replace (q + gz_avail_in g - q) with (gz_avail_in g) in HS by lia. exact HS.
      * apply avail_slice_agree;
          [lia | rewrite GzReadFacts.fwd_copy_length; lia | rewrite GzReadFacts.fwd_copy_length; lia |].
        intros i Hi.
        rewrite (GzReadFacts.fwd_copy_nth0 L1 (Z.to_nat q) (Z.to_nat (gz_avail_in g)) i ltac:(lia)).
        rewrite (GzReadFacts.fwd_copy_nth0 L2 (Z.to_nat q) (Z.to_nat (gz_avail_in g)) i ltac:(lia)).
        destruct (Nat.ltb_spec i (Z.to_nat (gz_avail_in g))) as [E|E].
        -- apply (avail_slice_inv L1 L2 q (q + gz_avail_in g)); [lia|lia|lia|exact HS|lia].
        -- apply (avail_slice_inv L1 L2 q (q + gz_avail_in g)); [lia|lia|lia|exact HS|lia].
Qed.



Lemma avail_bytes_le_bound : forall bs : list byte, 0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  induction bs as [|b r IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes.lor_shiftl8_add _ _ Hb (proj1 IH)).
  replace (8 * Z.of_nat (S (length r))) with (8 * Z.of_nat (length r) + 8) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma avail_le_bytes_inv : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b r IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (proj1 (avail_bytes_le_bound r)) as Hr.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes.lor_shiftl8_add _ _ Hb Hr). f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?x) with (x mod 2 ^ 8). change (2 ^ 8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z r) with (bv_unsigned b + bytes_le_to_Z r * 256) by ring.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
  - replace (Z.shiftr (bv_unsigned b + 256 * bytes_le_to_Z r) 8) with (bytes_le_to_Z r); [exact IH|].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z r) with (bv_unsigned b + bytes_le_to_Z r * 256) by ring.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.
Lemma avail_le8_inv : forall bs : list byte, length bs = 8%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs Hl. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (avail_bytes_le_bound bs) as Hbd. rewrite Hl in Hbd. change (8 * Z.of_nat 8) with 64 in Hbd.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). rewrite Z.mod_small by lia.
  pose proof (avail_le_bytes_inv bs) as E. rewrite Hl in E. exact E.
Qed.
Lemma avail_ro_cells_agree : forall (segs : list Segment) (m m' : mem) (A : Z) (cs : list cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m A cs ->
  (forall i : nat, (i < cells_size cs)%nat ->
     m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))
     = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m' A cs.
Proof.
  intros segs m m' A cs [Hwf (Ha & Hl & Hb)] Hag. split; [exact Hwf|]. split; [exact Ha|]. split; [exact Hl|].
  intros i Hi. rewrite <- (Hb i Hi). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd. rewrite Hag; [reflexivity|].
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length cs Hwf). exact Hi.
Qed.
Lemma avail_ro_c8_rom : forall (segs : list Segment) (m : mem) (A : Z), 0 <= A -> A + 8 <= 2 ^ 64 ->
  (forall i, 0 <= i < 8 -> seg_rom segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + i)) <> None) ->
  exists c : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m A [C8 c].
Proof.
  intros segs m A HA HA8 Hrom.
  set (f := fun i : nat => match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i)) with
                           | Some b => b | None => Z_to_bv 8 0 end).
  set (bs := map f (seq 0 8)).
  assert (Hlen : length bs = 8%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists (le_bytes_to_word bs).
  split; [cbn; tauto|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes].
  rewrite app_nil_r, (avail_le8_inv bs Hlen).
  split; [exact HA|]. split; [rewrite Hlen; cbn; lia|].
  intros i Hi. rewrite Hlen in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec i 8) as [_|]; [|lia]. cbn [option_map]. unfold f. cbn [Nat.add].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
  exfalso. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd in E.
  destruct (m _); [discriminate|]. exact (Hrom (Z.of_nat i) ltac:(lia) E).
Qed.



Definition KEEP (P : Prop) : Prop := P.
Lemma keep_intro : forall P : Prop, P -> KEEP P. Proof. intros P H. exact H. Qed.
Lemma keep_elim : forall P : Prop, KEEP P -> P. Proof. intros P H. exact H. Qed.

 
Lemma avail_cb4_c4 : forall (m : mem) (A : Z) (bs : list byte), length bs = 4%nat ->
  rw_cells psegsUS m A [CB 4 bs] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs Hl C. apply (rw_cells_rebytes m A _ _ C); [cbn; tauto|].
  cbn [cells_bytes cbytes]. f_equal. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le4.
  pose proof (avail_bytes_le_bound bs) as Hb. rewrite Hl in Hb. change (8 * Z.of_nat 4) with 32 in Hb.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). rewrite Z.mod_small by lia.
  pose proof (avail_le_bytes_inv bs) as E. rewrite Hl in E. exact E.
Qed.

 
Lemma avail_cells_cut3 : forall (m : mem) (A : Z) (X : list Z) (lo hi : Z), 0 <= lo <= hi -> hi <= Z.of_nat (length X) ->
  rw_cells psegsUS m A [CB (length X) (zbytes X)] ->
  rw_cells psegsUS m A [CB (Z.to_nat lo) (zbytes (firstn (Z.to_nat lo) X)); CB (Z.to_nat (hi - lo)) (zbytes (gz_slice X lo hi));
                        CB (length X - Z.to_nat hi) (zbytes (skipn (Z.to_nat hi) X))].
Proof.
  intros m A X lo hi H0 H1 C. apply (rw_cells_rebytes m A _ _ C).
  - cbn [cells_wf cell_wf]. unfold zbytes. rewrite !length_map, length_firstn, length_skipn.
    rewrite avail_slice_length by lia. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold zbytes, gz_slice. rewrite <- !map_app. f_equal.
    replace (Z.to_nat hi) with (Z.to_nat (hi - lo) + Z.to_nat lo)%nat by lia.
    rewrite <- skipn_skipn, firstn_skipn, firstn_skipn. reflexivity.
Qed.

Section GzAvailPfU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable GZLOAD_DEPTH_SU : Z.
  Hypothesis HDL : 0 <= GZLOAD_DEPTH_SU.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
  Variable rclientS : list block -> Z -> Z -> Prop.
   
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_PRELRO_HSTORE : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
   
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis BMAP_IN : forall (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) (k : block),
    bmapS bl LBL b = Some k -> In k LBL.
  

  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
   
  Hypothesis GZ_TLS_BELOW : GzDpostSeqP.GZ_TLS_BELOW RATPS.
   
  Hypothesis GZ_PRELRO_ABOVE : forall m1 m2 : mem, prelro0S m1 -> (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) -> prelro0S m2.

  

  Lemma avail_callee_pre : forall (D TICKS : Z) (m m2 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp sp' tp : word) (fc : bv 32) (lo B A n : Z) (kb : block),
    0 <= D ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (32 + D) TICKS m st d
      LB LBL ra sp tp fc lo B ->
    bv_unsigned sp' = bv_unsigned sp - 32 -> bv_unsigned ra' mod 2 = 0 ->
    In kb (LB ++ LBL) -> blk_addr kb <= A -> A + n <= blk_addr kb + blk_size kb ->
    (forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) -> ~ (A <= bv_unsigned x < A + n) ->
       m2 x = m x) ->
    Frame.wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 32) ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m2 st d
      LB LBL ra' sp' tp fc lo B.
   
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW GZ_SCHED_FRAME
    GZ_SCHED_BELOW rclientS GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X
    GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS.
    intros D TICKS m m2 st d LB LBL ra ra' sp sp' tp fc lo B A n kb HD Hpre Hsp' Hra' Hkb HA HAn U WM MI2 ST2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m kb HR Hkb) as (HK0 & HK1 & HK2).
    assert (UB : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb. apply U; [lia|]. intros Hin. apply Hb. exists kb. split; [exact Hkb| lia]. }
     
    assert (MX : DrvAgree.magree psegsUS (fun a => GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m2).
    { intros a Ha Hx. split; [| apply WM].
      apply U; rewrite wa_unsigned by lia.
      - destruct Hx as [Hx|[Hx|Hx]]; [lia | lia | pose proof (GZ_SCHED_BELOW a Hx); lia].
      - intros Hin. subst tp. apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR); [| exact Hx].
        exists kb. split; [exact Hkb| lia]. }
    split.
    - split; [exact (GZ_RHEAP_HSTORE st (LB ++ LBL) m m2 HR WM UB)|].
      split; [exact HL|]. split; [exact HND|].
      split.
      { apply (GZ_RAUXV_HSTORE st (LB ++ LBL) m m2 B HAUX HR WM).
        intros x [[Hx Hb]|Hx]; [exact (UB x Hx Hb)| apply U; lia]. }
      split; [lia|].
      split.
      { split.
        { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m2 _ MX); [| exact HSYS].
          intros a Ha. left. exact Ha. }
        split; [rewrite Hsp'; exact ST2|]. split; [lia|]. split; [exact MI2|]. split; [lia | exact HTP]. }
      split.
      { split; [| split; [lia | exact HEAP2]].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m2 _ _ MX HERR). cbn [cells_size csize].
        intros a Ha. right. left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m m2 d HSCH WM). intros x Hx. pose proof (GZ_SCHED_BELOW _ Hx) as HxB.
        apply U; [lia|]. intros Hin. apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m (bv_unsigned x) HR).
        - exists kb. split; [exact Hkb| lia].
        - right. right. exact Hx. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPE|]. split; [rewrite Hsp'; lia|].
      split; [exact Hra'|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [exact (GZ_PRELRO_HSTORE st (LB ++ LBL) m m2 HPRL HR WM UB)|].
      split.
      { destruct HLOC as (H48 & L & c & HL1 & HL2 & HROM). split; [exact H48|].
         
        assert (RP : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => A <= a < A + n) m m2).
        { apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) _ m m2 HATOP); [| exact WM |].
          - intros k Hk. exact (proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hk))).
          - intros x Hx Hn. apply U; [lia | exact Hn]. }
        pose proof HL2 as [HL2w (HL2a & HL2b & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL2w) in HL2b.
        cbn [cells_size csize] in HL2b.
        pose proof HL1 as [HL1w (HT0 & HT1 & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL1w) in HT1.
        cbn [cells_size csize] in HT1.
        destruct (avail_ro_c8_rom psegsUS m2 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) HROM) as (c' & HC').
        exists L, c'. split; [| split; [exact HC' | exact HROM]].
        apply (avail_ro_cells_agree psegsUS m m2 _ _ HL1). cbn [cells_size csize]. intros i Hi.
        assert (Hti : 0 <= Z.of_nat i < 8) by lia.
        destruct (GZ_TLS_CLIENT (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) Hti) as (HCL & HNX).
        subst tp.
        assert (NX : ~ (A <= bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i < A + n)).
        { intros Hin.
          apply (GZ_RHEAP_TLS st (LB ++ LBL) m (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) HR);
            [exists kb; split; [exact Hkb | lia] | lia]. }
        destruct (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp) _ m m2
                    (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) RP ltac:(lia) HCL NX) as [E _].
        exact E. }
      split; [exact HSCHB|]. split; [exact HAN0|]. split; [exact HANT|]. split; [exact HCFG | exact HIDS].
  Qed.

   
  Lemma avail_rep_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (q h : Z),
    ATOP <= q -> q <= 2 ^ 64 -> RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m L p g ->
    Frame.munch [(q, h)] m m' -> Frame.wmono psegsUS m m' ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m' L p g.
   
  Proof using rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
    intros m m' L p g st LB q h HQ HQ64 HR HIH Hrep MU WM.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : 0 <= p /\ p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha.
      assert (HB : 0 <= a < ATOP).
      { destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
      apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I]. }
    exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.

  Theorem gz_avail_walkSU :
    GzReadSUW.gz_load_in_B2_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep
      gz_infrep
      GZLOAD_DEPTH_SU ->
    GzReadSU.gz_avail_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep
      (32 + GZLOAD_DEPTH_SU).
   
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep
    GZLOAD_DEPTH_SU HDL GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    rclientS GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT
    GZ_RCLIENT_ABOVE GZ_TLS_CLIENT GZ_RHEAP_POS GZ_RHEAP_DISJ BMAP_IN GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
    GZ_RPRES_SHIFT GZ_TLS_BELOW GZ_PRELRO_ABOVE.
    intros HLOAD p g a1 a2.
     
    pose proof (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                  GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT)
      as gz_call_post_seq_wf.
    unfold GzReadP.rd_contract, GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap (Hptr & Hrh & Hsz) Hxe _.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hptr as (HP0 & HP8).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & _ & _ & _ & _ & _ & Hrest & _ & _ & Hap).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). lia. }
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    assert (E32 : gz_s32 (gz_err g)).
    { cbn [In] in HERR.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
             ZIface.Z_MEM_ERROR in HERR.
      unfold gz_s32. lia. }
    assert (F32 : gz_s32 (gz_eof g)) by (unfold gz_s32; lia).
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    assert (SHORT : forall (rv : Z) (m' : mem) (y11 y12 : word),
      Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp) ->
      evt psegsUS (QP ((rv, g), d) st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) y11 y12 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsUS))).
    { intros rv m' y11 y12 MU WM MI' ST'. apply evt_done. subst QP. cbv beta iota.
      exists t0, t1, t2, y11, y12, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|]. split.
      - exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp tp fc lo B
                 (bv_unsigned sp - 32) m' _ Hpre ltac:(lia) MU WM MI' ST').
      - unfold GzReadP.rd_hpost. cbn [snd]. split; [| exact Hrh].
        exact (avail_rep_munch m m' L p g st (LB ++ LBL) (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(lia) ltac:(lia) HR
                 Hheap Hrep MU WM). }
    assert (EKD : (gz_err g = 0 \/ gz_err g = -5) \/ (gz_err g <> 0 /\ gz_err g <> -5)) by lia.
    destruct EKD as [EOK | (EK0 & EK5)].
    2: {  
      apply (avail_implMU _ _ ((-1), g) d st QP _
               (GzReadFacts.gz_avail_m_err StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EK0 EK5)).
      eapply (gz_avail_err_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HSTK ltac:(lia) HMI ltac:(lia) HP8 ltac:(lia) HC E32 EK0 EK5).
      intros m' y11 y12 MU WM MI' ST'. exact (SHORT (-1) m' y11 y12 MU WM MI' ST'). }
    destruct (Z.eq_dec (gz_eof g) 0) as [EF0|EF0].
    2: {  
      apply (avail_implMU _ _ (0, g) d st QP _
               (GzReadFacts.gz_avail_m_eof StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EOK EF0)).
      eapply (gz_avail_ok_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HSTK ltac:(lia) HMI ltac:(lia) HP8 ltac:(lia) RD HC E32 F32 EOK);
      [ intros _ m' y11 y12 MU WM MI' ST'; exact (SHORT 0 m' y11 y12 MU WM MI' ST')
      | intros E; exfalso; exact (EF0 E) ]. }
     
    destruct HSZC as [(HS00 & _ & _) | (_ & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)]; [lia|].
    destruct (GzReadFacts.gz_avail_m_load StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g bi ii
                (ZHooksS.gs0 d) EOK EF0 Hin) as (kk & EM & EK).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (BU : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((kin & Hkin & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    pose proof (in_owned_in g bi ii Hin) as HOwn.
    assert (HBi : In bi (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOwn).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDb & HIN & HIDu).
    destruct (HIN bi HBi) as (kin' & Hkin' & HinL). rewrite Hkin in Hkin'. injection Hkin' as <-.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m kin HR HinL) as (HK0 & HK1 & HK2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kin HR HinL) as HKP.
    pose proof (Hap bi kin HOwn Hkin) as APk.
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
     
    clear HHOW HAG HEOF HPAST HGZ HSI HS0 HCAR HPATH HHN HSK HERR.
    assert (AP0 : KEEP (ia + gz_size g <= p \/ p + 248 <= ia)) by (apply keep_intro; clear - APk HA Hn Hlen; lia).
    clear APk.
    apply keep_intro in HSAP. apply keep_intro in HNI. apply keep_intro in EOK. apply keep_intro in HP8.
    apply keep_intro in Hxe. apply keep_intro in HSP16.
     
    set (lo' := fst (gz_in_live g)) in *. set (hi' := snd (gz_in_live g)) in *.
    pose proof Ci as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (CW1 & CW2 & CW3 & _).
    unfold zbytes in CW2. rewrite length_map, avail_slice_length in CW2 by lia.
    set (L0 := map bv_unsigned j1 ++ gz_slice ii lo' hi' ++ map bv_unsigned j2).
    assert (HL0 : length L0 = length ii).
    { unfold L0. rewrite !length_app, !length_map, CW1, CW3. rewrite avail_slice_length by lia. lia. }
    assert (CIN : rw_cells psegsUS m ia [CB (length L0) (zbytes L0)]).
    { apply (rw_cells_rebytes m ia _ _ Ci).
      - cbn [cells_wf cell_wf]. split; [unfold zbytes; apply length_map | exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold L0, zbytes. rewrite !map_app.
        rewrite !DrvAgree.zbytes_map_unsigned'. reflexivity. }
    assert (HSL : gz_slice L0 lo' hi' = gz_slice ii lo' hi').
    { apply avail_slice_agree; [lia | rewrite HL0; lia | lia |].
      intros i Hi1. unfold L0.
      rewrite app_nth2 by (rewrite length_map, CW1; lia). rewrite length_map, CW1.
      rewrite app_nth1 by (rewrite avail_slice_length by lia; lia).
      rewrite avail_slice_nth by lia. f_equal. lia. }
    assert (HQ0 : 0 < gz_avail_in g ->
                  exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= Z.of_nat (length L0)).
    { intros H. destruct (keep_elim _ HNI H) as (q & E1 & E2 & E3). exists q. split; [exact E1|]. split; [exact E2|].
      rewrite HL0. lia. }
    destruct (avail_ii_agree g L0 ii HL0 ltac:(lia) HQ0 HSL) as (EF & ES).
     
    match goal with |- implM _ ?C _ _ _ => set (CC := C) end.
    apply (implM_evt psegsUS CC st QP (fun ms1 => implM psegsUS CC st QP ms1)); [| intros ms1 H; exact H].
    eapply (gz_avail_ok_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              HSTK ltac:(lia) HMI ltac:(lia) (keep_elim _ HP8) ltac:(lia) RD HC E32 F32 (keep_elim _ EOK));
      [intros E; exfalso; exact (E EF0) |].
    intros _ m1 y11 y12 MU1 WM1 MI1 ST1 (fj1 & fj2 & FR1) HC1.
    clear EOK.
    assert (CIN1 : rw_cells psegsUS m1 ia [CB (length L0) (zbytes L0)]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ (DrvAgree.magree_of_munch psegsUS _ m m1 MU1 WM1) CIN).
      cbn [cells_size csize]. intros a Ha. cbn [Frame.outside]. split; [lia | exact I]. }
    eapply (gz_avail_54_a4 _ m1 F fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 y11 y12
              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 L0 HC1 CIN1 MI1 ltac:(lia) ltac:(lia) ltac:(lia) HAI HSZM (keep_elim _ HNI)
              (keep_elim _ AP0)).
    intros m2 t0c t1c a1c a2c a3c a4c a5c a6c a7c HC2 CIN2 MI2 MU2 WM2.
    eapply (gz_avail_a4_call _ m2 F fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0c t1c t2 s0 s1 a1c a2c
              a3c a4c a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p g pa ma ia oa nx st0 jk hw ef rs fn ni no
              ao pad1 pad2 zr1 zr2 HC2 HAI HSZM ltac:(lia) ltac:(lia)).
    intros a2d a4d Ha2d Ha2x.
    apply evt_done.
     
    set (sp' := Z_to_bv 64 (bv_unsigned sp + -32)).
    assert (Hsp' : bv_unsigned sp' = bv_unsigned sp - 32) by (unfold sp'; rewrite unsigned_lit by lia; lia).
    set (ii1 := GzReadFacts.gz_avail_ii g ii) in *.
    set (gin := gz_set_in (Some (bi, ii1)) g).
    set (hv := bv_unsigned sp' + 12).
     
    assert (U02 : forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) ->
                  ~ (ia <= bv_unsigned x < ia + Z.of_nat (length L0)) -> m2 x = m x).
    { intros x Hx1 Hx2. rewrite (MU2 x ltac:(cbn [Frame.outside]; split; [exact Hx2 | exact I])).
      apply MU1. cbn [Frame.outside]. split; [lia | exact I]. }
    pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WM02.
    assert (ST2 : stk psegsUS m2 lo (bv_unsigned sp - 32)).
    { replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
      apply (Frame.stk_transport_disjoint psegsUS _ m1 m2 lo _ ST1 MU2 WM2).
      cbn [Frame.disjoint_from]. split; [lia | exact I]. }
     
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 12 fj1; CB 4 fj2; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ (DrvAgree.magree_of_munch psegsUS _ m1 m2 MU2 WM2) FR1).
      cbn [cells_size csize Nat.add]. intros a Ha. cbn [Frame.outside]. split; [lia | exact I]. }
    eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 _
              (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk gin (gz_size g - gz_avail_in g))
              kk (GzReadFacts.gz_avail_tail g bi ii1) d st _ QP _ EM EK).
    -  
      assert (HLEN1 : Z.of_nat (length ii1) = gz_size gin) by (unfold ii1; rewrite GzReadFacts.gz_avail_ii_length; exact Hlen).
      pose proof (HLOAD p gin (Z_to_bv 64 (ia + gz_avail_in g)) a2d (Z_to_bv 64 hv) bi ii1 hv eq_refl HLEN1 Ha2d Ha2x
                    ltac:(unfold hv; rewrite unsigned_lit by lia; reflexivity)) as HL1.
      unfold GzReadP.rdo_contractB in HL1. apply keep_intro in Ha2d.
      eapply (HL1 d st LB LBL m2 _ _ gp tp t0c t1c t2 _ s1 _ _ a2d _ a4d a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                t5 t6 F fc lo B).
      +  
        split; [rewrite unsigned_lit by lia; reflexivity|]. split; [reflexivity|]. split; reflexivity.
      +  
        apply (avail_callee_pre GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m m2 st d LB LBL ra
                 (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xd8))) sp sp' tp fc lo B ia
                 (Z.of_nat (length L0)) kin HDL Hpre Hsp' ltac:(rewrite unsigned_lit by lia; reflexivity) HinL
                 ltac:(lia) ltac:(lia) U02 WM02 MI2 ST2).
      +  
        pose proof (avail_rep_munch m m1 L p g st (LB ++ LBL) (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(lia)
                      ltac:(lia) HR Hheap Hrep MU1 WM1) as Hrep1.
        

        assert (BB1 : GzBytesS.buf_bytes_ok (Some (bi, ii1))).
        { pose proof Hrep as Hrq. unfold GzReadP.rep, gzrep in Hrq.
          destruct Hrq as (pa' & ma' & ia' & oa' & nx' & st' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2'
                           & zr1' & zr2' & _ & _ & _ & _ & _ & _ & HRG & _).
          pose proof (GzBytesS.gz_bytes_ok_in g (GzBytesS.gz_ranges_bytes g HRG)) as HB. rewrite Hin in HB.
          unfold GzBytesS.buf_bytes_ok in HB |- *. unfold ii1. apply avail_ii_bytes. exact HB. }
        apply (GzRepInP.gzrep_set_in_moved psegsUS gz_defrep gz_infrep FDH FIH m1 m2 L p g bi ii ii1 kin Hrep1 Hin Hkin
                 ltac:(unfold ii1; apply GzReadFacts.gz_avail_ii_length) BB1 HNDb).
        * intros b2 k2 Hb2 Hne Hk2. destruct (HIN b2 Hb2) as (k2' & Hk2' & Hin2). rewrite Hk2 in Hk2'.
          injection Hk2' as <-. pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k2 HR Hin2) as (H20 & H21 & H22).
          split; [lia|]. split; [lia|].
          apply (GZ_RHEAP_DISJ st (LB ++ LBL) m k2 kin HR Hin2 HinL). intros Eid. apply Hne.
          exact (HIDu b2 bi k2 kin Hb2 HBi Hk2 Hkin Eid).
        * exact WM2.
        * intros a Ha Hna. apply MU2. rewrite wa_unsigned by lia. cbn [Frame.outside].
          split; [| exact I]. rewrite HL0, <- HA. exact Hna.
        * pose proof (avail_cells_cut3 m2 ia (GzReadFacts.gz_avail_ii g L0) lo' hi' ltac:(lia)
                        ltac:(rewrite GzReadFacts.gz_avail_ii_length, HL0; lia)
                        ltac:(rewrite GzReadFacts.gz_avail_ii_length; exact CIN2)) as C3.
          rewrite ES, GzReadFacts.gz_avail_ii_length, HL0 in C3. rewrite <- HA in C3.
          eexists _, _. exact C3.
      +  
        unfold gin, GzStateP.gz_in_heap. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin). exact Hheap.
      +  
        split; [split; [exact HP0 | exact (keep_elim _ HP8)] |].
        split; [exact Hsz|].
         
        exact (GzPathS.gz_path_ok_eq g gin eq_refl (GzReadM.gz_rhinv_path g Hrh)).
      +  
        split.
        { exists kin. split; [exact Hkin|]. split; [rewrite unsigned_lit by lia; rewrite HA; reflexivity|].
          assert (CS2 : rw_cells psegsUS m2 ia
                          ([CB (Z.to_nat (gz_avail_in g))
                              (zbytes (firstn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L0)))] ++
                           [CB (length L0 - Z.to_nat (gz_avail_in g))
                              (zbytes (skipn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L0)))])).
          { apply (rw_cells_rebytes m2 ia _ _ CIN2).
            - cbn [app cells_wf cell_wf]. unfold zbytes. rewrite !length_map, length_firstn, length_skipn,
                GzReadFacts.gz_avail_ii_length. clear - HAI Hlen HL0. lia.
            - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. unfold zbytes. rewrite <- map_app, firstn_skipn.
              reflexivity. }
          destruct (rw_cells_split2 m2 ia _ _ CS2) as [SP1 _].
          rewrite EF in SP1. rewrite <- HA in SP1. exact SP1. }
        split; [exact (keep_elim _ Hxe)|].
        split; [pose proof (keep_elim _ HSP16) as H16; unfold hv; rewrite Hsp'; first [clear - H16 HATOP HLOD HDL HPB; lia | lia]|].
        split.
        { exists (Z_to_bv 64 (bytes_le_to_Z fj2)).
          pose proof (rw_cells_split2 m2 (bv_unsigned sp + -32) [CB 12 fj1] [CB 4 fj2; C8 s0; C8 ra] FR2)
            as [_ R1].
          pose proof (rw_cells_split2 m2 _ [CB 4 fj2] [C8 s0; C8 ra] R1) as [R2 _].
          pose proof R2 as [[RW _] _]. cbn [cells_wf cell_wf] in RW.
          pose proof (avail_cb4_c4 m2 _ fj2 (proj1 RW) R2) as R3. cbn [cells_size csize] in R3.
          unfold hv. rewrite Hsp'. replace (bv_unsigned sp - 32 + 12) with (bv_unsigned sp + -32 + Z.of_nat 12) by lia.
          exact R3. }
        split.
        2: {  
             intros pm1 pm2 PR1 PU12. apply (GZ_PRELRO_ABOVE pm1 pm2 PR1). intros px Hpx. apply PU12. intros Hph.
             unfold hv in Hph. rewrite Hsp' in Hph. lia. }
        intros a Ha. unfold hv in Ha. rewrite Hsp' in Ha. split; [| split].
        * intros Hfp. destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [lia|].
          unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
          destruct (HIN b Hb) as (k' & Hk' & Hin'). unfold L in Hk'. rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin') as (_ & _ & HB0). first [clear - HB0 Hfp Ha HATOP HLOD HDL; lia | lia].
        * intros Hx. destruct Hx as [Hx|[Hx|Hx]].
          -- pose proof (keep_elim _ HSAP). lia.
          -- destruct HERRP as (_ & HEAP1 & _). lia.
          -- pose proof (GZ_SCHED_BELOW a Hx). lia.
        *  
          intros Ht. pose proof GZ_TLS_BELOW as TB. unfold GzDpostSeqP.GZ_TLS_BELOW in TB.
          first [ rewrite <- (keep_elim _ HTPE) in TB | rewrite <- HTPE in TB ]. lia.
      +  
        intros a Ha. unfold hv in Ha. rewrite Hsp' in Ha. split; [right; rewrite Hsp'; lia | lia].
      +  
        intros a Ha. apply GZ_RCLIENT_ABOVE. unfold hv in Ha. rewrite Hsp' in *. lia.
    -  
      intros r gh1 Hrun d1 st1 ms1 HQ1.
      destruct r as ((rc0 & bytes) & g1).
      cbv beta iota in HQ1.
      destruct HQ1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m3 & LBL'
                       & Ems & Hcp & Hrep3 & (k3 & Hk3 & C31 & C32) & Chv).
      subst ms1. cbv beta in Hrun.
      change (gz_avail_in gin) with (gz_avail_in g) in *. change (gz_size gin) with (gz_size g) in *.
      destruct (GzReadFacts.gz_load_m_keeps StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) gin
                  (gz_size g - gz_avail_in g) (ZHooksS.gs0 d) rc0 bytes g1 gh1 Hrun) as (Hrc & Kin & Kout & Ksz & Kai & Kni).
      pose proof (GzReadFacts.gz_load_m_len StrError.strerror_m ZHooksD.G0 gin (gz_size g - gz_avail_in g)
                    (ZHooksS.gs0 d) rc0 bytes g1 gh1 ltac:(clear - HAI; lia) Hrun) as Hblen.
      apply keep_intro in Hrc.
      assert (Hrunav : GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
                         (ZHooksS.gs0 d) = Prog.MRet (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1), gh1)).
      { transitivity (Prog.mbind (Prog.MRet ((rc0, bytes, g1), gh1)) kk).
        - rewrite <- Hrun. exact EM.
        - change (kk ((rc0, bytes, g1), gh1) = Prog.MRet (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1), gh1)).
          apply EK. }
      assert (HRH : GzReadM.gz_rhinv (snd (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1)))).
      { destruct (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1)) as [rcx gx] eqn:Ef.
        exact (proj2 (GzReadFacts.gz_avail_m_rhinv StrError.strerror_m ZHooksD.G0 g (ZHooksS.gs0 d) rcx gx gh1 Hrh Hsz
                        Hrunav)). }
      set (L3 := bmapS (DState.d_blocks d1) LBL') in *.
      pose proof Hcp as Hcp0. destruct Hcp0 as (Hdp3 & _).
      destruct Hdp3 as (MI3 & ST3 & _ & HR3 & _ & RP3 & _ & _ & _ & _).
       
      assert (MG3 : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 32 <= a < bv_unsigned sp - 20 \/
                                                   bv_unsigned sp - 16 <= a < bv_unsigned sp) m2 m3).
      { intros a Ha Hpa.
        apply (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp') _ m2 m3 a RP3 Ha).
        - apply GZ_RCLIENT_ABOVE. clear - Hpa Hsp'. lia.
        - intros [[Hfp | Hhv] | Hx].
          + destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [clear - Hfp Hpa HPB HATOP HLOD HDL; lia|].
            unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
            destruct (HIN b Hb) as (k' & Hk' & Hin'). unfold L in Hk'. rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin') as (_ & _ & HB0).
            clear - HB0 Hfp Hpa HATOP HLOD HDL. lia.
          + unfold hv in Hhv. clear - Hhv Hpa Hsp'. lia.
          + destruct Hx as [Hx|[Hx|Hx]].
            * pose proof (keep_elim _ HSAP) as HS'. clear - HS' Hx Hpa HLOD HDL. lia.
            * destruct HERRP as (_ & HEAP1 & _). clear - HEAP1 Hx Hpa HLOD HDL. lia.
            * pose proof (GZ_SCHED_BELOW a Hx) as HSB. clear - HSB Hpa HATOP HLOD HDL. lia. }
      assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -32)
                      [CB 12 fj1; C4 (Z_to_bv 64 (Z.of_nat (length bytes))); C8 s0; C8 ra]).
      { pose proof (rw_cells_split2 m2 (bv_unsigned sp + -32) [CB 12 fj1] [CB 4 fj2; C8 s0; C8 ra] FR2)
          as [Q1c Q23].
        pose proof (rw_cells_split2 m2 _ [CB 4 fj2] [C8 s0; C8 ra] Q23) as [_ Q3].
        cbn [cells_size csize Nat.add] in Q23, Q3.
        apply (rw_cells_join2 m3 _ [CB 12 fj1]).
        - apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MG3 Q1c). cbn [cells_size csize Nat.add].
          intros a Ha. left. lia.
        - cbn [cells_size csize Nat.add]. apply (rw_cells_join2 m3 _ [C4 _]).
          + replace (bv_unsigned sp + -32 + Z.of_nat 12) with hv by (unfold hv; rewrite Hsp'; lia). exact Chv.
          + cbn [cells_size csize Nat.add].
            apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MG3 Q3). cbn [cells_size csize Nat.add].
            intros a Ha. right. lia. }
      assert (SK3 : stk psegsUS m3 (bv_unsigned sp') (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize Nat.add] in SK.
        rewrite Hsp'. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
        replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia. exact SK. }
       
      set (g2 := gz_set_in (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in gin)) bytes)) g1) in *.
      pose proof Hrep3 as Hrep3c. unfold GzReadP.rep, gzrep in Hrep3c.
      destruct Hrep3c as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13 & pad23
                          & zr13 & zr23 & Hself3 & HC3 & _ & _ & _ & _ & _ & Hrest3 & _ & _ & _).
      assert (HSZ2 : gz_size g2 = gz_size g) by (unfold g2; cbn [gz_set_in gz_size]; rewrite Ksz; reflexivity).
      assert (HAI2 : gz_avail_in g2 = gz_avail_in g) by (unfold g2; cbn [gz_set_in gz_avail_in]; rewrite Kai; reflexivity).
      assert (HIA3 : ia3 = blk_addr k3).
      { destruct Hrest3 as (_ & _ & _ & Hbuf3 & _).
        assert (BU3 : gz_bufs g2 = true) by (unfold gz_bufs; rewrite HSZ2; apply negb_true_iff, Z.eqb_neq; lia).
        destruct (Hbuf3 BU3) as [Hi3 _]. unfold buf_ok in Hi3. unfold g2 in Hi3. cbn [gz_set_in gz_in] in Hi3.
        destruct Hi3 as ((k' & Hk' & HA' & _) & _). rewrite Hk3 in Hk'. injection Hk' as <-. lia. }
      assert (HBS : bi <> gz_self g).
      { intros E. pose proof HNDb as ND. change (gz_blks g) with (gz_self g :: gz_owned g) in ND.
        apply list_relations.list.NoDup_cons_1_1 in ND. apply ND. apply list_elem_of_In. rewrite <- E. exact HOwn. }
       
      assert (BEF : forall x : word, ~ (bv_unsigned sp' <= bv_unsigned x < bv_unsigned sp) ->
                    ~ (GzStateP.gzfp L p g (bv_unsigned x) \/ GzReadP.no_buf (bv_unsigned x)) -> m2 x = m x).
      { intros x Hx HX. apply U02; [lia|]. intros Hwin. apply HX. left. right.
        exists bi, kin. split; [exact HBi|]. split; [exact HBS|]. split; [exact Hkin|]. rewrite HA.
        clear - Hwin HA Hn HL0. lia. }
      assert (WIN : forall a, (GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4)) ->
                    (GzStateP.gzfp L p g a \/ GzReadP.no_buf a) \/ (bv_unsigned sp' <= a < bv_unsigned sp)).
      { intros a [Hfp | Hhv].
        - left. left. destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [left; exact Hfp|].
          right. exists b, k0. unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
          split; [exact Hb|]. split; [exact Hbs|]. split; [exact Hk | exact Hfp].
        - right. unfold hv in Hhv. lia. }
      rewrite ret_pc_even by lia.
      assert (ST3' : stk psegsUS m3 lo (bv_unsigned sp + -32))
        by (replace (bv_unsigned sp + -32) with (bv_unsigned sp') by (clear - Hsp'; lia); exact ST3).
      assert (T1 : lo <= bv_unsigned sp - 32) by (clear - HLOD HDL; lia).
      assert (T2 : p + 248 <= lo) by (clear - HPB HATOP; lia).
      assert (T3 : 0 <= gz_avail_in g2) by (rewrite HAI2; clear - HAI; lia).
      assert (T4 : gz_avail_in g2 + Z.of_nat (length bytes) < 2 ^ 31) by (rewrite HAI2; clear - HAI Hblen HSZM; lia).
      eapply (gz_avail_tail _ m3 F' fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3' t4' t5' t6' p rc0 (Z.of_nat (length bytes)) lo g2 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3
                rs3 fn3 ni3 no3 ao3 pad13 pad23 zr13 zr23 fj1 ST3' T1 MI3 HP0 T2 FR3 HC3 (keep_elim _ Hrc)
                (Nat2Z.is_nonneg _) T3 T4).
      +  
        intros Hm1 y11'. apply evt_done. subst rc0. subst QP. cbv beta iota.
        exists t0', t1', t2', y11', b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m3, LBL'.
        split; [reflexivity|]. split.
        * exact (gz_call_post_seq_wf (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp sp' tp fc fc' lo B
                   m2 m3 m3 (fun a => GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4))
                   (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) st1 d1 LBL' Hpre ltac:(lia) BEF WM02 Hcp
                   (fun x _ _ => eq_refl) (Frame.wmono_refl psegsUS m3) MI3 SK3 WIN).
        * split; [exact Hrep3 | exact HRH].
      +  
        intros H0 m4 y11' y12' y13' MU4 WM4 MI4 CN4. apply evt_done. subst rc0. subst QP. cbv beta iota.
        exists t0', t1', t2', y11', y12', y13', b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m4, LBL'.
        split; [reflexivity|].
        destruct Hself3 as (ks & Hks & Hks1 & Hks2).
        pose proof (BMAP_IN _ _ _ _ Hks) as HksL.
        split.
        * apply (gz_call_post_seq_wf (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp sp' tp fc fc' lo B
                   m2 m3 m4 (fun a => GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4))
                   (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) st1 d1 LBL' Hpre ltac:(lia) BEF WM02 Hcp);
            [| exact WM4 | exact MI4 | | exact WIN].
          -- intros x Hx HX. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hw. apply HX. split.
             ++ left. left. lia.
             ++ exists ks. split; [apply in_or_app; right; exact HksL | clear - Hks1 Hks2 Hw; lia].
          -- assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -32)
                             [CB 12 fj1; C4 (Z_to_bv 64 (Z.of_nat (length bytes))); C8 s0; C8 ra]).
             { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4) FR3).
               cbn [cells_size csize Nat.add]. intros a Ha. cbn [Frame.outside]. split; [lia | exact I]. }
             pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize Nat.add] in SK.
             rewrite Hsp'. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
             replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia. exact SK.
        * unfold GzReadP.rd_hpost. split; [| exact HRH].
          change (GzReadP.rep psegsUS gz_defrep gz_infrep m4 L3 p
                    (gz_set_next_in (GpBuf 0) (gz_set_avail_in (gz_avail_in g + Z.of_nat (length bytes)) g2))).
          assert (HWL : length (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) = length ii).
          { rewrite GzReadFacts.write_at_length. unfold ii1. apply GzReadFacts.gz_avail_ii_length. }
          assert (HA0n : 0 <= gz_avail_in g + Z.of_nat (length bytes)
                         <= Z.of_nat (length (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)))
            by (rewrite HWL; clear - HAI Hblen Hlen; lia).
          assert (HA32 : gz_avail_in g + Z.of_nat (length bytes) < 2 ^ 32) by (clear - HAI Hblen HSZM; lia).
          apply (GzRepInP.gzrep_in_refill_w psegsUS gz_defrep gz_infrep FDH FIH m3 m4 L3 p g2 bi
                   (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) k3 (gz_avail_in g + Z.of_nat (length bytes))
                   Hrep3 eq_refl Hk3 HA0n HA32); [| | exact WM4 | exact MU4 |].
          --  
             pose proof (rw_cells_join2 m3 (blk_addr k3) _ _ C31
                           ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; exact C32)) as CJ.
             apply (rw_cells_rebytes m3 _ _ _ CJ).
             ++ cbn [cells_wf cell_wf]. split; [| exact I]. unfold zbytes. rewrite length_map, length_firstn, HWL.
                clear - HAI Hblen Hlen. lia.
             ++ cbn [cells_bytes cbytes app]. rewrite !app_nil_r. unfold zbytes. rewrite <- map_app. f_equal.
                pose proof (GzReadFacts.write_at_slice0 ii1 (Z.to_nat (gz_avail_in g)) bytes
                              ltac:(unfold ii1; rewrite GzReadFacts.gz_avail_ii_length; clear - HAI Hblen Hlen; lia))
               as WS.
                unfold gz_slice in WS. rewrite Z.sub_0_r in WS. replace (Z.to_nat 0) with 0%nat in WS by reflexivity.
                cbn [skipn] in WS. rewrite Nat2Z.id in WS.
                replace (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes)))
                  with (Z.to_nat (gz_avail_in g) + length bytes)%nat by (clear - HAI; lia). exact WS.
          --  
             intros bb2 k2 Hb2 Hk2. pose proof (BMAP_IN _ _ _ _ Hk2) as HinL2.
             pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL') m3 k2 HR3 (in_or_app _ _ _ (or_intror HinL2))) as (A0 & A1 & A2).
             first [clear - A0 A1 A2 HATOP HLOD HDL HSPR HSPB HB47; lia | lia].
          -- rewrite <- HIA3. rewrite <- HAI2. exact CN4.
  Qed.
  

  Theorem gz_avail_walkSUW2 :
    GzReadSUW.gz_load_in_B2K_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep GZLOAD_DEPTH_SU ->
    GzReadSUW.gz_avail_stmtSUW2 RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep
      gz_infrep (32 + GZLOAD_DEPTH_SU).
   
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep
    GZLOAD_DEPTH_SU HDL GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    rclientS GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT
    GZ_RCLIENT_ABOVE GZ_TLS_CLIENT GZ_RHEAP_POS GZ_RHEAP_DISJ BMAP_IN GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
    GZ_RPRES_SHIFT GZ_TLS_BELOW GZ_PRELRO_ABOVE.
    intros HLOAD p g a1 a2.
     
    pose proof (@GzDpostSeqP.gz_call_post_seq_wf rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                  rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                  GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT)
      as gz_call_post_seq_wf.
    unfold GzReadPW2.rdo_contractBKDH.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Ha2) Hpre Hrep Hheap (Hptr & Hrh & Hsz & Hwq & Hui & Hhw) _ Hxe _ _.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hptr as (HP0 & HP8).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (HMODE & HHOW & HSZC & HHV & HHN & HAI & HNI & HSK & HAG & HEOF & HPAST & HGZ & HSI & HWANT & HSZM &
                      HS0 & HCAR & HERR & HPATH).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & _ & _ & _ & _ & _ & Hrest & _ & _ & Hap).
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin) as (_ & _ & HBk). lia. }
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    assert (E32 : gz_s32 (gz_err g)).
    { cbn [In] in HERR.
      unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
             ZIface.Z_MEM_ERROR in HERR.
      unfold gz_s32. lia. }
    assert (F32 : gz_s32 (gz_eof g)) by (unfold gz_s32; lia).
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HMODE; apply Z.eqb_refl).
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    assert (SHORT : forall (rv : Z) (m' : mem) (y11 y12 : word),
      Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
      stk psegsUS m' lo (bv_unsigned sp) ->
      evt psegsUS (QP ((rv, g), d) st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rv) y11 y12 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsUS))).
    { intros rv m' y11 y12 MU WM MI' ST'. apply evt_done. subst QP. cbv beta iota.
      exists t0, t1, t2, y11, y12, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|]. split.
      - exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp tp fc lo B
                 (bv_unsigned sp - 32) m' _ Hpre ltac:(lia) MU WM MI' ST').
      - split.
        { unfold GzCallP.gz_lkeep. intros x e0 k0 _ _ Hk0. exact (BMAP_IN _ _ _ _ Hk0). }
        split; [exact Hheap|].
        split; [exact I|].
        split.
        { unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost. cbn [snd].
          split; [split; [| exact Hrh] |].
          - exact (avail_rep_munch m m' L p g st (LB ++ LBL) (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(lia) ltac:(lia)
                     HR Hheap Hrep MU WM).
          - split; [exact Hwq|]. split; [exact Hui|]. intros Hc. exfalso. exact (Hhw Hc). }
        split; [intros b0 _ _; reflexivity|].
        split.
        { intros a Ha. apply MU. rewrite wa_unsigned by (clear - Ha HP0 HPB HATOP HLOD HDL HSPR; lia).
          cbn [Frame.outside]. split; [clear - Ha HP0 HPB HATOP HLOD HDL; lia | exact I]. }
        { intros bo oo ko Ho1 Hko a Ha. apply MU.
          pose proof (BMAP_IN _ _ _ _ Hko) as KOL.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m ko HR (in_or_app _ _ _ (or_intror KOL))) as (KO0 & KO1 & KO2).
          rewrite wa_unsigned by (clear - Ha KO0 KO2 HATOP HLOD HDL HSPR; lia).
          cbn [Frame.outside]. split; [clear - Ha KO0 KO2 HATOP HLOD HDL; lia | exact I]. } }
    assert (EKD : (gz_err g = 0 \/ gz_err g = -5) \/ (gz_err g <> 0 /\ gz_err g <> -5)) by lia.
    destruct EKD as [EOK | (EK0 & EK5)].
    2: {  
      apply (avail_implMU _ _ ((-1), g) d st QP _
               (GzReadFacts.gz_avail_m_err StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EK0 EK5)).
      eapply (gz_avail_err_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HSTK ltac:(lia) HMI ltac:(lia) HP8 ltac:(lia) HC E32 EK0 EK5).
      intros m' y11 y12 MU WM MI' ST'. exact (SHORT (-1) m' y11 y12 MU WM MI' ST'). }
    destruct (Z.eq_dec (gz_eof g) 0) as [EF0|EF0].
    2: {  
      apply (avail_implMU _ _ (0, g) d st QP _
               (GzReadFacts.gz_avail_m_eof StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g
                  (ZHooksS.gs0 d) EOK EF0)).
      eapply (gz_avail_ok_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                HSTK ltac:(lia) HMI ltac:(lia) HP8 ltac:(lia) RD HC E32 F32 EOK);
      [ intros _ m' y11 y12 MU WM MI' ST'; exact (SHORT 0 m' y11 y12 MU WM MI' ST')
      | intros E; exfalso; exact (EF0 E) ]. }
     
    destruct HSZC as [(HS00 & _ & _) | (_ & bi & ii & bo & oo & Hin & Hlen & Hout & Hlo)]; [lia|].
    destruct (GzReadFacts.gz_avail_m_load StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) g bi ii
                (ZHooksS.gs0 d) EOK EF0 Hin) as (kk & EM & EK).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (BU : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((kin & Hkin & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    pose proof (in_owned_in g bi ii Hin) as HOwn.
    assert (HBi : In bi (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HOwn).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDb & HIN & HIDu).
    destruct (HIN bi HBi) as (kin' & Hkin' & HinL). rewrite Hkin in Hkin'. injection Hkin' as <-.
    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m kin HR HinL) as (HK0 & HK1 & HK2).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m kin HR HinL) as HKP.
    pose proof (Hap bi kin HOwn Hkin) as APk.
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
     
    clear HHOW HAG HEOF HPAST HGZ HSI HS0 HCAR HPATH HHN HSK HERR.
    assert (AP0 : KEEP (ia + gz_size g <= p \/ p + 248 <= ia)) by (apply keep_intro; clear - APk HA Hn Hlen; lia).
    clear APk.
    apply keep_intro in HSAP. apply keep_intro in HNI. apply keep_intro in EOK. apply keep_intro in HP8.
    apply keep_intro in Hxe. apply keep_intro in HSP16.
     
    set (lo' := fst (gz_in_live g)) in *. set (hi' := snd (gz_in_live g)) in *.
    pose proof Ci as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as (CW1 & CW2 & CW3 & _).
    unfold zbytes in CW2. rewrite length_map, avail_slice_length in CW2 by lia.
    set (L0 := map bv_unsigned j1 ++ gz_slice ii lo' hi' ++ map bv_unsigned j2).
    assert (HL0 : length L0 = length ii).
    { unfold L0. rewrite !length_app, !length_map, CW1, CW3. rewrite avail_slice_length by lia. lia. }
    assert (CIN : rw_cells psegsUS m ia [CB (length L0) (zbytes L0)]).
    { apply (rw_cells_rebytes m ia _ _ Ci).
      - cbn [cells_wf cell_wf]. split; [unfold zbytes; apply length_map | exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold L0, zbytes. rewrite !map_app.
        rewrite !DrvAgree.zbytes_map_unsigned'. reflexivity. }
    assert (HSL : gz_slice L0 lo' hi' = gz_slice ii lo' hi').
    { apply avail_slice_agree; [lia | rewrite HL0; lia | lia |].
      intros i Hi1. unfold L0.
      rewrite app_nth2 by (rewrite length_map, CW1; lia). rewrite length_map, CW1.
      rewrite app_nth1 by (rewrite avail_slice_length by lia; lia).
      rewrite avail_slice_nth by lia. f_equal. lia. }
    assert (HQ0 : 0 < gz_avail_in g ->
                  exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ q + gz_avail_in g <= Z.of_nat (length L0)).
    { intros H. destruct (keep_elim _ HNI H) as (q & E1 & E2 & E3). exists q. split; [exact E1|]. split; [exact E2|].
      rewrite HL0. lia. }
    destruct (avail_ii_agree g L0 ii HL0 ltac:(lia) HQ0 HSL) as (EF & ES).
     
    match goal with |- implM _ ?C _ _ _ => set (CC := C) end.
    apply (implM_evt psegsUS CC st QP (fun ms1 => implM psegsUS CC st QP ms1)); [| intros ms1 H; exact H].
    eapply (gz_avail_ok_path _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 p lo g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              HSTK ltac:(lia) HMI ltac:(lia) (keep_elim _ HP8) ltac:(lia) RD HC E32 F32 (keep_elim _ EOK));
      [intros E; exfalso; exact (E EF0) |].
    intros _ m1 y11 y12 MU1 WM1 MI1 ST1 (fj1 & fj2 & FR1) HC1.
    clear EOK.
    assert (CIN1 : rw_cells psegsUS m1 ia [CB (length L0) (zbytes L0)]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ (DrvAgree.magree_of_munch psegsUS _ m m1 MU1 WM1) CIN).
      cbn [cells_size csize]. intros a Ha. cbn [Frame.outside]. split; [lia | exact I]. }
    eapply (gz_avail_54_a4 _ m1 F fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 y11 y12
              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 L0 HC1 CIN1 MI1 ltac:(lia) ltac:(lia) ltac:(lia) HAI HSZM (keep_elim _ HNI)
              (keep_elim _ AP0)).
    intros m2 t0c t1c a1c a2c a3c a4c a5c a6c a7c HC2 CIN2 MI2 MU2 WM2.
    eapply (gz_avail_a4_call _ m2 F fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0c t1c t2 s0 s1 a1c a2c
              a3c a4c a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p g pa ma ia oa nx st0 jk hw ef rs fn ni no
              ao pad1 pad2 zr1 zr2 HC2 HAI HSZM ltac:(lia) ltac:(lia)).
    intros a2d a4d Ha2d Ha2x.
    apply evt_done.
     
    set (sp' := Z_to_bv 64 (bv_unsigned sp + -32)).
    assert (Hsp' : bv_unsigned sp' = bv_unsigned sp - 32) by (unfold sp'; rewrite unsigned_lit by lia; lia).
    set (ii1 := GzReadFacts.gz_avail_ii g ii) in *.
    set (gin := gz_set_in (Some (bi, ii1)) g).
    set (hv := bv_unsigned sp' + 12).
     
    assert (U02 : forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) ->
                  ~ (ia <= bv_unsigned x < ia + Z.of_nat (length L0)) -> m2 x = m x).
    { intros x Hx1 Hx2. rewrite (MU2 x ltac:(cbn [Frame.outside]; split; [exact Hx2 | exact I])).
      apply MU1. cbn [Frame.outside]. split; [lia | exact I]. }
    pose proof (Frame.wmono_trans psegsUS m m1 m2 WM1 WM2) as WM02.
    assert (ST2 : stk psegsUS m2 lo (bv_unsigned sp - 32)).
    { replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
      apply (Frame.stk_transport_disjoint psegsUS _ m1 m2 lo _ ST1 MU2 WM2).
      cbn [Frame.disjoint_from]. split; [lia | exact I]. }
     
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 12 fj1; CB 4 fj2; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ (DrvAgree.magree_of_munch psegsUS _ m1 m2 MU2 WM2) FR1).
      cbn [cells_size csize Nat.add]. intros a Ha. cbn [Frame.outside].
               split; [first [clear - Ha T1 T2 Hsp'; lia | lia] | exact I]. }
    eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 _
              (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk gin (gz_size g - gz_avail_in g))
              kk (GzReadFacts.gz_avail_tail g bi ii1) d st _ QP _ EM EK).
    -  
      assert (HLEN1 : Z.of_nat (length ii1) = gz_size gin) by (unfold ii1; rewrite GzReadFacts.gz_avail_ii_length; exact Hlen).
      pose proof (HLOAD p gin (Z_to_bv 64 (ia + gz_avail_in g)) a2d (Z_to_bv 64 hv) bi ii1 hv eq_refl HLEN1 Ha2d Ha2x
                    ltac:(unfold hv; rewrite unsigned_lit by (first [clear - Hsp' HSPR HLOD HATOP HPB HP0 HDL HSPB HB47; lia | lia]); reflexivity)) as HL1.
      unfold GzReadPW2.rdo_contractBKDH in HL1. apply keep_intro in Ha2d.
      eapply (HL1 d st LB LBL m2 _ _ gp tp t0c t1c t2 _ s1 _ _ a2d _ a4d a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                t5 t6 F fc lo B).
      +  
        split; [rewrite unsigned_lit by lia; reflexivity|]. split; [reflexivity|]. split; reflexivity.
      +  
        apply (avail_callee_pre GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S m m2 st d LB LBL ra
                 (Z_to_bv 64 (addr! (AddrUS.f_gz_avail + 0xd8))) sp sp' tp fc lo B ia
                 (Z.of_nat (length L0)) kin HDL Hpre Hsp' ltac:(rewrite unsigned_lit by lia; reflexivity) HinL
                 ltac:(lia) ltac:(lia) U02 WM02 MI2 ST2).
      +  
        pose proof (avail_rep_munch m m1 L p g st (LB ++ LBL) (bv_unsigned sp - 32) (bv_unsigned sp) ltac:(lia)
                      ltac:(lia) HR Hheap Hrep MU1 WM1) as Hrep1.
        

        assert (BB1 : GzBytesS.buf_bytes_ok (Some (bi, ii1))).
        { pose proof Hrep as Hrq. unfold GzReadP.rep, gzrep in Hrq.
          destruct Hrq as (pa' & ma' & ia' & oa' & nx' & st' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2'
                           & zr1' & zr2' & _ & _ & _ & _ & _ & _ & HRG & _).
          pose proof (GzBytesS.gz_bytes_ok_in g (GzBytesS.gz_ranges_bytes g HRG)) as HB. rewrite Hin in HB.
          unfold GzBytesS.buf_bytes_ok in HB |- *. unfold ii1. apply avail_ii_bytes. exact HB. }
        apply (GzRepInP.gzrep_set_in_moved psegsUS gz_defrep gz_infrep FDH FIH m1 m2 L p g bi ii ii1 kin Hrep1 Hin Hkin
                 ltac:(unfold ii1; apply GzReadFacts.gz_avail_ii_length) BB1 HNDb).
        * intros b2 k2 Hb2 Hne Hk2. destruct (HIN b2 Hb2) as (k2' & Hk2' & Hin2). rewrite Hk2 in Hk2'.
          injection Hk2' as <-. pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k2 HR Hin2) as (H20 & H21 & H22).
          split; [first [clear - H20 H21 H22; lia | lia]|]. split; [first [clear - H22 HATOP HLOD HDL HSPR HSPB HB47; lia | lia]|].
          apply (GZ_RHEAP_DISJ st (LB ++ LBL) m k2 kin HR Hin2 HinL). intros Eid. apply Hne.
          exact (HIDu b2 bi k2 kin Hb2 HBi Hk2 Hkin Eid).
        * exact WM2.
        * intros a Ha Hna. apply MU2. rewrite wa_unsigned by lia. cbn [Frame.outside].
          split; [| exact I]. rewrite HL0, <- HA. exact Hna.
        * pose proof (avail_cells_cut3 m2 ia (GzReadFacts.gz_avail_ii g L0) lo' hi' ltac:(lia)
                        ltac:(rewrite GzReadFacts.gz_avail_ii_length, HL0; lia)
                        ltac:(rewrite GzReadFacts.gz_avail_ii_length; exact CIN2)) as C3.
          rewrite ES, GzReadFacts.gz_avail_ii_length, HL0 in C3. rewrite <- HA in C3.
          eexists _, _. exact C3.
      +  
        unfold gin, GzStateP.gz_in_heap. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin). exact Hheap.
      +  
        split; [split; [exact HP0 | exact (keep_elim _ HP8)] |].
        split; [exact Hsz|].
         
        exact (GzPathS.gz_path_ok_eq g gin eq_refl (GzReadM.gz_rhinv_path g Hrh)).
      +   exact I.
      +  
        split.
        { exists kin. split; [exact Hkin|]. split; [rewrite unsigned_lit by (first [clear - HA HK0 HK2 HAI Hlen Hn HATOP HLOD HSPB HB47 HDL; lia | lia]); rewrite HA; reflexivity|].
          assert (CS2 : rw_cells psegsUS m2 ia
                          ([CB (Z.to_nat (gz_avail_in g))
                              (zbytes (firstn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L0)))] ++
                           [CB (length L0 - Z.to_nat (gz_avail_in g))
                              (zbytes (skipn (Z.to_nat (gz_avail_in g)) (GzReadFacts.gz_avail_ii g L0)))])).
          { apply (rw_cells_rebytes m2 ia _ _ CIN2).
            - cbn [app cells_wf cell_wf]. unfold zbytes. rewrite !length_map, length_firstn, length_skipn,
                GzReadFacts.gz_avail_ii_length. clear - HAI Hlen HL0. lia.
            - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. unfold zbytes. rewrite <- map_app, firstn_skipn.
              reflexivity. }
          destruct (rw_cells_split2 m2 ia _ _ CS2) as [SP1 _].
          rewrite EF in SP1. rewrite <- HA in SP1. exact SP1. }
        split; [exact (keep_elim _ Hxe)|].
        split; [pose proof (keep_elim _ HSP16) as H16; unfold hv; rewrite Hsp'; first [clear - H16 HATOP HLOD HDL HPB; lia | lia]|].
        split.
        { exists (Z_to_bv 64 (bytes_le_to_Z fj2)).
          pose proof (rw_cells_split2 m2 (bv_unsigned sp + -32) [CB 12 fj1] [CB 4 fj2; C8 s0; C8 ra] FR2)
            as [_ R1].
          pose proof (rw_cells_split2 m2 _ [CB 4 fj2] [C8 s0; C8 ra] R1) as [R2 _].
          pose proof R2 as [[RW _] _]. cbn [cells_wf cell_wf] in RW.
          pose proof (avail_cb4_c4 m2 _ fj2 (proj1 RW) R2) as R3. cbn [cells_size csize] in R3.
          unfold hv. rewrite Hsp'. replace (bv_unsigned sp - 32 + 12) with (bv_unsigned sp + -32 + Z.of_nat 12) by lia.
          exact R3. }
        split.
        2: {  
             intros pm1 pm2 PR1 PU12. apply (GZ_PRELRO_ABOVE pm1 pm2 PR1). intros px Hpx. apply PU12. intros Hph.
             unfold hv in Hph. rewrite Hsp' in Hph. lia. }
        intros a Ha. unfold hv in Ha. rewrite Hsp' in Ha. split; [| split].
        * intros Hfp. destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [lia|].
          unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
          destruct (HIN b Hb) as (k' & Hk' & Hin'). unfold L in Hk'. rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin') as (_ & _ & HB0). first [clear - HB0 Hfp Ha HATOP HLOD HDL; lia | lia].
        * intros Hx. destruct Hx as [Hx|[Hx|Hx]].
          -- pose proof (keep_elim _ HSAP) as HSAPk. first [clear - HSAPk Hx Ha HSPR HLOD HATOP HSPB HB47 HDL HTP; lia | lia].
          -- destruct HERRP as (_ & HEAP1 & _). first [clear - HEAP1 Hx Ha HSPR HLOD HATOP HSPB HB47 HDL HTP; lia | lia].
          -- pose proof (GZ_SCHED_BELOW a Hx). lia.
        *  
          intros Ht. pose proof GZ_TLS_BELOW as TB. unfold GzDpostSeqP.GZ_TLS_BELOW in TB.
          first [ rewrite <- (keep_elim _ HTPE) in TB | rewrite <- HTPE in TB ]. lia.
      +  
        intros a Ha. unfold hv in Ha. rewrite Hsp' in Ha. split; [right; rewrite Hsp'; lia | lia].
      +  
        intros a Ha. apply GZ_RCLIENT_ABOVE. unfold hv in Ha. rewrite Hsp' in *. lia.
    -  
      intros r gh1 Hrun d1 st1 ms1 HQ1.
      destruct r as ((rc0 & bytes) & g1).
      cbv beta iota in HQ1. cbn [fst snd] in HQ1.
      destruct HQ1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m3 & LBL'
                       & Ems & Hcp & LK1 & HEAPK & _ & Hrep3 & (k3 & Hk3 & C31 & C32) & Chv & MK1 & CUR1 & OUT1).
      subst ms1. cbv beta in Hrun.
      change (gz_avail_in gin) with (gz_avail_in g) in *. change (gz_size gin) with (gz_size g) in *.
      destruct (GzReadFacts.gz_load_m_keeps StrError.strerror_m ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) gin
                  (gz_size g - gz_avail_in g) (ZHooksS.gs0 d) rc0 bytes g1 gh1 Hrun) as (Hrc & Kin & Kout & Ksz & Kai & Kni).
      pose proof (GzReadFacts.gz_load_m_len StrError.strerror_m ZHooksD.G0 gin (gz_size g - gz_avail_in g)
                    (ZHooksS.gs0 d) rc0 bytes g1 gh1 ltac:(clear - HAI; lia) Hrun) as Hblen.
      apply keep_intro in Hrc.
      assert (Hrunav : GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
                         (ZHooksS.gs0 d) = Prog.MRet (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1), gh1)).
      { transitivity (Prog.mbind (Prog.MRet ((rc0, bytes, g1), gh1)) kk).
        - rewrite <- Hrun. exact EM.
        - change (kk ((rc0, bytes, g1), gh1) = Prog.MRet (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1), gh1)).
          apply EK. }
      assert (HRH : GzReadM.gz_rhinv (snd (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1)))).
      { destruct (GzReadFacts.gz_avail_tail g bi ii1 (rc0, bytes, g1)) as [rcx gx] eqn:Ef.
        exact (proj2 (GzReadFacts.gz_avail_m_rhinv StrError.strerror_m ZHooksD.G0 g (ZHooksS.gs0 d) rcx gx gh1 Hrh Hsz
                        Hrunav)). }
      set (L3 := bmapS (DState.d_blocks d1) LBL') in *.
      pose proof Hcp as Hcp0. destruct Hcp0 as (Hdp3 & _).
      destruct Hdp3 as (MI3 & ST3 & _ & HR3 & _ & RP3 & _ & _ & _ & _).
       
      assert (MG3 : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 32 <= a < bv_unsigned sp - 20 \/
                                                   bv_unsigned sp - 16 <= a < bv_unsigned sp) m2 m3).
      { intros a Ha Hpa.
        apply (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned sp') _ m2 m3 a RP3 Ha).
        - apply GZ_RCLIENT_ABOVE. clear - Hpa Hsp'. lia.
        - intros [[Hfp | Hhv] | Hx].
          + destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [clear - Hfp Hpa HPB HATOP HLOD HDL; lia|].
            unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
            destruct (HIN b Hb) as (k' & Hk' & Hin'). unfold L in Hk'. rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin') as (_ & _ & HB0).
            clear - HB0 Hfp Hpa HATOP HLOD HDL. lia.
          + unfold hv in Hhv. clear - Hhv Hpa Hsp'. lia.
          + destruct Hx as [Hx|[Hx|Hx]].
            * pose proof (keep_elim _ HSAP) as HS'. clear - HS' Hx Hpa HLOD HDL. lia.
            * destruct HERRP as (_ & HEAP1 & _). clear - HEAP1 Hx Hpa HLOD HDL. lia.
            * pose proof (GZ_SCHED_BELOW a Hx) as HSB. clear - HSB Hpa HATOP HLOD HDL. lia. }
      assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -32)
                      [CB 12 fj1; C4 (Z_to_bv 64 (Z.of_nat (length bytes))); C8 s0; C8 ra]).
      { pose proof (rw_cells_split2 m2 (bv_unsigned sp + -32) [CB 12 fj1] [CB 4 fj2; C8 s0; C8 ra] FR2)
          as [Q1c Q23].
        pose proof (rw_cells_split2 m2 _ [CB 4 fj2] [C8 s0; C8 ra] Q23) as [_ Q3].
        cbn [cells_size csize Nat.add] in Q23, Q3.
        apply (rw_cells_join2 m3 _ [CB 12 fj1]).
        - apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MG3 Q1c). cbn [cells_size csize Nat.add].
          intros a Ha. left. lia.
        - cbn [cells_size csize Nat.add]. apply (rw_cells_join2 m3 _ [C4 _]).
          + replace (bv_unsigned sp + -32 + Z.of_nat 12) with hv by (unfold hv; rewrite Hsp'; lia). exact Chv.
          + cbn [cells_size csize Nat.add].
            apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MG3 Q3). cbn [cells_size csize Nat.add].
            intros a Ha. right. lia. }
      assert (SK3 : stk psegsUS m3 (bv_unsigned sp') (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize Nat.add] in SK.
        rewrite Hsp'. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
        replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia. exact SK. }
       
      set (g2 := gz_set_in (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in gin)) bytes)) g1) in *.
      

      destruct (gz_load_m_strm_how _ _ _ _ _ _ _ _ _ _ Hrun) as (ESTR1 & EHOW1).
      assert (EST2 : gz_strm g2 = gz_strm g) by (unfold g2; cbn [gz_set_in gz_strm]; rewrite ESTR1; reflexivity).
      assert (EHW2 : gz_how g2 = gz_how g) by (unfold g2; cbn [gz_set_in gz_how]; rewrite EHOW1; reflexivity).
      assert (BLKG : gz_blks gin = gz_blks g) by (unfold gin; exact (GzRepInP.gz_blks_set_in g bi ii ii1 Hin)).
      assert (KEEPC : forall a, p + 160 <= a < p + 172 -> m3 (wa a) = m (wa a)).
      { intros a Ha. rewrite (CUR1 a Ha). pose proof (keep_elim _ AP0) as AP.
        apply U02; rewrite wa_unsigned by (clear - Ha HP0 HPB HATOP HLOD HDL HSPR; lia).
        - clear - Ha HP0 HPB HATOP HLOD HDL; lia.
        - clear - Ha AP HL0 Hlen; lia. }
      assert (KEEPO : forall bq oq ko, gz_out g = Some (bq, oq) -> L bq = Some ko ->
                forall a, blk_addr ko <= a < blk_addr ko + blk_size ko ->
                (0 <= a < 2 ^ 64) /\ (a < p \/ p + 248 <= a) /\ m3 (wa a) = m (wa a)).
      { intros bq oq ko Ho1 Hko a Ha.
        assert (SELFIN : In (gz_self g) (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity).
        assert (BOIN : In bq (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_out g bq oq Ho1)).
        assert (BONS : bq <> gz_self g).
        { intros Eso. pose proof HNDb as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
          apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite <- Eso. apply list_elem_of_In.
          exact (in_owned_out g bq oq Ho1). }
        assert (BONI : bq <> bi) by (intros Ebo; exact (in_out_neA g bi ii bq oq HNDb Hin Ho1 (eq_sym Ebo))).
        destruct (HIN bq BOIN) as (ko' & Hko' & KOIN). rewrite Hko in Hko'. injection Hko' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m ko HR KOIN) as (KO0 & KO1 & KO2).
        pose proof Hself as (kS & HkS & HaS & HszS).
        destruct (HIN (gz_self g) SELFIN) as (kS' & HkS' & KSIN). rewrite HkS in HkS'. injection HkS' as <-.
        assert (DS : blk_addr ko + blk_size ko <= blk_addr kS \/ blk_addr kS + blk_size kS <= blk_addr ko).
        { apply (GZ_RHEAP_DISJ st (LB ++ LBL) m ko kS HR KOIN KSIN). intros Eid.
          exact (BONS (HIDu bq (gz_self g) ko kS BOIN SELFIN Hko HkS Eid)). }
        assert (DI : blk_addr ko + blk_size ko <= blk_addr kin \/ blk_addr kin + blk_size kin <= blk_addr ko).
        { apply (GZ_RHEAP_DISJ st (LB ++ LBL) m ko kin HR KOIN HinL). intros Eid.
          exact (BONI (HIDu bq bi ko kin BOIN HBi Hko Hkin Eid)). }
        assert (A64 : 0 <= a < 2 ^ 64) by (clear - Ha KO0 KO2 HATOP HLOD HDL HSPR; lia).
        split; [exact A64|]. split; [clear - Ha DS HaS HszS; lia|].
        rewrite (OUT1 bq oq ko Ho1 Hko a Ha). apply U02; rewrite wa_unsigned by exact A64.
        - clear - Ha KO0 KO2 HATOP HLOD HDL; lia.
        - clear - Ha DI HA Hn HL0 Hlen; lia. }
      pose proof Hrep3 as Hrep3c. unfold GzReadP.rep, gzrep in Hrep3c.
      destruct Hrep3c as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13 & pad23
                          & zr13 & zr23 & Hself3 & HC3 & _ & _ & _ & _ & _ & Hrest3 & _ & _ & _).
      assert (HSZ2 : gz_size g2 = gz_size g) by (unfold g2; cbn [gz_set_in gz_size]; rewrite Ksz; reflexivity).
      assert (HAI2 : gz_avail_in g2 = gz_avail_in g) by (unfold g2; cbn [gz_set_in gz_avail_in]; rewrite Kai; reflexivity).
      assert (HIA3 : ia3 = blk_addr k3).
      { destruct Hrest3 as (_ & _ & _ & Hbuf3 & _).
        assert (BU3 : gz_bufs g2 = true) by (unfold gz_bufs; rewrite HSZ2; apply negb_true_iff, Z.eqb_neq; lia).
        destruct (Hbuf3 BU3) as [Hi3 _]. unfold buf_ok in Hi3. unfold g2 in Hi3. cbn [gz_set_in gz_in] in Hi3.
        destruct Hi3 as ((k' & Hk' & HA' & _) & _). rewrite Hk3 in Hk'. injection Hk' as <-. lia. }
      assert (HBS : bi <> gz_self g).
      { intros E. pose proof HNDb as ND. change (gz_blks g) with (gz_self g :: gz_owned g) in ND.
        apply list_relations.list.NoDup_cons_1_1 in ND. apply ND. apply list_elem_of_In. rewrite <- E. exact HOwn. }
       
      assert (BEF : forall x : word, ~ (bv_unsigned sp' <= bv_unsigned x < bv_unsigned sp) ->
                    ~ (GzStateP.gzfp L p g (bv_unsigned x) \/ GzReadP.no_buf (bv_unsigned x)) -> m2 x = m x).
      { intros x Hx HX. apply U02; [first [clear - Hx Hsp'; lia | lia]|]. intros Hwin. apply HX. left. right.
        exists bi, kin. split; [exact HBi|]. split; [exact HBS|]. split; [exact Hkin|]. rewrite HA.
        clear - Hwin HA Hn HL0. lia. }
      assert (WIN : forall a, (GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4)) ->
                    (GzStateP.gzfp L p g a \/ GzReadP.no_buf a) \/ (bv_unsigned sp' <= a < bv_unsigned sp)).
      { intros a [Hfp | Hhv].
        - left. left. destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [left; exact Hfp|].
          right. exists b, k0. unfold gin in Hb. rewrite (GzRepInP.gz_blks_set_in g bi ii ii1 Hin) in Hb.
          split; [exact Hb|]. split; [exact Hbs|]. split; [exact Hk | exact Hfp].
        - right. unfold hv in Hhv. first [clear - Hhv Hsp'; lia | lia]. }
      rewrite ret_pc_even by lia.
      assert (ST3' : stk psegsUS m3 lo (bv_unsigned sp + -32))
        by (replace (bv_unsigned sp + -32) with (bv_unsigned sp') by (clear - Hsp'; lia); exact ST3).
      assert (T1 : lo <= bv_unsigned sp - 32) by (clear - HLOD HDL; lia).
      assert (T2 : p + 248 <= lo) by (clear - HPB HATOP; lia).
      assert (T3 : 0 <= gz_avail_in g2) by (rewrite HAI2; clear - HAI; lia).
      assert (T4 : gz_avail_in g2 + Z.of_nat (length bytes) < 2 ^ 31) by (rewrite HAI2; clear - HAI Hblen HSZM; lia).
      eapply (gz_avail_tail _ m3 F' fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3' t4' t5' t6' p rc0 (Z.of_nat (length bytes)) lo g2 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3
                rs3 fn3 ni3 no3 ao3 pad13 pad23 zr13 zr23 fj1 ST3' T1 MI3 HP0 T2 FR3 HC3 (keep_elim _ Hrc)
                (Nat2Z.is_nonneg _) T3 T4).
      +  
        intros Hm1 y11'. apply evt_done. subst rc0. subst QP. cbv beta iota.
        exists t0', t1', t2', y11', b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m3, LBL'.
        split; [reflexivity|]. split.
        * exact (gz_call_post_seq_wf (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp sp' tp fc fc' lo B
                   m2 m3 m3 (fun a => GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4))
                   (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) st1 d1 LBL' Hpre ltac:(first [clear - Hsp' T1 HLOD HDL; lia | lia]) BEF WM02 Hcp
                   (fun x _ _ => eq_refl) (Frame.wmono_refl psegsUS m3) MI3 SK3 WIN).
        * split; [exact LK1|]. split; [exact HEAPK|]. split; [exact I|].
          split; [| split; [| split]].
          -- unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost.
             split; [split; [exact Hrep3 | exact HRH]|].
             change (GzReadRun.gz_wq g2 /\ GzReadRun.gz_ui g2 /\ (gz_how g2 = COPY -> gz_avail_in g2 = 0)).
             split; [unfold GzReadRun.gz_wq; rewrite EST2; exact Hwq|].
             split; [unfold GzReadRun.gz_ui; rewrite EST2; exact Hui|].
             intros Hc. exfalso. apply Hhw. rewrite <- EHW2. exact Hc.
          -- intros b0 B0g B0e. apply MK1; [rewrite BLKG; exact B0g | exact B0e].
          -- intros a Ha. exact (KEEPC a Ha).
          -- intros bq oq ko Ho1 Hko a Ha. exact (proj2 (proj2 (KEEPO bq oq ko Ho1 Hko a Ha))).
      +  
        intros H0 m4 y11' y12' y13' MU4 WM4 MI4 CN4. apply evt_done. subst rc0. subst QP. cbv beta iota.
        exists t0', t1', t2', y11', y12', y13', b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m4, LBL'.
        split; [reflexivity|].
        destruct Hself3 as (ks & Hks & Hks1 & Hks2).
        pose proof (BMAP_IN _ _ _ _ Hks) as HksL.
        split.
        * apply (gz_call_post_seq_wf (32 + GZLOAD_DEPTH_SU) GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp sp' tp fc fc' lo B
                   m2 m3 m4 (fun a => GzStateP.gzfp L p gin a \/ (hv <= a < hv + 4))
                   (fun a => GzStateP.gzfp L p g a \/ GzReadP.no_buf a) st1 d1 LBL' Hpre ltac:(first [clear - Hsp' T1 HLOD HDL; lia | lia]) BEF WM02 Hcp);
            [| exact WM4 | exact MI4 | | exact WIN].
          -- intros x Hx HX. apply MU4. cbn [Frame.outside]. split; [| exact I]. intros Hw. apply HX. split.
             ++ left. left. lia.
             ++ exists ks. split; [apply in_or_app; right; exact HksL | clear - Hks1 Hks2 Hw; lia].
          -- assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -32)
                             [CB 12 fj1; C4 (Z_to_bv 64 (Z.of_nat (length bytes))); C8 s0; C8 ra]).
             { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4) FR3).
               cbn [cells_size csize Nat.add]. intros a Ha. cbn [Frame.outside].
               split; [first [clear - Ha T1 T2 Hsp'; lia | lia] | exact I]. }
             pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize Nat.add] in SK.
             rewrite Hsp'. replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia.
             replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in SK by lia. exact SK.
        * split; [exact LK1|]. split; [exact HEAPK|]. split; [exact I|].
          split; [| split; [| split]].
          2: { intros b0 B0g B0e. apply MK1; [rewrite BLKG; exact B0g | exact B0e]. }
          2: { intros a Ha. transitivity (m3 (wa a)); [| exact (KEEPC a Ha)].
               apply MU4. rewrite wa_unsigned by (clear - Ha HP0 HPB HATOP HLOD HDL HSPR; lia).
               cbn [Frame.outside]. split; [clear - Ha; lia | exact I]. }
          2: { intros bq oq ko Ho1 Hko a Ha. destruct (KEEPO bq oq ko Ho1 Hko a Ha) as (A64 & NS & E3).
               transitivity (m3 (wa a)); [| exact E3].
               apply MU4. rewrite wa_unsigned by exact A64. cbn [Frame.outside]. split; [clear - NS; lia | exact I]. }
          unfold GzReadPW2.rd_hpostW2.
          split; [| split; [| split]].
          2: { change (GzReadRun.gz_wq g2). unfold GzReadRun.gz_wq. rewrite EST2. exact Hwq. }
          2: { change (GzReadRun.gz_ui g2). unfold GzReadRun.gz_ui. rewrite EST2. exact Hui. }
          2: { change (gz_how g2 = COPY -> gz_avail_in (gz_set_next_in (GpBuf 0)
                         (gz_set_avail_in (gz_avail_in g + Z.of_nat (length bytes)) g2)) = 0).
               intros Hc. exfalso. apply Hhw. rewrite <- EHW2. exact Hc. }
          unfold GzReadP.rd_hpost. split; [| exact HRH].
          change (GzReadP.rep psegsUS gz_defrep gz_infrep m4 L3 p
                    (gz_set_next_in (GpBuf 0) (gz_set_avail_in (gz_avail_in g + Z.of_nat (length bytes)) g2))).
          assert (HWL : length (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) = length ii).
          { rewrite GzReadFacts.write_at_length. unfold ii1. apply GzReadFacts.gz_avail_ii_length. }
          assert (HA0n : 0 <= gz_avail_in g + Z.of_nat (length bytes)
                         <= Z.of_nat (length (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)))
            by (rewrite HWL; clear - HAI Hblen Hlen; lia).
          assert (HA32 : gz_avail_in g + Z.of_nat (length bytes) < 2 ^ 32) by (clear - HAI Hblen HSZM; lia).
          apply (GzRepInP.gzrep_in_refill_w psegsUS gz_defrep gz_infrep FDH FIH m3 m4 L3 p g2 bi
                   (GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes) k3 (gz_avail_in g + Z.of_nat (length bytes))
                   Hrep3 eq_refl Hk3 HA0n HA32); [| | exact WM4 | exact MU4 |].
          --  
             pose proof (rw_cells_join2 m3 (blk_addr k3) _ _ C31
                           ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; exact C32)) as CJ.
             apply (rw_cells_rebytes m3 _ _ _ CJ).
             ++ cbn [cells_wf cell_wf]. split; [| exact I]. unfold zbytes. rewrite length_map, length_firstn, HWL.
                clear - HAI Hblen Hlen. lia.
             ++ cbn [cells_bytes cbytes app]. rewrite !app_nil_r. unfold zbytes. rewrite <- map_app. f_equal.
                pose proof (GzReadFacts.write_at_slice0 ii1 (Z.to_nat (gz_avail_in g)) bytes
                              ltac:(unfold ii1; rewrite GzReadFacts.gz_avail_ii_length; clear - HAI Hblen Hlen; lia))
               as WS.
                unfold gz_slice in WS. rewrite Z.sub_0_r in WS. replace (Z.to_nat 0) with 0%nat in WS by reflexivity.
                cbn [skipn] in WS. rewrite Nat2Z.id in WS.
                replace (Z.to_nat (gz_avail_in g + Z.of_nat (length bytes)))
                  with (Z.to_nat (gz_avail_in g) + length bytes)%nat by (clear - HAI; lia). exact WS.
          --  
             intros bb2 k2 Hb2 Hk2. pose proof (BMAP_IN _ _ _ _ Hk2) as HinL2.
             pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL') m3 k2 HR3 (in_or_app _ _ _ (or_intror HinL2))) as (A0 & A1 & A2).
             first [clear - A0 A1 A2 T1 T2 HATOP HLOD HDL HSPR HP0 HPB Hsp'; lia | lia].
          -- rewrite <- HIA3. rewrite <- HAI2. exact CN4.
  Qed.
End GzAvailPfU.
