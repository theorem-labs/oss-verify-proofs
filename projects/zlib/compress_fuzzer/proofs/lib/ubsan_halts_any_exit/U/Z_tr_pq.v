                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_pq: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_PQDOWNHEAP : Z := 0x1df0c.
Definition PQ_TRAP : Z := 0x1e170.
Definition PQ_HEAD : Z := 0x1dfd0.
Definition PQ_CMP : Z := 0x1e09c.
Definition PQ_CONT : Z := 0x1e110.
Definition PQ_FIN : Z := 0x1e144.
Definition Z_PQ_STACK : Z := 64.
Local Notation ONES := 18446744073709551615.

Ltac h32_store ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u32arr_store_ok usegs _ A (av32 a n) idx (wa (A + 4 * idx)) ARR ltac:(rewrite av32_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le4 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av32_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 4 * idx) with E in ARR' by lia;
      let LN := fresh "L32" in pose proof (av32_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNH" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Notation Wpq lo sp L := [(lo%Z, bv_unsigned sp); (dl_As L + 3008, dl_As L + 5300)] (only parsing).

Ltac decide_bools :=
  repeat match goal with
  | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] => first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end; cbn [andb orb negb].





Definition upqR (L : dlay) (T v k j : Z) (x8 x9 x18 x19 x20 x21 x22 ra sp gp tp s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz (T + v * 4)) (wz (ONES - (dl_As L + 5308))) (wz (dl_As L + 5308 + v)) x8 x9
      (wz (dl_As L + 5308)) (wz T) (wz (dl_As L + 3008)) (wz (ONES - (dl_As L + 3008))) (wz v) (wz k) (wz (dl_As L + 5300)) (wz 1)
      x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 (wz 1) (wz 1) (wz 572) (wz j).





Definition fuel_ok (f : nat) (j HL : Z) : Prop := HL < j * 2 ^ Z.of_nat f.





Notation Wh L := [(dl_As L + 3008, dl_As L + 5300)] (only parsing).

Definition upq_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM v : Z) (FC DL DP BC : arr) (OL SL MC : Z) (R : deflate_state * Z)
    (ra sp gp tp s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x9 x18 x19 x20 x21 x22 jv HP' k' m',
    ms' = MS (upqR L T v k' jv (wz (k' * 4)) x9 x18 x19 x20 x21 x22 ra sp gp tp s7 s8 s9 s10 s11) F (wz PQ_FIN) fc None m' (seg_rom usegs)
    /\ munch (Wh L) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ u32arr usegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr usegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells usegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = (bt_upd s t FC DL HP' HL HM DP BC OL SL MC, k')
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N) /\ 1 <= k' <= HL.



Definition pqdownheap_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM k lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HP' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch (Wpq lo sp L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ u32arr usegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr usegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells usegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k = bt_upd s t FC DL HP' HL HM DP BC OL SL MC
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N).



Lemma shr_shl32 : forall a, 0 <= a -> Z.shiftr (a * 4294967296) 32 = a.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296. apply Z.div_mul; lia. Qed.

Lemma hp_read : forall m A HP i, u32arr usegs m A (av32 HP 573) -> 0 <= i < 573 ->
  ov_read_bytes usegs m (wa (A + 4 * i)) 4 = Some (le4 (wz (arr_get HP i))).
Proof. intros. eapply u32arr_read; [exact H | apply av32_nth; lia | lia | reflexivity]. Qed.

Lemma dp_read : forall m A DP i, u8arr usegs m A (av8 DP 573) -> 0 <= i < 573 ->
  ov_read_bytes usegs m (wa (A + i)) 1 = Some [Z_to_bv 8 (arr_get DP i)].
Proof. intros. eapply u8arr_read; [exact H | apply av8_nth; lia | lia | reflexivity]. Qed.

Lemma smaller_bt : forall s t FC DL HP HL HM DP BC OL SL MC a b,
  smaller (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t a b
  = (arr_get FC a <? arr_get FC b) || ((arr_get FC a =? arr_get FC b) && (arr_get DP a <=? arr_get DP b)).
Proof. intros. unfold smaller. rewrite !bt_Freq, !bt_depth_get. reflexivity. Qed.

Lemma loop_exit_bt : forall f s t FC DL HP HL HM DP BC OL SL MC v k j, HL < j ->
  pqdownheap_loop f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t v k j = (bt_upd s t FC DL HP HL HM DP BC OL SL MC, k).
Proof.
  intros. destruct f as [|f]; [reflexivity|].
  rewrite pqdownheap_loop_S. rewrite bt_heap_len. destruct (j <=? HL) eqn:E; [apply Z.leb_le in E; lia | reflexivity].
Qed.

Lemma lbu_u : forall x, 0 <= x < 256 -> bv_unsigned (wz (bv_unsigned (Z_to_bv 8 x))) = x.
Proof.
  intros x H. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2^8) with 256. change (2^64) with 18446744073709551616.
  rewrite (Z.mod_small x 256) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.


Lemma land1_even : forall x, x mod 2 = 0 -> Z.land x 1 = 0.
Proof. intros x H. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. exact H. Qed.

Lemma upq_loop : forall (f : nat) (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM v k j : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (ra sp gp tp s7 s8 s9 s10 s11 x8 x9 x18 x19 x20 x21 x22 : word) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  R = upqR L T v k j x8 x9 x18 x19 x20 x21 x22 ra sp gp tp s7 s8 s9 s10 s11 ->
  x9 = wz HL ->
  u32arr usegs m (dl_As L + 3008) (av32 HP 573) -> u8arr usegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells usegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (Wh L) m T FC DL N -> mem_inv usegs m -> dlay_ok L ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= k -> j = 2 * k -> j <= HL -> HL < 573 -> 0 <= v < N -> fuel_ok f j HL ->
  evt usegs (upq_loop_post L s t T N HL HM v FC DL DP BC OL SL MC (pqdownheap_loop f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t v k j)
               ra sp gp tp s7 s8 s9 s10 s11 F fc m)
      (MS R F (wz PQ_HEAD) fc None m (seg_rom usegs)).

Proof.
  intros f. induction f as [|f IH]; intros L s t T N HL HM v k j FC DL HP DP BC OL SL MC ra sp gp tp s7 s8 s9 s10 s11 x8 x9 x18 x19 x20 x21 x22 R F fc m0 m ER E9 HU HD HRW HCT MI DLOK T4 TLO THI N573 HPL HPR FCR DPR K1 JE JH HL573 VR FUEL.
  { unfold fuel_ok in FUEL. cbn in FUEL. lia. }
  assert (LEN32 : Z.of_nat (length (av32 HP 573)) = 573) by (apply av32_zlength; lia).
  assert (LEN8 : Z.of_nat (length (av8 DP 573)) = 573) by (apply av8_zlength; lia).
  pose proof (lo_s _ DLOK) as BO. unfold blk_ok in BO.
  subst j R. unfold PQ_HEAD, upqR.
  Ltac upq_fin := apply evt_done; unfold upq_loop_post; do 10 eexists; split; [reflexivity|];
    repeat (first [ eassumption | apply munch_refl | apply wmono_refl | reflexivity | lia | split ]).
  Ltac eqdbg := match goal with |- ?G => fail 0 "EQ:" G end.
  Ltac h32s ARR a n A idx v :=
    let SOK := fresh "SOK" in
    pose proof (u32arr_store_ok usegs _ A (av32 a n) idx (wa (A + 4 * idx)) ARR ltac:(rewrite av32_length; lia) eq_refl) as SOK;
    zstep;
    lazymatch goal with
    | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le4 ?w)) _) =>
        let E := addr_expr a0 in
        let ARR' := fresh "ARRn" in
        assert (EQW : le4 w = le4 (wz v)) by (first [reflexivity | (f_equal; apply f_equal; lia)]);
        pose proof (av32_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) EQW) as ARR';
        replace (A + 4 * idx) with E in ARR' by lia;
        let LN := fresh "L32" in pose proof (av32_zlength (arr_set a idx v) n ltac:(lia)) as LN;
        let LA := fresh "LNH" in pose proof (arr_len_set a idx v) as LA;
        clear ARR; store_done; rename ARR' into ARR
    end.
  Ltac eqdbg2 := match goal with |- ?G => fail 0 "EQ2:" G end.
  Ltac showpc := lazymatch goal with |- evt _ _ (MS _ _ ?p _ _ _ _) => fail 0 "PC:" p end.
  Ltac ustepk T := try (rewrite (Z.mod_small _ 4294967296) by lia); try (rewrite Z.shiftl_mul_pow2 by lia); try (rewrite shr_shl32 by lia); ustep T; try (rewrite !(zx16_small _) by lia).
  Ltac uwalkk X T := let x := eval cbv in X in
    repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail | _ => ustepk T end).
  assert (TAIL : forall c, 1 <= c <= HL -> (c = 2 * k \/ c = 2 * k + 1) -> forall y9 y18 y19 y20 y21 y22,
    evt usegs (upq_loop_post L s t T N HL HM v FC DL DP BC OL SL MC
        (if smaller (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t v (heap_get (bt_upd s t FC DL HP HL HM DP BC OL SL MC) c) then (bt_upd s t FC DL HP HL HM DP BC OL SL MC, k)
         else pqdownheap_loop f (heap_set (bt_upd s t FC DL HP HL HM DP BC OL SL MC) k (heap_get (bt_upd s t FC DL HP HL HM DP BC OL SL MC) c)) t v c (Z.shiftl c 1))
        ra sp gp tp s7 s8 s9 s10 s11 F fc m)
      (MS (upqR L T v k (2 * k) (wz c) y9 y18 y19 y20 y21 y22 ra sp gp tp s7 s8 s9 s10 s11) F (wz PQ_CMP) fc None m (seg_rom usegs))).
  { intros c CR CE y9 y18 y19 y20 y21 y22.
    pose proof (munch_refl (Wh L) m) as MU. pose proof (wmono_refl usegs m) as WM.
    unfold PQ_CMP, upqR.
    pose proof (HPR c CR) as HC.
    pose proof (hp_read _ _ _ c HU ltac:(lia)) as RDc.
    pose proof (HCT m MU WM MI v ltac:(lia)) as [RFv _].
    pose proof (HCT m MU WM MI (arr_get HP c) ltac:(lia)) as [RFc _].
    pose proof (dp_read _ _ _ v HD ltac:(lia)) as RDv.
    pose proof (dp_read _ _ _ (arr_get HP c) HD ltac:(lia)) as RDhc.
    pose proof (FCR v ltac:(lia)) as FV. pose proof (FCR (arr_get HP c) ltac:(lia)) as FH.
    pose proof (DPR v ltac:(lia)) as DV. pose proof (DPR (arr_get HP c) ltac:(lia)) as DH.
    rewrite smaller_bt, bt_heap_get.
    uwalkk 0x1e0e8 0x1e170.
    zs2. try (rewrite !(zx16_small _) in * by lia). br_cases K.
    - uwalkk 0x1e144 0x1e170.
      rewrite (proj2 (Z.ltb_lt _ _) K) by lia. cbn [orb andb].
      upq_fin.
    - zs2. br_cases K2.
      + uwalkk 0x1e11c 0x1e170.
      h32s HU HP 573 (dl_As L + 3008) k (arr_get HP c).
      uwalkk 0x1e130 0x1e170.
      zs2. br_cases K4.
      * (* back to head *)
        unfold PQ_HEAD.
        assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP k (arr_get HP c)) i < N).
        { intros i Hi. destruct (Z.eq_dec i k) as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPR; lia]. }
        pose proof (ct_readable_rebase (Wh L) (Wh L) m _ _ _ _ _ HCT MU WM (fun x H => H)) as HCT1.
        decide_bools.
        rewrite bt_heap_set.
        replace (Z.shiftl c 1) with (2 * c) by (try rewrite Z.shiftl_mul_pow2; lia).
        try replace (Z_to_bv 64 (c * 2 ^ 1)) with (Z_to_bv 64 (2 * c)) by (f_equal; lia).
        try replace (Z_to_bv 64 (c * 2)) with (Z_to_bv 64 (2 * c)) by (f_equal; lia).
        assert (FUEL2 : fuel_ok f (2 * c) HL).
        { unfold fuel_ok in *. rewrite Nat2Z.inj_succ, Z.pow_succ_r in FUEL by lia.
          assert (0 < 2 ^ Z.of_nat f) by (apply Z.pow_pos_nonneg; lia). nia. }
        clear E9. eapply evt_mono.
        { eapply (IH L s t T N HL HM v c (2 * c) FC DL (arr_set HP k (arr_get HP c)) DP BC OL SL MC); try eassumption; try lia.
          all: first [reflexivity | (unfold upqR; reflexivity) | (match goal with |- ?G => fail 0 "G:" G end)]. }
        intros ms' PP.
        destruct PP as (a1&a2&a3&a4&a5&a6&a7&a8&a9&a10&Heq&MUp&WMp&MIp&HUp&HDp&HRWp&HRp&ALp&HPRp&KK1&KK2).
        unfold upq_loop_post. exists a1, a2, a3, a4, a5, a6, a7, a8, a9, a10.
        repeat (first [ eassumption | (eapply munch_trans; eassumption) | (eapply wmono_trans; eassumption) | lia | split ]).
        1: (replace (c * 2) with (2 * c) by lia; exact HRp).
        all: match goal with |- ?G => fail 0 "G:" G end.
      * uwalkk 0x1e144 0x1e170.
        decide_bools.
        rewrite bt_heap_set. rewrite loop_exit_bt by (try rewrite Z.shiftl_mul_pow2; lia).
        assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP k (arr_get HP c)) i < N).
        { intros i Hi. destruct (Z.eq_dec i k) as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPR; lia]. }
        upq_fin.
      + uwalkk 0x1e10c 0x1e170.
        zs2. try (rewrite !(zx16_small _) in * by lia).
        br_cases K3.
        all: (rewrite !lbu_u in K3 by lia).
        * uwalkk 0x1e144 0x1e170.
          br_true.
          decide_bools.
          upq_fin.
        * {
          uwalkk 0x1e11c 0x1e170.
          h32s HU HP 573 (dl_As L + 3008) k (arr_get HP c).
          uwalkk 0x1e130 0x1e170.
          zs2. br_cases K4.
          * (* back to head *)
            unfold PQ_HEAD.
            assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP k (arr_get HP c)) i < N).
            { intros i Hi. destruct (Z.eq_dec i k) as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPR; lia]. }
            pose proof (ct_readable_rebase (Wh L) (Wh L) m _ _ _ _ _ HCT MU WM (fun x H => H)) as HCT1.
            decide_bools.
            rewrite bt_heap_set.
            replace (Z.shiftl c 1) with (2 * c) by (try rewrite Z.shiftl_mul_pow2; lia).
            try replace (Z_to_bv 64 (c * 2 ^ 1)) with (Z_to_bv 64 (2 * c)) by (f_equal; lia).
            try replace (Z_to_bv 64 (c * 2)) with (Z_to_bv 64 (2 * c)) by (f_equal; lia).
            assert (FUEL2 : fuel_ok f (2 * c) HL).
            { unfold fuel_ok in *. rewrite Nat2Z.inj_succ, Z.pow_succ_r in FUEL by lia.
              assert (0 < 2 ^ Z.of_nat f) by (apply Z.pow_pos_nonneg; lia). nia. }
            clear E9. eapply evt_mono.
            { eapply (IH L s t T N HL HM v c (2 * c) FC DL (arr_set HP k (arr_get HP c)) DP BC OL SL MC); try eassumption; try lia.
              all: first [reflexivity | (unfold upqR; reflexivity) | (match goal with |- ?G => fail 0 "G:" G end)]. }
            intros ms' PP.
            destruct PP as (a1&a2&a3&a4&a5&a6&a7&a8&a9&a10&Heq&MUp&WMp&MIp&HUp&HDp&HRWp&HRp&ALp&HPRp&KK1&KK2).
            unfold upq_loop_post. exists a1, a2, a3, a4, a5, a6, a7, a8, a9, a10.
            repeat (first [ eassumption | (eapply munch_trans; eassumption) | (eapply wmono_trans; eassumption) | lia | split ]).
            1: (replace (c * 2) with (2 * c) by lia; exact HRp).
            all: match goal with |- ?G => fail 0 "G:" G end.
          * uwalkk 0x1e144 0x1e170.
            decide_bools.
            rewrite bt_heap_set. rewrite loop_exit_bt by (try rewrite Z.shiftl_mul_pow2; lia).
            assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP k (arr_get HP c)) i < N).
            { intros i Hi. destruct (Z.eq_dec i k) as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPR; lia]. }
            upq_fin. 
          }
        }
  rewrite pqdownheap_loop_S, bt_heap_len.
  rewrite (proj2 (Z.leb_le _ _) JH). cbv zeta.
  rewrite ?smaller_bt, ?bt_heap_get.
  uwalkk 0x1dfd4 0x1e170.
  zs2. br_cases K. all: (rewrite E9, signed_wz in K by lia).
  - (* no sibling *)
    assert (E1 : (2 * k <? HL) = false) by (apply Z.ltb_ge; lia).
    rewrite E1. cbn [andb].
    uwalkk 0x1e09c 0x1e170.
    try replace (Z_to_bv 64 (k * 2)) with (Z_to_bv 64 (2 * k)) by (f_equal; lia).
    pose proof (TAIL (2 * k) ltac:(lia) (or_introl eq_refl) x9 x18 x19 x20 x21 x22) as TT. rewrite ?smaller_bt, ?bt_heap_get in TT. unfold PQ_CMP in TT. rewrite Z.shiftl_mul_pow2 in TT by lia. replace (2 * k * 2 ^ 1) with (2 * k * 2) in TT by lia. unfold upqR in TT. exact TT.
  - (* sibling *)
    assert (E1 : (2 * k <? HL) = true) by (apply Z.ltb_lt; lia).
    rewrite E1. cbn [andb].
    pose proof (HPR (2 * k) ltac:(lia)) as H0. pose proof (HPR (2 * k + 1) ltac:(lia)) as H1.
    pose proof (hp_read _ _ _ (2 * k) HU ltac:(lia)) as RD0.
    pose proof (hp_read _ _ _ (2 * k + 1) HU ltac:(lia)) as RD1.
    pose proof (munch_refl (Wh L) m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (HCT m MU WM MI (arr_get HP (2 * k)) ltac:(lia)) as [RF0 _].
    pose proof (HCT m MU WM MI (arr_get HP (2 * k + 1)) ltac:(lia)) as [RF1 _].
    pose proof (dp_read _ _ _ (arr_get HP (2 * k)) HD ltac:(lia)) as RP0.
    pose proof (dp_read _ _ _ (arr_get HP (2 * k + 1)) HD ltac:(lia)) as RP1.
    pose proof (FCR (arr_get HP (2 * k)) ltac:(lia)) as F0. pose proof (FCR (arr_get HP (2 * k + 1)) ltac:(lia)) as F1.
    pose proof (DPR (arr_get HP (2 * k)) ltac:(lia)) as D0. pose proof (DPR (arr_get HP (2 * k + 1)) ltac:(lia)) as D1.
    uwalkk 0x1e05c 0x1e170.
    zs2. try (rewrite !(zx16_small _) in * by lia). br_cases S1.
    + zs2. br_cases S2.
      * uwalkk 0x1e09c 0x1e170.
        decide_bools.
        pose proof (TAIL (2 * k) ltac:(lia) (or_introl eq_refl)) as TT. rewrite ?Z.shiftl_mul_pow2 in TT by lia. change (2 ^ 1) with 2 in TT. rewrite ?smaller_bt, ?bt_heap_get in TT. unfold upqR, PQ_CMP in TT. exact (TT _ _ _ _ _ _).
      * uwalkk 0x1e090 0x1e170.
        zs2. try (rewrite !(zx16_small _) in * by lia).
        br_cases S3.
        all: (rewrite !lbu_u in S3 by lia).
        -- uwalkk 0x1e09c 0x1e170.
           decide_bools.
           pose proof (TAIL (2 * k + 1) ltac:(lia) (or_intror eq_refl)) as TT. rewrite ?Z.shiftl_mul_pow2 in TT by lia. change (2 ^ 1) with 2 in TT. rewrite ?smaller_bt, ?bt_heap_get in TT. unfold upqR, PQ_CMP in TT. exact (TT _ _ _ _ _ _).
        -- uwalkk 0x1e09c 0x1e170.
           decide_bools.
           pose proof (TAIL (2 * k) ltac:(lia) (or_introl eq_refl)) as TT. rewrite ?Z.shiftl_mul_pow2 in TT by lia. change (2 ^ 1) with 2 in TT. rewrite ?smaller_bt, ?bt_heap_get in TT. unfold upqR, PQ_CMP in TT. exact (TT _ _ _ _ _ _).
    + uwalkk 0x1e09c 0x1e170.
      decide_bools.
      pose proof (TAIL (2 * k + 1) ltac:(lia) (or_intror eq_refl)) as TT. rewrite ?Z.shiftl_mul_pow2 in TT by lia. change (2 ^ 1) with 2 in TT. rewrite ?smaller_bt, ?bt_heap_get in TT. unfold upqR, PQ_CMP in TT. exact (TT _ _ _ _ _ _).

Qed.

Lemma pqdownheap_spec : forall (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM k lo : Z) (FC DL HP DP BC : arr) (OL SL MC : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u32arr usegs m (dl_As L + 3008) (av32 HP 573) -> u8arr usegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells usegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (Wpq lo sp L) m T FC DL N -> mem_inv usegs m -> dlay_ok L ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_PQ_STACK -> dlay_below L lo (bv_unsigned sp) ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= k <= HL -> HL < 573 ->
  a0 = wz (dl_As L) -> a1 = wz T -> a2 = wz k ->
  evt usegs (pqdownheap_post L s t T N HL HM k lo FC DL HP DP BC OL SL MC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_PQDOWNHEAP) fc None m (seg_rom usegs)).
Proof.
  intros L s t T N HL HM k lo FC DL HP DP BC OL SL MC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m HU HD HRW HCT MI DLOK ST LO DB T4 TLO THI N573 HPL HPR FCR DPR KR HL573 EA0 EA1 EA2.
  subst a0 a1 a2.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold Z_PQ_STACK, Z_PQDOWNHEAP in *.
  pose proof (lo_s _ DLOK) as BO. unfold blk_ok in BO.
  pose proof (munch_refl (Wpq lo sp L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold dlay_below in DB; destruct DB as (DB1&DB2&DB3&DB4&DB5&DB6&DB7).
  assert (LEN32 : Z.of_nat (length (av32 HP 573)) = 573) by (apply av32_zlength; lia).
  assert (LEN8 : Z.of_nat (length (av8 DP 573)) = 573) by (apply av8_zlength; lia).
  carve_frame 64%nat ST.
  do 9 zstep.
  pose proof (rw_cells_read_at usegs _ _ _ 0%nat (C4 (wz HL)) 4 (wz (dl_As L + 5300)) HRW ltac:(cells_cbv; reflexivity) eq_refl ltac:(replace (dl_As L + 5300 + Z.of_nat 0) with (dl_As L + 5300) by lia; reflexivity)) as RDHL.
  pose proof (hp_read _ _ _ k HU ltac:(lia)) as RDHK.
  uwalkk 0x1df74 0x1e170.
  pose proof (HPR k KR) as HV.
  zs2. br_cases K0.
  all: rewrite Z.shiftl_mul_pow2 in K0 by lia; change (2^1) with 2 in K0; rewrite bv_swrap32_id in K0 by lia; rewrite signed_wz in K0 by lia.
  - uwalkk 0x1dfd0 0x1e170.
    rewrite (slti0_false (arr_get HP k)) by lia.
    decide_bools. cbn [Z.b2z].
    repeat match goal with |- context [Z.lxor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lxor a b) in change (Z.lxor a b) with v end.
    repeat match goal with |- context [Z.land ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v end.
    rewrite (land1_even (T + arr_get HP k * 4)) by lia.
    rewrite zb_lxor_ones by lia.
    cbn [Z.b2z Z.ltb Z.compare]. change (Z.land 1 1) with 1.
    replace (k * 2) with (2 * k) by lia.
    assert (SUBW : sub_fp (Wh L) (Wpq lo sp L)).
    { unfold sub_fp. intros x Hx. cbn [outside] in *. tauto. }
    pose proof (ct_readable_rebase _ (Wh L) _ _ _ _ _ _ HCT MU WM SUBW) as HCT1.
    eapply evt_cut.
    { eapply (upq_loop 32 L s t T N HL HM (arr_get HP k) k (2 * k)); try eassumption; try lia.
      all: try (unfold upqR; reflexivity). all: try (unfold fuel_ok; cbn; lia).
      all: match goal with |- ?G => fail 0 "LG:" G end. }
    intros ms' PP.
    unfold upq_loop_post in PP.
    destruct PP as (y9 & y18 & y19 & y20 & y21 & y22 & jv & HP' & k' & m' & -> & MUl & WMl & MIl & HUl & HDl & HRWl & HRl & ALl & HPRl & KK).
    unfold PQ_FIN, upqR.
    eapply rw_cells_transport in FR; [ | exact MUl | exact WMl | cbn; lia ].
    eapply stk_transport_disjoint in ST; [ | exact MUl | exact WMl | cbn; lia ].
    pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUBW MUl)) as MU2.
    pose proof (wmono_trans _ _ _ _ WM WMl) as WM2.
    clear MU WM HU HD HRW MI HCT HCT1 MUl WMl.
    rename MU2 into MU, WM2 into WM, HUl into HU, HDl into HD, HRWl into HRW, MIl into MI.
    uwalkk 0x1e148 0x1e170.
    h32s HU HP' 573 (dl_As L + 3008) k' (arr_get HP k).
    uwalkk 0x1e16c 0x1e170.
    zstep.
    assert (EQM : pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k = bt_upd s t FC DL (arr_set HP' k' (arr_get HP k)) HL HM DP BC OL SL MC).
    { unfold pqdownheap. cbv beta zeta. rewrite bt_heap_get. rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. replace (k * 2) with (2 * k) by lia.
      rewrite HRl. cbv beta iota. rewrite bt_heap_set. reflexivity. }
    assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP' k' (arr_get HP k)) i < N).
    { intros i Hi. destruct (Z.eq_dec i k') as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPRl; lia]. }
    release_frame FR ST (bv_unsigned sp).
    finish.
    all: try eassumption.
    all: try (rewrite arr_len_set; lia).
  - uwalkk 0x1df7c 0x1e170. zs2. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. br_true.
    uwalkk 0x1e148 0x1e170.
    h32s HU HP 573 (dl_As L + 3008) k (arr_get HP k).
    uwalkk 0x1e16c 0x1e170.
    zstep.
    assert (EQM : pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k = bt_upd s t FC DL (arr_set HP k (arr_get HP k)) HL HM DP BC OL SL MC).
    { unfold pqdownheap. cbv beta zeta. rewrite bt_heap_get. rewrite loop_exit_bt by (rewrite Z.shiftl_mul_pow2 by lia; change (2^1) with 2; lia). cbv beta iota. rewrite bt_heap_set. reflexivity. }
    assert (HPR2 : forall i, 1 <= i <= HL -> 0 <= arr_get (arr_set HP k (arr_get HP k)) i < N).
    { intros i Hi. destruct (Z.eq_dec i k) as [->|NE]; [rewrite arr_get_set_same by lia; lia | rewrite arr_get_set_other by lia; apply HPR; lia]. }
    release_frame FR ST (bv_unsigned sp).
    finish.
    all: try eassumption.
    all: try (rewrite arr_len_set; lia).

Qed.
