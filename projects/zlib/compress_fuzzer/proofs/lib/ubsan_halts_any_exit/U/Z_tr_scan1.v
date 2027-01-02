                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees FillWinModel ScanModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_scan1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition SC_TRAP : Z := 0x1e370.
Definition SC_BODY : Z := 0x1e234.
Definition SC_UPD : Z := 0x1e274.
Definition SC_EXIT : Z := 0x1e34c.

Lemma le2_add_sx16 : forall v c, le2 (wz (bv_unsigned (sx16 (wz v)) + c)) = le2 (wz (wrap16 (v + c))).
Proof.
  intros v c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite <- Z.add_mod_idemp_l by lia. rewrite lo16_sx16, lo16_unsigned_wz. rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.
Lemma counts_mx : forall c n, 0 <= c -> 0 <= n -> Z.lxor (Z.b2z (Z.lxor c n <? 1)) 7 = if c =? n then 6 else 7.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma counts_mn : forall c n, 0 <= c -> 0 <= n -> 4 - Z.b2z (Z.lxor c n <? 1) = if c =? n then 3 else 4.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Ltac decide_bools :=
  repeat match goal with
  | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] => first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end; cbn [andb orb negb].
Ltac destr_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
Ltac fix_mn := match goal with |- context [bv_swrap 32 (if ?c then 3 else 4)] =>
  replace (bv_swrap 32 (if c then 3 else 4)) with (if c then 3 else 4) by (destruct c; reflexivity) end.

Definition usR (L : dlay) (T mc mx mn count prevlen n nextlen : Z) (ra sp gp tp x8 x21 x22 s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz 9) (wz (-69)) (wz (-73)) x8 (wz mx) (wz 0) (wz T) (wz mc) (wz nextlen) (wz n) (wz (dl_As L + 2047)) (wz 39) (wz 4)
      (wz mn) (wz prevlen) (wz count) x21 x22 s7 s8 s9 s10 s11 (wz (-65)) (wz (dl_As L + 2748)) (wz (18446744073709551615 - (dl_As L + 2748))) (wz 38).

Notation Wbt L := [(dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition sc_iter_post (L : dlay) (s1 : deflate_state) (t : tree_id) (T mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x22 b' prevlen' count' mx' mn' pcx m',
    ms' = MS (usR L T mc mx' mn' count' prevlen' (n + 1) (arr_get dlT (n + 1)) ra sp gp tp (wz prevlen') (wz count') x22 s7 s8 s9 s10 s11)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (Wbt L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ (forall f, scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn
                  = scan_tree_loop f (set_bl_tree_fc s1 b') t mc (n + 1) prevlen' (arr_get dlT (n + 1)) count' mx' mn')
    /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4) /\ -1 <= prevlen' <= 15
    /\ ((pcx = SC_BODY /\ n + 1 <= mc) \/ (pcx = SC_EXIT /\ n = mc)).

Ltac sc_close MU WM ARR MOD :=
  let KE := fresh "KE" in
  zs2; zs2; zstep; br_cases KE;
  (apply evt_done; unfold sc_iter_post, usR; do 8 eexists;
   split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
   split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [MOD|];
   split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|];
   first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]).

Ltac sc_mod HL CND :=
  intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; rewrite CND; unfold tree_counts, st_upd, REP_3_6, REPZ_3_10, REPZ_11_138; decide_bools; rewrite ?andb_false_r, ?andb_true_r; decide_bools; destr_ifs; reflexivity.

Ltac bl_rd ARR b bdl k RD :=
  lazymatch type of ARR with u8arr _ ?mc (dl_As ?L + 2748) _ =>
    pose proof (u16arr_read usegs mc (dl_As L + 2748) (avct b bdl 39) (2 * k) _ (wa (dl_As L + 2748 + 2 * (2 * k))) ARR (avct_nth_fc b bdl 39 k ltac:(lia)) ltac:(lia) eq_refl) as RD end.





Definition sc_loop_post (L : dlay) (s1 : deflate_state) (T mc : Z) (bdl : arr) (R : deflate_state)
    (ra sp gp tp s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists mx mn count prevlen n nextlen x8 x21 x22 b' m',
    ms' = MS (usR L T mc mx mn count prevlen n nextlen ra sp gp tp x8 x21 x22 s7 s8 s9 s10 s11) F (wz SC_EXIT) fc None m' (seg_rom usegs)
    /\ munch (Wbt L) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ u8arr usegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39 /\ R = set_bl_tree_fc s1 b'.



Definition Z_SCAN_TREE : Z := 0x1e174.
Definition Z_SC_STACK : Z := 64.



Definition scan_tree_body_post (L : dlay) (T NT mc : Z) (fcT dlT bdl : arr) (s1 : deflate_state) (t : tree_id) (b : arr) (lo : Z)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (T, T + 4 * NT); (dl_As L + 2748, dl_As L + 2904)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ u8arr usegs m' T (u16s (avct fcT (arr_set dlT (mc + 1) (wrap16 65535)) NT))
    /\ u8arr usegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ scan_tree_loop (Z.to_nat (mc + 1)) (set_bl_tree_fc s1 b) t mc 0 (-1) (arr_get dlT 0) 0
         (if arr_get dlT 0 =? 0 then 138 else 7) (if arr_get dlT 0 =? 0 then 3 else 4) = set_bl_tree_fc s1 b'.

Definition scU (L : dlay) (T mc n nextlen count prevlen mx mn nn : Z) (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz 9) (wz (-69)) (wz (-73)) (wz nextlen) (wz mx) (wz 0) (wz T) (wz mc) (wz nn) (wz (n + 1))
      (wz (dl_As L + 2047)) (wz 39) (wz 4) (wz mn) (wz prevlen) (wz count) (wz (count + 1)) s6 s7 s8 s9 s10 s11
      (wz (-65)) (wz (dl_As L + 2748)) (wz (18446744073709551615 - (dl_As L + 2748))) (wz 38).

Ltac tk K := exfalso; rewrite ?unsigned_lit_wrap in K; lia.

Lemma sc_upd : forall (L : dlay) (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv usegs m -> dlay_ok L ->
  0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) -> (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get dlT n -> 0 <= nextlen <= 15 ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  ((count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1))) = false ->
  evt usegs (sc_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s7 s8 s9 s10 s11 F fc m)
      (MS (scU L T mc n nextlen count prevlen mx mn (arr_get dlT (n + 1)) ra sp gp tp s6 s7 s8 s9 s10 s11) F (wz SC_UPD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ARR LNB MI LAY RT1 RT2 RNT HL HDL Rn Enl Rcl Rc Rmx Rmn Rpl CND.
  unfold scU.
  pose proof (munch_refl (Wbt L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. pose proof (avct_zlength b bdl 39 ltac:(lia)) as LCT.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  zstep. br_cases K2.
  -
    zstep. br_cases K3.
    +
      zstep. br_cases K4.
      *
        zstep. br_false. zstep. br_cases K6; [tk K6|].
        pose proof (u16arr_read usegs m (dl_As L + 2748) (avct b bdl 39) (2 * 18) _ (wa (dl_As L + 2748 + 2 * (2 * 18))) ARR (avct_nth_fc b bdl 39 18 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 18 (wrap16 (arr_get b 18 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases K7.
        { zs2. zs2. zs2. zs2. zstep. rewrite ?counts_mx, ?counts_mn by lia. try fix_mn. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
        { zs2. zs2. zstep. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
      *
        zstep. br_false. zstep. br_cases K6; [tk K6|].
        pose proof (u16arr_read usegs m (dl_As L + 2748) (avct b bdl 39) (2 * 17) _ (wa (dl_As L + 2748 + 2 * (2 * 17))) ARR (avct_nth_fc b bdl 39 17 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 17 (wrap16 (arr_get b 17 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases K7.
        { zs2. zs2. zs2. zs2. zstep. rewrite ?counts_mx, ?counts_mn by lia. try fix_mn. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
        { zstep. zs2. zs2. zstep. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
    +
      zstep. br_cases_s K4.
      *
        zstep. br_false. zstep. br_cases K6; [tk K6|].
        zs2. shl_norm.
        zstep. br_cases K8; [tk K8|].
        zs2.
        pose proof (u16arr_read usegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + 1)) ltac:(apply le2_add_sx16).
        set (b1 := arr_set b nextlen (wrap16 (arr_get b nextlen + 1))) in *.
        zstep. br_cases K9; [tk K9|].
        lazymatch type of ARR with u8arr _ ?mc _ _ =>
          pose proof (u16arr_read usegs mc (dl_As L + 2748) (avct b1 bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b1 bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD1 end.
        zs2. zs2.
        ct_store_fc ARR b1 bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b1 16 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases K10.
        { zs2. zs2. zstep. subst b1. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
        { zs2. zs2. zs2. zs2. zstep. rewrite ?counts_mx, ?counts_mn by lia. try fix_mn. subst b1. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
      *
        zstep. br_true.
        zstep. br_cases K9; [tk K9|].
        lazymatch type of ARR with u8arr _ ?mc _ _ =>
          pose proof (u16arr_read usegs mc (dl_As L + 2748) (avct b bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD1 end.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b 16 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases K10.
        { zs2. zs2. zstep. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
        { zs2. zs2. zs2. zs2. zstep. rewrite ?counts_mx, ?counts_mn by lia. try fix_mn. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
  -
    zstep. br_false. zstep. br_cases K5; [tk K5|].
    zs2. shl_norm.
    zstep. br_cases K8; [tk K8|].
    zs2.
    pose proof (u16arr_read usegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs2. zs2.
    ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + (count + 1))) ltac:(apply le2_add_sx16).
    zs2. zstep. br_cases K9.
    { zs2. zs2. zs2. zs2. zstep. rewrite ?counts_mx, ?counts_mn by lia. try fix_mn. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
    { zstep. zs2. zs2. zstep. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [sc_mod HL CND|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]). }
Qed.
Lemma land_hi63 : forall x, 0 <= x < 2^63 -> Z.land x (2^63) = 0.
Proof.
  intros x H.
  destruct (Z.eq_dec x 0) as [->|Hx0]; [apply Z.land_0_l|].
  assert (Hl : Z.log2 x < 63) by (apply Z.log2_lt_pow2; lia).
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eq_dec k 63) as [->|Hk63].
  - rewrite Z.bits_above_log2 by lia. reflexivity.
  - assert (E : Z.eqb 63 k = false) by (apply Z.eqb_neq; lia). assert (E2 : Z.eqb k 63 = false) by (apply Z.eqb_neq; lia).
    rewrite ?E, ?E2. simpl. try reflexivity. try apply Bool.andb_false_r.
Qed.

Lemma sc_iter : forall (L : dlay) (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (fcT dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp u0 u5 u6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv usegs m -> dlay_ok L ->
  ct_readable (Wbt L) m T fcT dlT NT -> 0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT -> mc + 1 < 2^31 ->
  (forall i, Len s1 t i = arr_get dlT i) -> (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  evt usegs (sc_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s7 s8 s9 s10 s11 F fc m)
      (MS (usR L T mc mx mn count prevlen n nextlen ra sp gp tp u0 u5 u6 s7 s8 s9 s10 s11) F (wz SC_BODY) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ARR LNB MI LAY RDT RT1 RT2 RNT RM31 HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl.
  pose proof (munch_refl (Wbt L) m) as MU. pose proof (wmono_refl usegs m) as WM. lay_open LAY.
  pose proof (HLEN n ltac:(lia)) as Rcl. rewrite <- Enl in Rcl.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (n + 1) ltac:(lia)) as [_ RDl].
  replace (T + 4 * (n + 1) + 2) with (T + 4 * n + 6) in RDl by lia.
  unfold usR.
  zs2. zs2.
  zstep. br_cases KO; [exfalso; lia|].
  zs2. zs2. shl_norm. zs2.
  zstep. br_cases_s KZ; [exfalso; lia|].
  zs2. zs2. zs2. zs2.
  zstep. br_cases_s KX; [exfalso;
    assert (L1 : Z.lxor (n + 1) 9223372036854775808 = n + 1 + 9223372036854775808)
      by (rewrite <- Z.add_nocarry_lxor; [reflexivity | apply land_hi63; lia]);
    assert (B1 : ((n + 1) * 4 + T <? T) = false) by (apply Z.ltb_ge; lia);
    assert (B2 : (n + 1 + 9223372036854775808 <? 9223372036854775808) = false) by (apply Z.ltb_ge; lia);
    rewrite ?unsigned_lit_wrap, L1, B1, B2 in KX; compute in KX; lia|].
  zs2. zs2.
  try rewrite (zx16_small (arr_get dlT (n + 1))) by lia.
  zstep. br_cases K11.
  - eapply (sc_upd L s1 t T NT mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp _ s7 s8 s9 s10 s11 F fc m);
    try eassumption.
    assert (C : (count + 1 <? mx) = false) by (apply Z.ltb_ge; lia). rewrite C; reflexivity.
  - zstep. br_cases_s K12.
    + zstep. zs2. zs2. zstep. br_cases KE. all: (apply evt_done; unfold sc_iter_post, usR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; decide_bools; reflexivity|]; split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|]; first [ (left; split; [reflexivity| lia]) | (right; split; [reflexivity| lia]) ]).
    + eapply (sc_upd L s1 t T NT mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp _ s7 s8 s9 s10 s11 F fc m); try eassumption.
      destruct (count + 1 <? mx) eqn:E1; [ cbn; apply Z.eqb_neq; first [assumption | lia] | reflexivity ].
Qed.
Lemma sc_loop : forall (f : nat) (L : dlay) (s1 : deflate_state) (t : tree_id) (T NT mc : Z) (fcT dlT bdl : arr) (R : deflate_state) (m0 : mem)
    (n : Z) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp u0 u5 u6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv usegs m -> dlay_ok L ->
  munch (Wbt L) m0 m -> wmono usegs m0 m ->
  ct_readable (Wbt L) m0 T fcT dlT NT -> 0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT -> mc + 1 < 2^31 ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  mc + 1 - n <= Z.of_nat (S f) ->
  R = scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn ->
  evt usegs (sc_loop_post L s1 T mc bdl R ra sp gp tp s7 s8 s9 s10 s11 F fc m0)
      (MS (usR L T mc mx mn count prevlen n nextlen ra sp gp tp u0 u5 u6 s7 s8 s9 s10 s11) F (wz SC_BODY) fc None m (seg_rom usegs)).
Proof.
  induction f as [|f IH]; intros until m; intros ARR LNB MI LAY MU WM RDT RT1 RT2 RNT RM31 HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl FUEL ER.
  - call (sc_iter L s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact RM31. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    rewrite scan_loop_0 in ER.
    apply evt_done. unfold sc_loop_post. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
  - call (sc_iter L s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact RM31. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
    + eapply (IH L s1 t T NT mc fcT dlT bdl R m0 (n + 1)); try eassumption; try lia; reflexivity.
    + rewrite scan_loop_out in ER by lia.
      apply evt_done. unfold sc_loop_post. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
Qed.
Lemma land1_mod4 : forall T, T mod 4 = 0 -> Z.land T 1 = 0.
Proof.
  intros T H. pose proof (Z.land_ones T 1 ltac:(lia)) as E. replace (Z.ones 1) with 1 in E by reflexivity.
  rewrite E. change (2^1) with 2. lia.
Qed.
Lemma scan_tree_body : forall (L : dlay) (T NT mc : Z) (fcT dlT bdl : arr) (s1 : deflate_state) (t : tree_id) (b : arr) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m T (u16s (avct fcT dlT NT)) -> arr_len dlT = NT ->
  u8arr usegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 ->
  mem_inv usegs m -> dlay_ok L ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SC_STACK -> dlay_below L lo (bv_unsigned sp) ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * NT <= dl_As L + 2748 ->
  0 <= mc -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get (arr_set dlT (mc + 1) (wrap16 65535)) i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  a0 = wz (dl_As L) -> a1 = wz T -> a2 = wz mc ->
  evt usegs (scan_tree_body_post L T NT mc fcT dlT bdl s1 t b lo ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_SCAN_TREE) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ARRT LDT ARR LNB MI LAY STK LO BEL TM TL TU Rmc RNT HL HDL HLEN -> -> ->. unfold Z_SCAN_TREE.
  unfold Z_SC_STACK in LO. lay_open LAY. below_open BEL.
  pose proof (avct_zlength fcT dlT NT ltac:(lia)) as LCT0.
  assert (TR1 : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' ->
            u8arr usegs m' T (u16s (avct fcT dlT NT))).
  { intros m' H1 H2. eapply u8arr_transport; [exact ARRT| exact H1| exact H2|].
    rewrite u16s_length, avct_length. cbn [disjoint_from]. split; [|exact I]. left. lia. }
  assert (TR2 : forall m', munch [(lo, bv_unsigned sp); (T, T + 4 * NT)] m m' -> wmono usegs m m' ->
            u8arr usegs m' (dl_As L + 2748) (u16s (avct b bdl 39))).
  { intros m' H1 H2. eapply u8arr_transport; [exact ARR| exact H1| exact H2|].
    rewrite u16s_length, avct_length. cbn [disjoint_from]. split; [left; lia|]. split; [right; lia|exact I]. }
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs. pose proof (wmono_refl usegs m) as WM.
  clear ARRT ARR.
  carve_frame 64%nat STK.
  do 8 zstep.
  zs2. zstep. br_cases K1.
  1:{ pose proof (land1_mod4 T TM) as L1. exfalso. rewrite ?unsigned_lit_wrap, L1 in K1. compute in K1. lia. }
  pose proof (TR1 m0 MUs WM) as ARRT.
  pose proof (u16arr_read usegs m0 T (avct fcT dlT NT) (2 * 0 + 1) _ (wa (T + 2 * (2 * 0 + 1))) ARRT (avct_nth_dl fcT dlT NT 0 ltac:(lia)) ltac:(lia) eq_refl) as RD0.
  zs2.
  assert (RM31 : mc + 1 < 2^31) by lia.
  zstep. br_cases_s K2.
  1: zs2.
  2: (zs2; zs2).
  all: (zs2; zstep; br_cases KO; [exfalso; lia|]).
  all: (zs2; zs2; shl_norm).
  all: (zstep; br_cases_s KZ; [exfalso; lia|]).
  all: (zs2; zs2; zs2; zs2).
  all: (zstep; br_cases_s KX; [exfalso;
    assert (L1 : Z.lxor (mc + 1) 9223372036854775808 = mc + 1 + 9223372036854775808)
      by (rewrite <- Z.add_nocarry_lxor; [reflexivity | apply land_hi63; lia]);
    assert (B1 : ((mc + 1) * 4 + T <? T) = false) by (apply Z.ltb_ge; lia);
    assert (B2 : (mc + 1 + 9223372036854775808 <? 9223372036854775808) = false) by (apply Z.ltb_ge; lia);
    rewrite ?unsigned_lit_wrap, L1, B1, B2 in KX; compute in KX; lia|]).
  all: zs2.
  all: (pose proof (TR1 m0 MUs WM) as ARRT2).
  all: (pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (T, T + 4 * NT)] m m0 ltac:(intros xx Hxx; cbn [outside] in *; tauto) MUs) as MUw).
  all: (pose proof (TR2 m0 MUw WM) as ARR).
  all: (pose proof (munch_weaken [(lo, bv_unsigned sp)] [(lo, bv_unsigned sp); (T, T + 4 * NT); (dl_As L + 2748, dl_As L + 2904)] m m0 ltac:(intros xx Hxx; cbn [outside] in *; tauto) MUs) as MUw3).
  all: clear MUs MUw.
  all: (ct_store_dl ARRT2 fcT dlT NT T (mc + 1) (wrap16 65535) ltac:(apply le2_wz_mod; rewrite wrap16_mod; vm_compute; reflexivity)).
  all: (zstep; br_cases_s KB; [exfalso;
    assert (EB : bv_signed (wz mc) = mc) by (rewrite zb_signed, unsigned_lit_wrap, Z.mod_small by lia; rewrite (proj2 (Z.ltb_lt _ _)) by lia; reflexivity);
    rewrite EB in KB; change (bv_signed (wz 0)) with 0 in KB; lia|]).
  all: (do 16 zs2).
  1:{
  destruct (lo_s L LAY) as (_ & AL & _ & _).
  pose proof (HDL 0 ltac:(lia)) as H0.
  assert (D0 : arr_get dlT 0 = 0).
  { rewrite (zx16_small (arr_get dlT 0)) in K2 by lia. rewrite ?unsigned_lit_wrap, (Z.mod_small (arr_get dlT 0)) in K2 by lia. lia. }
  rewrite (zx16_small (arr_get dlT 0)) by lia.
  replace (bv_swrap 32 (Z.b2z (0 <? bv_unsigned (wz (arr_get dlT 0))) + 3)) with 3 by (rewrite D0; vm_compute; reflexivity).
  rewrite (land7_al16 (dl_As L) AL).
  rewrite (zb_lxor_ones (dl_As L + 2748)) by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
   call (sc_loop (Z.to_nat (mc + 1) - 1)%nat L s1 t T NT mc fcT (arr_set dlT (mc + 1) (wrap16 65535)) bdl
           (scan_tree_loop (S (Z.to_nat (mc + 1) - 1)) (set_bl_tree_fc s1 b) t mc 0 (-1) (arr_get dlT 0) 0 138 3) mm 0 b (-1) (arr_get dlT 0) 0 138 3) end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. }
  1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ eapply ct_readable_rw; [exact ARRT2| lia| lia| cbn [disjoint_from]; split; [left; lia|exact I]]. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact HL. }
  1:{ intros i Hi. rewrite arr_get_set. assert (W : wrap16 65535 = 65535) by reflexivity.
      destruct ((mc + 1 =? i) && arr_inb dlT (mc + 1)); [rewrite W; lia| apply HDL; lia]. }
  1:{ intros i Hi. rewrite arr_get_set_other by lia. apply HLEN; lia. }
  1:{ lia. } 1:{ rewrite arr_get_set_other by lia. reflexivity. }
  1:{ lia. } 1:{ left; reflexivity. } 1:{ left; reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ reflexivity. }
  unfold SC_EXIT, usR. do 8 zstep.
  zstep.
  apply evt_done. unfold scan_tree_body_post. do 17 eexists.
  split; [reflexivity|].
  release_frame FR STK (bv_unsigned sp).
  split; [exact MUw3|]. split; [exact WM|]. split; [exact MI0|]. split; [exact STK|]. split; [exact ARRT2|]. split; [exact PC|].
  split; [eassumption|].
  assert (Ceq0 : (arr_get dlT 0 =? 0) = true) by (rewrite D0; reflexivity). rewrite Ceq0.
  replace (Z.to_nat (mc + 1)) with (S (Z.to_nat (mc + 1) - 1)) by lia.
  first [eassumption | symmetry; eassumption]. }
  1:{
  destruct (lo_s L LAY) as (_ & AL & _ & _).
  pose proof (HDL 0 ltac:(lia)) as H0.
  assert (D0 : arr_get dlT 0 <> 0).
  { rewrite (zx16_small (arr_get dlT 0)) in K2 by lia. rewrite ?unsigned_lit_wrap, (Z.mod_small (arr_get dlT 0)) in K2 by lia. lia. }
  rewrite (zx16_small (arr_get dlT 0)) by lia.
  replace (bv_swrap 32 (Z.b2z (0 <? bv_unsigned (wz (arr_get dlT 0))) + 3)) with 4 by (rewrite unsigned_lit_wrap, Z.mod_small by lia; rewrite (proj2 (Z.ltb_lt 0 _)) by lia; vm_compute; reflexivity).
  rewrite (land7_al16 (dl_As L) AL).
  rewrite (zb_lxor_ones (dl_As L + 2748)) by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
   call (sc_loop (Z.to_nat (mc + 1) - 1)%nat L s1 t T NT mc fcT (arr_set dlT (mc + 1) (wrap16 65535)) bdl
           (scan_tree_loop (S (Z.to_nat (mc + 1) - 1)) (set_bl_tree_fc s1 b) t mc 0 (-1) (arr_get dlT 0) 0 7 4) mm 0 b (-1) (arr_get dlT 0) 0 7 4) end.
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. }
  1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ eapply ct_readable_rw; [exact ARRT2| lia| lia| cbn [disjoint_from]; split; [left; lia|exact I]]. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact HL. }
  1:{ intros i Hi. rewrite arr_get_set. assert (W : wrap16 65535 = 65535) by reflexivity.
      destruct ((mc + 1 =? i) && arr_inb dlT (mc + 1)); [rewrite W; lia| apply HDL; lia]. }
  1:{ intros i Hi. rewrite arr_get_set_other by lia. apply HLEN; lia. }
  1:{ lia. } 1:{ rewrite arr_get_set_other by lia. reflexivity. }
  1:{ lia. } 1:{ right; right; reflexivity. } 1:{ right; reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ reflexivity. }
  unfold SC_EXIT, usR. do 8 zstep.
  zstep.
  apply evt_done. unfold scan_tree_body_post. do 17 eexists.
  split; [reflexivity|].
  release_frame FR STK (bv_unsigned sp).
  split; [exact MUw3|]. split; [exact WM|]. split; [exact MI0|]. split; [exact STK|]. split; [exact ARRT2|]. split; [exact PC|].
  split; [eassumption|].
  assert (Ceq0 : (arr_get dlT 0 =? 0) = false) by (apply Z.eqb_neq; exact D0). rewrite Ceq0.
  replace (Z.to_nat (mc + 1)) with (S (Z.to_nat (mc + 1) - 1)) by lia.
  first [eassumption | symmetry; eassumption]. }
Qed.
