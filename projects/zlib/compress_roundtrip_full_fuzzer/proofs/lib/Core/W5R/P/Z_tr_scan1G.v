(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_scan1G — generated G copy of rtws1                    at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_scan1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 95cc2e6114dd47c5286b4ea2bcdf6df1 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FillWinModel ubsan_halts.Z.ScanModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma le2_add_sx16G : forall v c, le2 (wz (bv_unsigned (sx16 (wz v)) + c)) = le2 (wz (wrap16 (v + c))).
Proof.
  intros v c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite <- Z.add_mod_idemp_l by lia. rewrite lo16_sx16, lo16_unsigned_wz. rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

Lemma counts_mxG : forall c n, 0 <= c -> 0 <= n -> Z.lxor (Z.b2z (Z.lxor c n <? 1)) 7 = if c =? n then 6 else 7.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma counts_mnG : forall c n, 0 <= c -> 0 <= n -> 4 - Z.b2z (Z.lxor c n <? 1) = if c =? n then 3 else 4.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.

Ltac decide_boolsG :=
  repeat match goal with
  | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] => first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end; cbn [andb orb negb].

Definition scRG (L : dlay) (T mc : Z) (vt0 vt1 vt2 va1 va3 vt4 : Z) (ra sp gp tp s0 s1 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6 : word) :=
  mkR ra sp gp tp (wz vt0) (wz vt1) (wz vt2) s0 s1 (wz (-1)) (wz va1) (wz (dl_As L + 2748)) (wz va3) (wz 4) (wz (T + 4 * (mc + 1) + 6)) (wz 9) a7
      s2 s3 s4 s5 (wz (dl_As L + 2506)) s7 s8 s9 s10 s11 t3 (wz vt4) t5 t6.

Notation WbtG L := [(dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition sc_iter_postG (L : dlay) (s1 : deflate_state) (t : tree_id) (T mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a7 t3 b' prevlen' count' mx' mn' pcx m',
    ms' = MS (scRG L T mc mx' mn' count' (arr_get dlT (n + 1)) (T + 4 * (n + 1) + 6) prevlen' ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WbtG L) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ (forall f, scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn
                  = scan_tree_loop f (set_bl_tree_fc s1 b') t mc (n + 1) prevlen' (arr_get dlT (n + 1)) count' mx' mn')
    /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4) /\ -1 <= prevlen' <= 15
    /\ ((pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x1bc)%Z) /\ n + 1 <= mc) \/ (pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x274)%Z) /\ n = mc)).

Ltac destr_ifsG := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
Ltac sc_closeG T n MU WM ARR MOD :=
  let KE := fresh "KE" in
  zs2; zs2; zs2; zstep; reg_as (T + 4 * n + 10) (T + 4 * (n + 1) + 6); br_cases KE;
  (apply evt_done; unfold sc_iter_postG, scRG; do 9 eexists;
   split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
   split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [MOD|];
   split; [destr_ifsG; lia|]; split; [destr_ifsG; auto|]; split; [destr_ifsG; auto|]; split; [lia|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).

Ltac fix_mnG := match goal with |- context [bv_swrap 32 (if ?c then 3 else 4)] =>
  replace (bv_swrap 32 (if c then 3 else 4)) with (if c then 3 else 4) by (destruct c; reflexivity) end.

Ltac sc_modG HL CND :=
  intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; rewrite CND; unfold tree_counts, st_upd, REP_3_6, REPZ_3_10, REPZ_11_138; decide_boolsG; rewrite ?andb_false_r, ?andb_true_r; decide_boolsG; destr_ifsG; reflexivity.

Lemma sc_updG : forall (L : dlay) (WS HS LB : Z) (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get dlT n -> 0 <= nextlen <= 15 ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1)) = false ->
  evt psegs (sc_iter_postG L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 F fc m)
      (MS (scRG L T mc mx mn count (arr_get dlT (n + 1)) (T + 4 * n + 6) prevlen ra sp gp tp s0 s1r (wz nextlen) s2 s3 s4 s5 s7 s8 s9 s10 s11 (wz (count + 1)) t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x1d0)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ARR LNB MI LAY RT1 RT2 RNT HL HDL Rn Enl Rcl Rc Rmx Rmn Rpl CND. unfold scRG.
  pose proof (munch_refl (WbtG L) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. pose proof (avct_zlength b bdl 39 ltac:(lia)) as LCT.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  assert (CND' : mx <= count + 1 \/ nextlen <> arr_get dlT (n + 1)).
  { apply andb_false_iff in CND. destruct CND as [C|C]; [left; apply Z.ltb_ge in C; lia| right; apply Z.eqb_neq in C; exact C]. }
  zstep. br_cases K1.
  -
    zstep. br_cases_s K2.
    +
      zstep. br_cases K3.
      *
        pose proof (u16arr_read psegs m (dl_As L + 2748) (avct b bdl 39) (2 * 18) _ (wa (dl_As L + 2748 + 2 * (2 * 18))) ARR (avct_nth_fc b bdl 39 18 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 18 (wrap16 (arr_get b 18 + 1)) ltac:(apply le2_add_sx16G).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mxG, counts_mnG by lia. fix_mnG. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
        { zs2. do 3 zs2. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
      *
        pose proof (u16arr_read psegs m (dl_As L + 2748) (avct b bdl 39) (2 * 17) _ (wa (dl_As L + 2748 + 2 * (2 * 17))) ARR (avct_nth_fc b bdl 39 17 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 17 (wrap16 (arr_get b 17 + 1)) ltac:(apply le2_add_sx16G).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mxG, counts_mnG by lia. fix_mnG. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
        { zs2. do 3 zs2. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
    +
      zstep. br_cases_s K3.
      *
        pose proof (u16arr_read psegs m (dl_As L + 2748) (avct b bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b 16 + 1)) ltac:(apply le2_add_sx16G).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mxG, counts_mnG by lia. fix_mnG. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
        { do 3 zs2. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
      *
        pose proof (u16arr_read psegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. shl_norm. zs2. zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + 1)) ltac:(apply le2_add_sx16G).
        set (b1 := arr_set b nextlen (wrap16 (arr_get b nextlen + 1))) in *.
        lazymatch type of ARR with u8arr _ ?mc _ _ =>
          pose proof (u16arr_read psegs mc (dl_As L + 2748) (avct b1 bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b1 bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD1 end.
        zs2. zs2.
        ct_store_fc ARR b1 bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b1 16 + 1)) ltac:(apply le2_add_sx16G).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mxG, counts_mnG by lia. fix_mnG. subst b1. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
        { do 3 zs2. subst b1. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND). }
  -
    pose proof (u16arr_read psegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs2. shl_norm. zs2. zs2. zs2.
    ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + (count + 1))) ltac:(apply le2_add_sx16G).
    zs2. zstep. br_cases K4.
    + do 3 zs2. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND).
    + do 5 zs2. rewrite counts_mxG, counts_mnG by lia. fix_mnG. sc_closeG T n MU WM ARR ltac:(sc_modG HL CND).
Qed.

Lemma sc_iterG : forall (L : dlay) (WS HS LB : Z) (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (fcT dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WbtG L) m T fcT dlT NT -> 0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  evt psegs (sc_iter_postG L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 F fc m)
      (MS (scRG L T mc mx mn count nextlen (T + 4 * n + 6) prevlen ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x1bc)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ARR LNB MI LAY RDT RT1 RT2 RNT HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl.
  pose proof (HLEN n ltac:(lia)) as Rcl. rewrite <- Enl in Rcl.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (n + 1) ltac:(lia)) as [_ RDl].
  replace (T + 4 * (n + 1) + 2) with (T + 4 * n + 6) in RDl by lia.
  destruct ((count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1))) eqn:CND.
  -
    apply andb_true_iff in CND. destruct CND as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    pose proof (munch_refl (WbtG L) m) as MU. pose proof (wmono_refl psegs m) as WM. lay_openR LAY.
    unfold scRG. zs2. zs2. rewrite (zx16_small (arr_get dlT (n + 1))) by lia. zs2.
    zstep. br_false. zstep. br_true. zs2.
    sc_closeG T n MU WM ARR ltac:(intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; decide_boolsG; reflexivity).
  -
    unfold scRG. zs2. zs2. rewrite (zx16_small (arr_get dlT (n + 1))) by lia. zs2.
    zstep. br_cases K1; [| zstep; br_cases_s K2; [exfalso; apply andb_false_iff in CND; destruct CND as [C|C]; [apply Z.ltb_ge in C; lia| apply Z.eqb_neq in C; lia]|]].
    all: eapply (sc_updG L WS HS LB s1 t T NT mc n dlT bdl b prevlen nextlen count mx mn); eassumption.
Qed.

Definition sc_loop_postG (L : dlay) (s1 : deflate_state) (T mc : Z) (bdl : arr) (R : deflate_state)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists vt0 vt1 vt2 va1 va3 vt4 a7 t3 b' m',
    ms' = MS (scRG L T mc vt0 vt1 vt2 va1 va3 vt4 ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x274)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WbtG L) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39 /\ R = set_bl_tree_fc s1 b'.

Lemma sc_loopG : forall (f : nat) (L : dlay) (WS HS LB : Z) (s1 : deflate_state) (t : tree_id) (T NT mc : Z) (fcT dlT bdl : arr) (R : deflate_state) (m0 : mem)
    (n : Z) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv psegs m -> dlayR L WS HS LB ->
  munch (WbtG L) m0 m -> wmono psegs m0 m ->
  ct_readable (WbtG L) m0 T fcT dlT NT -> 0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  mc + 1 - n <= Z.of_nat (S f) ->
  R = scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn ->
  evt psegs (sc_loop_postG L s1 T mc bdl R ra sp gp tp s0 s1r s2 s3 s4 s5 s7 s8 s9 s10 s11 t5 t6 F fc m0)
      (MS (scRG L T mc mx mn count nextlen (T + 4 * n + 6) prevlen ra sp gp tp s0 s1r a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x1bc)%Z)) fc None m (seg_rom psegs)).
Proof.
  induction f as [|f IH]; intros until m; intros ARR LNB MI LAY MU WM RDT RT1 RT2 RNT HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl FUEL ER.
  - call (sc_iterG L WS HS LB s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    rewrite scan_loop_0 in ER.
    apply evt_done. unfold sc_loop_postG. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
  - call (sc_iterG L WS HS LB s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
    + eapply (IH L WS HS LB s1 t T NT mc fcT dlT bdl R m0 (n + 1)); try eassumption; try lia; reflexivity.
    + rewrite scan_loop_out in ER by lia.
      apply evt_done. unfold sc_loop_postG. do 10 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
Qed.
