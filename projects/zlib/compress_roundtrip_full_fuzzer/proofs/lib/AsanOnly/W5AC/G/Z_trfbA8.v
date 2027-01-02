(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA8.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA8.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ab66bdea45917013c023f67d7d4f5836 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_scan1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.TreeModel ubsan_halts.Z.ScanModel ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation counts_mx := P.Z_tr_scan1.counts_mx.
Notation counts_mn := P.Z_tr_scan1.counts_mn.

Lemma le2_add_sx16 : forall v c, le2 (wz (bv_swrap 16 (v mod 18446744073709551616) + c)) = le2 (wz (wrap16 (v + c))).
Proof.
  intros v c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 _ 16) by (cbn; lia). rewrite lo16_mod64. rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Ltac decide_bools :=
  repeat match goal with
  | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] => first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end; cbn [andb orb negb].

Definition SC1_HEAD : Z := 0x98c7c.
Definition SC1_EXIT : Z := 0x98df8.
Definition SC1_UPD : Z := 0x98ca0.

Definition scAR1 (L : dlay) (mx mn cnt nl ptr pl trips : Z) (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30 : word) : bvmap 5 word :=
  mkR x1 sp gp tp (wz ptr) (wz 4) (wz 9) x8 x9 (wz (dl_As L + 2812)) (wz (dl_As L + 2820)) (wz (dl_As L + 2816)) (wz ptr) (wz mx) (wz nl) (wz (dl_As L + 2748)) (wz trips)
      x18 x19 x20 x21 (wz pl) (wz SHB) x24 x25 x26 x27 x28 (wz mn) x30 (wz cnt).

Notation Wbt L := [(dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition scA1_iter_post (L : dlay) (s1 : deflate_state) (t : tree_id) (T mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x28 x30 b' prevlen' count' mx' mn' pcx m',
    ms' = MS (scAR1 L mx' mn' count' (arr_get dlT (n + 1)) (T + 4 * (n + 1) + 6) prevlen' (mc - n) x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30)
             F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wbt L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ (forall f, scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn
                  = scan_tree_loop f (set_bl_tree_fc s1 b') t mc (n + 1) prevlen' (arr_get dlT (n + 1)) count' mx' mn')
    /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4) /\ -1 <= prevlen' <= 15
    /\ ((pcx = SC1_HEAD /\ n + 1 <= mc) \/ (pcx = SC1_EXIT /\ n = mc)).

Ltac destr_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
Ltac sc_close T mc n MU WM ARR MOD :=
  let KE := fresh "KE" in
  zstep; zstep; zstep; zstep; zstep; try reg_as (T + 4 * n + 10) (T + 4 * (n + 1) + 6); try reg_as (mc + 1 - n + -1) (mc - n); try reg_as (mc + 1 - n - 1) (mc - n); zstep; br_cases KE;
  (apply evt_done; unfold scA1_iter_post, scAR1; do 9 eexists;
   split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
   split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [MOD|];
   split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).

Ltac fix_mn := match goal with |- context [bv_swrap 32 (if ?c then 3 else 4)] =>
  replace (bv_swrap 32 (if c then 3 else 4)) with (if c then 3 else 4) by (destruct c; reflexivity) end.

Ltac sc_mod HL CND :=
  intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; rewrite CND; unfold tree_counts, st_upd, REP_3_6, REPZ_3_10, REPZ_11_138; decide_bools; rewrite ?andb_false_r, ?andb_true_r; decide_bools; destr_ifs; reflexivity.

Section SC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma scA1_upd : forall (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z) (m0 : mem)
    (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv asegs m ->
  munch (Wbt L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get dlT n -> 0 <= nextlen <= 15 ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1)) = false ->
  evt asegs (scA1_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 F fc m0)
      (MS (scAR1 L mx mn count (arr_get dlT (n + 1)) (T + 4 * n + 6) prevlen (mc + 1 - n) x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 (wz nextlen) (wz (count + 1)))
          F (wz SC1_UPD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY.
  intros until m. intros ARR LNB MI MU WM AM RT1 RT2 RNT HL HDL Rn Enl Rcl Rc Rmx Rmn Rpl CND. unfold scAR1, SC1_UPD.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (avct_zlength b bdl 39
    ltac:(lia)) as LCT.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  assert (CND' : mx <= count + 1 \/ nextlen <> arr_get dlT (n + 1)).
  { apply andb_false_iff in CND. destruct CND as [C|C]; [left; apply Z.ltb_ge in C; lia| right; apply Z.eqb_neq in C; exact C]. }
  zstep. br_cases K1.
  -
    zstep. br_cases_s K2.
    +
      zstep. br_cases K3.
      *
        pose proof (u16arr_read asegs m (dl_As L + 2748) (avct b bdl 39) (2 * 18) _ (wa (dl_As L + 2748 + 2 * (2 * 18))) ARR (avct_nth_fc b bdl 39 18 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        ck3. sl. zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 18 (wrap16 (arr_get b 18 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases_s K4.
        { zs2. zs2. zs2. zs2. zstep. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
        { zstep. zs2. zs2. zstep. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
      *
        pose proof (u16arr_read asegs m (dl_As L + 2748) (avct b bdl 39) (2 * 17) _ (wa (dl_As L + 2748 + 2 * (2 * 17))) ARR (avct_nth_fc b bdl 39 17 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        ck3. sl. zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 17 (wrap16 (arr_get b 17 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases_s K4.
        { zs2. zs2. zs2. zs2. zstep. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
        { zstep. zs2. zs2. zstep. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
    +
      zstep. br_cases_s K3.
      *
        pose proof (u16arr_read asegs m (dl_As L + 2748) (avct b bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD.
        ck3. sl. zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b 16 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases_s K4.
        { zs2. zs2. zs2. zs2. zstep. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
        { zs2. zs2. zstep. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
      *
        pose proof (u16arr_read asegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
        zs2. shl_norm. zs2. ck3. sl. zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + 1)) ltac:(apply le2_add_sx16).
        set (b1 := arr_set b nextlen (wrap16 (arr_get b nextlen + 1))) in *.
        lazymatch type of ARR with u8arr _ ?mc' _ _ =>
          pose proof (u16arr_read asegs mc' (dl_As L + 2748) (avct b1 bdl 39) (2 * 16) _ (wa (dl_As L + 2748 + 2 * (2 * 16))) ARR (avct_nth_fc b1 bdl 39 16 ltac:(lia)) ltac:(lia) eq_refl) as RD1 end.
        ck3. sl. zs2. zs2.
        ct_store_fc ARR b1 bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b1 16 + 1)) ltac:(apply le2_add_sx16).
        zs2. zstep. br_cases_s K4.
        { zs2. zs2. zs2. zs2. zstep. rewrite counts_mx, counts_mn by lia. fix_mn. subst b1. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
        { zs2. zs2. zstep. subst b1. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND). }
  -
    pose proof (u16arr_read asegs m (dl_As L + 2748) (avct b bdl 39) (2 * nextlen) _ (wa (dl_As L + 2748 + 2 * (2 * nextlen))) ARR (avct_nth_fc b bdl 39 nextlen ltac:(lia)) ltac:(lia) eq_refl) as RD.
    zs2. shl_norm. zs2. ck3. sl. zs2. zs2.
    ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + (count + 1))) ltac:(apply le2_add_sx16).
    zs2. zstep. br_cases_s K4.
    + zs2. zs2. zstep. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND).
    + zs2. zs2. zs2. zs2. zstep. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close T mc n MU WM ARR ltac:(sc_mod HL CND).
Qed.

Lemma scA1_iter : forall (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (fcT dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z) (m0 : mem)
    (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv asegs m ->
  munch (Wbt L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wbt L) m0 T fcT dlT NT -> dl_As L + 212 <= T /\ T + 4 * NT <= dl_As L + 2748 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  evt asegs (scA1_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 F fc m0)
      (MS (scAR1 L mx mn count nextlen (T + 4 * n + 6) prevlen (mc + 1 - n) x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30) F (wz SC1_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY.
  intros until m. intros ARR LNB MI MU WM AM RDT TIN RNT HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl. unfold SC1_HEAD.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (avct_zlength b bdl 39
    ltac:(lia)) as LCT.
  assert (RT1 : 0 < T) by lia. assert (RT2 : T + 4 * NT < 2^62) by lia.
  pose proof (HLEN n ltac:(lia)) as Rcl. rewrite <- Enl in Rcl.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  destruct (RDT m MU WM MI (n + 1) ltac:(lia)) as [_ RDl].
  replace (T + 4 * (n + 1) + 2) with (T + 4 * n + 6) in RDl by lia.
  destruct ((count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1))) eqn:CND.
  -
    apply andb_true_iff in CND. destruct CND as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    unfold scAR1. ck3. zstep. sl. zs2. rewrite (zx16_small (arr_get dlT (n + 1))) by lia. zs2.
    zstep. br_false. zstep. br_true. zstep.
    sc_close T mc n MU WM ARR ltac:(intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; decide_bools; reflexivity).
  -
    unfold scAR1. ck3. zstep. sl. zs2. rewrite (zx16_small (arr_get dlT (n + 1))) by lia. zs2.
    zstep. br_cases K1; [| zstep; br_cases_s K2; [exfalso; apply andb_false_iff in CND; destruct CND as [C|C]; [apply Z.ltb_ge in C; lia| apply Z.eqb_neq in C; lia]|]].
    all: eapply (scA1_upd s1 t T NT mc n dlT bdl b prevlen nextlen count mx mn m0); eassumption.
Qed.

Definition scA1_loop_post (L : dlay) (s1 : deflate_state) (T mc : Z) (bdl : arr) (R : deflate_state)
    (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists mx mn cnt nl ptr pl x28 x30 b' m',
    ms' = MS (scAR1 L mx mn cnt nl ptr pl 0 x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30) F (wz SC1_EXIT) fc None m' (seg_rom asegs)
    /\ munch (Wbt L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39 /\ R = set_bl_tree_fc s1 b'.

Lemma scA1_loop : forall (f : nat) (s1 : deflate_state) (t : tree_id) (T NT mc : Z) (fcT dlT bdl : arr) (R : deflate_state) (m0 : mem)
    (n : Z) (b : arr) (prevlen nextlen count mx mn : Z)
    (x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv asegs m ->
  munch (Wbt L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wbt L) m0 T fcT dlT NT -> dl_As L + 212 <= T /\ T + 4 * NT <= dl_As L + 2748 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  mc + 1 - n <= Z.of_nat (S f) ->
  R = scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn ->
  evt asegs (scA1_loop_post L s1 T mc bdl R x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 F fc m0)
      (MS (scAR1 L mx mn count nextlen (T + 4 * n + 6) prevlen (mc + 1 - n) x1 sp gp tp x8 x9 x18 x19 x20 x21 x24 x25 x26 x27 x28 x30) F (wz SC1_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY.
  induction f as [|f IH]; intros until m; intros ARR LNB MI MU WM AM RDT TIN RNT HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl FUEL ER.
  - eapply evt_cut; [eapply (scA1_iter s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn m0); eassumption|].
    intros ms' (y28 & y30 & b' & prevlen' & count' & mx' & mn' & pcx & m' & -> & MU' & WM' & MI' & ARR' & LNB' & STEP & Rc' & Rmx' & Rmn' & Rpl' & EX).
    rewrite STEP in ER. destruct EX as [[-> X]|[-> X]]; [exfalso; lia|].
    rewrite scan_loop_0 in ER.
    apply evt_done. unfold scA1_loop_post. replace (mc - n) with 0 by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ARR'|]. split; [exact LNB'| exact ER].
  - eapply evt_cut; [eapply (scA1_iter s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn m0); eassumption|].
    intros ms' (y28 & y30 & b' & prevlen' & count' & mx' & mn' & pcx & m' & -> & MU' & WM' & MI' & ARR' & LNB' & STEP & Rc' & Rmx' & Rmn' & Rpl' & EX).
    rewrite STEP in ER. destruct EX as [[-> X]|[-> X]].
    + replace (mc - n) with (mc + 1 - (n + 1)) by lia.
      eapply (IH s1 t T NT mc fcT dlT bdl R m0 (n + 1)); try eassumption; try lia; reflexivity.
    + rewrite scan_loop_out in ER by lia.
      apply evt_done. unfold scA1_loop_post. replace (mc - n) with 0 by lia. do 10 eexists.
      split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ARR'|]. split; [exact LNB'| exact ER].
Qed.
End SC.

