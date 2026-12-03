(* W5BD clone (                         ,                       ): W5BR/G/Z_trscA1.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Z_trscA1.v md5                                  *)
(* w5b-carry P4 (          ): W5B/BOBB/Z_trscA1.v from live:BOBB/Z_trscA1.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 5476dda9d5b2304d664ff275369d5695 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ScanModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Definition SC_TRAP : Z := 0x9df14.
Definition SC_CONT : Z := 0x9dcf0.
Definition SC_LATCH : Z := 0x9dcf4.
Definition SC_BODY : Z := 0x9dd00.
Definition SC_UPD : Z := 0x9dd54.
Definition SC_EXIT : Z := 0x9dee0.

Lemma le2_add_sx16 : forall v c, le2 (wz (bv_unsigned (sx16 (wz v)) + c)) = le2 (wz (wrap16 (v + c))).
Proof.
  intros v c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite <- Z.add_mod_idemp_l by lia. rewrite lo16_sx16, lo16_unsigned_wz. rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

Lemma le2_add_sw16m : forall a c, le2 (wz (bv_swrap 16 (a mod 18446744073709551616) + c)) = le2 (wz (wrap16 (a + c))).
Proof.
  intros a c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 (a mod 18446744073709551616) 16) by (cbn; lia). rewrite lo16_mod64. rewrite <- Z.add_mod by lia. reflexivity.
Qed.
Lemma le2_add_sw16 : forall a c, le2 (wz (bv_swrap 16 a + c)) = le2 (wz (wrap16 (a + c))).
Proof.
  intros a c. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem.
  rewrite Z.add_mod by lia. rewrite (swrap_mod 16 a 16) by (cbn; lia). rewrite <- Z.add_mod by lia. reflexivity.
Qed.
Ltac le2eq := first [ apply le2_add_sw16m | apply le2_add_sw16 | apply le2_add_sx16 ].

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

Definition bsR (L : dlay) (T mc mx mn count prevlen n nextlen : Z) (ra sp gp tp x15 x20 x25 s10 s11 : word) :=
  mkR ra sp gp tp (wz n) (wz 0) (wz 39) (wz (-65)) (wz (dl_As L + 2748)) (wz (dl_As L + 2812)) (wz T) (wz mc) (wz (dl_As L + 2820)) (wz (dl_As L + 2816))
      x15 (wz SHB) (wz nextlen) (wz (ONES - (dl_As L + 2748))) (wz 38) x20 (wz mx) (wz prevlen) (wz mn) (wz count) x25 s10 s11 (wz 4) (wz 9) (wz (-69)) (wz (-73)).

Notation Wbt L := [(dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition sc_iter_post (L : dlay) (s1 : deflate_state) (t : tree_id) (T mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x15 x20 x25 b' prevlen' count' mx' mn' pcx m',
    ms' = MS (bsR L T mc mx' mn' count' prevlen' (n + 1) (arr_get dlT (n + 1)) ra sp gp tp x15 x20 x25 s10 s11)
             F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (Wbt L) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ (forall f, scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn
                  = scan_tree_loop f (set_bl_tree_fc s1 b') t mc (n + 1) prevlen' (arr_get dlT (n + 1)) count' mx' mn')
    /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4) /\ -1 <= prevlen' <= 15
    /\ ((pcx = SC_BODY /\ n + 1 <= mc) \/ (pcx = SC_EXIT /\ n = mc)).

Ltac sc_close MU WM ARR MOD :=
  let KE := fresh "KE" in
  zs2; zs2; zstep; br_cases KE;
  (apply evt_done; unfold sc_iter_post, bsR; exn_10;
   split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
   split; [exact ARR|]; split; [rewrite ?arr_len_set; assumption|]; split; [MOD|];
   split; [destr_ifs; lia|]; split; [destr_ifs; auto|]; split; [destr_ifs; auto|]; split; [lia|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).

Ltac sc_mod HL CND :=
  intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; rewrite CND; unfold tree_counts, st_upd, REP_3_6, REPZ_3_10, REPZ_11_138; decide_bools; rewrite ?andb_false_r, ?andb_true_r; decide_bools; destr_ifs; reflexivity.

Ltac bl_rd ARR b bdl k RD :=
  lazymatch type of ARR with u8arr _ ?mc (dl_As ?L + 2748) _ =>
    pose proof (u16arr_read bosegs mc (dl_As L + 2748) (avct b bdl 39) (2 * k) _ (wa (dl_As L + 2748 + 2 * (2 * k))) ARR (avct_nth_fc b bdl 39 k ltac:(lia)) ltac:(lia) eq_refl) as RD end.

Section SC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma sc_upd : forall (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp x15 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv bosegs m ->
  (forall m', munch (Wbt L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  0 < T -> T + 4 * NT < 2^62 -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get dlT n -> 0 <= nextlen <= 15 ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1)) = false ->
  evt bosegs (sc_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s10 s11 F fc m)
      (MS (bsR L T mc mx mn count prevlen (n + 1) (arr_get dlT (n + 1)) ra sp gp tp x15 (wz nextlen) (wz (count + 1)) s10 s11)
          F (wz SC_UPD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR LNB MI AM RT1 RT2 RNT HL HDL Rn Enl Rcl Rc Rmx Rmn Rpl CND. unfold bsR, SC_UPD.
  pose proof (munch_refl (Wbt L) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (avct_zlength b bdl 39 ltac:(lia)) as LCT.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  assert (CND' : mx <= count + 1 \/ nextlen <> arr_get dlT (n + 1)).
  { apply andb_false_iff in CND. destruct CND as [C|C]; [left; apply Z.ltb_ge in C; lia| right; apply Z.eqb_neq in C; exact C]. }
  zstep. br_cases K1.
  -
    zstep. br_cases_s K2.
    +
      zstep. br_cases K3.
      *
        ustep SC_TRAP. ustep SC_TRAP. ck3. sl.
        bl_rd ARR b bdl 18 RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 18 (wrap16 (arr_get b 18 + 1)) ltac:(le2eq).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close MU WM ARR ltac:(sc_mod HL CND). }
        { do 3 zs2. sc_close MU WM ARR ltac:(sc_mod HL CND). }
      *
        ustep SC_TRAP. ustep SC_TRAP. ck3. sl.
        bl_rd ARR b bdl 17 RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 17 (wrap16 (arr_get b 17 + 1)) ltac:(le2eq).
        zs2. zstep. br_cases K4.
        { do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close MU WM ARR ltac:(sc_mod HL CND). }
        { zs2. do 3 zs2. sc_close MU WM ARR ltac:(sc_mod HL CND). }
    +
      zstep. br_cases_s K3.
      *
        ustep SC_TRAP. ustep SC_TRAP. zs2. shl_norm. ustep SC_TRAP. zs2. reg_as (dl_As L + 2748 + nextlen * 4) (dl_As L + 2748 + 2 * (2 * nextlen)).
        ck3. sl.
        bl_rd ARR b bdl nextlen RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + 1)) ltac:(le2eq).
        set (b1 := arr_set b nextlen (wrap16 (arr_get b nextlen + 1))) in *.
        ustep SC_TRAP. ck3. sl.
        bl_rd ARR b1 bdl 16 RD1.
        zs2. zs2.
        ct_store_fc ARR b1 bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b1 16 + 1)) ltac:(le2eq).
        zs2. zstep. br_cases K4.
        { do 3 zs2. subst b1. sc_close MU WM ARR ltac:(sc_mod HL CND). }
        { do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. subst b1. sc_close MU WM ARR ltac:(sc_mod HL CND). }
      *
        zstep. br_true. ustep SC_TRAP. ck3. sl.
        bl_rd ARR b bdl 16 RD.
        zs2. zs2.
        ct_store_fc ARR b bdl 39 (dl_As L + 2748) 16 (wrap16 (arr_get b 16 + 1)) ltac:(le2eq).
        zs2. zstep. br_cases K4.
        { do 3 zs2. sc_close MU WM ARR ltac:(sc_mod HL CND). }
        { do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close MU WM ARR ltac:(sc_mod HL CND). }
  -
    ustep SC_TRAP. ustep SC_TRAP. zs2. shl_norm. ustep SC_TRAP. zs2. reg_as (dl_As L + 2748 + nextlen * 4) (dl_As L + 2748 + 2 * (2 * nextlen)).
    ck3. sl.
    bl_rd ARR b bdl nextlen RD.
    zs2. zs2.
    ct_store_fc ARR b bdl 39 (dl_As L + 2748) nextlen (wrap16 (arr_get b nextlen + (count + 1))) ltac:(le2eq).
    zs2. zstep. br_cases K4.
    + do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. sc_close MU WM ARR ltac:(sc_mod HL CND).
    + zs2. do 3 zs2. sc_close MU WM ARR ltac:(sc_mod HL CND).
Qed.

Lemma sc_iter : forall (s1 : deflate_state) (t : tree_id) (T NT mc n : Z) (fcT dlT bdl : arr) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp x15 x20 x25 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv bosegs m ->
  (forall m', munch (Wbt L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  ct_readable (Wbt L) m T fcT dlT NT -> dl_As L + 212 <= T -> T + 4 * NT <= dl_As L + 2748 -> mc + 1 < NT -> NT < 2^31 ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  evt bosegs (sc_iter_post L s1 t T mc n dlT bdl b prevlen nextlen count mx mn ra sp gp tp s10 s11 F fc m)
      (MS (bsR L T mc mx mn count prevlen n nextlen ra sp gp tp x15 x20 x25 s10 s11) F (wz SC_BODY) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR LNB MI AM RDT RT1 RT2 RNT RN31 HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl.
  pose proof (HLEN n ltac:(lia)) as Rcl. rewrite <- Enl in Rcl.
  pose proof (HDL (n + 1) ltac:(lia)) as Rnl'.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (n + 1) ltac:(lia)) as [_ RDl].
  pose proof (munch_refl (Wbt L) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold bsR, SC_BODY.
  do 3 (ustep SC_TRAP). ustep SC_TRAP. shl_norm. do 8 (ustep SC_TRAP).
  zstep. reg_as ((n + 1) * 4 + T + 2) (T + 4 * (n + 1) + 2). ck3. sl.
  zs2. rewrite (zx16_small (arr_get dlT (n + 1))) by lia. zs2.
  destruct ((count + 1 <? mx) && (nextlen =? arr_get dlT (n + 1))) eqn:CND.
  -
    apply andb_true_iff in CND. destruct CND as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    zstep. br_false. zstep. br_true. zs2.
    sc_close MU WM ARR ltac:(intros f0; rewrite scan_loop_S; cbv zeta; rewrite !HL; decide_bools; reflexivity).
  -
    zstep. br_cases K1; [| zstep; br_cases_s K2; [exfalso; apply andb_false_iff in CND; destruct CND as [C|C]; [apply Z.ltb_ge in C; lia| apply Z.eqb_neq in C; lia]|]].
    all: eapply (sc_upd s1 t T NT mc n dlT bdl b prevlen nextlen count mx mn); try eassumption; lia.
Qed.

Definition sc_loop_post (L : dlay) (s1 : deflate_state) (T mc : Z) (bdl : arr) (R : deflate_state)
    (ra sp gp tp s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists mx mn count prevlen n nextlen x15 x20 x25 b' m',
    ms' = MS (bsR L T mc mx mn count prevlen n nextlen ra sp gp tp x15 x20 x25 s10 s11) F (wz SC_EXIT) fc None m' (seg_rom bosegs)
    /\ munch (Wbt L) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39 /\ R = set_bl_tree_fc s1 b'.

Lemma sc_loop : forall (f : nat) (s1 : deflate_state) (t : tree_id) (T NT mc : Z) (fcT dlT bdl : arr) (R : deflate_state) (m0 : mem)
    (n : Z) (b : arr) (prevlen nextlen count mx mn : Z)
    (ra sp gp tp x15 x20 x25 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 -> mem_inv bosegs m ->
  munch (Wbt L) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wbt L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wbt L) m0 T fcT dlT NT -> dl_As L + 212 <= T -> T + 4 * NT <= dl_As L + 2748 -> mc + 1 < NT -> NT < 2^31 ->
  (forall i, Len s1 t i = arr_get dlT i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  0 <= n <= mc -> nextlen = arr_get dlT n ->
  0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  mc + 1 - n <= Z.of_nat (S f) ->
  R = scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc n prevlen nextlen count mx mn ->
  evt bosegs (sc_loop_post L s1 T mc bdl R ra sp gp tp s10 s11 F fc m0)
      (MS (bsR L T mc mx mn count prevlen n nextlen ra sp gp tp x15 x20 x25 s10 s11) F (wz SC_BODY) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR LNB MI MU WM AM RDT RT1 RT2 RNT RN31 HL HDL HLEN Rn Enl Rc Rmx Rmn Rpl FUEL ER.
  - call (sc_iter s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact (AM_shift0 RT Σ _ _ _ _ (bt_sub_fp_refl _) MU WM AM). }
    1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact RN31. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    rewrite scan_loop_0 in ER.
    apply evt_done. unfold sc_loop_post. exn_11.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
  - call (sc_iter s1 t T NT mc n fcT dlT bdl b prevlen nextlen count mx mn).
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ exact MI. } 1:{ exact (AM_shift0 RT Σ _ _ _ _ (bt_sub_fp_refl _) MU WM AM). }
    1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; exact Hxx]. }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RNT. } 1:{ exact RN31. } 1:{ exact HL. } 1:{ exact HDL. } 1:{ exact HLEN. } 1:{ exact Rn. } 1:{ exact Enl. }
    1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. }
    match goal with E : forall f : nat, scan_tree_loop (S f) _ _ _ _ _ _ _ _ _ = _ |- _ => rewrite E in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
    + eapply (IH s1 t T NT mc fcT dlT bdl R m0 (n + 1)); try eassumption; try lia; reflexivity.
    + rewrite scan_loop_out in ER by lia.
      apply evt_done. unfold sc_loop_post. exn_11.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER].
Qed.

Definition ZB_SCAN_TREE : Z := 0x9dbf0.
Definition ZB_SC_STACK : Z := 96.

Lemma guard_dl_facts : forall (dl : arr) N mc, arr_len dl = N -> 0 <= mc -> mc + 1 < N ->
  (forall i, 0 <= i < N -> 0 <= arr_get dl i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dl i <= 15) ->
  (forall i, 0 <= i < N -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i < 65536)
  /\ (forall i, 0 <= i <= mc -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i <= 15)
  /\ arr_get (arr_set dl (mc + 1) (wrap16 65535)) 0 = arr_get dl 0.
Proof.
  intros dl N mc LN H0 H1 HA HB.
  assert (G : forall i, arr_get (arr_set dl (mc + 1) (wrap16 65535)) i = if mc + 1 =? i then 65535 else arr_get dl i).
  { intros i. rewrite arr_get_set. unfold arr_inb. rewrite LN. destruct (Z.eqb_spec (mc + 1) i); cbn [andb]; [|reflexivity].
    rewrite (proj2 (Z.leb_le 0 (mc + 1))), (proj2 (Z.ltb_lt (mc + 1) N)) by lia. reflexivity. }
  split; [|split].
  - intros i Hi. rewrite G. destruct (mc + 1 =? i); [lia| apply HA; lia].
  - intros i Hi. rewrite G. destruct (Z.eqb_spec (mc + 1) i); [lia| apply HB; lia].
  - rewrite G. destruct (Z.eqb_spec (mc + 1) 0); [lia| reflexivity].
Qed.

Notation Wsb lo sp T NT L := [(lo%Z, bv_unsigned sp); (T%Z, (T + 4 * NT)%Z); (dl_As L + 2748, dl_As L + 2904)] (only parsing).

Definition scan_tree_body_post (L : dlay) (T NT mc : Z) (fcT dlT bdl : arr) (s1 : deflate_state) (t : tree_id) (b : arr) (lo : Z)
    (ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ munch (Wsb lo sp T NT L) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ stk bosegs m' lo (bv_unsigned sp)
    /\ u8arr bosegs m' T (u16s (avct fcT (arr_set dlT (mc + 1) (wrap16 65535)) NT))
    /\ u8arr bosegs m' (dl_As L + 2748) (u16s (avct b' bdl 39)) /\ arr_len b' = 39
    /\ scan_tree_loop (Z.to_nat (mc + 1)) (set_bl_tree_fc s1 b) t mc 0 (-1) (arr_get dlT 0) 0
         (if arr_get dlT 0 =? 0 then 138 else 7) (if arr_get dlT 0 =? 0 then 3 else 4) = set_bl_tree_fc s1 b'.

Lemma scan_tree_bodyA : forall (T NT mc : Z) (fcT dlT bdl : arr) (s1 : deflate_state) (t : tree_id) (b : arr) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct fcT dlT NT)) -> arr_len dlT = NT ->
  u8arr bosegs m (dl_As L + 2748) (u16s (avct b bdl 39)) -> arr_len b = 39 ->
  mem_inv bosegs m -> client_consts m ->
  stk bosegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ZB_SC_STACK -> bv_unsigned sp + 16 <= USTACK_TOP -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (forall m', munch (Wsb lo sp T NT L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * NT <= dl_As L + 2748 ->
  0 <= mc -> mc + 1 < NT ->
  (forall i, Len s1 t i = arr_get (arr_set dlT (mc + 1) (wrap16 65535)) i) ->
  (forall i, 0 <= i < NT -> 0 <= arr_get dlT i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dlT i <= 15) ->
  a0 = wz (dl_As L) -> a1 = wz T -> a2 = wz mc ->
  evt bosegs (scan_tree_body_post L T NT mc fcT dlT bdl s1 t b lo ra sp gp tp s0 s1r s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1r a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZB_SCAN_TREE) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ART LNT ARR LNB MI CC STK LO TOP LOW AM AL4 RTlo RThi Rmc RmcN HL HDL HLEN -> -> ->. unfold ZB_SCAN_TREE, ZB_SC_STACK in *.
  pose proof (munch_refl (Wsb lo sp T NT L) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_live_range RT AF Σ m _ _ (AM m MU WM) INs) as (Ps & Bs & Ks). pose proof (af_sp0_range RT AF Σ m (AM m MU WM)) as SPR.
  unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (avct_zlength fcT dlT NT ltac:(lia)) as LCT. pose proof (avct_zlength b bdl 39 ltac:(lia)) as LCB.
  destruct (guard_dl_facts dlT NT mc LNT Rmc RmcN HDL HLEN) as (HDL' & HLEN' & E0).
  pose proof (HDL 0 ltac:(lia)) as Rnl.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; lia).
  assert (SUBb : sub_fp (Wbt L) (Wsb lo sp T NT L)) by sub_fp_tac.
  carve_frame 96%nat STK.

  do 12 zstep. do 2 (ustep SC_TRAP).
  zstep. zstep. clear G1. zstep. clear G2.
  zstep. ck3. sl.
  pose proof (u16arr_read bosegs _ T (avct fcT dlT NT) (2 * 0 + 1) _ (wa (T + 2)) ART (avct_nth_dl _ _ NT 0 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD.
  set (nl := arr_get dlT 0) in *.
  zs2. rewrite (zx16_small nl) by lia.
  set (dlT' := arr_set dlT (mc + 1) (wrap16 65535)) in *.
  destruct (Z.to_nat (mc + 1)) as [|f] eqn:Ef; [lia|].
  zstep. br_cases K0.
  -
    zs2.
    do 2 (ustep SC_TRAP). ustep SC_TRAP. shl_norm. do 7 (ustep SC_TRAP).
    zstep. reg_as ((mc + 1) * 4 + T + 2) (T + 4 * (mc + 1) + 2). ck3. sl. zstep.
    ct_store_dl ART fcT dlT NT T (mc + 1) (wrap16 65535) ltac:(apply le2_wz_mod; vm_compute; reflexivity).
    zstep. br_false.
    do 4 zs2. zs2. al8 (dl_As L). do 6 zs2. zs2. reg_as (dl_As L + 2047 + 765) (dl_As L + 2812). zs2. zs2. reg_as (dl_As L + 2047 + 701) (dl_As L + 2748).
    zs2. rewrite zb_lxor_ones by lia. zs2. reg_as (dl_As L + 2812 + 8) (dl_As L + 2820). zs2. reg_as (dl_As L + 2812 + 4) (dl_As L + 2816). zs2. zs2.
    replace (0 <? nl) with false by (symmetry; apply Z.ltb_ge; lia). change (bv_swrap 32 (Z.b2z false + 3)) with 3.
    remember (scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc 0 (-1) nl 0 138 3) as R eqn:ER.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mK _) =>
      pose proof (ct_readable_rw (Wbt L) mK T fcT dlT' NT NT ART ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia)) as RDT;
      lazymatch goal with MUK : munch _ m mK, WMK : wmono bosegs m mK |- _ =>
      call (sc_loop f s1 t T NT mc fcT dlT' bdl R mK 0 b (-1) nl 0 138 3) end end.
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ lazymatch goal with MUK : munch _ m ?mK, WMK : wmono bosegs m ?mK |- _ => exact (AM_shift0 RT Σ _ _ _ _ SUBb MUK WMK AM) end. }
    1:{ exact RDT. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact HL. } 1:{ exact HDL'. } 1:{ exact HLEN'. } 1:{ lia. } 1:{ symmetry; exact E0. }
    1:{ lia. } 1:{ auto. } 1:{ auto. } 1:{ lia. } 1:{ lia. } 1:{ exact ER. }
    unfold bsR. do 11 zstep. zstep. zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold scan_tree_body_post. exn_17.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [exact ART|]. split; [eassumption|]. split; [assumption|].
    fold nl. rewrite (proj2 (Z.eqb_eq nl 0) K0). rewrite Ef, <- ER. assumption.
  -
    zs2. zs2.
    do 2 (ustep SC_TRAP). ustep SC_TRAP. shl_norm. do 7 (ustep SC_TRAP).
    zstep. reg_as ((mc + 1) * 4 + T + 2) (T + 4 * (mc + 1) + 2). ck3. sl. zstep.
    ct_store_dl ART fcT dlT NT T (mc + 1) (wrap16 65535) ltac:(apply le2_wz_mod; vm_compute; reflexivity).
    zstep. br_false.
    do 4 zs2. zs2. al8 (dl_As L). do 6 zs2. zs2. reg_as (dl_As L + 2047 + 765) (dl_As L + 2812). zs2. zs2. reg_as (dl_As L + 2047 + 701) (dl_As L + 2748).
    zs2. rewrite zb_lxor_ones by lia. zs2. reg_as (dl_As L + 2812 + 8) (dl_As L + 2820). zs2. reg_as (dl_As L + 2812 + 4) (dl_As L + 2816). zs2. zs2.
    replace (0 <? nl) with true by (symmetry; apply Z.ltb_lt; lia). change (bv_swrap 32 (Z.b2z true + 3)) with 4.
    remember (scan_tree_loop (S f) (set_bl_tree_fc s1 b) t mc 0 (-1) nl 0 7 4) as R eqn:ER.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mK _) =>
      pose proof (ct_readable_rw (Wbt L) mK T fcT dlT' NT NT ART ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; lia)) as RDT;
      call (sc_loop f s1 t T NT mc fcT dlT' bdl R mK 0 b (-1) nl 0 7 4) end.
    1:{ exact ARR. } 1:{ exact LNB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
    1:{ lazymatch goal with MUK : munch _ m ?mK, WMK : wmono bosegs m ?mK |- _ => exact (AM_shift0 RT Σ _ _ _ _ SUBb MUK WMK AM) end. }
    1:{ exact RDT. }
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact HL. } 1:{ exact HDL'. } 1:{ exact HLEN'. } 1:{ lia. } 1:{ symmetry; exact E0. }
    1:{ lia. } 1:{ auto. } 1:{ auto. } 1:{ lia. } 1:{ lia. } 1:{ exact ER. }
    unfold bsR. do 11 zstep. zstep. zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold scan_tree_body_post. exn_17.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [exact ART|]. split; [eassumption|]. split; [assumption|].
    fold nl. rewrite (proj2 (Z.eqb_neq nl 0) K0). rewrite Ef, <- ER. assumption.
Qed.
End SC.
