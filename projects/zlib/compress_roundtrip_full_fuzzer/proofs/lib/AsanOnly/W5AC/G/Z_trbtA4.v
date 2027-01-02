(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA4.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA4.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 28a7d02f13cb90222fbd7550e018196f *)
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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree3 ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA3.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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

Local Notation wz := (Z_to_bv 64).

Definition BT_L3 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x39c)%Z).
Definition BT_L3X : Z := (symaddr (Symbols.Asan.s_build_tree + 0x68c)%Z).

Definition al3R (L : dlay) (T n : Z) (x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 : word) (gp tp : word) :=
  mkR x1 sp gp tp (wz 1) x6 x7 x8 x9 (wz n) (wz (dl_As L + 5300)) (wz (dl_As L + 5308)) x13 x14 x15 x16 x17
      (wz T) x19 x20 x21 x22 x23 x24 x25 (wz SHB) (wz (dl_As L + 3008)) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) x29 x30 x31.

Lemma pqdownheap_flat : forall s t FC DL HP HL HM DP BC OL SL MC k,
  pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k
  = heap_set (fst (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP k) k (k * 2)))
             (snd (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP k) k (k * 2))) (arr_get HP k).
Proof.
  intros. unfold pqdownheap. rewrite bt_heap_get. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  destruct (pqdownheap_loop 32 _ t (arr_get HP k) k (k * 2)); reflexivity.
Qed.
Lemma loop3_S : forall f X t n, 1 <= n -> build_tree_loop3 (S f) X t n = build_tree_loop3 f (pqdownheap X t n) t (n - 1).
Proof. intros. cbn [build_tree_loop3]. rewrite (proj2 (Z.leb_le 1 n)) by lia. reflexivity. Qed.

Definition l3A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM n1 : Z) (FC DL DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state)
    (x1 sp x8 x9 x17 x20 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x13 x14 x15 x16 x19 x21 x22 x23 x31 HP' pcx m',
    ms' = MS (al3R L T n1 x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wpq L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = build_tree_loop3 f (bt_upd s t FC DL HP' HL HM DP BC OL SL MC) t n1
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N)
    /\ ((pcx = BT_L3 /\ 1 <= n1) \/ (pcx = BT_L3X /\ n1 = 0)).

Section BT3.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Ltac l3_closeA HPA DPA GC ER LHP PQ Rv SIDE :=
  apply evt_done; unfold l3A_post, al3R, BT_L3, BT_L3X; do 14 eexists;
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact HPA|]; split; [eassumption|]; split; [eassumption|];
  split; [exact ER|]; split; [rewrite arr_len_set; exact LHP|]; split;
  [ let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi;
    match goal with |- 0 <= arr_get (arr_set _ ?k _) i < _ => destruct (Z.eq_dec k i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rv| rewrite arr_get_set_other by exact NE; apply PQ; exact Hi] end
  | SIDE; split; [reflexivity| lia] ].

Lemma al3_trip : forall (s : deflate_state) (t : tree_id) (T N HL HM n : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (Wpq L) m0 T FC DL N -> mem_inv asegs m -> munch (Wpq L) m0 m -> wmono asegs m0 m ->
  (forall m', munch (Wpq L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= n <= HL -> HL < 573 ->
  R = build_tree_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t n ->
  evt asegs (l3A_post L s t T N HL HM (n - 1) FC DL DP BC OL SL MC f R x1 sp x8 x9 x17 x20 x24 x25 x29 x30 gp tp F fc m0)
      (MS (al3R L T n x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp) F (wz BT_L3) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros HPA DPA GC RDT MI MU WM AM RT1 RT2 RN LHP PQ RFC RDP Rn RHL ER.
  rewrite loop3_S, pqdownheap_flat in ER by lia.
  pose proof (PQ n ltac:(lia)) as Rv. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (u32arr_read asegs m _ (av32 HP 573) n _ (wa (dl_As L + 3008 + n * 4)) HPA (av32_nth HP 573 n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn.
  unfold al3R, BT_L3. zstep. zstep. shl_norm. zstep. ck3. sl.
  zstep. zs2. sl. zs2. zstep. shl_norm. strip32. zstep.
  zstep. br_cases K.
  -
    rewrite pq_out in ER by (rewrite bt_heap_len; lia). cbn [fst snd] in ER. rewrite bt_heap_set in ER.
    unfold PQ1_EXIT. zs2. zstep. shl_norm. zstep. ck3. sl.
    h32_store HPA HP 573 (dl_As L + 3008) n (arr_get HP n) ltac:(reflexivity).
    zstep. reg_as (n + -1) (n - 1).
    zstep. br_cases K2; [|zstep].
    + l3_closeA HPA DPA GC ER LHP PQ Rv ltac:(left).
    + l3_closeA HPA DPA GC ER LHP PQ Rv ltac:(right).
  -
    zstep. zstep. shl_norm. zstep. zstep.
    callA (apq1_loop RT AF Σ L LAY INs 32 s t T N HL HM (arr_get HP n) n FC DL DP BC OL SL MC
            (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP n) n (n * 2)) m0 HP n (n * 2) n n).
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. }
    1:{ eassumption. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact Rv. }
    1:{ unfold fuel_ok. change (2 ^ Z.of_nat 32) with 4294967296. lia. } 1:{ reflexivity. }
    clear MU WM MI HPA RDn.
    match goal with E : pqdownheap_loop _ _ _ _ _ _ = (bt_upd _ _ _ _ ?hp _ _ _ _ _ _ _, ?kk), H : u32arr asegs ?mm _ (av32 ?hp 573), HD : u8arr asegs ?mm _ (av8 DP 573),
                     HL' : arr_len ?hp = 573, HQ : forall i, 1 <= i <= HL -> 0 <= arr_get ?hp i < N |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      rewrite E in ER; cbn [fst snd] in ER; rewrite bt_heap_set in ER;
      rename H into HPB; rename HD into DPB; rename HL' into LHPB; rename HQ into PQB; pose proof (av32_zlength hp 573 ltac:(lia)) as L32b; set (HPb := hp) in *; set (kf := kk) in * end.
    unfold apqR1, PQ1_EXIT. zs2. zstep. shl_norm. zstep. ck3. sl.
    h32_store HPB HPb 573 (dl_As L + 3008) kf (arr_get HP n) ltac:(reflexivity).
    zstep. reg_as (n + -1) (n - 1).
    zstep. br_cases K2; [|zstep]; [ l3_closeA HPB DPB GC ER LHPB PQB Rv ltac:(left) | l3_closeA HPB DPB GC ER LHPB PQB Rv ltac:(right) ].
Qed.

Definition bt_loop3A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM : Z) (FC DL DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (x1 sp x8 x9 x17 x20 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x13 x14 x15 x16 x19 x21 x22 x23 x31 HP' m',
    ms' = MS (al3R L T 0 x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp) F (wz BT_L3X) fc None m' (seg_rom asegs)
    /\ munch (Wpq L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = bt_upd s t FC DL HP' HL HM DP BC OL SL MC
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N).

Lemma bt_loop3A : forall (f : nat) (s : deflate_state) (t : tree_id) (T N HL HM n : Z) (FC DL HP DP BC : arr) (OL SL MC : Z) (R : deflate_state) (m0 : mem)
    (x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (Wpq L) m0 T FC DL N -> mem_inv asegs m -> munch (Wpq L) m0 m -> wmono asegs m0 m ->
  (forall m', munch (Wpq L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  Z.of_nat (S f) = n -> n <= HL -> HL < 573 ->
  R = build_tree_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t n ->
  evt asegs (bt_loop3A_post L s t T N HL HM FC DL DP BC OL SL MC R x1 sp x8 x9 x17 x20 x24 x25 x29 x30 gp tp F fc m0)
      (MS (al3R L T n x1 sp x6 x7 x8 x9 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x29 x30 x31 gp tp) F (wz BT_L3) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros HPA DPA GC RDT MI MU WM AM RT1 RT2 RN LHP PQ RFC RDP Ef Rn RHL ER.
  - callA (al3_trip s t T N HL HM n FC DL HP DP BC OL SL MC 0%nat R m0).
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. }
    1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact ER. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    match goal with E : R = build_tree_loop3 0 _ _ _ |- _ => cbn [build_tree_loop3] in E; rename E into ER' end.
    replace (n - 1) with 0 by lia.
    apply evt_done. unfold bt_loop3A_post. do 13 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER'|]. split; assumption.
  - callA (al3_trip s t T N HL HM n FC DL HP DP BC OL SL MC (S f) R m0).
    1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact RDT. }
    1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LHP. }
    1:{ exact PQ. } 1:{ exact RFC. } 1:{ exact RDP. } 1:{ lia. } 1:{ exact RHL. } 1:{ exact ER. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    clear MU WM MI HPA.
    match goal with E : R = build_tree_loop3 (S f) _ _ _, HA : u32arr asegs ?mm _ (av32 ?hp 573), HD : u8arr asegs ?mm _ _, HG : rw_cells asegs ?mm _ _,
                     MUr : munch _ m0 ?mm, WMr : wmono asegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N HL HM (n - 1) FC DL hp DP BC OL SL MC R m0);
        [exact HA| exact HD| exact HG| exact RDT| eassumption| exact MUr| exact WMr| exact AM| exact RT1| exact RT2| exact RN| assumption| assumption| exact RFC| exact RDP
        | lia| lia| exact RHL| exact E] end.
Qed.
End BT3.
