(* SPDX-License-Identifier: MIT *)
(* The large ASan+UBSan entry walk, WRITTEN anew for this target's entry function (both
   callocs run before either result is tested). EVERY per-binary item of this text stands in ONE block below (the
   abbreviations FZ_SEGS, FZ_TP .. FZ_CS4_HI); the entry return addresses are offsets from e_fuzz. This edition differs
   from the ASan edition (A/Zl_h_fuzz.v) ONLY in that block and in the interface folder of the Require lines
   (A -> B; A/Shadow is shared). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiL ZHarnessL ZInstL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx L_libA Zlib_iface Zh_needs Zl_needs Zl_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).
Local Notation za := the_zapiL.

(* THE PER-BINARY BLOCK (large ASan+UBSan). The image's segments, then six numbers. Each number equals the interface
   constant named beside it; they are written as numerals because the proofs below use them as literals. *)
Local Notation FZ_SEGS := bsegs (only parsing).          (* Lib/ImageA: this build's loaded segments *)
Local Notation FZ_TP := 0x5fa758%Z (only parsing).      (* TP_A: the thread pointer *)
Local Notation FZ_GUARD := 0x61a798%Z (only parsing).   (* SSP_GUARD: the stack-protector guard cell *)
Local Notation FZ_CS1_LO := 0xbe320%Z (only parsing).   (* CLIENT_STATIC, first range: low *)
Local Notation FZ_CS1_HI := 0xbe520%Z (only parsing).   (* CLIENT_STATIC, first range: high *)
Local Notation FZ_CS4_LO := 0x5f9dd0%Z (only parsing).  (* CLIENT_STATIC, fourth (last) range: low *)
Local Notation FZ_CS4_HI := 0x61c038%Z (only parsing).  (* CLIENT_STATIC, fourth (last) range: high *)

(* The entry function's return addresses, as offsets from e_fuzz (the same in every build of this entry function). *)
Definition FZ_RA1 : Z := e_fuzz + 0x44.   (* after the first calloc *)
Definition FZ_RA2 : Z := e_fuzz + 0x54.   (* after the second calloc *)
Definition FZ_RA3 : Z := e_fuzz + 0x74.   (* after test_large_deflate *)
Definition FZ_RA4 : Z := e_fuzz + 0x88.   (* after test_large_inflate *)
Definition FZ_RA5 : Z := e_fuzz + 0x90.   (* after the first free *)
Definition FZ_RA6 : Z := e_fuzz + 0x98.   (* after the second free: the epilogue *)

(* The interface texts name the same return addresses by number; this lemma ties them to the ones above. *)
Lemma fz_ras_agree : ZHL_FZ_TI_RA = FZ_RA4 /\ ZHL_ALLOC_RAS = [FZ_RA1; FZ_RA2; FZ_RA5; FZ_RA6].
Proof. split; reflexivity. Qed.

(* The per-binary block agrees with the interface constants it stands for. *)
Lemma fz_block_agree : FZ_TP = TP_A /\ FZ_GUARD = SSP_GUARD /\
  exists r2 r3, CLIENT_STATIC = [(FZ_CS1_LO, FZ_CS1_HI); r2; r3; (FZ_CS4_LO, FZ_CS4_HI)].
Proof. split; [reflexivity|]. split; [reflexivity|]. do 2 eexists. reflexivity. Qed.

Lemma size_test_genL : forall k n, 0 <= n < 2^30 -> - 2^30 < k < 0 ->
  ((n + k) mod 18446744073709551616 < 18446744073709551616 + k + 1 <-> n < 1 \/ - k - 1 < n).
Proof.
  intros k n Hn Hk. destruct (Z.le_gt_cases 0 (n + k)) as [G|G].
  - rewrite Z.mod_small by lia. lia.
  - replace ((n + k) mod 18446744073709551616) with (n + k + 18446744073709551616)
      by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
Qed.

Lemma size_test_landL : forall n, 0 <= n < 2^30 ->
  (Z.land (n + -524289) 18446744073709551615 < 18446744073709027328 <-> n < 1 \/ 524288 < n).
Proof.
  intros n Hn. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.le_gt_cases 524289 n) as [G|G].
  - rewrite Z.mod_small by lia. lia.
  - replace ((n + -524289) mod 2^64) with (n + -524289 + 2^64) by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
Qed.

Definition fz_frame (m : mem) (sp : Z) (c2 c1 c0 ra : word) : Prop :=
  rw_cells FZ_SEGS m (sp + -32) [C8 c2; C8 c1; C8 c0; C8 ra].

Lemma fz_ret_walk : forall (sp : Z) (x1 gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c2 c1 c0 ra : word) F fc (m : mem) (lo : Z),
  stk FZ_SEGS m lo (sp + -32) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  fz_frame m sp c2 c1 c0 ra -> mem_inv FZ_SEGS m ->
  evt FZ_SEGS (fun ms' => ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 c0 c1 (wz 0) a1 a2 a3 a4 a5 a6 a7 c2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom FZ_SEGS)
                       /\ stk FZ_SEGS m lo sp)
    (MS (mkR x1 (wz (sp + -32)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA6) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros until lo. intros ST LO0 LO SP16 SPT FR MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0. unfold fz_frame in FR. unfold FZ_RA6, e_fuzz.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  do 6 step. release_frame FR ST sp. step.
  apply evt_done. split; [reflexivity| exact ST].
Qed.

Lemma fz_pro_walk : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (D n lo : Z) (v2 : word),
  stk FZ_SEGS m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 0 <= n < 2^26 -> mem_inv FZ_SEGS m ->
  rw_cells FZ_SEGS m ZHL_DATA_A [C8 v2] ->
  evt FZ_SEGS (fun ms' =>
      ((n < 1 \/ ZL_MAX < n) /\ exists m' b2 b3,
         ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) (wz n) b2 b3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc ra) fc None m' (seg_rom FZ_SEGS)
         /\ munch [(sp + -32, sp); (ZHL_DATA_A, ZHL_DATA_A + 8)] m m' /\ wmono FZ_SEGS m m' /\ mem_inv FZ_SEGS m' /\ stk FZ_SEGS m' lo sp)
      \/ (1 <= n <= ZL_MAX /\ exists m' b2 b3,
         ms' = MS (mkR (wz FZ_RA1) (wz (sp + -32)) gp tp t0 t1 t2 (wz (NofL n)) s1 (wz 1) (wz (NofL n)) b2 b3 a4 a5 a6 a7 s2 s3
                       s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_calloc) fc None m' (seg_rom FZ_SEGS)
         /\ munch [(sp + -32, sp); (ZHL_DATA_A, ZHL_DATA_A + 8)] m m' /\ wmono FZ_SEGS m m' /\ mem_inv FZ_SEGS m'
         /\ fz_frame m' sp s2 s1 s0 ra /\ stk FZ_SEGS m' lo (sp + -32) /\ rw_cells FZ_SEGS m' ZHL_DATA_A [C8 (wz D)]))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz D) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_fuzz) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros until v2. intros ST LO0 LO SP16 SPT HN MI DAT.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -32, sp); (ZHL_DATA_A, ZHL_DATA_A + 8)] m) as MU. pose proof (wmono_refl FZ_SEGS m) as WM.
  unfold ZHL_DATA_A in MU, DAT |- *. unfold e_fuzz, FZ_RA1, e_calloc, fz_frame.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  apply (rw_cells_split_CB FZ_SEGS _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 5 zstep. do 3 zstep. zstep.
  if_cases KSZ; zify_cond KSZ.
  - first [ apply (size_test_landL n ltac:(lia)) in KSZ
          | apply (size_test_genL (-524289) n ltac:(lia) ltac:(lia)) in KSZ ].
    do 6 zstep. release_frame FR ST sp. zstep.
    apply evt_done. left. split; [unfold ZL_MAX; lia|].
    do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - assert (SZ : 1 <= n <= 524288).
    { first [ pose proof (size_test_landL n ltac:(lia)) as [_ STT]
            | pose proof (size_test_genL (-524289) n ltac:(lia) ltac:(lia)) as [_ STT] ].
      destruct (Z.lt_ge_cases n 1) as [X|X]; [exfalso; pose proof (STT (or_introl X)); lia|].
      destruct (Z.lt_ge_cases 524288 n) as [Y|Y]; [exfalso; pose proof (STT (or_intror Y)); lia| lia]. }
    do 5 zstep. do 3 zstep.
    replace (n ≪ 1 + n + 100) with (NofL n) by (unfold NofL; rewrite Z.shiftl_mul_pow2 by lia; lia).
    apply evt_done. right. split; [unfold ZL_MAX; lia|].
    do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact FR|]. split; [exact ST| exact DAT].
Qed.

Lemma fz_w2 : forall (sp : Z) (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (N p1 : Z),
  evt FZ_SEGS (fun ms' => ms' = MS (mkR (wz FZ_RA2) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz 1) (wz N) a2 a3 a4 a5 a6 a7 s2 s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_calloc) fc None m (seg_rom FZ_SEGS))
    (MS (mkR (wz FZ_RA1) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) s1 (wz p1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA1) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros. unfold FZ_RA1, FZ_RA2, e_fuzz, e_calloc.
  do 4 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w3 : forall (sp : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (N p1 p2 : Z),
  0 < p1 < 2^64 -> 0 < p2 < 2^64 ->
  evt FZ_SEGS (fun ms' => ms' = MS (mkR (wz FZ_RA3) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz p1) (wz N) (wz p2) (wz N) a4 a5 a6 a7 (wz p2) s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_test_large_deflate) fc None m (seg_rom FZ_SEGS))
    (MS (mkR (wz FZ_RA2) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz p2) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA2) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros until p2. intros P1 P2. unfold FZ_RA2, FZ_RA3, e_fuzz, e_test_large_deflate.
  zstep. zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; rewrite ?Z.mod_small in K1 by lia; lia|].
  zstep. if_cases K2; zify_cond K2; [exfalso; rewrite ?unsigned_lit in K2 by lia; rewrite ?Z.mod_small in K2 by lia; lia|].
  do 5 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w4 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (N p1 p2 : Z),
  evt FZ_SEGS (fun ms' => ms' = MS (mkR (wz FZ_RA4) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz p1) (wz N) (wz p2) (wz N) a4 a5 a6 a7 (wz p2) s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_test_large_inflate) fc None m (seg_rom FZ_SEGS))
    (MS (mkR (wz FZ_RA3) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) a0 a1 a2 a3 a4 a5 a6 a7 (wz p2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA3) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros. unfold FZ_RA3, FZ_RA4, e_fuzz, e_test_large_inflate.
  do 5 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w5 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (N p1 p2 : Z),
  evt FZ_SEGS (fun ms' => ms' = MS (mkR (wz FZ_RA5) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz p1) a1 a2 a3 a4 a5 a6 a7 (wz p2) s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_free) fc None m (seg_rom FZ_SEGS))
    (MS (mkR (wz FZ_RA4) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) a0 a1 a2 a3 a4 a5 a6 a7 (wz p2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA4) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros. unfold FZ_RA4, FZ_RA5, e_fuzz, e_free.
  do 2 zstep. apply evt_done. reflexivity.
Qed.

Lemma fz_w6 : forall (sp : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (N p1 p2 : Z),
  evt FZ_SEGS (fun ms' => ms' = MS (mkR (wz FZ_RA6) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) (wz p2) a1 a2 a3 a4 a5 a6 a7 (wz p2) s3
                                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz e_free) fc None m (seg_rom FZ_SEGS))
    (MS (mkR (wz FZ_RA5) (wz (sp + -32)) gp tp t0 t1 t2 (wz N) (wz p1) a0 a1 a2 a3 a4 a5 a6 a7 (wz p2) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz FZ_RA5) fc None m (seg_rom FZ_SEGS)).
Proof.
  intros. unfold FZ_RA5, FZ_RA6, e_fuzz, e_free.
  do 2 zstep. apply evt_done. reflexivity.
Qed.

Lemma to_bytes_zerosL : forall k, to_bytes (zrepeat 0 k) = repeat z8 (Z.to_nat k).
Proof. intros k. unfold to_bytes, zrepeat, z8. apply map_repeat. Qed.

Lemma live_remove_id : forall p l, (forall q k, In (q, k) l -> q <> p) -> live_remove p l = l.
Proof.
  intros p l H. unfold live_remove. induction l as [|[q k] l IH]; [reflexivity|].
  rewrite stdpp.list_basics.list.filter_cons_True.
  - f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
  - cbn [fst]. replace (q =? p) with false by (symmetry; apply Z.eqb_neq; apply (H q k); left; reflexivity). exact I.
Qed.

Lemma live_remove_mid : forall p n l1 l2, (forall q k, In (q, k) (l1 ++ l2) -> q <> p) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  intros p n l1 l2 H. unfold live_remove. induction l1 as [|[q k] l1 IH].
  - cbn [app]. rewrite stdpp.list_basics.list.filter_cons_False.
    + exact (live_remove_id p l2 H).
    + cbn [fst]. rewrite Z.eqb_refl. cbn. intros X. exact X.
  - cbn [app]. rewrite stdpp.list_basics.list.filter_cons_True.
    + f_equal. apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
    + cbn [fst]. replace (q =? p) with false by (symmetry; apply Z.eqb_neq; apply (H q k); left; reflexivity). exact I.
Qed.

Lemma outside_app_l : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact I|]. cbn in H |- *. destruct H as [H1 H2]. split; [exact H1| eapply IH; exact H2]. Qed.

Lemma outside_app_r : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H; [exact H|]. cbn in H. destruct H as [_ H2]. eapply IH; exact H2. Qed.

Lemma outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; [exact H2|]. cbn in H1 |- *. destruct H1 as [Ha Hb]. split; [exact Ha| apply IH; assumption]. Qed.

Lemma test_large_deflate_pure_len : forall N, 0 <= N -> zlength (fst (fst (fst (test_large_deflate_pure za N)))) = N.
Proof.
  intros N HN. unfold test_large_deflate_pure. destruct (tdeflL _ N) as [[[x e] od] ended]. cbn [fst].
  apply comprL_length. exact HN.
Qed.

Lemma costs_roomL : forall N, 0 <= N <= ZLN_MAX -> 0 <= mcost N /\ 0 <= ZHL_TD_COST /\ 0 <= ZHL_TI_COST /\ ZHL_TD_COST + ZHL_TI_COST + 2 * mcost N + 16 <= FUZZ_COST.
Proof.
  intros N HN.
  assert (ETD : ZHL_TD_COST = ltac:(let v := eval vm_compute in ZHL_TD_COST in exact v)) by (vm_compute; reflexivity).
  assert (ETI : ZHL_TI_COST = ltac:(let v := eval vm_compute in ZHL_TI_COST in exact v)) by (vm_compute; reflexivity).
  assert (EMX : ZLN_MAX = ltac:(let v := eval vm_compute in ZLN_MAX in exact v)) by (vm_compute; reflexivity).
  rewrite ETD, ETI. rewrite EMX in HN. unfold mcost, FUZZ_COST. destruct (N <=? 64512); lia.
Qed.

Lemma harness_callL_inrange : forall n dv, 1 <= n <= ZL_MAX ->
  harness_callL za n dv =
    (let '(r, _) := test_large_deflate_pure za (NofL n) in let '(r2, od) := r in let '(comprc, de) := r2 in
     let diff' := match od with Some d => d | None => dv end in
     (dexitL_msg de ++ test_large_inflate_msg za (NofL n) comprc diff', diff')).
Proof.
  intros n dv H. unfold harness_callL.
  replace ((n <? 1) || (ZL_MAX <? n)) with false by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma harness_callL_oor : forall n dv, (n < 1 \/ ZL_MAX < n) -> harness_callL za n dv = ([], dv).
Proof.
  intros n dv H. unfold harness_callL.
  replace ((n <? 1) || (ZL_MAX <? n)) with true by (symmetry; apply orb_true_iff; destruct H; [left| right]; apply Z.ltb_lt; lia).
  reflexivity.
Qed.


(* Address classes used by the composition below. *)
Lemma cs_range : forall x, client_static x -> FZ_CS1_LO <= x < FZ_CS4_HI.
Proof.
  intros x ((lo & hi & HIn & Hr) & _). unfold CLIENT_STATIC in HIn. cbn [In] in HIn.
  destruct HIn as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
Qed.

Lemma not_rt_static : forall x, (forall lo hi, In (lo, hi) RT_STATIC -> x < lo \/ hi <= x) -> ~ in_ranges RT_STATIC x.
Proof. intros x H (lo & hi & HIn & Hr). destruct (H lo hi HIn); lia. Qed.

Lemma static_hi : forall x, FZ_CS4_LO <= x < FZ_CS4_HI -> ~ in_ranges RT_STATIC x -> client_static x.
Proof.
  intros x Hx HN. split; [| exact HN]. exists FZ_CS4_LO, FZ_CS4_HI. split; [| exact Hx].
  unfold CLIENT_STATIC. right; right; right; left; reflexivity.
Qed.

Ltac rt_static_out :=
  apply not_rt_static; let lo := fresh "lo" in let hi := fresh "hi" in let HIn := fresh "HIn" in
  intros lo hi HIn; unfold RT_STATIC in HIn; cbn [In] in HIn;
  repeat (let E := fresh "E" in destruct HIn as [E|HIn]; [injection E as <- <-; lia|]); destruct HIn.

Lemma diff_static : forall x, ZHL_DIFF_A <= x < ZHL_DIFF_A + 4 -> client_static x.
Proof. intros x Hx. unfold ZHL_DIFF_A in Hx. apply static_hi; [lia|]. rt_static_out. Qed.

Lemma data_static : forall x, ZHL_DATA_A <= x < ZHL_DATA_A + 8 -> client_static x.
Proof. intros x Hx. unfold ZHL_DATA_A in Hx. apply static_hi; [lia|]. rt_static_out. Qed.

Lemma guard_static : forall x, SSP_GUARD <= x < SSP_GUARD + 8 -> client_static x.
Proof. intros x Hx. unfold SSP_GUARD in Hx. apply static_hi; [lia|]. rt_static_out. Qed.

Lemma libfp_static : forall x, in_ranges LIB_FP x -> ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) ->
  ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8) -> client_static x.
Proof.
  intros x (lo & hi & HIn & Hr) ND NA. unfold LIB_FP in HIn. unfold ZHL_DIFF_A, ZHL_DATA_A in ND, NA. cbn [In] in HIn.
  destruct HIn as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; injection E as <- <-; try (exfalso; lia);
  (split; [exists FZ_CS1_LO, FZ_CS1_HI; split; [unfold CLIENT_STATIC; left; reflexivity| lia]| rt_static_out]).
Qed.

Lemma libfp_diff : forall x, ZHL_DIFF_A <= x < ZHL_DIFF_A + 4 -> ~ outside LIB_FP x.
Proof. intros x Hx HO. unfold LIB_FP, ZHL_DIFF_A in *. cbn [outside] in HO. lia. Qed.

Lemma libfp_data : forall x, ZHL_DATA_A <= x < ZHL_DATA_A + 8 -> ~ outside LIB_FP x.
Proof. intros x Hx HO. unfold LIB_FP, ZHL_DATA_A in *. cbn [outside] in HO. lia. Qed.

Lemma in_live_cons : forall p n l x, in_live l x -> in_live ((p, n) :: l) x.
Proof. intros p n l x (q & k & HIn & Hr). exists q, k. split; [right; exact HIn| exact Hr]. Qed.

Lemma in_live_app : forall l1 l x, in_live l x -> in_live (l1 ++ l) x.
Proof. intros l1 l x (q & k & HIn & Hr). exists q, k. split; [apply in_or_app; right; exact HIn| exact Hr]. Qed.

Lemma outside_of_not_in : forall W x, ~ in_ranges W x -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; [exact I|]. cbn [outside]. split.
  - intros Hx. apply H. exists lo, hi. split; [left; reflexivity| exact Hx].
  - apply IH. intros (lo' & hi' & HIn & Hr). apply H. exists lo', hi'. split; [right; exact HIn| exact Hr].
Qed.

Lemma not_in_of_outside : forall W x, outside W x -> ~ in_ranges W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H (lo' & hi' & HIn & Hr); [destruct HIn|]. cbn [outside] in H. destruct H as [H1 H2].
  destruct HIn as [E|HIn]; [injection E as <- <-; lia|]. apply (IH x H2). exists lo', hi'. split; [exact HIn| exact Hr].
Qed.

Lemma diff_keep : forall m m' dv, zhl_diffA m dv -> agree_on (fun x => ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) m m' -> zhl_diffA m' dv.
Proof.
  intros m m' dv H AG. unfold zhl_diffA in *. apply (rw_cells_agree_nw FZ_SEGS m m'); [exact H|].
  eapply agree_sub; [exact AG|]. intros x Hx. cbn in Hx. unfold ZHL_DIFF_A. lia.
Qed.

Section FuzzCPS.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis TDEF : rtest_large_deflate_cpsA RT OUT_rep ERR_rep IO_FP.
Hypothesis TINF : rtest_large_inflate_cpsA RT OUT_rep ERR_rep IO_FP.
Hypothesis NEEDS : zl_needs RT OUT_rep ERR_rep IO_FP.

Hypothesis LIB_stat : forall m, LIB m -> exists v, rw_cells FZ_SEGS m ZHL_DATA_A [C8 v].
Hypothesis LIB_agree : forall m m', LIB m ->
  agree_on (fun x => in_ranges LIB_FP x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) /\ ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8)) m m' -> LIB m'.

Hypothesis LIB_libA : forall m, LIB m -> L_libA.LIB_A m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, FUZZ_STACK, ZHL_TEST_STACK, ZA_STACK in *; lia.

(* Local names for three kit facts, so this text does not depend on which section variables the kit's
   statements are abstracted over. *)
Lemma unpackA : forall Σ PMc (Pm : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> exists ms, Pm ms /\ ASTA RT Σ PMc (eq ms) c.
Proof using AF. intros Σ PMc Pm c H. eapply ASTA_unpack; try eassumption. Qed.
Lemma conseqA : forall Σ PMc (Pm Pm' : machine_state -> Prop) c, ASTA RT Σ PMc Pm c -> (forall ms, Pm ms -> Pm' ms) -> ASTA RT Σ PMc Pm' c.
Proof using AF. intros Σ PMc Pm Pm' c H HP. eapply ASTA_conseq; try eassumption. Qed.
Lemma evtA : forall Σ F0 fs0 (Pm Q : machine_state -> Prop), (forall ms, Pm ms -> evt FZ_SEGS Q ms) ->
  cps FZ_SEGS (ASTA RT Σ (PMfd F0 fs0) Pm) (ASTA RT Σ (PMfd F0 fs0) Q).
Proof using AF. intros Σ F0 fs0 Pm Q H. eapply asta_evt; try eassumption. Qed.
Lemma pm_ms : forall F0 fs0, mat_stable (PMfd F0 fs0).
Proof using AF. intros F0 fs0. eapply PMfd_mat_stable; try eassumption. Qed.
Lemma pm_fd : forall F0 fs0, fdfs_only (PMfd F0 fs0).
Proof using AF. intros F0 fs0. eapply PMfd_fdfs_only; try eassumption. Qed.

Definition zstat (x : Z) : Prop := client_static x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) /\ ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8).

Lemma LIB_zstat : forall m m', LIB m -> agree_on zstat m m' -> LIB m'.
Proof using LIB_agree.
  intros m m' HL AG. apply (LIB_agree m m' HL). eapply agree_sub; [exact AG|].
  intros x (HR & ND & NA). split; [apply libfp_static; assumption| split; assumption].
Qed.

Lemma IO_zstat : forall x, in_ranges IO_FP x -> zstat x.
Proof using IO_img.
  intros x Hx. destruct (IO_img x Hx) as (HS & _ & HO). split; [exact HS|].
  split; intros Hc; [exact (libfp_diff x Hc HO)| exact (libfp_data x Hc HO)].
Qed.

Lemma ERR_zstat : forall m m', ERR_rep m -> agree_on zstat m m' -> ERR_rep m'.
Proof using ERR_loc IO_img. intros m m' HE AG. apply (ERR_loc m m' HE). intros a Ha. apply AG. apply IO_zstat. exact Ha. Qed.

Lemma OUT_zstat : forall so m m', OUT_rep so m -> agree_on zstat m m' -> OUT_rep so m'.
Proof using OUT_loc IO_img. intros so m m' HO AG. apply (OUT_loc so m m' HO). intros a Ha. apply AG. apply IO_zstat. exact Ha. Qed.

Definition FZEND (m0 m : mem) (usp : Z) (c2 c1 c0 ra : word) : Prop :=
  fz_frame m usp c2 c1 c0 ra /\ LIB m /\ ERR_rep m /\ (forall so, OUT_rep so m0 -> OUT_rep so m).

Definition FZCTX (m0 m : mem) (usp : Z) (c2 c1 c0 ra : word) : Prop :=
  FZEND m0 m usp c2 c1 c0 ra /\ (exists g, ro_cells FZ_SEGS m SSP_GUARD [C8 g]).

Lemma FZEND_agree : forall m0 m m' usp c2 c1 c0 ra, FZEND m0 m usp c2 c1 c0 ra ->
  agree_on (fun x => usp + -32 <= x < usp \/ zstat x) m m' -> FZEND m0 m' usp c2 c1 c0 ra.
Proof using LIB_agree ERR_loc OUT_loc IO_img.
  intros m0 m m' usp c2 c1 c0 ra (FR & HL & HE & HO) AG.
  split; [apply (rw_cells_agree_nw FZ_SEGS m m'); [exact FR|]; eapply agree_sub; [exact AG|]; intros x Hx; left; cbn in Hx; lia|].
  split; [apply (LIB_zstat m m' HL); eapply agree_sub; [exact AG|]; intros x Hx; right; exact Hx|].
  split; [apply (ERR_zstat m m' HE); eapply agree_sub; [exact AG|]; intros x Hx; right; exact Hx|].
  intros so H0. apply (OUT_zstat so m m' (HO so H0)). eapply agree_sub; [exact AG|]. intros x Hx; right; exact Hx.
Qed.

Lemma FZCTX_agree : forall m0 m m' usp c2 c1 c0 ra, FZCTX m0 m usp c2 c1 c0 ra ->
  agree_on (fun x => usp + -32 <= x < usp \/ zstat x) m m' -> FZCTX m0 m' usp c2 c1 c0 ra.
Proof using LIB_agree ERR_loc OUT_loc IO_img.
  intros m0 m m' usp c2 c1 c0 ra (HE & g & HG) AG. split; [exact (FZEND_agree _ _ _ _ _ _ _ _ HE AG)|].
  exists g. apply (ro_cells_agree FZ_SEGS m m'); [exact HG|]. eapply agree_sub; [exact AG|].
  intros x Hx. right. cbn in Hx. split; [apply guard_static; exact Hx|].
  unfold SSP_GUARD, ZHL_DIFF_A, ZHL_DATA_A in *. split; lia.
Qed.

(* A heap block is neither static nor at or above the stack window. *)
Lemma live_apart : forall Σ m p k x, ART RT Σ m -> In (p, k) (rt_live RT Σ) ->
  (client_static x \/ rt_sp0 RT Σ - STACK_WIN <= x) -> ~ (p <= x < p + k).
Proof using AF.
  intros Σ m p k x HA HIn HS Hx. pose proof (af_live_range RT AF Σ m p k HA HIn) as (_ & R1 & R2).
  destruct HS as [HS|HS]; [pose proof (cs_range x HS); unfold SEGTOP_A in R2; lia| lia].
Qed.

(* Two entries of a live list with positive sizes have different bases. *)
Lemma live_base_ne : forall Σ m p k q j l1 l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, k) :: l2 -> In (q, j) (l1 ++ l2) ->
  0 < k -> 0 < j -> q <> p.
Proof using AF. intros Σ m p k q j l1 l2 HA E HIn Hk Hj Eq. subst q. pose proof (af_live_disj RT AF Σ m p k p j l1 l2 HA E HIn). lia. Qed.

(* The memory kept from the prologue to the epilogue: our frame and the caller's stack, the statics that no call
   may write (not IO, not the diff cell, not the data cell), and the blocks live at entry. *)
Definition FK (L0 : list (Z * Z)) (usp x : Z) : Prop :=
  usp + -32 <= x < USTACK_TOP \/ (client_static x /\ ~ in_ranges IO_FP x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4)
                                  /\ ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8)) \/ in_live L0 x.

Lemma FK_client : forall L0 L Fr usp x, (forall p k, In (p, k) L0 -> In (p, k) L) -> FK L0 usp x -> aclient L Fr (usp + -32) x.
Proof.
  intros L0 L Fr usp x HL [H|[H|(p & k & HIn & Hr)]].
  - left. exact H.
  - right; left. exact (proj1 H).
  - right; right; left. exists p, k. split; [apply HL; exact HIn| exact Hr].
Qed.

Lemma FK_not_blk : forall Σ' m' L0 usp p k x, ART RT Σ' m' -> In (p, k) (rt_live RT Σ') ->
  rt_sp0 RT Σ' - STACK_WIN <= usp + -32 ->
  (forall q j, In (q, j) L0 -> exists l1 l2, rt_live RT Σ' = l1 ++ (p, k) :: l2 /\ In (q, j) (l1 ++ l2)) ->
  FK L0 usp x -> ~ (p <= x < p + k).
Proof using AF.
  intros Σ' m' L0 usp p k x HA HIn HSP HL [H|[H|(q & j & HIn0 & Hr)]].
  - apply (live_apart Σ' m' p k x HA HIn). right. lia.
  - apply (live_apart Σ' m' p k x HA HIn). left. exact (proj1 H).
  - destruct (HL q j HIn0) as (l1 & l2 & E & HIn2). pose proof (af_live_disj RT AF Σ' m' p k q j l1 l2 HA E HIn2). lia.
Qed.

Lemma FK_not_io : forall Σ' m' L0 usp x, ART RT Σ' m' -> (forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ')) ->
  SEGTOP_A <= usp + -32 -> FK L0 usp x -> outside IO_FP x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4).
Proof using AF IO_img.
  intros Σ' m' L0 usp x HA HL HSG FKx.
  assert (HNS : ~ client_static x \/ (~ in_ranges IO_FP x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4))).
  { destruct FKx as [H|[H|(q & j & HIn0 & Hr)]].
    - left. intros HS. pose proof (cs_range x HS). unfold SEGTOP_A in HSG. lia.
    - right. split; [exact (proj1 (proj2 H))| exact (proj1 (proj2 (proj2 H)))].
    - left. intros HS. apply (live_apart Σ' m' q j x HA (HL q j HIn0)); [left; exact HS| exact Hr]. }
  split.
  - apply outside_of_not_in. intros HIo. destruct HNS as [HNS|[HNS _]]; [exact (HNS (proj1 (IO_img x HIo)))| exact (HNS HIo)].
  - intros Hd. destruct HNS as [HNS|[_ HNS]]; [exact (HNS (diff_static x Hd))| exact (HNS Hd)].
Qed.

Lemma pres_static : forall L Fr sp m m' (P : Z -> Prop), rt_pres L Fr sp m m' -> (forall x, P x -> client_static x) -> agree_on P m m'.
Proof. intros L Fr sp m m' P PR H. eapply agree_of_pres; [exact PR|]. intros x Hx. right; left. exact (H x Hx). Qed.

Lemma io_static : forall x, in_ranges IO_FP x -> client_static x.
Proof using IO_img. intros x Hx. exact (proj1 (IO_img x Hx)). Qed.

(* the composition, written anew for this entry function. *)
Theorem fuzz_one_of_innerL : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB.
Proof using AF TDEF TINF NEEDS LIB_stat LIB_agree LIB_libA OUT_loc ERR_loc IO_img AF_DRV.
  unfold fuzz_one_cps.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m d bs lo dv
    FD Ha0 Ha1 Htp Hd Hbs BYT PAY FRS LIVEP LMAX CRED S0OK LIBm DIF DVR ERR0 IOS ART0 MI0 ST0 LO1 LO2 SPT SP16 SPS.
  unfold cpsE. intros T c Hc Hk.
  subst a0 a1 tp.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc, Hk.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU32 : bv_unsigned (Z_to_bv 64 (usp + -32)) = usp + -32) by (apply unsigned_lit; ul).
  try rewrite EU in Hk.
  set (n := Z.of_nat (length bs)) in *.
  set (L0 := rt_live RT Σ) in *.
  assert (HN : 0 <= n < 2^26) by lia.
  assert (LOS : SEGTOP_A <= lo) by ul.
  assert (SG32 : SEGTOP_A <= usp + -32) by ul.
  assert (HSP32 : rt_sp0 RT Σ - STACK_WIN <= usp + -32) by ul.
  assert (SPM : (usp + -32) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
  destruct (LIB_stat m LIBm) as (v2 & DAT0).
  pose proof (fz_pro_walk usp ra gp (Z_to_bv 64 FZ_TP) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m d n lo v2 ST0 LOS ltac:(ul) SP16 ltac:(ul) HN MI0 DAT0) as W1.
  lazymatch type of W1 with evt FZ_SEGS _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W1) end.
  clear W1. unfold entry_st in Hc.
  apply (cps_realizes FZ_SEGS _ _ _ c (evtA Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (unpackA Σ _ _ c1 Hc1) as (ms1 & POST1 & Hc1'). clear Hc1.
  (* what the prologue keeps: every address outside its two writes *)
  assert (KEEP1 : forall (mm : mem), munch [(usp + -32, usp); (ZHL_DATA_A, ZHL_DATA_A + 8)] m mm ->
             agree_on (fun x => usp <= x < USTACK_TOP \/ zstat x \/ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4)
                                \/ (SSP_GUARD <= x < SSP_GUARD + 8) \/ in_live L0 x) m mm).
  { intros mm MU. eapply agree_of_munch; [exact MU|]. intros x Hx. cbn [outside].
    assert (NS : ~ (usp + -32 <= x < usp)).
    { destruct Hx as [H|[H|[H|[H|(p & k & HIn & Hr)]]]]; [lia| | | |].
      - pose proof (cs_range x (proj1 H)). ul.
      - pose proof (cs_range x (diff_static x H)). ul.
      - pose proof (cs_range x (guard_static x H)). ul.
      - pose proof (af_live_range RT AF Σ m p k ART0 HIn). ul. }
    assert (ND : ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8)).
    { destruct Hx as [H|[H|[H|[H|(p & k & HIn & Hr)]]]].
      - intros Hd'. pose proof (cs_range x (data_static x Hd')). ul.
      - exact (proj2 (proj2 H)).
      - unfold ZHL_DIFF_A, ZHL_DATA_A in *. lia.
      - unfold SSP_GUARD, ZHL_DATA_A in *. lia.
      - intros Hd'. apply (live_apart Σ m p k x ART0 HIn); [left; apply data_static; exact Hd'| exact Hr]. }
    split; [exact NS|]. split; [exact ND| exact I]. }
  (* the final address facts reduce to KEEP1 and FK *)
  assert (FINAL : forall x, aclient L0 (rt_frames RT Σ) usp x -> outside (LIB_FP ++ IO_FP) x ->
             (usp <= x < USTACK_TOP \/ zstat x \/ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) \/ (SSP_GUARD <= x < SSP_GUARD + 8)
              \/ in_live L0 x) /\ FK L0 usp x).
  { intros x HA HO. pose proof (outside_app_l _ _ _ HO) as HOL. pose proof (outside_app_r _ _ _ HO) as HOI.
    destruct HA as [H|[H|[H|[H|H]]]].
    - split; [left; exact H| left; lia].
    - assert (NDf : ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4)) by (intros Hc'; exact (libfp_diff _ Hc' HOL)).
      assert (NDa : ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8)) by (intros Hc'; exact (libfp_data _ Hc' HOL)).
      split; [right; left; split; [exact H| split; assumption]|].
      right; left. split; [exact H|]. split; [exact (not_in_of_outside _ _ HOI)| split; assumption].
    - split; [right; right; right; right; exact H| right; right; exact H].
    - destruct H as (f & k & HIn & _). rewrite FRS in HIn. destruct HIn.
    - destruct H as (f & k & HIn & _). rewrite FRS in HIn. destruct HIn. }
  assert (QLIB : forall x, in_ranges LIB_FP x /\ ~ (ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) /\ ~ (ZHL_DATA_A <= x < ZHL_DATA_A + 8) ->
             zstat x /\ FK L0 usp x).
  { intros x (HR & ND & NA). pose proof (libfp_static x HR ND NA) as HS. split; [split; [exact HS| split; assumption]|].
    right; left. split; [exact HS|]. split; [| split; assumption].
    intros HIo. exact (not_in_of_outside _ _ (proj2 (proj2 (IO_img x HIo))) HR). }
  assert (QGU : forall x, SSP_GUARD <= x < SSP_GUARD + 8 -> FK L0 usp x).
  { intros x Hx. right; left. split; [apply guard_static; exact Hx|].
    split; [intros HIo; apply (proj1 (proj2 (IO_img x HIo))); unfold drv_cell; right; left; exact Hx|].
    unfold SSP_GUARD, ZHL_DIFF_A, ZHL_DATA_A in *. split; lia. }
  destruct POST1 as [(BAD & m1 & b2 & b3 & -> & MU1 & WM1 & MI1 & ST1) | (GOOD & m1 & b2 & b3 & -> & MU1 & WM1 & MI1 & FR1 & ST1 & DAT1)].
  - (* the size test fails: no call is made; the epilogue returns 0 *)
    rewrite (harness_callL_oor n dv BAD) in Hk |- *. cbn [fst snd] in Hk |- *.
    change (evw 2 []) with (@nil event).
    pose proof (KEEP1 m1 MU1) as AG1.
    assert (R : rz FZ_SEGS c1 T).
    { apply Hk. exists Σ, []. split.
      - eapply conseqA; [exact Hc1'|]. intros ms <-. exists m1.
        split; [do 16 eexists; reflexivity|].
        split.
        { split; [| split; [exact MI1| exact ST1]].
          apply (af_frame RT AF Σ m m1 (usp + -32) ART0 HSP32); [| exact WM1].
          intros a Ha. apply MU1. cbn [outside]. split; [intros Hx; apply Ha; left; ul|].
          split; [intros Hx; apply Ha; right; left; apply data_static; exact Hx| exact I]. }
        split; [intros a HA HO; apply AG1; exact (proj1 (FINAL _ HA HO))|].
        split; [apply (LIB_agree m m1 LIBm); eapply agree_sub; [exact AG1|]; intros x Hx; right; left; exact (proj1 (QLIB x Hx))|].
        split; [apply (diff_keep m m1 dv DIF); eapply agree_sub; [exact AG1|]; intros x Hx; right; right; left; exact Hx|].
        split; [exact DVR|].
        split; [apply (ERR_zstat m m1 ERR0); eapply agree_sub; [exact AG1|]; intros x Hx; right; left; exact Hx|].
        intros so HO. apply (OUT_zstat so m m1 HO). eapply agree_sub; [exact AG1|]. intros x Hx; right; left; exact Hx.
      - split; [reflexivity|]. split; [unfold leak_ok, FUZZ_LEAK; cbn [length app]; split; [lia| intros p k []]|].
        split; [exact FRS|]. split; [reflexivity|]. unfold FUZZ_COST in *. lia. }
    eapply rz_conseq'; [exact R|]. apply t_eq_sym. apply t_emit_nil_eq. eapply rz_nonempty. exact R.
  - (* the size test passes: both callocs, the two tests, both frees, the epilogue *)
    rewrite (harness_callL_inrange n dv GOOD) in Hk |- *.
    set (N := NofL n) in *.
    assert (NR : 100 <= N <= 1572964) by (unfold N, NofL; unfold ZL_MAX in GOOD; lia).
    pose proof (costs_roomL N ltac:(unfold ZLN_MAX, NofL, ZL_MAX; lia)) as (MC0 & TD0 & TI0 & COST).
    assert (NSP : N < usp + -32) by ul.
    pose proof (KEEP1 m1 MU1) as AG1.
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 (usp + -32) ART0 HSP32); [| exact WM1].
      intros a Ha. apply MU1. cbn [outside]. split; [intros Hx; apply Ha; left; ul|].
      split; [intros Hx; apply Ha; right; left; apply data_static; exact Hx| exact I]. }
    pose proof (zln_calloc _ _ _ _ NEEDS) as CAL.
    pose proof (zln_free _ _ _ _ NEEDS) as FRE.
    assert (TPA : Z_to_bv 64 FZ_TP = Z_to_bv 64 TP_A) by reflexivity.
    assert (CO : forall Σ' (mm : mem), stk FZ_SEGS mm lo (usp + -32) -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
                   call_ok RT Σ' mm (Z_to_bv 64 (usp + -32)) lo).
    { intros Σ' mm STm SP'. unfold call_ok. rewrite EU32, SP'. split; [exact STm|]. split; [ul|]. split; [ul|]. split; [ul| exact SPM]. }
    assert (UW : forall r, In r ZHL_ALLOC_RAS -> zhl_unwind_ok (Z_to_bv 64 r) (Z_to_bv 64 N) (Z_to_bv 64 (usp + -32))).
    { intros r Hr. unfold zhl_unwind_ok. rewrite EU32.
      rewrite (unsigned_lit r) by (unfold ZHL_ALLOC_RAS in Hr; cbn [In] in Hr; lia).
      rewrite (unsigned_lit N) by lia. split; [exact Hr| left; lia]. }
    assert (RA1 : In FZ_RA1 ZHL_ALLOC_RAS) by (rewrite (proj2 fz_ras_agree); left; reflexivity).
    assert (RA2 : In FZ_RA2 ZHL_ALLOC_RAS) by (rewrite (proj2 fz_ras_agree); right; left; reflexivity).
    assert (RA5 : In FZ_RA5 ZHL_ALLOC_RAS) by (rewrite (proj2 fz_ras_agree); right; right; left; reflexivity).
    assert (RA6 : In FZ_RA6 ZHL_ALLOC_RAS) by (rewrite (proj2 fz_ras_agree); right; right; right; left; reflexivity).
    (* ---- the first calloc ---- *)
    pose proof (CAL Σ (PMfd F0 fs0) (Z_to_bv 64 FZ_RA1) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) t0 t1 t2
                  (Z_to_bv 64 N) s1 (Z_to_bv 64 1) (Z_to_bv 64 N) b2 b3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m1 1 N lo (pm_fd F0 fs0) (pm_ms F0 fs0) ltac:(lia) ltac:(lia) ltac:(lia)
                  eq_refl eq_refl TPA ltac:(fold L0; unfold FUZZ_LIVE in *; lia) ltac:(rewrite Z.mul_1_l; unfold FUZZ_COST in *; lia)
                  ART1 MI1 (CO Σ m1 ST1 eq_refl) (UW _ RA1)) as K1.
    apply (cps_realizes FZ_SEGS _ _ _ c1 K1 ltac:(unfold entry_st; exact Hc1')). clear K1 Hc1'. intros c2 Hc2.
    destruct Hc2 as (Σ2 & C & HA2 & LV2 & FR2 & SP2 & CR2 & C0 & C16 & CT).
    destruct (unpackA Σ2 _ _ c2 HA2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WR2 & AC2 & BY2) & HA2'). clear HA2.
    destruct RS2 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
    rewrite EU32 in ST2, PR2. rewrite Z.mul_1_l in *.
    rewrite (ret_pc_even FZ_RA1) in HA2' by (unfold FZ_RA1, e_fuzz; first [lia| reflexivity]).
    pose proof (fz_w2 usp gp (Z_to_bv 64 FZ_TP) u0 u1 u2 s1 e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2 N C) as W2.
    lazymatch type of W2 with evt FZ_SEGS _ ?X =>
      assert (W2' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W2) end. clear W2.
    apply (cps_realizes FZ_SEGS _ _ _ c2 (evtA Σ2 F0 fs0 _ _ W2') HA2'). clear HA2'. intros c3 Hc3.
    destruct (unpackA Σ2 _ _ c3 Hc3) as (ms3 & -> & HA3). clear Hc3.
    (* ---- the second calloc ---- *)
    pose proof (CAL Σ2 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA2) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) u0 u1 u2
                  (Z_to_bv 64 N) (Z_to_bv 64 C) (Z_to_bv 64 1) (Z_to_bv 64 N) e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                  F2 fc2 m2 1 N lo (pm_fd F0 fs0) (pm_ms F0 fs0) ltac:(lia) ltac:(lia) ltac:(lia)
                  eq_refl eq_refl TPA ltac:(rewrite LV2; cbn [length]; fold L0; unfold FUZZ_LIVE in *; lia)
                  ltac:(rewrite Z.mul_1_l, CR2; unfold FUZZ_COST in *; lia)
                  ART2 MI2 (CO Σ2 m2 ST2 SP2) (UW _ RA2)) as K2.
    apply (cps_realizes FZ_SEGS _ _ _ c3 K2 ltac:(unfold entry_st; exact HA3)). clear K2 HA3. intros c4 Hc4.
    destruct Hc4 as (Σ3 & U & HA4 & LV3 & FR3 & SP3 & CR3 & U0 & U16 & UT).
    destruct (unpackA Σ3 _ _ c4 HA4) as (ms4 & (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PR3 & WR3 & AC3 & BY3) & HA4'). clear HA4.
    destruct RS3 as (w0 & w1 & w2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & w3 & w4 & w5 & w6 & F3 & fc3 & ->).
    rewrite EU32 in ST3, PR3. rewrite Z.mul_1_l in *.
    rewrite (ret_pc_even FZ_RA2) in HA4' by (unfold FZ_RA2, e_fuzz; first [lia| reflexivity]).
    assert (E3 : rt_live RT Σ3 = (U, N) :: (C, N) :: L0) by (rewrite LV3, LV2; reflexivity).
    assert (DISJ : U + N <= C \/ C + N <= U).
    { apply (af_live_disj RT AF Σ3 m3 U N C N [] ((C, N) :: L0) ART3 E3). left. reflexivity. }
    pose proof (fz_w3 usp gp (Z_to_bv 64 FZ_TP) w0 w1 w2 f1 f2 f3 f4 f5 f6 f7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F3 fc3 m3 N C U
                  ltac:(ul) ltac:(ul)) as W3.
    lazymatch type of W3 with evt FZ_SEGS _ ?X =>
      assert (W3' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W3) end. clear W3.
    apply (cps_realizes FZ_SEGS _ _ _ c4 (evtA Σ3 F0 fs0 _ _ W3') HA4'). clear HA4'. intros c5 Hc5.
    destruct (unpackA Σ3 _ _ c5 Hc5) as (ms5 & -> & HA5). clear Hc5.
    (* the live-list facts *)
    assert (P2 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ2)) by (intros q j H; rewrite LV2; right; exact H).
    assert (P3 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ3)) by (intros q j H; rewrite E3; right; right; exact H).
    assert (INC3 : In (C, N) (rt_live RT Σ3)) by (rewrite E3; right; left; reflexivity).
    assert (INU3 : In (U, N) (rt_live RT Σ3)) by (rewrite E3; left; reflexivity).
    assert (QC : forall q j, In (q, j) L0 -> q <> C).
    { intros q j H. apply (live_base_ne Σ2 m2 C N q j [] L0 ART2); [rewrite LV2; reflexivity| exact H| lia| exact (LIVEP q j H)]. }
    assert (QU : forall q j, In (q, j) L0 -> q <> U).
    { intros q j H. apply (live_base_ne Σ3 m3 U N q j [] ((C, N) :: L0) ART3 E3); [right; exact H| lia| exact (LIVEP q j H)]. }
    (* the memory facts at the deflate test *)
    assert (AF12 : agree_on (FK L0 usp) m1 m2)
      by (eapply agree_of_pres; [exact PR2|]; intros x Hx; exact (FK_client L0 L0 _ usp x (fun q j H => H) Hx)).
    assert (AF23 : agree_on (FK L0 usp) m2 m3)
      by (eapply agree_of_pres; [exact PR3|]; intros x Hx; exact (FK_client L0 _ _ usp x P2 Hx)).
    assert (AF13 := agree_trans _ _ _ _ AF12 AF23).
    assert (AGIO3 : agree_on (in_ranges IO_FP) m m3).
    { eapply agree_trans; [eapply agree_sub; [exact AG1| intros x Hx; right; left; exact (IO_zstat x Hx)]|].
      eapply agree_trans; [exact (pres_static _ _ _ _ _ _ PR2 io_static)| exact (pres_static _ _ _ _ _ _ PR3 io_static)]. }
    assert (ERR3 : ERR_rep m3) by exact (ERR_loc m m3 ERR0 AGIO3).
    assert (OUT3 : forall so, OUT_rep so m -> OUT_rep so m3) by (intros so H; exact (OUT_loc so m m3 H AGIO3)).
    assert (DIF3 : zhl_diffA m3 dv).
    { apply (diff_keep m m3 dv DIF). eapply agree_trans; [eapply agree_sub; [exact AG1| intros x Hx; right; right; left; exact Hx]|].
      eapply agree_trans; [exact (pres_static _ _ _ _ _ _ PR2 diff_static)| exact (pres_static _ _ _ _ _ _ PR3 diff_static)]. }
    assert (LIB3 : LIB m3).
    { apply (LIB_agree m m3 LIBm). eapply agree_trans; [eapply agree_sub; [exact AG1| intros x Hx; right; left; exact (proj1 (QLIB x Hx))]|].
      eapply agree_sub; [exact AF13|]. intros x Hx. exact (proj2 (QLIB x Hx)). }
    destruct IOS as (g & GOT0 & GU0).
    assert (GU3 : ro_cells FZ_SEGS m3 FZ_GUARD [C8 g]).
    { apply (ro_cells_agree FZ_SEGS m m3); [exact GU0|]. eapply agree_trans.
      - eapply agree_sub; [exact AG1|]. intros x Hx. right; right; right; left. cbn in Hx. unfold SSP_GUARD. lia.
      - eapply agree_sub; [exact AF13|]. intros x Hx. apply QGU. cbn in Hx. unfold SSP_GUARD. lia. }
    assert (IOS3 : io_ssp m3).
    { exists g. split; [| exact GU3]. pose proof (AF_DRV Σ3 m3 ART3) as (_ & HG & _). unfold GOT_SSP, SSP_GUARD in HG. exact HG. }
    assert (BYC3 : bytes_at FZ_SEGS m3 C (to_bytes (zrepeat 0 N))).
    { rewrite to_bytes_zerosL. apply (bytes_at_agree FZ_SEGS m2 m3 _ _ BY2). eapply agree_of_pres; [exact PR3|].
      intros x Hx. rewrite repeat_length, Z2Nat.id in Hx by lia. right; right; left. exists C, N. split; [rewrite LV2; left; reflexivity| lia]. }
    assert (BYU3 : bytes_at FZ_SEGS m3 U (to_bytes (zrepeat 0 N))) by (rewrite to_bytes_zerosL; exact BY3).
    assert (ENV3 : zhl_env RT Σ3 m3 (Z_to_bv 64 (usp + -32)) lo).
    { unfold zhl_env. rewrite EU32, SP3, SP2. split; [exact ART3|]. split; [exact MI3|]. split; [exact ST3|].
      split; [exact LO1|]. split; [ul|]. split; [ul|]. split; [exact SPM|]. split; [ul|]. split; [rewrite FR3, FR2; exact FRS| exact IOS3]. }
    (* ---- test_large_deflate ---- *)
    pose proof (TDEF Σ3 F0 fs0 (Z_to_bv 64 FZ_RA3) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) w0 w1 w2
                  (Z_to_bv 64 N) (Z_to_bv 64 C) (Z_to_bv 64 C) (Z_to_bv 64 N) (Z_to_bv 64 U) (Z_to_bv 64 N) f4 f5 f6 f7
                  (Z_to_bv 64 U) s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F3 fc3 m3 C U N n dv lo
                  FD eq_refl eq_refl eq_refl eq_refl TPA GOOD eq_refl BYC3 C0 INC3 BYU3 U0 INU3 DISJ
                  DIF3 DVR ERR3 ENV3 (LIB_libA m3 LIB3)
                  ltac:(rewrite E3; cbn [length]; unfold LIVE_MAX, FUZZ_LIVE in *; lia)
                  ltac:(rewrite CR3, CR2; unfold FUZZ_COST in *; lia)) as TD.
    pose proof (test_large_deflate_pure_len N ltac:(lia)) as CLEN0.
    revert Hk TD CLEN0. destruct (test_large_deflate_pure za N) as [[[comprc de] od] ended] eqn:ETD. intros Hk TD CLEN.
    cbn [fst] in CLEN. cbv beta iota zeta in Hk, TD |- *. cbn [fst snd] in Hk |- *.
    set (dv' := match od with Some d0 => d0 | None => dv end) in *.
    rewrite evw_app. eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
    apply (TD _ c5 ltac:(unfold entry_st; exact HA5)). clear TD HA5. intros c6 Hc6.
    destruct Hc6 as (Σ4 & lk1 & v4 & HA6 & LV4 & LK1 & LKP1 & FR4 & SP4 & CR4).
    destruct (unpackA Σ4 _ _ c6 HA6) as (ms6 & (m4 & RS4 & (ART4 & MI4 & ST4) & PR4 & BYC4 & DIF4 & DVR4 & ERR4 & OUT4) & HA6'). clear HA6.
    destruct RS4 as (x0 & x1 & x2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & x3 & x4 & x5 & x6 & F4 & fc4 & ->).
    rewrite EU32 in ST4, PR4.
    rewrite (ret_pc_even FZ_RA3) in HA6' by (unfold FZ_RA3, e_fuzz; first [lia| reflexivity]).
    assert (E4 : rt_live RT Σ4 = lk1 ++ (U, N) :: (C, N) :: L0) by (rewrite LV4, E3; reflexivity).
    assert (P4 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ4)) by (intros q j H; rewrite E4; apply in_or_app; right; right; right; exact H).
    assert (INC4 : In (C, N) (rt_live RT Σ4)) by (rewrite E4; apply in_or_app; right; right; left; reflexivity).
    assert (INU4 : In (U, N) (rt_live RT Σ4)) by (rewrite E4; apply in_or_app; right; left; reflexivity).
    assert (AF34 : agree_on (FK L0 usp) m3 m4).
    { eapply agree_of_pres_fp; [exact PR4|]. intros x Hx. split; [exact (FK_client L0 _ _ usp x P3 Hx)|].
      cbn [app outside].
      pose proof (FK_not_io Σ3 m3 L0 usp x ART3 P3 SG32 Hx) as (HO & HD).
      split; [| split; [exact HD| exact HO]].
      apply (FK_not_blk Σ3 m3 L0 usp C N x ART3 INC3 ltac:(rewrite SP3, SP2; exact HSP32)); [| exact Hx].
      intros q j HIn. exists [(U, N)], L0. split; [exact E3| right; exact HIn]. }
    assert (BYU4 : bytes_at FZ_SEGS m4 U (repeat (Z_to_bv 8 0) (Z.to_nat N))).
    { apply (bytes_at_agree FZ_SEGS m3 m4 _ _ BY3). eapply agree_of_pres_fp; [exact PR4|].
      intros x Hx. rewrite repeat_length, Z2Nat.id in Hx by lia.
      split; [right; right; left; exists U, N; split; [exact INU3| lia]|]. cbn [app outside].
      split; [lia|]. split.
      - intros Hd'. apply (live_apart Σ3 m3 U N x ART3 INU3); [left; apply diff_static; exact Hd'| lia].
      - apply outside_of_not_in. intros HIo. apply (live_apart Σ3 m3 U N x ART3 INU3); [left; exact (io_static x HIo)| lia]. }
    assert (GU4 : ro_cells FZ_SEGS m4 FZ_GUARD [C8 g]).
    { apply (ro_cells_agree FZ_SEGS m3 m4); [exact GU3|]. eapply agree_sub; [exact AF34|]. intros x Hx. apply QGU. cbn in Hx. unfold SSP_GUARD. lia. }
    assert (IOS4 : io_ssp m4).
    { exists g. split; [| exact GU4]. pose proof (AF_DRV Σ4 m4 ART4) as (_ & HG & _). unfold GOT_SSP, SSP_GUARD in HG. exact HG. }
    assert (ENV4 : zhl_env RT Σ4 m4 (Z_to_bv 64 (usp + -32)) lo).
    { unfold zhl_env. rewrite EU32, SP4, SP3, SP2. split; [exact ART4|]. split; [exact MI4|]. split; [exact ST4|].
      split; [exact LO1|]. split; [ul|]. split; [ul|]. split; [exact SPM|]. split; [ul|]. split; [exact FR4| exact IOS4]. }
    pose proof (fz_w4 usp gp (Z_to_bv 64 FZ_TP) x0 x1 x2 v4 g1 g2 g3 g4 g5 g6 g7 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F4 fc4 m4 N C U) as W4.
    lazymatch type of W4 with evt FZ_SEGS _ ?X =>
      assert (W4' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W4) end. clear W4.
    apply (cps_realizes FZ_SEGS _ _ _ c6 (evtA Σ4 F0 fs0 _ _ W4') HA6'). clear HA6'. intros c7 Hc7.
    destruct (unpackA Σ4 _ _ c7 Hc7) as (ms7 & -> & HA7). clear Hc7.
    (* ---- test_large_inflate ---- *)
    pose proof (TINF Σ4 F0 fs0 (Z_to_bv 64 FZ_RA4) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) x0 x1 x2
                  (Z_to_bv 64 N) (Z_to_bv 64 C) (Z_to_bv 64 C) (Z_to_bv 64 N) (Z_to_bv 64 U) (Z_to_bv 64 N) g4 g5 g6 g7
                  (Z_to_bv 64 U) s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F4 fc4 m4 C U N n dv' comprc (zrepeat 0 N) lo
                  FD eq_refl eq_refl eq_refl eq_refl TPA GOOD eq_refl BYC4 CLEN C0 INC4
                  ltac:(rewrite to_bytes_zerosL; exact BYU4) ltac:(unfold zlength, zrepeat; rewrite repeat_length; lia) U0 INU4 DISJ
                  DIF4 DVR4 ERR4 ENV4
                  ltac:(rewrite unsigned_lit by (unfold FZ_RA4, e_fuzz; lia); unfold SITE_TRACES; apply in_or_app; right; left; reflexivity)
                  ltac:(rewrite unsigned_lit by (unfold FZ_RA4, e_fuzz; lia); unfold SITE_TRACES; apply in_or_app; right; right; left; reflexivity)
                  ltac:(rewrite EU32, unsigned_lit by lia; lia)
                  ltac:(rewrite E4, length_app; cbn [length]; unfold LIVE_MAX, FUZZ_LIVE in *; lia)
                  ltac:(rewrite CR3, CR2 in CR4; unfold FUZZ_COST in *; lia)) as TI.
    apply (TI T c7 ltac:(unfold entry_st; exact HA7)). clear TI HA7. intros c8 Hc8.
    destruct Hc8 as (Σ5 & lk2 & v5 & HA8 & LV5 & LK2 & LKP2 & FR5 & SP5 & CR5).
    destruct (unpackA Σ5 _ _ c8 HA8) as (ms8 & (m5 & RS5 & (ART5 & MI5 & ST5) & PR5 & ERR5 & OUT5) & HA8'). clear HA8.
    destruct RS5 as (y0 & y1 & y2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & y3 & y4 & y5 & y6 & F5 & fc5 & ->).
    rewrite EU32 in ST5, PR5.
    rewrite (ret_pc_even FZ_RA4) in HA8' by (unfold FZ_RA4, e_fuzz; first [lia| reflexivity]).
    assert (E5 : rt_live RT Σ5 = lk2 ++ lk1 ++ (U, N) :: (C, N) :: L0) by (rewrite LV5, E4; reflexivity).
    assert (P5 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ5)) by (intros q j H; rewrite LV5; apply in_or_app; right; exact (P4 q j H)).
    assert (INC5 : In (C, N) (rt_live RT Σ5)) by (rewrite LV5; apply in_or_app; right; exact INC4).
    assert (INU5 : In (U, N) (rt_live RT Σ5)) by (rewrite LV5; apply in_or_app; right; exact INU4).
    assert (AF45 : agree_on (FK L0 usp) m4 m5).
    { eapply agree_of_pres_fp; [exact PR5|]. intros x Hx. split; [exact (FK_client L0 _ _ usp x P4 Hx)|].
      cbn [app outside].
      pose proof (FK_not_io Σ4 m4 L0 usp x ART4 P4 SG32 Hx) as (HO & _). split; [| exact HO].
      apply (FK_not_blk Σ4 m4 L0 usp U N x ART4 INU4 ltac:(rewrite SP4, SP3, SP2; exact HSP32)); [| exact Hx].
      intros q j HIn. exists lk1, ((C, N) :: L0). split; [exact E4| apply in_or_app; right; right; exact HIn]. }
    assert (DF45 : agree_on (fun x => ZHL_DIFF_A <= x < ZHL_DIFF_A + 4) m4 m5).
    { eapply agree_of_pres_fp; [exact PR5|]. intros x Hx. split; [right; left; exact (diff_static x Hx)|]. cbn [app outside].
      split; [intros Hu; apply (live_apart Σ4 m4 U N x ART4 INU4); [left; exact (diff_static x Hx)| exact Hu]|].
      apply outside_of_not_in. intros HIo. exact (libfp_diff x Hx (proj2 (proj2 (IO_img x HIo)))). }
    pose proof (fz_w5 usp gp (Z_to_bv 64 FZ_TP) y0 y1 y2 v5 h1 h2 h3 h4 h5 h6 h7 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F5 fc5 m5 N C U) as W5.
    lazymatch type of W5 with evt FZ_SEGS _ ?X =>
      assert (W5' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W5) end. clear W5.
    apply (cps_realizes FZ_SEGS _ _ _ c8 (evtA Σ5 F0 fs0 _ _ W5') HA8'). clear HA8'. intros c9 Hc9.
    destruct (unpackA Σ5 _ _ c9 Hc9) as (ms9 & -> & HA9). clear Hc9.
    (* ---- free(C) ---- *)
    pose proof (FRE Σ5 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA5) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) y0 y1 y2
                  (Z_to_bv 64 N) (Z_to_bv 64 C) (Z_to_bv 64 C) h1 h2 h3 h4 h5 h6 h7 (Z_to_bv 64 U) s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6
                  F5 fc5 m5 C N lo (pm_fd F0 fs0) (pm_ms F0 fs0) INC5 eq_refl TPA ART5 MI5
                  (CO Σ5 m5 ST5 ltac:(rewrite SP5, SP4, SP3, SP2; reflexivity)) (UW _ RA5)) as K5.
    apply (cps_realizes FZ_SEGS _ _ _ c9 K5 ltac:(unfold entry_st; exact HA9)). clear K5 HA9. intros c10 Hc10.
    destruct Hc10 as (Σ6 & v6 & HA10 & LV6 & FR6 & SP6 & CR6).
    destruct (unpackA Σ6 _ _ c10 HA10) as (ms10 & (m6 & RS6 & (ART6 & MI6 & ST6) & PR6) & HA10'). clear HA10.
    destruct RS6 as (z0 & z1 & z2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & z3 & z4 & z5 & z6 & F6 & fc6 & ->).
    rewrite EU32 in ST6, PR6.
    rewrite (ret_pc_even FZ_RA5) in HA10' by (unfold FZ_RA5, e_fuzz; first [lia| reflexivity]).
    assert (POS5 : forall q j, In (q, j) (lk2 ++ lk1 ++ [(U, N)] ++ L0) -> 0 < j).
    { intros q j H. apply in_app_or in H. destruct H as [H|H]; [exact (LKP2 q j H)|]. apply in_app_or in H.
      destruct H as [H|H]; [exact (LKP1 q j H)|]. destruct H as [E|H]; [injection E as <- <-; lia| exact (LIVEP q j H)]. }
    assert (E5' : rt_live RT Σ5 = (lk2 ++ lk1 ++ [(U, N)]) ++ (C, N) :: L0) by (rewrite E5, <- !app_assoc; reflexivity).
    assert (E6 : rt_live RT Σ6 = (lk2 ++ lk1) ++ (U, N) :: L0).
    { rewrite LV6, E5'. rewrite live_remove_mid; [rewrite <- !app_assoc; reflexivity|].
      intros q j H. apply (live_base_ne Σ5 m5 C N q j _ _ ART5 E5' H); [lia|]. apply (POS5 q j). rewrite <- !app_assoc in H. exact H. }
    assert (P6 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ6)) by (intros q j H; rewrite E6; apply in_or_app; right; right; exact H).
    assert (INU6 : In (U, N) (rt_live RT Σ6)) by (rewrite E6; apply in_or_app; right; left; reflexivity).
    assert (AF56 : agree_on (FK L0 usp) m5 m6)
      by (eapply agree_of_pres; [exact PR6|]; intros x Hx; exact (FK_client L0 _ _ usp x P6 Hx)).
    pose proof (fz_w6 usp gp (Z_to_bv 64 FZ_TP) z0 z1 z2 v6 i1 i2 i3 i4 i5 i6 i7 s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 F6 fc6 m6 N C U) as W6.
    lazymatch type of W6 with evt FZ_SEGS _ ?X =>
      assert (W6' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W6) end. clear W6.
    apply (cps_realizes FZ_SEGS _ _ _ c10 (evtA Σ6 F0 fs0 _ _ W6') HA10'). clear HA10'. intros c11 Hc11.
    destruct (unpackA Σ6 _ _ c11 Hc11) as (ms11 & -> & HA11). clear Hc11.
    (* ---- free(U) ---- *)
    pose proof (FRE Σ6 (PMfd F0 fs0) (Z_to_bv 64 FZ_RA6) (Z_to_bv 64 (usp + -32)) gp (Z_to_bv 64 FZ_TP) z0 z1 z2
                  (Z_to_bv 64 N) (Z_to_bv 64 C) (Z_to_bv 64 U) i1 i2 i3 i4 i5 i6 i7 (Z_to_bv 64 U) s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6
                  F6 fc6 m6 U N lo (pm_fd F0 fs0) (pm_ms F0 fs0) INU6 eq_refl TPA ART6 MI6
                  (CO Σ6 m6 ST6 ltac:(rewrite SP6, SP5, SP4, SP3, SP2; reflexivity)) (UW _ RA6)) as K6.
    apply (cps_realizes FZ_SEGS _ _ _ c11 K6 ltac:(unfold entry_st; exact HA11)). clear K6 HA11. intros c12 Hc12.
    destruct Hc12 as (Σ7 & v7 & HA12 & LV7 & FR7 & SP7 & CR7).
    destruct (unpackA Σ7 _ _ c12 HA12) as (ms12 & (m7 & RS7 & (ART7 & MI7 & ST7) & PR7) & HA12'). clear HA12.
    destruct RS7 as (q0 & q1 & q2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & q3 & q4 & q5 & q6 & F7 & fc7 & ->).
    rewrite EU32 in ST7, PR7.
    rewrite (ret_pc_even FZ_RA6) in HA12' by (unfold FZ_RA6, e_fuzz; first [lia| reflexivity]).
    assert (E7 : rt_live RT Σ7 = (lk2 ++ lk1) ++ L0).
    { rewrite LV7, E6. apply live_remove_mid. intros q j H. apply (live_base_ne Σ6 m6 U N q j _ _ ART6 E6 H); [lia|].
      apply (POS5 q j). apply in_app_or in H. destruct H as [H|H].
      - apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H| right; apply in_or_app; left; exact H].
      - apply in_or_app. right. apply in_or_app. right. right. exact H. }
    assert (P7 : forall q j, In (q, j) L0 -> In (q, j) (rt_live RT Σ7)) by (intros q j H; rewrite E7; apply in_or_app; right; exact H).
    assert (AF67 : agree_on (FK L0 usp) m6 m7)
      by (eapply agree_of_pres; [exact PR7|]; intros x Hx; exact (FK_client L0 _ _ usp x P7 Hx)).
    assert (AF17 : agree_on (FK L0 usp) m1 m7).
    { eapply agree_trans; [exact AF13|]. eapply agree_trans; [exact AF34|]. eapply agree_trans; [exact AF45|].
      eapply agree_trans; [exact AF56| exact AF67]. }
    assert (FR7m : fz_frame m7 usp s2 s1 s0 ra).
    { unfold fz_frame in *. apply (rw_cells_agree_nw FZ_SEGS m1 m7); [exact FR1|]. eapply agree_sub; [exact AF17|].
      intros x Hx. left. cbn in Hx. ul. }
    (* ---- the epilogue ---- *)
    pose proof (fz_ret_walk usp (Z_to_bv 64 FZ_RA6) gp (Z_to_bv 64 FZ_TP) q0 q1 q2 (Z_to_bv 64 N) (Z_to_bv 64 C) v7 j1 j2 j3 j4 j5 j6 j7
                  (Z_to_bv 64 U) s3 s4 s5 s6 s7 s8 s9 s10 s11 q3 q4 q5 q6 s2 s1 s0 ra F7 fc7 m7 lo
                  ST7 LOS ltac:(ul) SP16 ltac:(ul) FR7m MI7) as W7.
    lazymatch type of W7 with evt FZ_SEGS _ ?X =>
      assert (W7' : forall ms, eq X ms -> evt FZ_SEGS _ ms) by (intros ms <-; exact W7) end. clear W7.
    apply (cps_realizes FZ_SEGS _ _ _ c12 (evtA Σ7 F0 fs0 _ _ W7') HA12'). clear HA12'. intros c13 Hc13.
    destruct (unpackA Σ7 _ _ c13 Hc13) as (ms13 & (-> & ST8) & HA13). clear Hc13.
    (* the memory facts at the end *)
    assert (AGIO57 : agree_on (in_ranges IO_FP) m5 m7)
      by (eapply agree_trans; [exact (pres_static _ _ _ _ _ _ PR6 io_static)| exact (pres_static _ _ _ _ _ _ PR7 io_static)]).
    apply Hk. exists Σ7, (lk2 ++ lk1). split.
    + eapply conseqA; [exact HA13|]. intros ms <-. exists m7.
      split; [do 16 eexists; reflexivity|].
      split; [split; [exact ART7| split; [exact MI7| exact ST8]]|].
      split.
      { intros a HA HO. destruct (FINAL _ HA HO) as (K1a & FKa). rewrite (AF17 a FKa). apply AG1. exact K1a. }
      split.
      { apply (LIB_agree m m7 LIBm). eapply agree_trans; [eapply agree_sub; [exact AG1| intros x Hx; right; left; exact (proj1 (QLIB x Hx))]|].
        eapply agree_sub; [exact AF17|]. intros x Hx. exact (proj2 (QLIB x Hx)). }
      split.
      { apply (diff_keep m4 m7 dv' DIF4). eapply agree_trans; [exact DF45|].
        eapply agree_trans; [exact (pres_static _ _ _ _ _ _ PR6 diff_static)| exact (pres_static _ _ _ _ _ _ PR7 diff_static)]. }
      split; [exact DVR4|].
      split; [exact (ERR_loc m5 m7 ERR5 AGIO57)|].
      intros so HO. apply (OUT_loc so m5 m7); [| exact AGIO57]. apply OUT5. apply OUT4. apply OUT3. exact HO.
    + split; [rewrite E7; reflexivity|].
      split.
      { unfold leak_ok, FUZZ_LEAK. rewrite length_app. split; [lia|].
        intros p k H. apply in_app_or in H. destruct H as [H|H]; [exact (LKP2 p k H)| exact (LKP1 p k H)]. }
      split; [rewrite FR7, FR6; exact FR5|].
      split; [rewrite SP7, SP6, SP5, SP4, SP3, SP2; reflexivity|].
      rewrite CR7, CR6. rewrite CR3, CR2 in CR4. unfold FUZZ_COST in *. lia.
Qed.

End FuzzCPS.
