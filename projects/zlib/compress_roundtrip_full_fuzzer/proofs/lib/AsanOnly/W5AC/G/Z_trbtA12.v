(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA12.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA12.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b0f25de3403204e448e1cad6567d05f4 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_bt19p.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree2 ubsan_halts.Z.RefBuildTree3 ubsan_halts.Z.GenBitlenModel
  ubsan_halts.Z.GenCodesModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA10.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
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

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].

Definition hideP (P : Prop) : Prop := P.
Ltac hide H := lazymatch type of H with ?T => change T with (hideP T) in H end.
Ltac qlia := sf_clear_big; lia3.
Ltac plia := sf_clear_big; zify_prune_plain; Zify.zify; xlia zchecker.
Local Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; qlia).

Fixpoint bt_cov (lo hi : Z) (W : list (Z * Z)) : Prop :=
  match W with [] => False | (a, b) :: W' => (a <= lo /\ hi <= b) \/ bt_cov lo hi W' end.
Fixpoint bt_allcov (W W' : list (Z * Z)) : Prop :=
  match W with [] => True | (lo, hi) :: W'' => bt_cov lo hi W' /\ bt_allcov W'' W' end.
Lemma bt_cov_outside : forall W lo hi x, bt_cov lo hi W -> outside W x -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros lo hi x Hc Ho; cbn in *; [contradiction|].
  destruct Ho as [Ho1 Ho2]. destruct Hc as [Hc|Hc]; [lia| eapply IH; eauto].
Qed.
Lemma bt_sub_fp_cov : forall W W', bt_allcov W W' -> sub_fp W W'.
Proof.
  induction W as [|[lo hi] W IH]; intros W' H x Hx; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [eapply bt_cov_outside; eauto| apply (IH W' H2 x Hx)].
Qed.
Ltac bt_cov_solve := first [ left; split; plia | right; bt_cov_solve ].
Ltac sub_fp_tac := apply bt_sub_fp_cov; cbn [bt_allcov bt_cov]; repeat (split; [bt_cov_solve|]); exact I.

Ltac transport_after_call_bt segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ assumption | sf_unhide; sub_fp_tac ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.

Local Notation wz := (Z_to_bv 64).

Lemma toff_mod4 : forall t, toff t mod 4 = 0. Proof. destruct t; reflexivity. Qed.

Lemma cb_take : forall (m : mem) (A B : Z) (n k r : nat) (j : list byte),
  rw_cells asegs m A [CB n j] -> (k + r)%nat = n -> B = A + Z.of_nat k ->
  exists j1 j2 : list byte, rw_cells asegs m A [CB k j1] /\ rw_cells asegs m B [CB r j2].
Proof.
  intros m A B n k r j FR Hn ->.
  apply (rw_cells_split_CB asegs _ _ [] n _ [] [k; r]%nat) in FR; [| cbn; lia]. cbn [mk_CB_cells app] in FR.
  apply (proj1 (rw_cells_app _ _ [_] [_])) in FR as [P1 P2]. cbn [cells_size csize] in P2. rewrite Nat.add_0_r in P2.
  do 2 eexists. split; [exact P1| exact P2].
Qed.

Lemma slots_split : forall (m : mem) A jj, rw_cells asegs m A [CB 184 jj] ->
  exists j0 j16 j24 j32 j40 j48 j56 j72 j80 j88 j112 j120 j136 j144 j160 j176 : list byte,
    rw_cells asegs m A [CB 16 j0] /\ rw_cells asegs m (A + 16) [CB 8 j16; CB 8 j24] /\ rw_cells asegs m (A + 32) [CB 8 j32; CB 8 j40; CB 8 j48]
    /\ rw_cells asegs m (A + 56) [CB 16 j56] /\ rw_cells asegs m (A + 72) [CB 8 j72; CB 8 j80] /\ rw_cells asegs m (A + 88) [CB 24 j88]
    /\ rw_cells asegs m (A + 112) [CB 8 j112] /\ rw_cells asegs m (A + 120) [CB 16 j120] /\ rw_cells asegs m (A + 136) [CB 8 j136]
    /\ rw_cells asegs m (A + 144) [CB 16 j144] /\ rw_cells asegs m (A + 160) [CB 16 j160] /\ rw_cells asegs m (A + 176) [CB 8 j176].
Proof.
  intros m A jj FR.
  destruct (cb_take m A (A + 16) 184 16 168 _ FR eq_refl ltac:(lia)) as (j0 & r1 & P0 & R1). clear FR.
  destruct (cb_take m _ (A + 32) 168 16 152 _ R1 eq_refl ltac:(lia)) as (j16 & r2 & P16 & R2). clear R1.
  destruct (cb_take m _ (A + 56) 152 24 128 _ R2 eq_refl ltac:(lia)) as (j32 & r3 & P32 & R3). clear R2.
  destruct (cb_take m _ (A + 72) 128 16 112 _ R3 eq_refl ltac:(lia)) as (j56 & r4 & P56 & R4). clear R3.
  destruct (cb_take m _ (A + 88) 112 16 96 _ R4 eq_refl ltac:(lia)) as (j72 & r5 & P72 & R5). clear R4.
  destruct (cb_take m _ (A + 112) 96 24 72 _ R5 eq_refl ltac:(lia)) as (j88 & r6 & P88 & R6). clear R5.
  destruct (cb_take m _ (A + 120) 72 8 64 _ R6 eq_refl ltac:(lia)) as (j112 & r7 & P112 & R7). clear R6.
  destruct (cb_take m _ (A + 136) 64 16 48 _ R7 eq_refl ltac:(lia)) as (j120 & r8 & P120 & R8). clear R7.
  destruct (cb_take m _ (A + 144) 48 8 40 _ R8 eq_refl ltac:(lia)) as (j136 & r9 & P136 & R9). clear R8.
  destruct (cb_take m _ (A + 160) 40 16 24 _ R9 eq_refl ltac:(lia)) as (j144 & r10 & P144 & R10). clear R9.
  destruct (cb_take m _ (A + 176) 24 16 8 _ R10 eq_refl ltac:(lia)) as (j160 & j176 & P160 & P176). clear R10.
  apply (rw_cells_split_CB asegs _ _ [] 16 _ [] [8; 8]%nat) in P16; [| reflexivity]. cbn [mk_CB_cells app] in P16.
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in P32; [| reflexivity]. cbn [mk_CB_cells app] in P32.
  apply (rw_cells_split_CB asegs _ _ [] 16 _ [] [8; 8]%nat) in P72; [| reflexivity]. cbn [mk_CB_cells app] in P72.
  lazymatch type of P16 with rw_cells _ _ _ [CB _ ?a; CB _ ?b] => lazymatch type of P32 with rw_cells _ _ _ [CB _ ?c; CB _ ?d; CB _ ?e] => lazymatch type of P72 with rw_cells _ _ _ [CB _ ?f; CB _ ?g] =>
    exists j0, a, b, c, d, e, j56, f, g, j88, j112; exists j120, j136, j144, j160, j176 end end end.
  repeat (lazymatch goal with |- _ /\ _ => split end); assumption.
Qed.

Ltac join2 H1 H2 :=
  let J := fresh "J" in
  lazymatch type of H1 with rw_cells _ ?m ?A ?l1 => lazymatch type of H2 with rw_cells _ _ ?B ?l2 =>
    assert (J : rw_cells asegs m A (l1 ++ l2))
      by (apply (proj2 (rw_cells_app m A l1 l2)); split; [exact H1| replace (A + Z.of_nat (cells_size l1)) with B by (cbn [cells_size csize Nat.add]; qlia); exact H2]);
    clear H1 H2; cbn [app] in J; rename J into H1 end end.

Lemma bt2_slots_of : forall (m : mem) A L dsc j136,
  rw_cells asegs m A [C8 (wz (dl_As L + 2047)); C8 (wz dsc); CB 8 j136; C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] ->
  rw_cells asegs m A (bt2_slots L (cells_bytes [C8 (wz dsc); CB 8 j136])).
Proof.
  intros m A L dsc j136 H. unfold bt2_slots.
  pose proof (rw_cells_merge asegs m A [C8 (wz (dl_As L + 2047))] [C8 (wz dsc); CB 8 j136] [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] H) as M.
  cbn [app cells_size csize Nat.add] in M. exact M.
Qed.

Ltac name_groupsA A Hh D G :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : u8arr asegs mm _ (u16s (avct _ _ _)) |- _ => rename H into A end;
    match goal with H : u32arr asegs mm _ _ |- _ => rename H into Hh end;
    match goal with H : u8arr asegs mm _ (av8 _ _) |- _ => rename H into D end;
    match goal with H : rw_cells asegs mm (dl_As _ + 5300) _ |- _ => rename H into G end
  end.

Section REST.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma bt_restA : forall (s : deflate_state) (t : tree_id) (T N dsc Fr : Z) (hh g0 g1 g2 g3 g4 jh js js4 jj : list byte)
    (t0 t1 t2 x8 x9 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct (tree_fc s t) (tree_dl s t) N)) -> u32arr asegs m (dl_As L + 3008) (av32 (ds_heap s) 573) ->
  u8arr asegs m (dl_As L + 5308) (av8 (ds_depth s) 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))] ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) ->
  rw_cells asegs m dsc [C8 (wz T); C4 (wz (max_code s t)); CB 4 hh; C8 (wz (SDA_A t))] ->
  ro_cells asegs m (SDA_A t) (sdA_cells t) ->
  rw_cells asegs m Fr [CB 24 jh] -> rw_cells asegs m (Z.shiftr Fr 3 + SHB) [CB 12 js; CB 4 js4] ->
  rw_cells asegs m (bv_unsigned x9) [CB 184 jj] ->
  mem_inv asegs m ->
  (forall m', munch (WFA L T N dsc x9 Fr) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  bt_safe s t -> T = dl_As L + toff t -> N = tsize t -> dsc = dl_As L + bt_desc t ->
  arr_len (tree_fc s t) = N -> arr_len (tree_dl s t) = N -> arr_len (ds_heap s) = 573 -> arr_len (ds_depth s) = 573 ->
  (dl_As L + 5968 <= 0x10000 \/ 0x5fc000 <= dl_As L) ->
  0x5fc000 <= Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) ->
  (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB ->
  dl_As L + 5968 <= bv_unsigned x9 -> Fr + 128 <= bv_unsigned x9 -> Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9 ->
  bv_unsigned x9 + 184 <= 2^47 -> bv_unsigned x9 mod 8 = 0 ->
  evt asegs (btA_mid_post L s t T N dsc Fr hh x8 x9 gp tp F fc m)
    (MS (mkR (wz BT_RETSM) x9 gp tp t0 t1 t2 x8 x9 (wz Fr) a1 a2 a3 a4 a5 a6 a7 (wz dsc) (wz (dl_As L)) s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz BT_RETSM) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD Gdsc SD HDR SHF FRM MI AM0 SAFE ET EN Edsc LFC LDL LHP LDP BsK F0 F64 FH SEPfs SEPsA SEPfA SH0 SP9 SEPf9 SEPs9 SPH SP8.
  pose proof (munch_refl (WFA L T N dsc x9 Fr) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (toff_tsize t) as Rtt. pose proof (toff_mod4 t) as Rt4. pose proof (bt_desc_facts t) as (Rdsc & Rd8).
  pose proof (RefBuildTree1.elems_range t) as RE. pose proof (RefBuildTree1.tsize_elems t) as EN2.
  pose proof (sd_ml_range t) as RML. pose proof (SDA_A_range t) as RSDA. pose proof (SDA_A_al32 t) as ASDA. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP.
  destruct (Z_tr_bt19p.safe_s0 s t SAFE) as (RFC0 & ROL0 & RSL0). rewrite <- EN in RFC0.
  pose proof (avct_zlength (tree_fc s t) (tree_dl s t) N ltac:(qlia)) as LCT. pose proof (av32_zlength (ds_heap s) 573 ltac:(qlia)) as L32.
  pose proof (av8_zlength (ds_depth s) 573 ltac:(qlia)) as L8.
  assert (ALT : T mod 4 = 0) by (rewrite ET; clear - Rs Rt4; Z.div_mod_to_equations; lia).
  assert (D8 : dsc mod 8 = 0) by (rewrite Edsc; clear - Rs Rd8; Z.div_mod_to_equations; lia).

  zhide. hide BsK. hide SEPfs. hide SEPsA. hide SEPfA.

  assert (SUBB1 : sub_fp [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184)] (WFA L T N dsc x9 Fr))
    by sub_fp_tac.
  assert (SUBB2 : sub_fp [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 56, bv_unsigned x9 + 72); (bv_unsigned x9 + 88, bv_unsigned x9 + 112);
                          (bv_unsigned x9 + 120, bv_unsigned x9 + 136); (bv_unsigned x9 + 144, bv_unsigned x9 + 160)] (WFA L T N dsc x9 Fr))
    by sub_fp_tac.
  assert (SUB1 : sub_fp [(T, T + 4 * N); (dl_As L + 3008, dl_As L + 5881)] (WFA L T N dsc x9 Fr)) by sub_fp_tac.
  assert (SUB2 : sub_fp [(T, T + 4 * N); (dl_As L + 3008, dl_As L + 5968)] (WFA L T N dsc x9 Fr)) by sub_fp_tac.
  assert (SUB23 : sub_fp [(dsc + 8, dsc + 12); (bv_unsigned x9 + 32, bv_unsigned x9 + 160)] (WFA L T N dsc x9 Fr)) by sub_fp_tac.
  assert (SUB3 : sub_fp [(dl_As L + 3008, dl_As L + 5300)] (WFA L T N dsc x9 Fr)) by sub_fp_tac.
  assert (SUB34 : sub_fp [(bv_unsigned x9 + 16, bv_unsigned x9 + 32)] (WFA L T N dsc x9 Fr)) by sub_fp_tac.

  unfold bD_cells in GD. unfold sdA_cells in SD.
  destruct (slots_split m (bv_unsigned x9) jj FRM) as (j0 & j16 & j24 & j32 & j40 & j48 & j56 & j72 & j80 & j88 & j112 & j120 & j136 & j144 & j160 & j176
                                                     & P0 & P16 & P32 & S56 & P72 & S88 & P112 & S120 & P136 & S144 & P160 & S176). clear FRM P0.

  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9, bv_unsigned x9 + 184); (dl_As L + 5300, dl_As L + 5308)] m) as MUp.
  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184)] m) as MUb1.
  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 184);
                          (dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 56, bv_unsigned x9 + 72); (bv_unsigned x9 + 88, bv_unsigned x9 + 112);
                          (bv_unsigned x9 + 120, bv_unsigned x9 + 136); (bv_unsigned x9 + 144, bv_unsigned x9 + 160)] m) as MU12.
  pose proof (conj ARR (conj HPA (conj DPA GD))) as BIG. clear ARR HPA DPA GD.
  pose proof (conj Gdsc (conj GC (conj SD (conj S56 (conj S88 (conj S120 S144)))))) as BIG1. clear Gdsc GC SD S56 S88 S120 S144.
  pose proof (conj P16 (conj P32 (conj P72 (conj P112 P136)))) as BIG2. clear P16 P32 P72 P112 P136.

  callx (bt_proB1 RT AF Σ L LAY INs Fr dsc jh js js4 j176) drop HDR SHF S176.
  1:{ exact HDR. } 1:{ exact SHF. } 1:{ exact S176. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBB1 MU WM AM0). }
  1:{ qlia. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ exact SEPf9. } 1:{ exact SEPs9. }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. }
  match goal with H1 : rw_cells asegs ?mm Fr btF_hdr, H2 : rw_cells asegs ?mm _ (btF_sh0 js4), H3 : rw_cells asegs ?mm (bv_unsigned x9 + 176) _ |- _ =>
    rename H1 into HDR1; rename H2 into SHF1; rename H3 into S176a end.

  destruct BIG1 as (Gdsc & GC & SD & S56 & S88 & S120 & S144).
  lazymatch type of MUb1 with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in Gdsc; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA Edsc Rdsc Rs SP9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in GC; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA Rs SP9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (ro_cells_transport asegs W ma mb) in SD; [| exact MUb1| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F0 SH0 SEPf9 RSDA; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in S56; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in S88; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in S120; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in S144; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9; lia | unfold hideP in *; lia]] end.
  clear MUb1.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(bv_unsigned x9 + 16, bv_unsigned x9 + 160); (dsc + 8, dsc + 12); (T, T + 4 * N); (dl_As L + 3008, dl_As L + 5968)] mm) as MUq;
    pose proof (wmono_refl asegs mm) as WMq end.
  pose proof (conj HDR1 (conj SHF1 (conj S176a P160))) as ENDP. clear HDR1 SHF1 S176a P160.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (bt_proB2 RT AF Σ L LAY INs Fr dsc (SDA_A t) T (max_code s t) (STP_A t) (XP_A t) (sd_extra_base t) (sd_elems t) (sd_max_length t) hh [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]
             j56 j88 j120 j144 (wz (ds_heap_len s)) (wz (ds_heap_max s))) drop GC S56 S88 S120 S144 SD end.
  1:{ exact Gdsc. } 1:{ exact SD. } 1:{ exact GC. } 1:{ exact S56. } 1:{ exact S88. } 1:{ exact S120. } 1:{ exact S144. } 1:{ eassumption. } 1:{ exact (shz_or_sdesc RT AF Σ t). }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUBB2 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. } 1:{ qlia. } 1:{ qlia. } 1:{ clear - BsK RSDA; unfold hideP in BsK; lia. } 1:{ clear - ASDA; unfold zal in ASDA; Z.div_mod_to_equations; lia. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. } 1:{ exact FH. }
  match goal with H1 : rw_cells asegs ?mm (dl_As L + 5300) _, H2 : rw_cells asegs ?mm (bv_unsigned x9 + 56) _, H3 : rw_cells asegs ?mm (bv_unsigned x9 + 88) _,
                   H4 : rw_cells asegs ?mm (bv_unsigned x9 + 120) _, H5 : rw_cells asegs ?mm (bv_unsigned x9 + 144) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename H1 into GC; rename H2 into S56a; rename H3 into S88a; rename H4 into S120a; rename H5 into S144a end.
  destruct BIG as (ARR & HPA & DPA & GD).
  lazymatch type of MUp with munch ?W ?ma ?mb =>
    apply (u8arr_transport asegs W ma mb) in ARR; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - LCT SEPfA SEPsA SP9 ET EN Rtt Rs; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (u32arr_transport asegs W ma mb) in HPA; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - L32 SEPfA SEPsA SP9 Rs; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (u8arr_transport asegs W ma mb) in DPA; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - L8 SEPfA SEPsA SP9 Rs; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in GD; [| exact MUp| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA SP9 Rs; unfold hideP in *; lia | unfold hideP in *; lia]] end.
  clear MUp.
  destruct BIG2 as (P16 & P32 & P72 & P112 & P136).
  lazymatch type of MU12 with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in P16; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in P32; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in P72; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in P112; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in P136; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPf9 SEPs9 SP9; lia | unfold hideP in *; lia]] end.
  clear MU12.

  set (XT := wz T) at 1. replace XT with (wz (T + 4 * 0)) by (subst XT; f_equal; qlia). clear XT.
  set (XE := wz (sd_elems t)) at 1. replace XE with (wz (sd_elems t - 0)) by (subst XE; f_equal; qlia). clear XE.
  reg_as (T + 2) (T + 4 * 0 + 2). reg_as (dl_As L + 5308) (dl_As L + 5308 + 0).
  name_term R1 ER1 (L1 t (Z_tr_bt19p.btX0 s t) 0 (-1)).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (bt_loop1A RT AF Σ L LAY INs (Z.to_nat (sd_elems t) - 1) s t T N (tree_fc s t) (ds_bl_count s) 573 (ds_opt_len s) (ds_static_len s) (max_code s t) R1 mm
                    (tree_dl s t) (ds_heap s) 0 (ds_depth s) 0 (-1)) drop ARR HPA DPA GC LCT L32 L8 end.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB1 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact RFC0. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ unfold Z_tr_bt19p.btX0 in ER1. exact ER1. }
  match goal with H : R1 = (bt_upd _ _ _ ?dl1 ?hp1 ?hl1 _ ?dp1 _ _ _ _, ?mc1) |- _ =>
    rename H into ER1';
    assert (E1 : build_tree_loop1 (Z.to_nat (sd_elems t)) (Z_tr_bt19p.btX0 s t) t (sd_elems t) 0 (-1) = (bt_upd s t (tree_fc s t) dl1 hp1 hl1 573 dp1 (ds_bl_count s) (ds_opt_len s) (ds_static_len s) (max_code s t), mc1))
      by (rewrite <- ER1', ER1; unfold L1; rewrite Z.sub_0_r; reflexivity);
    clear ER1 ER1';
    pose proof (avct_zlength (tree_fc s t) dl1 N ltac:(qlia)) as LCT1; pose proof (av32_zlength hp1 573 ltac:(qlia)) as L32_1; pose proof (av8_zlength dp1 573 ltac:(qlia)) as L8_1 end.

  name_groupsA ARR1 HPA1 DPA1 GC1.
  pose proof S120a as S120b. pose proof P136 as P136b. pose proof S144a as S144b. join2 S120b P136b. join2 S120b S144b. apply bt2_slots_of in S120b.
  lazymatch type of E1 with _ = (?X1, ?mc1) => name_term R2 ER2 (build_tree_loop2 2 X1 t mc1) end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E1 with _ = (bt_upd _ _ _ ?dl1 ?hp1 ?hl1 _ ?dp1 _ _ _ _, ?mc1) =>
    callx (bt_loop2A RT AF Σ L LAY INs s t T N hl1 mc1 (STP_A t) 573 (ds_opt_len s) (ds_static_len s) (max_code s t) (tree_fc s t) dl1 hp1 dp1 (ds_bl_count s) g0 g1 g2 g3 g4 _ R2 mm)
      drop ARR1 HPA1 DPA1 GC1 GD S120b LCT1 L32_1 L8_1 end end.
  1:{ exact ARR1. } 1:{ exact HPA1. } 1:{ exact DPA1. } 1:{ exact GC1. } 1:{ exact GD. } 1:{ exact S120b. } 1:{ exact SP9. } 1:{ exact SPH. }
  1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB2 MU WM AM0). }
  1:{ exact ALT. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ assumption. }
  1:{ apply (stree_viewA_of RT AF Σ t). } 1:{ apply STP_A_mod4. } 1:{ qlia. } 1:{ qlia. } 1:{ exact ROL0. } 1:{ exact RSL0. }
  1:{ exact ER2. }
  match goal with H : R2 = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) |- _ =>
    rename H into ER2'; pose proof ER2' as E2; rewrite ER2 in E2; clear ER2 ER2' R2;
    pose proof (avct_zlength fc2 dl1 N ltac:(qlia)) as LCT2; pose proof (av32_zlength hp2 573 ltac:(qlia)) as L32_2; pose proof (av8_zlength dp2 573 ltac:(qlia)) as L8_2 end.
  match goal with HG : rw_cells asegs _ (dl_As L + 5881) (bD_cells _ _ _ _ _ _ _ _ _) |- _ => unfold bD_cells in HG; rename HG into GD2 end.
  destruct (Z_tr_bt19p.safe_s3 s t SAFE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 E2) as (PQ2 & RDP2 & RFC2 & S7). rewrite <- EN in PQ2, RFC2.
  lazymatch type of E2 with _ = (bt_upd _ _ _ _ _ ?hl2 _ _ _ _ _ _, ?mc2) => assert (Rhl2 : 2 <= hl2 <= sd_elems t) by qlia; assert (Rmc2 : -1 <= mc2 <= sd_elems t) by qlia end.

  name_groupsA ARR2 HPA2 DPA2 GC2.
  join2 P32 S56a. join2 P32 P72. join2 P32 S88a. join2 P32 P112. join2 P32 S120a. join2 P32 P136. join2 P32 S144a. rename P32 into FRS.
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
    callx (bt_glue23 RT AF Σ L LAY INs T hl2 (STP_A t) mc2 dsc (max_code s t) (SDA_A t) Fr hh j32 j40 j48 j72 j80 j112 j136) drop FRS Gdsc end.
  1:{ exact FRS. } 1:{ exact Gdsc. } 1:{ eassumption. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB23 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. }
  match goal with H1 : rw_cells asegs ?mm (bv_unsigned x9 + 32) _, H2 : rw_cells asegs ?mm dsc _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H1 into G23; rename H2 into Gdsc3 end.
  lazymatch type of E2 with _ = (bt_upd _ _ _ _ _ ?hl2 _ _ _ _ _ _, _) => rewrite (Z.shiftr_div_pow2 hl2 1) by qlia; change (2 ^ 1) with 2 end.

  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
    name_term R3 ER3 (build_tree_loop3 (Z.to_nat (hl2 / 2)) (bt_upd s t fc2 dl1 hp2 hl2 573 dp2 (ds_bl_count s) ol2 sl2 mc2) t (hl2 / 2));
    pose proof ER3 as ER3S; replace (Z.to_nat (hl2 / 2)) with (S (Z.to_nat (hl2 / 2) - 1)) in ER3S by (clear - Rhl2; Z.div_mod_to_equations; lia) end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
    callx (bt_loop3A RT AF Σ L LAY INs (Z.to_nat (hl2 / 2) - 1) s t T N hl2 573 (hl2 / 2) fc2 dl1 hp2 dp2 (ds_bl_count s) ol2 sl2 mc2 R3 mm) drop HPA2 DPA2 GC2 L32_2 end end.
  1:{ exact HPA2. } 1:{ exact DPA2. } 1:{ exact GC2. }
  1:{ eapply ct_readable_rw; [exact ARR2| qlia| qlia| cbn [disjoint_from]; qlia]. }
  1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB3 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ assumption. }
  1:{ exact PQ2. } 1:{ exact RFC2. } 1:{ exact RDP2. } 1:{ qlia. } 1:{ clear - Rhl2; Z.div_mod_to_equations; lia. } 1:{ qlia. } 1:{ exact ER3S. }
  match goal with H : R3 = bt_upd _ _ _ _ ?hp3 _ _ _ _ _ _ _ |- _ =>
    rename H into E3; clear ER3S; pose proof (av32_zlength hp3 573 ltac:(qlia)) as L32_3 end.

  name_groupsA ARR3 HPA3 DPA3 GC3.
  join2 P16 G23. rename P16 into FRS4.
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
  lazymatch type of FRS4 with rw_cells _ _ _ (_ :: _ :: g23_slots_out _ _ _ _ ?w32) =>
    callx (bt_glue34 RT AF Σ L LAY INs T hl2 Fr dsc mc2 (sd_elems t) w32 j16 j24) drop FRS4 GC3 end end.
  1:{ exact FRS4. } 1:{ eassumption. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB34 MU WM AM0). }
  1:{ exact GC3. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. }
  match goal with H1 : rw_cells asegs ?mm (bv_unsigned x9 + 16) _, H2 : rw_cells asegs ?mm (dl_As L + 5300) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H1 into G34; rename H2 into GC4 end.

  lazymatch type of E3 with R3 = ?X3 => name_term R4 ER4 (build_tree_loop4 573 X3 t (sd_elems t)) end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E3 with R3 = bt_upd _ _ ?fc2 ?dl1 ?hp3 ?hl2 _ ?dp2 _ ?ol2 ?sl2 ?mc2 =>
    callx (bt_loop4A RT AF Σ L LAY INs 573 s t T N hl2 573 (sd_elems t) fc2 dl1 hp3 dp2 (ds_bl_count s) ol2 sl2 mc2 R4 mm) drop ARR3 HPA3 DPA3 GC4 LCT2 L8_2 L32_3 end end.
  1:{ exact ARR3. } 1:{ exact HPA3. } 1:{ exact DPA3. } 1:{ exact GC4. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB1 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. }
  1:{ assumption. } 1:{ exact RFC2. } 1:{ exact RDP2. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact ER4. }
  match goal with H : R4 = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ _ _ _ |- _ =>
    rename H into ER4'; pose proof ER4' as E4; rewrite ER4 in E4; clear ER4 ER4';
    pose proof (avct_zlength fc4 dl4 N ltac:(qlia)) as LCT4; pose proof (av32_zlength hp4 573 ltac:(qlia)) as L32_4; pose proof (av8_zlength dp4 573 ltac:(qlia)) as L8_4 end.

  lazymatch type of E4 with _ = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ ?ol2 ?sl2 ?mc2 =>
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3 E4 ltac:(assumption) ltac:(qlia)) as (RHP7 & RDL7 & OK1 & OK23 & LEN15) end.
  rewrite <- EN in RHP7, RDL7. clear S7.
  pose proof E3 as E3x. rewrite ER3 in E3x.
  pose proof (Z_tr_bt19p.build_tree_flat s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 E2 E3x E4) as EBT.

  name_groupsA ARR4 HPA4 DPA4 GC5.
  match goal with H1 : rw_cells asegs ?mm (bv_unsigned x9 + 16) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H1 into G34o end.
  unfold g34_slots_out, g23_slots_out in G34o. cbn [app] in G34o.
  destruct ENDP as (HDR1 & SHF1 & S176a & P160). unfold btF_hdr in HDR1. unfold btF_sh0 in SHF1.
  lazymatch type of MUq with munch ?W ?ma ?mb =>
    apply (rw_cells_transport asegs W ma mb) in HDR1; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SEPf9 SEPfA Edsc Rdsc ET EN Rtt Rs; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in SHF1; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SEPs9 SEPsA Edsc Rdsc ET EN Rtt Rs; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport asegs W ma mb) in S176a; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SP9 Edsc Rdsc ET EN Rtt Rs; lia | lia]];
    apply (rw_cells_transport asegs W ma mb) in P160; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SP9 Edsc Rdsc ET EN Rtt Rs; lia | lia]] end.
  clear MUq WMq.
  join2 G34o P160. join2 G34o S176a.
  unfold al4R.
  lazymatch type of GD2 with rw_cells _ _ _ [CB 7 ?k0; _; _; _; _; CB 4 ?k1; _; _; _; _; _; CB 2 ?k2; _; CB 4 ?k3; _; _; CB 4 ?k4; _] =>
  lazymatch type of G34o with rw_cells _ _ _ (C8 ?w16 :: C8 ?w24 :: C8 ?w32 :: _) =>
  lazymatch type of E4 with _ = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ ?ol2 ?sl2 ?mc2 =>
  lazymatch goal with |- evt _ _ (MS (mkR ?v1 _ _ _ ?v5 _ _ _ _ ?v10 _ _ _ ?v14 _ ?v16 ?v17 _ ?v19 _ ?v21 ?v22 ?v23 _ ?v25 _ _ _ (wz ?nd) _ ?v31) _ _ _ _ ?mm _) =>
    apply evt_done; unfold btA_mid_post;
    exists v1, v5, v10, v14, v16, v17, v19, v21, v22, v23, v25, v31, w16, w24, w32; exists fc4, dl4, hp4, dp4, hm4, mc2, ol2, sl2, nd, k0, k1, k2, k3, k4, js4, j160; exists mm end end end end.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  split; [unfold btA_slots, g34_slots_out, g23_slots_out; cbn [app]; exact G34o|].
  split; [unfold btF_hdr; exact HDR1|]. split; [unfold btF_sh0; exact SHF1|].
  split; [exact ARR4|]. split; [exact HPA4|]. split; [exact DPA4|]. split; [exact GC5|]. split; [unfold bD_cells; exact GD2|]. split; [exact Gdsc3|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [qlia|].
  split; [exact RHP7|]. split; [exact RDL7|]. split; [assumption|]. split; [assumption|]. split; [qlia|]. split; [qlia|].
  split; [exact OK1|]. split; [exact OK23|]. split; [exact LEN15| exact EBT].
Qed.
End REST.
