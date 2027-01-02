(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA2.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 3368a31ff1c9892e963cd2f58d5c5221 *)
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
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.RefBuildTree2 ubsan_halts.Z.GenBitlenModel.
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

Local Notation wz := (Z_to_bv 64).

Definition BT_L2 : Z := (symaddr (Symbols.Asan.s_build_tree + 0x13b4)%Z).
Definition BT_L2X : Z := (symaddr (Symbols.Asan.s_build_tree + 0x334)%Z).

Definition bD_cells (L : dlay) (s : deflate_state) (OL SL : Z) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz OL); C8 (wz SL); C4 (wz (ds_matches s)); C4 (wz (ds_insert s)); C2 (wz (ds_bi_buf s)); CB 2 h2; C4 (wz (ds_bi_valid s)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Lemma lxor_sign : forall a, 0 <= a < 2^63 -> Z.lxor a (2^63) = a + 2^63.
Proof.
  intros a H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 63 n) as [<-|]; [|apply andb_false_r].
  rewrite andb_true_r. rewrite Z.testbit_false by lia. rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma l2node_maskA : forall mc, -1 <= mc < 2^31 - 1 ->
  Z.land ((0 + - Z.b2z (Z.lxor (mc mod 18446744073709551616) 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1)
  = (if mc <? 2 then mc + 1 else 0).
Proof.
  intros mc H. destruct (Z.eq_dec mc (-1)) as [->|N1]; [reflexivity|]. destruct (Z.eq_dec mc 0) as [->|N0]; [reflexivity|]. destruct (Z.eq_dec mc 1) as [->|N2]; [reflexivity|].
  rewrite (Z.mod_small mc) by lia. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_ge mc 2)) by lia. reflexivity.
Qed.
Lemma l2node_maskA_ge : forall mc, 2 <= mc < 2^31 - 1 ->
  Z.land ((0 + - Z.b2z (Z.lxor mc 9223372036854775808 <? 9223372036854775810)) mod 18446744073709551616) (mc + 1) = 0.
Proof.
  intros mc H. change 9223372036854775808 with (2^63). rewrite lxor_sign by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma swrap32_succ_m1 : forall mc, -1 <= mc < 2^31 - 1 -> bv_swrap 32 (mc mod 18446744073709551616 + 1) = mc + 1.
Proof.
  intros mc H. destruct (Z.eq_dec mc (-1)) as [->|NE]; [reflexivity|].
  rewrite Z.mod_small by lia. apply ZG_dkit.bv_swrap32_id. lia.
Qed.

Section BT2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition stree_viewA (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true /\ shz_or RT Σ stp 12
      /\ forall mm node, mem_inv asegs mm -> 0 <= node < 3 ->
           ov_read_bytes asegs mm (wa (stp + node * 4 + 2)) 2 = Some (le2 (wz (stree_Len t node))) /\ 0 <= stree_Len t node < 16).

Definition abt2R (L : dlay) (T HL mc stp : Z) (x1 sp x5 x8 x9 x10 x15 x17 x22 x23 x24 x25 x29 x30 : word) (gp tp : word) :=
  mkR x1 sp gp tp x5 (wz 1) (wz (Z.shiftr (dl_As L + 5912) 3 + SHB)) x8 x9 x10 (wz (dl_As L + 5300)) (wz HL) (wz (dl_As L + 3008)) (wz 2) x15 (wz stp) x17
      (wz T) (wz (Z.shiftr (dl_As L + 5920) 3 + SHB)) (wz (dl_As L + 5912)) (wz mc) x22 x23 x24 x25 (wz SHB) (wz mc) (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) x29 x30 (wz (dl_As L + 5308)).

Notation Wbt2 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Definition bt_l2A_post (L : dlay) (s : deflate_state) (T N stp : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL mc : Z)
    (x1 sp x5 x8 x9 x15 x17 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x22 h0 h1 h2 h3 h4 pcx m',
    ms' = MS (abt2R L T HL mc stp x1 sp x5 x8 x9 x10 x15 x17 x22 x23 x24 x25 x29 x30 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wbt2 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ ((pcx = BT_L2 /\ HL < 2) \/ (pcx = BT_L2X /\ 2 <= HL)).

Ltac ul2_closeA ARR HPA DPA GC GD :=
  let K3 := fresh "K3" in
  zstep; sl; zs2; zstep;
  zstep; br_cases K3; [|zstep];
  (apply evt_done; unfold bt_l2A_post, abt2R, bD_cells, BT_L2, BT_L2X; do 9 eexists;
   split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [exact ARR|]; split; [exact HPA|]; split; [exact DPA|];
   split; [exact GC|]; split; [close_cells GD|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).

Lemma bt_l2A_iter : forall (s : deflate_state) (t : tree_id) (T N HL mc stp HM OL SL node mc' : Z) (FC DL HP DP : arr) (h0 h1 h2 h3 h4 : list byte) (m0 : mem)
    (x1 sp x5 x8 x9 x10 x15 x17 x22 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m0 (bv_unsigned x9 + 152) [C8 (wz (dl_As L + 5920))] -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  mem_inv asegs m -> munch (Wbt2 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt2 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 3 <= N -> arr_len FC = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  stree_viewA t stp -> stp mod 4 = 0 -> 0 <= HL < 2 -> -1 <= mc < 286 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  (node, mc') = l2node mc ->
  evt asegs (bt_l2A_post L s T N stp (arr_set FC node (wrap16 1)) DL (arr_set HP (HL + 1) node) (HL + 1) HM (arr_set DP node (wrap8 0))
               (wrap64 (OL - 1)) (if stree_has t then wrap64 (SL - stree_Len t node) else SL) mc'
               x1 sp x5 x8 x9 x15 x17 x23 x24 x25 x29 x30 gp tp F fc m0)
      (MS (abt2R L T HL mc stp x1 sp x5 x8 x9 x10 x15 x17 x22 x23 x24 x25 x29 x30 gp tp) F (wz BT_L2) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD F152 SP9 SPH MI MU WM AM AL4 RT1 RT2 RN LFC LHP LDP SV ALS RHL Rmc ROL RSL ENODE.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold abt2R, BT_L2, bD_cells in *.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  assert (En : node = (if mc <? 2 then mc + 1 else 0) /\ mc' = (if mc <? 2 then mc + 1 else mc)).
  { unfold l2node in ENODE. destruct (mc <? 2); inversion ENODE; auto. }
  destruct En as [En Emc']. assert (Rnode : 0 <= node < 3) by (rewrite En; destruct (Z.ltb_spec mc 2); lia).
  assert (Rstp : 0 <= stp < 2^32) by (destruct SV as [[-> _]|(R & _)]; lia).
  apply (rw_cells_transport asegs _ _ _ _ _ F152) in MU as F152'; [| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia].
  zs2.
  rewrite swrap32_succ_m1 by lia. zstep.
  zstep. br_cases K.
  -
    rewrite (proj2 (Z.ltb_lt _ _) K) in En, Emc'. subst node mc'.
    zstep. sl. zs2. zs. zstep. shl_norm. zstep.
    ck3. sl.
    zstep. zstep. zstep.
    rewrite l2node_maskA by lia. rewrite (proj2 (Z.ltb_lt _ _) K).
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) (mc + 1) ltac:(reflexivity).
    zstep. shl_norm. zstep. ck3. sl.
    ct_store_fc ARR FC DL N T (mc + 1) (wrap16 1) ltac:(reflexivity).
    zstep. ck3. sl.
    pb_store DPA DP 573 (dl_As L + 5308) (mc + 1) (wrap8 0) ltac:(reflexivity).
    zstep. sl. zs. zstep. zs.
    zstep. destruct SV as [[Es Eh]|(Rs0 & Eh & ORst & RDS)]; rewrite Eh.
    + subst stp. br_true. ul2_closeA ARR HPA DPA GC GD.
    + br_false. lazymatch goal with H : mem_inv asegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm (mc + 1) H ltac:(lia)) as [RDl Rsl] end.
      zstep. zstep. ck3. sl. zstep. sl.
      zs. rewrite zx16_small by lia. zstep. zs. zstep. zs.
      ul2_closeA ARR HPA DPA GC GD.
  -
    rewrite (proj2 (Z.ltb_ge _ _)) in En, Emc' by lia. subst node mc'.
    zstep.
    zstep. sl. zs2. zs. zstep. shl_norm. zstep.
    ck3. sl.
    zstep. zstep. zstep.
    rewrite l2node_maskA_ge by lia.
    h32_store HPA HP 573 (dl_As L + 3008) (HL + 1) 0 ltac:(reflexivity).
    zstep. shl_norm. zstep. ck3. sl.
    ct_store_fc ARR FC DL N T 0 (wrap16 1) ltac:(reflexivity).
    zstep. ck3. sl.
    pb_store DPA DP 573 (dl_As L + 5308) 0 (wrap8 0) ltac:(reflexivity).
    zstep. sl. zs. zstep. zs.
    zstep. destruct SV as [[Es Eh]|(Rs0 & Eh & ORst & RDS)]; rewrite Eh.
    + subst stp. br_true. ul2_closeA ARR HPA DPA GC GD.
    + br_false. lazymatch goal with H : mem_inv asegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (RDS mm 0 H ltac:(lia)) as [RDl Rsl] end.
      change (0 * 4) with 0 in RDl. replace (stp + 0 + 2) with (stp + 2) in RDl by lia.
      zstep. zstep. ck3. sl. zstep. sl.
      zs. rewrite zx16_small by lia. zstep. zs. zstep. zs.
      ul2_closeA ARR HPA DPA GC GD.
Qed.

Definition bt_loop2A_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL mc stp : Z) (DL BC : arr) (HM MC : Z) (R : deflate_state * Z)
    (x1 sp x8 x9 x15 x17 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x13 x14 x19 x21 x22 x31 h0 h1 h2 h3 h4 FC' HP' HL' DP' OL' SL' mc' m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 (wz (dl_As L + 5300)) (wz HL') x13 x14 x15 (wz stp) x17 (wz T) x19 (wz (dl_As L + 5912)) x21 x22 x23 x24 x25
                  (wz SHB) (wz mc') (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) x29 x30 x31) F (wz BT_L2X) fc None m' (seg_rom asegs)
    /\ munch (Wbt2 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC' DL N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM)] /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ R = (bt_upd s t FC' DL HP' HL' HM DP' BC OL' SL' MC, mc')
    /\ arr_len FC' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ HL' = Z.max HL 2 /\ -1 <= mc' <= Z.max mc 2 /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64.

Definition bt2_slots (L : dlay) (j : list byte) : list cell := [C8 (wz (dl_As L + 2047)); CB 16 j; C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))].

Lemma bt_loop2A : forall (s : deflate_state) (t : tree_id) (T N HL mc stp HM OL SL MC : Z) (FC DL HP DP BC : arr) (h0 h1 h2 h3 h4 j : list byte) (R : deflate_state * Z) (m0 : mem)
    (x1 sp x8 x9 x10 x14 x15 x17 x21 x22 x23 x24 x25 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells asegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  rw_cells asegs m0 (bv_unsigned x9 + 120) (bt2_slots L j) -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  mem_inv asegs m -> munch (Wbt2 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wbt2 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 3 <= N -> arr_len FC = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  stree_viewA t stp -> stp mod 4 = 0 -> 0 <= HL < 2^31 -> -1 <= mc < 286 -> 0 <= OL < 2^64 -> 0 <= SL < 2^64 ->
  R = build_tree_loop2 2 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t mc ->
  evt asegs (bt_loop2A_post L s t T N HL mc stp DL BC HM MC R x1 sp x8 x9 x15 x17 x23 x24 x25 x29 x30 gp tp F fc m0)
      (MS (abt1R L T (sd_elems t) (sd_elems t) mc x1 sp x8 x9 x10 x14 x15 (wz stp) x17 (wz T) (wz (dl_As L + 5912)) x21 x22 x23 x24 x25 x29 x30 gp tp) F (wz BT_L1X) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD FRS SP9 SPH MI MU WM AM AL4 RT1 RT2 RN LFC LHP LDP SV ALS RHL Rmc ROL RSL ER.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  unfold abt1R, BT_L1X.
  zstep. zstep. if_true. zs2. zstep.
  zstep. br_cases K.
  -
    rewrite RefBuildTree2.L2_out in ER by lia.
    apply evt_done. unfold bt_loop2A_post. do 23 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|].
    split; [exact GC|]. split; [exact GD|]. split; [exact ER|].
    split; [exact LFC|]. split; [exact LHP|]. split; [exact LDP|]. split; [lia|]. split; [lia|]. split; [exact ROL| exact RSL].
  -
    zstep.
    apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add bt2_slots]; lia]. unfold bt2_slots in FR.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zs2. zstep. zstep. zstep. zstep. zstep.
    clear FR.
    rewrite RefBuildTree2.L2_step in ER by lia. destruct (RefBuildTree2.l2node mc) as [node mc1] eqn:E1. symmetry in E1.
    assert (Rn1 : -1 <= mc1 <= Z.max mc 2) by (unfold RefBuildTree2.l2node in E1; destruct (Z.ltb_spec mc 2); inversion E1; lia).
    assert (ROL1 : 0 <= wrap64 (OL - 1) < 2^64) by apply wrap64_range.
    assert (RSL1 : 0 <= (if stree_has t then wrap64 (SL - stree_Len t node) else SL) < 2^64) by (destruct (stree_has t); [apply wrap64_range| exact RSL]).
    assert (F152 : rw_cells asegs m0 (bv_unsigned x9 + 152) [C8 (wz (dl_As L + 5920))]).
    { unfold bt2_slots in FRS. pose proof (proj2 (proj1 (Zh_kit.rw_cells_app _ _ [_; _; _] _) FRS)) as X.
      match type of X with rw_cells _ _ ?a _ => replace a with (bv_unsigned x9 + 152) in X by (cbn; lia) end. exact X. }
    callA (bt_l2A_iter s t T N HL mc stp HM OL SL node mc1 FC DL HP DP h0 h1 h2 h3 h4 m0).
    1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ exact GD. } 1:{ exact F152. } 1:{ exact SP9. } 1:{ exact SPH. }
    1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact AL4. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
    1:{ exact LFC. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact SV. } 1:{ exact ALS. } 1:{ lia. } 1:{ exact Rmc. } 1:{ exact ROL. } 1:{ exact RSL. } 1:{ exact E1. }
    clear MU WM MI ARR HPA DPA GC GD.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> K1]|[-> K1]] end.
    +
      rewrite RefBuildTree2.L2_step in ER by lia. destruct (RefBuildTree2.l2node mc1) as [node2 mc2] eqn:E2. symmetry in E2.
      assert (Rn2 : -1 <= mc2 <= Z.max mc 2) by (unfold RefBuildTree2.l2node in E2; destruct (Z.ltb_spec mc1 2); inversion E2; lia).
      unfold BT_L2.
      match goal with HT : u8arr asegs ?mm T _, HA : u32arr asegs ?mm _ _, HD : u8arr asegs ?mm (dl_As L + 5308) _, HG : rw_cells asegs ?mm (dl_As L + 5300) _,
                       HGD : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells _ _ _ _ ?g0 ?g1 ?g2 ?g3 ?g4), MUr : munch _ m0 ?mm, WMr : wmono asegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        callA (bt_l2A_iter s t T N (HL + 1) mc1 stp HM (wrap64 (OL - 1)) (if stree_has t then wrap64 (SL - stree_Len t node) else SL) node2 mc2
                (arr_set FC node (wrap16 1)) DL (arr_set HP (HL + 1) node) (arr_set DP node (wrap8 0)) g0 g1 g2 g3 g4 m0);
        [exact HT| exact HA| exact HD| exact HG| exact HGD| exact F152| exact SP9| exact SPH| eassumption| exact MUr| exact WMr| exact AM| exact AL4| exact RT1| exact RT2| exact RN
        | rewrite arr_len_set; exact LFC| rewrite arr_len_set; exact LHP| rewrite arr_len_set; exact LDP| exact SV| exact ALS| lia| lia| exact ROL1| exact RSL1| exact E2|] end.
      match goal with H : _ \/ _ |- _ => destruct H as [[-> K2]|[-> K2]] end; [exfalso; lia|].
      cbn [build_tree_loop2] in ER.
      apply evt_done. unfold bt_loop2A_post, abt2R. do 23 eexists.
      split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|]. split; [exact ER|].
      split; [rewrite !arr_len_set; exact LFC|]. split; [rewrite !arr_len_set; exact LHP|]. split; [rewrite !arr_len_set; exact LDP|].
      split; [lia|]. split; [lia|]. split; [apply wrap64_range|]. destruct (stree_has t); [apply wrap64_range| exact RSL].
    + rewrite RefBuildTree2.L2_out in ER by lia.
      apply evt_done. unfold bt_loop2A_post, abt2R. do 23 eexists.
      split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|]. split; [exact ER|].
      split; [rewrite !arr_len_set; exact LFC|]. split; [rewrite !arr_len_set; exact LHP|]. split; [rewrite !arr_len_set; exact LDP|].
      split; [lia|]. split; [lia|]. split; [exact ROL1| exact RSL1].
Qed.
End BT2.
