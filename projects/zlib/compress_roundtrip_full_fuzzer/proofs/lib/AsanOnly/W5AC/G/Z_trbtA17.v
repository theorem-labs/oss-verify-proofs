(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA17.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA17.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b4963e79782d2fede7c8e4228c0ad606 *)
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
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.SendModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA16.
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition G3_OHEAD : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1514)%Z).
Definition G3_OLATCH : Z := (symaddr (Symbols.Asan.s_build_tree + 0x150c)%Z).
Definition G3I_HEAD : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1550)%Z).
Definition GC_ENTRY : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1624)%Z).

Lemma g3i_model : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h R m_,
  R = gen_bitlen_loop3i (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  R = (if MC <? m_ then gen_bitlen_loop3i f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n (h - 1)
       else if arr_get DL m_ =? bits then gen_bitlen_loop3i f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (n - 1) (h - 1)
       else gen_bitlen_loop3i f (bt_upd s t FC (arr_set DL m_ (wrap16 bits)) HP HL HM DP BC (wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_)) SL MC) t MC bits (n - 1) (h - 1)).
Proof.
  intros until m_. intros ER Hn Em. rewrite GL3i_step in ER. rewrite (proj2 (Z.eqb_neq n 0) Hn) in ER. cbn [negb] in ER.
  rewrite GB3i_flat in ER. rewrite <- Em in ER.
  destruct (MC <? m_); [exact ER|]. destruct (arr_get DL m_ =? bits); exact ER.
Qed.
Lemma g3i_ok_step : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h m_,
  gb3i_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  1 <= h <= 573 /\ 0 <= m_ < 573
  /\ (if MC <? m_ then gb3i_ok t MC f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n (h - 1)
      else if arr_get DL m_ =? bits then gb3i_ok t MC f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits (n - 1) (h - 1)
      else gb3i_ok t MC f (bt_upd s t FC (arr_set DL m_ (wrap16 bits)) HP HL HM DP BC (wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_)) SL MC) bits (n - 1) (h - 1)).
Proof.
  intros until m_. intros OK Hn Em. cbn [gb3i_ok] in OK. rewrite (proj2 (Z.eqb_neq n 0) Hn) in OK. cbn [negb] in OK.
  destruct OK as (A & B & C). rewrite bt_heap_get in B. rewrite <- Em in B. split; [exact A|]. split; [exact B|].
  rewrite GB3i_flat in C. rewrite <- Em in C.
  destruct (MC <? m_); [exact C|]. destruct (arr_get DL m_ =? bits); exact C.
Qed.
Lemma if_negb_false : forall (A : Type) (a b : A), (if negb false then a else b) = a.
Proof. reflexivity. Qed.
Lemma gb3_ok_S : forall t MC f X bits h,
  gb3_ok t MC (S f) X bits h =
  (if negb (bits =? 0) then
     gb3i_ok t MC 574 X bits (bl_count_get X bits) h
     /\ (let '(X', h') := gen_bitlen_loop3i 574 X t MC bits (bl_count_get X bits) h in gb3_ok t MC f X' (bits - 1) h')
   else True).
Proof. reflexivity. Qed.
Lemma g3_model : forall s t FC DL HP HL HM DP BC OL SL MC f bits h R,
  R = gen_bitlen_loop3 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits h -> bits <> 0 ->
  R = (let '(X', h') := gen_bitlen_loop3i 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (arr_get BC bits) h in gen_bitlen_loop3 f X' t MC (bits - 1) h').
Proof.
  intros until R. intros ER Hb. rewrite GL3_step in ER. rewrite (proj2 (Z.eqb_neq bits 0) Hb) in ER. rewrite if_negb_false in ER.
  rewrite bt_bl_count_get in ER. exact ER.
Qed.
Lemma g3_ok_step : forall s t FC DL HP HL HM DP BC OL SL MC f bits h,
  gb3_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits h -> bits <> 0 ->
  gb3i_ok t MC 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits (arr_get BC bits) h
  /\ (let '(X', h') := gen_bitlen_loop3i 574 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits (arr_get BC bits) h in gb3_ok t MC f X' (bits - 1) h').
Proof.
  intros until h. intros OK Hb. rewrite gb3_ok_S in OK. rewrite (proj2 (Z.eqb_neq bits 0) Hb) in OK. rewrite if_negb_false in OK.
  rewrite bt_bl_count_get in OK. exact OK.
Qed.
Definition g3_DL (DL : arr) (mc m_ bits : Z) : arr := if (mc <? m_) || (arr_get DL m_ =? bits) then DL else arr_set DL m_ (wrap16 bits).
Definition g3_OL (FC DL : arr) (OL mc m_ bits : Z) : Z :=
  if (mc <? m_) || (arr_get DL m_ =? bits) then OL else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_).
Definition g3_n (mc m_ n : Z) : Z := if mc <? m_ then n else n - 1.
Lemma g3i_model' : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h R m_,
  R = gen_bitlen_loop3i (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t MC bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  R = gen_bitlen_loop3i f (bt_upd s t FC (g3_DL DL MC m_ bits) HP HL HM DP BC (g3_OL FC DL OL MC m_ bits) SL MC) t MC bits (g3_n MC m_ n) (h - 1).
Proof.
  intros until m_. intros ER Hn Em. pose proof (g3i_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER Hn Em) as E. unfold g3_DL, g3_OL, g3_n.
  destruct (MC <? m_); [exact E|]. destruct (arr_get DL m_ =? bits); exact E.
Qed.
Lemma g3i_ok_step' : forall s t FC DL HP HL HM DP BC OL SL MC f bits n h m_,
  gb3i_ok t MC (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) bits n h -> n <> 0 -> m_ = arr_get HP (h - 1) ->
  1 <= h <= 573 /\ 0 <= m_ < 573
  /\ gb3i_ok t MC f (bt_upd s t FC (g3_DL DL MC m_ bits) HP HL HM DP BC (g3_OL FC DL OL MC m_ bits) SL MC) bits (g3_n MC m_ n) (h - 1).
Proof.
  intros until m_. intros OK Hn Em. destruct (g3i_ok_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OK Hn Em) as (A & B & C). split; [exact A|]. split; [exact B|].
  unfold g3_DL, g3_OL, g3_n. destruct (MC <? m_); [exact C|]. destruct (arr_get DL m_ =? bits); exact C.
Qed.
Lemma g3_DL_len : forall DL mc m_ bits, arr_len (g3_DL DL mc m_ bits) = arr_len DL.
Proof. intros. unfold g3_DL. destruct (_ || _); [reflexivity| apply arr_len_set]. Qed.
Lemma g3_DL_range : forall DL mc m_ bits n, (forall j, 0 <= j < n -> 0 <= arr_get DL j < 65536) -> forall j, 0 <= j < n -> 0 <= arr_get (g3_DL DL mc m_ bits) j < 65536.
Proof. intros DL mc m_ bits n H. unfold g3_DL. destruct (_ || _); [exact H| apply arr_set_range16; exact H]. Qed.
Lemma g3_OL_range : forall FC DL OL mc m_ bits, 0 <= OL < 2^64 -> 0 <= g3_OL FC DL OL mc m_ bits < 2^64.
Proof. intros. unfold g3_OL. destruct (_ || _); [assumption| apply wrap64_range]. Qed.
Lemma wz_mulmod : forall a b c, wz (a mod 18446744073709551616 * b + c) = wz (wrap64 (c + a * b)).
Proof.
  intros a b c. apply Z_to_bv_eqm. rewrite wrap64_mod, Z.mod_mod by lia. change 18446744073709551616 with (2^64).
  rewrite (Z.add_comm c). rewrite Z.add_mod by lia. rewrite (Z.mul_mod (a mod 2^64) b) by lia. rewrite Z.mod_mod by lia.
  rewrite <- Z.mul_mod by lia. rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Definition ag3R (L : dlay) (T bits n h mc A3 stp xp Fr : Z) (sp x5 x6 x7 x8 x9 x11 x17 x19 x28 x29 x30 x31 gp tp : word) :=
  mkR (wz xp) sp gp tp x5 x6 x7 x8 x9 (wz A3) x11 (wz (dl_As L + 3004)) (wz h) (wz (dl_As L + 3004)) (wz (Z.shiftr (dl_As L + 5912) 3 + SHB)) (wz n) x17
      (wz T) x19 (wz (dl_As L + 5912)) (wz stp) (wz bits) (wz T) (wz (dl_As L + 2976)) (wz mc) (wz SHB) (wz Fr) x28 x29 x30 x31.
Definition ag3oR (L : dlay) (T bits h mc stp xp Fr : Z) (sp x5 x6 x7 x8 x9 x10 x11 x16 x17 x19 x28 x29 x30 x31 gp tp : word) :=
  mkR (wz xp) sp gp tp x5 x6 x7 x8 x9 x10 x11 (wz (dl_As L + 3004)) (wz h) (wz (dl_As L + 3004)) (wz (Z.shiftr (dl_As L + 5912) 3 + SHB)) x16 x17
      (wz T) x19 (wz (dl_As L + 5912)) (wz stp) (wz bits) (wz T) (wz (dl_As L + 2976)) (wz mc) (wz SHB) (wz Fr) x28 x29 x30 x31.

Notation Wg3 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 5881, dl_As L + 5968)] (only parsing).

Section G3.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma g3A_setup : forall (T ovf mc ML stp xp Fr dsc : Z)
    (sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] ->
  rw_cells asegs m (bv_unsigned x9 + 120) [C8 (wz (dl_As L + 2047)); C8 (wz dsc)] -> mem_inv asegs m ->
  7 <= ML <= 15 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  evt asegs (fun ms' => exists x10' m',
      ms' = MS (ag3oR L T ML 573 mc stp xp Fr sp x5 (wz 2) x7 x8 x9 x10' x11 (wz (dl_As L + 2976 + ML * 2)) (wz (Z.shiftr (dl_As L + 2976 + ML * 2) 3 + SHB)) x19 x28 x29 x30 x31 gp tp)
               F (wz G3_OHEAD) fc None m' (seg_rom asegs)
      /\ munch [] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (agl2R L T ovf mc ML stp xp Fr sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp) F (wz GL3_SETUP) fc None m (seg_rom asegs)).
Proof using ALLOC LAY.
  intros until m. intros S144 S120 MI RML SP9 SPH.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  unfold agl2R, GL3_SETUP.
  zstep. br_cases K; [exfalso; lia|].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  reg_as (dl_As L + 2047 + 957) (dl_As L + 3004). reg_as (2976 + dl_As L + 28) (dl_As L + 3004). try reg_as (dl_As L + 2976 + 28) (dl_As L + 3004).
  apply evt_done. unfold ag3oR, G3_OHEAD. do 2 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
Qed.

Definition g3A_trip_post (L : dlay) (s : deflate_state) (T N bits n' h mc stp xp Fr : Z) (FC DL' : arr) (OL' SL : Z)
    (sp x8 x9 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x17 A3' h0 h1 h2 h3 h4 pcx m',
    ms' = MS (ag3R L T bits n' (h - 1) mc A3' stp xp Fr sp x5 x6 x7 x8 x9 x11 x17 x19 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wg3 L T N) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL h0 h1 h2 h3 h4)
    /\ ((pcx = G3I_HEAD /\ n' <> 0 /\ A3' = dl_As L + 3004 + 4 * (h - 1) /\ x11 = wz A3') \/ (pcx = G3_OLATCH /\ n' = 0)).

Ltac g3A_latch L h n MU WM ARR GD :=
  let K3 := fresh "K3" in
  zs2; zstep; br_cases K3;
  [ reg_as (h + -1) (h - 1); reg_as (n + -1) (n - 1);
    apply evt_done; unfold g3A_trip_post, ag3R, G3_OLATCH, bD_cells; do 13 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [close_cells GD|]; right; split; [reflexivity| lia]
  | zs2; shl_norm; zstep; zstep; reg_as (h + -1) (h - 1); reg_as (n + -1) (n - 1); reg_as (dl_As L + 3004 + (h - 1) * 4) (dl_As L + 3004 + 4 * (h - 1));
    apply evt_done; unfold g3A_trip_post, ag3R, G3I_HEAD, bD_cells; do 13 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [close_cells GD|]; left; split; [reflexivity|]; split; [lia|]; split; [lia| reflexivity] ].

Lemma g3A_trip : forall (s : deflate_state) (T N bits n h mc A3 m_ OL SL stp xp Fr : Z) (FC DL HP : arr) (h0 h1 h2 h3 h4 : list byte)
    (sp x5 x6 x7 x8 x9 x17 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  mem_inv asegs m -> (forall m', munch (Wg3 L T N) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  A3 = dl_As L + 3004 + 4 * h -> 1 <= n < 65536 -> 1 <= h <= 573 -> m_ = arr_get HP (h - 1) -> 0 <= m_ < 573 -> -1 <= mc < N -> 1 <= bits <= 15 ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 ->
  evt asegs (g3A_trip_post L s T N bits (g3_n mc m_ n) h mc stp xp Fr FC (g3_DL DL mc m_ bits) (g3_OL FC DL OL mc m_ bits) SL
               sp x8 x9 x19 x28 x29 x30 x31 gp tp F fc m)
      (MS (ag3R L T bits n h mc A3 stp xp Fr sp x5 x6 x7 x8 x9 (wz A3) x17 x19 x28 x29 x30 x31 gp tp) F (wz G3I_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR HPA GD MI AM RT1 RT2 RN LFC LDL LHP EA3 Rn Rh Em Rm Rmc Rb RDL RFC ROL. subst A3.
  pose proof (munch_refl (Wg3 L T N) m) as MU. pose proof (wmono_refl asegs m) as WM. unfold bD_cells in GD.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read asegs m _ (av32 HP 573) (h - 1) _ (wa (dl_As L + 3004 + 4 * h)) HPA (av32_nth HP 573 (h - 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDm. rewrite <- Em in RDm.
  unfold ag3R, G3I_HEAD.
  ck3. sl. zs2. zs2. zstep. zstep.
  reg_as (dl_As L + 3004 + 4 * h + -4) (dl_As L + 3004 + 4 * (h - 1)).
  zstep. br_cases K.
  -
    assert (EDL : g3_DL DL mc m_ bits = DL) by (unfold g3_DL; rewrite (proj2 (Z.ltb_lt mc m_)) by lia; reflexivity).
    assert (EOL : g3_OL FC DL OL mc m_ bits = OL) by (unfold g3_OL; rewrite (proj2 (Z.ltb_lt mc m_)) by lia; reflexivity).
    assert (En' : g3_n mc m_ n = n) by (unfold g3_n; rewrite (proj2 (Z.ltb_lt mc m_)) by lia; reflexivity).
    rewrite EDL, EOL, En'. reg_as (h + -1) (h - 1).
    apply evt_done. unfold g3A_trip_post, ag3R, G3I_HEAD, bD_cells. do 13 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact ARR|]. split; [exact GD|]. left. split; [reflexivity|]. split; [lia|]. split; [lia| reflexivity].
  - assert (En' : g3_n mc m_ n = n - 1) by (unfold g3_n; rewrite (proj2 (Z.ltb_ge mc m_)) by lia; reflexivity). rewrite En'.
    pose proof (u16arr_read asegs m T (avct FC DL N) (2 * m_ + 1) _ (wa (T + m_ * 4 + 2)) ARR (avct_nth_dl FC DL N m_ ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
    pose proof (u16arr_read asegs m T (avct FC DL N) (2 * m_) _ (wa (T + m_ * 4)) ARR (avct_nth_fc FC DL N m_ ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDf.
    pose proof (RDL m_ ltac:(lia)) as Rl. pose proof (RFC m_ ltac:(lia)) as Rf.
    zstep.
    zs2. shl_norm. zs2. zstep. ck3. sl.
    zs2. rewrite zx16_small by lia. zstep. br_cases K2.
    +
      assert (EDL : g3_DL DL mc m_ bits = DL) by (unfold g3_DL; rewrite (proj2 (Z.eqb_eq (arr_get DL m_) bits)) by lia; rewrite orb_true_r; reflexivity).
      assert (EOL : g3_OL FC DL OL mc m_ bits = OL) by (unfold g3_OL; rewrite (proj2 (Z.eqb_eq (arr_get DL m_) bits)) by lia; rewrite orb_true_r; reflexivity).
      rewrite EDL, EOL.
      g3A_latch L h n MU WM ARR GD.
    + ck3. sl. zstep. sl.
      zs2. rewrite zx16_small by lia. zstep. zs2. zs2. zs2.
      rewrite wz_mulmod. zstep.
      zstep. zstep. if_true.
      ct_store_dl ARR FC DL N T m_ (wrap16 bits) ltac:(apply le2_wrap16; reflexivity).
      assert (NEb : (arr_get DL m_ =? bits) = false) by (apply Z.eqb_neq; lia).
      assert (EDL : g3_DL DL mc m_ bits = arr_set DL m_ (wrap16 bits)) by (unfold g3_DL; rewrite (proj2 (Z.ltb_ge mc m_)), NEb by lia; reflexivity).
      assert (EOL : g3_OL FC DL OL mc m_ bits = wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_)) by (unfold g3_OL; rewrite (proj2 (Z.ltb_ge mc m_)), NEb by lia; reflexivity).
      rewrite EDL, EOL.
      g3A_latch L h n MU WM ARR GD.
Qed.

Definition g3iA_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N bits mc stp xp Fr : Z) (FC HP : arr) (HL HM : Z) (DP BC : arr) (SL : Z) (R : deflate_state * Z)
    (sp x8 x9 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x11 x17 A3' h0 h1 h2 h3 h4 DL' OL' h' m',
    ms' = MS (ag3R L T bits 0 h' mc A3' stp xp Fr sp x5 x6 x7 x8 x9 x11 x17 x19 x28 x29 x30 x31 gp tp) F (wz G3_OLATCH) fc None m' (seg_rom asegs)
    /\ munch (Wg3 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL h0 h1 h2 h3 h4)
    /\ R = (bt_upd s t FC DL' HP HL HM DP BC OL' SL mc, h')
    /\ arr_len DL' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64 /\ 0 <= h' <= 573.

Lemma g3iA_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N bits n h mc A3 OL SL stp xp Fr : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (R : deflate_state * Z) (m0 : mem)
    (sp x5 x6 x7 x8 x9 x17 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  mem_inv asegs m -> munch (Wg3 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wg3 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 ->
  A3 = dl_As L + 3004 + 4 * h -> 1 <= n < 65536 -> 0 <= h -> h < Z.of_nat f -> -1 <= mc < N -> 1 <= bits <= 15 ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 ->
  R = gen_bitlen_loop3i f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) t mc bits n h ->
  gb3i_ok t mc f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) bits n h ->
  evt asegs (g3iA_loop_post L s t T N bits mc stp xp Fr FC HP HL HM DP BC SL R sp x8 x9 x19 x28 x29 x30 x31 gp tp F fc m0)
      (MS (ag3R L T bits n h mc A3 stp xp Fr sp x5 x6 x7 x8 x9 (wz A3) x17 x19 x28 x29 x30 x31 gp tp) F (wz G3I_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA GD MI MU WM AM RT1 RT2 RN LFC LDL LHP EA3 Rn Rh0 Hf Rmc Rb RDL RFC ROL ER OK.
  { exfalso. lia. }
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (bt_sub_fp_refl (Wg3 L T N)) as SUBr.
  destruct (g3i_ok_step' s t FC DL HP HL HM DP BC OL SL mc f bits n h (arr_get HP (h - 1)) OK ltac:(lia) eq_refl) as (Rh & Rm & OK').
  pose proof (g3i_model' s t FC DL HP HL HM DP BC OL SL mc f bits n h R (arr_get HP (h - 1)) ER ltac:(lia) eq_refl) as ER'. clear ER OK.
  set (m_ := arr_get HP (h - 1)) in *.
  pose proof (avct_zlength FC (g3_DL DL mc m_ bits) N ltac:(lia)) as LCT'.
  unfold bD_cells in GD.
  callx (g3A_trip s T N bits n h mc A3 m_ OL SL stp xp Fr FC DL HP h0 h1 h2 h3 h4) drop ARR GD.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ unfold bD_cells; exact GD. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ lia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. }
  1:{ exact EA3. } 1:{ exact Rn. } 1:{ exact Rh. } 1:{ reflexivity. } 1:{ exact Rm. } 1:{ exact Rmc. } 1:{ exact Rb. } 1:{ exact RDL. } 1:{ exact RFC. } 1:{ exact ROL. }
  match goal with H : _ \/ _ |- _ => destruct H as [(-> & K & EA' & ->)|(-> & K)] end.
  - assert (Rn' : 1 <= g3_n mc m_ n < 65536) by (revert K; unfold g3_n; destruct (mc <? m_); lia).
    match goal with HT : u8arr asegs ?mm T _, HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s _ SL ?g0 ?g1 ?g2 ?g3 ?g4) |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N bits (g3_n mc m_ n) (h - 1) mc _ (g3_OL FC DL OL mc m_ bits) SL stp xp Fr FC (g3_DL DL mc m_ bits) HP HL HM DP BC g0 g1 g2 g3 g4 R m0);
        [exact HT| exact HPA| exact HG| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact RN| exact LFC| rewrite g3_DL_len; exact LDL| exact LHP
        | exact EA'| exact Rn'| lia| lia| exact Rmc| exact Rb| apply g3_DL_range; exact RDL| exact RFC| apply g3_OL_range; exact ROL| exact ER'| exact OK'] end.
  - rewrite K in ER'. rewrite GL3i_done in ER'.
    rewrite K.
    apply evt_done. unfold g3iA_loop_post. do 11 eexists. exists (g3_DL DL mc m_ bits), (g3_OL FC DL OL mc m_ bits), (h - 1). eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER'|].
    split; [rewrite g3_DL_len; exact LDL|]. split; [apply g3_DL_range; exact RDL|]. split; [apply g3_OL_range; exact ROL|]. lia.
Qed.

Definition g3A_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N mc stp xp Fr : Z) (FC HP : arr) (HL HM : Z) (DP BC : arr) (SL : Z) (R : deflate_state)
    (sp x8 x9 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x16 x17 h0 h1 h2 h3 h4 DL' OL' h' m',
    ms' = MS (ag3oR L T 0 h' mc stp xp Fr sp x5 x6 x7 x8 x9 x10 x11 x16 x17 x19 x28 x29 x30 x31 gp tp) F (wz GC_ENTRY) fc None m' (seg_rom asegs)
    /\ munch (Wg3 L T N) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' T (u16s (avct FC DL' N)) /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL h0 h1 h2 h3 h4)
    /\ R = bt_upd s t FC DL' HP HL HM DP BC OL' SL mc
    /\ arr_len DL' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64.

Lemma g3A_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N bits h mc OL SL stp xp Fr : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (h0 h1 h2 h3 h4 : list byte)
    (R : deflate_state) (m0 : mem)
    (sp x5 x6 x7 x8 x9 x10 x11 x16 x17 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m T (u16s (avct FC DL N)) -> u32arr asegs m (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4) ->
  mem_inv asegs m -> munch (Wg3 L T N) m0 m -> wmono asegs m0 m -> (forall m', munch (Wg3 L T N) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len BC = 16 ->
  Z.of_nat f = bits -> 1 <= bits <= 15 -> 0 <= h <= 573 -> -1 <= mc < N ->
  (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> 0 <= OL < 2^64 ->
  R = gen_bitlen_loop3 f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) t mc bits h ->
  gb3_ok t mc f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) bits h ->
  evt asegs (g3A_loop_post L s t T N mc stp xp Fr FC HP HL HM DP BC SL R sp x8 x9 x19 x28 x29 x30 x31 gp tp F fc m0)
      (MS (ag3oR L T bits h mc stp xp Fr sp x5 x6 x7 x8 x9 x10 x11 x16 x17 x19 x28 x29 x30 x31 gp tp) F (wz G3_OHEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR HPA BLC GD MI MU WM AM RT1 RT2 RN LFC LDL LHP LBC Ef Rb Rh Rmc RBC RDL RFC ROL ER OK.
  { exfalso. lia. }
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (bt_sub_fp_refl (Wg3 L T N))
    as SUBr.
  pose proof (g3_model s t FC DL HP HL HM DP BC OL SL mc f bits h R ER ltac:(lia)) as ER'.
  destruct (g3_ok_step s t FC DL HP HL HM DP BC OL SL mc f bits h OK ltac:(lia)) as [OKi OKo]. clear ER OK.

  assert (TAIL : forall (DL' : arr) (OL' h' : Z) (g0 g1 g2 g3 g4 : list byte) (b5 b6 b7 b10 b11 b16 b17 : word) (m' : mem),
    u8arr asegs m' T (u16s (avct FC DL' N)) -> u32arr asegs m' (dl_As L + 3008) (av32 HP 573) -> u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC 16)) ->
    rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL g0 g1 g2 g3 g4) -> mem_inv asegs m' -> munch (Wg3 L T N) m0 m' -> wmono asegs m0 m' ->
    arr_len DL' = N -> (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) -> 0 <= OL' < 2^64 -> 0 <= h' <= 573 ->
    R = gen_bitlen_loop3 f (bt_upd s t FC DL' HP HL HM DP BC OL' SL mc) t mc (bits - 1) h' ->
    gb3_ok t mc f (bt_upd s t FC DL' HP HL HM DP BC OL' SL mc) (bits - 1) h' ->
    evt asegs (g3A_loop_post L s t T N mc stp xp Fr FC HP HL HM DP BC SL R sp x8 x9 x19 x28 x29 x30 x31 gp tp F fc m0)
      (MS (ag3oR L T bits h' mc stp xp Fr sp b5 b6 b7 x8 x9 b10 b11 b16 b17 x19 x28 x29 x30 x31 gp tp) F (wz G3_OLATCH) fc None m' (seg_rom asegs))).
  { intros DL' OL' h' g0 g1 g2 g3 g4 b5 b6 b7 b10 b11 b16 b17 m' ARR' HPA' BLC' GD' MI' MU' WM' LDL' RDL' ROL' Rh' ER2 OK2.
    unfold ag3oR, G3_OLATCH. zs2. zstep. br_cases K; reg_as (bits + -1) (bits - 1).
    - replace (bits - 1) with 0 in * by lia. rewrite GL3_done in ER2.
      apply evt_done. unfold g3A_loop_post, ag3oR, GC_ENTRY. do 12 eexists. exists DL', OL', h'. eexists.
      split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ARR'|]. split; [exact GD'|]. split; [exact ER2|].
      split; [exact LDL'|]. split; [exact RDL'| exact ROL'].
    - eapply (IH s t T N (bits - 1) h' mc OL' SL stp xp Fr FC DL' HP HL HM DP BC g0 g1 g2 g3 g4 R m0);
        [exact ARR'| exact HPA'| exact BLC'| exact GD'| exact MI'| exact MU'| exact WM'| exact AM| exact RT1| exact RT2| exact RN| exact LFC| exact LDL'| exact LHP| exact LBC
        | lia| lia| exact Rh'| exact Rmc| exact RBC| exact RDL'| exact RFC| exact ROL'| exact ER2| exact OK2]. }
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (av32_zlength HP 573 ltac:(lia)) as L32. pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  pose proof (u16arr_read asegs m _ (av16 BC 16) bits _ (wa (dl_As L + 2976 + bits * 2)) BLC (av16_nth BC 16 bits ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDn.
  pose proof (RBC bits ltac:(lia)) as Rn.
  pose proof (munch_refl (Wg3 L T N) m) as MUh. pose proof (wmono_refl asegs m) as WMh.
  pose proof (AM_shift RT Σ _ _ _ _ SUBr MU WM AM) as AMh.
  unfold ag3oR, G3_OHEAD. zs2. shl_norm. zs2. ck3. sl. zs2. rewrite zx16_small by lia. zstep. br_cases K.
  - zs2. shl_norm. zstep. zstep. reg_as (dl_As L + 3004 + h * 4) (dl_As L + 3004 + 4 * h).
    clear MUh WMh AMh. unfold bD_cells in GD.
    callx (g3iA_loop 574 s t T N bits (arr_get BC bits) h mc _ OL SL stp xp Fr FC DL HP HL HM DP BC h0 h1 h2 h3 h4
            (gen_bitlen_loop3i 574 (bt_upd s t FC DL HP HL HM DP BC OL SL mc) t mc bits (arr_get BC bits) h) m) drop ARR GD.
    1:{ exact ARR. } 1:{ exact HPA. } 1:{ unfold bD_cells; exact GD. } 1:{ exact MI. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). }
    1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. }
    1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ change (Z.of_nat 574) with 574. lia. } 1:{ exact Rmc. } 1:{ exact Rb. } 1:{ exact RDL. } 1:{ exact RFC. }
    1:{ exact ROL. } 1:{ reflexivity. } 1:{ exact OKi. }
    match goal with E : gen_bitlen_loop3i 574 _ _ _ _ _ _ = (_, _) |- _ => rewrite E in ER', OKo end.
    unfold ag3R.
    match goal with HT : u8arr asegs ?mm T (u16s (avct FC ?dl' N)), HG : rw_cells asegs ?mm (dl_As L + 5881) (bD_cells L s ?ol' SL ?g0 ?g1 ?g2 ?g3 ?g4)
                     |- evt _ _ (MS (mkR _ _ _ _ _ _ _ _ _ _ _ _ (wz ?hh) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ ?mm _) =>
      eapply (TAIL dl' ol' hh g0 g1 g2 g3 g4); [exact HT| eassumption| eassumption| exact HG| eassumption| assumption| assumption| assumption| assumption| assumption| lia| exact ER'| exact OKo] end.
  -
    rewrite K in ER', OKo. rewrite GL3i_done in ER', OKo.
    zstep.
    eapply (TAIL DL OL h h0 h1 h2 h3 h4); [exact ARR| exact HPA| exact BLC| exact GD| exact MI| exact MU| exact WM| exact LDL| exact RDL| exact ROL| exact Rh| exact ER'| exact OKo].
Qed.
End G3.
