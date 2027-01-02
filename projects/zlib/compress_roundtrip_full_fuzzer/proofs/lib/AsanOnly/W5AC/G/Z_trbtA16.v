(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA16.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA16.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta a201a5fabff96b10a2a526e32cfb7b02 *)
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
Local Notation NEG32 := 18446744069414584320.

Definition GL2_SETUP : Z := (symaddr (Symbols.Asan.s_build_tree + 0x1268)%Z).
Definition GL2_HEAD : Z := (symaddr (Symbols.Asan.s_build_tree + 0x12a4)%Z).
Definition GL2_FIND : Z := (symaddr (Symbols.Asan.s_build_tree + 0x12b4)%Z).
Definition GL2_FOUND : Z := (symaddr (Symbols.Asan.s_build_tree + 0x12f4)%Z).
Definition GL3_SETUP : Z := (symaddr (Symbols.Asan.s_build_tree + 0x14e4)%Z).

Lemma find_char : forall t s FC DL HP HL HM DP BC OL SL MC ML r,
  r = gen_bitlen_find (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) (ML - 1) -> 0 <= r -> 0 <= ML ->
  r <= ML - 1 /\ (forall j, r < j <= ML - 1 -> arr_get BC j = 0) /\ arr_get BC r <> 0.
Proof.
  intros until r. intros Er Hr HML. rewrite Er in Hr.
  destruct (find_spec (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) (ML - 1) Hr) as (A & B & C). rewrite <- Er in A, B, C, Hr.
  split; [exact A|]. split.
  - intros j Hj. rewrite <- (bt_bl_count_get s t FC DL HP HL HM DP BC OL SL MC j). apply B. exact Hj.
  - destruct C as [C|C]; [exfalso; lia|]. rewrite bt_bl_count_get in C. exact C.
Qed.

Lemma lor_hi32 : forall x, 0 <= x -> Z.lor 4294967295 (x * 4294967296) = x * 4294967296 + 4294967295.
Proof.
  intros x Hx. rewrite Z.add_comm. symmetry. apply Z.add_nocarry_lor.
  change 4294967295 with (Z.ones 32). rewrite Z.land_comm, Z.land_ones by lia. change (2^32) with 4294967296. apply Z.mod_mul. lia.
Qed.
Lemma wz_sub32 : forall x, wz (x * 4294967296 + NEG32) = wz ((x - 1) * 4294967296).
Proof.
  intros x. apply Z_to_bv_eqm. replace (x * 4294967296 + NEG32) with ((x - 1) * 4294967296 + 1 * 2^64) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shr31 : forall x, 0 <= x -> Z.shiftr (x * 4294967296) 31 = x * 2.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648. replace (x * 4294967296) with (x * 2 * 2147483648) by lia. apply Z.div_mul. lia. Qed.
Lemma le2_wrap16 : forall x y, x = y -> le2 (wz x) = le2 (wz (wrap16 y)).
Proof. intros x y ->. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem. reflexivity. Qed.
Lemma bl_adj_len : forall ML BC r, arr_len (bl_adj ML BC r) = arr_len BC.
Proof. intros. unfold bl_adj. rewrite !arr_len_set. reflexivity. Qed.
Lemma arr_set_range16 : forall (a : arr) i v n, (forall j, 0 <= j < n -> 0 <= arr_get a j < 65536) -> forall j, 0 <= j < n -> 0 <= arr_get (arr_set a i (wrap16 v)) j < 65536.
Proof.
  intros a i v n H j Hj. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [apply SendModel.wrap16_range'| apply H; exact Hj].
Qed.
Lemma bl_adj_range : forall ML BC r, (forall j, 0 <= j < 16 -> 0 <= arr_get BC j < 65536) -> forall j, 0 <= j < 16 -> 0 <= arr_get (bl_adj ML BC r) j < 65536.
Proof. intros ML BC r H. unfold bl_adj. apply arr_set_range16. apply arr_set_range16. apply arr_set_range16. exact H. Qed.

Definition agl2R (L : dlay) (T ovf mc ML stp xp Fr : Z) (sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp : word) :=
  mkR (wz xp) sp gp tp x5 (wz 2) x7 x8 x9 (wz (dl_As L + 2976 + ML * 2)) x11 (wz NEG32) (wz ((ML + 1) * 4294967296)) (wz 2976) (wz ovf)
      (wz (dl_As L + 2976 + ML * 2)) (wz (Z.shiftr (dl_As L + 2976 + ML * 2) 3 + SHB)) (wz T) x19 (wz (dl_As L + 5912)) (wz stp) (wz ML) (wz T) (wz (dl_As L + 2976)) (wz mc) (wz SHB) (wz Fr)
      x28 x29 x30 x31.

Definition agl2fR (L : dlay) (T ovf mc ML stp xp Fr A0 A6 : Z) (sp x5 x8 x9 x11 x19 x30 x31 gp tp : word) :=
  mkR (wz xp) sp gp tp x5 (wz 2) (wz ovf) x8 x9 (wz (dl_As L + 2976 + ML * 2)) x11 (wz NEG32) (wz ((ML + 1) * 4294967296)) (wz 2976) (wz A0)
      (wz (dl_As L + 2976 + ML * 2)) (wz (Z.shiftr (dl_As L + 2976 + ML * 2) 3 + SHB)) (wz T) x19 (wz (dl_As L + 5912)) (wz stp) (wz ML) (wz T) (wz (dl_As L + 2976)) (wz mc) (wz SHB) (wz Fr)
      (wz A6) (wz A6) x30 x31.

Notation Wg2 L := [(dl_As L + 2976, dl_As L + 3008)] (only parsing).

Section GL2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma gl2A_setup : forall (T ovf base mc ML stp xp Fr : Z)
    (sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned x9 + 144) [C8 (wz (dl_As L)); C8 (wz (dl_As L + 5920))] -> mem_inv asegs m ->
  7 <= ML <= 15 -> dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 184 <= 2^47 ->
  evt asegs (fun ms' => exists x5' x11' m',
      ms' = MS (agl2R L T ovf mc ML stp xp Fr sp x5' x7 x8 x9 x11' (wz base) x28 x29 x30 x31 gp tp) F (wz GL2_HEAD) fc None m' (seg_rom asegs)
      /\ munch [] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (agbR L T 573 ovf base mc ML stp xp Fr sp x7 x8 x9 x11 x12 x13 x28 x29 x30 x31 gp tp) F (wz GL2_SETUP) fc None m (seg_rom asegs)).
Proof using ALLOC LAY.
  intros until m. intros S144 MI RML SP9 SPH.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  unfold agbR, GL2_SETUP.
  zs2. shl_norm. zstep. rewrite (Z.shiftl_mul_pow2 ML 32) by lia. change (2 ^ 32) with 4294967296.
  zstep. zs2. zstep. rewrite lor_hi32 by lia. zs2. zstep.
  zs2. reg_as (ML * 4294967296 + 4294967296) ((ML + 1) * 4294967296).
  zstep. zs2. try reg_as (dl_As L + (ML * 2 + 2976)) (dl_As L + 2976 + ML * 2).
  zstep. zstep. zstep. zs2. zstep.
  apply evt_done. unfold agl2R, GL2_HEAD. do 3 eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
Qed.

Lemma gl2A_find : forall (d : nat) (P : machine_state -> Prop) (T ovf mc ML stp xp Fr b r A0 A6 : Z) (BC : arr) (W : list ivl) (m0 : mem)
    (sp x5 x8 x9 x11 x19 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv asegs m ->
  munch W m0 m -> wmono asegs m0 m -> (forall m', munch W m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  Z.of_nat d = b - r -> 0 <= r -> b < 15 -> (forall j, r < j <= b -> arr_get BC j = 0) -> arr_get BC r <> 0 -> 0 <= arr_get BC r < 65536 ->
  A0 = (b + 2) * 4294967296 -> A6 = dl_As L + 2976 + (b + 1) * 2 ->
  evt asegs P (MS (agl2fR L T ovf mc ML stp xp Fr ((r + 1) * 4294967296) (dl_As L + 2976 + r * 2) sp x5 x8 x9 (wz (dl_As L + 2976 + r * 2)) (wz (arr_get BC r))
                     (wz (dl_As L + 2976 + r * 2)) (wz (Z.shiftr (dl_As L + 2976 + r * 2) 3 + SHB)) gp tp) F (wz GL2_FOUND) fc None m (seg_rom asegs)) ->
  evt asegs P (MS (agl2fR L T ovf mc ML stp xp Fr A0 A6 sp x5 x8 x9 x11 x19 x30 x31 gp tp) F (wz GL2_FIND) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction d as [|d IH]; intros until m; intros BLC MI MU WM AM Ed Rr Rb Z0 NZ RV E0 E6 K; subst A0 A6.
  - assert (b = r) by lia. subst b.
    pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16
      ltac:(lia)) as L16.
    pose proof (u16arr_read asegs m _ (av16 BC 16) r _ (wa (dl_As L + 2976 + (r + 1) * 2 + -2)) BLC (av16_nth BC 16 r ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
    unfold agl2fR, GL2_FIND. zs2. ck3. sl.
    zs2. rewrite zx16_small by lia. zs2. zstep. rewrite wz_sub32. zs2. zs2.
    zstep. br_cases K2; [exfalso; lia|]. zstep.
    replace (dl_As L + 2976 + (r + 1) * 2 + -2) with (dl_As L + 2976 + r * 2) in * by lia.
    reg_as ((r + 2 - 1) * 4294967296) ((r + 1) * 4294967296).
    exact K.
  - pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16
    ltac:(lia)) as L16.
    pose proof (u16arr_read asegs m _ (av16 BC 16) b _ (wa (dl_As L + 2976 + (b + 1) * 2 + -2)) BLC (av16_nth BC 16 b ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
    rewrite (Z0 b ltac:(lia)) in RDb.
    unfold agl2fR, GL2_FIND. zs2. ck3. sl.
    zs2. rewrite zx16_small by lia. zs2. zstep. rewrite wz_sub32. zs2. zs2.
    zstep. br_true.
    replace (dl_As L + 2976 + (b + 1) * 2 + -2) with (dl_As L + 2976 + (b - 1 + 1) * 2) in * by lia.
    eapply (IH P T ovf mc ML stp xp Fr (b - 1) r _ _ BC W m0); [exact BLC| exact MI| exact MU| exact WM| exact AM| lia| exact Rr| lia| intros j Hj; apply Z0; lia| exact NZ| exact RV| lia| lia| exact K].
Qed.

Definition gl2A_iter_post (L : dlay) (T ovf mc ML stp xp Fr : Z) (BC' : arr)
    (sp x5 x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x19 x28 x29 x30 x31 pcx m',
    ms' = MS (agl2R L T (ovf - 2) mc ML stp xp Fr sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wg2 L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ ((pcx = GL2_HEAD /\ 0 < ovf - 2) \/ (pcx = GL3_SETUP /\ ovf - 2 <= 0)).

Lemma gl2A_iter : forall (T ovf mc ML stp xp Fr r : Z) (BC : arr)
    (sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv asegs m ->
  (forall m', munch (Wg2 L) m m' -> wmono asegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> 7 <= ML <= 15 -> 1 <= ovf <= 573 -> 0 <= r <= ML - 1 -> (forall j, r < j <= ML - 1 -> arr_get BC j = 0) -> arr_get BC r <> 0 ->
  (forall j, 0 <= j < 16 -> 0 <= arr_get BC j < 65536) ->
  evt asegs (gl2A_iter_post L T ovf mc ML stp xp Fr (bl_adj ML BC r) sp x5 x8 x9 gp tp F fc m)
      (MS (agl2R L T ovf mc ML stp xp Fr sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp) F (wz GL2_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros BLC MI AM LBC RML Ro Rr Z0 NZ RBC.
  pose proof (munch_refl (Wg2 L) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16
    ltac:(lia)) as L16.
  pose proof (RBC r ltac:(lia)) as RV.
  unfold agl2R, GL2_HEAD. zstep. zstep. zstep. zstep.
  eapply (gl2A_find (Z.to_nat (ML - 1 - r)) _ T ovf mc ML stp xp Fr (ML - 1) r _ _ BC (Wg2 L) m);
    [exact BLC| exact MI| exact MU| exact WM| exact AM| lia| lia| lia| exact Z0| exact NZ| exact RV| lia| lia|].
  unfold agl2fR, GL2_FOUND.
  zstep. sl.
  zs2. zstep. rewrite signed_wz, shr31 by lia.
  st16 BLC BC 16 (dl_As L + 2976) r (wrap16 (arr_get BC r - 1)) ltac:(apply le2_wrap16; lia).
  set (BC1 := arr_set BC r (wrap16 (arr_get BC r - 1))) in *.
  assert (RBC1 : forall j, 0 <= j < 16 -> 0 <= arr_get BC1 j < 65536) by (subst BC1; apply arr_set_range16; exact RBC).
  match goal with H : u8arr asegs ?mm _ (u16s (av16 BC1 16)) |- _ =>
    pose proof (u16arr_read asegs mm _ (av16 BC1 16) (r + 1) _ (wa (dl_As L + 2976 + (r + 1) * 2)) H (av16_nth BC1 16 (r + 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD1 end.
  pose proof (RBC1 (r + 1) ltac:(lia)) as RV1.
  zstep. ck3. sl.
  zs2. zs2.
  st16 BLC BC1 16 (dl_As L + 2976) (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2)) ltac:(apply le2_add_swrap16').
  set (BC2 := arr_set BC1 (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2))) in *.
  assert (RBC2 : forall j, 0 <= j < 16 -> 0 <= arr_get BC2 j < 65536) by (subst BC2; apply arr_set_range16; exact RBC1).
  match goal with H : u8arr asegs ?mm _ (u16s (av16 BC2 16)) |- _ =>
    pose proof (u16arr_read asegs mm _ (av16 BC2 16) ML _ (wa (dl_As L + 2976 + ML * 2)) H (av16_nth BC2 16 ML ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD2 end.
  pose proof (RBC2 ML ltac:(lia)) as RV2.
  zstep. sl.
  zs2. zs2.
  st16 BLC BC2 16 (dl_As L + 2976) ML (wrap16 (arr_get BC2 ML - 1)) ltac:(replace (arr_get BC2 ML - 1) with (arr_get BC2 ML + -1) by lia; apply le2_add_swrap16').
  zs2.
  assert (EBA : bl_adj ML BC r = arr_set BC2 ML (wrap16 (arr_get BC2 ML - 1))) by reflexivity.
  zstep. br_cases K; reg_as (ovf + -2) (ovf - 2).
  - apply evt_done. unfold gl2A_iter_post, agl2R. do 9 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [rewrite EBA; exact BLC|]. left. split; [reflexivity| lia].
  - zstep. apply evt_done. unfold gl2A_iter_post, agl2R, GL3_SETUP. do 9 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [rewrite EBA; exact BLC|]. right. split; [reflexivity| lia].
Qed.

Definition gl2A_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc ML stp xp Fr : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL : Z) (R : deflate_state)
    (sp x5 x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x11 x19 x28 x29 x30 x31 BC' ovf' m',
    ms' = MS (agl2R L T ovf' mc ML stp xp Fr sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp) F (wz GL3_SETUP) fc None m' (seg_rom asegs)
    /\ munch (Wg2 L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ R = bt_upd s t FC DL HP HL HM DP BC' OL SL mc
    /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536).

Lemma gl2A_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T ovf mc ML stp xp Fr : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL : Z) (R : deflate_state) (m0 : mem)
    (sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr asegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv asegs m ->
  munch (Wg2 L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wg2 L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  ML = sd_max_length t -> 7 <= ML <= 15 -> 1 <= ovf <= 573 -> ovf <= 2 * Z.of_nat f ->
  R = gen_bitlen_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) ML ovf ->
  gb2_ok ML f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) ovf ->
  evt asegs (gl2A_loop_post L s t T mc ML stp xp Fr FC DL HP HL HM DP OL SL R sp x5 x8 x9 gp tp F fc m0)
      (MS (agl2R L T ovf mc ML stp xp Fr sp x5 x7 x8 x9 x11 x19 x28 x29 x30 x31 gp tp) F (wz GL2_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction f as [|f IH]; intros until m; intros BLC MI MU WM AM LBC RBC EML RML Ro Hf ER OK.
  { exfalso. lia. }
  pose proof (av16_zlength BC 16 ltac:(lia)) as L16. pose proof (bt_sub_fp_refl (Wg2 L)) as SUBr.
  rewrite (GL2_step t ML) in ER. destruct (gb2_ok_step t ML f s FC DL HP HL HM DP BC OL SL mc ovf OK) as [Hr OK'].
  set (r := gen_bitlen_find (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL mc) (ML - 1)) in *.
  destruct (find_char t s FC DL HP HL HM DP BC OL SL mc ML r eq_refl Hr ltac:(lia)) as (Hr1 & Z0 & NZ).
  callx (gl2A_iter T ovf mc ML stp xp Fr r BC) drop BLC.
  1:{ exact BLC. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). } 1:{ exact LBC. } 1:{ exact RML. } 1:{ exact Ro. } 1:{ lia. } 1:{ exact Z0. } 1:{ exact NZ. } 1:{ exact RBC. }
  pose proof (av16_zlength (bl_adj ML BC r) 16 ltac:(lia)) as L16'.
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - rewrite (proj2 (Z.ltb_lt 0 (ovf - 2)) K) in ER.
    eapply (IH s t T (ovf - 2) mc ML stp xp Fr FC DL HP HL HM DP (bl_adj ML BC r) OL SL R m0);
      [eassumption| eassumption| exact MU| exact WM| exact AM| rewrite bl_adj_len; exact LBC| apply bl_adj_range; exact RBC| exact EML| exact RML| lia| lia| exact ER| apply OK'; exact K].
  - rewrite (proj2 (Z.ltb_ge 0 (ovf - 2))) in ER by lia.
    apply evt_done. unfold gl2A_loop_post. do 7 eexists. exists (bl_adj ML BC r), (ovf - 2). eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER|].
    split; [rewrite bl_adj_len; exact LBC| apply bl_adj_range; exact RBC].
Qed.
End GL2.
