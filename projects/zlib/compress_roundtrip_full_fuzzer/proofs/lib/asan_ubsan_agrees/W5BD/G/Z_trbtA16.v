(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA16.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA16.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA16.v from live:BOBB/Z_trbtA16.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 63b5786b438cba48c636247c4b9e4feb *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA15.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition GL2_SETUP : Z := 0x9b4c8.
Definition GL2_HEAD : Z := 0x9b508.
Definition GL2_FIND : Z := 0x9b50c.
Definition GL2_FOUND : Z := 0x9b554.
Definition GL3_SETUP : Z := 0x9b5e4.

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

Lemma shr32 : forall x, 0 <= x -> Z.shiftr (x * 4294967296) 32 = x.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296. apply Z.div_mul. lia. Qed.

Definition agl2R (L : dlay) (T ovf mc ML : Z) (x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 : word) (gp tp : word) :=
  mkR (wz (ONES - (dl_As L + 2976))) x9 gp tp x5 (wz 573) (wz (ONES - T)) x8 x9 (wz 16) x11 (wz (Z.shiftr (dl_As L + 2976 + ML * 2) 3 + SHB)) (wz (Z.land (dl_As L + 2976 + ML * 2) 7 + 1)) (wz ML)
      x15 x16 x17 x18 x19 (wz (dl_As L + 3008)) (wz (dl_As L + 2976)) x22 x23 (wz T) (wz mc) (wz ovf) (wz SHB) x28 x29 x30 (wz (dl_As L + 2976 + ML * 2)).

Notation Wg2 L := [(dl_As L + 2976, dl_As L + 3008)] (only parsing).

Section GL2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma gl2A_setup : forall (T ovf base mc ML xp : Z)
    (x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv bosegs m -> 7 <= ML <= 15 -> dl_As L + 5968 <= 2^47 -> 0 < dl_As L ->
  evt bosegs (fun ms' => exists m',
      ms' = MS (agl2R L T ovf mc ML (wz base) x8 x9 (wz ML) (wz 0) x16 x17 x18 x19 x22 x23 (wz (4 * 573)) x29 x30 gp tp) F (wz GL2_HEAD) fc None m' (seg_rom bosegs)
      /\ munch [] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m')
    (MS (agbR L T 573 ovf base mc ML xp x8 x9 x10 x11 x16 x17 x18 x19 x22 x23 x29 x30 gp tp) F (wz GL2_SETUP) fc None m (seg_rom bosegs)).
Proof using LAY.
  intros until m. intros MI RML RsH Rs0.
  unfold agbR, GL2_SETUP.
  zs2. ustep GB_TRAP. zstep. ustep GB_TRAP. zstep. gF.
  zstep. try rewrite (Z.shiftl_mul_pow2 ML 32) by lia. try change (2 ^ 32) with 4294967296. try rewrite (Z.mod_small (ML * 4294967296) 18446744073709551616) by lia.
  zstep. rewrite shr31 by lia. gF.
  zstep. rewrite shr32 by lia.
  zstep. try reg_as (dl_As L + 2976 + ML * 2) (dl_As L + 2976 + ML * 2).
  zstep. zstep. zstep. zstep. zstep.
  replace (573 - 573) with 0 by lia.
  apply evt_done. unfold agl2R, GL2_HEAD. eexists. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
Qed.

Lemma gl2A_find : forall (d : nat) (P : machine_state -> Prop) (T ovf mc ML b r B : Z) (BC : arr) (W : list ivl) (m0 : mem)
    (x5 x8 x9 x11 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv bosegs m ->
  munch W m0 m -> wmono bosegs m0 m -> (forall m', munch W m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  Z.of_nat d = b - r -> 0 <= r -> b < 15 -> (forall j, r < j <= b -> arr_get BC j = 0) -> arr_get BC r <> 0 -> 0 <= arr_get BC r < 65536 -> 7 <= ML <= 15 -> B = b + 1 ->
  evt bosegs P (MS (agl2R L T ovf mc ML (wz (arr_get BC r)) x8 x9 x11 (wz (r + 1)) (wz r) (wz (Z.shiftr (dl_As L + 2976 + r * 2) 3 + SHB)) (wz (dl_As L + 2976 + r * 2)) x19 x22 x23 x28 x29 x30 gp tp)
                  F (wz GL2_FOUND) fc None m (seg_rom bosegs)) ->
  evt bosegs P (MS (agl2R L T ovf mc ML x5 x8 x9 x11 (wz B) x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp) F (wz GL2_FIND) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction d as [|d IH]; intros until m; intros BLC MI MU WM AM Ed Rr Rb Z0 NZ RV RML EB K.
  - assert (b = r) by lia. subst b.
    pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
    pose proof (u16arr_read bosegs m _ (av16 BC 16) r _ (wa (dl_As L + 2976 + r * 2)) BLC (av16_nth BC 16 r ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
    unfold agl2R, GL2_FIND. zs2. reg_as (B + -1) r. subst B. zstep. shl_norm. ustep GB_TRAP. zstep. ck3. sl.
    zs. rewrite zx16_small by lia.
    zstep. br_cases K2; [|exfalso; lia].
    exact K.
  - pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
    pose proof (u16arr_read bosegs m _ (av16 BC 16) b _ (wa (dl_As L + 2976 + b * 2)) BLC (av16_nth BC 16 b ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb.
    rewrite (Z0 b ltac:(lia)) in RDb.
    unfold agl2R, GL2_FIND. zs2. reg_as (B + -1) b. subst B. zstep. shl_norm. ustep GB_TRAP. zstep. ck3. sl.
    zs. rewrite zx16_small by lia.
    zstep. br_cases K2; [exfalso; lia|].
    zs2. zstep. zstep. br_true.
    eapply (IH P T ovf mc ML (b - 1) r _ BC W m0); [exact BLC| exact MI| exact MU| exact WM| exact AM| lia| exact Rr| lia| intros j Hj; apply Z0; lia| exact NZ| exact RV| exact RML| lia| exact K].
Qed.

Definition gl2A_iter_post (L : dlay) (T ovf mc ML : Z) (BC' : arr)
    (x8 x9 x11 x19 x22 x23 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x15 x16 x17 x18 pcx m',
    ms' = MS (agl2R L T (ovf - 2) mc ML x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (Wg2 L) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ ((pcx = GL2_HEAD /\ 0 < ovf - 2) \/ (pcx = GL3_SETUP /\ ovf - 2 <= 0)).

Lemma gl2A_iter : forall (T ovf mc ML r : Z) (BC : arr)
    (x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv bosegs m ->
  (forall m', munch (Wg2 L) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  arr_len BC = 16 -> 7 <= ML <= 15 -> 1 <= ovf <= 573 -> 0 <= r <= ML - 1 -> (forall j, r < j <= ML - 1 -> arr_get BC j = 0) -> arr_get BC r <> 0 ->
  (forall j, 0 <= j < 16 -> 0 <= arr_get BC j < 65536) ->
  evt bosegs (gl2A_iter_post L T ovf mc ML (bl_adj ML BC r) x8 x9 x11 x19 x22 x23 x28 x29 x30 gp tp F fc m)
      (MS (agl2R L T ovf mc ML x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp) F (wz GL2_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros BLC MI AM LBC RML Ro Rr Z0 NZ RBC.
  pose proof (munch_refl (Wg2 L) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS). pose proof (av16_zlength BC 16 ltac:(lia)) as L16.
  pose proof (RBC r ltac:(lia)) as RV.
  unfold agl2R, GL2_HEAD. zstep.
  eapply (gl2A_find (Z.to_nat (ML - 1 - r)) _ T ovf mc ML (ML - 1) r _ BC (Wg2 L) m);
    [exact BLC| exact MI| exact MU| exact WM| exact AM| lia| lia| lia| exact Z0| exact NZ| exact RV| exact RML| lia|].
  unfold agl2R, GL2_FOUND. reg_as (ML - 1 + 1) ML.

  zstep. sl.
  zstep.
  st16 BLC BC 16 (dl_As L + 2976) r (wrap16 (arr_get BC r - 1)) ltac:(apply le2_wrap16; lia).
  set (BC1 := arr_set BC r (wrap16 (arr_get BC r - 1))) in *.
  assert (RBC1 : forall j, 0 <= j < 16 -> 0 <= arr_get BC1 j < 65536) by (subst BC1; apply arr_set_range16; exact RBC).

  ustep GB_TRAP. zstep. shl_norm. ustep GB_TRAP. zstep.
  match goal with H : u8arr bosegs ?mm _ (u16s (av16 BC1 16)) |- _ =>
    pose proof (u16arr_read bosegs mm _ (av16 BC1 16) (r + 1) _ (wa (dl_As L + 2976 + (r + 1) * 2)) H (av16_nth BC1 16 (r + 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD1 end.
  pose proof (RBC1 (r + 1) ltac:(lia)) as RV1.
  ck3. sl.
  zs. zstep.
  st16 BLC BC1 16 (dl_As L + 2976) (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2)) ltac:(apply le2_add_swrap16').
  set (BC2 := arr_set BC1 (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2))) in *.
  assert (RBC2 : forall j, 0 <= j < 16 -> 0 <= arr_get BC2 j < 65536) by (subst BC2; apply arr_set_range16; exact RBC1).

  match goal with H : u8arr bosegs ?mm _ (u16s (av16 BC2 16)) |- _ =>
    pose proof (u16arr_read bosegs mm _ (av16 BC2 16) ML _ (wa (dl_As L + 2976 + ML * 2)) H (av16_nth BC2 16 ML ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD2 end.
  pose proof (RBC2 ML ltac:(lia)) as RV2.
  zstep. sl.
  zs. zstep. zs2. reg_as (ovf + -2) (ovf - 2).
  st16 BLC BC2 16 (dl_As L + 2976) ML (wrap16 (arr_get BC2 ML - 1)) ltac:(replace (arr_get BC2 ML - 1) with (arr_get BC2 ML + -1) by lia; apply le2_add_swrap16').
  assert (EBA : bl_adj ML BC r = arr_set BC2 ML (wrap16 (arr_get BC2 ML - 1))) by reflexivity.
  ustep GB_TRAP. zstep. try reg_as (ovf - 2 + 0) (ovf - 2).
  zstep. br_cases K.
  - apply evt_done. unfold gl2A_iter_post, agl2R. exn_7. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [rewrite EBA; exact BLC|]. left. split; [reflexivity| lia].
  - zstep. apply evt_done. unfold gl2A_iter_post, agl2R, GL3_SETUP. exn_7. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [rewrite EBA; exact BLC|]. right. split; [reflexivity| lia].
Qed.

Definition gl2A_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc ML : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL : Z) (R : deflate_state)
    (x8 x9 x11 x19 x22 x23 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x15 x16 x17 x18 BC' ovf' m',
    ms' = MS (agl2R L T ovf' mc ML x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp) F (wz GL3_SETUP) fc None m' (seg_rom bosegs)
    /\ munch (Wg2 L) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ R = bt_upd s t FC DL HP HL HM DP BC' OL SL mc
    /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536).

Lemma gl2A_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T ovf mc ML : Z) (FC DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL : Z) (R : deflate_state) (m0 : mem)
    (x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m (dl_As L + 2976) (u16s (av16 BC 16)) -> mem_inv bosegs m ->
  munch (Wg2 L) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wg2 L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  arr_len BC = 16 -> (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) ->
  ML = sd_max_length t -> 7 <= ML <= 15 -> 1 <= ovf <= 573 -> ovf <= 2 * Z.of_nat f ->
  R = gen_bitlen_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) ML ovf ->
  gb2_ok ML f (bt_upd s t FC DL HP HL HM DP BC OL SL mc) ovf ->
  evt bosegs (gl2A_loop_post L s t T mc ML FC DL HP HL HM DP OL SL R x8 x9 x11 x19 x22 x23 x28 x29 x30 gp tp F fc m0)
      (MS (agl2R L T ovf mc ML x5 x8 x9 x11 x15 x16 x17 x18 x19 x22 x23 x28 x29 x30 gp tp) F (wz GL2_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros BLC MI MU WM AM LBC RBC EML RML Ro Hf ER OK.
  { exfalso. lia. }
  pose proof (av16_zlength BC 16 ltac:(lia)) as L16. pose proof (bt_sub_fp_refl (Wg2 L)) as SUBr.
  rewrite (GL2_step t ML) in ER. destruct (gb2_ok_step t ML f s FC DL HP HL HM DP BC OL SL mc ovf OK) as [Hr OK'].
  set (r := gen_bitlen_find (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL mc) (ML - 1)) in *.
  destruct (find_char t s FC DL HP HL HM DP BC OL SL mc ML r eq_refl Hr ltac:(lia)) as (Hr1 & Z0 & NZ).
  callx (gl2A_iter T ovf mc ML r BC) drop BLC.
  1:{ exact BLC. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). } 1:{ exact LBC. } 1:{ exact RML. } 1:{ exact Ro. } 1:{ lia. } 1:{ exact Z0. } 1:{ exact NZ. } 1:{ exact RBC. }
  pose proof (av16_zlength (bl_adj ML BC r) 16 ltac:(lia)) as L16'.
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - rewrite (proj2 (Z.ltb_lt 0 (ovf - 2)) K) in ER.
    eapply (IH s t T (ovf - 2) mc ML FC DL HP HL HM DP (bl_adj ML BC r) OL SL R m0);
      [eassumption| eassumption| exact MU| exact WM| exact AM| rewrite bl_adj_len; exact LBC| apply bl_adj_range; exact RBC| exact EML| exact RML| lia| lia| exact ER| apply OK'; exact K].
  - rewrite (proj2 (Z.ltb_ge 0 (ovf - 2))) in ER by lia.
    apply evt_done. unfold gl2A_loop_post. exn_5. exists (bl_adj ML BC r), (ovf - 2). eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER|].
    split; [rewrite bl_adj_len; exact LBC| apply bl_adj_range; exact RBC].
Qed.
End GL2.
