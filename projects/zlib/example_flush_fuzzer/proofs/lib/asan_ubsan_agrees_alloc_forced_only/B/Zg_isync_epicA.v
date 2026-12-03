(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync ZApiInst ZSyncInst ZSyncRel
  ZSyncStep ZSyncStep2 ZSyncStep3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Z_zriA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_iresetGA Zg_isync_rstA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the input window of the call: the next ain bytes of c after total_in (F's lemma, on bsegs) *)
Lemma isy_window : forall (m : mem) C (l : list Z) ti ain,
  bytes_at bsegs m C (to_bytes l) -> Forall (fun c => 0 <= c < 256) l -> 0 <= ti -> 0 <= ain -> ti + ain <= zlength l ->
  bytes_at bsegs m (C + ti) (to_bytes (zfirstn ain (zskipn ti l)))
  /\ Z.of_nat (length (zfirstn ain (zskipn ti l))) = ain
  /\ Forall (fun c => 0 <= c < 256) (zfirstn ain (zskipn ti l)).
Proof.
  intros m C l ti ain BY RNG T0 A0 TL. unfold zfirstn, zskipn, zlength, to_bytes in *.
  assert (LEN : length (firstn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) = Z.to_nat ain).
  { first [rewrite firstn_length | rewrite length_firstn]. first [rewrite skipn_length | rewrite length_skipn]. lia. }
  split; [| split; [rewrite LEN; lia|]].
  - rewrite <- (firstn_skipn (Z.to_nat ti) l) in BY. rewrite map_app in BY.
    apply (proj1 (bytes_at_app bsegs m C _ _)) in BY. destruct BY as [_ BY].
    rewrite length_map in BY. first [rewrite firstn_length in BY | rewrite length_firstn in BY].
    replace (Z.of_nat (Nat.min (Z.to_nat ti) (length l))) with ti in BY by lia.
    rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) in BY. rewrite map_app in BY.
    apply (proj1 (bytes_at_app bsegs m (C + ti) _ _)) in BY. exact (proj1 BY).
  - rewrite <- (firstn_skipn (Z.to_nat ti) l) in RNG. apply Forall_app in RNG. destruct RNG as [_ R2].
    rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) in R2. apply Forall_app in R2. exact (proj1 R2).
Qed.

Lemma isy_wint_m5 : wint Z_BUF_ERROR = wz (-5). Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma isy_wint_m3 : wint Z_DATA_ERROR = wz (-3). Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma isy_wint_0 : wint Z_OK = wz 0. Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma isy_wrap64 : forall v, 0 <= v < 2^64 -> wrap64 v = v.
Proof. intros v H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). apply land_ones64. exact H. Qed.

(** the state's tail cells do not see the restores' writes (on a destructed state, as F's) *)
Lemma isy_rst_st_T : forall s fl pad, isT_cells (isy_rst_st s fl) pad = isT_cells s pad.
Proof. intros s fl pad. destruct s. reflexivity. Qed.

(** a 64-bit cell holds its value mod 2^64: the stream's total_out needs no range premise *)
Lemma isy_wz_mod : forall t, wz (t mod 2^64) = wz t.
Proof.
  intros t. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  apply Z.mod_mod. lia.
Qed.
Lemma isy_zs_pub_to : forall a b c d e t p1 p2, zs_pub a b c d e (t mod 2^64) p1 p2 = zs_pub a b c d e t p1 p2.
Proof. intros. unfold zs_pub. rewrite isy_wz_mod. reflexivity. Qed.

(** B's relation asks -1 <= back <= bkmax mode of the state; the Z_OK state has back = -1 *)
Lemma isy_bk_ok : forall s fl, Z_zriA.bk_ok (isy_rst_st (irg_keep s) fl).
Proof.
  intros s fl. pose proof (Z_zriA.bkmax_range TYPE) as R. destruct s. unfold Z_zriA.bk_ok.
  change (-1 <= -1 <= Z_zriA.bkmax TYPE). lia.
Qed.

Section APART.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** a client address is not the shadow address of a live byte *)
Lemma art_not_shadow : forall (Σ : rts RT) (m : mem) sp p n e y,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= sp -> In (p, n) (rt_live RT Σ) -> p <= e < p + n ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp y -> 0 <= y < 2^64 -> y <> shad e.
Proof using AF.
  intros Σ m sp p n e y HA LOW IN HE AC YR EQ.
  set (m' := write_to_mem m (wa y) [Z_to_bv 8 255]).
  assert (HA' : ART RT Σ m').
  { apply (af_frame RT AF Σ m m' sp HA LOW); [| apply wmono_write; apply wmono_refl].
    intros a NA. unfold m'. rewrite write_to_mem_spec by (cbn [length]; lia). cbn [length].
    destruct (Z.leb_spec0 y (bv_unsigned a)); destruct (Z.ltb_spec0 (bv_unsigned a) (y + Z.of_nat 1)); cbn [andb]; try reflexivity.
    exfalso. apply NA. replace (bv_unsigned a) with y by lia. exact AC. }
  destruct (proj2 (af_acc_live RT AF Σ m' p n HA' IN) (e - p) ltac:(lia)) as (b & SB & OK).
  replace (p + (e - p)) with e in SB, OK by lia. rewrite <- EQ in SB.
  pose proof (bytes_at_write_same bsegs m y [Z_to_bv 8 255] ltac:(lia) ltac:(cbn [length]; lia)) as WB. fold m' in WB.
  destruct SB as (_ & _ & SB). destruct WB as (_ & _ & WB).
  specialize (SB 0%nat ltac:(cbn [length]; lia)). specialize (WB 0%nat ltac:(cbn [length]; lia)).
  rewrite WB in SB. cbn [nth_error] in SB. injection SB as <-.
  unfold sh_ok in OK. rewrite Z_to_bv_unsigned in OK. change (bv_wrap 8 255) with 255 in OK. lia.
Qed.

(** an interval of client addresses against the shadow run of a live chunk of k granules *)
Lemma art_apart_shadow : forall (Σ : rts RT) (m : mem) sp p (k : nat) A B,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= sp -> In (p, 8 * Z.of_nat k) (rt_live RT Σ) -> p mod 8 = 0 -> 0 <= p -> 0 < Z.of_nat k ->
  (forall y, A <= y < B -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp y) -> 0 <= A -> A < B -> B <= 2^64 ->
  B <= shad p \/ shad p + Z.of_nat k <= A.
Proof using AF.
  intros Σ m sp p k A B HA LOW IN P8 P0 K0 CL A0 AB BH.
  destruct (Z.le_gt_cases B (shad p)) as [H1|H1]; [left; exact H1|].
  destruct (Z.le_gt_cases (shad p + Z.of_nat k) A) as [H2|H2]; [right; exact H2|].
  exfalso.
  assert (SP0 : 0 <= shad p) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  destruct (Z.le_gt_cases A (shad p)) as [H3|H3].
  - (* the chunk's first shadow byte is in the interval *)
    assert (Y1 : A <= shad p < B) by (split; assumption).
    apply (art_not_shadow Σ m sp p (8 * Z.of_nat k) p (shad p) HA LOW IN ltac:(lia) (CL _ Y1) ltac:(lia)).
    reflexivity.
  - (* the interval starts inside the chunk's shadow run *)
    assert (Y1 : A <= A < B) by lia.
    apply (art_not_shadow Σ m sp p (8 * Z.of_nat k) (p + 8 * (A - shad p)) A HA LOW IN ltac:(lia) (CL _ Y1) ltac:(lia)).
    rewrite (shad_add8 p (A - shad p) P8). lia.
Qed.

End APART.
