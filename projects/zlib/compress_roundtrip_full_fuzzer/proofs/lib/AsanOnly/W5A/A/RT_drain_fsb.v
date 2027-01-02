(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             ,                   (FREE RTB lift, the drain's footprint).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   The drain carries `dl_fsbk p G m` beside its gone set G (RT_drain_ldefs): G misses the fake-stack grant and its
   shadow, and the grant and its shadow keep their start contents.  This file holds
   - the step lemmas the edited drain records call (dl_fsbk_sig and friends);
   - twins of the drain's ARTc step lemmas: the same Section, the same `Proof using` (so the same closure, argument
     for argument), concluding the step's fsb_miss instead.  kr_gone_edit's TWIN rebuilds a record's own call of
     the original with the twin's name. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_cdk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. the step lemmas *)

Lemma dl_fsbk_init : forall p, dl_fsbk p [] (dl_m0 p).
Proof. intros p. split; [exact (fsb_miss_nil _) | exact (fsb_keep_refl _ _)]. Qed.

(* A step's write set is shown to miss the WHOLE grant and its shadow (fsb_miss_pair,             's kit form);
   fsb_miss_of_pair narrows it to the box the bridge reads (fsb_miss, fsb_keep). *)
Lemma dl_fsbk_lay : forall p G (m m' : mem) W,
  dl_fsbk p G m -> munch W m m' -> fsb_miss_pair (lay (dl_Σ0 p)) W -> dl_fsbk p G m'.
Proof.
  intros p G m m' W (FG & FK) MU FW. split; [exact FG|].
  exact (fsb_keep_trans _ _ _ _ FK (fsb_keep_munch _ _ _ _ MU (fsb_miss_of_pair _ _ FW))).
Qed.

Lemma dl_fsbk_sig : forall p Σk G (m m' : mem) W,
  dl_sig p Σk -> dl_fsbk p G m -> munch W m m' -> fsb_miss_pair (lay Σk) W -> dl_fsbk p G m'.
Proof. intros p Σk G m m' W (El & _) FX MU FW. rewrite El in FW. exact (dl_fsbk_lay p G m m' W FX MU FW). Qed.

Lemma dl_fsbk_nil : forall p G (m m' : mem), dl_fsbk p G m -> munch [] m m' -> dl_fsbk p G m'.
Proof. intros p G m m' FX MU. exact (dl_fsbk_lay p G m m' [] FX MU (fsb_miss_pair_nil _)). Qed.

Lemma dl_fsbk_eq : forall p G (m m' : mem), dl_fsbk p G m -> m' = m -> dl_fsbk p G m'.
Proof. intros p G m m' FX ->. exact FX. Qed.

(** a run's gone set grows by an interval that misses the grant and its shadow *)
Lemma dl_fsbk_cons : forall p G (m : mem) a b, dl_fsbk p G m -> fsb_miss_pair (lay (dl_Σ0 p)) [(a, b)] ->
  dl_fsbk p ((a, b) :: G) m.
Proof.
  intros p G m a b (FG & FK) F. split; [|exact FK].
  exact (fsb_miss_app _ [(a, b)] G (fsb_miss_of_pair _ _ F) FG).
Qed.

(** ** 2. the grant and its shadow lie below the allocation ceiling *)

Lemma fsb_below_aceil : forall Σ, geo_ok Σ ->
  l_FSB (lay Σ) + kFakeStackSize <= l_ACEIL (lay Σ) /\ shad (l_FSB (lay Σ)) + kFakeStackSize / 8 <= l_ACEIL (lay Σ).
Proof.
  intros Σ HG.
  pose proof (dk_grant Σ HG 5%nat (l_FSB (lay Σ)) 0xb09000 eq_refl ltac:(lia)) as (B0 & B1 & _).
  pose proof (dk_geo Σ HG) as (G1 & G2 & _).
  assert (E44 : 2 ^ 44 = 17592186044416) by reflexivity. assert (E47 : 2 ^ 47 = 140737488355328) by reflexivity.
  unfold kFakeStackSize. unfold shad in *. split; [lia|].
  change (0xb09000 / 8) with 1446400. Z.div_mod_to_equations. lia.
Qed.

(* r6 (            's driver box): fsb_miss_pair gains drv_miss; a window above the fake stack's shadow is far above
   the driver cells and their shadow windows (0 <= l_FSB, so its shadow starts at or above SHB) *)
Lemma fsb_stk_gen : forall L W zlo zhi, 0 <= l_FSB L ->
  l_FSB L + kFakeStackSize <= zlo -> shad (l_FSB L) + kFakeStackSize / 8 <= zlo ->
  Forall (fun iv => zlo <= fst iv /\ snd iv <= zhi) W -> fsb_miss_pair L W.
Proof.
  intros L W zlo zhi H0 H1 H2 HW. induction HW as [|[lo hi] W' (Hlo & _) _ IH].
  - exact (fsb_miss_pair_nil L).
  - destruct IH as (I1 & I2 & I3). cbn [fst snd] in Hlo.
    (* r-cmp (       ): lo is above the bcmp cells as well (         <= lo) *)
    assert (LO2 : (symaddr (Symbols.Asan.Sec.s_got + 0xcf8)%Z) <= lo /\ DRV_SH_SHORT + 5 <= lo /\ (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x100)%Z) <= lo).
    { assert (S0 : 0 <= l_FSB L / 8) by (apply Z.div_pos; lia).
      unfold shad, SHB, kFakeStackSize in H2. change (11571200 / 8) with 1446400 in H2.
      unfold DRV_SH_SHORT. set (q := l_FSB L / 8) in *. clearbody q. lia. }
    split; [|split].
    + cbn [disjoint_from]. split; [lia | exact I1].
    + cbn [disjoint_from]. split; [lia | exact I2].
    + apply drv_miss_cons; [right; lia | right; lia | exact I3].
Qed.

(** the shadow of [a, a + 8 q) written as (shad a, shad a + q), apart from the grant *)
Lemma fsb_shad_k : forall L, layout_ok L -> forall a q W, 0 <= a -> 0 <= q -> a + 8 * q <= 2 ^ 47 ->
  (a + 8 * q <= l_FSB L \/ l_FSB L + kFakeStackSize <= a) -> (a + 8 * q <= 0x15875 \/ 0x20000 <= a) -> fsb_miss_pair L W ->
  fsb_miss_pair L ((shad a, shad a + q) :: W).
Proof.
  intros L LO a q W Ha Hq Hb HF HW FM.
  replace (shad a + q) with (shad (a + 8 * q)).
  - exact (fsb_shad_ok L LO a (a + 8 * q) W Ha Hb HF HW FM).
  - unfold shad. replace (a + 8 * q) with (a + q * 8) by lia. rewrite Z.div_add by lia. lia.
Qed.

(** the chunk-dealloc write set (RT_drain_cdk.W_CD) misses the grant and its shadow *)
Lemma fsb_W_CD : forall L, layout_ok L -> forall c sp, 1 <= c <= 31 -> l_ACEIL L <= sp - 1024 ->
  fsb_miss_pair L (W_CD (l_T L) (l_SB L) c sp).
Proof.
  intros L LO c sp Hc Hsp.
  pose proof (fg_facts L LO) as (_ & _ & _ & _ & _ & _ & PS & _).
  pose proof (prb_region L LO c ltac:(lia)) as (R1 & R2).
  unfold W_CD.
  apply (fsb_T L LO); [unfold pc_addr; lia| unfold pc_addr; lia|].
  apply (fsb_T L LO); [lia| lia|].
  apply (fsb_prb L LO); [unfold rinfo, RIS_of; lia| unfold rinfo, RIS_of; lia|].
  apply (fsb_prb L LO); [unfold fa, rb in *; lia| unfold fa, rb, kFaCap in *; lia|].
  apply (fsb_prb_shad L LO); [unfold rb, kUserCap in *; lia| lia|].
  apply (fsb_stack L LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.

(** the batch path's call (class 24, below the drain's frame) *)
Lemma fsb_W_CD24_dl : forall p Σk, dl_ok p -> dl_sig p Σk -> geo_ok Σk ->
  fsb_miss_pair (lay Σk) (W_CD (l_T (lay Σk)) (l_SB (lay Σk)) 24 (dl_usp p - 2288 - 112)).
Proof.
  intros p Σk (_ & _ & HLO & HLO2 & _) (El & _) (LO & _).
  apply (fsb_W_CD (lay Σk) LO); [lia|]. rewrite El. lia.
Qed.

(** ** 3. twins of the drain's ARTc step lemmas *)

(* RT_drain_art4, Section ArtS: artc_stk (Proof using HG Hzlo HWs HA Hdep HQB MU WM). *)
Section ArtS.
Variables (Σ : rtsA) (m m' : mem) (W : list ivl) (zlo zhi : Z).
Hypothesis HG : geo_ok Σ.
Hypothesis Hzlo : l_ACEIL (lay Σ) <= zlo.
Hypothesis Hzlh : zlo <= zhi.
Hypothesis HWs : Forall (fun iv => zlo <= fst iv /\ snd iv <= zhi) W.
Hypothesis HA : ARTc Σ m.
Hypothesis Hlive : live_wf Σ.
Hypothesis Hdep : depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HQB : Forall (fun b => exists j, nth_error (r_st (pr Σ 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 j) (ql Σ ++ qg Σ).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.

Theorem fsb_artc_stk : fsb_miss_pair (lay Σ) W.
Proof using HG Hzlo HWs HA Hdep HQB MU WM.
  clear - HG Hzlo HWs. pose proof (fsb_below_aceil Σ HG) as (B1 & B2).
  exact (fsb_stk_gen (lay Σ) W zlo zhi ltac:(destruct (fg_facts (lay Σ) (proj1 HG)) as (_ & _ & _ & F0 & _); lia) ltac:(lia) ltac:(lia) HWs).
Qed.
End ArtS.
