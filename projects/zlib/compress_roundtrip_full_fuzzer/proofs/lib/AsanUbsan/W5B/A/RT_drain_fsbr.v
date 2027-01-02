(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_drain_fsbr.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (FREE RTB lift, the drain's footprint at its exits).  NEW.
   `fsb_run L m m'` (RT_fsbrun, re-exported here): the run from m to m' keeps every cell outside a gone set G viewable
   (wmono_off G = the drain's wmono_out, word for word), G misses the fake-stack box (fsb_miss), and the box keeps its
   contents (fsb_keep).  This is the form             's bridge rtb_carry_k reads.  Also: a dzone write set misses the
   whole grant and its shadow (fsb_dzone), from the drain kit's own disjointness lemmas. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export AsanUbsan.W5B.A.RT_fsbrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(*         fsb_run and its four run lemmas moved to RT_fsbrun (on RT_fsbmiss alone, so the free statements can state
   it); the drain's wmono_out converts to its wmono_off. *)
Lemma wmono_wmono_out : forall G (m1 m2 m3 : mem), wmono asegs m1 m2 -> wmono_out G m2 m3 -> wmono_out G m1 m3.
Proof. intros G m1 m2 m3 W12 W23 x Hx Ho. exact (W23 x (W12 x Hx) Ho). Qed.

(** one step's keep, from its munch and its write set's miss of the whole grant *)
Lemma fsb_keep_step : forall L W (m m' : mem), munch W m m' -> fsb_miss_pair L W -> fsb_keep L m m'.
Proof. intros L W m m' MU FW. exact (fsb_keep_munch L W m m' MU (fsb_miss_of_pair L W FW)). Qed.

(** a stack-window write set above the allocation ceiling *)
Lemma fsb_stk_win : forall Σ W zlo zhi, geo_ok Σ -> l_ACEIL (lay Σ) <= zlo ->
  Forall (fun iv => zlo <= fst iv /\ snd iv <= zhi) W -> fsb_miss_pair (lay Σ) W.
Proof.
  intros Σ W zlo zhi HG Hz HW. pose proof (fsb_below_aceil Σ HG) as (B1 & B2).
  exact (fsb_stk_gen (lay Σ) W zlo zhi ltac:(destruct (fg_facts (lay Σ) (proj1 HG)) as (_ & _ & _ & F0 & _); lia) ltac:(lia) ltac:(lia) HW).
Qed.

(** a dzone write set (RT_drain_kit) misses the whole grant and its shadow *)
(* r6 (            's driver box,                               ): fsb_miss_pair gains drv_miss.  The three driver
   cells lie in the image, [       ,        ), so the image zones IZ must miss that window (premise HIZd; the drain's
   IZ_Q is the queue's two cells at         /        ); the two driver shadow windows are the shadow of
   [S_OVER, +40) and [S_SHORT, +40), inside the image's own shadow (dk_shad_app_hw over an image range, which misses the
   primary and every secondary map).  The shadow bounds are concrete and computed by Z.leb, never by lia over / 8. *)
Lemma fsb_dzone : forall Σ D DSH DS TZ IZ DC zlo zhi W,
  geo_ok Σ ->
  (forall c i, In (c, i) D -> 1 <= c <= 31 /\ exists st, nth_error (r_st (pr Σ c)) i = Some st) ->
  (forall c i, In (c, i) DSH -> 1 <= c <= 31 /\ exists st, nth_error (r_st (pr Σ c)) i = Some st) ->
  (forall c, In c DC -> 1 <= c <= 31) ->
  Forall (fun z => 0x10000 <= fst z /\ snd z <= SEGTOP_A) IZ ->
  (* r-cmp at B (       ): the zones above the driver cells also miss the bcmp cells (RT_fsbmiss.img_apart) *)
  Forall (fun z => img_apart (fst z) (snd z)) IZ ->
  Forall (fun z => l_T (lay Σ) <= fst z /\ snd z <= l_T (lay Σ) + 4096) TZ ->
  l_ACEIL (lay Σ) <= zlo ->
  Forall (dzone Σ D DSH DS TZ IZ DC zlo zhi) W -> fsb_miss_pair (lay Σ) W.
Proof.
  intros Σ D DSH DS TZ IZ DC zlo zhi W HG HD HDSH HDC HIZ HIZd HTZ Hzlo HW.
  pose proof HG as (LO & _ & SW & _). destruct SW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
  pose proof (fg_facts (lay Σ) LO) as (_ & _ & F2 & F0 & _ & APF & _). unfold apart, kFakeStackSize in APF.
  assert (IMG : forall a n, 0xc1128 <= a -> a + n <= 0xc1ec8 -> disjoint_from W a n).
  { intros a n A1 A2.
    assert (IZa : disjoint_from IZ a n).
    { apply dsj_forall. eapply Forall_impl; [|exact HIZd]. intros z Hz. cbv beta in Hz |- *. lia. }
    refine (dk_img Σ D DSH DS TZ IZ DC zlo zhi HG HD HDSH HDC HIZ HTZ Hzlo W HW a n _ _ IZa); unfold SEGTOP_A; lia. }
  assert (SHW : forall lo a n, 0x10000 <= lo -> lo + 40 <= SEGTOP_A -> shad lo <= a -> a + n <= shad (lo + 40) ->
                 disjoint_from W a n).
  { intros lo a n L1 L2 L3 L4. pose proof (dk_geo Σ HG) as (_ & _ & _ & _ & G5 & _).
    refine (dk_shad_app_hw Σ D DSH DS TZ IZ DC zlo zhi HG HD HDSH HDC HIZ HTZ Hzlo W HW lo (lo + 40) a n _ _ _ _ L3 L4).
    - lia.
    - unfold SEGTOP_A in L2. lia.
    - left. lia.
    - intros k0 s0 Hk0 _. pose proof (SF s0 (nth_error_In _ _ Hk0)) as (_ & GK & _).
      unfold grant_ok in GK. destruct GK as (_ & _ & _ & _ & GI). lia. }
  split; [|split].
  - refine (dk_grant_hw Σ D DSH DS TZ IZ DC zlo zhi HG HD HDSH HDC HIZ HTZ Hzlo W HW 5%nat
              (l_FSB (lay Σ)) 0xb09000 (l_FSB (lay Σ)) kFakeStackSize _ _ _ _); [reflexivity| lia| lia| unfold kFakeStackSize; lia].
  - refine (dk_shad_app_hw Σ D DSH DS TZ IZ DC zlo zhi HG HD HDSH HDC HIZ HTZ Hzlo W HW (l_FSB (lay Σ))
              (l_FSB (lay Σ) + kFakeStackSize) (shad (l_FSB (lay Σ))) (kFakeStackSize / 8) _ _ _ _ _ _); unfold kFakeStackSize in *.
    + lia.
    + lia.
    + lia.
    + intros k0 s0 Hk0 _. pose proof (SF s0 (nth_error_In _ _ Hk0)) as (_ & _ & _ & AF & _). unfold apart in AF. lia.
    + lia.
    + unfold shad. change (11571200 / 8) with 1446400.
      replace (l_FSB (lay Σ) + 11571200) with (l_FSB (lay Σ) + 1446400 * 8) by lia. rewrite Z.div_add by lia. lia.
  - (* STDERR_VAR +8, GOT_STDERR +16, GOT_SSP +8; then DRV_SH_SHORT +5 (S_SHORT =        ), DRV_SH_OVER +5
       (S_OVER =        ); every bound is a closed Z.leb *)
    (* r-cmp at B (       ): the bcmp cells, image cells the zones miss by HIZd's right arm *)
    assert (IMGC : forall a n, (a = 0xc2f50 /\ n = 16) \/ (a = 0x15bda6 /\ n = 2) -> disjoint_from W a n).
    { intros a n AN.
      assert (IZa : disjoint_from IZ a n).
      { apply dsj_forall. eapply Forall_impl; [|exact HIZd]. intros z Hz. cbv beta in Hz |- *.
        destruct AN as [(-> & ->)|(-> & ->)]; lia. }
      destruct AN as [(-> & ->)|(-> & ->)];
        (refine (dk_img Σ D DSH DS TZ IZ DC zlo zhi HG HD HDSH HDC HIZ HTZ Hzlo W HW _ _ _ _ IZa); unfold SEGTOP_A; lia). }
    unfold drv_miss. split; [|split; [|split; [|split; [|split; [|split]]]]].
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply (SHW (symaddr (RtSymsB.sec_rodata + 0xf6b2))); apply Z.leb_le; reflexivity.
    + apply (SHW 0x15875); apply Z.leb_le; reflexivity.
    + apply IMGC. left. split; reflexivity.
    + apply IMGC. right. split; reflexivity.
Qed.
