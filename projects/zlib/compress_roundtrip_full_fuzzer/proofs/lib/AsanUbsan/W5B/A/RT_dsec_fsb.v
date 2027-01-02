(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_dsec_fsb.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (FREE RTB lift, the drain's footprint, secondary path).  NEW.
   Twins of the secondary-release ARTc step lemmas (RT_dsec_art.ds_artc, RT_dsec_art2.ds_art_nw): the same Section,
   the same `Proof using`, so the same closure argument for argument, concluding the step's fsb_miss.  And the gone
   set's growth by a released secondary map. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_art2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** a secondary map of the state misses the grant and its shadow *)
Lemma fsb_secmap : forall Σ k s W, geo_ok Σ -> nth_error (sec Σ) k = Some s -> fsb_miss_pair (lay Σ) W ->
  fsb_miss_pair (lay Σ) ((s_mb s, s_mb s + smsz (s_n s)) :: W).
Proof.
  intros Σ k s W (LO & _ & SW & _) Hk FM.
  destruct SW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
  pose proof (SF s (nth_error_In _ _ Hk)) as (_ & GB & _ & AF & _).
  apply (fsb_grant_k' (lay Σ) LO (s_mb s) (smsz (s_n s))); [exact GB| unfold apart, kFakeStackSize in *; lia| lia| lia| exact FM].
Qed.

Lemma dl_fsbk_cons_sec : forall p Σk G (m : mem) k s, dl_sig p Σk -> geo_ok Σk -> nth_error (sec Σk) k = Some s ->
  dl_fsbk p G m -> dl_fsbk p ((s_mb s, s_mb s + smsz (s_n s)) :: G) m.
Proof.
  intros p Σk G m k s (El & _) HG Hk FX.
  apply (dl_fsbk_cons p G m). - exact FX.
  - rewrite <- El. exact (fsb_secmap Σk k s [] HG Hk (fsb_miss_pair_nil _)).
Qed.

(* RT_dsec_art, Section DsArt: ds_artc (Proof using HG Hk Hlst HTZ HTZd Hzlo HW HA Hdep HQB MU WM). *)
Section DsArt.
Variables (Σ : rtsA) (m m' : mem) (W : list ivl) (k : nat) (s lst : secst) (TZ : list ivl) (zlo zhi : Z) (ws : list word).
Hypothesis HG : geo_ok Σ.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hlst : nth_error (sec Σ) (length (sec Σ) - 1) = Some lst.
Hypothesis HTZ : Forall (fun z => l_T (lay Σ) <= fst z /\ snd z <= l_T (lay Σ) + 4096) TZ.
Hypothesis HTZd : disjoint_from TZ (l_T (lay Σ)) 0x30 /\ disjoint_from TZ (l_T (lay Σ) + 48) 16 /\ disjoint_from TZ (l_T (lay Σ) + 0xc60) 1
  /\ (forall c', 1 <= c' <= 31 -> disjoint_from TZ (pc_addr (l_T (lay Σ)) c') 80) /\ disjoint_from TZ (qcacheT (l_T (lay Σ))) 32.
Hypothesis Hzlo : l_ACEIL (lay Σ) <= zlo.
Hypothesis Hzlh : zlo <= zhi.
Hypothesis HW : Forall (dzoneP Σ [] [] [k; (length (sec Σ) - 1)%nat] TZ IZ_S [] zlo zhi) W.
Hypothesis HA : ARTc Σ m.
Hypothesis Hdep : depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HQB : Forall (fun b => exists j, nth_error (r_st (pr Σ 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 j) (ql Σ ++ qg Σ).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.
#[local] Notation L := (lay Σ).
#[local] Notation NS := (length (sec Σ)).

Theorem fsb_ds_artc :
  sec_core m' (l_PAB L) (sec_nres Σ) (Z.of_nat NS - 1) -> sec_pad m' -> sec_junk m' ->
  u64arr asegs m' (l_PAB L) (upd ws k (Z_to_bv 64 (s_mb lst))) -> Z.of_nat (length ws) = sec_nres Σ ->
  firstn NS ws = map (fun s0 => Z_to_bv 64 (s_mb s0)) (sec Σ) ->
  ((k < NS - 1)%nat -> schunk_avoid_nh W lst /\ rw_cells asegs m' (s_mb lst + 24) [C8 (Z_to_bv 64 (Z.of_nat k))]) ->
  fsb_miss_pair L W.
Proof using HG Hk Hlst HTZ HTZd Hzlo HW HA Hdep HQB MU WM.
  intros _ _ _ _ _ _ _.
  pose proof HG as (LO & _ & SW & _).
  destruct SW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
  pose proof (fg_facts L LO) as (_ & _ & F2 & F0 & _ & APF & _).
  unfold apart, kFakeStackSize in APF.
  split; [|split].
  - refine (da_grant Σ W k TZ zlo zhi HG HTZ Hzlo HW 5%nat (l_FSB L) 0xb09000 (l_FSB L) kFakeStackSize _ _ _ _);
      [reflexivity| lia| lia| unfold kFakeStackSize; lia].
  - refine (da_shad_app Σ W k TZ zlo zhi HG HTZ Hzlo HW (l_FSB L) (l_FSB L + kFakeStackSize)
              (shad (l_FSB L)) (kFakeStackSize / 8) _ _ _ _ _ _); unfold kFakeStackSize in *.
    + lia.
    + lia.
    + lia.
    + intros k0 s0 Hk0 _. pose proof (SF s0 (nth_error_In _ _ Hk0)) as (_ & _ & _ & AF & _). unfold apart in AF. lia.
    + lia.
    + unfold shad. change (11571200 / 8) with 1446400.
      replace (l_FSB L + 11571200) with (l_FSB L + 1446400 * 8) by lia. rewrite Z.div_add by lia. lia.
  - (* r6 (            's driver box;                               ): the driver cells STDERR_VAR +8, GOT_STDERR +16,
       GOT_SSP +8 lie in [       ,        ), below IZ_S's four cells (INST + 0x70 .. INST + 0x2d0); the two driver
       shadow windows are the shadow of [       , +40) and [       , +40) (S_SHORT, S_OVER), an image range's shadow.
       Every concrete bound is a closed Z.leb. *)
    pose proof (dk_geo Σ HG) as (_ & _ & _ & _ & G5 & _).
    assert (IMG : forall a n, 0xc1128 <= a -> a + n <= 0xc1ec8 -> disjoint_from W a n).
    { intros a n A1 A2.
      assert (IZa : disjoint_from IZ_S a n).
      { apply dsj_forall. apply Forall_forall. intros z Hz.
        assert (Hz' : 0xc1ec8 <= fst z).
        { unfold IZ_S in Hz. cbn [In] in Hz.
          destruct Hz as [<-|[<-|[<-|[<-|[]]]]]; apply Z.leb_le; reflexivity. }
        cbv beta. lia. }
      refine (da_img Σ W k TZ zlo zhi HG HTZ Hzlo HW a n _ _ IZa); unfold SEGTOP_A; lia. }
    assert (SHW : forall lo a n, 0x10000 <= lo -> lo + 40 <= SEGTOP_A -> shad lo <= a -> a + n <= shad (lo + 40) ->
                   disjoint_from W a n).
    { intros lo a n L1 L2 L3 L4.
      refine (da_shad_app Σ W k TZ zlo zhi HG HTZ Hzlo HW lo (lo + 40) a n _ _ _ _ L3 L4).
      + lia.
      + unfold SEGTOP_A in L2. lia.
      + left. lia.
      + intros k0 s0 Hk0 _. pose proof (SF s0 (nth_error_In _ _ Hk0)) as (_ & GK & _).
        unfold grant_ok in GK. destruct GK as (_ & _ & _ & _ & GI). lia. }
    (* r-cmp at B (       ): the bcmp cells are image cells apart from IZ_S's four (INST + 0x70 .. INST + 0x2d0 =
               ..         lie above CMP_REALS + 16 =         and below CMP_FLAGS =         ) *)
    assert (IMGC : forall a n, (a = 0xc2f50 /\ n = 16) \/ (a = 0x15bda6 /\ n = 2) -> disjoint_from W a n).
    { intros a n AN.
      assert (IZa : disjoint_from IZ_S a n).
      { apply dsj_forall. apply Forall_forall. intros z Hz.
        unfold IZ_S in Hz. cbn [In] in Hz.
        destruct AN as [(-> & ->)|(-> & ->)];
          destruct Hz as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd];
          unfold i_sec_mutex, i_sec_nres, i_sec_sorted, i_gstat_alloc, INST, g_instance; lia. }
      destruct AN as [(-> & ->)|(-> & ->)];
        (refine (da_img Σ W k TZ zlo zhi HG HTZ Hzlo HW _ _ _ _ IZa); unfold SEGTOP_A; lia). }
    unfold drv_miss. split; [|split; [|split; [|split; [|split; [|split]]]]].
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply IMG; apply Z.leb_le; reflexivity.
    + apply (SHW (symaddr (RtSymsB.sec_rodata + 0xf6b2))); apply Z.leb_le; reflexivity.
    + apply (SHW 0x15875); apply Z.leb_le; reflexivity.
    + apply IMGC. left. split; reflexivity.
    + apply IMGC. right. split; reflexivity.
Qed.
End DsArt.

(* RT_dsec_art2, Section DsNw: ds_art_nw (Proof using HG Hk HLO HLZ HZ47 Hdep HQB). *)
Section DsNw.
Variables (Σ : rtsA) (k : nat) (s : secst) (lo zhi : Z).
Hypothesis HG : geo_ok Σ.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLZ : lo + 48 <= zhi.
Hypothesis HZ47 : zhi <= 2 ^ 47.
Hypothesis Hdep : depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HQB : Forall (fun b => exists j, nth_error (r_st (pr Σ 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 j) (ql Σ ++ qg Σ).

Theorem fsb_ds_art_nw : forall (m m' : mem), ARTc (recs Σ k) m ->
  munch [(s_mb s, s_mb s + smsz (s_n s)); (zhi - 48, zhi)] m m' ->
  fsb_miss_pair (lay Σ) [(s_mb s, s_mb s + smsz (s_n s)); (zhi - 48, zhi)].
Proof using HG Hk HLO HLZ HZ47 Hdep HQB.
  intros _ _ _ _. pose proof HG as (LO & _).
  apply (fsb_secmap Σ k s); [exact HG| exact Hk|].
  apply (fsb_stack (lay Σ) LO); [lia|]. exact (fsb_miss_pair_nil _).
Qed.
End DsNw.
