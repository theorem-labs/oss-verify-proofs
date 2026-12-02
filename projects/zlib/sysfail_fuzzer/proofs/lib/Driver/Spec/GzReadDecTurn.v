(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateInvCall InflateHead InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadRun GzReadCP0
  GzReadRunPf GzReadCarS GzReadUiPf GzReadSysPf GzReadTurnPf GzReadFuelSPf.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

 
Lemma dm_sys : forall g gh gh' had acc, ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh ->
  GzReadFuelSPf.dm g gh' had acc = GzReadFuelSPf.dm g gh had acc.
Proof. intros g gh gh' had acc S. unfold GzReadFuelSPf.dm, GzReadFuelSPf.qm. rewrite S. reflexivity. Qed.

Section Turn.
  Variable garb : Z -> Z -> Z.

   
  Lemma dl_turn : forall (g : gzst) (gh : ZHooksS.zgS) (had : Z) (acc : list Z) (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS)
      (z : ZIface.zstrm) (st st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
      (gh2 : ZHooksS.zgS),
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
    (if gz_avail_in g =? 0
     then gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g
     else ZIface.sret (0, g)) gh = MRet ((rc, g1), gh1) ->
    rc <> -1 -> gz_avail_in g1 <> 0 -> gz_strm g1 = GzInf z st ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st
      (ZIface.mkZCall (gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero gh1
    = MRet (st', zr, hd', gh2) ->
    ZIface.zr_rc zr <> ZIface.Z_STREAM_ERROR -> ZIface.zr_rc zr <> ZIface.Z_NEED_DICT ->
    ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR -> ZIface.zr_rc zr <> ZIface.Z_DATA_ERROR ->
    ZIface.zr_rc zr <> ZIface.Z_STREAM_END ->
    had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) <> 0 ->
    let q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end in
    let g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                 (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr)
                    (gz_set_next_in (GpBuf (q + ZIface.zr_consumed zr)) g1)) in
    let g2 := if 0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr)) then gz_set_junk 0 g2c else g2c in
    GzReadFuelSPf.dm g2 gh2 had (acc ++ ZIface.zr_output zr) < GzReadFuelSPf.dm g gh had acc
    /\ RP.dinv g2 /\ Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had /\ SysState.sys_wf (ZHooksS.gs_sys gh2).
  Proof.
    intros g gh had acc rc g1 gh1 z st st' zr hd' gh2 D W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a.
    pose proof (GzReadTurnPf.decomp_turn garb g (gz_blks g) gh had acc rc g1 gh1 z st st' zr hd' gh2
                  D (Permutation_refl _) W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a) as T.
    cbv zeta in T |- *. destruct T as (PR & D2 & HA2 & W2').
    split; [| exact (conj D2 (conj HA2 W2'))].
     
    destruct (GzReadFuelSPf.runLd_ex _ _ _ _ _ _ gh (RP.refill_run garb g (gz_blks g) D (Permutation_refl _)) W)
      as ([rc' g1'] & gh1' & E1' & W1 & K1 & RF).
    rewrite E1 in E1'. injection E1' as R1 R2 R3. subst rc' g1' gh1'.
    destruct RF as (D1 & _ & _ & _ & S1 & _ & _ & _ & _). cbn [fst snd] in D1, S1.
     
    assert (Q1 : GzReadFuelSPf.qm g1 gh1 <= GzReadFuelSPf.qm g gh /\ gz_fd g1 = gz_fd g).
    { destruct (gz_avail_in g =? 0).
      - destruct (GzReadFuelSPf.gz_avail_fl garb StrError.strerror_m g gh (rc, g1) gh1 (GzReadFuelSPf.sysok_of_wf _ W)
                    (GzReadFuelSPf.dinv_avail g D) E1) as (_ & _ & FD & Q).
        exact (conj Q FD).
      - apply GzReadCP0.sret_mret in E1 as (E1 & ->). injection E1 as _ ->. split; [lia | reflexivity]. }
     
    assert (KZ : 0 <= ZIface.zr_consumed zr).
    { destruct (GzReadFuelSPf.turn_zc g1 z st (had - Z.of_nat (length acc)) D1 HS ltac:(lia) ltac:(lia))
        as (ZC & LEN' & _ & C4 & UI).
      destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 UI LEN' ZC E2) as (_ & K0).
      exact K0. }
    assert (SY : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys gh1)
      by exact (GzReadSysPf.gz_inflate_hm_sys garb st _ _ z gh1 _ gh2 E2).
    unfold GzReadFuelSPf.dm, GzReadFuelSPf.qm in *. destruct Q1 as (Q1 & FD1).
    rewrite SY. rewrite FD1 in Q1.
    destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr)));
      cbn [gz_fd gz_avail_in gz_set_junk gz_set_strm gz_set_avail_in gz_set_next_in GzReadTurnPf.GS.gz_avail_in
           GzReadTurnPf.GS.gz_set_junk GzReadTurnPf.GS.gz_set_strm GzReadTurnPf.GS.gz_set_avail_in
           GzReadTurnPf.GS.gz_set_next_in] in PR |- *;
      rewrite FD1; rewrite length_app, Nat2Z.inj_add in *; lia.
  Qed.
End Turn.

 
Lemma dl_entry : forall (g : gzst) (gh : ZHooksS.zgS) (had : Z),
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
  0 <= had < 2 ^ 21 ->
  RP.dinv g /\ SysState.sys_wf (ZHooksS.gs_sys gh) /\ Z.of_nat (length (@nil Z)) <= had /\ had < 2 ^ 32
  /\ 0 <= GzReadFuelSPf.dm g gh had [] /\ GzReadFuelSPf.dm g gh had [] < Z.of_nat GZ_RD_FUEL.
Proof.
  intros g gh had RH MO RW HG W F2 HB.
  pose proof (GzReadTurnPf.dinv_entry g RH MO RW HG) as D.
  assert (CP : GzReadCP0.gz_cp0 g).
  { unfold GzReadCP0.gz_cp0. intros HC. rewrite HG in HC. unfold GZIP, COPY in HC. lia. }
  pose proof (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2) as J.
  destruct J as (_ & _ & _ & _ & QB).
  pose proof (GzReadFuelSPf.qm_nonneg g gh RH) as Q0.
  pose proof GzReadFuelSPf.GZ_RD_FUEL_Z as G1.
  split; [exact D|]. split; [exact W|]. split; [cbn; lia|]. split; [lia|].
  unfold GzReadFuelSPf.dm, GzReadFuelSPf.QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX in *. cbn [length Z.of_nat].
  split; lia.
Qed.
