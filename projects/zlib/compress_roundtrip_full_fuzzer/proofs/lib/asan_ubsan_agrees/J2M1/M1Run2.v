(*         (J2-M1,           ): [m1_run_open], deflate_run from an open state (class SF0, Z_NO_FLUSH / Z_FINISH,
   any room > 0). See M1Run for the exits. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1SlowNF M1Calls M1Status M1Status2 M1Run.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* D1b (mmap-port): the fast side takes the pending tokens' window clause; the slow side's ZRSideInv carries it *)
Lemma side_fast : forall g toks t, cfg_func (dg_level g) = DfFast ->
  BsFloor g t -> DfSide (d_ls t) -> DfSnap (d_ts t) -> Forall (WinOkTok (dg_max_dist g)) toks -> m1_side g toks t.
Proof.
  intros g toks t E HB HD HS Hw. split; [intros E'; rewrite E in E'; discriminate E' | split; [intros _; auto | exact Hw]].
Qed.

Lemma side_slow : forall g toks t, cfg_func (dg_level g) = DfSlow -> ZRSideInv g toks t -> m1_side g toks t.
Proof.
  intros g toks t E HZ. split; [intros _; exact HZ | split; [intros E'; rewrite E in E'; discriminate E'|]].
  destruct HZ as (_ & _ & _ & _ & _ & _ & Hw). exact Hw.
Qed.

Lemma side_win : forall g toks t, m1_side g toks t -> Forall (WinOkTok (dg_max_dist g)) toks.
Proof. intros g toks t (_ & _ & Hw). exact Hw. Qed.

Theorem m1_run_open : forall wbits s fed flush c t1,
  m1_wb_ok wbits -> m1_open wbits s fed -> 0 <= zs_availout (d_strm s) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate_run flush s = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits s fed flush c t1 Hw Ho Havo Hfl Hrun.
  pose proof Ho as Ho0.
  destruct Ho as (hdr & evs & slid & Ins & toks & Hh & Hst & Hwr & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside).
  pose proof Hcfg as (Hgeo & Hlv & _ & Hse).
  destruct Hside as (HsS & HsF & Hwt).
  assert (Havo0 : 0 <= zs_availout (d_strm s)) by lia.
  assert (Hlv0 : 0 < dg_level (d_cfg s)) by lia.
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (dispatch_sf flush s Hcfg) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  revert Hrun. destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf; intros Hrun; cbv iota in Hrun.
  - exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
  - (* ===== fast ===== *)
    destruct (HsF eq_refl) as (HBsf & HDfS & HSn).
    destruct Hfl as [-> | ->].
    + change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun.
      rewrite orb_false_r in Hrun. revert Hrun.
      destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
        intros Hrun; cbv iota in Hrun.
      * destruct (deflate_fast_nf (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI HBsf HDfS Havo0)
          as (s' & evs' & slid' & Ins' & toks' & Ef & HI' & HSide' & HBsf' & HO' & H0' & HCh' & Hdnx & Hcons & HT'
              & Havo' & HSn' & HWn' & HSpC).
        rewrite Ef in Hrun. cbv iota in Hrun.
        destruct (HSn' Hlv0 HSn) as (HSns' & HSevs).
        destruct (HWn' Hwt) as (Hwt' & HWevs).
        exact (run_needmore wbits s' fed c t1 Hw
                 (m1_open_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                    Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HSevs HWevs (HSpC Hlv0)
                    (side_fast _ toks' s' Ecf HBsf' HSide' HSns' Hwt')
                    (deflate_fast_status _ _ _ _ Ef))
                 Hrun).
      * change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in Hrun. cbn [negb] in Hrun. cbv iota in Hrun.
        injection Hrun as <- <-.
        split; [split; [exact Hw | right; left; exact Ho0] | intros E; exfalso; exact (ok_not_end E)].
    + change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
      rewrite orb_true_r in Hrun. cbv iota in Hrun.
      destruct (fast_call_fin (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI HBsf HDfS Havo0)
        as (bs & s' & evs' & Ef & HO' & HCh' & Hcons & Hdnx & Ewr' & Ecfg' & HSpC & Hout).
      rewrite Ef in Hrun.
      destruct Hout as [(evs0 & evf & Ee & H0s & Hl1 & HT' & Hin' & Hla' & Hck' & Hti' & Hbs & HSnF & HWF)
                       | (slid' & Ins' & toks' & Ebs & Eav0 & H0' & HI' & HSide' & HBsf' & HT' & HSnN & HWN)].
      * subst evs'.
        pose proof (m1_closing_after wbits s fed hdr evs slid Ins toks s' evs0 evf Hh Hwr Hev H0 HC HT HI Hfed Hcfg
                      HO' HCh' Hcons Hdnx Ewr' Ecfg' H0s Hl1 HT' Hin' Hla' Hck' Hti' (HSnF Hlv0 HSn) (HWF Hwt) (HSpC Hlv0)) as Hcl.
        destruct Hbs as [(-> & _) | (-> & Hav1)]; cbv iota in Hrun.
        -- exact (run_finstarted wbits s' fed c t1 Hw Hcl Hrun).
        -- exact (run_findone wbits s' fed c t1 Hw Hcl
                    (fun _ => evchain_fin_drained evs0 evf _ _ _ _ _ _ HCh' Havo0 Hav1) Hrun).
      * subst bs. cbv iota in Hrun.
        destruct (HSnN Hlv0 HSn) as (HSns' & HSevs).
        destruct (HWN Hwt) as (Hwt' & HWevs).
        exact (run_needmore wbits s' fed c t1 Hw
                 (m1_open_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                    Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' HSevs HWevs (HSpC Hlv0)
                    (side_fast _ toks' s' Ecf HBsf' HSide' HSns' Hwt')
                    (deflate_fast_status _ _ _ _ Ef))
                 Hrun).
  - (* ===== slow ===== *)
    pose proof (HsS eq_refl) as HZS.
    destruct Hfl as [-> | ->].
    + change (Z.eqb Z_NO_FLUSH Z_NO_FLUSH) with true in Hrun. cbn [negb andb] in Hrun.
      rewrite orb_false_r in Hrun. revert Hrun.
      destruct (negb (Z.eqb (zlen (zs_in (d_strm s))) 0) || negb (Z.eqb (ls_lookahead (d_ls s)) 0)) eqn:Ecnd;
        intros Hrun; cbv iota in Hrun.
      * destruct (deflate_slow_nf (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI Havo0)
          as (s' & evs' & slid' & Ins' & toks' & Ef & HI' & HO' & H0' & HCh' & Hdnx & Hcons & HT' & Havo' & HTI' & HSpC).
        rewrite Ef in Hrun. cbv iota in Hrun.
        destruct (HTI' Hlv0 HZS) as (HZS' & HSevs).
        exact (run_needmore wbits s' fed c t1 Hw
                 (m1_open_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                    Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' (evsnap_dfsnap _ _ HSevs)
                    (evsnap_win _ _ HSevs) HSpC
                    (side_slow _ toks' s' Ecf HZS')
                    (deflate_slow_status _ _ _ _ Ef))
                 Hrun).
      * change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in Hrun. cbn [negb] in Hrun. cbv iota in Hrun.
        injection Hrun as <- <-.
        split; [split; [exact Hw | right; left; exact Ho0] | intros E; exfalso; exact (ok_not_end E)].
    + change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
      rewrite orb_true_r in Hrun. cbv iota in Hrun.
      destruct (slow_call_fin (d_cfg s) _ _ (m1_wrap wbits) slid Ins toks s Hgeo HI Havo0)
        as (bs & s' & evs' & Ef & HO' & HCh' & Hcons & Hdnx & Ewr' & Ecfg' & HSpC & Hout).
      rewrite Ef in Hrun.
      destruct Hout as [(evs0 & evf & Ee & H0s & Hl1 & HT' & Hin' & Hla' & Hck' & Hti' & Hbs & HSnF)
                       | (slid' & Ins' & toks' & Ebs & Eav0 & H0' & HI' & HT' & HTIN)].
      * subst evs'.
        pose proof (m1_closing_after wbits s fed hdr evs slid Ins toks s' evs0 evf Hh Hwr Hev H0 HC HT HI Hfed Hcfg
                      HO' HCh' Hcons Hdnx Ewr' Ecfg' H0s Hl1 HT' Hin' Hla' Hck' Hti'
                      (evsnap_dfsnap _ _ (HSnF Hlv0 HZS)) (evsnap_win _ _ (HSnF Hlv0 HZS)) HSpC) as Hcl.
        destruct Hbs as [(-> & _) | (-> & Hav1)]; cbv iota in Hrun.
        -- exact (run_finstarted wbits s' fed c t1 Hw Hcl Hrun).
        -- exact (run_findone wbits s' fed c t1 Hw Hcl
                    (fun _ => evchain_fin_drained evs0 evf _ _ _ _ _ _ HCh' Havo0 Hav1) Hrun).
      * subst bs. cbv iota in Hrun.
        destruct (HTIN Hlv0 HZS) as (HZS' & HSevs).
        exact (run_needmore wbits s' fed c t1 Hw
                 (m1_open_after wbits s fed hdr evs slid Ins toks s' evs' slid' Ins' toks'
                    Hh Hst Hwr Hev H0 HC HT HI Hfed Hcfg HI' HO' H0' HCh' Hdnx Hcons HT' (evsnap_dfsnap _ _ HSevs)
                    (evsnap_win _ _ HSevs) HSpC
                    (side_slow _ toks' s' Ecf HZS')
                    (deflate_slow_status _ _ _ _ Ef))
                 Hrun).
Qed.
