(* SPDX-License-Identifier: MIT *)
(** * RtL2ZEmit — the (2, 15) zlib-format emitter face, CLOSED.

    One of the per-level files for the deflate_fast levels 1-3 (level 2 here),
    made from a single template; keep the levels alike.

    compress_fuzzer's [compress2(level = 2)] call shape: one
    [deflate(Z_FINISH)] at [avail_out = compressBound = deflateBound(15)],
    zlib wrapper (windowBits 15, memLevel 8, strategy 0).

    Assembled from three proved templates:
      * the zlib HEADER phase and TRAILER of ZREmitShell.emitter_shell
        (level 6; here the level-2 header word 30814 = [120; 94]);
      * the deflate_fast WALK and the parametric FITS LEDGER of
        ZHOEmit.zr_l1_raw_room1_of (raw level 1; here at
        B = zr_deflate_bound 15, hdr = 2, troom = 4, which is
        ZReproG6I.zr_room_bound verbatim);
      * the FRAME assembly of ZREmitFace.emitter_face_modulo (level 6).

    Main results:
      [zr_l2z_shell]            the one call, unrolled: Some, bound, body
                                  bytes, adler trailer, body decode (lax and
                                  strict, modulo the two named statements);
      [ZRepro_Emitter_l2z_holds] : ZR_EmitterPublishes 2 15 ZR_FramedZlib
                                  (includes the compressBound fit);
      [zr_l2z_body_strict_holds] : the strict body supply, in
                                  ZREmitDecode.zlib_body_strict_holds's
                                  shape at level 2.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwArmPre
  SwDrain SwInit SwStep SwLoop SwTail SwSlow G5Chain ZRTreeState ZREvSnap
  ZRThread ZREmitBody ZREmitBytes ZReproG6O ZReproG6A ZReproG6I ZReproG6J
  ZReproG6K ZReproG6L ZReproG6N ZReproG6P ZReproG6Q ZReproG6RawLen
  ZRRawShell DfArm DfIns DfArm1 DfArm2 DfStep DfLoop DfFast Gap7Strict
  ZREmitShell ZREmitFace ZHOEmit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Gap7Bridge EnoughFitsB14.
Import SymbolIdDeclIface.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

(* ==========================================================================
   1.  The (2, 15) configuration, by value.
   ========================================================================== *)

Lemma zr_l2z_facts : exists g,
  defl_init2 2 8 15 8 0 = Some g
  /\ dg_level g = 2
  /\ dg_strategy g = 0
  /\ dg_wrap g = 1
  /\ dg_w_bits g = 15
  /\ dg_sym_end g = 49149
  /\ dg_max_dist g = 32506
  /\ GeomOk2 g 15 15.
Proof.
  destruct (defl_init2 2 8 15 8 0) as [g|] eqn:Eg.
  - exists g.
    assert (Eg' := Eg). vm_compute in Eg'.
    injection Eg' as Eg''. subst g.
    split; [exact Eg|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    (* SwTally.swtally_geom2_zr's tactic, at this geometry *)
    vm_compute.
    repeat split; vm_compute;
      first [reflexivity | intros H; discriminate H].
  - vm_compute in Eg. discriminate Eg.
Qed.

(** The zlib header at level 2 / windowBits 15 / strategy 0 /
    [strstart = 0]: header word 30814 = [120; 94]. *)
Lemma zlib_header_pinned_l2z : forall s,
  dg_level (d_cfg s) = 2 ->
  dg_w_bits (d_cfg s) = 15 ->
  dg_strategy (d_cfg s) = 0 ->
  ls_strstart (d_ls s) = 0 ->
  zlib_header s
  = setD_status BUSY_STATE
      (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s))
         (setD_ts (putShortMSB 30814 (d_ts s)) s)).
Proof.
  intros s Hlvl Hwb Hstrat Hss.
  unfold zlib_header. cbv zeta.
  rewrite Hlvl, Hwb, Hstrat, Hss.
  reflexivity.
Qed.

(** The emitted header passes the inflater's four header clauses. *)
Lemma zr_l2z_header_ok : ZlibHeaderOk 120 94.
Proof.
  unfold ZlibHeaderOk.
  split; [reflexivity|].
  split; [change (Z.shiftr (u8 120) 4) with 7; lia|].
  split; reflexivity.
Qed.

(* ==========================================================================
   2.  The shell: one [zr_deflate 2 15] call, unrolled end to end.
   ========================================================================== *)

Theorem zr_l2z_shell : forall x,
  ZR_Input x ->
  exists body ad,
    zr_deflate 2 15 x = Some ([120; 94] ++ body ++ be32 ad)
    /\ zlen body + 6 <= zr_deflate_bound 15 (zlen x)
    /\ Forall (fun b => 0 <= b < 256) body
    /\ TrailerMatchesPayload ad x
    /\ BodyDecodesTo body x
    /\ (build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
        exists rem, dec_stream_from_strict (bytes_bits body) []
                    = Some (x, rem)
                 /\ (length rem < 8)%nat).
Proof.
  intros x (Hx & Hcap).
  destruct zr_l2z_facts
    as (g & Eg & Hlvl & Hstrat & Hwrapg & Hwb & Hse & Hmd & Hgeom).
  pose proof (SwDrain.zlen_nonneg x) as Hxn.
  pose proof (zr_bound_lo (zlen x) Hxn) as HB.
  set (s1 := setD_strm
               (setZ_availout (zr_deflate_bound 15 (zlen x))
                  (setZ_in x (d_strm (deflate_reset g 1))))
               (deflate_reset g 1)).
  assert (Hst1 : d_status s1 = INIT_STATE) by reflexivity.
  assert (Hwr1 : d_wrap s1 = 1) by reflexivity.
  assert (Hcfg1 : d_cfg s1 = g) by reflexivity.
  assert (Havo1 : zs_availout (d_strm s1) = zr_deflate_bound 15 (zlen x))
    by reflexivity.
  assert (Hbw1 : bw_out (ts_bw (d_ts s1)) = []) by (vm_compute; reflexivity).
  assert (Hbv1 : bw_valid (ts_bw (d_ts s1)) = 0) by (vm_compute; reflexivity).
  assert (Hss1 : ls_strstart (d_ls s1) = 0) by (vm_compute; reflexivity).
  (* A1: entry *)
  set (hs := setD_lastflush Z_FINISH s1).
  assert (E1 : deflate Z_FINISH s1 = deflate_body Z_FINISH hs).
  { apply deflate_entry.
    - rewrite Hst1. unfold INIT_STATE, FINISH_STATE. lia.
    - rewrite Havo1. lia.
    - exact Hbw1. }
  (* A2: the header *)
  assert (E2 : deflate_body Z_FINISH hs
               = deflate_run Z_FINISH (flush_pending (zlib_header hs))).
  { apply deflate_body_header.
    - exact Hst1.
    - exact Hwr1.
    - exact Hbw1.
    - exact Hbv1.
    - exact Hss1.
    - change (zs_availout (d_strm hs)) with (zs_availout (d_strm s1)).
      rewrite Havo1. lia. }
  assert (Hpin : zlib_header hs
    = setD_status BUSY_STATE
        (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm hs))
           (setD_ts (putShortMSB 30814 (d_ts hs)) hs))).
  { apply zlib_header_pinned_l2z.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hlvl.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hwb.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hstrat.
    - exact Hss1. }
  set (zh := setD_status BUSY_STATE
               (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm hs))
                  (setD_ts (putShortMSB 30814 (d_ts hs)) hs))).
  assert (Hbwzh : bw_out (ts_bw (d_ts zh)) = [120; 94])
    by (vm_compute; reflexivity).
  assert (Hbvzh : bw_valid (ts_bw (d_ts zh)) = 0)
    by (vm_compute; reflexivity).
  assert (Havozh : 2 <= zs_availout (d_strm zh)).
  { unfold zh. dsimp.
    change (zs_availout (d_strm hs)) with (zs_availout (d_strm s1)).
    rewrite Havo1. lia. }
  destruct (flush_pending_two zh 120 94 Hbwzh Hbvzh Havozh)
    as (Fout & Favo & Fbw & Fbv & Fbuf & Fstat & Fwrap & Fcfg & Fls & Fin
        & Fdn & Fti & Fad & Fsb & Fsn & FtL & FtD).
  set (sd := flush_pending zh) in *.
  assert (Houtsd : zs_out (d_strm sd) = [120; 94])
    by (rewrite Fout; vm_compute; reflexivity).
  assert (Havosd : zs_availout (d_strm sd) = zr_deflate_bound 15 (zlen x) - 2)
    by (rewrite Favo; vm_compute; reflexivity).
  assert (Hinsd : zs_in (d_strm sd) = x)
    by (rewrite Fin; vm_compute; reflexivity).
  assert (Hdnsd : zs_done (d_strm sd) = [])
    by (rewrite Fdn; vm_compute; reflexivity).
  assert (Hcfgsd : d_cfg sd = g)
    by (rewrite Fcfg; vm_compute; reflexivity).
  assert (Hwrapsd : d_wrap sd = 1)
    by (rewrite Fwrap; vm_compute; reflexivity).
  assert (Hstatsd : d_status sd = BUSY_STATE)
    by (rewrite Fstat; vm_compute; reflexivity).
  assert (Hlssd : d_ls sd = d_ls (deflate_reset g 1))
    by (rewrite Fls; vm_compute; reflexivity).
  assert (Hbs0 : ls_blockstart (d_ls sd) = 0)
    by (rewrite Hlssd; vm_compute; reflexivity).
  assert (Hbufsd : bw_buf (ts_bw (d_ts sd)) = 0)
    by (rewrite Fbuf; vm_compute; reflexivity).
  (* DsInv at the dispatch state *)
  assert (HI : DsInv g 1 0 (fun _ => False) [] sd).
  { apply (dsinv_init g 15 15 1 x sd Hgeom).
    - exact Hcfgsd.
    - exact Hwrapsd.
    - exact Hlssd.
    - rewrite Fsb. vm_compute. reflexivity.
    - rewrite Fsn. vm_compute. reflexivity.
    - rewrite FtL. vm_compute. reflexivity.
    - rewrite FtD. vm_compute. reflexivity.
    - exact Hinsd.
    - exact Hdnsd.
    - rewrite Fti. vm_compute. reflexivity.
    - split.
      + intros _. rewrite Fad, Hdnsd. vm_compute. reflexivity.
      + intros K. discriminate K.
    - exact Hx. }
  (* DfSide + DfSnap + BsFloor at the dispatch state *)
  assert (HSide : DfSide (d_ls sd)).
  { refine (conj _ (conj _ _)).
    - rewrite Hlssd. vm_compute. reflexivity.
    - rewrite Hlssd. vm_compute. reflexivity.
    - right. rewrite Hlssd. vm_compute. reflexivity. }
  assert (HTIhs : ZRTreeInv (d_ts hs)) by (exact treeinv_init).
  assert (HTIzh : ZRTreeInv (d_ts zh)).
  { unfold zh. dsimp. unfold putShortMSB.
    apply treeinv_setbw. exact HTIhs. }
  assert (HTIsd : ZRTreeInv (d_ts sd))
    by (apply treeinv_flush_pending; exact HTIzh).
  assert (Hstatsd2 : ts_optlen (d_ts sd) = 0 /\ ts_statlen (d_ts sd) = 0).
  { apply statzero_flush_pending; unfold zh; dsimp;
    unfold putShortMSB, put_byte; apply statzero_setbw; exact statzero_init. }
  assert (HSnapsd : DfSnap (d_ts sd))
    by (exact (conj HTIsd Hstatsd2)).
  assert (Havosd0 : 0 <= zs_availout (d_strm sd)) by (rewrite Havosd; lia).
  assert (HBsF : BsFloor g sd).
  { unfold BsFloor. rewrite Hbs0. intro K. lia. }
  (* the walk: the extended deflate_fast walk (ZHOEmit's DfFastEvX_STMT) *)
  destruct (deflate_fast_finish g 15 15 1 0 (fun _ => False) [] sd
              Hgeom HI HBsF HSide Havosd0)
    as (bs & s' & evs & Efast & HFor & HCh & Hcons & Hdnx & Hout & FwS
        & FcS & Htile2 & HSnapw & HEvX & HBsF').
  assert (Edisp : dispatch Z_FINISH sd = (bs, s')).
  { rewrite (dispatch_fast sd).
    - exact Efast.
    - rewrite Hcfgsd, Hlvl. lia.
    - rewrite Hcfgsd. exact Hstrat. }
  pose proof (deflate_run_arm sd bs s' Hstatsd Edisp) as Earm.
  (* the snap and seam threads, instantiated at level 2 *)
  destruct (HSnapw ltac:(rewrite Hlvl; lia) HSnapsd) as (HSn' & HSevs).
  pose proof (HEvX ltac:(rewrite Hlvl; lia)) as HXevs.
  assert (HSnX : Forall (fun ev => fe_last ev = 0 ->
                    ts_symnext (d_ts (fe_s ev)) = dg_sym_end g) evs)
    by (eapply Forall_impl; [|exact HXevs]; intros ev HP; exact (proj1 HP)).
  assert (HSldX : Forall (fun ev => ls_blockstart (d_ls (fe_s ev)) < 0 ->
                    dg_max_dist g < fe_end ev - fe_start ev) evs)
    by (eapply Forall_impl; [|exact HXevs]; intros ev HP; exact (proj2 HP)).
  (* per-event budgets *)
  assert (Hbwv0 : bwv (ts_bw (d_ts sd)))
    by (unfold bwv; rewrite Fbv; unfold Buf_size; lia).
  pose proof (zho_evchain_budget_fast g 1 (zs_done (d_strm s')) evs
                _ _ _ _ _ _ HCh HFor HSevs HSldX
                ltac:(rewrite Hlvl; lia) Hstrat ltac:(rewrite Hse; lia)
                Hmd Hbwv0 Havosd0) as HBud.
  (* the tile from 0 *)
  destruct Htile2 as (te & Htile0 & Hte).
  assert (Htile : EvTile evs 0 te).
  { replace 0 with (0 + ls_blockstart (d_ls sd)) by (rewrite Hbs0; lia).
    exact Htile0. }
  assert (Hsp0 : Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs).
  { eapply Forall_impl; [|exact HFor].
    intros ev HE.
    destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _). lia. }
  assert (Hte0 : 0 <= te)
    by (pose proof (evtile_nonneg evs 0 te Htile Hsp0); lia).
  assert (Hdone_le : zlen (zs_done (d_strm s')) <= zlen x).
  { rewrite Hdnsd, Hinsd in Hcons. cbn [app] in Hcons.
    rewrite <- Hcons, g6_zlen_app.
    pose proof (SwDrain.zlen_nonneg (zs_in (d_strm s'))).
    lia. }
  assert (HT : 0 <= te <= zlen x) by lia.
  assert (Esym : dg_sym_end g = 49149) by exact Hse.
  (* the block count *)
  assert (Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x)).
  { unfold zr_hnblocks.
    destruct Hout as [HL | HR].
    - destruct HL as (evs0 & evf & Ee & H0s & Hl1 & _ & _ & _ & _ & _ & _).
      subst evs.
      destruct (evtile_split evs0 [evf] 0 te Htile) as (m & Ht0 & Ht1).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs0).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFor, HSnX, H0s.
        assert (Hin' : In ev (evs0 ++ [evf]))
          by (apply in_or_app; left; exact Hin).
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFor ev Hin')
                 Esym (HSnX ev Hin') (H0s ev Hin)). }
      pose proof (evtile_full_count evs0 0 m Ht0 HFull) as Hcnt.
      cbn [EvTile] in Ht1. destruct Ht1 as [Hm Hte'].
      assert (Hmf : 0 <= fe_end evf - fe_start evf).
      { rewrite Forall_forall in Hsp0.
        apply Hsp0. apply in_or_app. right. left. reflexivity. }
      rewrite length_app. cbn [length].
      rewrite Nat2Z.inj_add.
      assert (Hq : Z.of_nat (length evs0) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      cbn [Z.of_nat]. lia.
    - destruct HR as (_ & _ & H0all).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFor, HSnX, H0all.
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFor ev Hin)
                 Esym (HSnX ev Hin) (H0all ev Hin)). }
      pose proof (evtile_full_count evs 0 te Htile HFull) as Hcnt.
      assert (Hq : Z.of_nat (length evs) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      lia. }
  (* the fits ledger at (B = zr_deflate_bound 15, hdr = 2, troom = 4) *)
  assert (H4avo : 4 <= zs_availout (d_strm s')).
  { refine (zr_bound_fits_p x evs (ts_bw (d_ts sd)) (ts_bw (d_ts s'))
             (zs_out (d_strm sd)) (zs_out (d_strm s'))
             (zs_availout (d_strm sd)) (zs_availout (d_strm s'))
             (zr_deflate_bound 15 (zlen x)) 2 4
             (conj Hxn Hcap)
             HCh te HT Htile HBud Hblocks
             _ _ _ _).
    - rewrite Houtsd. reflexivity.
    - rewrite (zbits_eqn _ ltac:(rewrite Fbv; lia)).
      rewrite Fbw, Fbv. reflexivity.
    - rewrite Havosd. reflexivity.
    - pose proof (zr_room_bound (zlen x) (conj Hxn Hcap)) as Hr. lia. }
  (* the outcome: the exhausted arms are refuted, FinishDone remains *)
  destruct Hout as [HL | HR].
  2:{ destruct HR as (_ & Eav0 & _). exfalso. lia. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & Htilez & Ein' & Edone'
                  & HK & Hti' & Hbs2).
  destruct Hbs2 as [(Ebs & Eav0)|(Ebs & Hav1)].
  { exfalso. lia. }
  (* the trailer (ZREmitShell's A4, verbatim) *)
  assert (Edx : zs_done (d_strm s') = x)
    by (rewrite Edone', Hdnsd, Hinsd; reflexivity).
  rewrite Ee in HCh, HFor.
  destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HCh) as (Ebw' & Eout2 & Eavo2).
  rewrite Hl1 in Ebw', Eout2, Eavo2.
  assert (Hsnap0 : 0 <= zs_availout (d_strm (fe_s evf))).
  { pose proof (evchain_snapshots_avo _ _ _ _ _ _ _ Havosd0 HCh) as HFa.
    apply Forall_app in HFa. destruct HFa as [_ HFa].
    apply Forall_inv in HFa. exact HFa. }
  assert (Hbw' : bw_out (ts_bw (d_ts s')) = []).
  { rewrite Ebw'.
    destruct (flush_block_only_shape 1 (fe_s evf) Hsnap0)
      as (mv & _ & _ & _ & Hd).
    apply Hd.
    rewrite <- Eavo2. lia. }
  assert (Hlvlf : 0 < dg_level (d_cfg (fe_s evf))).
  { pose proof HFor as HFor'.
    apply Forall_app in HFor'. destruct HFor' as [_ HF1].
    apply Forall_inv in HF1.
    destruct HF1 as (Hcf & _).
    rewrite Hcf, Hlvl. lia. }
  assert (Hbv' : bw_valid (ts_bw (d_ts s')) = 0).
  { rewrite Ebw'. apply flush_block_only_last_valid. exact Hlvlf. }
  set (st := setD_status FINISH_STATE s').
  assert (Hwst : d_wrap st = 1).
  { change (d_wrap st) with (d_wrap s'). rewrite FwS. exact Hwrapsd. }
  assert (Hbwst : bw_out (ts_bw (d_ts st)) = [])
    by (change (d_ts st) with (d_ts s'); exact Hbw').
  assert (Hbvst : bw_valid (ts_bw (d_ts st)) = 0)
    by (change (d_ts st) with (d_ts s'); exact Hbv').
  assert (Havost : 4 <= zs_availout (d_strm st))
    by (change (d_strm st) with (d_strm s'); exact H4avo).
  pose proof (deflate_trailer_zlib st Hwst Hbwst Hbvst Havost) as HTr.
  cbv zeta in HTr.
  destruct HTr as (Etr & Hto & Hwm1 & Hinp & Hdnp & Hadp & Htip).
  rewrite Ebs in Earm. cbv iota in Earm.
  assert (Ewleb : Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 = false).
  { change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
    rewrite FwS, Hwrapsd. reflexivity. }
  rewrite Ewleb in Earm. cbv iota in Earm.
  fold st in Earm.
  (* the body via the output ledger *)
  destruct (evchain_out_extends _ _ _ _ _ _ _ Havosd0 HCh)
    as (body & Ebody & Elenb & _).
  assert (Eout' : zs_out (d_strm s') = [120; 94] ++ body)
    by (rewrite Ebody, Houtsd; reflexivity).
  set (ad := zs_adler (d_strm s')).
  exists body, ad.
  split.
  { (* the Some equation *)
    unfold zr_deflate, ZR_STRATEGY, defl_new.
    rewrite Eg. cbv iota.
    rewrite Hwrapg. cbv zeta.
    fold s1.
    rewrite E1, E2, Hpin.
    fold zh. fold sd.
    rewrite Earm, Etr.
    cbv iota.
    change (Z.eqb Z_STREAM_END Z_STREAM_END) with true.
    cbv iota.
    f_equal.
    rewrite Hto.
    change (zs_out (d_strm st)) with (zs_out (d_strm s')).
    rewrite Eout'.
    rewrite <- app_assoc.
    change (zs_adler (d_strm st)) with ad.
    rewrite (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* the size bound: body + header + trailer within deflateBound *)
    rewrite Elenb, Havosd. lia. }
  split.
  { (* every body byte is in range, from the chain *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HCh
                  ltac:(unfold BwBytes; rewrite Fbw; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (_ & Hbody).
    exact Hbody. }
  split.
  { (* TrailerMatchesPayload *)
    unfold TrailerMatchesPayload, adler_init, ad.
    destruct HK as (HK1 & _).
    rewrite (HK1 eq_refl), Edx.
    reflexivity. }
  (* the body decode: per-event [ZR_SpanGuard] / [ZR_DynEntry] from the snaps *)
  assert (HSpan : Forall ZR_SpanGuard (evs0 ++ [evf])).
  { rewrite Ee in HSevs.
    apply Forall_forall. intros ev Hin.
    assert (HOev : EvOk g 1 (zs_done (d_strm s')) ev)
      by (exact (proj1 (Forall_forall _ _) HFor ev Hin)).
    assert (HSev : DfSnap (d_ts (fe_s ev)))
      by (exact (proj1 (Forall_forall _ _) HSevs ev Hin)).
    destruct HSev as (HT' & Ho & Hst).
    destruct HT' as (Hblc & Hblf & HdlL & HdlD & HdlBL).
    apply (span_guard_holds g 1 (zs_done (d_strm s')) ev HOev
             ltac:(rewrite Hlvl; lia)
             ltac:(rewrite Hse; lia)
             Ho Hst Hblc
             ltac:(intros v Hv; apply Hblf; unfold BL_CODES; exact Hv)
             HdlL HdlD). }
  assert (HDyn : Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) (evs0 ++ [evf])).
  { rewrite Ee in HSevs.
    apply Forall_forall. intros ev Hin.
    assert (HSev : DfSnap (d_ts (fe_s ev)))
      by (exact (proj1 (Forall_forall _ _) HSevs ev Hin)).
    destruct HSev as (HT' & _ & _).
    apply treeinv_dynentry.
    - exact HT'.
    - destruct HT' as (_ & Hblf & _).
      intros i Hi. apply Hblf. unfold BL_CODES. exact Hi.
    - apply maxcd_all. }
  pose proof (body_decodes g 1 x sd s' evs0 evf body [120; 94]
           ltac:(rewrite Hlvl; lia) Hx HFor HCh
           Houtsd Fbw Fbv Hbufsd Havosd0
           H0s Hl1
           ltac:(rewrite <- Ee;
                 replace 0 with (0 + ls_blockstart (d_ls sd))
                   at 1 by (rewrite Hbs0; lia);
                 exact Htilez)
           Edx Eout'
           ltac:(lia)
           HSpan HDyn) as BD.
  split; [exact (proj1 BD)|].
  exact (proj2 (proj2 BD)).
Qed.

(* ==========================================================================
   3.  The face, and the strict body supply the pump consumes.
   ========================================================================== *)

Theorem ZRepro_Emitter_l2z_holds : ZR_EmitterPublishes 2 15 ZR_FramedZlib.
Proof.
  intros x HIx.
  destruct (zr_l2z_shell x HIx)
    as (body & ad & Ezr & Hlen & Hbody & Htm & HBD & _).
  exists ([120; 94] ++ body ++ be32 ad).
  split; [exact Ezr|].
  split.
  { rewrite !zlen_app.
    change (zlen [120; 94]) with 2.
    replace (zlen (be32 ad)) with 4 by reflexivity.
    lia. }
  split.
  { apply Forall_app. split.
    - apply Forall_forall. intros v Hv. cbn [In] in Hv.
      destruct Hv as [<-|[<-|[]]]; lia.
    - apply Forall_app. split; [exact Hbody|].
      unfold be32. apply Forall_forall. intros v Hv. cbn [In] in Hv.
      destruct Hv as [<-|[<-|[<-|[<-|[]]]]]; apply ZREmitBytes.u8_range. }
  exists 120, 94, body, ad.
  split; [reflexivity|].
  split; [exact zr_l2z_header_ok|].
  split; [exact HBD | exact Htm].
Qed.

Theorem zr_l2z_body_strict_holds : forall x,
  ZR_Input x ->
  exists enc b0 b1 body ad,
    zr_deflate 2 15 x = Some enc
    /\ ZlibFramed enc b0 b1 body ad
    /\ Forall (fun b => 0 <= b < 256) body
    /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                    = Some (x, rem)
                 /\ (length rem < 8)%nat).
Proof.
  intros x HIx.
  destruct (zr_l2z_shell x HIx)
    as (body & ad & Ezr & _ & Hbody & _ & _ & HST).
  exists ([120; 94] ++ body ++ be32 ad), 120, 94, body, ad.
  split; [exact Ezr|].
  split; [reflexivity|].
  split; [exact Hbody|].
  exact (HST Gap7Bridge.build_accepts_of_kraft_holds
             EnoughFitsB14.enough_fits_capped_final).
Qed.
