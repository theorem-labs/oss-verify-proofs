(** * ZL2.D4cFold —        D4c, part 1: M2's item chain decodes IN PLACE, item by item.

    OWNER: g-residue (          ; mmap-port       , D4c). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [dec_n n bits acc]: n non-final blocks decoded from [bits] in place (each block from the bits that follow the
    previous one, so a stored block aligns to the stream it sits in), giving what is left and the data so far.
    [items_fold_n] is J2M2/M2Close.items_fold (             /        ) with that conclusion in place of the strict
    stream decoder's: same premises, same steps through each item (an event by its strict EvBits, weakened by
    Gap7Strict.dec_blk_strict_weaken; _tr_align and the empty stored block by M2Dec's lax lemmas; a data-carrying
    stored block by G3Stored, weakened). [EvChainI_snoc_mark] splits a final marker off the item chain. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Bridge OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.EnoughFitsB14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Bits M2Dec M2Inv M2Close.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. n blocks in place *)

Fixpoint dec_n (n : nat) (bits : list bool) (acc : list Z) : option (list bool * list Z) :=
  match n with
  | O => Some (bits, acc)
  | S m =>
      match dec_blk bits acc with
      | Some (false, acc', rem) => dec_n m rem acc'
      | _ => None
      end
  end.

(** ** 2. The item fold, in place *)

Lemma items_fold_n : forall (ts0 : TSt) wrap done its bw out bwE outE p0 p1,
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainI its bw out bwE outE ->
  ItTile done its p0 p1 ->
  bw_wf bw ->
  exists dI,
    bytes_bits outE ++ bw_stream bwE = (bytes_bits out ++ bw_stream bw) ++ dI
    /\ bw_wf bwE
    /\ (forall sufT,
         ((length (bytes_bits out ++ bw_stream bw) + (length dI + length sufT)) mod 8 = 0)%nat ->
         dec_n (length its) (dI ++ sufT) (firstn (Z.to_nat p0) done)
         = Some (sufT, firstn (Z.to_nat p1) done)).
Proof.
  intros ts0 wrap done its. induction its as [|it r IH]; intros bw out bwE outE p0 p1 HO H0 Hb HC HT Hwf.
  - cbn [EvChainI item_evs ItTile] in HC, HT. subst p1.
    exists []. split; [rewrite app_nil_r; exact (eq_sym (bwo_eq_dst _ _ _ _ HC))|].
    split; [exact (bwo_eq_wf _ _ _ _ HC Hwf)|].
    intros sufT _. reflexivity.
  - destruct it as [ev | | | d].
    + (* an event *)
      cbn [EvChainI] in HC. destruct HC as (Hb0 & HC).
      cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (Forall_inv HO) as (HE & Hl & HS & HD).
      pose proof (Forall_inv H0) as Hl0.
      destruct HT as (Hst & HT).
      destruct (event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hb (bwo_eq_wf _ _ _ _ Hb0 Hwf))
        as (delta & Hdst & Hwf' & HB0 & _).
      pose proof (HB0 Hl0) as HB.
      destruct (IH _ _ _ _ (fe_end ev) p1 (Forall_inv_tail HO) (Forall_inv_tail H0) Hb HC HT Hwf')
        as (dI & Ed & HwfE & Hdec).
      assert (Ee : dst_stream (fe_s ev) = bytes_bits out ++ bw_stream bw)
        by (unfold dst_stream; symmetry; exact (bwo_eq_dst _ _ _ _ Hb0)).
      assert (Ef : bytes_bits (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev))))
                   ++ bw_stream (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
                   = (bytes_bits out ++ bw_stream bw) ++ delta)
        by (change (dst_stream (flush_block_only (fe_last ev) (fe_s ev))
                    = (bytes_bits out ++ bw_stream bw) ++ delta); rewrite Hdst, Ee; reflexivity).
      exists (delta ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar.
      cbn [length dec_n]. rewrite <- app_assoc.
      rewrite (length_app delta dI) in Hpar.
      assert (Hstep : Gap7Strict.dec_blk_strict (delta ++ (dI ++ sufT)) (firstn (Z.to_nat p0) done)
                      = Some (false, firstn (Z.to_nat (fe_end ev)) done, dI ++ sufT)).
      { destruct HB as (_ & [(E0 & _ & Hdecs) | (E0 & Hmod & _ & Hdecs)]).
        - rewrite <- Hst.
          apply (Hdecs Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final).
        - rewrite <- Hst.
          apply (Hdecs Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final).
          change (length (dst_stream (flush_block_only (fe_last ev) (fe_s ev))) mod 8 = 0)%nat in Hmod.
          rewrite Hdst, Ee, length_app in Hmod. rewrite length_app.
          apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length delta)); [|exact Hmod].
          replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
            with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
          exact Hpar. }
      rewrite (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _ Hstep). cbv beta iota.
      apply Hdec.
      rewrite Ef, length_app.
      replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
        with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
      exact Hpar.
    + (* the align marker *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (bw_align_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (Es & Hwfa).
      destruct (IH (bw_align b0) o0 bwE outE p0 p1 HO H0 Hb HC HT Hwfa) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_align b0)
                   = (bytes_bits out ++ bw_stream bw) ++ (zwrite 3 2 ++ zwrite 7 0))
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      exists ((zwrite 3 2 ++ zwrite 7 0) ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar.
      cbn [length dec_n]. rewrite <- !app_assoc.
      rewrite dec_blk_align. cbv beta iota.
      rewrite (length_app (zwrite 3 2 ++ zwrite 7 0) dI) in Hpar.
      apply Hdec.
      rewrite Ef, length_app.
      replace (length (bytes_bits out ++ bw_stream bw) + length (zwrite 3 2 ++ zwrite 7 0)
               + (length dI + length sufT))%nat
        with (length (bytes_bits out ++ bw_stream bw)
              + (length (zwrite 3 2 ++ zwrite 7 0) + length dI + length sufT))%nat by lia.
      exact Hpar.
    + (* the empty stored block *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (bw_stored0_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (k & Hk & Es & Hwfs & Hvs).
      destruct (IH (bw_stored0 b0) o0 bwE outE p0 p1 HO H0 Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      set (m := zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) in *.
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_stored0 b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_stored0 b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar.
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      cbn [length dec_n]. rewrite <- app_assoc. unfold m. rewrite <- !app_assoc.
      rewrite (dec_blk_stored0 _ k (dI ++ sufT) Hk Hr8). cbv beta iota.
      apply Hdec.
      rewrite Ef, length_app. fold m.
      replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
        with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
      exact Hpar.
    + (* the data-carrying stored block *)
      cbn [EvChainI] in HC. destruct HC as (L & Bd & b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0.
      cbn [ItTile] in HT. destruct HT as ((_ & Etile) & HT).
      destruct (bw_storedD_stream ts0 d b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf) L Bd) as (m & Es & Hwfs & Hvs & Hdm).
      destruct (IH (bw_storedD d b0) o0 bwE outE (p0 + zlen d) p1 HO H0 Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_storedD d b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_storedD d b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar.
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      cbn [length dec_n]. rewrite <- app_assoc.
      rewrite (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _ (Hdm (dI ++ sufT) (firstn (Z.to_nat p0) done) Hr8)).
      cbv beta iota.
      rewrite Etile.
      apply Hdec.
      rewrite Ef, length_app.
      replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
        with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
      exact Hpar.
Qed.

(** ** 3. A final marker split off the item chain *)

Lemma EvChainI_snoc_mark : forall its m b o b' o',
  (m = SAlign \/ m = SStored0) ->
  EvChainI (its ++ [m]) b o b' o' ->
  exists b0 o0,
    EvChainI its b o b0 o0
    /\ bwo_eq (if match m with SAlign => true | _ => false end then bw_align b0 else bw_stored0 b0) o0 b' o'.
Proof.
  intros its m b o b' o' Hm. revert b o.
  induction its as [|[e| | |d] r IH]; intros b o H; cbn [app EvChainI] in H |- *.
  - destruct Hm as [-> | ->]; cbn [EvChainI] in H; destruct H as (b0 & o0 & H1 & H2);
      exists b0, o0; (split; [exact H1 | cbn [EvChainI] in H2; exact H2]).
  - destruct H as (H1 & H2). destruct (IH _ _ H2) as (b0 & o0 & A & B).
    exists b0, o0. split; [split; [exact H1 | exact A] | exact B].
  - destruct H as (c0 & q0 & H1 & H2). destruct (IH _ _ H2) as (b0 & o0 & A & B).
    exists b0, o0. split; [exists c0, q0; split; [exact H1 | exact A] | exact B].
  - destruct H as (c0 & q0 & H1 & H2). destruct (IH _ _ H2) as (b0 & o0 & A & B).
    exists b0, o0. split; [exists c0, q0; split; [exact H1 | exact A] | exact B].
  - destruct H as (L & Bd & c0 & q0 & H1 & H2). destruct (IH _ _ H2) as (b0 & o0 & A & B).
    exists b0, o0. split; [refine (conj L (conj Bd _)); exists c0, q0; split; [exact H1 | exact A] | exact B].
Qed.

(** ItTile over a final marker: a marker tiles nothing *)
Lemma ittile_snoc_mark : forall done its m p q,
  (m = SAlign \/ m = SStored0) -> ItTile done (its ++ [m]) p q -> ItTile done its p q.
Proof.
  intros done its m p q Hm. revert p.
  induction its as [|[e| | |d] r IH]; intros p H; cbn [app ItTile] in H |- *.
  - destruct Hm as [-> | ->]; cbn [ItTile] in H; exact H.
  - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ H2)].
  - exact (IH _ H).
  - exact (IH _ H).
  - destruct H as (H1 & H2). split; [exact H1 | exact (IH _ H2)].
Qed.

(** item_evs over a final marker *)
Lemma item_evs_snoc_mark : forall its m, (m = SAlign \/ m = SStored0) -> item_evs (its ++ [m]) = item_evs its.
Proof.
  intros its m Hm. induction its as [|[e| | |d] r IH]; cbn [app item_evs].
  - destruct Hm as [-> | ->]; reflexivity.
  - rewrite IH. reflexivity.
  - exact IH.
  - exact IH.
  - exact IH.
Qed.
