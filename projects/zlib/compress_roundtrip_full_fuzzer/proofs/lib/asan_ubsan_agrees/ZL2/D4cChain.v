(** * ZL2.D4cChain —        D4c, the class-free core: an item chain ending in a marker, drained, is a flush point.

    OWNER: g-residue (          ;           s3, the level-0 / Huffman-only / RLE call layers). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [chain_marker_point] is D4cMark.m2_marker_point stated over the item-chain conjuncts every M2 session class
    carries (SF0's m2_open_w, level 0's m2_open0, the huff / rle kit's m2_open_x): the header, the events, the
    chain, the tiling, the data. [chain_j1e1] / [chain_j1_aligned] turn it into J1's flush point (erratum 1; the
    frozen clause after the empty stored block). Each class then supplies only its call path to a break. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Bits M2Dec M2Inv M2Close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE1.
(* J1FrameE2 (pc-inflate 2337265a): J1's erratum 2, the producer side in point_j1e2 below *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1FrameE2.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem chain_marker_point : forall (ts0 : TSt) wbits g done hdr its0 m bwT outT p,
  m1_hdr_ok wbits hdr ->
  m1_evs_ok wbits g done (item_evs (its0 ++ [m])) ->
  Forall (fun ev => fe_last ev = 0) (item_evs (its0 ++ [m])) ->
  EvChainI (its0 ++ [m]) (mkBW hdr 0 0) [] bwT outT ->
  ItTile done (its0 ++ [m]) 0 p ->
  (m = SAlign \/ m = SStored0) ->
  bw_out bwT = [] -> bw_valid bwT <= 7 ->
  p = zlen done -> Forall (fun b => 0 <= b < 256) done ->
  exists body B T n,
    outT = hdr ++ body
    /\ bytes_bits body = B ++ T
    /\ dec_n n (B ++ T) [] = Some (T, done)
    /\ (T = [] \/ exists E, dec_blk (T ++ E) done = Some (false, done, []))
    /\ (m = SStored0 -> T = [])
    (* J1FrameE2 (pc-inflate       ,           s4): APPENDED, T is a prefix of _tr_align's 10-bit marker *)
    /\ (exists j, (j <= 10)%nat /\ T = firstn j (zwrite 3 2 ++ zwrite 7 0)).
Proof.
  intros ts0 wbits g done hdr its0 m bwT outT p Hh Hev H0 HC HT Hm Hout Hv Hp Hbd.
  rewrite (item_evs_snoc_mark _ _ Hm) in Hev, H0.
  assert (HO : Forall (m1_ev_dec (m1_wrap wbits) done) (item_evs its0)).
  { (* D1b (mmap-port): m1_evs_ok's window bound, then each event's window clause *)
    unfold m1_evs_ok in Hev. eapply Forall_impl; [|exact (proj2 Hev)].
    intros ev (HE & _ & Hl & HS & HD & _). exact (conj HE (conj Hl (conj HS HD))). }
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (EvChainI_snoc_mark _ _ _ _ _ _ Hm HC) as (b0 & o0 & HC0 & Hend).
  pose proof (ittile_snoc_mark _ _ _ _ _ Hm HT) as HT0.
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  destruct (items_fold_n ts0 (m1_wrap wbits) done its0 (mkBW hdr 0 0) [] b0 o0 0 p HO H0 Hbd HC0 HT0 Hwf0)
    as (dI & Ed & Hwfb & Hdec).
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  rewrite Ed0 in Ed, Hdec.
  assert (Efin : firstn (Z.to_nat p) done = done).
  { rewrite Hp. unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
  assert (E0 : firstn (Z.to_nat 0) done = []) by reflexivity.
  rewrite Efin, E0 in Hdec.
  assert (HbT : Forall (fun v => 0 <= v < 256) (outT ++ bw_out bwT)).
  { apply (items_bytes ts0 _ _ _ _ _ HC). cbn [app bw_out]. exact Hhb. }
  rewrite Hout, app_nil_r in HbT.
  assert (EsT : bw_stream bwT = zwrite (bw_valid bwT) (bw_buf bwT)).
  { unfold bw_stream. rewrite Hout. reflexivity. }
  destruct Hm as [Em | Em]; subst m.
  - destruct (bw_align_stream ts0 b0 Hwfb) as (Es & Hwfa).
    set (A := zwrite 3 2 ++ zwrite 7 0) in *.
    assert (LA : length A = 10%nat) by reflexivity.
    destruct Hend as (Sx & Wx & _).
    pose proof (Wx Hwfa) as WT. destruct WT as (Wv & _).
    set (v := Z.to_nat (bw_valid bwT)).
    assert (Lz : length (zwrite (bw_valid bwT) (bw_buf bwT)) = v).
    { pose proof (zwrite_length (bw_valid bwT) (bw_buf bwT) ltac:(lia)) as L. unfold v. lia. }
    assert (EQ : bytes_bits outT ++ zwrite (bw_valid bwT) (bw_buf bwT)
                 = (bytes_bits hdr ++ dI ++ firstn (10 - v) A) ++ skipn (10 - v) A).
    { rewrite <- EsT, Sx, Es, app_assoc, Ed, <- !app_assoc, firstn_skipn. reflexivity. }
    destruct (app_split_len _ _ _ _ EQ ltac:(rewrite Lz, length_skipn, LA; unfold v; lia)) as (EO & EZ).
    destruct (bytes_bits_prefix hdr outT (dI ++ firstn (10 - v) A) Hhb HbT EO) as (body & Eb).
    assert (Ebb : bytes_bits body = dI ++ firstn (10 - v) A).
    { rewrite Eb, bytes_bits_app in EO. exact (app_inv_head _ _ _ EO). }
    exists body, dI, (firstn (10 - v) A), (length its0).
    split; [exact Eb|]. split; [exact Ebb|].
    split.
    { apply Hdec.
      replace (length (bytes_bits hdr) + (length dI + length (firstn (10 - v) A)))%nat
        with (length (bytes_bits outT)) by (rewrite Eb, bytes_bits_app, Ebb, !length_app; lia).
      apply bytes_bits_mod8. }
    split.
    { right. exists (skipn (10 - v) A). rewrite firstn_skipn.
      pose proof (dec_blk_align done []) as D. rewrite app_nil_r in D. exact D. }
    split; [intros D; discriminate D|].
    exists (10 - v)%nat. split; [lia| reflexivity].
  - destruct (bw_stored0_stream ts0 b0 Hwfb) as (k & Hk & Es & Hwfs & Hvs).
    set (A := zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) in *.
    destruct Hend as (Sx & Wx & _).
    pose proof (Wx Hwfs) as WT. destruct WT as (Wv & _).
    assert (Hal : (length (bytes_bits hdr ++ dI ++ A) mod 8 = 0)%nat).
    { assert (E1 : bytes_bits hdr ++ dI ++ A = bytes_bits o0 ++ bw_stream (bw_stored0 b0))
        by (rewrite Es, (app_assoc (bytes_bits o0)), Ed, <- !app_assoc; reflexivity).
      rewrite E1. unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
    assert (EQ : bytes_bits outT ++ zwrite (bw_valid bwT) (bw_buf bwT) = bytes_bits hdr ++ dI ++ A).
    { rewrite <- EsT, Sx, Es, app_assoc, Ed, <- !app_assoc. reflexivity. }
    assert (V0 : bw_valid bwT = 0).
    { pose proof (f_equal (@length bool) EQ) as L. rewrite length_app in L.
      pose proof (zwrite_length (bw_valid bwT) (bw_buf bwT) ltac:(lia)) as Lz.
      pose proof (bytes_bits_mod8 outT) as M8.
      rewrite <- L in Hal.
      assert (Hz : (length (zwrite (bw_valid bwT) (bw_buf bwT)) mod 8 = 0)%nat).
      { apply (mod8_split (length (bytes_bits outT))); [exact Hal | exact M8]. }
      apply Nat.Div0.mod_divides in Hz. destruct Hz as (c & Hc). lia. }
    rewrite V0, zwrite_0, app_nil_r in EQ.
    destruct (bytes_bits_prefix hdr outT (dI ++ A) Hhb HbT EQ) as (body & Eb).
    assert (Ebb : bytes_bits body = dI ++ A).
    { rewrite Eb, bytes_bits_app in EQ. exact (app_inv_head _ _ _ EQ). }
    exists body, (dI ++ A), [], (length its0 + 1)%nat.
    split; [exact Eb|]. split; [rewrite app_nil_r; exact Ebb|].
    split.
    { rewrite app_nil_r.
      assert (Hp' : ((length (bytes_bits hdr) + (length dI + length A)) mod 8 = 0)%nat)
        by (rewrite !length_app in Hal; exact Hal).
      rewrite (dec_n_add _ 1 _ _ _ _ (Hdec A Hp')).
      cbn [dec_n]. unfold A.
      pose proof (dec_blk_stored0 done k [] Hk eq_refl) as D. rewrite app_nil_r in D.
      rewrite D. reflexivity. }
    split; [left; reflexivity|]. split; [intros _; reflexivity|].
    exists 0%nat. split; [lia| reflexivity].
Qed.

(** J1's flush point (erratum 1) from the chain conclusion *)
Lemma point_j1e1 : forall wbits hdr outT done body B T n,
  m1_hdr_ok wbits hdr -> outT = hdr ++ body -> bytes_bits body = B ++ T ->
  dec_n n (B ++ T) [] = Some (T, done) ->
  (T = [] \/ exists E, dec_blk (T ++ E) done = Some (false, done, [])) ->
  J1FrameE1.J1FlushPoint1 (j1f_of_wbits wbits) outT (length outT) done.
Proof.
  intros wbits hdr outT done body B T n Hh Eo Eb Hdn HT.
  unfold J1FrameE1.J1FlushPoint1. rewrite (m1_hdr_hlen _ _ Hh), Eo.
  split; [rewrite length_app; lia|].
  exists B, T.
  rewrite skipn_app, Nat.sub_diag, skipn_all, app_nil_l, length_app.
  replace (length hdr + length body - length hdr)%nat with (length body) by lia.
  rewrite firstn_all.
  split; [exact Eb|].
  split; [exact (dec_n_until _ _ _ _ Hdn)|].
  destruct HT as [-> | (E & HE)]; [left; reflexivity | right; exists E, []; exact HE].
Qed.

(** (J1FrameE2's point_j1e2, dec_n_nb and align_bits_mark live in D4cJ1, which this file imports.) *)

(** ... and the frozen clause when nothing follows the blocks *)
Lemma point_j1_aligned : forall wbits hdr outT done body B n,
  m1_hdr_ok wbits hdr -> outT = hdr ++ body -> bytes_bits body = B ->
  dec_n n B [] = Some ([], done) ->
  J1Frame.J1FlushPoint (j1f_of_wbits wbits) outT (length outT) done.
Proof.
  intros wbits hdr outT done body B n Hh Eo Eb Hdn.
  unfold J1Frame.J1FlushPoint. rewrite (m1_hdr_hlen _ _ Hh), Eo.
  split; [rewrite length_app; lia|].
  exists B, []. rewrite app_nil_r.
  rewrite skipn_app, Nat.sub_diag, skipn_all, app_nil_l, length_app.
  replace (length hdr + length body - length hdr)%nat with (length body) by lia.
  rewrite firstn_all.
  split; [exact Eb|].
  split; [exact (dec_n_nonfinal n B done Hdn)|].
  left. reflexivity.
Qed.

(** The two together, from the chain *)
Theorem chain_j1 : forall (ts0 : TSt) wbits g done hdr its0 m bwT outT p,
  m1_hdr_ok wbits hdr ->
  m1_evs_ok wbits g done (item_evs (its0 ++ [m])) ->
  Forall (fun ev => fe_last ev = 0) (item_evs (its0 ++ [m])) ->
  EvChainI (its0 ++ [m]) (mkBW hdr 0 0) [] bwT outT ->
  ItTile done (its0 ++ [m]) 0 p ->
  (m = SAlign \/ m = SStored0) ->
  bw_out bwT = [] -> bw_valid bwT <= 7 ->
  p = zlen done -> Forall (fun b => 0 <= b < 256) done ->
  (* J1FrameE2 (          s4, mmap-port       ): the name is kept; the flush point is J1FlushPoint2 *)
  J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) outT (length outT) done
  /\ (m = SStored0 -> J1Frame.J1FlushPoint (j1f_of_wbits wbits) outT (length outT) done).
Proof.
  intros ts0 wbits g done hdr its0 m bwT outT p Hh Hev H0 HC HT Hm Hout Hv Hp Hbd.
  destruct (chain_marker_point ts0 wbits g done hdr its0 m bwT outT p Hh Hev H0 HC HT Hm Hout Hv Hp Hbd)
    as (body & B & T & n & Eo & Eb & Hdn & HT' & HT0 & Hj).
  split; [exact (point_j1e2 wbits hdr outT done body B T n Hh Eo Eb Hdn Hj)|].
  intros Ems. pose proof (HT0 Ems) as ->. rewrite app_nil_r in Eb, Hdn.
  exact (point_j1_aligned wbits hdr outT done body B n Hh Eo Eb Hdn).
Qed.
