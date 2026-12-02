(** * ZL2.D4cMark —        D4c, part 2: an M2 marker break is a flush point.

    OWNER: g-residue (          ; mmap-port       , D4c; statement note       ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [m2_marker_point]: at M2's open state whose last item is the step's marker (_tr_align or the empty stored block),
    with the writer drained (no pending byte, at most 7 bits in the bit buffer), all input taken and every taken byte
    in a block, the bytes written are the header and a body whose bits are B ++ T, where B's blocks decode IN PLACE
    ([D4cFold.dec_n]) to all the data fed and T is empty (always after the stored block) or the head of _tr_align's
    empty block. [m2_marker_j1_aligned]: at T = [] that is the frozen J1FlushPoint, so every sync / full point
    satisfies J1 as frozen. (At a partial point the frozen J1FlushPoint can fail: g-residue        ) *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Bits M2Dec M2Inv M2Close M2Open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. dec_n facts *)

Lemma dec_n_add : forall n m bits acc r a,
  dec_n n bits acc = Some (r, a) -> dec_n (n + m) bits acc = dec_n m r a.
Proof.
  induction n as [|n IH]; intros m bits acc r a H; cbn [dec_n Nat.add] in H |- *.
  - injection H as -> ->. reflexivity.
  - destruct (dec_blk bits acc) as [[[[|] acc'] rem]|]; try discriminate H.
    exact (IH m rem acc' r a H).
Qed.

Lemma dec_n_fuel : forall n bits acc a fuel,
  dec_n n bits acc = Some ([], a) -> (n < fuel)%nat -> J1Frame.dec_nonfinal_fuel fuel bits acc = Some a.
Proof.
  induction n as [|n IH]; intros bits acc a fuel H Hf; destruct fuel as [|f]; try lia; cbn [dec_n] in H.
  - injection H as -> ->. reflexivity.
  - cbn [J1Frame.dec_nonfinal_fuel].
    destruct (dec_blk bits acc) as [[[[|] acc'] rem]|] eqn:E; try discriminate H.
    destruct bits as [|b0 r0].
    + cbv in E. discriminate E.
    + exact (IH rem acc' a f H ltac:(lia)).
Qed.

Lemma dec_n_len : forall n bits acc r a, dec_n n bits acc = Some (r, a) -> (n + length r <= length bits)%nat.
Proof.
  induction n as [|n IH]; intros bits acc r a H; cbn [dec_n] in H.
  - injection H as -> ->. lia.
  - destruct (dec_blk bits acc) as [[[[|] acc'] rem]|] eqn:E; try discriminate H.
    pose proof (dec_blk_shorter _ _ _ _ _ E). pose proof (IH _ _ _ _ H). lia.
Qed.

Lemma dec_n_nonfinal : forall n bits a, dec_n n bits [] = Some ([], a) -> J1Frame.dec_nonfinal bits [] = Some a.
Proof.
  intros n bits a H. unfold J1Frame.dec_nonfinal.
  pose proof (dec_n_len _ _ _ _ _ H) as L. cbn [length] in L.
  exact (dec_n_fuel n bits [] a (S (length bits)) H ltac:(lia)).
Qed.

(** ** 2. Small list facts *)

Lemma app_split_len : forall (X Z Y W : list bool), X ++ Z = Y ++ W -> length Z = length W -> X = Y /\ Z = W.
Proof.
  intros X Z Y W E L.
  assert (LX : length X = length Y) by (apply (f_equal (@length bool)) in E; rewrite !length_app in E; lia).
  revert Y E LX. induction X as [|x X IH]; intros [|y Y] E LX; cbn [length app] in *; try discriminate LX.
  - split; [reflexivity | exact E].
  - injection E as -> E. injection LX as LX. destruct (IH Y E LX) as [-> ->]. split; reflexivity.
Qed.

Lemma m1_hdr_bytes : forall wbits hdr, m1_hdr_ok wbits hdr -> Forall (fun b => 0 <= b < 256) hdr.
Proof.
  (* d1-r1: zlib at every window (with its CINFO), gzip, and raw (no header) *)
  intros wbits hdr [(_ & b0 & b1 & -> & _ & R0 & R1 & _) | [(_ & xfl & Hx & ->) | (_ & ->)]].
  - repeat constructor; lia.
  - unfold m1_xfl_ok in Hx. unfold OS_CODE.
    destruct Hx as [-> | [-> | ->]]; repeat constructor; lia.
  - constructor.
Qed.

(** ** 3. The core *)

Theorem m2_marker_point : forall wbits t fed hdr its0 m slid Ins toks,
  m2_open_w wbits t fed hdr (its0 ++ [m]) slid Ins toks ->
  (m = SAlign \/ m = SStored0) ->
  bw_out (ts_bw (d_ts t)) = [] ->
  bw_valid (ts_bw (d_ts t)) <= 7 ->
  zs_in (d_strm t) = [] ->
  slid + ls_blockstart (d_ls t) = zlen fed ->
  Forall (fun b => 0 <= b < 256) fed ->
  exists body B T n,
    zs_out (d_strm t) = hdr ++ body
    /\ bytes_bits body = B ++ T
    /\ dec_n n (B ++ T) [] = Some (T, fed)
    /\ (T = [] \/ exists E, dec_blk (T ++ E) fed = Some (false, fed, []))
    /\ (m = SStored0 -> T = [])
    (* J1FrameE2 (pc-inflate       ,           s4): APPENDED, T is a prefix of _tr_align's 10-bit marker *)
    /\ (exists j, (j <= 10)%nat /\ T = firstn j (zwrite 3 2 ++ zwrite 7 0)).
Proof.
  intros wbits t fed hdr its0 m slid Ins toks Ho Hm Hout Hv Hin Htile Hbytes.
  pose proof Ho as (Hh & _ & _ & Hev & H0 & HC & HT & _ & Hfed & _ & _ & _ & _).
  set (ts0 := d_ts t).
  set (done := zs_done (d_strm t)) in *.
  assert (Edone : done = fed) by (rewrite <- Hfed, Hin, app_nil_r; reflexivity).
  rewrite (item_evs_snoc_mark _ _ Hm) in Hev, H0.
  assert (HO : Forall (m1_ev_dec (m1_wrap wbits) done) (item_evs its0)).
  { (* D1b (mmap-port): m1_evs_ok's window bound, then each event's window clause *)
    unfold m1_evs_ok in Hev. eapply Forall_impl; [|exact (proj2 Hev)].
    intros ev (HE & _ & Hl & HS & HD & _). exact (conj HE (conj Hl (conj HS HD))). }
  assert (Hbd : Forall (fun b => 0 <= b < 256) done) by (rewrite Edone; exact Hbytes).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (EvChainI_snoc_mark _ _ _ _ _ _ Hm HC) as (b0 & o0 & HC0 & Hend).
  pose proof (ittile_snoc_mark _ _ _ _ _ Hm HT) as HT0.
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  destruct (items_fold_n ts0 (m1_wrap wbits) done its0 (mkBW hdr 0 0) [] b0 o0 0 (slid + ls_blockstart (d_ls t))
              HO H0 Hbd HC0 HT0 Hwf0) as (dI & Ed & Hwfb & Hdec).
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  rewrite Ed0 in Ed, Hdec.
  (* the data so far *)
  assert (Efin : firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) done = fed).
  { rewrite Htile, Edone. unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
  assert (E0 : firstn (Z.to_nat 0) done = []) by reflexivity.
  rewrite Efin, E0 in Hdec.
  (* bytes of what was written *)
  assert (HbT : Forall (fun v => 0 <= v < 256) (zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)))).
  { apply (items_bytes ts0 _ _ _ _ _ HC). cbn [app bw_out]. exact Hhb. }
  rewrite Hout, app_nil_r in HbT.
  set (outT := zs_out (d_strm t)) in *.
  set (bwT := ts_bw (d_ts t)) in *.
  assert (EsT : bw_stream bwT = zwrite (bw_valid bwT) (bw_buf bwT)).
  { unfold bw_stream. rewrite Hout. reflexivity. }
  destruct Hm as [Em | Em]; subst m.
  - (* partial: _tr_align *)
    destruct (bw_align_stream ts0 b0 Hwfb) as (Es & Hwfa).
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
      pose proof (dec_blk_align fed []) as D. rewrite app_nil_r in D. exact D. }
    split; [intros D; discriminate D|].
    exists (10 - v)%nat. split; [lia| reflexivity].
  - (* sync / full: the empty stored block *)
    destruct (bw_stored0_stream ts0 b0 Hwfb) as (k & Hk & Es & Hwfs & Hvs).
    set (A := zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) in *.
    destruct Hend as (Sx & Wx & _).
    pose proof (Wx Hwfs) as WT. destruct WT as (Wv & _).
    (* the stream after the stored block is whole bytes *)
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
      assert (Hp : ((length (bytes_bits hdr) + (length dI + length A)) mod 8 = 0)%nat)
        by (rewrite !length_app in Hal; exact Hal).
      rewrite (dec_n_add _ 1 _ _ _ _ (Hdec A Hp)).
      cbn [dec_n]. unfold A.
      pose proof (dec_blk_stored0 fed k [] Hk eq_refl) as D. rewrite app_nil_r in D.
      rewrite D. reflexivity. }
    split; [left; reflexivity|]. split; [intros _; reflexivity|].
    exists 0%nat. split; [lia| reflexivity].
Qed.

(** ** 4. Sync / full: the frozen J1FlushPoint *)

(** d1-r1: the framing by deflateInit2's windowBits: negative raw, 8..15 zlib, above 15 gzip (was: 31 gzip, else
    zlib, when J2 covered only 15 and 31; the two agree there) *)
Definition j1f_of_wbits (wbits : Z) : J1Frame.j1_fmt :=
  if wbits <? 0 then J1Frame.J1Raw else if 15 <? wbits then J1Frame.J1Gzip else J1Frame.J1Zlib.

Lemma m1_hdr_hlen : forall wbits hdr, m1_hdr_ok wbits hdr -> J1Frame.j1_hlen (j1f_of_wbits wbits) = length hdr.
Proof.
  intros wbits hdr [(W & b0 & b1 & -> & _) | [(W & xfl & _ & ->) | (W & ->)]]; unfold j1f_of_wbits.
  - destruct (Z.ltb_spec wbits 0); [lia|]. destruct (Z.ltb_spec 15 wbits); [lia|]. reflexivity.
  - destruct (Z.ltb_spec wbits 0); [lia|]. destruct (Z.ltb_spec 15 wbits); [reflexivity | lia].
  - destruct (Z.ltb_spec wbits 0); [reflexivity | lia].
Qed.

Theorem m2_marker_j1_aligned : forall wbits t fed hdr its0 slid Ins toks,
  m2_open_w wbits t fed hdr (its0 ++ [SStored0]) slid Ins toks ->
  bw_out (ts_bw (d_ts t)) = [] ->
  bw_valid (ts_bw (d_ts t)) <= 7 ->
  zs_in (d_strm t) = [] ->
  slid + ls_blockstart (d_ls t) = zlen fed ->
  Forall (fun b => 0 <= b < 256) fed ->
  J1Frame.J1FlushPoint (j1f_of_wbits wbits) (zs_out (d_strm t)) (length (zs_out (d_strm t))) fed.
Proof.
  intros wbits t fed hdr its0 slid Ins toks Ho Hout Hv Hin Htile Hbytes.
  pose proof Ho as (Hh & _).
  destruct (m2_marker_point wbits t fed hdr its0 SStored0 slid Ins toks Ho (or_intror eq_refl) Hout Hv Hin Htile
              Hbytes) as (body & B & T & n & Eo & Eb & Hd & _ & HT0 & _).
  rewrite (HT0 eq_refl), app_nil_r in Eb, Hd.
  unfold J1Frame.J1FlushPoint. rewrite (m1_hdr_hlen _ _ Hh), Eo.
  split; [rewrite length_app; lia|].
  exists B, []. rewrite app_nil_r.
  rewrite skipn_app, Nat.sub_diag, skipn_all, app_nil_l, length_app.
  replace (length hdr + length body - length hdr)%nat with (length body) by lia.
  rewrite firstn_all.
  split; [exact Eb|].
  split; [exact (dec_n_nonfinal n B fed Hd)|].
  left. reflexivity.
Qed.
