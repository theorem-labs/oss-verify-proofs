(*         (J2-M1, 2026-11-03): the two headers at class SF0 (window 15, no dictionary): their bytes, that they are
   m1_hdr_ok at every level 1-9, and that DsInv / the side invariant survive them.
   r6 (M1Session r6): at every strategy. The level flags (zlib) and XFL (gzip) read it: a strategy >= Z_HUFFMAN_ONLY
   writes the level-1 bytes, which are m1_hdr_ok too ([zh_st] / [xflv]). *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain
  G3DynA G3DynB G3Event G5Body ZREmitShell ZREmitBody ZREmitBytes Gap7Strict ZRStrictSupply
  ZRTreeState ZREvSnap DfArm RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Q6TailPos GtAdlerChunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1Fold M1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The two checksums' empty updates, closed (computed once, never under a free state). *)
Lemma adler_nil_fix : adler32_z (adler32_z 0 true []) false [] = adler32_z 0 true [].
Proof. exact (Q6TailPos.adler32_z_nil_fix _ GtAdlerChunk.adval_init). Qed.

Lemma crc_nil_fix : crc32_z_at (crc32_z 0 true 0 []) 0 [] = crc32_z 0 true 0 [].
Proof.
  change (crc32_z_at (crc32_z 0 true 0 []) 0 []) with (crc32_z (crc32_z 0 true 0 []) false 0 []).
  apply Q6TailPos.crc32_z_nil_fix. change (crc32_z 0 true 0 []) with 0. lia.
Qed.

(** ** 1. zlib *)

Definition zh (lv st : Z) : Z :=
  let hdr0 := Z.shiftl (Z_DEFLATED + Z.shiftl (15 - 8) 4) 8 in
  let lf := if (Z.leb Z_HUFFMAN_ONLY st) || (Z.ltb lv 2) then 0
            else if Z.ltb lv 6 then 1 else if Z.eqb lv 6 then 2 else 3 in
  let hdr1 := Z.lor hdr0 (Z.shiftl lf 6) in
  hdr1 + 31 - (hdr1 mod 31).

Definition hdrz (lv st : Z) : list Z := [u8 (Z.shiftr (zh lv st) 8); u8 (Z.land (zh lv st) 255)].

Lemma zlib_header_eq : forall s,
  dg_w_bits (d_cfg s) = 15 -> ls_strstart (d_ls s) = 0 ->
  zlib_header s = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s))
                    (setD_ts (putShortMSB (zh (dg_level (d_cfg s)) (dg_strategy (d_cfg s))) (d_ts s)) s)).
Proof.
  intros s Hw Hss. unfold zlib_header. cbv zeta. rewrite Hw, Hss.
  change (negb (Z.eqb 0 0)) with false. cbv iota. reflexivity.
Qed.

Lemma hdrz_bw : forall lv st ts, ts_bw ts = mkBW [] 0 0 ->
  ts_bw (putShortMSB (zh lv st) ts) = mkBW (hdrz lv st) 0 0.
Proof.
  intros lv st ts H. unfold putShortMSB, set_bw. cbn [ts_bw]. rewrite H. unfold bw_put_byte.
  cbn [bw_out bw_buf bw_valid app]. reflexivity.
Qed.

(** r6: a strategy >= Z_HUFFMAN_ONLY writes level 1's flags; a lower one, the level's own *)
Lemma zh_st : forall lv st, zh lv st = zh (if Z.leb Z_HUFFMAN_ONLY st then 1 else lv) 0.
Proof.
  intros lv st. unfold zh. destruct (Z.leb Z_HUFFMAN_ONLY st); reflexivity.
Qed.

Lemma hdrz_ok0 : forall lv, 1 <= lv <= 9 -> m1_hdr_ok 15 (hdrz lv 0).
Proof.
  intros lv Hlv. left. split; [reflexivity|].
  exists (u8 (Z.shiftr (zh lv 0) 8)), (u8 (Z.land (zh lv 0) 255)). split; [reflexivity|].
  assert (Hc : lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
    unfold ZlibHeaderOk; vm_compute; repeat split; try reflexivity; try (intros H; discriminate H).
Qed.

Lemma hdrz_ok : forall lv st, 1 <= lv <= 9 -> m1_hdr_ok 15 (hdrz lv st).
Proof.
  intros lv st Hlv. unfold hdrz. rewrite (zh_st lv st).
  change (m1_hdr_ok 15 (hdrz (if Z.leb Z_HUFFMAN_ONLY st then 1 else lv) 0)).
  apply hdrz_ok0. destruct (Z.leb Z_HUFFMAN_ONLY st); lia.
Qed.

Lemma dsinv_zlib_header : forall g slid Ins toks s, DsInv g 1 slid Ins toks s -> zs_done (d_strm s) = [] ->
  dg_w_bits (d_cfg s) = 15 -> ls_strstart (d_ls s) = 0 ->
  DsInv g 1 slid Ins toks (zlib_header s).
Proof.
  intros g slid Ins toks s HI Hdn Hw Hss. rewrite (zlib_header_eq s Hw Hss).
  destruct HI as [Hc Hwr Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  constructor; [exact Hc | exact Hwr | constructor; assumption | | assumption..].
  split; [| intros E; discriminate E].
  intros _. change (adler32_z 0 true [] = adler32_z (adler32_z 0 true []) false (zs_done (d_strm s))).
  rewrite Hdn. symmetry. exact adler_nil_fix.
Qed.

Lemma side_zlib_header : forall g toks s, m1_side g toks s ->
  dg_w_bits (d_cfg s) = 15 -> ls_strstart (d_ls s) = 0 ->
  m1_side g toks (zlib_header s).
Proof.
  intros g toks s (HsS & HsF) Hw Hss. rewrite (zlib_header_eq s Hw Hss). split.
  - intros E. destruct (HsS E) as (HTI & Hol & Hsl & Hfar & Hpend & Hsld).
    refine (conj (treeinv_setbw _ _ HTI) (conj Hol (conj Hsl (conj Hfar (conj Hpend Hsld))))).
  - intros E. destruct (HsF E) as (HB & HD & (HTI & Hol & Hsl)).
    exact (conj HB (conj HD (conj (treeinv_setbw _ _ HTI) (conj Hol Hsl)))).
Qed.

(** ** 2. gzip *)

Definition xflv (lv st : Z) : Z :=
  if Z.eqb lv 9 then 2 else if (Z.leb Z_HUFFMAN_ONLY st) || (Z.ltb lv 2) then 4 else 0.

Definition hdrg (lv st : Z) : list Z := [31; 139; 8; 0; 0; 0; 0; 0; xflv lv st; OS_CODE].

Lemma xflv_ok : forall lv st, m1_xfl_ok (xflv lv st).
Proof.
  intros lv st. unfold xflv, m1_xfl_ok. destruct (Z.eqb lv 9); [right; left; reflexivity|].
  destruct (Z.leb Z_HUFFMAN_ONLY st || Z.ltb lv 2); [right; right; reflexivity | left; reflexivity].
Qed.

Lemma u8_xflv : forall lv st, u8 (xflv lv st) = xflv lv st.
Proof.
  intros lv st. unfold xflv. destruct (Z.eqb lv 9); [reflexivity|].
  destruct (Z.leb Z_HUFFMAN_ONLY st || Z.ltb lv 2); reflexivity.
Qed.

Lemma hdrg_ok : forall lv st, m1_hdr_ok 31 (hdrg lv st).
Proof.
  intros lv st. right. split; [reflexivity|]. exists (xflv lv st). split; [apply xflv_ok | reflexivity].
Qed.

Definition gzts (lv st : Z) (ts : TSt) : TSt :=
  put_byte OS_CODE (put_byte (xflv lv st) (put_byte 0 (put_byte 0 (put_byte 0 (put_byte 0 (put_byte 0
    (put_byte 8 (put_byte 139 (put_byte 31 ts))))))))).

Lemma gzip_header_eq : forall s,
  gzip_header s = setD_status BUSY_STATE
                    (setD_ts (gzts (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) (d_ts s))
                       (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s)) s)).
Proof. intros s. unfold gzip_header, gzts, xflv. cbv zeta. reflexivity. Qed.

(* Never unfold a tower of [set_bw]: each level copies its argument a dozen times. *)
Lemma ts_bw_put_byte : forall v ts, ts_bw (put_byte v ts) = bw_put_byte v (ts_bw ts).
Proof. reflexivity. Qed.

Lemma bw_put_byte_mk : forall v o bf vl, bw_put_byte v (mkBW o bf vl) = mkBW (o ++ [u8 v]) bf vl.
Proof. reflexivity. Qed.

Lemma hdrg_bw : forall lv st ts, ts_bw ts = mkBW [] 0 0 -> ts_bw (gzts lv st ts) = mkBW (hdrg lv st) 0 0.
Proof.
  intros lv st ts H. unfold gzts. rewrite !ts_bw_put_byte, H, !bw_put_byte_mk. cbn [app].
  rewrite u8_xflv. reflexivity.
Qed.

Lemma dsinv_gzip_header : forall g slid Ins toks s, DsInv g 2 slid Ins toks s -> zs_done (d_strm s) = [] ->
  DsInv g 2 slid Ins toks (gzip_header s).
Proof.
  intros g slid Ins toks s HI Hdn. rewrite (gzip_header_eq s).
  destruct HI as [Hc Hwr Hwin Hck Hch Hbuf Hfreq Henc Hres Hbb0 Hbble Hma Hma1 Hcand Hpl Hml Hsn].
  destruct Hwin as [W1 W2 W3 W4 W5 W6 W7 W8 W9 W10].
  constructor; [exact Hc | exact Hwr | constructor; assumption | | assumption..].
  split; [intros E; discriminate E|].
  intros _. change (crc32_z 0 true 0 [] = crc32_z_at (crc32_z 0 true 0 []) 0 (zs_done (d_strm s))).
  rewrite Hdn. symmetry. exact crc_nil_fix.
Qed.

Lemma side_gzip_header : forall g toks s, m1_side g toks s ->
  m1_side g toks (gzip_header s).
Proof.
  intros g toks s (HsS & HsF). rewrite (gzip_header_eq s).
  set (st := dg_strategy (d_cfg s)).
  assert (Etl : forall ts, ZRTreeInv ts -> ZRTreeInv (gzts (dg_level (d_cfg s)) st ts)).
  { intros ts H. unfold gzts, put_byte. repeat apply treeinv_setbw. exact H. }
  assert (Ezs : forall ts, ts_optlen ts = 0 /\ ts_statlen ts = 0 ->
                ts_optlen (gzts (dg_level (d_cfg s)) st ts) = 0
                /\ ts_statlen (gzts (dg_level (d_cfg s)) st ts) = 0).
  { intros ts H. unfold gzts, put_byte. repeat apply statzero_setbw. exact H. }
  split.
  - intros E. destruct (HsS E) as (HTI & Hol & Hsl & Hfar & Hpend & Hsld).
    destruct (Ezs _ (conj Hol Hsl)) as (Hol' & Hsl').
    exact (conj (Etl _ HTI) (conj Hol' (conj Hsl' (conj Hfar (conj Hpend Hsld))))).
  - intros E. destruct (HsF E) as (HB & HD & (HTI & Hol & Hsl)).
    exact (conj HB (conj HD (conj (Etl _ HTI) (Ezs _ (conj Hol Hsl))))).
Qed.
