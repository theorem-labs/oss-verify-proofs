(* W5AD clone (                         ,                      ): ZL2W/RtDeflKitC.v md5                                  re-imaged at zlib default allocator words (haI; ZA_ZCALLOC / ZA_ZCFREE for the harness rt_zalloc / rt_zfree) *)
(** * ZL2W.RtDeflKitC — the AX deflate bridge's cost kit (              ,           ; route (V)).  NEW.

    The K walks (g-residue's RtM2DStepJK, hypothesis CBD) take ONE uniform bound CBND on every deflate call's cost,
    so the AX instance's cost function is a constant, [CD_AX].  [costG_le]: the donor's entry credit
    [Zg_defl_ifaceA.ZA_DEFL_COSTG] at any call state over a state of the kit's invariant [DD] (dwf + DX) with fewer
    than 2^31 input bytes is at most [CD_AX] = 2^26:
    - [defl_forced_range]: the forced flag is 0 or 1 (GzAInst/GzDeflA.defl_forced_01's walk, at W5AR/G's text);
    - [za_W] is at most (LB - 2) + 2 * 32768 + 2^31 + 1 (DX: sym_next = 3 * nsym, nsym <= LB - 2, match_available
      0 / 1; dwf: strstart + lookahead <= 2 * w_size), and LB = lit_bufsize >= 128 (dwf's geometry). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.RefDeflateRel asan_agrees.Z.RefDeflSafeI1 plain_halts.Z.GeoZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_slowA_ledger.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZDI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA expanded *)
(* kitfix4 alias stage: Module ZSL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_slowA_ledger expanded *)
(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Dinv6G expanded *)

Definition CD_AX : Z := 2 ^ 26.

Lemma strat_forced_range : forall s f, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.strat_forced s f <= 1.
Proof.
  intros s f. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.strat_forced, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.slow_forced, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.fast_forced, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.huff_forced, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.rle_forced.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    first [lia| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_slowA_ledger.loop_forced_range].
Qed.

Lemma defl_forced_range : forall d f, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core d f <= 1.
Proof.
  intros d f. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.fc_body, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.fc_hdr, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.fc_gz, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.fc_blocks.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [let '(_, _) := ?p in _] => destruct p as [? [?|]]
         end;
    first [lia| apply strat_forced_range].
Qed.

(** THE PIECE: the entry credit of a call over a DD state with fewer than 2^31 input bytes *)
Lemma costG_le : forall (x : deflate_state) (c : cstrm) (fl : Z),
  DD x -> 0 <= cs_avail_in c < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.ZA_DEFL_COSTG (set_strm x c) fl <= CD_AX.
Proof.
  intros x c fl (DW & DXx) AI.
  pose proof (geoZ_ranges x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dwf_geoZ x DW)) as (_ & _ & LBR).
  pose proof (defl_forced_range (set_strm x c) fl) as FO.
  set (fo := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core (set_strm x c) fl) in *.
  pose proof (df_look x DW) as LK0. pose proof (df_sl x DW) as SL. pose proof (df_strstart x DW) as SS.
  pose proof (df_wsize x DW) as WSZ. pose proof (df_wbits x DW) as WB.
  pose proof (dx_sn x DXx) as SN. pose proof (dx_nsym x DXx) as NS. pose proof (dx_ma x DXx) as MA.
  assert (W15 : ds_w_size x <= 32768).
  { rewrite WSZ. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.ZA_DEFL_COSTG, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_wpre, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W. fold fo. cbn [ds_sym_next ds_lookahead ds_strm ds_match_available
    ds_lit_bufsize set_strm].
  set (LB := ds_lit_bufsize x) in *.
  assert (SNd : 0 <= ds_sym_next x / 3 <= LB - 2).
  { rewrite SN, Z.mul_comm, Z.div_mul by lia. exact NS. }
  set (q := ds_sym_next x / 3) in *. clearbody q.
  apply Z.div_le_upper_bound; [lia|].
  unfold CD_AX. destruct MA as [M|M]; rewrite M; nia.
Qed.

(** the work left in a DD state with a nonnegative input count is nonnegative (wpostG_le's end-state premise) *)
Lemma za_W_nonneg : forall x : deflate_state, DD x -> 0 <= cs_avail_in (ds_strm x) -> 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W x.
Proof.
  intros x (DW & DXx) AI.
  pose proof (df_look x DW) as LK0. pose proof (dx_sn x DXx) as SN. pose proof (dx_nsym x DXx) as NS.
  pose proof (dx_ma x DXx) as MA.
  assert (SNd : 0 <= ds_sym_next x / 3).
  { rewrite SN, Z.mul_comm, Z.div_mul by lia. lia. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W. destruct MA as [M|M]; rewrite M; lia.
Qed.

(** the donor's spend (za_wpost) at such a call, to any end state of nonnegative work, is below the same constant *)
Lemma wpostG_le : forall (x : deflate_state) (c : cstrm) (fl : Z) (x' : deflate_state),
  DD x -> 0 <= cs_avail_in c < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W x' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_wpost (set_strm x c) x' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core (set_strm x c) fl) <= CD_AX.
Proof.
  intros x c fl x' (DW & DXx) AI W0.
  pose proof (geoZ_ranges x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dwf_geoZ x DW)) as (_ & _ & LBR).
  pose proof (defl_forced_range (set_strm x c) fl) as FO.
  set (fo := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core (set_strm x c) fl) in *.
  pose proof (df_look x DW) as LK0. pose proof (df_sl x DW) as SL. pose proof (df_strstart x DW) as SS.
  pose proof (df_wsize x DW) as WSZ. pose proof (df_wbits x DW) as WB.
  pose proof (dx_sn x DXx) as SN. pose proof (dx_nsym x DXx) as NS. pose proof (dx_ma x DXx) as MA.
  assert (W15 : ds_w_size x <= 32768).
  { rewrite WSZ. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_wpost. fold fo. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W at 1. cbn [ds_sym_next ds_lookahead ds_strm ds_match_available
    ds_lit_bufsize set_strm].
  set (LB := ds_lit_bufsize x) in *.
  assert (SNd : 0 <= ds_sym_next x / 3 <= LB - 2).
  { rewrite SN, Z.mul_comm, Z.div_mul by lia. exact NS. }
  set (q := ds_sym_next x / 3) in *. clearbody q. set (w' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W x') in *. clearbody w'.
  apply Z.div_le_upper_bound; [lia|].
  unfold CD_AX. destruct MA as [M|M]; rewrite M; nia.
Qed.
