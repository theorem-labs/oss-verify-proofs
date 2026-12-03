(*         (J2-M1,           ): M1_start (M1Session r2: class SF0),             's M1Session obligation 1: the state
   defl_new returns, at zlib (wbits 15) or gzip (wbits 31) framing, a compressing level (-1 is 6) and (r6) the
   default, Z_FILTERED or Z_FIXED strategy, is [m1_init] with nothing fed. The window / hash geometry does not depend
   on the level or the strategy, so one [GeomOk2] covers them all, and SwInit's [dsinv_init] gives the invariant. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import ZRTreeState DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** gzio's two framings through deflateInit2, with the argument checks it passed *)
Lemma m1_init2 : forall level wbits strategy g, (wbits = 15 \/ wbits = 31) ->
  defl_init2 level Z_DEFLATED wbits 8 strategy = Some g ->
  g = defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy
  /\ 0 <= zdefl_level level <= 9 /\ 0 <= strategy <= 4.
Proof.
  intros level wbits strategy g Hw E. unfold defl_init2, defl_wrap in E.
  destruct Hw as [-> | ->].
  - change (15 <? 0) with false in E. change (15 <? 15) with false in E. cbv iota in E.
    match type of E with context [if ?b then _ else _] => destruct b eqn:Ea end; [|discriminate E].
    injection E as <-. split; [reflexivity|].
    unfold defl_args_ok in Ea.
    repeat (apply andb_prop in Ea; destruct Ea as [Ea ?H]).
    repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
    lia.
  - change (31 <? 0) with false in E. change (15 <? 31) with true in E. change (31 - 16) with 15 in E. cbv iota in E.
    match type of E with context [if ?b then _ else _] => destruct b eqn:Ea end; [|discriminate E].
    injection E as <-. split; [reflexivity|].
    unfold defl_args_ok in Ea.
    repeat (apply andb_prop in Ea; destruct Ea as [Ea ?H]).
    repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
    lia.
Qed.

(** the geometry at windowBits 15, memLevel 8: the same for every wrap, level and strategy *)
Lemma m1_geom2 : forall wrap lv st, GeomOk2 (defl_geom_wrap wrap lv 15 8 st) 15 15.
Proof.
  intros wrap lv st. constructor; [constructor|..]; unfold defl_geom_wrap; cbn - [Z.pow];
    first [ vm_compute; reflexivity | vm_compute; intros C; discriminate C | lia | idtac ].
Qed.

Lemma m1_zdefl_idem : forall l, zdefl_level (zdefl_level l) = zdefl_level l.
Proof. intros l. unfold zdefl_level. destruct (l =? -1) eqn:E; cbv iota; [reflexivity | rewrite E; reflexivity]. Qed.

Theorem m1_start : M1_start.
Proof.
  intros level wbits strategy t0 Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_sf0_b in Hcls. apply andb_prop in Hcls. destruct Hcls as [Hl1 Hs0].
  apply Z.leb_le in Hl1.
  (* r6: the strategy is the default, Z_FILTERED or Z_FIXED *)
  assert (Hso : m1_strat_ok strategy).
  { revert Hs0. unfold m1_strat_ok.
    destruct (Z.eqb_spec strategy 0); [intros _; left; assumption|].
    destruct (Z.eqb_spec strategy Z_FILTERED); [intros _; right; left; assumption|].
    destruct (Z.eqb_spec strategy Z_FIXED); [intros _; right; right; assumption|].
    cbn [orb]. intros H; discriminate H. }
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  assert (Lg : dg_level g = zdefl_level level) by (unfold g; cbn [dg_level defl_geom_wrap]; apply m1_zdefl_idem).
  split; [exact (m1_wb_ok_1531 wbits Hw)|]. left. unfold m1_init. rewrite Wg.
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split.
  - apply (dsinv_init g 15 15 (m1_wrap wbits) []); try reflexivity.
    + apply m1_geom2.
    + destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute; reflexivity.
    + constructor.
  - split.
    { cbn [d_cfg deflate_reset]. split; [apply m1_geom2|].
      split; [rewrite Lg; lia|]. split; [exact Hso | unfold g; vm_compute; intros C; discriminate C]. }
    split; [destruct Hw as [-> | ->]; reflexivity|].
    (* the side invariant at the reset state *)
    assert (HTI : ZRTreeInv (d_ts (deflate_reset g (m1_wrap wbits)))) by exact treeinv_init.
    assert (HSZ : ts_optlen (d_ts (deflate_reset g (m1_wrap wbits))) = 0
                  /\ ts_statlen (d_ts (deflate_reset g (m1_wrap wbits))) = 0) by exact statzero_init.
    assert (Eml : ls_matchlen (d_ls (deflate_reset g (m1_wrap wbits))) = 2) by reflexivity.
    assert (Epl : ls_prevlen (d_ls (deflate_reset g (m1_wrap wbits))) = 2) by reflexivity.
    assert (Ema : ls_matchavail (d_ls (deflate_reset g (m1_wrap wbits))) = 0) by reflexivity.
    assert (Ebs : ls_blockstart (d_ls (deflate_reset g (m1_wrap wbits))) = 0) by reflexivity.
    change (d_cfg (deflate_reset g (m1_wrap wbits))) with g. split; [|split; [|exact (Forall_nil _)]].
    + intros _. refine (conj HTI (conj (proj1 HSZ) (conj (proj2 HSZ) (conj (Forall_nil _) (conj _ (conj _ (Forall_nil _))))))).
      * unfold FarPend. rewrite Eml. intros H. unfold MIN_MATCH in H. discriminate H.
      * unfold SldInv. rewrite Ebs. intros H. lia.
    + intros _. split; [unfold BsFloor; rewrite Ebs; intros H; lia|].
      split; [unfold DfSide; rewrite Ema, Epl, Eml; unfold MIN_MATCH; split; [reflexivity | split; lia]|].
      exact (conj HTI HSZ).
Qed.
