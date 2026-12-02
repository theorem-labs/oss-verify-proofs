(** * ZL2.DhStart —        DH: deflateInit2 at every harness setting lands in [dh_reach] (DH_INIT), modulo level 0's
      start at every geometry (D3 (b), g-residue's).

    OWNER: mmap-port (          ; DH's 1.3.1 composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [geom_all]: every window (9..15 after deflate.c's 8-to-9 bump) and memory level (1..9) gives GeomOk2, GS and a
      symbol buffer of at most       (memory level 9's), by enumeration;
    - [init2_ok]: deflateInit2 accepts every harness setting, with the geometry [defl_geom_wrap];
    - [start_sf0] / [start_x]: its state is the class's start ([m1_init], [m1_init_k]), at every window and memory
      level (       's M1Start.m1_start / M1Kit.m1_start_k, which J2 states at gzio's geometry only);
    - [dh_start_of]: DhRt's DhStart from level 0's start [L0Start]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import ZRTreeState DfArm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwPend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1ClsHR M1Start M1Hdr M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2KitHR M2HRWalkH M2HRWalkR M2L0View M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop RtGlueIface D4dDrain2 DhCls DhRt.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The geometry at every window and memory level *)

Lemma geom_all : forall wrap lv wb ml st, 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  GeomOk2 (defl_geom_wrap wrap lv wb ml st) wb (ml + 7) /\ GS (defl_geom_wrap wrap lv wb ml st)
  /\ dg_sym_end (defl_geom_wrap wrap lv wb ml st) <= 98301.
Proof.
  intros wrap lv wb ml st Hwb Hml.
  assert (Ew : wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
  assert (Em : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct Ew as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    destruct Em as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
    (split; [constructor; [constructor|..]; unfold defl_geom_wrap; cbn - [Z.pow];
             first [ vm_compute; reflexivity | vm_compute; intros C; discriminate C | lia | idtac ]|]);
    (split; [unfold GS, defl_geom_wrap; cbn - [Z.pow]; vm_compute; split; [split; discriminate | discriminate]|]);
    unfold defl_geom_wrap; cbn - [Z.pow]; vm_compute; discriminate.
Qed.

(** ** 2. deflateInit2 at a harness setting *)

Lemma init2_ok : forall level wbits mem strategy, m1_wb_ok wbits -> 1 <= mem <= 9 -> -1 <= level <= 9 ->
  0 <= strategy <= 4 ->
  defl_init2 level Z_DEFLATED wbits mem strategy
  = Some (defl_geom_wrap (m1_wrap wbits) (zdefl_level level) (m1_w wbits) mem strategy).
Proof.
  intros level wbits mem strategy Hw Hm Hl Hs.
  assert (Hzl : 0 <= zdefl_level level <= 9)
    by (unfold zdefl_level; destruct (Z.eqb_spec level (-1)); lia).
  unfold defl_init2, defl_wrap, m1_wrap, m1_w.
  destruct Hw as [Hz | [Hr | Hg]].
  - replace (wbits <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (15 <? wbits) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    replace (defl_args_ok (zdefl_level level) Z_DEFLATED wbits mem strategy 1) with true.
    + reflexivity.
    + symmetry. unfold defl_args_ok, Z_DEFLATED.
      rewrite (proj2 (Z.leb_le 1 mem)), (proj2 (Z.leb_le mem 9)), (Z.eqb_refl 8), (proj2 (Z.leb_le 8 wbits)),
        (proj2 (Z.leb_le wbits 15)), (proj2 (Z.leb_le 0 (zdefl_level level))),
        (proj2 (Z.leb_le (zdefl_level level) 9)), (proj2 (Z.leb_le 0 strategy)), (proj2 (Z.leb_le strategy 4))
        by lia.
      rewrite (Z.eqb_refl 1). cbn [negb]. rewrite andb_false_r. reflexivity.
  - replace (wbits <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (wbits <? -15) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    replace (defl_args_ok (zdefl_level level) Z_DEFLATED (- wbits) mem strategy 0) with true.
    + replace (- wbits =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + symmetry. unfold defl_args_ok, Z_DEFLATED.
      rewrite (proj2 (Z.leb_le 1 mem)), (proj2 (Z.leb_le mem 9)), (Z.eqb_refl 8), (proj2 (Z.leb_le 8 (- wbits))),
        (proj2 (Z.leb_le (- wbits) 15)), (proj2 (Z.leb_le 0 (zdefl_level level))),
        (proj2 (Z.leb_le (zdefl_level level) 9)), (proj2 (Z.leb_le 0 strategy)), (proj2 (Z.leb_le strategy 4))
        by lia.
      replace (- wbits =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - replace (wbits <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (15 <? wbits) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
    replace (defl_args_ok (zdefl_level level) Z_DEFLATED (wbits - 16) mem strategy 2) with true.
    + replace (wbits - 16 =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + symmetry. unfold defl_args_ok, Z_DEFLATED.
      rewrite (proj2 (Z.leb_le 1 mem)), (proj2 (Z.leb_le mem 9)), (Z.eqb_refl 8), (proj2 (Z.leb_le 8 (wbits - 16))),
        (proj2 (Z.leb_le (wbits - 16) 15)), (proj2 (Z.leb_le 0 (zdefl_level level))),
        (proj2 (Z.leb_le (zdefl_level level) 9)), (proj2 (Z.leb_le 0 strategy)), (proj2 (Z.leb_le strategy 4))
        by lia.
      replace (wbits - 16 =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma m1_w_range : forall wbits, m1_wb_ok wbits -> 9 <= m1_w wbits <= 15.
Proof.
  intros wbits Hw. unfold m1_w. cbv zeta.
  destruct (Z.ltb_spec wbits 0); [|destruct (Z.ltb_spec 15 wbits)];
    match goal with |- context [if ?b =? 8 then _ else _] => destruct (Z.eqb_spec b 8) end;
    unfold m1_wb_ok in Hw; lia.
Qed.

Lemma reset_status : forall g wbits, d_status (deflate_reset g (m1_wrap wbits))
  = (if 15 <? wbits then GZIP_STATE else INIT_STATE).
Proof.
  intros g wbits. cbn [d_status deflate_reset]. unfold m1_wrap.
  destruct (Z.ltb_spec wbits 0); [|destruct (Z.ltb_spec 15 wbits)]; try reflexivity.
  replace (15 <? wbits) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma reset_ck : forall g wbits, CkInv (m1_wrap wbits) (d_strm (deflate_reset g (m1_wrap wbits))).
Proof.
  intros g wbits. split; intros E; rewrite E; cbn [d_strm deflate_reset zs_adler zs_done]; vm_compute; reflexivity.
Qed.

(** ** 3. The class starts at every window and memory level *)

Section St.
Variable level wbits mem strategy : Z.
Hypothesis Hw : m1_wb_ok wbits.
Hypothesis Hm : 1 <= mem <= 9.
Hypothesis Hlv : 1 <= zdefl_level level <= 9.

Let g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) (m1_w wbits) mem strategy.
Let t0 := deflate_reset g (m1_wrap wbits).

Lemma st_geom : GeomOk2 g (dg_w_bits g) (dg_hash_bits g) /\ GS g /\ dg_sym_end g <= 98301.
Proof. exact (geom_all _ _ _ _ _ (m1_w_range wbits Hw) Hm). Qed.

Lemma st_lg : dg_level g = zdefl_level level.
Proof. unfold g. cbn [dg_level defl_geom_wrap]. apply m1_zdefl_idem. Qed.

Lemma st_dsinv : DsInv (d_cfg t0) (m1_wrap wbits) 0 (fun _ => False) [] t0.
Proof.
  destruct st_geom as (G2 & _).
  apply (dsinv_init g (dg_w_bits g) (dg_hash_bits g) (m1_wrap wbits) []); try reflexivity.
  - exact G2.
  - exact (reset_ck g wbits).
  - constructor.
Qed.

Lemma st_side_reset : forall toks, toks = [] ->
  BsFloor g t0 /\ DfSide (d_ls t0) /\ DfSnap (d_ts t0) /\ ZRSideInv g toks t0.
Proof.
  intros toks ->.
  assert (HTI : ZRTreeInv (d_ts t0)) by exact treeinv_init.
  assert (HSZ : ts_optlen (d_ts t0) = 0 /\ ts_statlen (d_ts t0) = 0) by exact statzero_init.
  assert (Eml : ls_matchlen (d_ls t0) = 2) by reflexivity.
  assert (Epl : ls_prevlen (d_ls t0) = 2) by reflexivity.
  assert (Ema : ls_matchavail (d_ls t0) = 0) by reflexivity.
  assert (Ebs : ls_blockstart (d_ls t0) = 0) by reflexivity.
  split; [unfold BsFloor; rewrite Ebs; intros H; lia|].
  split; [unfold DfSide; rewrite Ema, Epl, Eml; unfold MIN_MATCH; split; [reflexivity | split; lia]|].
  split; [exact (conj HTI HSZ)|].
  refine (conj HTI (conj (proj1 HSZ) (conj (proj2 HSZ) (conj (Forall_nil _) (conj _ (conj _ (Forall_nil _))))))).
  - unfold FarPend. rewrite Eml. intros H. unfold MIN_MATCH in H. discriminate H.
  - unfold SldInv. rewrite Ebs. intros H. lia.
Qed.

Theorem start_sf0 : m1_strat_ok strategy ->
  m1_init wbits t0 [] /\ RtParamsMl.ml_ok t0 /\ GS (d_cfg t0).
Proof.
  intros Hso. destruct st_geom as (G2 & Gs & Se).
  destruct (st_side_reset [] eq_refl) as (Bf & Ds & Sn & Zs).
  split; [|split; [exact (RtParamsMl.ml_init g (m1_wrap wbits)) | exact Gs]].
  split; [exact (reset_status g wbits)|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [exact st_dsinv|].
  split; [split; [exact G2|]; split; [change (1 <= dg_level g <= 9); rewrite st_lg; exact Hlv|]; split; [exact Hso | exact Se]|].
  split; [reflexivity|].
  split; [intros _; exact Zs|]. split; [intros _; exact (conj Bf (conj Ds Sn))|]. constructor.
Qed.

Theorem start_x : forall X, strategy = X -> m1_init_k X wbits t0 [] /\ GS (d_cfg t0).
Proof.
  intros X Hs. destruct st_geom as (G2 & Gs & Se).
  destruct (st_side_reset [] eq_refl) as (Bf & Ds & Sn & _).
  split; [|exact Gs].
  split; [exact (reset_status g wbits)|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [exact st_dsinv|].
  split; [split; [exact G2|]; split; [change (1 <= dg_level g <= 9); rewrite st_lg; exact Hlv|]; split; [exact Hs | exact Se]|].
  split; [reflexivity|].
  exact (conj Bf (conj Ds Sn)).
Qed.

End St.

(** ** 4. DhStart, from level 0's start *)

Definition L0Start : Prop :=
  forall level wbits mem strategy, m1_wb_ok wbits -> 1 <= mem <= 9 -> zdefl_level level = 0 -> 0 <= strategy <= 4 ->
    m2_init0 wbits (deflate_reset (defl_geom_wrap (m1_wrap wbits) 0 (m1_w wbits) mem strategy) (m1_wrap wbits)) [].

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Theorem dh_start_of : L0Start -> DhStart.
Proof.
  intros HL st Hst.
  pose proof (wb_ok_of_set st Hst) as Hw.
  pose proof Hst as ((Hl1 & Hl2) & (Hs1 & Hs2) & _ & _ & _ & Hm & _).
  set (g := defl_geom_wrap (m1_wrap (s_wbits st)) (zdefl_level (s_level st)) (m1_w (s_wbits st)) (s_mem st)
                (s_strategy st)).
  exists (deflate_reset g (m1_wrap (s_wbits st))).
  split.
  { unfold rt_dinit, defl_new. rewrite (init2_ok (s_level st) (s_wbits st) (s_mem st) (s_strategy st) Hw Hm
      ltac:(lia) ltac:(lia)). reflexivity. }
  assert (Hcommon : forall Aux Init Open, Aux (deflate_reset g (m1_wrap (s_wbits st))) ->
            Init (deflate_reset g (m1_wrap (s_wbits st))) [] ->
            Reach Aux Init Open (deflate_reset g (m1_wrap (s_wbits st))) [] []).
  { intros Aux Init Open Ha Hi. split; [left; exact Hi|]. split; [exact Ha|].
    split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. }
  unfold dh_reach_rt. cbv zeta.
  assert (Hzl : 0 <= zdefl_level (s_level st) <= 9)
    by (unfold zdefl_level; destruct (Z.eqb_spec (s_level st) (-1)); lia).
  destruct (Z.eqb_spec (zdefl_level (s_level st)) 0) as [E0|E0].
  - apply Hcommon; [exact I|]. unfold g. rewrite E0.
    exact (HL (s_level st) (s_wbits st) (s_mem st) (s_strategy st) Hw Hm E0 ltac:(lia)).
  - assert (Hlv : 1 <= zdefl_level (s_level st) <= 9) by lia.
    destruct (Z.eqb_spec (s_strategy st) Z_HUFFMAN_ONLY) as [E1|E1].
    + destruct (start_x (s_level st) (s_wbits st) (s_mem st) (s_strategy st) Hw Hm Hlv Z_HUFFMAN_ONLY E1) as (Hi & Gs).
      exact (Hcommon _ _ _ Gs Hi).
    + destruct (Z.eqb_spec (s_strategy st) Z_RLE) as [E2|E2].
      * destruct (start_x (s_level st) (s_wbits st) (s_mem st) (s_strategy st) Hw Hm Hlv Z_RLE E2) as (Hi & Gs).
        exact (Hcommon _ _ _ Gs Hi).
      * assert (Hso : m1_strat_ok (s_strategy st)).
        { unfold m1_strat_ok, Z_FILTERED, Z_FIXED. unfold Z_HUFFMAN_ONLY in E1. unfold Z_RLE in E2. lia. }
        destruct (start_sf0 (s_level st) (s_wbits st) (s_mem st) (s_strategy st) Hw Hm Hlv Hso) as (Hi & Hml & Gs).
        exact (Hcommon _ _ _ (conj Hml Gs) Hi).
Qed.

Theorem dh_rt_l0 : L0Start -> DH (zoRT IS ii ic ie iti ito cu).
Proof. intros HL. exact (dh_rt_of IS ii ic ie iti ito cu (dh_start_of HL)). Qed.

End Zo.
