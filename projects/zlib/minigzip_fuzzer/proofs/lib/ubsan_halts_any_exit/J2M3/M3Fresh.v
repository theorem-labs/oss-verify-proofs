(** * J2M3.M3Fresh — the class-free fresh form [m3_fresh] (            , 2026-11-03; plan
      item 3)

    Before the first deflate call ([last_flush = -2]) deflateParams changes the configuration with no flush, so M3
    crosses classes at the init states too.  As at a block boundary ([M3Bnd.m3_bnd]), every class's init state gives
    one class-free form, [params_set] keeps it at ANY level and strategy, and the form at a configuration of a class
    gives that class's init state:
    - SF0: M1Session's [m1_init] ([fresh_of_m1_init], [m1_init_of_fresh]);
    - huff / rle: M1ClsHR's [m1_init_k] ([fresh_of_m1_init_k], [m1_init_k_of_fresh]);
    - level 0: pc-inflate's [m2_init0] (next, on its M2L0Session).
    The form: the reset stream (nothing fed, nothing written), the walk invariant DsInv with no inserted position,
    the shared geometry, the trees as reset ([DfSnap]) and no parked slide ([matches = 0]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm J2M1.M1Session J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd M3BndK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition m3_fresh (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = (if Z.eqb wbits 31 then GZIP_STATE else INIT_STATE)
  /\ d_wrap t = m1_wrap wbits
  /\ fed = [] /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = [] /\ zs_out (d_strm t) = []
  /\ ts_bw (d_ts t) = mkBW [] 0 0
  /\ DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] t
  /\ GeomOk2 (d_cfg t) 15 15 /\ dg_sym_end (d_cfg t) = 49149
  /\ DfSnap (d_ts t) /\ ts_matches (d_ts t) = 0.

(* ========================================================================== *)
(** ** 1. The fresh window                                                      *)
(* ========================================================================== *)

(** Nothing consumed: strstart, block_start and lookahead are 0, so is matchavail, and no match is pending. *)
Lemma fresh_window : forall g wrap toks t,
  DsInv g wrap 0 (fun _ => False) toks t -> zs_done (d_strm t) = [] ->
  ls_strstart (d_ls t) = 0 /\ ls_blockstart (d_ls t) = 0 /\ ls_lookahead (d_ls t) = 0
  /\ ls_matchavail (d_ls t) = 0 /\ ls_matchlen (d_ls t) < MIN_MATCH.
Proof.
  intros g wrap toks t D E.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ D)) as Ss.
  pose proof (wi_la _ _ _ _ (di_win _ _ _ _ _ _ D)) as La.
  pose proof (wi_done _ _ _ _ (di_win _ _ _ _ _ _ D)) as Dn.
  pose proof (di_bb0 _ _ _ _ _ _ D) as B0. pose proof (di_bble _ _ _ _ _ _ D) as Bb.
  pose proof (di_ma _ _ _ _ _ _ D) as Ma. pose proof (di_cand _ _ _ _ _ _ D) as C.
  rewrite E in Dn. unfold zlen in Dn. cbn [length Z.of_nat] in Dn.
  assert (Ma0 : ls_matchavail (d_ls t) = 0) by lia.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Ma0|].
  destruct (Z_lt_le_dec (ls_matchlen (d_ls t)) MIN_MATCH) as [X|X]; [exact X|].
  destruct (C X) as (Y & _). lia.
Qed.

(** The side facts of a fresh state, at any function: those the fast walk reads, and the slow walk's. *)
Lemma fresh_side_fast : forall wbits t fed, m3_fresh wbits t fed ->
  ls_prevlen (d_ls t) < MIN_MATCH ->
  BsFloor (d_cfg t) t /\ DfSide (d_ls t) /\ DfSnap (d_ts t).
Proof.
  intros wbits t fed (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12) Hpl.
  destruct (fresh_window _ _ _ _ F8 F5) as (Ss & Bs & La & Ma & Ml).
  split; [unfold BsFloor; rewrite Bs; intros H; lia|].
  split; [unfold DfSide; exact (conj Ma (conj Hpl Ml))|].
  exact F11.
Qed.

Lemma fresh_side_slow : forall wbits t fed, m3_fresh wbits t fed ->
  ZRSideInv (d_cfg t) [] t.
Proof.
  intros wbits t fed (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  destruct (fresh_window _ _ _ _ F8 F5) as (Ss & Bs & La & Ma & Ml).
  destruct F11 as (T1 & T2 & T3).
  unfold ZRSideInv. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [constructor|].
  split.
  - unfold FarPend. intros E. unfold MIN_MATCH in *. lia.
  - unfold SldInv. rewrite Bs. intros H. lia.
Qed.

(* ========================================================================== *)
(** ** 2. params_set keeps the fresh form                                       *)
(* ========================================================================== *)

Lemma matches0_params : forall lv sg t, ts_matches (d_ts t) = 0 -> ts_matches (d_ts (params_set lv sg t)) = 0.
Proof.
  intros lv sg t H. unfold params_set. cbv zeta.
  destruct (negb (Z.eqb (dg_level (d_cfg t)) lv)).
  - destruct ((Z.eqb (dg_level (d_cfg t)) 0) && negb (Z.eqb (ts_matches (d_ts t)) 0)).
    + destruct t as [c st lf w ts l sm]. destruct ts. reflexivity.
    + destruct t as [c st lf w ts l sm]. exact H.
  - destruct t as [c st lf w ts l sm]. exact H.
Qed.

Theorem fresh_params : forall wbits t fed lv sg, m3_fresh wbits t fed -> m3_fresh wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as F.
  split; [rewrite K3; exact F1|]. split; [rewrite K4; exact F2|]. split; [exact F3|].
  split; [rewrite K1; exact F4|]. split; [rewrite K1; exact F5|]. split; [rewrite K1; exact F6|].
  split; [rewrite K2; exact F7|].
  split; [exact (dsinv_params_empty (d_cfg t) (m1_wrap wbits) 0 [] t lv sg F8)|].
  split; [exact (geomok2_frame _ _ _ _ F F9)|].
  split; [rewrite (dg_frame_symend _ _ F); exact F10|].
  split; [exact (M3BndK.dfsnap_params lv sg t F11) | exact (matches0_params lv sg t F12)].
Qed.

(* ========================================================================== *)
(** ** 3. SF0's init state                                                      *)
(* ========================================================================== *)

Theorem fresh_of_m1_init : forall wbits t fed, m1_init wbits t fed -> rt_m0 t -> m3_fresh wbits t fed.
Proof.
  intros wbits t fed (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) Rm0.
  destruct A9 as (G & L & S & Y).
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact G|]. split; [exact Y|].
  split; [|exact (Rm0 L0)].
  destruct A11 as [Hs Hf]. destruct (cfg_func_lz _ L) as [Fn|Fn].
  - destruct (Hf Fn) as (_ & _ & D). exact D.
  - destruct (Hs Fn) as (T1 & T2 & T3 & _). exact (conj T1 (conj T2 T3)).
Qed.

Theorem m1_init_of_fresh : forall wbits t fed,
  m3_fresh wbits t fed -> m1_cfg_ok (d_cfg t) -> dg_w_bits (d_cfg t) = 15 -> rt_pl t -> m1_init wbits t fed.
Proof.
  intros wbits t fed H Hc Hw Rpl.
  pose proof H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
  split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [exact Hc|]. split; [exact Hw|].
  split.
  - intros _. exact (fresh_side_slow wbits t fed H).
  - intros Fn. apply (fresh_side_fast wbits t fed H).
    apply (proj2 Rpl). intros (_ & _ & _ & Us). rewrite Fn in Us. discriminate Us.
Qed.

(* ========================================================================== *)
(** ** 4. huff / rle's init state                                              *)
(* ========================================================================== *)

Theorem fresh_of_m1_init_k : forall X wbits t fed, m1_init_k X wbits t fed -> rt_m0 t -> m3_fresh wbits t fed.
Proof.
  intros X wbits t fed (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) Rm0.
  destruct A9 as (G & L & S & Y).
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact G|]. split; [exact Y|].
  split; [exact (proj2 (proj2 A11)) | exact (Rm0 L0)].
Qed.

Theorem m1_init_k_of_fresh : forall X wbits t fed,
  m3_fresh wbits t fed -> m1_cfg_x X (d_cfg t) -> (X = Z_HUFFMAN_ONLY \/ X = Z_RLE) ->
  dg_w_bits (d_cfg t) = 15 -> rt_pl t -> m1_init_k X wbits t fed.
Proof.
  intros X wbits t fed H Hc HX Hw Rpl.
  pose proof H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
  split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [exact Hc|]. split; [exact Hw|].
  unfold m1_side_x. apply (fresh_side_fast wbits t fed H).
  apply (proj2 Rpl). intros (_ & S2 & S3 & _). destruct Hc as (_ & _ & E & _).
  destruct HX as [-> | ->]; [exact (S2 E) | exact (S3 E)].
Qed.
