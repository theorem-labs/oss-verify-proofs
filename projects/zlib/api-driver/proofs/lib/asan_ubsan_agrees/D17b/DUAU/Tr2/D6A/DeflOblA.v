(*                      AU PORT (                  , owner          ; helper           on            's rows       ,
                          row D6A/DeflOblA MINE): D17b/DUAU/Tr2/D6A/DeflOblA.v from the 11-15 Both text
   D17b/Both/D6A/DeflOblA.v (             , unreplayed; its md5 in port_r4's line below) by the Both route, bundle
                              port_r4 +             (module paths and short qualifiers only), retarget_r5 +             (no
   change). Walk-free (no zlib code is stepped or named). Statements as the 11-15 text.
   CHANGES after the port: PROOF-USING PINS (the lead's rule,            's relay) on its 46 Section lemmas, each list the one
   `Set Suggest Proof Using` printed for the unpinned port (closed arity unchanged; kernel compare against the unpinned port).
   DECIMALS: decscan r17 (sentence-end literals, shadow sums, image bounds): 0 hits; no disassembly line in the comments.
   QUALIFIERS: every D17b constant of its closed statements resolves to the AU tree D17b.DUAU or to the image-free model texts
   D17b.D6U the 11-15 text imports by name (Printing Fully Qualified      ). Inputs (published):          's D6A/DeflStgA /
   DeflChainA_M / DeflPreA, my D6A/DeflChainA. No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* unit-d            (ASan deflate() G6): the chain's obligations (D6A/DeflChainA.ok_front) for G6's proposed stage
   premises and posts (D6A/DeflPreA), from U's whole-call preconditions (D6U Defl6h_M.dsafe6h, Defl6x_G.dsafe6x and
   Defl6x_T0.hpre, image-free model facts):
   - [front_g_X3]: when the front goes on, its state is X3 and G3 holds;
   - [OK*]: the obligations with G6's premises and posts filled in;
   - [okf_nohdr]: outside the header case (status 42 / 57 without a record / 113 / 666), from dsafe6h;
   - [okf_hdr]: in the header case (57 with a record, 69, 73, 91, 103), from dsafe6x and hpre. NEW.
   r1 (unit-d           , G6's final instance): the four header premises (EXTRA's body, NAME, COMMENT, HCRC) carry
   [ds_gzhead ds <> 0]: their walks dereference s->gzhead, so DeflTopA.dparts_at's four cases cannot hold at a call
   with gzhead = 0 unless their premise excludes it. dsafe6x gives it in the header case; outside it the chain
   never reaches those stages. REPLACE. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free
  Defl6_M_free DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the front's state when it goes on is X3, past the entry flush *)
Lemma front_g_X3 : forall f ds X, front_g f ds = (X, None) -> X = X3 ds f /\ G3 ds f.
Proof using.
  intros f ds X. unfold front_g, G3, X3, X2, X1. cbv zeta. rewrite DeflateSetters.pending_set_last_flush.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hp|Hp]; cbn [negb];
  repeat (match goal with |- context [if ?c then _ else _] => let E := fresh "E" in destruct c eqn:E end; cbv iota);
    unfold err_return; intros H; try discriminate H; injection H as <-;
    (split; [reflexivity|]); intros Hn;
    repeat match goal with H : (_ =? _) = true |- _ => apply Z.eqb_eq in H | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H end;
    first [ contradiction | assumption | (rewrite DeflateSetters.pending_set_last_flush in *; contradiction) ].
Qed.

(** X4g by status *)
Lemma X4g_42w0 : forall ds f, ds_status ds = 42 -> ds_wrap ds = 0 -> X4g ds f = set_status (X3 ds f) 113.
Proof using. intros ds f E W. unfold X4g. rewrite E, W. cbn [Z.eqb Pos.eqb]. reflexivity. Qed.
Lemma X4g_42w : forall ds f, ds_status ds = 42 -> ds_wrap ds <> 0 -> X4g ds f = X4hg ds f.
Proof using. intros ds f E W. unfold X4g. rewrite E, (proj2 (Z.eqb_neq _ _) W). cbn [Z.eqb Pos.eqb]. reflexivity. Qed.
Lemma X4g_57 : forall ds f, ds_status ds = 57 -> X4g ds f = X4zg ds f.
Proof using. intros ds f E. unfold X4g. rewrite E. cbn [Z.eqb Pos.eqb]. reflexivity. Qed.
Lemma X4g_oth : forall ds f, ds_status ds <> 42 -> ds_status ds <> 57 -> X4g ds f = X3 ds f.
Proof using. intros ds f E1 E2. unfold X4g. rewrite (proj2 (Z.eqb_neq _ _) E1), (proj2 (Z.eqb_neq _ _) E2). cbv iota. reflexivity. Qed.

Section Obl.
Variables (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z).
Local Abbreviation PT := (fun _ : deflate_state => True).
Local Abbreviation QT := (fun _ _ : deflate_state => True).
Local Abbreviation PI1 := (P_INIT1A ds).
Local Abbreviation PST := P_STA.
Local Abbreviation PGN := (P_GZNA ds).
Local Abbreviation PGR := (P_GZRA ds).
Local Abbreviation PEX := (fun X => P_EXA gzh ds X /\ ds_gzhead ds <> 0).
Local Abbreviation PNM := (fun X => P_NAMEA gzh ds X /\ ds_gzhead ds <> 0).
Local Abbreviation PCM := (fun X => P_COMA gzh ds X /\ ds_gzhead ds <> 0).
Local Abbreviation PHC := (fun X => P_HCRCA ds X /\ ds_gzhead ds <> 0).
Local Abbreviation PBK := (P_BLKA CSAFE ds f).
Local Abbreviation PTR := (P_TRLA ds f).
Local Abbreviation QH := (Q_HDRA ds).
Local Abbreviation QCM := (Q_COMA ds).

(** * The obligations with G6's premises and posts (argument order: DeflChainA's) *)
Definition OKB (Y : deflate_state) : Prop := ok_blk f PBK PTR QT Y.
Definition OKBF (Y : deflate_state) : Prop := ok_blkf f PBK PTR QT Y.
Definition OKH (Y : deflate_state) : Prop := ok_hcrc f gzh PHC PBK PTR QT QT Y.
Definition OKC (Y : deflate_state) : Prop := ok_com f gzh PCM PHC PBK PTR QCM QT QT Y.
Definition OKN (Y : deflate_state) : Prop := ok_name f gzh PNM PCM PHC PBK PTR QH QCM QT QT Y.
Definition OKHT (Y : deflate_state) : Prop := ok_ht f gzh PST PNM PCM PHC PBK PTR QT QH QCM QT QT Y.
Definition OKX (Y : deflate_state) : Prop := ok_exb f gzh PEX PNM PCM PHC PBK PTR QH QH QCM QT QT Y.
Definition OKE (Y : deflate_state) : Prop :=
  ok_ex f gzh PST PT PEX PST PNM PCM PHC PBK PTR QT QT QH QT QH QCM QT QT Y.
Definition OKG (Y : deflate_state) : Prop :=
  ok_gz f gzh PST PGN PGR PST PT PEX PST PNM PCM PHC PBK PTR QT QT QH QT QT QH QT QH QCM QT QT Y.
Definition OKI (Y : deflate_state) : Prop :=
  ok_init f gzh PT PI1 PST PGN PGR PST PT PEX PST PNM PCM PHC PBK PTR QT QT QT QT QH QT QT QH QT QH QCM QT QT Y.
Definition OKF (Y : deflate_state) : Prop :=
  ok_front f gzh PT PI1 PST PGN PGR PST PT PEX PST PNM PCM PHC PBK PBK PTR QT QT QT QT QH QT QT QH QT QH QCM QT QT QT Y.

(** * The block part *)
Lemma okb_of : forall Y, bsafe_f CSAFE ds f Y -> OKB Y.
Proof using. intros Y H. split; [exact H | intros Y' E _; exact (blk_trl CSAFE ds f Y Y' H (stg_blkA_none f Y Y' E))]. Qed.
Lemma okbf_of : forall Y, bsafe_f CSAFE ds f Y -> OKBF Y.
Proof using. intros Y H. split; [exact H | intros Y' E _; exact (blk_trl CSAFE ds f Y Y' H (stg_blkA_none f Y Y' E))]. Qed.

(* a state past the header states: the tests EXTRA / the 103-91-73 tests (and GZIP before them), then the block part *)
Lemma oke_busy : forall Y, 0 <= ds_status Y < 2 ^ 31 -> ds_status Y <> EXTRA_STATE -> ds_status Y <> NAME_STATE ->
  ds_status Y <> COMMENT_STATE -> ds_status Y <> HCRC_STATE -> bsafe_f CSAFE ds f Y -> OKE Y.
Proof using.
  intros Y Hr N1 N2 N3 N4 H. unfold OKE, ok_ex. rewrite (proj2 (Z.eqb_neq _ _) N1).
  split; [exact Hr|]. intros _. unfold ok_ht. split; [exact Hr|]. intros _. unfold nx_ht.
  rewrite (proj2 (Z.eqb_neq _ _) N4), (proj2 (Z.eqb_neq _ _) N3), (proj2 (Z.eqb_neq _ _) N2).
  exact (okb_of Y H).
Qed.

Lemma okg_busy : forall Y, 0 <= ds_status Y < 2 ^ 31 -> ds_status Y <> GZIP_STATE -> ds_status Y <> EXTRA_STATE -> ds_status Y <> NAME_STATE ->
  ds_status Y <> COMMENT_STATE -> ds_status Y <> HCRC_STATE -> bsafe_f CSAFE ds f Y -> OKG Y.
Proof using.
  intros Y Hr N0 N1 N2 N3 N4 H. unfold OKG, ok_gz. rewrite (proj2 (Z.eqb_neq _ _) N0).
  split; [exact Hr|]. intros _. exact (oke_busy Y Hr N1 N2 N3 N4 H).
Qed.

Local Ltac neq_st := unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.

(** * Outside the header case: from dsafe6h (statuses 42, 113, 666, and 57 with no record), status by status *)
Section NoHdr.
Hypothesis HS : dsafe6h CSAFE ds f.
Hypothesis HG3 : G3 ds f.

Lemma okb_X4g : G4h ds f -> OKB (X4g ds f).
Proof using HS. intros HG4. apply okb_of. exact (bsafe_of_dsafe6h CSAFE ds f HS HG4). Qed.

Lemma ok42w0 : ds_status ds = 42 -> ds_wrap ds = 0 -> OKI (X3 ds f).
Proof using HG3 HS.
  intros E42 W0. unfold OKI, ok_init.
  rewrite (proj1 (proj2 (X3_keeps ds f))), W0. cbn [Z.eqb Pos.eqb].
  split; [exact I|]. intros _.
  change BUSY_STATE with 113. rewrite <- (X4g_42w0 ds f E42 W0). apply okb_X4g.
  split; [split; [exact HG3 | intros _ W; contradiction] | intros E; rewrite E42 in E; discriminate E].
Qed.

Lemma init1_pre : ds_status ds = 42 -> ds_wrap ds <> 0 -> P_INIT1A ds (X3 ds f).
Proof using HG3 HS.
  intros E42 W0. pose proof HS as (Hlive & Hf2 & Hh & _).
  destruct Hlive as (Hf & Hstat & Hao & Hai & H666f & H666 & H4257 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  pose proof (X3_keeps ds f) as (K3s & K3w & K3ss & K3wb & K3lv & K3sg & K3gz & K3ad & K3ai).
  pose proof (pend_X3 _ ds f HG3 (fun Hq => proj1 (Hf2 Hq))) as P3.
  destruct (proj1 H4257 E42) as (Hw01 & Hss).
  destruct (proj1 Hh HG3 E42 W0) as (Hpbl & Hfp & Hp4 & Hs4).
  unfold P_INIT1A. rewrite K3w, K3wb, K3lv, K3sg, K3ss, K3ad.
  split; [lia|]. split; [exact Hwb|]. split; [exact Hlv|]. split; [exact Hsg|]. split; [exact Hss|].
  split; [exact P3|]. split; [exact Had|]. split; [exact Hpbl|]. split; [exact Hfp|]. split; [exact Hp4 | exact Hs4].
Qed.

Lemma zlib_hdr_out : forall X', ds_status ds = 42 -> ds_wrap ds <> 0 -> stg_init1 (X3 ds f) = (X', None) ->
  X' = flush_pending (hdr_stg (X3 ds f)) /\ ds_pending (flush_pending (hdr_stg (X3 ds f))) = 0.
Proof using HS.
  intros X' E42 W0 E. pose proof HS as (Hlive & _).
  destruct Hlive as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwb & _ & _ & _ & Had).
  pose proof (X3_keeps ds f) as (_ & _ & _ & K3wb & _ & _ & _ & K3ad & _).
  (* a cast, not [unfold stg_init1 in E]: that form took the kernel minutes at Qed *)
  rewrite (deflate_zlib_header_spec (X3 ds f) : stg_init1 (X3 ds f) = _) in E.
  rewrite (hdr_stg_eqg (X3 ds f)) in E by (rewrite ?K3wb, ?K3ad; assumption).
  revert E. generalize (flush_pending (hdr_stg (X3 ds f))). intros Y E. cbv zeta in E.
  destruct (Z.eqb_spec (ds_pending Y) 0) as [Hq|Hq]; cbn [negb] in E; [|discriminate E].
  injection E as <-. split; [reflexivity | exact Hq].
Qed.

Lemma okg_X4hg : ds_status ds = 42 -> ds_wrap ds <> 0 -> ds_pending (X4hg ds f) = 0 -> OKG (X4hg ds f).
Proof using HG3 HS.
  intros E42 W0 Hq. pose proof HS as (_ & _ & Hh & _).
  destruct (proj1 Hh HG3 E42 W0) as (_ & _ & _ & Hs4).
  apply okg_busy; try (rewrite Hs4; first [neq_st | lia]).
  rewrite <- (X4g_42w ds f E42 W0). apply bsafe_of_dsafe6h; [exact HS|].
  split; [split; [exact HG3 | intros _ _; exact Hq] | intros E'; rewrite E42 in E'; discriminate E'].
Qed.

Lemma ok42w_on : ds_status ds = 42 -> ds_wrap ds <> 0 ->
  forall X', stg_init1 (X3 ds f) = (X', None) -> OKG X'.
Proof using HG3 HS.
  intros E42 W0 X' E. destruct (zlib_hdr_out X' E42 W0 E) as [-> Hq].
  assert (EX : flush_pending (hdr_stg (X3 ds f)) = X4hg ds f) by reflexivity.
  rewrite EX in Hq |- *. exact (okg_X4hg E42 W0 Hq).
Qed.

Lemma ok42w : ds_status ds = 42 -> ds_wrap ds <> 0 -> OKI (X3 ds f).
Proof using HG3 HS.
  intros E42 W0.
  unfold OKI, ok_init. rewrite (proj1 (proj2 (X3_keeps ds f))), (proj2 (Z.eqb_neq _ _) W0).
  split; [exact (init1_pre E42 W0)|].
  intros X' E _. exact (ok42w_on E42 W0 X' E).
Qed.

Lemma ok113 : ds_status ds = 113 -> OKG (X3 ds f).
Proof using HG3 HS.
  intros E113. pose proof (proj1 (X3_keeps ds f)) as K3s.
  apply okg_busy; try (rewrite K3s, E113; first [neq_st | lia]).
  rewrite <- (X4g_oth ds f ltac:(rewrite E113; lia) ltac:(rewrite E113; lia)).
  apply bsafe_of_dsafe6h; [exact HS|].
  split; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E] | intros E; rewrite E113 in E; discriminate E].
Qed.

Lemma ok666 : ds_status ds = 666 -> OKBF (X3 ds f).
Proof using HG3 HS.
  intros E666. apply okbf_of.
  rewrite <- (X4g_oth ds f ltac:(rewrite E666; lia) ltac:(rewrite E666; lia)).
  apply bsafe_of_dsafe6h; [exact HS|].
  split; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E] | intros E; rewrite E666 in E; discriminate E].
Qed.

Lemma gz_null_pre : ds_status ds = 57 -> ds_gzhead ds = 0 -> P_GZNA ds (X3 ds f).
Proof using HG3 HS.
  intros E57 Hgz0. pose proof HS as (Hlive & Hf2 & Hh & _).
  destruct Hlive as (Hf & Hstat & Hao & Hai & H666f & H666 & H4257 & Hlv & Hsg & _).
  pose proof (X3_keeps ds f) as (K3s & K3w & K3ss & K3wb & K3lv & K3sg & K3gz & K3ad & K3ai).
  pose proof (pend_X3 _ ds f HG3 (fun Hq => proj1 (Hf2 Hq))) as P3.
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  unfold P_GZNA. rewrite K3lv, K3sg.
  split; [exact Hlv|]. split; [exact Hsg|]. split; [exact P3|]. split; [exact Hpbl|]. split; [exact Hfp|].
  split; [exact Hp4 | exact Hs4].
Qed.

Lemma gz_null_out : forall X', ds_gzhead ds = 0 -> stg_gz gzh (X3 ds f) = (X', None) ->
  X' = flush_pending (gzip_s3_spec (X3 ds f)) /\ ds_pending (flush_pending (gzip_s3_spec (X3 ds f))) = 0.
Proof using.
  intros X' Hgz0 E. pose proof (X3_keeps ds f) as (_ & _ & _ & _ & _ & _ & K3gz & _).
  rewrite (deflate_gzip_header_g_null gzh (X3 ds f) ltac:(rewrite K3gz; exact Hgz0) : stg_gz gzh (X3 ds f) = _) in E.
  rewrite deflate_gzip_header_spec in E.
  revert E. generalize (flush_pending (gzip_s3_spec (X3 ds f))). intros Y E. cbv zeta in E.
  destruct (Z.eqb_spec (ds_pending Y) 0) as [Hq|Hq]; cbn [negb] in E; [|discriminate E].
  injection E as <-. split; [reflexivity | exact Hq].
Qed.

Lemma oke_X4zg : ds_status ds = 57 -> ds_pending (X4zg ds f) = 0 -> OKE (X4zg ds f).
Proof using HG3 HS.
  intros E57 Hq. pose proof HS as (_ & _ & Hh & _).
  destruct (proj2 Hh HG3 E57) as (_ & _ & _ & Hs4).
  apply oke_busy; try (rewrite Hs4; first [neq_st | lia]).
  rewrite <- (X4g_57 ds f E57). apply bsafe_of_dsafe6h; [exact HS|].
  split; [split; [exact HG3 | intros E'; rewrite E57 in E'; discriminate E'] | intros _; exact Hq].
Qed.

Lemma ok57n_on : ds_status ds = 57 -> ds_gzhead ds = 0 ->
  forall X', stg_gz gzh (X3 ds f) = (X', None) -> OKE X'.
Proof using HG3 HS.
  intros E57 Hgz0 X' E. destruct (gz_null_out X' Hgz0 E) as [-> Hq].
  assert (EX : flush_pending (gzip_s3_spec (X3 ds f)) = X4zg ds f) by reflexivity.
  rewrite EX in Hq |- *. exact (oke_X4zg E57 Hq).
Qed.

Lemma ok57n : ds_status ds = 57 -> ds_gzhead ds = 0 -> OKG (X3 ds f).
Proof using HG3 HS.
  intros E57 Hgz0. pose proof (X3_keeps ds f) as (K3s & _ & _ & _ & _ & _ & K3gz & _).
  unfold OKG, ok_gz. rewrite K3s, E57, Z.eqb_refl, K3gz, (proj2 (Z.eqb_eq _ _) Hgz0). cbn [Z.eqb negb andb].
  split; [exact (gz_null_pre E57 Hgz0)|].
  intros X' E _. exact (ok57n_on E57 Hgz0 X' E).
Qed.

End NoHdr.

Lemma okf_dsafe6h : forall X, dsafe6h CSAFE ds f -> front_g f ds = (X, None) -> OKF X.
Proof using.
  intros X HS EF. destruct (front_g_X3 f ds X EF) as [-> HG3].
  pose proof HS as (Hlive & _). pose proof Hlive as (_ & Hstat & _ & _ & _ & _ & H4257 & _).
  pose proof (proj1 (X3_keeps ds f)) as K3s.
  unfold OKF, ok_front, nx_front. rewrite K3s.
  destruct Hstat as [[E42|[E113|E666]]|E57].
  - rewrite E42. cbn [Z.eqb Pos.eqb].
    destruct (Z.eq_dec (ds_wrap ds) 0) as [W0|W0]; [exact (ok42w0 HS HG3 E42 W0) | exact (ok42w HS HG3 E42 W0)].
  - rewrite E113. cbn [Z.eqb Pos.eqb]. exact (ok113 HS HG3 E113).
  - rewrite E666. cbn [Z.eqb Pos.eqb]. exact (ok666 HS HG3 E666).
  - rewrite E57. cbn [Z.eqb Pos.eqb]. exact (ok57n HS HG3 E57 (proj2 (proj2 H4257 E57))).
Qed.

(** * The header case: from dsafe6x and hpre (57 with a record, 69, 73, 91, 103) *)

(* the stage functions are the model's, by lemma (a direct unfold in a hypothesis cost the kernel minutes) *)
Lemma stg_hcrc_eq : forall X, stg_hcrc gzh X = deflate_hcrc_state gzh X.
Proof using. reflexivity. Qed.
Lemma stg_com_eq : forall X, stg_com gzh X = deflate_comment_state gzh X.
Proof using. reflexivity. Qed.
Lemma stg_name_eq : forall X, stg_name gzh X = deflate_name_state gzh X.
Proof using. reflexivity. Qed.
Lemma stg_ex_eq : forall X, stg_ex gzh X = deflate_extra_state gzh X.
Proof using. reflexivity. Qed.
Lemma stg_gz_eq : forall X, stg_gz gzh X = deflate_gzip_header_g gzh X.
Proof using. reflexivity. Qed.

Lemma hstr0 : forall o, hstr_okx o 0.
Proof using. intros [l|]; cbn; lia. Qed.
Lemma hext0 : hext_okx gzh 0.
Proof using. unfold hext_okx. destruct (gzh_extra gzh); [split; [lia | apply Z.land_nonneg; right; lia] | reflexivity]. Qed.

Section Hdr.
Local Abbreviation BS := (bsafe_f CSAFE ds f).

Lemma okh_of : forall X, P_HCRCA ds X /\ ds_gzhead ds <> 0 -> (forall Y, deflate_hcrc_state gzh X = (Y, None) -> BS Y) -> OKH X.
Proof using.
  intros X HP HB. unfold OKH, ok_hcrc. split; [exact HP|].
  intros X' E _. rewrite stg_hcrc_eq in E. exact (okb_of X' (HB X' E)).
Qed.

Lemma okc_of : forall X, P_COMA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, from_comment gzh X = (Y, None) -> BS Y) -> OKC X.
Proof using.
  intros X HP HB. unfold OKC, ok_com. split; [exact HP|].
  intros X' E (Q1 & Q2). rewrite stg_com_eq in E. destruct HP as ((_ & _ & HG) & G0).
  apply okh_of; [split; [split; [exact Q1 | rewrite Q2; exact HG] | exact G0]|].
  intros Y E2. apply HB. unfold from_comment. rewrite E. exact E2.
Qed.

Lemma okn_of : forall X, P_NAMEA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, from_name gzh X = (Y, None) -> BS Y) -> OKN X.
Proof using.
  intros X HP HB. unfold OKN, ok_name. split; [exact HP|].
  intros X' E (Q1 & Q2 & Q3). rewrite stg_name_eq in E. destruct HP as ((_ & _ & HG) & G0).
  apply okc_of; [split; [split; [exact Q1 | split; [rewrite Q3; apply hstr0 | rewrite Q2; exact HG]] | exact G0]|].
  intros Y E2. apply HB. unfold from_name. rewrite E. exact E2.
Qed.

(* EXTRA's body (D_EXB) *)
Lemma okx_of : forall X, P_EXA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, from_extra gzh X = (Y, None) -> BS Y) -> OKX X.
Proof using.
  intros X HP HB. unfold OKX, ok_exb. split; [exact HP|].
  intros X' E (Q1 & Q2 & Q3). rewrite stg_ex_eq in E. destruct HP as ((_ & _ & HG) & G0).
  apply okn_of; [split; [split; [exact Q1 | split; [rewrite Q3; apply hstr0 | rewrite Q2; exact HG]] | exact G0]|].
  intros Y E2. apply HB. unfold from_extra. rewrite E. exact E2.
Qed.

(* D_EX at status 69: the test, into the body *)
Lemma oke69_of : forall X, ds_status X = EXTRA_STATE -> OKX X -> OKE X.
Proof using. intros X Es H. unfold OKE, ok_ex. rewrite Es, Z.eqb_refl. split; [exact I | intros _; exact H]. Qed.

(* GZIP_STATE with a record: the header, into EXTRA's body *)
Lemma okg57r : forall X, ds_status X = GZIP_STATE -> ds_gzhead X <> 0 -> P_GZRA ds X ->
  (forall Y, hdr_x gzh X = (Y, None) -> BS Y) -> OKG X.
Proof using.
  intros X Es G0 HP HB. unfold OKG, ok_gz. rewrite Es, Z.eqb_refl, (proj2 (Z.eqb_neq _ _) G0).
  split; [exact HP|].
  intros X' E (Q1 & Q2 & Q3). destruct HP as (HG & _).
  apply okx_of; [split; [split; [exact Q1 | split; [rewrite Q3; exact hext0 | rewrite Q2; exact HG]]
                        | rewrite <- HG; exact G0] |].
  intros Y E2. apply HB. unfold hdr_x. rewrite Es, Z.eqb_refl. rewrite stg_gz_eq in E. rewrite E. exact E2.
Qed.

(* a header state other than GZIP: hdr_x is from_extra *)
Lemma hdr_x_ex : forall X, ds_status X <> GZIP_STATE -> hdr_x gzh X = from_extra gzh X.
Proof using. intros X N. unfold hdr_x. rewrite (proj2 (Z.eqb_neq _ _) N). reflexivity. Qed.

(* the GZIP test and the EXTRA test fall through *)
Lemma okg_ex : forall X, 0 <= ds_status X < 2 ^ 31 -> ds_status X <> GZIP_STATE -> OKE X -> OKG X.
Proof using. intros X Hr N H. unfold OKG, ok_gz. rewrite (proj2 (Z.eqb_neq _ _) N). split; [exact Hr | intros _; exact H]. Qed.
Lemma oke_ht : forall X, 0 <= ds_status X < 2 ^ 31 -> ds_status X <> EXTRA_STATE -> OKHT X -> OKE X.
Proof using. intros X Hr N H. unfold OKE, ok_ex. rewrite (proj2 (Z.eqb_neq _ _) N). split; [exact Hr | intros _; exact H]. Qed.

Local Ltac st_ne := unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.

Lemma okg69 : forall X, ds_status X = EXTRA_STATE -> P_EXA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, hdr_x gzh X = (Y, None) -> BS Y) -> OKG X.
Proof using.
  intros X Es HP HB. apply okg_ex; [rewrite Es; st_ne | rewrite Es; st_ne|].
  apply oke69_of; [exact Es|]. apply okx_of; [exact HP|].
  intros Y E. apply HB. rewrite hdr_x_ex by (rewrite Es; st_ne). exact E.
Qed.

Lemma okg73 : forall X, ds_status X = NAME_STATE -> P_NAMEA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, hdr_x gzh X = (Y, None) -> BS Y) -> OKG X.
Proof using.
  intros X Es HP HB. apply okg_ex; [rewrite Es; st_ne | rewrite Es; st_ne|]. apply oke_ht; [rewrite Es; st_ne | rewrite Es; st_ne|].
  unfold OKHT, ok_ht. split; [unfold P_STA; rewrite Es; st_ne|]. intros _. unfold nx_ht.
  rewrite Es. unfold HCRC_STATE, COMMENT_STATE, NAME_STATE. cbn [Z.eqb Pos.eqb].
  apply okn_of; [exact HP|]. intros Y E. apply HB.
  rewrite hdr_x_ex by (rewrite Es; st_ne). unfold from_extra. rewrite xo_extra by (rewrite Es; st_ne). exact E.
Qed.

Lemma okg91 : forall X, ds_status X = COMMENT_STATE -> P_COMA gzh ds X /\ ds_gzhead ds <> 0 -> (forall Y, hdr_x gzh X = (Y, None) -> BS Y) -> OKG X.
Proof using.
  intros X Es HP HB. apply okg_ex; [rewrite Es; st_ne | rewrite Es; st_ne|]. apply oke_ht; [rewrite Es; st_ne | rewrite Es; st_ne|].
  unfold OKHT, ok_ht. split; [unfold P_STA; rewrite Es; st_ne|]. intros _. unfold nx_ht.
  rewrite Es. unfold HCRC_STATE, COMMENT_STATE. cbn [Z.eqb Pos.eqb].
  apply okc_of; [exact HP|]. intros Y E. apply HB.
  rewrite hdr_x_ex by (rewrite Es; st_ne). unfold from_extra. rewrite xo_extra by (rewrite Es; st_ne).
  unfold from_name. rewrite xo_name by (rewrite Es; st_ne). exact E.
Qed.

Lemma okg103 : forall X, ds_status X = HCRC_STATE -> P_HCRCA ds X /\ ds_gzhead ds <> 0 -> (forall Y, hdr_x gzh X = (Y, None) -> BS Y) -> OKG X.
Proof using.
  intros X Es HP HB. apply okg_ex; [rewrite Es; st_ne | rewrite Es; st_ne|]. apply oke_ht; [rewrite Es; st_ne | rewrite Es; st_ne|].
  unfold OKHT, ok_ht. split; [unfold P_STA; rewrite Es; st_ne|]. intros _. unfold nx_ht.
  rewrite Es. unfold HCRC_STATE. cbn [Z.eqb Pos.eqb].
  apply okh_of; [exact HP|]. intros Y E. apply HB.
  rewrite hdr_x_ex by (rewrite Es; st_ne). unfold from_extra. rewrite xo_extra by (rewrite Es; st_ne).
  unfold from_name. rewrite xo_name by (rewrite Es; st_ne).
  unfold from_comment. rewrite xo_comment by (rewrite Es; st_ne). exact E.
Qed.

End Hdr.

(** the whole header case *)
Lemma okf_dsafe6x : forall X, dsafe6x CSAFE gzh ds f -> hpre gzh ds f -> front_g f ds = (X, None) -> OKF X.
Proof using.
  intros X HS HPR EF. destruct (front_g_X3 f ds X EF) as [-> HG3].
  pose proof (HPR HG3) as (H12 & HSI & H69 & H73 & H91).
  destruct HS as (HL & Hf2 & Hbs & _).
  pose proof HL as (Hf & Hst & _ & _ & _ & _ & (Hw2 & Hgz) & Hlv & Hsg & _).
  pose proof (X3_keeps ds f) as (K3s & K3w & K3ss & K3wb & K3lv & K3sg & K3gz & K3ad & K3ai).
  pose proof (pend_X3 _ ds f HG3 (fun Hq => proj1 (Hf2 Hq))) as P3.
  assert (HB : forall Y, hdr_x gzh (X3 ds f) = (Y, None) -> bsafe_f CSAFE ds f Y) by (intros Y E; apply Hbs; exact E).
  assert (N42 : ds_status ds <> INIT_STATE)
    by (unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst; unfold INIT_STATE; lia).
  assert (N666 : ds_status ds <> FINISH_STATE)
    by (unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst; unfold FINISH_STATE; lia).
  unfold OKF, ok_front, nx_front. rewrite K3s, (proj2 (Z.eqb_neq _ _) N42), (proj2 (Z.eqb_neq _ _) N666).
  fold (OKG (X3 ds f)).
  rewrite <- K3s in Hst. unfold hstat in Hst.
  destruct Hst as [E|[E|[E|[E|E]]]].
  - assert (HPG : P_GZRA ds (X3 ds f)).
    { unfold P_GZRA. rewrite K3gz, K3lv, K3sg.
      split; [reflexivity|]. split; [exact Hlv|]. split; [exact Hsg|]. split; [exact P3|]. split; [exact H12|].
      exact HSI. }
    assert (G0 : ds_gzhead (X3 ds f) <> 0) by (rewrite K3gz; exact Hgz).
    exact (okg57r _ E G0 HPG HB).
  - apply okg69; [exact E | | exact HB].
    split; [split; [exact HSI|]; split; [exact (H69 E) | rewrite K3gz; reflexivity] | exact Hgz].
  - apply okg73; [exact E | | exact HB].
    split; [split; [exact HSI|]; split; [exact (H73 E) | rewrite K3gz; reflexivity] | exact Hgz].
  - apply okg91; [exact E | | exact HB].
    split; [split; [exact HSI|]; split; [exact (H91 E) | rewrite K3gz; reflexivity] | exact Hgz].
  - apply okg103; [exact E | | exact HB]. split; [split; [exact HSI | rewrite K3gz; reflexivity] | exact Hgz].
Qed.

End Obl.

(** * deflate()'s precondition (D6U/Defl6x_T.SAFEGx with the block functions' SAFE as one CSAFE, dsafe6uh unfolded):
    the header case by dsafe6x and hpre, the rest by dsafe6h with the last flush's range and no RANK error *)
Definition SAFEGA (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DWF ds
  /\ (hcase ds -> dsafe6x CSAFE gzh ds f /\ hpre gzh ds f)
  /\ (~ hcase ds -> dsafe6h CSAFE ds f /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ rank_err ds f = false).

Theorem okf_safeg : forall CSAFE gzh ds f X, SAFEGA CSAFE gzh ds f -> front_g f ds = (X, None) -> OKF CSAFE gzh ds f X.
Proof using.
  intros CSAFE gzh ds f X (_ & HH & HN) EF.
  destruct (hcase_dec ds) as [Hc|Hc].
  - destruct (HH Hc) as [HS HP]. exact (okf_dsafe6x CSAFE gzh ds f X HS HP EF).
  - exact (okf_dsafe6h CSAFE gzh ds f X (proj1 (HN Hc)) EF).
Qed.
End FXG.
