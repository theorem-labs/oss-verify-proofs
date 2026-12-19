(** * J2M3.M3InstL0 — M3All's class pieces at level 0, and J2-M3 whole (            , 2026-11-03)

    On pc-inflate's M2L0Session r2 (f6bb44f7) and its boundary pair M2L0Bnd (bnd0_of_open0 / open0_of_bnd0, on
    [m3_bnd0] = [m3_bnd] less [m3_rt]):
    - [busy_L]: level 0's open state has room never negative;
    - [exit_L]: the init state reaches [m3_fresh]; the open state with no flush (the same strategy at level 0) is
      unchanged by params_set ([ps_id0]); otherwise it is at a boundary ([bnd0_of_open0]); FINISH states stay;
    - [bnd_L], [entry_L] ([init0_of_fresh]; [open0_of_bnd0], the writer well formed by the item chain [bnd_wf]).
    [m3_face] : J2-M3 from level 0's start and keep (pc-inflate's) and M1_end (       's).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut BwStream Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm J2M1.M1Session J2M1.M1ClsHR J2M1.M1Frame J2M1.M1L0Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv M2Frame M2L0Session
  M2L0View M2L0Bnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd M3BndK M3Fresh M3All M3Inst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsBs RtParamsMl RtParamsSt.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. Views and forms                                                      *)
(* ========================================================================== *)

Lemma l0_view_fresh : forall t, dg_level (d_cfg t) = 0 -> ts_matches (d_ts t) = 0 -> ls_insert (d_ls t) = 0 ->
  ls_strstart (d_ls t) = ls_blockstart (d_ls t) -> l0_view t = t.
Proof.
  intros t L M I E. rewrite (l0_view_bnd t E). unfold park_view. rewrite L. cbn [Z.eqb].
  rewrite M, unpark_0, setD_ls_eta. exact (ins_view_id t I).
Qed.

Lemma park_strm : forall t, d_strm (park_view t) = d_strm t.
Proof. intros t. unfold park_view. destruct (_ =? 0); reflexivity. Qed.

Lemma bnd0_of_bnd : forall wbits t fed, m3_bnd wbits t fed -> m3_bnd0 wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13
                      & B14 & B15 & B16 & B17 & _).
  exists hdr, its, slid, Ins.
  exact (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 (conj B10 (conj B11
    (conj B12 (conj B13 (conj B14 (conj B15 (conj B16 B17)))))))))))))))).
Qed.

Lemma bnd_of_bnd0 : forall wbits t fed, m3_bnd0 wbits t fed -> m3_rt t -> m3_bnd wbits t fed.
Proof.
  intros wbits t fed (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13
                      & B14 & B15 & B16 & B17) R.
  exists hdr, its, slid, Ins.
  exact (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 (conj B10 (conj B11
    (conj B12 (conj B13 (conj B14 (conj B15 (conj B16 (conj B17 R))))))))))))))))).
Qed.

(** The writer at a boundary is well formed: the item chain from the header's writer (M2Frame.chain_wfI). *)
Lemma bnd_wf : forall wbits t fed, m3_bnd wbits t fed -> bw_wf (ts_bw (d_ts t)).
Proof.
  intros wbits t fed (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & _).
  pose proof (wi_bytes _ _ _ _ (di_win _ _ _ _ _ _ B8)) as Hby.
  assert (E : d_strm (ins_view (park_view t)) = d_strm t) by (rewrite <- (park_strm t); reflexivity).
  rewrite E in Hby.
  exact (chain_wfI _ _ _ _ _ _ _ (m1_evs_dec _ _ _ _ B4) B5 Hby B6 (bw_wf_hdr hdr)).
Qed.

(** At level 0 with the same strategy, params_set is the identity. *)
Lemma ps_id0 : forall t, dg_level (d_cfg t) = 0 -> params_set 0 (dg_strategy (d_cfg t)) t = t.
Proof.
  intros t L. unfold params_set. cbv zeta. rewrite L. cbn [Z.eqb negb].
  destruct t as [c st lf w ts l sm]. destruct c. reflexivity.
Qed.

(* ========================================================================== *)
(** ** 2. The init state and the fresh form                                     *)
(* ========================================================================== *)

Lemma fresh_of_init0 : forall wbits t fed, m2_init0 wbits t fed -> m3_fresh wbits t fed.
Proof.
  intros wbits t fed ((A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) & D & P & S & M).
  destruct A12 as (G & L & Pb & Y & Wb).
  pose proof (wi_ss _ _ _ _ A8) as Ss. pose proof (wi_done _ _ _ _ A8) as Dn.
  rewrite A5 in Dn. unfold zlen in Dn. cbn [length Z.of_nat] in Dn.
  destruct P as (P1 & _).
  assert (I : ls_insert (d_ls t) = 0) by lia.
  rewrite (l0_view_fresh t L M I ltac:(lia)) in D.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [exact D|]. split; [exact G|]. split; [exact Y|].
  split; [exact S | exact M].
Qed.

Lemma init0_of_fresh : forall wbits t fed, m3_fresh wbits t fed -> dg_level (d_cfg t) = 0 ->
  GeomOk2 (d_cfg t) 15 15 -> dg_sym_end (d_cfg t) = 49149 -> dg_w_bits (d_cfg t) = 15 ->
  dg_pending_buf_size (d_cfg t) = 65536 -> m2_init0 wbits t fed.
Proof.
  intros wbits t fed H L G Y Wb Pb.
  pose proof H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  destruct (fresh_window _ _ _ _ F8 F5) as (Ss & Bs & La & _ & _).
  pose proof (cc_ins0 _ _ _ (di_chain _ _ _ _ _ _ F8)) as I.
  pose proof (di_cfg _ _ _ _ _ _ F8) as Ec.
  split; [|split; [|split; [|split]]].
  - split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact F6|]. split; [exact F7|].
    split; [exact (di_win _ _ _ _ _ _ F8)|]. split; [exact Bs|]. split; [exact La|].
    split; [exact (di_ck _ _ _ _ _ _ F8)|].
    exact (conj G (conj L (conj Pb (conj Y Wb)))).
  - rewrite (l0_view_fresh t L F12 I ltac:(lia)). exact F8.
  - split; [lia|]. intros p X. destruct X.
  - exact F11.
  - exact F12.
Qed.

(* ========================================================================== *)
(** ** 3. The FINISH state of level 0                                           *)
(* ========================================================================== *)

Lemma closing0_params : forall wbits t fed lv sg, m2_closing0 wbits t fed ->
  m2_closing0 wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg (hdr & its & fin & b0 & o0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11
                             & C12 & C13 & C14 & C15 & C16).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as F.
  exists hdr, its, fin, b0, o0. rewrite K3, K4, K9, K1, K2.
  repeat (split; [assumption|]).
  split; [exact (m1_evs_ok_frame _ _ _ _ _ F C9)|].
  repeat (split; [assumption|]). assumption.
Qed.

(* ========================================================================== *)
(** ** 4. The pieces                                                            *)
(* ========================================================================== *)

Lemma busy_L : busy_avo m2_inv0.
Proof.
  intros wbits t fed [_ Hc] Hf Hi Hg.
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct I as ((A1 & _) & _).
    destruct (Z.eqb wbits 31); [exact (False_ind _ (Hg A1)) | exact (False_ind _ (Hi A1))].
  - destruct O as (hdr & its & slid & Ins & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14
                   & O15 & O16 & O17).
    exact O16.
  - destruct C as (hdr & its & fin & b0 & o0 & C1 & C2 & _). exact (False_ind _ (Hf C2)).
  - destruct F as (_ & _ & _ & F4 & _). exact (False_ind _ (Hf F4)).
  - destruct D as [D1 _]. exact (False_ind _ (Hf D1)).
Qed.

Lemma exit_L : forall wbits t fed lv sg, m2_inv0 wbits t fed -> m3_side t -> 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  params_case lv sg t ->
  m2_inv0 wbits (params_set lv sg t) fed \/ m3_fresh wbits (params_set lv sg t) fed
  \/ m3_bndm wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg Hi Hs Hlv Hsg Hpc.
  pose proof Hi as [Hw Hc].
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - right; left. apply fresh_params. exact (fresh_of_init0 wbits t fed I).
  - pose proof O as (hdr & its & slid & Ins & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13
                     & O14 & O15 & O16 & O17).
    destruct O13 as (G & L0 & Pb & Y & Wb).
    destruct Hpc as [[(Es & Ef) | Elf] | (Ein & Eb)].
    + left. rewrite L0 in Ef.
      assert (Lv : lv = 0).
      { destruct (Z.eq_dec lv 0) as [E0|E0]; [exact E0|]. exfalso.
        destruct (cfg_func_lz lv ltac:(lia)) as [Fn|Fn]; rewrite Fn in Ef; vm_compute in Ef; discriminate Ef. }
      subst lv. rewrite Es, (ps_id0 t L0). exact Hi.
    + exfalso. exact (Rlf O2 Elf).
    + right; right. apply bndm_params; [|exact O17].
      apply bnd_of_bnd0; [|exact Rt]. apply (bnd0_of_open0 wbits t fed O Ein). lia.
  - left. split; [exact Hw|]. right; right; left. exact (closing0_params wbits t fed lv sg C).
  - left. split; [exact Hw|]. right; right; right; left. exact (fin_params wbits t fed lv sg F).
  - left. split; [exact Hw|]. right; right; right; right. exact (dead_params wbits t fed lv sg D).
Qed.

Lemma bnd_L : forall wbits t fed lv sg, m2_inv0 wbits t fed -> m3_side t -> params_case lv sg t ->
  pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)).
Proof.
  intros wbits t fed lv sg [Hw Hc] Hs Hpc.
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct Hpc as [[Hsame | _] | _];
      [left; exact Hsame | right; exact (fresh_bnd _ _ _ (fresh_of_init0 _ _ _ I)) |
       right; exact (fresh_bnd _ _ _ (fresh_of_init0 _ _ _ I))].
  - destruct O as (hdr & its & slid & Ins & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & _).
    destruct Hpc as [[Hsame | Elf] | (Ein & Eb)]; [left; exact Hsame | exfalso; exact (Rlf O2 Elf) | right].
    split; lia.
  - destruct C as (hdr & its & fin & b0 & o0 & C1 & C2 & C3 & C4 & _).
    destruct Hpc as [[Hsame | Elf] | (Ein & Eb)]; [left; exact Hsame | exfalso; exact (Hfin C2 Elf) | right].
    split; lia.
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_introl F)) Hpc).
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_intror D)) Hpc).
Qed.

Lemma entry_L : forall wbits t fed, (wbits = 15 \/ wbits = 31) -> (m3_fresh wbits t fed \/ m3_bndm wbits t fed) ->
  m3_side t -> cfg_L (d_cfg t) -> m2_inv0 wbits t fed.
Proof.
  intros wbits t fed Hw H Hs L0.
  destruct Hs as (Rt & Hfin & (G & Y & Wb & Pb) & Hist).
  split; [exact Hw|].
  destruct H as [Fr | (B & M)].
  - left. exact (init0_of_fresh wbits t fed Fr L0 G Y Wb Pb).
  - right; left. exact (open0_of_bnd0 wbits t fed (bnd0_of_bnd _ _ _ B) L0 Pb Wb (bnd_wf _ _ _ B) M).
Qed.

Theorem pieces_L : M2_start0 -> M2_keep0 -> ClassPieces m2_inv0 cfg_L m1_l0_b.
Proof.
  intros Hs Hk. exact (conj Hs (conj Hk (conj busy_L (conj exit_L (conj bnd_L entry_L))))).
Qed.

(** J2-M3: deflateParams at any arguments, between any of gzio's calls, in a session of any configuration, from
    level 0's start and keep (pc-inflate's M2L0Keep) and M1's end (       's M1End). *)
Theorem m3_face : M2_start0 -> M2_keep0 -> M1_end -> M3_face.
Proof.
  intros Hs Hk He. exact (m3_face_but_l0 m2_inv0 (pieces_L Hs Hk) He).
Qed.
