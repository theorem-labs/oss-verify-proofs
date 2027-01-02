(** * J2M3.M3Inst — M3All's class pieces at SF0, huff and rle (            , 2026-11-03)

    [pieces_S : ClassPieces m2_inv cfg_S m1_sf0_b], [pieces_H], [pieces_R]: the M2 owners' start and keep
    (            's m2_start_of / m2_keep_ok,        's m2_start_x / m2_keep_h / m2_keep_r), and M3's pieces:
    - [busy_*]: an open state has room never negative (its own conjunct);
    - [exit_*]: an init state reaches [m3_fresh]; an open state stays in its class when the new configuration is
      in it (pk_sf0, m2_open_{h,r}_params), and otherwise the change is at a boundary, where the owners' first
      direction gives [m3_bnd]; FINISH states stay where they are;
    - [bnd_*]: the change is the no-flush one, or at a boundary with no lookahead;
    - [entry_*]: [m3_fresh] / [m3_bndm] at the class's configuration give the init / open state.
    With level 0's pieces (pc-inflate's M2 L0, next) they make [M3All.m3_face_all].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm DhPre DrFill DrPre J2M1.M1Session J2M1.M1ClsHR J2M1.M1Start.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv M2Done M2HRFill M2HRWalkH
  M2HRWalkR M2KitHR M2KitHRK M2FaceHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd M3BndK M3BndHR M3BndHRF
  M3Fresh M3PkHR M3All.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsBs RtParamsMl RtParamsSt.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The FINISH states, at any configuration                               *)
(* ========================================================================== *)

Lemma closing_params : forall wbits t fed lv sg, m2_closing wbits t fed -> m2_closing wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg (hdr & its & evf & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13
                             & C14 & C15).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as F.
  exists hdr, its, evf. rewrite K3, K4, K1, K2, K9.
  repeat (split; [assumption|]).
  split; [exact (m1_evs_ok_frame _ _ _ _ _ F C9)|].
  repeat (split; [assumption|]). assumption.
Qed.

Lemma fin_params : forall wbits t fed lv sg, m1_fin wbits t fed -> m1_fin wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg H.
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  unfold m1_fin in *. rewrite K3, K4, K1, K2, K9. exact H.
Qed.

Lemma dead_params : forall wbits t fed lv sg, m1_dead wbits t fed -> m1_dead wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg H.
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  unfold m1_dead in *. rewrite K3, K1. exact H.
Qed.

(** Where params_case leaves the state, for the FINISH states (no input left, lookahead 0) and the init states. *)
Lemma fin_bnd : forall wbits t fed lv sg, m3_side t ->
  (m2_closing wbits t fed \/ m1_fin wbits t fed \/ m1_dead wbits t fed) -> params_case lv sg t ->
  pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)).
Proof.
  intros wbits t fed lv sg (_ & Hfin & _) H Hpc.
  destruct Hpc as [[Hsame | Elf] | (Ein & Eb)]; [left; exact Hsame | exfalso | right].
  - destruct H as [(hdr & its & evf & C1 & C2 & _) | [(_ & _ & _ & F4 & _) | (D1 & _)]];
      [exact (Hfin C2 Elf) | exact (Hfin F4 Elf) | exact (Hfin D1 Elf)].
  - destruct H as [(hdr & its & evf & C1 & C2 & C3 & C4 & _) | [(_ & _ & _ & F4 & _ & F6 & _) | (D1 & D2)]].
    + split; lia.
    + split; lia.
    + exfalso. exact (D2 Ein).
Qed.

Lemma fresh_bnd : forall wbits t fed, m3_fresh wbits t fed ->
  ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t).
Proof.
  intros wbits t fed (_ & _ & _ & _ & F5 & _ & _ & F8 & _).
  destruct (fresh_window _ _ _ _ F8 F5) as (Ss & Bs & La & _ & _). split; lia.
Qed.

(** An open state's DsInv (at some view of the LSt that moves none of these four fields) at a boundary. *)
Lemma view_bnd : forall g wrap slid Ins toks t u,
  DsInv g wrap slid Ins toks u ->
  ls_lookahead (d_ls u) = ls_lookahead (d_ls t) -> ls_strstart (d_ls u) = ls_strstart (d_ls t) ->
  ls_blockstart (d_ls u) = ls_blockstart (d_ls t) ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 ->
  ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t).
Proof.
  intros g wrap slid Ins toks t u D E1 E2 E3 Eb.
  assert (La : ls_lookahead (d_ls u) = 0) by (apply (bnd_la0 _ _ _ _ _ _ D); lia).
  split; lia.
Qed.

(* ========================================================================== *)
(** ** 2. SF0                                                                   *)
(* ========================================================================== *)

Lemma busy_S : busy_avo m2_inv.
Proof.
  intros wbits t fed [_ Hc] Hf Hi Hg.
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct I as (A1 & _). destruct (Z.eqb wbits 31); [exact (False_ind _ (Hg A1)) | exact (False_ind _ (Hi A1))].
  - destruct O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13).
    exact O12.
  - destruct C as (hdr & its & evf & C1 & C2 & _). exact (False_ind _ (Hf C2)).
  - destruct F as (_ & _ & _ & F4 & _). exact (False_ind _ (Hf F4)).
  - destruct D as [D1 _]. exact (False_ind _ (Hf D1)).
Qed.

Lemma exit_S : forall wbits t fed lv sg, m2_inv wbits t fed -> m3_side t -> 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  params_case lv sg t ->
  m2_inv wbits (params_set lv sg t) fed \/ m3_fresh wbits (params_set lv sg t) fed
  \/ m3_bndm wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg Hi Hs Hlv Hsg Hpc.
  pose proof Hi as [Hw Hc].
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - right; left. apply fresh_params. exact (fresh_of_m1_init wbits t fed I Rm0).
  - pose proof O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & _).
    destruct O10 as (G & Lt & St & Y).
    assert (Route : ~ (1 <= lv /\ m1_strat_ok sg) -> m3_bndm wbits (params_set lv sg t) fed).
    { intros Hn. destruct Hpc as [[(Es & Ef) | Elf] | (Ein & Eb)].
      - exfalso. apply Hn. split; [|rewrite Es; exact St].
        destruct (Z.eq_dec lv 0) as [E0|E0]; [|lia]. exfalso. subst lv.
        destruct (cfg_func_lz _ Lt) as [Fo|Fo]; rewrite Fo in Ef; vm_compute in Ef; discriminate Ef.
      - exfalso. exact (Rlf O2 Elf).
      - apply bndm_params; [exact (m3_bnd_of_m2_open wbits t fed O Ein Eb Rt)|].
        apply (matches_lz t Hs). lia. }
    destruct (Z.eq_dec lv 0) as [L0|L0]; [right; right; apply Route; intros (X & _); lia|].
    destruct (Z.eq_dec sg Z_HUFFMAN_ONLY) as [S2|S2].
    { right; right; apply Route. intros (_ & X). unfold m1_strat_ok, Z_FILTERED, Z_FIXED, Z_HUFFMAN_ONLY in *. lia. }
    destruct (Z.eq_dec sg Z_RLE) as [S3|S3].
    { right; right; apply Route. intros (_ & X). unfold m1_strat_ok, Z_FILTERED, Z_FIXED, Z_RLE in *. lia. }
    left. assert (Hsk : m1_strat_ok sg) by (unfold m1_strat_ok, Z_FILTERED, Z_FIXED, Z_HUFFMAN_ONLY, Z_RLE in *; lia).
    exact (proj1 (pk_sf0 wbits t fed lv sg (conj Hi (conj Rlf (conj Rpl (conj Rml Hfin)))) ltac:(lia) Hsk Hpc)).
  - left. split; [exact Hw|]. right; right; left. exact (closing_params wbits t fed lv sg C).
  - left. split; [exact Hw|]. right; right; right; left. exact (fin_params wbits t fed lv sg F).
  - left. split; [exact Hw|]. right; right; right; right. exact (dead_params wbits t fed lv sg D).
Qed.

Lemma bnd_S : forall wbits t fed lv sg, m2_inv wbits t fed -> m3_side t -> params_case lv sg t ->
  pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)).
Proof.
  intros wbits t fed lv sg [Hw Hc] Hs Hpc.
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct Hpc as [[Hsame | _] | _]; [left; exact Hsame | right; exact (fresh_bnd _ _ _ (fresh_of_m1_init _ _ _ I Rm0)) |
      right; exact (fresh_bnd _ _ _ (fresh_of_m1_init _ _ _ I Rm0))].
  - destruct O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & [O8a O8b] & _).
    destruct Hpc as [[Hsame | Elf] | (Ein & Eb)]; [left; exact Hsame | exfalso; exact (Rlf O2 Elf) | right].
    destruct (iv_fields t) as (I1 & I2 & I3 & _).
    exact (view_bnd _ _ _ _ _ t _ O8a I1 I2 I3 Eb).
  - exact (fin_bnd wbits t fed lv sg Hs (or_introl C) Hpc).
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_introl F)) Hpc).
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_intror D)) Hpc).
Qed.

Lemma entry_S : forall wbits t fed, (wbits = 15 \/ wbits = 31) -> (m3_fresh wbits t fed \/ m3_bndm wbits t fed) ->
  m3_side t -> cfg_S (d_cfg t) -> m2_inv wbits t fed.
Proof.
  intros wbits t fed Hw H Hs (Hl & Hst).
  destruct Hs as ((Rm0 & Rpl & Rml & Rlf & Rbs & Rins) & Hfin & (G & Y & Wb & Pb) & Hist).
  split; [exact Hw|].
  destruct H as [Fr | (B & _)].
  - left. apply (m1_init_of_fresh wbits t fed Fr); [exact (conj G (conj Hl (conj Hst Y))) | exact Wb | exact Rpl].
  - right; left. exact (m2_open_of_m3_bnd wbits t fed B Hl Hst).
Qed.

Theorem pieces_S : ClassPieces m2_inv cfg_S m1_sf0_b.
Proof.
  refine (conj (m2_start_of m1_start) (conj m2_keep_ok (conj busy_S (conj exit_S (conj bnd_S entry_S))))).
Qed.

(* ========================================================================== *)
(** ** 3. huff / rle                                                            *)
(* ========================================================================== *)

Lemma insh_view_fields : forall h t,
  ls_lookahead (d_ls (setD_ls (setL_insh h (d_ls (ins_view t))) (ins_view t))) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls (setD_ls (setL_insh h (d_ls (ins_view t))) (ins_view t))) = ls_strstart (d_ls t)
  /\ ls_blockstart (d_ls (setD_ls (setL_insh h (d_ls (ins_view t))) (ins_view t))) = ls_blockstart (d_ls t).
Proof. intros h [c st lf w ts l sm]. destruct l. exact (conj eq_refl (conj eq_refl eq_refl)). Qed.

Lemma rset_view_fields : forall h m t,
  ls_lookahead (d_ls (setD_ls (rset h m (d_ls (ins_view t))) (ins_view t))) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls (setD_ls (rset h m (d_ls (ins_view t))) (ins_view t))) = ls_strstart (d_ls t)
  /\ ls_blockstart (d_ls (setD_ls (rset h m (d_ls (ins_view t))) (ins_view t))) = ls_blockstart (d_ls t).
Proof. intros h m [c st lf w ts l sm]. destruct l. exact (conj eq_refl (conj eq_refl eq_refl)). Qed.

Section HR.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Hypothesis HX : X = Z_HUFFMAN_ONLY \/ X = Z_RLE.
(** The class state's facts M3 reads: room, and DsInv at a view that moves none of lookahead / strstart /
    block_start. *)
Hypothesis C_avo : forall g wrap slid Ins toks t, CSt g wrap slid Ins toks t -> 0 <= zs_availout (d_strm t).
Hypothesis C_view : forall g wrap slid Ins toks t, CSt g wrap slid Ins toks t -> exists u,
  DsInv g wrap slid Ins toks u /\ ls_lookahead (d_ls u) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls u) = ls_strstart (d_ls t) /\ ls_blockstart (d_ls u) = ls_blockstart (d_ls t).
(**        's first direction and keep in class, and my converse. *)
Hypothesis C_first : forall wbits t fed, m2_open_x CSt X wbits t fed -> zs_in (d_strm t) = [] ->
  ls_strstart (d_ls t) - ls_blockstart (d_ls t) + ls_lookahead (d_ls t) = 0 -> m3_rt t -> m3_bnd wbits t fed.
Hypothesis C_params : forall wbits t fed lv, m2_open_x CSt X wbits t fed -> 1 <= lv <= 9 ->
  m2_open_x CSt X wbits (params_set lv X t) fed.
Hypothesis C_conv : forall wbits t fed, m3_bnd wbits t fed -> 1 <= dg_level (d_cfg t) <= 9 -> dg_strategy (d_cfg t) = X ->
  m2_open_x CSt X wbits t fed.

Definition cfg_X (g : DeflGeom) : Prop := 1 <= dg_level g <= 9 /\ dg_strategy g = X.

Lemma busy_X : busy_avo (m2_inv_x CSt X).
Proof.
  intros wbits t fed [_ Hc] Hf Hi Hg.
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct I as (A1 & _). destruct (Z.eqb wbits 31); [exact (False_ind _ (Hg A1)) | exact (False_ind _ (Hi A1))].
  - destruct O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _).
    exact (C_avo _ _ _ _ _ _ O8).
  - destruct C as (hdr & its & evf & C1 & C2 & _). exact (False_ind _ (Hf C2)).
  - destruct F as (_ & _ & _ & F4 & _). exact (False_ind _ (Hf F4)).
  - destruct D as [D1 _]. exact (False_ind _ (Hf D1)).
Qed.

Lemma exit_X : forall wbits t fed lv sg, m2_inv_x CSt X wbits t fed -> m3_side t -> 0 <= lv <= 9 ->
  0 <= sg <= Z_FIXED -> params_case lv sg t ->
  m2_inv_x CSt X wbits (params_set lv sg t) fed \/ m3_fresh wbits (params_set lv sg t) fed
  \/ m3_bndm wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg Hi Hs Hlv Hsg Hpc.
  pose proof Hi as [Hw Hc].
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - right; left. apply fresh_params. exact (fresh_of_m1_init_k X wbits t fed I Rm0).
  - pose proof O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & _).
    destruct O10 as (G & Lt & St & Y).
    destruct (Z.eq_dec lv 0) as [L0|L0]; [|destruct (Z.eq_dec sg X) as [SX|SX]].
    2:{ left. split; [exact Hw|]. right; left. subst sg. apply C_params; [exact O | lia]. }
    all: right; right.
    all: destruct Hpc as [[(Es & Ef) | Elf] | (Ein & Eb)];
      [ exfalso | exfalso; exact (Rlf O2 Elf)
      | apply bndm_params; [exact (C_first wbits t fed O Ein Eb Rt) | apply (matches_lz t Hs); lia] ].
    + subst lv. destruct (cfg_func_lz _ Lt) as [Fo|Fo]; rewrite Fo in Ef; vm_compute in Ef; discriminate Ef.
    + apply SX. rewrite Es. exact St.
  - left. split; [exact Hw|]. right; right; left. exact (closing_params wbits t fed lv sg C).
  - left. split; [exact Hw|]. right; right; right; left. exact (fin_params wbits t fed lv sg F).
  - left. split; [exact Hw|]. right; right; right; right. exact (dead_params wbits t fed lv sg D).
Qed.

Lemma bnd_X : forall wbits t fed lv sg, m2_inv_x CSt X wbits t fed -> m3_side t -> params_case lv sg t ->
  pc_same lv sg t \/ (ls_lookahead (d_ls t) = 0 /\ ls_strstart (d_ls t) = ls_blockstart (d_ls t)).
Proof.
  intros wbits t fed lv sg [Hw Hc] Hs Hpc.
  pose proof Hs as (Rt & Hfin & Hcf & Hist). pose proof Rt as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct Hc as [I | [O | [C | [F | D]]]].
  - destruct Hpc as [[Hsame | _] | _];
      [left; exact Hsame | right; exact (fresh_bnd _ _ _ (fresh_of_m1_init_k _ _ _ _ I Rm0)) |
       right; exact (fresh_bnd _ _ _ (fresh_of_m1_init_k _ _ _ _ I Rm0))].
  - destruct O as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _).
    destruct Hpc as [[Hsame | Elf] | (Ein & Eb)]; [left; exact Hsame | exfalso; exact (Rlf O2 Elf) | right].
    destruct (C_view _ _ _ _ _ _ O8) as (u & Du & E1 & E2 & E3).
    exact (view_bnd _ _ _ _ _ t u Du E1 E2 E3 Eb).
  - exact (fin_bnd wbits t fed lv sg Hs (or_introl C) Hpc).
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_introl F)) Hpc).
  - exact (fin_bnd wbits t fed lv sg Hs (or_intror (or_intror D)) Hpc).
Qed.

Lemma entry_X : forall wbits t fed, (wbits = 15 \/ wbits = 31) -> (m3_fresh wbits t fed \/ m3_bndm wbits t fed) ->
  m3_side t -> cfg_X (d_cfg t) -> m2_inv_x CSt X wbits t fed.
Proof.
  intros wbits t fed Hw H Hs (Hl & Hst).
  destruct Hs as ((Rm0 & Rpl & Rml & Rlf & Rbs & Rins) & Hfin & (G & Y & Wb & Pb) & Hist).
  split; [exact Hw|].
  destruct H as [Fr | (B & _)].
  - left. apply (m1_init_k_of_fresh X wbits t fed Fr); [exact (conj G (conj Hl (conj Hst Y))) | exact HX | exact Wb
      | exact Rpl].
  - right; left. exact (C_conv wbits t fed B Hl Hst).
Qed.

End HR.

Lemma hst_view : forall g wrap slid Ins toks t, HSt g wrap slid Ins toks t -> exists u,
  DsInv g wrap slid Ins toks u /\ ls_lookahead (d_ls u) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls u) = ls_strstart (d_ls t) /\ ls_blockstart (d_ls u) = ls_blockstart (d_ls t).
Proof.
  intros g wrap slid Ins toks t ([[h D] _] & _).
  exists (setD_ls (setL_insh h (d_ls (ins_view t))) (ins_view t)).
  destruct (insh_view_fields h t) as (E1 & E2 & E3). exact (conj D (conj E1 (conj E2 E3))).
Qed.

Lemma rst_view : forall g wrap slid Ins toks t, RSt g wrap slid Ins toks t -> exists u,
  DsInv g wrap slid Ins toks u /\ ls_lookahead (d_ls u) = ls_lookahead (d_ls t)
  /\ ls_strstart (d_ls u) = ls_strstart (d_ls t) /\ ls_blockstart (d_ls u) = ls_blockstart (d_ls t).
Proof.
  intros g wrap slid Ins toks t ([[h [m D]] _] & _).
  exists (setD_ls (rset h m (d_ls (ins_view t))) (ins_view t)).
  destruct (rset_view_fields h m t) as (E1 & E2 & E3). exact (conj D (conj E1 (conj E2 E3))).
Qed.

Lemma hst_avo : forall g wrap slid Ins toks t, HSt g wrap slid Ins toks t -> 0 <= zs_availout (d_strm t).
Proof. intros g wrap slid Ins toks t (_ & _ & _ & _ & A & _). exact A. Qed.

Lemma rst_avo : forall g wrap slid Ins toks t, RSt g wrap slid Ins toks t -> 0 <= zs_availout (d_strm t).
Proof. intros g wrap slid Ins toks t (_ & _ & _ & _ & A). exact A. Qed.

Theorem pieces_H : ClassPieces (m2_inv_x HSt Z_HUFFMAN_ONLY) cfg_H (m1_x_b Z_HUFFMAN_ONLY).
Proof.
  assert (HX : Z_HUFFMAN_ONLY = Z_HUFFMAN_ONLY \/ Z_HUFFMAN_ONLY = Z_RLE) by (left; reflexivity).
  refine (conj (m2_start_x HSt Z_HUFFMAN_ONLY) (conj m2_keep_h (conj (busy_X HSt Z_HUFFMAN_ONLY hst_avo)
    (conj (exit_X HSt Z_HUFFMAN_ONLY m3_bnd_of_m2_open_h m2_open_h_params)
    (conj (bnd_X HSt Z_HUFFMAN_ONLY hst_view)
          (entry_X HSt Z_HUFFMAN_ONLY HX m2_open_h_of_m3_bnd)))))).
Qed.

Theorem pieces_R : ClassPieces (m2_inv_x RSt Z_RLE) cfg_R (m1_x_b Z_RLE).
Proof.
  assert (HX : Z_RLE = Z_HUFFMAN_ONLY \/ Z_RLE = Z_RLE) by (right; reflexivity).
  refine (conj (m2_start_x RSt Z_RLE) (conj m2_keep_r (conj (busy_X RSt Z_RLE rst_avo)
    (conj (exit_X RSt Z_RLE m3_bnd_of_m2_open_r m2_open_r_params)
    (conj (bnd_X RSt Z_RLE rst_view)
          (entry_X RSt Z_RLE HX m2_open_r_of_m3_bnd)))))).
Qed.

(** J2-M3 at every configuration but level 0's pieces (pc-inflate's M2 at level 0). *)
Theorem m3_face_but_l0 : forall invL, ClassPieces invL cfg_L m1_l0_b -> M1_end -> M3_face.
Proof.
  intros invL PL He.
  exact (m3_face_all m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) invL pieces_S pieces_H pieces_R PL He).
Qed.
