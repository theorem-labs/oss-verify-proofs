(*              (Part D E1b(2),           ): DEQ_deflateInit2, for ANY strategy. The state a successful
   deflateInit2_ builds (DeflInitLib.sLM: s_setup, the four arrays, s_fin, deflateReset) from two allocation oracles
   (the walk's real contents, G0) is a twin pair: DREL, and every single-state fact DEQs r2 and r3 ask for.
   - DREL: efl's DeflateDeqHarness.sLM_rel without its Z_DEFAULT_STRATEGY (the strategy there was only for HWL's
     lz_strat; DEQs dropped lz_strat,                    ), same proof.
   - The single-state facts hold of any sLM: strstart = lookahead = high_water = block_start = pending = pending_out = 0,
     last_flush = -2, matches = 0, head cleared, the arrays' cells in range (blk_bytes / blk_ush).
   - r2 (          ): DEQs r3 (       's ZdDeqU         ): HWI left DEQs (sLM_hwi dropped), dcells and
     strstart <= high_water joined (sLM_dcells).
   - r16 rider (          ): DEQs r16 (ZdDeqU         ) appends deq_gze, vacuous here: the new state's status is
     INIT or GZIP (its gzindex is the allocation's, not equal across the two oracles).
   - The run (section Run): deflateInit2_m over hooksD with two contents oracles g1 / g2 is ZGrel's srel with
     [dinit_rel]: the same ZRet, and both runs give a state (DEQs, the g2 state first: srep_def's order, the G0 side
     against the walk's twin, for zliftD_G_srel with g1 the walk's garb) or both give none. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflInitLib DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflateDeqHarness.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD ZGrel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

Section Init.
  Variables (g0 gw gp gh gb g0' gw' gp' gh' gb' : Z -> Z).
  Variables (b0 bw bp bh bb : blk) (cs : cstrm) (wrp wb9 meml lv strat method : Z).

  #[local] Abbreviation S1 := (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).
  #[local] Abbreviation S2 := (sLM g0' gw' gp' gh' gb' b0 bw bp bh bb cs wrp wb9 meml lv strat method).

  (** efl's sLM_rel, first half, at any strategy *)
  Lemma sLM_drel_any : 0 <= wrp <= 2 -> DREL S1 S2.
  Proof.
    intros Hw. iwred6.
    assert (LH1 : arr_len (blk_ush gh (Z.shiftl 1 (meml + 7))) = Z.shiftl 1 (meml + 7)) by apply len_blk_ush.
    assert (LH2 : arr_len (blk_ush gh' (Z.shiftl 1 (meml + 7))) = Z.shiftl 1 (meml + 7)) by apply len_blk_ush.
    unfold DREL, DRELh, dcoreq. dproj_cbn. split; [reflexivity|].
    split; [intros [A|A]; exfalso; lia|]. split; [intros A; exfalso; lia|].
    split.
    { rewrite ?arr_len_set, ?arr_len_fill, ?arr_len_set, ?len_blk_bytes, ?len_blk_ush, ?len_u16_of, ?len_s32_of, ?len_u8_of. repeat split; reflexivity. }
    split; [intros i Hi; rewrite (clear_cells _ _ i LH1 Hi), (clear_cells _ _ i LH2 Hi); reflexivity|].
    split; [apply agree_nil; lia|]. split; [apply agree_nil; lia|]. split; [apply agree_nil; lia|].
    split.
    { apply agree_set; [| rewrite !arr_len_fill, !len_u16_of; reflexivity].
      apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold L_CODES, LITERALS, LENGTH_CODES; lia | rewrite len_u16_of; unfold L_CODES, LITERALS, LENGTH_CODES; lia]. }
    split; [apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold D_CODES; lia | rewrite len_u16_of; unfold D_CODES; lia]|].
    split; [apply agree_fill0; [rewrite !len_u16_of; reflexivity | unfold BL_CODES; lia | rewrite len_u16_of; unfold BL_CODES; lia]|].
    intros _. exists (fun _ => False). split; [apply hc_inv_empty; intros h Hh; apply (clear_cells _ _ h LH1 Hh) | intros p []].
  Qed.

  (** the scalars every single-state fact reads *)
  Lemma sLM_scalars :
    ds_strstart S1 = 0 /\ ds_lookahead S1 = 0 /\ ds_high_water S1 = 0 /\ ds_block_start S1 = 0
    /\ ds_pending S1 = 0 /\ ds_pending_out S1 = 0 /\ ds_last_flush S1 = -2 /\ ds_matches S1 = 0.
  Proof.
    pose proof (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as
      (SS & LA & _ & BS & HW & _ & _ & _ & _ & _ & _ & MA & _ & _ & _ & PE & PO & LF & _).
    repeat split; assumption.
  Qed.

  (** DEQs r3's cell ranges: window / prev from the grants' bytes, head cleared *)
  Lemma sLM_dcells : dcells S1.
  Proof.
    pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as (EW & EH & _).
    pose proof (arrs_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH).
    assert (LH1 : arr_len (blk_ush gh (Z.shiftl 1 (meml + 7))) = Z.shiftl 1 (meml + 7)) by apply len_blk_ush.
    unfold dcells. rewrite EW, EH, AW, AP, AH.
    split; [intros i Hi; unfold blk_bytes; rewrite arr_get_init; apply init_u8_range|].
    split; [intros i Hi; unfold blk_ush; rewrite arr_get_init; apply init_u16_range|].
    intros i Hi. rewrite (clear_cells _ _ i LH1 Hi). lia.
  Qed.

  Lemma sLM_hz : HZ S1 S2.
  Proof.
    unfold HZ. intros _ _. destruct sLM_scalars as (SS & _ & _ & _ & _ & _ & _ & MA). rewrite SS, MA.
    exists (fun _ => False). split; [| intros p []].
    apply hc_inv_empty. intros h Hh.
    pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as (_ & HS & _).
    pose proof (arrs_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD).
    assert (LH1 : arr_len (blk_ush gh (Z.shiftl 1 (meml + 7))) = Z.shiftl 1 (meml + 7)) by apply len_blk_ush.
    rewrite HD. rewrite HS in Hh. apply (clear_cells _ _ h LH1 Hh).
  Qed.

  (* zlib 1.4 (                 , the HZ restatement): the pair ZdHzNewU.HZ14 of the new state: the head is
     cleared, no slide is pending, nothing is buffered *)
  Lemma sLM_hz14 : HZ14 S1 S2.
  Proof.
    destruct sLM_scalars as (SS & LA & _ & _ & _ & _ & _ & MA).
    apply HZ14_empty0; [exact MA | | exact LA]. intros h Hh.
    pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as (_ & HS & _).
    pose proof (arrs_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD).
    assert (LH1 : arr_len (blk_ush gh (Z.shiftl 1 (meml + 7))) = Z.shiftl 1 (meml + 7)) by apply len_blk_ush.
    rewrite HD. rewrite HS in Hh. apply (clear_cells _ _ h LH1 Hh).
  Qed.

  (** DEQs r3 (ZdDeqU 5a4fbc8d) of the pair *)
  Theorem sLM_deqs : 0 <= wrp <= 2 -> DEQs S1 S2.
  Proof.
    intros Hw. destruct sLM_scalars as (SS & LA & HW & BS & PE & PO & LF & MA).
    unfold DEQs. split; [exact (sLM_drel_any Hw)|]. split; [exact sLM_hz14|].
    split; [rewrite PO; intros _; reflexivity|]. split; [rewrite BS, SS; lia|]. split; [rewrite LA; lia|].
    split; [exact sLM_dcells|]. split; [rewrite SS, HW; lia|].
    (* r16 (E15 M3): deq_gze holds vacuously: deflateInit2_ leaves gzindex unset, but the status is INIT or GZIP *)
    intros GS. exfalso. revert GS. iwred6. dproj_cbn.
    unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
  Qed.
End Init.

(** the run's relation: the same ZRet; a state on both sides (g2's first) or on neither *)
Definition dinit_rel (r1 r2 : option deflate_state * ZRet) : Prop :=
  snd r2 = snd r1
  /\ match fst r1, fst r2 with Some s1, Some s2 => DEQs s2 s1 | None, None => True | _, _ => False end.

(** srel_zalloc_hooksD_g's relation, as cases *)
Lemma grant_cases : forall (G1 G2 : Z -> Z -> Z) (r1 r2 : option (blk * (Z -> Z))),
  match r1, r2 with
  | Some (b1, h1), Some (b2, h2) => b2 = b1 /\ exists i, h1 = G1 i /\ h2 = G2 i
  | None, None => True
  | _, _ => False
  end ->
  (exists b i, r1 = Some (b, G1 i) /\ r2 = Some (b, G2 i)) \/ (r1 = None /\ r2 = None).
Proof.
  intros G1 G2 [[b1 h1]|] [[b2 h2]|] H; try contradiction.
  - destruct H as [-> (i & -> & ->)]. left. exists b1, i. split; reflexivity.
  - right. split; reflexivity.
Qed.

(** the blocks the grants leave in deflateInit2's state *)
Lemma s5_W : forall s rw rp rh rb ml, ds_window_blk (s_pb (s_lbs (s_hd (s_prv (s_win s rw) rp) rh) ml) rb) = option_map fst rw.
Proof. intros s [[]|] [[]|] [[]|] [[]|] ml; reflexivity. Qed.
Lemma s5_P : forall s rw rp rh rb ml, ds_prev_blk (s_pb (s_lbs (s_hd (s_prv (s_win s rw) rp) rh) ml) rb) = option_map fst rp.
Proof. intros s [[]|] [[]|] [[]|] [[]|] ml; reflexivity. Qed.
Lemma s5_H : forall s rw rp rh rb ml, ds_head_blk (s_pb (s_lbs (s_hd (s_prv (s_win s rw) rp) rh) ml) rb) = option_map fst rh.
Proof. intros s [[]|] [[]|] [[]|] [[]|] ml; reflexivity. Qed.
Lemma s5_B : forall s rw rp rh rb ml,
  ds_pending_buf_blk (s_pb (s_lbs (s_hd (s_prv (s_win s rw) rp) rh) ml) rb) = option_map fst rb.
Proof. intros s [[]|] [[]|] [[]|] [[]|] ml; reflexivity. Qed.
(** the sizes the next zalloc asks for do not read the grants *)
Lemma s_win_w : forall s rw, ds_w_size (s_win s rw) = ds_w_size s.
Proof. intros s [[]|]; reflexivity. Qed.
Lemma s_prv_hash : forall s rw rp, ds_hash_size (s_prv (s_win s rw) rp) = ds_hash_size s.
Proof. intros s [[]|] [[]|]; reflexivity. Qed.
Lemma s_lbs_lbs : forall s ml, ds_lit_bufsize (s_lbs s ml) = Z.shiftl 1 (ml + 6).
Proof. reflexivity. Qed.

Section Run.
  Variables (req g1 g2 : Z -> Z -> Z).

  Lemma try_free_srel : forall b,
    ModelRel.srel eq (try_free (ZHooksD.hooksD req g1) b) (try_free (ZHooksD.hooksD req g2) b).
  Proof. intros [b|]; [apply ZGrel.srel_zfree_hooksD | apply ModelRel.srel_ret; reflexivity]. Qed.

  Lemma dend_core_srel : forall s1 s2,
    ds_pending_buf_blk s2 = ds_pending_buf_blk s1 -> ds_head_blk s2 = ds_head_blk s1 -> ds_prev_blk s2 = ds_prev_blk s1 ->
    ds_window_blk s2 = ds_window_blk s1 -> ds_self_blk s2 = ds_self_blk s1 -> ds_status s2 = ds_status s1 ->
    ModelRel.srel eq (deflateEnd_core (ZHooksD.hooksD req g1) s1) (deflateEnd_core (ZHooksD.hooksD req g2) s2).
  Proof.
    intros s1 s2 E1 E2 E3 E4 E5 E6. unfold deflateEnd_core. cbv zeta. rewrite E1, E2, E3, E4, E5, E6.
    eapply ZGrel.srel_bind; [apply try_free_srel | intros _ _ _].
    eapply ZGrel.srel_bind; [apply try_free_srel | intros _ _ _].
    eapply ZGrel.srel_bind; [apply try_free_srel | intros _ _ _].
    eapply ZGrel.srel_bind; [apply try_free_srel | intros _ _ _].
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zfree_hooksD | intros _ _ _].
    apply ModelRel.srel_ret. reflexivity.
  Qed.

  (** DEQ_deflateInit2: any arguments, any strategy *)
  Theorem DEQ_deflateInit2 : forall zc level method windowBits memLevel strategy,
    ModelRel.srel dinit_rel
      (deflateInit2_m (ZHooksD.hooksD req g1) zc level method windowBits memLevel strategy)
      (deflateInit2_m (ZHooksD.hooksD req g2) zc level method windowBits memLevel strategy).
  Proof.
    intros zc level method windowBits memLevel strategy. unfold deflateInit2_m.
    destruct (di_bad level method windowBits memLevel strategy).
    { apply ModelRel.srel_ret. split; [reflexivity | exact I]. }
    assert (Hw : 0 <= di_wrap windowBits <= 2) by (unfold di_wrap; destruct (windowBits <? 0); [| destruct (15 <? windowBits)]; lia).
    unfold dinit_body.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD_g |]. intros r0 r0' H0.
    destruct (grant_cases _ _ _ _ H0) as [(b0 & i0 & -> & ->) | [-> ->]].
    2: { apply ModelRel.srel_ret. split; [reflexivity | exact I]. }
    cbv beta iota. unfold dinit_k1.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD_g |]. intros rw rw' Hrw. cbv beta. unfold dinit_k2.
    rewrite !s_win_w.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD_g |]. intros rp rp' Hrp. cbv beta. unfold dinit_k3.
    rewrite !s_prv_hash.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD_g |]. intros rh rh' Hrh. cbv beta. unfold dinit_k4.
    rewrite !s_lbs_lbs.
    eapply ZGrel.srel_bind; [apply ZGrel.srel_zalloc_hooksD_g |]. intros rb rb' Hrb. cbv beta. unfold dinit_k5.
    rewrite !s5_W, !s5_P, !s5_H, !s5_B.
    destruct (grant_cases _ _ _ _ Hrw) as [(bw & iw & -> & ->) | [-> ->]];
    destruct (grant_cases _ _ _ _ Hrp) as [(bp & ip & -> & ->) | [-> ->]];
    destruct (grant_cases _ _ _ _ Hrh) as [(bh & ih & -> & ->) | [-> ->]];
    destruct (grant_cases _ _ _ _ Hrb) as [(bb & ib & -> & ->) | [-> ->]];
    cbn [option_map fst].
    (* all four granted: deflateReset of sIF is sLM on each side *)
    1: {
      pose proof (deflateReset_sIF (g1 i0) (g1 iw) (g1 ip) (g1 ih) (g1 ib) b0 bw bp bh bb (cs_init zc) (di_wrap windowBits)
        (di_wb9 windowBits) memLevel (di_level level) strategy method Hw) as E1.
      pose proof (deflateReset_sIF (g2 i0) (g2 iw) (g2 ip) (g2 ih) (g2 ib) b0 bw bp bh bb (cs_init zc) (di_wrap windowBits)
        (di_wb9 windowBits) memLevel (di_level level) strategy method Hw) as E2.
      (* (C) the setter-chain cure (                 ; the statement is untouched): the two equations are unfolded ONE
         definition at a time (sIF, then sI5, then sI1), each step fixed in the proof term by revert / intros, so the
         kernel converts one layer of setters at a time against the same layer; the one-step
         `cbv beta delta [sIF sI5 sI1] in E1, E2` left it one conversion of the folded state against the whole
         unfolded setter chain, field by field at two depths (coqtop: Qed 51.2 s; now 0.24 s) *)
      unfold sIF in E1, E2. revert E1 E2. intros E1 E2.
      unfold sI5 in E1, E2. revert E1 E2. intros E1 E2.
      unfold sI1 in E1, E2. revert E1 E2. intros E1 E2.
      rewrite E1, E2. cbv beta iota.
      apply ModelRel.srel_ret. unfold dinit_rel. cbn [fst snd]. split.
      - rewrite !strm_LM. reflexivity.
      - apply sLM_deqs. exact Hw. }
    (* a grant refused: s_fail, deflateEnd_core on the same blocks, Z_MEM_ERROR *)
    all: eapply ZGrel.srel_bind; [apply dend_core_srel; reflexivity |];
      intros _ _ _; apply ModelRel.srel_ret; split; [reflexivity | exact I].
  Qed.
End Run.
