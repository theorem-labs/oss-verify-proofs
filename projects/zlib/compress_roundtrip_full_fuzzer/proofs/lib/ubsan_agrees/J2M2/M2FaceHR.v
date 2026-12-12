(** * J2M2.M2FaceHR — M2's faces at the huff and rle classes (       ,           )

    The kit M2KitHRK instantiated twice: [CSt := HSt], [lp := dh_loop] (deflate_huff) and [CSt := RSt],
    [lp := dr_loop] (deflate_rle).  The walk hypotheses are M2HRCallH's [huff_loop_p] / [huff_loop_nf_p] and
    M2HRWalkR's [rle_loop_p] / [rle_loop_nf_p]; the frame hypotheses hold because each frame operation commutes with
    the class's view ([ins_h] / [ins_h, match_start]) and             's M2Frame / M2Side / M2Pend keep [DsInvP].
    With        's M1End: [M2_face_H] and [M2_face_R], closed.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.SwWin plain_halts.SwFill plain_halts.SwTally plain_halts.SwChain plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.ZRTreeState plain_halts.DfArm plain_halts.RtSession plain_halts.DhPre plain_halts.DhStep plain_halts.DrFill plain_halts.DrPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M1 Require M1End.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.J2M2.M2Pend ubsan_agrees.J2M2.M2Frame plain_halts.J2M2.M2Side plain_halts.J2M2.M2Small plain_halts.J2M2.M2HRFill plain_halts.J2M2.M2HRRun plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRCallH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2KitHR ubsan_agrees.J2M2.M2KitHRK.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. A view-commuting move keeps the parked forms *)

Lemma hp_move : forall (phi : DSt -> DSt) g wrap slid Ins toks t,
  (forall u, DsInvP g wrap slid Ins toks u -> DsInvP g wrap slid Ins toks (phi u)) ->
  (forall h, phi (setD_ls (setL_insh h (d_ls t)) t) = setD_ls (setL_insh h (d_ls (phi t))) (phi t)) ->
  DsInvHP g wrap slid Ins toks t -> DsInvHP g wrap slid Ins toks (phi t).
Proof.
  intros phi g wrap slid Ins toks t Hp Hc H.
  apply dsinvhp_iff in H. destruct H as [h H].
  apply dsinvhp_iff. exists h. rewrite <- Hc. exact (Hp _ H).
Qed.

Lemma rp_move : forall (phi : DSt -> DSt) g wrap slid Ins toks t,
  (forall u, DsInvP g wrap slid Ins toks u -> DsInvP g wrap slid Ins toks (phi u)) ->
  (forall h m, phi (setD_ls (rset h m (d_ls t)) t) = setD_ls (rset h m (d_ls (phi t))) (phi t)) ->
  DsInvRP g wrap slid Ins toks t -> DsInvRP g wrap slid Ins toks (phi t).
Proof.
  intros phi g wrap slid Ins toks t Hp Hc H.
  apply dsinvrp_iff in H. destruct H as [h [m H]].
  apply dsinvrp_iff. exists h, m. rewrite <- Hc. exact (Hp _ H).
Qed.

Lemma flush_pending_ls_eq : forall t, d_ls (flush_pending t) = d_ls t.
Proof. intros t. destruct (flush_pending_frame t) as (Els & _). exact Els. Qed.

Lemma flush_pending_cfg_eq : forall t, d_cfg (flush_pending t) = d_cfg t.
Proof. intros t. destruct (flush_pending_frame t) as (_ & Ecfg & _). exact Ecfg. Qed.

(** ** 2. The huff instance *)

Lemma dispatch_h : forall flush s, m1_cfg_x Z_HUFFMAN_ONLY (d_cfg s) ->
  dispatch flush s = match dh_loop (ds_fuel s) flush s with
                     | (Some bs, s') => (bs, s')
                     | (None, s') => ds_tail flush false false s'
                     end.
Proof.
  intros flush s (_ & Hl & Hs & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hs.
  change (Z.eqb Z_HUFFMAN_ONLY Z_HUFFMAN_ONLY) with true. cbv iota. reflexivity.
Qed.

Lemma hst_facts : forall g wrap slid Ins toks s, HSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Proof.
  intros g wrap slid Ins toks s ([HIv _] & _ & HB & HD & Ha & _).
  pose proof (dsinvh_cfg _ _ _ _ _ _ HIv) as Ec. pose proof (dsinvh_wrap _ _ _ _ _ _ HIv) as Ew.
  pose proof (dsinvh_win _ _ _ _ _ _ HIv) as HW.
  unfold ins_view in Ec, Ew, HW. cbn [d_cfg d_wrap d_ls d_strm setD_ls] in Ec, Ew, HW.
  split; [exact Ec|]. split; [exact Ew|]. split; [exact (wininv_unins _ _ _ _ 0 HW)|].
  split; [exact HD|]. split; [exact HB | exact Ha].
Qed.

Lemma hst_brk : forall g wrap slid Ins toks s, HSt g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  DsInv g wrap slid Ins toks (ins_view s).
Proof.
  intros g wrap slid Ins toks s ([HIv _] & _) Hla.
  apply (dsinv_of_dsinvh_short _ _ _ _ _ _ HIv).
  unfold ins_view. cbn [d_ls setD_ls ls_lookahead setL_insert]. rewrite Hla. unfold MIN_MATCH. lia.
Qed.

(* D3 (a) (mmap-port): the kit's H_mk at the empty queue; the literals-only queue is Forall_nil *)
Lemma hst_mk : forall g wrap slid Ins s, DsInvP g wrap slid Ins [] s -> ls_insert (d_ls s) = 0 ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) [] ->
  HSt g wrap slid Ins [] s.
Proof.
  intros g wrap slid Ins s [HI HP] E0 HB HD Ha Hw.
  split; [split; [exact (dsinvh_of_dsinv _ _ _ _ _ _ HI) | exact HP]|].
  split; [exact (ins_ok_ins0 s E0)|].
  split; [exact HB|]. split; [exact HD|]. split; [exact Ha|].
  split; [intros N; exfalso; exact (N E0)|]. split; [exact Hw | constructor].
Qed.

Lemma hst_ncr : forall g wrap slid Ins toks t extra ao, HSt g wrap slid Ins toks t ->
  Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  HSt g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao (HP & Hsm & HB & HD & Ha & Hl0) Hex Hao.
  split.
  { apply (hp_move (fun u => next_call_rt u (zs_in (d_strm u) ++ extra) ao)).
    - intros u Hu. exact (dsinvP_ncr _ _ _ _ _ u extra ao Hu Hex).
    - intros h. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|]. split; [exact Hao | exact Hl0].
Qed.

Lemma hst_lf : forall g wrap slid Ins toks t f, HSt g wrap slid Ins toks t ->
  HSt g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f (HP & Hsm & HB & HD & Ha & Hl0).
  split.
  { apply (hp_move (setD_lastflush f)).
    - intros u Hu. exact (dsinvP_lastflush _ _ _ _ _ u f Hu).
    - intros h. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|]. split; [exact Ha | exact Hl0].
Qed.

Lemma hst_fp : forall g wrap slid Ins toks t, HSt g wrap slid Ins toks t ->
  HSt g wrap slid Ins toks (flush_pending t).
Proof.
  intros g wrap slid Ins toks t (HP & Hsm & HB & HD & Ha & Hl0).
  split.
  { apply (hp_move flush_pending).
    - intros u Hu. exact (dsinvP_flush_pending _ _ _ _ _ u Hu).
    - intros h. rewrite flush_pending_setls, flush_pending_ls_eq. reflexivity.
    - exact HP. }
  unfold ins_ok, BsFloor in *. rewrite flush_pending_ls_eq.
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|].
  split; [exact (flush_pending_avo_nonneg _ Ha) | exact Hl0].
Qed.

Lemma hst_bw : forall g wrap slid Ins toks t b, HSt g wrap slid Ins toks t ->
  HSt g wrap slid Ins toks (setD_ts (set_bw b (d_ts t)) t).
Proof.
  intros g wrap slid Ins toks t b (HP & Hsm & HB & HD & Ha & Hl0).
  split.
  { apply (hp_move (fun u => setD_ts (set_bw b (d_ts u)) u)).
    - intros u Hu. exact (dsinvP_set_bw _ _ _ _ _ u b Hu).
    - intros h. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|]. split; [exact Ha | exact Hl0].
Qed.


Theorem m2_keep_h : M2_keep_x HSt Z_HUFFMAN_ONLY.
Proof.
  exact (m2_keep_x HSt Z_HUFFMAN_ONLY dh_loop dispatch_h
           (fun g wrap slid Ins toks s f Hg Hlv HS Hf => huff_loop_p g _ _ wrap slid Ins toks s f Hg HS Hf)
           (fun g wrap slid Ins toks s Hg Hlv HS => huff_loop_nf_p g _ _ wrap slid Ins toks s Hg HS)
           hst_facts hst_brk hst_mk hst_ncr hst_lf hst_fp hst_bw hst_win).
Qed.

Theorem m2_face_h : M2_face_H.
Proof. exact (m2_face_x_of HSt Z_HUFFMAN_ONLY (m2_start_x HSt Z_HUFFMAN_ONLY) m2_keep_h M1End.m1_end). Qed.

(** ** 3. The rle instance *)

Lemma dispatch_r : forall flush s, m1_cfg_x Z_RLE (d_cfg s) ->
  dispatch flush s = match dr_loop (ds_fuel s) flush s with
                     | (Some bs, s') => (bs, s')
                     | (None, s') => ds_tail flush false false s'
                     end.
Proof.
  intros flush s (_ & Hl & Hs & _). unfold dispatch. cbv zeta.
  rewrite (proj2 (Z.eqb_neq (dg_level (d_cfg s)) 0) ltac:(lia)), Hs.
  change (Z.eqb Z_RLE Z_HUFFMAN_ONLY) with false. change (Z.eqb Z_RLE Z_RLE) with true. cbv iota. reflexivity.
Qed.

Lemma rst_facts : forall g wrap slid Ins toks s, RSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Proof.
  intros g wrap slid Ins toks s ([HIv _] & _ & HB & HD & Ha & _).
  pose proof (dsinvr_cfg _ _ _ _ _ _ HIv) as Ec. pose proof (dsinvr_wrap _ _ _ _ _ _ HIv) as Ew.
  pose proof (dsinvr_win _ _ _ _ _ _ HIv) as HW.
  unfold ins_view in Ec, Ew, HW. cbn [d_cfg d_wrap d_ls d_strm setD_ls] in Ec, Ew, HW.
  split; [exact Ec|]. split; [exact Ew|]. split; [exact (wininv_unins _ _ _ _ 0 HW)|].
  split; [exact HD|]. split; [exact HB | exact Ha].
Qed.

Lemma rst_brk : forall g wrap slid Ins toks s, RSt g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  DsInv g wrap slid Ins toks (ins_view s).
Proof.
  intros g wrap slid Ins toks s ([HIv _] & _ & _ & HD & _) Hla.
  apply (dsinv_of_dsinvr_short _ _ _ _ _ _ HIv).
  - unfold ins_view. cbn [d_ls setD_ls ls_lookahead setL_insert]. rewrite Hla. unfold MIN_MATCH. lia.
  - unfold ins_view. cbn [d_ls setD_ls ls_matchlen setL_insert]. exact (dfside_ml _ HD).
Qed.

(* D3 (a) (mmap-port): the kit's H_mk at the empty queue *)
Lemma rst_mk : forall g wrap slid Ins s, DsInvP g wrap slid Ins [] s -> ls_insert (d_ls s) = 0 ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) [] ->
  RSt g wrap slid Ins [] s.
Proof.
  intros g wrap slid Ins s [HI HP] E0 HB HD Ha Hw.
  split; [split; [exact (dsinvr_of_dsinv _ _ _ _ _ _ HI) | exact HP]|].
  split; [exact (ins_ok_ins0 s E0)|].
  split; [exact HB|]. split; [exact HD|]. split; [exact Ha | exact Hw].
Qed.

Lemma rst_ncr : forall g wrap slid Ins toks t extra ao, RSt g wrap slid Ins toks t ->
  Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  RSt g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Proof.
  intros g wrap slid Ins toks t extra ao (HP & Hsm & HB & HD & Ha & Hw) Hex Hao.
  split.
  { apply (rp_move (fun u => next_call_rt u (zs_in (d_strm u) ++ extra) ao)).
    - intros u Hu. exact (dsinvP_ncr _ _ _ _ _ u extra ao Hu Hex).
    - intros h m. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|]. split; [exact Hao | exact Hw].
Qed.

Lemma rst_lf : forall g wrap slid Ins toks t f, RSt g wrap slid Ins toks t ->
  RSt g wrap slid Ins toks (setD_lastflush f t).
Proof.
  intros g wrap slid Ins toks t f (HP & Hsm & HB & HD & Ha).
  split.
  { apply (rp_move (setD_lastflush f)).
    - intros u Hu. exact (dsinvP_lastflush _ _ _ _ _ u f Hu).
    - intros h m. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD | exact Ha].
Qed.

Lemma rst_fp : forall g wrap slid Ins toks t, RSt g wrap slid Ins toks t ->
  RSt g wrap slid Ins toks (flush_pending t).
Proof.
  intros g wrap slid Ins toks t (HP & Hsm & HB & HD & Ha & Hw).
  split.
  { apply (rp_move flush_pending).
    - intros u Hu. exact (dsinvP_flush_pending _ _ _ _ _ u Hu).
    - intros h m. rewrite flush_pending_setls, flush_pending_ls_eq. reflexivity.
    - exact HP. }
  unfold ins_ok, BsFloor in *. rewrite flush_pending_ls_eq.
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD|].
  split; [exact (flush_pending_avo_nonneg _ Ha) | exact Hw].
Qed.

Lemma rst_bw : forall g wrap slid Ins toks t b, RSt g wrap slid Ins toks t ->
  RSt g wrap slid Ins toks (setD_ts (set_bw b (d_ts t)) t).
Proof.
  intros g wrap slid Ins toks t b (HP & Hsm & HB & HD & Ha).
  split.
  { apply (rp_move (fun u => setD_ts (set_bw b (d_ts u)) u)).
    - intros u Hu. exact (dsinvP_set_bw _ _ _ _ _ u b Hu).
    - intros h m. reflexivity.
    - exact HP. }
  split; [exact Hsm|]. split; [exact HB|]. split; [exact HD | exact Ha].
Qed.


Theorem m2_keep_r : M2_keep_x RSt Z_RLE.
Proof.
  exact (m2_keep_x RSt Z_RLE dr_loop dispatch_r
           (fun g wrap slid Ins toks s f Hg Hlv HS Hf => rle_loop_p g _ _ wrap slid Ins toks s f Hg Hlv HS Hf)
           (fun g wrap slid Ins toks s Hg Hlv HS => rle_loop_nf_p g _ _ wrap slid Ins toks s Hg Hlv HS)
           rst_facts rst_brk rst_mk rst_ncr rst_lf rst_fp rst_bw rst_win).
Qed.

Theorem m2_face_r : M2_face_R.
Proof. exact (m2_face_x_of RSt Z_RLE (m2_start_x RSt Z_RLE) m2_keep_r M1End.m1_end). Qed.
