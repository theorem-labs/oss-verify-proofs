(** * ZL2.D4cHR —        D4c at the Huffman-only and RLE classes: a marker step ends on a J1 flush point.

    OWNER: g-residue (          ;           s3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Over        's class kit (J2M2/M2KitHRK: a class state [CSt], a loop [lp], and the frame hypotheses), stated in
    a section with the kit's own hypotheses so that the two instances are the ones M2FaceHR builds:
    - [marker_call_break_x]: one marker call from the kit's open state that leaves room ends with the marker as the
      last item, the writer drained and every byte fed in a block, so D4cChain gives J1's flush point;
    - [marker_call_full_x]: a marker call that fills the room leaves last_flush at -1;
    - [marker_step_x]: a whole harness marker step ([D4cJ1.MStep]) from the open state ends in the open state on a
      J1FlushPoint1 (erratum 1), and at sync / full on the frozen J1FlushPoint.
    [marker_step_h] / [marker_step_r] instantiate it with M2FaceHR's arguments for deflate_huff / deflate_rle. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTailS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Calls M1Run M1Entry M1Init M1Hdr M1Keep M1Keep3
  M1Start M1ClsHR M1Kit M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Small M2CallS M2Keep M2Close
  M2HRFill M2HRTail M2HRRun M2HRWalkH M2HRWalkR M2KitHR M2KitHRK M2FaceHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require M2HRCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark D4cCall D4cJ1 D4cChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame J1FrameE1.
(* J1FrameE2 (pc-inflate         ;           s4): the break's flush point is J1FlushPoint2 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1FrameE2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section KitD.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable lp : nat -> Z -> DSt -> option BlockState * DSt.

Hypothesis H_disp : forall flush s, m1_cfg_x X (d_cfg s) ->
  dispatch flush s = match lp (ds_fuel s) flush s with
                     | (Some bs, s') => (bs, s')
                     | (None, s') => ds_tail flush false false s'
                     end.
(* D3 (a) (mmap-port): M2KitHRK's H_loop takes the class configuration's level, and the break's strstart *)
Hypothesis H_loop : forall g wrap slid Ins toks s f, GeomOk2 g (dg_w_bits g) (dg_hash_bits g) -> 0 < dg_level g ->
  CSt g wrap slid Ins toks s ->
  f <> Z_NO_FLUSH ->
  exists ob s' evs slid' Ins' toks',
    lp (ds_fuel s) f s = (ob, s')
    /\ CSt g wrap slid' Ins' toks' s' /\ WRun g wrap slid s evs slid' s'
    /\ d_cfg s' = d_cfg s /\ d_wrap s' = d_wrap s /\ d_status s' = d_status s
    /\ ((ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
         /\ ls_strstart (d_ls s') < 2 * dg_w_size g)
        \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0)).
Hypothesis H_facts : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  d_cfg s = g /\ d_wrap s = wrap /\ WinInv g slid (d_ls s) (d_strm s) /\ DfSide (d_ls s) /\ BsFloor g s
  /\ 0 <= zs_availout (d_strm s).
Hypothesis H_brk : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s -> ls_lookahead (d_ls s) = 0 ->
  DsInv g wrap slid Ins toks (ins_view s).
(* D1b (mmap-port): M2KitHRK's H_mk takes D2's window clause on the queue, and the kit reads H_win *)
(* D3 (a) (mmap-port): M2KitHRK's H_mk is read at the empty queue only (huff's class state carries its literals-only queue) *)
Hypothesis H_mk : forall g wrap slid Ins s, DsInvP g wrap slid Ins [] s -> ls_insert (d_ls s) = 0 ->
  BsFloor g s -> DfSide (d_ls s) -> 0 <= zs_availout (d_strm s) -> Forall (WinOkTok (dg_max_dist g)) [] ->
  CSt g wrap slid Ins [] s.
Hypothesis H_ncr : forall g wrap slid Ins toks t extra ao, CSt g wrap slid Ins toks t ->
  Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  CSt g wrap slid Ins toks (next_call_rt t (zs_in (d_strm t) ++ extra) ao).
Hypothesis H_lf : forall g wrap slid Ins toks t f, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_lastflush f t).
Hypothesis H_fp : forall g wrap slid Ins toks t, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (flush_pending t).
Hypothesis H_bw : forall g wrap slid Ins toks t b, CSt g wrap slid Ins toks t ->
  CSt g wrap slid Ins toks (setD_ts (set_bw b (d_ts t)) t).
Hypothesis H_win : forall g wrap slid Ins toks s, CSt g wrap slid Ins toks s ->
  Forall (WinOkTok (dg_max_dist g)) toks.

Local Notation opn := (m2_open_x CSt X).
Local Notation OW := (ow CSt X).

(** ** 1. The kit's frames in witness form (its own proofs, with the witnesses named) *)

Lemma ow_ncr : forall wbits t fed hdr its slid Ins toks extra ao,
  OW wbits t fed hdr its slid Ins toks -> Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  OW wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra) hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn)
    Hex Hao.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (H_ncr _ _ _ _ _ _ _ ao HI Hex Hao)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg | exact Hsn].
Qed.

Lemma ow_lf : forall wbits t fed hdr its slid Ins toks f,
  OW wbits t fed hdr its slid Ins toks -> OW wbits (setD_lastflush f t) fed hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks f (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (H_lf _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg | exact Hsn].
Qed.

Lemma ow_fp : forall wbits t fed hdr its slid Ins toks,
  OW wbits t fed hdr its slid Ins toks -> OW wbits (flush_pending t) fed hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks Hwo.
  pose proof (ow_wf CSt X H_facts _ _ _ _ _ _ _ _ Hwo) as Hwf.
  destruct Hwo as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els, Edone; exact HT|]. split; [rewrite Ecfg; exact (H_fp _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg|].
  unfold flush_pending, tr_flush_bits. cbv zeta. destruct (Z.eqb _ 0); exact Hsn.
Qed.

(** the tail keeps the unread input (M2HRTail.ds_tail_marker_ff's frame) *)
Lemma tail_in_x : forall wbits s fed hdr its slid Ins toks f,
  OW wbits s fed hdr its slid Ins toks -> ls_lookahead (d_ls s) = 0 -> f <> Z_FINISH ->
  zs_in (d_strm (snd (ds_tail f false false s))) = zs_in (d_strm s).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hwo Hla Hf.
  pose proof Hwo as (_ & _ & _ & _ & _ & _ & _ & HI & _ & Hcfg & _).
  pose proof Hcfg as (Hg & _).
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & _ & HD & _ & Ha).
  pose proof (H_brk _ _ _ _ _ _ HI Hla) as HDv.
  pose proof HD as (Hma & _).
  destruct (ds_tail_marker_ff (d_cfg s) (dg_w_bits (d_cfg s)) (dg_hash_bits (d_cfg s)) (m1_wrap wbits) slid Ins toks s f Hg HDv Hla Hma Ha Hf)
    as (evs & bs & s'' & Etail & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hin & _).
  rewrite Etail. exact Hin.
Qed.

(** ** 2. The marker's writes keep the witnesses, with the marker last *)

Lemma marker_ow : forall wbits sb fed hdr its slid Ins f,
  OW wbits sb fed hdr its slid Ins [] -> DsInvP (d_cfg sb) (m1_wrap wbits) slid Ins [] sb ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> is_mark f ->
  exists m slid' Ins',
    OW wbits (marker_sc f sb) fed hdr (its ++ [m]) slid' Ins' []
    /\ (f = Z_PARTIAL_FLUSH -> m = SAlign) /\ (f <> Z_PARTIAL_FLUSH -> m = SStored0)
    /\ ls_lookahead (d_ls (marker_sc f sb)) = 0
    /\ ls_blockstart (d_ls (marker_sc f sb)) = ls_strstart (d_ls (marker_sc f sb))
    /\ zs_in (d_strm (marker_sc f sb)) = zs_in (d_strm sb).
Proof.
  intros wbits sb fed hdr its slid Ins f Ho HP Hla Hma Hbs Hf.
  unfold marker_sc. destruct Hf as [-> | [-> | ->]]; cbn [Z.eqb negb].
  - exists SAlign, slid, Ins.
    split; [exact (ow_align CSt X H_bw _ _ _ _ _ _ _ _ Ho)|].
    split; [intros _; reflexivity|]. split; [intros N; exfalso; apply N; reflexivity|].
    cbn [d_ls d_strm setD_ts]. split; [exact Hla|]. split; [exact Hbs | reflexivity].
  - exists SStored0, slid, Ins.
    split; [exact (ow_stored0 CSt X H_bw _ _ _ _ _ _ _ _ Ho)|].
    split; [intros E; discriminate E|]. split; [intros _; reflexivity|].
    cbn [d_ls d_strm setD_ts]. split; [exact Hla|]. split; [exact Hbs | reflexivity].
  - cbv zeta. cbn [d_ls d_cfg setD_ts].
    replace (Z.eqb (ls_lookahead (clear_hash (d_cfg sb) (d_ls sb))) 0) with true
      by (unfold clear_hash; cbn [ls_lookahead setL_head]; rewrite Hla; reflexivity).
    pose proof (ow_stored0 CSt X H_bw _ _ _ _ _ _ _ _ Ho) as Ho2.
    assert (HP2 : DsInvP (d_cfg sb) (m1_wrap wbits) slid Ins []
                    (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb)).
    { rewrite (tr_stored0_set_bw (d_ts sb)). exact (dsinvP_set_bw _ _ _ _ _ _ _ HP). }
    exists SStored0, (slid + ls_strstart (d_ls sb)), (fun _ => False).
    split; [exact (ow_full_reset CSt X H_facts H_mk _ (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb) _ _ _ _ _
                     Ho2 HP2 Hla Hma Hbs)|].
    split; [intros E; discriminate E|]. split; [intros _; reflexivity|].
    cbn [d_ls d_strm setD_ls setD_ts setL_insert setL_blockstart setL_strstart ls_lookahead ls_blockstart
         ls_strstart].
    unfold clear_hash. cbn [ls_lookahead setL_head].
    split; [exact Hla|]. split; reflexivity.
Qed.

(** ** 3. At a break: J1's flush point, from D4cChain *)

Definition XBreak (wbits : Z) (t1 : DSt) (fed : list Z) (f : Z) : Prop :=
  opn wbits t1 fed
  /\ J1FrameE2.J1FlushPoint2 (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) fed
  /\ ((f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH) ->
      J1Frame.J1FlushPoint (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) fed).

Lemma break_x : forall wbits sb fed hdr its slid Ins f,
  OW wbits sb fed hdr its slid Ins [] -> DsInvP (d_cfg sb) (m1_wrap wbits) slid Ins [] sb ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> zs_in (d_strm sb) = [] -> is_mark f ->
  zs_availout (d_strm (flush_pending (marker_sc f sb))) <> 0 ->
  XBreak wbits (flush_pending (marker_sc f sb)) fed f.
Proof.
  intros wbits sb fed hdr its slid Ins f Ho HP Hla Hma Hbs Hin Hf Hbrk.
  destruct (marker_ow wbits sb fed hdr its slid Ins f Ho HP Hla Hma Hbs Hf)
    as (m & slid' & Ins' & Hw & Hpa & Hsy & Hla' & Hbs' & Hin').
  pose proof (ow_wf CSt X H_facts _ _ _ _ _ _ _ _ Hw) as Hwf.
  destruct (fp_drained _ Hwf Hbrk) as (Hob & Hvb).
  pose proof (ow_fp _ _ _ _ _ _ _ _ Hw) as Hw1.
  set (t1 := flush_pending (marker_sc f sb)) in *.
  assert (Hin1 : zs_in (d_strm t1) = []).
  { destruct (flush_pending_frame (marker_sc f sb)) as (_ & _ & _ & _ & Ein & _). unfold t1. rewrite Ein, Hin'.
    exact Hin. }
  assert (Hm : m = SAlign \/ m = SStored0).
  { destruct (Z.eq_dec f Z_PARTIAL_FLUSH) as [E|N]; [left; exact (Hpa E) | right; exact (Hsy N)]. }
  pose proof Hw1 as (Hh & Hst & Hwr & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hsn).
  assert (Edone : zs_done (d_strm t1) = fed) by (rewrite <- Hfed, Hin1, app_nil_r; reflexivity).
  destruct (H_facts _ _ _ _ _ _ HI) as (_ & _ & HW & _).
  pose proof (wi_done _ _ _ _ HW) as Wd. pose proof (wi_bytes _ _ _ _ HW) as Wb.
  assert (Els : d_ls t1 = d_ls (marker_sc f sb)) by (unfold t1; exact (proj1 (flush_pending_frame _))).
  rewrite Els in Wd, HT. rewrite Hla' in Wd.
  rewrite Edone in Hev, HT, Wb, Wd.
  destruct (chain_j1 (d_ts t1) wbits (d_cfg t1) fed hdr its m (ts_bw (d_ts t1)) (zs_out (d_strm t1))
              (slid' + ls_blockstart (d_ls (marker_sc f sb))) Hh Hev H0 HC HT Hm Hob Hvb
              ltac:(rewrite Hbs'; lia) Wb) as (J1 & J0).
  split; [exact (opn_of_w CSt X _ _ _ _ _ _ _ _ Hw1)|].
  split; [exact J1|].
  intros Hsf. apply J0. apply Hsy. destruct Hsf as [-> | ->]; discriminate.
Qed.

(** ** 4. deflate_run, deflate_body, deflate() at a marker *)

Theorem run_break_x : forall wbits s fed hdr its slid Ins toks f c t1,
  OW wbits s fed hdr its slid Ins toks -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) <> 0 -> XBreak wbits t1 fed f.
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_fp H_bw H_win.
  intros wbits s fed hdr its slid Ins toks f c t1 Hwo Hf Hrun Hbrk.
  pose proof Hwo as (Hh & Hst & Hwr & _ & _ & _ & _ & HI & _ & Hcfg & _).
  pose proof Hcfg as (Hg & Hlv & _).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->| ->]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->| ->]]; discriminate).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite (H_disp f s Hcfg) in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH)) with true in Hrun
    by (replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0); reflexivity).
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (H_loop _ _ _ _ _ s f Hg ltac:(lia) HI Hf0) (* D3 (a) (mmap-port): the level, from m1_cfg_x *)
    as (ob & s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es' & Hend).
  rewrite Eloop in Hrun.
  pose proof (ow_after CSt X wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo HI' HR Es' Ec' Ew')
    as Hwo'.
  destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
  - cbv beta iota in Hrun.
    pose proof (tail_in_x _ _ _ _ _ _ _ _ f Hwo' Hla' Hf4) as Hin''.
    destruct (tail_ow_mk CSt X H_facts H_brk H_mk H_win wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hwo'
                Hla' ltac:(rewrite Ec'; exact Hss') Hf4)
      as (evs2 & bs & s'' & Etail & Hbs & Hwo'' & HP'' & Hla'' & Hma'' & Hbs'').
    rewrite Etail in Hrun, Hin''. cbn [snd] in Hin''. rewrite Hin' in Hin''.
    destruct Hbs as [-> | (-> & Havo'')].
    + pose proof (blockdone_break (marker_sc f s'') f c t1 Hf4 Hrun Hbrk) as ->.
      exact (break_x _ _ _ _ _ _ _ f Hwo'' HP'' Hla'' Hma'' Hbs'' Hin'' Hf Hbrk).
    + exfalso. exact (Hbrk (ret_nobreak s'' c t1 Havo'' Hrun)).
  - cbv beta iota zeta in Hrun. exfalso. exact (Hbrk (ret_nobreak s' c t1 Havo0 Hrun)).
Qed.

Theorem run_full_x : forall wbits s fed hdr its slid Ins toks f c t1,
  OW wbits s fed hdr its slid Ins toks -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_win.
  intros wbits s fed hdr its slid Ins toks f c t1 Hwo Hf Hrun Hz.
  pose proof Hwo as (Hh & Hst & Hwr & _ & _ & _ & _ & HI & _ & Hcfg & _).
  pose proof Hcfg as (Hg & Hlv & _).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->| ->]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->| ->]]; discriminate).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite (H_disp f s Hcfg) in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH)) with true in Hrun
    by (replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0); reflexivity).
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (H_loop _ _ _ _ _ s f Hg ltac:(lia) HI Hf0) (* D3 (a) (mmap-port): the level, from m1_cfg_x *)
    as (ob & s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es' & Hend).
  rewrite Eloop in Hrun.
  pose proof (ow_after CSt X wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo HI' HR Es' Ec' Ew')
    as Hwo'.
  destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
  - cbv beta iota in Hrun.
    destruct (tail_ow_mk CSt X H_facts H_brk H_mk H_win wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hwo'
                Hla' ltac:(rewrite Ec'; exact Hss') Hf4)
      as (evs2 & bs & s'' & Etail & Hbs & _).
    rewrite Etail in Hrun.
    destruct Hbs as [-> | (-> & Havo'')].
    + exact (blockdone_full (marker_sc f s'') f c t1 Hf4 Hrun Hz).
    + exact (ret_full s'' c t1 Hrun Hz).
  - cbv beta iota zeta in Hrun. exact (ret_full s' c t1 Hrun Hz).
Qed.

Lemma body_run_x : forall wbits s fed hdr its slid Ins toks f,
  OW wbits s fed hdr its slid Ins toks -> deflate_body f s = deflate_run f s.
Proof.
  intros wbits s fed hdr its slid Ins toks f (_ & Hst & _).
  unfold deflate_body. cbv zeta. rewrite Hst.
  replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
  replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
  cbn [andb]. cbv iota. rewrite Hst.
  replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
  replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
  reflexivity.
Qed.

Theorem marker_call_break_x : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  OW wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  XBreak wbits t1 (fed ++ extra) f.
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_ncr H_lf H_fp H_bw H_win.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk.
  pose proof (ow_ncr _ _ _ _ _ _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (ow_lf _ _ _ _ _ _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (ow_fp _ _ _ _ _ _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + exfalso. injection Hd as _ <-. apply Hbrk. apply Z.eqb_eq in Ez. exact Ez.
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho2) in Hd.
      exact (run_break_x _ _ _ _ _ _ _ _ f c t1 Ho2 Hf Hd Hbrk).
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)) eqn:Edup;
      cbv iota in Hd.
    + exfalso. apply andb_prop in Edup. destruct Edup as (Edup & _). apply andb_prop in Edup.
      destruct Edup as (E1 & E2). apply Z.eqb_eq in E1. apply Z.leb_le in E2.
      cbn [t0 next_call_rt setD_strm setD_lastflush d_strm d_lastflush setZ_availout setZ_in zs_in] in E1, E2.
      destruct Hnd as [Hne | Hlt].
      * apply Hne. destruct (zs_in (d_strm t) ++ extra) as [|x r]; [reflexivity|].
        unfold zlen in E1. cbn [length] in E1. lia.
      * lia.
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho1) in Hd.
      exact (run_break_x _ _ _ _ _ _ _ _ f c t1 Ho1 Hf Hd Hbrk).
Qed.

Theorem marker_call_full_x : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  OW wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_ncr H_lf H_fp H_win.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hd Hz.
  pose proof (ow_ncr _ _ _ _ _ _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (ow_lf _ _ _ _ _ _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (ow_fp _ _ _ _ _ _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + injection Hd as _ <-. reflexivity.
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho2) in Hd.
      exact (run_full_x _ _ _ _ _ _ _ _ f c t1 Ho2 Hf Hd Hz).
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)) eqn:Edup;
      cbv iota in Hd.
    + exfalso. injection Hd as _ <-. revert Hz. cbn [setD_lastflush t0 next_call_rt setD_strm d_strm setZ_availout
                                                    zs_availout]. lia.
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho1) in Hd.
      exact (run_full_x _ _ _ _ _ _ _ _ f c t1 Ho1 Hf Hd Hz).
Qed.

(** ** 5. Every marker call keeps the open state (the kit's own returns, in witness form) *)

Lemma ret_open_x : forall wbits sb fed hdr its slid Ins toks c t1, OW wbits sb fed hdr its slid Ins toks ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm sb)) 0 then setD_lastflush (-1) sb else sb) = DfRet c t1 ->
  opn wbits t1 fed.
Proof.
  intros wbits sb fed hdr its slid Ins toks c t1 Ho E. injection E as _ <-.
  destruct (Z.eqb _ 0).
  - exact (opn_of_w CSt X _ _ _ _ _ _ _ _ (ow_lf _ _ _ _ _ _ _ _ (-1) Ho)).
  - exact (opn_of_w CSt X _ _ _ _ _ _ _ _ Ho).
Qed.

Lemma bd_open_x : forall wbits sc fed hdr its slid Ins toks f c t1, OW wbits sc fed hdr its slid Ins toks ->
  f <> Z_FINISH ->
  (let se := flush_pending sc in
   if Z.eqb (zs_availout (d_strm se)) 0 then DfRet Z_OK (setD_lastflush (-1) se)
   else if negb (Z.eqb f Z_FINISH) then DfRet Z_OK se
   else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
   else deflate_trailer se) = DfRet c t1 ->
  opn wbits t1 fed.
Proof.
  intros wbits sc fed hdr its slid Ins toks f c t1 Ho Hf E. cbv zeta in E.
  pose proof (ow_fp _ _ _ _ _ _ _ _ Ho) as Ho'.
  destruct (Z.eqb (zs_availout (d_strm (flush_pending sc))) 0).
  - injection E as _ <-. exact (opn_of_w CSt X _ _ _ _ _ _ _ _ (ow_lf _ _ _ _ _ _ _ _ (-1) Ho')).
  - replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf). cbn [negb] in E.
    injection E as _ <-. exact (opn_of_w CSt X _ _ _ _ _ _ _ _ Ho').
Qed.

Theorem run_open_x : forall wbits s fed hdr its slid Ins toks f c t1,
  OW wbits s fed hdr its slid Ins toks -> is_mark f ->
  deflate_run f s = DfRet c t1 -> opn wbits t1 fed.
Proof.
  intros wbits s fed hdr its slid Ins toks f c t1 Hwo Hf Hrun.
  pose proof Hwo as (Hh & Hst & Hwr & _ & _ & _ & _ & HI & _ & Hcfg & _).
  pose proof Hcfg as (Hg & Hlv & _).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->| ->]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->| ->]]; discriminate).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite (H_disp f s Hcfg) in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH)) with true in Hrun
    by (replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0); reflexivity).
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (H_loop _ _ _ _ _ s f Hg ltac:(lia) HI Hf0) (* D3 (a) (mmap-port): the level, from m1_cfg_x *)
    as (ob & s' & evs & slid' & Ins' & toks' & Eloop & HI' & HR & Ec' & Ew' & Es' & Hend).
  rewrite Eloop in Hrun.
  pose proof (ow_after CSt X wbits s fed hdr its slid Ins toks s' evs slid' Ins' toks' Hwo HI' HR Es' Ec' Ew')
    as Hwo'.
  destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
  - cbv beta iota in Hrun.
    destruct (tail_ow_mk CSt X H_facts H_brk H_mk H_win wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hwo'
                Hla' ltac:(rewrite Ec'; exact Hss') Hf4)
      as (evs2 & bs & s'' & Etail & Hbs & Hwo'' & HP'' & Hla'' & Hma'' & Hbs'').
    rewrite Etail in Hrun.
    destruct Hbs as [-> | (-> & Havo'')].
    + destruct (marker_ow wbits s'' fed hdr _ slid' Ins' f Hwo'' HP'' Hla'' Hma'' Hbs'' Hf)
        as (m & slid2 & Ins2 & Hw2 & _).
      exact (bd_open_x _ _ _ _ _ _ _ _ f c t1 Hw2 Hf4 Hrun).
    + exact (ret_open_x _ _ _ _ _ _ _ _ c t1 Hwo'' Hrun).
  - cbv beta iota zeta in Hrun. exact (ret_open_x _ _ _ _ _ _ _ _ c t1 Hwo' Hrun).
Qed.

Theorem marker_call_open_x : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  OW wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  opn wbits t1 (fed ++ extra).
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_ncr H_lf H_fp H_bw H_win.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hd.
  pose proof (ow_ncr _ _ _ _ _ _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in *.
  pose proof Ho0 as (Hh & Hst & _).
  assert (Hav : zs_availout (d_strm t0) = ao) by reflexivity.
  unfold deflate in Hd.
  replace (Z.ltb Z_BLOCK f || Z.ltb f 0) with false in Hd
    by (destruct Hf as [->|[->| ->]]; reflexivity).
  rewrite Hst in Hd. replace (Z.eqb BUSY_STATE FINISH_STATE) with false in Hd by reflexivity.
  cbn [andb] in Hd.
  rewrite Hav in Hd. replace (Z.eqb ao 0) with false in Hd by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta iota in Hd.
  pose proof (ow_lf _ _ _ _ _ _ _ _ f Ho0) as Ho1.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (ow_fp _ _ _ _ _ _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0); cbv iota in Hd.
    + injection Hd as _ <-. exact (opn_of_w CSt X _ _ _ _ _ _ _ _ (ow_lf _ _ _ _ _ _ _ _ (-1) Ho2)).
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho2) in Hd.
      exact (run_open_x _ _ _ _ _ _ _ _ f c t1 Ho2 Hf Hd).
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)); cbv iota in Hd.
    + injection Hd as _ <-. exact (opn_of_w CSt X _ _ _ _ _ _ _ _ Ho1).
    + rewrite (body_run_x _ _ _ _ _ _ _ _ f Ho1) in Hd.
      exact (run_open_x _ _ _ _ _ _ _ _ f c t1 Ho1 Hf Hd).
Qed.

(** ** 6. A whole harness marker step *)

Theorem marker_step_x : forall f t extra t', MStep f t extra t' ->
  forall wbits fed,
    opn wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> is_mark f ->
    (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
    XBreak wbits t' (fed ++ extra) f.
Proof using CSt X lp H_disp H_loop H_facts H_brk H_mk H_ncr H_lf H_fp H_bw H_win.
  intros f t extra t' H. induction H as [t extra ao c t1 Hao Hd Hbrk | t extra ao c t1 t2 Hao Hd Hz Hrest IH];
    intros wbits fed Ho Hex Hf Hnd.
  - destruct (w_of_opn CSt X _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
    exact (marker_call_break_x wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hnd Hd Hbrk).
  - destruct (w_of_opn CSt X _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw).
    pose proof (marker_call_open_x wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hd) as Ho1.
    pose proof (marker_call_full_x wbits t fed hdr its slid Ins toks extra ao f c t1 Hw Hex Hao Hf Hd Hz) as Hlf.
    pose proof (IH wbits (fed ++ extra) Ho1 (Forall_nil _) Hf ltac:(right; rewrite Hlf; exact (rank_neg1 f Hf)))
      as R.
    rewrite app_nil_r in R. exact R.
Qed.

End KitD.

(** ** 7. The two instances (M2FaceHR's arguments) *)

Theorem marker_step_h : forall f t extra t', MStep f t extra t' ->
  forall wbits fed,
    m2_open_h wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> is_mark f ->
    (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
    XBreak HSt Z_HUFFMAN_ONLY wbits t' (fed ++ extra) f.
Proof.
  exact (marker_step_x HSt Z_HUFFMAN_ONLY dh_loop dispatch_h
           (fun g wrap slid Ins toks s f Hg Hlv HS Hf => M2HRCallH.huff_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg HS Hf)
           hst_facts hst_brk hst_mk hst_ncr hst_lf hst_fp hst_bw M2HRWalkH.hst_win).
Qed.

Theorem marker_step_r : forall f t extra t', MStep f t extra t' ->
  forall wbits fed,
    m2_open_r wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> is_mark f ->
    (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
    XBreak RSt Z_RLE wbits t' (fed ++ extra) f.
Proof.
  exact (marker_step_x RSt Z_RLE dr_loop dispatch_r
           (fun g wrap slid Ins toks s f Hg Hlv HS Hf => rle_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg Hlv HS Hf)
           rst_facts rst_brk rst_mk rst_ncr rst_lf rst_fp rst_bw M2HRWalkR.rst_win).
Qed.
