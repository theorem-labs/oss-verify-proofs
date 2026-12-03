(** * ZL2.D4cCall —        D4c, part 3: a marker call that breaks lands on D4cMark's premises.

    OWNER: g-residue (          ; mmap-port       , D4c). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Section 1: the drain. A [flush_pending] that leaves room has moved every pending byte, and at most 7 bits stay in
    the bit buffer ([fp_drained]).
    Section 2: [m2_marker_point_tail], D4cMark's core with its position premises read off M2's own invariant: after
    the tail (no lookahead, the block starting at strstart), WinInv's [wi_done] makes every taken byte part of a
    block, and [wi_bytes] makes the data bytes.
    Section 3 (the call itself) follows M2RunS / M2CallS with the item witnesses kept. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import DfFast SwLoop SwTail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Bits M2Dec M2Inv M2Close M2Open M2Pend
  M2Reset M2Frame M2Side M2Fill M2Small M2Tail M2CallS M2CallF M2Walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D4cFold D4cMark.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The drain *)

Lemma bw_flush_valid : forall b, bw_wf b -> bw_valid (bw_flush b) <= 7.
Proof.
  intros b (Hv & _). unfold bw_flush. change Buf_size with 16 in Hv.
  destruct (Z.eqb_spec (bw_valid b) 16) as [E|N]; [cbn [bw_valid]; lia|].
  destruct (Z.leb_spec 8 (bw_valid b)) as [L|L]; cbn [bw_valid]; lia.
Qed.

Lemma fp_drained : forall s, bw_wf (ts_bw (d_ts s)) ->
  zs_availout (d_strm (flush_pending s)) <> 0 ->
  bw_out (ts_bw (d_ts (flush_pending s))) = [] /\ bw_valid (ts_bw (d_ts (flush_pending s))) <= 7.
Proof.
  intros s Hwf Hne.
  pose proof (bw_flush_valid _ Hwf) as Hv.
  assert (Eb : ts_bw (tr_flush_bits (d_ts s)) = bw_flush (ts_bw (d_ts s))) by reflexivity.
  unfold flush_pending in *. cbv zeta in *. rewrite Eb in *.
  set (b := bw_flush (ts_bw (d_ts s))) in *.
  destruct (Z.ltb (zs_availout (d_strm s)) (zlen (bw_out b))) eqn:Elt.
  - exfalso. apply Z.ltb_lt in Elt.
    destruct (Z.eqb_spec (zs_availout (d_strm s)) 0) as [E0|N0].
    + apply Hne. exact E0.
    + apply Hne. cbn [d_strm setD_strm setD_ts zs_availout setZ_out setZ_availout setZ_totalout]. lia.
  - apply Z.ltb_ge in Elt.
    destruct (Z.eqb_spec (zlen (bw_out b)) 0) as [E0|N0].
    + cbn [d_ts setD_ts]. rewrite Eb. fold b. split; [|exact Hv].
      destruct (bw_out b) as [|x r] eqn:Eo; [reflexivity|]. unfold zlen in E0. cbn [length] in E0. lia.
    + cbn [d_ts setD_ts setD_strm ts_bw set_bw bw_out bw_valid].
      split; [|exact Hv].
      apply skipn_all2. unfold zlen. rewrite Nat2Z.id. lia.
Qed.

(** ** 2. The core at a tail state *)

Theorem m2_marker_point_tail : forall wbits t fed hdr its0 m slid Ins toks,
  m2_open_w wbits t fed hdr (its0 ++ [m]) slid Ins toks ->
  (m = SAlign \/ m = SStored0) ->
  bw_out (ts_bw (d_ts t)) = [] ->
  bw_valid (ts_bw (d_ts t)) <= 7 ->
  zs_in (d_strm t) = [] ->
  ls_lookahead (d_ls t) = 0 ->
  ls_blockstart (d_ls t) = ls_strstart (d_ls t) ->
  exists body B T n,
    zs_out (d_strm t) = hdr ++ body
    /\ bytes_bits body = B ++ T
    /\ dec_n n (B ++ T) [] = Some (T, fed)
    /\ (T = [] \/ exists E, dec_blk (T ++ E) fed = Some (false, fed, []))
    /\ (m = SStored0 -> T = [])
    (* J1FrameE2: APPENDED, D4cMark.m2_marker_point's marker clause *)
    /\ (exists j, (j <= 10)%nat /\ T = firstn j (zwrite 3 2 ++ zwrite 7 0)).
Proof.
  intros wbits t fed hdr its0 m slid Ins toks Ho Hm Hout Hv Hin Hla Hbs.
  pose proof Ho as (_ & _ & _ & _ & _ & _ & _ & HI & Hfed & _).
  pose proof (di_win _ _ _ _ _ _ (proj1 HI)) as W.
  pose proof (wi_done _ _ _ _ W) as Wd. pose proof (wi_bytes _ _ _ _ W) as Wb.
  cbn [ins_view d_ls d_strm setD_ls setL_insert ls_strstart ls_lookahead] in Wd, Wb.
  assert (Edone : zs_done (d_strm t) = fed) by (rewrite <- Hfed, Hin, app_nil_r; reflexivity).
  apply (m2_marker_point wbits t fed hdr its0 m slid Ins toks Ho Hm Hout Hv Hin).
  - rewrite Hbs, <- Edone. unfold ins_view in Wd. cbn [d_ls d_strm setD_ls setL_insert ls_strstart ls_lookahead] in Wd.
    rewrite Hla in Wd. lia.
  - rewrite <- Edone. unfold ins_view in Wb. cbn [d_strm setD_ls] in Wb. exact Wb.
Qed.

(** ** 3. The call, with the item witnesses kept *)

(** M2Frame's three frame lemmas, in witness form (their proofs, with the witnesses named). *)
Lemma m2w_lastflush : forall wbits t fed hdr its slid Ins toks f,
  m2_open_w wbits t fed hdr its slid Ins toks -> m2_open_w wbits (setD_lastflush f t) fed hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks f (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Ha & Hsm).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinvP_lastflush _ _ _ _ _ _ f HI)|].
  split; [exact Hfed|]. split; [exact Hcfg|].
  split; [rewrite ins_view_lastflush; exact (side_lastflush _ _ _ f Hside)|]. exact (conj Ha Hsm).
Qed.

Lemma m2w_flush_pending : forall wbits t fed hdr its slid Ins toks,
  m2_open_w wbits t fed hdr its slid Ins toks -> m2_open_w wbits (flush_pending t) fed hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks Ho.
  pose proof (m2_open_wf _ _ _ (m2_open_of_w _ _ _ _ _ _ _ _ Ho)) as Hwf.
  destruct Ho as (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside & Ha & Hsm).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecfg, Edone; exact Hev|]. split; [exact H0|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC (flush_pending_bwo t Hwf))|].
  split; [rewrite Els, Edone; exact HT|]. split; [rewrite Ecfg; exact (dsinvP_flush_pending _ _ _ _ _ _ HI)|].
  split; [rewrite Edone, Ein; exact Hfed|].
  split; [rewrite Ecfg; exact Hcfg|].
  split; [rewrite Ecfg, ins_view_flush_pending; exact (side_flush_pending _ _ _ Hside)|].
  split; [exact (flush_pending_avo_nonneg _ Ha)|]. unfold ins_ok, ins_ok_l, ins_small, ins_small_l in *. rewrite Els.
  exact Hsm.
Qed.

Lemma m2w_ncr : forall wbits t fed hdr its slid Ins toks extra ao,
  m2_open_w wbits t fed hdr its slid Ins toks -> Forall (fun b => 0 <= b < 256) extra -> 0 <= ao ->
  m2_open_w wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra) hdr its slid Ins toks.
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao (Hh & Hst & Hw & Hev & H0 & HC & HT & HI & Hfed & Hcfg & Hside
                                                     & Ha & Hsm) Hex Hao.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [exact HT|]. split; [exact (dsinvP_ncr _ _ _ _ _ _ _ ao HI Hex)|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity|].
  split; [exact Hcfg|]. split; [rewrite ins_view_ncr; exact (side_ncr _ _ _ _ _ Hside)|]. exact (conj Hao Hsm).
Qed.

(** The tail keeps the unread input (M2Tail.ds_tail_marker's frame, which tail_open / tail_open_fast drop). *)
Lemma tail_in_slow : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> ls_lookahead (d_ls s) = 0 -> f <> Z_FINISH ->
  zs_in (d_strm (snd (ds_tail f true true s))) = zs_in (d_strm s).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hla Hf.
  pose proof Hopen as (_ & _ & _ & _ & _ & _ & _ & [HIv _] & _ & Hcfg & _ & Havo & _).
  pose proof Hcfg as (Hg & _).
  rewrite <- (ds_tail_ins_view f true s).
  destruct (ds_tail_marker (d_cfg s) (dg_w_bits (d_cfg s)) (dg_hash_bits (d_cfg s)) (m1_wrap wbits) slid Ins toks (ins_view s) f Hg HIv Hla Havo Hf)
    as (evs & bs & s' & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hin & _).
  rewrite E. exact Hin.
Qed.

Lemma tail_in_fast : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfFast ->
  ls_lookahead (d_ls s) = 0 -> f <> Z_FINISH ->
  zs_in (d_strm (snd (ds_tail f false true s))) = zs_in (d_strm s).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hfast Hla Hf.
  pose proof Hopen as (_ & _ & _ & _ & _ & _ & _ & [HIv _] & _ & Hcfg & Hside & Havo & _).
  pose proof Hcfg as (Hg & _).
  destruct (proj1 (proj2 Hside) Hfast) as (_ & HD0 & _) (* D1b (mmap-port): m1_side's fast part *).
  assert (Hma0 : ls_matchavail (d_ls s) = 0) by exact (proj1 HD0).
  rewrite (ds_tail_epl_irrelevant f true s Hma0).
  rewrite <- (ds_tail_ins_view f true s).
  destruct (ds_tail_marker (d_cfg s) (dg_w_bits (d_cfg s)) (dg_hash_bits (d_cfg s)) (m1_wrap wbits) slid Ins toks (ins_view s) f Hg HIv Hla Havo Hf)
    as (evs & bs & s' & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hin & _).
  rewrite E. exact Hin.
Qed.

Definition is_mark (f : Z) : Prop := f = Z_PARTIAL_FLUSH \/ f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH.

(** M2CallS.marker_writes_open, keeping the witnesses: the marker is the last item. *)
Lemma marker_writes_w : forall wbits sb fed hdr its slid Ins f,
  m2_open_w wbits sb fed hdr its slid Ins [] ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 -> ls_matchlen (d_ls sb) < MIN_MATCH ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> is_mark f ->
  exists m slid' Ins',
    m2_open_w wbits (marker_sc f sb) fed hdr (its ++ [m]) slid' Ins' []
    /\ (f = Z_PARTIAL_FLUSH -> m = SAlign) /\ (f <> Z_PARTIAL_FLUSH -> m = SStored0)
    /\ ls_lookahead (d_ls (marker_sc f sb)) = 0
    /\ ls_blockstart (d_ls (marker_sc f sb)) = ls_strstart (d_ls (marker_sc f sb))
    /\ zs_in (d_strm (marker_sc f sb)) = zs_in (d_strm sb).
Proof.
  intros wbits sb fed hdr its slid Ins f Ho Hla Hma Hml Hbs Hf.
  unfold marker_sc. destruct Hf as [-> | [-> | ->]]; cbn [Z.eqb negb].
  - exists SAlign, slid, Ins.
    split; [exact (m2_open_w_align _ _ _ _ _ _ _ _ Ho)|].
    split; [intros _; reflexivity|]. split; [intros N; exfalso; apply N; reflexivity|].
    cbn [d_ls d_strm setD_ts]. split; [exact Hla|]. split; [exact Hbs | reflexivity].
  - exists SStored0, slid, Ins.
    split; [exact (m2_open_w_stored0 _ _ _ _ _ _ _ _ Ho)|].
    split; [intros E; discriminate E|]. split; [intros _; reflexivity|].
    cbn [d_ls d_strm setD_ts]. split; [exact Hla|]. split; [exact Hbs | reflexivity].
  - cbv zeta. cbn [d_ls d_cfg setD_ts].
    replace (Z.eqb (ls_lookahead (clear_hash (d_cfg sb) (d_ls sb))) 0) with true
      by (unfold clear_hash; cbn [ls_lookahead setL_head]; rewrite Hla; reflexivity).
    pose proof (m2_open_w_stored0 _ _ _ _ _ _ _ _ Ho) as Ho2.
    exists SStored0, (slid + ls_strstart (d_ls sb)), (fun _ => False).
    split; [exact (m2_open_w_full_reset _ (setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb) _ _ _ _ _ Ho2 Hla Hma Hml
                     Hbs)|].
    split; [intros E; discriminate E|]. split; [intros _; reflexivity|].
    cbn [d_ls d_strm setD_ls setD_ts setL_insert setL_blockstart setL_strstart ls_lookahead ls_blockstart
         ls_strstart].
    unfold clear_hash. cbn [ls_lookahead setL_head].
    split; [exact Hla|]. split; reflexivity.
Qed.

(** deflate_run's two returns at a break *)
Lemma blockdone_break : forall sc f c t1, f <> Z_FINISH ->
  (let se := flush_pending sc in
   if Z.eqb (zs_availout (d_strm se)) 0 then DfRet Z_OK (setD_lastflush (-1) se)
   else if negb (Z.eqb f Z_FINISH) then DfRet Z_OK se
   else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
   else deflate_trailer se) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 -> t1 = flush_pending sc.
Proof.
  intros sc f c t1 Hf E Hb. cbv zeta in E.
  destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending sc))) 0) as [Z0|NZ].
  - injection E as _ <-. exfalso. apply Hb. exact Z0.
  - replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf). cbn [negb] in E.
    injection E as _ <-. reflexivity.
Qed.

Lemma ret_nobreak : forall sb c t1, zs_availout (d_strm sb) = 0 ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm sb)) 0 then setD_lastflush (-1) sb else sb) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0.
Proof.
  intros sb c t1 H0 E. rewrite H0 in E. cbn [Z.eqb] in E. injection E as _ <-. exact H0.
Qed.

(** What a break leaves *)
Definition MarkBreak (wbits : Z) (t1 : DSt) (fed : list Z) (hdr : list Z) (f : Z) : Prop :=
  exists its0 m slid' Ins',
    m2_open_w wbits t1 fed hdr (its0 ++ [m]) slid' Ins' []
    /\ (f = Z_PARTIAL_FLUSH -> m = SAlign) /\ (f <> Z_PARTIAL_FLUSH -> m = SStored0)
    /\ bw_out (ts_bw (d_ts t1)) = [] /\ bw_valid (ts_bw (d_ts t1)) <= 7
    /\ zs_in (d_strm t1) = [] /\ ls_lookahead (d_ls t1) = 0 /\ ls_blockstart (d_ls t1) = ls_strstart (d_ls t1).

Lemma break_of_marker : forall wbits sb fed hdr its slid Ins f,
  m2_open_w wbits sb fed hdr its slid Ins [] ->
  ls_lookahead (d_ls sb) = 0 -> ls_matchavail (d_ls sb) = 0 -> ls_matchlen (d_ls sb) < MIN_MATCH ->
  ls_blockstart (d_ls sb) = ls_strstart (d_ls sb) -> zs_in (d_strm sb) = [] -> is_mark f ->
  zs_availout (d_strm (flush_pending (marker_sc f sb))) <> 0 ->
  MarkBreak wbits (flush_pending (marker_sc f sb)) fed hdr f.
Proof.
  intros wbits sb fed hdr its slid Ins f Ho Hla Hma Hml Hbs Hin Hf Hbrk.
  destruct (marker_writes_w wbits sb fed hdr its slid Ins f Ho Hla Hma Hml Hbs Hf)
    as (m & slid' & Ins' & Hw & Hpa & Hsy & Hla' & Hbs' & Hin').
  pose proof (m2_open_wf _ _ _ (m2_open_of_w _ _ _ _ _ _ _ _ Hw)) as Hwf.
  destruct (fp_drained _ Hwf Hbrk) as (Hob & Hvb).
  destruct (flush_pending_frame (marker_sc f sb)) as (Els & _ & _ & _ & Ein & _).
  exists its, m, slid', Ins'.
  split; [exact (m2w_flush_pending _ _ _ _ _ _ _ _ Hw)|].
  split; [exact Hpa|]. split; [exact Hsy|]. split; [exact Hob|]. split; [exact Hvb|].
  split; [rewrite Ein, Hin'; exact Hin|]. rewrite Els. split; [exact Hla' | exact Hbs'].
Qed.

(** deflate_run / deflate_body from an open state at a marker, the walk being slow or fast *)
Theorem run_break : forall wbits s fed hdr its slid Ins toks f c t1,
  m2_open_w wbits s fed hdr its slid Ins toks -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  MarkBreak wbits t1 fed hdr f.
Proof.
  intros wbits s fed hdr its slid Ins toks f c t1 Hw Hf Hrun Hbrk.
  pose proof Hw as (Hh & Hst & Hwr & _ & _ & _ & _ & _ & _ & Hcfg & _ & Havo & _).
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->| ->]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->| ->]]; discriminate).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb (d_status s) FINISH_STATE)) with true in Hrun
    by (rewrite Hst; replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0);
        reflexivity).
  rewrite orb_true_r in Hrun.
  destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf.
  - exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
  - (* fast *)
    assert (Edisp : dispatch f s = deflate_fast f s).
    { unfold dispatch. cbv zeta.
      replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false
        by (symmetry; apply Z.eqb_neq; exact (proj1 (m1_strat_ok_not_hr _ Hstrat))).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false
        by (symmetry; apply Z.eqb_neq; exact (proj2 (m1_strat_ok_not_hr _ Hstrat))).
      rewrite Ecf. reflexivity. }
    rewrite Edisp in Hrun. unfold deflate_fast in Hrun.
    destruct (fast_walk_ok wbits s fed hdr its slid Ins toks f Hw Ecf Hf0)
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
    + cbv beta iota in Hrun.
      assert (Ecf' : cfg_func (dg_level (d_cfg s')) = DfFast) by (rewrite Ecfg'; exact Ecf).
      pose proof (tail_in_fast _ _ _ _ _ _ _ _ f Hw' Ecf' Hla' Hf4) as Hin''.
      destruct (tail_open_fast wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hw' Ecf' Hla' Hss' Hf4)
        as (evs2 & bs & s'' & Etail & Hbs & Hw'' & Hla'' & Hma'' & Hml'' & Hbs'').
      rewrite Etail in Hrun, Hin''. cbn [snd] in Hin''. rewrite Hin' in Hin''.
      destruct Hbs as [-> | (-> & Havo'')].
      * pose proof (blockdone_break (marker_sc f s'') f c t1 Hf4 Hrun Hbrk) as ->.
        exact (break_of_marker _ _ _ _ _ _ _ f Hw'' Hla'' Hma'' Hml'' Hbs'' Hin'' Hf Hbrk).
      * exfalso. exact (Hbrk (ret_nobreak s'' c t1 Havo'' Hrun)).
    + exfalso. exact (Hbrk (ret_nobreak s' c t1 Havo0 Hrun)).
  - (* slow *)
    assert (Edisp : dispatch f s = deflate_slow f s).
    { unfold dispatch. cbv zeta.
      replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false
        by (symmetry; apply Z.eqb_neq; exact (proj1 (m1_strat_ok_not_hr _ Hstrat))).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false
        by (symmetry; apply Z.eqb_neq; exact (proj2 (m1_strat_ok_not_hr _ Hstrat))).
      rewrite Ecf. reflexivity. }
    rewrite Edisp in Hrun. unfold deflate_slow in Hrun.
    destruct (slow_walk_ok wbits s fed hdr its slid Ins toks f Hw Ecf Hf0)
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
    + cbv beta iota in Hrun.
      assert (Ecf' : cfg_func (dg_level (d_cfg s')) = DfSlow) by (rewrite Ecfg'; exact Ecf).
      pose proof (tail_in_slow _ _ _ _ _ _ _ _ f Hw' Hla' Hf4) as Hin''.
      destruct (tail_open wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hw' Ecf' Hla' Hss' Hf4)
        as (evs2 & bs & s'' & Etail & Hbs & Hw'' & Hla'' & Hma'' & Hml'' & Hbs'').
      rewrite Etail in Hrun, Hin''. cbn [snd] in Hin''. rewrite Hin' in Hin''.
      destruct Hbs as [-> | (-> & Havo'')].
      * pose proof (blockdone_break (marker_sc f s'') f c t1 Hf4 Hrun Hbrk) as ->.
        exact (break_of_marker _ _ _ _ _ _ _ f Hw'' Hla'' Hma'' Hml'' Hbs'' Hin'' Hf Hbrk).
      * exfalso. exact (Hbrk (ret_nobreak s'' c t1 Havo'' Hrun)).
    + exfalso. exact (Hbrk (ret_nobreak s' c t1 Havo0 Hrun)).
Qed.

(** deflate() itself: one marker call that leaves room is a break with the marker last *)
Theorem marker_call_break : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  MarkBreak wbits t1 (fed ++ extra) hdr f.
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk.
  pose proof (m2w_ncr _ _ _ _ _ _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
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
  pose proof (m2w_lastflush _ _ _ _ _ _ _ _ f Ho0) as Ho1.
  assert (Ebody : forall s1, m2_open_w wbits s1 (fed ++ extra) hdr its slid Ins toks ->
            deflate_body f s1 = DfRet c t1 -> MarkBreak wbits t1 (fed ++ extra) hdr f).
  { intros s1 Hs1 Hb.
    pose proof Hs1 as (_ & Hst1 & _).
    assert (Eb : deflate_body f s1 = deflate_run f s1).
    { unfold deflate_body. cbv zeta. rewrite Hst1.
      replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
      replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
      cbn [andb]. cbv iota. rewrite Hst1.
      replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
      replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
      reflexivity. }
    rewrite Eb in Hb. exact (run_break _ _ _ _ _ _ _ _ f c t1 Hs1 Hf Hb Hbrk). }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (m2w_flush_pending _ _ _ _ _ _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + exfalso. injection Hd as _ <-. apply Hbrk. apply Z.eqb_eq in Ez. exact Ez.
    + exact (Ebody _ Ho2 Hd).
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
    + exact (Ebody _ Ho1 Hd).
Qed.

(** The flush point at a marker call's break *)
Theorem marker_call_point : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  exists body B T n,
    zs_out (d_strm t1) = hdr ++ body
    /\ bytes_bits body = B ++ T
    /\ dec_n n (B ++ T) [] = Some (T, fed ++ extra)
    /\ (T = [] \/ exists E, dec_blk (T ++ E) (fed ++ extra) = Some (false, fed ++ extra, []))
    /\ (f <> Z_PARTIAL_FLUSH -> T = [])
    (* J1FrameE2: APPENDED, the marker clause *)
    /\ (exists j, (j <= 10)%nat /\ T = firstn j (zwrite 3 2 ++ zwrite 7 0)).
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk.
  destruct (marker_call_break wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk)
    as (its0 & m & slid' & Ins' & Hw & Hpa & Hsy & Hout & Hv & Hin & Hla & Hbs).
  assert (Hm : m = SAlign \/ m = SStored0).
  { destruct (Z.eq_dec f Z_PARTIAL_FLUSH) as [E|N]; [left; exact (Hpa E) | right; exact (Hsy N)]. }
  destruct (m2_marker_point_tail wbits t1 (fed ++ extra) hdr its0 m slid' Ins' [] Hw Hm Hout Hv Hin Hla Hbs)
    as (body & B & T & n & E1 & E2 & E3 & E4 & E5 & E6).
  exists body, B, T, n. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split; [intros N; exact (E5 (Hsy N))| exact E6].
Qed.

(** ... and at a sync / full break the frozen J1FlushPoint *)
Theorem marker_call_j1_aligned : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> (f = Z_SYNC_FLUSH \/ f = Z_FULL_FLUSH) ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK f) ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) <> 0 ->
  J1Frame.J1FlushPoint (j1f_of_wbits wbits) (zs_out (d_strm t1)) (length (zs_out (d_strm t1))) (fed ++ extra).
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hnd Hd Hbrk.
  assert (Hf' : is_mark f) by (destruct Hf as [-> | ->]; [right; left | right; right]; reflexivity).
  assert (Np : f <> Z_PARTIAL_FLUSH) by (destruct Hf as [-> | ->]; discriminate).
  destruct (marker_call_break wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf' Hnd Hd Hbrk)
    as (its0 & m & slid' & Ins' & Hw & _ & Hsy & Hout & Hv & Hin & Hla & Hbs).
  rewrite (Hsy Np) in Hw.
  pose proof Hw as (_ & _ & _ & _ & _ & _ & _ & HI & Hfed & _).
  pose proof (di_win _ _ _ _ _ _ (proj1 HI)) as W.
  pose proof (wi_done _ _ _ _ W) as Wd. pose proof (wi_bytes _ _ _ _ W) as Wb.
  unfold ins_view in Wd, Wb. cbn [d_ls d_strm setD_ls setL_insert ls_strstart ls_lookahead] in Wd, Wb.
  assert (Edone : zs_done (d_strm t1) = fed ++ extra) by (rewrite <- Hfed, Hin, app_nil_r; reflexivity).
  apply (m2_marker_j1_aligned wbits t1 (fed ++ extra) hdr its0 slid' Ins' [] Hw Hout Hv Hin).
  - rewrite Hbs, <- Edone. rewrite Hla in Wd. lia.
  - rewrite <- Edone. exact Wb.
Qed.

(** ** 4. A marker call that fills the room leaves last_flush at -1 (so the step's next call is never the
       duplicate-flush exit: the side condition of [marker_call_break] holds call after call) *)

Lemma blockdone_full : forall sc f c t1, f <> Z_FINISH ->
  (let se := flush_pending sc in
   if Z.eqb (zs_availout (d_strm se)) 0 then DfRet Z_OK (setD_lastflush (-1) se)
   else if negb (Z.eqb f Z_FINISH) then DfRet Z_OK se
   else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
   else deflate_trailer se) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros sc f c t1 Hf E Hz. cbv zeta in E.
  destruct (Z.eqb_spec (zs_availout (d_strm (flush_pending sc))) 0) as [Z0|NZ].
  - injection E as _ <-. reflexivity.
  - replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf). cbn [negb] in E.
    injection E as _ <-. exfalso. exact (NZ Hz).
Qed.

Lemma ret_full : forall sb c t1,
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm sb)) 0 then setD_lastflush (-1) sb else sb) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros sb c t1 E Hz.
  destruct (Z.eqb_spec (zs_availout (d_strm sb)) 0) as [Z0|NZ].
  - injection E as _ <-. reflexivity.
  - injection E as _ <-. exfalso. exact (NZ Hz).
Qed.

Theorem run_full : forall wbits s fed hdr its slid Ins toks f c t1,
  m2_open_w wbits s fed hdr its slid Ins toks -> is_mark f ->
  deflate_run f s = DfRet c t1 -> zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros wbits s fed hdr its slid Ins toks f c t1 Hw Hf Hrun Hz.
  pose proof Hw as (Hh & Hst & Hwr & _ & _ & _ & _ & _ & _ & Hcfg & _ & Havo & _).
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  assert (Hf0 : f <> Z_NO_FLUSH) by (destruct Hf as [->|[->| ->]]; discriminate).
  assert (Hf4 : f <> Z_FINISH) by (destruct Hf as [->|[->| ->]]; discriminate).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  replace (negb (Z.eqb f Z_NO_FLUSH) && negb (Z.eqb (d_status s) FINISH_STATE)) with true in Hrun
    by (rewrite Hst; replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf0);
        reflexivity).
  rewrite orb_true_r in Hrun.
  destruct (cfg_func (dg_level (d_cfg s))) eqn:Ecf.
  - exfalso. exact (cfg_not_stored (dg_level (d_cfg s)) ltac:(lia) Ecf).
  - assert (Edisp : dispatch f s = deflate_fast f s).
    { unfold dispatch. cbv zeta.
      replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false
        by (symmetry; apply Z.eqb_neq; exact (proj1 (m1_strat_ok_not_hr _ Hstrat))).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false
        by (symmetry; apply Z.eqb_neq; exact (proj2 (m1_strat_ok_not_hr _ Hstrat))).
      rewrite Ecf. reflexivity. }
    rewrite Edisp in Hrun. unfold deflate_fast in Hrun.
    destruct (fast_walk_ok wbits s fed hdr its slid Ins toks f Hw Ecf Hf0)
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
    + cbv beta iota in Hrun.
      assert (Ecf' : cfg_func (dg_level (d_cfg s')) = DfFast) by (rewrite Ecfg'; exact Ecf).
      destruct (tail_open_fast wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hw' Ecf' Hla' Hss' Hf4)
        as (evs2 & bs & s'' & Etail & Hbs & _).
      rewrite Etail in Hrun.
      destruct Hbs as [-> | (-> & Havo'')].
      * exact (blockdone_full (marker_sc f s'') f c t1 Hf4 Hrun Hz).
      * exact (ret_full s'' c t1 Hrun Hz).
    + exact (ret_full s' c t1 Hrun Hz).
  - assert (Edisp : dispatch f s = deflate_slow f s).
    { unfold dispatch. cbv zeta.
      replace (Z.eqb (dg_level (d_cfg s)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY) with false
        by (symmetry; apply Z.eqb_neq; exact (proj1 (m1_strat_ok_not_hr _ Hstrat))).
      replace (Z.eqb (dg_strategy (d_cfg s)) Z_RLE) with false
        by (symmetry; apply Z.eqb_neq; exact (proj2 (m1_strat_ok_not_hr _ Hstrat))).
      rewrite Ecf. reflexivity. }
    rewrite Edisp in Hrun. unfold deflate_slow in Hrun.
    destruct (slow_walk_ok wbits s fed hdr its slid Ins toks f Hw Ecf Hf0)
      as (s' & evs & slid' & Ins' & toks' & ob & Eloop & Hw' & Ecfg' & Hend).
    rewrite Eloop in Hrun.
    destruct Hend as [(-> & Hla' & Hin' & Hss') | (-> & Havo0)] (* D3 (a) (mmap-port): the break's strstart *).
    + cbv beta iota in Hrun.
      assert (Ecf' : cfg_func (dg_level (d_cfg s')) = DfSlow) by (rewrite Ecfg'; exact Ecf).
      destruct (tail_open wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' f Hw' Ecf' Hla' Hss' Hf4)
        as (evs2 & bs & s'' & Etail & Hbs & _).
      rewrite Etail in Hrun.
      destruct Hbs as [-> | (-> & Havo'')].
      * exact (blockdone_full (marker_sc f s'') f c t1 Hf4 Hrun Hz).
      * exact (ret_full s'' c t1 Hrun Hz).
    + exact (ret_full s' c t1 Hrun Hz).
Qed.

Theorem marker_call_full : forall wbits t fed hdr its slid Ins toks extra ao f c t1,
  m2_open_w wbits t fed hdr its slid Ins toks ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> is_mark f ->
  deflate f (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) = 0 -> d_lastflush t1 = -1.
Proof.
  intros wbits t fed hdr its slid Ins toks extra ao f c t1 Ho Hex Hao Hf Hd Hz.
  pose proof (m2w_ncr _ _ _ _ _ _ _ _ _ ao Ho Hex ltac:(lia)) as Ho0.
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
  pose proof (m2w_lastflush _ _ _ _ _ _ _ _ f Ho0) as Ho1.
  assert (Ebody : forall s1, m2_open_w wbits s1 (fed ++ extra) hdr its slid Ins toks ->
            deflate_body f s1 = DfRet c t1 -> d_lastflush t1 = -1).
  { intros s1 Hs1 Hb.
    pose proof Hs1 as (_ & Hst1 & _).
    assert (Eb : deflate_body f s1 = deflate_run f s1).
    { unfold deflate_body. cbv zeta. rewrite Hst1.
      replace (Z.eqb BUSY_STATE FINISH_STATE) with false by reflexivity.
      replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
      cbn [andb]. cbv iota. rewrite Hst1.
      replace (Z.eqb BUSY_STATE INIT_STATE) with false by reflexivity.
      replace (Z.eqb BUSY_STATE GZIP_STATE) with false by reflexivity.
      reflexivity. }
    rewrite Eb in Hb. exact (run_full _ _ _ _ _ _ _ _ f c t1 Hs1 Hf Hb Hz). }
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush f t0))))) 0)); cbv iota in Hd.
  - pose proof (m2w_flush_pending _ _ _ _ _ _ _ _ Ho1) as Ho2.
    destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush f t0)))) 0) eqn:Ez; cbv iota in Hd.
    + injection Hd as _ <-. reflexivity.
    + exact (Ebody _ Ho2 Hd).
  - destruct ((Z.eqb (zlen (zs_in (d_strm (setD_lastflush f t0)))) 0)
              && (Z.leb (RANK f) (RANK (d_lastflush t0))) && negb (Z.eqb f Z_FINISH)) eqn:Edup;
      cbv iota in Hd.
    + exfalso. injection Hd as _ <-. revert Hz. cbn [setD_lastflush t0 next_call_rt setD_strm d_strm setZ_availout
                                                    zs_availout]. lia.
    + exact (Ebody _ Ho1 Hd).
Qed.
