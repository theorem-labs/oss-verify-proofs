(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 3 border Require(s) re-pointed at the twin's D17b/ texts, 15 line(s) changed; nothing else differs *)
(* BOTH-image text                          (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdKit2A.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 0 such place(s) here. *)
(*         (ASan arm 16's contract, r0           ): the representation after updatewindow's copy into a window and
   havedict = 1 (A_isdA2's case W; A_isdA4's grant uses isd_corrA), on ZiRepA over the ASan segments, the twin of U's
   ZiSetdictRep.srep_inf_at_new and of ZiSetdictUProof's F_norm / F_corr:
   - isd_cells_hdA / uw_cells_getA: single cells out of the walks' cell lists;
   - isd_rep_winA: srep_infA_at_hz at the new memory for the twin with the window rewritten (A') and wsize / whave /
     wnext / havedict set, the z_stream, the arrays and the rest of the struct agreeing, the shadow given;
   - isd_normA / isd_corrA: updatewindow's first-use normalisation and the model's UWK result against the machine's
     uw_out over the window's bytes (U's ZiSetdictKit.uw_corr_body, image-free). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateIeq InflateIeqKit
  InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_uwrunU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).

(** two ranges apart pointwise are apart (A_icL2A.apart_of_pointwiseA's text, here so that the isd family does not
    load the inflateCopy family) *)
Lemma apart_of_pointwiseI : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k N K H. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.

(** uw_out's grant: the body's length, when the copy does not cover the window (A_uwGDB.uw_out_body_lenA's text, here
    so that A_isdA4 does not load A_uwGDB's walks) *)
Lemma uw_out_body_lenI : forall wbits wh wn copy body dcb a b bs',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits 0 wh wn copy body dcb = (a, b, bs') -> 0 <= copy < 2 ^ wbits ->
  length dcb = Z.to_nat copy -> length bs' = Z.to_nat (2 ^ wbits) -> length body = Z.to_nat (2 ^ wbits).
Proof.
  intros wbits wh wn copy body dcb a b bs' E Hc Hd Hb. unfold A_updwinStmt.uw_out in E. cbv zeta in E.
  rewrite (proj2 (Z.leb_gt (2 ^ wbits) copy) ltac:(lia)) in E. cbn [Z.eqb] in E.
  rewrite (proj2 (Z.leb_le copy (2 ^ wbits - 0)) ltac:(lia)) in E.
  injection E as _ _ <-. unfold A_updwinStmt.lblit in Hb. rewrite !length_app, length_firstn, length_skipn in Hb.
  cbn [Z.to_nat] in Hb. lia.
Qed.

(** ** single cells *)
Lemma isd_cells_hdA : forall (m : mem) S pv md l w hd f dm ck rqw ipad,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isd_cellsA pv md l w hd f dm ck rqw ipad) -> 0 <= hd < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 24) 4 hd.
Proof.
  intros m S pv md l w hd f dm ck rqw ipad H R. unfold isd_cellsA in H.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_; _; _; _; _] _) H) as [_ H1].
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H1) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  replace (S + 24) with (S + 24) by lia. eapply A_isyncKitA.c4_cellA; [exact H2| lia].
Qed.

Lemma uw_cells_getA : forall (m : mem) S wbits wsize whave wnext W,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits wsize whave wnext W ->
  0 <= wbits < 2^32 -> 0 <= wsize < 2^32 -> 0 <= whave < 2^32 -> 0 <= wnext < 2^32 -> 0 <= W < 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 4 wbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 72) 4 wsize /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 76) 4 whave
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 80) 4 wnext /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 88) 8 W.
Proof.
  intros m S wbits wsize whave wnext W [H H16] R1 R2 R3 R4 R5. unfold A_updwinStmt.uw_cells in H.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H) as [H0 H1].
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H1) as [H4 H2].
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H2) as [H8 H12].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H4, H8, H12.
  replace (S + 68 + 4) with (S + 72) in H4 by lia. replace (S + 68 + 4 + 4) with (S + 76) in H8 by lia.
  replace (S + 68 + 4 + 4 + 4) with (S + 80) in H12 by lia.
  split; [eapply A_isyncKitA.c4_cellA; [exact H0| lia]|].
  split; [eapply A_isyncKitA.c4_cellA; [exact H4| lia]|].
  split; [eapply A_isyncKitA.c4_cellA; [exact H8| lia]|].
  split; [eapply A_isyncKitA.c4_cellA; [exact H12| lia]|].
  eapply A_isyncKitA.c8_cellA; [exact H16| lia].
Qed.

(** ** the representation with the window rewritten and the counters / havedict set *)
Lemma isd_rep_winA : forall (m m' : mem) L HA pv z s S W h (wh' wn' : Z) (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h -> W <> 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on m m' pv (pv + 112) ->
  (forall x, S <= x < S + 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(S + 24, S + 28); (S + 68, S + 96)] x -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 24) 4 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) wh' wn' W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' W 1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A') ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ->
  0 <= wh' <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> 0 <= wn' <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> (wh' < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> wn' = wh') ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A' -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A' i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L HA pv z
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_havedict (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize s (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s)) wn') wh') A') 1) S W h.
Proof.
  intros m m' L HA pv z s S W h wh' wn' A' SAt WNZ AP AS WM SZP SZS SZW C20 UC WCs AL R1 R2 R3 RA.
  destruct SAt as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & APt & IV & SHs).
  pose proof IV as (S16 & SI & SH47 & SAM & PVI & PVM & WEQ & WIV & WSZ & WHN & WIN).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
  destruct (WIV WNZ) as (WB & WLEN & W16 & WIM & WT & WAM).
  assert (P2 : 1 <= 2 ^ is_wbits s <= 8388608) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.H_uwrunU.pow2_wbits; lia).
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  destruct RG0 as (MR & LR & WRr & HR & FLR & DMR & CKR & TOR & WBR & WSR & WHR & WNR & _).
  destruct (uw_cells_getA m' S _ _ _ _ _ UC ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (C56 & C60 & C64 & C68 & C72).
  assert (AS' : ZiRepLawsA.agree_on m m' (S + 168) (S + 7160))
    by (intros x Hx; apply AS; [lia| cbn [outside]; repeat split; try exact I; lia]).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  refine (conj (A_pureA.zsrepA_keepP _ _ _ m m' pv S z ZS AP) (conj GZ (conj _ (conj _ (conj _ (conj _ (conj _
            (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
  - eapply (A_isyncKitA.isl_fupdWA m m' [(S + 24, S + 28); (S + 68, S + 96)] S _ (iset_head s h) _ SC);
      [lia| lia| exact AS|].
    unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
    A_isyncKitA.fupdW_goA ltac:(first [exact C20| exact C56| exact C60| exact C64| exact C68| exact C72]).
  - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS'| lia| lia]| exact LE].
  - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS'| lia| lia]| exact WK].
  - eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS'| lia| lia]| exact CO].
  - intros _. exact WCs.
  - unfold ZiRepA.isk_rangesA in RG |- *.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window
         iset_havedict iset_window iset_whave iset_wnext iset_wsize].
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - unfold ZiRepA.isk_blocksA in *.
    cbn [is_self_blk is_reqwrap is_reqbits is_window_blk is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL.
    exact BL.
  - unfold ZiRepA.isk_wrA in *. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize]. rewrite AL.
    destruct WR as (WS & WW & WP).
    split; [exact (wr_at_transport psegs m m' S _ WS WM)|].
    split; [intros NW; exact (wr_at_transport psegs m m' W _ (WW NW) WM)| exact (wr_at_transport psegs m m' pv 112 WP WM)].
  - unfold ZiRepA.isk_apartA in *. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize].
    rewrite AL. exact APt.
  - unfold ZiRepA.isk_invA. cbn [is_window_blk is_wbits is_wsize is_whave is_wnext is_window
                                 iset_havedict iset_window iset_whave iset_wnext iset_wsize].
    rewrite AL.
    split; [exact S16|]. split; [exact SI|]. split; [exact SH47|]. split; [exact SAM|]. split; [exact PVI|].
    split; [exact PVM|]. split; [exact WEQ|].
    split; [intros _; exact (conj WB (conj WLEN (conj W16 (conj WIM (conj WT WAM)))))|].
    split; [right; split; [exact WNZ| lia]|].
    split; [intros _; lia|]. intros _ LT. exact (R3 LT).
  - unfold ZiRepA.isk_shA. cbn [is_window iset_havedict iset_window iset_whave iset_wnext iset_wsize].
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
    split; [exact SZP|]. split; [exact SZS| intros _; exact SZW].
Qed.

(** ** the window's bytes: E1 cells and rw_cells, both ways (U's ZiSetdictKit lemmas on the ASan segments) *)
Lemma cell1_of_bytesA : forall (m : mem) a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [b] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 1 (bv_unsigned b).
Proof.
  intros m a b H. pose proof (bytes_at_bound _ _ _ _ H) as [A0 A1]. cbn [length] in A1.
  apply CellBridge.cell_ov. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn.
  pose proof (bytes_at_rdn psegs m a [b] 0 1 H ltac:(cbn; lia)) as R. rewrite Z.add_0_r in R.
  change (Z_to_bv 64 a) with (wa a). rewrite R. cbn [firstn skipn Z_to_le_bytes]. f_equal. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes1_of_cellA : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 1 v -> 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v H Ha. apply CellBridge.cell_ov in H. apply CellBridge.ov_bytes_at; [lia| cbn; lia|].
  cbn [length]. change (wa a) with (Z_to_bv 64 a). rewrite H. reflexivity.
Qed.

Lemma win_rw_ofA : forall (m : mem) W n f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W 1 1 n f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W n -> 0 <= W ->
  W + n <= 2^64 -> 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes n f)].
Proof.
  intros m W n f C WR W0 WH N0. split.
  - split; [cbn; split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes_length| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact W0|].
    split; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes_length; lia|].
    intros i Hi. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes_length in Hi.
    assert (Ci : MemRel.cell psegs m (W + 1 * Z.of_nat i) 1 (f (Z.of_nat i))) by (apply C; lia).
    rewrite Z.mul_1_l in Ci. apply bytes1_of_cellA in Ci; [| lia].
    destruct Ci as (_ & _ & Ci). specialize (Ci 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in Ci.
    rewrite Ci. cbn [nth_error]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes. rewrite nth_error_map, nth_error_seq.
    replace (i <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
Qed.

Lemma win_cells_of_rwA : forall (m : mem) W n bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W 1 1 (Z.of_nat n) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m W n bs [[[LEN _] B] _] i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cell_wf] in LEN.
  assert (Bi : bytes_at psegs m (W + Z.of_nat (Z.to_nat i)) [nth (Z.to_nat i) bs (Z_to_bv 8 0)]).
  { rewrite <- (firstn_skipn (Z.to_nat i) bs) in B. apply bytes_at_app in B. destruct B as [_ B].
    rewrite length_firstn in B. replace (Nat.min (Z.to_nat i) (length bs)) with (Z.to_nat i) in B by lia.
    destruct (skipn (Z.to_nat i) bs) as [|b0 rest] eqn:E.
    - exfalso. apply (f_equal (@length byte)) in E. rewrite length_skipn in E. cbn in E. lia.
    - replace (nth (Z.to_nat i) bs (Z_to_bv 8 0)) with b0.
      + change (b0 :: rest) with ([b0] ++ rest) in B. apply bytes_at_app in B. destruct B as [B _]. exact B.
      + rewrite <- (firstn_skipn (Z.to_nat i) bs). rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Z.to_nat i - Nat.min (Z.to_nat i) (length bs))%nat with 0%nat by lia.
        rewrite E. reflexivity. }
  rewrite Z2Nat.id in Bi by lia. rewrite Z.mul_1_l. apply cell1_of_bytesA. exact Bi.
Qed.

(** a slice's shadow whose end is granule-aligned is all zero (the last byte r must be 0) *)
Lemma shz_shz0A : forall (m : mem) P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n -> (P + n) mod 8 = 0 -> 0 <= P -> 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P n.
Proof.
  intros m P n (r & Hr & H) A8 P0 N0. unfold shz0. unfold shz_last_ok in Hr.
  assert (R0 : r = 0) by (destruct Hr as [Hr|Hr]; [exact Hr| exfalso; Z.div_mod_to_equations; lia]). subst r.
  unfold shz_bytes in H. replace (repeat (Z_to_bv 8 0) (Nat.pred (nshz P n)) ++ [Z_to_bv 8 0])
    with (repeat (Z_to_bv 8 0) (nshz P n)) in H; [exact H|].
  pose proof (nshz_pos P n P0 N0) as NP. destruct (nshz P n) as [|k]; [lia|].
  cbn [Nat.pred]. rewrite <- repeat_cons. reflexivity.
Qed.

(** ** the model's UWK result against uw_out over the window's bytes (U's F_norm / F_corr) *)
Lemma isd_normA : forall x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x <= 23 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x) ->
  (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeqApi.UWnorm x else x)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize x (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x)) (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x =? 0 then 0 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext x))
               (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x =? 0 then 0 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave x).
Proof.
  intros x WB WS. destruct (Z.eqb_spec (is_wsize x) 0) as [E|E].
  - unfold InflateIeqApi.UWnorm. rewrite (InflateIeqApi.shl32_wbits23 (is_wbits x)) by lia. reflexivity.
  - destruct WS as [WS|WS]; [contradiction|]. destruct x; cbn in *. subst. reflexivity.
Qed.

Lemma isd_corrA : forall (dc : list Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (wh' wn' : Z) (bs' : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc < 2^31 -> Forall (fun b => 0 <= b < 256) dc ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x <= 23 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window x) = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave x <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext x <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave x) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window x) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window x) i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window x))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes dc) = (wh', wn', bs') ->
  exists A', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.uwk_res (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc) x
             = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize x (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x)) wn') wh') A'
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A' = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x /\ length bs' = Z.to_nat (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x)
             /\ (forall i, 0 <= i < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A' i = bv_unsigned (nth (Z.to_nat i) bs' (Z_to_bv 8 0)))
             /\ 0 <= wh' <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x /\ 0 <= wn' <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x /\ (wh' < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits x -> wn' = wh').
Proof.
  intros dc x wh' wn' bs' DL BR WB WS WL WH WN WI WR UO.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.H_uwrunU.pow2_wbits (is_wbits x) ltac:(lia)) as P2.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.uw_out' (2 ^ is_wbits x) (if is_wsize x =? 0 then 0 else is_whave x)
            (if is_wsize x =? 0 then 0 else is_wnext x) (zlength dc)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes (2 ^ is_wbits x) (arr_get (is_window x))) (to_bytes dc) = (wh', wn', bs')) in UO.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.uwk_res. rewrite (isd_normA x ltac:(lia) WS).
  set (wh0 := if is_wsize x =? 0 then 0 else is_whave x) in *.
  set (wn0 := if is_wsize x =? 0 then 0 else is_wnext x) in *.
  assert (H0 : 0 <= wh0 <= 2 ^ is_wbits x /\ 0 <= wn0 <= 2 ^ is_wbits x /\ (wh0 < 2 ^ is_wbits x -> wn0 = wh0)).
  { subst wh0 wn0. destruct (Z.eqb_spec (is_wsize x) 0) as [E|E]; [lia|].
    destruct WS as [WS|WS]; [contradiction|]. rewrite WS in *. repeat split; try lia; try (intros L; apply WI; lia). }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.uw_corr_body (iset_whave (iset_wnext (iset_wsize x (2 ^ is_wbits x)) wn0) wh0) dc
              (2 ^ is_wbits x) wh' wn' bs') as (A' & EB & AL & BL & AG);
    [reflexivity| lia| exact WL| cbn; lia| cbn; lia| exact DL| exact BR| intros i Hi; apply WR; lia| exact UO|].
  assert (ZN0 : 0 <= zlength dc) by (unfold zlength; lia).
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictRep.uw_out'_inv _ _ _ _ _ _ _ _ _ UO ltac:(lia) ltac:(lia) ltac:(lia) (proj2 (proj2 H0)) ZN0)
    as (Q1 & Q2 & Q3).
  exists A'. rewrite EB.
  split; [| split; [exact AL| split; [exact BL| split; [exact AG| split; [exact Q1| split; [exact Q2| exact Q3]]]]]].
  destruct x; reflexivity.
Qed.
