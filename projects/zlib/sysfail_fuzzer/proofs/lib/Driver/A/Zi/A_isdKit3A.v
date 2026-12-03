(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_isdF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

 
Lemma wview_eqU : forall (m m' : mem) x, m' x = m x -> wview psegsAS m x <> None -> wview psegsAS m' x <> None.
Proof. intros m m' x E H. unfold wview in *. rewrite E. exact H. Qed.

 
Lemma isd_cells_mdA : forall (m : mem) S pv md l w hd f dm ck rqw ipad,
  rw_cells psegsAS m S (isd_cellsA pv md l w hd f dm ck rqw ipad) -> 0 <= md < 2^32 -> MemRel.cell psegsAS m (S + 8) 4 md.
Proof.
  intros m S pv md l w hd f dm ck rqw ipad H R. unfold isd_cellsA in H.
  pose proof (proj1 (Startup_kit.rw_cells_app psegsAS _ _ [_] _) H) as [_ H1].
  pose proof (proj1 (Startup_kit.rw_cells_app psegsAS _ _ [_] _) H1) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  eapply A_isyncKitA.c4_cellA; [exact H2| lia].
Qed.

 
Lemma bmapA_some_inU : forall bl LBL b blk, LibRepA.bmapA bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk H; [cbn in H; discriminate H|].
  destruct LBL as [|blk' LBL]; [cbn in H; discriminate H|].
  cbn [LibRepA.bmapA] in H. cbn [map fst]. revert H.
  destruct (N.eqb_spec b' b) as [E|E]; intros H; [left; exact E| right; exact (IH LBL b blk H)].
Qed.

 
Lemma isk_rangesA_grantU : forall s b W0 n wh' wn' A', ZiRepA.isk_rangesA s -> 0 <= n < 2^32 ->
  0 <= wh' < 2^32 -> 0 <= wn' < 2^32 -> (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256) ->
  ZiRepA.isk_rangesA
    (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize (iset_window (iset_window_blk s b) W0) n) wn') wh') A') 1).
Proof.
  intros s b W0 n wh' wn' A' RG RN RH RW RA. unfold ZiRepA.isk_rangesA in RG |- *.
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
       is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
       is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window
       iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
Qed.

 
Lemma srep_infA_at_newU : forall (m m' : mem) L L' HA pv z s s2 S W W2 h,
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h ->
  ZiRepLawsA.agree_on m m' pv (pv + 112) -> ZiRepLawsA.agree_on m m' (S + 168) (S + 7160) ->
  Mem.wr_at psegsAS m' S ZiRepA.IS_SIZE_A ->
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m' S (ISLayout.ISP pv W2) (iset_head s2 h) ->
  is_head s2 = is_head s -> is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s ->
  (W2 <> 0 -> MemRel.cells Segs6a.s6a_segs m' W2 1 1 (arr_len (is_window s2)) (arr_get (is_window s2))) ->
  (W2 <> 0 -> Mem.wr_at psegsAS m' W2 (arr_len (is_window s2))) ->
  ZiRepA.isk_rangesA s2 -> ZiRepA.isk_blocksA 32 L' s2 S W2 -> ZiRepA.isk_apartA pv S W2 s2 ->
  ZiRepA.isk_invA s2 S W2 pv -> ZiRepA.isk_shA m' s2 S W2 pv ->
  ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L' HA pv z s2 S W2 h.
Proof.
  intros m m' L L' HA pv z s s2 S W W2 h SAt AZ AS WS SC2 EH EL EW EC WC2 WW2 RG2 BL2 AP2 IV2 SH2.
  destruct SAt as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  pose proof IV as (S16 & SH0 & SH1 & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
  refine (conj (A_pureA.zsrepA_keepP _ _ _ m m' pv S z ZS AZ) (conj _ (conj SC2 (conj _ (conj _ (conj _ (conj WC2
            (conj RG2 (conj BL2 (conj _ (conj AP2 (conj IV2 SH2)))))))))))).
  - rewrite EH. exact GZ.
  - rewrite EL. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact LE].
  - rewrite EW. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact WK].
  - rewrite EC. eapply ZiRepLawsA.cells_keepK; [lia| lia| cbn; lia| eapply ZiRepLawsA.agree_on_sub; [exact AS| lia| lia]
                                                | exact CO].
  - destruct WR as (_ & _ & WP). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
    split; [exact WS|]. split; [exact WW2| eapply ZiRepLawsA.wr_at_keepK; [exact WP| exact AZ]].
Qed.
