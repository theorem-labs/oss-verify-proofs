(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text                          (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdKit3A.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 0 such place(s) here. *)
(*         (ASan arm 16's contract, r0           ): the representation kit for the window-unset cases (A_isdA3: the
   window's zalloc refused; A_isdA4: granted), on ZiRepA over the ASan segments:
   - srep_infA_at_newU: the representation at a new memory for a new twin, from agreement on the z_stream and the
     struct's arrays, with the struct's scalars, the window, the writability and the shadow given (the twin of U's
     ZiSetdictRep.srep_inf_at_new; no wmono, which a hook call does not give);
   - isd_cells_mdA: the mode cell out of inflateSetDictionary's struct cells;
   - wview_eqU: a byte that is kept keeps its writable view;
   - bmapA_some_inU, isk_rangesA_grantU: the block map's ids; the grant's twin's ranges. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).

(** a byte that is kept keeps its writable view *)
Lemma wview_eqU : forall (m m' : mem) x, m' x = m x -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m x <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' x <> None.
Proof. intros m m' x E H. unfold wview in *. rewrite E. exact H. Qed.

(** the mode cell *)
Lemma isd_cells_mdA : forall (m : mem) S pv md l w hd f dm ck rqw ipad,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isd_cellsA pv md l w hd f dm ck rqw ipad) -> 0 <= md < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 8) 4 md.
Proof.
  intros m S pv md l w hd f dm ck rqw ipad H R. unfold isd_cellsA in H.
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H) as [_ H1].
  pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) H1) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  eapply A_isyncKitA.c4_cellA; [exact H2| lia].
Qed.

(** an id the block map finds is an id of the table *)
Lemma bmapA_some_inU : forall bl LBL b blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk H; [cbn in H; discriminate H|].
  destruct LBL as [|blk' LBL]; [cbn in H; discriminate H|].
  cbn [LibRepA.bmapA] in H. cbn [map fst]. revert H.
  destruct (N.eqb_spec b' b) as [E|E]; intros H; [left; exact E| right; exact (IH LBL b blk H)].
Qed.

(** the ranges of the grant's twin: the fresh window's scalars and bytes over the old state's ranges *)
Lemma isk_rangesA_grantU : forall s b W0 n wh' wn' A', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA s -> 0 <= n < 2^32 ->
  0 <= wh' < 2^32 -> 0 <= wn' < 2^32 -> (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A' -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A' i < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_havedict (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wnext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window_blk s b) W0) n) wn') wh') A') 1).
Proof.
  intros s b W0 n wh' wn' A' RG RN RH RW RA. unfold ZiRepA.isk_rangesA in RG |- *.
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
       is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
       is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window
       iset_havedict iset_window iset_whave iset_wnext iset_wsize iset_window_blk].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
Qed.

(** the representation at a new memory for a new twin: the z_stream and the struct's arrays agree, the rest given *)
Lemma srep_infA_at_newU : forall (m m' : mem) L L' HA pv z s s2 S W W2 h,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m L HA pv z s S W h ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on m m' pv (pv + 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on m m' (S + 168) (S + 7160) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.IS_SIZE_A ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.DISTFIX_A m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP pv W2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s2 h) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s ->
  (W2 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' W2 1 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s2)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s2))) ->
  (W2 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s2))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA s2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_blocksA 32 L' s2 S W2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_apartA pv S W2 s2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_invA s2 S W2 pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_shA m' s2 S W2 pv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m' L' HA pv z s2 S W2 h.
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
