(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/ZdResetA3.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdResetA3.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate, deflateResetKeep's whole call, part 3): srep_defA_at_hz across a write set that covers the
   whole struct and the pending buffer (_tr_init's: ZdLiftKitA.srep_updA keeps the tree arrays and the pending buffer
   by transport, here the caller gives them at the new memory); window, prev and head are kept by transport. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Lemma srep_upd_trA : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_arrays m' S ds' -> DS6a.ds6a_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DH SH' ZS' SC' AR' PB' EG EW EP EH EB
         ES EWB EPB EHB EBB TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. rewrite EH.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split; [exact PB'|].
  split.
  { unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [unfold ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

(** zlib 1.4 (                 ): the same across a call that also clears gzhead (deflateResetKeep at 1.4): the
    struct's gzhead cell holds 0 and the model's header id is 0, so the header's address witness becomes 0 (U's
    ZdResetU.srep_at_upd_gz0) *)
Lemma srep_upd_gz0A : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' 0) ->
  DS6a.ds6a_arrays m' S ds' -> DS6a.ds6a_pendA m' p ds' ->
  ds_gzhead ds' = 0 -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  TreeModel.tree_lens ds' -> ZdRepA.dsk_rangesA ds' -> ZdRepA.dsizesA ds' -> ZdRepA.dsk_bytesA ds' ->
  ZdRepA.dsk_invA ds' S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p 0.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DH SH' ZS' SC' AR' PB' EG EW EP EH EB
         ES EWB EPB EHB EBB TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _ & _ & _).
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [unfold ZRepA.gzh_addrA; rewrite EG; reflexivity|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. rewrite EH.
    eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split; [exact PB'|].
  split.
  { unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegs m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegs m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegs m m' _ _ W5 WM)| exact (wr_at_transport psegs m m' _ _ W6 WM)]. }
  split; [unfold ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.
