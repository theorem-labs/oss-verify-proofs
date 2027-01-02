(*              (Part D E2a,           ): [DEQs], the deflate twin srep_def r11 is stated with
   (`srep_def m L HA pv z ds := exists ds', DEQs ds ds' /\ srep_def0 m L HA pv z ds' /\ ..`, ZdRepU r11).
   ds1 is the dsl model's state (allocation oracle G0), ds2 the state the real allocation bytes give (            's
   oracle design       ). Its own file so ZdRepU imports only this, not the whole efl DEQ tree.
   - DREL /\ HWI:             's               (HWL without lz_strat, so RLE / HUFFMAN_ONLY states have a twin).
   - HZ, LOOK0, PO0:        's E17 form note (      , items (a)-(c)), needed by deflateParams and deflatePrime:
     (a) [HZ]: at level 0 DREL relates no hash chains, yet a later 0 -> nonzero deflateParams uses them again. HZ keeps
         the chains related through level 0, with the slides the stored path left pending in [ds_matches] (1 = one
         slide_hash pending, 2 = clear_hash pending, so no constraint);
     (b) [level 0 -> lookahead 0] (DeflateInv dinv's di_look0): HWI's second half is conditional on level <> 0;
     (c) [pending 0 -> pending_out 0] (dinv's di_po0): the model's put_byte writes at index [pending], while DREL relates
         [pending_out, pending_out + pending).
   r2 (       's        note, section 4; deflateParams' switch to level 0): three more single-state facts, dinv's di_bs /
   di_look and the no-flush case: [block_start <= strstart], [0 <= lookahead], [last_flush = -2 -> lookahead = 0].
   The last holds on every path but a deflateResetKeep with lookahead <> 0 (       's        finding, a pending
   decision); DEQ_deflateResetKeep carries that gap.
   r3 (            's ruling                       , on        's 10-28        /        notes; cut by        ): DEQs
   carries only what every reachable call keeps under the graded set's checks (13x / 14x / 17x).
   - Dropped: HWI (both halves), [level 0 -> lookahead 0], [last_flush = -2 -> lookahead 0]. A keep-reset with
     lookahead <> 0 breaks them; the calls that read the window take them from their guards instead (getdict's PRE).
   - Added: [dcells s1] (window cells are bytes, prev / head cells below 2^16, in efl's range forms dwf's df_wbv /
     df_pbv / df_hbv, so efl's fill_window / deflate lemmas take them directly) and [strstart <= high_water]. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq DeflateDeqLz.
(* zlib 1.4 (                 , the HZ restatement; the     's rulings       ,       ,       ,       ): DEQs' second
   conjunct is the pair ZdHzNewU.HZ14 = HZn /\ PH /\ (level <> 0 -> matches = 0) /\ (level <> 0 -> FWQ14)
   (definitions in DU/Zd/ZdHzNewU.v, equal to the lead's spec/zmodel/DeflPend / DeflPendFwPost by ZdHzBridgeU).
   zlib 1.4's deflateCopy does not keep the old [HZ] (it copies only the prev entries in use), and [HZ] had no
   bound against [insert] or the lookahead.
   - HZn (level 0, matches < 2): hc_inv over the arrays seen through the pending slide, the bounds
     `p < strstart - insert` and `p + MIN_MATCH <= strstart + lookahead`, the agreement of the two raw prevs;
   - PH (level <> 0): hc_inv on the raw arrays and the two bounds, on the first state alone.
   The old [HZ] stays DEFINED below (the 1.3.1 lemmas that name it still build); it is no longer part of DEQs. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Export ZdHzNewU.
(* DeflateDeq / DeflateDeqLz make the arr_* operations opaque for every file that loads them (#[global] Opaque). Every
   DU file that loads ZdRepU loads this file, and those files unfold arr_slice and friends; undo it here. A file of
   the efl DEQ style that wants them opaque again says so locally after its imports (as efl's own files do). *)
#[global] Transparent arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Open Scope Z_scope.

Definition HZ (s1 s2 : deflate_state) : Prop :=
  ds_level s1 = 0 -> 0 <= ds_matches s1 < 2 ->
  exists Ins, hc_inv Ins (ds_strstart s1 + ds_matches s1 * ds_w_size s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
              /\ prev_agree Ins (ds_strstart s1 + ds_matches s1 * ds_w_size s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

(** the cell ranges of the first state's window / prev / head (r3) *)
Definition dcells (s : deflate_state) : Prop :=
  (forall i, 0 <= i < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < ds_hash_size s -> 0 <= arr_get (ds_head s) i < 65536).

(** GZE census twin (not a row): DeflateDeqGz.GZE, copied *)
Definition deq_gze (s1 s2 : deflate_state) : Prop :=
  ds_status s1 = EXTRA_STATE \/ ds_status s1 = NAME_STATE \/ ds_status s1 = COMMENT_STATE ->
  ds_gzindex s2 = ds_gzindex s1.

Definition DEQs (s1 s2 : deflate_state) : Prop :=
  DREL s1 s2 /\ HZ14 s1 s2 /\ (ds_pending s1 = 0 -> ds_pending_out s1 = 0)
  /\ ds_block_start s1 <= ds_strstart s1 /\ 0 <= ds_lookahead s1
  /\ dcells s1 /\ ds_strstart s1 <= ds_high_water s1 /\ deq_gze s1 s2.
