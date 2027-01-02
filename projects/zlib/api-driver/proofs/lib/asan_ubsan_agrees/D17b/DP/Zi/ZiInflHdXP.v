(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflHdXU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): the exit side of J6U's header-call layer.
   The header back as ZtHrepP.hrep from J6U's hrep6 at the exit record and hrel (dp_hrep_of6; the entry's hrep gives
   the writability, the buffers' pointers stay the filed ones), and the exact twin at the exit with the head witness
   h (dp_srep_exit_h, ZiInflLiftP.dp_srep_exit at any h). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInflLiftP ZiInflHdP ZiInflProofP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP.                              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p IRep6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflHdSp ICall6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk ExSmallIface.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** a buffer's pointer after a call: the filed one while the field is present, Z_NULL once cleared *)
Lemma obuf_ptr_bk : forall HA key (o o' : option (list Z)) p,
  obuf_ptr HA key o p -> ZiHdKept.bk o o' -> obuf_ptr HA key o' (InflHdSp.optr p o').
Proof.
  intros HA key o [l'|] p OP K; cbn; [| reflexivity].
  destruct K as (l & -> & _). exact OP.
Qed.

(** a byte buffer's cells at the exit: the entry's writability, the exit's bytes (same length) *)
Lemma rw_zbytes_exit : forall (m m' : mem) p (l l' : list Z),
  rw_cells psegs m p [ZtRepP.zbytes l] -> wmono psegs m m' -> length l' = length l ->
  ExSmallIface.holds DPImg.psegs m' p l' -> rw_cells psegs m' p [ZtRepP.zbytes l'].
Proof.
  intros m m' p l l' RW WM EL HO. unfold ZtRepP.zbytes in *.
  pose proof RW as [_ W1]. cbn [cells_size csize Nat.add] in W1. rewrite Nat.add_0_r in W1.
  change (map (fun v => Z_to_bv 8 v) l') with (to_bytes l').
  split; [split|].
  - cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. pose proof W1 as (W0 & W2 & _).
    apply CellBridge.ov_bytes_at; [exact W0| unfold to_bytes; rewrite length_map; lia|].
    unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn. exact HO.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. rewrite EL. exact (wr_at_transport psegs m m' p _ W1 WM).
Qed.

(** one buffer at the exit: hrep's cells from J6U's obuf6 at the exit record (a kept buffer keeps its length: J6U's
    obuf6 bounds it below 2^16, so hrel's growth case is out) *)
Lemma obuf_exit : forall (m m' : mem) HA key (o o' : option (list Z)) p,
  ZtHrepP.obuf_cells0 m HA key o -> obuf_ptr HA key o p -> wmono psegs m m' -> ZiHdKept.bk o o' ->
  InflHdSp.obuf6 m' p o' -> ZtHrepP.obuf_cells0 m' HA key o'.
Proof.
  intros m m' HA key o [l'|] p OC OP WM K B6; [| exact I].
  destruct K as (l & -> & EL).
  destruct OC as (p0 & HP & RW & P0 & PB & PL & BY). cbn in OP. rewrite OP in HP. injection HP as <-.
  destruct B6 as (B0 & B63 & B16 & BOI & BF & BC & BM). unfold ZIface.zlength in *.
  assert (EL' : length l' = length l) by (destruct EL as [E|(_ & E)]; [exact E| lia]).
  pose proof (ICall6p.cells_holds m' p l' ltac:(lia) ltac:(unfold ZIface.zlength; lia) BC) as HO.
  exists p. split; [exact OP|]. split; [exact (rw_zbytes_exit m m' p l l' RW WM EL' HO)|].
  split; [exact P0|]. split; [lia|]. split; [lia| exact BF].
Qed.

(** the header at the exit: ZtHrepP.hrep of the exit record g' from J6U's hrep6 at the struct address H, hrel g g' and the
    entry's hrep of g (its cells' writability; the buffer pointers hb are the ones the entry files) *)
Lemma dp_hrep_of6 : forall (m m' : mem) HA id H (g g' : gz_header) hb,
  ZtHrepP.hrep m HA id g -> HA id = Some H -> wmono psegs m m' ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) (InflHdSp.hb_x hb) -> obuf_ptr HA (hkey id 2) (gzh_name g) (InflHdSp.hb_n hb) ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) (InflHdSp.hb_c hb) ->
  InflHdSp.hrep6 m' H hb g' -> ZiHdKept.hrel g g' -> ZtHrepP.hrep m' HA id g'.
Proof.
  intros m m' HA id H g g' [hx hn hc] (ID0 & (s & HS & GC) & OX & ON & OCm) EH WM PX PN PC R6 HR.
  cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c] in *.
  rewrite EH in HS. injection HS as Es. subst s.
  destruct GC as (S0 & S8 & S256 & ex & nm & cm & QX & QN & QC & C0 & C8 & C16 & C20 & C24 & C32 & C36 & C40 & C48 & C56
                  & C64 & C68 & C72 & _).
  destruct R6 as (_ & _ & _ & _ & _ & D0 & D8 & D16 & D20 & D24 & D32 & D36 & D40 & D48 & D56 & D64 & D68 & D72
                  & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & BX & BN & BC).
  destruct HR as (KX & KN & KC & _).
  split; [exact ID0|].
  split; [| split; [exact (obuf_exit m m' HA _ _ _ hx OX PX WM KX BX)|
                    split; [exact (obuf_exit m m' HA _ _ _ hn ON PN WM KN BN)| exact (obuf_exit m m' HA _ _ _ hc OCm PC WM KC BC)]]].
  exists H. split; [exact EH|].
  unfold gzh_cells. split; [exact S0|]. split; [exact S8|]. split; [exact S256|].
  exists (InflHdSp.optr hx (gzh_extra g')), (InflHdSp.optr hn (gzh_name g')), (InflHdSp.optr hc (gzh_comment g')).
  split; [exact (obuf_ptr_bk HA _ _ _ hx PX KX)|].
  split; [exact (obuf_ptr_bk HA _ _ _ hn PN KN)|].
  split; [exact (obuf_ptr_bk HA _ _ _ hc PC KC)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C0 WM D0)|]. split; [exact (ZiInflLiftP.zil_of8 m m' _ _ _ C8 WM D8)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C16 WM D16)|]. split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C20 WM D20)|].
  split; [exact (ZiInflLiftP.zil_of8 m m' _ _ _ C24 WM D24)|]. split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C32 WM D32)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C36 WM D36)|]. split; [exact (ZiInflLiftP.zil_of8 m m' _ _ _ C40 WM D40)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C48 WM D48)|]. split; [exact (ZiInflLiftP.zil_of8 m m' _ _ _ C56 WM D56)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C64 WM D64)|]. split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C68 WM D68)|].
  split; [exact (ZiInflLiftP.zil_of4 m m' _ _ _ C72 WM D72)|].
  split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
  split; [exact Q6|]. split; [exact Q7|]. split; [exact Q8|]. split; [exact Q9| exact Q10].
Qed.

(** the same at an exit memory given writable directly (a run through a hook: its rpres, not wmono) *)
Lemma zil_ofw8 : forall (m' : mem) a v, MemRel.cell DPImg.psegs m' a 8 v -> wr_at psegs m' a 8 ->
  rw_cells psegs m' a [C8 (Z_to_bv 64 v)].
Proof.
  intros m' a v C W. split; [| exact W]. pose proof W as (W0 & W1 & _).
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.
Lemma zil_ofw4 : forall (m' : mem) a v, MemRel.cell DPImg.psegs m' a 4 v -> wr_at psegs m' a 4 ->
  rw_cells psegs m' a [C4 (Z_to_bv 64 v)].
Proof.
  intros m' a v C W. split; [| exact W]. pose proof W as (W0 & W1 & _).
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.
Lemma rw_zbytes_w : forall (m' : mem) p (l' : list Z), wr_at psegs m' p (Z.of_nat (length l')) ->
  ExSmallIface.holds DPImg.psegs m' p l' -> rw_cells psegs m' p [ZtRepP.zbytes l'].
Proof.
  intros m' p l' W1 HO. unfold ZtRepP.zbytes.
  change (map (fun v => Z_to_bv 8 v) l') with (to_bytes l').
  split; [split|].
  - cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. pose proof W1 as (W0 & W2 & _).
    apply CellBridge.ov_bytes_at; [exact W0| unfold to_bytes; rewrite length_map; lia|].
    unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn. exact HO.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact W1.
Qed.
Lemma obuf_exit_w : forall (m m' : mem) HA key (o o' : option (list Z)) p,
  ZtHrepP.obuf_cells0 m HA key o -> obuf_ptr HA key o p -> ZiHdKept.bk o o' ->
  (forall l, o = Some l -> wr_at psegs m' p (Z.of_nat (length l))) ->
  InflHdSp.obuf6 m' p o' -> ZtHrepP.obuf_cells0 m' HA key o'.
Proof.
  intros m m' HA key o [l'|] p OC OP K WR B6; [| exact I].
  destruct K as (l & -> & EL).
  destruct OC as (p0 & HP & RW & P0 & PB & PL & BY). cbn in OP. rewrite OP in HP. injection HP as <-.
  destruct B6 as (B0 & B63 & B16 & BOI & BF & BC & BM). unfold ZIface.zlength in *.
  assert (EL' : length l' = length l) by (destruct EL as [E|(_ & E)]; [exact E| lia]).
  pose proof (ICall6p.cells_holds m' p l' ltac:(lia) ltac:(unfold ZIface.zlength; lia) BC) as HO.
  exists p. split; [exact OP|]. split; [apply rw_zbytes_w; [rewrite EL'; exact (WR l eq_refl)| exact HO]|].
  split; [exact P0|]. split; [lia|]. split; [lia| exact BF].
Qed.

(** dp_hrep_of6 with the exit's writability given per header range (at the entry record) *)
Lemma dp_hrep_of6w : forall (m m' : mem) HA id H (g g' : gz_header) hb,
  ZtHrepP.hrep m HA id g -> HA id = Some H ->
  (forall r, In r (ZtRepP.head_ranges HA (id, g)) -> wr_at psegs m' (fst r) (snd r)) ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) (InflHdSp.hb_x hb) -> obuf_ptr HA (hkey id 2) (gzh_name g) (InflHdSp.hb_n hb) ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) (InflHdSp.hb_c hb) ->
  InflHdSp.hrep6 m' H hb g' -> ZiHdKept.hrel g g' -> ZtHrepP.hrep m' HA id g'.
Proof.
  intros m m' HA id H g g' [hx hn hc] (ID0 & (s & HS & GC) & OX & ON & OCm) EH WRR PX PN PC R6 HR.
  cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c] in *.
  rewrite EH in HS. injection HS as Es. subst s.
  destruct GC as (S0 & S8 & S256 & ex & nm & cm & QX & QN & QC & _).
  destruct R6 as (_ & _ & _ & _ & _ & D0 & D8 & D16 & D20 & D24 & D32 & D36 & D40 & D48 & D56 & D64 & D68 & D72
                  & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & BX & BN & BC).
  destruct HR as (KX & KN & KC & _).
  assert (WS : wr_at psegs m' H 80).
  { pose proof (WRR (H, Z.of_N SIZEOF_gz_header) ltac:(unfold ZtRepP.head_ranges; rewrite EH; left; reflexivity)) as W.
    exact W. }
  assert (WSk : forall k n, 0 <= k -> k + n <= 80 -> 0 <= n -> wr_at psegs m' (H + k) n)
    by (intros k n K1 K2 K3; exact (ZiInflProofP.wr_sub m' H 80 (H + k) n WS ltac:(lia) ltac:(lia) K3)).
  split; [exact ID0|].
  split.
  2:{ split; [| split].
      - apply (obuf_exit_w m m' HA _ _ _ hx OX PX KX); [| exact BX].
        intros l El. pose proof PX as PX'. unfold obuf_ptr in PX'. rewrite El in PX'.
        exact (WRR (hx, Z.of_nat (length l)) ltac:(unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite EH, El, PX'; cbn [app]; right; left; reflexivity)).
      - apply (obuf_exit_w m m' HA _ _ _ hn ON PN KN); [| exact BN].
        intros l El. pose proof PN as PN'. unfold obuf_ptr in PN'. rewrite El in PN'.
        apply (WRR (hn, Z.of_nat (length l))). unfold ZtRepP.head_ranges. rewrite EH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
      - apply (obuf_exit_w m m' HA _ _ _ hc OCm PC KC); [| exact BC].
        intros l El. pose proof PC as PC'. unfold obuf_ptr in PC'. rewrite El in PC'.
        apply (WRR (hc, Z.of_nat (length l))). unfold ZtRepP.head_ranges. rewrite EH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity. }
  exists H. split; [exact EH|].
  unfold gzh_cells. split; [exact S0|]. split; [exact S8|]. split; [exact S256|].
  exists (InflHdSp.optr hx (gzh_extra g')), (InflHdSp.optr hn (gzh_name g')), (InflHdSp.optr hc (gzh_comment g')).
  split; [exact (obuf_ptr_bk HA _ _ _ hx PX KX)|].
  split; [exact (obuf_ptr_bk HA _ _ _ hn PN KN)|].
  split; [exact (obuf_ptr_bk HA _ _ _ hc PC KC)|].
  split; [exact (zil_ofw4 m' _ _ D0 (WSk 0 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw8 m' _ _ D8 (WSk 8 8 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D16 (WSk 16 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D20 (WSk 20 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw8 m' _ _ D24 (WSk 24 8 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D32 (WSk 32 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D36 (WSk 36 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw8 m' _ _ D40 (WSk 40 8 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D48 (WSk 48 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw8 m' _ _ D56 (WSk 56 8 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D64 (WSk 64 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D68 (WSk 68 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact (zil_ofw4 m' _ _ D72 (WSk 72 4 ltac:(lia) ltac:(lia) ltac:(lia)))|].
  split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
  split; [exact Q6|]. split; [exact Q7|]. split; [exact Q8|]. split; [exact Q9| exact Q10].
Qed.

(** ZiInflLiftP.dp_srep_exit at any head witness h: J6U's state block over [iset_head s' h] at the exit; the exit
    state keeps the entry's head id (so the witness stays h) *)
Lemma dp_srep_exit_h : forall za zf hdr (m m' : mem) L HA pv z z' s s' S W h inp0 ai0 outp0 ao0 inp ai outp ao,
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> ZiStmt2DP.zi_cursors m pv inp0 ai0 outp0 ao0 ->
  StoreOk.mem_grows m m' -> wmono psegs m m' ->
  FL_IREP m' (IP pv S W) (iset_head s' h) -> is_head s' = is_head s ->
  izs_cells FL_MSGA m' pv inp ai outp ao z' S za zf ->
  MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type z') ->
  ZRepP.zmsgP (zs_msg z') = Some (FL_MSGA (zs_msg z')) ->
  0 <= zs_total_in z' < 2^64 -> 0 <= zs_total_out z' < 2^64 -> 0 <= zs_adler z' < 2^64 -> -2^31 <= zs_data_type z' < 2^31 ->
  ZiRepP.isk_ranges s' -> ZiRepP.isk_inv s' S W ->
  is_self_blk s' = is_self_blk s -> is_window_blk s' = is_window_blk s -> arr_len (is_window s') = arr_len (is_window s) ->
  ZiRepP.srep_inf_at_hz za zf hdr m' L HA pv z' s' S W h /\ ZiStmt2DP.zi_cursors m' pv inp ai outp ao.
Proof.
  intros za zf hdr m m' L HA pv z z' s s' S W h inp0 ai0 outp0 ao0 inp ai outp ao SR CU MG WM IR EH IZ DT MSG R1 R2 R3 R4
         RG IV ESB EWB EWL.
  destruct SR as (ZS & GA & _ & _ & _ & _ & BK & WR & AP & _).
  destruct (ZiInflLiftP.dp_zsrep_exit za zf m m' pv S z z' inp0 ai0 outp0 ao0 inp ai outp ao ZS CU MG WM IZ DT MSG R1 R2 R3 R4)
    as [ZS' CU'].
  split; [| exact CU'].
  destruct IR as ((SC' & L1 & L2 & L3 & WC' & _ & _) & _ & _). cbn [ip_p ip_strm ip_w] in SC', WC'.
  unfold ZiRepP.srep_inf_at_hz.
  split; [exact ZS'|].
  split; [rewrite EH; exact GA|].
  split; [exact SC'|].
  split; [split; [exact L1| split; [exact L2| exact L3]]|].
  split; [exact WC'|].
  split; [exact RG|].
  split; [unfold ZiRepP.isk_blocks_hz in *; rewrite ESB, EWB, EWL; exact BK|].
  split.
  { unfold ZiRepP.isk_wr in *. rewrite EWL. destruct WR as (WR1 & WR2 & WR3).
    split; [exact (wr_at_transport psegs m m' S _ WR1 WM)|].
    split; [intros HW; exact (wr_at_transport psegs m m' W _ (WR2 HW) WM)| exact (wr_at_transport psegs m m' pv _ WR3 WM)]. }
  split; [unfold ZiRepP.isk_apart in *; rewrite EWL; exact AP| exact IV].
Qed.
