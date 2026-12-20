(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflPostP.v (md5 ff8c9a6d), made by
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio): J6P/ICall6's post as inflate_spec's post, part 1 (the z_stream). The walk
   leaves the z_stream as the line's FlGen6u.izs_cells (MemRel cells) and memory that only grew (frame_mod's second
   half); gzio's post wants GzRel.zs_head's rw_cells and GzI/IRepS.zsprivS. The cells come from the walk's MemRel
   cells (IRepSBr.rw_cells_of_fields), the two 4-byte pads and the 16 junk bytes (data_type's word, reserved) from
   whatever memory then holds there (Lib/Frame.stk_carve over the entry's writable cells), writability from the entry
   by wmono. Modelled on       's DP/Zi/ZiInflLiftP.dp_zsrep_exit. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Step Image Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DBridgeD.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateInvC InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSBr IInstRU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import InflPreU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** memory that only grew *)
Definition grows (m m' : mem) : Prop := forall x, m x <> None -> m' x <> None.

Lemma mrd_keep : forall segs (m m' : mem) x b, grows m m' -> mrd segs m x = Some b -> exists b', mrd segs m' x = Some b'.
Proof.
  intros segs m m' x b G H. unfold mrd in *. destruct (m' x) as [b'|] eqn:E'; [exists b'; reflexivity|].
  destruct (m x) as [b0|] eqn:E; [exfalso; apply (G x); [rewrite E; discriminate| exact E']| exists b; exact H].
Qed.

Lemma stk_keep : forall (m m' : mem) a b, stk DUImg.psegs m a b -> grows m m' -> wmono DUImg.psegs m m' -> stk DUImg.psegs m' a b.
Proof.
  intros m m' a b (H0 & H1 & H) G W. split; [exact H0|]. split; [exact H1|].
  intros x Hx. destruct (H x Hx) as [Hw (y & Hy)]. split; [exact (W _ Hw)|]. exact (mrd_keep DUImg.psegs m m' _ y G Hy).
Qed.

(** n junk bytes at [a, a + n) of memory after the run, inside an entry's writable cell list *)
Lemma junk_keep : forall (m m' : mem) A cs a (n : nat), rw_cells DUImg.psegs m A cs -> grows m m' -> wmono DUImg.psegs m m' ->
  A <= a -> a + Z.of_nat n <= A + Z.of_nat (cells_size cs) ->
  exists junk, rw_cells DUImg.psegs m' a [CB n junk].
Proof.
  intros m m' A cs a n C G W L1 L2.
  pose proof (stk_keep m m' _ _ (stk_of_rw_cells DUImg.psegs m A cs C) G W) as K.
  destruct (stk_split DUImg.psegs m' A (a + Z.of_nat n) (A + Z.of_nat (cells_size cs)) K ltac:(lia)) as [K1 _].
  destruct (stk_carve DUImg.psegs m' A (a + Z.of_nat n) n K1 ltac:(lia)) as (_ & junk & J).
  exists junk. replace (a + Z.of_nat n - Z.of_nat n) with a in J by lia. exact J.
Qed.

Lemma cell_wz_r : forall segs (m : mem) a w z, (w <= 8)%nat ->
  MemRel.cell segs m a w z -> MemRel.cell segs m a w (bv_unsigned (Z_to_bv 64 z)).
Proof.
  intros segs m a w z Hw H. unfold MemRel.cell in *. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 z) with (z mod 2^64). rewrite (Z_to_le_bytes_mod w z 64) by lia. exact H.
Qed.

Lemma cbcell : forall segs (m : mem) a n junk, rw_cells segs m a [CB n junk] ->
  MemRel.cell segs m a n (bytes_le_to_Z junk) /\ length junk = n.
Proof.
  intros segs m a n junk C. pose proof C as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [L _].
  split; [| exact L].
  pose proof (cell_of_cells_at segs m a [CB n junk] 0 (CB n junk) (proj1 C) eq_refl) as X.
  change (Z.of_nat 0) with 0 in X. rewrite Z.add_0_r in X. cbn [csize cval] in X. exact X.
Qed.

Lemma cell_addr' : forall segs (m : mem) a w v, MemRel.cell segs m a w v -> forall b, a = b -> MemRel.cell segs m b w v.
Proof. intros segs m a w v H b <-. exact H. Qed.

(** ** THE public 48 bytes after the call *)
Lemma post_zs_head : forall (m m' : mem) S ni ai ti no ao to p1 p2 ni' ai' no' ao' (z' : zstrm) As fa ff,
  rw_cells DUImg.psegs m S (zs_head ni ai ti no ao to p1 p2) -> grows m m' -> wmono DUImg.psegs m m' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As fa ff ->
  exists p1' p2', rw_cells DUImg.psegs m' S (zs_head ni' ai' (zs_total_in z') no' ao' (zs_total_out z') p1' p2').
Proof.
  intros m m' S ni ai ti no ao to p1 p2 ni' ai' no' ao' z' As fa ff ZH G W IZ.
  destruct (junk_keep m m' S _ (S + 12) 4 ZH G W ltac:(lia) ltac:(cbn; lia)) as (p1' & J1).
  destruct (junk_keep m m' S _ (S + 36) 4 ZH G W ltac:(lia) ltac:(cbn; lia)) as (p2' & J2).
  destruct (cbcell _ _ _ _ _ J1) as [P1 L1]. destruct (cbcell _ _ _ _ _ J2) as [P2 L2].
  exists p1', p2'.
  unfold FlGen6u.izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (C0 & C8 & C16 & C24 & C32 & C40 & _).
  pose proof (wr_at_transport DUImg.psegs m m' S _ (proj2 ZH) W) as WR. cbn [cells_size csize Nat.add] in WR.
  match goal with |- rw_cells _ _ _ ?cs => enough (R : rw_cells DUImg.psegs m' (S + 0) cs) by (rewrite Z.add_0_r in R; exact R) end.
  apply (rw_cells_of_fields DUImg.psegs m' S 0 48); [| exact WR | lia | cbn; lia |].
  - cbn [cells_wf cell_wf]. repeat split; assumption.
  - cbn [clayout map MemRel.fields cval csize Z.of_nat].
    repeat split.
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C0)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 4%nat _ ltac:(lia) C8)| simpl; lia].
    + eapply cell_addr'; [exact P1| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C16)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C24)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 4%nat _ ltac:(lia) C32)| simpl; lia].
    + eapply cell_addr'; [exact P2| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C40)| simpl; lia].
Qed.

(** ** THE private 64 bytes after the call (zsprivS), from the walk's cells and the entry's zsprivS *)
Lemma post_zspriv : forall (m m' : mem) S ni' ai' no' ao' (z z' : zstrm) As,
  zsprivS DUImg.psegs AddrU.f_zcalloc AddrU.f_zcfree msgokU m S As z -> grows m m' -> wmono DUImg.psegs m m' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  zsprivS DUImg.psegs AddrU.f_zcalloc AddrU.f_zcfree msgokU m' S As z'.
Proof.
  intros m m' S ni' ai' no' ao' z z' As ((msgp & jdt & jrs & MO & ZP) & _) G W IZ MR ADL.
  split; [| exact ADL].
  destruct (junk_keep m m' (S + 48) _ (S + 88) 8 ZP G W ltac:(lia) ltac:(cbn; lia)) as (jdt' & J1).
  destruct (junk_keep m m' (S + 48) _ (S + 104) 8 ZP G W ltac:(lia) ltac:(cbn; lia)) as (jrs' & J2).
  destruct (cbcell _ _ _ _ _ J1) as [P1 L1]. destruct (cbcell _ _ _ _ _ J2) as [P2 L2].
  exists (FlInf6u.FL_MSGA (zs_msg z')), jdt', jrs'.
  split.
  { destruct MR as [E|E].
    - left. split; [exact E|]. rewrite E. exact FlInf6u.FL_MSGA_null.
    - right. split; [exact E|]. symmetry. exact (msga_agree _ E). }
  unfold FlGen6u.izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (_ & _ & _ & _ & _ & _ & C48 & C56 & C64 & C72 & C80 & C96).
  pose proof (wr_at_transport DUImg.psegs m m' (S + 48) _ (proj2 ZP) W) as WR. cbn [cells_size csize Nat.add] in WR.
  match goal with |- rw_cells _ _ _ ?cs => enough (R : rw_cells DUImg.psegs m' (S + 48 + 0) cs) by (rewrite Z.add_0_r in R; exact R) end.
  apply (rw_cells_of_fields DUImg.psegs m' (S + 48) 0 64); [| exact WR | lia | cbn; lia |].
  - cbn [cells_wf cell_wf]. repeat split; assumption.
  - cbn [clayout map MemRel.fields cval csize Z.of_nat].
    repeat split.
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C48)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C56)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C64)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C72)| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C80)| simpl; lia].
    + eapply cell_addr'; [exact P1| simpl; lia].
    + eapply cell_addr'; [exact (cell_wz_r _ _ _ 8%nat _ ltac:(lia) C96)| simpl; lia].
    + eapply cell_addr'; [exact P2| simpl; lia].
Qed.

(** ** the state's ranges from UIc (      's ZiInflCarP.isk_ranges_of_car over gzio's isk_rangesS) *)
Lemma isk_rangesS_of_uic : forall s, InflateInvC.UIc s -> isk_rangesS s.
Proof.
  intros s ((SR & BH & _) & _). unfold SRNGq, ARRB in SR.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                  & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & (R1 & R2 & R3) & A28 & A29 & A30 & A31 & A32 & _).
  unfold isk_rangesS.
  repeat match goal with |- _ /\ _ => split end.
  all: first [assumption | lia].
Qed.

Section Post.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** THE twin after the call: srepS_at of the walk's exit state, its exit cells, the entry's placement and writability
    (no allocation: the window's length is the entry's).       's ZiInflLiftP.dp_srep_exit at gzio. *)
Lemma post_srep_at : forall (m m' : mem) S z z' t t' As W ni' ai' no' ao',
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As W ->
  grows m m' -> wmono DUImg.psegs m m' ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S As W) t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  InflateInvC.UIc t' -> is_wrap t' = 6 -> is_mode t' <> SYNC ->
  arr_len (is_window t') = arr_len (is_window t) ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m' S z' t' As W.
Proof.
  intros m m' S z z' t t' As W ni' ai' no' ao' (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG & WR & AP & IV)
         G WM IR' IZ' MR ADL U' W6' NS' EWL.
  pose proof U' as ((SR' & BH' & WN') & _).
  pose proof SR' as SR0. unfold SRNGq in SR0.
  destruct SR0 as (_ & _ & _ & _ & _ & _ & _ & _ & Wb' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & Hd' & _ & Ws1' & Ws2' & _).
  destruct IR' as ((SC' & CL' & CW' & CC' & CWn' & WB' & WL') & _ & _). cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in *.
  destruct WR as (WRs & WRw & WRp). destruct IV as (S8 & PS & S47 & PP & P8 & P47 & WB & WI & WSZ & WS1 & WS2).
  unfold srepS_at.
  split; [exact (post_zspriv m m' S ni' ai' no' ao' z z' As ZP G WM IZ' MR ADL)|].
  split; [exact Hd'|]. split; [exact W6'|]. split; [exact NS'|].
  split; [exact SC'|]. split; [exact CL'|]. split; [exact CW'|]. split; [exact CC'|].
  split; [exact CWn'|].
  split; [exact (isk_rangesS_of_uic t' U')|].
  split.
  { unfold isk_wrS. rewrite EWL.
    split; [exact (wr_at_transport DUImg.psegs m m' As _ WRs WM)|].
    split; [intros HW; exact (wr_at_transport DUImg.psegs m m' W _ (WRw HW) WM)| exact (wr_at_transport DUImg.psegs m m' (S + 48) _ WRp WM)]. }
  split; [unfold isk_apartS in *; rewrite EWL; exact AP|].
  unfold isk_invS. rewrite EWL.
  split; [exact S8|]. split; [exact PS|]. split; [exact S47|]. split; [exact PP|]. split; [exact P8|]. split; [exact P47|].
  split; [exact WB'|].
  split.
  { intros HW. destruct (WI HW) as (_ & _ & Pw & W47). rewrite <- EWL.
    split; [destruct Wb' as [X|X]; [rewrite X; lia| lia]|]. split; [exact (WL' HW)|]. rewrite EWL. split; [exact Pw| exact W47]. }
  split.
  { destruct (is_window_blk t') as [b|] eqn:EB.
    - destruct WN' as (WL2 & [WS0|WS0]); [left; exact WS0| right].
      split; [intros W0; apply (proj1 WB') in W0; discriminate W0| rewrite <- EWL, WL2; exact WS0].
    - left. exact (proj2 WN'). }
  split; [exact Ws1'| exact Ws2'].
Qed.

End Post.

(** ** the z_stream cells read only the totals, the msg and adler *)
Lemma izs_cells_eq : forall (m : mem) S ni ai no ao (z1 z2 : zstrm) st fa ff,
  zs_total_in z2 = zs_total_in z1 -> zs_total_out z2 = zs_total_out z1 -> zs_msg z2 = zs_msg z1 -> zs_adler z2 = zs_adler z1 ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m S ni ai no ao z1 st fa ff -> FlGen6u.izs_cells FlInf6u.FL_MSGA m S ni ai no ao z2 st fa ff.
Proof. intros m S ni ai no ao z1 z2 st fa ff E1 E2 E3 E4 H. unfold FlGen6u.izs_cells in *. rewrite E1, E2, E3, E4. exact H. Qed.

(** ** the output window after the call: the walk's bytes at the front, the rest as it was *)
Lemma bytes_at_same : forall (m m' : mem) a bs, bytes_at DUImg.psegs m a bs ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at DUImg.psegs m' a bs.
Proof.
  intros m m' a bs (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd. rewrite (E (a + Z.of_nat i) ltac:(lia)). exact (H i Hi).
Qed.

Lemma post_out : forall (m m' : mem) no (w outb : list Z),
  u8arr DUImg.psegs m no (gz_bytes w) -> wmono DUImg.psegs m m' -> (length outb <= length w)%nat ->
  (forall x, no + zlen outb <= x < no + zlen w -> m' (wa x) = m (wa x)) ->
  ExSmallIface.holds DUImg.psegs m' no outb ->
  u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)).
Proof.
  intros m m' no w outb (B & WR) WM L E HO.
  assert (LW : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (LO : Z.of_nat (length (gz_bytes outb)) = zlen outb) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof B as (B0 & B1 & _).
  rewrite GzW.DBridgeD.gz_bytes_lput0 by exact L.
  split.
  - apply bytes_at_app. split.
    + apply (bytes_at_of_rdn DUImg.psegs m' no (gz_bytes outb)); [lia| unfold zlen in *; lia|].
      unfold ExSmallIface.holds in HO. rewrite <- rdn_eq in HO. unfold gz_bytes. rewrite length_map. exact HO.
    + rewrite <- (firstn_skipn (length outb) (gz_bytes w)) in B. apply bytes_at_app in B. destruct B as [_ B2].
      assert (Lf : length (firstn (length outb) (gz_bytes w)) = length outb)
        by (rewrite length_firstn; unfold gz_bytes; rewrite length_map; lia).
      rewrite Lf in B2. assert (Lg : length (gz_bytes outb) = length outb) by (unfold gz_bytes; rewrite length_map; reflexivity).
      rewrite Lg. apply (bytes_at_same m m'); [exact B2|].
      intros x Hx. apply E. rewrite length_skipn in Hx. unfold zlen. unfold gz_bytes in Hx. rewrite length_map in Hx. lia.
  - rewrite length_app, length_skipn. unfold gz_bytes in *. rewrite !length_map in *.
    replace (length outb + (length w - length outb))%nat with (length w) by lia.
    exact (wr_at_transport DUImg.psegs m m' no _ WR WM).
Qed.
