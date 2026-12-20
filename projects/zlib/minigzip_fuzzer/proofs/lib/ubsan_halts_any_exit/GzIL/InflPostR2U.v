(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflPostR2.v (md5 ce897882), made by
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, W cases; gzio): GzIL/InflPostU's and InflPostWU's post lemmas over memory that
   grew and stayed writable only on the call's own intervals ([RG]). A W call runs inflate, then malloc, then inflate
   again; malloc's contract keeps the owned intervals (and the client's bytes) but says nothing of the rest of memory,
   so the global grows / wmono of the R case are not available. Every post lemma reads grows / wmono only on the
   stream, the state block and the output window. NEW. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import InflPreU InflPostU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** memory grew and stayed writable inside the intervals [R] *)
Definition RG (R : list (Z * Z)) (m m' : mem) : Prop :=
  forall x : word, ~ outside R (bv_unsigned x) ->
    (m x <> None -> m' x <> None) /\ (wview DUImg.psegs m x <> None -> wview DUImg.psegs m' x <> None).

Lemma RG_sub : forall R R' (m m' : mem), RG R m m' -> (forall z, ~ outside R' z -> ~ outside R z) -> RG R' m m'.
Proof. intros R R' m m' H Hs x Hx. apply H, Hs, Hx. Qed.

Lemma RG_of : forall R (m m' : mem), grows m m' -> wmono DUImg.psegs m m' -> RG R m m'.
Proof. intros R m m' G W x _. split; [apply G| apply W]. Qed.

Lemma in_one : forall a b z, a <= z < b -> ~ outside [(a, b)] z.
Proof. intros a b z H O. cbn in O. destruct O as [O _]. exact (O H). Qed.

Lemma stk_keep_r : forall (m m' : mem) a b, stk DUImg.psegs m a b -> RG [(a, b)] m m' -> stk DUImg.psegs m' a b.
Proof.
  intros m m' a b (H0 & H1 & H) G. split; [exact H0|]. split; [exact H1|].
  intros x Hx. destruct (H x Hx) as [Hw (y & Hy)].
  assert (Hin : ~ outside [(a, b)] (bv_unsigned (wa x))) by (apply in_one; rewrite wa_unsigned by lia; lia).
  destruct (G _ Hin) as [Gm Gw]. split; [exact (Gw Hw)|].
  unfold mrd in *. destruct (m' (wa x)) as [b'|] eqn:E'; [exists b'; reflexivity|].
  destruct (m (wa x)) as [b0|] eqn:E; [exfalso; apply Gm; [discriminate| reflexivity]| exists y; exact Hy].
Qed.

Lemma wr_keep_r : forall (m m' : mem) a n, wr_at DUImg.psegs m a n -> RG [(a, a + n)] m m' -> wr_at DUImg.psegs m' a n.
Proof.
  intros m m' a n (H0 & H1 & H) G. split; [exact H0|]. split; [exact H1|].
  intros i Hi. assert (Hin : ~ outside [(a, a + n)] (bv_unsigned (wa (a + i)))) by (apply in_one; rewrite wa_unsigned by lia; lia).
  exact (proj2 (G _ Hin) (H i Hi)).
Qed.

Lemma junk_keep_r : forall (m m' : mem) A cs a (n : nat), rw_cells DUImg.psegs m A cs ->
  RG [(A, A + Z.of_nat (cells_size cs))] m m' ->
  A <= a -> a + Z.of_nat n <= A + Z.of_nat (cells_size cs) ->
  exists junk, rw_cells DUImg.psegs m' a [CB n junk].
Proof.
  intros m m' A cs a n C G L1 L2.
  pose proof (stk_keep_r m m' _ _ (stk_of_rw_cells DUImg.psegs m A cs C) G) as K.
  destruct (stk_split DUImg.psegs m' A (a + Z.of_nat n) (A + Z.of_nat (cells_size cs)) K ltac:(lia)) as [K1 _].
  destruct (stk_carve DUImg.psegs m' A (a + Z.of_nat n) n K1 ltac:(lia)) as (_ & junk & J).
  exists junk. replace (a + Z.of_nat n - Z.of_nat n) with a in J by lia. exact J.
Qed.

Lemma post_zs_head_r : forall (m m' : mem) S ni ai ti no ao to p1 p2 ni' ai' no' ao' (z' : zstrm) As fa ff,
  rw_cells DUImg.psegs m S (zs_head ni ai ti no ao to p1 p2) -> RG [(S, S + 48)] m m' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As fa ff ->
  exists p1' p2', rw_cells DUImg.psegs m' S (zs_head ni' ai' (zs_total_in z') no' ao' (zs_total_out z') p1' p2').
Proof.
  intros m m' S ni ai ti no ao to p1 p2 ni' ai' no' ao' z' As fa ff ZH G IZ.
  assert (G' : RG [(S, S + Z.of_nat (cells_size (zs_head ni ai ti no ao to p1 p2)))] m m') by exact G.
  destruct (junk_keep_r m m' S _ (S + 12) 4 ZH G' ltac:(lia) ltac:(cbn; lia)) as (p1' & J1).
  destruct (junk_keep_r m m' S _ (S + 36) 4 ZH G' ltac:(lia) ltac:(cbn; lia)) as (p2' & J2).
  destruct (cbcell _ _ _ _ _ J1) as [P1 L1]. destruct (cbcell _ _ _ _ _ J2) as [P2 L2].
  exists p1', p2'.
  unfold FlGen6u.izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (C0 & C8 & C16 & C24 & C32 & C40 & _).
  pose proof (wr_keep_r m m' S _ (proj2 ZH) G') as WR. cbn [cells_size csize Nat.add] in WR.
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

Lemma post_zspriv_r : forall (m m' : mem) S ni' ai' no' ao' (z z' : zstrm) As,
  zsprivS DUImg.psegs AddrU.f_zcalloc AddrU.f_zcfree msgokU m S As z -> RG [(S + 48, S + 112)] m m' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  zsprivS DUImg.psegs AddrU.f_zcalloc AddrU.f_zcfree msgokU m' S As z'.
Proof.
  intros m m' S ni' ai' no' ao' z z' As ((msgp & jdt & jrs & MO & ZP) & _) G IZ MR ADL.
  split; [| exact ADL].
  match type of ZP with rw_cells _ _ _ ?cs =>
    assert (G' : RG [(S + 48, S + 48 + Z.of_nat (cells_size cs))] m m')
      by (eapply RG_sub; [exact G| intros q Hq; cbn [cells_size csize Nat.add Z.of_nat] in Hq;
                               replace (S + 48 + Z.of_nat 64) with (S + 112) in Hq by lia; exact Hq]) end.
  destruct (junk_keep_r m m' (S + 48) _ (S + 88) 8 ZP G' ltac:(lia) ltac:(cbn; lia)) as (jdt' & J1).
  destruct (junk_keep_r m m' (S + 48) _ (S + 104) 8 ZP G' ltac:(lia) ltac:(cbn; lia)) as (jrs' & J2).
  destruct (cbcell _ _ _ _ _ J1) as [P1 L1]. destruct (cbcell _ _ _ _ _ J2) as [P2 L2].
  exists (FlInf6u.FL_MSGA (zs_msg z')), jdt', jrs'.
  split.
  { destruct MR as [E|E].
    - left. split; [exact E|]. rewrite E. exact FlInf6u.FL_MSGA_null.
    - right. split; [exact E|]. symmetry. exact (msga_agree _ E). }
  unfold FlGen6u.izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (_ & _ & _ & _ & _ & _ & C48 & C56 & C64 & C72 & C80 & C96).
  pose proof (wr_keep_r m m' (S + 48) _ (proj2 ZP) G') as WR. cbn [cells_size csize Nat.add] in WR.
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

Lemma post_out_r : forall (m m' : mem) no (w outb : list Z),
  u8arr DUImg.psegs m no (gz_bytes w) -> RG [(no, no + zlen w)] m m' -> (length outb <= length w)%nat ->
  (forall x, no + zlen outb <= x < no + zlen w -> m' (wa x) = m (wa x)) ->
  ExSmallIface.holds DUImg.psegs m' no outb ->
  u8arr DUImg.psegs m' no (gz_bytes (lput w 0 outb)).
Proof.
  intros m m' no w outb (B & WR) G L E HO.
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
    apply (wr_keep_r m m' no _ WR). unfold zlen in G. exact G.
Qed.

Section PostW.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** InflPostWU.post_srep_atW over [RG]: the block's and the private stream's writability *)
Lemma post_srep_atW_r : forall (m m' : mem) S z z' t t' As W' ni' ai' no' ao',
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As 0 ->
  RG [(As, As + 7176); (S + 48, S + 112)] m m' ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S As W') t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  InflateInvC.UIc t' -> is_wrap t' = 6 -> is_mode t' <> SYNC ->
  W' <> 0 -> placedU W' (arr_len (is_window t')) -> W' + arr_len (is_window t') <= 2 ^ 47 ->
  wr_at DUImg.psegs m' W' (arr_len (is_window t')) ->
  (S + 112 <= W' \/ W' + arr_len (is_window t') <= S) ->
  (As + 7176 <= W' \/ W' + arr_len (is_window t') <= As) ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m' S z' t' As W'.
Proof.
  intros m m' S z z' t t' As W' ni' ai' no' ao' (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG0 & WR & AP & IV)
         G IR' IZ' MR ADL U' W6' NS' HW0 PW W47 WRW APS APA.
  pose proof U' as ((SR' & BH' & WN') & _).
  pose proof SR' as SR0. unfold SRNGq in SR0.
  destruct SR0 as (_ & _ & _ & _ & _ & _ & _ & _ & Wb' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & Hd' & _ & Ws1' & Ws2' & _).
  destruct IR' as ((SC' & CL' & CW' & CC' & CWn' & WB' & WL') & _ & _). cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in *.
  destruct WR as (WRs & _ & WRp). destruct IV as (S8 & PS & S47 & PP & P8 & P47 & _ & _ & _ & _ & _).
  assert (GA : RG [(As, As + IS_SIZE_S)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. unfold IS_SIZE_S. change ISLayout.isl_SIZE with 7176.
    cbn in Ho |- *. destruct Ho as (Ho & _). split; [exact Ho| exact I]. }
  assert (GP : RG [(S + 48, S + 48 + 64)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. cbn in Ho |- *. destruct Ho as (_ & Ho & _).
    split; [intros Hx; apply Ho; lia| exact I]. }
  assert (GZ : RG [(S + 48, S + 112)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. cbn in Ho |- *. destruct Ho as (_ & Ho & _).
    split; [exact Ho| exact I]. }
  unfold srepS_at.
  split; [exact (post_zspriv_r m m' S ni' ai' no' ao' z z' As ZP GZ IZ' MR ADL)|].
  split; [exact Hd'|]. split; [exact W6'|]. split; [exact NS'|].
  split; [exact SC'|]. split; [exact CL'|]. split; [exact CW'|]. split; [exact CC'|].
  split; [exact CWn'|].
  split; [exact (isk_rangesS_of_uic t' U')|].
  split.
  { unfold isk_wrS.
    split; [exact (wr_keep_r m m' As _ WRs GA)|].
    split; [intros _; exact WRW| exact (wr_keep_r m m' (S + 48) _ WRp GP)]. }
  split.
  { unfold isk_apartS in *. destruct AP as (AP1 & _). split; [exact AP1|].
    intros _. unfold IS_SIZE_S. change ISLayout.isl_SIZE with 7176. split; [exact APS| exact APA]. }
  unfold isk_invS.
  split; [exact S8|]. split; [exact PS|]. split; [exact S47|]. split; [exact PP|]. split; [exact P8|]. split; [exact P47|].
  split; [exact WB'|].
  split.
  { intros _. split; [destruct Wb' as [X|X]; [rewrite X; lia| lia]|]. split; [exact (WL' HW0)|].
    split; [exact PW| exact W47]. }
  split.
  { destruct (is_window_blk t') as [b|] eqn:EB.
    - destruct WN' as (WL2 & [WS0|WS0]); [left; exact WS0| right].
      split; [exact HW0| rewrite WL2; exact WS0].
    - left. exact (proj2 WN'). }
  split; [exact Ws1'| exact Ws2'].
Qed.

(** the same at no window (the denied window: the walk keeps W = 0), over the regions the walk writes *)
Lemma post_srep_at0_r : forall (m m' : mem) S z z' t t' As ni' ai' no' ao',
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m S z t As 0 ->
  RG [(As, As + 7176); (S + 48, S + 112)] m m' ->
  FlInf6u.FL_IREP m' (FlGen6u.IP S As 0) t' ->
  FlGen6u.izs_cells FlInf6u.FL_MSGA m' S ni' ai' no' ao' z' As AddrU.f_zcalloc AddrU.f_zcfree ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) -> zrngS z' ->
  InflateInvC.UIc t' -> is_wrap t' = 6 -> is_mode t' <> SYNC ->
  arr_len (is_window t') = arr_len (is_window t) ->
  srepS_at DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m' S z' t' As 0.
Proof.
  intros m m' S z z' t t' As ni' ai' no' ao' (ZP & H0 & W6 & NS & SC & CL & CW & CC & CWn & RG0 & WR & AP & IV)
         G IR' IZ' MR ADL U' W6' NS' EWL.
  pose proof U' as ((SR' & BH' & WN') & _).
  pose proof SR' as SR0. unfold SRNGq in SR0.
  destruct SR0 as (_ & _ & _ & _ & _ & _ & _ & _ & Wb' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & Hd' & _ & Ws1' & Ws2' & _).
  destruct IR' as ((SC' & CL' & CW' & CC' & CWn' & WB' & WL') & _ & _). cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in *.
  destruct WR as (WRs & _ & WRp). destruct IV as (S8 & PS & S47 & PP & P8 & P47 & _ & _ & _ & _ & _).
  assert (GA : RG [(As, As + IS_SIZE_S)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. unfold IS_SIZE_S. change ISLayout.isl_SIZE with 7176.
    cbn in Ho |- *. destruct Ho as (Ho & _). split; [exact Ho| exact I]. }
  assert (GP : RG [(S + 48, S + 48 + 64)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. cbn in Ho |- *. destruct Ho as (_ & Ho & _).
    split; [intros Hx; apply Ho; lia| exact I]. }
  assert (GZ : RG [(S + 48, S + 112)] m m').
  { eapply RG_sub; [exact G|]. intros q Hq Ho. apply Hq. cbn in Ho |- *. destruct Ho as (_ & Ho & _).
    split; [exact Ho| exact I]. }
  unfold srepS_at.
  split; [exact (post_zspriv_r m m' S ni' ai' no' ao' z z' As ZP GZ IZ' MR ADL)|].
  split; [exact Hd'|]. split; [exact W6'|]. split; [exact NS'|].
  split; [exact SC'|]. split; [exact CL'|]. split; [exact CW'|]. split; [exact CC'|].
  split; [exact CWn'|].
  split; [exact (isk_rangesS_of_uic t' U')|].
  split.
  { unfold isk_wrS. rewrite EWL.
    split; [exact (wr_keep_r m m' As _ WRs GA)|].
    split; [intros HW; exfalso; exact (HW eq_refl)| exact (wr_keep_r m m' (S + 48) _ WRp GP)]. }
  split; [unfold isk_apartS in *; rewrite EWL; exact AP|].
  unfold isk_invS. rewrite EWL.
  split; [exact S8|]. split; [exact PS|]. split; [exact S47|]. split; [exact PP|]. split; [exact P8|]. split; [exact P47|].
  split; [exact WB'|].
  split; [intros HW; exfalso; exact (HW eq_refl)|].
  split.
  { destruct (is_window_blk t') as [b|] eqn:EB.
    - destruct WN' as (WL2 & [WS0|WS0]); [left; exact WS0| right].
      split; [intros W0; apply (proj1 WB') in W0; discriminate W0| rewrite <- EWL, WL2; exact WS0].
    - left. exact (proj2 WN'). }
  split; [exact Ws1'| exact Ws2'].
Qed.

End PostW.
