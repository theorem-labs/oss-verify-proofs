(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflHdU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): the facts J6U's header-call layer (ICall6h's
   Section INFH) takes about the stream state and the header, from inflate_stmtP's premises at hp <> 0: the state block
   over the head (dp_fl_irep_h), and the header's J6U representation hrep6 from ZtHrepP.hrep plus             's H2
   (the header's ranges writable, off the image, below ab), with its footprint inside hfp (dp_hrep6). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiInflLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p IRep6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflHdSp ICall6p.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(** dp_fl_irep_at at any head witness h: J6U's state block over the head [iset_head s h] *)
Lemma dp_fl_irep_h : forall za zf hdr m L HA pv z s S W h,
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> FL_IREP m (IP pv S W) (iset_head s h).
Proof.
  intros za zf hdr m L HA pv z s S W h (ZS & GA & SC & AR & WC & RG & BK & WR & AP & IV).
  destruct AR as (AL & AW & AC). unfold is6_lensA, is6_workA, is6_codesA in AL, AW, AC.
  unfold ZiRepP.isk_inv in IV. destruct IV as (S8 & (S0 & SI) & S47 & WB & WI & _).
  unfold ZiRepP.isk_ranges in RG. destruct RG as (Mr & _).
  unfold FL_IREP, ISREP6p, IRANGES. cbn [ip_p ip_strm ip_w].
  destruct s. cbn in *.
  split; [| split; [exact Mr |]].
  - split; [exact SC|]. split; [exact AL|]. split; [exact AW|]. split; [exact AC|].
    split; [exact WC|]. split; [exact WB|]. intros HW. exact (proj1 (proj2 (WI HW))).
  - unfold FL_ISTATE_N, FL_WIN_N. unfold ZiRepP.IS_SIZE in *. change ISLayout.isl_SIZE with 7176 in *.
    destruct (Z.eq_dec W 0) as [W0|W0]; [subst W; repeat split; lia|].
    destruct (WI W0) as (_ & _ & (Wp & _) & W47). repeat split; lia.
Qed.

(** a pointer field's cell value is the pointer obuf_ptr names *)
Lemma optr_ptr : forall HA key o p, obuf_ptr HA key o p -> InflHdSp.optr p o = p.
Proof. intros HA key [l|] p H; cbn in *; [reflexivity| symmetry; exact H]. Qed.

(** writable bytes are mapped (s6u) *)
Lemma wr_mapped : forall (m : mem) a n, wr_at psegs m a n -> 0 <= n -> (a + n <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  a + n < 2 ^ 63 -> mapped m a n.
Proof.
  intros m a n WR N0 OI B x Hx.
  pose proof (ZiInflLiftP.dp_store_ok m a n WR N0) as SO.
  destruct WR as (A0 & _).
  apply (ICall6p.mapped_of_store_ok6p m a n); [lia| lia| lia| exact OI| exact SO| exact Hx].
Qed.

(** a present buffer of hrep (obuf_cells0) at its filed pointer, with H2's facts, is J6U's obuf6 *)
Lemma dp_obuf6 : forall (m : mem) HA key (o : option (list Z)) p ab,
  ZtHrepP.obuf_cells0 m HA key o -> obuf_ptr HA key o p ->
  (forall l, o = Some l -> wr_at psegs m p (Z.of_nat (length l)) /\ (p + Z.of_nat (length l) <= AddrP.img_lo \/ AddrP.img_hi <= p)
                           /\ p + Z.of_nat (length l) <= ab) ->
  ab <= 2 ^ 47 -> InflHdSp.obuf6 m p o.
Proof.
  intros m HA key [l|] p ab OC OP H2 AB; [| exact I].
  destruct OC as (p' & HP' & RW & P0 & PB & PL & BY). cbn in OP. rewrite OP in HP'. injection HP' as <-.
  destruct (H2 l eq_refl) as (WR & OI & PAB).
  unfold InflHdSp.obuf6. unfold ZIface.zlength.
  assert (HO : ExSmallIface.holds DPImg.psegs m p l).
  { apply ZiInflLiftP.dp_holds. pose proof (rw_cells_bytes_at _ _ _ _ RW) as BA. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ExSmallIface.zbytes app] in BA.
    rewrite app_nil_r in BA. exact BA. }
  split; [exact P0|]. split; [lia|]. split; [exact PL|]. split; [unfold offimg, IMG6P_TOP; lia|].
  split; [exact BY|].
  split; [exact (ICall6p.holds_cells m p l ltac:(lia) ltac:(unfold ZIface.zlength; lia) HO)|].
  exact (wr_mapped m p _ WR ltac:(lia) OI ltac:(lia)).
Qed.

(** hrep's header at its struct address H, with H2's facts on each of its ranges, is J6U's hrep6 (the buffer pointers
    are the ones gzh_cells files); its footprint lies inside hfp *)
Lemma dp_hrep6 : forall (m : mem) HA id H (g : gz_header) ab,
  ZtHrepP.hrep m HA id g -> HA id = Some H ->
  (forall r, In r (ZtRepP.head_ranges HA (id, g)) ->
     wr_at psegs m (fst r) (snd r) /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
  ab <= 2 ^ 47 ->
  exists hb, InflHdSp.hrep6 m H hb g /\ (forall x, InflHdSp.hfp6 H hb g x -> ZtHrepP.hfp HA id g x)
    /\ obuf_ptr HA (hkey id 1) (gzh_extra g) (InflHdSp.hb_x hb) /\ obuf_ptr HA (hkey id 2) (gzh_name g) (InflHdSp.hb_n hb)
    /\ obuf_ptr HA (hkey id 3) (gzh_comment g) (InflHdSp.hb_c hb).
Proof.
  intros m HA id H g ab (ID0 & (s & HS & GC) & OX & ON & OCm) EH H2 AB.
  rewrite EH in HS. injection HS as Es. subst s.
  destruct GC as (S0 & S8 & S256 & ex & nm & cm & PX & PN & PC & C0 & C8 & C16 & C20 & C24 & C32 & C36 & C40 & C48 & C56
                  & C64 & C68 & C72 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
  (* the struct's range and the three buffers' *)
  assert (HR : In (H, Z.of_N SIZEOF_gz_header) (ZtRepP.head_ranges HA (id, g))).
  { unfold ZtRepP.head_ranges. rewrite EH. left. reflexivity. }
  assert (HBx : forall l, gzh_extra g = Some l -> In (ex, Z.of_nat (length l)) (ZtRepP.head_ranges HA (id, g))).
  { intros l El. pose proof PX as PX'. unfold obuf_ptr in PX'. rewrite El in PX'.
    unfold ZtRepP.head_ranges, ZtRepP.obuf_range. rewrite EH, El, PX'. cbn [app]. right. left. reflexivity. }
  assert (HBn : forall l, gzh_name g = Some l -> In (nm, Z.of_nat (length l)) (ZtRepP.head_ranges HA (id, g))).
  { intros l El. pose proof PN as PN'. unfold obuf_ptr in PN'. rewrite El in PN'.
    unfold ZtRepP.head_ranges. rewrite EH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
    unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity. }
  assert (HBc : forall l, gzh_comment g = Some l -> In (cm, Z.of_nat (length l)) (ZtRepP.head_ranges HA (id, g))).
  { intros l El. pose proof PC as PC'. unfold obuf_ptr in PC'. rewrite El in PC'.
    unfold ZtRepP.head_ranges. rewrite EH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
    unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity. }
  destruct (H2 _ HR) as (WRs & OIs & ABs). cbn [fst snd] in WRs, OIs, ABs.
  change (Z.of_N SIZEOF_gz_header) with 80 in WRs, OIs, ABs.
  exists (InflHdSp.HB ex nm cm). split; [| split; [| cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c]; exact (conj PX (conj PN PC))]].
  - unfold InflHdSp.hrep6. cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c].
    rewrite (optr_ptr _ _ _ _ PX), (optr_ptr _ _ _ _ PN), (optr_ptr _ _ _ _ PC).
    split; [exact S0|]. split; [exact S8|]. split; [lia|]. split; [unfold offimg, IMG6P_TOP; lia|].
    split; [exact (wr_mapped m H 80 WRs ltac:(lia) OIs ltac:(lia))|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C0)|]. split; [exact (ZiInflLiftP.zil_rw8 m _ _ C8)|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C16)|]. split; [exact (ZiInflLiftP.zil_rw4 m _ _ C20)|].
    split; [exact (ZiInflLiftP.zil_rw8 m _ _ C24)|]. split; [exact (ZiInflLiftP.zil_rw4 m _ _ C32)|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C36)|]. split; [exact (ZiInflLiftP.zil_rw8 m _ _ C40)|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C48)|]. split; [exact (ZiInflLiftP.zil_rw8 m _ _ C56)|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C64)|]. split; [exact (ZiInflLiftP.zil_rw4 m _ _ C68)|].
    split; [exact (ZiInflLiftP.zil_rw4 m _ _ C72)|].
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|]. split; [exact R10|].
    split; [apply (dp_obuf6 m HA _ _ ex ab OX PX); [| exact AB]; intros l El; exact (H2 _ (HBx l El))|].
    split; [apply (dp_obuf6 m HA _ _ nm ab ON PN); [| exact AB]; intros l El; exact (H2 _ (HBn l El))|].
    apply (dp_obuf6 m HA _ _ cm ab OCm PC); [| exact AB]; intros l El; exact (H2 _ (HBc l El)).
  - intros x Hx. unfold ZtHrepP.hfp. unfold InflHdSp.hfp6, InflHdSp.obuf_in in Hx. cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|Hx]]].
    + exists (H, Z.of_N SIZEOF_gz_header). split; [exact HR|]. cbn [fst snd]. change (Z.of_N SIZEOF_gz_header) with 80. lia.
    + destruct (gzh_extra g) as [l|] eqn:El; [| destruct Hx].
      exists (ex, Z.of_nat (length l)). split; [exact (HBx l eq_refl)|]. cbn [fst snd]. unfold ZIface.zlength in Hx. lia.
    + destruct (gzh_name g) as [l|] eqn:El; [| destruct Hx].
      exists (nm, Z.of_nat (length l)). split; [exact (HBn l eq_refl)|]. cbn [fst snd]. unfold ZIface.zlength in Hx. lia.
    + destruct (gzh_comment g) as [l|] eqn:El; [| destruct Hx].
      exists (cm, Z.of_nat (length l)). split; [exact (HBc l eq_refl)|]. cbn [fst snd]. unfold ZIface.zlength in Hx. lia.
Qed.

(** J6U's header context: the footprint apart from the call's own objects (given), the struct and the buffers pairwise
    apart (H3's all_apart over head_ranges), each buffer at least its max (H1's hfit) *)
Lemma dp_hctx6 : forall (v : icv) HA id H (g : gz_header) hb,
  cv_hd v = H -> HA id = Some H ->
  obuf_ptr HA (hkey id 1) (gzh_extra g) (InflHdSp.hb_x hb) -> obuf_ptr HA (hkey id 2) (gzh_name g) (InflHdSp.hb_n hb) ->
  obuf_ptr HA (hkey id 3) (gzh_comment g) (InflHdSp.hb_c hb) ->
  ExSmallIface.all_apart (ZtRepP.head_ranges HA (id, g)) -> ZiHdKept.hfit g ->
  (forall x, InflHdSp.hfp6 H hb g x ->
     ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= x < cv_sp v) /\ ~ (cv_S v <= x < cv_S v + 7176) /\ ~ (cv_ZP v <= x < cv_ZP v + 112)
     /\ ~ (cv_I0 v <= x < cv_I0 v + cv_NI v) /\ ~ (cv_P0 v <= x < cv_P0 v + cv_NO v) /\ ~ (cv_WB v <= x < cv_WB v + cv_WN v)) ->
  InflHdSp.hctx6 v hb g.
Proof.
  intros v HA id H g [hx hn hc] EV EH PX PN PC AA HF FP. cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c] in *.
  unfold InflHdSp.hctx6. rewrite EV. split; [exact FP|].
  destruct HF as (F1 & F2 & F3). unfold ZiHdKept.bfit in F1, F2, F3.
  unfold ZtRepP.head_ranges, ZtRepP.obuf_range in AA. rewrite EH in AA.
  unfold obuf_ptr in PX, PN, PC.
  unfold InflHdSp.obuf_fit, InflHdSp.obuf_sep. cbn [InflHdSp.hb_x InflHdSp.hb_n InflHdSp.hb_c].
  destruct (gzh_extra g) as [lx|]; destruct (gzh_name g) as [ln|]; destruct (gzh_comment g) as [lc|];
    try rewrite PX in AA; try rewrite PN in AA; try rewrite PC in AA;
    cbn [app ExSmallIface.all_apart ExSmallIface.apart_from_all] in AA; unfold ExSmallIface.apart, SymAux.sep in *;
    unfold ZIface.zlength; change (Z.of_N SIZEOF_gz_header) with 80 in AA;
    repeat match goal with |- _ /\ _ => split end; try exact I; lia.
Qed.
