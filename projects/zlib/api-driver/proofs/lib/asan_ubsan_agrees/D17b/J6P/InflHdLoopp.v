(*         P2-E13: J6U/InflHdLoop.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 (b) (          ): J6U's loop with a gz_header (cv_hd v <> 0): the machine against InflateHead.inf_loop_h on
   (whd w H, g). A step is a header arm (harm_stmt) or a plain one (arm_stmt; the header is untouched, so hrep6 holds
   across its MFRAME). The measure and pinvc come from the plain step taken from the same (head-erased) state:
   InflateHmBridge.hsim_dispatch with InflatePHead.hob_dispatch says the header step ends where the plain one does, or
   at another length in a dead mode, where pinvc and PHI do not read the length. The header keeps its buffers
   (ZiHdKept.hk_dispatch_h, with hrep6's short buffers), so hctx6 holds for the next arm. No edit of InflLoop6.
   F3 (          , 10-31,          ): hloop_stmt's frame is over the FINAL record. The run carries CLRS hb g0 g M (a
   buffer cleared so far still holds the entry's bytes): a step clears only a buffer it finds at its entry bytes
   (InflHdOrd.clear_entry, from the mode order) and keeps the bytes of what it clears (harm_post's CLRS); a buffer
   already gone is outside the step's footprint (hfp6_gone_x / _n / _c). MFRAMEH_narrow then trades the entry frame for
   the final one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateGarbBase InflateGarb InflateInv InflateInvKit InflateInvLoop InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd.   (* F3 (          , 10-31): the mode order *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ---- pinvc at another length, in a dead mode (InflateHmBridge.live_mode = false) ---- *)
Lemma SRNGq_len : forall s l, SRNGq s -> 0 <= l < 2 ^ 32 -> SRNGq (iset_length s l).
Proof.
  intros s l (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & _ & A16 & A17 & A18 & A19 & A20
              & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28 & A29 & A30 & A31 & A32 & A33 & A34 & A35) L.
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj A11 (conj A12
           (conj A13 (conj A14 (conj L (conj A16 (conj A17 (conj A18 (conj A19 (conj A20 (conj A21 (conj A22 (conj A23
           (conj A24 (conj A25 (conj A26 (conj A27 (conj A28 (conj A29 (conj A30 (conj A31 (conj A32 (conj A33
           (conj A34 A35)))))))))))))))))))))))))))))))))).
Qed.

Lemma sinv_len : forall s l, InflateHmBridge.live_mode (is_mode s) = false -> sinv s -> sinv (iset_length s l).
Proof.
  intros s l D (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13).
  unfold sinv. cbv zeta.
  refine (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj _ (conj _ (conj _ (conj _ (conj _ (conj B12 B13))))))))))));
    change (is_mode (iset_length s l)) with (is_mode s); intros E; exfalso;
    [| | | | destruct E as [E | E]]; rewrite E in D; cbv in D; discriminate D.
Qed.

Lemma pinvc_wl : forall NI NO WN TOT0 w l, InflateHmBridge.live_mode (is_mode (w_s w)) = false -> 0 <= l < 2 ^ 32 ->
  pinvc NI NO WN TOT0 w -> pinvc NI NO WN TOT0 (InflateHmBridge.wl w l).
Proof.
  intros NI NO WN TOT0 [s c r] l D L (N & LR & SI & XI & BC & CI & WC).
  change (InflateHmBridge.wl (mkW s c r) l) with (mkW (iset_length s l) c r). cbn [w_s] in D.
  apply LRNGq_iff in LR. destruct LR as (SR & CI0 & RI0 & WI0 & CR0).
  split; [exact N|].
  split; [apply LRNGq_iff; split; [exact (SRNGq_len s l SR L)|]; split; [exact CI0|]; split; [exact RI0|]; split; [exact WI0 | exact CR0]|].
  split; [exact (sinv_len s l D SI)|].
  split; [exact XI|]. split; [exact BC|]. split; [exact CI | exact WC].
Qed.

Lemma PHI_wl : forall w l, PHI (InflateHmBridge.wl w l) = PHI w.
Proof. intros [s c r] l. reflexivity. Qed.

(* ---- the head-erased state and the two relations ---- *)
Lemma whd_wl : forall w h l, whd (InflateHmBridge.wl w l) h = InflateHmBridge.wl (whd w h) l.
Proof. intros [s c r] h l. reflexivity. Qed.

Lemma whd_self : forall u h, is_head (w_s u) = h -> whd (whd u 0) h = u.
Proof. intros [[] c r] h E. cbn in E. subst. reflexivity. Qed.

Lemma sr_head0 : forall s, SRNGq s -> is_head s = 0.
Proof.
  intros s (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
            & _ & E & _). exact E.
Qed.

Lemma pinvc_head0 : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> is_head (w_s w) = 0.
Proof. intros NI NO WN TOT0 [s c r] (_ & LR & _). apply LRNGq_iff in LR. exact (sr_head0 s (proj1 LR)). Qed.

Lemma pinvc_put0 : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> 0 <= ir_put (w_r w).
Proof.
  intros NI NO WN TOT0 [s c r] (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & RI & _).
  destruct RI as (_ & _ & _ & P0 & _). exact P0.
Qed.

(** what the plain step's result keeps, in all three cases: its head is 0 and its put is at most NO *)
Lemma apostc_res : forall NI NO WN TOT0 w res, apostc NI NO WN TOT0 w res ->
  is_head (w_s (ares_w res)) = 0 /\ ir_put (w_r (ares_w res)) <= NO.
Proof.
  intros NI NO WN TOT0 w [a [s c r] | [s c r] | rc [s c r]] A; cbn [apostc ares_w w_s w_r] in *;
    [destruct A as ((_ & LR & _) & _) | destruct A as (LR & _) | destruct A as (LR & _)];
    apply LRNGq_iff in LR; destruct LR as (SR & _ & RI & _); destruct RI as (_ & _ & _ & P0 & L0 & PL & _);
    (split; [exact (sr_head0 s SR) | lia]).
Qed.

Lemma srel_whd0 : forall u1 w2 h, InflateHmBridge.srel u1 (whd w2 h) -> is_head (w_s w2) = 0 ->
  whd u1 0 = w2 \/ (exists l, whd u1 0 = InflateHmBridge.wl w2 l /\ InflateHmBridge.live_mode (is_mode (w_s w2)) = false
                              /\ 0 <= l < 2 ^ 32).
Proof.
  intros u1 w2 h [E | (l & E & D & L)] H0; subst u1.
  - left. exact (whd_whd0 w2 h H0).
  - right. exists l. split; [rewrite whd_wl, (whd_whd0 w2 h H0); reflexivity|]. split; [exact (proj1 D) | exact L].   (* F1: dead is a pair *)
Qed.

(* ---- the header keeps its buffers: hctx6, hfit and the footprint at every step ---- *)
Lemma obuf_kept_hbuf : forall o o', ZiHdKept.hbuf_kept o o' -> obuf_kept o o'.
Proof.
  intros o [l'|] K; [| exact I]. destruct K as (l & E & Hl). exists l. split; [exact E | unfold zlength; rewrite Hl; reflexivity].
Qed.

Lemma sep_kept : forall H p o o', obuf_kept o o' ->
  sep H 80 (match o with Some _ => p | None => H end) (match o with Some l => zlength l | None => 0 end) ->
  sep H 80 (match o' with Some _ => p | None => H end) (match o' with Some l => zlength l | None => 0 end).
Proof. intros H p o [l'|] K S; [destruct K as (l & -> & E); rewrite E; exact S | unfold sep; lia]. Qed.

Lemma fit_kept : forall o o' mx, obuf_kept o o' -> obuf_fit o mx -> obuf_fit o' mx.
Proof. intros o [l'|] mx K F; [destruct K as (l & -> & E); cbn in *; lia | exact I]. Qed.

Lemma osep_kept : forall p o q o2 o' o2', obuf_kept o o' -> obuf_kept o2 o2' -> obuf_sep p o q o2 -> obuf_sep p o' q o2'.
Proof.
  intros p o q o2 [l'|] [l2'|] K1 K2 S; cbn; try exact I.
  destruct K1 as (l & -> & E1). destruct K2 as (l2 & -> & E2). cbn in S. rewrite E1, E2. exact S.
Qed.

Lemma hfp6_kept3 : forall H hb g g', obuf_kept (gzh_extra g) (gzh_extra g') -> obuf_kept (gzh_name g) (gzh_name g') ->
  obuf_kept (gzh_comment g) (gzh_comment g') -> forall x, hfp6 H hb g' x -> hfp6 H hb g x.
Proof.
  intros H hb g g' KX KN KC x [A|[A|[A|A]]]; [left; exact A | right; left; exact (obuf_in_kept _ _ _ _ KX A)
                                        | right; right; left; exact (obuf_in_kept _ _ _ _ KN A)
                                        | right; right; right; exact (obuf_in_kept _ _ _ _ KC A)].
Qed.

Lemma hctx6_kept3 : forall v hb g g', obuf_kept (gzh_extra g) (gzh_extra g') -> obuf_kept (gzh_name g) (gzh_name g') ->
  obuf_kept (gzh_comment g) (gzh_comment g') -> gzh_extra_max g' = gzh_extra_max g -> gzh_name_max g' = gzh_name_max g ->
  gzh_comm_max g' = gzh_comm_max g -> hctx6 v hb g -> hctx6 v hb g'.
Proof.
  intros v hb g g' KX KN KC EX EN EC (HF & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
  unfold hctx6. rewrite EX, EN, EC.
  split; [intros x Hx; exact (HF x (hfp6_kept3 _ hb g g' KX KN KC x Hx))|].
  split; [exact (sep_kept _ _ _ _ KX S1)|]. split; [exact (sep_kept _ _ _ _ KN S2)|]. split; [exact (sep_kept _ _ _ _ KC S3)|].
  split; [exact (fit_kept _ _ _ KX F1)|]. split; [exact (fit_kept _ _ _ KN F2)|]. split; [exact (fit_kept _ _ _ KC F3)|].
  split; [exact (osep_kept _ _ _ _ _ _ KX KN P1)|]. split; [exact (osep_kept _ _ _ _ _ _ KX KC P2)|].
  exact (osep_kept _ _ _ _ _ _ KN KC P3).
Qed.

Lemma hshort_of_hrep6 : forall M H hb g, hrep6 M H hb g -> ZiHdKept.hshort g.
Proof.
  intros M H hb g HR. unfold hrep6 in HR.
  destruct HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & X1 & X2 & X3).
  unfold ZiHdKept.hshort, ZiHdKept.bshort.
  repeat split;
    [destruct (gzh_extra g) as [l|] | destruct (gzh_name g) as [l|] | destruct (gzh_comment g) as [l|]];
    cbn in *; try exact I;
    match goal with X : _ /\ _ /\ zlength ?l < _ /\ _ |- _ => destruct X as (_ & _ & Z & _); unfold zlength in Z; lia end.
Qed.

(** the header relation of the loop: g0 at the call's entry, g now *)
Lemma hctx6_hrel : forall v hb g0 g M, hctx6 v hb g0 -> ZiHdKept.hrel g0 g -> hrep6 M (cv_hd v) hb g -> hctx6 v hb g.
Proof.
  intros v hb g0 g M HC K HR.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrep6 _ _ _ _ HR)) as (KX & KN & KC & EX & EN & EC).
  exact (hctx6_kept3 v hb g0 g (obuf_kept_hbuf _ _ KX) (obuf_kept_hbuf _ _ KN) (obuf_kept_hbuf _ _ KC) EX EN EC HC).
Qed.

Lemma hfp6_hrel : forall H hb g0 g M, ZiHdKept.hrel g0 g -> hrep6 M H hb g -> forall x, hfp6 H hb g x -> hfp6 H hb g0 x.
Proof.
  intros H hb g0 g M K HR.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrep6 _ _ _ _ HR)) as (KX & KN & KC & _).
  exact (hfp6_kept3 H hb g0 g (obuf_kept_hbuf _ _ KX) (obuf_kept_hbuf _ _ KN) (obuf_kept_hbuf _ _ KC)).
Qed.

Lemma MFRAMEH_widen : forall v hb g g0 p0 p1 M M', (forall x, hfp6 (cv_hd v) hb g x -> hfp6 (cv_hd v) hb g0 x) ->
  MFRAMEH v hb g p0 p1 M M' -> MFRAMEH v hb g0 p0 p1 M M'.
Proof.
  intros v hb g g0 p0 p1 M M' Hs (A & B & Cc). split; [exact A|]. split; [exact B|].
  intros x N1 N2 N3 N4 N5. apply Cc; try assumption. intros Hx. exact (N5 (Hs _ Hx)).
Qed.

(* ---- F3 (          , 10-31): the buffers cleared so far keep the entry's bytes, so the frame narrows to the final
   record. A step clears only a buffer it finds at its entry bytes (InflHdOrd.clear_entry), whose bytes the step keeps
   (harm_post's CLRS); a buffer already gone is outside the step's footprint ---- *)
Lemma obuf6_same : forall M M' p l, obuf6 M p (Some l) -> obuf6 M' p (Some l) ->
  forall x : word, p <= bv_unsigned x < p + zlength l -> M' x = M x.
Proof.
  intros M M' p l (P0 & P1 & _ & _ & _ & P5 & P6) (_ & _ & _ & _ & _ & Q5 & Q6) x Hx.
  pose proof (P5 (bv_unsigned x - p) ltac:(lia)) as C1. pose proof (Q5 (bv_unsigned x - p) ltac:(lia)) as C2.
  replace (p + 1 * (bv_unsigned x - p)) with (bv_unsigned x) in C1, C2 by lia.
  unfold cell in C1, C2. cbn [rdn Z_to_le_bytes] in C1, C2. unfold zw in C1, C2. rewrite Z_to_bv_bv_unsigned in C1, C2.
  pose proof (P6 x Hx) as N1. pose proof (Q6 x Hx) as N2.
  destruct (M x) as [b|]; [| exfalso; exact (N1 eq_refl)]. destruct (M' x) as [b'|]; [| exfalso; exact (N2 eq_refl)].
  cbn in C1, C2. injection C1 as C1. injection C2 as C2. rewrite <- C2 in C1. congruence.
Qed.

Lemma obuf_in_dec : forall p o x, obuf_in p o x \/ ~ obuf_in p o x.
Proof. intros p [l|] x; cbn; [lia | right; intros []]. Qed.
Lemma hfp6_dec : forall H hb g x, hfp6 H hb g x \/ ~ hfp6 H hb g x.
Proof.
  intros H hb g x. unfold hfp6.
  assert (Hs : H <= x < H + 80 \/ ~ (H <= x < H + 80)) by lia.
  destruct (obuf_in_dec (hb_x hb) (gzh_extra g) x), (obuf_in_dec (hb_n hb) (gzh_name g) x),
    (obuf_in_dec (hb_c hb) (gzh_comment g) x); tauto.
Qed.

(** a buffer of g0 that g no longer has is outside g's footprint *)
Lemma hfp6_gone_x : forall v hb g0 g M x, hctx6 v hb g0 -> ZiHdKept.hrel g0 g -> hrep6 M (cv_hd v) hb g ->
  obuf_in (hb_x hb) (gzh_extra g0) x -> gzh_extra g = None -> ~ hfp6 (cv_hd v) hb g x.
Proof.
  intros v hb g0 g M x (_ & S1 & _ & _ & _ & _ & _ & P1 & P2 & _) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrep6 _ _ _ _ HR)) as (_ & KN & KC & _).
  apply obuf_kept_hbuf in KN. apply obuf_kept_hbuf in KC.
  destruct (gzh_extra g0) as [l|] eqn:E0; cbn in Hx, S1; [| contradiction]. unfold sep in S1.
  destruct Hf as [A | [A | [A | A]]]; [lia | rewrite E in A; exact A | |].
  - pose proof (obuf_in_kept _ _ _ _ KN A) as A0. destruct (gzh_name g0) as [ln|]; cbn in A0, P1; [unfold sep in P1; lia | exact A0].
  - pose proof (obuf_in_kept _ _ _ _ KC A) as A0. destruct (gzh_comment g0) as [lc|]; cbn in A0, P2; [unfold sep in P2; lia | exact A0].
Qed.
Lemma hfp6_gone_n : forall v hb g0 g M x, hctx6 v hb g0 -> ZiHdKept.hrel g0 g -> hrep6 M (cv_hd v) hb g ->
  obuf_in (hb_n hb) (gzh_name g0) x -> gzh_name g = None -> ~ hfp6 (cv_hd v) hb g x.
Proof.
  intros v hb g0 g M x (_ & _ & S2 & _ & _ & _ & _ & P1 & _ & P3) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrep6 _ _ _ _ HR)) as (KX & _ & KC & _).
  apply obuf_kept_hbuf in KX. apply obuf_kept_hbuf in KC.
  destruct (gzh_name g0) as [l|] eqn:E0; cbn in Hx, S2; [| contradiction]. unfold sep in S2.
  destruct Hf as [A | [A | [A | A]]]; [lia | | rewrite E in A; exact A |].
  - pose proof (obuf_in_kept _ _ _ _ KX A) as A0. destruct (gzh_extra g0) as [lx|]; cbn in A0, P1; [unfold sep in P1; lia | exact A0].
  - pose proof (obuf_in_kept _ _ _ _ KC A) as A0. destruct (gzh_comment g0) as [lc|]; cbn in A0, P3; [unfold sep in P3; lia | exact A0].
Qed.
Lemma hfp6_gone_c : forall v hb g0 g M x, hctx6 v hb g0 -> ZiHdKept.hrel g0 g -> hrep6 M (cv_hd v) hb g ->
  obuf_in (hb_c hb) (gzh_comment g0) x -> gzh_comment g = None -> ~ hfp6 (cv_hd v) hb g x.
Proof.
  intros v hb g0 g M x (_ & _ & _ & S3 & _ & _ & _ & _ & P2 & P3) K HR Hx E Hf.
  destruct (ZiHdKept.hrel_short g0 g K (hshort_of_hrep6 _ _ _ _ HR)) as (KX & KN & _ & _).
  apply obuf_kept_hbuf in KX. apply obuf_kept_hbuf in KN.
  destruct (gzh_comment g0) as [l|] eqn:E0; cbn in Hx, S3; [| contradiction]. unfold sep in S3.
  destruct Hf as [A | [A | [A | A]]]; [lia | | | rewrite E in A; exact A].
  - pose proof (obuf_in_kept _ _ _ _ KX A) as A0. destruct (gzh_extra g0) as [lx|]; cbn in A0, P2; [unfold sep in P2; lia | exact A0].
  - pose proof (obuf_in_kept _ _ _ _ KN A) as A0. destruct (gzh_name g0) as [ln|]; cbn in A0, P3; [unfold sep in P3; lia | exact A0].
Qed.

(** one buffer across one step *)
Lemma oclr_step : forall v hb g0 g M M2 put0 put1 p o0 o o1,
  hctx6 v hb g0 -> (forall x, obuf_in p o0 x -> hfp6 (cv_hd v) hb g0 x) ->
  (o = None -> forall x, obuf_in p o0 x -> ~ hfp6 (cv_hd v) hb g x) ->
  0 <= put0 -> put1 <= cv_NO v -> MFRAMEH v hb g put0 put1 M M2 ->
  oclr M p o0 o -> oclr M2 p o o1 -> (o <> None -> o1 = None -> o = o0) -> oclr M2 p o0 o1.
Proof.
  intros v hb g0 g M M2 put0 put1 p o0 o o1 HC Hin Hgone P0 P1 HF IH ST CE.
  destruct o1 as [l1|]; [exact I|]. cbn [oclr] in ST |- *.
  destruct o as [l|].
  - rewrite <- (CE ltac:(discriminate) eq_refl). exact ST.
  - cbn [oclr] in IH. destruct HF as (_ & Hg & HE). apply (obuf6_eqon M M2 p o0 IH); [| exact Hg].
    intros x Hx. destruct HC as (HCf & _). destruct (HCf _ (Hin _ Hx)) as (N1 & N2 & N3 & _ & N5 & _).
    apply HE; [exact N1 | exact N2 | exact N3 | lia | exact (Hgone eq_refl _ Hx)].
Qed.

Lemma CLRS_step : forall v hb g0 g g1 M M2 put0 put1,
  hctx6 v hb g0 -> ZiHdKept.hrel g0 g -> hrep6 M (cv_hd v) hb g -> 0 <= put0 -> put1 <= cv_NO v ->
  MFRAMEH v hb g put0 put1 M M2 -> CLRS hb g0 g M -> CLRS hb g g1 M2 ->
  (gzh_extra g <> None -> gzh_extra g1 = None -> gzh_extra g = gzh_extra g0) ->
  (gzh_name g <> None -> gzh_name g1 = None -> gzh_name g = gzh_name g0) ->
  (gzh_comment g <> None -> gzh_comment g1 = None -> gzh_comment g = gzh_comment g0) ->
  CLRS hb g0 g1 M2.
Proof.
  intros v hb g0 g g1 M M2 put0 put1 HC K HR P0 P1 HF (Ix & In & Ic) (Sx & Sn & Sc) Ex En Ec.
  split; [| split].
  - refine (oclr_step v hb g0 g M M2 put0 put1 _ _ _ _ HC (obuf_x_hfp v hb g0) _ P0 P1 HF Ix Sx Ex).
    intros E x Hx. exact (hfp6_gone_x v hb g0 g M x HC K HR Hx E).
  - refine (oclr_step v hb g0 g M M2 put0 put1 _ _ _ _ HC (obuf_n_hfp v hb g0) _ P0 P1 HF In Sn En).
    intros E x Hx. exact (hfp6_gone_n v hb g0 g M x HC K HR Hx E).
  - refine (oclr_step v hb g0 g M M2 put0 put1 _ _ _ _ HC (obuf_c_hfp v hb g0) _ P0 P1 HF Ic Sc Ec).
    intros E x Hx. exact (hfp6_gone_c v hb g0 g M x HC K HR Hx E).
Qed.

(** the frame over the entry record, narrowed to the final one *)
Lemma MFRAMEH_narrow : forall v hb g0 g' p0 p1 M M', hrep6 M (cv_hd v) hb g0 -> ZiHdKept.hrel g0 g' ->
  hrep6 M' (cv_hd v) hb g' -> MFRAMEH v hb g0 p0 p1 M M' -> CLRS hb g0 g' M' -> MFRAMEH v hb g' p0 p1 M M'.
Proof.
  intros v hb g0 g' p0 p1 M M' HR0 K HR' (A1 & A2 & A3) (Cx & Cn & Cc).
  split; [exact A1|]. split; [exact A2|].
  intros x N1 N2 N3 N4 N5.
  destruct (hfp6_dec (cv_hd v) hb g0 (bv_unsigned x)) as [Hin | Hout]; [| exact (A3 x N1 N2 N3 N4 Hout)].
  destruct (ZiHdKept.hrel_short g0 g' K (hshort_of_hrep6 _ _ _ _ HR')) as (KX & KN & KC & _).
  apply obuf_kept_hbuf in KX. apply obuf_kept_hbuf in KN. apply obuf_kept_hbuf in KC.
  pose proof (hrep6_obufs v M hb g0 HR0) as (Bx & Bn & Bc).
  destruct Hin as [S | [S | [S | S]]].
  - exfalso. apply N5. left. exact S.
  - destruct (gzh_extra g') as [l'|] eqn:E'.
    + exfalso. apply N5. right; left. rewrite E'. destruct KX as (l & E0 & EL). rewrite E0 in S. cbn in S |- *. lia.
    + cbn [oclr] in Cx. destruct (gzh_extra g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obuf6_same M M' (hb_x hb) l Bx Cx x S).
  - destruct (gzh_name g') as [l'|] eqn:E'.
    + exfalso. apply N5. right; right; left. rewrite E'. destruct KN as (l & E0 & EL). rewrite E0 in S. cbn in S |- *. lia.
    + cbn [oclr] in Cn. destruct (gzh_name g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obuf6_same M M' (hb_n hb) l Bn Cn x S).
  - destruct (gzh_comment g') as [l'|] eqn:E'.
    + exfalso. apply N5. right; right; right. rewrite E'. destruct KC as (l & E0 & EL). rewrite E0 in S. cbn in S |- *. lia.
    + cbn [oclr] in Cc. destruct (gzh_comment g0) as [l|] eqn:E0; [| cbn in S; contradiction].
      exact (obuf6_same M M' (hb_c hb) l Bc Cc x S).
Qed.

Lemma srel_put : forall a b, InflateHmBridge.srel a b -> ir_put (w_r a) = ir_put (w_r b).
Proof. intros a b [-> | (l & -> & _)]; [reflexivity | destruct b; reflexivity]. Qed.

(* ---- a plain mode under dispatch_h: InflateArms.dispatch on the head-erased state, the head and g put back ---- *)
Lemma dispatch_h_plain : forall iv flush u g, InflateHmBridge.is_hdr (is_mode (w_s u)) = false ->
  dispatch_h iv flush (u, g)
  = match dispatch iv flush u with ARun a u' => HRun a (u', g) | ALeave u' => HLeave (u', g) | ARet rc u' => HRet rc (u', g) end.
Proof.
  intros iv flush u g E. unfold InflateHmBridge.is_hdr in E. rewrite !Bool.orb_false_iff in E.
  destruct E as [[[[[[[[E1 E2] E3] E4] E5] E6] E7] E8] E9].
  unfold dispatch_h, hbind, hgs. cbn [fst]. cbv beta iota zeta.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. reflexivity.
Qed.

Lemma dispatch_h_plain_hd : forall iv flush u g H, is_head (w_s u) = H -> InflateHmBridge.is_hdr (is_mode (w_s u)) = false ->
  dispatch_h iv flush (u, g) = hres_of (dispatch iv flush (whd u 0)) H g.
Proof.
  intros iv flush u g H Hh E. rewrite (dispatch_h_plain iv flush u g E).
  assert (Eu : dispatch iv flush u = amap (fun w' => whd w' H) (dispatch iv flush (whd u 0))).
  { rewrite <- (hob_dispatch iv flush (whd u 0) H). rewrite (whd_self u H Hh). reflexivity. }
  rewrite Eu. destruct (dispatch iv flush (whd u 0)); reflexivity.
Qed.

(** the header step against the plain step from the head-erased state *)
Lemma hstep_rel : forall iv flush u g H, is_head (w_s u) = H ->
  InflateHmBridge.hrel (dispatch_h iv flush (u, g)) (amap (fun w' => whd w' H) (dispatch iv flush (whd u 0))).
Proof.
  intros iv flush u g H Hh. rewrite <- (hob_dispatch iv flush (whd u 0) H), (whd_self u H Hh).
  exact (InflateHmBridge.hsim_dispatch iv flush u u g (InflateHmBridge.srel_refl u)).
Qed.

Definition hres_hw (r : hres unit) : hw := match r with HRun _ x | HLeave x | HRet _ x => x end.

(** the loop's post with a header: loop_post on the head-erased state; the head stays H; the header g' at H, related
    to the entry's g0 (its buffers kept or cleared, the caps unchanged) *)
Definition hdl_post (v : icv) (w0 : iw) (hb : hbufs) (g0 : gz_header) (stop : istop) (x' : hw)
           (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
  (* zlib 1.4 (                 ): the machine's record (InflCtx6p.loop_stmt's note) *)
  loop_post v w0 stop (InflCallC.lfix stop (whd (fst x') 0)) R' M' /\ is_head (w_s (fst x')) = cv_hd v /\ hrep6 M' (cv_hd v) hb (snd x')
  /\ ZiHdKept.hrel g0 (snd x').

(** F3: the loop's post with the entry frame and CLRS, narrowed to the final record's frame *)
Lemma hloop_narrow : forall v w M hb g (Q : istop -> bvmap 5 word -> (word -> option byte) -> Prop) (r : istop * hw),
  hrep6 M (cv_hd v) hb g ->
  (let '(stop, x') := r in exists R' M', Q stop R' M' /\ hdl_post v w hb g stop x' R' M'
      /\ MFRAMEH v hb g (ir_put (w_r w)) (ir_put (w_r (fst x'))) M M' /\ CLRS hb g (snd x') M') ->
  let '(stop, x') := r in exists R' M', Q stop R' M' /\ hdl_post v w hb g stop x' R' M'
      /\ MFRAMEH v hb (snd x') (ir_put (w_r w)) (ir_put (w_r (fst x'))) M M'.
Proof.
  intros v w M hb g Q [stop x'] HR (R' & M' & HQ & HP & HMF & HCL). exists R', M'.
  split; [exact HQ|]. split; [exact HP|]. destruct HP as (_ & _ & HR' & HK').
  exact (MFRAMEH_narrow v hb g (snd x') _ _ M M' HR HK' HR' HMF HCL).
Qed.

(** the loop with a gz_header at cv_hd v <> 0; F3: the frame is over the final record snd x' *)
Definition hloop_stmt : Prop :=
  forall (v : icv) (w : iw) (R : bvmap 5 word) (M : word -> option byte) (hb : hbufs) (g : gz_header),
    ictx v -> cv_hd v <> 0 -> hctx6 v hb g -> ZiHdKept.hfit g ->
    ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w -> hrep6 M (cv_hd v) hb g ->
    let '(stop, x') := inf_loop_h ivar_16 (cv_flush v) (whd w (cv_hd v), g) in
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc (is_mode (w_s w)))) M s6p_rom) (mkst R' (Z_to_bv 64 (stop_pc stop)) M' s6p_rom)
      /\ hdl_post v w hb g stop x' R' M'
      /\ MFRAMEH v hb (snd x') (ir_put (w_r w)) (ir_put (w_r (fst x'))) M M'.

Section HLoop.
  Hypothesis ARMSN : forall m, HEAD <= m <= SYNC -> InflateHmBridge.is_hdr m = false -> arm_stmt m.
  Hypothesis HARMS : forall m, InflateHmBridge.is_hdr m = true -> harm_stmt m.
  Hypothesis DISPATCH : dispatch_okc_stmt.

  Definition mstep_h (flush : Z) (x : hw) : hw + (istop * hw) :=
    match dispatch_h ivar_16 flush x with
    | HRun _ x' => inl x'
    | HLeave x' => inr (SLeave, x')
    | HRet rc x' => inr (SRet rc, x')
    end.

  Lemma inf_loop_h_mstep : forall flush x,
    inf_loop_h ivar_16 flush x
    = iterZ (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64)) (mstep_h flush) (fun x => (SLeave, x)) x.
  Proof. reflexivity. Qed.

  (** one step, either kind of arm *)
  Lemma hdl_step : forall v u g R M hb,
    ictx v -> cv_hd v <> 0 -> hctx6 v hb g -> is_head (w_s u) = cv_hd v ->
    ENTRY v (whd u 0) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (whd u 0) -> hrep6 M (cv_hd v) hb g ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc (is_mode (w_s u)))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (whd u 0) hb g M (dispatch_h ivar_16 (cv_flush v) (u, g)) R' M' pc'.
  Proof.
    intros v u g R M hb C HH HC Hh HE P HR.
    pose proof (pinv_mode_range v (whd u 0) P) as Hm. change (is_mode (w_s (whd u 0))) with (is_mode (w_s u)) in Hm.
    destruct (InflateHmBridge.is_hdr (is_mode (w_s u))) eqn:Eh.
    - destruct (HARMS _ Eh v (whd u 0) R M hb g C HH HC eq_refl HE P HR) as (R' & M' & pc' & Hms & HP).
      rewrite (whd_self u (cv_hd v) Hh) in HP. exists R', M', pc'. split; [exact Hms | exact HP].
    - destruct (ARMSN _ Hm Eh v (whd u 0) R M C eq_refl HE P) as (R' & M' & pc' & Hms & HP).
      pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
      destruct (DISPATCH ivar_16 (cv_flush v) (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(lia) ltac:(lia) (whd u 0) P)
        as [_ A].
      destruct (apostc_res _ _ _ _ _ _ A) as (E0 & P1).
      rewrite (dispatch_h_plain_hd ivar_16 (cv_flush v) u g (cv_hd v) Hh Eh).
      exists R', M', pc'. split; [exact Hms|].
      exact (harm_post_of0 v hb g (whd u 0) _ M R' M' pc' HC E0 (pinvc_put0 _ _ _ _ _ P) P1 HR HP).
  Qed.

  Lemma hloop_sim_n : forall n v hb g0 u g R M,
    ictx v -> cv_hd v <> 0 -> hctx6 v hb g0 -> ZiHdKept.hfit g0 ->
    is_head (w_s u) = cv_hd v -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (whd u 0) -> PHI (whd u 0) < Z.of_nat n ->
    ENTRY v (whd u 0) R M -> hrep6 M (cv_hd v) hb g -> ZiHdKept.hrel g0 g ->
    InflHdOrd.HORD g0 (u, g) -> CLRS hb g0 g M ->   (* F3 *)
    let '(stop, x') := match iterK_nat n (mstep_h (cv_flush v)) (u, g) with inl x' => (SLeave, x') | inr r => r end in
    exists R' M',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc (is_mode (w_s u)))) M s6p_rom) (mkst R' (Z_to_bv 64 (stop_pc stop)) M' s6p_rom)
      /\ hdl_post v (whd u 0) hb g0 stop x' R' M'
      /\ MFRAMEH v hb g0 (ir_put (w_r u)) (ir_put (w_r (fst x'))) M M' /\ CLRS hb g0 (snd x') M'.
  Proof.
    induction n as [|n IH]; intros v hb g0 u g R M C HH HC0 HF0 Hh P Hphi HE HR HK HO HCL.
    { exfalso. pose proof (PHI_nonnegc _ _ _ _ _ P). lia. }
    cbn [iterK_nat]. unfold mstep_h at 1.
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (HC : hctx6 v hb g) by exact (hctx6_hrel v hb g0 g M HC0 HK HR).
    assert (HF : ZiHdKept.hfit g) by exact (ZiHdKept.hfit_hrel g0 g HF0 HK).
    destruct (DISPATCH ivar_16 (cv_flush v) (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) ltac:(lia) ltac:(lia) (whd u 0) P) as [_ A].
    pose proof (apostc_res _ _ _ _ _ _ A) as (_ & PB).
    pose proof (pinvc_put0 _ _ _ _ _ P) as Pu0. change (ir_put (w_r (whd u 0))) with (ir_put (w_r u)) in Pu0.
    destruct (hdl_step v u g R M hb C HH HC Hh HE P HR) as (R2 & M2 & pc2 & Hms2 & HPOST).
    pose proof (hstep_rel ivar_16 (cv_flush v) u g (cv_hd v) Hh) as REL.
    pose proof (ZiHdKept.hk_dispatch_h ivar_16 (cv_flush v) (u, g) I HF) as K1. cbn [snd] in K1.
    pose proof (InflHdOrd.HORD_step ivar_16 (cv_flush v) g0 (u, g) HO) as HO1.
    pose proof (InflHdOrd.clear_entry ivar_16 (cv_flush v) g0 (u, g) HO) as (CEx & CEn & CEc).
    destruct (dispatch_h ivar_16 (cv_flush v) (u, g)) as [[] [u1 g1] | [u1 g1] | rc [u1 g1]];
      destruct (dispatch ivar_16 (cv_flush v) (whd u 0)) as [[] w2 | w2 | rc2 w2];
      cbn [amap InflateHmBridge.hrel fst ZiHdKept.hres_hdr snd ares_w InflHdOrd.hdres_x] in REL, K1, PB, CEx, CEn, CEc;
      try contradiction.
    - (* run: the next arm, from u1 *)
      destruct REL as [_ S]. destruct A as [P2 Hlt].
      destruct HPOST as (Hpc & HE1 & HSB & HMF & Hh1 & HR1 & HCLs).
      pose proof (ZiHdKept.hrel_trans g0 g g1 HK K1) as HK1.
      assert (P1 : pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (whd u1 0) /\ PHI (whd u1 0) = PHI w2).
      { destruct (srel_whd0 u1 w2 (cv_hd v) S (pinvc_head0 _ _ _ _ _ P2)) as [E | (l & E & D & L)]; rewrite E;
          [split; [exact P2 | reflexivity] | split; [exact (pinvc_wl _ _ _ _ w2 l D L P2) | apply PHI_wl]]. }
      destruct P1 as [P1 EPHI].
      assert (Pb1 : ir_put (w_r u1) <= cv_NO v) by (rewrite (srel_put _ _ S); exact PB).
      pose proof (CLRS_step v hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs CEx CEn CEc)
        as HCL1.
      specialize (IH v hb g0 u1 g1 R2 M2 C HH HC0 HF0 Hh1 P1 ltac:(lia) HE1 HR1 HK1 HO1 HCL1). revert IH.
      destruct (iterK_nat n (mstep_h (cv_flush v)) (u1, g1)) as [x3|[stop x3]];
        intros (R3 & M3 & Hms3 & (HLP & Hh3 & HR3 & HK3) & HF3 & HCL3);
        exists R3, M3;
        (split; [eapply msteps_trans; [rewrite Hpc in Hms2; exact Hms2 | exact Hms3]|]);
        (split; [split; [| split; [exact Hh3 | split; [exact HR3 | exact HK3]]]|]);
        [ exact (loop_post_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocks_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEH_trans v hb g0 g0 _ _ _ M M2 M3 (MFRAMEH_widen v hb g g0 _ _ M M2 (hfp6_hrel _ hb g0 g M HK HR) HMF) HF3
                   (fun x X => X)) | exact HCL3]
        | exact (loop_post_reanchor v (whd u 0) (whd u1 0) _ _ R3 M3 (same_blocks_head _ _ 0 HSB) HLP)
        | split; [exact (MFRAMEH_trans v hb g0 g0 _ _ _ M M2 M3 (MFRAMEH_widen v hb g g0 _ _ M M2 (hfp6_hrel _ hb g0 g M HK HR) HMF) HF3
                   (fun x X => X)) | exact HCL3] ].
    - (* leave *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= cv_NO v) by (rewrite (srel_put _ _ REL); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEH_widen v hb g g0 _ _ M M2 (hfp6_hrel _ hb g0 g M HK HR) HMF)|].
      exact (CLRS_step v hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs CEx CEn CEc).
    - (* return *)
      destruct HPOST as (Hpc & HL & HMF & Hh1 & HR1 & HCLs). exists R2, M2.
      assert (Pb1 : ir_put (w_r u1) <= cv_NO v) by (rewrite (srel_put _ _ (proj2 REL)); exact PB).
      split; [rewrite Hpc in Hms2; exact Hms2|].
      split; [split; [exact HL|]; split; [exact Hh1|]; split; [exact HR1 | exact (ZiHdKept.hrel_trans g0 g g1 HK K1)]|].
      split; [exact (MFRAMEH_widen v hb g g0 _ _ M M2 (hfp6_hrel _ hb g0 g M HK HR) HMF)|].
      exact (CLRS_step v hb g0 g g1 M M2 (ir_put (w_r u)) (ir_put (w_r u1)) HC0 HK HR Pu0 Pb1 HMF HCL HCLs CEx CEn CEc).
  Qed.

  Theorem hloop_sim : hloop_stmt.
  Proof.
    intros v w R M hb g C HH HC HF HE HP HR.
    rewrite inf_loop_h_mstep, iterZ_nat. cbn [fst].
    pose proof (pinvc_head0 _ _ _ _ _ HP) as H0.
    pose proof (PHI_fuelc _ _ _ _ w HP) as Hf. pose proof (PHI_nonnegc _ _ _ _ w HP) as Hn.
    rewrite <- (whd_whd0 w (cv_hd v) H0) in HE, HP.
    pose proof (hloop_sim_n (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) v hb g (whd w (cv_hd v)) g R M
                  C HH HC HF eq_refl HP ltac:(rewrite (whd_whd0 w (cv_hd v) H0); lia) HE HR (ZiHdKept.hrel_refl g)
                  (InflHdOrd.HORD_entry g (whd w (cv_hd v))) (CLRS_noclr hb g g M (NOCLR_refl g))) as X.
    rewrite (whd_whd0 w (cv_hd v) H0) in X.
    (* F3: the frame narrows to the final record *)
    exact (hloop_narrow v w M hb g
             (fun stop R' M' => msteps DPImg.psegs (mkst R (Z_to_bv 64 (arm6p_pc (is_mode (w_s w)))) M s6p_rom)
                                       (mkst R' (Z_to_bv 64 (stop_pc stop)) M' s6p_rom)) _ HR X).
  Qed.
End HLoop.
End FXG.
