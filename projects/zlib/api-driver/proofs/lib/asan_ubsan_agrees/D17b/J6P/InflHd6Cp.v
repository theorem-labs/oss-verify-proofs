(*         P2-E13: J6U/InflHd6C.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 (c) (          ): inflate's call with a gz_header (cv_hd v <> 0), the part Infl6C.call_loop does at cv_hd v = 0:
   inflate's prologue (Infl6A.pro_run, which writes only the frame and the mode cell, so hrep6 holds across it) and the
   loop with the header (InflHdLoop.hloop_stmt). Infl6C is not edited. F3 (          , 10-31): call_loop_h's frame is
   over the loop's final record (hloop_stmt's, narrowed). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  Inflate InflateInv InflateInvKit InflateGarbBase InflateGarb InflateInvLoop InflateInvRun InflateInvApi InflateInvC
  GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import Infl6p.
Import InflLv Infl6A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit HarnessFacts InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePad InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdLoopp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ---- the model at the loop's exit: inflate_p's tail (InflateCall.inflate_p_W1M's match) ---- *)
Definition lvres (ans : option (blk * (Z -> Z))) (flush : Z) (stop : istop) (w : iw) : (inflate_state * ZRet) * option Z :=
  match stop with
  | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
  | SLeave => inf_leave_p ans flush w
  end.

Lemma iset_length_self : forall s, iset_length s (is_length s) = s.
Proof. intros []. reflexivity. Qed.

Lemma leave_need_len : forall flush s l c r, leave_need flush (iset_length s l) c r = leave_need flush s c r.
Proof. reflexivity. Qed.

Lemma leave_tail_len : forall flush s l c r,
  leave_tail flush (iset_length s l) c r = (iset_length (fst (leave_tail flush s c r)) l, snd (leave_tail flush s c r)).
Proof.
  intros flush s l c r. unfold leave_tail. cbv zeta.
  rewrite InflateHmBridge.total_len, InflateHmBridge.is_total_len.
  change (is_wrap (iset_length (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c)))) l))
    with (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))).
  match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst snd].
  - rewrite InflateHmBridge.ucb_len, InflateHmBridge.is_check_len, InflateHmBridge.check_len. reflexivity.
  - reflexivity.
Qed.

(** inflate_p's leave at another length: the state at that length, the rest unchanged *)
Lemma inf_leave_p_len : forall ans flush w l,
  inf_leave_p ans flush (InflateHmBridge.wl w l)
  = ((iset_length (fst (fst (inf_leave_p ans flush w))) l, snd (fst (inf_leave_p ans flush w))), snd (inf_leave_p ans flush w)).
Proof.
  intros ans flush w l. unfold inf_leave_p. rewrite InflateHmBridge.lob_RESTORE.
  generalize (RESTORE w) as w0. intros [s c r]. unfold InflateHmBridge.wl. cbn [w_s w_c w_r].
  rewrite leave_need_len.
  change (is_window_blk (iset_length s l)) with (is_window_blk s).
  destruct (leave_need flush s c r); [destruct (is_window_blk s) as [b|]; [| destruct ans as [[b g]|]] |]; cbn [fst snd].
  - rewrite InflateHmBridge.uw_core_len, leave_tail_len. reflexivity.
  - rewrite InflateHmBridge.uw_fresh_len, InflateHmBridge.uw_core_len, leave_tail_len.
    change (is_wbits (iset_length s l)) with (is_wbits s). reflexivity.
  - rewrite InflateHmBridge.mode_len. change (is_wbits (iset_length s l)) with (is_wbits s). reflexivity.
  - rewrite leave_tail_len. reflexivity.
Qed.

Lemma lvres_len : forall ans flush stop w l,
  lvres ans flush stop (InflateHmBridge.wl w l)
  = ((iset_length (fst (fst (lvres ans flush stop w))) l, snd (fst (lvres ans flush stop w))), snd (lvres ans flush stop w)).
Proof. intros ans flush [|rc] w l; [apply inf_leave_p_len | reflexivity]. Qed.

(** the tail keeps the length, and the mode or sets MEM *)
Lemma lvres_length : forall ans flush stop w, is_length (fst (fst (lvres ans flush stop w))) = is_length (w_s w).
Proof.
  intros ans flush stop w. pose proof (lvres_len ans flush stop w (is_length (w_s w))) as E.
  rewrite InflateHmBridge.wl_self in E. apply (f_equal (fun x => is_length (fst (fst x)))) in E. cbn [fst snd] in E.
  rewrite InflateHmBridge.is_length_len in E. exact E.
Qed.

Lemma leave_tail_mode : forall flush s c r, is_mode (fst (leave_tail flush s c r)) = is_mode s.
Proof. intros flush s c r. unfold leave_tail. cbv zeta. match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity. Qed.

Lemma lvres_mode : forall ans flush stop w,
  is_mode (fst (fst (lvres ans flush stop w))) = is_mode (w_s w) \/ is_mode (fst (fst (lvres ans flush stop w))) = MEM.
Proof.
  intros ans flush [|rc] w; [| left; reflexivity]. cbn [lvres]. unfold inf_leave_p.
  assert (ER : is_mode (w_s (RESTORE w)) = is_mode (w_s w)) by (destruct w as [s c r]; reflexivity).
  revert ER. generalize (RESTORE w) as w0. intros [s c r] ER0. cbn [w_s w_c w_r] in *.
  destruct (leave_need flush s c r); [destruct (is_window_blk s) as [b|]; [| destruct ans as [[b g]|]] |]; cbn [fst snd].
  - left. rewrite leave_tail_mode. destruct (InflateHmBridge.uw_core_fields s (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c)))
      as (_ & _ & _ & _ & _ & _ & Em & _). rewrite Em. exact ER0.
  - left. rewrite leave_tail_mode.
    destruct (InflateHmBridge.uw_core_fields (uw_fresh s b g) (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out r - ic_avail_out c)))
      as (_ & _ & _ & _ & _ & _ & Em & _). rewrite Em. exact ER0.
  - right. reflexivity.
  - left. rewrite leave_tail_mode. exact ER0.
Qed.

Lemma LRNGq_len : forall NI NO WN TOT0 s c r l, 0 <= l < 2 ^ 32 ->
  LRNGq NI NO WN TOT0 (mkW s c r) -> LRNGq NI NO WN TOT0 (mkW (iset_length s l) c r).
Proof.
  intros NI NO WN TOT0 s c r l L LR. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  apply LRNGq_iff. split; [exact (SRNGq_len s l SR L)|]. split; [exact CI|]. split; [exact RI|]. split; [exact WI | exact CR].
Qed.

(** the header run against the plain one, from the padded entry (InflateHmBridge.hsim_loop, InflatePHead.inf_loop_head,
    InflatePad.inf_loop_pad): same stop; the header side's record (head erased) is the plain one at a length L, which is
    the plain length or (in a dead mode) a u32 *)
Lemma wpad_wl : forall w l, wpad (InflateHmBridge.wl w l) = InflateHmBridge.wl (wpad w) l.
Proof. intros [s c r] l. reflexivity. Qed.

(* zlib 1.4 (                 , the     's        (b) of       ; STATEMENT EDIT): at the NEED_DICT stop 1.4 writes
   total_in, and the padded run's total_in is not the plain one (InflatePad.inf_loop_pad_nd). So the plain record
   comes with SOME total_in t (InflatePad.inf_loop_pad_ex), which is the plain one off the NEED_DICT stop. *)
Lemma wl_tin_self : forall w t,
  InflateHmBridge.wl (InflatePad.tin_set w t) (is_length (w_s w)) = InflatePad.tin_set w t.
Proof. intros [[] c r] t. reflexivity. Qed.
Lemma ws_tin_pad : forall w t, w_s (wpad (InflatePad.tin_set w t)) = w_s w.
Proof. intros [s c r] t. reflexivity. Qed.

(*                   (later the same day): the statement is back to the 1.3.1 shape, one `exists L`, with the padded
   run's final record spelled InflCallC.wpadS (wpad but at SRet Z_NEED_DICT), so that the citers' `rewrite EL0` works
   and InflCallC.lfix_wpadS then gives the machine's record. *)
Lemma wl_wpadS : forall stop w l,
  InflateHmBridge.wl (InflCallC.wpadS stop w) l = InflCallC.wpadS stop (InflateHmBridge.wl w l).
Proof.
  intros [|rc] [s c r] l; cbn [InflCallC.wpadS]; [reflexivity|]. destruct (rc =? Z_NEED_DICT); reflexivity.
Qed.
Lemma ws_wpadS : forall stop w, w_s (InflCallC.wpadS stop w) = w_s w.
Proof.
  intros [|rc] [s c r]; cbn [InflCallC.wpadS]; [reflexivity|]. destruct (rc =? Z_NEED_DICT); reflexivity.
Qed.
Lemma wl_self : forall w, InflateHmBridge.wl w (is_length (w_s w)) = w.
Proof. intros [[] c r]. reflexivity. Qed.
Lemma wr_wpadS : forall stop w, w_r (InflCallC.wpadS stop w) = w_r (wpad w).
Proof.
  intros [|rc] [s c r]; cbn [InflCallC.wpadS]; [reflexivity|]. destruct (rc =? Z_NEED_DICT); reflexivity.
Qed.

Lemma hdl_loop_rel : forall flush W H g, is_head (w_s (snd (inf_loop ivar_16 flush W))) = 0 ->
  fst (inf_loop_h ivar_16 flush (whd (wpad W) H, g)) = fst (inf_loop ivar_16 flush W)
  /\ exists L, whd (fst (snd (inf_loop_h ivar_16 flush (whd (wpad W) H, g)))) 0
               = InflCallC.wpadS (fst (inf_loop ivar_16 flush W)) (InflateHmBridge.wl (snd (inf_loop ivar_16 flush W)) L)
       /\ (L = is_length (w_s (snd (inf_loop ivar_16 flush W)))
           \/ (InflateHmBridge.live_mode (is_mode (w_s (snd (inf_loop ivar_16 flush W)))) = false /\ 0 <= L < 2 ^ 32)).
Proof.
  intros flush W H g H0.
  destruct (InflateHmBridge.hsim_loop ivar_16 flush (whd (wpad W) H) (whd (wpad W) H) g (InflateHmBridge.srel_refl _)) as [E S].
  rewrite (inf_loop_head ivar_16 flush (wpad W) H), (InflCallC.padc_proof ivar_16 flush W) in E, S. cbn [fst snd] in E, S.
  split; [exact E|].
  assert (H0t : is_head (w_s (InflCallC.wpadS (fst (inf_loop ivar_16 flush W)) (snd (inf_loop ivar_16 flush W)))) = 0)
    by (rewrite ws_wpadS; exact H0).
  destruct (srel_whd0 _ (InflCallC.wpadS (fst (inf_loop ivar_16 flush W)) (snd (inf_loop ivar_16 flush W))) H S H0t)
    as [E1 | (l & E1 & D & L)].
  - exists (is_length (w_s (snd (inf_loop ivar_16 flush W)))).
    split; [rewrite E1, wl_self; reflexivity | left; reflexivity].
  - exists l. rewrite ws_wpadS in D.
    split; [rewrite E1, wl_wpadS; reflexivity | right; split; [exact D | exact L]].
Qed.

(** after the loop, inflate writes only its frame, the state, the z_stream, the output and the window: hrep6 holds *)
Lemma hrep6_frame6 : forall v hb g M2 M' p, hctx6 v hb g -> hrep6 M2 (cv_hd v) hb g -> (forall x, M2 x <> None -> M' x <> None) ->
  (forall x : word,
     ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
     ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + p) ->
     ~ (cv_WN v <> 0 /\ cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v) -> M' x = M2 x) ->
  0 <= p <= cv_NO v -> hrep6 M' (cv_hd v) hb g.
Proof.
  intros v hb g M2 M' p HC HR Hg HE Hp.
  apply (hrep6_agree [(cv_sp v - INF_FRAME - INF_SCRATCH, INF_FRAME + INF_SCRATCH); (cv_S v, 7176); (cv_ZP v, 112);
                      (cv_P0 v, p); (cv_WB v, cv_WN v)] M2 M' (cv_hd v) hb g HR).
  - intros x Hx. cbn [in_franges] in Hx.
    apply HE; intros Y; apply Hx;
      [left; lia | right; left; exact Y | right; right; left; exact Y | right; right; right; left; exact Y
      | right; right; right; right; left; exact (proj2 Y)].
  - exact Hg.
  - intros x Hin Hfp. destruct HC as (HCf & _). destruct (HCf x Hfp) as (N1 & N2 & N3 & N4 & N5 & N6). cbn [in_franges] in Hin.
    destruct Hin as [A|[A|[A|[A|[A|[]]]]]]; [apply N1; lia | exact (N2 A) | exact (N3 A) | apply N5; lia | exact (N6 A)].
Qed.

Section CallH.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis HLOOP : hloop_stmt.

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation TOT0 := (cv_TOT0 v).

  (** Infl6C.call_loop with a gz_header: the prologue, then the loop over (whd w H, g) *)
  Lemma call_loop_h : forall s (c : icall) M hb g,
    CMEM v s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = NI - IPAD -> ic_avail_out c = NO -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    LX v (W1Mp s c) -> pinvc NI NO WN TOT0 (W1Mp s c) ->
    cv_hd v <> 0 -> hctx6 v hb g -> ZiHdKept.hfit g -> hrep6 M (cv_hd v) hb g ->
    let '(stop, x') := inf_loop_h ivar_16 (cv_flush v) (whd (W1Mp s c) (cv_hd v), g) in
    exists R2 M2,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R2 (Z_to_bv 64 (stop_pc stop)) M2 s6p_rom)
      /\ hdl_post v (W1Mp s c) hb g stop x' R2 M2
      /\ (forall x, M x <> None -> M2 x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put (w_r (fst x'))) ->
            ~ hfp6 (cv_hd v) hb (snd x') (bv_unsigned x) ->   (* F3: the final record's footprint *)
            M2 x = M x).
  Proof.
    intros s c M hb g HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 HX HP HH HC HF HR.
    destruct (pro_run v C s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11)
      as (R1 & M1 & Hms1 & HM1 & HRC1 & HF1 & HV1 & G26 & AG1 & Gr1).
    assert (HE1 : ENTRY v (W1Mp s c) R1 M1).
    { split; [exact HM1|]. split; [exact HRC1|]. split; [exact HX|]. split; [exact HF1|]. split; [exact HV1|]. intros _; exact G26. }
    pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS.
    assert (HR1 : hrep6 M1 (cv_hd v) hb g).
    { apply (hrep6_agree _ M M1 (cv_hd v) hb g HR AG1 Gr1). intros x Hin Hfp. destruct HC as (HCf & _).
      destruct (HCf x Hfp) as (N1 & N2 & _). cbn [in_franges] in Hin. unfold INF_FRAME, INF_SCRATCH in *. lia. }
    pose proof (HLOOP v (W1Mp s c) R1 M1 hb g C HH HC HF HE1 HP HR1) as L.
    destruct (inf_loop_h ivar_16 (cv_flush v) (whd (W1Mp s c) (cv_hd v), g)) as [stop x'].
    destruct L as (R2 & M2 & Hms2 & HLP & HMF).
    exists R2, M2. split.
    { eapply msteps_trans; [exact Hms1|]. change (w_s (W1Mp s c)) with (s_entryM s) in Hms2. exact Hms2. }
    split; [exact HLP|].
    destruct HMF as (_ & Hg2 & HE2). split; [intros x Hx; apply Hg2, Gr1, Hx|].
    intros x N1 N2 N3 N4 N5. unfold INF_FRAME, INF_SCRATCH in *.
    rewrite (HE2 x); [| lia | exact N2 | exact N3 | change (ir_put (w_r (W1Mp s c))) with (ic_next_out c); rewrite Hno; lia | exact N5].
    apply AG1. intros [Hin|[Hin|Hin]]; [cbn in Hin; lia | cbn in Hin; lia | exact Hin].
  Qed.
End CallH.
End FXG.
