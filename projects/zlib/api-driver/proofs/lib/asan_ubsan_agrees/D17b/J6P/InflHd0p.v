(*         P2-E13: J6U/InflHd0.v ported to the plain image by renames (                  ), then P's frame in
   LMEM_agree_far (                    iframe6p's 13 conjuncts, saved slots in [120, 224), no lm_leftc). *)
(* E13 remainder (          ): the frame lemmas of the header arms. A store into the gz_header's footprint keeps LMEM /
   RETC (the footprint is apart from everything LMEM reads), and a run in MFRAME keeps hrep6 (the footprint is apart from
   MFRAME's regions); MFRAMEH composes the two. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Far.
  Variable v : icv.
  Hypothesis C : ictx v.

  (** a range apart from everything LMEM / RETC read and from the read-only image *)
  Definition far6 (F : franges) : Prop :=
    forall x, in_franges F x ->
      ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= x < cv_sp v) /\ ~ (cv_S v <= x < cv_S v + 7176)
      /\ ~ (cv_ZP v <= x < cv_ZP v + 112) /\ ~ (cv_I0 v <= x < cv_I0 v + cv_NI v)
      /\ ~ (cv_P0 v <= x < cv_P0 v + cv_NO v) /\ ~ (cv_WB v <= x < cv_WB v + cv_WN v)
      /\ ~ (ROD6P_LO <= x < ROD6P_HI).

  Lemma LMEM_agree_far : forall F s c r M M',
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> far6 F ->
    agree_out F M M' -> (forall x, M x <> None -> M' x <> None) ->
    LMEM v (mkW s c r) M'.
  Proof.
    intros F s c r M M' HM Hput Hfar Hag Hg.
    open_ictx C. open_lmem HM.
    assert (DJ : forall a n, (forall x, a <= x < a + n -> ~ in_franges F x) -> disj_franges F a n) by (intros a n H; exact H).
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros Hin. destruct (Hfar _ Hin) as (_ & _ & _ & _ & _ & _ & N). exact (N Hx).
    - unfold is6_scalars in *. eapply (fields_agree_out DPImg.psegs _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag);
        [| lia | unfold is6_SIZE; lia].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & N & _). apply N. unfold is6_SIZE in Hx. lia.
    - eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact Mlens].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & N & _). apply N. lia.
    - eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact Mwork].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & N & _). apply N. lia.
    - eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact Mcodes].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & N & _). apply N. lia.
    - intros Hwn. eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact (Mwin Hwn)].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & _ & _ & _ & _ & N & _). apply N. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact Minp].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & _ & _ & N & _). apply N. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      eapply (cells_agree_out _ _ M M'); [exact Hag | | cbn; lia | lia | lia | exact Mout].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & _ & _ & _ & N & _). apply N. lia.
    - eapply (izs6p_agree v C); [exact Mzs | exact Hag |].
      intros x Hx Hin. destruct (Hfar _ Hin) as (_ & _ & N & _). apply N. lia.
    - unfold iframe6p in *. unfold INF_FRAME in *.
      destruct Mfr as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0).
      assert (DF : forall a n, cv_sp v - 224 <= a -> a + n <= cv_sp v -> disj_franges F a n).
      { intros a n H1 H2 x Hx Hin. destruct (Hfar _ Hin) as (N & _). apply N. unfold INF_FRAME, INF_SCRATCH. lia. }
      split.
      { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
        assert (Ho : 120 <= o /\ o + 8 <= 224)
          by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
        eapply (cell_agree_out _ _ M M'); [exact Hag | apply DF; lia | lia | cbn; lia | exact X]. }
      repeat match goal with |- _ /\ _ => split end;
        (eapply (cell_agree_out _ _ M M'); [exact Hag | apply DF; lia | lia | cbn; lia | assumption]).
    - unfold INF_FRAME in *. eapply (cell_agree_out _ _ M M'); [exact Hag | | lia | cbn; lia | exact Moutc].
      intros x Hx Hin. destruct (Hfar _ Hin) as (N & _). apply N. unfold INF_FRAME, INF_SCRATCH. cbn in Hx. lia.
    - intros x Hx. apply Hg. apply Mmap_f. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_Z. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_S. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_P. exact Hx.
    - intros Hwn x Hx. apply Hg. apply (Mmap_W Hwn). exact Hx.
  Qed.

  Lemma RETC_agree_far : forall F w M M', RETC v w M -> far6 F -> agree_out F M M' -> RETC v w M'.
  Proof.
    intros F w M M' H Hfar Hag. pose proof (ic_sp _ C) as Csp. unfold RETC, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    eapply (cell_agree_out _ _ M M'); [exact Hag | | lia | cbn; lia | exact H].
    intros x Hx Hin. destruct (Hfar _ Hin) as (N & _). apply N. unfold INF_FRAME, INF_SCRATCH. cbn in Hx. lia.
  Qed.
End Far.
End FXG.
