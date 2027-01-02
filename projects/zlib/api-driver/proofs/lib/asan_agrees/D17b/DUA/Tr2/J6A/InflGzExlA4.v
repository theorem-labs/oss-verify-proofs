(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the model at EXLEN's seam into EXTRA. exl_pre is arm_EXLEN without
   its tail call arm_EXTRA; P_EXLEN_pre is InfcArms2.P_EXLEN's proof with the tail's chain_tail P_EXTRA replaced by
   arun_post, so the state handed to EXTRA's core keeps pinvc (EXTRA's core takes it,                /               ).
   exl_pre_skip / exl_pre_run are U's InflGzExlM.arm_EXLEN_skip_run / _run for it. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac. (*      step 1 (           ): text-local *)

(** arm_EXLEN up to mode := EXTRA *)
Definition exl_pre : AM unit :=
  do s <- gs (fun s => s) ;
  (if negb (Z.land (is_flags s) 1024 =? 0) then
     NEEDBITS 16 ;;
     do hold <- HOLD ;
     us (fun s => iset_length s (wrap32 hold)) ;;
     (if hcrc_on s then CRC2 hold else aret tt) ;;
     INITBITS
   else aret tt) ;;
  set_mode EXTRA.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma exl_pre_skip : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  exl_pre (mkW s c r) = ARun tt (mkW (iset_mode s EXTRA) c r).
Proof.
  intros s c r Hf. unfold exl_pre. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota. rewrite set_mode_eq. reflexivity.
Qed.

Lemma exl_pre_run : forall s c r r1, Z.land (is_flags s) 1024 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  exl_pre (mkW s c r)
  = ARun tt (mkW (iset_mode (InflGzExlM.el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hf HN. unfold exl_pre. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota. mstep1 HOLD_eq. mstep1 us_eq. unfold InflGzExlM.el_s1.
  destruct (hcrc_on s).
  - unfold CRC2. mstep1 us_eq. rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). rewrite INITBITS_eq. cbv beta iota. rewrite set_mode_eq. reflexivity.
Qed.
End FXG.

Section Inv.
  Variables (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Local Notation apostc := (apostc NI NO WN TOT0).

  Lemma P_EXLEN_pre : forall w, pinvc w -> is_mode (w_s w) = EXLEN -> apostc w (exl_pre w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold exl_pre. wred.
    destruct (Z.eqb_spec (Z.land f_flags 1024) 0) as [HF|HF]; bsimp; wred.
    1:{ cbn [apostc]. arun_post. }
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (wrap32_range ho1) as WL.
    (*      (           ): the two branches in their own sentences (the same tactics, was one 3.0 s sentence) *)
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)).
    - wred. cbn [apostc]. arun_post.
    - wred. cbn [apostc]. arun_post.
  Qed.

  (** the state handed to EXTRA keeps pinvc *)
  Lemma pinvc_exl_skip : forall s c r, pinvc (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 ->
    pinvc (mkW (iset_mode s EXTRA) c r).
  Proof.
    intros s c r PI Hm Hf. pose proof (P_EXLEN_pre (mkW s c r) PI Hm) as P.
    rewrite (exl_pre_skip s c r Hf) in P. exact (proj1 P).
  Qed.

  Lemma pinvc_exl_run : forall s c r r1, pinvc (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    pinvc (mkW (iset_mode (InflGzExlM.el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)).
  Proof.
    intros s c r r1 PI Hm Hf HN. pose proof (P_EXLEN_pre (mkW s c r) PI Hm) as P.
    rewrite (exl_pre_run s c r r1 Hf HN) in P. exact (proj1 P).
  Qed.
End Inv.
