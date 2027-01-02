(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the model at TIME's seam into OS. tm_pre is arm_TIME without its
   tail call arm_OS; P_TIME_pre is InfcArms2.P_TIME's proof with the tail's chain_tail P_OS replaced by arun_post, so
   the state handed to OS's code keeps pinvc. tm_pre_run is U's InflGzTmM.arm_TIME_run for it. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzTmM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac. (*      step 1 (           ): text-local *)

(** arm_TIME up to mode := OS *)
Definition tm_pre : AM unit :=
  NEEDBITS 32 ;;
  do hold <- HOLD ;
  do s <- gs (fun s => s) ;
  (if hcrc_on s then CRC4 hold else aret tt) ;;
  INITBITS ;;
  set_mode OS.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma tm_pre_run : forall s c r r1,
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  tm_pre (mkW s c r)
  = ARun tt (mkW (iset_mode (InflGzTmM.tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN. unfold tm_pre. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota. unfold InflGzTmM.tm_s1.
  destruct (hcrc_on s).
  - unfold CRC4. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.
End FXG.

Section Inv.
  Variables (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Local Notation apostc := (apostc NI NO WN TOT0).

  Lemma P_TIME_pre : forall w, pinvc w -> is_mode (w_s w) = TIME -> apostc w (tm_pre w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold tm_pre. wred.
    needbits_run 32 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    (*      (           ): the two branches in their own sentences (the same tactics, was one 2.4 s sentence) *)
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)).
    - wred. cbn [apostc]. arun_post.
    - wred. cbn [apostc]. arun_post.
  Qed.

  (** the state handed to OS's code keeps pinvc *)
  Lemma pinvc_tm_run : forall s c r r1, pinvc (mkW s c r) -> is_mode s = TIME ->
    NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
    pinvc (mkW (iset_mode (InflGzTmM.tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)).
  Proof.
    intros s c r r1 PI Hm HN. pose proof (P_TIME_pre (mkW s c r) PI Hm) as P.
    rewrite (tm_pre_run s c r r1 HN) in P. exact (proj1 P).
  Qed.
End Inv.
