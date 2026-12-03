(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the model at OS's seam into EXLEN. os_pre is arm_OS without its
   tail call arm_EXLEN; P_OS_pre is InfcArms2.P_OS's proof with the tail's chain_tail P_EXLEN replaced by arun_post, so
   the state handed to EXLEN's code keeps pinvc. os_pre_run is U's InflGzOsM.arm_OS_run for it. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzOsM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac. (*      step 1 (           ): text-local *)

(** arm_OS up to mode := EXLEN *)
Definition os_pre : AM unit :=
  NEEDBITS 16 ;;
  do hold <- HOLD ;
  do s <- gs (fun s => s) ;
  (if hcrc_on s then CRC2 hold else aret tt) ;;
  INITBITS ;;
  set_mode EXLEN.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma os_pre_run : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  os_pre (mkW s c r)
  = ARun tt (mkW (iset_mode (InflGzOsM.os_s1 s (ir_hold r1)) EXLEN) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN. unfold os_pre. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota. unfold InflGzOsM.os_s1.
  destruct (hcrc_on s).
  - unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.
End FXG.

Section Inv.
  Variables (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinvc := (pinvc NI NO WN TOT0).
  Local Notation apostc := (apostc NI NO WN TOT0).

  Lemma P_OS_pre : forall w, pinvc w -> is_mode (w_s w) = OS -> apostc w (os_pre w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold os_pre. wred.
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    (*      (           ): the two branches in their own sentences (the same tactics, was one 2.3 s sentence) *)
    destruct (negb (Z.land f_flags 512 =? 0) && negb (Z.land f_wrap 4 =? 0)).
    - wred. cbn [apostc]. arun_post.
    - wred. cbn [apostc]. arun_post.
  Qed.

  (** the state handed to EXLEN's code keeps pinvc *)
  Lemma pinvc_os_run : forall s c r r1, pinvc (mkW s c r) -> is_mode s = OS ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
    pinvc (mkW (iset_mode (InflGzOsM.os_s1 s (ir_hold r1)) EXLEN) c (irset_bits (irset_hold r1 0) 0)).
  Proof.
    intros s c r r1 PI Hm HN. pose proof (P_OS_pre (mkW s c r) PI Hm) as P.
    rewrite (os_pre_run s c r r1 HN) in P. exact (proj1 P).
  Qed.
End Inv.
