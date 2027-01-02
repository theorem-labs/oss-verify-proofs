(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the model at FLAGS's seam into TIME. fl_pre is arm_FLAGS without
   its tail call arm_TIME; P_FLAGS_pre is InfcArms2.P_FLAGS's proof with the tail's chain_tail P_TIME replaced by
   arun_post, so the state handed to TIME's code keeps pinvc. fl_pre_run is U's InflGzFlM.arm_FLAGS_run for it. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzFlM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac. (*      step 1 (           ): text-local *)

(** arm_FLAGS up to mode := TIME *)
Definition fl_pre : AM unit :=
  NEEDBITS 16 ;;
  do hold <- HOLD ;
  us (fun s => iset_flags s (swrap32 hold)) ;;
  do s <- gs (fun s => s) ;
  if negb (Z.land (is_flags s) 255 =? Z_DEFLATED) then go_bad MSG_unknown_compression_method
  else if negb (Z.land (is_flags s) 57344 =? 0) then go_bad MSG_unknown_header_flags_set
  else
    (if hcrc_on s then CRC2 hold else aret tt) ;;
    INITBITS ;;
    set_mode TIME.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma fl_pre_run : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
  Z.land (swrap32 (ir_hold r1)) 57344 = 0 ->
  fl_pre (mkW s c r)
  = ARun tt (mkW (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN Hm Hf. unfold fl_pre. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_eq _ _) Hf). cbn [negb].
  unfold InflGzFlM.fl_s2, InflGzFlM.fl_s1. destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))).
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

  Lemma P_FLAGS_pre : forall w, pinvc w -> is_mode (w_s w) = FLAGS -> apostc w (fl_pre w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold fl_pre. wred.
    needbits_run 16 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [apostc w_s]. leave_post. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (swrap32_range ho1) as SW.
    destruct (negb (Z.land (swrap32 ho1) 255 =? Z_DEFLATED)); wred; [cbn [apostc]; arun_post|].
    destruct (negb (Z.land (swrap32 ho1) 57344 =? 0)); wred; [cbn [apostc]; arun_post|].
    (*      (           ): the two branches in their own sentences (the same tactics, was one 3.4 s sentence) *)
    destruct (negb (Z.land (swrap32 ho1) 512 =? 0) && negb (Z.land f_wrap 4 =? 0)).
    - wred. cbn [apostc]. arun_post.
    - wred. cbn [apostc]. arun_post.
  Qed.

  (** the state handed to TIME's code keeps pinvc *)
  Lemma pinvc_fl_run : forall s c r r1, pinvc (mkW s c r) -> is_mode s = FLAGS ->
    NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
    Z.land (swrap32 (ir_hold r1)) 57344 = 0 ->
    pinvc (mkW (iset_mode (InflGzFlM.fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).
  Proof.
    intros s c r r1 PI Hm HN Hm8 Hf. pose proof (P_FLAGS_pre (mkW s c r) PI Hm) as P.
    rewrite (fl_pre_run s c r r1 HN Hm8 Hf) in P. exact (proj1 P).
  Qed.
End Inv.
