(*         P2-D             the plain-image (P) twin of               (md5         ), by rename (                                FlGen6u=J6P.FlGen6p       FlInf6u=J6P.FlInf6p       IS6=DP.Zi.IS6P       ISLayout=J6S.ISLayout       IfShape=J6S.IfShape       IfSpec=J6S.IfSpec       InfcClPinvU=J6P.InfcClPinvP       InfcFfOk=J6S.InfcFfOk       InfcLlU=J6P.InfcLlP       InffastClPinvU=J6P.InffastClPinvP       InffastCtx=J6S.InffastCtx       InffastFastOk=J6S.InffastFastOk       InffastFfOk=J6S.InffastFfOk       InffastFrame=J6S.InffastFrame       InffastGfastOb=J6S.InffastGfastOb       InffastModel=J6S.InffastModel       InffastSafe=J6S.InffastSafe       InflCallC=J6U.InflCallC       InflDict6m=J6U.InflDict6m       InflInvC=J6U.InflInvC       InflMem=J6S.InflMem       InflWb0=J6U.InflWb0). NEW. *)
(*         (E9p,           ):       's ll1_stepc_stmt and ll2c_stmt (J6U/InflA_ClS), the pinvc forms of ll1_pinv_step
   and ll2_pinv, through InfcArms5.LL1 / LL2 (the plain proofs, with the pinvc lemmas). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvC InfcKit InfcArms5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_ClSp.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Theorem ll1_stepc : ll1_stepc_stmt.
  Proof.
    intros NI NO WN TOT0 NI32 NO32 s c r r1 HP Hm Hlt HN.
    pose proof (InfcArms5.LL1 NI NO WN TOT0 NI32 NO32 1%nat (mkW s c r) HP Hm) as L.
    rewrite (ll1_step_run 0 s c r r1 Hlt HN) in L. cbn [lenlens_while1 aret] in L.
    destruct L as (P & _ & W). split; [exact P | exact W].
  Qed.

  Theorem ll2c : ll2c_stmt.
  Proof.
    intros NI NO WN TOT0 NI32 NO32 s c r HP Hm Hh.
    destruct (InfcArms5.LL2 NI NO WN TOT0 NI32 NO32 19%nat (mkW s c r) HP Hm ltac:(cbn; lia)) as (w' & E & P & _).
    rewrite (ll2_fill 19 s c r Hh ltac:(cbn; lia)) in E. injection E as <-. exact P.
  Qed.
End FXG.
