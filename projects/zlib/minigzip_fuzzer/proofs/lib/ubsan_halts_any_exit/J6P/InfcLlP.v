(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InfcLlU.v (md5 8b86c012), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(*         (E9p, 2026-10-28):       's ll1_stepc_stmt and ll2c_stmt (J6U/InflA_ClS), the pinvc forms of ll1_pinv_step
   and ll2_pinv, through InfcArms5.LL1 / LL2 (the plain proofs, with the pinvc lemmas). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvC InfcKit InfcArms5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflA_ClSp.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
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
