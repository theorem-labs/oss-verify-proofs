(*         (E9p, 2026-10-28):       's ll1_stepc_stmt and ll2c_stmt (J6U/InflA_ClS), the pinvc forms of ll1_pinv_step
(*         2026-11-04 (TL 08:06Z item 2):        env68's J6U/InfcLlU (8b86c012) at minigzip's UBSan image MU: its J6U Require moved to the MU copy J6UM/InflA_ClS. NEW. *)
   and ll2_pinv, through InfcArms5.LL1 / LL2 (the plain proofs, with the pinvc lemmas). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvC InfcKit InfcArms5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflA_ClS.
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
