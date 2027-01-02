(* The deflate-run premise of the AU top's wiring at the instance, closed by the instance deflate run at the live-call
   safety form and the instance frame geometry; and the deflate hook and push-site exports of the instance wiring with
   that premise discharged, each in the stub's own form. The stack-malloc call fact stays an explicit premise until its
   text is in the library. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI4b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflInstWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
Open Scope Z_scope.
Local Ltac prem1 T := lazymatch T with ?P -> _ => exact P end.
Local Ltac prem2 T := lazymatch T with _ -> ?P -> _ => exact P end.
Module I4a := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4a.
Module I4b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI4b.
Section I5W.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).

  (** the deflate run at the live-call safety form, at the instance *)
  Lemma DRUN_W : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState,
    DeflApiF6a.deflate_run6agF (fx := fx) (AMalloc_iface.AHEAP AI)
      ZdLiftKit2A.ROMA ZcDeflStmtA.DEFL_STACK_A (DeflTopWA.SAFEW DeflSafeDefsA.CSAFEA).
  Proof using rc.
    intros fx.
    eapply DeflInstWA.deflate_run6agF_AIw.
    - exact I4a.FGEO_I.
    - unfold ZcDeflStmtA.DEFL_STACK_A; lia.
  Qed.

  (** the deflate hook, over the stack-malloc call fact only *)
  Lemma HKG_W :
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) (AMalloc_iface.AHEAP AI) 1) ->
    ltac:(let T := type of (@I4a.arm4_I rc RESV) in prem1 T).
  Proof using rc RESV.
    intros SMFK1.
    exact (@ASpMachI5.HKG_I rc RESV DRUN_W SMFK1).
  Qed.

  (** the deflate push site, over the stack-malloc call fact only *)
  Lemma PUSH_W :
    (forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, BtFrameFk6a.stack_malloc_run6aPFk (fx := fx) (AMalloc_iface.AHEAP AI) 1) ->
    ltac:(let T := type of (@I4b.arm10_I rc RESV) in prem2 T).
  Proof using rc RESV.
    intros SMFK1.
    exact (@ASpMachI5.PS_push_I rc RESV DRUN_W SMFK1).
  Qed.
End I5W.
