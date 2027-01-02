(* The ASan start-up at LIMIT_T := target_alloc_limit, the limit the ASan run starts with.
   - LIMIT_le_T: AsanInit.LIMIT (source_alloc_limit, 16 GiB) <= LIMIT_T.
   - cs_ok_limit: cs_ok uses its limit only through co_limit (`LIMIT <= vm_limit`), so a cs_ok at one limit is a cs_ok
     at any limit the model's vm_limit covers; the start-up's init_cs_ok at AsanInit.LIMIT is thus one at LIMIT_T. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanInit.
Import ListNotations. Import AX2. Import AP. Import APS.
Open Scope Z_scope.

Definition LIMIT_T : Z := target_alloc_limit.

Lemma LIMIT_le_T : AsanInit.LIMIT <= LIMIT_T.
Proof. unfold AsanInit.LIMIT, LIMIT_T. vm_compute. discriminate. Qed.

Lemma cs_ok_limit : forall SEGS A LIM LIM' SINV argH FS0 E cs R FULL model,
  cs_ok SEGS A LIM SINV argH FS0 E cs R FULL model -> LIM' <= vm_limit (m_vmmaps model) ->
  cs_ok SEGS A LIM' SINV argH FS0 E cs R FULL model.
Proof. intros SEGS A LIM LIM' SINV argH FS0 E cs R FULL model H HL. destruct H. constructor; assumption. Qed.
