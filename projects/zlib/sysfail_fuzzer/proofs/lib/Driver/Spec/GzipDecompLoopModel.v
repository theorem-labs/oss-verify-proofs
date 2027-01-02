(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftBridgeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzInflRcSet SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL GzDcL2 GzDcL3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ListNotations.
Open Scope Z_scope.

Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition plain (d : DS) := RSimD.dmap ZLiftBridgeA.a2bZBA d.
Definition ready TB f g (d : DS) had ret acc :=
  GzDcL2.LOOPOKc TB f g (plain d) had ret acc.

Lemma entry f g (d : DS) had :
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
   SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX) ->
  0 < had < 2^21 -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 4 < 2^31 ->
  ready (DState.d_alloc_n d + 2) f g d had ZIface.Z_OK [].
Proof. exact (GzDcL3.loopok_entry f g (plain d) had). Qed.

Definition turn tgt TB f g (d : DS) had ret acc :=
  if gz_avail_in g =? 0
  then GzDcL.AOK tgt f (GzDcL2.LOOPOKc TB f) had ret acc g (ZHooksS.gs0 d)
  else 0 < gz_avail_in g < 2^31 /\
       GzDcL.IOK tgt f (GzDcL2.LOOPOKc TB f) had ret acc g (ZHooksS.gs0 d).

Theorem loop tgt TB (head : nat -> gzst -> DS -> Z -> Z -> list Z -> Prop)
  (step : forall f,
      (forall g d had ret acc, ready TB f g d had ret acc -> head f g d had ret acc) ->
      forall g d had ret acc, ready TB (S f) g d had ret acc ->
        turn tgt TB f g d had ret acc -> head (S f) g d had ret acc) :
  forall f g d had ret acc, ready TB f g d had ret acc -> head f g d had ret acc.
Proof.
  induction f as [|f next]; intros g d had ret acc facts.
  - exact (False_rect _ (GzDcL2.loopok0 TB g (plain d) had ret acc facts)).
  - apply (step f next g d had ret acc facts).
    exact (GzDcL3.modelt tgt GzInflRcSet.infl_rcset TB f had ret acc g (plain d) facts).
Qed.
