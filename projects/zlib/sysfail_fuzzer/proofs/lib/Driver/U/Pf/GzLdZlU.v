(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdModelU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Lemma zl_exit_nolog : forall (A : Type) (model : GH -> SMG A) (r : A) (g' : ZHooksS.zgS) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, g') -> ZHooksS.gs_log g' = [] ->
  evt psegsUS (Q (r, ZliftSKitP.zexit g' d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r g' d st Q ms HR HL HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS A ZHooksD.G0 model d r g' st Q ms HR)).
  rewrite HL. cbn [rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit g')) (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma gz_load_ok_zl : forall (g : gzst) (len : Z) (d : DS) (st : PState)
    (Q : (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  let '(r, bytes, s', e') :=
    GzLdModelU.load_pure (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len [] in
  let d' := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d in
  let g0 := gz_set_again 0 g in
  (0 <= r \/ (e' = 11 /\ bytes <> [])) ->
  evt psegsUS (Q ((0, bytes, if r <? 0 then gz_set_again 1 g0 else if r =? 0 then gz_set_eof 1 g0 else g0), d') st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g len) d) st Q ms.
Proof.
  intros g len d st Q ms.
  pose proof (GzLdModelU.gz_load_m_pure StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g len (ZHooksS.gs0 d))
    as HM.
  cbn [ZHooksS.gs0 ZHooksS.gs_sys ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in HM.
  destruct (GzLdModelU.load_pure (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len [])
    as [[[r bytes] s'] e'] eqn:LP.
  cbv zeta in HM |- *. intros HOK HE.
  refine (zl_exit_nolog _ _ _ (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' [])
            d st Q ms _ eq_refl HE).
  rewrite HM.
  destruct (r <? 0) eqn:R0.
  - destruct HOK as [HOK | (E11 & HNE)]; [apply Z.ltb_lt in R0; lia|].
    replace ((e' =? 11) && negb (length bytes =? 0)%nat) with true; [reflexivity|].
    subst e'. destruct bytes; [contradiction | reflexivity].
  - destruct (r =? 0); reflexivity.
Qed.
