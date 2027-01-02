(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzRdOpsM GzReadM GzRdSFuel
  DslZlibS DslZlibDS ZHooksS GzipBufferedUngetc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzReadFuel StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_nsiteS.
Import ListNotations.
Local Open Scope Z_scope.

Definition filed (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) slot number g :=
  DState.sd_h d (DslBytes.set_nthN slot (DState.d_h d)
    {| DslState.h_kind := DslZlibS.K_GZ; DslState.h_p := Some (DslZlibS.ZO_gz g); DslState.h_n := number |}).

Definition line c r g :=
  DslBytes.s "gz_ungetc c="%string ++ DslBytes.sdecZ c ++ DslBytes.s " rc="%string ++ DslBytes.sdecZ r ++
  DslBytes.s " err="%string ++ DslBytes.sdecZ (GzStateS.gz_err g) ++ [10].

Section Driver.
  Context {St : Type}.
  Variable alloc : Z -> Monad.M St (option AsanCtrl.aptr).
  Variable free : AsanCtrl.aptr -> Monad.M St unit.
  Variables (get_so : St -> Stdio.stdout_st) (set_so : Stdio.stdout_st -> St -> St).
  Variable message : Z -> list Z.
  Variable clear : forall {G}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst.
  Variable look : forall {G}, ZHooksS.gzhooks G -> GzStateS.gzst -> ZIface.SM G (Z * GzStateS.gzst).
  Variable decompress : forall {G}, ZHooksS.gzhooks G -> GzStateS.gzst -> GzReadM.gz_target -> Z -> ZIface.SM G (Z * list Z * GzStateS.gzst).
  #[local] Abbreviation operation := (GzRdArmsS.op_gz_ungetc alloc free get_so set_so message (@clear) (@look) (@decompress)).

  Lemma lifted sf ff c g d st :
    GzipBufferedUngetc.initialized g ->
    ZHooksS.zliftS alloc free ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m message (@clear) (@look) (@decompress) hk sf ff c g) d st =
      Monad.mret (GzipBufferedUngetc.result c g,d) st.
  Proof.
    intros ready. rewrite (ZliftSKitP.zliftS_gs0 alloc free _ _ _ d).
    rewrite GzipBufferedUngetc.buffered by exact ready.
    destruct (GzipBufferedUngetc.result c g) as [r out].
    change (Monad.mret ((r,out),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st = Monad.mret ((r,out),d) st).
    now rewrite ZliftSKitP.zexit_gs0.
  Qed.

  Definition outcome (op : DslMonad.MD St AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj Z) d st : Prop :=
    let '(w,d1) := ArmKitM1SA.hgetDA DslZlibS.K_GZ d in
    let '(code,d2) := ArmKitM1SA.boundedDA 257 d1 in
    let c := Z.of_N code - 1 in
    match GzRdArmsS.gz_of w with
    | None => op d st = Monad.mret (DslState.DSL_SKIP,d2) st
    | Some (slot,number,g) =>
        GzipBufferedUngetc.initialized g ->
        let '(r,out) := GzipBufferedUngetc.result c g in
        op d st =
          DslMonad.bindD (DslZlibDS.znote get_so set_so (line c r out))
            (fun _ => DslMonad.retD (if c <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK))
            (filed d2 slot number out) st
    end.

  Theorem caller d st : outcome operation d st.
  Proof.
    unfold outcome.
    unfold GzRdArmsS.op_gz_ungetc, DslMonad.bindD, Monad.mbind.
    rewrite ArmKitM1SA.dsl_hget_runA.
    destruct (ArmKitM1SA.hgetDA DslZlibS.K_GZ d) as [w d1].
    cbn [Monad.mret ITree.ebind ITree.bind fst snd]. rewrite ArmKitM1SA.dsl_bounded_runA.
    destruct (ArmKitM1SA.boundedDA 257 d1) as [code d2].
    cbn [Monad.mret ITree.ebind ITree.bind fst snd]. cbv zeta.
    destruct (GzRdArmsS.gz_of w) as [[[slot number] g]|]; [|reflexivity].
    intros ready. rewrite lifted by exact ready.
    unfold GzipBufferedUngetc.result. destruct (Z.of_N code-1 <? 0) eqn:negative.
    - reflexivity.
    - cbn [Monad.mret ITree.ebind ITree.bind fst snd]. rewrite negative. reflexivity.
  Qed.
End Driver.

Theorem dispatch {rc : RunConst.runConstT} resv sc d st :
  outcome ModelA.psa_so ModelA.set_so_psa (ZArmsModelSA.ZSTEPSA resv sc 42%N) d st.
Proof.
  exact (caller (ModelA.amallocD resv) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa
    StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) d st).
Qed.

Theorem terse_return {rc : RunConst.runConstT} resv sc d st w d1 code d2 slot number g :
  ArmKitM1SA.hgetDA DslZlibS.K_GZ d = (w,d1) ->
  ArmKitM1SA.boundedDA 257 d1 = (code,d2) ->
  GzRdArmsS.gz_of w = Some (slot,number,g) ->
  GzipBufferedUngetc.initialized g -> DState.d_terse d2 = true ->
  let c := Z.of_N code-1 in
  let '(r,out) := GzipBufferedUngetc.result c g in
  ZArmsModelSA.ZSTEPSA resv sc 42%N d st =
    Monad.mret ((if c <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK),
      A_nsiteS.vnote_dA true (DslPrimD.note_clip DslZlib.Lz (line c r out)) (filed d2 slot number out)) st.
Proof.
  intros selected operand hit ready terse. cbv zeta.
  pose proof (dispatch resv sc d st) as call. unfold outcome in call.
  rewrite selected, operand, hit in call. specialize (call ready).
  destruct (GzipBufferedUngetc.result (Z.of_N code-1) g) as [r out]. rewrite call.
  assert (quiet : DState.d_terse (filed d2 slot number out) = true) by exact terse.
  unfold DslZlibDS.znote, DslPrimD.dsl_note, DslPrimD.dsl_vnote_v, A_nsiteS.vnote_dA.
  unfold DslMonad.bindD, DslMonad.getD, Monad.mbind, Monad.mret.
  cbn [ITree.ebind ITree.bind fst snd]. rewrite quiet. reflexivity.
Qed.
