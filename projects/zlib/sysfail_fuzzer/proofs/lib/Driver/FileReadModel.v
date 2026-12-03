(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Import ListNotations.
Open Scope Z_scope.
Section Effects.
Context {rc : runConstT} (resv : list (Z * Z)).
#[local] Abbreviation MD := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).


Definition operand30SA (d : DS) : Z * DS :=
  if DState.d_fe d <=? DState.d_pc d then (0,d)
  else (Prelim.znth (DState.d_prog d) (DState.d_pc d), DState.sd_pc d (DState.d_pc d + 1)).
Definition kind30SA b : Z := if (Z.to_N b mod 2 =? 0)%N then 1 else 2.
Definition note30SA p size : MD unit :=
  DslZlibDS.znote ModelA.psa_so ModelA.set_so_psa
    (DslBytes.s "file_get present="%string ++ DslBytes.sdecZ p ++ DslBytes.s " size="%string ++ DslBytes.udecZ size ++ [10]).
Definition report30SA bs : MD unit :=
  DslZlibDS.zreport ModelA.psa_so ModelA.set_so_psa (DslBytes.s "  bytes"%string) 0 bs.
Definition effects30SA sy kind : MD Z :=
  let '(_, bs) := SysState.sysm_file_get sy (Z.of_N DslZlibS.FILE_GET_MAX) false in
  DslMonad.bindD (note30SA (SysState.sysm_file_present sy) (SysState.sysm_file_size sy)) (fun _ =>
  DslMonad.bindD (report30SA bs) (fun _ =>
  DslMonad.bindD (ZArmsD.keep_capD (@ModelA.amallocD rc resv) ModelA.afreeD kind DslZlibS.FILE_GET_MAX bs)
    (fun _ => DslMonad.retD DslState.DSL_OK))).

Lemma file_get_choice30SA (d : DS) st :
  SysArmsS.op_file_get (@ModelA.amallocD rc resv) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa d st = effects30SA (DslZlibS.zt_sys (DState.d_t d))
    (kind30SA (fst (operand30SA d))) (snd (operand30SA d)) st.
Proof.

  transitivity (effects30SA (DslZlibS.zt_sys (DState.d_t (snd (operand30SA d))))
     (kind30SA (fst (operand30SA d))) (snd (operand30SA d)) st).
  - reflexivity.
  - assert (E : DState.d_t (snd (operand30SA d)) = DState.d_t d).
    { unfold operand30SA. destruct (DState.d_fe d <=? DState.d_pc d); reflexivity. }
    rewrite E. reflexivity.
Qed.
End Effects.
