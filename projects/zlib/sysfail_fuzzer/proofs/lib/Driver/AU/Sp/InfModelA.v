(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From Stdlib Require Import ZArith NArith Bool List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Inflate InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfChoicesA InfFastA InfNoteA.
Import -(notations) DslState DslZlibS ZIface InflateState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation WD := (DS -> Monad.M PStateA (option ZArmsGen.infh * DS)).
Section Models.
Context {rc:RunConst.runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition file z ds wb : WD := let n:=wb+64 in
  bindD (DslPrimD.dsl_hput DslZlib.Lz killD 4 (Some (ZO_inf z ds)) n) (fun slot=>retD (Some (slot,n,z,ds))).
Definition after_print wb os zr : WD :=
  match os with
  | None=>retD None
  | Some ds=>if zr_rc zr =? Z_OK then file (zr_strm zr) ds wb else retD None
  end.
Definition after_init wb (r:option inflate_state*ZRet) : WD :=
  let '(os,zr):=r in bindD (DslZlibDS.znote psa_so set_so_psa (InfNoteA.Words.wi_lineO wb (zr_rc zr)))
                       (fun _=>after_print wb os zr).
Definition initialize wb : WD :=
  bindD (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb))
    (after_init wb).
Definition choices := InfChoicesA.draws initialize.
Definition miss : WD := bindD (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz 112) (fun ok=>if negb ok then retD None else choices).
Definition selected (g:option (N*handle zobj)) : WD :=
  match g with
  | None=>miss
  | Some (i,e)=>match h_p e with Some (ZO_inf z ds)=>retD (Some (i,h_n e,z,ds)) | _=>retD None end
  end.
Lemma fast r : selected (fst r) (snd r) = InfFastA.after miss r.
Proof. destruct r as [[[i e]|] d];[cbn [selected InfFastA.after fst snd];destruct (h_p e) as [[]|]|];reflexivity. Qed.
Local Opaque bindD retD DslPrimD.dsl_hput DslPrimD.dsl_hget DslPrimD.dsl_choice DslPrimD.dsl_zalloc ZHooksD.zliftD DslZlibDS.znote.
Lemma program d : ZArmsGen.want_inf (amallocD resv) afreeD psa_so set_so_psa d =
  bindD (DslPrimD.dsl_hget DslZlib.Lz DslZlib.K_INF) selected d.
Proof. cbv beta iota zeta delta [ZArmsGen.want_inf selected miss choices InfChoicesA.draws initialize after_init after_print file InfNoteA.Words.wi_lineO ZArmsModelSA.ZKDA ZArmsModelSA.ZKIA ZArmsModelSA.ZKGA].
  reflexivity. Qed.
End Models.
