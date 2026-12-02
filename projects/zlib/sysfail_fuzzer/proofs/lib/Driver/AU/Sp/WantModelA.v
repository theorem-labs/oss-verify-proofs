(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Bool List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamChoiceBindA WantDefFastA StreamNoteA.
Import -(notations) DslState DslZlibS ZIface DeflateState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation WD := (DS -> Monad.M PStateA (option ZArmsGen.defh * DS)).
Section Models.
Context {rc:RunConst.runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition file z ds wb : WD := let n:=wb+64 in
  bindD (DslPrimD.dsl_hput DslZlib.Lz killD 3 (Some (ZO_def z ds)) n) (fun slot=>retD (Some (slot,n,z,ds))).
Definition after_print wb os zr : WD :=
  match os with
  | None=>retD None
  | Some ds=>if zr_rc zr =? Z_OK then file (zr_strm zr) ds wb else retD None
  end.
Definition after_init lv wb ml st (r:option deflate_state*ZRet) : WD :=
  let '(os,zr):=r in bindD (DslZlibDS.znote psa_so set_so_psa (StreamNoteA.Words.wd_lineO lv wb ml st (zr_rc zr)))
                       (fun _=>after_print wb os zr).
Definition initialize lv wb ml st : WD :=
  bindD (zliftD (amallocD resv) afreeD req_fa G0 (fun hk=>Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED wb ml st))
    (after_init lv wb ml st).
Definition choices := StreamChoiceBindA.draws initialize.
Definition miss : WD := bindD (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz 112) (fun ok=>if negb ok then retD None else choices).
Definition selected (g:option (N*handle zobj)) : WD :=
  match g with
  | None=>miss
  | Some (i,e)=>match h_p e with Some (ZO_def z ds)=>retD (Some (i,h_n e,z,ds)) | _=>retD None end
  end.
Lemma fast r : selected (fst r) (snd r) = WantDefFastA.after miss r.
Proof. destruct r as [[[i e]|] d];[cbn [selected WantDefFastA.after fst snd];destruct (h_p e) as [[]|]|];reflexivity. Qed.
Local Opaque bindD retD DslPrimD.dsl_hput DslPrimD.dsl_hget DslPrimD.dsl_choice DslPrimD.dsl_zalloc ZHooksD.zliftD DslZlibDS.znote.
Lemma program d : ZArmsGen.want_def (amallocD resv) afreeD psa_so set_so_psa d =
  bindD (DslPrimD.dsl_hget DslZlib.Lz DslZlib.K_DEF) selected d.
Proof. cbv beta iota zeta delta [ZArmsGen.want_def selected miss choices StreamChoiceBindA.draws DeflateChoicesA.arguments initialize after_init after_print file StreamNoteA.Words.wd_lineO ZArmsModelSA.ZKDA ZArmsModelSA.ZKIA ZArmsModelSA.ZKGA].
  reflexivity. Qed.
End Models.
