(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS.
Import ListNotations.
Open Scope Z_scope.



Definition gz_inflate_hm_deadR_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (zc : ZIface.ZCall) (fl : Z)
         (hd : GzHeader.gz_header) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet)
         (hd' : GzHeader.gz_header) (g' : St),
    GzReadCarS.deadst st = true -> 0 <= ZIface.zc_avail_out zc ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
    ZIface.zr_output zr = [] /\ GzReadCarS.deadst st' = true
    /\ In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT].
