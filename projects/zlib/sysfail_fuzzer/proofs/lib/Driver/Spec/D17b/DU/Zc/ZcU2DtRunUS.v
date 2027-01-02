(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateInvCall.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2StepUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2LiftUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2TopModelUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
Import ListNotations.

Open Scope Z_scope.

Definition U2_DT : Prop :=
  ZcU2StepUS.CAR_INFLATE -> ZcU2StepUS.UI_INFLATE ->
  forall (dl : Z) (source : list Z) (n : Z) (s : inflate_state) (r : ZRet) (dt : Z) (g : zghost),
    (exists g0 g1, Inflate.inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS g0
                   = Prog.MRet ((Some s, r), g1)) ->
    ZLogUncompress.JST (is_self_blk s) s -> InflateCarDef.CAR s -> InflateInvCall.UI s -> is_window_blk s = None ->
    zr_rc r = Z_OK -> zs_total_out (zr_strm r) = 0 -> ZcU2StepUS.zrng (zr_strm r) -> -2^31 <= dt < 2^31 ->
    Forall (fun b => 0 <= b < 256) source -> zlength source + 4 < 2^31 -> n = zlength source -> 0 <= dl < 2^31 ->
    ZcU2TopModelUS.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt) (hooksD req_zc G0) g
    = ZcU2TopModelUS.u2_hm2 dl source n (Some s, r) (hooksD req_zc G0) g.

Section Dt.

  Context {St ptr TT HH : Type} (segs : list Segment).

End Dt.
