(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateInvCall.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2StepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcU2TopModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.
Import ListNotations.
Open Scope Z_scope.

 
Definition U2_DT : Prop :=
  ZcU2StepU.CAR_INFLATE -> ZcU2StepU.UI_INFLATE ->
  forall (dl : Z) (source : list Z) (n : Z) (s : inflate_state) (r : ZRet) (dt : Z) (g : zghost),
    (exists g0 g1, Inflate.inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS g0
                   = Prog.MRet ((Some s, r), g1)) ->
    ZLogUncompress.JST (is_self_blk s) s -> InflateCarDef.CAR s -> InflateInvCall.UI s -> is_window_blk s = None ->
    zr_rc r = Z_OK -> zs_total_out (zr_strm r) = 0 -> ZcU2StepU.zrng (zr_strm r) -> -2^31 <= dt < 2^31 ->
    Forall (fun b => 0 <= b < 256) source -> zlength source + 4 < 2^31 -> n = zlength source -> 0 <= dl < 2^31 ->
    ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt) (hooksD req_zc G0) g
    = ZcU2TopModelU.u2_hm2 dl source n (Some s, r) (hooksD req_zc G0) g.

Section Dt.
  Context {St ptr TT HH : Type} (segs : list Segment).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma zliftD_u2_dt : U2_DT -> ZcU2StepU.CAR_INFLATE -> ZcU2StepU.UI_INFLATE ->
    forall dl source n s r dt (d : dstate ptr TT HH) st Q ms,
      (exists g0 g1, Inflate.inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS g0
                     = Prog.MRet ((Some s, r), g1)) ->
      ZLogUncompress.JST (is_self_blk s) s -> InflateCarDef.CAR s -> InflateInvCall.UI s -> is_window_blk s = None ->
      zr_rc r = Z_OK -> zs_total_out (zr_strm r) = 0 -> ZcU2StepU.zrng (zr_strm r) -> -2^31 <= dt < 2^31 ->
      Forall (fun b => 0 <= b < 256) source -> zlength source + 4 < 2^31 -> n = zlength source -> 0 <= dl < 2^31 ->
      implM segs (zliftD dmalloc dfree req_zc G0 (ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt)) d) st Q ms ->
      implM segs (zliftD dmalloc dfree req_zc G0 (ZcU2TopModelU.u2_hm2 dl source n (Some s, r)) d) st Q ms.
  Proof.
    intros U CI UI dl source n s r dt d st Q ms E JS CS US WN RC TO ZR DT B1 B2 EN DL H.
    apply (ZcU2LiftU.zliftD_ext segs dmalloc dfree req_zc G0 (ZcU2TopModelU.u2_hm2 dl source n (Some s, r))
             (ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt)) d st Q ms); [| exact H].
    intros g. symmetry. exact (U CI UI dl source n s r dt g E JS CS US WN RC TO ZR DT B1 B2 EN DL).
  Qed.
End Dt.
