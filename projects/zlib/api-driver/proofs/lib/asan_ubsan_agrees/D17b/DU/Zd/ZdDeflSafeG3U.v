(*         (Part D, FG (C),           ): SAFEG6x (DeflInst6x) at a run state with FG's in-call invariant, part 3:
   DWF and the header case from ZdDeflSafeG2U (hcase_DIGc); the block part's precondition at the state the header
   pass leaves (BS) and the non-header case (NH) are premises (F0b's pieces, or FG's if F0b's do not cover a record).
   NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
Local Open Scope Z_scope.

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

Section S3.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  Theorem SAFEG6x_of : forall gzh s f, DIGc ws hs PBL ILEN OCAP tot0 s -> 0 <= f <= 5 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> (ds_status s = GZIP_STATE -> ds_pending s = 0) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    (* BS: the block part's precondition after the header pass *)
    (Defl6x_T0.hcase s -> forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f CS6x s f Y) ->
    (* NH: the non-header case *)
    (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CS6x s f) ->
    DeflInst6x.SAFEG6x gzh s f.
  Proof.
    intros gzh s f Hs F AO AI W NP NI RK HD BS NH.
    unfold DeflInst6x.SAFEG6x, Defl6x_T.SAFEGx.
    split; [exact (DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs)|].
    split; [| exact NH].
    intros Hc. pose proof Hc as (HS & _).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
    exact (hcase_DIGc ws hs PBL ILEN OCAP tot0 HPBL CS6x gzh s f Hs F Hc AO AI W2 NP NI RK HD (BS Hc)).
  Qed.
End S3.
