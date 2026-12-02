(*         (Part D, FG (C),           ): SAFEG6x at a run state with DIGc, with the block part's premise narrowed to
   the block entries FG's invariant reaches (ZdDeflSafeG6U.HX_cases): BUSY, nothing pending, DIGc, and DeflInvCore's
   dcore on the record-free copy (BSE). The non-header case (NH) stays a premise. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG6U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

(** the block part's precondition at every block entry FG's invariant reaches, for the run state [s] *)
Definition BSE (s : deflate_state) (f : Z) : Prop :=
  forall ws hs PBL ILEN OCAP tot0 Y, 512 <= PBL -> PBL = ds_lit_bufsize s * 4 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    DIGc ws hs PBL ILEN OCAP tot0 Y ->
    ds_status Y = BUSY_STATE -> ds_pending Y = 0 -> ds_pending_out Y = 0 ->
    dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0) -> Defl6x_G.bsafe_f CS6x s f Y.

Section S7.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  Theorem SAFEG6x_of_bse : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc ws hs PBL ILEN OCAP tot0 s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> (ds_status s = GZIP_STATE -> ds_pending s = 0) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    BSE s f -> (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CS6x s f) ->
    DeflInst6x.SAFEG6x gzh s f.
  Proof.
    intros gzh s f BY Hs F IL OC AO AI W NP NI RK HD BS NH.
    destruct (ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
    apply (SAFEG6x_of ws hs PBL ILEN OCAP tot0 HPBL gzh s f Hs F AO AI W NP NI RK HD); [| exact NH].
    intros Hc Y E. pose proof Hc as (HS & HG).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
    assert (G : ds_gzhead s <> 0).
    { destruct (ZdDeflSafeG2U.hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
      destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
      destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
      destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
      destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
      destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
      cbn in H4. discriminate H4. }
    destruct (HX_cases ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs ltac:(lia) Hc W2 G NP Y E)
      as (HY & SY & PY & PoY & DY).
    exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL OC HY SY PY PoY DY).
  Qed.
End S7.
