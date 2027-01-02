(** * DU/Zc/ZcU2StuckU: INF_STUCK, the inflate model lemma uncompress2's loop needs (unit-d; owner               ,          ).

    STATEMENT ONLY. uncompress2 calls inflate(Z_NO_FLUSH) again while it returns Z_OK. Its loop proof needs two facts about
    such a Z_OK return:
    - (STUCK) the call used up its input or its output room. So the next call starts with avail_in = 0 or avail_out = 0
      (uncompress2 refills only an empty side, and its lengths fit in 32 bits), which is the call-local
      PRIME_UNDERFLOW case of inflate_stmtU_h (                            ).
    - (PROGRESS) the call consumed or wrote at least one byte. This bounds the trips by the model's fuel
      (destLen + sourceLen + 4).
    Why both hold (inflate.c): inflate leaves with ret = Z_OK only at `inf_leave`, reached under Z_NO_FLUSH only from
    NEEDBITS / PULLBYTE with have = 0, a write with left = 0, or a stored / match copy with copy = 0 (have = 0 or left = 0);
    the Z_BLOCK / Z_TREES leaves need those flushes. The direct returns inside the loop are Z_NEED_DICT, Z_STREAM_ERROR and
    Z_MEM_ERROR. At inf_leave a Z_OK with in = 0 and out = 0 becomes Z_BUF_ERROR (inf_leave_h's last match).
    The premises are car_inflate's (InflateCarInflate, pc-inflate       ): the input zcall_ok, the padded input bound, CAR;
    and UI_INFLATE's UI (                   , pc-inflate's ask       ): CAR's loop invariant reads the input padded by 4,
    so it does not bound have by the input's length, and PROGRESS's `0 < zr_consumed` needs UI's plain one
    (InflateCall.IPOST). The proof is spec/zmodel/InflateStuck.inflate_hm_stuck (DU/Zc/ZcU2StuckOk).

    LIA: this file loads Prog / ZIface / InflateState / GzHeader / InflateHead / InflateCarDef, and InflateInvCall for UI
    (Require, never Import), as ZcU2StepU's UI_INFLATE already does: every importer of this file loads ZcU2StepU's
    closure. [u2_zcall_ok] is InflateInvCall.zcall_ok's body verbatim, so a proof over InflateInvCall.zcall_ok closes it by
    [exact]. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState GzHeader InflateHead InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvCall.
Local Open Scope Z_scope.

(** InflateInvCall.zcall_ok's body, verbatim *)
Definition u2_zcall_ok (zc : ZCall) : Prop :=
  Forall (fun b => 0 <= b < 256) (zc_input zc) /\ zlength (zc_input zc) < 2 ^ 32
  /\ 0 <= zc_avail_out zc < 2 ^ 32
  /\ 0 <= zs_total_in (zc_strm zc) < 2 ^ 64 /\ 0 <= zs_total_out (zc_strm zc) < 2 ^ 64
  /\ 0 <= zs_adler (zc_strm zc) < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type (zc_strm zc) < 2 ^ 31.

(** an inflate(Z_NO_FLUSH) call that returns Z_OK used up its input or its output room, and moved at least one byte *)
Definition INF_STUCK : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> CAR s -> InflateInvCall.UI s ->
    InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
    zr_rc (snd (fst x)) = Z_OK ->
    (zr_consumed (snd (fst x)) = zlength (zc_input zc) \/ zlength (zr_output (snd (fst x))) = zc_avail_out zc)
    /\ (0 < zr_consumed (snd (fst x)) \/ zr_output (snd (fst x)) <> nil).
