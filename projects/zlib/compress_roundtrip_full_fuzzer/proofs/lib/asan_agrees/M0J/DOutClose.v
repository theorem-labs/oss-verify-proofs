(** * M0J.DOutClose — (c) CLOSED (              ,           , NEW): OB_CALL from DOutCall.ob_call and             's
      three path lemmas (M0J.DOutPathsP), and DOutLoop's step lemmas with it; one harness step of the M1 model
      (RtGlueIface.dstep_only at any zops whose deflate call is rt_dcall, g-residue D4dExit.dstep_rt) from [obb].

    [ob_dh_step]: from [obb F s], a harness step (RtGlueIface.harness_dstep p room fl, the room RtLoop.droom makes)
    that breaks lands in [obb (F + |p|)], when F + |p| < 2^32 (the contract input bound (b)); and every call of the
    step met [obc] and so the bound [obc_bound_c].
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D4d14 asan_agrees.ZL2.RtDeflate14 asan_agrees.ZL2.D4dExit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutCall.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutPathsP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutLoop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module OS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt expanded *)
(* kitfix4 alias stage: Module OC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutCall expanded *)
(* kitfix4 alias stage: Module OPP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutPathsP expanded *)

(** ** 1. OB_CALL, closed *)

Definition ob_call_closed : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutStmt.OB_CALL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutCall.ob_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutPathsP.ob_path_b1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutPathsP.ob_path_b2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DOutPathsP.ob_path_fcl.

(** ** 2. The step lemmas without the hypothesis *)

Definition obc_call_c := obc_call ob_call_closed.
Definition obc_dstep_c := obc_dstep ob_call_closed.

(** ** 3. One harness step of the M1 model *)

Theorem ob_dh_step : forall IS di de dti dto ii ic ie iti ito cb cc cu fuel F s p room fl s' o,
  obb F s -> RtGlueIface.harness_dstep p room fl -> F + RtLoop.rlen p < 2 ^ 32 ->
  RtGlueIface.dstep_only (RtLoop.mkZops Deflate.DSt IS di (D4d14.rt_dcall14 RtDeflate14.deflate) de dti dto ii ic ie iti ito cb cc cu)
    fuel s p fl (RtLoop.droom fl room) 0 = RtLoop.ROk (RtLoop.DXBreak, s', o) ->
  obb (F + RtLoop.rlen p) s'.
Proof.
  intros IS di de dti dto ii ic ie iti ito cb cc cu fuel F s p room fl s' o Hb Hh HF E.
  rewrite D4d14.dstep14_rt in E.
  destruct Hh as (Hp & Hroom & Hfl).
  unfold RtLoop.RT_PIECE_MAX in *.
  assert (Lp : RtLoop.rlen p = Chunk.zlen p) by reflexivity.
  assert (Hf5 : 0 <= fl <= 5 /\ Chunk.zlen p <= 65536 /\ (fl <> 4 -> 1 <= Chunk.zlen p)).
  { destruct Hfl as [(Hin & L1 & L2) | (F4 & L2)].
    - cbn [In] in Hin. unfold RtLoop.RZ_NO_FLUSH, RtLoop.RZ_PARTIAL_FLUSH, RtLoop.RZ_SYNC_FLUSH,
        RtLoop.RZ_FULL_FLUSH, RtLoop.RZ_BLOCK in Hin.
      rewrite <- Lp. split; [lia|]. split; [lia | intros _; lia].
    - unfold RtLoop.RZ_FINISH in F4. rewrite <- Lp. split; [lia|]. split; [lia | intros N; lia]. }
  destruct Hf5 as (Hf5 & Hlp & Hp1).
  assert (HR : 1 <= RtLoop.droom fl room <= 65536)
    by (unfold RtLoop.droom; destruct (_ && _); lia).
  assert (HR7 : (fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= RtLoop.droom fl room).
  { intros Hm. unfold RtLoop.droom.
    assert (Em : ((fl =? RtLoop.RZ_PARTIAL_FLUSH) || (fl =? RtLoop.RZ_SYNC_FLUSH) || (fl =? RtLoop.RZ_FULL_FLUSH))
                 = true)
      by (unfold RtLoop.RZ_PARTIAL_FLUSH, RtLoop.RZ_SYNC_FLUSH, RtLoop.RZ_FULL_FLUSH;
          destruct Hm as [-> | [-> | ->]]; reflexivity).
    rewrite Em. cbn [andb]. destruct (room <? 7) eqn:Er; [lia | apply Z.ltb_ge in Er; lia]. }
  rewrite Lp in HF |- *.
  destruct (obc_start fl F s p Hb Hp Hlp Hp1 HF) as (k & Hc).
  exact (obc_dstep ob_call_closed fl (RtLoop.droom fl room) HR HR7 Hf5 fuel k (F + Chunk.zlen p) s p 0
           RtLoop.DXBreak s' o Hc E eq_refl).
Qed.
