(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.IArmLenL — piece (b4) of IH3 (iii), part 4: LEN in lockstep when RT's slow-path root fetch
    starves (pc-inflate,           ;       ). BridgeW/Infl/IArmLen.arm_LEN_ok discharges RT's Z_OK leave as
    vacuous; here S5 leaves too: at S5's state with back := 0 and RT's reader; registers other than the reader's,
    the call fields and the return code are S5's own. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BridgeM Require S5IFields.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IArmLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IArmLitKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IArmLenDec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IArmLenExt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IArmLen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IBitsL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IBitsL2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_LEN_leave : forall w q b', inv w q -> RI.q_mode q = RI.M_LEN -> RB.br_have (RI.q_br q) < 6 ->
  RI.inf_fetch (RI.tbl_of (RI.q_st q) (RI.t_lencode (RI.s_tab (RI.q_st q)))) (RI.t_lenbits (RI.s_tab (RI.q_st q)))
    (RI.q_br q) = RI.FetchLeave b' -> RB.br_have b' = 0 ->
  IAU.arm_LEN IS.ivar_ref w = IS.ALeave (wbr (IS.wset_s w (IS.iset_back (IS.w_s w) 0)) b')
  /\ brel (wbr (IS.wset_s w (IS.iset_back (IS.w_s w) 0)) b') b'.
Proof.
  intros w q b' [H Ht] Hmode Hv6 Ef Hv.
  unfold imode in Ht. rewrite Hmode in Ht.
  pose proof (icore_regs w q H) as (Hput & Hleft & Hhave & _ & Hp0 & Hl0 & H31 & _).
  pose proof (icore_tab w q H) as (Hlb & _).
  set (W0 := IS.wset_s w (IS.iset_back (IS.w_s w) 0)).
  assert (Htv : tview (IS.code_at (IS.w_s W0) (IS.is_lencode (IS.w_s w)))
                      (RI.tbl_of (RI.q_st q) (RI.t_lencode (RI.s_tab (RI.q_st q))))
                      (IS.is_lenbits (IS.w_s w)) KLens).
  { unfold W0. rewrite (code_at_codes (IS.w_s w)) by (autorewrite with s5w s5i_back; reflexivity).
    exact (proj1 Ht). }
  rewrite <- Hlb in Ef.
  destruct (decode1_sim_leave W0 (RI.q_br q) b' (IS.is_lencode (IS.w_s w)) _ (IS.is_lenbits (IS.w_s w)) KLens
              (icore_brel w q H) Htv Ef Hv) as (E1 & Hb1).
  split; [| exact Hb1].
  rewrite arm_LEN_eq. cbn [IS.abind IS.gr].
  rewrite Hhave, Hleft. cbn [IS.iv_fast IS.ivar_ref andb].
  rewrite (proj2 (Z.leb_gt 6 _) Hv6). cbn [andb].
  rewrite abind_setback. cbv beta. cbn [IS.abind IS.gs].
  autorewrite with s5w s5i_back.
  fold W0. unfold dseq. unfold IS.abind at 1. rewrite E1. reflexivity.
Qed.

End RtBudS.
