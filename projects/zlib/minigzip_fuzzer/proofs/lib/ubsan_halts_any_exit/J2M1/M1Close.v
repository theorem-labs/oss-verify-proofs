(*         (J2-M1, 2026-11-03): closing to fin, M1Session r4. A closing state's trailer call gives a fin state: the
   header, M1Fold's strictly decoding body, and the trailer (the zlib adler from CkInv, or the gzip crc from CkInv and
   isize from total_in); Z_STREAM_END comes with an empty queue, so that fin state is ended. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwFill SwTally SwChain SwLm SwInv SwEv SwStep SwDrain
  G3DynA G3DynB G3Event G5Body ZREmitShell ZREmitBody ZREmitBytes Gap7Strict ZRStrictSupply
  ZRTreeState DfArm RtSession ZREmitFace.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1Fold M1Frame M1Trail.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof. intros x. rewrite <- u8_land. apply u8_range. Qed.

Lemma be32_bytes : forall v, Forall (fun b => 0 <= b < 256) (be32 v).
Proof. intros v. unfold be32. repeat constructor; apply u8_range. Qed.

Lemma le32_bytes : forall v, Forall (fun b => 0 <= b < 256) (zr_le32 v).
Proof. intros v. unfold zr_le32. repeat constructor; apply land255_range. Qed.

Lemma m1_hdr_bytes : forall wbits hdr, m1_hdr_ok wbits hdr -> Forall (fun b => 0 <= b < 256) hdr.
Proof.
  intros wbits hdr [(_ & b0 & b1 & -> & _ & Hb0 & Hb1) | (_ & xfl & Hx & ->)].
  - repeat constructor; lia.
  - destruct Hx as [-> | [-> | ->]]; repeat constructor; unfold OS_CODE; lia.
Qed.

Theorem m1_trailer_fin : forall wbits t fed c t2,
  (wbits = 15 \/ wbits = 31) -> m1_closing wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hc Htr.
  destruct Hc as (hdr & evs0 & evf & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv0
                  & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (m1_fold_strict (m1_wrap wbits) fed evs0 evf hdr (ts_bw (d_ts t)) (zs_out (d_strm t))
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 Hl1 HC HT Hv0)
    as (body & Ebody & Hbb & Hstr).
  destruct Hw as [-> | ->].
  - change (m1_wrap 15) with 1 in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0 & b1 & -> & Hok & Hb0 & Hb1) | (E & _)]; [| discriminate E].
    assert (Hfin : m1_fin 15 t2 fed).
    { split.
      { left. split; [reflexivity|]. exists b0, b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok|]. split; [exact Hstr|].
        unfold TrailerMatchesPayload, adler_init. rewrite ((proj1 Hck) eq_refl), Hdn. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb | apply be32_bytes]. }
      split; [rewrite Hst2; exact Hst|]. split; [exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
  - change (m1_wrap 31) with 2 in Hwr, Hck.
    destruct (trailer_g t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(E & _) | (_ & xfl & Hx & ->)]; [discriminate E|].
    assert (Hfin : m1_fin 31 t2 fed).
    { split.
      { right. split; [reflexivity|]. exists xfl, body.
        split; [exact Hx|]. split; [|exact Hstr].
        rewrite Ecat, app_assoc, Ebody, <- !app_assoc.
        rewrite ((proj2 Hck) eq_refl), Hdn, Hti. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb|]. apply Forall_app. split; apply le32_bytes. }
      split; [rewrite Hst2; exact Hst|]. split; [exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
Qed.
