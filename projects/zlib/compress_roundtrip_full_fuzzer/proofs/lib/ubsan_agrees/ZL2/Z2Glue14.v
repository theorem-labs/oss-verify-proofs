(** * ZL2.Z2Glue14 — rt_glue64 at zlib 1.4's RT zops (DhRt14.zo14RT) with Z2Inst's inflate half (pc-inflate,
                ;           s2: price rt_glue64 at 1.4). NEW.

    zo14RT differs from DhRt.zoRT in the deflate call only (DhRt14.v l.37). IH64 and IHL name only the inflate
    fields and c_bound / c_uncompress2, so they hold at any deflate call once they hold at one: [zoD dc] is zo2 with
    its deflate call replaced by a Section variable [dc], and [ih64_any] / [ihl_any] move the two facts from
    dc := rt_dcall (= zo2) to any dc. (Stating them over a variable keeps conversion from comparing the 1.3.1 and 1.4
    deflate functions, which it otherwise tries first and does not finish.) DH64 at zo14RT is M0J/DOut64.dh64_rt14.
    With RtTrunc, the round trip holds at every file system whose file is bytes.
    This is the 1.4 instance only IF 1.4's inflate is modelled by Z2Inst's z2_ii / z2_ic (I4bRun.zstep at
    ivar_ref); a 1.4 inflate with its own model needs IH64 / IHL again. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import D4dLoop D4d14 D4d14Twin D5Compress2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.DhRt ubsan_agrees.ZL2.Z2Inst ubsan_agrees.ZL2.DhRt14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtGlueFileRun ubsan_agrees.ZL2.Z2IH17 ubsan_agrees.ZL2.Z2IH64 plain_halts.ZL2.RtTrunc.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DOut64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.
Local Open Scope Z_scope.

Section D.
Context {ptr : Type}.
Variable p : ptr.
Variable junk : list Z.
Variable grant : ptr * list Z.
Variable ie : istate ptr -> Z.

Definition zoD (dc : DSt -> list Z -> Z -> Z -> Z * DSt * Z * list Z) : zops :=
  mkZops DSt (istate ptr) rt_dinit dc rt_dend rt_dtin rt_dtout (z2_ii p junk) (z2_ic grant) ie z2_iti z2_ito
    rt_cbound rt_compress2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec.

(** irun and ireach are stated over the whole record, so they move between deflate calls by induction. *)
Lemma irun_D : forall dc dc' (s : istate ptr) u ops, irun (zoD dc) s u ops = irun (zoD dc') s u ops.
Proof.
  intros dc dc' s u ops. revert s u. induction ops as [|o ops IH]; intros s u; [reflexivity|].
  cbn [irun]. change (i_call (zoD dc)) with (z2_ic grant). change (i_call (zoD dc')) with (z2_ic grant).
  destruct (z2_ic grant s (u ++ io_extra o) (io_ao o) (io_fl o)) as [[[rc s1] used] outb].
  rewrite (IH s1). reflexivity.
Qed.

Lemma ireach_D : forall dc dc' (s0 s : istate ptr), ireach (zoD dc) s0 s -> ireach (zoD dc') s0 s.
Proof.
  intros dc dc' s0 s H. induction H as [|s inb ao fl ret s' used out Hr IH Hb Ha Hf E].
  - apply IR0.
  - exact (IRs (zoD dc') s0 s inb ao fl ret s' used out IH Hb Ha Hf E).
Qed.

Lemma ifeed_ok_D : forall dc dc' (s0 : istate ptr) ops, ifeed_ok (zoD dc) s0 ops -> ifeed_ok (zoD dc') s0 ops.
Proof.
  intros dc dc' s0 ops [H1 H2]. split; [exact H1|].
  intros ops1 o ops2 E N. rewrite (irun_D dc' dc). exact (H2 ops1 o ops2 E N).
Qed.

Section Any.
Variable dc : DSt -> list Z -> Z -> Z -> Z * DSt * Z * list Z.

Lemma ih2p_any : forall P, IH2P P (zoD rt_dcall) -> IH2P P (zoD dc).
Proof.
  intros P H f w enc X iwb s0 ops s u obs outs J W I F E R FO.
  rewrite (irun_D dc rt_dcall) in R.
  exact (H f w enc X iwb s0 ops s u obs outs J W I F E R (ifeed_ok_D dc rt_dcall s0 ops FO)).
Qed.

Lemma ih3p_any : forall P K, IH3P P (zoD rt_dcall) K -> IH3P P (zoD dc) K.
Proof.
  intros P K H f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' J W I F E R NS CTX LEN FM R2 FO.
  rewrite (irun_D dc rt_dcall) in R, R2.
  exact (H f w enc X iwb s0 ops s u obs outs more s' u' obs' outs' J W I F E R NS CTX LEN FM R2
           (ifeed_ok_D dc rt_dcall s0 ops FO)).
Qed.

Lemma ih4p_any : forall P, IH4P P (zoD rt_dcall) -> IH4P P (zoD dc).
Proof.
  intros P H f w enc X iwb s0 ops s u obs outs t n J W I F FP FED R FO.
  rewrite (irun_D dc rt_dcall) in R.
  exact (H f w enc X iwb s0 ops s u obs outs t n J W I F FP FED R (ifeed_ok_D dc rt_dcall s0 ops FO)).
Qed.

Lemma ihc_any : IHC (zoD rt_dcall) -> IHC (zoD dc).
Proof.
  intros [H1 H2]. split; [exact H1|].
  intros f w iwb s0 s inb ao fl ret s' used out JW IW I RE Hb Ha Hf E.
  exact (H2 f w iwb s0 s inb ao fl ret s' used out JW IW I (ireach_D dc rt_dcall s0 s RE) Hb Ha Hf E).
Qed.

Lemma ih7_any : IH7 (zoD rt_dcall) -> IH7 (zoD dc).
Proof.
  intros H f w iwb s0 s JW IW I RE. exact (H f w iwb s0 s JW IW I (ireach_D dc rt_dcall s0 s RE)).
Qed.

Lemma ih64_any : IH64 (zoD rt_dcall) -> IH64 (zoD dc).
Proof.
  intros (H1 & H2 & (K & HK & H3) & H4 & HC & H6 & H7).
  split; [exact H1|]. split; [exact (ih2p_any _ H2)|].
  split; [exists K; split; [exact HK|exact (ih3p_any _ _ H3)]|].
  split; [exact (ih4p_any _ H4)|]. split; [exact (ihc_any HC)|]. split; [exact H6|exact (ih7_any H7)].
Qed.

Lemma ihl_any : IHL (zoD rt_dcall) -> IHL (zoD dc).
Proof.
  intros (H2 & (K & HK & H3) & H4).
  split; [exact (ih2p_any _ H2)|]. split; [exists K; split; [exact HK|exact (ih3p_any _ _ H3)]|].
  exact (ih4p_any _ H4).
Qed.
End Any.

Definition zo14 : zops := zoD (rt_dcall14 deflate14c).

Theorem ih64_zo14 : Z2IH17.IE_OK ie -> IH64 zo14.
Proof.
  intros HE. apply (ih64_any (rt_dcall14 deflate14c)).
  exact (Z2IH64.ih64_zo2 ptr p junk grant ie HE).
Qed.

Theorem ihl_zo14 : IHL zo14.
Proof.
  apply (ihl_any (rt_dcall14 deflate14c)).
  exact (Z2IH64.ihl_zo2 ptr p junk grant ie OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec).
Qed.

Theorem dh64_zo14 : DH64 zo14.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DOut64.dh64_rt14 _ _ _ _ _ _ _). Qed.

Theorem rt_glue64_zo14 : Z2IH17.IE_OK ie ->
  forall fs : rt_fs, RtTrunc.FS_BYTES fs ->
  forall inp, bytes inp -> rlen inp < 2 ^ 32 ->
  exists fuel tr, rtl_entry zo14 fs fuel inp = ROk tr.
Proof.
  intros HE.
  apply (RtTrunc.rt_of_fs_len _ (fun n => n < 2 ^ 32)).
  intros fs HF inp HB HL.
  exact (RtGlueFileRun.rt_glue64 _ dh64_zo14 (ih64_zo14 HE) ihl_zo14 fs HF inp HB HL).
Qed.

End D.

(** zo14 is DhRt14.zo14RT at Z2Inst's inflate half, by definition. *)
Lemma zo14_is_zo14RT : forall (ptr : Type) (p : ptr) junk grant ie,
  zo14 p junk grant ie
  = zo14RT (istate ptr) (z2_ii p junk) (z2_ic grant) ie z2_iti z2_ito OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec.
Proof. reflexivity. Qed.
