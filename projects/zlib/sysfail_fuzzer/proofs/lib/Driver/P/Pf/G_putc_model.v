(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzWrite_m GzErrorS StrError GzRunS GzRunFacts GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_write_one.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Definition putc_cont (a c : Z) : gzst -> GH -> ZIface.SM ZHooksS.zgS (Z * gzst) :=
  fun g1 hk =>
    ZIface.sbind (if gz_skip g1 =? 0 then ZIface.sret (0, g1)
                  else GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
      (fun rg => let '(z, g2) := rg in
         if z =? -1 then ZIface.sret (-1, g2)
         else ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 a [c mod 256] 1)
                (fun rg => let '(put, g3) := rg in ZIface.sret (if put =? 1 then c mod 256 else -1, g3))).

Lemma putc_z_split : forall (g : gzst) (a c : Z),
  GzPut_m.gz_guard_w g = true ->
  (fun hk => GzPut_m.gzputc_m hk g a c)
  = (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => putc_cont a c g1 hk)).
Proof. intros g a c HG. unfold GzPut_m.gzputc_m. rewrite HG. reflexivity. Qed.

Definition putc_ni (g1 : gzst) : gzptr := if gz_avail_in g1 =? 0 then GpBuf 0 else gz_next_in g1.
Definition putc_have (g1 : gzst) : Z := GzWrite_m.ptr_off (putc_ni g1) + gz_avail_in g1.
Definition putc_g' (g1 : gzst) (c : Z) : gzst :=
  gz_set_pos (SysState.s64 (gz_pos g1 + 1)) (gz_set_avail_in (gz_avail_in g1 + 1)
    (gz_set_in (GzWrite_m.buf_set (gz_in g1) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g1)) (putc_have g1) [c mod 256]))
       (gz_set_next_in (putc_ni g1) g1))).

Lemma sbind_ret_s : forall {S A B : Type} (a : A) (f : A -> ZIface.SM S B) (s : S),
  ZIface.sbind (ZIface.sret a) f s = f a s.
Proof. reflexivity. Qed.

Lemma sbind_at : forall {S A B : Type} (m : ZIface.SM S A) (f : A -> ZIface.SM S B) (s : S) (a : A) (s' : S),
  m s = MRet (a, s') -> ZIface.sbind m f s = f a s'.
Proof. intros S A B m f s a s' H. unfold ZIface.sbind. rewrite H. reflexivity. Qed.

Lemma putc_cont_eq : forall a c g1 gh,
  gz_skip g1 = 0 -> 1 < gz_size g1 -> gz_u32 (gz_size g1) -> 0 <= putc_have g1 -> putc_have g1 < gz_size g1 ->
  putc_cont a c g1 (ZHooksS.hooksS ZHooksD.G0) gh = MRet ((c mod 256, putc_g' g1 c), gh).
Proof.
  intros a c g1 gh SK S1 SU H0 HL.
  pose proof (G_write_one.gz_write_one ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
                StrError.strerror_m g1 a (c mod 256) gh SK S1 SU) as GW.
  cbv zeta in GW. specialize (GW H0 HL).
  unfold putc_cont. replace (gz_skip g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact SK).
  cbv iota. rewrite sbind_ret_s. cbv beta iota.
  change (0 =? -1) with false. cbv iota.
  rewrite (sbind_at _ _ _ _ _ GW). cbv beta iota.
  change (1 =? 1) with true. cbv iota. reflexivity.
Qed.

Lemma putc_cont_runL : forall a c g1 own,
  gz_skip g1 = 0 -> 1 < gz_size g1 -> gz_u32 (gz_size g1) -> 0 <= putc_have g1 -> putc_have g1 < gz_size g1 ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (putc_cont a c g1) own (fun _ _ => True).
Proof.
  intros a c g1 own SK S1 SU H0 HL gh SW.
  exists (c mod 256, putc_g' g1 c), gh, [].
  split; [exact (putc_cont_eq a c g1 gh SK S1 SU H0 HL) |].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact I |].
  split; [reflexivity |].
  split; [cbn; lia |].
  split; [constructor |].
  split; [cbn; lia |].
  split; [exact SW | exact I].
Qed.

Lemma putc_cont_lfr : forall a c g1,
  gz_skip g1 = 0 -> 1 < gz_size g1 -> gz_u32 (gz_size g1) -> 0 <= putc_have g1 -> putc_have g1 < gz_size g1 ->
  GzRunFacts.gz_lfr ZHooksD.G0 (putc_cont a c g1).
Proof.
  intros a c g1 SK S1 SU H0 HL gh a' gh' E l.
  rewrite (putc_cont_eq a c g1 gh SK S1 SU H0 HL) in E. injection E as <- <-.
  exact (putc_cont_eq a c g1 _ SK S1 SU H0 HL).
Qed.
