(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ShadowA DASImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface ADslRanges AInstanceMSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a ShadowSym Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHPA UncompressWindowFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcUwKitA UncompressInflateStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
Import ListNotations.
Open Scope Z_scope.

Local Notation io := AddrAS.d_sc_io.
Local Notation hull := (io-32).
Local Notation size := 32832.
Local Notation inside := GzipDecompStaticOutputA.inside.
Definition rows CI := exists iv, In iv CI /\ fst iv<=hull /\ hull+size<=snd iv.
Definition fixed CI p n := rows CI /\ inside p n.

Lemma concrete : rows AInstanceMSA.aci_I.
Proof.
  unfold rows.
  match goal with |- exists iv, _ => eexists (_,_) end.
  split;[apply AInstanceMSA.drv_aci;unfold ADslRanges.drv_img_ranges;
     do 8 right;left;reflexivity|cbn;lia].
Qed.

Lemma row_at CI x : rows CI -> hull<=x<hull+size -> ABase.in_ranges CI x.
Proof. intros (iv & member & low & high) at_x;exists iv;split;[exact member|lia]. Qed.

Lemma slice CI p n a k : fixed CI p n -> p<=a -> a+k<=p+n -> fixed CI a k.
Proof. intros [protected bounds] low high;split;[exact protected|].
  unfold inside in *;lia. Qed.

Lemma counters p n x : inside p n -> p<=x<p+n -> ~UncompressInflateStmtA.zcXA x.
Proof.
  intros bounds addr changed. unfold UncompressInflateStmtA.zcXA in changed.
  assert (hook : DASImg.PAEF_BLOCK+12<=io \/ io+32769<=DASImg.PAEF_BLOCK+8)
     by (vm_compute;first [left;discriminate|right;discriminate]).
  assert (errno : RTlsA.RERRNO_A+4<=io \/ io+32769<=RTlsA.RERRNO_A)
     by (vm_compute;first [left;discriminate|right;discriminate]).
  unfold inside in bounds;lia.
Qed.

Section Frame.
Context {rc:runConstT}.

Lemma client CI LB sp p n x : fixed CI p n -> p<=x<p+n -> AMalloc_iface.aclient_addr CI LB sp x.
Proof. intros [protected bounds] addr;right;left;apply (row_at _ _ protected);unfold inside in bounds;lia. Qed.

Lemma client_range CI LB sp p n a k : fixed CI p n -> p<=a -> a+k<=p+n ->
  AMalloc_iface.aclient_range CI LB sp a k.
Proof.
  intros [(iv & member & low & high) bounds] start stop. left;right;left.
  exists iv;split;[exact member|unfold inside in bounds;lia].
Qed.

Lemma shadow_client CI LB sp x : rows CI -> hull<=x<hull+size ->
  AMalloc_iface.aclient_addr CI LB sp (ShadowA.shadow_of x).
Proof. intros protected addr;do 3 right;exists x;split.
  - right;left;now apply (row_at _ _ protected).
  - rewrite A_infwHPA.shad_shadow_ofI;reflexivity.
Qed.

Lemma keep m m' CI p n : fixed CI p n -> 0<n ->
  (forall x,hull<=x<hull+size -> UncompressWindowFrameA.eqonU m m' (ShadowA.shadow_of x)) ->
  ShadowA.shz Segs6a.s6a_segs m p n -> Callee6a.asan_win m p n ->
  ShadowA.shz Segs6a.s6a_segs m' p n /\ Callee6a.asan_win m' p n.
Proof.
  intros [_ bounds] pos equal shadow window. unfold inside in bounds. split.
  - apply (ZcUwKitA.shz_keepZ m m' p n ltac:(lia) pos shadow).
    intros a addr. rewrite ZcUwKitA.nshz_eqZ in addr by lia.
    rewrite ShadowSym.shadow_of_div in addr. change (2^3) with 8 in addr.
    replace a with (ShadowA.shadow_of (8*(a-2147450880))).
    + apply equal;Z.to_euclidean_division_equations;lia.
    + rewrite ShadowSym.shadow_of_div;change (2^3) with 8;Z.to_euclidean_division_equations;lia.
  - 

    set (span := ABase.mkABlock (ABase.ABFake 0) hull size).
    exact (ZcUwKitA.asan_win_keep_fkZ m m' [] [span] 0 0 hull size p n
      (or_introl eq_refl) eq_refl eq_refl ltac:(lia) ltac:(lia) pos
      ltac:(lia) ltac:(lia) window equal).
Qed.
End Frame.
