(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerRangesA SerializerRegionA SerializerWritesA StructuredLayoutA StructuredStateA MessageStringA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_strlenA A_zallocA EntryKitA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA GlobRelroHeapA Callee6a CalleeI6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS RoLitSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module D:=SerializerRangesA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Local Lemma gz_literal_padding : forall a text m, RoLitSA.ro_lit_b a text = true -> mem_inv psegsAS m ->
  exists sl, bytes_at psegsAS m a (GzStateP.zbytes text ++ Z_to_bv 8 0 :: sl) /\ length sl = 7%nat.
Proof.
  intros a text m H MI. unfold RoLitSA.ro_lit_b in H.
  destruct (image_bytes psegsAS (a + Z.of_nat (length text) + 1) 7) as [sl|] eqn:IM; [| discriminate].
  pose proof (image_bytes_length psegsAS 7 _ _ IM) as LS.
  apply andb_prop in H as [H HI]. apply andb_prop in H as [H LO]. apply andb_prop in H as [RB _].
  apply Z.leb_le in HI, LO. exists sl. split; [|exact LS].
  apply ro_bytes_b_sound in RB.
  assert (B : bytes_at psegsAS m a (map (Z_to_bv 8) (text ++ [0]) ++ sl)).
  { apply Mem.ro_bytes_at; [exact MI|exact LO|rewrite length_app,length_map,length_app,LS; cbn [length]; lia|exact RB]. }
  rewrite map_app, <-app_assoc in B. exact B.
Qed.

Definition chars R m p (str pad:list byte) :=
 let n:=Z.of_nat(length str)+1 in
 0<p /\ bytes_at psegsAS m p (str++Z_to_bv 8 0::pad) /\ ~In (Z_to_bv 8 0) str /\
 (-(p+n)) mod 8 <= Z.of_nat(length pad) /\ Z.of_nat(length pad)<=7 /\
 shz psegsAS m p n /\ Callee6a.asan_win m p n /\ rng R p (n+Z.of_nat(length pad)) /\
 CalleeF6a.win_shad_rng R p n.

Lemma from_data {rc:runConstT} R m p text : MessageStringA.string_data R m p text ->
 exists pad, chars R m p (GzStateP.zbytes text) pad /\ p+Z.of_nat(length text)+1+Z.of_nat(length pad)<=ATOP+8.
Proof.
 intros (POS & NN & slack & BY & SIZE & BND & SH & AW & RR & RS).
 set (n:=zlength text+1) in *. set (k:= (-(p+n)) mod 8) in *.
 pose proof (Z.mod_pos_bound (-(p+n)) 8 ltac:(lia)) as KB. fold k in KB.
 set (pad:=firstn (Z.to_nat k) slack).
 assert (LEN:Z.of_nat(length pad)=k) by (unfold pad;rewrite length_firstn;unfold zlength in SIZE;lia).
 assert (SUB:bytes_at psegsAS m p (GzStateP.zbytes text++Z_to_bv 8 0::pad)).
 { rewrite <-(firstn_skipn (Z.to_nat k) slack) in BY. change (bytes_at psegsAS m p (GzStateP.zbytes text++([Z_to_bv 8 0]++pad)++skipn (Z.to_nat k) slack)) in BY.
   rewrite app_assoc in BY;apply bytes_at_app in BY;exact (proj1 BY). }
 exists pad. unfold chars. change (length (GzStateP.zbytes text)) with (length(map (Z_to_bv 8) text)). rewrite length_map,LEN. fold (zlength text);fold n. split;[|unfold n in *;unfold zlength in *;lia].
 split;[exact POS|]. split;[exact SUB|]. split;[apply ser_gz_siteSU_proof.zbytes_nonul;exact NN|].
 split;[lia|]. split;[lia|]. split;[exact SH|]. split;[exact AW|]. split;[eapply rng_sub;[exact RR|lia|lia]|exact RS].
Qed.
Section Static.
Context {rc:runConstT}.
Lemma static : forall F RNG m a text,
  fpA F RNG -> ATOP <= ac_lo F -> mem_inv psegsAS m -> GlobShzA.glob_shz_tabA m ->
  RoLitSA.ro_lit_b a text = true ->
  In (a,Z.of_nat (length text)+1) GlobShzA.ASAN_GLOBALS_A -> ~ GlobShzA.relro_globA a ->
  a+Z.of_nat (length text)+8 <= AddrAS.img_hi ->
  (shadow_of AddrAS.img_lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64*(a/64)) /\
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64*((a+(Z.of_nat (length text)+1)+63)/64)) <= shadow_of AddrAS.img_hi) ->
  exists sl, chars RNG m a (GzStateP.zbytes text) sl /\ a+Z.of_nat(length text)+1+Z.of_nat(length sl)<=ac_lo F.
Proof.
  intros F RNG m a text (_ & _ & RI & RSI & _) LO MI GS RB ROW NR PAD [SLO SHI].
  destruct (gz_literal_padding a text m RB MI) as (sl & B & LS).
  destruct (RoLitSA.ro_lit_of_b a text RB) as (_ & _ & BY).
  destruct (GlobShzA.glob_okA m a (Z.of_nat (length text)+1) GS ROW NR) as [SH AW].
  pose proof GlobShzA.asan_globals_rowsA as ROWS. rewrite Forall_forall in ROWS.
  destruct (ROWS _ ROW) as (AL & _). cbn [fst] in AL.
  assert (I0 : 0 < AddrAS.img_lo) by (vm_compute; easy).
  assert (IB : AddrAS.img_hi <= SHB) by (vm_compute; easy).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  assert (IT : AddrAS.img_hi <= ATOP) by (apply GzCallInstSA.gzc_img_below).
  assert (LZ : length (GzStateP.zbytes text) = length text) by apply length_map.
  exists sl. unfold chars. rewrite LS,LZ. split;[|lia].
  split; [lia|]. split; [exact B|].
  split; [apply ser_gz_siteSU_proof.zbytes_nonul;exact BY|].
  split; [pose proof (Z.mod_pos_bound (- (a+(Z.of_nat (length text)+1))) 8 ltac:(lia)); lia|].
  split;[lia|]. split; [exact SH|]. split; [exact AW|].
  split; [eapply rng_sub; [exact RI|lia|lia]|].
  unfold CalleeF6a.win_shad_rng. eapply rng_sub; [exact RSI|exact SLO|lia].
Qed.

End Static.
