(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzRdOpsM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation put := GzUngetcInvP.put_list.
#[local] Abbreviation buffer := GzLeafStateAU.buf_okA.

Local Lemma put_byte (m m' : mem) L bid data a i hi c :
  buffer m L (Some (bid,data)) a (i+1) hi -> 0 <= i ->
  Frame.wmono psegsAUS m m' ->
  (forall x, a <= x < a + Z.of_nat (length data) -> x <> a+i -> m' (wa x) = m (wa x)) ->
  GzLeafStateAU.blk_shA m' a (Z.of_nat (length data)) ->
  rw_cells psegsAUS m' (a+i) [C1 (Z_to_bv 8 c)] ->
  buffer m' L (Some (bid,put i c data)) a i hi.
Proof.
  intros (blk & span & end_range & (left & right & parts) & _) nonnegative write agree sh byte_at.
  assert (len : length (put i c data) = length data).
  { pose proof (GzUngetcInvP.put_list_len i c data ltac:(lia)). lia. }
  destruct parts as [[wf all_bytes] writable]. cbn [cells_wf cell_wf] in wf.
  destruct wf as (left_count & live_count & right_count & _).
  cbn [cells_bytes cbytes] in all_bytes. rewrite app_nil_r in all_bytes.
  apply bytes_at_app in all_bytes as [prefix suffix].
  rewrite <- (firstn_skipn (Z.to_nat i) left) in prefix. apply bytes_at_app in prefix as [prefix _].
  destruct byte_at as [[_ stored] _]. cbn [cells_bytes cbytes app] in stored.
  unfold GzLeafStateAU.buf_okA. rewrite len. split; [exact blk|]. split; [lia|]. split; [exact end_range|].
  split; [|exact sh]. exists (firstn (Z.to_nat i) left), right.
  rewrite GzUngetcRepP.slice_put by lia. unfold zbytes. cbn [map]. rewrite GzUngetcRepP.zbv8_mod.
  apply InitMem.rw_cells_of_parts.
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_cons, length_map.
    unfold zbytes in live_count. rewrite length_map in live_count. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split.
    + eapply GzLeafStateAU.bytes_at_agreeA; [exact prefix|].
      intros n bound. rewrite length_firstn in bound. apply agree; lia.
    + rewrite length_firstn.
      apply (proj2 (bytes_at_app psegsAUS m' _ [Z_to_bv 8 c] (map (Z_to_bv 8) (gz_slice data (i+1) hi) ++ right))).
      split.
      * eapply InitMem.bytes_at_eqa; [exact stored|lia].
      * eapply InitMem.bytes_at_eqa with (a:=a + Z.of_nat (length left)).
        -- eapply GzLeafStateAU.bytes_at_agreeA; [exact suffix|].
           intros n bound. unfold zbytes in live_count, bound. rewrite length_app, length_map in bound.
           rewrite length_map in live_count. apply agree; lia.
        -- cbn [length]. lia.
  - eapply Frame.wr_at_transport; [|exact write].
    eapply InitMem.wr_at_sub; [exact writable| |]; cbn [cells_size csize]; lia.
Qed.

Local Lemma empty_at m L bid data a k :
  buffer m L (Some (bid,data)) a 0 0 -> 0 <= k <= Z.of_nat (length data) ->
  buffer m L (Some (bid,data)) a k k.
Proof.
  intros (blk & _ & _ & (left & right & parts) & sh) offset.
  pose proof (proj1 (proj1 parts)) as wf.
  cbn [cells_wf cell_wf Z.to_nat] in wf. destruct wf as (left_length & _ & right_length & _).
  destruct left as [|x left]; [|cbn in left_length; lia].
  split; [exact blk|]. split; [lia|]. split; [lia|]. split; [|exact sh].
  exists (firstn (Z.to_nat k) right), (skipn (Z.to_nat k) right).
  eapply InitMem.rw_cells_recast; [exact parts| | |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. unfold zbytes, gz_slice. rewrite Z.sub_diag.
    cbn [Z.to_nat firstn map length]. repeat split; lia.
  - cbn [cells_bytes cbytes]. unfold zbytes, gz_slice. rewrite !Z.sub_diag.
    cbn [Z.to_nat firstn map app]. rewrite !app_nil_r. apply firstn_skipn.
  - cbn [cells_size csize]. lia.
Qed.

Theorem output_with_space (m m' : mem) L a p c g bid data :
  GzipUngetcTail.space g -> gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
  (0 < gz_have g -> 0 < gz_next g) ->
  buffer m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
  Frame.wmono psegsAUS m m' -> amem_rng p 248 ->
  (a + 2*gz_size g <= p \/ p+248 <= a) ->
  let i := (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1 in
  Frame.munch [(p,p+4); (p+8,p+24); (a+i,a+i+1); (p+92,p+96)] m m' ->
  rw_cells psegsAUS m' (a+i) [C1 (Z_to_bv 8 c)] ->
  let h := GzipBufferedUngetc.pushed c g in
  buffer m' L (gz_out h) a (fst (gz_out_live h)) (snd (gz_out_live h)).
Proof.
  intros (mode & size & room) data_at width next before writable client apart.
  cbv zeta. set (i := (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1). intros writes stored.
  rewrite data_at in before.
  pose proof before as (_ & span & upper & _ & shadow).
  assert (bounds : 0 <= i < Z.of_nat (length data)).
  { unfold gz_out_live in span, upper. rewrite mode, Z.eqb_refl in span, upper.
    unfold i. destruct (Z.eqb_spec (gz_have g) 0) as [zero|positive]; [lia|].
    assert (yes : (0 <? gz_have g) = true) by (apply Z.ltb_lt; lia).
    rewrite yes in span, upper. cbn [fst snd] in span, upper. specialize (next ltac:(lia)). lia. }
  pose proof (proj2 shadow) as client_out.
  assert (agree : forall x, a <= x < a + Z.of_nat (length data) -> x <> a+i -> m' (wa x) = m (wa x)).
  { intros x inside distinct. apply writes. rewrite wa_unsigned; [cbn [Frame.outside fst snd]; repeat split; lia|].
    unfold amem_rng, SHB, HIGHMEM_LO in client_out. lia. }
  assert (sh : GzLeafStateAU.blk_shA m' a (Z.of_nat (length data))).
  { assert (each : forall x, a <= x < a + Z.of_nat (length data) -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros x inside. apply writes.
      assert (bound : SHB <= shadow_of x < HIGHMEM_LO).
      { unfold amem_rng, HIGHMEM_LO, SHB in client_out. unfold shadow_of, HIGHMEM_LO, SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
      rewrite wa_unsigned by (unfold SHB, HIGHMEM_LO in bound; lia).
      unfold amem_rng in client, client_out. cbn [Frame.outside fst snd]. destruct client, client_out; repeat split; lia. }
    eapply GzLeafStateAU.blk_shA_agree; [unfold amem_rng, HIGHMEM_LO in client_out; lia|exact shadow|apply each; lia|exact each]. }
  unfold GzipBufferedUngetc.pushed. destruct (Z.eqb_spec (gz_have g) 0) as [zero|positive].
  - rewrite GzUngetcRepP.push_empty_live by exact mode. cbn [fst snd].
    rewrite GzUngetcInvP.push_empty_out, data_at.
    change (buffer m' L (Some (bid,put (2*gz_size g-1) c data)) a (2*gz_size g-1) (2*gz_size g)).
    unfold i in agree, stored, bounds. eapply put_byte with (m:=m); try assumption; [|lia].
    replace (2*gz_size g-1+1) with (2*gz_size g) by lia. apply empty_at; [|lia].
    unfold gz_out_live in before. rewrite mode, Z.eqb_refl, zero in before. exact before.
  - assert (ahead : 0 < gz_have g) by lia. specialize (next ahead).
    rewrite (proj2 (Z.eqb_neq (gz_next g) 0) ltac:(lia)).
    rewrite GzUngetcRepP.push_live by (exact mode || lia). cbn [fst snd].
    rewrite GzUngetcInvP.push_out, data_at.
    change (buffer m' L (Some (bid,put (gz_next g-1) c data)) a (gz_next g-1) (gz_next g+gz_have g)).
    unfold i in agree, stored, bounds.
    eapply put_byte with (m:=m); try assumption; [|lia].
    replace (gz_next g-1+1) with (gz_next g) by lia. unfold gz_out_live in before.
    rewrite mode, Z.eqb_refl, (proj2 (Z.ltb_lt _ _) ahead) in before. exact before.
Qed.

Theorem output (m m' : mem) L a p c g bid data :
  GzipBufferedUngetc.initialized g -> gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
  (0 < gz_have g -> 0 < gz_next g) ->
  buffer m L (gz_out g) a (fst (gz_out_live g)) (snd (gz_out_live g)) ->
  Frame.wmono psegsAUS m m' -> amem_rng p 248 ->
  (a + 2*gz_size g <= p \/ p+248 <= a) ->
  let i := (if gz_have g =? 0 then 2*gz_size g else gz_next g)-1 in
  Frame.munch [(p,p+4); (p+8,p+24); (a+i,a+i+1); (p+92,p+96)] m m' ->
  rw_cells psegsAUS m' (a+i) [C1 (Z_to_bv 8 c)] ->
  let h := GzipBufferedUngetc.pushed c g in
  buffer m' L (gz_out h) a (fst (gz_out_live h)) (snd (gz_out_live h)).
Proof.
  intros ready. apply output_with_space. now apply GzipUngetcTail.space_at_entry.
  Qed.
