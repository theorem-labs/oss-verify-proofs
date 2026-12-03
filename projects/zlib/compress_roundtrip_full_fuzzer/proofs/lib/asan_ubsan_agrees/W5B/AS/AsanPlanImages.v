(* w5b-carry (          ): AS/AsanPlanImages.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* [B14]                         DEV d1 (behind B AsanInit,             ): asan_res_sizes is the sum of this file's own B reserved list (        +         + 0x2000 +          =         , what vm_compute gives); the literal          was a pass artefact (+0x800, the same delta as AsanInit's 2242752 -> 2244800).  d2: segment 3 of the B 1.4          is          = 5491392 bytes (its          text:          chars, data ends at byte 16368), so asan_hex3 / asan_len3 / the byte lookup use 5491392, and the zero window after the 20480-byte prefix is 2 * (5491392 - 20480) =          chars (ASan: segment 3 is         ). *)
(* w5a-carry (            ): AS/AsanPlanImages.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 34e3083126ffdf63c6dad42a5cd2235e *)
(* [comment removed for export] *)

(* L1a (            ,           ,           s2): the two-world form. The original asan image is named only as Tgt_compress_roundtrip_full_fuzzer_both.M and by position (ImgOS.AsanOSegs), so this file builds at mat-gz1 and at the patched materials alike *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.ImgOS.AsanOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World.Tgt_compress_roundtrip_full_fuzzer_both.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.StoreOk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AgentLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanAcctImages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanHexScan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanHexZero.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanTablesA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanNodesMmLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AP.
Open Scope Z_scope.

Definition ASEGS := Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments.
Definition AITAB : itab := mk_itab ASEGS ASAN_A_TEXT_LO ASAN_A_TEXT_N.

Lemma asan_wx : wx_segs_nowrap ASEGS.
Proof. exact Asan_wx_nowrap. Qed.

Definition segs_in_hull_b (segs : list Segment) (lo hi : Z) : bool :=
  forallb (fun seg => (lo <=? Z.of_N (seg_base seg)) && (Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? hi))%bool segs.

Lemma find_segment1_none_outside : forall segs lo hi x,
  segs_in_hull_b segs lo hi = true -> (x < lo \/ hi <= x) -> find_segment segs x 1 = None.
Proof.
  induction segs as [|s l IH]; intros lo hi x Hb Hx; [reflexivity|].
  cbn [segs_in_hull_b forallb] in Hb. apply andb_true_iff in Hb as [Hs Hl].
  apply andb_true_iff in Hs as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  cbn [find_segment].
  replace (Z.leb (Z.of_N (seg_base s)) x && Z.leb (x + 1) (Z.of_N (seg_base s) + Z.of_N (seg_size s)))%bool with false.
  - exact (IH lo hi x Hl Hx).
  - symmetry. apply andb_false_iff. destruct Hx as [Hx|Hx]; [left | right]; apply Z.leb_gt; lia.
Qed.

Lemma asan_segs_in_hull : segs_in_hull_b ASEGS (img_lo ASAN_A) (img_hi ASAN_A) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_in_hull : forall a : word,
  APS.in_hull ASAN_A (bv_unsigned a) = false -> find_segment ASEGS (bv_unsigned a) 1 = None.
Proof.
  intros a H. apply (find_segment1_none_outside ASEGS (img_lo ASAN_A) (img_hi ASAN_A)); [exact asan_segs_in_hull|].
  unfold APS.in_hull in H. apply andb_false_iff in H as [H|H]; [apply Z.leb_gt in H; left | apply Z.ltb_ge in H; right]; lia.
Qed.

Lemma asan_res_len : APS.res_len_ok ASEGS ASAN_A.
Proof. vm_compute. reflexivity. Qed.

(*          (               )             the reserved list is computed, not written out (it was stale for the v6
   image: l.68 red). chain_cover checks that the intervals, in order, cover [lo, hi) without a hole. *)
Fixpoint chain_cover (lo hi : Z) (l : list (word * word)) : bool :=
  match l with
  | [] => Z.leb hi lo
  | iv :: r => if Z.leb hi lo then true
               else (Z.leb (bv_unsigned (fst iv)) lo && Z.ltb lo (bv_unsigned (fst iv) + bv_unsigned (snd iv))
                     && chain_cover (bv_unsigned (fst iv) + bv_unsigned (snd iv)) hi r)%bool
  end.

Lemma chain_cover_sound : forall l lo hi, chain_cover lo hi l = true -> forall z, lo <= z < hi ->
  exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).
Proof.
  induction l as [|iv r IH]; intros lo hi H z Hz; cbn [chain_cover] in H.
  - apply Z.leb_le in H. lia.
  - destruct (Z.leb hi lo) eqn:Hhl; [apply Z.leb_le in Hhl; lia|].
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    destruct (Z_lt_le_dec z (bv_unsigned (fst iv) + bv_unsigned (snd iv))) as [Hlt|Hge].
    + exists iv. split; [left; reflexivity | lia].
    + destruct (IH _ _ H3 z ltac:(lia)) as (iv' & Hin & Hb). exists iv'. split; [right; exact Hin | exact Hb].
Qed.

Lemma asan_res_hull : Forall (fun iv => img_lo ASAN_A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi ASAN_A) (segments_reserved ASEGS).
Proof.
  assert (B : forallb (fun iv : word * word => (img_lo ASAN_A <=? bv_unsigned (fst iv))
                        && (bv_unsigned (fst iv) + bv_unsigned (snd iv) <=? img_hi ASAN_A))%bool (segments_reserved ASEGS) = true)
    by (vm_compute; reflexivity).
  apply Forall_forall. intros iv Hin. rewrite forallb_forall in B. specialize (B iv Hin).
  apply andb_prop in B as [B1 B2]. apply Z.leb_le in B1. apply Z.leb_le in B2. lia.
Qed.

Lemma asan_hull_cover : AsanNodesMmLib.hull_cover ASEGS ASAN_A.
Proof.
  unfold AsanNodesMmLib.hull_cover. split; [vm_compute; reflexivity|].
  apply chain_cover_sound. vm_compute. reflexivity.
Qed.

Lemma asan_hull_ok : APS.hull_ok ASAN_A.
Proof. unfold APS.hull_ok. cbn [img_lo img_hi ASAN_A]. unfold KHI. repeat split; reflexivity || lia. Qed.

Lemma asan_shadow_ok : APS.shadow_ok ASAN_A.
Proof. unfold APS.shadow_ok. cbn [shadow_off ASAN_A]. lia. Qed.

Lemma asan_res_sizes : APS.sum_sizes (segments_reserved ASEGS) = img_hi ASAN_A - img_lo ASAN_A.   (*           was a stale literal *)
Proof. vm_compute. reflexivity. Qed.

Lemma asan_hex2 : scanN AsanOSegs.aobytes2 64 0 8192 = true.
Proof. vm_compute. reflexivity. Qed.
(*          (               )             segment 3 is scanned over its whole computed length asan_seg3_n (the old prefix
   length was stale for the v6 image: the rw window reached past it). *)
Definition asan_seg3_n : N := Z.to_N (Uint63.to_Z (PrimString.length AsanOSegs.aobytes3) / 2).
Lemma asan_seg3_n_eq : asan_seg3_n = ltac:(let v := eval vm_compute in asan_seg3_n in exact v).
Proof. vm_compute. reflexivity. Qed.
Lemma asan_hex3 : scanN AsanOSegs.aobytes3 64 0 asan_seg3_n = true.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_len2 : Z.to_N (Uint63.to_Z (PrimString.length AsanOSegs.aobytes2) / 2) = 8192%N.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_len3 : (asan_seg3_n <= Z.to_N (Uint63.to_Z (PrimString.length AsanOSegs.aobytes3) / 2))%N.
Proof. apply N.le_refl. Qed.

Lemma asan_segs_eq : ASEGS = [AsanOSegs.aoseg0; AsanOSegs.aoseg1; AsanOSegs.aoseg2; AsanOSegs.aoseg3].
Proof. exact AsanOSegs.aosegs_eq. Qed.

Lemma asan_rw_window : forall m (x : word),
  0xc0000 <= bv_unsigned x < 0x5ff000 -> wview ASEGS m x <> None.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [discriminate|].
  destruct (find_segment ASEGS (bv_unsigned x) 1) as [seg|] eqn:Hf.
  - apply find_segment_some_spec in Hf as (Hin & Hb & Ht).
    unfold ASEGS in Hin. rewrite AsanOSegs.aosegs_rec in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_base seg_size seg_writable seg_perms seg_bytes string_has Ascii.eqb] in Hb, Ht |- *.
    + exfalso. lia.
    + exfalso. lia.
    + cbn -[segment_byte_at AsanOSegs.aobytes2]. apply (segment_byte_at_some1 _ 8192); [exact asan_hex2 | rewrite asan_len2; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
    + cbn -[segment_byte_at AsanOSegs.aobytes3]. apply (segment_byte_at_some1 _ asan_seg3_n); [exact asan_hex3 | exact asan_len3 | rewrite asan_seg3_n_eq, Z2N.id by lia; cbn in Hb, Ht; lia].
  - exfalso. destruct (Z.lt_ge_cases (bv_unsigned x) 0xc2000) as [Hl|Hl].
    + apply (find_segment_none_spec _ _ _ Hf AsanOSegs.aoseg2);
        [rewrite asan_segs_eq; cbn; tauto | rewrite AsanOSegs.aoseg2_rec; cbn; lia].
    + apply (find_segment_none_spec _ _ _ Hf AsanOSegs.aoseg3);
        [rewrite asan_segs_eq; cbn; tauto | rewrite AsanOSegs.aoseg3_rec; cbn; lia].
Qed.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanInit.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.

Definition APH : PhdrInfo := Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs.

Lemma asan_img_facts : img_facts ASEGS ASAN_A APH.
Proof.
  constructor.
  - repeat split; reflexivity.
  - cbn [img_lo img_hi ASAN_A]. lia.
  - vm_compute. reflexivity.
  - exact asan_res_hull.
  - exact asan_res_sizes.
  - cbn [rw_lo rw_len ASAN_A]. split; [lia|]. intros m x Hx. apply asan_rw_window. lia.
  - exact asan_shadow_ok.
Qed.
