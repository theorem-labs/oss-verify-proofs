(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts
     GzDeflCalls GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzCompKitA () := KReplay.lz_vm "##<:I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz6GzDefs4gzst00!s}v_z00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list00C:!tcg4GzAW:GzCompKitA7!s/&2ck!tO25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!uL?1C!vir5s_ain!s|s6g_strm!w%~Kit7ck_same!u3s:in_advanc!t%t5set_z!s|s7out_put!w5~Kit6ck_advK!{<72eq!zYvx_pos!s|s3g_x!{Uweek!s}wkip!s}wize!#7;r6gz_src00!#4Qusrc!s|s8g_direct!v}vwant".
Open Scope Z_scope.

Section CompKit.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.

(** A stream's state depends only on its private part and its allocations. *)
Hypothesis Hzrd_keep : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law asegs addr zri iblocks.
(** Everything the gz layer owns lies below the stack (gz_error's new message, apart from a caller's buffer
    above [sp]). *)
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Hzrd_weak : zrd_weak_law zrd.

(** The handle relations below are over a flag function [fl] ([gz_zstate]'s [zrd (fl r)] at the handle's
    [reset] test [r]): gz_comp's deflate loop carries a live flag its handle's [reset] does not show. *)
Section Gen.
Variable fl : bool -> bool.
Local Notation zf := (fun r : bool => zrd (fl r)).

(** The handle's memory survives a stretch that keeps its footprint and the caller's pending input. *)
Lemma gz_rel_keep : forall m m' g,
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  0 <= s_ain (g_strm g) ->
  keeps asegs (gz_fp addr dblocks iblocks g) m m' ->
  (forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells asegs m (addr (g_self g) + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs)) ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g Hrel Hain0 Hk Hu.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Hblk : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gz_fp addr dblocks iblocks g))
    by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| exact Hblk| lia|].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). specialize (Hin Hs).
      apply (u8arr_agree asegs m m' _ _ Hin).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      apply (keeps_agree_iv asegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). specialize (Hout Hol).
      apply (u8arr_agree asegs m m' _ _ Hout).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      apply (keeps_agree_iv asegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact Huser|].
      destruct Huser as (ua & Eni & Hu8 & Hsep & Hua & Hub & Hoff & Hob). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree asegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      change (Z.of_nat (length bs)) with (zlen bs).
      apply (Hu bs off ua eq_refl Ha Hua ltac:(lia)).
      unfold zs_head in Hzs. rewrite <- Eni.
      exact (rw_cells_prefix asegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs).
    - apply (u8arr_agree asegs m m' _ _ Hpath).
      assert (Hi : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      apply (keeps_agree_iv asegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. apply (u8arr_agree asegs m m' _ _ (Hmsg p bs Em)).
      assert (Hi : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
      apply (keeps_agree_iv asegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree asegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hblk|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        apply (in_fp addr _ pn). apply in_owned_z. unfold z_allocs. rewrite Ez. exact Hpn. }
  split; assumption.
Qed.

(** The caller's pending input: its [next_in] cell read the same, it is still above [sp]. *)
Lemma user_src_agree : forall m m' sp file (g : G),
  user_src asegs m sp file g -> agree_on m m' (file + GZ_OFF_STRM) 8 -> user_src asegs m' sp file g.
Proof.
  intros m m' sp file g H Hag bs off ua E1 E2 E3 E4 Hb. apply (H bs off ua E1 E2 E3 E4).
  eapply bytes_at_agree; [exact Hb|]. intros x Hx. symmetry. apply Hag. rewrite length_le8 in Hx. lia.
Qed.

(** ... and a stretch that changes nothing above [sp] keeps it. *)
Lemma user_keep_premise : forall m m' sp file (g : G),
  user_src asegs m sp file g -> (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x) ->
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells asegs m (file + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs).
Proof.
  intros m m' sp file g H Hab bs off ua E1 E2 E3 E4 Hc.
  pose proof (rw_cells_bytes_at asegs _ _ _ Hc) as Hb. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  pose proof (H bs off ua E1 E2 E3 E4 Hb) as Hsp.
  intros x Hx. apply Hab. lia.
Qed.

(** Eight bytes read one word. *)
Lemma le8_bytes_unique : forall m A v w, bytes_at asegs m A (le8 v) -> bytes_at asegs m A (le8 w) -> v = w.
Proof.
  intros m A v w (_ & _ & Hv) (_ & _ & Hw).
  assert (E : le8 v = le8 w).
  { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
    - rewrite <- (Hv i), <- (Hw i) by (rewrite length_le8; lia). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 v) i)), (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; lia).
      reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.

(** A slice of a run of model bytes. *)
Lemma bytes_at_lsub : forall m A l off n, bytes_at asegs m A (gz_bytes l) -> 0 <= off -> 0 <= n -> off + n <= zlen l ->
  bytes_at asegs m (A + off) (gz_bytes (lsub l off n)).
Proof.
  intros m A l off n Hb Ho Hn Hl. unfold lsub, zlen, gz_bytes in *.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in Hb. rewrite map_app in Hb. apply bytes_at_app in Hb.
  destruct Hb as [_ Hb]. rewrite length_map, length_firstn in Hb.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length l))) with off in Hb by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma bytes_at_firstn : forall m A (l : list Z) k, bytes_at asegs m A (gz_bytes l) -> bytes_at asegs m A (gz_bytes (firstn k l)).
Proof.
  intros m A l k Hb. unfold gz_bytes in *. rewrite <- (firstn_skipn k l) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

(** The [avail_in] bytes at [next_in]. *)
Lemma avail_bytes : forall m g inp outp ni nxt start skip no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni -> g_size g <> 0 -> s_ain (g_strm g) <> 0 ->
  0 <= s_ain (g_strm g) -> bytes_at asegs m ni (gz_bytes (in_avail g)).
Proof.
  intros m g inp outp ni nxt start skip no how eof past rst ao Hf Hmem Hs Ha Ha0.
  destruct Hmem as (Hin & _ & Huser & _ & _). destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfn & _).
  specialize (Huser Ha). specialize (Hfn Ha). unfold in_avail.
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct (Hfi Hs) as (p & Ep & Einp). subst ni. destruct Huser as [Ho Hob].
    apply bytes_at_lsub; [exact (proj1 (Hin Hs))| lia| lia| lia].
  - destruct Huser as (ua & -> & Hb & _ & _ & _ & Ho & Hob).
    apply bytes_at_lsub; [exact Hb| lia| lia| lia].
Qed.

(** Every allocation the handle owns lies outside its state block. *)
Lemma fp_self_sep : forall (g : G) iv, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
  addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g).
Proof.
  intros g iv Hd Hin. unfold gz_fp, gz_allocs in Hd. cbn [fp_of map ivs_disjoint fst snd] in Hd.
  destruct Hd as [Hd _]. rewrite Forall_forall in Hd. exact (Hd iv Hin).
Qed.

(** [sext.w] of a small count. *)
Lemma swrap32_small : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r, (Z.mod_small v) by lia. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.


Lemma land_31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483647 = v.
Proof. intros v Hv. change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.


(** The sign bit of a small count as an int. *)

Lemma swrap32_id : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** A 64-bit difference compared signed. *)

Lemma gz_ok_advance : forall (g : G) k, gz_ok g -> 0 <= k <= s_ain (g_strm g) -> gz_ok (in_advance k g).
Proof.
  intros g k Hok Hk. unfold gz_ok, out_live in *.
  cbn [in_advance set_ain set_src set_strm g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start
       g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.

Lemma owned_advance : forall (g : G) k, owned dblocks iblocks (Some (in_advance k g)) = owned dblocks iblocks (Some g).
Proof.
  intros g k. cbn [owned]. unfold in_advance, gz_allocs, gz_owned, z_allocs.
  cbn [set_ain set_src set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z]. reflexivity.
Qed.

Lemma owned_xnext : forall (g : G) k, owned dblocks iblocks (Some (set_xnext k g)) = owned dblocks iblocks (Some g).
Proof.
  intros g k. cbn [owned]. unfold set_xnext, gz_allocs, gz_owned, z_allocs.
  cbn [set_x g_self g_size g_in g_out g_path g_msg g_strm s_z]. reflexivity.
Qed.

Lemma gz_ok_xnext : forall (g : G) k, gz_ok g -> 0 <= k <= 2 * g_size g -> gz_ok (set_xnext k g).
Proof.
  intros g k Hok Hk. unfold gz_ok, out_live in *.
  cbn [set_xnext set_x g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start
       g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.

(** The caller's pending input after [next_in += k]: the same buffer, still above [sp]. *)
Lemma user_src_advance : forall m m' sp file (g : G) inp outp ni k,
  user_src asegs m sp file g -> gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  bytes_at asegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bytes_at asegs m' (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 (ni + k))) ->
  0 <= k <= s_ain (g_strm g) ->
  user_src asegs m' sp file (in_advance k g).
Proof.
  intros m m' sp file g inp outp ni k H Hmem Hb Hb' Hk bs off ua Esrc Ha Hua Hub Hcell.
  unfold in_advance in Esrc, Ha. cbn [set_ain set_src set_strm g_strm s_src s_ain] in Esrc, Ha.
  destruct Hmem as (_ & _ & Huser & _ & _).
  assert (Ha0 : s_ain (g_strm g) <> 0) by lia.
  specialize (Huser Ha0).
  destruct (s_src (g_strm g)) as [o|bs0 o] eqn:Eo; [discriminate|]. inversion Esrc; subst bs0 off.
  destruct Huser as (ua0 & Eni & _ & _ & Hua0 & Hub0 & Ho & Hob).
  pose proof (le8_bytes_unique m' _ _ _ Hb' Hcell) as E.
  apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit_wrap in E.
  rewrite !Z.mod_small in E by (unfold zlen in *; lia).
  assert (ua = ua0) by lia. subst ua.
  apply (H bs o ua0 Eo Ha0 Hua0 ltac:(unfold zlen in *; lia)). rewrite <- Eni. exact Hb.
Qed.

Lemma in_avail_len : forall m g inp outp ni, gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  s_ain (g_strm g) <> 0 -> 0 <= s_ain (g_strm g) -> zlen (in_avail g) = s_ain (g_strm g).
Proof.
  intros m g inp outp ni Hmem Ha Ha0. destruct Hmem as (_ & _ & Huser & _ & _). specialize (Huser Ha).
  unfold in_avail, lsub, zlen. destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. unfold zlen in Hob. rewrite length_firstn, length_skipn. lia.
  - destruct Huser as (ua & _ & _ & _ & _ & _ & Ho & Hob). unfold zlen in Hob. rewrite length_firstn, length_skipn. lia.
Qed.

(** After [next_in += k; avail_in -= k] (the direct write's chunk), the handle is [in_advance k g]. *)
Lemma rel_in_advance : forall m m' g k nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  rw_cells asegs m' A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (* 1.4: the stream is at A + 136, so next_in / avail_in are [A + 136, A + 148) *)
  munch [(A + 136, A + 148)] m m' -> wmono asegs m m' ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head (ni + k) (s_ain (g_strm g) - k) ti no ao to p1 p2) ->
  0 <= k <= s_ain (g_strm g) ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (in_advance k g).
Proof.
  intros m m' g k nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hhead Hf Hmem Hz Hdisj Hrng Hmu Hwm Hzs' Hk.
  assert (Efp : gz_fp addr dblocks iblocks (in_advance k g) = gz_fp addr dblocks iblocks g).
  { unfold in_advance, gz_fp, gz_allocs, gz_owned, z_allocs.
    cbn [set_ain set_src set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z s_src s_ain s_nout s_aout].
    reflexivity. }
  (* everything but the two cells lies outside [A + 136, A + 148) *)
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A + 136 \/ A + 148 <= a) -> 0 <= n ->
                 disjoint_from [(A + 136, A + 148)] a n).
  { intros a n H Hn. cbn. unfold GZ_STATE_SIZE in H. split; [lia| exact I]. }
  pose proof (Forall_inv Hrng) as Hr0. cbn [fst snd] in Hr0.
  exists nxt, inp, outp, start, skip, (ni + k), no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  cbn [in_advance set_ain set_src set_strm g_self g_x g_mode g_fd g_path g_size g_want g_direct g_level g_strategy
       g_seek g_err g_msg s_ain].
  unfold msg_addr in *. cbn [set_ain set_src set_strm g_msg].
  split.
  { exact Hhead. }
  split; [exact Hzs'|].
  split.
  { destruct Hf as (Hfi & Hfo & Hfx & Hfr & Hfs & Hfk & Hfn & Hfc & Hf9).
    pose proof Hmem as (_ & _ & Huser9 & _).
    unfold gz_fields, out_live, comp_live.
    cbn [in_advance set_ain set_src set_strm g_size g_in g_out g_mode g_direct g_x g_strm g_start g_how g_eof g_past
         g_reset g_seek g_skip s_ain s_src s_nout s_aout].
    split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfs|].
    split; [exact Hfk|]. split; [| split; [exact Hfc|]].
    { intros Ha'. assert (Ha : s_ain (g_strm g) <> 0) by lia. specialize (Hfn Ha).
      destruct (s_src (g_strm g)) as [off|bs off]; [lia| exact I]. }
    (* next_in moves with the offset, inside [in] *)
    intros Hw. destruct (Hf9 Hw) as [Hf9a Hf9b]. split.
    - intros Hs. specialize (Hf9a Hs).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [| exact I].
      destruct Hf9a as [[E1 E2] | (E1 & E2 & E3)].
      + left. split; [lia|].
        destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|].
        specialize (Huser9 Z0). try rewrite Esrc in Huser9. lia.
      + right. lia.
    - intros Hs. destruct (Hf9b Hs) as [E1 E2]. rewrite E1. cbn. split; [f_equal; lia| lia]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    unfold gz_mem, out_live.
    cbn [in_advance set_ain set_src set_strm g_size g_in g_out g_mode g_direct g_strm g_path g_msg s_ain s_src].
    rewrite Efp.
    split.
    { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
      destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport asegs _ _ _ _ _ Hi Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
      destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport asegs _ _ _ _ _ Ho Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Ha'. assert (Ha : s_ain (g_strm g) <> 0) by lia. specialize (Huser Ha).
      destruct (s_src (g_strm g)) as [off|bs off].
      - destruct Huser as [Ho Hob]. split; lia.
      - destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [lia|]. split; [| split; [exact Hsep| lia]].
        pose proof (Forall_inv Hsep) as Hs0. cbn [fst snd] in Hs0. fold A in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. apply Hout; [| unfold gz_bytes; lia].
        unfold gz_bytes, zlen in *. rewrite length_map. unfold GZ_STATE_SIZE in Hs0. lia. }
    split.
    { apply (u8arr_transport asegs _ _ _ _ _ Hpath Hmu Hwm).
      assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
      cbn [length]. lia. }
    intros p bs Em. apply (u8arr_transport asegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
    assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. cbn [in_advance set_ain set_src set_strm g_strm s_z].
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps asegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps asegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia. }
  rewrite Efp. split; assumption.
Qed.

(** The handle's memory outside its state block survives writes inside it. *)
Lemma gz_mem_munch : forall lo hi m m' g inp outp nxt start skip ni no how eof past rst ao,
  let A := addr (g_self g) in
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono asegs m m' -> A <= lo -> hi <= A + GZ_STATE_SIZE ->
  gz_mem asegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros lo hi m m' g inp outp nxt start skip ni no how eof past rst ao A Hf Hmem Hdisj Hmu Hwm Hlo Hhi.
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A) -> 0 <= n -> disjoint_from [(lo, hi)] a n).
  { intros a n H Hn. cbn. split; [lia| exact I]. }
  destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
  split.
  { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
    destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport asegs _ _ _ _ _ Hi Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
    destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport asegs _ _ _ _ _ Ho Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
          [destruct Hol as [Hs _]; exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off]; [exact Huser|].
    destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
    exists ua. split; [exact Eni|]. split; [| split; [exact Hsep| tauto]].
    pose proof (Forall_inv Hsep) as Hs0. cbn [fst snd] in Hs0. fold A in Hs0.
    eapply bytes_at_transport; [exact Hb| exact Hmu|]. apply Hout; [| unfold gz_bytes; lia].
    unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  split.
  { apply (u8arr_transport asegs _ _ _ _ _ Hpath Hmu Hwm).
    assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                    (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  intros p bs Em. apply (u8arr_transport asegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
  assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
    by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
  pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
  fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
  cbn [length]. lia.
Qed.

(** The stream's state survives writes inside the state block that miss its private part. *)
Lemma gz_zstate_munch : forall lo hi m m' (g : G) ti to,
  let A := addr (g_self g) in
  gz_zstate asegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono asegs m m' -> A <= lo -> hi <= A + 176 ->
  gz_zstate asegs zf zri d_tin d_tout i_tin i_tout m' (A + GZ_OFF_STRM) g ti to.
Proof.
  intros lo hi m m' g ti to A Hz Hdisj Hmu Hwm Hlo Hhi.
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps asegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps asegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
Qed.

(** After writes inside the head and the stream's public cells, the handle is [g'] if the new cells
    are [g']'s and [g'] has [g]'s footprint, input and stream (whose state, before the writes, is given at
    [g']: its flag follows [reset]). *)
Lemma rel_hz : forall lo hi m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao
                      nxt' start' skip' no' how' eof' past' rst' ao' pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono asegs m m' -> A <= lo -> hi <= A + 176 ->
  rw_cells asegs m' A (head_cells addr g' nxt' inp outp start' skip' how' eof' past' rst' pad0 pad1) ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1' p2') ->
  gz_fields addr g' inp outp nxt' start' skip' ni no' how' eof' past' rst' ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) -> s_z (g_strm g') = s_z (g_strm g) ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros lo hi m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao nxt' start' skip' no' how' eof'
         past' rst' ao' pad0 pad1 p1' p2' A Hf Hmem Hz Hdisj Hrng Hmu Hwm Hlo Hhi Hhead' Hzs' Hf'
         Eself Ein Eout Epath Emsg Esize Emode Edirect Esrc Eain Ez.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs, buf_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Esize, Ez.
    reflexivity. }
  pose proof (gz_mem_munch lo hi m m' g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hdisj Hmu Hwm
                ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)) as Hmem'.
  pose proof (gz_zstate_munch lo hi m m' g' ti to) as Hz'. cbv zeta in Hz'. rewrite Eself in Hz'.
  specialize (Hz' Hz ltac:(rewrite Efp; exact Hdisj) Hmu Hwm ltac:(lia) ltac:(lia)).
  exists nxt', inp, outp, start', skip', ni, no', ti, to, how', eof', past', rst', ao', pad0, pad1, p1', p2'.
  split; [exact Hhead'|]. split; [exact Hzs'|]. split; [exact Hf'|].
  split.
  { unfold gz_mem, out_live in *. rewrite Esize, Ein, Eout, Emode, Edirect, Eain, Esrc, Epath, Emsg, Efp. exact Hmem'. }
  split; [exact Hz'|].
  rewrite Efp. split; assumption.
Qed.

(** A pure step of the model ([gd_deflate], [gd_reset]) answered by a call whose act returns it. *)

Lemma implM_ret_bind : forall {A B} (a : A) (k : A -> M St B) s Q ms,
  implM asegs (k a) s Q ms -> implM asegs (mbind (mret a) k) s Q ms.
Proof. intros A B a k s Q ms H. exact H. Qed.

(** ** The compress path: deflate, deflateReset and gz_error on a live compressing handle *)

(* (the plain image's [corrupt_bytes] is dropped: deflate's A post rules out Z_STREAM_ERROR) *)

Lemma gzbytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma u8arr_app : forall m a l1 l2,
  u8arr asegs m a (l1 ++ l2) <-> u8arr asegs m a l1 /\ u8arr asegs m (a + Z.of_nat (length l1)) l2.
Proof.
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.

Lemma lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma lput_split : forall l off bs, 0 <= off -> off + zlen bs <= zlen l ->
  lput l off bs = firstn (Z.to_nat off) l ++ lput (skipn (Z.to_nat off) l) 0 bs.
Proof.
  intros l off bs H1 H2. unfold lput. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add]. rewrite skipn_skipn.
  replace (length bs + Z.to_nat off)%nat with (Z.to_nat off + length bs)%nat by lia. reflexivity.
Qed.

Lemma lsub_tail : forall l off n, 0 <= off -> 0 <= n -> off + n = zlen l -> lsub l off n = skipn (Z.to_nat off) l.
Proof. intros l off n H1 H2 H3. unfold lsub, zlen in *. apply firstn_all2. rewrite length_skipn. lia. Qed.

Lemma in_avail_nil : forall (g : G), s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros g E. unfold in_avail, lsub. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

Lemma in_avail_len0 : forall m (g : G) inp outp ni, gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  0 <= s_ain (g_strm g) -> zlen (in_avail g) = s_ain (g_strm g).
Proof.
  intros m g inp outp ni Hmem Ha. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - rewrite (in_avail_nil g E), E. reflexivity.
  - exact (in_avail_len m g inp outp ni Hmem E Ha).
Qed.

Lemma zs_head_mod : forall ni ai ti no ao to p1 p2,
  zs_head ni ai ti no ao to p1 p2 = zs_head (ni mod 2 ^ 64) ai ti no ao to p1 p2.
Proof. intros. unfold zs_head. rewrite Z_to_bv_mod64. reflexivity. Qed.

Lemma disjoint_from_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

(** A live compressing handle's footprint, element by element. *)
Lemma gz_fp_live : forall (g : G) pi po d, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZDef d ->
  gz_fp addr dblocks iblocks g =
    (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + zlen (b_data (g_in g)))
    :: (addr po, addr po + zlen (b_data (g_out g)))
    :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
    :: fp_of addr (msg_allocs g) ++ fp_of addr (dblocks d).
Proof.
  intros g pi po d Hs Hpi Hpo Ez. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, z_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. unfold fp_of. cbn [app map fst snd].
  destruct (g_msg g) as [[q cs]|]; cbn [app map fst snd]; reflexivity.
Qed.

(** What a stream call (deflate, deflateReset) must leave alone of a live compressing handle: the head,
    [in], the first [k] bytes of [out] (deflate's window is the rest), the path, the message. *)
Definition zkeep (g : G) (inp outp k : Z) : list (Z * Z) :=
  [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (inp, inp + zlen (b_data (g_in g))); (outp, outp + k);
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (msg_allocs g).

Lemma zkeep_disj : forall (g : G) pi po d k we,
  let A := addr (g_self g) in
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_PUB) :: (addr po + k, addr po + we)
            :: (A + GZ_OFF_STRM + ZSTREAM_PUB, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (dblocks d))
           (zkeep g (addr pi) (addr po) k).
Proof.
  intros g pi po d k we A Hs Hpi Hpo Ez Hdisj Hk1 Hk2 Hk3.
  rewrite (gz_fp_live g pi po d Hs Hpi Hpo Ez) in Hdisj.
  unfold zkeep, disj_all, msg_allocs in *. subst A.
  unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil. pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
  unfold zlen in *.
  destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
    repeat match goal with
           | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
           | H : _ /\ _ |- _ => destruct H
           end; cbn [fst snd] in *;
    repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; repeat split; try lia;
              apply disjoint_from_forall;
              match goal with H : Forall _ (map _ (dblocks d)) |- _ =>
                eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia end|]);
    apply Forall_nil.
Qed.

Lemma disj_all_drop2 : forall a b W K, disj_all (a :: b :: W) K -> disj_all (a :: W) K.
Proof.
  intros [a1 a2] [b1 b2] W K H. unfold disj_all in *. eapply Forall_impl; [| exact H].
  intros [x y] Hxy. cbn [disjoint_from fst snd] in *. destruct Hxy as (H1 & H2 & H3). split; assumption.
Qed.

Lemma owned_in_drop2 : forall O a b W, owned_in addr O (a :: b :: W) -> owned_in addr O (a :: W).
Proof.
  intros O a b W H. unfold owned_in in *. apply Forall_cons_iff in H. destruct H as [Ha H].
  apply Forall_cons_iff in H. destruct H as [_ H]. constructor; assumption.
Qed.

(** The stream, a stretch of [out] and the stream's blocks lie inside what a live handle owns. *)
Lemma owned_in_live : forall (g : G) pi po d k we,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g))
    ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: (addr po + k, addr po + we)
     :: fp_of addr (dblocks d)).
Proof.
  intros g pi po d k we Hs Hpi Hpo Ez Hk1 Hk2 Hk3. unfold owned_in.
  assert (Efo : fp_of addr (owned dblocks iblocks (Some g)) = gz_fp addr dblocks iblocks g) by reflexivity.
  rewrite Efo, (gz_fp_live g pi po d Hs Hpi Hpo Ez).
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr po), (addr po + zlen (b_data (g_out g))). split; [right; right; left; reflexivity|].
    cbn [fst snd]. lia. }
  apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
  right. right. right. right. apply in_or_app. right. destruct iv as [a b]. exact Hiv.
Qed.

Lemma kx_off_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** What a stream call keeps of a live handle is owned. *)
Lemma zkeep_owned : forall (g : G) pi po k,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> 0 <= k <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g)) (zkeep g (addr pi) (addr po) k).
Proof.
  intros g pi po k Hs Hpi Hpo Hk. unfold owned_in, zkeep.
  assert (Hself : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned dblocks iblocks (Some g))))
    by (left; reflexivity).
  assert (Hin : In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (pi, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Hpi]).
  assert (Hout : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hs| exact Hpo]).
  assert (Hpath : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                     (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil. unfold zlen in *.
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [exact Hself|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr pi), (addr pi + Z.of_nat (length (b_data (g_in g)))). split; [exact Hin| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr po), (addr po + Z.of_nat (length (b_data (g_out g)))). split; [exact Hout| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (Z.of_nat (length (snd (g_path g))) + 1)).
    split; [exact Hpath| cbn [fst snd]; lia]. }
  unfold msg_allocs. destruct (g_msg g) as [[q cs]|] eqn:Em; cbn [fp_of map app fst snd]; [| apply Forall_nil].
  apply Forall_cons; [| apply Forall_nil]. exists (addr q), (addr q + (zlen cs + 1)).
  split; [| cbn [fst snd]; lia].
  right. apply (in_fp addr _ (q, zlen cs + 1)). apply (in_owned_msg _ _ _ _ _ Em).
Qed.

(** deflate's output window misses the stream and the stream's blocks. *)
Lemma win_apart : forall (g : G) pi po d k n,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> 0 <= n -> k + n <= zlen (b_data (g_out g)) ->
  disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                 :: fp_of addr (dblocks d)) (addr po + k) n.
Proof.
  intros g pi po d k n Hs Hpi Hpo Ez Hdisj Hk Hn Hkn.
  rewrite (gz_fp_live g pi po d Hs Hpi Hpo Ez) in Hdisj. cbn [ivs_disjoint] in Hdisj.
  destruct Hdisj as (Dself & _ & Dout & _).
  apply Forall_cons_iff in Dself. destruct Dself as [_ Dself]. apply Forall_cons_iff in Dself. destruct Dself as [Dso _].
  cbn [fst snd] in Dso.
  apply Forall_cons_iff in Dout. destruct Dout as [_ Dout]. apply Forall_app in Dout. destruct Dout as [_ Ddbl].
  cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  split; [lia|]. apply disjoint_from_forall. eapply Forall_impl; [| exact Ddbl].
  intros [x y] Hxy. cbn [fst snd] in *. lia.
Qed.

(** deflate's input: none, or in [in] apart from the stream and its blocks, or the caller's buffer above
    [sp] (as [user_src] says). *)
Lemma in_place_live : forall m (g : G) pi po d inp outp nxt start skip ni no how eof past rst ao (sp sp' : word) file,
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) ->
  user_src asegs m sp file g -> bytes_at asegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bv_unsigned sp' <= bv_unsigned sp ->
  in_place addr dblocks (owned dblocks iblocks (Some g)) sp' (addr (g_self g) + GZ_OFF_STRM) ni d (in_avail g).
Proof.
  intros m g pi po d inp outp nxt start skip ni no how eof past rst ao sp sp' file
         Hcl Hpi Hpo Ez Hf Hmem Hdisj Ha0 Hus Hcell Hsp.
  unfold in_place.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [left; exact (in_avail_nil g E)|]. right.
  rewrite (in_avail_len m g inp outp ni Hmem E Ha0).
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp). rewrite Hpi in Ep. inversion Ep; subst p.
  revert Hfni Huser. destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - left. destruct Huser as [Ho Hob].
    split.
    + apply Forall_cons; [| apply Forall_nil]. exists (addr pi), (addr pi + zlen (b_data (g_in g))).
      split; [right; apply (in_fp addr _ (pi, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hsz| exact Hpi]|].
      cbn [fst snd]. unfold zlen in *. lia.
    + pose proof Hdisj as Hd. rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hd. cbn [ivs_disjoint] in Hd.
      destruct Hd as (Dself & Din & _).
      apply Forall_cons_iff in Dself. destruct Dself as [Dsi _]. cbn [fst snd] in Dsi.
      apply Forall_cons_iff in Din. destruct Din as [_ Din]. apply Forall_cons_iff in Din. destruct Din as [_ Din].
      apply Forall_app in Din. destruct Din as [_ Ddbl].
      cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. unfold zlen in *.
      split; [lia|]. apply disjoint_from_forall. eapply Forall_impl; [| exact Ddbl].
      intros [x y] Hxy. cbn [fst snd] in *. lia.
  - right. destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob).
    assert (Hspua : bv_unsigned sp <= ua).
    { apply (Hus bs off ua Esrc E Hua); [lia|]. rewrite <- Eni. exact Hcell. }
    unfold zlen in *. lia.
Qed.

(** write's buffer at next_in ([put] of the pending bytes): inside [in], or a caller's buffer above [sp]. *)
Lemma write_place_in : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao (sp sp' : word) file put,
  g_size g <> 0 -> gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) <> 0 -> 0 <= put <= s_ain (g_strm g) ->
  user_src asegs m sp file g -> bytes_at asegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bv_unsigned sp' <= bv_unsigned sp ->
  (exists p k, In (p, k) (owned dblocks iblocks (Some g)) /\ addr p <= ni /\ ni + put <= addr p + k)
  \/ bv_unsigned sp' <= ni.
Proof.
  intros m g inp outp nxt start skip ni no how eof past rst ao sp sp' file put Hsz Hf Hmem E Hput Hus Hcell Hsp.
  pose proof Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). pose proof Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp).
  revert Hfni Huser. destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; intros Hfni Huser.
  - left. destruct Huser as [Ho Hob]. exists p, (zlen (b_data (g_in g))).
    split; [cbn [owned gz_allocs]; right; apply in_owned_in; [exact Hsz| exact Ep]|]. lia.
  - right. destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob).
    assert (Hspua : bv_unsigned sp <= ua).
    { apply (Hus bs off ua Esrc E Hua); [lia|]. rewrite <- Eni. exact Hcell. }
    lia.
Qed.

Lemma owned_setz : forall (g : G) d d', s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  owned dblocks iblocks (Some (set_z (ZDef d') g)) = owned dblocks iblocks (Some g).
Proof.
  intros g d d' Ez Ed. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [set_z set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z]. rewrite Ez, Ed. reflexivity.
Qed.

(** The caller's pending input, from the next_in cell's value at both memories. *)
Lemma user_src_cell : forall m m' sp file (g : G) v,
  user_src asegs m sp file g -> bytes_at asegs m (file + GZ_OFF_STRM) (le8 v) ->
  bytes_at asegs m' (file + GZ_OFF_STRM) (le8 v) -> user_src asegs m' sp file g.
Proof.
  intros m m' sp file g v H Hb Hb' bs off ua E1 E2 E3 E4 Hc.
  pose proof (le8_bytes_unique m' _ _ _ Hb' Hc) as E. subst v. exact (H bs off ua E1 E2 E3 E4 Hb).
Qed.

Lemma owned_defl : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  owned dblocks iblocks (Some (out_put outb (in_advance used (set_z (ZDef d') g)))) = owned dblocks iblocks (Some g).
Proof.
  intros g d d' used outb Ez Ed El. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_self g_size g_in g_out
       g_path g_msg g_strm b_ptr b_data s_z s_nout].
  rewrite Ez, Ed, El. reflexivity.
Qed.

Lemma fp_defl : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g))) = gz_fp addr dblocks iblocks g.
Proof.
  intros g d d' used outb Ez Ed El. unfold gz_fp.
  pose proof (owned_defl g d d' used outb Ez Ed El) as E. cbn [owned] in E. rewrite E. reflexivity.
Qed.

(** After deflate: [next_in += used], [avail_in -= used], its output at [next_out], the stream's new state;
    everything else as [zkeep] kept it, and a caller's pending input as it was. *)
Lemma rel_defl : forall m m' (g : G) d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao
                        pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  comp_live g -> out_ok g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells asegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  zlen (b_data (g_out g)) = g_size g ->
  keeps asegs (zkeep g inp outp (s_nout (g_strm g))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) -> dblocks d' = dblocks d ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (d_tin d') (no + zlen outb)
                                         (s_aout (g_strm g) - zlen outb) (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  u8arr asegs m' no (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
    (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  intros m m' g d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hcl Hout Hpi Hpo Ez Hhead Hf Hmem Hdisj Hrng Hol Hk Hus Hused Hob Ed Hzs Hzr Hwin.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hf as (Hfi & Hfo & Hfx & Hfr & Hfrst & Hfsk & Hfni & Hfcl & Hf9).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  destruct (Hfcl Hcl) as (Eno & Eao).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply lput_len; lia).
  assert (Efp : gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g)))
                = gz_fp addr dblocks iblocks g) by (exact (fp_defl g d d' used outb Ez Ed Hlen)).
  exists nxt, inp, outp, start, skip, (ni + used), (no + zlen outb), (d_tin d'), (d_tout d'), how, eof, past, rst,
         (s_aout (g_strm g) - zlen outb), pad0, pad1, p1', p2'.
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split.
  { split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfrst|].
    split; [exact Hfsk|].
    split.
    - cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Hfni Ha0). revert Hfni.
      destruct (s_src (g_strm g)) as [off|bs off]; cbv iota; [intros Hni; lia| intros _; exact I].
    - split.
      + intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm
                       s_nout s_aout]. split; lia.
      + (* next_in moves with the offset, inside [in] *)
        intros Hw. destruct (Hf9 Hw) as [Hf9a _].
        pose proof Hmem as (_ & _ & Huser9 & _).
        cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
             g_in g_size b_data].
        split; [| intros Hs0; exfalso; exact (Hsz Hs0)].
        intros _. specialize (Hf9a Hsz).
        destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [| exact I].
        destruct Hf9a as [[E1 E2] | (E1 & E2 & E3)].
        * left. split; [lia|].
          destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|].
          specialize (Huser9 Z0). try rewrite Esrc in Huser9. lia.
        * right. lia. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      rewrite (lput_split (b_data (g_out g)) (s_nout (g_strm g)) outb) by lia. rewrite gzbytes_app. apply u8arr_app. split.
      - pose proof (Hou Hol') as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))), gzbytes_app in Ho.
        apply u8arr_app in Ho. destruct Ho as [Ho1 _].
        apply (u8arr_agree asegs m m' _ _ Ho1).
        eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
        unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in *. lia.
      - unfold gz_bytes at 1. rewrite length_map, length_firstn.
        replace (outp + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm g))) (length (b_data (g_out g))))) with no
          by (unfold zlen in *; lia).
        rewrite <- (lsub_tail _ _ (s_aout (g_strm g))) by (unfold zlen in *; lia).
        exact Hwin. }
    split.
    { rewrite Efp.
      cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
           g_in b_data].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Huser Ha0). revert Huser.
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; cbv iota.
      - intros [Ho Hob']. split; lia.
      - intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
        exists ua. split; [lia|]. split.
        + apply (bytes_at_agree asegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
          exact (Hus bs off eq_refl Ha0 ua Eni Hua).
        + split; [exact Hsep|]. lia. }
    split.
    { apply (u8arr_agree asegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree asegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv; [exact Hk| unfold zkeep, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity| cbn [fst snd]; lia|]. cbn [fst snd].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_z].
    split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split; assumption.
Qed.

Lemma gz_ok_defl : forall (g : G) d' used outb, gz_ok g -> out_ok g -> comp_live g ->
  zlen (b_data (g_out g)) = g_size g -> 0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) ->
  gz_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  intros g d' used outb Hok Hout Hcl Hol Hu Hob.
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao). pose proof Hcl as (Hsz & Hmw & Hd0).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply lput_len; lia).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  unfold gz_ok, out_live in *.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_mode g_fd g_path
       g_size g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err
       g_strm s_ain s_nout s_aout b_data].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  rewrite Hlen. unfold in_int, zlen in *. repeat split; try assumption; try lia.
Qed.

Lemma out_ok_defl : forall (g : G) d' used outb, out_ok g -> comp_live g -> zlen outb <= s_aout (g_strm g) ->
  out_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  intros g d' used outb Hout Hcl Hob _. destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_size g_strm s_nout
       s_aout]. unfold zlen in *. lia.
Qed.

(** After deflateReset: the stream's new state, everything else as [zkeep] kept it. *)
Lemma rel_setz : forall m m' (g : G) d d' pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells asegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps asegs (zkeep g inp outp (zlen (b_data (g_out g)))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  dblocks d' = dblocks d ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) (d_tin d') no ao (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_z (ZDef d') g).
Proof.
  intros m m' g d d' pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hcl Hpi Hpo Ez Hhead Hf Hmem Hdisj Hrng Hk Hus Ed Hzs Hzr.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  assert (Efp : gz_fp addr dblocks iblocks (set_z (ZDef d') g) = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. cbn [set_z set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z].
    rewrite Ez, Ed. reflexivity. }
  exists nxt, inp, outp, start, skip, ni, no, (d_tin d'), (d_tout d'), how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { rewrite Efp. intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_z (ZDef d') g))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob'). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree asegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      exact (Hus bs off eq_refl Ha ua Eni Hua). }
    split.
    { apply (u8arr_agree asegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree asegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv;
      [exact Hk| unfold zkeep, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [set_z set_strm g_strm s_z]. split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split; assumption.
Qed.

Lemma ivs_disjoint_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.

(** What gz_error keeps of a live compressing handle besides its state block: the buffers, the path and
    the stream's allocations ([gz_error_stmt]'s [Orest]). *)
Definition err_rest (g : G) (pi po : ptr) (d : DS) : list (ptr * Z) :=
  [(pi, zlen (b_data (g_in g))); (po, zlen (b_data (g_out g))); (fst (g_path g), zlen (snd (g_path g)) + 1)]
  ++ dblocks d.




(** After gz_error on a live compressing handle: the new head cells and message, everything else kept. *)
Lemma rel_err_live : forall m m' (g g' : G) err pi po d nxt inp outp start skip ni no ti to how eof past rst ao
                            pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps asegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d)) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  err_result g err g' ->
  (forall bs0 off0, s_src (g_strm g) = SrcUser bs0 off0 -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua) ->
  rw_cells asegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr asegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d))) ->
  gz_rel asegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
Proof.
  intros m m' g g' err pi po d nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         Hcl Hpi Hpo Ez Hzs Hf Hmem Hz Hdisj Hrng Hk Hus Her Hulo Hhead' Hmsg'.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  subst inp outp.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  set (pre := [(A, A + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ (fp_of addr (msg_allocs g) ++ fp_of addr (dblocks d)))
    by (rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez); reflexivity).
  assert (Efp' : gz_fp addr dblocks iblocks (set_msg mg' (set_err e' (set_have h' g)))
                 = pre ++ (fp_of addr (msg_allocs (set_msg mg' (set_err e' (set_have h' g)))) ++ fp_of addr (dblocks d)))
    by (rewrite (gz_fp_live (set_msg mg' (set_err e' (set_have h' g))) pi po d Hsz Hpi Hpo Ez); reflexivity).
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply ivs_disjoint_app in Drest. destruct Drest as (_ & Ddbl & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rdbl].
  assert (Dxd : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) (fp_of addr (dblocks d))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  (* the new message lies apart from everything else *)
  assert (Hm' : forall q cs, mg' = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q) (pre ++ fp_of addr (dblocks d))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. subst mg'. destruct (Hmsg' q cs eq_refl) as (_ & Hq1 & Hq2 & Hq3).
    split; [exact Hq3| split; assumption]. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
      exists ua. split; [exact Eni|]. split.
      - apply (bytes_at_agree asegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
        exact (Hus bs off eq_refl Ha ua Eni Hua).
      - split; [| tauto].
        rewrite Efp in Hsep. apply Forall_app in Hsep. destruct Hsep as [Spre Srest]. apply Forall_app in Srest.
        destruct Srest as [_ Sdbl].
        rewrite Efp'. apply Forall_app. split; [exact Spre|]. apply Forall_app. split; [| exact Sdbl].
        unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
        destruct mg' as [[q cs]|] eqn:Emg; [| constructor].
        cbn [fp_of map fst snd]. constructor; [| constructor]. cbn [fst snd].
        pose proof (Hulo bs off eq_refl Ha ua Eni q cs eq_refl). lia. }
    split.
    { apply (u8arr_agree asegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm]. rewrite Ez in Hz |- *.
    destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
    apply Forall_cons.
    - exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
      unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
      right. unfold err_rest, fp_of. rewrite map_app. apply in_or_app. right. exact Hiv. }
  rewrite Efp'. unfold msg_allocs. cbn [set_msg set_err set_have set_x g_msg].
  split.
  - apply ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply ivs_disjoint_app. split; [destruct mg' as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Ddbl|].
      destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
      apply Forall_app in Hs. destruct Hs as [_ Hs]. eapply Forall_impl; [| exact Hs].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs & _ & _).
        rewrite Forall_forall in Hs. specialize (Hs a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxd. exact (Dxd a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rdbl].
    destruct mg' as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

End Gen.
Arguments gz_rel_keep {fl}.
Arguments rel_in_advance {fl}.
Arguments gz_zstate_munch {fl}.
Arguments rel_hz {fl}.
Arguments rel_defl {fl}.
Arguments rel_setz {fl}.
Arguments rel_err_live {fl}.


Lemma bytes_at_nil : forall m a, 0 <= a <= 2 ^ 64 -> bytes_at asegs m a [].
Proof. intros m a Ha. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]]. Qed.

Lemma owned_reset : forall (g : G) v, owned dblocks iblocks (Some (set_reset v g)) = owned dblocks iblocks (Some g).
Proof.
  intros g v. cbn [owned]. unfold set_reset, gz_allocs, gz_owned, z_allocs.
  cbn [g_self g_size g_in g_out g_path g_msg g_strm]. reflexivity.
Qed.

Lemma gz_ok_reset : forall (g : G) v, gz_ok g -> in_int v -> gz_ok (set_reset v g).
Proof.
  intros g v Hok Hv. unfold gz_ok, out_live in *.
  cbn [set_reset g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_strm].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.

Lemma gz_ok_outreset : forall (g : G), gz_ok g -> gz_ok (set_xnext 0 (set_nout 0 (set_aout (g_size g) g))).
Proof.
  intros g Hok. unfold gz_ok, out_live in *.
  cbn [set_xnext set_nout set_aout set_x set_strm g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout].
  destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  unfold in_int in *. repeat split; try assumption; try lia.
Qed.

(** deflate's Z_STREAM_ERROR (-2) through its 64-bit pattern. *)

(** next_in's bytes and the output window do not overlap (deflate_spec's premise). *)
Lemma defl_in_sep : forall m (g : G) pi po d inp outp nxt start skip ni no how eof past rst ao,
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) -> out_ok g ->
  zlen (b_data (g_out g)) = g_size g ->
  in_avail g = [] \/ ni + zlen (in_avail g) <= addr po + s_nout (g_strm g)
  \/ addr po + s_nout (g_strm g) + s_aout (g_strm g) <= ni.
Proof.
  intros m g pi po d inp outp nxt start skip ni no how eof past rst ao Hcl Hpi Hpo Ez Hf Hmem Hdisj Ha0 Hout Hol.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E]; [left; exact (in_avail_nil g E)|]. right.
  rewrite (in_avail_len m g inp outp ni Hmem E Ha0).
  pose proof Hcl as (Hsz & Hmw & Hd0). destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hdisj as Hd. rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hd. cbn [ivs_disjoint] in Hd.
  destruct Hd as (_ & Din & _). apply Forall_cons_iff in Din. destruct Din as [Dio _]. cbn [fst snd] in Dio.
  destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). destruct Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni E). specialize (Huser E).
  destruct (Hfi Hsz) as (p & Ep & Einp). rewrite Hpi in Ep. inversion Ep; subst p.
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. unfold zlen in *. lia.
  - destruct Huser as (ua & Eni & _ & Hsep & Hua & Hub & Ho & Hob).
    rewrite (gz_fp_live g pi po d Hsz Hpi Hpo Ez) in Hsep.
    apply Forall_cons_iff in Hsep. destruct Hsep as [_ Hsep]. apply Forall_cons_iff in Hsep. destruct Hsep as [_ Hsep].
    apply Forall_cons_iff in Hsep. destruct Hsep as [Huo _]. cbn [fst snd] in Huo. unfold zlen in *. lia.
Qed.

Lemma ni_range : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  s_ain (g_strm g) <> 0 -> 0 < s_ain (g_strm g) -> 0 <= ni < 2 ^ 63.
Proof.
  intros m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha Ha0.
  destruct Hf as (Hfi & _ & _ & _ & _ & _ & Hfni & _). destruct Hmem as (_ & _ & Huser & _ & _).
  specialize (Hfni Ha). specialize (Huser Ha).
  destruct (s_src (g_strm g)) as [off|bs off].
  - destruct Huser as [Ho Hob]. destruct (Hfi Hsz) as (p & Ep & Einp).
    assert (Hin : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
      by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hsz| exact Ep]).
    rewrite Forall_forall in Hrng. specialize (Hrng _ Hin). cbn [fst snd] in Hrng. lia.
  - destruct Huser as (ua & Eni & _ & _ & Hua & Hub & Ho & Hob). lia.
Qed.

(** With nothing pending, next_in is any word; its value mod 2^64 serves as well. *)
Lemma ni_norm : forall m (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  0 <= s_ain (g_strm g) ->
  gz_fields addr g inp outp nxt start skip (ni mod 2 ^ 64) no how eof past rst ao
  /\ gz_mem asegs addr dblocks iblocks m g inp outp (ni mod 2 ^ 64).
Proof.
  intros m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz Ha0.
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - destruct Hf as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). destruct Hmem as (M1 & M2 & M3 & M4 & M5).
    split.
    + split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
      split; [exact H6|]. split; [intros Hne; exfalso; exact (Hne E)|]. split; [exact H8|].
      (* a pinned next_in is in [in] or 0, so mod 2^64 keeps it *)
      intros Hw. destruct (H9 Hw) as [H9a H9b]. split; [| exact H9b].
      intros Hs. specialize (H9a Hs). destruct (H1 Hs) as (p & Ep & Einp).
      assert (Hin : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      rewrite Forall_forall in Hrng. specialize (Hrng _ Hin). cbn [fst snd] in Hrng.
      destruct (s_src (g_strm g)) as [off|bs off]; [| exact I].
      destruct H9a as [[E1 E2] | (E1 & E2 & E3)].
      * left. split; [| exact E2]. rewrite E1. apply Z.mod_small. lia.
      * right. rewrite E1. split; [reflexivity| split; assumption].
    + split; [exact M1|]. split; [exact M2|]. split; [intros Hne; exfalso; exact (Hne E)|]. split; [exact M4| exact M5].
  - pose proof (ni_range m g inp outp nxt start skip ni no how eof past rst ao Hf Hmem Hrng Hsz E ltac:(lia)) as Hr.
    rewrite Z.mod_small by lia. split; assumption.
Qed.

(** What gz_comp keeps of its entry handle [g] in the current one [gh]: the direct flag, the position, the
    pending seek and the skip ([gz_used]), the size once set, and no caller buffer pending with room after the
    pending input, if [g] had them (c2 wrappers: [w_back]). *)
Definition ck (g gh : G) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x gh) = x_pos (g_x g) /\ g_seek gh = g_seek g /\ g_skip gh = g_skip g
  /\ (g_size g <> 0 -> g_size gh = g_size g) /\ (src_ok g -> room_ok g -> src_ok gh /\ room_ok gh)
  (* w_back's two appended clauses *)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh).

Lemma ck_refl : forall g, ck g g.
Proof.
  intros g. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. tauto.
Qed.

(** A step that leaves the fields [ck] reads. *)
Lemma ck_same : forall g gh gh', ck g gh ->
  x_pos (g_x gh') = x_pos (g_x gh) -> g_seek gh' = g_seek gh -> g_skip gh' = g_skip gh -> g_size gh' = g_size gh ->
  s_ain (g_strm gh') = s_ain (g_strm gh) -> s_src (g_strm gh') = s_src (g_strm gh) -> g_direct gh' = g_direct gh ->
  g_want gh' = g_want gh ->
  ck g gh'.
Proof.
  intros g gh gh' (E0 & E1 & E2 & E3 & E4 & H & Hsi & Hsw) F1 F2 F3 F4 F5 F6 F7 F8.
  split; [congruence|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [intros Hs; rewrite F4; exact (E4 Hs)|].
  split.
  { intros Hs Hr. destruct (H Hs Hr) as [Hs' Hr']. unfold src_ok, room_ok, in_off in *.
    rewrite F5, F6, F4. split; [exact Hs'| exact Hr']. }
  split; [intros Hi; destruct (Hsi Hi) as [o Eo]; exists o; rewrite F6; exact Eo|].
  intros Hw. unfold size_want in *. rewrite F4, F8. exact (Hsw Hw).
Qed.

(** Deflate (or a write) taking [k] pending bytes. *)
Lemma ck_adv : forall g gh k, ck g gh -> 0 <= k <= s_ain (g_strm gh) -> ck g (in_advance k gh).
Proof.
  intros g gh k (E0 & E1 & E2 & E3 & E4 & H & Hsi & Hsw) Hk.
  split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split; [| split; [intros Hi; destruct (Hsi Hi) as [o Eo]; exists (o + k); unfold in_advance; cbn; rewrite Eo;
                    reflexivity| exact Hsw]].
  intros Hs Hr. destruct (H Hs Hr) as [Hs' Hr']. unfold src_ok, room_ok, in_off, in_advance in *.
  revert Hs' Hr'. destruct (s_src (g_strm gh)) as [off|bs off]; cbn; intros Hs' Hr'.
  - split; [intros _; exists (off + k); reflexivity|]. intros Hsz Ha. specialize (Hr' Hsz ltac:(lia)). lia.
  - split.
    + intros Ha. destruct (Hs' ltac:(lia)) as [o Eo]. discriminate Eo.
    + intros Hsz Ha. destruct (Hs' ltac:(lia)) as [o Eo]. discriminate Eo.
Qed.

(** A deflate call's handle: [k] bytes taken, output put, the stream state replaced. *)
Lemma ck_defl : forall g gh z k bs, ck g gh -> 0 <= k <= s_ain (g_strm gh) ->
  ck g (out_put bs (in_advance k (set_z z gh))).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCompKitA ()) [] "##1up%1p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g001G!s=-2g002^S11g003<Q11O!s0$\f4f3!sC$5=g005XS12g0064f2O2Q12f!s4$RS13!sr,g007hS14!tI3f4O4O3O2!su$9?S15f6g00:e!sO43g00<@!sf5f5O5S16O5S17g00=V!sI42Q17O5g00>nf6Q16f3Q15f6f5Q16f1g00@SS18Q!u]$@mS19g00BCS1:!sp45O4O1O2Q!sT'CWS1;!sL8!sJ,DnS1<!sJBFES1=!sJ?Q!vj/Q!ve65O4S1>O3!sW$g00G\S1?g00I5S1@!sa/!sJ'!tG%JKS1A!tkBKdS1B!sJ9O<f0O5!tq'9Q!vQ5Q17!vR/Q!vM5!sH%!sF+<!sFB=!sFB!vFA!sS$S1C!u{+?Q!v=1!s@,1Q!v85!t:2B!sF:O<i202HkpB0120i211H!s1$1i222bs!s2$2i231!sH%3i241z!s1$4i252gh!s2$5i261g!s1$6o").
Qed.

(** gz_init's handle (called with the size 0 and nothing pending): nothing pending after either. *)
Lemma ck_ain0 : forall g gh, g_size g = 0 ->
  x_pos (g_x gh) = x_pos (g_x g) -> g_seek gh = g_seek g -> g_skip gh = g_skip g -> g_direct gh = g_direct g ->
  s_src (g_strm gh) = s_src (g_strm g) -> size_want gh ->
  s_ain (g_strm gh) = 0 -> ck g gh.
Proof.
  intros g gh Hs0 E1 E2 E3 E0 Esr Hsw Ea. split; [exact E0|]. split; [exact E1|]. split; [exact E2|].
  split; [exact E3|].
  split; [intros Hs; exfalso; exact (Hs Hs0)|].
  split.
  { intros _ _. unfold src_ok, room_ok. rewrite Ea. split; [intros Hc; exfalso; exact (Hc eq_refl)|].
    intros _ Hc. exfalso. exact (Hc eq_refl). }
  split; [intros [o Eo]; exists o; rewrite Esr; exact Eo| intros _; exact Hsw].
Qed.

(** gz_comp's frame (entry [sp], the eleven saved registers), and the handle [gh] in state [st] and
    memory [mm]: what holds at every point of its body between calls.  [fl]: the stream's flag in the handle
    relation (the identity outside the deflate loop). *)

End CompKit.
