(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzDeflCalls GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require GzStale.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzInit GzHead14 GzErrno14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzComp () := KReplay.lz_vm "##vOI99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C!tCk;GzContracts5gz_ok!t%x:err_result!uO,4Init5Logic2ex!ui/!s@$9Datatypes6option!sH>4prod!sF?li!vs1!tJ-3and!sA:2eq!w2n!xO&7set_msg!s~xerr!s~s8set_have!vA9or!vAu;Z_MEM_ERRORK!{o?1!tHs6x!ua$!s}s3g_x!|gx6in_intC!wa78eq_ind_rC56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3pow!w^@2!sD=8positive!sKI3!sKG!xuwnex!uw>mul!tBtg_siz!wW=3opp!yZx7POS_MAX!uGs5x_pos!vEvmod!}Xt4g_fd!tzvwant!#78sg_direc!t#t5g_how!#:7sg_star!t|weof!wzvpast!u{vleve!#3<s:g_strategy!u%vreset!#5?vkip!s}week!#D2<bool00!#6^<eqb!zaw!#Bpt5s_ain!v^wtrm!s}ts_nou!y[us_aou!#A/83no!}vuGZ_READ!s~s4zle!x9ub_data!tztg_!z5n5GzRel8out_li!#HAt5g_ou!#P|,5Lists7ListDef6Forall00C!#35:3sn!#>Nvpath!#7OuagainK!#R=;1!#5L;>pow_pos_nonneg!#OJ74True!#68=:pow!sf&K!#SM:1!#7>;:comparison!t2>7!sL%eK!#8,;list01I4!sg&9micromega:ZM!s1';!s|%!w:$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#:s<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#Nx-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#><@1!sxA=!sx0C!xo<4fi!t9>!{7/2!yz@2!y\F8!sJF5!w{E!t9G!wx=!#_h&!uEA3!tUE!txF6!sIE7!#V{=N!ts8!z^65!#3QA!sm7!#3Q:!tAE5Psatz!uS8!sO84!u|>3Pol01!#Yw?3!t6K2!u|<3nat!sEC1!vBN!#3=I1!zgF7!#:E75False!#7AG6!#k|u_z00C:!s}g3GzP6GzComp4Comp2ck!t#y7ck_sam!#BZs:in_advanc!#C]tset_z!#Axsout_put!w,y6ck_adv!z2s6gz_src!#kEt5s_src!#Mq77and_i!#G@t9set!#FC$".
Open Scope Z_scope.

Section Comp.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hinit : gz_init_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hwrite : write_ok_spec psegs gops gzio_callee_pc cstack_of addr env frame wr_ok.
Hypothesis Hdefl : deflate_spec psegs gops gzio_callee_pc cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Hdreset : dreset_spec psegs gops gzio_callee_pc cstack_of addr zrd d_tin d_tout dblocks env frame.
Hypothesis Hgzerr : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
(* gz_comp's frame is 80 bytes (s0-s8, ra), was 96 *)
Hypothesis Hstk_init : 80 + stack_of FGz_init <= stack_of FGz_comp.
Hypothesis Hstk_write : 80 + cstack_of CWrite <= stack_of FGz_comp.
Hypothesis Hstk_defl : 80 + cstack_of CDeflate <= stack_of FGz_comp.
Hypothesis Hstk_dreset : 80 + cstack_of CDeflateReset <= stack_of FGz_comp.
Hypothesis Hstk_err : 80 + stack_of FGz_error <= stack_of FGz_comp.
Hypothesis law_errno_cell : errno_cell_law addr env.
Hypothesis law_errno : errno_write_law addr env frame.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.

(** A stream's state depends only on its private part and its allocations. *)
Hypothesis Hzrd_keep : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law psegs addr zri iblocks.
(** Everything the gz layer owns lies below the stack (gz_error's new message, apart from a caller's buffer
    above [sp]). *)
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd_weak : zrd_weak_law zrd.

(** The handle relations below are over a flag function [fl] ([gz_zstate]'s [zrd (fl r)] at the handle's
    [reset] test [r]): gz_comp's deflate loop carries a live flag its handle's [reset] does not show. *)
Section Gen.
Variable fl : bool -> bool.
Local Notation zf := (fun r : bool => zrd (fl r)).

(** The handle's memory survives a stretch that keeps its footprint and the caller's pending input. *)
Lemma gz_rel_keep : forall m m' g,
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  0 <= s_ain (g_strm g) ->
  keeps psegs (gz_fp addr dblocks iblocks g) m m' ->
  (forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells psegs m (addr (g_self g) + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs)) ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g Hrel Hain0 Hk Hu.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Hblk : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gz_fp addr dblocks iblocks g))
    by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { apply (rw_cells_agree psegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| exact Hblk| lia|].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { apply (rw_cells_agree psegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). specialize (Hin Hs).
      apply (u8arr_agree psegs m m' _ _ Hin).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      apply (keeps_agree_iv psegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). specialize (Hout Hol).
      apply (u8arr_agree psegs m m' _ _ Hout).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      apply (keeps_agree_iv psegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact Huser|].
      destruct Huser as (ua & Eni & Hu8 & Hsep & Hua & Hub & Hoff & Hob). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree psegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      change (Z.of_nat (length bs)) with (zlen bs).
      apply (Hu bs off ua eq_refl Ha Hua ltac:(lia)).
      unfold zs_head in Hzs. rewrite <- Eni.
      exact (rw_cells_prefix psegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs).
    - apply (u8arr_agree psegs m m' _ _ Hpath).
      assert (Hi : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      apply (keeps_agree_iv psegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. apply (u8arr_agree psegs m m' _ _ (Hmsg p bs Em)).
      assert (Hi : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
      apply (keeps_agree_iv psegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree psegs m m' _ _ Hj).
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
  user_src psegs m sp file g -> agree_on m m' (file + GZ_OFF_STRM) 8 -> user_src psegs m' sp file g.
Proof.
  intros m m' sp file g H Hag bs off ua E1 E2 E3 E4 Hb. apply (H bs off ua E1 E2 E3 E4).
  eapply bytes_at_agree; [exact Hb|]. intros x Hx. symmetry. apply Hag. rewrite length_le8 in Hx. lia.
Qed.

(** ... and a stretch that changes nothing above [sp] keeps it. *)
Lemma user_keep_premise : forall m m' sp file (g : G),
  user_src psegs m sp file g -> (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x) ->
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells psegs m (file + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs).
Proof.
  intros m m' sp file g H Hab bs off ua E1 E2 E3 E4 Hc.
  pose proof (rw_cells_bytes_at psegs _ _ _ Hc) as Hb. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  pose proof (H bs off ua E1 E2 E3 E4 Hb) as Hsp.
  intros x Hx. apply Hab. lia.
Qed.

(** Eight bytes read one word. *)
Lemma le8_bytes_unique : forall m A v w, bytes_at psegs m A (le8 v) -> bytes_at psegs m A (le8 w) -> v = w.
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
Lemma bytes_at_lsub : forall m A l off n, bytes_at psegs m A (gz_bytes l) -> 0 <= off -> 0 <= n -> off + n <= zlen l ->
  bytes_at psegs m (A + off) (gz_bytes (lsub l off n)).
Proof.
  intros m A l off n Hb Ho Hn Hl. unfold lsub, zlen, gz_bytes in *.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in Hb. rewrite map_app in Hb. apply bytes_at_app in Hb.
  destruct Hb as [_ Hb]. rewrite length_map, length_firstn in Hb.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length l))) with off in Hb by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma bytes_at_firstn : forall m A (l : list Z) k, bytes_at psegs m A (gz_bytes l) -> bytes_at psegs m A (gz_bytes (firstn k l)).
Proof.
  intros m A l k Hb. unfold gz_bytes in *. rewrite <- (firstn_skipn k l) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

(** The [avail_in] bytes at [next_in]. *)
Lemma avail_bytes : forall m g inp outp ni nxt start skip no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni -> g_size g <> 0 -> s_ain (g_strm g) <> 0 ->
  0 <= s_ain (g_strm g) -> bytes_at psegs m ni (gz_bytes (in_avail g)).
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

Lemma swrap32_small' : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 (v + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma land_31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483647 = v.
Proof. intros v Hv. change 2147483647 with (Z.ones 31). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma land_32 : forall v, 0 <= v < 2 ^ 32 -> Z.land v 4294967295 = v.
Proof. intros v Hv. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** The sign bit of a small count as an int. *)
Lemma land_sign31 : forall v, 0 <= v < 2 ^ 31 -> Z.land v 2147483648 = 0.
Proof.
  intros v Hv. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 31) as [->|Hne].
  - rewrite (Z.bits_above_log2 v 31); [reflexivity| lia|].
    destruct (Z.eq_dec v 0) as [E|E]; [rewrite E; cbn; lia|]. assert (Z.log2 v < 31) by (apply Z.log2_lt_pow2; lia). lia.
  - change 2147483648 with (2 ^ 31). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Lemma swrap32_id : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** A 64-bit difference compared signed. *)
Lemma signed64_small : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (Z_to_bv 64 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 64) with (2 ^ 63). change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. lia.
Qed.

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
  user_src psegs m sp file g -> gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  bytes_at psegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bytes_at psegs m' (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 (ni + k))) ->
  0 <= k <= s_ain (g_strm g) ->
  user_src psegs m' sp file (in_advance k g).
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

Lemma in_avail_len : forall m g inp outp ni, gz_mem psegs addr dblocks iblocks m g inp outp ni ->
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
  rw_cells psegs m' A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (* 1.4: the stream is at A + 136, so next_in / avail_in are [A + 136, A + 148) *)
  munch [(A + 136, A + 148)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head (ni + k) (s_ain (g_strm g) - k) ti no ao to p1 p2) ->
  0 <= k <= s_ain (g_strm g) ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (in_advance k g).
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
      destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport psegs _ _ _ _ _ Hi Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
      destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport psegs _ _ _ _ _ Ho Hmu Hwm).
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
    { apply (u8arr_transport psegs _ _ _ _ _ Hpath Hmu Hwm).
      assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
      cbn [length]. lia. }
    intros p bs Em. apply (u8arr_transport psegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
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
      apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps psegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps psegs _ _ m m' Hmu Hwm).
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
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono psegs m m' -> A <= lo -> hi <= A + GZ_STATE_SIZE ->
  gz_mem psegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros lo hi m m' g inp outp nxt start skip ni no how eof past rst ao A Hf Hmem Hdisj Hmu Hwm Hlo Hhi.
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A) -> 0 <= n -> disjoint_from [(lo, hi)] a n).
  { intros a n H Hn. cbn. split; [lia| exact I]. }
  destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
  split.
  { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
    destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport psegs _ _ _ _ _ Hi Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
    destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport psegs _ _ _ _ _ Ho Hmu Hwm).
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
  { apply (u8arr_transport psegs _ _ _ _ _ Hpath Hmu Hwm).
    assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                    (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  intros p bs Em. apply (u8arr_transport psegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
  assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
    by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
  pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
  fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
  cbn [length]. lia.
Qed.

(** The stream's state survives writes inside the state block that miss its private part. *)
Lemma gz_zstate_munch : forall lo hi m m' (g : G) ti to,
  let A := addr (g_self g) in
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono psegs m m' -> A <= lo -> hi <= A + 176 ->
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m' (A + GZ_OFF_STRM) g ti to.
Proof.
  intros lo hi m m' g ti to A Hz Hdisj Hmu Hwm Hlo Hhi.
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps psegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps psegs _ _ m m' Hmu Hwm).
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
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono psegs m m' -> A <= lo -> hi <= A + 176 ->
  rw_cells psegs m' A (head_cells addr g' nxt' inp outp start' skip' how' eof' past' rst' pad0 pad1) ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1' p2') ->
  gz_fields addr g' inp outp nxt' start' skip' ni no' how' eof' past' rst' ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) -> s_z (g_strm g') = s_z (g_strm g) ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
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

(** after [state->again = 0] (gz_comp's store at A + 76 before each write), the
    handle is [set_again 0 g]: the head's again cell holds 0 ([GzHead14.head_again_set], [pad0_ag_14]), and
    nothing else of the handle moved. *)
Lemma rel_again : forall m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  (* the old head's pad0 lengths (GzHead14.head_cells_pad0_len / gz_head_pad0_len), taken before the store *)
  (16 <= length pad0)%nat -> (12 <= length (pad0_14 g pad0))%nat ->
  rw_cells psegs m' A
    [C4 (Z_to_bv 64 (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (Z_to_bv 64 nxt);
     C8 (Z_to_bv 64 (x_pos (g_x g))); C4 (Z_to_bv 64 (g_mode g)); C4 (Z_to_bv 64 (g_fd g));
     C8 (Z_to_bv 64 (addr (fst (g_path g)))); C4 (Z_to_bv 64 (g_size g)); C4 (Z_to_bv 64 (g_want g));
     C8 (Z_to_bv 64 inp); C8 (Z_to_bv 64 outp); C4 (Z_to_bv 64 (g_direct g));
     CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (Z_to_bv 64 how); C4 (Z_to_bv 64 0);
     C8 (Z_to_bv 64 start); C4 (Z_to_bv 64 eof); C4 (Z_to_bv 64 past); C4 (Z_to_bv 64 (g_level g));
     C4 (Z_to_bv 64 (g_strategy g)); C4 (Z_to_bv 64 rst); CB 4 pad1; C8 (Z_to_bv 64 skip); C4 (Z_to_bv 64 (g_err g));
     CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (Z_to_bv 64 (msg_addr addr g))] ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A + 76, A + 80)] m m' -> wmono psegs m m' ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_again 0 g).
Proof.
  intros m m' g nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 A
         L16 L12 Hhead' Hzs' Hf Hmem Hz Hdisj Hrng Hmu Hwm.
  pose proof (head_again_set psegs m' A (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g)
                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g)
                (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1 0 L12 Hhead') as Hh.
  rewrite (pad0_ag_14 g pad0 0 L16) in Hh.
  apply (rel_hz (A + 76) (A + 80) m m' g (set_again 0 g) nxt inp outp start skip ni no ti to how eof past rst ao
           nxt start skip no how eof past rst ao pad0 pad1 p1 p2); try reflexivity.
  - exact Hf.
  - exact Hmem.
  - exact Hz.
  - exact Hdisj.
  - exact Hrng.
  - exact Hmu.
  - exact Hwm.
  - fold A. lia.
  - fold A. lia.
  - exact Hh.
  - exact Hzs'.
  - exact Hf.
Qed.

(** A pure step of the model ([gd_deflate], [gd_reset]) answered by a call whose act returns it. *)
Lemma implM_pure : forall {A B} (e : A) (k : A -> M St B) s Q ms,
  implM psegs (mbind (mret e) k) s Q ms -> implM psegs (k e) s Q ms.
Proof. intros A B e k s Q ms H. exact H. Qed.

Lemma implM_ret_bind : forall {A B} (a : A) (k : A -> M St B) s Q ms,
  implM psegs (k a) s Q ms -> implM psegs (mbind (mret a) k) s Q ms.
Proof. intros A B a k s Q ms H. exact H. Qed.

(** ** The compress path: deflate, deflateReset and gz_error on a live compressing handle *)

Lemma corrupt_bytes : forall m, mem_inv psegs m ->
  bytes_at psegs m 0x10432 (gz_bytes (msg_deflate_corrupt ++ [0])).
Proof.
  intros m Hmi. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Lemma gzbytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma u8arr_app : forall m a l1 l2,
  u8arr psegs m a (l1 ++ l2) <-> u8arr psegs m a l1 /\ u8arr psegs m (a + Z.of_nat (length l1)) l2.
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

Lemma in_avail_len0 : forall m (g : G) inp outp ni, gz_mem psegs addr dblocks iblocks m g inp outp ni ->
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
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) ->
  user_src psegs m sp file g -> bytes_at psegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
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
  gz_mem psegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) <> 0 -> 0 <= put <= s_ain (g_strm g) ->
  user_src psegs m sp file g -> bytes_at psegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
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
  user_src psegs m sp file g -> bytes_at psegs m (file + GZ_OFF_STRM) (le8 v) ->
  bytes_at psegs m' (file + GZ_OFF_STRM) (le8 v) -> user_src psegs m' sp file g.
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
  rw_cells psegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  zlen (b_data (g_out g)) = g_size g ->
  keeps psegs (zkeep g inp outp (s_nout (g_strm g))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) -> dblocks d' = dblocks d ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (d_tin d') (no + zlen outb)
                                         (s_aout (g_strm g) - zlen outb) (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  u8arr psegs m' no (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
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
  { apply (rw_cells_agree psegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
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
    { intros _. apply (u8arr_agree psegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      rewrite (lput_split (b_data (g_out g)) (s_nout (g_strm g)) outb) by lia. rewrite gzbytes_app. apply u8arr_app. split.
      - pose proof (Hou Hol') as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))), gzbytes_app in Ho.
        apply u8arr_app in Ho. destruct Ho as [Ho1 _].
        apply (u8arr_agree psegs m m' _ _ Ho1).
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
        + apply (bytes_at_agree psegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
          exact (Hus bs off eq_refl Ha0 ua Eni Hua).
        + split; [exact Hsep|]. lia. }
    split.
    { apply (u8arr_agree psegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree psegs m m' _ _ (Hmsg p bs Em)).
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
  rw_cells psegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps psegs (zkeep g inp outp (zlen (b_data (g_out g)))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  dblocks d' = dblocks d ->
  rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) (d_tin d') no ao (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_z (ZDef d') g).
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
  { apply (rw_cells_agree psegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree psegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree psegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { rewrite Efp. intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_z (ZDef d') g))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob'). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree psegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      exact (Hus bs off eq_refl Ha ua Eni Hua). }
    split.
    { apply (u8arr_agree psegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree psegs m m' _ _ (Hmsg p bs Em)).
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

Lemma fp_err_rest : forall (g : G) pi po d,
  fp_of addr (err_rest g pi po d)
  = [(addr pi, addr pi + zlen (b_data (g_in g))); (addr po, addr po + zlen (b_data (g_out g)));
     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (dblocks d).
Proof. intros. unfold err_rest, fp_of. rewrite map_app. reflexivity. Qed.

Lemma owned_err_perm : forall (g : G) pi po d, g_size g <> 0 -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  Permutation (owned dblocks iblocks (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ err_rest g pi po d).
Proof.
  intros g pi po d Hs Hpi Hpo Ez. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, err_rest, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. apply perm_skip. cbn [app].
  destruct (g_msg g) as [[q cs]|]; cbn [app]; [| reflexivity].
  eapply perm_trans; [apply perm_skip, perm_skip, perm_swap|].
  eapply perm_trans; [apply perm_skip, perm_swap|].
  apply perm_swap.
Qed.

Lemma gz_ok_err : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#2QWp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000p,3ptrp,2DSp,2ISO3S10Q10g001GS11g001eS12!sN3f2O4S13g003@!sB43f1f2O6g004`S14Q11!s%$!s/,g005:g005\!sb%g006<S15Q11O1O2O1S16Q16g006\S17g0077S18Q10f6g007QS19!tD40g008iS1:!s@41g00:AS1;!u<5f7O5!s$$3Q!t6$;ZS1<Q18Q11f1f!s=$!s2%g00<4S1=O3S1>O2Q!sL+2g00=PS1?O3S1@!s;/nS1Ag00?ES1B!tH47O4O1O3O2O2O2i204msg'pB0120O2i214err!s6%1O2i225have!s7%2g00@YS1Cf3O1Q!wb65O4pB1000f0!w?2Q!vv$Q17!tv$0f8Q!vg7Q!vb7Q!v]89!v]-!v2,1f7O3Q!vF+!v4+Q1AQ!v&69!v&/!uz'!ur'!u5?9!u5a3f:!u5:8!u5/!s:$3Q!xP%D!s6,!uB8:!uB=Q1Cf7!wx99!wx5!u`1;!u`a5f<!u`::!u`45!u`&E!s6,!u`8<!u`7!u16<!u1L2!u176f=!u182f;!}T+2Q1=O3!u;/6!u;&F!s6,!u;8=!u;5Q1Cf;!wm9=!wm/!uY->!uYL4!uY78f?!uY84f=!uY+4!uY48!uY$!s3,!uV8?!uV/!u#,?!u#71!u#75!u#79f@!u#85f>!t`+5!u#49!u#/9!u#:@!u#,Q1Cf?!wO9A!wO/!uH$A!uH73!uH77!uH7;fB!uH'g00B5S1GQ10!sz74!sz78!sz7<fC!sz%!sp$!vE-9fB!u~/!vE$S1H!sG,=!vH/=!vH:D!vH'S1I!vK%CO1Q13!v7%!s+%i232!#9M%!wp18fA!yR/!wp2<!tN/<!tN:C!wp/7Q1HQ1I!tT+!wy4!vi77!vi7;!vi7?fF!we&!xf-!t|';fD!t{+;!uB4@!uB/@!uB:G!uB'Q1CfFO1fF!z47IO4!u`$7g00BSS1JQ1?!sw:JO4S1KO1S1LO2g00BoS1MQ1Lg00CKS1Ng00ChS1Og00DFS1Pg00DkS1QO1O1S1RQ!s@$EPS1SQ!s%,!sD&TO1S1UO1S1VO1S1WO2S1X!wM+7Q!tf$g00F5S1YQ!tT%ZO2!s>$Zg00GLS1[Q1Rg00GiS1\!u39]O2S1^!s}0g00I@S1_g00I]S1`O1g00K:S1a!t4&b!t4&bQ1`!s`+Cg00LPS1c!t69dO1!sM+MgS1e!sM7!sJ&!uR&Q1]O2Q1MQ1]Q!up4OQ1P!s%'!vO&fO1S1gO1S1hg00O<S1i!tZ9j!u6&j!sm1!s%5SQ!wB%kO1!s$5S1l!us0PSS1m!uL>Cg00QlS1n!upEg00SBS1o!u59p!v4&pQ1NQ!y[$Q1kO1S1qO2S1r!tc0TZS1s!tcBV0S1t!sJBWGS1u!sJBX_S1v!sJBZ:S1w!uwH[RS1x!uw9y!uw&yQ!ud-8Q11g00\iS1z!s]7g00^@S1{!sM%^`S1|!sh$?O2!z&$O!y^$n010!s#$20000!#;>%Cg00_=S1}!u/H`SS1~!sJ,g00aiS20!uA821O3S2!u9$MQ22!x?-!z?%g!z#$23O1S24O2S25!~_6c@S26!t#,Q!s{%7!{K%27Q!~=1!s^,dWS28!s^49!t[&9Q!t;%g00enS2:!w$%Q1dg00fGS2;O3O1!t0$!sj0!u^5KO4O3Q1[!uP$\!sE7S2<!#Bv$1000!tx%!t>,]Q1?!t9%!xP&g_S2=!s1%i4S2>!sx%g00jKS2?!tM8!uu$[Q!xk$Q1|Q!#4S5KO4Q2;O2S2@!xz'Q1R!x}1Q!tv$!#<h%!#8n$k`S2A!xI7!u5&!tx$Q!ts-m8S2B!tsE2@!xw'!zS4!tT6nNS2C!#MU&7!|&$?f!vh$Mf0!#5;/23!#4o'2O2i241cpB0124S2Dg00noS2E!tl%Q!#TV%g00oLS2F!{b83S2G!|3&M!ub'GO2Q24O2!|F$10cS2H!|F9O2!s$Q!#?UI<!#?U6@!#?U6DfK!#?U&f0!|$+!#>%9LO4O1S2I!|,&I!#:14?Q1Y!s`7MO4S2JO1S2K!}J&K!{u=!sS$LO2S2M!t,2_Q1`O1Q1aQ!ss%N!ss&N!#<t/!{B7!sz$O!#7+&Q!#<j5M!#<j32L!u_&L!u_5hQ!#<H5!t3$P!tb&PQ!#;c-Q!#;^5!t@,CQ!#;Y5!t_5!#;T5!tA$Q!tv&Q!#8[-CQ!#;<5!tA0t!sEAu!sEAv!sEAw!uFGx!uF9R!uF&R!#:{2Q!#:v5MO4!#5++2R!#:lHQ!#:g5!tn6!#:b,!#7}6!t{$SO3S2T!u$&TQ!#:=4Q!#:80!sV$U!y;&UQ!{J1!sY+8!sY4V!t1&V!t1'!#8n'2OQ!#:%LNO4S2WO3S2X!}8=!sK$YO2S2Z!#:292L!#:2/!#831Q!#9{5N!#9{H!tI$[!#9~%\!#9~=Y!#8P/Q!#9y5M!#9y9Q!#9t5!tl42\!#9t=!tJ3C!sX$DQ!#9/2Q!#9&5M!#9&$]!#9&2]!#9&+Q!#8}5M!#8}X!#7@C!w6$^O1S2_!zR&_Q2ZO!#6v;!sQ$`!sQ&`!#6v02[!#6_>N!#6_4Y!{:&Y!#6_I!t{$a!tK&a!#6_CN!#6_@N!#6_F!tA$b!tv&b!#6_CN!#6_@N!#6_@N!#6_@N!#6_@N!#6_F!uF$c!uF&c!#6_FN!#6_/c!#6_\N!#6_AWO3S2d!ti&d!#6HD!sV$e!x|&e!zt2!sY+X!sw&X!#664[!#66MO!#I9@OO4S2fO!#I9:2Y!#6,RO!#6,HO!#I&'g!#6&=f!#6&CN!#6&M!ti42g!#6&=f!#6&]N!#6&$h!#6&2h!#6&@N!#6&T!#H#I@!#H#6D!#H#6HfO!#H#7!#7'7PO4O1S2i!{2&i!y~=P!wB%O!#7D8!t%6Q!t%%!#[6%2j!#GPCQO4S2k!#7o>Q!}~5\!sm9l!}2&l!#8-I!s[$m!ty&m!#8-CQ!#8-@Q!#8-F!tA$n!tv&n!#8-CQ!#8-@Q!#8-@Q!#8-@Q!#8-@Q!#8-F!uF$o!uF&o!#8-FQ!#8-/o!#8-\Q!#8-A0!t{9pO3S2q!u$&q!#8ED!sV$r!y;&r!|9&2l!{}1!sa+8!sa4s!t9&s!#8_4k!#8_MRO4S2tO3S2u!}e=!sK$vO2S2w!#8h:l!#8hRR!#8hH!tI$x!#8k%y!#8k=v!#8kCQ!#8kM!tl42y!#8k=v!#8k]Q!#8k$z!#8k2z!#8k@Q!#8kV!#6jHR!#6j${!zZ&{!#GD1x!#6S>R!|K42v!zg&v!#6<I!x`$|!tK&|!#6<CR!#6<@R!#6<F!tA$}!tv&}!#6<CR!#6<@R!#6<@R!#6<@R!#6<@R!#6<F!uF$~!uF&~!#6<FR!#6</~!#6<\R!#6<AtO3S3!#cW$Q30!#5}D!sV$1!x|%31Q2wO!#5u6u!ub&u!#5c4x!#5cMS!#GD@SO4S3!|Y$!#5Z8v!#5ZRS!#5ZHS!#GD&33!#5W<!tg$!#5W@R!#5WM!ti433!#5W<!tJ4!#5WNRO4O3S34!#5W134!#5W@R!#5WR!#GBID!#GB6H!#GB6LfS!#GB4!#6X?TO4O1S35!{5&5!#FDCUO4S36!#6o>U!|~5\!sm97!}'&7!#7-I!s[$8!ty&8!#7-CU!#7-@U!#7-F!tA$!#te%39!#7-CU!#7-@U!#7-@U!#7-@U!#7-@U!#7-F!uF$:!uF&:!#7-FU!#7--3:!#7-\U!#7-A0!t{9;O3S3<!u$&<!#7EC!sV%=!y;&=!#69%37!}$'!#7M18!sa4>!t9&>!#7_336!#7_MVO4S3?O3S3@!#7e<!sK$AO2S3B!#7h937!#7hRV!#7hH!tI$C!#7k%D!#7k=A!#7kCU!#7kM!tl43D!#7k=A!#7k]U!#7k$E!#7k2E!#7k@U!#7kT!{W$3C!#5j>V!{b43A!y~&A!#5SI!ww$F!{>&F!#5SCV!#5S@V!#5SF!tA$G!tv&G!#5SCV!#5S@V!#5S@V!#5S@V!#5S@V!#5SF!uF$H!uF&H!#5SFV!#5S/H!#5S\V!#5S@!#30$!#~>%3I!#5<D!sV$J!x|&JQ3BO!#5453@!sw&@!#4z4C!#4zMW!#E[@WO4S3KO!#E[:3A!#4qRW!#4qHW!#E['L!#4n=K!#4nCV!#4nM!ti43L!#4n=K!#4n]V!#4n$M!#4n2M!#4n@V!#4nP!#EYIH!#EY6L!#EY6PfW!#EY-!#Dr7X!~&/!#6'4Y!|:5\!sK7S3N!{F&N!#6BI!s[$O!|D&O!#6BCY!#6B@Y!#6BF!tA$P!tv&P!#6BCY!#6B@Y!#6B@Y!#6B@Y!#6B@Y!#6BF!uF$!$/>%3Q!#6BFY!#6B/Q!#6B\Y!#6B@!#4g5!t{$RO3S3S!u$&S!#6YD!sV$T!y;&T!#Do&N!|>'!#Do>!sa$U!t9&U!#6s3!{q6Y!#4r$!#7/IZO4S3VO3S3W!#75<!sK$XO2S3Y!#78:N!#78RZ!#78H!tI$Z!#7;%[!#7;=X!#7;CY!#7;M!tl43[!#7;=X!#7;]Y!#7;$\!#7;2\!#7;@Y!#7;R!#5q:Z!{i43!#|u%3X!#5ZI!wj$]!{E&]!#5ZCZ!#5Z@Z!#5ZF!tA$^!tv&^!#5ZCZ!#5Z@Z!#5Z@Z!#5Z@Z!#5Z@Z!#5ZF!uF$_!uF&_!#5ZFZ!#5Z/_!#5Z\Z!#5Z@!~{%`!ti&`!#5CD!sV$!$1o%3aQ3YO!#5;53W!sw&W!#Dv4Z!#4mM[!#Dv@[O4S3bO!#Dv;X!#4dR[!#4dH[!#Dv'c!#4a=b!#4aCZ!#4aM!ti43c!#4a=b!#4a]Z!#4a$d!#4a2d!#4a@Z!#4aN!#DtIL!#Dt6P!#Dt6Tf[!#Dt1!#5b4\!{q5!yj5]O4S3e!z}&e!#5yI!s[$f!{{&f!#5yC]!#5y@]!#5yF!tA$g!tv&g!#5yC]!#5y@]!#5y@]!#5y@]!#5y@]!#5yF!uF$h!uF&h!#5yF]!#5y/h!#5y\]!#5y@!#4F5!t{$iO3S3j!u$&j!#68D!sV$k!y;&k!#DU&e!{w'!#DU>!sa$!$19%3l!#DUF]!#DUO^O4S3mO3S3n!#6l<!sK$oO2S3p!#6o:e!#6oR^!#6oH!tI$q!#6r%r!#6r=o!#6rC]!#6rM!tl43r!#6r=o!#6r]]!#6r$s!#6r2s!#6r@]!#6rP!#=8-!$3_%3o!#59I!wI$t!z|&t!#59C^!#59@^!#59F!tA$!#{]%3u!#59C^!#59@^!#59@^!#59@^!#59@^!#59F!uF$!$+y%3v!#59F^!#59/v!#59\^!#59@!~Z%w!ti&w!#4zD!sV$x!x|&xQ3pO!#4r53!$<{%3n!#D44q!#4LM_!#D4@_O4S3yO!#D4;o!#4CR_!#4CH_!#D4'z!#4@=y!#4@C^!#4@M!ti43z!#4@=y!#4@]^!#4@${!#4@2{!#4@@^!#4@L!#D2IP!#D26T!#D26Xf_!$Hw7!yI5`O4S3|!z\&|!#5XIaO4S3}!{Z&}!#5XCa!#5X@a!#5XF!tA$!$4s%3~!#5XCa!#5X@a!#5X@a!#5X@a!#5X@a!#5XFaO4S4!$5P%40!#5XFa!#5X-40!#5X\aO!#CkR!t{$1O3S42!u$&2!#5oC!sV%3!y;%4!#4c=!t'$4!{o'!#D&=!sx%5!tP&5!#D&Fa!#D&ObO4S46O3S47!t}=!sK$8O2S49!#6e944!#6eRb!#6eH!tI$:!#6h$4;!#6h<48!#6hCa!#6hM!tl44;!#6h<!tJ4!#6hNaO4O3S4<!#6h14<!#6h@a!#6hN!#50@!w%$!$/$%4=!#50Cb!#50@b!#50F!tA$!$/`%4>!#50Cb!#50@b!#50@b!#50@b!#50@b!#50F!uF$?!uF&?!#50Fb!#50/?!#50\b!#50@!~:%!#}o%4@!#4qD!sV$A!x|&AQ49O!#4R54!$<9%47!#4@3!}c%!#4+Ic!#Cb@cO4S4BO!#Cb:48!#3{Rc!#3{Hc!#Cb&4C!#3x=B!#3xCb!#3xM!ti44C!#3x=B!#3x]b!#3x$D!#3x2D!#3x@b!#3xJ!#C`IT!#C`6X!#C`6\fc!#C`4!#4y7dO4S4E!z{&E!#4yCe!#4y@e!#4yFeO4S4F!{u&F!#4yCe!#4y@e!#4y@e!#4y@e!#4y@e!#4yF!uF$!$7'%4G!#4yFe!#4y/G!#4y\eO!#C'R!t{$HO3S4!$4z%4!$4zD!sV%!$4z%4J!#4+<!t'$K!{:'!#C'>!sx$!%3'%4L!#C'Fe!#C'OfO4S4MO3S4N!t}=!sK$OO2S4P!#6-:K!#6-Rf!#6-H!tI$Q!#61%R!#61=O!#61Ce!#61M!tl44R!#61=O!#61]e!#61$S!#612S!#61@e!#61L!#4Q:f!#4Q@f!#4QF!we$!%4H%4T!#4QCf!#4Q@f!#4Q@f!#4Q@f!#4Q@f!#4QF!uF$!$/]%4U!#4QFf!#4Q/U!#4Q\f!#4Q@!}[%!%7H%4V!#4:D!sV$W!#4:%WQ4PO!#3s54!$9n%4N!#BL4Q!#3MMg!#BL@gO4S4XO!#BL;O!#3DRg!#3DHg!#BL'Y!#3A=!$1yDf!#3AM!ti44Y!#3A=!$1y^f!#3A$Z!#3A2Z!#3A@f!#3AH!#BJIX!#BJ6\!#BJ6`fg!#|81!#4B4h!#4B@i!#4BFiO4S4[!{>&[!#4BCi!#4B@i!#4B@i!#4B@i!#4B@i!#4BF!uF$\!uF&\!#4BFi!#4B/\!#4B\iO!#AmR!t{$]O3S4!$5|%4^!#4YD!sV$!%>Z%4_!#3M<!t'$`O2O!#AmC!sx$a!tP&a!#AmFi!#AmOjO4S4bO3S4c!t}=!sK$dO2S4e!#5O:`!#5ORj!#5OH!tI$f!#5R%!%7]=4d!#5RCi!#5RM!tl44!%7]=!tJ4!#5RNi!#5R$!%7]24!%7]Ai!#5RJ!#40:j!#40F!wD$i!z<&i!#40Cj!#40@j!#40@j!#40@j!#40@j!#40F!uF$!$,g%4j!#40Fj!#40/j!#40\j!#40@!}:%k!ti&k!#3qD!sV$l!#3q%lQ4eO!#AL6!%F;%4c!#AL4f!#3+Mk!#AL@kO4S4mO!#AL;d!~{Sk!~{Ik!#AL'n!~x>m!~xDj!~xN!ti44n!~x>m!~x^j!~x%o!~x3o!~xAj!~xG!#AJI\!#AJ6`!#AJ6dfk!#AJ1!#3y4l!#3yFmO4S4!%ta%4p!#3yCm!#3y@m!#3y@m!#3y@m!#3y@m!#3yF!uF$!%=H%4q!#3yFm!#3y/q!#3y\m!#A'S!t{$rO3S4!%>7%4s!#48D!sV$!$4f%4t!#3+<!t'$uO2O!#A'C!sx$!$1}%4v!#A'Fm!#A'OnO4S4wO3S4x!t}=!sK$yO2S4z!#5-:u!#5-Rn!#5-H!tI${!#51%|!#51=!$/aDm!#51M!tl44|!#51=!$/a^m!#51$}!#512}!#51@m!#51H!#3g@!v{$!$+`%4!$+`Dn!#3g@n!#3g@n!#3g@n!#3g@n!#3gFnO4S5!$+`%5!$+`Gn!#3g-5!$+`]n!#@bAwO3S51!ti&1!#3PD!sV$!sI$JQ52Q4zO!#3154x!x&&x!#@b4{!~cNo!#@b@oO4S53O!#@b;y!~ZSo!~ZIo!#@b&54!~W=!tg$!~WAn!~WN!ti454!~W=!tJ4!~WOn!~W$55!~W255!~WAn!~WE!#@`I`!#@`6d!#@`6hfo!$;27!#3X4pO4S56!{M&6!#3XCq!#3X@q!#3X@q!#3X@q!#3X@q!#3XFqO4S5!$$L%57!#3XFq!#3X/7!#3X\q!#@AS!t{$8O3S5!%=i%59!#3oC!sV%:!#3o%:!~c=!t'$;O!#9N/!#@A7!sx%!%:q%5<!#@AFq!#@AOrO4S5=O3S5>!t}=!sK$?O2S5@!#4e95;!#4eRr!#4eH!tI$A!#4h%B!#4h=?!#4hCq!#4hM!tl45B!#4h=?!#4h]q!#4h$C!#4h2C!#4h@q!#4hF!#30:r!#30@r!#30@r!#30@r!#30@r!#30F!xd$D!{\&D!#30Fr!#30/D!#30\r!#30@!|:%E!ti&E!~qE!sV$!%<z%5FQ5@O!~R65!$<>%5!%Dx4!{c%!~+Js!#?b@sO4S5GO!#?b:5?!}{Ss!}{Is!#?b'H!}x>G!}xDr!}xN!ti45H!}x>G!}x^r!}x%I!}x3I!}xAr!}xC!#?`Id!#?`6h!#?`6lfs!#YB1!~y5t!~yAu!~yAu!~yAu!~yAu!~yGuO4S5J!|=&J!~yGu!~y0J!~y]u!#?'S!t{$KO3S5!$3h%5L!#38D!sV$M!#38%M!~+=!t'$!%3rF!sx%O!tP&O!#?'Fu!#?'OvO4S5PO3S5Q!t}=!sK$RO2S5S!#4-:!%3rSv!#4-H!tI$T!#41%U!#41=R!#41Cu!#41M!tl45U!#41=R!#41]u!#41$V!#412V!#41@u!#41D!~g;v!~gAv!~gAv!~gAv!~gG!xC$!%-+%5W!~gGv!~g0W!~g]v!#>bA!{q$!%6k%5X!~PE!sV$Y!~P&YQ5SO!#>b6!%B$%5Q!#>b4T!}cNw!#>b@wO4S5ZO!#>b;R!}ZSw!}ZIw!#>b'!%>K=!tg$!}WAv!}WN!ti45[!}W>Z!}W^v!}W%!%>K25!%>KAv!}WA!#>`Ih!#>`6l!#>`6pfw!#>`1!~X5x!~XAy!~XAy!~XAy!~XGyO4S5!&jr%5]!~XGy!~X0]!~X]y!#>AS!t{$^O3S5!%>D%5_!~oE!sV$!&Ho%5`!}c=!t'$aO2O!#>AC!sx$!&G%%5b!#>AFy!#>AOzO4S5cO3S5d!t}=!sK$eO2S5f!#3e:a!#3eRz!#3eH!tI$g!#3h%h!#3h=e!#3hCy!#3hM!tl45h!#3h=e!#3h]y!#3h$i!#3h2i!#3h@y!#3hB!~F;z!~FAz!~FAz!~FG!wz$!$/|%5!$/|Gz!~F0!$/|]z!#=xA!{P$!$/|%5!$/|D!sV%!$/|%5lQ5fO!#=x6!&MN%5d!#=x4g!}BN{!#=x@{O4S5!$/|<5!%7qS{!}9I{!#=x'!$/|=5!$/|Dz!}6N!ti45!$/|=5!$/|^z!}6%!$/|25!$/|Az!}6?!#=vIl!#=v6p!#=v6tf{!#=v1!~75|!~7A}!~7A}!~7G}O4S5!$0Z%5p!~7G}!~70p!~7]}!#=WS!t{$qO3S5r!u$&r!~NE!sV$s!~N&s!}B=!t'$tO2O!#=WC!sx$!%;Y%5u!#=WF}!#=WO~O4S5vO3S5w!t}=!sK$xO2S5y!#3D:t!#3DR~!#3DH!tI$z!#3G%{!#3G=x!#3GC}!#3GM!tl45{!#3G=x!#3G]}!#3G$|!#3G2|!#3G@}!#3G@!}};~!}}A~!}}G!wY$!&Dg%5}!}}G~!}}0}!}}]~!#=6A!{/$!$0[%5~!}fEvO3S6!{2$JQ60Q5yO!#=66!%A]%5w!#=64z!|yMp+01@!#=9?!sH&S6!xG$!|v9x!|vR!tD'!|yE!sP&!|y%62!|y=!tm$!|yA~!|yM!to862!||=!tM4!||O~!||$63!||263!||A~!||=!#=CIp!#=C6t!#=C6x!v0%!#=F0v!vU7A!~'@p+01B!~-F!sN&S6!uu$MQ64!~1F!s[&!yf,64!~4\!tw:!#=6@!u++5O3S6!$/T%66!~QD!sV%!'8l%67!}B@!t-$8O2O!#=<B!s{%!$+_%69!#=<E!v^'!#3DOCO4S6:O3S6;!u-@!sN$<O2S6=!#3M968!#3MUC!#3MK!tO$>!#3P%?!#3P=<!#3PB!y~+!#3SL!tu46?!#3S=<!#3S\!zv'3S6@!#3V2@!#3V?!{X+O!#3Y9!~1>C!~1J!wJ$!&>@%6A!~1JC!~10A!~1`C!~1A!{/%B!to&B!}oE!sV$C!}o&CQ6=!}M76;!sw&;!};4!zO%!||MD!#=BCDO4S6DO!#=B:6<!|sVD!|sLD!#=B'E!|p>D!|pGC!|pQ!tr46E!|p>D!|paC!|p%F!|p3F!|pDC!|p;!#=IIt!#=I6x!#=I6|!v4%!#=I0!}t8E!}tJFO4S6!%79%6G!}tJF!}t0G!}t`F!#=#V!u+$HO3S6!%7B%6!%7BD!sV%!%7B%6J!}#@!t-$!%7EF!s{%!$&[%6L!#=#IF!#=#RGO4S6MO3S6N!u-@!sN$OO2S6!%7N:6K!#32UG!#32K!tO$!%7T%6R!#35=O!#35FF!#35P!tu46!%7Z=6O!#35`F!#35$!%7]26S!#35CF!#35<!}eD!v~$!%6m%6T!}eJG!}e0T!}e`G!#<[A!zc$!%6>%6U!}KE!sV$V!}K&VQ6!%4S76!%4S%6!%4S46Q!|XQH!#<[CHO4S6WO!#<[;O!|OVH!|OLH!#<['X!|L>W!|LGG!|LQ!tr46X!|L>W!|LaG!|L%Y!|L3Y!|LDG!|L9!#<YIx!#<Y6|!#<Y5p+01A!v5%!$X[6!}S8IO4S6Z!zi&Z!}SJJ!}S/!s~9!sI$!}j^J!#<QVJO4S6[O3S6!%4$%6\!~+E!sV$!&Bo%6]!|u@!t-$^O!#<QE!s{$!$$k%6_!#<QIJ!#<QRKO4S6`O3S6a!u-@!sN$bO2S6c!#3$:^!#3$UK!#3$K!tO$d!#3'%e!#3'=b!#3'FJ!#3'P!tu46e!#3'=b!#3'`!'d$$6f!#3'2f!#3'C!'c~9!}BCK!}BEK!}BbK!#<-A!z@$!&<'%6g!}$E!sV$h!}$&hQ6c!|^76!%;O%6!%;O4!y`%!|5ML!#<-CLO4S6iO!#<-;b!|+VL!|+LL!#<-'j!|%>i!|%GK!|%Q!tr46j!|%>i!|%aK!|%%k!|%3k!|%DK!|%7!#<+I|!#<+5p+01A!#</9E!v6%!#</,!}3>M!}3EM!}3bN!#;OVNO4S6lO3S6m!|T&m!}ME!sV$n!}M&n!|>@!t-$oO!#;OE!s{$!$$e%6p!#;OIN!#;OROO4S6qO3S6r!u-@!sN$sO2S6t!~I;o!~IVO!~IL!tO$u!~L&v!~L>s!~LGN!~LQ!tu46v!~L>s!~La!'WI$6w!~L3w!~LD!'WL7!|2@O!#:?A!y0$!%#q%6x!{pE!sV$y!{p&yQ6t!{N76!$-y%6r!#:?4u!z}QP!#:?CPO4S6zO!#:?;s!ztVP!ztLP!#:?'!$,;=!tm$!zqDO!zqQ!tr46!$,A=!tP4!zqRO!zq%!$,D26|!zqDO!zq5!#:=Hp!#:$$!#:@7E!#:@9I!v7%!#e#0!{~8Q!#92VRO4S6}O3S6!$+Z%6!$+ZD!sV$7!$+Z%70!{1@RO4S71O!#92E!s{$!sL$MQ72!#92IR!#92RSO4S73O3S74!u-@!sN$5O2S76!}<:71!}<VS!}<L!tO$7!}?%78!}?=75!}?GR!}?Q!tu478!}?=!tP4!}?R!'I7$79!}?279!}?D!'I:5!{f=!xd%!'B+%7:!{LD!sV%;!{L&;Q76!{&77!$+Y%74!zp4!x+%!zYMT!#8fCTO4S7!+;$<75!zPVT!zPLT!#8f&7=!zM>!$$VGS!zMQ!tr47=!zM>!$$VaS!zM%>!zM3>!zMDS!zM3!#8dLE!#8d9I!#8d9M!v5%!#a/6!#8BD!'BK$7?!zx&?!{qD!sm9VO4S7@O3S7!&;7%7A!z|@!sV$BO!#8YD!s{%C!tm&C!#8YIV!#8YRWO4S7DO3S7E!u-@!sN$FO2S7G!}/;B!}/VW!}/L!tO$H!}2&I!}2>F!}2GV!}2Q!tu47I!}2>F!}2a!'<5$7J!}23J!}2D!'<83!{4=!xb%!+Ax%7KQ7G!zP77!%3h%7E!#8#4H!z#QX!#8#CXO4S7LO!#8#;F!yvVX!yvLX!#8#'M!ys>L!ysGW!ysQ!tr47M!ys>L!ysaW!ys%N!ys3N!ysDW!ys1!#7}LI!#7}9M!#7}9Q!v3%!#7}5!#76E!'5E$7!'Ah%7O!z0@Y!w@%!#70A!t79!'$s$7!'A^%7P!#7GIZ!#7GR[!t6%Q!u?@[O4S7R!|I<!s[9ZO4!|`V[!|`L!tc$S!|c&T!|c>R!|cGZ!|cQ!tu47T!|c>R!|ca!xz&U!|c3U!|cD!'-r1!#6~3!%'3%7!%'34!vx%!y^M\!#6~C\O4S7V!y[<7R!yDV\!yDL\!#6~'W!yA>V!yAG[!yAQ!tr47W!yA>V!yAa!~,&X!yA3X!yAD[!yA/!#6|LM!#6|9Q!#6|9U!v1%!#6|0!#5nM!'#o$7!+H]%7Y!#5nI]!#5nR^!{6D^O4S7!%3I<7Z!{6V_!{6L!&x''7!%3O=!u/9_O4S7\!{PG^!{PQ!u447[!{P>\!{Pa!&xN$7!+QS27]!{PD!&xQ/!wz1\!wzV`!wzL`!wz+^!wzS`O4S7_!wzG_!wzQ!u447^!wz>_!wza_!wz%`!wz3`!wzD_!wz,!#4JLQ!#4J9U!#4J9Y!v/%!#4J+!#@pAa!#@pWb!yFLb!yF&!yCS!t0%!y@Db!y@Qc!u-L!&hk&!y_=!u-9c!u-4!yvR!&g^$7a!yv3a!yvD!&ga,!vO=c!vOQd!vOLd!vOZd!vOcc!vO%b!vO3b!vODc!vO'!}EMU!}E:Y!}E:]!uY%!}E-!w\8e!w\Qf!w\Lf!w\Zf!w\c!&T?$7c!w\3c!w\D!&TB'!tEWg!tE%!'Rv27d!tEDg!tE%!xyMY!xy:]!xy:ap+01h!xy/!uRRiO4O!$vD2!saJj!sa$!uyC!&>6%!t/Wk!t/Hk!#yp$!w$K]!w$:a!w$:ep+01l!#Hf-!u<Rm!u<H!&-r%!,=^%p+01d!sc%3!s8-Q1=!wq&!#J7%!x0%2Q!#kY$i!+}cKp+020O4S7eO1S7!'Wf%7f!#IM>!sV%gO2S7h!t32!+>5+!sv%!+^B%7i!+=y-!sQ+XO1S7j!#3a8!t3%!%B7%7k!uF47j!'Z}5!s^+!'S-%7!+]A5?Q7!$C|%7g!'>4H!s|+!+]b%7!+]b/!t\+m!s^<!'G&%7n!u<8n!s^<!'N^%7o!x<8o!s^<!$:X%7!%<?/!t>+s!s^<!&D3%7q!tv8t!s^<!$3Z%7r!s^8u!s^<!&CI%7s!s^8v!s^<t!s^&t!s^8w!s^<!%;{%7u!vn8x!s^<!&Co%7v!$VhH20O!$B?,7!'NqH!u5&p+01!'bX$!s0$!tw8!#vXC!u+%wO3S7!$96%7!$96D!sV%!$96%7yQ!~:1!sY+8!sY4z!t1&z!#^_4!+_h$S7{!#VRJ21!#VRB21O4S7|O!#VR;g!#K6%S7}!#K9M!tG$!uf$!#A&B21!#QY'~!#^e=|!#@n017Q7}Q1<Q7{!tw'n!tw%!tC$!#BzK!tv57~!#QC=|!#BD_20O4O3S80!#>T180!#:c'!}+'!#:i7!zF$8!&B=%81!{3&!s$Up+01X!#;C+e!#;l$3!#;j/j!vl$S82!s90A!#;891O4O1O3S8!#<23k!}3+k!#<2O2O4S84O1S8!+R5%85!{,@!sV$6O2S87!t32!#<2+!sv%!+Q2%88!#<23!#<&;!t'$!%4'%89!#<&L!s^$!$3a%8:!uv78!%6V%86!#<&L!s|$!$4/%8;!#<&L!s^$!&:P%8<!#<&L!s^$=!s^&=!#<&L!s^$!&0N%8>!#<&L!s^$!$-D%8?!#<&L!s^$!'Bs%8@!#<&L!s^$!%1~%8A!#<&L!s^$!%0m%8B!#<&L!s^$!$/,%8C!#<&L!s^$!&6z%8D!#<&I2!#<&-8D!#<&R!#Ca$!s0$!#<&Y!u+$EO3S8!'=f%8F!#<&C!sV%GO!{I%GQ!~21!sY+8!sY4!+J6%8H!#<&389!#<&$8I!#<&K3O4S8JO3S8K!#4%?!sN$LO2S8M!#<3986!#<3&8N!#<3N3!#<3K!tR$O!#<6$8P!#<6<8L!#<638NQ1<Q8I!tz'<!#<6W!ty48P!#<6<8!$'y`22!#<6$Q!#<62Q!#<6I!zR$!,G-%8R!#<6[S8Sp!#VX$!#;i&k!#;|%TQ1G!s9%2!,S:'!zu&p+01m!|d+m!#;[O4O4S8UO1S8!%#_%8V!zX@!sV$WO2S8!t3$S8Y!t6-!#;^,!sy$!,fY%8Z!#;^%S8[!sT,!#;a;!t1$!$vg%8\!uD&S8]!sa1e!sa<!'&J%8^!sa+_!v&08!&,_%8W!sG+`!sG-!#;j:!t&$!+5i%8!,@Z&S8b!te1m!sa<!&vE%8c!tD+d!sa1n!sa<!+-g%8!#K3&S8f!xL1o!sa<!#SO%8!+,R&S8h!tD1s!sa<!&}J%8!#WP&S8j!sa1t!sa<!#Uk%8!#C#&S8l!sa1u!sa<!$h#%8!{,'S8n!sa1v!sa<!#T;%8!#T;&S8p!sa1w!sa<!#S^%8!#S^&S8r!w$1x!sa<!#S%%8s!w$+t!s^$!#<0=4!#<0/s!#<0BS8u!u>/f0O2S8v!,^g%XO2S8wO!#<3S!u2$xO3S8!,hi%8y!#<3D!sV$z!{j&zQ8!#3o/!sY+8!sY4{!t1&{!#<34\!#<3%|!#<3K5!#Q7C5O4S8}O!#Q7:8W!#<&'~!#<&N5!#<&K5!#Q7&90!#<#=}!#<#4~Q1<Q8|!tw'c!#<#W!tv490!#<#=}!#<#`4O4O3S91!#<#191!#<#I4O4S9!t|$MQ92!#<#7S93O2!s$Ei252!-9>%5S94!#;v$!{t$!#;t/!|M$95Q8wO2S96!w=$Y!s+$[!s+$]!s+$_!s+$`!s+$b!s+$d!s+$f!s+$h!s+$j!s+$l!s+$n!s+$p!s+$r!s+$!~d$!}p1p+0!,pG%!s0$!#=?&!uUK62h!uU%6S97g012;S98Q!~S,?O2S99Q1M!s4$XO2S9:O2S9;Q!~z0!#>I:3O4S9<O1S9=O2S9>Q1JQ9=Q8MO2S9!t&$@!so-!#>&+!sZ%AO2S9B!sZ$AQ1`O2S9CO2S9D!uw/Q8OO2S9E!~k$O!tr&FO2S9G!sM0!#=t8!to$HO2S9I!yD$H!sg&JO2S9K!u[08LO2S9L!t6$!,g4$S9!u>$N!sM-!#>$:!t6$!tw$P!uF$!+aH$S9QO2S9R!tw1m!sg<SO2S9T!tw$S!tP&UO2S9V!sg1n!sg<WO2S9X!sg$!#@8$S9YO2S9Z!x=1o!sg<[O2S9\!sg$!'I0$S9]O2S9^!tP1s!sg<_O2S9`!sg$_!tP&aO2S9!#A&1t!sg<cO2S9d!sg$!#A,$S9eO2S9f!sg1u!sg<gO2S9h!sg$!#P<$S9iO2S9!#?p1v!sg<kO2S9l!sg$!#?s$S9mO2S9!#?;1w!sg<oO2S9p!sg$!#?>$S9qO2S9!#>^F!sg$sO2S9t!sg$!#>a$S9uO2S9v!sd$!#>d=3!#>d-9!#>dD9w!uJ/p+021O2S9x!#3u%!#`k$S9yO2S9z!u41!#>m-8JO3S9{O2S9|!u+$!#=K$S9}O2S9~!s_0!#>\0JO3S:0O2S:1Q1JQ:0!#3B$:2O2S:!#U^'!}Y+KO2S:4!}Y$K!t1%:!s'$6!#=@,!,jH$S:7O1S:8Q1JQ8{Q8X!#=o&S:9O2S::Q!#=u/!,ia&S:;!#=uN4!#=u5!#@,$2S:<!#=^=!%I6,S:=!u[&:;Q1<Q:!xQ'9S!#=a'S:>!#=dN!te4:<!#=d=!tZ0?Q!#=gU3O4O3S:@O3S:A!uC$!#=j&:!%j?&S:B!y~+!#=m93O4S:CO2S:DQ1MQ:!#]'$S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:!y%$LO2S:!yO$NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2S:!t2$YO2S:ZO2S:[O2S:\O2S:]O2S:^Q98Q99Q9:g012VS:_!vh$qO2S:`Q!#;~%!t/$a!|$'!#J7%1!'~k$!vw'b!s/'c!sN'!s\$dg013>S:eg013ZS:f!t,%f1O3pB0000i272HapB0127S:gQ:dQ:e!si'!t-+pB1!sF$hQ!to%!w9%iQ!td+!#B6$!td$25!td,j!s/'k!t#&!tO%24!tO,!tI'l!tI0!sk,!tI'm!tI&1!vt$n!tI,1WO2Q9:!t8'o!s/'p!tA01W!tA5q!ud1X!tA3rf1g014>S:sg014XS:tg015>!v}'O2Q:aeS:uO1S:vQ:of4Q!s3%wQ:jf7!s3&xQ:bg015_S:yg016?S:zO1Q15Q:zO1g016kS:{!{g$g017IS:|!s3+gS:}g018KS:~!s;'96S;0g019US;1Q;1g01:5S;2g01:US;3Q11g01;@S;!-T{$?O2S;5g01;cS;6Q;5O4g01<JS;7O7g01<jQ!t'&Q;2O2S;8g01=Lf0f2Q:sQ1{g01>>S;9!#Ij%!s6$^f0f2O2Q;9O3dg01?J!t:%f1O3O4S;:i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q99f0i2;7__arith!s<$;i2<6__sat8!s6$<i2=!s6%6!s6$=i2>!s6%4!s6$>i2?!s6%3!s6$?!s<'@!s<%5!s6$@!sb'A!s<%7!s6$A!t0%Q:sQ!xU$?iO2S;;O4S;<!}[$@Q:]!s/$>Q9?Q:`Q:cQ:gQ:hQ:iQ:kQ:lQ:mQ:nQ:pQ:qQ:rQ!y&$Q!x{$Q!xt$p-0Q11Q:yQ!xp2@OS;=Q11f1O2S;>Q!xp,@mS;?!wf,0Q!xa$Q!x\$AQS;@!sB7Q:}!s=8!y2$Q;5Q;6g01B5S;A!w|$QO2S;BO4Q;7O7S;Cg01BXS;D!sk7f3O6S;E!yP$C<S;FQ;!sH$CO8Q;8Q;:!x_%!xS%!xJ%i2B4__x1!}-$Bi2C4__p!s4%CS;G!v4&17Q95f!,P}%!y_$2S;H!}H-B!s+$CS;If0!sJ$!#JU:=O4S;JO1S;!#iJ@!sN$LO2S;MO2S;NQ;Kp+01\O!yT%;!y$%!yD%!y`%!yl/!yb/!yX1!y1^!y48C^S;O!x$$!y:$!}Z$Pf1Q!#3;%O4S;Q!yI'Q!yD9Q!y?:!xR:4O6S;R!y]BB!y]%D<S;S!s7$!#3u$RO2S;TQ!yq&!-J7%2S;UO3!yx+VO7Q!yP+V!yP=!yH'D4__x!-[y$D!yN'W!vQ,17f2Q1Jf!%6M%f!$JP'Jf1!s9&!s7$!yc4D!yi'X!yi&?Q;KO2S;YQ;L!x}+4!x}_O4S;ZQ98Q9DQ:\!s/$BQ9C!y<rQ!xp\!xR?g01D_S;[!x]%O2Q;6Q;U!x4+\Q;R!x7/\!x7C!x//!x+/!wA$_f0O1f1O2f!x%%Q1_f1O!{U$!w~;!w{&aQ!~L%]!#U<$;^Q!s1$p!$vc$!x'_!wl~!wlQ!}CH!wb/_!w_/_!w_[!|e&!|_%!|]$!wUF!#Y~%;]O2S;`Q1`Q;]!wRfO4S;a!|N$GQ:[!s/$EQ9F!#<xnQ!#<i+!|TnQ!|O$g01EBS;b!s7$Tg01EeS;cQ1VO1O3S;dO2S;e!x3$!#<w+fQ;E!x6/f!x6HCS;g!#<B+8v!#<B&7jf1!x'6CS;h!$Jv$!#g`8=O4S;!#q$$S;jQ;ip+01T!#;j~!#;jA!w{l;E!|cCg01FCS;kQ;d!w[+l!wX/l!wXKm!wX+f1Q!#p+$Mf1!#K;2!wX+n!|Z%7jQ;iO2S;o!w>iO4S;p!|I$KQ:!#:4$IQ9J!wUYQ;gQ!yQ+e!yQ<!#to$S;rQ;qp+01P!yQ~!yQ<Q;mQ!vs/qO2S;s!t`iO4S;t!vj$NQ:Y!s/$LQ9M!tw[GQ!#F_$MQ;!#gN%;uQ;Lp+01L!vY~!vYH1?Q!#GW$v!t`iO4S;w!vP$RQ:X!s/$PQ9Q!#7z~!#7zj!#Fk$h!#AK%!#7Z+x!#7Z1x!#3$H!#7W+1JQ1hf0O2!#Lz'h!#7^8!wY&i!}0<y!#m<$;zQ;yp+01H!#7[~!#7[~!#7[P!wW$!we%lO2!w_+{!w\/{!w\Rf1!#J~%l!#Jw,l!w\>hQ;yO2S;|!wBiO4S;}!|-$VQ:W!s/$TQ9U!#7_em!yU<~!#4+$<0Q;~p+01D!#7_~!#7_J~O2S<1!t`iO4S<2!vj$ZQ:V!s/$XQ9Y!vsfn!vs;<3!vs&4Q<3p+01@!vs~!vsK<3O2S<5!t`iO4S<6!vj$^Q:U!s/$\Q9]!#;Td!#yM8!vs$!'ed$S<8Q<7f{!#5<~!#5<~!#5<RkQ!#Jl&Q;cQ1kO1!#YX+<9!#5D,<9!#E|I<:!#5G/Mf!'v7+Mf1!#l~2!#F'&<;!#>['<7O2S<<!wMfO4S<=!yT$bQ:T!s/$`Q9a!}Rfs!y]<>!}R&?Q<>fw!}O~!}OL>O2S<@!t]fO4S<A!vd$fQ:S!s/$dQ9e!vmft!vm<!$UD$S<CQ<Bfs!vm~!vmLBO2S<D!t]fO4S<E!vd$jQ:R!s/$hQ9i!vmfu!vm<F!vm&GQ<Ffo!vm~!vmLFO2S<H!t]fO4S<I!vd$nQ:Q!s/$lQ9m!vmfv!vm<J!vm&KQ<Jfk!vm~!vmLJO2S<L!t]fO4S<M!vd$rQ:P!s/$pQ9q!vmfw!vm<!,tG$S<OQ<Nfg!vm~!vmLNO2S<P!t]fO4S<!zS%vQ:O!s/$tQ9u!#@`ex!vm<!-yn$S<SQ<Rfc!vm~!vm=<:Q!#=p-RO2S<T!t]fO4S<!#DF$wQ:N!tkZ11!#e%$FjS<VQ:zg01GJS<Wg01H6S<X!sD%H_S<Y!s1%IH!s-&iS<Z!#tB&<[g01JGS<\!sC%K0S<]g01KOS<^!sH%_O3S<`Q!sH$Q<^O2S<aO3g01KnS<bO2S<c!#C|&O3S<d!#lYM!#bZDLZS<e!#lD,<f!#CZ+!#g2HD!vH%!$7D$f0f1!%1G&f1f!$6U'!#l8-f0!$8y+<!/$YAS<g!$>#9!{&$hf_!y@aS<i!y>$zQ:!#4}$xQ9y!#4tcp+02;!#eO$+02;p+01d!#4^~!#4^H!tZ$!tamO4!vO$~Q:L!s/$|Q9}!#4_e!$Y{D!xh$jO3S<!'Pf$S<lQ<kfW!w$~!w$<!#NS~!#NSH23!#NS/m!#NS-m!#\qUMf!-Ym$S<n!#NS&!s5%o!#\w;?Q<kO2S<p!wMf!yl%:3Q:K!s/$1Q:2!ylcJ!$HA0!yR%qQ;MO2S<rQ<qfS!}T~!}T>WQ!$+D,<qO2S<sQ;L!t`%!#zha!v\$:Q:J!s/$6Q:9!s/$4Q:5!{Q\!s%e!|;s!$$Z<!$3TP5O6S<t!s[R6O6S<u!s[R7O6S<v!s[R8O6S<w!s[R9O6S<x!s[R:O6S<y!s[R;O6S<z!s[R<O6S<{!s[R=O6S<|!s[R>O6S<}!s[R?O6S<~!s[R@O6S=0!s[RAO6S=1!s[RBO6S=!$;zRCO6S=3!s[RDO6S=4!s[REO6S=5!s[RFO6S=6!s[<!s=QC!t4;GO6S=7O7!sF;HO6S=8!sF=IO6S=9O7!s$KQ!$EVF!#<}-i2E4__p!$?2$Ei2F4__p3!s4$Fi2G4__p4!s4$Gi2H4__p5!s4$Hi2I4__p6!s4$Ii2J4__p7!s4$Ji2K4__p8!s4$Ki2L4__p9!s4$Li2M5__p1!$Q'$Mi2N!s5$!$F|$Ni2O!s5$!t]%Oi2P!s5$!t^%Pi2Q!s5$!t_%Qi2R!s5$!t`%Ri2S!s5$!ta%Si2T!s5$!tb%Ti2U!s5$!tc%Ui2V!s5$!td%Vi2W5__p2!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Z!#:7U!s%5!#AI+7f2Q17f3Q17f4Q17f5Q17f6Q17f7Q17f8Q17f9Q17f:Q17f;Q17f<Q17f=Q17f>Q17f?Q17f@Q17fAQ17fBQ17fCQ17f!$lX'7Q95fEO2fFO2fGO2!s$KQ!$KG6!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!$b?/;!$b?'=:!$b?N>!$`X$S=;!$y9E>O4S=<!$b\$=!&L5<S=>!$N-9!sg$?!$yY3=:!%G{'Q;i!$e5$=!0-E%Q;~!$ygW!uO+A!uO,=!&Lg<S=BQ=?!$ym`=O4O3S=!+Ri2=CO2S=D!$ypG=O4S=EO2S=FQ1MQ=E!#_{$=!zp-S=HQ2:Q=@O!%$'J!w<$IO3S=!'@d&=?O2S=K!$`5'=L!t}$8!#I=2=MQ25!u+%<sQ<rO2S=N!s4$pQ<lO2S=O!uH,!&_>7!uH%!&;3%=P!uE$O2S=Q!x:&<hQ<gO3S=R!s}$TQ<SO2S=S!s4$PQ<OO2S=T!s4$LQ<KO2S=U!s4$HQ<GO2S=V!s4$DQ<!w+$W!s4$@Q<!uW$X!s4$<Q<8O2S=Y!s4$5Q<4O2S=Z!s4$1Q<0O2S=[Q17Q;|Q;zO2S=\!s4$vQ;uO2S=]!s4$sQ;!uu$^!s4$oQ;jO2S=_!s4$`Q;^O2S=`!s4$YQ;NO2S=aQ!$mn'1A!$Kg$=bO2S=c!v&$b!xI&dO2S=eQ=Mp+02:OI!#K^^!#KA~!#KA~!#KAf!#J~<!#Jc<!#JH<!#J,<!#Ij<!#IO<!#I4<!#Hq<!#HV<!#H;<!#Gx<!#G]<!#GB<!#G#<!#Fd<!#FI<!#F-<!#Ekj=7Q<mO7Q=8O7Q!#DrW!#ZqKB012E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#Bd~!#Bd|fEQ<n!#BdU!#^]6!s+$!#Bd~!#BdH=HQ=L!#86%=MO2Q=NQ=OQ=QQ=RQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q=aQ!#8TjO4Q:8!#8Y~!#8Y>Q!#nm%!s%$<VQ:zQ<WQ<X!s5$!#q:$]!s%'^O1O1S=fO1S=gO2S=hQ<`O3Q<bO2!#qJ+!#9E+!$iy$!s+$!$ip%f2!s624!s65=Q11f4O2S=iO4O4O4f!sq9!sQ'3O2S=jO4f4!$j~+O4!#:hAg01MAS=k!#4G7!#hB@!$jE$S!04X&Q!/~V&Q<e!$jb,UO1!$FI'O6S=l!#RW+!#<IO<u!sW;!sy/VO8O7S=m!t3[!#<F~!#<F~!#<F~!#<F~!#<FQ=7!s@<8!s@<9!s@;!#Zh9JO6S=n!su<m!s^;KO6S=o!#=LD!s$'!zt18!#|DHi2[4__x!#Wx$[i2\4__x!#Y]$\!s+$!#=z~!#=zF!#6xT!s%2!#7//!#~p$2f3O3g01MeS=p!#RF'f5!sE&3f4O3Q!s@,Jf!%7H$Rf!,7V2!#>QhfEQ17fFQ17fGQ17fHQ17fIQ17fJ!#>l%6!th&4f5!th2!%S3%f!#U;%q!tk'fKO2!s$KQ!s]'!s+2!$&%'!s+$[!s+$\!s+$!#?Z~!#?ZE!#[:1=!+{6&S=r!#[:N?!%UJK?!%UJ&=s!%>j<!#[18?O4S=t!%=P,=!%PE&=r!#[4+!#\<$3S=v!s7&!$W48>O4S=w!#[NW!uc4=s!%?Q<!u#/Q!#[HU>!#[H$x!#[H2x!%V7I!u^$!%]R%=y!#X{%O!{H$zO2S={!si+!%F#2!#Z~$!/__%=|Q=!{n$S=}!#W',~!sV4!'9l%=!'9l&S>0Q!#ZnA>O4S>!&&;%>!&&;&S>!wZ'!$2l8>O!'NzB!s~%3!%J/C>4!uG,>3!tU&3!%c,&>5!u5-w!t5<!&#4%>!&#4&S>!%K&+!$D`9!s^$8!s^&8!s^+9!s^-u!s^<!&$j%>!&$j&S>;!s^-t!s^<!&#l%>!&#l&S>=!s^-s!s^<!&#4%>>!s^+?!xu-o!s^<!%~T%>@!vn+A!t>-n!s^<!%}t%>!%}t&S>C!s^,=!+EL%=w!sD+D!t\'!%WT:!s|$!-;R%>!-;R&S>F!u<,=!&%0%=!%[\%>GO!|l-!$t;8!s|$!%{B%>H!t\+I!tz-!w8&=!w8,J!tB'!/[b>!t++KO1S>L!u/&L!%s%&>M!wE-YQ!sL%!0C~%>N!}b'>O!sL-A!sL&!#dh%>!#dh'>Q!u{-!,+v%=J!}v+RQ2;Q=<Q=?Q=Jf:fPp+02;OM!#P^^!%Fr$!$-r%=Q:IQ:;!#Pm~!#PmH!$BH-!#O4$Pf1Q=j!#NiCQ!#Nd`!$Dg$>SQ<eQ;5!#NP+>T!#MCC!s=9!s_-!$9SB<eQ!%;p%UQ>S!$9N+>UO8S>V!#NlZ!#dh~!#dhG!s=:!%E[DQ>S!uz+WQ<yO!#LG;!#P9~!#P9~!#P9~!#P9~!#P98>VQ=n!#O9D!s$,!{9+>U!#OCL!s+$[!s+$!#O,~!#O,~!#O,6@!#Lp'S>XQ1D!s5-!&0'%f2Q1[f3f4O2O3S>Z!#OJ/!#fL7!#9C'f4O2S>[f:O2Q!#O3o!#O%&!&1j$>\!u+-]!#Q/&Q1[f4f5!u+%^!sE%fJO2!s$MQ!s]'!#O2E!#O+~!#O+H={Q17Q>RQ2:Q=v!#}_K?!%~d,=tO!#TB,S>_Q=}Q>0Q>2Q>4Q>5Q>7Q>9Q>;Q>=Q>?Q>AQ>CQ>DQ>FQ>GQ>IQ>JQ>MQ>OQ>QQ=?Q=>Q=;f:fL!#>p$L!#>pdQ98Q:?Q:HQ:>!#z8~!#z8E!s%2!#hf2Y!s+$[!#ho2=gO1S>`O1S>aO1!z\%bQ<_!#hq%S>c!sp&!s/+!sy;>a!sd%dQ=h!sd+e!s[3>d!t'/f!t''!s/'<!t=+e!tF3!tO5>b!tI&=fO2!sz+g!sV'g!tJ7!ty%`O2S>!tt,i!tL3!uZ5!sT%a!sY+j!t4'!s/+i!tF3>g!#lO+!s$E!#lq7!s+6=Q11f6O2f6!#l%+!s2<!#mQ26Q!#m7$f!t%=5!t%>3!#mDM!#;e;Tg01NB!sB8!#EuFPQ1T!#mQ023!#mL'!#F_Jg!sh+!#F\'7O7S>k!#F^Zk!#=[/S>!#ny[!#mR~!#mRG!w};WQ<|!#EQ=!#D[~!#D[~!#D[~!#D[E!#mS=o!wh<!#mj8LO6!sXRM!sX=>l!s[;NO6!#FM@!s$3!#F]b\i2]4__x!$IH$]i2^4__x!$IG$^!s+$!$-&~!$-&~!$-&9!s%27Q>X!18K+3f5O3Q>\O2!#[S$>Y!sB,4f6O3Q1E!#D[$!#G@,!#o+:!sg$[f=!#G6$!#o4bfKQ17fLQ17fM!t'']!tl,5!1MY$F!#FI/fNO2!s$O!#G&N!#o6$]!s+$^!s+$!$/v~!$/vOzQ=uQ!#FNa2;Q=w!#^F&BQ=Af:fH!#FW$P!#FWiAQ:Gf!$f4$BQ:F!$ze\!$A+T!$nBF4Q11Q24!%L,+>!$'S+>!$:EC!|k$Mf0!&&u&f!sr%!yi/f0Q=Df?O2!vn_!v]$DQ:E!$w{a=GQ=Ef>!$wl~!$wlC=F!tRf!$3h$!s$,S>n!s93!s$5S>oO4Q17Q9;Q:^O2!'1i$f0O6p+01hf2O6i2_2Hh!xK$_f0O!#~P%p!&_3$AQ8!&s_$>p!&_8-!&JN+A!&FO$>qQ97Q!&H-->qO2S>rQ1MQ>!%`5%>sO2S>tQ!&3`$>rQ>s!$s$a=dQ=bp+01`!xN~!xNFc!tUiO4S>uQ!wy'!vH$!wy8!ws,n20!#u^$10211000!s'$i2`2He!sL$`!xA1e!'5~%<Q82Q83Q!&do&!&d_&Q1=Q!&Os4!&O^~!&O^4Q1!&uB%1!&uB&S>v!&O]I!uj$6S>!%a/$;Q17Q!&NF$!&Mp$!&MO$!&Ll$!&LK$!&Kh$!&K,$!&JJ$!&Ig$!&I+$!&HI$!&Gf$!&G'$!&FH$!&Ee$!&Dq0Q<ZQ1fO1S>xO2S>y!{`$x!{`&zO2S>{Q:MO2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=Q!&2e'?<Q!%~P'?;Q!%u''?:Q!%kc'?9Q!%gz'?8Q!%dS'?7Q!%[N'?6Q!%We'?5Q!%S|'?4Q!%MQ'?3Q!%In'?2Q!%F3'?1Q!%BP'?0Q!%>m'>~Q!%;2'>}Q!%7O'>|Q!%1C$!v?$!s/$yQ>z!}JZ!#;z2!#T%%!#<#'!#;h@e!%`o+>x!#R~+!#;X9Q>yf0!~O_Q;;O4Q!#7oG?>!#7o'1!{;~!{;&>v!zj$!s$CS??!#4OAQ!#9/&!#3`/>qQ!}Y%>tQ?=Q>uQ!uU'>tQ!szD!#5K8!#5E+!sF9Q!#iI,!s{$O2!&rb%h!#3m%!sH/!&7h;1oO4S?@O1S?!+0,%?!+0,@!sV$BO2S?C!t32!#~v+!sv%D!sv&D!0[FB!s}+EO1!sK'e!sK:!sH&!uM'?!$&p%?!'%f4!$&R:!t9%!-6g%?!0LcC!sX+G!tk,n!tkI!$,W7!ss%!$&{%?!0JO/C!$-i8!t$-C!$/k8!sH1u!sHDv!sHDw!uXJx!uX<!,+~%?I!',/H1o!$5P-?IQ!+]5Gp+0!1_O'!tb+!+9PD!to$JO3S?K!tt&K!&oeC!sV%!$-p%?LQ!{e1!sY+8!sY4M!t1&M!&oe3?E!$=j$?N!#p#$7zQ7h!$Dm/!sR-!+7b&S?O!$@QN0!$@Q5!'C>$2S?!''_=7g!$t'3?OQ1<Q?!',H&?G!$?MW!t_4?!''_=!tT3!'XBRoO4O3S?!''_2?Q!'TTCoO!+I&3!s$Ge!zI1!'@-6!'WT9`!'WT9d!'WT9h!tt%5O5O5S?RO4S?SO1S?!,-R%?T!#8T9!sL%!1KY%?U!#8:;Q!sz%VO2S?WO!#88;!st$X!st&X!#88B!s{&Y!#86=!sI$!#842!/<[%?V!#84H!t5&!',X%?Z!#82B!sV&[!#80=!te7!#8-4!so&!'->%?\!#8+B!s|/!#8&6!sF2u!sFBv!sFBw!uLHx!uL:!-&g%?!-&gF!sY$!#7v,!-&h\!tq8!#81@!t~&^O3S?!,$}%?!-&jD!sV%!-&j%?`Q!{\1!#8/8!sY$!+xb%?!+xb4?Y!#8/%bO!$%0F!~x:a!~x:e!~x:i!#6e$!~x&!/_d@Q?cO4S?dO!'%e:?V!#9n'e!#9nJ!s{$O!#9l2!~l7!/_j'?f!#:%<?d!#:%4eQ1<Q?b!ts'[!#:%S!tr6?f!#:#<?!/5x]!{$%3S?g!#9}2g!#9}?!{`&O2!s$Se!'jB6?RO4ei2a3HagpB012ai2b3Hpl!s3$bf1f0O2!#K1'0012!s/&i2c1!#pR$ci2d3Hpt!s3$d!sX=!sS'e3Ho!t,%e!sS+1!sS;f3Hi!sS%f!sSEg3Hao!s3$g!sS'1!sS<h3Hn!sS%h!t$Ei3Hai!s3$i!sSEj4Her!#ZC$j!sTEk4Hsk!sT%k!sTEl3Hsk!s3$l!sSEm3Hrs!s3$m!sSEn4Hstr!s4$n!sTEo3Hlv!s3$o!sSEp3Hp!&oH$p!sSEq3He!w^%q!sSEr3Hs!z7%r!sSEs3Hhw!s3$s!sSEt4Hdi!v,%t!sTEu4Hwn!tW%u!sTEv3Hsz!s3$v!sSEw3Hfd!s3$w!sSEx3Hm!sS%x!sSEy4Hpo!y6%y!sTEz5Hnex!uZ%z!sUE{5Hhav!#eu${!sU?2!sU$|4Her!w5%|!s+$_!s+$`!s`+!#3U9fBf0!#Y+%c!sRCi2}3m!28-%}!sS%i2~1x!tf112~!sX+!s+$5!u47!sL46!sLCi303Ho!}r$30i313!uf&3!%Ij$3i321g!s7$2o").
Qed.

(** After gz_error on a live compressing handle: the new head cells and message, everything else kept. *)
Lemma rel_err_live : forall m m' (g g' : G) err pi po d nxt inp outp start skip ni no ti to how eof past rst ao
                            pad0 pad1 p1 p2,
  let A := addr (g_self g) in
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps psegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d)) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  err_result g err g' ->
  (forall bs0 off0, s_src (g_strm g) = SrcUser bs0 off0 -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua) ->
  rw_cells psegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr psegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d))) ->
  gz_rel psegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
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
  { apply (rw_cells_agree psegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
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
    { intros _. apply (u8arr_agree psegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree psegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
      exists ua. split; [exact Eni|]. split.
      - apply (bytes_at_agree psegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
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
    { apply (u8arr_agree psegs m m' _ _ Hpath).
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
Arguments rel_again {fl}.
Arguments rel_defl {fl}.
Arguments rel_setz {fl}.
Arguments rel_err_live {fl}.

Lemma gzw_unsigned : forall v, bv_unsigned (gzw v) = v mod 2 ^ 64.
Proof. intros v. unfold gzw. rewrite unsigned_lit_wrap. apply Z.mod_mod. lia. Qed.

Lemma bytes_at_nil : forall m a, 0 <= a <= 2 ^ 64 -> bytes_at psegs m a [].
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
Lemma mod64_neg2 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> v mod 2 ^ 64 = 18446744073709551614 -> v = -2.
Proof.
  intros v Hv E. destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) in E by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in E by lia. lia.
Qed.

(** next_in's bytes and the output window do not overlap (deflate_spec's premise). *)
Lemma defl_in_sep : forall m (g : G) pi po d inp outp nxt start skip ni no how eof past rst ao,
  comp_live g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem psegs addr dblocks iblocks m g inp outp ni ->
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
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem psegs addr dblocks iblocks m g inp outp ni ->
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
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  0 <= s_ain (g_strm g) ->
  gz_fields addr g inp outp nxt start skip (ni mod 2 ^ 64) no how eof past rst ao
  /\ gz_mem psegs addr dblocks iblocks m g inp outp (ni mod 2 ^ 64).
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "##1up%1p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g01Nf!s=-2g001GS11g006<Q11O1g01P=f4f3!sC$6\g00BSS12g00=Pf2O2Q12f2g00`SS13!sr,g00aiS14!tI3f4O4O3O2O2g01QVS15f6g01S!sO53g01TO!sf5f5O5S16O5S17g01Ue!sI42Q17O5g01W=f6Q16f3Q15f6f5Q16f1g014>S18Q!u]$K:S19g00?ES1:!sp45O4O1O2Q!sT'\iS1;!sL8!sJ,[RS1<!sJBGiS1=!sJ?Q!vj/Q!ve65O4S1>O3!sW$g01XZS1?g01Z3S1@!sa/!sJ'!tG%PSS1A!tkBO<S1B!sJ9O<f0O5!tq'9Q!vQ5Q17!vR/Q!vM5!sH%!sF+<!sFB=!sFB!vFA!sS$S1C!u{+?Q!v=1!s@,1Q!v85!t:2B!sF:O<i202HkpB0120i211H!s1$1i222bs!s2$2i231!sH%3i241z!s1$4i252gh!s2$5i261g!s1$6o").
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

(** gz_comp's frame (entry [sp], the ten saved registers of 1.4: s0-s8 and ra in 80 bytes), and the handle [gh] in
    state [st] and memory [mm]: what holds at every point of its body between calls.  [fl]: the stream's flag in
    the handle relation (the identity outside the deflate loop).  1.4: no s9 slot and no
    pad word; s9 is never touched by gz_comp, so it stays the caller's. *)
Definition cinv (fl : bool -> bool) (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (g gh : G) (st : St) (mm : mem) : Prop :=
  ck g gh
  /\ env c st mm (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo
  /\ frame c s st m mm sp []
  /\ rw_cells psegs mm (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_rel psegs addr (fun r => zrd (fl r)) zri d_tin d_tout i_tin i_tout dblocks iblocks mm file gh /\ gz_ok gh
  /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh /\ s_ain (g_strm gh) < 2 ^ 31 /\ user_src psegs mm sp file gh.

(** The handle relation at another flag function that agrees at the handle's [reset]. *)
Lemma rel_fl_mono : forall (fl1 fl2 : bool -> bool) m A (g : G),
  gz_rel psegs addr (fun r => zrd (fl1 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  (forall S d, zrd (fl1 (gz_live g)) m S d -> zrd (fl2 (gz_live g)) m S d) ->
  gz_rel psegs addr (fun r => zrd (fl2 r)) zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros fl1 fl2 m A g H Hf.
  destruct H as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                 p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hfields|]. split; [exact Hmem|].
  split; [| split; assumption].
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i]; [exact Hz| |exact Hz].
  destruct Hz as (Hzr & Eti & Eto). split; [exact (Hf _ _ Hzr)| split; assumption].
Qed.

Lemma cinv_mono : forall fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g gh st mm,
  cinv fl1 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g gh st mm ->
  (forall S d, zrd (fl1 (gz_live gh)) mm S d -> zrd (fl2 (gz_live gh)) mm S d) ->
  cinv fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g gh st mm.
Proof.
  intros fl1 fl2 ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g gh st mm
         (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) Hf.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
           (conj (rel_fl_mono fl1 fl2 mm file gh H8 Hf) H9)))))))).
Qed.

(** 1.4: the reset test [if (strm->avail_in == 0 && flush == Z_NO_FLUSH)] is compiled as one [or]. *)
Lemma lor_eq0_nonneg : forall a b, 0 <= a -> 0 <= b -> (Z.lor a b = 0 <-> a = 0 /\ b = 0).
Proof. intros a b _ _. apply Z.lor_eq_0_iff. Qed.

(** [gz_ok] reads [again], so a store to it keeps [gz_ok] for an int value. *)
Lemma gz_ok_again : forall (g : G) v, gz_ok g -> in_int v -> gz_ok (set_again v g).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#1X&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2g0000p,3ptrp,2DSp,2ISO3g001GS10g001eS11!sH3f1O4g00@YS12f1O1g01[IS13g006\S14g00BSS15g00=PS16g00=nS17g00?ES18!sv43O4S19O1S1:O2g00BoS1;Q1:g00CKS1<g00ChS1=g00DFS1>g00DkS1?O1O1S1@Q!s@$EPS1AQ!s%,!sD$!sH%BO1O2S1CO2O2S1DQ14!s%$5Q!tj$F5S1EQ!tN%FO2!s>$Fg00GLS1GQ1@g00GiS1H!u,9IO2S1J!t$%K!t$+g00I@S1Lg00I]S1MO1g00K:S1N!t7&O!t7&OQ1M!sc%P!s`$2g00LPS1Q!t<9RO1S1S!sP+MgS1T!sP7O1S1U!u^/Q1IO2Q1;Q1IQ!v#'V!sG-=Q1>!s%'!vX&S1WO1S1Xg00O<S1Y!t`9Z!u?&Z!sj1!s%5AQ1BO1S1[!w^'!s$/S1\!tb%]!uR+PSS1^!uR;_!sM+QlS1`!sM;a!xY2SBS1b!u>9c!v=&cQ1<Q!yj$Q!ty$2S1d!ti%e!tB+TZS1f!tB;g!sM+V0S1h!sM;i!sM+WGS1j!sM;k!sM+X_S1l!sM;m!sM+Z:S1n!sM;o!v-2[RS1p!v-9q!v-&qQ!uv'rQ!~9$77S1sQ!~|$\iS1t!se7g00^@S1u!sM%^`S1v!sp$6O2!zJ$=!y{$n010!s#$20000O3S1w!u=+_=S1x!u=;y!u=2`SS1z!sM,g00aiS1{!uO9|O3S1}!uT&}!x\-!ze%W!zM%~O1S20O2S21!ut$22!tB2c@S23!t&,Q!s~$24!{t%24Q!~r&25!s^'!sa,dWS26!sa47!ta%27Q!tA%g00enS28Q!w4$Q1Rg00fGS29O3O1!t3$!sj0!ud54O4S2:O3S2;Q1G!u\$H!sK9<O2S2=O2pB100!uk$>Q14Q!tJ,IQ16!tE%!xh&g_S2?!s1%i4S2@!s~%g00jKS2A!t47O2O2!tU$u!sx$vQ!#595!t[$BQ29O2S2C!y='Q1@!y@1Q2<O2O3!t|%S2D!zV%k`S2E!xa7!u;&!t~$Q!ty-m8S2F!tyE2C!y7'!zq4!tW&S2G!tZ%!tW%nNS2H!u[$0!xd$;Q16f0!xL$f0!#5|0~!#5X'2O2i201cpB0120S2Ig00noS2J!t}+6<S2KQ10O1g00oLS2L!|,83S2MO3S2N!tJ&!um&MO2Q!{6%O!|o$10cS2P!|o9O2!s$Q!t8$!#<D$!#;H$!#:i$!#:E$!#9|$!#9a$!#8'$!#7b$!#7A$!#6R$!#61$!#5h$!#5G$!#4~$!#4]$r!s+$!~y%!~X$!}B%!|h%!zh&!tL$!xm5g01[fS2!z$52f3O5S2RO4S2SQ!x--Q!vW%!vD$f2!v&UO2Q!#?G0Q1EQ!#A%5!{Q$TO1S2U!#39%UQ2=O!vl'!sc%LQ1MO1Q1NQ!sQ%V!sQ&V!#>s%!sN$2Q2BO1!s1&!#>L54O4!sE&!t`'2<!#3q%<!#>I%!sD-XQ!#>#5!t{$W!tK&WQ!#=B$!t@'^!t@>2Q!#=25!t_5!#=&5!tA$X!tv&X!#9z%!sz'f!tAAh!sEAj!sEAl!sEAn!uFGp!uF9Y!uF&Y!uF/!#6`$t!sX7!#6'+2Y!#<'B!tn'x!tnG!#;s,Q!#8q$Z!ti&Z!#9t%!sV0!#;//!sV%[!x|&[!zt2!sY+;!sw&;!sw'!#9D'!#80$!#:cI5O4S2\O3S2]!#:c<!sK$^O2S2_!#:c+Q!#:`-2<!#:`/!#8[1Q!#:Q55!#:QH!tI$`!#:Q%a!#:Q=^!#:Q+Q!#4Z7!x_%!tl8F!tlE2a!#:D=!tJ3H!sX$IQ!#9T&Q!#9O%Q!#9J54!#9J$b!yx&!#9G'b!#9G%Q12Q!#9?54!#9?X3!z`'7!#636!w3$cO1S2dO2S2e!t]$dQ1CO2S2f!z>&2eQ2f!{#21EQ!s^%g!zu&gQ2_O!#6k;!sQ$h!sQ&h!#6k1`!#6k>5!#6k4^!{o&^!#6kI!u[$i!tK&i!#6kC5!#6k@5!#6kF!tA$j!tv&j!#6kC5!#6k@5!#6k@5!#6k@5!#6k@5!#6kF!uF$k!uF&k!#6kF5!#6k/k!#6k\5!#6kA\O3S2l!ti&l!#6kD!sV$m!x|&m!zt2!sY+]!sw&]!#6k4`!#6kM6O4O3!#6e<6O4S2nO2!#6b:^!#6bR6!#6bH6O4!#6_%o!#6_=n!#6_BQ!#D654f5O5!#6vM!u$42o!#6v=n!#6v]5!#6v$p!#6v2p!#6v+f4!#EvW!#66$!#6`86!z}%CO!#72$!#6>,!sS67O4S2qO1S2r!z_&r!yS=!sS$sO2S2tO2O2S2u!{%-!#6z,!sv$v!sv&v!#^\&2!#Up%!y57!t$$xO1S2y!sK'T!sK7O1S2z!|F1s!|F&s!#^R&2{!sG-!#7E7!t<$|!tn&|!#7E%S2}!tI'^!tI;~!sH'`!sH:30!tk0!#7N57O4S31!u&%31!#Z7&3!#7Q=!t$&!#4_'h!sH;4!sH'j!sH;5!sH'l!sH;6!sH'n!sH;7!uX1p!uX98!uX&8!uX+9!s[$!#7c:7!#7c-38!#\UC3:!tw'x!tw;;!tw1!#7i-!#665!u+$<O3S3=!u1&=!#7/%S3>!sp0!#8'/!sY%?!yb%3?Q!|$&3@!sY'!s\+6!s\4A!t7&A!#8@4x!#8@M8O4S3BO3S3C!}q=!sK$DO2S3E!#[j,3FQ!#8L/s!#8LR8!#8LH!tL$G!#8O$3H!#8O<3D!#[[,3IQ!#H387!#8;M!to43H!#8;<!tM%S3J!#8>Y7O4O3S3KO3S3L!xi$!#8A&3K!#ZZ&3MQ!#H<8!zt$O2!s$O!{G17!#6w$3N!ym&N!#F',!#7P$!#7$$!#6a$!#6E$!#6&$!#5P$!#54$!#4p$!#4>$!#3z$!#3^$!#3B$!~~%!~b%!~0%!}?%!|{%!|7%!{b%!yq%!x2;!#=^66f7O5O4Q!wE/!ve%!vR$f6!#;pX!#:B8!#;Q58!#3=$!#r4%3O!#JR03GO!#JR=8!#Da33D!wM&D!#JRI!|2$P!tK&P!#JRC8O!#JR?!t_5!#:&5!tA$Q!tv&Q!#JRC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9R!uF&R!#JRF8!#9m/R!#JR\!tn6!#9g-!#7F$S!ti&S!#JRC!sV%T!x|&TQ3E!sV/!yz+C!sw&C!#983!#6l$!#98I9O4S3UO3S3V!#98<!sK$WO2S3X!#J[93D!#95R9!#95H!tI$Y!#95%Z!#95=W!#Z?C8!#92M!tl43Z!#92=W!#JG]8!#9/$[!#JG13[!#Z?@8!#9%V!#Z='!#J-7!w1$\O1S3]O2S3^!z>$]Q3XO2S3_!{G17Q!sP%`!zD&`!#5@03^Q3_!{K0!#6}+!s_%a!{F&a!#6i1Y!#6i>9!#6i4W!tO&W!#6iI!u[$b!tK&b!#6iC9!#6i@9!#6iF!tA$!$$-%3c!#6iC9!#6i@9!#6i@9!#6i@9!#6i@9!#6iF!uF$d!uF&d!#6iF9!#6i/d!#6i\9!#6iAUO3S3e!ti&e!#6iD!sV$f!x|&f!{Q$O!#6i4V!sw&V!#6i4Y!#6iM:!#Z=@:O4S3gO2S3h!#6c:W!#6cR:!#6cH:!#Z@&3i!#6`=g!#Z@V8f9!#Z@O!u$43i!#6w=g!#6w]9!#6w$j!#6w2j!#Z@,8!#ENW!#69$!#6c8:!{$$3hO!#Z@-!#Er?;O4S3kO1S3l!zg&l!#YM&3!$2V%!xB7!s]$nO1S3o!sK'T!sK7O1S3p!|a1H!ss9!$2q%3q!#Yd&3r!s^-!#6l7!s^$s!u,&s!#Yd&3t!t`'^!t`;u!sH'`!sH;v!u&1b!tJ9w!u&&w!#W2'x!t$'f!t$;!#\u'h!sH;z!sH'j!sH;{!sH'l!sH;|!sH'n!sH;}!uX1p!uX9~!uX&~!uX'4!#\v$!#72:;!#72/~!#YdC4!#8}'x!tw:4!#6`0!#YdB;O4S43O3S44!u1%44!#Yd&45!sp0!#7R/!sY%!t{$5Q46!#6F%3qO2S47!sd%8!sd'!sg+6!sg49!tB&9!#7r4n!#7rM<O4S4:O3S4!$6[=!sK$<O2S4!$6[-4!$6[03q!#7{R<!#7{H!tL$?!#7~$4@!#7~<4!$6L-4AQ!#Gc8;!#7jM!to44@!#7j<!tM%S4B!#7mY;O4O3S4CO3S4!$10$!#7p&4C!#Yo&4EQ!#Gl8!{#$O2!s$M!{P17Q3kO1S4F!yk&F!#E[46Q1E!sL&G!zz&GQ!zo%Q14Q!#7h$!#7I$!#7,$!#6S$!#5y$!#5]$!#5A$!#4g$!#4K$!#4/$!#3k$!#3O$!#33$!~Y%!}h%!}L%!|`%!|$%!z7%!xP;!#=S6:f;O5O4Q!wc/!w'%!vp$f:!#;eX!#:T&4?O!#Ic=<!#Cr34!$4g%4!$4gJ!{i$H!w=&H!#IcC<O!#Ic?!t_5!#9l5!tA$!$N&%4I!#IcC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9J!uF&J!#IcF<!#9W-4J!#Ic\!tn6!#9Q-!#6}$K!ti&K!#IcC!sV%L!x|&LQ4!$4g74!$4g%4!$4g4!#6K$!#8oI=O4S4MO3S4N!#8o<!sK$OO2S4P!#Ii94!$4gS=!#8lH!tI$Q!#8l%R!#8l=O!#YNC<!#8iM!tl44R!#8i=O!#IU]<!#8f$S!#IU14S!#YN@<!#8`T!#YL$!#I:?!w4$TO1S4UO2S4V!zA$UQ1MO2S4W!{J17Q!sP%!$A4%4X!#9K9!sL%Y!{6&YQ4P!sL-4VQ4W!s4&2Q4Q!#6g>=!#6g4O!tJ&O!#6gI!uV$!$[Q%4Z!#6gC=!#6g@=!#6gF!tA$[!tv&[!#6gC=!#6g@=!#6g@=!#6g@=!#6g@=!#6gF!uF$\!uF&\!#6gF=!#6g/\!#6g\=!#6gAMO3S4!$3j%4]!#6gD!sV$^!x|&^!zW1!sY+4!#tZ%4N!#6g4Q!#6gM>!#YL@>O4S4_O!$4c:4O!#6^R>!#6^H>!#YI&4`!#6[=_!#YIV<f=!#YIO!u$44`!#6r=_!#6r]=!#6r$a!#6r2a!#YI,<!#DbW!#61$!#6[8>!z}%MO!#72$!#X\7?O4S4bO1S4c!{n'T!sK7O1S4d!{q1H!ss9!#bD%4e!#X\&4f!s^-!#5|7!s^$!$EY%4g!#X\&4h!t`'^!t`;!$gS%!#6&6!sH&j!u&1b!tJ9!$AJ%4!$AJ&S4l!t$'f!t$;!#\Q'h!sH;n!sH'j!sH;!#\p'l!sH;p!sH'n!sH;q!uX1p!uX9r!uX&r!uX+s!s[$!#6B:?!#6B/r!#X\D!#]Q'x!tw;u!tw1!#X\A!u+$vO3S4!#]A%4w!#X\'x!sp0!#6b0!sY$y!yb&y!#5V%4eO2S4z!sd%!$:i'!sg+6!sg4|!tB&|!#7&4b!#7&M@O4S4}O3S4~!#70<@O4S50O2S51!#X\,5!#761e!#76R@!#76H!tL$3!#79$54!#79<50!#X\,5!$bB$E!yM9!#6}I!to454!#6}<!tM%S56!#7$Y?O4O3S57O3S5!#^M$!#7'&57!#X\&59Q!#Fz8!{#$O2!s$K!{N1!$D~7?O4S5:O1S5!#Mm%5;!#FL9!sL%<!{7%5<Q!{+%!sL-!#H-+!sQ%=!sQ&=!#y7,!#8'$!#7g$!#75$!#6[$!#6?$!#5{$!#5I$!#5,$!#4i$!#4M$!#41$!#3m$!#3;$!~J%!~-%!}B%!|b%!zq%!y2;!#=H6>f?O5O4Q!xE/!we%!wR$f>!#;ZX!#:i=@!#CY35!$nA$Q50!#IJI!|@$>!w+&>!#IJC@O!#IJ?!t_5!#:C5!tA$?!tv&?!#IJC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9@!uF&@!#IJF@!#:--5@!#IJ\!tn6!#IJ/}O3S5!$Dt%5A!#IJD!sV$B!x|&BQ5!sV0!sY'4!#nK%4~!#9F3!#6z$!#9FIAO4S5CO3S5D!#9F<!sK$EO2S5F!#IS950!#9CRA!#9CH!tI$!$Ej%5!$Ej=5E!#Y3C@!#9@M!tl45!$Eg=!tJ4!#9=N@!#9=$I!#I?15I!#Y3@@!#97R3!#4m9AO4O1S5J!yt05E!zm&E!#HA&5!%60+!#4s9!wp$!#a&%5L!#HA&5M!|G'^!tI;N!sH'`!sH;O!tk0!#4|5!tJ$P!u&&P!#Eg&5Q!t$'f!t$;R!sH'h!sH;!%7i%!#5,6!sH&T!sH'l!sH;U!sH'n!sH;V!uX1p!uX9!$6@%5W!uX+X!s[$!#59:A!#59/W!#HAC5Y!tw'x!tw;Z!tw1!#5?-!#3M$!#[n%5[!#H&&5\!sY0!#5B/!sY%]!yK&]Q5F!sY%^!sY'!zO+!$Hv%5D!#5E4!$AzNBO4S5_O3S5`!#5E<!sK$aO2S5b!#Ge-cQ!#5H/E!#5HRB!#5HH!tL$d!#5H%e!#5H=a!#Ge-fQ!#5K8A!#5KM!to45e!#5K=!tM$S5g!#5NYA!#5N$hO3S5!#S{$!#5Q'h!#Ge'j!#5T9A!#5TN!zp1!#Gc7!|l$kO1S5!$mG%5l!#Gc:!sL$!$m=%5m!zp&!sL-!#Gc,!sQ$n!sQ&n!$At05!$Q_%!#6w$!#6\$!#6&$!#5f$!#5J$!#4p$!#4T$!#48$!#3t$!#3X$!#3<$!~b%!}q%!}U%!}$%!|S%!zt%!y5;!#Gh6@fA!#Gh$!xH-!wh%!wU$f@!#GhW!#9W2a!w-&a!#GII!{|$o!vj&o!#GICBO!#GI?BO!#GIE!tA$p!tv&p!#GIC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$8h%5q!#GIFB!#96/q!#GI\!tn6!#90/_O3S5!#\?%5r!#GIC!sV%!$:K%5sQ5b!sV/!yz+!$L`%5`!#9&4d!#9&MCO4S5tO3S5u!#9&<!sK$vO2S5w!#GI:a!#9#RC!#9#H!tI$x!#9#%y!#9#=v!#GICB!#8|M!tl45y!#8|=v!#GI]B!#8y$z!#GI2z!#GI@B!#8sP!$w',5v!yP&v!#F}'!$t\C!wL$!$t\%5!$t\'5!$t\=C!#B0$!$t\=!sH%60!|H1b!tJ86!$t\%6!$t\'6!#4[=!t$&!$t\=!sH&4!sH'j!sH;!$t\=!sH&!$t\=!sH&!$t\C!uX$!$t\%6!$t\'6!$t\@C!#4m-6!$t\D6!$t\=!tw&!$t\=5tO3S6!$5N%6<!#F}&6=!sY0!#4v0!sY$!#[?%6>Q5w!sY%?!sY'!zO+u!zO&u!#4y4!$t3NDO4S6@O3S6A!#4y<!sK$BO2S6C!#F},6!%I/$!tE+v!#4|RD!#4|H!tL$E!#4|$6F!#4|<6B!#F},6GQ!#5#8C!#5#M!to46F!#5#<!tM%S6H!#5&YCO4O3S6IO3S6!#AQ$!#5,&6!#UP&S6K!#509C!#50L!zn1!#F{7!|j$LO1S6M!z{&M!#F{9!sL%N!zn&N!zn&!sL-!#F{+!sQ%!$q\%6!$q\15x!#@[+T!uT9Q14Q!#6s$!#6A$!#5}$!#5a$!#5/$!#4k$!#4O$!#43$!#3o$!#3S$!~y%!~0%!}l%!}?%!|j%!{3%!yL;!#G<6BfCO5O4Q!x_/!x#%!wl$fB!#G<X!#9MC!{u$!$sv%6!$svDDO!#Fv?DO!#FvE!tA$!$sv%6!$svD!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$sv%6!$svGD!#9//!$sv]!tn6!#9%-!#71$!$sv%6!$svD!sV%!$sv%6TQ6!}\0!sY'6!#h:%6!%-04!#6W$!#8{IEO4S6UO3S6!$sv=!sK$WO2S6!$sv:6B!#8xRE!#8xH!tI$!$sv%6!$sv=6!$svDD!#8uM!tl46!$sv=6!$sv^D!#8r$!$sv26!$svAD!#8lN!$sn&!x2%\!yN$!$qW$S6]!zx1!#937!wK$^O1S6_!z4&_!#93:!sL$`!z{&`Q6XO!#93;!sQ$!$s~%6!$s~16!$s~?E!}$-6\Q6]!t10!#6a7!u9$!$sn%6!$snDE!#6a@E!#6aF!tA$!$sn%6!$snDE!#6a@E!#6a@E!#6a@E!#6a@E!#6aF!uF$!$sn%6!$snGE!#6a/!$sn]E!#6aAUO3S6!$8P%6!$snD!sV%!$sn%6f!zd2!#6a'!$sn%6!$sn46!$snNF!$AH@FO4S6gO!$AH:6!$skSF!#6XHF!$AH&6h!#6U=!$skWDfE!$AHO!u$46h!#6l=!$sk^E!#6l$i!#6l2i!$AH,D!#ClW!#6U%gQ1!%Nl0!#4<7GO4S6j!z>&j!#VF&6!&#D%!#4?6GO4O1S6!$>^'`!sH;m!|51b!tJ9n!{A&n!#Sl'!$>R'f!t$;!$>R'h!sH;q!sH'j!sH;r!sH'l!sH;s!sH'n!sH;t!uX1p!uX9!#SS%6u!uX+!$tP$!#4Z:G!#4Z/u!#VFD!%Ra'x!tw;!$>n0!$?`B!u+$yO3S6z!u1&z!#V]'!#J`-!#4z2!sY$!#]&%6|!#3n<!t-$}O2S6~!s{$7!#\`'!s~+6!s~37!#\^%71!#5Y3!#3X5GO4S72!#5pMHO4S73O3S74!u-=!sK$5O2S76!#WP,77Q!#5|/}!#5|RH!#5|H!tL$8!#6#$79!#6#<75!#WP,7:Q!#EY8G!#5kM!to479!#5k<!tM%S7;!#5nYGO4O3S7<O3S7!#]b$!#5q&7<!#WP&7>Q!#Eb8!{U$O!#5{F!{v0!#EA7!yZ$?O1S7!$7N%7@!#EA9!sL%A!{_%7AQ!{=%!sL-!#EA+!sQ%!$6+%7B!#EA072O!#EA=G!#?`36!&3s%6}!tg-!#7a$!#7E$!#7%$!#6O$!#63$!#5o$!#5S$!#57$!#4s$!#4A$!#3P$!#34$!~H%!}Q%!{I%!yb;!#<f6FfGO5O4Q!xu/!x=%!x&$fF!#:xX!#:5=HO!#GN?HO!#GNE!|q$!%F}%7C!#GNC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$-I%7D!#GNFH!#9r-7D!#GN\!tn6!#9l-!#6j$!$7]%7E!#GNC!sV%!&Gk%7FQ76!sV/!sY'7!%+f%74!#8s3!#68$!#8\IIO4S7GO3S7H!#8\<!sK$IO2S7J!#GW975!#8YRI!#8YH!tI$K!#8Y%L!#8Y=I!#W1CH!#8VM!tl47L!#8V=I!#GC]H!#8S$M!#GC17M!#W1@H!#8ML!#W/$!#G97!v|$NO2S7O!z+$NQ1\O2S7P!{51!#9'7!sb$QO1S7!#a8%7R!#9':!sL$S!{8&SQ7JO!#9';!sQ$!#_n%7T!#9'1K!#9'>I!}=47!%#i%7I!tg17OQ7P!s|+!#6_5I!#6_@I!#6_F!v=$U!tO&U!#6_CI!#6_@I!#6_@I!#6_@I!#6_@I!#6_F!uF$!#TK%7V!#6_FI!#6_/V!#6_\I!#6_AGO3S7!$B`%7W!#6_D!sV$X!yz&X!zM2!yS+H!sw&H!#6_4K!#6_MJ!#W/@JO4S7YO!#W/:7I!#6VRJ!#6VHJ!#W/&7!#f^=!tg$!#W/SHfI!#W/O!u$47!#fu=!ta4!#6jNI!#6j$!#fu27!#fu,fH!#C5W!#6>$!#6`5JO4Q1\O!$OM'!#3s4KO4O1S7\!{f'`!sH;!#g[1b!sN7S7!&6%%7^!#T1&7!&[-%!#3|6!t$&`!sH'h!sH;a!sH'j!sH;b!sH'l!sH;!$`8'n!sH;!$s{1p!uX9!#bQ%7e!uX+!$s{$!#46:K!#46/e!#VcC7!&\l%!#496!tw&h!tw1!#VcA!u+$iO3S7!&8n%7j!#Vc&7k!sp0!#4V0!sY$!%Qf%7l!#3J<!t-$mO2S7n!s{%!&]9'!s~+6!s~4!$Au%7p!#VcF!t0$q!#5LMLO4S7rO3S7s!u-=!sK$tO2S7u!#Vc-vQ!#5X/m!#5XRL!#5XH!tL$w!#5[%x!#5[=t!#Vc-!%xJ$E!y{9!#5GI!to47x!#5G=!tM$S7z!#5JYK!#5J${O3S7!%S5$!#5M'{!#Vc'}Q!#E<8!{U$O!#5UD!{t0!#D\7!yX$~O1S8!$kI%80!#D\:!sL$1!{]%81Q!{;%!sL-!#D\,!sQ$2!sQ&2!#D\1qO!#D\=K!#?:37m!{x&m!$LgIKO4S83!tK&3!#u4,!#7r$!#7V$!#6|$!#6`$!#6D$!#6$$!#5d$!#5H$!#4n$!#3}$!#3a$!~u%!}~%!{v%!z7;!#<o6JfK!#W8$!yJ-!xj%!xW$fJ!#;%X!#:@=LO!#G8ELO4S8!#Qm%84!#G8CLO!#G8?!sE0j!sEAl!sEAn!uFGp!uF95!uF&5!#G8FL!#:$-85!#G8\!tn6!#G8/rO3S86!ti&6!#G8D!sV$7!{1&7Q7u!sV/!|/+!&>$%7s!#G84w!#8jMMO4S88O3S89!#8j<!sK$:O2S8;!#GA:t!#8gRM!#8gH!tI$<!#8g$8=!#8g<8:!#VqCL!#8dM!tl48=!#8d<!tJ4!#8aNLO4O3S8>!#G,18>!#Vq@L!#8[J3!#3+9MO4O1S8?!zw1b!wG9!#hX%8!$y$&S8A!{v'f!t$;B!sH'h!sH;C!sH'j!sH;D!sH'l!sH;E!sH'n!sH;F!uX1p!uX9G!uX&G!uX+H!s[$!#3D:M!#3D/G!#FFC8I!tw'x!tw;!$a10!#3J/!}X%!%Up%8!%Up&S8L!sY0!#3M/!sY%M!#3M%MQ8;!sY%N!sY'!s\'8!%gg%8!%gg4!}/%!#3PINO4S8OO3S8P!#3P<!sK$QO2S8R!#E<,8SQ!#3S-8:!#3SRN!#3SH!tL$T!#3S%U!#3S=Q!#E<,8VQ!#3V8M!#3VM!to48U!#3V=!tM$S8W!#3YYM!#3Y$XO3S8!$tY$!#3\'X!#E<&8Z!#3_9M!#3_F!zh1!#E:7!|d$[O1S8!%Oi%8\!#E:9!sL%!$u4%8]!zh&!sL-!#E:+!sQ%!%NG%8^!#E:08<!#E:>M!#=<38:!tg&:!#E:I!uI$_!tK&_!$;HC!t@+!#6c$!#61$!#5m$!#5Q$!#55$!#4q$!#4U$!#3{$!#32$!~n%!~A%!}l%!|5%!zN;!#ES6LfMO5O4Q!ya/!y%%!xn$fL!#ESW!#9'D!|w$!$g~%8`!#E4CNO!#E4?!sE0j!sEAl!sEAn!sE>!#8q=!uF$!$qB%8a!#E4FN!#8n/a!#E4\!tn6!#8h/OO3S8b!ti&b!#E4C!sV%c!{'&cQ8R!sV/!|%+!%+S%8P!#8b4T!#8bMOO4S8dO3S8e!#8b<!sK$fO2S8g!#E498Q!#8_RO!#8_H!tI$h!#8_%!&2H=8f!#E4CN!#8\M!tl48!&21=!tJ4!#8YNN!#8Y$!&2128j!#E4@N!#8SH!$lz,!~c6!v{$!%TO%8!%TO'8!%TO=O!#A?$!%TO=!sH&!%TO=!sH&!%TO=!sH&!%TO=!sH&!%TOC!uX$!$w6%8!%TO'8!%TO@O!~x0!%TOD8!%TO=!tw&!%TO=!}4%!$q_%8v!#Dh'w!sY0!#3%0!sY$x!#3%%xQ8g!sY%!'?K'!#3+'!#f{%8e!#3+4h!#3+MPO4S8zO3S8{!#3+<!sK$|O2S8}!#Dh-~Q!#3//f!#3/RP!#3/HPO4S90!#3/$91!#3/=|!#Dh,9!#4t$E!xq9!#32I!to491!#32=!tM$S9!#35ZOO4O3S9!s'$!$t_$!#38&94!#Dh&96!#3;9O!#3;D!zf1!#Df7OO4S97O1S9!$tv%98!#Df9!sL%9!zf%99!zf&!sL-!#Df+!sQ%:!sQ&:!#Df1h!#Df>O!#Df4f!{]&f!#DfI!uI$;!tK&;!#DfCO!#@?-`!sE=!#6H$!#6+$!#5h$!#5L$!#50$!#4l$!#4:$!#3I$!#3,$!~X%!~'%!|L%!ze;!#E#6NfOO5O4Q!yx/!y@%!y,$fN!#E#X!#8b=PO!#DJ?!sE0j!sEAl!sEAn!sE>!#8S=!~y$!$zn%9<!#DJFP!#8P-9<!#DJ\!tn6!#8J/zO3S9!&qx%9=!#DJD!sV$!$|V%9>Q8}!sV/!{e+{!{e&{!#8D3!#5x$!#8DIQO4S9?O3S9@!#8D<!sK$AO2S9B!#DJ:|!#8ARQ!#8AH!tI$C!#8A%D!#8A<9A!#DJCP!#8>M!tl49D!#8><!tJ4!#8;NP!#8;$E!#DJ19E!#DJ@P!#85F!&_>'b!vv9FO2S9G!zV$F!|A$S9H!{/1!#8k7!sb$IO1S9!&7#%9J!#8k:!sL$K!{2&KQ9BO!#8k;!sQ$!%SY%9L!#8k09C!#8k>Q!}749!$s\%9A!#8kI!uI$!#`5%9M!#8kCQ!#8k@!t_/9GQ9H!sr,f!srAh!sEAj!sEAl!sEAn!vXF!#6Y5!v:$!&&4%9N!#6YFQ!#6Y/N!#6Y\Q!#6Y@!#4g$!&2s%9O!#6YC!sV%!%$/%9P!zM2!yS+!#k-%9@!#6Y4C!#6YMR!$:E@RO4S9QO!$:E:9A!#6PRR!#6PHR!$:E&9!&<M=9Q!$:EVPfQ!$:EO!u$49!&<d=!ta4!#6dNQ!#6d$!&<d29!&<d,fP!#AlW!#6>$!#6`5RO!#}g$!#r[&!~X5SO4O1S9!%_9'h!sH;!%_9'j!sH;VQ!~a<!sH&WQ!~d<!sH&XQ!~gBSO4S9!'V'%9!'V'&S9!%^d$!~j;S!~j0!'V-CS9[Q!~m<!tw&!%_J0!$8yB!u+$]O3S9!$=^%9^!#T-&9!&sD0!#320!sY$!$~@%9!%_#=!t-$aO2S9b!s{%cQ!#3W1!#3//!s~%!$yu%9d!$8yF!t0$e!#4$MTO4S9fO3S9g!u-=!sK$hO2S9i!#Ty,9jQ!#44/!%O-ST!#44H!tL$k!#47%l!#47=h!#Ty-mQ!#Ca8S!#3{M!to49l!#3{=!tM$S9n!#3~YS!#3~$oO3S9!#^%$!#4%'o!#Ty'qQ!#Cj8S!#CjB!{n1!#C27!yR$rO1S9!$-%%9s!#C2:!sL$t!{W&tQ9bO!#C2;!sQ$u!sQ&u!#C21eO!#C2=S!#C24!#l@%9!%^\J!uI$!'HY%9v!#C2CS!#C2@!t_5!#7r5!tA$!&5_%9w!#A9,!#7c$!#7G$!#7'$!#6g$!#6K$!#5q$!#5$$!#4d$!#3x$!#3%$!|y%!{:;!#<N6RfS!#UN$!zM-!ym%!yZ$fR!#:`X!#9w=T!#ET@T!#ET@T!#ET@T!#ETFTO4S9x!wA&x!#ETFT!#9h/x!#ET\T!#ETAfO3S9y!ti&y!#ETD!sV$z!zw&zQ9i!sV/!{u+g!sw&g!#ET4k!#8RMUO4S9{O3S9!$|:=!sK$}O2S9~!#E]:h!#8ORU!#8OHUO4S:!#fJ%:!#fJ=9}!#U/CT!#8LM!tl4:!#fG=!tJ4!#8INTO4O3S:2!#EI1:2!#U/@T!#8CD3!}c:UO4O1S:!{8+j!sH;4Q!}i<!sH&!%]~'n!sH;6Q!}oB!xO$!++l%:7!#D\&:!&><$!}r;U!}r/:7!#D\C:9Q!}u<!tw&:Q!}x={O3S:!&>A%:!&e0&S:<Q!}{=!sY$!&={%:=Q9!%,[$:!'SV'!}~+!&FB%9!&FB4:!#`/NVO4S:?O3S:!#`/=!sK$AO2S:!#`/,S:CQ!~%0!%,2SV!~%I!tL$D!~%&E!~%=:!#^f,S:!'TV$E!xq9!~+J!to4:E!~+=!tM%S:G!~/ZU!~/%HO3S:!$>F$!~2+H!#CR&:J!~5:U!~5A!zb1!#CP7!|^$KO1S:L!zo&L!#CP9!sL%!#]d%:M!zb&!sL-!#CP+!sQ%!%]{%:N!#CP0:0!#CP>U!#CP4!%,$%9}!#CPI!uI$!%^u%:O!#CPCU!#CP@U!#CPF!tA$!$/~%:P!$5&C!sz+!#6T$!#68$!#5t$!#5X$!#4~$!#45$!#3q$!#3D$!~o%!}8%!{Q;!#Ci6TfUO5O4Q!zd/!z+%!yq$fT!#CiW!#8b>V!#CJ@V!#CJ@V!#CJFVO4S:!%_K%:Q!#CJFV!#8V/Q!#CJ\V!#CJ@!#6X$!$|\%:R!#CJC!sV%!$|f%:SQ:!#ax7:!#ax%:!#ax4!#5~$!#8JIWO4S:TO3S:U!#8J<!sK$VO2S:W!#CJ9:!#b%SW!#8GH!tI$X!#8G%Y!#8G=V!#CJCV!#8DM!tl4:Y!#8D=V!#CJ]V!#8A$Z!#CJ2Z!#CJ@V!#8;B3!}B:W!#@A$!#^A'l!sH;!$ao'n!sH;!$u11p!x'9!#^Q%:!$u1':!#^Q$!}N;W!}N0^!#B~D!$u^'x!tw;!+R'/!}T2!{b$!$AM%:!$AM&S:cQ!}W=!sY$d!}W&dQ:W!sY%eQ!}Z3!%+w%:U!}Z5X!}ZNXO4S:fO3S:!#_R=!sK$hO2S:!#_R-:!#_R0:V!}]SX!}]I!tL$!#_R%:!#_R=:!#_R-:!#_R:W!}`N!to4:!#_R=!tM%S:!#_RZW!}c%oO3S:!#_R0:!#_R':!#_R:W!}i?!z`1!#B|7!|\$rO1S:!#_N%:!#_N:!sL%!#_N%:t!z`&!sL-!#B|,!sQ$!#_N%:!#_N1:X!#B|>W!#;>3:!%30%:V!#B|I!uI$!#_N%:!#_NDW!#B|@W!#B|F!tA$!#_N%:w!#B|C!tA0h!sE=!#6O$!#63$!#5o$!#5=$!#4L$!#40$!#3[$!#3-$!}O%:!#`$MVfW!#C=$!z{-!zC%!z0$fV!#C=X!#8W=X!#Bv@X!#BvF!~w$!#_B%:!#_BGX!#8N/!#_B]X!#BvAfO3S:!#_B%:!#_BD!sV%!#_B%:zQ:!#_B7:!#_B%:!#_B4:!#_BNYO4S:{O3S:!#_B=!sK$}O2S:!#_B::!#_BSY!#8?HYO4S;!#_B%;!#_B=:!#_BDX!#8<M!tl4;!#_B=:!#_B^XO4O3S;!#_B2;2!#Bv@X!#83@3!|y:YO4O1S;3!||=!sH&4!}#C!w_$!$z~%;!$z~&S;6!}&@Y!}&/;5!#BRC;7!},=!tw&8!}0>{O3S;!$md%;!$md&S;:!}3>!sY$!$GA%;;Q:!#^R$;<!}64!#^R%:!#^R4;!#^RNZO4S;=O3S;>!}6=!sK$?O2S;@!#BR,;A!}91!#^RSZ!}9I!tL$!+fr%;!+fr=;?!#BR,;!+`~9!xq%!}<J!to4;!+fh=!tM%S;E!}?ZY!}?%FO3S;G!}B1F!#BR&;H!}E:Y!}E=!z^1!#BP7!|Z$IO1S;!$?+%;!$?+:!sL%!$?+%;K!z^&!sL-!#BP+!sQ%!$?+%;!$?+1;!#^N?Y!#BP4!#^N%:!#^NJ!uI$!#`F%;!$?+DY!#BP@Y!#BPF!tA$!$=3%;N!#BPCY!#BP@!sE0j!sE=!#6J$!#6-$!#5T$!#4c$!#4G$!#3r$!#3E$!}f%!|#;!#Bi6XfYO5O4Q!{:/!zZ%!zG$fX!#BiW!#8L>Z!#BJF!~o$!$?Q%;O!#BJFZ!#8F/O!#BJ\Z!#BJ@!#6H$!#dB%;P!#BJC!sV%Q!ze&QQ;@!sV/!sY';>!sw&>!#8:4!+dXN[O4S;RO3S;S!#8:<!sK$TO2S;U!#BJ9;?!#87R[!#87H!tI$V!#87%W!#87=T!#BJCZ!#84M!tl4;W!#84=T!#BJ]Z!#81$X!#BJ2X!#BJ@Z!#8'>3!|X:[!#@,$Y!|[C!w;$!+lJ%;Z!#A~'[!|^@[!|^0Z!#A~D\!|a=!tw&]!|d>!zr$!#_F%;!$>q';!$>q=!sY%!$>q%;`Q;U!sY%a!|j4!&G+%;S!|j5V!|jN\O4S;bO3S;c!|j=!sK$dO2S;e!#A~-f!|m1T!|mS\!|mI!tL$g!|m&!&6_=;d!#A~-i!|p:[!|pN!to4;!&6K=!tM%S;j!|sZ[!|s%kO3S;l!|v1k!#A~'m!|y:[!|y;!z\1!#A|7!|X$nO1S;o!yj&o!#A|:!sL$p!z\&p!z\&!sL-!#A|,!sQ$q!sQ&q!#A|1V!#A|>[!#:J3;T!tg&T!#A|I!uI$!+`I%;r!#A|C[!#A|@[!#A|F!tA$!#a/%;s!#A|C[!#A|@[!#A|@!sE0l!sE=!#6E$!#5k$!#4z$!#4^$!#41$!#3\$!}}%!|>;!#B=6Zf[!#B=$!{Q-!zq%!z^$fZ!#B=X!#8AC!~g$t!w%&t!#AvF\!#8>/t!#Av\\!#AvAbO3S;!&;n%;u!#AvD!sV$!#e/%;vQ;e!sV/!{]+!&L`%;c!#824g!#82M]O4S;wO3S;x!#82<!sK$yO2S;z!#Av:d!#8/R]!#8/H!tI${!#8/%|!#8/=y!#AvC\!#8+M!tl4;|!#8+=y!#Av]\!#8%$}!#Av2}!#Av@\!#7{<3!|7@!vo$!'F/%;!+5T'<0!|:@]!|:0!+5TD<1!|==]O4O1S<2!|@>wO3S<3!tr%<3!#AR&<4!|C>!sY$5!|C%<5Q;!'[T$<6!|F4!#iF%;x!|F5{!|FN^O4S<7O3S<8!|F=!sK$9O2S<:!#AR,<;!|I1y!|IS^!|II!tL$!%Xd%<!%Xd=<9!#AR,<>!|L:]!|LN!to4<!%Xg=!tM%S<?!|OZ]!|O$<@O3S<A!|R0<@!#AR&<B!|U:]!|U9!zZ1!#AP7]O4S<CO1S<!&9z%<D!#AP9!sL%E!zZ&E!zZ&!sL-!#AP+!sQ%!&8X%<F!#AP1{!#AP>]!#AP4!#p-%;y!#API!uI$!+6m%<G!#APC]!#AP@]!#APF!tA$!&'>%<H!#APC]!#AP@]!#AP@]!#AP@!sE0n!sE=!#6&$!#59$!#4u$!#4H$!#3s$!~<%!|U;!#Ai6\f]O5O4Q!{h/!{0%!zu$f\!#AiW!#7xA^!#7x-!#8u5!sF$!#AHZ^!#AH@!#66$!&7Q%<I!#AHC!sV%J!zW&JQ<:!sV/!sY'<!%8Y%<8!#8$3<!%]9N_O4S<KO3S<L!#8$<!sK$MO2S<N!#AH9<9!#7}R_!#7}H!tI$O!#7}%P!#7}=M!#AHC^!#7zM!tl4<P!#7z=M!#AH]^!#7w$Q!#AH1<Q!#AH@^!#7q:!%,}'p!vj9RO2S<S!yQ$!&zp$S<T!z{1!#8O7!sb$UO1S<!$/`%<V!#8O:!sL$!,Op%<WQ<NO!#8O;!sQ$!&:H%<X!#8O0<O!#8O>_!}'4<!',Z%<M!#8OI!uI$!+5q%<Y!#8OC_!#8O@_!#8OF!tA$!#`9%<Z!#8OC_!#8O@_!#8O@_!#8O@_!#8O@!uF/<SQ<T!tw&!#6a:_!#6a-<!'%0]_!#6MAKO3S<!'[2%<[!#6MD!sV$\!xU&\!zM2!yS+!$U]%<L!#6M4O!#6MM`!%,}@`O4S<]O!%,}:<M!#6DR`!#6DH`!%,}&<^!#6A=]!#6AB!#=f6^f_!%,}O!u$4<^!#6X=]!#6X]_!#6X$_!#6X2_!#6X+f^!#?TXSQ1;!#6`6`O!%,},!|8;a!#?sAaO4S<`!#Q+Da!|R=aO4O1S<b!|U=!zz6!tF$cO3S<!%&/%<!%&/&S<e!|o>!sY$!&{>%<f!{c=!t-$gO2S<h!s{%i!}<3!|l0!s~%!&?8%<j!}N4!{M6!t0$!$9rNbO4S<lO3S<m!u-=!sK$nO2S<o!#R6-p!}q1g!}qSb!}qI!tL$q!}t&r!}t>!,Jg,S<s!}w9!z:%!}`J!to4<r!}`>!tM$S<t!}cZa!}c%uO3S<v!}f1u!#R6'w!#AC9a!#AC6!{b1!#@c7!yF$xO1S<!#PK%<y!#@c:!sL$!$AI%<zQ!{%%!sL-!#@c,!sQ${!sQ&{!#@c1kO!#@c=a!#@c4!$BC%<g!#@cI!uI$!&w_%<|!#@cCa!#@c@a!#@cF!tA$!$1T%<}!#@cCa!#@c@a!#@c@a!#@c@a!#@c@!w#6!%w9%<!%w9-!#6Y$!#6=$!#5Q$!#4Z$!~R%!|k;!#;d6`fa!#RL$!{~-!{F%!{3$f`!#9vX!#8I=b!#AuAlO3S<!#d@%<~!#AuDlO3S=0!yg%=0Q<o!sV/!vd+!&E2%<m!#Au4!&MmNcO4S=1O3S=2!#76<!sK$3O2S=4!#A~:n!#73Rc!#73H!tI$5!#73$=6!#73<=3!#QDCb!#70M!tl4=6!#70<!tJ4!#7,NbO4O3S=7!#Aj1=7!#QD@b!#7#83!zb:cO4O1S=!$G_=!xs%!$G_%=!$G_'=!$G_=!sY%!$G_%=;Q=!vR$S=!$G_3=2!s}&2!zk4!xJ%!zkJdO4S==O3S=!$G_=!sK$?O2S=!$G_-=!$G_0=3!znSd!znI!tL$!$G_%=!$G_==!$G_-=!$G_:c!zqN!to4=!$G_=!tM%S=!$G_Zc!zt%FO3S=!$G_0=!$G_'=!$G_:c!zz5!zV1!#>y7!~h$IO1S=!$GW%=!$GW:!sL%!$GW%=K!zV&!sL-!#>y+!sQ%!$GW%=!$GW1=5O!#>y=c!#8E3=!#sY%=3!#>yI!uI$!$GW%=!$GWDc!#>y@c!#>yF!tA$!$GW%=!$GWDc!#>y@c!#>y@c!#>y@c!#>y@!uF6p!uF9!$En%=!$EnGc!#Os-=!$EnG!#66$!#5a$!#54$!#3U$=!$INMbfcO5O4Q!}%/!|I%!|6$fb!#?~W!#7x?=O3S=!$G?%=!$G?D!sV%!$G?%=QQ=!$G?7=!$G?%=!$G?4=!$G?NeO4S=RO3S=!$G?=!sK$TO2S=!$G?:=!$G?Se!#7oH!tI$!$G?%=!$G?==!$G?Dd!#7lM!tl4=!$G?==!$G?^d!#7i$!$G?2=!$G?Ad!#7c63!zA;!xO$!%^r%=Y!#?;'Z!zD>!sY$!-47%=[Q=!$Dt$=\!zG4!$Dt%=!$Dt4=!$DtNfO4S=]O3S=^!zG=!sK$_O2S=`!#?;-a!zJ1!$DtSf!zJI!tL$b!zJ&c!zJ>!+m<,S=d!zM:e!zMN!to4=c!zM>!tM$S=e!zPZe!zP%fO3S=g!zS1f!#?;'h!zV:e!zV3!yC0!#?98!~B$iO1S=!#^3%=j!#?9:!sL$k!zT&k!zT&!sL-!#?9,!sQ$!&vc%=l!#?91!$Dl?e!#?94!$Dl%=!$DlJ!uI$!+?Y%=m!#?9Ce!#?9@e!#?9F!tA$!'VH%=n!#?9Ce!#?9@e!#?9@e!#?9@e!#?9@e!#?9F!uF$!$Jm%=o!#?9Fe!#?9/o!#q@\!tn+!#5x$!#5K$!#3l$!~,;!#?R6dfe!#?R$!}@-!|`%!|M$fd!#?RX!#7\>]O3S=!$Mt%=pQ=`O!zk-!{4+!$VN%=^!#7Y4!+o?NgO4S=qO3S=!--Y=!sK$sO2S=t!#>z:_!#7VRg!#7VH!tI$u!#7V%v!#7V=s!#>zCf!#7SM!tl4=v!#7S=s!#>z]f!#7P$w!#>z2w!#>z@f!#7J4!$%s'!#>u/!xJ$xO2S=y!yF$!$AC$S=!-2G0!#7{8!wC${O1S=!$wU%=|!#7{:!sL$}!zs&}Q=tO!#7{;!sQ$~!sQ&~!#7{1u!#7{>g!#7{4!$Sq%=s!#7{IgO4S>!#aH%>0!#7{Cg!#7{@g!#7{F!tA$!'a,%>1!#7{Cg!#7{@g!#7{@g!#7{@g!#7{@g!#7{F!uF$2!uF&2!#7{Fg!#7{->2!#7{\!tn/=yQ=z!zH2!#6G0qO3S>!'+2%>3!zR2!yX+!&T^%=r!#6G4u!#6GMhO4S>!$%v?!sH$5O!$%v:=!-2~Sh!#6AHh!$%v&>!#fs=>5!$%vVffg!$%vO!u$4>!#g2=!ta4!#6UNgO4O3S>!#g22>!#g2,ff!#=RXyQ1;!#6c0!xf$2!~A$3!zK:!yH6iO4S>8O3S>!&Qj%>!'&Q=!sS$:O2S>!&w^$>!#g@3!z_0!s~%!&Ia%>=!$#fF!t0$>!{XNj!w%%?!u'=jO4S>@O!{X-S>!#gc0>!&x%Sj!{[I!tI$!#gc%>!#gc=!tm$!#ON&>!#gc:i!{JN!to4>!#gc=!tM%S>!#gcZi!wJ%FO3S>!#gc0>!#gc'>!#gc:i!#?&0!yd0!#>O8!y:$IO1S>!#g_%>!#g_:!sL%!#g_%>KQ>!&wk<!sQ%!#g_%>!#g_1>>O!#>O=i!#:N3>!&wk%>!&wkJ!uI$!#g_%>!#g_Di!#>O@i!#>OF!tA$!#g_%>!#g_Di!#>O@i!#>O@i!#>O@i!#>O@i!#>OF!uF$!#g_%>!#g_Gi!#>O/!%-O]!tn6!#7?/8O3S>!#f6%>!#f6-!#6>$!#4<$>!#hJMhfiO5O4Q!}h/!}0%!|u$fh!#9JW!#7t4>!,2C%>?!#7b3>!#gBNkO4S>QO3S>R!#7N<!sK$SO2S>T!#@'9>@!#7NRk!#7NH!tI$U!#7N%V!#7N=S!#OFCj!#7KM!tl4>V!#7K=S!#?o]!#;l%W!#?o2W!#OF@j!#7B2!#OD&!#?</!xH%XO2S>YQ15Q>XQ>TO2S>!+~n1!#7s7!wA$[O1S>!'0`%>!'0`:!sL%!'0`%>]!t2$O!#7s9!sQ$!'0`%>!'0`1>U!#7s>k!#7s4!#hf%>S!#7sI!uI$!'0`%>!'0`Dk!#7s@k!#7sF!tA$!$6F%>!'-YDk!#7s@k!#7s@k!#7s@k!#7s@k!#7sF!uF$!&A?%>!'-YGk!#7s/!'-Y]k!#7sA!{S$!%l2%>!'-Y1>YQ>Z!y7,!yX+!%w7%>R!#6E4U!#6EMlO4S>c!#OD>!sH$dO2S>e!#6B:S!#6BRl!#6BHl!#OG'f!#6?=d!#OGVjfk!#OGO!u$4>f!#6V=d!#6V]k!#6V$g!#6V2g!#OG,j!#<{XY!y$$!#6f/cO3Q>eO!#OG'!yv'!yNCmO4S>hO3S>i!zG&i!#NJF!s]$j!z^Nn!$Yq@nO4S>kO!#NG/l!z[0!s[6!tS$!'ewSn!zrIn!zr+n!zr>k!#N[-o!zu9fm!z^N!tl4>n!z^>!tM$S>p!zaZm!za%qO3S>r!zd1q!#N['s!#>?9m!#>?-!z20!#=d8!wt$tO1S>!%3F%>u!#=d:!sL$!%3<%>v!yL&>mO2S>!+mp<!s\%!'1|%>x!#=o1jO!#=o=m!#=o4!$GY%>!'eeJ!uT$!,`[%>y!#=oCm!#=o@m!#=oF!tA$!+Io%>z!#=oCm!#=o@m!#=o@m!#=o@m!#=o@m!#=oF!uF$!&}B%>{!#=oFm!#=o/{!#=o\m!#=oAhO3S>!#my%>|!$5tC!sV%!#n'%>}Q!zt,!#5'$!#30:!#;#6lfm!#O6$!~C-!}c%!}P$fl!#99X!#6[0>k!#6DRo!#6DHoO4S>~!#6G$?0!#6G<!#8+5oO4S?1!#MkCn!#6[M!u'4?0!#6[<!tJ4!#6XNnO4O3S?!%ql2?2!#Mk@n!#6R0!#f&-!#<NA!vL$3O3S?!'oJ%?!-Gy'?5!xW-~!#=JMp!#=J@pO4S?6O!#=J'S?!,0}1!#8U7!tw$8O1S?!$PN%?9!#8U9!sL%!':b%?:!tW&?1O2S?!#`;<!s\%!,hT%?<!#8U1~!#8U>o!~d4?!#ul%?1!#8UI!uT$!&RQ%?=!#8UCo!#8U@o!#8UF!tA$!$BG%?>!#8UCo!#8U@o!#8U@o!#8U@o!#8U@o!#8UF!uF$!#\K%??!#8UFo!#8U-??!#8U\o!#8U@!|n%!&F/%?@!#8UC!sV%!+Vm%?AQ!zt0?5Q?7!s4%!}T+?1!#7,Rp!#7,H!}a$!#n'%?!#n'=!~,$!#NBSnfo!#NBO!u'4?!#n?=!ta4!#7,No!#7,$D!#7,2D!#NB,n!#</W!#6S-?!#cvNqO4S?EO3S?F!#6Y<!sK$GO2S?H!#6\&Q13!t@-G!y?Sr!y?Ir!#Ld&?I!#=COrO4S?J!#L{,?K!yV9fq!y?N!u'4?I!y?>!tM$S?L!yBZq!yB%MO3S?!/di0?!/di'?O!#=O9q!#=O+!#3F0!#;J7!xM$PO1S?!&U@%?Q!#;J:!sL$R!#3I%RQ?HO!#;?;!sQ$!&Sv%?S!#;?0!xY6!tS$T!#;V>q!#;V4!'y+%?G!#;VI!t3$!/cf%?U!#;VCq!#;V@q!#;VF!tA$!%:e%?V!#;VCq!#;V@q!#;V@q!#;V@q!#;V@q!#;VF!uF$!+P-%?W!#;VFq!#;V/W!#;V\q!#;VAEO3S?!-Kk%?X!#;VD!sV$!%=&%?Y!{32!yz+!-_1%?F!#\w3?!'kQNr!#F<,!~z$!#c{/!#4N:!#:~6pfqO5O4Q!#3a-!#3%$!~n$fp!#98X!#5x:r!#5xMs!#7}HsO4S?ZQ29O2!#6?<!#7}5!s^$[!#<o]!wK$S?\!#<o2\!#Lv@r!#6M-!#s_'!x_B!t{$]O3S?^O2S?_!y[$!$J\$S?`!{,1!#7=7!sg$aO1S?!#l2%?b!#7=:!sL$!'s[%?!%yH&?[O2S?dO!#7H;!s\$e!s\&e!#7H0?Z!#71>s!#714!%A[%?[!#71I!uT$!%7o%?f!#71Cs!#71@s!#71F!tA$!%/J%?g!#71Cs!#71@s!#71@s!#71@s!#71@s!#71F!uF$h!uF&h!#71Fs!#71/h!#71\s!#71A!{^$!#l1%?i!#71D!sV$!,2m%?jQ!zt14Q?_Q?`!#6y/Z!#6yMt!~T%k!#F_<tO4S?lO!$DY:?[!#F^Rt!#5_Ht!#F^'m!#Lt=l!#LtVrfs!#LtO!u$4?m!#F[=l!#7']s!wU%n!#7'2n!#Lt,r!#:bX!#6c$k!$DJ'!#:m5u!v2Nv!x4Iv!x4+o!#:mOvO4S?p!#JE$q!#Ko&r!vnTu!vn%sO3S?t!vq1s!#JH'u!#:y9u!#:y&!~'1!#:/7uO4S?vO1S?!&`w%?w!#:/:!sL$!#oc%?!%{E=!sy$yO2S?!%l$<!ss%!%@r%?{!#JhC!sz$|!#:]>u!#:]4!%Br%?!%l?J!t3$!#jq%?}!#:]Cu!#:]@u!#:]F!tA$!%<;%?~!#:]Cu!#:]@u!#:]@u!#:]@u!#:]@u!#:]FuO4S@!~N$;Q@0!#:]Fu!#:]-@0!#:]\u!#:]@!#9:5!t{$1O3S@2!u$&2!#:tC!sV%!$X_%@3Q!{J1!sY+6!sY4!#jR%@!,,e4?|!#;>Mv!#K9-pO!#:|;!%{lS!#5n3?!/u^=!#58$!#:]Rtfu!#LS$q!#LS,t!s+$uQ12ft!#8oX!#6\T!vc$S@5!#:L1@5!#JQ@v!#6V+3!t?Qw!t?%6O3S@7!tB16!#7u&@8!tE:w!tE%!{A1!#7s7wO4S@9O1S@!$O$%@:!#7s9!sL%!%@z%@!/8l=!sy$<O2S@!0>6<!ss%!'{&%@>!#7sC!sz$?!#7s>w!~&4@!'~L%@!/0dJ!t3$@!tb&@!#7sCw!#7s@w!#7sF!tA$!'tZ%@A!#7sCw!#7s@w!#7s@w!#7s@w!#7s@w!#7sF!uF$B!uF&B!#7sFw!#7s/B!#7s\w!#7sS!t{$CO3S@!&,7%@D!#7sD!sV$!&,A%@EQ@!0>d86!sY4!#\-%@!#\-4@!/15Nx!#{D@xO4S@GO!#82:@!/1+Sx!#FzHx!#Fz&@!-Vt=!tg$!#8QSvfw!#L0O!u$4@!-W3=!ta3!#6i$@8Q12fv!#9RW!#7S1!#89F!xB$!#9>@x!#7w&3!t%Qy!#9<$!-&C'@!'Ke:y!|L5!#8~7yO4S@KO1S@!%tl%@!'KK:!sL%!$`q%@M!zr=!sy$NO2S@OO!#8~;!ss$!'}O%@P!#8~C!sz$!/2{?!ug5@!$aR%@N!#8~I!t3$!#ol%@R!#8~Cy!#8~@y!#8~F!tA$!$TM%@S!#8~Cy!#8~@y!#8~@y!#8~@y!#8~@y!#8~F!uF$!%80%@T!#8~Fy!#8~/T!#8~\y!#8~S!t{$UO3S@!#r#%@V!#8~D!sV$!&,p%@WQ!{J1!#8~8!sY$!#o#%@X!#8~4!/3LNz!#8~@zO4S@!,@y<@N!#8~Rz!#8~Hz!#8~'!,@y=@!,@yWxfy!#8~O!u$4@!,@y=@!,@y:@!-ha%@JQ12fx!#91X!#7C:zO4O1g012;S@[!zn-!#7H7{O4S@\O1S@]O2S@^!y\$]Q1CO2S@!/tj0!#7N$!sR$`O2S@a!zc$!+$y=!t&$bO2S@cO2S@dO2S@!%}=-!#7W,!s|$fO2S@g!s|$fQ1MO2S@hO2S@!/2V'Q!t19jO1S@!,_T'T!sK7O1S@l!uB0!tg%m!uf$!#p1$S@nO2S@!0r|-!#7o7!tB$pO2S@q!tz$pQ1\O2S@rO2S@!,q>'^!tU;!+Zx'`!sH;!+Zx1b!tP9vO2S@w!u6$vQ1!v{$xO2S@!/f6'f!t-;!/f6'h!sH;!/f6'j!sH;!/f6'l!sH;!-N\'n!sH;~!u^1p!u^8A0O2SA1Q1;QA!#[6$SA2O2SA!#7S$!#8G:{!#8G-A!#[<CSA4!t}'x!t}:A!/el0!#8MB!u2$6O3SA7O2SA8!u7$!0u+$SA9O2SA!%m@=!s_%;O2SA<Q15QA;Q!|R$A=O2SA!'mS3!#7}/!sb%?O2SA@!tC$!$tK$SAAO2SAB!#7U,!$]R&SAC!#8kF|!#8k@|O4SADO!wb$!$vv%SAFO2SA!-D9$!tE+b!#8t%SAH!#8wK|!#8wH|!#8w&A!$7a=!ts$3SA!0;k%SA!$%}Mzf{O5O4SAL!#9$K!u14A!$7g=!tj'M!tj'!0q>$!#[QN{O4O3SAOO3SA!,a<$!#Iy&AO!#IO&AQQ12fzO!y-$RO2SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbO2SA!zl$!}c$eO2SAfO2SAgO2SAhO2Q@[Q@^Q@_fuftO4!s5$eQAh!s/$aQ@dfqfp!s>&iQAg!s/$gQ@hfmfl!s>&kQAffk!s1$lQAefi!s1$oQAd!s/$mQ@nfefd!sT&sQAc!s/$qQ@rfaf`!s>&tQAbf_!s1$uQAaf]!s1$yQA`!s/$wQ@xfYfX!sT&zQA_fW!s1${QA^fU!s1$|QA]fS!s1$}QA\fQ!s1$~QA[fOQ@[QA3QAZ!s/$1QA2fKfJ!su%A4QAYfI!s1$5QAXfG!s1$:QA!t1$A8QA9fCfB!sT&>QAV!s/$<QA=f?f>!s>&GQA!tV$ABQAF!s/$@QAAf7f6O4QACf;f0O1QAEf0i213H37pB2121i223H35pB0122!sq&KQATQAHf:!sY%Jf0!sR%!sK%!sI$NQASQALf6!sI%M!sI6PQARf3!s1$!y|'f1fxO4!s$Si233H36!t%$3i243H34!s3$4f0O!u0&i253H32!s3$5!s=+4i263H28!s3$6f2O5i273H33!s7$7i283H30!s3$8f3!s[&5i293H2!t1%9!s[%:3H3!uR%:!sr&1!sT&8!sM/;3H29!s7$;i2<3H2!u'%<!sT+6!sT/=3H27!s7$=i2>3H2!sJ%>!sT+<!sT&!uE'>i2?3H2!u\%?!s=+9i2@3H2!u>%@!t&%A3H2!u\%Ai2B3H!w`&B!t&+?!sT&!sk'Bi2C3H1!u4%C!s=+@i2D3H1!u\%D!s=+Ci2E3H1!u4%E!s=+Di2F3H1!s3%F!s=+Ei2G3H1!t^%G!to%H3H1!v+%Hi2I3H1!w6%I!to+F!sT&!sk'Ii2J3H1!u>%J!s=+Gi2K2H!tW%K!t%%L3H1!vB%Li2M2H!uJ%M!t$+J!sS/N3H1!vX%Ni2O2H!u`%O!sS+M!sS&!t>'Oi2P2H!s2%P!s<+Ki2Q2H!sn%Q!t#%R2H!uV%Ri2S2H!us%S!s~+P!sR/T2H!uu%Ti2U2H!uZ%U!sR+S!sR/V2H!uS%Vi2W1H!s1$W!sQ+U!sQ&1O!#@41!#Ik6Q2RO4SAiO1SA!%fG%A!%fG:!sL%!%fG%A!$/4<!sz&lO2SAmO!#Z7:!st%!-}M%An!#Z7B!s{&o!#Z8=!sI$!#TH1A!/#O%Al!#Z9H!t5&!%_t%Ap!#Z:B!tB/!#I>6!tb7!#I<4!tD&!-y'%Aq!#Z=B!tD2h!sFBj!sFBl!sFBn!uLHp!uL:!%Sv%Ar!#ZCE!sY$!#H{,r!#ZD[!tq8!#Hv@!t~&sO3SA!',E%At!#ZFC!sV%!'k0%AuQ!{Y1!#He8!sY$!,&r%Av!#ZF3Ao!#ZFL!#Ep63f4O5SAw!#Hs?QAwO4SAxO!#Za:Al!#ZaQ!sx$!#HiE!sN$!#Hj%!-|6=!ti$!#Y$-S!#H6J!tW6A!-{{=!t74!#H1M!y}%3SA!-{|2A!-{|@!z]&O2!s$SeQ!1V=4!ss$ei2X2HvpB012X!#8a$i2Y1!s7%Yi2Z1g!s1$Zo").
Qed.

(** 1.4: the write-out test [flush != Z_FINISH || ret == Z_STREAM_END] is compiled as [snez] / [seqz] and one [or]. *)
Lemma lor_b2z_eq0 : forall b1 b2 : bool, Z.lor (Z.b2z b1) (Z.b2z b2) = 0 <-> b1 = false /\ b2 = false.
Proof.
  intros [|] [|]; cbn; split; intros H;
    first [discriminate H| destruct H as [H1 H2]; discriminate H1| destruct H as [H1 H2]; discriminate H2|
           split; reflexivity| reflexivity].
Qed.

(** [snez (flush - 4)] for a flush in 0..5. *)
Lemma snez_flush4 : forall f, 0 <= f <= 5 -> (0 <? (f mod 18446744073709551616 + -4) mod 18446744073709551616) = negb (f =? 4).
Proof.
  intros f Hf. rewrite (Z.mod_small f) by lia.
  destruct (Z.eq_dec f 4) as [E|E].
  - subst f. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) E). cbn [negb]. apply Z.ltb_lt.
    destruct (Z_lt_le_dec f 4) as [L|L].
    + rewrite Z.mod_eq by lia. replace ((f + -4) / 18446744073709551616) with (-1); [lia|].
      apply Z.div_unique with (r := f + -4 + 18446744073709551616); lia.
    + rewrite Z.mod_small by lia. lia.
Qed.

Lemma snez_flush4' : forall f, 0 <= f <= 5 ->
  (0 <? (bv_unsigned (gzw f) + -4) mod 18446744073709551616) = negb (f =? 4).
Proof. intros f Hf. rewrite gzw_unsigned. change (2 ^ 64) with 18446744073709551616. apply snez_flush4; exact Hf. Qed.

(** [seqz (ret - 1)] for a return code in int range. *)
Lemma seqz_prev1' : forall p, - 2 ^ 31 <= p < 2 ^ 31 ->
  ((bv_unsigned (gzw p) + -1) mod 18446744073709551616 <? 1) = (p =? 1).
Proof.
  intros p Hp. rewrite gzw_unsigned. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec p 0) as [N|N].
  - replace (p mod 18446744073709551616) with (p + 18446744073709551616)
      by (apply Z.mod_unique with (q := -1); lia).
    rewrite (Z.mod_small (p + 18446744073709551616 + -1)) by lia.
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. symmetry. apply Z.eqb_neq. lia.
  - rewrite (Z.mod_small p) by lia.
    destruct (Z.eq_dec p 0) as [E|E].
    + subst p. reflexivity.
    + rewrite (Z.mod_small (p + -1)) by lia.
      destruct (Z.eq_dec p 1) as [E1|E1].
      * subst p. reflexivity.
      * rewrite (proj2 (Z.ltb_ge _ _)) by lia. symmetry. apply Z.eqb_neq. exact E1.
Qed.

Lemma lor_b2z_ne0 : forall b1 b2 : bool, Z.lor (Z.b2z b1) (Z.b2z b2) <> 0 -> b1 || b2 = true.
Proof. intros [|] [|] H; try reflexivity. exfalso. apply H. reflexivity. Qed.

Theorem gz_comp_ok2 :
  gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  unfold gz_comp_stmt2, gz_contract, call_contract. intros g file flush Hfl Hmode Hfresh Hmsgok Houtok Hain31.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv ([Hf Ha0] & Ha1 & Hwr & Huser) Hlo Hsp Hfc.
  subst a0 a1. unfold gzio_pc.
  assert (Hfl5 : 0 <= flush <= 5) by (unfold Z_BLOCK in Hfl; lia).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst0. pose proof Hst0 as (Hlo0 & _ & _).
  pose proof (Hstk_nn FGz_init) as Hsi.
  assert (Hspm : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) <= bv_unsigned sp)
    by (rewrite sp_minus by lia; lia).
  pose (CI := cinv (fun r => r) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g).
  (* in the deflate loop: no reset pending, and the stream's live flag [bb] (true unless a Z_FINISH call finished
     the stream, and then nothing is pending) *)
  pose (CL := fun gh st mm => exists bb : bool,
                cinv (fun r => r && bb) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 c s m lo file g gh st mm
                /\ g_reset gh = 0 /\ (flush <> Z_FINISH -> bb = true) /\ (bb = false -> s_ain (g_strm gh) = 0)).
  pose (Q := gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r0 : G * Z => owned dblocks iblocks (Some (fst r0)))
               (fun r0 s0' m0' a0' => res_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file
                                        r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) = gz_used g
                                      /\ (snd r0 = 0 \/ snd r0 = -1) /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                                      /\ x_pos (g_x (fst r0)) = x_pos (g_x g)
                                      /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                                      /\ g_direct (fst r0) = g_direct g
                                      /\ (g_size g <> 0 -> snd r0 = 0)
                                      /\ s_ain (g_strm (fst r0)) = 0)).
  (* the epilogue at 0x186c0: a0 = s2, the saved registers back, the frame popped *)
  assert (EPI : forall gh st mm r (ra' t0' t1' t2' s1' s3' s4' s5' s6' s7' s8' a0' a1' a2' a3' a4' a5' a6' a7'
                                  t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     CI gh st mm -> frm0 fc' -> (r = 0 \/ r = -1) -> s_ain (g_strm gh) = 0 ->
     (g_size g <> 0 -> r = 0) ->
     evt psegs (Q (gh, r) st)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) s1' a0' a1' a2' a3' a4' a5'
                a6' a7' (Z_to_bv 64 r) s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 100292) fc' None mm (seg_rom psegs))).
  { intros gh st mm r ra' t0' t1' t2' s1' s3' s4' s5' s6' s7' s8' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           F' fc' Hci Hfc' Hr Hr0 Hrz.
    destruct Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    do 13 zstep.
    apply evt_done. unfold Q, gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc'|].
    split.
    { cbn [fst]. eapply (Lpop c st mm _ sp (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo s m _ Henv' Henv Hspm).
      rewrite sp_minus by lia. pose proof (stk_of_rw_cells psegs _ _ _ FR') as Hs'. cbn in Hs'.
      change (Z.of_nat 80) with 80 in Hs'.
      replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hs' by lia. exact Hs'. }
    split; [exact Hfr'|].
    split; [apply keeps_nil|].
    split.
    2: { cbn [fst snd]. destruct Hck' as (Edir & Ep & Es & Ek & Esz & Hsr & Hsin & Hswt). unfold w_back.
         split; [split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [exact Hsr| split; [exact Hsin| exact Hswt]]]]|].
         split; [unfold gz_used; rewrite Ep, Es, Ek; reflexivity|].
         split; [exact Hr| split; [exact Esz| split; [exact Ep| split; [intros _; exact Hr0|]]]].
         split; [exact Edir| split; [exact Hrz| exact Hr0]]. }
    unfold res_w, res_int. cbn [fst snd].
    split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
    pose proof Hf as Hf'. destruct Hf' as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [_ [Hnz Hhi]].
    split.
    + split; [exact Efile| exact Hrel'].
    + intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| exact Hhi]]. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss_all. cbn [owned gz_allocs] in Hss_all.
  pose proof Hss_all as Hssep. cbn [fp_of map] in Hssep.
  apply Forall_inv in Hssep. cbn [fst snd] in Hssep. rewrite <- Hfile in Hssep. unfold GZ_STATE_SIZE in Hssep.
  unfold gz_comp.
  match goal with |- implM _ (gbind gops _ ?k) _ _ _ => set (K := k) end.
  (* the direct write's loop at 0x18508: [avail_in] bytes pending, [next_in] in a1, errno's cell in s1 *)
  assert (DIRL : forall n gh st mm (ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' a1v : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     CI gh st mm -> frm0 fc' -> g_size gh <> 0 -> g_direct gh <> 0 -> s_ain (g_strm gh) <> 0 ->
     bytes_at psegs mm (file + 136) (le8 a1v) ->
     implM psegs (gz_direct_loop gops n gh) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                (Z_to_bv 64 (bv_unsigned tp + -164)) a0' a1v a2' a3' a4' a5' a6' a7' (Z_to_bv 64 2147483647)
                s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 99852) fc' None mm (seg_rom psegs))).
  { induction n as [|n IH]; intros gh st mm ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' a1v F' fc'
           Hci Hfc' Hsz Hdn Ha Ha1.
    { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
    pose proof Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Ea1 : a1v = Z_to_bv 64 ni).
    { apply (le8_bytes_unique mm (file + 136)); [exact Ha1|].
      pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb). }
    subst a1v.
    destruct (law_errno_cell _ _ _ _ _ _ _ Henv') as ([ev ER] & TP1 & TP2 & TPO).
    cbn [gz_direct_loop]. rewrite (proj2 (Z.eqb_neq _ _) Ha). cbv zeta.
    rewrite (in_read_long gops _ (set_again 0 gh) _ (GzStale.gz_mem_long psegs addr dblocks iblocks mm gh inp outp ni Hmem)).
    cbv beta. rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    assert (Hin_b0 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    pose proof (proj1 (Forall_forall _ _) TPO _ Hin_b0) as TP3. cbn [fst snd] in TP3.
    change (fp_of addr (owned dblocks iblocks (Some gh))) with (gz_fp addr dblocks iblocks gh) in TPO.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm) as MU1.
    pose proof (wmono_refl psegs mm) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
    clear Hhead Hzs.
    (* errno = 0 *)
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into me end.
    destruct (law_errno c st mm me (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv' ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi'. }
    { exists (Z_to_bv 64 0). exact ER. }
    assert (Habovee : forall x : word, bv_unsigned sp <= bv_unsigned x -> me x = mm x).
    { intros x Hx. first [apply (MU1 x) | symmetry; apply (MU1 x)]. cbn. split; [lia| exact I]. }
    assert (Hrele : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks me file gh).
    { rewrite Efile. apply (gz_rel_keep mm me gh); [rewrite <- Efile; exact Hrel'| lia| |].
      - eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
        intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
      - rewrite <- Efile. exact (user_keep_premise mm me sp file gh Hus' Habovee). }
    pose proof (user_src_agree mm me sp file gh Hus' ltac:(intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Huse.
    clear Hfields Hmem Hz Hdisj Hrng.
    clear nxt inp outp start skip no ti to how eof past rst ao pad0 pad1 p1 p2.
    pose proof Hrele as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni' & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead0 & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead0 as Hhead. unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Ewz : Z_to_bv 64 ni' = Z_to_bv 64 ni).
    { pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. destruct Hb as [Hb _].
      assert (Hb0 : bytes_at psegs me (file + 136) (le8 (Z_to_bv 64 ni))).
      { first [exact Ha1|
               eapply bytes_at_agree; [exact Ha1|]; intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
               cbn; rewrite length_le8 in Hx; destruct TP3 as [T|T]; split; [lia| exact I| lia| exact I]]. }
      exact (le8_bytes_unique me (file + 136) _ _ Hb Hb0). }
    rewrite <- Ewz. clear Ewz Ha1 ni.
    rename ni' into ni.
    (* again = 0 (the store at file + 76); the handle is [set_again 0 gh] *)
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead0).
    assert (L12 : (12 <= length (pad0_14 gh pad0))%nat) by (eapply gz_head_pad0_len; exact Hhead0).
    clear MU1 WM1 Hhead0.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU2.
    pose proof (wmono_refl psegs me) as WM2.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    set (ga := set_again 0 gh).
    assert (Hrela : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks ma file ga).
    { unfold ga. rewrite Efile.
      apply (rel_again me ma gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 L16 L12);
        rewrite <- ?Efile; assumption. }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU2]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WM2. }
    { exact Hmie. }
    pose proof (user_src_agree me ma sp file gh Huse ltac:(intros x Hx; first [apply (MU2 x) | symmetry; apply (MU2 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Husa.
    assert (Hfra : frame c s st m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    change (owned dblocks iblocks (Some gh)) with (owned dblocks iblocks (Some ga)) in Henva.
    clear MU2 WM2.
    pose proof (avail_bytes me gh inp outp ni nxt start skip no how eof past rst ao Hfields Hmem Hsz Ha ltac:(lia))
      as Hav.
    pose proof (in_avail_len me gh inp outp ni Hmem Ha ltac:(lia)) as Hlav.
    match goal with |- evt _ ?P _ => set (PW := P) end.
    (* both arms of [put = min(avail_in, 2^30)] meet at 0x18520 *)
    assert (WR : forall a2v, a2v = Z_to_bv 64 (s_ain (g_strm gh) `min` GZ_MAXPUT) ->
                 evt psegs PW
                   (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file)
                            (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 1073741824) (Z_to_bv 64 ni) a2v a3' a4' a5'
                            a6' a7' (Z_to_bv 64 2147483647) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F' (Z_to_bv 64 99876) fc' None ma (seg_rom psegs))).
    { intros a2v Ea2. subst a2v. subst PW.
      pose proof Hrela as Hrela'.
      destruct Hrela' as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta & aoa &
                          pad0a & pad1a & p1a & p2a & Hhead_a & Hzs_a & Hfields_a & Hmem_a & Hz_a & Hdisj_a & Hrng_a).
      unfold GZ_OFF_STRM, zs_head in Hzs_a.
      assert (Enia : Z_to_bv 64 nia = Z_to_bv 64 ni).
      { pose proof (rw_cells_bytes_at psegs _ _ _ Hzs_a) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. destruct Hb as [Hb _].
        pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb0. cbn [cells_bytes cbytes] in Hb0.
        apply bytes_at_app in Hb0. destruct Hb0 as [Hb0 _].
        exact (le8_bytes_unique ma (file + 136) _ _ Hb Hb0). }
      rewrite <- Enia.
      zstep. rewrite sx32_wz by lia. zstep.
      ileave. eapply implM_bind.
      { eapply (Hwrite (owned dblocks iblocks (Some ga)) (g_fd ga) nia
                  (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))).
        - unfold in_int, ga. cbn [set_again g_fd]. lia.
        - unfold zlen. rewrite length_firstn. unfold GZ_MAXPUT. lia.
        - exact Henva.
        - split; [change (g_fd ga) with (g_fd gh); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfra Hwr)|].
          split; [apply bytes_at_firstn;
                  exact (avail_bytes ma ga inpa outpa nia nxta starta skipa noa howa eofa pasta rsta aoa Hfields_a Hmem_a
                           Hsz Ha ltac:(unfold ga; cbn [set_again g_strm]; lia))|].
          split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|].
          assert (Hput0 : zlen (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))
                          = s_ain (g_strm gh) `min` GZ_MAXPUT)
            by (unfold zlen in *; rewrite length_firstn; change (in_avail ga) with (in_avail gh); unfold GZ_MAXPUT; lia).
          rewrite Hput0. split; [reflexivity|].
          apply (write_place_in ma ga inpa outpa nxta starta skipa nia noa howa eofa pasta rsta aoa sp _ file
                   (s_ain (g_strm gh) `min` GZ_MAXPUT) Hsz Hfields_a Hmem_a Ha
                   ltac:(unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT; lia) Husa).
          + pose proof (rw_cells_bytes_at psegs _ _ _ Hzs_a) as Hb. cbn [cells_bytes cbytes] in Hb.
            apply bytes_at_app in Hb. exact (proj1 Hb).
          + rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros r st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1. destruct HR1 as [-> ->].
      replace (ret_pc (Z_to_bv 64 99884)) with (Z_to_bv 64 99884) by (apply bv_eq; vm_compute; reflexivity).
      set (put := zlen (firstn (Z.to_nat (s_ain (g_strm gh) `min` GZ_MAXPUT)) (in_avail ga))).
      assert (Eput : put = s_ain (g_strm gh) `min` GZ_MAXPUT).
      { subst put. unfold zlen in *. rewrite length_firstn. change (in_avail ga) with (in_avail gh). unfold GZ_MAXPUT. lia. }
      (* what write kept: the handle, the frame, the caller's pending input above sp *)
      assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = ma x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hrel1 : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file ga).
      { rewrite Efile. change (addr (g_self gh)) with (addr (g_self ga)).
        apply (gz_rel_keep ma m1 ga);
          [change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; exact Hrela|
           unfold ga; cbn [set_again g_strm]; lia| exact Hkp1|].
        change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile.
        exact (user_keep_premise ma m1 sp file ga Husa Habove1). }
      assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree psegs ma m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hblk1 : agree_on ma m1 file 248).
      { eapply keeps_agree_iv; [exact Hkp1| left; reflexivity|
          cbn [fst snd]; change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; lia|
          cbn [fst snd]; change (addr (g_self ga)) with (addr (g_self gh)); rewrite <- Efile; unfold GZ_STATE_SIZE; lia]. }
      pose proof (user_src_agree ma m1 sp file ga Husa ltac:(intros x Hx; apply Hblk1; unfold GZ_OFF_STRM in Hx; lia))
        as Hus1.
      clear Hhead Hzs FR' Hhead_a Hzs_a.
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                          ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      cbv beta iota.
      assert (Hput : 0 <= put <= GZ_MAXPUT) by (rewrite Eput; unfold GZ_MAXPUT; lia).
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (munch_refl [(file + 136, file + 148)] m1) as MUs. pose proof (wmono_refl psegs m1) as WMs.
      pose proof (keep_intro _ Hzs1) as Kzs1.
      unfold implM. apply impl_from_evt.
      zstep. rewrite (swrap32_small' put) by (unfold GZ_MAXPUT in Hput; lia).
      zstep. br Kn.
      zstep. zstep. rewrite ?sx32_wz by (unfold ga; cbn [set_again g_strm]; lia).
      zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
      try rewrite (land_31 put) in * by (unfold GZ_MAXPUT in Hput; lia).
      try rewrite (swrap32_id (s_ain (g_strm gh) - put)) in * by (unfold GZ_MAXPUT in Hput; lia).
      try rewrite (swrap32_id (s_ain (g_strm ga) - put)) in * by (unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT in Hput; lia).
      rewrite (Z.mod_small (s_ain (g_strm ga))) in * by (unfold ga; cbn [set_again g_strm]; lia).
      rewrite (swrap32_id (s_ain (g_strm ga) - put)) in * by (unfold ga; cbn [set_again g_strm]; unfold GZ_MAXPUT in *; lia).
      (* the handle is [in_advance put ga] now *)
      assert (Hin_b1 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some ga))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b1 Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Hrel2 : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file
                        (in_advance put ga)).
      { rewrite Efile. change (addr (g_self gh)) with (addr (g_self ga)).
        apply (rel_in_advance m1 m2 ga put nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                 pad01 pad11 p11 p21).
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hhead1.
        - exact Hfields1.
        - exact Hmem1.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hz1.
        - exact Hdisj1.
        - exact Hrng1.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact MUs.
        - exact WMs.
        - change (addr (g_self ga)) with (addr (g_self gh)). rewrite <- Efile. exact Hzs1.
        - unfold ga. cbn [set_again g_strm]. lia. }
      assert (Hci2 : CI (in_advance put ga) st1 m2).
      { split; [apply ck_adv; [apply (ck_same g gh); [exact Hck'| reflexivity ..]| unfold ga; cbn [set_again g_strm]; lia]|].
        split; [rewrite owned_advance; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_advance; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]| unfold ga; cbn [set_again g_strm]; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|]. split; [unfold out_ok, comp_live; intros (_ & _ & Hdz); exfalso; exact (Hdn Hdz)|].
        split; [cbn; lia|].
        apply (user_src_advance m1 m2 sp file ga inp1 outp1 ni1 put Hus1 Hmem1).
        - unfold keep in Kzs1. pose proof (rw_cells_bytes_at psegs _ _ _ Kzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - unfold ga; cbn [set_again g_strm]; lia. }
      zstep. rewrite ?sx32_wz by (unfold ga; cbn [set_again g_strm]; lia).
      brf K2.
      + (* more pending: the next chunk *)
        try rewrite (Z.mod_small (s_ain (g_strm ga))) in K2 by (unfold ga; cbn [set_again g_strm]; lia).
        assert (Hgt : s_ain (g_strm (in_advance put ga)) <> 0).
        { cbn [in_advance set_ain set_src set_strm g_strm s_ain]. lia. }
        ileave. eapply IH; [exact Hci2| exact Hfc1| exact Hsz| exact Hdn| exact Hgt|].
        pose proof (rw_cells_bytes_at psegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb).
      + (* all written: 0 *)
        try rewrite (Z.mod_small (s_ain (g_strm ga))) in K2 by (unfold ga; cbn [set_again g_strm]; lia).
        assert (Ha0' : s_ain (g_strm (in_advance put ga)) = 0).
        { cbn [in_advance set_ain set_src set_strm g_strm s_ain]. lia. }
        ileave. destruct n as [|n'].
        { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_direct_loop]. replace (s_ain (g_strm (in_advance put ga)) =? 0) with true
          by (symmetry; apply Z.eqb_eq; exact Ha0').
        rewrite gret_mret. apply implM_ret.
        zstep. zstep. zstep.
        apply (EPI (in_advance put ga) st1 m2 0); [exact Hci2| exact Hfc1| left; reflexivity| exact Ha0'| intros _; reflexivity]. }
    zstep. brf Kp.
    - apply WR. f_equal. rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia].
    - zstep. apply WR. f_equal. rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]. }
  (* what follows gz_dloop in gz_comp: -1 stays, else 0 (and a new member next time after Z_FINISH) *)
  pose (KD := fun x : G * Z => let (g2, r2) := x in
                if r2 =? -1 then gret gops (g2, -1)
                else gret gops (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0)).
  pose (QD := fun (r : G * Z) (st1 : St) (ms1 : machine_state) => implM psegs (KD r) st1 Q ms1).
  (* the write-out loop at 0x185cc: [out] from x.next (a1) to next_out (s8), errno's cell in s3; each round
     clears errno and again (1.4), then writes at most 2^30 bytes *)
  assert (WL : forall n gh gt st mm po (nov : Z) (ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> b_ptr (g_out gh) = Some po ->
     x_next (g_x gh) < s_nout (g_strm gh) -> set_xnext (s_nout (g_strm gh)) (set_again 0 gh) = gt ->
     nov = addr po + s_nout (g_strm gh) ->
     implM psegs (gz_wloop gops n gh) st
       (fun r st1 ms1 => snd r = 0 /\ fst r = gt /\
          exists (ra1 t01 t11 t21 a01 a11 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 : word) (F1 : bvmap 5 word)
                 (fc1 : bv 32) (m1 : mem),
            ms1 = MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t01 t11 t21 (Z_to_bv 64 file) (gzw flush) a01
                          a11 a21 a31 a41 a51 a61 a71 (Z_to_bv 64 (file + 136)) (Z_to_bv 64 (bv_unsigned tp + -164))
                          (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                          (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                          (Z_to_bv 64 nov) s9 s10 s11 t31 t41 t51 t61)
                     F1 (Z_to_bv 64 100120) fc1 None m1 (seg_rom psegs)
            /\ frm0 fc1 /\ CL gt st1 m1)
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) a0'
                (Z_to_bv 64 (addr po + x_next (g_x gh))) a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (file + 136))
                (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                (Z_to_bv 64 nov) s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 100048) fc' None mm (seg_rom psegs))).
  { induction n as [|n IH]; intros gh gt st mm po nov ra' t0' t1' t2' a0' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Hpo Hlt Egt Enov.
    { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
    subst nov.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao).
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    assert (Eoutp : outp = addr po).
    { destruct Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & ->).
      rewrite Hpo in Ep. inversion Ep. reflexivity. }
    subst outp.
    assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
    { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
    assert (Hpo_rng : 0 < addr po /\ addr po + g_size gh < 2 ^ 63).
    { assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh))
        by (right; apply (in_fp addr _ (po, zlen (b_data (g_out gh)))); apply in_owned_out; [exact Hsz| exact Hpo]).
      pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
    match goal with |- implM _ _ _ ?P _ => set (Pw := P) end.
    destruct (law_errno_cell _ _ _ _ _ _ _ Henv') as ([ev ER] & TP1 & TP2 & TPO).
    cbn [gz_wloop]. rewrite (proj2 (Z.ltb_lt _ _) Hlt). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    assert (Hin_b0 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    pose proof (proj1 (Forall_forall _ _) TPO _ Hin_b0) as TP3. cbn [fst snd] in TP3.
    change (fp_of addr (owned dblocks iblocks (Some gh))) with (gz_fp addr dblocks iblocks gh) in TPO.
    pose proof (munch_refl [(bv_unsigned tp + -164, bv_unsigned tp + -160)] mm) as MU1.
    pose proof (wmono_refl psegs mm) as WM1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
    clear Hhead Hzs.
    (* errno = 0 *)
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into me end.
    destruct (law_errno c st mm me (owned dblocks iblocks (Some gh)) (Z_to_bv 64 (bv_unsigned sp + -80))
                (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv' ltac:(rewrite sp_minus by lia; lia)) as [Henve Fre].
    { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & Hx2 & _).
      split; [exact Hx2| exact I]. }
    { exact WM1. }
    { exact Hmi'. }
    { exists (Z_to_bv 64 0). exact ER. }
    assert (Habovee : forall x : word, bv_unsigned sp <= bv_unsigned x -> me x = mm x).
    { intros x Hx. first [apply (MU1 x) | symmetry; apply (MU1 x)]. cbn. split; [lia| exact I]. }
    assert (Hrele : gz_rel psegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks me file gh).
    { rewrite Efile. apply (gz_rel_keep mm me gh); [rewrite <- Efile; exact Hrel'| lia| |].
      - eapply disj_all_keeps; [exact MU1| exact WM1|]. refine (Forall_impl _ _ TPO).
        intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
      - rewrite <- Efile. exact (user_keep_premise mm me sp file gh Hus' Habovee). }
    pose proof (user_src_agree mm me sp file gh Hus' ltac:(intros x Hx; first [apply (MU1 x) | symmetry; apply (MU1 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Huse.
    clear Hfields Hmem Hz Hdisj Hrng.
    clear nxt inp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2.
    pose proof Hrele as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead0 & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead0 as Hhead. unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    (* a2 = next_out - x.next, a0 = 2^30, again = 0 (the store at file + 76); the handle is [set_again 0 gh] *)
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead0).
    assert (L12 : (12 <= length (pad0_14 gh pad0))%nat) by (eapply gz_head_pad0_len; exact Hhead0).
    clear MU1 WM1 Hhead0.
    pose proof (munch_refl [(file + 76, file + 80)] me) as MU2.
    pose proof (wmono_refl psegs me) as WM2.
    pose proof (Lmi _ _ _ _ _ _ _ Henve) as Hmie.
    zstep.
    try rewrite (Z.mod_small (addr po + s_nout (g_strm gh))) by lia.
    try rewrite (Z.mod_small (addr po + x_next (g_x gh))) by lia.
    try replace (addr po + s_nout (g_strm gh) - (addr po + x_next (g_x gh))) with (s_nout (g_strm gh) - x_next (g_x gh))
      by lia.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into ma end.
    assert (Hrela : gz_rel psegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks ma file
                      (set_again 0 gh)).
    { rewrite Efile.
      apply (rel_again me ma gh nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 L16 L12);
        rewrite <- ?Efile; assumption. }
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
      by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st me ma _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henve) as [Henva Hfa].
    { eapply munch_weaken; [| exact MU2]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WM2. }
    { exact Hmie. }
    pose proof (user_src_agree me ma sp file gh Huse ltac:(intros x Hx; first [apply (MU2 x) | symmetry; apply (MU2 x)];
                  cbn; unfold GZ_OFF_STRM in Hx; split; [lia| exact I])) as Husa.
    assert (Hfra : frame c s st m ma sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
               (Lmono _ _ _ _ _ _ _ [] [] Fre Hspm (fun x H => H))
               (Lmono _ _ _ _ _ _ _ [] [] Hfa Hspm (fun x H => H)))). }
    change (owned dblocks iblocks (Some gh)) with (owned dblocks iblocks (Some (set_again 0 gh))) in Henva.
    clear MU2 WM2.
    set (put := (s_nout (g_strm gh) - x_next (g_x gh)) `min` GZ_MAXPUT).
    assert (Hput : 0 < put <= GZ_MAXPUT /\ x_next (g_x gh) + put <= s_nout (g_strm gh)).
    { subst put. unfold GZ_MAXPUT. lia. }
    match goal with |- evt _ ?P _ => set (PW := P) end.
    (* both arms of [put = min(next_out - x.next, 2^30)] meet at 0x185e4 *)
    assert (WR : forall a2v, a2v = Z_to_bv 64 put ->
                 evt psegs PW
                   (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush)
                            (Z_to_bv 64 1073741824) (Z_to_bv 64 (addr po + x_next (g_x gh))) a2v a3' a4' a5' a6' a7'
                            (Z_to_bv 64 (file + 136)) (Z_to_bv 64 (bv_unsigned tp + -164)) (Z_to_bv 64 (-2))
                            (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                            (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                            (Z_to_bv 64 (addr po + s_nout (g_strm gh))) s9 s10 s11 t3' t4' t5' t6')
                       F' (Z_to_bv 64 100072) fc' None ma (seg_rom psegs))).
    { intros a2v Ea2. subst a2v. subst PW.
      pose proof Hrela as Hrela'.
      destruct Hrela' as (nxta & inpa & outpa & starta & skipa & nia & noa & tia & toa & howa & eofa & pasta & rsta & aoa &
                          pad0a & pad1a & p1a & p2a & Hhead_a & Hzs_a & Hfields_a & Hmem_a & Hz_a & Hdisj_a & Hrng_a).
      assert (Eoutpa : outpa = addr po).
      { destruct Hfields_a as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & ->).
        change (b_ptr (g_out (set_again 0 gh))) with (b_ptr (g_out gh)) in Ep.
        rewrite Hpo in Ep. inversion Ep. reflexivity. }
      subst outpa.
      zstep. rewrite sx32_wz by lia. zstep. zstep.
      rewrite (Z.mod_small put 4294967296) by (unfold GZ_MAXPUT in Hput; lia).
      zstep.
      assert (Hlput : zlen (lsub (b_data (g_out (set_again 0 gh))) (x_next (g_x gh)) put) = put).
      { unfold zlen, lsub in *. rewrite length_firstn, length_skipn. cbn [set_again g_out]. lia. }
      ileave. eapply implM_bind.
      { eapply (Hwrite (owned dblocks iblocks (Some (set_again 0 gh))) (g_fd (set_again 0 gh))
                  (addr po + x_next (g_x gh)) (lsub (b_data (g_out (set_again 0 gh))) (x_next (g_x gh)) put)).
        - unfold in_int. cbn [set_again g_fd]. lia.
        - rewrite Hlput. unfold GZ_MAXPUT in Hput. lia.
        - exact Henva.
        - split; [change (g_fd (set_again 0 gh)) with (g_fd gh); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfra Hwr)|].
          split.
          + apply bytes_at_lsub; [| lia| lia| cbn [set_again g_out]; lia].
            destruct Hmem_a as (_ & Hou & _). exact (proj1 (Hou (conj Hsz (or_intror Hd0)))).
          + split; [rewrite gzw_wz; reflexivity|]. split; [reflexivity|]. rewrite Hlput.
            split; [reflexivity|]. left. exists po, (zlen (b_data (g_out (set_again 0 gh)))).
            split; [cbn [owned gz_allocs]; right; apply in_owned_out; [exact Hsz| exact Hpo]|].
            cbn [set_again g_out]. lia.
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc'. }
      intros r st1 ms1 Hpost1.
      destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
      subst ms1. destruct HR1 as [-> ->]. rewrite Hlput.
      replace (ret_pc (Z_to_bv 64 100088)) with (Z_to_bv 64 100088) by (apply bv_eq; vm_compute; reflexivity).
      assert (Efa : file = addr (g_self (set_again 0 gh))) by exact Efile.
      assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = ma x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hrel1 : gz_rel psegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m1 file
                        (set_again 0 gh)).
      { rewrite Efa. apply (gz_rel_keep ma m1 (set_again 0 gh));
          [rewrite <- Efa; exact Hrela| cbn [set_again g_strm]; lia| exact Hkp1|].
        rewrite <- Efa. exact (user_keep_premise ma m1 sp file (set_again 0 gh) Husa Habove1). }
      assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree psegs ma m1 _ _ FR'). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hblk1 : agree_on ma m1 file 248).
      { eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| cbn [fst snd]; rewrite <- Efa; lia|
          cbn [fst snd]; rewrite <- Efa; unfold GZ_STATE_SIZE; lia]. }
      pose proof (user_src_agree ma m1 sp file (set_again 0 gh) Husa
                    ltac:(intros x Hx; apply Hblk1; unfold GZ_OFF_STRM in Hx; lia)) as Hus1.
      clear Hhead Hzs FR' Hhead_a Hzs_a.
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                          ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Eo1 : outp1 = addr po /\ nxt1 = addr po + x_next (g_x gh) /\ no1 = addr po + s_nout (g_strm gh)).
      { destruct Hfields1 as (_ & Hfo & Hfx & _ & _ & _ & _ & Hfcl & _).
        destruct (Hfo (conj Hsz (or_intror Hd0))) as (p & Ep & Eop).
        change (b_ptr (g_out (set_again 0 gh))) with (b_ptr (g_out gh)) in Ep.
        rewrite Hpo in Ep. inversion Ep; subst p.
        split; [exact Eop|]. split.
        - rewrite (Hfx (conj Hsz (or_intror Hd0))); [rewrite Eop; reflexivity|]. intros Hr.
          assert (Hmwa : g_mode (set_again 0 gh) = GZ_WRITE) by exact Hmw.
          first [rewrite Hmwa in Hr| rewrite Hmw in Hr]. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
        - destruct (Hfcl Hcl) as [Eno _]. rewrite Eno, Eop. reflexivity. }
      destruct Eo1 as (-> & -> & ->).
      pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
      pose proof (munch_refl [(file + 8, file + 16)] m1) as MUs. pose proof (wmono_refl psegs m1) as WMs.
      cbv beta iota.
      unfold implM. apply impl_from_evt.
      zstep. rewrite (land_sign31 put) by (unfold GZ_MAXPUT in Hput; lia).
      zstep. first [if_lit | idtac].
      zstep. zstep. zstep. rewrite ?(land_31 put) by (unfold GZ_MAXPUT in Hput; lia). zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
      (* the handle is [set_xnext (x.next + put) (set_again 0 gh)] now *)
      assert (Hin_b1 : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some (set_again 0 gh)))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efa; reflexivity).
      destruct (Lown c st1 m1 m2 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b1 Hx). lia. }
      { exact WMs. }
      { exact Hmi1. }
      assert (Hrel2 : gz_rel psegs addr (fun r => zrd (r && bb)) zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file
                        (set_xnext (x_next (g_x gh) + put) (set_again 0 gh))).
      { rewrite Efa.
        apply (rel_hz (file + 8) (file + 16) m1 m2 (set_again 0 gh) (set_xnext (x_next (g_x gh) + put) (set_again 0 gh))
                 (addr po + x_next (g_x gh)) inp1 (addr po) start1 skip1 ni1 (addr po + s_nout (g_strm gh)) ti1 to1
                 how1 eof1 past1 rst1 ao1 (addr po + x_next (g_x gh) + put) start1 skip1
                 (addr po + s_nout (g_strm gh)) how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21);
          try reflexivity.
        - exact Hfields1.
        - exact Hmem1.
        - rewrite <- Efa. exact Hz1.
        - exact Hdisj1.
        - exact Hrng1.
        - exact MUs.
        - exact WMs.
        - rewrite <- Efa. lia.
        - rewrite <- Efa. lia.
        - rewrite <- Efa. exact Hhead1.
        - rewrite <- Efa. exact Hzs1.
        - destruct Hfields1 as (Hf1 & Hf2' & _ & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
          split; [exact Hf1|]. split; [exact Hf2'|]. split; [intros _ _; cbn [set_xnext set_x g_x x_next]; lia|].
          split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
      pose proof (user_src_agree m1 m2 sp file (set_xnext (x_next (g_x gh) + put) (set_again 0 gh)) Hus1
                    ltac:(intros x Hx; apply (MUs x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| exact I])) as Hus2.
      assert (Hci2 : CL (set_xnext (x_next (g_x gh) + put) (set_again 0 gh)) st1 m2).
      { exists bb. split; [| split; [exact Hrz| split; [exact Hbf| exact Hba]]].
        split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [rewrite owned_xnext; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfra (Ltrans _ _ _ _ _ _ _ _ _
                         (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                         (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
        split; [exact FR1|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_xnext; [apply gz_ok_again; [exact Hok'| unfold in_int; lia]| cbn [set_again g_size]; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
        split; [unfold out_ok; intros _; cbn; lia|].
        split; [exact Hain'|].
        exact Hus2. }
      zstep. brf K2.
      + (* more to write: the next chunk *)
        rewrite ?unsigned_lit_wrap in K2. rewrite ?Z.mod_small in K2 by lia.
        ileave.
        replace (addr po + x_next (g_x gh) + put)
          with (addr po + x_next (g_x (set_xnext (x_next (g_x gh) + put) (set_again 0 gh)))) by (cbn; lia).
        eapply IH; [exact Hci2| exact Hfc1| exact Hcl| exact Hpo| cbn; lia|
                    rewrite <- Egt; unfold set_xnext, set_x, set_again; cbn; reflexivity| reflexivity].
      + (* all written: [out] is flushed to next_out *)
        rewrite ?unsigned_lit_wrap in K2. rewrite ?Z.mod_small in K2 by lia.
        assert (Exn : x_next (g_x gh) + put = s_nout (g_strm gh)) by lia.
        ileave. destruct n as [|n'].
        { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_wloop].
        rewrite (proj2 (Z.ltb_ge _ _)) by (cbn [set_xnext set_x set_again g_x g_strm x_next]; lia).
        rewrite gret_mret. apply implM_ret. apply evt_done.
        unfold Pw. cbn [fst snd]. split; [reflexivity|]. split; [rewrite <- Egt, <- Exn; reflexivity|].
        do 19 eexists. split; [reflexivity|]. split; [exact Hfc1|].
        rewrite <- Egt, <- Exn. exact Hci2. }
    zstep. brf Kp.
    - rewrite signed64_small in Kp by lia.
      apply WR. f_equal. subst put. rewrite Z.min_l; [reflexivity| unfold GZ_MAXPUT; lia].
    - rewrite signed64_small in Kp by lia.
      zstep. apply WR. f_equal. subst put. rewrite Z.min_r; [reflexivity| unfold GZ_MAXPUT; lia]. }
  (* the exit at 0x18654: 0, and reset = 1 after Z_FINISH (a new member next time); nothing is pending *)
  assert (EXITC : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8'
                               t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> s_ain (g_strm gh) = 0 ->
     implM psegs (KD (gh, 0)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) a0' a1' a2' a3'
                a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 100184) fc' None mm (seg_rom psegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Ha0.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbv beta iota delta [KD]. change (0 =? -1) with false. cbv iota.
    rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. brf Kf.
    - (* not Z_FINISH *)
      assert (Hf4 : flush <> Z_FINISH) by (unfold Z_FINISH; rewrite gzw_unsigned, Z.mod_small in Kf by lia; exact Kf).
      rewrite (proj2 (Z.eqb_neq _ _) Hf4).
      assert (HciE : CI gh st mm).
      { unfold CI. eapply cinv_mono; [exact Hci'|]. intros S d0 Hz0. cbv beta in Hz0 |- *.
        rewrite (Hbf Hf4), andb_true_r in Hz0. exact Hz0. }
      apply (EPI gh st mm 0); [exact HciE| exact Hfc'| left; reflexivity| exact Ha0| intros _; reflexivity].
    - assert (Hf4 : flush = Z_FINISH) by (unfold Z_FINISH; rewrite gzw_unsigned, Z.mod_small in Kf by lia; exact Kf).
      rewrite (proj2 (Z.eqb_eq _ _) Hf4).
      pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi'.
      pose proof (munch_refl [(file + 104, file + 108)] mm) as MUs. pose proof (wmono_refl psegs mm) as WMs.
      zstep. zstep. zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mr end.
      assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
        by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
      destruct (Lown c st mm mr _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv') as [Henv2 Hf2].
      { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
        pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
      { exact WMs. }
      { exact Hmi'. }
      assert (Hrel2 : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks mr file
                        (set_reset 1 gh)).
      { rewrite Efile.
        apply (rel_hz (file + 104) (file + 108) mm mr gh (set_reset 1 gh) nxt inp outp start skip ni no ti to how eof
                 past rst ao nxt start skip no how eof past 1 ao pad0 pad1 p1 p2); try reflexivity.
        - exact Hfields.
        - exact Hmem.
        - (* reset now pending: the stream's flag drops *)
          rewrite <- Efile. unfold gz_zstate in Hz |- *.
          rewrite (gz_live_write (set_reset 1 gh) Emode'). cbn [set_reset g_strm g_reset].
          destruct (s_z (g_strm gh)) as [|d|i]; [exact Hz| |exact Hz].
          destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
          cbv beta in Hzr |- *. rewrite (gz_live_write gh Emode'), Hrz in Hzr.
          destruct bb; [exact (Hzrd_weak _ _ _ Hzr)| exact Hzr].
        - exact Hdisj.
        - exact Hrng.
        - exact MUs.
        - exact WMs.
        - rewrite <- Efile. lia.
        - rewrite <- Efile. lia.
        - rewrite <- Efile. exact Hhead.
        - rewrite <- Efile. exact Hzs.
        - destruct Hfields as (Hf1 & Hf2' & Hf3 & Hf4' & Hf5 & Hf6 & Hf7 & Hf8).
          split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4'|].
          split; [intros _; split; [reflexivity| destruct (Hf5 ltac:(rewrite Emode'; unfold GZ_WRITE, GZ_READ; discriminate))
                                                  as [_ Ep]; exact Ep]|].
          split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
      assert (Hci2 : CI (set_reset 1 gh) st mr).
      { split; [apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
        split; [rewrite owned_reset; exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
        split; [exact FR'|].
        split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
        split; [exact Hrel2|]. split; [apply gz_ok_reset; [exact Hok'| unfold in_int; lia]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
        split; [exact Houtk'|]. split; [exact Hain'|].
        exact (user_src_agree mm mr sp file (set_reset 1 gh) Hus'
                 ltac:(intros x Hx; apply (MUs x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| exact I])). }
      apply (EPI (set_reset 1 gh) st mr 0); [exact Hci2| exact Hfc'| left; reflexivity| exact Ha0| intros _; reflexivity]. }
  (* the loop at 0x18598: [prev] in a0, avail_out in a1 *)
  assert (DL : forall n gh st mm (prev : Z) (ra' t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s8' t3' t4' t5' t6' : word)
                      (F' : bvmap 5 word) (fc' : bv 32),
     CL gh st mm -> frm0 fc' -> comp_live gh -> in_int prev ->
     implM psegs (gz_dloop gops gfuel n gh flush prev) st QD
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) (gzw prev)
                (Z_to_bv 64 (s_aout (g_strm gh))) a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (file + 136)) s3'
                (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 99996) fc' None mm (seg_rom psegs))).
  { induction n as [|n IH]; intros gh st mm prev ra' t0' t1' t2' a2' a3' a4' a5' a6' a7' s3' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl Hprev.
    { cbn [gz_dloop]. rewrite gunr_munr. apply implM_unr. }
    cbn [gz_dloop]. rewrite gbind_mbind.
    match goal with |- implM _ (mbind (if _ then ?t else _) ?k) _ _ _ => set (WOt := t); set (K2 := k) end.
    (* the deflate at 0x1863c on g2, have = avail_out in s3 *)
    assert (DF : forall g2 st2 m2 (ra2 t02 t12 t22 a02 a12 a22 a32 a42 a52 a62 a72 s82 t32 t42 t52 t62 : word)
                        (F2 : bvmap 5 word) (fc2 : bv 32),
       CL g2 st2 m2 -> frm0 fc2 -> comp_live g2 -> 0 < s_aout (g_strm g2) ->
       implM psegs (K2 (g2, 0)) st2 QD
         (MS (mkR ra2 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t02 t12 t22 (Z_to_bv 64 file) (gzw flush) a02 a12 a22 a32
                  a42 a52 a62 a72 (Z_to_bv 64 (file + 136)) (Z_to_bv 64 (s_aout (g_strm g2))) (Z_to_bv 64 (-2))
                  (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s82 s9 s10 s11 t32 t42 t52 t62)
             F2 (Z_to_bv 64 100160) fc2 None m2 (seg_rom psegs))).
    { intros g2 st2 m2 ra2 t02 t12 t22 a02 a12 a22 a32 a42 a52 a62 a72 s82 t32 t42 t52 t62 F2 fc2 Hci2 Hfc2 Hcl2 Hao2.
      pose proof Hci2 as (bb2 & Hci2' & Hrz2 & Hbf2 & Hba2).
      pose proof Hci2' as (Hck2 & Henv2 & Hfr2 & FR2 & Efile2 & Efd2 & Emode2 & Hrel2 & Hok2 & Hfresh2 & Hmsg2 &
                           Houtk2 & Hain2 & Hus2).
      pose proof Hok2 as (Hhave2 & Hnext2 & Hpos2 & Hmd2 & Hfd2 & Hsz2' & Hwnt2 & Hdir2 & Hhw2 & Hst2 & Heo2 & Hpa2 &
                          Hlv2 & Hstr2 & Hrs2 & Hsk2 & Hsk22 & Her22 & Hai2 & Hno2 & Hao2' & Hil2 & Hol2' & Hpt2 & Hpl2 & ?Hag).
      unfold in_int in Hmd2, Hfd2, Hdir2, Hhw2, Heo2, Hpa2, Hlv2, Hstr2, Hrs2, Hsk22, Her22.
      destruct (Houtk2 Hcl2) as (Hxn2 & Hao02 & Hnao2). pose proof Hcl2 as (Hsz2 & Hmw2 & Hd02).
      pose proof Hrel2 as Hrel2'.
      destruct Hrel2' as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                          pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
      assert (Hpi2 : exists pi2, b_ptr (g_in g2) = Some pi2 /\ inp2 = addr pi2).
      { destruct Hfields2 as (Hfi & _). exact (Hfi Hsz2). }
      destruct Hpi2 as (pi2 & Hpi2 & Einp2).
      assert (Hpo2 : exists po2, b_ptr (g_out g2) = Some po2 /\ outp2 = addr po2).
      { destruct Hfields2 as (_ & Hfo & _). exact (Hfo (conj Hsz2 (or_intror Hd02))). }
      destruct Hpo2 as (po2 & Hpo2 & Eoutp2). subst inp2 outp2.
      assert (Eo2 : no2 = addr po2 + s_nout (g_strm g2) /\ ao2 = s_aout (g_strm g2)).
      { destruct Hfields2 as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (Hfcl Hcl2). }
      destruct Eo2 as (-> & ->).
      assert (Hol2 : zlen (b_data (g_out g2)) = g_size g2).
      { rewrite (Hol2' (conj Hsz2 (or_intror Hd02))). rewrite Hmw2. cbn. lia. }
      cbv beta iota zeta delta [K2]. change (0 =? -1) with false. cbv beta iota zeta.
      destruct (s_z (g_strm g2)) as [|d|i] eqn:Ez2;
        [rewrite gunr_munr; apply implM_unr| | rewrite gunr_munr; apply implM_unr].
      rewrite (in_read_long gops _ g2 _ (GzStale.gz_mem_long psegs addr dblocks iblocks m2 g2 _ _ _ Hmem2)). cbv beta.
      pose proof Hz2 as Hz2'. unfold gz_zstate in Hz2'. rewrite Ez2 in Hz2'. destruct Hz2' as (Hzr2 & Eti2 & Eto2).
      cbv beta in Hzr2. rewrite (gz_live_write g2 Hmw2), Hrz2 in Hzr2. change ((0 =? 0) && bb2) with bb2 in Hzr2.
      subst ti2 to2.
      destruct (ni_norm m2 g2 (addr pi2) (addr po2) nxt2 start2 skip2 ni2 (addr po2 + s_nout (g_strm g2)) how2 eof2
                  past2 rst2 (s_aout (g_strm g2)) Hfields2 Hmem2 Hrng2 Hsz2 ltac:(lia)) as [Hfields2n Hmem2n].
      rewrite (zs_head_mod ni2) in Hzs2.
      set (ni' := ni2 mod 2 ^ 64) in *.
      set (w := lsub (b_data (g_out g2)) (s_nout (g_strm g2)) (s_aout (g_strm g2))).
      assert (Ew : zlen w = s_aout (g_strm g2))
        by (unfold w, lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
      rewrite <- Ew.
      unfold implM. apply impl_from_evt. zstep. zstep. zstep. ileave.
      (* deflate(strm, flush): the model's step is pure, the call answers it *)
      lazymatch goal with
      | |- implM ?sg ?G ?s ?Q ?ms =>
          let e := constr:(gd_deflate gops d (in_avail g2) (zlen w) flush) in
          let G' := eval pattern e in G in
          lazymatch G' with ?k _ => refine (implM_pure e k s Q ms _) end
      end.
      rewrite <- (gret_mret _ (gd_deflate gops d (in_avail g2) (zlen w) flush)).
      eapply implM_bind.
      { eapply (Hdefl (owned dblocks iblocks (Some g2)) (addr (g_self g2) + GZ_OFF_STRM) ni'
                  (addr po2 + s_nout (g_strm g2)) flush d bb2 (in_avail g2) w p12 p22
                  (zkeep g2 (addr pi2) (addr po2) (s_nout (g_strm g2)))).
        - exact Hfl.
        - destruct (Z.eq_dec flush Z_FINISH) as [E|E]; [right; exact E| left; exact (Hbf2 E)].
        - lia.
        - rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) by lia. lia.
        - destruct (defl_in_sep m2 g2 pi2 po2 d (addr pi2) (addr po2) nxt2 start2 skip2 ni'
                      (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2))
                      Hcl2 Hpi2 Hpo2 Ez2 Hfields2n Hmem2n Hdisj2 ltac:(lia) Houtk2 Hol2) as [E|[E|E]];
            [left; exact E| right; left; exact E| right; right; rewrite Ew; exact E].
        - unfold dstate_fp.
          replace (addr po2 + s_nout (g_strm g2) + zlen w) with (addr po2 + (s_nout (g_strm g2) + zlen w)) by lia.
          apply (zkeep_disj g2 pi2 po2 d (s_nout (g_strm g2)) (s_nout (g_strm g2) + zlen w) Hsz2 Hpi2 Hpo2 Ez2 Hdisj2);
            lia.
        - replace (addr po2 + s_nout (g_strm g2) + zlen w) with (addr po2 + (s_nout (g_strm g2) + zlen w)) by lia.
          apply (owned_in_live g2 pi2 po2 d (s_nout (g_strm g2)) (s_nout (g_strm g2) + zlen w) Hsz2 Hpi2 Hpo2 Ez2);
            lia.
        - apply (win_apart g2 pi2 po2 d (s_nout (g_strm g2)) (zlen w) Hsz2 Hpi2 Hpo2 Ez2 Hdisj2); lia.
        - exact Henv2.
        - split.
          { rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) by lia. rewrite Ew, <- Efile2. exact Hzs2. }
          split; [rewrite <- Efile2; exact Hzr2|].
          split.
          { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [E0|E0].
            - rewrite (in_avail_nil g2 E0). apply bytes_at_nil. pose proof (Z.mod_pos_bound ni2 (2 ^ 64)). lia.
            - exact (avail_bytes m2 g2 (addr pi2) (addr po2) ni' nxt2 start2 skip2 (addr po2 + s_nout (g_strm g2)) how2
                       eof2 past2 rst2 (s_aout (g_strm g2)) Hfields2n Hmem2n Hsz2 E0 ltac:(lia)). }
          split.
          { pose proof Hmem2 as (_ & Hou & _). pose proof (Hou (conj Hsz2 (or_intror Hd02))) as Ho.
            rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g2))) (b_data (g_out g2))), gzbytes_app in Ho.
            apply u8arr_app in Ho. destruct Ho as [_ Ho2].
            unfold gz_bytes at 1 in Ho2. rewrite length_map, length_firstn in Ho2.
            replace (addr po2 + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm g2))) (length (b_data (g_out g2)))))
              with (addr po2 + s_nout (g_strm g2)) in Ho2 by (unfold zlen in *; lia).
            unfold w. rewrite (lsub_tail _ _ (s_aout (g_strm g2))) by (unfold zlen in *; lia). exact Ho2. }
          split; [rewrite <- Efile2; reflexivity|]. split; [reflexivity|].
          split.
          { apply (in_place_live m2 g2 pi2 po2 d (addr pi2) (addr po2) nxt2 start2 skip2 ni'
                     (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2)) sp _ file
                     Hcl2 Hpi2 Hpo2 Ez2 Hfields2n Hmem2n Hdisj2 ltac:(lia) Hus2).
            - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs2) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb).
            - rewrite sp_minus by lia. lia. }
          apply kx_off_owned. apply zkeep_owned; [exact Hsz2| exact Hpi2| exact Hpo2| lia].
        - rewrite sp_minus by lia. lia.
        - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros [[[d' used] outb] rc] st3 ms3 Hpost3.
      destruct Hpost3 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                          F3 & fc3 & m3 & Ems & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms3.
      destruct HR3 as (Ea0 & Hrc & Hused & Hob & Ed & (p13 & p23 & Hzs3) & Hwin3 & b' & Hzr3 & Hli3 & Hfa3 & Hrc3 &
                       Hai3 & Hbe3).
      subst e0.
      replace (ret_pc (Z_to_bv 64 100172)) with (Z_to_bv 64 100172) by (apply bv_eq; vm_compute; reflexivity).
      rewrite (in_avail_len0 m2 g2 _ _ _ Hmem2) in Hused, Hzs3, Hfa3, Hai3 by lia.
      rewrite Ew in Hob, Hzs3.
      cbv beta iota.
      set (g3 := out_put outb (in_advance used (set_z (ZDef d') g2))).
      assert (Habove3 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m3 x = m2 x).
      { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      assert (FR3 : rw_cells psegs m3 (bv_unsigned sp + -80)
                      [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree psegs m2 m3 _ _ FR2). intros x Hx. cbn in Hx.
        apply (Labove _ _ _ _ _ _ _ x Hfr3); [rewrite sp_minus by lia; lia| exact I]. }
      assert (Hus_ag : forall bs off, s_src (g_strm g2) = SrcUser bs off -> s_ain (g_strm g2) <> 0 ->
                forall ua, ni' = ua + off -> 0 < ua -> agree_on m2 m3 ua (zlen bs)).
      { intros bs off Esrc Ha ua Eni Hua.
        pose proof Hmem2n as (_ & _ & Husr & _ & _). specialize (Husr Ha). rewrite Esrc in Husr.
        destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
        apply (user_keep_premise m2 m3 sp file g2 Hus2 Habove3 bs off ua Esrc Ha Hua); [lia|].
        rewrite <- Eni. exact (rw_cells_prefix psegs _ _ [C8 (Z_to_bv 64 ni')] _ Hzs2). }
      assert (Hlen3 : zlen (lput (b_data (g_out g2)) (s_nout (g_strm g2)) outb) = zlen (b_data (g_out g2)))
        by (apply lput_len; lia).
      assert (Hrel3 : gz_rel psegs addr (fun r => zrd (r && b')) zri d_tin d_tout i_tin i_tout dblocks iblocks m3 file g3).
      { rewrite Efile2.
        apply (rel_defl m2 m3 g2 d d' used outb pi2 po2 nxt2 (addr pi2) (addr po2) start2 skip2 ni'
                 (addr po2 + s_nout (g_strm g2)) how2 eof2 past2 rst2 (s_aout (g_strm g2)) pad02 pad12 p13 p23
                 Hcl2 Houtk2 Hpi2 Hpo2 Ez2).
        - rewrite <- Efile2. exact Hhead2.
        - exact Hfields2n.
        - exact Hmem2n.
        - exact Hdisj2.
        - exact Hrng2.
        - exact Hol2.
        - exact Hkp3.
        - exact Hus_ag.
        - exact Hused.
        - exact Hob.
        - exact Ed.
        - exact Hzs3.
        - rewrite (gz_live_write g2 Hmw2), Hrz2. exact Hzr3.
        - exact Hwin3. }
      assert (Hci3 : CL g3 st3 m3).
      { exists b'. split; [| split; [exact Hrz2| split]].
        2: { intros Hf4. apply Hli3; [exact Hf4| exact (Hbf2 Hf4)]. }
        2: { intros Hb'. unfold g3.
             cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
             destruct bb2; [pose proof (Hfa3 Hb' (or_introl eq_refl)); lia| pose proof (Hba2 eq_refl); lia]. }
        split; [unfold g3; apply ck_defl; [exact Hck2| lia]|].
        split; [unfold g3; rewrite (owned_defl g2 d d' used outb Ez2 Ed Hlen3); exact Henv3|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ _ _ [] [] Hfr3 Hspm (fun x H => H)))|].
        split; [exact FR3|].
        split; [exact Efile2|]. split; [exact Efd2|]. split; [exact Emode2|].
        split; [exact Hrel3|].
        split; [apply gz_ok_defl; [exact Hok2| exact Houtk2| exact Hcl2| exact Hol2| exact Hused| exact Hob]|].
        split; [split; [intros Hs0; exfalso; exact (Hsz2 Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg2|].
        split; [apply out_ok_defl; [exact Houtk2| exact Hcl2| exact Hob]|].
        split; [unfold g3; cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm
                                g_strm s_ain]; lia|].
        unfold g3. apply (user_src_advance m2 m3 sp file g2 (addr pi2) (addr po2) ni' used Hus2 Hmem2n).
        - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs2) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. exact (proj1 Hb).
        - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs3) as Hb. unfold zs_head in Hb. cbn [cells_bytes cbytes] in Hb.
          apply bytes_at_app in Hb. rewrite <- Efile2 in Hb. exact (proj1 Hb).
        - lia. }
      unfold GZ_OFF_STRM, zs_head in Hzs3. rewrite <- Efile2 in Hzs3.
      unfold implM. apply impl_from_evt.
      zstep. brf Kerr.
      - (* deflate's Z_STREAM_ERROR: not on a live stream nor at Z_FINISH *)
        assert (Erc : rc = Z_STREAM_ERROR).
        { unfold Z_STREAM_ERROR. rewrite gzw_unsigned in Kerr. unfold in_int in Hrc. exact (mod64_neg2 rc Hrc Kerr). }
        exfalso. unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR in Hrc3, Erc. lia.
      - assert (Erc : rc <> Z_STREAM_ERROR)
          by (unfold Z_STREAM_ERROR; intros E; apply Kerr; rewrite E; vm_compute; reflexivity).
        assert (Hzo : 0 <= zlen outb) by (unfold zlen; lia).
        zstep. rewrite ?sx32_wz by lia. zstep. brf Kh.
        + (* deflate wrote something: round again *)
          assert (Hob0 : zlen outb <> 0)
            by (rewrite ?unsigned_lit_wrap in Kh; rewrite ?Z.mod_small in Kh by (unfold zlen in *; lia); lia).
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Erc).
          replace (zlen w - s_aout (g_strm g3) =? 0) with false
            by (symmetry; apply Z.eqb_neq; unfold g3;
                cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout];
                lia).
          rewrite Ew.
          eapply IH; [exact Hci3| exact Hfc3| exact Hcl2| exact Hrc].
        + (* nothing more: done *)
          assert (Hob0 : zlen outb = 0)
            by (rewrite ?unsigned_lit_wrap in Kh; rewrite ?Z.mod_small in Kh by (unfold zlen in *; lia); lia).
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Erc).
          replace (zlen w - s_aout (g_strm g3) =? 0) with true
            by (symmetry; apply Z.eqb_eq; unfold g3;
                cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout];
                lia).
          rewrite gret_mret. apply implM_ret. apply evt_done.
          cbv delta [QD]. cbv beta. eapply EXITC; [exact Hci3| exact Hfc3| exact Hcl2|].
          (* the last call wrote nothing into room: all input used, or none was there *)
          unfold g3. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain].
          assert (Hw0 : zlen outb < zlen w) by lia.
          destruct Hrc3 as [Er|[Er|Er]];
            [pose proof (Hai3 (or_introl Er) Hw0); lia| pose proof (Hai3 (or_intror Er) Hw0); lia|].
          destruct bb2; [| pose proof (Hba2 eq_refl); lia].
          pose proof (Hbe3 Er eq_refl) as Ein0.
          assert (Elen0 : zlen (in_avail g2) = s_ain (g_strm g2)) by (apply (in_avail_len0 m2 g2 _ _ _ Hmem2); lia).
          rewrite Ein0 in Elen0. change (zlen (@nil Z)) with 0 in Elen0. lia. }
    (* after the write-out, at 0x18618 with avail_out in a1: [out] reset if it was full *)
    assert (PW : forall g1 st1 m1 (ra1 t01 t11 t21 a01 a21 a31 a41 a51 a61 a71 s31 s81 t31 t41 t51 t61 : word)
                        (F1 : bvmap 5 word) (fc1 : bv 32),
       CL g1 st1 m1 -> frm0 fc1 -> comp_live g1 ->
       evt psegs (fun ms => implM psegs (K2 (if s_aout (g_strm g1) =? 0
                                              then set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)) else g1, 0))
                                   st1 QD ms)
         (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t01 t11 t21 (Z_to_bv 64 file) (gzw flush) a01
                  (Z_to_bv 64 (s_aout (g_strm g1))) a21 a31 a41 a51 a61 a71 (Z_to_bv 64 (file + 136)) s31
                  (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s81 s9 s10 s11 t31 t41 t51 t61)
             F1 (Z_to_bv 64 100124) fc1 None m1 (seg_rom psegs))).
    { intros g1 st1 m1 ra1 t01 t11 t21 a01 a21 a31 a41 a51 a61 a71 s31 s81 t31 t41 t51 t61 F1 fc1 Hci1 Hfc1 Hcl1.
      pose proof Hci1 as (bb1 & Hci1' & Hrz1 & Hbf1 & Hba1).
      pose proof Hci1' as (Hck1 & Henv1 & Hfr1 & FR1 & Efile1 & Efd1 & Emode1 & Hrel1 & Hok1 & Hfresh1 & Hmsg1 &
                           Houtk1 & Hain1 & Hus1).
      pose proof Hok1 as (Hhave1 & Hnext1 & Hpos1 & Hmd1 & Hfd1 & Hsz1' & Hwnt1 & Hdir1 & Hhw1 & Hst1 & Heo1 & Hpa1 &
                          Hlv1 & Hstr1 & Hrs1 & Hsk1 & Hsk21 & Her21 & Hai1 & Hno1 & Hao1' & Hil1 & Hol1' & Hpt1 & Hpl1 & ?Hag).
      unfold in_int in Hmd1, Hfd1, Hdir1, Hhw1, Heo1, Hpa1, Hlv1, Hstr1, Hrs1, Hsk21, Her21.
      destruct (Houtk1 Hcl1) as (Hxn1 & Hao01 & Hnao1). pose proof Hcl1 as (Hsz1 & Hmw1 & Hd01).
      pose proof Hrel1 as Hrel1'.
      destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                          pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
      unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
      assert (Hpo1 : exists po1, b_ptr (g_out g1) = Some po1 /\ outp1 = addr po1).
      { destruct Hfields1 as (_ & Hfo & _). exact (Hfo (conj Hsz1 (or_intror Hd01))). }
      destruct Hpo1 as (po1 & Hpo1 & Eoutp1). subst outp1.
      assert (Eo1 : nxt1 = addr po1 + x_next (g_x g1) /\ no1 = addr po1 + s_nout (g_strm g1)
                    /\ ao1 = s_aout (g_strm g1)).
      { destruct Hfields1 as (_ & _ & Hfx & _ & _ & _ & _ & Hfcl & _).
        split; [rewrite (Hfx (conj Hsz1 (or_intror Hd01))); [reflexivity|]; intros Hr; rewrite Hmw1 in Hr;
                unfold GZ_WRITE, GZ_READ in Hr; discriminate|].
        exact (Hfcl Hcl1). }
      destruct Eo1 as (-> & -> & ->).
      zstep. zstep. brf Kao.
      - (* avail_out <> 0: deflate into the rest of [out] *)
        rewrite (proj2 (Z.eqb_neq _ _) Kao). apply evt_done.
        eapply DF; [exact Hci1| exact Hfc1| exact Hcl1| lia].
      - (* full: [out] from the start again *)
        rewrite (proj2 (Z.eqb_eq _ _) Kao).
        pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
        pose proof (munch_refl [(file + 8, file + 176)] m1) as MUs.
        pose proof (munch_refl [(file + 8, file + 16); (file + 160, file + 172)] m1) as MUs2.
        pose proof (wmono_refl psegs m1) as WMs.
        zstep. zstep. rewrite ?sx32_wz by lia. zstep. zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mo end.
        zstep.
        set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1))).
        assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some g1))))
          by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile1; reflexivity).
        destruct (Lown c st1 m1 mo _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
        { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
          pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
        { exact WMs. }
        { exact Hmi1. }
        assert (Hrel2 : gz_rel psegs addr (fun r => zrd (r && bb1)) zri d_tin d_tout i_tin i_tout dblocks iblocks mo
                          file g2).
        { rewrite Efile1.
          apply (rel_hz (file + 8) (file + 176) m1 mo g1 g2 (addr po1 + x_next (g_x g1)) inp1 (addr po1) start1 skip1
                   ni1 (addr po1 + s_nout (g_strm g1)) ti1 to1 how1 eof1 past1 rst1 (s_aout (g_strm g1))
                   (addr po1) start1 skip1 (addr po1) how1 eof1 past1 rst1 (g_size g1) pad01 pad11 p11 p21);
            try reflexivity.
          - exact Hfields1.
          - exact Hmem1.
          - rewrite <- Efile1. exact Hz1.
          - exact Hdisj1.
          - exact Hrng1.
          - exact MUs.
          - exact WMs.
          - rewrite <- Efile1. lia.
          - rewrite <- Efile1. lia.
          - rewrite <- Efile1. exact Hhead1.
          - rewrite <- Efile1. exact Hzs1.
          - destruct Hfields1 as (Hf1 & Hf2' & _ & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
            split; [exact Hf1|]. split; [exact Hf2'|].
            split; [intros _ _; unfold g2; cbn; lia|].
            split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7|].
            split; [intros _; unfold g2; cbn; split; lia| exact (proj2 Hf8)]. }
        assert (Hci2 : CL g2 st1 mo).
        { exists bb1. split; [| split; [exact Hrz1| split; [exact Hbf1| exact Hba1]]].
          split; [unfold g2; apply (ck_same g g1); [exact Hck1| reflexivity ..]|].
          split; [exact Henv2|].
          split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H)))|].
          split; [exact FR1|].
          split; [exact Efile1|]. split; [exact Efd1|]. split; [exact Emode1|].
          split; [exact Hrel2|].
          split; [apply gz_ok_outreset; exact Hok1|].
          split; [split; [intros Hs0; exfalso; exact (Hsz1 Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg1|].
          split; [unfold out_ok; intros _; unfold g2; cbn; lia|].
          split; [exact Hain1|].
          exact (user_src_agree m1 mo sp file g2 Hus1
                   ltac:(intros x Hx; apply (MUs2 x); unfold GZ_OFF_STRM in Hx; cbn; split; [lia| split; [lia| exact I]])). }
        apply evt_done. eapply DF; [exact Hci2| exact Hfc1| exact Hcl1| unfold g2; cbn; lia]. }
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao).
    pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Hpo : exists po, b_ptr (g_out gh) = Some po /\ outp = addr po).
    { destruct Hfields as (_ & Hfo & _). exact (Hfo (conj Hsz (or_intror Hd0))). }
    destruct Hpo as (po & Hpo & Eoutp). subst outp.
    assert (Eo : nxt = addr po + x_next (g_x gh) /\ no = addr po + s_nout (g_strm gh) /\ ao = s_aout (g_strm gh)).
    { destruct Hfields as (_ & _ & Hfx & _ & _ & _ & _ & Hfcl & _).
      split; [rewrite (Hfx (conj Hsz (or_intror Hd0))); [reflexivity|]; intros Hr; rewrite Hmw in Hr;
              unfold GZ_WRITE, GZ_READ in Hr; discriminate|].
      exact (Hfcl Hcl). }
    destruct Eo as (-> & -> & ->).
    assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
    { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Hmw. cbn. lia. }
    assert (Hpo_rng : 0 < addr po /\ addr po + g_size gh < 2 ^ 63).
    { assert (Hin : In (addr po, addr po + zlen (b_data (g_out gh))) (gz_fp addr dblocks iblocks gh))
        by (right; apply (in_fp addr _ (po, zlen (b_data (g_out gh)))); apply in_owned_out; [exact Hsz| exact Hpo]).
      pose proof Hrng as Hr. rewrite Forall_forall in Hr. specialize (Hr _ Hin). cbn [fst snd] in Hr. lia. }
    (* the write-out at 0x185b0 (the two ways in), then PW *)
    assert (WO : forall a0v a2v s3v s8v : word,
       implM psegs (mbind WOt K2) st QD
         (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) a0v
                  (Z_to_bv 64 (s_aout (g_strm gh))) a2v a3' a4' a5' a6' a7' (Z_to_bv 64 (file + 136)) s3v
                  (Z_to_bv 64 (-2)) (Z_to_bv 64 2147483647) (Z_to_bv 64 2147483648)
                  (Z_to_bv 64 (Z.b2z (0 <? (bv_unsigned (gzw flush) + -4) mod 18446744073709551616)))
                  s8v s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 100020) fc' None mm (seg_rom psegs))).
    { intros a0v a2v s3v s8v. unfold implM. apply impl_from_evt.
      zstep. zstep. zstep. brf Kxn.
      - (* x.next >= next_out: nothing to write *)
        assert (Exn : x_next (g_x gh) = s_nout (g_strm gh)) by (rewrite ?unsigned_lit_wrap, ?Z.mod_small in Kxn by lia; lia).
        ileave. unfold WOt. rewrite gbind_mbind.
        apply implM_bind with (Q1 := fun r s' ms' => implM psegs (K2 r) s' QD ms'); [| intros r s' ms' Hr; exact Hr].
        remember gfuel as nf eqn:Enf. destruct nf as [|nf].
        { cbn [gz_wloop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_wloop]. replace (x_next (g_x gh) <? s_nout (g_strm gh)) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite gret_mret. apply implM_ret_bind.
        cbv beta iota. change (0 =? -1) with false. cbv iota.
        pose proof (PW gh st mm) as HP.
        destruct (s_aout (g_strm gh) =? 0) eqn:Eb; rewrite gret_mret; apply implM_ret;
          (eapply HP; [exact Hci| exact Hfc'| exact Hcl]).
      - (* write out [x.next, next_out): errno's cell, then the loop *)
        assert (Hlt : x_next (g_x gh) < s_nout (g_strm gh)) by (rewrite ?unsigned_lit_wrap, ?Z.mod_small in Kxn by lia; lia).
        do 7 zstep.
        ileave. unfold WOt. rewrite gbind_mbind.
        apply implM_bind with (Q1 := fun r s' ms' => implM psegs (K2 r) s' QD ms'); [| intros r s' ms' Hr; exact Hr].
        eapply implM_bind.
        { eapply (WL gfuel gh (set_xnext (s_nout (g_strm gh)) (set_again 0 gh)) st mm po);
            [exact Hci| exact Hfc'| exact Hcl| exact Hpo| exact Hlt| reflexivity| reflexivity]. }
        intros [g1 r1] st1 ms1 (Er1 & Eg1 & ra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 &
                                t31 & t41 & t51 & t61 & F1 & fc1 & m1 & Ems & Hfc1 & Hci1).
        cbn [fst snd] in Er1, Eg1. subst r1 g1 ms1.
        cbv beta iota. change (0 =? -1) with false. cbv iota.
        pose proof (PW (set_xnext (s_nout (g_strm gh)) (set_again 0 gh)) st1 m1) as HP.
        pose proof Hci1 as (bbq & (_ & _ & _ & _ & Efile1 & _ & _ & Hrel1 & _ & _ & _ & _ & _ & _) & _).
        destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                           ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & _).
        unfold GZ_OFF_STRM, zs_head in Hzs1.
        assert (Eao1 : ao1 = s_aout (g_strm gh)).
        { destruct Hfields1 as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (proj2 (Hfcl Hcl)). }
        subst ao1.
        destruct (s_aout (g_strm (set_xnext (s_nout (g_strm gh)) (set_again 0 gh))) =? 0) eqn:Eb; rewrite gret_mret;
          apply implM_ret; zstep; rewrite ?sx32_wz by lia; (eapply HP; [exact Hci1| exact Hfc1| exact Hcl]). }
    unfold implM. apply impl_from_evt.
    zstep. brf Ka.
    - (* avail_out = 0 *)
      ileave. rewrite (proj2 (Z.eqb_eq _ _) Ka). cbn [orb]. apply WO.
    - zstep. brf Kf0.
      + (* Z_NO_FLUSH: no write-out *)
        assert (Hfl0 : flush = 0) by (rewrite gzw_unsigned, Z.mod_small in Kf0 by lia; exact Kf0).
        zstep. ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
        replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; exact Hfl0).
        cbn [orb andb negb]. rewrite gret_mret. apply implM_ret_bind.
        eapply DF; [exact Hci| exact Hfc'| exact Hcl| lia].
      + assert (Hfl0 : flush <> 0) by (rewrite gzw_unsigned, Z.mod_small in Kf0 by lia; exact Kf0).
        zstep. zstep. zstep. zstep. brf Kw.
        * (* Z_FINISH before Z_STREAM_END: no write-out *)
          rewrite (snez_flush4' flush Hfl5), (seqz_prev1' prev ltac:(unfold in_int in Hprev; lia)) in Kw.
          apply lor_b2z_eq0 in Kw. destruct Kw as [Kf4 Kp1]. apply Bool.negb_false_iff in Kf4.
          zstep. ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
          replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; exact Hfl0).
          replace (flush =? Z_FINISH) with true by (symmetry; exact Kf4).
          replace (prev =? Z_STREAM_END) with false by (symmetry; exact Kp1).
          cbn [orb andb negb]. rewrite gret_mret. apply implM_ret_bind.
          eapply DF; [exact Hci| exact Hfc'| exact Hcl| lia].
        * (* write out *)
          rewrite (snez_flush4' flush Hfl5), (seqz_prev1' prev ltac:(unfold in_int in Hprev; lia)) in Kw.
          apply lor_b2z_ne0 in Kw.
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Ka).
          replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; exact Hfl0).
          replace (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)) with true by (symmetry; exact Kw).
          cbn [orb andb negb]. apply WO. }
  (* the loop's entry at 0x18578, on a compressing handle *)
  assert (ENTRY : forall g1 st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8'
                               t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
     CL g1 st mm -> frm0 fc' -> comp_live g1 ->
     implM psegs (gbind gops (gz_dloop gops gfuel gfuel g1 flush Z_OK) KD) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) a0' a1' a2' a3'
                a4' a5' a6' a7' (Z_to_bv 64 (file + 136)) s3' s4' s5' s6' s7' s8' s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 99964) fc' None mm (seg_rom psegs))).
  { intros g1 st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3' s4' s5' s6' s7' s8' t3' t4' t5' t6' F' fc'
           Hci Hfc' Hcl.
    pose proof Hci as (bb & Hci' & Hrz & Hbf & Hba).
    pose proof Hci' as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' &
                       Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    destruct (Houtk' Hcl) as (Hxn & Hao0 & Hnao). pose proof Hcl as (Hsz & Hmw & Hd0).
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    assert (Eao : ao = s_aout (g_strm g1)).
    { destruct Hfields as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (proj2 (Hfcl Hcl)). }
    subst ao.
    rewrite gbind_mbind.
    apply implM_bind with (Q1 := QD); [| intros r s' ms' Hr; exact Hr].
    unfold implM. apply impl_from_evt.
    zstep. zstep. zstep. rewrite ?sx32_wz by lia. zstep. zstep. zstep. zstep. zstep.
    ileave.
    replace (Z_to_bv 64 0) with (gzw Z_OK) by (rewrite gzw_wz; reflexivity).
    eapply DL; [exact Hci| exact Hfc'| exact Hcl| unfold in_int, Z_OK; lia]. }
  (* the body from 0x184e4, with buffers *)
  assert (BODY : forall gh st mm (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' : word)
                        (F' : bvmap 5 word) (fc' : bv 32),
     CI gh st mm -> frm0 fc' -> g_size gh <> 0 ->
     implM psegs (K (gh, 0)) st Q
       (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 file) (gzw flush) a0' a1' a2' a3'
                a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F' (Z_to_bv 64 99816) fc' None mm (seg_rom psegs))).
  { intros gh st mm ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' F' fc' Hci Hfc' Hsz.
    pose proof Hci as (Hck' & Henv' & Hfr' & FR' & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk' & Hain' & Hus').
    pose proof Hok' as (Hhave' & Hnext' & Hpos' & Hmd' & Hfd' & Hsz' & Hwnt' & Hdir' & Hhw' & Hst' & Heo' & Hpa' &
                        Hlv' & Hstr' & Hrs' & Hsk' & Hsk2' & Her2' & Hai' & Hno' & Hao' & Hil' & Hol' & Hpt' & Hpl' & ?Hag).
    unfold in_int in Hmd', Hfd', Hdir', Hhw', Heo', Hpa', Hlv', Hstr', Hrs', Hsk2', Her2'.
    pose proof Hrel' as Hrel''.
    destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    cbv beta iota delta [K]. change (0 =? -1) with false. cbv beta iota.
    unfold implM. apply impl_from_evt.
    zstep. rewrite sx32_wz by lia. zstep. brf Kd.
    - (* compressing (0x18554) *)
      assert (Hd0 : g_direct gh = 0) by (first [exact Kd| apply (mod64_int_eq_l _ 0 Kd); lia]).
      assert (Erst : rst = g_reset gh).
      { destruct Hfields as (_ & _ & _ & _ & Hfrs & _). apply Hfrs. rewrite Emode'. unfold GZ_WRITE, GZ_READ. discriminate. }
      subst rst.
      assert (Hcl : comp_live gh) by (split; [exact Hsz| split; [exact Emode'| exact Hd0]]).
      ileave. rewrite (proj2 (Z.eqb_eq _ _) Hd0). cbn [negb]. rewrite gbind_mbind.
      unfold implM. apply impl_from_evt.
      zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Kr.
      + (* no reset pending: the loop *)
        assert (Hr0 : g_reset gh = 0)
          by (first [exact Kr| apply (mod64_int_eq_l _ 0 Kr); lia| rewrite unsigned_lit_wrap in Kr;
                     apply (mod64_int_eq_l _ 0 Kr); lia]).
        ileave. rewrite (proj2 (Z.eqb_eq _ _) Hr0). cbn [negb]. rewrite gret_mret. apply implM_ret_bind.
        cbv beta iota.
        eapply ENTRY; [| exact Hfc'| exact Hcl].
        exists true. split; [| split; [exact Hr0| split; [intros _; reflexivity| intros E; discriminate E]]].
        eapply cinv_mono; [exact Hci|]. intros S d0 Hz0. cbv beta in Hz0 |- *. rewrite andb_true_r. exact Hz0.
      + (* a reset pending *)
        assert (Hr0 : g_reset gh <> 0) by (intros E; apply Kr; rewrite E; reflexivity).
        zstep. rewrite ?sx32_wz by lia. zstep. zstep. brf Ka.
        * (* no input and Z_NO_FLUSH: 0, the reset still pending *)
          assert (Hof : s_ain (g_strm gh) = 0 /\ flush = 0).
          { rewrite gzw_unsigned, Z.mod_small in Ka by lia.
            apply (lor_eq0_nonneg (s_ain (g_strm gh)) flush ltac:(lia) ltac:(lia)) in Ka. exact Ka. }
          destruct Hof as [Ha0 Hfl0].
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Hr0). cbn [negb].
          rewrite (proj2 (Z.eqb_eq _ _) Ha0).
          replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; exact Hfl0).
          cbn [andb]. rewrite gret_mret. apply implM_ret_bind. cbv beta iota.
          rewrite gret_mret. apply implM_ret. zstep. zstep.
          apply (EPI gh st mm 0); [exact Hci| exact Hfc'| left; reflexivity| exact Ha0| intros _; reflexivity].
        * (* input pending or a flush: deflateReset (a new member), reset = 0, then the loop *)
          assert (Hna : ~ (s_ain (g_strm gh) = 0 /\ flush = 0)).
          { intros [E1 E2]. apply Ka. rewrite gzw_unsigned, Z.mod_small by lia. rewrite E1, E2. reflexivity. }
          assert (Hpi : exists pi, b_ptr (g_in gh) = Some pi /\ inp = addr pi).
          { destruct Hfields as (Hfi & _). exact (Hfi Hsz). }
          destruct Hpi as (pi & Hpi & Einp). subst inp.
          assert (Hpo : exists po, b_ptr (g_out gh) = Some po /\ outp = addr po).
          { destruct Hfields as (_ & Hfo & _). exact (Hfo (conj Hsz (or_intror Hd0))). }
          destruct Hpo as (po & Hpo & Eoutp). subst outp.
          assert (Eo : no = addr po + s_nout (g_strm gh) /\ ao = s_aout (g_strm gh)).
          { destruct Hfields as (_ & _ & _ & _ & _ & _ & _ & Hfcl & _). exact (Hfcl Hcl). }
          destruct Eo as (-> & ->).
          assert (Hol1 : zlen (b_data (g_out gh)) = g_size gh).
          { rewrite (Hol' (conj Hsz (or_intror Hd0))). rewrite Emode'. cbn. lia. }
          ileave. rewrite (proj2 (Z.eqb_neq _ _) Hr0). cbn [negb].
          replace ((s_ain (g_strm gh) =? 0) && (flush =? Z_NO_FLUSH)) with false
            by (symmetry; apply andb_false_iff; destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|E];
                [right; apply Z.eqb_neq; unfold Z_NO_FLUSH; intros E2; exact (Hna (conj E E2))|
                 left; apply Z.eqb_neq; exact E]).
          cbv iota.
          match goal with |- implM _ (mbind _ ?k) _ _ _ => set (K3 := k) end.
          destruct (s_z (g_strm gh)) as [|d|i] eqn:Ez;
            [rewrite gunr_munr; apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]| |
             rewrite gunr_munr; apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros ? ? ? []]].
          pose proof Hz as Hz'. unfold gz_zstate in Hz'. rewrite Ez in Hz'. destruct Hz' as (Hzr & Eti & Eto).
          subst ti to.
          apply implM_bind with (Q1 := fun r s' ms' => implM psegs (K3 r) s' Q ms'); [| intros r s' ms' Hr; exact Hr].
          match goal with |- implM _ _ _ ?P _ => set (Pq := P) end.
          unfold implM. apply impl_from_evt. zstep. zstep. ileave.
          lazymatch goal with
          | |- implM ?sg ?G ?s ?Q ?ms =>
              let e := constr:(gd_reset gops d) in
              let G' := eval pattern e in G in
              lazymatch G' with ?k _ => refine (implM_pure e k s Q ms _) end
          end.
          rewrite <- (gret_mret _ (gd_reset gops d)).
          eapply implM_bind.
          { eapply (Hdreset (owned dblocks iblocks (Some gh)) (addr (g_self gh) + GZ_OFF_STRM) ni (s_ain (g_strm gh))
                      (d_tin d) (addr po + s_nout (g_strm gh)) (s_aout (g_strm gh)) (d_tout d) d (gz_live gh) p1 p2
                      (zkeep gh (addr pi) (addr po) (zlen (b_data (g_out gh))))).
            - pose proof (zkeep_disj gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz Hpi Hpo Ez Hdisj
                            ltac:(lia) ltac:(lia) ltac:(lia)) as HD.
              unfold dstate_fp. exact (disj_all_drop2 _ _ _ _ HD).
            - pose proof (owned_in_live gh pi po d (zlen (b_data (g_out gh))) (zlen (b_data (g_out gh))) Hsz Hpi Hpo Ez
                            ltac:(lia) ltac:(lia) ltac:(lia)) as HO.
              exact (owned_in_drop2 _ _ _ _ HO).
            - exact Henv'.
            - split; [rewrite <- Efile; exact Hzs|]. split; [reflexivity|]. split; [reflexivity|].
              split; [rewrite <- Efile; exact Hzr|]. split; [rewrite <- Efile; reflexivity|].
              apply kx_off_owned. apply zkeep_owned; [exact Hsz| exact Hpi| exact Hpo| lia].
            - rewrite sp_minus by lia. lia.
            - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
              rewrite Z.mod_add by lia. exact Hsp.
            - exact Hfc'. }
          intros d' st1 ms1 Hpost1.
          destruct Hpost1 as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 &
                              F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & HR1).
          subst ms1. destruct HR1 as (Ea0 & Ed & Eti' & Eto' & (p1' & p2' & Hzs1) & Hzr1).
          replace (ret_pc (Z_to_bv 64 99960)) with (Z_to_bv 64 99960) by (apply bv_eq; vm_compute; reflexivity).
          cbv beta. rewrite gret_mret. apply implM_ret.
          assert (Habove1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m1 x = mm x).
          { intros x Hx. apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
          assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -80)
                          [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (rw_cells_agree psegs mm m1 _ _ FR'). intros x Hx. cbn in Hx.
            apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
          assert (Hus_ag : forall bs off, s_src (g_strm gh) = SrcUser bs off -> s_ain (g_strm gh) <> 0 ->
                    forall ua, ni = ua + off -> 0 < ua -> agree_on mm m1 ua (zlen bs)).
          { intros bs off Esrc Ha' ua Eni Hua.
            pose proof Hmem as (_ & _ & Husr & _ & _). specialize (Husr Ha'). rewrite Esrc in Husr.
            destruct Husr as (ua0 & Eni0 & _ & _ & Hua0 & Hub0 & Ho0 & Hob0).
            apply (user_keep_premise mm m1 sp file gh Hus' Habove1 bs off ua Esrc Ha' Hua); [lia|].
            rewrite <- Eni. exact (rw_cells_prefix psegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs). }
          assert (Hrel1 : gz_rel psegs addr (fun _ : bool => zrd true) zri d_tin d_tout i_tin i_tout dblocks iblocks m1
                            file (set_z (ZDef d') gh)).
          { rewrite Efile.
            apply (rel_setz mm m1 gh d d' pi po nxt (addr pi) (addr po) start skip ni (addr po + s_nout (g_strm gh)) how
                     eof past (g_reset gh) (s_aout (g_strm gh)) pad0 pad1 p1' p2' Hcl Hpi Hpo Ez).
            - rewrite <- Efile. exact Hhead.
            - exact Hfields.
            - exact Hmem.
            - exact Hdisj.
            - exact Hrng.
            - exact Hkp1.
            - exact Hus_ag.
            - exact Ed.
            - rewrite Eti', Eto'. exact Hzs1.
            - exact Hzr1. }
          pose proof Hrel1 as Hrel1'.
          destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                              ao1 & pad01 & pad11 & p11 & p21 & Hhead_w & Hzs_w & Hfields_w & Hmem_w & Hz_w & Hdisj_w &
                              Hrng_w).
          unfold gz_head in Hhead_w. unfold GZ_OFF_STRM, zs_head in Hzs_w.
          rewrite <- Efile in Hzs1. unfold GZ_OFF_STRM, zs_head in Hzs1.
          pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
          pose proof (munch_refl [(file + 104, file + 108)] m1) as MUs. pose proof (wmono_refl psegs m1) as WMs.
          zstep.
          (* the handle is [set_reset 0 (set_z (ZDef d') gh)] now *)
          set (g' := set_reset 0 (set_z (ZDef d') gh)).
          assert (Hin_b : In (file, file + 248) (fp_of addr (owned dblocks iblocks (Some gh))))
            by (cbn [owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
          destruct (Lown c st1 m1 m0 _ (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo Henv1) as [Henv2 Hf2].
          { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
            pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
          { exact WMs. }
          { exact Hmi1. }
          assert (Hrel2 : gz_rel psegs addr (fun r => zrd (r && true)) zri d_tin d_tout i_tin i_tout dblocks iblocks m0
                            file g').
          { rewrite Efile.
            apply (rel_hz (file + 104) (file + 108) m1 m0 (set_z (ZDef d') gh) g' nxt1 inp1 outp1 start1 skip1 ni1 no1
                     ti1 to1 how1 eof1 past1 rst1 ao1 nxt1 start1 skip1 no1 how1 eof1 past1 0 ao1 pad01 pad11 p11 p21);
              try reflexivity.
            - exact Hfields_w.
            - exact Hmem_w.
            - (* reset 0 now: the new stream is live *)
              change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile.
              unfold gz_zstate in Hz_w |- *. unfold g'.
              rewrite (gz_live_write (set_reset 0 (set_z (ZDef d') gh)) Emode').
              cbn [set_reset set_z set_strm g_strm s_z g_reset] in Hz_w |- *.
              exact Hz_w.
            - exact Hdisj_w.
            - exact Hrng_w.
            - exact MUs.
            - exact WMs.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. lia.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. lia.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. exact Hhead_w.
            - change (addr (g_self (set_z (ZDef d') gh))) with (addr (g_self gh)). rewrite <- Efile. exact Hzs_w.
            - destruct Hfields_w as (Hf1 & Hf2' & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
              split; [exact Hf1|]. split; [exact Hf2'|]. split; [exact Hf3|]. split; [exact Hf4|].
              split; [intros _; split; [reflexivity| destruct (Hf5 ltac:(cbn [set_z set_strm g_mode]; rewrite Emode';
                                                                     unfold GZ_WRITE, GZ_READ; discriminate)) as [_ Ep]; exact Ep]|].
              split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
          assert (Hci2 : CL g' st1 m0).
          { exists true. split; [| split; [reflexivity| split; [intros _; reflexivity| intros E; discriminate E]]].
            split; [unfold g'; apply (ck_same g gh); [exact Hck'| reflexivity ..]|].
            split; [unfold g'; rewrite owned_reset, (owned_setz gh d d' Ez Ed); exact Henv2|].
            split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Ltrans _ _ _ _ _ _ _ _ _
                             (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H))
                             (Lmono _ _ _ _ _ _ _ [] [] Hf2 Hspm (fun x H => H))))|].
            split; [exact FR1|].
            split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
            split; [exact Hrel2|]. split; [apply gz_ok_reset; [exact Hok'| unfold in_int; lia]|].
            split; [split; [intros Hs0; exfalso; exact (Hsz Hs0)| intros Hdd; first [exfalso; apply Hdd; assumption | match goal with H : fresh_ok _ |- _ => exact (proj2 H Hdd) end]]|]. split; [exact Hmsg'|].
            split; [exact Houtk'|]. split; [exact Hain'|].
            apply (user_src_cell mm m0 sp file g' (Z_to_bv 64 ni) Hus').
            - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb).
            - pose proof (rw_cells_bytes_at psegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
              apply bytes_at_app in Hb. exact (proj1 Hb). }
          apply evt_done. unfold Pq. cbv beta delta [K3]. cbv iota.
          eapply ENTRY; [exact Hci2| exact Hfc1| exact Hcl].
    - (* a direct write: the pending input written out (0x184ec) *)
      assert (Hdn : g_direct gh <> 0) by (intro E; apply Kd; rewrite E; reflexivity).
      ileave. rewrite (proj2 (Z.eqb_neq _ _) Hdn).
      unfold implM. apply impl_from_evt.
      zstep. rewrite sx32_wz by lia. zstep. brf Ka.
      + (* nothing pending: 0 *)
        assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia]).
        ileave. remember gfuel as nf eqn:Enf. destruct nf as [|n].
        { cbn [gz_direct_loop]. rewrite gunr_munr. apply implM_unr. }
        cbn [gz_direct_loop]. rewrite Ha0. change (0 =? 0) with true. cbv beta iota.
        rewrite gret_mret. apply implM_ret.
        zstep. zstep.
        apply (EPI gh st mm 0); [exact Hci| exact Hfc'| left; reflexivity| exact Ha0| intros _; reflexivity].
      + assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity]).
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        ileave. eapply DIRL; [exact Hci| exact Hfc'| exact Hsz| exact Hdn| exact Ha|].
        pose proof (rw_cells_bytes_at psegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
        apply bytes_at_app in Hb. exact (proj1 Hb). }
  (* the prologue: the frame, the size test *)
  pose proof Hrel as Hrel0. rewrite Hfile in Hrel0.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. clear Hzs Hfields Hmem Hz.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (Hcstk CWrite). carve_frame 80%nat Hst.
  unfold implM. apply impl_from_evt.
  do 11 zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end.
  zstep.
  (* gz_comp's frame and the handle, after the pushes *)
  assert (HenvP : forall O, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
                  mem_inv psegs m0 -> env c s m0 O (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo).
  { intros O HO HMU HWM HMI. eapply (Lpush c s m m0 O sp _ tp lo HO); [rewrite sp_minus by lia; lia| |exact HWM| exact HMI].
    eapply munch_weaken; [| exact HMU]. intros x Hx. destruct Hx as [Hx1 _]. split; [exact Hx1| exact I]. }
  assert (Hrel1 : gz_rel psegs addr (fun r => zrd r) zri d_tin d_tout i_tin i_tout dblocks iblocks m0 (addr (g_self g)) g).
  { apply (gz_rel_keep m m0 g); [exact Hrel0| lia| |].
    - eapply disj_all_keeps; [exact MU| exact WM|]. unfold gz_fp. refine (Forall_impl _ _ Hss_all).
      intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *. split; [lia| exact I].
    - rewrite <- Hfile. apply (user_keep_premise m m0 sp file g Huser). intros x Hx. apply MU. cbn. split; [lia| exact I]. }
  assert (Hus1 : user_src psegs m0 sp file g).
  { apply (user_src_agree m m0 sp file g Huser). intros x Hx. apply MU. cbn. unfold GZ_OFF_STRM in Hx. split; [lia| exact I]. }
  rewrite sx32_wz by lia. brf Ksz.
  - (* buffers allocated: the body *)
    assert (Hsz : g_size g <> 0) by (intro E; apply Ksz; rewrite E; reflexivity).
    ileave. rewrite (proj2 (Z.eqb_neq _ _) Hsz). rewrite gbind_mbind, gret_mret. apply implM_ret_bind.
    eapply BODY; [| exact Hfc| exact Hsz].
    split; [apply ck_refl|].
    split; [exact (HenvP _ Henv MU WM Hmi)|].
    split; [exact (Lloc c s m m0 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))|].
    split; [exact FR|].
    split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [rewrite Hfile; exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|]. split; [exact Houtok|].
    split; [exact Hain31| exact Hus1].
  - (* no buffers yet: gz_init, then the body (or -1) *)
    destruct (proj1 Hfresh Ksz) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    ileave. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Ksz). rewrite gbind_mbind.
    unfold implM. apply impl_from_evt.
    zstep. zstep.
    ileave. eapply implM_bind.
    { eapply (Hinit g file Ksz Hmode Hain0 Hz0 Hout0 Hmsgok).
      - exact (HenvP _ Henv MU WM Hmi).
      - split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; exact Hrel1]| exact Hok].
      - rewrite sp_minus by lia. lia.
      - rewrite sp_minus by lia. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [g0 r0] st0 ms0 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
                       F0 & fc0 & m1 & Ems & Hfc0 & Henv1 & Hfr1 & Hkp1 & HR1).
    subst ms0. cbn [fst snd] in Henv1, HR1.
    destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                     & Esrc0 & Edir0 & Esw0).
    subst b0.
    replace (ret_pc (Z_to_bv 64 99808)) with (Z_to_bv 64 99808) by (apply bv_eq; vm_compute; reflexivity).
    assert (FR1 : rw_cells psegs m1 (bv_unsigned sp + -80)
                    [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree psegs m0 m1 _ _ FR). intros x Hx. cbn in Hx.
      apply (Labove _ _ _ _ _ _ _ x Hfr1); [rewrite sp_minus by lia; lia| exact I]. }
    pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
    assert (Hci1 : CI g0 st0 m1).
    { split; [apply (ck_ain0 g g0 Ksz Epos0 Eseek0 Eskip0 Edir0 Esrc0 Esw0); rewrite Eain0; exact Hain0|].
      split; [exact Henv1|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lloc c s m m0 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia]))
                       (Lmono _ _ _ _ _ _ _ [] [] Hfr1 Hspm (fun x H => H)))|].
      split; [exact FR1|].
      split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
      split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|]. split; [exact Houtk1|].
      split; [rewrite Eain0; lia|].
      intros bs off ua _ Ha. exfalso. apply Ha. rewrite Eain0. exact Hain0. }
    destruct Hr0 as [[-> Hsz0] | ->].
    + (* gz_init gave the buffers *)
      unfold implM. apply impl_from_evt.
      zstep. zstep. first [if_lit | idtac].
      ileave. eapply BODY; [exact Hci1| exact Hfc0| exact Hsz0].
    + (* gz_init failed: -1 *)
      change (K (g0, -1)) with (gret gops (g0, -1)). rewrite gret_mret. apply implM_ret.
      zstep. zstep. first [if_lit | idtac].
      apply (EPI g0 st0 m1 (-1)); [exact Hci1| exact Hfc0| right; reflexivity| rewrite Eain0; exact Hain0
                                 | intros E; exfalso; exact (E Ksz)].
Qed.

Theorem gz_comp_ok :
  gz_comp_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof. apply gz_comp_stmt2_weak. exact gz_comp_ok2. Qed.

End Comp.
