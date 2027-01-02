(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzCallees
     GzDeflCalls GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzInit GzHead14 GzErrno14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzComp () := KReplay.lz_vm "#$%PI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C!t?g;GzContracts5gz_ok!s}t:err_result!uG,4Init5Logic2ex!ua/!s@$9Datatypes6option!sH>4prod!sF?li!vk1!tJ-3and!sA:2eq!w&j!xC&7set_msg!szterr!szo8set_have!v59or!v5q;Z_MEM_ERRORK!{W?1!tDo6x!uY$!syo3g_x!|Kt6in_intC!wQ78eq_ind_rC56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3pow!wR@2!sD=8positive!sKI3!sKG!xisnex!us>mul!t>pg_siz!wO=3opp!yNt7POS_MAX!u?o5x_pos!v9rmod!}<p4g_fd!trrwant!#6`og_direc!s{p5g_how!#9Sog_star!ttseof!wfrpast!uorleve!~dp:g_strategy!tyrreset!#4_rkip!syseek!#C&<bool00!#5z<eqb!zEs!#Alp5s_ain!vRstrm!syps_nou!yCqs_aou!#@/83no!}NqGZ_READ!szo4zle!w}qb_data!trpg_!yqj5GzRel8out_li!#F}p5g_ou!#OH,5Lists7ListDef6Forall00C!~a;3sn!#=Nrpath!#6kqagainK!#PY;1!#4p;>pow_pos_nonneg!#Mr74True!#5\=:pow!sf&K!#Qi:1!#6b;:comparison!t2>7!sL%eK!#7Q;list01I4!sg&9micromega:ZM!s1';!s|%!w6$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#:?<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#MX-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#=`@1!sxA=!sx0C!xo<4fi!t9>!{7/2!yz@2!y\F8!sJF5!w{E!t9G!wx=!#^+&!uEA3!tUE!txF6!sIE7!#U[=N!ts8!z^65!#3QA!sm7!#3Q:!tAE5Psatz!uS8!sO84!u|>3Pol01!#XW?3!t6K2!u|<3nat!sEC1!vBN!#3=I1!zgF7!#:E75False!#7AG6!#<mn9set!#L\$!v+N!wgL5!sOK7!uJtxnex!#V_pset!#I`s!s{$aout!#oPq_z00C:!syc3GzP6GzComp4Comp2ck!s{u7ck_sam!#G^o:in_advanc!#H]pset_z!#F|oout_put!vuu6ck_adv!yno6gz_src!#nip5s_src!#RI77and_i!#L0p!~z$again!#H|;6modulo!#Y-<ltb!sC=add!#BZ'!sC&:!s,%_dec;Z_lt_le_dec!#8V16Specif7sum!#ZWA:mod_unique!#?UD3!vy86!#oM$!#EHA2!sb<sym!#L\<eqb_neq!sc85proj2!wB=ltb_g!#lF<9mod_small!si=eq_decC45stdpp9bitvector;definitions;bv_unsigne!yui!#m>-3gzw!~/u<gzw!u&+".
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#2QWp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000p,3ptrp,2DSp,2ISO3S10Q10g001CS11g001aS12!sN3f2O4S13g0038!sB43f1f2O6g004TS14Q11!s%$!s/,g004ng005P!sb%g0060S15Q11O1O2O1S16Q16g006PS17g006kS18Q10f6g007ES19!tD40g008YS1:!s@41g009mS1;!u<5f7O5!s$$3Q!t6$;BS1<Q18Q11f1f!s=$!s2%g00;\S1=O3S1>O2Q!sL+2g00=4S1?O3S1@!s;/RS1Ag00>eS1B!tH47O4O1O3O2O2O2i204msg'pB0120O2i214err!s6%1O2i225have!s7%2g00@5S1Cf3O1Q!wb65O4pB1000f0!w?2Q!vv$Q17!tv$0f8Q!vg7Q!vb7Q!v]89!v]-!v2,1f7O3Q!vF+!v4+Q1AQ!v&69!v&/!uz'!ur'!u5?9!u5a3f:!u5:8!u5/!s:$3Q!xP%D!s6,!uB8:!uB=Q1Cf7!wx99!wx5!u`1;!u`a5f<!u`::!u`45!u`&E!s6,!u`8<!u`7!u16<!u1L2!u176f=!u182f;!}T+2Q1=O3!u;/6!u;&F!s6,!u;8=!u;5Q1Cf;!wm9=!wm/!uY->!uYL4!uY78f?!uY84f=!uY+4!uY48!uY$!s3,!uV8?!uV/!u#,?!u#71!u#75!u#79f@!u#85f>!t`+5!u#49!u#/9!u#:@!u#,Q1Cf?!wO9A!wO/!uH$A!uH73!uH77!uH7;fB!uH'g00AMS1GQ10!sz74!sz78!sz7<fC!sz%!sp$!vE-9fB!u~/!vE$S1H!sG,=!vH/=!vH:D!vH'S1I!vK%CO1Q13!v7%!s+%i232!#9M%!wp18fA!yR/!wp2<!tN/<!tN:C!wp/7Q1HQ1I!tT+!wy4!vi77!vi7;!vi7?fF!we&!xf-!t|';fD!t{+;!uB4@!uB/@!uB:G!uB'Q1CfFO1fF!z47IO4!u`$7g00AkS1JQ1?!sw:JO4S1KO1S1LO2g00BGS1MQ1Lg00BcS1Ng00C@S1Og00C^S1Pg00DCS1QO1O1S1RQ!s@$DhS1SQ!s%,!sD&TO1S1UO1S1VO1S1WO2S1X!wM+7Q!tf$g00EMS1YQ!tT%ZO2!s>$Zg00F`S1[Q1Rg00G=S1\!u39]O2S1^!s}0g00HPS1_g00HmS1`O1g00JFS1a!t4&b!t4&bQ1`!s`+Cg00KXS1c!t69dO1!sM+LkS1e!sM7!sJ&!uR&Q1]O2Q1MQ1]Q!up4OQ1P!s%'!vO&fO1S1gO1S1hg00N<S1i!tZ9j!u6&j!sm1!s%5SQ!wB%kO1!s$5S1l!us0OOS1m!uL>Cg00PdS1n!upEg00R6S1o!u59p!v4&pQ1NQ!y[$Q1kO1S1qO2S1r!tc0SJS1s!tcBT\S1t!sJBUoS1u!sJBWCS1v!sJBXZS1w!uwHYnS1x!uw9y!uw&yQ!ud-8Q11g00[AS1z!s]7g00\TS1{!sM%]4S1|!sh$?O2!z&$O!y^$n010!s#$20000!#;>%Cg00]QS1}!u/H^cS1~!sJ,g00`5S20!uA821O3S2!u9$MQ22!x?-!z?%g!z#$23O1S24O2S25!~_6aHS26!t#,Q!s{%7!{K%27Q!~=1!s^,b[S28!s^49!t[&9Q!t;%g00cnS2:!w$%Q1dg00dGS2;O3O1!t0$!sj0!u^5KO4O3Q1[!uP$\!sE7S2<!#Bv$1000!tx%!t>,]Q1?!t9%!xP&e[S2=!s1%flS2>!sx%g00h?S2?!tM8!uu$[Q!xk$Q1|Q!#4S5KO4Q2;O2S2@!xz'Q1R!x}1Q!tv$!#<h%!#8n$iPS2A!xI7!u5&!tx$Q!ts-jdS2B!tsE2@!xw'!zS4!tT6l6S2C!#MU&7!|&$?f!vh$Mf0!#5;/23!#4o'2O2i241cpB0124S2Dg00lWS2E!tl%Q!#TV%g00m4S2F!{b83S2G!|3&M!ub'GO2Q24O2!|F%nGS2H!|F9O2!s$Q!#?UI<!#?U6@!#?U6DfK!#?U&f0!|$+!#>%9LO4O1S2I!|,&I!#:14?Q1Y!s`7MO4S2JO1S2K!}J&K!{u=!sS$LO2S2M!t,2_Q1`O1Q1aQ!ss%N!ss&N!#<t/!{B7!sz$O!#7+&Q!#<j5M!#<j32L!u_&L!u_5hQ!#<H5!t3$P!tb&PQ!#;c-Q!#;^5!t@,CQ!#;Y5!t_5!#;T5!tA$Q!tv&Q!#8[-CQ!#;<5!tA0t!sEAu!sEAv!sEAw!uFGx!uF9R!uF&R!#:{2Q!#:v5MO4!#5++2R!#:lHQ!#:g5!tn6!#:b,!#7}6!t{$SO3S2T!u$&TQ!#:=4Q!#:80!sV$U!y;&UQ!{J1!sY+8!sY4V!t1&V!t1'!#8n'2OQ!#:%LNO4S2WO3S2X!}8=!sK$YO2S2Z!#:292L!#:2/!#831Q!#9{5N!#9{H!tI$[!#9~%\!#9~=Y!#8P/Q!#9y5M!#9y9Q!#9t5!tl42\!#9t=!tJ3C!sX$DQ!#9/2Q!#9&5M!#9&$]!#9&2]!#9&+Q!#8}5M!#8}X!#7@C!w6$^O1S2_!zR&_Q2ZO!#6v;!sQ$`!sQ&`!#6v02[!#6_>N!#6_4Y!{:&Y!#6_I!t{$a!tK&a!#6_CN!#6_@N!#6_F!tA$b!tv&b!#6_CN!#6_@N!#6_@N!#6_@N!#6_@N!#6_F!uF$c!uF&c!#6_FN!#6_/c!#6_\N!#6_AWO3S2d!ti&d!#6HD!sV$e!x|&e!zt2!sY+X!sw&X!#664[!#66MO!#I9@OO4S2fO!#I9:2Y!#6,RO!#6,HO!#I&'g!#6&=f!#6&CN!#6&M!ti42g!#6&=f!#6&]N!#6&$h!#6&2h!#6&@N!#6&T!#H#I@!#H#6D!#H#6HfO!#H#7!#7'7PO4O1S2i!{2&i!y~=P!wB%O!#7D8!t%6Q!t%%!#[6%2j!#GPCQO4S2k!#7o>Q!}~5\!sm9l!}2&l!#8-I!s[$m!ty&m!#8-CQ!#8-@Q!#8-F!tA$n!tv&n!#8-CQ!#8-@Q!#8-@Q!#8-@Q!#8-@Q!#8-F!uF$o!uF&o!#8-FQ!#8-/o!#8-\Q!#8-A0!t{9pO3S2q!u$&q!#8ED!sV$r!y;&r!|9&2l!{}1!sa+8!sa4s!t9&s!#8_4k!#8_MRO4S2tO3S2u!}e=!sK$vO2S2w!#8h:l!#8hRR!#8hH!tI$x!#8k%y!#8k=v!#8kCQ!#8kM!tl42y!#8k=v!#8k]Q!#8k$z!#8k2z!#8k@Q!#8kV!#6jHR!#6j${!zZ&{!#GD1x!#6S>R!|K42v!zg&v!#6<I!x`$|!tK&|!#6<CR!#6<@R!#6<F!tA$}!tv&}!#6<CR!#6<@R!#6<@R!#6<@R!#6<@R!#6<F!uF$~!uF&~!#6<FR!#6</~!#6<\R!#6<AtO3S3!#cW$Q30!#5}D!sV$1!x|%31Q2wO!#5u6u!ub&u!#5c4x!#5cMS!#GD@SO4S3!|Y$!#5Z8v!#5ZRS!#5ZHS!#GD&33!#5W<!tg$!#5W@R!#5WM!ti433!#5W<!tJ4!#5WNRO4O3S34!#5W134!#5W@R!#5WR!#GBID!#GB6H!#GB6LfS!#GB4!#6X?TO4O1S35!{5&5!#FDCUO4S36!#6o>U!|~5\!sm97!}'&7!#7-I!s[$8!ty&8!#7-CU!#7-@U!#7-F!tA$!#te%39!#7-CU!#7-@U!#7-@U!#7-@U!#7-@U!#7-F!uF$:!uF&:!#7-FU!#7--3:!#7-\U!#7-A0!t{9;O3S3<!u$&<!#7EC!sV%=!y;&=!#69%37!}$'!#7M18!sa4>!t9&>!#7_336!#7_MVO4S3?O3S3@!#7e<!sK$AO2S3B!#7h937!#7hRV!#7hH!tI$C!#7k%D!#7k=A!#7kCU!#7kM!tl43D!#7k=A!#7k]U!#7k$E!#7k2E!#7k@U!#7kT!{W$3C!#5j>V!{b43A!y~&A!#5SI!ww$F!{>&F!#5SCV!#5S@V!#5SF!tA$G!tv&G!#5SCV!#5S@V!#5S@V!#5S@V!#5S@V!#5SF!uF$H!uF&H!#5SFV!#5S/H!#5S\V!#5S@!#30$!#~>%3I!#5<D!sV$J!x|&JQ3BO!#5453@!sw&@!#4z4C!#4zMW!#E[@WO4S3KO!#E[:3A!#4qRW!#4qHW!#E['L!#4n=K!#4nCV!#4nM!ti43L!#4n=K!#4n]V!#4n$M!#4n2M!#4n@V!#4nP!#EYIH!#EY6L!#EY6PfW!#EY-!#Dr7X!~&/!#6'4Y!|:5\!sK7S3N!{F&N!#6BI!s[$O!|D&O!#6BCY!#6B@Y!#6BF!tA$P!tv&P!#6BCY!#6B@Y!#6B@Y!#6B@Y!#6B@Y!#6BF!uF$!$/>%3Q!#6BFY!#6B/Q!#6B\Y!#6B@!#4g5!t{$RO3S3S!u$&S!#6YD!sV$T!y;&T!#Do&N!|>'!#Do>!sa$U!t9&U!#6s3!{q6Y!#4r$!#7/IZO4S3VO3S3W!#75<!sK$XO2S3Y!#78:N!#78RZ!#78H!tI$Z!#7;%[!#7;=X!#7;CY!#7;M!tl43[!#7;=X!#7;]Y!#7;$\!#7;2\!#7;@Y!#7;R!#5q:Z!{i43!#|u%3X!#5ZI!wj$]!{E&]!#5ZCZ!#5Z@Z!#5ZF!tA$^!tv&^!#5ZCZ!#5Z@Z!#5Z@Z!#5Z@Z!#5Z@Z!#5ZF!uF$_!uF&_!#5ZFZ!#5Z/_!#5Z\Z!#5Z@!~{%`!ti&`!#5CD!sV$!$1o%3aQ3YO!#5;53W!sw&W!#Dv4Z!#4mM[!#Dv@[O4S3bO!#Dv;X!#4dR[!#4dH[!#Dv'c!#4a=b!#4aCZ!#4aM!ti43c!#4a=b!#4a]Z!#4a$d!#4a2d!#4a@Z!#4aN!#DtIL!#Dt6P!#Dt6Tf[!#Dt1!#5b4\!{q5!yj5]O4S3e!z}&e!#5yI!s[$f!{{&f!#5yC]!#5y@]!#5yF!tA$g!tv&g!#5yC]!#5y@]!#5y@]!#5y@]!#5y@]!#5yF!uF$h!uF&h!#5yF]!#5y/h!#5y\]!#5y@!#4F5!t{$iO3S3j!u$&j!#68D!sV$k!y;&k!#DU&e!{w'!#DU>!sa$!$19%3l!#DUF]!#DUO^O4S3mO3S3n!#6l<!sK$oO2S3p!#6o:e!#6oR^!#6oH!tI$q!#6r%r!#6r=o!#6rC]!#6rM!tl43r!#6r=o!#6r]]!#6r$s!#6r2s!#6r@]!#6rP!#=8-!$3_%3o!#59I!wI$t!z|&t!#59C^!#59@^!#59F!tA$!#{]%3u!#59C^!#59@^!#59@^!#59@^!#59@^!#59F!uF$!$+y%3v!#59F^!#59/v!#59\^!#59@!~Z%w!ti&w!#4zD!sV$x!x|&xQ3pO!#4r53!$<{%3n!#D44q!#4LM_!#D4@_O4S3yO!#D4;o!#4CR_!#4CH_!#D4'z!#4@=y!#4@C^!#4@M!ti43z!#4@=y!#4@]^!#4@${!#4@2{!#4@@^!#4@L!#D2IP!#D26T!#D26Xf_!$Hw7!yI5`O4S3|!z\&|!#5XIaO4S3}!{Z&}!#5XCa!#5X@a!#5XF!tA$!$4s%3~!#5XCa!#5X@a!#5X@a!#5X@a!#5X@a!#5XFaO4S4!$5P%40!#5XFa!#5X-40!#5X\aO!#CkR!t{$1O3S42!u$&2!#5oC!sV%3!y;%4!#4c=!t'$4!{o'!#D&=!sx%5!tP&5!#D&Fa!#D&ObO4S46O3S47!t}=!sK$8O2S49!#6e944!#6eRb!#6eH!tI$:!#6h$4;!#6h<48!#6hCa!#6hM!tl44;!#6h<!tJ4!#6hNaO4O3S4<!#6h14<!#6h@a!#6hN!#50@!w%$!$/$%4=!#50Cb!#50@b!#50F!tA$!$/`%4>!#50Cb!#50@b!#50@b!#50@b!#50@b!#50F!uF$?!uF&?!#50Fb!#50/?!#50\b!#50@!~:%!#}o%4@!#4qD!sV$A!x|&AQ49O!#4R54!$<9%47!#4@3!}c%!#4+Ic!#Cb@cO4S4BO!#Cb:48!#3{Rc!#3{Hc!#Cb&4C!#3x=B!#3xCb!#3xM!ti44C!#3x=B!#3x]b!#3x$D!#3x2D!#3x@b!#3xJ!#C`IT!#C`6X!#C`6\fc!#C`4!#4y7dO4S4E!z{&E!#4yCe!#4y@e!#4yFeO4S4F!{u&F!#4yCe!#4y@e!#4y@e!#4y@e!#4y@e!#4yF!uF$!$7'%4G!#4yFe!#4y/G!#4y\eO!#C'R!t{$HO3S4!$4z%4!$4zD!sV%!$4z%4J!#4+<!t'$K!{:'!#C'>!sx$!%3'%4L!#C'Fe!#C'OfO4S4MO3S4N!t}=!sK$OO2S4P!#6-:K!#6-Rf!#6-H!tI$Q!#61%R!#61=O!#61Ce!#61M!tl44R!#61=O!#61]e!#61$S!#612S!#61@e!#61L!#4Q:f!#4Q@f!#4QF!we$!%4H%4T!#4QCf!#4Q@f!#4Q@f!#4Q@f!#4Q@f!#4QF!uF$!$/]%4U!#4QFf!#4Q/U!#4Q\f!#4Q@!}[%!%7H%4V!#4:D!sV$W!#4:%WQ4PO!#3s54!$9n%4N!#BL4Q!#3MMg!#BL@gO4S4XO!#BL;O!#3DRg!#3DHg!#BL'Y!#3A=!$1yDf!#3AM!ti44Y!#3A=!$1y^f!#3A$Z!#3A2Z!#3A@f!#3AH!#BJIX!#BJ6\!#BJ6`fg!#|81!#4B4h!#4B@i!#4BFiO4S4[!{>&[!#4BCi!#4B@i!#4B@i!#4B@i!#4B@i!#4BF!uF$\!uF&\!#4BFi!#4B/\!#4B\iO!#AmR!t{$]O3S4!$5|%4^!#4YD!sV$!%>Z%4_!#3M<!t'$`O2O!#AmC!sx$a!tP&a!#AmFi!#AmOjO4S4bO3S4c!t}=!sK$dO2S4e!#5O:`!#5ORj!#5OH!tI$f!#5R%!%7]=4d!#5RCi!#5RM!tl44!%7]=!tJ4!#5RNi!#5R$!%7]24!%7]Ai!#5RJ!#40:j!#40F!wD$i!z<&i!#40Cj!#40@j!#40@j!#40@j!#40@j!#40F!uF$!$,g%4j!#40Fj!#40/j!#40\j!#40@!}:%k!ti&k!#3qD!sV$l!#3q%lQ4eO!#AL6!%F;%4c!#AL4f!#3+Mk!#AL@kO4S4mO!#AL;d!~{Sk!~{Ik!#AL'n!~x>m!~xDj!~xN!ti44n!~x>m!~x^j!~x%o!~x3o!~xAj!~xG!#AJI\!#AJ6`!#AJ6dfk!#AJ1!#3y4l!#3yFmO4S4!%ta%4p!#3yCm!#3y@m!#3y@m!#3y@m!#3y@m!#3yF!uF$!%=H%4q!#3yFm!#3y/q!#3y\m!#A'S!t{$rO3S4!%>7%4s!#48D!sV$!$4f%4t!#3+<!t'$uO2O!#A'C!sx$!$1}%4v!#A'Fm!#A'OnO4S4wO3S4x!t}=!sK$yO2S4z!#5-:u!#5-Rn!#5-H!tI${!#51%|!#51=!$/aDm!#51M!tl44|!#51=!$/a^m!#51$}!#512}!#51@m!#51H!#3g@!v{$!$+`%4!$+`Dn!#3g@n!#3g@n!#3g@n!#3g@n!#3gFnO4S5!$+`%5!$+`Gn!#3g-5!$+`]n!#@bAwO3S51!ti&1!#3PD!sV$!sI$JQ52Q4zO!#3154x!x&&x!#@b4{!~cNo!#@b@oO4S53O!#@b;y!~ZSo!~ZIo!#@b&54!~W=!tg$!~WAn!~WN!ti454!~W=!tJ4!~WOn!~W$55!~W255!~WAn!~WE!#@`I`!#@`6d!#@`6hfo!$;27!#3X4pO4S56!{M&6!#3XCq!#3X@q!#3X@q!#3X@q!#3X@q!#3XFqO4S5!$$L%57!#3XFq!#3X/7!#3X\q!#@AS!t{$8O3S5!%=i%59!#3oC!sV%:!#3o%:!~c=!t'$;O!#9N/!#@A7!sx%!%:q%5<!#@AFq!#@AOrO4S5=O3S5>!t}=!sK$?O2S5@!#4e95;!#4eRr!#4eH!tI$A!#4h%B!#4h=?!#4hCq!#4hM!tl45B!#4h=?!#4h]q!#4h$C!#4h2C!#4h@q!#4hF!#30:r!#30@r!#30@r!#30@r!#30@r!#30F!xd$D!{\&D!#30Fr!#30/D!#30\r!#30@!|:%E!ti&E!~qE!sV$!%<z%5FQ5@O!~R65!$<>%5!%Dx4!{c%!~+Js!#?b@sO4S5GO!#?b:5?!}{Ss!}{Is!#?b'H!}x>G!}xDr!}xN!ti45H!}x>G!}x^r!}x%I!}x3I!}xAr!}xC!#?`Id!#?`6h!#?`6lfs!#YB1!~y5t!~yAu!~yAu!~yAu!~yAu!~yGuO4S5J!|=&J!~yGu!~y0J!~y]u!#?'S!t{$KO3S5!$3h%5L!#38D!sV$M!#38%M!~+=!t'$!%3rF!sx%O!tP&O!#?'Fu!#?'OvO4S5PO3S5Q!t}=!sK$RO2S5S!#4-:!%3rSv!#4-H!tI$T!#41%U!#41=R!#41Cu!#41M!tl45U!#41=R!#41]u!#41$V!#412V!#41@u!#41D!~g;v!~gAv!~gAv!~gAv!~gG!xC$!%-+%5W!~gGv!~g0W!~g]v!#>bA!{q$!%6k%5X!~PE!sV$Y!~P&YQ5SO!#>b6!%B$%5Q!#>b4T!}cNw!#>b@wO4S5ZO!#>b;R!}ZSw!}ZIw!#>b'!%>K=!tg$!}WAv!}WN!ti45[!}W>Z!}W^v!}W%!%>K25!%>KAv!}WA!#>`Ih!#>`6l!#>`6pfw!#>`1!~X5x!~XAy!~XAy!~XAy!~XGyO4S5!&jr%5]!~XGy!~X0]!~X]y!#>AS!t{$^O3S5!%>D%5_!~oE!sV$!&Ho%5`!}c=!t'$aO2O!#>AC!sx$!&G%%5b!#>AFy!#>AOzO4S5cO3S5d!t}=!sK$eO2S5f!#3e:a!#3eRz!#3eH!tI$g!#3h%h!#3h=e!#3hCy!#3hM!tl45h!#3h=e!#3h]y!#3h$i!#3h2i!#3h@y!#3hB!~F;z!~FAz!~FAz!~FG!wz$!$/|%5!$/|Gz!~F0!$/|]z!#=xA!{P$!$/|%5!$/|D!sV%!$/|%5lQ5fO!#=x6!&MN%5d!#=x4g!}BN{!#=x@{O4S5!$/|<5!%7qS{!}9I{!#=x'!$/|=5!$/|Dz!}6N!ti45!$/|=5!$/|^z!}6%!$/|25!$/|Az!}6?!#=vIl!#=v6p!#=v6tf{!#=v1!~75|!~7A}!~7A}!~7G}O4S5!$0Z%5p!~7G}!~70p!~7]}!#=WS!t{$qO3S5r!u$&r!~NE!sV$s!~N&s!}B=!t'$tO2O!#=WC!sx$!%;Y%5u!#=WF}!#=WO~O4S5vO3S5w!t}=!sK$xO2S5y!#3D:t!#3DR~!#3DH!tI$z!#3G%{!#3G=x!#3GC}!#3GM!tl45{!#3G=x!#3G]}!#3G$|!#3G2|!#3G@}!#3G@!}};~!}}A~!}}G!wY$!&Dg%5}!}}G~!}}0}!}}]~!#=6A!{/$!$0[%5~!}fEvO3S6!{2$JQ60Q5yO!#=66!%A]%5w!#=64z!|yMp+01@!#=9?!sH&S6!xG$!|v9x!|vR!tD'!|yE!sP&!|y%62!|y=!tm$!|yA~!|yM!to862!||=!tM4!||O~!||$63!||263!||A~!||=!#=CIp!#=C6t!#=C6x!v0%!#=F0v!vU7A!~'@p+01B!~-F!sN&S6!uu$MQ64!~1F!s[&!yf,64!~4\!tw:!#=6@!u++5O3S6!$/T%66!~QD!sV%!'8l%67!}B@!t-$8O2O!#=<B!s{%!$+_%69!#=<E!v^'!#3DOCO4S6:O3S6;!u-@!sN$<O2S6=!#3M968!#3MUC!#3MK!tO$>!#3P%?!#3P=<!#3PB!y~+!#3SL!tu46?!#3S=<!#3S\!zv'3S6@!#3V2@!#3V?!{X+O!#3Y9!~1>C!~1J!wJ$!&>@%6A!~1JC!~10A!~1`C!~1A!{/%B!to&B!}oE!sV$C!}o&CQ6=!}M76;!sw&;!};4!zO%!||MD!#=BCDO4S6DO!#=B:6<!|sVD!|sLD!#=B'E!|p>D!|pGC!|pQ!tr46E!|p>D!|paC!|p%F!|p3F!|pDC!|p;!#=IIt!#=I6x!#=I6|!v4%!#=I0!}t8E!}tJFO4S6!%79%6G!}tJF!}t0G!}t`F!#=#V!u+$HO3S6!%7B%6!%7BD!sV%!%7B%6J!}#@!t-$!%7EF!s{%!$&[%6L!#=#IF!#=#RGO4S6MO3S6N!u-@!sN$OO2S6!%7N:6K!#32UG!#32K!tO$!%7T%6R!#35=O!#35FF!#35P!tu46!%7Z=6O!#35`F!#35$!%7]26S!#35CF!#35<!}eD!v~$!%6m%6T!}eJG!}e0T!}e`G!#<[A!zc$!%6>%6U!}KE!sV$V!}K&VQ6!%4S76!%4S%6!%4S46Q!|XQH!#<[CHO4S6WO!#<[;O!|OVH!|OLH!#<['X!|L>W!|LGG!|LQ!tr46X!|L>W!|LaG!|L%Y!|L3Y!|LDG!|L9!#<YIx!#<Y6|!#<Y5p+01A!v5%!$X[6!}S8IO4S6Z!zi&Z!}SJJ!}S/!s~9!sI$!}j^J!#<QVJO4S6[O3S6!%4$%6\!~+E!sV$!&Bo%6]!|u@!t-$^O!#<QE!s{$!$$k%6_!#<QIJ!#<QRKO4S6`O3S6a!u-@!sN$bO2S6c!#3$:^!#3$UK!#3$K!tO$d!#3'%e!#3'=b!#3'FJ!#3'P!tu46e!#3'=b!#3'`!'d$$6f!#3'2f!#3'C!'c~9!}BCK!}BEK!}BbK!#<-A!z@$!&<'%6g!}$E!sV$h!}$&hQ6c!|^76!%;O%6!%;O4!y`%!|5ML!#<-CLO4S6iO!#<-;b!|+VL!|+LL!#<-'j!|%>i!|%GK!|%Q!tr46j!|%>i!|%aK!|%%k!|%3k!|%DK!|%7!#<+I|!#<+5p+01A!#</9E!v6%!#</,!}3>M!}3EM!}3bN!#;OVNO4S6lO3S6m!|T&m!}ME!sV$n!}M&n!|>@!t-$oO!#;OE!s{$!$$e%6p!#;OIN!#;OROO4S6qO3S6r!u-@!sN$sO2S6t!~I;o!~IVO!~IL!tO$u!~L&v!~L>s!~LGN!~LQ!tu46v!~L>s!~La!'WI$6w!~L3w!~LD!'WL7!|2@O!#:?A!y0$!%#q%6x!{pE!sV$y!{p&yQ6t!{N76!$-y%6r!#:?4u!z}QP!#:?CPO4S6zO!#:?;s!ztVP!ztLP!#:?'!$,;=!tm$!zqDO!zqQ!tr46!$,A=!tP4!zqRO!zq%!$,D26|!zqDO!zq5!#:=Hp!#:$$!#:@7E!#:@9I!v7%!#e#0!{~8Q!#92VRO4S6}O3S6!$+Z%6!$+ZD!sV$7!$+Z%70!{1@RO4S71O!#92E!s{$!sL$MQ72!#92IR!#92RSO4S73O3S74!u-@!sN$5O2S76!}<:71!}<VS!}<L!tO$7!}?%78!}?=75!}?GR!}?Q!tu478!}?=!tP4!}?R!'I7$79!}?279!}?D!'I:5!{f=!xd%!'B+%7:!{LD!sV%;!{L&;Q76!{&77!$+Y%74!zp4!x+%!zYMT!#8fCTO4S7!+;$<75!zPVT!zPLT!#8f&7=!zM>!$$VGS!zMQ!tr47=!zM>!$$VaS!zM%>!zM3>!zMDS!zM3!#8dLE!#8d9I!#8d9M!v5%!#a/6!#8BD!'BK$7?!zx&?!{qD!sm9VO4S7@O3S7!&;7%7A!z|@!sV$BO!#8YD!s{%C!tm&C!#8YIV!#8YRWO4S7DO3S7E!u-@!sN$FO2S7G!}/;B!}/VW!}/L!tO$H!}2&I!}2>F!}2GV!}2Q!tu47I!}2>F!}2a!'<5$7J!}23J!}2D!'<83!{4=!xb%!+Ax%7KQ7G!zP77!%3h%7E!#8#4H!z#QX!#8#CXO4S7LO!#8#;F!yvVX!yvLX!#8#'M!ys>L!ysGW!ysQ!tr47M!ys>L!ysaW!ys%N!ys3N!ysDW!ys1!#7}LI!#7}9M!#7}9Q!v3%!#7}5!#76E!'5E$7!'Ah%7O!z0@Y!w@%!#70A!t79!'$s$7!'A^%7P!#7GIZ!#7GR[!t6%Q!u?@[O4S7R!|I<!s[9ZO4!|`V[!|`L!tc$S!|c&T!|c>R!|cGZ!|cQ!tu47T!|c>R!|ca!xz&U!|c3U!|cD!'-r1!#6~3!%'3%7!%'34!vx%!y^M\!#6~C\O4S7V!y[<7R!yDV\!yDL\!#6~'W!yA>V!yAG[!yAQ!tr47W!yA>V!yAa!~,&X!yA3X!yAD[!yA/!#6|LM!#6|9Q!#6|9U!v1%!#6|0!#5nM!'#o$7!+H]%7Y!#5nI]!#5nR^!{6D^O4S7!%3I<7Z!{6V_!{6L!&x''7!%3O=!u/9_O4S7\!{PG^!{PQ!u447[!{P>\!{Pa!&xN$7!+QS27]!{PD!&xQ/!wz1\!wzV`!wzL`!wz+^!wzS`O4S7_!wzG_!wzQ!u447^!wz>_!wza_!wz%`!wz3`!wzD_!wz,!#4JLQ!#4J9U!#4J9Y!v/%!#4J+!#@pAa!#@pWb!yFLb!yF&!yCS!t0%!y@Db!y@Qc!u-L!&hk&!y_=!u-9c!u-4!yvR!&g^$7a!yv3a!yvD!&ga,!vO=c!vOQd!vOLd!vOZd!vOcc!vO%b!vO3b!vODc!vO'!}EMU!}E:Y!}E:]!uY%!}E-!w\8e!w\Qf!w\Lf!w\Zf!w\c!&T?$7c!w\3c!w\D!&TB'!tEWg!tE%!'Rv27d!tEDg!tE%!xyMY!xy:]!xy:ap+01h!xy/!uRRiO4O!$vD2!saJj!sa$!uyC!&>6%!t/Wk!t/Hk!#yp$!w$K]!w$:a!w$:ep+01l!#Hf-!u<Rm!u<H!&-r%!,=^%p+01d!sc%3!s8-Q1=!wq&!#J7%!x0%2Q!#kY$i!+}cKp+020O4S7eO1S7!'Wf%7f!#IM>!sV%gO2S7h!t32!+>5+!sv%!+^B%7i!+=y-!sQ+XO1S7j!#3a8!t3%!%B7%7k!uF47j!'Z}5!s^+!'S-%7!+]A5?Q7!$C|%7g!'>4H!s|+!+]b%7!+]b/!t\+m!s^<!'G&%7n!u<8n!s^<!'N^%7o!x<8o!s^<!$:X%7!%<?/!t>+s!s^<!&D3%7q!tv8t!s^<!$3Z%7r!s^8u!s^<!&CI%7s!s^8v!s^<t!s^&t!s^8w!s^<!%;{%7u!vn8x!s^<!&Co%7v!$VhH20O!$B?,7!'NqH!u5&p+01!'bX$!s0$!tw8!#vXC!u+%wO3S7!$96%7!$96D!sV%!$96%7yQ!~:1!sY+8!sY4z!t1&z!#^_4!+_h$S7{!#VRJ21!#VRB21O4S7|O!#VR;g!#K6%S7}!#K9M!tG$!uf$!#A&B21!#QY'~!#^e=|!#@n017Q7}Q1<Q7{!tw'n!tw%!tC$!#BzK!tv57~!#QC=|!#BD_20O4O3S80!#>T180!#:c'!}+'!#:i7!zF$8!&B=%81!{3&!s$Up+01X!#;C+e!#;l$3!#;j/j!vl$S82!s90A!#;891O4O1O3S8!#<23k!}3+k!#<2O2O4S84O1S8!+R5%85!{,@!sV$6O2S87!t32!#<2+!sv%!+Q2%88!#<23!#<&;!t'$!%4'%89!#<&L!s^$!$3a%8:!uv78!%6V%86!#<&L!s|$!$4/%8;!#<&L!s^$!&:P%8<!#<&L!s^$=!s^&=!#<&L!s^$!&0N%8>!#<&L!s^$!$-D%8?!#<&L!s^$!'Bs%8@!#<&L!s^$!%1~%8A!#<&L!s^$!%0m%8B!#<&L!s^$!$/,%8C!#<&L!s^$!&6z%8D!#<&I2!#<&-8D!#<&R!#Ca$!s0$!#<&Y!u+$EO3S8!'=f%8F!#<&C!sV%GO!{I%GQ!~21!sY+8!sY4!+J6%8H!#<&389!#<&$8I!#<&K3O4S8JO3S8K!#4%?!sN$LO2S8M!#<3986!#<3&8N!#<3N3!#<3K!tR$O!#<6$8P!#<6<8L!#<638NQ1<Q8I!tz'<!#<6W!ty48P!#<6<8!$'y`22!#<6$Q!#<62Q!#<6I!zR$!,G-%8R!#<6[S8Sp!#VX$!#;i&k!#;|%TQ1G!s9%2!,S:'!zu&p+01m!|d+m!#;[O4O4S8UO1S8!%#_%8V!zX@!sV$WO2S8!t3$S8Y!t6-!#;^,!sy$!,fY%8Z!#;^%S8[!sT,!#;a;!t1$!$vg%8\!uD&S8]!sa1e!sa<!'&J%8^!sa+_!v&08!&,_%8W!sG+`!sG-!#;j:!t&$!+5i%8!,@Z&S8b!te1m!sa<!&vE%8c!tD+d!sa1n!sa<!+-g%8!#K3&S8f!xL1o!sa<!#SO%8!+,R&S8h!tD1s!sa<!&}J%8!#WP&S8j!sa1t!sa<!#Uk%8!#C#&S8l!sa1u!sa<!$h#%8!{,'S8n!sa1v!sa<!#T;%8!#T;&S8p!sa1w!sa<!#S^%8!#S^&S8r!w$1x!sa<!#S%%8s!w$+t!s^$!#<0=4!#<0/s!#<0BS8u!u>/f0O2S8v!,^g%XO2S8wO!#<3S!u2$xO3S8!,hi%8y!#<3D!sV$z!{j&zQ8!#3o/!sY+8!sY4{!t1&{!#<34\!#<3%|!#<3K5!#Q7C5O4S8}O!#Q7:8W!#<&'~!#<&N5!#<&K5!#Q7&90!#<#=}!#<#4~Q1<Q8|!tw'c!#<#W!tv490!#<#=}!#<#`4O4O3S91!#<#191!#<#I4O4S9!t|$MQ92!#<#7S93O2!s$Ei252!-9>%5S94!#;v$!{t$!#;t/!|M$95Q8wO2S96!w=$Y!s+$[!s+$]!s+$_!s+$`!s+$b!s+$d!s+$f!s+$h!s+$j!s+$l!s+$n!s+$p!s+$r!s+$!~d$!}p1p+0!,pG%!s0$!#=?&!uUK62h!uU%6S97g00o[S98Q!~S,?O2S99Q1M!s4$XO2S9:O2S9;Q!~z0!#>I:3O4S9<O1S9=O2S9>Q1JQ9=Q8MO2S9!t&$@!so-!#>&+!sZ%AO2S9B!sZ$AQ1`O2S9CO2S9D!uw/Q8OO2S9E!~k$O!tr&FO2S9G!sM0!#=t8!to$HO2S9I!yD$H!sg&JO2S9K!u[08LO2S9L!t6$!,g4$S9!u>$N!sM-!#>$:!t6$!tw$P!uF$!+aH$S9QO2S9R!tw1m!sg<SO2S9T!tw$S!tP&UO2S9V!sg1n!sg<WO2S9X!sg$!#@8$S9YO2S9Z!x=1o!sg<[O2S9\!sg$!'I0$S9]O2S9^!tP1s!sg<_O2S9`!sg$_!tP&aO2S9!#A&1t!sg<cO2S9d!sg$!#A,$S9eO2S9f!sg1u!sg<gO2S9h!sg$!#P<$S9iO2S9!#?p1v!sg<kO2S9l!sg$!#?s$S9mO2S9!#?;1w!sg<oO2S9p!sg$!#?>$S9qO2S9!#>^F!sg$sO2S9t!sg$!#>a$S9uO2S9v!sd$!#>d=3!#>d-9!#>dD9w!uJ/p+021O2S9x!#3u%!#`k$S9yO2S9z!u41!#>m-8JO3S9{O2S9|!u+$!#=K$S9}O2S9~!s_0!#>\0JO3S:0O2S:1Q1JQ:0!#3B$:2O2S:!#U^'!}Y+KO2S:4!}Y$K!t1%:!s'$6!#=@,!,jH$S:7O1S:8Q1JQ8{Q8X!#=o&S:9O2S::Q!#=u/!,ia&S:;!#=uN4!#=u5!#@,$2S:<!#=^=!%I6,S:=!u[&:;Q1<Q:!xQ'9S!#=a'S:>!#=dN!te4:<!#=d=!tZ0?Q!#=gU3O4O3S:@O3S:A!uC$!#=j&:!%j?&S:B!y~+!#=m93O4S:CO2S:DQ1MQ:!#]'$S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:!y%$LO2S:!yO$NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2S:!t2$YO2S:ZO2S:[O2S:\O2S:]O2S:^Q98Q99Q9:g0106S:_!vh$qO2S:`Q!#;~%!t/$a!|$'!#J7%1!'~k$!vw'b!s/'c!sN'!s\$dg010^S:eg011:S:f!t,%f1O3pB0000i272HapB0127S:gQ:dQ:e!si'!t-+pB1!sF$hQ!to%!w9%iQ!td+!#B6$!td$25!td,j!s/'k!t#&!tO%24!tO,!tI'l!tI0!sk,!tI'm!tI&1!vt$n!tI,1WO2Q9:!t8'o!s/'p!tA01W!tA5q!ud1X!tA3rf1g011^S:sg0128S:tg012^!v}'O2Q:aeS:uO1S:vQ:of4Q!s3%wQ:jf7!s3&xQ:bg013?S:yg013_S:zO1Q15Q:zO1g014KS:{!{g$g014iS:|!s3'5GS:}g015kS:~!s;'6VS;0g0175S;1Q;1g017US;2g0185S;3Q11g018`S;!-T{$?O2S;5g019CS;6Q;5O4g019jS;7O7g01:JQ!t'&Q;2O2S;8g01:lf0f2Q:sQ1{g01;^S;9!#Ij%{g01<>f0f2O2Q;9O3dg01<j!t:%f1O3O4S;:i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q99f0i2;7__arith!s<$;i2<6__sat8!s6$<i2=!s6%6!s6$=i2>!s6%4!s6$>i2?!s6%3!s6$?!s<'@!s<%5!s6$@!sb'A!s<%7!s6$A!t0%Q:sQ!xU$=IO2S;;O4S;<!}[$@Q:]!s/$>Q9?Q:`Q:cQ:gQ:hQ:iQ:kQ:lQ:mQ:nQ:pQ:qQ:rQ!y&$Q!x{$Q!xt$p-0Q11Q:yQ!xp2=oS;=Q11f1O2S;>Q!xp,>MS;?!wf,0Q!xa$Q!x\$?1S;@!sB7Q:}!s=8!y2$Q;5Q;6g01?US;A!w|$QO2S;BO4Q;7O7S;Cg01@8S;D!sk7f3O6S;E!yP$@\S;FQ;!sH$CO8Q;8Q;:!x_%!xS%!xJ%i2B4__x1!}-$Bi2C4__p!s4%CS;G!v4&17Q95f!,P}%!y_$2S;H!}H-B!s+$CS;If0!sJ$!#JU:=O4S;JO1S;!#iJ@!sN$LO2S;MO2S;NQ;Kp+01\O!yT%;!y$%!yD%!y`%!yl/!yb/!yX1!y1^!y48A>S;O!x$$!y:$!}Z$Pf1Q!#3;%O4S;Q!yI'Q!yD9Q!y?:!xR:4O6S;R!y]BB!y]%A\S;S!s7$!#3u$RO2S;TQ!yq&!-J7%2S;UO3!yx+VO7Q!yP+V!yP=!yH'D4__x!-[y$D!yN'W!vQ,17f2Q1Jf!%6M%f!$JP'Jf1!s9&!s7$!yc4D!yi'X!yi&?Q;KO2S;YQ;L!x}+4!x}_O4S;ZQ98Q9DQ:\!s/$BQ9C!y<rQ!xp\!xR?g01B?S;[!x]%O2Q;6Q;U!x4+\Q;R!x7/\!x7C!x//!x+/!wA$_f0O1f1O2f!x%%Q1_f1O!{U$!w~;!w{&aQ!~L%]!#U<$;^Q!s1$p!$vc$!x'_!wl~!wlQ!}CH!wb/_!w_/_!w_[!|e&!|_%!|]$!wUF!#Y~%;]O2S;`Q1`Q;]!wRfO4S;a!|N$GQ:[!s/$EQ9F!#<xnQ!#<i+!|TnQ!|O$g01BbS;b!s7$Tg01CES;cQ1VO1O3S;dO2S;e!x3$!#<w+fQ;E!x6/f!x6HCS;g!#<B+8v!#<B&7jf1!x'6CS;h!$Jv$!#g`8=O4S;!#q$$S;jQ;ip+01T!#;j~!#;jA!w{l;E!|cCg01CcS;kQ;d!w[+l!wX/l!wXKm!wX+f1Q!#p+$Mf1!#K;2!wX+n!|Z%7jQ;iO2S;o!w>iO4S;p!|I$KQ:!#:4$IQ9J!wUYQ;gQ!yQ+e!yQ<!#to$S;rQ;qp+01P!yQ~!yQ<Q;mQ!vs/qO2S;s!t`iO4S;t!vj$NQ:Y!s/$LQ9M!tw[GQ!#F_$MQ;!#gN%;uQ;Lp+01L!vY~!vYH1?Q!#GW$v!t`iO4S;w!vP$RQ:X!s/$PQ9Q!#7z~!#7zj!#Fk$h!#AK%!#7Z+x!#7Z1x!#3$H!#7W+1JQ1hf0O2!#Lz'h!#7^8!wY&i!}0<y!#m<$;zQ;yp+01H!#7[~!#7[~!#7[P!wW$!we%lO2!w_+{!w\/{!w\Rf1!#J~%l!#Jw,l!w\>hQ;yO2S;|!wBiO4S;}!|-$VQ:W!s/$TQ9U!#7_em!yU<~!#4+$<0Q;~p+01D!#7_~!#7_J~O2S<1!t`iO4S<2!vj$ZQ:V!s/$XQ9Y!vsfn!vs;<3!vs&4Q<3p+01@!vs~!vsK<3O2S<5!t`iO4S<6!vj$^Q:U!s/$\Q9]!#;Td!#yM8!vs$!'ed$S<8Q<7f{!#5<~!#5<~!#5<RkQ!#Jl&Q;cQ1kO1!#YX+<9!#5D,<9!#E|I<:!#5G/Mf!'v7+Mf1!#l~2!#F'&<;!#>['<7O2S<<!wMfO4S<=!yT$bQ:T!s/$`Q9a!}Rfs!y]<>!}R&?Q<>fw!}O~!}OL>O2S<@!t]fO4S<A!vd$fQ:S!s/$dQ9e!vmft!vm<!$UD$S<CQ<Bfs!vm~!vmLBO2S<D!t]fO4S<E!vd$jQ:R!s/$hQ9i!vmfu!vm<F!vm&GQ<Ffo!vm~!vmLFO2S<H!t]fO4S<I!vd$nQ:Q!s/$lQ9m!vmfv!vm<J!vm&KQ<Jfk!vm~!vmLJO2S<L!t]fO4S<M!vd$rQ:P!s/$pQ9q!vmfw!vm<!,tG$S<OQ<Nfg!vm~!vmLNO2S<P!t]fO4S<!zS%vQ:O!s/$tQ9u!#@`ex!vm<!-yn$S<SQ<Rfc!vm~!vm=<:Q!#=p-RO2S<T!t]fO4S<!#DF$wQ:N!tkZ11!#e%$DJS<VQ:zg01DjS<Wg01EVS<X!sD%F?S<Y!s1&h!s-%GIS<Z!#tB&<[g01GgS<\!sC%HPS<]g01HoS<^!sH%_O3S<`Q!sH$Q<^O2S<aO3g01INS<bO2S<c!#C|&O3S<d!#lYM!#bZDJ:S<e!#lD,<f!#CZ+!#g2HD!vH%!$7D$f0f1!%1G&f1f!$6U'!#l8-f0!$8y+<!/$YAS<g!$>#9!{&$hf_!y@aS<i!y>$zQ:!#4}$xQ9y!#4tcp+02;!#eO$+02;p+01d!#4^~!#4^H!tZ$!tamO4!vO$~Q:L!s/$|Q9}!#4_e!$Y{D!xh$jO3S<!'Pf$S<lQ<kfW!w$~!w$<!#NS~!#NSH23!#NS/m!#NS-m!#\qUMf!-Ym$S<n!#NS&!s5%o!#\w;?Q<kO2S<p!wMf!yl%:3Q:K!s/$1Q:2!ylcJ!$HA0!yR%qQ;MO2S<rQ<qfS!}T~!}T>WQ!$+D,<qO2S<sQ;L!t`%!#zha!v\$:Q:J!s/$6Q:9!s/$4Q:5!{Q\!s%e!|;s!$$Z<!$3TP5O6S<t!s[R6O6S<u!s[R7O6S<v!s[R8O6S<w!s[R9O6S<x!s[R:O6S<y!s[R;O6S<z!s[R<O6S<{!s[R=O6S<|!s[R>O6S<}!s[R?O6S<~!s[R@O6S=0!s[RAO6S=1!s[RBO6S=!$;zRCO6S=3!s[RDO6S=4!s[REO6S=5!s[RFO6S=6!s[<!s=QC!t4;GO6S=7O7!sF;HO6S=8!sF=IO6S=9O7!s$KQ!$EVF!#<}-i2E4__p!$?2$Ei2F4__p3!s4$Fi2G4__p4!s4$Gi2H4__p5!s4$Hi2I4__p6!s4$Ii2J4__p7!s4$Ji2K4__p8!s4$Ki2L4__p9!s4$Li2M5__p1!$Q'$Mi2N!s5$!$F|$Ni2O!s5$!t]%Oi2P!s5$!t^%Pi2Q!s5$!t_%Qi2R!s5$!t`%Ri2S!s5$!ta%Si2T!s5$!tb%Ti2U!s5$!tc%Ui2V!s5$!td%Vi2W5__p2!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Z!#:7U!s%5!#AI+7f2Q17f3Q17f4Q17f5Q17f6Q17f7Q17f8Q17f9Q17f:Q17f;Q17f<Q17f=Q17f>Q17f?Q17f@Q17fAQ17fBQ17fCQ17f!$lX'7Q95fEO2fFO2fGO2!s$KQ!$KG6!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!$b?/;!$b?'=:!$b?N>!$`X$S=;!$y9E>O4S=<!$b\$=!&L5<S=>!$N-9!sg$?!$yY3=:!%G{'Q;i!$e5$=!0-E%Q;~!$ygW!uO+A!uO,=!&Lg<S=BQ=?!$ym`=O4O3S=!+Ri2=CO2S=D!$ypG=O4S=EO2S=FQ1MQ=E!#_{$=!zp-S=HQ2:Q=@O!%$'J!w<$IO3S=!'@d&=?O2S=K!$`5'=L!t}$8!#I=2=MQ25!u+%<sQ<rO2S=N!s4$pQ<lO2S=O!uH,!&_>7!uH%!&;3%=P!uE$O2S=Q!x:&<hQ<gO3S=R!s}$TQ<SO2S=S!s4$PQ<OO2S=T!s4$LQ<KO2S=U!s4$HQ<GO2S=V!s4$DQ<!w+$W!s4$@Q<!uW$X!s4$<Q<8O2S=Y!s4$5Q<4O2S=Z!s4$1Q<0O2S=[Q17Q;|Q;zO2S=\!s4$vQ;uO2S=]!s4$sQ;!uu$^!s4$oQ;jO2S=_!s4$`Q;^O2S=`!s4$YQ;NO2S=aQ!$mn'1A!$Kg$=bO2S=c!v&$b!xI&dO2S=eQ=Mp+02:OI!#K^^!#KA~!#KA~!#KAf!#J~<!#Jc<!#JH<!#J,<!#Ij<!#IO<!#I4<!#Hq<!#HV<!#H;<!#Gx<!#G]<!#GB<!#G#<!#Fd<!#FI<!#F-<!#Ekj=7Q<mO7Q=8O7Q!#DrW!#ZqKB012E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#Bd~!#Bd|fEQ<n!#BdU!#^]6!s+$!#Bd~!#BdH=HQ=L!#86%=MO2Q=NQ=OQ=QQ=RQ=SQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q=aQ!#8TjO4Q:8!#8Y~!#8Y>Q!#nm%!s%$<VQ:zQ<WQ<X!s5$!#q:$]!s%'^O1O1S=fO1S=gO2S=hQ<`O3Q<bO2!#qJ+!#9E+!$iy$!s+$!$ip%f2!s624!s65=Q11f4O2S=iO4O4O4f!sq9!sQ'3O2S=jO4f4!$j~+O4!#:hAg01JaS=k!#4G7!#hB@!$jE$S!04X&Q!/~V&Q<e!$jb,UO1!$FI'O6S=l!#RW+!#<IO<u!sW;!sy/VO8O7S=m!t3[!#<F~!#<F~!#<F~!#<F~!#<FQ=7!s@<8!s@<9!s@;!#Zh9JO6S=n!su<m!s^;KO6S=o!#=LD!s$'!zt18!#|DHi2[4__x!#Wx$[i2\4__x!#Y]$\!s+$!#=z~!#=zF!#6xT!s%2!#7//!#~p$2f3O3g01KES=p!#RF'f5!sE&3f4O3Q!s@,Jf!%7H$Rf!,7V2!#>QhfEQ17fFQ17fGQ17fHQ17fIQ17fJ!#>l%6!th&4f5!th2!%S3%f!#U;%q!tk'fKO2!s$KQ!s]'!s+2!$&%'!s+$[!s+$\!s+$!#?Z~!#?ZE!#[:1=!+{6&S=r!#[:N?!%UJK?!%UJ&=s!%>j<!#[18?O4S=t!%=P,=!%PE&=r!#[4+!#\<$3S=v!s7&!$W48>O4S=w!#[NW!uc4=s!%?Q<!u#/Q!#[HU>!#[H$x!#[H2x!%V7I!u^$!%]R%=y!#X{%O!{H$zO2S={!si+!%F#2!#Z~$!/__%=|Q=!{n$S=}!#W',~!sV4!'9l%=!'9l&S>0Q!#ZnA>O4S>!&&;%>!&&;&S>!wZ'!$2l8>O!'NzB!s~%3!%J/C>4!uG,>3!tU&3!%c,&>5!u5-w!t5<!&#4%>!&#4&S>!%K&+!$D`9!s^$8!s^&8!s^+9!s^-u!s^<!&$j%>!&$j&S>;!s^-t!s^<!&#l%>!&#l&S>=!s^-s!s^<!&#4%>>!s^+?!xu-o!s^<!%~T%>@!vn+A!t>-n!s^<!%}t%>!%}t&S>C!s^,=!+EL%=w!sD+D!t\'!%WT:!s|$!-;R%>!-;R&S>F!u<,=!&%0%=!%[\%>GO!|l-!$t;8!s|$!%{B%>H!t\+I!tz-!w8&=!w8,J!tB'!/[b>!t++KO1S>L!u/&L!%s%&>M!wE-YQ!sL%!0C~%>N!}b'>O!sL-A!sL&!#dh%>!#dh'>Q!u{-!,+v%=J!}v+RQ2;Q=<Q=?Q=Jf:fPp+02;OM!#P^^!%Fr$!$-r%=Q:IQ:;!#Pm~!#PmH!$BH-!#O4$Pf1Q=j!#NiCQ!#Nd`!$Dg$>SQ<eQ;5!#NP+>T!#MCC!s=9!s_-!$9SB<eQ!%;p%UQ>S!$9N+>UO8S>V!#NlZ!#dh~!#dhG!s=:!%E[DQ>S!uz+WQ<yO!#LG;!#P9~!#P9~!#P9~!#P9~!#P98>VQ=n!#O9D!s$,!{9+>U!#OCL!s+$[!s+$!#O,~!#O,~!#O,6@!#Lp'S>XQ1D!s5-!&0'%f2Q1[f3f4O2O3S>Z!#OJ/!#fL7!#9C'f4O2S>[f:O2Q!#O3o!#O%&!&1j$>\!u+-]!#Q/&Q1[f4f5!u+%^!sE%fJO2!s$MQ!s]'!#O2E!#O+~!#O+H={Q17Q>RQ2:Q=v!#}_K?!%~d,=tO!#TB,S>_Q=}Q>0Q>2Q>4Q>5Q>7Q>9Q>;Q>=Q>?Q>AQ>CQ>DQ>FQ>GQ>IQ>JQ>MQ>OQ>QQ=?Q=>Q=;f:fL!#>p$L!#>pdQ98Q:?Q:HQ:>!#z8~!#z8E!s%2!#hf2Y!s+$[!#ho2=gO1S>`O1S>aO1!z\%bQ<_!#hq%S>c!sp&!s/+!sy;>a!sd%dQ=h!sd+e!s[3>d!t'/f!t''!s/'<!t=+e!tF3!tO5>b!tI&=fO2!sz+g!sV'g!tJ7!ty%`O2S>!tt,i!tL3!uZ5!sT%a!sY+j!t4'!s/+i!tF3>g!#lO+!s$E!#lq7!s+6=Q11f6O2f6!#l%+!s2<!#mQ26Q!#m7$f!t%=5!t%>3!#mDM!#;e;Tg01Kb!sB8!#EuFPQ1T!#mQ023!#mL'!#F_Jg!sh+!#F\'7O7S>k!#F^Zk!#=[/S>!#ny[!#mR~!#mRG!w};WQ<|!#EQ=!#D[~!#D[~!#D[~!#D[E!#mS=o!wh<!#mj8LO6!sXRM!sX=>l!s[;NO6!#FM@!s$3!#F]b\i2]4__x!$IH$]i2^4__x!$IG$^!s+$!$-&~!$-&~!$-&9!s%27Q>X!18K+3f5O3Q>\O2!#[S$>Y!sB,4f6O3Q1E!#D[$!#G@,!#o+:!sg$[f=!#G6$!#o4bfKQ17fLQ17fM!t'']!tl,5!1MY$F!#FI/fNO2!s$O!#G&N!#o6$]!s+$^!s+$!$/v~!$/vOzQ=uQ!#FNa2;Q=w!#^F&BQ=Af:fH!#FW$P!#FWiAQ:Gf!$f4$BQ:F!$ze\!$A+T!$nBF4Q11Q24!%L,+>!$'S+>!$:EC!|k$Mf0!&&u&f!sr%!yi/f0Q=Df?O2!vn_!v]$DQ:E!$w{a=GQ=Ef>!$wl~!$wlC=F!tRf!$3h$!s$,S>n!s93!s$5S>oO4Q17Q9;Q:^O2!'1i$f0O6p+01hf2O6i2_2Hh!xK$_f0O!#~P%p!&_3$AQ8!&s_$>p!&_8-!&JN+A!&FO$>qQ97Q!&H-->qO2S>rQ1MQ>!%`5%>sO2S>tQ!&3`$>rQ>s!$s$a=dQ=bp+01`!xN~!xNFc!tUiO4S>uQ!wy'!vH$!wy8!ws,n20!#u^$10211000!s'$i2`2He!sL$`!xA1e!'5~%<Q82Q83Q!&do&!&d_&Q1=Q!&Os4!&O^~!&O^4Q1!&uB%1!&uB&S>v!&O]I!uj$6S>!%a/$;Q17Q!&NF$!&Mp$!&MO$!&Ll$!&LK$!&Kh$!&K,$!&JJ$!&Ig$!&I+$!&HI$!&Gf$!&G'$!&FH$!&Ee$!&Dq0Q<ZQ1fO1S>xO2S>y!{`$x!{`&zO2S>{Q:MO2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=Q!&2e'?<Q!%~P'?;Q!%u''?:Q!%kc'?9Q!%gz'?8Q!%dS'?7Q!%[N'?6Q!%We'?5Q!%S|'?4Q!%MQ'?3Q!%In'?2Q!%F3'?1Q!%BP'?0Q!%>m'>~Q!%;2'>}Q!%7O'>|Q!%1C$!v?$!s/$yQ>z!}JZ!#;z2!#T%%!#<#'!#;h@e!%`o+>x!#R~+!#;X9Q>yf0!~O_Q;;O4Q!#7oG?>!#7o'1!{;~!{;&>v!zj$!s$CS??!#4OAQ!#9/&!#3`/>qQ!}Y%>tQ?=Q>uQ!uU'>tQ!szD!#5K8!#5E+!sF9Q!#iI,!s{$O2!&rb%h!#3m%!sH/!&7h;1oO4S?@O1S?!+0,%?!+0,@!sV$BO2S?C!t32!#~v+!sv%D!sv&D!0[FB!s}+EO1!sK'e!sK:!sH&!uM'?!$&p%?!'%f4!$&R:!t9%!-6g%?!0LcC!sX+G!tk,n!tkI!$,W7!ss%!$&{%?!0JO/C!$-i8!t$-C!$/k8!sH1u!sHDv!sHDw!uXJx!uX<!,+~%?I!',/H1o!$5P-?IQ!+]5Gp+0!1_O'!tb+!+9PD!to$JO3S?K!tt&K!&oeC!sV%!$-p%?LQ!{e1!sY+8!sY4M!t1&M!&oe3?E!$=j$?N!#p#$7zQ7h!$Dm/!sR-!+7b&S?O!$@QN0!$@Q5!'C>$2S?!''_=7g!$t'3?OQ1<Q?!',H&?G!$?MW!t_4?!''_=!tT3!'XBRoO4O3S?!''_2?Q!'TTCoO!+I&3!s$Ge!zI1!'@-6!'WT9`!'WT9d!'WT9h!tt%5O5O5S?RO4S?SO1S?!,-R%?T!#8T9!sL%!1KY%?U!#8:;Q!sz%VO2S?WO!#88;!st$X!st&X!#88B!s{&Y!#86=!sI$!#842!/<[%?V!#84H!t5&!',X%?Z!#82B!sV&[!#80=!te7!#8-4!so&!'->%?\!#8+B!s|/!#8&6!sF2u!sFBv!sFBw!uLHx!uL:!-&g%?!-&gF!sY$!#7v,!-&h\!tq8!#81@!t~&^O3S?!,$}%?!-&jD!sV%!-&j%?`Q!{\1!#8/8!sY$!+xb%?!+xb4?Y!#8/%bO!$%0F!~x:a!~x:e!~x:i!#6e$!~x&!/_d@Q?cO4S?dO!'%e:?V!#9n'e!#9nJ!s{$O!#9l2!~l7!/_j'?f!#:%<?d!#:%4eQ1<Q?b!ts'[!#:%S!tr6?f!#:#<?!/5x]!{$%3S?g!#9}2g!#9}?!{`&O2!s$Se!'jB6?RO4ei2a3HagpB012ai2b3Hpl!s3$bf1f0O2!#K1'0012!s/&i2c1!#pR$ci2d3Hpt!s3$d!sX=!sS'e3Ho!t,%e!sS+1!sS;f3Hi!sS%f!sSEg3Hao!s3$g!sS'1!sS<h3Hn!sS%h!t$Ei3Hai!s3$i!sSEj4Her!#ZC$j!sTEk4Hsk!sT%k!sTEl3Hsk!s3$l!sSEm3Hrs!s3$m!sSEn4Hstr!s4$n!sTEo3Hlv!s3$o!sSEp3Hp!&oH$p!sSEq3He!w^%q!sSEr3Hs!z7%r!sSEs3Hhw!s3$s!sSEt4Hdi!v,%t!sTEu4Hwn!tW%u!sTEv3Hsz!s3$v!sSEw3Hfd!s3$w!sSEx3Hm!sS%x!sSEy4Hpo!y6%y!sTEz5Hnex!uZ%z!sUE{5Hhav!#eu${!sU?2!sU$|4Her!w5%|!s+$_!s+$`!s`+!#3U9fBf0!#Y+%c!sRCi2}3m!28-%}!sS%i2~1x!tf112~!sX+!s+$5!u47!sL46!sLCi303Ho!}r$30i313!uf&3!%Ij$3i321g!s7$2o").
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#3hPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g0000p,3ptrp,2DSp,2ISO3g001CS10g001aS11!sH3f1O4g00@5S12f1O1g006PS13Q13g00AkS14g00=4S15g00=RS16g00>eS17!sq43O4S18O1S19O2g00BGS1:Q19g00BcS1;g00C@S1<g00C^S1=g00DCS1>O1O1S1?Q!s@$DhS1@Q!s%,!sD$O1S1AO1S1BO1S1CO2S1DO2O2Q!tw$Q14Q!tm$EMS1EQ!tQ%FO2!s>$Fg00F`S1GQ1?g00G=S1H!u09IO2S1J!s}0g00HPS1Kg00HmS1L!v>$JFS1M!t4&N!t4&NQ1L!s`+2g00KXS1O!t69PO1!sM+LkS1Q!sM7!sJ&!uR&Q1IO2Q1:Q1IQ!up4<Q1=!s%'!vL+RO1S1Sg00N<S1T!tW9U!u3&U!sj1!s%5@Q!w?%V!t+%!s$1S1W!up0OOS1X!t?9Y!up-PdS1Z!upEg00R6S1[!sw9\!v4&\Q1;Q!yX$Q1VO1S1]O2S1^!tf0SJS1_!t?>2g00T\S1`!sJBUoS1a!sJBWCS1b!sJBXZS1c!uwHYnS1d!uw9e!uw&eQ!ud+g006kS1fQ!~S$[AS1g!sb7g00\TS1h!sM%]4S1i!sm$5O2!z/$<!yc$n010!s#$20000O3!u4+]QS1j!u4H^cS1k!sJ,g00`5S1l!uF9mO3S1n!uK&n!xD-!zG%R!z/%oO1S1pO2S1q!~d6aHS1!t#-Q!s{%s!{S&sQ!~B1!s^,b[S1t!s^4u!t[&uQ!t;%g00cnS1vQ!w$$Q1Pg00dGS1wO3S1xO1!su$!sm0!ua54O4S1yO3S1zQ1G!uY$H!sK9{O2S1|O2pB1000!u+&!tJ+IQ15O3O1S1}Q!x_'e[S1~!s1%flS2!#8a%g00h?S21!t47!v+%GQ!xz$Q1iQ!#4g54O4S22Q1wO2S23!y4'Q1?!y71Q1{O2O3!t|%!v}'}g00;BS24Q1x!u0'Y!u0%!tH$!s8%~Q10Q!t}-jdS25!t}E23!y8'!zl4!t[3g00l6S26!t=$!tl%:Q15f!vu$:f0!#5\0o!#58'2O2i201cpB0120S27g00lWS28!tz+60S29Q10O1g00m4S2:!|$83S2;!|Q&:!ug';O2Q1pO2!|d%nGS2<!|d9O2!s$Q!{C/Q16Q!#=F5!xC$=O1S2>!{K%2>!#9T45Q1EQ!sL%?!|Q%2?Q1|!sL2KQ1LO1Q1M!sQ&@!sQ&@!#;^/Q22!#5W&Q!#;=54!#;=4{!}4&{!tg5SQ!#:v5!uI$A!tK&AQ!#:9-Q!#:45!sU$B!tb,Z!tbG[!sm9C!vb&CQ!#9o-Q!#9j5!sz,2Q!#9e5!sE0a!sEAb!sE?f3!u13d!u19D!u1&D!u1/!}M%g!sX7!#31+2D!#9$HQ!#8{5!vy6!#8v,Q1yO3S2E!ti&EQ!#8:4Q!#850!sV$!#C}%2F!zb2!sY+z!yh&z!sw+!#6M&!#56$3S2G!#7lH5O4O3!#7f<5O4S2HO2!#7c:{!#7c&2I!#5Z7Q!#7T55!#7TH5O4!#7Q%J!#7Q<!tj$!#7Q02IQ24Q2G!v/'B!#7L@Q!#7G5!tp42J!#7G<!tQ3!#7B$27Q!#6Z&Q!#6U%Q!#6P54!#6P$K!#6P2KO!#6P'Q!#6K54!#6KVO2f1!yZ-!#6L75O4O1S2L!zo&L!#6I9!s`66O4S2MO1S2!#Jm%2N!ym=!sS$OO2S2PO!#7&;!ss$Q!ss&Q!#7&0!yF6!sz$R!#7A>6!}b42O!u_&O!#7AI!t3$S!tb&S!#7AC!sU$T!#7A>6!#7AF!sm$U!ty&U!#7AC6!#7A@6!#7A@6!#7A@!sE0c!uFGd!uF9V!uF&V!#7VF6!#7V/V!#7V\6!#7VAl!t{9WO3S2X!u$&X!#7mC!sV%Y!y>&YQ!{M1!sY+t!sY4Z!t1&Z!#8#4R!#8#%[!#8#H7O4S2\O3S2]!}>=!sK$^O2S2_!#8092O!#80'`!#80K7!#80H!tL$a!#83%b!#83=^!#834`Q24Q2[!tt'T!#83T!ts42b!#83=^!#83]6!#83$c!#832cO!#83?6O!#GXc!#7P7!w=$dO1S2e!z_&eQ2_O!#7-;!sQ$f!sQ&f!#G21a!#6o>7!#6o4^!{G&^!#6oI!t{$g!tK&g!#6oC!sU$h!#6o>7!#6oF!sm$i!ty&i!#6oC7!#6o@7!#6o@7!#6o@7!#6o@7!#6oF!uF$j!uF&j!#6oF7!#6o/j!#6o\7!#6o@!#4Q$k!ti&k!#6XD!sV$l!y#&l!zw2!y}+]!sw&]!#6F4a!#6F%m!#6FH8O4S2nO3S2o!#6F<!sK$pO2S2q!#6F:^!#6F'r!#6FK8!#6FH!tL$s!#6F%t!#6F=p!#6F4rQ24Q2m!tt'h!#6FT!ts42t!#6F=p!#6F]7!#6F$u!#6F2uO!#6F?7!#6FT!z>1!#GP7!w;$vO1S2w!z&&w!#Vv:!sL$x!zq&xQ2!{I3!#6j,!sQ$y!sQ&y!#6j1s!#6j>8!#6j4p!tg&p!#6jI!uI$z!tK&z!#6jC!sU${!#6j>8!#6jF!sm$|!ty&|!#6jC8!#6j@8!#6j@8!#6j@!sE-f7!#6UD!u1$}!u1&}!#6UF8!#6U/}!#6U\8!#6UAnO3S2~!ti&~!#6UDnO3S30!xj%30!zb2!yh+o!sw&o!#6U4s!#6U$31!#6UH9!#Vv@9O4S32O2S33!#6O:p!#6O&34!#6OK9!#6OH9!#Vy&35!#6L<32!#6L334Q24Q31!tq'{!#6LT!tp435!#6L<!tQ3!#6LO8O4O3S36!#6L136O!#6L?8O!#VyX0!z8-!#Em79O4O1S37!zB&7Q3!vX&!#5~5!se6:!se%8!se&8!#V-C:O4S39!#6Q>:!|r5H!sm9:!{~%3:!#6hI!s[$;!ty&;!#6hC!sU$<!#6h>:!#6hF!sm$=!ty&=!#6hC:!#6h@:!#6h@:!#6h@!sE0c!uFGd!uF9!#ld%3>!#6}F:!#6}-3>!#6}\:!#6}@!#5G5!t{$?O3S3@!u$&@!#7<C!sV%!#lx%3A!#6,%3:!|a%!s^'!sa+t!sa4B!t9&B!#7V339!#7V%C!#7VH;O4S3DO3S3E!#7\<!sK$FO2S3G!#7\93:!#7\'H!#7\K;!#7\H!tL$I!#7_%!#gZ=3F!#7_4HQ24Q3C!tt'<!#7_T!ts43!#gZ=!tQ3!#7_O:!#7_$!#gZ23!#gZA:O!#G,^!#6z?;!#6z$L!zg&L!#6z03I!#6c>;!|X43F!zt&F!#6LI!xg$M!tK&M!#6LC!sU$N!#6L>;!#6LF!sm$!#gf%3O!#6LC;!#6L@;!#6L@;!#6L@;!#6L@;!#6LF!uF$P!uF&P!#6LF;!#6L/P!#6L\;!#6L@!#3~$Q!ti&Q!#65D!sV$R!y#&RQ3GO!#6,53!#w<%3E!#5s4I!#5s%S!#5sH<O4S3TO3S3U!#5s<!sK$VO2S3W!#5s:F!#5s'X!#5sK<!#5sH!tL$Y!#5s%Z!#5s=V!#5s4XQ24Q3S!tt'N!#5sT!ts43Z!#5s=V!#5s];!#5s$[!#5s2[O!#5s?;!#5sR!z<1!#Ux7!w9$\O1S3!#\|%3]!#Ux9!sL%^!zo&^Q3WO!#6|:!sQ%_!sQ&_!#6h1Y!#6h><!#6h4!#q:%3V!#6hI!uI$`!tK&`!#6hC!sU$a!#6h><!#6hF!sm$b!ty&b!#6hC<!#6h@<!#6h@<!#6h@!sE-f;!#6SD!u1$c!u1&c!#6SF<!#6S/c!#6S\<!#6SATO3S3d!ti&d!#6SD!sV$!#mH%3e!zb2!yh+!#zD%3U!#6S4Y!#6S%f!#6SH=!#Ux@=O4S3gO!$,p:3V!#6J'h!#6JK=!#6JH=!#Uu'i!#6G=g!#6G4hQ24Q3f!tq'a!#6GT!tp43i!#6G=g!#6G]<!#6G$j!#6G2jO!#6G?<O!#Uua!#E??=O4O1S3k!zD&k!#U;C>O4S3l!#5l>>!|55H!sm9m!{A&m!#6'I!s[$n!ty&n!#6'C!sU$o!#6'>>!#6'F!sm$!#fx%3p!#6'C>!#6'@>!#6'@>!#6'@!sE0c!uFGd!uF9q!uF&q!#6@F>!#6@/q!#6@\>!#6@@!#4b5!t{$rO3S3s!u$&s!#6WD!sV$t!y>&t!#U;&m!|#%!s^'!sa+t!sa4!$N[%3u!#6q4l!#6q%v!#6qH?O4S3!sW$x!#6w<!sK$yO2S3z!#6z:m!#6z'{!#6zK?!#6zH!tL$|!#6}%}!#6}=y!#6}4{Q24Q3!tt+o!#6}T!ts43}!#6}=y!#6}]>!#6}$~!#6}2~O!#6}?>O!#FFV2Q3|!#5z>?!{o43y!z3&y!#5cI?O4S4!#mv%40!#5cC!sU$1!#5c>?!#5cF!sm$!t7$:Q42!#5cC?!#5c@?!#5c@?!#5c@?!#5c@?!#5cF!uF$3!uF&3!#5cF?!#5c-43!#5c\?!#5c@3wO3S44!ti&4!#5LD!sV$5!y#&5Q3zO!#5D53x!y}&x!#524!~c$3S46!#52H@O4S47O3S48!#52<!sK$9O2S4:!#52:y!#52&4;!#52K@!#52H!tL$<!#52$4=!#52<49!#5234;Q24Q46!ta&41!#52T!ts44=!#52<!tQ3!#52O?O4O3S4>!#5214>O!#52??!#52P!z:1!#TP7!w7$?O1S4!#kZ%4@!#TP9!sL%!#kP%4AQ4:!sL2!#F5+!sQ%B!sQ&B!#Ey04<!#6f>@!|r449!tg&9!#6fI!uI$C!tK&C!#6fC!sU$D!#6f>@!#6fF!sm$!#_6%4E!#6fC@!#6f@@!#6f@@!#6f@!sE-f?!#6QD!u1$!#h@%4F!#6QF@!#6Q/F!#6Q\@!#6Q@!#4\$G!ti&G!#6QC!sV%H!xj&H!zb2!yh+8!sw&8!#6Q3!#4&$3S4I!#6QHA!#TP@AO4S4JO!#TP:49!#6H'K!#6HKA!#6HH!tI$L!#6H%M!#6H=J!#6H4KQ24Q4!$\}&4D!#6HT!ts44M!#6H=J!#6H]@!#6H$N!#6H2NO!#6H?@O!#TS[2Q4L!#4q>B!{:5H!sK7S4!#pI%4!$Y1J!s[$P!{D&P!#50C!sU$Q!#50>B!#50F!sm$R!ty&R!#50CB!#50@B!#50@B!#50@!sE0c!uFGd!uF9S!uF&S!#5EFB!#5E/S!#5E\B!#5E@!#3g5!t{$TO3S4!#b5%4U!#5\D!sV$V!y>&V!#4M%4O!{%%!s^'!sa+t!sa4W!t9&W!#5v3!#3o5!v;$wO3S4X!#62HCO4S4YO3S4Z!#68<!sK$[O2S4\!#6;:!$YM'4]!#6;KC!#6;H!tL$^!#6;%_!#6;=[!#6;4]Q24Q4!#tl&4Q!#6;T!ts44_!#6;=[!#6;]B!#6;$`!#6;2`O!#6;?BO!#E]T!#6%7C!{v44[!z:&[!#5jI!wq$a!{R&a!#5jC!sU$b!#5j>C!#5jF!sm$!#o;%4c!#5jCC!#5j@C!#5j@C!#5j@C!#5j@C!#5jF!uF$!#op%4d!#5jFC!#5j/d!#5j\C!#5j@!#30$!%4N%4e!#5SD!sV$!$_R%4fQ4\O!#5K54!$gL%4!$gL4!~V%3S4g!#4}HDO4S4hO3S4i!#4}<!sK$jO2S4k!#4}:[!#4}'l!#4}KD!#4}H!tL$m!#4}%n!#4}=j!#4}4lQ24Q4g!tt'b!#4}T!ts44n!#4}=j!#4}]C!#4}$o!#4}2oO!#4}?C!#4}N!z81!#SZ7!w5$pO1S4!#k{%4q!#SZ:!sL$r!zk&rQ4k!sL2!#SZ,!sQ$!%9t%4s!#SZ1m!~`,Q!wG8!#6d1!$cO%4j!#6dI!uI$!#kg%4t!#6dC!sU$u!#6d>D!#6dF!sm$v!ty&v!#6dCD!#6d@D!#6d@D!#6d@!sE-fC!#6OD!u1$!$]m%4w!#6OFD!#6O/w!#6O\D!#6OAhO3S4!#b4%4x!#6OD!sV$!$_7%4y!zb2!yh+!$lY%4i!#6O4m!#6O%z!#6OHE!#SZ@EO4S4{O!#SZ;j!#6F'|!#6FKE!#6FHE!$%+&4!#q,=4!%@I44|Q24Q4z!tq'u!#6CT!tp44!#q,=!tQ3!#6COD!#6C$!#q,24!#q,ADO!#SW]!#4c5E!{+5!xz5FO4S5!%BV$Q50!#4zI!s[$1!{6%51!#4zC!sU$2!#4z>F!#4zF!sm$!#nv%53!#4zCF!#4z@F!#4z@F!#4z@!sE0c!uFGd!uF9!#oS%54!#57FF!#57-54!#57\F!#57@!#3Y5!t{$5O3S56!u$&6!#5NC!sV%!$_2%57!#4?%50!zv%!s^'!sa+t!sa4!#bD%58!#SLFF!#SL&59!#5|HGO4S5:O3S5;!#6&<!sK$<O2S5=!#6,950!#6,&5>!#6,KG!#6,H!tL$?!#60$5@!#60<5<!#6035>Q24Q59!tt'2!#60T!ts45@!#60<!tQ3!#60OFO4O3S5A!#6015AO!#60?FO!#EMZ5<!yq&<!#5II!wP$!#qF%5B!#5IC!sU$C!#5I>G!#5IF!sm$!%J2%5D!#5ICG!#5I@G!#5I@G!#5I@G!#5I@G!#5IF!uF$!#rA%5E!#5IFG!#5I/E!#5I\G!#5I@!~g%!#qy%5F!#52D!sV$G!y#&GQ5=O!#5&55;!sw&;!#4p3!~5%3S5H!#4\HHO4S5IO3S5J!#4\<!sK$KO2S5L!#4\:<!#4\'M!#4\KH!#4\H!tL$N!#4\%O!#4\=K!#4\4MQ24Q5!$ee&5C!#4\T!ts45O!#4\=K!#4\]G!#4\$P!#4\2PO!#4\?G!#4\L!z61!#S%7!w3$QO1S5!#mo%5R!#S%9!sL%!%If%5SQ5L!sL2!#S%+!sQ%T!sQ&T!#S%05!$c5,Q!wE8!|n15K!tg&K!#6bI!uI$!%oq%5U!#6bC!sU$V!#6b>H!#6bF!sm$!#kv%5W!#6bCH!#6b@H!#6b@H!#6b@!sE-fG!#6MD!u1$!%IG%5X!#6MFH!#6M/X!#6M\H!#6MAIO3S5Y!ti&Y!#6MD!sV$Z!xj&Z!zb2!yh+J!sw&J!#6M4N!#6M%!%JxII!#S%@IO4S5\O!#S%:5K!#6D'!#pHLI!#6DHI!#S%&5^!#6A=\!#6A4]Q24Q5!%Jl&5V!#6AT!tp45^!#6A=\!#6A]H!#6A$_!#6A2_O!#6A?HO!%'~c5!%zH%5\!#4DIJO4S5!$bM%5!$bMD!sU$!$bM?J!#4DF!sm$!$bM%5!$bMDJ!#4D@J!#4D@J!#4D@J!#D$@J!#D$F!uF$!#rM%5!$bbGJ!#4Y/!$bb]J!#4Y@!~{6!t{$dO3S5!#pD%5!#pDD!sV%!#pD%5f!#3a<!t'$g!zW%!su'!sx+t!sx4h!tP&h!#RbFJ!#Rb'i!#5]HKO4S5jO3S5k!u$=!sK$lO2S5m!#5f:g!#5f'n!#5fKK!#5fH!tL$o!#5i%p!#5i=l!#5i4nQ24Q5i!tt'!$crU!ts45p!#5i=l!#5i]J!#5i$q!#5i2qO!#5i?J!#E+W!#5@7!w0$!#pY%5r!#5@C!sU$s!#5@>K!#5@F!sm$t!{L&t!#5@CK!#5@@K!#5@@K!#5@@K!#5@@K!#5@F!uF$!$^M%5u!#5@FK!#5@/u!#5@\K!#BsA!~G$!#rl%5v!#5%D!sV$w!y#&wQ5mO!#4b55!%XF%5k!#Bs4o!#4<%!&0\ILO4S5yO3S5!&0\=!sK${O2S5!&0\:5l!#4<'}!#4<KL!#4<H!tL$~!#4<$60!#4<=!#o&45}Q24Q5!&0H&5s!#4<T!ts460!#4<=!#o&^KO4O3S61!#4<161O!#4<?K!#4<J!z41!#R@7LO4S62O1S6!#lc%63!#R@9!sL%4!zg%64Q5!&/;<!sQ%!$[9%65!#R@1~!~\,Q!wC8!|l15!&/;%5!&/;J!uI$6!tK&6!#6`C!sU$7!#6`>L!#6`F!sm$!#jj%68!#6`CL!#6`@L!#6`@L!#6`@!sE-fK!#6KD!u1$!$V}%69!#6KFL!#6K-69!#6K\L!#6KAyO3S6!%MJ%6:!#6KD!sV$!%ME%6;!zb2!yh+!&/;%5!&/;4!#3|$3S6<!#6KHM!#R@@MO4S6=O!#R@;!&/;'6!#o<LM!#6BHM!#R@&6?!#6?<!tj$!#6?06>Q24Q6<!t^&67!#6?T!tp46?!#6?<!tQ3!#6?OL!#6?$@!#6?2@O!#6??LO!#R@a!#3~7!x[$!$ao%6!&<;DNO4S6!&<;?N!#3~F!sm$!&<;%6!&<;DN!#3~@N!#3~@N!#3~@N!#C`@N!#C`F!uF$!#qD%6!&<PGN!#4;/!&<P]N!#4;@!~]6!t{$EO3S6!#o;%6!#o;D!sV%!#o;%6G!#3C<!t'$H!z9%!su'!sx+t!sx4!&XA%6I!#QzFN!#Qz&6J!#5?HOO4S6KO3S6L!u$=!sK$MO2S6N!#5H96H!#5H'O!#5HKO!#5HH!tL$P!#5K%Q!#5K=M!#5K4OQ24Q6J!tt'!&=`U!ts46Q!#5K=M!#5K]N!#5K$R!#5K2RO!#5K?N!#DdO!#4a7!w$$S!#4a>O!#4aF!sm$T!zm&T!#4aCO!#4a@O!#4a@O!#4a@O!#4a@O!#4aF!uF$!$]N%6U!#4aFO!#4a/U!#4a\O!#4a@!}h%!%I2%6V!#4JD!sV$WO!#4J$WQ6NO!#4'56!&C;%6L!#3q3!}6%3S6!$^cIPO4S6YO3S6!$^c=!sK$[O2S6!$^c:6M!#3]'!#mALP!#3]H!tL$!$^c%6!$^c=6!$^c46]Q24Q6!$^c&6S!#3]T!ts46!$^c=6!$^c^O!#3]$!$^c26!$^cAO!#3]H!z21!#QA7!w/$aO1S6!#kY%6b!#QA:!sL$c!ze&cQ6\!sL2!#QA,!sQ$d!sQ&d!#QA06^!~Z,Q!wA8!|j16!$`D%6!$`DJ!uI$!%Lx%6e!#DAC!sU$f!#6^>P!#6^F!sm$g!ty&g!#6^CP!#6^@P!#6^@P!#6^@!sE-fO!#6ID!u1$!#kT%6h!#6IFP!#6I/h!#6I\P!#6IAYO3S6!$Oe%6i!#6ID!sV$j!xj&j!zb2!yh+!$`/%6!$`/4!#3z$3S6k!#6IHQ!#QA@QO4S6lO!#QA:6!$_~'6m!#6@KQ!#6@HQ!#QA'!$_{=6!#mp46mQ24Q6k!tq'f!#6=T!tp46!$_{=6!#mp^P!#6=$!$_{26!$_{APO!$P^^X!ug8!#3F=R!#3FFRO4S6!%P#%6!%P#DR!#3F@R!#3F@R!#3F@!sE0c!uFGd!uF9!$c&%6!%P#GR!#3[/!%P#]R!#3[@!}}6!t{$rO3S6!%P#%6!%P#D!sV%!$c>%6t!~c=!t'$u!yY%!su'!sx+t!sx4!#o+%6v!#PaFR!#Pa'w!#4_HSO4S6xO3S6y!u$=!sK$zO2S6{!#4h:u!#4h'!$^HLS!#4hH!tL$}!#4k%~!#4k=z!#4k4|Q24Q6w!ta'X!vO9!#5#R!u/46~!#5#=z!#5#]RO4O3S70!#5#17!wF$!#5#<RO!#D>L!#4Q7S!#4QFSO4S71!z]%71!#4QCS!#4Q@S!#4Q@S!#4Q@S!#4Q@S!#4QF!uF$2!uF&2!#4QFS!#4Q-72!#4Q\S!#4Q@!}X$7!#r{%73!#4:D!sV$!#s,%74Q6{O!#3s56!%Ul%6y!#A-4!|~$3S75!#3MHTO4S76O3S77!#3M<!sK$8O2S79!#3M:z!#3M&7:!#3MKT!#3MH!tL$;!#3M$7<!#3M<78!#3M37:Q24Q75!#3M<S!#3MV!u/47<!#3M<!te3!#3MOS!#3M$=!#3M2=O!#3M?S!#3MF!zD1!#Pc7!wA$>O1S7?!{%&?!#Pc9!sL%!'&h%7@Q79!sL2!#Pc+!sQ%!#lY%7A!#Pc07;!~l,Q!w?8!||17!#y'%78!#PcI!uI$!$]|%7!$]|D!sU$!$]|?T!#6pF!sm$!#k^%7!$]|DT!#6p@T!#6p@T!#6p@!sE-fS!#6[D!u1$!$]g%7!$]gGT!#6[/!$]g]T!#6[@!#4f$!#mR%7!#mRD!sV%!#mR%7G!zb2!yh+7!sw&7!#6[3!#44$3S7!$]gIU!#Pc@UO4S7IO!#Pc:78!#6R'J!#6RKU!#6RHU!#Pc&7K!#6O=I!#6O4JQ24Q7!$][&7!$][U!tp47K!#6;=I!#6;]T!#6;$L!#6;2LO!#6;?TO!#Pc^Z!ug8!#3#CVO4S7M!z8&M!#3#CV!#3#@V!#3#@V!#3#@V!#Bq@V!#BqF!uF$N!uF&N!#3<FV!#3</N!#3<\V!#3<@!}^6!t{$OO3S7!&B6%7P!#3SD!sV$!'-u%7Q!~D=!t'$R!y:%!su'!sx+t!sx4!%PB%7S!#PDFV!#PD&7T!#4@HWO4S7UO3S7V!u$=!sK$WO2S7X!#4I:R!#4I'Y!#4IKW!#4IH!tL$Z!#4L%[!#4L=W!#4L4YQ24Q7T!#Cu<V!#CuV!u/47[!#4`=W!#4`]V!#4`$\!#4`2\O!#4`?V!#CuT[!w>9!&A8%7]!#40CW!#40@W!#40@W!#40@W!#40@W!#40F!uF$!'$U%7^!#40FW!#40/^!#40\W!#@FA!}7$_!ti&_!#3qD!sV$!$`-%7`Q7XO!#3R57!#zG%7V!#@F4Z!#3+%a!#3+HXO4S7bO3S7c!#3+<!sK$dO2S7e!#3+:W!#3+'f!#3+KX!#3+H!tL$g!#3+%h!#3+=d!#3+4fQ24Q7a!#3+<W!#3+V!u/47h!#3+=d!#3+]W!#3+$i!#3+2iO!#3+?W!#3+D!zB1!#Oy7!w?$jO1S7!$Rs%7k!#Oy:!sL$!'+1%7lQ7e!sL2!#Oy,!sQ$m!sQ&m!#Oy1g!~j,Q!w=8!|z17!%Va%7d!#OyI!uI$!&>?%7!&>?D!sU$!&>??X!#CxF!sm$!#m>%7!#m>DX!#6n@X!#6n@X!#6n@!sE-fW!#6YD!u1$!#m%%7!#m%GX!#6Y/!#m%]X!#6YAbO3S7r!ti&r!#6YD!sV$!%RO%7s!zb2!yh+!$lD%7c!#6Y4g!#6Y%t!#6YHY!#Oy@YO4S7uO!#Oy;d!#6P'v!#6PKY!#6PHY!#Oy'w!#6M=u!#6M4vQ24Q7t!tq'!&=EU!tp47w!#69=u!#69]X!#69$x!#692xO!#69?XO!$w;c!~`6!x[$!#fI%7y!~`DZ!~`AZ!~`AZ!~`AZ!#BP@Z!#BPFZO4S7!$U4%7z!~uGZ!~u0z!~u]Z!~uA!}?6!t{${O3S7!'4B%7|!#34D!sV$}O!#34$}!}}=!t'$~!xs%!su'!sx+t!sx38!~E$:Q80!#OZFZ!#OZ&8!'19I[O4S82O3S8!#4#=!sK$4O2S85!#4&:~!#4&&86!#4&K[!#4&H!tL$7!#4,$88!#4,<84!#4,386Q24Q81!#CT<Z!#CTV!u/488!#4A<!te3!#4AOZO4O3S89!#4A189O!#4A?Z!#CTI!#3Q7[!#3Q@[!#3Q@[!#3Q@[!#3Q@[!#3QF!y#$!$bX%8:!#3QF[!#3Q-8:!#3Q\[!#3Q@!|X%!%F3%8;!#3:C!sV%<!#3:$8<Q85O!~s68!#xq%83!~a4!{~%3S8=!~MI\O4S8>O3S8?!~M=!sK$@O2S8A!~M:84!~M+B!~ML\!~MI!tL$C!~M&D!~M>@!~M5B!~M$=!~M=[!~MW!u/48D!~M>@!~M^[!~M%E!~M3E!~MA[!~MC!z@1!#Ny7!w=$FO1S8!&@;%8G!#Ny9!sL%!&@1%8HQ8A!sL2!#Ny+!sQ%I!sQ&I!#Ny08!#v8,Q!w;8!|x18!&IV%8@!#NyI!uI$J!tK&J!#NyC!sU$K!tb,Z!tbF!#C?5!sm$!$T5%8L!#C?C\!#6l@\!#6l@\!#6l@!sE-f[!#6WD!u1$!#m~%8M!#6WF\!#6W/M!#6W\\!#6WA>O3S8!#mI%8N!#6WD!sV$O!xj&O!zb2!yh+!$$G%8?!#6W4C!#6W%P!#6WH]!#Ny@]O4S8QO!#Ny:8@!#6N'R!#6NK]!#6NH]!#Ny&8S!#6K=Q!#6K4RQ24Q8P!tq'K!#67T!tp48S!#67=Q!#67]\!#67$T!#672TO!#67?\O!#wt^_!ug8!~'>^!~'A^!~'A^!#Aq@^!#AqF^O4S8!$d>%8!$d>G^!~@0!$d>]^!~@A!|b6!t{$VO3S8!%V]%8W!~WE!sV$X!~W&X!}H=!t'$Y!x>%!su'!sx+t!sx4!$Uc%8Z!#NDF^!#ND'!%STI_O4S8\O3S8!'wN=!sK$^O2S8!'wN:8Y!#3M'!'wNL_!#3MH!tL$!'wN%8!'wN=8^!#3P4`Q24Q8[!#Bu<^!#BuV!u/48!'wb=!te3!#3dO^!#3d$!'wb28!'wbA^!#BuG!#307_!#30@_!#30@_!#30@_!#30F!x^$!#jK%8!&B-G_!#30/!&B-]_!#>JA!|7$!%Ph%8!%PhD!sV%!%Ph%8fQ8!'s478!#z|%8!'s44!{]%3S8!&B-I`O4S8hO3S8!&B-=!sK$jO2S8!&B-:8!'s4'8!&B-L`!~+I!tL$!&B-%8!$a1=8!&B-48l!~+$g!~+=_!~+W!u/48!$aE=8!&BB^_!~+%!$aE28!$aEA_!~+A!z>1!#My7!w;$pO1S8!#p,%8!&B4:!sL%!%PY%8rQ8!&B4<!sQ%!#nc%8!&B418!&B4?`!|v48!&B4%8!&B4J!uI$!$]t%8!&B4D!sU$!&B4?!tb5!#My5!sm$!$^@%8!&B4D`!#Bt@`!#6j@`!#6j@!sE-f_!#6UD!u1$!&B4%8!&B4G`!#6U/!&B4]`!#6UAhO3S8!&B4%8!&B4D!sV%!&B4%8y!zb2!yh+!$qM%8!&B44!#4-$3S8!&B4Ia!#My@aO4S8!&B4<8!&B4'8!$bjLa!#6LHa!#My'!&B4=8!%R048|Q24Q8!&B4&8!&B4U!tp48!&B4=8!%R0^`!#65$!&B428!&B4A`O!#My^`!ug8!}d>b!}dAb!#AP@b!#APFbO4S9!#qL%90!}yGb!}y/90!}y]b!}yA!|C6!t{$1O3S92!u$&2!~8D!sV%3!~8%9!}%>!t'$!z>$!~W5!~+0!sx%5!tP&5!#MZFb!#MZ&9!'2:IcO4S97O3S9!'2:=!sK$9O2S9!'2::9!#@J%1S9!'2:Lc!#3-H!tL$!'2:%9!'2:=9!'2:49;Q24Q96!#BT<b!#BTV!u/49!'2N=9!'2N^bO4O3S9!'2N29!'2NAb!#BTE!~g8c!~gAc!~gAc!~gG!x=$!#ay%9?!~gGc!~g0?!~g]c!~gA!{n%!#jN%9!'yZD!sV%!$dd%9AQ9!',L79!$d=%9!&J-4!{<%3S9B!}cIdO4S9CO3S9D!}c=!sK$EO2S9F!}c;!',U'9G!}cLd!}cI!tL$H!}c&I!}c>E!}c5G!}c$B!}c=c!}cW!u/49I!}c>E!}c^c!}c%J!}c3J!}cAc!}c?!z<1!#M77!w9$KO1S9!#pN%9!+ar:!sL%!'x=%9MQ9F!sL2!#M7+!sQ%!+b-%9!,,u0Q9H!~d,Q!w78!|t19!$hz%9E!#M7I!uI$!#nF%9O!#M7C!sU$!,/='!#M76!tb5!#M75!sm$!'v&%9Q!#M7CdO!#M7?d!#BQ@d!#6h@!sE-fc!#6SD!u1$!&B1%9R!#6SFd!#6S/R!#6S\d!#6SACO3S9!$_%%9S!#6SD!sV$!&CS%9T!zb2!yh+!$qo%9D!#6S4H!#6S%U!#6SHe!#M7@eO4S9VO!#M7:9E!#6J'W!#6JKe!#6JHe!#M7&9X!#6G=!'yl49WQ24Q9U!tq'P!#63T!tp49X!#63=!'yl^d!#63$Y!#632YO!#63?dO!#M7^a!ug8!}E>f!#A/@f!#A/FfO4S9!#ox%9Z!}ZGf!}Z0Z!}Z]fO!#LpR!t{$[O3S9!&?`%9\!}qE!sV$]!}q&!#qJ=!t'$!uu$!~85!#Lp0!sx$!$_}%9_!#LpFf!#Lp'`!~^IgO4S9aO3S9b!u$=!sK$cO2S9d!~g;!#hF'9e!~gLg!~gI!tL$f!~j&g!~j>c!~j5e!~j$`!#B3<f!#B3V!u/49g!~~>c!~~^f!~~%h!~~3h!~~Af!#B3C!~F8g!~FAg!~FG!wt$!#`O%9i!~FGg!~F0i!~F]g!#<zA!{M$!#h|%9j!~/E!sV$!'y%%9kQ9dO!#<z6!%]4%9b!#<z4f!}B&l!}BIhO4S9mO3S9n!}B=!sK$oO2S9p!}B;c!}B+q!}BLh!}BI!tL$r!}B&s!}B>o!}B5q!}B$l!}B=g!}BW!u/49s!}B>o!}B^g!}B%t!}B3t!}BAg!}B=!z:1!#LM7!w7$uO1S9!#nz%9v!#LM:!sL$!&>8%9wQ9p!sL2!#LM,!sQ$!+g?%9x!#LM1r!~b,Q!w58!|r19!+`&%9o!#LMI!uI$!#lr%9y!#LMC!sU$z!tb,Z!tbF!#LM5!sm$!&8J%9{!#LMChO!#LM?!sE0a!sEAb!sE?fg!#6QD!u1$!$[[%9|!#6QFh!#6Q/|!#6Q\h!#6QAmO3S9!+hW%9}!#6QD!sV$~!xj&~!zb2!yh+!,Q9%9n!#6Q4r!#6Q$:0!#6QHi!#LM@iO4S:!}S$!#6H8!$ga%1S:2!#6HKi!#6HHi!#LM&:!,O7=!tj$!#6E0:2Q24Q:0!tq'z!#61T!tp4:!,O,=!tQ3!#61OhO4O3S:4!#611:4O!#61?hO!#LM^b!ug8!#@f=j!#@fFjO4S:!#nL%:5!};Gj!};/:5!};]j!#L-S!t{$6O3S:!%D&%:7!}RD!sV%!+i=%:!#ov=!t'$9!w9%Q!}q2!}F0!sx%!$^s%::!#L-Fj!#L-&:;!~?IkO4S:<O3S:=!u$=!sK$>O2S:?!~H::!#g;':@!~HLk!~HI!tL$A!~K&B!~K>>!~K5@!~K$;!#Aj<j!#AjV!u/4:B!~_>>!~_^j!~_%C!~_3C!~_Aj!#AjA!}}8k!}}G!wS$!#^}%:!&>NGk!}}0!&>N]k!}}A!{+%!#gR%:!,SxD!sV%!,Sx%:FQ:?O!}G6:!+q,%:=!}54!zR%3S:!,SxIlO4S:HO3S:I!|y=!sK$JO2S:K!|y;>!|y+L!|yLl!|yI!tL$M!|y&N!|y>!'we4:L!|y$G!|y=k!|yW!u/4:N!|y>!'wy^k!|y%O!|y3O!|yAk!|y;!z81!#Kc7!w5$PO1S:!#mN%:Q!#Kc9!sL%!+dH%:RQ:K!sL2!#Kc+!sQ%!'-y%:S!#Kc0:MO!#Kc=l!|p4:!'#d%:J!#KcI!uI$!#kF%:T!#KcC!sU$UO!#Kc=l!#KcF!sm$!%@}%:V!#KcCl!#Kc@l!#Kc@l!#Kc@!sE-fk!#6OD!u1$!$Xz%:W!#6OFl!#6O/W!#6O\l!#6OAHO3S:!'09%:!,RZD!sV%!,RZ%:Y!zb2!yh+!&M/%:!&M/4!#4$$3S:Z!#6OHm!#Kc@mO4S:[O!#Kc::J!#6F'\!#6FKm!#6FHm!#Kc']!#6C=!&@04:\Q24Q:Z!tq'U!#6/T!tp4:]!#6/=!&@0^l!#6/$^!#6/2^O!#6/?l!#Kc_c!ug8!|tDnO4S:!#lx%:_!|tGn!|t0_!|t]n!#KDS!t{$`O3S:a!u$&a!}3E!sV$b!}3&!#nJ=!t'$c!vr%!}R3!#KD0!sx$!$\<%:d!#KDFn!#KD'e!}xIoO4S:fO3S:g!u$=!sK$hO2S:i!~%;!#f0':j!~%Lo!~%I!tL$k!~+&l!~+>h!~+5j!~+$e!#AI<n!#AIV!u/4:l!~@>h!~@^n!~@%m!~@3m!~@An!#AIHd!w29!#]S%:n!}\Go!}\0n!}\]o!#;RA!zc$!#f$%:o!}EE!sV$p!}E&pQ:i!|~7:!&J4%:g!#;R4k!|X&q!|XIpO4S:rO3S:s!|X=!sK$tO2S:u!|X;h!|X+v!|XLp!|XI!tL$w!|X&x!|X>t!|X5v!|X$q!|X=o!|XW!u/4:x!|X>t!|X^o!|X%y!|X3y!|XAo!|X9!z61!#Jy7!w3$zO1S:!#kz%:{!#Jy:!sL$|!zi&|Q:u!sL2!#Jy,!sQ$!%Fm%:}!#Jy1wO!#Jy=p!#Jy4!'4n%:t!#JyI!uI$!#ir%:~!#JyCpO4S;0O!#Jy=p!#JyF!sm$!&:y%;!&:yDp!#Jy@p!#Jy@p!#Jy@!sE-fo!#A'D!u1$2!u1&!&:dGp!#6M-;2!#6M\p!#6MArO3S;!%@q%;!&:dD!sV%!&:d%;4!zb2!yh+!&Hq%:s!#6M4w!#6M$;!&:dIq!#Jy@qO4S;6O!#Jy;t!#6D&;7!#6DKq!#6DHq!#Jy&;!%M,=!tj$!#6A0;7Q24Q;!&:X&;0!#6,T!tp4;!%Lq=!tQ3!#6,OpO4O3S;!%Lq2;!%LqAp!#Jy\!|U>!x[$!#kL%;!%KAGr!|U/!sx6!sF$!|i[r!#JnSrO4S;;O3S;!'qx%;<!}$D!sV%=!}$&!#m2=!t'$>!vg%!}G3!|t0!sx%!$Yq%;?!#JnFr!#Jn&;@!}mIsO4S;AO3S;B!u$=!sK$CO2S;D!}v:;!#e9';E!}vLs!}vI!tL$F!}y&G!}y>C!}y5E!}y$@!#A<<r!#A<V!u/4;G!~5>C!~5^r!~5%H!~53H!~5Ar!#A<=!}9;s!}9Bs!}9_s!}9A!z@%!#]~%;I!|zE!sV$!%K{%;JQ;D!|[7;!,Zr%;!,Zr4!yf%3S;K!|5ItO4S;LO3S;M!|5=!sK$NO2S;O!|5;C!|5+P!|5Lt!|5I!tL$Q!|5&R!|5>N!|55P!|5$K!|5=s!|5W!u/4;R!|5>N!|5^s!|5%S!|53S!|5As!|57!z41!#JI7!w1$TO1S;!%DS%;U!#JI9!sL%!+`1%;VQ;O!sL2!#JI+!sQ%!'$I%;W!#JI0;!+f],Q!w/8!|l1;!%Ok%;N!#JII!uI$!%D?%;X!#JIC!sU$!,MY,Z!tbF!#JI5!sm$!$Si%;Z!#JICt!#JI@t!#JI@t!#JI@!sE-fsO!#JIC!u1$!&|=%;[!#@rFt!#JI/[!#6K\t!#6KALO3S;!$U]%;!$U]D!sV%!$U]%;]!zb2!yh+!%X@%;M!#6K4Q!#6K%^!#6KHu!#JI@uO4S;_O!#JI:;N!#6B'!%I5Lu!#6BHu!#JI'a!#6?=_!#6?4`Q24Q;^!tq'Y!#6'T!tp4;a!#6'=_!#6']t!#6'$b!#6'2bO!#6'?t!#JI\!{x;u!#?YAu!#?Y^v!#IlSvO4S;cO3S;!#l2%;!,UBD!sV%!'/H%;e!{<=!t'$f!v2%!|j3!#Il0!sx$!#cn%;g!#IlFv!#Il'h!}8IwO4S;iO3S;j!u$=!sK$kO2S;l!}A;f!}A+!'&RLw!}AI!tL$n!}D&o!}D>k!}D5m!}D$h!#@]<v!#@]V!u/4;o!}X>k!}X^v!}X%p!}X3p!}XAv!#@];!|/8w!#9=A!y6$!%HR%;q!{pE!sV$!%H\%;rQ;l!{Q7;!$]d%;j!#9=4n!{'&s!{'IxO4S;tO3S;u!{'=!sK$vO2S;w!{';k!{'+x!{'Lx!{'I!tL$y!{'&z!{'>v!{'5x!{'$s!{'=w!{'W!u/4;z!{'>v!{'^w!{'%{!{'3{!{'Aw!{'5!z21!#H`7!w/$|O1S;!$U1%;}!#H`:!sL$!#j3%;~Q;w!sL2!#H`,|O1S<!yF$4Q<0!#H`1yO!#H`=x!#H`4!$^L%;v!#H`IxO4S<!+]U%<!+]UD!sU$!+]U?x!#H`F!sm$!#h5%<!+]UDx!#H`@x!#H`@x!#H`@!sE-fwO!#H`C!u1$!+]@%<!+]@Gx!#?f-<!#?R]x!#6IAtO3S<!$T9%<5!#6ID!sV$!'qx%<6!zb2!yh+!'~=%;!,]d4!#3z$3S<7!#6IHy!#H`@yO4S<8O!#H`;v!#6@&<9!#6@Ky!#6@Hy!#H`&<:!#6=<<!'#]4<9Q24Q<!#mc&<2!#6%T!tp4<:!#6%<<!'#I^xO4O3S<!/'s2<!/'s,!#6%6xO!$7~^j!ug8!#GXPzO4S<<O3S<!$Ns%<=!{CD!sV%>!{C&>!z4=!t'$?!u&%!{b3!{70!sx%!%CN%<@!#GXFz!#GX&<A!|0I{O4S<BO3S<C!u$=!sK$DO2S<E!|9:<?!|9+F!|9L{!|9I!tL$G!|<&H!|<>D!|<5F!|<$A!#?S<z!#?SV!u/4<H!|P>D!|P^z!|P%I!|P3I!|PAz!#?SB!{f/!xm%!$N]%<J!{OE!sV$K!{O&KQ<E!{07<!'ti%<C!zv4!x;%3S<L!zbI|O4S<MO3S<!-~N=!sK$OO2S<P!zb;D!zb+Q!zbL|!zbI!tL$R!zb&!&08=<O!zb5Q!zb$L!zb={!zbW!u/4<!&0L=!te3!zbP{!zb%!&0L2<!&0LA{!zb3!z01!#G57!w,$UO1S<!$TQ%<V!#G59!sL%!#hD%<WQ<!/+T<!sQ%!#gJ%<X!#G50<!/+=?|!#9P3<!,R2%<!,R2J!uI$!$RI%<Y!#G5C!sU$ZO!#G5=|!#G5F!sm$!#fd%<[!#G5C|!#G5@|!#G5@|!#G5@!sE-f{O!#G5C!u1$!#g+%<\!#G5F|!#G5/\!#G5\|!#?/@!#4R$!&#0%<]!#6GD!sV$!-=J%<^!zb2!yh+!#oY%<N!#6G4!/'W%<_!#6GH}O4S<`!#G8>!sH$aO!#G8:<!,Q&'<b!#6AK}!#6AH}!#G8'c!#6>=a!#6>4bQ24Q<_!tq'Z!#6&T!tp4<c!#6&=a!#6&]|!#6&$d!#6&2dO!#6&?|O!$4=d!zh0`O3S<!&/k%<!&/kD!yb6~O4S<fO3S<!/&9%<!$T#=!sS$h!tc%!{F3!#Fq0!sx$!%?[%<i!#FqF~!#Fq'j!{lHp+01@O4S<kO3S<l!u'<!sN+mO2S<n!{x;!$LU'<o!{xK!t$&O!{{E!tR+p!|%&q!|%>m!|%5o!|%$j!#?A<~!#?AU!u58<q!|@>m!|@^~!|@%r!|@3r!|@A~!#?D@!{C/!xw%!&/j%<sQ<n!ze7<l!zS&l!#7,4p!z?&t!z?LAO4S<uO3S<v!z?@!sN$!xh$x!z?;!-6$'<y!z?OA!z?L!tR$z!z?&{!z?>w!z?5y!z?$t!z?<!yb&!zBX!u84<{!zB>w!zB]!{W'3S<|!zE3|!zE@!s`'1!zF;!#Fd6!w:+}O1S<!-|o%<~!#Fg:}O1S=!#fK%=0Q<x!sL2!#Fg,!sQ$!#eQ%=1!#Fg1!%Bw,Q!w5;!#Fj1!&48%<w!#FjH!uO'=2!tQ&2!#FmB!sX+3O!#Fp<!tk9!#Fs4!ss+!#dz%=4!#FvB!t$1!#Fy6!sH4a!sHDb!sHB!yJ%!#G,B!uC+!#eT%=!%:gF!s[&!~O,=!%:j\!w<:!#?L/uO3S=!,EH%=!,EHD!sV%!,EH%=7!{12!z4+!#n/%<!'tk4!#4T$3S=8!#7/KBO4S=9!#G9=!sK+:O2S=;!#7+:w!#7+&=<!#7+NB!#7+K!,sm%2S=!&+i==:!#7%3=<Q24Q=8!td&=3!#6jW!tv4=!&+X=!tT3!#6jRAO4O3S=!&+[2=!&+[@!zO+O2!s$S!#GN/!zP/=9O3S=!/kv%=?Q=;O!zP6!y}F!,ep$=!#fJ%=!#fJF!s]&!{8&A!{8L!,Wf$=B!{8@DO4S=CO!#ON:!s[9C!#=?&1S=D!{LOD!{LL!tf$E!{O&F!{O>!$R24=D!{O$A!#?R?C!#?RY!u84=F!{f>C!{fa!yC&G!{f3G!{fDC!#?R8!zg'=!$O_%=!$O_4!w;%3S=H!z#LEO4S=IO3S=J!z&@!sN$KO2S=!,FU:=!$Oe'=M!ynOE!ynL!tR$!,F[%=!,F[==!,F[4=M!yn$H!yn@D!ynZ!u84=!,Fu==K!yna!~x&!,Fx2=P!ynD!,cc/!#5R0!#F@:!w8$QO1S=!&'U%=!,F`:!sL%!%>e%=SQ=L!sL2!#F@+!sQ%!%=k%=!,F`1=!,F`>!w3'!#@=0=!,Fc%=K!#F@L!uO$!,Ff%=U!#F@F!sX$!,Fi>!tk9!#F@8!ss$!%=<%=W!#F@FE!#F@CE!#F@CE!#F@CE!#F@0DO!#F@F!uC$!%=n%=X!#F@IE!#F@/X!#F@_E!#F@@!#55$!,G/%=!,G/D!sV%!,G/%=Z!{12!z4+!#vj%=!,G/4!#4R$3S=[!#7,K!,_d$=\!#7&?FO4S=]O!#>-:=!,G8'=^!#7#NF!#7#K!tO$_!#7#%`!#7#=]!#7#4^Q24Q=!&r_&=V!#6hW!ty4=`!#6h=]!#6h`E!wZ%a!#6h2aO!#6hBE!#F@_!yx+!#p-%=\!yx5!wK$3!yuLG!$5Y?!sH&S=bO!yr<b!yr+c!yrOH!yrLHO4S=d!yr&e!yr=!u59!sd$f!z45cQ2!/U+'O!un:!vi$!#>W?G!#>WY!ut4=e!zm>f!zma!,^Q$=g!zm3g!zmDG!#>W3!xe+!$Rb'=h!xeOI!xeLIO4S=i!xe&j!xeS!sd$!$S&4=h!xe,!yj%!xNAH!xNZ!u]4=j!xN>k!xNa!,T^$=l!xN3l!xND!,Ta,!#3g/!#C};!vu$mO1S=!%At%=n!#C}:!sL$oO!#;r$!/o@&=kO2S=!&%#<!s\%q!s\&q!#D01i!#D0AI!#D04!'mA%=k!#D0L!uZ$!$U#%=r!#D0F!sX$s!#D0AI!#D0I!ss$!%:Q%=t!#D0FI!#D0CI!#D0CI!#D0CI!#D00H!#D0G!uC$!$I#%=u!#D0II!#D0/u!#D0_I!#D0@!#;[8!u+$vO3S=!#iy%=w!#DJD!sV$!&0y%=xQ=!&%h7!#=$/!sY%!'e]%=!+M$4!#5T$3S=z!#=eKJ!#=eCJO4S=!&u`<=!$[]'=|!#7~NJ!#7~KJ!#cp'!&uf==!&uf4=|Q24Q=!&uf&=s!#7?W!tv4=!&ui=={!#7?`I!#7?$!&ul2=!&ul@!zu+O2!s$Sf0!x8-!,>c&!x5OK!x5LKO4S>0!x8$!#=2R!sa$1!xO4!u0+>!-z:%1!#=B+!t8%!#=B@K!#=BYL!ujLLO4S>!0Z=$!yK=!uj9!sa$3!yea!,O]$>!&0s2>4!yeDK!#=~4!w3+3!w352!w3EL!w3ZM!w3LMO4S>5!w3X!sa$6!w3a!,DQ$>7!w337!w3D!,DT'!#8H0!#B1:!t{$8O1S>!,Ma%>9!#B19!sL%:O2Q14Q>:!#85%>6O2S>;!sW2!#B1+!s\%!'g,%><!#B10>5!#B1AM!#<-3>!#x@%>6!#B1L!uZ$!%Cj%>=!#B1F!sX$>!#B1AM!#B1I!ss$!%D?%>?!#B1FM!#B1CM!#B1CM!#B1CM!#B10L!#B1G!uC$!#sp%>@!#B1IM!#B1->@!#B1_M!#B1V!u+$AO3S>!#nc%>B!#B1C!sV%!/-%%>CQ>!#wED!sY%!&2U%>!&jT4!#3W$3S>E!#B1KN!#B1CNO4S>FO!#B1:>6!#B1&>G!#<zNN!#6%K!tO$!&z+%>!&z+=>!/tF4>GQ24Q>!%KD&>>!#7|W!ty4>!&ys=>F!#7@`M!#7@$!&yv2>!&yv@!zx+O2!s$S!#_d%!x>+F!#;x4H!#;xDN!#;xYO!xuLO!#H$%!#;uR!t0%!wX^!,>A$>!/x~2>K!wXDO!#;r-!tES!,0I$>!+^d2>L!tED!,0L%!#3N0!#=7:QO4S>MO1S>!$Sq%>N!#=7:!sL$!&}g%>O!#3;?!s|$PO2S>QO!#=Q;!sv$!&6K%>R!#=Q0!xr9!s}$S!#=kAQ!#=k4!+\,%>P!#=kL!t9$!#wS%>T!#=kF!sX$U!#=kAQ!#=kI!ss$!$`v%>V!#=kFQ!#=kCQ!#=kCQ!#=kCQ!#=k0P!#=kG!uC$!#xE%>W!#=kIQ!#=k/W!#=k_Q!#=kV!u+$XO3S>!#vB%>!#vBD!sV%!#vB%>ZQ!{e1!#=k8!sY$!$bm%>[!#=k4S!#=k%\!#=kKR!#=kCRO4S>!#vQ<>P!#=k'!#vQOR!#7tK!,5n%2S>!,PK=>!#vN4>^Q24Q>!&8y&>U!#9lW!tv4>!,PN=>!#vNaQ!#7o$!,PQ2>!,PQ@!zu+O2!s$Sf0!trT!yH$!to2!saJS!sa$!uACS!#:2,!t/RT!t/H!+z25!#;9:UO4S>aO1S>!&uK%>!,SY:!sL%!,SY%>c!|a@!s|$dO2S>!+YF<!sv%!'jn%>f!#;9F!s}$g!#;9A!+ty4>!%Kt%>d!#;9L!t9$h!tk&h!#;9F!sX$i!#;9AU!#;9I!ss$!%D8%>j!#;9FU!#;9CU!#;9CU!#;9CU!#;90T!#;9G!uC$!#qU%>k!#;9IU!#;9/k!#;9_U!#;9V!u+$lO3S>!/wS%>m!#;9D!sV$!+`5%>nQ>!+ZI7!#;90!sY$!&7m%>!0Ws4>!+Z[%>p!#;9KV!#;9CVO4S>!t7$!#;98!+Za'>r!#;9NV!#;9KV!#;9'!'#X=!tp$!#;91rQ24Q>p!tw'i!#;9W!tv4>!'#G=!tT3!#9ERU!#;9$!'#J2>!'#J@!zu+O2!s$Sf0!#9MSV!#9MGWO4O1g00o[S>u!{5-!#9R:XO4S>vO1S>!xX$x!{H$!$aY$S>yO2S>z!{~1EQ!sU%{O2S>|!|R${!{-@!t0$}O2S>~O2S?0O2S?!~G/!#9d,vO1S?2O2S?!sA$?2Q1LO2S?4O2S?5!sZ1DO1S?6!zy:XO4S?7O2S?8Q1:Q?7!uG%?9O2S?:!so,?6!#:?9!sg$;O2S?<!sg$;!sg&=O2S?>!v00!uR$??!vW$!%Nn$S?@O2S?A!sM-!#:a:!t6$BO2S?C!t^$!,>G$S?!sl$E!tw1X!sg<FO2S?G!tw$!0Lr$S?HO2S?I!sg1Z!sg<JO2S?K!sg$!&`@$S?!w?$M!xj1[!sg<NO2S?O!sg$!,0s$S?PO2S?Q!tP1_!sg<RO2S?S!sg$!$KA$S?TO2S?U!sg1`!sg<VO2S?W!sg$!%3,$S?XO2S?Y!sg1a!sg<ZO2S?[!sg$Z!sg&\O2S?]!sg1b!sg<!ul$_!sg$!1$<$S?`O2S?a!sg/!}Z%2S?bQ1:!s3$!sQ&cO2S?d!w61d!t:<eO2S?f!t:$!1Wl$S?gO2S?h!sd$!#=I=!+pO/?!1WaCS?i!uu1j!ta<jO2S?k!ta$!+#9$S?lO2S?m!uJ1!#=kD!st$nO3S?oO2S?p!sy$!#<c$S?!s'$r!sy1!sf-Q!s_%sO2S?t!u&$sQ!#3~$uO2S?v!s_'!sb+t!sb4wO2S?x!tC$!$,>$S?yO2S?z!#<j+?!+YA%?{O1S?|Q!#>1HY!#>1CYO4S?}O!#>1'S?~O2S@!#cw1}!#>7&@!$#3OY!#>7K!+qx'@!$#3=!tv$!#<a%S@!vt'@1Q24Q?!01}&?F!#>:W!ty4@!#dt=!tW14Q!#>=U!+r+$@5O3S@6!u@$!#=2&@5!#<`%S@7!{l,!#<i8XO4S@8O2S@9Q1:Q@!,Op$S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@!s]$EO2S@FO2S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2Q>uQ>xQ>yg0106S@!%DD$]O2S@T!u[$5Q1!tT$U!{v'!%:o%1!$tP$!vt'V!s/'W!sN'!s\$Xg010^S@Yg011:S@!0TS$]f1O3pB0000i212HapB0121S@[Q@XQ@Y!si'!t-+pB1!sF$\Q!to&!w6$]Q!td,p!td,!1/W'S@^!s/'_!t#&!tO&p!tO,!tI'`!tI1q!tI3a!tI'!wF$b!tI-C!tI,!&>6'S@c!s/'d!tI1C!tI5e!tI1D!tI3ff1g011^S@gg0128g012^!w&'O2Q@UeS@hO1S@iQ@cf4Q!s3%jQ@^f7!s3&kQ@Vp-0Q10g013?S@lg013_S@mO1Q29Q@mO1g01=oS@nQ10f1O2S@og014iS@p!|%$g01>MS@qg015kS@r!s;'6VS@sg0175S@tQ@tg017US@ug01?1S@vQ!sQ&Q@sQ!sG$Q!sB$5GS@w!sB:85S@x!tz%8`S@y!~v$5O2g019CS@zg01?US@{!s>$!|8$|O4g019jS@}O7S@~g01@8SA0!t/7f3O6SA1O7SA2g01@\SA3Q@tO1Q@~O8g01:J!s],uO2SA4g01:lf0f2Q@gQ1hg01;^SA5!#4c%hg01<>f0f2O2QA5O3dg01<j!u+%f1O3O4SA6i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y<$5i264__p!s4%6SA7!x;%!#:F'f0O2!w{$A8!s7&!s3$9!y`-5!s+$6SA:!#Jz%!#Ih:bO4SA;O1SA!/<?$QA<p+01\O3i277__arith!ts$7i287__sat31!s7$8i29!s7%29!s7$9i2:!s7&7!s7$:i2;!s7&6!s7$;!s='<!s=&8!s7$<!se'=!t/&0!s7$=!t5%Q@TQ@WQ@[Q@\Q@]Q@_Q@`Q@aQ@bQ@dQ@eQ@fQ!{u$Q!{n$Q!{g-Q@lQ!{]/Q@oQ!{I&Q@q!yG7Q!{'9QA1Q!{%9Q!z|$Q@|g01CcSA=g01BbSA>!s<$!{5%?O2SA?g01CESA!1xY$O3SAAO4Q!{&$ABO7Q!zW'ABO8QA4QA!vR%2!yH%!y?%!y7%!y/'C!y/+f1!1kF%!#^l%:f1!#3c2!y%+Df0!#4,%A<!x_/!xT%!w:%!wW%!wt%!x$/!wu/!wj/O4Q>uQ?1Q@RQ>uQ>|Q?0!w~YQA7Q!zt%4Q1EQ!zZ%E!#A_?!{&$FO2SAGO2QAE!#<m$!uF`!z2`!z55g01A>SAH!sA$nQ10f2O2f1g014KSAI!yj$O4SAJ!z[[!#5R84O6SAK!zvCQ@zg01A\Q10QA?Q!#6h%!2%@%2SALO3!zf+M!zf/M!zfCi2>4__x2!s4$>!zt'N!vE,13f2Q14f0!xN%f!$@V'4f1!s9&2!#G#+!{,->!{3'O!{3,EO2QAF!xn+4!xn_!{6&5Q@Q!s/$3Q?4!y&rQ!x\\!x>?g01B?SAP!xI%O2Q@zQAL!x-+QQAK!x1/Q!#3qG!x%&!w~/!w;$Kf0O1f1O2f!w{%Q1Kf1O1f!wx>!wu&M!~7&!$%n$Q!s-$p!#on$!w}_!wi~!wiQ!}+H!w_/S!w\/S!w\[!|\&!|V%!|T$!wRF!#_Y%ARO2Q1LQAR!wOf!|N&:Q@P!s/$8Q?9!#=^~!#=^L!w]@!|F%AA!|F%@|!we+TQA1!wh/T!#=9JU!#CB/?6!#CB&!s4&1!#=98V!#C<%O!#;5;!#[o$QAWp+01P!#;3~!#;3:QACQ!#?2&?6QAW!t]k!yR&>Q@O!s/$<Q?=!tq[UQ!vj+Q!vj<X!vj&Xp+01L!vj~!vjLX!t]k!vj&AQ@N!s/$?Q?@!#Bvb:QA!#g~$QAFp+01H!vP~!vPH15QAF!t]k!vP&EQ@M!s/$CQ?D!#4h~!#4hi!#K/%S!#4h3Y!#4h1Y!#4hH!#Q%0S!#4e-1S!#4e8!wS&T!|v<ZQ1WO2QAZp+01D!#Ho~!#HoA!#O{~!#O{1!wT$!wb%WO2!w\+[!wY/[!wYRf1!#GZ%W!#GS,W!wY>SQAZ!w?k!|-&IQ@L!s/$GQ?H!#7DeX!yL<!/OU$QA\p+01@!#7D~!#7DJ\!t]k!vj&MQ@K!s/$KQ?L!vjfZ!vj<!18Q$QA]f{!vg~!vgL]!tZh!vd&QQ@J!s/$OQ?P!#;&d!#z}8!vd$!,w]$QA^fw!#4s~!#4s~!#4sQA=Q!#]f$A?QA@Q1VO1!#Uk,_!#4{-_!#G@J`!#]S4^!#]S,^!#G@8a!#>1+!wJi!yT&UQ@I!s/$SQ?T!}:f_!yT<!$BL$QAbfs!}:~!}:Lb!tZh!vd&YQ@H!s/$WQ?X!vdf`!vd<c!vd&cfo!vd~!vdLc!tZh!vd&]Q@G!s/$[Q?\!vdfa!vd<!$GE$QAdfk!vd~!vdLd!tZh!vd&aQ@F!s/$_Q?`!vdfb!vd<e!vd&efg!vd~!vdLe!tZh!vd&dQ@E!s/$bQ?c!vddp+01a!#nW$+01ap+01_!vQ~!vQJ!tZ$!tam!vX&hQ@D!s/$fQ?g!#?ved!z><f!#?v%ff!vk~!vk?`Q!#=--f!tZh!vd&iQ@Cf!#kJ$mQ@B!s/$kQ?l!~/fj!vo<g!~/&gfW!~/~!~/Lg!tZh!vo&rQ@A!s/$pQ?q!zUf!$<pD!vq$hO3SA!&='$QAifS!#G_~!#G_~!#G_ao!#G_/jO7SAk!#Gb+j!#U_U!wN$qO2O2SAl!#Gb%qO2SAm!#Ue;5QAi!wMh!yi&vQ@@!s/$tQ?u!yic4!$B`0!yO%nQ!#}q$nfO!}G~!}G>NQ!#y`-nO!#y`$nfO!#p5f@0Q@?!v_$zQ?~!s/$xQ?y!{K\!{Nt2!#y+0@~!zfIi2?4__p!#~=$?!tg,13QA8!$5V$!$3z5!s+$?f!%F+,AWQ!%c>O!,#k$Ao!$+c?cO4SAp!$GD,AqQ1:!t,1!z;%!-<^$QArfK!#z<~!#z<=!x?tk!#~E1!#4#J!x76l!x7%m!x7>Aq!|G'r!vfhO4Q?|!#8Q_!s%'g01DJQ@mg01Djg01EV!s;%GgSAs!s1%HPSAtQAtg01HoSAu!2z-$g01F?!sG%Fh!sZ&I!$/X%Q!sa$QAtQ!sT$2O3O3g01INO2!x1'O3!$#I+H!sS$!s+%!$2$$f2!s624!s64!$2c$4O2O4O4O4f!sn9!sN'3O2O4f4!s>'O4O4!yPBg01Ja!#nDU!$2Z$@!33y&!34z%!vN$J:!$2y,A!v7$!#;N$O6SAv!#3c+!$4gf6O6!so;!t9-AMO8!$4>1!$&WHi2@4__x3!s4$@i2A4__x!sH%A!#=90!s%+fQ10f2f!xy%KESAw!|?%Q13f!'j,%f3f4O3Q!s@,4f!$Qk$?!x/$2SAx!s@%O2Q!s1'!$'a9@!s+$A!#>4+!$WH&A!$n5%A!$n5+w!$#M9cO4QApQAof:fLO7!}g_!$L1$!#;3%3Q@>f=!s1$4Q@=f9!s1$6Q@<f5!s1$7Q@;f1!s1$9Q@:!#I`d!$Sg8bO4SA!1\/$QAyf:!#I`~!#I`Jy!tZh!~r%!s$QQ13Q!$kc$!$jm$!$j?%2Q?!/ze+?!/$T%!$hZ$!$gw%2Q?F!sH,J!sH&Q!s7'!&oj+?!&/,+?!&nD+?^!$yT-!-TT%!$bW$!$ac%2Q?j!s=&r!s+$vQ13Q!$]]$!$[p$!$ZE$!$Yb$@7Q12Q@8!$pUVei2B3Hag!}y$Bi2C3H!~P&Cf1f0O2n20!$[t$1012!s/$00i2D1H!sK$Di2E3H!#30%E!sX=!sS'F3H2!#3I$F!sS'11!sS;G3H2!#B#$G!t$+!sS<H3H2!$Od$H!t$EI3H2!s3%I!t$EJ3H19!s3$J!sSEK3H18!s3$K!sSEL3H17!s3$L!sSEM3H1!#?t$M!sSEN3H1!x5%N!sSEO3H1!x0%O!sSEP3H1!x0%P!sSEQ3H1!x0%Q!sSER3H1!x0%R!sSES3H1!s3%S!sSET2H!x/%T!sREU2H!x-%U!sREV2H!x,%V!sREW2H!x+%W!sREX2H!x'%X!sREY2H!x&%Y!sREZ2H!x%%Z!sRE[2H!x$%[!sRE\2H!x#%\!sR=Q1!$mK-!$YQ6g01LFSAz!s>3f2f3O5SA{O4SA|O1SA!'Hk%A!'Hk:!sL%!'Hk%A~!#M&;Q!sz$B0O2SB!%c$2!$|C+!st$B!$H|%B2!%7%B!s{&!&_i,Q!sI8O!%0z0B0!uK%B!1#~I!t5&!+0i%B4!%6{B!sV&!%cf,Z!teG!#~Q4!so&!%c|%B6!%6uB!s|/!%6s6!sF2a!sFBb!sFBc!uLHd!uL:!+s<%B7!%6~E!sY$!$rh+B7!%6|[!tq8!#bC@!t~&8O3SB!%jF%B9!%6xC!sV%!%jP%B:Q!{\1!$wy7!sY%!-S+%B!0r94B3!$wp$B!07PHQ!~>63f4O5SB!295@QB=O4SB>O!%75:B!1$%'B?!$w|J!s{$!uF%!$wz?!sN$!$wx$B!1$$=B!+tw4B?Q24QB!&cl&B5!$wuS!tr6B!1$%=B!+td]!zF%3SB!1$&2B!1$&@!z~&O2!s$SeQ!3fY4!ss$ei2]2HvpB012]i2^3Hok!s3$^i2_1!s>%_i2`1!#F7$`o").
Qed.

Lemma gz_ok_outreset : forall (g : G), gz_ok g -> gz_ok (set_xnext 0 (set_nout 0 (set_aout (g_size g) g))).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#3D[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2g0000p,3ptrp,2DSp,2ISO3g001aS1!s@4f0O4g006PS11Q11g00AkS12g00=4S13g00=RS14g00>eS15!se41O4S16O1S17O2g00BGS18Q17g00BcS19g00C@S1:g00C^S1;g00DCS1<O1O1S1=Q!s@$DhS1>Q!s%,!sD$!sH%?O1S1@O2S1AO2O2Q!tt$Q12Q!tj$EMS1BQ!tN%CO2!s>$Cg00F`S1DQ1=g00G=S1E!u,9FO2S1G!s}0g00HPS1Hg00HmS1IO1g00JFS1J!t4&K!t4&KQ1I!s`&g00@5S1Lg00KXS1M!t;9NO!t1%Lg00LkS1O!sM7!sJ&!uW&Q1FO2Q18Q1FQ!uu4:Q1;!s%'!vl&PO1S1QO1S1Rg00N<S1S!tZ9T!u;&T!sm1!s%5>Q!wG%U!wW'!s$/S1V!tb+Lg00OOS1W!t?9X!us-PdS1Y!usEg00R6S1Z!sw9[!v7&[Q19Q!y]$Q1UO1S1\O2S1]!tf0SJS1^!t?>Lg00T\S1_!sJBUoS1`!sJBWCS1a!sJBXZS1b!uwHYnS1c!uw9d!uw&dQ!ud+g006kS1eg001CS1fg00[AS1g!sg7g00\TS1hQ!sM$]4S1i!sr$3O!z7%:!yk$n010!s#$20000O3!u9+]QS1j!u9H^cS1k!sJ,g00`5S1l!uK9mO3S1n!uP&n!xI-!zL%Q!z4%oO1S1pO2S1q!~q6aHS1!t#-Q!s{%s!{X&sQ!~O1!s^,b[S1t!s^4u!t[&uQ!t;%g00cnS1vQ1eQ1fQ1Ng00dGS1wO3S1xO!su%!sm0!ua52O4S1yO3Q1D!uV$E!sH9zO2S1{O2pB1000!u%&!tG+FQ13O3O1S1|!s9%g00e[S1}!s1%flS1~!s~%g00h?S20!t47!v%%DQ!xw$Q1iQ!#4l52O4S21Q1wO2S22!y1'Q1=!y41Q1zO2O3!t|%!vz'|g00;BS23Q1x!u0'X!u0%!tH$!s8%}!s+$!t},jdS24!t}E22!y5'!zi4!t[3g00l6S25!t7$f!ti$8Q13f!vu$8f0!#5^0o!#5:'2O2i201cpB0120S26g00lWS27!tz+60S28Q1fO1g00m4S29!{}83S2:!|N&8!ug&2:O2Q1pO2!|a%nGS2;!|a9O2!s$Q!{@/Q14Q!#=M5!xC$<O1S2=!{H%2=!#9Y43!~n$S2>!s4'{O2O2S2?!sJ-HQ1IO1Q1JQ!su%@!|w%2@!#;f+Q1LQ21!#5W&Q!#;@52!#;@4zO2S2A!vL$z!th5RQ!#:y5!uJ$B!tN&BQ!#:<-Q!#:75!sU$C!te,Y!teGZ!sm9D!vc&DQ!#9r-Q!#9m5!sz,LQ!#9h5!sE0`!sEAa!sEAb!uFGc!uF9E!uF&E!uF/!}c%g!sX7!#3G+2E!#9;HQ!#965!tn6!#91,Q1yO3S2!#AI%2FQ!#8M+!zP,1Q!yK,!sE&!#61&!#4r$3S2G!#7M%!#6v43O4S2H!#7>%2HO2!#6|:z!#6|&2I!#4s7Q!#6m53!#6mH3O4!#6j%J!#6j<!tj$!#6j02IQ23Q2G!ud'C!#6e@Q!#6`5!tp42J!#6`<!tQ3!#6[$26Q!#5s&Q!#5n%Q!#5i52!#5i$K!#5i2KO!#5i'Q!#5d52!#5dVO2f0!yh-!#5e73O4O1S2L!yr&L!#5b7B!s`74O4S2MO1S2NO!#4$$N!#=n<!sS$OO2S2P!t,2!#6E,!ss$Q!ss&Q!#6E0!yF6!sz$R!#6\>4!|e42O!u_&O!#6YI!t3$S!tb&S!#6YC!sU$T!#6Y>4!#6YF!sm$U!ty&U!#6YC4!#6Y@4!#6Y@4!#6Y@4!#6Y@4!#6YF!uF$V!uF&V!#6YF4!#6Y/V!#6Y\4!#6YAl!t{9WO3S2X!u$&XQ!#H?4Q!#H:/!sV%Y!y>&YQ!{M1!sY+t!sY4Z!t1&Z!#7\4R!#7\%[!#7\%!#H'A5O4S2\O3S2]!}>=!sK$^O2S2_!#8092O!#80'`!#80K5!#80H!tL$a!#83%b!#83=^!#834`Q23Q2[!tt'T!#83T!ts42b!#83=^!#83]4!#83$c!#832cO!#83?4O!#Fqc!#7P7!w=$dO1S2e!z_&eQ2_O!#7-;!sQ$f!sQ&f!#FM1a!#6o>5!#6o4^!{G&^!#6oI!t{$g!tK&g!#6oC!sU$h!#6o>5!#6oF!sm$i!ty&i!#6oC5!#6o@5!#6o@5!#6o@5!#6o@5!#6oF!uF$j!uF&j!#6oF5!#6o/j!#6o\5!#6o@!#4Q$k!ti&k!#6XD!sV$l!y#&l!zw2!y}+]!sw&]!#6F4a!#6F%m!#6FH6O4S2n!#WK>!sH$oO2S2p!#6C:^!#6C'q!#6CK6!#6CH!tL$r!#6C%s!#6C=o!#6C4qQ23Q2m!tt'h!#6CT!ts42s!#6C=o!#6C]5!#6C$t!#6C2tO!#6C?5!#6CT!z;1!#GM7!w;$uO1S2v!z#&v!#4~0!#V%'2pO2O2S2w!s|-!#6Z,!sj$x!{4&x!#6Z1r!#6Z>6!#6Z4!zB$y!t]$o!#6]I!u?$z!tN&z!#6]C!sU${!#6]>6!#6]F!sm$|!vX&|!#6]C6!#6]@6!#6]@6!#6]@6!#6]@6!#6]F!uF$}!uF&}!#6]F6!#6]/}!#6]\6!#6]AnO3S2~!ti&~!#V%-!zP+1Q!yK,!#6'2r!#6'$30!#6'%!#5T47O4S31!#5t%31O2S3!#V+:2o!#5]&33!#5]K7!#5]H7!#V+&34!#5Z<31!#5Z333Q23Q30!tq'{!#5ZT!tp434!#5Z<!tQ3!#5ZO6O4O3S35!#5Z135O!#5Z?6O!#V+d!#Dx77O4O1S36!#3F$36Q3!s_$!zM-!#5A+!se68!se%7!se&7!#U9C8O4S38!#5l>8!{u5E!sm99!{z%39!#6$I!s[$:!ty&:!#6$C!sU$;!#6$>8!#6$F!sm$<!ty&<!#6$C8!#6$@8!#6$@8!#6$@8!#6$@8!#6$F!uF$!#k0%3=!#6$F8!#6$-3=!#6$\8!#6$@!#D%5!t{$>O3S3?!u$&?!#EvC!sV%!#lk%3@!#5n&9O!|$0!sa+t!sa4A!t9&A!#73338!#73%B!#73%!#F8A9O4S3CO3S3D!#F;<!sK$EO2S3F!#7\939!#7\'G!#7\K9!#7\H!tL$H!#7_%I!#7_=E!#7_4GQ23Q3B!tt';!#7_T!ts43I!#7_=E!#7_]8!#7_$J!#7_2JO!#7_?8O!#F;^!#6z?9!#6z$!$1<%3K!#6z03H!#6c>9!|X43!#p6%3E!#6LI!xg$L!tK&L!#6LC!sU$M!#6L>9!#6LF!sm$N!ty&N!#6LC9!#6L@9!#6L@9!#6L@9!#6L@9!#6LF!uF$!#i9%3O!#6LF9!#6L/O!#6L\9!#6L@!#3~$P!ti&P!#65D!sV$!#l[%3QQ3FO!#6,53!#yU%3D!#5s4H!#5s%R!#5sH:O4S3S!#U,>!sH$TO2S3U!#5p:E!#5p'V!#5pK:!#5pH!tL$W!#5p%X!#5p=T!#5p4VQ23Q3R!tt'M!#5pT!ts43X!#5p=T!#5p]9!#5p$Y!#5p2YO!#5p?9!#5pR!z91!#U'7!w9$ZO1S3!$;[%3[!#U'93UO2O2S3\!s|-!#6l+!sj%]!{2&]!#6X1W!#6X>:!#6X4!z@$^!t]$T!#6[I!u?$_!tN&_!#6[C!sU$`!#6[>:!#6[F!sm$a!vX&a!#6[C:!#6[@:!#6[@:!#6[@:!#6[@:!#6[F!uF$b!uF&b!#6[F:!#6[/b!#6[\:!#6[ASO3S3c!ti&c!#6[,!zP,1Q!yK,!#6%2W!#6%%d!#6%%!#5R4;O4S3e!#F;&eO!#U$:3T!#5X'f!#5XK;!#5XH;!#U$'g!#5U=e!#5U4fQ23Q3d!tq'`!#5UT!tp43g!#5U=e!#5U]:!#5U$h!#5U2hO!#5U?:O!#U$a!#DJ?;O4O1S3i!#3H%i!#TFC<O4S3j!#5/><!{85E!sm9!#ly%3k!#5CI!s[$!#l~%3l!#5CC!sU$m!#5C><!#5CF!sm$!$H/%3n!#5CC<!#5C@<!#5C@<!#5C@<!#5C@<!#5CF!uF$o!uF&o!#5CF<!#5C/o!#5C\<!#5C@!#CB5!t{$pO3S3q!u$&q!#E7D!sV$r!y>&r!#51&k!|#%!s^'!sa+t!sa4s!t9&s!#6N4j!#6N%t!#6N%!#EQA=O4S3uO3S3v!#ET<!sK$wO2S3x!#6z:k!#6z'y!#6zK=!#6zH!tL$z!#6}%{!#6}=w!#6}4yQ23Q3t!tt'm!#6}T!ts43{!#6}=w!#6}]<!#6}$|!#6}2|O!#6}?<O!#ETVLQ3z!#5z>=!{o43w!z3&w!#5cI!w~$}!{K&}!#5cC!sU$~!#5c>=!#5cF=O4S4!$Oh$Q40!#5cC=!#5c@=!#5c@=!#5c@=!#5c@=!#5cF!uF$1!uF&1!#5cF=!#5c-41!#5c\=!#5c@3uO3S42!ti&2!#5LD!sV$!t[$2Q43Q3xO!#5D53!#zc%3v!#524!~c$3S44!#52H>O4S45!#S]>!sH$6O2S47!#5/:w!#5/&48!#5/K>!#5/H!tL$9!#5/$4:!#5/<46!#5/348Q23Q44!tt'~!#5/T!ts44:!#5/<!tQ3!#5/O=O4O3S4;!#5/14;O!#5/?=!#5/P!z71!#S[7!w7$<O1S4!#ld%4=!#S[947O2O2S4>!s|-!#E}+!sj%?!{0&?!#Ei049!#6V>>!|b4!z>%@!t]$6!#6YI!u?$A!tN&A!#6YC!sU$B!#6Y>>!#6YF!sm$C!vX&C!#6YC>!#6Y@>!#6Y@>!#6Y@>!#6Y@>!#6YF!uF$!#`T%4D!#6YF>!#6Y/D!#6Y\>!#6Y@45O3S4!#i>%4E!#6Y,!zP,1Q!yK,!#6#1!#3[$3S4F!#6#%!#5P4?O4S4G!#5p%4GO!#S[:46!#5V'H!#5VK?!#5VH!tR$I!#5V%!$Xf=!tm$!#5V1HQ23Q4F!tt'B!#5VT!ts44!$Xf=!tQ3!#5VO>!#5V$!$Xf24!$XfA>O!#S^[LQ4I!#44>@!z=5E!sK7S4!$Y3%4L!#4HI!s[$MO!#4H$M!#4HC!sU$N!#4H>@!#4HF!sm$!#n:%4O!#4HC@!#4H@@!#4H@@!#4H@@!#4H@@!#4HF!uF$!#no%4P!#4HF@!#4H/P!#4H\@!#4H@!#BE5!t{$QO3S4R!u$&R!#D:C!sV%!$\j%4S!#46&L!{%%!s^'!sa+t!sa4T!t9&!#b04!#3o5!v;$wO3S4UO!#DhGAO4S4VO3S4W!#Dk<!sK$XO2S4Y!#6;:L!#6;'Z!#6;KA!#6;H!tL$[!#6;%\!#6;=X!#6;4ZQ23Q4U!tt'N!#6;T!ts44\!#6;=X!#6;]@!#6;$]!#6;2]O!#6;?@O!#DkT!#6%7A!{v44!$^y%4X!#5jI!wq$^!{R&^!#5jC!sU$_!#5j>A!#5jF!sm$`!ty&`!#5jCA!#5j@A!#5j@A!#5j@A!#5j@A!#5jF!uF$!#r1%4a!#5jFA!#5j/a!#5j\A!#5j@!#30$!#qT%4b!#5SD!sV$c!y#&cQ4YO!#5K54W!sw&W!#Cf4[!#4}%d!#4}HBO4S4e!#Rg>!sH$fO2S4g!#4z:X!#4z'h!#4zKB!#4zH!tL$i!#4z%j!#4z=f!#4z4hQ23Q4!#po&4_!#4zT!ts44j!#4z=f!#4z]A!#4z$k!#4z2kO!#4z?A!#4zN!z51!#Re7!w5$lO1S4m!yy&m!#Re:gO2O2S4n!s|-!#Re,!sj$o!{-&o!#Re1i!~P,O!w:8!{U2!z<$p!t]$f!#6WI!u?$q!tN&q!#6WC!sU$r!#6W>B!#6WF!sm$!#kH%4s!#6WCB!#6W@B!#6W@B!#6W@B!#6W@B!#6WF!uF$t!uF&t!#6WFB!#6W/t!#6W\B!#6WAeO3S4!%<\%4u!#Re-!zP+1Q!yK,!#5}2i!#5}%v!#5}%!#5N4CO4S4w!#EU&wO!#Re;f!#5T'x!#5TKC!#5THC!$#B&4y!#5Q=!#oC44xQ23Q4!tq+r!#5QT!tp44y!#5Q=!#oC^B!#5Q$z!#5Q2zO!#5Q?BO!#Rb]!#3~5C!z/5!y'5DO4S4{!z4&{!#4:I!s[$|O!#4:$|!#4:C!sU$}!#4:>D!#4:F!sm$!$^P%4~!#4:CD!#4:@D!#4:@D!#4:@D!#4:@D!#4:FDO4S5!#qt%50!#4:FD!#4:-50!#4:\D!#4:@!#B55!t{$1O3S52!u$&!#okD!sV%!#ok%5!#Bp&4{!zv%!s^'!sa+t!sa44!t9&4!#RWFD!#RW&55O!#DXGEO4S56O3S57!#D[<!sK$8O2S59!#6,:!$bX%1S5:!#6,KE!#6,H!tL$;!#60$5<!#60<58!#6035:Q23Q55!tt'}!#60T!ts45<!#60<!tQ3!#60ODO4O3S5=!#6015=O!#60?DO!#D[Z58!yq&8!#5II!wP$>!{1&>!#5IC!sU$?!#5I>E!#5IF!sm$@!ty&@!#5ICE!#5I@E!#5I@E!#5I@E!#5I@E!#5IF!uF$!$^g%5A!#5IFE!#5I/A!#5I\E!#5I@!~g%B!ti&B!#52D!sV$!%eH%5CQ59O!#5&557!sw&7!#4p3!~5%3S5D!#4\HFO4S5E!#R6>!sH$FO2S5G!#4Y958!#4Y'!#oGLF!#4YH!tL$!#oG%5!#oG=5F!#4Y4HQ23Q5D!tt'?!#4YT!ts45!#oG=!tQ3!#4YOE!#4Y$!#oG25!#oGAE!#4YL!z31!#R47!w3$LO1S5M!yw&M!#R495GO2O2S5N!s|-!#R4+!sj%O!{+&O!#R405!#pe?F!|^4!z:%P!t]$F!#6UI!u?$!$\+%5Q!#6UC!sU$R!#6U>F!#6UF!sm$S!vX&S!#6UCF!#6U@F!#6U@F!#6U@F!#6U@F!#6UF!uF$!#m<%5T!#6UFF!#6U/T!#6U\F!#6UAEO3S5!%L0%5U!#6U,!zP,1Q!yK,!#5{2I!#5{%V!#5{%!#5L4GO4S5!#nx&5WO!#R4:5!%gV'5X!#5RKG!#5RHG!#R4&5Y!#5O=W!#5O4XQ23Q5!$bb&5R!#5OT!tp45Y!#5O=W!#5O]F!#5O$Z!#5O2ZO!#5O?FO!%$Rc5!#gD%5W!#3\IHO4S5[O!#3\$[!#3\C!sU$\!#3\>H!#3\F!sm$!%?f%5]!#3\CH!#3\@H!#3\@H!#3\@H!#3\@H!#3\F!uF$!%I,%5^!#3\FH!#3\/^!#3\\H!#3\@!#AU5!t{$_O3S5!#re%5`!#CJD!sV$a!y>&a!#B8<!t'$b!zW%!su'!sx+t!sx4!$`o%5c!#QmFH!#Qm'!#oGIIO4S5eO3S5f!u$=!sK$gO2S5h!#5f:b!#5f'i!#5fKI!#5fH!tL$j!#5i%k!#5i=g!#5i4iQ23Q5!#oJ&5\!#5iT!ts45k!#5i=g!#5i]H!#5i$l!#5i2lO!#5i?HO!#D:V!#5@7!w0$m!{$&m!#5@C!sU$n!#5@>I!#5@F!sm$!$\c%5o!#5@CI!#5@@I!#5@@I!#5@@I!#5@@I!#5@F!uF$p!uF&p!#5@FI!#5@/p!#5@\I!#AvA!~G$!$^l%5!$^lD!sV%!$^l%5rQ5hO!#4b55f!sw&!#m^4!}m%3S5s!#4<HJO4S5t!#QM>!sH$uO2S5v!#49:g!#49'w!#49KJ!#49H!tL$x!#49%!#n2=5u!#494wQ23Q5s!tt'n!#49T!ts45!#n2=!tQ3!#49OI!#49$!#n225!#n2AI!#49J!z11!#QK7!w1${O1S5!%OH%5|!#QK:vO2O2S5}!s|-!#QK,!sj$~!{&&~!#QK1x!~L,O!w68!{Q2uO2S60!t]$u!#DmIJO4S61!tN%61!#6SC!sU$2!#6S>J!#6SF!sm$3!vX%63!#6SCJ!#6S@J!#6S@J!#6S@J!#6S@J!#6SF!uF$!#l0%64!#6SFJ!#6S-64!#6S\J!#6SAtO3S65!ti&5!#QK-!zP+1Q!yK,!#5y2x!#5y$66!#5y%!#5J4KO4S6!#ml&67O!#QK;u!#5P&6!$^pLK!#5PHK!#QK&69!#5M<!tj$!#5M068Q23Q66!t^&62!#5MT!tp469!#5M<!tQ3!#5MOJO4O3S6!&8h26!&8h,!#5M6JO!#QKa!#3>7!xd$;!#3>%;!#3>CLO4S6<!#3>>L!#3>F!sm$!$`2%6=!#3>CL!#3>@L!#3>@L!#3>@L!#3>@L!#3>F!uF$>!uF&>!#3>FL!#3>/>!#3>\L!#3>@!#A55!t{$?O3S6!#q\%6@!#C&C!sV%!$bp%6A!#Ap<!t'$B!z9%!su'!sx+t!sx4!$bL%6C!#Q,FL!#Q,&6!#n>IMO4S6EO3S6F!u$=!sK$GO2S6H!#5H96B!#5H'!&8GLM!#5HH!tL$J!#5K%K!#5K=!$^b46IQ23Q6!#nA&6<!#5KT!ts46K!#5K=!$^b^L!#5K$L!#5K2LO!#5K?LO!#CrN!#4a7!w$$!%NM?M!#4aF!sm$!%NM%6!%NMDM!#4a@M!#4a@M!#4a@M!#4a@M!#4aF!uF$!$_9%6!%NMGM!#4a/!%NM]M!#4a@!}h%!$^\%6!%NMD!sV%!#qG%6QQ6HO!#4'56!&Dq%6!#kx4!}6%3S6!%NMINO4S6!%NM?!sH$TO2S6!%NM:6G!#3Z'!%NMLN!#3ZH!tL$!%NM%6!%NM=6!%NM46VQ23Q6!%NM&6!%NMU!ts46!%NM=6!%NM^M!#3Z$!%NM26!%NMAM!#3ZH!z/1!#PL7!w/$ZO1S6!%NC%6!%NC:6!%NC$6!%NC8!sj%!%NC%6!%NC16!%NC?N!|Z4!z6%^!t]$!%NCJ!u?$!%NC%6!%NCD!sU$!%NC?N!#6QF!sm$!$[8%6!%NCDN!#6Q@N!#6Q@N!#6Q@N!#6Q@N!#6QF!uF$!$[m%6!%NCGN!#6Q/!%NC]N!#6QASO3S6!#lR%6!%NC-!zP,1Q!yK,!#5w2!%NC%6!%NC<OO4S6!%NC&6!%NC<6!%NC'6!%NCLO!#5NHO!#PL'!%NC=6!%NC46fQ23Q6!#l-&6!%NCU!tp46!%NC=6!%NC^N!#5K$!%NC26!%NCANO!$N#^W!ug8!~^>P!~^GPO4S6!&?_%6!&?_DP!~^AP!~^AP!~^AP!~^AP!~^G!uF$!&?_%6!&?_GP!~^0!&?_]P!~^A!#@S5!t{$kO3S6l!u$&l!#BHD!sV$!#qq%6m!#A6<!t'$n!yY%!su'!sx+t!sx4!#qM%6o!#OlFP!#Ol'pO!#C5GQO4S6qO3S6r!u$=!sK$sO2S6t!#4h:n!#4h'u!#4hKQ!#4hH!tL$v!#4k%w!#4k=s!#4k4uQ23Q6p!ta'W!vO9!#5#R!u/46w!#5#=s!#5#]P!#5#$x!#5#2xO!#5#?PO!#CLL!#4Q7Q!#4QF!w_$y!z]&y!#4QCQ!#4Q@Q!#4Q@Q!#4Q@Q!#4Q@Q!#4QF!uF$z!uF&z!#4QFQ!#4Q/z!#4Q\Q!#4Q@!}X%!$_|%6{!#4:D!sV$!$_w%6|Q6tO!#3s56r!sw&r!#@c4v!#3M%}!#3MHRO4S6~!#O\>RO4S70O2S71!#3J:s!#3J&72!#3JKR!#3JH!tL$3!#3J$7!&>V=70!#3J372Q23Q6}!#3J<Q!#3JV!u/47!&>j=!te3!#3JOQO4O3S7!&>j27!&>jAQ!#3JF!zA1!#On7!wA$6O1S7!$RZ%77!#On97!t=$S78!s|-!#On+!sj%9!{:%79!#On073!~\,O!w28!{a1!zH%:!t]$0!#OnI!u?$!#l|%7!#l|D!sU$!#l|?R!#6cF!sm$!#l|%7!#l|DR!#6c@R!#6c@R!#6c@R!#6c@R!#6cF!uF$!#l|%7!#l|GR!#6c-7!#l|]R!#6cA~O3S7!&=w%7!&=w-!zP,1Q!yK,!#611!#3e$3S7@!#61%!#5Z4SO4S7!#m6&7!z3$!#5`770!#5`'B!#5`KS!#5`HS!#On&7C!#5]=A!#5]4BQ23Q7@!tq'!#joU!tp47C!#5I=A!#5I]R!#5I$D!#5I2DO!#5I?RO!#On^Y!ug8!~?DTO4S7!%Qd%7E!~?DT!~?AT!~?AT!~?AT!~?AT!~?G!uF$!#gv%7F!~?GT!~?0F!~?]T!~?A!#@F5!t{$GO3S7H!u$&H!#B;C!sV%IO!#8W$I!#A%<!t'$J!y:%!su'!sx+t!sx4K!tP&K!#OOFT!#OO&7LO!#C$GUO4S7MO3S7!'&l=!sK$OO2S7P!#4I:J!#4I'Q!#4IKU!#4IH!tL$R!#4L%S!#4L=O!#4L4QQ23Q7L!#C'<T!#C'V!u/47S!#4`=O!#4`]T!#4`$T!#4`2TO!#4`?TO!#C'SZ!w>9!$_y%7!','DU!#40@U!#40@U!#40@U!#40@U!#40F!uF$!','%7!','GU!#40/!',']U!#40@!}7%!$]T%7W!#3qD!sV$XO!#3q$XQ7!'+l77!#|h%7N!#?{4!'+Z%7Y!#3+HVO4S7Z!#O->!sH$[O2S7\!#3%:!'+W'7]!#3%KV!#3%H!tL$^!#3%%_!#3%=[!#3%4]Q23Q7Y!#3%<U!#3%V!u/47_!#3%=[!#3%]U!#3%$`!#3%2`O!#3%?U!#3%D!z?1!#O+7!w?$aO1S7!#qz%7b!#O+:\O2O2S7c!s|-!#O+,!sj$d!{8&d!#O+1^!~Z,O!w08!{_2!zF$e!t]$[!#O+I!u?$!'-B%7f!#O+C!sU$g!te,Y!teF!#6a5!sm$h!vX&h!#6aCV!#6a@V!#6a@V!#6a@V!#6a@V!#6aF!uF$!#n\%7i!#6aFV!#6a/i!#6a\V!#6aAZO3S7!#n#%7j!#O+-!zP+1Q!yK,!#6/2^!#6/%k!#6/%!#5X4WO4S7l!#O+&lO!#O+;[!#5^'m!#5^KW!#5^HW!#O+'n!#5[=l!#5[4mQ23Q7k!tq'g!#5GT!tp47n!#5G=l!#5G]V!#5G$o!#5G2oO!#5G?VO!$sgc!}x6!xd$!$aI%7p!}xDX!}xAX!}xAX!}xAX!}xAX!}xGXO4S7!$a~%7q!}xGX!}x0q!}x]X!}xA!#?}5!t{$rO3S7!%V9%7s!#ArD!sV$tO!#88$t!#@`<!t'$u!xs%!su'!sx+t!sx4!&5y%7v!#NeFX!#Ne'wO!#B_GYO4S7xO3S7y!u$=!sK$zO2S7!'iC:7!$VF'7|!#4&KY!#4&H!tL$}!#4,%~!#4,=!'i447|Q23Q7w!#Bb<X!#BbV!u/47~!#4A=z!#4A]XO4O3S80!#4A18!wF$!#4A<X!#BbI!#3Q7Y!#3Q@Y!#3Q@Y!#3Q@Y!#3Q@Y!#3QFYO4S8!&A\%8!&A\GY!#3Q-8!&A\]Y!#>KAxO3S82!ti&!%PoD!sV%!t[$2Q83Q7{O!~s67!#{:%7y!#>}4!{~$3S84!~MIZO4S8!&A\?!sH$6O2S8!&A\:7!'di'8!$ajLZ!~JI!tL$!&A\%8!&A\=8!&A\488Q23Q84!~J=Y!~JW!u/48!&Ap=8!&Ap^Y!~J%!&Ap28!&ApAY!~JC!z=1!#N+7!w=$<O1S8!#rX%8!&Ab:8!&Ab$8!&Ab8!sj%!&Ab%8!&Ab18!&Ab?Z!|h4!zD%@!t]$!&AbJ!u?$!$]p%8!&AbD!sU$!&Ab?!te5!#C25!sm$!$^<%8!&AbDZ!#6_@Z!#6_@Z!#6_@Z!#6_@Z!#6_F!uF$!&Ab%8!&AbGZ!#6_/!&Ab]Z!#6_@85O3S8!#n|%8!&Ab-!zP,1Q!yK,!#6,1!#3a$3S8!&Ab<[O4S8!&Ab&8!&Ab<8!&Ab'8!%QAL[!#5\H[!#N+&8!'3`=8!$a{48HQ23Q8!&A_&8!&A_U!tp48!'3`=8!$a{^Z!#5E$!'3`28!'3`AZO!#v2^^!ug8!}C>\!}CA\!}CA\!}CA\!}CG\O4S8!#qb%8K!}CG\!}C0K!}C]\!}CA!#?F5!t{$LO3S8!%U-%8M!#A;C!sV%!'vz%8!#s4=!t'$O!x>%!su'!sx+t!sx4!$bS%8P!#MOF\!#MO&8QO!#B$G]O4S8RO3S8S!u$=!sK$TO2S8!$aq:8!#i3'8!$aqL]!#3MH!tL$!$aq%8!$aq=8!$aq48VQ23Q8Q!#B'<\!#B'V!u/48!$b,=8!$b,^\!#3d$!$b,28!$b,A\!#B'G!#307]!#30@]!#30@]!#30@]!#30F!x^$!'w-%8Z!#30F]!#30/Z!#30\]!#=MA!|7$!$e-%8[!~qE!sV$\!~q&\Q8UO!~R68!%^@%8S!#>#4!$]{%8]!~+I^O4S8^!#M->!sH$_O2S8`!~%;!$^L'8a!~%L^!~%I!tL$b!~%&c!~%>_!~%5a!~%$]!~%=]!~%W!u/48c!~%>_!~%^]!~%%d!~%3d!~%A]!~%A!z;1!#M+7!w;$eO1S8!%EE%8f!#M+:`O2O2S8g!s|-!#M+,!sj$h!{4&h!#M+1b!~V,O!w+8!{[2!zB$i!t]$_!#M+I!u?$j!tN&j!#M+C!sU$k!te,Y!teF!#M+5!sm$!$\~%8l!#M+C^!#Bg@^!#6]@^!#6]@^!#6]@^!#6]F!uF$!&A{%8m!#6]F^!#6]/m!#6]\^!#6]A^O3S8!'23%8n!#M+-!zP+1Q!yK,!#6'2b!#6'%o!#6'%!#5T4_O4S8p!#M+&pO!#M+;_!#5Z'!'x~L_!#5ZH_!#M+'r!#5W=p!#5W4qQ23Q8o!tq'k!#5CT!tp48r!#5C=p!#5C]^!#5C$s!#5C2sO!#5C?^O!#M+^_!ug8!||>`!||A`!||A`!||G`O4S8!&F#%8!&F#G`!||0!&F#]`!||A!#>}5!t{$uO3S8!#qd%8v!#@rD!sV$wO!#7<$w!#?`<!t'$x!ww%!su'!sx+t!sx4!#gS%8y!#LeF`!#Le'zO!#A_GaO4S8{O3S8|!u$=!sK$}O2S8~!#3-:x!#3-&90!#3-Ka!#3-HaO4S9!+]D%9!+]D=8}!#31390Q23Q8z!#Ab<`!#AbV!u/49!+]N=!te3!#3EO`O4O3S93!#3E193!#3E@`!#AbE!~g8a!~gAa!~gAa!~gG!x=$!%T5%9!%T5Ga!~g/9!%T5]a!#<eA{O3S9!%T5%95!~PE!sV$!'yj%96Q8~O!~168!%\k%8|!}w4!{<%3S97!}cIbO4S98!#LD>!sH$9O2S9:!}`;}!}`+;!}`Lb!}`I!tL$<!}`&=!}`=99!}`5;Q23Q97!}`=a!}`W!u/49=!}`=!te3!}`Pa!}`%>!}`3>!}`Aa!}`?!z91!#LB7!w9$?O1S9!%OV%9@!#LB99:O2O2S9A!s|-!#LB+!sj%!+eA%9B!#LB09!$gm,O!w&8!{Y1!z@%C!t]$!+$dJ!u?$D!tN&D!#LBC!sU$E!te,Y!teF!#LB5!sm$!$[s%9F!#LBCb!#5V-_!sEA`!sEAa!sEAb!uFGc!uF9G!uF&G!#6[Fb!#6[/G!#6[\b!#6[@98O3S9!$]|%9!$]|-!zP,1Q!yK,!#6%2<!#6%%I!#6%%!#5R4cO4S9J!#5r%9JO!#LB:9!+#,'9K!#5XKc!#5XHc!#LB&9L!#5U=J!#5U4KQ23Q9!%W$&9E!#5AT!tp49L!#5A=J!#5A]b!#5A$M!#5A2MO!#5A?bO!#LB^`!ug8!|]>d!|]Ad!|]GdO4S9!$X+%9N!|]Gd!|]0N!|]]dO!#K{R!t{$OO3S9!#p8%9!%SeD!sV%!%Se%9Q!#??<!t'$R!wX%!su'!sx+t!sx4!#fH%9S!#K{Fd!#K{&9TO!#A>GeO4S9UO3S9V!u$=!sK$WO2S9X!~g;R!~g+Y!~gLe!~gI!tL$Z!~j&[!~j>!&A{49Y!~j$T!#AA<d!#AAV!u/49[!~~>!&B7^d!~~%\!~~3\!~~Ad!#AAC!~F8e!~FAe!~FG!wt$!&@x%9]!~FGe!~F0]!~F]e!#;}A!{M$!&@C%9^!~/E!sV$!%UD%9_Q9XO!}h69!$hl%9V!#<W4Z!}B&`!}BIfO4S9a!#KZ>!sH$bO2S9c!}?;W!}?+d!}?Lf!}?I!tL$e!}?&f!}?>b!}?5d!}?$`!}?=e!}?W!u/49f!}?>b!}?^e!}?%g!}?3g!}?Ae!}?=!z71!#KX7!w7$hO1S9!$`-%9i!#KX:cO2O2S9j!s|-!#KX,!sj$k!{0&k!#KX1e!~R,O!w$8!{W2!z>$l!t]$b!#KXI!u?$!%L~%9!&?qD!sU$!&?q?!te5!#KX5!sm$!%MJ%9!&?qDfO!#KX?!sE0`!sEAa!sEAb!uFGc!uF9!$]N%9!&?qGf!#6Y/!&?q]f!#6YAaO3S9!$\q%9!&?q-!zP,1Q!yK,!#6#2e!#6#%r!#6#%!#5P4gO4S9s!#KX&sO!#KX;!&L%'9t!#5VKg!#5VHg!#KX'u!#5S=!%Q149tQ23Q9r!tq'!&>kU!tp49u!#5?=!%Pu^f!#5?$v!#5?2vO!#5??fO!#KX^a!ug8!|>>h!|>GhO4S9!'vl%9w!|>Gh!|>0w!|>]hO!#K9R!t{$xO3S9!#nd%9y!#@0D!sV$!+kp%9z!#>v<!t'$!'&:F!sx%!#e=%9|!#K9Fh!#K9'!%P/IiO4S9~O3S:0!u$=iO4S:1O2S:!~H<!'&:':!+g_Li!~HI!tL$!~K&:5!~K=:1!~K4:3!~K$!%P2=h!#@xV!u/4:5!~_=!te3!~_Ph!~_$:6!~_2:6!~_Ah!#@xA!}}8i!}}G!wS$!%P?%:7!}}Gi!}}/:7!}}]i!#;=A!{+$!'+]%:8!}fE!sV$!%Qn%:9Q:!}G8:0!sw&!%Jw4!zR%3S::!|yIjO4S:;!#Jp>!sH$<O2S:=!|v::1!|v+>!|vLj!|vI!tL$?!|v&@!|v><!|v5>Q23Q::!|v=i!|vW!u/4:@!|v><!|v^i!|v%A!|v3A!|vAi!|v;!z51!#Jn7!w5$BO1S:!$_8%:C!#Jn9:=O2O2S:D!s|-!#Jn+!sj%E!{-&E!#Jn0:!'4I,O!v~8!{U2!z<$F!t]$<!#JnI!u?$G!tN&G!#JnC!sU$!+cD,Y!teF!#Jn5!sm$I!vX&I!#JnCj!#Jn@j!#Jn@j!#Jn@j!#AV@j!#6WF!uF$J!uF&J!#6WFj!#6W/J!#6W\j!#6W@:;O3S:!$Z8%:!%Lt+1Q!zP,1Q!yK,!#5}2?!#5}%!%M#&!#5N4kO4S:M!#5n%:MO!#?L::<!#5T'N!#5TKk!#5THk!#Jn&:O!#5Q=M!#5Q4NQ23Q:!%LP&:H!#5=T!tp4:O!#5==M!#5=]j!#5=$P!#5=2PO!#5=?j!#Jn_b!ug8!{wDlO4S:Q!z4&Q!{wGl!{w0Q!{w]l!#JOS!t{$RO3S:!#m8%:S!#?gC!sV%!,z?%:T!#>U<!t'$U!vr%!}#,!sx&t!sx4!#d2%:V!#JOFl!#JO&:WO!#@TGmO4S:XO3S:Y!u$=!sK$ZO2S:[!~%;U!~%+\!~%Lm!~%I!tL$]!~+&^!~+>Z!~+5\!~+$W!#@W<l!#@WV!u/4:^!~@>Z!~@^l!~@%_!~@3_!~@Al!#@WHc!w29!''P%:`!}\Gm!}\0`!}\]m!#:UA!zc$!&BH%:a!}EE!sV$b!}E&bQ:[!|~7:Y!sw&Y!#;/4]!|X&c!|XInO4S:d!#J->!sH$eO2S:f!|U;Z!|U+g!|ULn!|UI!tL$h!|U&i!|U>!&?C4:g!|U$c!|U=m!|UW!u/4:i!|U>!&?W^m!|U%j!|U3j!|UAm!|U9!z31!#J+7!w3$kO1S:!$\8%:l!#J+:fO2O2S:m!s|-!#J+,!sj$n!{+&n!#J+1!,Y-,O!v|8!{S2!z:$o!t]$e!#J+I!u?$p!tN&p!#J+C!sU$q!te,Y!teF!#J+5!sm$!&/]%:r!#J+Cn!#J+@n!#J+@n!#J+@n!#J+@n!#A3F!uF$!%Gz%:s!#6UFn!#6U/s!#6U\n!#6UAdO3S:!$WW%:t!#J+-!zP+1Q!yK,!#5{2h!#5{%u!#5{%!#5L4oO4S:!+eO&:vO!#J+;e!#5R'!',dLo!#5RHo!#J+'x!#5O=v!#5O4wQ23Q:!&Ab&:q!#5;T!tp4:x!#5;=v!#5;]n!#5;$y!#5;2yO!#5;?n!#J+\!{X>!xd$!&=;%:!&=;Gp!{X/!sx6!sF$!{l[p!#IySpO4S:{O3S:!#kx%:|!#?ZD!sV$!+g5%:}!#>H<!t'$~!vg%!|t,!sx&t!sx3;!#c;%;0!#IyFp!#Iy&;1!#@GHqO4S;2O3S;!#@J=!sK$4O2S;5!}v;!+`-%1S;6!}vLq!}vI!tL$7!}y%;8!}y=;4!}y4;6Q23Q;1!#@J<p!#@JV!u/4;8!~5=!te3!~5Pp!~5$;9!~52;9!~5Ap!#@J=!}9;q!}9Bq!}9_q!}9A!z@%:!{P&:!|zD!sV%!&=~%;;Q;5!|[7;3!sw&3!|I4!yf%3S;<!|5IrO4S;=!#IV>!sH$>O2S;?!|2:;4!|2+@!|2Lr!|2I!tL$A!|2&B!|2>>!|25@!|2$<!|2=q!|2W!u/4;B!|2>>!|2^q!|2%C!|23C!|2Aq!|27!z11!#IT7!w1$DO1S;!%Ha%;E!#IT9;?O2O2S;F!s|-!#IT+!sj%!#k2%;G!#IT0;A!#EM+O!vz8!{Q2!z8$H!t]$>!#ITI!u?$!&5y%;I!#ITC!sU$J!te,Y!teF!#IT5!sm$!#hO%;K!#ITCr!#IT@r!#IT@r!#IT@r!#IT@r!#ITF!uF$!+a{%;L!#@zFr!#6g-;L!#6S\r!#6SA=O3S;!%Ej%;!%Ej-!zP,1Q!yK,!#5y2A!#5y%N!#5y%!#5J4sO4S;O!#5j%;OO!#IT:;>!#5P'P!#5PKs!#5PHs!#IT&;Q!#5M=!&:+4;PQ23Q;!#n:&;J!#59T!tp4;Q!#59=!&9p^r!#59$R!#592RO!#59?r!#IT\!z{;s!#>dAs!#>d^t!#HwStO4S;SO3S;!'vH%;T!#>{D!sV$UO!#5O$U!#=i<!t'$V!v2%!|?,1!#Hw4!sx%!&9%%;W!#HwFt!#Hw'X!#?hHuO4S;YO3S;Z!u$=!sK$[O2S;!&8G:;V!}A+!&8GLu!}AI!tL$!&8G%;!&8G=;!&8G4;]!}D$X!#?k<t!#?kV!u/4;!&8G=;!&8G^t!}X%!&8G2;!&8GAt!#?k;!|/8u!#8@A!y6$!#jE%;!#jED!sV%!#jE%;bQ;\!{Q7;!%Mu%;!-E}4!x\%3S;!#jEIvO4S;!#jE?!sH$eO2S;!#jE:;!&1i';!#jELv!{$I!tL$!#jE%;!#jE=;!#jE4;g!{$$!#jE=u!{$W!u/4;!#jE=;!#jE^u!{$%!#jE2;!#jEAu!{$5!z/1!#Gk7!w/$kO1S;!#jA%;!#jA:;!#jA$;!#jA8!sj%!#jA%;!#jA1;!#jA?v!#Gk4!z6$o!t]$!#jAJ!u?$!#jA%;!#jAD!sU$!#jA?v!#GkF!sm$!#jA%;!#jADv!#Gk@v!#Gk@v!#Gk@v!#Gk@v!#GkF!uF$!#jA%;!#jAGv!#Gk/!#jA]v!#6QAdO3S;!#jA%;!#jA-!zP,1Q!yK,!#5w2!#jA%;!#jA<wO4S;!#jA&;!#jA<;!#jA';!#jALw!#5NHw!#Gk'!#jA=;!#jA4;wQ23Q;!#jA&;!#jAU!tp4;!#jA=;!#jA^v!#57$!#jA2;!#jAAvO!$5G^j!ug8!z/>!#;|5xO4S;zO3S;!'#D%;!'#DD!sV%!'#D%;!%F6=!t'$}!u&%!{7,1!#Fc5!sx$!+_q%;~!#FcFx!#Fc&<0!#>^HyO4S<1O3S<2!u$=!sK$3O2S<4!|9;!%=V'<5!|9Ly!|9I!tL$6!|<%<7!|<=<3!|<4<5Q23Q<0!#>a<x!#>aV!u/4<7!|P=!te3!|PPx!|P$<8!|P2<8!|PAx!#>aB!{f/!xm%!-=F%<9!{OD!sV%!-=A%<:Q<4!{07<2!sw&2!zv4!x;%3S<;!zbIzO4S<<!#FB>!sH$=O2S<>!z_:<3!z_+?!z_Lz!z_I!tL$@!z_&A!z_>=!z_5?!z_$;!z_=y!z_W!u/4<A!z_>=!z_^y!z_%B!z_3B!z_Ay!z_3!z,1!#F@7!w,$CO1S<!&2S%<D!#F@9<>O2O2S<E!s|-!#F@+!sj%F!z~&F!#F@0<@!#B9+O!vv8!{M2!z4$G!t]$=!#F@I!u?$H!tN&H!#F@C!sU$!+U{,Y!teF!#F@5!sm$!$RA%<J!#F@Cz!#F@@z!#F@@z!#F@@z!#F@@z!#F@F!uF$!#iM%<!&-0Gz!#F@-<!&-0]z!#?7@<<O3S<!#hp%<L!#6O,!zP,1Q!yK,!#5u2@!#5u%MO!#F@:{O4S<!&-B&<NO!#F@:<=!#5L'O!#5LK{!#5LH{!#F@&<P!#5I=N!#5I4OQ23Q<M!tq'I!#55T!tp4<P!#55=N!#55]z!#55$Q!#552QO!#55?zO!$1[d!#EyA{!th%!,LN%<!,LND!sj6|O4S<SO3S<!$Rf%<!$Rf=!sS$!$RfF!sx%!$Rf%<!$RfG|!#F5'!$RfI}O4S<XO3S<!$Rf=!sK$ZO2S<!$Rf:<!$Rf'<!$RfL}!|-I!tL$!$Rf%<!$Rf=<!$Rf4<\!|1$!$Rf=|!#>TV!u/4<!$Rf=<!$Rf^|!z[%!$Rf2<!$RfA|!#>T@!{4/!xk%`!zu&`Q<!$P>7<!$P>%<!$P>4!wa%3S<a!z0I~O4S<b!#E[>!sH$cO2S<d!z,;!$P>'<e!z,L~!z,I!tL$f!z,&!'h[=<c!z,5e!z,$a!z,=}!z,W!u/4<!'ho=!te3!z,P}!z,%!'ho2<!'hoA}!z,1!z'1!#EY7!w'$iO1S<!&vI%<j!#EY:dO2O2S<k!s|-!#EY,!sj$!-6T%<l!#EY1f!#AR+O!vt8!{K2!z2$m!t]$c!#EYI!u?$!#fC%<n!#EYC!sU$o!te,Y!teF!#EY5!sm$p!vX&!&s4D~!#EY@~!#EY@~!#EY@~!#EY@~!#EYF!uF$!%=A%<!&s4G~!#EY/!&s4]~!#EYAbO3S<!#h~%<r!#EY-!zP+1Q!yK,!#5s2f!#5s%!+WE&!#5D3p+01@O4S<!&sI&<tO2S<u!#5P:c!#5P'v!#5PJ!t1&!#5SE!sP&!#5S%!'iC=<t!#5S4vQ23Q<!+V}&<o!#5?S!tv8<!'i2=!tT3!#5BO~!#5B$!'i22<!'i2A~!#Ehe!sv-!#;h5!u}'3S<y!#3_%yQ<uO!#4<,!#D]7!sp9!,W>$<!$QI%<z!#DtE!s]&!zx&{!#=mGp+01!,I~$<!#f0<!sK&S<}O!#N#:!s[9A!#;}&1S<~!{]OB!{]LBO4S=0!{`%=1!{`>!&,]4<~!{`${!#>5;!u90!{wR!u84=1!{w>!&,c]!yC,=2!{z2=2!{z@!s`'!#>A5!#<I'!$VK%<!%CE4!w;%3S=3!z#LCO4S=4!#Dq=!sK+5O2S=6!#6J:!#k2'=7!ykOC!ykL!tR$8!yk&!+W}==5!yk4=7Q23Q=3!yk@B!ykZ!u84=!+X?=!tk3!ykS!~u%=!+XB2=:!ykD!,Ux/!#5O0!#E+6!w8+;O1S=!/#s%=<!#E/9=6O2O2S==!t#-!#E/+!sj%!,G#%=>!#E/0=!/'a>!v~'!{g1!zH%?!t`$5!#E2H!uE+!-};%=@!#E5B!sX+!$MY,Y!tnI!#E;4!ss+!,DS%=B!#E>B!t$1!#EA6!sH4`!sHDa!sHDb!uXJc!uX<!%?`%=C!#EPE!s[&!~X,=C!#ES[!tw:!#EV-=!|J$!#kn%=!-sU+1Q!zw,1Q!yo,!#6[2!/&i%=EO!#EV=DO4S=!+Xu&=FO!#=3:=5!#6/'G!#6/ND!#6/K!tX$!/&F%=!&ud==!,G|4=GQ23Q=E!tz'A!#5pW!ty4=!&ug==F!#5p`C!#5p$!&uj2=!&uj@!yL+O2!s$S!#E\%!#DmM!,WP$=!#m5%=!'f{4!wt%!#=RLEO!#=OBEO4S=LO!zC<!-0G'=M!zCOF!zCLFO4S=N!zC&!%A==!u59!sd$P!z]5MQ2!#=c'M!un:!vi$!#>0?E!#>0Y!ut4=!%B;=!u53!{>S!,PB$=!#l[2=Q!{>DE!#>03!xe+P!xe+R!xeOG!xeLGO4S=S!xe&T!xeS!sd$U!xe5R!xe,!yj%!xNAF!xNZ!u]4=T!xN>U!xNa!,GA$=V!xN3V!xND!,GD,!#480!#CV:!vu$WO1S=!-6X%=X!#CV9!#:\%!#pg%S=Y!t/-!#C^,!sr$ZO!#B0$Z!#C^1S!#C^AG!#C^4UO2S=[!th$U!#C^L!uM$!&uG%=\!#C^F!sX$]!#C^AG!#C^I!ss$!&,L%=^!#C^FG!#C^CG!#C^CG!#C^CG!#C^CG!#C^I!uX$_!uX&_!#C^IG!#C^/_!#C^_G!#C^@!#;c8G!|g%!%Dw%=!,II-!{6,1Q!z-,!#<{2S!#Cu%a!#Cu>HO4S=b!|?'bO!#<X;!#w{'=c!#6qNH!#6qK!,J'%2S=d!#Cr=!&114=cQ23Q=!#pw&=]!#62W!tv4=d!#62=b!#62`!xI&e!#622eO!#62BG!#Cr\!x8+!&#h&!x5OI!x5LIO4S=!#v1$!#;}R!sa$!,M,4!u0,!,Ab&!#<5,f!#<5DI!#<5YJ!ujLJO4S=!$^n$!yK=!uj9!sa$i!yea!,A6$=!$]I2=j!yeDI!#<q4!w3+i!w35h!w3EJ!w3ZK!w3LKO4S=k!w3X!sa$l!w3a!,6t$=m!w33m!w3D!,6w'Q!#8X/!#@|:!t{$nO1S=!&81%=o!#@|@l!x7%S=p!t/-!#@|,!sr$!-A<%=q!#@|1k!#@|AK!#@|4lO2S=r!th$l!#@|L!uM$!0SW%=s!#@|F!sX$t!#@|AK!#@|I!ss$!->h%=u!#@|FK!#@|CK!#@|CK!#@|CK!#@|CK!#@|I!uX$!&z&%=v!#@|IK!#@|/v!#@|_K!#@|VK!|e%!&4|%=w!#@|-!{6+1Q!z-,!#@|2k!#@|%x!#@|>LO4S=!'nl&=yO!#@|;l!#@|'z!#;mNL!#4tK!tX${!#A#%|!#A#=y!#A#4zQ23Q=!-E6&=t!#6oW!ty4=|!#A#=y!#63`!xL&}!#632}O!#63BKO!#]s^!x>+y!#:k4{!#:kDL!#:kYM!xuLM!#Fs%!#:hR!t0%!wX^!,/Z$=~!wX3~!wXDM!#:e-!tES!+zT$>0!tE2>0!tED!+zW%!#3^0!#<&:OO4S>1O1S>!tv$8Q>2!#<&?!w'9!sl$!xk$O2S>4!tI-!#<D+!t4%5O2Q12Q>5!#<D0!xb9!s}$6!#<^AO!#6C3>3O2S>7!uD$3!#<^L!t<$8!tn&8!#<^F!sX$9!#<^AO!#<^I!ss$!%KX%>:!#<^FO!#<^CO!#<^CO!#<^CO!#<^CO!#<^I!uX$;!uX&;!#<^IO!#<^->;!#<^_O!#<^VO!}?%!#{_%>!&,z+1Q!{P,1Q!z-,!#<^1>!$gU%>=!#<^>PO4S>>!|s&>>O!#<^:>!$g/'>?!#<^NP!#6gK!+~l%2S>!&<u=>!%O=4>?Q23Q>=!tw'9!#8_W!tv4>!&<d=>>!#8%`!xI&!&<g2>!&<g@!y`+O2!s$Sf0!trTPO4O!'9`2!saJQ!sa$!uACQ!#8},!t/RR!t/H!+k$5!#:+:SO4S>BO1S>!$#C%>C!#:+U!sl$D!w8%S>!$jd8!t4%!$jd%>F!#:+F!s}$G!#:+A!+f\4>DO2S>H!uD$D!#:+L!t<$!%S3%>I!#:+F!sX$J!#:+AS!#:+I!ss$!#z^%>K!#:+FS!#:+CS!#:+CS!#:+CS!#:+CS!#:+I!uX$!$i\%>L!#:+IS!#:+/L!#:+_S!#:+VS!#4a$!%Sk%>!%Sk-!{P,1Q!z-,!#:+2G!#:+%N!#:+>TO4S>!%Sn&>!%Sn<>D!#:+'P!#:+NT!#:+KT!#:+'!%St=>!%St4>PQ23Q>!%St&>J!#:+W!tv4>!%Sw=>O!#:+`!xI&!%Sz2>!%Sz@!y`+O2!s$Sf0!#8@ST!#8@GUO4O1g00o[S>S!{E-!#8E:VO4S>TO1S>UO2S>V!zz$!#xf$S>WO2S>X!xE&!#8NG!su$YO2O2S>ZO2S>[!|t-!#8Q,!t@$\O2S>]Q12Q>\Q1IO2S>^O2S>_!sZ1AO1S>`!zc:!t?$aO2S>b!u1$a!u1&cO2S>d!so,>`!#9+9!sg$eO2S>f!sg$!%D;$S>gO2S>h!tX-3Q>YO2S>i!sM$Y!sM&jO2S>!$`9-!#9K:!t6$lO2S>m!t^$!/ow$S>nO2S>o!tw1W!sg<pO2S>q!tP$p!tP&rO2S>s!sg1Y!sg<tO2S>u!sg$t!sg&vO2S>!0Wl-!#:7:!sg$xO2S>y!sg$xQ1]O2S>zO2S>{!tP1^!sg<|O2S>}!sg$!-,U$S>~O2S?0!sg1_!sg;?1O2S?2Q18Q?1!sg%?3O2S?4!sg1`!sg<5O2S?6!sg$!$Ep$S?7O2S?8!sg1a!sg<9O2S?:!sg$!'IE$S?;O2S?<!sg1b!sg<=O2S?>!sg$!%+%$S??O2S?@!wL1c!sg<!sY$B!sg$!-e<$S?CO2S?!&TG$!#<4=!+a,/?!-eECS?E!uJ1j!ta<FO2S?G!ta$!-[c$S?HO2S?I!uJ1!#<VD!+\U$?JO2S?K!sv$JQ1qO2S?LO2S?MQ11Q!#3^+1Q!}H,!sK$NO2S?O!#;o,!0g=%?PO1S?QQ!#<h;WO4S?R!#55%?RO!#<h'S?SO2S?T!t>$!s}+Y!#<n&?U!#<nNW!#<nK!+b2'?V!#<n<!tv$!#;@%S?W!v1&?UQ23Q?!#>W&>p!#<qW!ty4?V!#<q<!tW1XQ!#<tU!xg&YO3S?Z!u@$!#;i&?!+-U&S?[!zK,!#;H8!zK$\O2S?]!yS$\!zK&^O2S?_O2S?`O2S?aO2S?bO2S?cO2S?dO2S?eO2S?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?!tf$!z:$rO2S?sO2S?tO2S?uO2S?vO2Q>SQ>VQ>Wg0106S?!$f`$!tr$x!u[$3Q1!~q$y!|4'\!#E;$1!-8u$!vt'z!s/'{!sN'!s\$|g010^S?}g011:S?!+Yc$\f1O3pB0000i212HapB0121S@0Q?|Q?}!si'!t-+pB1!sF$1Q!to&pO2S@2Q!td,p!td,q!td+@!xc'@4!t#&!tO&p!tO,!tI'5!tI1q!tI36!tI'@O2S@7!tI-@!tI,A!tI,8!s/'9!tI1@!tI5:!tI1A!tI3;f1g011^S@<g0128g012^!w&'O2Q?yeS@=O1S@>Q@8f4Q!s3%?Q@3f7!s3&@Q?zp-0Q1fg013?S@Ag013_S@BO1Q28Q@BO1g01=oS@CQ1ff1O2S@Dg014iS@E!|%$g01>MS@Fg015kS@G!s;'6VS@Hg0175S@IQ@Ig017US@Jg01?1S@KQ!sQ&Q@HQ!sG$Q!sB$5GS@L!sB:85S@M!tz%8`S@N!~p$3O2S@Og019CS@Pg01?US@Q!sA$<O2S@RO4g019jS@SO7S@Tg01@8S@U!t27f3O6S@VO7S@Wg01@\S@XQ@IO1Q@TO8g01:J!s],JO2S@Yg01:lf0f2Q@<Q1hg01;^S@Z!#4f%hg01<>f0f2O2Q@ZO3dg01<j!u/%f1O3O4S@[i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y?$5i264__p!s4%6S@\!x>%!#:_'f0O2!w~%]!s7&!s3$^!yc-5!s+$6S@_!#I\%!#HJ:`O4S@`O1S@!#F4$Q@ap+01\O3i277__arith!ts$7i287__sat31!s7$8i29!s7%29!s7$9i2:!s7&7!s7$:i2;!s7&6!s7$;!s='<!s=&8!s7$<!se'=!t/&0!s7$=!t5%Q?xQ?{Q@0Q@1Q@2Q@4Q@5Q@6Q@7Q@9Q@:Q@;Q!{x$Q!{q$Q!{j-Q@AQ!{`/Q@DQ!{L&Q@F!yG7Q!{-9Q@VQ!{+9Q!{#$Q@Rg01CcS@bg01BbS@c!s<$!{8%=O2S@dg01CES@eQ1?O1O3S@fO4Q!{&%gO7S@hQ!zZ+gO8Q@YQ@[!yW%!yK%!yB%!y:%!y2'i!y2+f1!1S&%AO2O2S@jQ18f1!#3l2!y/+kf0!#46%@a!xe/!xZ%!w@%!w]%!wz%!x-/!w{/!wp/O4Q>SQ>[Q?vQ>SQ2>Q>Z!x+Y!w~3g014KS@l!wD&!x0'!wW@OQ@PQ@O!w&&!vm;Q2>f0!uk_!uWZ1f!#5M$DJQ@Bg01M\g01GgS@m!s>%HoS@nO2S@og01Djg01EVS@p!sC%NH!s-%O1!yu'Q@oO3Q!sF$Q!si+PS@qQ!s%&nO1O1S@rO1O2!sH%Q@rO2O3O3g01INO2O2!w<'O3!w>-A>S@s!sU$!wD%f1Q!s6&!s+%CQ1ff!z0$tf2!sK'O4!s2/O4!}'[!xOF!#8g$>Q1PO1O2S@u!x_+!sc@uQ@Pg01A\!s4$dQ@RO3S@v!sc&O7!}B,!tRF!s]+!}lBi2>4__x2!s4$>!xr%Q11Q@^Q12f!0{-%f0!#Z>$!#>e&!s:$!uQ$w!~%6>f0Q1BQ@`O1!#Jr9`O4S@xp+01X!~=cS@y!~@$_Q?u!s/$]Q>^!#7F_!#7I6!yn%tf1!yX,S@z!yYvg01B?S@{!t>$RO2!yf-!1qe%2S@|!#7K'}Q!#?J94O6S@~!yJ/}!#7fG>!#7l$!v%,!#=x%Hf0O1f1O2f!xu'Hf1O1f2!xn7!#7w$!#7t%J!xw$SA0Q1IO2Q!s-$p!#`G$!xh_!xQt!x<\~!#<tB!x2$!wz+A1!w\-A1!w\[f2Q12f0f!$1E%2f!wRG!#bI%A0O2Q1IQA0!wOf!#<P%dQ?t!s/$bQ>c!#AV~!#AVM!w]@!|q%f!|q&R!we+2Q@V!wh/2!#A-IA3!#G:/>`!#G:&!s4&1!#A'7A4!#G4%M!#5~:A!#_s$QA5p+01P!#6-`!#A1ZiQ!#B|&>`QA5!t]k!yR&hQ?s!s/$fQ>g!tqZA3Q!vj+O!vj<!+x_$QA6p+01L!vj~!vjL6!t]k!vj&kQ?r!s/$iQ>j!tq[\Q!#Nd&@x!#NB%xp+01H!tqaSA7!vSe13Q@x!t`/SA8!tc_!vV&oQ?q!s/$mQ>n!#4n~!#4nj!#O,$R!#4n39!#4n19!#4nH!#U#0R!#4k-1R!#4k8!wV&S!||<!18D$QA:p+01D!||~!||<!#Sy~!#Sy8!wT$!wb%VO2!w\+;!wY/;!wYRf1Q12f0!$0A'2f!-wD$!wY<RQA:!w?k!|-&sQ?p!s/$qQ>r!#7JeW!yL<!%<W$QA<p+01@!#7J~!#7JJ<!t]k!vj&wQ?o!s/$uQ>v!vjfY!vj<!#vE$QA=f{!vg~!vgL=!tZh!vd&{Q?n!s/$yQ>z!#;0d!#}s8!vd$!-'F$QA>fw!#4s~!#4s~!#4sRbQ!#ad%dQ@eQ1UO1O3!#4{'?!#4{-?!#GFJ@!#aN4!$:@%8f1!#q#2!#GF'A!#>4'A>!wJh!yT%?0Q?m!yT$}Q>~!}:f^!yT<B!}:&Bfs!}:~!}:LB!tZh!vd&4Q?l!s/$2Q?3!vdf_!vd<!$G]$QACfo!vd~!vdLC!tZh!vd&8Q?k!s/$6Q?7!vdf`!vd<!$H}$QADfk!vd~!vdLD!tZh!vd&<Q?j!s/$:Q?;!vdfa!vd<!&zL$QAEfg!vd~!vdLE!tZh!vd&@Q?i!s/$>Q??!vdfb!vd<!$4}$QAFfc!vd~!vdLF!tZh!vd&DQ?h!s/$BQ?C!#@&ec!vd<!+Yt$QAGf_!vd~!vd=A@Q!#=:-G!tZh!vd&EQ?gfQ!s1$IQ?f!s/$GQ?H!zUfj!vo<H!zU&HfW!zU~!zULH!tZh!vo&MQ?e!s/$KQ?L!zUf!$?\D!+s`$AIQ1qO2QAIfS!#Gh~!#Gh~!#Ghao!#Gh/J!#Gh-J!#UeU8f!'Ec+8f1!$C'$AK!#Uh;3QAI!wGh!$&/+dQ!#vy$?TQ?c!s/$OQ?S!sD$iQ?NQ!#`{Z!ws]h!vr[@jQ!vZ7Q!#b8c?Q!uz~!uz8W!#~dIR!#~dO!vL1]!#\q$!#~;76!~y&!#~67aO4SA!0rE$QALp+01I!zLa!$?s$!#54%WQ?bf=!s1$XQ?af9!s1$ZQ?`f5!s1$[Q?_f1!s1$]Q?^!#9=d!$GQ8`O4SA!0,/$QAMf:!#9=~!#9=JM!tZhO4!s$UQ11Q!$^+$!$Pl$!$\v%LQ>!2@Y+>!+Sn%!$[9$!$ZV%LQ>p!sH,!%=[%!$X_%LQ>|!sB+?!2`q+?5!s1,!%$U+?=!s1%!$Tv$!$T&%LQ?F!s=&!$RZ,!$QE$!$OX$!$N,$!$MJ$?[!sX$\!$btVei2?3Hag!|S$?i2@3H!|`&@f1f0O2n20!$O\$1012!s/$00i2A1H!sK$Ai2B3H!}@&B!sX=!sS'C3H23!s3$C!sS'11!sS;D3H2!$1r$D!t$+!sS<E3H2!$CI$E!t$EF3H2!s3%F!t$EG3H19!s3$G!sSEH3H18!s3$H!sSEI3H17!s3$I!sSEJ3H16!s3$J!sSEK3H1!x5%K!sSEL3H1!x0%L!sSEM3H1!x0%M!sSEN3H1!x0%N!sSEO3H1!x0%O!sSEP3H1!s3%P!sSEQ2H!x/%Q!sRER2H!x-%R!sRES2H!x,%S!sRET2H!x+%T!sREU2H!x'%U!sREV2H!x&%V!sREW2H!x%%W!sREX2H!x$%X!sREY2H!x#%Y!sR=Q1!$aI-!$M66g01OZSAN!s>3Q13g01Q0SAO!sA9RESAP!sA5Ff1O5O5O5SAQO4SARO1SA!+1&%AS!$I/%!te1BQ!sL%!&]8%A!&]8<Q!sz%UO2SAV!so2!$o[+!st%W!st&W!%%-B!s{&!3+F'!$+\5!sI$!sF&!u,'A!-[?%A!%kcI!t5&!2]$%AY!%$}B!sV&Z!te,Y!teG!#ns4!so&!,c{%A[!%$wB!s|/!%$u6!sF2`!sFBa!sFBb!uLHc!uL:!$`N%A\!%$kE!sY$!$g3+A\!%$i[!tq8!#RY@!t~&]O3SA!%p-%A!+vTD!sV%!+vT%A_Q!{\1!sY+t!sY4!%lW%A`!%%T3AX!$km$A!&^THQ!~y8Q!~t8Q!~o7zf2!~o'bO!&'$>QAbO4SAcO!%&h:A!%mL'A!+wTK!s{$!uw%!$lv?!sN$!$lt$Ae!$lt<A!&_A4AdQ23QA!%mH&AZ!$lqS!tr6Ae!$lo<A!&_-]!zw%3SAf!%&`1AfO!%%$>!{W&O2!s$SeQ!3C-4!ss$ei2Z3HokpB012Zi2[1!#G4$[o").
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "##1up%1p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g01SZ!s=-2g001CS11g0060Q11O1g01Tmf4f3!sC$6Pg00AkS12g00=4f2O2Q12f2g00^cS13!sr,g00`5S14!tI3f4O4O3O2O2g01VBS15f6g01W\!sO43g01Y3!sf5f5O5S16O5S17g01ZE!sI42Q17O5g01[Yf6Q16f3Q15f6f5Q16f1g011^S18Q!u]$JFS19g00>eS1:!sp45O4O1O2Q!sT'[AS1;!sL8!sJ,YnS1<!sJBG=S1=!sJ?Q!vj/Q!ve65O4S1>O3!sW$g01]2S1?g01^GS1@!sa/!sJ'!tG%OOS1A!tkBN<S1B!sJ9O<f0O5!tq'9Q!vQ5Q17!vR/Q!vM5!sH%!sF+<!sFB=!sFB!vFA!sS$S1C!u{+?Q!v=1!s@,1Q!v85!t:2B!sF:O<i202HkpB0120i211H!s1$1i222bs!s2$2i231!sH%3i241z!s1$4i252gh!s2$5i261g!s1$6o").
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "#1X&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2g0000p,3ptrp,2DSp,2ISO3g001CS10g001aS11!sH3f1O4g00@5S12f1O1g01_YS13g006PS14g00AkS15g00=4S16g00=RS17g00>eS18!sv43O4S19O1S1:O2g00BGS1;Q1:g00BcS1<g00C@S1=g00C^S1>g00DCS1?O1O1S1@Q!s@$DhS1AQ!s%,!sD$!sH%BO1O2S1CO2O2S1DQ14!s%$5Q!tj$EMS1EQ!tN%FO2!s>$Fg00F`S1GQ1@g00G=S1H!u,9IO2S1J!t$%K!t$+g00HPS1Lg00HmS1MO1g00JFS1N!t7&O!t7&OQ1M!sc%P!s`$2g00KXS1Q!t<9RO1S1S!sP+LkS1T!sP7O1S1U!u^/Q1IO2Q1;Q1IQ!v#'V!sG-=Q1>!s%'!vX&S1WO1S1Xg00N<S1Y!t`9Z!u?&Z!sj1!s%5AQ1BO1S1[!w^'!s$/S1\!tb%]!uR+OOS1^!uR;_!sM+PdS1`!sM;a!xY2R6S1b!u>9c!v=&cQ1<Q!yj$Q!ty$2S1d!ti%e!tB+SJS1f!tB;g!sM+T\S1h!sM;i!sM+UoS1j!sM;k!sM+WCS1l!sM;m!sM+XZS1n!sM;o!v-2YnS1p!v-9q!v-&qQ!uv'rQ!~9$6kS1sQ!~|$[AS1t!se7g00\TS1u!sM%]4S1v!sp$6O2!zJ$=!y{$n010!s#$20000O3S1w!u=+]QS1x!u=;y!u=2^cS1z!sM,g00`5S1{!uO9|O3S1}!uT&}!x\-!ze%W!zM%~O1S20O2S21!ut$22!tB2aHS23!t&,Q!s~$24!{t%24Q!~r&25!s^'!sa,b[S26!sa47!ta%27Q!tA%g00cnS28Q!w4$Q1Rg00dGS29O3O1!t3$!sj0!ud54O4S2:O3S2;Q1G!u\$H!sK9<O2S2=O2pB100!uk$>Q14Q!tJ,IQ16!tE%!xh&e[S2?!s1%flS2@!s~%g00h?S2A!t47O2O2!tU$u!sx$vQ!#595!t[$BQ29O2S2C!y='Q1@!y@1Q2<O2O3!t|%S2D!zV%iPS2E!xa7!u;&!t~$Q!ty-jdS2F!tyE2C!y7'!zq4!tW&S2G!tZ%!tW%l6S2H!u[$0!xd$;Q16f0!xL$f0!#5|0~!#5X'2O2i201cpB0120S2Ig00lWS2J!t}+60S2KQ10O1g00m4S2L!|,83S2MO3S2N!tJ&!um&MO2Q!{6%O!|o%nGS2P!|o9O2!s$Q!t8$!#<D$!#;H$!#:i$!#:E$!#9|$!#9a$!#8'$!#7b$!#7A$!#6R$!#61$!#5h$!#5G$!#4~$!#4]$r!s+$!~y%!~X$!}B%!|h%!zh&!tL$!xm5g01`6S2!z$52f3O5S2RO4S2SQ!x--Q!vW%!vD$f2!v&UO2Q!#?G0Q1EQ!#A%5!{Q$TO1S2U!#39%UQ2=O!vl'!sc%LQ1MO1Q1NQ!sQ%V!sQ&V!#>s%!sN$2Q2BO1!s1&!#>L54O4!sE&!t`'2<!#3q%<!#>I%!sD-XQ!#>#5!t{$W!tK&WQ!#=B$!t@'^!t@>2Q!#=25!t_5!#=&5!tA$X!tv&X!#9z%!sz'f!tAAh!sEAj!sEAl!sEAn!uFGp!uF9Y!uF&Y!uF/!#6`$t!sX7!#6'+2Y!#<'B!tn'x!tnG!#;s,Q!#8q$Z!ti&Z!#9t%!sV0!#;//!sV%[!x|&[!zt2!sY+;!sw&;!sw'!#9D'!#80$!#:cI5O4S2\O3S2]!#:c<!sK$^O2S2_!#:c+Q!#:`-2<!#:`/!#8[1Q!#:Q55!#:QH!tI$`!#:Q%a!#:Q=^!#:Q+Q!#4Z7!x_%!tl8F!tlE2a!#:D=!tJ3H!sX$IQ!#9T&Q!#9O%Q!#9J54!#9J$b!yx&!#9G'b!#9G%Q12Q!#9?54!#9?X3!z`'7!#636!w3$cO1S2dO2S2e!t]$dQ1CO2S2f!z>&2eQ2f!{#21EQ!s^%g!zu&gQ2_O!#6k;!sQ$h!sQ&h!#6k1`!#6k>5!#6k4^!{o&^!#6kI!u[$i!tK&i!#6kC5!#6k@5!#6kF!tA$j!tv&j!#6kC5!#6k@5!#6k@5!#6k@5!#6k@5!#6kF!uF$k!uF&k!#6kF5!#6k/k!#6k\5!#6kA\O3S2l!ti&l!#6kD!sV$m!x|&m!zt2!sY+]!sw&]!#6k4`!#6kM6O4O3!#6e<6O4S2nO2!#6b:^!#6bR6!#6bH6O4!#6_%o!#6_=n!#6_BQ!#D654f5O5!#6vM!u$42o!#6v=n!#6v]5!#6v$p!#6v2p!#6v+f4!#EvW!#66$!#6`86!z}%CO!#72$!#6>,!sS67O4S2qO1S2r!z_&r!yS=!sS$sO2S2tO2O2S2u!{%-!#6z,!sv$v!sv&v!#^\&2!#Up%!y57!t$$xO1S2y!sK'T!sK7O1S2z!|F1s!|F&s!#^R&2{!sG-!#7E7!t<$|!tn&|!#7E%S2}!tI'^!tI;~!sH'`!sH:30!tk0!#7N57O4S31!u&%31!#Z7&3!#7Q=!t$&!#4_'h!sH;4!sH'j!sH;5!sH'l!sH;6!sH'n!sH;7!uX1p!uX98!uX&8!uX+9!s[$!#7c:7!#7c-38!#\UC3:!tw'x!tw;;!tw1!#7i-!#665!u+$<O3S3=!u1&=!#7/%S3>!sp0!#8'/!sY%?!yb%3?Q!|$&3@!sY'!s\+6!s\4A!t7&A!#8@4x!#8@M8O4S3BO3S3C!}q=!sK$DO2S3E!#[j,3FQ!#8L/s!#8LR8!#8LH!tL$G!#8O$3H!#8O<3D!#[[,3IQ!#H387!#8;M!to43H!#8;<!tM%S3J!#8>Y7O4O3S3KO3S3L!xi$!#8A&3K!#ZZ&3MQ!#H<8!zt$O2!s$O!{G17!#6w$3N!ym&N!#F',!#7P$!#7$$!#6a$!#6E$!#6&$!#5P$!#54$!#4p$!#4>$!#3z$!#3^$!#3B$!~~%!~b%!~0%!}?%!|{%!|7%!{b%!yq%!x2;!#=^66f7O5O4Q!wE/!ve%!vR$f6!#;pX!#:B8!#;Q58!#3=$!#r4%3O!#JR03GO!#JR=8!#Da33D!wM&D!#JRI!|2$P!tK&P!#JRC8O!#JR?!t_5!#:&5!tA$Q!tv&Q!#JRC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9R!uF&R!#JRF8!#9m/R!#JR\!tn6!#9g-!#7F$S!ti&S!#JRC!sV%T!x|&TQ3E!sV/!yz+C!sw&C!#983!#6l$!#98I9O4S3UO3S3V!#98<!sK$WO2S3X!#J[93D!#95R9!#95H!tI$Y!#95%Z!#95=W!#Z?C8!#92M!tl43Z!#92=W!#JG]8!#9/$[!#JG13[!#Z?@8!#9%V!#Z='!#J-7!w1$\O1S3]O2S3^!z>$]Q3XO2S3_!{G17Q!sP%`!zD&`!#5@03^Q3_!{K0!#6}+!s_%a!{F&a!#6i1Y!#6i>9!#6i4W!tO&W!#6iI!u[$b!tK&b!#6iC9!#6i@9!#6iF!tA$!$$-%3c!#6iC9!#6i@9!#6i@9!#6i@9!#6i@9!#6iF!uF$d!uF&d!#6iF9!#6i/d!#6i\9!#6iAUO3S3e!ti&e!#6iD!sV$f!x|&f!{Q$O!#6i4V!sw&V!#6i4Y!#6iM:!#Z=@:O4S3gO2S3h!#6c:W!#6cR:!#6cH:!#Z@&3i!#6`=g!#Z@V8f9!#Z@O!u$43i!#6w=g!#6w]9!#6w$j!#6w2j!#Z@,8!#ENW!#69$!#6c8:!{$$3hO!#Z@-!#Er?;O4S3kO1S3l!zg&l!#YM&3!$2V%!xB7!s]$nO1S3o!sK'T!sK7O1S3p!|a1H!ss9!$2q%3q!#Yd&3r!s^-!#6l7!s^$s!u,&s!#Yd&3t!t`'^!t`;u!sH'`!sH;v!u&1b!tJ9w!u&&w!#W2'x!t$'f!t$;!#\u'h!sH;z!sH'j!sH;{!sH'l!sH;|!sH'n!sH;}!uX1p!uX9~!uX&~!uX'4!#\v$!#72:;!#72/~!#YdC4!#8}'x!tw:4!#6`0!#YdB;O4S43O3S44!u1%44!#Yd&45!sp0!#7R/!sY%!t{$5Q46!#6F%3qO2S47!sd%8!sd'!sg+6!sg49!tB&9!#7r4n!#7rM<O4S4:O3S4!$6[=!sK$<O2S4!$6[-4!$6[03q!#7{R<!#7{H!tL$?!#7~$4@!#7~<4!$6L-4AQ!#Gc8;!#7jM!to44@!#7j<!tM%S4B!#7mY;O4O3S4CO3S4!$10$!#7p&4C!#Yo&4EQ!#Gl8!{#$O2!s$M!{P17Q3kO1S4F!yk&F!#E[46Q1E!sL&G!zz&GQ!zo%Q14Q!#7h$!#7I$!#7,$!#6S$!#5y$!#5]$!#5A$!#4g$!#4K$!#4/$!#3k$!#3O$!#33$!~Y%!}h%!}L%!|`%!|$%!z7%!xP;!#=S6:f;O5O4Q!wc/!w'%!vp$f:!#;eX!#:T&4?O!#Ic=<!#Cr34!$4g%4!$4gJ!{i$H!w=&H!#IcC<O!#Ic?!t_5!#9l5!tA$!$N&%4I!#IcC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9J!uF&J!#IcF<!#9W-4J!#Ic\!tn6!#9Q-!#6}$K!ti&K!#IcC!sV%L!x|&LQ4!$4g74!$4g%4!$4g4!#6K$!#8oI=O4S4MO3S4N!#8o<!sK$OO2S4P!#Ii94!$4gS=!#8lH!tI$Q!#8l%R!#8l=O!#YNC<!#8iM!tl44R!#8i=O!#IU]<!#8f$S!#IU14S!#YN@<!#8`T!#YL$!#I:?!w4$TO1S4UO2S4V!zA$UQ1MO2S4W!{J17Q!sP%!$A4%4X!#9K9!sL%Y!{6&YQ4P!sL-4VQ4W!s4&2Q4Q!#6g>=!#6g4O!tJ&O!#6gI!uV$!$[Q%4Z!#6gC=!#6g@=!#6gF!tA$[!tv&[!#6gC=!#6g@=!#6g@=!#6g@=!#6g@=!#6gF!uF$\!uF&\!#6gF=!#6g/\!#6g\=!#6gAMO3S4!$3j%4]!#6gD!sV$^!x|&^!zW1!sY+4!#tZ%4N!#6g4Q!#6gM>!#YL@>O4S4_O!$4c:4O!#6^R>!#6^H>!#YI&4`!#6[=_!#YIV<f=!#YIO!u$44`!#6r=_!#6r]=!#6r$a!#6r2a!#YI,<!#DbW!#61$!#6[8>!z}%MO!#72$!#X\7?O4S4bO1S4c!{n'T!sK7O1S4d!{q1H!ss9!#bD%4e!#X\&4f!s^-!#5|7!s^$!$EY%4g!#X\&4h!t`'^!t`;!$gS%!#6&6!sH&j!u&1b!tJ9!$AJ%4!$AJ&S4l!t$'f!t$;!#\Q'h!sH;n!sH'j!sH;!#\p'l!sH;p!sH'n!sH;q!uX1p!uX9r!uX&r!uX+s!s[$!#6B:?!#6B/r!#X\D!#]Q'x!tw;u!tw1!#X\A!u+$vO3S4!#]A%4w!#X\'x!sp0!#6b0!sY$y!yb&y!#5V%4eO2S4z!sd%!$:i'!sg+6!sg4|!tB&|!#7&4b!#7&M@O4S4}O3S4~!#70<@O4S50O2S51!#X\,5!#761e!#76R@!#76H!tL$3!#79$54!#79<50!#X\,5!$bB$E!yM9!#6}I!to454!#6}<!tM%S56!#7$Y?O4O3S57O3S5!#^M$!#7'&57!#X\&59Q!#Fz8!{#$O2!s$K!{N1!$D~7?O4S5:O1S5!#Mm%5;!#FL9!sL%<!{7%5<Q!{+%!sL-!#H-+!sQ%=!sQ&=!#y7,!#8'$!#7g$!#75$!#6[$!#6?$!#5{$!#5I$!#5,$!#4i$!#4M$!#41$!#3m$!#3;$!~J%!~-%!}B%!|b%!zq%!y2;!#=H6>f?O5O4Q!xE/!we%!wR$f>!#;ZX!#:i=@!#CY35!$nA$Q50!#IJI!|@$>!w+&>!#IJC@O!#IJ?!t_5!#:C5!tA$?!tv&?!#IJC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9@!uF&@!#IJF@!#:--5@!#IJ\!tn6!#IJ/}O3S5!$Dt%5A!#IJD!sV$B!x|&BQ5!sV0!sY'4!#nK%4~!#9F3!#6z$!#9FIAO4S5CO3S5D!#9F<!sK$EO2S5F!#IS950!#9CRA!#9CH!tI$!$Ej%5!$Ej=5E!#Y3C@!#9@M!tl45!$Eg=!tJ4!#9=N@!#9=$I!#I?15I!#Y3@@!#97R3!#4m9AO4O1S5J!yt05E!zm&E!#HA&5!%60+!#4s9!wp$!#a&%5L!#HA&5M!|G'^!tI;N!sH'`!sH;O!tk0!#4|5!tJ$P!u&&P!#Eg&5Q!t$'f!t$;R!sH'h!sH;!%7i%!#5,6!sH&T!sH'l!sH;U!sH'n!sH;V!uX1p!uX9!$6@%5W!uX+X!s[$!#59:A!#59/W!#HAC5Y!tw'x!tw;Z!tw1!#5?-!#3M$!#[n%5[!#H&&5\!sY0!#5B/!sY%]!yK&]Q5F!sY%^!sY'!zO+!$Hv%5D!#5E4!$AzNBO4S5_O3S5`!#5E<!sK$aO2S5b!#Ge-cQ!#5H/E!#5HRB!#5HH!tL$d!#5H%e!#5H=a!#Ge-fQ!#5K8A!#5KM!to45e!#5K=!tM$S5g!#5NYA!#5N$hO3S5!#S{$!#5Q'h!#Ge'j!#5T9A!#5TN!zp1!#Gc7!|l$kO1S5!$mG%5l!#Gc:!sL$!$m=%5m!zp&!sL-!#Gc,!sQ$n!sQ&n!$At05!$Q_%!#6w$!#6\$!#6&$!#5f$!#5J$!#4p$!#4T$!#48$!#3t$!#3X$!#3<$!~b%!}q%!}U%!}$%!|S%!zt%!y5;!#Gh6@fA!#Gh$!xH-!wh%!wU$f@!#GhW!#9W2a!w-&a!#GII!{|$o!vj&o!#GICBO!#GI?BO!#GIE!tA$p!tv&p!#GIC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$8h%5q!#GIFB!#96/q!#GI\!tn6!#90/_O3S5!#\?%5r!#GIC!sV%!$:K%5sQ5b!sV/!yz+!$L`%5`!#9&4d!#9&MCO4S5tO3S5u!#9&<!sK$vO2S5w!#GI:a!#9#RC!#9#H!tI$x!#9#%y!#9#=v!#GICB!#8|M!tl45y!#8|=v!#GI]B!#8y$z!#GI2z!#GI@B!#8sP!$w',5v!yP&v!#F}'!$t\C!wL$!$t\%5!$t\'5!$t\=C!#B0$!$t\=!sH%60!|H1b!tJ86!$t\%6!$t\'6!#4[=!t$&!$t\=!sH&4!sH'j!sH;!$t\=!sH&!$t\=!sH&!$t\C!uX$!$t\%6!$t\'6!$t\@C!#4m-6!$t\D6!$t\=!tw&!$t\=5tO3S6!$5N%6<!#F}&6=!sY0!#4v0!sY$!#[?%6>Q5w!sY%?!sY'!zO+u!zO&u!#4y4!$t3NDO4S6@O3S6A!#4y<!sK$BO2S6C!#F},6!%I/$!tE+v!#4|RD!#4|H!tL$E!#4|$6F!#4|<6B!#F},6GQ!#5#8C!#5#M!to46F!#5#<!tM%S6H!#5&YCO4O3S6IO3S6!#AQ$!#5,&6!#UP&S6K!#509C!#50L!zn1!#F{7!|j$LO1S6M!z{&M!#F{9!sL%N!zn&N!zn&!sL-!#F{+!sQ%!$q\%6!$q\15x!#@[+T!uT9Q14Q!#6s$!#6A$!#5}$!#5a$!#5/$!#4k$!#4O$!#43$!#3o$!#3S$!~y%!~0%!}l%!}?%!|j%!{3%!yL;!#G<6BfCO5O4Q!x_/!x#%!wl$fB!#G<X!#9MC!{u$!$sv%6!$svDDO!#Fv?DO!#FvE!tA$!$sv%6!$svD!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$sv%6!$svGD!#9//!$sv]!tn6!#9%-!#71$!$sv%6!$svD!sV%!$sv%6TQ6!}\0!sY'6!#h:%6!%-04!#6W$!#8{IEO4S6UO3S6!$sv=!sK$WO2S6!$sv:6B!#8xRE!#8xH!tI$!$sv%6!$sv=6!$svDD!#8uM!tl46!$sv=6!$sv^D!#8r$!$sv26!$svAD!#8lN!$sn&!x2%\!yN$!$qW$S6]!zx1!#937!wK$^O1S6_!z4&_!#93:!sL$`!z{&`Q6XO!#93;!sQ$!$s~%6!$s~16!$s~?E!}$-6\Q6]!t10!#6a7!u9$!$sn%6!$snDE!#6a@E!#6aF!tA$!$sn%6!$snDE!#6a@E!#6a@E!#6a@E!#6a@E!#6aF!uF$!$sn%6!$snGE!#6a/!$sn]E!#6aAUO3S6!$8P%6!$snD!sV%!$sn%6f!zd2!#6a'!$sn%6!$sn46!$snNF!$AH@FO4S6gO!$AH:6!$skSF!#6XHF!$AH&6h!#6U=!$skWDfE!$AHO!u$46h!#6l=!$sk^E!#6l$i!#6l2i!$AH,D!#ClW!#6U%gQ1!%Nl0!#4<7GO4S6j!z>&j!#VF&6!&#D%!#4?6GO4O1S6!$>^'`!sH;m!|51b!tJ9n!{A&n!#Sl'!$>R'f!t$;!$>R'h!sH;q!sH'j!sH;r!sH'l!sH;s!sH'n!sH;t!uX1p!uX9!#SS%6u!uX+!$tP$!#4Z:G!#4Z/u!#VFD!%Ra'x!tw;!$>n0!$?`B!u+$yO3S6z!u1&z!#V]'!#J`-!#4z2!sY$!#]&%6|!#3n<!t-$}O2S6~!s{$7!#\`'!s~+6!s~37!#\^%71!#5Y3!#3X5GO4S72!#5pMHO4S73O3S74!u-=!sK$5O2S76!#WP,77Q!#5|/}!#5|RH!#5|H!tL$8!#6#$79!#6#<75!#WP,7:Q!#EY8G!#5kM!to479!#5k<!tM%S7;!#5nYGO4O3S7<O3S7!#]b$!#5q&7<!#WP&7>Q!#Eb8!{U$O!#5{F!{v0!#EA7!yZ$?O1S7!$7N%7@!#EA9!sL%A!{_%7AQ!{=%!sL-!#EA+!sQ%!$6+%7B!#EA072O!#EA=G!#?`36!&3s%6}!tg-!#7a$!#7E$!#7%$!#6O$!#63$!#5o$!#5S$!#57$!#4s$!#4A$!#3P$!#34$!~H%!}Q%!{I%!yb;!#<f6FfGO5O4Q!xu/!x=%!x&$fF!#:xX!#:5=HO!#GN?HO!#GNE!|q$!%F}%7C!#GNC!tA0h!sEAj!sEAl!sEAn!uFGp!uF9!$-I%7D!#GNFH!#9r-7D!#GN\!tn6!#9l-!#6j$!$7]%7E!#GNC!sV%!&Gk%7FQ76!sV/!sY'7!%+f%74!#8s3!#68$!#8\IIO4S7GO3S7H!#8\<!sK$IO2S7J!#GW975!#8YRI!#8YH!tI$K!#8Y%L!#8Y=I!#W1CH!#8VM!tl47L!#8V=I!#GC]H!#8S$M!#GC17M!#W1@H!#8ML!#W/$!#G97!v|$NO2S7O!z+$NQ1\O2S7P!{51!#9'7!sb$QO1S7!#a8%7R!#9':!sL$S!{8&SQ7JO!#9';!sQ$!#_n%7T!#9'1K!#9'>I!}=47!%#i%7I!tg17OQ7P!s|+!#6_5I!#6_@I!#6_F!v=$U!tO&U!#6_CI!#6_@I!#6_@I!#6_@I!#6_@I!#6_F!uF$!#TK%7V!#6_FI!#6_/V!#6_\I!#6_AGO3S7!$B`%7W!#6_D!sV$X!yz&X!zM2!yS+H!sw&H!#6_4K!#6_MJ!#W/@JO4S7YO!#W/:7I!#6VRJ!#6VHJ!#W/&7!#f^=!tg$!#W/SHfI!#W/O!u$47!#fu=!ta4!#6jNI!#6j$!#fu27!#fu,fH!#C5W!#6>$!#6`5JO4Q1\O!$OM'!#3s4KO4O1S7\!{f'`!sH;!#g[1b!sN7S7!&6%%7^!#T1&7!&[-%!#3|6!t$&`!sH'h!sH;a!sH'j!sH;b!sH'l!sH;!$`8'n!sH;!$s{1p!uX9!#bQ%7e!uX+!$s{$!#46:K!#46/e!#VcC7!&\l%!#496!tw&h!tw1!#VcA!u+$iO3S7!&8n%7j!#Vc&7k!sp0!#4V0!sY$!%Qf%7l!#3J<!t-$mO2S7n!s{%!&]9'!s~+6!s~4!$Au%7p!#VcF!t0$q!#5LMLO4S7rO3S7s!u-=!sK$tO2S7u!#Vc-vQ!#5X/m!#5XRL!#5XH!tL$w!#5[%x!#5[=t!#Vc-!%xJ$E!y{9!#5GI!to47x!#5G=!tM$S7z!#5JYK!#5J${O3S7!%S5$!#5M'{!#Vc'}Q!#E<8!{U$O!#5UD!{t0!#D\7!yX$~O1S8!$kI%80!#D\:!sL$1!{]%81Q!{;%!sL-!#D\,!sQ$2!sQ&2!#D\1qO!#D\=K!#?:37m!{x&m!$LgIKO4S83!tK&3!#u4,!#7r$!#7V$!#6|$!#6`$!#6D$!#6$$!#5d$!#5H$!#4n$!#3}$!#3a$!~u%!}~%!{v%!z7;!#<o6JfK!#W8$!yJ-!xj%!xW$fJ!#;%X!#:@=LO!#G8ELO4S8!#Qm%84!#G8CLO!#G8?!sE0j!sEAl!sEAn!uFGp!uF95!uF&5!#G8FL!#:$-85!#G8\!tn6!#G8/rO3S86!ti&6!#G8D!sV$7!{1&7Q7u!sV/!|/+!&>$%7s!#G84w!#8jMMO4S88O3S89!#8j<!sK$:O2S8;!#GA:t!#8gRM!#8gH!tI$<!#8g$8=!#8g<8:!#VqCL!#8dM!tl48=!#8d<!tJ4!#8aNLO4O3S8>!#G,18>!#Vq@L!#8[J3!#3+9MO4O1S8?!zw1b!wG9!#hX%8!$y$&S8A!{v'f!t$;B!sH'h!sH;C!sH'j!sH;D!sH'l!sH;E!sH'n!sH;F!uX1p!uX9G!uX&G!uX+H!s[$!#3D:M!#3D/G!#FFC8I!tw'x!tw;!$a10!#3J/!}X%!%Up%8!%Up&S8L!sY0!#3M/!sY%M!#3M%MQ8;!sY%N!sY'!s\'8!%gg%8!%gg4!}/%!#3PINO4S8OO3S8P!#3P<!sK$QO2S8R!#E<,8SQ!#3S-8:!#3SRN!#3SH!tL$T!#3S%U!#3S=Q!#E<,8VQ!#3V8M!#3VM!to48U!#3V=!tM$S8W!#3YYM!#3Y$XO3S8!$tY$!#3\'X!#E<&8Z!#3_9M!#3_F!zh1!#E:7!|d$[O1S8!%Oi%8\!#E:9!sL%!$u4%8]!zh&!sL-!#E:+!sQ%!%NG%8^!#E:08<!#E:>M!#=<38:!tg&:!#E:I!uI$_!tK&_!$;HC!t@+!#6c$!#61$!#5m$!#5Q$!#55$!#4q$!#4U$!#3{$!#32$!~n%!~A%!}l%!|5%!zN;!#ES6LfMO5O4Q!ya/!y%%!xn$fL!#ESW!#9'D!|w$!$g~%8`!#E4CNO!#E4?!sE0j!sEAl!sEAn!sE>!#8q=!uF$!$qB%8a!#E4FN!#8n/a!#E4\!tn6!#8h/OO3S8b!ti&b!#E4C!sV%c!{'&cQ8R!sV/!|%+!%+S%8P!#8b4T!#8bMOO4S8dO3S8e!#8b<!sK$fO2S8g!#E498Q!#8_RO!#8_H!tI$h!#8_%!&2H=8f!#E4CN!#8\M!tl48!&21=!tJ4!#8YNN!#8Y$!&2128j!#E4@N!#8SH!$lz,!~c6!v{$!%TO%8!%TO'8!%TO=O!#A?$!%TO=!sH&!%TO=!sH&!%TO=!sH&!%TO=!sH&!%TOC!uX$!$w6%8!%TO'8!%TO@O!~x0!%TOD8!%TO=!tw&!%TO=!}4%!$q_%8v!#Dh'w!sY0!#3%0!sY$x!#3%%xQ8g!sY%!'?K'!#3+'!#f{%8e!#3+4h!#3+MPO4S8zO3S8{!#3+<!sK$|O2S8}!#Dh-~Q!#3//f!#3/RP!#3/HPO4S90!#3/$91!#3/=|!#Dh,9!#4t$E!xq9!#32I!to491!#32=!tM$S9!#35ZOO4O3S9!s'$!$t_$!#38&94!#Dh&96!#3;9O!#3;D!zf1!#Df7OO4S97O1S9!$tv%98!#Df9!sL%9!zf%99!zf&!sL-!#Df+!sQ%:!sQ&:!#Df1h!#Df>O!#Df4f!{]&f!#DfI!uI$;!tK&;!#DfCO!#@?-`!sE=!#6H$!#6+$!#5h$!#5L$!#50$!#4l$!#4:$!#3I$!#3,$!~X%!~'%!|L%!ze;!#E#6NfOO5O4Q!yx/!y@%!y,$fN!#E#X!#8b=PO!#DJ?!sE0j!sEAl!sEAn!sE>!#8S=!~y$!$zn%9<!#DJFP!#8P-9<!#DJ\!tn6!#8J/zO3S9!&qx%9=!#DJD!sV$!$|V%9>Q8}!sV/!{e+{!{e&{!#8D3!#5x$!#8DIQO4S9?O3S9@!#8D<!sK$AO2S9B!#DJ:|!#8ARQ!#8AH!tI$C!#8A%D!#8A<9A!#DJCP!#8>M!tl49D!#8><!tJ4!#8;NP!#8;$E!#DJ19E!#DJ@P!#85F!&_>'b!vv9FO2S9G!zV$F!|A$S9H!{/1!#8k7!sb$IO1S9!&7#%9J!#8k:!sL$K!{2&KQ9BO!#8k;!sQ$!%SY%9L!#8k09C!#8k>Q!}749!$s\%9A!#8kI!uI$!#`5%9M!#8kCQ!#8k@!t_/9GQ9H!sr,f!srAh!sEAj!sEAl!sEAn!vXF!#6Y5!v:$!&&4%9N!#6YFQ!#6Y/N!#6Y\Q!#6Y@!#4g$!&2s%9O!#6YC!sV%!%$/%9P!zM2!yS+!#k-%9@!#6Y4C!#6YMR!$:E@RO4S9QO!$:E:9A!#6PRR!#6PHR!$:E&9!&<M=9Q!$:EVPfQ!$:EO!u$49!&<d=!ta4!#6dNQ!#6d$!&<d29!&<d,fP!#AlW!#6>$!#6`5RO!#}g$!#r[&!~X5SO4O1S9!%_9'h!sH;!%_9'j!sH;VQ!~a<!sH&WQ!~d<!sH&XQ!~gBSO4S9!'V'%9!'V'&S9!%^d$!~j;S!~j0!'V-CS9[Q!~m<!tw&!%_J0!$8yB!u+$]O3S9!$=^%9^!#T-&9!&sD0!#320!sY$!$~@%9!%_#=!t-$aO2S9b!s{%cQ!#3W1!#3//!s~%!$yu%9d!$8yF!t0$e!#4$MTO4S9fO3S9g!u-=!sK$hO2S9i!#Ty,9jQ!#44/!%O-ST!#44H!tL$k!#47%l!#47=h!#Ty-mQ!#Ca8S!#3{M!to49l!#3{=!tM$S9n!#3~YS!#3~$oO3S9!#^%$!#4%'o!#Ty'qQ!#Cj8S!#CjB!{n1!#C27!yR$rO1S9!$-%%9s!#C2:!sL$t!{W&tQ9bO!#C2;!sQ$u!sQ&u!#C21eO!#C2=S!#C24!#l@%9!%^\J!uI$!'HY%9v!#C2CS!#C2@!t_5!#7r5!tA$!&5_%9w!#A9,!#7c$!#7G$!#7'$!#6g$!#6K$!#5q$!#5$$!#4d$!#3x$!#3%$!|y%!{:;!#<N6RfS!#UN$!zM-!ym%!yZ$fR!#:`X!#9w=T!#ET@T!#ET@T!#ET@T!#ETFTO4S9x!wA&x!#ETFT!#9h/x!#ET\T!#ETAfO3S9y!ti&y!#ETD!sV$z!zw&zQ9i!sV/!{u+g!sw&g!#ET4k!#8RMUO4S9{O3S9!$|:=!sK$}O2S9~!#E]:h!#8ORU!#8OHUO4S:!#fJ%:!#fJ=9}!#U/CT!#8LM!tl4:!#fG=!tJ4!#8INTO4O3S:2!#EI1:2!#U/@T!#8CD3!}c:UO4O1S:!{8+j!sH;4Q!}i<!sH&!%]~'n!sH;6Q!}oB!xO$!++l%:7!#D\&:!&><$!}r;U!}r/:7!#D\C:9Q!}u<!tw&:Q!}x={O3S:!&>A%:!&e0&S:<Q!}{=!sY$!&={%:=Q9!%,[$:!'SV'!}~+!&FB%9!&FB4:!#`/NVO4S:?O3S:!#`/=!sK$AO2S:!#`/,S:CQ!~%0!%,2SV!~%I!tL$D!~%&E!~%=:!#^f,S:!'TV$E!xq9!~+J!to4:E!~+=!tM%S:G!~/ZU!~/%HO3S:!$>F$!~2+H!#CR&:J!~5:U!~5A!zb1!#CP7!|^$KO1S:L!zo&L!#CP9!sL%!#]d%:M!zb&!sL-!#CP+!sQ%!%]{%:N!#CP0:0!#CP>U!#CP4!%,$%9}!#CPI!uI$!%^u%:O!#CPCU!#CP@U!#CPF!tA$!$/~%:P!$5&C!sz+!#6T$!#68$!#5t$!#5X$!#4~$!#45$!#3q$!#3D$!~o%!}8%!{Q;!#Ci6TfUO5O4Q!zd/!z+%!yq$fT!#CiW!#8b>V!#CJ@V!#CJ@V!#CJFVO4S:!%_K%:Q!#CJFV!#8V/Q!#CJ\V!#CJ@!#6X$!$|\%:R!#CJC!sV%!$|f%:SQ:!#ax7:!#ax%:!#ax4!#5~$!#8JIWO4S:TO3S:U!#8J<!sK$VO2S:W!#CJ9:!#b%SW!#8GH!tI$X!#8G%Y!#8G=V!#CJCV!#8DM!tl4:Y!#8D=V!#CJ]V!#8A$Z!#CJ2Z!#CJ@V!#8;B3!}B:W!#@A$!#^A'l!sH;!$ao'n!sH;!$u11p!x'9!#^Q%:!$u1':!#^Q$!}N;W!}N0^!#B~D!$u^'x!tw;!+R'/!}T2!{b$!$AM%:!$AM&S:cQ!}W=!sY$d!}W&dQ:W!sY%eQ!}Z3!%+w%:U!}Z5X!}ZNXO4S:fO3S:!#_R=!sK$hO2S:!#_R-:!#_R0:V!}]SX!}]I!tL$!#_R%:!#_R=:!#_R-:!#_R:W!}`N!to4:!#_R=!tM%S:!#_RZW!}c%oO3S:!#_R0:!#_R':!#_R:W!}i?!z`1!#B|7!|\$rO1S:!#_N%:!#_N:!sL%!#_N%:t!z`&!sL-!#B|,!sQ$!#_N%:!#_N1:X!#B|>W!#;>3:!%30%:V!#B|I!uI$!#_N%:!#_NDW!#B|@W!#B|F!tA$!#_N%:w!#B|C!tA0h!sE=!#6O$!#63$!#5o$!#5=$!#4L$!#40$!#3[$!#3-$!}O%:!#`$MVfW!#C=$!z{-!zC%!z0$fV!#C=X!#8W=X!#Bv@X!#BvF!~w$!#_B%:!#_BGX!#8N/!#_B]X!#BvAfO3S:!#_B%:!#_BD!sV%!#_B%:zQ:!#_B7:!#_B%:!#_B4:!#_BNYO4S:{O3S:!#_B=!sK$}O2S:!#_B::!#_BSY!#8?HYO4S;!#_B%;!#_B=:!#_BDX!#8<M!tl4;!#_B=:!#_B^XO4O3S;!#_B2;2!#Bv@X!#83@3!|y:YO4O1S;3!||=!sH&4!}#C!w_$!$z~%;!$z~&S;6!}&@Y!}&/;5!#BRC;7!},=!tw&8!}0>{O3S;!$md%;!$md&S;:!}3>!sY$!$GA%;;Q:!#^R$;<!}64!#^R%:!#^R4;!#^RNZO4S;=O3S;>!}6=!sK$?O2S;@!#BR,;A!}91!#^RSZ!}9I!tL$!+fr%;!+fr=;?!#BR,;!+`~9!xq%!}<J!to4;!+fh=!tM%S;E!}?ZY!}?%FO3S;G!}B1F!#BR&;H!}E:Y!}E=!z^1!#BP7!|Z$IO1S;!$?+%;!$?+:!sL%!$?+%;K!z^&!sL-!#BP+!sQ%!$?+%;!$?+1;!#^N?Y!#BP4!#^N%:!#^NJ!uI$!#`F%;!$?+DY!#BP@Y!#BPF!tA$!$=3%;N!#BPCY!#BP@!sE0j!sE=!#6J$!#6-$!#5T$!#4c$!#4G$!#3r$!#3E$!}f%!|#;!#Bi6XfYO5O4Q!{:/!zZ%!zG$fX!#BiW!#8L>Z!#BJF!~o$!$?Q%;O!#BJFZ!#8F/O!#BJ\Z!#BJ@!#6H$!#dB%;P!#BJC!sV%Q!ze&QQ;@!sV/!sY';>!sw&>!#8:4!+dXN[O4S;RO3S;S!#8:<!sK$TO2S;U!#BJ9;?!#87R[!#87H!tI$V!#87%W!#87=T!#BJCZ!#84M!tl4;W!#84=T!#BJ]Z!#81$X!#BJ2X!#BJ@Z!#8'>3!|X:[!#@,$Y!|[C!w;$!+lJ%;Z!#A~'[!|^@[!|^0Z!#A~D\!|a=!tw&]!|d>!zr$!#_F%;!$>q';!$>q=!sY%!$>q%;`Q;U!sY%a!|j4!&G+%;S!|j5V!|jN\O4S;bO3S;c!|j=!sK$dO2S;e!#A~-f!|m1T!|mS\!|mI!tL$g!|m&!&6_=;d!#A~-i!|p:[!|pN!to4;!&6K=!tM%S;j!|sZ[!|s%kO3S;l!|v1k!#A~'m!|y:[!|y;!z\1!#A|7!|X$nO1S;o!yj&o!#A|:!sL$p!z\&p!z\&!sL-!#A|,!sQ$q!sQ&q!#A|1V!#A|>[!#:J3;T!tg&T!#A|I!uI$!+`I%;r!#A|C[!#A|@[!#A|F!tA$!#a/%;s!#A|C[!#A|@[!#A|@!sE0l!sE=!#6E$!#5k$!#4z$!#4^$!#41$!#3\$!}}%!|>;!#B=6Zf[!#B=$!{Q-!zq%!z^$fZ!#B=X!#8AC!~g$t!w%&t!#AvF\!#8>/t!#Av\\!#AvAbO3S;!&;n%;u!#AvD!sV$!#e/%;vQ;e!sV/!{]+!&L`%;c!#824g!#82M]O4S;wO3S;x!#82<!sK$yO2S;z!#Av:d!#8/R]!#8/H!tI${!#8/%|!#8/=y!#AvC\!#8+M!tl4;|!#8+=y!#Av]\!#8%$}!#Av2}!#Av@\!#7{<3!|7@!vo$!'F/%;!+5T'<0!|:@]!|:0!+5TD<1!|==]O4O1S<2!|@>wO3S<3!tr%<3!#AR&<4!|C>!sY$5!|C%<5Q;!'[T$<6!|F4!#iF%;x!|F5{!|FN^O4S<7O3S<8!|F=!sK$9O2S<:!#AR,<;!|I1y!|IS^!|II!tL$!%Xd%<!%Xd=<9!#AR,<>!|L:]!|LN!to4<!%Xg=!tM%S<?!|OZ]!|O$<@O3S<A!|R0<@!#AR&<B!|U:]!|U9!zZ1!#AP7]O4S<CO1S<!&9z%<D!#AP9!sL%E!zZ&E!zZ&!sL-!#AP+!sQ%!&8X%<F!#AP1{!#AP>]!#AP4!#p-%;y!#API!uI$!+6m%<G!#APC]!#AP@]!#APF!tA$!&'>%<H!#APC]!#AP@]!#AP@]!#AP@!sE0n!sE=!#6&$!#59$!#4u$!#4H$!#3s$!~<%!|U;!#Ai6\f]O5O4Q!{h/!{0%!zu$f\!#AiW!#7xA^!#7x-!#8u5!sF$!#AHZ^!#AH@!#66$!&7Q%<I!#AHC!sV%J!zW&JQ<:!sV/!sY'<!%8Y%<8!#8$3<!%]9N_O4S<KO3S<L!#8$<!sK$MO2S<N!#AH9<9!#7}R_!#7}H!tI$O!#7}%P!#7}=M!#AHC^!#7zM!tl4<P!#7z=M!#AH]^!#7w$Q!#AH1<Q!#AH@^!#7q:!%,}'p!vj9RO2S<S!yQ$!&zp$S<T!z{1!#8O7!sb$UO1S<!$/`%<V!#8O:!sL$!,Op%<WQ<NO!#8O;!sQ$!&:H%<X!#8O0<O!#8O>_!}'4<!',Z%<M!#8OI!uI$!+5q%<Y!#8OC_!#8O@_!#8OF!tA$!#`9%<Z!#8OC_!#8O@_!#8O@_!#8O@_!#8O@!uF/<SQ<T!tw&!#6a:_!#6a-<!'%0]_!#6MAKO3S<!'[2%<[!#6MD!sV$\!xU&\!zM2!yS+!$U]%<L!#6M4O!#6MM`!%,}@`O4S<]O!%,}:<M!#6DR`!#6DH`!%,}&<^!#6A=]!#6AB!#=f6^f_!%,}O!u$4<^!#6X=]!#6X]_!#6X$_!#6X2_!#6X+f^!#?TXSQ1;!#6`6`O!%,},!|8;a!#?sAaO4S<`!#Q+Da!|R=aO4O1S<b!|U=!zz6!tF$cO3S<!%&/%<!%&/&S<e!|o>!sY$!&{>%<f!{c=!t-$gO2S<h!s{%i!}<3!|l0!s~%!&?8%<j!}N4!{M6!t0$!$9rNbO4S<lO3S<m!u-=!sK$nO2S<o!#R6-p!}q1g!}qSb!}qI!tL$q!}t&r!}t>!,Jg,S<s!}w9!z:%!}`J!to4<r!}`>!tM$S<t!}cZa!}c%uO3S<v!}f1u!#R6'w!#AC9a!#AC6!{b1!#@c7!yF$xO1S<!#PK%<y!#@c:!sL$!$AI%<zQ!{%%!sL-!#@c,!sQ${!sQ&{!#@c1kO!#@c=a!#@c4!$BC%<g!#@cI!uI$!&w_%<|!#@cCa!#@c@a!#@cF!tA$!$1T%<}!#@cCa!#@c@a!#@c@a!#@c@a!#@c@!w#6!%w9%<!%w9-!#6Y$!#6=$!#5Q$!#4Z$!~R%!|k;!#;d6`fa!#RL$!{~-!{F%!{3$f`!#9vX!#8I=b!#AuAlO3S<!#d@%<~!#AuDlO3S=0!yg%=0Q<o!sV/!vd+!&E2%<m!#Au4!&MmNcO4S=1O3S=2!#76<!sK$3O2S=4!#A~:n!#73Rc!#73H!tI$5!#73$=6!#73<=3!#QDCb!#70M!tl4=6!#70<!tJ4!#7,NbO4O3S=7!#Aj1=7!#QD@b!#7#83!zb:cO4O1S=!$G_=!xs%!$G_%=!$G_'=!$G_=!sY%!$G_%=;Q=!vR$S=!$G_3=2!s}&2!zk4!xJ%!zkJdO4S==O3S=!$G_=!sK$?O2S=!$G_-=!$G_0=3!znSd!znI!tL$!$G_%=!$G_==!$G_-=!$G_:c!zqN!to4=!$G_=!tM%S=!$G_Zc!zt%FO3S=!$G_0=!$G_'=!$G_:c!zz5!zV1!#>y7!~h$IO1S=!$GW%=!$GW:!sL%!$GW%=K!zV&!sL-!#>y+!sQ%!$GW%=!$GW1=5O!#>y=c!#8E3=!#sY%=3!#>yI!uI$!$GW%=!$GWDc!#>y@c!#>yF!tA$!$GW%=!$GWDc!#>y@c!#>y@c!#>y@c!#>y@!uF6p!uF9!$En%=!$EnGc!#Os-=!$EnG!#66$!#5a$!#54$!#3U$=!$INMbfcO5O4Q!}%/!|I%!|6$fb!#?~W!#7x?=O3S=!$G?%=!$G?D!sV%!$G?%=QQ=!$G?7=!$G?%=!$G?4=!$G?NeO4S=RO3S=!$G?=!sK$TO2S=!$G?:=!$G?Se!#7oH!tI$!$G?%=!$G?==!$G?Dd!#7lM!tl4=!$G?==!$G?^d!#7i$!$G?2=!$G?Ad!#7c63!zA;!xO$!%^r%=Y!#?;'Z!zD>!sY$!-47%=[Q=!$Dt$=\!zG4!$Dt%=!$Dt4=!$DtNfO4S=]O3S=^!zG=!sK$_O2S=`!#?;-a!zJ1!$DtSf!zJI!tL$b!zJ&c!zJ>!+m<,S=d!zM:e!zMN!to4=c!zM>!tM$S=e!zPZe!zP%fO3S=g!zS1f!#?;'h!zV:e!zV3!yC0!#?98!~B$iO1S=!#^3%=j!#?9:!sL$k!zT&k!zT&!sL-!#?9,!sQ$!&vc%=l!#?91!$Dl?e!#?94!$Dl%=!$DlJ!uI$!+?Y%=m!#?9Ce!#?9@e!#?9F!tA$!'VH%=n!#?9Ce!#?9@e!#?9@e!#?9@e!#?9@e!#?9F!uF$!$Jm%=o!#?9Fe!#?9/o!#q@\!tn+!#5x$!#5K$!#3l$!~,;!#?R6dfe!#?R$!}@-!|`%!|M$fd!#?RX!#7\>]O3S=!$Mt%=pQ=`O!zk-!{4+!$VN%=^!#7Y4!+o?NgO4S=qO3S=!--Y=!sK$sO2S=t!#>z:_!#7VRg!#7VH!tI$u!#7V%v!#7V=s!#>zCf!#7SM!tl4=v!#7S=s!#>z]f!#7P$w!#>z2w!#>z@f!#7J4!$%s'!#>u/!xJ$xO2S=y!yF$!$AC$S=!-2G0!#7{8!wC${O1S=!$wU%=|!#7{:!sL$}!zs&}Q=tO!#7{;!sQ$~!sQ&~!#7{1u!#7{>g!#7{4!$Sq%=s!#7{IgO4S>!#aH%>0!#7{Cg!#7{@g!#7{F!tA$!'a,%>1!#7{Cg!#7{@g!#7{@g!#7{@g!#7{@g!#7{F!uF$2!uF&2!#7{Fg!#7{->2!#7{\!tn/=yQ=z!zH2!#6G0qO3S>!'+2%>3!zR2!yX+!&T^%=r!#6G4u!#6GMhO4S>!$%v?!sH$5O!$%v:=!-2~Sh!#6AHh!$%v&>!#fs=>5!$%vVffg!$%vO!u$4>!#g2=!ta4!#6UNgO4O3S>!#g22>!#g2,ff!#=RXyQ1;!#6c0!xf$2!~A$3!zK:!yH6iO4S>8O3S>!&Qj%>!'&Q=!sS$:O2S>!&w^$>!#g@3!z_0!s~%!&Ia%>=!$#fF!t0$>!{XNj!w%%?!u'=jO4S>@O!{X-S>!#gc0>!&x%Sj!{[I!tI$!#gc%>!#gc=!tm$!#ON&>!#gc:i!{JN!to4>!#gc=!tM%S>!#gcZi!wJ%FO3S>!#gc0>!#gc'>!#gc:i!#?&0!yd0!#>O8!y:$IO1S>!#g_%>!#g_:!sL%!#g_%>KQ>!&wk<!sQ%!#g_%>!#g_1>>O!#>O=i!#:N3>!&wk%>!&wkJ!uI$!#g_%>!#g_Di!#>O@i!#>OF!tA$!#g_%>!#g_Di!#>O@i!#>O@i!#>O@i!#>O@i!#>OF!uF$!#g_%>!#g_Gi!#>O/!%-O]!tn6!#7?/8O3S>!#f6%>!#f6-!#6>$!#4<$>!#hJMhfiO5O4Q!}h/!}0%!|u$fh!#9JW!#7t4>!,2C%>?!#7b3>!#gBNkO4S>QO3S>R!#7N<!sK$SO2S>T!#@'9>@!#7NRk!#7NH!tI$U!#7N%V!#7N=S!#OFCj!#7KM!tl4>V!#7K=S!#?o]!#;l%W!#?o2W!#OF@j!#7B2!#OD&!#?</!xH%XO2S>YQ15Q>XQ>TO2S>!+~n1!#7s7!wA$[O1S>!'0`%>!'0`:!sL%!'0`%>]!t2$O!#7s9!sQ$!'0`%>!'0`1>U!#7s>k!#7s4!#hf%>S!#7sI!uI$!'0`%>!'0`Dk!#7s@k!#7sF!tA$!$6F%>!'-YDk!#7s@k!#7s@k!#7s@k!#7s@k!#7sF!uF$!&A?%>!'-YGk!#7s/!'-Y]k!#7sA!{S$!%l2%>!'-Y1>YQ>Z!y7,!yX+!%w7%>R!#6E4U!#6EMlO4S>c!#OD>!sH$dO2S>e!#6B:S!#6BRl!#6BHl!#OG'f!#6?=d!#OGVjfk!#OGO!u$4>f!#6V=d!#6V]k!#6V$g!#6V2g!#OG,j!#<{XY!y$$!#6f/cO3Q>eO!#OG'!yv'!yNCmO4S>hO3S>i!zG&i!#NJF!s]$j!z^Nn!$Yq@nO4S>kO!#NG/l!z[0!s[6!tS$!'ewSn!zrIn!zr+n!zr>k!#N[-o!zu9fm!z^N!tl4>n!z^>!tM$S>p!zaZm!za%qO3S>r!zd1q!#N['s!#>?9m!#>?-!z20!#=d8!wt$tO1S>!%3F%>u!#=d:!sL$!%3<%>v!yL&>mO2S>!+mp<!s\%!'1|%>x!#=o1jO!#=o=m!#=o4!$GY%>!'eeJ!uT$!,`[%>y!#=oCm!#=o@m!#=oF!tA$!+Io%>z!#=oCm!#=o@m!#=o@m!#=o@m!#=o@m!#=oF!uF$!&}B%>{!#=oFm!#=o/{!#=o\m!#=oAhO3S>!#my%>|!$5tC!sV%!#n'%>}Q!zt,!#5'$!#30:!#;#6lfm!#O6$!~C-!}c%!}P$fl!#99X!#6[0>k!#6DRo!#6DHoO4S>~!#6G$?0!#6G<!#8+5oO4S?1!#MkCn!#6[M!u'4?0!#6[<!tJ4!#6XNnO4O3S?!%ql2?2!#Mk@n!#6R0!#f&-!#<NA!vL$3O3S?!'oJ%?!-Gy'?5!xW-~!#=JMp!#=J@pO4S?6O!#=J'S?!,0}1!#8U7!tw$8O1S?!$PN%?9!#8U9!sL%!':b%?:!tW&?1O2S?!#`;<!s\%!,hT%?<!#8U1~!#8U>o!~d4?!#ul%?1!#8UI!uT$!&RQ%?=!#8UCo!#8U@o!#8UF!tA$!$BG%?>!#8UCo!#8U@o!#8U@o!#8U@o!#8U@o!#8UF!uF$!#\K%??!#8UFo!#8U-??!#8U\o!#8U@!|n%!&F/%?@!#8UC!sV%!+Vm%?AQ!zt0?5Q?7!s4%!}T+?1!#7,Rp!#7,H!}a$!#n'%?!#n'=!~,$!#NBSnfo!#NBO!u'4?!#n?=!ta4!#7,No!#7,$D!#7,2D!#NB,n!#</W!#6S-?!#cvNqO4S?EO3S?F!#6Y<!sK$GO2S?H!#6\&Q13!t@-G!y?Sr!y?Ir!#Ld&?I!#=COrO4S?J!#L{,?K!yV9fq!y?N!u'4?I!y?>!tM$S?L!yBZq!yB%MO3S?!/di0?!/di'?O!#=O9q!#=O+!#3F0!#;J7!xM$PO1S?!&U@%?Q!#;J:!sL$R!#3I%RQ?HO!#;?;!sQ$!&Sv%?S!#;?0!xY6!tS$T!#;V>q!#;V4!'y+%?G!#;VI!t3$!/cf%?U!#;VCq!#;V@q!#;VF!tA$!%:e%?V!#;VCq!#;V@q!#;V@q!#;V@q!#;V@q!#;VF!uF$!+P-%?W!#;VFq!#;V/W!#;V\q!#;VAEO3S?!-Kk%?X!#;VD!sV$!%=&%?Y!{32!yz+!-_1%?F!#\w3?!'kQNr!#F<,!~z$!#c{/!#4N:!#:~6pfqO5O4Q!#3a-!#3%$!~n$fp!#98X!#5x:r!#5xMs!#7}HsO4S?ZQ29O2!#6?<!#7}5!s^$[!#<o]!wK$S?\!#<o2\!#Lv@r!#6M-!#s_'!x_B!t{$]O3S?^O2S?_!y[$!$J\$S?`!{,1!#7=7!sg$aO1S?!#l2%?b!#7=:!sL$!'s[%?!%yH&?[O2S?dO!#7H;!s\$e!s\&e!#7H0?Z!#71>s!#714!%A[%?[!#71I!uT$!%7o%?f!#71Cs!#71@s!#71F!tA$!%/J%?g!#71Cs!#71@s!#71@s!#71@s!#71@s!#71F!uF$h!uF&h!#71Fs!#71/h!#71\s!#71A!{^$!#l1%?i!#71D!sV$!,2m%?jQ!zt14Q?_Q?`!#6y/Z!#6yMt!~T%k!#F_<tO4S?lO!$DY:?[!#F^Rt!#5_Ht!#F^'m!#Lt=l!#LtVrfs!#LtO!u$4?m!#F[=l!#7']s!wU%n!#7'2n!#Lt,r!#:bX!#6c$k!$DJ'!#:m5u!v2Nv!x4Iv!x4+o!#:mOvO4S?p!#JE$q!#Ko&r!vnTu!vn%sO3S?t!vq1s!#JH'u!#:y9u!#:y&!~'1!#:/7uO4S?vO1S?!&`w%?w!#:/:!sL$!#oc%?!%{E=!sy$yO2S?!%l$<!ss%!%@r%?{!#JhC!sz$|!#:]>u!#:]4!%Br%?!%l?J!t3$!#jq%?}!#:]Cu!#:]@u!#:]F!tA$!%<;%?~!#:]Cu!#:]@u!#:]@u!#:]@u!#:]@u!#:]FuO4S@!~N$;Q@0!#:]Fu!#:]-@0!#:]\u!#:]@!#9:5!t{$1O3S@2!u$&2!#:tC!sV%!$X_%@3Q!{J1!sY+6!sY4!#jR%@!,,e4?|!#;>Mv!#K9-pO!#:|;!%{lS!#5n3?!/u^=!#58$!#:]Rtfu!#LS$q!#LS,t!s+$uQ12ft!#8oX!#6\T!vc$S@5!#:L1@5!#JQ@v!#6V+3!t?Qw!t?%6O3S@7!tB16!#7u&@8!tE:w!tE%!{A1!#7s7wO4S@9O1S@!$O$%@:!#7s9!sL%!%@z%@!/8l=!sy$<O2S@!0>6<!ss%!'{&%@>!#7sC!sz$?!#7s>w!~&4@!'~L%@!/0dJ!t3$@!tb&@!#7sCw!#7s@w!#7sF!tA$!'tZ%@A!#7sCw!#7s@w!#7s@w!#7s@w!#7s@w!#7sF!uF$B!uF&B!#7sFw!#7s/B!#7s\w!#7sS!t{$CO3S@!&,7%@D!#7sD!sV$!&,A%@EQ@!0>d86!sY4!#\-%@!#\-4@!/15Nx!#{D@xO4S@GO!#82:@!/1+Sx!#FzHx!#Fz&@!-Vt=!tg$!#8QSvfw!#L0O!u$4@!-W3=!ta3!#6i$@8Q12fv!#9RW!#7S1!#89F!xB$!#9>@x!#7w&3!t%Qy!#9<$!-&C'@!'Ke:y!|L5!#8~7yO4S@KO1S@!%tl%@!'KK:!sL%!$`q%@M!zr=!sy$NO2S@OO!#8~;!ss$!'}O%@P!#8~C!sz$!/2{?!ug5@!$aR%@N!#8~I!t3$!#ol%@R!#8~Cy!#8~@y!#8~F!tA$!$TM%@S!#8~Cy!#8~@y!#8~@y!#8~@y!#8~@y!#8~F!uF$!%80%@T!#8~Fy!#8~/T!#8~\y!#8~S!t{$UO3S@!#r#%@V!#8~D!sV$!&,p%@WQ!{J1!#8~8!sY$!#o#%@X!#8~4!/3LNz!#8~@zO4S@!,@y<@N!#8~Rz!#8~Hz!#8~'!,@y=@!,@yWxfy!#8~O!u$4@!,@y=@!,@y:@!-ha%@JQ12fx!#91X!#7C:zO4O1g00o[S@[!zn-!#7H7{O4S@\O1S@]O2S@^!y\$]Q1CO2S@!/tj0!#7N$!sR$`O2S@a!zc$!+$y=!t&$bO2S@cO2S@dO2S@!%}=-!#7W,!s|$fO2S@g!s|$fQ1MO2S@hO2S@!/2V'Q!t19jO1S@!,_T'T!sK7O1S@l!uB0!tg%m!uf$!#p1$S@nO2S@!0r|-!#7o7!tB$pO2S@q!tz$pQ1\O2S@rO2S@!,q>'^!tU;!+Zx'`!sH;!+Zx1b!tP9vO2S@w!u6$vQ1!v{$xO2S@!/f6'f!t-;!/f6'h!sH;!/f6'j!sH;!/f6'l!sH;!-N\'n!sH;~!u^1p!u^8A0O2SA1Q1;QA!#[6$SA2O2SA!#7S$!#8G:{!#8G-A!#[<CSA4!t}'x!t}:A!/el0!#8MB!u2$6O3SA7O2SA8!u7$!0u+$SA9O2SA!%m@=!s_%;O2SA<Q15QA;Q!|R$A=O2SA!'mS3!#7}/!sb%?O2SA@!tC$!$tK$SAAO2SAB!#7U,!$]R&SAC!#8kF|!#8k@|O4SADO!wb$!$vv%SAFO2SA!-D9$!tE+b!#8t%SAH!#8wK|!#8wH|!#8w&A!$7a=!ts$3SA!0;k%SA!$%}Mzf{O5O4SAL!#9$K!u14A!$7g=!tj'M!tj'!0q>$!#[QN{O4O3SAOO3SA!,a<$!#Iy&AO!#IO&AQQ12fzO!y-$RO2SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbO2SA!zl$!}c$eO2SAfO2SAgO2SAhO2Q@[Q@^Q@_fuftO4!s5$eQAh!s/$aQ@dfqfp!s>&iQAg!s/$gQ@hfmfl!s>&kQAffk!s1$lQAefi!s1$oQAd!s/$mQ@nfefd!sT&sQAc!s/$qQ@rfaf`!s>&tQAbf_!s1$uQAaf]!s1$yQA`!s/$wQ@xfYfX!sT&zQA_fW!s1${QA^fU!s1$|QA]fS!s1$}QA\fQ!s1$~QA[fOQ@[QA3QAZ!s/$1QA2fKfJ!su%A4QAYfI!s1$5QAXfG!s1$:QA!t1$A8QA9fCfB!sT&>QAV!s/$<QA=f?f>!s>&GQA!tV$ABQAF!s/$@QAAf7f6O4QACf;f0O1QAEf0i213H37pB2121i223H35pB0122!sq&KQATQAHf:!sY%Jf0!sR%!sK%!sI$NQASQALf6!sI%M!sI6PQARf3!s1$!y|'f1fxO4!s$Si233H36!t%$3i243H34!s3$4f0O!u0&i253H32!s3$5!s=+4i263H28!s3$6f2O5i273H33!s7$7i283H30!s3$8f3!s[&5i293H2!t1%9!s[%:3H3!uR%:!sr&1!sT&8!sM/;3H29!s7$;i2<3H2!u'%<!sT+6!sT/=3H27!s7$=i2>3H2!sJ%>!sT+<!sT&!uE'>i2?3H2!u\%?!s=+9i2@3H2!u>%@!t&%A3H2!u\%Ai2B3H!w`&B!t&+?!sT&!sk'Bi2C3H1!u4%C!s=+@i2D3H1!u\%D!s=+Ci2E3H1!u4%E!s=+Di2F3H1!s3%F!s=+Ei2G3H1!t^%G!to%H3H1!v+%Hi2I3H1!w6%I!to+F!sT&!sk'Ii2J3H1!u>%J!s=+Gi2K2H!tW%K!t%%L3H1!vB%Li2M2H!uJ%M!t$+J!sS/N3H1!vX%Ni2O2H!u`%O!sS+M!sS&!t>'Oi2P2H!s2%P!s<+Ki2Q2H!sn%Q!t#%R2H!uV%Ri2S2H!us%S!s~+P!sR/T2H!uu%Ti2U2H!uZ%U!sR+S!sR/V2H!uS%Vi2W1H!s1$W!sQ+U!sQ&1O!#@41!#Ik6Q2RO4SAiO1SA!%fG%A!%fG:!sL%!%fG%A!$/4<!sz&lO2SAmO!#Z7:!st%!-}M%An!#Z7B!s{&o!#Z8=!sI$!#TH1A!/#O%Al!#Z9H!t5&!%_t%Ap!#Z:B!tB/!#I>6!tb7!#I<4!tD&!-y'%Aq!#Z=B!tD2h!sFBj!sFBl!sFBn!uLHp!uL:!%Sv%Ar!#ZCE!sY$!#H{,r!#ZD[!tq8!#Hv@!t~&sO3SA!',E%At!#ZFC!sV%!'k0%AuQ!{Y1!#He8!sY$!,&r%Av!#ZF3Ao!#ZFL!#Ep63f4O5SAw!#Hs?QAwO4SAxO!#Za:Al!#ZaQ!sx$!#HiE!sN$!#Hj%!-|6=!ti$!#Y$-S!#H6J!tW6A!-{{=!t74!#H1M!y}%3SA!-{|2A!-{|@!z]&O2!s$SeQ!1V=4!ss$ei2X2HvpB012X!#8a$i2Y1!s7%Yi2Z1g!s1$Zo").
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
  ltac2:(KReplay.run1z (kr_t_GzComp ()) [] "##t8p%1p%2p'2g001CS10g006PS11g00AkS12g00HPg00BcS13g00C@S14g00C^S15g00DCS16O1O1S17Q!s@$DhS18Q!s%,!sD$!sH%9O1S1:O2S1;O1S1<f0O2S1=g00BGS1>f0Q1;O2O2S1?g00AMS1@Q10g01aLS1Af1Q13Q!t5$Q15!s%4!t6+!t:%BO1O2O2!sf$06kS1Cg00\TS1Dg01alS1EQ1Ag01bIS1Ff0g01GIS1G!sn%2!t2:!s%~!s%dB!uv/!s$~!s$2S1H!vM&!vW$S1Ig00]4S1Jf!s=0KO3i201zpB0120g01bff1g00=4S1LO2g01cMS1MQ1>f1Q1LO2Q12Q1Lf!sc$NO2Q!sB%2!sB/!yA$OQ1CQ1DQ!x?$Q1FQ1Af3Q!td%!x=,!ts0Q1Jf3!tk/PO3f0Q1>f3Q!t['mf4Q1H!si'Q1F!s6$O2S1Qg0106!zG$!{2$RQ1>Q1LQ17O2S1S!tj%!sB$!s?';O2S1TpB1000S1U!s/'V!sQ'!s_$Wg010^S1Xg011:!t,%f1O3pB0000i212Ha!v[$1S1YQ1WQ1X!sf';O2!sz%pB1!sF$Zf1g011^S1[g0128g012^!t9'O2Q1SeO1S1\Q1Up-0p-0!|u%3?S1]g013_S1^O1g0060S1_Q!s3%1=oQ10!wW%`g014iS1aQ10!sB$>MS1bg015kS1c!s;'6VS1dg0175S1eQ1eg017US1fg015GS1gQ!sQ&Q1dQ!sG$Q!sB$85S1h!t`%?UQ10Q16O2S1ig01CcS1jg018`S1k!sA$LO2S1lO4g019jS1mO7S1ng01@\S1oQ1eO1Q1b!t7:?1S1p!sB7Q!tj9Q!te'B?!s-&b!tR$!tX%7!yO$CES1qQ19O1O3S1r!s:$9CS1sQ1iO4Q1mO7g01@8S1t!t17f3O6S1uO7S1vQ!u7&g01K!u98Q!u4VQ1lQ1sg01dQS1w!s7$i!u8'!{E$xO3S1y!ty&!sqByQ1jQ1x!sS&O7Q!uK:4O6O7O8O8g01:J!sI,fO2S1zg01:lf0f2Q1[Q1Dg01;^S1{O2!~8%g01<>f0f!zw${O3dg01<j!xk%f1O3O4S1|i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|_$5i264__p!s4%6i274__p2!s4$7!|-+Q!#:?$!z-$}Q11!}3$<f1O2!#46$~g00;B!s?'LQ1Ff!#3~$S20!~i%2!w%%O2f4!}g-!}m'5!s+$6!s+$7f0!so$>Q1HQ1Ff8!so&1!#5Q$2!#5x$!s|$f8!~^$f8f4f7O5i287__arith!u`$8i296__sat1!s6$9i2:!s6%0!s6$:!s<%Q1RQ1VQ1YQ1ZQ!~v$!uh$]!~Y$Q!~a&Q1`Q!~P&!y-Big01J:S22Q!yy$g01A\!s?$x!z%'!#7@&S23O3Q1yO3!z0+zQ1|!x5%!x%%!wx%!wp%!sb$CQ10f0Q1Fg00F`!#7L,O2Q1Ff!w+'O3!vv%f0f8O!ut%8!ud%!up/O6!sw%Q1QQ1A!#83&24O3g01e4!s@$Ff5!s=&!tO+DQ1IQ1Jf6!#9=,26O3!#:}$Q1@!s_%Q25!ub/7!se-Ef0!sb/8Q!se2Dg01ePS29!sT$CQ1Df0!sJ$i2;1b!sO$;g01f0S2:!sI$Jf5!sw/;Q29!t=$!ya%!tC%Jf1f0O2Q29O3g00cnS2<!vo&2!|Z$1S2=!zS%Q!s@+1f0O3O!sj-2f1!sj&!#:i%2>Q2=!sF,3!}b$!sF,g01fL!tH%f0n20010!s#$12!s-%0i2<1y!uI$<i2=1x!s1$=S2?!u7&2>!x9$<!s+$=S2@f0!w@,!zz8g01DJQ1^g01Djg01EV!s;%GgS2A!s1%HPg01HoS2BO1O2g01F!#7|%Fh!za0Q!sW$Q2BO2O3!y,$INO2!|''O3!|,8!#7V9n!#7z,JaS2C!#7fUiQ22!|U'!x],D!#7'&6S2EO8!|UF}!xM'!sm+3g01KES2F!#4K4f0f:f6O2!|U<3i2>1H!s3$>O4Q1EQ27!tn/Gg01fmS2H!y=&2G!y7$Q1!#Bv'Q1FQ1Ff6!#CB1S2I!#6+&!sS/27!#8n&!t:$I!#Cd,!z70gHS2J!tZ0!yF5!#8/&!#5E=!x>:!#=:'!wzA2DQ1s!#5b$Q1yQ23O3S2K!wx'!wsB!#:4$!tr'1Q1=f!#8V%!vW11!vW2!#DC/!#9T%!#Fd$9!#Ei$2Lf9f8O3!xB<4O6Q1A!v[$H!|0$ghS2M!s6%!vdo!{|+!w-G!#A%ZQ!w7+!wrBK!#@c1O8!whQ}Q1~!#>E-Q2!#;6/N!#>K%N!#:E%!#>G:f0Q!wg$5f8O4!},=!wi$!#:>%f0O6!}8%i2?1N!te$?f!u]$2Q1Lf3O2!#:8$f!#:v$!#:f&2;!#9p&g01hKS2Of4!#M~%M!#3'%!s6$3S2PQ2<Q2P!|V%!sC'5!sC&Q!sC$QO!#8y'!#NQ%f6!#NI<26!#N:$!so$6!so&R!#</&L!s+$?Q1N!sy3!#OD>K!#>9%?i2@2Hp!s2$@i2A1p!u\$A!#CD'!u[&T!|]&L!s6&[!#:f$!s7$4!|\-012?!s+$@f7f0f6f3O8i2B1E!s;$B!w0$2<Q2RO1!#>@'f7!xk/S!w>,28Q1Jf8!t0-!#><&2Of!#4]/!w,'!s;,3S2T!t8$T!sH18!sH/U!sH$U!wT0Ff9Q!#X30!s0&Jf9!tX/!wX+9!sx/V!uL'!#3~&!wb'!#?'+!x/$!tA23!ux/W!tD/P!wo&B!wu%!wo%!wj4!sV,>!tI,;!#F~$2!wk0!tW+!sN,!t]&!xA+!s>'!xF2B!xL0:f0f9!xN$9i2C2E!#J8$C!xO+V!xO&DQ!#B}01Jf;!x?4;Q!#C#':!ty/9Q2?Q2@f0!sZ,!#UF$!#<1+1Ff:!v[/X!sf,S2YQ!#<;+Y!#<;5f;!sa/Z!#<37XO!#<3-Z!tm0!#<3&Q2JQ!tH/!#JJT!#7{82E!#8EB!#AU]l!#AE,[!#9UC!#93D!#Tk'S2\!#>2Ui!#>2%]!#>2'!#9LD!#31&0!#JG,3Q!#B{&!sA&!{H%!s<-O!xN0W!#9V3!#CX->f4f7f:!#9U&i2D!#P%$!tU%Di2E!s6%!tk%E!s<%O4O6!{u,i2F1si2G1ei2H1nn200112F00021112G1112!#DD$FQ1AQ2S!#7S$2M!s1%!#?+m!xUE!x$/!#YFPu!z2D1jQ1r!#>q'S2^!#@?f]!#@?H]!#@?5!#@AP!y|'!ya1NQ11f3!#eL%!#6n%!#@e&2W!#76$2W!#@U8!#EN52Q1<f;O2f;!z5&5!z5%!#@X$!s+$!#@d,!#<A+!yj+1!yj624Q2M!#f%%!yam!y?D!xNE2\!yJH!#E=\2Q1Lf0!wZ$f2!#jU%!wk,O!w}&!#E9B!w\%8!#\/'4!wZD?!~U%I1l!w_3I!s'$!w_%g01hkQ1qQ1BO1g01iUf1O!#Sm$jj!s1$!st%!#>+%o").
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
