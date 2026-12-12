(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzDeflCalls GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzCompKitB () := KReplay.lz_vm "##kkI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C!t?g;GzContracts5gz_ok!tC,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!tz?1C!v;n5s_ain!sxo6g_strm!sypx_have!syo3g_x!wH>t!sB<3pow!we@2!sD=8positive!sKI3!sKG1!w/rnex!us>mul!yBsize!t>=opp!}Pt7POS_MAX!|Upx_pos!tyt6in_int!w9rmod!|Zp4g_fd!trrwa!umq8g_direc!s{p5g_how!sxo7g_star!ttseof!wfrpast!uorleve!#3do:g_strategy!tyrrese!}Lsskip!#>m72eq!#@-i!t;-ee!#@&29Datatypes4bool!#@/=3eqb!z_srr!uXps_nou!whqs_aoutC!#CW7no!{sqGZ_READ!#7Kozle!#Cnpb_data!trpg_in!{j9or!{jq5g_out!t:,5Lists7ListDef6Forall00C!|2;3snd!|O=list!}jtpath!#4vqagain!~F=subK!#L/;1!s^<>pow_pos_nonneg!x?84True!#3j=:pow!sf&K!#5k:1!wG<:comparison!t2>7!sL%eK!x6A1I4!sg&9micromega:ZM!s1';!s|%!wS$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!z|?uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z<@CZ!sT$Checker_soundK!#=o@1!sxA=!sx0C!zp<4find!w5I5!w5E7!#SZ=N02!|e@3!sD@!yLF!tnF6!sIE4!#3NA!u;7!#3N:2!vwD5Psatz!tf8!sO8!{6=3nat!sEC1!u2N1!taK4!vr>3Pol01!#Y_?3!}8F7!z_I1!#:B75False!#=^p:in_advance!#cjq_z00C:!syc4GzBW:GzCompKitB7!s/&2ck!t'}7ck_sam!#W;o5set_z!#Afoout_put!u~}6ck_adv!y/o6gz_src!#Gcqs_src".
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
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.

(** A stream's state depends only on its private part and its allocations. *)
Hypothesis Hzrd_keep : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law bsegs addr zri iblocks.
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
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  0 <= s_ain (g_strm g) ->
  keeps bsegs (gz_fp addr dblocks iblocks g) m m' ->
  (forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs)) ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g Hrel Hain0 Hk Hu.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Hblk : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (gz_fp addr dblocks iblocks g))
    by (left; reflexivity).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { apply (rw_cells_agree bsegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| exact Hblk| lia|].
    rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  split.
  { apply (rw_cells_agree bsegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| exact Hblk| unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. destruct (Hfi Hs) as (p & Ep & ->). specialize (Hin Hs).
      apply (u8arr_agree bsegs m m' _ _ Hin).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      apply (keeps_agree_iv bsegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Hol. destruct (Hfo Hol) as (p & Ep & ->). specialize (Hout Hol).
      apply (u8arr_agree bsegs m m' _ _ Hout).
      assert (Hi : In (addr p, addr p + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen (b_data (g_out g)))); apply in_owned_out;
            [destruct Hol as [Hs _]; exact Hs| exact Ep]).
      apply (keeps_agree_iv bsegs _ m m' _ _ _ _ Hk Hi); [lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - intros Ha. specialize (Huser Ha). destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact Huser|].
      destruct Huser as (ua & Eni & Hu8 & Hsep & Hua & Hub & Hoff & Hob). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree bsegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      change (Z.of_nat (length bs)) with (zlen bs).
      apply (Hu bs off ua eq_refl Ha Hua ltac:(lia)).
      unfold zs_head in Hzs. rewrite <- Eni.
      exact (rw_cells_prefix bsegs _ _ [C8 (Z_to_bv 64 ni)] _ Hzs).
    - apply (u8arr_agree bsegs m m' _ _ Hpath).
      assert (Hi : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      apply (keeps_agree_iv bsegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. apply (u8arr_agree bsegs m m' _ _ (Hmsg p bs Em)).
      assert (Hi : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g))
        by (right; apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
      apply (keeps_agree_iv bsegs _ m m' _ _ _ _ Hk Hi); [lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. apply (rw_cells_agree bsegs m m' _ _ Hj).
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
  user_src bsegs m sp file g -> agree_on m m' (file + GZ_OFF_STRM) 8 -> user_src bsegs m' sp file g.
Proof.
  intros m m' sp file g H Hag bs off ua E1 E2 E3 E4 Hb. apply (H bs off ua E1 E2 E3 E4).
  eapply bytes_at_agree; [exact Hb|]. intros x Hx. symmetry. apply Hag. rewrite length_le8 in Hx. lia.
Qed.

(** ... and a stretch that changes nothing above [sp] keeps it. *)
Lemma user_keep_premise : forall m m' sp file (g : G),
  user_src bsegs m sp file g -> (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x) ->
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
     rw_cells bsegs m (file + GZ_OFF_STRM) [C8 (Z_to_bv 64 (ua + off))] -> agree_on m m' ua (zlen bs).
Proof.
  intros m m' sp file g H Hab bs off ua E1 E2 E3 E4 Hc.
  pose proof (rw_cells_bytes_at bsegs _ _ _ Hc) as Hb. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  pose proof (H bs off ua E1 E2 E3 E4 Hb) as Hsp.
  intros x Hx. apply Hab. lia.
Qed.

(** Eight bytes read one word. *)
Lemma le8_bytes_unique : forall m A v w, bytes_at bsegs m A (le8 v) -> bytes_at bsegs m A (le8 w) -> v = w.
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
Lemma bytes_at_lsub : forall m A l off n, bytes_at bsegs m A (gz_bytes l) -> 0 <= off -> 0 <= n -> off + n <= zlen l ->
  bytes_at bsegs m (A + off) (gz_bytes (lsub l off n)).
Proof.
  intros m A l off n Hb Ho Hn Hl. unfold lsub, zlen, gz_bytes in *.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in Hb. rewrite map_app in Hb. apply bytes_at_app in Hb.
  destruct Hb as [_ Hb]. rewrite length_map, length_firstn in Hb.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length l))) with off in Hb by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma bytes_at_firstn : forall m A (l : list Z) k, bytes_at bsegs m A (gz_bytes l) -> bytes_at bsegs m A (gz_bytes (firstn k l)).
Proof.
  intros m A l k Hb. unfold gz_bytes in *. rewrite <- (firstn_skipn k l) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

(** The [avail_in] bytes at [next_in]. *)
Lemma avail_bytes : forall m g inp outp ni nxt start skip no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni -> g_size g <> 0 -> s_ain (g_strm g) <> 0 ->
  0 <= s_ain (g_strm g) -> bytes_at bsegs m ni (gz_bytes (in_avail g)).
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
  ltac2:(KReplay.run1z (kr_t_GzCompKitB ()) [] "#3y7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g0000p,3ptrp,2DSp,2ISO3g001CS10g001aS11!sH3f1O4g0038S12g003SS13g003oS14f1O2S15Q13f1g004MS16!s`,g005_S17!sx42O4O3O2O2Q1!s%%3Q14g0072S18g008ES19!s\43O4S1:O1S1;O2g009US1<Q1;g00:1S1=g00:NS1>g00:lS1?g00;QS1@O1O1S1AQ!s@$<6S1BQ!s%,!sD&C!s,%DO1S1EO2S1F!tm6<[S1GQ!tQ%HO!s>%Hg00=nS1IQ1Ag00>KS1J!u09KO2S1L!s}0g00?^S1Mg00@;S1NO1g00ATS1O!t4&P!t4&PQ1N!s`&g00BfS1Qg00D>S1R!t;9SO1!t1$Qg00EQS1T!sM7!sJ&!uW&Q1KO2Q1<Q1KQ!uu4>Q1?!s%'!vQ$O1S1UO1S1Vg00FbS1W!tW9X!u8&X!sj1!s%5BQ!wD%Y!t+%!s$1S1Z!t_+Qg00H5S1[!t?9\!up-IJS1]!upEg00J\S1^!sw9_!v4&_Q1=Q!y]$Q1YO1S1`O2S1a!tf0L0S1b!t?>Qg00MBS1c!sJBNUS1d!sJBOiS1e!sJBQ@S1f!uwHRTS1g!uw9h!uw&hQ!ud+g00SgS1iQ10g00TAS1j!sb7g00UTS1k!sM%V4S1l!sm$4O2!z/$>!yc$n010!s#$20000O3!u4+VQS1m!zwG!#3z,Q!#3u5!u<$nO3S1o!uA&o!x:-!z=%U!y}%pO1S1qO2S1r!~_6WcS1s!t:/!s{$t!{I&tQ!~=1!s^,Y6S1u!s^4v!t[&vQ!t;%g00ZIS1wQ!vv$Q1Sg00ZbS1xO3S1yO1!su$u!uaA4O4S1zO3S1{Q1I!uY$J!sK9|O2S1}O2pB1000!u+&!tJ+KQ14O3O1S1~Q!xU'\6S20!s1%]GS2!#8w%g00^ZS22!t47!v+%IQ!xp$Q1lQ!#4]54O4S23Q1xO2S2!y&+Q1A!y,1Q1|O2O3!t|%!v}'~g00_kS25Q1y!u0'\!u0%!tH$!s8$!u&$Q!t}-`ES26!t}E24!y8'!zb4!t[3g00aWS27!tO$!tl%<Q14f!vu$<f0!#5R0p!#5-'2O2i201cpB0120S28g00b8S29!tz+bUS2:Q10O1g00c5S2;!{v83S2<!|G&<!ug'<O2Q1qO!|Z&dHS2=!|Z9O2!s$Q!}218Q!#=A5!xC$>O1S2?!{K%2?!#9J44Q1GQ!sL%@!|Q%2@Q1}!sL2MQ1NO1Q1O!sQ&A!sQ&A!#;Y+Q1QQ23!#5M&Q!#;354!#3:4|!}4&|!tg5VQ!#:l5!uI$B!tK&BQ!#:/-Q!#:&5!sU$C!tb,]!tbG^!sm9D!vb&DQ!#9e-Q!#9`5!sz,QQ!#9[5!sE0d!sEAe!sEAf!uFGg!uF9E!uF&E!uF/!}t%j!sX7!#3F+2E!#93HQ!#9-54!#;<5e\S2F!#961zO3f3O2S2G!tu&GQ!#8[4Q!#8V0zO3S2!#DA%2H!{'2!sY+{!z1&{!sw+!#6n&!#5W$3S2I!#85H5O4O3!#8/<5O4S2JO2!#8+:|!#8+&2K!#5{7Q!#7u55!#7uH5O4!#7r%L!#7r<!tj$!#7r02KQ25Q2I!t^'C!#7m@Q!#7h5!tp42L!#7h<!tQ3!#7c$28Q!#6{&Q!#6v%Q!#6q54!#6q$M!#6q2MO!#6q'Q!#6l54!#6lVO2f1!yZ-!#6m75O4O1S2N!zo&N!#6j9!s`66O4S2OO1S2!#K1%2P!ym=!sS$QO2S2RO!#7K;!ss$S!ss&S!#7K0!yF6!sz$T!#7b>6!#3^32Q!u_&Q!#7bI!t3$U!tb&U!#7bC!sU$V!#7b>6!#7bF!sm$W!ty&W!#7bC6!#7b@6!#7b@6!#7b@6!#7b@6!#7bF!uF$X!uF&X!#7bF6!#7b/X!#7b\!tn6!#IjA!t{$YO3S2Z!u$&Z!#7mC!sV%[!y>&[Q!{M1!sY+u!sY4\!t1&\!#8#4T!#8#%]!#8#H7O4S2^O3S2_!}>=!sK$`O2S2a!#8092Q!#80'b!#80K7!#80H!tL$c!#83%d!#83=`!#834bQ25Q2]!ta'V!#83T!ts42d!#83=`!#83]6!#83$e!#832eO!#83?6O!#Gyc!#7P7!w=$fO1S2g!z_&gQ2aO!#7-;!sQ$h!sQ&h!#GS1c!#6o>7!#6o4`!{G&`!#6oI!t{$i!tK&i!#6oC!sU$j!#6o>7!#6oF!sm$k!ty&k!#6oC7!#6o@7!#6o@7!#6o@7!#6o@7!#6oF!uF$l!uF&l!#6oF7!#6o/l!#6o\7!#6o@!#4Q$m!ti&m!#6XD!sV$n!y#&n!zw2!y}+!#_Q%2_!#6F4c!#6F%o!#6FH8O4S2pO3S2q!#6F<!sK$rO2S2s!#6F:`!#6F't!#6FK8!#6FH!tL$u!#6F%v!#6F=r!#6F4tQ25Q2o!ta'j!#6FT!ts42v!#6F=r!#6F]7!#6F$w!#6F2wO!#6F?7!#6FT!z>1!#GP7!w;$xO1S2y!z&&y!#W?:!sL$z!zq&zQ2sO!#6j;!sQ${!sQ&{!#6j1u!#6j>8!#6j4r!tg&r!#6jI!uI$|!tK&|!#6jC!sU$}!#6j>8!#6jF!sm$~!ty&~!#6jC8!#6j@8!#6j@8!#6j@8!#6j@8!#6jF8O4S3!#`>$Q30!#6jF8!#6j-30!#6j\!xr6!#W:12pO3f7O2S31!tp&1!#6qDpO3S3!sI$3Q32!z~2!t8+q!x1&q!#6q4u!#6q$33!#6qH9!#W:@9O4S34O2S35!#6k:r!#6k&36!#6kK9!#6kH9!#W=&37!#6h<34!#6h336Q25Q33!t^'}!#6hT!tp437!#6h<!tQ3!#6hO8O4O3S38!#6h138O!#6h?8O!#W=X0!z8-!#F179O4O1S39!zB&9Q35O!#6B:!se6:!se%:!se&:!#VJC:O4S3;!#6m>:!~i5J!sm9<!|w&<!#7+I!s[$=!ty&=!#7+C!sU$>!#7+>:!#7+F!sm$!#k%%3?!#7+C:!#7+@:!#7+@:!#7+@:!#7+@:!#7+F!uF$@!uF&@!#7+F:!#7+/@!#7+\!tn6!#VaA!t{$AO3S3B!u$&B!#7<C!sV%C!y>&C!#6,%3<!|a%!s^'!sa+u!sa4!#lz%3D!#7V33;!#7V%E!#7VH;O4S3FO3S3G!#7\<!sK$HO2S3I!#7\93<!#7\'J!#7\K;!#7\H!tL$K!#7_%!#gv=3H!#7_4JQ25Q3E!tt'>!#7_T!ts43!#gv=!tQ3!#7_O:!#7_$!#gv23!#gvA:O!#GI^!#6z?;!#6z$N!zg&N!#6z03K!#6c>;!|X43H!zt&H!#6LI!xg$O!tK&O!#6LC!sU$P!#6L>;!#6LF!sm$!#h&%3Q!#6LC;!#6L@;!#6L@;!#6L@;!#6L@;!#6LF!uF$R!uF&R!#6LF;!#6L/R!#6L\;!#6L@!#3~$S!ti&S!#65D!sV$T!y#&TQ3IO!#6,53!#wX%3G!#5s4K!#5s%U!#5sH<O4S3VO3S3W!#5s<!sK$XO2S3Y!#5s:H!#5s'Z!#5sK<!#5sH!tL$[!#5s%\!#5s=X!#5s4ZQ25Q3U!tt'P!#5sT!ts43\!#5s=X!#5s];!#5s$]!#5s2]O!#5s?;!#5sR!z<1!#V<7!w9$^O1S3!#]@%3_!#V<9!sL%`!zo&`Q3YO!#6|:!sQ%a!sQ&a!#6h1[!#6h><!#6h4!#qV%3X!#6hI!uI$b!tK&b!#6hC!sU$c!#6h><!#6hF!sm$d!ty&d!#6hC<!#6h@<!#6h@<!#6h@<!#6h@<!#6hF!uF$e!uF&e!#6hF<!#6h/e!#6h\!tn5!#V<23VO3f;O2S3f!tp&f!#6oDVO3S3!#n$%3g!z~2!z++!#z|%3W!#6o4[!#6o%h!#6oH=!#V<@=O4S3iO!$-P:3X!#6f'j!#6fK=!#6fH=!#V9'k!#6c=i!#6c4jQ25Q3h!tq'c!#6cT!tp43k!#6c=i!#6c]<!#6c$l!#6c2lO!#6c?<O!#V9a!#E[?=O4O1S3m!zD&m!#UWC>O4S3n!#60>>!~+5J!sm9!$Ia%3o!#6GI!s[$p!ty&p!#6GC!sU$q!#6G>>!#6GF!sm$!#gX%3r!#6GC>!#6G@>!#6G@>!#6G@>!#6G@>!#6GF!uF$s!uF&s!#6GF>!#6G/s!#6G\!tn6!#UWA!t{$tO3S3u!u$&u!#6WD!sV$v!y>&v!#UW&o!|#%!s^'!sa+u!sa4w!t9&w!#6q4n!#6q%x!#6qH?O4S3yO3S3z!#6w<!sK${O2S3|!#6z:o!#6z'}!#6zK?!#6zH!tL$~!#6}$40!#6}={!#6}4}Q25Q3x!tt'q!#6}T!ts440!#6}={!#6}]>O4O3S41!#6}141O!#6}?>O!#FbVQQ3~!#5z>?!{o43!$EP%3{!#5cI?O4S4!sN$3Q42!#5cC!sU$3!#5c>?!#5cF!sm$!~]$<Q44!#5cC?!#5c@?!#5c@?!#5c@?!#5c@?!#5cF!uF$5!uF&5!#5cF?!#5c-45!#5c\?!#5c@3yO3S46!ti&6!#5LD!sV$7!y#&7Q3|O!#5D53z!y}&z!#524!~c$3S48!#52H@O4S49O3S4:!#52<!sK$;O2S4<!#52:{!#52&4=!#52K@!#52H!tL$>!#52%?!#52<4;!#5234=Q25Q48!ta&43!#52T!ts44?!#52<!tQ3!#52O?!#52$@!#522@O!#52??!#52P!z:1!#Tl7!w7$AO1S4!#kv%4B!#Tl9!sL%!#kl%4CQ4<!sL2!#F5+!sQ%D!sQ&D!#Ey04>!#6f>@!|r44;!tg&;!#6fI!uI$E!tK&E!#6fC!sU$F!#6f>@!#6fF!sm$!#_R%4G!#6fC@!#6f@@!#6f@@!#6f@@!#6f@@!#6fF!uF$!#hq%4H!#6fF@!#6f/H!#6f\!tn5!#Tl249O3f?O2S4I!tp&I!#6mC!#5P$J!y-&J!z~2!z++:!sw&:!#6m3!#4F$3S4K!#6mHA!#Tl@AO4S4LO!#Tl:4;!#6d'M!#6dKA!#6dH!tI$N!#6d%O!#6d=L!#6d4MQ25Q4!$]y&4F!#6dT!ts44O!#6d=L!#6d]@!#6d$P!#6d2PO!#6d?@O!#To[QQ4N!#55>B!}15J!sK7S4!#q%%4!$Z,J!s[$R!{D&R!#5LC!sU$S!#5L>B!#5LF!sm$T!ty&T!#5LCB!#5L@B!#5L@B!#5L@B!#5L@B!#5LF!uF$U!uF&U!#5LFB!#5L/U!#5L\!tn6!#SqA!t{$VO3S4!#bQ%4W!#5\D!sV$!%+o%4X!#4M%4Q!{%%!s^'!sa+u!sa4Y!t9&Y!#5v3!#3o5!v;$xO3S4Z!#62HCO4S4[O3S4\!#68<!sK$]O2S4^!#6;:!$ZI'4_!#6;KC!#6;H!tL$`!#6;%a!#6;=]!#6;4_Q25Q4!#uL&4S!#6;T!ts44a!#6;=]!#6;]B!#6;$b!#6;2bO!#6;?BO!#EyT!#6%7C!{v44]!z:&]!#5jI!wq$c!{R&c!#5jC!sU$d!#5j>C!#5jF!sm$!#o^%4e!#5jCC!#5j@C!#5j@C!#5j@C!#5j@C!#5jF!uF$!#p4%4f!#5jFC!#5j/f!#5j\C!#5j@!#30$g!ti&g!#5SD!sV$!$`N%4hQ4^O!#5K54!$hH%4!$hH4!~V%3S4i!#4}HDO4S4jO3S4k!#4}<!sK$lO2S4m!#4}:]!#4}'n!#4}KD!#4}H!tL$o!#4}%p!#4}=l!#4}4nQ25Q4i!tt'd!#4}T!ts44p!#4}=l!#4}]C!#4}$q!#4}2qO!#4}?C!#4}N!z81!#Sv7!w5$rO1S4!#l?%4s!#Sv:!sL$!%:f%4tQ4m!sL2!#Sv,!sQ$u!sQ&u!#Sv1o!~`,T!wG8!#6d1!$dK%4l!#6dI!uI$!#l'%4v!#6dC!sU$w!#6d>D!#6dF!sm$x!ty&x!#6dCD!#6d@D!#6d@D!#6d@D!#6d@D!#6dF!uF$!$^~%4y!#6dFD!#6d/y!#6d\!tn5!#Sv3jO3fCO2S4!#bl%4z!#6kDjO3S4!$`O%4{!z~2!z++!$mq%4k!#6k4o!#6k%|!#6kHE!#Sv@EO4S4}O!#Sv;l!#6b'~!#6bKE!#6bHE!$%d&5!#qe=!tj$!#6_1~Q25Q4|!tq'w!#6_T!tp45!#qe=!tQ3!#6_ODO4O3S5!#qe25!#qeADO!#Ss]!#5#5E!|{5!xz5FO4S5!v5$<Q52!#5>I!s[$3!{6%53!#5>C!sU$4!#5>>F!#5>F!sm$!#oV%55!#5>CF!#5>@F!#5>@F!#5>@F!#5>@F!#5>F!uF$!#p3%56!#5>FF!#5>-56!#5>\!tn6!#ShA!t{$7O3S58!u$&8!#5NC!sV%!$`-%59!#4?%5!zv&!s^'!sa+u!sa4!#b`%5:!#ShFF!#Sh&5;!#5|HGO4S5<O3S5=!#6&<!sK$>O2S5?!#6,952!#6,&5@!#6,KG!#6,H!tL$A!#60%B!#60<5>!#6035@Q25Q5;!tt'4!#60T!ts45B!#60<!tQ3!#60OF!#60$C!#602CO!#60?FO!#EiZ5>!yq&>!#5II!wP$!#q~%5D!#5IC!sU$E!#5I>G!#5IF!sm$F!ty&F!#5ICG!#5I@G!#5I@G!#5I@G!#5I@G!#5IF!uF$!#ry%5G!#5IFG!#5I/G!#5I\G!#5I@!~g%!#rD%5H!#52D!sV$I!y#&IQ5?O!#5&55=!sw&=!#4p3!~5%3S5J!#4\HHO4S5KO3S5L!#4\<!sK$MO2S5N!#4\:>!#4\'O!#4\KH!#4\H!tL$P!#4\%Q!#4\=M!#4\4OQ25Q5!$fa&5E!#4\T!ts45Q!#4\=M!#4\]G!#4\$R!#4\2RO!#4\?G!#4\L!z61!#SE7!w3$SO1S5!#n3%5T!#SE9!sL%!%J~%5UQ5N!sL2!#SE+!sQ%V!sQ&V!#SE05!$d1,T!wE8!|n15M!tg&M!#6bI!uI$W!tK&W!#6bC!sU$X!#6b>H!#6bF!sm$!#l:%5Y!#6bCH!#6b@H!#6b@H!#6b@H!#6b@H!#6bF!uF$!%Jt%5Z!#6bFH!#6b/Z!#6b\!tn5!#SE25KO3fGO2S5[!tp&[!#6iDKO3S5\!y-&\!z~2!z++L!sw&L!#6i4P!#6i%!%LTII!#SE@IO4S5^O!#SE:5M!#6`'!#q$LI!#6`HI!#SE'`!#6]=^!#6]4_Q25Q5!%LH&5X!#6]T!tp45`!#6]=^!#6]]H!#6]$a!#6]2aO!#6]?HO!%,>c5^!yZ&^!#4`IJO4S5!$ce%5!$ceD!sU$!$ce?J!#4`F!sm$!$ce%5!$ceDJ!#4`@J!#4`@J!#4`@J!#4`@J!#4`F!uF$!#s,%5!$ceGJ!#4`/!$ce]!tn6!#RgA!t{$fO3S5!#p|%5!#p|D!sV%!#p|%5h!#3a<!t'$i!zW%!su'!sx+u!sx4j!tP&j!#R~FJ!#R~'k!#5]HKO4S5lO3S5m!u$=!sK$nO2S5o!#5f:i!#5f'p!#5fKK!#5fH!tL$q!#5i%r!#5i=n!#5i4pQ25Q5k!tt'!$dnU!ts45r!#5i=n!#5i]J!#5i$s!#5i2sO!#5i?JO!#EHV!#5@7!w0$!#q9%5t!#5@C!sU$u!#5@>K!#5@F!sm$!&,_%5v!#5@CK!#5@@K!#5@@K!#5@@K!#5@@K!#5@F!uF$!$_I%5w!#5@FK!#5@/w!#5@\K!#5@@!~G%!#sL%5x!#5%D!sV$y!y#&yQ5oO!#4b55!%Yz%5m!#Bs4q!#4<%z!#4<HLO4S5{O3S5|!#4<<!sK$}O2S5~!#4<:n!#4<&60!#4<KL!#4<HLO4S61!#4<$62!#4<=!#oF460Q25Q5z!tt'u!#4<T!ts462!#4<=!#oF^KO4O3S63!#4<163O!#4<?K!#4<J!z41!#R\7!w1$4O1S6!#m#%65!#R\9!sL%6!zg%66Q5~!sL2!#R\+!sQ%!$\5%67!#R\061!~\,T!wC8!|l15}!{a&}!#DzI!uI$8!tK&8!#6`C!sU$9!#6`>L!#6`F!sm$!#k-%6:!#6`CL!#6`@L!#6`@L!#6`@L!#6`@L!#6`F!uF$!$X6%6;!#6`FL!#6`-6;!#6`\!tn5!#R\3{O3fKO2S6!%N~%6<!#6gD{O3S6!%Ny%6=!z~2!z++!&8>%5|!#6g3!#4@$3S6>!#6gHM!#R\@MO4S6?O!#R\;}!#6^'!#otLM!#6^HM!#R\&6A!#6[<!tj$!#6[1@Q25Q6>!v/'9!#6[T!tp46A!#6[<!tQ3!#6[OL!#6[$B!#6[2BO!#6[?LO!#R\a!#4B7!x[$!$c/%6C!#4BCNO4S6D!#4B>N!#4BF!sm$!&<4%6E!#4BCN!#4B@N!#4B@N!#4B@N!#4B@N!#4BF!uF$!#q|%6F!#4BFN!#4B/F!#4B\!tn6!#R>A!t{$GO3S6!#os%6!#osD!sV%!#os%6I!#3C<!t'$J!z9%!su'!sx+u!sx4!&ZP%6K!#R>FN!#R>&6L!#5?HOO4S6MO3S6N!u$=!sK$OO2S6P!#5H96J!#5H'Q!#5HKO!#5HH!tL$R!#5K%S!#5K=O!#5K4QQ25Q6L!tt'D!#5KT!ts46S!#5K=O!#5K]N!#5K$T!#5K2TO!#5K?NO!#E$N!#4a7!w$$U!#4a>O!#4aF!sm$V!zm&V!#4aCO!#4a@O!#4a@O!#4a@O!#4a@O!#4aF!uF$!$^J%6W!#4aFO!#4a/W!#4a\O!#4a@!}h%!%Jf%6X!#4JD!sV$YO!#4J$YQ6PO!#4'56!&E3%6N!#Av4R!#3]%!$__IPO4S6[O3S6!$__=!sK$]O2S6!$__:6O!#3]'!#m]LP!#3]H!tL$!$__%6!$__=6!$__46_Q25Q6!$__&6U!#3]T!ts46!$__=6!$__^O!#3]$!$__26!$__AO!#3]H!z21!#Q]7!w/$cO1S6!#ku%6d!#Q]:!sL$e!ze&eQ6^!sL2!#Q],!sQ$f!sQ&f!#Q]1`!~Z,T!wA8!|j16!$a@%6!$a@J!uI$!%N8%6g!#DAC!sU$h!#6^>P!#6^F!sm$i!ty&i!#6^CP!#6^@P!#6^@P!#6^@P!#6^@P!#6^F!uF$!#l,%6j!#6^FP!#6^/j!#6^\!tn5!#Q]26[O3fOO2S6!$Pa%6k!#6eD[O3S6l!y-&l!z~2!z++!$aG%6!$aG4!#4>$3S6m!#6eHQ!#Q]@QO4S6nO!#Q]:6!$a>'6o!#6\KQ!#6\HQ!#Q]'!$a;=6!#nP46oQ25Q6m!tq'h!#6YT!tp46!$a;=6!#nP^P!#6Y$!$a;26!$a;APO!$QZ^[!ug8!#3b=R!#3bFRO4S6!%Q[%6!%Q[DR!#3b@R!#3b@R!#3b@R!#3b@R!#3bF!uF$!$dB%6!%Q[GR!#3b/!%Q[]!tn6!#P}A!t{$tO3S6!%Q[%6!%Q[D!sV%!$dV%6v!~c=!t'$w!yY%!su'!sx+u!sx4!#od%6x!#P}FR!#P}'!&zZISO4S6zO3S6!&zZ=!sK$|O2S6!&zZ:6w!#4h'!$_DLS!#4hHSO4S70!#4k$71!#4k=!&zK46~Q25Q6!&zF'[!vO9!#5#R!u/471!#5#=|!#5#]RO4O3S72!#5#17!tL$!#5#<RO!#DZL!#4Q7S!#4QF!w_$3!z]%73!#4QCS!#4Q@S!#4Q@S!#4Q@S!#4Q@S!#4QF!uF$!%Ri%74!#4QFS!#4Q-74!#4Q\S!#4Q@!}X$7!#s[%75!#4:D!sV$!#se%76Q6!&ur76!%WH%6!&ur4!|~%3S77!#3MHTO4S78O3S79!#3M<!sK$:O2S7;!#3M:!&u{'7<!#3MKT!#3MH!tL$=!#3M%>!#3M<7:!#3M37<Q25Q77!#3M<S!#3MV!u/47>!#3M<!te3!#3MOS!#3M$?!#3M2?O!#3M?S!#3MF!zD1!#Q#7!wA$@O1S7A!{%&A!#Q#9!sL%!''x%7BQ7;!sL2!#Q#+!sQ%!#lu%7C!#Q#07=!~l,T!w?8!||17!#yc%7:!#Q#I!uI$!$^x%7!$^xD!sU$!$^x?T!#6pF!sm$!#kz%7!$^xDT!#6p@T!#6p@T!#6p@T!#6p@T!#6pF!uF$!$^x%7!$^xGT!#6p/!$^x]!tn5!#Q#278O3fSO2S7!#n2%7!#n2D!#5Z$!#n2%7I!z~2!z++9!sw&9!#6w4=!#6w%!$_#IU!#Q#@UO4S7KO!#Q#:7:!#6n'L!#6nKU!#6nHU!#Q#&7M!#6k=K!#6k4LQ25Q7!$^s&7!$^sU!tp47M!#6W=K!#6W]T!#6W$N!#6W2NO!#6W?TO!#Q#^]!ug8!#3CCVO4S7O!z8&O!#3CCV!#3C@V!#3C@V!#3C@V!#3C@V!#3CF!uF$P!uF&P!#3CFV!#3C/P!#3C\!tn6!#P`A!t{$QO3S7!&DJ%7R!#3SD!sV$!'1M%7S!~D=!t'$T!y:%!su'!sx+u!sx4!%Qv%7U!#P`FV!#P`&7V!#4@HWO4S7WO3S7X!u$=!sK$YO2S7Z!#4I:T!#4I'[!#4IKW!#4IH!tL$\!#4L%]!#4L=Y!#4L4[Q25Q7V!#D9<V!#D9V!u/47]!#4`=Y!#4`]V!#4`$^!#4`2^O!#4`?VO!#D9S^!w>9!&CL%7_!#40CW!#40@W!#40@W!#40@W!#40@W!#40F!uF$!'',%7`!#40FW!#40/`!#40\W!#40@!}7%a!ti&a!#3qD!sV$!$a&%7bQ7ZO!#3R57!#{#%7X!#@F4\!#3+%c!#3+HXO4S7dO3S7e!#3+<!sK$fO2S7g!#3+:Y!#3+'h!#3+KX!#3+H!tL$i!#3+%j!#3+=f!#3+4hQ25Q7c!#3+<W!#3+V!u/47j!#3+=f!#3+]W!#3+$k!#3+2kO!#3+?W!#3+D!zB1!#P=7!w?$lO1S7!$So%7m!#P=:!sL$!'-a%7nQ7g!sL2!#P=,!sQ$o!sQ&o!#P=1i!~j,T!w=8!|z17!%X=%7f!#P=I!uI$!&@7%7!&@7D!sU$!&@7?X!#CxF!sm$!#mZ%7!#mZDX!#6n@X!#6n@X!#6n@X!#6n@X!#6nF!uF$!#mZ%7!#mZGX!#6n/!#mZ]!tn5!#P=3dO3fWO2S7t!tp&t!#6uDdO3S7!%TG%7u!z~2!z++!$m\%7e!#6u4i!#6u%v!#6uHY!#P=@YO4S7wO!#P=;f!#6l'x!#6lKY!#6lHY!#P='y!#6i=w!#6i4xQ25Q7v!tq'!&?YU!tp47y!#6U=w!#6U]X!#6U$z!#6U2zO!#6U?XO!$xSc!~|6!x[$!#g%%7{!~|DZ!~|AZ!~|AZ!~|AZ!~|AZ!~|GZO4S7!$V0%7|!~|GZ!~|0|!~|]Z!#Bl@!}?6!t{$}O3S7!'76%7~!#34D}O3S8!}K$3Q80!}}=ZO4S8!yG&!su'!sx+u!sx4!sL$<Q82!#OvFZ!#Ov&8!'3iI[O4S84O3S85!u$=!sK$6O2S87!#4&981!#4&&88!#4&K[!#4&H!tL$9!#4,$8:!#4,<86!#4,388Q25Q83!#Cp<Z!#CpV!u/48:!#4A<!te3!#4AOZO!wb$;!#4A18;O!#4A?Z!#CpI!#3Q7[!#3Q@[!#3Q@[!#3Q@[!#3Q@[!#3QF!y#$!$cT%8<!#3QF[!#3Q-8<!#3Q\[!#3Q@!|X%!%Gg%8=!#3:C!sV%>!#3:%>Q87O!~s68!#yQ%85!~a4!{~%3S8?!~MI\O4S8@O3S8A!~M=!sK$BO2S8C!~M;6!~M+D!~ML\!~MI!tL$E!~M&F!~M>B!~M5D!~M$?!~M=[!~MW!u/48F!~M>B!~M^[!~M%G!~M3G!~MA[!~MC!z@1!#O=7!w=$HO1S8!&B3%8I!#O=9!sL%!&B%%8JQ8C!sL2!#O=+!sQ%K!sQ&K!#O=08!#vp,T!w;8!|x18!&Kj%8B!#O=I!uI$L!tK&L!#O=C!sU$M!tb,]!tbF!#C?5!sm$!$U1%8N!#C?C\!#6l@\!#6l@\!#6l@\!#6l@\!#6lF!uF$!#nW%8O!#6lF\!#6l/O!#6l\!tn5!#O=28@O3f[O2S8!#n%%8P!#6sD@O3S8Q!y-&Q!z~2!z++!$%C%8A!#6s4E!#6s%R!#6sH]!#O=@]O4S8SO!#O=:8B!#6j'T!#6jK]!#6jH]!#O=&8U!#6g=S!#6g4TQ25Q8R!tq'M!#6ST!tp48U!#6S=S!#6S]\!#6S$V!#6S2VO!#6S?\O!#xT^b!ug8!~G>^!~GA^!~GA^!~GA^!~GG^O4S8!$eV%8!$eVG^!~G0!$eV]^!#B5@!|b6!t{$XO3S8!%XU%8Y!~WE!sV$Z!~W&Z!}H=!t'$[!x>%!su'!sx+u!sx4!$V_%8\!#N`F^!#N`'!%U0I_O4S8^O3S8!'z^=!sK$`O2S8!'z^:8[!#3M'!'z^L_!#3MH!tL$!'z^%8!'z^=8!'z^48bQ25Q8]!#C9<^!#C9V!u/48!'zr=8!'zr^^!#3d$!'zr28!'zrA^!#C9G!#307_!#30@_!#30@_!#30@_!#30F!x^$!#k'%8!&DBG_!#30/!&DB]_!#30@!|7%!%RD%8!%RDD!sV%!%RD%8hQ8aO!#>J6!#{\%8!'vD4!{]%3S8!&DBI`O4S8jO3S8!&DB=!sK$lO2S8!&DB:8!'vD'8!&DBL`!~+I!tL$!&DB%8!$b,=8!&DB48n!~+$i!~+=_!~+W!u/48!$bA=8!&DV^_!~+%!$bA28!$bAA_!~+A!z>1!#N=7!w;$rO1S8!#pP%8!&DH:!sL%!%R5%8tQ8!&DH<!sQ%!#o#%8!&DH18!&DH?`!|v48!&DH%8!&DHJ!uI$!$^p%8!&DHD!sU$!&DH?!tb5!#N=5!sm$!$_<%8!&DHD`!#Bt@`!#6j@`!#6j@`!#6j@`!#6jF!uF$!&DH%8!&DHG`!#6j/!&DH]!tn5!#N=3jO3f_O2S8!&DH%8!&DHD!#5T$!&DH%8{!z~2!z++!$re%8!&DH4!#4J$3S8!&DHIa!#N=@aO4S8!&DH<8!&DH'8!$d&La!#6hHa!#N=&9!&DH=8!%T$48~Q25Q8!&DH&8!&DHU!tp49!&DH=8!%T$^`O4O3S9!&DH29!&DHA`O!#N=^c!ug8!~$>b!~$Ab!~$Ab!~$GbO4S9!w:$<Q92!~$Gb!~$/92!~$]b!#Al@!|C6!t{$3O3S9!$da%94!~8D!sV%5!~8%9!#sV=!t'$6!ww%!su'!sx+u!sx47!tP&7!#MvFb!#Mv&9!'5-IcO4S99O3S9!'5-=!sK$;O2S9!'5-:9!#j1'9!'5-Lc!#3-H!tL$!'5-%9!'5-=9!'5-49=Q25Q98!#Bp<b!#BpV!u/49!'5B=9!'5B^b!#3E$!'5B29!'5BAb!#BpE!~g8c!~gAc!~gAc!~gG!x=$!#b=%9A!~gGc!~g0A!~g]c!~gA!{n%!#k-%9!'|jD!sV%!$e|%9CQ9!'/|79!$eU%9!&LB4!{<%3S9D!}cIdO4S9EO3S9F!}c=!sK$GO2S9H!}c;!'0,'9I!}cLd!}cI!tL$J!}c&K!}c>G!}c5I!}c$D!}c=c!}cW!u/49K!}c>G!}c^c!}c%L!}c3L!}cAc!}c?!z<1!#MS7!w9$MO1S9!#q-%9!+eF:!sL%!'{M%9OQ9H!sL2!#MS+!sQ%!+eZ%9P!#MS09J!~d,T!w78!|t19!$i}%9G!#MSI!uI$!#nb%9Q!#MSC!sU$R!tb,]!tbF!#MS5!sm$!'y:%9S!#MSCd!#5c-c!sEAd!sEAe!sEAf!uFGg!uF9!&DZ%9T!#6hFd!#6h/T!#6h\!tn5!#MS29EO3fcO2S9!$`A%9U!#6oDEO3S9!&F'%9V!z~2!z++!$sK%9F!#6o4J!#6o%W!#6oHe!#MS@eO4S9XO!#MS:9G!#6f'Y!#6fKe!#6fHe!#MS'Z!#6c=!'}@49YQ25Q9W!tq'R!#6OT!tp49Z!#6O=!'}@^d!#6O$[!#6O2[O!#6O?dO!#MS^d!ug8!}a>f!}aAf!}aGfO4S9!#pX%9\!}aGf!}a0\!}a]fO!#M4R!t{$]O3S9!&At%9^!}qE!sV$_!}q&!#r&=!t'$`!wX%Q!~82!#M40!sx$!$a=%9a!#M4Ff!#M4'b!~^IgO4S9cO3S9d!u$=!sK$eO2S9f!~g;!#h~'9g!~gLg!~gI!tL$h!~j&i!~j>e!~j5g!~j$b!#BO<f!#BOV!u/49i!~~>e!~~^f!~~%j!~~3j!~~Af!#BOC!~F8g!~FAg!~FG!wt$!#`k%9k!~FGg!~F0k!~F]g!~FA!{M%!#i\%9l!~/E!sV$!'|9%9mQ9fO!#<z6!%_+%9d!#<z4h!}B&n!}BIhO4S9oO3S9p!}B=!sK$qO2S9r!}B;e!}B+s!}BLh!}BI!tL$t!}B&u!}B>q!}B5s!}B$n!}B=g!}BW!u/49u!}B>q!}B^g!}B%v!}B3v!}BAg!}B=!z:1!#Li7!w7$wO1S9!#oZ%9x!#Li:!sL$!&@L%9yQ9!{E3!#Li,!sQ$!+k/%9z!#Li1t!~b,T!w58!|r19q!tg&q!#LiI!uI$!#m6%9{!#LiC!sU$|!tb,]!tbF!#Li5!sm$!&:^%9}!#LiChO!#Li?!sE0d!sEAe!sEAf!uFGg!uF9!$\l%9~!#6fFh!#6f/~!#6f\!tn5!#Li3oO3fgO2S:0!tp%:0!#6mDoO3S:1!y-%:1!z~2!z++p!ui&p!#6m4t!#6m$:2!#6mHi!#Li@iO4S:3O!#Li;!$hy%1S:4!#6dKi!#6dHi!#Li&:5!#6a<!tj$!#6a0:4Q25Q:!xr'9|!#6MT!tp4:5!#6M<!tQ3!#6MOhO4O3S:6!#6M1:6O!#6M?hO!#Li^e!ug8!}B>j!}BGjO4S:!#o+%:7!}BGj!}B/:7!}B]jO!#LJR!t{$8O3S:!%E^%:9!}RD!sV%!+m,%:!#pV=!t'$;!w9%Q!}q2!}F0!sx%!$`3%:<!#LJFj!#LJ&:=!~?IkO4S:>O3S:?!u$=!sK$@O2S:A!~H::!#gs':B!~HLk!~HI!tL$C!~K&D!~K>@!~K5B!~K$=!#B-<j!#B-V!u/4:D!~_>@!~_^j!~_%E!~_3E!~_Aj!#B-A!}}8k!}}G!wS$!#_A%:!&@bGk!}}0!&@b]k!}}A!{+%!#h2%:!,X+D!sV%!,X+%:HQ:AO!}G6:!+tu%:?!}54!zR%3S:!,X+IlO4S:JO3S:K!|y=!sK$LO2S:M!|y;@!|y+N!|yLl!|yI!tL$O!|y&P!|y>!'zu4:N!|y$I!|y=k!|yW!u/4:P!|y>!'{1^k!|y%Q!|y3Q!|yAk!|y;!z81!#L#7!w5$RO1S:!#n-%:S!#L#9!sL%!+h8%:TQ:M!sL2!#L#+!sQ%!'1m%:U!#L#0:OO!#L#=l!|p4:!'&<%:L!#L#I!uI$!#kb%:V!#L#C!sU$WO!#L#=l!#L#F!sm$!%BY%:X!#L#Cl!#L#@l!#L#@l!#L#@l!#Ac@l!#6dF!uF$!$Z3%:Y!#6dFl!#6d/Y!#6d\l!#L#C:JO3fkO2S:!'34%:!,W&D!#5N$!,W&%:[!z~2!z++!&O_%:!&O_4!#4D$3S:\!#6kHm!#L#@mO4S:]O!#L#::L!#6b'^!#6bKm!#6bHm!#L#'_!#6_=!&B`4:^Q25Q:\!tq'W!#6KT!tp4:_!#6K=!&B`^l!#6K$`!#6K2`O!#6K?l!#L#_f!ug8!|{DnO4S:!#mX%:a!|{Gn!|{0a!|{]n!#K`S!t{$bO3S:c!u$&c!}3E!sV$d!}3&!#o&=!t'$e!vr%!}R3!#K`0!sx$!$]T%:f!#K`Fn!#K`'g!}xIoO4S:hO3S:i!u$=!sK$jO2S:k!~%;!#fh':l!~%Lo!~%I!tL$m!~+&n!~+>j!~+5l!~+$g!#Ae<n!#AeV!u/4:n!~@>j!~@^n!~@%o!~@3o!~@An!#AeHg!w29!#]o%:p!}\Go!}\0p!}\]o!#K?A!zc$!#f`%:q!}EE!sV$r!}E&rQ:k!|~7:!&Ld%:i!#;R4m!|X&s!|XIpO4S:tO3S:u!|X=!sK$vO2S:w!|X;j!|X+!%LJLp!|XI!tL$y!|X&z!|X>v!|X5x!|X$s!|X=o!|XW!u/4:z!|X>v!|X^o!|X%{!|X3{!|XAo!|X9!z61!#K=7!w3$|O1S:!#lZ%:}!#K=:!sL$~!zi&~Q:w!sL2!#K=,|O1S;!yJ$3Q;0!#K=1yO!#K==p!#K=4!'7b%:v!#K=IpO4S;!#j6%;1!#K=C!sU$2O!#K==p!#K=F!sm$!&=5%;!&=5Dp!#K=@p!#K=@p!#K=@p!#K=@p!#A@F!uF$!$WR%;!&=5Gp!#6b-;!&=5]p!#K=DtO3foO2S;!%Bi%;!&=<D:tO3S;!&=<%;6!z~2!z++!&KI%:u!#6i4y!#6i$;!&=<Iq!#K=@qO4S;8O!#K=;v!#6`&;9!#6`Kq!#6`Hq!#K=&;!%N}=!tj$!#6]0;9Q25Q;!&=0&;2!#6IT!tp4;!%Ni=!tQ3!#6IOpO4O3S;!%Ni2;!%NiAp!#K=\!|\>!x[$!#l+%;!%M9Gr!|\/!sx6!sF$!|p[r!#K2SrO4S;=O3S;!'uL%;>!}$D!sV%?!}$&!#mj=!t'$@!vg%!}G3!|t0!sx%!$[1%;A!#K2Fr!#K2&;B!}mIsO4S;CO3S;D!u$=!sK$EO2S;F!}v:;!#eq';G!}vLs!}vI!tL$H!}y&I!}y>E!}y5G!}y$B!#AX<r!#AXV!u/4;I!~5>E!~5^r!~5%J!~53J!~5Ar!#AX=!}9;s!}9Bs!}9_s!}9A!z@%!#^B%;K!|zE!sV$!%Ms%;LQ;F!|[7;!,_B%;!,_B4!yf%3S;M!|5ItO4S;NO3S;O!|5=!sK$PO2S;Q!|5;E!|5+R!|5Lt!|5I!tL$S!|5&T!|5>P!|55R!|5$M!|5=s!|5W!u/4;T!|5>P!|5^s!|5%U!|53U!|5As!|57!z41!#Je7!w1$VO1S;!%F/%;W!#Je9!sL%!+cy%;XQ;Q!sL2!#Je+!sQ%!''=%;Y!#Je0;!+jM,T!w/8!|l1;!%QG%;P!#JeI!uI$!%Es%;Z!#JeC!sU$!,R%,]!tbF!#Je5!sm$!$Te%;\!#JeCt!#Je@t!#Je@t!#Je@t!#Je@t!#JeF!uF$!'#F%;]!#A/Ft!#Je/]!#6`\t!#JeC;NO3fsO2S;!$Vu%;!$VuD!#5J$!$Vu%;_!z~2!z++!%Z?%;O!#6g4S!#6g%`!#6gHu!#Je@uO4S;!vt$!#6^8P!#6^'!%K,Lu!#6^Hu!#Je'c!#6[=a!#6[4bQ25Q;`!tq'[!#6GT!tp4;c!#6G=a!#6G]t!#6G$d!#6G2dO!#6G?t!#Je\!|#;u!#?uAu!#?u^v!#J0SvO4S;eO3S;!#lj%;!,YjD!sV%!'2X%;g!{<=!t'$h!v2%!|j3!#J00!sx$!#dN%;i!#J0Fv!#J0'j!}8IwO4S;kO3S;l!u$=!sK$mO2S;n!}A;h!}A+!',FLw!}AI!tL$p!}D&q!}D>m!}D5o!}D$j!#@y<v!#@yV!u/4;q!}X>m!}X^v!}X%r!}X3r!}XAv!#@y;!|/8w!#H~A!y6$!%JJ%;s!{pE!sV$!%JT%;tQ;n!{Q7;!$^|%;l!#9=4p!{'&u!{'IxO4S;vO3S;w!{'=!sK$!yZ$y!{';m!{'+z!{'Lx!{'I!tL${!{'&|!{'>x!{'5z!{'$u!{'=w!{'W!u/4;|!{'>x!{'^w!{'%}!{'3}!{'Aw!{'5!z21!#H|7!w/$~O1S<!$V,%<0!#H|:!sL$!#jk%<1Q;y!sL2!#H|,!sQ$2!sQ&2!#H|1{O!#H|=x!#H|4!$_d%;x!#H|IxO4S<!+aE%<!+aED!sU$!#F\,]!tbF!#H|5!sm$!#hQ%<!+aEDx!#H|@x!#H|@x!#H|@x!#H|@x!#H|F!uF$!+aE%<!+aEGx!#?{-<!+aE]x!#H|DvO3fwO2S<!$UQ%<7!#6eDvO3S<!'uh%<8!z~2!z++!+&,%;!,bP4!#4>$3S<9!#6eHy!#H|@yO4S<:O!#H|;x!#6\&<;!#6\Ky!#6\Hy!#H|&<<!#6Y<<!'&m4<;Q25Q<!#nC&<!#6EU!tp4<<!#6E<<!'&Y^xO4O3S<=!#6E1<=O!#6E?xO!$8z^m!ug8!#GtPzO4S<>O3S<!$P3%<?!{CD!sV%!/27%<@!z4=!t'$A!u&%!{b3!{70!sx%!%EF%<B!#GtFz!#Gt&<C!|0I{O4S<DO3S<E!u$=!sK$FO2S<G!|9:<A!|9+H!|9L{!|9I!tL$I!|<&J!|<>F!|<5H!|<$C!#?o<z!#?oV!u/4<J!|P>F!|P^z!|P%K!|P3K!|PAz!#?oB!{f/!xm%!$Ou%<L!{OE!sV$M!{O&MQ<G!{07<!'x=%<E!zv4!x;%3S<N!zbI|O4S<OO3S<!/'r=!sK$QO2S<R!zb;F!zb+S!zbL|!zbI!tL$T!zb&!&2L=<Q!zb5S!zb$N!zb={!zbW!u/4<!&2`=!te3!zbP{!zb%!&2`2<!&2`A{!zb3!z01!#GQ7!w,$WO1S<!$Ui%<X!#GQ9!sL%!#h|%<YQ<!/1x<!sQ%!#h&%<Z!#GQ0<!/1a?|!#9P3<!,VZ%<!,VZJ!uI$!$SE%<[!#GQC!sU$!/UI'!#GQ6|!#GQF!sm$!#g/%<]!#GQC|!#GQ@|!#GQ@|!#GQ@|!#GQ@|!#GQF!uF$!#g]%<^!#GQF|!#GQ/^!#GQ\|!#GQC<OO3f{O2S<!&%`%<_!#6cDOO3S<!-Bn%<`!z~2!z++!#pU%<P!#6c4!/1?%<a!#6cH}O4S<b!#GT>!sH$cO!#GT:<!,Un'<d!#6]K}!#6]H}!#GT'e!#6Z=c!#6Z4dQ25Q<a!tq'\!#6FT!tp4<e!#6F=c!#6F]|!#6F$f!#6F2fO!#6F?|O!$59d!zl0bO3S<!&2C%<!&2CD!yb6~O4S<hO3S<!//y%<!$U?=!sS$j!tc%!{F3!#G50!sx$!%AS%<k!#G5F~!#G5'l!{lHp+01@O4S<mO3S<n!u'<!sN+oO2S<p!{x;!$Mm'<q!{xK!t$&O!{{E!tR+r!|%&s!|%>o!|%5q!|%$l!#?]<~!#?]U!u58<s!|@>o!|@^~!|@%t!|@3t!|@A~!#?`@!#7,/!xw$!&2B%<uQ<p!ze7<n!zS&n!#7,4r!z?&v!z?LAO4S<wO3S<x!z?@!sN$yO2S<z!z?;!-;0'<{!z?OA!z?L!tR$|!z?&}!z?>y!z?5{!z?$v!z?<!yb&!zBX!u84<}!zB>y!zB]!{W'3S<~!zE3~!zE@!s`'1!zF;!#G$6!w:'=0O1S=!/&;%=1!#G'9!sL%!s?$3Q=2Q<z!sL2!#G'+!sQ%!#f1%=3!#G'1!%Do,T!w5;!#G-1!&6S%<y!#G-H!uO+4!tQ&4!#G1B!sX+5O!#G4<!tk9!#G74!ss+!#eE%=6!#G:B!t$1!#G=6!sH4d!sHDe!sHDf!uXJg!uX<!#f,%=!%<XF!s[&!~d,=!%<[\!tw9!#GR3wO3!|$%2S=!,J7%=!,J7D<wO3S=!,J7%=9!{P2!zS+!#o-%<!'x^4!#4s$3S=:!#7NKBO4S=;!#GX=!sK+<O2S==!#7K:y!#7K&=>!#7KNB!#7KK!,xx%2S=!&/D==<!#7H3=>Q25Q=:!td&=5!#71W!tv4=!&/3=!tT3!#71RAO4O3S=!&/62=!&/6@!zY+O2!s$S!#Gm/!zP/=;O3S=!/qs%=AQ==O!zP6!y}F!,j{$=!#g,%=!#g,F!s]&!{8&C!{8L!,\U$=D!{8@DO4S=EO!#Om:!s[9C!#=^&1S=F!{LOD!{LL!tf$G!{O&H!{O>!$SM4=F!{O$C!#?q?C!#?qY!u84=H!{f>E!{fa!yC&I!{f3I!{fDC!#?q8!zg'=!$Pz%=!$Pz4!w;%3S=J!z#LEO4S=KO3S=L!z&@!sN$MO2S=!,KD:=!$Q$'=O!ynOE!ynL!tR$!,KJ%=!,KJ==!,KJ4=O!yn$J!yn@D!ynZ!u84=!,Kd==M!yna!~x&!,Kg2=R!ynD!,hR/!#5R0!#F_:!w8$SO1S=!&,s%=!,KO:!sL%!%@`%=UQ=N!sL2!#F_,!sQ$!%?f%=!,KO1=!,KO>!w3'!#@G0=!,KR%=M!#F_L!uO$!,KU%=W!#F_F!sX$!,KX>!tk9!#F_8!ss$!%>z%=Y!#F_FE!#F_CE!#F_CE!#F_CE!#F_CE!#F_I!uX$!%?b%=Z!#F_IE!#F_/Z!#F__E!#F_C=K!#F_$DO2S=!,Ky%=!,KyD!#6+$!,Ky%=\!{P2!zS+!#wl%=!,Ky4!#4q$3S=]!#7LK!,dr$=^!#7I?FO4S=_O!#>M:=!,L&'=`!#7FNF!#7FK!tO$a!#7F%b!#7F=_!#7F4`Q25Q=!&uu&=X!#7/W!ty4=b!#7/=_!#7/`E!wZ%c!#7/2cO!#7/BE!#F__!yx+!#ps%=^!yx5!wK$3!yuLG!$6[?!sH&S=dO!yr<d!yr+e!yrOH!yrLHO4S=f!yr&g!yr=!u59!sd$h!z45eQ25!#4@&R!un:!vi$!#>v?G!#>vY!ut4=g!zm>h!zma!,c_$=i!zm3i!zmDG!#>v3!xe+!$T$'=j!xeOI!xeLIO4S=k!xe&l!xeS!sd$!$TH4=j!xe,!yj%!xNAH!xNZ!u]4=l!xN>m!xNa!,YP$=n!xN3n!xND!,YS,!#3g/!#DD;!vu$oO1S=!%Cr%=p!#DD:!sL$!tL$3Q=!/uf&=mO2S=!#<U2!#DO,!s\$s!s\&s!#DO1k!#DOAI!#DO4!'q7%=m!#DOL!uZ$!$VE%=t!#DOF!sX$u!#DOAI!#DOI!ss$!%<O%=v!#DOFI!#DOCI!#DOCI!#DOCI!#DOCI!#DOI!uX$!$J>%=w!#DOII!#DO/w!#DO_I!#DOC!#;s8!u/$x!#Di$HO2S=!#j~%=y!#DiDxO3S=!&3v%=zQ!{j1!sY+u!sY4!'iV%=!+QY4!#5s$3S=|!#>+KJ!#>+CJO4S=!&xy<=!$]B'=~!#8ENJ!#8EK!,]f%2S>!&y#==!&y#4=~Q25Q=!&y#&=u!#7^W!tv4>!&y&==}!#7^`IO4O3S>!&y,2>!&y,@!{#+O2!s$Sf0!x8-!,CX&!x5OK!x5LKO4S>2!x8$!#=QR!sa$3!xO4!u0+>3!u0'!#=a'!t8%!#=a@K!#=aYL!ujLLO4S>!z|%!yK=!uj9!sa$5!yea!,Tn$>!&3T2>6!yeDK!#>E4!w3+5!w35!#G>EL!w3ZM!w3LMO4S>7!w3X!sa$8!w3a!,IF$>9!w339!w3D!,II'!#8H0!#BP:!t{$:O1S>!,R]%>;!#BP9!sL%<O!s9$><!#85%>8O2S>=!sW2!#BP+!s\%!'j~%>>!#BP0>7!#BPAM!#<83>!#x~%>8!#BPL!uZ$!%Ek%>?!#BPF!sX$@!#BPAM!#BPI!ss$!%F@%>A!#BPFM!#BPCM!#BPCM!#BPCM!#BPCM!#BPI!uX$!#tk%>B!#BPIM!#BP->B!#BP_M!#BPY!u/$C!#BP$LO2S>!#oh%>D!#BPC>CO3S>!/4U%>EQ>!#xJD!sY%!&5U%>!&mp4!#3v$3S>G!#BPKN!#BPCNO4S>HO!#BP:>8!#BP&>I!#=ANN!#6HK!tO$!&}d%>!&}d=>!/{64>IQ25Q>!%Md&>@!#8CW!ty4>!&}S=>H!#7_`M!#7_$!&}V2>!&}V@!{&+O2!s$S!#`J%!x>+H!#<?4J!#<?DN!#<?YO!xuLOO!#@IX!t0%!wX^!,CU$>!0#n2>M!wXDO!#<9-!tES!,5A$>!+c@2>N!tED!,5D%!#3N0!#=V:QO4S>OO1S>!$U=%>P!#=V:!sL$!'%G%>Q!#3;?!s|$RO2S>SO!#=p;!sv$!&9K%>T!#=p0!xr9!s}$U!#>2AQ!#>24!+`a%>R!#>2L!t9$!#xX%>V!#>2F!sX$W!#>2AQ!#>2I!ss$!$b^%>X!#>2FQ!#>2CQ!#>2CQ!#>2CQ!#>2CQ!#>2I!uX$!#y_%>Y!#>2IQ!#>2/Y!#>2_Q!#>2Y!u/$Z!#>2$PO2S>!#wG%>!#wGD>ZO3S>!#wG%>\Q!|+1!#>28!sY$!$dt%>]!#>24U!#>2%^!#>2KR!#>2CRO4S>!#wV<>R!#>2'!#wVOR!#8;KR!#Y\'!,U~=>!#wS4>`Q25Q>!&;|&>W!#:3W!tv4>!,V%=>!#wSaQ!#86$!,V+2>!,V+@!{#+O2!s$Sf0!trT!yH$!to2!saJS!sa$!uACS!#:Q,!t/RT!t/H!,$|5!#;X:UO4S>cO1S>!&y-%>!,Y4:!sL%!,Y4%>e!|a@!s|$fO2S>!+^A<!sv%!'o1%>h!#;XF!s}$i!#;XA!+yt4>!%N?%>f!#;XL!t9$j!tk&j!#;XF!sX$k!#;XAU!#;XI!ss$!%F[%>l!#;XFU!#;XCU!#;XCU!#;XCU!#;XCU!#;XI!uX$!#ro%>m!#;XIU!#;X/m!#;X_U!#;XY!u/$n!#;X$TO2S>!/~e%>o!#;XDnO3S>!+eO%>pQ>!+_G7!#;X0!sY$q!t1&!0_I4>!+_Y%>r!#;XKV!#;XCVO4S>sO!#;X;!+__'>t!#;XNV!#;XKV!#;X'!''Z=!tp$!#;X1tQ25Q>r!tw'k!#;XW!tv4>!''I=!tT3!#9dRU!#;X$!''L2>!''L@!{#+O2!s$Sf0!#9lSV!#9lGWO4O1g00f9S>w!{5-!#9q:XO4S>xO1S>yO2S>z!{H$!$cc$S>{O2S>|!{~1GQ!sU%}O2S>~!|R$}!{-@XO4S?0O2S?1O2S?2O2S?3!sz-!#:',xO1S?4O2S?5Q13Q?4Q1NO2S?6O2S?7!sZ1FO1S?8!zy:!tB$9O2S?:Q1<Q?9!uG%?;O2S?<!so,?8!#:^9!sg$=O2S?>!sg$=!sg&?O2S?@!v00!uR%A!sM$!%QX$S?BO2S?C!sM-!#;$:!t6$DO2S?E!t^$!,C}$S?!sl$G!tw1[!sg<HO2S?I!tP$!0TH$S?JO2S?K!sg1]!sg<LO2S?M!sg$!&c~$S?!w?$O!xj1^!sg<PO2S?Q!sg$!,65$S?RO2S?S!tP1b!sg<TO2S?U!sg$!$M+$S?VO2S?W!sg1c!sg<XO2S?Y!sg$!%5S$S?!vh$[!sg1d!sg<\O2S?]!sg$\!sg&^O2S?_!sg1e!sg<`O2S?a!sg$!10-$S?bO2S?c!sg1f!sg<dO2S?e!sg$!#D-$S?fO2S?g!wL1g!sg<hO2S?i!sg$!1`3$S?jO2S?k!sd$!#=i=!+uj/?!1`$CS?l!uJ1m!ta<mO2S?n!ta$!$37$S?oO2S?p!uJ0!#>3H!sw$q!#>3$WO2S?rO2S?s!t'$rQ1!s4$tO2S?u!vO1!#><-?qO3S?vO2S?w!u4$vQ!#4F$xO2S?y!s_'!sb+u!sb4zO2S?{!tC$!+$F$S?|O2S?}!#=2+?!+^_%?~O1S@0Q!#>QHY!#>QCYO4S@1O!#>Q'S@2O2S@!#6L$!tK+0!#>W&@4!#>WNY!#>WK!+w>'@!'3P=!tv$!#=%%S@6!vt&@4Q25Q?!$/P&?H!#>ZW!ty4@!'3V=!tW17Q!#>]U!+wJ$@8O3S@9!u@$!#=R&@!0w:&S@:!{v,!#=18XO4S@;O2S@<Q1<Q@!#zT$S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@DO2S@EO2S@!sX$GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2Q>wQ>zQ>{g00fTS@V!ve$`O2S@WQ1<!{h$!tY$X!{v'!,:9%1!&MC$!vt'Y!s/'Z!sN'!s\$[g00g<S@\g00gXS@!,?g$`f1O3pB0000i212HapB0121S@^Q@[Q@\!si'!t-+pB1!sF$_Q!to&!w6$`Q!td,q!td,!'L/'S@a!s/'b!t#&!tO&q!tO,!tI'c!tI1r!tI3d!tI'!wK$e!tI-E!tI,!&A\'S@f!s/'g!tI1E!tI5h!tI1F!tI3if1g00h<S@jg00hVg00i!w`+O2Q@XeS@kO1S@lQ@ff4Q!s3%mQ@af7!s3&nQ@Yp-0!1k{$i]S@og00j=S@pO1Q2:Q@pO1g00jiS@qQ10f1O2S@rg00kGS@s!|%$g00keS@tg00lIS@u!s;'m4S@vg00mSS@wQ@wg00n3S@xg00nSS@yQ!sQ&Q@vQ!sG$Q!sB$o7S@z!sB;[S@{!tz$10FS@|Q1!10d$S@}g010iS@~g011PSA!}:$1@O2SA1O4g0123SA2O7SA3g012SSA4!t27f3O6SA5O7SA6g0137SA7Q@wO1QA3O8g013Y!s],xO2SA8g014;f0f2Q@jQ1kg014mSA9!#4f%kg015Mf0f2O2QA9O3dg0169!u/%f1O3O4SA:i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y?$5i264__p!s4%6SA;!x>%!#:I'f0O2!w~$A<Q15!yY-5!s+$6SA=!#K;$!#J%;bO4SA>O1SA!1kk$QA?p+01\O3i277__arith!ti$7i287__sat31!s7$8i29!s7%29!s7$9i2:!s7&7!s7$:i2;!s7&6!s7$;!s='<!s=&8!s7$<!se'=!t/&0!s7$=!t5%Q@WQ@ZQ@^Q@_Q@`Q@bQ@cQ@dQ@eQ@gQ@hQ@iQ!{n$Q!{g$Q!{`-Q@oQ!{V/Q@rQ!{B&Q@t!y=7Q!z|9QA5Q!zz9Q!zu$QA1g016XSA@g017?SAA!tM$!{-%AO2SABg017bSACQ1DO1O3SADO4Q!zx%EO7Q!zM+EO8QA8QA:!yJ%!y>%!y5%!y,%!x}'F!x}+f1!1sr%!#_L%<f1!#3\2!y%+Gf!#@'$4QA?!x_/!xT%!w:%!wW%!wt%!x$/!wu/!wj/O4Q>wQ?3Q@UQ>wQ>~Q?2!w~YQA;Q!zt%3Q1GQ!zZ%H!#AX?!{&$IO2SAJO2QAH!#<f$!uF`!z2`!z55g018@SAK!sA$qQ10f2O2f!s=$^SAL!yj$O4SAM!z[[!#5H84O6SAN!zvCQ@~g019<!s4$BQ!#6^%!21b%2SAOO3!zf+P!zf/P!zfCi2>4__x2!s4$>!zt'Q!vE,12f2Q13f!,42%f!$At'3f1!s9&2!#Fx+!{,->!{3'R!{3,HO2QAI!xn+4!xn_!{6&7Q@T!s/$5Q?6!y&rQ!x\\!x>?g019_SAS!xI%O2Q@~QAO!x-+TQAN!x1/T!#3qG!x%&!w~/!w;$Mf0O1f1O2f!w{%Q1Mf1O1f!wx>!wu&O!~7&!'<g$Q!s-$p!#pN$!w}_!wi~!wiQ!}+H!w_/V!w\/V!w\[!|\&!|V%!|T$!wRF!#_r%AUO2Q1NQAU!wOf!|N&<Q@S!s/$:Q?;!#=^~!#=^L!w]A!|F%D!|F&1!we+WQA5!wh/W!#=9JX!#C8/?8!#C8&!s4&1!#=98Y!#C<%R!#;5;Z!#C4%Zp+01P!#;3~!#;3:QAFQ!#?2&?8QAZ!t]k!yR&@Q@R!s/$>Q??!tq[XQ!vj+T!vj<[!vj&[p+01L!vj~!vjL[!t]k!vj&CQ@Q!s/$AQ?B!#Bvb<QA!,6o$QAIp+01H!vP~!vPH14QAI!t]k!vP&GQ@P!s/$EQ?F!#4h~!#4hi!#K/%V!#4h3\!#4h1\!#4hH!#Pw0V!#4e-1V!#4e8!wS&W!|v<]Q1ZO2QA]p+01D!#Ho~!#HoA!#O{~!#O{1Q@~!wb'ZO2!w\+^!wY/^!wYRf1!#GZ%Z!#GS,Z!wY>VQA]!w?k!|-&KQ@O!s/$IQ?J!#7De[!yL<!1<T$QA_p+01@!#7D~!#7DJ_!t]k!vj&OQ@N!s/$MQ?N!vjf]!vj<!#tQ$QA`f{!vg~!vgL`!tZh!vd&SQ@M!s/$QQ?R!#;&d!#{>8!vd$!'R\$QAafw!#4s~!#4s~!#4sQA@Q!#]f$ABQACQ1YO1!#Uk,b!#4{-b!#G@Jc!#]S4a!#]S,a!#G@8d!#>1+!wJi!yT&WQ@L!s/$UQ?V!}:fb!yT<e!}:&efs!}:~!}:Le!tZh!vd&[Q@K!s/$YQ?Z!vdfc!vd<!$D?$QAffo!vd~!vdLf!tZh!vd&_Q@J!s/$]Q?^!vdfd!vd<g!vd&gfk!vd~!vdLg!tZh!vd&cQ@I!s/$aQ?b!vdfe!vd<h!vd&hfg!vd~!vdLh!tZh!vd&gQ@H!s/$eQ?f!vdff!vd<i!vd&ifc!vd~!vdLi!tZh!vd&kQ@G!s/$iQ?j!#@&eg!vd<!/%d$QAjf_!vd~!vd>cQ!#=:-j!tZh!vd&lQ@Ff!#Wn$pQ@E!s/$nQ?o!zUfm!vo<k!zU&kfW!zU~!zULk!tZh!vo&uQ@D!s/$sQ?t!#Ec_!#jZ~!#jZ3O!#X1/!#ES,!#Xp@}!#u?$:B!#FS&OO3SAl!sm'!#k9_1f0!#T:%Q14Q2F!#k?$!#kAC4p+01aO2!s,$!$@\F!zQ$mO3SAnp+01_!#p=~!#p==!uw+g01:eSAoQ@pg01;ESApg01<1SAq!sD%<ZSAr!s1%=CSAsQAsg01=bSAt!2tt$SAuQ!sS$Q!sN$QAsQ!sA$2SAv!s9'tO2O3O3g01>ASAwO2!z''O3!#vL~!yK'!#q^+!#v<0!#}:g5O6!#N=S!up$SAx!#N@'y!{kKAl!ss$!s`'O8!{]Oi2?4__p!#}e$?!xu/Q12Q15!#xT$2f4!#O%%rO2SA!,H=%2Ff2f3O2!$;m0!|&8!s+$?!#9:+!-G}$!|1%An!|;'!{g&fSO6!{i_!#5`%yQ@C!s/$wQ?x!#=7b3!$J\0!}f%{Q!$,t${fO!#9>~!#9><QQ!$%c-{O!$%c${fO!#x8f@3Q@B!v_$}Q@2!s/${Q?|!#3gb!#X2l6!$%/13!#eJI!{Q32QA<!{N%!$;u5!zx,!$Mn&AZQ!%lvO!,4E$A|!$4^?cO4SA!%Us,SA~Q1<!t,1!z3$B!+^&$QB0fK!#8x~!#8xD!#okl!#]Z;!#5[$!xS0y!xS\!#]',rO2!$-_%Az!xa>A~!|i&B0!w8hO4Q@0!#Brb!s%%AoQ@pQAp!#<V&ug01>m!#='$?V!s-%@7!$7V%QAvO3O3Q!#<U:K!si$!s+5!$9{$f4!$:>%4O2O4f4!s>'O4f2!s2-1!s\:3O2O4O4!y2Bg01@U!#=bT!$:7%CO2g01A9!$:G,!3D3'@!35t,!#;h%6SB1!#>0p6O6!so;!t9-APO8!$;s1!#=BHi2@4__x3!s4$@i2A4__x!sH%A!#F=3!s%%iQ10f2f!#BA$A`SB!#3_%Q12f!%AT%f3f4O3Q!s@,3f!$YA$A!w{$2SB!$X|%O2Q!s1'!#=w9@!s+$A!#G/+!#G]&A!-MK%A!/|U+x!$/&9cO4QA}QA|f:fLO7!|w_!$S_$!#:e%6Q@Af=!s1$7Q@@f9!s1$9Q@?f5!s1$:Q@>f1!s1$<Q@=!#Q1d!$[=8bO4SB!$U/$QB4f:!#Q1~!#Q1IB4!tZhO4!s$UQ12Q!$sY$!$rc$!$r5%QQ?!00q+?!/6$%!$pP$!$om%QQ?H!sH,L!sH&S!s7'!&z-+?!&8f+?!&x`+?!/`}+?!1Af%!$j5$!$iA%QQ?m!s=&u!s+$yQ12Q!$e1$!$cD$!$aq$!$a6$@:Q1QQ@;!$xIVei2B3Hag!}w$Bi2C3H!~N&C!#Q2$n20!$cH$1012!s/$00i2D1H!sK$Di2E3H!#3-%E!sX=!sS'F3H2!#3G$F!sS'11!sS;G3H2!#J2$G!t$+!sS<H3H2!$W5$H!t$EI3H2!s3%I!t$EJ3H19!s3$J!sSEK3H18!s3$K!sSEL3H17!s3$L!sSEM3H1!#?8$M!sSEN3H1!x5%N!sSEO3H1!x0%O!sSEP3H1!x0%P!sSEQ3H1!x0%Q!sSER3H1!x0%R!sSES3H1!s3%S!sSET2H!x/%T!sREU2H!x-%U!sREV2H!x,%V!sREW2H!x+%W!sREX2H!x'%X!sREY2H!x&%Y!sREZ2H!x%%Z!sRE[2H!x$%[!sRE\2H!x#%\!sR=Q1!$tw-!$a+6g01B=SB5!s>3f2f3O5SB6O4SB7O1SB!%hQ%B!%hQ54Q1GQ!sL%!&bG%B!/N/<Q!sz%:O2SB!/Gn<!st%!%k>%B<!%?<B!s{&!/H->!sI$O!%8x0B!,aX%B!/H/I!t5&!%lG%B>!%?6B!sV&?!te,]!teG!$-+4!so&!2d>%B@!%?0B!s|/!%?-6!sF2d!sFBe!sFBf!uLHg!uL:!%m<%B!,haF!sY$!$z<+B!,hb\!tq8!#f2@!t~&BO3SBC!u'&C!%>lC!sV%!/NT%BDQB!/HL7!#UF/!sY%!$s^%B!'Cn4B!/H^%BFO!#W2FQ!~>63f4O5SB!&EA@QBGO4SB!%jg<B!/Hy'B!%jgK!s{$!uF%!%#N?!sN$!%#L$B!'Kc=B!%j`4BIQ25QB!&d}&B?!%#IS!tr6B!'KP=B!%j^]!zF%3SB!'KQ2B!'KQ@!z~&O2!s$SeQ!3w@4!ss$ei2]2HkpB012]i2^3Ho!s3%^i2_1!s1%_i2`1!#F7$`o").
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
  user_src bsegs m sp file g -> gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  bytes_at bsegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
  bytes_at bsegs m' (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 (ni + k))) ->
  0 <= k <= s_ain (g_strm g) ->
  user_src bsegs m' sp file (in_advance k g).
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

Lemma in_avail_len : forall m g inp outp ni, gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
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
  rw_cells bsegs m' A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (* 1.4: the stream is at A + 136, so next_in / avail_in are [A + 136, A + 148) *)
  munch [(A + 136, A + 148)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head (ni + k) (s_ain (g_strm g) - k) ti no ao to p1 p2) ->
  0 <= k <= s_ain (g_strm g) ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (in_advance k g).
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
      destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport bsegs _ _ _ _ _ Hi Hmu Hwm).
      assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
      apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
      cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
    split.
    { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
      destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport bsegs _ _ _ _ _ Ho Hmu Hwm).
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
    { apply (u8arr_transport bsegs _ _ _ _ _ Hpath Hmu Hwm).
      assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                      (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
      cbn [length]. lia. }
    intros p bs Em. apply (u8arr_transport bsegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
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
      apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps bsegs _ _ m m' Hmu Hwm).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
      destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
      unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
      assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
        by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
      pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
      fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps bsegs _ _ m m' Hmu Hwm).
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
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono bsegs m m' -> A <= lo -> hi <= A + GZ_STATE_SIZE ->
  gz_mem bsegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros lo hi m m' g inp outp nxt start skip ni no how eof past rst ao A Hf Hmem Hdisj Hmu Hwm Hlo Hhi.
  assert (Hout : forall a n, (A + GZ_STATE_SIZE <= a \/ a + n <= A) -> 0 <= n -> disjoint_from [(lo, hi)] a n).
  { intros a n H Hn. cbn. split; [lia| exact I]. }
  destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
  split.
  { intros Hs. pose proof (Hin Hs) as Hi. destruct Hf as (Hfi & _).
    destruct (Hfi Hs) as (p & Ep & ->). apply (u8arr_transport bsegs _ _ _ _ _ Hi Hmu Hwm).
    assert (Hp : In (addr p, addr p + zlen (b_data (g_in g))) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (p, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Ep]).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd.
    apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes. rewrite length_map.
    cbn [fst snd] in Hd. fold A in Hd. unfold zlen in Hd. lia. }
  split.
  { intros Hol. pose proof (Hou Hol) as Ho. destruct Hf as (_ & Hfo & _).
    destruct (Hfo Hol) as (p & Ep & ->). apply (u8arr_transport bsegs _ _ _ _ _ Ho Hmu Hwm).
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
  { apply (u8arr_transport bsegs _ _ _ _ _ Hpath Hmu Hwm).
    assert (Hp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                    (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
    cbn [length]. lia. }
  intros p bs Em. apply (u8arr_transport bsegs _ _ _ _ _ (Hmsg p bs Em) Hmu Hwm).
  assert (Hp : In (addr p, addr p + (zlen bs + 1)) (fp_of addr (gz_owned dblocks iblocks g)))
    by (apply (in_fp addr _ (p, zlen bs + 1)); apply (in_owned_msg _ _ _ _ _ Em)).
  pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
  fold A in Hd. apply Hout; [| unfold gz_bytes; lia]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
  cbn [length]. lia.
Qed.

(** The stream's state survives writes inside the state block that miss its private part. *)
Lemma gz_zstate_munch : forall lo hi m m' (g : G) ti to,
  let A := addr (g_self g) in
  gz_zstate bsegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono bsegs m m' -> A <= lo -> hi <= A + 176 ->
  gz_zstate bsegs zf zri d_tin d_tout i_tin i_tout m' (A + GZ_OFF_STRM) g ti to.
Proof.
  intros lo hi m m' g ti to A Hz Hdisj Hmu Hwm Hlo Hhi.
  unfold gz_zstate in Hz |- *. destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
    cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzrd_keep _ m m' _ d Hzr). apply (munch_keeps bsegs _ _ m m' Hmu Hwm).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (lo' & hi' & Hin & Hlh). cbn. split; [| exact I].
    destruct Hin as [E|Hin]; [inversion E; subst; unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *; lia|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as (pn & E & Hpn).
    assert (Hp : In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (gz_owned dblocks iblocks g)))
      by (apply (in_fp addr _ pn); apply in_owned_z; unfold z_allocs; rewrite Ez; exact Hpn).
    pose proof (fp_self_sep g _ Hdisj Hp) as Hd. cbn [fst snd] in Hd.
    fold A in Hd. inversion E; subst. unfold GZ_STATE_SIZE in Hd. lia.
  - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
    apply (Hzri_keep m m' _ i Hzr). apply (munch_keeps bsegs _ _ m m' Hmu Hwm).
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
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(lo, hi)] m m' -> wmono bsegs m m' -> A <= lo -> hi <= A + 176 ->
  rw_cells bsegs m' A (head_cells addr g' nxt' inp outp start' skip' how' eof' past' rst' pad0 pad1) ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1' p2') ->
  gz_fields addr g' inp outp nxt' start' skip' ni no' how' eof' past' rst' ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  s_src (g_strm g') = s_src (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) -> s_z (g_strm g') = s_z (g_strm g) ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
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
  implM bsegs (k a) s Q ms -> implM bsegs (mbind (mret a) k) s Q ms.
Proof. intros A B a k s Q ms H. exact H. Qed.

(** ** The compress path: deflate, deflateReset and gz_error on a live compressing handle *)

(* (the plain image's [corrupt_bytes] is dropped: deflate's A post rules out Z_STREAM_ERROR) *)

Lemma gzbytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma u8arr_app : forall m a l1 l2,
  u8arr bsegs m a (l1 ++ l2) <-> u8arr bsegs m a l1 /\ u8arr bsegs m (a + Z.of_nat (length l1)) l2.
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

Lemma in_avail_len0 : forall m (g : G) inp outp ni, gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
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
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= s_ain (g_strm g) ->
  user_src bsegs m sp file g -> bytes_at bsegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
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
  gz_mem bsegs addr dblocks iblocks m g inp outp ni -> s_ain (g_strm g) <> 0 -> 0 <= put <= s_ain (g_strm g) ->
  user_src bsegs m sp file g -> bytes_at bsegs m (file + GZ_OFF_STRM) (le8 (Z_to_bv 64 ni)) ->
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
  user_src bsegs m sp file g -> bytes_at bsegs m (file + GZ_OFF_STRM) (le8 v) ->
  bytes_at bsegs m' (file + GZ_OFF_STRM) (le8 v) -> user_src bsegs m' sp file g.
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
  rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  zlen (b_data (g_out g)) = g_size g ->
  keeps bsegs (zkeep g inp outp (s_nout (g_strm g))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) -> dblocks d' = dblocks d ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (d_tin d') (no + zlen outb)
                                         (s_aout (g_strm g) - zlen outb) (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  u8arr bsegs m' no (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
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
  { apply (rw_cells_agree bsegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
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
    { intros _. apply (u8arr_agree bsegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      rewrite (lput_split (b_data (g_out g)) (s_nout (g_strm g)) outb) by lia. rewrite gzbytes_app. apply u8arr_app. split.
      - pose proof (Hou Hol') as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))), gzbytes_app in Ho.
        apply u8arr_app in Ho. destruct Ho as [Ho1 _].
        apply (u8arr_agree bsegs m m' _ _ Ho1).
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
        + apply (bytes_at_agree bsegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
          exact (Hus bs off eq_refl Ha0 ua Eni Hua).
        + split; [exact Hsep|]. lia. }
    split.
    { apply (u8arr_agree bsegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree bsegs m m' _ _ (Hmsg p bs Em)).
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
  rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps bsegs (zkeep g inp outp (zlen (b_data (g_out g)))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  dblocks d' = dblocks d ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) (d_tin d') no ao (d_tout d') p1' p2') ->
  zrd (fl (gz_live g)) m' (A + GZ_OFF_STRM) d' ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (set_z (ZDef d') g).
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
  { apply (rw_cells_agree bsegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split; [exact Hf|].
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree bsegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree bsegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { rewrite Efp. intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_z (ZDef d') g))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob'). exists ua. split; [exact Eni|].
      split; [| split; [exact Hsep| tauto]].
      apply (bytes_at_agree bsegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
      exact (Hus bs off eq_refl Ha ua Eni Hua). }
    split.
    { apply (u8arr_agree bsegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree bsegs m m' _ _ (Hmsg p bs Em)).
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
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zf zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps bsegs ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d)) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  err_result g err g' ->
  (forall bs0 off0, s_src (g_strm g) = SrcUser bs0 off0 -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off0 -> forall p bs, g_msg g' = Some (p, bs) -> addr p + zlen bs + 1 <= ua) ->
  rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr (err_rest g pi po d))) ->
  gz_rel bsegs addr zf zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g'.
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
  { apply (rw_cells_agree bsegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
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
    { intros _. apply (u8arr_agree bsegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. apply (u8arr_agree bsegs m m' _ _ (Hou Hol')).
      eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser.
      change (s_src (g_strm (set_msg mg' (set_err e' (set_have h' g))))) with (s_src (g_strm g)).
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [exact (fun H => H)|].
      intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
      exists ua. split; [exact Eni|]. split.
      - apply (bytes_at_agree bsegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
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
    { apply (u8arr_agree bsegs m m' _ _ Hpath).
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


Lemma bytes_at_nil : forall m a, 0 <= a <= 2 ^ 64 -> bytes_at bsegs m a [].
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
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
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
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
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
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) -> g_size g <> 0 ->
  0 <= s_ain (g_strm g) ->
  gz_fields addr g inp outp nxt start skip (ni mod 2 ^ 64) no how eof past rst ao
  /\ gz_mem bsegs addr dblocks iblocks m g inp outp (ni mod 2 ^ 64).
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
  ltac2:(KReplay.run1z (kr_t_GzCompKitB ()) [] "##1up%1p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g01CT!s=-2g001CS11g00bUQ11O1g01Dgf4f3!sC$38g003SS1!s3$of2O2Q12f2g004MS13!sr,g005_S14!tI3f4O4O3O2O2g01FDS15f6g01B=!sO43g01Gf!sf5f5O5S16O5S17g01I8!sI42Q17O5g01JLf6Q16f3Q15f6f5Q16f1g00h<S18Q!u]$ATS19g008ES1:!sp45O4O1O2Q!sT'TAS1;!sL8!sJ,RTS1<!sJB>KS1=!sJ?Q!vj/Q!ve65O4S1>O3!sW$g01KmS1?g01MBS1@!sa/!sJ'!tG%H5S1A!tkBFbS1B!sJ9O<f0O5!tq'9Q!vQ5Q17!vR/Q!vM5!sH%!sF+<!sFB=!sFB!vFA!sS$S1C!u{+?Q!v=1!s@,1Q!v85!t:2B!sF:O<i202HkpB0120i211H!s1$1i222bs!s2$2i231!sH%3i241z!s1$4i252gh!s2$5i261g!s1$6o").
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
