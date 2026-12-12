(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Startup_glue Zh_kit Z_kit Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_dinit_kit () := KReplay.lz_vm "#$C<C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit6Recast:r!s,$_lenI47Corelib4Init5Logic2eq00!s@29Datatypes3nat00C!sE;6lengthI45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z6to_nat!tV>Z!t1I1!wit;!wi,ZI!tn?0!uT=of_natC9!ti]3Lib4Step8rw_cells!stc5Image5psegsK!yY;4list02I!t:cCells4cell00K!ssn5!u0B1C!|d78eq_ind_r!vb_!yC17cb_subZ!{$@1C4!y8&9micromega;ZifyClasses7rew_iff!y_<3max!sjB5mkrel!um87iff_sym!t,34Znat5Nat2Z7inj_iffK!#4;:1!tMEapp!sK68ZifyInst@!{s%_!~P%_eq!t]>9is_nonneg!v1<2le!sB<8max_spec!#6Z8or!#6Z3!s@%3and!~,>2ltI!uW5:ZM!v/,!sW$!yg$!#7e=!za%0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#<^-!sF81!t@A=!t@0C!y7<4findK!zhM2!vpD5Psatz06!sOK4!x5>3Pol01!#6-?3!t6K2!vo<3nat!sEC1!vBN1!}d@3!sD@2!}dF8!sJF6!sJF5!sJF3!|sE2!|sI1!w#<6option!so8!t:2!#DL<3add!#=Al3sub!#;f76!#>U$!tU<7add_0!#>tb6Zh_kit?!#CN&_!#E6$!#?qmdsA_raw!sxm2j!ssaZ<DeflateState<ds_of_oracle!xEnorc!uiopK!#>Y;1!#>t74True!#8&3!sB/1!tnm:sub_!#OF$!#BpA;!#E'%_rev!u-3Peano2le!#PS33Nat!}+$!#Bz<6inj_le!tLB6mkapp2!sn+5!sm$8!tG$Na!t6G7inj_!~_b!#JU+8!}&%wf!#KLn1!sso2C!#T^?7Z_to_bv!}Gn9ds_status!s{nCds_pending_buf_size!t,n:!t,,!s|n7ds_wrap!twrgzindex!y<o4!xnrmethod!s{n=ds_last_flush!t|rw!yes!s{%bits!s{tmask!s{n>ds_windo!uzt8ds_ins_!wso<ds_hash!tzs!s~+!wyr!s~+!w|r=!u~+hift!x}rblock_star!t$o?ds_match!#?M&!v+qprev!t-%!t#nB!u&+availabl!z3o;ds_str!w/s>!u'+!t$s<ds_lookahead!u$r!x-$!y0tC!v&$x_chain!t,uA!t,&lazy!z;t8ds_level!z1uategy!}7rgood!uzt=ds_nice!t#&!#Ym;ap!#BB_3Lib3Mem3le8!u4a6ZIface8init_u64!tdj4!tdh7swrap32!uYo!stj!ti%!vNa!#R00;concat_sub!#u2c3Tac7sum!#vtb!tp1>!tp-_eq!#RX'5Lists4List9app_nil!#saole4_!#X'o9!sx&_s!ttp8!ttt8!ttf!zp+!{f%8!uip1!uic!#O>+;!#W@$byte!w]odsD!#aCc!#><4lit_buf!#ILq;ds_sym_nex!#A=n:!s}&end!s|ropt_len!s|n=!#Z&%ic!t#r:!#E<&e!#RArinsert!#X'n3!tprbi_buf!zgrbi_vali!#Y&rhigh_water!#3]b!#?q%!#>|o16!#CZ+!#;=$7ListDef6repeat!$6=s9sub_zeroZ!$1A8!#iP$fl!#hVA3inj!$,l>7Inj_Z_!t3-7!s`&9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$9a$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`&!#=un2_orc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Definition orc (junk : list byte) (i : Z) : Z := bv_unsigned (nth (Z.to_nat i) junk b0).

Lemma orc_range : forall junk i, 0 <= orc junk i < 256.
Proof. intros junk i. unfold orc. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.

Definition sub (junk : list byte) (off n : nat) : list byte := firstn n (skipn off junk).

Lemma sub_length : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof. intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sub_S : forall junk off n, (off < length junk)%nat -> sub junk off (S n) = nth off junk b0 :: sub junk (S off) n.
Proof.
  intros junk off n H. unfold sub.
  assert (E : skipn off junk = nth off junk b0 :: skipn (S off) junk).
  { revert off H. induction junk as [|x junk IH]; intros off H; cbn [length] in H; [lia|].
    destruct off as [|off]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  rewrite E. reflexivity.
Qed.

Lemma sub_app : forall junk off n k, sub junk off n ++ sub junk (off + n) k = sub junk off (n + k).
Proof.
  intros junk off n k. unfold sub. replace (off + n)%nat with (n + off)%nat by lia. rewrite <- (skipn_skipn n off junk).
  generalize (skipn off junk) as l. intros l. revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn firstn Nat.add app].
  - rewrite !firstn_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sub_all : forall junk, sub junk 0 (length junk) = junk.
Proof. intros junk. unfold sub. cbn [skipn]. apply firstn_all. Qed.

Fixpoint concat_subs (junk : list byte) (off : Z) (sizes : list nat) : list byte :=
  match sizes with [] => [] | n :: r => sub junk (Z.to_nat off) n ++ concat_subs junk (off + Z.of_nat n) r end.

Lemma concat_subs_eq : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off H0; cbn [concat_subs sum_nat].
  - unfold sub. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (off + Z.of_nat n)) with (Z.to_nat off + n)%nat by lia. apply sub_app.
Qed.

Fixpoint ole (g : Z -> Z) (b : Z) (n : nat) : Z :=
  match n with O => 0 | S n' => g b + 256 * ole g (b + 1) n' end.

Lemma ole_nonneg : forall g, (forall i, 0 <= g i < 256) -> forall n b, 0 <= ole g b n.
Proof. intros g Hg n. induction n as [|n IH]; intros b; cbn [ole]; [lia|]. specialize (IH (b + 1)). specialize (Hg b). lia. Qed.

Lemma ole_app : forall g n k b, ole g b (n + k) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) k.
Proof.
  intros g n. induction n as [|n IH]; intros k b.
  - cbn [Nat.add ole]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. cbn. lia.
  - cbn [Nat.add ole]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.succ (Z.of_nat n)) by lia. ring.
Qed.

Lemma bytes_orc : forall junk n off, (off + n <= length junk)%nat ->
  bytes_le_to_Z (sub junk off n) = ole (orc junk) (Z.of_nat off) n.
Proof.
  intros junk n. induction n as [|n IH]; intros off H.
  - reflexivity.
  - rewrite sub_S by lia. cbn [bytes_le_to_Z ole]. rewrite IH by lia.
    rewrite lor_shiftl8_add.
    + change (orc junk (Z.of_nat off)) with (bv_unsigned (nth (Z.to_nat (Z.of_nat off)) junk b0)).
      rewrite Nat2Z.id. replace (Z.of_nat off + 1) with (Z.of_nat (S off)) by lia. reflexivity.
    + pose proof (bv_unsigned_in_range 8 (nth off junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R.
    + apply ole_nonneg. apply orc_range.
Qed.

Lemma le_ole : forall junk n off, 0 <= off -> off + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) off n) = sub junk (Z.to_nat off) n.
Proof.
  intros junk n off H0 H. rewrite <- (Z2Nat.id off) at 1 by lia. rewrite <- bytes_orc by lia.
  rewrite <- (sub_length junk (Z.to_nat off) n) at 1 by lia. apply Z_to_le_bytes_inv.
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.

Lemma wrap8_g : forall i, wrap8 (g i) = g i.
Proof. intros i. rewrite wrap8_mod. change (2^8) with 256. apply Z.mod_small. apply Hg. Qed.

Lemma init_u8_ole : forall b i, init_u8 g b i = ole g (b + i) 1.
Proof. intros b i. unfold init_u8. cbn [ole]. rewrite wrap8_g. lia. Qed.

Lemma init_u16_ole : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof. intros b i. unfold init_u16. cbn [ole]. rewrite !wrap8_g. lia. Qed.

Lemma init_u32_ole : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof.
  intros b i. unfold init_u32. rewrite !init_u16_ole. change 4%nat with (2 + 2)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 2) with 65536. change (Z.of_nat 2) with 2.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia. replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia. reflexivity.
Qed.

Lemma init_u64_ole : forall b i, init_u64 g b i = ole g (b + 8 * i) 8.
Proof.
  intros b i. unfold init_u64. rewrite !init_u32_ole. change 8%nat with (4 + 4)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 4) with 4294967296. change (Z.of_nat 4) with 4.
  replace (b + 4 * (2 * i)) with (b + 8 * i) by lia. replace (b + 4 * (2 * i + 1)) with (b + 8 * i + 4) by lia. reflexivity.
Qed.
End Init.

Lemma le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le2_Z : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof. intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le1_Z : forall v, [Z_to_bv 8 v] = Z_to_le_bytes 1 v.
Proof. reflexivity. Qed.

Lemma swrap32_le : forall v, Z_to_le_bytes 4 (swrap32 v) = Z_to_le_bytes 4 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 4 (swrap32 v) 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). f_equal.
  unfold swrap32, two31. rewrite wrap32_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.
Lemma swrap64_le : forall v, Z_to_le_bytes 8 (swrap64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 8 (swrap64 v) 64), <- (Z_to_le_bytes_mod 8 v 64) by (cbn; lia). f_equal.
  unfold swrap64, two63. rewrite wrap64_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Local Transparent zseq.
Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).

Lemma le1_orc : forall off, 0 <= off -> off + 1 <= LEN -> [Z_to_bv 8 (init_u8 g off 0)] = sub junk (Z.to_nat off) 1.
Proof. intros off H0 H. rewrite le1_Z, (init_u8_ole g (orc_range junk)), Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le2_orc : forall off, 0 <= off -> off + 2 <= LEN -> le2 (wz (init_u16 g off 0)) = sub junk (Z.to_nat off) 2.
Proof. intros off H0 H. rewrite le2_Z, (init_u16_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, (init_u32_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc_s : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (swrap32 (init_u32 g off 0))) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, swrap32_le, <- le4_Z. apply le4_orc; assumption. Qed.
Lemma le8_orc : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, (init_u64_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le8_orc_s : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (swrap64 (init_u64 g off 0))) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, swrap64_le, <- le8_Z. apply le8_orc; assumption. Qed.

Definition jw (off : Z) : word := wz (init_u64 g off 0).
Definition jp (off : Z) (n : nat) : list byte := sub junk (Z.to_nat off) n.

Lemma u8_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = g (off + i)) ->
  map (fun i => Z_to_bv 8 (f i)) (map Z.of_nat (seq s n)) = sub junk (Z.to_nat off + s) n.
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map]. rewrite sub_S by lia. f_equal.
  - rewrite Hf by lia. unfold orc. replace (Z.to_nat (off + Z.of_nat s)) with (Z.to_nat off + s)%nat by lia.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
  - replace (S (Z.to_nat off + s)) with (Z.to_nat off + S s)%nat by lia. apply IH; [exact H0| lia|]. intros i Hi. apply Hf. lia.
Qed.

Lemma av8_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = g (off + i)) ->
  av8 a n = sub junk (Z.to_nat off) (Z.to_nat n).
Proof.
  intros a off n H0 Hn H Hf. unfold av8, zseq.
  rewrite (u8_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma u16_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 2 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = ole g (off + 2 * i) 2) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 2 * s) (2 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite le2_Z, le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 2 * Z.of_nat s)) with (Z.to_nat off + 2 * s)%nat by lia.
  replace (Z.to_nat off + 2 * S s)%nat with (Z.to_nat off + 2 * s + 2)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av16_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av16, zseq.
  rewrite (u16_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  f_equal; lia.
Qed.

Lemma avct_orc : forall (fc dl : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get fc i = ole g (off + 4 * i) 2) ->
  (forall i, 0 <= i < n -> arr_get dl i = ole g (off + 4 * i + 2) 2) ->
  u16s (avct fc dl n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros fc dl off n H0 Hn H Hfc Hdl. unfold avct, zseq.
  change (map (ctw fc dl) (map Z.of_nat (seq 0 (Z.to_nat (2 * n)))))
    with (map (fun k => wz ((fun k => if Z.even k then arr_get fc (k / 2) else arr_get dl (k / 2)) k)) (map Z.of_nat (seq 0 (Z.to_nat (2 * n))))).
  rewrite (u16_map_seq _ off (Z.to_nat (2 * n)) 0); [f_equal; lia| exact H0| lia|].
  intros k Hk. cbv beta. destruct (even_div2_cases k ltac:(lia)) as [[E D]|[E D]]; rewrite E.
  - rewrite Hfc by lia. f_equal. lia.
  - rewrite Hdl by lia. f_equal. lia.
Qed.

Lemma u32_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite le4_Z, Hf by lia. rewrite le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
  replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av32_orc_s : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = swrap32 (ole g (off + 4 * i) 4)) ->
  u32s (av32 a n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av32, zseq.
  rewrite (u32_map_seq (arr_get a) off (Z.to_nat n) 0); [f_equal; lia| exact H0| lia|].
  intros i Hi. rewrite Hf by lia. apply swrap32_le.
Qed.
End Cells.

Lemma arr_u8_of_get : forall junk off n i, arr_get (arr_u8_of (orc junk) off 1 n) i = orc junk (off + i).
Proof. intros. unfold arr_u8_of. rewrite arr_get_init. unfold init_u8. rewrite wrap8_g by apply orc_range. f_equal. lia. Qed.
Lemma arr_u16_of_get : forall junk off stride n i, arr_get (arr_u16_of (orc junk) off stride n) i = ole (orc junk) (off + stride * i) 2.
Proof. intros. unfold arr_u16_of. rewrite arr_get_init, (init_u16_ole _ (orc_range junk)). f_equal. lia. Qed.
Lemma arr_s32_of_get : forall junk off stride n i, arr_get (arr_s32_of (orc junk) off stride n) i = swrap32 (ole (orc junk) (off + stride * i) 4).
Proof. intros. unfold arr_s32_of. rewrite arr_get_init, (init_u32_ole _ (orc_range junk)). f_equal. f_equal. lia. Qed.

Lemma cb_sub : forall m A (junk : list byte) (off n : nat), rw_cells psegs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells psegs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB psegs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply rw_cells_app in S. destruct S as [_ S]. apply rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ : forall m A (junk : list byte) (off n : Z), rw_cells psegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells psegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

(* a word the oracle reads from bytes the
   memset zeroed is 0. *)
Lemma ole_zero : forall g n b, (forall k, b <= k < b + Z.of_nat n -> g k = 0) -> ole g b n = 0.
Proof.
  intros g n. induction n as [|n IH]; intros b H; cbn [ole]; [reflexivity|].
  rewrite H by lia. rewrite IH by (intros k Hk; apply H; lia). lia.
Qed.

Lemma jw_zero : forall junk off, 0 <= off -> (forall k, off <= Z.of_nat k < off + 8 -> nth k junk b0 = b0) -> jw junk off = wz 0.
Proof.
  intros junk off H0 HZ. unfold jw. f_equal.
  rewrite (init_u64_ole (orc junk) (orc_range junk)). rewrite Z.add_0_r.
  apply ole_zero. intros k Hk. unfold orc. rewrite HZ by lia. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition dsA_raw (pS pPB pPO pGZ pW pP pH : word) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 pS;
   C4 (wz (ds_status s)); CB 4 h1;
   C8 pPB;
   C8 (wz (ds_pending_buf_size s));
   C8 pPO;
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ;
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 pW;
   C8 (wz (ds_window_size s));
   C8 pP;
   C8 pH;
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

(* 1.4: the tail takes bi_used (junk h3) and slid (junk h4), each followed by a zero pad; high_water at 5952. *)
Definition dsD_raw (pSB : word) (s : deflate_state) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 pSB;
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].

Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells psegs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells psegs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_dinit_kit ()) [] "#+/Cp%1p%2p%3p%4p%5p%6p%7p'2g0000g001LS1!s-$fS11g002ES12g002eg003HS13g003fS14Q!s%$g004KS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g0050S1;g005PS1<Q!si'!sl%5nS1=!s4$!s++=!s2'!t+&>O1S1?O1S1@O1S1AO1!s$1S1BO1S1CO3S1Dg006SQ!uB$80S1Eg008NS1FQ1:O1S1GQ1BO3p,1Hg008nS!s-$:<S1Ip,1mp,2Asg00;HS1Jg00;hS1Kg00=5S1LQ1C!uN+g00>BS1MQ1KO1O3O4g00>bS1NQ11Q1C!s+$HQ!s{-Q1JQ1KQ1Lf0!sk+Q!sf-i201npB0120f0Q1:f2O6!si;Q1:!sj8g00?@!sU+!sI&g00@RS1OQ!w@,!w52!w+&P!s,%Q!vt,Rf0g00A0Q1DQ10Q1EQ1Gg00AWS1SQ1OQ1BO2S1TO3S1Ug00B4S1V!up$E!sU$1O1Q1F!s`%O1!s?$1g00BY!ss'Ff!sI%f0O1O3!sZ%f1f0O3g00C6!s1$2O3i211y!v9$1i221x!s1$2Q1:!t]%CYS1W!tk%O2S1X!wE$EQ!tq$f0O2!sU%S1YQ1BO1g00D3S1Z!sI$!ty%EQ1;Q1Ef0!t#'FQ1Yg00DXS1[Q1B!s%$!t0%BO2O<O<f3O4S1\Q!um$EE!yq&]g00EjS1^!v:$!t[$_g00FFS1`!vM,ag00FhS1bg00GBS1cg00G]S1d!sI,e!v?'T!zk$O2Q1cQ1^!tV$OO2S1f!sG-OO3O2O2S1g!s5$EQ1Mg00H9S1h!ud$HeS1iQ!s3&IES1j!wU$g00IcS1k!s3'JAS1lg00JeS1m!s;'KPS1ng00KoS1oQ1og00LOS1pg00LoS1qQ!|m$MZS1r!tH$!tk$sg00N=S1tQ1s!zR$NdS1uO7g00ODQ!t'&Q1pO2S1vg00Off0f2Q1Wg00PXS1wg00Q8S1xO2!u]$!s6$Xf0f2O2Q1xO3dg00RD!t?%f!{_$S1yi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!wl&OO2f0i267__arith!sD$6S1zi272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y%$Q1]Q1_Q1aQ!wY-!wG$Q!wO&Q!wJ&Q!wE&Q1l!v6,nQ!w1$Q1pQ!w#$Q1sQ1tQ!w$&RO2S1{O4Q1uO7Q1vQ1y!uh%!u\%!uS1RO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|,'JQ1hg00RcS1|g00SOS1}!xj%T8S1~!s1&a!s-%UB!#3Y$2S20g00U`S21!s@%VIS22Q22g00VhS23O1O1S24O2S25O3Q!sz$Q!su$Q20Q!s\$Q22Q!sO$2O3!s8'3O2O3S26O3g00WGS27!#5]%h!#3M$!{T+X3!tF%XQS28Q1Ef2O2f!wD+O4S29Q!{h,XoS2:!wN7g00YSS2;!sB:Z7S2<!sB;[S2=!sB7f4O6S2>!xh@g00[?S2?!v4$4!vs+@g00[bS2A!y&'BO2S2B!y&&S2CO7Q!t_9!y~A2BQ!}j&!ys%!u/:5O6S2DO7!~/$\IS2EQ1oO1Q!vZ9!tAB!uR%5O2S2FQ2AQ2@!tL+!s}&!v?B\kS2G!|4'{O3Q1tQ2F!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#8z$<i2=4__p!sB%=i2>4__p!sB%>!|#1bQ1cf!#4U$Ef1!#7T-ff3O2O!sA+f2O3Q1^g00]NS2H!}U+2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,OO3S2IQ1ef1Q1Gf2f4O6!~CAO9!#?0+Q2H!#?3%OO2S2J!#?;,;Q1RO1S2Kg00]kS2L!#?$%!s@$OO1Q2KO3S2M!#?[-S2NO4g00_9S2O!xA$J!v7$!t='f0Q2NO4i2?1z!v_$?f0!#BC&_U!s0$O1!#@x4!s|&`6!s9/g00aKg00b]S2P!tj+!u=$QQ!s8-!#@v$7O1S2!uF$SO2S2T!sH4!sC%UO1S2VO2S2W!sj54!#Eh,!#A\$2X!#AS%2YO1S2ZO2S2[!s_;4Q1PO1S2\O1S2]O1S2^O1S2_O1S2`O2S2a!tc5Y!t+%bO2S2c!t`=!tV'!sT%dO2S2eg00cjg00eBS2f!#DO&1p,1bp,2csO3S2gg00fPS2h!s}-!tm%iQ22!s%$4O1S2jO1S2kO3Q!sP014Q1QO1S2lO1S2mQ!sH6=!vS-6O1S2nO1S2oO1S2p!tz%qQ2j!t#7AO1S2rO1S2sQ!tI9!uo%o!um,t!sO$O=S2uf0g00g]S2vg00h8S2wQ1cQ!s+%10Q11Q12Q19Q!{;02iO1S2x!sl$S2yO2!s0&z!sb,!s+;!sz=mO1S2{!sp&|!sz+}!snSqO1S2~!vK$S30O2!s0&1!tdYsO1S3!tZ&33!td'34!u`E!t:UtO1S35!t0&6!t:+7!t:]!s+>2wO2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2g00hTS3`Q2vQ2wQ3_Q!s2&zQ3^g00i0S3a!w0'!zv$g00jES3bg00k0S3cg00kJS3d!sD%O2S3eQ1:O2Q1^Q2H!#M&$Q2iO2S3f!|e$6O1S3gO2S3hQ1GO2Q!#O$'3cQ1F!#:Q$kaS3iQ3eQ3hg00lCS3j!#O4$!#MX,Eg00liS3k!s\$!s%$2Hg00mIS3lQ2xQ3fQ!#N4DQ1[Q2iQ2i!#N/%2iO2O<Q2kQ3g!s9&!t|%mOB!#Og$Q1XO<!#F>&`!uU'!#=0$Q!#Mk$!uf%n!#MJ%3fQ2i!#Mk,2i!#9:$3o!sG,!#Mk&!s2$!#G25Q1|!#F+%25Q26O3Q!#EZ0S3p!#Ib'!#E:+!#AY:!#E08!#CJ:!#DcAQ!#B#$!#DI$!up%q!#AE&!#DFX3q!#DF1D!sq%!#C~@2C!#CIGQ!#CD$2F!u$&!xL%r!#CO%!#D<&O8S3s!#CR<!#CJ$!#CB$!#C:$!#C2C0!xs-3o!#C2/2Q1BO3S3t!|C%f2!tc$f3!#C0&S3u!#C3C2IQ3nQ1Gf1f2f8!#B~<O4O4!~L']Q!~X,\!s2-[!s2-Z!s2-Y!s2'}Q3XQ!~w-{!|>$bQ3cQ3d!s5%O2S3v!~h6mO2S3w!w<&x!~`:Q3iQ3vQ3xQ!~V7Q!~Q1Q3lQ2{Q3w!~LKmQ2m!~L'm!~L-!~A@m!~A3!u?$y!}x'wQ2m!~A/m!~A&z!sG,!~A,w!~A3!}s~!}sP!uJ${!}sb{!}s@!|du!w>+3z!|d&!|=Jy!|=RW!{q-V!s2-U!s2&31Q3T!{}/~Q2j!{}-~Q2jO2S3|!{}6qO2S3}!#FO&!#Ip$3~O2S40!|2?|Q40!|2L~Q3}!|2KqQ2q!|2'q!|2%jQ3~!#;X&~O2!|:>q!|:3qO2S41!{q'}Q2q!|:/q!|:%42!sG,!|:,}!|:~!|:`!uJ$3!|:a43!#;/~!#;/2~O2!#;+3!}Cs!xG+42!}C'!#:t,~!#:t-!}ZG41!}ZRS!}N-R!s2-Q!s2-P!}f'4Q3O!}f-32!#:e/!#L'$2S44!}f6sO2S45!#:e$46!}Y>44Q46!}YK32Q45!}YKsQ2s!}Y's!#:eJs!}Q3!u?$7!}0&45Q2s!}Q/!#ZS%48!sG,!}Q+45!}Q~!}Q`!uJ$9!}Qb9!#:e~!#:e5!w>+48!#:eO47!|1RN!{q-M!s2-L!s2-K!s2-J!s2-I!s2-H!s2-G!s2-F!|m'7Q3E!|m/5!|m15!|m&:!|m6tO2S4;!|m&<!|m?:Q4<!|mL5Q4;!|mKtQ2t!|m't!|mKt!|m3!u?$=!|L';Q2t!|m/t!|m&>!sG,!|m,;!|m~!|m`!uJ$?!|mb?!|m~!|m7!w>+4>!|mQ=!|mRD!{q-C!s2-B!s2-A!s2-@!s2-?!s2->!s2-=!s2-<!s2-;!s2-:!s2-9!s2-8!s2,2wQ3`Q3`O4!s$ug00mlS4@!#lL$g00o;S4AQ2QO1!s9'10HS4Bg011US4CQ13Q14Q2UO1S4DO1S4Eg012;Q2gO1O2O1S4F!#mA+2kQ2yO2S4G!s:&4AQ2T!t&'Q4AQ4CQ!sh$3P!sh-H!sT-W!sT74o!sT-I!sF'B!sF+6E!sF-J!t^1|O2S4K!t0-[!t077X!sh-L!v&+8nQ4CQ18g01:!uj/M!t2-jQ30O2S4N!tf5;!u\/O!sF5<i!sF-P!sF5>>!sF-Q!sF5?S!sF-R!un033O2S4S!un-a!un7@h!sh-T!sT-c!sT/2e!s4,!tL,BB!sb+!sC5CV!sC>Dn!sC>FF!sC>G^!sC3!ue&6O2!uT5I7!sq>JQ!sC>Kl!sC>ME!sC>Nc!sC>P:!sC>QT!sC>R!t_?T!vQ?Ue!sC>W!x2?X!x2?Ym!sC>[!t_/!$9?'!s$HS4U!sKE!s$-1eQ4@Q2uO1eQ1NQ1iQ19O1S4V!#n<0!#vE%pO1S4WO1S4XO1!$+s'3S4YQ4VQ10Q4Vg01\_S4ZQ19g01]<S4[!uN+^DS4\Q!#vD,Q!$2K$!|{$]O1S4^Q!s`'_RS4_!s`+`ZS4`g01agS4a!sh1<!#z3$4b!sp%!vT$S4c!so%Q2y!s/&!tU'Q!tP22S!tP+dO1S4e!sVB1<Q2!ty$!#iF'1S4g!t3CV!t3+hO1S4i!t3E!#z5+>O1S4jO1S4kO1S4lO1S4m!tK-n!ss'!vM&Q4`Q!vC52^O1S4o!vC0p!vC'|!u6CZ!u6+qO1S4r!u6E!#;5$s!tv-t!s[%f0!sc&30!u/H!#zB+n!#z@%4uO1S4v!uA0w!sr4!so7!v[%xO1S4y!th-z!scH!tT%!wP%{!tW%|O1S4}!sp-~!spL4Q1?O1S50!sp$5!s'$2!sp,53!vD'3!wbC`!wb'54O1S55!yrH2lO1S56O1S57!tD-8!t;Cb!t;+9O1S5:!sVCd!sV+;O1S5<!wmID!v3%=!th->!wjN2R!$$\'5?!sj-@!wdO=!#3^$5!$LF'S5B!sr-C!t^N!sj/D!sj-E!v+IW!s`%F!s`-G!y4'6!wG2g01c5!xa94u!sn%H!|G/5I!tRIx!sb%J!tR-K!|DOk!ux,L!sj-M!sj4!~a:4|!sc%N!u30O!tQO{!tQ,P!tQ-Q!sjH5!s`&R!s`-S!xqO0!tL,T!sj-U!sjH2r!s`%V!s`-W!tLN1@!tL,X!sj-Y!tLI_!s`%Z!s`-[!x#K!}H&]!tO,\!x10]!soO!sr%\O1S5^!sw,_!sw0`!w\O!sl-a!uT-b!tcK56!sc%c!tQ0dQ1M!#A~$5eO3O3S5fO3S5g!#BZ0S5h!s/'iO3!s$[!tx&2MQ5eO3S5jO3i2@1lpB012@Q1NQ!#CR25H!#CB%!s%+!}S-kO3S5l!#CT'!u~'!#Bv%Q!#B65!#Ag'!#A;'!#@l'!#@$'!#?O4!#?$'!#>T%Q4!zJ'!#>U+!#=j'!#=6'!#<M&!#;d4!#;='!#:a'!#::'!#9k'!#9:'!#8W'!#7l'!#71'!#6X3f0Q!we`5jO3!wR=1OO1Q!w;%m!w;2!#A^'!w:~!w:~!w:_Q5l!w;4S5nO3S5oO3S5pO3S5q!w13S5rO3S5s!s4'tO3S5uO3S5vO3S5wO!wYI2S!wY+x!{n35m!v4'!wZ3f0Q!t0L4f!t0+y!t0MQ5x!t9,v!um,!uECV!t;+z!t;VQ5!uW-u!tD,!u[Em!tF+{!tF_Q5z!tO,t!tO/!uqEZ!tQ+|!tQhQ5{!s\'!|l3f0Q!z8'!trP4s!tr+}!tr~!tr$Q5!t{-r!t{7!vqE`!t}+~!t}~!t}1Q5}!sJ'!#4__f0Q!#3<4!s$9!u}B57!u}'60!u}~!u}yQ5!sA&f0Q5p!v&E!s$%!y/Cb!v0+1!v0~!v0~!s/$6!se&f0Q5o!v3E!s$'!v;Cd!v;+2!v;~!v;~!v;0Q61!s/%f0Q5n!v<E!s$,!#5cBbO1!$QM$63!vF;!#AM'!vE~!vErQ62!vF6S64!s515O!vLRo!vL+6!yl<6!#J?'!vMNf0Q!t\Uv!t\+7!t\qQ6!#DE&!x'Of0Q!w#1!uFR5N!uF+8!uF~!uFLQ67!sA'!zKd!sJ&!#HiZ!s/&!#[F&!#Zc&f0Q!#R0&!s$]!w\C\!w\+9!w\~!w\~!w\~!w\8Q6!#N['!#^$&!#]O'!#\l'!#\;'!#[X'!#[#&f0Q!#W^2!s$c!xQC_!xQ+:!xQ~!xQ~!xQ~!xQwQ69!s/%f0Q5f!x-E!s$Q!x\Cc!x\+;!x\~!x\~!x\~!x\~19Q6!#ZK'!#cu%f0Q!#c6$!s$s!#>yBy!xr+<!xr~!xrU!#_i+!xq~!xq~!xqUQ6;!#gn$6=!x%%S6>O3S6?O3S6@O3S6AO3S6BO3S6C!sF%DO3S6E!sT'FO3S6GO3S6HO3S6IO3S6J!xz/S6KO3S6LO3!s$A!yJC}!yJ+M!#3>~!#3>T6!#d%%f0Q!u\d52!u\+N!u\~!u\^Q6!#D++6K!ueC!ugE=!ug+O!ug~!uggQ6N!sS'!~jNf0Q!{v1!s$E!vQC?!vQ+P!vQ~!vQ~!vQBQ6!#}}%f0Q6I!vNE!s$1!v\CB!v\+Q!v\~!v\~!v\KQ6P!s/%f0Q6H!vWE!s$3!vgCD!vg+R!vg~!vg~!vgTQ6!#<l%f0Q6G!v`E!s$5!vrCF!vr+S!vr~!vr~!vr]Q6R!s/%f0Q6F!viE!s$7!v}CJ!v}+T!v}~!v}~!v}fQ6!#Dh&!#EO3f0Q!#C_&!s$Y!wFCL!wF+U!wF~!wF~!wF~!sA$T!s/%f0Q6D!w5E!s$?!wQCP!wQ+V!wQ~!wQ~!wQ~!wQ/Q6!#Mv&!#NB&f0Q!#Ly$!s$a!wgCR!wg+W!wg~!wg~!wg~!wgAQ6!vG&f0Q6B!wPE!s$E!wrCT!wr+X!wr~!wr~!wr~!wrJQ6!#We%f0Q6A!wYE!s$G!w}CV!w}+Y!w}~!w}~!w}~!w}SQ6X!s/%f0Q6@!wbE!s$I!x0CX!x0+Z!x0~!x0~!x0~!x0\Q6!uN&f0Q6?!wkE!s$K!x;CZ!x;+[!x;~!x;~!x;~!x;eQ6Z!s/%f0Q6>!wtE!s$M!xFCa!xF+\!xF~!xF~!xF~!xFnQ6!#l];f0Q!#lN&!s$o!xg6M!xP~!xP~!xP~!xP~!xP-Q6\!xQxf0!xP'S6]Q2O!$wW$dB!~>+!%&E$1Q5k!s/&2!s/45!s/F!s\G!$y5%!s4'j!sa<2!tZs!t$P2!s/~!s/7MQ11!$~-L!s$OS6^O3S6_Q6]Q1WQ4VQ6_O2!#8+01OO1g01eXQ6^O1O3g01fd!sF'6!&-?$!%=c$z!%7}$S6`O4O6Q5jg01h=Q19Q2MO2O6Q5bg01h[S6!%@l'5a!sc'!&0Hj5aO2S6b!%;h&!&0H@5a!&0H19!t]'!%gg,26!%g\26c!%?9+8Q1Ef1O2S6d!%?CB!%>jE!&+M+6e!%QeN6bQ!%ec'!&&4+!%>J@!u[$!%>#%1BO3S6f!%D}%5a!%dy$1!%Q',12;f0Q1Gf6O2S6g!vR/!x\%[Q!xE-Z!xEtZO2S6h!xEJZ!xE=!x&-!wxE!wKRh!wKY!w>,Z!w>8Q!w57Y!w5/X!w5tXO2S6i!w5JX!w5~!w5>i!w5cX!w5MW!w5/V!w5tVO2S6j!w5JV!w5~!w5>j!w5cV!w5MU!w5/T!w5tTO2S6k!w5JT!w5~!w5>k!w5cT!w5MS!w5/R!w5tRO2S6l!w5JR!w5~!w5>l!w5cR!w5MQ!w5/P!w5tPO2S6m!w5JP!w5~!w5>m!w5cP!w5MM!w5/L!w5tLO2S6n!w5JL!w5~!w5>n!w5cL!w5MK!w5/J!w5tJO2S6o!w5JJ!w5~!w5>o!w5cJ!w5MG!w5/F!w5tFO2S6p!w5JF!w5~!w5>p!w5cF!w5ME!w5/D!w5tDO2S6q!w5JD!w5~!w5>q!w5cD!w5MC!w5/B!w5tBO2S6r!w5JB!w5~!w5>r!w5cB!w5M@!w5/?!w5t?O2S6s!w5J?!w5~!w5>s!w5c?!w5M>!w5/=!w5t=O2S6t!w5J=!w5~!w5>t!w5c=!w5M3!w5/2!w5t2O2S6u!w5J2!w5~!w5>u!w5c2!w5L4~!w5-4}!w5s4}O2S6v!w5I4}!w5~!w5>v!w5b4}!w5Mz!w5/y!w5tyO2S6w!w5Jy!w5~!w5>w!w5cy!#3SLdg01imS6x!#3X'c!#3XscO2S6y!#3XIc!w:~!w:>y!#3Xbc!w:M`Q!w5-_!w5t_O2S6z!w5J_!w5~!w5>z!w5c_!w5M]!w5/\!w5t\O2S6!'$rI5\!w5~!w5>{!w5c\!w5MO!w5/N!w5tNO2S6|!w5JN!w5~!w5>|!w5cN!#;vLw!w5-4v!#;vsvO2S6}!#;vIv!w5~!w5>}!#;vbv!w5Mp!w5/o!w5toO2S6~!w5Jo!w5~!w5>~!w5co!w5Mc!w5/b!w5tbO2S70!w5Jb!w5~!w5=70!w5cb!#7bL<g01kAS71!w:'2d!w:s2dO2S72!w:I2d!w:~!w:>2Q70!w:_2d!yE%!w:G:Q!w5-!{It2!{I$3!w5J!{I~!{I?3!w5cb!w5M8!w5-57!#@,s7O2S74!#@,I7!w5~!w5>4!w5b57!w5M5!{D/`!{Dt`O2S75!{DJ`!w5~!w5>5!{Dc`!w5L4t!w5-4s!#;vssO2S76!#;vIs!w5~!w5>6!w5b4s!w5Mr!{D/!$Cts2ZO2S77!{DJ!$Ct~!$Ct<77!{DcZ!w5Mn!{D/m!{DtmO2S78!{DJm!w5~!w5>8!{Dcm!w5Mi!{D/!$Cts2VO2S79!{DJ!$Ct~!$Ct<79!{DcV!w5Mg!{D/f!{DtfO2S7:!{DJf!w5~!w5>:!{Dcf!w5Me!{D/S!{DtSO2S7;!{DJS!w5~!w5>;!{DcS!w5M^!w5-1OQ6`!uY~!uY,1s!uYb!#UO&!#FjFIg01lS!#J{'H!yjs5HO2S7<!yjI5H!yj~!yj><!#J{bH!w7L1JQ19Q!&op&mg!&Jf/4!&NN&Q5eO3g01o4!#6['!$[os4XO2S7=!#6[I!$[o~!$[o<7=!t{&1<!'j{%!#6h_X!sn,!wrH0Q4Vg020FS7>!x$$!&oy$]O!&kn'!&wX&!&wM-4d!sF,!&w6,4h!s=,!&vw'!&v`&!&vU-4q!sO,!&v>%Q!&u}'!&ur+!&u['!&uD'!&u,'!&tn&!&tc-54!s|,!&tL,59!s=,AQ5;O1Q!&mLRQ7>Q2NO1S7?O3e!$yX%7>Q2uO1Q!s:$O7i2A2GA!vz$!s+&i2B2H'!s2$B!s+%i2C4LENZ!s4$Ci2D3LEN!s3$Do").
Qed.

Lemma recast_Bi :
  rw_cells psegs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells psegs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

(* 1.4: deflateInit2_ zeroes the state past its first 8 bytes (memset(s + 8, 0, 5960)) before the recast, so every
   byte from 8 on is 0. The tail's two pads are zero cells, and high_water (5952) reads the same zeros the 1.3.1
   oracle reads at 5944. *)
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells psegs m (As + 5881)
    (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_dinit_kit ()) [] "#%]tp%1p%2p%3p%4p%5p'2g0000g001LS1!s-$fS11g002ES12g002eg003HS13g003fS14Q!s%$g004KS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g0050S1;g005PS1<Q!si'!sl%5nS1=!s4$!s++=!s2'!t+&>O1S1?!s2%@!s,%AO1!s$,S1BO1S1CO3S1Dg006SQ!uB$80S1Eg008NS1FQ1:O1S1GQ1BO3p,1Hg008nS!s-$:<S1Ip,1mp,2Asg00;HS1Jg00;hS1Kg00=5S1LQ1C!uN+g00>BS1MQ1KO1O3O4g00>bS1NQ11Q1C!s+$HQ!s{-Q1JQ1KQ1Lf0!sk+Q!sf-i201npB0120f0Q1:f2O6!si;Q1:!sj8g00?@!sU+!sI&Q1<!vm'!v|/!w&+?!vh/!vp,O!s^'!sO+>!sE/Pf0g00A0Q1DQ10Q1EQ1Gg00AWS1Qg00@RS1RQ1BO2S1SO3S1Tg00B4S1U!v8$E!sZ$1O1Q1F!se%O1!s?$1g00BY!sx'Ff!sI%f0O1O3!sZ%f1f0O3g00C6!s1$2O3i211y!vY$1i221x!s1$2Q1:!tb%CYS1V!tp%O2S1W!we$EQ1QQ1Rf0O2!sU%S1XQ1BO1g00D3S1Y!sI$!ty%EQ1;Q1Ef0!t#'FQ1Xg00DXS1ZQ1B!s%$!t0%!ug$[O<O<f3O4S1\Q!up$EE!z<&]g00EjS1^Q1R!t^&_g00FFS1`Q!vP+ag00FhS1bg00GBS1cg00G]S1d!sI,e!vB'S!{6$O2Q1cQ1^!tY$RO2S1f!sG-RO3O2O2S1g!s5$EQ1Mg00H9S1h!ug$HeS1iQ!s3&IES1j!wX$g00IcS1k!s3'JAS1lg00JeS1m!s;'KPS1ng00KoS1oQ1og00LOS1pg00LoS1qQ!}8$MZS1r!tH$!tk$sg00N=S1tQ!s<&OO2S1u!{$$NdS1vO7g00ODQ!t6&Q1pO2S1wg00Off0f2Q1Vg00PXS1xg00Q8S1yO2!uh$!s6$Xf0f2O2Q1yO3dg00RD!tJ%f!|5$S1zi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!ww&OO2f0i267__arith!sD$6S1{i272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y4$Q1]Q1_Q1aQ!wd-!wR$Q!wZ&Q!wU&Q!wP&Q1l!v6,nQ!w<$Q1pQ!w2$Q1sQ!vu,PO2S1|O4Q1vO7Q1wQ1z!uh%!u\%!uS1PO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|;'JQ1hg00RcS1}g00SOS1~!xu%T8S20!s1&a!s-%UB!#85$2S21g00U`S22!s@%VIS23Q23g00VhS24O1O1S25O2S26O3Q!sz$Q!su$Q21Q!s\$Q23Q!sO$2O3!s8'4O2O3S27O3g00WGS28!#63%h!#3[$!{_+X3!tF%XQS29Q1Ef2O2f!wD+O4S2:Q!{s,XoS2;!wN7g00YSS2<!sB:Z7S2=!sB;[S2>!sB7f4O6S2?!xh@g00[?S2@!wI$4!vs+Ag00[bS2B!y&'BO2S2C!y&&S2DO7Q!t_9!y~A2C!y~$s!ys'!u/:5O6S2EO7!~/$\IS2FQ1oO1Q!vZ9!tAB!uR%!xp$GQ2BQ2A!tL+!s}&!v?B\kS2H!sk$uQ1|O3Q1tQ2G!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#90$<i2=4__p!sB%=i2>4__p!sB%>!|#1bQ1cf!#4U$Ef1!#7_-ff3O2O!sA+f2O3Q1^g00]NS2IQ1O!}U%2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,RO3S2JQ1ef1Q1Gf2f4O6!~CAO9!#?^+Q2I!#?a%OO2S2K!#?i,;Q1PO1S2Lg00]kS2M!#?V';Q1OO1S2NQ2LO3S2O!#@4-S2PO4g00`6!t-%KQ2Pg021Xg00b]!#@B-4!s%7@O1S2QO1S2RO1S2S!#?z,2TO2S2Ug00cjg00eBS2V!#A]&1p,1bp,2csO3S2Wg00fPS2X!t=+OQ23!s%1!#EQ$2Y!t''ZO3Q!sW-<!#B/,!s+$!t^%[O1S2\!ta,]Q2Y!s_7!#Bn0!uG%^O1S2_O1S2`O1S2a!sj'bQ25!tK:!tH%!sZ$c!tC,d!tC:!u#/AO1S2eO1S2f!s_,g!s_$O7S2hf0g00g]S2i!#BU$Q12Q19Q!xT,2NQ2ZO3S2jO2!s0$Q1cg00h8S2kQ1cQ!s+5!sn91;Q2]O1S2l!tK$S2mO2!s0&n!sn9!szIbO1S2o!vY$S2pO2!s0&q!sbGdO1S2r!tT&s!t^+t!tLMgO1S2u!s^&v!sh+w!sb&2kO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2g00i0S39!wg0g00jES3:g00k0S3;g00kJS3<!x,&2S3=Q1:O2Q1^Q2I!#G:$!~J%3>!#Iw,5!y8&3?O2S3@Q1GO2Q!#IB'3;Q1F!#4]$kaS3AQ3=Q3@g00lCS3B!#IN$!#Gr,Eg00liS3C!s\$!s%$2Ig00mIS3DQ2NQ3>Q!#HNDQ1ZQ1O!s%$!#HI$OO2O<Q2ZQ3?!s9&3?O2OB!#I~$Q1WO<!#@G&`!u\'!#79$Q!#H#%!um$!#Ka$E!tS$O!#H#-O!#F:$3F!sG-!#H#%!s2$!#A;5Q1}!#@5&6Q27O3Q!#?c0S3G!#Ck'!#?C+!#;b:!#?98!#=S:!#>lAQ!#<0$1u!#;C&!#>DX1u!#>D1E!sq%!#=|@2D!#=GGQ!#=B$2G!#@I%!x>$!#=J$A!#=JE!#=B$!#=:$!#=2$!#=&C0!xb-3F!#=&/2Q1BO3S3H!|9%f2!t]$f3!#=$K2JQ3EQ1Gf1f2f7!#<s<O4O4Q2iQ2kQ38g00hTS3I!s7'7Q!s2,6!s2-5!s2'nQ34Q!~c-lQ2YQ3:Q3;Q3<!s5%O2S3J!~T52]O2S3K!~T$6O1S3LO2S3M!~J:Q3AQ3JQ3MQ!~@7Q!~;1Q3DQ2lQ3K!~6J2]Q2]!}{&2]!~6%YQ3L!~6'!th$N!~9=2]!~92!uR%O!}p'KQ2]!~9-2]!~9&P!sG,!~9,K!~93!}k~!}kJr!v7'S3Q!}va3Q!}v~!}v4!w~$R!}y4S3S!}|r!xM,3P!}|&!}o/L!}o/S3T!}rHO!}rR3!}U-2!s2-1!s2-0!s2,2~!s2'qQ2}!}y/oQ25!}y-oQ25O2S3U!}y6bO2S3V!#Cv&!#FA$3WO2S3X!}~?UQ3X!}~LoQ3V!}~KbQ2b!}~'b!}~%5Q3W!}~'W!#=6>2b!}{3!uT$!#aS&3VQ2b!}{/b!}{&Z!sG,!}{,V!}{~!}{`!uJ$[!}{b[!}{~!}{4!ye$\!#<v~!}x$!xJ+3Z!}x6W!#<iSY!}uQ2|!}E'tQ2{!}E/r!#<@0r!#<@%]!}E6dO2S3^!#5N%_!}8?]Q3_!}8LrQ3^!}8KdQ2d!}8'!t]$`!#<;'!#<0?d!}33!sc$a!|j'^Q2d!}3/d!}3&b!sG,!}3,^!}3~!}3`!uJ$c!}3bc!}3@!#:yt!w>+3b!|#'!#:_Ha!{hRz!#:;,y!s2'wQ2x!{t/u!{t1u!{t&d!{t6gO2S3e!{t&f!{t?dQ3f!{tLuQ3e!{tKgQ2g!{t'g!#E-,!{q@g!{q3!u?$g!{P'eQ2g!{q/g!{q&h!sG,!{q,e!{q~!{q`!uJ$i!{qbi!{q~!{q7!w>+3h!{qQg!{qRkQ3IQ3IO4!s$Eg00mlS3j!#dX+2ZQ2jO2S3k!s:%g00o;S3lQ2UO1!s9'10HS3mg011US3nQ13!#`@,7!#`0'3og022jQ2WO1O2!sd'Q3mQ3nQ!sC$4D!sC>5[!sC31LQ2YQ2mO2!sT'l!sT+71!sq4!sC,8G!t6>9`!sC>;6!sC2g02<K!sE+=X!tr75Q2p!tr,!ss,>m!uH:s!sT4!}M&pO1S3q!uG5@D!sp:v!sp,q!$&K,!s$@S3r!s/$1eQ3jQ2hO1eQ1N!~H$9O1S3s!#ae1TO1Q23Q2ZO1S3tO3S3uQ3sQ10Q3sg01\_S3vQ19Q2jQ!s/$f0!s-%g01_RS3w!u<'1agS3xQ!#in,!#gS3SO1S3y!yh,z!#4L&1S3{!s|%Q!sw'Q!sr<=Q!sj/|!sj-}!sjL4Q!#jH,3~!sj,4!uT&Q2m!u]+]<S41!u]+^DS42!u]@[!t$'O1S43!t&-4!t&&!st'Q!so?!tt%^O1S45!sw/6!sw-7!ugN1=Q45O1S48!sr,9!sr-:!wGN!sj/;!sj-<!vR'2A]!{D+Be!sn9!#m|'4=!si->!wF'p!t^2g01`Z!tc?2`!tc,?!sx%!|a$S4@!sz's!sz-pO1S4A!wXB!#E3$!ti&B!sm'v!s\'A!}K$9O1S4C!}2$4D!}E44EO3S4F!s<1!sp'OQ4CO3S4GO3i2?1lpB012?Q1NQ!}^343O1Q!}V$4H!}V+!sm'!}Q&Q3u!s/'!|]+!{z'!{?4f0Q!td44GO3!tQ>6!tQ+I!tQhQ4H!tZ,E!tZ1!t\A2r!tW&J!tWqQ4I!s/'!{v'!{;'Q!zY5!yo5!yg'f0Q!xy5!uWO1;Q4?O1!#qr$4K!u\~!u\C!#8>&!u[5Q4J!u\$S4LO3S4MO3S4N!ue\3z!ue+O!ueD!tc+!xBuKQ4NO3S4PO3S4QO3S4RO3S4S!u='S4TO3S4U!uMK|!uM+V!x4E4O!uV+!t0M~!t0+W!t0MQ4V!t9,T!wlL49!t;+X!t;VQ4W!sS'!wm<f0Q!w4,!tgM;!tg+Y!tgzQ4X!tp,R!tp5!trE=O1!#~J$4Z!tr~!tr$Q4Y!t{,Q!t{7!t}6g02D3S4[!tV$nQ18!#F7$4\!vx&]!u+,4Af0!sc'S4^Q1!{D$4]O2S4_!um1!#=;/!$+Z+4`!wx+ag02DRS4bQ4`Q2Y!#Rb&!$?2_!$9$$<Q17O1S4cO2S4d!$?E+4`O2S4e!#P=&!$?E=4c!sS$!$?E/9Q3:!#V_%4`Q1FQ2YO1S4fO2S4gQ1B!#V}'4`!#Vr$4h!$:[$4iQ1U!#Pa&^!#V#/^!s=%g02EmQ1^!$J?%!$7@$!s+%2S4jQ4gQ4hQ3B!sk'!s%-2I!sw0!s18!sJ$!s%$V!t;%FK!tF+FnQ2I!tF&4O2i2@1m!s]$@!s+$0S4kQ4`!uh$V!vb'Q4fQ3LQ1Y!#Xy/!#Xv%!t[91!$%l&!$M2$!$L2&4l!#X_+<S4mOB!$Ke&[!#Xd+!y$_!#gs$4eQ!#re'C!xmC4i!xe1O4O4O6!{h+Q4aO3S4n!~J&4]Q4^Q!{d@!$4_+4o!{d+pQ4bQ4o!{_j!{L0oO2S4q!{LJo!{L>oQ!{D%r!{D0o!{D&s!{D&t!{D>4jQ4rQ4s!zz`4k!tY$o!z@'o!z@+!yG}q!yGOt!yGBpO3!yD'[Q19Q4\!#FG%!#S{+f0!yW;!#MM$eO!#Ot,v!#Ha'w!#9p1!sx-Q4u!#7S+!#7P&uO2Q4w!z9$vQ3t!z9tvO2S4x!z9Jv!z9>vQ1FQ3tO1S4yO2S4z!zA0vQ!#8&${!zA&|!zABzQ4{!zAdv!td$V!u^'Q4yQ4c!#5[N4lQ3t!sZ$!sk%cO2O<S4}!{&{xQ4d!{&L|!{&84JQ4bQ2d!yBp!#oh'!y7B2d!y7=2dQ!y/%~!y//2d!y/%50!y/%51!y/B~Q50!y/c!#uI$3`!y#&!x>|3c!x>$S52!xAI51!#4E>JQ4wO3Q4ng02GR!#3<'O1S53g02HL!s3$!#E~~!s/%ZQ4QO3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=!#YC+!th~!s\'!#P4,!s8&!#Rs'aQ4LO3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3g02I<S5LQ3s!s%%!$2M%5MQ!wY$J7S5N!sC&53Q53O4S5!uc&O1S5Pg02J^S5Q!sG$M!sd'RQ!s\%!sm$Q5OO4S5Sg02KKQ5RQ!s1$LAS5T!sJ'OQ!s2%!t4$g02M8!xx$!yT$3S5UQ5PO4S5VQ2jg02MgS5WQ3sQ2jO2Q5=Q5KQ!u9%!t>'Q5PQ5VQ3uQ!sO%3uO2Q5<Q5J!sO94O!sO&4OO2Q5;Q5I!sO:V!sO'VO2Q5:Q5H!sO:W!sO'WO2Q59Q5G!sO92m!sO&2mO2Q58Q5F!sx:H!sx'HO2Q57Q5E!sO:I!sO'IO2Q56Q5D!sO:X!sO'XO2Q55Q5C!sO:Y!sO'YO2Q54Q5B!sO:Z!sO'ZO2Q4QQ5A!ul:p!ul'pO2Q4PQ5@!sx:K!sx'KO2Q4NQ5?!sx:s!sx'sO2Q4MQ5>Q5Q!z,%Q!yX$!#Gn$f0Q4LQ4L!s}'LO2O:O;!s$=Q4GQ4G!sU'GO2O9i2A5lemmapB012Af2!#A@&pQ!#Ss~!#Ss-!#31J!s/&J!sA'!#gx%f0Q!#go$!s$C!#Vg44w!u[~!u[^!#au+!#jT'p!u[&S5X!u^U2O!x;~!x;`wQ!uFE!#Y&,5Yg00_9!#vd$dB!#Ig'OQ1JQ11Q2Z!s/&3t!s8'Y!s/E!sS+!s\?5!s/4!swF!sA0MQ11!#z%DO!xS$ZO3S5[Q5Y!#K@%5[O2!#l9-Ng01eXQ5ZO1O3g01fd!sA'5!$Xu$!#Al${!#@I'6Q4Gg01h=!wO$OO2O6Q4Jf0O6Q4Af1O6O2i2B2ZH!sX$Bi2C2ZB!s2$Ci2D2ZA!s2$DQ4>g02NS!t<'4=!#\fg!$tr,4=O2S5\!#FaE1R!sS$!#Fa1!t]&!$Z0,27!$Y}25]!$1;+9Q1Ef1O2S5^!$1EB!$0lE!$pw+5_!$BMN5\Q!$BB'!$n^+!$0L@!u[$!$0%%1BO3S5`!#OG&=!$Ah$1!$Ah,12;f0Q1Gf5O2S5a!#FX16Q4<g01h[S5b!xJ+;!xJt;O2S5c!xJJ;!xJ=!x/-!w}E!wPRc!#Wa+!wPO!wC,;!$Q#$!wC2Q!w:7:Q!w5-9!w5t9O2S5d!w5J9!w5~!w5>d!w5c9!w5M0!w5-3~!w5s3~O2S5e!w5I3~!w5~!w5>e!w5b3~!w5L3}!w5/|!w5t|O2S5f!w5J|!w5~!w5>f!w5c|!w5M{!w5/z!w5tzO2S5g!w5Jz!w5~!w5>g!w5cz!#3SL@g01im!#7d'?!#7ds?O2S5h!#7dI?!w7~!w7>h!#7db?!w7MBg01kAS5i!#G+'d!w:m3!#?|I!#e'5!w/~1EQ!#c5%!v|U50!vtH7Q!vo,46!{'t6O2S5j!{'J6!{'~!{'>j!#lW+!{'Y6Q4c!{'J4!w5/3!w5t3O2S5k!w5J3!w5~!w5>k!w5c3!w5M!$E9:T!$E9%S5lO1!wY-2T!wYs2TO2S5m!#3dIT!wY~!wY>m!wYb2T!wYL10!$5J$0FS5nQ1!$So$!$Xx%Q3lQ!wW$!$SU&Q5nQ2PO1S5oO3e!#]X%5nQ2!u|$oO3eO7i2E2G!#WE$Ei2F2H'!s2$F!s+%i2G4LENZ!s4$Gi2H3LEN!s3$Ho").
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.

Lemma recast_bytes : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr psegs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma recast_ush : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr psegs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wq := (Z_to_bv 64).

Lemma relro_clean_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m (N1 & N2 & _) a Ha. unfold RELRO_LO, RELRO_HI in Ha. unfold ZL_RELRO_LO, ZL_RELRO_HI in N1. unfold ZL_GOT_LO, ZL_GOT_HI in N2.
  destruct (Z_lt_le_dec (bv_unsigned a) 0x2d6d0); [apply N1| apply N2]; lia.
Qed.

(* 1.4: zcalloc / zcfree are file-static and deflateInit2_ takes their addresses pc-relative (auipc + add); only
   the error path's z_errmsg slot (gzio 1.4: 0x2d630) is still read from the GOT. *)
Lemma got_zalloc_relro : forall m, relro_clean m ->
  rw_cells psegs m 0x2d728 [C8 (wq 0x2d610)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x2d610)]).
  apply (InitMem.rw_cells_recast psegs m 0x2d728 [CB 8 (cells_bytes cs)] cs).
  - apply (InitMem.rw_cells_image0 psegs m 0x2d728 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Lemma cells_merge44 : forall m A pre (a b : word) post, rw_cells psegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells psegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. split; [rewrite length_app, !length_le4; reflexivity| tauto].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cells_split8_0 : forall m A pre post, rw_cells psegs m A (pre ++ C8 (wq 0) :: post) ->
  rw_cells psegs m A (pre ++ C4 (wq 0) :: C4 (wq 0) :: post).
Proof.
  intros m A pre post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. change (le8 (wq 0)) with (le4 (wq 0) ++ le4 (wq 0)). rewrite <- !app_assoc. reflexivity.
Qed.

Lemma u16s_zero_seq : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wq (f i)) (map Z.of_nat (seq s n))) = repeat b0 (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.

Lemma av16_zero : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat b0 (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seq (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.

Lemma c2_u8arr : forall m A (w : word), rw_cells psegs m A [C2 w] -> u8arr psegs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall m A (a : arr),
  rw_cells psegs m A [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (A + 65534) [C2 (wq 0)] -> arr_len a = 32768 ->
  u16arr psegs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534) ++ le2 (wq 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wq 0)) with (repeat b0 2). change (Z_to_bv 8 (0 mod 256)) with b0. rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall m L X, ds_hash_size X = 32768 -> dlens X ->
  rw_cells psegs m (dl_Ah L) [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.

Lemma errmsg6_relro : forall m, relro_clean m -> rw_cells psegs m 0x2d640 [C8 (wq 0x1055e)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x1055e)]).
  apply (InitMem.rw_cells_recast psegs m 0x2d640 [CB 8 (cells_bytes cs)] cs).
  - apply (InitMem.rw_cells_image0 psegs m 0x2d640 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Lemma zs_tail_recast : forall m A pre (jrest : list byte), rw_cells psegs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells psegs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.

Lemma agree_on_trans : forall lo hi m1 m2 m3, agree_on lo hi m1 m2 -> agree_on lo hi m2 m3 -> agree_on lo hi m1 m3.
Proof.
  intros lo hi m1 m2 m3 H1 H2 a Ha. destruct (H1 a Ha) as [E1 W1]. destruct (H2 a Ha) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma agree_on_refl : forall lo hi m, agree_on lo hi m m.
Proof. intros lo hi m a _. auto. Qed.

Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.
