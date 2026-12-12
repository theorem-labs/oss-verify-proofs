(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/R_quar_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 181 lines of code is new or changed and 42 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Mem Cells Frame Step Arr ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_sizeclass R_cache_defs R_glue_defs R_depot_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_quar_defs () := KReplay.lz_vm "##ofI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cells!stc6ImageA5asegsK!u1A2I!t;b5Cells4cell00K!ssn5C!u013Nat;of_num_uint!uO26!w}%4uint01!sC27Decimal!sD%:!sD@3!sD@;!sD@4!sD@1!wRB1!y}25Logic3and!yxe!vx%8!yv$_at!suc3Mem5wr_atC56Stdlib6ZArith6BinInt1Z6of_n!t8e!u/%:!u/%size!vC82ex!z<q1!v@dArr6u64arr!vA<3add!#5Y=Z!#54H!yM92eq!#4f=3nat00C!sE;6lengthK!se@2!sEA1!zqpwf!zqg8byte!{fg!tj%;!tj%!s{$!wK84True!w-4!sB%6eq_ind!wJ<3appC4!yP&5Lists4List9app_nil_rK!{p;1C4ELinuxProcessSemantics?!s<26BvBase@le!u;%_to_wor!tc-!tG%7ListDef6firstn!sE;5skipn!vz_1A;R_quar_defs7q_dec64!v^<sym!vA7<!tu%_!t]$I!v&J<MemImageType7Segmen!#=qe3Mem<!z5'_!xB$!uC03Nat3min!u>7=!}=%_!w<3!u|-8!y\%_!#3k+5Arith8PeanoNa!t-+!yC:q01!#4M;2le!#4L?1!uA7add!#5F<pow!t<>t!uX83not!{6K>Riscv!sE+5wview!x0g2wa!#5D;!#Dr&2!w%83and01!xL+9micromega;ZifyClasses7rew_iff!sMB5mkrel!vD87iff!{u$!v}24Znat5Nat2Z7inj!t3%!y^7iff_refl!tQB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!ufEapp!{@@!z,6!ui3!sIA9is_nonneg!zX<>pow_po!sND:pow!sJ&!#<g;:comparison00!sp<7!sL%eI!v>5:ZM!vI,!s\$!{9$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Md<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#Aj<!ur%1!vY<8B!u#&C!y&@CZ!sT$Checker_sou!w6?bool!#T4-!sF81!t@A=!t@0C!y~<4findK!{7M2!w;D5Psatz06!sOK4!wf>3Pol!#N_-!#;553!t6K2!u\N1!}m@3!z7I!{%F!zZF7!#74A;!#:C%_rev!sQB9and_morph!#9EBeq_iff!u{@!~NG5!vGI5!#@%<mul!vAE5!#=y7!#I\$1!#?Nf3le8!#=6+7!vm'MorphismsMtrans_co_eq_inv_impl!w0%ism!s`5?Relation!s6&=eq_Tran!#PI$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!#H?6subC3!#e@$7tactics<f_equal_hel!#PR7;skip!#M6%!#K?7!#MW%!#K?&!sH5<!#Ka%!si<:!si&app!#Ow`<R_depot_defs@dep_le8_of!#Qh$!~/>in!sC>ax!sC=sub!#E&B!t'/!#Em6!siA;inj_sub_!tU?8max_spec!#Z}8or!#Dn=8min!sb$!#69E6!sJF!#94E4!#^of4u64s!#V>l<q_u64s!#VC7!#Rv$ul!t<m>!#WT%_!|%%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

Notation batch := (Z * list (Z * Z))%type (only parsing).
Definition bsum (ents : list (Z * Z)) : Z := fold_right (fun e acc => snd e + acc) 0 ents.
Definition qbytes (bs : list batch) : Z := fold_right (fun b acc => 8192 + bsum (snd b) + acc) 0 bs.
Definition qfirst (bs : list batch) : Z := match bs with [] => 0 | (b, _) :: _ => b end.
Definition qlast (bs : list batch) : Z := last (map fst bs) 0.

Lemma qcache_rep_iff : forall (m : mem) Q bs, qcache_rep m Q bs <->
  rw_cells asegs m Q [C8 (Z_to_bv 64 (Z.of_nat (length bs))); C8 (Z_to_bv 64 (qfirst bs)); C8 (Z_to_bv 64 (qlast bs));
                      C8 (Z_to_bv 64 (qbytes bs))] /\ qchain m bs.
Proof. intros m Q bs. unfold qcache_rep, qfirst, qlast, qbytes, bsum. reflexivity. Qed.

Lemma qbatch_iff : forall (m : mem) b nxt ents, qbatch m b nxt ents <->
  rw_cells asegs m b [C8 (Z_to_bv 64 nxt); C8 (Z_to_bv 64 (8192 + bsum ents)); C8 (Z_to_bv 64 (Z.of_nat (length ents)))]
  /\ (exists ws, u64arr asegs m (b + 0x18) ws /\ length ws = 1021%nat /\ firstn (length ents) ws = map (fun e => Z_to_bv 64 (fst e)) ents)
  /\ (length ents <= 1021)%nat.
Proof. intros. unfold qbatch, bsum. reflexivity. Qed.

Fixpoint qchain_to (m : mem) (bs : list batch) (tl : Z) : Prop :=
  match bs with
  | [] => True
  | (b, ents) :: rest => qbatch m b (match rest with [] => tl | (b', _) :: _ => b' end) ents /\ qchain_to m rest tl
  end.

Lemma qchain_to_0 : forall (m : mem) bs, qchain m bs <-> qchain_to m bs 0.
Proof.
  intros m bs. induction bs as [|[b ents] rest IH]; [cbn; tauto|].
  cbn [qchain qchain_to]. rewrite IH. reflexivity.
Qed.

Lemma qchain_to_snoc : forall (m : mem) pre b ents tl,
  qchain_to m (pre ++ [(b, ents)]) tl <-> qchain_to m pre b /\ qbatch m b tl ents.
Proof.
  intros m pre. induction pre as [|[b0 e0] pre IH]; intros b ents tl; [cbn; tauto|].
  cbn [app qchain_to]. rewrite IH.
  destruct pre as [|[b1 e1] pre']; cbn [app]; tauto.
Qed.

Lemma qbatch_frame : forall W (m m' : mem) b nxt ents, qbatch m b nxt ents -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W b 8192 -> qbatch m' b nxt ents.
Proof.
  intros W m m' b nxt ents QB MU WM HD. apply qbatch_iff in QB. apply qbatch_iff.
  destruct QB as (H & (ws & A & L & P) & Le). split; [| split; [exists ws; split; [| split; [exact L| exact P]]| exact Le]].
  - apply (rw_cells_transport asegs W m m' _ _ H MU WM). cbn [cells_size csize Nat.add]. eapply dep_disj_sub; [exact HD| |]; lia.
  - apply (u64arr_transport asegs W m m' _ _ A MU WM). rewrite L. eapply dep_disj_sub; [exact HD| |]; lia.
Qed.

Lemma qchain_to_frame : forall W (m m' : mem) bs tl, qchain_to m bs tl -> munch W m m' -> wmono asegs m m' ->
  Forall (fun e => disjoint_from W (fst e) 8192) bs -> qchain_to m' bs tl.
Proof.
  intros W m m' bs tl. induction bs as [|[b ents] rest IH]; intros QC MU WM HF; [exact I|].
  cbn [qchain_to] in *. destruct QC as (QB & QR). inversion HF as [|x l H1 H2]; subst.
  split; [eapply qbatch_frame; eassumption| apply IH; assumption].
Qed.

Lemma bsum_app : forall l1 l2, bsum (l1 ++ l2) = bsum l1 + bsum l2.
Proof. intros l1 l2. unfold bsum. induction l1 as [|e l1 IH]; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma qbytes_app : forall l1 l2, qbytes (l1 ++ l2) = qbytes l1 + qbytes l2.
Proof. intros l1 l2. unfold qbytes. induction l1 as [|e l1 IH]; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma qbytes_snoc : forall pre b ents, qbytes (pre ++ [(b, ents)]) = qbytes pre + 8192 + bsum ents.
Proof. intros. rewrite qbytes_app. unfold qbytes. cbn [fold_right snd]. lia. Qed.

Lemma qlast_snoc : forall pre b ents, qlast (pre ++ [(b, ents)]) = b.
Proof. intros. unfold qlast. rewrite map_app. cbn [map]. apply last_last. Qed.

Lemma qfirst_snoc : forall pre b e e', qfirst (pre ++ [(b, e)]) = qfirst (pre ++ [(b, e')]).
Proof. intros pre b e e'. destruct pre as [|[b0 e0] pre]; reflexivity. Qed.

Lemma length_snoc' : forall {X} (pre : list X) x y, length (pre ++ [x]) = length (pre ++ [y]).
Proof. intros. rewrite !app_length. reflexivity. Qed.

Lemma firstn_upd_snoc : forall {X} (ws : list X) k x, (k < length ws)%nat -> firstn (S k) (upd ws k x) = firstn k ws ++ [x].
Proof.
  intros X ws. induction ws as [|w ws IH]; intros k x Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [upd firstn app]. f_equal. apply IH. lia.
Qed.

Definition r24 (SB : Z) : Z := SB + 24 * 2 ^ 32.
Definition qwf (SB : Z) (bs : list batch) : Prop :=
  List.NoDup (map fst bs)
  /\ Forall (fun e => fst e mod 8192 = 0 /\ r24 SB <= fst e /\ fst e + 8192 <= r24 SB + 2 ^ 32 /\ (length (snd e) <= 1021)%nat
                     /\ Forall (fun x => 0 <= snd x) (snd e)) bs.

Lemma align_disj : forall x y, x mod 8192 = 0 -> y mod 8192 = 0 -> x <> y -> x + 8192 <= y \/ y + 8192 <= x.
Proof. intros x y Hx Hy Hne. Z.div_mod_to_equations. lia. Qed.

Lemma qwf_snoc_disj : forall SB pre b ents, qwf SB (pre ++ [(b, ents)]) ->
  Forall (fun e => fst e + 8192 <= b \/ b + 8192 <= fst e) pre.
Proof.
  intros SB pre b ents (ND & HF). rewrite map_app in ND. cbn [map fst] in ND.
  pose proof (NoDup_remove_2 (map fst pre) [] b ND) as NI. rewrite app_nil_r in NI.
  apply Forall_forall. intros [b' e'] Hin. cbn [fst].
  pose proof (proj1 (Forall_forall _ _) HF (b', e') ltac:(apply in_or_app; left; exact Hin)) as (A1 & _).
  pose proof (proj1 (Forall_forall _ _) HF (b, ents) ltac:(apply in_or_app; right; left; reflexivity)) as (A2 & _).
  cbn [fst] in *.
  apply align_disj; [exact A1| exact A2|]. intros ->. apply NI. apply in_map_iff. exists (b, e'). split; [reflexivity| exact Hin].
Qed.

Lemma qwf_last : forall SB pre b ents, qwf SB (pre ++ [(b, ents)]) ->
  b mod 8192 = 0 /\ r24 SB <= b /\ b + 8192 <= r24 SB + 2 ^ 32 /\ (length ents <= 1021)%nat /\ Forall (fun x => 0 <= snd x) ents.
Proof.
  intros SB pre b ents (_ & HF). exact (proj1 (Forall_forall _ _) HF (b, ents) ltac:(apply in_or_app; right; left; reflexivity)).
Qed.

Lemma bsum_nonneg : forall ents, Forall (fun x => 0 <= snd x) ents -> 0 <= bsum ents.
Proof. intros ents H. induction H as [|x l Hx Hl IH]; [cbn; lia|]. unfold bsum in *. cbn [fold_right]. lia. Qed.

Lemma qbytes_ge : forall SB bs, qwf SB bs -> 8192 * Z.of_nat (length bs) <= qbytes bs.
Proof.
  intros SB bs (_ & HF). induction HF as [|e l (_ & _ & _ & _ & He) Hl IH]; [cbn; lia|].
  pose proof (bsum_nonneg _ He). unfold qbytes in *. cbn [length fold_right]. lia.
Qed.

Lemma qbytes_nonneg : forall SB bs, qwf SB bs -> 0 <= qbytes bs.
Proof. intros SB bs H. pose proof (qbytes_ge SB bs H). lia. Qed.

Lemma qwf_region : forall SB bs, qwf SB bs -> Forall (fun e => r24 SB <= fst e /\ fst e + 8192 <= r24 SB + 2 ^ 32) bs.
Proof.
  intros SB bs (_ & HF). apply Forall_forall. intros e Hin. pose proof (proj1 (Forall_forall _ _) HF e Hin) as (_ & A & B & _).
  split; assumption.
Qed.

Fixpoint q_dec64 (k : nat) (bs : list byte) : list word :=
  match k with O => [] | S k' => le_bytes_to_word (firstn 8 bs) :: q_dec64 k' (skipn 8 bs) end.

Lemma q_dec64_length : forall k bs, length (q_dec64 k bs) = k.
Proof. induction k as [|k IH]; intros bs; cbn [q_dec64 length]; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma q_u64s_dec64 : forall k bs, length bs = (8 * k)%nat -> u64s (q_dec64 k bs) = bs.
Proof.
  induction k as [|k IH]; intros bs H; [destruct bs; [reflexivity| cbn in H; lia]|].
  cbn [q_dec64 u64s]. rewrite dep_le8_of_bytes by (rewrite firstn_length; lia).
  rewrite IH by (rewrite skipn_length; lia). apply firstn_skipn.
Qed.

Lemma batch_of_cb : forall (m : mem) B jb, rw_cells asegs m B [CB 8192 jb] ->
  exists (w0 w1 w2 : word) (ws : list word),
    rw_cells asegs m B [C8 w0; C8 w1; C8 w2] /\ u64arr asegs m (B + 24) ws /\ length ws = 1021%nat.
Proof.
  ltac2:(KReplay.run1z (kr_t_R_quar_defs ()) [] "#-|dp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<g002]S1=g003;S1>Q!sG%?g003[S1@g004iS1Af2f1g0066S1Bg006VS1Cg007cS1Dg0090g009Og009lg00:Jg00:hg00;Fg00;dO1!s$,S1Ef0O2g00<BS1FQ1CO1O3O4g00<bS1Gg00==S1HQ1Af3f2Q1BQ1CQ1DQ1Ef1O2Q!sY+S1I!s\$>LS1J!sT&g00?VS1Kg00@6S1LQ1I!tD$4g00AGS1MQ19!s%$!s/8>Q19O1S1NQ1NQ1GQ1@Q1Af8f7!tS%g00AaS1Of3O1!te'Of2!s3/1O1!to/PO3S1QO3S1RO4Q!uR$BnS1S!s}$g00D9S1Tf7g00DVS1U!xR/E4S1VQ!xU%!vW'WO2f0!uB$EYS1Xg00F3S1Yg00FRS1ZQ19!vx&G2S1[Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%;g00GQS1\!#JN$]O1S1^O1S1_!#Jc+`!#NK-!s9%a!s95b!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$fS1cO3S1dO2O2i202wspB0120O2i212w2!s4$1O2i222w1!s4$!sP$32w0!s4$3O2f0Q!#eh$5f4!#eh/3!#eh-!#cj&H0S1e!sM04!#f70fO1g00I?S1gQ1Af6f5g00JLS1hQ1fO1O4Q!#fP$7f6Q1KQ1L!ss05!tB01!sV%!#fX@!#fP0<f;Q!#eh%Q!#ec$<Q1Tf;Q!#e8&Q!vL%!vF'!v@'!v:'!v4'!#je$f0Q!ud26!to1Q!u\%9f8Q1h!sO07!u@2!un':f9!un68!un7GQ1XQ1YQ1ZQ1:f9O2!#DdU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Hc!%qO@!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$rS1iO3g00K^S1j!'a`P@f?!'a`1@Q1Tf?!'a`Rf2!'`5/;O2Q1iO3Q1jg00L:S1kQ1?g00LVS1lQ1:f=Q1F!+Mc%mO3Q1?!'a{%@f?f0O4i241l!t'$4f5f=g00M3S1n!s`$O2O6!sT&?f>f=O4!tL2>O2Q1E!v1$MQS1o!v-NEfD!v-2EQ1TfD!v-Qg00MkS1pg00NkS1qQ1:Q1`f?!'d[$o!tUEDfC!+MJ'Q1pQ!si+B!'dG$Q1Q!'h\%!tt&DQ1TfC!ttI!sw/g00OJS1r!tp-!tr4!ti1CfB!ti9A!ti'!sC6Q!t0+A!t0%O1Q1P!s1$!u;-CQ1TfB!u;A!s|7a!u-0!t}1BfA!t}9@!t}H@!t},!sN>a!sN/!'i7'!uT2BQ1TfA!uT9g00OhS1sQ1c!sz'bf?O3S1tO2g00Q:!|0$l!s@$q!sF,Q1tO3S1uf?g00QVS1v!sB,O4!{{$?f?Q1uO3Q!}9$f@!|y,CfB!|y%52jb!tV$5f2!t33@O3!t`,!u\$S1wf0!}8+!v~$wO4Q1>g00R7S1xO1Q1<Q1=!t8$?!uw$gf4!+WR$!~Z$1f0!v9+gf5!sB%O4!s3&Q1Tf3Q1K!~'&2O2O1O2f1O4!'nO&S1y!s|/f1!sb%4f3Q1Tf2!sb,1!sb&0O4O2!t:+!tT&2f1O3O4S1z!s|%Q1z!s|&6!sN%!s|%6f5Q1Tf4!s|,3!s|&2!t`,g00S6!t\'f0O5f1n20010!s#$12!s-%0i263bs!xb%6i273bs!'t>$7i281a!s1$8i291m!s1$9i2:4seg!'t~$:Q1>Q!v|5ypB1126!s+$7!s+$8!s+$9!s+$:f0!#3V'!xA'BO3S1{!xD,!s6$|f1O6!uv%!sW+{!ux$!#3e-!uy&Q1{!uz%Q1|!vy%!s^'EfD!t7,CO3S1}!sk+!#6H&!sk+}!sk'r!sW,!y,&!}r$FfE!}r9D!}rHD!}rJD!}rEFQ1TfE!}r$Q!}\2DO3O2S1~!|}&!#9z$9Q1~O2Q1cO3O2!'yT$!uy$GfF!v=,E!t2%!s?$HQ1TfG!v:-!sK'FO3!vD3F!s^%k!#;7'!sT,GO3O2!s>$!s|$JQ1TfIQ1Kf0!si1HO3O4i2;1n!yq$;f0g00TGS20Q1b!{M&GO2O2S21g00T^S22!t1-!~['IQ1TfHQ1KQ21!t/1G!+c8%U@S23!t_$E!s+$X!zx$WQ1Kg00U^S24Q1bf0!uY$3!tZ%g00V>S25!sP$KQ!sH$Q1E!u|'!tj$HO2S26f9O6!sy/!sR&26!su%Q23!sj1!sa$IO2O2O1!s@$!u;$LQ1TfKf0!u5/J!v>%<1z!tb$<f1Q1W!#5L,KQ1TfJ!x~&!s['I!'~_+VXS27g00W4S28fK!|0%27!t8$!ur%WRS29!v4$\O2S2:O1S2;O2g00WiQ!+cp%!+i9$2<!s6$7O1S2=O2S2>O2!u4$!sx$28f0O2S2?g00XFS2@f0Q2;!x%%Ag00XbS2B!vC$;g00Y;S2CQ1AfNg00Z8S2!~7$M!#6#%3g00[?S2E!#Bw$2FO3O1!#57$i2=1ipB112=O2!'}[%MfLQ1WO4fA!tW&M!u^/N!tU$Q!t|'2AQ!tV'Q!tQ%QQ!tL%P!tL'Q!t?/!t:,!sw'O!sw,S2G!sz9R!sz&Q!sz>S2H!u7&QfP!u7%0!t1&Q!u&CU!t-&T!t->g00[aS2I!v3&S!u:/S!yI%!u:%J!x4'?Q!w}$1W!w}%K!tD3V!tD&U!tD2S2L!uO1M!yW$\<S2N!#G7/RO2S2OQ1EO3!|>'KQ2OO1S2PQ1KQ1EO1S2QO3S2Rg00\cS2S!sd$=!sm%O1!sL$XQ1=O1!s?$Yg00]H!ss+!+lF$!#3m$!t1%Y!#=|$g00]e!s1$2O3i2>1y!|_$>i2?1x!s1$?S2TQ2OQ2PQ!~R%2PO2Q1EQ2Q!s7'QO2S2UO<fCO4S2VQ2RQ2N!vp&T!wy$S2W!w|%!s;'1T!sf$8O2S2X!w8+YQ2S!u#$=!sO$=f!+1v$?!s4%Q1=g00^HS2ZQ27!u'&!#=6$>!ty'[Q2W!t0&!sd-XO1S2\!wC$^fS2]!t2&!s%0!sX0!s1:T!tk'5!tZ%_L!te+_oQ1T!tb&4!#De%9!#6/$S2^f!v#$5Q1=fTO2Q2;Q2\g00`!x4+!s%%K!s%$!tJ9Y!w4&!#8{&!uR':Q2XQ2]!xd%!su/g00a8!sz'KQ1Tg00aX!x$'UQ1\Q28!x1'8O2OBO<S2_OBQ2>!s%$!s@%!|z$!y]$!s=$O3eS2`O<f2O4S2aQ2YQ!{32TO2S2b!#Pm%!{3+bO1S2cQ!+s&,!s%17O!#S;22dO3S2eQ!{Q?2TQ2bQ2c!t{'cO2S2fQ1iQ2d!s:'dO2S2gO<fHO4S2hQ2eg00b;S2i!|f&j!~h%!{-&kQ2i!u@&VO2S2lO1S2m!sI&1KQ!s7%nO2S2og00b`Q2<Q!#8G$pQ2@!so$<O2S2q!s}'=O2!s?'>!#GI'2r!s/'s!sN'!s\$t!#TA$cH!s}%f!#<e$000i2@2H!#EY$@S2uQ!sP$!sa'!s~+pB1!sF$vf1Q25g00clg00dR!t/'O2Q2qeO1S2wQ2r!vt$Fg00e3S2xO1Q1>Q2xO1g00e_S2yQ1=f1O2S2zg00f=S2{!w=$g00f[S2|g00g?S2}!s;'gjS2~g00hIS30Q30g00hiS31g00iIS32Q!sQ&Q2~Q!sG$Q!sB%mS33!zo%jXS34!zO'S35g00k;S36g00kbS3!~d%3O2S38O4g00lES39O7S3:Q2EQ30O1Q3:O8g00le!t<+31O2S3;g00mGf0f2!v7%n9S3<g00nYS3=!{J%!s6$o9f0f2O2Q3=O3dg00oe!t_%!#KU%3>i2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x!#4W$D!sr$?!#9r%!tg$?!x$-Df0f\f>O2i2E7__arith!sl$Ei2F6__sat4!s6$Fi2G!s6%3!s6$G!s<'H5cstr0!s5$Hi2I4cstr!s4$Ii2J3HL!sA%Ji2K2A!s2%Ki2L2!s>&LQ2IQ2JQ2MQ!#7o%!~A%hQ2eQ2jQ2kQ2mQ2oQ2pQ2sQ2uQ2vQ!yb,!s%%BQ2xg010DS3@g0110S3A!xN$11YS3B!s1%2!s-'c!#B#$2S3Cg013AS3!vC$1^O2S3EO3S3FQ!sf$Q!s?&]O2S3G!s:1[Q1\!sk%H!s9'\O2S3IO3S3JO3O3g013jS3KO2Q1F!{L$O3S3L!{Y,14VS3M!wf$!{_$2O2S3Nf1!s5&!z4$OO4S3PQ!{n&Q2|!{97Q!{P9Q!{K$Q!{'&2!ul+Qg0154S3RQ!{a&dO2S3SO4Q!{A%T!{A+!t=Vg015[S3U!tH$8Q!s/&!tQ%V!tQ+VQ35O3O3Q36g016>!sK$!t[%<O2Q18O3S3W!t`+X!t`_Q3QQ3RQ3V!su+Y!}r,!s^@!u;+!th$1WO2S3ZO3S3[Q36Q!tn+O8O8O8Q3;Q3>!}Y%!}M%!}D%!}<%i2M4__x!#<3$Mi2N4__x!#LN$NQ!{/,XQ1=f1Q2dO3S3\!#@K%1Q1Tf3!#;y$!#@G%3]!sR&3f4O3S3^!sQ&3!tt&_!#7H0!s+/12D!s+$M!s+$Nf0Q2Q!#Pu'f[O2O1f\f6f7f8O6!~i%!~I%!~U/!~L%!~D%!~=%!~7%!~1&1=Q2K!,4p$16aS3`Q1GQ3?Q2@f1!#B}$3a!#G+$!s;+XO2S3bO2g017LS3cQ3?Q3a!s+$bg0185S3d!s4$?Q25p-0Q3?O2O3!#CF,@!#B`/@!s='Z!t/$!#CA53ef1f1!#A[%1!#A[%XQ2_O<O6!#?J+2b!#GM-2cQ2QO3S3f!#>eIf!#A6'O<fEO4Q3f!#F&+V!v'&g!#F&-VQ!#Ew+3h!#Ew=2[Q3g!sX&\O2Q!#E=^2^fVfV!v'&V!#D`&Q!#B|-`O<f4O4Q3h!v;-l!#BU-2n!zx&i!v;Dl!sS$!#Af$nO2S3j!#Az&gO<fJO4Q3i!#8M&!#AT&!y9$kO1!#AQ+3kO1S3lO2!#8lCQ3@!#7f&B!s+$C!#7\&_O2S3mO3!sE'EQ!#7e$Q!#7`2n!#7`&Q!#7[$!s+&Of2g018[S3o!uU$O4f1Q!s2+S3p!#7cf4O2S3qQ3RQ!#7N,r!#5l`!su%Q!su+s!suBg0199S3t!sz9:!t<B8g019]S3uQ3Z!#66&7!#7-+!s|[Q3u!#7N&QQ35O3S3v!t,+!#7?F!#77$!#7/82!{5&w!#6k'2O3S3x!#Y`+2O2S3yQ2@f2!#T\%!sB,3O2Q2@!#hQ$4!#E6%z!#lP$!#7=G!#7:']O2O1Q2Qf:f6f8f9!#7=ZO4O2i2O2Hi!ue$O!s+$=O4O4i2P2A!#:+$Pi2Q2A!#:F$Q!#66$n201!#i/'!s/&i2R1H!sK$Ri2S2A!#6Y$S!sW=!#YX%LfKQ1W!#dx$!vE%L!#X]-L!#YfBO!#XH%N!#[jA!t;$NQ1TfM!#;Y%{g01:DS3|Q1UQ15O1S3}!s1$VQ12!s+$!s%53O!#|K63~O2S40O4fB!u:&N!u:&GQ2H!uE/P!uECS!uE&R!uE>!uC&RQ1TfQ!#[u$!tK$!#]:&R!t35!#[L/Q!#\h&!#WM%WO2S41!tu-Q41Q40!#9i&4!#b&'!#\t%40O2O2S43!u33W!u3%!#9x$1WO2f1O2S44!#_M:45O2!#Tj2SO2S46!#\w146O1S47!#<X$48!#9CB46Q47!#9C%47!#[r+UO<fDO4S49Q48!#<c+U!#<c$4:!#<c-U!#<c,4;!#<c@4:!sX&!#<ceUfU!#<c%U!#<c;2O4S4<Q4;!v[3UO2S4=!#XG14=O1S4>!#4i$4?!v[D=Q4!#Yq&4!ut$@!#<x-IO4S4AQ4?!#<{2!y\$BO1S4C!#<~+!s7%DO2S4E!#=%9!#<>$!#<9'2z!#;eC:!#H|I5Q36Q3[!#Hc'!#8F@Q!#Ru,Q!#H3$W!#7C/!#Rz$]f>O2!#6mXQ2IQ42Q45Q!z?%!x1%!vk/4CQ!vF<!s%$!#P<+Q!#OkE!#NvD!#M^D!#M1P[g01:a!s1$4!s+$}O2S4F!s4'~O2O3S4GO3!#MFS!#=,83\Q3]Q!#L\&Q3_!#4f+!#LZU\O2O1f]!#LZd43!}P,4=!#4{-4>!#4s%H!}>I4@!#4k-FO4Q4H!#4h+W!#4h%I!#4h-W!#4h-J!#4hAI!sX&!#4heWfW!#4h%W!#JM?4J!v;-B!#4[-4D!#4S%K!v;DB!sS$!#4S$DO2!#4P-KO4Q4K!#4M2YO2S4LO!#JJ,4LO1!#JG>!#4G1!#IT%N!#IC/4M!};+!#V8I!s/%ZQ3Q!#Jr$R!|I+!s9%!{x%!{rG!tv'!#86$Tf0!wr$W!#<b$NO2!#<x%0!#<x'O3!{h/f0f:f_!#4z[!tE+VQ!t;$44!$2_%!s;$W!tZ&2O2S4O!#?n%!#>k0YQ2D!#rl%!#>Y&012<f3Q4OQ!#Uw$!wq%4OO2S4PQ2@Q4!#x0$S4Q!#@<$!s<,XO2S4RO2Q3cQ4PQ4Q!s+$RQ3d!s/$P!#Uz%4P!#UzA3eQ4O!sx$!yr%OO!#U];l!#U]/n!~6&S!#RHH3j!~6/GO4Q4S!~6,X!u]&T!~6/X!~6/U!~6BT!sX&!~6fXfX!~6&X!~6<5O4Q4U!v;,3k!~6/3l!~6&V!v;C3k!sS$!wB$3l!~61LO4Q4V!~63ZO2S4W!~60W!~6A=Q!#Th-!#T<D!#S\D!#S/B!#R+`4G!#R}L!#AFE!#4/'8O3S4X!#3w'!sa?4XQ3uQ!#SOg3wQ!#S6$!#S+&!#Jl$!~M,!#3?$3O2S4YO2!~>$YQ!#S-X_!#S-&;f6f8f:!#S-^!#6L%W!#6L$2O2f0!su&R!uY$!#SC,!s0$P!s+$!#S7=!sF$!sb%!#S+DMQ1T!$/r$!#OR$Q2I!$:`%NfM!$:`8LO3S4ZO1S4[O!$:fB!sR$\O3S4]O1S4^!sWBa!sW%_O3S4`O1S4aO!$:x1S4b!$:{-NQ3{!$:t2!si$cO2S4dO4S4e!#3@%1ZQ19Q4dO2S4fQ1cO3S4gO2!ug$H!ug'!t+%J!uv+KQ1LQ4!,MG$4S4h!sT$e!s8$S4i!$6P%!sP$h!sM%4S4j!sK$j!ts$!s++jO2S4kO2g01;DS4l!sJ&4kQ!s2+1jQ4lQ4lO4O4O4Q4ieQ23Q1?g01;`S4mQ4aO1S4n!$G++OfN!$Fr%4m!wi0MO3S4oO1O1!sF8!wf,!sO$pO3S4qO1O1S4rf0!$?#$!yV$4!tP%Q4Z!tC6f0!t''r!t-:afM!wz%s!t'%t!t%7]!uF8o!t2+!s\9`!s\?Q4q!u=35!xq$bO!$St&29!tv$aO2S4uQ1b!#?J%YQ4u!sP$X!t-$q!tQ$fNO3!$Jz0`fNO3S4v!s<2!vv,!sE$wO3!v16N!$C%%3S4x!$>v&!t>'!u<'!wY%yfMO3g01<hS4z!sF$XQ1?O1S4{g01=b!s3&|!t3&4u!tw%!s3&!st'vQ4wO3S4}!sr$>RS4~!uX$?Q1?pB1124S50!#;|&g01?MS51!$Hp%4{Q4{O4S52!s}%O1S53g01@4Q1YQ5!#6&%S54Q51!s8%!#<m'52O4S55g01@aQ54Q!s1$AWS56!sO&52Q56!t6+g01BN!uG$!{e$3Q53O4S57Q4ug01C=S58!wd%O2fNQ4}g01CiS59!sd+DT!v,%5:Q4}fNf0O6O;Q4xQ4xQ58!sM$xO2O9i2T5lemm!$,E$TQ!$Q,%!{q$!ys&!xC/4uQ4o!vt'g01ECS5;!v|$Z!wr%O2S5<O2!wy$O3!wl+f0Q!xM+!zs%YQ20!xw$ZQ1:fMO2S5=O2!z'-!tD2vO3S5>!s7&!tB$f0O2!x;$O3!t',;Q!$E{2!sq'!sc1!tL%f0O2S5?!sn9!|2$!sS&4!ty$EO2O2S5@!|E+1aQ5@!|:+1a!u5<!|7+OO3S5A!v`'f0!|2,!s@$B!vT%!u#%A!|^35BO3S5C!|T6O!|R&5DO3S5E!v'0!}o&Q20!tX$`O2!|#%?!ty/f0!s|'a!t5&FO3Q!sp+!#39&24!sj'S5G!u},`Q5G!u},`!u}8f0fP!~`,a!uo,PO3S5HO3S5I!#3_4P!s94Q!sR%J!u|6P!u|'KO3!$KJ+1E!#7U$!xw+AO2S5LQ5LQ5FQ5!#R=$!~]&000Q5L!uO&!sW+C!t{+!v:&MO3S5N!s3$Q!#4:$4{Q4|Q5I!uV-!sb%J!sb-!u/$!xV$PO3Q!#4#$!#3&/Q53Q57!wJ$!~>$1aO2Q5HQ5PQ!~:'Q5:!s5$H!~1&5K!s%$!~1$5KO2O9!~$2!tt%!~%51aQ5C!wW+5;!u&$!}|$5CO2S5QO2Q5M!}|35K!}|=Q5BO2S5R!}};1aQ5JO3S5S!tC/!}}$5!{#$!t+,!}}'5;!#3#%OO2S5T!z8$!~74!su0Q!~,$!sv;!~u6!sd1!uE%5;f0!t:$O2!ss9!~z'1a!~z&5;!t&$!sY&S5U!|'0U!|'C!wC$!{62`fQO3S5VO3S5W!#385Q!sA%X!#39-W!{|6Q!{|'Y!~u;1a!~1&Z!zb$Q!~y;`Q!t<&!sq+!#?g&!t;%!#?+%!sq$[!}q%?!ub65Z!u1$!s|+!#@'$!s{0!#3s&!th+\!vn0\!#3sD!vd,RO3S5]O!#?c35[fR!v9%!#3h3!sT61a!sT'!xt0?Q5YO2Q5\!#Km+Q5Og01F7!se'`fPO4O6Q5Sg01FWS5^!tL$H!uS&!sA$U!se/Tf@O6Q5Rg01G9S5_!u>&OO3O6Q5QQ!$Z_%!~8%O6!|l-NO3g01GZS5`!s9'CQ5MO4O6O2O8Q5G!t6/>Q!tY$fN!#7z%!tX$@!sH/=f>O6Q5<!tA+fM!t@-4uQ4yO3Q!t;%4u!#C1%!t;$!$[R$!so'!wf&!tv%bfL!w9+4Z!s/']Q4`!wT'k!sT0MO!$s[,PfOf0!#FF&f7!sd'!#Fh+Q4sO3O3!tK-4ng01H9S5aQ4`!#4d54_O2S5b!#3_+Y!~[%!xU&S5c!#4;2LO2S5d!#GU$5e!s]+Q5?!s^0fQ3`!s@&!#3]%eO2S5g!sK$!s?$=g01IUS5hQ3}g01J2S5iQ28g01JOS5jQ1KQ5dO1S5kQ1UQ16O1S5l!#3g$mO2S5nQ3}!#_M%!#[3=5gQ5n!$O_7!|q$!$O]&5hg01JlS5oQ1`Q3}!#[e&}O2S5pQ5eQ5m!$PM91KOS5q!sq,!s@%!uB$Q5j!$7k%!$RH05rg01KoS5sQ5dQ5k!t<&5kO2S5t!zy$!#]7&!ui$BOB!te&5pO<!#^@+5d!#aU-5k!#aU$5u!v3D!tC$5t!#aU-=O4S5vQ5u!t,-!#x425=O1S5w!#_O$5x!t5D=Q5w!u>'w!#_O0AO4S5yQ5x!#_R+5TO1S5z!#_K+5TO1O2S5{g01LVS5|!vq%!#Yr+PO2O1S5}!vD$S5~O2g01M8S60Q1G!$P[%5~!#6<%!wZ+~O2S61Q5~!$h4$GQ27Q5~Q28!sO+61Q28!$ij$!x7+!tD,Q!tD$62!wb%2!xs%MRS63Q3}f0O2S64Q!tQ+!s9%!tP'h!sI+5!z}$!tO'f0!z&$!tN'5f0!tM%S66!s[&1O2S67Q1=p-0!z<+!$8u3E!$8x,HO3S68!$8b%S69!sS&!s/+!s\,m!$9\3GO3S6:Q68O!$9K&S6;!sg';!sg4FQ3I!$9s3!s$'S6<!#d9Lg01N4S6=!#ciO!#b5?FQ3uQ3q!#bbG38Q3RQ4F!$9U&6>O7!#d6XqQ36!so,!tDG!tq+O7O7S6?!#fnB!vBPg01NXS6@!sB7f5O6S6A!$<gEg01O<S6!y<%Q!#|_%!{l$3S6C!#gh+!vPW6CQ36Q35!vPI!$>E$!sS'S6D!#i0/!$$:D6>O8S6E!#h/Pi2U4__p!#sK$U!}>0!~M/2!}~'!~3%3S6F!~E+2!~E-f0f2!~D'G!sh%f!$v|$=f3Q5jf!#3h$S6H!#4W,6H!#4W,!$Mv$3S6IO2!s:/d!#7[&f3!tP$!#Z:%6J!#iM@!s+$Uf0!#68&jQ4>!#5;%f3Q4>f1f2f4f7O7!v@$Ei2V2z!#x&$Vi2W2H!s2%Wi2X2z1!s2$Xi2Y2H!s2%Y!s+$!#iw4LO4Q5bQ!#Cr%afL!#BE$!#@-$`O2!#Cz+4_O3O6O2O6Q4mQ4^O1Q5aQ4]!#@g6\O2S6KO2Q!#@Q-5d!#Gy$6LQ!#@046LO2S6M!#@0,!#6y$!#8Q+5k!x,$O2S6NO2S6O!#?iG6MQ6O!#?iFQ!#?d'5pQ6LQ6N!s\9!#?T-5rQ!#?+'5t!#>d+!#>q1!#=p$!#<_-5zQ5{Q!#<B'5}!#@{$6PO2Q!#<--!s7$!#<--6PO2S6QQ6P!zU/P!#<-/Q!#<-56!{b%O2!sH$4Q66Q!#:n4!#8yNQ!#5zqQ!#5ZGQ!#5U'4FO3S6R!#5MaR!#5M0!#4x1!#4QR!#4I6!#3b9!x]%S!x3/S!x3%!#3U%!#35W!xQ%!#357!#3/$!#3%$!~{%!~uD6K!~u'`!~u1]!~u0\!~u0[!~u&Z!~u05dO2S6TQ5c!~V,6T!~K6kO2S6U!~8ITQ6U!~8T!}c'!}XI63!sI$}!}M/!s7'!u-0!x=$V!#E+/!~4'!}M'VQ5}!}M'!s[$6!}E%!yF-!#DQ96:!s/'8Q3I!#DC'!sM7!#D78!~5+!$4<,!}ki!#@b84O6Q!#CD\Q!#CDTQ!#CD,!}u0!}sL!}m-!}g%2Q!#>x,1!#>x01!x6&!$U='2!#>$,!}h:!}b&3}!$K7$47!}X$5O5!}V-!}JE!}8&Z!}8-!}R%!%KW$!#W1$nQ!%L>$n!s4%!}R%jeO4f1Q4he!$#C$4eQ4gQ2I!#|&&Q3{g01O_Q4dO1S6W!#|n+Q3{Q3|Q3}Q1KQ4fO1O2O!#xN'c!#Xp+OQ1TfN!$P<$6X!#X{,2Q6Wg01PhQ1cQ4!#>P1!#XM0g01R?Q1`Q1cO2S6Y!#dt;Y!#dY%bO2Q!sM/5Q1YQ6YO2Q5df=!#4b+cO2!#4|&b!vP&3O6!s}'c!s+$!ue$OQ6X!ue+!%$U$!u?&;f0Q4fg01RV!u?%O2S6ZO6O4Q6Z!$Xb$Z2W!#Be$Zi2[2W!#BY$[i2\3HB!s?%\!s+$R!s2'012\i2]3HB!#FW$]!$+W&1!$+W$1!$Y6-^2H!z}%^!sk-^i2_1!yU%_!$$@$O4i2`1L!s9$`!sJ'a2_!$Ys$ai2b2HL!s2$b!t<+0!t<5c2HW!sL$c!s+$^i2d3Hwf!s3$d!$-N'!s_4!sF$R!sFC!s+$5i2e1B!s1$e!s+$9o").
Qed.

Lemma qfirst_app_ne : forall l1 l2, l1 <> [] -> qfirst (l1 ++ l2) = qfirst l1.
Proof. intros l1 l2 H. destruct l1 as [|[b e] l1]; [congruence| reflexivity]. Qed.

Lemma snoc_ne : forall {X} (l : list X) x, l ++ [x] <> [].
Proof. intros X l x H. apply app_eq_nil in H. destruct H as (_ & H). discriminate. Qed.

Lemma qwf_prefix : forall SB l1 l2, qwf SB (l1 ++ l2) -> qwf SB l1.
Proof.
  intros SB l1 l2 (ND & HF). split.
  - rewrite map_app in ND. apply NoDup_app_remove_r in ND. exact ND.
  - apply Forall_app in HF. exact (proj1 HF).
Qed.

Lemma qchain_to_app : forall (m : mem) l1 l2 tl, l2 <> [] ->
  (qchain_to m (l1 ++ l2) tl <-> qchain_to m l1 (qfirst l2) /\ qchain_to m l2 tl).
Proof.
  intros m l1. induction l1 as [|[b e] l1 IH]; intros l2 tl Hne; [cbn; tauto|].
  cbn [app qchain_to]. rewrite IH by exact Hne.
  destruct l1 as [|[b1 e1] l1']; cbn [app].
  - destruct l2 as [|[b2 e2] l2']; [congruence| cbn [qfirst]; tauto].
  - cbn [qfirst]. tauto.
Qed.

Lemma qbytes_nil : qbytes [] = 0.
Proof. reflexivity. Qed.

Lemma last_app_cons : forall {X} (l1 l2 : list X) x d, last (l1 ++ x :: l2) d = last (x :: l2) d.
Proof.
  intros X l1 l2 x d. induction l1 as [|y l1 IH]; [reflexivity|]. cbn [app]. rewrite <- IH. destruct l1 as [|z l1]; reflexivity.
Qed.

Lemma qlast_app_ne : forall l1 l2, l2 <> [] -> qlast (l1 ++ l2) = qlast l2.
Proof.
  intros l1 l2 H. unfold qlast. rewrite map_app.
  destruct l2 as [|x l2]; [congruence|]. cbn [map]. apply last_app_cons.
Qed.
