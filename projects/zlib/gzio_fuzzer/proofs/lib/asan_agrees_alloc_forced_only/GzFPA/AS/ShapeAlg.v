(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (rz_munmap covers munmap's errno refusal; rz_mmap and rz_alloc_writes take the place_declined_b premise; write nodes take the access_ok premise; top theorems run over run_segments with the vDSO model and the channel-reader premise). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/VCommon/ShapeAlg.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 325 lines of code is new or changed and 1192 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/AS/ShapeAlg.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.AS Require Import SimInv ExitSim CatSim MmapSim AllocSim AllocSim2 WallSim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ShapeAlg () := KReplay.lz_vm "##H8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only5GzFPA2AS8ShapeAlg4TSetK!tKA1I4ELinuxProcessSemantics?!s<25State5event00!uI25Peano2le!vs/!t>23nat!vO/!sE71C!sE;6length!se25Logic3and01!vd{5t_alt!t+{8wr_index!t/{6t_emit!vw,5Lists7ListDef3mapK!xqW2!sx;6firstn!x826Specif9proj1_sigI!xw@!yw4!xW,0!tG;5skipn!s_82ex!sy4!t`&3sig!zt4!sB/1!sx9or00C!vWJ3Run9is_prefix!tp:q!uP/!v23appK!tU;1!tUO?!tU+_trans!tA,7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;EBpointwise_r!t?'46Std!|O+4List:P!sv%map!st?F!w<3!tO;!uT3EEquivalence!u[?;!sN-E!u1,e!s<,!vhFeq!sWQ8symmetr!u>F<eq_S!sT%ic!vg7<!#5V$_skip!#5\2!}k%8eq_ind_r!#8Bz!~C-app_r!#3#N>!sb,refl!uX77map_appC8!u5g6CatSimB!u&1mono!#5H;2!s@9ex!#?#3!s@%6!w7%!s\:q01!u\79app_assoc!wm{7wr_ful!w&8:!y\&allC5!sE'Arith8PeanoNat3Nat7le!wm<9!z@$!sh$!#E7zt_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope bv_scope.


Lemma is_prefix_app_r {A} : forall (l m a : list A),
  is_prefix a l -> is_prefix a (l ++ m).
Proof.
  induction l as [|x l IH]; intros m a H.
  - destruct a; [apply is_prefix_nil | cbn in H; contradiction].
  - destruct a as [|y a]; cbn in *; [exact I|].
    destruct H as [-> H]. split; [reflexivity | apply IH; exact H].
Qed.

Lemma is_prefix_app_split {A} : forall (l a b : list A),
  is_prefix b (l ++ a) ->
  is_prefix b l \/ exists b', b = l ++ b' /\ is_prefix b' a.
Proof.
  induction l as [|x l IH]; intros a b H.
  - right. exists b. split; [reflexivity | exact H].
  - destruct b as [|y b]; cbn in H; [left; exact I|].
    destruct H as [-> H]. destruct (IH a b H) as [Hp | (b' & -> & Hp)].
    + left. cbn. split; [reflexivity | exact Hp].
    + right. exists b'. split; [reflexivity | exact Hp].
Qed.

Lemma is_prefix_nil_r {A} : forall (a : list A), is_prefix a [] -> a = [].
Proof. destruct a; cbn; [reflexivity | contradiction]. Qed.


Definition TSet := list event -> Prop.

Definition t_eq (T T' : TSet) : Prop := forall tr, T tr <-> T' tr.

Lemma t_eq_refl : forall T, t_eq T T. Proof. firstorder. Qed.
Lemma t_eq_sym : forall T T', t_eq T T' -> t_eq T' T. Proof. firstorder. Qed.
Lemma t_eq_trans : forall T1 T2 T3, t_eq T1 T2 -> t_eq T2 T3 -> t_eq T1 T3.
Proof. firstorder. Qed.

Definition t_nil : TSet := fun tr => tr = [].

Definition t_emit (evs : list event) (T : TSet) : TSet :=
  fun tr => is_prefix tr evs \/ exists tr', tr = evs ++ tr' /\ T tr'.

Definition t_alt {I : Type} (f : I -> TSet) : TSet := fun tr => exists i, f i tr.

Definition t_alt2 (A B : TSet) : TSet := fun tr => A tr \/ B tr.

Definition t_exit (code : word) (fs : Fs.Fs) : TSet :=
  t_emit [ExitEv code fs] t_nil.

Definition wr_index (buf : list byte) : Type :=
  {n : nat | (1 <= n)%nat /\ (n <= length buf)%nat}.

Definition wr_full (buf : list byte) (Hnb : (1 <= length buf)%nat)
    : wr_index buf :=
  exist _ (length buf) (conj Hnb (Nat.le_refl _)).

Definition t_write_ch (ch : word) (buf : list byte) (T : TSet) : TSet :=
  t_alt (fun i : wr_index buf =>
           t_emit (map (WriteEv ch) (firstn (proj1_sig i) buf)) T).

Definition t_writes_pick (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (t_write_ch (Z_to_bv 64 1)) T bufs.

Lemma t_emit_nil_eq : forall T, T [] -> t_eq (t_emit [] T) T.
Proof.
  intros T H0 tr. unfold t_emit. split.
  - intros [Hp | (tr' & -> & HT)];
      [apply is_prefix_nil_r in Hp; subst tr; exact H0 | exact HT].
  - intro HT. right. exists tr. split; [reflexivity | exact HT].
Qed.



Definition t_writes_ch (ch : word) (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (fun buf acc => t_emit (map (WriteEv ch) buf) acc) T bufs.

Definition t_writes (bufs : list (list byte)) (T : TSet) : TSet :=
  t_writes_ch (Z_to_bv 64 1) bufs T.


Lemma t_emit_has_nil : forall e T, t_emit e T [].
Proof. intros e T. left. apply is_prefix_nil. Qed.




Lemma t_alt_wall : forall (ch : word) (rest : list byte) (T : TSet),
  T [] -> (1 <= length rest)%nat ->
  t_eq (t_alt (fun i : wr_index rest =>
          t_emit (map (WriteEv ch) (firstn (proj1_sig i) rest))
                 (t_emit (map (WriteEv ch) (skipn (proj1_sig i) rest)) T)))
       (t_emit (map (WriteEv ch) rest) T).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ShapeAlg ()) [] "#$1?p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;S14Q10Q11Q!sA%S15O1S16g002[f0g0048S17g004XS18!s^&5NS19g005hS1:g006GS1;!s@$6fS1<Q15f2O2O2Q14Q18!s?$7FS1=g007aS1>g009?S1?f4O1Q!s,%g00:`S1@g00<?S1AQ15Q18g00<[S1Bf6!sH$=QS1CQ15g00>0S1Dg00>PS1EQ1Eg00>oS1FQ19Q1:Q1;O1f0O2S1GQ19f0Q!td%6O!tf$i201npB0120f0O3S1Hf5O3O4Q1@Q!tI'Q!tD+?JS1I!s;$!sM&f4!sk%11i!sk$1!sk%J!se6f5O4S1Kf4f1O3pB1000!sL35O1f4O4f3!sl%LQ1>Q1?f5!v9%!s,$!sW17O1Q!u}$Q1DQ!us$Q1FQ!u_17O2S1MO2O2!u]/Nf6O3O4S1O!sz8!u[%!sK&f5O2S1P!sg&1!u6/Jg00?hS1Q!tv6OQ1Pf2O3!s\%!t56f6O4S1Rf5f2O3f0Q1?f7!w,$@B!uC;9!w|%!u@%S1S!s|3:!v/F:!sj/!v+%Tf9!v+%U!sw8!v+%!sK&f8O2S1Vf5O3!sS3;O1f:O4S1Wf9f6!vD'f0!tU8;!tU%Q!zg11O2Q19f1!sK&<!sI%!t51>!u[F>!vG1Xg00@^S1Y!sS$Xf2f0O4O3S1Zf=!{U7>!um,!sH&f<O2f9!uj5?O1f>O4S1[f=f:!uj/!uK,3!uK%4!tj&?O2S1\!uN5A!uNFA!uN1]Q!uI&]f5Q1=!tC/5!tC%5!s_&@O2S1^O2f1!uq$!us$_f@!us7A!us,!sH&f?O2f<O3g00A:S1`g00ATS1aQ18f=!sb0B!u:'f6fAO3O4O3Q1Q!#5T&!s-,Fg00BJS1b!s9'f>g00BdS1c!sp$!sy-C!sy+7fB!ze%df0O3!wR5C!u/'!sP'fA!sO$2i223tr'!vT$!yg6CO1fB!sT$>!}?%!uO$>Q1d!ui$CAS1e!s;&?!s_0DO1fCO4S1f!u];Q!uX-@Q!uS5EO1fDO4S1g!uI%fCf0O1!xO&2O2g00C[!tG8!v2&8fCO3S1hO4S1iQ1ff0!tA$6!t:$5Q1h!v0&!sN&jO3S1kfC!uO$DWS1l!u'3p-0i232l2pB1123S1m!u:-O1S1ng00ERS1o!sX-Q!s<$F9p-0!s%%g00FWS1pO4S1qO4S1r!v_%O1g00G5!tC,m!|?%S1sQ!sx,Q1mQ1nQ1rO4S1tg00GbS1uQ1sQ!s4$HXS1v!sR0rQ!s7,!t]$qg00IO!s1$pg00J!{,$!zL%!tU%O4S1w!wQ3!vr&9fDO3S1xO4S1yg00K1S1z!t>,yO2Q1g!sb5!w7%x!w7&!sk&{O3S1|O4Q1l!sU%!uf'}!wk$!sz%i241l!w6$4S1~g00K]!t&'b!t|%3S20!v?$!sZ+!xU%O1S21Q1nO4S22!ta+O2S23g00LL!s6,4!tv&g00LkS25Q1}Q20Q1u!s/%g00M^!s1+NV!tN1g00OJ!vV&O3O3S26!su&O4fDQ1|g00P;S27Q16Q21g00Pf!tl&8Q1|fDf0O6O;O;i255lemma!{G$5g00QUS29!z`+g00R6S2:!u\,!|A%i!{e5jO4S2;O3!sQ,a!sE$yf0!#<c%4g00RT!sf&2;Q1ig00T<!s7%O2O5!s{5kO4g00U7S2<!s@2hQ1jO5O6O2O6O3i262Hp!t4$6f0O1!~\E?!uA+!#4k+2;fB!#4P$!#4I+!#3LKy!#5[8!zI${O4fC!t$/!sL$gfCf@!#58$!t%8B!#4O5G!{|+;fFO3O4!tD9!sM$I!sM/E!tM%!t12C!t16H!t1+<fG!sb$1!t17H!t1+!sM'Ff1!sM5IO1fHO4fGfD!ua%!tK,E!tK6J!tK+>fI!s|$3!tK$!zA5!s[-K!s[+?fJ!s[$4!zF/!t_1L!u-+@fKO3O4S2=fJ!#Av6MO1fLO4S2>fK!#E<+i272tr!x5$7!sX3K!t&+!tW'I!tY%`!#:N%5Q2=!#::F6!u\6M!t'+AfL!u/%?!#:D%K!#:D0!{2$>fK!sk;C!sk-f6!sh$!#<T&6Q2?O3Q!#<O&!sh6N!sh+BfMO3S2@O4S2Af7O3!sN3fM!#?W<!ud-!t36O!t3+CfNO3S2BO4f8O3S2C!sT9fNO4S2D!v-&M!v-3!#<q,2@!vd&!u5&EO3S2FfMO3Q!#<l-!#;8%!#:>&Q1wQ2CQ!#9n,2CO2Q2D!u,5!t4%B!t4&!u6&GO3S2H!#9n%}Q1~Q20Q22Q23Q!#8Y$OO1Q!#8T'!#7u$OO1O4fNQ2HQ!#7p&Q28Q2HfN!#7f&!#7]$Q!#7X$!uG$!|852A!x-42EO4S2I!#7S32C!#7S/US!sf%f7Q2If0!#7G1!so$FO4Q!#7B-!s;$@Q2E!#7B%3!#7:N7!u$'I!x6&L!x63!shC8!yb:2G!#6$&!y21!|8$DfMQ2C!#7/=:!s|6QO!}D'EfP!#7/+fO!t,%!sh2;!sh6R!sh+FfQ!#6f+fPf1O!#4d3SO1fRO4fQ!so6S!|;+GfR!so$<!~2'!tP,=!s_6T!tP+HfS!#6kJU!s[+IfT!#6k2fT!#Un6WO1fVO4S2JfU!sx6W!u6+KfV!#5/$K!v&%!#6p&83tr1!wx$8fS!#Z3%W3S2L!#4T;V!sz+JfUO3S2MO4S2N!sP;I!sP-OO4S2Pf5!#B7$Q!sS3fUO4S2R!#5-L2K!uj;I!uj-!#7-$!sY'J!yd&U!zk/S2SO2g00WMS2T!t3+2S!#Pz%!tF,2!y<'2Rf5O3S2UO3!w`&!xI5!sO%NQ2PO3S2!#VG%!sI'!yV,0!ti,6O3S2W!#3-,Wg!sX,!vx3!#5d$MQ2OO3S2XO4!t'6!t%%f0f6O3Q!t$,!t{$6fUQ16!#8|@WO1f0!va%Q!tg0XCS2Y!v5,UO2Q2X!#6+%!x\$O6Q2V!#4o/VO1!t}&5O6Q2Qg00X]!vA+f5O4O6!#Ta&i292Ht!t<$9f>f0O6i2:1H!s7$:f1f0O2n20010!s#$12!s/&!sF%i2;3tr!xI%;!sS%i2<1x!sX112<!sX+f0O1!sD-211000!s'$i2=2H!#a%$=fFf0O6!tRI!|a&!sL'1!tF@1!tF5!t@%i2>3Hn!u@%>i2?3Hn!}c%?!uM'@1a!tS$12@01!t,%4124!sK$@!s+$0!sQ'A1s!sQ&A!sQ'<!sK'<!txCQ1L!#BJ+1Q1K!#BJF2!yh'R!}'&5!#9l2>Q1?f6O1!s,+!#550!sy$!#[oA8O2S2Z!#[r,2[f0O3S2\f7O!#[;58!~~'Q!sH'!#gI$!sd$1!#c$&!u^$2Q1RO3Q2T!#c8%!s,+!sx19!tt3S!tO%]f8!tO79!tO,!sH&f7O2f4!#do&g00Y;S2^f7f4O2S2_!}d&7!}d$!sr4f0!t1@Z!t1%S2`!t404!#E_'f3!v=3f7O4S2a!xPG4!#3:59O1f8!#=L&S2bQ1@Q2`f7!#Of0f0O3!vT'Mf7O3g00Z[S2cQ!#iA$O6!x{C2[!#aJ%2[Q1M!#aK0Q1MO2!s6$M!s1$f4g00[:S2dQ1MO1!#aN%2e!y9De!y9,f3O3e!tcF2_O3S2f!t%Df!t%2O!}l%!#CXI!#:o'a!|j&6!#CXG2b!wO$!#C,,!}9$!sD$!s,&@Q1UQ1V!{x+4!#CF=!#Md'W!tT&9!#C'77!y=6<O1f;!#By':!#By$!t[$<!t[%<O!|x4!#j/3X!|x%g!#iSB!sH'!#k-$!uO&8!#CP29!tu6>O1f=!#CF=[!#C'/>!#C'$!u=$@!u=%@!u=5BO!#5,DB!#n{32h!#h7$!st8!u\%!sH&f@!u\-!#Se'!s6$7f=f4O1!#5&%?!tq%?!tq5!#ki3]!tR%i!#jhB!sH'f?O2!vm6AO1f@O4S2j!#@{$k!#s='2^f?f<O2S2l!#5G%?!#5G5A!#5G$S2m!tQ=1^!tQ-!t0+!#A'%Q17Q15O1S2n!t,&2j!s+$m!sU4!#G&<@O1f?O4S2o!#D4$pQ2o!#F5F2k!}l'jf!#\L7AO1Q2nO4f?!#6+-S2qO2Q!#Ep-q!#Ep4pQ2p!sw5@!sw'>!tx%rQ!#C=-pO2!u]+f5!v9$8O1O!#Y=N!sY%!~\&?!#G{0s!u+2s!u+3f5!sm2!tr$tO3!|W&!tz/tO2!#DL&Q2re!#i[&!x`%\f?O3g00[^Q!#s~$O6!z}'!sA$Q!#9N$?!#9N6@!}DA^!#?A-u!#9i&uQ1\!#9i2\!#9i%\!s1$f<Q2dQ1\!#9d+vf?!|J7@!|J,!sH&f>O2!x<$e!tzC2uQ2lO3S2w!t&Dw!t&3!#9f%9f:!#FU;1!#FU72!sL7!#Gu;1!#FU3:!tH&7g00\<!#6+%3!#49$3!#4945O!#6+D5!#6+4xf4!v075!v0,!sH&f3!#6++!#v144O1f3O4!$-[$ei2B3Hnb!sS$Bi2C2HT!s2$Ci2D1!s1%Di2E4res!#L+$Ei2F2ch!s2$Fo").
Qed.





Section WithSegs.
Variable segs : list Segment.

Definition node_ok (c : config) (I : Type)
    (evs : I -> list event) (nx : I -> config) : Prop :=
  (forall i, sstep segs c (evs i) (SNext (nx i)))
  /\ (forall e st, sstep segs c e st -> exists i, e = evs i /\ st = SNext (nx i)).

Inductive realizes : config -> TSet -> Prop :=
| rz_node : forall c (I : Type) (evs : I -> list event) (nx : I -> config)
                   (T : I -> TSet) (i0 : I),
    node_ok c I evs nx ->
    (forall i, realizes (nx i) (T i)) ->
    realizes c (t_alt (fun i => t_emit (evs i) (T i)))
| rz_halt : forall c,
    m_halted (cfg_model c) <> None ->
    realizes c t_nil
| rz_conseq : forall c T T',
    realizes c T -> t_eq T T' -> realizes c T'.


Lemma realizes_nonempty : forall c T, realizes c T -> T [].
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - exists i0. left. apply is_prefix_nil.
  - reflexivity.
  - apply Heq. exact IH.
Qed.

Lemma realizes_pclosed : forall c T, realizes c T ->
  forall tr tr', T tr -> is_prefix tr' tr -> T tr'.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr tr' HT Hp.
  - destruct HT as [i [Hpre | (tr0 & -> & HT0)]]; exists i.
    + left. eapply is_prefix_trans; eauto.
    + apply is_prefix_app_split in Hp as [Hp | (tr0' & -> & Hp)].
      * left. exact Hp.
      * right. exists tr0'. split; [reflexivity | eapply IH; eauto].
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - apply Heq. eapply IH; [apply Heq; exact HT | exact Hp].
Qed.


Lemma realizes_star_only : forall c T, realizes c T ->
  forall tr c', star segs c tr c' -> T tr.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr c' Hstar.
  - inversion Hstar as [|c1 e c2 tr2 c3 Hss Hstar2]; subst.
    + exists i0. left. apply is_prefix_nil.
    + destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c2) Hss) as (i & -> & Heq2).
      inversion Heq2; subst c2.
      exists i. right. exists tr2. split; [reflexivity | eapply IH; exact Hstar2].
  - destruct (star_halted_nil segs c tr c' Hh Hstar) as [-> _]. reflexivity.
  - apply Heq. eapply IH; exact Hstar.
Qed.


Lemma realizes_admits : forall c T, realizes c T ->
  forall tr, T tr -> obs_trace segs c tr.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr HT.
  - destruct Hnode as [Hcomp _].
    destruct HT as [i [Hpre | (tr0 & -> & HT0)]].
    + exists (evs i), (nx i). split; [apply star_one; apply Hcomp | exact Hpre].
    + destruct (IH i tr0 HT0) as (tr'' & c'' & Hstar & Hp).
      exists (evs i ++ tr''), c''.
      split; [eapply star_step; [apply Hcomp | exact Hstar] | apply is_prefix_app_mono; exact Hp].
  - unfold t_nil in HT; subst tr. apply obs_trace_nil.
  - apply IH. apply Heq. exact HT.
Qed.

Theorem realizes_obs_iff : forall c T, realizes c T ->
  forall tr, obs_trace segs c tr <-> T tr.
Proof.
  intros c T H tr. split.
  - intros (tr' & c' & Hstar & Hp).
    eapply realizes_pclosed; [exact H | eapply realizes_star_only; eauto | exact Hp].
  - apply realizes_admits; exact H.
Qed.


Lemma sstep_halted_none : forall c e st,
  sstep segs c e st -> m_halted (cfg_model c) = None.
Proof. intros c e st H; inversion H; subst; cbn; assumption. Qed.



Definition rz_path (c : config) : Prop := exists T, realizes c T.



Theorem realizes_coexec : forall c T, realizes c T ->
  OmniRun.coexec segs c (fun tr o => T tr /\ ~ is_error o).
Proof.
  intros c T H.
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - apply coexec_step.
    + destruct Hnode as [Hcomp _]. eapply sstep_halted_none. apply (Hcomp i0).
    + intros e Hss. exfalso. destruct Hnode as [_ Hsound].
      destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate Hbad.
    + intros e c' Hss. destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c') Hss) as (i & -> & Heq2).
      inversion Heq2; subst c'.
      eapply coexec_conseq; [exact (IH i) |].
      intros tr o (HT & Hno). split; [| exact Hno].
      exists i. right. exists tr. split; [reflexivity | exact HT].
  - apply coexec_halt; [exact Hh | split; [reflexivity | exact (fun h => h)]].
  - eapply coexec_conseq; [exact IH |].
    intros tr o (HT & Hno). split; [apply Heq; exact HT | exact Hno].
Qed.

Theorem realizes_no_error : forall c T, realizes c T -> ~ reaches_error segs c.
Proof.
  intros c T H. apply coexec_no_error.
  eapply coexec_conseq; [exact (realizes_coexec c T H) |].
  intros tr o (_ & Hno). exact Hno.
Qed.




Lemma t_alt_unit : forall (f : unit -> TSet), t_eq (t_alt f) (f tt).
Proof.
  intros f tr. split; [intros [[] Hf]; exact Hf | intro Hf; exists tt; exact Hf].
Qed.

Lemma rz_silent1 : forall c c' T,
  node_ok c unit (fun _ => []) (fun _ => c') ->
  realizes c' T ->
  realizes c T.
Proof.
  intros c c' T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit [] T))).
  - apply (rz_node c unit (fun _ => []) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - eapply t_eq_trans;
      [ apply (t_alt_unit (fun _ : unit => t_emit [] T))
      | apply t_emit_nil_eq; eapply realizes_nonempty; exact Hc ].
Qed.

Lemma rz_emit1 : forall c c' e T,
  node_ok c unit (fun _ => e) (fun _ => c') ->
  realizes c' T ->
  realizes c (t_emit e T).
Proof.
  intros c c' e T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit e T))).
  - apply (rz_node c unit (fun _ => e) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - apply t_alt_unit.
Qed.

Lemma rz_alt2 : forall c (IA IB : Type) (nx : IA + IB -> config) (A B : TSet)
                       (a0 : IA) (b0 : IB),
  node_ok c (IA + IB) (fun _ => []) nx ->
  (forall i, realizes (nx (inl i)) A) ->
  (forall i, realizes (nx (inr i)) B) ->
  realizes c (t_alt2 A B).
Proof.
  intros c IA IB nx A B a0 b0 Hnode HA HB.
  assert (HA0 : A []) by (eapply realizes_nonempty; apply (HA a0)).
  assert (HB0 : B []) by (eapply realizes_nonempty; apply (HB b0)).
  apply (rz_conseq c
    (t_alt (fun i : IA + IB =>
              t_emit [] (match i with inl _ => A | inr _ => B end)))).
  - apply (rz_node c (IA + IB) (fun _ => []) nx
             (fun i => match i with inl _ => A | inr _ => B end) (inl a0) Hnode).
    intros [i|i]; [apply HA | apply HB].
  - intro tr. unfold t_alt2. split.
    + intros [[i|i] Hi];
        [ left; exact (proj1 (t_emit_nil_eq A HA0 tr) Hi)
        | right; exact (proj1 (t_emit_nil_eq B HB0 tr) Hi) ].
    + intros [H | H];
        [ exists (inl a0); exact (proj2 (t_emit_nil_eq A HA0 tr) H)
        | exists (inr b0); exact (proj2 (t_emit_nil_eq B HB0 tr) H) ].
Qed.


Lemma node_instr : forall ms model ms',
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  node_ok (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms' model).
Proof.
  intros ms model ms' Hh Hlazy Hsvc Hstep. split.
  - intros []. apply (sstep_instr segs ms model ms' model);
      [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - intros e st Hss.
    destruct (sstep_instr_inv segs ms model ms' e st Hlazy Hsvc Hstep Hss) as [-> ->].
    exists tt. split; reflexivity.
Qed.

Lemma rz_step : forall ms model ms' T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  realizes (mkCfg ms' model) T ->
  realizes (mkCfg ms model) T.
Proof.
  intros ms model ms' T Hh Hlazy Hsvc Hstep Hc.
  eapply rz_silent1; [apply node_instr; eassumption | exact Hc].
Qed.

Lemma rz_msteps : forall ms ms' model T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  realizes (mkCfg ms' model) T ->
  realizes (mkCfg ms model) T.
Proof.
  intros ms ms' model T Hh Hlazy Hms;
    induction Hms as [ms | ms ms1 ms2 Hsvc Hstep Hms IH];
    intro Hc; [exact Hc|].
  eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep
                  | apply IH; exact Hc].
Qed.



Lemma rz_exit : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  realizes (mkCfg ms model)
           (t_exit (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)).
Proof.
  intros ms model x8 Hh Hsvc Hx8.
  set (code := bv_and (ms_gpr ms 0) (Z_to_bv 64 255)).
  unfold t_exit.
  eapply (rz_emit1 (mkCfg ms model) (mkCfg ms (with_halted code model))).
  - split.
    + intros []. cbn.
      replace [ExitEv code (m_fs model)]
        with ([] ++ [ExitEv code (m_fs (with_halted code model))]) by reflexivity.
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted code model) [] code);
        [exact Hh | exact Hsvc
         | apply (exit_dispatch_ok (sys_input segs ms x8) model);
           rewrite in_sysno_sys_input; exact Hx8
         | reflexivity
         | apply m_killed_with_halted ].
    + intros e st Hss.
      destruct (sstep_exit_inv segs ms model x8 e st Hh Hsvc Hx8 Hss) as [-> ->].
      exists tt. split; reflexivity.
  - apply rz_halt. cbn. discriminate.
Qed.



End WithSegs.


























Definition t_outcomes (fs : Fs.Fs)
    (U : (list (list byte) * word) -> Prop) : TSet :=
  fun tr => exists o, U o /\ is_prefix tr (AllocSim.outcome_trace fs o).

Lemma t_alt_emit_nil : forall (I : Type) (f : I -> TSet),
  (forall i, f i []) -> t_eq (t_alt (fun i => t_emit [] (f i))) (t_alt f).
Proof.
  intros I f H tr. split.
  - intros [i Hi]. exists i. exact (proj1 (t_emit_nil_eq (f i) (H i) tr) Hi).
  - intros [i Hi]. exists i. exact (proj2 (t_emit_nil_eq (f i) (H i) tr) Hi).
Qed.





Definition t_writes_ch_pick (ch : word) (bufs : list (list byte)) (T : TSet) : TSet :=
  fold_right (t_write_ch ch) T bufs.








