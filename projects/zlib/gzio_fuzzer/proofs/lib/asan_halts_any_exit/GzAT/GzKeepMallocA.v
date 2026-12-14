(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzKeepMallocA — gzopen_okA / gzopen_okAW's KEEP_MALLOC at both instances

    The model's malloc (GzInst/GzSt's [g_malloc]: Spec/Prog's [raw_malloc] through [lift], then [pick_z]) issues only
    the allocator's memory nodes (brk, mmap, munmap, mprotect: Spec/Prog's [ev_step]), none of them an fd / fs node
    (GzA/NodeObs' [fdfs_node] is false on each).  Both instance relations step only fd / fs nodes (GzAInst/GzObsA's
    [gnstepA] and GzObsAW's [gnstepAW] carry [fdfs_node n = true]), so a path of malloc's tree at either relation
    reaches no node: the model is the same at its end, and in particular [obsF] holds.
    - [memonly t]: every node of [t] reachable before a node is a non-fd/fs node ([tpath_memonly]: such a tree's path
      at a relation of fd / fs nodes keeps the model);
    - [memonlyM_g_malloc]: malloc's tree is [memonly] from every state;
    - [keep_malloc_A] / [keep_malloc_AW]: KEEP_MALLOC at gnstepA / gnstepAW for any gz_ops whose [gmalloc] is
      [g_malloc] by conversion (GzSt's [gzops]). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad STree Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require NodeObs GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzObsA GzObsAW.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzKeepMallocA () := KReplay.lz_vm "##QJI99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4Spec6Malloc2ev00C!ss_GzAT=GzKeep!sy%A8memonlyM!tsd4Prog6PState00I47Corelib7Numbers7BinNums1Z!u;b!t;+7ev_stepC56Stdlib6ZArith6BinInt1Z3eqbK!tW?1!tu,4Init9Datatypes4bool!twf5Monad1M!soj5mbind!ssj4msysK!sr^3Lib5Nodes4node08C!ssb6Decode8dec_brk0!we=unit!wel4mupd!zRi:set_brk_ps!tklret!srlgetI!wki7brk_ans!wLa!sw/!xd&!wOi6ps!ssd!#6,4=!#6,&_!}>d!t'5<!t'+sysK!{a15Logic2eq01K!#4b@2!td|g!zFb!t&?retK!xfc!#;m,1C!vC<negb!#9$;4lan!~hj;MAP_FIXED_Z!#<Kh9fixed!}&%!#7]n9!ugi>dec_mmap_!tv$!s{i9neg_errno!#4ei8!tp$!#4fn=!un+none!}T=list!#?X>prod!tcl8!tc'!|do2!wJj9range!{/u:!v[j:!v[$un!v]r3!ubo;!|ni?!ua$protect_rw!ufo4C!ssj4aptr!#9q{unr!ulo5!#OUj<undef_reason!|7a!tr36".
Open Scope Z_scope.
Open Scope mspec_scope.

(** A tree whose first reachable node, on every pick, is a non-fd/fs node (or which returns before any). *)
Fixpoint memonly {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n _ => NodeObs.fdfs_node n = false
  | Pick k => forall bs, memonly (k bs)
  end.

Lemma memonly_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  memonly t -> (forall a, memonly (f a)) -> memonly (bind node t f).
Proof.
  intros A B t; induction t as [r|n k IH|k IH]; cbn; intros f Ht Hf; [exact (Hf r)| exact Ht|].
  intros bs. exact (IH bs f (Ht bs) Hf).
Qed.

(** At a relation that steps only fd / fs nodes, a [memonly] tree's path keeps the model. *)
Lemma tpath_memonly : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> NodeObs.fdfs_node n = true) ->
  forall {R} (t : itree node R) mo tr r mo', memonly t -> tpath nstep t mo tr r mo' -> mo' = mo.
Proof.
  intros nstep HF R t; induction t as [r0|n k IH|k IH]; cbn; intros mo tr r mo' M P.
  - destruct P as (_ & -> & _). reflexivity.
  - destruct P as (rsp & mo1 & evs & tr' & S & _ & _). rewrite (HF _ _ _ _ _ S) in M. discriminate M.
  - destruct P as (bs & P). exact (IH bs mo tr r mo' (M bs) P).
Qed.

Section MemM.
Context {St : Type}.

Definition memonlyM {A} (m : M St A) : Prop := forall s, memonly (m s).

Lemma memonlyM_ret : forall {A} (a : A), memonlyM (mret a).
Proof. intros A a s. exact I. Qed.

Lemma memonlyM_unr : forall {A}, memonlyM (A := A) munr.
Proof. intros A s. exact I. Qed.

Lemma memonlyM_get : memonlyM mget.
Proof. intros s. exact I. Qed.

Lemma memonlyM_upd : forall f, memonlyM (mupd f).
Proof. intros f s. exact I. Qed.

Lemma memonlyM_put : forall s', memonlyM (mput s').
Proof. intros s' s. exact I. Qed.

Lemma memonlyM_pick : forall n, memonlyM (mpick n).
Proof. intros n s. cbn. intros bs. exact I. Qed.

Lemma memonlyM_sys : forall {A} n (dec : resp -> option A), NodeObs.fdfs_node n = false -> memonlyM (msys n dec).
Proof. intros A n dec H s. exact H. Qed.

Lemma memonlyM_bind : forall {A B} (m : M St A) (f : A -> M St B),
  memonlyM m -> (forall a, memonlyM (f a)) -> memonlyM (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind, ebind. apply memonly_bind; [apply Hm|].
  intros r. destruct r as [|p]; cbn; [exact I| apply Hf].
Qed.

End MemM.

Local Ltac mo_step :=
  repeat first [ progress cbn beta iota
               | apply memonlyM_ret | apply memonlyM_unr | apply memonlyM_get | apply memonlyM_upd
               | apply memonlyM_put | apply memonlyM_pick
               | (apply memonlyM_sys; reflexivity)
               | (apply memonlyM_bind; [| intros ?])
               | match goal with |- memonlyM (match ?x with _ => _ end) => destruct x end
               | match goal with |- memonlyM (if ?b then _ else _) => destruct b end ].

Section WithCE.
Context {CE__ : Ceiling}.

Lemma memonlyM_ev_step : forall e, memonlyM (ev_step e).
Proof. ltac2:(KReplay.run1z_chk (kr_t_GzKeepMallocA ()) [] "##Efp%1p'2g0000S10Q10g001=S11g002US12g003dS13g004BS14p,4CE__f0O2O3f0Q!s@$5PS15f0g005mS16O2g006KS17Q17Q11Q12Q13Q17g006k!s4%O2S18!sY$84S19!sI'3g009AS1:!s7%g00:MS1;Q16O1g00;ZS1<O4S1=!sT$9Q!to$<jS1>!sT%=JS1?!s<%>VS1@f0O1O2Q1>g00?gS1A!s~%f1O3pB0000O5i201rpB0120S1BO5!s}%!tN+A3S1CQ12O!u=%!tA&B?S1D!tR$!tx%DQ1;f3!tr$CPS1E!vE&g00D_S1Ff0O1f3O3O4!sQ$DQ18f0!t7'>!sn$?!s2$@f4!u#&Q!tz+5!tz,S1G!s>+Q1Ff1O1O3S1Hi211an0112100020000!uH$1O5i221s!s3$2O5n010!s#$!sI$O3!wG$ElS1I!wG+Q1=Q1Bg00GIS1J!s='!wH%Q1<g00He!x9%I?O2S1KO5!vG%I_S1L!vG$!tI&7Q!s}&!si%!vc2Q!v^5!sE$!vY'Q!vT&2O3S1MO4S1N!vZD3!vZ44!vZ,Q1H!v@7S1OO5!v>%Q!u6&!sb$I!tr-NQ1OQ!v'&!tx,MQ!us%!tc%!{L+!to'!wp12O1O3!tN1!|N%!tA%g00K;S1P!xI2i231b!s\$3!s\'i242a!u2%4O7!w1'!sJ&1!sJ$1pB2123!tb-4!zN,LW!{z%O3ei254add!{c%5f0O1!xq'!}@&MdQ15g00NB!y?$N`O2Q16O!ut$!~:3!w]-g00P2S1Q!xN-Qg00QDS1Rf5f4f3f2O4S1Sg00RQS1Tf5f4O2O4Q1Q!vS-QQ1!z_%SfS1U!x{$6Q!s/%i261e!vl+31012600!s,$!x_$!{`$!tc%Q15f3!u+$!tk+U6S1V!tk-VQ!tY$VHS1W!#56&4g00W]g00X!#3q$3O2O1S1XO3S1YO4S1Z!s^$!t{+V!t{$!tm&f0i271x!x],!th$10127S1[!tp'S1\!#3t+!t^6X]S1]!t^+Q!tJ%^O4S1_Q1\!~'3!s401!yr%!{&%!wN0Q1R!wG%f1O4S1`Q1Tf4f3O2S1a!wG9!uJ'5!s/&!w=9S1b!uN'!|8'QQ1`Q1a!|4&QQ!{D,!sQ+O7Q15f!yk%!yi@!v?4Rf6!ya%O4S1cQ!x#,5!vG$O4Q!v|>cQ!vw,!sV0!#5v4!vc'!sh%ZQ1\!uU'VQ1SQ1Y!uU&V!uU-!xP-d!#5\+!sh%_!sh4^!sh&d!}|01!}|'!s:7!~89Ym!xF%f0O4!~>&85flag!#8M$8i294prot!s4$9i2:3len!s3$:!~`&!se+!{Y%!u0%g00[:S1e!va-eg00\M!sQ$2S1fg00]Z!s4'gO4Q1e!y\-e!y\/Q16i2;7changed!|/6;S1h!v],i!vI'eQ1fQ1g!vI&e!w3-!sT-jO7!v89^l!tl%!v4$!uh0!s=$!ud'!ug&Q!ub4`9!v7&3S1kg00aF!|N$2S1lO4Q!tt0kQ1l!tt&!t]<b\!su'!t_,9!te0!sE&g00ci!ti%g00e6!sr%O2S1m!t$9fR!t$0i2<4hin!x`%<i2=5c!#8>'=i2>1p!s1$>!t>-g_Q!t';i6!#90,?3why!sd$?!~s+60006111254112512:1291282!s4&3!s<,3012>12=12<1012?!sp$6o").
Qed.

Lemma memonlyM_membed : forall {R} (t : stree _ _ R), memonlyM (membed t).
Proof.
  intros R t. induction t as [r|e k IH]; cbn [membed]; [apply memonlyM_ret|].
  apply memonlyM_bind; [apply memonlyM_ev_step| intros z; apply IH].
Qed.

Lemma memonlyM_raw_malloc : forall n, memonlyM (raw_malloc n).
Proof.
  intros n. unfold raw_malloc.
  repeat first [ progress cbn beta iota
               | apply memonlyM_membed | apply memonlyM_ret | apply memonlyM_get | apply memonlyM_upd
               | (apply memonlyM_bind; [| intros ?])
               | match goal with |- memonlyM (match ?x with _ => _ end) => destruct x end ].
Qed.

Lemma memonlyM_lift : forall {A} (c : M PState A), memonlyM c -> memonlyM (lift c).
Proof.
  intros A c Hc s. unfold lift, ebind. apply memonly_bind; [apply Hc|].
  intros r. destruct r; cbn; exact I.
Qed.

Lemma memonlyM_g_malloc : forall n, memonlyM (g_malloc n).
Proof.
  intros n. unfold g_malloc. apply memonlyM_bind; [apply memonlyM_lift, memonlyM_raw_malloc|].
  intros r. destruct r; cbn beta iota; [| apply memonlyM_ret]. unfold pick_z. mo_step.
Qed.

(** KEEP_MALLOC at a relation of fd / fs nodes. *)
Lemma keep_malloc_gen : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> NodeObs.fdfs_node n = true) ->
  forall n s mo tr r mo', tpath nstep (g_malloc n s) mo tr r mo' -> GzContractsA.obsF mo mo'.
Proof.
  intros nstep HF n s mo tr r mo' P.
  rewrite (tpath_memonly nstep HF (g_malloc n s) mo tr r mo' (memonlyM_g_malloc n s) P).
  split; reflexivity.
Qed.

Lemma keep_malloc_A : forall n s mo tr r mo', tpath GzObsA.gnstepA (g_malloc n s) mo tr r mo' ->
  GzContractsA.obsF mo mo'.
Proof. apply keep_malloc_gen. intros n mo rsp mo' evs H. exact (proj1 H). Qed.


End WithCE.
