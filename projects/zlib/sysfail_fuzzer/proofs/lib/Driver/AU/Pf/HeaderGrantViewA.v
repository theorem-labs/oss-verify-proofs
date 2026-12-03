(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderScopeA HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.
Inductive one : Z -> Z -> list block -> Prop :=
| no n : one 0 n []
| yes p a n : 0<n<=256 -> 0<a+16<2^64 -> one (a+16) n [(p,a,16+n)].
Lemma pop rows addr sz blocks : HeaderScopeA.grants (rows++[(addr,sz)]) blocks ->
 exists previous q, blocks=q++previous /\ HeaderScopeA.grants rows previous /\ one addr sz q.
Proof.
 intros g. remember (rows++[(addr,sz)]) as key eqn:eq in g. destruct g as [|rs bs n old|rs bs p a n old nn pos].
 - symmetry in eq. apply app_eq_nil in eq as [_ fail];discriminate.
 - apply app_inj_tail in eq as [-> e]. injection e as e1 e2. subst addr sz. exists bs,[]. split;[reflexivity|split;[exact old|constructor]].
 - apply app_inj_tail in eq as [-> e]. injection e as e1 e2. subst addr sz. exists bs,[(p,a,16+n)]. split;[reflexivity|split;[exact old|now constructor]].
Qed.
Lemma no_rows blocks : HeaderScopeA.grants [] blocks -> blocks=[].
Proof.
 intros g. remember (@nil (Z*Z)) as key eqn:eq in g. destruct g;[reflexivity|apply app_eq_nil in eq as [_ fail];discriminate|apply app_eq_nil in eq as [_ fail];discriminate].
Qed.
Definition cap (b:bool)(n:N):=if b then Z.of_N n else 0.
Definition data (b:bool)(n:N):=if b then Some (DslBytes.repeatN n 0) else None.
Lemma view {rc:runConstT} m a z q (b:bool) n :
 one a z q -> (b=true -> 0<a<2^64) -> (b=false -> a=0) -> max18A a z=cap b n ->
 HeaderScopeA.cleared m q -> HeaderRangesA.obufA q (data b n) a m /\ 0<=cap b n<=256 /\ (b=true -> 0<cap b n).
Proof.
 intros choice present absent size bytes. destruct choice as [z|p addr z nn pos].
 - destruct b;[specialize (present eq_refl);lia|cbn;repeat split;try reflexivity;try discriminate;lia].
 - destruct b;[|specialize (absent eq_refl);lia]. unfold max18A in size. rewrite (proj2 (Z.eqb_neq (addr+16) 0)) in size by lia.
   cbn [cap data HeaderRangesA.obufA] in *;subst z. split;[|split;[lia|intros;lia]].
   rewrite KitFacts.repeatN_repeat. exists p,addr.
   unfold zlength. rewrite repeat_length. replace (Z.of_nat (N.to_nat n)) with (Z.of_N n) by lia.
   split;[reflexivity|]. split;[reflexivity|]. split.
   + pose proof (bytes p addr (16+Z.of_N n) ltac:(now left)) as c.
     replace (16+Z.of_N n-16) with (Z.of_N n) in c by lia.
     replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in c by lia.
     unfold to_bytes. rewrite map_repeat. exact c.
   + split;[apply Forall_forall;intros y i;apply repeat_spec in i;subst y;lia|lia].
Qed.
Lemma triple {rc:runConstT} m p hb pre pe pn pc ze zn zc e n c em nm cm :
 HeaderScopeA.grants [(pe,ze);(pn,zn);(pc,zc)] pre -> HeaderScopeA.cleared m pre ->
 (e=true -> 0<pe<2^64) -> (e=false -> pe=0) -> max18A pe ze=cap e em ->
 (n=true -> 0<pn<2^64) -> (n=false -> pn=0) -> max18A pn zn=cap n nm ->
 (c=true -> 0<pc<2^64) -> (c=false -> pc=0) -> max18A pc zc=cap c cm ->
 HeaderRangesA.a8A_bufsA (pre++[(p,hb-16,96)]) (p,hb-16,96) m (data e em) (data n nm) (data c cm) pe pn pc /\
 0<=cap e em<=256 /\ 0<=cap n nm<=256 /\ 0<=cap c cm<=256 /\ (e=true -> 0<cap e em) /\ (n=true -> 0<cap n nm) /\ (c=true -> 0<cap c cm).
Proof.
 intros g zero ep ea ev np na nv cp ca cv.
 destruct (pop [(pe,ze);(pn,zn)] pc zc _ g) as (pre1 & qc & -> & g1 & a3).
 destruct (pop [(pe,ze)] pn zn _ g1) as (pre2 & qn & -> & g2 & a2).
 destruct (pop [] pe ze _ g2) as (pre3 & qe & -> & g3 & a1).
 rewrite (no_rows _ g3),app_nil_r in *.
 assert (sub:forall xs : list block, incl xs (qc++qn++qe) -> HeaderScopeA.cleared m xs)
   by (intros xs sub p0 x sz i;exact (zero p0 x sz (sub _ i))).
 pose proof (view m pe ze qe e em a1 ep ea ev (sub qe ltac:(intros x i;apply in_or_app;right;apply in_or_app;now right))) as (E & EB).
 pose proof (view m pn zn qn n nm a2 np na nv (sub qn ltac:(intros x i;apply in_or_app;right;apply in_or_app;now left))) as (N & NB).
 pose proof (view m pc zc qc c cm a3 cp ca cv (sub qc ltac:(intros x i;apply in_or_app;now left))) as (C & CB).
 split;[exists qe,qn,qc;split;[repeat rewrite app_assoc;reflexivity|tauto]|tauto].
Qed.
