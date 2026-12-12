(* SPDX-License-Identifier: MIT *)
(** * GzI.IInstance — the inflate side of the gz_ops instance

    What GzRel / GzContracts / GzR take as section variables for the inflate stream, given for the light
    representation of GzI/GiEnd: on the read paths plain halts reaches the temp file is empty, inflate never
    runs, and the stream inflateEnd gets is exactly as inflateInit2(strm, 31) left it.
    - [IS := ptr]: the inflate state block, 7176 bytes at zlib 1.4 (zcalloc's malloc);
    - [iblocks i := [(i, 7176)]]; [i_tin], [i_tout] := 0 (no byte is ever inflated);
    - [zri m S i := gi_rep m S (addr i)]: the z_stream at [S] points to the block, and the block holds what
      inflateReset2 writes at windowBits 31 (GiEnd.gi_state);
    - [gi_init2_of]: inflateInit2's allocation, [inl p] for the block or [inr Z_MEM_ERROR];
      [gi_end_of]: inflateEnd's free of the block (the window was never allocated), Z_OK.
    [zri_keep] is GzContracts.zri_keep_law for it, [zri_frame] the frame hypothesis GzR and GzP take.
    [zriG segs zc zf] / [zriG_keep] / [zriG_frame] are the same over any segment list and zcalloc / zcfree
    addresses: the ASan tier's relation is [zriG asegs ZA_ZCALLOC ZA_ZCFREE] (zriA), and the plain names above are
    their instances at psegs and [Z_ZCALLOC] / [Z_ZCFREE]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit GiReset2 GiEnd.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_IInstance () := KReplay.lz_vm "##<@I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Frame3ivlC!tC;8list_ind!te,7Numbers7BinNums1Z!tcv=disjoint_fromC56Stdlib6ZArith6BinInt1Z2le!sB<3addK!u+?1!w125Logic4True00K!sB=1K!wiA1!x1=prod!t&4!sf32!tf83and00!sA82or!u#:!s[$1I4!vA&9micromega:ZM!s1';!vV%!w|$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!v8<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!}l0!z$3uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!~3=8positive03!sKG!{#E3Op2!srI!~s>!w1$!sF=6option!t\8!w336!x^<8B!sJ&C!{k@CZ!sT$Checker_sound!#3@72eq!#4w>bool!#4w>!sF$!#6_82eq!zv8!tt-=!tt0C!|_<4fi!u54!#6l21".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The inflate state's size (sizeof(struct inflate_state) in gzio's 1.4 link: zcalloc(1, 7176)). *)
Definition GI_STATE_SIZE : Z := 7176.

Lemma ii_disj_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  disjoint_from W a' n'.
Proof.
  ltac2:(KReplay.run1z (kr_t_IInstance ()) [] "##DRp%1p'2g0000S10g000PS11O1g001eQ11Q10Q!s6&2GS12Q!s%'g002eS13f4f3f2O3g004DS14f4f2O2S15Q14g004`S16!sH$2S17Q16f5f4O!s4$8!sH%5=S19f3O2S1:Q13f8!sH$3pB1000!s+5i202n'pB1120i212a!s2%1i221n!s1$2i231a!s1$3S1;i241WpB0124Q!u615[Q15Q18Q1:g0067i252H3!sQ$5i262H2!s2$6i272H1!s2$7i281H!s1$8!s+$0!s+$!sC%!sU%3!t4/Q13g006SS1<!ve$!vJ%!tE+Q13Q!s@'!ul@!uf%!u`%!u[%!uV%eQ11g007!tC+!wt%Q1;!tT57SS1=Q11f6f5O3!tX7!sD$:f9O3!t\Y!wh'91l!s7$9f0!tf@g0083S1>g008NS1?Q14Q17f7O2Q14f6!y'%@O2Q13f5!u#%O2!u%->Q!sZ&6f7f6O2f;!s`%:f7O2!s]%9!s@$3!sR06f5O2f<!sR%;f6!sR':!v8%O2f3!sS,9f8O2S1Af=!sV%<f9!sV'<!vJ%g008h!sW'Af?!sN%>!sN,=!sk$!y-2!s%%=g009CS1Bg009oS1Cg00:[S1D!v<%;DS1E!s1&mS1FQ!s%$g00<LS1GO1O1S1HO1S1IO2Q!s[$Q!sV$Q1HO2S1J!s4'GO2O3!tx$<kS1KO2!xZ$BQ1C!s\1FQ1IO1!sr,J!s?-GO1!sl%Q!sg%<Q1BO1!s7%0!s2$g00=WS1L!sX$L!u,%>5S1MQ12f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00>SQ12O1O4O4g00?1!s4$g00?OS1Ng00@3S1O!s;'@^S1Pg00A=S1QQ1Qg00A]S1Rg00B=S1SQ!sQ&Q1PQ!sG$Q!sB%aS1T!tn%CLS1U!s1&oS1V!s1%DRS1WO2S1XQ!s9'E7S1YQ1W!u|%S1Zg00E\S1[Q!sf$!sN+FCS1\Q!sQ'1O2S1]!sC%!s;$\!s>+O3S1^!u[$FhS1_O7g00GHS1`Q1QO1Q1N!u37Q!uJ9Q!uE$Q1]Q1[Q1XO4Q1_O7Q!srAg00GjS1a!t6V^!t6$!uK%!uH&2S1b!tF+!sc@!v&+!vB/c!sx$]!sh&!u2/!tnWZ!st$!t^Jc!vS0O7O8O8O8g00H!vU-RO2g00I0f0f!s/$bg00J<S1dg00J\S1e!sF$K<Q!s8$KVf0f!~\$eO3dg00LB!t9$9f1O3O4i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#9[$=i2>4__x!#9c$>i2?4__x!#:T$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x6!s4$!t]%!s%24Q16f0f!~^$6f4f5!#4o$4f5!s:%!#6>+7O!~/$!sB%!#6>%!sD'3!~I$5O2Q1@O2!#939=!s+$>!s+$?!s+$@!s+$A!s+$Bf0f;f<f?f@f9f:f6f7f2O9i2C7__arith!v7$Cf<f;f:f9f8f0f!#?@$8O4i2D2H!uk%Di2E2H!v,%Ef1f0O2n20010!s#$12!s/&!#>1$!#>'$!#=}$!#=xO!#<#$g00LaS1f!s=%f7f6O4!#<W>Q!sQ+;f:O4!#<d\ei2F2I!#?{$F!s+$4i2G2hi!s2$Gi2H2lo!s2$H!uy%i2I1pi2J1z!v'$12I01012112J12J!uY%f0O!v/%4o").
Qed.

(** Cells inside an interval a callee keeps. *)
Lemma ii_keeps_cells : forall segs K (m m' : mem) A cs lo hi, rw_cells segs m A cs -> keeps segs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells segs m' A cs.
Proof.
  intros segs K m m' A cs lo hi Hc Hk Hin H1 H2. eapply GzCall.rw_cells_agree; [exact Hc|].
  eapply GzCall.keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

Lemma ii_post31_size : forall S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  Z.of_nat (cells_size (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)) = 168.
Proof. intros. reflexivity. Qed.

Lemma ii_tail_size : forall (v w : word) (padT : list byte), Z.of_nat (cells_size [C8 v; C4 w; CB 4 padT]) = 16.
Proof. intros. reflexivity. Qed.

Lemma ii_priv_size : forall As jdt jrs, Z.of_nat (cells_size (gi_priv As jdt jrs)) = 64.
Proof. intros. reflexivity. Qed.

Lemma ii_privG_size : forall zc zf As jdt jrs, Z.of_nat (cells_size (gi_privG zc zf As jdt jrs)) = 64.
Proof. intros. reflexivity. Qed.

(** The relation and its two laws over any segment list and any zcalloc / zcfree addresses (the ASan tier's zriA is
    [zriG asegs ZA_ZCALLOC ZA_ZCFREE]); Section Instance below has the plain ones, at psegs. *)
Section InstanceG.
Variable segs : list Segment.
Variables (zc zf : Z).
Context {ptr : Type}.
Variable addr : ptr -> Z.

Definition zriG (m : mem) (S : Z) (i : ptr) : Prop := gi_repG segs zc zf m S (addr i).

Lemma zriG_keep : forall m m' S i, zriG m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr [(i, GI_STATE_SIZE)]) m m' -> zriG m' S i.
Proof.
  intros m m' S i [(v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & C1 & C2)
                   (jdt & jrs & C3)] K.
  unfold fp_of in K. cbn [map fst snd] in K. unfold ZSTREAM_PUB, ZSTREAM_SIZE, GI_STATE_SIZE in K.
  split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split.
    + eapply ii_keeps_cells; [exact C1| exact K| right; left; reflexivity| lia|]. rewrite ii_post31_size. lia.
    + eapply ii_keeps_cells; [exact C2| exact K| right; left; reflexivity| lia|]. rewrite ii_tail_size. lia.
  - exists jdt, jrs. eapply ii_keeps_cells; [exact C3| exact K| left; reflexivity| lia|]. rewrite ii_privG_size. lia.
Qed.

Lemma zriG_frame : forall W m m' S i, zriG m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr [(i, GI_STATE_SIZE)]) ->
  zriG m' S i.
Proof.
  intros W m m' S i [(v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & C1 & C2)
                     (jdt & jrs & C3)] MU WM D1 D2.
  unfold fp_of in D2. cbn [map fst snd] in D2. inversion D2 as [|? ? D _]; subst. cbn [fst snd] in D.
  unfold ZSTREAM_PUB, ZSTREAM_SIZE in D1. unfold GI_STATE_SIZE in D.
  split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split.
    + eapply rw_cells_transport; [exact C1| exact MU| exact WM|].
      rewrite ii_post31_size. eapply ii_disj_sub; [exact D| lia| lia| lia].
    + eapply rw_cells_transport; [exact C2| exact MU| exact WM|].
      rewrite ii_tail_size. eapply ii_disj_sub; [exact D| lia| lia| lia].
  - exists jdt, jrs. eapply rw_cells_transport; [exact C3| exact MU| exact WM|].
    rewrite ii_privG_size. eapply ii_disj_sub; [exact D1| lia| lia| lia].
Qed.
End InstanceG.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.

Definition iblocks (i : ptr) : list (ptr * Z) := [(i, GI_STATE_SIZE)].
Definition i_tin (i : ptr) : Z := 0.
Definition i_tout (i : ptr) : Z := 0.

Definition zri (m : mem) (S : Z) (i : ptr) : Prop := zriG psegs Z_ZCALLOC Z_ZCFREE addr m S i.

(** inflateInit2(strm, 31): the state block from zcalloc, or Z_MEM_ERROR (nothing allocated). *)
Definition gi_init2_of : @M St (ptr + Z) :=
  mbind (mal GI_STATE_SIZE) (fun r =>
  match r with
  | Some p => mret (inl p)
  | None => mret (inr Z_MEM_ERROR)
  end).

(** inflateEnd: the window was never allocated (inflate never ran), so only the state block is freed. *)
Definition gi_end_of (i : ptr) : @M St Z := mbind (fre (Some i)) (fun _ => mret Z_OK).

(** [zri] reads only the stream's private 64 bytes and the state block ([GzContracts.zri_keep_law]). *)
Lemma zri_keep : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Proof. exact (zriG_keep psegs Z_ZCALLOC Z_ZCFREE addr). Qed.

(** ... and writes that miss them leave it alone (the frame hypothesis GzR and GzP take). *)
Lemma zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Proof. exact (zriG_frame psegs Z_ZCALLOC Z_ZCFREE addr). Qed.

End Instance.
