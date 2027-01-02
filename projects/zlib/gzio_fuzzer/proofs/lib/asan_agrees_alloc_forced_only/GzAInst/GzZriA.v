(* SPDX-License-Identifier: MIT *)
(** * GzAInst.GzZriA — the ASan inflate relation and ZRIF at zlib 1.4

    At 1.4 GzModels' inflate is GzI/IRealS, so the ASan tier's inflate handle is [IRealS.istate gptr]
    (the model's inflate_state, the z_stream fields inflate keeps, the state block, the window once inflate allocated
    it), not the bare state pointer of the 1.3.1 instance (GzI/IInstance, [IS := ptr]).
    - [zriA m S i]: the light representation at the handle (inflate never ran, as on every read path the halts row
      reaches): no window yet, the model's state passes inflateStateCheck (so IRealS's inflateEnd frees, as the
      binary's does), and memory holds GzI/GiEnd's light cells at the state block ([zriG asegs ZA_ZCALLOC ZA_ZCFREE],
      already at 1.4's layout: GzI/GiReset2's [ireset_post31] is the 168 scalar bytes of 1.4's 7176-byte state, the
      tail at 7160 is sane / back / was).
    - [zriA_iblocks]: under [zriA], IRealS's footprint is the state block alone, IInstance's [iblocks].
    - [gA_zri_framed]: projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA's ZRIF at [zriA] and [IRealS.iblocks];
    - [gA_zri_keep]: GzContracts' keep law at the same relation;
    - [zriA_init31]: inflateInit2(strm, 31)'s handle ([IRealS.gi_init2_of]'s [mkIState] of [init31]) satisfies
      [zriA] once memory holds the light cells;
    - [zriA_reset]: inflateReset ([IRealS.gi_reset_of]) keeps the model conjuncts, so the relation carries over once
      memory holds the light cells again. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Z_dimgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzZriA () := KReplay.lz_vm "##[xI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd15Logic8eq_ind_r!t&=bool00K!sFA2I!t+72eq00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only7GzAInst6GzZriA3ZMIAinflateStateCheckC!ts;3fstI!tVh5zspec6zmodel<I!tP-=!t]&_state00!t>v6ZIface5zstrm!x^/!wZ3prod!wz?!sF$1C9!tpg3GzI6IRealS:init31_pre!t&t3iz!yaj!vq7>Z_STREAM_ERROR!t7v7!yB&@!y=&ResetKeepC!zV~tate8ivar_ref!t7~!t7$:iset_wnext!t9~!t9/have!t9~!t9/sizeK!#6^>1!#6^76eq_sym!{tt@!|x,_c!#5Q5!tL,ind!{4~4aux!{$~!{$%9!wI$back!wH@3!sD=8positive03!t{~!t{-san!yEA2!tV~!tV-!}C~!}C+=!t8$distcod!}F~!}F%<!t<$len!t;~!t;+!z8&its!t8~!t8-hold!t8~!t8/ea!t8~!t8/dmax!}PG2!#7p~!#7p+flags!{y~!{y-havedict!w-~!w--las!t8~!t8/m!}0~!}0'!ws%total!t9~!t9$4HEADK!t3~tate7codeptr!#>f3!#Hd,negbC56Stdlib6ZArith6BinInt1Z3eqb!v$~!v$$7is_wra!#=gv!#H6%<zs_set_adler!ub<4la!#@Dw!tS&:!tS&msg!t3}8MSG_NULL!t1}?!u>&!|4$_in!t8}@!t80out!t9}4Z_OKK!#VL:1!tGv!#FJ&!#VN5!t;}<!#Om-!#J=s6!#J=$".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.Inflate.

(** The ASan tier's inflate handle. *)
Notation gistA := (IRealS.istate gptr).

(** The ASan inflate relation ([zri] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at the ASan instance, with [IS := IRealS.istate gptr]); zalloc /
    zfree hold the ASan image's zcalloc / zcfree. *)
Definition zriA (m : mem) (S : Z) (i : gistA) : Prop :=
  IRealS.ii_w i = None /\ ZMI.inflateStateCheck (IRealS.ii_x i) = false
  /\ IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr m S (IRealS.ii_s i).

(** The relation's memory part is GiEnd's light representation at the state block. *)
Lemma zriA_rep : forall m S i, zriA m S i -> gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr (IRealS.ii_s i)).
Proof. intros m S i (_ & _ & Z). exact Z. Qed.

(** Without a window, IRealS's footprint is the state block alone (IInstance's). *)
Lemma iblocks_nowin : forall i : gistA, IRealS.ii_w i = None ->
  IRealS.iblocks i = IInstance.iblocks (IRealS.ii_s i).
Proof.
  intros [x z s w] Hw. cbn [IRealS.ii_w] in Hw. subst w. reflexivity.
Qed.

Lemma zriA_iblocks : forall m S i, zriA m S i -> IRealS.iblocks i = [(IRealS.ii_s i, 7176)].
Proof. intros m S i (Hw & _ & _). rewrite (iblocks_nowin i Hw). reflexivity. Qed.

(** ZRIF. *)
Lemma gA_zri_framed : forall W m m' S i, zriA m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IRealS.iblocks i)) ->
  zriA m' S i.
Proof.
  intros W m m' S i (Hw & Hc & Z) MU WM D1 D2. rewrite (iblocks_nowin i Hw) in D2.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_frame asegs ZA_ZCALLOC ZA_ZCFREE gaddr W m m' S (IRealS.ii_s i) Z MU WM D1 D2).
Qed.

(** The keep law at the ASan image. *)
Lemma gA_zri_keep : zri_keep_law asegs gaddr zriA IRealS.iblocks.
Proof.
  intros m m' S i (Hw & Hc & Z) K. rewrite (iblocks_nowin i Hw) in K.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_keep asegs ZA_ZCALLOC ZA_ZCFREE gaddr m m' S (IRealS.ii_s i) Z K).
Qed.

(** inflateInit2(strm, 31)'s model state passes the check (GzM/MIsInvInstL's [init31_check], restated here so this
    file stays off GzModels' cone). *)
Lemma zriA_init31_check : forall j, ZMI.inflateStateCheck (fst (IRealS.init31 j)) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzZriA ()) [] "##4|p%1p'2g0000g000PS10O1g000ng001LS11g001lS12Q!s1$2LS13!s1&fS14g004QS15g004nS16g006^S17Q!s9$8@S18Q16Q17O2S19Q10Q11Q18Q!s2$O2S1:f0g008`S1;!s;%Q1;!sX%g009@S1<f1!t`$:\S1=O4g00<1S1>!s0$=ZS1?g00?FS1@g00@oS1Ag00BZS1Bg00DES1CQ!si+F0S1DO2Q!s'+S1EQ1=O3n010!s#$20000O3O3O1Q12O3i201bpB0120g00FN!u4$4Q1AQ1BQ!t%%0O1Q!s|3FO1S1GQ12g00FjS1Hf0O1O4Q!vY$Q12Q1GO3g00HL!s6'1!sB'4Q15!uv%!s/$!vQ+:f!v8%!vA0!tW02!tW6IQ1=O4Q1>O4Q!w#7HhS1JQ1@Q!x$$JH!wS$L2S1Kg00LPS1LO1O2i211s!u|$1Q!sU-M5!sU$N_S1MQ!sP%!sK%g00O=g00Pgg00RUg00TBg00Ulg00WV!si/Y@f0Q1Mg00ZjS1NQ!s%NLO1!s$B!t\,[Og00]:g00^hg00`Rg00b<Q1I!vE&Og00cg!vY/Q1K!uI&O3!vt2g00eLS1PQ1DO1O2Q!s0-DO2O3O!x7%7g00g6g00gTg00h1Q1OO1S1Q!sL%1g00iYg00k@Q1QQ!v_+g00k^g00mCg00nfQ1Dg010PQ1DQ1=O2O2O2S1RO2Q1R!zs24g012;O4!s=01!{2-!{,'13Z!z4%O2!z,$EO1f0O6i221HpB2122!zJ@?!x'$F!|F$!t+-eg0144!{w&O1Q!{Z&6!sr>g015a!st$!|T&!sx2!sa5g017I!s~$!sK+i231j!uQ$3o").
Qed.

(** inflateInit2's handle ([IRealS.gi_init2_of]'s result at block [p]) is related once memory holds the cells. *)
Lemma zriA_init31 : forall m S (p : gptr) j,
  gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr p) ->
  zriA m S (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None).
Proof.
  intros m S p j R. pose proof (zriA_init31_check j) as C.
  destruct (IRealS.init31 j) as [s z]. cbn [fst] in C.
  split; [reflexivity| split; [exact C| exact R]].
Qed.

(** inflateReset keeps the check (GzM/MIsInvInstL's [i_reset_inv_inst], restated), the block and the window. *)
Lemma zriA_reset_check : forall i : gistA, ZMI.inflateStateCheck (IRealS.ii_x i) = false ->
  ZMI.inflateStateCheck (IRealS.ii_x (IRealS.gi_reset_of i)) = false.
Proof.
  intros [x z s w] H. cbn [IRealS.ii_x] in H.
  unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z].
  unfold ZMI.inflateReset. rewrite H. unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact H) end.
  reflexivity.
Qed.

Lemma gi_reset_of_sw : forall i : gistA,
  IRealS.ii_s (IRealS.gi_reset_of i) = IRealS.ii_s i /\ IRealS.ii_w (IRealS.gi_reset_of i) = IRealS.ii_w i.
Proof.
  intros [x z s w]. unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z IRealS.ii_s IRealS.ii_w].
  destruct (ZMI.inflateReset _ x z) as [[x' z'] u]. split; reflexivity.
Qed.

Lemma zriA_reset : forall m m' S i, zriA m S i ->
  gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m' S (gaddr (IRealS.ii_s i)) -> zriA m' S (IRealS.gi_reset_of i).
Proof.
  intros m m' S i (Hw & Hc & _) R. destruct (gi_reset_of_sw i) as [Es Ew].
  split; [rewrite Ew; exact Hw| split; [exact (zriA_reset_check i Hc)|]].
  rewrite Es. exact R.
Qed.
