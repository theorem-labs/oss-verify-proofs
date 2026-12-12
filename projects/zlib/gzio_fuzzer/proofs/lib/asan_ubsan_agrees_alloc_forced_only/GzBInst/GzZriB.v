(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzZriB () := KReplay.lz_vm "##^ZI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd15Logic8eq_ind_r!t&=bool00K!sFA2I!t+72eq00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7GzBInst6GzZriB3ZMIAinflateStateCheckC!ty;3fstI!t\n5zspec6zmodel<I!tV-=!tc&_state00!tD|6ZIface5zstrm!xp/!wl3prod!x4?!sF$1C9!tvm3GzI6IRealS:init31_pre!t0z3iz!z#p!w'7>Z_STREAM_ERROR!t=|7!y`&@!y[&ResetKeepC!zz~!zz,8ivar_ref!t=~!t=-:iset_wnext!t?~!t?5have!t?~!t?5sizeK!#7H>1!#7H76eq_sym!|Fz@!}P,_c!#6;5!tR,ind!{X~!{X%4aux!{L~!{L/9!w[$back!wZ@3!sD=8positive03!u%~!u%4san!y]A2!t\~!t\4!}m~!}m2=!t>$distcod!}p~!}p/<!tB$len!tA~!tA2!zV&its!t>~!t>4hold!t>~!t>5ea!t>~!t>5dmax!~$G2!#8`~!#8`2flags!|K~!|K4havedict!w@~!w@4las!t>~!t>5m!}`~!}`1!x3%total!t?~!t?-4HEADK!t9~!t9,7codeptr!#?z3!#JP,negbC56Stdlib6ZArith6BinInt1Z3eqb!v4~!v4-7is_wra!#>u|!#It%<zs_set_adler!un<4la!#A^}!tY&:!tY&msg!t9~!t9$8MSG_NULL!t7~!t7$?!uJ&!|^$_in!t>~!t>$@!t>0out!t?~!t?$4Z_OKK!#Xt:1!tM|!#H&&!#Xv5!tA~!tA$<!#Qw-!#L/y6!#L/$".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.Inflate.

(** The ASan tier's inflate handle. *)
Notation gistA := (IRealS.istate gptr).

(** The ASan inflate relation ([zri] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at the ASan instance, with [IS := IRealS.istate gptr]); zalloc /
    zfree hold the ASan image's zcalloc / zcfree. *)
Definition zriA (m : mem) (S : Z) (i : gistA) : Prop :=
  IRealS.ii_w i = None /\ ZMI.inflateStateCheck (IRealS.ii_x i) = false
  /\ IInstance.zriG bsegs ZA_ZCALLOC ZA_ZCFREE gaddr m S (IRealS.ii_s i).

(** The relation's memory part is GiEnd's light representation at the state block. *)
Lemma zriA_rep : forall m S i, zriA m S i -> gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr (IRealS.ii_s i)).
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
Lemma gA_zri_framed : forall W m m' S i, zriA m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IRealS.iblocks i)) ->
  zriA m' S i.
Proof.
  intros W m m' S i (Hw & Hc & Z) MU WM D1 D2. rewrite (iblocks_nowin i Hw) in D2.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_frame bsegs ZA_ZCALLOC ZA_ZCFREE gaddr W m m' S (IRealS.ii_s i) Z MU WM D1 D2).
Qed.

(** The keep law at the ASan image. *)
Lemma gA_zri_keep : zri_keep_law bsegs gaddr zriA IRealS.iblocks.
Proof.
  intros m m' S i (Hw & Hc & Z) K. rewrite (iblocks_nowin i Hw) in K.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_keep bsegs ZA_ZCALLOC ZA_ZCFREE gaddr m m' S (IRealS.ii_s i) Z K).
Qed.

(** inflateInit2(strm, 31)'s model state passes the check ([init31_check] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzM/MIsInvInst.v, restated here so this
    file stays off GzModels' cone). *)
Lemma zriA_init31_check : forall j, ZMI.inflateStateCheck (fst (IRealS.init31 j)) = false.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzZriB ()) [] "##4|p%1p'2g0000g000PS10O1g000ng001LS11g001lS12Q!s1$2LS13!s1&fS14g004WS15g0054S16g006jS17Q!s9$8RS18Q16Q17O2S19Q10Q11Q18Q!s2$O2S1:f0g0092S1;!s;%Q1;!sX%g009RS1<f1!t`$;4S1=O4g00<OS1>!s0$>>S1?g00@0S1@g00A_S1Ag00CPS1Bg00EAS1CQ!si+G2S1DO2Q!s'+S1EQ1=O3n010!s#$20000O3O3O1Q12O3i201bpB0120g00GP!u4$4Q1AQ1BQ!t%%0O1Q!s|3FO1S1GQ12g00GlS1Hf0O1O4Q!vY$Q12Q1GO3g00IT!s6'1!sB'4Q15!uv%!s/$!vQ+:f!v8%!vA0!tW02!tW6IQ1=O4Q1>O4Q!w#7J0S1JQ1@Q!x$$KV!wS$MFS1Kg00MdS1LO1O2i211s!u|$1Q!sU-NI!sU$P9S1MQ!sP%!sK%g00PWg00RGg00T;g00Ung00W^g00YN!si/[>f0Q1Mg00\nS1NQ!s%NLO1!s$B!t\,]Sg00_Dg00a8g00bhg00dXQ1I!vE&Og00fI!vY/Q1K!uI&O3!vt2g00h4S1PQ1DO1O2Q!s0-DO2O3O!x7%7g00idg00jBg00j_Q1OO1S1Q!sL%1g00lMg00n:Q1QQ!v_+g00nXg010Cg011lQ1Dg013\Q1DQ1=O2O2O2S1RO2Q1R!zs24g015MO4!s=01!{2-!{,'17!z-%2O2!z,$EO1f0O6i221HpB2122!zJ@?!x'$F!|F$!t+-eg017L!{w&O1Q!{Z&6!sr>g019!st%!|T&!sx2!sa5g01:m!s~$!sK+i231j!uQ$3o").
Qed.

(** inflateInit2's handle ([IRealS.gi_init2_of]'s result at block [p]) is related once memory holds the cells. *)
Lemma zriA_init31 : forall m S (p : gptr) j,
  gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr p) ->
  zriA m S (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None).
Proof.
  intros m S p j R. pose proof (zriA_init31_check j) as C.
  destruct (IRealS.init31 j) as [s z]. cbn [fst] in C.
  split; [reflexivity| split; [exact C| exact R]].
Qed.

(** inflateReset keeps the check ([i_reset_inv_inst] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzM/MIsInvInst.v, restated), the block and the window. *)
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
  gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m' S (gaddr (IRealS.ii_s i)) -> zriA m' S (IRealS.gi_reset_of i).
Proof.
  intros m m' S i (Hw & Hc & _) R. destruct (gi_reset_of_sw i) as [Es Ew].
  split; [rewrite Ew; exact Hw| split; [exact (zriA_reset_check i Hc)|]].
  rewrite Es. exact R.
Qed.
