(* SPDX-License-Identifier: MIT *)
(** * GzBInst.GzZriBReset — inflateReset's call contract [ireset_specA] at the light relation [zriA] on gzio's
      combined (both) image, zlib 1.4

    [ireset_specA_okA]: GzIB/IA_CallsReset's [ireset_specA] (1.4's gz_look calls inflateReset on its GZIP
    arm) at GzBInst/GzZriB's [zriA] and IRealS's [iblocks] / [i_tin] / [i_tout]. The B texts keep the A names. The
    model's reset is IRealS's ([GIRESET]).
    - The run is GzIB/IR14_ResetW.inflateReset_proofW14 (inflateReset from any mode and any field values, on the both
      image's code: one walk, no runtime call; the ASan image's version has a memset inside).
    - zriA's light cells (GzI/GiEnd's [gi_repG]: GzI/GiReset2's [ireset_post31] with ten unknown words, the 8-byte
      sane / back cell, [gi_privG] at the stream's tail) are read into the walk's cells and back by byte recasts
      (GzIB/IA_Init14S.ia14_cells_recast with its le8 split lemmas): the walk keeps the ten unknown words and writes
      the rest to the post-reset values [ireset_post31] already names.
    - The env and the caller's frame go through the call by [law_A_keep]; the caller's kept intervals by the run's
      [rt_pres_fp] (owned) and [law_frame_above] (above sp): argument, word for word.
    - The stream apart from the state block is ireset_specA's premise. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
(* the walk files first: a later Require wins a partly qualified name *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require IA_Init14S IR14_WW IR14_ResetW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zh_kit Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require Import GiEnd GiReset2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzZriB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzZriBReset () := KReplay.lz_vm "##>TI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!se$5stdpp9bitvector;definitions2bv00K!tP+7Numbers7BinNums1N02!sD=8positive!sKI3!u`<6option00I!tX=Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cells!szfGzI8GiReset2=ireset_post31!t'e4GzIB:IA_Init14SAia14!u0%_recast!t2j7IR14_WW:!t/$scalWC!yP@7Z_to_bv!yS>Z!y-I1!si@!sDA3C56Stdlib6ZArith6BinInt1Z3addK!z/15Logic3and01I!sA74True!zD/!s]30K!s]=1!z]i5Cells8!xQ%wfK!~|A2I!tCn4cell00K!syt1!syu2!v7B1C!wp78eq_ind_rC!sd;3app!x7i3Mem3le4!yd82eq!#4~j!t6&8!ug86!ug%K!tR;1C4!|N&5Lists4List9app_assoc!#4ot=ia14_le8_zero!t-u>!t-+flags!u7~_mode!~Ro;!~R%bytes".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).


Lemma rb_outside_of_disjoint : forall W a n x, disjoint_from W a n -> a <= x < a + n -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros a n x D Hx; [exact I|].
  cbn [disjoint_from outside] in *. destruct D as [D1 D2]. split; [lia| exact (IH a n x D2 Hx)].
Qed.

(** ** the model: IRealS's reset zeroes both totals once the state passes inflateStateCheck *)
Lemma rb_reset_totals : forall i : gistA, ZMI.inflateStateCheck (IRealS.ii_x i) = false ->
  IRealS.i_tin (IRealS.gi_reset_of i) = 0 /\ IRealS.i_tout (IRealS.gi_reset_of i) = 0.
Proof.
  intros [x z s w] H. cbn [IRealS.ii_x] in H.
  unfold IRealS.gi_reset_of, IRealS.i_tin, IRealS.i_tout. cbn [IRealS.ii_x IRealS.ii_z].
  unfold ZMI.inflateReset. rewrite H. unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact H) end.
  cbv zeta. destruct (negb _); cbn; split; reflexivity.
Qed.

(** ** the light cells and the walk's cells: equal bytes *)
Lemma rb_post31_scalW : forall segs (m : mem) S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells segs m A (ireset_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells segs m A (IR14_WW.ia14_scalW (wz S) 16180 (wz 0) 6 6 (wz 0) (wz (-1)) (wz 32768) (wz 0) v32 (wz 0) (wz 0)
                       15 15 (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) v92 v96 v100
                       (wz (A + 1384)) (wz (A + 1384)) v120 v124 v128 v132 v136 v140 (wz (A + 1384))).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzZriBReset ()) [] "##xDp%1p%2p'2g0000S10g000PO1g001OS11g0022S12g002PS13Q!s%1g0035S14O1O1O1S15!s/'6O1S17O1S18g003ZQ11Q12Q!sG%S19O1pB1000g004<S1:Q1:Q18!s%>g004Zf=f<f:g005nS1;f;f:f9f8f7f6f5f4f3f2f1f0O<O4g007Kf>f=f;Q1;f<!sR9O<S1<g008og00:IS1=Q17f<O2S1>g00:oS1?!u_+;MS1@!s4$@Q!s/&!s2+!s%+!v$+A!s,%B!s6%!s$/S1CQ!t7$g00<2O2S1DQ!t5&!sg/EQ1EQ1D!sQ,P!sC%2S1F!s;%!s\'!s%;6!tJ5!sf%GQ1Df:!t'$!tI%AO1S1HQ1H!s:'!s%0!vV%!tW,nS1If;!tL1!v72!s+%4!tO81S1JO!un$KQ1K!wU/Q1KOQS1Lf0g00=KS1Mg00=fS1Ng00>BS1OQ1NQ!s+~!s+~!s+$NO2S1PO2S1QO2S1RO2S1SO2S1TO2S1UO2S1VO2S1WO2S1XO2S1YO2S1ZO2S1[O2S1\O2S1]O2S1^O2S1_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2S1lO2S1mO2S1nO2g00>]S1oQ1M!t|$nQ!s2,m!s2-l!s2-k!s2-j!s2-i!s2-h!s2-g!s2-f!s2-e!s2-d!s2-c!s2-b!s2-a!s2-`!s2-_!s2-^!s2-]!s2-\!s2-[!s2-Z!s2-Y!s2-X!s2-W!s2-V!s2-U!s2-T!s2-S!s2-R!s2-Q!s2-P!s2-N!s2$oO4!s$cg00?9S1pg00@NS1qg00@nS1rg00BAS1sQ1>O1S1tQ1qQ!s<$CTS1u!#3_&CO2S1vO1!sD%Q1uQ1DO1S1w!s7-!sP%EO2S1xO1S1y!sB'!s/+!sT/F!ss0GO1S1z!sN4sf:!sM,s!tB&{!s7'{!tK4HO2S1|O1S1}!sB'}!s{4!s/>!t%5!u%,f9!u$-f8!s3/7!ts0KO1S1~!s7'!s/+uf6!sZ/5!s3/4!s3/3!s3/2!s3/1!s3,~g00DgS20Q1rO1O3!s$CS2!sKDS22O1eQ1pQ1LO1eg00EGS23Q10Q19O1S24g00EeS25Q19g00FBS26Q1vO1S27Q26!we%28O3S29Q!sT$GPS2:Q24Q!sZ'GjS2;!wt%f=O2O1S2<!sC%Q27!s/'8!s/'6Q!y`$2=!s7'=!sI7FO1S2>!s7-GO1S2?!sQ4;f;O1!s3+!t|&@!s7'@!sg-|O1S2A!s7'A!sp4!s/>!sv5!ty,!{3$!s3+9!s3/8!th0!{3%If<Q!#;`$O1S2B!sF'!s/+6!z6$!s3+6!s3/5!s3/4!s3/3!s3/2!s3,BQ2!xV'C!y:?D!s1,E!sN=!sI'F!t,'!xT&f0!s7'!xB5;!#@TH!s%h@!s%pB!#@f8!s$~!s$%2S2!{R$H!va'!{[B!z[5!{K5@Q!xF5S2I!s5/i201lpB0120Q23!~=+!tD$>O3S2J!s:$!~W%!xp3Q29!xq;f0Q!t71!t2:8O3S2K!t2-!t/2!#3O4!#3G=!#3?'!vZ@!zv'!z~,!~}W!sl/!|V-LO3!s$A!sm'!vaEQ2J!s/'!uFbf0Q!tgA!wc%g00I8S2M!wh1!s/2K!t3;!vSG!se-K!sA4!#6E<!#5t/;!#=+$2N!s7'!s/+!#66c6f1!s3,NQ!#6;@OO3S2PO3S2Q!s?1RO3S2SO!xZ$!{=~!{=,f0!tp9T!tE4!z&d!x/7!xw5!xJ5!xn8D!u,7!u;3U!#3A+!zW;RO!w2~!w22!tN5!wD%S2V!u69WQ!u9GP!u9~!u9E!s/=!~CA!ui$S2X!up7!s$/!sY'!zF~!zF;V!tf?!w\COO!uV$Y!w_~!w_y!wXDO!w\~!w\F!tn@!w\7!w-G!tr@:!#4pk!s//Y!u&'S2ZO3S2[!s2%\O3S2]O3S2^!sE'_O3S2`!s2%aO!~K~!~K|!s/Y!#82E!s$1S2b!se'<!#6Y$!}\@>Q2_O!vm1!sf,!s/'!vp?!#<'0!~pC]!t:5T!s\E\!s\5W!s\EZ!v,%c!uQ\!sA4!yCy!#?e8!s$1!#E7+T!ud-;Q1>!tD,!uAm:!{^]c!uBD2Q2[g00InS2d!sn'!wt$4O6Q2]Q!s<0\!s<%^!s<1]!s<%`!s<-!{-$!s<$!tY%9Q2aO3!sG'7!sJ$a!sG%P!ss1O!s<%Q!s<1P!s<%S!s<1R!t1/KQ2S!t1,!sG%S!sG%@g00JLO6Q2Hg00KlO6!ws$vO1g00MMO6!zO%g00NmS2eQ22O1Q2e!#]g&t!#_$,!#bG,!#a{4sQ2G!sF,!#ajA!#`_4!#aO4{Q!#^Z?1O3e!|Z'eQ1L!u+&<!s?$O8i211H!zi$1i224v140!s4$2i234v136!s4$3i244v132!s4$4i254v128!s4$5i264v124!s4$6i274v12!sl%7i284v10!s4%8i293v9!sy%9i2:3v9!sx%:i2;3v!t,&;i2<1A!s1$<i2=1S!s1$=i2>1m!s1$>i2?4segs!s4$?o").
Qed.

Lemma rb_scalW_post31 : forall segs (m : mem) S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells segs m A (IR14_WW.ia14_scalW (wz S) 16180 (wz 0) 6 6 (wz 0) (wz (-1)) (wz 32768) (wz 0) v32 (wz 0) (wz 0)
                       15 15 (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) v92 v96 v100
                       (wz (A + 1384)) (wz (A + 1384)) v120 v124 v128 v132 v136 v140 (wz (A + 1384))) ->
  rw_cells segs m A (ireset_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros segs m S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H.
  eapply IA_Init14S.ia14_cells_recast; [exact H| |].
  - unfold ireset_post31. cbn [cells_wf cell_wf]. repeat split.
  - unfold ireset_post31, IR14_WW.ia14_scalW. cbn [cells_bytes cbytes].
    rewrite IA_Init14S.ia14_le8_mode, IA_Init14S.ia14_le8_flags, IA_Init14S.ia14_le8_zero. rewrite <- !app_assoc.
    reflexivity.
Qed.

Lemma rb_tail_split : forall segs (m : mem) A vwas padT,
  rw_cells segs m (A + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT] ->
  rw_cells segs m (A + 7160) (IA_Init14S.ia_tail14 (wz 1) (wz (-1)) vwas padT).
Proof.
  intros segs m A vwas padT H. pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W.
  eapply IA_Init14S.ia14_cells_recast; [exact H| unfold IA_Init14S.ia_tail14; cbn [cells_wf cell_wf]; tauto|].
  unfold IA_Init14S.ia_tail14. cbn [cells_bytes cbytes]. rewrite IA_Init14S.ia14_le8_sane. rewrite <- !app_assoc.
  reflexivity.
Qed.

(** the stream: its head and GiEnd's private cells, as the walk's [ir14_strm2W] (msg NULL; data_type, adler and
    reserved as one 24-byte piece) *)
Lemma rb_strm_in : forall (m : mem) S ni ai ti no ao to p1 p2 A jdt jrs,
  rw_cells bsegs m S (zs_head ni ai ti no ao to p1 p2) ->
  rw_cells bsegs m (S + 48) (gi_privG ZA_ZCALLOC ZA_ZCFREE A jdt jrs) ->
  rw_cells bsegs m S (IR14_WW.ir14_strm2W ni ai ti no ao to p1 p2 0 A (jdt ++ le8 (wz 0) ++ jrs)).
Proof.
  intros m S ni ai ti no ao to p1 p2 A jdt jrs ZH ZQ.
  assert (CC : rw_cells bsegs m S (zs_head ni ai ti no ao to p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A jdt jrs)).
  { apply (Zh_kit.rw_cells_app m S). split; [exact ZH|]. cbn [cells_size csize Nat.add zs_head]. exact ZQ. }
  pose proof CC as [[W _] _].
  eapply IA_Init14S.ia14_cells_recast; [exact CC| |].
  - unfold zs_head, gi_privG in W. unfold IR14_WW.ir14_strm2W, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zlib_iface.zs_pub.
    cbn [cells_wf cell_wf app] in W |- *.
    assert (L8 : length (le8 (wz 0)) = 8%nat) by (vm_compute; reflexivity).
    rewrite !length_app, L8. intuition lia.
  - unfold IR14_WW.ir14_strm2W, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zlib_iface.zs_pub, zs_head, gi_privG.
    cbn [cells_bytes cbytes app]. rewrite <- !app_assoc.
    reflexivity.
Qed.

Section ResetB.
Context {DS Cl : Type}.
Variable gops : gz_ops (@M GSt) gptr DS gistA.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
(** the model's reset is IRealS's (GzInst/GzModelsRS.gr_i_reset) *)
Hypothesis GIRESET : forall i, gi_reset gops i = IRealS.gi_reset_of i.
Variable env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> GSt -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable reset_stack : Z.
(** inflateReset's 144-byte frame with the runtime's budget *)
Hypothesis STK_RESET : 144 + RT_STACK <= reset_stack.
Hypothesis Hlaws : env_laws bsegs gaddr env frame client.
Hypothesis HlawA : law_A_keep gaddr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O).

(** an owned stream lies in one owned block *)
Lemma rb_owned_chunk : forall O S, owned_in gaddr O [(S, S + 112)] ->
  exists pS nS, In (pS, nS) O /\ gaddr pS <= S /\ S + 112 <= gaddr pS + nS.
Proof.
  intros O S OW. unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  cbn [fst snd] in H1, H2. unfold fp_of in Hin. apply in_map_iff in Hin as ([p n] & E & Hpn). cbn [fst snd] in E.
  injection E as <- <-. exists p, n. split; [exact Hpn|]. lia.
Qed.

Lemma rb_outside_owned : forall O W x, owned_in gaddr O W -> outside (fp_of gaddr O) x -> outside W x.
Proof.
  intros O W. induction W as [|[a b] W IH]; intros x OW Ho; [exact I|].
  apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) OW]. cbn [fst snd] in H1, H2.
  split; [| exact (IH x OW Ho)].
  pose proof (GzCall.outside_mem _ _ _ x Hin Ho). lia.
Qed.

(** the caller's kept intervals across a run that keeps every client byte outside [Wr] *)
Lemma rb_keeps : forall (Σ : rts RT) O (sp : word) Kx Wr m m' c s,
  kx_off gaddr O sp Kx -> Forall (fun pn => In (gaddr (fst pn), snd pn) (rt_live RT Σ)) O -> disj_all Wr Kx ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) Wr m m' -> frame c s s m m' sp [] ->
  keeps bsegs Kx m m'.
Proof using Hlaws.
  intros Σ O sp Kx Wr m m' c s HK HL DJ PR FR x Hx.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  destruct (GzCall.not_outside_in _ _ Hx) as (a & b & Hin & Hab).
  unfold kx_off in HK. unfold disj_all in DJ. rewrite Forall_forall in HK, DJ.
  pose proof (DJ _ Hin) as Dab. cbn [fst snd] in Dab.
  assert (E : m' x = m x).
  { destruct (HK _ Hin) as [OW|H]; cbn [fst snd] in *.
    - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
      cbn [fst snd] in H1, H2. unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p k] & Epk & Hpk).
      cbn [fst snd] in Epk. injection Epk as <- <-. rewrite Forall_forall in HL. pose proof (HL _ Hpk) as Hl.
      cbn [fst snd] in Hl. apply PR.
      + right; right; left. exists (gaddr p), k. split; [exact Hl| lia].
      + exact (rb_outside_of_disjoint Wr a (b - a) (bv_unsigned x) Dab ltac:(lia)).
    - apply (Labove c s s m m' sp [] x FR); [lia| exact I]. }
  split; [exact E|]. unfold wview. rewrite E. exact (fun H => H).
Qed.

Theorem ireset_specA_okA :
  ireset_specA gops reset_stack gaddr zriA (@IRealS.i_tin gptr) (@IRealS.i_tout gptr) IRealS.iblocks env frame
    cl_live cl_frames RT nstep.
Proof using All.
  unfold ireset_specA, call_contract_A.
  intros O S ni ai no ao i p1 p2 Kx DJ OWS SEPI SPOS S8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf.
  intros Henv (ZH & ZRA & -> & KO) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  rewrite gret_mret, GIRESET.
  pose proof Hlaws as (Lmi & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LOR & SPT & SPA).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  unfold ZSTREAM_SIZE in DJ, OWS, SEPI.
  pose proof ZRA as ZRA0.
  pose proof (zriA_iblocks _ _ _ ZRA) as EIB.
  destruct ZRA as (ZW & ZC & ZR).
  set (si := IRealS.ii_s i) in *.
  set (A := gaddr si) in *.
  rewrite EIB in *.
  unfold IInstance.zriG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  (* the stream's block and the state block are live; their places *)
  destruct (rb_owned_chunk (O ++ [(si, 7176)]) S OWS) as (pS & nS & HpS & G1 & G2).
  assert (ING : In (gaddr pS, nS) (rt_live RT Σ)) by (rewrite Forall_forall in Hlive; exact (Hlive (pS, nS) HpS)).
  assert (INA : In (A, 7176) (rt_live RT Σ)).
  { rewrite Forall_forall in Hlive. apply (Hlive (si, 7176)). apply in_or_app. right. left. reflexivity. }
  pose proof (af_live_range RT AF Σ m (gaddr pS) nS HART ING) as (Sg0 & SgR & SgI).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. unfold fp_of in HAL. rewrite map_app in HAL. apply Forall_app in HAL.
  destruct HAL as [_ HALi]. cbn [map fst snd] in HALi. pose proof (Forall_inv HALi) as A8. cbn [fst] in A8.
  cbn [fp_of map fst snd] in SEPI. pose proof (Forall_inv SEPI) as SA0. cbn [fst snd] in SA0.
  assert (SEG : S + 112 <= 0x10000 \/ ZA_SEGTOP <= S).
  { unfold SEGTOP_A, ZA_SEGTOP in *. lia. }
  (* the walk's cells *)
  pose proof (rb_post31_scalW bsegs m S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 GA) as RC.
  pose proof (rb_tail_split bsegs m A vwas padT GT) as RTl.
  pose proof (rb_strm_in m S ni ai (IRealS.i_tin i) no ao (IRealS.i_tout i) p1 p2 A jdt jrs ZH ZQ) as ST.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp.
  pose proof (IR14_ResetW.inflateReset_proofW14 RT AF) as WP0. unfold IR14_ResetW.inflateReset_cpsW14 in WP0.
  specialize (WP0 Σ (pin PMc mo0) ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 F fc m S A (gaddr pS) nS 16180 0 ni ai (IRealS.i_tin i) no ao (IRealS.i_tout i) p1 p2
                (jdt ++ le8 (wz 0) ++ jrs) padT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo
                (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) eq_refl Htp ST RC RTl ltac:(lia) INA ING A8
                G1 G2 S8 SEG SA0 HART MI ST0 LOW ltac:(lia) SPT SPA).
  eapply implMA_ret_cps; [eapply cps_conseq; [exact WP0| | intros c' H; exact H]|].
  { intros c0 E. subst c0. exact HAp. }
  intros c' H. destruct (asta_unpin RT Σ PMc mo0 _ c' H) as [HA' Ho'].
  split; [exact Ho'|].
  exists Σ. split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity|
    split; [lia| exact (live_keep_refl gaddr _ _)]]]]]].
  apply (asta_true RT Σ PMc) in HA'.
  apply (asta_mono RT Σ (fun _ => True) _ _ c' HA').
  intros ms (m' & RS & AFT & WMm & PRES & (jdt' & jrs' & ST') & GA' & TL' & AGm).
  destruct RS as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & F' & ->).
  pose proof AFT as (ART' & MI' & STK').
  (* the env and the caller's frame *)
  assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                  aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                  outside (fp_of gaddr (O ++ [(si, 7176)])) (bv_unsigned a) -> m' a = m a).
  { intros a Hc _ Hout. apply PRES; [exact Hc|].
    pose proof (rb_outside_owned _ _ _ OWS Hout) as H1. cbn [outside] in H1.
    assert (HinA : In (A, A + 7176) (fp_of gaddr (O ++ [(si, 7176)]))).
    { unfold fp_of. rewrite map_app. apply in_or_app. right. cbn [map fst snd]. left. reflexivity. }
    pose proof (GzCall.outside_mem _ _ _ _ HinA Hout) as H2.
    cbn [outside]. split; [tauto| split; [exact H2| exact I]]. }
  destruct (HlawA Σ Σ c s m (O ++ [(si, 7176)]) sp tp lo s m m' (O ++ [(si, 7176)]) sp Henv HART (Z.le_refl _) Henv HART
              AGR WMm MI' STK') as [Henv' Fr'].
  assert (KP : keeps bsegs Kx m m').
  { apply (rb_keeps Σ (O ++ [(si, 7176)]) sp Kx [(S, S + 112); (A, A + 7176)] m m' c s KO Hlive); [| exact PRES| exact Fr'].
    unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H1 H2]. split; [exact H1|].
    cbn [fp_of map fst snd disjoint_from] in H2. split; [exact (proj1 H2)| exact I]. }
  (* the model's reset and the light cells after it *)
  destruct (gi_reset_of_sw i) as (Es & Ew).
  destruct (rb_reset_totals i ZC) as (Ti & To).
  pose proof (rb_scalW_post31 bsegs m' S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 GA') as GA2.
  pose proof (IA_Init14S.ia14_tail_recast bsegs m' A vwas padT TL') as GT2.
  apply Zh_kit.rw_cells_app in ST' as [PUB' PRIV'].
  cbn [cells_size csize Nat.add OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zlib_iface.zs_pub] in PRIV'.
  split.
  - unfold gz_post. do 18 eexists.
    split; [reflexivity|]. split; [exact Hfc|].
    split; [exact (conj Henv' (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
    split; [exact Fr'|]. split; [exact KP|].
    split; [apply bv_eq; vm_compute; reflexivity|].
    split.
    { rewrite (iblocks_nowin (IRealS.gi_reset_of i)) by (rewrite Ew; exact ZW). rewrite Es. reflexivity. }
    split.
    { exists p1, p2. rewrite Ti, To. exact PUB'. }
    apply (zriA_reset m m' S i ZRA0). fold si A.
    split.
    + exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split; [exact GA2| exact GT2].
    + exists jdt', jrs'. exact PRIV'.
  - exact AFT.
Qed.

End ResetB.
