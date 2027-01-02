(* SPDX-License-Identifier: MIT *)
(** * GzBW.KitBW — the caller buffers [Bs] across a frame push

    A walk that passes its own caller buffers on to a callee ([call_contract_A]'s [Bs], kit ) must
    show them accessible at the callee's entry, after its own frame stores.  Their shadow bytes lie below
    [0x10007fff8000] ([rng_top]: every [rng_class] range ends at or below [USTACK_TOP]); a frame lies in the stack
    window, above [0x7fff80000000 - STACK_WIN] ([af_sp0_win]); so the frame stores keep them ([bs_push]).
    Also the stream relations' frame form from the instance's keep laws ([zrd_frame_of_keep], [zri_frame_of_keep]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Mem Frame ImageA ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB ArtKeep.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_KitBW () := KReplay.lz_vm "##aaI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDefs4gzst00C!syg;GzContracts5gz_okI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!uun6x_have!syo3g_x!uS>t!sB<3pow!up@2!sD=8positive!sKI3!sKG!w/snex!us>mul!t>pg_size!t>=opp!{[t7POS_MAX!u?o5x_pos!tyt6in_int!w9rmod!|Zp4g_fd!trrwa!umq8g_direc!s{p5g_how!sxo7g_star!ttseof!wfrpast!uorleve!#3do:g_strategy!tyrrese!}Lsskip!#<x72eq00I!#9i>0!tYsee!#>S29Datatypes4bool!#>X=3eqb!z}srr!sxps_ain!vRstrm!syps_nou!y{qs_aoutC!#Cu7no!~-qGZ_READ!szo4zle!w}qb_data!trpg_!yqj5GzRel8out_li!#F{p5g_out!~@,5Lists7ListDef6Forall00C!~a;3snd!~~=li!#Krk!#9f-th!#7kqag!~dr8set_seek!s{ukip!#P^n3gzx!#9J-!x13prod00!t@o5gzbuf!tB>6option!tDq6gzstrm00K!~Apzst01!#6E77and_indK!#SY;1!#<#;>pow_pos_nonneg!#>J74True!#<k=:pow!sf&K!#?2:1!wJ<:comparison!t2>7!sL%eK!~`A1I4!sg&9micromega:ZM!s1';!s|%!wR$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKi!#5N>uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#VG-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!{i4!#Do21!sxA=!sx0C!xo<4f!||$!u|G5!vnE7!#Zx=N02!#7~n:!#7~&14".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section KitAW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** Every [rng_class] range is positive and ends at or below [USTACK_TOP]. *)
Lemma rng_top : forall Σ (m : mem) B n, ART RT Σ m -> rng_class RT Σ B n -> 0 < B /\ B + n <= USTACK_TOP.
Proof.
  intros Σ m B n HART [(p & k & Hin & H1 & H2) | [(f & k & Hin & H1 & H2) | [(H1 & H2) | (H1 & H2)]]];
    pose proof (af_sp0_range RT AF Σ m HART) as S0; unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  - pose proof (af_live_range RT AF Σ m p k HART Hin) as (P0 & P1 & _). unfold STACK_WIN in P1. lia.
  - pose proof (af_frames_range RT AF Σ m f k HART Hin) as (P0 & P1 & _). unfold STACK_WIN in P1. lia.
  - lia.
  - lia.
Qed.

(** A store in the stack window keeps an accessible range's shadow bytes. *)
Lemma acc_push : forall Σ (m m' : mem) B n L H, ART RT Σ m -> acc bsegs m B n -> munch [(L, H)] m m' ->
  0 <= B -> B + n <= USTACK_TOP -> rt_sp0 RT Σ - STACK_WIN <= L -> acc bsegs m' B n.
Proof.
  intros Σ m m' B n L H HART Hacc MU HB Hn HL i Hi. destruct (Hacc i Hi) as (b & Hb & Hok). exists b.
  split; [| exact Hok].
  eapply bytes_at_transport; [exact Hb| exact MU|]. cbn [disjoint_from length Z.of_nat]. split; [| exact I]. left.
  pose proof (af_sp0_win RT AF Σ m HART) as W.
  assert (D : (B + i) / 8 <= USTACK_TOP / 8) by (apply Z.div_le_mono; lia).
  unfold shad, SHB, USTACK_TOP, STACK_WIN in *. lia.
Qed.

(** A walk's caller buffers, from its entry to a callee's after its frame stores. *)
Lemma bs_push : forall Σ (m m' : mem) L H (Bs : list (Z * Z)), ART RT Σ m -> munch [(L, H)] m m' ->
  rt_sp0 RT Σ - STACK_WIN <= L ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m' B n /\ rng_class RT Σ B n) Bs.
Proof.
  intros Σ m m' L H Bs HART MU HL HB. refine (Forall_impl _ _ HB). intros [B n] Hb Hn.
  destruct (Hb Hn) as [Hacc Hrng]. split; [| exact Hrng].
  destruct (rng_top Σ m B n HART Hrng) as [H0 Htop].
  exact (acc_push Σ m m' B n L H HART Hacc MU ltac:(lia) Htop HL).
Qed.

(** A caller buffer at or above a frame's sp is on the stack ([rng_class]'s stack branch: the heap, the fake frames
    and the static ranges all lie below the stack window), so after any call that keeps [rt_sp0] and [rt_vsh] it is
    still accessible ([ArtKeep.art_acc_stack_keep]: below the ceiling by [af_acc_stack], above it the client's VLA
    shadow is the same) and of the same class. *)
Lemma bs_stack_after : forall Σ Σ' (m m' : mem) (sp : Z) (Bs : list (Z * Z)), ART RT Σ m -> ART RT Σ' m' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ - STACK_WIN <= sp ->
  Forall (fun '(B, _) => sp <= B) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) Bs ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m' B n /\ rng_class RT Σ' B n) Bs.
Proof.
  intros Σ Σ' m m' sp Bs HART HART' Esp0 Evsh Hsp Hab HB.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  rewrite Forall_forall in Hab, HB |- *. intros [B n] Hin Hn.
  specialize (Hab (B, n) Hin). specialize (HB (B, n) Hin). cbv beta iota in Hab, HB.
  destruct (HB Hn) as [Hacc Hrng].
  assert (Hst : rt_sp0 RT Σ - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - apply (art_acc_stack_keep RT AF Σ Σ' m m' B n HART HART' Evsh Esp0); [lia| lia| exact Hacc].
  - right. right. left. rewrite Esp0. exact Hst.
Qed.

(** The same for a prefix of one such buffer (gzputs hands gz_write its string without the NUL). *)
Lemma bs_stack_sub : forall Σ Σ' (m m' : mem) (sp B n n' : Z), ART RT Σ m -> ART RT Σ' m' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ - STACK_WIN <= sp -> sp <= B -> 0 < n ->
  0 <= n' <= n -> acc bsegs m B n -> rng_class RT Σ B n -> acc bsegs m' B n' /\ rng_class RT Σ' B n'.
Proof.
  intros Σ Σ' m m' sp B n n' HART HART' Esp0 Evsh Hsp HB Hn Hn' Hacc Hrng.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  assert (Hst : rt_sp0 RT Σ - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - pose proof (art_acc_stack_keep RT AF Σ Σ' m m' B n HART HART' Evsh Esp0 ltac:(lia) ltac:(lia) Hacc) as Hacc'.
    intros i Hi. apply Hacc'. lia.
  - right. right. left. rewrite Esp0. lia.
Qed.

(** Stores inside a live chunk and in the stack from [f] up keep [ART] (GzBS/GzWalkAS's [art_live_store], with a frame). *)
Lemma art_live_frame_store : forall Σ (m m' : mem) p n a b f h, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p <= a ->
  b <= p + n -> rt_sp0 RT Σ - STACK_WIN <= f -> h <= USTACK_TOP -> munch [(a, b); (f, h)] m m' -> wmono bsegs m m' ->
  ART RT Σ m'.
Proof.
  intros Σ m m' p n a b f h H Hin Ha Hb Hf Hh MU WM.
  apply (af_frame RT AF Σ m m' f H Hf); [| exact WM].
  intros x Hx. apply MU. cbn [outside]. split; [| split; [| exact I]].
  - intros Hab. apply Hx. right; right; left. exists p, n. split; [exact Hin| lia].
  - intros Hab. apply Hx. left. lia.
Qed.

End KitAW.

(** A pure callee ([mret] of its result, a [call_contract_A] whose act is [mret a]): the walk goes on from its post
    at that result and the same model state. *)
Section PureA.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Lemma implMA_pure_seq : forall {A B : Type} (a : A) (s : St) (Q0 : A -> St -> config -> Prop) (act : @M St B)
    (Q : B -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF (mret a) s Q0 c ->
  (forall c', Q0 a s c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros A B a s Q0 act Q c H Hk.
  assert (Hu : unr_free node nstep (mret a s) (cfg_model c) /\ prog_free node nstep (mret a s) (cfg_model c)).
  { split; [intros tr mo' Hp; cbn in Hp; decompose [and] Hp; discriminate| exact I]. }
  specialize (H Hu).
  eapply implMA_cps with (P' := fun c' => Q0 a s c' /\ obsF (cfg_model c) (cfg_model c')).
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac ].
  - eapply cps_conseq; [exact H | intros c0 E; exact E |].
    intros c' (a' & s' & mo1 & Hp & Ho & Hq). cbn in Hp. decompose [and] Hp.
    repeat match goal with E : Exc.Ok _ = Exc.Ok _ |- _ => inversion E; clear E end.
    subst. split; [exact Hq| exact Ho].
  - intros c' (Hq & Ho). split; [exact Ho| exact (Hk c' Hq)].
Qed.

End PureA.

(** A [call_contract_A] with a weaker result (GzContracts' [call_contract_mono]). *)
Section CCMono.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.


End CCMono.

(** The stream relations' frame form (GzBS/GzWalkAS's [head_storeA] takes it), from the instance's keep laws. *)
Section ZFrame.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Lemma zrd_frame_of_keep : zrd_keep_law bsegs addr zrd dblocks ->
  forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Proof.
  intros Hk b W m m' S d H MU WM D1 D2. apply (Hk b m m' S d H).
  apply (disj_all_keeps bsegs W _ m m' MU WM). unfold disj_all. constructor; [| exact D2].
  cbn [fst snd]. replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

Lemma zri_frame_of_keep : zri_keep_law bsegs addr zri iblocks ->
  forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Proof.
  intros Hk W m m' S i H MU WM D1 D2. apply (Hk m m' S i H).
  apply (disj_all_keeps bsegs W _ m m' MU WM). unfold disj_all. constructor; [| exact D2].
  cbn [fst snd]. replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

End ZFrame.

(** A writing handle with the API invariant is [api_ok] again from what an internal call gives back
    ([api_of_w] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v). *)
Lemma api_of_wA : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_ok (Some g).
Proof.
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg|]. split; [exact Hout| split; [exact Hflat | exact Hsw]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

(** The fields' C ranges survive clearing [seek].  1.4: gz_ok holds the ghost
    seek to [skip <> 0] (set_skip14), so 1.3.1's text (any handle) is false; a handle whose skip is 0 keeps it, and
    clearing the skip itself ([gz_ok_skip0A], 1.4's gz_zero) keeps gz_ok. *)
Lemma gz_ok_seek0A : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> g_skip g = 0 -> gz_ok (set_seek 0 g).
Proof.
  intros ptr DS IS g H Hs. unfold gz_ok in *. destruct g; cbn in *. subst. cbn in *. unfold in_int in *. intuition lia.
Qed.

Lemma gz_ok_skip0A : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> gz_ok (set_skip14 0 g).
Proof. ltac2:(KReplay.run1z (kr_t_KitBW ()) [] "#0xLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p200p201p202g0000S10f2f1f0O3g001CS11f3!s8&4Q10f4f3f2g002ZS12Q12g0035S13g003QS14g003oS15g005BS16f5!sY$0O4S17O1S18O2g006RS19Q18g006nS1:g007KS1;g007iS1<g008NS1=O1O1S1>Q!s@$93S1?Q!s%,!sD$!sH%@O1S1AO2S1BO2O2Q!tj$Q13Q!t`$9XS1CQ!tN%DO!s>%Dg00:kS1EQ1>g00;HS1F!t{/GO2S1H!ss0g00<[S1Ig00=8S1JO1g00>QS1K!t&&L!t&&LQ1J!s`&g00?cS1Mg00A;S1N!t1/OO1!t#$Mg00BNS1P!sC,!s@&!u9&Q1GO2Q19Q1GQ!uW4;Q1<!s%'!v0&S1QO1S1Rg00C_S1S!tC/T!tr&T!s`1!s%5?Q!vt%U!w+'!s$/S1V!tU+Mg00E2S1W!u54Mg00FGS1X!uO;g00GYS1Y!to/Z!ua&ZQ1:Q!xi$Q1UO1S1[O2S1\!tE0HmS1]!tE8J?S1^!s@8KRS1_!s@8LfS1`!s@8N=S1a!u;>OQS1b!u;/c!u;&cQ!u$+g00PdS1dg00Q>S1eg00Q\S1f!s],g00RoS1gQ!sC$SOS1h!sh$4O2!xs$;!xO$n010!s#$20000O3!ts+SlS1i!ts>U>S1jf4f3g00VPS1k!u#/lO3S1m!u+&m!wA-!x{%Q!xc%nO1S1oO2S1p!|u6WcS1qf4f3Q!su%r!z%&rQ!|W1!sX,Y6S1s!sX-t!tO&tQ!t/%g00ZIS1uQ1dQ1eQ1Og00ZbS1vO3O1!sl$sf5f4Q1kf!#3p$1O4O3Q!~3$Q1F!s;,S1wO2O2pB1000!tX&!s|+GQ14!sw%d!wA%\6S1x!s1%]GS1yf6g00^ZS1z!t5-!uG$EQ!wu$Q1hQ1N!sC,Q1vO2S1{!wz'Q1>!w}1Q!t^$3!t^%!y3%_kS1|!wY,!tk'x!s+$!tQ%a?S1}!tQ<{!wy'!y;4!t<6bQS1~!s]$e!v'$9Q14f!v8$9f0!~y1n!~U+2O2i201cpB0120S20g00c2S21f5g00cOS22Q1eO1g00coS23!zK-3S24!zj&9!uK&2!{>$oO!z}&eBS25!z}/O2!s$S!yt/Q15Q16!vK%g00fVS2!s4&!wy-4!|kAS27g00gkS28!sa'4f1O5O5S29O4S2:O1S2;!zs%2;!#7B44Q1CQ!sL%<!{s%2<!z\2Q!sp%=O2S2>!se2IQ1JO1Q1K!sj&?!sj&?!#9V+Q1M!z8+!sq&@!#4g&Q1P!s?-!#9I12=!u,&=!u,5RQ1S!sy0A!tG&AQ!#8F-Q1W!t-5MQ1X!tD=1Y!s~0B!tR&BQ!#8#-Q1]!s~8^!s<8_!s<8`!s<8a!th>b!th0C!th&C!th/!}H%f!sO-!yb,2C!#7OHQ1i!tS>j!y|%k!tZ0DO3S2E!t_&EQ!#6z4Q1q!sU%!sP$F!ws&FQ!yg1!sS+s!sS-!#??%2G!s}+!#5m&2@Q!#6f/6f5Q1kf7!s/$26!s/'7Q28!s2&14f2!|'%H!#7,0!sQ&HO4S2IO!#7-:2=!#7-/!#5Q+7Q1z!sj-O!#6x5!sD,!#6y$2J!#6y<!tQ$!#5c+Q1|!x?0!tJ4}!tJ<2J!#6q<!t44~!sX$0Q21f6Q!#6#%Q23!x{/3S2K!#5{2KO!#5{'Q25!yQ0O2!s$Si211HpB1121f1fLg00i@!#8S$g00jRS2LfP!tj'O2!s@+k2S2MfSO1Q2MfTO1!s?%!s%Dg00lFQ2Lfb!sz,O1g00lhfbfa!{&35Q16fdfcfbg00n=S2N!s4%fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f!z<&f4!#Ko'KS2OO4S2PO1S2Q!{G&Q!#7D:!sL$R!|B&R!zs,!tJ$Q!sp%SO2S2TO!#7D;!sj$U!sj&U!#7D3!sq/V!#7D-!s?,!#7D2S!u,&S!#7D9!sy/W!tG&W!#7D3!t-4MQ1X!tD=1Y!s~0X!tR&X!#7D3!s~7^!s<8_!s<8`!s<8a!th>b!th0Y!th&Y!#7D6!sO,!#7D,Y!#7DL!tS=j!s@$1k!tZ0ZO3S2[!t_&[!#7D9!sU$!sP$\!ws&\Q!yg1!#7D,!sS,]!s}&]!#7D4V!#7D0dfcQ1kfe!s/$2N!s/%fH!|JQOKS2^!#7a0!sw&^O4S2_O!#7a;S!#7a9eQ1z!sj-O!#7a5!sD,!#7a%`!#7a=_!#7a3!x\/!tJ4}!tJ<2`!#7a=_!#7a<d!#7a-!y@-3S2a!#7a2aO!#7a/!yn/O2!s$Sg00oPS2b!y@-5fG!#7M$9!s2&!#32%S2c!yi1C!sO'3!s2&!xN%fCO2S2d!sY%e!sY-!#50'!s^-!s2$!#50%S2f!sT1BO1S2gfF!t[$fF!tV+h!sM,2gf!#@Q$fE!sE$S2iO2S2j!tx/!t_%kQ19fC!sK&lO2S2m!sK-RfB!t`$fB!#5D%S2n!t40?!t4%?!tS+o!sE0!#Fu$f!#Ft&S2p!tP0!#IC$f;!#3_%S2q!sd0:!sE%:!sd+r!sE09!sE%9!sE+s!sE08!sE%8!sE+t!sE07!sE%7!sE+u!sE06!sE%6!sE+v!u005!sE%5!#5i2!#L_,f5!#5\G!t?'3!sx%3!t?+w!t?/Q1j!{9$1O3S2x!sQ$Q2x!#4W%S2y!sR1q!sR,z!x-$Q2zQ!z:'{!sR'!sU+s!sU,|!t%&|!#5Z2fF!#5Y0efdf2O3S2}!{E&DO2S2~!#4a+S3!~,%!sf'C!#4c9ff!#<a%!#4W+fG!#4K$31!#4K;fD!#3<+S3!uC%|!#54/!t43A!t4131!#4A;!t&%S3!#4C9e!#4C&fDO3S34O3S35!sK$!#4:&3!#Sr&S36!xO,<!xO%<!xO'37!s,%8O2!s$MQ12Q!#3w$!#3J$!~z%!~Y%!~=%!}v%!}]%!}D%!}'%!|j%!|Q%!|8%!{w%!{^%!{E1!zw$S39!uI$4!{J$S3:O2S3;!sJ$!vz%!sM$3S3<!sg$!zm$!zG%!yy%!xn%!wb36!s/&14Q28!s2-^O5S3=O5O4Q!w?'S3>Q!v<QO!v;'!u?,CfH!#74,HO1Q2~O!#>r0!#7#+!sQ,!s2$!#E1-!x4'!#O%$f!#gA$S3?O2S3@Q!wJ+!tG'!{u$3AQ19fD!sQ&B!tC0RfC!t9$fC!#Dv-!t4'@!t4%@!yB+C!sE0>!sE%>!sE+D!tJ0!z$,\!t$4!#6q+!sa&EQ!y,>!sy+!#5e+!#5F15!}l,6!#5FO!sQ$9f4!tW&!t</Q1j!#3f'3!#;,$Q3F!#Cs9!sO+!w`$3Q3G!xP2!sR'2}!sp%2}!#523G!#520ffef3O3S3H!#52%EO2S3I!#Bm8fD!#5/9gfCO!#5/2H!#5/%!#S7<fE!#BS3ffefdQ2N!s/%fI!#E?POKS3K!#5g4g!#6u23!#Se<!tb4!#5d,f!#5d'EO3S3L!#Bu13LO!#Bu%2!w:$!s$OQ2b!xU'5fIO1O2S3M!#B^%I!#B^%S3N!xS&3MQ3N!y53C!s^%!s5$!s2$Q3IO!~\;!sQ,!s2$!~\7H!yY$fH!tJ&OO2S3P!tL$@!tG/!yG%QQ2i!t90Rf!#uf$fD!~R7A!t&%A!}P+RQ!#7i'!t#+!#B/+!#Ah$3S!tL$7!s+$!~%:!#7[$!#7M$!t<+!#@O+!}58!{i+T!sN$Q3T!}5:!sO+!#T?%3U!w%2!sR'3!vZ%Q3H!}54H!}51gfff!#M,'fFO!#Lv9fE!}/:hfDO!}/3I!}/&V!}/=F!}/4gfffeQ26!s/&!#:Q$!s2,N!s2%fJ!}IQOKO5O5!}H5h!#3623V!}H=F!}H=g!}H+FO3S3W!}H3WO!}H&3DO2!s$SQ!}8+J!}8&Q!#M</CfK!}#-KO!#Lk&GO2S3XO!zq$Y!y--!}4,!s^,!s2$!#Lk&3Z!zu0J!zu%J!|3+[!sE0I!sE%I!}V&\O2S3]!zE/!tW%^Q!#=O$_!sA-R!#Mg$3fF!#LY&3`!t&0CO2Q2lO2S3aQ12Q!}U%!s~+!#Lw+!}O&!v4$!#=/$!#B_$!}[5!sc+!#L8+!#<L18!{$,9!#<LF!#=L0Q1jfhfgf5O3S3!#{k%3c!#JS&3d!sR1q!sR,e!wP%3eQ!wz'!#Q9'!sU+s!sU,g!t%&g!~84J!~81ifhf6O3S3h!y,&HO2S3i!#JS-!#QY$!#=/,!~A8j!~u%!~A0K!~A&k!~A=H!#JS-l!t8$|!tc$gQ2N!s/%fLfK!~0OOKS3m!~'5jfE!to13k!~'=!te$S3n!~-9i!~-+HO3S3o!~-3o!~-+C!wr%!#<WM!xA15!};'9!s2&!#8k,!}l%!}D%!}'%!|g%!|R%!|9%!|#/!{fG!#:7-!zx%!zR%!z+%!xy%!wm36!s/&!#73$!s2+3m!#6S%!vd+3!#?VQQ!#4F9L!#4F,L!#>T8K!}u%K!#3|%qO2S3!uW%!#4L,14!{T%sQ3O!w?0R!#Jr$3fG!#>T6DO2Q3!s}$!#We0!#ws$fB!#5_'!#H~0!#J_+!#3X'!#?0$!wX;!s`+!#Yk+!#4:19!|y,:!#4:G!u#-!#4:$!~]+v!y{%3v!#?;9!sO+w!wA%3wQ3i!sO/!sR'3h!sp&h!#4%3K!#4%0jfif7O3S3x!#4%%IO2S3y!#?A9H!#3~9kfGO!#3~2L!#3~%z!#3~<!#uZ4!v'$Q2N!s/%fM!#3}PO!#IG5k!#5i23z!#3x<!#v,=j!#3u'IO3S3{!#3u2{O!#3u&RO2!s$O!#IE,CfM!#IE$|!s8$!s5$Q3yO2S3}!xz15!sP%!#4A%M!#4A/12Q3|Q3}!yV0!}o,M!}o-M!}o9L!t$$fL!}o&~O2S4!#W\$!#=60IO2S41Q3\!t90R!#J,$3fH!}o-!#Y{$!#5`$!sf+!#IQ+!#>[$4!u3%CQ!}M?!#5s-!#c`,!|Y%!{5'4!#am$Q43!|Y:!sO+!}g$3Q44!w/$!sO,!|Y+!#b4%3x!|Y4L!|Y1kfjf8!#Hn'JO2S45!|V:I!|V:lf!$9Z%!|V-M!|V%46!|V=J!|V4kfjfiQ26!s/&!#8d$!s2,N!s2%fN!|pQ!#Hq:l!~]346!|r=J!|r=k!|r+JO3S47!|r247O!|r'uO2!s$SQ!|d+NO1Q45!#Hq/!|,,O!|,-O!|,+S48!y+,2gfN!zx%N!#9]&49!sE0M!sE%M!|O%4:O2S4;!ym/fKO2S4<Q3qO2S4=!sA-R!#IB$3fJ!#H>&4>Q1!#SP&!#ni'!#n_'!|H&?!sJ$!#>k$!#?O$!|T4!#Rr$!z?%<!yv,=!#:SF!#;S0Q1jflfkf9O3S4!#<A$Q4@!#Gg&4A!sR1q!sR,!#pD$Q4B!|3&!u|$!#B}$4!#`:'!s_+s!s_,!$3?%4E!};4N!};1mflf:O3S4F!t1&LO2S4G!#Gq,4H!t1$!#;V,!}A8nf!#5n%!}A-O!}A&I!}A=L!#Gq,4J!t8$|!tc$kQ2N!s/%fPfO!}0OOKS4!#:w5nfI!to14I!}'=!te$S4L!}-9m!}-+LO3S4M!}-3M!}-+t!wr%NO2!s$I!x?15!|l'9!s2&!#Y\7C!}:-!s2$Q!y9%Q12Q!}=%!||%!|`%!|K%!|25!{xH!#9B,!{H%!zz%!zJ%!y?%!x336!s/&!#6Q$!s2+4!#5q&!w&+!vCM!s$%Q!#3i1O!#3J$O!#3J%OO2S4PQ!ut+!vN'!{G%QQ3~!vf0R!#HL$3fK!#<s,!#_z$!#kX'!#kN'!#FP'!#Kp%!vS:!tA+!#k-+!#G21=!|:,>!#3]G7!s~/Q1j!}v,R!y>%4R!#=W9!sO+S!yA%4SQ4GO!#=W54!#jH%4F!#3B3O!#3B0nfmf;O3S4T!#3B%MO2S4U!#=Z9L!#3?9ofKO!#3?2P!#3?%!#_M=M!#=Z3nfmflQ2N!s/%fQ!#3>P!#G26o!#5&24!#_1=M!#=><n!#36'MO3S4!#_124!#_1'2jO2!s$M!#G0&!#<{+QO1O2S4X!s=$!s5$Q1JO2S4Y!x}15!sP%!#3_%Q!#3_;Q!#3_,QO1Q4U!sL-4XQ4Y!sZ/2gfP!s{$fP!};&ZO2S4[!sS$P!t&/!y@%\Q4:!tB0R!#Gp$3fL!};/!#Uv$!#j7&3QQ!$,e$!#=_%!sD%!#ho$!}D:!#G%/!$+h/Q1j!{+,^!{^&^!|P:!sO+_!v2%4_!v-1!sR+4!#ic%4T!|P4P!|P1ofnf<!#G%'NO!#hq:M!|J:pfLO!|J3Q!|J&!$6P<!t7$!|J1ofnfmQ26!s/&!#7S$!s2,N!s2%fR!|dQ!#F~:p!~Q34!$7?<!t{4!|f-o!|f+NO3S4!$7224!$72'2hO2!s$SQ!|U+R!|U&!#F~+2gf!#6n$fR!#FP'b!xr,2gf!$EX$f!$EW$S4cO2S4!#dW/fOO2S4eQ!#:G$!$6Y-R!#GT$3fN!#FP'gQ1!#P[&!#hV'3^Q!$##$!{o&!$'B$!$'H,!{{5!#P>$!yi%@!yH,A!#Y}G!#:q/Q1jfpfof=O3S4i!{U&i!#FP'!$8//Q1q!sR,k!|J&k!{Z&!ut$l!s\%!$8@'!s_+s!s_,n!t3&n!|b4R!|b1qfpf>O3S4o!t1&PO2S4p!#FP-!$8,$!#:t,!|k8r!}G%!|k0S!|k&r!|k=P!#FP-!#Sw$|!tc$oQ2N!s/%fTfS!|ZOOKS4t!|U5rfM!to14r!|U=!te$S4u!|X9q!|X+PO3S4v!|X3v!|X'3P!wr%wO!|QFO!x=25fS!#9m,S!#9m;S!#9m,SO1Q!y7%!sL-!#;8+!sQ,!s2$!#Z<,!}G%!}'%!|n%!|U5!|CG!#94/!{k$!{E%!zm%!yb%!xV36!s/&!#6F$!s2+4t!#Fs&!wM'!vfK!s$'!uL'!#3s,14!{H%xQ4Z!vC0R!#G9$3fO!#<<,!#]-%!#gw&3sQ!$#n$!#FQ+!$3L,!v15!tA+!#g^+!#FQ1A!|;,B!#FQG!$3Y,!#3^$!}w+y!yA%4y!#=#9!sO+!$?C%4zQ4!sO0!sR'4o!sp&o!#3C3S!#3C0rfqf?O3S4{!#3C%QO2S4|!#=,9P!#3@9sfOO!#3@2T!#3@%}!#3@<Q!#=,3rfqfpQ2N!s/%fU!#3?P!#FQ6s!#5'24}!#3:<Q!#<i<r!#37'QO3S4~!#372~O!#37&]O2!s$K!#FO%2gfTO2S50Q19fT!#<0$5!$TD15fU!#3Q,U!#3Q;U!#3Q,UO1Q4|O!#3Q:!sQ,!s2$!#fg050Q51O2S5!sb-2gf!$ZP$f!$ZO$S53O2S54!tR/!yW$55Q4c!tD0R!#GP$3fP!}R/!#3p$!#gZ&41Q!$#j$!#=w$56!sD$!$2E,!}[6!#TO-!$#?/Q1j!{C+5!$K:$Q57!|g:!sO+8!v/%58!vV2!|g+{!sp%4{!|g4T!|g1sfrf@!#Fh'RO!#Fh:Q!|a:tfPO!|a3U!|a%59!|a=R!|a4!~B$Q26!s/&!#7H$!s2,N!s2%fV!|{Q!#Fh:t!~h359!|}=R!|}=s!|}+RO3S5:!|}25:O!|}'[O2!s$SQ!|x%U!{'&;!#Ff/UO2Q5;O2S5!$7_,14fSO2S5=Q!{Y%>!sA-R!#GA$3fR!#F=&5?Q!#Oh'!#fU'4<Q!#{2$!{D&!{8$!#~P/!{P4!#OR$!y>%D!xu,E!#9]G!#:]/Q1jftfsfAO3S5!#pd$Q5A!#F=&5B!sR1q!sR,!$GS$Q5C!{/&!u|$D!s\%!#fq'!s_+s!s_,!#YK%5!#YK4!$`b1uftfBO3S5G!t1&TO2S5H!#F=,5I!t1$!#:`,!|@8v!|t%!|@0W!|@&!$C~=T!#F=,5K!t8$|!tc$sQ2N!s/%fXfW!|/OOKS5L!|&5vfQ!to15!$D%=!te$S5M!|,9u!|,+TO3S5N!|,3N!|,'40!wr%OO!{~G!x;05fW!#9h,W!#9h;W!#9h,WO1Q!y5%!sL-!#9h+!sQ,!s2$!#yQ6V!t@$fV!#Pu&5!{|$!}B%!},%!|l5!|ZG!#8x/!|&$!{\%!{+%!yy%!xm36!s/&!#62$!s2+5L!#5R%!wd+!v}I!s$,Q!#3b1!{Y$QQ51!vV0R!#<\$3fS!#;z-!#\L$!#fa&4QQ!#|w$!#FN+!$/h,!v'5!tA+!$cL+!#FN1!|L-F!#3oG!$-,3!~0+!#ey%5!#ey:!sO+!#ey%5SQ5!%5Z6Q5!$}W%5!$}W3!~@%!#3T+vfufCO3S5!#ey&UO2S5!#ey:T!#3Q9wfSO!#3Q2X!#3Q%!#ey=U!#<k3vfuftQ2N!s/%fY!#3PP!#FN6w!#5<25!#ey=U!#<O<v!#3H'UO3S5!#ey25!#ey'4;O2!s$I!#FL+WO2S5XQ19fW!#<R%!#ef3Y!#3b,Y!#3b;Y!#3b,YO1Q5UO!#3b:!sQ,!s2$!#3b6!$x9$fX!tb&ZO2S5!#P#&5XQ5YO2S5\!tR/!yU%]Q5;!tD0Rf!%DO$fT!}P/!#T$$!#fv&4\Q!#}x$!#>-%^Q!#QD+!}Y;!#T$-!#\A1j!{A,_!{s&_!|e:!sO+`!v/%5`!vV2!|e+!#f6%5!#f64X!|e1wfvfD!#FL'!ui$!|_8U!|_:xf!$xU%!|_-Y!|_&a!|_=V!|_4wfvfuQ26!s/&!#7@$!s2,N!s2%fZ!|yQ!#FL:x!~f35a!|{=V!|{=w!|{+VO3S5b!|{3bO!|{'9O2!s$S!zy$Z!$Ou-!}6%c!{7&!#e\-R!#<N$3fV!#F&'eQ12Q!#O&$!#f/'4eQ!#yP$!zz&!#\<$!#|C-!{-4!#Nl$!xt%H!xS,I!#99G!#:9/Q1jfxfwfEO3S5!$LQ%5!$LQ&S5!$fm/Q1q!sR,i!{U&i!ze&!u|$j!s\%kQ!{b21s!s_,l!t3&l!{m4Z!{m1yfxfFO3S5m!t1&XO2S5n!#F&-!#g\$!#:<,!{v8z!|R%!{v0[!{v&p!{v=X!#F&-!#fS$|!tc$wQ2N!s/%f\f[!{eOOKS5r!{`5zfU!to15p!{`=!te$S5s!{c9y!{c+XO3S5t!{c3t!{c+[!wr%!$6zE!x915f[!#9D,[!#9D;[!#9D,[O1Q!y3%!sL-!#9D+!sQ,!s2$!#9D6!%T1$fZ!#9D%!x&$w!sH0!%17$fY!sH&xO2S5yQ12Q!}J%!}15!|wG!#FG/!|G$!{y%!{I%!z>%!y236!s/&!#6,$!s2+5r!#FG&!x%'5!$;>QQ!#3d1!%6c$f!%6b-!#\/$!#f?'4xQ!#{v$!#EM'!$-3-!uk5!x-'!$\p,!#F/1I!|Q,J!#3tG!#}0/Q1j!~5,z!y[%5z!#<H9!sO+{!y3%5{Q5n!sO/!sR'5!%U{%5m!#3Y3[!#3Y0zfyfGO3S5|!#3Y%YO2S5}!#<N9X!#3V9{fWO!#3V2\!#3V%~!#3V<Y!#<N3zfyfxQ2N!s/%f]!#3UP!#F/6{!#5A25~!#3P<Y!#<2<z!#3M'YO3S60!#3M16!vI$oO2Q4dO!zxF!$M-,!w9$61Q5x!x^15f]!#3],]!#3];]!#3],]O1Q5}O!#3]:!sQ,!s2$!#3]6\!t@$f\!#R_&6!sE1!%<2$f[!#3Z$63O2S6!#eW&!u:$!tH0R!#Fr$3fX!}H/!#SS$!s\'55Q!#}O$!#>'$65Q1!#Pu'!}Q;!#42-!$ff/Q1j!{9+6!$z[$Q66!|]:!sO+7!v3%67!vZ2!|]+!%/E%5!%/E4\!|]1{fzfH!#F#'ZO!#F#:Y!|W:|fXO!|W3]!|W%68!|W=Z!|W4{fzfyQ26!s/&!#6x$!s2,N!s2%f^!|qQ!#F#:|!~^368!|s=Z!|s={!|s+ZO3S69!|s39O!|s'bO2!s$S!z^$v!#F#,R!#<2$3fZ!#Ed&6:Q12Q!#NB$!#Xr'5=Q!#n1$!z_&!zG%!#{4-!zk4!#N+$!xY%L!x8,M!#8nG!#9n/Q1jf|f{fIO3S6!%'g$Q6<!#Ed&6=!sR1q!sR,>!{:&>!zJ&[O2S6?!s\%!#Fn'!s_+s!s_,!#eu%6A!{R4^!{R1}f|fJO3S6!$L\&\O2S6C!#Ed,6!$Lb$!#9q,!{[8~!|7%!{[0_!{[&E!{[=\!#Ed,6F!t8$|!tc${Q2N!s/%f`f_!{JOOKS6G!{E5~fY!to16E!{E=!te$S6H!{H9}!{H+\O3S6I!{H3I!{H'5!zr$S6JO!{=C!x705f_!#9',_!#9';_!#9',_O1Q!y1%!sL-!#9'+!sQ,!s2$!#9'6!$<y$f^!#8d%KO2S6L!sH0]O2S6MQ19f]!sK&NO2S6O!tf/!zb%PQ63!t,%!}D5!}2G!#8k/!|Z$!|4%!{\%!zQ%!yE36!s/&!#5}$!s2+6G!#5E%!x<+!wUE!s$1!u:'!#QZ$!#D$&5QQ!#|X$!#Dy'!#HT%!uO:!v?+!$Z5+!#E[1M!|H,N!#3kF!#<6$!y#,j!~+,!%Z&%6Q!#;|9!sO+!%Z,%6RQ6CO!#;|56!%g_%6B!#3P3_!#3P0~f}fKO3S6S!#3P%!yD$T!#<&9\!#3M8p+01@f[O!#3P2`!#3P%U!#3P<]!#<,3~f}f|Q2N!s/%fa!#3OP!#E^5!tl%!#5>16U!#3M<]!#;l<~!#3J']O3S6V!#3J2VO!#3J&<O!zbG!#E_%R!#7g$WQ13f\Q1VO2S6X!xl15fa!#3d,a!#3d;a!#3d,aO1Q6!%_};!sQ-!s2$!#3d6`!t@$f`!#3?%YO2S6!%+M0_O2S6[Q19f_!sK&!uA$!%+10!yk$^Q6!%8<+6WQ6X!s4%!#Rw%!#eT&5]Q!#}8$!#>2%_!s;$!sA%!}a:!#3~-!$d;0Q1j!{I,!uC%Q6`!|m:!sO+a!v5%6a!v\2!|m+!%b\%6S!|m4`!|m0!z9%~fL!#En'^O!#En:]!|j=Af!#3z%!|j-a!|j&b!|j=^!|j3!t]'}Q26!s2,14Q28!s51N!s5+fb!}8Q!#E}9!u<%!#3$16b!}:=^!}:<!ti$!}=+^O3S6c!}=3cO!}='PO2!s$SQ!}>%]!}>$Q2bQ!#M|$5!%T`&5cQ!#oE$!z_&!#Z^$!#zK-!zk4!#Mp$!xV%P!x2,Q!#8~G!#W[2!vj$!wg%MO3S6e!zK&e!#Eq'f!sX1q!sX3g!{F&g!zS&!}z$h!sb%iQ!{S2!{+%!se/j!t?&j!{d4b!{d4B!xh%NO3S6!$L7&`O2S6l!#F'-!$L=$!#:A,!{p;C!|O%!{p0c!{p&n!{p=`!#F--!#e~$|!tl,!yh&N!s82!%bo$!{eMOKS6p!{`8Cf]!u+16n!{`=!tz$S6q!{c<B!{c+`O3S6r!{c3r!{c+!#e+$6sO!{VA!x\05fc!#9^,c!#9^;c!#9^,cO1Q!yV%!sL-!#9^+!sQ,!s2$!#9^6b!t@$fb!#XI'!%0I0a!sE%a!#9X%uO2S6!%`l0!{%$wQ6!$~n2^!tH$f^!#XS,!~,/!}sG!#9T/!sP$!|o%!|9%!zz%!yk<6!s83!#6l'!s;26p!#Fo&!xh'!w~C!s$3!uO'!%bd/!#{@,!#Fp+!#IM$!uk:!s`+!$ZU+!#Fp1Q!}2,R!#4pG[!s~/!#4p%!~w/!%%>%6x!#=/8!sU3y!yd%6yQ6!$RL/!sX'6k!sv&k!#4O3c!#4O3C!t+$fOO3S6z!#4O%aO2S6{!#=>9`!#4L<Df_O!#4L2d!#4L%|!#4L<a!#=>6C!ul,!#4I%!s8-!%tm%!#4KK!#G<9D!#6L26|!#4F<a!#=$?C!#4C'aO3S6}!#4C2}O!#4C&yO!{0E2bQ6MQ6N!xw15fe!#4I,e!#4I;e!#4I,eO1Q6{O!#4I:!sQ,!s2$!#4I6dO2S6~Q19fd!#4,$70O2S71!sK0!%Hy$fc!sH&2O2S73!tf/!yj$74Q6u!tX0R!#H0$3f`!#4O-OQ!#4U'12Q61Q!#sQ$!#?V$75Q1!#R5'!~$:!#4a/!%JS1j!{\27!#f&%76!}4=!sU/!#f0%77!vv2!}4+!#pY%6z!}44d!}44D!t+$fP!#GF'bO!#GF:a!}-=Ef`O!}-3e!}-%7!#f9=b!}-7D!uf,!#7d%!s8/!#7d'!s;3N!s;2!%a0%!}ZL!#G^=E!#3\27!#f`=b!}\@D!}\+bO3S7!#fc27!#fc'5!$_SQO2O2!}i$K!}r$!#\J&6PQ!#np$!zy&!#Z0$w!s+$!#O\$!{,4!#OV$!xa%T!x=,U!#9_F!#:_0!{Q&E!uo$fQO3S7!&Dy%7;!#GQ&7!$B+/!{T&!sX/=!{T&=!z^&cO2S7>!sb%?Q!{a2!{:%!se/!%40%7@!{r4f!{r4F!x[%RO3S7A!t=&dO2S7B!#GQ,7!$a:$!#:n,!{{;G!|Z%!{{0g!{{&D!{{=d!#GQ,7!$Nf$|!tl,!y[&N!s82fh!%_?%!{XJOKS7F!{S8Gfa!u+17D!{S=!tz$S7G!{V<F!{V+dO3S7H!{V3H!{V'6!{$$S7IO!{G?!xZ05fg!#:+,g!#:+;g!#:+,gO1Q7!&KL;!sQ-!s2$!#:+6f!t@$ff!#GO&7J!sE0!#Or$fe!#9~%KO2S7!#g4,14!{#%MQ7!tR1R!#HP$3fb!#9~-]Q!#:+'!}qG!#9l-!}A%!|m%!|7%!zx%!yi<6!s83!#6i'!s;27F!#6$%!xf+!w|A!s$5Q!#ir1!#|f+!#Fg'!#Gq-!ue5!s`+!$Q%+!#GI1U!}&,V!#4hG!yM2jp!~o2!#hM$Q7N!#=;<!sU/!$o5$Q7OQ7!zS0!sX'7!#sq%7!#sq4g!#4G3G!t+$fSO3S7P!#4G%eO2S7Q!#=A9d!#4D<HfcO!#4D2h!#4D%R!#4D<e!#=A6G!ul,!#4A%!s8-!%aR%!#4CK!#GI9H!#6D27R!#4><e!#<k?G!#4;'eO3S7S!#4;2SO!#4;&!$UjCQ2bQ6[Q6!zL0Q15fi!#4A,i!#4A;i!#4A,iO1Q7QO!#4A:!sQ,!s2$!#4A6!%Zo$fh!#3z%TO2S7U!sH0gO2S7VQ19fg!sK&WO2S7!#iX/!yh%YQ7K!tX0Rfd!tN$fd!#4G-vQ!#4M'12Q6^Q!#u3$!#?L%Z!s;$!sA%!}~:!#4Y/!#>B1j!{Z3!&ES%7[!}2=!sU/!&EX%7\!vv2!}2+!%7`$Q7P!}24h!}24H!t+$fT!#GG'fO!#GG:e!}+=IfdO!}+3i!}+&]!}+=f!}+7H!uf,!#7\%!s8/!#7\'!s;3N!s;2!%_,%!}XL!#GG=I!#3Z27]!}Z=f!}Z@H!}Z+fO3S7^!}Z3^O!}Z'LO2!s$S!}i$Y!$/+%6wQ!#pB$!zs&_!s;$LQ!#Of+!{#47!#gl,X!x7,!&N9G!#:W0!{K&I!ui$fUO3S7!#p'%7!#p'&S7!$lu1q!sX3!#>p$Q7b!zX&!~D$!wP$S7!#Q&'!se+s!se3!#i,%7e!{l4j!{l4J!xU%VO3S7f!t=&hO2S7g!#GA-!$OF$!#:f,!{u;K!|T%!{u0k!{u&i!{u=h!#GA-!$Y[$|!tl,!yU&N!s82fl!%]g%!{RJOKS7k!{M8Kfe!u+17i!{M=!tz$S7l!{P<J!{P+hO3S7m!{P3m!{P+Z!xA%nO!{?=!xX05fk!#9|,k!#9|;k!#9|,kO1Q!yR%!sL-!#9|+!sQ,!s2$!#9|6jO2S7oQ19fj!#9Z%pO2S7!&J}0!%<,$fi!sH&rO2S7!%f#/!{'%tQ7W!tX0R!#HF$3ff!#9|,!#[#$!#:&$!}uG!#9j/!}E$!|q%!|;%!z|%!ym<6!s83!#6g'!s;27k!#GE&!xj'!x$?!s$7!uC']!uI?!vO+!$R&+!#G%1Y!|j,Z!#4PG!#gL6!~W/u!yj%7u!#<u<!sU/v!yH%7vQ7gO!#<u6!#Ma$Q7f!#4/3k!#4/3K!t+$fWO3S7w!#4/%iO2S7x!#<{9h!#4+<Lf!t^&!#4+,l!#4+%y!#4+<i!#<{6K!ul,!#4%%!s8-!%`b%!#4'K!#G%9L!#6+27y!#3~<i!#<M?K!#3{'iO3S7z!#3{2zO!#3{&vO!zbA2bQ74Q!#rr$\O2S7{!x}15fm!#43,m!#43;m!#43,mO1Q7xO!#43:!sQ,!s2$!#436!$aE$fl!#TL'|!sE0!#nV$fk!#4,%}O2S7~!t`/!yj$80Q7r!tR0R!#H2$3fh!#4,-!}P$!#h4'74Q7{O2S81Q12Q!$0s$!}y;!#48/!&VG1j!{U28!t=$9Q82!},=!sU/3!vB%83!vi2!},+w!sv%7w!},4l!},4L!t+$fX!#F|'jO!#F|:i!}#=Mf!#z:%!}#-m!}#%84!}#=j!}#7L!uf,!#7;%!s8/!#7;'!s;3N!s;2!%^w%!}SL!#F|=M!#3U284!}U=j!}U@L!}U+jO3S85!}U285O!}U'tO2!s$S!}f&b!}f%86Q2bQ!#}}$!#O5%!zq4!#O/$!xM%\!x%,]!#9DF6!#g16M!u[$fYO3S8!%=/%8!%=/&S88Q!{@5!sX/9!{@&9!zJ&kO2S8:!sb%!$9''!se+s!se3!$Oh%8<!{^4n!{^4!yE$MfZO3S8!#hH&lO2S8>!#Fn,8!#hN$!#:S,!{g;O!|F%!{g0o!{g&@!{g=l!#Fn,8!%v8$|!tl,!yG&N!s82fp!%]W%!{DJOKS8B!{?8Ofi!u+18@!{?=!tz$S8C!{B<N!{B+lO3S8D!{B3D!{B'71!xA%EO!{/;!xV05fo!#9_,o!#9_;o!#9_,oO1Q!yP%!sL-!#9_+!sQ,!s2$!#9_6!%ZA$fn!#9@$8FO2S8G!sH0mO2S8HQ19fm!sK&IO2S8!#gU,14!{%%KQ7!&0_0Rfj!tN$fj!#9e-XQ!#9k'12Q7MQ!#{6$!#da+!~&@!#9i-!}R%!|~%!|H%!{1%!yz<6!s83!#6f'!s;28B!#5}%!xw+!x5=!s$9!u='!uC:!vX+!$S=+!#Fu1]!|q,^!#4WG!y@2jp!~^2!&4`$Q8L!#<n<!sU/M!yQ%8MQ8!'3d78!'9N%8=!#463o!#463O!t+$f[O3S8N!#46%!yo$O!#<t9l!#43<PfkO!#432p!#43%P!#43<m!#<t6O!ul,!#40%!s8-!%a/%!#42K!#Fu9P!#6328P!#4,<m!#<F?O!#4&'mO3S8Q!#4&2QO!#4&&!#\D?Q2bQ6~Q70!xq15fq!#40,q!#40;q!#40,qO1Q8OO!#40:!sQ,!s2$!#406pO2S8RQ19fp!#3f%SO2S8T!sK0o!te$fo!sH&UO2S8V!tf/!yd%WQ8I!tX0R!#Gp$3fl!#40-sQ!#46'12Q7YQ!#u@$!#_#$8!#4N$1Q!#G;'!}z5!#43/!#rb/!}-&!{V/!'/&%8Y!}-=!sU/!$h^$Q8Z!vv2!}-+!#qx%8N!}-4p!}-4P!t+$f\!#Fv'nO!#Fv:m!}$=Qf!$:}%!}$-q!}$&[!}$=n!}$7P!uf,!#76%!s8/!#76'!s;3N!s;2!%_D%!}TL!#Fv=Q!#3V28[!}V=n!}V@!'<B'fnO3S8\!}V3\O!}V'!$azQO2O2!}i$KQ2b!#Np&!za4!#Nq$!x=%`!wq,a!#95G!$vB2!v9$!uK$f]O3S8!'4Q%8!'4Q&S8^Q!{05!sX/!%|b%8_!z:&oO2S8`!sb%!#g:'!se+s!se3!$HY$Q8b!{N4r!{N4R!x7%^O3S8c!t=&pO2S8d!#Ff-!'/a$!#:D,!{W;S!|6%!{W0s!{W&f!{W=p!#Ff-gQ!{Z+R!uQ,!{0&!s8-ft!%]U%!{4JOKS8h!{/8Sfm!u+18f!{/=!tz$S8i!{2<R!{2+pO3S8j!{23j!{2+U!xA%k!zu:!xT05fs!#9Z,s!#9Z;s!#9Z,sO1Q!yN%!sL-!#9Z+!sQ,!s2$!#9Z6r!t@$fr!#YE&8l!sE0q!sE%q!#9T%mO2S8!'3r,14!zy%oQ8U!tR0R!#Ge$3fn!#9T-~Q!#9Z'12Q7tQ!#zM$!#Ce'!$08$!}z;!#9Q/!}J$!|v%!|@%!{%%!yr<6!s83!#6N'!s;28h!#F^&!xo'!x,;!s$;!u7'!u=4!vR+bO2Q86!vO&!}$$a!|\,b!#4BG!$f`,!#4B'!~I/p!y`%8p!#<I<!sU/!xV$3Q8qQ8dO!#<I6!&i_%8c!#3y3s!#3y3S!t+$f_O3S8r!#3y%qO2S8s!#<O9p!#3v<TfoO!#3v2t!#3v%t!#3v<q!#<O6S!ul,!#3s%!s8-!%aC%!#3uK!#FQ9T!#5v28t!#3p<q!#;y?S!#3m'qO3S8u!#3m2uO!#3m&!$W+=Q2bQ7VQ7W!xo15fu!#3s,u!#3s;u!#3s,uO1Q8sO!#3s:!sQ,!s2$!#3s6!'iR$ft!#3s'v!sE0s!sE%s!#3s%wO2S8!%7\/!y\%yQ8m!tR0Rf!{T$3fp!#3s,!#T5$!#fz'80Q!#tD$!#FI%z!sD$U!s+$!#FU$!#4&3!#3v/!'701j!{N3!%sA%8{!|~=!sU/|!vI%8|!vp2!|~+!#7>$Q8r!|~4t!|~4T!t+$f`!#FI'rO!#FI:q!|x=Uf!t7&!|x-u!|x&!%}}=r!|x7T!uf,!#6y%!s8/!#6y'!s;3N!s;2!%_?%!}LL!#FI=U!#3N28!%~h=r!}N@T!}N+rO3S8!%~k28!%~k'7qO2!s$S!}c$T!}l$!z[4!#N>$!x7%d!wk,e!#9#F!#9x0!{#&U!uE$faO3S9!y@$9Q90!#FC&91!{&6!sX/!vm$3Q9!vs%>fsO2S93!sb%4!{73!zh%!se/!'/R$Q95!{H4v!{H4V!x1%bO3S96!t=&tO2S97!#FC,98!{Q0s!{Q=W!|0%!{Q0w!{Q%9!%|m=t!#FC,9:!{T,V!uQ,!{&&!s8-fx!%]L%!{-JOKS9;!{%8Wfq!u+19!%|l=!tz$S9<!{+<V!{++tO3S9=!{+29=!{++|!xA%>!zm8!xR05fw!#9L,w!#9L;w!#9L,wO1Q!yL%!sL-!#9L+!sQ,!s2$!#9L6!&uN$fv!#9L&9?!sE0!$$b$fu!#9L$9@O2S9!&bB/!zw%BQ8w!tR0R!#GB$3fr!#9L-VQ!#9R'12Q8KQ!#yc$!#FA+q!s+$!#Y>$!}x4!#9I-!}H%!|t%!|>%!{#%!yp<6!s83!#6F'!s;29;!#5]%!xm+!x'9!s$=!u1'!u7-!vL+!$R=+!#em1e!|[,f!#4AG!'b92p!~H2!'t/%9C!#<B<!sU/!+4E%9DQ97!sU/!sX'9!$dt%96!#3x3w!#3x3W!t+$fcO3S9E!#3x%uO2S9F!#<H9t!#3u<Xf!#=z%!#3u,x!#3u%G!#3u<u!#<H6W!ul,!#3r%!s8-!%a[%!#3tK!#FB9X!#5u29G!#3o<u!#;r?W!#3l'uO3S9!$Z|29!$Z|'8!#[=;Q2bQ7oQ7!&WQ15fy!#3r,y!#3r;y!#3r,yO1Q9FO!#3r:!sQ,!s2$!#3r6!$u]$fx!#3S%IO2S9!$Z}0wO2S9!~u$w!sK&LO2S9M!tf/!y`%NQ9@!tX0R!#GG$3ft!#3x-nQ!#3~'12Q8WQ!#sv$!#FF$9!$[@$|!s+$!#Se$!#4/3!#3{/!$\X/!}&&!{R/!$Lg%9P!}&=!sU/Q!vO%9Q!vv2!}&+!&q1%9!&q14x!}&4X!t+$fd!#FF'vO!#FF:u!||=YftO!||3y!||&!$We=v!||7X!uf,!#6~%!s8/!#6~'!s;3N!s;2!%_V%!}PL!#FF=Y!#3R29!$X;=v!}R@X!}R+vO3S9!$X;29!$X;'8GO2!s$S!}i$}!}r$!zU-!#N5$!x1%h!we,i!#8}GX!zy6Y!u?$feO3S9!%{6%9!%{6&S9U!z|6!sX/!%v,$Q9V!z-&!}r$W!sb%X!{13!zb%!se/!#n}%9Y!{B4z!{B4Z!x'%fO3S9Z!t=&xO2S9[!#F@-\!{K0w!{K=[!|&%!{K0{!{K&!$V+=x!#F@-^!{N,Z!uQ,!z|&!s8-f!%^-%!{$KOKS9_!z{8[fu!u+19!$U\=!tz$S9`!z~<Z!z~+xO3S9!&cv29!&cv'8T!xA%!%]l5!xP15f{!#9J,{!#9J;{!#9J,{O1Q!yJ%!sL-!#9J+!sQ,!s2$!#9J6!$|{$fz!#F>'c!sE0!&UN$fy!#9D%dO2S9!'tX-4!zu%fQ9L!tR0R!#G?$3fv!#9D-xQ!#9J'12Q8oQ!#y2$!#CQ'!$-a$!#Y3%!#9M3!#9A/!|0$!|r%!|<%!z}%!yn<6!s83!#6>'!s;29_!#F>&!xk'9!%boQ!u''!$C@0!%@c$fj!#F83i!|S,j!#49G!#3_1jp!~@2!&$g%9g!#<4<!sU/!$Di$Q9hQ9[!sU/!sX'9!+O7%9Z!#3p3{!#3p3[!t+$fgO3S9!&%c&yO2S9j!#<:9x!#3m<\fwO!#3m2|!#3m%!'O8=y!#<:6[!ul,!#3j%!s8-!%b/%!#3lK!#F89\!#5m29!'OG=y!#;d?[!#3d'yO3S9l!#3d2lO!#3d&!$Tj9Q2bQ8HQ8I!xk15f}!#3j,}!#3j;}!#3j,}O1Q9!&$]<!sQ,!s2$!#3j6!%pq$f|!#3j'm!sE0!#cD$f{!#3j%nO2S9!'';0!yX$pQ9d!tR0R!#G7$3fx!#3j,!#Sd$!#f8'8yQ!#sH$!#F0%!#>G$TQ!#ST+!#3y3!#3m/!'BD2!{J3!#dX%9r!|z=!sU/s!vI%9s!vp2!|z+!&qv%9i!|z4|!|z4\!t+$fh!#F0'zO!#F0:y!|t=]f!$NE%!|t-}!|t&!#oJ=z!|t7\!uf,!#6p%!s8/!#6p'!s;3N!s;2!%`$%!}HL!#F0=]!#3J29!#ox=z!}J@\!}J+zO3S9!#ox29!#ox'8lO2!s$S!}c$F!}l$!zO$!#Mq$!x'%l!w_,m!#8oG~!zs6]!u9$fiO3S9!'Sr%9!'Sr&S9w!zv6!sX/!|w%Q9!'S0&{O2S9y!sb%z!{'3!z\%!se/!#n^%9!&by4~!{<4^!w}%jO3S9!&-7&|O2S9!&-7,S9~!{E0{!{E=_!{|%!{E/p!%M%$vO2S:0!{H=|!#F,,:1!{K,^!uT,!zy&!s8-p!%U4+!{'NOKS:2!z~8_fy!u51:0!z~=!u$$S:!{%=^!{%+|O3S:!+Zo2:4!{%+v!xJ$:5!zf4!xW05!u`$!#9H+!s5&!#9K8!sR-3!s5,Q9yO!#9Q9!sW1!s5'!#9W6~!tO$f~!#9W&:6!sE0!'}|$f}!#9W$:7O2S:!$T{/!{6$:9Q9n!tX0R!#GD$3fz!#9W-MQ!#9]'12Q9BQ!#y+$\O2S:!'5Z%!$-F$!#Y3%!#9c3!#9W/!{/$!}6%!|X%!{A%!z/<6!s83!#6T'!s;2:2!#5k%!x~+!x<5!s$AQ!$P@-14!$Pb,!#F@1m!#4O+n!#4OG!$c|,!#4O'!~V-:!%A}%:;!#<D<!sU/!+`%%:<Q9!&1Z79!&1Z%9!&1Z3p!~i'!#41/_!t/$fkO3S:!$YT&}O2S:>!#<M9|!#4-<`f!%L3%!#4-0A!#4-%?!#4-<}!#<P6_!ur,!#4'%_!xj1!%b>-!#40K!#FO9`!#6:2:?!#4'<}!#<'?_!#4$'}O3S:@!#4$2@O!#4$%9A!zI82bQ8RQ8S!xx15!uh$!#4-0B!#4->B!#4-0BO1Q:!%Ae;!sW1!s5'!#4-5!w9$!tR$!s0$!#44'A!sK3@!sK+!+7,$S:!s'$!'&U/!z$%DQ:7!td0R!#Gl$3f|!#4:-eQ!#4@'12Q9NQ!#sr$!#SW+vQ!#G4'!#4C4!#47-!$[?0!}J&!{o/!#dz%:E!}J=!sU/!+cK%:F!w#2!sX':!$Ve%:=!}J7A!}J4`!t/$fl!#Fk'~O!#Fk:}!}D=af!&|&%!}D1B!}D&!#ov=~!}D7`!ul,!#7@%!s8/!#7@'!s;3N!s;2p!%_c0p!}sO!#Fz=a!#4%2:!#pX=~!}u@`!}u+~O3S:!#pX2:!#pX'9?O2!s$S!~8$mQ2bQ!#N]$!x4%p!#9K+q!#9KF!$V60!{#&a!u3$fmO3S:!++7$Q:I!#Ft&:J!{&6!sX/!'VE$Q:K!z1%!w^$O2S:L!se%M!{:3!zh%!sh/!$U&%:N!{K7C!{K4b!w}%nO3S:O!tC,AO2S:P!#F},:Q!{W/p!%lQ%!{Z:c!|9%!{Z3D!{Z&!#nT<!tI&!#G'+S!{`,b!u`,!{6&!s8-p!%Mf'p!{@ZOKS:T!{;8cf}!uD1:!#nA<!u7+S:U!{A<!+iR'!sT%3S:!&0C2:!&0C'9J!xh%W!{#2!xs05!up$!#:30D!#:3>D!#:30DO1Q!yy%!sR-!#:3/D!#:30D!#:3;!$$R$!s0$!#:3'X!sK3B!sK+!'~x$S:YO2S:!$Hr/p!{a'[Q:!+K;2~!tZ$f~!#:6-oQ!#:<'12Q9f!#z0%!#:6'!$/L$!#ZJ%!#:B3!#:6/!~5$!}a%!}$%!{c%!zK<6!s83!#7,'!s;2:T!#GG&!y3'!xF3!s$C!#4^/q!#4^+r!#4^G!$d8,!#4^'!~_/!%V4$Q:\!#<_<!sU/]!y%%:]Q:PO!#<_6!'e'$Q:O!#4:6D!#4:3c!t/$foO3S:^!#4:+!y7$_!#<h8p!#=P$!#47:dp!y\%O!#4:3E!#4:%`!#4:?B!#<q6c!u~,!#47%!s8-p!%Z|0p!#4<W!#GC9d!#6U2:`!#47?B!#<O?c!#44-BO3S:!#sX2:!#sX'9e!zI62bQ9BQ::!y<15!ux$!#4:0F!#4:>F!#4:0FO1Q:_O!#4:=F!#4:0F!#4:;!#Dn$!s0$!#4:'b!sK3D!sK+!+X1%:cO2S:!%sh/!vk&S:eQ:!'c:/!$Rj$!,-i$!s0$!#4@,!#UF$!#g}'9p!#u+%!#4@+JQ!#Gq'!#4L4!#4@/!$\1/!}o&!|</!%>6%:f!}o=!sU/!&5C%:g!w02!}o+!'cS%:^!}o7E!}o4!|u$cfp!#GP&p!#8W$!}i=B!}i=!~1%O!}i6F!}i&h!}i@C!}i7d!ux,!#7U%!s8/!#7U'!s;3N!s;2p!%_v0p!~@[!#Gh=!#B9$!uu1:h!~E@C!~E@d!~E/CO3S:i!~E3iO!~E'cO2!s$S!#\}%t!{?$Q2b!#::%t!#::+u!#::BS:jQ1!#pP,!{L/!v-$dfqO3S:!&/&%:!&/&&S:l!{O6!sX/m!{O&m!zV,DO2S:n!se%o!{_3!{5%!sh/!$aN%:p!{p7G!{p4f!sf$frO3S:q!tC,EO2S:r!#Gu-s!{y3D!{y=!#B7&!{y5!+_p%:t!{y@!+^7,S:u!{|,f!uc,!{R&!s8-p!%NA'p!{\fOKS:v!{W8!#D?&!{W0t!{W@!uF$S:w!{Z<f!{Z/EO3S:x!{Z3x!{Z+m!xz%!&1:/!y'15!u}$!#:q0H!#:q>H!#:q0HO1Q:nO!#:q=H!#:q0H!#:q;!'=Q$!s0$!#:q'z!sK3F!sK+!+|E$S:{O2S:!#d1/p!{q'}Q:!'V[1p!#I=&3!s0$!#:q-CQ!#:w'12Q:9!#|3%!#:q+cQ!#[j+!#:}3!#:q/!~K$!}w%!}>%!{y%!z^<6!s83!#7\'!s;2:v!#H3&!y7':!&6^E!s$/Q!#4>%!$cJ6!~?/!#lr$Q:~!#<d<!sU-;0!xQ%;0Q:rO!#<d6!$sC$Q:q!#3r6H!#3r3!xZ$ffsO3S;1!#3r+FO2S;!#<j=E!#3o<!#TT$O!#3o5!+bX%;3!#3o?F!#<j6g!u~,!#3l%!s8-p!%[40p!#3qc!#Ga9!u;$!#6A1;3!#3l?F!#<E?g!#3i-FO3S;!#u12;!#u1':!+xM3Q2bQ!$YK0!yu&!xB/!$a#%;!$a#&S;6!yx6!sX/!&9~%;7Q;!t5$S;8!y{3;!#4t%;1!y{7I!y{4!vW$gftO3S;9!y{,GO2S;:!#:o,;;!y~3F!y~=ip!#7l%!y~4J!y~&<!y~@G!#:o,;=!z%,h!v/,!z%&!s8-p!%\80p!z-gOKS;>!z/8!uY$!|Y2;<!z/@!uL$S;?!z2<h!z2/GO3S;!#o;2;!#o;':6!xo%!#oB,!yS15!v%$!#:s0J!#:s>J!#:s0JO1!y|&!sR-!#:s/J!#:s0J!#:s;!#dU$!s0$!#:s&;B!sK3H!sK+!+tf%;CO2S;!+~r/p!#5U&EQ:{!tg0Rp!#Ov&3!s0$!#:s-ZQ!#:y'12Q:D!#}O%!#:s+mQ!#O/'!#;#4!#:s-!~1%!}]%!}1%!{}%!zb<6!s83!#:s'!s;2;>!#:s%!y5+;!#td7!s$=!#3v8!~=/!'bC%;F!#:m<!sU/!,$8%;GQ;!%O^/!#3p'!+l~$Q;9!#3p6J!#3p3!|@$hfuO3S;H!#3p+HO2S;I!#:m<G!#3m<!uX$!+k%3p+01!+k+%;J!#3m?H!#:m6i!u~,!#3j%!s8-p!%^Q0p!#3oi!#:s9!uV$!#6E1;J!#3j?H!#:s?i!#3g-HO3S;!,Ur2;!,Ur':C!yv22bQ9KQ9!$^o15p+01L!#3m0L!#3m>L!#3m0LO1Q;!,$|;!sW1!s5'!#3m9!+iW$!s0$!#3m'L!sK3J!sK+!+wD$S;MO2S;!&S}/!vg&S;OQ;C!tg0Rp!#Hr&3!s0$!#3m-dQ!#3s'12Q:[!#},+!#3p'!$2c$!#\#%!#3|3!#3p/!$dN/!~'&!|P/!$bv%;!$bv=!sU/!$bv%;Q!w32!~'+!,%-%;H!~'7K!~'4!t^%fv!#[X-!,_m;!vn$!}}=k!vs&O!}}4!+i'%;!#sW@I!}}7!vO-!#7,%!s8/!#7,'!s;3N!s;2p!%ZJ'p!~Tr!#[j=!v/$!#5-1;!#tB@I!~V@j!~V/IO3S;!$cc2;!$cc':!#9nQO2O2!~w$IQ!,&B/j!u@+jfwO3S;!$bm%;!$bm';!$bm6!sX/!$bm%;V!yz,JO2S;!$bp$;!$bp9!sh/!$bp%;Y!{<7M!{<4l!sf$fxO3S;Z!tC,KO2S;!$bv-;\!{E3J!{E=m!wf'!{E4N!{E&]!{E@K!#G3-!$\:,l!uc,!zv&!s8-p!%\N0p!{$sOKS;!$cZ8!ue$!+jV1;]!z{@!uX$S;!$c`<l!z~/KO3S;!#o12;!#o1':!,+:$;!$^`'!y915p+01N!#:N0N!#:N>N!#:N0NO1Q;!$ce;!sW1!s5'!#:N9!+he$!s0$!#:N'c!sK3L!sK+!+r^%;dO2S;!$cw/p!|#'fQ;M!tg0Rp!#HM&3!s0$!#:N-|Q!#:T'12Q:e!#}H+!#:N+AQ!#Ga'!#:Z4!#:N/!t_$!~0%!}O%!|2%!zo<6!s83!#79'!s;2;!$d'&!y6+;!$d'R!#3o7!~J/!#p>%;gQ;!$bN7;!$bN%;Z!#3N6N!#3N3!{j$lfyO3S;h!#3N+LO2S;i!#;j<K!#3K<np!xR%O!#3K3!+i|%;j!#3K?L!#;j6m!u~,!#3H%!s8-p!%^D0p!#3Mu!#Fu9!ub$!#6/1;j!#3H?L!#;E?m!#3E-LO3S;k!#3E2kO!#3E&!'X^/Q!+~L+jp!xG2lO2S;m!y,$!'j%$S;!#wm15p+01P!#3r0P!#3r>P!#3r0PO1Q;iO!#3r=P!#3r0P!#3r;!$'0$!s0$!#3r'o!sK3N!sK+!+vH$S;!uL$!&?6,!#3r$!{-$rQ;!$d&1p!#HR&3!s0$!#3r,!#Tt$!#ho':}!#}$+!#3r+XQ!#Gf'!#3~4!#3r/!u/';mQ;n!vg3q!wn3!$cg%;s!vj2!~;+!,0l%;h!~;7O!~;4!z]$mfz!#Fy-MO!#Fy=L!~5=o!vR&O!~54!+hr%;!#rX@M!~57n!ux,!#6f%!s8/!#6f'!s;3N!s;2p!%Ze'p!~d~!#G,=!v;$!#5J1;!#s@@M!~f@n!~f/MO3S;!$d`2;!$d`':!'ZQV!~m%!#31$!y=/p!#3P%!zc1!uV$nf{O3S;!&C@%;v!yj,NO2S;wO!}a$x!zs3!zI%!sh/!+R,%;y!{+7Q!{+32!vM$of|O3S;z!tC,OO!{/-S;{!{23N!{2<!w%%!+[y1!{2%R!{2&|!{2@O!#Ff-}!{5+!tx&!u`$!zc%!s8/p!%\c0p!zm~{OKS;~!zh7!uq%!+jJ1;|!zh@!ud$S<0!zk;20!zk/OO3S<1!zk2<1!zk+z!y=$<!zF'!y@05p+01R!#9|0R!#9|>R!#9|0RO1Q!zF%!sR-!#9|/R!#9|0R!#9|;!'T[$!s0$!#9|&<3!sK3P!sK+!+rF%<4O2S<5!tx/p!|-&<6Q;p!tg0!xv$!&,#$!s0$!#9|-NQ!#:&'12Q;E!#|3+!#9|+!}\$!#Zj%!#:03!#9|-!$f,0!~S&!}G-<!&<\%<!+Re-!~#%!|e%!{J<6!s83!#7Y&!s;3;~!#6:%!y]+<!#4PA!s$3Q!#3`4;!'-J%;z!#3O6R!#3O3!zk%f}O3S<8!#3O+PO2S<9!#;[<O!#3O<2!xL&O!#3O3!+j>%<:!#3O?P!#;[5!tu&!v^$!#3L%1!vp1!%^e,p!#3Q~}f|!#Fv8!un%!#6?1<:!#3L?P!#;6>21!#3I-PO3S<;!#3I2;O!#3I%;!,^e,!#Ft,q!xQ3<O2S<=Q13Q<<Q<9O2S<>!{o15p+01T!#3v0T!#3v>T!#3v0TO1!t#$!sR0!#3v/T!#3v0T!#3v;!'Vr$!s0$!#3v'?!sK3RO2S<@!sN&!+vo$S<AO2S<!+TW/!w5&S<CQ<4!tj0!yF$!&yt$!s0$!#3y-!#Ru$!#h+&;O!#u9+!#3y+zQ!#GC'!#4,4!#3y/!+iC2!wc3!$F&$Q<D!#g;0<=Q<>!u%,!sf'<!-+j$Q<8!~H7S!~H42!t=$f~!#Fw-QO2S<E!~E=P!~E=!vK%!~E7!+iC%<F!~E@Q!~E72!v1,!#6G%!s8/!#6G'!s;3N!s;2p!%[F'p!~t~!~t/!#G-<!vG%!#5f1<F!~v@Q!~v@2!~v/QO3S<G!~v3GO!~v'BO2!s$SQ!#3#$!#3C$!yL-<E!#G-+!{'+s!uY'!#5V$@O3S<!#nK%<!#nK7U!zW44!vD+A!zZ/SO!#FJ-<I!zZ3R!zZ=5!vc'!zZ4V!zZ&!#yP@S!#FJ,<K!z],!tx+22!z3&4!uu1!%\k,p!z=~!z=0OKS<L!z88!#WX%!z81!#yw@!up$S<M!z;<4!z;/SO3S<!+_62<!+_6';!$iM$<!&C<2!#9\&V!#9\0V!#9\>V!#9\0!sR$!y@'RO2S<PO!#9i=V!#9i0V!#9i;UO2S<Q!#85%!+ij%<!t-$S!sQ3!#ow$!s0$!sN&TO2S<!#c3/!tl+VQ<A!tm0!y#%O!#9l&Q!#9l-qQ!#9r'12Q;f!#{8+!#9l'!$0O$!#Z7%!#9x3!#9l/!&/A5!}g3W!wM%<W!#z+;!sX3!+6$$Q<XQ!w?,!}Y%!|><6!s83!#7u'!s;2<!+ai&!zE+<!+aiR!#344S!#34<6!wl&O!#343!+j0%<Y!#34?T!#:h65!uO,!#31%5!ua0!%^N-p!#36~!#36-!#F89!uw$!#6,1<Y!#3-?T!#:@?5!#3'-TO3S<Z!#3'2ZO!#3'&!$bZ'!#YZ0s!vR01BO3S<!'4E%<!'4E&S<\!xS0W!#9R36!sl'1C!#9R-UO!#9R'S<!&Ef1!sT$X!#4I0X!#4I>X!#4I0X!#4I-!~q$^O!#4I=X!#4I0X!#4I;WO2S<_!~j&!+aa%<`O2S<a!sQ3VO2S<b!sQ&!+m4$S<cO2S<!$c~3!to$eQ<T!tp0!z=$!+h7$!s0$!#4L,!#Tx$!#g|';r!#u6+!#4L+LQ!#G^'!#4X4!#4L/!'ZI5!xd3!$d+%<!$d+<!sX3!#ro%<gQ!wB0<\Q<]!s4&!yL-T!~y=7!u~&O!~y4!+iX%<!$c4@U!~y7!zR+24!#5l%!s8/!#5l'!s;3N!s;2p!%[k'p!#3P~!#3P3!#Fi=!vM$!#6H1<!$cd@U!#3O?6!#3O-UO3S<!$cd2<!$cd';!$cdV!#3G1X!#3G37!w<'1DO3S<j!~9,!|s$k!#3M&Q2b!sp0V!yk=9!un'!yk4Z!yk&l!yk@W!#Et-m!yn,8!t~,!yD&8!u81!%\O,p!yN~!yN0OKS<n!yC8!#Aq$!u}1<l!yC@!up$S<o!yF<8!yF/WO3S<p!yF3p!yF+oO2O2S<q!#3X25p+01Z!#8O0Z!#8O>Z!#8O0ZO1Q<kO!#8B=Z!#8B0Z!#8B;YO2S<!#6`&!+^Y%<sO2S<t!sQ3XO2S<u!sQ&!+ql%<!yd$!%SQ/p!zx'xQ<!$aO5!-@o$!s0$!#8B-BQ!#8H'12Q<6!#y^+!#8B+cQ!#Y$+!#8N3!#8B/!%H;5!|v3!#ou%<y!#8B<!sX2!,C,%<z!wB2!s['<!+'J%<j!#QL6Y!~W4!|J+1E!#>x-WO!#xy1!}8<6!s83!#8$'!s;2<n!#Fn&!{?'<!&@xQ!tS09!t1,!~e&9!uF1!%]n,p!~j~!~j0!#EP9:p!#5a:!+lO$!~l@X!#91?9!~i/XO3S<!-+T2<!-+T'<!%Q>%!#dh,s!vW01FO3S<|O2S<}!y[$!%Nv$S<!%]o15p+01\!#3A0\!#3A>\!#3A0\!#Dj-XO2S=0O!#3N=\!#3N0\!#3N;[O2S=1!}l&!+^M%=2O2S=!#qv3!$5B$!s0$!sN&4O2S=!#qv3!tl$6Q<v!tm0!y@$!+iO$!s0$!#3K-UQ!#3Q'12Q<C!#s,+!#3K+oQ!#E3'!#3W4!#3K-!$[`0!#3K%!wv1=!#qy%=7!#3K<!sX2!,Ei%=8Q!w?12Q<}Q<~O!#3;0[!#3;3:!sz'1GO3S=!$e$,YO!$,9=X!#>k<;!vo&O!|04!+i%%=!#p\@Y!#EX6!tu+28!#4V%!s8/!#4V'!s;3N!s;2p!%bC/!#3X~!#3X0!#EX=!vM$V!vM1=!#q;@Y!#3M?:!#3M-YO3S=!#q;2=!#q;'<3O2!s$SQ!#3W$=9!$,=+!wi$<!uD'2:!w?&!s8-p!%Y\4!wI~!wI,OKS=<!w>8=p!#77%!ze4^!ze&=!wK@[O2O3S=>!#FU%=?!wQ6<!wQ/[O3S=!$j>2=!$j>'<!+as$=!$dC15!t`$!#7F0^!#7F>^!#7F0^!#7F-ZO2S=!s_3!#7F/^!#7F0^!#7F;!&uI$!s0$!tZ4!sH%\O2S=!#61&!+oV$S=DO2S=!-2'/!tf+FQ=!#u=5YO!#7@&Y!#7@-dQ!#7F'12Q<V!#vL+!#7@'!$'o$!#US%!#7L3!#7@/!+421j!zv1HO3S=!,?I%=G!#7@<!sX2!-?l$Q=HQ!w91!s[+s!s[6!%Sg%=I!#Cy6]!#7d3!|p+1I!#Cy-[O!#7a=Z!#7a<=!w8&O!#4:-=!#7T?[!#7T6!~i06!s83!#7T'!s;2=<!#5{%!|c'Q=!$miR!}<8=!}</\O3S=J!}<3JO!}<'!#Ca$2b!sk3>!sk/]O3S=KO3S=L!sn1!$h['<SO2S=!$dB1!}s$`!~&1`!~&?`!~&1`!~&/!|m$NO!~&>`!~&1`!~&<!,>p$!s0$!~&:^O2S=!$#2&!+hU%=PO2S=Q!u,/!tf&Q=D!td0R!y?&!~#&[!~#/wQ!~,+12Q<e!#n_+!~#,!xC$!#O8%!~34!~#0!$Vd/!~#&=!z%'1JO3S=!,K<%=R!~#=!sX2!,KE%=SQ!w61!~#1!s[2!$as%=T!~#7_!~#4>!si'1K!~#/]O!~#>!+f#<2?!w8&O!#:{3!+f,%=U!~4@]!~47!tr+2<!~4&!s8/!~4+!s;3N!s;2p!%]z/!#>S~!#>S0!#Bb=!vM$!+gc1=U!#>=?!v@2=LQ=MO2!s$QQ!#3E1!#3p$?!#3p-^O3O!#3Y&d!#4G%!sU1@!sU/_O3S=!%_Q&S=WQ<!'s#15p+01b!#410b!#41>b!#410b!#41-!~t$XO!#41=b!#410b!#41;!+US$!s0$!#419`!sH+!+hw%=!%Qo04!t`&Q=P!s>0R!wt&!#4'%]!#4',!#P1$!#\\'<x!#n>+!#4'+SQ!#?P'!#474!#4'/!$Vu/!#4'%?!{c'1LO3S=!$_}%=Z!#4'<!sX2!#65$Q=[Q!w01!#4'0!s[2!%^5%=\!#4'6a!#4'3@!{j+M!#4'-!/F%;p!%q<%!#4'9A!w8&O!#4'3b!#4'%!$mV@_!#4'6!tr+2>!#4'%!s8/!#4''!s;3N!s;2p!%]s4!#45~!#45'!#4'=!vM$\!vM1=!$n>@!/H&:=!%k=%!~W$O2!s$S!s^$wQ2bQ<rQ<!&BU15p+01d!#3@0d!#3@>d!#3@0d!#3@-`O2S=!#y[?d!#3@0d!#3@;!'3^$!s0$!#3@9b!sH+!+bY$S=_!u#1!t`&Q=!%^I5!'BG$!s0$!#3@-EQ!#3F'12Q=6!#i<+!#3@+aQ!#@i'!#3L4!#3@-!$P90!#3@%A!zx'1NO3S=!++%%=`!#3@<!sX2!+u7%=aQ!w01!#3@0!s[2!'DG%=b!#3@6!+_?32B!{#+O!#3@-!z:$!#3@:!+_B<2C!w8&O!#3@3!+_H%=c!#3@?!+_K6!tr,2!+f%%!s80!#3@'!s;3N!s;2p!%VG/!#3J~!#3J0!#3@=!#U7%!#3@0c!#3@?!+`o?2B!#?2-aO3S=d!#M@2dO!#?u&!'muV<rQ=4g00omS=e!zI-5p+01fO1O2S=f!#3f+f!#3f%S=g!{X3C!sX-h!#3l+f!#3l-bO2S=iO2S=jO2S=k!sh-!#3r/!sm&l!#3u+f!#3u%S=mO2S=!/R{/p+01eO2S=o!~S&!+NG%=pO2S=q!sQ3dO2S=!#ug&!+b<%=sO2S=!,p$/!t~+uQ=_O2S=!%TZ-R!x%&S=w!#4;%aQ1VO2S=xO2S=yQ12Q!#NH$!#YR'=F!#j2+\O2S=zO2S={Q12Q!#w0$!#N8%!#4S3!#4G/!,~81j!z4'!|#$1PO3S=|O2S=!#aH$!#my%=~O2S>0!sa1q!sa5>1O2S>!sH$>1Q!wo$>3O2S>!'2Z8!sd35O2S>6Q19Q>!%P_$S>7O2S>8!#3t/e!#4b%S>9!#4e+D!|L+Q!#4e-!+:v$>:!#`a%>;O2S>!v#$!sx/b!#4n%S>=!}J6E!wq&!#4q4f!#4q$>>!#4q?cO2O3S>!%G;%S>!,D:$|!u+02!+c<%!s80!#4w'!s;3N!s;2p!%WW4!#5%~!#5%'!#4w&S>A!vV;!+f`1>>!#4z?!vI&B!vI'!$Vk$!#5$0D!#5$-cO3S>DO3S>!|4%!#5'&>!'s^&S>FQ=!zA$GO2S>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2Q=eQ=fQ=!w`$!#Ql$O4!s;$kQ>]!s/$hQ=jp!#mn'!sD&nQ>\!s/$lQ=mp!$4f'!sD&qQ>[!s/$oQ=pp!$Ti$!sA&tQ>Z!s/$rQ=sf{fz!s>&vQ>Y!s/$uQ=_fwfv!s>&yQ>X!s/$wQ=xfsfr!s>&QQ>W!s/$OQ=Pfofn!s>&EQ>V!s/$CQ=Dfkfj!s>&{Q>U!s/$FQ=zfgff!s>%<tQ>T!s/$rQ<sfcfb!s>&wQ>S!s/$uQ<vf_f^!s>&aQ>R!s/$_Q<`f[fZ!s>&dQ>Q!s/$bQ<cfWfV!s>&SQ>P!s/$QQ<RfSfR!s>%3;Q>O!s/$9Q3:g010HS>^!z6$!wf$_!y=$4Q1>O2S>`!#4?&[O2Q3!#3/'a!s/'!#|{'!sT$cg0110S>dg011LS>e!s}%f1O3pB0000i222HapB0122S>fQ>cQ>d!si'\!#Ay&pB1!sF$gQ!tg&!zh$hQ!t\,o!#C<$14Q1!-TG'S>!'V}%S>j!t#&!tO&o!tO,!tI'k!tI1p!tI3l!tI'AO2S>m!tI-A!tI,!+i9'S>!/7T%S>o!tI1A!tI5p!tI1B!tI3qf1g0120S>rg012Jg0130!w&'O2Q>`eS>sO1S>tQ>nf4Q!s3%uQ>if7!s3&vQ>ag013QS>wg0141S>xO1Q22Q>xO1g014]S>yQ1e!s3$5;S>z!s3+YS>{g016=S>|!s;'6hS>}g017GS>~Q>~g017gS?0g018GS?1Q1eg0192S?2Q1!'H+$S?3g019UQ?3O4g01:<S?4O7g01:\Q!t$&Q?0O2S?5g01;>f0f2Q>rQ1gg01<0S?6O!&5=$!s6$Pf0f2O2Q?6O3dg01=<!t7%f1O3O4S?7i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q39f0i267__arith!s<$6i277__sat53!s7$7i28!s7&1!s7$8i29!s7%49!s7$9i2:!s7&8!s7$:!s=';!s_&0!s7$;!se'<!s=&2!s7$<!t5%Q39eQ>_Q>bQ>fQ>gQ>hQ>jQ>kQ>lQ>mQ>oQ>pQ>qQ!xb$Q!x[$Q!xT$Q>wQ!xJ/Q!xE&Q!x@&Q>{!w4+>}Q!x+$Q?0Q!wz$Q!wj$=[g01>B!s6$!x,%>O2g01>eQ1UO!v~$Q?4O7Q?5Q?7!v~%!vr%!vi':f!u[%6!uD%!ua%!u~%!v2/!v#/!ut1:e!#4K%<Q>N!xs$!'Na%=eQ<BQ>M!s/$@Q<AfIfH!sR%>0Q>LQ=eQ=}Q=~fEfD!s>&4Q>K!s/$2Q>3fAf@!s>&<Q>J!s/$8Q>;!s/$6Q>7f9f8O4Q>9f=f0O1Q>:f0i2=3H!x>&=i2>3H46!}u$>!sq&@Q>IQ>=f<!sY%?!uv&=!sK%!sI$CQ>HQ>Af8!sI%B!sI6EQ>Gf5!s1$FQ=3f3!uD$1Q=!0RY%!s$Ui2?3H47!t2$?i2@3H45!s3$@f0O!s0%>i2A3H44!s3$A!s=+@i2B3H42!s3$B!s=+Ai2C3H38!s3$Cf2O5i2D3H43!s7$Di2E3H4!#51$Ef3!s[&Bi2F3H31!s3$F!s[%G3H4!s7%G!sr&1!sT&E!sM/H3H39!s7$Hi2I3H3!w>%I!sT+C!sT/J3H3!uc%Ji2K3H3!uL%K!sT+I!sT/L3H3!s=%Li2M3H3!u;%M!sT+K!sT&!us'Mi2N2H!uT%N!sj%O3H3!vB%Oi2P3H2!t{%P!sj+F!sT/Q3H3!se%Qi2R3H2!t{%R!sT+P!sT/S3H2!w/%Si2T3H2!sJ%T!sT+R!sT/U3H2!v;%Ui2V3H2!uD%V!sT+T!sT/W3H2!v;%Wi2X3H2!wR%X!sT+V!sT/Y3H2!u\%Yi2Z3H1!u\%Z!sT+X!sT/[3H2!u\%[i2\3H1!u\%\!sT+Z!sT/]3H1!u\%]i2^3H1!sJ%^!sT+\!sT/_3H1!u\%_i2`3H1!u\%`!sT+^!sT/a3H1!u\%ai2b3H1!u\%b!sT+`!sT/c3H1!u\%ci2d2H!u[%d!sS+b!sS/e3H1!u[%ei2f2H!uZ%f!sS+d!sS/g2H!uY%gi2h2H!sH%h!sR+f!sR/i2H!uW%ii2j2H!uV%j!sR+h!sR/k2H!uU%ki2l2H!uT%l!sR+j!sR/m2H!uS%m!s+$1!sL+l!sL&0O5Q1!/w+61MfFO!&ly$MfE!s0%!/w4-1Mf?!sF+=!sF&!#U]$Mf:!s@+9!s0+8!s0+7!s0+6O!'gX31Mf3!st&!/v}93!/3<$!u-$36Q1Mf<O!0/<U!#{{15Q1!/wt&!/w}'27Q3=O5S?8O4S?9O1S?!/P_$Q?:!#g$8Q!sL%;O!s9$?;!#Sl$!04|+!sp%<O2S?=O!#g-9!sj&!,p9%?>!#g$-M!04e+!sq%!wJ+Q1P!s?-O!'Uz0?!+Hp%?<!u,5RQ1S!sy0@!tG&@!#fx,!0=j$!t-4MQ1X!tD=1Y!s~0!#GZ%?A!#gT,!0=j$!s~7^!s<8_!s<8`!s<8a!th>b!th0!,g9%?!-nF3Q1f!sO-!#W~'!sP$!&SnD!0=j$!tS=j!s@$!0<%'!tZ%CO3S?!%+O%?D!#im8!sU%!sP$!%{R$Q?EQ!yg1!#\2+!sS-!%xh%?!-\,3Q??!#i[/fefdQ1k!'Mn$Q26!s/'7Q28!s2&14Q3KO5O5S?G!0=N0!sF%?GO4S?HO!#j19!zI$!#j/6ffQ1z!sj-O!#\B1Q1N!sD-!#\K$?!/Ca<Q?!%xL3!x@0!tJ4}!tJ<?!/C0<!t45!#Z-+!001+Q23!x|/3S?!$6P2?!$6P'!0=N$!yR/O2!s$Se!#8B$i2n6g_str!#8R$ni2o5g_msg!s5$oi2p5g_err!s5$pi2q6g_seek!s6$qi2r6g_skip!s6$ri2s7g_reset!s7$si2t:!t,$ategy!s:$ti2u7g_leve!#9^$ui2v6g_pas!s[%vi2w5g_eo!#;K$wi2x7g_star!sF%xi2y7g_again!s7$yi2z5g_how!s5$zi2{6g_jun!tt%{i2|8g_direc!sh%|i2}5g_ou!s5%}i2~4g_!st&~i306g_wan!sD$30i316g_siz!vQ$31i32!t}$th!s6$2i334g_fd!s4$3i346g_mod!sT%4i353g_x!s3$5i36!v^$l!uQ$36!0$lNf1f0OHi371gn300011370101H113613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12nf0O1Q11!t=%g01?C!s1%!#SJ$5O4!yJ&!u2$7i382IS!s2$8i392D!s2%9i3:3pt!yG$3:o").
Qed.

(** What a wrapper keeps of the entry handle [g0] in a handle [g'] ([w_ok] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v): the API invariant,
    the mode (writing), the fd, no more position used, and [x.pos] not lowered. *)
Definition w_okA {ptr DS IS : Type} (g0 g' : gzst ptr DS IS) : Prop :=
  api_ok (Some g') /\ g_mode g' = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g' = g_fd g0 /\ gz_used g' <= gz_used g0
  /\ x_pos (g_x g0) <= x_pos (g_x g').

(** What an internal call gives back keeps [w_okA] ([w_ok_back] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzFlush.v). *)
Lemma w_ok_backA : forall {ptr DS IS : Type} (g0 g g' : gzst ptr DS IS),
  w_okA g0 g -> fresh_ok g' -> msg_ok g' -> out_ok g' -> w_back g g' -> gz_used g' <= gz_used g0 ->
  x_pos (g_x g) <= x_pos (g_x g') ->
  ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm g') <> 0 -> in_off g' = 0) -> w_okA g0 g'.
Proof.
  intros ptr DS IS g0 g g' (Hapi & Emd & Hmw & Efd & Hu & Hx) Hfr Hmsg Hout (Emd' & Efd' & Hsr & Hsi & Hsw) Hu' Hx' Hfb.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa (eq_trans Emd Hmw)) as (_ & Hroom & Hsrc0 & _ & _ & Hflat & Hsz0).
  destruct (Hsr Hsrc Hroom) as [Hsrc' Hroom'].
  split; [apply api_of_wA; [rewrite Emd', Emd; exact Hmw | exact Hfr | exact Hmsg | exact Hout | exact Hsrc'
                          | exact Hroom' | exact (Hfb Hflat) | exact (Hsi Hsrc0) | exact (Hsw Hsz0)]|].
  split; [rewrite Emd'; exact Emd|]. split; [exact Hmw|]. split; [rewrite Efd'; exact Efd|]. split; lia.
Qed.

(** A model [ret] bound to a continuation is the continuation's run (mbind on mret computes). *)
Lemma implMA_mret_bind : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (obs : Model -> Model -> Prop) {St A B : Type} (a : A) (k : A -> @M St B) (s : St)
    (Q : B -> St -> config -> Prop) (c : config),
  implMA bsegs node nstep obs (k a) s Q c -> implMA bsegs node nstep obs (mbind (mret a) k) s Q c.
Proof. intros nstep obs St A B a k s Q c H. exact H. Qed.

(** sext.w of a register holding a C int's word ([addiw] reads it as [v mod 2^64]; [sextw_c2w] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzPuts.v). *)
Lemma swrap32_mod64 : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  change 18446744073709551616 with (2 ^ 64). rewrite (Z.mod_eq v (2 ^ 64)) by lia.
  replace (v - 2 ^ 64 * (v / 2 ^ 64) + 2 ^ 31) with ((v + 2 ^ 31) + (- (2 ^ 32 * (v / 2 ^ 64))) * 2 ^ 32) by lia.
  rewrite Z_mod_plus_full. rewrite (Z.mod_small (v + 2 ^ 31)) by lia. lia.
Qed.

(** [w_okA] of the entry handle is a step of no bytes. *)
Lemma w_ok_stepA : forall {ptr DS IS : Type} (g0 g' : gzst ptr DS IS), w_okA g0 g' -> gz_step (Some g0) (Some g') 0.
Proof.
  intros ptr DS IS g0 g' (_ & Emd & _ & Efd & Hu & Hx). split; [intros E; discriminate|].
  intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-. split; [exact Emd|]. split; [exact Efd|]. lia.
Qed.
