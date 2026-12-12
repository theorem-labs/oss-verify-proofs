(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 488 of its 602 lines of code are new or changed and 565 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzM/MDriver.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(** * GzM.MDriver — the driver's part of the gz model side on GSt

    The source's [Spec.ModelInv] proves its program model safe from its allocator invariant, which no file
    action changes.  On [GzSt.GSt] the model side's assertion [MOwn.own_g] also says that the ghost IS lps's fd
    table and file system, and the driver's [read_all] opens, reads and closes the input file with system calls
    the ghost does not follow.  So the driver is re-done here with three assertions:
    - [own_g X]: the ghost equals lps (what the harness's file actions need);
    - [own_rd X k p]: the same, but for read_all's fd [k] on the input file [p] (a [FdFile p off] or a [FdDir]
      that the ghost lacks); its close gives [own_g] back;
    - [own_w X]: no file facts (after a failed read_all, which leaves its fd open, and after the harness).
    The stdio parts are [MStdio]'s lemmas at these assertions.  read_all leaves the ghost alone ([own_rdk],
    [MOwn.own_k]), so the harness gets the ghost the program started with: lps's starting fd table [md_fds0].
    The harness enters as the hypothesis [Hrun] ([own_g] at that table before, [own_w] after, both up to leaked
    blocks), at forced_only ([MSafeFO.mspec_fo]): under the full [nstep], mkstemp's open may answer an injected
    errno, and gzopen may then read-open a nonempty file (GzSt's open guard).  [prog_g_model_ok] is
    [prog_model_ok] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v for [GzInst.GzProg.prog_g], at [nstep_fo]; it takes the harness's premise [fsinv] of
    the input file system (at the instance, GzSt's two named premises on the temp file's name).  read_all's input
    is bytes, which [Hrun] takes of the payload. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout Vdso.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MStdio MOwn MSafeFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MDriver () := KReplay.lz_vm "##Z<C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4Spec5MSafe4assnI!s|m6Driver8diag_msg00!u%i3GzM7M!t'%7!t'$ok!v't5mspecI47Corelib4Init9Datatypes4unit!uGk!tE&onad1M!syoStdio>stderr_fprintf!t-t<pieces_usage!t+tB!t+&cannot_open!t2tA!t2&read_error!t1t=!wK'writeC46Stdlib5Lists4List6concat!z0,7Numbers7BinNums1Z!z-q!tf$:!uq&oom!z7u!t&&too_big!t-t@!t-&short_hdr!z;}fg_overrun!~p=list00K!#6>}1!#6>l6M!va%!~z1_RK!uU+!zY%7ListDef6Forall02C5!zy&6ZArith6BinInt1Z2lt!wFn6Prelim7zlength!tD<3powK!|A?2!sD=8positive!sKI3!sKG1!uzu3strK!#37&7Strings6!s-%6s!s,$02!sG45Ascii5ascii01K!zt<bool!sFD2!tNC!sg>!{}$2!sFB1C!sF;3app!sc25Logic2eq01!}D<:comparison00K!sLG!{@44Znat5Nat2Z9is_nonneg!tv<6!zgB2le!zf@1!s`<6of_nat!sF<>pow_po!tp'I!vK74True00!sj<:pow!uX'!sJ;7!vK%eI!xz'9micromega:ZM!s1';!s\%!{`$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!}&-!st;3Op205!spE7!sIE1!zZ>N!}t?unit!~\>6opti!|k$!v]<B!v2&C!ym@CZ!sT$Checker_soundI!#4c@0I!#3=:0!t:A=!t:0C!zc<4f!yN$!t3'!#;w81!#>O~2!t'~03!t'~04!#@Ys?!#H0/_R!w~6;ZifyClasses;rew_iff_rev!z}<3na!#:Z>!sE$1!t7B5mkrelC!zJ78!tN%fl!siEappI!tU@!#6i@!zD~g05!t'~06!t'~07C!t't6s_diag".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ------------------------------------------------------------------------- *)
(* lps's fd table                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma md_bv_eqb_refl : forall a : word, bv_eqb a a = true.
Proof. intros a. apply bv_eqb_eq. reflexivity. Qed.

Lemma md_remove_remove : forall fds k, fd_remove (fd_remove fds k) k = fd_remove fds k.
Proof.
  intros fds k. unfold fd_remove. induction fds as [|[k0 e0] r IH]; cbn [List.filter fst]; [reflexivity|].
  destruct (bv_eqb k0 k) eqn:E; cbn [negb]; [exact IH|]. cbn [List.filter fst]. rewrite E. cbn [negb]. f_equal. exact IH.
Qed.

Lemma md_insert_insert : forall fds k e e', fd_insert (fd_insert fds k e) k e' = fd_insert fds k e'.
Proof.
  intros fds k e e'. change (fd_insert (fd_insert fds k e) k e') with ((k, e') :: fd_remove ((k, e) :: fd_remove fds k) k).
  change (fd_insert fds k e') with ((k, e') :: fd_remove fds k). f_equal.
  unfold fd_remove at 1. cbn [List.filter fst]. rewrite md_bv_eqb_refl. cbn [negb].
  fold (fd_remove (fd_remove fds k) k). apply md_remove_remove.
Qed.

Lemma md_remove_absent : forall fds k, fd_lookup fds k = None -> fd_remove fds k = fds.
Proof.
  intros fds k. unfold fd_remove. induction fds as [|[k0 e0] r IH]; intros H; cbn [List.filter fst]; [reflexivity|].
  cbn [fd_lookup] in H. destruct (bv_eqb k0 k) eqn:E; [discriminate|]. cbn [negb]. f_equal. exact (IH H).
Qed.

Lemma md_remove_insert : forall fds k e, fd_lookup fds k = None -> fd_remove (fd_insert fds k e) k = fds.
Proof.
  intros fds k e H. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k).
  unfold fd_remove at 1. cbn [List.filter fst]. rewrite md_bv_eqb_refl. cbn [negb].
  fold (fd_remove (fd_remove fds k) k). rewrite md_remove_remove. exact (md_remove_absent fds k H).
Qed.

(** [diag_ok] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v. *)
Definition diag_ok (d : diag_msg) : Prop :=
  match d with
  | DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32
  | _ => True
  end.

(** A diagnostic writes stderr only: it keeps any assertion. *)
Lemma s_diag_R : forall {St} (R : @assn St) d,
  diag_ok d -> mspec R (s_diag d) (fun _ => R).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MDriver ()) [] "##gSp%1p%2p'2p200g0000f0O1g001FS10g002cS11f0O1Q10Q!s0%g004=S12f5g005TS13f4Q!sS$64f6Q13O2f1g007GS14f6g008gS15f0O1O2Q!s9&:ES16!s91;iS17!s9%g00=LS18!t1$>kS19g00?FS1:g00?dO2S1;!s_%5g00A@S1<O2Q18f5Q19Q!sL$B`O2S1=!s=3DBO2S1>O2i201di215argv0i221pn0112000071012110122!s'$0!s#&Q13f5pB0000O5i232HdpB1123!uf$EfS1?Q1:O1Q11g00FF!uC$1g00GcS1@f6f5Q15f!s9%IES1AQ!sW+!s-%g00IfS1Bg00JBS1CQ1:f0!v,$K\S1Dg00L9S1Eg00LWS1Fg00M<S1GO1O1S1HQ1EQ!s;%aS1IQ!s%,!sG$!sK%JO1S1KO1S1LO2S1MO2pB0122S1Ng00NFS1Og00O\S1Pg00P=S1Qg00P\S1Rg00Q<S1SQ1RQ!s+&!s%%SO8S1TQ1PQ1Q!s:+!sI6U!sI-S!s%-!sI-V!sl1R!sI4!si1!sF5S1W!sI'!tw6!sI&X!sI-!tW2!sI'Yg00Q\S1ZO2S1[O2!s$-1g00R=S1\!w|-R]S1]!x9&!s>+Q!s95f!s3/g00S=S1^Q1:Q1O!tb$Y!vA4!s/0!uv,!uM3!sF6!uM2!v^=R!sf<!sF7Z!v'1!uF$:!z9%!z'$F!z--!ux'O3S1_O3S1`!s8$!uu%O1S1aO3S1bO3S1cO3S1dO3g00SZS1eg00T4S1fg00T!wK$gQ!|>/N!v{,dQ!sB=c!sB4f1Q1bg00U@g00UeS1hQ1:f1O2S1iO1S1jg00VES1kg00VaS1lg00W?S1mQ!sF%nO2S1og00W_S1pQ1HQ!|X%qQ1BQ1lQ1HO2S1rQ1k!s4$LO2!s?'!|z$1000S1s!s/'t!sN'!s\$ug00XGS1vg00XcS1w!t,%f1O3!#3|$i242Ha!}h$4S1xQ1uQ1v!si'MO2S1y!t$%pB1!sI$zQ!tr&!we%!s%/!#3<%{!~x'|O1S1}O2S1~Q!u6,}!u6,D!so$}O2S20!uA+21!s/'2!t\'!u+%}!u+,!t~&23!t~0!sk,!t{&24f1Q1eQ!xb$YG!v5'O2Q1reS25O1S26Q21f4Q!s3%7Q1s!z:$]g00YhS28!#6H$28!|j$ZT!xH&g00[2S29!}''[Pg00\4S2:!s8'\_S2;Q13Q13g00]>S2<g00]^S2=Q!sL&Q!sG'Q!sB$^BS2>!#9I$^m!tS$GO2S2?g00_PS2@g00`7S2A!sI%`ZS2B!sL$HO2S2Cg00a=S2DQ1|O1O3O4g00a[S2EO7g00b;Q13O1Q!tK9Q!tF$Q2?Q2@Q!t/$Q2CQ2DQ1K!|w$2FO4Q2EO7O8g00b]!sj,<O2S2Gg00c?f0f2Q!|s$d1S2HQ1R!vE$dQQ2Hg00dkf0f!w@$RO3dg00eW!u4$lf!t|$S2Ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xy$8!sr$Bf0!xr$Q1Bf1!|+-!x|$8f0Q1mQ!}S%9O2O1f8O2i297__arith!s}$9S2Ji2:6__sat4!s9$:i2;!s6%2!s6$;i2<!s6%1!s6$<!s<'=!s<%3!s6$=!sb'>4cstr!s4$>!{^$n!|f%2Ke!s5$C!yi&!s<&Le!#4#2`Q1aQ1gg00f6!s?-O2S2MO6!s$+4!v#$3!s+$!#B=%!#>y-fW!#>y$Q!#>t&6f!s4$!t:1O!#<a6!#;S/2N!#7v3R!sI3O!#9i9!sI-P!sI$X!#:@+!s~&V!#:+9!sa-Q!sU$Q!tx1!sO7R!#9p9!sI-S!tO-R!#;/9!sU-!#?x$W!tO'[O2S2U!#:[/!s$5!#=UA!#=hBQ1_Q1aO3S2VO3S2WO3S2XO3S2Y!#:B<2X!sB>W!#:^62VQ1jQ1oQ1qQ1tQ1xQ1zQ1~Q22Q23Q24Q26Q21Q!#5v$2J!{H-<i2?!{^%0!s6$?!{z/!sN->Q2KeQ!{E6_!{E%Q!{3,S2Z!{6,i2@4path!s4$@!{>5h4!{>27!{><!yy%!z\%!z?5!#Cf/!xh4[!xh,!zb0!sX5!sU$\!s~-!yE%[!s+-R!s2,!z:+!y^D!yb%!xe%!v?/!v7/1g00iQO1g00jnS2]f4f3Q1;g00lOS2^Q1BQ1mg00m:S2_Q!s%Xg00mY!#Bk&!s$AS2`O1S2aQ1M!#>1%E!#J]&!#>a&2b!#5M%cg00n8S2dQ1:!#7r$Q1:f0i2A1x!uX$A!s9%!#;C$n]Q1Bf1f0O2O1i2B1y!sJ$B!sP%S2eQ2aQ2bg00o;S2fg00o`S2g!t&':Q1m!s%$:f0!t''!s1,2gQ1e!sK%!#PI$!s|'hQ2`Q2b!sD&2bO2O<Q1M!s%$!sW%!uA$iO<!|U/f2Q1vQ1uf2f0f1O2i2C1!#BN$CS2jQ1uQ1ypB1!s5$kf3!#?o%lQ1sQ1]Q!#?g010?S2m!~#&!#?c$!#=iAB!ty'Q2@Q!#=^'Q2GQ2I!}N$5!s+$6!s+$7Q2cf!}}%9!}}-?i2D2z!#;f$D!~C/O4!yh%!#<C$Q1;!#5E$MO2!#:y+!s<$!s:%!zp'!zf$10]!}k%!za$<!}gV!s8%!#8]%!#7@$!s+$!#7{-!#9@2!#8u'!#K~6!sF4[!}A@!#7}R!#<L,!#;~5!#3?%n!td-!sI8!u+1S!sF<S!sFK!ul2S2o!vc$!s+%nQ1!#<1:!su'Z!v95S2p!un0!#QE7S!u:8!uW6!w`0!sF%!xQ&!#75$U!tr4R!t+/!sx&!yI%!#7m-!wN2!tR4T!t+-!#7j$\!ud7!ur2Q1_O3S2q!#=K%rO3S2sO3S2tO3!#=+=t!sB>s!sB52pQ2r!s=6q!#<;3!#8w+!},%2!sy$!#8h%=Q!#8c&!#8LH`!#89<uO1S2v!#89/JO1S2w!#5l%xQ!#8&2!#7}+2eQ2vQ2wQ2fQ!#7LKhQ2uQ2w!#74&w!#74,!#7%82jQ2kQ!#6X7Q!#6SVw!#6SKx!#6S6!#6M6S2y!#6P0=!#6P7=!#6P83W!xI->Q!sr3>!sr8>!sr3!#c9,11211112@!s'$01!s$%!#?Q$2f3Q13f2g0154f3!#L0$3f!#TN%O5e!#@+,0i2E1R!s1$Ei2F2St!s2$Fo").
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The three assertions                                                      *)
(* ------------------------------------------------------------------------- *)

Definition gso (g : GSt) : stdout_st := ps_so (gs_p g).
Definition sso (so : stdout_st) (g : GSt) : GSt := set_p (set_so_ps so (gs_p g)) g.
Lemma gso_sso : forall v s, gso (sso v s) = v. Proof. reflexivity. Qed.

Lemma OWN_weaken : forall X (G G' : PState -> Model -> Prop) p mo,
  (G p mo -> G' p mo) -> OWN X G p mo -> OWN X G' p mo.
Proof. intros X G G' p mo HG [H1 [H2 H3]]. split; [exact H1|]. split; [exact H2| exact (HG H3)]. Qed.

Lemma md_KL_fds : forall L pbrk mo mo',
  KL L pbrk mo -> (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) -> minv mo' -> m_halted mo' = None ->
  KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hvk Hmi Hh. injection Hvk as Hvm Hk. destruct K.
  constructor; try (rewrite Hvm); auto. eapply KLV_vm; eassumption.
Qed.

(** OWN after a node that keeps the vm maps and the kernel build, with any frame predicate shown at the new
    model. *)
Lemma OWN_after_node : forall X G G' p mo n rsp mo' evs,
  OWN X G p mo -> nstep n mo rsp mo' evs -> nsafe n mo -> (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) ->
  G' p mo' -> OWN X G' p mo'.
Proof.
  intros X G G' p mo n rsp mo' evs [(L & Hc & HK & Hi) [Hnd HG]] Hst Hsafe Hvm HG'.
  destruct (minv_preserved n mo rsp mo' evs (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hsafe Hst) as [Hh' Hmi'].
  split; [|split; [exact Hnd| exact HG']]. exists L. split; [exact Hc|]. split; [eapply md_KL_fds; eauto| exact Hi].
Qed.

Lemma OWN_minv : forall X G p mo, OWN X G p mo -> minv mo /\ m_halted mo = None.
Proof. intros X G p mo [(L & _ & K & _) _]. split; [exact (kl_minv _ _ _ K)| exact (kl_halt _ _ _ K)]. Qed.

(** No file facts. *)
Definition Gw : PState -> Model -> Prop := fun p _ => so_ok (ps_so p).
Lemma frame_ok_Gw : frame_ok Gw.
Proof. intros s s' mo mo' _ Hso _ H. unfold Gw in *. rewrite Hso. exact H. Qed.

Definition own_w (X : list bptr) : @assn GSt := fun s mo => OWN X Gw (gs_p s) mo.

Lemma own_g_w : forall X s mo, own_g X s mo -> own_w X s mo.
Proof. intros X s mo H. eapply OWN_weaken; [| exact H]. intros (H1 & _). exact H1. Qed.

Lemma own_w_so : forall X s mo, own_w X s mo -> so_ok (gso s).
Proof. intros X s mo H. exact (OWN_G _ _ _ _ H). Qed.
Lemma own_w_set_so : forall X s mo v, own_w X s mo -> so_ok v -> own_w X (sso v s) mo.
Proof. intros X s mo v H Hv. unfold own_w, sso in *. cbn [gs_p set_p]. eapply OWN_other; [exact H| reflexivity| reflexivity| exact Hv]. Qed.

Lemma own_g_so : forall X s mo, own_g X s mo -> so_ok (gso s).
Proof. intros X s mo H. exact (proj1 (OWN_G _ _ _ _ H)). Qed.
Lemma own_g_set_so : forall X s mo v, own_g X s mo -> so_ok v -> own_g X (sso v s) mo.
Proof.
  intros X s mo v H Hv. unfold own_g, sso in *. cbn [gs_p gs_fds gs_fs set_p].
  destruct (OWN_G _ _ _ _ H) as (_ & E1 & E2).
  eapply OWN_other; [exact H| reflexivity| reflexivity|]. split; [exact Hv| split; assumption].
Qed.

(** read_all's fd [k] on [p]: the ghost's table plus that entry, which the ghost's table lacks. *)
Definition Grd (F : list (word * FdEntry)) (FS : Fs.Fs) (k : word) (p : path) : PState -> Model -> Prop :=
  fun q mo => so_ok (ps_so q) /\ fd_lookup F k = None /\ m_fs mo = FS
              /\ exists e, (e = FdDir \/ exists off, e = FdFile p off) /\ m_fds mo = fd_insert F k e.

Lemma frame_ok_Grd : forall F FS k p, frame_ok (Grd F FS k p).
Proof.
  intros F FS k p s s' mo mo' _ Hso (E1 & E2 & _) (H1 & H2 & H3 & e & He & H4). unfold Grd. rewrite Hso.
  split; [exact H1|]. split; [exact H2|]. split; [congruence|]. exists e. split; [exact He| congruence].
Qed.

Definition own_rd (X : list bptr) (k : word) (p : path) : @assn GSt :=
  fun s mo => OWN X (Grd (gs_fds s) (gs_fs s) k p) (gs_p s) mo.

Lemma own_rd_w : forall X k p s mo, own_rd X k p s mo -> own_w X s mo.
Proof. intros X k p s mo H. eapply OWN_weaken; [| exact H]. intros (H1 & _). exact H1. Qed.

Lemma own_rd_perm : forall X Y k p s mo, Permutation X Y -> own_rd X k p s mo -> own_rd Y k p s mo.
Proof. intros X Y k p s mo HP H. unfold own_rd in *. eapply OWN_perm; [exact HP| exact H]. Qed.

(** [own_rd] at a fixed ghost: read_all leaves the ghost alone, so the harness gets it back as it was. *)
Definition own_rdk (X : list bptr) (k : word) (p : path) (F : list (word * FdEntry)) (FS : Fs.Fs) : @assn GSt :=
  fun s mo => own_rd X k p s mo /\ ghost_is F FS s.

Lemma own_rdk_w : forall X k p F FS s mo, own_rdk X k p F FS s mo -> own_w X s mo.
Proof. intros X k p F FS s mo [H _]. exact (own_rd_w _ _ _ _ _ H). Qed.

Lemma own_rdk_perm : forall X Y k p F FS s mo, Permutation X Y -> own_rdk X k p F FS s mo -> own_rdk Y k p F FS s mo.
Proof. intros X Y k p F FS s mo HP [H HG]. split; [exact (own_rd_perm _ _ _ _ _ _ HP H)| exact HG]. Qed.

(** lps's fd table at the start (State.init_model): the three channels. *)
Definition md_fds0 : list (word * FdEntry) :=
  [(Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
   (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2))].

Lemma own_w_perm : forall X Y s mo, Permutation X Y -> own_w X s mo -> own_w Y s mo.
Proof. intros X Y s mo HP H. unfold own_w in *. eapply OWN_perm; [exact HP| exact H]. Qed.

(* ------------------------------------------------------------------------- *)
(* The driver's allocator under each assertion                               *)
(* ------------------------------------------------------------------------- *)

Lemma drv_malloc_w : forall X n, 0 <= n ->
  mspec (own_w X) (drv_malloc_g n)
        (fun r s mo => match r with Some p => own_w (p :: X) s mo /\ n < 2 ^ 63 | None => own_w X s mo end).
Proof.
  intros X n Hn. unfold own_w, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun _ _ => OWN X Gw)
           (fun r _ _ s mo => match r with Some p => OWN (p :: X) Gw s mo /\ n < 2 ^ 63 | None => OWN X Gw s mo end)).
  intros F FS. apply raw_malloc_spec_c; [apply frame_ok_Gw| exact Hn].
Qed.

Lemma drv_free_w : forall X p, mspec (own_w (p :: X)) (drv_free_g p) (fun _ => own_w X).
Proof.
  intros X p. unfold own_w, drv_free_g.
  apply (mspec_lift (raw_free p) (fun _ _ => OWN (p :: X) Gw) (fun _ _ _ => OWN X Gw)).
  intros F FS. apply raw_free_spec_c. apply frame_ok_Gw.
Qed.

Lemma drv_malloc_rd : forall X k p n, 0 <= n ->
  mspec (own_rd X k p) (drv_malloc_g n)
        (fun r s mo => match r with Some q => own_rd (q :: X) k p s mo /\ n < 2 ^ 63 | None => own_rd X k p s mo end).
Proof.
  intros X k p n Hn. unfold own_rd, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun F FS => OWN X (Grd F FS k p))
           (fun r F FS s mo => match r with Some q => OWN (q :: X) (Grd F FS k p) s mo /\ n < 2 ^ 63
                                            | None => OWN X (Grd F FS k p) s mo end)).
  intros F FS. apply raw_malloc_spec_c; [apply frame_ok_Grd| exact Hn].
Qed.

Lemma drv_free_rd : forall X k p q, mspec (own_rd (q :: X) k p) (drv_free_g q) (fun _ => own_rd X k p).
Proof.
  intros X k p q. unfold own_rd, drv_free_g.
  apply (mspec_lift (raw_free q) (fun F FS => OWN (q :: X) (Grd F FS k p)) (fun _ F FS => OWN X (Grd F FS k p))).
  intros F FS. apply raw_free_spec_c. apply frame_ok_Grd.
Qed.

Lemma drv_malloc_rdk : forall X k p n F FS, 0 <= n ->
  mspec (own_rdk X k p F FS) (drv_malloc_g n)
        (fun r s mo => match r with Some q => own_rdk (q :: X) k p F FS s mo /\ n < 2 ^ 63
                                    | None => own_rdk X k p F FS s mo end).
Proof.
  intros X k p n F FS Hn. unfold own_rdk, own_rd, ghost_is, drv_malloc_g.
  apply (mspec_lift (raw_malloc n) (fun F' FS' q mo => OWN X (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS))
           (fun r F' FS' q mo => match r with
                                 | Some b => (OWN (b :: X) (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS)) /\ n < 2 ^ 63
                                 | None => OWN X (Grd F' FS' k p) q mo /\ (F' = F /\ FS' = FS)
                                 end)).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_malloc_spec_c; [apply frame_ok_Grd| exact Hn]|].
  intros [b|] q mo H.
  - destruct H as [H1 H2]. split; [split; [exact H1| exact HE]| exact H2].
  - split; [exact H| exact HE].
Qed.

Lemma drv_free_rdk : forall X k p q F FS, mspec (own_rdk (q :: X) k p F FS) (drv_free_g q) (fun _ => own_rdk X k p F FS).
Proof.
  intros X k p q F FS. unfold own_rdk, own_rd, ghost_is, drv_free_g.
  apply (mspec_lift (raw_free q) (fun F' FS' r mo => OWN (q :: X) (Grd F' FS' k p) r mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' r mo => OWN X (Grd F' FS' k p) r mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_free_spec_c; apply frame_ok_Grd|]. intros a r mo H. split; [exact H| exact HE].
Qed.

Lemma drv_free_g_spec_k : forall X p F FS, mspec (own_k (p :: X) F FS) (drv_free_g p) (fun _ => own_k X F FS).
Proof. intros X p F FS. exact (g_raw_free_spec_k X p F FS). Qed.

Lemma drv_malloc_g_spec : forall X n, 0 <= n ->
  mspec (own_g X) (drv_malloc_g n)
        (fun r s mo => match r with Some p => own_g (p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end).
Proof. intros X n Hn. exact (g_raw_malloc_spec X n Hn). Qed.

Lemma drv_free_g_spec : forall X p, mspec (own_g (p :: X)) (drv_free_g p) (fun _ => own_g X).
Proof. intros X p. exact (g_raw_free_spec X p). Qed.

(* ------------------------------------------------------------------------- *)
(* read_all                                                                  *)
(* ------------------------------------------------------------------------- *)

Definition rd_inv (X : list bptr) (k : word) (p : path) (F : list (word * FdEntry)) (FS : Fs.Fs)
    (st : @rd_st bptr) : @assn GSt := fun s mo =>
  own_rdk (rd_buf st :: X) k p F FS s mo
  /\ Forall (fun b => 0 <= b < 256) (rd_content st)
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists j, (j <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat j)).

Definition rd_meas (st : @rd_st bptr) : nat := Z.to_nat (MAX_INPUT + 1 - zlength (rd_content st)).

Lemma md_zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

(** The input read is bytes. *)
Lemma md_u8s_bytes : forall bs, Forall (fun b => 0 <= b < 256) (u8s_of_bytes bs).
Proof.
  intros bs. unfold u8s_of_bytes. apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (x & <- & _).
  pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

Lemma md_forall_skipn : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|a l]; [constructor|].
  inversion H as [|? ? _ Hl]; subst. cbn [skipn]. exact (IH l Hl).
Qed.

Lemma md_pow2_le_1024 : forall j, (j <= 10)%nat -> 2 ^ Z.of_nat j <= 1024.
Proof. intros j Hj. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma md_lookup_insert_same : forall fds k e, fd_lookup (fd_insert fds k e) k = Some e.
Proof. intros fds k e. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k). cbn [fd_lookup]. rewrite md_bv_eqb_refl. reflexivity. Qed.

(** A read of read_all's fd that returned data keeps [own_rd]: lps moves the fd's offset. *)
Lemma own_rd_after_data : forall X k p s mo n rsp mo' evs q off off',
  own_rd X k p s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  fd_lookup (m_fds mo) k = Some (FdFile q off) ->
  mo' = with_fds (fd_insert (m_fds mo) k (FdFile q off')) mo ->
  own_rd X k p s mo'.
Proof.
  intros X k p s mo n rsp mo' evs q off off' H Hst Hsafe Hlk Emo.
  pose proof (OWN_G _ _ _ _ H) as (H1 & H2 & H3 & e & He & H4).
  eapply OWN_after_node; [exact H| exact Hst| exact Hsafe| subst mo'; reflexivity|].
  rewrite H4, md_lookup_insert_same in Hlk. injection Hlk as Ee. subst e.
  destruct He as [E|(off0 & E)]; [discriminate E|]. injection E as -> _.
  split; [exact H1|]. split; [exact H2|]. split; [subst mo'; exact H3|].
  exists (FdFile p off'). split; [right; exists off'; reflexivity|]. subst mo'. cbn [m_fds with_fds].
  rewrite H4. apply md_insert_insert.
Qed.

Lemma own_rdk_after_data : forall X k p F FS s mo n rsp mo' evs q off off',
  own_rdk X k p F FS s mo -> nstep n mo rsp mo' evs -> nsafe n mo ->
  fd_lookup (m_fds mo) k = Some (FdFile q off) ->
  mo' = with_fds (fd_insert (m_fds mo) k (FdFile q off')) mo ->
  own_rdk X k p F FS s mo'.
Proof.
  intros X k p F FS s mo n rsp mo' evs q off off' [H HG] Hst Hs Hlk Emo.
  split; [exact (own_rd_after_data X k p s mo n rsp mo' evs q off off' H Hst Hs Hlk Emo)| exact HG].
Qed.

Variable rstage : Z.

(** [read_loop_body_spec] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v, under [own_rd]. *)
Lemma read_loop_body_spec_g : forall X k p F FS fd path st,
  zlength path < 2^32 -> 0 <= fd -> Z_to_bv 64 fd = k ->
  mspec (rd_inv X k p F FS st) (read_loop_body io_g drv_malloc_g drv_free_g rstage fd path st)
        (fun r s mo => match r with
                       | inl st' => rd_inv X k p F FS st' s mo /\ (rd_meas st' < rd_meas st)%nat
                       | inr RdExit => exists X', own_w X' s mo
                       | inr (RdDone buf content) => own_rdk (buf :: X) k p F FS s mo /\ zlength content <= MAX_INPUT
                                                     /\ Forall (fun b => 0 <= b < 256) content
                       end).
Proof.
  intros X k p F FS fd path st Hpath Hfd Hk. unfold read_loop_body.
  eapply mspec_bind with
    (Q1 := fun g s mo => match g with
                         | None => exists X', own_w X' s mo
                         | Some st1 => rd_inv X k p F FS st1 s mo /\ rd_content st1 = rd_content st
                                       /\ zlength (rd_content st) < rd_cap st1
                         end).
  { apply mspec_if_pre.
    - apply mspec_if_pre.
      + eapply mspec_seq; [eapply mspec_pre; [apply (s_diag_R (own_rdk (rd_buf st :: X) k p F FS) DTooBig I)|]|].
        { intros s mo [[[Ho _] _] _]. exact Ho. }
        intros _. apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho).
      + apply mspec_pointwise. intros s0 mo0 [[(Ho0 & Hby & Hlen & j & Hj & Hcap) Heq] Hlt].
        apply Z.eqb_eq in Heq. apply Z.leb_gt in Hlt.
        pose proof (md_pow2_le_1024 j Hj) as Hp.
        eapply mspec_bind. { eapply mspec_pre; [apply drv_malloc_rdk; lia|]. intros s mo [-> ->]. exact Ho0. }
        intros [nb|]; cbn beta iota.
        * apply mspec_pure. intros _. eapply mspec_seq.
          { eapply mspec_pre; [apply (drv_free_rdk (nb :: X) k p (rd_buf st) F FS)|].
            intros s mo Ho. eapply own_rdk_perm; [apply perm_swap| exact Ho]. }
          intros _. apply mspec_ret. intros s mo Ho. cbn. unfold rd_inv. cbn. splits; auto; try lia.
          exists (S j). split; [unfold MAX_INPUT in Hlt; assert (j <> 10)%nat by (intros ->; cbn in Hcap; lia); lia|].
          rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
        * eapply mspec_seq; [apply (s_diag_R (own_rdk (rd_buf st :: X) k p F FS) DOom I)|]. intros _.
          apply mspec_ret. intros s mo Ho. exists (rd_buf st :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho).
    - apply mspec_ret. intros s mo [[Ho [Hby [Hlen Hj]]] Hne]. apply Z.eqb_neq in Hne.
      split; [|split; [reflexivity|lia]]. split; [exact Ho|]. auto. }
  intros [st1|]; cbn beta iota.
  2:{ apply mspec_ret. intros s mo H. exact H. }
  eapply mspec_bind; [apply mspec_get|]. intros sg. cbn beta iota.
  apply mspec_pointwise. intros s1 mo1 [Hsg ((Ho & Hby & Hlen & j & Hj & Hcap) & Hct & Hlt)]. subst sg.
  pose proof (md_pow2_le_1024 j Hj) as Hp.
  apply mspec_bind with (Q1 := fun a s mo => s = s1 /\ own_rdk (rd_buf st1 :: X) k p F FS s mo /\
                       match a with RdErr _ => True | RdData bs => zlength bs <= rd_cap st1 - zlength (rd_content st) end).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|].
    intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd _ (Z.min (rd_cap st1 - zlength (rd_content st)) 65536) mo1 rsp mo' evs
                  ltac:(unfold MAX_INPUT, zlength in *; lia) Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|].
    cbn beta. split; [reflexivity|].
    destruct a as [e|bs].
    - destruct Ha as [-> _]. split; [exact Ho| exact I].
    - destruct Ha as (q & off & data & Hlk & Hfs & Hbs & Emo).
      split.
      + rewrite Hk in Hlk, Emo. eapply own_rdk_after_data; [exact Ho| exact Hst| exact I| exact Hlk| exact Emo].
      + subst bs. unfold zlength.
        pose proof (length_file_read_le_count data off (Z.min (rd_cap st1 - Z.of_nat (length (rd_content st))) 65536)
                      ltac:(unfold zlength, MAX_INPUT in *; lia)). lia. }
  intros [e|bs]; cbn beta iota.
  - eapply mspec_seq. { eapply mspec_pre; [apply (s_diag_R (own_rdk (rd_buf st1 :: X) k p F FS) (DReadError path) Hpath)|].
                        intros s mo (_ & Ho' & _). exact Ho'. }
    intros _. apply mspec_ret. intros s mo Ho'. exists (rd_buf st1 :: X). exact (own_rdk_w _ _ _ _ _ _ _ Ho').
  - apply mspec_if; intros C.
    + apply mspec_ret. intros s mo (-> & Ho' & _). split; [exact Ho'|]. rewrite Hct.
      split; [unfold MAX_INPUT in *; lia| rewrite <- Hct; exact Hby].
    + apply mspec_ret. intros s mo (-> & Ho' & Hbs). apply Nat.eqb_neq in C.
      assert (1 <= zlength bs) by (unfold zlength in *; destruct bs; cbn in *; [congruence|lia]).
      split.
      * unfold rd_inv. cbn. split; [exact Ho'|].
        split; [apply Forall_app; split; [exact Hby| apply md_u8s_bytes]|].
        rewrite ms_zlength_app, md_zlength_u8s, Hct. split; [lia|]. exists j. auto.
      * unfold rd_meas. cbn. rewrite ms_zlength_app, md_zlength_u8s, Hct. unfold MAX_INPUT in *. lia.
Qed.

(** [read_all_spec] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v: from [own_g], the input in a block of the driver's and [own_g] again (its fd
    closed), or a diagnostic and [own_w] (a failed read leaves the fd open). *)
Lemma read_all_spec_g : forall X F FS path, zlength path < 2^32 -> path_okZ path ->
  mspec (own_k X F FS) (read_all io_g drv_malloc_g drv_free_g rstage path)
        (fun r s mo => match r with
                       | RdExit => exists X', own_w X' s mo
                       | RdDone buf content => own_k (buf :: X) F FS s mo /\ zlength content <= MAX_INPUT
                                               /\ Forall (fun b => 0 <= b < 256) content
                       end).
Proof.
  intros X F FS path Hpath Hpok. unfold read_all.
  set (pb := map (Z_to_bv 8) path).
  apply mspec_bind with (Q1 := fun r s mo => match r with
                                             | SVal fd => own_rdk X (Z_to_bv 64 fd) pb F FS s mo /\ 0 <= fd
                                             | SErr _ => own_k X F FS s mo end).
  { apply mspec_sys. intros s mo [Ho HG]. split; [exact Hpok|]. intros rsp mo' evs Hst.
    destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
    pose proof (nstep_dec_open _ mo rsp mo' evs Hmi Hst) as (_ & a & Hdec & Ha).
    exists a. split; [exact Hdec|]. cbn beta.
    destruct a as [e|fd].
    - destruct Ha as [-> _]. split; [exact Ho| exact HG].
    - destruct Ha as (_ & Hrng & Hlk & ent & Hent & Emo). split; [|lia]. split; [| exact HG].
      destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
      pose proof (OWN_G _ _ _ _ Ho) as (Hso & _).
      unfold own_rd. eapply OWN_after_node; [exact Ho| exact Hst| exact Hpok| subst mo'; reflexivity|].
      split; [exact Hso|]. split; [rewrite <- EF; exact Hlk|]. split; [subst mo'; cbn [m_fs with_fds]; exact EFS|].
      exists ent. split.
      + destruct Hent as [ -> | -> ]; [left; reflexivity| right; exists (Z_to_bv 64 0); reflexivity].
      + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity. }
  intros [e|fd]; cbn beta iota.
  - eapply mspec_seq; [apply (s_diag_R (own_k X F FS) (DCannotOpen path) Hpath)|]. intros _.
    apply mspec_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 Ho)).
  - apply mspec_pointwise. intros s0 mo0 [Ho0 Hfd].
    eapply mspec_bind; [eapply mspec_pre; [apply drv_malloc_rdk; lia| intros s mo [-> ->]; exact Ho0]|].
    intros [buf|]; cbn beta iota.
    2:{ eapply mspec_seq; [apply (s_diag_R (own_rdk X (Z_to_bv 64 fd) pb F FS) DOom I)|]. intros _.
        apply mspec_ret. intros s mo Ho. exists X. exact (own_rdk_w _ _ _ _ _ _ _ Ho). }
    apply mspec_pure. intros _.
    eapply mspec_bind.
    + eapply mspec_pre.
      * apply (mspec_loop (read_loop_body io_g drv_malloc_g drv_free_g rstage fd path) (rd_inv X (Z_to_bv 64 fd) pb F FS)
                 (fun r s mo => match r with RdExit => exists X', own_w X' s mo
                                | RdDone buf content => own_rdk (buf :: X) (Z_to_bv 64 fd) pb F FS s mo
                                                        /\ zlength content <= MAX_INPUT
                                                        /\ Forall (fun b => 0 <= b < 256) content end)
                 rd_meas).
        { intros st. eapply mspec_post; [apply read_loop_body_spec_g; [exact Hpath| exact Hfd| reflexivity]|].
          intros [st'|[|b c]] s mo H; exact H. }
        unfold rd_meas, READ_FUEL. cbn [rd_content]. unfold zlength. cbn [length Z.of_nat]. unfold MAX_INPUT. lia.
      * intros s mo Ho. unfold rd_inv. cbn. split; [exact Ho|]. split; [constructor|]. split; [unfold zlength; cbn; lia|].
        exists 0%nat. split; [lia|reflexivity].
    + intros [|buf' content]; cbn beta iota; [apply mspec_ret; intros s mo H; exact H|].
      apply mspec_pointwise. intros s1 mo1 [[Ho1 HG1] [Hlen Hby]].
      eapply mspec_bind with (Q1 := fun _ s mo => own_k (buf' :: X) F FS s mo).
      * apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
        pose proof (nstep_dec_close fd mo1 rsp mo' evs Hst) as (_ & a & Hdec & Ha).
        exists a. split; [exact Hdec|]. cbn beta.
        pose proof (OWN_G _ _ _ _ Ho1) as (Hso & Hnone & Hfs & e & _ & Hfds).
        destruct a as [e'|v].
        -- exfalso. destruct Ha as (_ & _ & Hlk). rewrite Hfds, md_lookup_insert_same in Hlk. discriminate Hlk.
        -- destruct Ha as (_ & _ & Emo). split; [| exact HG1].
           unfold own_g. eapply OWN_after_node; [exact Ho1| exact Hst| exact I| subst mo'; reflexivity|].
           split; [exact Hso|]. subst mo'. cbn [m_fds m_fs with_fds]. split; [|exact Hfs].
           rewrite Hfds. apply md_remove_insert. exact Hnone.
      * intros _. apply mspec_ret. intros s mo Ho. split; [exact Ho| split; [exact Hlen| exact Hby]].
Qed.

(* ------------------------------------------------------------------------- *)
(* main, exit, startup, the program                                          *)
(* ------------------------------------------------------------------------- *)

(** Ownership up to leaked blocks ([lown] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/TargetSafe.v). *)
Definition lownA (A : list bptr -> @assn GSt) (X : list bptr) : @assn GSt := fun s mo => exists Y, A (Y ++ X) s mo.

Section Main.
Context {DS IS : Type}.
Variable gops : gz_ops (Monad.M GSt) gptr DS IS.
Variable hops : h_ops (Monad.M GSt).
Variable gfuel : nat.
(** What the harness needs of the input file system, kept abstract here: the harness's spec (GzM/MHarness) proves [Hrun] at GzSt's two named premises on the temp file's name ([gzio_name_ok],
    [gzio_name_canon]). *)
Variable fsinv : Fs.Fs -> Prop.

(** The harness, at forced_only ([MSafeFO]), from the ghost equal to lps with lps's starting fd table (read_all
    has closed its fd) and a file system satisfying [fsinv], over a payload of bytes, to no file facts; any
    leak. *)
Hypothesis Hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_g gops hops gfuel cfg payload)
           (fun _ => lownA own_w X).

Lemma main_model_spec_g : forall X FS argv, fsinv FS ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_k X md_fds0 FS)
           (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) (run_g gops hops gfuel) (mret 0) argv)
           (fun _ s mo => exists X', own_w X' s mo).
Proof.
  intros X FS argv Hfs Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_fo_if; intros Hlen2.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k X md_fds0 FS) (DUsage (nth 0 argv [])) (Hnth 0%nat))|].
    intros _. apply mspec_fo_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspec_fo_bind; [apply mspec_fo_of; apply read_all_spec_g; [apply Hnth| exact Hp1]|].
  intros [|buf content]; cbn beta iota; [apply mspec_fo_ret; intros s mo H; exact H|].
  apply mspec_fo_pure. intros [Hlen Hby].
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DShortHdr I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DCfgOverrun I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros _.
  eapply mspec_fo_seq;
    [eapply mspec_fo_pre; [eapply Hrun; [exact Hfs| apply md_forall_skipn; exact Hby]|
                           intros s mo [H HG]; split; [exists []; exact H| exact HG]]|].
  intros status.
  eapply mspec_fo_seq with (R := lownA own_w (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_fo_ret; intros s mo H; exact H].
    eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros n. apply mspec_fo_ret.
    intros s mo H; exact H. }
  intros status'. unfold lownA. apply mspec_fo_exI. intros Y.
  eapply mspec_fo_seq.
  { eapply mspec_fo_pre; [apply mspec_fo_of, (drv_free_w (Y ++ X) buf)|]. intros s mo Ho.
    eapply own_w_perm; [| exact Ho]. apply Permutation_sym, Permutation_middle. }
  intros _. apply mspec_fo_ret. intros s mo Ho. exists (Y ++ X). exact Ho.
Qed.

Lemma exit_model_spec_g : forall code,
  mspec (fun s mo => exists X, own_w X s mo) (exit_model io_g code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model.
  eapply mspec_seq with (R := fun s mo => exists X, own_w X s mo).
  - change (io_exit io_g) with (stdout_exit_flush gso sso).
    apply (stdout_exit_flush_R gso sso (fun s mo => exists X, own_w X s mo)).
    + intros s mo [X H]. exact (own_w_so _ _ _ H).
    + intros s mo v [X H] Hv. exists X. exact (own_w_set_so _ _ _ _ H Hv).
    + exact gso_sso.
  - intros _. apply mspec_sys. intros s mo _. split; [exact I|]. intros rsp mo' evs [].
Qed.

Lemma startup_spec_g : forall X, mspec (own_g X) startup_g (fun _ => own_g X).
Proof.
  intros X. unfold startup_g. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|].
  pose proof (OWN_G _ _ _ _ Ho) as (Hso & E1 & E2).
  unfold own_g. eapply OWN_after_node; [exact Ho| exact Hst| exact I| |].
  - destruct Hmo as [[_ ->] | [_ ->]]; reflexivity.
  - destruct Hmo as [[_ ->] | [_ ->]]; [exact (OWN_G _ _ _ _ Ho)|]. split; [exact Hso|]. cbn [m_fds m_fs with_tid].
    split; assumption.
Qed.

Lemma startup_spec_k : forall X F FS, mspec (own_k X F FS) startup_g (fun _ => own_k X F FS).
Proof.
  intros X F FS. unfold startup_g. eapply mspec_seq; [|intros _; apply mspec_ret; intros s mo H; exact H].
  apply mspec_sys. intros s mo [Ho HG]. split; [exact I|]. intros rsp mo' evs Hst.
  destruct (OWN_minv _ _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  exists t. split; [exact Hdec|]. split; [| exact HG].
  pose proof (OWN_G _ _ _ _ Ho) as (Hso & E1 & E2).
  unfold own_g. eapply OWN_after_node; [exact Ho| exact Hst| exact I| |].
  - destruct Hmo as [[_ ->] | [_ ->]]; reflexivity.
  - destruct Hmo as [[_ ->] | [_ ->]]; [exact (OWN_G _ _ _ _ Ho)|]. split; [exact Hso|]. cbn [m_fds m_fs with_tid].
    split; assumption.
Qed.

Lemma prog_with_spec_g : forall FS argv, fsinv FS ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_k [] md_fds0 FS) (prog_with_g gops hops gfuel rstage argv) (fun _ _ _ => False).
Proof.
  intros FS argv Hfs Hargv Hpaths. unfold prog_with_g.
  eapply mspec_fo_bind; [apply mspec_fo_of, startup_spec_k|]. intros u.
  eapply mspec_fo_bind; [apply (main_model_spec_g [] FS argv Hfs Hargv Hpaths)|]. intros code.
  apply mspec_fo_of, exit_model_spec_g.
Qed.

(* ------------------------------------------------------------------------- *)
(* The initial state and the program                                         *)
(* ------------------------------------------------------------------------- *)

Lemma md_reserved_top_ge : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

(* the driver's initial ghost is stated at the model the run
   starts from, [Run.init_config]'s [with_vdso v (init_model ..)] (TopLevel's [mo0]).  The facts below about
   [with_vdso] are restated here, not imported from TopLevel: two of the six gzio packages have no TopLevel. *)
Lemma md_minv_with_vdso : forall v m, minv m -> minv (with_vdso v m).
Proof. intros v m H. unfold minv in *. exact H. Qed.

Lemma md_vm_wv : forall v m, m_vmmaps (with_vdso v m) = m_vmmaps m.
Proof. reflexivity. Qed.

Lemma md_wv_reserved : forall v R b mb sp lim inp,
  vm_reserved (m_vmmaps (with_vdso v (init_model R b mb sp lim inp)))
  = R ++ vdso_reserved (in_kernel inp)
           (page_round_down_Z (Z.min (bv_unsigned mb) (bv_unsigned sp - stack_max_size))).
Proof. reflexivity. Qed.

Lemma md_wv_start : forall v R b mb sp lim inp,
  vm_start_brk (m_vmmaps (with_vdso v (init_model R b mb sp lim inp))) = b.
Proof. reflexivity. Qed.

Lemma md_wv_kernel : forall v R b mb sp lim inp,
  m_kernel (with_vdso v (init_model R b mb sp lim inp)) = in_kernel inp.
Proof. reflexivity. Qed.

Lemma md_wv_vdso_top : forall v R b mb sp lim inp,
  vdso_top (m_vmmaps (with_vdso v (init_model R b mb sp lim inp)))
  = page_round_down_Z (Z.min (bv_unsigned mb) (bv_unsigned sp - stack_max_size)).
Proof. intros v R b mb sp lim inp. exact (vdso_top_init_model R b mb sp lim inp). Qed.

(* The launch's vDSO pair starts at or above VLO: the mmap base is at least [mmap_base_min] (Sv48) and the
   stack's ceiling is far above it. *)
Lemma md_vdso_init_vlo : forall kb (mbase sp : word) e,
  mmap_base_min <= bv_unsigned mbase ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  In e (vdso_reserved kb (page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)))) ->
  VLO <= elo e.
Proof.
  intros kb mbase sp [a n] Hmb Htop Hin.
  pose proof alloc_ceiling_ge as Hge. pose proof alloc_ceiling_le as Hle.
  assert (Hm : mmap_base_min <= Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size) <= 0x800000000000).
  { unfold mmap_base_min in *. lia. }
  revert Hin Hm. generalize (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)) as m. intros m Hin Hm.
  assert (Hpr : m - 4096 < page_round_down_Z m <= m).
  { unfold page_round_down_Z, page_size.
    pose proof (Z.div_mod m 4096 ltac:(lia)) as Dm. pose proof (Z.mod_pos_bound m 4096 ltac:(lia)) as Bm. lia. }
  assert (H64 : page_round_down_Z m < two_pow_64) by (change two_pow_64 with 18446744073709551616; lia).
  destruct (vdso_reserved_above kb (page_round_down_Z m) a n H64 Hin) as [Hlo _].
  pose proof (vdso_len_bounds kb) as Hlen.
  unfold elo. cbn [fst]. unfold VLO, mmap_base_min, page_size in *. lia.
Qed.

Lemma own_g_init : forall segs brk0 mbase sp lim inp v,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  in_channel_reader inp = true ->
  let mo := with_vdso v (init_model (segments_reserved segs) brk0 mbase sp lim inp) in
  own_g [] (gs_init segs mo) mo.
Proof.
  intros segs brk0 mbase sp lim inp v (Hlo & Hhi & Hal) Hpos Hceil H33 Hmb Htop Hrdr mo.
  change (2 ^ 33) with 8589934592 in H33.
  unfold own_g, gs_init, OWN. cbn [gs_p gs_fds gs_fs].
  split; [|split; [apply List.NoDup_nil|]].
  - exists (led_init (reservedZ segs)). split; [apply creach_init|]. split; [|intros c []].
    subst mo. constructor.
    + apply md_minv_with_vdso, minv_init. exact Hrdr.
    + reflexivity.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model].
      split; [intros e []| apply pwdisj_nil].
    + rewrite md_wv_reserved, List.map_app. intros x Hx. apply List.in_or_app. left. exact Hx.
    + rewrite md_wv_reserved, md_wv_start. intros e Hin. apply List.in_app_or in Hin. destruct Hin as [Hin|Hin].
      * left. pose proof (md_reserved_top_ge _ _ Hin). unfold ehi. lia.
      * right. exact (md_vdso_init_vlo (in_kernel inp) mbase sp e Hmb Htop Hin).
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model].
      unfold PGSZ in *. unfold page_size in Hal. lia.
    + intros b l [].
    + intros b l k [].
    + apply List.NoDup_nil.
    + intros b l H. discriminate.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model]. split; reflexivity.
    + rewrite ?md_vm_wv, ?m_vmmaps_init_model; cbn -[Z.pow Z.mul Z.add init_model]. exact Htop.
    + split; [|split].
      * rewrite md_wv_start. unfold PGSZ, VLO. lia.
      * exists (segments_reserved segs). split.
        -- rewrite md_wv_reserved, md_wv_kernel, md_wv_vdso_top. reflexivity.
        -- intros e Hin. rewrite md_wv_start. pose proof (md_reserved_top_ge _ _ Hin). unfold ehi. lia.
      * intros b l [[]|[k []]].
  - split; [unfold so_ok; cbn [ps_so ps_init so_buf stdout_init]; unfold zlength, STDOUT_BUFSIZ; cbn; lia|].
    split; reflexivity.
Qed.

(* Run.valid_input_either pins the Sv48 address space and the launch's channel reader. *)
Lemma md_vie_launch : forall inp, valid_input_either inp -> in_va_size inp = Sv48 /\ in_channel_reader inp = true.
Proof.
  intros inp H. red in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split; assumption.
Qed.

Lemma md_argv_Z_short : forall argv, valid_argv argv -> Forall (fun a => zlength a < 2^32) (argv_Z argv).
Proof.
  intros argv (_ & _ & HF & _). unfold argv_Z. apply Forall_map. eapply Forall_impl; [|exact HF].
  intros a Ha. unfold zlength in *. rewrite length_map. lia.
Qed.

Lemma md_map_Z_to_bv_unsigned : forall (a : list byte), map (Z_to_bv 8) (map bv_unsigned a) = a.
Proof. intros a. exact (GzCall.gz_bytes_unsigned a). Qed.

Lemma md_argv_Z_paths : forall argv, valid_argv argv -> Forall path_okZ (tl (argv_Z argv)).
Proof.
  intros argv (_ & _ & _ & _ & HF). unfold argv_Z. destruct argv as [|a0 rest]; [constructor|]. cbn [map tl] in *.
  apply Forall_map. eapply Forall_impl; [|exact HF]. intros a [H1 H2]. unfold path_okZ. rewrite md_map_Z_to_bv_unsigned. auto.
Qed.

(** [segs_ok] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v. *)
Definition segs_ok (segs : list Segment) : Prop :=
  0 < reserved_top (segments_reserved segs)
  /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= 0x7fff7f800000
  /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33.

Lemma md_segs_ok_ceil : forall segs, segs_ok segs ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling.
Proof. intros segs (_ & H & _). etransitivity; [exact H| apply alloc_ceiling_ge]. Qed.

(** gzio_fuzzer's program model is safe at forced_only, given the harness's part ([Hrun]). *)
Theorem prog_g_model_ok : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo (prog_g gops hops gfuel segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo nsafe (prog_g gops hops gfuel segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hve Hvi Hfs Htop mo.
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_g. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  apply (mspec_fo_program (own_k [] md_fds0 (m_fs mo)) (prog_with_g gops hops gfuel rstage (argv_Z (in_argv inp)))).
  - apply prog_with_spec_g; [exact Hfs| apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - split.
    + apply (own_g_init segs); [exact Hbrk| exact (proj1 Hsegs)| apply md_segs_ok_ceil; exact Hsegs
        | exact (proj2 (proj2 Hsegs))| exact Hmb| exact Htop| exact Hrdr].
    + split; reflexivity.
Qed.

End Main.
End WithCeiling.
