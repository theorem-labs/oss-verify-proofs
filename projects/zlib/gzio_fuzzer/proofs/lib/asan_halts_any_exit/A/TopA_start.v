(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start over the launch input ProcInput, the CONFIG_RSEQ flag and the m_channel_reader fact). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA_start.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 121 of its 163 lines of code are new or changed and 178 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TopA_start () := KReplay.lz_vm "#$44I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I4ELinuxProcessSemantics?!s<2;StackLayout9EntryDraw00I!t3+4Init9Datatypes4list00C!t-J2Fs2Fs!t\K5State;InputStream00!sbQ8NetQueue!u9?bool!sF/!wQ4Z!tES;KernelBuild!v;M3Run8valid_sp!s[O9!s[%brkC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS>AsanPlanImages5ASEGS!tXO?!tX%mmap_base!sbO:!sb%argv!s]Venv!vRP@entry_stack_fits!wlVid!s[O;!s[%hwcapC56Stdlib6ZArith6BinInt1Z2le!x2b8AsanInit5LIMIT!tpO<!tp%launch!tUk3in!w_PB!w_%!tS%_ok_vaK!}3P6VaSize02K!|QOExecEntry01C8!up]8TopLevel<vdso_nonexec!|QPrecorded_kernel!#4F+5Lists7ListDef6Forall!#4IL<Mem!~6$Type7Segment!#5n35Logic2eq!#4fL!t#0>seg_executableK!#6t@2!v8O=!vq$s!u/%s!wlhErun!sx+_reservedK!#;4@1!#9A<pro!#8?QA!tL4!#7jp>!sL$img_factsI!~4j9!sx+00!u#b;AsanTablesA6ASAN_A!uyq3APHC!{L78eq_ind_rI!wwN6config00C:!ts`=!ts'Sound3APS6cfg_ofC!yt;3app!#7<j2R!u6c8!u6'2AP7a_entry!#:YkFULL!to`5WorldDTgt_!sT-_asan1M7init_pc!t}k6model0!|jb7SpinAlg9srealize!|ie!tp+:!uh$cs_okK!#8>:1!#?{;4of_NI!{Us5!t]$0!zFo3NX!vQl5SINV!stmargH!stl2E!vTo;!y3$acs_of!s}n6rseq_zC!#CCO7kb_rseq!{_l!w>$_high!{#b:AxSymExec33AX23en!#Tn/!#@m71!vmn4CEILC!#VQ?;bv_unsign!#?+c!v_+;!v_%agre!#K`b9!v`$Run39env!syh!tu,!}d$_frame!#B};6option!#6Ul!tD&!u@%!#5vr:holes_stmt!uH<3nat!uEa1A:TopA_start8t_or_nil!#B_p7!sL$wx!w=gAcct>wx_segs_nowrap!t{q<!sL$in_hull!xCt7!t#'!#5lI>Riscv!sE+<find!#Kw&!#as=Z!#aN-!{l:2!vVwhull_ok!vVu!t#'!u&p!#M3$shadow!u+w9!t%,!w2vres_len!#4#t!t#&!u,t=!u,+hull!#Vw73and!#DAo6img_lo!#Mk<fst!#Fw;3add!s`=snd!twshi!w8q?!}K,cover!t+gNodesMmLib:!t#,K!t#a!#Lj53!{>t2s!#ALcShapeAlg5t_ni!#8lt;check_soun!tyc;AsanStartup3XN0!supE!suqB0!w^k4TSet!#R@8or01!#q|P5event!#D\c<!|C-B>node_sys!xSh!t%0?!t%$brk2!t&u@!t&+!u/uAD!t'$mmap!u0&_OBL!t/oE!t/+in!t0yH!t0%protect!u=y!xO&exit!#3$sE!sI$!t-$x!u3&al!#I|kSound2!u5%jo!wJ'!u5n9XN0!s{vE!s{wB!s{&I!#>yl7loopctx!#kQo;!sI$a_ini!#6P84True01!tA_!#Q3/=sd_!#RQ$only!#kw8iff_refl!sD83iff!s?89iff_trans!t{l;!#S0&_!#]Bd!#:['t_eq!$#8O!#fT$onfig!tScA!#Wy%?!sz%fg_eq_run".
Local Instance topa_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImages AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImages AsanInit AsanTablesA
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsAsanClose AsanNodesStartX AsanNodesStartXAsan AsanSmearA AsanHeapSortA AsanStartup.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require TopLevel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => (holes_only a && holes_only b)%bool
  | SAlt2 a b => (holes_only a && holes_only b)%bool
  | _ => false
  end.

Lemma sd_holes_only : forall (HOLES : nat -> env -> Fs.Fs -> TSet) (D : TSet) (E : env) (fs : Fs.Fs) (T : TSet) (s : shape),
  (forall h, t_eq (HOLES h E fs) T) -> holes_only s = true -> t_eq (sd HOLES D E fs s) T.
Proof.
  intros HOLES D E fs T s HH. induction s as [| c | fd ps s' IH | a IHa b IHb | e mid a IHa b IHb | h | ];
    cbn [holes_only sd]; intros Hs; try discriminate.
  - apply andb_prop in Hs as [H1 H2]. intros tr. unfold t_alt2. rewrite (IHa H1 tr), (IHb H2 tr). tauto.
  - apply andb_prop in Hs as [H1 H2]. destruct (bv_unsigned (edenot E e) <=? mid); [exact (IHa H1) | exact (IHb H2)].
  - exact (HH h).
Qed.

(** The equivalence row's target budget holds the certificate's limit.  (No [LIMIT_le_source] as in projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v: AsanInit.LIMIT is
    source_alloc_limit, 16 GiB, above the source budget [lim_source], 2 GiB; the ASan image runs at the target
    budget only.) *)
Lemma LIMIT_le_target : AsanInit.LIMIT <= SanitizerBudgets.lim_target.
Proof. vm_compute. discriminate. Qed.

(** [T] with the empty trace added: what each hole is asked to realize. *)
Definition t_or_nil (T : TSet) : TSet := fun tr => tr = [] \/ T tr.

Lemma t_or_nil_eq : forall T : TSet, T [] -> t_eq (t_or_nil T) T.
Proof. intros T HT tr. unfold t_or_nil. split; [intros [->|H]; assumption | intros H; right; exact H]. Qed.

Section StartupGen.

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  (** The rseq constant: the holes' start states and the plan may depend on the run's rseq flag (0 / 1); the
      certificate is checked at both values, to one shape. *)
  Variable HS_asan : Z -> nat -> option acs.
  Variable startup_plan : Z -> plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert : forall b : bool,
    check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_asan (rseq_z b)) KC0 BFUEL FUEL None
          (asan_a_init (rseq_z b)) (startup_plan (rseq_z b)) = COk startup_shape.
  Hypothesis Hshape : holes_only startup_shape = true.

  Variable T : list (list byte) -> Fs.Fs -> TSet.
  Variable P : Fs.Fs -> Prop.
  Hypothesis T_nil : forall argv fs, P fs -> T argv fs [].
  (** Each hole of the certificate realizes [T] over the run's list (the image's segments and the vDSO pair), at
      every launch input the boot reads. *)
  Hypothesis T_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
      (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue)
      (nof sigm : word) (abt : bool) (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_brk ASEGS brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp argv envp -> valid_id uid -> valid_hwcap hw ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    P fs ->
    holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_A NX0 AsanInit.LIMIT (HS_asan (rseq_z (kb_rseq kb)))
      (SINV0 APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
             nof sigm abt urnd kb efn sigdef)
      (argH0 sp rdraw argv envp kb efn) (fun _ _ fs' => t_or_nil (T argv fs')) fs.

  (** The boot at the launch input [AsanInit.inp], over the run's list, at any limit at or above the
      certificate's. *)
  Lemma asan_boot : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
      (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue)
      (nof sigm : word) (abt : bool) (urnd : InputStream) (lim : Z) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_brk ASEGS brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp argv envp -> valid_id uid -> valid_hwcap hw -> AsanInit.LIMIT <= lim ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    P fs ->
    srealizes (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase)
      (init_config (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase) Tgt_gzio_fuzzer_asan.M.init_pc APH
         sp brk0 mbase rdraw lim (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef))
      (T argv fs).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    ltac2:(KReplay.run1z (kr_t_TopA_start ()) [] "##b\p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1S16g002;Q16Q!s1$3;S17Q17Q10Q11Q!sU%S18O1S19O1S1:Q1:g003[S1;g004IS1<!sd%!s%$7Q16O1g005E!sz+6>S1=Q1<g006^S1>g007<Q19Q1=g0088fD!sX$8mg009cS1?fCO2g00;7fC!s@$<3!s/'j!s/&=afIfEfDO3g00>^fB!s<$?SfA!s/$@KS1@g00@gS1Af;!st$B5g00BnS1BfIfHfGfFfEfDfCfBfAf@f?f>f=f;f:f9O@!sk$D:g00E9g00F0fNfLfKfMO4Q1BfJ!sh<<f;f:O@O3p,1PfI!sn$Fhg00H:S1Cf>O1fPfM!u+$I6S1Dg00IWS1EQ1Eg00JVS1F!v4%K0f0!sd$L4S1GO3i201spB0120g00LTS1HQ!sw/!sy$MNg00NiS1IQ1EO1Q1BfM!u-$!u#7!ug$O@fQfNO4Q1FQ17g00OI!w}%O2S1J!tO$OiS1KQ!t=%?O1!sV$3O1Q1IQ1JO1!tG$Pgg00RDQ1?g00SXS1Lg00TjS1!ua%V<g00VZS1Ng00WOS1Og00XgS1PQ1EQ1?!t+&AO1fSfPO3S1QO3S1Rg00YDS1SfS!tX$ZOS1TQ1L!s3$[bS1UQ1Mg00]0S1VfSfRfPfOfN!uj:!wi$OES1Wg00^QS1XQ1?!s\$Q!s^@!xK&OFS1YO5Q!u:$_`Q!u22BO1fTfQO3O3f0p,1TfPfNO2O3i211c!x#$1g00a3!sY$LQ1MQ!u&&!tL90g00bFS1ZQ!|>$b`Q1VO1O2S1[!zg$!z#$f9f8!tv-6!zE&5f4OUg00c>!t;%g00dWS1\Q1Ag00efS1]!tND!vT1Fg00g4S1^!sX$OfNfAf@O6fMg00hBS1_!sp0!sl%Af@O;g00iMg00jdS1`g00l6S1afAO1O1Q1LO2Q!xK%Q1WQ1YO<g00llQ1VfTfS!ss$?f<fBfAO9g00n?S1b!z\$FQ1=Q1^fVfU!tE$DfCf1f0O8g00oSS1cO3Q1@g0103g011CS1dQ15f!v]$eO2pB1000i221apB1122i231E!s1$!sV$mfUfT!uD$CfBO6Q1b!s%$6g013AQ1\f2f1O3S1f!tX,YfX!s[$GfFf3f1O8!s;32f1O8O3!tI%!tD'42E'!s2$4!tK+4T!wa&V!sa$!wg?!xc$OF!tj+5hS1gQ!#7Q$hi251x!s|$5S1iQ1i!vW0ZfY!t/$HfGf3f0O8Q!vR%FQ1h!ty$1!u<$1!u#1Q!yN+Z!uR$W!ts>!tq%3f2OH!s],[!s_D!uR%4f2OH!tH+!wr$62M!vI%6i271M!s1$7!vT+6J!t0&W!vVD!{=$!vT&!yd%h!t2%S1jQ1f!t{U3f1!uZ/\!s_D!tX%3!uZ3!uI-!x}&p,7T_holes!w3BIfH!#:l7<!#3%$OOg017^!#4[+FO1fXfUO3Q1LQ!~v$p,7HS_asanQ1`Q1afF!#>c$!uN,!tPJOFQ1^!sS$TfSfFfEO6g019:S1k!w6$;g019YS1lp,1TfWf0O2O1i283fs'pB0128pB0!v+$0000fRO:g01:kg01<AQ1?O1g01=X!{3+g01?!u<%!~@$0O2O2Q1G!{2&gQ1E!sX$@L!us$eg01APQ13!#:U$1AnS1m!sJ$!{O1g01BPg01Ck!#9d%1EDg01Fa!s5'H<g01IW!#6]$O2g01K3Q1DQ1JQ1Jg01LO!#4-$Lj!sX$!tl%g01N!#Aa%f0O3O2S1nO2!sO%NYQ1n!sM+O6!sM/!t-$OS!sp$O2O2i292iv!vK$9Q1K!v4$!uE$Peg01RC!td-S\!#:F2NO1f`f]O3S1oO3S1pQ1OQ1pQ1Sf`O1Q!#<N%Q1U!xe&`f_f]!{;>!xq$OES1qQ!#<?$`f_f^!sY@!yN&OFS1rO5g01ToS1sQ!y7'Q!y2&_!y2%!y'5S1tg01VCS1uQ1_!t?0!t;%NfMO;S1vfZp,=startup_shapeO5S1w!t+$\fZO2S1xg01WQ!v=$of?p,3IT0p,6IT0_ok!|++!{z&N!#G2$y!|;/y!x~$Xng01Z=g01[Lf6f5f4f3!|I,!v1E!v/+zQ1^!sV$\f[!u>$6S1{!#>%&Q1t!vD'!vG%fQ1Zg01\[!vR'af1O2O1O2!vH%i2:2f!#Dd$:!s+$4!s+$3i2;1h!s1$;Q!}N-]h!#D5&1^BS1|!#Ck%!s--O3!wa'!s8,Q1ZQ17!sM12S1}O3!x%+12!s2%;fZp,3KC0g01_8!w<'!w,-zQ1{fZf2f4f3!#4j%?g01`S!sR=5f1!sT$;f9!sR$ao!sRMcL!sR?2!sT+!#BG$0OCg01dm!sZUfO!sZUh4!sZ<O9g01iP!yn&!yl%KfHfGfXfVfFf]fZfY!#;T$UfTfN!y}+MfLfBf!sn%bQ1j!za,bfa!zeB!}n%1f0OHf0i2<1H!xA$<!s+$7!xS%!zc%of?ORg01k1!u8%!u658g01lO!sD?md!sD?o9!sD<f7p,4FUELp,5BFUELQ1mg020NO1p,<!~k'pl!}r+21c!s0$!#312!sT-cert!~^+Q1v!#6''qQ1rQ1uf<g023:Q1}Oh!{q'g023V!#5&3`!#5&<~Q!#4}$!wN/!wJ%OfNO;S20f!~E+]f[O2S21!u+5!t@$!tP+4m!#6K+]O2!#<[&=3tr!#<[$=!}M%p,6H!se$f0O9g025KQ1sQ!ta%20f[!t43f0O6Q1lQ21!#<`$g025dQ!#7j5a!uf;!uc&!z5/!z1%PfOO;f\!t@41!t@$!s{$^f\O2S22f1O2!s7'f1O3f0g026CQ22p,5T_nil!s@$BO3f1O3O5i2>3HsdpB212>i2?2tr!tg$?g027XQ1wQ1xO2eO6i2@3AHC!sO$@i2A3ARH!s3$Ai2B3ARL!s3$Bi2C3ASO!s3$Ci2D3AH!s3%Di2E3AI!sZ%Ei2F2AW!s2$Fi2G;HOLES_soun!tY%Gi2H2SA!s2$Hi2I2SF!s2$Ii2J2A!s>%Ji2K2A!sw%Ki2L2!tl&Lg028eQ1RQ1VQ1MfS!~E$RfBQ1B!#O;C@!xZ$9]!#>n$!#OxBQ1[!#E:2Q1Qf1OLO6i2M3IMG!ta$Mi2N6VS_res!s6$Ni2O5VS_nx!s5$Oi2P2HP!w?$Pi2Q4Hlau!s4$Qi2R7Hlaunc!#::$Ri2S4Hlim!s4$Si2T3Hhw!s3$Ti2U4Huid!s4$Ui2V4Hfit!s4$Vi2W3Hve!s3$Wi2X3Hva!s3$Xi2Y3Hmb!s3$Yi2Z4Hbrk!s4$Zi2[3Hsp!s3$[i2\6sigdef!s6$\i2]3efn!s3$]i2^2k!sj%^i2_3!to'_i2`4urn!tb%`i2a3ab!ta%ai2b4sig!sO%bi2c3no!t&%ci2d3ne!sN%di2e6group!#=K$ei2f2!ui&fi2g3g!uh&gi2h3!uu'hi2i5stdi!to%i!s+$:i2j4env!uH%ji2k4arg!#Dd$ki2l5mbas!vB%li2m4brk0!s4$mi2n5rdra!tE%ni2o2!v6&oo").
Qed.

  (** Every valid start, read as the launch input of [asan_boot], at any limit at or above the certificate's. *)
  Theorem asan_startup_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_asan.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    intros lim Hlim [sp brk0 mbase rdraw] inp Hve Hvi HP.
    pose proof Hvi as (Hva & Hvenv & _ & _ & _ & (Huid & _) & _ & _ & Hhw & Hsv & _ & Hlaunch & Hrdr & Hsigt & Hkern).
    rewrite (valid_entry_sv48 _ _ _ Hsv) in Hve. destruct Hve as (Hsp & Hbrk & Hmb & Hfit & Hlau).
    destruct inp as [argv envp ifs stdin uid gid groups net nof sigm hw abt vasz urnd tmp kern efn rdr sigdef sigt].
    cbn [in_argv in_envp in_fs in_image_fs in_tmp in_uid in_hwcap in_va_size in_channel_reader in_sigpipe_terminal
         in_kernel en_sp en_brk en_mmap_base en_draw] in *.
    subst vasz rdr sigt.
    rewrite Hkern in Hlaunch, Hlau |- *.
    unfold run_segments.
    exact (asan_boot sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp) stdin uid gid hw groups net nof sigm abt urnd lim
             kern efn sigdef Hsp Hbrk Hmb Hva Hvenv Hfit Huid Hhw Hlim Hlaunch Hlau HP).
  Qed.

  (** ... at the equivalence row's target limit. *)
  Theorem asan_startup_gen : forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_asan.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    exact (asan_startup_lim SanitizerBudgets.lim_target LIMIT_le_target).
  Qed.

End StartupGen.
