(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start over the launch input ProcInput, the CONFIG_RSEQ flag and the m_channel_reader fact). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA_start.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 121 of its 163 lines of code are new or changed and 178 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/TopA_start.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopA_start () := KReplay.lz_vm "#$<XI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I4ELinuxProcessSemantics?!s<2;StackLayout9EntryDraw00I!t3+4Init9Datatypes4list00C!t-J2Fs2Fs!t\K5State;InputStream00!sbQ8NetQueue!u9?bool!sF/!wQ4Z!tES;KernelBuild!v;M3Run8valid_sp!s[O9!s[%brkC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2AS>AsanPlanImages5ASEGS!tbO?!tb%mmap_base!sbO:!sb%argv!s]Venv!v\P@entry_stack_fits!wvVid!s[O;!s[%hwcapC56Stdlib6ZArith6BinInt1Z2le!x<l8AsanInit5LIMIT!tzO<!tz%launch!t_u3in!wsPB!ws%!t]%_ok_vaK!}QP6VaSize02K!|oOExecEntry01C8!uzg8TopLevel<vdso_nonexec!|oPrecorded_kernel!#4n+5Lists7ListDef6Forall!#4qL<Mem!~T$Type7Segment!#6>35Logic2eq!#56L!t#0>seg_executableK!#7D@2!v8O=!vq$s!u/%s!wvrErun!t&+_reservedK!#;f@1!#9s<pro!#8qQA!tL4!#8Dz>!sV$img_factsI!~\t9!t&+00!u;l;AsanTablesA6ASAN_A!v?{3APHC!{~78eq_ind_rI!xGN6config00C:!t}j=!t}'Sound3APS6cfg_ofC!zN;3app!#84t2R!uJm8!uJ'2AP7a_entry!#;ouFULL!u'j5WorldDTgt_!s^-_asan1M7init_pc!u9u6model0!}ll7SpinAlg9srealize!}ko!u++:!v-$cs_okK!#9h:1!#Ak;4of_NI!|M}5!tg$0!{4y3NX!vov5SINV!s~wargH!s~v2E!v|y;!yo$acs_of!t/x6rseq_zC!#EeO7kb_rseq!|Wv!wf$_high!{wl:AxSymExec33AX23en!#Wj/!#CA71!w3x4CEILC!#YW?;bv_unsign!#AXm!v}+;!v}%!sQ$!t+l9!v~$Run39env!t'r!u1,!~p$_frame!#Eo;6option!#81v!tN&!uT%!#7R|:holes_stmt!u\<3nat!uYk1A:TopA_start8t_or_nil!#EQz7!sV$wx!weqAcct>wx_segs_nowrap!u7{<!sV$in_hull!xu~7!t1'!#7>I>Riscv!sE+<find!#OW&!#f,=Z!#e`-!|Z:2!vj~a!u\%_ok!vj~7!t1'!u>z!#Q#$shadow!u@~APS9!t3,!wZ~n_res_len!#5=~!t1&!uA~=!uA+hull!#[O73and!#G=y6img_lo!#Qi<fst!#J/;3add!s`=snd!u%}hi!wV{?!~M,cover!t6qNodesMmLib:!t1,K!t1k!#PT53!|+~2s!#D&mShapeAlg5t_ni!#:R~;check_soun!u5m;AsanStartup3XN0!t#zE!t#{B0!x8u4TSet!#Vf8or01!#xDP5event!#GXm<!}E-B>node_sys!y,r!t30?!t3$brk2!t4~B@!t4+!uC~mAD!t5$mmap!uD&_OBL!t9yE!t9+in!t:~!t:$H!t:%protect!uQ~!uQ$!y%&exit!#4>}E!sS$!t8$x!uG&al!#MRuSound2!uI%jo!wr'!uIx9XN0!t,~9XE!t,~p9XB!t,&I!#AWv7loopctx!#rUy;!sS%_ini!#8+84True01!tKi!#UO/=sd_!#Vw$only!#r{8iff_refl!sD83iff!s?89iff_trans!u,v;!#WV&_!#bjn!#<U't_eq!$/HO!#lt$onfig!t]mA!#\o%?!t+%fg_eq_run".
Local Instance topa_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImages AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImages AsanInit AsanTablesA
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsAsanClose AsanNodesStartX AsanNodesStartXAsan AsanSmearA AsanHeapSortA AsanStartup.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.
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
    ltac2:(KReplay.run1z (kr_t_TopA_start ()) [] "##b\p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1S16g002;Q16Q!s1$3;S17Q17Q10Q11Q!sU%S18O1S19O1S1:Q1:g003[S1;g004IS1<!sd%!s%$7Q16O1g005E!sz+6>S1=Q1<g006^S1>g007<Q19Q1=g0088fD!sX$8mg009cS1?fCO2g00;AfC!s@$<=!s/&=4!s/'kfIfEfDO3g00>hfB!s<$?]fA!s/$@US1@g00A1S1Af;!st$BIg00CBS1BfIfHfGfFfEfDfCfBfAf@f?f>f=f;f:f9O@!sk$DXg00EWg00FNfNfLfKfMO4Q1BfJ!sh<<f;f:O@O3p,1PfI!sn$GFg00HbS1Cf>O1fPfM!u+$I^S1Dg00J?S1EQ1Eg00K>S1F!v4%KXf0!sd$L\S1GO3i201spB0120g00M<S1HQ!sw/!sy$N6g00O[S1IQ1EO1Q1BfM!u-$!u#7!ug$O@fQfNO4Q1FQ17g00P!xy&O2S1J!tO$P[S1KQ!t=%?O1!sV$3O1Q1IQ1JO1!tG$QYg00S@Q1?g00T^S1Lg00V:S1!ua%WVg00X4S1Ng00XiS1Og00ZKS1PQ1EQ1?!t+&AO1fSfPO3S1QO3S1Rg00ZhS1SfS!tX$\=S1TQ1L!s3$]ZS1UQ1Mg00_2S1VfSfRfPfOfN!uj:!wi$OES1Wg00`]S1XQ1?!s\$Q!s^@!xK&OFS1YO5Q!u:$b6Q!u22BO1fTfQO3O3f0p,1TfPfNO2O3i211c!x#$1g00cS!sY$LQ1MQ!u&&!tL90g00e0S1ZQ!|>$eJQ1VO1O2S1[!zg$!z#$f9f8!tv-6!zE&5f4OUg00eh!t;%g00gKS1\Q1Ag00hdS1]!tND!vT1Fg00j<S1^!sX$OfNfAf@O6fMg00kTS1_!sp0!sl%Af@O;g00lig00nJS1`g00ofS1afAO1O1Q1LO2Q!xK%Q1WQ1YO<g010\Q1VfTfS!ss$?f<fBfAO9g0129S1b!z\$FQ1=Q1^fVfU!tE$DfCf1f0O8g013WS1cO3Q1@g0147g015QS1dQ15f!v]$eO2pB1000i221apB1122i231E!s1$3g016;fUfT!uD$CfBO6Q1b!s%$6g017YQ1\f2f1O3S1f!tX,YfX!s[$GfFf3f1O8!s;32f1O8O3!tI%!tD'42E'!s2$4!tK+96!wa&V!sa$!wg?!xc$OF!tj+:TS1gQ!#7Q$hi251x!s|$5S1iQ1i!vW0ZfY!t/$HfGf3f0O8Q!vR%FQ1h!ty$1!u<$1!u#1Q!yN+Z!uR$W!ts>!tq%3f2OH!s],[!s_D!uR%4f2OH!tH+!wr$62M!vI%6i271M!s1$7!vT+;!vT'W!vVD!{=$!vT&!yd%h!t2%S1jQ1f!t{U3f1!uZ/\!s_D!tX%3!uZ3!uI-!x}&p,7T_holes!w3BIfH!#:l7<!#3%$OOg01<T!#4[+FO1fXfUO3Q1LQ!~v$p,7HS_asanQ1`Q1afF!#>c$!uN,!tPJOFQ1^!sS$TfSfFfEO6g01>:S1k!w6$;g01>YS1lp,1TfWf0O2O1i283fs'pB0128pB0!v+$0000fRO:g01@5g01AUQ1?O1g01C6!{3+g01D[!u<$!~@$0O2O2Q1G!{2&gQ1E!sX$F>!us$eg01GBQ13!#:U$1G`S1m!sJ$!{O1g01HBg01Ig!#9d%1KJg01M1!s5'NVg01P;!#6]$O2g01QaQ1DQ1JQ1Jg01SG!#4-$Sb!sX$!tl%g01U>!#<L$f0O3O2S1nO2!sO%U[Q1n!sM+V8!sM/!t-$VU!sp$O2O2i292iv!vK$9Q1K!v4$!uE$X1g01YY!td-[<!#:F2NO1f`f]O3S1oO3S1pQ1OQ1pQ1Sf`O1Q!#<N%Q1U!xe&`f_f]!{;>!xq$OES1qQ!#<?$`f_f^!sY@!yN&OFS1rO5g01\YS1sQ!y7'Q!y2&_!y2%!y'5S1tg01^7S1uQ1_!t?0!t;%NfMO;S1vfZp,=startup_shapeO5S1w!t+$\fZO2S1xg01_O!v=$of?p,3IT0p,6IT0_ok!|++!{z&N!#G2$y!|;/y!x~$a6g01bOg01chf6f5f4f3!|I,!v1E!v/+zQ1^!sV$\f[!u>$6S1{!#>%&Q1t!vD'!vG%fQ1Zg01eA!vR'af1O2O1O2!vH%i2:2f!#Dd$:!s+$4!s+$3i2;1h!s1$;Q!}N-fX!#D5&1g2S1|!#Ck%!s--O3!wa'!s8,Q1ZQ17!sM12S1}O3!x%+12!s2%;fZp,3KC0g01gh!w<'!w,-zQ1{fZf2f4f3!#4j%?g01iM!sR=5f1!sT$;f9!sR$k3!sRMlZ!sR?2!sT+!#BG$0OCg01nE!sZT201!sZU1`!sZ<O9g023F!yn&!yl%KfHfGfXfVfFf]fZfY!#;T$UfTfN!y}+MfLfBf!sn%bQ1j!za,bfa!zeB!}n%1f0OHf0i2<1H!xA$<!s+$7!xS%!zc%of?ORg025!ul&!u658g026Y!sD?88!sD?9W!sD<f7p,4FUELp,5BFUELQ1mg02;6O1p,<!~k'pl!}r+2<U!s0$!#312!sT-cert!~^+Q1v!#6''qQ1rQ1uf<g02>6Q1}Oh!{q'g02>R!#5&3`!#5&<~Q!#4}$!wN/!wJ%OfNO;S20f[!sm']f[O2S21!u+5!t@$!tP+@3!#6K+]O2!#<[&=3tr!#<[$=!}M%p,6H!se$f0!yr$@QQ1sQ!ta%20f[!t43f0O6Q1lQ21!#<`$g02@jQ!#7j5a!uf;!uc&!z5/!z1%PfOO;f\!t@41!t@$!s{$^f\O2S22f1O2!s7'f1O3f0g02AIQ22p,5T_nil!s@$BO3f1O3O5i2>3HsdpB212>i2?2tr!tg$?g02BhQ1wQ1xO2eO6i2@3AHC!sO$@i2A3ARH!s3$Ai2B3ARL!s3$Bi2C3ASO!s3$Ci2D3AH!s3%Di2E3AI!sZ%Ei2F2AW!s2$Fi2G;HOLES_soun!tY%Gi2H2SA!s2$Hi2I2SF!s2$Ii2J2A!s>%Ji2K2A!sw%Ki2L2!tl&Lg02D?Q1RQ1VQ1MfS!~E$RfBQ1B!#O;C@!xZ$E7!#>n$!#OxBQ1[!#E:2Q1Qf1OLO6i2M3IMG!ta$Mi2N6VS_res!s6$Ni2O5VS_nx!s5$Oi2P2HP!w?$Pi2Q4Hlau!s4$Qi2R7Hlaunc!#::$Ri2S4Hlim!s4$Si2T3Hhw!s3$Ti2U4Huid!s4$Ui2V4Hfit!s4$Vi2W3Hve!s3$Wi2X3Hva!s3$Xi2Y3Hmb!s3$Yi2Z4Hbrk!s4$Zi2[3Hsp!s3$[i2\6sigdef!s6$\i2]3efn!s3$]i2^2k!sj%^i2_3!to'_i2`4urn!tb%`i2a3ab!ta%ai2b4sig!sO%bi2c3no!t&%ci2d3ne!sN%di2e6group!#=K$ei2f2!ui&fi2g3g!uh&gi2h3!uu'hi2i5stdi!to%i!s+$:i2j4env!uH%ji2k4arg!#Dd$ki2l5mbas!vB%li2m4brk0!s4$mi2n5rdra!tE%ni2o2!v6&oo").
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
