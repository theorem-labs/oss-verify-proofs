(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start over the launch input ProcInput, the CONFIG_RSEQ flag and the m_channel_reader fact). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA_start.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 119 of its 163 lines of code are new or changed and 176 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/TopA_start.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopA_start () := KReplay.lz_vm "#$AmI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I4ELinuxProcessSemantics?!s<2;StackLayout9EntryDraw00I!t3+4Init9Datatypes4list00C!t-J2Fs2Fs!t\K5State;InputStream00!sbQ8NetQueue!u9?bool!sF/!wQ4Z!tES;KernelBuild!v;M3Run8valid_sp!s[O9!s[%brkC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS?AsanPlanImagesB5ASEGS!tiO?!ti%mmap_base!sbO:!sb%argv!s]Venv!vcP@entry_stack_fits!w}Vid!s[O;!s[%hwcapC56Stdlib6ZArith6BinInt1Z2le!xCr8AsanInit5LIMIT!u$O<!u$%launch!te{3in!x#PB!x#%!tc%_ok_vaK!}dP6VaSize02K!}&OExecEntry01C8!v$m8TopLevel<vdso_nonexec!}%Precorded_kernel!#5/+5Lists7ListDef6Forall!#52L<Mem!~g$Type7Segment!#6W35Logic2eq!#5OL!t#0>seg_executableK!#7]@2!v8O=!vq$s!u/%s!w|xErun!t0+_reservedK!#<,@1!#::<pro!#98QA!tL4!#8c~esB>!s]$img_factsI!~uz9!t0+00!uHr;AsanTablesB6ASAN_B!vR~gesB3APHC!|F78eq_ind_rI!xaN6config00C:!u+p=!u+'Sound3APS6cfg_ofC!zn;3app!#8fz2R!uVs8!uV'2AP7a_entry!#<[{FULL!u7p5WorldDTgt_!sd-_both1M7init_pc!uE{6model0!~Kr7SpinAlg9srealize!~Ju!u8+:!v@$cs_okK!#:`:1!#Bu;4of_NI!|}~!|}$5!tm$0!{^~P3NX!w%|5SINV!t+}argH!t+|2E!w<~P;!z;$acs_of!t5~6rseq_zC!#G5O7kb_rseq!}/|!w~$_high!|Or:AxSymExec33AX23en!#YY/!#Do71!wE~4CEILC!#[L?;bv_unsign!#C-s!w7+;!w7%!sQ$!t2r9!w8$Run39env!t1x!u=,SINV0_frame!#GW;6option!#9,|!tT&!u`%!#8N~3APS:holes_stmt!uh<3nat!ueq1B:TopA_start8t_or_nil!#G8~esB7!s]$wx!w~wAcct>wx_segs_nowrap!uD~gesB<!s]$in_hull!y=~!y=%7!t7'!#86I>Riscv!sE+<find!#Qk&!#h`=Z!#h;-!}-:2!vw~!vw,hull_ok!vw~!vw&!t7'!uK~!#SH'shadow!uM~!uM+9!t9,!wt~!wt+res_len!#6+~!#6+$!t7&!uN~!uN&=!uN+hull!#^?73and!#I/~P6img_lo!#T9<fst!#L,;3add!s`=snd!u/~!u/$hi!wi~gesB?!#3/+cover!t=r>AsanNodesMmLib:!t7,K!t7q!#Rq53!|X~!|X%2s!#EcsShapeAlg5t_ni!#;Y~!#;Y$;check_soun!uAs<AsanStartupB3XN0!t-~B3XE!t-~pB3XB0!xY{4TSet!#YR8or01!#|AP5event0!v'x!}~&B>node_sys!yN}!t9'?!t9$brk2!t:~!t:&@!t:+!uO~!uO&AD!t;$mmap!uP&_OBL!t?~AE!t?+in!t@~!t@-H!t@%protect!u]~!u]-!yG&exit!#5'~!#5'$E!sZ$!t?$x!uT&all!#<0v!#7Z'2!uV%jo!x3'!uV~B9XN0!t4~!t4+E!t4~!t4,B!t4&I!#C9|7loopctx!#vx~B;!sY$b_ini!#9+84True01!tQo!#X9/=sd_!#Yg$only!#wE8iff_refl!sD83iff!s?89iff_trans!u3|;!#ZF&_!#f8t!#=g't_eq!$4PO!#pr$onfig!tcsA!#_w%?!t2%fg_eq_run".
Local Instance topa_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImagesB AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImagesB AsanInit AsanTablesB
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsBothClose AsanNodesStartX AsanNodesStartXBoth AsanSmearB AsanHeapSortB AsanStartupB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require TopLevel.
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

(** The equivalence row's target budget holds the certificate's limit.  (No such source premise: AsanInit.LIMIT is
    source_alloc_limit, 16 GiB, above the source's sanitizer budget, 2 GiB; the ASan image runs at the target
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
  Variable HS_both : Z -> nat -> option acs.
  Variable startup_plan : Z -> plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert : forall b : bool,
    check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_both (rseq_z b)) KC0 BFUEL FUEL None
          (asan_b_init (rseq_z b)) (startup_plan (rseq_z b)) = COk startup_shape.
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
    holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_B NX0 AsanInit.LIMIT (HS_both (rseq_z (kb_rseq kb)))
      (SINV0 APH Tgt_gzio_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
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
      (init_config (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase) Tgt_gzio_fuzzer_both.M.init_pc APH
         sp brk0 mbase rdraw lim (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef))
      (T argv fs).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    ltac2:(KReplay.run1z (kr_t_TopA_start ()) [] "##b\p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1S16g002;Q16Q!s1$3;S17Q17Q10Q11Q!sU%S18O1S19O1S1:Q1:g003[S1;g004IS1<!sd%!s%$7Q16O1g005E!sz+6>S1=Q1<g006^S1>g007<Q19Q1=g0088fD!sX$8mg009cS1?fCO2g00;HfC!s@$<D!s/&=;!s/&>2fIfEfDO3g00>ofB!s<$?dfA!s/$@\S1@g00A8S1Af;!st$BVg00COS1BfIfHfGfFfEfDfCfBfAf@f?f>f=f;f:f9O@!sk$Dkg00Ejg00FafNfLfKfMO4Q1BfJ!sh<<f;f:O@O3p,1PfI!sn$GYg00I;S1Cf>O1fPfM!u+$J7S1Dg00JXS1EQ1Eg00KWS1F!v4%L1f0!sd$M5S1GO3i201spB0120g00MUS1HQ!sw/!sy$NOg00P:S1IQ1EO1Q1BfM!u-$!u#7!ug$O@fQfNO4Q1FQ17g00PZ!w}%O2S1J!tO$Q:S1KQ!t=%?O1!sV$3O1Q1IQ1JO1!tG$R8g00SfQ1?g00UJS1Lg00VlS1!ua%XOg00XmS1Ng00YbS1Og00[JS1PQ1EQ1?!t+&AO1fSfPO3S1QO3S1Rg00[gS1SfS!tX$]BS1TQ1L!s3$^eS1UQ1Mg00`CS1VfSfRfPfOfN!uj:!wi$OES1Wg00b4S1XQ1?!s\$Q!s^@!xK&OFS1YO5Q!u:$cSQ!u22BO1fTfQO3O3f0p,1TfPfNO2O3i211c!x#$1g00e6!sY$LQ1MQ!u&&!tL90g00fYS1ZQ!|>$g3Q1VO1O2S1[!zg$!z#$f9f8!tv-6!zE&5f4OUg00gQ!t;%g00i:S1\Q1Ag00jYS1]!tND!vT1Fg00l7S1^!sX$OfNfAf@O6fMg00mUS1_!sp0!sl%Af@O;g00o0g010WS1`g0129S1afAO1O1Q1LO2Q!xK%Q1WQ1YO<g012oQ1VfTfS!ss$?f<fBfAO9g014RS1b!z\$FQ1=Q1^fVfU!tE$DfCf1f0O8g0166S1cO3Q1@g016Vg0186S1dQ15f!v]$eO2pB1000i221apB1122i231E!s1$3g018`fUfT!uD$CfBO6Q1b!s%$6g01:DQ1\f2f1O3S1f!tX,YfX!s[$GfFf3f1O8!s;32f1O8O3!tI%!tD'42E'!s2$4!tK+;g!wa&V!sa$!wg?!xc$OF!tj+=KS1gQ!#7Q$hi251x!s|$5S1iQ1i!vW0ZfY!t/$HfGf3f0O8Q!vR%FQ1h!ty$1!u<$1!u#1Q!yN+Z!uR$W!ts>!tq%3f2OH!s],[!s_D!uR%4f2OH!tH+!wr$62M!vI%6i271M!s1$7!vT+=m!t0&W!vVD!{=$!vT&!yd%h!t2%S1jQ1f!t{U3f1!uZ/\!s_D!tX%3!uZ3!uI-!x}&p,7T_holes!w3BIfH!#:l7<!#3%$OOg01?Q!#4[+FO1fXfUO3Q1LQ!~v$p,7HS_bothQ1`Q1afF!#>c$!uN,!tPJOFQ1^!sS$TfSfFfEO6g01A=S1k!w6$;g01A\S1lp,1TfWf0O2O1i283fs'pB0128pB0!v+$0000fRO:g01C>g01DeQ1?O1g01FL!{3+g01H8!u<$!~@$0O2O2Q1G!{2&gQ1E!sX$Ia!us$eg01JeQ13!#:U$1KCS1m!sJ$!{O1g01Keg01MQ!#9d%1!tU$Ph!s5'RSg01T?!#6]$O2g01UkQ1DQ1JQ1Jg01WX!#4-$X3!sX$!tl%g01YU!#<L$f0O3O2S1nO2!sO%Z2Q1n!sM+ZO!sM/!t-$Zl!sp$O2O2i292iv!vK$9Q1K!v4$!uE$\Ng01^=!td-_f!#:F2NO1f`f]O3S1oO3S1pQ1OQ1pQ1Sf`O1Q!#<N%Q1U!xe&`f_f]!{;>!xq$OES1qQ!#<?$`f_f^!sY@!yN&OFS1rO5g01aIS1sQ!y7'Q!y2&_!y2%!y'5S1tg01bmS1uQ1_!t?0!t;%NfMO;S1vfZp,=startup_shapeO5S1w!t+$\fZO2S1xg01dK!v=$of?p,3IT0p,6IT0_ok!|++!{z&N!#G2$y!|;/y!x~$f8g01gXg01i8f6f5f4f3!|I,!v1E!v/+zQ1^!sV$\f[!u>$6S1{!#>%&Q1t!vD'!vG%fQ1Zg01jX!vR'af1O2O1O2!vH%i2:2f!#Dd$:!s+$4!s+$3i2;1h!s1$;Q!}N-l5!#D5&1lOS1|!#Ck%!s--O3!wa'!s8,Q1ZQ17!sM12S1}O3!x%+12!s2%;fZp,3KC0g01mE!w<'!w,-zQ1{fZf2f4f3!#4j%?g01o0!sR=5f1!sT$;f9O?g020\!sRM2I!sR?2!sT+!#BG$0OCg024:!sZU5l!sZU7a!sZ<O9g029M!yn&!yl%KfHfGfXfVfFf]fZfY!#;T$UfTfN!y}+MfLfBf!sn%bQ1j!za,bfa!zeB!}n%1f0OHf0i2<1H!xA$<!s+$7!xS%!zc%of?ORg02;!#5v$o!u658g02<m!sD?>S!sD?@9!sD<f7p,4FUELp,5BFUELQ1mg02A_O1p,<!~k'plan!}r&2CD!s0$!#312!sT-cert!~^+Q1v!#6''qQ1rQ1uf<g02DkQ1}Oh!{q'g02EG!#5&3`!#5&<~Q!#4}$!wN/!wJ%OfNO;S20f[!sm']f[O2S21!u+5!t@$!tP+Fn!#6K+]O2!#<[&=3tr!#<[$=!}M%p,6H!se$f0!yr$GLQ1sQ!ta%20f[!t43f0O6Q1lQ21!#<`$g02GeQ!#7j5a!uf;!uc&!z5/!z1%PfOO;f\!t@41!t@$!s{$^f\O2S22f1O2!s7'f1O3f0g02HDQ22p,5T_nil!s@$BO3f1O3O5i2>3HsdpB212>i2?2tr!tg$?g02IiQ1wQ1xO2eO6i2@3AHC!sO$@i2A3ARH!s3$Ai2B3ARL!s3$Bi2C3ASO!s3$Ci2D3AH!s3%Di2E3AI!sZ%Ei2F2AW!s2$Fi2G;HOLES_soun!tY%Gi2H2SA!s2$Hi2I2SF!s2$Ii2J2A!s>%Ji2K2A!sw%Ki2L2!tl&Lg02KFQ1RQ1VQ1MfS!~E$RfBQ1B!#O;C@!xZ$L>!#>n$!#OxBQ1[!#E:2Q1Qf1OLO6i2M3IMG!ta$Mi2N6VS_res!s6$Ni2O5VS_nx!s5$Oi2P2HP!w?$Pi2Q4Hlau!s4$Qi2R7Hlaunc!#::$Ri2S4Hlim!s4$Si2T3Hhw!s3$Ti2U4Huid!s4$Ui2V4Hfit!s4$Vi2W3Hve!s3$Wi2X3Hva!s3$Xi2Y3Hmb!s3$Yi2Z4Hbrk!s4$Zi2[3Hsp!s3$[i2\6sigdef!s6$\i2]3efn!s3$]i2^2k!sj%^i2_3!to'_i2`4urn!tb%`i2a3ab!ta%ai2b4sig!sO%bi2c3no!t&%ci2d3ne!sN%di2e6group!#=K$ei2f2!ui&fi2g3g!uh&gi2h3!uu'hi2i5stdi!to%i!s+$:i2j4env!uH%ji2k4arg!#Dd$ki2l5mbas!vB%li2m4brk0!s4$mi2n5rdra!tE%ni2o2!v6&oo").
Qed.

  (** Every valid start, read as the launch input of [asan_boot], at any limit at or above the certificate's. *)
  Theorem asan_startup_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_both.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_both.M.init_pc APH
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
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_both.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_both.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    exact (asan_startup_lim SanitizerBudgets.lim_target LIMIT_le_target).
  Qed.

End StartupGen.
