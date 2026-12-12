(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatExec SeqExec StepTac StoreOk StreamSim WsegFast Frame MemSplit StartupTac ArgvEnv RefLayout DrawDefs. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require S9StartupDefs S9Startup S9StartupFacts S9ExitBase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image InitMem Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PImgRun.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PState. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrFeasNull. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrRoom.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP9 Require Import S9HBase S9HConv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9MainPreH () := KReplay.lz_vm "#$}=I4ELinuxProcessSemantics?!s<2;StackLayout:LaunchAuxv00!sgK<MemImageType8PhdrInfo00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!v&V7la_rseqI!t/+4Init9Datatypes4bool00!sF25Logic2eq!s@4!s`-list00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Arr4u64sC!tM+5Lists7ListDef3mapI!w?=Z00C!x$@7Z_to_bvC!uU;3appK!urA!w}>1Z!xCI1!uV<nth!tM<3nat01!uWA;bv_unsigned!yPW?la_sysinfo_ehdr!sjW;cw_l1i_size!sfW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszC56Stdlib6ZArith6BinInt1Z4of_NC!#81V7ph_ad!{=M!sc06ph_ent!sb\num!#3A?1!#4#A1!~xA2!wxXbuild_auxv!#8A<prod!#;7-!sF81!#3uWAT_SYSINFO_EHDR!sjW@AT_L1I_CACHESIZE!skWD!sk/GEOMETRY!t\]D!t\gD!t\e?AT_L2!t[aC!sj-!tZd3!tZf3!tZe>AT_MINSIGSTKSZ!siW8AT_HWCAP!scW9AT_PAGE!tIY9AT_CLKTCK!sdW7AT_P!|zZ8!sb$ENT!sc]NUM!u+[BASE!tG[FLAGS!sc[EN!y~Z6AT_UID!ug[E!sbZ6AT_G!tE^!sbZ9AT_SECURE!sd[RANDOM!sd[EXECFN!sdWDAT_RSEQ_FEATURE_!#4OZ=!so'ALIGN!wG[NULLC!#NZ68eq_ind_!#@OK>Riscv!sE+@word_to_le_bytesK!#Oh:1!#OHx6MStateC!#NF%_!#Ku-!#PaxMem3le8C:!t+s4UnpW7PlainS9;RM!sG$Tree:rauxv_list!tDz4MrP9:S9MainPreH9!t?$vals!z0W:!sd$!x}$!#Ug8or00!#H[;2lt!sB>e!#E+;6option00C8!vBs7CatExec6w!{J7!tQ52C;!wm~!wm,2SD6envp_w!t?~!t?3!xK$w!y-K5!}U$8in_hwcap!tv~!tv24pn!v5~!v54:progname_w!z>u8DrawDefs6lw_val!t0~4rnd4!t-~8canary!vDxMemSplit>!}]%_outsid!#38<3nat!#47=3add!sC<6of_na!#4X<3pow!#9wt6Common7RunDraw:atop_range!#6g73and!#e1z8RunConst4ATOPC4!u~&9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!#@;8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!xv<>pow_pos_nonneg!wm84True!zG>:pow!sf9!{2,:comparison!sp>7!sL%eI!uJ5:ZM!uU,!s\$!yA$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#\_<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op2!spG7K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!tB=bool!tB8!sx-=!sx0C!y]<4find!#JZ~e<!#JO&_lit!zpF5!w}I5!#rr;6length!#E~|D!t/%_N!#NX-!#4vA8or_morph!#6[Beq_iff!sL69SatDivModCZ_mod!#4a%!s,&!#<8<modulo!#4b<div_mod!#8a73no!#<r=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!v,$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#8v<!#SOy9LiaTuning9zify_done!#8I?2!|9F8!sJF6!#55D!#Mf~!#Mf2D_main!t?~!t?0ME7len_av'!#MgP7in_argv!s\Uenvp!s\K3Run?total_arg!#U$2!$#P06Forall!#=;,!sF%4List2In!#X~~!#X~18!#X~$ok!x4~!x43RC_a1_1!#7zt9Ref!#bp%rnd_facts!x-O<run_segments!wK~inS94PImg5psegs!v#u6RunCtx6rc_inp!t-|5rc_s!t,~rc_mbK!}mP6VaSize02!x,u5WorldVSrcO_!sk$!sp9_repro1M5phdrs!tU~!tUI7init_pc!#=/24Znat5Nat2Z9i!#N1&!#5yP<sp_window_lo!sa\hi!#lZWat_random_ptr!#8%Qkb_rseq!s\Q9in_kernel!#3YNAentry_stack_ima!#V|4Peano2le00!#C<13Nat3add!#[DuPropExec3rdn!wDW<!uF%to_mem!#faC!$;x;6firstn!sE;5skip!tnX?!y4,!#IF%!sjU9ed!sj&!#:G~;lay_bsb_len!{n[execfn!{nO!#zN/ed_top!{sU!tE%!#pt~!#pt,?u64s_!#r;,!}:N;launch_aux!#D3Q6in_uid!s[Ugid!v7~!v7/>!v2,!yZ[!#t2$count!#8t=6inj_le!#WpA!#b$B7!#cd%K!#X??!#_</3!#VBC5Psatz!#M47!sO84!#M]=3Pol!$=D-!$>&5!t_L2!u\N2!s{K5!sOK7!tLN1!#Qu?3!#QQE7!#[0H!#aDE5!sIE4!#gB75Fals!#gC>3sub!$&S9x01!$SW9x!#m+z4Step8rw_cell!#K5~!#K5':RAUXV_CELLI!uIx5Cells4cell00K!t1~!t1%1!#Qky6!#R~$4MM159!s2%Rep2wz!$/M|8!#w,$at!#t0~nst6SECRET!{l83and!#C3-!|i/proj2!zb~inS9=!#W>%_iface5RHEAP!v,u4Spec6P!#J$$ps_ini!w;z5Image9reservedZ!#S/xHit:vdso_resvZ!{x~!{x&3<!s2%Blocks5bloc!#\'~!#\'1@main_!#Mk$!y7%!#BE}7S9HConv?!}S'_of_!#MIY!$85$size!$$y{!#O=0;!v6~S9HBase2OP!#PP$!#Qn4mulC3!$cs$7tactics<f_equal_hel!#~C+5Arith8PeanoNa!#RS+!#E_<7inj_!sI/!si7!#o55!si3mul!$ef@6bv!t6$!x\J6BvBase;nat_to_wor!#Tiu7StepTac<word_add_nat!#QW~8!#gF$ff!#8f76!$FR$!sB<sy!#SD~t=rea!$^?$_all!#44~!#440<me_rdn_above!#GCE3!#>w|2wa!#;jy5KLink2wz!$:A~secret!$=_~s<!t2&!#[P$!t6}9w8_!t9%!#3]@D!$MN,_in!$9J$!sYA:bv_modulu!$$%B9and!$$&$!$vi=N00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module SD := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9StartupDefs.
Module SS := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9Startup.
Module SF := OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S9StartupFacts.

(* [comment removed for export] *)
Lemma rw_cells_of_rdn_gen {RCa1 : RunCtx}  : forall (M : word -> option byte) A cs,
  cells_wf cs ->
  rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa A) (cells_size cs) = Some (cells_bytes cs) ->
  store_ok (run_segments psegs rc_inp rc_sp rc_mb) M (wa A) (cells_size cs) = true -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M A cs.
Proof.
  intros M A cs WF H S HA Hn. split; [split|].
  - exact WF.
  - eapply bytes_at_of_rdn; eassumption.
  - apply wr_at_of_store_ok; assumption.
Qed.

(* a worker port727 (): the auxv as rauxv_ok states it. [auxv_vals] lists StackLayout.auxv_entries' values in
   its own order (the flush port's VS, Plain/RDriver_kit rauxv_ok_init); u64s_rauxv_list says rauxv_list over them
   serializes to auxv_bytes, for either CONFIG_RSEQ value. *)
Definition auxv_vals (la : LaunchAuxv) (ph : PhdrInfo) (entry uid gid hw xfn : word) : list Z :=
  map bv_unsigned
    [la_sysinfo_ehdr la; cw_l1i_size (la_cache la); cw_l1i_geom (la_cache la);
     cw_l1d_size (la_cache la); cw_l1d_geom (la_cache la); cw_l2_size (la_cache la);
     cw_l2_geom (la_cache la); cw_l3_size (la_cache la); cw_l3_geom (la_cache la);
     la_minsigstksz la; hw; Z_to_bv 64 4096; Z_to_bv 64 100;
     Z_to_bv 64 (Z.of_N (ph_addr ph)); Z_to_bv 64 (Z.of_N (ph_ent ph)); Z_to_bv 64 (Z.of_N (ph_num ph));
     Z_to_bv 64 0; Z_to_bv 64 0; entry; uid; uid; gid; gid; Z_to_bv 64 0; xfn].

Lemma u64s_rauxv_list : forall (la : LaunchAuxv) (ph : PhdrInfo) (entry uid gid hw rnd xfn : word),
  u64s (rauxv_list (auxv_vals la ph entry uid gid hw xfn) (la_rseq la) (bv_unsigned rnd))
  = auxv_bytes la ph entry uid gid hw rnd xfn.
Proof.
  ltac2:(KReplay.run1z (kr_t_S9MainPreH ()) [] "#&I/p%1p%2p%3p%4p%5p%6p'2g0000g0011g0021S10g002TS!s6$32S12Q!s%1g003WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%1g004<S1;f7O1g0058S1<Q1<g005XS1=g0062S1>Q10Q11Q15!t2%?O1S1@g006RS1Ag0081S1Bg008MS1C!t$$Cg008kS1DQ19f0O2i201zpB0120S1Eg009QS1F!sN%9nS1G!s1%:NS1Hg00:lS1IQ16!t>%JQ!sF';QS1K!s1&mS1LQ1B!t=+<LS1MQ!u^%N!sX$:g00=6S1Of9O1!s8+>:S1Pg00?:S1Qf9!t1%R!sE+@7S1SQ!s@,T!s@+A7S1U!s@-V!s@+B7S1W!s@-X!s@+C7S1Y!s@-Z!s@+D6S1[!s@-\!s@+E5S1]!s@-^!s@+F4S1_!s@-`!s@+G3S1a!u],f4!s-%Q!wG$Q1HQ!yM4Q18O1!s$02S1b!s]:I!s/-!z#&cO1S1dO1S1e!sf,f!sf/g00H6S1gg00HTS1hf8!sM'i!t51gg00IQS1j!sH,k!sH5JMS1l!sH,m!t92KIS1nO2S1o!s?'!s/&f7!s-&6!s-25!s-1!sW,2g00KgS1pQ1:O1S1qO3!s$T4S1rQ1nO!wO%C!wI1!vm%!vg&sO1S1tO1S1u!s7%v!sY'!{P&LGS1wQ1LO1Q!sz5IQ!s]'x!s]/Q1wQ!s[&O1S1yQ!t\8IQ!tG%z!sL%{!sh4yO1S1|!tE9!s[&}!s[4|O1S1~Q!uv;IQ!ui$20O1S2!yP$S22!sk4~O1S23!tH8!s['4!s[323O1S25!ub;!t@%!#3Z$27!sc45O1S28!t@9!s[&9!s[48O1S2:!v?9!{~$S2;!s[4:O1S2<!s[66O1S2=!sV4<O1S2>!sV6cO1S2?!sV4>O1S2@!tc9!#7i$2A!s[4@O1S2B!s[9!zh%2C!s[4BO1S2D!s[64O1S2E!sV4DO1S2F!sV6!y$$G!sV4FO1S2H!tc9!tf,IO1S2J!sc4HO1S2K!sc6!xX$L!sV4KO1S2M!t;94!t8%N!s[4MO1S2O!s[5!z'%P!sV4OO1S2Q!t36dO1S2R!sV4QO1S2S!tc9!xm$TO1S2U!s^4SO1S2V!{q8!vN%WO1S2X!s^4VO1S2Y!uF6!zZ$Z!sV4YO1S2[!t66eO1S2\!s7'MQ19f3O2S2]!u:1I!t]$!v|%^!t+4[O1S2_!t+,pQ1CO1!#6}E!s$hQ1F!tW$<Q1>!tG$f0!u302T!u-%`!v}1W!s<%a!s<&!s/+1HQ17O1S2b!u?3S2c!s9'i211rn011210002000!tB+n!s/-!sf,S2d!sk$4O1g00LfS2eQ1Fg00Me!#Cj$O2S2fQ1GQ2fg00NES2g!#D''NeS2hQ!#AW$O4S2i!sN%Q!sI-OiS2jQ1RO4S2k!sE5PnS2lQ1TO4S2m!sE5R7S2nQ1VO4S2o!sE5S<S2pQ1XO4S2q!sE5TES2rQ1ZO4S2s!sE5UIS2tQ1\O4S2u!sE5VQS2vQ1^O4S2w!sE5WUS2xQ1`O4S2y!sE5X]S2zQ!#B3$O4S2{!sI5Y`S2|f4O4S2}!sD5Z]Q1bO4S2~!sB5[[Q1fO4S30!sB5\YS31Q1iO4S32!sE5]US33Q1kO4S34!sE5^RS35Q1mO4S36!sE5_OQ1oO4S37!sB5`K!sB&8!sB5aHS39f7O4S3:!sD5bES3;f6O4S3<!sD5c@S3=!sD%>!sD5d<S3?f5O4S3@!sD5e7S3A!sD%B!sD5f3!u$&C!sB5g1S3Df3O4S3E!sD6oS3Ff2O4S3GQ1pQ2fO1S3HO3!s$UQ1FQ2f!#3+%2f!#3+&!t>1hm!#FI%2aO2S3IO4S3J!sM5j6!sM'bO2S3KO4S3LQ!tf%S3MQ3Hn010!s#$2010!t76k8!v1$!sZ$S3N!tq$1O3f0g00l4S3O!sP$Of8O1!s0$=Q1@Q1FQ1?g00lRS3PQ2!#HE'JO2S3QO2S3R!sJ%Q!sE$f0O2S3S!s9/!sX'vO2S3TO2S3U!sE7M!s+$RO2O2O2S3V!sJ7xO2S3WO2S3X!si=T!si'Y!sJ7{O2S3ZO2S3[!si=V!si'\!sJ7}O2S3]O2S3^!si=X!si'_!sJ62!s@$`O2S3a!si=Z!si'b!si74O2S3cO2S3d!si=\!si'e!si77O2S3fO2S3g!si=^!si'h!si79O2S3iO2S3j!si=`!si'k!si7;O2S3lO2S3m!si=!#6j$!sm&n!sm7=O2S3oO2S3p!sm;f4!sf%qO2S3r!sk7?O2S3sO2S3t!tZ=b!sl%uO2S3v!sl7AO2S3wO2S3x!sl=f!sl%yO2S3z!sl7CO2S3!zm$|!sl=i!v2'}!si7EO2S3~O2S40!si=k!si&41!si7GO2S4!sE$3!si=m!si'4!si7JO2S45O2S46!si=o!sg%7O2S48!sl7LO2S49O2S4:!sE&!sN9NO2S4;O2S4<!xv<7!t~'=!sh7PO2S4>O2S4?!sh<6!sf%@O2S4A!sk7RO2S4BO2S4C!t}'!sN8UO2S4DO2S4E!t;<5!t;%FO2S4G!sk7XO2S4HO2S4I!t;'!sN8ZO2S4!wU$K!vb@\O2S4!w7$M!sE7]O2S4!w-$O!sE7^O2S4!vc$Q!uI<!uG$!vB$SO2S4T!sn7`O2S4UO2!sB03IO2S4!#8l&4!#8u03K!sT21oO2S4W!sT'WQ1pQ1?O1S4XO3O3S4Y!#=A&S4Z!s,%[!s,%\O!#=p?O3S4]!s,%^!s,%_!s,%`!s,%a!s,%b!s,%c!s,%d!s,%e!s,%f!s,%g!s,%h!s,%i!s,%j!s,%k!t9%O3Q2e!#=f&!#HV'!#H@'!#H&'!#Gl'!#GV'!#G@'!#G&'!#Fl'!#FV'!#F<'!#F#'!#El&!#EY'!#EC'!#E,'!#Do'!#D\'!#DI'!#D4'!#Cw'!#Cb'!#CM'!#C8'!#B}'!#Bh'3G!s/'!#A;&3LQ!#@<$S4lO3!s$V1S4mO3i221bpB0122Q!#@z%PQ1Q!#am$S4n!#A&1Q!#@g0!#Lx&2S4o!s>'!#@V'SQ!wq-4mO3!t51S!t5-p!t5<!s~6!tG%!|5$q!s:'X!tC-j!u]/!tG6U!tG-r!tGN!t<6!tY%TO2S4s!s:'[!tY-i!w<3!t]6W!t]-t!t]`!tR6!to%VO2S4u!s:'^!to-h!to3!ts:Y!ts-v!tsr!th6!u,%XO2S4w!s:'a!u,-g!u,7!u1:[!u1-x!u1~!u1%!t~6!uC%ZO2S4y!s:'d!uC-f!uC;!uG:]!uG-z!uG~!uG;!u<6!uY%\O2S4{!s:'g!uY-e!uY?!u]:_!u]-|!u]~!u]M!uR6!uo%^O2S4!#EB'!#Ij'SQ!#:{$O!usUa!#P~5!uk~!ukP!u`6!u}%`O2S4~!s:'!#K~'SQ!#>%$!s$G!v%4f3!u|~!u|q!uq6!v6%!#Ne%S5!#K6'!#NK'SQ!#AD$!s$K!yA6b!v?~!v?~!v?$!v06PQ2:f4O2S5!#N8'!#Q+'SQ!#Dq$!s$O!vP6f!vP~!vP~!vP:!vF6!z5%bO2S5!#Ip'!#S{'SQ!#H]$!s$S!vg6!#L%$gQ1hf7O!$#M$53!v{~!v{~!v{L!vp6!w5%fO2S5!#UA'!#WD'SQ!#Ls$!s$W!w9?j!w9,5!w9~!w9~!w9^!w-6!wK%iO2S5!#YG&!#Z~+SQ!#QG$!s$[!wO?l!wO,7!wO~!wO~!wOp!wD6!wa%kO2S5!#YO&!#^v+SQ!#V1$!s$_!we6o!wQ~!wQ~!wQ~!s8$!wF5!wc%mO2S59!sC'!#bp'!#nq&!#b<'!s8,!#a~&!#ad'!#aN'!#`a'!#`s4!#`]'!#_p'!#`&4!#_l'3SQ!#\_D!s$c!#EG46!yP~!yP~!yP~!yP9!yE5!#b1+:!s84!#hE'!yW+!yEs4W!yE&S5:!xL'S5;O3!s$u!yK55!yK~!yK~!yK~!yKpPQ2:f7O2S5!#3}'!#nD'!yg+C!s8,!xe~!xe04!xe~!xe~!xe~!xeo!x[6!xw$6O2S5!#9m'!xe'!s8,!#s:'!y1+I!s8,!~{,!s$w!y952!y9~!y9~!y9~!y9~!xu0!y/>!y]$5O2S5>!sB'!y9'!s8,K!tD4!#xF'SQ!#uh$!s$~!s$$!ye51!ye~!ye~!ye~!ye~!yeJ!y[Z!zC$3O2S5!#AA'!#~Y'SQ!#|h$!s$~!s$+!y{-g00mZS5@Q1@!#|K,!$;3%Q!$F8$8O1O4S5A!sD4jQ4nO4S5!$>v2Q2lQ4pO4S5!$>t2Q2nQ4rO4S5D!s@4pQ4tO4S5!$?22Q2rQ4vO4S5F!s@4tQ4xO4S5G!s@4vQ4zO4S5H!s@4xQ4|O4S5I!s@4z!#kM%O4S5!$>y2Q2|f3O4S5K!s?'!#~]3!sQ+31Q5!sR$L!s@43Q55O4S5M!s@45Q57O4S5N!s}'!$#83!sR,9f6O4S5O!s?4;f!t+$P!s?4=!s?%Q!s?4?f4O4S5R!s?4A!s?%S!tT'!x943Df2O4S5T!s?4Ff!va$UQ!$$7[5VO2!$/O/1O2S5WO2S5Xg00n4S5Yf1O1O6Q4SQ5Yf2!s2$3qQ5Yf4!s>%FQ5Yf5!s2%@Q5Yf6!s2%7Q5YQ1oO1S5ZO6!t4/Q57O2O2S5[Q5YQ57O1S5\!sI3!$3L$5]!sI$5O1S5^!sI33!sI%_!sI$!uE$`O6Q3y!tG$fO1S5aO6Q3u!s6$bO1S5bO6Q4NQ5Yf3!ts$!su/!zR&!sy$c!sY$!s7%1S5d!sQ24|!sM%eQ5YQ4|O1S5f!sI3z!sI%g!sI$zO1S5h!sI3x!sI%i!sI$xO1S5j!sI3v!sI%k!sI$vO1S5l!sI3t!sI%m!sI$tO1S5n!sI3r!sI%o!sI$rO1S5p!sI3p!sI%q!sI$pO1S5r!sI3n!sI%s!sI$nO1S5t!va3O!va,!w<%O!va'vO6!#<L-g00oeS5wQ3QO1S5!#:1'wQ5uO1S5y!s7,3TO1S5z!sH-sO1S5{!sH-WO1S5|!sH-qO1S5}!sH-ZO1S5~!sH-oO1S60!sH-]O1S61!sH-mO1S62!sH-`O1S63!sH-kO1S64!sH-cO1S65!sH-iO1S66!sH-fO1S67!sH-gO1S68!sH-!sY$9!sH-eO1S6:!sH-lO1S6;!sH-!tE$<!sH-!uS$=!s7,4NO1S6>!sH-sO1S6?!s7-uO1S6@!s7-wO1S6A!s7-yO1S6B!s7-{O1S6C!tV-_O1S6D!sH-~O1S6E!sH-!w'$F!tg-2O1S6G!sH-[O1S6H!sH-5O1S6I!s7-7O1S6J!s7-9O1S6!#>M&!s@0;O1S6L!s7-@O1S6M!s7->O1S6N!s7-FO1S6O!s7-BO1S6P!t+'!s@/DO1S6Q!ue-qO1S6R!sH-HO1S6!#MB&!s@0JO1S6T!u&7LO1S6U!s7-SO1S6V!s7-PO1S6W!s7,5XO1S6X!sH-UO!{/-3IO1S6!$Pl&!s/+5wQ3K!sN/1!yL$Z!sN'ZQ!$?[%6!#H_~!#H_'!s$/Q5VO3e!#35&AQ1BQ1!$|{$!yb%!$l+'!$jH1!$|3+Q!${~&!$Uw'!s3$4n!s/'p!s/'r!s/'t!s/'v!s/'x!s/'z!s/'|!s{'a!s{,f3!s;'!$yi'!$y2&5!sA'5!$w?&5!$wh%Q!$x&4!$wr9!${F&!${N+!sW'1Q!$wuY6\!$iX/!$wK/Q!$wF&!sK2!$w91y!sF3!$vo1|!sF3!$vZ1~!sF2!$v5123!sF34!sF15!sF3!$u[028!sF3!$uF02:!sF3!$u102<!sF3!$ty02>!sF3!$ti02@!sF3!$tT02B!sF3!$t?02D!sF3!$t/02F!sF3!$sw02H!sF3!|812K!sF3!$sJ02M!sF3!$s502O!sF3!$r}02Q!sF3!$rm02S!sF3!$rU02V!sF3!$r=02Y!sF3!$r,02[!sF3!$qu&4!tW'!$qY12_!sX,!$qQ~!$qQ4S6]!#5'%2cQ!$oh+Q2eQ!$ee%GQ2fQ!#O}'!#Ol'!#O['!#OJ'!#O9'!#O$'!#No'!#N^'!#NM'!#N8'!#N$=!#Mo'!#M^'!#MM=!#M='!#M,'!#Lu'!#Le'!#LU4!#LE'5UQ!$i+XS6^!vH&3MQ!$gN+e!#zO&O!$=H?!$f{+!#<b&!$fJ+!#<A&!$eq+!#Z{&!$e@+!#Z{&!$dg+!$E5'!$d6'!$Bl'!$c]'!$@5'!$c+'!$=H'!$bS'!$:J'!$av'!$71'!$aC'!$3_'!$`g'!$/b'!$`3'!$'O'!#G6&!#Z{'!$_%'!#Z{'!$^P'!#Z{+!#[G'!$]^3!#zH~!#zH%!t:,!#C;&!$Zb'!#Zq'4TQ!$Xf$S6!$W{$6!$6DCS6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6k!s,%l!s,%m!s,%n!s,%o!t9%!$X[~!$X[~!$X[Z!}7&!s$S1S6p!$,@1!$X1=!#eh43SQ!w8-!sr5!$WnN!#f\43SQ!xE%!t0>!$WW`!#gf43SQ!yh%!tFB!$W@r!#i-43SQ6!#\O7!t\6!$W%~!$W%$!$Tv5SQ6k!tn7!tr:!$Vj~!$Vj:!$V_76j!u+;!u0:!$VS~!$VSL!$VH76i!uB?!uF:!$V<~!$V<^!$V176h!uXCO!u\8!$V1~!$V1u!$U~76g!upE!s$%!uv4f!$K>~!$K>~!$K>83SQ6f!u}E!s$,!y#6!$Uo~!$Uo~!$Uo8!$Ue76!$b7C!s$3!vF6!$Ue~!$Ue~!$UeJ!$UZ76!$bxG!s$3!v\5!$UF~!$UF~!$UF]!$U;76!$ciK!s$3!vr6!$?4~!$?4~!$?4~!w+%!$d[O!s$3!w06!$T`~!$T`~!$T`~!$P57SQ6!$eQS!s$3!#6z5!$TU~!$TU~!$TU~!$TU6!$TJ~!$TJY6!$glW!s$O!#Ck4!$TJ~!$TJ~!$TJ~!$TJ~!$TJm!yE%S6!#sS'S6rO3!s$u!yK5!$TJ~!$TJ~!$TJ~!$TJl!$T@I!x[~!x[0!$T@~!$T@~!$T@~!$T@~!$T6[6!$#<V!s$L!y/5!$T6~!$T6~!$T6~!$T6~!$T6F!$T+[6!$|A[!s$O!y[5!$T+~!$T+~!$T+~!$T+~!$T+|!$Sz8Y!y'E!s$i!yq/!$Su1!$&a~!$&a~!$&aO!#we[sO2Q5XQ!$OV_ZO6Q5[Q5\O6Q5]Q5^O6Q5_Q!$NU'!$NM&!$NE25cQ5dO6Q5eQ5fO6Q5gQ5hO6Q5iQ5jO6Q5kQ5lO6Q5mQ5nO6Q5oQ5pO6Q5qQ5rO6Q5sQ5tO6Q5uQ!$K/2Q!$Jz+!~M'!$Jj+!$Jb'!}9+!$JR'!~D'!$JB'!$J:'!$J2'!$J&'!$Iz'!$Ir'!$Ij'!$Ib'!$IZ'!$IR'!$IJ'!$IB'!$I:'!$I2'!$I&'!$Hz'!$Hr'!$Hj'!$Hb'!$HZ'!$HR'!$HJ'!$HB'!$H:'!$H2'!$H&'!$E\'!$Gr4!$Gj'!$Gb'!$GZ'!$G8'!$GJ4!$GB'!$Fx'!$G24!$G&4!$Fz'!$Fr'!$Fj'6XQ!$Ec~!$Ec0Q6s!$E[A!$7_'!$9$%!$7d7!$4K+H!$4K-n0112201020101pB2122!t:+g011Cg0139f7f6f5f4f3f2f0O7Q!&Ew$Q5WO3O1g014j!sI01f0O8O3ei233xfnpB0123i243rnd!s3$4i252hw!s2$5i263gi!s?%6i273u!s3&7i285entry!s5$8i292ph!s2$9i2:2la!s2$:o").
Qed.

Lemma rauxv_list_len : forall vs (r : bool) z, Z.of_nat (length (rauxv_list vs r z)) = 2 * Z.of_nat (auxv_count r).
Proof. intros vs r z. unfold rauxv_list, auxv_count. rewrite length_map. destruct r; reflexivity. Qed.

Section ME.
Context {rc : runConstT}.
(* a worker port727 (): the launch is one ProcInput (S8Startup / S8StartupDefs as a worker ported them):
   av / ev / uid / hw are its fields; the main entry also names the launch's mmap base. *)
Variables (sp0 : word) (inp : ProcInput) (mbase : word) (rdraw : EntryDraw) (tid : word).
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
Local Notation av := (in_argv inp) (only parsing).
Local Notation ev := (in_envp inp) (only parsing).
Local Notation uid := (in_uid inp) (only parsing).
Local Notation hw := (in_hwcap inp) (only parsing).
Variables (regs : bvmap 5 word) (mem : word -> option byte).
Hypothesis Hva : valid_argv av.
Hypothesis Hlo : 0x7fff80000000 <= bv_unsigned sp0.
Hypothesis Hhi : bv_unsigned sp0 <= 0x800000000000.
Hypothesis ME : SS.main_entry sp0 inp mbase rdraw tid regs mem.
Hypothesis HCAN : CAN = DrawDefs.canary_w rdraw.   (* [comment removed for export] *)
Hypothesis HSEC : SECRET = bv_unsigned (DrawDefs.secret_w rdraw).   (* [comment removed for export] *)
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
Hypothesis Hve : valid_envp ev.
Hypothesis Hal : bv_unsigned sp0 mod 16 = 0.
(* a worker port727 (): the launch facts RefLayout's 727 layout reads (me_rauxv only uses them). *)
Variable brk : word.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
Local Notation ENTW := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) (only parsing).
(* [comment removed for export] *)
Variable M : word -> option byte.
Hypothesis AG : forall a : word, bv_unsigned a < 0x94000 -> M a = mem a.
Hypothesis AGv : forall a : word, bv_unsigned a < bv_unsigned sp0 - 8388608 -> M a = mem a.   (* a worker (A1) route (A): below the 8 MiB stack area, where the vDSO pair lies *)
Hypothesis AGhi : forall a : word, bv_unsigned sp0 <= bv_unsigned a -> M a = mem a.   (* [comment removed for export] *)
Hypothesis GR : OS.mem_grows mem M.                                                  (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma D_main_none : forall a : word,
  bv_unsigned a < 0x22e60 \/ 0x932a8 <= bv_unsigned a -> SD.D_main sp0 inp rdraw tid a = None.
Proof.
  ltac2:(KReplay.run1z (kr_t_S9MainPreH ()) [] "#+lmp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0021S10g002TS11g0032S12Q!s%1g003WS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g015iS1:g016CS1;g00<LS1<Q18f0O2S1=g00:NS1>!t15:lS1?Q1?!s:'?Q!s5,?Q15O1!s$?S1@O2g016_S1AQ!t-0?!s+:2Q!t>34!st,B!t%/C!s1,D!s>/EQ1=O2O2g00l4S1Fg017;Q10Q11!u#$S1GO1S1HO1S1Ig017]S1JQ!s%o9g019>S1KQ!t4%LpB0000S1Mg008kS1NQ18Q!w54!v|4?!v9:!xb&O!s,%P!us/Q!s1,RO1S1S!sC/TO2S1Ug00lRS1Vg00LGS1WQ!s%7g00;mS1X!sc,Y!s1,Zg019`p,3sp0p,3inpO2S1[O2S1\O3S1]Q!uX<!uC+CO1S1^O1S1_O1S1`!tv,O1S1aO2S1bQ1VQ!t;$;Q!t;3cO2S1dO3S1e!t;:!y&0fO2S1g!sv+=BS1h!ss&1O2S1iO3S1j!sp7!wG+!tu$k!tu1lO2S1m!s}%!uj@7!s^/!tA%nO2S1oO3S1p!sa:!xm+!vE$qO1S1rO1S1s!tQ/tO2S1u!uP+>9!uM%p,5rdrawO2S1vO2S1wO3S1x!uX=r!uP1yO2S1z!s}+?h!s}5{O2S1|O3S1}!s}:!{/2!{8/B!v/1S1~!s7220O2S21!vz/g00KIS22O2S23O2S24O3S25!w|@!s}$S26!t$/7O2S28Q!se%9!wC9!sX1:O2S2;!xV45O1S2<O2S2=O2S2>O3S2?!x;=`O1S2@!s~/AO2S2B!yV=!~9,2S2CO2S2DO3S2E!ui9!t&1FO2S2GQ!td%H!}HC!s%%QO1S2IO1S2J!sq,!sw'KO2S2L!vU&M!w<@2Q2JO1S2N!s`%O!sm/PO2S2Q!uj&2LO2S2RO3S2S!sx:!#4p-2TO2S2U!sc'UO2S2VO3S2W!sc:!|9/2XO2S2Yg009nS2ZQ1!v3%G!s[$3O1O2g00KgS2[!#7]$2\O3S2]O3S2^!xC=!s2'!vU%_!t8%!#4|02aO2S2!#4|$Y!sp1!#7p$2cO2S2dO2S2eO3S2f!v{<2!yZ$g!t'/hO2S2i!t'%p,3ti!sn$jO3S2k!xd?!wc%!sp/lO2S2!#4|@?Q!#5Y0O2S2nO2S2oO3S2p!t>=!yv$!v=%!tC1qO2S2r!x@'rO2S2sO3S2t!tP=RO1S2u!sk/vO2S2wQ!xz%!#5;9!sX1yO2S2z!sX&{!t:9!w-1|O2S2}!{e&~!wh:!y#%q!sZ&30!s,%!s4&2O2S33!wp%g01A]S34g01C?S35!#6W&Q1XO2O1S36O2S37O3S38!t:4?Q!t$%!s}%9O2S3:!yt&34Q!ss/Y!ss%;O2S3<O3S3=!ss-?Q!th'>O2S3?Q!{{/22O2Q!{i$3@O3S3A!vB:!~:/3BO2S3C!#9+'D_S3D!#9%'1O2S3Ef1O4S3FQ1Ig005XS3GQ1If0Q1LO3i201opB0120S3HQ1FQ1IQ1JQ3=Q3?Q3@!sb%IQ!sB08Q3:Q3<!sB%J!sB02~Q33Q37!sB%K!sB1{Q!x<$!sB%L!sB1xQ!y2$!sB%M!sB1tQ!z$$!sB%N!sB1pQ2rQ2s!sB%O!sB1kQ2mQ2o!sB%P!sB1fQ2iQ2j!sB%Q!sB1^Q2bQ2e!sB%R!sB1WQ2YQ2]!sB%S!sB1SQ2U!tv+T!sB1MQ2QQ2R!sB%U!sB1HQ2L!v6+V!sB1EQ2GQ2>!sB%W!sB1?Q2BQ2D!sB%X!sB19Q2;!s^+Y!sB15Q28!t>+Z!sB01}Q21!sB+[!sB1xQ1zQ1|!sB%\!sB1pQ1uQ1w!sB%]!sB1jQ1mQ1!wN&^!sB1eQ1gQ1i!sB%_!sB1]Q1bQ1d!sB%`!sB1MQ1UQ1\!sB%a!sB-LQ3Hg00mZS3b!s7%O2Q3ag01FCS3cQ1\!sc%f1Q1Fg01GmS3dQ1ZQ3dQ1Ag01HLS3eQ1<!}1$UO2S3fg01HiS3gf0!|a%hg01IIQ2c!}R$7O1S3iO2S3jO2i211n!|_$!t-%08MS3kQ1TQ3kQ1AQ3ef0Q3gQ1ZO1S3lO2S3mQ!s_%21z!s_$2S3ng01IfS3op,2rcO1g01KRS3pQ!#O:2!s%_?!s%:!sA>!s%/!#45,!s$1S3q!sA;!s$Mg01KmS3r!uw&O2!v[$!s5'!u{~!u{&?Q!u<gO2O2S3sg01MQS3t!xo%!x{$!xh$u!xh$!s<,2<O2S3v!s<$S3wg01N<S3xQ3k!yT'kf0i231x!y?$3!s9%Q3kg01NaQ1Af1f0O2O1i241y!sJ$4!sP%S3yQ3uQ3vg01O?S3z!sz&!s%0e!t-$!t%&!s1:e!sS'b!tE%Oe!tP+PHQ3e!tP&4O2i251m!s]$5!{v%S3{Q1T!ut$b!uF$TO2Q3lQ2<g01PlS3|Q3d!t]-g!s%$!tU9d!sj&!}J'!u\'}Q1ZQ2<!sD&2<O2O<S3~OBS40Q3j!s%$!s_%jO2S41O<g01QQQ2cQ!}y$42Q1;Q22Q2cO2S4!w$$22!sB$!s?&3jO2pB1000S44!s/'5!sN&!s\%6g01R9S47g01RU!t&%f1O3!#W:$i262Ha!u#$6S48Q46Q47!t6'!t'+pB1!sF$9f1Q3bg01S9S4:g01S_S4!tp+O2Q43eO1S4<Q44Q2[g01T@S4=O1g0062S4>Q!s3%1TlS4?Q3k!s3$UJS4@!s3+hS4Ag01VLS4B!s;'W7S4Cg01WVS4DQ4Dg01X6S4Eg01XVS4F!xa%YAS4G!s1&dS4H!xE'S4IQ!s4%!{9$4JO3S4Kg01ZGS4Lg01ZnQ3k!sI'cO2Q18O3S4MO4g01[QS4NO7g01\1Q!ta&Q4EO2S4Og01\Sf0f2!v4$058S4Pg01]ES4QO2Q3GQ!s6%ef0f!v=$QO3dg01^Q!t9$2f1O3O4S4Ri274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q3wf0i2:7__arith!s<$:i2;6__sat1!s6$;i2<!s6%0!s6$<!s<%O4i2=1H!s3$=Q3fg01_0S4S!{q$!#81&Q3sQ42Q45Q48Q49Q!x@'!x-$Q!x6&Q!x1&Q!x+,`ZS4T!vD,CQ!wu$Q4EQ4A!s=9F!wA-2O2S4UQ4LQ4IO4Q4NO7!s^BIg01a>S4VQ4M!sX&O7Q4OQ4R!vi%!v]%!vT'p!{@&!~K$1;!ui$jO2O2f!vA%:!vA%!vM/!vF%O2S4WO6!#5s%3f!#61$4X!se$eg01aeS4YQ1HQ1\O2S4Zg01bES4[Q1ZQ1[O2S4\O6Q1FQ!#=u+:!tP$<Q18f!uo$]Q3f!#6~%hQ4]O2!#3O%1!s]$!#=L'!s]$4]f0O2S4^!sU$m!sU/2S4_!x713t!s\+!{v&`!s]$u!s]$S4aO2Q1:Q!s<&v!s<&bO2g01d4S4cQ4`Q4a!s+$bg01d\S4d!s4$`Q3bp-0Q4`O2O3Q!#8k2!#8f,!#8?%Q40Q4]Q4]!#5O%!t9%eO<O6g01eB!v-%!#`{$O2S4fQ1>Q16O1S4gO2S4h!x/&4!vH&22Q4g!s1'g01f3Q4f!s9$S4iO2S4j!#4o'000S4kg01fS!sJ,lg01g4Q3G!t[$gQ22O3S4mO1!s9'fQ3eg01gMQ4gg01gj!sb,nO2Q4iO2O3!t+'og01hG!sH,p!#7L%!s4%qQ3pQ4j!wO$i!s:$O2S4r!sc'sg01hn!sc,t!sO$!ta$2!zx$!s4$4i!ud%4i!s?$!#8L+ug01iU!se,vQ4m!u;'n!uN$!sP'wg01j;!sP,x!sP-iQ4f!sP,yg01jag01k=!sU,zeS4{Q4zf4Q3bQ4:Q4!uZ+O2Q4qeO1S4|Q4r!~1$!#380g01lgQ3kf1O2S4}!#3?,mES4~!~H7g01miS50!#3[Sg01nM!zK$3O2S51Q4V!#3n%1@O2S52!#36%S53!#4KF1EO2Q4LQ51!#3n'S54Q1KQ4DO1Q!toVQ!tb&!#5AIK!tL2O8!#5>:i2>4__x1!}5$>!#3;'f0!up$Q1AQ1Ef0!z=$55!sB&1!#5j%AQ3vf1!yo,pB112>f0!#4W%;O2f:O2S56!#9i&?2H!#9e$?!#5$/9O2S57!s{-Q57O2O2ei2@2H5!sX$@i2A2H4!s2$Ai2B2H3!s2$Bi2C2H2!s2$C!t&%i2D2H!#7J$D!#7>$O!s^%=Q3fQ!#7A$!tL-1O2S58!#6N'4XQ58!tL$Q4ZQ4\O6O6O6Q3`Q3cQ1d!#OB$f1!#7E0!#G,$!#N7$bO2S59!#Cf'S5:!#AS%!#7E-aQ3n!#6w4!sm%a!#9#$5;!#H2/a!#?w$5<!#D/$5=!#6@@5;Q5<Q!#GT_{Q1a!t\$!#Fr$a!#Fr&Q3~OBS5>!#El%41O<!#>>T!{#BG!|[-aO2S5?Q4JO3S5@Q4L!#=V+!#=T;5=!#=<<!x|+59Q4S!uX$!#@Y_Q!#@TWU!}Y$?!~-H5?Q!#@DSa!#@D%a!#@DL5A!#@D'59!zC&B!#@D$Q!#@?%dO2S5CQ!#@:%cO2S5D!#@:74]Q59!z|%5:!#@07aQ!#?b?!xd$E!sf$;!#>9$5F!#?b$!s<&<!s<&GO2Q4cQ5EQ5F!s+$GQ4d!s/$E!#?X%5E!#?XD!|>%5>!#?X%!#?M$Q4hQ4kQ4lQ4oQ4pQ4sQ4tQ4uQ4vQ4wQ4xQ4yQ4{Q4zQ!#:d:Q!#:X+Q!#:S8Q!#8hg!y`K@!#8hK!#8`+!#8G-a!xB&<!#8G4Q!#87&!s+$!#81&57!s[-!#8#&!sH$@!s+$A!s+$B!s+$!#7g%!s+$!#7a259Q!z^%!s|%8!yu,B!#7W'5CQ5D!#7W&_Q3cQ1i!#`7$!#7W>gO2S5H!#7W,I!#7W5f!#7W=!#IX%5J!#7W/f!#7W%K!#7W%L!z?BJQ5K!#7Wcf!t\$!#7W$f!#7W1M!#7W~!#7W-fO2S5N!#7W%O!#7WIL!#7WFHQ4S!uX$!#7W~!#7W?N!|uIN!#7WTf!#7W%f!#7WMP!#7W+H!zC&Q!#7W0iO2S5R!#7W&!$-F-5S!#7_;H!|h&I!#7_7f!#7_@!xl$T!sf$J!#7I%U!#7_%!s<%K!s<&V!#7_%TQ5U!s+$VQ4d!s/$T!#7_&T!#7_E!|F$5M!#7_~!#7_~!yhKO!#7_a!#F]%5K!#7_N!s[+!#7_^HQ!zf%!#7_'!yu'Q!#7_+RQ5S!#7_&^Q3cQ1o!#q4$!#7_>mO2S5W!#7_,X!#7_5l!#7_=l!|B&Y!#7_/l!#7_%Z!#7_%[!z?BYQ5Z!#7_cl!t\$!#7_$l!#7_1\!#7_~!#7_-!v'$]!#7_%^!#7_I[!#7_FWQ4S!uX$!#7_~!#7_?]!|uI]!#7_Tl!#7_%l!#7_M_!#7_+W!zC&`!#7_0oO2S5a!#7_&nO2S5b!#7W;W!|`&X!#7W7l!#7W@!tL$c!sf$Y!#7A%d!#7W%!s<%Z!s<&e!#7W%cQ5d!s+$eQ4!s/%c!#7W&c!#7WE!|>$5\!#7W~!#7W~!y`K^!#7Wal!xB&Z!#7WN!s[+!#7W^WQ!z^%!#7W'!yu'`!#7W+aQ5b!#7W&]Q3cQ1w!$&%$!#7W>uO2S5f!#7W,g!#7W5t!#7W=t!|:&h!#7W/t!#7W%i!#7W%j!z?BhQ5i!#7Wct!t\$!#7W$t!#7W1k!#7W~!#7W-tO2S5l!#7W%m!#7WIj!#7WFfQ4S!uX$!#7W~!#7W?l!|uIl!#7WTt!#7W%t!#7WMn!#7W+!#OU&o!#7W0wO2S5p!#7W&vO2S5q!#7W;!#B7&g!#7W7t!#7W@!xd$r!sf$!#r[$S5s!#7W%!s<%i!s<&t!#7W%rQ5s!s+$tQ4d!s/$r!#7W&r!#7WE!|>$5k!#7W~!#7W~!y`Km!#7Wat!xB&i!#7WN!s[+!#7W^fQ!z^%!#7W'!yu'o!#7W+pQ5q!#7W&\Q3cQ1|!$:v$!#7W>zO2S5u!#7W,v!#7W5y!#7W=y!|:&w!#7W/y!#7W%x!#7W%y!z?BwQ5x!#7Wcy!t\$!#7W$y!#7W1z!#7W~!#7W-yO2S5{!#7W%|!#7WIy!#7WFuQ4S!uX$!#7W~!#7W?{!|uI{!#7WTy!#7W%y!#7WM}!#7W+u!zC&~!#7W0|O2S60!#7W&{O2S61!#7W;u!|`&v!#7W7y!#7W@yO2S6!sf%w!#7A$63!#7W$!s<&x!s<&4!#7W$62Q63!s+$4Q4d!s/$2!#7W%62!#7WE!|>$5z!#7W~!#7W~!y`K|!#7Way!xB&x!#7WN!s[+!#7W^uQ!z^%!#7W'!yu'~!#7W'60Q61!#7W&[Q3cQ24!$Kk$!#7W=21O2S65!#7W+66!#7W420!#7W<20!|:%67!#7W-20!#7W$68!#7W$69!z?A67Q68!#7Wb20!t\$!$@]$0!#7W06:!#7W~!#7W,20O2S6;!#7W$6<!#7WH69!#7WE65Q4S!uX$!#7W~!#7W>6;!|uH6;!#7WS!wu$1;!uT$!#7WJ6=!#7W'65!zC&>!#7W/24O2S6?!#7W%23O2S6@!#7W:65!z|%66!#7W620!#7W?!xd%A!sf$7!#7A%B!#7W%!s<%8!s<&C!#7W%AQ6B!s+$CQ4d!s/$A!#7W&A!#7WD!|>%6:!#7W~!#7W~!y`K<!#7W`!ym%AQ68!#7WM!s[,!#7W]65Q!z^%!#7W&!yu+>!#7W+?Q6@!#7W&Z!#7W%25Q28!#7W>8O2S6D!#7W,E!#7W57!#7W=7!|:&F!#7W/7!#7W%G!#7W%H!z?BFQ6G!#7Wc7!t\$!#7W$7!#7W1I!#7W~!#7W-7O2S6J!#7W%K!#7WIH!#7WFDQ4S!uX$!#7W~!#7W?J!|uIJ!#7WT7!#7W%7!#7WML!#7W+D!zC&M!#7W%!{r&!#7A9D!|J&E!#7A77!#7A@!xN$N!sf$F!#7'%O!#7A%!s<%G!s<&P!#7A%NQ6O!s+$PQ4d!s/$N!#7A&N!#7AE!|$$6I!#7A~!#7A~!yJKK!#7Aa7!xB&G!#7AN!s[+!#7A^DQ!zH%!#7A'!yu'M!#7A8YQ3cQ2>!$m?$!#7A>;O2S6Q!#7A,R!#7A5:!#7A=:!{|&S!#7A/:!#7A%!$Ue$S6U!z?BSQ6T!#7Ac:!t\$!#7A$:!#7A1V!#7A~!#7A-:O2S6W!#7A%X!#7AIU!#7AFQQ4S!uX$!#7A~!#7A?W!|uIW!#7AT:!#7A%:!#7AMY!#7A+Q!zC&Z!#Gr0>O2S6[!#Gr&!s[$\!#7W;Q!|`&R!#7W7:!#7W@!xd$]!sf$S!#7A%^!#7W%!s<%T!s<&_!#7W%]Q6^!s+$_Q4d!s/$]!#7W&]!#7WE!|>$6V!#7W~!#7W~!y`KX!#7Wa:!xB&T!#7WN!s[+!#7W^QQ!z^%!#7W'!yu'Z!#7W+[Q6!$S@'XQ3cQ2D!$~4$!#7W>BO2S6`!#7W,a!#7W5A!#7W=A!|:&b!#7W/A!#7W%c!#7W%d!z?BbQ6c!#7WcA!t\$!#7W$A!#7W1e!#7W~!#7W-AO2S6f!#7W%g!#7WId!#7WF`Q4S!uX$!#7W~!#7W?f!|uIf!#7WTA!#7W%A!#7WMh!#7W+`!zC&i!#7W0DO2S6j!#7W&CO2S6k!#7W;`!|`&a!#7W7A!#7W@!xd$l!sf$b!#7A%m!#7W%!s<%c!s<&n!#7W%lQ6m!s+$nQ4d!s/$l!#7W&l!#7WE!|>$6e!#7W~!#7W~!y`Kg!#7WaA!xB&c!#7WN!s[+!#7W^`Q!z^%!#7W'!yu'i!#7W+jQ6k!#7W&W!#H0&EQ2G!#7W>GO2S6o!#7W,p!#7W5F!#7W=F!|:&q!#7W/F!#7W%r!#7W%s!z?BqQ6r!#7WcF!t\$!#7W$F!#7W1t!#7W~!#7W-FO2S6u!#7W%v!#7WIs!#7WFoQ4S!uX$!#7W~!#7W?u!|uIu!#7WTF!#7W%F!#7WMw!#7W+o!zC&x!#XK&!#@K$!#7A9o!|J&p!#7A7F!#7A@!xN$y!sf$q!#7'%z!#7A%!s<%r!s<&{!#7A%yQ6z!s+${Q4d!s/$y!#7A&y!#7AE!|$$6t!#7A~!#7A~!yJKv!#7AaF!xB&r!#7AN!s[+!#7A^oQ!zH%!#7A'!yu'x!#Gr8V!#hf&HQ2L!#7A>LO2S6|!#7A,}!#7A5K!#7A=K!{|&~!#7A/K!#7A$7!#rw$S71!z?B~Q70!#7AcK!t\$!#7A$K!#7A072!#7A~!#7A-KO2S73!#7A$74!#7AH71!#7AF|Q4S!uX$!#7A~!#7A>73!|uH73!#7ATK!#7A%K!#7AL75!#7A+|!zC%76!#7A&!#hf?|!|J&}!#7A7K!#7A@!xN$7!sf$~!#7'$78!#7A$!s<%70!s<&9!#7A$77Q78!s+$9Q4d!s/$7!#7A%77!#7AE!|$$72!#7A~!#7A~!yJK4!#7Aa!yW$AQ70!#7AN!s[+!#7A^|Q!zH%!#7A'!yu&76!#hf8UQ3cQ2R!%X?$!#7A>QO2S7:!#7A+7;!#7A5P!#7A=P!{|&<!#7A/P!#7A%=!#7A%>!z?A7<Q7=!#7AcP!t\$!#7A$P!#7A1?!#7A~!#7A-PO2S7@!#7A%A!#7AI>!#7AE7:Q4S!uX$!#7A~!#7A?@!|uI@!#7ATP!#7A%P!#7AMB!#7A'7!#p'%7C!#X50RO2S7D!#X5&LO2S7E!#7W:7!#bm%7;!#7W7P!#7W@!xd$F!sf$!%+9%7G!#7W%!s<%=!s<&H!#7W%FQ7G!s+$HQ4d!s/$F!#7W&F!#7WD!|>%7?!#7W~!#7W~!y`KA!#7WaP!xB&=!#7WN!s[+!#7W]7:Q!z^%!#7W&!yu+C!#7W'7DQ7E!#7W&TQ3cQ2V!%i4$!#7W>UO2S7I!#7W,J!#7W5T!#7W=!%^4%7K!#7W/!%^4%7L!#7W%M!z?BKQ7L!#7WcT!t\$!#7W$T!#7W1N!#7W~!#7W-TO2S7O!#7W%P!#7WIM!#7WFIQ4S!uX$!#7W~!#7W?O!|uIO!#7WT!%VF%2!%VFM7Q!#7W+I!zC&R!#7W0VO2S7S!#7W&!{Q$T!#7W;I!|`&J!#7W7T!#7W@!xd$U!sf$!%+1%7V!#7W%!s<%L!s<&W!#7W%UQ7V!s+$WQ4d!s/$U!#7W&U!#7WE!|>$7N!#7W~!#7W~!y`KP!#7Wa!%ML%7L!#7WN!s[+!#7W^IQ!z^%!#7W'!yu'R!#7W+SQ7T!#7W&SQ3cQ2]!%z%$f!z5+X!xp'!%sg&WQ!&>J$S7XO2S7Y!#7T+2S7Z!#7K:XQ!sU%[!#7K/XQ1!&1$&S7\!#7P%]!z8B[Q7\!#7PcX!uP$!#7P$XO2Q7!tY+Q!%mFN}!v-'!sd,!$d2$!uM'O<S7^OBS7_!#8M~!#8M-!w,$`!$dA&!v},aO3S7b!#8]I]!#8]E!#=V%YO2S7cQ4S!vp$!#8h~!#8h?`!~-I`!#8hTX!#8h%X!#8hMd!#8h+cQ3g!#8]&]O2O1S7eO2S7!%?0$e!|v1:Q!%g/$7Y!#8R-2S7g!#8I=!x`$h!s]$[!#83%i!#8I%!s<%\!s<&j!#8I%hQ7i!s+$jQ4d!s/$h!#8I&h!#8IE!}7$7_!#8I~!#8I~!yAKb!#8IaX!#6n%\!#8IN!s[+!#8I^cQ!z?%!#8I'c!s|&f!#8I&!#8A$RQ3cQ2e!&3`$!#Hr+Y!#Hr3bO2S7!%{\+S7l!#Hr5aQ!#8x1YO1S7mO2S7n!#8s/o!#8s:aQ!sU%p!#8s/aQ1>Q14O1S7qO2S7!#zW%7!#zWA7pQ7!#zWda!uN$!#8v$aO2Q7mQ7q!#8qRY!sZ$!sk$7q!#8b$tOBS7u!#8b~!#8b-aO2S7v!s4&!vd%wO3S7x!#8]I!#{KF7kQ4S!vL$!#8R~!#8R?v!~7Iv!#8RT!%`>%2!%`>M7y!#8R+k!{?&z!#J<0eO2S7{Q4[Q1YQ2dO2S7|!#J<+Y!#J<0k!}z&l!#J<7!}3%!#95'n!#951}!#95=!y3$~!s]$!#|e$S80!#95%!s<%!#{}%81!#95%~Q80!s+$1Q4dQ7~Q7~!#95&~!#95E!}N$7u!#95~!#95~!y|Kx!#95a!%_}%7!#{}O!s[+!#95^kQ!zz%!#95'!z9'z!#JX+{Q7|!#JX&QQ3cQ2j!&F;$!#9=>iO2S82!#9=+83!#9=5hQ!#8o<h!|V%84!#8o/h!#5%$85!#8g$86!z?A84Q85!#8gchQ2h!#8g&h!#8g'7tOBS87!#7~~!#7~-hO2S88Q7wO3S89!#7sH86!#7sE82Q4S!uX$!#7s~!#7s>88!|uH88!#7sTh!#7s%h!#7sL8:!#7s'82!zC&;!#7s0!z9$<!#7s$!&Yt'8=!#7v:82!{#%83!#7v7hQ!#7Z?!xg$>!sf$4!#7D%?!#7Z$!s<&5!s<&@!#7Z$8>Q8?!s+$@Q4d!s/$>!#7Z%8>!#7ZD!|A%87!#7Z~!#7Z~!ycK9!#7Zah!xB&5!#7ZN!s[+!#7Z]82Q!za%!#7Z&!yu+;!#7Z'8<Q8=!#7Z&PQ3cQ2o!&W3$!#ke>!{Q$A!#7Z,B!#7Z5!%`U=2!%`U%8C!#7Z/!%`U%8D!#7Z%E!z?BCQ8D!#7Zcl!t\$!#7Z$!%`U18F!#7Z~!#7Z-!v'$G!#ke$8H!#7ZIE!#7ZFAQ4S!uX$!#7Z~!#7Z?G!|uIG!#7ZT!%`U%2!%`UM8I!#7Z+!$\j%8J!#7Z0oO2S8K!#ke&nO2S8L!#ke:8!$OT%8B!#7W7!%`U@!xd%M!sf$C!#7A%N!#7W%!s<%D!s<&O!#7W%MQ8N!s+$OQ4d!s/$M!#7W&M!#7WE!|>$8F!#7W~!#7W~!y`KH!#7Wa!%_x%8D!#7WN!s[+!#7W^AQ!z^%!#7W'!yu'J!#7W+KQ8L!#7W&OQ3cQ2s!&h$$!#7W>rO2S8P!#7W,Q!#7W5q!#7W=q!|:&R!#7W/q!#7W%!$vm$S8T!z?BRQ8S!#7Wcq!t\$!#7W$q!#7W1U!#7W~!#7W-qO2S8V!#7W%W!#7WIT!#7WFPQ4S!uX$!#7W~!#7W?V!|uIV!#7WTq!#7W%q!#7WMX!#7W+!$<4%8Y!#7W0sO2S8Z!#7W&!{Q$[!#7W;!$-v%8Q!#7W7q!#7W@!xd$\!sf$!$w?$S8]!#7W%!s<%!$vm%8^!#7W%\Q8]!s+$^Q4d!s/$\!#7W&\!#7WE!|>$8U!#7W~!#7W~!y`KW!#7Waq!xB&S!#7WN!s[+!#7W^PQ!z^%!#7W'!yu'Y!#7W+ZQ8[!#7W&N!$4o&tQ2w!#7W>wO2S8_!#7W,`!#7W5v!#7W=v!|:&a!#7W/v!#7W%!$vm$S8c!z?BaQ8b!#7Wcv!t\$!#7W$v!#7W1d!#7W~!#7W-vO2S8e!#7W%f!#7WIc!#7WF_Q4S!uX$!#7W~!#7W?e!|uIe!#7WTv!#7W%v!#7WMg!#7W+_!zC&!#YK$!$,2'!#7A9_!|J&`!#7A7v!#7A@!xN$i!sf$!$w%$S8j!#7A%!s<%!$vW%8k!#7A%iQ8j!s+$kQ4d!s/$i!#7A&i!#7AE!|$$8d!#7A~!#7A~!yJKf!#7Aav!xB&b!#7AN!s[+!#7A^_Q!zH%!#7A'!yu'h!$4Y8M!#7A&xQ2!%pp>2zO2S8l!#7A,m!#7A5!%pp=2!%pp%8n!#7A/!%pp%8!%zB$S8p!z?BnQ8o!#7Acy!t\$!#7A$!%pp18q!#7A~!#7A-yO2S8r!#7A%s!#7AIp!#7AFlQ4S!uX$!#7A~!#7A?r!|uIr!#7AT!%pp%2!%ppM8t!#7A+!#_h&u!#7AG!#R<&m!#7A7!%pZ@!xN%v!sf$!#yy$S8w!#7A%!s<%o!s<&x!#7A%vQ8w!s+$xQ4d!s/$v!#7A&v!#7AE!|$$8q!#7A~!#7A~!yJKs!#7Aa!%o}%8o!#7AN!s[+!#7A^lQ!zH%!#7A'!yu'u!#7A8L!$vA&{Q2}!#7A>}O2S8y!#7A,z!#7A5|!#7A=!$n|%8{!#7A/|!#7A%|!#7A%}!z?B{Q8|!#7Ac|!t\$!#7A$|!#7A1~!#7A~!#7A-|O2S90!#7A$91!#7AI}!#7AFyQ4S!uX$!#7A~!#7A>90!|uH90!#7AT|!#7A%|!#7AL92!#7A+!#>^%9!$%?$!$vAA8!}H'z!#7A7|!#7A@!xN$4!sf${!#7'$95!#7A$!s<&|!s<&6!#7A$94Q95!s+$6Q4d!s/$4!#7A%94!#7AE!|$$8~!#7A~!#7A~!yJK1!#7Aa!$tf%8|!#7AN!s[+!#7A^yQ!zH%!#7A'!yu&93!$vA8KQ3cQ37!'Rj$!$1]=33O2S97!#7A+98!#7A432!$1]<3!$&@%99!#7A-32!$1]$9!%Ya$S9;!z?A99Q9:!#7Ab32!s%$b!u%%!$1]09<!#7A~!#7A,32O2S9=!$1]$9>!#7AH9;!#7AE97Q4S!uX$!#7A~!#7A?=!|uI=!#7AS!wu$1;!uT$!#7AK?!#7A'97!zC&@!#7A%!#hP$37O2S9A!$BR%36O2S9BO!$1Z99!%ja%98!#7W632!$1Z?!xd%C!sf$9!#7A%D!#7W%!s<%!&|h$S9E!#7W%CQ9D!s+$EQ4d!s/$C!#7W&C!#7WD!|>%9<!#7W~!#7W~!y`K>!#7W`!ym%AQ9:!#7WM!s[,!#7W]97Q!z^%!#7W&!yu+@!#7W'9AQ9B!#7W&JQ3cQ3<!'c_$!#7W>:O2S9F!#7W,G!#7W59!#7W=9!|:&H!#7W/9!#7W%!&|`$S9J!z?BHQ9I!#7Wc9!s%$!#7W$9!#7W1K!#7W~!#7W-9O2S9L!#7W%M!#7WIJ!#7WFFQ4S!uX$!#7W~!#7W?L!|uIL!#7WT9!#7W%9!#7WMN!#7W+F!zC&O!#7W0<O2S9P!#7W&;O2S9Q!#7W;!%Im%9G!#7W79!#7W@!xd$R!sf$H!#7A%S!#7W%!s<%!&|`$S9T!#7W%RQ9S!s+$TQ4d!s/$R!#7W&R!#7WE!|>$9K!#7W~!#7W~!y`KM!#7Wa!'2h%9I!#7WN!s[+!#7W^FQ!z^%!#7W'!yu'O!#7W+PQ9Q!#7W&IQ3cQ3@!'tT$!$vA'3>Q!$un;3>!$un$9U!#6x/>!$qo,9V!#6}%W!yeBUQ9V!#6}c>!s%$!#6}$>!$un07^OBS9X!#7&~!#7&->O2S9YQ7aO3S9Z!#7&IW!#7&E!#;{%?O2S9[Q4S!uh$!#75~!#75?Y!|SIY!#75T>!#75%>!#75M\!#75+[!$tf+3@O2!zJ%]!#7B%!{@,!$tG=!x1%^!|@$U!#69%_!#6O%!s<%V!s<&`!#6O%^Q9_!s+$`Q4d!s/$^!#6O&^!#6OE!{h$9X!#6O~!#6O~!xzKZ!#6Oa>!#4t%V!#6ON!s[+!#6O^[Q!yx%!#6O'[!s|&]!$tG0FQ3cQ3EQ3AQ3C!#gl=3CO2S9a!#Fx,b!#Fx5B!#gl<3B!#`O%c!#6~/B!#gl$9d!#6y%e!z7BcQ9d!#6ycB!s%$!#6y$B!#gl09f!#6t~!#6t-BO2S9g!#gl%h!#6tIe!#FxFaQ4S!uX$!#6i~!#6i?g!|mIg!#6iTB!#6i%B!#6iMi!#6i+!'[Z%9j!#Fx0EO2S9k!$@{%!+5U19l!#h4:9!$lr%9b!#G&7B!#h4?!xn%m!sf$!&#o%9n!#7Y%!s<%d!s<&o!#7Y%mQ9n!s+$oQ4d!s/$m!#7Y&m!#7YE!|H$9f!#7Y~!#7Y~!yjKh!#7YaB!xB&d!#7YN!s[+!#7Y^aQ!zh%!#7Y'!yu'j!#G&+kQ9l!#G&%!+W^$3AQ3CQ3EO3S9!+CQ'@O2S9q!+9[%!%>k%9pQ9q!#GP'1@!#GP<1@!#GP%r!#7P-1@!#GP-s!#7U%t!z3BrQ9s!#7Ub1@Q1@!%=D&@!#GP6!%'d~!%'d$52!#GE%!&#sI9t!#GEK9qO2S9wQ4S!u]$!#7Z~!#7Z>!'qR'!}CB2!#7ZS!'og$;!uT$!#7ZKx!#7Z+wQ7eO2S9y!#G8/1@!#G8?!{j%z!|N$!%&4%9{!#6]%!s<%s!s<&|!#6]%zQ9{!s+$|Q4d!s/$z!#6]&z!#6]E!{P$9!%&J~!%&J\!'vlB9!%~wa!'u9&9s!#63M!s[,!#63^wQ!yA%!#63'w!s|&y!#Ff0GQ1Ig01o0!+bs-!#=~&!$y;$f1O5Q1LO3e!u[$6i2E1!+6d$Eo").
Qed.

(* [comment removed for export] *)
Lemma D_main_none_gen : forall a : word,
  Forall (fun c : Z * nat => bv_unsigned a < fst c \/ fst c + Z.of_nat (snd c) <= bv_unsigned a) SF.D_main_cells ->
  SD.D_main sp0 inp rdraw tid a = None.
Proof.
  intros a HF. unfold SF.D_main_cells in HF.
  repeat (apply Forall_cons_iff in HF; destruct HF as [?C HF]). clear HF.
  cbn [fst snd Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  unfold SD.D_main, SD.D_fd, SD.D_ssp, SD.D_tls, SD.D_tlsB, SD.D_tlsA, SD.D_libc.
  repeat (rewrite MemSplit.wbytes_outside;
          [ | rewrite ?CatExec.length_N_to_le_bytes; cbn [length]; rewrite unsigned_lit by lia; lia
            | rewrite ?CatExec.length_N_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; rewrite unsigned_lit by lia; lia ]).
  reflexivity.
Qed.

(* [comment removed for export] *)
Lemma me_below : forall a : word, bv_unsigned a < 0x94000 -> M a = SD.D_main sp0 inp rdraw tid a.
Proof.
  intros a Ha. rewrite AG by exact Ha. apply (SS.main_entry_mem_data sp0 inp mbase rdraw tid regs mem ME).
  rewrite CatExec.stack_max_size_val. lia.
Qed.

Lemma me_none_gen : forall a : Z, 0 <= a < 0x94000 ->
  Forall (fun c : Z * nat => a < fst c \/ fst c + Z.of_nat (snd c) <= a) SF.D_main_cells ->
  M (Z_to_bv 64 a) = None.
Proof.
  intros a Ha HF. rewrite me_below by (rewrite unsigned_lit by lia; lia). apply D_main_none_gen.
  rewrite unsigned_lit by lia. exact HF.
Qed.

Lemma me_statics_none : forall a : word, 0x932a8 <= bv_unsigned a < 0x93650 -> M a = None.
Proof. intros a Ha. rewrite me_below by lia. apply D_main_none. lia. Qed.

(* a worker (A1) route (A): over the launch's own run (the section's RC_a1_1), M holds no byte on a read-only
   range: not on the image's (D_main is None there), nor on the vDSO pair, which lies below sp0 - 8 MiB, where
   M = mem (AGv) = D_main (main_entry_mem_data) = None. *)
Lemma me_mem_inv : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) M.
Proof.
  intros a b Hab. pose proof (bv_unsigned_in_range 64 a) as Ra.
  assert (VT : forall sp mb : word, RunHit.vdso_top sp mb <= bv_unsigned sp - 8388608).
  { intros sp mb. unfold RunHit.vdso_top, page_round_down_Z, stack_max_size, page_size.
    pose proof (Z.le_min_r (bv_unsigned mb) ((bv_unsigned sp - 8 * 1024 * 1024) / 4096 * 4096)).
    pose proof (Z.mul_div_le (bv_unsigned sp - 8 * 1024 * 1024) 4096 ltac:(lia)).
    pose proof (Z.mul_div_le (Z.min (bv_unsigned mb) ((bv_unsigned sp - 8 * 1024 * 1024) / 4096 * 4096)) 4096
                  ltac:(lia)).
    lia. }
  destruct (Z_lt_le_dec (bv_unsigned a) 0x94000) as [L|L].
  - destruct (Z_lt_le_dec (bv_unsigned a) 0x10000) as [L0|L0].
    + exfalso. rewrite me_below in Hab by lia. rewrite D_main_none in Hab by lia. discriminate.
    + rewrite S9HBase.run_ro_addr_img by lia. rewrite p_ro_addr.
      destruct (Z.leb_spec0 0x10000 (bv_unsigned a)) as [H1|H1]; [|reflexivity].
      destruct (Z.ltb_spec0 (bv_unsigned a) 0x21000) as [H2|H2]; [|reflexivity].
      exfalso. rewrite me_below in Hab by lia. rewrite D_main_none in Hab by lia. discriminate.
  - destruct (Z_lt_le_dec (bv_unsigned a) (bv_unsigned sp0 - 8388608)) as [L1|L1].
    + exfalso. rewrite AGv in Hab by lia.
      rewrite (SS.main_entry_mem_data sp0 inp mbase rdraw tid regs mem ME) in Hab
        by (rewrite CatExec.stack_max_size_val; lia).
      rewrite D_main_none in Hab by lia. discriminate.
    + apply PImgRun.run_ref_ro_addr_false; [lia|]. right; right.
      pose proof (VT rc_sp rc_mb) as V. change (bv_unsigned (@rc_sp RC_a1_1)) with (bv_unsigned sp0) in V. lia.
Qed.

(* [comment removed for export] *)
Lemma me_rdn : forall (a : Z) (n : nat), 0 <= a -> a + Z.of_nat n <= 0x94000 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (SD.D_main sp0 inp rdraw tid) (wa a) n.
Proof.
  intros a n Ha Hn.
  rewrite <- (SS.main_entry_rdn_data sp0 inp mbase rdraw tid regs mem ME)
    by (rewrite CatExec.stack_max_size_val; unfold wa; rewrite unsigned_lit by lia; lia).
  apply OP.rdn_ext; [unfold wa; rewrite unsigned_lit by lia; lia|].
  intros x Hx. unfold wa in Hx. rewrite unsigned_lit in Hx by lia. apply AG. lia.
Qed.

(* [comment removed for export] *)
Ltac dm_unfold := unfold SD.D_main, SD.D_fd, SD.D_ssp, SD.D_tls, SD.D_tlsB, SD.D_tlsA, SD.D_libc.
Let D := SD.D_main sp0 inp rdraw tid.

Lemma len_av' : 1 <= Z.of_nat (length av) <= 1024.
Proof. destruct Hva as [[H1 H2] _]. lia. Qed.

Lemma D_hit_cdt : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x93238) 1 = Some [Z_to_bv 8 1].
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply (SeqExec.rdn_wbytes_hit (run_segments psegs rc_inp rc_sp rc_mb) [Z_to_bv 8 1]). cbn [length]. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_auxv : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x93240) 8 = Some (word_to_le_bytes 8 (SD.auxv_w sp0 inp)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_tls_size : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x93250) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0xe0)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_tls_align : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x93258) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 8)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

(* [comment removed for export] *)
Ltac bytes_eq :=
  vm_compute; apply f_equal; repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]); reflexivity.

Lemma me_hit : forall a n bs, 0 <= a -> a + Z.of_nat n <= 0x94000 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 a) n = Some bs -> OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = Some bs.
Proof. intros a n bs Ha Hn H. rewrite me_rdn by lia. exact H. Qed.

Lemma me_miss : forall a n bs, SF.D_main_missb a n = true ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 a) n = Some bs -> OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = Some bs.
Proof.
  intros a n bs Hb H.
  assert (Hr : 0 <= a /\ a + Z.of_nat n <= 0x94000).
  { unfold SF.D_main_missb in Hb. apply andb_true_iff in Hb as [Hb H2]. apply andb_true_iff in Hb as [_ H1].
    apply Z.leb_le in H1. apply Z.leb_le in H2. lia. }
  rewrite me_rdn by lia. unfold wa. rewrite (SF.D_main_miss sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb) a n Hb). exact H.
Qed.

(* [comment removed for export] *)
Lemma sok_rw2 {RCa1 : RunCtx}  : forall (m : word -> option byte) a (n : nat), 0x22000 <= a -> a + Z.of_nat n <= 0x94000 ->
  store_ok (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) n = true.
Proof. intros m a n Ha Hn. apply S9ExitBase.store_ok_data; unfold wa; rewrite unsigned_lit by lia; lia. Qed.

(* [comment removed for export] *)
Lemma wseg_rw1 {RCa1 : RunCtx}  : StreamSim.wseg_ok (run_segments psegs rc_inp rc_sp rc_mb) (Z_to_bv 64 0x21000) (Z.to_nat (0x22000 - 0x21000)) = true.
Proof. apply WsegFast.wseg_fast_sound. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma sok_rw1 {RCa1 : RunCtx}  : forall (m : word -> option byte) a (n : nat), 0x21000 <= a -> a + Z.of_nat n <= 0x22000 ->
  store_ok (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) n = true.
Proof.
  intros m a n Ha Hn.
  eapply (StoreOk.store_ok_window (run_segments psegs rc_inp rc_sp rc_mb) m (Z_to_bv 64 0x21000) (wa a) (Z.to_nat (0x22000 - 0x21000)) n 0x21000 0x22000);
    [ apply unsigned_lit; lia | reflexivity | lia | exact wseg_rw1
    | unfold wa; rewrite unsigned_lit by lia; lia | unfold wa; rewrite unsigned_lit by lia; lia ].
Qed.

(* [comment removed for export] *)
Lemma me_cell {RCa1 : RunCtx}  : forall A c, cell_wf c -> 0x21000 <= A -> A + Z.of_nat (csize c) <= 0x94000 ->
  (A + Z.of_nat (csize c) <= 0x22000 \/ 0x22000 <= A) ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa A) (csize c) = Some (cbytes c) -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M A [c].
Proof.
  intros A c WF H1 H2 H3 H. apply rw_cells_of_rdn_gen; cbn [cells_size cells_bytes cells_wf]; rewrite ?Nat.add_0_r, ?app_nil_r.
  - split; [exact WF | exact I].
  - exact H.
  - destruct H3; [apply sok_rw1 | apply sok_rw2]; lia.
  - lia.
  - lia.
Qed.

Ltac cell_hit L := apply me_cell; [exact I | lia | cbn; lia | cbn; lia | cbn [csize cbytes]; apply me_hit; [lia | cbn; lia | exact L]].
Ltac cell_miss := apply me_cell; [try exact I; reflexivity | lia | cbn; lia | cbn; lia
                                  | cbn [csize cbytes]; apply me_miss; [vm_compute; reflexivity | bytes_eq]].
Ltac cells_cons := apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M _ [_] _)); cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add];
                   split.

Lemma me_libc1 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x93238 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
Proof.
  change [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)]
    with ([C1 (Z_to_bv 8 1)] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)]).
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M _ _ _)). split.
  - cell_hit D_hit_cdt.
  - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
    apply rw_cells_of_rdn_gen; [cbn; tauto | | apply sok_rw2; cbn; lia | lia | cbn; lia].
    cbn [cells_size csize Nat.add]. apply me_miss; [vm_compute; reflexivity | bytes_eq].
Qed.

Lemma me_libc2 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x93240
  [C8 (SD.auxv_w sp0 inp); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
Proof.
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93240 [C8 (SD.auxv_w sp0 inp)] _)). split; [cell_hit D_hit_auxv|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93248 [C8 (Z_to_bv 64 0)] _)). split; [cell_miss|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93250 [C8 (Z_to_bv 64 224)] _)). split; [cell_hit D_hit_tls_size|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93258 [C8 (Z_to_bv 64 8)] _)). split; [cell_hit D_hit_tls_align|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93260 [C8 (Z_to_bv 64 0)] _)). split; [cell_miss|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x93268 [C8 (Z_to_bv 64 4096)] _)). split.
  - cell_hit (SF.D_main_pagesize sp0 inp rdraw tid Hva (run_segments psegs rc_inp rc_sp rc_mb)).
  - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add]. cell_miss.
Qed.

Lemma me_got_ssp : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x21c30 [C8 (Z_to_bv 64 0x93218)].
Proof. cell_miss. Qed.

Lemma me_guard : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x93218 [C8 CAN].
Proof. rewrite HCAN. cell_hit (SF.D_main_guard_w sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb)). Qed.

(* [comment removed for export] *)
Theorem main_entry_RHEAP :
  RHEAP (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb) ATOP) [] M /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M RAUXV_CELL [C8 (SD.auxv_w sp0 inp)].  (* a worker (B1) *)
Proof.
  apply RHEAP_init_proof.
  - exact me_statics_none.
  - exact me_libc1.
  - exact me_libc2.
  - exact me_got_ssp.
  - exact me_guard.
  - exact me_mem_inv.
Qed.

(* [comment removed for export] *)
Lemma me_tid : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x72f08) 4 = Some (word_to_le_bytes 4 tid).
Proof. apply (me_hit 0x72f08 4); [lia | cbn; lia | exact (SF.D_main_tid sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb))]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma me_errno : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M RERRNO [C4 (Z_to_bv 64 0)].
Proof. unfold RERRNO. cell_miss. Qed.

(* [comment removed for export] *)
(* a worker port727 (): the ruled stack figure. The launch maps [sp0 - 6144513, sp0) (S8Startup
   main_entry_store_ok_win), not the whole 8 MiB below sp0; ATOP (= sp0 - 8388608, the heap ceiling) stays, and the
   malloc call's stack bound [lo] (call_pre: ATOP <= lo) is this figure. *)
Lemma me_stk : forall hi, hi <= bv_unsigned sp0 -> stk (run_segments psegs rc_inp rc_sp rc_mb) M (bv_unsigned sp0 - 6144513) hi.
Proof.
  intros hi Hhi'. apply stk_of_store_ok; [lia | lia |]. intros a Ha.
  eapply OS.store_ok_mono; [exact GR|].
  apply (SS.main_entry_store_ok_win sp0 inp mbase rdraw tid regs mem ME (run_segments psegs rc_inp rc_sp rc_mb) (wa a) 1);
    unfold wa; rewrite unsigned_lit by lia; cbn; lia.
Qed.

(* [comment removed for export] *)
(* a worker port727 (): the image above sp0 is Linux's whole block (StackLayout.entry_stack_image over the
   launch); S8Startup's main_entry reads it through wrap_mem, ArgvEnv peels the wrapper. *)
Lemma me_rdn_above : forall (a : word) n, bv_unsigned sp0 <= bv_unsigned a -> bv_unsigned a + Z.of_nat n <= 2^64 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M a n
  = OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (stack_to_mem sp0 (entry_stack_image inp mbase SF.RPH
                    (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) sp0 rdraw)) a n.
Proof.
  intros a n Ha Hn.
  rewrite <- (ArgvEnv.rdn_wmem_stack (run_segments psegs rc_inp rc_sp rc_mb) inp mbase SF.RPH
                (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) sp0 rdraw a n Ha Hn).
  unfold ArgvEnv.wmem.
  rewrite <- (SS.main_entry_rdn_above sp0 inp mbase rdraw tid regs mem ME (run_segments psegs rc_inp rc_sp rc_mb) a n Ha Hn).
  apply OP.rdn_ext; [exact Hn|]. intros x Hx. apply AGhi. lia.
Qed.

(* a worker port727 (): the auxv mallocng's __malloc_init scans is Linux's whole vector, StackLayout.auxv_entries
   (27 pairs, 29 under CONFIG_RSEQ: the keys rauxv_list states, PlainS8/RMallocTree as carried from row 27's port).
   Its values are the launch's, read off RefLayout's 727 layout through me_rdn_above; the VALUES list [VS] is the
   flush port's (Plain/RDriver_kit rauxv_ok_init), in auxv_entries' order. The launch facts (Hvl / Hlau / brk) enter
   here only. *)
Lemma me_rauxv : rauxv_ok M (bv_unsigned sp0).
Proof.
  ltac2:(KReplay.run1z (kr_t_S9MainPreH ()) [] "#'_Pp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g020ag01KRS10g016_S11g00:NS12g003WS13O1g01HiS14g01aeS15g0062S16g0021S17g002TS18g0032S19Q!s%&3O1O1S1:O1S1;O1S1<O1S1=O1S1>g022SS1?p,3inpO1O2S1@O1S1AO2S1BQ11Q1AQ12Q!su,!s%/!su$C!t-%D!s,%E!s,%FO1S1GO2S1HO2p,3HveQ10!sv$4Q15Q!tI$3IS1I!tI/JO1S1K!t>$EO1S1LO2S1M!s_%g024?Q!sV-1!tf=FO1!s$/S1NO1O2Q10g025;S1OQ1>!s%$!t]+=f0O2!sy$g00:lS1PQ!s%Q!w+&QO1S1R!tM1!tU,SO1S1TO1S1UO1O2i201epB0120!uO/3Q!to'g01g4S1Vg025\Q1=g008kS1WQ1<g00KIS1XO2f0O3O1!sm6O2O2S1Y!uo$Q1MQ1Yg0263g027gS1Zp,2rcp,1Mg00<LS1[Q18Q1DO1S1\p,3sp0O2S1]O4S1^f!sg,9Yg02;?g02<8S1_g02=bS1`Q1ZO1g02?BS1a!s3'@aS1b!s3$O4S1cg02B@S1d!tq%p,5mbaseg02C7S1eQ1WQ1\g00H6S1fg02E>!y+%g!t\%p,3brkp,5rdraw!yj$lp,4Hlaug01IfS1h!uI$O1!z$'!y5;!s%S!xb;9Q1S!xY9!s$OS1ig01KmS1j!u6&O2S1k!u8$!s8'!uB~1PQ!zL$!s$^S1lO2S1mO2S1ng02GGS1oQ!~+%p!u>$XQ1KO2S1qQ1oQ!#3h$r!s?'AO2S1sg01eBS1tQ1]!uc$CO1S1uO2S1v!sO']O2!s1'u!s1'g01f3S1w!s]$!sU$xO2S1ypB1000!s+%S1zg01fSS1{!sM,|Q1Vg005XS1}g008MS1~Q1uQ1XO3S20O1Q1}Q1~Q1]g01HLS21g01gMS22Q1ug01gjS23!su+24O2Q1xO2O3!tB&25g01hGS26!sK,7g016CS28!u:'S29!zj$yQ28Q1x!s:$O2S2:!sk';g01hnS2<!sk,=!sR$!tw$!~7$!s4&x!v0&x!s?$O2!sh'>g01iUS2?!sh,@Q20!uT&24!ug$!sS'Ag01j;S2B!sS,C!sS,1xQ1]!sS,Dg01jaS2Eg01k=S2F!s[,GeS2HQ2Gf4g00mZS2Ig01S9S2Jg01S_S2K!ux'O2S2LQ29eS2MO1S2NQ2:Q1~g00KgS2Og01T@S2PO1Q16Q2PO1g01lgS2QQ1~f1O2S2Rg01UJS2SQ1~!sE$mES2Tg01VLS2U!s;'W7S2Vg01WVS2WQ2Wg01X6S2Xg01UhS2YQ!sQ&Q2VQ!sG$Q!sB$XVS2Z!t^$1YdS2[!u}$!}Ak!s%;T!}$E!s$AS2\O2S2]g01ZGS2^g01nMS2_!u4$3O2S2`O4g01[QS2aO7S2bg019>S2cQ2WO1Q2bO8g01\1!v4,XO2S2dg01\SS2ef0f2Q2Ig0058S2fg01]ES2gO2S2hQ1}Q!s9%!sM$O2Q2gO3dg01^Q!tO$Xf1O3S2iO4S2ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x!#;4$4!su$1Q2\f0!{d%2\f1!{a'pB1124f0Q1]p,3HloO2i257__arith!su$5i262H1!s2$6!sf%Q1]O2ei272H5!s>$7i282H4!s2$8i292H3!s2$9i2:2H2!s2$:!sh%i2;2H0!s2$;i2<6__sat!t+%<i2=5cstr!sE%=i2>4cstr!s4$>i2?1H!s1$?!#@w$Gl!tV%Q!#:q,nQ1pQ1qQ1rQ1sQ1vQ1zQ1|Q25Q27Q2;Q2=Q2>Q2@Q2AQ2CQ2DQ!}9$Q!|a'Q2OQ!|W/Q2RQ!|C&Q2T!{f7Q!{}9Q!{x$Q2`Q2^Q!{y~!{y+N!{B1kO1!s$SS2lO2O4Q!{T%mQ!{O+mO8S2nQ2dQ2j!zA%!z5%!z+%!y|/f0Q2l!y|$f1!s0$!y|/S2o!z#+hiO2S2!z}%5!yq,1]!s\$e!yk%!ye%!y_%!yY/!yS%!yI%!y@%!y8%!y3+Q1]g02HgO2ep,3HalO>!#@|&]Q1[Q1\g02IbS2q!#Ak$g02Jdg02KZ!#G^+S2rQ!#Ii+!#Da-4S2sO2S2tO2S2u!t#&21Q2t!#<a$2!t5%!#GY%g02LR!#CR0Q1eQ!#C6+!#C0$O6S2vO2S2wO1S2xO2S2yO2S2z!#:\%2yg01IIS2{!y^'!#Gr$2|!s6$DO1S2}O2S2~O2S30!td$!#:-$w!tg$2!#KN$31O2!#=T$32g01GmS33Q33g02MPS34g02MjS35f1f0O2g00LGS36Q!s%Og00;mS37!tl$38O1S39O1S3:O1S3!tQ$<O1S3=O1S3>O1S3?O1S3@O1S3A!zJ-3BO2S3CQ1}g017;Q1!sR$Dg02NAS3EQ1cg02O`!vc%Q!vY$3F!#GC$!wR'4f2O1O2O2f1O4g02PaS3G!#Mj$QCS3HQ1=f1g02QbS3IQ1=f2g02R@g02SD!w]+!tZ$JO3O3O2S3K!#=o&i2@1n!{=$@i2A1j!s1$AS3LO2S3MO2S3NO2S3O!#?d%uQ3OQ1^f!s1+0Q2zQ3N!s:&!s1%0Q30Q3M!s:%!s1&0Q32Q3L!s:&2Q3Lg02TBQ!#J=2!yi1!#Iy;O:!zj$x!yZ'!#Hp'P!#3S0P!s/-EO!#3:>3PO2Q2sQ17Q1\O1S3Qg02Ujg02Vl!vc,g02Wg!#Qz,3RQ!sO$X_g02ZV!uB'!{w&!uH$O3S3S!uM%g02[NS3T!sg'g02\CS3U!s6,1=BS3!sm&O1!z|$8!{f$>g006RS3Wg011CS3Xg0139S3YQ!t''Q!s~,Q!sy,Q!st-0O7g004<Q3SO1S3Z!#3H$f!u>$[O!#Vr$4jS3\!szN!tp$O3g02]8Q!t\P1O7S3]Q!tU+2O2S3^O3!~M'4Q15Q3QQ3XQ!sM%3^O3O2O1Q22Q2|Q14g02^nS3_Q3Z!x3$2O3Q2rQ2f!s%$!#5i%f0!#5T:Q3Q!#6H-f0O!tQ$`!#5\%3[!#5\%yO2S3a!#44+3^Q!#4+,bQ33!s%$CQ1}Q3DQ!~2$Q!}z/!t,%6O2S3c!~+2Q!}@,!};%!}6'd!xd%Q3W!uw$!vwO9O7S3ef5!tF&4O2S3fO3O1Q!xHP4f9O8!wU9!t\O:O7S3gf6!t\&5O2S3h!x72Q3_f6!x1+34Q2fQ33f7!#7SKB!~3;i!s,%jQ3ii2B4rseqn0112B00020000Q3jO2i2C2LR!wA$Ci2D3EQL!s3$Di2E2R5!s2$Ei2F2R4!s2$Fi2G2R2!s2$Gi2H2R1!s2$Hi2I3rndpB212If0!zC+Q2g!zD?3`Q3aQ3bQ!xe_8O7S3kQ2gQ!x\Y8O8S3l!x_9e!s}$!w}6Q2g!w~+!#F<-g01MQS3mQ34Q3j!w'$Q!#ZB%!#79$QO1S3n!wd%oQ3oO2S3pg01N<S3qQ33Q1~Q34!tT$1g02_mS3r!sp$oQ2I!sC$!sY$s!s:&3sO<!#Fq2g01TlS3t!#FQ%!#F{&!#Fd?[!t%,uQ2^Q3u!#Dv%!#Dc:Q3pf!#I\$5O!#JU$?pB012C!s+$D!s+$E!s+$F!s+$G!s+$!#Iu$IQ!#C>,`OS3v!y;XkQ3v!xb+!x/<3v!x/93v!x/8Q!x&&i!x&3!#<U'!#C=$3wO1S3x!s2%y!vY&zQ!x24Q3r!ss$y!x,'yO2!x&>Q!w}WyO2!wzJz!wz]i2J1bn0112J01020101fCf?f7f6f2f1O!#IK$J!v[$_Q2rO1S3{!vc$S3|eQ3|g01_0S3}Q2!#H;$1!#^B&9Q19Q3w!#4i&~O2Q22Q31Q1AO2!s3,KO2O2S40!|~22`oS41Q3|!wr$4Q3{O1S42!wX%43!wX:{Q42!wX&4!s}$4!w[-S45f1O4Q43Q1o!sw&!#LL$X!sT&7Q1oQ2wO1S48!s?&2xO2S49!#Qu0o!#3R0r!#8[%:O2O3O2S4:O1!se&14Q4:!#l,$t!sL&;O2S4;!#<b%!tK%;!s1+31O2S4<!sd'w!sZ&=O2S4=!sD$!#Nz,000g01QQQ2|Q2}O2S4>Q!#`,$2|O2S4?!u:'}O2!s?'~!#_C'4@!s/'A!sN'!s\$Bg01R9S4Cg01RU!t&%f1O3pB0000i2K2Ha!yX$KS4DQ4BQ4C!sf'~O2S4E!#>>,KS4F!#UDM1{!uf&EO2!v?&V!~]&31!#@/$4GO1S4H!~s'!sT$FO2S4I!z<$!yj$23Q4I!vK&Q1w!s3,!#@&&Q26!s;'!v6&!w>%J!#QD&!wA-GO2S4K!sG&L!sW%4L!wQ0Q2<Q!sI&Q28!ty&2S4M!#P2%31!su,HO2S4N!su&O!xf%4O!#c}/Q2?Q!sI&Q4G!#cr&3!sg&IO2S4P!sg&Q!#d/,Q2BQ!s?&!s],!tF+JO2S4R!s]&SQ4R!s],EQ2FQ!sB+TeQ4Tf4Q2IQ2JQ!#cr$!uc%S4UQ4JeO1S4V!vG6KO2S4W!sl&X!vG&!sb'f;Q2MO1S4YQ2:f2Q4CQ4BfAf0f1O2i2L1!yi%LS4Z!yi$E!yU$LS4[fB!tY02|!tY%\Q4?!tY$]Q4@!u`$!s%0g009nS4^Q2Pg02aVS4_g02bBS4`!sD$2bkS4a!s1%cT!s-%d5!#8T$2S4bg02dSS4c!z9$@O2S4dO3S4eQ!sf$Q!sa$Q4bQ!sH&9O2S4fO3S4g!s9'7O2S4hO3S4iO3g02e<S4jQ!tM'ehS4k!s1%fQS4l!{I%O2S4mQ!s\%n!t9'!su%AO2S4o!s:'k!s+$mQ4dO3!sN1?O2S4p!sN4!sC%<O2S4qO3S4r!s\1:O2S4sQ!u9%tO3!s$'g02g:S4u!|X$!vl$Q!u;'!sa'=O2S4v!s:'r!tH4s!tp,!vS28O2O3!ud&w!t>%Q4uO2!#<'&!s7$!#A3'2gfS4x!sh$!s+$!#<@%f2Q!#jm$4O2S4yO4f1Q!sM76!sM&6O2S4zO4S4{f3!s:&5O2S4|O4O4!#b2C!s=8g02hDS4}!#beU!#b_$uO2S4~g02hhS50!s<'XO2S51!#>;%O6S52!#a1+!#cbA50g01YAS53!yz%iOS54!v3$~Q!#jh$3x!#Pn$!#ju$QO2S55O3!t;'8!t8,!#e3U51Q2^!t%'!#B9%2S56!#@V'!t&@g01`ZS57!vl\iO2S58!tQ,3wO2S59!tL+!u1@9!#g>,lO2S5:!#eP&5;!u1D!t&B6!t&-LO2S5<!v0IQ!v'^2!wE+=!w[-9!s<+>!v5I>!u1-GO2S5?!yA'!v2b5Q50Q!{L+S5@!sua9!{a$2j2S5AQ!#lV%!v#'2kO1S5BO2S5CO3S5D!wDJ2b!sH+!wOW!{t%!}@$!s+0!ti+3~O2S5EO3S5FQ!}]%!s?&!wh$GQ5>O3O3!sA&5GQ56O3O3S5H!x&IHg01a>S5Ig01Zn!t,,2|O2S5JQ1\O3S5K!x?+O8!s$1!#mw@i2M4__x2!s4$Mi2N4__x!sB%Ni2O4__x4!s4$Oi2P4__x5!s4$Pi2Q4__x6!s4$!#vZ$!s%12!x7$US5L!#E~%5M!#@c$f!#K/$2Q1uf6O2f5!#C_,11Q1Xf3O2S5N!#@2&if5!#oa$5!~1&O!s5+L!#g-$!#Ou%3O1f5O2S5P!sE&G!#Dp$!tC$9Q1X!#QC&f9g02k2S5Qf6Q!yh%RO3Q!#wj$7O2S5S!#AW+!#M-&f8Q!#Ls+f9O2S5T!s5+:O2S5UO2S5V!#Ap$5VQ2~!#Id2!s+J12!#Zv$M!s+$N!s+$O!s+$P!s+$Qf0Q24Q1x!$0q-KQ1AQ1]fAfHfLfefi!#qX$p,5HATOP!#y|%!#r&$5i2R!#xo$!#rd$Ri2S!s6%!#rz$Si2T2z!#zE$T!s+$6i2U2H!sD%U!v:,40!#DV%0!ud&ei2V3H1!y~%Vi2W3H1!#R:$Wi2X2H!#sv$Xi2Y2H!tJ%Y!sz%i2Z2H!#Qc$Z!s+$!#tTAi2[!u$%!s6%[!s+$S!s+$Ri2\!sB%!s^%\i2]5cstr!#|&$]i2^!s5$!{m%^i2_!s5$!u&%_!s+$!#uO%i2`3CN!u6%`!s+$?!yf'!#G[$g01;Q!#m4'inpO2S5WO2S5!v:$3S5YeQ5Yg02kOS5!~,$1~g02kiS5[Q16!~R%!s-'5[!#gS%5[!|U'0g02lCS5\Q1!$;4%2mgS5]Q4^g02oVS5^g0319S5_g032\S5`f3O1O1Q2OQ5^O1O3O4!sm$34LS5a!sm&f3!#ZL$f2f1f!tv$bO1S5c!sR$Q!sM+Q21f0!#4u%dg00oeS5eQ5`g035oS5f!$8@&1O1S5gO4S5h!y2'!zW,]O2S5i!s>']f3!}j+21f3!#VE&!#[d&5bO2!#:x$jO2!yk$!s`+Q5d!sa/0!#j-%!sI-Xf0O2S5kQ28f!zP%S5lO2O2O2S5m!s/%!s$%pB012IO2i2a1r!s3$aO2i2b2vs!s4$bO2i2c2av!s4$cQ5XQ5Z!wwHQ!wr+Q!wm$Q5^Q5_Q5`Q5X!w_3S5n!w615XQ!wK+!vi$!vW-Q5XO2S5o!ux+!sT$!vD+!uV9!uQ'!uK%!#f@P4O7S5pQ5Z!u[7!u/5!#gJU6O7S5q!zA'rO1!uq5!uf2!yD3r!yD%!u{GQ2rQ!}9'!u9m5O7S5sQ2r!u:%t!u:Vt!u:EQ3hg037US5u!u-=5pQ2rQ3hO3S5vO1S5wO4S5x!sT121Q3h!~1&yQ!}k%z!tyLv!ty1!zY,y!}P-Q3h!}Q6Q3hO2S5{Q28Q3h!#8}%!s$,S5|O2S5}O2g00l4S5~!t?$W!s+$!|`7f0!|Z1!vG$Jg0380g038KQ!$JB%g03:>g009Qg00Me!xn%O2g03;dQ1_O1g03=JQ!$Iz%Q!$Iu%Q!$Ip&3O3!#4{+O2Q2Og03>nO1p,1MO5!~L;W!tk1g03@dO3!#w&%!~#$60g00n4S61!sT$S62O6Q5neQ5uQ5xQ5}g03B_S63Q1Zg03DS!#f;$64!#3/'wQ!vC/1}Q3Dg03EQS65!#85&0Q64O4Q3G!#kf+!zk$Q3cO3S66O1S67O2S68O!#Cy$J!sz$Dg03G7S69!#y1%5W!sn&D!t5%f0Q68O3i2d1o!s]$d!tY&!#yZ+]Q14Q35!s%$>g03HbS6:Q3>Q35Q1@Q36Q37O1O2S6;O2S6<O2S6=Q!sI,J!sI/>O2S6?O2S6@O1S6AO2S6BO2!um'Qf0!tH&40!#Dz$!xy&I9S6CQ1!ti,O1S6DQ6DQ6BQ40!#lj&Q!#ES%6DO2!#n43!#>+$!sV$!#o2'!uW%!#DG$3!#c<'!$Vl'!#NY$6EO2S6FO2S6G!sI-K!sI/HO2S6IO2S6JO2S6K!#>s$6LQ3q!#4W&}!#9i%~f0i2e1x!uS$e!s>-!$Cg$NaS6!#H-'!$S[$i2f1y!sU$f!s[&6BQ6Kg01O?S6N!t/'!#I%-!t6%!t1'!s182!tB&!v[%g01OeS6O!tV+PHS6PQ2!$&h$2O4O2i2g1m!sc$g!s+$@S6Q!y6$]!wF&1]O2Q6AQ6Jg01PlS6R!#m1%!s%&!#m7$!t[833!sj'4f0O1!#6,%eS6SQ6@Q6JQ6N!$%F&!sx,g03IVS6T!t$'4Q21g03J6S6UQ6=Q6G!s]8Q!sX1Q6U!zj$1!y\'!x?$VQ6<Q6F!tF;JYS6W!sl-2g03K9S6X!sq&6VQ6;Q6E!tOK1@Q1A!uy'AO2!|C'!yz'!sA'!z0,YOBOBOBQ6?Q6I!t5:!tp0Q!tk0>Q6H!tkLJQ1K!tP'K!tk6!t['O<O!}E$!}H+!}}$<Q!#sF$43Q45f2O4S6Z!s3$6Q47Q48Q!#r4>gQ2rQ4;O3O2S6[O1S6\!#9}%14Q6[!v&%]!#r3+<O2S6!$/o$S6_!sQ&6^O2Q!#r'4>O2S6`!#j7%!#Ny-S6aQ4>Q4AQ4DQ!#pGR!#o6%S6bQ!#p,'4KQ!#o{/!#nb$O2Q4L!$T[,6cQ26!sC'S6dQ!#on-4O!#N`%O!u#0S6eQ2<!#ne&S6fQ!#oT1!#na&6g!#oJ$6g!$TI06hQ2?!sL,i!#oP/!#nK%!$TL-6jQ2B!#nd'6k!sV,4XQ4W!sN,l!#o7&!#nI%6meS6nQ6mQ!#nt7LO2S6o!sQ&p!ub%6p!ub&S6qQ!#np-ZQ4[Q!#n01!#~$2!#hE$!#h#$!si$rf1!s5&!yc$s!#h4-!#ZV?!#[l&!#\%/G!#[M,!s8%>Q5=!#j\%!sA36!sA+O3Q50Q!#[x,!#Zq>!s+$M!s+$!#84-!#:Y%f0!#:X4f!}K+!#Bl$!s?,2!s?1O2Q!#X^'0!#X^-1!s],f!sP%3!#Wp4f0!#WN'O!#T;$!$K&$R!#Tl,!#Vn%!s+$UQ6L!$K:$V!s+$W!s+$X!s+$!#V6%!s+$!#V0G!s+$!#U~/!s+$\!s+$]!s+$^!s+$!#UY/!s+$`!$&v&O8g03K\S6tQ!$h5&g03LAS6uQ6@O1O3g03M<!$5|%6@O2O6!#@1$Q!sY-Q6ug03Nc!$0,92O1O3S6vQ5WO3S6weQ6wg03PH!sm$v!#Cs'Q!#B~&!#Cm7q!$$f+7O2S6xO!#8P%y!#Cq0!s\'!$6\MQ2sQ3RO8S6zO2!#DC/!t&'dQ6C!s|$!t,&O1S6{Q6{Q6zQ67Q2I!sC%!#BV&{O2S6|g03PdQ1>Q67Q6zf4O4O8!$?e+6v!u[$g03Q@Q1c!$H8Z!#Cf0!#9X-3!$,1$!#9UG!#P0N;O7Q2rQ6^!#:'$}!$,2-6}O!$,2%!$+L%!#7\&=!#9p7?!$&5%!#9m0!#9jTE!#9j&!$%'%!#9g+N!#9g0N!#9g'O!$&\1!$$n&!#9a,6g!#6}%g!ts0Q2<!$$f+!#9[,4S!ue%4S!$%t4!#96%!#9J/W!#9J2Q2B!s<+!sP+6pQ6o!$%R1!#8n%f4Q4UO1!#9;5MO2S6!#CI%7!#cY%7!#^7$!$%1$LO1!#9<0fBQ4\O1!#9@%!$]3>!$Z>$!$bS%hQ2iO4S7!#7[$!$ZM62oQ!$Yu/!#5q;!s+$!#5m~!#5mE!s+$?O<O6Q5Wf0!$8{%?!#4G$!#Q^$W!}l'RjS72!s6%!}:1!#C\@6\Q6]Q6_Q!#B:[6bQ6cQ6dQ6eQ6fQ6hQ6iQ6jQ6kQ6lQ!#?A'!#>i;p-0p-0!#<6,!s%1!$&4%_!$%[3qO3S7!$%V$!$&S,h!s/'pQ4s!$%i'O!$%k,!#?p1!s+0|f8!$%H&O4f2!s2-!sU2zf3!sC-8!#@d/7O2S74f4!s5&8O2S75O4!$%v\Q!$%qV5G!#y0/O6S76!$%VI!$$#':O!}h$7!sp$!#Ai$!#Ax&!sK&RO2O3S78!s[-P!$`4,79!sh%:!$%qw;O2S7;!#{a&7<!#~ev!$%_-79O2S7=!t?+>g03TaS7?!sf7f:O6S7@!#~>b>!wB-!s+%F!#FE,5O3S7A!#FX-7;O3S7B!w6+S7C!tO`7:!y]0!sr`!$m'$77!$'\}!$'L$55!ut+DQ!we:;O6S7E!uHb7=!v<$!$%`U!vGF!$,R'S7FO8S7G!$#_P!#Kl-!s+$O!s+$P!s+$Qi2h4__x7!s4$hi2i4__x8!s4$ii2j4__p!$vF$ji2k4__p!#[A$k!#7TBGQ!$#v'7!#A+%f6!#A''!#5c$If7!$#y35O2S7!#@{'if4O2S7Kf:!$#F'4!#M/+3!#M/-6O2S7L!s5+7O2S7M!$QV$!s^$:!$FV$7NQ11f5!sw%!t3%!$$`%9O2f!#ym'f9Q5Qf7!$$C$7O!$$C'!u-$PQ11f9f:!$#[W!$#aI!s+$h!s+$i!s+$!$k%$kf0Q1HQ1m!$F#+RO2S7Q!#B3%RQ1wQ!s4+SQ7Q!#Op&!#xw'5XQ1]f;fHfLfMfUfafj!$$K1C!yU$!#PAB5o!#PA~!#PAK!s+$?Q5oe!#gy4!#pm&14Q6:Q3BQ3{O2S7TO1S7UO2S7!$+k$Q!#q>-1u!$Q[$7WO2S7!$N'%7Y!#gP,!#f;0!#e}&6MQ1!#ed&!|@%!#g4%S7ZQ7VQ7XQ!#g2^6QQ5X!tq$IQ1~Q5XO2Q7UQ7WQ!#fEM6SQ7T!sZ$!#bnIBQ1u!#b8&uO2S7[!$UR%44!#b,%2~!s%$!sI$!vI%\O<!#EB~!#EB~!#EB:!$I^'q!s/'fQ4hO3O3S7]!#EM/!$Jl'e!$Ho0lQ!va+^Q4p!$Jl2>O2S7_!$IS<!sL%;O2S7`O3S7a!#G+3sO3S7bQ4g!#]^&S7c!$Ib,!#FwJz!#Fw1!$IS04Q!#F?$!#G+174!s\03Q!$I[^Q!$HMJ56!#Ee2!$HC+n!#Ee$dQ!$H;/S7e!#Bcb!$a^-S7f!#@IY7@Q!$Fdc2`!#D@3!#cS'EO3Q7B!#D=/7!x{$!u/'g!#@|`7Q2^Q!$G|'S7h!u~[E!t7B;!t7$!$G&&S7i!#D\E!$FXeQ!$FS$56Q5C!vT-j!wwa]!uC$!$N\&S7k!{NJ!#iV'!{K'!$E~%2^Q!$D|+8!#DCn!s+$h!s+$i!s+$j!s+$!#C{B!$Dg'3Q!$Dg'8!$Dg3f!$h'%7lQ10f:Q!$DU$!s^-1Q21f5!#Cb$7IO2Q5T!#CN$1f:!$Dy&f>!s5&!$Di$7N!#Cl'5Qf9Q5B!sX&Q2\!#Cq$!s{$9!tc&:O!$0%&!#CG~!#CG<BQ1kQ24!#By&!$DN/]Q42Q5XfAfKfLfMfffj!$DP7!#C'H7Y!#lF~!#lFS!#Bq04!$1`$~O2eS7mO4O6Q60Q6!#l:&DQ!$0/'g03UES7nQ5XO1!#kK-5wO2O3e!#^$~!#^$~!#^$4!#]}:7_O3S7o!s=4`O3S7pQ4i!#>%$!#?o4!$c&37_!#?d+!$b-&7aQ!$bm-!#>qQ7!#>q@4!#>q/6sf7!#>_~!#>_,!#Y&,7dQ59!#\kM!#\3[7>!#Vg:9O6!#>1z>!#>1%A!#>6%!#YO`7DQ!#]Fd9!#[ul!#YS%A!ua'CO3S7q!#<5'r!#=+f!#YY+s!ysJ!#b_$`!s^+t!#<oy!#<iE!#<f'2!#<f+7O2f4!#YT36!#XD$7Kf9!#<c64!#<c%M!#<h%O3!#Xr18O2f<!s`+8!$ZI-8Q7OO3S7uQ7P!t<&8O2!#<H~!#Xc6!#<B:5X!$Yg%M!#<=9A!wc$!#<=B!#t~$5X!%My&!#XJ~!#XJL7mO8Q5uQ5zQ5|Q63Q1ZQ3>!#rv$yQ5g!$#g%!$DU'!$F\%yO2S7vQ3>!$D`0!#<G%eg03VbQ!$V;07wO2S7x!$#d&S7y!$$k0HQ1=Q3>Q3I!s/'J!#QB$zO2Q7y!$$<+!$$4$7zQ7wQ6|Q5!{1%!$ZI$3XBS7{!%J`,2S7|!sF$}Q1>Q7zg00lRS7}Q3>!uB%!%Az$O3i2l1z!ti$l!$Fg%!sn/!$'W%!si$Q!sd$f!$E],!tR$>g03YfS7~!s\-1>!s\+f0O3i2m1l!sY$m!$&>%!sT/O2!t$%!tG0O2g03[N!s7-6!wJ&7|O2Q61!sT11O6!w=,p,4HSEC!#AI$!u1&wO3e!$'9-!$ID'3hQ14Q3>O1S8!v1$!xK$f7!wP$>!%6g75!sB%O2S81Q3B!#^K'31!#az$82!#W]$8!%2%981Q82!$BfP6V!s/+OB!#\R%7[!%73b!$7^+G!#M2$4~!#9s'dQ!#~H6Q83!%762O3O6!#|D,!|+'72!s1%!zf&5y!uX$1Q1]f0!$FJ%l!#EY~!#EYt!wi&!$<C86rf!wC+O4S8!#C/C7F!#;{H!#o6%!#@C'G!#Bp/!#;uDS85!yu'1!%-Q$!%^h%1f!$1#3!#9='S86f0Q7QQ1]fa!$:mI1!$PG&!$@A&87!#8A~!#8AT1[Q1\Q7vO2S88Q3}!zR$!z?~!z?{!s%/!$'h;!#d]+7p!#eN%!#LX6d!#La3q!#LD,Q!%0+9v!sS-!s/%sQ!%/MC!#Lp/!%/H+!s<&|f6!|M,!$+b4y!$+b/6Q4{O4O4S89!#L~Y!$'VK!#J],!$'0+9Q!$&{%8!$&{-S8;!#Lo\!#IDB2^Q!%'u+8<!#J=b7Q!%%j'3P!%kH+8=!s}`8!$%#0S8>!#M#`!#`T&4~O3S8?!#5_/77!#bD+8!#cFa>!#K^08A!#RIC!#MWC!#M&,!%&wb2`Q5GO3S8B!to+C!wNBBQ5IQ!%%m[!#M~@Q!#444!$$<'1Q21Q7L!#cD-S8D!$$$+3O2S8EQ11f3!%$~$8F!#:-$5!zE$S8!$@y%f7!$#`$8H!#bd%4!%oM&f5f7O2O2S8IQ11f6f5O2Q!#MW%!$A2&!%$^$!}V$J!$A#$8J!%$@~0Q7RQ7SQ2!#MW17Qf;fLfSfUf]fa!%$<8!#:j,!#<C7!uJ'87O2S8K!uC$7!%#w&!sK$!$A^~!$A^L2S8LO6!#Cs221f0Q80!#g_'!#C{4!$#Y'21Q3c!w|&M!sZ$S8N!$#Q-8M!sD&O!s<%!$#C<7ZQ8NQ8O!#~{b8MQ8M!#}>%8MO2Q80Q31!#~{Q!#I,'!#~8+!#~,~!#~,n!v[6!#?V2v!#>?,!#?K:!#eX+!#>v37p!sf-!#|u'!#d}7S8P!#?0'!#>5D!#<y\!#bg88O6S8QQ8<O7S8R!t&C!#<5D!#;`D!#:rD!#9{O!#<WE8B!#On'!#uz9!#`,cj!yl98DQ10f7Q8FO2S8SQ8GQ8HQ8I!#8['5RO3S8TQ5S!#34'f7!$R|$31!#tEV!#^oHjf0Q1k!#8+E!#8&X!#5,$7!u9,!#s~~!#s~SS8UQ88Q8LO6O4!#se+!#U?+nQ5yO1!#UD%x!#sX~!#sXzQ!#54@7!#MY'b!#MY=!#5'4`!#MY5!#ru@!#L}3yf5!#VL-V!#rk05!s]25!#r{%O4!#5n|!#qZ;7O6S8W!#KWD!#5IE!#HFp8C!#4ji!#4d6!#Fq0!$F~$5O2S8X!#mY00Q8E!#mY$!sT$5!#lm%1f4!%>'$!$Hs%5Qf5!$&`0!sZ$!#FM&6!#ZH2!#54`jf0Q1m!#5-%!#5'6U!#F,3!&:S$!#5%B8K!#[7~!#[7R8UO8g03]3Q!&$\$Q10Q!%6c&g03]fQ1\!$r[$!#F6%!%vk$42O2S8Y!xW$!%8J>!#j`$!%8<121Q6x!wt&!sY,6x!%8D66xO2S8ZQ28Q6x!#IJ%S8[O!%;#0lQ5u!%9x>8Y!tU+S8\!tX,8MO2S8]!sX,3c!tS,S8^!tV,3cO2S8_!v7$c!sE&`O2S8aO2S8bO2S8!sH$dO2!$my310Q!u8,{Q2|Q1!vu%S8eO2S8fO2S8gO2Q8[g03^OQ8ZQ8g!sZ4!#HI,}O1S8hO2S8iO2g01d\!sZ$ZQ2Ip-0Q8Z!|E$!s1%Q8ZO3eO3!#J'+28!ss08!s=&6MQ28!$JH6Q6x!tU$I!sL$xO2Q8fQ8i!#JY9{!#JYE{!sS'!sy%!%2]%Q6PQ2{!%2X+!sT$!%2S%Q2|!s%$!$IG$|O2Q8eQ8hQ6Rg03_8S8j!tT-f!s%$!tI88j!$JV&f!%2P-Q1\Q2}!t,'}O2O<OBO<O6f1O4S8kQ8[!$s3/4O4S8l!#=S2!#=G$!$s</tQ!%+Y%S8m!{9'`!$r;7@!$r;7S8n!%,&]!%'e%8o!$rA,P!#73'Q4QO2Q6g!#W/-pQ26!%']'8q!%+z0S!#V$$4S!tw0S8rQ2<!%'b'8s!$rE0X!#7K$4X!%+o08tQ2?!%'l'8u!$rK/!#j=%!%+o-8vQ2B!#jV+w!sV,70Q6~!sN,x!$rT&!$r/%8yeS8zQ8y!%+o8NO2S8{!sQ&|!#XY%|!uW&S8}!#oOP!#o:D!#dyE!$,['!#=='7F!#=3H!{g'}!{Y$Q5Qf1!#;x+f1f!#o/7f0Q1]!#;%+!#:s&!#o9A!#:#$YQ5iei2n3H1!t]%n!s+$!#:zd!#:t^!#;d%Q5uQ5oQ8d!#770!~'%!}sG8mQ!}4\8oQ8pQ8qQ8rQ8sQ8tQ8uQ8vQ8wQ8xQ!zN+!yv<!$0f8!#HK+i!$sZ6qQ4f!#GwL8V!$sH>|!#H+-f5Q6s!#GbF!$oKy1Q!$k_/!#GqF!$mnD!$9]<8Q!}2/G!#GEgB!$6+<!%hy$7J!#G&,!$5S,2!$gt-4!xF$8X!$5Z&5P!$60$1Q2\f4!#gN%f6!#G+E!#F~C!s+$!$4q%28!#6+%TO2S8!$_8%90Q8~!$5-%!$f;$GfLfOfl!#G5G!#3F'!$f,%!#3?~!#3?U8\Q8c!#3?~!#3?~!$Rm@!#Ts44dQ!$af:!#{s'o!$Hl+kQ1~Q7^!&,T$!$`]Y9!$Hj575!%#{'9O2!$`_89!$`_U!$_ED!$^p[!#4eE8!#z1&Q!$wuF!#eIP<O6!$`@G!$_?D!$^j\!th9=O6Q!$^Uh!$]uD!$]HY!%Gr+J!$]Q%!$]SC!$]Uli2o4__x9!s4$o!#8r-i2p4__p!sx%p!~,H!$]w69!$]w17l!#F{'!sB$;O2Q10f=Q11f6Q1l!#T;$!sl$!$zi,6!#9s$5TO2Q5U!#Dw&;!$^,'A!s5&!%{p-;!$HM-;Q5Qf:!#ZU0!&F,%21f:!%>j&2Q2|f;!#U$$!$^?`!#:|H!$^E4o!#;<-!s+$p!$^Q'90Q24!#;3+!$^W@Ofh!#;I$!$IB3F!yA$!#;WB8\!#;W~!#;W\]Q8b!#;W~!#;WzQ85Q86f!#@;$]fc!#LFI!#]A'!#P'%!#n8&!w]~!w]X^Q8a!#@6~!#@6}!#4x5!#z_q!#y}~!#y}~!#y}<!$7H%!#yr~!#yr7!#yh-!#y[,f7!#d^+!#7Gu!#yS%23Q8!#Zl$Q1w!s1+!#yc28~f;fMfUfWf_!#ycO!~Q-!~N%!uI+!~Q~!~Q^_Q8`!~Q~!~Q~!~Q$!%RL>!#EQPt!#ET:3O6S91!#Ts-t!|+H!{f+0Q5kf!%YF'!'5n2!zZ+90Q8~fL!#9IMXQ8{!yn~!yn\!ye~!ye~!yep9!$KnE!$Cx,S92!yw-92!ywRf1Q5lO2Q28f1!#6=0!yw/!yI&~O2!z#O28Q8{!#4o~!#4o\!$&a$!$&g%1!&27&66O2O1S93f3O6Q!&2l@93!#JC'Q8c!#JQ$!u]%?!t'/O4i2q2A!uS%qi2r2CN!s2$!'>u$!%$5$Di2s3xf!v>%s!s+$Ii2t2BL!s2$t!wz$!&ob%!#tF$n20110!s#$12!s/&!sF$?i2u2R!xZ%u!sR'1!sR:!s+$G!sLHH!tF?2!tF$v2_H!sR$vi2w2L!t~%w!s^=i2x1v!sc$xi2y2L!$mz$yo").
Qed.
End ME.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section MODEL.
Context {rc : runConstT}.

Lemma reserved_top_ge : forall l e, In e l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= reserved_top l.
Proof.
  induction l as [|[a sz] l IH]; intros e Hin; [destruct Hin|].
  cbn [reserved_top]. destruct Hin as [<-|Hin]; cbn [fst snd]; [lia|]. specialize (IH e Hin). lia.
Qed.

(* a worker port727 (): KL (Spec/KLink) reads only minv, m_halted, m_vmmaps and m_kernel, so it carries to any
   model that agrees with a KL model on those four. Run.init_config's start model is
   with_vdso (vdso_run_init (ed_vdso draw)) (init_model ..), and the read chain's models add with_tid / with_fds on top:
   none of the three touches m_vmmaps, m_kernel or m_halted. *)
Lemma KL_transfer : forall L pbrk (mo mo' : Model),
  KL L pbrk mo -> minv mo' -> m_halted mo' = None ->
  m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> KL L pbrk mo'.
Proof.
  intros L pbrk mo mo' K Hmi Hh Ev Ek. destruct K.
  constructor; rewrite ?Ev, ?Ek; assumption.
Qed.

(* a worker port727 (): the start ledger is init_model's (the image's reservations, then the vDSO pair,
   State.init_reserved); KLink's KL_init proves KL there, KL_transfer carries it to [mo]. The heap's ghost ledger stays
   [led_init (reservedZ segs) atop]: KLink's kl_resv splits vm_reserved into the image part (= reservedZ) and the
   vDSO pair above start_brk. *)
(* [comment removed for export] *)
Lemma KL_init_vm_gen : forall segs (mo : Model) (brk0 mbase sp : word) lim (inp : ProcInput) atop,
  m_vmmaps mo = m_vmmaps (init_model (segments_reserved segs) brk0 mbase sp lim inp) ->
  m_kernel mo = in_kernel inp ->
  minv mo -> m_halted mo = None ->
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true ->
  KL (led_init (reservedZ segs ++ RunHit.vdso_resvZ inp sp mbase) atop) 0 mo.  (* a worker (B1): the ledger holds the vDSO pair *)
Proof.
  intros segs mo brk0 mbase sp lim inp atop Evm Ek MI Eh Hb Hpos Hsp Eatop Hceil Hlow Hmb Hrd.
  apply (KL_transfer _ _ (init_model (segments_reserved segs) brk0 mbase sp lim inp) mo);
    [ | exact MI | exact Eh | exact Evm | rewrite Ek; reflexivity ].
  exact (KL_init_full segs brk0 mbase sp lim inp (reservedZ segs ++ RunHit.vdso_resvZ inp sp mbase) atop 0 eq_refl Hb Hpos Hsp Eatop Hceil Hlow Hmb Hrd).
Qed.

Lemma KL_init_vm : forall (mo : Model) (brk0 mbase sp : word) lim (inp : ProcInput) atop,
  m_vmmaps mo = m_vmmaps (init_model (segments_reserved psegs) brk0 mbase sp lim inp) ->
  m_kernel mo = in_kernel inp ->
  minv mo -> m_halted mo = None ->
  valid_brk psegs brk0 ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  atop = bv_unsigned sp - stack_max_size ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true ->
  KL (led_init (reservedZ psegs ++ RunHit.vdso_resvZ inp sp mbase) atop) 0 mo.  (* a worker (B1) *)
Proof.
  intros mo brk0 mbase sp lim inp atop Evm Ek MI Eh Hb Hsp Eatop Hmb Hrd.
  apply (KL_init_vm_gen psegs mo brk0 mbase sp lim inp atop Evm Ek MI Eh Hb); [ | exact Hsp | exact Eatop | | | exact Hmb | exact Hrd].  (* a worker (A1): the kernel ledger's segments are the IMAGE's (segments_reserved / reservedZ), not the run's *)
  - rewrite reserved_top_plain. lia.
  - rewrite reserved_top_plain, alloc_ceiling_lo_val. unfold brk_aslr_max, PGSZ. lia.
  - rewrite reserved_top_plain. unfold brk_aslr_max. lia.
Qed.

(* a worker port727 (): the start model's VM state is init_model's (a worker's m1_vmmaps: RES = init_reserved)
   and its kernel build the launch's; the launch's channel reader feeds minv_init through KL_init. *)
Lemma OWN_init_vm : forall (G : PState -> Model -> Prop) (mo : Model) (brk0 mbase sp : word) lim (inp : ProcInput),
  m_vmmaps mo = m_vmmaps (init_model (segments_reserved psegs) brk0 mbase sp lim inp) ->
  m_kernel mo = in_kernel inp ->
  minv mo -> m_halted mo = None -> valid_brk psegs brk0 ->
  sp_window_lo <= bv_unsigned sp <= sp_window_hi ->
  ATOP = bv_unsigned sp - stack_max_size ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true ->
  G (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ inp sp mbase) ATOP) mo ->  (* a worker (B1) *)
  OWN [] G (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ inp sp mbase) ATOP) mo.
Proof.
  intros G mo brk0 mbase sp lim inp Evm Ek MI Eh Hb Hsp Ea Hmb Hrd HG. split; [|split; [constructor | exact HG]].
  exists (led_init (reservedZ psegs ++ RunHit.vdso_resvZ inp sp mbase) ATOP). split; [|split].  (* a worker (B1) *)
  - apply creach_init. pose proof atop_range. unfold atop_hi. lia.
  - exact (KL_init_vm mo brk0 mbase sp lim inp ATOP Evm Ek MI Eh Hb Hsp Ea Hmb Hrd).
  - intros x [].
Qed.

(* [comment removed for export] *)
Lemma allnone_init : forall resv atop, allnone (ps_m (ps_init resv atop)).
Proof. intros resv atop sc. reflexivity. Qed.

(* [comment removed for export] *)
Lemma room_init_vm : forall (mo : Model) (brk0 mbase sp : word) lim B,
  m_vmmaps mo = mkVmMapsFull (segments_reserved psegs) [] [] brk0 brk0 lim mbase sp ->
  m_vm_lazy mo = [] -> m_vm_materialized mo = [] ->
  sp_window_lo <= bv_unsigned sp -> B + 4096 <= lim ->
  room B mo.
Proof.
  intros mo brk0 mbase sp lim B Evm Hl Hm Hsp HB. unfold room. rewrite Evm. cbn [vm_reserved vm_maps vm_init_sp vm_limit app].
  split; [exact Hsp|]. rewrite app_nil_r, segments_reserved_plain.
  split; [repeat constructor; cbn [snd]; rewrite unsigned_lit by lia; lia|].
  split; [cbn; lia|].
  unfold vm_backing_used. rewrite Evm, Hl, Hm. cbn. lia.
Qed.
End MODEL.
