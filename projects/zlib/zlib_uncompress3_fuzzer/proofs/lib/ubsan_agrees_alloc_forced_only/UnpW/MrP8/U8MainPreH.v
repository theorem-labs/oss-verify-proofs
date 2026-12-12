(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StepTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StreamSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.WsegFast OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MemSplit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ExitBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image InitMem Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PImgRun.  (* a worker (A1) miss kit *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import PState. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr Require Import MrFeasNull MrRoom.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import U8HBase U8HConv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8MainPreH () := KReplay.lz_vm "##YuI4ELinuxProcessSemantics?!s<2;StackLayout:LaunchAuxv00!sgK<MemImageType8PhdrInfo00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!v&V7la_rseqI!t/+4Init9Datatypes4bool00!sF25Logic2eq!s@4!s`-list00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Arr4u64sC!tN+5Lists7ListDef3mapI!w@=Z00C!x%@7Z_to_bvC!uV;3appK!usA!w~>1Z!xDI1!uV<nth!tM<3nat01!uWA;bv_unsigned!yQW?la_sysinfo_ehdr!sjW;cw_l1i_size!sfW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszC56Stdlib6ZArith6BinInt1Z4of_NC!#82V7ph_ad!{=M!sc06ph_ent!sb\num!#3A?1!#4#A1!~xA2!wxXbuild_auxv!#8B<prod!#;8-!sF81!#3uWAT_SYSINFO_EHDR!sjW@AT_L1I_CACHESIZE!skWD!sk/GEOMETRY!t\]D!t\gD!t\e?AT_L2!t[aC!sj-!tZd3!tZf3!tZe>AT_MINSIGSTKSZ!siW8AT_HWCAP!scW9AT_PAGE!tIY9AT_CLKTCK!sdW7AT_P!|zZ8!sb$ENT!sc]NUM!u+[BASE!tG[FLAGS!sc[EN!y~Z6AT_UID!ug[E!sbZ6AT_G!tE^!sbZ9AT_SECURE!sd[RANDOM!sd[EXECFN!sdWDAT_RSEQ_FEATURE_!#4OZ=!so'ALIGN!wG[NULLC!#N[68eq_ind_!#@OK>Riscv!sE+@word_to_le_bytesK!#Oi:1!#OIy6MStateC!#NG%_!#Kv-!#PcyMem3le8C:!t,t4UnpW7PlainU8;RM!sG$Tree:rauxv_list!tE{4MrP8:U8MainPreH9!t@$vals!z4W:!sd$!y%$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module SD := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs expanded *)
(* kitfix4 alias stage: Module SS := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup expanded *)
(* kitfix4 alias stage: Module SF := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts expanded *)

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
  ltac2:(KReplay.run1z (kr_t_U8MainPreH ()) [] "#&I/p%1p%2p%3p%4p%5p%6p'2g0000g0011g0021S10g002TS!s6$32S12Q!s%1g003WS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%1g004<S1;f7O1g0058S1<Q1<g005XS1=g0062S1>Q10Q11Q15!t2%?O1S1@g006RS1Ag0082S1Bg008NS1C!t$$Cg008lS1DQ19f0O2i201zpB0120S1Eg009RS1F!sN%9oS1G!s1%:OS1Hg00:mS1IQ16!t>%JQ!sF';RS1K!s1&nS1LQ1B!t=+<MS1MQ!u^%N!sX$:g00=7S1Of9O1!s8+>;S1Pg00?;S1Qf9!t1%R!sE+@8S1SQ!s@,T!s@+A8S1U!s@-V!s@+B8S1W!s@-X!s@+C8S1Y!s@-Z!s@+D7S1[!s@-\!s@+E6S1]!s@-^!s@+F5S1_!s@-`!s@+G4S1a!u],f4!s-%Q!wG$Q1HQ!yM4Q18O1!s$02S1b!s]:I!s/-!z#&cO1S1dO1S1e!sf,f!sf/g00H7S1gg00HUS1hf8!sM'i!t51gg00IRS1j!sH,k!sH5JNS1l!sH,m!t92KJS1nO2S1o!s?'!s/&f7!s-&6!s-25!s-1!sW,2g00KhS1pQ1:O1S1qO3!s$T4S1rQ1nO!wO%C!wI1!vm%!vg&sO1S1tO1S1u!s7%v!sY'!{P&LHS1wQ1LO1Q!sz5IQ!s]'x!s]/Q1wQ!s[&O1S1yQ!t\8IQ!tG%z!sL%{!sh4yO1S1|!tE9!s[&}!s[4|O1S1~Q!uv;IQ!ui$20O1S2!yP$S22!sk4~O1S23!tH8!s['4!s[323O1S25!ub;!t@%!#3Z$27!sc45O1S28!t@9!s[&9!s[48O1S2:!v?9!{~$S2;!s[4:O1S2<!s[66O1S2=!sV4<O1S2>!sV6cO1S2?!sV4>O1S2@!tc9!#7i$2A!s[4@O1S2B!s[9!zh%2C!s[4BO1S2D!s[64O1S2E!sV4DO1S2F!sV6!y$$G!sV4FO1S2H!tc9!tf,IO1S2J!sc4HO1S2K!sc6!xX$L!sV4KO1S2M!t;94!t8%N!s[4MO1S2O!s[5!z'%P!sV4OO1S2Q!t36dO1S2R!sV4QO1S2S!tc9!xm$TO1S2U!s^4SO1S2V!{q8!vN%WO1S2X!s^4VO1S2Y!uF6!zZ$Z!sV4YO1S2[!t66eO1S2\!s7'MQ19f3O2S2]!u:1I!t]$!v|%^!t+4[O1S2_!t+,pQ1CO1!#6}E!s$hQ1F!tW$<Q1>!tG$f0!u302T!u-%`!v}1W!s<%a!s<&!s/+1HQ17O1S2b!u?3S2c!s9'i211rn011210002000!tB+n!s/-!sf,S2d!sk$4O1g00LgS2eQ1Fg00Mf!#Cj$O2S2fQ1GQ2fg00NFS2g!#D''NfS2hQ!#AW$O4S2i!sN%Q!sI-OjS2jQ1RO4S2k!sE5PoS2lQ1TO4S2m!sE5R8S2nQ1VO4S2o!sE5S=S2pQ1XO4S2q!sE5TFS2rQ1ZO4S2s!sE5UJS2tQ1\O4S2u!sE5VRS2vQ1^O4S2w!sE5WVS2xQ1`O4S2y!sE5X^S2zQ!#B3$O4S2{!sI5YaS2|f4O4S2}!sD5Z^Q1bO4S2~!sB5[\Q1fO4S30!sB5\ZS31Q1iO4S32!sE5]VS33Q1kO4S34!sE5^SS35Q1mO4S36!sE5_PQ1oO4S37!sB5`L!sB&8!sB5aIS39f7O4S3:!sD5bFS3;f6O4S3<!sD5cAS3=!sD%>!sD5d=S3?f5O4S3@!sD5e8S3A!sD%B!sD5f4!u$&C!sB5g2S3Df3O4S3E!sD5h0S3Ff2O4S3GQ1pQ2fO1S3HO3!s$UQ1FQ2f!#3+%2f!#3+&!t>2n!#FI%2aO2S3IO4S3J!sM5j7!sM'bO2S3KO4S3LQ!tf%S3MQ3Hn010!s#$2010!t76k9!v1$!sZ$S3N!tq$1O3f0g00l5S3O!sP$Of8O1!s0$=Q1@Q1FQ1?g00lSS3PQ2!#HE'JO2S3QO2S3R!sJ%Q!sE$f0O2S3S!s9/!sX'vO2S3TO2S3U!sE7M!s+$RO2O2O2S3V!sJ7xO2S3WO2S3X!si=T!si'Y!sJ7{O2S3ZO2S3[!si=V!si'\!sJ7}O2S3]O2S3^!si=X!si'_!sJ62!s@$`O2S3a!si=Z!si'b!si74O2S3cO2S3d!si=\!si'e!si77O2S3fO2S3g!si=^!si'h!si79O2S3iO2S3j!si=`!si'k!si7;O2S3lO2S3m!si=!#6j$!sm&n!sm7=O2S3oO2S3p!sm;f4!sf%qO2S3r!sk7?O2S3sO2S3t!tZ=b!sl%uO2S3v!sl7AO2S3wO2S3x!sl=f!sl%yO2S3z!sl7CO2S3!zm$|!sl=i!v2'}!si7EO2S3~O2S40!si=k!si&41!si7GO2S4!sE$3!si=m!si'4!si7JO2S45O2S46!si=o!sg%7O2S48!sl7LO2S49O2S4:!sE&!sN9NO2S4;O2S4<!xv<7!t~'=!sh7PO2S4>O2S4?!sh<6!sf%@O2S4A!sk7RO2S4BO2S4C!t}'!sN8UO2S4DO2S4E!t;<5!t;%FO2S4G!sk7XO2S4HO2S4I!t;'!sN8ZO2S4!wU$K!vb@\O2S4!w7$M!sE7]O2S4!w-$O!sE7^O2S4!vc$Q!uI<!uG$!vB$SO2S4T!sn7`O2S4UO2!sB03IO2S4!#8l&4!#8u03K!sT21oO2S4W!sT'WQ1pQ1?O1S4XO3O3S4Y!#=A&S4Z!s,%[!s,%\O!#=p?O3S4]!s,%^!s,%_!s,%`!s,%a!s,%b!s,%c!s,%d!s,%e!s,%f!s,%g!s,%h!s,%i!s,%j!s,%k!t9%O3Q2e!#=f&!#HV'!#H@'!#H&'!#Gl'!#GV'!#G@'!#G&'!#Fl'!#FV'!#F<'!#F#'!#El&!#EY'!#EC'!#E,'!#Do'!#D\'!#DI'!#D4'!#Cw'!#Cb'!#CM'!#C8'!#B}'!#Bh'3G!s/'!#A;&3LQ!#@<$S4lO3!s$V1S4mO3i221bpB0122Q!#@z%PQ1Q!#am$S4n!#A&1Q!#@g0!#Lx&2S4o!s>'!#@V'SQ!wq-4mO3!t51S!t5-p!t5<!s~6!tG%!|5$q!s:'X!tC-j!u]/!tG6U!tG-r!tGN!t<6!tY%TO2S4s!s:'[!tY-i!w<3!t]6W!t]-t!t]`!tR6!to%VO2S4u!s:'^!to-h!to3!ts:Y!ts-v!tsr!th6!u,%XO2S4w!s:'a!u,-g!u,7!u1:[!u1-x!u1~!u1%!t~6!uC%ZO2S4y!s:'d!uC-f!uC;!uG:]!uG-z!uG~!uG;!u<6!uY%\O2S4{!s:'g!uY-e!uY?!u]:_!u]-|!u]~!u]M!uR6!uo%^O2S4!#EB'!#Ij'SQ!#:{$O!usUa!#P~5!uk~!ukP!u`6!u}%`O2S4~!s:'!#K~'SQ!#>%$!s$G!v%4f3!u|~!u|q!uq6!v6%!#Ne%S5!#K6'!#NK'SQ!#AD$!s$K!yA6b!v?~!v?~!v?$!v06PQ2:f4O2S5!#N8'!#Q+'SQ!#Dq$!s$O!vP6f!vP~!vP~!vP:!vF6!z5%bO2S5!#Ip'!#S{'SQ!#H]$!s$S!vg6!#L%$gQ1hf7O!$#M$53!v{~!v{~!v{L!vp6!w5%fO2S5!#UA'!#WD'SQ!#Ls$!s$W!w9?j!w9,5!w9~!w9~!w9^!w-6!wK%iO2S5!#YG&!#Z~+SQ!#QG$!s$[!wO?l!wO,7!wO~!wO~!wOp!wD6!wa%kO2S5!#YO&!#^v+SQ!#V1$!s$_!we6o!wQ~!wQ~!wQ~!s8$!wF5!wc%mO2S59!sC'!#bp'!#nq&!#b<'!s8,!#a~&!#ad'!#aN'!#`a'!#`s4!#`]'!#_p'!#`&4!#_l'3SQ!#\_D!s$c!#EG46!yP~!yP~!yP~!yP9!yE5!#b1+:!s84!#hE'!yW+!yEs4W!yE&S5:!xL'S5;O3!s$u!yK55!yK~!yK~!yK~!yKpPQ2:f7O2S5!#3}'!#nD'!yg+C!s8,!xe~!xe04!xe~!xe~!xe~!xeo!x[6!xw$6O2S5!#9m'!xe'!s8,!#s:'!y1+I!s8,!~{,!s$w!y952!y9~!y9~!y9~!y9~!xu0!y/>!y]$5O2S5>!sB'!y9'!s8,K!tD4!#xF'SQ!#uh$!s$~!s$$!ye51!ye~!ye~!ye~!ye~!yeJ!y[Z!zC$3O2S5!#AA'!#~Y'SQ!#|h$!s$~!s$+!y{-g00m[S5@Q1@!#|K,!$;3%Q!$F8$8O1O4S5A!sD4jQ4nO4S5!$>v2Q2lQ4pO4S5!$>t2Q2nQ4rO4S5D!s@4pQ4tO4S5!$?22Q2rQ4vO4S5F!s@4tQ4xO4S5G!s@4vQ4zO4S5H!s@4xQ4|O4S5I!s@4z!#kM%O4S5!$>y2Q2|f3O4S5K!s?'!#~]3!sQ+31Q5!sR$L!s@43Q55O4S5M!s@45Q57O4S5N!s}'!$#83!sR,9f6O4S5O!s?4;f!t+$P!s?4=!s?%Q!s?4?f4O4S5R!s?4A!s?%S!tT'!x943Df2O4S5T!s?4Ff!va$UQ!$$7[5VO2!$/O/1O2S5WO2S5Xg00n5S5Yf1O1O6Q4SQ5Yf2!s2$3qQ5Yf4!s>%FQ5Yf5!s2%@Q5Yf6!s2%7Q5YQ1oO1S5ZO6!t4/Q57O2O2S5[Q5YQ57O1S5\!sI3!$3L$5]!sI$5O1S5^!sI33!sI%_!sI$!uE$`O6Q3y!tG$fO1S5aO6Q3u!s6$bO1S5bO6Q4NQ5Yf3!ts$!su/!zR&!sy$c!sY$!s7%1S5d!sQ24|!sM%eQ5YQ4|O1S5f!sI3z!sI%g!sI$zO1S5h!sI3x!sI%i!sI$xO1S5j!sI3v!sI%k!sI$vO1S5l!sI3t!sI%m!sI$tO1S5n!sI3r!sI%o!sI$rO1S5p!sI3p!sI%q!sI$pO1S5r!sI3n!sI%s!sI$nO1S5t!va3O!va,!w<%O!va'vO6!#<L-g00ogS5wQ3QO1S5!#:1'wQ5uO1S5y!s7,3TO1S5z!sH-sO1S5{!sH-WO1S5|!sH-qO1S5}!sH-ZO1S5~!sH-oO1S60!sH-]O1S61!sH-mO1S62!sH-`O1S63!sH-kO1S64!sH-cO1S65!sH-iO1S66!sH-fO1S67!sH-gO1S68!sH-!sY$9!sH-eO1S6:!sH-lO1S6;!sH-!tE$<!sH-!uS$=!s7,4NO1S6>!sH-sO1S6?!s7-uO1S6@!s7-wO1S6A!s7-yO1S6B!s7-{O1S6C!tV-_O1S6D!sH-~O1S6E!sH-!w'$F!tg-2O1S6G!sH-[O1S6H!sH-5O1S6I!s7-7O1S6J!s7-9O1S6!#>M&!s@0;O1S6L!s7-@O1S6M!s7->O1S6N!s7-FO1S6O!s7-BO1S6P!t+'!s@/DO1S6Q!ue-qO1S6R!sH-HO1S6!#MB&!s@0JO1S6T!u&7LO1S6U!s7-SO1S6V!s7-PO1S6W!s7,5XO1S6X!sH-UO!{/-3IO1S6!$Pl&!s/+5wQ3K!sN/1!yL$Z!sN'ZQ!$?[%6!#H_~!#H_'!s$/Q5VO3e!#35&AQ1BQ1!$|{$!yb%!$l+'!$jH1!$|3+Q!${~&!$Uw'!s3$4n!s/'p!s/'r!s/'t!s/'v!s/'x!s/'z!s/'|!s{'a!s{,f3!s;'!$yi'!$y2&5!sA'5!$w?&5!$wh%Q!$x&4!$wr9!${F&!${N+!sW'1Q!$wuY6\!$iX/!$wK/Q!$wF&!sK2!$w91y!sF3!$vo1|!sF3!$vZ1~!sF2!$v5123!sF34!sF15!sF3!$u[028!sF3!$uF02:!sF3!$u102<!sF3!$ty02>!sF3!$ti02@!sF3!$tT02B!sF3!$t?02D!sF3!$t/02F!sF3!$sw02H!sF3!|812K!sF3!$sJ02M!sF3!$s502O!sF3!$r}02Q!sF3!$rm02S!sF3!$rU02V!sF3!$r=02Y!sF3!$r,02[!sF3!$qu&4!tW'!$qY12_!sX,!$qQ~!$qQ4S6]!#5'%2cQ!$oh+Q2eQ!$ee%GQ2fQ!#O}'!#Ol'!#O['!#OJ'!#O9'!#O$'!#No'!#N^'!#NM'!#N8'!#N$=!#Mo'!#M^'!#MM=!#M='!#M,'!#Lu'!#Le'!#LU4!#LE'5UQ!$i+XS6^!vH&3MQ!$gN+e!#zO&O!$=H?!$f{+!#<b&!$fJ+!#<A&!$eq+!#Z{&!$e@+!#Z{&!$dg+!$E5'!$d6'!$Bl'!$c]'!$@5'!$c+'!$=H'!$bS'!$:J'!$av'!$71'!$aC'!$3_'!$`g'!$/b'!$`3'!$'O'!#G6&!#Z{'!$_%'!#Z{'!$^P'!#Z{+!#[G'!$]^3!#zH~!#zH%!t:,!#C;&!$Zb'!#Zq'4TQ!$Xf$S6!$W{$6!$6DCS6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6!$X?$6k!s,%l!s,%m!s,%n!s,%o!t9%!$X[~!$X[~!$X[Z!}7&!s$S1S6p!$,@1!$X1=!#eh43SQ!w8-!sr5!$WnN!#f\43SQ!xE%!t0>!$WW`!#gf43SQ!yh%!tFB!$W@r!#i-43SQ6!#\O7!t\6!$W%~!$W%$!$Tv5SQ6k!tn7!tr:!$Vj~!$Vj:!$V_76j!u+;!u0:!$VS~!$VSL!$VH76i!uB?!uF:!$V<~!$V<^!$V176h!uXCO!u\8!$V1~!$V1u!$U~76g!upE!s$%!uv4f!$K>~!$K>~!$K>83SQ6f!u}E!s$,!y#6!$Uo~!$Uo~!$Uo8!$Ue76!$b7C!s$3!vF6!$Ue~!$Ue~!$UeJ!$UZ76!$bxG!s$3!v\5!$UF~!$UF~!$UF]!$U;76!$ciK!s$3!vr6!$?4~!$?4~!$?4~!w+%!$d[O!s$3!w06!$T`~!$T`~!$T`~!$P57SQ6!$eQS!s$3!#6z5!$TU~!$TU~!$TU~!$TU6!$TJ~!$TJY6!$glW!s$O!#Ck4!$TJ~!$TJ~!$TJ~!$TJ~!$TJm!yE%S6!#sS'S6rO3!s$u!yK5!$TJ~!$TJ~!$TJ~!$TJl!$T@I!x[~!x[0!$T@~!$T@~!$T@~!$T@~!$T6[6!$#<V!s$L!y/5!$T6~!$T6~!$T6~!$T6~!$T6F!$T+[6!$|A[!s$O!y[5!$T+~!$T+~!$T+~!$T+~!$T+|!$Sz8Y!y'E!s$i!yq/!$Su1!$&a~!$&a~!$&aO!#we[sO2Q5XQ!$OV_ZO6Q5[Q5\O6Q5]Q5^O6Q5_Q!$NU'!$NM&!$NE25cQ5dO6Q5eQ5fO6Q5gQ5hO6Q5iQ5jO6Q5kQ5lO6Q5mQ5nO6Q5oQ5pO6Q5qQ5rO6Q5sQ5tO6Q5uQ!$K/2Q!$Jz+!~M'!$Jj+!$Jb'!}9+!$JR'!~D'!$JB'!$J:'!$J2'!$J&'!$Iz'!$Ir'!$Ij'!$Ib'!$IZ'!$IR'!$IJ'!$IB'!$I:'!$I2'!$I&'!$Hz'!$Hr'!$Hj'!$Hb'!$HZ'!$HR'!$HJ'!$HB'!$H:'!$H2'!$H&'!$E\'!$Gr4!$Gj'!$Gb'!$GZ'!$G8'!$GJ4!$GB'!$Fx'!$G24!$G&4!$Fz'!$Fr'!$Fj'6XQ!$Ec~!$Ec0Q6s!$E[A!$7_'!$9$%!$7d7!$4K+H!$4K-n0112201020101pB2122!t:+g011Fg013=f7f6f5f4f3f2f0O7Q!&Ew$Q5WO3O1g014o!sI01f0O8O3ei233xfnpB0123i243rnd!s3$4i252hw!s2$5i263gi!s?%6i273u!s3&7i285entry!s5$8i292ph!s2$9i2:2la!s2$:o").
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
Hypothesis ME : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry sp0 inp mbase rdraw tid regs mem.
Hypothesis HCAN : CAN = DrawDefs.canary_w rdraw.   (* [comment removed for export] *)
Hypothesis HSEC : SECRET = bv_unsigned (DrawDefs.secret_w rdraw).   (* [comment removed for export] *)
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
Hypothesis Hve : valid_envp ev.
Hypothesis Hal : bv_unsigned sp0 mod 16 = 0.
(* a worker port727 (): the launch facts RefLayout's 727 layout reads (me_rauxv only uses them). *)
Variable brk : word.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
Local Notation ENTW := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress3_fuzzer_ubsan.M.init_pc)) (only parsing).
(* [comment removed for export] *)
Variable M : word -> option byte.
Hypothesis AG : forall a : word, bv_unsigned a < 0x95000 -> M a = mem a.
Hypothesis AGv : forall a : word, bv_unsigned a < bv_unsigned sp0 - 8388608 -> M a = mem a.   (* a worker (A1) route (A): below the 8 MiB stack area, where the vDSO pair lies *)
Hypothesis AGhi : forall a : word, bv_unsigned sp0 <= bv_unsigned a -> M a = mem a.   (* [comment removed for export] *)
Hypothesis GR : OS.mem_grows mem M.                                                  (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma D_main_none : forall a : word,
  bv_unsigned a < 0x241b0 \/ 0x945f8 <= bv_unsigned a -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main sp0 inp rdraw tid a = None.
Proof.
  intros a Ha. unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_fd, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_ssp, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tls, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsB, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsA, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_libc.
  repeat (rewrite MemSplit.wbytes_outside;
          [ | rewrite ?CatExec.length_N_to_le_bytes; cbn [length]; rewrite unsigned_lit by lia; lia
            | rewrite ?CatExec.length_N_to_le_bytes; cbn [length]; rewrite unsigned_lit by lia; lia ]).
  reflexivity.
Qed.

(* [comment removed for export] *)
Lemma D_main_none_gen : forall a : word,
  Forall (fun c : Z * nat => bv_unsigned a < fst c \/ fst c + Z.of_nat (snd c) <= bv_unsigned a) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_cells ->
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main sp0 inp rdraw tid a = None.
Proof.
  intros a HF. unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_cells in HF.
  repeat (apply Forall_cons_iff in HF; destruct HF as [?C HF]). clear HF.
  cbn [fst snd Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_fd, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_ssp, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tls, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsB, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsA, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_libc.
  repeat (rewrite MemSplit.wbytes_outside;
          [ | rewrite ?CatExec.length_N_to_le_bytes; cbn [length]; rewrite unsigned_lit by lia; lia
            | rewrite ?CatExec.length_N_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; rewrite unsigned_lit by lia; lia ]).
  reflexivity.
Qed.

(* [comment removed for export] *)
Lemma me_below : forall a : word, bv_unsigned a < 0x95000 -> M a = OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main sp0 inp rdraw tid a.
Proof.
  intros a Ha. rewrite AG by exact Ha. apply (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry_mem_data sp0 inp mbase rdraw tid regs mem ME).
  rewrite CatExec.stack_max_size_val. lia.
Qed.

Lemma me_none_gen : forall a : Z, 0 <= a < 0x95000 ->
  Forall (fun c : Z * nat => a < fst c \/ fst c + Z.of_nat (snd c) <= a) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_cells ->
  M (Z_to_bv 64 a) = None.
Proof.
  intros a Ha HF. rewrite me_below by (rewrite unsigned_lit by lia; lia). apply D_main_none_gen.
  rewrite unsigned_lit by lia. exact HF.
Qed.

Lemma me_statics_none : forall a : word, 0x945f8 <= bv_unsigned a < 0x949a0 -> M a = None.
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
  destruct (Z_lt_le_dec (bv_unsigned a) 0x95000) as [L|L].
  - destruct (Z_lt_le_dec (bv_unsigned a) 0x10000) as [L0|L0].
    + exfalso. rewrite me_below in Hab by lia. rewrite D_main_none in Hab by lia. discriminate.
    + rewrite U8HBase.run_ro_addr_img by lia. rewrite p_ro_addr.
      destruct (Z.leb_spec0 0x10000 (bv_unsigned a)) as [H1|H1]; [|reflexivity].
      destruct (Z.ltb_spec0 (bv_unsigned a) 0x22000) as [H2|H2]; [|reflexivity].
      exfalso. rewrite me_below in Hab by lia. rewrite D_main_none in Hab by lia. discriminate.
  - destruct (Z_lt_le_dec (bv_unsigned a) (bv_unsigned sp0 - 8388608)) as [L1|L1].
    + exfalso. rewrite AGv in Hab by lia.
      rewrite (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry_mem_data sp0 inp mbase rdraw tid regs mem ME) in Hab
        by (rewrite CatExec.stack_max_size_val; lia).
      rewrite D_main_none in Hab by lia. discriminate.
    + apply PImgRun.run_ref_ro_addr_false; [lia|]. right; right.
      pose proof (VT rc_sp rc_mb) as V. change (bv_unsigned (@rc_sp RC_a1_1)) with (bv_unsigned sp0) in V. lia.
Qed.

(* [comment removed for export] *)
Lemma me_rdn : forall (a : Z) (n : nat), 0 <= a -> a + Z.of_nat n <= 0x95000 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main sp0 inp rdraw tid) (wa a) n.
Proof.
  intros a n Ha Hn.
  rewrite <- (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry_rdn_data sp0 inp mbase rdraw tid regs mem ME)
    by (rewrite CatExec.stack_max_size_val; unfold wa; rewrite unsigned_lit by lia; lia).
  apply OP.rdn_ext; [unfold wa; rewrite unsigned_lit by lia; lia|].
  intros x Hx. unfold wa in Hx. rewrite unsigned_lit in Hx by lia. apply AG. lia.
Qed.

(* [comment removed for export] *)
Ltac dm_unfold := unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_fd, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_ssp, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tls, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsB, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_tlsA, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_libc.
Let D := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.D_main sp0 inp rdraw tid.

Lemma len_av' : 1 <= Z.of_nat (length av) <= 1024.
Proof. destruct Hva as [[H1 H2] _]. lia. Qed.

Lemma D_hit_cdt : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x94588) 1 = Some [Z_to_bv 8 1].
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply (SeqExec.rdn_wbytes_hit (run_segments psegs rc_inp rc_sp rc_mb) [Z_to_bv 8 1]). cbn [length]. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_auxv : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x94590) 8 = Some (word_to_le_bytes 8 (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_tls_size : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x945a0) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0xe0)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

Lemma D_hit_tls_align : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 0x945a8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 8)).
Proof.
  pose proof (bv_unsigned_in_range 64 tid). pose proof len_av'. subst D. dm_unfold. StartupTac.peel.
  apply SeqExec.rdn_wbytes_hit8. rewrite unsigned_lit by lia. lia.
Qed.

(* [comment removed for export] *)
Ltac bytes_eq :=
  vm_compute; apply f_equal; repeat (apply (f_equal2 cons); [apply bv_eq; reflexivity|]); reflexivity.

Lemma me_hit : forall a n bs, 0 <= a -> a + Z.of_nat n <= 0x95000 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) D (Z_to_bv 64 a) n = Some bs -> OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = Some bs.
Proof. intros a n bs Ha Hn H. rewrite me_rdn by lia. exact H. Qed.

Lemma me_miss : forall a n bs, OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_missb a n = true ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (fun _ => None) (Z_to_bv 64 a) n = Some bs -> OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa a) n = Some bs.
Proof.
  intros a n bs Hb H.
  assert (Hr : 0 <= a /\ a + Z.of_nat n <= 0x95000).
  { unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_missb in Hb. apply andb_true_iff in Hb as [Hb H2]. apply andb_true_iff in Hb as [_ H1].
    apply Z.leb_le in H1. apply Z.leb_le in H2. lia. }
  rewrite me_rdn by lia. unfold wa. rewrite (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_miss sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb) a n Hb). exact H.
Qed.

(* [comment removed for export] *)
Lemma sok_rw2 {RCa1 : RunCtx}  : forall (m : word -> option byte) a (n : nat), 0x23000 <= a -> a + Z.of_nat n <= 0x95000 ->
  store_ok (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) n = true.
Proof. intros m a n Ha Hn. apply U8ExitBase.store_ok_data; unfold wa; rewrite unsigned_lit by lia; lia. Qed.

(* [comment removed for export] *)
Lemma wseg_rw1 {RCa1 : RunCtx}  : StreamSim.wseg_ok (run_segments psegs rc_inp rc_sp rc_mb) (Z_to_bv 64 0x22000) (Z.to_nat (0x23000 - 0x22000)) = true.
Proof. apply WsegFast.wseg_fast_sound. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma sok_rw1 {RCa1 : RunCtx}  : forall (m : word -> option byte) a (n : nat), 0x22000 <= a -> a + Z.of_nat n <= 0x23000 ->
  store_ok (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) n = true.
Proof.
  intros m a n Ha Hn.
  eapply (StoreOk.store_ok_window (run_segments psegs rc_inp rc_sp rc_mb) m (Z_to_bv 64 0x22000) (wa a) (Z.to_nat (0x23000 - 0x22000)) n 0x22000 0x23000);
    [ apply unsigned_lit; lia | reflexivity | lia | exact wseg_rw1
    | unfold wa; rewrite unsigned_lit by lia; lia | unfold wa; rewrite unsigned_lit by lia; lia ].
Qed.

(* [comment removed for export] *)
Lemma me_cell {RCa1 : RunCtx}  : forall A c, cell_wf c -> 0x22000 <= A -> A + Z.of_nat (csize c) <= 0x95000 ->
  (A + Z.of_nat (csize c) <= 0x23000 \/ 0x23000 <= A) ->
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

Lemma me_libc1 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x94588 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
Proof.
  change [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)]
    with ([C1 (Z_to_bv 8 1)] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)]).
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M _ _ _)). split.
  - cell_hit D_hit_cdt.
  - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
    apply rw_cells_of_rdn_gen; [cbn; tauto | | apply sok_rw2; cbn; lia | lia | cbn; lia].
    cbn [cells_size csize Nat.add]. apply me_miss; [vm_compute; reflexivity | bytes_eq].
Qed.

Lemma me_libc2 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x94590
  [C8 (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
Proof.
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x94590 [C8 (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp)] _)). split; [cell_hit D_hit_auxv|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x94598 [C8 (Z_to_bv 64 0)] _)). split; [cell_miss|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x945a0 [C8 (Z_to_bv 64 224)] _)). split; [cell_hit D_hit_tls_size|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x945a8 [C8 (Z_to_bv 64 8)] _)). split; [cell_hit D_hit_tls_align|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x945b0 [C8 (Z_to_bv 64 0)] _)). split; [cell_miss|].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add].
  apply (proj2 (rw_cells_app (run_segments psegs rc_inp rc_sp rc_mb) M 0x945b8 [C8 (Z_to_bv 64 4096)] _)). split.
  - cell_hit (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_pagesize sp0 inp rdraw tid Hva (run_segments psegs rc_inp rc_sp rc_mb)).
  - cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add]. cell_miss.
Qed.

Lemma me_got_ssp : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x22f88 [C8 (Z_to_bv 64 0x94568)].
Proof. cell_miss. Qed.

Lemma me_guard : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M 0x94568 [C8 CAN].
Proof. rewrite HCAN. cell_hit (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_guard_w sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb)). Qed.

(* [comment removed for export] *)
Theorem main_entry_RHEAP :
  RHEAP (ps_init (reservedZ psegs ++ RunHit.vdso_resvZ rc_inp rc_sp rc_mb) ATOP) [] M /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) M RAUXV_CELL [C8 (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp)].  (* a worker (B1) *)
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
Lemma me_tid : OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (Z_to_bv 64 0x74258) 4 = Some (word_to_le_bytes 4 tid).
Proof. apply (me_hit 0x74258 4); [lia | cbn; lia | exact (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.D_main_tid sp0 inp rdraw tid (run_segments psegs rc_inp rc_sp rc_mb))]. Qed.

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
  apply (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry_store_ok_win sp0 inp mbase rdraw tid regs mem ME (run_segments psegs rc_inp rc_sp rc_mb) (wa a) 1);
    unfold wa; rewrite unsigned_lit by lia; cbn; lia.
Qed.

(* [comment removed for export] *)
(* a worker port727 (): the image above sp0 is Linux's whole block (StackLayout.entry_stack_image over the
   launch); S8Startup's main_entry reads it through wrap_mem, ArgvEnv peels the wrapper. *)
Lemma me_rdn_above : forall (a : word) n, bv_unsigned sp0 <= bv_unsigned a -> bv_unsigned a + Z.of_nat n <= 2^64 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M a n
  = OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) (stack_to_mem sp0 (entry_stack_image inp mbase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH
                    (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress3_fuzzer_ubsan.M.init_pc)) sp0 rdraw)) a n.
Proof.
  intros a n Ha Hn.
  rewrite <- (ArgvEnv.rdn_wmem_stack (run_segments psegs rc_inp rc_sp rc_mb) inp mbase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH
                (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress3_fuzzer_ubsan.M.init_pc)) sp0 rdraw a n Ha Hn).
  unfold ArgvEnv.wmem.
  rewrite <- (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.main_entry_rdn_above sp0 inp mbase rdraw tid regs mem ME (run_segments psegs rc_inp rc_sp rc_mb) a n Ha Hn).
  apply OP.rdn_ext; [exact Hn|]. intros x Hx. apply AGhi. lia.
Qed.

(* a worker port727 (): the auxv mallocng's __malloc_init scans is Linux's whole vector, StackLayout.auxv_entries
   (27 pairs, 29 under CONFIG_RSEQ: the keys rauxv_list states, PlainS8/RMallocTree as carried from row 27's port).
   Its values are the launch's, read off RefLayout's 727 layout through me_rdn_above; the VALUES list [VS] is the
   flush port's (Plain/RDriver_kit rauxv_ok_init), in auxv_entries' order. The launch facts (Hvl / Hlau / brk) enter
   here only. *)
Lemma me_rauxv : rauxv_ok M (bv_unsigned sp0).
Proof.
  pose proof len_av' as LA. destruct Hve as [LE _].
  pose proof (RefLayout.rnd_facts (run_segments psegs rc_inp rc_sp rc_mb) Sv48 inp mbase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW sp0 brk rdraw Hvl Hlau
                ltac:(unfold sp_window_lo; lia) ltac:(unfold sp_window_hi; lia) Hal) as (R1 & R2 & R3 & R4 & R5).
  pose proof (RefLayout.lay_bsb_len Sv48 inp mbase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW sp0 brk rdraw Hvl Hlau) as BL.
  set (rnd := at_random_ptr sp0 (kb_rseq (in_kernel inp)) av ev) in *.
  set (xfn := at_execfn_ptr (ed_top rdraw) (in_execfn inp)).
  pose proof (u64s_rauxv_list (launch_auxv inp sp0 mbase) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW uid (in_gid inp) hw rnd xfn) as EQL.
  pose proof (rauxv_list_len (auxv_vals (launch_auxv inp sp0 mbase) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW uid (in_gid inp) hw xfn)
                (la_rseq (launch_auxv inp sp0 mbase)) (bv_unsigned rnd)) as LR.
  change (la_rseq (launch_auxv inp sp0 mbase)) with (kb_rseq (in_kernel inp)) in EQL, LR.
  assert (CN : (auxv_count (kb_rseq (in_kernel inp)) <= 29)%nat)
    by (unfold auxv_count; destruct (kb_rseq (in_kernel inp)); lia).
  assert (AU : bv_unsigned (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp) = bv_unsigned sp0 + 24 + 8 * Z.of_nat (length av) + 8 * Z.of_nat (length ev)).
  { unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w. apply unsigned_lit. lia. }
  exists (bv_unsigned (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp)), (auxv_vals (launch_auxv inp sp0 mbase) OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW uid (in_gid inp) hw xfn),
         (kb_rseq (in_kernel inp)), (bv_unsigned rnd).
  split; [|split; [|split]].
  - (* [comment removed for export] *)
    unfold MallocRep.wz. rewrite Z_to_bv_bv_unsigned. exact (proj2 main_entry_RHEAP).
  - (* [comment removed for export] *)
    apply (bytes_at_of_rdn (auxv_size (kb_rseq (in_kernel inp)))); [ | lia | unfold auxv_size; lia].
    unfold wa. rewrite Z_to_bv_bv_unsigned.
    match goal with |- rdn ?s ?m ?a ?n = ?res => change (OP.rdn s m a n = res) end.
    rewrite me_rdn_above by (unfold auxv_size; lia).
    replace (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w sp0 inp) with (sp0 + nat_to_word (RefLayout.auxv_off av ev))%bv.
    2:{ unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs.auxv_w, RefLayout.auxv_off. rewrite StepTac.word_add_nat. f_equal. lia. }
    rewrite (RefLayout.read_auxv_all (run_segments psegs rc_inp rc_sp rc_mb) Sv48 inp mbase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts.RPH ENTW sp0 brk rdraw Hvl Hlau
               ltac:(unfold sp_window_hi; lia)).
    f_equal. symmetry. exact EQL.
  - (* [comment removed for export] *)
    apply (bytes_at_of_rdn 8); [ | lia | lia].
    change (OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (wa (bv_unsigned rnd + 8)) 8 = Some (le8 (wz SECRET))).
    unfold wa. rewrite me_rdn_above by (rewrite unsigned_lit by lia; lia).
    rewrite (R5 8%nat 8%nat ltac:(lia)). f_equal.
    unfold le8, MallocRep.wz, wz. rewrite HSEC, Z_to_bv_bv_unsigned, DrawDefs.w8_secret. reflexivity.
  - pose proof (bv_unsigned_in_range 64 rnd).
    unfold bv_modulus in *. rewrite LR. repeat split; try lia.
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
