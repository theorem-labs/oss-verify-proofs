(* reloc-zl14c 0b2c5212b66bbab25e21872415c7bb11 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Startup Exit F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface RDriver_kit RDriver_ctx.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_main_A () := KReplay.lz_vm "#$:AI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!uH:5!u8$7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC:!t-s4UnpW5Plain4PImg5psegs!t6~in;RDriver_ctx2LOC56Stdlib6ZArith6BinInt1Z3addC!ye@;bv_unsigned!yl>Z03!w_y3Mem7mem_inv!y3<4list!y1{4Step8rw_cellsK!tRA2I!z]yCells4cell00K!t1~!t1%5!u\<3nat!~z/!sE71!to~!to&1!wMB1!#3+~5munch!zK=prod00I!|;?0K!sdA1!}h=sub!}>@2!uq~e5wmono!|vzExec3evt!t,y6MState2MS!#98~3mkR!#6O@7Z_to_bv!#8N~n:RM!sE$Rep4RATPK!#<EB!yLv6Common8PropExec7seg_rom!#;?~!#;?/8sp_facts!}a25Logic3and00!|v<2le!s]82eq!s\>6modulo!}W@!#4Jy8RunConst4ATOP!{J~e:munch_refl!t5~e:wmono!t5~8StepFast;sf_evt_stepK!#H'C1!~>AD!~>&_obligation_1K!#GN?5Instr5instr08!sRHaluop0!s~B!#HN&4tree02!sSO1!#38C!sH3!|,,1C!#LVX:fetch_word!#<K<bool!#<,>!sF$2!tPZ8is_ecallI!wvM0!#LrADecodeC:d!s-$_any!{4~Fast8sf_congTK!u{Y>!#P}&result!x==!uW%3Sem5alu64!#OsH4sextC!yR78eq_trans!#:&~!#:&$8alu_addi!#JQ}D!#MM&_!~p'add!uo87f_equal!sC86eq_sym!#9i;9add_assoc!#73~9stk_carveC4!tW&9micromega9SatDivModCZ_mod_nonneg!s,&I!sW5:ZM!s1';!uE%!t}$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#4P=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!#8bA1!sxA=!sx0C!z$<4find!#D-<of_nat!#Dh9x!y,8!w%61!#5v;ind_r!#?4M7!sRHmsize04!#;|Y<write_to_mem!#[L|2wa!t'}3le8!#=-~ast@sf_install_store!#Dv@6!#9#&!wZI6BvBase=Z_to_le_bytesI!#=PC4core00K!sOJ1!vB~!vB'!v:$8_direc!#>g,5Lists7ListDef6firstn!sE;5skipn!#=s}A!#aF&_cb_split!#8_;3na!#bz{!vW+=sf_addr_ztobv!#Aw~!#Aw$9b_addsext!uO~Fast6!uO$!z6~!z6$7sf!#R-~Cells;!y@'_ok!t6~s8!t6'!{e~>!{e+bound!uE~s:!t6%size!#dC<pow!#I@~!#n>%!#4I$_cbytes!#R]74Tru!#5|{!#4#1!t[%!yb~lls5c!w>$!t0~7cell_at!t2~s6!wx%!{v~!{v,writ!vO~ls8!vO$up!}'z3TacA!yq%lb_of!~?&!#[T;length!tZ~!tZ%u!tZ-!t:|5dfact!t-}?!#3F%tx_introK!t8|4ib!#Ps$!#4R53and!$&G3!#4m-0!w$~ib!#4`{3Tac9!w$+!t2}6wds_okI!vC}wdesc!#}~z!t0-1!vC}>!#m:$!#P$$w!#>_zFrame;!#m>$!#6w}3Tac;stk!uE&!#5Du!#H,26v!#b|$!#NUC2w0!#PU@9bv_!#be$!v:y!#|E%6w0_lit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma stderr_file0_wfile : forall m, stderr_file0 m -> stderr_wfile m.
Proof.
  intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80). split; [exact H|]. vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
Section A.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (TID : Z).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis HT : 0 < TID < 4194304.
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 0x10800).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).

  (* [comment removed for export] *)
  Definition BASE (mm : mem) : Prop :=
    stk psegs mm LO' (usp0 + -128) /\ mem_inv psegs mm /\ RSTAT TID mm /\ rauxv_ok mm usp0 /\ bytes_at psegs mm usp0 IMGB
    /\ stderr_file0 mm /\ stdout_file mm stdout_init /\ trun_cells0 mm.

  Lemma IMGB_len : usp0 + Z.of_nat (length IMGB) <= 2^64.
  Proof.
    pose proof VARGV as VA0. pose proof VENVP as VE0. clear VA0 VE0.
    destruct VSP as (_ & _ & _ & ROK). destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma IMGB_top : usp0 + Z.of_nat (length IMGB) <= 2^47.
  Proof.
    destruct VSP as (_ & _ & _ & ROK). destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma BASE_heap_pres : forall LB m m', BASE m -> rheap_pres LB (usp0 + -128) m m' ->
    mem_inv psegs m' -> stk psegs m' LO' (usp0 + -128) -> rauxv_ok m' usp0 -> BASE m'.
  Proof.
    intros LB m m' (ST & MI & RS & AUX & IMG & SE & SO & TR) HP MI' ST' AUX'.
    split; [exact ST'|]. split; [exact MI'|]. split; [eapply RSTAT_heap_pres; [exact HP| exact RS]|]. split; [exact AUX'|].
    split; [eapply rheap_pres_bytes_at; [exact HP| exact IMG| left; lia]|].
    split; [eapply stderr_file0_heap_pres; [exact HP| exact SE]|].
    split; [eapply stdout_file_heap_pres; [exact HP| exact SO]| eapply trun_cells0_heap_pres; [exact HP| exact TR]].
  Qed.

  (* [comment removed for export] *)
  Definition WOK (iv : Z * Z) : Prop :=
    (LO' <= fst iv /\ snd iv <= usp0 + -128) \/ (fst iv = RERRNO /\ snd iv = RERRNO + 4)
    \/ (snd iv <= ATOP /\ (snd iv <= 0x10000 \/ 0x94000 <= fst iv))
    \/ (PREAD_STAGE <= fst iv /\ snd iv <= PREAD_STAGE + 65536).

  Lemma WOK_outside : forall W a, Forall WOK W ->
    (usp0 + -128 <= a \/ (0x10000 <= a < 0x94000 /\ ~ (RERRNO <= a < RERRNO + 4) /\ ~ (PREAD_STAGE <= a < PREAD_STAGE + 65536))) -> outside W a.
  Proof.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in *.
    induction W as [|[lo1 hi1] W IH]; intros a HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOK, LO, RERRNO, PREAD_STAGE in H1. cbn [fst snd] in H1. unfold RERRNO, PREAD_STAGE in Ha. lia.
  Qed.

  Lemma BASE_munch : forall W m m', BASE m -> Forall WOK W -> munch W m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' LO' (usp0 + -128) -> BASE m'.
  Proof.
    intros W m m' (ST & MI & RS & AUX & IMG & SE & SO & TR) HW MU WM MI' ST'. pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof IMGB_len as IL. unfold LO in *.
    split; [exact ST'|]. split; [exact MI'|].
    split; [eapply RSTAT_munch; [exact MU| exact WM| intros a Ha; apply WOK_outside; [exact HW| unfold rstat_addr, RERRNO, PREAD_STAGE in *; lia]| exact RS]|].
    split.
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact HW]. intros [lo1 hi1] H. unfold WOK, RERRNO, RAUXV_CELL, RLIBC, LO, PREAD_STAGE in *. cbn [fst snd] in *. lia. }
    split.
    { eapply bytes_at_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact IMG|]. intros a Ha. cbn. apply WOK_outside; [exact HW| left; lia]. }
    split.
    { eapply stderr_file0_munch; [exact MU| exact WM| | exact SE]. intros a Ha. apply WOK_outside; [exact HW| unfold stderr_addr, RERRNO, PREAD_STAGE in *; lia]. }
    split.
    { eapply stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. apply WOK_outside; [exact HW| unfold stdout_addr, RERRNO, PREAD_STAGE in *; lia]. }
    eapply trun_cells0_munch; [exact MU| exact WM| | exact TR]. intros a Ha. apply WOK_outside; [exact HW|].
    unfold trun0_addr, atx_addr, PATX, PATX_N, PAEF_INCB, PINIT_FLAG, PGOT_FUZZ_INIT, PGOT_ZALLOC, RERRNO, PREAD_STAGE in *. lia.   (* [comment removed for export] *)
  Qed.

  Lemma RHEAP_munchW : forall s LB W m m', Forall WOK W -> munch W m m' -> wmono psegs m m' ->
    (forall iv, In iv W -> snd iv <= ATOP -> (snd iv <= 0x10000 \/ 0x94000 <= fst iv) ->
                exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
    RHEAP s LB m -> RHEAP s LB m'.
  Proof.
    intros s LB W m m' HW MU WM HB HP. pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in *.
    eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
    apply Forall_forall. intros [lo1 hi1] Hin. pose proof (proj1 (Forall_forall _ _) HW _ Hin) as H.
    unfold WOK, rclient_write_ok, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, LO, PREAD_STAGE in *. cbn [fst snd] in *.
    destruct H as [H|[H|[H|H]]]; [left; lia| right; left; lia| right; right| right; left; lia]. apply (HB (lo1, hi1)); [exact Hin| cbn; atop_facts; lia| cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma main_prologue : forall (Q : machine_state -> Prop) (ra s0 s1 a0 a1 a2 s2 s3 t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    stk psegs m LO' (usp0 + -48) -> mem_inv psegs m ->
    (forall (j8 : list byte) m', rw_cells psegs m' (usp0 + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
        stk psegs m' LO' (usp0 + -128) ->
        munch [(usp0 - 128, usp0 - 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
        evt psegs Q (MS (mkR ra (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 0x14900) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (usp0 + -48)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 0x148d4) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RF_main_A ()) [] "#,Fip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%sg003BQ!tk$3nS1<!tb$!tZ&=O1S1>Q1;O2Q11Q12Q!t^%?O1S1@!sc%4SS1A!sD'6!s^%BO1!ux%S1Cg0055S1Dg006US1Ef0g008=S1Fp,3sp0O1g009iS1Gg00:FS1HQ1:!sA&2S1Ig00;0S1J!vS1<!tr+KO1S1LO1S1MO1S1NO1S1OO2S1PO4g00;NS1QQ1Ef1O2g00=0S1RQ1BO1S1SQ!tl$=PS1TQ1Ef0Q1GQ1IQ!t:&!w;$UO1S1VO2S1Wg00?4S1Xg00?TS1Yg00A7S1Zg00BZS1[Q!s%7g00C9O1!s$1S1\f1O2Q1XQ!sm$CXS1]f?O1!s8%Q1]f@!s3/A!s3/B!s3/K!s3/L!s3/P!s3/Q!s3/R!w8$E;S1^Q1YO1O3!s$64Q1D!vT$Q!wn,Q1W!vq$E[S1_Q!v#$G=S1`g00G]S1aQ1aO2S1bg00H;S1cQ!s9$g00H[S1dQ!x9$I8S1eQ1UO1O2S1fQ!s>$Q1eQ!x#%gO2S1hO4Q1^Q1bO1O3S1if6f2O3g00IVS1jQ1Ef7f3O3Q!xF%4!xF$K8S1kQ1EfXg00LWS1lg00N7S1mfWg00OWS1nQ1:Q1WO2S1oQ!s4&eQ!}D4!s%4<Q17!x03!s$-2S1p!su%g00P=O2S1qfOfNfM!t31!zm&rO2S1sfUfTfSfRfLfKfJfIfHfQfPfGfFfEfDfCfBfAf@f?f>f=f<OOf;!u$F<!s/4!}v$tO1S1uO1S1v!tQ%w!u>;xf:g00QjS1yQ1;O1S1zf5g00RLS1{Q1EO1O7O3!~8%!s+;i202m'pB1120i212j8!s2$1g00T6p,2rcp,2rl!yj%p,4argvp,4envpp,3VSPO6g00UhS1|Q1|g00VCS1}!wpI!s%_<!s%O!x:&~O1S20O1S2!vo7!s$fQ1IO2Q1}!|2'3!s%~!s%?U!t]%S22O1!s$n2O2!xR&_S23!#32$W9!uc'7O1S24O2S25g00WYS26O3Q1|Q1}g00X7!yc$O!#4O-!su$Q!sp$Q1G!#4h/e!{|-!s%5<!s54<!s;'!s/%=O1S2!t_$8O1S29!uSF1S2:O2Q1IO3Q!{#T!tJ+5O1S2;O1S2<!t>C!v#0!s$'g00Y[Q1if4O2Q1_!s0$f4O3g00[BQ1Ef5O2Q!#6S$5f5!s>$\iS2=Q1EfUQ1mfT!#4#&PO2S2>Q1pQ1q!#4e%SfRfQfPfOfIfH!#4k%NfM!#4o4f;f:f9OOf8!#4u3<!s+1!s/%w!v^%?O1S2@!s2%A!ua-2S2Bf7Q1zf6Q!#4G%g00^TS2CQ1?!x['!#5e43!xs=!s>>!sA$!~@3S2D!s3/EO!sF4F!s95Gg00_7S2HQ1?Q2GO2O3S2Ig00_jS2Jg00`VS2KQ2CQ1>Q1rQ2H!s/$eQ!ss$2O3!sA7E!sA-2Q1LO1S2L!s@$DO1S2MQ2HQ2LQ2M!t=%NO4S2O!vB$!yr$PQ1lg00aBS2QQ1;Q!s+@g00ao!#8i$2Rg00b\S2SQ1;f9O2Q2RO4Q!s5%GO2S2T!s8/JO2S2U!sr'R!s<&A!s]&S2V!sP'Q1pO2S2W!tK1!sW'MO2S2X!sZ&Y!s;&!zX$Z!sQ3=!t&+[O4!tV+TO2S2\!uV7!s^'E!s^+]!s8&RO2S2^!sN3?!sN+_!t++LO2S2`!s~9C!sV+a!s8&IO2S2b!sN3;!sN+cO4S2d!u3$1z!w_=!s_'F!s_+e!s8&SO2S2f!sN3@!sN+gO4S2h!w>'qO2S2i!t&9D!sZ+j!s8&OO2S2k!sN3<!sN+l!w;,Q1oO2S2m!u3?NO2S2n!sb&o!s;&QO2S2p!sQ3>!t2+qO4S2r!s=&KO2S2s!t+9B!sY+t!s8&HO2S2u!sN3:!sN+vO4!s$%!#4a5!~u$2AO1S2!#B%+2S2x!#4B1O7g00c>S2yQ1AQ1@O1S2z!t8$@Q2!xk${O2Q23Q2zg00cXS2|Q1EQ2!t|${O3dQ2yg00dZS2}g00e:S2~O2S30!sZ$!s9$ZS31Q2IO1Q2~!sW%!t9$`g00fZS32!#Ha$33O1S3!wT$33Q1cQ!s?$Q2OQ2PO4O2S35!tW%34g00gFS36!s{%35O3dg00h7S37Q!#P=&i_S38Q10Q1l!zT=!s+%vQ2u!~e&sQ2tO4Q2WQ2r!|?+UO2S39!sT'hQ2X!s2'jQ2UQ2lO4S3:!{iG!#3t$S3;Q2\Q2VO4S3<Q!{5,]Q2ZQ!~h00O2S3=!st:k!st&>Q2^Q2_O4S3?Q2`Q!}E%O4f9Q2xf8Q1zf7!x],O2i221tpB0122g00jgS3@Q2KQ2>g00kOS3AQ2LQ1:Q2NO3O3S3BQ1og00l:S3CQ1;Q3B!z+'GQ1PQ!#RT+uO1S3DO1S3EO1S3FO2S3GO2S3HQ1oQ!sc6H!t5$>O2Q3FO2O2Q3Hg00lXS3IQ2>Q2L!tR$g00nCS3JQ1P!sN%6g0103S3KQ1aQ1!#K<%O1S3LQ3G!#R~&GQ1O!s}&S3Mg010PS3NQ1aQ3MQ3Gg010lS3O!sR$!sO$3O4O6O6O5g011OQ1Ef6!#O`%2:O2S3P!uc$[!s%~!s%~!s%D\!#>H33Q!s95R!s95S!s95T!s95U!s95V!s95W!s95X!s95Yf5g0135!wa$!~x$ZQ1}Q26!#KP'26!s?$!s1'5O2!#Od-S3[!yO$^g013fS3\O1Q1RQ3\O1g014RQ1af1O2S3]g0150S3^Q1a!sB$5NS3_g0162S3`!s;'6]S3ag017<S3bQ3bg017\S3cg018<S3dQ1ag018gS3e!s1%9J!tM$!u0$fg019mS3gQ1a!y~$O3g01:PQ!sS';7S3h!zt$fQ!sL%1OO2O3!s3'eQ!|{%iO2O3S3jO4g01;ZS3kO7g01<:Q!tx&Q3cO2S3lg01<\f0f2Q2yQ2}g01=NS3mO2S3n!#7Z&1=nf0f!}G$mO3dg01>Z!to$6f1O3O4S3oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126!u0$}Q1df0!uk$!|v$Gf0!uR$Q3iO2S3p!w{$126f0Q1IO1S3qi277__arith!s|$7i287__sat12!s7$8O7Q1|!#[\%6Q3P!t#$Pg01?9S3rQ3YO1S3sO2S3t!vG$?YS3uQ1S!s%$TQ1Ef7Q3t!#\u&ZQ3Yf0O2Q!#\s'S3vO4i294junk!uB$9!#P/%!tC&7Q3PQ3tO4Q!s~28Q3tQ3vO4!s\'Q!#[Q$W!#:?EcQ2b!#:?%`Q2a!#:?$3?!#8t'VO2S3w!sT&3<Q2n!#9H,s!#9H%!#:<D!#;K$S3xQ39!#;N%!#:9'eQ2pQ2q!#:9$!#A[:Z!sg&yQ2fQ2gO4Q2XQ!#;`$O4f:Q2xf9Q1zf8!#:+,3f0!vY&9!vY;;!vY4!sG2<!sG1!vx&[!vxF_Q!#Hw%Q2ZQ3;!#>9%!uM2f!uM&zQ3w!wE$!w?+ZO2S3{!v+:s!s]&|!sS&XO2S3}Q2]O4Q!#Hx+!sU+!xP%S3~Q2kQ2V!wyI`!s[%40!t2&YO2S41Q2e!x'0!sU+U!sU&2!xP'!x<?\!v7&!t#$WO2S43Q2jO4Q!#Fl'3x!z%$g!#E]'>Q2xf=Q1zf<!xQ3!wr'>!wr'Q3ZQ!#7/&Q!#7&-Q3]Q!#6q%Q3_!#4m+aQ3b!s%$cQ3dQ1aQ!#5n2V!#6<%@3Q3jO4Q3kO7Q3lQ3o!#4S$!#4G$!#4>$!#46+!#Z$&f0!sh$Q3pO3!#4#$Q3q!#3m$!#3b$!sP'W!#3[$!#4U$44!tA%ZS45Q1aQ44!sJ$!ua$Af0!#3P/3!#3P-O4i2:1z!tV$:f1Q1Wf0O6!s`&@!t4$!sa-2!sa1Q!t;0!|L$BQ3Pf0!{i&:f7Q1Wf1O6!sD&AQ3PQ1WO4Q!#Y+$a!yl=!s+%]!{]'!{Z$Y!|#841!ye&6!y;&\O2S47Q3~!|1-`O2S48!yy:p!sg&9!sS&^O2S4:Q3|O4Q3}!y|'>Q39!}S$S4;!{{G^!zw/_O2S4<Q40O4S4=!{{,3y!sG&[O2S4>Q3x!{t@3{!ty&?!s]&]O2S4@Q42O4S4AQ43!sR'o!|H$e!{z'S4BfDQ2xfCQ1zfB!{}'Q!#[L8!#`u73!#[p?8O1S4C!#AV,4D!#Ai2!s$3S4EQ!#Z~$4EO2O3S4Fg01A8S4Gg01AdS4H!#Zc5!s~$!#Z~,eQ14O1!sF-C!sF,!#Z{$!ts%!#aK$S4IO1S4J!#[0%4J!tG%KO4S4LQ2PQ1lQ!vI$!#_b4!#Qw/4M!vh$g01BPS4NfBg01CTS4OQ1GQ1WQ3rQ3XO1S4PO2S4QO1S4Rg01E1S4Sf`O1O3S4T!#4K+S4UQ2yQ!#RQ'4FO2S4V!#RQ&Q!#RL%xO2Q4VO3dQ!#R7&Q31Q4F!#R2-!#Qr4!uO$O4O2S4W!#Qr&Q36!s^%4W!#B8$FOS4XQ1E!tb'!uH$H?S4Y!u~$oQ!#NN'4KO3O3S4ZQ1\g01HdS4[Q1\!#M]$f`O2O2Q4TQ1CQ38Q1`g01IaS4\Q1CO2S4]Q1cQ!s4$g01JJS4^!|S=!s+%e!#8R'43Q2o!~b%4A!|i+aO2S4_!sT&4=!~n$!|j'3w!|`&!}e;3zQ48!#3`%!}J'49Q!#3E,!}@:4>!}@&`Q!#31,!~x%O4fEQ!vW%2x!y`&2!xw$aO3fDQ1zO5f0O4O2i2;1xpB012;!vL$0Q4UO2S4bg01K3S4c!#6R$!#7,/Xg01LcS4dQ1BQ3Xf4O3!#{f&Q1ZQ1\Q!sA%!wd$MBS4e!sO-3O2S4f!#7k,3S4gQ3XQ4fQ4Zf`g01M`S4h!tF6Y!#j6$!#EZ'4iQ!sa%1\f1Q3nQ2yQ1R!sD$Q4gO2S4jO:!#Y\&YO1!wu$YQ4f!y8$2yg01OMS4kQ1\O2S4lg01OlS4mQ4Z!$#C0!s%%~!#3;&nO1S4oO2S4pQ4Q!#T~%4Z!#T~,W!~6$S4qO2S4r!s?&4pO2!sS7H!{F%O2S4s!~n%2Q4rg01QYS4tQ1oQ2L!{Z$Q3J!t%'O6Q!#UL'3LQ4q!#UD,V!sk&S4uQ!#U?$4uQ4qQ!#U:%!sE$!#U:%g01SES4vQ1IQ4oQ1VQ3X!vO$aQ4oO2O5O5O<g01TkS4wQ4bO1O;Q!wb-!wH5!#MN%VRS4xQ4i!sB%O3Q3mO3eQ4jQ23!wj-g01X:S4y!sP-O3eO:!#>=%!t2%gO4g01Y_S4zQ1EfC!zK2Q!zF+5!zF<Q!zA+5!zA%!z>1{f0O5!#t[$Q26!$#]$4!s4$!#6J&g01[IS4}Q4{!#6~$g01]0Q1rQ1e!$,S$4~O2S50!#q}$1]MS51Q1EfDQ4RQ1]fb!#5#%_=S52g01_YS53!sG%!uE;6!uEF6!|`&54!uH055Q3XQ54g01aFS56!tP&O1f1!{v554O2S57!#7?$!sA&g01bhS58Q!sp$O2Q57O3eQ2yQ4kQ56Q54O1O2O:O7!$'_$Q4N!ua$g01dLS59!t?+O3!v-$eoS5:Q1EfE!ue<7!ueF7!ue';!ue1<!ue$;Q1]fcO1!#U%$!u[2;O2S5=!u[0Q58Q!sa$O2Q5=!uV1;O1O2Q52O;!zJ%Q4NfEQ4RQ!uR%c!uR%Q1Wg01gYS5>!sp%!sB'3!zr$i>S5?!yW$sQ4P!y]%jjS5@Q1B!so&d!ye%!u'$3nO6!zA&4QO2S5Ag01kJS5B!sj/Q!se/e!se'S5Cf3!sh+1GQ4QQ5CO2Q50O2!~e&!#3%/P!#3n$Q!~u-PO3O4S5Dg01m6S5E!#I_%4QQ4pO3S5FO1S5GQ1yQ1bO1S5H!vg$!s1$Ig01nVS5J!sx$!tr1h!tr,KQ1Ig020@S5L!w_$!#3n$S5M!s4&1OO2S5N!t2$aO1!s-+5HO5S5Of3f2g021aS5PQ5F!$##/4QQ5KO2S5QQ1PO3S5RQ1|g022<S5SQ1|Q5SQ5SO2S5TO2S5UO2f1Q5PQ5RQ5UQ3C!sm,1eQ16O1S5VO2!s9$pQ5VO2S5W!va,4o!s:$O2S5X!#71&!s%%Gf0!sA$!#h#$S5Y!v_%f1O6!wN&5XQ5W!w>&!sn%3O4O6S5Z!t^$SQ5TQ52!s2'S!s2$2O4S5[O4S5\O4O4g022XS5]!si$QQ5QQ5OO4eO7g0248S5^!v,%Q1I!s?$Q!zE1!we0i!z@+7!yV%5AQ!z0>j!x<,_f8!z03_!z0'5DQ5GQ5HQ5IQ!y+8m!sn,`!tu%f3f!uk%!xF5`O2S5a!xF&bQ!x'-bQ5UQ5ZQ!v5%Q!v0,a!v0'Q!v'&`!v',P!t/-fQ1WO3S5c!s:-h!t8&dQ!yB%eO2!wN$PQ5cQ5e!#;h%1WO!t~%dQ5T!s:'PO2Q5!#nx$52!wn$5\!yI$iQ1Xg027=S5fg028_!{X'VO2Q!{X5!$;\$5fO1O3S5gO3S5heS5iQ5hg02:AS5jQ1ifQfQ!uS$!vq$oO1O1S5k!u_%Q5gf1f0fLQ3nO<!$+}%QQ4NfQQ4RQ5kO3O3g02;jS5lQ1EfRfR!#57+p!sr%mfLO6!$,I%RQ4N!sI&m!sb&=RS5nQ1EfS!#S^$!tZ,q!sf%o!xI+AO:!#T2$Q4NfS!sl$oO3!#T='4NfT!tL,r!#6]&C!vv$Cf0O2S5p!wf$Cf0Q4NfU!sT,s!#9_%3!#U'%u!#IGA!#TV'gO2S5q!#S+-jO2S5r!#H3,_!#H3$5s!#UP7!s[%mO2S5t!sO&u!s;&pO2S5v!sp-@!sG&w!#Uk,tO2S5x!#IV8!sH%e!#{'&5!#TV&rO2S5z!t#-<!sG&{!s}+lO2S5|!sw9cO!$+'/iO2Q4`O4S5}!#VQF!sZ$f!si1sO2S5~!t_-8!sD$O4S60Q!$$2:d!uN'6!#=8$;foO2S62!sm-7!sG&3!#Lu?!sc%n!su+!td'qO2S65!su-:!td+!xm'kO2S67!sw9b!sw+8!s8&hO2S69Q4?!#Wx'6:fXQ4MfWQ1zf1!#WxS!s;+!#Wx64IO!#UB&1S6;!s3,!s$9S6<!#Wp%6<O2O3S6=Q4GQ!#Wf7!st$!#Wf+5V!sA&!#W1$!#W\%4~!#WG&~!sv%>O4S6?!#WG%!up$!$Ez;<Q2@O1S6!s'$AO1S6B!tx+2S6C!vO$Q4Nf1Q!#WU/WO1S6DO2S6EO1S6FQ4S!~:$3S6G!#WP,6H!#WP/6=O2S6I!#WP14MO2Q6I!#WP26=!#WP@!uX$O4O2S6J!#WP-!s^$6JO3dQ!#WK01Q!#WF46>O3O3S6KQ1\Q!#WA-sO2O2Q6G!#WA%!#W1,Q!#W+C4?Q69!},%67Q68!#4>$66!}=+uO2S6L!sT&60Q5t!s2'1Q5rQ!|U%!~@D!#5e&5xQ!#5J$!}v'5yQ5vQ!#4l&!}C:6!|C'MQ5zQ5{O4Q5|Q!#3a$O4fY!vK&4MQ4aO3fX!#W/,!#W&/6HO2S6NQ!#V}$1!#JR0W!#JR&!s/+XfHO3S6O!#J`CWQ!sK$3O2S6P!$S'+tO1!#VU,6Q!x,%R!sV$PQ6Kfs!#RS%!tX2XQ6OO2Q6QO3S6SQ!sX%1\f@!#W316RO2S6T!#W366!#HV%lQ4mQ6KQ!#Vv+9O1S6UO2S6VQ6E!#V7%6K!#Vd0~O2S6WO2S6!}F'6V!#Vd'!sS/4s!~$%2Q6XQ!#VT'6>!#VT+~!#VT36W!#JQ0!sf$S6Y!#FE%6YQ6W!#J],~!#VT&Q!#VO$6UQ1VQ3W!#AQ%6U!#VO&Q4wQ6N!#VJ,!vu$!v_5!}k$4xQ6S!s=%!#VE'6T!#VE-6RQ4y!sK-!#V@-!t$%RO4Q!#V;$2!yaEIO3S6Z!yaGZ!#VJ&!y^'u!y^/!y[%[!#VY&!#VN0Q4}Q6[!#5h$Q!#V4$Q!#V/$3Q6F!sr&fCQ52Q!#U}$3!u/EJO3S6\!u/G\!{j']!u2,v!u25^!sS$]Q!#V>$uO!#V>96]O2S6_!#Sa3!sf$O2Q6_!#Sa/6]!#V94!uk$!#CS$!t5$!u;$!#V/$4!uoEKO3S6`!uoG`!uo'a!uo,w!uo5b!sS$a!v5&!#VM66aO2S6c!uj5b!uj&c!uj1a!#VM54!uk,v!uk%Q1WQ5>!sk%!s='3!#N|-6D!#M]2!#m%$!#V>36EO2S6d!#O/+!s`5x!s`'S6e!#V906EQ6e!#V9<6D!#3N$E!~Z,6DO3O4S6fQ!#V4'6EQ6VO3S6gO1S6h!#Oq+6E!tX3{!tX,iQ1IQ!#Ur'!#5U$jQ5M!#Ug86k!#PB&6g!#PB/6EQ6iO2S6l!#Wa$6m!#PB,!s3$!#UG+6EQ!#U?&6V!#U?$6n!ug,6U!#U?&6o!#U?+5Y!uW%!#U+,6oQ6n!v1&!s[%!#U+$6p!#QS06EQ6lQ6k!#QS'!t{$!s@$k!xZA|!xZ+!#TX%!xOA}!vu,q!#TX06EQ6q!xO'6fQ!we@p+01A!sq,r!tx%!w?>rO2S6s!w?&t!w?/tQ5UQ!v-7s!v-3r!v-,iQ5hQ!#RL$ef@!wu$!te'C!#Fy$u!sS%!#RO&C!#RO-eQ4Nf@Q6FQ6uO3O3Q!#RJ$ffA!}4+p+01D!sp%vfC!#RM'fQ4N!sL%6v!s`%nQ!$#F%Q1W!tV0E!sd%w!v9+C!#RK-B!sj$w!#RK0C!tM0F!~^'CQ!#RD0D!sM0G!#5r%!#RG%p+01J!#DeA!#QF'{O2S6x!#Nv-~O2S6y!#CC,L!#CC%z!#RJ<p+01BO2S6!#~E%6|!s>,EO2S6}!sv-5!sJ&!$%=,p+01IO2S70!#Do8!th%y!#N;&71!s],GO2S7!#P-,5~!sJ&3!t'/AO2S74!s}9w!#Qn0}O2Q6MO4S75!#RYKz!si0p+01HO2S76!te-x!#Pv&77!#R\;x!uW+8!sp,DO2S79!sp-v!sJ&:!#R_D!{t%!s{';!s;,FO2S7<!s{-z!tm+=!sL,@O2S7>!tz9v!s}+!$'y&|O2S7@Q64!#Rh'7AflQ6Cfk!#RhX!$k4-!s8$2?O1S7!#PD+!s$:S7C!#RT%7CO2O3S7D!#RT;!st$!$'</2;!$'<-1v!sF,!$'<$4nO1S7E!#Rf%7!$+P$7FO4S7G!#Rf%!un$!$'/4!#RN/7H!v5$!#RN5VO1S7!{t$JO1S7KQ4S!~D'3S7L!#RQ,7M!#RQ/7!yA$N!#RQ16CO2Q7N!#RQ27D!#RQ@!uC$O4O2S7O!#RQ-!s^$7O!#RQH7FO3O3S7P!#RQ1!}o&O2Q7L!#RTV64Q7!#^w$Q7>Q7?!#4H$7=!}8/JO2S7Q!sW&77Q6!$?/&78Q6yQ!|M%!~>D!#5r&70Q!#5W$!}q'71Q6}Q6!$&k@7!#TI$S7RQ72Q73O4Q74Q!#3_$O4fm!vQ&6C!#RW$l!#RW:7MO2S7S!#RW8V!#Fq&V!#G'5\!wG%T!#G,CVQ!sK$3O2S7U!#G,'!#4y$1!s60I!#G@0S7V!s,%W!sk$UQ7P!xM$!#Rz8WQ7TO2Q7VO3S7XQ!s[%!#Rz57WO2S7Y!#Rz67U!#Rz,7P!#Br&JQ4IO1S7ZO2S7[Q7J!#RM%7P!#Rz/7EO2S7\O2S7]!s?&7[!#Rz'!sS/4s!~<%2Q7]!#Rz+7F!#Rz'!sD$!#Rz07\!#G:/!sf%S7^!#D;%7^Q7\!#GF+7E!#Rz17ZQ1VQ3V!#Rz%7Z!#Rz-7S!#Rz2!v_5!#Rz&7X!s=%!#Rz'7Y!#Rz-7WQ4y!sK-!#Rz37W!#Rz:!z+@]!xx%_!z+G_O!#S,0!yq+!s6-J!#NC2O3S7`!#SB<7`!#6\$!#SB27K!t/,!#SE=!uR@^!tL%a!uRGa!|X'b!uE5!s6-K!uU7c!sh$b!#Se$!u&&!#Sh87bO2S7d!#P|3!si$O2Q7d!#P|/7b!#Sh67K!#Dw+!#h'$!#Sk;!v=@!x=$S7e!v=Ge!v='f!v,5!s6-L!v=7g!sh$f!vp,!#T667fO2S7h!v85g!v8&h!v81f!#T67!v9/J!v9%Q!#T9$!tT%!s@,!#T</7I!#MA5K!zW%!#T?27JO2S7i!#Nn+!sc8L!sc'S7j!#TB07JQ7j!#TB<7I!#4n$J!#3z,IO3O4S7k!#TB+7JQ7[O3S7lO1S7m!#O[+7J!t[6O!t[,n!#TE/!#6x$oQ6j!#TE87p!#P+&7l!#P+/7JQ7nO2S7q!#Ur$7r!#P+,!s3$!#TE+7J!#TE'7[!#TE$7s!uj,7Z!#TE&7t!#TE/!uZ$!#TE,7tQ7s!v4&!s[%!#TE$7u!#Q=07JQ7qQ7p!#Q='!t{$!s@$p!xcDP!xc+!#TH%!xXDQ!v{,v!#TK07JQ7v!xX'7kQ!wnDT!sq,w!t~%!wE>wO2S7x!wE&y!wE/yQ5UQ!v47x!v43w!v4,!#TK,yf@!w{$!te'V!#Hp$z!sS%!#TK7y!#TK$7KQ7zO!#TK+zfA!}I0W!sp%{!#TK,z!#TK$7KQ7{O!#TK4!tV/X!sd%|!v9+!#TK17KQ7|!#TK2!tM/Y!sg%}!#TN8!sP/Z!sP%~O!#TQ/!#FbC!#SJ,PO2S80!#Pq1SO2S81!#EC,Q!#EC$82!#TW@VO2S83!sR&!sv-YO2S8!#{a,7!$#$%86!#TW0]O2S87!#Fo8!sK+N!#P,&8!#R%,[O2S8!#R%,76!sJ&:!t-/UO2S8!t$=L!#Sr3RO2Q7!sn$<!#T`Jp+01O!so4\O2S8=!tn-0!#Rt&8>!#Tc:p+01M!uc+?!s;,XO2S8@!sT,6}!sJ&A!#TfHW!s{+B!s;,ZO2S8C!tp-2!tp+D!sL,TO2S8E!t$<K!t$+F!s;,QO2S8GQ7;!#Tl'8Hp+01AQ7!s-$@!$$\[<!$$\;!s5&LO1S8IO1S8!#<T$!#Ts$8K!s3,!s$9S8L!#U>%8LO2O3S8M!#U>;!st$!#U>0<!#U>-!tI$!#U>,g!#U6%1g!t$%NO4S8O!#U6%!v8'!$$y5<Q6AO1S8P!tu+2S8Q!v_'!#UD5UO1S8RO2S8SO1S8T!#UD%WO1O3S8U!#UD,8V!#UD/8MO2S8W!#UD17HO2Q8W!#UD28M!#UD@8!%+5'8X!#UD-!s^$8X!#UDH8!%$_$8Y!#UD5WO2O2Q8U!#UDV7;Q8G!}a%8EQ8F!#55$8D!}q/^O2S8!%7f&8>Q8!$ag&8?Q81Q!}'%!~zD!#6b&87Q!#6D$!~R'88Q85Q!#5`&!}q:8!$72%8[Q89Q8:O4Q8;Q!#4C$O4p+01B!vT&7HQ4aO3!y\&!#UJ88VO2S8\!#UJ8U!#HG&U!#Hb>p!#G[%8]!#HdCUQ!sK$3O2S8^!#HT/[!#Hd1\!s62]!#v#38!#J&$8`!s}$^Q8Y!xp$!#Ug8VQ8]O2Q8_O3S8aQ!s[%!#Ug58`O2S8b!#Ug68^!#Ug,8Y!#D<%3FO2S8cQ8S!#U2%8Y!#U_/1gO2S8dO2S8e!s?&8c!#U_'!sS/4s!~e%2Q8e!#U_+8N!#U_'!sD$!#U_08d!#HW/!sf%S8f!#EU%8fQ8d!#Hc+1g!#U_13FQ1VQ3U!#U_%3F!#U_-8\!#U_2!vW5!#U_&8a!s=%!#U_'8b!#U_-8`Q4y!sK-!#U_38`!#U_:!zAIq!y&'g!zAGgO!#Uj4!z-8!s6-^!#P44O3S8h!#U|<8!$PI%!#U|28T!#Ca+!#U|=!uoIr!tW'i!uoGi!}2'j!ubE!s6-_!ur9k!sz$j!#VA+YO!#VA98jO2S8l!#S/3!si$O2Q8l!#S//8j!#VA68TQ7}!#V5<!vNIs!u3'm!vNGm!vN'n!v>E!s6-`!vN9o!sz$n!#H}+!#VR68nO2S8p!vI5o!vI&p!vI1n!#VR78TQ7~!#VF'!tH%!#JD+!#VF/8R!#O<5!$2;%!#VF28SO2S8q!#Pl+!sc8\!sc'S8r!#VF08SQ8r!#VF<8R!#5U$S!#4a+8RO3O4S8s!#VF+8SQ8cO3S8tO1S8u!#QV+8S!t[6_!t[,v!#VF/!#7_$wQ7o!#VF88x!#R#&8t!#R#/8SQ8vO2S8y!#Wv$8z!#R#,!s3$!#VF+8S!#VF'8c!#VF$8{!uj,3F!#VF&8|!#VF/!uZ$!#VF,8|Q8{!v4&!s[%!#VF$8}!#S808SQ8yQ8x!#S8'!t{$!s@$x!xcD`!xc+!#VF%!xXDa!v{,~!#VF08SQ8~!xX'8sQ!wnD!$b%'S90!t~%!wE=90O2S91!wE%92!wE-!s3$Q!v4691!v42!t4'!#VF0p+01Nf@!w~$!th'fO1O1S93!sV%!#VI6!s\$!#VL$8TQ9!~M$!#VL$p+01OfAQ8T!sv,g!sv%4!#VO+!sL$!#VR$8TQ94O!#VR4!t_/h!sg%5!vE+!#VR18TQ95!#VR2!tP/!$^s$!#VO7!sM/!$^k$!#VL-22!#GjA!#U?-dO2S96!#RZ1gO2S97!#FK,!%8|%98!#VL@jO2S9!#u=%9:!s>,mO2S9!#GC-C!sJ&<!#VL/21O2S9!%MY:!ss'!$S='9>!s;,oO2S9?!t0-=!sJ&@!uN/iO2S9A!t$<`!#U[3fO2Q8[O4S9B!#VLNc!so32!{r$!#TZ,87!#TZ&9D!#VL>a!uc+E!s;,lO2S9F!ss-!$/l%9G!#VLHk!s{+H!s;,nO2S9I!s{-9!tp+J!sL,hO2S9K!t$<_!t$+L!s;,eO2S9MQ8B!#VL'9Np+01UQ!#Rk$T!$+@[!$X&<1<Q8IO1S9O!#T&'1S9!#T7+!s$:S9Q!#VD%9QO2O3S9R!#VD;!st$!%0r0<Q2;O1!#VI-!tN$!$+a/3DO1S9S!#VQ%9S!t5%TO4S9U!#VQ%!v='!$+d4!#VI/9V!v\'!#VI5TO1S9WO2S9XO1S9Y!#VI%jO1O3S9Z!#VI,9[!#VI/9RO2S9\!#VI18QO2Q9\!#VI29R!#VI@!uI$O4O2S9]!#VI-!s^$9]!#VIH9TO3O3S9^!#VI5jO2O2Q9Z!#VIV8BQ9M!}^%9KQ9L!#52$9J!}n/2O2S9!%0F&9DQ9!#c8&9EQ97Q!}$%!~wD!#6_&9=Q!#6A$!~O'9>Q9;Q!#5]&!}n:9F!|b&`Q9?Q9@O4Q9AQ!#4@$!#VI$V!vT&8Q!#VI'U!#VI:9[O2S9a!#VI8T!#HR&T!#HvFp+01E!#G`'9b!#H{CTQ!sK$3O2S9c!#H[/k!#Hk1o!s6120!s621!#I34S9d!s,%e!t7$cQ9^!y8$!#Vi8UQ9bO2Q9dO3S9fQ!s[%!#Vi59eO2S9g!#Vi69c!#Vi,9^!#D_&!%1F,27O1S9!#>H%iO1S9jO2S9kQ9X!#VY%9^!#W-/9SO2S9lO2S9m!s?&9k!#W-'!sS/4s!#3B$2Q9m!#W-+9T!#W-'!sD$!#W-09l!#I?/!sf%S9n!#F=%9nQ9l!#IK+9S!#W-19jQ1VQ3!$t6&9j!#W--9a!#W-2!vt5!#W-&9f!s=%!#W-'9g!#W--9eQ4y!sK-!#W-39e!#W-:!z~UF!yU,o!z~Go!z~%!zk0l!zkG!s6-2!#Q06O3S9p!#WN<9p!#8D$!#WN29!tS-!#WN=!v7UG!te,q!v7G!#Z{$2S9r!v:0m!v&G!s6-3!v:;s!t4$r!#Wn+lO!#Wn99rO2S9t!#TK3!si$O2Q9t!#TK/9r!#Wn69Y!#H1+!t8$!#Wz<!vzUH!uM,u!vzGu!vz'v!vz0n!vjG!s6-4!vz;w!t4$v!wy,!#XB69vO2S9x!vu5w!vu&x!vu1v!#XB7!vv/!%&~$!#XN&!tT%!s@,!#XN/9W!#QD5n!{y%!#XN29XO2S9y!#Rt+!sc8o!sc'S9z!#XN09XQ9z!#XN<9!#n}$9X!#6%,WO3O4S9{!#XN+9XQ9kO3S9|O1S9}!#S^+9X!t[5!&4u%!t[$~!#XN/9jO2S:0Q8w!#XN8:1!#T/&9|!#T//9XQ9~O2S:2!#Y~$:3!#T/,!s3$!#XN+9X!#XN'9k!#XN$:4!uj,9j!#XN&:5!#XN/!uZ$!#XN,:5Q:4!v4&!s[%!#XN$:6!#U@09XQ:2Q:1!#U@'!t{$Q1I!s:$!xcA23!xc+!#XN%!xXC24!v{+:7!#XN09XQ:7!xX'9{Q!wnD7O1O1S:8!st%9!u%%!wH=:9O2S::!wH&;!wH/;Q5UQ!v77:!v72!t4'!#XQ4bf@!x%$!tk'9!tk%<!sV%!#XQ:b!#XQ$9YQ:<O!#XQ/cfA!}U/2:!sv%=!#XQ0c!#XQ$9YQ:=O!#XQ4!t_/;!sg%>!vE+!#XQ19YQ:>!#XQ2!tP/<!#3#&!#XQ4!sM/=!t6%?O!#XT/F!#IuA!#WG,28O2S:@!#Tb1;O2S:A!#HV,!%0w%:B!#XT?2>O2S:!#X0%:!$&h+2AO2S:E!sv-I!sJ&F!#XT0EO2S:G!#J&8!sK+6!#Sp&:!#Tr+2CO2S:!#Tr,9!tT'!#LB/=O2S:!#Tr;24!#Wc3:O2Q9`O4S:L!#XTM27!so4DO2S:M!tn-=!#Vb&:N!#XT=25!uc+O!s;,@O2S:P!ss-;!sJ&Q!#XTG2!&6-':!s;-BO2S:S!s{-?!tp+T!sL,<O2S:U!t$<3!t$+V!s;,!~i$WQ9H!#XT':Xp+01iQ!#Tv$h!%1Xu!s8,!$/f%S:YO1S:ZO!#X>&:[!s1'!s$;S:\!#Xa%:\O2O3S:]!#Xa;!st$!#Xa0u!#X\-:Y!#X\218O1S:^!#X\%:^!t0%_O4S:`!#X\%!vE'!%2&8<Q6@O1S:aO1S:b!u,+2S:c!vt'!#Xl5SO1S:dO2S:eO1S:f!#Xl$25O1O3S:g!#Xl,:h!#Xl/:]O2S:i!#Xl19VO2Q:i!#Xl2:]!#Xl@!uY$O4O2S:j!#Xl-!s^$:j!#XlH:!$&?$:k!#Xl425O2O2Q:g!#XlV9HQ:W!}v%:UQ:V!#5J$:T!~-/FO2S:!%w_&:NQ:!#ch&:OQ:AQ!}@%!#37C!#6w&:GQ!#6Y$!~g':HQ:EQ!#5u&!~-::P!|z&mQ:IQ:JO4Q:KQ!#4X$!#Xl$j!vT&9V!#Xl'i!#Xl::hO2S:n!#Xl8S!#I;&S!#IhSY!#H=,:!#PwDSQ:!#Pw%S:p!#I:/>!#IJ1?!s62C!s62D!s62E!#Iz6S:q!s,%r!tI$pQ:k!yU$!#Y18TQ:oO2Q:qO3S:sQ!s[%!#Y15:rO2S:t!#Y16:p!#Y1,:kQ!#Y1/N!#3}$uO2S:vQ:e!#XL%:k!#Xy/:^O2S:wO2S:!%ge&:v!#Xy'!sS/4s!#3_$2Q:x!#Xy+:_!#Xy'!sD$!#Xy0:w!#Ij/!sf%S:y!#Fh&yQ:w!#Iv+:^!#Xy1:uQ1VQ3S!#Xy%:u!#Xy-:n!#Xy2!vd5!#Xy&:s!s=%!#Xy':t!#Xy-:rQ4y!sK-!#Xy3:r!#Xy:!{3^Z!yP/z!{3Gz!{3%!zx@@!zxG!s6-F!#R+8O3S:{!#Y><:!%+8%!#Y>2:f!#IY+!#Y>=!vT^[!tp/|!vTG|!vT%S:}!vG@A!vGG!s6-G!vW=~!tF$}!#Y['!#L_$!#Y[6:}O2S;0!#Ud3!si$O2Q;0!#Ud/:}!#Y[6:fQ:8!#YO<!w3^\!uL-;1!w3F!sK$3O2S;2!v{@B!v{G!s6-H!w3<;3!tF$2!sO&8!#Yl8;2O2S;4!w-4!sd$O2Q;4!w-0;2!#Yl7:f!#MD+8!{g$!#Yl&!tT%!s@,!#Yl/:d!#Rb+:<!#Y`4:eO2S;5!#T-+!sW0=O2O1S;6!#YT0:eQ;6!#YT<:d!#7P$e!#6\,dO3O4S;7!#YT+:eQ:vO3S;8O1S;9!#Td+:e!tO-?!tO%:!#YH/:uO2S;;Q:0!#YH8;<!#T~&;8!#T~/:eQ;:O2S;=!#Zx$;>!#T~,!s3$!#YH+:e!#YH':v!#YH$;?!u^,:u!#YH&;@!#YH/!uN$!#YH,;@Q;?!v$&!s[%!#YH$;A!#V70:eQ;=Q;<!#V7'!t{$Q1I!s:$!x?9!y#+>!#5h$!#YH+!x@;!sX+?!sX'S;B!#YH0:eQ;B!xL';7Q!wb;!sq+B!sq,C!t~%!wE>CO2S;D!wE&E!wE/EQ5UQ!v47D!v43C!v4,!#YE/26f@!w~$!th'!%6n$;F!sV%!#YE926!#YE$:fQ;FO!#YE-27fA!}-0!%7$$;G!#YE/27!#YE$:fQ;GO!#YE4!t_/F!sg%H!vE+!#YE1:fQ;H!#YE2!tP/!%7B%!#YE6!sM/H!sM%!#YB-Z!#JKA!#X5-LO2S;I!#UP1OO2S;J!#I+,l!#I+$;K!#YB@RO2S;!%8C%;M!s>,UO2S;N!sv-S!sJ&O!#YB0YO2S;P!#JX8!sK+J!#T^&;Q!s;,WO2S;R!t0-!#~i$S;S!t-/QO2S;T!t$<H!#XQ3NO2Q:mO4S;U!#YBNK!so4XO2S;V!tn-G!#WP&;W!#YB>I!uc+X!s;,TO2S;Y!ss-E!sJ&Z!#YBHS!s{+[!s;,VO2S;\!s{-I!tp+]!sL,PO2S;^!t$<G!t$+_!s;,MO2S;`Q:R!#YB';ap+02=Q:cp+02<!%82i!sS3tO1S;!#Vc+1S;c!s3,!s$9S;d!#Y5%;dO2O3S;e!#Y5;!st$!#Y5/;bO1S;f!sI&;f!#Y31MO1S;!$b<&;!$b<$;hO4S;i!#Y3%!v6'!$2i4!#X{/;j!vU'!#X{5RO1S;kO2S;lO1S;m!#X{%HO1O3S;n!#X{,;o!#X{/;eO2S;p!#X{1:cO2Q;p!#X{2;e!#X{@!uI$O4O2S;q!#X{-!s^$;q!#X{H;h!#BY$r!#X{5HO2O2Q;n!#X{V:RQ;!&N^$Q;^Q;_!#5'$;]!}g/ZO2S;!&l~&;WQ;!%d7&;XQ;JQ!|y%!~pD!#6X&;PQ!#6:$!~H';QQ;NQ!#5V&!}g:;Y!|[&tQ;RQ;SO4Q;TQ!#49$O4p+02>!vT&:c!#X{&2=!#X{:;oO2S;u!#X{8R!#H^&R!#I<\m!#GW0v!#I>CRQ!sK$3O2S;w!#HV/!%2+12R!s62S!s62W!s62X!s62Y!#IN8S;x!s,%y!t[$wQ;r!yr$!#Y@8SQ;vO2Q;xO3S;zQ!s[%!#Y@5;yO2S;{!#Y@6;w!#Y@,;r!#E:&JQ:ZO1S;|O2S;}Q;l!#Xf%;r!#Y;/;gO2S;~O2S<0!s?&;}!#Y;'!sS/4s!#3g$2Q<0!#Y;+;h!#Y;';!$c>4;~!#IQ/!sf%S<1!#F[%<1Q;~!#I]+;!$c>2;|Q1VQ3R!#Y;%;|!#Y;-;u!#Y;2!v_5!#Y;&;z!s=%!#Y;';{!#Y;-;yQ4y!sK-!#Y;3;y!#Y;:!{Kgn!yV0<2!{KF!sK$!#YF2J!{8BT!{8G!s6-Z!#Qp:O3S<3!#YX<<!#}8%!#YX2;m!tw,!#YX=!vqgo!t{14!vqG!&I/&<5!u|0K!vdBU!vdG!s6-[!vt?6!tX$5!#Yu+JO!#Yu9<5O2S<7!#Um3!si$O2Q<!&@Z0<5!#Yu6;m!#Ik+!%9J%!#Z%:!w\f20!uc18!w\G8!w\'9!vd0L!wLBV!wLG!s6-\!w\?:!tX$9!y#,!#ZF6<9O2S<;!wW5:!wW&;!wW19!#ZF7!wX/!#wY$!#ZF&!tT%!s@,!#ZF/;k!#S`5!%=?'!#ZR0;lO2S<<!#U8+!sc8M!sc'S<=!#Z^0;lQ<=!#Z^<;k!#A}$!$D7,;kO3O4S<>!#Z^+;lQ;}O3S<?O1S<@!#Uz+;l!t[6!%:Y'S<A!#Zj/;|O2S<BQ;;!#Zj8<C!#VK&<?!#VK/;lQ<AO2S<D!#\6$<!#VK-!s3$!#Zj+;l!#Zj';}!#Zj$<F!uj,;|!#Zj&<G!#Zj/!uZ$!#Zj,<GQ<F!v4&!s[%!#Zj$<H!#W\0;lQ<DQ<C!#W\'!t{$Q1I!s:$!xcB!%=J'!#Zj&!xXDR!v{,I!#Zj0;lQ<I!xX'<>Q!wnDU!sq,J!t~%!wE>JO2S<K!wE&L!wE/LQ5UQ!v47K!v43J!v4,!#Zj0Jf@!w~$!th'!%=5$<M!sV%!#Zj:J!#Zj$;mQ<MO!#Zj/KfA!}R0!%=G$<N!#Zj0K!#Zj$;mQ<NO!#Zj4!t_/Y!sg%O!vE+!#Zj1;mQ<O!#Zj2!tP/Z!~|'!#Zj4!sM/!$'e$!#Zj/n!#L:A!#Y]-`O2S<P!#Vx1cO2S<Q!#Js,!&uT%<R!#Zj@fO2S<!#ZF%<!$/t,iO2S<!'B%,;!&bh$S<V!#Zj0mO2S<W!#LG8!sK+^!#V-&<!#X,,kO2S<!#X,,;V!sJ&Z!t-/eO2S<[!t$<\!#Yy3bO2Q;tO4S<\!#ZjN_!so4lO2S<]!tn-P!#Xx&<^!#Zj>]!uc+!#Xk,hO2S<`!ss-N!sJ&a!#ZjHg!s{+b!s;,jO2S<c!s{-R!tp+d!sL,dO2S<e!t$<[!t$+f!s;,aO2S<gQ;[!#Zj'<hp+02QQ!#W;$P!%>&o9!$o|$1S<!s/&!s$=S<j!#ZX%<jO2O3S<k!#ZX;!st$!#ZX/9hO1S<l!sI&<l!#ZX,24!#ZP%24!s~%mO4S<n!#ZP%!ut'!%=f7:aO1S<o!ts+2S<p!vC'!#ZX5QO1S<qO2S<rO1S<s!#ZX%[O1O3S<t!#ZX,<u!#ZX/<!|@$v!#ZX1;jO2Q<v!#ZX2<k!#ZX@!uQ$O4O2S<w!#ZX-!s^$<w!#ZXH<m!#Bk$x!#ZX5[!#QN$t!#ZXV;[Q<g!}E%<eQ<f!#4q$<d!}U/nO2S<!%y|&<^Q<!$=w&<_Q<QQ!|g%!~^D!#6F&<WQ!#6$$!~6'<XQ<UQ!#5D&!}U:<!'+,%<zQ<YQ<ZO4Q<[Q!#4#$!#ZX$R!vT&;j!#ZX'Q!#ZX:<uO2S<{!#ZX8Q!#I+&Q!#IkeA!#Gt2!$%0DQQ<!$%0&<}!#Hu4!s6-!%4A12f!s62g!s62!$gL12!$__2m!#I}:S<~!s,$=0!tm$}Q<x!z7$!#Zu8RQ<|O2Q<~O3S=1Q!s[%!#Zu5=0O2S=2!#Zu6<}!#Zu,<x!#EE&JQ13Q4nO1O1S=3O2S=4Q<r!#ZM%<x!#Zz/24O2S=5O2S=6!s?&=4!#Zz'!sS/4s!#49$2Q=6!#Zz+<m!#Zz'!sD$!#Zz0=5!#Im/!sf%S=7!#Fk%=7Q=5!#Iy+24!#Zz1=3Q1VQ3Q!#Zz%=3!#Zz-<{!#Zz2!vd5!#Zz&=1!s=%!#Zz'=2!#Zz-=0Q4y!sK-!#Zz3=0!#Zz:!{mpB!yf2=!#R\DQQ=!#R\%!{Z@^!{ZBh!{ZG!s6-n!#Ri<O3S=9!#[?<=!'gl$!#[?3<s!u1,!#[?=!w6pC!u-3:!w6G:!w6%S=;!w%@_!w%Bi!w%G!s6-o!w9A<!tj$;!#[\+]O!#[\9=;O2S=!&r`4!si$O2Q=!&r`0=;!#[\6<s!#J]+!t8$!#[\<!wypD!un3>!wyG>!wy'?!wi@`!wiBj!wiG!s6,30!wyA@!tj$?!yV,!#[y6=?O2S=A!wt5@!wt&A!wt1?!#[y7!wu/^!wu%Q!#[y$!tT%!s@,!#[y/<q!#To5!%A='!#[y0<rO2S=B!#VG+!sc8!%>W'S=!&wN1<rQ=!&wN=<q!#CF$r!#8~+<qO3O4S=D!#[y+<rQ=4O3S=EO1S=F!#W1+<r!t[6c!t[,G!#[y/!#;|$HQ<B!#[y8=I!#WZ&=E!#WZ/<rQ=GO2S=J!#]Q$=K!#WZ,!s3$!#[y+<r!#[y'=4!#[y$=L!uj,=3!#[y&=M!#[y/!uZ$!#[y,=MQ=L!v4&!s[%!#[y$=N!#Xk0<rQ=JQ=I!#Xk'!t{$!s\$I!xcD!&}5+!#[y%!xXD!&}$+=O!#[y0<rQ=O!xX'=DQ!wnD!&|#+=P!t~%!wE>PO2S=Q!wE&R!wE/RQ5UQ!v47Q!v43P!v4,!#[y0^f@!w~$9!~p,O1S=S!sV%!#[y:^!#[y$<sQ=SO!#[y/_fA!}R0k!sv%T!#[y0_!#[y$<sQ=TO!#[y4!t_/l!sg%U!vE+!#[y1<sQ=U!#[y2!tP/!$v,'!#[y4!sM/!$ul$!#[y-3B!#M[A!#Zl,34O2S=V!#X/037O2S=W!#L<,y!#L<$=X!#[y?3:O2S=Y!ss2=O2S=!'uu,<c!ss&[!#[v/3AO2S=!'uq>p+032!#W:&=!$3Z+3?O2S=!'uw,<]!sJ&_!t-/9O2S=`!t$<0!#[,236O2Q<zO4S=a!#[vM33!so4@O2S=!'vg,<W!#Z+&=c!#[v=31!uc+!#ZS+3<O2S=e!ss-!'UP%=f!#[vG3!'x-'=g!s;,>O2S=h!s{-Y!tp+i!sL,8O2S=j!t$;2o!t$+k!sZ,5O2S=lQ<b!#[v'=mp+02eQ!#XY$d!%CTr!+/C+S=n!s1'!s$;S=o!#[{%=oO2O3S=p!#[{;!st$!%re08O1S=q!sI&=q!#[{,!&tq$!s/$!s~%rO4S=s!#[{%!uy'!$7M4!#[s/=t!v@'!#[s41\O1S=uO2S=vO1S=w!#[s%nO1O3S=x!#[s,=y!#[s/=pO2S=z!#[s1<pO2Q=z!#[s2=p!#[s@!uI$O4O2S={!#[s-!s^$={!#[sH=r!#Be$|!#[s5n!#RG$x!#[sV<bQ=!$EO$Q=jQ=k!#4k$=i!}R/BO2S=!&Uy&=cQ=!#hF&=dQ=WQ!|d%!~[D!#6@&=\Q!#5z$!~3'=]Q=ZQ!#5A&!}R:=e!|F&~Q=^Q=_O4Q=`Q!#3|$!#[s$f!vT&<p!#[s'e!#[s:=yO2S>0!#[s7!#Hc/!#J&lU!#Gy3>1!#J+B1\Q!sK$3O2S>2!#I4D!s6-!%8c13:!s62;!s62!$bY13!$_813A!#J<<S>!s,&4!u#$2Q=|!zT$!#\88QQ>1O2Q>!sX$5Q!s[%!#\85>4O2S>6!#\86>2!#\8,=|Q!#\8-!#57%0!#4l'>7O2S>8Q=v!#[m%=|!#\B/5VO2S>9O2S>:!s?&>8!#\B'!sS/4s!#Fb%Q>:!#\B+=r!#\B'!sD$!#\B0>9!#J6/!#GJ%>;!#G4%>;Q>9!#JB+!#G4&!#\B'>7Q1VQ1\!#\B%>7!#\B->0!#\B2!vn5!#\B&>5!s=%!#\B'>6!#\B->4Q4y!sK-!#\B3>4!#\B9!|<zV!y{5<!|<G<!sT$2!|%P2!|%B<!|%G!s6-B!|9=!u@%=!#\_<>=!#:v$!#\_2=w!uC,!#\_<!wSzW!u95>!wSG!#Wo&>?!wFP3!wFB=!wFG!s6-C!wVC@!t|$?!#\|'30O!#\|9>?O2S>!#X-4!si$O2Q>!#X-0>?!#\|6=w!#K`'!t8%!#\|;!x>zX!uy5B!x>G!#fp$2S>C!x-P4!x-B>!x-G!s6-D!x>CD!t|$C!sU&1!#]A8>CO2S>E!x95D!x9&E!x91C!#]A7!x:/!#9h$!#]A&!tT%!s@,!#]A/=u!#V743!%F0'!#]A0=vO2S>F!#Wg+!sc8!%CJ'S>G!#]A0=vQ>G!#]A<=u!#Dl$v!#9}+=uO3O4S>H!#]A+=vQ>8O3S>IO1S>J!#XQ+=v!t[66!t[,K!#]A/>7O2Q=H!#]>8>L!#Xw&>I!#Xw/=vQ>KO2S>M!#^n$>N!#Xw,!s3$!#]>+=v!#]>'>8!#=s%O!ug,>7!#<r'P!#]>/!uW$!#]>,>PQ>O!v1&!s[%!#]>$>Q!#Z00=vQ>MQ>L!#Z0'!t{$!s\$L!x`D7!x`+!#]>%!xUD8!vx,R!#]>0=vQ>R!xU'>HQ!wkD;!sq,S!t~%!wE>SO2S>T!wE&U!wE/UQ5UQ!v47T!v43S!v4,!#]>/32f@!w~$9!#3#+O1S>V!sV%!#]>932!#]>$=wQ>VO!#]>-33fA!}O0>!sv%W!#]>/33!#]>$=wQ>WO!#]>4!t_/?!sg%X!vE+!#]>1=wQ>X!#]>2!tP/@!~y'!#]>4!sM/!''7$3O3Q45Q1;g02?8S>Yg02@aS>Zg02AFQ2L!$cu&r!#SF%1rO2O3S>[O2S>\O2Q1;!t2$;f0Q1sO3i2<1bpB012<S>]!t&%!#FU%26O2S>^!sX+Q>Yf0Q!sk%sO3!s[%!sX01GQ26!sH$O2Q>]Q2y!sB$sO2!#G},HQ1:Q>^O2!sO&S>_Q3J!s_+6!t;'_!t4$e!tJ+Q>^!tK,eQ!ui%nO6Q!+H2$>Z!#Ro+>[!#8;$`Q3IQ>ZQ2L!s9%!t&+`Q1sQ1;e!#a+-W!#RlA!#[6-IO2S>a!#]=1LO2S>!+T~2p+03!&}]'>c!#a6@OO2S>d!s}2RO2S>!#]G,=!+'K$S>f!#a60VO!&#o7!t,-!$m3'>!uA-TO2S>!#]Q,=!$?5%>!#U=/NO2S>!#]Q;3E!#`B3K!t\,RQ=Z!#^M&>k!s,%l!#aDJ!$rq&S>m!s;,U!t'0!&TK%>nO4S>o!#aG>!+Xq'>p!s;,QO2S>q!sv-h!sJ&rO4S>s!#aJFP!uu4S!tp0b!uu+t!sI,MO2S>u!sz<!+Yi'>v!s;,JO2S>wQ=~!st%x!#X-%3:Q=tp+039Q1zf2!#aDA!$>96!+lH+S>y!s1'!s9,z!#`t%>z!#3T${Q2JQ!+c1'!'V-'1eQ!sd$!#`t+26!sA&!'V3$Q>[O4S>|!#`V%!ul%!x{;!x`'!#3G$>n!#[^$!wX'!us/1x!us5O7!#`D/>{O2S>}!#`D1=tO2Q>}!#`D2>{!#`D@!u7$O4O2S>~!#`D-!s^$>!s^$!+X~&Q!+XyI=~Q>w!y[%>uQ>v!#3/$>t!yk/W!yk+>oQ>d!s2'pQ>bQ>r!#_OG!#4c&3=Q!#4;$!|;'>gQ>eQ>!#i{@>!'Ua%>hQ!~}$>jQ!~/%!wO%;!wO&:Q1zf3!wO,!'o`&!#6v$f0O5p+035!#L-wj!#Ik4f2fAf3f5f4fBO7OBi2=3sfEpB212=i2>4Heqm!s4$>i2?2m0!s2$?i2@2ST!s2$@i2A2WM!s2$Ai2B2MU!s2$Bi2C3dWD!s3$Ci2D3dSC!s3$Di2E9diet_hull!s9$Ei2F3dHd!s3$Fi2G3dH!s@%Gi2H3dHa!s3$H!sf%!sY%!sR%!sK%!sD%i2I2C!sJ%Ii2J2MI!s2$Ji2K2HB!s2$Ki2L2FR!s2$LO!s:%>i2M2m1!s2$!u>%@!s+$A!s+$!sJ%C!tHA!sDF!tZ&!s+$K!s+$!tN+!s+$?!s+$!tH~!tH<!uj~!uj~!uj~!uj~!uj~!uj~!uj~!uj|!t<%Li2N1!sQ%NpB012L!s+$9f1f0O2n201100001012112;000!sF$Ni2O3ST!s3%O!sS'1!sS-0!s#$i2P1!#4I$P!tE&!uU&!+Uc%SQ1lQ1mfRQ!+~]'!,4@+OfNfM!,4F,LfK!+~Y6f8f7OOf6Q2Bf5Q1zf4!#94,3ei2Q2S!v7%Qi2R1K!u&$R!s+$J!s+$@i2S1m!s1$Si2T2fc!s2$Ti2U1F!s1$Ui2V2t6!s2$Vi2W2t!+Q`$Wi2X2t!+OC$Xi2Y2t!#LH$Yi2Z3s1!+_=$Zi2[3s1!vJ%[i2\2s9!s2$\i2]2s8!s2$]i2^2s7!s2$^i2_2s!t<%_i2`2s!t<%`i2a2s!t<%ai2b2a!sV%bi2c2a!sV%ci2d2a!sV%di2e2a!sV%ei2f2a!tl%fi2g2t!#<F$gi2h2t!tw%hi2i2t!tv%ii2j2s!sV%ji2k2s!sV%ki2l2a!s2%li2m2a!sb%mi2n2a!sb%ni2o2s!s>%oi2p2s!s>%pi2q2ra!s2$qi2r1Q!s1$ro").
Qed.

  (* [comment removed for export] *)
  Definition STG (mm : mem) : Prop := exists sj, rw_cells psegs mm PREAD_STAGE [CB PSTAGE_LEN sj].

  (* [comment removed for export] *)
  Definition P1 (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem) (j8 : list byte),
      ms = MS (mkR (Z_to_bv 64 PSTAGE2_RET) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                   (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                   (Z_to_bv 64 PMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              bvmap_empty (Z_to_bv 64 0x14904) fc None mm (seg_rom psegs)
      /\ MFRAME sp0 argv mm j8 s7 s6 s5 s4 /\ BASE mm /\ RHEAP (ps_init (reservedZ psegs) ATOP) [] mm
      /\ rw_cells psegs mm RERRNO [C4 (Z_to_bv 64 0)] /\ frm0 fc /\ STG mm.
End A.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section A2.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 0x10800).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).

  (* [comment removed for export] *)
  Lemma main_to_test : forall (ms : machine_state) (Q : machine_state -> Prop),
    pat_main sp0 argv envp uid hw draw CAN ms ->
    (forall (TID : Z) (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (mm : mem) (j8 : list byte),
        0 < TID < 4194304 ->
        MFRAME sp0 argv mm j8 s7 s6 s5 s4 -> BASE sp0 argv envp uid hw draw TID mm -> RHEAP (ps_init (reservedZ psegs) ATOP) [] mm ->
        rw_cells psegs mm RERRNO [C4 (Z_to_bv 64 0)] -> STG mm ->
        evt psegs Q (MS (mkR (Z_to_bv 64 PSTAGE2_RET) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                          (Z_to_bv 64 2) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                          (Z_to_bv 64 PMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        bvmap_empty (Z_to_bv 64 0x14900) (Z_to_bv 32 0) None mm (seg_rom psegs))) ->
    evt psegs Q ms.
  Proof.
    intros ms Q AM K.
    destruct AM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & t & P0 & pg & m
                    & -> & MI & ST & TD & ERR & TLS & LIBC1 & LIBC2 & MTLS & SYSI & PROG & HWCAP & ENV & DSS & GUARD & GOT0 & GOTM & GCX & G28 & G38 & G50 & GOTG & GF & IA & FA & GD0 & INI & FIN & EXL & SOU & SEU & SIN & OFL & SOF & SEF & IMG & IMGW & HP0 & NONE & HT).
    pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL. unfold LO in *.
    pose proof (bytes_at_bound _ _ _ _ IMG) as IMGBD.
    pose proof (heap_init sp0 argv envp m NONE LIBC1 LIBC2 GOTG GUARD MI) as [HP0i AUXC].
    pose proof (rauxv_ok_init sp0 argv envp uid hw draw m NONE LIBC1 LIBC2 GOTG GUARD MI IMG HSEC (proj1 (proj2 VSP)) (proj2 (proj2 (proj2 VSP)))) as AI.
    pose proof (trun_cells0_init m NONE) as TR0.
    pose proof (dso_cell_init m NONE) as DSO.   (* [comment removed for export] *)
    pose proof (stderr_file0_init m NONE) as SE.
    pose proof (stage_init m NONE) as STG0.
    clear TLS MTLS SYSI PROG HWCAP ENV DSS GOT0 GOTM G38 G50 IA INI IMGW HP0 NONE.
    replace (usp0 - 6144513) with (usp0 + -6144513) in ST by lia.
    unfold PMAIN, PSTAGE2_RET in *.
    eapply (main_prologue sp0 argv envp VSP); [unfold LO; replace (usp0 - 6144513) with (usp0 + -6144513) by lia; exact ST| exact MI|].
    intros j8 m1 FR ST1 MU WM MI1. unfold LO in ST1.
    pose proof (magree_of_munch psegs _ _ _ MU WM) as AG.
    assert (OUT : forall a, (a < usp0 - 128 \/ usp0 - 48 <= a) -> (fun a0 : Z => outside [(usp0 - 128, usp0 - 48)] a0) a) by (intros a Ha; cbn; lia).
    apply (K t t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m1 j8 HT).
    - exact FR.
    - split; [unfold LO; replace (usp0 - 6144513) with (usp0 + -6144513) by lia; exact ST1|]. split; [exact MI1|].
      split. { eapply (RSTAT_agree t _ _ _ AG); [intros a Ha; apply OUT; unfold rstat_addr in Ha; lia|].
               unfold RSTAT. split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|]. split; [exact FIN|]. split; [exact GCX|]. split; [exact DSO|].
               split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|]. split; [exact G28| exact GD0]. }
      split. { eapply rauxv_ok_frame; [exact AI| exact MU| exact WM|]. constructor; [| constructor]. unfold RAUXV_CELL, RLIBC. cbn [fst snd]. lia. }
      split. { eapply bytes_at_magree; [exact AG| exact IMG| intros a Ha; apply OUT; lia]. }
      split. { eapply (stderr_file0_agree _ _ _ AG); [intros a Ha; apply OUT; unfold stderr_addr in Ha; lia| exact SE]. }
      split. { eapply (stdout_file_agree _ _ _ _ AG); [intros a Ha; apply OUT; unfold stdout_addr in Ha; lia| exact SOF]. }
      eapply (trun_cells0_agree _ _ _ AG); [intros a Ha; apply OUT| exact TR0].
      unfold trun0_addr, atx_addr, PATX, PATX_N, PAEF_INCB, PINIT_FLAG, PGOT_FUZZ_INIT, PGOT_ZALLOC in Ha. lia.   (* [comment removed for export] *)
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP0i| exact MU| exact WM|]. constructor; [| constructor]. left. cbn [fst snd]. atop_facts. lia.
    - eapply rw_cells_magree; [exact AG| unfold RERRNO; exact ERR| intros a Ha; apply OUT; cbn in Ha; unfold RERRNO in Ha; lia].
    - destruct STG0 as [sj SJ]. exists sj. eapply rw_cells_magree; [exact AG| exact SJ| intros a Ha; apply OUT; cbn in Ha; unfold PREAD_STAGE in Ha; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma main_to_P1 : forall (arg0 arg1 : list byte) (ms : machine_state) (Q : machine_state -> Prop),
    argv = [arg0; arg1] -> pat_main sp0 argv envp uid hw draw CAN ms ->
    (forall TID ms', 0 < TID < 4194304 -> P1 sp0 argv envp uid hw draw TID ms' -> evt psegs Q ms') ->
    evt psegs Q ms.
  Proof.
    intros arg0 arg1 ms Q EARGV AM K.
    eapply main_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR BA HP ERR SJ.
    unfold argc. rewrite EARGV. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite <- EARGV.
    pose proof BA as (ST & MI & _).
    zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
    apply (K TID); [exact HT|].
    unfold P1, PMAIN, PSTAGE2_RET. do 20 eexists. exists (Z_to_bv 32 0), mm, j8. split; [reflexivity|].
    split; [exact FR|]. split; [exact BA|]. split; [exact HP|]. split; [exact ERR|]. split; [vm_compute; reflexivity| exact SJ].
  Qed.

  (* [comment removed for export] *)
  Lemma main_usage : forall ms, pat_main sp0 argv envp uid hw draw CAN ms -> Z.of_nat (length argv) <> 2 ->
    implM psegs (io_diag Prog.io (DUsage (nth 0 (argv_Z argv) [])) ;;; mret 2)      (* [comment removed for export] *)
          (ps_init (reservedZ psegs) ATOP) (fun code s' ms' => pat_exit code s' ms') ms.
  Proof.
    intros ms AM HARGC.
    unfold implM. apply impl_evt with (P := fun ms' => impl psegs (at_node psegs)
        ((io_diag Prog.io (DUsage (nth 0 (argv_Z argv) []));;; mret 2) (ps_init (reservedZ psegs) ATOP))
        (epost (fun p : Z * PState => pat_exit (fst p) (snd p))) ms'); [| intros ms' H; exact H].
    eapply main_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR BA HP ERR _.
    pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL. unfold LO in *.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SO & TR). unfold LO in ST.
    pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
    destruct VARGV as (ARGC & _ & ARGLEN & NONUL & _).
    destruct argv as [|arg0 argv'] eqn:EARGV; [cbn in ARGC; lia|]. rewrite <- EARGV in *.
    (* [comment removed for export] *)
    destruct (argv_cstring sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP))) 0 arg0 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; Z.div_mod_to_equations; lia))
      as (p0 & slack0 & HP0 & P0LO & P0HI & STR0 & SLK0). pose proof (str_base_lo sp0 argv envp (proj2 (proj2 (proj2 VSP)))) as SBL. unfold argc, envc in SBL.
    destruct (stack_pieces sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP)))) as (_ & ARGVP & _).
    assert (A0NN : ~ In (Z_to_bv 8 0) arg0) by (rewrite EARGV in NONUL; inversion NONUL; assumption).
    assert (A0LEN : Z.of_nat (length arg0) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN; assumption).
    unfold argc, PMAIN, PSTAGE2_RET. zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
    (* [comment removed for export] *)
    zstep. zstep. zstep.
    pose proof (u64ro_read psegs mm (usp0 + 8) (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0]) 0 (Z_to_bv 64 p0) (Z_to_bv 64 (usp0 + 8))
                  ARGVP ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP0) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    (* [comment removed for export] *)
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm (ps_init (reservedZ psegs) ATOP) (fun code s' ms' => pat_exit code s' ms') msx) end.
    eapply implM_bind.
    { eapply (FPR (DUsage (nth 0 (argv_Z argv) []))) with (lo := usp0 - 6144513) (canary := CAN);
        [exact FWX| exact SWF| apply stderr_file0_wfile; exact SE| reflexivity| | rewrite unsigned_lit by lia; exact ST
        | rewrite unsigned_lit by lia; unfold FPRINTF_DEPTH; lia| unfold GLOBALS_TOP; lia| rewrite unsigned_lit by lia; lia
        | apply (RHEAP_ssp _ _ _ HP)| exact MI| vm_compute; reflexivity].
      cbn [diag_args]. split; [reflexivity|]. exists slack0.
      rewrite EARGV. cbn [argv_Z map nth]. rewrite unsigned_lit by lia.
      unfold F_fmt_fp_lib.zb. rewrite zbytes_map_unsigned'. unfold zlength. rewrite !length_map.
      split; [exact STR0|]. split; [apply map_unsigned_pos; exact A0NN|]. split; [lia|].
      split; [unfold FmtFp.INT_MAX; lia|]. split; [right; rewrite unsigned_lit by lia; lia|]. split; [unfold GLOBALS_TOP; lia|].
      pose proof (IMGB_top sp0 argv envp uid hw draw VSP). lia. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MUc & WMc & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite !unsigned_lit in MUc by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 0x14a88)) with (Z_to_bv 64 0x14a88) by (symmetry; rpc).
    pose proof (magree_of_munch psegs _ _ _ MUc WMc) as AG.
    assert (OUT : forall a, (usp0 - 128 <= a /\ ~ (0x22cf0 <= a < 0x22cf0 + 232)) -> (fun a0 : Z => outside [(usp0 - 6144513, usp0 + -128); (0x22cf0, 0x22cf0 + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    assert (OUT2 : forall a, (0x10000 <= a < 0x94000 /\ ~ (0x22cf0 <= a < 0x22cf0 + 232)) -> (fun a0 : Z => outside [(usp0 - 6144513, usp0 + -128); (0x22cf0, 0x22cf0 + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    apply implM_ret. unfold MFRAME, PMAIN, PSTAGE2_RET in FR.
    apply (rw_cells_magree psegs _ _ _ _ _ AG) in FR; [| intros a Ha; apply OUT; cbn in Ha; lia].
    zstep.
    eapply (main_return sp0 argv envp TID VSP HT 2 (ps_init (reservedZ psegs) ATOP) []).
    - unfold MFRAME, PMAIN, PSTAGE2_RET. exact FR.
    - unfold LO. replace (usp0 - 6144513) with (usp0 + -6144513) in ST2 by lia. exact ST2 || exact ST2.
    - eapply (RSTAT_agree TID _ _ _ AG); [intros a Ha; apply OUT2; unfold rstat_addr in Ha; lia| exact RS].
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUc| exact WMc|].
      constructor; [left; cbn [fst snd]; atop_facts; lia|]. constructor; [| constructor].
      right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia.
    - cbn [ps_so ps_init]. eapply (stdout_file_agree _ _ _ _ AG); [intros a Ha; apply OUT2; unfold stdout_addr in Ha; lia| exact SO].
    - apply stderr_wfile_file. exact SEW.
    - exact MI2.
    - (* [comment removed for export] *)
      left. eapply (atx_cells0_agree _ _ _ AG); [intros a Ha; apply OUT2; unfold atx_addr, PATX, PATX_N, PAEF_INCB in Ha; lia| exact (proj2 (proj2 (proj2 TR)))].
  Qed.
End A2.
End CANSEC1.
