(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Startup Exit F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface RDriver_kit RDriver_ctx.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_main_A () := KReplay.lz_vm "#$9^I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!uH:5!u8$7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC:!t,r4UnpW5Plain4PImg5psegs!t5~n;RDriver_ctx2LOC56Stdlib6ZArith6BinInt1Z3addC!yb@;bv_unsigned!yi>Z03!w\x3Mem7mem_inv!y/<4list!y,z4Step8rw_cellsK!tQA2I!zXxCells4cell00K!t0~!t0$5!uZ<3nat!~s/!sE71!tn~!tn%1!wJB1!~|~5munch!zF=prod00I!|5?0K!sdA1!}b=sub!}8@2!up~5wmono!|pyExec3evt!t+x6MState2MS!#9+~mkR!#6E@7Z_to_bv!#8C~:RM!sE$Rep4RATPK!#<7B!yGu6Common8PropExec7seg_rom!#;2~!#;2-8sp_facts!}Z25Logic3and00!|o<2le!s]82eq!s\>6modulo!}P@!#4Bx8RunConst4ATOP!{E~:munch_refl!t4~:wmono!t4}8StepFast;sf_evt_stepK!#GoC1!~7AD!~7&_obligation_1K!#G:?5Instr5instr08!sRHaluop0!s~B!#H:&4tree02!sSO1!#32C!sH3!|%,1C!#LBX:fetch_word!#<@<bool!#;z>!sF$2!tPZ8is_ecallI!wvM0!#L^ADecodeC:d!s-$_any!{3~ast8sf_congTK!uzY>!#Ph&result!x<=!uV%3Sem5alu64!#O^H4sextC!yQ78eq_trans!#9{~pExec8alu_addi!#J?|D!#M9&_!~m'add!um87f_equal!sC86eq_sym!#9b;9add_assoc!#7-}9stk_carveC4!tV&9micromega9SatDivModCZ_mod_nonneg!s,&I!sW5:ZM!s1';!uD%!t|$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#4L=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!#8^A1!sxA=!sx0C!z$<4find!#C~<of_nat!#D`9x!y,8!w%61!#5s;ind_r!#?0M7!sRHmsize04!#;xY<write_to_mem!#[7{2wa!t&|3le8!#=$~st@sf_install_store!#Do@6!#8{&!wWI6BvBase=Z_to_le_bytesI!#=JC4core00K!sOJ1!vA~!vA&!v9$8_direc!#>`,5Lists7ListDef6firstn!sE;5skipn!#=m|A!#a-&_cb_split!#8Z;3na!#baz!vU+=sf_addr_ztobv!#An~pExec9b_addsext!uM~ast6!uM$!z1~Fast7sf!#Qw}Cells;!y;'_ok!t5~8!t5'!{^}>!{^+bound!uC~:!t5%size!#d#<pow!#I1}!#mt%!#4?$_cbytes!#RK74Tru!#5qz!#3u1!tZ%!y]~ls5c!w;$!t/}7cell_at!t1~6!wt%!{o~!{o+writ!vL~s8!vL$up!|{y3TacA!yk%lb_of!~6&!#[;;length!tY~!tY$u!tY-!t9{5dfact!t,|?!#3<%tx_introK!t7{4ib!#PZ$!#4G53and!$%n3!#4b-0!v}}ib!#4Uz3Tac9!v}+!t1|6wds_okI!v@|wdesc!#}Oy!t/-1!v@|>!#lm$!#Oa$w!#>LyFrame;!#lq$!#6j|3Tac;stk!uC&!#58t!#Gj26v!#bX$!#N6C2w0!#P6@9bv_!#bB$!v8x!#{n%6w0_lit".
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
                        F (Z_to_bv 64 0x148f8) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (usp0 + -48)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 0x148cc) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RF_main_A ()) [] "#,FUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000S10p-0pB1000g0017S11g001ZS12g0028S13Q!s%1g002]S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%sg003BQ!tk$3nS1<!tb$!tZ&=O1S1>Q1;O2Q11Q12Q!t^%?O1S1@!sc%4SS1A!sD'6!s^%BO1!ux%S1Cg0055S1Dg006TS1Ef0g008;S1Fp,3sp0O1g009fS1Gg00:CS1HQ1:!sA&2S1Ig00:mS1J!vS1<!tr+KO1S1LO1S1MO1S1NO1S1OO2S1PO4g00;KS1QQ1Ef1O2g00<lS1RQ1BO1S1SQ!tl$=LS1TQ1Ef0Q1GQ1IQ!t:&!w;$UO1S1VO2S1Wg00>oS1Xg00?OS1Yg00A1S1Zg00BSS1[Q!s%7g00C2O1!s$1S1\f1O2Q1XQ!sm$CQS1]f?O1!s8%Q1]f@!s3/A!s3/B!s3/K!s3/L!s3/P!s3/Q!s3/R!w8$E3S1^Q1YO1O3!s$64Q1D!vT$Q!wn,Q1W!vq$ESS1_Q!v#$G4S1`g00GTS1aQ1aO2S1bg00H2S1cQ!s9$g00HRS1dQ!x9$HoS1eQ1UO1O2S1fQ!s>$Q1eQ!x#%gO2S1hO4Q1^Q1bO1O3S1if6f2O3g00IMS1jQ1Ef7f3O3Q!xF%4!xF$JnS1kQ1EfXg00LLS1lg00MkS1mfWg00OJS1nQ1:Q1WO2S1oQ!s4&eQ!}D4!s%4<Q17!x03!s$-2S1p!su%g00P!zr$qfOfNfM!t31!zm&rO2S1sfUfTfSfRfLfKfJfIfHfQfPfGfFfEfDfCfBfAf@f?f>f=f<OOf;!u$7<!s%1!s>/!s/%!}v$tO1S1uO1S1v!z?,wO1S1xO1S1yO1S1z!uG1{f:g00Q\S1|Q1;O1S1}f5g00R>S1~Q1EO1O7O3!~A%!s+;i202m'pB1120i212j8!s2$1g00Sgp,2rcp,2rl!ys%p,4argvp,4envpp,3VSPO6g00UXS20Q20g00V3S21!wyI!s%_<!s%O!xC%22O1S23O1S24O1!s$wQ1IO2Q21!|;'3!s%~!s%?U!t]%S25O1!s$n2O2!xR&OS26!#3;$Vi!uc'7O1S27O2S28g00WIS29O3Q20Q!yc$W!yc%O!#4X-!su$Q!sp$Q1G!#4q/e!|,-!s%5<!s54!|i+!s/%=O1S2:O1S2;O1S2<!uSF1S2=O2Q1IO3Q!{#T!tJ+5O1S2>O1S2?!t>C!v#0!s$'g00YJQ1if4O2Q1_!s0$f4O3g00[0Q1Ef5O2Q!#6\$5f5!s>$\VS2@Q1EfUQ1mfT!#40&PO2S2AQ1pQ1q!#4n%SfRfQfPfOfIfH!#4t%NfM!#4x4f;f:f9OOf8!#4~3<!wD-xO1S2B!uL02S2Cf7Q1}f6Q!#42%g00^@S2DQ1?!xF'<!vV1!s253!s>I!sA$!~'3S2E!s3/F!sD1O1S2G!s95Hg00^cS2IQ1?Q2HO2O3S2Jg00_VS2Kg00`BS2LQ2DQ1>Q1rQ2I!s/$eQ!ss$2O3!sA7F!sA-2Q1LO1S2M!s@$EO1S2NQ2IQ2MQ2N!t=%OO4S2P!vB$!y]$QQ1lg00`nS2RQ1;Q!s+@g00a[!#8T$2Sg00bHS2TQ1;f9O2Q2SO4Q!s5%GO2S2U!s8/JO2S2V!sr'S!s<&A!s]&S2W!sP'Q1pO2S2X!tK1!sW'MO2S2Y!sZ&Z!s;&!zC$[!sQ3=!t&+\O4!tV+TO2S2]!uV7!s^'E!s^+^!s8&RO2S2_!sN3?!sN+`!t++LO2S2a!s~9C!sV+b!s8&IO2S2c!sN3;!sN+dO4S2e!u3$1}!w_=!s_'F!s_+f!s8&SO2S2g!sN3@!sN+hO4S2i!w>'qO2S2j!t&9D!sZ+k!s8&OO2S2l!sN3<!sN+m!w;,Q1oO2S2n!u3?NO2S2o!sb&p!s;&QO2S2q!sQ3>!t2+rO4S2s!s=&KO2S2t!t+9B!sY+u!s8&HO2S2v!sN3:!sN+wO4!s$%!#4L5!~x'2BO1S2xO1S2y!~E+2S2z!#4J1O7g00bjS2{Q1AQ1@O1S2|!t@$@Q2!|#$}O2Q26Q2|g00cDS2~Q1EQ2!yH$}O3dQ2{g00dFS30g00dfS31O2S3!sZ$!s9$eFS33Q2JO1Q31!sW%!t9$`g00fFS34!#H]$35O1S36Q2TQ35Q1cQ!s?$Q2PQ2QO4O2S37!tW%36g00g2S38!s{&7O3dg00gcS39Q!#P9&iJS3:Q10Q1l!z\=!s+%wQ2v!~m&tQ2uO4Q2XQ2s!|G+UO2S3!sT+iQ2Y!s2'kQ2VQ2mO4S3<!{qG!#3|$S3=Q2]Q2WO4S3>Q!{=,^Q2[Q!~p00O2S3?!st:l!st&@Q2_Q2`O4S3AQ2aQ!}M%O4f9Q2zf8Q1}f7!x],O2i221tpB0122g00jRS3BQ2LQ2Ag00k:S3CQ2MQ1:Q2OO3O3S3DQ1og00keS3EQ1;Q3D!z4'GQ1PQ!#RP+uO1S3FO1S3GO1S3HO2S3IO2S3JQ1oQ!sc6H!t5$AO2Q3HO2O2Q3Jg00lCS3KQ2AQ2M!tR$g00mmS3LQ1P!sN%6g00o\S3MQ1aQ1!#K8%O1S3NQ3I!#Rz&GQ1O!s}&S3Og0109S3PQ1aQ3OQ3Ig010US3Q!sR$!sO$3O4O6O6O5g0118Q1Ef6!#O\%2=O2S3R!uc$[!s%~!s%~!s%D\!#>P33S!s95T!s95U!s95V!s95W!s95X!s95Y!s95Z!s95[f5g012]!wa$7O2S3\Q21Q29!#KC'29!s?$!s1'8O2!#OW-S3]!yO$^g013NS3^O1Q1RQ3^O1g014:Q1af1O2S3_g014XS3`Q1a!sB$56S3ag015ZS3b!s;'6ES3cg016dS3dQ3dg017DS3eg017dS3fQ1ag018OS3g!s1%92!tM$4O2S3hg019US3iQ1a!y~$O3g01:8Q!sS':_S3j!zt$hQ!sL%1OO2O3!s3'eQ!|{%kO2O3S3lO4g01;BS3mO7g01;bQ!tx&Q3eO2S3ng01<Df0f2Q2{Q30g01=6S3oO2S3p!#7Z&1=Vf0f!}G$oO!uH$>B!to$9f1O3O4S3qi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!#L]$21Q1df0!uk$!|v$Gf0!uR$Q3kO2S3r!w{$126f0Q1IO1S3si277__arith!s|$7i287__sat12!s7$8O7Q20!#[X%6Q3R!t#$Pg01>aS3tQ3[O1S3uO2S3v!vG$?AS3wQ1S!s%$TQ1Ef7Q3v!#\q&ZQ3[f0O2Q!#\o'S3xO4i294junk!uB$9!#Oz%!tC&7Q3RQ3vO4Q!s~28Q3vQ3xO4!s\'Q!#[M$W!#:?EdQ2c!#:?%aQ2b!#:?$3A!#8t'VO2S3y!sT&3>Q2o!#9H,t!#9H%!#:<D!#;K$S3zQ3;!#;N%!#:9'fQ2qQ2r!#:9$!#Ac:[!sg&{Q2gQ2hO4Q2YQ!#;`$O4f:Q2zf9Q1}f8!#:+,3f!vY'9!vY;;!vY4!sG2<!sG1!vx&[!vxF`Q!#I#%Q2[Q3=!#>9%!uM2g!uM&|Q3y!wE$!w?+ZO2S3}!v+:t!s]&~!sS&XO2S40Q2^O4Q!#I$+!sU+!xP%S41Q2lQ2W!wyIa!s[&2!t2&YO2S43Q2f!x'0!sU+V!sU&4!xP'!x<?]!v7&!t#$WO2S45Q2kO4Q!#Ft'3z!z%$h!#Ee'>Q2zf=Q1}f<!xQ3!wr'>!wr'Q3\Q!#7/&Q!#7&-Q3_Q!#6q%Q3a!#4m+cQ3d!s%$eQ3fQ1aQ!#5n2V!#6<%?[Q3lO4Q3mO7Q3nQ3q!#4S$!#4G$!#4>$!#46,!#Ys%f0!sh$Q3rO3!#4#$Q3s!#3m$!#3b$!sP'W!#3[$!#4U$46!tA$@BS47Q1aQ4!sJ%!ua$Af0!#3P/3!#3P-O4i2:1z!tV$:f1Q1Wf0O6!s`&@!t4$!sa-2!sa1Q!t;0!|L$BQ3Rf0!{i&:f7Q1Wf1O6!sD&AQ3RQ1WO4Q!#Xw$a!yl=!s+%^!{]'!{Z$Z!|#843!ye&8!y;&\O2S49Q41!|1-`O2S4:!yy:q!sg&;!sS&^O2S4<Q3~O4Q40!y|'@Q3;!}S$S4=!{{G_!zw/_O2S4>Q42O4S4?!{{,3{!sG&[O2S4@Q3z!{t@3}!ty&A!s]&]O2S4BQ44O4S4CQ45!sR'p!|H$f!{z'S4DfDQ2zfCQ1}fB!{}'Q!#[T8!#`h73!#[x?8O1S4!#[6-4!#[63!s$3S4GQ!#[-$4GO2O3S4Hg01@`S4Ig01ALS4J!#Zk54F!#[-0eQ14O1!sF-E!sF,!#['$!ts%!#a>$S4KO1S4L!#[8%4L!tG%MO4S4NQ2QQ1lQ!vI$!#_U4!#Qw/4O!vh$g01B8S4PfBg01C<S4QQ1GQ1WQ3tQ3ZO1S4RO2S4SO1S4Tg01DXS4Uf`O1O3S4V!#4K+S4WQ2{Q!#RQ'4HO2S4X!#RQ&Q!#RL%zO2Q4XO3dQ!#R7&Q33Q4H!#R2-!#Qr4!uO$O4O2S4Y!#Qr&Q38!s^%4Y!#B8$F5S4ZQ1E!tb'!uH$GdS4[!u~$oQ!#NN'4MO3O3S4\Q1\g01HIS4]Q1\!#M]$f`O2O2Q4VQ1CQ3:Q1`g01IFS4^Q1CO2S4_Q1cQ!s4$g01IoS4`!|S=!s+%f!#8R'45Q2p!~b%4C!|i+aO2S4!#3P&4?!~n$!|j'3y!|`&!}e;3|Q4:!#3`%!}J'4;Q!#3E,!}@:4@!}@&bQ!#31,!~x%O4fEQ!vW%2z!y`&2QO2S4cO3fDQ1}O5f0O4O2i2;1xpB012;!vL$0Q4WO2S4dg01JXS4e!#6R$!#7,/Zg01LGS4fQ1BQ3Zf4O3!#{b&Q1ZQ1\Q!sA%!wd$LfS4g!sO-3O2S4h!#7k,3S4iQ3ZQ4hQ4\f`g01MDS4j!tF6[!#j%$!#EZ'4kQ!sa%1\f1Q3pQ2{Q1R!sD$Q4iO2S4lO:!#Y\&YO1!wu$YQ4h!#F%${g01O0S4mQ1\O2S4ng01OOS4oQ4\!$#?0!}u%!#~T%S4pO1S4qO2S4rQ4S!#T~%4\!#T~,W!~6$S4sO2S4t!s?&4rO2!sS7H!{F%O2S4u!~n%2Q4tg01Q;S4vQ1oQ2M!{Z$Q3L!t%'O6Q!#UL'3NQ4s!#UD,V!sk&S4wQ!#U?$4wQ4sQ!#U:%!sE$!#U:%g01RfS4xQ1IQ4qQ1VQ3Z!vO$aQ4qO2O5O5O<g01TKS4yQ4dO1O;Q!wb-!wH5!#MN%V1S4zQ4k!sB%O3Q3oO3eQ4lQ26!wj-g01WXS4{!sP-O3eO:!#>=%!t2%iO4g01Y<S4|Q1EfC!zK2Q!zF+5!zF<Q!zA+5!zA%!z>1}f0O5!#tN$Q29!$#Y$4~Q21!#6J'g01ZeS50Q4}!#6~$g01\KQ1rQ1e!$,O$51O2S5!#qp%1\hS53Q1EfDQ4TQ1]fb!#5#%^WS54g01_3S55!sG%!uE;6!uEF6!|`&56!uH057Q3ZQ56g01`_S58!tP&O1f1!{v556O2S59!#7?$!sA&g01b@S5:Q!sp$O2Q59O3eQ2{Q4mQ58Q56O1O2O:O7!$'[$Q4P!ua$g01ccS5;!t?+O3!v-$eES5<Q1EfE!ue<7!ueF7!ue'=!ue1>!ue$=Q1]fcO1!#U%$!u[2=O2S5?!u[0Q5:Q!sa$O2Q5?!uV1=O1O2Q54O;!zJ%Q4PfEQ4TQ!uR%c!uR%Q1Wg01fnS5@!sp%!sB'3!zr$hRS5A!yW$uQ4R!y]%j=S5BQ1B!so&d!ye%!u'$3pO6!zA&4SO2S5Cg01j]S5D!sj/Q!se/e!se'S5Ef3!sh+1GQ4SQ5EO2Q52O2!~e&!#3%/R!#3n$S!~u-RO3O4S5Fg01lHS5G!#I_%4SQ4rO3S5HO1S5IQ1|Q1bO1S5J!vg$!s1$Kg01mgS5L!sx$!tr1h!tr,MQ1Ig01oPS5N!w_$!#3n$S5O!s4&1OO2S5P!t2$aO1!s-+5JO5S5Qf3f2g0210S5RQ5H!#~r/4SQ5MO2S5SQ1PO3S5TQ20g021KS5UQ20Q5UQ5UO2S5VO2S5WO2f1Q5RQ5TQ5WQ3E!sm,1eQ16O1S5XO2!s9$rQ5XO2S5Y!va,4q!s:$O2S5Z!#71&!s%%Gf0!sA$!#h#$S5[!v_%f1O6!wN&5ZQ5Y!w>&!sn%3O4O6S5\!t^$UQ5VQ54!s2'U!s2$4O4S5]O4S5^O4O4g021gS5_!si$SQ5SQ5QO4eO7g023FS5`!v,%Q1I!s?$Q!zE1!we0i!z@+7!yV%5CQ!z0>j!x<,af8!z03a!z0'5FQ5IQ5JQ5KQ!y+8m!sn,b!tu%f3f2Q!xF9bO2S5c!xF&dQ!x'-dQ5WQ5\Q!v5%Q!v0,c!v0'Q!v'&b!v',R!t/-fQ1WO3S5e!s:-h!t8&fQ!yB%gO2!wN$RQ5eQ5g!#;h%1WO!t~%fQ5V!s:'PO2Q5]!tZ%!wn%4!$/=$iQ1Xg026IS5hg027j!{X'VO2Q!{X5!$;X$5hO1O3S5iO3S5jeS5kQ5jg029KS5lQ1ifQfQ!uS$!vq$oO1O1S5m!u_%Q5if1f0fLQ3pO<!$+p%QQ4PfQQ4TQ5mO3O3g02;3S5nQ1EfRfR!#57+p!sr%ofLO6!$,<%RQ4P!sI&o!sb&<ZS5pQ1EfS!#S^$!tZ,q!sf%q!xI+AO:!#T2$Q4PfS!sl$qO3!#T='4PfT!tL,r!#6]&C!vv$Cf0O2S5r!wf$Cf0Q4PfU!sT,s!#9_%3!#U'%u!#IGA!#TV'gO2S5s!#S+-jO2S5t!#H3,!#\G%5u!#UP7!s[%mO2S5!#ak%5w!s;&pO2S5x!sp-B!sG&y!#Uk,tO2S5z!#IV8!sH%e!#{3&5!#TV&rO2S5|!t#->!sG&}!s}+lO2S5~!sw9cO!$+3/iO2Q4bO4S60!#VQF!sZ$f!si1sO2S61!t_-:!sD$O4S62Q!$$::d!uN'63!s8&oO2S64!sm-9!sG&5!#Lu?!sc%n!su+6!s8&qO2S67!su-<!td+!xm'kO2S69!sw9b!sw+:!s8&hO2S6;Q4A!#Wx'6<fXQ4OfWQ1}f1!#WxS!s;+!#Wx64KO!#UB&1S6=!s3,!s$9S6>!#Wp%6>O2O3S6?Q4IQ!#Wf7!st$!#Wf+5X!sA&!#W1$!#W\%51!#WG%5!sR$S6@O4S6A!#WG%!up$!$Ev72xO1S6!$7p+2S6C!v?$Q4Pf1Q!#WE/YO1S6DO2S6EO1S6FQ4U!~&$3S6G!#W@,6H!#W@/6?O2S6I!#W@14OO2Q6I!#W@26?!#W@@!uH$O4O2S6J!#W@-!s^$6JO3dQ!#W;01Q!#W646@O3O3S6KQ1\Q!#W1-sO2O2Q6G!#W1%!#Vy,Q!#VtC4AQ6;!|u%69Q6:!#4-$68!},+uO2S6L!sT&62Q5!$/O&63Q5tQ!|E%!~0D!#5U&5zQ5!#oP/5{Q5xQ!#4\&!}3:64!|3&MQ5|Q5}O4Q5~Q!#3Q$O4fY!vK&4OQ4cO3fX!#Vw,!#Vr/6HO2S6NQ!#Vm$1!#JB0Y!#JB&!s/+ZfHO3S6O!#JPCYQ!sK$3O2S6P!$Ro+tO1!#VE,6Q!x,%R!sV$PQ6Kfs!#RC%!tX2ZQ6!y}$QO3S6SQ!sX%1\f@!#V{16RO2S6T!#V{66P!#HF$nQ4oQ6KQ!#Vf+9O1S6UO2S6VQ6E!#V#%6K!#VT/5!|_$WO2S6!}6'6V!#VT'!sS/4u!}p%2Q6XQ!#VD'6@!#VD'!sD$!#VD06W!#JA/!sf%S6Y!#F5%6YQ6W!#JM+51!#VD&Q!#V?$6UQ1VQ3Y!#AA%6U!#V?&Q4yQ6N!#V:,!vu$!v_5!}k$4zQ6S!s=%!#V5'6T!#V5-6RQ4{!sK-!#V0-!t$%RO4Q!#V'$2!yaEIO3S6Z!yaGZ!#V:&!y^'u!y^/!y[%[!#VI&!#V>0Q50Q6[!#5h$Q!#U|$Q!#Uw$3Q6F!sr&fCQ54Q!#Um$3!u/EJO3S6\!u/G\!{j']!u2,v!u25^!sS$]Q!#V-$uO!#V-96]O2S6_!#SQ3!sf$O2Q6_!#SQ/6]!#V%4!uk$!#CC$!t5$!u;$!#Uw$4!uoEKO3S6`!uoG`!uo'a!uo,w!uo5b!sS$a!v5&!#V=66aO2S6c!uj5b!uj&c!uj1a!#V=54!uk,!$Z6$!xR$5@!sk%!s='3!#Nl-6D!#MM2w!yZ%!#V-26EO2S6d!#Nw+!s`5x!s`'S6e!#V%06EQ6e!#V%<6D!#3N$E!~Z,6DO3O4S6fQ!#U|'6EQ6VO3S6gO1S6h!#Oa+6E!tX3{!tX,iQ1IQ!#Ub'!#5U$jQ5O!#UW86k!#P2&6g!#P2/6EQ6iO2S6l!#WQ$6m!#P2,!s3$!#U7+6EQ!#U/&6V!#U/$6n!ug,6U!#U/&6o!#U/+5[!uW%!#Tt,6oQ6n!v1&!s[%!#Tt$6p!#QC06EQ6lQ6k!#QC'!t{$!s@$k!xZA|!xZ+!#TH%!xOA}!vu,q!#TH06EQ6q!xO'6fQ!we@p+01A!sq,r!tx%!w?>rO2S6s!w?&t!w?/tQ5WQ!v-7s!v-3r!v-,kQ5jQ!#R<$ef@!wu$!te'C!#Fi$u!sS%!#R?&C!#R?-eQ4Pf@Q6FQ6uO3O3Q!#R:$ffA!}4+p+01D!sp%vfC!#R='fQ4P!sL%6v!s`%pQ!$#6%Q1W!tV0E!sd%w!v9+C!#R;-B!sj$w!#R;0C!tM0F!~^'CQ!#R40D!sM0!$V\$!#R7'p+01J!#DeA!#Q6'{O2S6x!#Nf-~O2S6y!#CC,L!#CC%z!#R:<p+01BO2S6{!sR&|!s>,EO2S6}!sv-7!sJ&~!#R@+p+01IO2S70!#Do8!th%y!#N'&71!s],GO2S72!t,-1!sJ&3!t'/AO2S74!s}9w!#Q^0}O2Q6MO4S75!#RIKz!si0p+01HO2S76!sN,5z!#Pf&77!#RL;x!uW+8!sp,DO2S79!sp-!wt%S7:!#ROD!{t%!s{';!s;,FO2S7<!s{-|!tm+=!sL,@O2S7>!tz9v!s}+?!s8&|O2S7@Q66!#RX'7AflQ6Cfk!#RXX!$jo-!s8%wO1S7!$a60!s$6S7C!#RD%7CO2O3S7D!#RD;!st$!$'+/2>!$'+-1v!sF,!$'+$4pO1S7E!#RV%7E!t0%FO4S7G!#RV%!un$!$&w4!#RN/7H!v5$!#RN5XO1S7!{t$JO1S7KQ4U!~D'3S7L!#RQ,7M!#RQ/7!yA$N!#RQ16CO2Q7N!#RQ27D!#RQ@!uC$O4O2S7O!#RQ-!s^$7O!#RQH7FO3O3S7P!#RQ1!}o&O2Q7L!#RTV66Q7!$$f$Q7>Q7?!#4H$7=!}8/JO2S7Q!sW&77Q6{!s2'8Q6yQ!|M%!~>D!#5r&70Q!#5W$!}q'71Q6}Q!#4s&!};:7!#]3%7RQ72Q73O4Q74Q!#3_$O4fm!vQ&6C!#RW$l!#RW:7MO2S7S!#RW8X!#Fq&X!#G'5\!wG%T!#G,CXQ!sK$3O2S7U!#G,'!#4y$1!s60I!#G@0S7V!s,%W!sk$UQ7P!xM$!#Rz8YQ7TO2Q7VO3S7XQ!s[%!#Rz57WO2S7Y!#Rz67U!#Rz,7P!#Br&JQ4KO1S7ZO2S7[Q7J!#RM%7P!#Rz/7EO2S7\O2S7]!s?&7[!#Rz'!sS/4u!~<%2Q7]!#Rz+7F!#Rz'!sD$!#Rz07\!#G:/!sf%S7^!#D;%7^Q7\!#GF+7E!#Rz17ZQ1VQ3X!#Rz%7Z!#Rz-7S!#Rz2!v_5!#Rz&7X!s=%!#Rz'7Y!#Rz-7WQ4{!sK-!#Rz37W!#Rz:!z+@]!xx%_!z+G_O!#S,0!yq+!s6-J!#NC2O3S7`!#SB<7`!#6\$!#SB27K!t/,!#SE=!uR@^!tL%a!uRGa!|X'b!uE5!s6-K!uU7c!sh$b!#Se$!u&&!#Sh87bO2S7d!#P|3!si$O2Q7d!#P|/7b!#Sh67K!#Dw+!t8$!#Sk<!v=@!x=$S7e!v=Ge!v='f!v,5!s6-L!v=7g!sh$f!vp,!#T667fO2S7h!v85g!v8&h!v81f!#T67!v9/J!v9%Q!#T9$!tT%!s@,!#T</7I!#MA5!#kn$!#T?37JO2S7i!#Nn+!sc8L!sc'S7j!#TB07JQ7j!#TB<7I!#4n$J!#3z,IO3O4S7k!#TB+7JQ7[O3S7lO1S7m!#O[+7J!t[6O!t[,n!#TE/!#6x$oQ6j!#TE87p!#P+&7l!#P+/7JQ7nO2S7q!#Ur$7r!#P+,!s3$!#TE+7J!#TE'7[!#TE$7!$:4,7Z!#TE&7t!#TE/!uZ$!#TE,7tQ7!$:J&!s[%!#TE$7u!#Q=07JQ7qQ7p!#Q='!t{$!s@$p!xcDP!xc+!#TH%!xXDQ!v{,v!#TK07JQ7v!xX'7kQ!wnDT!sq,w!t~%!wE>wO2S7x!wE&y!wE/yQ5WQ!v47x!v43w!v4,!#TK,yf@!w{$!te'V!#Hp$z!sS%!#TK7y!#TK$7KQ7zO!#TK+zfA!}I0W!sp%{!#TK,z!#TK$7KQ7{O!#TK4!tV/X!sd%|!v9+!#TK17KQ7|!#TK2!tM/Y!sg%}!#TN8!sP/Z!sP%~O!#TQ/^!#FbB!#SJ,PO2S80!#Pq1SO2S8!#|?,7Q!#EC$82!#TW@VO2S8!$VJ%8!sv-YO2S85!sv-!#{Q$S86!#TW0]O2S87!#Fo8!sK+N!#P,&8!#R%,[O2S8!#R%,76!sJ&:!t-/UO2S8!t$=L!#Sr3RO2Q7RO4S8<!#T`Jp+01O!so4\O2S8=!tn-0!#Rt&8>!#Tc:p+01M!uc+?!s;,XO2S8@!sT,6!$Wy%8A!#TfHW!s{+B!s;,ZO2S8C!tp-2!tp+D!sL,TO2S8E!t$<K!t$+F!s;,QO2S8GQ7;!#Tl'8Hp+01AQ7!s-$@!$$L[<!$$L;!s5&LO1S8IO1S8!#<T$!#Ts$8!$$i,!s$9S8L!#U>%8!$X,$8M!#U>;!st$!#U>0?!#U>-!tI$!#U>,g!#U6%1g!t$%NO4S8O!#U6%!v8'!$$i5!s%%yO1S8PO1S8Q!t}+2S8R!vg'!#UL5WO1S8!~1$TO1S8U!#UL%WO1O3S8!$Y9-8!$Y908MO2S8!$Y927HO2Q8!$Y938M!#UL@!uY$O4O2S8!$Y9/!s^$8Y!#ULH8NO3O3S8Z!#UL5WO2O2Q8V!#ULV7;Q8G!}i%8EQ8F!#5=$8D!}y/^O2S8!%7f&8>Q8!$Xs&8?Q81Q!}3%!#3&C!#6j&87Q!#6L$!~Z'88Q85Q!#5h&!}y:8!$Y%%8\Q89Q8:O4Q8;Q!#4K$O4p+01B!vT&7HQ4cO3!yd&!#UR88WO2S8]!#UR8W!#HO&W!#Hj>p!#Gc%8^!#HlCWQ!sK$3O2S8_!#H\/[!#Hl1\!s62]!#v/38`!s,%a!s}$_Q8Z!xp$!#Uo8XQ8^O2Q8`O3S8bQ!s[%!#Uo58aO2S8c!#Uo68_!#Uo,8Z!#DD%3HO2S8dQ8T!#U:%8Z!#Ug/1gO2S8eO2S8f!s?&8d!#Ug'!sS/4u!~m%2Q8f!#Ug+8N!#Ug'!sD$!#Ug08e!#H_/!sf%S8g!#E]%8gQ8e!#Hk+1g!#Ug13HQ1VQ3W!#Ug%3H!#Ug-8]!#Ug2!vW5!#Ug&8b!s=%!#Ug'8c!#Ug-8aQ4{!sK-!#Ug38a!#Ug:!zAIq!y&'h!zAGhO!#Ur4!z-8!s6-^!#P<4O3S8i!#V+<8!$KZ%!#V+28U!#Ci+!#V+=!uoIr!tW'j!uoGj!}2'k!ubE!s6-_!ur9l!sz$k!#VI+YO!#VI98kO2S8m!#S73!si$O2Q8m!#S7/8k!#VI68UQ7}!#V=<!vNIs!u3'n!vNGn!vN'o!v>E!s6-`!vN9p!sz$o!#I,+!#VZ68oO2S8q!vI5p!vI&q!vI1o!#VZ78UQ7~!#VN'!tH%!#JL+!#VN/8S!#OD5!$2C%!#VN28TO2S8r!#Pt+!sc8\!sc'S8s!#VN08TQ8s!#VN<8S!#5U$T!#4a+8SO3O4S8t!#VN+8TQ8dO3S8uO1S8v!#Q^+8T!t[6_!t[,w!#VN/!#7_$xQ7o!#VN88y!#R/&8u!#R//8TQ8wO2S8z!#W~$8{!#R/,!s3$!#VN+8T!#VN'8d!#VN$8|!uj,3H!#VN&8}!#VN/!uZ$!#VN,8}Q8|!v4&!s[%!#VN$8~!#S@08TQ8zQ8y!#S@'!t{$!s@$y!xcD`!xc+!#VN%!xXDa!v{+90!#VN08TQ90!xX'8tQ!wnD!$ay'S91!t~%!wE=91O2S92!wE%93!wE-!s3$Q!v4692!v42!t4'!#VN0p+01Nf@!w~$!th'fO1O1S94!sV%!#VQ6!s\$!#VT$8UQ94O!#VT'p+01OfAQ8U!sv,g!sv%5!#VW+!sL$!#VZ$8UQ95O!#VZ4!t_/h!sg%6!vE+!#VZ18UQ96!#VZ2!tP/!#:7$!#VW7!sM/!$^c$!#VT-22!#GjA!#UG-dO2S97!#Rb1gO2S98!#FK,!%8t%99!#VT@jO2S9!$TA$S9!$#P,mO2S9!$#P,8C!sJ&=!#VT/2!yH$>!#Gw8!ss+!$S5'9!#So,oO2S9!#So,8=!sJ&A!uN/iO2S9B!t$<`!#Uc3fO2Q8\O4S9C!#VTNc!so320O2S9D!tn-7!#Tb&9E!#VT>a!uc+!#TU,lO2S9G!ss-5!sJ&H!#VTHk!s{+I!s;,nO2S9J!s{-9!tp+K!sL,hO2S9L!t$<_!t$+M!s;,eO2S9NQ8B!#VT'9Op+01UQ!#Rk$T!$+H[!$Wz<1<Q8IO1S9P!#T&'1S9!#T7+!s$:S9R!#VL%9RO2O3S9S!#VL;!st$!%0j0<Q2>O1!#VQ-!tN$!$+i/3FO1S9T!#VY%9T!t5%UO4S9V!#VY%!v='!$+l4!#VI/9W!v\'!#VI5VO1S9XO2S9YO1S9Z!#VI%jO1O3S9[!#VI,9\!#VI/9SO2S9]!#VI18RO2Q9]!#VI29S!#VI@!uI$O4O2S9^!#VI-!s^$9^!#VIH9UO3O3S9_!#VI5jO2O2Q9[!#VIV8BQ9N!}^%9LQ9M!#52$9K!}n/2O2S9!so'9EQ9!%;]&9FQ98Q!}$%!~wD!#6_&9>Q!#6A$!~O'9?Q9<Q!#5]&!}n:9!#X>$S9aQ9@Q9AO4Q9BQ!#4@$!#VI$V!vT&8R!#VI'U!#VI:9\O2S9b!#VI8V!#HR&V!#HvFp+01E!#G`'9c!#H{CVQ!sK$3O2S9d!#H[/k!#Hk1o!s6120!s621!#I34S9e!s,%f!t7$dQ9_!y8$!#Vi8WQ9cO2Q9eO3S9gQ!s[%!#Vi59fO2S9h!#Vi69d!#Vi,9_!#D_&!%1>-:O1S9i!#3`$jO1S9kO2S9lQ9Y!#VY%9_!#W-/9TO2S9mO2S9n!s?&9l!#W-'!sS/4u!#3B$2Q9n!#W-+9U!#W-'!sD$!#W-09m!#I?/!sf%S9o!#F=%9oQ9m!#IK+9T!#W-19kQ1VQ3!$t-&9k!#W--9b!#W-2!vt5!#W-&9g!s=%!#W-'9h!#W--9fQ4{!sK-!#W-39f!#W-:!z~UF!yU,p!z~G!#_,$!#W<0l!zkG!s6-2!#Q06O3S9q!#WN<9q!#8D$!#WN29Z!tS,!#WN=!v7UG!te,r!v7G!#X2$2S9s!v:0m!v&G!s6-3!v:;t!t4$s!#Wn+lO!#Wn99sO2S9u!#TK3!si$O2Q9u!#TK/9s!#Wn69Z!#H1+!t8$!#Wz<!vzUH!uM,v!vzGv!vz'w!vz0n!vjG!s6-4!vz;x!t4$w!wy,!#XB69wO2S9y!vu5x!vu&y!vu1w!#XB7!vv/!%&v$!#XN&!tT%!s@,!#XN/9X!#QD5n!{y%!#XN29YO2S9z!#Rt+!sc8o!sc'S9{!#XN09YQ9{!#XN<9X!#6u$Y!#6%,XO3O4S9|!#XN+9YQ9lO3S9}O1S9~!#S^+9Y!t[5!%C6%2O1S:0!#XN/9kO2S:1Q8x!#XN8:2!#T/&9}!#T//9YQ:0O2S:3!#Y~$:4!#T/,!s3$!#XN+9Y!#XN'9l!#XN$:5!uj,9k!#XN&:6!#XN/!uZ$!#XN,:6Q:5!v4&!s[%!#XN$:7!#U@09YQ:3Q:2!#U@'!t{$Q1I!s:$!xcA23!xc+!#XN%!xXC!&08%!v{$8!#XN09YQ:8!xX'9|Q!wnD7O1O1S:9!st%:!u%%!wH>:O2S:;!wH&<!wH/<Q5WQ!v77;!v73:!v7,!#XQ0bf@!x%$!tk'9!tk%=!sV%!#XQ:b!#XQ$9ZQ:=O!#XQ/cfA!}U/2:!sv%>!#XQ0c!#XQ$9ZQ:>O!#XQ4!t_/;!sg%?!vE+!#XQ19ZQ:?!#XQ2!tP/<!#3#&!#XQ4!sM/=!t6%@O!#XT/F!#IuA!#WG,28O2S:A!#Tb1;O2S:B!#HV,`!#HV$:C!#XT?2>O2S:D!sR&E!s>,AO2S:F!sv-J!sJ&G!#XT0EO2S:H!#J&8!sK+6!#Sp&:!#Tr+2CO2S:!#Tr,9!tT'!#LB/=O2S:!#Tr;24!#Wc3:O2Q9aO4S:M!#XTM!%wt$!so0DO2S:N!tn->!#Vb&:O!#XT=25!uc+P!s;,@O2S:Q!ss-!$3q%:R!#XTG2!&6-':!s;-BO2S:T!s{-@!tp+U!sL,<O2S:V!t$<3!t$+W!s;,9O2S:XQ9I!#XT':Yp+01iQ!#Tv$h!%1Pu!s8,!$/n%S:ZO1S:!#mO$!s6$!&#&3!s$3S:]!#Xa%:]O2O3S:^!#Xa;!st$!#Xa0u!#X\-:Z!#X\218O1S:_!#X\%:_!t0%`O4S:a!#X\%!vE'!%1z78PO1S:b!t}+2S:c!vl'!#Xd5UO1S:dO2S:eO1S:f!#Xd$25O1O3S:g!#Xd,:h!#Xd/:^O2S:i!#Xd19WO2Q:i!#Xd2:^!#Xd@!uQ$O4O2S:j!#Xd-!s^$:j!#XdH:!$&7$:k!#Xd425O2O2Q:g!#XdV9IQ:X!}n%:VQ:W!#5B$:U!}~/FO2S:!%wO&:OQ:!#c`&:PQ:BQ!}8%!#3/C!#6o&:HQ!#6Q$!~_':IQ:FQ!#5m&!}~::!$@8%:mQ:JQ:KO4Q:LQ!#4P$!#Xd$j!vT&9W!#Xd'i!#Xd::hO2S:n!#Xd8U!#I3&U!#I`SY!#H5,:o!#IbCUQ!sK$3O2S:p!#I2/>!#IB1?!s62C!s62D!s62E!#Ir6S:q!s,%r!tI$pQ:k!yU$!#Y%8VQ:oO2Q:qO3S:sQ!s[%!#Y%5:rO2S:t!#Y%6:p!#Y%,:kQ!#Y%/N!#3u$uO2S:vQ:e!#XD%:k!#Xq/:_O2S:wO2S:x!s?&:v!#Xq'!sS/4u!#3W$2Q:x!#Xq+:`!#Xq'!sD$!#Xq0:w!#Ib/!sf%S:y!#F`&yQ:w!#In+:_!#Xq1:uQ1VQ3U!#Xq%:u!#Xq-:n!#Xq2!vd5!#Xq&:s!s=%!#Xq':t!#Xq-:rQ4{!sK-!#Xq3:r!#Xq:!{3^Z!yP/z!{3Gz!{3%!zx@@!zxG!s6-F!#Q|8O3S:{!#Y6<:!%+8%!#Y62:f!#IQ+!#Y6=!vT^[!tp/|!vTG|!vT%S:}!vG@A!vGG!s6-G!vW=~!tF$}!#YS'!#LW$!#YS6:}O2S;0!#U\3!si$O2Q;0!#U\/:}!#YS6:fQ:9!#YG<!w3^\!uL-;1!w3F!sK$3O2S;2!v{@B!v{G!s6-H!w3<;3!tF$2!sO&8!#Yd8;2O2S;4!w-4!sd$O2Q;4!w-0;2!#Yd7:f!#M<+8!{g$!#Yd&!tT%!s@,!#Yd/:d!#RZ+:=!#YX4:eO2S;5!#S~+!sW0>O2O1S;6!#YL0:eQ;6!#YL<:!#jk$:!$@W,:dO3O4S;7!#YL+:eQ:vO3S;8O1S;9!#T\+:e!tO-@!tO%:!#Y@/:uO2S;;Q:1!#Y@8;<!#Tv&;8!#Tv/:eQ;:O2S;=!#Zp$;>!#Tv,!s3$!#Y@+:e!#Y@':v!#Y@$;?!u^,:u!#Y@&;@!#Y@/!uN$!#Y@,;@Q;?!v$&!s[%!#Y@$;A!#V/0:eQ;=Q;<!#V/'!t{$Q1I!s:$!x?9!y#+>!#5h$!#Y@+!x@;!sX+?!sX'S;B!#Y@0:eQ;B!xL';7Q!wb;!sq+B!sq,C!t~%!wE>CO2S;D!wE&E!wE/EQ5WQ!v47D!v43C!v4,!#Y=/26f@!w~$!th'!%6n$;F!sV%!#Y=926!#Y=$:fQ;FO!#Y=-27fA!}-0!%7$$;G!#Y=/27!#Y=$:fQ;GO!#Y=4!t_/F!sg%H!vE+!#Y=1:fQ;H!#Y=2!tP/!%7B%!#Y=6!sM/H!sM%!#Y:-Z!#JKA!#X,-LO2S;I!#UH1OO2S;!#W8,:!&Wg%;K!#Y:@RO2S;!%8C%;!$+z+2UO2S;!#V@,:T!sJ&O!#Y:0YO2S;P!#JX8!sK+J!#TV&;Q!s;,WO2S;R!t0-!#~a$S;!uN0QO2S;T!t$<H!#XI3NO2Q:mO4S;U!#Y:NK!so4XO2S;!&i/,:H!#WH&;W!#Y:>I!uc+X!s;,TO2S;Y!ss-F!sJ&Z!#Y:HS!s{+[!s;,VO2S;\!s{-J!tp+]!sL,PO2S;^!t$<G!t$+_!s;,MO2S;`Q:S!#Y:';ap+02=Q:cp+02<!%82j!sS2tO1S;!#Vc+1S;c!s3,!s$9S;d!#Y,%;dO2O3S;e!#Y,;!st$!#Y,/;bO1S;f!sI&;f!#Y'1MO1S;!$b<&;!$b<$;hO4S;i!#Y'%!v6'!$2a4!#X{/;j!vU'!#X{5TO1S;kO2S;lO1S;m!#X{%HO1O3S;n!#X{,;o!#X{/;eO2S;p!#X{1:cO2Q;p!#X{2;e!#X{@!uI$O4O2S;q!#X{-!s^$;q!#X{H;h!#BY$r!#X{5!&bd$;n!#X{V:SQ;!#g<$Q;^Q;_!#5'$;]!}g/ZO2S;s!sW&;WQ;!#eQ&;XQ;JQ!|y%!~pD!#6X&;PQ!#6:$!~H';QQ;NQ!#5V&!}g:;!&tQ%;tQ;RQ;!so$TQ!#49$O4p+02>!vT&:c!#X{&2=!#X{:;oO2S;u!#X{8T!#H^&T!#I<\m!#GW0!#{jDTQ;!#{j&;!#{j/2!%2+12R!s62S!s62W!s62X!s62Y!#IN8S;x!s,%y!t[$wQ;r!yr$!#Y@8UQ;vO2Q;xO3S;zQ!s[%!#Y@5;yO2S;{!#Y@6;w!#Y@,;r!#E:&JQ:[O1S;|O2S;}Q;l!#Xf%;r!#Y;/;gO2S;~O2S<0!s?&;}!#Y;'!sS/4u!#3g$2Q<0!#Y;+;h!#Y;';!$c64;~!#IQ/!sf%S<1!#F[%<1Q;~!#I]+;!$c62;|Q1VQ3T!#Y;%;|!#Y;-;u!#Y;2!v_5!#Y;&;z!s=%!#Y;';{!#Y;-;yQ4{!sK-!#Y;3;y!#Y;:!{Kgn!yV0<2!{KF!sK$!#YF2J!{8BT!{8G!s6-Z!#Qp:O3S<3!#YX<<!#}0%!#YX2;m!tw,!#YX=!vqgo!t{14!vqG!&Hw&<5!u|0K!vdBU!vdG!s6-[!vt?6!tX$5!#Yu+JO!#Yu9<5O2S<7!#Um3!si$O2Q<7!#Um/<5!#Yu6;m!#Ik+!%9J%!#Z%:!w\f20!uc18!w\G8!w\'9!vd0L!wLBV!wLG!s6-\!w\?:!tX$9!y#,!#ZF6<9O2S<;!wW5:!wW&;!wW19!#ZF7!wX/!#wQ$!#ZF&!tT%!s@,!#ZF/;k!#S`5!%=?'!#ZR0;lO2S<<!#U8+!sc8M!sc'S<=!#Z^0;lQ<=!#Z^<;k!#A}$l!#8#,kO3O4S<>!#Z^+;lQ;}O3S<?O1S<@!#Uz+;l!t[6!%:Y'S<A!#Zj/;|O2S<BQ;;!#Zj8<C!#VK&<?!#VK/;lQ<AO2S<D!#\6$<!#VK-!s3$!#Zj+;l!#Zj';}!#Zj$<F!uj,;|!#Zj&<G!#Zj/!uZ$!#Zj,<GQ<F!v4&!s[%!#Zj$<H!#W\0;lQ<DQ<C!#W\'!t{$Q1I!s:$!xcB!%=J'!#Zj&!xXDR!v{,I!#Zj0;lQ<I!xX'<>Q!wnDU!sq,J!t~%!wE>JO2S<K!wE&L!wE/LQ5WQ!v47K!v43J!v4,!#Zj0Jf@!w~$!th'!%=5$<M!sV%!#Zj:J!#Zj$;mQ<MO!#Zj/KfA!}R0!%=G$<N!#Zj0K!#Zj$;mQ<NO!#Zj4!t_/Y!sg%O!vE+!#Zj1;mQ<O!#Zj2!tP/Z!~|'!#Zj4!sM/!$'h$!#Zj/n!#L:A!#Y]-`O2S<P!#Vx1cO2S<!$0?,;!&0^$S<R!#Zj@fO2S<S!sR&T!s>,iO2S<U!sv-\!sJ&V!#Zj0mO2S<W!#LG8!sK+^!#V-&<!#X,,kO2S<!#X,,;!&uc%<Z!t-/eO2S<[!t$<\!#Yy3bO2Q;tO4S<\!#ZjN_!so4lO2S<]!tn-P!#Xx&<^!#Zj>]!uc+!#Xk,hO2S<`!ss-!#]O%<a!#ZjHg!s{+b!s;,jO2S<!'CY,;R!tp+d!sL,dO2S<e!t$<[!t$+f!s;,aO2S<gQ;[!#Zj'<hp+02QQ!#W;$P!%>&o9!$oM$1S<!$o}$!s$>S<j!#ZX%<jO2O3S<k!#ZX;!st$!#ZX/9iO1S<l!sI&<l!#ZX,27!#ZP%27!s~%mO4S<n!#ZP%!ut'!%=f8zO1S<o!ts+2S<p!vC'!#ZX5SO1S<qO2S<rO1S<s!#ZX%[O1O3S<t!#ZX,<u!#ZX/<!|@$v!#ZX1;jO2Q<v!#ZX2<k!#ZX@!uQ$O4O2S<w!#ZX-!s^$<w!#ZXH<m!#Bk$x!#ZX5[!#QN$t!#ZXV;[Q<!&{4%<eQ<f!#4q$<d!}U/nO2S<!%y|&<^Q<S!s2'_Q<QQ!|g%!~^D!#6F&<WQ!#6$$!~6'<XQ<UQ!#5D&!}U:<!$Dc%<zQ<YQ<ZO4Q<[Q!#4#$!#ZX$R!vT&;j!#ZX'Q!#ZX:<uO2S<{!#ZX8S!#I+&S!#IkeA!#Gt2!$%0DSQ<!$%0&<}!#Hu4!s6-!%4912f!s62g!s62!$gD12!$_W2m!#I}:S<~!s,$=0!tm$}Q<x!z7$!#Zu8TQ<|O2Q<~O3S=1Q!s[%!#Zu5=0O2S=2!#Zu6<}!#Zu,<x!#EE&JQ13Q4!&WO$=3O2S=4Q<r!#ZM%<x!#Zz/27O2S=5O2S=6!s?&=4!#Zz'!sS/4u!#49$2Q=6!#Zz+<m!#Zz'!sD$!#Zz0=5!#Im/!sf%S=7!#Fk%=7Q=5!#Iy+27!#Zz1=3Q1VQ3S!#Zz%=3!#Zz-<{!#Zz2!vd5!#Zz&=1!s=%!#Zz'=2!#Zz-=0Q4{!sK-!#Zz3=0!#Zz:!{mpB!yf2=!#R\DSQ=!#R\%!{Z@^!{ZBh!{ZG!s6-n!#Ri<O3S=9!#[?<=9!#:2$!#[?2<s!u1,!#[?=!w6pC!u-3:!w6G:!w6%S=;!w%@_!w%Bi!w%G!s6-o!w9A<!tj$;!#[\+]O!#[\9=;O2S==!#W'3!si$O2Q==!#W'/=;!#[\6<s!#J]+!t8$!#[\<!wypD!un3>!wyG>!wy'?!wi@`!wiBj!wiG!s6,30!wyA@!tj$?!yV,!#[y6=?O2S=A!wt5@!wt&A!wt1?!#[y7!wu/^!wu%Q!#[y$!tT%!s@,!#[y/<q!#To5!%A5'!#[y0<rO2S=B!#VG+!sc8!%>O'S=C!#[y0<rQ=C!#[y<<q!#CF$r!#8~+<qO3O4S=D!#[y+<rQ=4O3S=EO1S=F!#W1+<r!t[6c!t[,G!#[y/!#;|$HQ<B!#[y8=I!#WZ&=E!#WZ/<rQ=GO2S=J!#]Q$=K!#WZ,!s3$!#[y+<r!#[y'=4!#[y$=L!uj,=3!#[y&=M!#[y/!uZ$!#[y,=MQ=L!v4&!s[%!#[y$=N!#Xk0<rQ=JQ=I!#Xk'!t{$!s\$I!xcD!&|}+!#[y%!xXD!&|p+=O!#[y0<rQ=O!xX'=DQ!wnD!&{o+=P!t~%!wE>PO2S=Q!wE&R!wE/RQ5WQ!v47Q!v43P!v4,!#[y0^f@!w~$;!~p,O1S=S!sV%!#[y:^!#[y$<sQ=SO!#[y/_fA!}R0k!sv%T!#[y0_!#[y$<sQ=TO!#[y4!t_/l!sg%U!vE+!#[y1<sQ=U!#[y2!tP/!$u}'!#[y4!sM/!$ud$!#[y-3B!#M[A!#Zl,34O2S=V!#X/037O2S=W!#L<,y!#L<$=X!#[y?3:O2S=Y!ss2=O2S=Z!ss-!'R]%=[!#[v/3AO2S=\!#Me8!sK+2!#W:&=!$3Z+3?O2S=^!t0-!'@Z$S=_!t-/9O2S=`!t$<0!#[,236O2Q<zO4S=a!#[vM33!so4@O2S=b!tn-W!#Z+&=c!#[v=31!uc+!#ZS+3<O2S=e!ss-!'n$%=f!#[vG3!'w~'=g!s;,>O2S=h!s{-Y!tp+i!sL,8O2S=!#]u<o!t$+k!sZ,5O2S=lQ<b!#[v'=mp+02eQ!#XY$d!%CLr!+-~+S=n!s1'!s$;S=o!#[{%=oO2O3S=p!#[{;!st$!%re0;O1S=q!sI&=q!#[{,!&ta$!s/$!s~%rO4S=s!#[{%!uy'!$7M4!#[s/=t!v@'!#[s41\O1S=uO2S=vO1S=w!#[s%nO1O3S=x!#[s,=y!#[s/=pO2S=z!#[s1<pO2Q=z!#[s2=p!#[s@!uI$O4O2S={!#[s-!s^$={!#[sH=r!#Be$|!#[s5n!#RG$x!#[sV<bQ=!$EO$Q=jQ=k!#4k$=i!}R/BO2S=!~7'=cQ=!#hF&=dQ=WQ!|d%!~[D!#6@&=\Q!#5z$!|4'=]Q=ZQ!#5A&!}R:=e!|F&~Q=^Q=_O4Q=`Q!#3|$!#[s$f!vT&<p!#[s'e!#[s:=yO2S>0!#[s7!#Hc/!#J&lU!#Gy3>1!#J+B1\Q!sK$3O2S>2!#I4D!s6-!%8[13:!s62;!s62!$bY13!$_813A!#J<<S>!s,&4!u#$2Q=|!zT$!#\88SQ>1O2Q>!sX$5Q!s[%!#\85>4O2S>6!#\86>2!#\8,=!%b,'!%DL-3!#4l'>7O2S>8Q=v!#[m%=|!#\B/5XO2S>9O2S>:!s?&>8!#\B'!sS/4!$WI&Q>:!#\B+=r!#\B'!sD$!#\B0>9!#J6/!#GJ%>;!#G4%>;Q>9!#JB+!#G4&!#\B'>7Q1VQ1\!#\B%>7!#\B->0!#\B2!vn5!#\B&>5!s=%!#\B'>6!#\B->4Q4{!sK-!#\B3>4!#\B9!|<zV!y{5<!|<G<!sT$2!|%P2!|%B<!|%G!s6-B!|9=!u@%=!#\_<>!'2B$!#\_3=w!uC,!#\_<!wSzW!u95>!wSG!#Wo&>?!wFP3!wFB=!wFG!s6-C!wVC@!t|$?!#\|'30O!#\|9>?O2S>!#X-4!si$O2Q>!#X-0>?!#\|6=w!#K`'!t8%!#\|;!x>zX!uy5B!x>G!#fp$2S>C!x-P4!x-B>!x-G!s6-D!x>CD!t|$C!sU&1!#]A8>CO2S>E!x95D!x9&E!x91C!#]A7!x:/!#9h$!#]A&!tT%!s@,!#]A/=u!#V743!%F$'!#]A0=vO2S>F!#Wg+!sc8!%CB'S>G!#]A0=vQ>G!#]A<=u!#Dl$v!#9}+=uO3O4S>H!#]A+=vQ>8O3S>IO1S>J!#XQ+=v!t[66!t[,K!#]A/>7O2Q=H!#]>8>L!#Xw&>I!#Xw/=vQ>KO2S>M!#^n$>N!#Xw,!s3$!#]>+=v!#]>'>8!#=s%O!ug,>7!#<r'P!#]>/!uW$!#]>,>PQ>O!v1&!s[%!#]>$>Q!#Z00=vQ>MQ>L!#Z0'!t{$!s\$L!x`D7!x`+!#]>%!xUD8!vx,R!#]>0=vQ>R!xU'>HQ!wkD;!sq,S!t~%!wE>SO2S>T!wE&U!wE/UQ5WQ!v47T!v43S!v4,!#]>/32f@!w~$;!#3#+O1S>V!sV%!#]>932!#]>$=wQ>VO!#]>-33fA!}O0>!sv%W!#]>/33!#]>$=wQ>WO!#]>4!t_/!'wY$>X!vE+!#]>1=wQ>X!#]>2!tP/@!~y'!#]>4!sM/!''7$3O3Q47Q1;g02>?S>Yg02?gS>Zg02@LQ2M!$cu&r!#SF%1rO2O3S>[O2S>\O2Q1;!t2$;f0Q1sO3i2<1bpB012<S>]!t&%!#FU%29O2S>^!sX+Q>Yf0Q!sk%sO3!s[%!sX01GQ29!sH$O2Q>]Q2{!sB$sO2!#G},HQ1:Q>^O2!sO&S>_Q3L!s_+6!t;'_!t4$e!tJ+Q>^!tK,eQ!ui$A4O6Q!+Gz$>Z!#Ro+>[!#8;$`Q3KQ>ZQ2M!s9%!t&+`Q1sQ1;e!#a+-W!#RlA!#[6-IO2S>a!#]=1LO2S>!#]=,!s?+!&}]'>c!#a6@OO2S>d!s}2RO2S>!#]G,=^!ss&f!#a60VO!&#g7!t,-!$m3'>!uA-TO2S>!#]Q,=!$?5%>!#U=/NO2S>!#_P<E!#`B3K!t\,SQ=Z!#^M&>k!s,%l!#aDJ!$rq&S>m!s;,U!t'0!&TK%>nO4S>o!#aG>!+Xi'>p!s;,QO2S>!+V\,=h!sJ&rO4S>s!#aJFP!uu4S!tp0b!uu+t!sI,MO2S>u!sz<!+Ya'>v!s;,JO2S>wQ=~!st%x!#X-%3:Q=tp+039Q1}f2!#aDA!$>96!+l'+S>!++r+!s9+z!#`t%>z!#3T${Q2KQ!+c%'!'Uv'1eQ!sd$!#`t+29!sA&!'U{$Q>[O4S>|!#`V%!ul%!x{;!x`'!#3G$>n!#[^$!wX'!us/1{!us5O7!#`D/>{O2S>}!#`D1=tO2Q>}!#`D2>{!#`D@!u7$O4O2S>~!#`D-!s^$>~!su$!+Xn%Q!+XiI=~Q>w!y[%>uQ>v!#3/$>t!yk/W!yk+>oQ>d!s2'pQ>bQ>r!#_OG!#4c&3?Q!#4;$!|;'>gQ>eQ>!#i{@>!+9<$Q>hQ!~}$>jQ!~/%!wO%;!wO&:Q1}f3!wO,!'oP&!#6v$f0O5p+035!#L-wj!#Ik4f2fAf3f5f4fBO7OBi2=3sfEpB212=i2>4Heqm!s4$>i2?2m0!s2$?i2@2ST!s2$@i2A2WM!s2$Ai2B2MU!s2$Bi2C3dWD!s3$Ci2D3dSC!s3$Di2E9diet_hull!s9$Ei2F3dHd!s3$Fi2G3dH!s@%Gi2H3dHa!s3$H!sf%!sY%!sR%!sK%!sD%i2I2C!sJ%Ii2J2MI!s2$Ji2K2HB!s2$Ki2L2FR!s2$LO!s:%>i2M2m1!s2$!u>%@!s+$A!s+$!sJ%C!tHA!sDF!tZ&!s+$K!s+$!tN+!s+$?!s+$!tH~!tH<!uj~!uj~!uj~!uj~!uj~!uj~!uj~!uj|!t<%Li2N1!sQ%NpB012L!s+$9f1f0O2n201100001012112;000!sF$Ni2O3ST!s3%O!sS'1!sS-0!s#$i2P1!#4I$P!tE&!uU&!+US%SQ1lQ1mfRQ!+~@'!,4++OfNfM!,42,LfK!+~<6f8f7OOf6Q2Cf5Q1}f4!#94,3ei2Q2S!v7%Qi2R1K!u&$R!s+$J!s+$@i2S1m!s1$Si2T2fc!s2$Ti2U1F!s1$Ui2V2t6!s2$Vi2W2t!+QP$Wi2X2t!+O3$Xi2Y2t!#LH$Yi2Z3s1!+_,$Zi2[3s1!vJ%[i2\2s9!s2$\i2]2s8!s2$]i2^2s7!s2$^i2_2s!t<%_i2`2s!t<%`i2a2s!t<%ai2b2a!sV%bi2c2a!sV%ci2d2a!sV%di2e2a!sV%ei2f2a!tl%fi2g2t!#<F$gi2h2t!tw%hi2i2t!tv%ii2j2s!sV%ji2k2s!sV%ki2l2a!s2%li2m2a!sb%mi2n2a!sb%ni2o2s!s>%oi2p2s!s>%pi2q2ra!s2$qi2r1Q!s1$ro").
Qed.

  (* [comment removed for export] *)
  Definition STG (mm : mem) : Prop := exists sj, rw_cells psegs mm PREAD_STAGE [CB PSTAGE_LEN sj].

  (* [comment removed for export] *)
  Definition P1 (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem) (j8 : list byte),
      ms = MS (mkR (Z_to_bv 64 PSTAGE2_RET) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                   (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                   (Z_to_bv 64 PMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              bvmap_empty (Z_to_bv 64 0x148fc) fc None mm (seg_rom psegs)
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
                        bvmap_empty (Z_to_bv 64 0x148f8) (Z_to_bv 32 0) None mm (seg_rom psegs))) ->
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
    replace (ret_pc (Z_to_bv 64 0x14a80)) with (Z_to_bv 64 0x14a80) by (symmetry; rpc).
    pose proof (magree_of_munch psegs _ _ _ MUc WMc) as AG.
    assert (OUT : forall a, (usp0 - 128 <= a /\ ~ (0x22c70 <= a < 0x22c70 + 232)) -> (fun a0 : Z => outside [(usp0 - 6144513, usp0 + -128); (0x22c70, 0x22c70 + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    assert (OUT2 : forall a, (0x10000 <= a < 0x94000 /\ ~ (0x22c70 <= a < 0x22c70 + 232)) -> (fun a0 : Z => outside [(usp0 - 6144513, usp0 + -128); (0x22c70, 0x22c70 + 232)] a0) a).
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
