(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MuslStrlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MemSplit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8MainEntryN () := KReplay.lz_vm "#$XUC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW;S8MainEntry@regs_ok_by_indexC:!tCy<!tC-N:!s1,2EN!tA~!tA88sr_mainNI!wE+4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I!yN@2bv00C8!vIt8PropExec4getr!uj,5Lists7ListDef3nth!zN~!zN+8all_regsK!v'D1!~S@1K!w-74True01!u@v8SymExec23SX26edenotI!t5~3SX24expr00K!t5~!t5,!vo92eq01!#5G@7Z_to_bv!yU{9S8Startup5me_raC!tv78eq_ind_r!#9<;3ad!#76>Z03!sa=subI!#7q>0!~S83and!sA/!tB60!vyA5bv_eqC4!tf&9micromega;ZifyClasses7rew_iff!#<-=t!siB5mkrel!sg<6of_nat!sF34Znat5Nat2Z6inj_lt!sh<>pow_pos_nonneg!w0=powI!~7=0!s_<:pow!t''!ub59SatDivModCZ_mod!sP&!t\C6modulo!#8?;4list01I!t?5:ZM!w-,!s{$!{w$!y?4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#8Zu=!#:Q&Sound4SX2S7u_small!{_F8!xII!w~=6option!y]8!t;35!t;I5!y^E7!#<C~!#<C+sp!#D&~!#D&&3sp!#KE~!#KE78spxN_val!vg~!vg-gp!t6~!t6-tp!#Fa~3SX22e!#CW~!#CW,s0!t6~!t6-a1!uF~!uF/2!t6~!t6&8me_szero!#G277and_!#=84!#IG%or!#F,95False!#8u3!s],!#8o+!#PJ$4List2In!#AVA2!sw<2!#EmDapp!#EM=8inj_succ!sJ>9i!#EL&!#B:?3!sD@1!#8DE3I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!#UR~ec9u64_rangeC!tsJ5State8in_hwcap!wpB;!#KJ%_rev!sQB9and_morph!sOB6eq_iff!#OU8!t:%fl!sjC!yX$!y~C3inj!sI68ZifyInst7Inj_Z_Z!smB8or!uO%!yCF6C!#?O;length!x|v7WalkTac9layer_ou!#^$<4prod01!yCK>Riscv!sE+@word_to_le_bytes!{AwDrawDefs8canary_w!vPwCatExecD!wZ%_N!uK~!uK06lw_val!t1~s4rnd4!#:Iz=!#:I'Defs:progname_w!t?~!t?-4pn_wI!{CA!#T9<!#Ia&!#78~c3rdn!zp~6w!zb%!w5~!w5,6envp!xJ~!xJ06auxv_w!#NgC1!v|wSeqExec?rdn_!w$%_hit8!t9xtepTac6u_Z2bv!#8]}=!u?&layers!t7~!vT/skip!x1,!#nJ06Forall!#Dg-!sG91!z0~!z0/D_main!#Qq~!#Qq6!{O$pN!#m{~3SX26kentry00!#ZR~!#ZR+9!t=%_ok!#?CJ3Run<run_s!#GP$s!wOv5WorldWSrcO_!sl$!sq:_repro1M?loaded!ta,!|Du6RunCtx6rc_inp!z;~!z;87RC_a1_1!uO}5rc_sp!t-~rc_mbK!|L~!|L/7!t7~!t7$5saddr01!uG~!uG04!t7~!t701!#z}~!#z}+2!uF~!uF06!#MKY8store_ok!#X}73and!#@aytoreOk?!tM'_window!#QV13Nat;of_num_uin!#PH26!#zy$4uin!#[74;Hexadecimal!sH%9!sHD4!sHD!t4E1!#63~!#636:wseg_dataN!#UY5!#xb:2!#mDC5Psatz06!sOK2!tLN!$/R~!$/R$a_base!t5~!t5$5a_off!#@R~!#@R+4flat!t9~!t9-6estart!#pE~!#pE7kimg_okN!#H0z>!#H0'Facts<!#H1$_missb!$&n<to_nat!#i42!$<f%e!#FAw!{22deno!$//De!vU~!vU/;!vU&self!#n4~!#n4$C!t:$!#I5$rdn_data!#guP>stack_max_size!$1}<mul!#{cD5!sf<7add_0_l!#Z_~6v_addi!xX~!xX/>!wB-tid!~n~!~n84keN5!ua~!ua/=!{;&!#fV$!u`~!u`<6!xC~!xC0!u`&guard_w!ua~!ua8!w/'!#Vf$!w/~!w/<3!w/~!w//?!u`&pagesize!#=R~!#=R+7know_ok!u[{!$M-/kn_image".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments.
Abbreviation RPH := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc)) (only parsing).

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section MainEntryN.
  (* a worker port727 (): over the launch input and the ruled VLAUNCH + LOK; av / envv are notations. *)
  Variable sp0 : word.
  Variable inp : ProcInput.
  Variables mbase brk : word.
#[local] Instance RC_a1_1 : RunCtx := mkRunCtx inp sp0 mbase.  (* a worker (A1) tool *)
  Local Notation av := (in_argv inp) (only parsing).
  Local Notation envv := (in_envp inp) (only parsing).
  Variable rdraw : EntryDraw.   (* [comment removed for export] *)
  Variable tid : word.
  Variable regs : bvmap 5 word.
  Variable mem : word -> option byte.
  Hypothesis Hva : valid_argv av.
  Hypothesis Hve : valid_envp envv.
  Hypothesis Hvl : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp0 brk mbase rdraw) inp.
  Hypothesis Hvsp : valid_sp sp0.
  Hypothesis Htid : (0 < bv_unsigned tid < 2 ^ 22)%Z.
  Hypothesis ME : main_entry sp0 inp mbase rdraw tid regs mem.

  Definition p0N : word := cat_argv_ptr (ed_top rdraw) av envv (in_execfn inp) 0.
  Definition auxvpN : word := auxv_w sp0 inp.
  Definition rndN : word := at_random_ptr sp0 (kb_rseq (in_kernel inp)) av envv.

  Definition valsN : list word := [sp0; p0N; p0N; auxvpN; rndN; tid; canary_w rdraw; secret_w rdraw] ++ junk_vals regs.
  Definition EN : env := Env (vals_ev valsN) (blobs_ev []).

  Definition sr_mainN : list expr :=
    [ELit 0; ELit 0x18cd4; spx (-48); ELit 0x10800; ELit 0x73030; EVar 13; EVar 14; EVar 15;
     spx 8; EVar 17; EVar 18; spx 8; EVar 20; EVar 21; EVar 22; EVar 23;
     EVar 24; EVar 25; ELit 0x148d4; EVar 27; ELit 0; ELit 0; ELit 0; ELit 0;
     ELit 0; ELit 0; ELit 0; ELit 0; EVar 36; EVar 37; EVar 38; EVar 39].

  Definition kn_stackN : list kentry :=
    [KAlign (EVar 0) 16; KRange (EVar 0) 0x7fff80000000 0x800000000000;
     KWr (SA (EVar 0) (-6144513)) 6144513;   (* a worker port727: the ruled stack figure *)
     KWord (SA (EVar 0) 8) 8 (EVar 1);
     KRange (EVar 1) 0x7fff80000000 0x800000400000].

  Definition kn_mainN : list kentry := kn_stackN ++ kn_image.

  Let Hlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let Hhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).
  Let Hal : (bv_unsigned sp0 mod 16 = 0)%Z := proj2 (proj2 Hvsp).

  Lemma len_avN : (1 <= length av <= 1024)%nat.
  Proof. destruct Hva as [[H1 H2] _]. lia. Qed.

  Lemma evN_junk : forall i, (i < 32)%nat -> ev EN (8 + i) = getr regs (Z_to_bv 5 (Z.of_nat i)).
  Proof.
    intros i Hi. unfold EN. cbn [ev]. unfold valsN.
    change (8 + i)%nat with (length [sp0; p0N; p0N; auxvpN; rndN; tid; canary_w rdraw; secret_w rdraw] + i)%nat.
    unfold vals_ev. rewrite app_nth2_plus. unfold junk_vals.
    rewrite (nth_map_seq (fun i => getr regs (Z_to_bv 5 (Z.of_nat i)))) by exact Hi. reflexivity.
  Qed.

  Lemma spxN_val : forall k, edenot EN (spx k) = Z_to_bv 64 (bv_unsigned sp0 + k).
  Proof. intros k. cbn [spx edenot]. rewrite alu_add. unfold v_add. change (ev EN 0) with sp0.
    apply bv_eq. rewrite !Z_to_bv_unsigned, !bv_wrap64_mod. rewrite Zplus_mod_idemp_r. reflexivity. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Ltac reg_caseN :=
    cbn [nth sr_mainN all_regs];
    first [ rewrite spxN_val
          | lazymatch goal with |- _ = edenot _ (EVar ?n) =>
              change (edenot EN (EVar n)) with (ev EN n);
              first [ rewrite (evN_junk (n - 8)) by lia; reflexivity | idtac ]
            | |- _ => cbn [edenot] end ];
    first [ reflexivity
          | exact (me_ra _ _ _ _ _ _ _ ME) | exact (me_gp _ _ _ _ _ _ _ ME) | exact (me_tp _ _ _ _ _ _ _ ME)
          | exact (me_s2 _ _ _ _ _ _ _ ME)
          | rewrite (me_sp _ _ _ _ _ _ _ ME); apply bv_eq; rewrite !u_small by lia; lia
          | rewrite (me_s0 _ _ _ _ _ _ _ ME); reflexivity
          | rewrite (me_a1 _ _ _ _ _ _ _ ME); reflexivity
          | apply (me_szero _ _ _ _ _ _ _ ME); cbn; tauto
          | idtac ].

  Theorem main_regs_okN : regs_ok EN sr_mainN regs.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8MainEntryN ()) [] "#%SWp%1p%2p%3p%4p%5p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s${S16g002YS17g003CS18!u97!tW&9O1S1:O1S1;O1S1<O1S1=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=O1!s$uS1@O2g003ag005VS1Ag007IS1Bp,4regsg009BS1Cg009aS1Df0g00:9S1EQ!s%~Eg00:XS1F!tr%GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO2S1fQ1CQ1fg00;7S1gg00;QS1hQ1>O1S1ig00<4S1j!vl,=US1kQ1hQ18!|0$!zR,lO1S1mO1S1nf1g00>1S1og00?^S1pQ1mg00@AS1qg00@_S1rO3S1sO4!x-$A;S1tQ1AQ1kg00BbS1uf1Q1Bg00DIS1vQ1qO1O4O2O3i202HipB1120f1Q1DQ1FQ1e!sm$F0S1wQ!u,$FJS1xQ1>Q1qO2O2Q1gQ1iQ!u@+Q1sO2Q!tB&!t,&2S1yO3e!sQ5kQ1n!t4$oQ!u$%!s_'kQ1u!s?$BQ!tr0epB0120!vz$C!tq$Ef0O1!tu$!t,;Ef1O1!t1;!sC&!t52!u{&0!t0%Q1F!t1&g00G0!~g%p,3inpp,5mbasep,5rdrawp,3tid!tO&p,3memp,2MEO8!tl5pQ1mQ11!xU$Q1rO3!vV0!#3Z'3!s+13!s>-3!~d-3!yE+zO1S1{O1S1|!~@?!vm$!vR<!uj&!vS:!sD&!wcE!wf&O1S1}!wkA!wQ&O1S1~!tF;~!woAG!t0$S20g00HXS21!t8$xQ1>g00I6S22Q1?g00IS!vP$|O1S23O1S24O2S25O2S26!sY$!wp<!}J+27!wx&S28f0O3i211b!uu$1Q!tF1J1S29!#8t%!t<%:O2S2;O2S2<!t<+f0Q26O3!sh%g00JNS2=Q1h!{C%hf1O!s<$lS2>!sW$hf2O1f1f0O3Q1gg00KGS2?Q17f3f!}K$7f3f!xQ$S2@pB1000Q1gQ!sI%2f1!sI%2f0O2!sh$Q1hf3O1!sA$3!sV%S2AQ2@!sB&4O1!t$$!sB&g00Kef2!tO%f0n20010!s#$12!s-%0i222b2!uG$2i232b1!s2$3i241n!s1$4Q!uY3Q2A!x?$2!s+$!xK%4f0Q1>Q2<Q26Q21Q2?Q2;!u?$gQ2?f0Q17!sF$6O2S2BO3i251z!t-$5!sU'5!sU+Q2;f0!w,&5g00LIS2CQ!yG$M0S2DQ27!xV$<O1S2EO2S2Fg00MLS2GQ1C!sm$Dg00N1S2HQ2!s1$QS2IQ1G!s`$w!t1$7O2Q1eQ2E!s7'!so$JO<f1O4S2KQ!s{$O3S2L!t>'!}v%lO1S2M!yv%NO2S2OQ2DQ1q!sy$S2PQ10!s4$NO2!s?%g00O[S2QQ27!s<$S2RO2!wh%!x2'S!s['!si$Tg00P8S2Ug00PTS2V!s`%!xc%!w|%62Ha!v>$6S2WQ2TQ2U!si'!t'/!sF$Xg00Q8!#A9&;O1S2YO2S2Z!sX&1?O2!sc'Y!s1'g00QiQ1?!s9$!t}3[Q2?g00RIS2\g00RiS2]!{a$SUS2^Q!s3&T5Q2?f1O2S2_g00TSS2`Q2?!sB$U1S2ag00UUS2b!s;'V@S2cg00V_S2dQ2dg00W?S2eg00W_S2f!tD%XJ!s-&mS2!|:%!~w$hg00YPS2i!x;$:!|c%jg00Z3g00ZZS2k!s@$hQ!sI&4!sI%lO4g00[=S2mO7g00[]Q!t`&Q2eO2S2ng00\?f0f2Q1wg00]1S2og00]QS2p!#6%$!s6$^1f0!~4$2pO3dg00^]!tl$qf1O3O4S2qi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!}H%:!|+-9f0!uX$Q22f0!u?&!x[$:f0Q1?O1i2;7__arith!sq$;i2<6__sat1!s6$<i2=!s6%2!s6$=i2>!s6%3!s6$>i2?3Hi0!s3$?Q2Bg00_<S2r!}\$KQ2FQ!{|,=O1S2sO2S2tQ!{d,s!{d'Q!{_&!sH$u!y`3v!zz&!{J&s!{J,!{D'w!{D1u!{D3xQ2OQ2SQ2WQ2XQ2ZQ!z\$Q2\!zE$Q!zM&Q2_Q!z<,`jS2y!xU,cQ!z,$Q2eQ2a!s=9f!yR%g00aNS2z!yZ&1@O2O4Q2mO7S2{g00b5S2|Q2dO1Q!t/X!s|%6O2Q2zQ2h!t&+}Q!s}&g00bWS2~!t&\qO2S30!t,$l!t,&!s^Blg00c;S31g00cb!sq,!#6@$>O3S3!u{'O7O8O8Q2nQ2q!{K%!{?%!{6%!{--0f0!v[$S33!xG$6f1O2S34Q2>!xW'2f2!{A$S35!ya%35!xl$!yX1!{]-!#OS$!#Sa$O3S36!{a%!{W%!{M%!{C'@!{S%4!s6$@i2A!s6%5!s6$A!{\%O2O6!#:T&<O2Q2rQ2;!{c'tQ2vQ2wQ!z<U!y-<{Q!yPC!xs+Q!xnW!xc&j!xcIjQ31Q!xFT33Q!x209f2Q2:O2S37!x2&7!x2<Q!ww=!wm%!wc3O4i2B2H!#5$$BQ28g00dE!#ImXO6!#FA$g00emS38Q24O1O2g00gUS39!s5%6!#G<:G!#G0:G!#HKH}O1S3:!#HGB~O1S3;!t9:3;!#HC@H!#M/&iN!#M/s!#LB&!#M4=!s%>3Q1;O!#LoZH!w@;H!w@H3:O1S3<!w@B3;O1S3=!w@;=!w@AI!w@'k6!w@t9!w;F!#Q71!s>8!#`fH!wO?I!wO;I!wOI<O1S3>!wOC=O1S3?!wO;?!wOAJ!t+&!#Xo%l^S3@!sd$R!#Xo8!tD%J!uO;J!uOI>O1S3A!uOC?O1S3B!uO;B!uOAK!uO-Q!uJ&S!uJ?K!uJ;K!uJIAO1S3C!uJCBO1S3D!uJ;D!uJAL!uJ6T!uJ?L!uJ;L!uJICO1S3E!uJCDO1S3!#^G:3F!uJAM!t+%!#Vw,Q22!#NU&:O1S3GO2O2S3HQ1!#X,:3G!#Wx&3I!#S&'!#Ws&!s_-f0Q3H!sE'S3J!vh'HO2S3KQ3Ig00nA!#;s`Q38Q3GO1O2S3LQ39!s3$S3M!#;o<M!wk;M!wkIEO1S3N!wkCFO1S3O!wk;O!wkAN!z76V!z7?N!uJ;N!uJINO1S3P!uJCOO1S3Q!uJ;Q!uJAO!uJ6W!uJ?!v[;1O!uJIPO1S3R!uJCQO1S3S!uJ;S!uJAP!|[/!|@?11Q2M!#;n'S3T!|E73JQ3KQ3Tg00oi!{|\3LQ!{d?P!vt;P!vtIRO1S3U!vtCSO1S3V!vt;V!vtAQ!y@6Y!y@?!zQ;1Q!uJIUO1S3W!uJCVO1S3X!uJ;X!uJAR!uJ6Z!uJ?R!uJ;R!uJIWO1S3Y!uJCXO1S3Z!uJ;Z!uJAS!uJ6[!uJ?!|u;1S!uJIYO1S3[!uJCZO1S3\!uJ;\!uJAT!uJ6\!uJ?T!uJ;T!uJI[O1S3]!uJC\O1S3^!uJ;^!uJAU!uJ6]!uJ?U!uJ;U!uJI]O1S3_!uJC^O1S3`!uJ;`!uJAV!uJ6^!uJ?!#4;:1V!uJI_O1S3a!uJC`O1S3b!uJ;b!uJA!#40$g011Q!#Ncs!#N&$9!#M[$!#y8U2!s2-lO1S3cO1S3d!#Ni[W!wU;W!wUIaO1S3e!wUCbO1S3f!wU;f!wUAX!yy6`!yy?!#8j:1X!uJIeO1S3g!uJCfO1S3h!uJ;h!uJAY!yy'39S3!#?JW!yj,3d!y`&S3jg014dS3k!#k4%17Q1>!sh%O2S3lO2S3mQ2DQ3lQ2RO2S3ng015AS3o!u`$nQ3jQ3jO3S3pQ!s:+!#Z{-3c!zw+S3q!sR$!sO32N!sE&r!sE8!sn%!#v2$!sO&s!sO<|!sJ+t!ss>1{!ss-u!sO<!|J%zO1S3v!sW-w!t$>!sO0x!sO$g015[S3yO2!s$/S3zO2Q3mQ!vp$68S3{Q3pQ3z!zv$nQ3jO2O3i2C2H!#|O$C!s+$Bp,4HtidO5g016RS3|!sS%g016iS3}!wY'!s/%q!s/'r!s/'s!s/'t!s/'u!s/'w!s/'xQ2\Q1nO1O3!s$1S3~O3eO:!{K43jO2Q!$1u?Y!|q;Y!|qIgO1S40!|qChO1S4!$-P:4!$1yAZ!t+%!|lZ3qQ3k!x>%Q!|'0qO3S42!s:-q!s:&!yX-3r!s:$!s7-s!s73t!s73u!s73w!s73x!s7&!z80S44O2S45!z;-7IS46Q42Q45Q3{Q43Q44!zD'qO2O3!#L`%!z@3Q!z;&qQ!y-<q!y-C!#FA:1Z!y-H40O1S47!y-B41O1S48!y-;8!y-A[!y-ar!y-:rO3S49!y-1!s:$:!y-1!s:$;!y11r!y13r!y13r!y13r!y13r!y12S4<O2S4=O2S4>!y4'Q46Q49Q4>!s/$:Q4=!y8$;Q4<!y8'r!y8%!y:Br!y:=r!y:C[!y:;[!y:I7O1S4?!y:C8O1S4@!y:;@!y:A\!y:as!y::sO3S4A!y:1!s:$B!y:1!s:$C!y:1!s:$D!y=1s!y=3s!y=3s!y=3s!y=0S4EO2S4FO2S4GO2S4H!y@0AQ4H!s/$BQ4G!s/$CQ4F!yI$DQ4E!yI's!yI'!yKBs!yK=s!yKC!#PV:1\!yKI?O1S4I!yKC@O1S4!#lS:4J!yKA]!yKat!yK:tO3S4K!yK1!s:$L!yK1!s:$M!yK1!s:$N!yK1!s:$O!yN1t!yN3t!yN3t!yN-S4PO2S4QO2S4RO2S4SO2S4T!yQ0KQ4T!s/$LQ4S!s/$MQ4R!s/$NQ4Q!yZ$OQ4P!yZ't!yZ,!y\Bt!y\=t!y\C]!y\;]!y\IIO1S4!#_[B4JO1S4!#RF:4!#_[A^!y\au!y\:uO3S4W!y\1!s:$X!y\1!s:$Y!y\1!s:$Z!y\1!s:$[!y\1!s:$\!y_1u!y_3u!y_+S4]O2S4^O2S4_O2S4`O2S4aO2S4b!yb0WQ4b!s/$XQ4a!s/$YQ4`!s/$ZQ4_!s/$[Q4^!yk$\Q4]!yk'u!yk/!ymBu!ym=u!ymC!#[W:1^!ymIUO1S4c!ymCVO1S4d!ym;d!ymA_!ymaw!ym:wO3S4e!ym1!s:$f!ym1!s:$g!ym1!s:$h!ym1!s:$i!ym1!s:$j!ym1!s:$k!yp1w!yp&S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!ys0eQ4r!s/$fQ4q!s/$gQ4p!s/$hQ4o!s/$iQ4!sS%jQ4m!y|$kQ4l!y|'w!y|1!y~Bw!y~=w!y~C_!y~;_!y~IcO1S4s!y~CdO1S4t!y~;t!y~A`!y~ax!y~:xO3S4u!y~1!s:$v!y~1!s:$w!y~1!s:$x!y~1!s:$y!y~1!s:$z!y~1!s:${!y~1!s:$|!z%&}O2S4~O2S50O2S51O2S52O2S53O2S54!z%0uQ54!s/$vQ53!s/$wQ52!s/$xQ51!s/$yQ50!s/$zQ4~!s/${Q4}!z2$|Q3y!z2'x!z23!z4Bx!z4=x!z4C!#gA:1`!z4IsO1S55!z4CtO1S56!t9:56!z4A!#g6&!#aY-!$gi-e!#d:&S57O!#ap=a!ua;a!uaH55O1S58!uaB56O1S59!ua;9!uaAb!ua857O1S5:!uR?!#j+:1b!uRI8O1S5;!uRC9O1S5<!uR;<!uRAc!uR9:O1S5=!uR?c!uR;c!uRI;O1S5!$9#B5<O1S5!$9#:5!$9#Ad!uR9=O1!uO?!#>,:1d!uO@!uL%>O!$jC%2!s9+?O1S5@!s<&DQ22!s%~22Q2H!$k1$!$ig$O2!s0~!s0~!s0~!s0I2EO2S5AQ!$bp,Q2H!x/$IQ5@Q2?!$Z[$!sX+i2D1x!x~$DS5BQ!s%~B!xR&O1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1g017cS5b!~S&2?!vb$E!vb$HQ5Bg018HS5cQ5?Q5aQ!sO=Q5cQ5<Q5`!sJC9Q5_!sJC6Q5^!sJB4tQ5]!sJCdQ5\!sJCVQ5[!sJCJQ5Z!sJC@Q5Y!sJC8Q5X!sJC1Q5W!sJB3hQ5V!sJCfQ5U!sJCbQ5T!sJC`Q5S!sJC^Q5R!sJC\Q5Q!sJCZQ5P!sJCXQ5O!sJCVQ5N!sJCSQ5M!sJCQQ5L!sJCOQ5K!sJCFQ5J!sJCDQ5I!sJCBQ5H!sJC?Q5G!sJC=Q5F!sJC;Q5E!sJB1~Q5D!sJC!%#9$5C!sNAf1!#;X'!$s+$!#69$2O<!s$a!$t%%2JO<f0O4Q5Ag018lf2O1!$^{&Hf2!#9A$!$b?2p-0!tY$!$bB0g019QS5dQ2?Q!s+%2_f!s<$oS5eQ2?O1O4f1Q!s2+!$bpC!$b+E!$q6$9O2S5f!$b7'!$iw^k!s+~!s+~!s+'5f!$k-&!#=n&S5gO3Q!s'~!s'c31!$l>&E!$o3'!$n++1:M!wu7f3O6!$g9Di2E4__p!$to$E!zu&!{D$f0!#FL~!#FL'f!#FG~!#FG~!#FG~!#FGTf3!$ku4!s+$Ef0!#N;<!s%~Ef7O1!s$aS5!$7o:5!$7o4Q2Hf7O1f4f5O4!$nd:i2F4cstr!s4$F!$nf$!#OG$i2G1i!s1$Gf0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#9_$!%+h$GO4i2H2H!%-B$Hi2I1H!s1$Io").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma main_strN : forall k, (k < length av)%nat ->
    rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (cat_argv_ptr (ed_top rdraw) av envv (in_execfn inp) k) (length (nth k av []) + 1) = Some (nth k av [] ++ [Z_to_bv 8 0])
    /\ (bv_unsigned sp0 <= bv_unsigned (cat_argv_ptr (ed_top rdraw) av envv (in_execfn inp) k))%Z
    /\ (bv_unsigned (cat_argv_ptr (ed_top rdraw) av envv (in_execfn inp) k) <= bv_unsigned sp0 + 2107576)%Z
    /\ (Z.of_nat (length (nth k av [])) <= 131071)%Z
    /\ (exists t8, rdn (run_segments RSEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned (cat_argv_ptr (ed_top rdraw) av envv (in_execfn inp) k) + Z.of_nat (length (nth k av []))))
                         8 = Some t8).
  Proof.
    intros k Hk'. pose proof Hlo. pose proof Hhi.
    pose proof (lay_bsb_nw Sv48 inp mbase RPH ENT sp0 brk rdraw Hvl Hlau ltac:(unfold sp_window_hi; lia)) as Hnw.
    pose proof (lay_bsb_len Sv48 inp mbase RPH ENT sp0 brk rdraw Hvl Hlau) as Hbl.
    destruct (argv_ptr_bounds_at Sv48 inp mbase sp0 brk rdraw Hlau k Hk') as [B1 B2].
    pose proof (u_cat_argv_ptr Sv48 inp mbase RPH ENT sp0 brk rdraw Hvl Hlau ltac:(unfold sp_window_lo; lia) ltac:(unfold sp_window_hi; lia) k Hk') as Hu.
    pose proof (struct_av_bound inp mbase RPH ENT sp0 brk rdraw) as Hsb.
    pose proof (total_arg_bytes_firstn_le k av) as Hf.
    pose proof (argv_str_len inp Hva k Hk') as Hlen.
    pose proof (rdn_wmem_stack (run_segments RSEGS rc_inp rc_sp rc_mb) inp mbase RPH ENT sp0 rdraw) as Hw. unfold wmem in Hw.
    repeat split.
    - rewrite (main_entry_rdn_above sp0 inp mbase rdraw tid regs mem ME) by lia.
      rewrite Hw by lia. exact (read_argv_cstr727_k Sv48 (run_segments RSEGS rc_inp rc_sp rc_mb) inp mbase RPH ENT sp0 brk rdraw k Hlau Hk').
    - exact B1.
    - lia.
    - exact Hlen.
    - destruct (read_word_stack Sv48 (run_segments RSEGS rc_inp rc_sp rc_mb) inp mbase RPH ENT sp0 brk rdraw k (length (nth k av [])) Hlau Hk' ltac:(lia) Hnw) as (t8 & Hl8 & Hr8).
      exists t8. rewrite w_add_nat in Hr8.
      rewrite (main_entry_rdn_above sp0 inp mbase rdraw tid regs mem ME) by (rewrite u_small by lia; lia).
      rewrite Hw by (rewrite u_small by lia; lia). exact Hr8.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma keN0 : ev EN 0 = sp0. Proof. reflexivity. Qed.
  Lemma keN1 : ev EN 1 = p0N. Proof. reflexivity. Qed.
  Lemma keN3 : ev EN 3 = auxvpN. Proof. reflexivity. Qed.
  Lemma keN5 : ev EN 5 = tid. Proof. reflexivity. Qed.

  Lemma know_stackN : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) EN mem kn_stackN.
  Proof.
    pose proof Hlo. pose proof Hhi. pose proof Hal. pose proof len_avN as Hlen.
    destruct (main_strN 0%nat ltac:(lia)) as (_ & B1 & B2 & _ & _).
    unfold kn_stackN, know_ok.
    repeat apply Forall_cons; try apply Forall_nil; cbn [kentry_ok a_base a_off edenot]; rewrite ?keN0, ?keN1;
      unfold flat, estart; cbn [a_base a_off edenot]; rewrite ?keN0.
    - split; [lia | exact Hal].
    - lia.
    - split; [lia|]. intros d m Hd Hm.
      apply (main_entry_store_ok_win sp0 inp mbase rdraw tid regs mem ME); rewrite u_small by lia; lia.
    - split; [lia|]. split; [lia|].
      unfold adenot. cbn [a_base a_off edenot]. rewrite keN0. unfold v_addi.
      rewrite (main_entry_rdn_above sp0 inp mbase rdraw tid regs mem ME) by (rewrite u_small by lia; lia).
      pose proof (read_argv_ptr_w (run_segments RSEGS rc_inp rc_sp rc_mb) Sv48 inp mbase RPH ENT sp0 brk rdraw Hva Hvl Hlau ltac:(unfold sp_window_lo; lia) ltac:(unfold sp_window_hi; lia) 0%nat ltac:(lia)) as Hr.
      unfold wmem in Hr. rewrite w_add_nat in Hr. change (Z.of_nat (8 + 8 * 0)) with 8%Z in Hr.
      rewrite Hr. rewrite n_to_le_8_spec. reflexivity.
    - unfold p0N. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_auxvpN : forall segs,
    rdn segs (D_main sp0 inp rdraw tid) (Z_to_bv 64 0x932c0) 8
    = Some (word_to_le_bytes 8 auxvpN).
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8MainEntryN ()) [] "#'m3p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g00SUS10g01;1O1g01<0S11p,3tidO1g00JlS12g0000S13g00@AS14g002YS15g003CS16g000jS17Q!s%1g0024S18O1O1S19O1S1:O1!s4%;O1S1<!t7&2S1=O2g00M0S1>Q1=g00O[g000LS1?!ss$!sk&@Q1?Q!sc%AO2S1BO2O2Q11g01=VS1Cp,3inpO1O1Q12Q13Q14Q15Q1<Q!sB-2S1DO2Q1>Q1DQ!si%p,3Hlo!sW$?Q!u?4!s%ng001OS1EQ!s%N!ur&F!vZ%!s$w!vB%p,3sp0O2S1G!v0%hi!v0$G!v3~!v3$!s%C;!tz/S1HO1!s$j2g01>MS1I!yD$!yG+!ud8!wR%7!s+'!s8/!s2%9!t'1S1JO1S1K!s2%LO1S1MO1S1N!sK1OO2S1P!zK$O!zK$S1QO2S1R!t^%g00I6S1SQ1Og00N1S1Tg00:9S1UQ!s%7g00:XS1V!t/,W!s1,XO1S1YO2S1Z!t9&[!uoCE!uo1!s2/:!u?/!s$5S1\!|s&\!|s&S1]!t:'S!s<$T!u&$!tz$S1^O2S1_!tf&`g015AS1a!sT$ZQ1\O2S1b!s4$_Q!vS%cO2S1dO2S1eO2S1fO2S1gO!uE%R!t7-O!uN$:O1S1hO2S1i!t2&j!sJ$!ta2?!|}%2S1k!sM&lQ!tT&i!tT&m!s4$k!tT&nO2S1oO2S1pO2S1qO2S1rO2S1sg01?8S1t!t\$g!s+$rg01?aS1u!s4$Rg00F0S1vp-0Q1RO2O3S1wQ1tQ1[Q1fQ1jQ1qg00MLS1xg00KGS1yQ1y!tN$yf0i201xpB0120!s9%Q1yg01@GQ13f1f0O2O1i211y!sJ$1!sP%S1z!vo$ig01@eS1{!s^%!s%1S!t-$!t%'!s19S!sS'v!tE%AK!tP+AnQ1S!tP&4O2i221m!s]$2i231n!s1$3S1|!wb$O!sh%!vm&}Q1YQ1hg017cS1~g009BS!tH$!s%'T!s%$!tb820!sr'Tf0O1O2!ui&21Q1XQ1h!sD'hO2O<S22OBS23Q1B!s%$!sA%BO2S24O<S25!wO$]Q1e!s+$pQ1u!s/$]Q!ww&]O2O3!sK$`Q1dQ1lQ1oQ1x!tv'3!ts03Q1z!zy$kQ!w9`|!zd$\!t}'\O2S26Q1^!zx'Q1~Q!vML1!}6'!sd,!s}%!{l'O<S27OBS28!vD&24O<g01BRS29Q1bQ1cQ1mQ1n!unBZQ1iQ23!u2&26O<!vGG28!y7'}O<O6!s$'g00O3Q1@Q1AO2S2:Q1>Q14Q1@O!#4v'A!#4$%4!x?$pB1000!s+%S2;!sK'@O2S2<g00P8S2=g00PT!s|%f1O3pB0000i242Ha!ti$4S2>Q2<Q2=!sf'!t$/!sF$?g00RIS2@g00RiS2AO1Q10Q2AO1g019oS2BQ1yO1g00TSS2C!s3'bWS2Dg00UUS2E!s;'V@S2Fg00V_S2GQ2Gg00W?S2HQ2DQ!sL&Q2FQ!sB$Q2Hg00U1S2I!sB:W_S2J!}S$0YPS2!}a%4O2S2Lg00aNS2MQ!s<&OO2S2NO4g00[=S2OO7S2PQ!t$9Q!s{$Q2Ng00c;S2Qg00cb!s9$!ss%!wZ$<O3S2RO4Q!ss%SO7S2T!u>:!t7@g00ZZS2U!tB%!t2'hO2S2VO3S2WQ2MQ!t8-X!t3<!tJUQ2LQ!vC,!}-$Y!t7&!s^BYQ2Q!td,O7!tLYU!sr'!tO%!#:F'2ZO3S2[!up0g01C:S2\!t5V!va%!uPJ!tD%N!uP+!s$'g00[]!s_,HO2S2]g00\?f0f2Q1vg00]1S2^g00]QS2_O2g00;7S2`Q!s;$^1f0f2O2Q2_O3dg00^]!zp%f1O3O4S2ai254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q1sf0i287__arith!s<$8i296__sat0!s6$9i2:!s6%1!s6$:O4!#?3,[!#>m6Tg01C^S2bg00;QS2cQ16!#?R$2dO1S2eg016iS2fQ2eg00FJS2gQ2d!x-,Q2@Q2eO1S2hO3S2iO2O1S2jO2S2!#?g$Q1aQ!#A/$2!#?Y$!s$,eg01D>S2lQ1OQ1Xg01EcS2m!vH$0!s|&nQ1\Q2iO4S2oO3g00HXS2pQ20Q1X!s+$!uV2!#D9@!#G<=7Q!#Kg$S2qO1S2r!#D9/2sO1S2t!s2%u!s?/v!#7P$2v!#DR&2w!w$,2v!#=`'S2x!v,,3Q1ZQ2vO2S2y!v8$x!v82!#?H$Q!#IN%!uV-!t+3YO2S2z!#>5%{Q1aQ!sx&z!#5_%|O2S2}O2S2~O2S30O2S31O2S3!#E>-j!t%7hO2S33!t%%34!#Ds+!u-$35Q13Q33!t4%36O2S37O2S38O2S39O2S3:O2S3;Q!#Dn$31!s+$:Q!#DN'30Q1jQ39Q!#@7$2wQ2~Q2wQ38Q1u!s5$w!#@7%2w!#@7&2{Q2}Q34Q37!#<n@2z!tj$!#@7`2v!u~$vQ1y!uk&<!#Cc$Q22OBS3=!#?:,Q29Q2yQ2|Q35Q36!#?5I!t0%3<!#?5B!uE%3=!#?57Q2:Q2;Q2>Q2?!}D$!#=M,Q!#=H%Q!#=C%!#7a;!#:m<!#9z{!vq%>!#7PG3>!#9zl3>Q2VO3S3?!#9j/Q!#9e\!u;K?!#9e9Q2]Q2a!#8X$!#8L$!#8C%3;f!#8$$8!#8-$!#7|'32eQ2bQ2eg01FCS3@!#6=$GKS3Ap,5rdrawO!~E$BO2g01I0S3CQ1XQ!sE1O6Q!#6{&Q!#6v$2n!zP$BO4S3DO!#406!#6`/!#VI7LO1S3E!#5w%3!#6S$3G!s,%H!#6,$3H!#6,&3I!#3|+3HQ1^O2S3J!#3|%K!#6++3HO2S3LQ13Q3J!#3|%MO2S3NO2S3!s5$PO2S3QO!#5/3!t13!#?a'3R!t6&S!#54+!t6%T!t6$R!t6&UO2S3VO2S3WO2S3XO2S3YO2S3Z!#54&Q!s+$Y!#54,PQ1jQ3X!#54%3IQ3O!s+$WQ1u!s/$I!#54%3I!#54&3KQ3NQ3SQ3V!~mA3J!tj$!#54`3H!v'$v!zX$!uk$[!#NE-27OBS3\!#5913LQ3MQ3TQ3U!#59I!t5%3[!#59B!uJ%3\!#59~!#59~!#597!vv%]!~|I]!#59m]Q2ZO3S3^!#59k!u;J^!#59SZ!#599!#3}1!}{3T!#5V$Q2f!s+$!#Ek$4O2Q2hO3S3_O2!~A%`!#BT'!#3C%`!#E[2!#5Y53HQ3_O4S3aO3Q!#ED%W!#EDHEQ3!#i^'S3b!#5E%b!#5E'c!u=-b!#DL+3d!#DL13bO2S3e!u%$d!#DLJ!t+4Q1WO1S3fO2S3g!#5C%h!v'$!t$%g!#58%iO2S3jO2S3kO2S3lO2S3mO2S3nQ!#6K2!t12?Q19O1S3oO2S3p!t1&q!#6N,!u>$r!t<$p!t<&sO2S3tO2S3uO2S3vO2S3wO2S3x!#6N&m!s+$w!#6N,lQ1jQ3v!#6N&cQ3k!s+$uQ1u!s/$c!#6N&c!#6N'hQ3jQ3qQ3t!#4&Ag!tj$!#6Nab!v-$!#6N$!uk$yQ3fQ3o!#]hRW!sZ$!sn%oO2O<S3zOBS3{!#722eQ3iQ3rQ3s!#72J!tq$3y!#72C!v-$3{!#72~!#72~!#728!wZ$|!#4uH|!#72m|!tO'!|1$}O3S3~!#7=k!uFJ~!#7=Sx!#EP:n!#EP%Q3@Q1Wg01J`S40g01LCS41!#E4&Q1WO2O1S42O2S43O2Q3CQ1WQ42!#EL93bQ43O4S44!#6qO!#E-%45!#6g$45!#6g&46!#4V+45!#6g+47!#6g145O2S48Q13Q47!#6gJ!t+23fO2S49!#5T$4:Q1aQ!sx&9!#5I$4;O2S4<O2S4=O2S4>O2S4?O2S4@!#6_2!t%3oO2S4A!t%&B!#6W+!u-%C!t4$A!t4&DO2S4EO2S4FO2S4GO2S4HO2S4I!#6W%4?!s+$H!#6W+4>Q1jQ4G!#6W%46Q4=!s+$FQ1u!s/$6!#6W%46!#6W&4:Q4<Q4BQ4E!#3O@49!tj$!#6W`45!x/$vQ1y!uk&J!#6W%3zOBS4K!#5n148Q4;Q4CQ4D!#5nI!t0%4J!#5nB!uE%4K!#5n~!#5n~!#5n7!vq%L!#3NG4L!#5nl4LQ3}O3S4M!#5cj!u;KM!#5cR4I!#5c94@!#5c/Q40Q!#5Y-V!#5Y$NO2S4O!#5Y+N!#5Y945Q4OO4S4P!#5Y+!#cjR!#T<-!$$},!#cU-S4QO1S4R!s2%SO1S4T!sD/U!#6I%U!#6I'V!#4@,U!#6I,W!#6I2UO2S4XQ13Q4W!#6IK!t+2YO2S4Y!#5F%ZQ1aQ!sx&Y!#5;%[O2S4\O2S4]O2S4^O2S4_O2S4`!#6I3!t%2hO2S4a!t%&b!#6I,!u-$c!t4$a!t4&dO2S4eO2S4fO2S4gO2S4!sf$i!#6I&_!s+$h!#6I,^Q1jQ4g!#6I&VQ4]!s+$fQ1u!s/$V!#6I&V!#6I'ZQ4\Q4bQ4e!#4&AY!tj$!#6IaU!u~$!#6I$!uk$j!#cX-4k!#6I2XQ4[Q4cQ4d!#6IJ!t0$4j!#6IC!uE$4k!#6I~!#6I~!#6I8!vq$l!#44Hl!#6Iml!#cX$4m!#6Ik!u;Jm!#6ISi!#6I:`!#6I-XQ2gQ1<!#}y$4nO2S4oO2S4pQ!#cM$!s9%q!#6E8UQ4oO4S4r!#6EV!#6604Q!#5l&sO1S4t!#5~-u!#5~%u!#5~'v!#3u,u!#5~,w!#5~2uO2S4xQ13Q4w!#5~K!t+2YO2S4!$1g%4zQ1aQ!sx&!$%9%4{O2S4|O2S4}O2S4~O2S50O2S51!#5~3!t%2hO2S52!t%%53!#5~,uO2S54Q13Q52!t4%55O2S56O2S57O2S58O2S59O2S5:!#5~%50!s+$9!#5~,~Q1jQ58!#5~&vQ4}Q4vQ57Q1u!s5$v!#5~&v!#5~'zQ4|Q53Q5!#pjA4y!tj$!#5~au!u~$!#5~$!uk$;!#5~-5<!#5~2xQ4{Q54Q55!#5~J!t0$5;!#5~C!uE$5<!#5~~!#5~~!#5~8!vq$=!#3iG5=!#5~l5=!#5~$5>!#5~j!u;K>!#5~R5:!#5~951!#5~7!#4q17Q4sO1S5?!#4_,5@O2S5AO2S5!~7$C!#6J%!s9%D!#6J8uQ5BO4S5E!#EiX!#60/5F!#60$5F!#60&5G!#4#+5F!#60+5H!#6015FO2S5IQ13Q5H!#60J!t+3YO2S5!#sa%5KQ1aQ!sx&!#sV%5LO2S5MO2S5NO2S5!s:$PO2S5Q!#602!t%3hO2S5!#sT%5!#sT,!u-%T!t4$!#sT%5UO2S5VO2S5WO2S5XO2S5!ti$!#sT&5P!s+$!#sT,5OQ1jQ5!#sT&5GQ5N!s+$WQ1u!s/$G!#60%5G!#60&5KQ5MQ5SQ5!#sTA5J!tj$!#60`5F!u~$v!{T$!uk$[!#60/!#sO25IQ5LQ5TQ5!#sOJ!t0%5!#sOC!uE%5!#sO~!#sO~!#sO8!vq%!#q:H5!#sOm5]!#60%!#sOk!u;K!#sOS5!#sO:5QeQ5CQ!#5895F!#58%_!#S{\EQ1EQ!#SW$!s$/S5`!#5G%`!#5G'a!#3>,`!#5G,b!#5G2`O2S5cQ13Q5b!#5GK!t+2YO2S5!#s_$S5eQ1aQ!sx&!#sW$S5fO2S5gO2S5hO2S5iO2S5jO2S5k!#5G3!t%2!sV$l!t%&m!#5G,!u-$n!t4$l!t4&oO2S5pO2S5qO2S5rO2S5sO2S5t!#5G&j!s+$s!#5G,iQ1jQ5r!#5G&aQ5h!s+$qQ1u!s/$a!#5G&a!#5G'eQ5gQ5mQ5p!#3$Ad!tj$!#5Ga`!u~$!#5G$!uk$u!#5G/v!#5G2cQ5fQ5nQ5o!#5GJ!t0$5u!#5GC!uE$5v!#5G~!#5G~!#5G8!vq$w!#32Hw!#5Gmw!#5G%x!#5Gk!u;Jx!#5GSt!#5G:k!#DQ6!vp%yO2S5z!#bj%XQ5y!#bj95`Q5zO4S5{!#bj^2t!#5h2|!#5h%|!#5h'}!#3_,|!#5h,~!#5h2|O2S6!{[$5~!#5hK!t+2YO2S61!#4e$6!t'$!sx%61!#4Z$63O2S64O2S65O2S66O2S67O2S68!#5h3!t%2hO2S6!#ra%6:!#5h,!u-$;!t4$!#rl%6<O2S6=O2S6>O2S6?O2S6@O2S6A!#5h%67!s+$@!#5h+66Q1jQ6?!#5h&}Q65!s+$>Q1uQ5}!t^$!#5h$}!#5h&62Q64Q6:Q6=!#3I@61!tj$!#5ha!s%$!#5h%!uk$B!#5h-6C!#5h160Q63Q6;Q6<!#5hJ!t0$6B!#5hB!uE%6C!#5h~!#5h~!#5h8!vq$D!#3SG6D!#5hl6D!#5h$6E!#5hj!u;KE!#5hR6A!#5h968!#S;C!#a1'MO1S6!$ya02S6GO2S6H!#66'6G!#66:|Q6HO4S6I!$8HS!tP$!#qA/6J!#6+$6J!#6+&6K!#3{+6J!#6++6L!#6+16JO2S6MQ13Q6L!#6+J!t+23fO2S6N!#5%%OQ1aQ!sx&N!#4v%PO2S6QO2S6RO2S6SO2S6TO2S6U!#6+2!t%3oO2S6V!t%&W!#6++!u-%X!t4$V!t4&YO2S6ZO2S6[O2S6\O2S6]O2S6^!#6+&T!s+$]!#6+,SQ1jQ6\!#6+%6KQ6R!s+$[Q1u!s/$K!#6+%6K!#6+'OQ6QQ6WQ6Z!#3eAN!tj$!#6+`6J!x/$v!{P$!uk$_!$$d-6`!#6+2MQ6PQ6XQ6Y!#6+I!t0%6_!#6+C!uE$6`!#6+~!#6+~!#6+7!vq%a!#3oHa!#6+ma!$$d$6b!#6+k!u;Jb!#6+S^!#6+:U!$$d/!%3j'6c!$$R&!s9'!#5Y76JQ6cO4S6d!#5YV!#5\$S!#Dd/6e!#5^%e!#5^'f!#3U,e!#5^,g!#5^2eO2S6hQ13Q6g!#5^K!t+1!#5^$!%%l%6jQ1aQ!sx&i!#4P%kO2S6lO2S6mO2S6nO2S6oO2S6p!#5^3!t%2!sL$q!t%&r!#5^,!u-$s!t4$q!t4&tO2S6uO2S6vO2S6wO2S6xO2S6y!#5^&o!s+$x!#5^,nQ1jQ6w!#5^&fQ6m!s+$vQ1u!s/$f!#5^&f!#5^'jQ6lQ6rQ6u!#3?Ai!tj$!#5^ae!x/$!#5^$!uk$z!#5^/!$F426hQ6kQ6sQ6t!#5^J!t0$6z!#5^C!uE$6!$F4~!$F4~!$F48!vq%!$ClH6!$F4m6|!#5^%}!#5^k!u;J}!#5^Sy!#5^:p!$7D0!#Dd%@O2S6~O2S70!$7:'6~!#5c:eQ70O4S71!$d;D!#E_1EQ3EO1S72O1S73!#5e,74!#5e$74!#5e&75!#3\+74!$d3$76!#3\$77!#5d+74O2S78Q13Q76!#3\$79O2S7:O2S7;O2S7<O2S7=O!$d33!t13!$d3'7>!t6&?!#4l+!t6%@!t6$>!t6&AO2S7!sO$CO2S7DO2S7EO2S7F!#4l%7=!s+$E!#4l+7<Q1jQ7D!#4l%75Q7;!s+$CQ1u!s/$5!#4l%75!#4l&77Q7:Q7?Q7B!~MA76!tj$!#4l`74!v'$vQ1y!uk&G!$d337H!#4q178Q79Q7@Q7A!#4qI!t5%7G!#4qB!uJ%7H!#4q~!#4q~!#4q7!vv%I!~\H7I!#4ql7I!$d3$7J!#4qj!u;KJ!#4qR7Ff!$d3G!}{22jO2S7K!#Ai'!~x&K!#A^1!$ch674!%&3$7L!#aVI5@!#a0%@!#4c'M!t[,5@!#CJ+7N!#a02@O2S7O!tj$N!#CJJ!t+3YO2S7P!#4Y%Q!ud$!sx%P!#4N%RO2S7SO2S7TO2S7UO2S7VO2S7WQ!#5a2!t%2hO2S7X!t%&Y!#a0,!u-$Z!t4$X!t4&[O2S7\O2S7]O2S7^O2S7_O2S7`!#5\&V!s+$_!#5\,UQ1jQ7^!#5\&MQ7T!s+$]Q1u!s/$M!#5\&M!#5\'QQ7SQ7YQ7\!#38AP!tj$!#a0a@!u~$!#a0$!uk$a!#a0-7b!#5W2OQ7RQ7ZQ7[!#a0J!t0$7a!#5WC!uE$7b!#a0~!#a0~!#a08!vq$c!#3BHc!#5Wmc!#a0$7d!#5Wk!u;Jd!#5WS`!#5W97W!#~;?@!#~;$7e!$CqX!%71/7f!#Bu%f!#58'g!#3/+7f!#58,h!#5817fO2S7iQ13Q7h!#58K!t+2YO2S7j!#45%kQ1aQ!sx&j!#4&%lO2S7mO2S7nO2S7oO2S7pO2S7q!#583!t%2hO2S7r!t%&s!#Cn,!u-$t!t4$r!t4&uO2S7vO2S7wO2S7xO2S7yO2S7z!#58&p!s+$y!#58,oQ1jQ7x!#58&gQ7n!s+$wQ1u!s/$g!#58&g!#58'kQ7mQ7sQ7v!~qBj!tj$!#Cnaf!u~$!#Cn$!uk${!#58/|!#582iQ7lQ7tQ7u!#CiJ!t0$7{!#58C!uE$7|!#Ci~!#Ci~!#Ci8!vq$}!~{I}!#58m}!#58%!$p_k!u;K!$p_S7z!#58:q!#oBF!#4`'s!#_@-O1O1S80O2S81O2S82!#oG'8!%7D:7fQ82O4S83!#61I80!#5m$80!#5m&84!#3d+80!#5m+85!#5m1!th%6Q13Q85!#5mJ!t+3YO2S8!$qk$S88Q1aQ!sx&!$qc$S89O2S8:O2S8;O2S8<O2S8=O2S8>!#5m2!t%3hO2S8?!t%&@!#5m+!u-%A!t4$?!t4&!sJ$CO2S8DO2S8EO2S8FO2S8G!#5m%8=!s+$F!#5m+8<Q1jQ8E!#5m%84Q8;!s+$DQ1u!s/$4!#5m%84!#5m&88Q8:Q8@Q8C!#3N@87!tj$!#5m`80!u~$vQ1y!uk&H!#5m-8I!#5m186Q89Q8AQ8B!#5mI!t0%8H!#5mB!uE%8I!#5m~!#5m~!#5m7!vq%J!#3XG8J!#5ml8J!#5m$8K!#5mj!u;KK!#5mR8G!#5m98>eQ4pQ!$`r980!$`r$8L!$`r\NO1S8M!#6G-N!#5@%N!#5@'O!#37,N!#5@,P!#5@2NO2S8QQ13Q8P!#5@K!t+2YO2S8!$PS%8SQ1aQ!sx&!$PH%8TO2S8UO2S8VO2S8WO2S8XO2S8Y!#5@3!t%2hO2S8!%uJ%8[!#5@,!u-$\!t4$Z!t4&]O2S8^O2S8_O2S8`O2S8aO2S8b!#5@&X!s+$a!#5@,WQ1jQ8`!#5@&OQ8V!s+$_Q1u!s/$O!#5@&O!#5@'SQ8UQ8[Q8^!~yBR!tj$!#5@aN!u~$!#5@$!uk$c!#5@/d!#5@2QQ8TQ8\Q8]!#5@J!t0$8c!#5@C!uE$8d!#5@~!#5@~!#5@8!vq$e!#3'He!#5@me!#5@%f!#5@k!u;Jf!#5@Sb!#5@:Y!#D/7!}i$gO2S8!s0$i!#C_&!s9$j!#5l8NQ8hO4S8k!$C;X!#5d0l!#5d%l!#5d'm!#3[,l!#5d,n!#5d2lO2S8oQ13Q8n!#5dK!t+2YO2S8!%D?%8qQ1aQ!sx&!%D4%8rO2S8sO2S8tO2S8uO2S8vO2S8w!#5d3!t%2!vo$!%d}$S8y!#5d,!u-$z!t4$!%e$$S8{O2S8|O2S8}O2S8~O2S90O2S91!#5d&vQ1RQ90!#5d,uQ1jQ8~!#5d&mQ8!s+%}Q1u!s/$m!#5d&m!#5d'qQ8sQ8yQ8|!#3EAp!tj$!#5dal!u~$!#5d$lO2S92!#5d-93!#5d2oQ8rQ8zQ8{!#5dJ!t0$92!#5dC!uE$93!#5d~!#5d~!#5d8!vq$4!#3OG94!#5dl94!#5d$95!#5dj!u;K5!#5dR91!#5d:w!#RmB2q!#4T'2S96O2S97!#RV'96!#RV98lQ97O4S98!$`va!s5,J!#6&'99!s,%!&7x,S9;!#6>$9;!#6>&9<!#45+9;!#6>+9=!#6>19;O2S9>Q13Q9=!#6>J!t+3YO2S9!#R;%9@Q1aQ!sx&!#R0%9AO2S9!sD$CO2S9DO2S9EO2S9F!#6>2!t%3hO2S9G!t%&H!#6>+!u-%I!t4$G!t4&JO2S9KO2S9LO2S9MO2S9NO2S9O!#6>%9E!s+$N!#6>+9DQ1jQ9M!#6>%9<Q9C!s+$LQ1u!s/$<!#6>%9<!#6>&9@Q9BQ9HQ9K!#3w@9?!tj$!#6>`9;!u~$v!{b$!uk$P!#6>/Q!#6>19>Q9AQ9IQ9J!#6>I!t0%9P!#6>B!uE%9Q!#6>~!#6>~!#6>7!vq%R!#4%HR!#6>mR!#6>%S!#6>k!u;JS!#6>SO!#6>99FeQ8iQ!#DP99;!#DP$9T!#S>X!#580!%Cp%9!%Cp'9!%Ag,9!%Cp,9!%Cp29UO2S9XQ13Q9!%CpK!t+3YO2S9!%Cp%9ZQ1aQ!sx&!%Cp%9[O2S9\O2S9]O2S9^O2S9_O2S9!%Cp3!t%3hO2S9!%Cp%9!%Cp,!u-%c!t4$!%Cp%9dO2S9eO2S9fO2S9gO2S9!sf$!%Cp&9_!s+$!%Cp,9^Q1jQ9!%Cp&9VQ9]!s+$fQ1u!s/$!%Cp&9!%Cp'9ZQ9\Q9bQ9!%CpA9Y!tj$!#58aU!u~$!#58$!uk$!%Cp/9!%Cp29XQ9[Q9cQ9!%CpJ!t0%9!%CpC!uE%9!%Cp~!%Cp~!%Cp8!vq%!%A[H9!%Cpm9!%Cp%9!%Cpk!u;K!%CpS9!%Cp:9`!#aP>9!%CD%9n!#aP\7Q9!&W229o!#5B%o!#5B'p!#39,o!#5B,q!#5B2oO2S9rQ13Q9q!#5BK!t+2YO2S9s!#4?%tQ1aQ!sx&s!#44%uO2S9vO2S9wO2S9xO2S9yO2S9z!#5B3!t%2hO2S9{!t%&|!#5B,!u-$}!t4${!t4&~O2S:0O2S:1O2S:2O2S:3O2S:4!#5B&yQ1RQ:3!#5B,xQ1jQ:2!#5B&pQ9wQ9pQ:1Q1u!s5$p!#5B&p!#5B'tQ9vQ9|Q:0!~{Bs!tj$!#5Bao!u~$!#5B$oO2S:5!#5B-:6!#5B2rQ9uQ9}Q9~!#5BJ!t0$:5!#5BC!uE$:6!#5B~!#5B~!#5B8!vq$7!#3,G:7!#5Bl:7!#5B$:8!#5Bj!u;K8!#5BR:4!#5B:z!#5B?o!#5B$:9!#5BY7Q72!#5=/::!#5=$::!#5=&:;!#34+::!#5=+:<!#5=1::O2S:=Q13Q:<!#5=J!t+3YO2S:!$P_%:?Q1aQ!sx&!$PT%:@O2S:AO2S:!sI$CO2S:DO2S:E!#5=2!t%3hO2S:!%Dh$S:G!#5=+!u-%H!t4$F!t4&IO2S:JO2S:KO2S:LO2S:MO2S:N!#5=%:D!s+$M!#5=+:CQ1jQ:L!#5=%:;Q:B!s+$KQ1u!s/$;!#5=%:;!#5=&:?Q:AQ:GQ:!#O}A:>!tj$!#5=`::!u~$v!za$!uk$O!#5=/P!#5=1:=Q:@Q:HQ:I!#5=I!t0%:O!#5=B!uE%:P!#5=~!#5=~!#5=7!vq%Q!#3$HQ!#5=mQ!#5=%R!#5=k!u;JR!#5=SN!#5=9:E!#a'/g01Md!&yd$!&D\'2S:SO2S:T!#`y':S!#`y9::Q:TO4S:U!#`yX!$_S/:V!#5h%V!#5h'W!#3_,V!#5h,X!#5h2VO2S:YQ13Q:X!#5hK!t+2YO2S:!#}P%:[Q1aQ!sx&!#}E%:\O2S:]O2S:^O2S:_O2S:`O2S:a!#5h3!t%2hO2S:!%Dg$S:c!#5h,!u-$d!t4$!%Dj$S:eO2S:fO2S:gO2S:!sa$iO2S:j!#5h&`!s+$i!#5h,_Q1jQ:h!#5h&WQ:^!s+$gQ1u!s/$W!#5h&W!#5h'[Q:]Q:cQ:f!#3IAZ!tj$!#5haV!u~$!#5h$!uk$k!#5h/l!#5h2YQ:\Q:dQ:e!#5hJ!t0$:k!#5hC!uE$:l!#5h~!#5h~!#5h8!vq$m!#3SHm!#5hmm!#5h%n!#5hk!u;Jn!#5hSj!#5h:a!#5h2OU!#5h4oO2S:p!#5h+o!#5h:VQ:pO4S:q!#DW[!%5%0S:r!#5m%r!#5m's!#3d,r!#5m,t!#5m2rO2S:uQ13Q:t!#5mK!t+2YO2S:!&cz$S:wQ1aQ!sx&v!#4_%xO2S:yO2S:zO2S:{O2S:|O2S:}!#5m3!t%2hO2S:!%Dl$S;0!#5m,rO2S;1!t4$!%Do$S;2O2S;3O2S;4O2S;5O2S;6O2S;7!#5m&|Q1RQ;6!#5m,{Q1jQ;5!#5m&sQ:zQ:sQ;4Q1u!s5$s!#5m&s!#5m'wQ:yQ;0Q;3!#3NAv!tj$!#5mar!u~$!#5m$!uk$8!#5m-;9!#5m2uQ:xQ;1Q;2!#5mJ!t0$;8!#5mC!uE$;9!#5m~!#5m~!#5m8!vq$:!#3XG;:!#5ml;:!#5m$;;!#5mj!u;K;!#5mR;7!#5m:}!#~\:HO1O2S;<O2S;=!#5h';<!#5h:rQ;=O4S;>!#~M_!s/+K!#5t-!#5|';?!#5|$;?!#5|&;@!#3s+;?!#5|+;A!#5|1;?O2S;BQ13Q;A!#5|J!t+3YO2S;C!#4y%DQ1aQ!sx&C!#4n%EO2S;FO2S;GO2S;HO2S;IO2S;J!#5|2!t%3hO2S;!$sA$S;L!#5|+!u-%M!t4$!$sO$S;NO2S;!s0$PO2S;QO2S;RO2S;S!#5|%;I!s+$R!#5|+;HQ1jQ;Q!#5|%;@Q;G!s+$PQ1u!s/$@!#5|%;@!#5|&;DQ;FQ;LQ;O!#3]@;C!tj$!#5|`;?!u~$v!{H$!uk$T!#5|/U!#5|1;BQ;EQ;MQ;N!#5|I!t0%;T!#5|B!uE%;U!#5|~!#5|~!#5|7!vq%V!#3gHV!#5|mV!#5|%W!#5|k!u;JW!#5|SS!#5|9;J!#5|0!'N9/;X!#5t'!s>/!#5|7;?Q;XO4S;YO3Q2@g01Q@!sA%O2S;Z!y`%;ZO1S;[Q2fQ;ZQ;Yf0O3Q!s6,>!s61:q!s62U!s629!s619n!s62T!s628!s618k!s62L!s623!s617e!s62!sV271!s616d!s62I!s615{!s62_!s62E!s614r!s62P!s624!s613a!s62D!s612o!s6+pg01Q`Q2nO1S;\g01RBS;]fgg01SbS;^Q;^Q2cQ1<!';K$5Q2eO1!'<f$!$gl8!&+=-O2!#K`'UD!'Qo$!yc&2O2O3S;_!sj'OO2S;`!sT+W1!sT1S;aO2S;bO3S;cQ;`Q1XO4Q;\Q2`Q;\f0g01X^S;d!zN$bO2O3i2;1opB012;g01Y@fgQ;_Q;`Q;aQ2pQ1y!{,$!#6&$Sf!$e~$Q1BO2i2<1z!s_$<!#5mPX!}:<1!#O#7!'XA%;`O2g01ZkQ1O!t3EP!t3=P!t3'!u,QS!sx=Q!#3A73O6O5Q!y:&\MQ;cf0O2!w['g01^6fgf0Q;c!#30$g01_aS;e!z7$!#3D%O2S;fQ2of1fbQ!sA%;fQ3Df2fa!s6-af3f`!s6,44f4f_!s6-Pf5f^!s6-rf6f]!s6,5Ef7f\!s6-_f8f[!s6-{f9fZ!s6,6If:fY!s6-df;fX!s6,71f<fW!s6-Lf=fV!s6-ef>fU!s6,83f?fT!s6-Lf@fS!s6-kfAfR!s6,98fBfQ!s6-TfCfP!s6-nfDfO!s6,:9fEfN!s6-UfFfM!s6-qfGfL!s6,;>fHfK!s6-YfIfJg01`B!s8%O2!#>R+!s$Oi2=5PLL24!y9$=i2>!s5$3!s5$>i2?!s5$2!s5$?i2@!s5$!'=U$@i2A!s5$!z%%Ai2B5PLL1!z+%Bi2C!s5$!zA%Ci2D!s5$7!s5$Di2E!s5$!zp%Ei2F!s5$!{,%Fi2G!s5$!td%Gi2H!s5$!td%Hi2I!s5$!td%Ii2J!s5$!td%Ji2K!s5$!td%Ki2L4PLL!tc%Li2M4PLL!tb%Mi2N4PLL!ta%Ni2O4PLL!t`%Oi2P4PLL!t_%Pi2Q4PLL!t^%Qi2R4PLL!t]%Ri2S4PLL!t\%Si2T4PLL!t[%Ti2U4PLL!tZ%Ui2V3PLL!s3$Vi2W4P!w0'Wi2X4P!w/'Xi2Y4P!w-'Yi2Z4P!w,'Zi2[4P!w+'[i2\4P!w''\i2]4P!w&']i2^4P!w%'^i2_4P!w$'_i2`4P!w#'`i2a4P!v~'ai2b4P!v}'bi2c4P!v|'ci2d4P!v{'di2e3P!vz&ei2f3P!vy&fi2g3P!vx&gi2h3P!vw&hi2i3P!vv&ii2j3P!vu&ji2k3P!vt&ki2l3P!vs&li2m3P!vr&mi2n3P!vq&ni2o2P!vp%o!#9I$Q;]f4g01`c!#:#-!#_=&!%]1%4!#:$+dQ2n!#:\'bP!#:~$ei2p2H!tL%pi2q2H!tK%qi2r2H!tJ%ri2s1H!s1$si2t4segspB012to").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma wseg_dataN {RCa1 : RunCtx}  : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x22000) 0x72000 = true.
  Proof. exact wseg_data. Qed.  (* [comment removed for export] *)

  Lemma range_disjoint_subN : forall lo n c i, range_disjoint_b lo n c = true ->
    (lo <= i)%Z -> (i + 1 <= lo + Z.of_nat n)%Z -> range_disjoint_b i 1 c = true.
  Proof.
    intros lo n [c w] i H Hlo' Hhi'. unfold range_disjoint_b in *. cbn [fst snd] in *.
    apply orb_true_iff in H. apply orb_true_iff. rewrite !Z.leb_le in *. cbn [Z.of_nat Pos.of_succ_nat]. lia.
  Qed.

  Lemma missb_subN : forall lo n i, D_main_missb lo n = true ->
    (lo <= i)%Z -> (i + 1 <= lo + Z.of_nat n)%Z -> D_main_missb i 1 = true.
  Proof.
    intros lo n i H Hlo' Hhi'. unfold D_main_missb in *.
    apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    apply Z.leb_le in H2. apply Z.leb_le in H3.
    apply andb_true_iff; split; [apply andb_true_iff; split|]; [| apply Z.leb_le; lia | apply Z.leb_le; cbn [Z.of_nat Pos.of_succ_nat]; lia].
    apply forallb_forall. intros c Hc. apply (range_disjoint_subN lo n); [|lia|lia].
    apply (proj1 (forallb_forall _ _) H1). exact Hc.
  Qed.

  Lemma kimg_okN : forall lo hi, D_main_missb lo (Z.to_nat (hi - lo)) = true -> (lo <= hi)%Z -> (hi <= 0x94000)%Z ->
    kentry_ok (run_segments RSEGS rc_inp rc_sp rc_mb) EN mem (KImg lo hi).
  Proof.
    intros lo hi Hb Hle Hhi'. pose proof Hlo as HLO. pose proof Hhi as HHI.
    assert (Hlo0 : (0 <= lo)%Z).
    { unfold D_main_missb in Hb. apply andb_true_iff in Hb as [Hb _]. apply andb_true_iff in Hb as [_ Hb].
      apply Z.leb_le in Hb. exact Hb. }
    cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    rewrite (main_entry_mem_data sp0 inp mbase rdraw tid regs mem ME) by (rewrite u_small by lia; unfold stack_max_size; lia).
    apply (D_main_none sp0 inp rdraw tid i Hva); [lia | lia |].
    apply (missb_subN lo (Z.to_nat (hi - lo))); [exact Hb | lia | rewrite Z2Nat.id by lia; lia].
  Qed.

  Ltac kimgN := apply kimg_okN; [vm_compute; reflexivity | lia | lia].

  Ltac kw_preN :=
    split; [lia|]; split; [lia|];
    unfold adenot; cbn [a_base a_off edenot]; unfold v_addi; rewrite u_small by lia; rewrite Z.add_0_l.
  Ltac kw_dataN L :=
    kw_preN;
    rewrite (main_entry_rdn_data sp0 inp mbase rdraw tid regs mem ME) by (rewrite u_small by lia; unfold stack_max_size; lia);
    rewrite (L (run_segments RSEGS rc_inp rc_sp rc_mb)); try reflexivity.
  Ltac kw_memN L := kw_preN; rewrite (L (run_segments RSEGS rc_inp rc_sp rc_mb)); try reflexivity.
  Lemma keN6 : ev EN 6 = canary_w rdraw. Proof. reflexivity. Qed.

  Lemma know_imageN : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) EN mem kn_image.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8MainEntryN ()) [] "#&Wrp%1p%2p%3p%4p%5p%6p%7p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=!u],@!s,%A!s8,BO1!s$b2g01<0p,3tidO1g00JlS1CQ!yt$@AS1DQ18Q!v=$tidO2S1EO2g00M0S1FQ1Eg00O[S1G!vD'!w'&H!s6$!vx$IO2S1JO2!t8$_aS1Kg01dGS1Lg01f0S1Mg01g`g01hYg01jlg01lMS1NO1g01nEQ!s0&oe!s0$O4S1Og005VS1Pp,3memO3S1Qg021Eg022nS1Rg00DIS1SQ1DO1!x/O3Q1;!u8%T!vR=S1UO2S1V!t#R!s/%!{q&S1WO1S1X!t4?YO2S1Zg016iS1[Q1Lg024VS1\!tG$BO1S1]!tR7!}<+!s2/!uF:S1^!s,%_O2S1`Q!t6$Q!t1&3Q!sD'a!t6=2!~X1!uH+S1b!s1,c!t@/!y]$eQ!uI'6?S1fQ1RQ!wv83Q!sc1gO2S1hg00:9S1iQ!s%7g00:XS1j!sY'kO1S1lO1S1mO1S1n!s<%o!t>$gO1O3S1p!uo'!tW@!s2/bO1S1q!sq%rO!vp0sO2S1tQ1lg027hS1uQ!tG%vO3S1w!w%1!t&/3Q!sp3x!w==q!sJ'y!sW/zO2S1{!t17!s_%!sS0|!{#L3Q1W!th1}O1S1~!s2$20!s?-21O2S22!tP<!sS13!uV:~O1S24!t@025O2S26!wn8!sB%7Q1oQ1uQ1nO1S28O3S29!tV:!tY%!t/2:!v,:3Q1}!sJ';!sW/<O2S2=!ua=!sS0>!wR4!xc+!t>53!s2-:!sf%?!ss/@!s1,!#8['!s7'BO2S2C!uo?13Q!s]5D!tn:!z\-2@O1S2E!sV%FO1S2G!sl3HO2S2I!wk9!sB$JQ1oQ!wc%K!tr=!t=%GO1S2LO1S2M!t2/N!w/4!sE0OO2S2P!#4w3!us/L!u'1Q!xg<!u\%RO1S2SO1S2!#6C,S2UO2S2V!ub9!sB$W!zO'kO1O3S2X!yA=!t#0Y!zk7S!u&1ZO2S2[!v`C!u0$\O1S2]!sc/^!tN4!sE0_O2S2`!uO9!sB$aQ!#6<%1Q1AO1S2b!uW%c!|}@\!u81d!u&9!sV,E!sT/e!s3/fO2S2g!vl=!sS0h!xL:!s%;3Q!|z/!s$9S2iO2S2j!tQ%g029OQ1v!t7$4!#9-%3!s%4!#Ff1S2kO3S2l!u=-DQ2bO2S2mg00RIS2nQ1L!vx%oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3g00HXS35g00KGS36Q1DQ36Q1C!s%$0Q1Dg00I6S37f0Q1UO2S38O2!sC$FQ38Q1J!s4&0Q1DQ1YO2S39Q10Q37!sE$YO2!sJ$!s$%Q36g009BS3:!sX%f1O2S3;!sW%f2g00N1S3<f1O1O2!su&=g00;7S3>g00]1S3?g02;8S3@Q1O!#D=$g00FJS3AQ1>!tF$7f4!tz$f3O2O2f2O4g00]QS3BO3pB1000!s+%i201mpB1120i211d!s1$1O2i221zpB0122g02<8S3!v,,Q37!u`$!v%$D!v%,D!v%+!uv,D!uv3S3EQ36Q3:Q3;Q3=Q3>Q3?Q!u@-Q!u;,D!u4,Q!u/3!u&%!t}%S3Fg0!xL$GQ1HQ1IO2S3HQ1F!tu$HO2S3I!we'IO2!s?'JO2S3J!s{/S3K!sN'!s\$Lg00P8S3Mg00PTS3N!t,%f1O3pB0!v]$32Ha!vF$3S3OQ3LQ3M!si'JO2!tz-3S3PQ2ng00RiS3QO1g00SUS3RQ!s3%19oS3SQ36!s@$TSS3T!s3'bWS3Ug00UUS3V!s;'V@S3Wg00V_S3XQ3Xg00W?S3Yg00U1S3ZQ!sQ&Q3WQ!sG$Q!sB$W_S3[!zC%YPS3\!{Q$DO2S3]g00aNS3^g00ZZS3_!wn$]Q!sJ&!x\$`O3S3a!yc$[=S3bO7Q3U!t87Q!tO9Q!tJ$Q3ag00c;S3cg00cbS3d!s<$!t7%!w@$eQ1>O3S3fO4Q!t5]]Q3^!s}'!|W$g!su+!s^@!uq%aQ3gO3!si$!tU'!s$%g00[]!sf,!t$$hg00\?f0!}x$F0S3i!{>$BO2S3j!{L%g00^1f0f!~d$BO3dg00^]!wG%f1O3O4S3ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q3Ef0i277__arith!s<$7i286__sat0!s6$8i29!s6%1!s6$9!}8/g02<S!}431UO2!}?,1Uf3O2S3lO2S3mg02>>g02>]g02?:g02?\g02@>S3nQ!s%$g02@`!#8G13of2Q1UQ2iQ3i!yg'!s1&2iO2!vA$6!t<%Q3<Q3oO1O2Q2iO3dQ3HQ3KQ3OQ!|Q$!|?$Q!|G&Q!|B&Q!|=&!xHB\!t>'S3p!xH0Q3hQ3k!w<%!w0%!w#&10Q2i!#33%qf!vo%7!vu%!vk'qeg02ABQ1NO1Q35!t7$l!uZ$0Q1Uf0O2!#6H&18lS3rf2O1!#6I&<f2O1O2S3s!u\0!#4x%!#=[$!#En'!#Vg$3t!s,%uO1S3vO2S3wQ!#57'3v!#57+!sj$!sH%x!#4:,000S3y!#4Z%!#5&$3v!#5&+!#4|&z!#4|/!sh0!sF${g00Q8!#[s&<O1S3|O2S3}!#5V&?O2!sc'|!s1'g00QiQ1?!s9$!tb3~!wc$!xN1g00T5S40Q36f1O2S4!xX+g00`jS42!~vZg00XmS43!wn$4O2S44!xy&S45g00b5S46Q3X!yiD`!y^$!#39$`Q44O3S47!#36&8!yn;i2:4__x1!w4$:!yC'Df0!vH&U!}/&!uj$8!wB0:f0f:f!s:$!zJ+9i2;!~A%!s<%;i2<!s6%3!s6$<i2=!s6%!tT%=i2>!s6%!t^%>i2?4cstr!s4$?!#^>$Q3mO2S49g00_<S4:!{<$!z|%!zm3wQ3yQ3zQ3{Q3}Q!x8%!s%%1[Q3Qg02C=g02CiS4;Q36g02DRS4<!sG$lO2Q!s<$Q!s7&kO2!s1'jO2O3O3g02E;O2!y3'O3!y5,19QS4=!t;$!~h%f1Q!s6%!yK%3O2f2!sB'O!xR$!#30%!yQ\Q!yL%3tO2S4>!#3G&!yD'!s}X!yU$44Q4>!#9h%g!s}J45!tGa!#;c$7O2S4?!uQ,13!#3s$2!tT3!#<u\!{z+!sSA47Q3c!#<_/8!s$%!|W;!|O%i2@4__x!#6g$@i2A4__x3!s4$AQ!zJ,!|q$2O2S4@!#Ex$f1f3!#H5%Q!s:%17f4!#IG-!}=%4O2S4A!#6Y$4A!#FN%!#Ef1!#Er0:!s+$@!s+$Af0Q3<f9O1Q1?f:f6f7f8!#o>$O7!}|/!}r%!}h%!}^%!}T%!}L%O2S4BO6!#9Y237!t,%3!#;x&!#9e%!}bR!#<G2!|S/2O2f!#<Y'!|Qc!{R+!z%%!#:v%2S4C!{b;!svG7Q!sf+p!#6|C!yK%!yC%!y2,37f0f!#N4&!s7%Q48f2!vt+!xK3!xE+f:f7O3!x8MQ49Q4BO6O>i2B2Hm!tX$Bi2C2Hd!s2$C!s+$!#<z$1O4Q1CQ3EQ3FO2e!#7B&!#C/$DO2S4!s'$EQ4:!zo$!#AcN!#G|\]!#GqH]!~,2!#BF<!#SH'DO2Q3JO2!#BK6O2S4FO!#TL/!}X$8Q1>g00A;S4GQ1Pg02EgS4HQ1VO1!#q=$2GNS4I!s7&S4!#Tc&FQ4J!#Qn44J!#Tf5!#QkG4J!#QkI!x8$Cg02I4S4KQ1PQ1VQ1YO3!t8Jg02J_!s]%!#U=-!tBEMQ1OQ!#sM&Q1ZO4eQ1KQ1LQ1QQ1`Q34g02LLS4LQ1]Q1_Q!#L-+2NES4MQ1]g02P9S4Ng00J1S4OQ1_Q1]O2O1!#LJ&!#Hvf1]O2!#O$,_O2S4P!#H~E!u,$!yV,!tYa4P!#3Z/!tF@_Q2i!tF,O5!vv-eQ33Q4LQ1aQ1d!vq+Q4MQ1aQ4NQ4OQ1dQ1a!vbta!vb0dO2S4Q!uBGa!sS$!vbjQ!vbMd!vb=pQ32!#;C%!#`2&g02PYS4RQ1oQ1oO2S4S!~z2f0Q1gO2S4T!~P,T!#`C13<Q1oO1S4UO2S4V!~c'TQ4U!~c2>g01Q`Q3Rg00;QS4WQ19!#|,%O1S4XO1S4Yg01RBS4Z!#`+,2Q3S4[!}e$hO2Q1oO4g01X^S4\Q4Xg01FCS4]Q1o!#7~&!u%$^O2O2S4_O3S4`!#?X$!#=o$CQ!u^4Q1D!s\&aO2S4b!ub'a!#Qr$4cQ1CQ!uR,a!uR$S4d!sE&eO2S4fO2S4!sj$hQ4`O2S4ig01>MS4j!t?$0Q11!ud$S4kQ4kO2S4lg00MLS4mQ3:!xY$R!vl$0g02RZS4nQ1oQ4k!#U?%!sY%o!s:&4oO<!{Ig!s|%pQ3^Q4!yyD4l!yq+4S4q!vi$hQ4`Q4jQ4h!vB$!vY$!vN%!v{%!t/%r!vY-!s7$s!vY&tO2S4uO2S4vO2S4wg01?8S4xQ4bQ4g!s+$vg01?aS4y!s4$bQ3ip-0Q4bO2O3Q4xQ4cQ4f!s+$uQ4y!s/$c!sK'c!sK+VQ4eQ4rQ4tQ4mQ!#@E+6f0i2D1x!y4$D!s9%Q36g01@GQ10f1f0O2O1i2E1y!sJ$E!sP%S4z!#<_$!#Z1&DO2S4{Q4UQ4kg017cS4|!xF&!s%&<!s%$6f!#@$$D!s10:!sm&3<f0O1!zk&DS4}!x^-S4~O<S50!u74!u2,4zQ4dQ4sg01@eS51!tL-!s%+7!tR;!s1-7!sS'i!v&%AK!v5+An!#Iq$0O2O4!tw&0i2F1n!s1$FS52!xU$a!zv'aO2!v4%Q4~OBQ1JQ1J!vS'JO2S53O<O6O6O6!#B]~!#B]-!#et1gO2S54O3S55!{h+!t'V55!#C5/!#OU^!}@'S56!#I6F55Q4p!#eD7!~%=w!#DP74!#8q/3>Q4YQ!#72,!#6_%!#8]$oO4Q4_O3!#6V&!s_%g!s_>f0O2S57!sa$S58!sd2!sX'g01`c!$;d$p,3inpp,5rdraw!$8a%4S59Q4^!sl&:Q4Y!t>%f0!sw$i2G1o!s|$GS5;!t#'_Q5;Q3i!s2%O2Q5:g02S<!t5=Q1OO5O6!u;0!tC&g02ToS5!sc3mbase!sk1p,4regs!se%p,2MEQ1O!sm%!vN0!#Q?&4UO2Q4OQ1?g02VeO2S5=!#:W&S5>Q4j!#6F%1g!#9y$5?!sU+WbS5@Q5@Q4kQ11Q1@O1S5AO2Q5AO2S5BO2S5C!#NY'1g!#7/$5DQ!s<$!#3Y?5?Q5DQ!#3T^52Q1g!uc$!~V%g!~r15CQ5C!sB&5CO2S5EO<!#T#D!#S|31!#Sc_!#Zc%!#cQ'5F!#SKN54!};'g00XJ!sw$4g02X?S5G!sG$!s+$4p!#3}%!w]%HO3Q5HO3O3S5I!#T%I!v`$0Q17!|^%JQ10Q5DQ4Of1Q!xV%K!#cz2Q1?!#Y%%2S5L!~W-!#Sr;O4!s}$?Q5=!#S>+4^O2Q4:!x7$!#7Q~!#7Q'54!#S0G54!#S0Tg!#]#$1g!#Ez%!#5f72O6O<O6Q4ag02XbS5M!$=X$6Q4EQ4FO!#5A5g02YCS5NQ4!t3'!#6#&e!#5n55NQ4GQ1PQ4HQ1hO1O2S5OQ4I!s3$S5P!sf14`eO4!#Wx$4SQ4iO2e!tW+1!#FV7!w}$5OO2Q5PO2S5Q!#I?'5Q!#I?'!#FX'5Q!#I+3!#Gb$e!t,,!#Sv%hQ4UO3!sE,!#Rx1p!#Rx0wQ31Q35Q4WQ1>O1S5R!#6d%5R!sz$RQ1l!#KJ$5!t3/tQ3<Q1lO1S5TO3S5U!v`6!#J8%tO2Q1lO4S5VQ4\Q4XQ4]Q1lf0!u>$3O2O2i2H1b!|Q$H!#Lx1Q5!#Lh6sO2S5W!vO,W!#Lh15TO2S5X!vZ'W!s7$!#L`0Q4YQ!t_1!$LF&O2S5YO3S5Z!#Kb05!#Kb7!tY$[O2S5\!t\'[!#At%]!u6$!tT+[!te&^!sE&_O2S5`O2S5aO2S5bQ5ZO2S5cQ4j!t:$!#K]$:O1S5d!#8a%eQ!#KX3Q4nQ1lQ5d!#7K&dO2S5f!#KSq!s|%g!#KSH5e!#KS+!vW$bQ5Z!uL$b!v0$!vG$!v<%!wu&!t+$h!vG-!s7$!#z>%5jO2S5!uv$lO2S5mQ4xQ5\Q5a!s+$lQ4y!s/$\!#Jy%5\!#Jy&5]Q5`!s+$k!sK$]Q5]!sK']!sK+XQ5_Q5hQ5j!#<Z@!#Jr$4{Q5TQ5dQ!#JbM4}!wi&5fO<S5nO<!#=lA^Q5i!#=lb5[Q5[!y''[O2!u,&5n!#I`'!#IU~!#IUGsO2O3S5o!#IR_o!#IRj5!$/mN5oQ5g!#IOP5m!#IO]!#5D$lO4Q5Y!#IO2s!s_957!sW74YQ5Y!#Hh-!sE+G!#HT%5YO2!tP61s!tP&g02Zf!#H0Df2!#H27O:O6!zZ$MQ1s!#=F@Q!#=A%s!uq/!#=ACt!#=A$pQ4I!s3$S5q!sf15Z!#=A'5SQ5c!#=A15!#=A:pO2Q5qO2S5r!#9p+r!#9p'!#87+r!#9e3!#9A$e!t,,5U!s:'g00l^S5sQ1PQ1mO2S5tg02\\S5uO6!#=S3w!#=S0{Q30Q4LQ1xQ1z!#eU0x!#eU&zQ1x!#eUsx!#eU/zO2S5vO!#d5Ex!sS$f!#eUg5v!#eULz!#eU;22Q2~!vb$|Q21!vb1|!vb&21Q1|!vbt|!vb/2!zs$w!uBG|!sS$!vbjw!vbL21!vb=6Q2}Q4LQ23Q25!vb023!vb'5Q23!vbs23!vb05O2S5x!uBG3!sS$!vbjx!vbM5!vb=9Q2|Q35Q5Rg01GKS5y!#6N&O1!#H[&!#HP,27Q4UO3S5z!#HH;27!#Kj%S5{!#Fg,o!#HH$S5|!#HK$!#HF8!#n06!w#%}!#5T+}!#Ko5}!#mu5Q4YQ!tR1Q!uU/!t]%~O3S60O!#l~D!tU$61O2S6!tX'61!#DZ$63!t[061!#Z'$64!sE&!s`$6O2S67O2S68Q60O2S69Q!#jR$!s7$Q4jQ68Q1CQ!t,%!sz&r!sz-kO2S6:!sz&;O2S6<O2S6=O2S6>Q4xQ62Q67!s+$=Q4y!s/$2!#EP%62!#EP&63Q66!s+$<!sK$3Q63!sK'3!#j=,65Q4rQ6;Q!#h/B64Q6:!#Dfb61Q61!#Df%61!#gH6!#Df~!#Df@5xO3S6?!#Cr^6?!#D^G!#f]H6?!#f]S6>!#D4^}!~0&Q5~!#D4125!s_,58!sF-S6@!#fB-Q59!ss&!|U%A!#3$$6B!#DB/!sd'GS6C!#Dd&~Q6C!#DQ&~O2S6DQ6Bg02^Q!#f&P!tA&Q!#e}\!sh$!un,!#eU-25!~P&EQ!#e&,25!}j&F!#e&E6EQ6F!|Tc25!wX$!$O/$5!#e&6!#dwz!#dJQx!{$+!#clO!#cb$6FQ!#cX2Q!#cKN6E!#cK/6A!#cK$25!#cK~!#cK-x!#OYG5x!#cKS!xb$1FQ25!#cKF61Q5MQ25!#L~G!t%%!~c'!#L~B27O1O2S6GQ4I!s3$S6H!sf160!#cA-69!#cAI6GO2Q6HO2S6I!#>P'6I!#>P46I!#>P3!#=}$!#cA,5z!s:+!#Ly%nO2S6Jg02`FS6K!#Ly429!#Ly/2=Q2{Q4LQ2:Q2<!#EY0:!#EY&<Q2:!#EYs:!#EY/<O2S6L!#D9F:!sS$!#EYh6L!#EYL<!#EY<CQ2z!vb$>Q2B!vb1>!vb'BQ2>!vbt>!vb0BO2S6M!uBG>!sS$!vbjM!vbMB!vb=IQ2y!vb$DQ2H!vb1D!vb'HQ2D!vbtD!vb0!}N$N!uBGD!sS$!vbjN!vbMH!vb=KQ2x!#Ly$Q!#LtBJ!#Lt$6O!#Lt<J!#Lt&6PQ!#LbU!vh$!#qS+6!#qS56Q!#Lb96PQ!#LE$R!#LEF!t8$SO2S6T!t;'S!#K&%U!t>1S!#@s%V!sE&WO2S6XO2S6YO2S6ZQ6RO2S6[!#LE&ZQ6RQ4jQ6ZQ1CQ!t,%!sz&r!sz-kO2S6\!sz&]O2S6^O2S6_O2S6`Q4xQ6TQ6Y!s+$_Q4y!s/$T!#Kx&T!#LE'UQ6X!s+$^!sK$UQ6U!sK'U!#LE-WQ4rQ6]!#LEDVQ6\!#LEcSQ6S!#LE&S!#LE~!#LET6NO3S6a!#LE_a!#LEna!#LET`!#LE]!|m%!#LE8HQ!#L-;!|>$b!~:&cQ!#Kp16DQ6cg02b;!#KeQb!#Kecb!#Ke,H!#Ke0H!}p&d!#Ke/H!}2&e!#KeFdQ6e!#KecHQ2H!#Ke&H!#Ke~!#Ke`6N!#Ke_e!#Kead!#Ke0b!#Ke%H!#3#~!#3#,!#=W,!#<dB!#KeRH!#Ke%H!#KeGSQ5MQ2H!#KeHH!#KeOJ!#Ke$fQ4I!s3$S6g!#Ke1R!#Ke/[!#KeJfO2Q6gO2S6h!#=S+h!#=S5h!#Ke4R!#Ke16O!s:+6JQ!#KU7K!#KU0PQ2wQ4LQ2NQ2O!#D50N!#D5&OQ2N!#D5sN!#D5/OO2S6i!#BmFN!sS$!#D5ii!#D5LO!#D5<VQ2v!vb$QQ2U!vb1Q!vb'UQ2Q!vbtQ!vb0UO2S6j!uBGQ!sS$!vbjj!vbMU!vb=XQ2u!#ml'bPS6k!#Gl6W!#Gl%l!#Gl<W!#Gl'm!#GlV!vc$n!}?,n!}?6n!#Gl:m!#mP/6kO2O2S6oO3S6p!#H#F!tK$qO2S6r!tN'q!#Fd%s!tQ1q!#=5%t!sE&uO2S6vO2S6wO2S6xQ6pO2S6y!#H#&xQ6pQ4jQ6xQ1CQ!t,%!sz&r!sz-kO2S6z!sz&{O2S6|O2S6}O2S6~Q4xQ6rQ6w!s+$}Q4y!s/$r!#GZ&r!#H#'sQ6v!s+$|!sK$sQ6s!sK's!#H#-uQ4rQ6{!#H#DtQ6z!#H#cqQ6q!#H#&q!#H#~!#H#UjO3S70!#H#^70!#H#m70!#H#T~!#H#^n!#<:&6o!#H#2U!s_,58!sF2!#H;5UO2S71!~a%72Q!#mC,!sa+GS73!sd&6oQ73!#mC%6oO2Q72g02d1Q1O!#?'$!ty-!s|&!#H?]!sh$!uN,!#H?/U!~0%74!#H?/U!}J%75!#H?E74Q75!#H?cU!w8$!#H?$U!#H?~!#H?aj!#H?^75!#H?`74!#H?/71!#H?%U!#H?~!#H?-j!#H?Hj!#H?TU!#H?%U!#H?GqQ5MQ2U!#H?HU!~C/!#H?CWO1O2S76Q4I!s3$S77!sf16p!#H?/y!#H?I76O2Q77O2S7!%Tw+78!#=~478!#H?4p!#H?2l!s:+!#l~%kO2g02eo!#HI5X!#HI0[Q2tQ4LQ2YQ2Z!#De0Y!#De&ZQ2Y!#DesY!#De/ZO2S79!#CEFY!sS$!#Deh79!#DeLZ!#De<`Q2s!vb$^Q2_!vb1^!vb'_Q2^!vbt^!vb0_O2S7:!uBG^!sS$!vbj:!vbM!%$j<2cQ2r!#GBG!u\$;!|B,;!|B6;!#GB9!#Hx5a!~,'!#G[-!#=\%b!sc%S7<O3S7=!#GcF!tl$>O2S7?!to'>!#FH$7@!tr1>!#<Y%!%=_$S7BO2S7CO2S7DO2S7EQ7=O2S7F!#Gc%!s7$Q4jQ7EQ1CQ!t,%!sz&r!sz-kO2S7G!sz&HO2S7IO2S7!s5$KQ4xQ7?Q7D!s+$JQ4y!s/$?!#G>%7?!#G>&7@Q7!t,$7I!sK$@Q7@!sK'@!#Gc,7BQ4rQ7H!#GcC7AQ7G!#>Ub7>Q7>!#>U%7>!#Gc~!#GcT7:O3S7L!#Gc_L!#GcnL!#GcS7K!#Gc]!}I%oO4Q7<!#Gc2_!s_,58!sF2!#Gc5!|R$M!#Gc%N!#Gc-!sa+GS7O!sd&7<Q7O!#Gc%7<O2Q7Ng02gd!#i><p,3HvaQ1O!y>$!#H'/M!#H'cM!#H',_!#H'0_!~P&P!#H'/_!}j&Q!#H'FPQ7Q!#H'c_!wX$!#H'$_!#H'~!#H'`7:!#H'_Q!#H'aP!#H'0M!#H'%_!#3_~!#3_,!#=_,!#<lB!#H'R_!#H'%_!#H'F7>Q5MQ2_!#H'H_!~c/!#H'Ca!#H'$RQ4I!s3$S7S!sf17=!#H'-7F!#H'JRO2Q7SO2S7!%<_+7T!#>g5!%<L4!#=}$!$rF32aQ4UO3!sE,!#G|1c!#G|0gQ2qQ4LQ2dQ2f!#D@0d!#D@&fQ2d!#D@sd!#D@/fO2S7U!#BxFd!sS$!#D@iU!#D@Lf!#D@<jQ2p!vb$hQ2i!vb1h!vb'iQ2h!vbth!vb&!u7Hh!u70!tNbp!tFMi!vW=lQ2o!#i<$!$yS/10!&%^+8!%3L&7V!#:$$7VQ2kO!#ht,!%,Ju!#5bYc!%,a+!sSA4!%%4$!%wn$eQ19Q3uO1O3!#5r+!%ax_!y3$!v`&!y8%!tfN!}I+k!%cV'!%-_ICQ1F!%k['Ff0Q3xO2!#5+%!x@+!%[x$0f1!x4+!%-t0Ep,4HtidO!%kv/!s+$!#;H5!yD3E!y:%1E!t+&S7WeQ!s&'5tQ!$j[62l!#5h0mQ!&/|%Q4LQ1DQ2b!$f|0!$=E'bQ1!$=En]!wB-bO2S7X!|lF!&2/%!#5eiX!~4Mb!~42g01`B!va%O2!#LG$!s$Kg02i[!wY/g02kIO4ei2I2H!%}Q$Ii2J3HHI!s3$Ji2K3HLO!s3$Ko").
Qed.

  Theorem main_know_okN : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) EN mem kn_mainN.
  Proof.
    unfold kn_mainN, know_ok. apply Forall_app; split; [apply know_stackN | apply know_imageN].
  Qed.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma evN_argc : ev EN 18 = argcN inp.
  Proof. change 18%nat with (8 + 10)%nat. rewrite (evN_junk 10) by lia. exact (me_a0 _ _ _ _ _ _ _ ME). Qed.
End MainEntryN.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
