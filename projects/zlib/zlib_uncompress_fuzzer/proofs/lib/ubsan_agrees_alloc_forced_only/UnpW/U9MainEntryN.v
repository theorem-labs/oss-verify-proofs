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
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk FileSim ArgvEnv MuslStrlen SymExec SymExec2 SymExec2Sound SymRun SymDrive MemSplit RefLayout StartupTac DrawDefs. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9StartupDefs U9Startup U9StartupFacts U9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymDriveX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9MainEntryN () := KReplay.lz_vm "#$TdC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW;U9MainEntry@regs_ok_by_indexC:!tBx<!tB-N:!s1,2EN!t@~!t@78sr_mainNI!wB+4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I!yK@2bv00C8!vHs8PropExec4getr!ui,5Lists7ListDef3nth!zJ~!zJ'8all_regsK!v%D1!~N@1K!w+74True01!u?u8SymExec23SX26edenotI!t4~SX24expr00K!t4~!t4+!vl92eq01!#5?@7Z_to_bv!yQz9U9Startup5me_raC!tu78eq_ind_r!#93;3ad!#7,>Z03!sa=subI!#7h>0!~M83and!sA/!tB60!vxA5bv_eqC4!tf&9micromega;ZifyClasses7rew_iff!#;}=t!siB5mkrel!sg<6of_nat!sF34Znat5Nat2Z6inj_lt!sh<>pow_pos_nonneg!w0=powI!~3=0!s_<:pow!t''!ub59SatDivModCZ_mod!sP&!t\C6modulo!#89;4list01I!t?5:ZM!w-,!s{$!{v$!y?4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#8Yt=!#:O&Sound4SX2S7u_small!{^F8!xHI!w}=6option!y\8!t;35!t;I5!y]E7!#<A~!#<A'sp!#C{~!#C{%3sp!#K:~!#K:68spxN_val!vd~!vd,gp!t5~!t5,tp!#FW~SX22e!#CO~!#CO+s0!t5~!t5,a1!uD~!uD-2!t5~!t5%8me_szero!#G#77and_!#=,4!#I;%or!#Ez95False!#8j3!s],!#8d+!#P:$4List2In!#AKA2!sw<2!#EbDapp!#EB=8inj_succ!sJ>9i!#EA&!#B/?3!sD@1!#8:E3I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!#UA~c9u64_rangeC!trJ5State8in_hwcap!uuF6C!#;w;length!uVu7WalkTac9layer_ou!#ZH<4prod01!uuK>Riscv!sE+@word_to_le_bytes!wrvDrawDefs8canary_w!vNvCatExecD!wW%_N!uI~!uI/6lw_val!t0~4rnd4!#6uy=!#6u'Defs:progname_w!t>~!t>,4pn_wI!{=A!#PY<!#F&&!#3c~3rdn!zj}6w!z\%!w2~!w2+6envp!xF~!xF/6auxv_w!#K+C1!vyvSeqExec?rdn_!v}%_hit8!t8wtepTac6u_Z2bv!#8P|=!u=&layers!t6}!vQ/skip!x,,!#j]06Forall!#A2-!sG91!z'~!z'-D_main!#N3~!#N35!{I$pN!#j6~SX26kentry00!#Vg~!#Vg'9!t<%_ok!#?1J3Run<run_s!#Co$s!wLu5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,!|8t6RunCtx6rc_inp!z0~!z077RC_a1_1!uM|5rc_sp!t,~c_mbK!|?~!|?-7!t6~3SX25saddr01!uE~!uE/4!t6~!t6/1!#w$~!#w$'2!uD~!uD/6!#M$Y8store_ok!#U373and!#@HxtoreOk?!tL'_window!#Q113Nat;of_num_uin!#O|26!#v{$4uin!#WD4;Hexadecimal!sH%9!sHD4!sHD!t4E1!#6%~!#6%5:wseg_dataNK!#l[?!#tc/2!#iFC5Psatz06!sOK2!tLN!$'O~!{{$a_base!t4~3SX25a_off!#@<~!#@<'4flat!t8~!t8,6estart!#lE~!#lE6kimg_okN!#Gly>!#Gl'Facts<!#Gm$_missb!#~i<to_nat!#e:2!$8[%e!#F#v!{+2deno!$'nB;!$+Y%_rev!$'TCe!v~~!v~-;!v~&self!#jb~!t@$C!t9$!#ID$rdn_data!#dLP>stack_max_size!#wjD5!$-k<mu!$0B<7add_0_l!#Zb}6v_addi!xU~!xU->!w@-tid!#3:~!#3:54keN5!u_~!u_-=!{6&!#fP$!u^~!u^;6!x?~!x?/!u^&guard_w!u_~!u_7!w+'!#Vl$!w+~!w+;3!w+~!w+-?!u^&pagesize!#=n~!#=n'7know_ok!uYz!$IB/kn_image".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.
Abbreviation RPH := TgtO_zlib_uncompress_fuzzer_ubsan.M.phdrs.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress_fuzzer_ubsan.M.init_pc)) (only parsing).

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
    [ELit 0; ELit 0x19ef0; spx (-48); ELit 0x10800; ELit 0x74250; EVar 13; EVar 14; EVar 15;
     spx 8; EVar 17; EVar 18; spx 8; EVar 20; EVar 21; EVar 22; EVar 23;
     EVar 24; EVar 25; ELit 0x148f8; EVar 27; ELit 0; ELit 0; ELit 0; ELit 0;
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
          | apply (me_szero _ _ _ _ _ _ _ ME); cbn; (first [solve [liafast_keep_section; tauto] | tauto])
          | idtac ].

  Ltac lia ::= lia_old.
  Theorem main_regs_okN : regs_ok EN sr_mainN regs.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9MainEntryN ()) [] "#%STp%1p%2p%3p%4p%5p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s${S16g002YS17g003CS18!u97!tW&9O1S1:O1S1;O1S1<O1S1=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=O1!s$uS1@O2g003ag005US1Ag007GS1Bp,4regsg009?S1Cg009^S1Df0g00:6S1EQ!s%~Eg00:US1F!tr%GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO2S1fQ1CQ1fg00;4S1gg00;NS1hQ1>O1S1ig00<1S1j!vl,=QS1kQ1hQ18!|0$!zR,lO1S1mO1S1nf1g00=mS1og00?YS1pQ1mg00@<S1qg00@ZS1rO3S1sO4!x-$A6S1tQ1AQ1kg00B\S1uf1Q1Bg00DBS1vQ1qO1O4O2O3i202HipB1120f1Q1DQ1FQ1e!sm$EhS1wQ!u,$FBS1xQ1>Q1qO2O2Q1gQ1iQ!u@+Q1sO2Q!tB&!t,&2S1yO3e!sQ5kQ1n!t4$oQ!u$%!s_'kQ1u!s?$BQ!tr0epB0120!vz$C!tq$Ef0O1!tu$!t,;Ef1O1!t1;!sC&!t52!u{&0!t0%Q1F!t1&g00Fh!~g%p,3inpp,5mbasep,5rdrawp,3tid!tO&p,3memp,2MEO8!tl5pQ1mQ11!xU$Q1rO3!vV0!#3Z1!#6:-!s55!s8%!yE&zO1S1{O1S1|!~@?!vm$!vR<!uj&!vS:!sD&!wcE!wf&O1S1}!wkA!wQ&O1S1~!tF;~!woAG!t0$S20g00HOS21!t8$xQ1>g00HmS22Q1?g00IJ!vS'{O1S23O1S24O1S25O2S26O2S27!sa$!wx<!}R+28!x$&S29f0O3i211b!u}$1Q!tN1IhS2:!#8|%!t<%;O2S2<O2S2=!t<+f0Q27O3!sh%g00JES2>Q1h!{K%hf1O!s<$cS2?!sW$hf2O1f1f0O3Q1gg00K>S2@Q17f3f!}S$7f3f!xY$S2ApB1000Q1gQ!sI%2f1!sI%2f0O2!sh$Q1hf3O1!sA$3!sV%S2BQ2A!sB&4O1!t$$!sB&g00K\f2!tO%f0n20010!s#$12!s-%0i222b2!uG$2i232b1!s2$3i241n!s1$4Q!uY3Q2B!xG$2!s+$!xS%4f0Q1>Q2=Q27Q21Q2@Q2<!u?$gQ2@f0Q17!sF$7O2S2CO3i251z!t-$5!sU'6!sU+Q2<f0!w,&5g00L@S2DQ!yO$LgS2EQ28!xV$<O1S2FO2S2Gg00MCS2HQ1C!sm$Dg00MhS2IQ2Eg00NHS2JQ1G!s`$w!t1$8O2Q1eQ2F!s7'!so$KO<f1O4S2LQ!s{$NjS2M!t>'!}~%lO1S2N!yv%OO2S2PQ2EQ1q!sy$S2QQ10!s4$OO2!s?%g00ORS2RQ28!s<$S2SO2!wh%!x2'T!s['!si$Ug00OoS2Vg00PKS2W!s`%!xc%!w|%62Ha!v>$6S2XQ2UQ2V!si'!t'/!sF$Yg00Po!#AA&;O1S2ZO2S2[!sX&1?O2!sc'Z!s1'g00Q`Q1?!s9$!t}3\Q2@g00R@S2]g00R`S2^!{a$SLS2_Q!s3'lQ2@f1O2S2`g00TJS2aQ2@!sB$ThS2bg00ULS2c!s;'V7S2dg00VVS2eQ2eg00W6S2fg00WVS2g!tD%XA!s-&dS2h!x[$4O2S2ig00YGS2j!x;$;!|c%kg00Yjg00ZQS2l!s@$iQ!sI&5!sI%mO4g00[4S2nO7g00[TQ!t`&Q2fO2S2og00\6f0f2Q1wg00\hS2pg00]HS2q!#61$!s6%hf0!~4$2qO3dg00^T!tl$qf1O3O4S2ri274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!}H%:!|+-:f0!uX$Q22f0!u?&!x[$:f0Q1?O1i2;7__arith!sq$;i2<6__sat1!s6$<i2=!s6%2!s6$=i2>!s6%3!s6$>i2?3Hi0!s3$?Q2Cg00_3S2s!}\$LQ2GQ!{|,=O1S2tO2S2uQ!{d,t!{d'Q!{_&!sH$v!y`3w!zz&!{J&t!{J,!{D'x!{D1v!{D3yQ2PQ2TQ2XQ2YQ2[Q!z\$Q2]!zE$Q!zM&Q2`Q!z<,``S2z!xU,dQ!z,$Q2fQ2b!s=9!w?%ig00aDS2{!yZ&1@O2O4Q2nO7S2|g00akS2}Q2eO1Q!t/X!s|%6O2Q2{Q2i!t&+~Q!s}&g00bMS30!t&\qO2S31!t,$m!t,&!s^Bmg00c1S32g00cX!sq,!#6@$>O3S33!sp&O7O8O8Q2oQ2r!{K%!{?%!{6%!{--0f0!v[$S34!xG$6f1O2S35Q2?!xW'2f2!{A$S3!v,$EQ36!xl$!yX1!{]-!#O[$!#Si$O3S3!tJ%;!{W%!{M%!{C'@!{S%4!s6$@i2A!s6%5!s6$A!{\%O2O6!#:T&=O2Q2sQ2<!{c'uQ2wQ2xQ!z<U!y-<|Q!yPC!xs+Q!xnW!xc&k!xcIkQ32Q!xFT34Q!x20:f2Q2;O2S38!x2&8!x2<Q!ww=!wm%!wc3O4i2B2H!#5$$BQ29g00d;!#IuXO6!#FI$g00ebS39Q25O1O2g00gIS3:!s5%6!#GD:G!#G8:G!#HSH}O1S3;!#HOB~O1S3<!t9:3<!#HK@H!#M7&iA!#M7s!#LJ&!#M<C!s%83Q1;O!#LwZH!w@;H!w@H3;O1S3=!w@B3<O1S3>!w@;>!w@AI!w@'j!#QQt9!#QQH2!#Q?0!sD5!#`nH!wO?I!wO;I!wOI=O1S3?!wOC>O1S3@!wO;@!wOAJ!t+&!#Xw%lOS3A!sd$R!#Xw8!tD%J!uO;J!uOI?O1S3B!uOC@O1S3C!uO;C!uOAK!uO-Q!uJ&S!uJ?K!uJ;K!uJIBO1S3D!uJCCO1S3E!uJ;E!uJAL!uJ6T!uJ?L!uJ;L!uJIDO1S3F!uJCEO1S3!#8=:3G!uJAM!t+%!#Vw,Q22!#NU&:O1S3HO2O2S3IQ1!#X,:3H!#Wx&3J!#S&'!#Ws&!s_-f0Q3I!sE'S3K!vh'IO2S3LQ3Jg00n1!#;s`Q39Q3HO1O2S3MQ3:!s3$S3N!#;o<M!wk;M!wkIFO1S3O!wkCGO1S3P!wk;P!wkAN!z76V!z7?N!uJ;N!uJIOO1S3Q!uJCPO1S3R!uJ;R!uJAO!uJ6W!uJ?O!uJ;O!uJIQO1S3S!uJCRO1S3T!uJ;T!uJAP!|[/!|@?11Q2N!#;n'S3U!|E73KQ3LQ3Ug00oX!{|\3MQ!{d?!zQ;1P!vtISO1S3V!vtCTO1S3W!vt;W!vtAQ!y@6Y!y@?Q!uJ;Q!uJIVO1S3X!uJCWO1S3Y!uJ;Y!uJAR!uJ6Z!uJ?!|u;1R!uJIXO1S3Z!uJCYO1S3[!uJ;[!uJAS!uJ6[!uJ?S!uJ;S!uJIZO1S3\!uJC[O1S3]!uJ;]!uJAT!uJ6\!uJ?!#3A:1T!uJI\O1S3^!uJC]O1S3_!uJ;_!uJAU!uJ6]!uJ?U!uJ;U!uJI^O1S3`!uJC_O1S3a!uJ;a!uJAV!uJ6^!uJ?V!uJ;V!uJI`O1S3b!uJCaO1S3c!uJ;c!uJAW!t+$g011?!#Ncs!#M|$9!#M[$!#Nm@3!#y16!#Ns-lO1S3dO1S3e!#Ni[!#8j:1W!wUIbO1S3f!wUCcO1S3g!wU;g!wUAX!yy6`!yy?X!uJ;X!uJIfO1S3h!uJCgO1S3i!uJ;i!uJAY!yy'2fS3j!y|W!yj,3e!y`&S3kg014PS3l!#k4%17Q1>!sh%O2S3mO2S3nQ2EQ3mQ2SO2S3og014mS3p!u`$nQ3kQ3kO3S3qQ!s:+!#Z{-3d!zw+S3r!sR$!sO32O!sE&s!sE8!sn%!#v2$!sO&t!sO;23!sJ+u!ss<|!sJ+v!sJ<!|E%zO1S3w!tG-x!tp>!sO0y!sO$g015GS3zO2!s$/S3{O2Q3nQ!vk$5dS3|Q3qQ3{!zq$nQ3kO2O3i2C2H!#o-$Ci2D1H!s1$Dp,4HtidO5g016>S3}!sX%g016US3~!wY'!s/%r!s/'s!s/'t!s/'u!s/'v!s/'x!s/'yQ2]Q1nO1O3!s$1S40O3eO:!{K43kO2Q!$1}?!#B]:1Y!|qIhO1S4!$2%AQ3iO1S42!t9:42!|qA!#BR%!|lZ3rQ3l!xC%Q!|'0rO3S4!yI-3r!s:&4!s:-s!s:$!s7-t!s73u!s73v!s73x!s73y!s7&!z=0S45O2S46!z@-75S47Q43Q46Q3|Q44Q45!zI'rO2O3!#L`%C!z@2Q!z;&rQ!y-<r!y-CZ!y-;Z!y-H41O1S48!y-B42O1S49!y-;9!y-A[!y-as!y-:sO3S4:!y-1!s:$;!y-1!s:$<!y11s!y13s!y13s!y13s!y13s!y12S4=O2S4>O2S4?!y4'Q47Q4:Q4?!s/$;Q4>!y8$<Q4=!y8's!y8%!y:Bs!y:=s!y:C!#LU:1[!y:I8O1S4@!y:C9O1S4A!y:;A!y:A\!y:at!y::tO3S4B!y:1!s:$C!y:1!s:$D!y:1!s:$E!y=1t!y=3t!y=3t!y=3t!y=0S4FO2S4GO2S4HO2S4I!y@0BQ4I!s/$CQ4H!s/$DQ4G!yI$EQ4F!yI't!yI'!yKBt!yK=t!yKC\!yK;\!yKI@O1S4J!yKCAO1S4!#j/:4K!yKA]!yKau!yK:uO3S4L!yK1!s:$M!yK1!s:$N!yK1!s:$O!yK1!s:$P!yN1u!yN3u!yN3u!yN-S4QO2S4RO2S4SO2S4TO2S4U!yQ0LQ4U!s/$MQ4T!s/$NQ4S!s/$OQ4R!yZ$PQ4Q!yZ'u!yZ,!y\Bu!y\=u!y\C!#W4:1]!y\IJO1S4!#_[B4KO1S4!#Mo:4!#_[A^!y\av!y\:vO3S4X!y\1!s:$Y!y\1!s:$Z!y\1!s:$[!y\1!s:$\!y\1!s:$]!y_1v!y_3v!y_+S4^O2S4_O2S4`O2S4aO2S4bO2S4c!yb0XQ4c!s/$YQ4b!s/$ZQ4a!s/$[Q4`!s/$\Q4_!yk$]Q4^!yk'v!yk/!ymBv!ym=v!ymC^!ym;^!ymIVO1S4d!ymCWO1S4e!ym;e!ymA_!ymax!ym:xO3S4f!ym1!s:$g!ym1!s:$h!ym1!s:$i!ym1!s:$j!ym1!s:$k!ym1!s:$l!yp1x!yp&S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4s!ys0fQ4s!s/$gQ4r!s/$hQ4q!s/$iQ4p!s/$jQ4!sS%kQ4n!y|$lQ4m!y|'x!y|1!y~Bx!y~=x!y~C!#bW:1_!y~IdO1S4t!y~CeO1S4u!y~;u!y~A`!y~ay!y~:yO3S4v!y~1!s:$w!y~1!s:$x!y~1!s:$y!y~1!s:$z!y~1!s:${!y~1!s:$|!y~1!s:$}!z%&~O2S50O2S51O2S52O2S53O2S54O2S55!z%0vQ55!s/$wQ54!s/$xQ53!s/$yQ52!s/$zQ51!s/${Q50!s/$|Q4~!z2$}Q3z!z2'y!z23!z4By!z4=y!z4C`!z4;`!z4ItO1S56!z4CuO1S57!t9:57!z4Aa!t+&!#aY-!$gq-!#dN'S58O!#ap=!#i|:1a!uaH56O1S59!uaB57O1S5:!ua;:!uaAb!ua858O1S5;!uR?b!uR;b!uRI9O1S5<!uRC:O1S5=!uR;=!uRAc!uR9;O1S5>!uR?!#lX:1c!uRI<O1S5!$9#B5=O1S5!$9#:5!$9#Ad!uR9>O1!uO?d!uO;d!uO@!uL%?O!#_H%2D!s9'@O1S5A!s<&EQ22!s%~22Q2I!$k9$!$io$O2!s0~!s0~!s0~!s0I2FO2S5BQ!$bp,Q2I!x/$JQ5AQ2@!$Z[$!sX+i2E1x!x~$ES5CQ!s%~C!xR&O1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1g017OS5c!~S&2@!vb$E!vb$IQ5Cg0184S5dQ5@Q5bQ!sO=Q5dQ5=Q5a!sJC:Q5`!sJC7Q5_!sJB4uQ5^!sJCeQ5]!sJCWQ5\!sJCKQ5[!sJCAQ5Z!sJC9Q5Y!sJC2Q5X!sJB3iQ5W!sJCgQ5V!sJCcQ5U!sJCaQ5T!sJC_Q5S!sJC]Q5R!sJC[Q5Q!sJCYQ5P!sJCWQ5O!sJCTQ5N!sJCRQ5M!sJCPQ5L!sJCGQ5K!sJCEQ5J!sJCCQ5I!sJC@Q5H!sJC>Q5G!sJC<Q5F!sJB1~Q5E!sJC!%#A$5D!sNAf1!#;X'!$s+$!#69$2O<!s$a!$t%%2KO<f0O4Q5Bg018Xf2O1!$^{&If2!#9A$!$b?2p-0!tY$!$bB0g019=S5eQ2@Q!s+%2`f!s<$[S5fQ2@O1O4f1Q!s2+!$bpC!$b+E!$q6$9O2S5g!$b7'!$iw^l!s+~!s+~!s+'5g!$k-&!#=n&S5hO3Q!s'~!s'c32!$l>&F!$o3'!$n++1:9!wu7f3O6!$g9Di2F4__p!$to$F!zu&!{D$f0!#FL~!#FL'f!#FG~!#FG~!#FG~!#FGTf3!$ku4!s+$Ff0!#N;<!s%~Ef7O1!s$aS5!$7o:5!$7o4Q2If7O1f4f5O4!$nd:i2G4cst!{t%G!$nf$!#OG$i2H1i!s1$Hf0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#9_$!$<`$H!}_&C!s+$Do").
Qed.
  Ltac lia ::= lia_fast.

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
    rdn segs (D_main sp0 inp rdraw tid) (Z_to_bv 64 0x944e0) 8
    = Some (word_to_le_bytes 8 auxvpN).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9MainEntryN ()) [] "#&BEp%1p%2p%3p%4p%5p'2g00SLS10g01:]O1g01;\S11p,3tidO1g00JcS12g0000S13g00@<S14g002YS15g003CS16g000jS17Q!s%1g0024S18O1O1S19O1S1:O1!s4%;O1S1<!t7&2S1=O2g00LgS1>Q1=g00ORg000LS1?!ss$!sk&@Q1?Q1;O1O2S1AO2O2Q11g01=AS1Bp,3inpO1O1Q12Q13Q14Q15Q1<Q!sB-2S1CO2Q1>Q1CQ!si%p,3Hlo!sW$?Q!u<4!s%ng001OS1DQ!s%N!uo&E!vW%!s$w!vB%p,3sp0O2S1F!v0%hi!v0$F!v3~!v3$!s%C;!tz/S1GO1!s$j2g00@ZS1Hg00OoS1Ig00R@S1Jg00R`S1KO1Q10Q1K!|#$9[S1Lg00K>S1M!|%$TJS1NQ!s3&bMS1Og00ULS1P!s;'V7S1Qg00VVS1RQ1Rg00W6S1SQ1OQ!sL&Q1QQ!sB$Q1Sg00ThS1T!sB:WVS1UQ1Mg00YGS1VQ1MQ14O2S1Wg00aDS1XQ!s<&!wx5!yf+!s5+7!s21DQ19O!w$$Y!v@'S1Z!s,%[!s,%\O1S1]O1S1^!vg/S1_O2S1`O4g00[4S1aO7S1bQ!u?9Q!u:$Q1`g00c1S1cg00cX!s9$!u2%@O2Q1<O3S1dO4Q!ss%eO7S1f!vU:!t7@g00ZQS1g!tB%!v>-:O1S1hO2S1iO3S1jQ1XQ!t@-k!t;<!tRUQ1WQ!wb?7!w\77Q!wO,!s$7S1lO2S1m!u$&!tOBmQ1c!uU,O7!u=Yg!sr'!u@+8!#6P$nO3S1o!va0g01>8S1p!t5V!wR%!uPJ!tD%`!uP+!s$'g00[!s_-SO2S1qg00\6f0f2g00Ehg00\hS1rg00]HS1s!~p$;4S1tQ!s;%hf0f2O2Q1sO3dg00^T!}&%f1O3O4S1ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q12!#:8,!|D$vQ1>Q1_Q1AO2S1wO2S1x!sJ%g00HmS1y!sD$!zg$z!sL&{!sn1l!#:m%l!#:m%S1|!sD'y!s<$!wn,}!sI$g014mS1~!sI$z!sg&3Q1}!tb$!s$,f0i237__arith!u8$3i247liafas!uI%4!t8$x!t>-_g00MhS20g00:6S21Q!s%7g00:US22!{4+23!s1,4O1S25O2S26!uh%27!t/$!uM120g01>\S28g00;NS29Q16!~6%2!s'$;g016US2<Q2;g00FBS2=Q2:!v-,Q1JQ2;O1S2>O3S2?O2O1S2@O2S2A!tG$Q!vB%26!vB+2A!vB2eg01?<S2BQ1_Q24g01@`S2C!y>$0!t+&D!t}$?O4S2EO!xF$OS2Fg009?S2GQ24Q2G!vf,!uc&!xM+?!#30?D!s>7EO1S2H!#32,2I!s/'JO1S2K!s2%L!sH/M!y\%2M!y\'2N!w5,2MQ20f0!y[$2O!v:22MO2S2P!s4$O!v=2i251npB0125Q1HQ1IQ1JQ!#<H-Q1L!}X&!#<9$!#4G;!#8L<!#7Q{!uO%Q!#46G2Q!#6`l2QQ1iO3S2R!#6P/Q!#6K\!u;KR!#6K9Q1qQ1u!#5<$!#50$!#5#,!~\%{!zz$!yJ11hO2S2S!yF/1z!vu$!yC$S!#3v3!#3k$!#3`2!{x%!zN35O2S2T!t&+!z?&T!}V3Q28!~^$1A@S2U!}Y%BHS2Vp,5rdraw!{;%WO2g01ClS2X!}G$!sE0O6Q!~?'Q!~:%2D!tR$WO4S2YO3!{B~!{Bz1?!#3K0!#DK'\!~q,!#D+$2!#D+$2\O2S2]!y^I]!{sn]Q1nO3S2^!{sl!u;J^!{sb!#7i'2\!#6Z%\!#6Z'_!{2-\!#=8,2`!|;3\!|;&`!|;Q!t/120!{m%Q2<!s+$!#;N$4O2Q!#;A$aO2!tM%b!#8&2!tM'b!|f5!{x5\Q2aO4S2cO3Q2FQ2GQ23!#:zHDQ!z+%!z%%d!vN&d!vN+e!uE-d!#:&,f!t~3dO2S2g!s4$f!u%2!#9}~!#9}~!uJ%h!zsIh!}0nh!#32,9O1S2iO2S2jO3S2k!}Cl!uNJk!#:8b!yX2!uA$l!|{3d!{T&l!|{Q!z\3Q23O1S2mO2S2n!#:@+!zU%n!#:@8Q2UQ23g01E[S2og01G=S2p!#9|&Q23!#Et$qO2S2rO2Q2X!|k$q!#:<:dQ2rO4S2s!}BP!#8;&t!}8&t!}8+u!uZ-t!}8-v!}83tO2S2w!s4$v!}8~!}8~!}85!uJ$x!zhIx!}8nxQ!|}%y!|}l!u;Jy!|}c!yE2!|}$z!|}3t!|}&z!|}Q!t&2!|u${!|u,!z:%{!|u?Q2oQ!|k/2!|k%|O2S2}!|k,|!|k;tQ2}O4S2~!|k,!#O'RD!#BX,7Q!#N_&O1S30O1S3!s0$2!#N_,33!}I%33!}I'34!u~,33!}I,35!}I233O2S36Q13Q35!}I~!}I~!}I4!uJ%7!{4H37!}Im37!#NZ$38!}Ik!u;K8!}Ib!yE21hO2S39!}I2!y|%3Q39!}IP!zI35O2S3:!t&+!z:&:!}I>4Q2=Q1<!#iG$3;O2S3<O2S3=!}B$4Q!s9%>!}E833Q3<O4S3?!}EW!}9'!}-%@O1S3A!}-/B!}-&B!}-+C!uc-B!}--D!}-3BO2S3E!ur$D!}-~!}-~!}-5!uJ$F!zqIF!}-nF!}-&G!}-l!u;JG!}-c!yE1!}-%H!}-3B!}-&H!}-Q!zI2!}-$I!}-,!z:%I!}-G!{y27Q!{q%J!{q/KO2S3LO2S3MO2S3N!}R'!s9$O!}R9BQ3MO4S3P!#;qX!}B1Q!}B&Q!}B+R!uw-Q!}B-S!}B3QO2S3T!v-$S!}B~!}B~!}B5!uJ$U!{,IU!}BnU!}B&V!}Bl!u;JV!}Bc!yE1!}B%W!}B3Q!}B&W!}BQ!zI2!}B$X!}B,!z:%X!}B43NQ!|J;Q!|J&Y!#E=\!s%$2JO1S3!#YW'!|\'[!|\&[!|\+\!u9-[!|\-]!|\3[O2S3^!uH$]!|\~!|\~!|\5!uJ$_!zGI_!|\n_!|\&`!|\l!u;J`!|\c!yE1!|\%a!|\3[!|\&a!|\Q!zI2!|\$!#b|+!z:&b!#:xE!xF%cO2S3d!#OA%4Q3c!#OA93[Q3dO4S3e!#OA^!|z5f!|z&f!|z+g!uW-f!|z-h!|z3fO2S3i!uf$h!|z~!|z~!|z5!uJ$j!zeIj!|znj!|z&!#cFk!u;K!#cFb!yE2!|z%!#cF2!y|%3Q3!#cFP!zI3!|z$m!|z,!z:%m!#DtR!$8u4!#b;$3n!s,%o!|202S3pO2S3q!}Z,p!}Z;fQ3qO4S3r!#m~S!}T%!#YN/s!}P&s!}P+t!v,-s!}P-u!}P3sO2S3v!v<$u!}P~!}P~!}P5!uJ$w!{;Iw!}Pnw!#cq$3x!}Pl!u;Jx!}Pc!yE2iO2S3y!}P3s!}P&y!}PQ!t&2mO2S3!#du+!z:&z!}P>3!$M9'3{!#c_&!s9'!|k9sQ3{O4S3|!|kW!|n%!#;B1}!|p&}!|p+~!uM-}!|p,40!|p3}O2S41Q13Q40!|p~!|p~!|p5!uJ$2!z[H42!|pm42!|p%43!|pk!u;K3!|pc!yE2iO2S44!|p3!y|$3Q44!|pQ!t&2mO2S4!#j_+!z:&5!|p?!#;B&@O2S46O2S47!#mY'46!|u;}Q47O4S48!$2\~!$2\~!#=o-!#=~$]O1S49O1S4:!~]-4;O2S4<!yAI<!{Vn<!$2W$4=!{Vl!u;J=!{Vb!#6Y'4;!#68$4;!#68&4>!zm,4;!$2W,4?!{v2!sb%3Q4?!{vP!t/22!{;$@!#7=1!t&+@!{~5!{P44;!$F:$4A!#MhI3K!#8~%K!ul+B!}[-K!#8~,C!#8~2KO2S4D!tj$C!#8~~!#8~~!#8~2!uJ$E!z9IE!|NnE!#MB$4F!|Nl!u;JF!|Nb!yE21hO2S4G!#8~2K!{&&G!|-Q!zI25O2S4!#l<+!z:&!#l42!#`t?K!#`t$4I!#tlX!$NE/4J!#38%J!|J+K!u#,4J!|J-L!~33JO2S4M!u6$L!|J~!|J~!|J4!uJ%N!z5IN!|JnN!|J&O!|Jl!u;JO!|Jc!yE1!|J%P!#9R2J!|J&P!|JQ!zI2!|J$Q!|J,!z:%Q!#VfU!{o%KO!#K?04RO2S4SO2S4T!#VT'4S!#Bp94JQ4TO4S4U!}>J4R!|z&R!|z+V!uW-R!|z-W!|z3!th$X!uf$W!|z~!|z~!|z5!uJ$Y!zeIY!|znY!|z&Z!|zl!u;JZ!|zc!yE1!|z%[!|z3R!|z&[!|zQ!zI2!|z$\!|z,!z:%\!#:F4=Q!$0494R!$04$4]!$04\^O1S4!$r[,S4_!|R&_!|R+`!u/-_!|R-a!|R3_O2S4b!u>$a!|R~!|R~!|R5!uJ$c!z=Ic!|Rnc!|R&d!|Rl!u;Jd!|Rc!yE1!|R%e!|R3_!|R&e!|RQ!zI2!|R$!$V0+!z:&f!#:NF!te$gO2S4!s0$i!#:'&!s9$j!|~9_Q4hO4S4k!#t8X!|v1!$rC%4!$rC'4m!uS-l!|v-n!|v3lO2S4o!ub$n!|v~!|v~!|v5!uJ$p!zaIp!|vnp!|v&q!|vl!u;Jq!|vc!yE1!{7%r!|v3!$u<%4r!|vQ!zI2!|v$s!|v,!z:%s!#DFT!$tr-O2S4tO2S4u!#D9+t!#D9:lQ4uO4S4v!$0Ga!$Nd+7Q!%/3$O1S4w!}M,x!}Z/y!}Z&y!}Z+z!v7-y!}Z-{!}Z3yO2S4|!vF${!}Z~!}Z~!}Z5!uJ$}!{EI}!}Zn}!}Z&~!}Zl!u;J~!}Zc!yE1!}Z$50!}Z3!y|$3Q50!}ZQ!zI25O2S51!}Z,!z:$51!}Z44iQ!#:~:y!#:~$52!#D~X!|J05!$X+%5!$X+'5!$Pa,5!$X+,5!$X+253O2S56!u6$!$X+~!$X+~!$X+2!uJ%!$UoH5!$X+m5!$X+%5!$X+k!u;K!$X+b!yE2!|J%!$X+2!y|%3Q5!$X+P!zI3!|J$!$X++!z:&:!#NJM5!$WX%5;!#NJ\!#qm&!#:,+!|^/<!|^&<!|^+=!u;-<!|^->!|^3<O2S5?!uJ$>!|^~!|^~!|^5!uJ$@!zII@!|^n@!|^&A!|^l!u;JA!|^c!yE1!|^%B!|^3<!|^&B!|^Q!zI2!|^$!#ri+!z:&C!|^O<!|^&D!|^Z7Q49!|O1E!|O&E!|O+F!u+-E!|O-G!|O3EO2S5H!u;$G!|O~!|O~!|O5!uJ$I!z:II!|OnI!|O&J!|Ol!u;JJ!|Oc!yE1!|O%K!|O3E!|O&K!|OQ!zI2!|O$!#rn+!z:&L!#N/>g01H]!%]k$!%:H'2S5MO2S5N!#Mx'5M!#Mx95EQ5NO4S5O!#X'Y!$,8-5P!|z&P!|z+Q!uW-P!|z-R!|z3PO2S5S!uf$R!|z~!|z~!|z5!uJ$T!zeIT!|znT!|z&U!|zl!u;JU!|zc!yE1!|z%V!|z3P!|z&V!|zQ!zI2!|z$!#rn+!z:&W!|zBJM!|z5XO2S5Y!|z,X!|z;PQ5YO4S5Z!#:{[!$N&0S5!$a0%5!$a0'5!$Ye,5!$a0,5!$a025[O2S5^!uk$!$a0~!$a0~!$a02!uJ%!$^sH5!$a0m5!$a0%5!$a0k!u;K!$a0b!yE2!}#%!$a02!y|%3Q5!$a0P!zI3!}#$!$a0+!z:&!$a0F1?Q1G!{,%cO2S5!$a5+5!$a5:5[Q5dO4S5e!#ap_DQ!$X3$!}+1!$a:%5!$a:'5!$Yo,5!$a:,5!$a:25fO2S5i!up$!$a:~!$a:~!$a:2!uJ%!$^}H5!$a:m5!$a:%5!$a:k!u;K!$a:b!yE2!}+%!$a:2!y|%3Q5!$a:P!zI3!}+$!$a:+!z:&!$a:@!%{l/5n!||+!s>/!}+9fQ5nO4S5oO3Q1Jg01L7!sA%O2S5p!{6%5pO1S5qQ2<Q5pQ5of0O3Q!s6,e!s62Z!s62O!s62D!s62;!s622!s614v!s62k!s62]!s62U!s62I!s62A!s628!s613|!s62r!s62!uf23Y!s62P!s62?!s612~!s62s!s62c!s62!t-22E!s6+Fg01LWQ2DO1S5rg01M9S5sfgg01NXS5tQ5tQ29Q1<O1g00akQ2;O1pB0000!#rU8!%,K-O2!#Az'P9!&#J$!yc&2O2O3S5u!sj'_O2S5v!sT+Qe!sT1S5wO2S5xO3S5yQ5vQ24O4Q5rQ1tQ5rf0g01SQS5z!zN$xO2O3i261opB0126g01T3fgQ5uQ5vQ5wQ2F!~]$_!s+$3Q1yf0!}F$!|?$i271z!s_$7!#7=Jk!~b={!}o35Q1<Q5vO2g01U]!tS$!t3Ib!t3=v!t33!sxIe!sx=w!sx1O3O6O5Q!y-&W>Q5yf0O2!wO'g01Xffgf0Q5y!~|%g01ZPS5{!z'$!#38%O2S5|Q2Ef1fbQ!sA%5|Q2Yf2fa!s6-cf3f`!s6-sf4f_!s6-~f5f^!s6,3?f6f]!s6-Pf7f\!s6-Yf8f[!s6-ef9fZ!s6-rf:fY!s6-|f;fX!s6,48f<fW!s6-Af=fV!s6-If>fU!s6-Uf?fT!s6-]f@fS!s6-kfAfR!s6-vfBfQ!s6,52fCfP!s6-;fDfO!s6-DfEfN!s6-OfFfM!s6-ZfGfL!s6-efHfK!s6-ofIfJg01[1!s8%O2O6!s$Wi285PLL24!y9$8i29!s5$!yH%9i2:!s5$2!s5$:i2;!s5$!yw%;i2<!s5$!y{%<i2=5PLL19!s5$=i2>!s5$8!s5$>i2?!s5$7!s5$?i2@!s5$6!s5$@i2A!s5$5!s5$Ai2B!s5$!td%Bi2C!s5$!td%Ci2D!s5$!td%Di2E!s5$!td%Ei2F!s5$!td%Fi2G4PLL!tc%Gi2H4PLL!tb%Hi2I4PLL!ta%Ii2J4PLL!t`%Ji2K4PLL!t_%Ki2L4PLL!t^%Li2M4PLL!t]%Mi2N4PLL!t\%Ni2O4PLL!t[%Oi2P4PLL!tZ%Pi2Q3PLL!s3$Qi2R4P!w0'Ri2S4P!w/'Si2T4P!w-'Ti2U4P!w,'Ui2V4P!w+'Vi2W4P!w''Wi2X4P!w&'Xi2Y4P!w%'Yi2Z4P!w$'Zi2[4P!w#'[i2\4P!v~'\i2]4P!v}']i2^4P!v|'^i2_4P!v{'_i2`3P!vz&`i2a3P!vy&ai2b3P!vx&bi2c3P!vw&ci2d3P!vv&di2e3P!vu&ei2f3P!vt&fi2g3P!vs&gi2h3P!vr&hi2i3P!vq&ii2j2P!vp%j!#9=$Q5sf4g01[R!#9s-!#UK&!$q-%4!#9t+zQ2D!#:P']>!#:r$ei2k2H!tL%ki2l2H!tK%li2m2H!tJ%mi2n1H!s1$ni2o4segspB012oo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma wseg_dataN {RCa1 : RunCtx}  : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x23000) 0x72000 = true.
  Proof. exact wseg_data. Qed.  (* [comment removed for export] *)

  Lemma range_disjoint_subN : forall lo n c i, range_disjoint_b lo n c = true ->
    (lo <= i)%Z -> (i + 1 <= lo + Z.of_nat n)%Z -> range_disjoint_b i 1 c = true.
  Proof.  (* [comment removed for export] *)
    intros lo n [c w] i H Hlo' Hhi'. unfold range_disjoint_b in *. cbn [fst snd] in *.
    apply orb_true_iff in H. apply orb_true_iff. rewrite !Z.leb_le in *. cbn [Z.of_nat Pos.of_succ_nat]. lia_old.
  Qed.

  Lemma missb_subN : forall lo n i, D_main_missb lo n = true ->
    (lo <= i)%Z -> (i + 1 <= lo + Z.of_nat n)%Z -> D_main_missb i 1 = true.
  Proof.
    intros lo n i H Hlo' Hhi'. unfold D_main_missb in *.
    apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    apply Z.leb_le in H2. apply Z.leb_le in H3.
    apply andb_true_iff; split; [apply andb_true_iff; split|]; [| apply Z.leb_le; lia_old | apply Z.leb_le; cbn [Z.of_nat Pos.of_succ_nat]; lia_old].
    apply forallb_forall. intros c Hc. apply (range_disjoint_subN lo n); [|lia_old|lia_old].
    apply (proj1 (forallb_forall _ _) H1). exact Hc.
  Qed.

  Lemma kimg_okN : forall lo hi, D_main_missb lo (Z.to_nat (hi - lo)) = true -> (lo <= hi)%Z -> (hi <= 0x95000)%Z ->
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
    ltac2:(KReplay.run1z (kr_t_U9MainEntryN ()) [] "#&51p%1p%2p%3p%4p%5p%6p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=!u],@!s,%A!s8,BO1!s$b2g01;\p,3tidO1g00JcS1CQ!yt$@<S1DQ18Q!v=$tidO2S1EO2g00LgS1FQ1Eg00ORS1G!vD'!w'&H!s6$!vx$IO2S1JO2!t8$ZPS1Kg01_4S1Lg01`\S1Mg01bKg01cDg01ePg01g0S1NO1g01hgQ!s0&jF!s0$O4S1Og005US1Pp,3memO3S1Qg01keg01mMS1Rg00DBS1SQ1DO1!x/L!zy%;!vOAS1TO2S1U!y,O3!s/'5O1S1V!t/AO1S1WO2S1Xg016US1YQ!vI$o4S1Z!tD$BO1S1[!tO@3!s87:!t'%\!tF=]!s,%^O2S1_Q!tH$Q!tC&3Q!sD'`!tH=3!tH:!ui-S1a!s1,b!s,%c!sE/!y{$e!tK%g020\S1fQ1RQ!x<83Q!sc1gO2S1hg00:6S1iQ!s%7g00:US1j!sY'kO1S1lO1S1mO1S1n!s<%o!t>$gO1O3S1p!v%'!tW@!s+%bO1S1qO!vu0rO2S1sQ1lg022DS1tQ!t:%uO3S1v!w-1!su2!sp2w!z5C3Q!v~'S1xO1S1y!s2%z!sl/{O2S1|!tF7!sh%!sS0}!tA73Q!t#'~!sR-20O2S21!t#=!sS02!uB:3Q!u0$23O1S24!sX,O1S25O2S26!wU8!sB%7Q1oQ1tQ1nO1S28O3S29!t^:!t9$!t/3:!ud923!sE%!~{-S2<O2S2=!ud<!sS1>!v'4!s%+!s8+!u|2!}_$S2?!s,%@!sp'!#8M'!t,/BO2S2C!u`?!tf,!sg8D!tn:!sb2!#9y$2E!s,%F!sn5GO2S2H!wh9!sB$IQ1oQ!w`%J!t~=!t?+FO1S2KO1S2LO1S2M!t:/N!w94!sE0OO2S2P!#4u3!uW-2L!u31Q!xl:!tN$RO1S2S!sU/TO2S2U!ub9!sB$V!zL'kO1O3S2W!yC=!t#0X!zh7R!tz1YO2S2Z!v`C!sd+!wx&[!s,%\O1S2]!su/^!t`4!sE0_O2S2`!ua9!sB$aQ!#62%1Q1AO1S2b!ui%c!}4@!#:&/S2d!xv=[!sJ'e!sW/fO2S2g!vt=!sS0h!vB@!t>2?!th/!s$3S2iO2S2j!tG%g023jQ1u!t,$4!#8h%!#G:4!#Ff1S2kO3S2l!u3-DQ2bO2S2mg00R@S2nQ1L!vd%oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3g00HOS35g00K>S36Q1DQ36Q1C!s%$0Q1Dg00HmS37f0Q1TO2S38O2!sC$FQ38Q1J!s4&0Q1DQ1WO2S39Q10Q37!sE$WO2!sJ$!s$%Q36g009?S3:!sX%f1O2S3;!sW%f2g00MhS3<f1O1O2!su&=g00;4S3>g00\hS3?g025RS3@Q1O!#D=$g00FBS3AQ1>!tF$7f4!tz$f3O2O2f2O4g00]HS3BO3pB1000!s+%i201mpB1120i211d!s1$1O2i221zpB0122g026RS3!v,,Q37!u`$!v%$D!v%,D!v%+!uv,D!uv3S3EQ36Q3:Q3;Q3=Q3>Q3?Q!u@-Q!u;,D!u4,Q!u/3!u&%!t}%S3Fg00@ZS3Gg00OoS3HQ2ng00R`S3IO1g00SLS3JQ!s3%19[S3KQ36!s@$TJS3L!s3'bMS3Mg00ULS3N!s;'V7S3Og00VVS3PQ3Pg00W6S3Qg00ThS3RQ!sQ&Q3OQ!sG$Q!sB$WVS3S!x]%YGS3T!yk$DO2S3Ug00aDS3Vg00ZQS3W!v0$UQ!sJ&!vv$XO3S3Y!w}$[4S3ZO7Q3M!t87Q!tO9Q!tJ$Q3Yg00c1S3[g00cXS3\!s<$!t7%HO2S3]Q1>O3S3^O4Q!t5]UQ3V!s}'!zq$_!su+!s^@!uq%YQ3_O3!si$!tU'!s$%g00[T!sf,QO2S3`g00\6f0!|:$EhS3a!yX$BO2S3b!yf%g00]hf0f!|~$BO3dg00^!wG&f1O3O4S3ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q3Ef0i267__arith!s<$6i277liafas!sM%7!{C/g026m!{?31TO2!{J,1Tf3O2S3dO2S3eg028Wg0296g029Sg02:5g02:WS3fQ!s%$g02;9!#6R13gf2Q1TQ2iQ3a!yX'!s1&2iO2!v2$6!t<%Q3<Q3gO1O2Q2iO3dQ3GQ!|<$!|&$Q!|2&Q!|,&Q!|$&!x3BT!t8'S3h!x30Q3`Q3c!w#%!vs%!vj&10Q2i!~t$S3if0!vj%!v_'ieg02;[Q1NO1Q35!t1$d!uN$0Q1Tf0O2!#4G&0NjS3jQ!#T$%!#CH'!#TA'3k!s,%lO1S3mO2S3nQ1FQ1D!{b&o!#5#&mO2!s?'GQ1H!s7$S3pO2!#3y-S3q!#83&!sd$rQ3Hg00PKS3s!s[%f1O3pB0000i282Ha!tv$8S3tQ!sS$!t<'!s~/!sF$ug00Po!#Yn&<O1S3vO2S3w!t>'?O2!sc'v!s1'g00Q`Q1?!s9$!tx3xQ3Gi296__sat1!vx$9i2:!s6%2!s6$:i2;!s6%!wb%;S3yQ3H!x:$!x}1g00SlS3zQ36!#:L${Q!#61+``S3|!#38Yg00XdS3}!xK$4O2S3~!yP&S40g00akS41Q3P!z@DX!z5$W!s2'~O3S42!#3P&8!zE;i2<4__x1!wm$<!yx'Df0!w%&T!}X&1O2S43!w{0<f0f5f!s:$!~e%=;!~e&_de!#3G$=!#\3$Q3eO2S44g00_3S45Q3dg018Xf2O1!xB'<f2!}I$!{2&IO2Q!zZ+!s4$!zZ&JO2S46!xX/!yo&!z?%1I!z?,!z9%!z601J!z61Q3nQ3qQ3tQ3uQ3wQ3x!v^$!s%$1YQ3Ig02=Ug02>AS47Q36g02>jS48!sG$lO2Q!s<$Q!s7&kO2!s1'jO2O3O3g02?SO2!ye'O3!yg,19=S49!t;$!#3q$f1Q!s6&!y}$3O2f2!sB'O4O4!#49+!z'[Q!y~%3kO2S4:!#4P&!yv+!s}W!z/%~Q4:!#:\%_!s}J40!tGa!#:j$7O2S4;!uQ,13!#5O$2!tT4!#=i[!|T+!sSA42Q3[!#=S/8!s$%!}1;!}%%i2>4__x!#7v$>i2?4__x3!s4$?Q!zJ,!}K$2O2S4<!#E-$f1f3!#GC%Q!s:%17f4!#HU-!}o%4O2S4=!|N%4=!#E\%!#Dt1!#E$0<!s+$>!s+$?f0Q3<f9O1Q1?f:f6f7f8!#nL$O7!#:Q,9!#6M$!#6C$i2@!#6S$!u_%@i2A!s6%5!s6$Ai2B4cstr!s4$BO2S4>O6!#;+237!tI%3!#=?&!#;8%Q!#7H'!#7K4!|M02O2f!#=\'!|Kc!{L'!y{&!#<L%2S4?!{\<!svE42Q!sf+h!#7PC!yE%!y=%!y+,37f0f!#M<&!s7%Q43f2!vR+!xE3!vt%4O1f5f2O3!x2-=Q44Q4>O6O>i2C2Hm!t:$Ci2D2Hd!s2$D!s+$!#6V$1O4Q1CQ3EQ3FO2e!#87&!#Cf$DO2S4@O2S4AQ45!zK$!#BBH!#HF\U!#H;HU!}[2!#B}<!#R+'DO2Q46O2!#C&0O2S4BO!#S&/!}$$8Q1>g00A6S4CQ1Pg02@?S4DQ1UO1!#os$2AeS4E!s7&S4F!#PL'4F!#PL44F!#SD5!#PIG4F!#PII!x+$Cg02CJS4GQ1PQ1UQ1WO3!t8Jg02E4!s]%!#Ss-!tBEMQ1OQ!#r'&Q1XO4eQ1KQ1LQ1QQ1_Q34g02F`S4HQ1[Q1^Q!#LJ+2HXS4IQ1[g02JKS4Jg00IhS4KQ1^Q1[O!#?2%B!#IUo1[O2!#OJ,^O2S4L!#I]E!u3$!yV3!teg4L!#3B/!tR@^!~n$!{&25!w6-eQ33Q4HQ1`Q1d!w1+Q4IQ1`Q4JQ4KQ1dQ1`!vzz`!vz0dO2S4M!uNG`!sS$!vzvM!vzMd!vzCpQ32!#;#%!#_@&g02JkS4NQ1oQ1oO2S4O!#3R1f0Q1gO2S4P!#3$+P!#_Q13<Q1oO1S4QO2S4R!#3;&PQ4Q!#3;1>g01LWQ3Jg00;NS4SQ19!#{;'S4TO1S4Ug01M9S4V!#_:,2KES4W!~=$hO2Q1oO4g01SQS4XQ4Tg01A@S4YQ1o!#8J&!u%$ZO2O2S4[O3S4\!#?X$!#=S$CQ!u^4Q1D!s\&]O2S4^!ub']!#Ic%_Q1CQ!uR,]!uR3S4`Q4\O2S4a!xg%g02LkS4b!t9$0Q11!u^$S4cQ4cO2S4dg00MCS4eQ3:!xY$N!vf$0g02MVS4fQ1oQ4c!#V<%!sY%g!s:&4gO<!{Ug!s|%hQ3VQ4!yyD4d!yq'O!s9%7S4i!vi$`Q4\!#<I~!#<I$!#`&1!wq$jO3S4k!u0+!t'V4k!#<y/!#Ho^!v`'S4l!#BVGkQ4h!#_R7!#>L>!zW%!zL%!zy%!x3%m!zW-c!zW0!#4C2!~^-3>Q4UQ!|w-!|L&!~J%oO4Q4[O3!|C'!s_%g!s_>f0O2S4n!sa$S4o!sd2!sX'g01[R!$4_$p,3inpp,5rdraw!$1\%4S4pQ4Z!sl&qQ4U!t>%f0!sw$i2E1o!s|$ES4r!t#'[Q4rQ3a!s2%O2Q4qg02N8!t5=Q1OO5O6!u;0!tC&g02OjS4s!sc2mbase!sk1p,4regs!se%p,2MEQ1O!sm%!vN0!#Jh&4QO2Q4KQ1?g02Q_O2S4t!#4D&S4uQ!#[>:Q!#[/+!#JXW!#QR%!#Zr+v!#J@Oj!zh'g00XA!s?$~g02R\S4w!sG$!s+%h!}R'1Q1@O1S4xO2S4yO3Q4yO3O3S4z!#J~I!vR&17!yh%{!{C&1g!{C%4Kf1g02S?S4|Q4|Q4cQ4xO2!s'$O2S4}!#[h2Q1?!#P=%2S4~!{v-=!t$-!wb$t!#Jd+4ZO2Q45!x1$!#53~3VQ4j!#JVG4j!#JVTg!#]K%g!~q&!#J^2O6O<O6Q4]g02S\S50!$3>$6Q4AQ4BO!~J6g02T=S51Q4@!t,&!#30&e!~w651Q4CQ1PQ4DQ1hO1O2S52Q4E!s3$S53!sf14\eO4!#O:$4OQ4aO2e!tW+1!#=L7!wq$52O2Q53O2S5!#V{&FQ54!#@5'!#=N'54!#?z3!#>X$e!t,,!#KD%hQ4QO3!sE,!#JF1p!#JF0vQ31Q35Q4SQ1>O1S55!#3m%5!#7]$NQ1l!#B@$56!t3-sQ3<Q1lO1S57O3S58!v`6!#A-%sO2Q1lO4S59Q4XQ4TQ4YQ1lf0!u>$3O2O2i2F1b!|P$F!#Cn1Q5!#P22f0Q1rO2S5:!vO,:!#C^157O2S5!#{X%Q5:!s7$!#CV0Q4UQ!t_1!$BJ&O2S5<O3S5=O!#BX/!tX4!ze$!tY$>O2S5?!t\'>!#BX$5@!u6$!tT+>!tT3S5AQ5=O2S5B!}_&4b!t4$!#BS$:O1S5C!#;m$5DQ!#BN3Q4fQ1lQ5C!#BI%5C!zQ$!#BFn5CO2S5E!#BFH5D!#BF2!vT$AQ5=!#BC~!#BC7rO2O3S5F!#AT^5F!#B@j5E!#5|G!u;%5FQ5E!#B=S!z<%!z1%!{j&!x}$!z9+C!#B:b!|~%lO4Q5<!#B:2r!s_94n!sW74UQ5<!#AS-!sE+E!#A?%5<O2!tP61r!tP&g02U_!#@sDf2!#@u7O:O6!v1$0Q1r!#9$@Q!#8{%r!uq/!#8{Cs!#8{$GQ4E!s3$S5H!sf15=!#8{'56Q5B!#8{15!#^U8Q5GO2Q5HO2S5I!#5R+I!#5R'!#3q+I!#5G3!#4{$e!t,,58!s:'g00lOS5JQ1PQ1mO2S5Kg02WTS5LO6!#953v!#950|Q30Q4HQ1wQ1{!#XE0w!#XE&{Q1w!#XEyw!#XE/{O2S5!#XEGw!sS$!#XEt5!#XEM{!#XEA21Q2~!vz$}Q20!vz1}!vz&20Q1}!vzz}!vz/20O2S5N!uNG}!sS$!vzvN!vzL20!vzC6Q2}Q4HQ22Q25!vz022!vz'5Q22!vzy22!vz05O2S5O!uNG2!sS$!vzvO!vzM5!vzC9Q2|Q35Q55g01BHS5P!#7>&O1!#E,&!#F/,27Q4QO3S5Q!#Dr;27O!#H<$S5R!#C9,o!#Dr$S5S!#Du$!#Dp8!#aP6!w9%T!#6D+T!#HA5T!#a=5Q4UQ!tR1Q!uU/!t]%UO3S5VO!#`FD!tU%WO2S5X!tX'W!#Dl%Y!t[1W!#`F35ZQ5VO2S5[Q!#]f$!s7$!#BI~!#BI05OO3S5\!#BA_\!#BAG!#]-H5\!#]-V!w?%!w4&m!w4-!#\{c!yu%oO4Q5U!#Ag125!s_-o!sF-S5]!#\`-Q4p!ss&!y@%^!{k&_!#Au/!sd'ES5`!#B?&UQ5`!#B+&UO2S5aQ5_g02YH!#\HP!tA&Q!#\C\!sh$!un,!#[s`!#[FP5O!y$+!#Z`O!#ZV'25!#ZV%!#Z71Q!#Z&725!#Z&45^!#Z&$25!}O~!}O%!#98,!#89B!#Z&Q25O2Q1FQ25!#Z&@5WQ50Q25!#G{G!s{%!|,'!#G{B27!#G{$bQ4E!s3$S5c!sf15V!#Yx-5[!#YxJbO2Q5cO2S5d!#8]+d!#8]5d!#8]3!#82$!#Yx,5Q!s:+!#Gv%nO2S5eg02[<S5f!#Gv429!#Gv/2=Q2{Q4HQ2:Q2<!#?~0:!#?~&<Q2:!#?~y:!#?~/<O2S5g!#>RF:!sS$!#?~ug!#?~L<!#?~BCQ2z!vz$>Q2B!vz1>!vz'BQ2>!vzz>!vz0BO2S5!uNH>!sS$!vzvh!vzMB!vzCHQ2y!vz$DQ2G!vz1D!vz'GQ2D!vzzD!vz0GO2S5i!uNGD!sS$!vzvi!vzMG!vzCJQ2x!#Gv$Q!#GqBI!#Gq%j!#Gq<I!#Gq'kQ!#G_U!vz$l!#6$+l!#6$5l!#G_:kQ!#GB$mO!#GBE!t8$nO2S5o!t;'n!#GB%p!t>1n!#GB4qQ5mO2S5r!#GB&qQ5m!#GB~!#GB1iO3S5s!#GB_s!#GBns!#GBW!w?$!w4&m!w4-!#GBdl!#GB<GQ!#G';!y%$t!z}&uQ!#Fm15aQ5ug02]0!#FbQt!#Fbct!#Fb,G!#Fb~!#Fb4i!#FbbG!#FbOG!#Fb5t!#Fb%G!#Fb~!#Fb$i!#FbHi!#FbTG!#Fb%G!#FbAnQ50Q2G!#FbHG!#FbOI!#Fb$vQ4E!s3$S5w!#Fb1m!#Fb/r!#FbJvO2Q5wO2S5x!#7`+x!#7`5x!#Fb4mO!#Fb1j!s:+5eQ!#FR7J!#FR0PQ2wQ4HQ2NQ2O!#>Z0N!#>Z&OQ2N!#>ZyN!#>Z/OO2S5y!#=-FN!sS$!#>Zuy!#>ZLO!#>ZBUQ2v!vz$QQ2T!vz1Q!vz'TQ2Q!vzzQ!vz0TO2S5z!uNGQ!sS$!vzvz!vzMT!vzCWQ2u!#cN']>S5{!#BQ6V!#BQ%|!#BQ<V!#BQ'}!#BQV!vu$~!}o,~!}o6~!#BQ:}!#c20{O2O2S60O3S61O!#BdETO2S6!sZ$3!tN&6!t5%S64!tQ062!#Bd365Q61O2S66!#Bd%!s7$!#Bd~!#Bd1zO3S67!#Bd^67!#Bdm67!#BdV!w?%!w4&m!w4-!#Bdd~!#9U&60!#Bd2T!s_-o!sF2!#Bx5!y=$8!{L%69Q!#b},!sa+ES6:!sd&60Q6:!#b}%60O2Q69g02^eQ1O!#<F$!ty-!s|&!#B|]!sh$!uN,!#B|~!#B|3z!#B|bT!#B|OT!#B|468!#B|%T!#B|~!#B|$z!#B|Hz!#B|TT!#B|%T!#B|@62Q50Q2T!#B|HT!{e/!#B|CVO1O2S6;Q4E!s3$S6<!sf161!#B|-66!#B|I6;O2Q6<O2S6=!#83'6=!#8346=!#833!#7j$!#B|-|!s:+!#b`%kO2g02`b!#C-5W!#C-0ZQ2tQ4HQ2XQ2Y!#?20X!#?2&YQ2X!#?2yX!#?2/YO2S6>!#=^FX!sS$!#?2t6>!#?2LY!#?2B`Q2s!vz$^Q2_!vz1^!vz'_Q2^!vzz^!vz0_O2S6?!uNG^!sS$!vzv?!vzM_!vzCcQ2r!#B#G!un$@!|r,@!|r6@!#B#9!#C]5a!~]'!#B@-!#;V%b!#A9&AO3S6BO!#BHE!tl$CO2S6D!to'C!#BH%E!tr1C!#BH4FQ6BO2S6G!#BH&FQ6B!#BH~!#BH06?O3S6H!#BH_H!#BHnH!#BHW!w?$!w4&m!w4-!#BHc!z4%oO4Q6A!#BH2_Q!#BH/A!#BHA!y=$I!#BH%J!#BH/A!#BH+K!#BH&AQ6K!#BH&AO2Q6Jg02bV!#^`<p,3HvaQ1OO6!#Bh2I!#BhcI!#Bh,_!#Bh~!#Bh36?!#Bhb_!#BhO_!#Bh5I!#Bh%_!}O~!}O%!#8+,!#7,B!#BhR_!#Bh%_!#BhACQ50Q2_!#BhH_!|,/!#BhCa!#Bh$LQ4E!s3$S6M!sf16B!#Bh/G!#BhJLO2Q6MO2S6N!#8t+N!#8t5N!#Bh4BO!$YD62aQ4QO3!sE,!#Ba1c!#Ba0gQ2qQ4HQ2dQ2f!#>e0d!#>e&fQ2d!#>eyd!#>e/fO2S6!$?=Gd!sS$!#>eu!$?=Mf!#>eBjQ2p!vz$hQ2i!vz1h!vz'iQ2h!vzzh!vz&!uCHh!uC6!tZh!#~2Mi!voClQ2o!#^^$!$a%/10!%_8+8!$p'&6PO2Q10Q6PQ2kO!#^>,!$lg]!#5tY[!$l~+!sSB~!sS$!%Vn$]Q19Q3lO1O3!#6++!%@+_!y,$!vH&!y2&!tfM!}[+k!%Ab'!$mtICQ1F!%JA'Ff0Q3pO2!#5D%!x$+!%:2$0f1!wt+!$ml0Ep,4HtidO2!y4-=!xl3E!xb%1E!sl&S6QeQ!s&'5KQ!$Uw62l!#5h0mQ!%d~%Q4HQ1DQ2b!$R$0!$,4'bQ1!$,4tU!w0-bO2S6R!|HF!%g7%!#5euR!}tMb!}t8g01[1!vy%O2O6!s$Og02dL!wq/g02f9O4ei2G2H!%\&$Gi2H3HHI!s3$Hi2I3HLO!s3$Io").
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
