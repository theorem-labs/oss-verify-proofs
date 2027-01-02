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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FileSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MuslStrlen OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2 OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymExec2Sound OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymRun OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDrive OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MemSplit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupFacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8MainEntry OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SymDriveX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8MainEntryN () := KReplay.lz_vm "#$XPC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW;U8MainEntry@regs_ok_by_indexC:!tCy<!tC-N:!s1,2EN!tA~!tA88sr_mainNI!wE+4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I!yN@2bv00C8!vIt8PropExec4getr!uj,5Lists7ListDef3nth!zN~!zN+8all_regsK!v'D1!~S@1K!w-74True01!u@v8SymExec23SX26edenotI!t5~3SX24expr00K!t5~!t5,!vo92eq01!#5G@7Z_to_bv!yU{9U8Startup5me_raC!tv78eq_ind_r!#9<;3ad!#76>Z03!sa=subI!#7q>0!~S83and!sA/!tB60!vyA5bv_eqC4!tf&9micromega;ZifyClasses7rew_iff!#<-=t!siB5mkrel!sg<6of_nat!sF34Znat5Nat2Z6inj_lt!sh<>pow_pos_nonneg!w0=powI!~7=0!s_<:pow!t''!ub59SatDivModCZ_mod!sP&!t\C6modulo!#8?;4list01I!t?5:ZM!w-,!s{$!{w$!y?4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#8Zu=!#:Q&Sound4SX2S7u_small!{_F8!xII!w~=6option!y]8!t;35!t;I5!y^E7!#<C~!#<C+sp!#D&~!#D&&3sp!#KE~!#KE78spxN_val!vg~!vg-gp!t6~!t6-tp!#Fa~3SX22e!#CW~!#CW,s0!t6~!t6-a1!uF~!uF/2!t6~!t6&8me_szero!#G277and_!#=84!#IG%or!#F,95False!#8u3!s],!#8o+!#PJ$4List2In!#AVA2!sw<2!#EmDapp!#EM=8inj_succ!sJ>9i!#EL&!#B:?3!sD@1!#8DE3I4ELinuxProcessSemantics?!s<2<MemImageType7Segment!#UR~ec9u64_rangeC!tsJ5State8in_hwcap!wpB;!#KJ%_rev!sQB9and_morph!sOB6eq_iff!#OU8!t:%fl!sjC!yX$!y~C3inj!sI68ZifyInst7Inj_Z_Z!smB8or!uO%!yCF6C!#?O;length!x|v7WalkTac9layer_ou!#^$<4prod01!yCK>Riscv!sE+@word_to_le_bytes!{AwDrawDefs8canary_w!vPwCatExecD!wZ%_N!uK~!uK06lw_val!t1~s4rnd4!#:Iz=!#:I'Defs:progname_w!t?~!t?-4pn_wI!{CA!#T9<!#Ia&!#78~c3rdn!zp~6w!zb%!w5~!w5,6envp!xJ~!xJ06auxv_w!#NgC1!v|wSeqExec?rdn_!w$%_hit8!t9xtepTac6u_Z2bv!#8]}=!u?&layers!t7~!vT/skip!x1,!#nJ06Forall!#Dg-!sG91!z0~!z0/D_main!#Qq~!#Qq6!{O$pN!#m{~3SX26kentry00!#ZR~!#ZR+9!t=%_ok!#?CJ3Run<run_s!#GP$s!wOv5WorldRTgtO_!sl:_!sh$1M?loaded!t\,!|?u6RunCtx6rc_inp!z6~!z687RC_a1_1!uO}5rc_sp!t-~rc_mbK!|G~!|G/7!t7~!t7$5saddr01!uG~!uG04!t7~!t701!#zx~!#zx+2!uF~!uF06!#MFY8store_ok!#Xx73and!#@\ytoreOk?!tM'_window!#QQ13Nat;of_num_uin!#PC26!#zt$4uin!#[24;Hexadecimal!sH%9!sHD4!sHD!t4E1!#63~!#636:wseg_dataN!#UT5!#x]:2!#m?C5Psatz06!sOK2!tLN!$/M~!$/M$a_base!t5~!t5$5a_off!#@M~!#@M+4flat!t9~!t9-6estart!#p@~!#p@7kimg_okN!#H'z>!#H''Facts<!#H+$_missb!$&i<to_nat!#i/2!$<a%e!#F<w!{22deno!$/&De!vU~!vU/;!vU&self!#n/~!#n/$C!t:$!#I0$rdn_data!#gpP>stack_max_size!$1x<mul!#{^D5!sf<7add_0_l!#ZZ~6v_addi!xX~!xX/>!wB-tid!~n~!~n84keN5!ua~!ua/=!{;&!#fQ$!u`~!u`<6!xC~!xC0!u`&guard_w!ua~!ua8!w/'!#Va$!w/~!w/<3!w/~!w//?!u`&pagesize!#=R~!#=R+7know_ok!u[{!$M%/kn_image".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.
Abbreviation RPH := TgtO_zlib_uncompress3_fuzzer_ubsan.M.phdrs.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N TgtO_zlib_uncompress3_fuzzer_ubsan.M.init_pc)) (only parsing).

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
    [ELit 0; ELit 0x19fac; spx (-48); ELit 0x10800; ELit 0x74300; EVar 13; EVar 14; EVar 15;
     spx 8; EVar 17; EVar 18; spx 8; EVar 20; EVar 21; EVar 22; EVar 23;
     EVar 24; EVar 25; ELit 0x14904; EVar 27; ELit 0; ELit 0; ELit 0; ELit 0;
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
    ltac2:(KReplay.run1z (kr_t_U8MainEntryN ()) [] "#%SZp%1p%2p%3p%4p%5p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s${S16g002YS17g003CS18!u97!tW&9O1S1:O1S1;O1S1<O1S1=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=O1!s$uS1@O2g003ag005VS1Ag007IS1Bp,4regsg009BS1Cg009aS1Df0g00:9S1EQ!s%~Eg00:XS1F!tr%GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO2S1fQ1CQ1fg00;7S1gg00;QS1hQ1>O1S1ig00<4S1j!vl,=US1kQ1hQ18!|0$!zR,lO1S1mO1S1nf1g00>1S1og00?^S1pQ1mg00@AS1qg00@_S1rO3S1sO4!x-$A;S1tQ1AQ1kg00BbS1uf1Q1Bg00DIS1vQ1qO1O4O2O3i202HipB1120f1Q1DQ1FQ1e!sm$F0S1wQ!u,$FJS1xQ1>Q1qO2O2Q1gQ1iQ!u@+Q1sO2Q!tB&!t,&2S1yO3e!sQ5kQ1n!t4$oQ!u$%!s_'kQ1u!s?$BQ!tr0epB0120!vz$C!tq$Ef0O1!tu$!t,;Ef1O1!t1;!sC&!t52!u{&0!t0%Q1F!t1&g00G0!~g%p,3inpp,5mbasep,5rdrawp,3tid!tO&p,3memp,2MEO8!tl5pQ1mQ11!xU$Q1rO3!vV0!#3Z'3!x|'3!s5-!s%/!sM+!yE&zO1S1{O1S1|!~@?!vm$!vR<!uj&!vS:!sD&!wcE!wf&O1S1}!wkA!wQ&O1S1~!tF;~!woAG!t0$S20g00HXS21!t8$xQ1>g00I6S22Q1?g00IS!vS'{O1S23O1S24O1S25O2S26O2S27!sa$!wx<!}R+28!x$&S29f0O3i211b!u}$1Q!tN1J1S2:!#8|%!t<%;O2S2<O2S2=!t<+f0Q27O3!sh%g00JNS2>Q1h!{K%hf1O!s<$lS2?!sW$hf2O1f1f0O3Q1gg00KGS2@Q17f3f!}S$7f3f!xY$S2ApB1000Q1gQ!sI%2f1!sI%2f0O2!sh$Q1hf3O1!sA$3!sV%S2BQ2A!sB&4O1!t$$!sB&g00Kef2!tO%f0n20010!s#$12!s-%0i222b2!uG$2i232b1!s2$3i241n!s1$4Q!uY3Q2B!xG$2!s+$!xS%4f0Q1>Q2=Q27Q21Q2@Q2<!u?$gQ2@f0Q17!sF$7O2S2CO3i251z!t-$5!sU'6!sU+Q2<f0!w,&5g00LIS2DQ!yO$M0S2EQ28!xV$<O1S2FO2S2Gg00MLS2HQ1C!sm$Dg00N1S2IQ2Eg00NQS2JQ1G!s`$w!t1$8O2Q1eQ2F!s7'!so$KO<f1O4S2LQ!s{$O3S2M!t>'!}~%lO1S2N!yv%OO2S2PQ2EQ1q!sy$S2QQ10!s4$OO2!s?%g00O[S2RQ28!s<$S2SO2!wh%!x2'T!s['!si$Ug00P8S2Vg00PTS2W!s`%!xc%!w|%62Ha!v>$6S2XQ2UQ2V!si'!t'/!sF$Yg00Q8!#AA&;O1S2ZO2S2[!sX&1?O2!sc'Z!s1'g00QiQ1?!s9$!t}3\Q2@g00RIS2]g00RiS2^!{a$SUS2_Q!s3&T5Q2@f1O2S2`g00TSS2aQ2@!sB$U1S2bg00UUS2c!s;'V@S2dg00V_S2eQ2eg00W?S2fg00W_S2g!tD%XJ!s-&mS2h!x[$4O2S2ig00YPS2j!x;$;!|c%kg00Z3g00ZZS2l!s@$iQ!sI&5!sI%mO4g00[=S2nO7g00[]Q!t`&Q2fO2S2og00\?f0f2Q1wg00]1S2pg00]QS2q!#61$!s6$^1f0!~4$2qO3dg00^]!tl$qf1O3O4S2ri274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!}H%:!|+-:f0!uX$Q22f0!u?&!x[$:f0Q1?O1i2;7__arith!sq$;i2<6__sat1!s6$<i2=!s6%2!s6$=i2>!s6%3!s6$>i2?3Hi0!s3$?Q2Cg00_<S2s!}\$LQ2GQ!{|,=O1S2tO2S2uQ!{d,t!{d'Q!{_&!sH$v!y`3w!zz&!{J&t!{J,!{D'x!{D1v!{D3yQ2PQ2TQ2XQ2YQ2[Q!z\$Q2]!zE$Q!zM&Q2`Q!z<,`jS2z!xU,dQ!z,$Q2fQ2b!s=9!w?%ig00aNS2{!yZ&1@O2O4Q2nO7S2|g00b5S2}Q2eO1Q!t/X!s|%6O2Q2{Q2i!t&+~Q!s}&g00bWS30!t&\qO2S31!t,$m!t,&!s^Bmg00c;S32g00cb!sq,!#6@$>O3S33!sp&O7O8O8Q2oQ2r!{K%!{?%!{6%!{--0f0!v[$S34!xG$6f1O2S35Q2?!xW'2f2!{A$S3!v,$EQ36!xl$!yX1!{]-!#O[$!#Si$O3S3!tJ%;!{W%!{M%!{C'@!{S%4!s6$@i2A!s6%5!s6$A!{\%O2O6!#:T&=O2Q2sQ2<!{c'uQ2wQ2xQ!z<U!y-<|Q!yPC!xs+Q!xnW!xc&k!xcIkQ32Q!xFT34Q!x20:f2Q2;O2S38!x2&8!x2<Q!ww=!wm%!wc3O4i2B2H!#5$$BQ29g00dE!#IuXO6!#FI$g00emS39Q25O1O2g00gUS3:!s5%6!#GD:G!#G8:G!#HSH}O1S3;!#HOB~O1S3<!t9:3<!#HK@H!#M7&iN!#M7s!#LJ&!#M<=!s%>3Q1;O!#LwZH!w@;H!w@H3;O1S3=!w@B3<O1S3>!w@;>!w@AI!w@'k6!w@t9!w;R!#QH-!s8+2Q!#`nI!wO?I!wO;I!wOI=O1S3?!wOC>O1S3@!wO;@!wOAJ!t+&!#Xw%l^S3A!sd$R!#Xw8!tD%J!uO;J!uOI?O1S3B!uOC@O1S3C!uO;C!uOAK!uO-Q!uJ&S!uJ?K!uJ;K!uJIBO1S3D!uJCCO1S3E!uJ;E!uJAL!uJ6T!uJ?L!uJ;L!uJIDO1S3F!uJCEO1S3!#8=:3G!uJAM!t+%!#Vw,Q22!#NU&:O1S3HO2O2S3IQ1!#X,:3H!#Wx&3J!#S&'!#Ws&!s_-f0Q3I!sE'S3K!vh'IO2S3LQ3Jg00nA!#;s`Q39Q3HO1O2S3MQ3:!s3$S3N!#;o<M!wk;M!wkIFO1S3O!wkCGO1S3P!wk;P!wkAN!z76V!z7?N!uJ;N!uJIOO1S3Q!uJCPO1S3R!uJ;R!uJAO!uJ6W!uJ?O!uJ;O!uJIQO1S3S!uJCRO1S3T!uJ;T!uJAP!|[/!|@?11Q2N!#;n'S3U!|E73KQ3LQ3Ug00oi!{|\3MQ!{d?!zQ;1P!vtISO1S3V!vtCTO1S3W!vt;W!vtAQ!y@6Y!y@?Q!uJ;Q!uJIVO1S3X!uJCWO1S3Y!uJ;Y!uJAR!uJ6Z!uJ?!|u;1R!uJIXO1S3Z!uJCYO1S3[!uJ;[!uJAS!uJ6[!uJ?S!uJ;S!uJIZO1S3\!uJC[O1S3]!uJ;]!uJAT!uJ6\!uJ?!#3A:1T!uJI\O1S3^!uJC]O1S3_!uJ;_!uJAU!uJ6]!uJ?U!uJ;U!uJI^O1S3`!uJC_O1S3a!uJ;a!uJAV!uJ6^!uJ?V!uJ;V!uJI`O1S3b!uJCaO1S3c!uJ;c!uJAW!t+$g011Q!#Ncs!#M|$9!#M[$!#y@@2!#N[6!s//lO1S3dO1S3e!#Ni[!#8j:1W!wUIbO1S3f!wUCcO1S3g!wU;g!wUAX!yy6`!yy?X!uJ;X!uJIfO1S3h!uJCgO1S3i!uJ;i!uJAY!yy'39S3j!y|W!yj,3e!y`&S3kg014dS3l!#k4%17Q1>!sh%O2S3mO2S3nQ2EQ3mQ2SO2S3og015AS3p!u`$nQ3kQ3kO3S3qQ!s:+!#Z{-3d!zw+S3r!sR$!sO32O!sE&s!sE8!sn%!#v2$!sO&t!sO;23!sJ+u!ss<|!sJ+v!sJ<!|E%zO1S3w!tG-x!tp>!sO0y!sO$g015[S3zO2!s$/S3{O2Q3nQ!vk$68S3|Q3qQ3{!zq$nQ3kO2O3i2C2H!#|J$C!s+$Bp,4HtidO5g016RS3}!sS%g016iS3~!wT'!s/%r!s/'s!s/'t!s/'u!s/'v!s/'x!s/'yQ2]Q1nO1O3!s$1S40O3eO:!{F43kO2Q!$1x?!#BX:1Y!|lIhO1S4!$1|AQ3iO1S42!t9:42!|lA!#BM%!|gZ3rQ3l!x>%Q!{~0rO3S4!yD-3r!s:&4!s:-s!s:$!s7-t!s73u!s73v!s73x!s73y!s7&!z80S45O2S46!z;-7IS47Q43Q46Q3|Q44Q45!zD'rO2O3!#L[%!z@3Q!z;&rQ!y-<r!y-CZ!y-;Z!y-H41O1S48!y-B42O1S49!y-;9!y-A[!y-as!y-:sO3S4:!y-1!s:$;!y-1!s:$<!y11s!y13s!y13s!y13s!y13s!y12S4=O2S4>O2S4?!y4'Q47Q4:Q4?!s/$;Q4>!y8$<Q4=!y8's!y8%!y:Bs!y:=s!y:C!#LP:1[!y:I8O1S4@!y:C9O1S4A!y:;A!y:A\!y:at!y::tO3S4B!y:1!s:$C!y:1!s:$D!y:1!s:$E!y=1t!y=3t!y=3t!y=3t!y=0S4FO2S4GO2S4HO2S4I!y@0BQ4I!s/$CQ4H!s/$DQ4G!yI$EQ4F!yI't!yI'!yKBt!yK=t!yKC\!yK;\!yKI@O1S4J!yKCAO1S4!#j&:4K!yKA]!yKau!yK:uO3S4L!yK1!s:$M!yK1!s:$N!yK1!s:$O!yK1!s:$P!yN1u!yN3u!yN3u!yN-S4QO2S4RO2S4SO2S4TO2S4U!yQ0LQ4U!s/$MQ4T!s/$NQ4S!s/$OQ4R!yZ$PQ4Q!yZ'u!yZ,!y\Bu!y\=u!y\C!#W/:1]!y\IJO1S4!#_VB4KO1S4!#Mj:4!#_VA^!y\av!y\:vO3S4X!y\1!s:$Y!y\1!s:$Z!y\1!s:$[!y\1!s:$\!y\1!s:$]!y_1v!y_3v!y_+S4^O2S4_O2S4`O2S4aO2S4bO2S4c!yb0XQ4c!s/$YQ4b!s/$ZQ4a!s/$[Q4`!s/$\Q4_!yk$]Q4^!yk'v!yk/!ymBv!ym=v!ymC^!ym;^!ymIVO1S4d!ymCWO1S4e!ym;e!ymA_!ymax!ym:xO3S4f!ym1!s:$g!ym1!s:$h!ym1!s:$i!ym1!s:$j!ym1!s:$k!ym1!s:$l!yp1x!yp&S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4s!ys0fQ4s!s/$gQ4r!s/$hQ4q!s/$iQ4p!s/$jQ4!sS%kQ4n!y|$lQ4m!y|'x!y|1!y~Bx!y~=x!y~C!#bR:1_!y~IdO1S4t!y~CeO1S4u!y~;u!y~A`!y~ay!y~:yO3S4v!y~1!s:$w!y~1!s:$x!y~1!s:$y!y~1!s:$z!y~1!s:${!y~1!s:$|!y~1!s:$}!z%&~O2S50O2S51O2S52O2S53O2S54O2S55!z%0vQ55!s/$wQ54!s/$xQ53!s/$yQ52!s/$zQ51!s/${Q50!s/$|Q4~!z2$}Q3z!z2'y!z23!z4By!z4=y!z4C`!z4;`!z4ItO1S56!z4CuO1S57!t9:57!z4Aa!t+&!#aT-!$gl-!#dI'S58O!#ak=!#iw:1a!uaH56O1S59!uaB57O1S5:!ua;:!uaAb!ua858O1S5;!uR?b!uR;b!uRI9O1S5<!uRC:O1S5=!uR;=!uRAc!uR9;O1S5>!uR?!#lS:1c!uRI<O1S5!$8zB5=O1S5!$8z:5!$8zAd!uR9>O1!uO?d!uO;d!uO@!uL%?O!#_H%2D!s9'@O1S5A!s<&EQ22!s%~22Q2I!$k4$!$ij$O2!s0~!s0~!s0~!s0I2FO2S5BQ!$bk,Q2I!x/$JQ5AQ2@!$ZV$!sX+i2D1x!x~$DS5CQ!s%~C!xR&O1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1g017cS5c!~S&2@!vb$E!vb$IQ5Cg018HS5dQ5@Q5bQ!sO=Q5dQ5=Q5a!sJC:Q5`!sJC7Q5_!sJB4uQ5^!sJCeQ5]!sJCWQ5\!sJCKQ5[!sJCAQ5Z!sJC9Q5Y!sJC2Q5X!sJB3iQ5W!sJCgQ5V!sJCcQ5U!sJCaQ5T!sJC_Q5S!sJC]Q5R!sJC[Q5Q!sJCYQ5P!sJCWQ5O!sJCTQ5N!sJCRQ5M!sJCPQ5L!sJCGQ5K!sJCEQ5J!sJCCQ5I!sJC@Q5H!sJC>Q5G!sJC<Q5F!sJB1~Q5E!sJC!%#<$5D!sNAf1!#;X'!$s#$!#69$2O<!s$a!$s|%2KO<f0O4Q5Bg018lf2O1!$^v&If2!#9A$!$b:2p-0!tY$!$b=0g019QS5eQ2@Q!s+%2`f!s<$oS5fQ2@O1O4f1Q!s2+!$bkC!$b#E!$q1$9O2S5g!$b2'!$ir^l!s+~!s+~!s+'5g!$k%&!#=n&S5hO3Q!s'~!s'c32!$l9&F!$o-'!$n#+1:M!wu7f3O6!$g4Di2E4__p!$tj$E!zu&!{D$f0!#FL~!#FL'f!#FG~!#FG~!#FG~!#FGTf3!$kp4!s+$Ef0!#N;<!s%~Ef7O1!s$aS5!$7j:5!$7j4Q2If7O1f4f5O4!$n_:i2F4cst!{t%F!$na$!#OG$i2G1i!s1$Gf0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#9_$!%+c$GO4i2H2H!%-=$Hi2I1H!s1$Io").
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
    rdn segs (D_main sp0 inp rdraw tid) (Z_to_bv 64 0x94590) 8
    = Some (word_to_le_bytes 8 auxvpN).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U8MainEntryN ()) [] "#'lzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g00SUS10g01;1O1g01<0S11p,3tidO1g00JlS12g0000S13g00@AS14g002YS15g003CS16g000jS17Q!s%1g0024S18O1O1S19O1S1:O1!s4%;O1S1<!t7&2S1=O2g00M0S1>Q1=g00O[g000LS1?!ss$!sk&@Q1?Q!sc%AO2S1BO2O2Q11g01=VS1Cp,3inpO1O1Q12Q13Q14Q15Q1<Q!sB-2S1DO2Q1>Q1DQ!si%p,3Hlo!sW$?Q!u?4!s%ng001OS1EQ!s%N!ur&F!vZ%!s$w!vB%p,3sp0O2S1G!v0%hi!v0$G!v3~!v3$!s%C;!tz/S1HO1!s$j2g01>MS1I!yD$!yG+!ud2E!s/-E!s817!s8-9O!tl$J!t+'S1K!s/'LO1S1MO1S1NO1S1O!tS/S1PO2S1Q!zN$P!zN$S1RO2S1S!ta%g00I6S1TQ1Pg00N1S1Ug00:9S1VQ!s%7g00:XS1W!t/,X!s1,YO1S1ZO2S1[!t9&\!urCE!s/1!s%+J!u</!s$3S1]!|q&]!|q&S1^!t5'T!s<$U!t}$!tu$S1_O2S1`!ta&ag015AS1b!sT$[Q1]O2S1c!s4$`Q!vN%dO2S1eO2S1fO2S1gO2S1hO!u@%S!t7-P!uI$:O1S1iO2S1j!t2&k!sJ$!ta2?!|{%2S1l!sM&mQ!tT&j!tT&n!s4$l!tT&oO2S1pO2S1qO2S1rO2S1sO2S1tg01?8S1u!t\$h!s+$sg01?aS1v!s4$Sg00F0S1wp-0Q1SO2O3S1xQ1uQ1\Q1gQ1kQ1rg00MLS1yg00KGS1zQ1z!tN$zf0i201xpB0120!s9%Q1zg01@GQ13f1f0O2O1i211y!sJ$1!sP%S1{!vo$jg01@eS1|!s^%!s%1T!t-$!t%'!s19T!sS'w!tE%AK!tP+AnQ1T!tP&4O2i221m!s]$2i231n!s1$3S1}!wb$P!sh%!vm&~Q1ZQ1ig017cS20g009BS21!tj-U!s%$!tb821!sr'Uf0O1O2!ui&22Q1YQ1i!sD'iO2O<S23OBS24Q1B!s%$!sA%BO2S25O<S26!wO$^Q1f!s+$qQ1v!s/$^Q!ww&^O2O3!sK$aQ1eQ1mQ1pQ1y!tv'3!ts03Q1{!zy$lQ!w9`}!zd$]!t}']O2S27Q1_!zx'Q!u}&!vMH2!}6'!sd+!s}&!{l'O<S28OBS29!vD&25O<g01BRS2:Q1cQ1dQ1nQ1o!unB[Q1jQ24!u2&27O<!vGG29!y7'~O<O6!s$'g00O3Q1@Q1AO2S2;Q1>Q14Q1@O!#4q'A!#4$%4!x?$pB1000!s+%S2<!sK'@O2S2=g00P8S2>g00PT!s|%f1O3pB0000i242Ha!ti$4S2?Q2=Q2>!sf'!t$/!sF$@g00RIS2Ag00RiS2BO1Q10Q2BO1g019oS2CQ1zO1g00TSS2D!s3'bWS2Eg00UUS2F!s;'V@S2Gg00V_S2HQ2Hg00W?S2IQ2EQ!sL&Q2GQ!sB$Q2Ig00U1S2J!sB:W_S2K!}S$0YPS2L!w?$4O2S2Mg00aNS2NQ!s<&PO2S2OO4g00[=S2PO7S2QQ!t$9Q!s{$Q2Og00c;S2Rg00cb!s9$!ss%!wZ$<O3S2SO4Q!ss%TO7S2U!u>:!t7@g00ZZS2V!tB%!t2'iO2S2WO3S2XQ2NQ!t8-Y!t3<!tJUQ2MQ!vC,!}-$Z!t7&!s^BZQ2R!td,O7!tLYV!sr'!tO%!#:F'2[O3S2\!up0g01C:S2]!t5V!va%!uPJ!tD%O!uP+!s$'g00[!tK-IO2S2^g00\?f0f2Q1wg00]1S2_g00]QS2`O2g00;7S2aQ!s;$^1f0f2O2Q2`O3dg00^]!zp%f1O3O4S2bi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q1tf0i287__arith!s<$8i296__sat0!s6$9i2:!s6%1!s6$:O4!#?3,\!#>m6Ug01C^S2cg00;QS2dQ16!#?R$2eO1S2fg016iS2gQ2fg00FJS2hQ2e!x-,Q2AQ2fO1S2iO3S2jO2O1S2kO2S2!#?g$Q1bQ!#A/$2!#?Y$!s$,eg01D>S2mQ1PQ1Yg01EcS2n!vH$0!s|&oQ1]Q2jO4S2pO3g00HXS2qQ21Q1Y!s+$!uV2!#D4@!#F}7!s5+FO1S2r!#D2/2sO1S2tO1S2uO1S2v!s<%w!sI/x!#7S$2x!#DU&2y!w',2x!#=c'S2z!v0,3Q1[Q2xO2S2{!v;$z!v;2!#?K$Q!#IO%!uY-!t+3ZO2S2|!#>8%}Q1bQ!sx&|!#5b%~O2S30O2S31O2S32O2S33O2S3!y4/k!t%7iO2S35!t%%36!#Dv+!u-$37Q13Q35!t4%38O2S39O2S3:O2S3;O2S3<O2S3=Q!#Dq$33!s+$<Q!#DQ'3!tF$3;Q!#@:$2yQ31!s+$:Q1vQ2y!t^$wp-0Q2y!#@:&2}Q30Q36Q39!#<q@2|!tj$!#@:`2x!u~$wQ1z!uk&>!#Cf$Q23OBS3?!#?=,Q2:Q2{Q2~Q37Q38!#?8I!t0%3>!#?8B!uE%3?!#?87Q2;Q2<Q2?Q2@!}G$!#=P,Q!#=K%Q!#=F%!#7d;!#:p<!#9}{!vq%@!#7SG3@!#9}l3@Q2WO3S3A!#9m/Q!#9h\!u;KA!#9h9Q2^Q2b!#8[$!#8O$!#8F%3=f!#8'$8!#81$!#8#'34eQ2cQ2fg01FCS3B!#6@$GKS3Cp,5rdrawO!~O$DO2g01I0S3EQ1YQ!sE1O6Q!#6~&Q!#6y$2o!zP$DO4S3FO!#406!#6c/E!#6B0!#6`'L!#5u%3G!s,%H!s,%I!s,%J!#62$3J!#62&3K!#4%+3JQ1_O2S3L!#4%%M!#61+3JO2S3NQ13Q3L!#4%%OO2S3!s0$QO2S3RO2S3S!#SO/kQ12Q!t13!#?i'3T!t6&U!#59+!t6%V!t6$T!t6&WO2S3XO2S3YO2S3ZO2S3[O2S3\!#59&S!s+$[!#59,RQ1kQ3Z!#59%3KQ3Q!s+$YQ1v!s/$K!#59%3K!#59&3MQ3PQ3UQ3X!~rA3L!tj$!#59`3J!v'$w!z]$!uk$]!#NM/8OBS3^!#5>13NQ3OQ3VQ3W!#5>I!t5%3]!#5>B!uJ%3^!#5>~!#5>~!#5>7!vv%_!#3%H_!#5>m_Q2[O3S3`!#5>k!u;J`!#5>S\!#5>9!#4&1!}{3U!#5[$Q2g!s+$!#Es$4O2Q2iO3S3aO2!~A%b!#BY'!#3C%b!#Ec2!#5^53JQ3aO4S3cO3Q!#EL%X!#ELHEQ3!#fc'S3d!#5E%d!#5E'e!u=-d!#DQ+3f!#DQ13dO2S3g!u%$f!#DQJ!t+4Q1XO1S3hO2S3i!#5C%j!v'$!t$%i!#58%kO2S3lO2S3mO2S3nO2S3oO2S3pQ!#6K2!t12?Q19O1S3qO2S3r!t1&s!#6N,!u>$t!t<$r!t<&uO2S3vO2S3wO2S3xO2S3yO2S3z!#6N&o!s+$y!#6N,nQ1kQ3x!#6N&eQ3m!s+$wQ1v!s/$e!#6N&e!#6N'jQ3lQ3sQ3v!#4&Ai!tj$!#6Nad!v-$!#6N$!uk${Q3hQ3q!#]pRXQ3q!sn'qO2O<S3|OBS3}!#722gQ3kQ3tQ3u!#72J!tq$3{!#72C!v-$3}!#72~!#72~!#728!wZ$~!#4uH~!#72m~!tO'qO2S40O3S41!#7=k!uFI!t?&!#7=Nz!#EU:p!#EU%Q3BQ1Xg01J`S42g01LCS43!#E9&Q1XO2O1S44O2S45O2Q3EQ1XQ44!#EQ93dQ45O4S46!#6qO!#E-%47!#6g$47!#6g&48!#4V+47!#6g+49!#6g147O2S4:Q13Q49!#6gJ!t+23hO2S4;!#5T$4<Q1bQ!sx&;!#5I$4=O2S4>O2S4?O2S4@O2S4AO2S4B!#6_2!t%3!yL$C!t%&D!#6W+!u-%E!t4$C!t4&FO2S4GO2S4HO2S4IO2S4JO2S4K!#6W%4A!s+$J!#6W+4@Q1kQ4I!#6W%48Q4?!s+$HQ1v!s/$8!#6W%48!#6W&4<Q4>Q4DQ4G!#3O@4;!tj$!#6W`47!x/$w!{/$!uk$L!#6W%3|OBS4M!#5n14:Q4=Q4EQ4F!#5nI!t0%4L!#5nB!uE%4M!#5n~!#5n~!#5n7!vq%N!#3NHN!#5nl4NQ!#5c$O!#5cj!u;KO!#5cR4K!#5c94B!#5c/Q42Q!#5Y-W!#5Y$!}Q$Q!#5Y+P!#5Y947Q4QO4S4R!#5Y+!#crR!s+'2tO1S4SO1S4TO1S4UO1S4V!#cD,4W!#60%W!#60'X!#4#,W!#60,Y!#602WO2S4ZQ13Q4Y!#60K!t+2ZO2S4!$'O%4\Q1bQ!sx&[!#4z%]O2S4^O2S4_O2S4`O2S4aO2S4b!#603!t%2iO2S4c!t%&d!#60,!u-$e!t4$c!t4&fO2S4gO2S4hO2S4!sa$jO2S4k!#60&a!s+$j!#60,`Q1kQ4i!#60&XQ4_!s+$hQ1v!s/$X!#60&X!#60'\Q4^Q4dQ4g!#3iA[!tj$!#60aW!u~$!#60$!uk$l!#cD-4m!#602ZQ4]Q4eQ4f!#60J!t0$4l!#60C!uE$4m!#60~!#60~!#608!vq$n!#3sHn!#60mn!#cD$4o!#60k!u;Jo!#60Sk!#60:b!#60-YQ2hQ1<!#}h$4pO2S4qO2S4rQ!#c9$!s9%s!#6+8WQ4qO4S4t!#6+VEQ17Q!#5l$u!#5l-v!#5l%v!#5l'w!#3c,v!#5l,x!#5l2vO2S4yQ13Q4x!#5lK!t+2ZO2S4!$1D%4{Q1bQ!sx&!$$n%4|O2S4}O2S4~O2S50O2S51O2S5!#c|3!t%3iO2S53!t%%54!#5l,vO2S55Q13Q53!t4%56O2S57O2S58O2S59O2S5:O2S5;!#5l%51!s+$:!#5l+50Q1kQ59!#5l&wQ4~Q4wQ58Q1v!s5$w!#5l&w!#5l'{Q4}Q54Q57!#3MAz!tj$!#5lav!u~$!#5l$!uk$<!#5l-5=!#5l2yQ4|Q55Q56!#5lJ!t0$5<!#5lC!uE$5=!#5l~!#5l~!#5l8!vq$>!#3WG5>!#5ll5>!#5l$5?!#5lj!u;K?!#5lR5;!#5l952!#5l7!#4_1!#pq&4S!#4\%5@!#4i,5AO2S5!~<$CO2S5D!#6B%!s9%E!#6B8vQ5CO4S5F!#EHX!#6:/5G!#6:$5G!#6:&5H!#41+5G!#6:+5I!#6:15GO2S5JQ13Q5I!#6:J!t+3ZO2S5K!#57%LQ1bQ!sx&K!#5+%MO2S5NO2S5OO2S5!s:$QO2S5R!#6:2!t%3iO2S5S!t%&T!#6:+!u-%U!t4$S!t4&VO2S5WO2S5XO2S5YO2S5!ti$[!#6:&Q!s+$Z!#6:,PQ1kQ5Y!#6:%5HQ5O!s+$XQ1v!s/$H!#6:%5H!#6:&5LQ5NQ5TQ5!#q@A5K!tj$!#6:`5G!u~$w!{^$!uk$\!#6:/]!#6:15JQ5MQ5UQ5V!#6:I!t0%5\!#6:B!uE%5]!#6:~!#6:~!#6:7!vq%^!#3}H^!#6:m^!#6:%_!#6:k!u;J_!#6:S[!#6::ReQ5DQ!#5895G!#58%`!#SZ\!#SW$!#5A,!#5G&a!#5G%a!#5G'b!#3>,a!#5G,c!#5G2aO2S5dQ13Q5c!#5GK!t+2ZO2S5e!#4D%fQ1bQ!sx&e!#49%gO2S5hO2S5iO2S5jO2S5kO2S5l!#5G3!t%2!sV$m!t%&n!#5G,!u-$o!t4$m!t4&pO2S5qO2S5rO2S5sO2S5tO2S5u!#5G&k!s+$t!#5G,jQ1kQ5s!#5G&bQ5i!s+$rQ1v!s/$b!#5G&b!#5G'fQ5hQ5nQ5q!#3$Ae!tj$!#5Gaa!u~$!#5G$!uk$v!#5G/w!#5G2dQ5gQ5oQ5p!#5GJ!t0$5v!#5GC!uE$5w!#5G~!#5G~!#5G8!vq$x!#32Hx!#5Gmx!#5G%y!#5Gk!u;Jy!#5GSu!#5G:l!#D[6!vp%zO2S5{!#bI%YQ5z!#bI95aQ5{O4S5|!#bI^!$FT$!#5h-}!#5h%}!#5h'~!#3_,}!#5h+60!#5h2}O2S61Q13Q60!#5hK!t+2ZO2S62!#4e$63Q1bQ!sx&2!#4Z$64O2S65O2S66O2S67O2S68O2S69!#5h3!t%2iO2S6:!t%&;!#5h,!u-$<!t4$:!t4&=O2S6>O2S6?O2S6@O2S6AO2S6B!#5h%68!s+$A!#5h+67Q1kQ6@!#5h&~Q66!s+$?Q1vQ5~!t^$!#5h$~!#5h&63Q65Q6;Q6>!#3I@62!tj$!#5ha!s%$!#5h%!uk$C!#5h-6D!#5h161Q64Q6<Q6=!#5hJ!t0$6C!#5hB!uE%6D!#5h~!#5h~!#5h8!vq$E!#3SG6E!#5hl6E!#5h$6F!#5hj!u;KF!#5hR6B!#5h969!#SEC!#4g-MO1S6G!#CU12S6HO2S6I!#6;'6H!#6;:}Q6IO4S6J!$8+S!tO$!#q>/6K!#61$6K!#61&6L!#4$+6K!#61,M!#6116KO2S6NQ13Q6M!#61J!t+23hO2S6O!#5-%PQ1bQ!sx&O!#4{%QO2S6RO2S6SO2S6TO2S6UO2S6V!#612!t%3qO2S6!#se$S6X!#61+!u-%Y!t4$W!t4&ZO2S6[O2S6\O2S6]O2S6^O2S6_!#61&U!s+$^!#61,TQ1kQ6]!#61%6LQ6S!s+$\Q1v!s/$L!#61%6L!#61'PQ6RQ6XQ6[!#3jAO!tj$!#61`6K!x/$w!{U$!uk$`!$$H-6a!#612NQ6QQ6YQ6Z!#61I!t0%6`!#61C!uE$6a!#61~!#61~!#617!vq%b!#3tHb!#61mb!$$H$6c!#61k!u;Jc!#61S_!#61:V!$$H/!%3T'6d!$$6&!s9'!#5Y76KQ6dO4S6e!#5YV!#5_'T!#Dn16f!#5c%f!#5c'g!#3Z,f!#5c,h!#5c2fO2S6iQ13Q6h!#5cK!t+1!#5c$!%%]%6kQ1bQ!sx&j!#4U%lO2S6mO2S6nO2S6oO2S6pO2S6q!#5c3!t%2qO2S6!$F^%6!$F^,!u-%t!t4$!$F^%6uO2S6vO2S6wO2S6xO2S6yO2S6!$F^&6p!s+$!$F^,6oQ1kQ6!$F^&6gQ6n!s+$wQ1v!s/$g!#5c&g!#5c'kQ6mQ6sQ6!$F^A6j!tj$!#5caf!x/$!#5c$!uk${!#5c/|!#5c2iQ6lQ6tQ6!$EuJ!t0%6!$EuC!uE%6|!#5c~!#5c~!#5c8!vq$}!#3NH}!#5cm}!#5c%~!#5ck!u;J~!#5cSz!#5c:q!$7,0!#Dn%@O2S70O2S71!$6{'70!#5h:fQ71O4S72!$d%D!#SL01OO1S73!#5],74!#5]$74!#5]&75!#3T+74!$cl$76!#3T$77!#5\+74O2S78Q13Q76!#3T$79O2S7:O2S7;O2S7<O2S7=O!#~n3!t13!$cl'7>!t6&?!#4d+!t6%@!t6$>!t6&AO2S7!sO$CO2S7DO2S7EO2S7F!#4d%7=!s+$E!#4d+7<Q1kQ7D!#4d%75Q7;!s+$CQ1v!s/$5!#4d%75!#4d&77Q7:Q7?Q7B!~EA76!tj$!#4d`74!v'$wQ1z!uk&G!$cl37H!#4i178Q79Q7@Q7A!#4iI!t5%7G!#4iB!uJ%7H!#4i~!#4i~!#4i7!vv%I!~TH7I!#4il7I!$cl$7J!#4ij!u;KJ!#4iR7Ff!$clG!}{22kO2S7K!#Aa'!~x&K!#AV1!$cI674!%%t$7L!#aXI5!%92%5A!#4c'M!t[,5A!#CB+7N!#a22AO2S7O!tj$N!#CBJ!t+3ZO2S7!%I{%7Q!ud$!sx%P!#4N%RO2S7SO2S7TO2S7UO2S7VO2S7WQ!#5a2!t%2iO2S7X!t%&Y!#a2,!u-$Z!t4$X!t4&[O2S7\O2S7]O2S7^O2S7_O2S7`!#5\&V!s+$_!#5\,UQ1kQ7^!#5\&MQ7T!s+$]Q1v!s/$M!#5\&M!#5\'QQ7SQ7YQ7\!#38AP!tj$!#a2aA!u~$!#a2$!uk$a!#a2-7b!#5W2OQ7RQ7ZQ7[!#a2J!t0$7a!#5WC!uE$7b!#a2~!#a2~!#a28!vq$c!#3BHc!#5Wmc!#a2$7d!#5Wk!u;Jd!#5WS`!#5W97W!#~=?A!#~=$7e!$CkX!%6o/7!#QT%7!#QT'7!#OK,7!#QT,7!#QT27fO2S7iQ13Q7!#QTK!t+3ZO2S7!#QT%7kQ1bQ!sx&!#QT%7lO2S7mO2S7nO2S7oO2S7pO2S7!#QT3!t%3iO2S7!#QT%7!#QT,!u-%t!t4$!#QT%7uO2S7vO2S7wO2S7xO2S7yO2S7!#QT&7p!s+$!#QT,7oQ1kQ7!#QT&7gQ7n!s+$wQ1v!s/$!#QT&7!#QT'7kQ7mQ7sQ7!#QTA7j!tj$!#Cnaf!u~$!#Cn$!uk${!#58/!#QT27iQ7lQ7tQ7!#QTJ!t0%7!#QTC!uE%7!#QT~!#QT~!#QT8!vq%!#O?H7!#QTm7}!#58%!#QTk!u;K!#QTS7z!#58:q!#oDFE!#4f0s!#_@0!#4p%80O2S81O2S82!#oN'8!%74:7fQ82O4S83!#6;I80!#5w$80!#5w&84!#3n+80!#5w+85!#5w1!th%6Q13Q85!#5wJ!t+3ZO2S8!$qx$S88Q1bQ!sx&7!#4i$89O2S8:O2S8;O2S8<O2S8=O2S8>!#5w2!t%3iO2S8?!t%&@!#5w+!u-%A!t4$?!t4&!sJ$CO2S8DO2S8EO2S8FO2S8G!#5w%8=!s+$F!#5w+8<Q1kQ8E!#5w%84Q8;!s+$DQ1v!s/$4!#5w%84!#5w&88Q8:Q8@Q8C!#3X@87!tj$!#5w`80!u~$wQ1z!uk&H!#5w-8I!#5w186Q89Q8AQ8B!#5wI!t0%8H!#5wB!uE%8I!#5w~!#5w~!#5w7!vq%J!#3bG8J!#5wl8J!#5w$8K!#5wj!u;KK!#5wR8G!#5w98>eQ4rQ!$`v980!$`v$8L!$`v[1EQ1NO1S8MO1S8N!#6O-O!#5H%O!#5H'P!#3?,O!#5H,Q!#5H2OO2S8RQ13Q8Q!#5HK!t+2ZO2S8!$Pg%8TQ1bQ!sx&!$P\%8UO2S8VO2S8WO2S8XO2S8YO2S8Z!#5H3!t%2iO2S8!$po%8\!#5H,!u-$]!t4$!$pz%8^O2S8_O2S8`O2S8aO2S8bO2S8c!#5H&Y!s+$b!#5H,XQ1kQ8a!#5H&PQ8W!s+$`Q1v!s/$P!#5H&P!#5H'TQ8VQ8\Q8_!#3%AS!tj$!#5HaO!u~$!#5H$!uk$d!#5H/e!#5H2RQ8UQ8]Q8^!#5HJ!t0$8d!#5HC!uE$8e!#5H~!#5H~!#5H8!vq$f!#33Hf!#5Hmf!#5H%g!#5Hk!u;Jg!#5HSc!#5H:Z!#DA7!}i$hO2S8!s0$j!#Cg&!s9$k!#5t8OQ8iO4S8l!$COX!#5d0m!#5d%m!#5d'n!#3[,m!#5d,o!#5d2mO2S8pQ13Q8o!#5dK!t+2ZO2S8q!#4a%rQ1bQ!sx&q!#4V%sO2S8tO2S8uO2S8vO2S8wO2S8x!#5d3!t%2!vo$y!t%&z!#5d,!u-${!t4$y!t4&|O2S8}O2S8~O2S90O2S91O2S92!#5d&wQ1SQ91!#5d,vQ1kQ90!#5d&nQ8!s+%~Q1v!s/$n!#5d&n!#5d'rQ8tQ8zQ8}!#3EAq!tj$!#5dam!u~$!#5d$mO2S93!#5d-94!#5d2pQ8sQ8{Q8|!#5dJ!t0$93!#5dC!uE$94!#5d~!#5d~!#5d8!vq$5!#3OG95!#5dl95!#5d$96!#5dj!u;K6!#5dR92!#5d:x!#S#E!%pn/2S97O2S98!#Rc'97!#Rc98mQ98O4S99!$a7a!s20K!t[-1S9:O1S9!&<Y,S9<!#6H$9<!#6H&9=!#4?+9<!#6H+9>!#6H19<O2S9?Q13Q9>!#6HJ!t+3ZO2S9@!#5E$9AQ1bQ!sx&@!#5:$9!s?$CO2S9DO2S9EO2S9FO2S9G!#6H2!t%3iO2S9H!t%&I!#6H+!u-%J!t4$H!t4&KO2S9LO2S9MO2S9NO2S9OO2S9P!#6H%9F!s+$O!#6H+9EQ1kQ9N!#6H%9=Q9D!s+$MQ1v!s/$=!#6H%9=!#6H&9AQ9CQ9IQ9L!#4%@9@!tj$!#6H`9<!u~$w!{l$!uk$Q!#6H/R!#6H19?Q9BQ9JQ9K!#6HI!t0%9Q!#6HB!uE%9R!#6H~!#6H~!#6H7!vq%S!#43HS!#6HmS!#6H%T!#6Hk!u;JT!#6HSP!#6H99GeQ8jQ!#DZ99<!#DZ$9U!#SPX!#580V!#58%V!#58'W!#3/,V!#58,X!#582VO2S9YQ13Q9X!#58K!t+2ZO2S9Z!#45%[Q1bQ!sx&Z!#4&%\O2S9]O2S9^O2S9_O2S9`O2S9a!#583!t%2iO2S9!%fv$S9c!#58,!u-$d!t4$!%g+$S9eO2S9fO2S9gO2S9hO2S9!sf$j!#58&`!s+$i!#58,_Q1kQ9h!#58&WQ9^!s+$gQ1v!s/$W!#58&W!#58'[Q9]Q9cQ9!%B@A9Z!tj$!#58aV!u~$!#58$!uk$k!#58/l!#582YQ9\Q9dQ9e!#58J!t0$9k!#58C!uE$9l!#58~!#58~!#588!vq$m!~{Im!#58mm!#58%n!#58k!u;Jn!#58Sj!#58:a!#ab>9V!#ab$9o!#ab[9:!#Ca0p!#5=%p!#5='q!#34,p!#5=,r!#5=2pO2S9sQ13Q9r!#5=K!t+2ZO2S9t!#4:%uQ1bQ!sx&t!#4/%vO2S9wO2S9xO2S9yO2S9zO2S9{!#5=3!t%2iO2S9!&7f%9}!#5=,!u-$~!t4$!&7q%:0O2S:1O2S:2O2S:3O2S:4O2S:5!#5=&zQ1SQ:4!#5=,yQ1kQ:3!#5=&qQ9xQ9qQ:2Q1v!s5$q!#5=&q!#5='uQ9wQ9}Q:1!~vBt!tj$!#5=ap!u~$!#5=$pO2S:6!#5=-:7!#5=2sQ9vQ9~Q:0!#5=J!t0$:6!#5=C!uE$:7!#5=~!#5=~!#5=8!vq$8!#3$G:8!#5=l:8!#5=$:9!#5=j!u;K9!#5=R:5!#5=:{!#5=?p!#5=$::!#5=YEQ3!$of/S:;!#5=$:;!#5=&:<!#34+:;!#5=+:=!#5=1:;O2S:>Q13Q:=!#5=J!t+3ZO2S:!#}5%:@Q1bQ!sx&!#}&%:AO2S:!sD$CO2S:DO2S:EO2S:F!#5=2!t%3iO2S:!%E%$S:H!#5=+!u-%I!t4$G!t4&JO2S:KO2S:LO2S:MO2S:NO2S:O!#5=%:E!s+$N!#5=+:DQ1kQ:M!#5=%:<Q:C!s+$LQ1v!s/$<!#5=%:<!#5=&:@Q:BQ:HQ:!#OxA:?!tj$!#5=`:;!u~$w!za$!uk$P!#5=/Q!#5=1:>Q:AQ:IQ:J!#5=I!t0%:P!#5=B!uE%:Q!#5=~!#5=~!#5=7!vq%R!#3$HR!#5=mR!#5=%S!#5=k!u;JS!#5=SO!#5=9:F!#a0/g01Md!&yb$!&DY'2S:TO2S:U!#`y':T!#`y9:;Q:UO4S:V!#`yX!$_j/:!%oF%:!%oF':!%m=,:!%oF,:!%oF2:WO2S:ZQ13Q:!%oFK!t+3ZO2S:!#}U%:\Q1bQ!sx&!#}J%:]O2S:^O2S:_O2S:`O2S:aO2S:!%oF3!t%3iO2S:!%oF%:!%oF,!u-%e!t4$!%oF%:fO2S:gO2S:hO2S:!sa$jO2S:!%oF&:a!s+$!%oF,:`Q1kQ:!%oF&:XQ:_!s+$hQ1v!s/$!%oF&:!%oF':\Q:^Q:dQ:!%oFA:[!tj$!#5haW!u~$!#5h$!uk$!%oF/:!%oF2:ZQ:]Q:eQ:!%oFJ!t0%:!%oFC!uE%:m!#5h~!#5h~!#5h8!vq$!%m1H:!%oFm:!%oF%:!%oFk!u;K!%oFS:!%oF::b!#5h2OU!#5h4pO2S:q!#5h+p!#5h:WQ:qO4S:r!#DW[8M!#DW0s!#5m%s!#5m't!#3d,s!#5m,u!#5m2sO2S:vQ13Q:u!#5mK!t+2ZO2S:w!#4j%xQ1bQ!sx&w!#4_%yO2S:zO2S:{O2S:|O2S:}O2S:~!#5m3!t%2iO2S;!$F8$S;1!#5m,sO2S;!sP$;!%E0$S;3O2S;4O2S;5O2S;6O2S;7O2S;8!#5m&}Q1SQ;7!#5m,|Q1kQ;6!#5m&tQ:{Q:tQ;5Q1v!s5$t!#5m&t!#5m'xQ:zQ;1Q;4!#3NAw!tj$!#5mas!u~$!#5m$!uk$9!#5m-;:!#5m2vQ:yQ;2Q;3!#5mJ!t0$;9!#5mC!uE$;:!#5m~!#5m~!#5m8!vq$;!#3XG;;!#5ml;;!#5m$;<!#5mj!u;K<!#5mR;8!#5m:~!#~a:HO1O2S;=O2S;>!#5h';=!#5h:sQ;>O4S;?!#~M^!%D+2S;@!#5m$;@!#5m&;A!#3d+;@!#5m+;B!#5m1;@O2S;CQ13Q;B!#5mJ!t+3ZO2S;!'B0$S;EQ1bQ!sx&D!#4_%FO2S;GO2S;HO2S;IO2S;JO2S;K!#5m2!t%3iO2S;!&d?%;!&d?'j!u-&N!t4$!&d?%;OO2S;!s0$QO2S;RO2S;SO2S;T!#5m%;J!s+$S!#5m+;IQ1kQ;R!#5m%;AQ;H!s+$QQ1v!s/$A!#5m%;A!#5m&;EQ;GQ;MQ;P!#3N@;D!tj$!#5m`;@!u~$w!{9$!uk$U!#5m/V!#5m1;CQ;FQ;NQ;O!#5mI!t0%;U!#5mB!uE%;V!#5m~!#5m~!#5m7!vq%W!#3XHW!#5mmW!#5m%X!#5mk!u;JX!#5mST!#5m9;K!#5m0!'N$/;Y!#5e'!s>/!#5m7;@Q;YO4S;ZO3Q2Ag01Q@!sA%O2S;[!y`%;[O1S;\Q2gQ;[Q;Zf0O3Q!s6,?!s61:r!s62V!s62:!s619o!s62U!s629!s618l!s62L!s623!s617e!s62!sV272!s616!sV26J!s615|!s62`!s62F!s614t!s62R!s626!s613c!s62!sv22p!s6+qg01Q`Q2oO1S;]g01RBS;^fgg01SbS;_Q;_Q2dQ1<!';<$5Q2fO1!'<W$!$;s8!&+G-O2!#KQ'UD!'Q^$!yc&2O2O3S;`!sj'PO2S;a!sT+W1!sT1S;bO2S;cO3S;dQ;aQ1YO4Q;]Q2aQ;]f0g01X^S;e!zN$cO2O3i2;1opB012;g01Y@fgQ;`Q;aQ;bQ2qQ1z!{,$!#6&$Tf!$e|$Q1BO2i2<1z!s_$<!#5mPY!}:<1!#Np7!'X0%;aO2g01ZkQ1P!t3EQ!t3=Q!t3'!u,QT!sx=R!#3A73O6O5Q!y:&\MQ;df0O2!w['g01^6fgf0Q;d!#30$g01_aS;f!z7$!#3D%O2S;gQ2pf1fbQ!sA%;gQ3Ff2fa!s6-cf3f`!s6,46f4f_!s6-Rf5f^!s6-tf6f]!s6,5Ff7f\!s6-`f8f[!s6-|f9fZ!s6,6Jf:fY!s6-ef;fX!s6,72f<fW!s6-Lf=fV!s6-ef>fU!s6,83f?fT!s6-Lf@fS!s6-lfAfR!s6,99fBfQ!s6-UfCfP!s6-ofDfO!s6,::fEfN!s6-VfFfM!s6-rfGfL!s6,;?fHfK!s6-ZfIfJg01`B!s8%O2!#>R+!s$Oi2=5PLL24!y9$=i2>!s5$3!s5$>i2?!s5$2!s5$?i2@!s5$!'=F$@i2A!s5$!z%%Ai2B5PLL1!z+%Bi2C!s5$!zA%Ci2D!s5$7!s5$Di2E!s5$!zp%Ei2F!s5$!{,%Fi2G!s5$!td%Gi2H!s5$!td%Hi2I!s5$!td%Ii2J!s5$!td%Ji2K!s5$!td%Ki2L4PLL!tc%Li2M4PLL!tb%Mi2N4PLL!ta%Ni2O4PLL!t`%Oi2P4PLL!t_%Pi2Q4PLL!t^%Qi2R4PLL!t]%Ri2S4PLL!t\%Si2T4PLL!t[%Ti2U4PLL!tZ%Ui2V3PLL!s3$Vi2W4P!w0'Wi2X4P!w/'Xi2Y4P!w-'Yi2Z4P!w,'Zi2[4P!w+'[i2\4P!w''\i2]4P!w&']i2^4P!w%'^i2_4P!w$'_i2`4P!w#'`i2a4P!v~'ai2b4P!v}'bi2c4P!v|'ci2d4P!v{'di2e3P!vz&ei2f3P!vy&fi2g3P!vx&gi2h3P!vw&hi2i3P!vv&ii2j3P!vu&ji2k3P!vt&ki2l3P!vs&li2m3P!vr&mi2n3P!vq&ni2o2P!vp%o!#9I$Q;^f4g01`c!#:#-!#_-&!%]6%4!#:$+eQ2o!#:\'b!#NG$3ei2p2H!tL%pi2q2H!tK%qi2r2H!tJ%ri2s1H!s1$si2t4segspB012to").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma wseg_dataN {RCa1 : RunCtx}  : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x23000) 0x72000 = true.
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
    ltac2:(KReplay.run1z (kr_t_U8MainEntryN ()) [] "#&Wrp%1p%2p%3p%4p%5p%6p%7p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=!u],@!s,%A!s8,BO1!s$b2g01<0p,3tidO1g00JlS1CQ!yt$@AS1DQ18Q!v=$tidO2S1EO2g00M0S1FQ1Eg00O[S1G!vD'!w'&H!s6$!vx$IO2S1JO2!t8$_aS1Kg01dGS1Lg01f0S1Mg01g`g01hYg01jgg01lHS1NO1g01n@Q!s0&o`!s0$O4S1Og005VS1Pp,3memO3S1Qg021@g022iS1Rg00DIS1SQ1DO1!x/L!zy%;!vOAS1TO2S1U!y,O3!s/'5O1S1V!t/AO1S1WO2S1Xg016iS1YQ1Lg024QS1Z!tD$BO1S1[!tO43!t7'3!t@-!sD/:!t'%\!tF=]!s,%^O2S1_Q!tH$Q!tC&3Q!sD'`!tH=!ue2!s5+!ui0S1aO1S1bO1S1c!s9'd!sF/eO2S1fQ!up'6:S1gQ1RQ!x?83Q!sc1hO2S1ig00:9S1jQ!s%7g00:XS1k!sY'lO1S1mO1S1nO1S1o!s<%p!t>$hO1O3S1q!v+'!tW@!wF+cO1S1r!te,!sx%sO2S1tQ1mg027cS1uQ!t?%vO3S1w!w61!vi23Q!su5x!xq@!v~$y!sR'z!s_/{O2S1|!t>7!sa%!sS0}!t47!s+%yO1S1~!sM$20!sZ-21O2S22!t/<!sS13!u=:~!sK,!sO%4O2S25!wO8!sB%6Q1pQ1uQ1oO1S27O3S28!tS:2!t@4a!t7,9!tF1:!to629O1S2!#32,S2<O2S2=!uk=!sS0>!w;4!x\2!|S5!}n$S2?!s,%@!sr,!#8^'!s9,BO2S2C!urC3Q!sb7D!ti:!tr/3Q!tO'S2E!s/'F!sn1GO2S2H!wu9!sB$IQ1pQ!wm%J!ty=3Q2FO1S2K!t&/L!v|4!sE0MO2S2N!#4o3!uG/!s_+EO1S2OO1S2PO1S2Q!u;1R!t^7QO1S2S!sM/TO2S2U!ub9!sB$V!zY'lO1O3S2W!y>=!t#0X!x%73Q!tz%Y!tz1ZO2S2[!vh@YO1S2!#8O,S2]!tN4!sE0^O2S2_!uO9!sB$`Q!#6#%1Q1AO1S2a!uW%b!z;F!w<$c!u;/O1S2d!u/613Q!sO%S2e!sR/fO2S2g!vj=!sS0h!tX:!tj8?!te1!s$1S2iO2S2j!tG%g029JQ1v!t,$4!#8e%!#G:4!#Ff1S2kO3S2l!u3-DQ2aO2S2mg00RIS2nQ1L!vl%oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3g00HXS35g00KGS36Q1DQ36Q1C!s%$0Q1Dg00I6S37f0Q1TO2S38O2!sC$FQ38Q1J!s4&0Q1DQ1WO2S39Q10Q37!sE$WO2!sJ$!s$%Q36g009BS3:!sX%f1O2S3;!sW%f2g00N1S3<f1O1O2!su&=g00;7S3>g00]1S3?g02;3S3@Q1O!#D=$g00FJS3AQ1>!tF$7f4!tz$f3O2O2f2O4g00]QS3BO3pB1000!s+%i201mpB1120i211d!s1$1O2i221zpB0122g02<3S3!v,,Q37!u`$!v%$D!v%,D!v%+!uv,D!uv3S3EQ36Q3:Q3;Q3=Q3>Q3?Q!u@-Q!u;,D!u4,Q!u/3!u&%!t}%S3Fg0!xL$GQ1HQ1IO2S3HQ1F!tu$HO2S3I!we'IO2!s?'JO2S3J!s{/S3K!sN'!s\$Lg00P8S3Mg00PTS3N!t,%f1O3pB0!v]$32Ha!vF$3S3OQ3LQ3M!si'JO2!tz-3S3PQ2ng00RiS3QO1g00SUS3RQ!s3%19oS3SQ36!s@$TSS3T!s3'bWS3Ug00UUS3V!s;'V@S3Wg00V_S3XQ3Xg00W?S3Yg00U1S3ZQ!sQ&Q3WQ!sG$Q!sB$W_S3[!zC%YPS3\!{Q$DO2S3]g00aNS3^g00ZZS3_!wn$]Q!sJ&!x\$`O3S3a!yc$[=S3bO7Q3U!t87Q!tO9Q!tJ$Q3ag00c;S3cg00cbS3d!s<$!t7%!w@$eQ1>O3S3fO4Q!t5]]Q3^!s}'!|W$g!su+!s^@!uq%aQ3gO3!si$!tU'!s$%g00[]!sf,YO2S3hg00\?f0!}x$F0S3i!{>$BO2S3j!{L%g00^1f0f!~d$BO3dg00^]!wG%f1O3O4S3ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q3Ef0i277__arith!s<$7i286__sat0!s6$8i29!s6%1!s6$9!}8/g02<N!}431TO2!}?,1Tf3O2S3lO2S3mg02>9g02>Xg02?5g02?Wg02@9S3nQ!s%$g02@[!#8G13of2Q1TQ2iQ3i!yg'!s1&2iO2!vA$6!t<%Q3<Q3oO1O2Q2iO3dQ3HQ3KQ3OQ!|Q$!|?$Q!|G&Q!|B&Q!|=&!xHB\!t>'S3p!xH0Q3hQ3k!w<%!w0%!w#&10Q2i!#33%qf!vo%7!vu%!vk'qeg02A=Q1NO1Q35!t7$l!uZ$0Q1Tf0O2!#6H&18lS3rf2O1!#6I&<f2O1O2S3s!u\0!#4x%1!#>I+1!#Vg'3t!s,%uO1S3vO2S3wQ!#57'3v!#57+!sj$!sH%x!#4:,000S3y!#4Z%!#5&$3v!#5&+!#4|&z!#4|/!sh0!sF${g00Q8!#[s&<O1S3|O2S3}!#5V&?O2!sc'|!s1'g00QiQ1?!s9$!tb3~!wc$!xN1g00T5S40Q36f1O2S4!xX+g00`jS42!~vZg00XmS43!wn$4O2S44!xy&S45g00b5S46Q3X!yiD`!y^$!#39$`Q44O3S47!#36&8!yn;i2:4__x1!w4$:!yC'Df0!vH&T!}/&!uj$8!wB0:f0f:f!s:$!zJ+9i2;!~A%!s<%;i2<!s6%3!s6$<i2=!s6%!tT%=i2>!s6%!t^%>i2?4cstr!s4$?!#^>$Q3mO2S49g00_<S4:!{<$!z|%!zm3wQ3yQ3zQ3{Q3}Q!x8%!s%%1YQ3Qg02C8g02CdS4;Q36g02DMS4<!sG$mO2Q!s<$Q!s7&lO2!s1'kO2O3O3g02E6O2!y3'O3!y5,19QS4=!t;$!~h%f1Q!s6%!yK%3O2f2!sB'O!xR$!#30%!yQ\Q!yL%3tO2S4>!#3G&!yD'!s}X!yU$44Q4>!#9h%g!s}J45!tGa!#;c$7O2S4?!uQ,13!#3s$2!tT3!#<u\!{z+!sSA47Q3c!#<_/8!s$%!|W;!|O%i2@4__x!#6g$@i2A4__x3!s4$AQ!zJ,!|q$2O2S4@!#Ex$f1f3!#H5%Q!s:%17f4!#IG-!}=%4O2S4A!#6Y$4A!#FN%!#Ef1!#Er0:!s+$@!s+$Af0Q3<f9O1Q1?f:f6f7f8!#o>$O7!}|/!}r%!}h%!}^%!}T%!}L%O2S4BO6!#9Y237!t,%3!#;x&!#9e%!}bR!#<G2!|S/2O2f!#<Y'!|Qc!{R+!z%%!#:v%2S4C!{b;!svG7Q!sf+p!#6|C!yK%!yC%!y2,37f0f!#N4&!s7%Q48f2!vt+!xK3!xE+f:f7O3!x8MQ49Q4BO6O>i2B2Hm!tX$Bi2C2Hd!s2$C!s+$!#<z$1O4Q1CQ3EQ3FO2e!#7B&!#C/$DO2S4!s'$EQ4:!zo$!#AcN!#G|\]!#GqH]!~,2!#BF<!#SH'DO2Q3JO2!#BK6O2S4FO!#TL/!}X$8Q1>g00A;S4GQ1Pg02EbS4HQ1UO1!#q=$2GIS4I!s7&S4!#Tc&FQ4J!#Qn44J!#Tf5!#QkG4J!#QkI!x8$Cg02HoS4KQ1PQ1UQ1WO3!t8Jg02JZ!s]%!#U=-!tBEMQ1OQ!#sM&Q1XO4eQ1KQ1LQ1QQ1_Q34g02LGS4LQ1[Q1^Q!#L-+2N@S4MQ1[g02P4S4Ng00J1S4OQ1^Q1[O2O1!#LJ&!#Hvf1[O2!#O$,^O2S4P!#H~E!u,$!yV,!tYa4P!#3Z/!tF@^Q2i!tF,O5!vv-fQ33Q4LQ1`Q1e!vq+Q4MQ1`Q4NQ4OQ1eQ1`!vbt`!vb0eO2S4Q!uBG`!sS$!vbjQ!vbMe!vb=qQ32!#;C%!#`2&g02PTS4RQ1pQ1pO2S4S!~z2f0Q1hO2S4T!~P,T!#`C13<Q1pO1S4UO2S4V!~c'TQ4U!~c2>g01Q`Q3Rg00;QS4WQ19!#|,'S4XO1S4Yg01RBS4Z!#`+,2PnS4[!}e$iO2Q1pO4g01X^S4\Q4Xg01FCS4]Q1p!#7~&!u%$^O2O2S4_O3S4`!#?X$!#=o$CQ!u^4Q1D!s\&aO2S4b!ub'a!#Qr$4cQ1CQ!uR,a!uR$S4d!sE&!y/$fO2S4gO2S4hQ4`O2S4ig01>MS4j!t?$0Q11!ud$S4kQ4kO2S4lg00MLS4mQ3:!xY$R!vl$0g02RUS4nQ1pQ4k!#U?%!sY%o!s:&4oO<!{Ig!s|%pQ3^Q4!yyD4l!yq+4S4q!vi$hQ4`Q4jQ4h!vB$!vY$!vN%!v{%!t/%r!vY-!s7$s!vY&tO2S4uO2S4vO2S4wg01?8S4xQ4bQ4g!s+$vg01?aS4y!s4$bQ3ip-0Q4bO2O3Q4xQ4cQ4f!s+$uQ4y!s/$c!sK'c!sK+VQ4eQ4rQ4tQ4mQ!#@E+6f0i2D1x!y4$D!s9%Q36g01@GQ10f1f0O2O1i2E1y!sJ$E!sP%S4z!#<_$!#Z1&DO2S4{Q4UQ4kg017cS4|!xF&!s%&<!s%$6f!#@$$D!s10:!sm&3<f0O1!zk&DS4}!x^-S4~O<S50!u74!u2,4zQ4dQ4sg01@eS51!tL-!s%+7!tR;!s1-7!sS'i!v&%AK!v5+An!#Iq$0O2O4!tw&0i2F1n!s1$FS52!xU$a!zv'aO2!v4%Q4~OBQ1JQ1J!vS'JO2S53O<O6O6O6!#B]~!#B]-!#et1hO2S54O3S55!{h+!t'V55!#C5/!#OU^!}@'S56!#I6F55Q4p!#eD7!~%=w!#DP74!#8q/3>Q4YQ!#72,!#6_%!#8]$pO4Q4_O3!#6V&!s_%h!s_>f0O2S57!sa$S58!sd2!sX'g01`c!$;d$p,3inpp,5rdraw!$8a%4S59Q4^!sl&:Q4Y!t>%f0!sw$i2G1o!s|$GS5;!t#'_Q5;Q3i!s2%O2Q5:g02S7!t5=Q1OO5O6!u;0!tC&g02TjS5<!sc2mbase!sk1p,4regs!se%p,2MEQ1O!sm%!vN0!#Q?&4UO2Q4OQ1?g02V`O2S5=!#:W&S5>Q4j!#6F%1h!#9y$5?!sU+W]S5@Q5@Q4kQ11Q1@O1S5AO2Q5AO2S5BO2S5C!#NY'1h!#7/$5DQ!s<$!#3Y?5?Q5DQ!#3T^52Q1h!uc$!~V%h!~r15CQ5C!sB&5CO2S5EO<!#T#D!#S|31!#Sc_!#Zc%!#cQ'5F!#SKN54!};'g00XJ!sw$4g02X:S5G!sG$!s+$4p!#3}%!w]%HO3Q5HO3O3S5I!#T%I!v`$0Q17!|^%JQ10Q5DQ4Of1Q!xV%K!#cz2Q1?!#Y%%2S5L!~W-!#Sr;O4!s}$?Q5=!#S>+4^O2Q4:!x7$!#7Q~!#7Q'54!#S0G54!#S0Th!#]#$1h!#Ez%!#5f72O6O<O6Q4ag02X]S5M!$=7$6Q4EQ4FO!#5A5g02Y>S5NQ4!t3'!#6#&e!#5n55NQ4GQ1PQ4HQ1iO1O2S5OQ4I!s3$S5P!sf14`eO4!#Wx$4SQ4iO2e!tW+1!#FV7!w}$5OO2Q5PO2S5Q!#I?'5Q!#I?'!#FX'5Q!#I+3!#Gb$e!t,,!#Sv%iQ4UO3!sE,!#Rx1q!#Rx0wQ31Q35Q4WQ1>O1S5R!#6d%5R!sz$RQ1m!#KJ$5!t3/tQ3<Q1mO1S5TO3S5U!v`6!#J8%tO2Q1mO4S5VQ4\Q4XQ4]Q1mf0!u>$3O2O2i2H1b!|Q$H!#Lx1Q5!#Lh6sO2S5W!vO,W!#Lh15TO2S5X!vZ'W!s7$!#L`0Q4YQ!t_1!$LF&O2S5YO3S5Z!#Kb05!#Kb7!tY$[O2S5\!t\'[!#At%]!u6$!tT+[!te&^!sE&_O2S5`O2S5aO2S5bQ5ZO2S5cQ4j!t:$!#K]$:O1S5d!#8a%eQ!#KX3Q4nQ1mQ5d!#7K&dO2S5f!#KSq!s|%g!#KSH5e!#KS+!vW$bQ5Z!uL$b!v0$!vG$!v<%!wu&!t+$h!vG-!s7$!#z>%5jO2S5!uv$lO2S5mQ4xQ5\Q5a!s+$lQ4y!s/$\!#Jy%5\!#Jy&5]Q5`!s+$k!sK$]Q5]!sK']!sK+XQ5_Q5hQ5j!#<Z@!#Jr$4{Q5TQ5dQ!#JbM4}!wi&5fO<S5nO<!#=lA^Q5i!#=lb5[Q5[!y''[O2!u,&5n!#I`'!#IU~!#IUGsO2O3S5o!#IR_o!#IRj5!$/mN5oQ5g!#IOP5m!#IO]!#5D$mO4Q5Y!#IO2s!s_957!sW74YQ5Y!#Hh-!sE+G!#HT%5YO2!tP61s!tP&g02Za!#H0Df2!#H27O:O6!zZ$MQ1s!#=F@Q!#=A%s!uq/!#=ACt!#=A$pQ4I!s3$S5q!sf15Z!#=A'5SQ5c!#=A15!#=A:pO2Q5qO2S5r!#9p+r!#9p'!#87+r!#9e3!#9A$e!t,,5U!s:'g00l^S5sQ1PQ1nO2S5tg02\WS5uO6!#=S3w!#=S0|Q30Q4LQ1xQ1{!#eU0x!#eU&{Q1x!#eUsx!#eU/{O2S5vO!#d5Ex!sS$f!#eUg5v!#eUL{!#eU;22Q2~!vb$}Q21!vb1}!vb&21Q1}!vbt}!vb/2!zs$w!uBG}!sS$!vbjw!vbL21!vb=5Q2}Q4LQ23Q24!vb023!vb'4Q23!vbs23!vb04O2S5x!uBG3!sS$!vbjx!vbM4!vb=8Q2|Q35Q5Rg01GKS5y!#6N&O1!#H[&!#HP,26Q4UO3S5z!#HH;26!#Kj%S5{!#Fg,p!#HH$S5|!#HK$!#HF8!#n06!w#%}!#5T+}!#Ko5}!#mu5Q4YQ!tR1Q!uU/!t]%~O3S60O!#l~D!tU$61O2S6!tX'61!#DZ$63!t[061!#Z'$64!sE&5O2S66O2S67O2S68Q60O2S69Q!#jR$!s7$Q4jQ68Q1CQ!t,%!sz&r!sz-kO2S6:!sz&;O2S6<O2S6=O2S6>Q4xQ62Q67!s+$=Q4y!s/$2!#EP%62!#EP&63Q66!s+$<!sK$3Q63!sK'3!#j=,65Q4rQ6;Q!#h/B64Q6:!#Dfb61Q61!#Df%61!#gH6!#Df~!#Df@5xO3S6?!#Cr^6?!#D^G!#f]H6?!#f]S6>!#D4^}!~0&Q5~!#D4124!s_,58!sF-S6@!#fB-Q59!ss&!|U%A!#3$$6B!#DB/!sd'GS6C!#Dd&~Q6C!#DQ&~O2S6DQ6Bg02^L!#f&P!tA&Q!#e}\!sh$!un,!#eU-24!~P&EQ!#e&,24!}j&F!#e&E6EQ6F!|Tc24!wX$!$O/$4!#e&6!#dwz!#dJQx!{$+!#clO!#cb$6FQ!#cX2Q!#cKN6E!#cK/6A!#cK$24!#cK~!#cK-x!#OYG5x!#cKS!xb$1FQ24!#cKF61Q5MQ24!#L~G!t%%!~c'!#L~B26O1O2S6GQ4I!s3$S6H!sf160!#cA-69!#cAI6GO2Q6HO2S6I!#>P'6I!#>P46I!#>P3!#=}$!#cA,5z!s:+!#Ly%oO2S6Jg02`AS6K!#Ly428!#Ly/2=Q2{Q4LQ2:Q2<!#EY0:!#EY&<Q2:!#EYs:!#EY/<O2S6L!#D9F:!sS$!#EYh6L!#EYL<!#EY<CQ2z!vb$>Q2B!vb1>!vb'BQ2>!vbt>!vb0BO2S6M!uBG>!sS$!vbjM!vbMB!vb=HQ2y!vb$DQ2G!vb1D!vb'GQ2D!vbtD!vb0GO2S6N!uBGD!sS$!vbjN!vbMG!vb=JQ2x!#Ly$Q!#LtBI!#Lt$6O!#Lt<I!#Lt&6PQ!#LbU!vh$!#qS+6!#qS56Q!#Lb96PQ!#LE$R!#LEF!t8$SO2S6T!t;'S!#K&%U!t>1S!#@s%V!sE&WO2S6XO2S6YO2S6ZQ6RO2S6[!#LE&ZQ6RQ4jQ6ZQ1CQ!t,%!sz&r!sz-kO2S6\!sz&]O2S6^O2S6_O2S6`Q4xQ6TQ6Y!s+$_Q4y!s/$T!#Kx&T!#LE'UQ6X!s+$^!sK$UQ6U!sK'U!#LE-WQ4rQ6]!#LEDVQ6\!#LEcSQ6S!#LE&S!#LE~!#LET6NO3S6a!#LE_a!#LEna!#LET`!#LE]!|m%!#LE8GQ!#L-;!|>$b!~:&cQ!#Kp16DQ6cg02b6!#KeQb!#Kecb!#Ke,G!#Ke0G!}p&d!#Ke/G!}2&e!#KeFdQ6e!#KecGQ!#l^$!#8z%!#Ke~!#Ke^6N!#Ke_e!#Kead!#Ke0b!#Ke%G!#3#~!#3#,!#=W,!#<dB!#KeRG!#Ke%G!#KeGSQ5MQ2G!#KeHG!#KeOI!#Ke$fQ4I!s3$S6g!#Ke1R!#Ke/[!#KeJfO2Q6gO2S6h!#=S+h!#=S5h!#Ke4R!#Ke16O!s:+6JQ!#KU7J!#KU0NQ2wQ4LQ2LQ2M!#D50L!#D5&MQ2L!#D5sL!#D5/MO2S6i!#BmFL!sS$!#D5ii!#D5LM!#D5<UQ2v!vb$RQ2T!vb1R!vb'TQ2R!vbtR!vb0TO2S6j!uBGR!sS$!vbjj!vbMT!vb=WQ2u!#ml'bPS6k!#Gl6V!#Gl%l!#Gl<V!#Gl'm!#GlV!vc$n!}?,n!}?6n!#Gl:m!#mP/6kO2O2S6oO3S6p!#H#F!tK$qO2S6r!tN'q!#Fd%s!tQ1q!#=5%t!sE&uO2S6vO2S6wO2S6xQ6pO2S6y!#H#&xQ6pQ4jQ6xQ1CQ!t,%!sz&r!sz-kO2S6z!sz&{O2S6|O2S6}O2S6~Q4xQ6rQ6w!s+$}Q4y!s/$r!#GZ&r!#H#'sQ6v!s+$|!sK$sQ6s!sK's!#H#-uQ4rQ6{!#H#DtQ6z!#H#cqQ6q!#H#&q!#H#~!#H#UjO3S70!#H#^70!#H#m70!#H#T~!#H#^n!#<:&6o!#H#2T!s_,58!sF2!#H;5TO2S71!~a%72Q!#mC,!sa+GS73!sd&6oQ73!#mC%6oO2Q72g02clQ1O!#?'$!ty-!s|&!#H?]!sh$!uN,!#H?/!$h|$S74!#H?/T!}J%75!#H?E74Q75!#H?cT!w8$!#H?$T!#H?~!#H?aj!#H?^75!#H?`74!#H?/71!#H?%T!#H?~!#H?-j!#H?Hj!#H?TT!#H?%T!#H?GqQ5MQ2T!#H?HT!~C/!#H?CVO1O2S76Q4I!s3$S77!sf16p!#H?/y!#H?I76O2Q77O2S7!%Tw+78!#=~478!#H?4p!#H?2l!s:+!#l~%lO2g02ej!#HI5W!#HI0[Q2tQ4LQ2XQ2Z!#De0X!#De&ZQ2X!#DesX!#De/ZO2S79!#CEFX!sS$!#Deh79!#DeLZ!#De<_Q2s!vb$]Q2^!vb1]!vb'^Q2]!vbt]!vb0^O2S7:!uBG]!sS$!vbj:!vbM!%$j<2bQ2r!#GBG!u\$;!|B,;!|B6;!#GB9!#Hx5`!~,'!#G[-!#=\%a!sc%S7<O3S7=!#GcF!tl$>O2S7?!to'>!#FH$7@!tr1>!#<Y%!%=_$S7BO2S7CO2S7DO2S7EQ7=O2S7F!#Gc%!s7$Q4jQ7EQ1CQ!t,%!sz&r!sz-kO2S7!#WN$S7HO2S7IO2S7!s5$KQ4xQ7?Q7D!s+$JQ4y!s/$?!#G>%7?!#G>&7@Q7!t,$7I!sK$@Q7@!sK'@!#Gc,7BQ4rQ7H!#GcC7AQ7G!#>Ub7>Q7>!#>U%7>!#Gc~!#GcT7:O3S7L!#Gc_L!#GcnL!#GcS7K!#Gc]!}I%pO4Q7<!#Gc2^!s_,58!sF2!#Gc5!|R$M!#Gc%N!#Gc-!sa+GS7O!sd&7<Q7O!#Gc%7<O2Q7Ng02g_!#i><p,3HvaQ1O!y>$!#H'/M!#H'cM!#H',^!#H'0^!~P&P!#H'/^!}j&Q!#H'FPQ7Q!#H'c^!wX$!#H'$^!#H'~!#H'`7:!#H'_Q!#H'aP!#H'0M!#H'%^!#3_~!#3_,!#=_,!#<lB!#H'R^!#H'%^!#H'F7>Q5MQ2^!#H'H^!~c/!#H'C`!#H'$RQ4I!s3$S7S!sf17=!#H'-7F!#H'JRO2Q7SO2S7!%<_+7T!#>g5!%<L4!#=}$!$rF32`Q4UO3!sE,!#G|1b!#G|0gQ2qQ4LQ2dQ2f!#D@0d!#D@&fQ2d!#D@sd!#D@/fO2S7U!#BxFd!sS$!#D@iU!#D@Lf!#D@<jQ2p!vb$hQ2i!vb1h!vb'iQ2h!vbth!vb&!u7Hh!u70!tNbp!tFMi!vW=lQ2o!#i<$!$yS/10!&%^+8!%3L&7V!#:$$7VQ2kO!#ht,!%,Ju!#5bYc!%,a+!sSA4!%%4$!%wn$eQ19Q3uO1O3!#5r+!%ax_!y3$!v`&!y8%!tfN!}I+k!%cV'!%-_ICQ1F!%k['Ff0Q3xO2!#5+%!x@+!%[x$0f1!x4+!%-t0Ep,4HtidO!%kv/!s+$!#;H5!yD3E!y:%1E!t+&S7WeQ!s&'5tQ!$j[62l!#5h0mQ!&/|%Q4LQ1DQ2a!$f|0!$=E'aQ1!$=En]!wB-aO2S7X!|lF!&2/%!#5eiX!~4Ma!~42g01`B!va%O2!#LG$!s$Kg02iV!wY/g02kDO4ei2I2H!%}Q$Ii2J3HHI!s3$Ji2K3HLO!s3$Ko").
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
