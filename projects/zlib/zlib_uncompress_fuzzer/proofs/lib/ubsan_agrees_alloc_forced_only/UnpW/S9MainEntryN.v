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
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk FileSim ArgvEnv MuslStrlen SymExec SymExec2 SymExec2Sound SymRun SymDrive MemSplit RefLayout StartupTac DrawDefs. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9StartupDefs S9Startup S9StartupFacts S9MainEntry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import SymDriveX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9MainEntryN () := KReplay.lz_vm "#$BZC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW;S9MainEntry@regs_ok_by_indexC:!tBx<!tB-N:!s1,2EN!t@~!t@78sr_mainNI!wB+4Init9Datatypes3nat00C!sE15Peano2ltK!s]@2!sEA1!tC25Logic2eq00I!yK@2bv00C8!vHs8PropExec4getr!ui,5Lists7ListDef3nth!zJ~!zJ'8all_regsK!v%D1!~N@1K!w+74True01!u?u8SymExec23SX26edenotI!t4~SX24expr00K!t4~!t4+!vl92eq01!#5?@7Z_to_bv!yQz9S9Startup5me_raC!tu78eq_ind_r!#93;3ad!#7,>Z03!sa=subI!#7h>0!~M83and!sA/!tB60!vxA5bv_eqC4!tf&9micromega;ZifyClasses7rew_iff!#;}=t!siB5mkrel!sg<6of_nat!sF34Znat5Nat2Z6inj_lt!sh<>pow_pos_nonneg!w0=powI!~3=0!s_<:pow!t''!ub59SatDivModCZ_mod!sP&!t\C6modulo!#89;4list01I!t?5:ZM!w-,!s{$!{v$!y?4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op2!t^G3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!#8Yt=!#:O&Sound4SX2S7u_small!{^F8!xHI!w}=6option!y\8!t;35!t;I5!y]E7!#<A~!#<A'sp!#C{~!#C{%3sp!#K:~!#K:68spxN_val!vd~!vd,gp!t5~!t5,tp!#FW~SX22e!#CO~!#CO+s0!t5~!t5,a1!uD~!uD-2!t5~!t5%8me_szero!#G#77and_!#=,4!#I;%or!#Ez95False!#8j3!s],!#8d+!#P:$4List2In!#AKA2!sw<2!#EbDapp!#EB=8inj_succ!sJ>9i!#EA&!#B/?3!sD@1!#8:E3!#TZ}9u64_rang!#^4,!#T_06Forall02!#Q=~SX26kentry00!#=n~!#=n'9!t<%_okC4ELinuxProcessSemantics?!s<23Run<run_segments!#9`t5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!y=t6RunCtx6rc_inp!#<I~!#<I57RC_a1_1!uM|5rc_sp!t,~c_mbK!|D~!|D-7!t6~3SX25saddr01!uE~!uE/4!t6~!t6/1!#^4~!#^4'2!uD~!uD/6!#4zJ>Riscv!sE+8store_ok!#<?73and0!}<v7StoreOk?!tL'_window!#?a13Nat;of_num_uin!#jR26!#^/$4uin!#>P4;Hexadecimal!sH%9!sHD4!sHD!t4E1!#6%~!#6%5:wseg_dataNK!#Sg?!#[o/2!#PRC5Psatz06!sOK2!tLN!#j[~!{{$a_base!t4~3SX25a_off!#@A~!#@A'4flat!t8~!t8,6estart!#SQ~!#SQ6kimg_okN!#LTy>!#LT'Facts<D_main_missb!#eu<to_nat!#LF2!#wg%e!#eC=!#Zl&!#vh~3rdn!|U~!|U%denot!#]KC1!#9rY@word_to_le_bytes!#NyA;!#nH%_rev!#mCCe!yaz=!ya+Defs6!y`%!zu~!zu-;!zu&self!#Ue~!t@$C!t9$!#M@$rdn_data!xVK5State>stack_max_size!#bmD5!#qn<mu!#sE<7add_0_l!|{~6v_addi!xU~!xU->!w@-tid!#71~!#7154keN5!vivDrawDefs8canary_w!vk~!vk-=!|B&!tD%!vj~!vj;6!yK~!yK/!u^&guard_w!u_~!u_76auxvp!$6A~!$6A6!xJ'!tK~!tK=4keN3!xJ~!xJ-?!u^&page!#6H$!#`=@1!#DX~!#DX'7know_ok!uzz!$78/kn_image".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Abbreviation RSEGS := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.loaded_segments.
Abbreviation RPH := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.phdrs.
(* a worker port727 (): the entry pc as the launch block sees it. *)
Local Notation ENT := (Z_to_bv 64 (Z.of_N SrcO_zlib_zlib_uncompress_fuzzer_repro.M.init_pc)) (only parsing).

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
    [ELit 0; ELit 0x18c50; spx (-48); ELit 0x10800; ELit 0x72fb0; EVar 13; EVar 14; EVar 15;
     spx 8; EVar 17; EVar 18; spx 8; EVar 20; EVar 21; EVar 22; EVar 23;
     EVar 24; EVar 25; ELit 0x148cc; EVar 27; ELit 0; ELit 0; ELit 0; ELit 0;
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
    ltac2:(KReplay.run1z (kr_t_S9MainEntryN ()) [] "#%SQp%1p%2p%3p%4p%5p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s${S16g002YS17g003CS18!u97!tW&9O1S1:O1S1;O1S1<O1S1=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=O1!s$uS1@O2g003ag005US1Ag007GS1Bp,4regsg009?S1Cg009^S1Df0g00:6S1EQ!s%~Eg00:US1F!tr%GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO2S1fQ1CQ1fg00;4S1gg00;NS1hQ1>O1S1ig00<1S1j!vl,=QS1kQ1hQ18!|0$!zR,lO1S1mO1S1nf1g00=mS1og00?YS1pQ1mg00@<S1qg00@ZS1rO3S1sO4!x-$A6S1tQ1AQ1kg00B\S1uf1Q1Bg00DBS1vQ1qO1O4O2O3i202HipB1120f1Q1DQ1FQ1e!sm$EhS1wQ!u,$FBS1xQ1>Q1qO2O2Q1gQ1iQ!u@+Q1sO2Q!tB&!t,&2S1yO3e!sQ5kQ1n!t4$oQ!u$%!s_'kQ1u!s?$BQ!tr0epB0120!vz$C!tq$Ef0O1!tu$!t,;Ef1O1!t1;!sC&!t52!u{&0!t0%Q1F!t1&g00Fh!~g%p,3inpp,5mbasep,5rdrawp,3tid!tO&p,3memp,2MEO8!tl5pQ1mQ11!xU$Q1rO3!vV0!#3Z13!s+-!s8+!s52!yE&zO1S1{O1S1|!~@?!vm$!vR<!uj&!vS:!sD&!wcE!wf&O1S1}!wkA!wQ&O1S1~!tF;~!woAG!t0$S20g00HOS21!t8$xQ1>g00HmS22Q1?g00IJ!vP$|O1S23O1S24O2S25O2S26!sY$!wp<!}J+27!wx&S28f0O3i211b!uu$1Q!tF1IhS29!#8t%!t<%:O2S2;O2S2<!t<+f0Q26O3!sh%g00JES2=Q1h!{C%hf1O!s<$cS2>!sW$hf2O1f1f0O3Q1gg00K>S2?Q17f3f!}K$7f3f!xQ$S2@pB1000Q1gQ!sI%2f1!sI%2f0O2!sh$Q1hf3O1!sA$3!sV%S2AQ2@!sB&4O1!t$$!sB&g00K\f2!tO%f0n20010!s#$12!s-%0i222b2!uG$2i232b1!s2$3i241n!s1$4Q!uY3Q2A!x?$2!s+$!xK%4f0Q1>Q2<Q26Q21Q2?Q2;!u?$gQ2?f0Q17!sF$6O2S2BO3i251z!t-$5!sU'5!sU+Q2;f0!w,&5g00L@S2CQ!yG$LgS2DQ27!xV$<O1S2EO2S2Fg00MCS2GQ1C!sm$Dg00MhS2HQ2Dg00NHS2IQ1G!s`$w!t1$7O2Q1eQ2E!s7'!so$JO<f1O4S2KQ!s{$NjS2L!t>'!}v%lO1S2M!yv%NO2S2OQ2DQ1q!sy$S2PQ10!s4$NO2!s?%g00ORS2QQ27!s<$S2RO2!wh%!x2'S!s['!si$Tg00OoS2Ug00PKS2V!s`%!xc%!w|%62Ha!v>$6S2WQ2TQ2U!si'!t'/!sF$Xg00Po!#A9&;O1S2YO2S2Z!sX&1?O2!sc'Y!s1'g00Q`Q1?!s9$!t}3[Q2?g00R@S2\g00R`S2]!{a$SLS2^Q!s3'lQ2?f1O2S2_g00TJS2`Q2?!sB$ThS2ag00ULS2b!s;'V7S2cg00VVS2dQ2dg00W6S2eg00WVS2f!tD%XA!s-&dS2!|:%!~w$hg00YGS2i!x;$:!|c%jg00Yjg00ZQS2k!s@$hQ!sI&4!sI%lO4g00[4S2mO7g00[TQ!t`&Q2eO2S2ng00\6f0f2Q1wg00\hS2og00]HS2p!#6%$!s6%hf0!~4$2pO3dg00^T!tl$qf1O3O4S2qi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!}H%:!|+-9f0!uX$Q22f0!u?&!x[$:f0Q1?O1i2;7__arith!sq$;i2<6__sat1!s6$<i2=!s6%2!s6$=i2>!s6%3!s6$>i2?3Hi0!s3$?Q2Bg00_3S2r!}\$KQ2FQ!{|,=O1S2sO2S2tQ!{d,s!{d'Q!{_&!sH$u!y`3v!zz&!{J&s!{J,!{D'w!{D1u!{D3xQ2OQ2SQ2WQ2XQ2ZQ!z\$Q2\!zE$Q!zM&Q2_Q!z<,``S2y!xU,cQ!z,$Q2eQ2a!s=9f!yR%g00aDS2z!yZ&1@O2O4Q2mO7S2{g00akS2|Q2dO1Q!t/X!s|%6O2Q2zQ2h!t&+}Q!s}&g00bMS2~!t&\qO2S30!t,$l!t,&!s^Blg00c1S31g00cX!sq,!#6@$>O3S3!u{'O7O8O8Q2nQ2q!{K%!{?%!{6%!{--0f0!v[$S33!xG$6f1O2S34Q2>!xW'2f2!{A$S35!ya%35!xl$!yX1!{]-!#OS$!#Sa$O3S36!{a%!{W%!{M%!{C'@!{S%4!s6$@i2A!s6%5!s6$A!{\%O2O6!#:T&<O2Q2rQ2;!{c'tQ2vQ2wQ!z<U!y-<{Q!yPC!xs+Q!xnW!xc&j!xcIjQ31Q!xFT33Q!x209f2Q2:O2S37!x2&7!x2<Q!ww=!wm%!wc3O4i2B2H!#5$$BQ28g00d;!#ImXO6!#FA$g00ebS38Q24O1O2g00gIS39!s5%6!#G<:G!#G0:G!#HKH}O1S3:!#HGB~O1S3;!t9:3;!#HC@H!#M/&iA!#M/s!#LB&!#M4C!s%83Q1;O!#LoZH!w@;H!w@H3:O1S3<!w@B3;O1S3=!w@;=!w@AI!w@'j!#QIt9!#QIH3!s/-3!s81!sJ%!#`fH!wO?I!wO;I!wOI<O1S3>!wOC=O1S3?!wO;?!wOAJ!t+&!#Xo%lOS3@!sd$R!#Xo8!tD%J!uO;J!uOI>O1S3A!uOC?O1S3B!uO;B!uOAK!uO-Q!uJ&S!uJ?K!uJ;K!uJIAO1S3C!uJCBO1S3D!uJ;D!uJAL!uJ6T!uJ?L!uJ;L!uJICO1S3E!uJCDO1S3!#^G:3F!uJAM!t+%!#Vw,Q22!#NU&:O1S3GO2O2S3HQ1!#X,:3G!#Wx&3I!#S&'!#Ws&!s_-f0Q3H!sE'S3J!vh'HO2S3KQ3Ig00n1!#;s`Q38Q3GO1O2S3LQ39!s3$S3M!#;o<M!wk;M!wkIEO1S3N!wkCFO1S3O!wk;O!wkAN!z76V!z7?N!uJ;N!uJINO1S3P!uJCOO1S3Q!uJ;Q!uJAO!uJ6W!uJ?!v[;1O!uJIPO1S3R!uJCQO1S3S!uJ;S!uJAP!|[/!|@?11Q2M!#;n'S3T!|E73JQ3KQ3Tg00oX!{|\3LQ!{d?P!vt;P!vtIRO1S3U!vtCSO1S3V!vt;V!vtAQ!y@6Y!y@?!zQ;1Q!uJIUO1S3W!uJCVO1S3X!uJ;X!uJAR!uJ6Z!uJ?R!uJ;R!uJIWO1S3Y!uJCXO1S3Z!uJ;Z!uJAS!uJ6[!uJ?!|u;1S!uJIYO1S3[!uJCZO1S3\!uJ;\!uJAT!uJ6\!uJ?T!uJ;T!uJI[O1S3]!uJC\O1S3^!uJ;^!uJAU!uJ6]!uJ?U!uJ;U!uJI]O1S3_!uJC^O1S3`!uJ;`!uJAV!uJ6^!uJ?!#4;:1V!uJI_O1S3a!uJC`O1S3b!uJ;b!uJA!#40$g011?!#Ncs!#N#$9!#M[$!#Nm=!#xx-!#y+4!s/%lO1S3cO1S3d!#Ni[W!wU;W!wUIaO1S3e!wUCbO1S3f!wU;f!wUAX!yy6`!yy?!#8j:1X!uJIeO1S3g!uJCfO1S3h!uJ;h!uJAY!yy'2fS3i!y|W!yj,3d!y`&S3jg014PS3k!#k4%17Q1>!sh%O2S3lO2S3mQ2DQ3lQ2RO2S3ng014mS3o!u`$nQ3jQ3jO3S3pQ!s:+!#Z{-3c!zw+S3q!sR$!sO32N!sE&r!sE8!sn%!#v2$!sO&s!sO<|!sJ+t!ss>1{!ss-u!sO<!|J%zO1S3v!sW-w!t$>!sO0x!sO$g015GS3yO2!s$/S3zO2Q3mQ!vp$5dS3{Q3pQ3z!zv$nQ3jO2O3i2C2H!#o3$Ci2D1H!s1$Dp,4HtidO5g016>S3|!sX%g016US3}!w^'!s/%q!s/'r!s/'s!s/'t!s/'u!s/'w!s/'xQ2\Q1nO1O3!s$1S3~O3eO:!{P43jO2Q!$1z?Y!|v;Y!|vIgO1S40!|vChO1S4!$-U:4!$1~AZ!t+%!|qZ3qQ3k!xC%Q!|00qO3S42!s:-q!s:&!y]-3r!s:$!s7-s!s73t!s73u!s73w!s73x!s7&!z=0S44O2S45!z@-75S46Q42Q45Q3{Q43Q44!zI'qO2O3!#Le%C!z@2Q!z;&qQ!y-<q!y-C!#FF:1Z!y-H40O1S47!y-B41O1S48!y-;8!y-A[!y-ar!y-:rO3S49!y-1!s:$:!y-1!s:$;!y11r!y13r!y13r!y13r!y13r!y12S4<O2S4=O2S4>!y4'Q46Q49Q4>!s/$:Q4=!y8$;Q4<!y8'r!y8%!y:Br!y:=r!y:C[!y:;[!y:I7O1S4?!y:C8O1S4@!y:;@!y:A\!y:as!y::sO3S4A!y:1!s:$B!y:1!s:$C!y:1!s:$D!y=1s!y=3s!y=3s!y=3s!y=0S4EO2S4FO2S4GO2S4H!y@0AQ4H!s/$BQ4G!s/$CQ4F!yI$DQ4E!yI's!yI'!yKBs!yK=s!yKC!#P[:1\!yKI?O1S4I!yKC@O1S4!#lX:4J!yKA]!yKat!yK:tO3S4K!yK1!s:$L!yK1!s:$M!yK1!s:$N!yK1!s:$O!yN1t!yN3t!yN3t!yN-S4PO2S4QO2S4RO2S4SO2S4T!yQ0KQ4T!s/$LQ4S!s/$MQ4R!s/$NQ4Q!yZ$OQ4P!yZ't!yZ,!y\Bt!y\=t!y\C]!y\;]!y\IIO1S4!#_`B4JO1S4!#RK:4!#_`A^!y\au!y\:uO3S4W!y\1!s:$X!y\1!s:$Y!y\1!s:$Z!y\1!s:$[!y\1!s:$\!y_1u!y_3u!y_+S4]O2S4^O2S4_O2S4`O2S4aO2S4b!yb0WQ4b!s/$XQ4a!s/$YQ4`!s/$ZQ4_!s/$[Q4^!yk$\Q4]!yk'u!yk/!ymBu!ym=u!ymC!#[\:1^!ymIUO1S4c!ymCVO1S4d!ym;d!ymA_!ymaw!ym:wO3S4e!ym1!s:$f!ym1!s:$g!ym1!s:$h!ym1!s:$i!ym1!s:$j!ym1!s:$k!yp1w!yp&S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!ys0eQ4r!s/$fQ4q!s/$gQ4p!s/$hQ4o!s/$iQ4!sS%jQ4m!y|$kQ4l!y|'w!y|1!y~Bw!y~=w!y~C_!y~;_!y~IcO1S4s!y~CdO1S4t!y~;t!y~A`!y~ax!y~:xO3S4u!y~1!s:$v!y~1!s:$w!y~1!s:$x!y~1!s:$y!y~1!s:$z!y~1!s:${!y~1!s:$|!z%&}O2S4~O2S50O2S51O2S52O2S53O2S54!z%0uQ54!s/$vQ53!s/$wQ52!s/$xQ51!s/$yQ50!s/$zQ4~!s/${Q4}!z2$|Q3y!z2'x!z23!z4Bx!z4=x!z4C!#gF:1`!z4IsO1S55!z4CtO1S56!t9:56!z4A!#g;&!#a^-!$gn-e!#d?&S57O!#au=a!ua;a!uaH55O1S58!uaB56O1S59!ua;9!uaAb!ua857O1S5:!uR?!#j1:1b!uRI8O1S5;!uRC9O1S5<!uR;<!uRAc!uR9:O1S5=!uR?c!uR;c!uRI;O1S5!$9+B5<O1S5!$9+:5!$9+Ad!uR9=O1!uO?!#>,:1d!uO@!uL%>O!$jH%2!s9+?O1S5@!s<&DQ22!s%~22Q2H!$k6$!$il$O2!s0~!s0~!s0~!s0I2EO2S5AQ!$bu,Q2H!x/$IQ5@Q2?!$Z`$!sX+i2E1x!x~$ES5BQ!s%~B!xR&O1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1g017OS5b!~S&2?!vb$E!vb$HQ5Bg0184S5cQ5?Q5aQ!sO=Q5cQ5<Q5`!sJC9Q5_!sJC6Q5^!sJB4tQ5]!sJCdQ5\!sJCVQ5[!sJCJQ5Z!sJC@Q5Y!sJC8Q5X!sJC1Q5W!sJB3hQ5V!sJCfQ5U!sJCbQ5T!sJC`Q5S!sJC^Q5R!sJC\Q5Q!sJCZQ5P!sJCXQ5O!sJCVQ5N!sJCSQ5M!sJCQQ5L!sJCOQ5K!sJCFQ5J!sJCDQ5I!sJCBQ5H!sJC?Q5G!sJC=Q5F!sJC;Q5E!sJB1~Q5D!sJC!%#>$5C!sNAf1!#;X'!$s1$!#69$2O<!s$a!$t-%2JO<f0O4Q5Ag018Xf2O1!$_$&Hf2!#9A$!$bD2p-0!tY$!$bG0g019=S5dQ2?Q!s+%2_f!s<$[S5eQ2?O1O4f1Q!s2+!$buC!$b1E!$q;$9O2S5f!$b<'!$i|^k!s+~!s+~!s+'5f!$k3&!#=n&S5gO3Q!s'~!s'c31!$lC&E!$o8'!$n1+1:9!wu7f3O6!$g>Di2F4__p!$tt$F!zu&!{D$f0!#FL~!#FL'f!#FG~!#FG~!#FG~!#FGTf3!$kz4!s+$Ff0!#N;<!s%~Ef7O1!s$aS5!$7t:5!$7t4Q2Hf7O1f4f5O4!$ni:i2G4cstr!s4$G!$nk$!#OG$i2H1i!s1$Hf0O1n0112401020111124!sA$4!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA~!sA/f0O!#9_$!$<`$H!}_&C!s+$Do").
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
    rdn segs (D_main sp0 inp rdraw tid) (Z_to_bv 64 0x93240) 8
    = Some (word_to_le_bytes 8 auxvpN).
  Proof.
    intros segs. pose proof (u64_range tid). pose proof (u64_range (in_hwcap inp)). pose proof Hlo. pose proof Hhi.
    unfold auxvpN, D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma wseg_dataN {RCa1 : RunCtx}  : wseg_ok (run_segments RSEGS rc_inp rc_sp rc_mb) (Z_to_bv 64 0x22000) 0x72000 = true.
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
    ltac2:(KReplay.run1z (kr_t_S9MainEntryN ()) [] "#&5#p%1p%2p%3p%4p%5p%6p'2p,3Hlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w-$hiQ10Q1?Q11!v>D!s%~1=!u],@!s,%A!s8,BO1!s$b2g01:]p,3tidO1g00JcS1CQ!yt$@<S1DQ18Q!v=$tidO2S1EO2g00LgS1FQ1Eg00ORS1G!vD'!w'&H!s6$!vx$IO2S1JO2!t8$<BS1Kg01<cS1Lg01>KS1Mg01@:g01A3g01CDg01DdS1NO1g01F[Q!s0&H:!s0$O4S1Og005US1Pp,3memO3S1Qg01IYg01KAS1Rg00DBS1SQ1DO1!x/O3Q1;!u8%T!vR=S1UO2S1V!t#R!s/%!{q+S1W!t1?XO2S1Yg016US1ZQ!vL$LhS1[!tD$BO1S1\!tO73!t:-!}E+!uC:S1]!s,%^O2S1_Q!t6$Q!t1&3Q!sD'`!t6=3!s21!uH&S1a!t3/b!s3/cO2S1dQ!uI'NPS1eQ1RQ!ws83Q!sc1fO2S1gg00:6S1hQ!s%7g00:US1i!sY'jO1S1kO1S1lO1S1m!s<%n!t>$fO1O3S1o!uo'!tW@!us2aO1S1pO1S1q!sy%rO!vx0sO2S1tQ1kg01P8S1uQ!tO%vO3S1w!w11!t2/3Q!sp3x!wE=q!sJ'y!sW/zO2S1{!t17!s_%!sS0|!{+=3Q!uW%}O1S1~!sU$20!sb-21O2S22!t7<!sS13!u=:~O1S24!sP,O1S25O2S26!w]8!sB%7Q1nQ1uQ1mO1S28O3S29!tV:!tY%!t/2:!ul:3Q1}!sJ';!sW/<O2S2=!ua=!sS0>!w94!|62!|K2!sM+:!sf%?!s,%@!sz,!s7%A!s73BO2S2C!uo?13Q!s]5D!tn:!s8/!uP+!tT-S2EO1S2FO1S2G!s{3HO2S2I!wz9!sB$JQ1nQ!wr%K!u%=!tC%GO1S2LO1S2M!t2/N!w>4!sE0OO2S2P!#4u3!v&/L!u'1Q!xv<!u\%RO1S2SO1S2!#6A,S2UO2S2V!ub9!sB$W!z^'jO1O3S2X!yP=!t#0Y!zz7S!u&1ZO2S2[!v`C!u0$\O1S2]!sc/^!tN4!sE0_O2S2`!uO9!sB$aQ!#6:%1Q1AO1S2b!uW%c!}4@\!u81d!u&9!sS&E!sO,e!s\/fO2S2g!vg=!sS0h!xG:!s%;3Q!}+%!s$?S2iO2S2j!tQ%g01Q^Q1v!t7$4!#9#%!~@5!#F\1S2kO3S2l!u=-DQ2bO2S2mg00R@S2nQ1L!vs%oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3g00HOS35g00K>S36Q1DQ36Q1C!s%$0Q1Dg00HmS37f0Q1UO2S38O2!sC$FQ38Q1J!s4&0Q1DQ1XO2S39Q10Q37!sE$XO2!sJ$!s$%Q36g009?S3:!sX%f1O2S3;!sW%f2g00MhS3<f1O1O2!su&=g00;4S3>g00\hS3?g01SFS3@Q1O!#D3$g00FBS3AQ1>!tF$7f4!tz$f3O2O2f2O4g00]HS3BO3pB1000!s+%i201mpB1120i211d!s1$1O2i221zpB0122g01TFS3!v,,Q37!u`$!v%$D!v%,D!v%+!uv,D!uv3S3EQ36Q3:Q3;Q3=Q3>Q3?Q!u@-Q!u;,D!u4,Q!u/3!u&%!t}%S3Fg00@ZS3Gg00OoS3HQ2ng00R`S3IO1g00SLS3JQ!s3%19[S3KQ36!s@$TJS3L!s3'bMS3Mg00ULS3N!s;'V7S3Og00VVS3PQ3Pg00W6S3Qg00ThS3RQ!sQ&Q3OQ!sG$Q!sB$WVS3S!x]%YGS3T!yk$DO2S3Ug00aDS3Vg00ZQS3W!v0$UQ!sJ&!vv$XO3S3Y!w}$[4S3ZO7Q3M!t87Q!tO9Q!tJ$Q3Yg00c1S3[g00cXS3\!s<$!t7%HO2S3]Q1>O3S3^O4Q!t5]UQ3V!s}'!zq$_!su+!s^@!uq%YQ3_O3!si$!tU'!s$%g00[T!sf,QO2S3`g00\6f0!|:$EhS3a!yX$BO2S3b!yf%g00]hf0f!|~$BO3dg00^!wG&f1O3O4S3ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q3Ef0i267__arith!s<$6i277liafas!sM%7!{C/g01Ta!{?31UO2!{J,1Uf3O2S3dO2S3eg01VKg01Vjg01WGg01Wig01XKS3fQ!s%$g01Xm!#6R13gf2Q1UQ2iQ3a!yX'!s1&2iO2!v2$6!t<%Q3<Q3gO1O2Q2iO3dQ3GQ!|<$!|&$Q!|2&Q!|,&Q!|$&!x3BT!t8'S3h!x30Q3`Q3c!w#%!vs%!vj&10Q2i!~t$S3if0!vj%!v_'ieg01YOQ1NO1Q35!t1$d!uN$0Q1Uf0O2!#4G&0NjS3jQ!#Sv%!#CR-!#T7$3k!s,%lO1S3mO2S3nQ1FQ1D!{b&o!#5#&mO2!s?'GQ1H!s7$S3pO2!#3y-S3q!#83&!sd$rQ3Hg00PKS3s!s[%f1O3pB0000i282Ha!tv$8S3tQ!sS$!t<'!s~/!sF$ug00Po!#Yd&<O1S3vO2S3w!t>'?O2!sc'v!s1'g00Q`Q1?!s9$!tx3xQ3Gi296__sat1!vx$9i2:!s6%2!s6$:i2;!s6%!wb%;S3yQ3H!x:$!x}1g00SlS3zQ36!#:L${Q!#61+``S3|!#38Yg00XdS3}!xK$4O2S3~!yP&S40g00akS41Q3P!z@DX!z5$W!s2'~O3S42!#3P&8!zE;i2<4__x1!wm$<!yx'Df0!w%&U!}X&1O2S43!w{0<f0f5f!s:$!~e%=;!~e&_de!#3G$=!#\%$Q3eO2S44g00_3S45Q3dg018Xf2O1!xB'<f2!}I$!{2&IO2Q!zZ+!s4$!zZ&JO2S46!xX/!yo&!z?%1I!z?,!z9%!z601J!z61Q3nQ3qQ3tQ3uQ3wQ3x!v^$!s%$1ZQ3Ig01[Ig01\5S47Q36g01\^S48!sG$kO2Q!s<$Q!s7&jO2!s1'iO2O3O3g01]GO2!ye'O3!yg,19=S49!t;$!#3q$f1Q!s6&!y}$3O2f2!sB'O4O4!#49+!z'[Q!y~%3kO2S4:!#4P&!yv+!s}W!z/%~Q4:!#:\%_!s}J40!tGa!#:j$7O2S4;!uQ,13!#5O$2!tT4!#=i[!|T+!sSA42Q3[!#=S/8!s$%!}1;!}%%i2>4__x!#7v$>i2?4__x3!s4$?Q!zJ,!}K$2O2S4<!#E-$f1f3!#GC%Q!s:%17f4!#HU-!}o%4O2S4=!|N%4=!#E\%!#Dt1!#E$0<!s+$>!s+$?f0Q3<f9O1Q1?f:f6f7f8!#nB$O7!#:Q,9!#6M$!#6C$i2@!#6S$!u_%@i2A!s6%5!s6$Ai2B4cstr!s4$BO2S4>O6!#;+237!tI%3!#=?&!#;8%Q!#7H'!#7K4!|M02O2f!#=\'!|Kc!{L'!y{&!#<L%2S4?!{\<!svE42Q!sf+h!#7PC!yE%!y=%!y+,37f0f!#M<&!s7%Q43f2!vR+!xE3!vt%4O1f5f2O3!x2-=Q44Q4>O6O>i2C2Hm!t:$Ci2D2Hd!s2$D!s+$!#6V$1O4Q1CQ3EQ3FO2e!#87&!#Cf$DO2S4@O2S4AQ45!zK$!#BBH!#HF\U!#H;HU!}[2!#B}<!#R+'DO2Q46O2!#C&0O2S4BO!#S&/!}$$8Q1>g00A6S4CQ1Pg01^3S4DQ1VO1!#oi%_YS4E!s7&S4F!#PL'4F!#PL44F!#SD5!#PIG4F!#PII!x+$Cg01a>S4GQ1PQ1VQ1XO3!t8Jg01bh!s]%!#Ss-!tBEMQ1OQ!#qy&Q1YO4eQ1KQ1LQ1QQ1_Q34g01dTS4HQ1\Q1^Q!#LJ+1fLS4IQ1\g01h?S4Jg00IhS4KQ1^Q1\O!#?2%B!#IUo1\O2!#OJ,^O2S4L!#I]E!u3$!yV3!teg4L!#3B/!tR@^!~n$!{&25!w6-dQ33Q4HQ1`Q1c!w1+Q4IQ1`Q4JQ4KQ1cQ1`!vzz`!vz0cO2S4M!uNG`!sS$!vzvM!vzMc!vzCoQ32!#;#%!#_@&g01h_S4NQ1nQ1nO2S4O!#3R1f0Q1fO2S4P!#3$+P!#_Q13<Q1nO1S4QO2S4R!#3;&PQ4Q!#3;1>g01i9Q3Jg00;NS4SQ19!#{1%O1S4TO1S4Ug01i[S4V!#_:,1k:S4W!~=$gO2Q1nO4g01l`S4XQ4Tg01mBS4YQ1n!#8J&!u%$ZO2O2S4[O3S4\!#?X$!#=S$CQ!u^4Q1D!s\&]O2S4^!ub']!#Ic%_Q1CQ!uR,]!uR3S4`Q4\O2S4a!xg%g01nJS4b!t9$0Q11!u^$S4cQ4!yn$dg00MCS4eQ3:!xY$N!vf$0g01o5S4fQ1nQ4c!#V<%!sY%g!s:&4gO<!{Ug!s|%hQ3VQ4!yyD4d!yq'O!s9%7S4i!vi$`Q4\!#<I~!#<I$!#`&1!wq$jO3S4k!u0+!t'V4k!#<y/!#Ho^!v`'S4l!#BVGkQ4h!#_R7!#>L>!zW%!zL%!zy%!x3%m!zW-c!zW0!#4C2!~^-3>Q4UQ!|w-!|L&!~J%nO4Q4[O3!|C'!s_%f!s_>f0O2S4n!sa$S4o!sd2!sX'g01oW!$4U$p,3inpp,5rdraw!$1R%4S4pQ4Z!sl&qQ4U!t>%f0!sw$i2E1o!s|$ES4r!t#'[Q4rQ3a!s2%O2Q4qg021C!t5=Q1OO5O6!u;0!tC&g0235S4s!sc2mbase!sk1p,4regs!se%p,2MEQ1O!sm%!vN0!#Jh&4QO2Q4KQ1?g024jO2S4t!#4D&S4uQ!#[>:Q!#[/+!#JXW!#QR%!#Zr+v!#J@Oj!zh'g00XA!s?$~g025gS4w!sG$!s+%h!}R'1Q1@O1S4xO2S4yO3Q4yO3O3S4z!#J~I!vR&17!yh%{!{C&1f!{C%4Kf1g026JS4|Q4|Q4cQ4xO2!s'$O2S4}!#[h2Q1?!#P=%2S4~!{v-=!t$-!wb$t!#Jd+4ZO2Q45!x1$!#53~3VQ4j!#JVG4j!#JVTf!#]K%f!~q&!#J^2O6O<O6Q4]g026gS50!$3U$6Q4AQ4BO!~J6g027HS51Q4@!t,&!#30&e!~w651Q4CQ1PQ4DQ1gO1O2S52Q4E!s3$S53!sf14\eO4!#O:$4OQ4aO2e!tW+1!#=L7!wq$52O2Q53O2S5!#V{&FQ54!#@5'!#=N'54!#?z3!#>X$e!t,,!#KD%gQ4QO3!sE,!#JF1o!#JF0wQ31Q35Q4SQ1>O1S55!#3m%5!#7]$NQ1k!#B@$56!t3-tQ3<Q1kO1S57O3S58!v`6!#A-%tO2Q1kO4S59Q4XQ4TQ4YQ1kf0!u>$3O2O2i2F1b!|P$F!#Cn1Q5!#P22f0Q1sO2S5:!vO,:!#C^157O2S5!#{X%Q5:!s7$!#CV0Q4UQ!t_1!$B@&O2S5<O3S5=O!#BX/!tX4!ze$!tY$>O2S5?!t\'>!#BX$5@!u6$!tT+>!tT3S5AQ5=O2S5B!}_&4b!t4$!#BS$:O1S5C!#;m$5DQ!#BN3Q4fQ1kQ5C!#BI%5C!zQ$!#BFn5CO2S5E!#BFH5D!#BF2!vT$AQ5=!#BC~!#BC7sO2O3S5F!#AT^5F!#B@j5E!#5|G!u;%5FQ5E!#B=S!z<%!z1%!{j&!x}$!z9+C!#B:b!|~%kO4Q5<!#B:2s!s_94n!sW74UQ5<!#AS-!sE+E!#A?%5<O2!tP61s!tP&g028j!#@sDf2!#@u7O:O6!v1$0Q1s!#9$@Q!#8{%s!uq/!#8{Ct!#8{$GQ4E!s3$S5H!sf15=!#8{'56Q5B!#8{15!#^U8Q5GO2Q5HO2S5I!#5R+I!#5R'!#3q+I!#5G3!#4{$e!t,,58!s:'g00lOS5JQ1PQ1lO2S5Kg02:_S5LO6!#953w!#950{Q30Q4HQ1xQ1z!#XE0x!#XE&zQ1x!#XEyx!#XE/zO2S5!#XEGx!sS$!#XEt5!#XEMz!#XEA22Q2~!vz$|Q21!vz1|!vz&21Q1|!vzz|!vz/2!{9$N!uNG|!sS$!vzvN!vzL21!vzC6Q2}Q4HQ23Q25!vz023!vz'5Q23!vzy23!vz05O2S5O!uNG3!sS$!vzvO!vzM5!vzC9Q2|Q35Q55g02<SS5P!#7>&O1!#E,&!#F/,27Q4QO3S5Q!#Dr;27O!#H<$S5R!#C9,n!#Dr$S5S!#Du$!#Dp8!#aP6!w9%T!#6D+T!#HA5T!#a=5Q4UQ!tR1Q!uU/!t]%UO3S5VO!#`FD!tU%WO2S5X!tX'W!#Dl%Y!t[1W!#`F35ZQ5VO2S5[Q!#]f$!s7$!#BI~!#BI05OO3S5\!#BA_\!#BAG!#]-H5\!#]-V!w?%!w4&m!w4-!#\{c!yu%nO4Q5U!#Ag125!s_-o!sF-S5]!#\`-Q4p!ss&!y@%^!{k&_!#Au/!sd'ES5`!#B?&UQ5`!#B+&UO2S5aQ5_g02>7!#\HP!tA&Q!#\C\!sh$!un,!#[s`!#[FP5O!y$+!#Z`O!#ZV'25!#ZV%!#Z71Q!#Z&725!#Z&45^!#Z&$25!}O~!}O%!#98,!#89B!#Z&Q25O2Q1FQ25!#Z&@5WQ50Q25!#G{G!s{%!|,'!#G{B27!#G{$bQ4E!s3$S5c!sf15V!#Yx-5[!#YxJbO2Q5cO2S5d!#8]+d!#8]5d!#8]3!#82$!#Yx,5Q!s:+!#Gv%mO2S5eg02?kS5f!#Gv429!#Gv/2=Q2{Q4HQ2:Q2<!#?~0:!#?~&<Q2:!#?~y:!#?~/<O2S5g!#>RF:!sS$!#?~ug!#?~L<!#?~BCQ2z!vz$>Q2B!vz1>!vz'BQ2>!vzz>!vz0BO2S5!uNH>!sS$!vzvh!vzMB!vzCIQ2y!vz$DQ2H!vz1D!vz'HQ2D!vzzD!vz0HO2S5i!uNGD!sS$!vzvi!vzMH!vzCKQ2x!#Gv$Q!#GqBJ!#Gq%j!#Gq<J!#Gq'kQ!#G_U!vz$l!#6$+l!#6$5l!#G_:kQ!#GB$mO!#GBE!t8$nO2S5o!t;'n!#GB%p!t>1n!#GB4qQ5mO2S5r!#GB&qQ5m!#GB~!#GB1iO3S5s!#GB_s!#GBns!#GBW!w?$!w4&m!w4-!#GBdl!#GB<HQ!#G';!y%$t!z}&uQ!#Fm15aQ5ug02A_!#FbQt!#Fbct!#Fb,H!#Fb~!#Fb4i!#FbbH!#FbOH!#Fb5t!#Fb%H!#Fb~!#Fb$i!#FbHi!#FbTH!#Fb%H!#FbAnQ50Q2H!#FbHH!#FbOJ!#Fb$vQ4E!s3$S5w!#Fb1m!#Fb/r!#FbJvO2Q5wO2S5x!#7`+x!#7`5x!#Fb4mO!#Fb1j!s:+5eQ!#FR7K!#FR0PQ2wQ4HQ2NQ2O!#>Z0N!#>Z&OQ2N!#>ZyN!#>Z/OO2S5y!#=-FN!sS$!#>Zuy!#>ZLO!#>ZBVQ2v!vz$QQ2U!vz1Q!vz'UQ2Q!vzzQ!vz0UO2S5z!uNGQ!sS$!vzvz!vzMU!vzCXQ2u!#cN'CTS5{!#BQ6W!#BQ%|!#BQ<W!#BQ'}!#BQV!vu$~!}o,~!}o6~!#BQ:}!#c20{O2O2S60O3S61O!#BdEUO2S6!sZ$3!tN&6!t5%S64!tQ062!#Bd365Q61O2S66!#Bd%!s7$!#Bd~!#Bd1zO3S67!#Bd^67!#Bdm67!#BdV!w?%!w4&m!w4-!#Bdd~!#9U&60!#Bd2U!s_-o!sF2!#Bx5!y=$8!{L%69Q!#b},!sa+ES6:!sd&60Q6:!#b}%60O2Q69g02EJQ1O!#<F$!ty-!s|&!#B|]!sh$!uN,!#B|~!#B|3z!#B|bU!#B|OU!#B|468!#B|%U!#B|~!#B|$z!#B|Hz!#B|TU!#B|%U!#B|@62Q50Q2U!#B|HU!{e/!#B|CWO1O2S6;Q4E!s3$S6<!sf161!#B|-66!#B|I6;O2Q6<O2S6=!#83'6=!#8346=!#833!#7j$!#B|-|!s:+!#b`%jO2g02GG!#C-5X!#C-0[Q2tQ4HQ2YQ2Z!#?20Y!#?2&ZQ2Y!#?2yY!#?2/ZO2S6>!#=^FY!sS$!#?2t6>!#?2LZ!#?2B`Q2s!vz$^Q2_!vz1^!vz'_Q2^!vzz^!vz0_O2S6?!uNG^!sS$!vzv?!vzM_!vzCcQ2r!#B#G!un$@!|r,@!|r6@!#B#9!#C]5a!~]'!#B@-!#;V%b!#A9&AO3S6BO!#BHE!tl$CO2S6D!to'C!#BH%E!tr1C!#BH4FQ6BO2S6G!#BH&FQ6B!#BH~!#BH06?O3S6H!#BH_H!#BHnH!#BHW!w?$!w4&m!w4-!#BHc!z4%nO4Q6A!#BH2_Q!#BH/A!#BHA!y=$I!#BH%J!#BH/A!#BH+K!#BH&AQ6K!#BH&AO2Q6Jg02I;!#^`<p,3HvaQ1OO6!#Bh2I!#BhcI!#Bh,_!#Bh~!#Bh36?!#Bhb_!#BhO_!#Bh5I!#Bh%_!}O~!}O%!#8+,!#7,B!#BhR_!#Bh%_!#BhACQ50Q2_!#BhH_!|,/!#BhCa!#Bh$LQ4E!s3$S6M!sf16B!#Bh/G!#BhJLO2Q6MO2S6N!#8t+N!#8t5N!#Bh4BO!$YD62aQ4QO3!sE,!#Ba1c!#Ba0gQ2qQ4HQ2dQ2f!#>e0d!#>e&fQ2d!#>eyd!#>e/fO2S6!$?=Gd!sS$!#>eu!$?=Mf!#>eBjQ2p!vz$hQ2i!vz1h!vz'iQ2h!vzzh!vz&!uCHh!uC6!tZh!#~2Mi!voClQ2o!#^^$!$a%/10!%_8+8!$p'&6PO2Q10Q6PQ2kO!#^>,!$lg]!#5tY[!$l~+!sSB~!sS$!%Vn$]Q19Q3lO1O3!#6++!%@+_!y,$!vH&!y2&!tfM!}[+k!%Ab'!$mtICQ1F!%JA'Ff0Q3pO2!#5D%!x$+!%:2$0f1!wt+!$ml0Ep,4HtidO2!y4-=!xl3E!xb%1E!sl&S6QeQ!s&'5KQ!$Uw62l!#5h0mQ!%d~%Q4HQ1DQ2b!$R$0!$,4'bQ1!$,4tU!w0-bO2S6R!|HF!%g7%!#5euR!}tMb!}t8g02K1!vy%O2O6!s$Og02KR!wq/g02M?O4ei2G2H!%\&$Gi2H3HHI!s3$Hi2I3HLO!s3$Io").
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
