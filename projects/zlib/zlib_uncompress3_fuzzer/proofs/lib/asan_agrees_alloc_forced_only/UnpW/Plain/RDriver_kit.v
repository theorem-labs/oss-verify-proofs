(* reloc-zl14c 1a779bb5bfb27707f31064a711a98ad0 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RDriver_kit () := KReplay.lz_vm "#$R|C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5Plain;RDriver_kit<stack_piecesI47Corelib4Init5Logic3and00C9!t_s3Lib3Mem8bytes_at!uj~in4PImg5psegsC45stdpp9bitvector;definitions;bv_unsignedK!v-+7Numbers7BinNums1N02!sD=8positive!sKI3!v{}3le8!ufA7Z_to_bv!tRy7InitMem4argcC56Stdlib6ZArith6BinInt1Z3ad!w2?Z02!v@zArr4u64sC!{_19Datatypes3appI!v^@2bv!|+{!v['9argv_ptrs!t6y8RunConst6RL_top!t4~onst9RL_execfnK!w=;4list!|K?1Z01!sdB1!w[~!w[$uxv_addr!#4f~n9Startup_B5pauxv!wb~onst5RL_la!}_<4of_N!#7N~!#7N$9p_init_pc!{W~!{W'gid!y@~Mem8rnd!y?%4ELinuxProcessSemantics?!s<2;StackLayout7la_rseq!tq~Mem8xfn_base!|B~Mem9rnd_bytes!#@n~n;RM!sE$Tree8r!}^$ok!#B0~!#B0/8pimg_end!#B+72eq00I!#5->0!}4<6of_nat!#:K;6length!u`~in7!#4>%4pimg!tx<2le!w6~!w61;str!zz$_lo!#?H<mul!#@p~em4envc!#CtF!#:6~Mem8!v,'!t5~Mem7geom_ok!#5&J5State<sp_window_hi!to~Mem!y,,g!v%~!w8$head_len!uG~Mem;!t5'_eq!#9@V:auxv_count!y1~!y1$ap!v,~!v,&6lsb_!#;^~tMem3lsb!w2K3Run?total_arg!#;,%!tl~emF!t<2_nonneg!#OV@D!#R>,_in_range!#7o=t!suA:bv_modulu!ucv6Common7RunDraw:atop!u#&!#DF~st4ATOP!#<V+5Lists7ListDef3map!}7W?la_sysinfo_eh!#D=X;cw_l1i_size!sfW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszI!#SB@0C!#F:68eq_ind_r!sd<3na!sc0!|G2nthK!sa@1!sEA2!u,=bool00K!sFA!t,3!#Ha+1!s`B!#\ou6!#Kk$9!s,%Rep2wzC4!#7-%!vW%4List:!#IL$_map!#ML~!#ML/:!#ML$list!vQ:x01!#LN9x!#^Mz4Step8rw_cells!#W+~!#W+$:RAUXV_CELLI!uGx5Cells4cell00K!t1~!t1%1!#;{~nst6SECRET!#NB<pow!yd83and01!#3y75proj2!xZ~in=!{^&_iface5RHEAP!vHu4Spec6PState7ps_ini!#HUy5Image9reservedZ!#4h{<!s,%Blocks5blockC<!#4O~!#UK,7CANSEC29InitFacts9heap!vu~6M!x&$C!#p=%_!#Gm,!zx86!#;s$!#Oz~em;draw_canary!t8~!t8+secre!#PM~Mem?!#a['_splitI!#@|I<Mem!{a$Type7Segment!#_R-!#^l2option!#zy~<!#zy&_app!t5}!#>`&le8!#6{<sub!sC34Znat5Nat2Z9i!#PL'!sh;>pow_po!sN'!#><74True!#cH=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!vE$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!#gV3!#EY,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!spG4!sIE!#Hp=!v=$!sF=!~G'!t}J3!wm<8B!v;&!sH6!zz-CZ!sT$Checker_sound!sXA=!sX0C!zR<4findK!sq@!|G03!uhD5Psatz!v98!s{;2!s{K6!s{N!y:F3!sIE5!tiK!z-?3P!#P80!#qY5!tYF7!tYK!u&L!sx7!~>35!sJF3!{mI5!#Mw~!#Mw$;PREAD_STAGE!#Lm~!#Lm$5!#<ot!#ui%!#b}&P!u@$_LEN!#XP:6repeat!#<w=3inj!#xO<to_n!se;Z2Nat2!$$[v!u]1<!u],_Z!#WW6=!u[%_!#z+%!|W,Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#KB~em?!#\L&_image!#C86;Zify!th&7rew_iff!$#]=ax!sjB9and!{X%!sOB6eq!t:$!sLA5mkrel!#QH78iff!yv$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#3$,!t~<app!so?@!$-t$_!#5R$_eq!uS87iff_sym!#6Y=7inj!wt@8max_spec!#c`8or!#J0G!#=>F!#dj85False!#QGz5Frame7outside!$2C~!$2C'<pcrt_written!#[b~!#[bA>stage_rw!#VV$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation pph := PImg.p_phdrs.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma implM_of_enode : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
  impl psegs (at_node psegs) (enode n pl) (epost P) ms ->
  implM psegs (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s) ms.
Proof.
  intros A n pl P s ms H. unfold implM, msys, enode in *. cbn in *.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *; [|exact Hk].
  eapply evt_mono; [exact Hk|]. intros ms2 HQ. cbn. auto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Pieces.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp := (bv_unsigned sp).
  Hypothesis IMG : bytes_at psegs m usp (pimg sp argv envp uid hw draw).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma stack_pieces :
    bytes_at psegs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at psegs m (usp + 8) (u64s (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at psegs m (auxv_addr sp argv envp)
      (u64s (Startup_B.pauxv RL_la hw pentry uid RL_gid (Z_to_bv 64 (rnd_addr (la_rseq RL_la) sp argv envp))
                             (Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn)))) /\
    bytes_at psegs m (rnd_addr (la_rseq RL_la) sp argv envp) (rnd_bytes draw).
  Proof.
    destruct ROK as (G & _).
    destruct (img_pieces psegs RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw m IMG G)
      as (B0 & B1 & _ & B3 & B4 & _).
    rewrite (Startup_B.pauxv_auxv_words RL_la pentry sp RL_top argv envp RL_execfn uid RL_gid hw) in B3.
    exact (conj B0 (conj B1 (conj B3 B4))).
  Qed.

  (* [comment removed for export] *)
  Lemma argv_cstring : forall i s, nth_error argv i = Some s -> usp mod 8 = 0 ->
    exists p slack, nth_error (argv_ptrs RL_top argv envp RL_execfn) i = Some (Z_to_bv 64 p) /\ str_base RL_top argv envp RL_execfn <= p /\
      p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length (pimg sp argv envp uid hw draw)) /\
      bytes_at psegs m p (s ++ Z_to_bv 8 0 :: slack) /\
      (- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Proof.
    intros i s Hn _. destruct ROK as (G & _).
    exact (img_argv_cstring psegs RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw m IMG G i s Hn).
  Qed.
End Pieces.

(* Where the strings and the block's end sit relative to [sp]. *)
Section Geom.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Notation usp := (bv_unsigned sp).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base RL_top argv envp RL_execfn.
  Proof.
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq RL_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq RL_la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq RL_la); lia).
    lia.
  Qed.

  Lemma pimg_end : usp + Z.of_nat (length (pimg sp argv envp uid hw draw)) = bv_unsigned RL_top
                   /\ bv_unsigned RL_top <= 0x800000000000.
  Proof.
    destruct ROK as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw G) as L.
    unfold pimg. split; lia.
  Qed.
End Geom.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End CANSEC1.
Ltac pimg_chunk0 NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells psegs m A cs);
  [ apply (InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; cbn [length] in Ha; apply NONE; [lia| cbn [outside pcrt_written]; lia] | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section CANSEC2. Context {rc : runConstT} {rl : runLaunchT}.
Section InitFacts.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp0 := (bv_unsigned sp0).
  Hypothesis NONE : forall a : word, (0x21000 <= bv_unsigned a < 0x94000)%Z -> outside (pcrt_written) (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells psegs m 0x932b8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m 0x932c0 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m 0x21cb0 [C8 (Z_to_bv 64 0x93298)].
  Hypothesis GUARD : rw_cells psegs m 0x93298 [C8 CAN].
  Hypothesis MI : mem_inv psegs m.
  Hypothesis IMG : bytes_at psegs m usp0 (pimg sp0 argv envp uid hw draw).
  Hypothesis SPLO : sp_window_lo <= usp0.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.   (* [comment removed for export] *)
  Hypothesis HATOP : ATOP = usp0 - 8388608.
  Hypothesis ROK : launch_ok RL_la sp0 RL_top argv envp RL_execfn.

  Lemma heap_init : RHEAP (ps_init (reservedZ psegs) ATOP) [] m /\ rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
  Proof.
    apply RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD| exact MI].
    intros a Ha. apply NONE; [lia|]. unfold pcrt_written. cbn. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma rauxv_ok_init : rauxv_ok m usp0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#+4#p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,2rlp,3sp0p,4argvp,4envpp,3uidp,2hwp,4drawp,1mp,3IMGp,3ROKO:g001fS10g002AS11g003dS12p,1mg005LS13g0066S14g006TS15Q!s%1g0079S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!tq%O2S1=g007^S1>g009<S1?Q1<g009bS1@!u9&O1O2O1O4S1AQ10Q11Q!tb+;ES1BQ!sk$;bS1CQ!t=%DO2g00<@S1Eg00=_S1Fg00><S1GQ1<O1S1Hg00>_g00@GS1I!vU$O1!vQ1g00AmS1J!sC&O4g00CVS1KQ1HQ!tv'D6S1LO2S1Mg00DTS1NQ1HO1S1OO3S1PO3!u/%Q!u/3E4!wl7O3S1RQ!u'$F\S1Sg00HIS1T!tn+2hw!tI+Ing00JLO1O2S1U!xO%g00L8S1V!sW&!sR+M^S1Wg00OEQ!st+O1S1X!tT84S1YO2!sc+PAQ!vA:Q!v<-O2S1ZO7S1[!ui%\!uf,Q1Yg00QhS1]!z;&!sI%^O2S1_O2S1`O2!v@$AQ1`g00SPp,2rc!sb%=O3S1af!sD&!sM$QQ1_Q!s:%!s1%0Q1\Q1^!s:&\Q1^g00UB!{uP!{k$8Q!{f$W4S1bg00WNS1cQ!yy'WlS1dg00XLS1eQ1GQ14!z/$O1S1fg00Xl!t?NO7O2S1gO1S1hO2Q13Q1<!w-,O2S1iO3S1jg00ZVS1kQ1iQ1CQ!}%4!s%~!s%3;O1!uc%l!s/'m!s/%!s$3S1n!s?9!s$?S1oO2S1p!xy&jQ1p!x>&jQ1pg00[2!v}?ROKO5Q1k!wt$!ww&\gS1qQ1D!s7$!#3U+g00]D!{S'!w1$rO2O2!v}/g00^gS1sQ!s%&5Q!#5'&tO1S1uO1S1vO1S1w!u5&2g00_L!|7GS1xO2!u#%!z'%a3S1yQ!}B'!siF6S1z!u`$ig00bYO2S1{!vT&zQ1{!vT&zQ1{g00cT!t%Nf1O7!vb'=g00e>S1|!sf$!#4U2}O2S1~Q1x!up$fe!sK6Q1bQ1cQ1}!wY'BQ!wT,r!w4$s!vu'20O2O2S21!sI$CQ19O1S22Q!|~$hOS23Q1XO1S24O1S25!wu%dg00iN!tE22S26O1S27O2Q22O2O3g00k4!vk<!tu&g00lY!sK=S28!u<+g00n;S29!yf+Q!s2$!yd'Q1dQ1eQ1f!sf-2S2:O1S2;!y|&6O1!th&o7S2<!sp,1kQ1LQ!t&-O2Q!sF$!t+%!sF/!t>'g010lQ!#<B+!xv$!sM$1=!sD$1_S2=!x>$12;Q1<!tJ$2g012dp,2rcO1!sY'!#3ejs!s%:!sA>!s%5!y/&>O1S2?O1S2@!#3<72A!s=7!s$QS2Bg014PS2C!v0&O2Q1kQ!s5+!v9~!v9&sQ!u?gO2S2D!xJ$64S2EQ1H!}8$3!xd$Q1KQ1Hg016P!#>D/2F!s@+7Tg018T!sE1GO1S2H!sJ+9QQ!s9%I!s9+:!s9'J!s9+;!s9'K!s9+<!s9'L!s9+=P!s9&M!s9+>O!s9&N!s9+?N!s9&O!s9+@M!tr1P!s@%!#AX%!#C%+!x#$m!v7%Q!s?4!wY+!s/+!z3&RO1S2SO1S2T!vw,U!sf:!xM2l!w[7V!sb<!{G%WO1S2X!sT'Y!sT7tO1S2Z!sG%[!sG'M!s/4!tt&!#?W$!s25Q!#DK,!s69!sp+ZQ1OO3S2\O3!s$R4S2]g01APS2^Q1cO1g01B0S2_g01BNS2`Q1e!zW$F!s+$K!s+$!#8]$9!wG%a!s<%g01BmS2!#7G$1CIS2cf0Q1LO4!s\-!ve%ZO1S2d!sd%e!sD&!s_+hS2fQ2cO1!sd5sQ!s\'g!s\/Q2fQ!sZ&O1S2h!tE8s!tE&i!sK%j!sg4hO1S2k!tC8!sZ&l!sZ4kO1S2m!u]:1uO1S2n!sb%o!sb4mO1S2p!t>8!sZ&q!sZ4pO1S2r!sZ5wO1S2s!sU4rO1S2t!t171v!t1%u!sZ4!zy$v!te8!|n$S2w!sZ4vO1S2x!sZ122!sM4xO1S2y!t%4!}x%z!sU4yO1S2{!u488O1S2|O1S2}!s]4{O1S2~!t[20!sM4~O1S30!t+57O1S31!sU330O1S32!sU5tO1S33!sU42O1S34!ua5>O1S35!sU44O1S36!sU2D!sM46O1S37!v08!u,$8O1S39!s]4!sB$:!s]5uO1S3;!sU4:O1S3<!u25SO1S3=!sU4<O1S3>!yG8RO1S3?O1S3@!s]4!v$$A!t45WO1S3B!sU4AO1S3C!t45vO1S3!vH5CO1S3E!t+5TO1S3F!s7'Y!s@-@O1S3G!so4EO1S3H!so+NQ1cO1!#6UE!s$h!#6s$g01DGS3IQ!#7G%Q1X!w,03?!}N$3J!uD-XO1S3!#=e$cQ!s/+1CQ1!xL$L!u@3S3M!s9'i201rn01120000!s'$!se'L!s/-!sf,S3N!s,%OO2Q2`!#Ji&df0O!#JA'!#NR'3PQ1dQ3I!sO$XQ!#7`%!s%'3H!#<u$S3Q!s,%RQ3Qi214rseq!tb$1!tb'!#Hd$i221npB0122Q1XQ3IQ3I!#Ws-RQ1EQ1SQ!#Z62!#Yz%Q!#Yu1Q1Wf0!#Y^8O2Q1ZO7O1O4S3S!t2/Wf1!sY9Q!#Y:03TQ1yf2!#PIM3U!#OG'Q1|f3!#Nt2O2Q1xO2S3V!w;'|f4!#OA4!#O8&!#Np$22Q1dQ23f4!#@Q$O2Q!#N?,S3W!x/+!#>85!#>'&!|0'cf7!#6f/e!|O32cO1!sJ2!#=R1h!sE2!#=01k!sE2!#<s1m!sE2!#<V1p!sE2!#<A1r!sE2!#<11t!sE2!#;t1v!sE2!#;_1x!sE2!#;W1y!sE2!#;G1{!sE2!#;/1~!sE2!#;#030!sE1!#:o132!sE2!#:_034!sE2!#:O036!sE1!#:G137!sd2!#:/03:!sE2!#9w03<!sE2!#9g03>!sE2!#9O03A!sE2!#9?03C!sE2!u02E!sE2!#8w'Wf5!#eT93!#72&!#9213H!sr+!#9&~!#9&:Q!#8}+f5Q!#8'+!#7~1!#7`$O2!#7O$!#7B,f5Q3RQ3Q!#6r832HLpB1123i242SB!s2$4i251G!s1$5i263RND!s3$6i274AUXW!s4$7f0!#7F`g01DgS3Y!wV;ZO2S3[!#7R,!#iS-3Z!#7:2]Q1yQ!st'!#7;H^!#7;-!sb$!#_W13_!#7?'!#;T&3_!#7,:Q3Y!#;1$a!#714bg01EGS3c!zC$!wg+R!#7]$pB0123!s+$4!s+$5!s+$6!s+$7!w+dEaS3d!w+;eO2S3f!w+-g!w+/e!w+3h!w+$d!w+Oi!w+1d!w+5j!w++k!w+'j!w+=!#PG$3l!w+5mQ!w#3Q!w#Gi281b!|-$801020101fEfDf:f8f7O5pB2128Q1eQ1HQ2E!t/$Hg01FAS3nQ3OO4O2g01Gg!s@%Q!s;'6!#<m0Hg01HFS3of0Q1XQ1Y!}e025O2S3!v+$qeQ3qg01J:S3r!sg$cg01JTS3s!#Dg'!s-'3s!#A`%3s!sP%Q10g01JnS3t!#uN'1LRS3uQ1Kg01N?S3vg01ObS3wQ3nf3O1O1Q1NQ3vO1O3O4!#v3/f3Q1EQ3of2f1f0O3S3xO1S3y!sM2Q1Bf0Q1DO2S3zQ1>Q3ng01QES3{p!#`i%!wz$|O4S3}!#d#%!#`v,=O2S3~!#d?&=f3!#e#+Bf3!#i7&!vf&Q3xO2O1O2S40!w@$Rk!x]$CQ1;O1S4!s@$2!sh,=Q3z!sv/0!yF$Q!sI/Lf0O2Q2=f0!s=$!s$%S43!s1'O2O2i293rnd!yI$9!yi&0O2i2:2vs!s4$:O2i2;2av!s4$;Q1RQ3r!wyHQ!wt+Q!wo$Q3vQ!we$Q1R!wf3S4!wB3RQ!wW'!vz%!vh-Q1RO2S45!ut+Q1RQ40!uu'!uX1!uQ3!uK%f1Q3r!u%6!tU6!yA%3!yA&46O1!te5!tZ2!xI246!xI%!toGQ1XQ!|/'!t_@2Q1X!t`%7!t`V7!t`EQ1Yg01SHS48!tT=1!~T'S49O1O4S4:!sP2BQ1Y!|S%4;Q!|:$4<!tuL9O2O1S4=O!{B3=Q4;!{e-Q1Y!{f6Q1Y!{g$Q1Y!{h0>!s/'?O2S4@!|}$Scg01T>!}s$g01Uog01WUQ12O1Q!#l9/Ng01Y;O1p,1mO4!{J:!#:F%R!#5b$!{M,g01ZgO3Q48Q4:Q4@!#O{+3SQ3TQ3UQ3VQ!#LR2HQ3oQ2]f5Q3X!#AE223f5!#M?%3Q1b!}G$HO1S4AQ1FQ1!#k2%!t_&2aO2S4!#EK$HQ!#ks&!sC'eO2S4C!sC'!s`2gO2S4D!sC'I!sC1jO2S4E!sC'J!sC1lO2S4!t9'!#l2&!sC'oO2S4G!sC'L!sC1qO2S4!tV'!#lF&!sC'sO2S4!tV'!#lP&!sC'uO2S4!tV'!#lZ&!sC'wO2S4!tV'!#l]&!sC'!y-$!tV&!#lq42zO2S4!tX'!#lu12}O2S4!tX'!#lR120O2S4!tX'!#l3131O2S4!tX'!#kz133O2S4!t9'!#kv+!sC%5O2S4R!s:'!vB1!}+%S!sC939O2S4T!s:'!t|13;O2S4!#ln5!sF'=O2S4V!sF=@O2S4W!s:'!#m-2!sJ%BO2S4X!sJA!u8$Y!u8:FO2S4Z!ui1Wf6!#DC94[O2!sf1GO2S4\Q2\O3S4]!#L$B!s$g!}J&3IQ4Af6!t\1JO2S4^!s:1KO2S4_!s:&!s/+!sC&LO2S4`Q1O!t+'S4aQ1On010!s#$201!#^Z%!vY%PO3S4b!tU$!#Cw&!s+$?Q1<f0O2i2<1zpB012<S4!#YNAQ2]Q1LO4S4d!s@'!#YR7!sN,!sE+!#YV2!sI,f!s@'!#YZ2!sI,!sc+!#Y^2!sI,h!s@'!#Yb2!sI,i!s@'!#Yf2!sI,!tQ+!#Yj2!sI,k!s@'!#Yn2!sI,!tt+!#Yr2!sI,m!s@'!#Yv2!sI,n!s@'!#Yz2!sI,!ub+!#Y~2!sI,p!s@'!#Z&2!sI,!v,'!#Z-3!sI,r!sI'!#Z22!sI,!vP'!#Z63!sI,t!s@&!#Z:3!sI,!vs'!#Z>3!sI,v!sI'!#ZB2!sI,!w>'!#ZF3!sI,x!sI'!#ZJ2!sI,y!sI'!#ZN2!sI,!wa'!#ZR3!sI,{!sI'!#ZV&4[!s8'!#Z;2!s['!#i>/4|O3!s$~!s$&!#Z?46!#Z?C4O3i2=2LRpB112=!#Yr$!#Yl$!#Yg$!#Y`$!#YX'3\Q3]Q3^Q3`Q3b!#@{7Q3YQ3Z!#@|/3aO2O3Q2_Q!#@K%HQ1bQ4A!vZ$HQ!#@f4!#@[4!#@P4!#@E4!#@:4!#@/4!#?|4!#?q4!#?f4!#?[4!#?P6!#?E4!#?:4!#?/4!#>|4!#>q4!#>f4!#>[4!#>P4!#>E7!#>:7!#>/;!#=|;!#=q4!#=f'3!u++\!sJ'!sA'!#;l'!#;a44`Q!#;%$O!|@$}O3!s$~!s$-S4~!tP'!zE&f!#<i&!zD+!#@0%3Q1<Q2HO2O2S5!sK+D!sK7I!sK%!vL+E!sK7J!sK%!#@j&4F!sK7K!sK%3!sK'G!sK7L!sK%4!sK'H!sK7M!sK%5!sK'I!sK7N!sK%!#@p&4J!sK7O!sK%7!sK'K!sK7P!sK%8!sK'L!sK5!|K$!sM%9!sM'M!sr7Q!sK%:!sK'N!sK7U!sK%;!sK'O!sK7V!sK%<!sK'P!sK7Y!sK%=!sK'Q!sK7[!sK%>!sK'R!sK61!w:&?!sK'!}l'!s8,T!s]7!uA&@!sK'U!sK5!}v%!sN%!#6G'!#3Z&!s8,W!t,7!~&'!sd%!#6|&!~J+!s8,Y!t}4!~C>!t0/Z!t%%CQ!~#,S5DO!}BC5E!s,%F!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%!#~n$5O!s,%P!s,%Q!s,%R!s,%SO!t=+pB0128!#:5&H!u;$bQ4AQ!~q4!#:84f0Q!sq=I!sqP!#;'4f0Q!t}%!t/;J!t/b!#<44f0Q!vG%!tE?K!tEt!#=S4f0Q!x#%!t[CL!t[~!t['!#?04f0Q5O!tm9!tq5M!tq~!tq=!#@{4f0Q!|%%!u/KN!u/~!u/O!#C+4f0Q!~K%!uEOOQ!uE~!uE`!#EK4f0Q!#5'$!s$E!u[1PQ!u[~!u[r!#H$4f0Q!#7y$!s$I!uq/!#HQ%!us~!us~!us$!#Ju4f0Q!#;/$!s$M!x|1QQ!v/~!v/~!v/;!#M~6f0Q!#>S$!s$Q!vG1UQ!vG~!vG~!vGO!#QG4f0Q!#B5$!s$U!v]1VQ!v]~!v]~!v]a!#T~4f0Q!#F,$!s$Y!vs1YQ!vs~!vs~!vss!#Xs4f0Q!#J;$!s$]!w11[Q!w1~!w1~!w1~!w1&!#\~4f0Q!#N_$!s$a!wG01!#GJ~!#GJN!#aG~!#aG|!#]B+S!s73!#VW&!#VD4!#V-F!#UlEf0Q!#U%D!s$e!yE1!#=E~!#=E~!#=E`!#gf~!#gf2!yX,!yFrQ1M!yG&S5T!xL'S5UO3!s$w!#J@0!#ib$!yP~!yP~!yP~!yPq!#n84!yb,V!s7+!x_~!x_+!#nm-!xc~!xc~!xc~!xc~!xc$!#suL!y5,X!s7+!~y,!s$y!y=1ZQ!y6~!y6~!y6~!y6~!y6S!#z,xf0Q!#yU~!#yU0!z/+3c!y{%O2Q5Cg01\lS5VQ1ZO1S5WO6Q5BQ5V!#qQ,1S5XO6Q5AQ5V!#rJ%1O6Q5@!sM$UO1S5YO6Q5?!s6$MO1S5ZO6Q5>Q5VQ2[O1S5[O6Q5=!s6$YO1S5\O6Q5<!s6$VO1S5]O6Q5;!s6$!sv$^O6Q5:!s6$QO1S5_O6Q59!tN$2hw!tM%8!sE$PO1S5`O6Q57!s6$OO1S5aO6Q56!s6$NO1S5bO6Q55!s6$!tm$cO6Q54!s6$LO1S5dO6Q53!s6$KO1S5eO6Q52!s6$JO1S5fO6Q51!s6$IO1S5gO6Q50!s6$HO1S5hO6!#w80F!#s{$i!sI$FO1S5j!$W\$!$G91!~?~!~?~!~?~!~?~!~?~!~?-!$CJ~!$CJ34aQ!$B'2!$Ak:!$AZ4!$AD4!$A34!$@z4!$@i4!$@X4!$@G4!$@64!$?}4!$?l4!$?[4!$?J4!$?94!$?$4!$>o4!$>^4!$>M4!$><4!$>'4!$=r4!$=a4!$=P4!$=?4!$=-43ZQ!$<Z~!$<Z4M!$<7,epB012=!s+$!#9+$!$j\63gQ3hQ3iQ3kQ3mQ!$<08dQ3e!$<00l!$<0~!$<0~!$<0~!$<0~!$<0~!$<0Cf!s8'!$<0,!$;d+!s$~!s$$S5k!tN'!yn&!$;Y4!$;F4!$;34!$:x4!$:e4!$:R4!$:?4!$:+4!$9q4!$9^4!$9I4!$964!$8{4!$8h4!$8U4!$8B4!$8/F!#`V{!$7D6!yW45C!$B=-5lO!xrDm!s,%n!s,%o!s,%p!s,%q!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{O!t=+!#lC0!$71,!zI4!#594f0Q!sq=I!sqP!#6+4f0Q!t}%!t/;J!t/b!#754f0Q!vG%!tE?K!tEt!#8T4f0Q!x#%!t[CL!t[~!t['!#:14f0Q!yu%!tqGM!tq~!tq=!#;|4f0Q!|%%!u/KN!u/~!u/O!#>,4f0Q!~K%!uEO!$71,!uE~!uEW!$718t!uWEO!u[4!$71,!u[~!u[i!$718s!uiE!s$'!uq/!$711!us~!us{!$718r!u}E!s$/!x|1!$71,!v/~!v/~!v/2!$71:q!v7E!s$3!vG1!#xj,!vG~!vG~!vGF!$718p!vIE!s$7!v]1!$71,!v]~!v]~!v]X!$718o!v[E!s$;!vs1!$71,!vs~!vs~!vsj!$718n!vmE!s$?!w11!$71,!w1~!w1~!w1|!$718m!w#E!s$C!wG01!#GJ~!#GJN!#\H~!#\H|!$71~!$71F!#U%C!s$e!yE1!#=E~!#=E~!#=E`!$71~!$71~!$714!yG$S5!#jN'S5!#|Dy!#J@0!$710!yP~!yP~!yP~!yPi!$71I!x_~!x_'!$716!xc~!xc~!xc~!xc{!$71a!#vI~!y=4!$71,!y6~!y6~!y6~!y6~!y6J!#u-xf0!#u,~!#u,1!z/+!$71$5kO2Q5CQ!$6|'!$6m:!$6e&!$6]&!$6U&!$6M&!$6E&!$6=&!$659!$6,&!$5}&!$5u&!$5m&!$5e&!$5]&!$5U&!$5M&hO6Q5iQ!$5&~!$5&~!$5&~!$5&~!$5&~!$5&=f!$5&~!$5&41O!$5&~!$5&~!$5&~!$5&~!$5&~!$5&0e!$5&~!$5&4!%JN%!$5/R!%t_1FfEf;f9f8f1O6!%ta&!#5L$[!$5<%!%s|&3e!s@,49O3g01^]S5~!s9'A!%i52f0O1O4i2>1l!tJ$>fF!%jv&!sx$f0O6i2?2H1!tG$?Q48Q4<Q4?Q5~Q2^Q1fO1S60!%yB-Q6!%iq/Yf0O!uZ%>fD!v6$fQ1>!$F+$g01_9!%y{+2S61O1S62!sG/`cS63!sJ-O1S64O3S65g01bM!s@,6!tD0Q65O4Q2^g01d;S66O1!%wN$e:!u&$pB1000S67Q1cQ60!u&$0Q11f4f3f2!tu%!%oS$!%uf&f5!sB%O4!s3&!%to%!&\K%f2!%mc$f1O4O2!t,'8!s|/f1!sb%4f3Q1Bf!&]/+f!&p_$2f0!&9y$!t:&!tT&2f!%r{$69!s|%Q69!s|&6!sN%!s|%6f5Q1Bf4!s|,3!s|&2!t`,g01e\!t\'f0O5f1n20!%^j&!%R3$000i2@3bs!%oi$@i2A3bs1!s3$Ai2B1a!s1$Bi2C1m!s1$Ci2D4seg!%v&$DQ2^Q!w7$!v|/68pB112@!s+$A!s+$!&,i$C!s+$Df0!x&/2Q64f!xA$!yb1Q62O4S6:!%pj4!&`r&62O2S6;O1O2Q64O4S6<!%os$6:Q6<Q4<f!s1'5~Q2`Q6;Q2`!su6!|#$!si%!uL$2f0Q2vg01gCQ61!z,3!tR'2v!s\+Q2_!ut$!zz,!~p$!sZ+4;!%|<$!t7$1!t4&<!&0H/!sI'!sk/!sS%eQ!%|m'p,4HSECO6i2E1R!}\$E!sr$Ei2F2_H!s2$F!x\$2n201!xZ+!s/&!sX$!#3]$?!s2%!u0&3p!u#$!%tS>f0O!%v<+!%sW%!u>%Q48!%zK0!&+S$!&h='B!wx&6!%hq&O2S6=O1S6>!s@/e!&gh$6?O1S6@O2Q!&hf$O2S6AO2S6B!tb,6A!t,&3!sX$C!tf&S6D!tT/g01hhS6EQ1~!%oM$6FQ1D!sx%G!ss-F!%vH+S6H!%vK+6FO2S6IQ2=Q6F!sE&JO2S6KO2S6LO2S6MO2S6NO2g01iES6OQ24O1S6P!sh&25O2S6QQ6OQ26O1S6R!s?'7O2S6SQ6OQ!v$%T!tB'>O2S6U!s?$!v#$V!s?'@O2S6WQ6O!$Fq'f5Q1XQ6FO3O2S6XO1S6Y!%xV&dQ6X!#6d$Z!sY$gO1S6[!sD'hO2S6\!te$:O1S6]!te';O2S6^g01ijQ3PQ4!sh$_Q2=Q1LQ3P!&ep$1L!s?$!s<&42!#3w&!#5_&`!sK&3PO2S6ag01jRS6bg01jn!s|%f1O3pB!#4+$G2H!#3k$GS6cQ6aQ6b!t3'!t$/!sF$d!zd$c!%z2$kRS6e!&&p$6eO1g01l>S6f!&06$l\S6gQ1cf!w|$hf1g01m:S6i!%b<$4g01mXS6j!s5$g01n6S6kg01nZS6l!s;'oES6mg01odS6nQ6ng020DS6og020dS6pQ!sQ&Q6mQ!sG$Q!sB$1HS6q!tU$223S6!&$j$6O2S6sg022VS6tg023=S6uQ1cQ!sG&!&Mh%2S6vg023`S6w!s>$CQ1nO1S6xO2S6y!%|B$24CS6zO7g024cS6{Q6nO1Q!t_9Q!tZ$Q!tJ$5ES6|Q6vO4Q6zO7O8g025l!s\,oO2S6}g026Nf0f2Q3cQ3IQ3YO2Q1bQ3Ig027@f0f2O2Q3YO3dg027l!tu$L!#:X&~i2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$Ji2K4__x!#9j$Ki2L4__x!#3`$L!x]'bQ1cf0Q6Ef1Q6x!%~8$kf1f!y71K!s+$Lf0Q1=!&$Q+p,5HATOPO3i2M7__arith!tI$Mi2N6__sat!#5i$Ni2O!s6%7!s6$Oi2P5cstr!&8J$Pi2Q!s5$4!s5$Qi2R!s5$3!s5$Ri2S!s5$2!s5$Si2T!s5$!#B&$Ti2U!s5$!#7%$Ui2V4cstr!s4$VQ48Q6BQ6NQ6PQ6QQ6RQ6SQ6TQ6UQ6VQ6WQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6cQ!{{,cQ1KQ6eg028Kg0297S70Q1cQ2cO2S71g029`S72g02:LS73Q1cQ71Q!s/&!sP%kO2S74!s4'hO2S75O3O3g02;5S76O2O2Q1N!}#$O3!}1'Q!}+$Q6hf1Q!}+%3O2O4Q!|m&Q6k!zW9!zn@!{d%LO2S77Q6|!|5'!&m>%2S78!{+&Q!{f+!t5V!t&&v!sr4!|ZAQ6|g02;aS79Q!|k'<DS7:!u1-DO2S7;Q!sH%!sN&vQ78O3!sH&20O2S7<O3O3S7=O3S7>!}O+O8Q6}Q6~!|S%!|G%!|>%!|6%!|-%i2W4__x!#J{$WQ!xv,kQ1Lf2O2S7?Q7?Q1kf2!#E]%!#=++f3f4!#<T,!#7l0!|_/!s+$Wf0Q6@Q6>Q1=f6!&AG'M!|H%!|>%!|5%!|+%!{{%!{r%!{i%!{`%!{X-DQ6M!{Xd!s%;KQ6eQ72!{E1vO2S7@!s:1tO2S7A!s:1rO2S7B!s:1pO2S7C!s:%g02<gS7D!s1%=P!s-%>1!zZ+E!s\'mO2S7FO3!sr'D!s+$EQ74!s:,5!t71!&o_%2S7GQ71O3S7!%`W$7!%I&,Q76!}??!s+5!}L$;O2f;Q!#;J'f4!s>&7O2S7JO4f2!sU05O2S7Kf;!s5&9O2O4O4f!t42!st%!sL+8O2S7LO4f3!sr06O2S7M!sL+:!sr%!#3&a!~w09O2S7N!|O&S7O!~ug!t$$3?O2S7P!t$+Q!t$l2!t$$R!t$+S!t$mWO2S7T!t$+U!t$`!w$&uO2S7VQ6t!#5&/!s+&TQ7RO3Q7N!#55'1!'0:+!tV+W!tVf2SO2S7X!tV:=Q!#7'-22O2S7Y!u8'!{O$Z!|O%PO3Q7Y!tj+!wAa!#8T%Q7XO3!wL$!#C`$!#Cf,2ZO2S7[Q7;O3Q7V!tFj[!t;$!w5%oO2S7\!#:gO!vR&>!vR&7;!v[03PO2S7]Q!vP%!uO$g02>O!sQ$]Q1<O3S7^!#:Q,!s$/!#:]F!#:U$i2X4__x!#Rs$Xi2Y4__x!#^b$Yi2Z4__x!#^j$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x9!s4$]i2^5__x10!s5$^i2_!s5$!#E;$_Q!#95DkQ1Lf:!#L^&!#5+$_!s3&;O2S7`Q7!&[R%f9!#RD&Bf<f=O2f>O!'8x/!sM&;!sM+!#<t/6!#6}$a!#<w%!&X3$f8O2O2f<!&W|'!#Qb$f6!s9$6EQ6Ef:Q1DO2f;!s\%kf;!xq$!sO%Q1Bf8!t509!uD$!'=A%7bO!#>I'qQ3P!sk%!#Rb%!#>E1!s+G!#>i1!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_f0Q2;!';_-!'<3-Q27Q1}Q28Q1iQ25!#?k+3f8f>f?f@fAfBfIOC!#?wcGQ6L!#?wo!#?k/g02?2S7c!s1&[!sH$DO2S7dQ7BO3S7e!#>G&!sd$7dQ7C!#>d+!s:+FO3S7f!s='4!sF45!#?T5GO3Q7!&i%/!#?$M!#=x%7Q7KO4S7g!#>e14O2S7hf7!#??+!#>c4!s+$7Jf3!sK,S7if7Q7MO4!sa1!#>Pk2|O2S7j!#9r'k!#<Le7[!su+l!#?Gl8O2S7m!t$+n!t$C!#?ibjQ6t!#8A&]Q7X!#=7,o!#=7`v!#=+9!#9U'!s;/mQ7[O3Q!#Lp$!sJ'Y!t^%!#=74S7p!#N\M!#=%&u!t>,6sQ6vO3S7q!s}$S7rQ7;!t,+!#:ZX!#:R$!#:J$!#:B$!#::$Q!#9L=6O2S7s!s3&!|K$tQ7tQ7_!#8v%:!#7:%8!#92,6!#9287!#:7$u!#9209O2O2!#8=$!#92&!sg%6EQ7a!#AJ%v!#d9%!#80pf0!%&r-f;!#c#+O1S7wQ27!#7i,}Q1=f5f6f7f8f:fAO=!#7hcHQ6K!#7h|Q!#Oz+!#Oo%Q7FQ!#NV&!#6P1S7x!#6S=7i!#5L-f2Q7g!#64-!#6q'!sT&h!#6%%O4O4S7y!#5zB!#LlD!#K2D!#JRD!#IDa7q!#GP81!{:$z!#GP3S7{!t>az!~v$!#GH&S7|!#GKOrQ7Y!#IS$!#Fr7!#3:z7s!s%&!~g17uf9!#E<0S7}!#DS%4f5!#DS'6!#DS$7!#C}$~Q1kf7!#JI$8!#of&7v!#of+!~lt!#C^>8Q1i!~d&3!#CP%BfIO=S81!~gdIQ6J!~gYp-0!wP9!~m6!wh%dQ7@!#C-5A!s:,e!#3=3!#CF4!#C2'5O3Q7!%y[1!#C4T8!#B9$!#C1&7K!#BZ-!#C#:Lf4!#4C,8Q7J!s,$!#B|M!#BDD!#AoD!#A7f!#@WCg02@D!#3KT!#VU%BO2!#E?,RO2S82!~s&g02@h!sh7f:O6!#UFD!#@t-!#5;U82Q6t!#6M&sQ!#s7$!#UhN!#Fe$r!#U+c!#5<:!s+$\i2`4__p!#T>$`!}%@kQ1Lf7!#T8'5O2S83Q8!#Rp$L!#5\$!#Sf&qQ3Pf9!#A&$0Q1kQ2Bf7O2f=!sK+7!#B#+7b!#Af%;!#Sr3!#U,%6Ef7!#sv+Q1LQ6EQ1Bf8!tD$22O!#S4~!#S4-`f0Q2DQ!#Aw1!'%p,!#B%1<fA!#uM'A!#6J_!#B&m!#AF,!#@P~!#@Pp!#?ZD!#?,Krg02AL!#>|~!#>|=7}Q7~Q80Q2=Q7v!#>&uQ!#=K`!#FY$!#m&%!$3N:!$1_'!$3G'eQ4=f0O6!se/O!#}6$=i2a2V!t9%ai2b5ATOP!tN%bi2c3RS!#|z$ci2d2H!s2%di2e1!wG%ei2f2LE!s2$!$$Y$!#}~$!#c,$F!s+$5!$6$'!$;\+1!$6$,>i2g3SBL!s3$gi2h2T!x-%hi2i2P!$6y$i!sk'1!$6m8B!sL$!$Ct%!sR+!t?60!u'$j3_H!s3%j!t#?012!$E5$!$8<BBo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition byte_zero (s : PrimString.string) (off : N) : bool :=
    match hex_byte_at s off with Some b => Z.eqb (bv_unsigned b) 0 | None => false end.
  Fixpoint zscanN (s : PrimString.string) (fuel : nat) (base n : N) : bool :=
    match fuel with
    | O => N.eqb n 0
    | S f => if N.eqb n 0 then true else if N.eqb n 1 then byte_zero s base
             else let h := N.div2 n in (zscanN s f base h && zscanN s f (base + h) (n - h))%bool
    end.
  Lemma zscanN_sound : forall s fuel base n,
    zscanN s fuel base n = true -> forall i, (i < n)%N -> hex_byte_at s (base + i)%N = Some (Z_to_bv 8 0).
  Proof.
    clear. intros s fuel. induction fuel as [|f IH]; intros base n H i Hi; cbn [zscanN] in H.
    - apply N.eqb_eq in H. lia.
    - destruct (N.eqb_spec n 0) as [E0|Hn0]; [lia|].
      destruct (N.eqb_spec n 1) as [E1|Hn1].
      + subst n. replace i with 0%N by lia. rewrite N.add_0_r. unfold byte_zero in H.
        destruct (hex_byte_at s base) as [b|]; [|discriminate]. apply Z.eqb_eq in H. f_equal. apply bv_eq. rewrite H. reflexivity.
      + apply andb_prop in H as [H1 H2]. rewrite N.div2_div in *. set (h := (n / 2)%N) in *.
        destruct (N.lt_ge_cases i h) as [Hl|Hge]; [exact (IH _ _ H1 i Hl)|].
        specialize (IH _ _ H2 (i - h)%N ltac:(lia)). replace (base + h + (i - h))%N with (base + i)%N in IH by lia. exact IH.
  Qed.
  Lemma stage_scanN : zscanN SrcO_zlib_zlib_uncompress3_fuzzer_repro_seg_bytes_003 64 (Z.to_N (PREAD_STAGE - 0x22000)) 65536 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.
  Lemma stage_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length SrcO_zlib_zlib_uncompress3_fuzzer_repro_seg_bytes_003) / 2) = 0x72000%N.
  Proof. vm_compute. reflexivity. Qed.
  Lemma stage_rw_bytes : forall n A, PREAD_STAGE <= A -> A + Z.of_nat n <= PREAD_STAGE + 65536 ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. induction n as [|n IH]; intros A HA HB; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b]. unfold PREAD_STAGE in HA, HB.
    assert (SB : segment_byte_at (seg_bytes SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003) (Z.to_N (A - 0x22000)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - 0x22000) <? 0x72000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - 0x22000)) with (Z.to_N (PREAD_STAGE - 0x22000) + Z.to_N (A - PREAD_STAGE))%N by (unfold PREAD_STAGE; lia).
      apply (zscanN_sound _ 64 _ 65536%N stage_scanN). unfold PREAD_STAGE. lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      destruct (Z.leb_spec0 0x10000 A); destruct (Z.leb_spec0 (A + 1) 0x14000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x14000 A); destruct (Z.leb_spec0 (A + 1) 0x21000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x21000 A); destruct (Z.leb_spec0 (A + 1) 0x22000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x22000 A); destruct (Z.leb_spec0 (A + 1) 0x94000); cbn [andb]; try lia. reflexivity. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress3_fuzzer_repro_segment_003)) with 0x22000 by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by (unfold PREAD_STAGE; lia). reflexivity.
  Qed.
  Lemma stage_init : STG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#$&Jp%1p%2p%3p'2g01J:g01APS10g00><S11g0066S12g006TS13Q!s%$g0079S14O1O1S15O1S16O1S17O1S18O1S19Q19g01JnS1:g003dS1;p,1mg02B3S1<g00CVS1=g01N?S1>g02CaS1?g02EDS1@f0O2g00DTS1AQ1>O1O3O4i202sjpB0120g02FoS1BQ18g009<Q17g00D6S1CO2S1DQ1@O3S1Eg02GNQ1@g02GmS1Fg00;bS1GQ!uB'!s%C!uO$H!u`%IO1!s$7S1JO1S1Kg01B0S1Lg00WNS1MQ1JQ1Mg00W4S1NQ1Mf0g00WlS1OQ1KO1S1PO3i211z!uJ$1Q1LQ!s\'Q!sW$Q1Jf0O3!sE%g01EGS1Q!s>%O2S1RQ1Pg02HMS1SQ1Jg012dS1Tp,2rcO1g001fS1Ug00ZVS1VQ!ulN!s%?g00^gS1WQ!s%93Q!sA<!s%5!yY&X!vw9O1S1Y!sA;!s$Mg014PS1Z!v6&O2Q1VQ!s5+!v5k!u^@!u<fO2O2S1[Q1Ag01kRS1\O1Q10Q1\!uX$m:S1]Q1M!s3%XS1^!s3&20dS1_g01nZS1`!sH'oES1ag01odS1bQ1bg020DS1cg021HS1d!zw$23`S1e!z-$!|d$fg025ES1gQ!s<&!zD$hO4g024CS1iO7g025lQ!t6&Q1cO2S1jg026Nf0f2Q1Qg01DGS1kg01DgS1lO2!{Q$kg027@f0f2O2Q1lO3dg027l!tJ%f!~]$S1mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!xV$C!tu$f0i257__arith!sD$5S1ni265ATOPR!s8$6O2O6Q1OQ1@!vW$HkS1oO6O3Q1Ng01BNS1pQ1@Q1KO3S1q!}e$pQ1K!s+$:Q!#58$!ye$W!y%-3!s51!s%+!s5%6!xO,S1r!xf7S1sQ1=Q1>Q1?f0Q1BQ18Q1Df0O3O2Q!#5u/71npB0127!ti1NQ1pf0!u,$!sE'Q!sE%O2g00XL!sx$!s~&!uT&tO2S1ug02JX!s>0vO6!sw%Q1u!s9&wQ1wg02K:S1x!wv$0!ta$p-0i282cspB1128S1y!#5&$!vy$L5S1z!sP-!sA$!s4%O1S1{g02L\p-0!s%%g02M:S1|O4S1}O4S1~!w6,O2Q1xQ11Q12Q1IO1S20O1S21g01e:Q18O1pB1000S22!tk$y!s5'3Q1NQ22O1S24Q1z!sC%!tq'Q1~O4S25!t6%O1!t2$0g01d;S26O1Q22Q23!sq'7!u5&2!x<$S28Q1z!sH%Q24Q25O4S29Q1:g02MXS2:!sR'Q27!si';!tQ$!s=+Q28Q29O4S2<g02NES2=Q2;Q!s4$O;S2>!sR09Q2>!t>'5Q2>!uB'~!s2$!w'-}g02P2!s1$|g02PcO3O4!s$&3Q1:O4Q1;g02QTS2?!t1+1;O2O8!{C$2?Q22!w=%O8Q1sQ2?!t;$sO2!zc+!z5$tO2S2@!z],!sD-u!sD&A!sD-2:!sD$!ty%!s-'i291l!yT$9S2Bi2:1a!s4$:S2C!vM$>Q2B!wA$!s[$z!sf3Q1{Q1{O4S2DO4S2EQ2=Q2CQ2E!v5$!sc$2D!vA-!s^-g02R@S2F!zS,!vB'=!sI%2@Q2A!u,$pQ19Q1>i2;2b!{R%;S2G!s/$7S2H!tf$pQ2G!|E%!tw&9!ue$NQ19O1!u8'O4S2IO4S2J!tw$HQ2J!tk$!sc$2I!s2$!s^+!tR$F!s^&!th%!w?%ug02Ro!~V+!||$SZ!tH&uQ1Kf0O6Q1tQ1t!x'$9!wT$O:!wS'!s-+!xo%!s9/O2O:O;i2<5lemmapB012<f0g02TI!#5T's!t#$1Q1UQ1VQ1sg005LS2KQ20f0O2S2LO2g011_S2MQ2Lg00;ES2N!s_$OQ1u!#;/$!sJ$^]S2O!#3q&p!sx+Q!ss%2O2S2PO2S2QQ2MQ2PQ!sl'f0O1O2S2RO2O2!#5H$f0!v;$vO6!sm3!sP$SO2!sj$S!sj'!s~$TO2O2Q2O!{H$P!s+$!sb13O2S2U!sb&U!sb%!u[%V!tI+1f0Q1JQ1S!s+$!#Bz&Q1[Q1o!#Ck&!#9h$Q1JO3S2Wg02V7S2X!t<34O2S2YO2S2Z!t?$YQ2TO2S2[O2Q1UQ!s<,N!w=$2V^S2\!#;F&S2]!vv%S2^g02W;!sV$[!s\2Q1Mf0i2=1x!u2$=Q1MQ!sj$f0!uE&=S2_Q1JO1S2`O1S2aO2S2bO2g02Wd!st$ZQ1Qp-0Q2ZO2Q1N!s1%Q2ZO3eO3g02XJS2c!um$MQ2M!t@$!t;&!s4$!#?_$XoQ2Mf1f0O2O1i2>1y!sJ$>!sP'YQ2YQ!#G1$2YO2Q2TQ2bg02Y!si&!s%02N!t4/!s19!sJ$!s%$Q!tP%Z3!t[+ZVQ2N!t[&4O2i2?1m!s]$?!#<=&s!s%$!#Hh$sO2Q1PQ2ag02[:S2d!zz$!t]+O!s%$!t]9p!sj'!{%&!s>'KQ2`Q2d!sA$!sr+F!sa0OQ2_g02[_!y}$JQ1RO<S2eO<OBO<O6f2O4Q2^Q2XQ1q!z522]O3S2fQ2c!t+'!#4W&O!#;U+pQ1pg02\L!sc+f1!sI$!tx$3!sZ%!vB$3g02\i!vM&3!w}01@!{R,Q!tQ-O2!uZ'eO<S2gf7O4S2hQ2fg01iES2i!s[&!#CU$!s['S2jg02]L!{J,kg02]n!{t$M!s<'!u#&2]!|n$!|:%1V!vB$C!sD0CO3!|/%l!s5$MQ1ni2@2z3pB212@i2A2H!s2%Ai2B4cstr!s4$BS2mi2C2E0!s5$Ci2D3Ha!s3%Di2E7PSTAGE!#E:$E!#E@-UQ!#4j2!u<$nO2O2p,4NONEf3!#3;32WQ!v:$Q!v5'2jQ2kQ!u,,MQ1AQ!#J=1l\Q1M!#5C$oQ!#J:'1n6S2p!#H}+aQ1b!s%$cg02@DS2q!sB7Q1_!s=9!z`%!#J9$sO2S2rQ1gg022!|Z%4O2S2sO4Q1iO7!skA2sg02ALS2tg02;a!s9$rQ1hO3S2u!sh&O7S2vg024cS2wQ1bO1Q!t~^!#OkIWQ!#Uc$!s$;S2xO2Q1gQ!u_LQ2t!tRR!tX+!s+%5!tF%y!te?!sI%zO2!vZ+O8Q1jQ1m!#Ma$!#MU$!#ML$i2F4__x1!}k$F!tg$!#:#%f0O2Q2Mf0Q!zb%S2{!sB&2xf1!sB%1Q!t5$2!#FW$pB112Ff0!#:a%:O2S2|f7O!t?%5!|h%!|b%!|Z%!|Q%!|9/!{fS!#JT'!s%%!{u6Q!{i,Q!{d9Q2vQ!yjAg02^HS2}!sd9!sY;@hS2~!sB7f3O6!y?QW!x|4!#Pe'!#PU3S30!s,%1!xo/6!|=;!uLP!|kZ!#Rb-!#Rq1!sG%!#[Y5S32!s953!|}3!w#:4O6!uj~!ujK3Q!u:74!u:J5!u:~!u:DW!wc-!#W}73Q!#42-S35O1S3!#X-%S37!uk38!ukJ6!uk~!ukG!s+$!u5%S39!u8/:!u8J7!u8%g02^l!sG7O5!}F$7!#7=@!#75$i2G4__p!#7C$Gi2H4__p!#DW$Hi2I4__p!#BR$Ii2J4__p!s^%Ji2K4__p5!s4$K!#5z5!#7q%Uf!#7l%31!#ND$2_PS3;!#7t$!sH%Q1VQ33f1O2f3O2Q!sC64!sC$4!sC98!sC$5!sC9:!sC$6!sC-g01jRS3<!#L+$!#9P2!s+$!#Ss$H!s+$I!s+$J!s+$Kf0Q2MQ2|!xB9!s5+36!zZ1!s$&2!sc73Q!xr/!sJ;!#5%/!s\%5!yL'=!t7I!sh-!sY8!#l>'!#8&$Q2|O2Q2|f7O7!#<JLg02_mg02aQQ2UO2eO3i2L2Ha!sD$L!s+'0!s+':g02cCQ1KQ1s!#=,7XQ1qQ2fQ2gf3O4S3>!#E}>!#='1!#i4%!#=0'!#;T@r!}0$r!#BB'!|B9!#SF%1sO2f0!v5M!s]$<!s]$e!#qK0VQ2VQ2n!#U2&!u{7!uk~u!uk$u!ukF2n!tt$!ukQP!#WL9!uK,m!s]5O2S3?O!vQ$2TQ2N!vW$JO2O2eO4!v>~!v>61f!y'MC!y'V!#jr-VQ2Rg01Rk!}l'!#tx$3@!s6$IO1S3AO2S3B!#\p&!y^6!sC+!y^Tg01ijQ3@Q3A!#3D$1CQ3@!~t&C!s<0B!#6/,000!sH'@O2S3CQ3<g01jn!sq%f1O3pB0!sR$012LQ!sG$!sX'!so/12L!{1fg02>O!#<g+!u7$20O3!{FI3B!x-,i2M6__sat4!s6$Mi2N!s6%!xH%N!xNIPQ!{0%uQ1vO6O8O2i2O1H!sE$OQ1@f0O6i2P1!sW%P!#rR-<!#iV,@Q1EO!#qP/eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma trun_cells0_init : trun_cells0 m.
  Proof.
    unfold trun_cells0, PINIT_FLAG, PGOT_FUZZ_INIT, PFUZZ_INIT, PGOT_ZALLOC, PZCALLOC, PZCFREE, wz.
    pimg_chunk0 NONE m 0x32f30 [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C1 (Z_to_bv 8 0)] H1.   (* [comment removed for export] *)
    pimg_chunk0 NONE m 0x21c78 [C8 (Z_to_bv 64 0)] H2.
    pimg_chunk0 NONE m 0x21c10 [C8 (Z_to_bv 64 0x147d0); C8 (Z_to_bv 64 0x14844)] H3.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    (* [comment removed for export] *)
    apply atx_cells0_init. intros a Ha. unfold atx_addr, PATX, PATX_N, PAEF_INCB in Ha. apply NONE; [lia| unfold pcrt_written; cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma dso_cell_init : rw_cells psegs m 0x22cc8 [C8 (Z_to_bv 64 0x22cc8)].
  Proof. pimg_chunk0 NONE m 0x22cc8 [C8 (Z_to_bv 64 0x22cc8)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma empty_cells_init : rw_cells psegs m PEMPTY [CB 16 (repeat (Z_to_bv 8 0) 16)].
  Proof. unfold PEMPTY. pimg_chunk0 NONE m 0x32f40 [CB 16 (repeat (Z_to_bv 8 0) 16)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma stderr_file0_init : stderr_file0 m.
  Proof.
    unfold stderr_file0, file_cells, wz.
    pimg_chunk0 NONE m 0x22cf0%Z (file_cells (Z_to_bv 64 5) 0 0 0 0x1b63c 0x936f8 0 2 (Z_to_bv 64 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)) H.
    unfold file_cells in H. exact H.
  Qed.
End InitFacts.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma le4_of_bytes : forall b0 b1 b2 b3 : byte, exists w : word, le4 w = [b0; b1; b2; b3].
Proof.
  intros b0 b1 b2 b3.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  set (v := bv_unsigned b0 + 2^8 * bv_unsigned b1 + 2^16 * bv_unsigned b2 + 2^24 * bv_unsigned b3).
  exists (Z_to_bv 64 v). unfold le4. rewrite Z_to_bv_unsigned.
  assert (HV : 0 <= v < 2^32) by (subst v; lia).
  replace (bv_wrap 64 v) with v by (unfold bv_wrap, bv_modulus; rewrite Z.mod_small; [reflexivity|]; cbn; lia).
  cbn [Z_to_le_bytes]. rewrite !Z.shiftr_shiftr by lia. cbn [Z.add].
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (E0 : Z_to_bv 8 v = b0).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E1 : Z_to_bv 8 (v / 2^8) = b1).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E2 : Z_to_bv 8 (v / 2^16) = b2).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E3 : Z_to_bv 8 (v / 2^24) = b3).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  rewrite E0, E1, E2, E3. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma libc_head_byte : forall (m : mem) (a : Z), 0x932b8 <= a < 0x932c0 ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof.
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = 0x932b8 \/ a = 0x932b9 \/ a = 0x932ba \/ a = 0x932bb \/ a = 0x932bc \/ a = 0x932bd \/ a = 0x932be \/ a = 0x932bf) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute; discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m 0x932b8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _).
  destruct MREP as (_ & _ & (_ & NL & _) & _).
  destruct (libc_head_byte m 0x932b8 ltac:(lia)) as (b0 & R0 & W0).
  destruct (libc_head_byte m 0x932b9 ltac:(lia)) as (b1 & R1 & W1).
  destruct (libc_head_byte m 0x932ba ltac:(lia)) as (b2 & R2 & W2).
  destruct (libc_head_byte m 0x932bc ltac:(lia)) as (b4 & R4 & W4).
  destruct (libc_head_byte m 0x932bd ltac:(lia)) as (b5 & R5 & W5).
  destruct (libc_head_byte m 0x932be ltac:(lia)) as (b6 & R6 & W6).
  destruct (libc_head_byte m 0x932bf ltac:(lia)) as (b7 & R7 & W7).
  destruct (le4_of_bytes b4 b5 b6 b7) as [tm1 Htm].
  destruct NL as [[_ NLB] NLW]. unfold RNEED_LOCKS in NLB, NLW.
  pose proof (proj2 (proj2 NLB) 0%nat ltac:(cbn; lia)) as R3. cbn [cells_bytes cbytes app nth_error b8 MallocRep.b8] in R3.
  pose proof (proj2 (proj2 NLW) 0 ltac:(cbn; lia)) as W3.
  exists b0, b1, b2, tm1. split; [split|].
  - cbn. repeat split; exact I.
  - cbn [cells_bytes cbytes app]. rewrite Htm. cbn [app]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn [length] in Hi.
    destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
    + exact R0. + exact R1. + exact R2.
    + replace (0x932b8 + 3) with (0x932bb + Z.of_nat 0) by lia. exact R3.
    + exact R4. + exact R5. + exact R6. + exact R7.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|].
    intros i Hi.
    assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbn [Z.add].
    + exact W0. + exact W1. + exact W2.
    + replace (0x932b8 + 3) with (0x932bb + 0) by lia. exact W3.
    + exact W4. + exact W5. + exact W6. + exact W7.
Qed.

(* [comment removed for export] *)
Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in G1, G2. split; [exact G1| exact G2].
Qed.
End CANSEC2.
