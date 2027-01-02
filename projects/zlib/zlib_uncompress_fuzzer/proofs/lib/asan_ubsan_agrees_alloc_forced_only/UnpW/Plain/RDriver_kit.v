(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RDriver_kit () := KReplay.lz_vm "#$VCC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5Plain;RDriver_kit<stack_piecesI47Corelib4Init5Logic3and00C9!tdx3Lib3Mem8bytes_at!ut~!ut&4PImg5psegsC45stdpp9bitvector;definitions;bv_unsignedK!v8+7Numbers7BinNums1N02!sD=8positive!sKI3!w,~3Mem3le8!ukA7Z_to_bv!tW~7InitMem4argcC56Stdlib6ZArith6BinInt1Z3ad!w<?Z02!vJ~3Arr4u64sC!{x19Datatypes3appI!vh@2bv!|E~!ve,9argv_ptrs!t;~8RunConst6RL_top!t9~!t9+9RL_execfnK!wL;4list!|i?1Z01!sdB1!wj~!wj,uxv_addr!#56~!#56$9Startup_B5pauxv!wq~!wq+5RL_la!~&<4of_N!#8$~!#8$,9p_init_pc!{u~!{u0gid!yY~!yY'8rnd!yX%4ELinuxProcessSemantics?!s<2;StackLayout7la_rseq!tv~!tv+xfn_base!|e~!|e+rnd_bytes!#Ak~!#Ak&M!sE$Tree8r!~-$ok!#C2~!#C248pimg_end!#C-72eq00I!#5`>0!}W<6of_nat!#;4;6length!ue~!ue&7!#4k%4pimg!t}<2le!w@~!w@6;str!{;$_lo!#@@<mul!#Am~!#Am&envc!#D{F!#:w~!#:w&8!v7'!t:~!t:'7geom_ok!#5WJ5State<sp_window_hi!tt~!tt'!yA,g!v3~!v3+8head_len!uQ~!uQ+!t:'_eq!#9|V:auxv_count!yE~!yE,ap!v7~!v7/6lsb_!#<L~!#<L'3lsb!wAK3Run?total_arg!#;n%!tq~!tq&F!tA2_nonneg!#Q,@D!#Sr,_in_range!#8N=t!suA:bv_modulu!uh{6Common7RunDraw:atop!u+&!#EM~!#EM%4ATOP!#=D+5Lists7ListDef3map!}UW?la_sysinfo_eh!#E?X;cw_l1i_size!sfW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszI!#Tb@0C!#G$68eq_ind_r!sd<3na!sc0!|G2nthK!sa@1!sEA2!u,=bool00K!sFA!t,3!#IO+1!s`B!#^Kz6!#Lc$9!s,%Rep2wzC4!#7=%!v\%4List:!#J?$_map!#NI~!#NI4:!#NI$list!v[:x01!#MF9x!#`-~b4Step8rw_cells!#XL~!#XL,:RAUXV_CELLI!uQ}5Cells4cell00K!t6~!t6-1!#<F~!#<F&6SECRET!#OI<pow!y}83and01!#4D75proj2!xn~!xn&=!{|&_iface5RHEAP!vRz4Spec6PState7ps_ini!#IH~5Image9reservedZ!#5B~oc<!s,%Blocks5blockC<!#5%~!#5%$!#Vk+7CANSEC29InitFacts9heap!w+~!w+$6M!x>$C!#r_%_!#H`,!{>86!#<\$!#Q-~!#Q-&draw_canary!t=~!t=1secre!#Q^~!#Q^&?!#cK'_splitI!#AtI<Mem!|#$Type7Segment!#a8-!#`R2option!#}a~b3Mem<!#}a&_app!t:~3Mem!#?]&le8!#7Z<sub!sC34Znat5Nat2Z9i!#QX'!sh;>pow_po!sN'!#?474True!#e8=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!vJ$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!#iF3!#F[,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!spG4!sIE!#Ir=!v=$!sF=!~Q'!t}J3!wm<8B!v;&!sH6!zz-CZ!sT$Checker_sound!sXA=!sX0C!zR<4findK!sq@!|G03!uhD5Psatz!v98!s{;2!s{K6!s{N!y:F3!sIE5!tiK!z-?3P!#Q:0!#sI5!tYF7!tYK!u&L!sx7!~>35!sJF3!{mI5!#Nj~!#Nj,;PREAD_STAGE!#M[~!#M[,5!#<~y!#wc%!#d;&P!uJ$_LEN!#Ya:6repeat!#=-=3inj!#zN<to_n!se;Z2Nat2!$&s{!ub1<!ub,_Z!#Xh6=!u`%_!#|0%!|k,Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#Ke~!#Ke'!#]X%_image!#CQ6;Zify!tm&7rew_iff!$%\=ax!sjB9and!{]%!sOB6eq!t:$!sLA5mkrel!#Qz78iff!y{$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#3,,!t~<app!so?@!$0}$_!#5\$_eq!uS87iff_sym!#6c=7inj!wt@8max_spec!#dq8or!#JIG!#=WF!#e{85False!#Qj~b5Frame7outside!$4Q~!$4Q0<pcrt_written!#\P~!#\PF>stage_rw!#W0$".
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
  Hypothesis LIBC1 : rw_cells psegs m 0x93238 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m 0x93240 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m 0x21c30 [C8 (Z_to_bv 64 0x93218)].
  Hypothesis GUARD : rw_cells psegs m 0x93218 [C8 CAN].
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
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#+3`p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,2rlp,3sp0p,4argvp,4envpp,3uidp,2hwp,4drawp,1mp,3IMGp,3ROKO:g001kS10g002FS11g003nS12p,1mg005[S13g006ES14g006cS15Q!s%1g007HS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!tq%O2S1=g007mS1>g009PS1?Q1<g00:6S1@!u9&O1O2O1O4S1AQ10Q11Q!tb+;^S1BQ!sk$<;S1CQ!t=%DO2g00<YS1Eg00>=S1Fg00>ZS1GQ1<O1S1Hg00?=g00@jS1I!vU$O1!vQ1g00BUS1J!sC&O4g00DCS1KQ1HQ!tv'DcS1LO2S1Mg00EAS1NQ1HO1S1OO3S1PO3!u/%Q!u/3Ea!wl7O3S1RQ!u'$GNS1Sg00I@S1T!tn+2hw!tI+Jjg00KHO1O2S1U!xO%g00M9S1V!sW&!sR+NdS1Wg00PPQ!st+O1S1X!tT84S1YO2!sc+QLQ!vA:Q!v<-O2S1ZO7S1[!ui%\!uf,Q1Yg00S8S1]!z;&!sI%^O2S1_O2S1`O2!v@$AQ1`g00Tep,2rc!sb%=O3S1af!sD&!sM$QQ1_Q!s:%!s1%0Q1\Q1^!s:&\Q1^g00V\!{uP!{k$8Q!{f$XSS1bg00XmS1cQ!yy'YKS1dg00YkS1eQ1GQ14!z/$O1S1fg00ZK!t?NO7O2S1gO1S1hO2Q13Q1<!w-,O2S1iO3S1jg00\:S1kQ1iQ1CQ!}%4!s%~!s%3;O1!uc%l!s/'m!s/%!s$3S1n!s?9!s$?S1oO2S1p!xy&jQ1p!x>&jQ1pg00\V!v}?ROKO5Q1k!wt$!ww&^PS1qQ1D!s7$!#3U+g00^m!{S'!w1$rO2O2!v}/g00`US1sQ!s%&5Q!#5'&tO1S1uO1S1vO1S1w!u5&2g00a:!|7GS1xO2!u#%!z'%bfS1yQ!}B'!siF6S1z!u`$ig00dQO2S1{!vT&zQ1{!vT&zQ1{g00eL!t%Nf1O7!vb'=g00g;S1|!sf$!#4U2}O2S1~Q1x!up$hg!sK6Q1bQ1cQ1}!wY'BQ!wT,r!w4$s!vu'20O2O2S21!sI$CQ19O1S22Q!|~$jVS23Q1XO1S24O1S25!wu%dg00kU!tE22S26O1S27O2Q22O2O3g00m@!vk<!tu&g00nj!sK=S28!u<+g010QS29!yf+Q!s2$!yd'Q1dQ1eQ1f!sf-2S2:O1S2;!y|&6O1!th%11MS2<!sp,1kQ1LQ!t&-O2Q!sF$!t+%!sF/!t>'g013GQ!#<B+!xv$!sM$1=!sD$4:S2=!x>$14VQ1<!tJ$2g015?p,2rcO1!sY'!#3ejs!s%:!sA>!s%5!y/&>O1S2?O1S2@!#3<72A!s=7!s$QS2Bg0170S2C!v0&O2Q1kQ!s5+!v9~!v9&sQ!u?gO2S2D!xJ$8YS2EQ1H!}8$3!xd$Q1KQ1Hg0195!#>D/2F!s@+:9g01;9!sE1GO1S2H!sJ+<6Q!s9%I!s9+=!s9'J!s9+>!s9'K!s9+?!s9'L!s9+@5!s9&M!s9+A4!s9&N!s9+B3!s9&O!s9+C2!tr1P!s@%!#AX%!#C%+!x#$m!v7%Q!s?4!wY+!s/+!z3&RO1S2SO1S2T!vw,U!sf:!xM2l!w[7V!sb<!{G%WO1S2X!sT'Y!sT7tO1S2Z!sG%[!sG'M!s/4!tt&!#?W$!s25Q!#DK,!s69!sp+ZQ1OO3S2\O3!s$R4S2]g01D5S2^Q1cO1g01DUS2_g01E3S2`Q1e!zW$F!s+$K!s+$!#8]$9!wG%a!s<%g01ERS2!#7G$1EnS2cf0Q1LO4!s\-!ve%ZO1S2d!sd%e!sD&!s_'FMS2fQ2cO1!sd5sQ!s\'g!s\/Q2fQ!sZ&O1S2h!tE8s!tE&i!sK%j!sg4hO1S2k!tC8!sZ&l!sZ4kO1S2m!u]:1uO1S2n!sb%o!sb4mO1S2p!t>8!sZ&q!sZ4pO1S2r!sZ5wO1S2s!sU4rO1S2t!t171v!t1%u!sZ4!zy$v!te8!|n$S2w!sZ4vO1S2x!sZ122!sM4xO1S2y!t%4!}x%z!sU4yO1S2{!u488O1S2|O1S2}!s]4{O1S2~!t[20!sM4~O1S30!t+57O1S31!sU330O1S32!sU5tO1S33!sU42O1S34!ua5>O1S35!sU44O1S36!sU2D!sM46O1S37!v08!u,$8O1S39!s]4!sB$:!s]5uO1S3;!sU4:O1S3<!u25SO1S3=!sU4<O1S3>!yG8RO1S3?O1S3@!s]4!v$$A!t45WO1S3B!sU4AO1S3C!t45vO1S3!vH5CO1S3E!t+5TO1S3F!s7'Y!s@-@O1S3G!so4EO1S3H!so+NQ1cO1!#6UE!s$h!#6s$g01FlS3IQ!#7G%Q1X!w,03?!}N$3J!uD-XO1S3!#=e$cQ!s/+1CQ1!xL$L!u@3S3M!s9'i201rn01120000!s'$!se'L!s/-!sf,S3N!s,%OO2Q2`!#Ji&df0O!#JA'!#NR'3PQ1dQ3I!sO$XQ!#7`%!s%'3H!#<u$S3Q!s,%RQ3Qi214rseq!tb$1!tb'!#Hd$i221npB0122Q1XQ3IQ3I!#Ws-RQ1EQ1SQ!#Z62!#Yz%Q!#Yu1Q1Wf0!#Y^8O2Q1ZO7O1O4S3S!t2/Wf1!sY9Q!#Y:03TQ1yf2!#PIM3U!#OG'Q1|f3!#Nt2O2Q1xO2S3V!w;'|f4!#OA4!#O8&!#Np$22Q1dQ23f4!#@Q$O2Q!#N?,S3W!x/+!#>85!#>'&!|0'cf7!#6f/e!|O32cO1!sJ2!#=R1h!sE2!#=01k!sE2!#<s1m!sE2!#<V1p!sE2!#<A1r!sE2!#<11t!sE2!#;t1v!sE2!#;_1x!sE2!#;W1y!sE2!#;G1{!sE2!#;/1~!sE2!#;#030!sE1!#:o132!sE2!#:_034!sE2!#:O036!sE1!#:G137!sd2!#:/03:!sE2!#9w03<!sE2!#9g03>!sE2!#9O03A!sE2!#9?03C!sE2!u02E!sE2!#8w'Wf5!#eT93!#72&!#9213H!sr+!#9&~!#9&:Q!#8}+f5Q!#8'+!#7~1!#7`$O2!#7O$!#7B,f5Q3RQ3Q!#6r832HLpB1123i242SB!s2$4i251G!s1$5i263RND!s3$6i274AUXW!s4$7f0!#7F`g01GLS3Y!wV;ZO2S3[!#7R,!#iS-3Z!#7:2]Q1yQ!st'!#7;H^!#7;-!sb$!#_W13_!#7?'!#;T&3_!#7,:Q3Y!#;1$a!#714bg01GlS3c!zC$!wg+R!#7]$pB0123!s+$4!s+$5!s+$6!s+$7!w+dHFS3d!w+;eO2S3f!w+-g!w+/e!w+3h!w+$d!w+Oi!w+1d!w+5j!w++k!w+'j!w+=!#PG$3l!w+5mQ!w#3Q!w#Gi281b!|-$801020101fEfDf:f8f7O5pB2128Q1eQ1HQ2E!t/$Hg01HfS3nQ3OO4O2g01JQ!s@%Q!s;'6!#<m0Hg01K0S3of0Q1XQ1Y!}e025O2S3!v+$qeQ3qg01LiS3r!sg$cg01MCS3s!#Dg'!s-'3s!#A`%3s!sP%Q10g01M]S3t!#uN'1OFS3uQ1Kg01Q8S3vg01R`S3wQ3nf3O1O1Q1NQ3vO1O3O4!#v3/f3Q1EQ3of2f1f0O3S3xO1S3y!sM2Q1Bf0Q1DO2S3zQ1>Q3ng01THS3{p!#`i%!wz$|O4S3}!#d#%!#`v,=O2S3~!#d?&=f3!#e#+Bf3!#i7&!vf&Q3xO2O1O2S40!w@$V3!x]$CQ1;O1S4!s@$2!sh,=Q3z!sv/0!yF$Q!sI/Lf0O2Q2=f0!s=$!s$%S43!s1'O2O2i293rnd!yI$9!yi&0O2i2:2vs!s4$:O2i2;2av!s4$;Q1RQ3r!wyHQ!wt+Q!wo$Q3vQ!we$Q1R!wf3S4!wB3RQ!wW'!vz%!vh-Q1RO2S45!ut+Q1RQ40!uu'!uX1!uQ3!uK%f1Q3r!u%6!tU6!yA%3!yA&46O1!te5!tZ2!xI246!xI%!toGQ1XQ!|/'!t_@2Q1X!t`%7!t`V7!t`EQ1Yg01VPS48!tT=1!~T'S49O1O4S4:!sP2BQ1Y!|S%4;Q!|:$4<!tuL9O2O1S4=O!{B3=Q4;!{e-Q1Y!{f6Q1Y!{g$Q1Y!{h0>!s/'?O2S4@!|}%kg01WF!}s$g01Y<g01ZgQ12O1Q!#l9/Ng01\RO1p,1mO4!{J:!#:F%R!#5b$!{M,g01^CO3Q48Q4:Q4@!#O{+3SQ3TQ3UQ3VQ!#LR2HQ3oQ2]f5Q3X!#AE223f5!#M?%3Q1b!}G$HO1S4AQ1FQ1!#k2%!t_&2aO2S4!#EK$HQ!#ks&!sC'eO2S4C!sC'!s`2gO2S4D!sC'I!sC1jO2S4E!sC'J!sC1lO2S4!t9'!#l2&!sC'oO2S4G!sC'L!sC1qO2S4!tV'!#lF&!sC'sO2S4!tV'!#lP&!sC'uO2S4!tV'!#lZ&!sC'wO2S4!tV'!#l]&!sC'!y-$!tV&!#lq42zO2S4!tX'!#lu12}O2S4!tX'!#lR120O2S4!tX'!#l3131O2S4!tX'!#kz133O2S4!t9'!#kv+!sC%5O2S4R!s:'!vB1!}+%S!sC939O2S4T!s:'!t|13;O2S4!#ln5!sF'=O2S4V!sF=@O2S4W!s:'!#m-2!sJ%BO2S4X!sJA!u8$Y!u8:FO2S4Z!ui1Wf6!#DC94[O2!sf1GO2S4\Q2\O3S4]!#L$B!s$g!}J&3IQ4Af6!t\1JO2S4^!s:1KO2S4_!s:&!s/+!sC&LO2S4`Q1O!t+'S4aQ1On010!s#$201!#^Z%!vY%PO3S4b!tU$!#Cw&!s+$?Q1<f0O2i2<1zpB012<S4!#YNAQ2]Q1LO4S4d!s@'!#YR7!sN,!sE+!#YV2!sI,f!s@'!#YZ2!sI,!sc+!#Y^2!sI,h!s@'!#Yb2!sI,i!s@'!#Yf2!sI,!tQ+!#Yj2!sI,k!s@'!#Yn2!sI,!tt+!#Yr2!sI,m!s@'!#Yv2!sI,n!s@'!#Yz2!sI,!ub+!#Y~2!sI,p!s@'!#Z&2!sI,!v,'!#Z-3!sI,r!sI'!#Z22!sI,!vP'!#Z63!sI,t!s@&!#Z:3!sI,!vs'!#Z>3!sI,v!sI'!#ZB2!sI,!w>'!#ZF3!sI,x!sI'!#ZJ2!sI,y!sI'!#ZN2!sI,!wa'!#ZR3!sI,{!sI'!#ZV&4[!s8'!#Z;2!s['!#i>/4|O3!s$~!s$&!#Z?46!#Z?C4O3i2=2LRpB112=!#Yr$!#Yl$!#Yg$!#Y`$!#YX'3\Q3]Q3^Q3`Q3b!#@{7Q3YQ3Z!#@|/3aO2O3Q2_Q!#@K%HQ1bQ4A!vZ$HQ!#@f4!#@[4!#@P4!#@E4!#@:4!#@/4!#?|4!#?q4!#?f4!#?[4!#?P6!#?E4!#?:4!#?/4!#>|4!#>q4!#>f4!#>[4!#>P4!#>E7!#>:7!#>/;!#=|;!#=q4!#=f'3!u++\!sJ'!sA'!#;l'!#;a44`Q!#;%$O!|@$}O3!s$~!s$-S4~!tP'!zE&f!#<i&!zD+!#@0%3Q1<Q2HO2O2S5!sK+D!sK7I!sK%!vL+E!sK7J!sK%!#@j&4F!sK7K!sK%3!sK'G!sK7L!sK%4!sK'H!sK7M!sK%5!sK'I!sK7N!sK%!#@p&4J!sK7O!sK%7!sK'K!sK7P!sK%8!sK'L!sK5!|K$!sM%9!sM'M!sr7Q!sK%:!sK'N!sK7U!sK%;!sK'O!sK7V!sK%<!sK'P!sK7Y!sK%=!sK'Q!sK7[!sK%>!sK'R!sK61!w:&?!sK'!}l'!s8,T!s]7!uA&@!sK'U!sK5!}v%!sN%!#6G'!#3Z&!s8,W!t,7!~&'!sd%!#6|&!~J+!s8,Y!t}4!~C>!t0/Z!t%%CQ!~#,S5DO!}BC5E!s,%F!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%!#~n$5O!s,%P!s,%Q!s,%R!s,%SO!t=+pB0128!#:5&H!u;$bQ4AQ!~q4!#:84f0Q!sq=I!sqP!#;'4f0Q!t}%!t/;J!t/b!#<44f0Q!vG%!tE?K!tEt!#=S4f0Q!x#%!t[CL!t[~!t['!#?04f0Q5O!tm9!tq5M!tq~!tq=!#@{4f0Q!|%%!u/KN!u/~!u/O!#C+4f0Q!~K%!uEOOQ!uE~!uE`!#EK4f0Q!#5'$!s$E!u[1PQ!u[~!u[r!#H$4f0Q!#7y$!s$I!uq/!#HQ%!us~!us~!us$!#Ju4f0Q!#;/$!s$M!x|1QQ!v/~!v/~!v/;!#M~6f0Q!#>S$!s$Q!vG1UQ!vG~!vG~!vGO!#QG4f0Q!#B5$!s$U!v]1VQ!v]~!v]~!v]a!#T~4f0Q!#F,$!s$Y!vs1YQ!vs~!vs~!vss!#Xs4f0Q!#J;$!s$]!w11[Q!w1~!w1~!w1~!w1&!#\~4f0Q!#N_$!s$a!wG01!#GJ~!#GJN!#aG~!#aG|!#]B+S!s73!#VW&!#VD4!#V-F!#UlEf0Q!#U%D!s$e!yE1!#=E~!#=E~!#=E`!#gf~!#gf2!yX,!yFrQ1M!yG&S5T!xL'S5UO3!s$w!#J@0!#ib$!yP~!yP~!yP~!yPq!#n84!yb,V!s7+!x_~!x_+!#nm-!xc~!xc~!xc~!xc~!xc$!#suL!y5,X!s7+!~y,!s$y!y=1ZQ!y6~!y6~!y6~!y6~!y6S!#z,xf0Q!#yU~!#yU0!z/+3c!y{%O2Q5Cg01`MS5VQ1ZO1S5WO6Q5BQ5V!#qQ,1S5XO6Q5AQ5V!#rJ%1O6Q5@!sM$UO1S5YO6Q5?!s6$MO1S5ZO6Q5>Q5VQ2[O1S5[O6Q5=!s6$YO1S5\O6Q5<!s6$VO1S5]O6Q5;!s6$!sv$^O6Q5:!s6$QO1S5_O6Q59!tN$2hw!tM%8!sE$PO1S5`O6Q57!s6$OO1S5aO6Q56!s6$NO1S5bO6Q55!s6$!tm$cO6Q54!s6$LO1S5dO6Q53!s6$KO1S5eO6Q52!s6$JO1S5fO6Q51!s6$IO1S5gO6Q50!s6$HO1S5hO6!#w80F!#s{$i!sI$FO1S5j!$W\$!$G91!~?~!~?~!~?~!~?~!~?~!~?-!$CJ~!$CJ34aQ!$B'2!$Ak:!$AZ4!$AD4!$A34!$@z4!$@i4!$@X4!$@G4!$@64!$?}4!$?l4!$?[4!$?J4!$?94!$?$4!$>o4!$>^4!$>M4!$><4!$>'4!$=r4!$=a4!$=P4!$=?4!$=-43ZQ!$<Z~!$<Z4M!$<7,epB012=!s+$!#9+$!$j\63gQ3hQ3iQ3kQ3mQ!$<08dQ3e!$<00l!$<0~!$<0~!$<0~!$<0~!$<0~!$<0Cf!s8'!$<0,!$;d+!s$~!s$$S5k!tN'!yn&!$;Y4!$;F4!$;34!$:x4!$:e4!$:R4!$:?4!$:+4!$9q4!$9^4!$9I4!$964!$8{4!$8h4!$8U4!$8B4!$8/F!#`V{!$7D6!yW45C!$B=-5lO!xrDm!s,%n!s,%o!s,%p!s,%q!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{O!t=+!#lC0!$71,!zI4!#594f0Q!sq=I!sqP!#6+4f0Q!t}%!t/;J!t/b!#754f0Q!vG%!tE?K!tEt!#8T4f0Q!x#%!t[CL!t[~!t['!#:14f0Q!yu%!tqGM!tq~!tq=!#;|4f0Q!|%%!u/KN!u/~!u/O!#>,4f0Q!~K%!uEO!$71,!uE~!uEW!$718t!uWEO!u[4!$71,!u[~!u[i!$718s!uiE!s$'!uq/!$711!us~!us{!$718r!u}E!s$/!x|1!$71,!v/~!v/~!v/2!$71:q!v7E!s$3!vG1!#xj,!vG~!vG~!vGF!$718p!vIE!s$7!v]1!$71,!v]~!v]~!v]X!$718o!v[E!s$;!vs1!$71,!vs~!vs~!vsj!$718n!vmE!s$?!w11!$71,!w1~!w1~!w1|!$718m!w#E!s$C!wG01!#GJ~!#GJN!#\H~!#\H|!$71~!$71F!#U%C!s$e!yE1!#=E~!#=E~!#=E`!$71~!$71~!$714!yG$S5!#jN'S5!#|Dy!#J@0!$710!yP~!yP~!yP~!yPi!$71I!x_~!x_'!$716!xc~!xc~!xc~!xc{!$71a!#vI~!y=4!$71,!y6~!y6~!y6~!y6~!y6J!#u-xf0!#u,~!#u,1!z/+!$71$5kO2Q5CQ!$6|'!$6m:!$6e&!$6]&!$6U&!$6M&!$6E&!$6=&!$659!$6,&!$5}&!$5u&!$5m&!$5e&!$5]&!$5U&!$5M&hO6Q5iQ!$5&~!$5&~!$5&~!$5&~!$5&~!$5&=f!$5&~!$5&41O!$5&~!$5&~!$5&~!$5&~!$5&~!$5&0e!$5&~!$5&4!%JN%!$5/R!%t_1FfEf;f9f8f1O6!%ta&!#5L$[!$5<%!%s|&3e!s@,49O3g01bCS5~!s9'A!%i52f0O1O4i2>1l!tJ$>fF!%jv&!sx$f0O6i2?2H1!tG$?Q48Q4<Q4?Q5~Q2^Q1fO1S60!%yB-Q6!%iq/Yf0O!uZ%>fD!v6$fQ1>!$F+$g01b_!%y{+2S61O1S62!sG/dNS63!sJ-O1S64O3S65g01f=!s@,6!tD0Q65O4Q2^g01h0S66O1!%wN$ho!u&$pB1000S67Q1cQ60!u&$0Q11f4f3f2!tu%!%oS$!%uf&f5!sB%O4!s3&!%to%!&\K%f2!%mc$f1O4O2!t,'8!s|/f1!sb%4f3Q1Bf!&]/+f!&p_$2f0!&9y$!t:&!tT&2f!%r{$69!s|%Q69!s|&6!sN%!s|%6f5Q1Bf4!s|,3!s|&2!t`,g01iQ!t\'f0O5f1n20!%^j&!%R3$000i2@3bs!%oi$@i2A3bs1!s3$Ai2B1a!s1$Bi2C1m!s1$Ci2D4seg!%v&$DQ2^Q!w7$!v|/68pB112@!s+$A!s+$!&,i$C!s+$Df0!x&/2Q64f!xA$!yb1Q62O4S6:!%pj4!&`r&62O2S6;O1O2Q64O4S6<!%os$6:Q6<Q4<f!s1'5~Q2`Q6;Q2`!su6!|#$!si%!uL$2f0Q2vg01k=Q61!z,3!tR'2v!s\+Q2_!ut$!zz,!~p$!sZ+4;!%|<$!t7$1!t4&<!&0H/!sI'!sk/!sS%eQ!%|m'p,4HSECO6i2E1R!}\$E!sr$Ei2F2_H!s2$F!x\$2n201!xZ+!s/&!sX$!#3]$?!s2%!u0&3p!u#$!%tS>f0O!%v<+!%sW%!u>%Q48!%zK0!&+S$!&h='B!wx&6!%hq&O2S6=O1S6>!s@/e!&gh$6?O1S6@O2Q!&hf$O2S6AO2S6B!tb,6A!t,&3!sX$C!tf&S6D!tT/g01lgS6EQ1~!%oM$6FQ1D!sx%G!ss-F!%vH+S6H!%vK+6FO2S6IQ2=Q6F!sE&JO2S6KO2S6LO2S6MO2S6NO2g01mDS6OQ1gO1S6P!%w5&hO2S6QQ6OQ!ug%R!t%'>O2S6SQ6OQ2:O1S6T!s?&2;O2S6U!sX$!v#$V!sX'@O2S6W!sX$4O1S6X!sX'5O2S6Y!s?$6O1S6Z!s?'7O2S6[Q6O!$GK'f7Q1XQ6FO3O2S6\O1S6]!ty'dQ6\!#7>$^g01miQ3PQ4!s6$_Q2=Q1LQ3P!&ep$1L!s?$!s<&42!#3w&!#5_&`!sK&3PO2S6ag01nQS6bg01nm!s|%f1O3pB!#4+$G2H!#3k$GS6cQ6aQ6b!t3'!t$/!sF$d!zd$c!%z2$oQS6e!&&p$6eO1g020=S6fQ1cg020[S6gQ1cf!w|$hf1g0219S6i!%b<$4g021WS6j!s5$g0225S6kg022YS6l!s;'3DS6mg023cS6nQ6ng024CS6og024cS6pQ!sQ&Q6mQ!sG$Q!sB$5GS6q!tU%62S6!&$j$6O2S6sg026US6tg027<S6uQ1cQ!sG&!&Mh%2S6vg027_S6w!s>$CQ1nO1S6xO2S6y!%|B$28BS6zO7g028bS6{Q6nO1Q!t_9Q!tZ$Q!tJ$9DS6|Q6vO4Q6zO7O8g029k!s\,oO2S6}g02:Mf0f2Q3cQ3IQ3YO2Q1bQ3Ig02;?f0f2O2Q3YO3dg02;k!tu$L!#:X&~i2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$Ji2K4__x!#9j$Ki2L4__x!#3`$L!x]'bQ1cf0Q6Ef1Q6x!%~8$kf1f!y71K!s+$Lf0Q1=!&$Q+p,5HATOPO3i2M7__arith!tI$Mi2N6__sat!#5i$Ni2O!s6%7!s6$Oi2P5cstr!&8J$Pi2Q!s5$4!s5$Qi2R!s5$3!s5$Ri2S!s5$2!s5$Si2T!s5$!#B&$Ti2U!s5$!#7%$Ui2V4cstr!s4$VQ48Q6BQ6NQ6PQ6QQ6RQ6SQ6TQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6]Q6^Q6_Q6`Q6cQ!{{,cQ1KQ6eg02<Jg02=6S70Q1cQ2cO2S71g02=_S72g02>KS73Q1cQ71Q!s/&!sP%kO2S74!s4'hO2S75O3O3g02?4S76O2O2Q1N!}#$O3!}1'Q!}+$Q6hf1Q!}+%3O2O4Q!|m&Q6k!zW9!zn@!{d%LO2S77Q6|!|5'!&m>%2S78!{+&Q!{f+!t5V!t&&v!sr4!|ZAQ6|g02?`S79Q!|k'@CS7:!u1-DO2S7;Q!sH%!sN&vQ78O3!sH&20O2S7<O3O3S7=O3S7>!}O+O8Q6}Q6~!|S%!|G%!|>%!|6%!|-%i2W4__x!#J{$WQ!xv,kQ1Lf2O2S7?Q7?Q1kf2!#E]%!#=++f3f4!#<T,!#7l0!|_/!s+$Wf0Q6@Q6>Q1=f6f8!&AG%M!|H%!|>%!|5%!|+%!{{%!{r%!{i%!{`%!{X-DQ6M!{Xd!s%;KQ6eQ72!{E1vO2S7@!s:1tO2S7A!s:1rO2S7B!s:1pO2S7C!s:%g02@fS7D!s1%AO!s-%B0!zZ+E!s\'mO2S7FO3!sr'D!s+$EQ74!s:,5!t71!&o_%2S7GQ71O3S7!%`W$7!%I&,Q76!}??!s+5!}L$;O2f;Q!#;J'f4!s>&7O2S7JO4f2!sU05O2S7Kf;!s5&9O2O4O4f!t42!st%!sL+8O2S7LO4f3!sr06O2S7M!sL+:!sr%!#3&a!~w/3?O2S7N!|O&S7O!~ug!#3y$9O2S7P!t$+Q!t$l2!u&$R!t$+S!t$mWO2S7T!t$+U!t$`!u~&uO2S7VQ6t!#5&/!s+&TQ7RO3Q7P!#55'1!'0:+!tV+W!tVf2SO2S7X!tV:=Q!#7'-22O2S7Y!u8'!{O$Z!|O%NO3Q7Y!tj+!wAa!#8T%Q7XO3!wL$!#C`$!#Cf,2ZO2S7[Q7;O3Q7V!tFj[!t;$!w5%oO2S7\!#:gO!vR&>!vR&7;!v[03PO2S7]Q!vP%!uO$g02BN!sQ$]Q1<O3S7^!#:Q,!s$/!#:]F!#:U$i2X4__x!#Rs$Xi2Y4__x!#^b$Yi2Z4__x!#^j$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x9!s4$]i2^5__x10!s5$^i2_!s5$!#E;$_Q!#95DkQ1L!#5n$_!s3&;O2S7`Q!s%%!#Eh$9!#R=&Bf<f=O2f>O!'8q/!sM&;!sM+!#<m/6!t-%a!#<p%!&X+$f8O2O2f<!&Wu'!#Q[$f6!s9$6EQ6Ef:Q1DO2f;!s\%kf;!xj$!#R+%1Bf8!t509f:!#=|'S7bO!#>B'qQ3P!sk%!#R[%!#>>1!s+G!#>b1!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_f0Q2;!';X-!'<+-Q27Q1}Q28Q1iQ25!#?d+4f7f>f?f@fAfBfIOC!#?pcGQ6L!#?po!#?d/g02C1S7c!s1&Z!sH$DO2S7dQ7BO3S7e!#>@&!#?F%Q!sS$Q7dQ7FO3S7f!s=4!#>},!s:+5!#?M5GO3Q7!&hz/!#>yM!#=q%7Q7KO4S7g!#>^14O2S7hf7!#?8+!#>\4!s+$7Jf3!sK,S7if7Q7MO4!sa1!#>Ik2|O2S7j!#9k'k!#6bB!#>kg7[!t?+l!#=^k38O2S7m!t$+n!t$ajQ6t!#8:&]Q7X!#=0,o!#=0`v!#<}9!#9N'!s;/mQ7[O3Q!#Li$!sJ'Y!t^%!#=04S7p!#NUM!#<z&u!t>,6sQ6vO3S7q!s}$S7rQ7;!t,+!#:SX!#:K$!#:C$!#:;$!#:3$Q!#9E=6O2S7sQ7s!s6&5O2S7tQ7t!#8v%:!#7:%8!#92,6!#9287!#H6$u!#9209O2O2!#8=$!#92&!sg%6EQ7a!#AC%v!#d2%!#80pf0!%&k-f;!#bF+O1S7wQ27!#7i,}Q1=f3f4f6f8f:fAO=!#7hcHQ6K!#7h|Q!#Os+!#7H'FQ!#NO&!#6P1S7x!#6S=7i!#5L-f2Q7g!#64-!#6q'!sT&h!#6%%O4O4S7y!#5zB!#KcD!#K'D!#JKD!#I=a7q!#GI81!{:$z!#GI3S7{!t>az!~v$!#GA&S7|!#GDOrQ7Y!#IL$!#Fk7!#3:z!#30$7s!~g27uf9!#E<0S7}!#DS%4f5!#DS'6!#DS$7!#C}$~Q1kf7!#JB$8!#o_&7v!#o_+!~lt!#C^>8Q1i!~d&!#CP&BfIO=S81!~gdIQ6J!~gYp-0!wP9!~m6!wh%dQ7@!#BR+!#\2'e!sL4C!sL,!#CQ'4!#C235O3Q7!%yT1!#C4T8!#B9$!#C1&7K!#BZ-!#C#:Lf4!#4C,8Q7J!s,$!#B|M!#BDf!#AoD!#A7D!#@WCg02DC!#3KT!#VN%BO2!#E?,RO2S82!~s&g02Dg!sh7f:O6!#U?D!#@t-!#5;U82Q6t!#6M&sQ!#s0$!#UaN!#FC$r!#T}c!#5<:!s+$\i2`4__p!#T7$`!}%?7_!s%$!#5Y,;!#AV%9!#@j$0Q1kQ2Bf7O2f=!#tP$1cf7!#Ag+7b!#AN%;!#SZ3!#Tm%6Ef7!#sW+Q1LQ6EQ1Bf8f9!sS'!#Rt~!#Rt+`f0Q2DQ!#A_1!'%Q,!#Ai1<fA!#u-'A!#62_!#Ajm!#A-,!#@8~!#@8p!#?BD!#>mKrg02EK!#>d~!#>d=7}Q7~Q80Q2=Q7v!#=juQ!#=3`!#FA$!#lc%!$3/:!$1@'!$3$'eQ4=f0O6!se/O!#|o$=i2a2V!t9%ai2b5ATOP!tN%bi2c3RS!#|[$ci2d2H!s2%di2e1!wG%ei2f2LE!s2$!$$:$!#}_$!#bf$F!s+$5!$5a'!$;=+1!$5a,>i2g3SBL!s3$gi2h2T!x-%hi2i2P!$6Z$i!sk'1!$6N8B!sL$!$CU%!sR+!t?60!u'$j3_H!s3%j!t#?012!$Dn$!$7uBBo").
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
  Lemma stage_scanN : zscanN SrcO_zlib_zlib_uncompress_fuzzer_repro_seg_bytes_003 64 (Z.to_N (PREAD_STAGE - 0x22000)) 65536 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.
  Lemma stage_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length SrcO_zlib_zlib_uncompress_fuzzer_repro_seg_bytes_003) / 2) = 0x72000%N.
  Proof. vm_compute. reflexivity. Qed.
  Lemma stage_rw_bytes : forall n A, PREAD_STAGE <= A -> A + Z.of_nat n <= PREAD_STAGE + 65536 ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. induction n as [|n IH]; intros A HA HB; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b]. unfold PREAD_STAGE in HA, HB.
    assert (SB : segment_byte_at (seg_bytes SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003) (Z.to_N (A - 0x22000)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - 0x22000) <? 0x72000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - 0x22000)) with (Z.to_N (PREAD_STAGE - 0x22000) + Z.to_N (A - PREAD_STAGE))%N by (unfold PREAD_STAGE; lia).
      apply (zscanN_sound _ 64 _ 65536%N stage_scanN). unfold PREAD_STAGE. lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      destruct (Z.leb_spec0 0x10000 A); destruct (Z.leb_spec0 (A + 1) 0x14000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x14000 A); destruct (Z.leb_spec0 (A + 1) 0x21000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x21000 A); destruct (Z.leb_spec0 (A + 1) 0x22000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x22000 A); destruct (Z.leb_spec0 (A + 1) 0x94000); cbn [andb]; try lia. reflexivity. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base SrcO_zlib_zlib_uncompress_fuzzer_repro_segment_003)) with 0x22000 by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by (unfold PREAD_STAGE; lia). reflexivity.
  Qed.
  Lemma stage_init : STG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#$&Jp%1p%2p%3p'2g01Lig01D5S10g00>ZS11g006ES12g006cS13Q!s%$g007HS14O1O1S15O1S16O1S17O1S18O1S19Q19g01M]S1:g003nS1;p,1mg02F2S1<g00DCS1=g01Q8S1>g02GeS1?g02IMS1@f0O2g00EAS1AQ1>O1O3O4i202sjpB0120g02K=S1BQ18g009PQ17g00DcS1CO2S1DQ1@O3S1Eg02K\Q1@g02L;S1Fg00<;S1GQ!uB'!s%C!uO$H!u`%IO1!s$7S1JO1S1Kg01DUS1Lg00XmS1MQ1JQ1Mg00XSS1NQ1Mf0g00YKS1OQ1KO1S1PO3i211z!uJ$1Q1LQ!s\'Q!sW$Q1Jf0O3!sE%g01GlS1Q!s>%O2S1RQ1Pg02L[S1SQ1Jg015?S1Tp,2rcO1g001kS1Ug00\:S1VQ!ulN!s%?g00`US1WQ!s%93Q!sA<!s%5!yY&X!vw9O1S1Y!sA;!s$Mg0170S1Z!v6&O2Q1VQ!s5+!v5k!u^@!u<fO2O2S1[Q1Ag01oQS1\O1Q10Q1\O1g0219S1]Q1M!s3%WS1^!s3'4cS1_g022YS1`!s;'3DS1ag023cS1bQ1bg024CS1cg025GS1d!zw$27_S1e!z-$!|d$fg029DS1gQ!s<&!zD$hO4g028BS1iO7g029kQ!t6&Q1cO2S1jg02:Mf0f2Q1Qg01FlS1kg01GLS1lO2!{Q$kg02;?f0f2O2Q1lO3dg02;k!tJ%f!~]$S1mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!xV$C!tu$f0i257__arith!sD$5S1ni265ATOPR!s8$6O2O6Q1OQ1@!vB$M9S1oO6O3Q1Ng01E3S1pQ1@Q1KO3S1q!}e$pQ1K!s+$:Q!#58$!ye$W!y%-!s+5W!s2-6!xQ/S1r!xf5S1sQ1=Q1>Q1?f0Q1BQ18Q1Df0O3O2Q!#5u/71npB0127!ti1NQ1pf0!u,$!sE'Q!sE%O2g00Yk!sx$!s~&!uT&tO2S1ug02Nk!s>0vO6!sw%Q1u!s9&wQ1wg02OMS1x!wv$0!ta$p-0i282cspB1128S1y!#5&$!vy$PHS1z!sP-!sA$!s4%O1S1{g02Pop-0!s%%g02QMS1|O4S1}O4S1~!w6,O2Q1xQ11Q12Q1IO1S20O1S21g01hoQ18O1pB1000S22!tk$y!s5'3Q1NQ22O1S24Q1z!sC%!tq'Q1~O4S25!t6%O1!t2$0g01h0S26O1Q22Q23!sq'7!u5&2!x<$S28Q1z!sH%Q24Q25O4S29Q1:g02QkS2:!sR'Q27!si';!tQ$!s=+Q28Q29O4S2<g02RXS2=Q2;Q!s4$SNS2>!sR09Q2>!t>'5Q2>!uB'~!s2$!w'-}g02TE!s1$|g02U6O3O4!s$&3Q1:O4Q1;g02UgS2?!t1+1;O2O8!{C$2?Q22!w=%O8Q1sQ2?!t;$sO2!zc+!z5$tO2S2@!z],!sD-u!sD&A!sD-2:!sD$!ty%!s-'i291l!yT$9S2Bi2:1a!s4$:S2C!vM$>Q2B!wA$!s[$z!sf3Q1{Q1{O4S2DO4S2EQ2=Q2CQ2E!v5$!sc$2D!vA-!s^-g02VSS2F!zS,!vB'=!sI%2@Q2A!u,$pQ19Q1>i2;2b!{R%;S2G!s/$7S2H!tf$pQ2G!|E%!tw&9!ue$NQ19O1!u8'O4S2IO4S2J!tw$HQ2J!tk$!sc$2I!s2$!s^+!tR$F!s^&!th%!w?%ug02WB!~V+!||$Wm!tH&uQ1Kf0O6Q1tQ1t!x'$9!wT$O:!wS'!s-+!xo%!s9/O2O:O;i2<5lemmapB012<f0g02X\!#5T's!t#$1Q1UQ1VQ1sg005[S2KQ20f0O2S2LO2g014:S2MQ2Lg00;^S2N!s_$OQ1u!#;/$!sJ$bCS2O!#3q&p!sx+Q!ss%2O2S2PO2S2QQ2MQ2PQ!sl'f0O1O2S2RO2O2!#5H$f0!v;$vO6!sm3!sP$SO2!sj$S!sj'!s~$TO2O2Q2O!{H$P!s+$!sb13O2S2U!sb&U!sb%!u[%V!tI+1f0Q1JQ1S!s+$!#Bz&Q1[Q1o!#Ck&!#9h$Q1JO3S2Wg02ZOS2X!t<34O2S2YO2S2Z!t?$YQ2TO2S2[O2Q1UQ!s<,N!w=$2[6S2\!#;F&S2]!vv%S2^g02[S!sV$[!s\2Q1Mf0i2=1x!u2$=Q1MQ!sj$f0!uE&=S2_Q1JO1S2`O1S2aO2S2bO2g02\<!st$ZQ1Qp-0Q2ZO2Q1N!s1%Q2ZO3eO3g02\bS2c!um$MQ2M!t@$!t;&!s4$!#?_$]GQ2Mf1f0O2O1i2>1y!sJ$>!sP'YQ2YQ!#G1$2YO2Q2TQ2bg02]!#?~$!s%12N!t4/!s19!sJ$!s%$Q!tP%^K!t[+^nQ2N!t[&4O2i2?1m!s]$?!#<=&s!s%$!#Hh$sO2Q1PQ2ag02_RS2d!zz$!t]+O!s%$!t]9p!sj'!{%&!s>'KQ2`Q2d!sA$!sr+F!sa0OQ2_g02`7!y}$JQ1RO<S2eO<OBO<O6f2O4Q2^Q2XQ1q!z522]O3S2fQ2c!t+'!#4W&O!#;U+pQ1pg02`d!sc+f1!sI$!tx$3!sZ%!vB$3g02aA!vM&3!w}01@!{R,Q!tQ-O2!uZ'eO<S2gf7O4S2hQ2fg01mDS2i!s[&!#CU$!s['S2jg02ad!{J,kg02bF!{t$M!s<'!u#&2]!|n$!|:%1V!vB$C!sD0CO3!|/%l!s5$MQ1ni2@2z3pB212@i2A2H!s2%Ai2B4cstr!s4$BS2mi2C2E0!s5$Ci2D3Ha!s3%Di2E7PSTAGE!#E:$E!#E@-UQ!#4j2!u<$nO2O2p,4NONEf3!#3;32WQ!v:$Q!v5'2jQ2kQ!u,,MQ1AQ!#J=10[Q1M!#5C$oQ!#J:+25S2p!#H}+aQ1b!s%$cg02DCS2q!sB7Q1_!s=9!z`%!}9%sO2S2rQ1gg026!#BY$4O2S2sO4Q1iO7!skA2sg02EKS2tg02?`!s9$rQ1hO3S2u!sh&O7S2vg028bS2wQ1bO1Q!t~^!#OkIWQ!#Uc$!s$;S2xO2Q1gQ!u_LQ2t!tRR!tX+!s+%5!tF%y!te?!sI%zO2!vZ+O8Q1jQ1m!#Ma$!#MU$!#ML$i2F4__x1!}k$F!tg$!#:#%f0O2Q2Mf0Q!zb%S2{!sB&2xf1!sB%1Q!t5$2!#FW$pB112Ff0!#:a%:O2S2|f7O!t?%5!|h%!|b%!|Z%!|Q%!|9/!{fS!#JT'!s%%!{u6Q!{i,Q!{d9Q2vQ!yjAg02b`S2}!sd9!sY;DgS2~!sB7f3O6!y?QW!x|4!s8%!#PP1S30!s,%1!xj/6!|8;!uGP!|fZ!#R`1!s2/!sG%!#[T;!s$,S32!|u3!vw:4O6!ug~!ugH!#[a7!ug'!}n%S33!uU14O1S35!uk36!ukJ5!uk~!ukDW!x9-!s8+!s/'!u^/S37!s,%8!u^39!u^J6!u^~!u^G!uI%!u5$S3:!u8/;!u8J7!u8%g02cD!sG7O5!}g$7!#7Y@!#7Q$i2G4__p!#7_$Gi2H4__p!#Ds$Hi2I4__p!#Bn$Ii2J4__p!s^%Ji2K4__p5!s4$K!#6>5!#85%Uf!#80%31!#N`$2chS3<!#88$!sH%Q1VQ32f1O2f3O2Q!sC66!sC$4!sC99!sC$5!sC9;!sC$6!sC-g01nQS3=!#LH$!#9l2!s+$!#T7$H!s+$I!s+$J!s+$Kf0Q2MQ2|!xB9!xH&7!zW1!s$$2!s^73Q!xm/!sJ;!|%%!~53!sT9!#3/,34!sW2!#i9&!sV$!#8/$Q2|O2Q2|f7O7!#<JLg02dEg02enQ2UO2eO3i2L2Ha!sD$L!s+'0!s+':g02geQ1KQ1s!#=,7XQ1qQ2fQ2gf3O4S3>!#E}>!#='1!#i4%!#=0'!#;T@r!|l$r!#BB'!{~9!#SF%1sO2f0!v5M!s]$<!s]$e!#qK0VQ2VQ2n!#U2&!u{7!uk~u!uk$u!ukF2n!tt$!ukQP!#WL9!uK,m!s]5O2S3?O!vQ$2TQ2N!vW$JO2O2eO4!v>~!v>61f!y'MC!y'V!#jr-VQ2Rg01V3!}l'!#tx$3@!s6$IO1S3AO2S3B!#\p&!y^6!sC+!y^Tg01miQ3@Q3A!#3D$1CQ3@!~t&C!s<0B!#5k,000!sH'@O2S3CQ3=g01nm!sq%f1O3pB0!sR$012LQ!sG$!sX'!so/12L!{1fg02BN!#<K+!u7$20O3!{FI3B!x-,i2M6__sat4!s6$Mi2N!s6%!xH%N!xNIPQ!{0%uQ1vO6O8O2i2O1H!sE$OQ1@f0O6i2P1!sW%P!#rR-<!#iV,@Q1EO!#qP/eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma trun_cells0_init : trun_cells0 m.
  Proof.
    unfold trun_cells0, PINIT_FLAG, PGOT_FUZZ_INIT, PFUZZ_INIT, PGOT_ZALLOC, PZCALLOC, PZCFREE, wz.
    pimg_chunk0 NONE m 0x32eb0 [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C1 (Z_to_bv 8 0)] H1.   (* [comment removed for export] *)
    pimg_chunk0 NONE m 0x21bf8 [C8 (Z_to_bv 64 0)] H2.
    pimg_chunk0 NONE m 0x21b90 [C8 (Z_to_bv 64 0x147c8); C8 (Z_to_bv 64 0x1483c)] H3.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    (* [comment removed for export] *)
    apply atx_cells0_init. intros a Ha. unfold atx_addr, PATX, PATX_N, PAEF_INCB in Ha. apply NONE; [lia| unfold pcrt_written; cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma dso_cell_init : rw_cells psegs m 0x22c48 [C8 (Z_to_bv 64 0x22c48)].
  Proof. pimg_chunk0 NONE m 0x22c48 [C8 (Z_to_bv 64 0x22c48)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma empty_cells_init : rw_cells psegs m PEMPTY [CB 16 (repeat (Z_to_bv 8 0) 16)].
  Proof. unfold PEMPTY. pimg_chunk0 NONE m 0x32ec0 [CB 16 (repeat (Z_to_bv 8 0) 16)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma stderr_file0_init : stderr_file0 m.
  Proof.
    unfold stderr_file0, file_cells, wz.
    pimg_chunk0 NONE m 0x22c70%Z (file_cells (Z_to_bv 64 5) 0 0 0 0x1b5b8 0x93678 0 2 (Z_to_bv 64 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)) H.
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
Lemma libc_head_byte : forall (m : mem) (a : Z), 0x93238 <= a < 0x93240 ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof.
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = 0x93238 \/ a = 0x93239 \/ a = 0x9323a \/ a = 0x9323b \/ a = 0x9323c \/ a = 0x9323d \/ a = 0x9323e \/ a = 0x9323f) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute; discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m 0x93238 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _).
  destruct MREP as (_ & _ & (_ & NL & _) & _).
  destruct (libc_head_byte m 0x93238 ltac:(lia)) as (b0 & R0 & W0).
  destruct (libc_head_byte m 0x93239 ltac:(lia)) as (b1 & R1 & W1).
  destruct (libc_head_byte m 0x9323a ltac:(lia)) as (b2 & R2 & W2).
  destruct (libc_head_byte m 0x9323c ltac:(lia)) as (b4 & R4 & W4).
  destruct (libc_head_byte m 0x9323d ltac:(lia)) as (b5 & R5 & W5).
  destruct (libc_head_byte m 0x9323e ltac:(lia)) as (b6 & R6 & W6).
  destruct (libc_head_byte m 0x9323f ltac:(lia)) as (b7 & R7 & W7).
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
    + replace (0x93238 + 3) with (0x9323b + Z.of_nat 0) by lia. exact R3.
    + exact R4. + exact R5. + exact R6. + exact R7.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|].
    intros i Hi.
    assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbn [Z.add].
    + exact W0. + exact W1. + exact W2.
    + replace (0x93238 + 3) with (0x9323b + 0) by lia. exact W3.
    + exact W4. + exact W5. + exact W6. + exact W7.
Qed.

(* [comment removed for export] *)
Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in G1, G2. split; [exact G1| exact G2].
Qed.
End CANSEC2.
