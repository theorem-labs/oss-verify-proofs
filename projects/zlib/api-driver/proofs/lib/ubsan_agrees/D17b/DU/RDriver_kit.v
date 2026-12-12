(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P sm]                                    by p04                     , then edited by                             (client swap + choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   nu4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* [comment removed for export]







 *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RDriver_kit () := KReplay.lz_vm "#$DAC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU;RD!sG$_kit<stack_piecesI47Corelib4Init5Logic3and00C9!t>U3Lib3Mem8bytes_at!u'_5DUImg5psegsC45stdpp9bitvector;definitions;bv_unsignedK!uH+7Numbers7BinNums1N02!sD=8positive!sKI3!v=_3le8!uHA7Z_to_bv!t4[7InitMem4argcC56Stdlib6ZArith6BinInt1Z3ad!vN?Z02!u\\Arr4u64sC!yw19Datatypes3appI!uz@2bv!zD]!uw'9argv_ptrs!sp[8RunConst6RL_top!snd9RL_execfnK!v;;4list!zG?1Z01!sdB1!vYeuxv_addr!}|_9Startup_B5pauxv!v]d5RL_la!{:<4of_N!#3}d9p_init_pc!yNhgid!wUc8rnd!wT%4ELinuxProcessSemantics?!s<2;StackLayout7la_rseq!tSdxfn_base!ysdrnd_bytes!#:v`MallocTree8r!zn$ok!#;oj8pimg_end!#;k72eq00I!}W?0!zb<6of_nat!#5r;6length!u?_7!},&4pimg!tW<2le!vLk;str!y0$_lo!#9g<mul!#:qcenvc!#=9F!#5Wc8!uI'!soc7geom_ok!}pK5State<sp_window_hi!tQc!we,g!uEd8head_len!tcd!so'_eq!#5+V:!~P$count!wieap!uIg6lsb_!#6fd3lsb!v0K3Run?total_arg!#6S%!tNbF!sv2_nonneg!#F3@D!#HU,_in_range!#4&=t!suA:bv_modulu!uEX6Common7RunDraw:atop!ta&!#=hb4ATOP!#7d+5Lists7ListDef3map!{3W?la_sysinfo_eh!#=}X;cw_l1i_size!sfW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszI!#Jy@0C!#AH68eq_ind_r!sd<3na!sc0!|G2nthK!sa@1!sEA2!u,=bool00K!sFA!t,3!#Co+1!s`B!#S-W6!#F:$9!s,%Rep2wzC4!#6+%!v9%4List:!#D<$_map!#GRj:!#GR$list!uj:x01!#Fu9x!#TC\4Step8rw_cells!#Ncd:RAUXV_CELLI!taZ5Cells4cell00K!skf1!#9Tc6SECRET!#Gk<pow!w|83and01!}R85proj2!w8_=!yU&_iface5RHEAP!uaW4Spec6PState7ps_ini!#CC[5Image9reservedZ!}<^<!s,%Blocks5blockC<!|{_!#M0+7CANSEC29InitFacts9heap!up`6M!v_$C!#a]%_!#BX,!xn86!#7B$!#I#cdraw_canary!srisecre!#I4c?!#VL'_splitI!#;II<Mem!yZ$Type7Segment!#U,-!#TG2option!#j;`<!#j;&_app!so_!#8g&le8!#33<sub!sC34Znat5Nat2Z9i!#IQ'!sh;>pow_po!sN'!#8d74True!#X?=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!v#$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!#\M3!#?B,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!spG4!sIE!#BY=!v=$!sF=!}c'!t}J3!wm<8B!v;&!sH6!zz-CZ!sT$Checker_sound!sXA=!sX0C!zR<4findK!sq@!|G03!uhD5Psatz!v98!s{;2!s{K6!s{N!y:F3!sIE5!tiK!z-?3P!#Iy0!#fP5!tYF7!tYK!u&L!sx7!~>35!sJF3!{mI5!#Hed;PREAD_STAGE!#Gyf5!#;kV2DU!#[A'P!tY$_LEN!#Q2:6repeat!#;p=3inj!#l?<to_n!se;Z2Nat2!#r_X!u<-<!u<,_Z!#P66=!u:%_!#mS%!{/,Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#Hpd!#UL%_image!#AJ6;Zify!tJ&7rew_iff!#sP=ax!sjB9and!{:%!sOB6eq!t:$!sLA5mkrel!#Mt78iff!yX$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!~b-!t~<app!so?@!#y}$_!#4k$_eq!uS87iff_sym!#5r=7inj!wt@8max_spec!#\B8or!#HBG!#;PF!#]L85False!#Nu\5Frame7outside!#}-f<pcrt_written!#Vh|>stage_rw!#R|$!$$>=N00!tU}6zscanNC6!t/,!t$36!~v$s5UbsanC!s+$_se!#t,&003!$1h<to_N!sD,N!sD+Nat1N2le!zx83N2Z6inj_le!|{DN_Z!vX=!$#W+0!t7<!#Sm,!w&|=zero!xX+!|9F6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation pph := DUImg.p_phdrs.

(* ================================================================== *)
(** ** §1 Bridging *)

(** the model's [msys] step served by an [enode] spec *)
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

(* ================================================================== *)
(** ** §2 The initial stack image at an arbitrary memory *)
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

  (** the i-th argument as a C string, with the readable slack strlen needs (the image ends 8-aligned) *)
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

(* ================================================================== *)
(** ** §3 Facts at [main]'s entry, from [pat_main]'s clauses *)

(** an image chunk of the data segments at an address range the C runtime did not write
    (variant of Plain/Startup's [pimg_chunk] for [pat_main]'s clause) *)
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
  Hypothesis NONE : forall a : word, (AddrU.seg2_lo <= bv_unsigned a < AddrU.img_hi)%Z -> outside (pcrt_written) (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells psegs m AddrU.d___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m (addr! (AddrU.d___libc + 0x8)) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)].
  Hypothesis GUARD : rw_cells psegs m AddrU.d___stack_chk_guard [C8 CAN].
  Hypothesis MI : mem_inv psegs m.
  Hypothesis IMG : bytes_at psegs m usp0 (pimg sp0 argv envp uid hw draw).
  Hypothesis SPLO : sp_window_lo <= usp0.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.   (* the run constants are THIS entry's (RunConst.run_consts_of) *)
  Hypothesis HATOP : ATOP = usp0 - 8388608.
  Hypothesis ROK : launch_ok RL_la sp0 RL_top argv envp RL_execfn.

  Lemma heap_init : RHEAP (ps_init (reservedZ psegs) ATOP) [] m /\ rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
  Proof.
    apply RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD| exact MI].
    intros a Ha. apply NONE; [lia|]. unfold pcrt_written. cbn. lia.
  Qed.

  (** the aux vector facts get_random_secret needs, bounded at [usp0] *)
  Lemma rauxv_ok_init : rauxv_ok m usp0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#+3up%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,2rlp,3sp0p,4argvp,4envpp,3uidp,2hwp,4drawp,1mp,3IMGp,3ROKO:g001ES10g001`S11g002eS12p,1mg003mS13g004WS14g0055S15Q!s%1g005ZS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!tq%O2S1=g006?S1>g007?S1?Q1<g007eS1@!u9&O1O2O1O4S1AQ10Q11Q!tb+8jS1BQ!sk$9GS1CQ!t=%DO2g009eS1Eg00:fS1Fg00;CS1GQ1<O1S1Hg00;fg00=0S1I!vU$O1!vQ1g00>8S1J!sC&O4g00?CS1KQ1HQ!tv'?cS1LO2S1Mg00@AS1NQ1HO1S1OO3S1PO3!u/%Q!u/3@a!wl7O3S1RQ!u'$AkS1Sg00C7S1T!tn+2hw!tI+D>g00D\O1O2S1U!xO%g00EhS1V!sW&!sR+G0S1Wg00H9Q!st+O1S1X!tT84S1YO2!sc+I5Q!vA:Q!v<-O2S1ZO7S1[!ui%\!uf,Q1Yg00J>S1]!z;&!sI%^O2S1_O2S1`O2!v@$AQ1`g00KHp,2rc!sb%=O3S1af!sD&!sM$QQ1_Q!s:%!s1%0Q1\Q1^!s:&\Q1^g00LY!{uP!{k$8Q!{f$MjS1bg00NDS1cQ!yy'NbS1dg00OBS1eQ1GQ14!z/$O1S1fg00Ob!t?NO7O2S1gO1S1hO2Q13Q1<!w-,O2S1iO3S1jg00PkS1kQ1iQ1CQ!}%4!s%~!s%3;O1!uc%l!s/'m!s/%!s$3S1n!s?9!s$?S1oO2S1p!xy&jQ1p!x>&jQ1pg00QG!v}?ROKO5Q1k!wt$!ww&R[S1qQ1D!s7$!#3U+g00S8!{S'!w1$rO2O2!v}/g00T=S1sQ!s%&5Q!#5'&tO1S1uO1S1vO1S1w!u5&2g00Tb!|7GS1xO2!u#%!z'%UkS1yQ!}B'!siF6S1z!u`$ig00W3O2S1{!vT&zQ1{!vT&zQ1{g00Wn!t%Nf1O7!vb'=g00Y:S1|!sf$!#4U2}O2S1~Q1x!up$ZC!sK6Q1bQ1cQ1}!wY'BQ!wT,r!w4$s!vu'20O2O2S21!sI$CQ19O1S22Q!|~$[OS23Q1XO1S24O1S25!wu%dg00\N!tE22S26O1S27O2Q22O2O3g00]V!vk<!tu&g00^]!sK=S28!u<+g00_aS29!yf+Q!s2$!yd'Q1dQ1eQ1f!sf-2S2:O1S2;!y|&6O1!th&`]S2<!sp,1kQ1LQ!t&-O2Q!sF$!t+%!sF/!t>'g00b4Q!#<B+!xv$!sM$1=!sD%gS2=!x>%cCQ1<!tJ$2g00clp,2rcO1!sY'!#3ejs!s%:!sA>!s%5!y/&>O1S2?O1S2@!#3<72A!s=7!s$QS2Bg00e:S2C!v0&O2Q1kQ!s5+!v9~!v9&sQ!u?gO2S2!#A3$f@S2EQ1H!}8$3!xd$Q1KQ1Hg00f\!#>D/2F!s@+g`g00h`!sE1GO1S2H!sJ+i]Q!s9%I!s9+j!s9'J!s9+k!s9'K!s9+l!s9'L!s9+m\!s9&M!s9+n[!s9&N!s9+oZ!s9&O!s9'10Y!tr1P!s@%!#AX%!#C%+!x#$m!v7%Q!s?4!wY+!s/+!z3&RO1S2SO1S2T!vw,U!sf:!xM2l!w[7V!sb<!{G%WO1S2X!sT'Y!sT7tO1S2Z!sG%[!sG'M!s/4!tt&!#?W$!s25Q!#DK,!s69!sp+ZQ1OO3S2\O3!s$R4S2]g011\S2^Q1cO1g012<S2_g012ZS2`Q1e!zW$F!s+$K!s+$!#8]$9!wG%a!s<%g0139S2!#7G$13US2cf0Q1LO4!s\-!ve%ZO1S2d!sd%e!sD&!s_'44S2fQ2cO1!sd5sQ!s\'g!s\/Q2fQ!sZ&O1S2h!tE8s!tE&i!sK%j!sg4hO1S2k!tC8!sZ&l!sZ4kO1S2m!u]:1uO1S2n!sb%o!sb4mO1S2p!t>8!sZ&q!sZ4pO1S2r!sZ5wO1S2s!sU4rO1S2t!t171v!t1%u!sZ4!zy$v!te8!|n$S2w!sZ4vO1S2x!sZ122!sM4xO1S2y!t%4!}x%z!sU4yO1S2{!u488O1S2|O1S2}!s]4{O1S2~!t[20!sM4~O1S30!t+57O1S31!sU330O1S32!sU5tO1S33!sU42O1S34!ua5>O1S35!sU44O1S36!sU2D!sM46O1S37!v08!u,$8O1S39!s]4!sB$:!s]5uO1S3;!sU4:O1S3<!u25SO1S3=!sU4<O1S3>!yG8RO1S3?O1S3@!s]4!v$$A!t45WO1S3B!sU4AO1S3C!t45vO1S3!vH5CO1S3E!t+5TO1S3F!s7'Y!s@-@O1S3G!so4EO1S3H!so+NQ1cO1!#6UE!s$h!#6s$g014SS3IQ!#7G%Q1X!w,03?!}N$3J!uD-XO1S3!#=e$cQ!s/+1CQ1!xL$L!u@3S3M!s9'i201rn01120000!s'$!se'L!s/-!sf,S3N!s,%OO2Q2`!#Ji&df0O!#JA'!#NR'3PQ1dQ3I!sO$XQ!#7`%!s%'3H!#<u$S3Q!s,%RQ3Qi214rseq!tb$1!tb'!#Hd$i221npB0122Q1XQ3IQ3I!#Ws-RQ1EQ1SQ!#Z62!#Yz%Q!#Yu1Q1Wf0!#Y^8O2Q1ZO7O1O4S3S!t2/Wf1!sY9Q!#Y:03TQ1yf2!#PIM3U!#OG'Q1|f3!#Nt2O2Q1xO2S3V!w;'|f4!#OA4!#O8&!#Np$22Q1dQ23f4!#@Q$O2Q!#N?,S3W!x/+!#>85!#>'&!|0'cf7!#6f/e!|O32cO1!sJ2!#=R1h!sE2!#=01k!sE2!#<s1m!sE2!#<V1p!sE2!#<A1r!sE2!#<11t!sE2!#;t1v!sE2!#;_1x!sE2!#;W1y!sE2!#;G1{!sE2!#;/1~!sE2!#;#030!sE1!#:o132!sE2!#:_034!sE2!#:O036!sE1!#:G137!sd2!#:/03:!sE2!#9w03<!sE2!#9g03>!sE2!#9O03A!sE2!#9?03C!sE2!u02E!sE2!#8w'Wf5!#eT93!#72&!#9213H!sr+!#9&~!#9&:Q!#8}+f5Q!#8'+!#7~1!#7`$O2!#7O$!#7B,f5Q3RQ3Q!#6r832HLpB1123i242SB!s2$4i251G!s1$5i263RND!s3$6i274AUXW!s4$7f0!#7F`g0153S3Y!wV;ZO2S3[!#7R,!#iS-3Z!#7:2]Q1yQ!st'!#7;H^!#7;-!sb$!#_W13_!#7?'!#;T&3_!#7,:Q3Y!#;1$a!#714bg015SS3c!zC$!wg+R!#7]$pB0123!s+$4!s+$5!s+$6!s+$7!w+emS3d!w+;eO2S3f!w+-g!w+/e!w+3h!w+$d!w+Oi!w+1d!w+5j!w++k!w+'j!w+=!#PG$3l!w+5mQ!w#3Q!w#Gi281b!|-$801020101fEfDf:f8f7O5pB2128Q1eQ1HQ2E!t/$Hg016MS3nQ3OO4O2g017U!s@%Q!s;'6!#<m0Hg0184S3of0Q1XQ1Y!}e025O2S3!v+$qeQ3qg019GS3r!sg$cg019aS3s!#Dg'!s-'3s!#A`%3s!sP%Q10g01:;S3t!#uN'1;AS3uQ1Kg01<NS3vg01=SS3wQ3nf3O1O1Q1NQ3vO1O3O4!#v3/f3Q1EQ3of2f1f0O3S3xO1S3y!sM2Q1Bf0Q1DO2S3zQ1>Q3ng01>XS3{p!#`i%!wz$|O4S3}!#d#%!#`v,=O2S3~!#d?&=f3!#e#+Bf3!#i7&!vf&Q3xO2O1O2S40!w@$?`!x]$CQ1;O1S4!s@$2!sh,=Q3z!sv/0!yF$Q!sI/Lf0O2Q2=f0!s=$!s$%S43!s1'O2O2i293rnd!yI$9!yi&0O2i2:2vs!s4$:O2i2;2av!s4$;Q1RQ3r!wyHQ!wt+Q!wo$Q3vQ!we$Q1R!wf3S4!wB3RQ!wW'!vz%!vh-Q1RO2S45!ut+Q1RQ40!uu'!uX1!uQ3!uK%f1Q3r!u%6!tU6!yA%3!yA&46O1!te5!tZ2!xI246!xI%!toGQ1XQ!|/'!t_@2Q1X!t`%7!t`V7!t`EQ1Yg01@=S48!tT=1!~T'S49O1O4S4:!sP2BQ1Y!|S%4;Q!|:$4<!tuL9O2O1S4=O!{B3=Q4;!{e-Q1Y!{f6Q1Y!{g$Q1Y!{h0>!s/'?O2S4@!|}$@Xg01A3!}s$g01BCg01CKQ12O1Q!#l9/Ng01DSO1p,1mO4!{J:!#:F%R!#5b$!{M,g01EaO3Q48Q4:Q4@!#O{+3SQ3TQ3UQ3VQ!#LR2HQ3oQ2]f5Q3X!#AE223f5!#M?%3Q1b!}G$HO1S4AQ1FQ1!#k2%!t_&2aO2S4!#EK$HQ!#ks&!sC'eO2S4C!sC'!s`2gO2S4D!sC'I!sC1jO2S4E!sC'J!sC1lO2S4!t9'!#l2&!sC'oO2S4G!sC'L!sC1qO2S4!tV'!#lF&!sC'sO2S4!tV'!#lP&!sC'uO2S4!tV'!#lZ&!sC'wO2S4!tV'!#l]&!sC'!y-$!tV&!#lq42zO2S4!tX'!#lu12}O2S4!tX'!#lR120O2S4!tX'!#l3131O2S4!tX'!#kz133O2S4!t9'!#kv+!sC%5O2S4R!s:'!vB1!}+%S!sC939O2S4T!s:'!t|13;O2S4!#ln5!sF'=O2S4V!sF=@O2S4W!s:'!#m-2!sJ%BO2S4X!sJA!u8$Y!u8:FO2S4Z!ui1Wf6!#DC94[O2!sf1GO2S4\Q2\O3S4]!#L$B!s$g!}J&3IQ4Af6!t\1JO2S4^!s:1KO2S4_!s:&!s/+!sC&LO2S4`Q1O!t+'S4aQ1On010!s#$201!#^Z%!vY%PO3S4b!tU$!#Cw&!s+$?Q1<f0O2i2<1zpB012<S4!#YNAQ2]Q1LO4S4d!s@'!#YR7!sN,!sE+!#YV2!sI,f!s@'!#YZ2!sI,!sc+!#Y^2!sI,h!s@'!#Yb2!sI,i!s@'!#Yf2!sI,!tQ+!#Yj2!sI,k!s@'!#Yn2!sI,!tt+!#Yr2!sI,m!s@'!#Yv2!sI,n!s@'!#Yz2!sI,!ub+!#Y~2!sI,p!s@'!#Z&2!sI,!v,'!#Z-3!sI,r!sI'!#Z22!sI,!vP'!#Z63!sI,t!s@&!#Z:3!sI,!vs'!#Z>3!sI,v!sI'!#ZB2!sI,!w>'!#ZF3!sI,x!sI'!#ZJ2!sI,y!sI'!#ZN2!sI,!wa'!#ZR3!sI,{!sI'!#ZV&4[!s8'!#Z;2!s['!#i>/4|O3!s$~!s$&!#Z?46!#Z?C4O3i2=2LRpB112=!#Yr$!#Yl$!#Yg$!#Y`$!#YX'3\Q3]Q3^Q3`Q3b!#@{7Q3YQ3Z!#@|/3aO2O3Q2_Q!#@K%HQ1bQ4A!vZ$HQ!#@f4!#@[4!#@P4!#@E4!#@:4!#@/4!#?|4!#?q4!#?f4!#?[4!#?P6!#?E4!#?:4!#?/4!#>|4!#>q4!#>f4!#>[4!#>P4!#>E7!#>:7!#>/;!#=|;!#=q4!#=f'3!u++\!sJ'!sA'!#;l'!#;a44`Q!#;%$O!|@$}O3!s$~!s$-S4~!tP'!zE&f!#<i&!zD+!#@0%3Q1<Q2HO2O2S5!sK+D!sK7I!sK%!vL+E!sK7J!sK%!#@j&4F!sK7K!sK%3!sK'G!sK7L!sK%4!sK'H!sK7M!sK%5!sK'I!sK7N!sK%!#@p&4J!sK7O!sK%7!sK'K!sK7P!sK%8!sK'L!sK5!|K$!sM%9!sM'M!sr7Q!sK%:!sK'N!sK7U!sK%;!sK'O!sK7V!sK%<!sK'P!sK7Y!sK%=!sK'Q!sK7[!sK%>!sK'R!sK61!w:&?!sK'!}l'!s8,T!s]7!uA&@!sK'U!sK5!}v%!sN%!#6G'!#3Z&!s8,W!t,7!~&'!sd%!#6|&!~J+!s8,Y!t}4!~C>!t0/Z!t%%CQ!~#,S5DO!}BC5E!s,%F!s,%G!s,%H!s,%I!s,%J!s,%K!s,%L!s,%M!s,%!#~n$5O!s,%P!s,%Q!s,%R!s,%SO!t=+pB0128!#:5&H!u;$bQ4AQ!~q4!#:84f0Q!sq=I!sqP!#;'4f0Q!t}%!t/;J!t/b!#<44f0Q!vG%!tE?K!tEt!#=S4f0Q!x#%!t[CL!t[~!t['!#?04f0Q5O!tm9!tq5M!tq~!tq=!#@{4f0Q!|%%!u/KN!u/~!u/O!#C+4f0Q!~K%!uEOOQ!uE~!uE`!#EK4f0Q!#5'$!s$E!u[1PQ!u[~!u[r!#H$4f0Q!#7y$!s$I!uq/!#HQ%!us~!us~!us$!#Ju4f0Q!#;/$!s$M!x|1QQ!v/~!v/~!v/;!#M~6f0Q!#>S$!s$Q!vG1UQ!vG~!vG~!vGO!#QG4f0Q!#B5$!s$U!v]1VQ!v]~!v]~!v]a!#T~4f0Q!#F,$!s$Y!vs1YQ!vs~!vs~!vss!#Xs4f0Q!#J;$!s$]!w11[Q!w1~!w1~!w1~!w1&!#\~4f0Q!#N_$!s$a!wG01!#GJ~!#GJN!#aG~!#aG|!#]B+S!s73!#VW&!#VD4!#V-F!#UlEf0Q!#U%D!s$e!yE1!#=E~!#=E~!#=E`!#gf~!#gf2!yX,!yFrQ1M!yG&S5T!xL'S5UO3!s$w!#J@0!#ib$!yP~!yP~!yP~!yPq!#n84!yb,V!s7+!x_~!x_+!#nm-!xc~!xc~!xc~!xc~!xc$!#suL!y5,X!s7+!~y,!s$y!y=1ZQ!y6~!y6~!y6~!y6~!y6S!#z,xf0Q!#yU~!#yU0!z/+3c!y{%O2Q5Cg01GES5VQ1ZO1S5WO6Q5BQ5V!#qQ,1S5XO6Q5AQ5V!#rJ%1O6Q5@!sM$UO1S5YO6Q5?!s6$MO1S5ZO6Q5>Q5VQ2[O1S5[O6Q5=!s6$YO1S5\O6Q5<!s6$VO1S5]O6Q5;!s6$!sv$^O6Q5:!s6$QO1S5_O6Q59!tN$2hw!tM%8!sE$PO1S5`O6Q57!s6$OO1S5aO6Q56!s6$NO1S5bO6Q55!s6$!tm$cO6Q54!s6$LO1S5dO6Q53!s6$KO1S5eO6Q52!s6$JO1S5fO6Q51!s6$IO1S5gO6Q50!s6$HO1S5hO6!#w80F!#s{$i!sI$FO1S5j!$W\$!$G91!~?~!~?~!~?~!~?~!~?~!~?-!$CJ~!$CJ34aQ!$B'2!$Ak:!$AZ4!$AD4!$A34!$@z4!$@i4!$@X4!$@G4!$@64!$?}4!$?l4!$?[4!$?J4!$?94!$?$4!$>o4!$>^4!$>M4!$><4!$>'4!$=r4!$=a4!$=P4!$=?4!$=-43ZQ!$<Z~!$<Z4M!$<7,epB012=!s+$!#9+$!$j\63gQ3hQ3iQ3kQ3mQ!$<08dQ3e!$<00l!$<0~!$<0~!$<0~!$<0~!$<0~!$<0Cf!s8'!$<0,!$;d+!s$~!s$$S5k!tN'!yn&!$;Y4!$;F4!$;34!$:x4!$:e4!$:R4!$:?4!$:+4!$9q4!$9^4!$9I4!$964!$8{4!$8h4!$8U4!$8B4!$8/F!#`V{!$7D6!yW45C!$B=-5lO!xrDm!s,%n!s,%o!s,%p!s,%q!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{O!t=+!#lC0!$71,!zI4!#594f0Q!sq=I!sqP!#6+4f0Q!t}%!t/;J!t/b!#754f0Q!vG%!tE?K!tEt!#8T4f0Q!x#%!t[CL!t[~!t['!#:14f0Q!yu%!tqGM!tq~!tq=!#;|4f0Q!|%%!u/KN!u/~!u/O!#>,4f0Q!~K%!uEO!$71,!uE~!uEW!$718t!uWEO!u[4!$71,!u[~!u[i!$718s!uiE!s$'!uq/!$711!us~!us{!$718r!u}E!s$/!x|1!$71,!v/~!v/~!v/2!$71:q!v7E!s$3!vG1!#xj,!vG~!vG~!vGF!$718p!vIE!s$7!v]1!$71,!v]~!v]~!v]X!$718o!v[E!s$;!vs1!$71,!vs~!vs~!vsj!$718n!vmE!s$?!w11!$71,!w1~!w1~!w1|!$718m!w#E!s$C!wG01!#GJ~!#GJN!#\H~!#\H|!$71~!$71F!#U%C!s$e!yE1!#=E~!#=E~!#=E`!$71~!$71~!$714!yG$S5!#jN'S5!#|Dy!#J@0!$710!yP~!yP~!yP~!yPi!$71I!x_~!x_'!$716!xc~!xc~!xc~!xc{!$71a!#vI~!y=4!$71,!y6~!y6~!y6~!y6~!y6J!#u-xf0!#u,~!#u,1!z/+!$71$5kO2Q5CQ!$6|'!$6m:!$6e&!$6]&!$6U&!$6M&!$6E&!$6=&!$659!$6,&!$5}&!$5u&!$5m&!$5e&!$5]&!$5U&!$5M&hO6Q5iQ!$5&~!$5&~!$5&~!$5&~!$5&~!$5&=f!$5&~!$5&41O!$5&~!$5&~!$5&~!$5&~!$5&~!$5&0e!$5&~!$5&4!%JN%!$5/R!%t_1FfEf;f9f8f1O6!%ta&!#5L$[!$5<%!%s|&3e!s@,49O3g01HXS5~!s9'A!%i52f0O1O4i2>1l!tJ$>fF!%jv&!sx$f0O6i2?2H1!tG$?Q48Q4<Q4?Q5~Q2^Q1fO1S60!%yB-Q6!%iq/Yf0O!uZ%>fD!v6$fQ1>!$F+$g01I4!%y{+2S61O1S62!sG/J@S63!sJ-O1S64O3S65g01KL!s@,6!tD0Q65O4Q2^g01L\S66O1!%wN$M[!u&$pB1000S67Q1cQ60!u&$0Q11f4f3f2!tu%!%oS$!%uf&f5!sB%O4!s3&!%to%!&\K%f2!%mc$f1O4O2!t,'8!s|/f1!sb%4f3Q1Bf!&]/+f!&p_$2f0!&9y$!t:&!tT&2f!%r{$69!s|%Q69!s|&6!sN%!s|%6f5Q1Bf4!s|,3!s|&2!t`,g01N=!t\'f0O5f1n20!%^j&!%R3$000i2@3bs!%oi$@i2A3bs1!s3$Ai2B1a!s1$Bi2C1m!s1$Ci2D4seg!%v&$DQ2^Q!w7$!v|/68pB112@!s+$A!s+$!&,i$C!s+$Df0!x&/2Q64f!xA$!yb1Q62O4S6:!%pj4!&`r&62O2S6;O1O2Q64O4S6<!%os$6:Q6<Q4<f!s1'5~Q2`Q6;Q2`!su6!|#$!si%!uL$2f0Q2vg01OFQ61!z,3!tR'2v!s\+Q2_!ut$!zz,!~p$!sZ+4;!%|<$!t7$1!t4&<!&0H/!sI'!sk/!sS%eQ!%|m'p,4HSECO6i2E1R!}\$E!sr$Ei2F2_H!s2$F!x\$2n201!xZ+!s/&!sX$!#3]$?!s2%!u0&3p!u#$!%tS>f0O!%v<+!%sW%!u>%Q48!%zK0!&+S$!&h='B!wx&6!%hq&O2S6=O1S6>!s@/e!&gh$6?O1S6@O2Q!&hf$O2S6AO2S6B!tb,6A!t,&3!sX$C!tf&S6D!tT/g01PMS6EQ1~!%oM$6FQ1D!sx%G!ss-F!%vH+S6H!%vK+6FO2S6IQ2=Q6F!sE&JO2S6KO2S6LO2S6MO2S6NO2g01PjS6O!$Ee'!%xv$6FO3O2S6PO1S6Q!%wJ&dQ6P!#5X$RQ6OQ2:O1S6S!sD&2;O2S6TQ6OQ!vB%U!t\'>O2S6V!s?$!vA$W!s?'@O2S6XQ6OQ1gO1S6Y!t7'hO2S6Z!t2$4O1S6[!t2'5O2S6\!s?$6O1S6]!s?'7O2S6^g01QOQ3PQ4!tt$_Q2=Q1LQ3P!&ep$1L!s?$!s<&42!#3w&!#5_&`!sK&3PO2S6ag01R7S6bg01RS!s|%f1O3pB!#4+$G2H!#3k$GS6cQ6aQ6b!t3'!t$/!sF$d!zd$c!%z2$S7S6e!&&p$6eO1g01ScS6f!&06$TAS6gQ1cf!w|$hf1g01T_S6i!%b<$4g01U=S6j!s5$g01U[S6kg01V?S6l!s;'VjS6mg01WIS6nQ6ng01WiS6og01XIS6pQ!sQ&Q6mQ!sG$Q!sB%mS6q!tU%YXS6!&$j$6O2S6sg01Z;S6tg01ZbS6uQ1cQ!sG&!&Mh%2S6vg01[ES6w!s>$CQ1nO1S6xO2S6y!%|B%[hS6zO7g01\HS6{Q6nO1Q!t_9Q!tZ$Q!tJ$\jS6|Q6vO4Q6zO7O8g01]Q!s\,oO2S6}g01^3f0f2Q3cQ3IQ3YO2Q1bQ3Ig01^ef0f2O2Q3YO3dg01_Q!tu$L!#:X&~i2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$Ji2K4__x!#9j$Ki2L4__x!#3`$L!x]'bQ1cf0Q6Ef1Q6x!%~8$kf1f!y71K!s+$Lf0Q1=!&$Q+p,5HATOPO3i2M7__arith!tI$Mi2N6__sat!#5i$Ni2O!s6%7!s6$Oi2P5cstr!&8J$Pi2Q!s5$4!s5$Qi2R!s5$3!s5$Ri2S!s5$2!s5$Si2T!s5$!#B&$Ti2U!s5$!#7%$Ui2V4cstr!s4$VQ48Q6BQ6NQ6QQ6RQ6SQ6TQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6cQ!{{,cQ1KQ6eg01`0g01`\S70Q1cQ2cO2S71g01aES72g01b1S73Q1cQ71Q!s/&!sP%kO2S74!s4'hO2S75O3O3g01bZS76O2O2Q1N!}#$O3!}1'Q!}+$Q6hf1Q!}+%3O2O4Q!|m&Q6k!zW9!zn@!{d%LO2S77Q6|!|5'!&m>%2S78!{+&Q!{f+!t5V!t&&v!sr4!|ZAQ6|g01cFS79Q!|k'ciS7:!u1-DO2S7;Q!sH%!sN&vQ78O3!sH&20O2S7<O3O3S7=O3S7>!}O+O8Q6}Q6~!|S%!|G%!|>%!|6%!|-%i2W4__x!#J{$WQ!xv,kQ1Lf2O2S7?Q7?Q1kf2!#E]%!#=++f3f4!#<T,!#7l0!|_/!s+$Wf0Q6@Q6>Q1=f6!&AG'M!|H%!|>%!|5%!|+%!{{%!{r%!{i%!{`%!{X-DQ6M!{Xd!s%;KQ6eQ72!{E1vO2S7@!s:1tO2S7A!s:1rO2S7B!s:1pO2S7C!s:%g01dLS7D!s1%e5!s-&V!zZ+E!s\'mO2S7FO3!sr'D!s+$EQ74!s:,5!t71!&o_%2S7GQ71O3S7!%`W$7!%I&,Q76!}??!s+5!}L$;O2f;Q!#;J'f4!s>&7O2S7JO4f2!sU05O2S7Kf;!s5&9O2O4O4f!t42!st%!sL+8O2S7LO4f3!sr06O2S7M!sL+:!sr%!#3&a!~w/3?O2S7N!|O&S7O!~ug!#3y$9O2S7P!t$+Q!t$l2!u&$R!t$+S!t$mWO2S7T!t$+U!t$`!u~&uO2S7VQ6t!#5&/!s+&TQ7RO3Q7P!#55'1!'0:+!tV+W!tVf2SO2S7X!tV:=Q!#7'-22O2S7Y!u8'!{O$Z!|O%NO3Q7Y!tj+!wAa!#8T%Q7XO3!wL$!#C`$!#Cf,2ZO2S7[Q7;O3Q7V!tFj[!t;$!w5%oO2S7\!#:gO!vR&>!vR&7;!v[03PO2S7]Q!vP%!uO$g01f4!sQ$]Q1<O3S7^!#:Q,!s$/!#:]F!#:U$i2X4__x!#Rs$Xi2Y4__x!#^b$Yi2Z4__x!#^j$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x9!s4$]i2^5__x10!s5$^i2_!s5$!#E;$_Q!#95DkQ1Lf7!#L^&f;O2S7_Q!s%%!#Ee$9!#R:&Bf<f=O2f>O!'8n/!sM&;!sM+!#<j/6!#6s$`!#<m%!&X%$f8O2O2f<!&Wr'!#QX$f6!s9$6EQ6Ef:Q1DO2f;!s\%kf;!xg$!#R%%1Bf8!t509f:!#=y'S7aO!#>?'qQ3P!sk%!#RX%!#>;1!s+G!#>_1!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_f0Q2;!';U-!'<%-Q27Q1}Q28Q1iQ25!#?a+3f8f>f?f@fAfBfIOC!#?mcGQ6L!#?mo!#?a1B!#>r'fWS7b!s1%g@!sQ$DO2S7cQ7CO3S7d!sX'b!s+$cQ7FO3S7e!s=4!#>z,!s:+5!#?J5GO3Q7!&hw/!#>vM!#=n%7Q7KO4S7f!#>[14O2S7gf7!#?5+!#>Y4!s+$7Jf3!sK,S7hf7Q7MO4!sa1!#>FB!#=fg7[!#:#'i!#<Yk38O2S7j!t$+k!#=[l|O2S7l!t$+m!t$alQ6t!#87&]Q7X!#=,,n!#=,`v!#<z9!#9K'!s;/jQ7[O3Q!#Lf$!sJ'Y!t^%!#=,4S7o!#NRM!#<w&u!t>,6sQ6vO3S7p!s}$S7qQ7;!t,+!#:PX!#:H$!#:@$!#:8$!#:0$Q!#9B=5O2S7r!s3&!|K$sQ7s!s6&9!#YW$1cf:!#7A%8!#99,6!#9987!#H:$t!#9909O2O2!#8D$!#99&!sg%6EQ7`!#AG%u!#d6%!#87pf0!%&o-f;!#d0+O1S7vQ27!#7p,}!#7s$6f7f9f:fAO=!#7ocHQ6K!#7o~!#7o%Q!#Ol&Q7FQ!#NS&!#6W1S7w!#6Z=7h!#5S-f2Q7f!#6;-!#6x'!sT&g!#60%O4O4S7x!#6%C!#KgC!#K/D!#JOD!#IAa7p!#GM81!{:$y!#GM3S7z!t>ay!~}$!#GE&S7{!#GHOqQ7Y!#IP$!#Fo7!#3A~L!#SB$|Q!s%%!~q17t!#3B$!#EM+S7}!#Dd%4f5!#Dd'6!#Dd$7!#D6$~Q1kf7!#JP$8!#om&7u!#om+!~vt!#Co>8Q1i!~n&!#Ca&BfIO=S81!~qdIQ6J!~qYp-0!wZ:!~w5@!#Bl3A!#C$5B!s:,!#Cp'!#Cb'4!#CC35O3Q7!%yb1!#CET8!#BJ$!#CB&7K!#Bk-!#C8:Lf4!#4M,8Q7J!s,$!#C5o!#B`D!#B$D!#AHD!#@hCg01gi!#3UT!#V\%BO2!#C5,RO2S82!~}&g01hM!sh7f:O6!#UMD!#A,-!#5EU82Q6t!#6W&sQ!#s>$!#UoN!#GV$q!#U3c!#5F:!s+$\i2`4__p!#TE$`!}%?7|Q7rQ!#Aw':!#Ag';!#Ag%9!#@{$0Q1kQ2Bf7O2f=!sK+7!#Ax+7a!#A_%;!#Sr3!#U,%6Ef7!#sl+Q1LQ6EQ1Bf8f9!sS'!#S4~!#S4+`f0Q2DQ!#Ap1!'%f,!#Az1<fA!#uC'A!#69_!#A{m!#A?,!#@I~!#@Ip!#?SD!#>~Kqg01i1!#>u~!#>u4!#>k'7}Q7~Q80Q2=Q7u!#=quQ!#=:`!#FR$!#lx%!$3D:!$1U'!$3='eQ4=f0O6!se/O!#}+$=i2a2V!t9%ai2b5ATOP!tN%bi2c3RS!#|p$ci2d2H!s2%di2e1!wG%ei2f2LE!s2$!$$O$!#}t$!#b{$F!s+$5!$5v'!$;R+1!$5v,>i2g3SBL!s3$gi2h2T!x-%hi2i2P!$6o$i!sk'1!$6c8B!sL$!$Cj%!sR+!t?60!u'$j3_H!s3%j!t#?012!$E'$!$82BBo").
Qed.

  (** cli.c's [read_stage]: 64 KiB of .bss, still zero *)
  (* [comment removed for export]

 *)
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
  Lemma stage_scanN : zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (PREAD_STAGE - AddrU.seg3_lo)) 65536 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.
  Lemma stage_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003) / 2) = 0x3b000%N.
  Proof. vm_compute. reflexivity. Qed.
  Lemma stage_rw_bytes : forall n A, PREAD_STAGE <= A -> A + Z.of_nat n <= PREAD_STAGE + 65536 ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. induction n as [|n IH]; intros A HA HB; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b]. unfold PREAD_STAGE in HA, HB.
    assert (SB : segment_byte_at (seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003) (Z.to_N (A - AddrU.seg3_lo)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - AddrU.seg3_lo) <? 0x3b000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - AddrU.seg3_lo)) with (Z.to_N (PREAD_STAGE - AddrU.seg3_lo) + Z.to_N (A - PREAD_STAGE))%N by (unfold PREAD_STAGE; lia).
      apply (zscanN_sound _ 64 _ 65536%N stage_scanN). unfold PREAD_STAGE. lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some Tgt_checksum_fuzzer_dsl_ubsan_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      destruct (Z.leb_spec0 AddrU.img_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg1_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg1_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg2_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg2_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg3_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg3_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.img_hi); cbn [andb]; try lia. reflexivity. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with AddrU.seg3_lo by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by (unfold PREAD_STAGE; lia). reflexivity.
  Qed.
  Lemma stage_init : STG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#$&1p%1p%2p%3p'2g019Gg011\S10g00;CS11g004WS12g0055S13Q!s%$g005ZS14O1O1S15O1S16O1S17O1S18O1S19Q19g01:;S1:g002eS1;p,1mg01iXS1<g00?CS1=g01<NS1>g01jfS1?g01kkS1@f0O2g00@AS1AQ1>O1O3O4i202sjpB0120g01m5S1BQ18g007?Q17g00?cS1CO2S1DQ1@O3S1Eg01mTQ1@g01n3S1Fg009GS1GQ!uB'!s%C6O1!u]%H!s/%!s$3S1IO1S1Jg012<S1Kg00NDS1LQ1IQ1Lg00MjS1MQ1Lf0g00NbS1NQ1JO1S1OO3i211z!uG$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g015SS1P!s>%O2S1QQ1Og01nSS1RQ1Ig00clS1Sp,2rcO1g001ES1Tg00PkS1UQ!uiN!s%?g00T=S1VQ!s%93Q!sA<!s%5!yV&W!vw9O1S1X!sA;!s$Mg00e:S1Y!v6&O2Q1UQ!s5+!v5k!u^@!u<fO2O2S1ZQ1Ag01S7S1[O1Q10Q1[O1g01T_S1\Q1L!s3$U=S1]!s3'XIS1^g01V?S1_!s;'VjS1`g01WIS1aQ1ag01WiS1bg01XmS1c!zw$1[ES1d!z-$!|a$eg01\jS1fQ!s<&!zD$gO4g01[hS1hO7g01]QQ!t6&Q1bO2S1ig01^3f0f2Q1Pg014SS1jg0153S1kO2!{Q$jg01^ef0f2O2Q1kO3dg01_Q!tJ%f!~Z$S1li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!xV$C!tu$f0i257__arith!sD$5S1mi265ATOPR!s8$6O2O6Q1NQ1@!vB$o1S1nO6O3Q1Mg012ZS1oQ1@Q1JO3S1p!}e$oQ1J!s+$:Q!#55$!ye$V!y/4!y5/3!s/1!s+%!{p$O1S1qO1S1r!xf,S1s!x{5S1tQ1=Q1>Q1?f0Q1BQ18Q1Df0O3O2Q!#6//71npB0127!t~1MQ1of0!uB$!sE'P!sE%O2g00O!sx%!s~&!ui&uO2S1vg020=!s>0wO6!sw%Q1v!s9&xQ1xg020_S1y!x3$0!ta$p-0i282cspB1128S1z!#5?$O1g021ZS1{!sP-!sA$!s4%O1S1|g022Ap-0!s%%g022_S1}O4S1~O4S20!wK,O2Q1yQ11Q12Q1HO1S21O1S22g01M[Q18O1pB1000S23!tk$z!s5'4Q1MQ23O1S25Q1{!sC%!tq'Q20O4S26!t6%O1!t2$0g01L\S27O1Q23Q24!sq'8!u5&27!u5$29Q1{!sH%Q25Q26O4S2:Q1:g023=S2;!sR'Q28!si'<!tQ$!s=+Q29Q2:O4S2=g023jS2>Q2<Q!s4$4`S2?!sR0:Q2?!t>'6Q2?!uB&20!s2$!w'-~g025W!s1$}g026HO3O4!s$&3Q1:O4Q1;g0279S2@!t1+1;O2O8!{X$2@Q23!w=%O8Q1tQ2@!t;$tO2!zc+!z5$uO2S2A!z],!sD-v!sD&B!sD-2;!sD$!ty%!s-'i291l!yT$9S2Ci2:1a!s4$:S2D!vM$>Q2C!wA$!s[${!sf3Q1|Q1|O4S2EO4S2FQ2>Q2DQ2F!v5$!sc$2E!vA-!s^-g027eS2G!zS,!vB'=!sI%2AQ2B!u,$oQ19Q1>i2;2b!{R%;S2H!s/$7S2I!tf$oQ2H!|E%!tw&9!ue$MQ19O1!u8'O4S2JO4S2K!tw$IQ2K!tk$!sc$2J!s2$!s^+!tR$G!s^&!th%!w?%vg028T!~V+!||$9?!tH&vQ1Jf0O6Q1uQ1u!x'$9!wT$O:!wS'!s-+!xo%!s9/O2O:O;i2<5lemmapB012<f0g029n!#5i't!t#$2Q1TQ1UQ1tg003mS2LQ21f0O2S2MO2g00bgS2NQ2Mg008jS2O!s_$NQ1v!#;D$O2g01HXS2P!#3q&o!sx+Q!ss%2O2S2QO2S2RQ2NQ2QQ!sl'f0O1O2S2SO2O2!#5H$f0!v;$wO6!sm3!sP$TO2!sj$T!sj'OO2S2UO2O2Q2!#Bd$O!s+$!sb13O2S2V!sb&V!sb%!u[%W!tI+1f0Q1IQ1R!s+$!#C7&Q1ZQ1n!#D$&!#9}$Q1IO3S2Xg02;>S2Y!t<34O2S2ZO2S2[!t?$ZQ2UO2S2\O!w4$!s<,O!w=$2;eS2]!#;[&S2^!vv%S2_g02<B!sV$\!s\2Q1Lf0i2=1x!u2$=Q1LQ!sj$f0!uE&=S2`Q1IO1S2aO1S2bO2S2cO2g02<k!st$[Q1Pp-0Q2[O2Q1M!s1%Q2[O3eO3g02=QS2!#?9$LQ2N!t@$!t;&!s4$Q1Lg02>6Q2Nf!yH$O1i2>1y!sJ$>!sP'ZQ2ZQ!#GF$2ZO2Q2UQ2cg02>T!t$&!s%/2O!t4/!s19!sJ$!s%$P!tP%?:!t[+?]Q2O!t[&4O2i2?1m!s]$?!#<=&t!s%$!y?%tO2Q1OQ2bg02@AS2e!zz$!t]+N!s%$!t]9o!sj'!{%&!s>'JQ2aQ2e!sA$!sr+F!sa0NQ2`g02@f!y}$IQ1QO<S2fO<OBO<O6f2O4Q2_Q2YQ1p!z522^O3S2gQ2d!t+'!#4W&N!#;U'1oQ1og02AS!sc+f1!sI$!tx$3!sZ%!vB$3g02B0!vM&3!w}01@!{R,P!tQ-O2!uZ'fO<S2hf7O4S2iQ2gg01PjS2j!s[&!#Cj$!s['S2kg02BS!{J,lg02C5!{t$N!s<'!u#&2^!|n$O!#4H'IQ1C!sD0CO3!|/%m!s5$LQ1mi2@2z3pB212@i2A2H!s2%Ai2B4cstr!s4$BS2ni2C2E0!s5$Ci2D3Ha!s3%Di2E7PSTAGE!#EO$E!#EU-TQ!#4j2!u<$oO2O2p,4NONEf3!#3;32XQ!v:$Q!v5'2kQ2lQ!u,,LQ1AQ!#JR2AQ1L!#5C$pQ!#JO+U[S2q!#I:+`Q1a!s%$bg01giS2r!sB7Q1^!s=9c!tJ$!~;%tO2S2sQ1fg01YX!s9$4O2S2tO4Q1hO7!skA2tg01i1S2ug01cF!s9$sQ1gO3S2v!sh&O7S2wg01\HS2xQ1aO1Q!t~^!#P$Lr!#Hr4!#H|,2yO2Q1fQ!u_LQ2u!tRU!s%+W!t[?!ta'zO2!vR+O8Q1iQ1l!#Mn$!#Mb$!#MY$i2F4__x1!}c$!w9$!#9w&f0O2Q2Nf0Q!zZ%S2{!sB&2yf1!sB%1Q!t5$2!#FO$pB112Ff0!#:Y%:O2S2|f7O!t?%5!|`%!|Z%!|R%!|I%!|1/!{^S!#JL'!s%%!{m6Q!{a,Q!{\9Q2wQ!ybAg02COS2}!sd9!sY:1hMS2~!sB7f3O6!y7Q!#P~'!#Pf1!#PH1S30!s,%1!xj/6!|0;!uGP!|^TV!#S,33!#S#3VQ15O1!s$CS32!|m3!vw:4O6!ug~!ugHV!up1!ug2q!uN13!s3/4!s3/5!uhJ5!uh~!uhD!xT2VQ33O1S36O1S3!#Rt$38O1S39!uP/:!uPJ6!uP~!uPG!uJ+7!u4,!u:';!u:J7!u:%g02D3!sG7O5!}X$7!#7J@!#7B$i2G4__p!#7P$Gi2H4__p!#D\$Hi2I4__p!#BW$Ii2J4__p!s^%Ji2K4__p5!s4$K!#6/5!#7~%Tf!#7y%31!#NI$2DWS3<!#8%$!sH%Q1UQ32f1O2f3O2Q!sC65!sC$4!sC9:!sC$5!sC9;!sC$6!sC-g01R7S3=!#L1$!#9]2!s+$G!s+$!#S~$I!s+$J!s+$Kf0Q2NQ2|!xD<1VQ36!xG3O!#:u$!s^4VQ!{%/!sJ;13Q38!ssE3Q!~H/O!#h{$!sG$!#7d$Q2|O2Q2|f7O7!#<#Lg02E4g02F:Q2VO2eO3i2L2Ha!sD$L!s+'0!s+':g02GKQ1JQ1t!#<b7YQ1pQ2gQ2hf3O4S3>!#ER>!#<`1!#hv%!#<e'!#;1@s!|X$s!#Ao'!{j9!#Rs%1tO2f0!v5M!s]$<!s]$e!#q50UQ2WQ2o!#T_&!u{7!uk~v!uk$v!ukF2o!tt$!ukQO!#Vy9!uK,n!s]5O2S3?O!vQ$2UQ2O!vW$IO2O2eO4!v>~!v>61e!y'MC!y'V!#jG-UQ2Sg01?`!}]'!#tb$3@!s6$HO1S3AO2S3B!#\E&!y^6!sC+!y^Tg01QOQ3@Q3A!#35$1CQ3@!~t&C!s<0B!#5W,000!sH'@O2S3CQ3=g01RS!sq%f1O3pB0!sR$012LQ!sG$!sX'!so/12!{1gg01f4!#<9+!u7$21O3!{FI3B!x-,i2M6__sat4!s6$Mi2N!s6%!xH%N!xNIOQ!{0%vQ1wO6O8O2i2O1H!sE$OQ1@f0O6i2P1!sW%P!#r<-<!#i',@Q1EO!#p}/eO4o").
Qed.

  (** any zero .bss range inside segment 003's FILE-backed bytes, by one hex scan (generalises the read_stage lemma above; DSL edition) *)
  Lemma zero_rw_bytes : forall (LO : Z) (N : N) n A,
    zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (LO - AddrU.seg3_lo)) N = true ->
    AddrU.seg3_lo <= LO -> LO <= A -> A + Z.of_nat n <= LO + Z.of_N N -> (Z.to_N (LO + Z.of_N N - AddrU.seg3_lo) <= 0x3b000)%N ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. intros LO N. induction n as [|n IH]; intros A SC HS HA HB HN; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b].
    assert (SB : segment_byte_at (seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003) (Z.to_N (A - AddrU.seg3_lo)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - AddrU.seg3_lo) <? 0x3b000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - AddrU.seg3_lo)) with (Z.to_N (LO - AddrU.seg3_lo) + Z.to_N (A - LO))%N by lia.
      apply (zscanN_sound _ 64 _ N SC). lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some Tgt_checksum_fuzzer_dsl_ubsan_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      pose proof reserved_top_plain as _.
      destruct (find_segment psegs A 1) eqn:EF; rewrite p_find_segment_1 in EF by lia;
      repeat (lazymatch type of EF with context [if ?c then _ else _] => destruct c eqn:?; cbn in EF end);
      repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H | H : (_ && _)%bool = false |- _ => apply Bool.andb_false_iff in H; destruct H end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; try lia; congruence. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with AddrU.seg3_lo by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by first [exact SC | lia]. reflexivity.
  Qed.
  Lemma zero_rw_cells : forall (LO : Z) (N : N) n A,
    zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (LO - AddrU.seg3_lo)) N = true ->
    AddrU.seg3_lo <= LO -> LO <= A -> A + Z.of_nat n <= LO + Z.of_N N -> (Z.to_N (LO + Z.of_N N - AddrU.seg3_lo) <= 0x3b000)%N ->
    (forall a : word, A <= bv_unsigned a < A + Z.of_nat n -> m a = None) -> (1 <= Z.of_nat n) ->
    rw_cells psegs m A [CB n (repeat (Z_to_bv 8 0) n)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "##w0p%1p%2p%3p'2g00NDS10g02I4S11g012ZS12Q10g00MjS13g014SS14g02IRg02K!s8$4S15Q!s%~!s%~!s%%g013US16O1O1S17O1S18O1!s$~!s$@g02L0S19g01PMS1:f3g009GS1;g0055S1<Q!s%Cg00T=S1=!s4$!s+&g005ZS1>!tOEO1S1?O2O1f2O4g0153S1@O3g00PkS1AQ1?f4O2Q1Af5f2!s/$g008jS1B!ty$NbS1Cf4O1O2Q1Bf6g00D>S1Df5O1O2O2g02LNS1EQ19Q1:Q1Bf7Q1Df6!sW%!tG$g004WS1FQ!ubF!uW$=!s/-!uX$S1G!uYCHO1S1IO2g00;CS1JQ!t>9!su&KO1S1L!sb'MO1S1NO1S1Og001ES1PQ1A!ub$3mS1QQ1Nf0O2S1R!t-$bgS1SQ1R!v-$Q1Cf7!v%%O2Q!|c$M[Q!tN&LO1S1TO1S1UO1S1Vp,1mf!y'$1\HS1WQ1UO1O3pB1000i201apB1120Q1AQ1;!t|$!t-+g020=S1XQ1Ug007?Q1Tg00?cS1YO2S1Zf8O3Q13Q12g00OBS1[!sP$1m5S1\Q1UQ!sI%O2!sO,Q!sJ$Q!sE+9O3S1]O2S1^f9O3g020_S1_Q10g011\S1`g01<NS1aO1p-0i212cs!u$$1S1b!sz$0!{X$1ZS1cQ1`Q!sP&!sA$!s4%O1S1dg022Ap-0!s%%g022_S1eO4S1fO4S1gg01:;S1hg002eS1ip,1mO2Q1_Q1OQ1V!vN%S1jQ10Q1b!s5'k!t5$jO1S1lQ1c!sC%!td'Q1gO4S1mQ1hQ1iO1!ss$`g01L\S1nO1Q1jQ1k!sq'o!u$'n!u$%p!sv$jQ1kQ1lQ1mO4S1qQ1hg023=S1r!sR'Q1o!si'sQ!uy&!s=%Q1pQ1qO4S1tg023jS1uQ1sQ!s4$4`S1v!sR0qQ1v!t>'m!s2$!uB%gQ!sO&!vv'fg025W!s1$eg026HO3O4!s$&3Q1hO4Q1ig0279S1w!t1,iO2O8p,1mQ1wQ1j!v~%O8f9!s6$0f9!{O$?CS1xQ1ag01jfS1yf:!yB,:O3S1zO2S1{g00@AS1|!xN%3Q!sZ$Q1y!yu'!sL$}!s-&~Q!sO-r!sO$!uE%!s-'i221l!yk$2S20!{v%S21!vl$aQ2!yb%!sV$c!sa3Q1dQ1dO4S22O4S23Q1uQ21Q23!vT$!sc$22!v`-!s^-g027eS24!ze,!va'x!sI&{Q1~!u$$2!sJ$UO1S25Q1ai232b!{l%3S26i241n!s4$4S27!ts$2Q26!}#%!u+%!s]$Q13Q25O1!uE'O4S28O4S29!u+$7Q29!tx$!sc$28Q1v!s^,!t_$24!s^&!tu%!wc$}g028T!tq$!t=%g029?!tG&}f:f0O6Q1z!s%$w!sv$zO2O:!wY'!s-,w!v9,!wt&2O:O;i255lemmapB0125f0g029nQ!}W%f8Q1]!}W$PQ1Af9Q1RO2Q!#6$'9Q1CQ1}!#6%&g01HX!#425;O3O2!s>$!sl$;Q!#6}$2O2S2:!sv%2:Q1Bf;Q1Cf0!su'!t_$4f0f;Q1X!sq-6!sn&:!sn&1O2S2;!sn&;Q1Bf:Q1Cf;!sn'f5f2g00clS2<p,2rcO1!sh%Q1;!#:U?!s%M=!s%:!sA>!s%/!#;P;S2=!sA;!s$Mg00e:S2>!ur&O2Q1AQ!s5+!u{~!u{&=Q!u<gO!yE$?g02;>S2@Q!#@,-?Q1Df>!#@,'S2AO1S2BQ1I!#A3%2;eS2CQ1YQ2AO2S2D!ul$HO1S2EO2S2Fg02=QS2GQ11Q10!t'$D!s`%LjS2HQ2BQ10Q!si$f0O2i261x!z^$6S2I!tT,0f0!s<%!t_'!ta,J!}p$@AS2K!t0$!t6%0!u;$!s]/Q2I!s@'3Q10g02?:S2L!sW%g02MJQ19!|3$4!t^%Q2L!sW%g02?]S2Mf0O4O2O3f0g015SS2N!u2+!sR+Q2MQ1Y!sN$2g02MnS2OQ!sO<;!t>%O2O2i271p!t{$7f0O1Q!s]=g01eVS2P!sb,!s],i281zn0112800030010127!s'$!vt'QQ2AQ2J!t+'JO!#5W$0!s=%O3eO<Q1IQ2E!sH'!x7$RO<f7O4Q!x@$NSS2Sf?O1!~J$YQ1Df?!#BU$1PjS2T!sA/C!sA'2BSS2U!s:$!xD$BQ1DfA!x7-V!sL$C5S2WQ1PQ1S!un$V!tn,C!s7'S2XQ2V!#5S$P!}'$VQ1Y!sO,XQ1YO3O2O2!s[&!t@%CQ1DfB!#H;+2!vq&!s%&|g01S7S2Y!#;3$2YO1g01ScS2Z!#C\$TAS2[Q10!#6_$\f1Q!s5%3O2S2]O4g01U=S2^!#C`%1U[S2_g01V?S2`!s;'VjS2ag01WIS2bQ2bg01WiS2cg01giS2dQ!sQ&Q2aQ!sG$Q!sB$XIS2e!sB;mS2f!tq%YXS2g!uD$>O2S2hg01\jS2iQ!s<&!#IL%2S2j!t~$[hS2kO7Q!t&9Q!s}$Q2jg01i1g01cFS2l!s9$h!sx'!#K=%2O3O4Q2kO7O7S2mQ1WQ2bO1Q2mO8g01]Q!t-,cO2S2ng01^3f0f2!y}$4Q1@!x-&4g01^ef!w+$Q1@O3dg01_Q!t;$Yf1O3O4S2oi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!{k$<i2=4__x!|F%=i2>4__x3!s4$>!y#-PQ1Af0f!yF$Sf1Q1B!td%!yQ%!sD$1!tt%Sf2Q1Bf1f3!#<P&100!#Bn$<!s+$=!s+$>f0Q1CfCO1!#<P%9O2fBf7O4i2?7__arith!u#$?i2@2z3!s2$@i2A2H!s2%Ai2B5cstr0!s5$Bi2C4cstr!s4$Ci2D3HN!sA%Di2E5ATOPR!s5$EO2i2F2Ha!s4$F!ub$!s+%0g02O6f;f:f9f8f7f6f5f4f3O9Q!#=m+2?Q!#8i1<Q1D!#>I$!}u&pO1S2q!#8i&!}d'pO2!#3H%rQ!#8T3Q2HQ2qQ!#87'<!#871;!#87/sO1Q!#82E2QQ2pQ2s!#4m&s!~v,pQ2s!#57/RO<f4O4S2tQ2rQ2Sf<!#5&-<!|8%uQ2T!s?/C!s?'vQ!#4~$!#;A$wQ!#4f/A!tE,DQ2A!#4[-A!#4[/D!#4['S2x!#4^/@!#6W'!#4^%S2y!z]-xQ2Yg01aES2zg01b1S2{!~d%`\S2|!sJ$7O2Q!s<$Q!s7&5Q1!#Vm$!s6&6O2O3S2}O3S2~g01bZS30O2Q1|Q2Y!#K?$!#5a$Q!#5\'_S31!~%$f!s;&Q!s6'2Q2\O4O4Q!#5Z%Q2_!#3]8!#3t?!#3^$GO2S32Q2iQ2h!#3`%!#3[+!s}Ug01[ES3!w9$!ye$34Q2iQ32!t&4!tj?!sf&YO2S35!tj0O8O8Q2nQ2o!#4@$!#44$!#4'$!#3{$!#3s$!x''Af1f!w-$AQ1?!#\:%Q1Yf!#3C-!#3I1f0fBf?f<f=O4!#3'$!~}%!~w%!~n%!~f%!~_%!~V%g012<Q12f9Q1!t3%!#J}$!#J,$g01?`!#F$&!#[6$36!s6$MO1S37O2S38!#JP&!~n2!|B/!|3,2vQ2wQ2xQ!zj$g01QOQ36Q37O!#LN$YQ36!ud'!s<08!up1!sH'6O2S39g01R7S3:g01RS!sv%f1O3pB0!sW$012FQ39Q3:!s]'!st/12F!#Y3$!|K-!|Q,Q2z!|118O2S3;Q2}O3Q!{r%!sM0g01dL!s-%e5!s]$P!#;I%Q3;O3Q2~!s^+!|R'!|T3!s+1]f5!|P'O4f2!s='[Q10f5O2!sD/O4f!si2!sL$4!sL1!sX1!}CBg02P^!{Y9!#?r:hMS3<!sB7f7O6!~;H!#er'!#ej&2S3=g01Z;g01Zb!sP$l!sV-LO2!#?V,K!#?V$S3>Q34O3S3?!#?a'!u':!~4B?!~i$5!~i'!uS:8O6!t1$!#44]Q3=!t9$!#8H$EO2!#50eQ!#Bp+jO3S3@!t0$>!#5-P@Q2ig01f4Q!#5<'!}]%N!#C^+8!#5:J!#B#$i2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__p!#Bm$Ii2J4__p!#3l$J!}a92WQ1Pf5!#;{$f4!#;h%2f3O2S3A!#7y%B!#<T,3BQ1YO2f6!#C4$Af5!w7$!sA$AQ1Bf4f5!sA&Q1Bf3f4O2!#433!#CN:!s+$G!s+$H!s+$I!s+$Jf!#Pk%f3Q1YO3!#51%!tz%DQ1DfC!#=d,f3!s8&fDQ1CfBO1fAf4f7f=O!vs%?i2K6__sat!#8>$Ki2L!s6%5!s6$L!#8NFQ1^!#[++9O3O6O8O2i2M1H!sG$Mi2N2Hn!wB$Ni2O5NONEq!s5$Oi2P2HN!s2$Pi2Q2HB!s2$Qi2R2HA!s2$Ri2S2HS!s2$Si2T2SC!s2$Ti2U1!sI%U!s+$4i2V1!sr%Vi2W2LO!s2$Wo").
Qed.
  Lemma aefext_scanN : zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (PAEF_EXT - AddrU.seg3_lo)) 4096 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.

  (**            's statics, still as in the image: all zero (DSL edition) *)
  Lemma allocinj_cellsI_init : allocinj_cellsI m.
  Proof.
    unfold allocinj_cellsI, PAEF_BLOCK, PAEF_EXT.
    pimg_chunk0 NONE m AddrU.d_allocinj_armed%Z [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 z64; C4 z64] H1.
    pimg_chunk0 NONE m (AddrU.d_allocinj_armed + 16)%Z [C8 z64] H2.
    split; [exact H1|]. split; [exact H2|].
    apply (zero_rw_cells PAEF_EXT 4096%N); [exact aefext_scanN | unfold PAEF_EXT; lia | unfold PAEF_EXT; lia | unfold PAEF_EXT; cbn; lia | unfold PAEF_EXT; cbn; lia | | cbn; lia].
    intros a Ha. apply NONE; [unfold PAEF_EXT in Ha; cbn in Ha; lia| unfold pcrt_written; cbn; unfold PAEF_EXT in Ha; cbn in Ha; lia].
  Qed.

  (** dsl.c's statics block, still as in the image: all zero (DSL edition) *)
  Lemma dslc_cellsI_init : dslc_cellsI m.
  Proof.
    unfold dslc_cellsI, PDSL_STATICS, wz. exists (repeat (Z_to_bv 8 0) 3), (repeat (Z_to_bv 8 0) 3). split; [reflexivity|]. split; [reflexivity|].
    pimg_chunk0 NONE m AddrU.d_dsl_alloc_armed%Z [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3);
       C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 48 (repeat (Z_to_bv 8 0) 48)] H. exact H.
  Qed.

  (** the stdout pointer chain in the relro page (GOT slot of `stdout`, the `FILE *const stdout` cell), as in the image (DSL edition; su m0040) *)
  Lemma stdout_ptr_cells_init : stdout_ptr_cells m.
  Proof.
    unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST, wz.
    pimg_chunk0 NONE m AddrU.a_dsl_vnote_v_1%Z [C8 (Z_to_bv 64 AddrU.d_stdout)] H1.
    pimg_chunk0 NONE m AddrU.d_stdout%Z [C8 (Z_to_bv 64 RSTDOUT)] H2.
    exact (conj H1 H2).
  Qed.

  (** the relro page below the allocator's GOT slot is never written by the start-up: the image shows through (DSL edition) *)
  Lemma harness_cells_init : harness_cells m.
  Proof.
    intros a Ha. unfold PRELRO_LO, PRELRO_HI in Ha.
    apply NONE; [rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; unfold pcrt_written; cbn; lia].
  Qed.

  (** the statics the target_* calls read, still as in the image ([RDriver_iface.trun_cells0], DSL edition) *)
  Lemma trun_cells0_init : trun_cells0 m.
  Proof. exact (conj allocinj_cellsI_init (conj dslc_cellsI_init (conj stdout_ptr_cells_init harness_cells_init))). Qed.

  (** the stderr FILE exactly as in the image *)
  Lemma stderr_file0_init : stderr_file0 m.
  Proof.
    unfold stderr_file0, file_cells, wz.
    pimg_chunk0 NONE m AddrU.d___stderr_FILE%Z (file_cells (Z_to_bv 64 5) 0 0 0 AddrU.f___stdio_write AddrU.d_stdout__buf 0 2 (Z_to_bv 64 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)) H.
    unfold file_cells in H. exact H.
  Qed.
End InitFacts.

(* ================================================================== *)
(** ** §4 Facts out of [RHEAP]: the libc head cells [exit] needs, the canary cells *)

(** four arbitrary bytes are some word's [le4] *)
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

(** any byte of [       ,        ) reads and is writable, whatever the overlay *)
Lemma libc_head_byte : forall (m : mem) (a : Z), AddrU.d___libc <= a < (addr! (AddrU.d___libc + 0x8)) ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof.
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = AddrU.d___libc \/ a = (addr! (AddrU.d___libc + 0x1)) \/ a = (addr! (AddrU.d___libc + 0x2)) \/ a = (addr! (AddrU.d___libc + 0x3)) \/ a = (addr! (AddrU.d___libc + 0x4)) \/ a = (addr! (AddrU.d___libc + 0x5)) \/ a = (addr! (AddrU.d___libc + 0x6)) \/ a = (addr! (AddrU.d___libc + 0x7))) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute; discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m AddrU.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _).
  destruct MREP as (_ & _ & (_ & NL & _) & _).
  destruct (libc_head_byte m AddrU.d___libc ltac:(lia)) as (b0 & R0 & W0).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x1)) ltac:(lia)) as (b1 & R1 & W1).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x2)) ltac:(lia)) as (b2 & R2 & W2).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x4)) ltac:(lia)) as (b4 & R4 & W4).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x5)) ltac:(lia)) as (b5 & R5 & W5).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x6)) ltac:(lia)) as (b6 & R6 & W6).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x7)) ltac:(lia)) as (b7 & R7 & W7).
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
    + replace (AddrU.d___libc + 3) with ((addr! (AddrU.d___libc + 0x3)) + Z.of_nat 0) by lia. exact R3.
    + exact R4. + exact R5. + exact R6. + exact R7.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|].
    intros i Hi.
    assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbn [Z.add].
    + exact W0. + exact W1. + exact W2.
    + replace (AddrU.d___libc + 3) with ((addr! (AddrU.d___libc + 0x3)) + 0) by lia. exact W3.
    + exact W4. + exact W5. + exact W6. + exact W7.
Qed.

(** the canary cells are part of the allocator's representation (guard value 0) *)
Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in G1, G2. split; [exact G1| exact G2].
Qed.
End CANSEC2.
