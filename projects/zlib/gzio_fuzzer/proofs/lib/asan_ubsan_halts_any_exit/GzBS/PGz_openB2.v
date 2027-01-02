(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openB2 — gzopen_okAW, the NULL return

    gz_open's section of record (the callees, the laws, gzopen's entry), gzopen's post [goQ] (gzopen_stmtAW's,
    for the entry), and [goS_free]: from the free of the state (0x87748, a0 = the state; a rejected mode, '+', or
    after open failed and the path copy is freed) through the runtime's free ([RtCalleesB.free_specA]) and gz_open's
    epilogue to the NULL return, refining [gfree (Some p) ;;; ret None] by 0 bits. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB KitB WalkB RtCalleesB IcptSnB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsBW GzOpenBW GzLibContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import RzCPSI WPathA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzOpenB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW GzWriteCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA GzSzA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzStrlenAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2 PGz_openBW3 PGz_openBW4 PGz_openBW5 PGz_openBW6 PGz_openBW7 PGz_openBW8 PGz_openBK0 PGz_openBM PGz_openKit PGz_openB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGz_openB2 () := KReplay.lz_vm "#&L&I47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K!t`=N02!sD=8positive!sKI3!v8<6option00I!utd4GzBS;PGz_openKit8goA_junk00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uGG1I!sw:?!s<23Run6config!xPg!uZ$:!uZ'B13goIK!z4A2!zT=prod!xr/!sF81C56Stdlib6ZArith6BinInt1Z3add!uIe2Gz6GzDe!s_$en!zP>Z02!t=o=GZ_STATE_SIZE!vdB1!tHe3Lib4Step8rw_cells!szi6ImageA5bsegs!v]@3C!|srBW17goA_fr!v>gGzB?GzLibContractsB;errno!vL$A!vLi3Arr5u8arr!ybh5GzRel8gz_bytesC!y\;3app!wb@1!wbu6!wb%in!}x<2lt!sB>e!#3@15Logic2or!#:h-!s@/eq!#5:f!}X,7GZ_READ!szo8GZ_WRITE!u983and00!#5H<pow!s^,5Lists7ListDef6Forall00C!#<e?7Z_to_bv!#67oLOOKC!uF8no!xP=3sub!#?[o9rt_creditK!uTg;Gz!~h+5gz_fn01!w|3Peano2le00!}1<6length!u`p7rt_live!tC23Nat!#;\h3Lib2FP4frm!#DGp4ASTA!#@LJ5State5Model!~S:4True00!sxK>Riscv!sE+=machine_state!#3Df3Lib6M!u-$2MS!svi5Frame3mkR!tnp6ret_pc!#?`;!#GB&!#A+e6Common8PropExec7seg_rom!#44g9GzEnvLaws8env_laws!s~r;law_mem_inv!t%r7law_stk!s}r=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xush!x/wpo!w&s?law_frame_local!t,r>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|T%;!t-c!#UJ123GoS5Entry3goQ!#94C1I!uXg!#E@&gzst!#WouM5goM_g!s~e3GzB<!#Df,B8ERRNO_IV!t&fLib3Mem7!#:$k!#`?-ART!tqi!#@<%stkC4!#Ip%!#Kp$4List2In!#Q[<fst!sC=snd!sw74incl!#\R;3nat!#caq9rt!~}%s!s}p6rt_sp0!sztv!#;8f!{=49live_keep!#3g~9goS_sp176!#R3@;bv_unsigned!t^~y7goS_usp!|7o?stk_of_!#_{'!#S5:6of_nat!tJjCells:!t@$_size!|i+9micromega;ZifyClasses7rew_iff!sMB5mkrel!u934Znat5Nat2Z6inj_leK!#Z^:1!t/B6mkapp2!t0+5!t/$8PeanoNa!#R_+!tP=7inj_!#S&g!|w-:FRAMES_MAXK!#49?2!sEA1!u/>9is_nonneg!y9<>pow_po!sND:pow!sJ'!w659SatDivModCZ_mod!sP&!s{C6modulo!#71;:comparison!#]y=7!sL%eI!tf5:ZM!y%,!s\$!w}$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#or<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#t%>!sF$1!t@A=!t@0C!y}<4find!#dM78eq_ind_r!#4;o7call_ok!#A+pSTACK_WIN!s}p8RT_!t$$!#75pU!t|%TOP!#g0s9gz_callee0;!#3CE8!|sI3!#;X9x!#qOf!u827gz_post!#DEu5env_A!u$t5ow!#C`~!#R%$R!zAqrt_after_fC!#hjX6ms_mem!y/83and0!#{:i5WalkB9asta!#YE$!t?76!#4X$!#vv9x!#vvi!xb0keeps!zbv4TP_A!}L+7Sorting;Permutation!s2/03C!sQ?B!s2-_!#w$$!v$t9!v$$_ni!t%f!#XF2;goM!s1$_ok!#4|E5!sJF3!#4_t!to&!t#t6api!s~h!vu39goM_fre!#h<i!v'0mode!u'kAW5GzSzA5sz!sym6GzPotA9pot!uzz3gzf!#7Tf6D_defs7!#`2$A!#c0d!#Sa+4cell00K!syt2!zlu7goM_!vqh!$@R33ga8!s}v4ga4!s~z56!s~v5ga13!t#{52!t#z60!t#{8!t#z76!{&y4!t~z0!v#{2!u${4!x%|!{+{84K!#Tu?!#\:/!#XbD5Psatz06!sOK2!tLN!#Ya6!#]B+3!sD@1!#PwH5!#ZID7!sIE4!#K\+!$?+82!#`o<div_mod!$=m<mul!sC=div!sC<=mod_pos_boundK!#bgF2!#Mu7!$8c$!$MJi9LiaTuning9zify_done!#GmE6!w%C!#Uoh!$Iw$5fp_of!ufi!#o=$9stk_merg!$%ve!#O%3@!#t+'_perm_rI!v%jLib6gzmode0!#;Bv8goA_fu!#P2i!t~%7pm_mode!t}sBW47goA_dir!t|n8pm_leve!uxo;pm_strategy!{%i!$X5%o!$X5j1B7D!#du&SP_GUARD!#J8t!#a`t4cst!#hjfA6Shadow3acc!#}6~7goS_sl!#ipp7f!#{h%!|ou9goA_pm!#W%l!}t4rej!#oKA!#P^t2:goS_lv!#nBs5mc!#i,g!#o=-fdfs_onl!#3@i5RzCPS:mat_stabl!#;Dv4obsFC!$l/M9cfg_mod!#6tf3GzH;GzioNodesMF<fs_refus!uclH9!t,+9open_n!#:|g!t$18bytes_of!#E@<lo!#;?ogz_oflag!szn:pm_cloexec!s|n7pm_exc!#=8rnonbloc!#fCh!$CU%;O_LARGEFILE!$,n<shif!#:epSHB!#7Wu6goA_s!$jgu29goA_flags!t'u56GOA_R!$]AfGzA7ImplMAW8i!s-%k!#>m~5goM_!#:Ap:af_sp0_win!#SLD5!#S'<mod_add!#P6E7!#w:75Fals!$bor<!$AZ&_li!#<up?af!$G:%_ran!#PBf!$,:-SEGTOP!$#~f!{c2K09wk_evt_eq!u%qentry_!#@{f!}f47!}f$M!#_UsBW1:GOA_MALLOC!~mh!$$&%8asta_pin!{4i4Exec3ev!v{xgoA_w5a!uuo3!upi!sv+:!vm$un!s}h4Spec5Monad1M!sup5mbin!%0oh5GzOps7gmalloc!syn5gb!$Bt>3sum!$/Ai!t>%6c!z#$!#F3<eqb!t=h!#B?%9GZ_APPEND!wNoc_lsee!#D8o8SEEK_!tvq4gret!tspset!#`:$!#TA;andb!u9kLib9pm_direc!u>p6g!#bPi!x-3CUR!z|pset_start!y+n8gz_rese!szo5gfre!#\OtK0;wk_callAu0!|}f!$gg&5wr_!$\7j3Mem!#T;%at!$Z[A;!$\3%_rev!%+1Qevent00I:!u&g5ITree3Exc3exc!#H3j!s|%5tpath!$3PiNodes4n!#o5i!#Ev,<unwind_ok_c!%3`p9ALLOC_RAS!{uj!#O`,;goS_site_m!#xF82or!%?ov37goA3_s!%Lou8goI_envA!wKqrng_clas!$Gfi!#EN$=pin_!#eFn!t$+>pin_!#eJn!#lm-rt_ceil!t~o;!sz&_vsh!$of~9goS_!#jSt8LIVE_MAX!$]'8!#7H$fl!#7tA3inj!sI68ZifyInst7Inj_Z_Z!$mIDapp!#<&u7wk!$X5i!t%$8GzWalkAS7asta!#V/g!#Z9,;!%<:$_even!$37M3!$44J4!#]d=3Pol!#65k!#522c!$Rpg!$,n+7outsi!#HQ3!zy%9False_!$eE:7f_equ!%5bf!|[-=af_live!#^7%!~l~<goS_fr_carr!#6}hP6GzCall>!$ys&_ag!#FGg!t&/!$Wd$!t#$_iv!v?~y?goS_!%Yh$fram!wS~ry=goS_ssp!t8&!vPp!#Gu&!wTk!#@^227goA_len!u,p8!xQ%on!w=~!w=&lk!w=k!#9+36!#g7$!w;u!#pv%P!t$v8GOA_STR5!t&v7!t&$N!u,w9goA_set32!#8on5mun!#LBf!sx-w!%DTh!#Dn+?!#Fj+_tru!~Av!#i?&b!t%j!#=m,9goI!%DJ$!#NB;!x?pB!#:;'transport!t,o=disjoint_f!%VOg!%lu=!zXtB!$@1&!v9-!#H<@8or_morph!%5~Beq_if!$J0oB!#:u'!t{+!#F<J5!sOK7!|Xu8:goH_acc_tr!#k~;;div_l!%P]%!$RX?pos!%61Bdiv!%611!uKd!$-y'4shad!#=7~!#=7'!{S%!$Cs~!t8$np!#7?n>!#X,'!#7>i!#V2,obsF!{a%'!s~o!$}O$!t|lA6!$18$6!$17$!x/~y8!$yr&!%0r~!~pf!%ww0NONE!}x+4Bool!s'$>orb_false_elim!%Q=<orb!#sE<negb!w9~y:goF!$-nk!#F`9O!t$v8GOA_OPEN!#A`|c!#}'<gt!w[~ry6!{n$k!~so<!}t%!#sB$!$9;E:!sJ<!%Dg$2!sjF!#C{f!#P\+;u8arr!#R`%!w`;8eqb!#c1$!#9^~goS_toA!xq~y6goS_ok!#]L75proj2!y4o:!y4&!#RFw7;GOA_FREE_RQ!t,v9!t,'F!t'u!&38$mid!t%{w6f!y]~!y]%wA!#nQ~9!#bc$ee2!#cq~<goF!$%/+!~;~7goF_snp".
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma goS_site_free : In GOA_FREE_RA ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_FREE_RA. repeat (first [left; reflexivity | right]). Qed.

(** The level and strategy parse_mode leaves (plain pm_ok (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenLoop.v)'s last two conjuncts). *)
Definition goS_lvl_ok (p : gzmode) : Prop := -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4.

Lemma goS_lvl_step : forall c p p', goA_pm_step c p = Some p' -> goS_lvl_ok p -> goS_lvl_ok p'.
Proof.
  intros c p p' E [Hl Hs]. unfold goA_pm_step in E.
  destruct ((48 <=? c) && (c <=? 57)) eqn:Ed.
  { injection E as <-. apply andb_true_iff in Ed as [E1 E2]. apply Z.leb_le in E1, E2.
    unfold goS_lvl_ok. cbn. lia. }
  repeat match type of E with
         | (if ?b then _ else _) = _ => destruct b
         end; try discriminate; injection E as <-; unfold goS_lvl_ok; cbn;
    unfold Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED; lia.
Qed.

Lemma goS_lvl_parse : forall l p p', parse_mode l p = Some p' -> goS_lvl_ok p -> goS_lvl_ok p'.
Proof.
  induction l as [|c l IH]; intros p p' E H; [cbn in E; injection E as <-; exact H|].
  rewrite goA_parse_cons in E. destruct (goA_pm_step c p) as [p1|] eqn:E1; [| discriminate].
  exact (IH p1 p' E (goS_lvl_step c p p1 E1 H)).
Qed.

Lemma goS_lvl_mode0 : goS_lvl_ok mode0.
Proof. unfold goS_lvl_ok, mode0. cbn. unfold Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia. Qed.

(** 1.4: gz_open keeps the open-flag bits in s0 (O_CLOEXEC / O_NONBLOCK), a small word below any stack address. *)
Lemma goS_flags_rng : forall p, 0 <= goA_flags p < 2 ^ 20.
Proof. intros p. unfold goA_flags. destruct (pm_cloexec p), (pm_nonblock p); vm_compute; split; congruence. Qed.

Lemma goS_site_m2 : In GOA_RM2 ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_RM2. repeat (first [left; reflexivity | right]). Qed.

(** The word form gives implMA at the same node relation: every
    word's continuation can be the same trace set, and a word-following path is a path. *)
Lemma goS_t_alt_const : forall {I : Type} (i0 : I) (T : TSet), t_eq (t_alt (fun _ : I => T)) T.
Proof. intros I i0 T tr. split; [intros (_ & H); exact H| intros H; exists i0; exact H]. Qed.

Lemma goS_implMA_of_implMAW : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop) {St A}
    (act : @Mg node St A) (s : St) (Q : A -> St -> config -> Prop) (c : config),
  ImplMAW.implMAW bsegs nstep obsF act s Q c -> implMA bsegs node nstep obsF act s Q c.
Proof.
  intros nstep St A act s Q c H Hpre T c0 E Hk. subst c0.
  apply (rz_conseq' bsegs c (t_alt (fun _ : list bool => T))); [| exact (goS_t_alt_const [] T)].
  apply (H Hpre (fun _ => T) c eq_refl).
  intros w c' (a & s' & mo1 & w' & Hp & Ho & Hq). apply Hk.
  exists a, s', mo1. split; [exact (wpathA_tpath nstep _ _ _ _ _ _ _ Hp)| split; [exact Ho| exact Hq]].
Qed.

Section GoS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Variables (pc_of stack_of : gz_fn -> Z) (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_c : forall cf, 176 + cstack_of cf <= stack_of FGzopen.
Hypothesis Hstk_rt : 176 + RT_STACK <= stack_of FGzopen.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_FREE : forall p s mo, wnobits nstep (gfree gops p s) mo.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

(** ** strlen(path), malloc(len + 1), snprintf, open, the lseeks *)


Hypothesis Hcpc_s : cpc_of CStrlen = 0x47384.
Hypothesis Hcpc_sn : cpc_of CSnprintf = GOA_SNP.
Hypothesis Hcpc_o : cpc_of COpen = GOA_OPEN.
Hypothesis Hcpc_l : cpc_of CLseek = GOA_LSEEK.
Hypothesis Hstrlen : strlen_cspecAF addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hsnp : snprintf1_cspecAF addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hopen : open_cspecAW gops addr env frame client cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HopenF : open_cspecA gops addr env frame client cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hlseek : lseek_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_LSEEK : forall fd off wh s mo, wnobits nstep (c_lseek gops fd off wh s) mo.
Hypothesis LIT : ro_litA RT 0x21280 3.

Hypothesis Hcpc_m : cpc_of CMalloc = 0x58a70.
Hypothesis Hcr2 : 2 * mcost 1 <= cr_of FGzopen.
Hypothesis Hlv2 : (2 <= lv_of FGzopen)%nat.
Hypothesis Hmalloc : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_MALLOC : forall n s mo, wnobits nstep (gmalloc gops n s) mo.
Hypothesis KEEP_MALLOC : forall n s mo tr r mo', tpath nstep (gmalloc gops n s) mo tr r mo' -> obsF mo mo'.
(** Owned blocks are 16-aligned (GzEnvLaws' law); live chunks lie off the shadow region (A/F_achk's SHADOW_LO /
    SHADOW_HI: GzA/ArtIsn's [rta_live_shadow] at RTA). *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis AOFF_ALL : forall Σ (m : mem) p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= 0x7fff8000 \/ 0x10007fff8007 <= p.
Hypothesis Hclacc : law_client_accF frame cl_frames.
Hypothesis Hclframe : law_client_frame frame client.
Hypothesis Hcl_ssp : forall c s sp, client c s sp D_iface.SSP_GUARD 8.
Hypothesis Hclsp : law_client_sp client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.

(** gzopen's entry: the caller's world, gz_open's frame values. *)
Section Entry.
Variables (c : Cl) (s0st : St) (m0 : mem) (Σ0 : rts RT) (usp lo : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word) (P : Z).
Variables (F : bvmap 5 word) (fc : bv 32).
Hypothesis ENV0 : env_A Σ0 c s0st m0 [] (wz usp) tp lo.
Hypothesis HTP : tp = wz TP_A.
Hypothesis LOSTK : lo <= usp - stack_of FGzopen.
Hypothesis U16 : usp mod 16 = 0.
Hypothesis FC0 : frm0 fc.
Hypothesis CALL0 : call_ok RT Σ0 m0 (wz usp) lo.
Hypothesis CEIL0 : usp <= rt_ceil RT Σ0.
Hypothesis FRB0 : (length (rt_frames RT Σ0) + fk_of FGzopen <= FRAMES_MAX)%nat.
Hypothesis CRB0 : cr_of FGzopen <= rt_credit RT Σ0.
Hypothesis LVB0 : Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzopen) <= LIVE_MAX.
Hypothesis USP : 176 <= usp < 2 ^ 63.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation goI := (goI addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp).
Local Notation frA A := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).

(** gzopen_stmtAW's result relation and post (the statement's, at this entry). *)
Definition goR (r : option G) (s' : St) (m' : mem) (a0' : word) : Prop :=
  (exists file, gzf s' m' file r /\ a0' = wz file) /\ open_ok r /\ mode_ok r /\ api_ok r
  /\ (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) /\ sz_ok r /\ pot_fresh r.

Definition goQ (r : option G) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (env_A Σ') frame cra (wz usp) gp tp cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11
                    c s0st m0 lo ERRNO_IV [] (fun r => owned r) goR r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned (wz usp)) lo m0 (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzopen)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') [] (owned r).

Lemma goS_sp176 : bv_unsigned (wz (usp + -176)) = usp + -176.
Proof. apply unsigned_lit. lia. Qed.

Lemma goS_usp : bv_unsigned (wz usp) = usp.
Proof. apply unsigned_lit. lia. Qed.

(** errno's cell across a call that writes no client memory. *)
Lemma goS_errno_frame : forall st st' m m' sp, frame c st st' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros st st' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c st st' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c st sp) ltac:(lia) I).
Qed.

(** gz_open's frame cells (above the callee's sp) across a call. *)
Lemma goS_fr_carry : forall st st' m1 m2 X cs, frame c st st' m1 m2 (wz (usp + -176)) X ->
  rw_cells bsegs m1 (usp + -176) cs -> (cells_size cs <= 176)%nat ->
  (forall x, usp + -176 <= x < usp -> outside X x) -> rw_cells bsegs m2 (usp + -176) cs.
Proof.
  intros st st' m1 m2 X cs Hf H Hs HX. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree bsegs m1 m2 _ cs H). intros x Hx. eapply Labove; [exact Hf| rewrite goS_sp176; lia|].
  apply HX. lia.
Qed.

(** The free of the state from free's entry, gz_open's epilogue, the NULL return. *)
Lemma goS_free_e : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> bv_unsigned s0 < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_FREE_RA) (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5
                              a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' GOA_FREEF m1)) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) st goQ cf.
Proof.
  intros p Σ st m1 j0 k8 k16 k24 k32 t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 PMc
    cf F' fc' FC' HI FR EN Hs0 Hcr Hlv Hfd Hms HA1.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (HenvI & HfrI & HmiI & HARTI & HstI & HlI & HclI & HcfI & HbdI & EfrI & EspI & EvshI & HlkI).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof (Hstk_c CFree) as HsF. pose proof (Hcstk CFree) as HcF.
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite goS_usp in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  rewrite GBIND.
  replace GOA_FREEF with (cpc_of CFree) in HA1 by (rewrite Hcpc_f; reflexivity).
  eapply (wk_callAu0 RT nstep Hnobs).
  1: exact (Hfree [] [] p GZ_STATE_SIZE).
  17: exact HA1.
  - intros mo. exact (NB_FREE (Some p) st mo).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_FREE_RA)) with GOA_FREE_RA by (vm_compute; reflexivity). exact goS_site_free.
    + left. rewrite E176. exact Hs0.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC'.
  - exact Hfd.
  - exact Hms.
  - exact HARTI.
  - split; [rewrite E176; exact HstI|]. split; [rewrite EspI; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ EvshI). lia.
  - rewrite EfrI. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros [] st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_FREE_RA) in HAe by (unfold GOA_FREE_RA; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ [] Σ Σ' st st' m1 m2 []
                  HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    rewrite GRET.
    eapply (wk_ret_evt RT AF nstep None st' goQ Σ' (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ' _ _ cf' HAe)).
    { intros ms <-. exact (goA_w7z usp (addr p) cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F2 fc2
                             j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2). }
    intros c3 HA3.
    pose proof HI2 as (Henv3 & Hfr3 & _ & _ & _ & _ & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Evsh3 & Hlk3).
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add goA_fr1] in Hsfr.
    change (Z.of_nat 176) with 176 in Hsfr. replace (usp + -176 + 176) with usp in Hsfr by lia.
    exists Σ'. split.
    { eapply (asta_mono RT); [exact (asta_true RT Σ' _ _ c3 HA3)|].
      intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      split.
      - exists t0', t1', t2', (wz 0), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F2, fc2, m2.
        split; [reflexivity|]. split; [exact Hfc2|].
        split.
        { cbn [GzContracts.owned]. split; [| split; [exact HTP| split; [constructor| split; [exact Hcl3|
                                                       split; [exact Hcf3| cbn [length] in *; lia]]]]].
          pose proof ENV0 as (Henv0 & _).
          apply (Lpop c st' m2 [] (wz usp) (wz (usp + -176)) tp lo s0st m0 [] Henv3 Henv0); rewrite E176, Eu; [lia|].
          exact Hsfr. }
        split; [exact Hfr3|]. split; [apply keeps_nil|].
        split; [exists 0; split; [split; [reflexivity| intros g E; discriminate]| reflexivity]|].
        split; [split; intros g E; discriminate|]. split; [intros g E; discriminate|].
        split; [intros g E; discriminate|].
        split; [destruct EN2 as [v Hv]; exists v; unfold D_defs.ERRNO_A; exact Hv|].
        split; [exact sz_ok_none| intros g E; discriminate].
      - cbn [ms_mem]. split; [exact HART2|]. split; [exact Hmi2|]. rewrite Eu.
        apply (stk_merge bsegs m2 lo (usp + -176) usp); [exact Hstk2| exact Hsfr| lia]. }
    split; [rewrite Efr', EfrI; reflexivity|]. split; [lia|].
    split; [rewrite Esp', EspI; reflexivity|]. split; [rewrite Evsh', EvshI; reflexivity|].
    split; [lia|]. exact Hlk3.
Qed.

(** The free of the state from its call (0x87748), gz_open's epilogue, the NULL return. *)
Lemma goS_free : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> bv_unsigned s0 < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 s2
                             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_FREE) fc' None m1 (seg_rom bsegs))) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) st goQ cf.
Proof.
  intros p Σ st m1 j0 k8 k16 k24 k32 ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    PMc
    cf F' fc' FC' HI FR EN Hs0 Hcr Hlv Hfd Hms HA.
  eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w7a. }
  intros c1 HA1.
  exact (goS_free_e p Σ st m1 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           (pin PMc (cfg_model cf)) c1 F' fc' FC' HI FR EN Hs0 Hcr Hlv (pin_fdfs_only PMc _ Hfd)
           (pin_mat_stable PMc _ Hms) HA1).
Qed.

Lemma goS_site_freeq : In GOA_FREE_RQ ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_FREE_RQ. repeat (first [left; reflexivity | right]). Qed.

(** After open failed (free(q)'s entry, 0x5878c from 0x87a58): free(q), free(state), the NULL return. *)
Lemma goS_free2 : forall (p q : ptr) (n : Z) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(q, n); (p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> 0 < addr p < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_FREE_RQ) (wz (usp + -176)) gp tp t0 t1 t2 (wz (addr p)) s1 (wz (addr q)) a1 a2
                              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' GOA_FREEF m1)) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)))
    st goQ cf.
Proof.
  intros p q n Σ st m1 j0 k8 k16 k24 k32 t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 PMc
    cf F' fc' FC' HI FR EN Hp Hcr Hlv Hfd Hms HA1.
  pose proof HI as (HenvI & HfrI & HmiI & HARTI & HstI & HlI & HclI & HcfI & HbdI & EfrI & EspI & EvshI & HlkI).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof (Hstk_c CFree) as HsF. pose proof (Hcstk CFree) as HcF.
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite goS_usp in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  rewrite GBIND.
  replace GOA_FREEF with (cpc_of CFree) in HA1 by (rewrite Hcpc_f; reflexivity).
  eapply (wk_callAu0 RT nstep Hnobs).
  1: exact (Hfree [] [(p, GZ_STATE_SIZE)] q n).
  17: exact HA1.
  - intros mo. exact (NB_FREE (Some q) st mo).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_FREE_RQ)) with GOA_FREE_RQ by (vm_compute; reflexivity). exact goS_site_freeq.
    + left. rewrite E176, EP. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC'.
  - exact Hfd.
  - exact Hms.
  - exact HARTI.
  - split; [rewrite E176; exact HstI|]. split; [rewrite EspI; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ EvshI). lia.
  - rewrite EfrI. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros [] st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_FREE_RQ) in HAe by (unfold GOA_FREE_RQ; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st' m1
                  m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ' _ _ cf' HAe). }
    { intros ms <-. apply goA_w7q. }
    intros c3 HA3.
    refine (goS_free_e p Σ' st' m2 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 Hfc2 HI2 FR2 EN2 _ _ _ _ _ HA3);
      [rewrite EP; lia| lia| lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
      | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)].
Qed.

(** ** gz_open's head: the entry, malloc(248), the mode *)


(** The path's slack cut to its aligned word (inside [P, P + 16) for an 8-aligned path shorter than 16). *)
Definition goS_slk (m : mem) (P' : Z) (bs : list Z) : Prop :=
  exists sl : list byte, bytes_at bsegs m (P' + zlen bs + 1) sl /\ Z.of_nat (length sl) = (- (P' + zlen bs + 1)) mod 8.

Lemma goS_slk_of : forall m P' bs, str_slackA m P' bs -> goS_slk m P' bs.
Proof.
  intros m P' bs (sl & Hb & Hl). exists (firstn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl). split.
  - rewrite <- (firstn_skipn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl) in Hb.
    exact (proj1 (proj1 (bytes_at_app bsegs _ _ _ _) Hb)).
  - rewrite firstn_length. pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma goS_slack : forall m P' bs, goS_slk m P' bs -> str_slackA m P' bs.
Proof. intros m P' bs (sl & Hb & Hl). exists sl. split; [exact Hb| lia]. Qed.

Lemma goS_slk_hi : forall P' (bs : list Z), P' mod 8 = 0 -> zlen bs < 16 ->
  P' + zlen bs + 1 + (- (P' + zlen bs + 1)) mod 8 <= P' + 16.
Proof.
  intros P' bs H8 Hl. assert (0 <= zlen bs) by (unfold zlen; lia).
  pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma goS_slk_munch : forall W m m' P' (bs : list Z), goS_slk m P' bs -> munch W m m' -> P' mod 8 = 0 -> zlen bs < 16 ->
  disjoint_from W P' 16 -> goS_slk m' P' bs.
Proof.
  intros W m m' P' bs (sl & Hb & Hl) MU H8 Hz HD. exists sl. split; [| exact Hl].
  apply (bytes_at_transport bsegs W m m' _ _ Hb MU). rewrite Hl. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  clear -HD H H0 H1. induction W as [|[l h] W IH]; cbn [disjoint_from] in *; [exact I|].
  destruct HD as [H2 HW]. split; [lia| exact (IH HW)].
Qed.

Lemma goS_slk_frame : forall st st' m m' sp X P' (bs : list Z), goS_slk m P' bs -> frame c st st' m m' sp X ->
  client c st sp P' 16 -> (forall x, P' <= x < P' + 16 -> outside X x) -> P' mod 8 = 0 -> zlen bs < 16 ->
  goS_slk m' P' bs.
Proof.
  intros st st' m m' sp X P' bs (sl & Hb & Hl) Hf Hcl HX H8 Hz. exists sl. split; [| exact Hl].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. rewrite Hl in Hx. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  exact (Hclkeep c st st' m m' sp X P' 16 x Hf Hcl ltac:(lia) ltac:(apply HX; lia)).
Qed.

(** The stack guard's cell across a call. *)
Lemma goS_ssp_frame : forall st st' m m' sp X, frame c st st' m m' sp X ->
  (forall x, D_iface.SSP_GUARD <= x < D_iface.SSP_GUARD + 8 -> outside X x) ->
  (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) -> (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g]).
Proof.
  intros st st' m m' sp X Hf HX (g & Hwf & Hb). exists g. split; [exact Hwf|].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. rewrite (cells_bytes_length _ Hwf) in Hx.
  cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c st st' m m' sp X D_iface.SSP_GUARD 8 x Hf (Hcl_ssp c st sp) ltac:(lia) ltac:(apply HX; lia)).
Qed.


Lemma goS_fs_pos : forall k, 0 < fs_size k.
Proof.
  intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma goS_mcost : forall n, 0 < n <= 64512 -> mcost n = mcost 1.
Proof. intros n Hn. unfold mcost. replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; lia). reflexivity. Qed.

(** gz_open's model after a mode it opens with (GzLib.gz_open's text from there, fd = -1; plain's go_k_path). *)
Definition goM_k (path : list Z) (p : ptr) (pm : gzmode) : M St (option G) :=
  let direct := if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm in
  gbind gops (gmalloc gops (zlen path + 1)) (fun pp =>
  match pp with
  | None => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)
  | Some q =>
      gbind gops (c_open gops path (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) 438)
        (fun rfd =>
      match rfd with
      | inr _ => gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None))
      | inl fd' =>
          let g0 : G := goM_g p q path (pm_mode pm) fd' direct 0 0 (pm_level pm) (pm_strategy pm) in
          gbind gops (if pm_mode pm =? GZ_APPEND then
                        gbind gops (c_lseek gops fd' 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g0))
                      else gret gops g0) (fun g1 =>
          gbind gops (if g_mode g1 =? GZ_READ then
                        gbind gops (c_lseek gops fd' 0 SEEK_CUR) (fun r =>
                        gret gops (set_start (match r with inl o => o | inr _ => 0 end) g1))
                      else gret gops g1) (fun g2 =>
          gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3))))
      end)
  end).

(** A contract of a pure return gives its value back in R. *)
Lemma goS_cc_retv : forall {X : Type} pc stk fk cr lv O (v : X) Xs K O' pre Bs R,
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O (mret v) Xs K O' pre Bs R ->
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O (mret v) Xs K O' pre Bs
    (fun r s' m' a0' => r = v /\ R r s' m' a0').
Proof.
  intros X pc stk fk cr lv O v Xs K O' pre Bs R HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m c1 s lo1 Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  pose proof (HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1
                m c1 s lo1 Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA) as H.
  intros Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp' & Ho & (Σ' & HA' & Hrest)). exists a, s', mo1. split; [exact Hp'|].
  split; [exact Ho|].
  assert (Ea : a = v).
  { cbn in Hp'. destruct Hp' as (E1 & E2 & E3).
    first [injection E1 as Ev _; congruence | injection E2 as Ev _; congruence | injection E3 as Ev _; congruence]. }
  exists Σ'. split; [| exact Hrest]. eapply (asta_mono RT); [exact HA'|]. intros ms (Hpost & Haft). split; [| exact Haft].
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & E & Hfc2
                     & Henv2 & Hfr2 & Hkp2 & HR).
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2, m2.
  split; [exact E|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hkp2|].
  split; [exact Ea| exact HR].
Qed.

(** A pure model step costs no bit. *)
Lemma goS_ret_bind : forall k {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMAWk k (f a) s Q cf -> implMAWk k (mbind (mret a) f) s Q cf.
Proof. intros k X Y a f s Q cf H. exact H. Qed.

Lemma goS_ret_unbind : forall k {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMAWk k (mbind (mret a) f) s Q cf -> implMAWk k (f a) s Q cf.
Proof. intros k X Y a f s Q cf H. exact H. Qed.

(** A return with no machine step. *)
Lemma goS_wk_ret : forall {X} (a : X) s (Q : X -> St -> config -> Prop) cf, Q a s cf -> implMAWk 0 (mret a) s Q cf.
Proof.
  intros X a s Q cf H. apply (implMAWk_of_implMA bsegs nstep obsF).
  - intros tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - exact (implMA_ret bsegs node nstep obsF wk_obsF_refl a s Q cf H).
Qed.

(** gz_reset on a handle with no message: no machine step, no bit (plain go_reset_ok (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v)). *)
Lemma goS_reset : forall j (g : G) s Q cf, g_msg g = None ->
  implMAWk j (gret gops (Some (goM_reset g))) s Q cf ->
  implMAWk j (gbind gops (gz_reset gops g) (fun g3 => gret gops (Some g3))) s Q cf.
Proof.
  intros j g s Q cf Hm H. rewrite GBIND.
  apply (wk_bind0 nstep Hnobs j (gz_reset gops g) _ s (fun a s' c' => a = goM_reset g /\ s' = s /\ c' = cf) Q cf).
  - unfold gz_reset. cbv zeta. rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ s
             (fun a s' c' => set_ain 0 (set_pos 0 a) = goM_reset g /\ s' = s /\ c' = cf) _ cf).
    + unfold gz_error.
      replace (g_msg (set_skip14 0 (set_again 0 (if g_mode (set_past 0 (set_have 0 g)) =? GZ_READ
                                  then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                                  else set_reset 0 (set_past 0 (set_have 0 g)))))) with (@None (ptr * list Z))
        by (destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); symmetry; exact Hm).
      cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. cbv beta zeta iota. rewrite GRET.
      apply goS_wk_ret. split; [reflexivity| split; reflexivity].
    + intros a s' c' (Ea & -> & ->). rewrite GRET. apply goS_wk_ret. split; [exact Ea| split; reflexivity].
  - intros a s' c' (-> & -> & ->). exact H.
Qed.

(** gz_open's return with the handle: gzopen_stmtAW's post for [Some g] (plain go_gzf of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v). *)
Lemma goS_fin : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St)
    (m : mem) (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F2 : bvmap 5 word) (fc2 : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_fin md fd dir lvl strat (addr q) w68 w72 w80 w88 w104 J) ->
  0 < addr p -> addr p + 248 <= lo -> 0 < addr q -> addr q + (zlen path + 1) <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  (md = GZ_READ -> w68 = wz (-1) /\ jk = -1 /\ w72 = wz LOOK /\ w80 = wz start /\ w88 = wz 0) ->
  (md <> GZ_READ -> w104 = wz 0 /\ start = 0 /\ jk = 0) -> (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc2 ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9
                 cs10 cs11 t3 t4 t5 t6) F2 (ret_pc cra) fc2 None m (seg_rom bsegs))) c3 ->
  goQ (Some (goM_g p q path md fd dir jk start lvl strat)) st c3.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openB2 ()) [] "#,{bp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p'4p,3ptr!s+%g0000S10g000PS11O1Q1!s%6g000nS12p,2RTO1p,2Stg002?S13g002bS14g003@S15Q!s%1g003eS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004JS1>Q13Q14Q18!s\%?O1pB1!tx$@Q10Q1?O1S1AQ!s%0=!s%/g004l!s:2!s%>g006JQ!u:$76S1B!u1$!u%&CO1Q1=O2S1D!te':!s@%Eg007[g008PS1F!v3$!vz'2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!vu$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg009fS1Gg00:FS1H!t?%Q11O2S1Ig00:fS1J!s<+fWg00;FS1Kg00;cS1LQ11fVO2g00=4S1M!u]%2O4Q1GQ1IQ!sb/Xg00=RS1NO4g00>lS1OQ1IO1S1PO3O3fNfMfLODg00?LS1Qg00@`S1RfMQ1K!u-%g00B3S1S!y&1BQ1CO1S1TO1!s$%S1UO1S1VO2S1Wg00BQS1X!v^&fYO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fLfKfJfIfHOC!uR$ClfNO1g00ENQ1RfO!tJ'Z!s;$F^g00H2Q11fY!vE$1g00HOS1YQ1OQ11O1O3O3O1O4Q1QQ1RfP!sf'\!sf$HmfYfXfWfTfS!s@'[O1!tP%fGfFfEO<!tV$JHS1ZQ1Y!sL']O1!wq$JdS1[!vt$!s>%^O1Q1M!vq1!s%+6!vs'\O1S1]!w',^O2!y_$O2Q!t40^O1O2Q!t/0_O1Q1KQ!yE%^O2Q!y@,!sj'g00K@S1_!s_1`!s_/_!s_3!sJ%a!t>5aO1Q!tn%!sm+O2O2Q1_g00KZS1`!sv$g00L4S1aO3Q!s8,MHO3!t]$N]S1b!s~$Y!tI%Z!sF$O8S1c!vM'!~3&d!s6$]O1S1eO2S1f!t<&!s}'Q1S!sR%3!s;0Y!tG,!uO+3!sa%!tG'^O2S1gQ1Zf^Q1cQ!t8&B!t;&hO1S1iO2S1j!s]/!t;%!w/%[f^!sY'7O1S1k!v%'bQ1g!sE,7!s=%g00OUS1l!#7Q&b!xI%f0!uv%0!y=-;!xx&2O2i202chpB0120ffO3!s[$!wy$g!wy&9O1S1mO2!ue&gQ!w;%b!s6$=fYg00P6S1nQ1<!vJ+2!sH,1fe!va/!s]'XQ!sX$g00P\!sU/=fW!s@%fd!s=%!s:$V!s:%Q1YO2O3S1oO2!s$%!#8[$g00QmS1p!t?&h!tq$O!uz%o!tW0!w},f!s3$!sj,!s=&i!uU,_!su,!xO'!s8,!uH'!v6/!s:,!sy'[g00RFS1qg00RcS1r!#8-%3Σ0O2p,5cr_ofg00T:S1sO1O2S1tQ!sM&fc!xE&USS1ug00UmS1vQ1H!xP%O2S1wg00VMS1x!sW%d!sW&WbS1yQ1vQ1wQ!sB&!tB'S1zO2S1{p,5lv_ofQ!tE'|!s`$X9S1}fHO1g00YGS1~!t#%fg00ZYS20g00[OS21pB0!vR%g00[kS22g00]2S23g00^BS24!#7O$!w}%!#8P$O2S25p,2gpp,2tpfXfWfV!#7p-!sS'!~V%pO1O2fUfTfSfRfQfPfO!#89aNfMfLfKOOfJg00_RS2!sZ$raO1fIg00`fS27Q1=O1S28fdg00aHS29Q1RO1O7O2fHO5p,5Hlawsg00bbQ1R!#>%I6clientO8Q1bg00d:!sa83envO5S2:!sL%eU!sL@;!sL%fl!tR@O5S2<!sP%hI!ss:4S2=!sI%ia!uJKO7S2>!s[%k>!s[CO6S2?!sS%lV!uK@@!sL%mm!sL<!tO+6S2A!sT%oL!sQ&!sK$!sE&3S2B!sE$10j!sE9C!sE%2I!sE9D!sE%3g!sE9E!sE%5!#CtB!xi'6S2Fg016d!uPD!sZ,7S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2Sg018DS2Tg019dS2Ug01:F!tF+DSp,2ISO3S2Vg01;YS2W!sC3fsfrfqfpfofnfmflfkfjO=O2fhfKO3f0Q2:Q2SQ1bQ2;Q2RQ2TQ2UQ2VQ!sq6wfvfuft!sy/!sq$lfO!sq%!sh$1bQ2<Q2Q!sq@{fzfyfx!sy/!sq$pfS!sq%!sh$1bQ2=Q2P!sq?p+01@f~f}f|!s|/!st$tfW!st%!sk$1bQ2>Q2O!stCDp+01Cp+01Bp+01A!t02!t$$xf[!t$%!sw$1bQ2?Q2N!t$CHp+01Gp+01Fp+01E!t<>!t4$|f_!t4%!t'$1bQ2@Q2M!t4CLp+01Kp+01Jp+01I!tHAO=O2!tG$fc!t:%!t1$1bQ2AQ2L!t:CPp+01Op+01Np+01M!tNA!t:'Efg!t:%!t1$1bQ2BQ2K!t:CTp+01!s0$Rp+01Q!tNA!t:'Ifk!t:%!t1$1bQ2CQ2J!t:CXp+01Wp+01Vp+01U!tNA!t:'Mfo!t:%!t1$1bQ2DQ2I!t:C\p+01[p+01Zp+01Y!tNA!t:'Qfs!t:%!t1$1bQ2EQ2H!t:C`p+01_p+01^p+01]!tNA!t:'Ufw!t:%!t1$1bQ2FQ2G!t:Cdp+01cp+01bp+01a!tNA!t:'Yf{!t:%FQ2Gf}Q!#T<~!#T<-!#S;4p+01f!#Lp'p+01e!#Ls/4!sY9gQ1NO4Q!#S_$!u[3DQ1b!u/'!v:%!sD%!sq<!tL-f!tLGh!tL/S2!#Ht%Q1WO2S2Y!u`$!#O[$7!tX$!v['!v@,!ta$!vE$!tf$25g01=1S2Z!sX$g01>MS2[Q!{j%\O2!s;%?_S2\!w4%!xJ'\O3!sB%A0S2]!sW'!tK$Q1WO4Q1bQ1l!u9$Ig01B@S2^Q1wQ1J!#GE$!xU&g01BWS2_!u\+f0O3O1g01C4S2`!s=14S2a!#GW'+01_O2O3i212pnpB0121Q2X!te'CQS2bQ1w!yP/1cO1!sf/^O2S2c!#Jm$2b!#I0$g01CjS2dO2S2!z'21c!tg$DIS2f!sj1g!#KY%u!#IK%2cO2Q!#IY&!tP3O2S2h!sA$IQ2X!#M>$Q!#Ls%0Q2eO1S2iQ2gQ!t4'!#J9&2j!#Nu,g01E`S2k!tW/Q!s5'!sX+l!sX,Ag01G4S2m!sX1m!sX2nO3g01HHS2o!}K'!wo$Q1zQ2cQ1PQ2XO6!#OF&!s$1!#39Bi!{%$!{a$!{X$p+01ep!#3R:!#39&!z,$AO3f0!|i1!#3n$!|69i!|i0h!|iGj!|i/Q!|[K`!|[+_Q25Q!|V&Q!|Q+_!xJ%!|L-!uS$_!z3&!|G'_!|G9Q!|B%!{\1bO2S2pO3!{Y&!uC;!uv-i!uvGk!#3a0q!{},!|R@aO2S2r!sS+!|B7Q!|=-!sU$s!|=3r!|=%!{},q!{}02iQ2sQ!{e0Q!{`-aO2Q!{P0Q!{K-!sC$nO3Q!{67r!{6$q!{6<!xe<a!xe+`!xe8`!xe4!{?$`!xe2`!xeNcO2!xbAk!xb0j!xbGl!xb1t!xb?2p!xSL!z`$u!xS3p!xS3t!xS4u!xS=b!xS?b!xS?p!xS$t!xS9!#4aBm!vE$!v}$!vt$p!#4u?!#4a&!x[$E!#4a$!yV8c!yV+b!yV8c!yV4!t/$c!yV2c!yVNfO2S2v!yYAn!yY0m!yYGo!yY1w!#3=IeO2S2x!yhL!sU$y!yh3x!yh3w!yh4y!yh=e!yh?e!yh?x!yh$w!yh:!x6/d!x64!yD$d!x62d!x6Ng!~fCo!x30n!x3F20!x31z!~f@v!w|L!z1${!w|3v!w|3z!w|4{!w|=f!w|?f!w|?v!w|$z!w|7!~dB2!vC%!v{$!vr$p!~x@!~d'!xY$I!#L]$!y#'f!y#4!sZ$g!y#2g!y#NjO2S2|!y&@22!y&/21!y&G3!y&1}!~7JiO2S2~!y9LiO2S30!y93~!y93}!y9330!y9=i!y9?i!y9?~!y9$}!y98!w|1!x]$h!w|2h!w|Nk!}}B23!wy02!wyG4!wy031!}}@|!wjLjO2S32!wj3|!wj231!wj42!wj=j!wj?j!wj?|Q1PQ31!wj5!}{C5!vA$!vy$!vp$!~7A!}{'!xW$M!}{%!xm,!~V$j!xm2k!xmNnO2S33!xpA6!xp05!xpG7!xp14!}kJmO2S35!y#L!sU$6!y#235!y#34!y#46!y#=m!y#?m!y#>35!y#$4!y#6!wc/l!wcNo!}RC7!w`06!w`G8!w`17!w`?33!wQL!y^$8!wQ33!wQ37!wQ48!wQ=n!wQ?n!wQ?3!wQ$7!wQ3!}PC9!v?$!vw$!vn$!}dA!}P'!}c$Q!}P%!xT'n!xTM22O2S39!xWA:!xW09!xWG;!xW1:!}9I21O2S3;!xfK!sU%<!xf3;!xf3:!xf4<!xf<21!xf>!sC%!xf;;!xf$:!xf4!wIC3!|wC;!wF0:!wFG<!wF1=!|w@9!w7L!yD$>!w739!w73=!w74>!w7=2!w7?2!w7?9!w7$=!w71!|uC=!v=$!vu$!vl$p!}1@!|u&!}0$1U!|u$!x:@5O2S3?!x=A=!x=0<!x=G>!x=/!x:@?!x:L!ty$@!x:3?!x:2!t];!u8-=!u8G?!zO1A!y84@!y8=5!y8?5!y8??!y8$A!y82!#48F6O2S3B!vkL!sU$C!vk3B!vkG?!vk0>!vkG@!vk1D!vk4C!vk=6!vk?6!vk?B!vk$D!vk/!|{CA!t|$!u\$!uS$p!}7@!|{'6p+01Y!#:r$!wnC8!$<F&!wkF9O2S3E!wk2!sr-!sF$F!wzGB!wz0A!wzGC!wz1G!wz4E!wz=9!wz?9!wz?F!wz$G!wz0!vKI:O2S3H!vK=!sF$I!vKGC!vK0B!vKGD!vK1J!vK4H!vK=:!vK?:!vK?I!vK$J!vK,!{ECE!tz$!uZ$!uQ$p!{Y@!{E':p+01]!{E'!wNC<O2!wK==O2S3K!wKGF!wK0E!wKGG!wK1L!wK3!ts-=O!#RD<!sC%!wW;=!wW?K!wW$L!wW-!u~:>O2S3M!u~GG!u~0F!u~GH!u~1N!u~>>!u~?>!u~?>!u~?M!u~$N!u~'!zUCI!u+$!ud$!u[$p!zi@!zU'>p+01a!#@q$!w%6@!uk%!v~CI!v~0H!v~GJ!#@k/!v{=A!v{?A!v{?A!v{>!uY-AO2Q1P!ts<!uN-I!uNGK!uN06!uP>B!uP?B!uP?B!uPIB!uP>K!uP0J!uPGL!uP5!zRCM!s^$!t>$!t5$p!zf@!zR'Bp+01e!zR%!vS3D!vS?E!vS?E!vSIE!vS>N!vS0M!vSGO!vS6!u17F!u1?F!u1IF!u1>O!u10N!u1GP!u13!x\CQ!s\$!t<$!t3$p!xp@!x\'Fp+01i!x\'!v41H!v4?I!v4II!v4>R!v40Q!v4GS!v44!tj7J!tjIJ!tj>S!tj0R!tjGT!tj1!wvCU!sZ$!t:$!t1$p!x2@!wv'J!#bt$!wv'!um0L!umIM!um>V!um0U!umGW!um1g01Ie!yb%g01KKS3OQ1<Q2YO2S3PQ1WO3g01L5!z,&!sD&5O2S3Q!$Zn%3g01MY!#_?$2NQ1WQ!$kq'p+02Z!$kttp!|:;OCS3!tU$0O5!#`{'!tb&KQ1Wg01O5S3Sg01OUQ3R!$d+%4g01PlS3T!#=m7QO2O2S3U!#=pDZ!wU0Y!wUG[!#=p0S3VO2S3WO2Q1[Q3SQ3UO1S3XQ1KQ3SQ2hO1S3Y!s?$VO1S3ZO2S3[O2S3\g01QSS3]Q2dQ11Q1uQ3SQ1[g01R8S3^Q3UQ3Xg01RZS3_!x:$XO2Q3WQ3[g01S4S3`Q2d!s%&!$x5+1SZS3a!t@$!s%$1Kg01T:S3bQ2hQ3YQ!ss&!yG$cQ3VQ3Z!s:'ZO2OBO<f@O4Q3\Q!v~:R!v~%dQ1|!um,dO1S3e!um&1{O1S3fQ3S!$c501S3gO2S3hO2S3iQ!ur4Q3^Q3dQ3e!t_'eO2Q1|Q3hQ!uc7Q!u^1Q3bQ1{Q3f!sd'fO2!tN0Q3g!sA'!tU$jOBS3kO<!#L'$4Q3i!ui'yQ1vQ2eQ2jO2S3lp,5fk!$eK,3mg01T]S3n!uw%!ul%3lO1S3o!ul%!sV-1S3pO2S3q!sK$n!sh%r!ut:mQ3q!ucK3lQ3o!uH'o!uc$!tE,Q3p!sA'pO2OBQ3n!tN'!s>'!t\'O<p,4FRB0O4S3sQ3r!u}%g01V5S3tQ3tg01VTS3u!uD%v!$hS1!uy$d!vs&w!uO:v!sI$!tG$1d!w_7j!tU$Hlv2O4S3xQ3wg01W3S3y!vx&z!$qV$!ua$S3{Q3y!uD%!s<&!vz,|Q3y!z74}!sN'!tt$~Q3y!ze%40!s?'fO2S41!sb%!x,042!sI'pO2S43!sb$!#3\<c!#3\/b!#3\Fd!#3\144!uN/44!w+$3y!#3V$45!sA'YO2S46!t]'!}[0\!}[$47!sn07O1O2g01WXS48Q1dQ1iO2S49!$sx$!w^$S4:!sW&!$DL$!s?%j!$p%&S4;!s/'<!sN'!s\$=Q21g01X@S4>!t$%f1O3!$n,$i222HapB0122S4?Q!sS$!sd'jO2S4@!s{%pB1!sI$Ag01XdS4B!#:P$Q1mO2S4C!sY%!$nT&!sg'!sB$D!s4%g01YUS4E!s^0FO2S4G!t0+!u3$HQ!uw&eO2S4IQ!ul,e!ul,f!ul,J!s/'K!u4&!u\&e!u\,!uV'L!uV1!yl$M!uV1Nf1Q3_g01Z5S4Og01Z!vh+O2Q4:eS4PO1S4QQ4Jf5Q!s3%RQ4;!|L$Og01[<S4SO1Q10Q4SO1g01[hS4TQ11f1O2S4Ug01\FS4VQ11!sE$\dS4Wg01]HS4X!s;'^3S4Yg01^RS4ZQ4Zg01_2S4[g01_RS4\!#9G$`=S4]!tH$6O2S4^g01``S4_g01aGS4`Q11Q!s+&^g01ajS4a!sU$VO2S4bO3S4cQ!s9&MQ1UO1S4!yJ$eO3O4g01bMS4fO7g01bmQ!tl&Q4[O2S4gg01cOf0f2!vO%dAS4hg01daS4!z^$`Q!s6$eAf0f!v[$iO3dg01em!t>$Yf1O3O4S4ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!xD$6!sr$`Q11f0!~;$Kf0!uU&kQ4d!#uC$1126f!$\N%O1i277__arith!sw$7i288__sat181!s8$8i29!s8&78!s8$9i2:!s8'7!s8$:!s>';!s>'9!s8$;i2<!st'0!s8$<!sz'=5cstr6!s5$=i2>!s5$5!s5$>i2?!s5$4!s5$?i2@!s5$3!s5$@i2A!s5$2!s5$Ai2B!s5$!t|%Bi2C!s5$!t=%Ci2D4cstr!s4$Di2E4Hlv!sB%Ei2F4FRB!s_%F!s:'G4Hbd!sH%G!vk%!}\'KQ1W!ve$S4lO3g01fLS4!x-$4lQ11!#DG+QQ1Wf0O4i2H1z!w`$Hf!sl&f0O6!sO,PQ1W!wP&4p,5CALL0g01fj!#5v$!$a@%2m0Q25!$Ty$5Q!$,''!$ac$2loQ3QO4S4nQ1!%'j$qQ2lg01h?!%/h'S4o!sC'K!s9$g01iVO2Q3QO2S4p!sC+Q3QQ1mO2g01jlO2S4q!#Ho%4E!sA'S4rQ1YO3S4sO2S4tO2S4uO2S4v!#LYB_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02V!#LY&Tp+027O3f0Q4nQ4vQ1bQ4oQ4u!t=Ccp+02bp+02ap+02`!tQA!t='!tP$;!t=%!t4$1bQ4pQ4t!t=Cgp+02fp+02ep+02d!tQA!t='!tP$?!t=%!t4$1bQ4qQ4s!t=Ckp+02jp+02ip+02h!tQA!t='!tP$C!t=%qQ4sp,6Hstk_cg01lDS4w!#<v%KQ4dp,9cstack_ofQ4wO1O2p,8!s8+!#B2$p,5HcstkQ!sa+Y!s^6!#Hq:f!#><$x!#LqD!$J3/2nO2S4y!#@>C30!#@>2zO2S4{!#J,'4xO1S4|!{_$!#?a$zO1S4}O2S4~O2S50!#DT84xQ4|!#DT%4|O2Q4{Q4~!#G6J!#LN%cQ4zQ4}!sm'}!#LC%UO4Q50!vP;gO2S51O2S52Q1|O2S53!uB&52O1S54Q3hO2S55!u/952Q54!t@&54!#K|+!#J|$22O4Q55Q!#H'%xQ3wQ3zQ!#FB,3|Q3}Q3~Q40Q41!#CX&!w2$6O2S56!#CN-5!wb$Q42Q!#EbB39!xM/38!#EbE3:!xJ25!#Dr/57!tJ%5Q!#EO832!z9$58!s[08!s[%B!#5B'59!sD'QO2Q!#CE&Q4rO2S5:!#C2/5;Q49Q4<Q4?Q4AQ4CQ4HQ4IQ4KQ4LQ4NQ4QQ4JQ!#AV,Q!#AQ-Q4UQ!#A=+maS5<!#?J+YQ4Z!s%$[Q4W!s=9\!y[$!#@L$YO2S5=g01nES5>Q4^O4Q4fO7S5?Q27Q4ZO1Q5?O8Q4gQ4jpB212!#<J$!#<_$5!#?3,[!%=9%S5@!s3&!z;$A!#DW,6f0!yw$!xw'DO2O1f=O!#=6$!#>_$!#>w%!s+$:!s2-;!s+$!#>S'I!#>k&!sb%Ii2J5cstr!sk%J!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s2-G!x4'yO2S5BeQ5Bg01nlS5CQ!%PH'!s0/bQ!%9_&0Q20Q!%9U'22!$qb$oFS5DQ!%0F4g020_S5E!$xqA!$xi;f1O9!$_g&Q1>Q2VO1S5F!#^5$Q!%:L-!#^Bm!$z,32loQ2ZQ1OQ1wO1S5GQ5Fg0228S5H!#:83,7dblocksp,7i!s0%f0O6i2K1r!ym$KS5Ig023OS5J!#;#>33!}\$p+03!#7q$p+02op+02np+02mp+02lp!#;O'O=O2S5Kp+02hf0ORg024oS5L!vf&Q3Q!u?$!uI$g026GS5Mf0O1O6O2i2L3ms'!tm$Lp+02J!#BE$!#o^/f0!#o[-[Q!%A>,0!#mg7!sW%!#jV6!s@%n!$#B8!|{%NO!#8,$!#fB65NQ1PQ!wBI!w$@!v{Lp+02i!w$%OO6!$790i2M3Σ!v[%Mp+02gg027ES5P!|C'!s;$!|F5Q!|A8Q!|<]!xj$!|?-!|7~!|7@5GQ5IQ5JQ5O!uq$f0ORQ!zH&!tr$!zK0Q!zF,!z?%S5Qp+02I!zB6!su$!zE&S5R!zH4!sF&O2S5SQ!#u76g!zQ&S5TQ!#p@6g!zW&S5U!wh$!#mZ751!z>j!z9L!xH%=O2O6O6S5VO2S5WO2S5XO2S5YO2S5ZO2g027`!z0:1`Q22Q23Q!%Ip'!y'0!#KE1,!%Ik9!u'$O1!#Gq$Vp!#qt@,!#nHb!#rZ3!s7$KQ!%J5+p+02JQ!$F}$eQ!%J%,Q!yZ&p+02!|}%!uvD!#NB-!uv?2!uv'!#Nd$p!u{<!uvd!#uW2!uv%L!uv2K!uv&f!uv,f0O3g0296!ujC!#Q3-!uj?3O1O2S5!sU$!#QX,p!ur7!umd!#xK2!um%M!um2L!um&g!um,S5\!#6X}j!#6X~!#6XR!#3\>4!#>{O!#:t$]p+02i!#7O2j!#7O:i2N2mspB012NQ5P!w6xi!#:h~!#:hS!#B7$Q5\!v@1i!v@3Q5\O1S5^O6S5_Q5C!%ns&29RS5`!%o+%!s/~!s/ADQ1D!s/$EQ1E!s/$@!s%$b!#5vE!#:7-,!#32=E!#5v&!#Z:B,!#3/b!#\K2!#3/$_!#3/1^!#3/$39!#3/+!u^<fAf@f?!uU/f>f=f<f;f:f9f8f7!u+af6f5f4f3OOf2!tu-f1Q28f0!#:_,!#G@$}f1!#N<$!|X`3;!{F$+03:f0!#@EfEp+03Dp+03Cp+03Bp+03Ap+03@p+03?p+03>p+03=p+03<!#3g$aO6!w0%!%<A&@!%6Z;3:!|[$f0!%0#,g029lS5bQ1RQ5G!sF&O4S5c!}T$a!uT&f>O4!#Hh-O2m!#Hg$OO2i2P3fc!s5%PO2i2Q2F!s4%QO2i2R2t6!s4$RO2i2S2t!#U[$SO2i2T2t4!s4$TO2i2U2t!$^b$UO2i2V2a7!s4$VO2i2W2a!sl%WO2i2X2a!sl%XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!#F|$[O2i2\2a!#o6$\O2i2]2a!#tb$]O2i2^2t!sP%^O2i2_2t!sP%_O2i2`2t!sP%`p+02[!#4,'!#3w~!#3w|!#G'-,!#3w=D!#3w&!#g-B,!#3wb!#i?2!#3w$^!#3w1]!#3w%8!#3wE!u^$!#3z~!#3z~!#3z>:!#3z&9!#3zh!#3uKp+03;!#3z$d!#3zM9!#3z4Q!#3c%d!u=&!#3c0!|v$O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&ZO!~l+!s-$\!s-&]O!~Z+!s-$_p+02Z!~F~!~FB!~=_!#R=-,!~=>C!~='!#r@A!|4ap!#tQ6!~=$]!~=2\!~=&7!~=J!u^%!~@~!~@~!~@?9!~@'8!~@i!~;Lp+03:!~@%e!~@N8!~@=e!u=&!~@~!~@Tp+02Y!~8~!~89!~/_!#If-,!~/>B!#VK$!}{$!#~rB,!~2c!$%'2!~2%\!~22[!~2&6!~2J!ua:!~5~!~5~!~518!~5'7!~5i!~0Lp+039!~5%g!~5N7!~5=g!u=&!~5~!~5LQ5!#H]~!#H]/!}z_!#Gi-,!}z>A!}z%!sP$!$1iB,!}zc!$3z2!}z%[!}z2Z!}z&5!}zJ!ua;5h!}{~!}{~!}{/7!}{'6!}{i!}vLp+038!}{%i!}{N6!}{=i!u=+h!}|~!}|Bp+02X!}v~!}mc!#GA-,!}m>@!}m%jp!$<SE,!}mc!$>d2!}m%Z!}m2Y!}m&4!}mJ!ua;!uK&!}p~!}p~!}p,6!}p'5!}pi!}kLp+037!}p%k!}pN5!}p=k!u=+j!}p~!}p:p+02W!}hy!}__!#Fn-,!}_>?!}_%lp!$G/D!{Lap!$I@6!}_$Y!}_2X!}_&3!}_J!ua;!uK/!}b~!}b~!}b'5!}b'4!}bi!}]Lp+036!}b%m!}bN4!}b=m!u=+l!}b~!}b2p+02V!}Zp!}Q_!#tI2!}Q;>!}Q%np!$S$E,!}Qc!$U92!}Q%X!}Q2W!}Q&2!}QJ!ua;!uK4!}T~!}T~!}T%4!}T'3!}Ti!}OLp+035!}T%o!}TN3!}T=o!u=+n!}T~!}T&p+02U!}Lg!}C_!#qm2!}C;=!}C%pp!$]@E,!}Cc!$_Q2!}C%W!}C2V!}C&1!}CJ!ua;!uK9!}F~!}F~!{F&!}F%2!}Fi!}ALp+034!}F%q!}FN2!}F=q!u=+p!}F}p+02T!}>^!}5_!#pe2!}5;<!}5%rp!$gJE,!}5c!$i[2!}5%V!}52U!}5&0!}5J!ua;!uK>!}8~!}8~!{8$!}8%1!}8i!}3Lp+033!}8%s!}8N1!}8=s!u=+r!}8up+02S!}0U!}#_!#oZ2!}#;;!}#%tp!$qFD!z`ap!$sW6!}#$U!}#2T!$Go%o!}#J!ua;!uKC!}&~!}&~1!}&'0!}&i!|}Lp+032!}&%u!}&N0!}&=u!u=+t!}&mp+02R!|zL!|q_!#nQ2!|q;:!|q%vp+!$|_D,!|qc!$Rk2!|q%T!|q2S!|q&n!|qJ!ua;!uK~!uK'!|t~!|t>0!|t&2o!|ti!|oLp+031!|t%w!|tM2o!|t=w!u=+v!|tep+02Q!|lC!|c_!#mG2!|c;9!|c%x!z9B!$^{'!|c`!$\K2!|c%S!|c2R!|c&m!|cJ!ua;!uK~!uK0!|f~!|f;2o!|f'n!|fi!|aLp+030!|f%y!|fNn!|f=y!u=+x!|f]p+02P!|^:!|U_!#l=2!|U;8!|U%z!z'B!$kJ'!z0`!$eu2!|U%R!|U2Q!|U&l!|UJ!ua;!uK~!uK5!|X~!|X:n!|X'm!|Xi!|SLp+02o!|X%{!|XNm!|X={!u=+z!|XUp+02O!|P1!|G_!#k32!|G;7!|G%|p+!%A,C!yze!$o92!|G%Q!|G2P!|G&k!|GJ!ua;!uK~!uK:!|J~!|J8m!|J'l!|Ji!|ELp+02n!|J%}!|JNl!|J=}!u=+|!|JMp+02N!|B$!|9_!#j%2!|9;6!|9%~p!ygA!y%$!yld!|4-p+02QOOS6!wB$P!|<2O!|<&j!|<160!zG~!zG4l!zG'k!zGi!zBLp+02m!zG$61!zGNk!zG<61!u=+~!zGEp+02M!z?$!z6V!#g&2!z6;5!z6$62p!z1A!yK$!z6d!z1-p+02POOS63p!y~%!z60N!z6&i!z62!sS4!z9~p!x9%!z9%j!z9i!z4Lp+02l!z9%4O6S65!z<Lj!z<=4!u@'62!z<=p+02L!z4$!z'M!#d-2!z';4!z'%6p!y~A!y@$!z'd!&#92OOS67p!ys%!z'0M!z'&h!y\,S68!z-$!sV<!z17!sB$!z4gj!z4'i!z4M5]!#4PMi!#;q<!%,%&Q66!y:5p+02gQ5P!y%&5\Q5\!ut/L!utgi!ut'!$Db$!uwLKO6S69!uz2S6:!u}=h!u}$!t4%!v$&S6;!u8$!$zQ-!sG$O4S6<!v@$K!tj/[O4S6!}]$>O2S6?O2S6@O2Q3_!v?%O2!vM$!v<+6@p+023Q5PQ6:Q6?Q5P!v3'!uk0!u?37!}?&1=!s;$!|h%g02;CS6AO2O3S6B!sI$!&[1>jO2S6C!&[1&S6DQ69O3S6EQ!&V^FiO2S6FO3S6GQ!&NOHi!tg%H!%Ic+6FO2S6I!%^6/69!yy%S6JO2S6KO2S6LO2S6MO2p,4ENV0!yh_!%gs%!xg,,2m0Q1P!|;7!wO+!sQ?7S6NQ1bQ!w7<z!&_3+P!|+%!vz:!''6+!vh9jO3!vY${!%a^0P!}M,!vV%O!yY1!$cm$Q!#9&27f0Q6NQ6Op!'$7$!#Rw%p+02l!%\Y8!&p=/3!&p=1S6!&5[83!&p@$S6Q!&KF&6R!sO&6Q!s/'P!sB&!tp0g02<[S6S!sQ&!sK%4p+01[!t|26R!}f$!'C2,!wx2f}f1Q!%nb$1W!%Zo$f0Q3!#IR&H!sB%!%oG&!%[6$Wf0!sE+!%bd9n!w6%T!z~1RO2S6UO2S6V!%e8'6TO1S6W!%e8+6UO1S6XO2S6YO2S6Z!%c/86TQ6W!%c/%6WO2Q6VQ6Y!%e8S6UQ6X!sm'X!%e8%]O4Q6Z!uR;o!uR%[!&2U-6[O1S6\!%e2$6]!u%:[Q6\!t:'\!%e23:O4Q6]!%e2L!%deF@!zW0?!zW/S6^!%dh:A!%dh+S6_O3O2S6`O!%d6,6`O1S6a!%dn?9!vE%b!s^0bO1O2Q59Q!%d;l!%cwAcQ!%cg-!%cWG4k!{G%!%{O0!sO$!%c3M!s+$I!s+$!%bpf3QfNO6Q3PfOO6!}h0!%x{'m!}p%4!}p9!sM,!%ys%!sM%fK!t%1O?O:i2a2_H!sF$ai2b5Henv!%67$bf1f0O2n20110!s#$12!s/&i2c2H!vD%cQ5PQ6BQ6Mp,3HTP!s5$EQ6Lg02=F!~i$D!z89!'7,/3!'7,1S6c!s\9!'70$S6d!#6G'e!#6>&d!s/'c!#6G&!#65%d!s9&4fdO6!to$GQ6Kf`!s1$HQ6Jf\fXO4!s$'!s=$;Q6>ft!s1$<Q6=g02>6!%|W'+02gO3g02?Q!#L?6!%c4Pp!&bG&6!#44%!#>I2eO2S6fO2S6g!#43+IO1S6h!#6I,fO1S6iO2S6jO2S6k!#4F9IQ6h!#4F&hO2Q6gQ6j!#6ITfQ6i!sm'i!#6I%XO4S6lQ6k!#6L/6CO2S6m!#6@/mO1S6n!#6@%o!tx:mQ6n!t1'n!#6@35O4S6pQ6o!#6Cp!&}:/3!&}:F3<!%t&16qO1S6r!#5`,q!#7&$s!#6@=4!#6@$tO1S6u!sa-t!sa%v!#6FRp-0!#6IA!%sY8g02@oS6w!#6e75?g02ASS6x!sE7f3O6O7!%sZMi2d4__p!%C;$d!u$'bQ5@f1O2Q!%s^0!s+$df0Q1Zp+03D!&:H$!%;T%2TO!t-%!#7Z~!#7Z?O@!%Hh$B7S6y!~r3Q5KO4g02CPS6z!sC8!%mI$!s`7]O4Q!s[7]O4!#We,p!#F[$2O4f0!sm761!sm:}!tg$Dh!#4u6!#r6Pp+02EO!+&E$2FDS6{!t<5{O4!sF%G]S6|!sF8g02I0S6}!sC8O!%pj%!t&7y!t&$Q!s}7yO4Q!sx7y!w?$!$-h+p+02nQ5v!vd%!t26u!t2=s!t2:s!xK+!s[6q!s[:q!xK%!$X{%!w4$Q5n!te%!sm6m!sm:k!#:j$5`!#7z&bg02JHS6~!%]93!xe'!#PO'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!#Vx4!yQ,f0Q5gOB!#TV$Q5f!#TT$f0O2O3O2i2e4file!~b$eS70!{p=iO4S71!xm;!sD$!sb%z!sD:3Q1b!$%^+1Q!#AZ$36g02K]S74Q1Gg02M0S75g02NCS76f0O1Q1OQ75O1O3S77O4i2f1v!t}$fO2S78!xJ;!tA$9!w^8!sA$:O2S7;O2S7<O2S7=O2S7>O2Q5CQ11Q70!#aX,AO1Q5PQ!w}~!w}/!~K&!tM2i!x1,hQ5hO3g02OV!tW}!u]$!#4%/!%'?Pg02Q0p+02jO1g02RG!s2,S_!s2&p!#Bv:g02U7!sW,VP!s2,Wi!s2,YB!s2,Z[!s2,\4!s2,]K!s2,^d!s2,`=!s2,aV!s2,bo!tk-S!#QN9!'FA$S7?!#DW%6`O2S7@!#B?'7?O1S7A!#DL%6aO2S7BO2S7C!#BJ87?Q7A!#BJ%7AO2Q7@Q7B!#DDT`Q6a!#C9&a!#DD%fO4S7DQ7C!uB;8!uB%E!#DP-7EO1S7F!#DP$7G!u+:EQ7F!u+'F!#DP3CO4S7HQ7G!#DPp!&{`/3!&{`F3!&{`1S7IO1S7J!#Cm+7IO1O2S7K!#DP=B!vE%LO1S7M!sa-L!sa%N!#SpW!s%2GQ4Sg02dHS7Og02e4S7PQ11g02e]S7Q!xm$t!s%1vO1O1S7R!s,%S!t[%TQ!s^$Q!sY%7SO2S7U!s:1RO2!s703v!s73tQ3uO1O2!s6'uO2O3S7V!vc$3O3g02fFS7WO2!#Fe&O3S7X!&Uu+2g2S7Y!sx$!s+4!&V5$4O2S7Zf6g02gPS7[!+W|$4S7\f2Q!s5+f6!sg<5O2S7]f6!sS1!s27S7^O4f!tY2!sC%!t-2!t$%6O2S7_!st=`!tf/!sn+!sb%!yz$a!#R'%!#If@!#YH@5=Q5>Q!&XW%!+aU$k!&nM$S7b!&>F&7c!#Ij+!&?MV!&Oy$eQ7bO3S7d!t@-7O2S7e!#Zm&!t3`!sw%!+[y$8O1S7f!u<%gQ4_!sD'9O2S7h!t=h!&[`%!&Az&^O2S7iO3S7j!uU-\O2S7k!t>J!#NQ9!tUAeQ5>Q!uI,!sS@7hg02gnS7lg02hUQ!&D0+dO2Q14Q1h!|p%m!su&!vBb7kQ5>g02i8S7n!tO%Q7eO3!v-3!skAjQ7lQ!ta,8!s$,!#Q2Bg4__x!#iQ$gi2h4__x!#n`$hi2i4__x!#^s$ii2j4__x!s^%ji2k4__x!%o?$kQ!#6B5[Q1Y!~v%o!s3$KQ4d!~+%pf2O!+Y8&6f5O3!sF%f3!y7&qf5!#F|$1[Q4df7O2Q1Zf7Q!+^s&[f7Q1qf8f!',K%ZQ1Kf6!sc&r!&i#,!s+D!#SV&g!s+$h!s+$i!s+$j!s+$kf0p!&T#2Q!&|:&!#mq%!&Tk0!#D],VO1fVfWflp!%Jn%USPp,5LOSTKO!#T'$!#TU~!#TU?p+02QQ!#?u$!#>ZW7JQ!#=<'7MQ!#<eh1Q!#:U+Q!#:P:7Zf7!#8[,!s2/2!sU7_!sU<!s2-!#:14!s+%]!sW03!#:>57O2!s{>!s40!#9yB!#97a!#9%/CO2S7s!#:9't!t$a!#8l,7fO2S7u!#8lp!s/%!#::'!#qb$7v!&mO,!#E-$3O3S7w!#7s0!#8~|u!#8~Hu!#6y0!#8\ah!tI$n!t$'s!#8WRw!#8WY!#8O$!#8G$!#8?$!#87$!#8/$i2l4__x!&$d$!+n+'!#8@66O2!#8=+7O2f!+jL+7f6!#8:-Kf4!xI-2f6!#8C-8!#8C$8!#8C,8Q1qf9f7!#8C0Kf7!sl/!#8Lo!s+$l!#8RS!#M++TO2S7x!#8b,U!#8b-e!#8b1!#7~$!#8b~!#8b?g02i[Q1w!s%$!+w~0p!#XL%!#OX-@!#OX/2Q2!''e$!+Mk$!xr$2`!s8,!so1O2O2i2m2i!#\/$mS7y!+O&2!tA,!s73NO2S7zO4S7{Q5G!#:c~!#:c7g02j<S7|!'#M,Q!+t4&Q1m!+sh$1S7}Q!&u>0g02j]S7~Q1mg02k:S80!si-O2Q4F!&yB%000g02kWS8!sd+mQ3_Q4Og02l>O!'$2'mO2eS8!'X^%4GQ1ZQ4F!su&g02ldS83g02m@S84!'%L-85eQ85Q7|!&ei&Q!t|'!s7$KQ!tt$Q80!sF'O2Q4r!tl,Q8!sO%mQ!tK'5:!tK$r!sT'83Q84!&fo'86eQ86f0Q21Q4=f8f0f1O2i2n1!'+G$nQ4=Q4M!|}$nf9Q4PO1Q4Jf3!sW&>!sW%!sR-@!sR&?!sR&!#?5-!#rI1!#=C-2O2f1Q7a!#<zCg02nZ!#7dUw!#P60!#:g$87!#9?G!#;L$87Q7iO3!$'H/O7S88!#8N'8!#7rO!v7-!~2&f0Q1Kf!#<E-2!#H_$!sC$2Q1^O2!&_e&!sY'1!sA&!sY-!~C&7qf!s6$!#6T:f!#f?-`!#5s-!,'v+p+03_!#`x$nO!u@%!#5\-<i2o2z!'&%$o!s+$!#5n-o!#4[6X!#4[1W!#4[0!sP-YO!,,d2!s<&!,,g-!sy&O2O2ei2p2H!'&A$pi2q2H!'&>$qi2r2H!u3%ri2s2H!w_%si2t2H!&kA$!',5$c!u3-!$/j~!$/j$!v;6@O1Q6^O2S89!#7=2!x@$z!sR1!ul$!sn&89!#86'Q7{!#872!s9$!sc6g02o>Q1wQ7yO2O6Q1l!s3%g02o!+`3%!s\&Q6_O3O3ep!'S+D!#L+~!#L+H!$#:R!~]B^Q7l!#Fp&mO2!#C}O!sc0MQ1:O1S8:!sk+!&tDGZf0!#:l%Zf1Q8:!~21f0Q7xp+0!%z]$!#Qr~!#QrF!'^Z+!$~M%mQ3_!#qK$O2!$4&&71Q7>f:!s1$2Q7=f5!s1$3Q7<f9!s1$8Q7;!#u`6Q1qQ6A!vh$!,;g'!s/%C!,;V&!#a5%8;Q77!$8f%f!sq67Q74!sH-!&cl%!sI08Q!sk&!$pQ+!sB+:!se1f1f0!sC,9Q74Q1GQ75Q76!$]%$!#wH&O4eO4i2u2H!#B@$u!sf,O2i2v1xn2001!$:,'12v000!v2$9Q7:!sN$!$7n'O4i2w4Hpot!sl$wi2x3Hs!'6B$x!$:{'!st-!s/%!sF$ci2y3Hmo!s3$y!sS?212ni2z4Hap!#KA$zi2{3Hok!s3${!saC!t}/!s$EQ5P!+BX,2iQ5^!$ME%[Q1RQ5^O2S8<!$>>$Q5^p,!'7x'8=O2flQ5PQ8<Q8=fp!$>r7Q5MQ68O1!s_$!$>w+g0310!$?9%!+NL'!'9z%hfFQ!$8D$!$75W6rQ!$5o'6uQ!$5@\!s%2GQ4SQ7O!#nQ&!#o8'UQ!#n@$Q!#n70!#Z]8!#k^%2Q!#lk=3Q!#l:97\!wz&!#Y5c!#XUg7v!#XJm!#DX'T!#3T$>!#D'4!t5`5=Q7lQ8>!#X{~!#X{$!v4+!$:s98!$:s0!#;gX!#Xi+v!#Xi7!u6X!s}$!wV%7vQ4bO3S8?!#I$G8?!uq0!#Ye0!#Yg`!s+$d!}J9!#jo$7p!#YQ,6f3!#YQ$7r!s<%ZQ1Y!#jX$!#YH&6O2f;O2Q1[f6Q1qf7f8O!'&A&[f7Q1Kf8!'K^$8!$%w%8@!sI%!#YEI!#YKN!$?g%!#63%jO2!#YY8!#Dx'HO1!#k04!#Yw'fHfIf^p!$lf&Z!#YN1!#?T$!$@a~!$@a@8Q3QfIO6!#9o$_eO4f1f0O!xp%c!s+$NO8Q5PQ5RQ5ZfR!s1$SQ5!uD$3!s4$TQ5Xf!&o~$UQ5WfJ!s1$3Q5Vp+022g032F!#Gp0!'#;'!$&i70!#M5-2o!#M5/4S8A!s\91!$PC$8B!$P#&!sL%8B!s/'A!$P@08B!s9&4fIO9!#<q0i2|4Hpl!#=U$|i2}2H!s2%}i2~1H!s1$~i304U160pB0130i313UT!s3%1!#?_A~i324LR!sT&2!$T2<!sT'34LOW!sT%3!sTE44STK!sT%4!sT?!u;%54HsfrpB213!#P<$~!s2%i362Eu!s2$6i374E176!s4$7i384Hlk3!t0$8i395Evsh!s5%9!uqE:4Esp!sT%:!uCE;4Efr!sT%;!sTE<4Hbd!sT%<!sT'1!sT<=4Hcf!sT%=!t&E>4Hcl!sT%>!sTE?3H!sS&?!tWE@4Hs!&k'$3@!t%EA5HART!sU%A!sUEB4Hmi!sT%B!sTEC4H!w6'C!sTED5Henv!sU%D!u^?!z&%E3Lcw!sS$Ei3F5Lcsep!s5$F!yMEG6Labove!sV$G!sVEH5Lmono!sU$H!sUEI6Ltrans!sV$I!sVEJ5Lrefl!sU$J!sUEK4Lloc!sT$K!sTEL4Lpo!v8%L!sTEM5Lpush!sU$M!wzEN4Lown!sT$N!sTEO5Lperm!sU$O!sUEP5Ls!xC'P!sUEQ4Lstk!sT$Q!sTER3Lmi!sS$R!sS?!z&%S3HA!zW%Si3T4Hfc2!s4$Ti3U3Hlv!s3$Ui3V3Hcr!s3$Vi3W4Hrdd!s4$Wi3X3Hw!sA%Xi3Y3Hr!s@%Yi3Z3Hp!xj%Zi3[3H!,bP$3[i3\6Hstrat!s6$\i3]4Hlv!sQ%]i3^3Hs!sA%^i3_4Hdi!t-%_i3`3Hf!t-%`i3a3Hm!s3%ai3b3Hpq!s3$bi3c3Hq1!s3$ci3d3Hq!v<$3di3e3H!$Y^$3ei3f3Hp!s@%fi3g2HC!s2$gi3h2HQ!s2$hi3i2EN!s2$ii3j2FR!s2$ji3k2HI!s2$ki3l2c!vd%li3m3!vc'mi3n2F!s2%!,?1$!sc$2S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$^!s+$_!s+$`i3o1J!t,$oi3p4w104!s4$pi3q3w88!s3$qi3r3w8!u^%ri3s3w7!tb%si3t3w6!sM%ti3u3k3!s@%ui3v3k2!st%vi3w3k16!s3$wi3x2k!sY%xi3y2j!t#%yi3z1!{g%zi3{2!x/&{i3|2Σ!s2$|i3}5!xe,}i3~3!xd'~i405star!sB$40i412j!{Y$41i423!xq&42i432!xp%43i442!xo%44i454pat!yx$45i461!x{$46i471!|x$47o").
Qed.

(** At gz_open's return after its tail's stores into the state block ([goA_ret]): the post. *)
Lemma goS_aret : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk) (PMc : Model -> Prop) (mo : Model)
    (F' : bvmap 5 word) (fc' : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p + 248 <= lo -> 0 < addr q -> addr q + (zlen path + 1) <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  (md = GZ_READ -> w68 = wz (-1) /\ jk = -1 /\ w72 = wz LOOK /\ w80 = wz start /\ w88 = wz 0) ->
  (md <> GZ_READ -> w104 = wz 0 /\ start = 0 /\ jk = 0) -> (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' ->
  ASTA RT Σ (pin PMc mo) (goA_ret usp (addr p) cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F' fc'
                            (wz (addr p)) m (goA_fin md fd dir lvl strat (addr q) w68 w72 w80 w88 w104 J)) c3 ->
  goQ (Some (goM_g p q path md fd dir jk start lvl strat)) st c3.
Proof.
  intros p q path md fd dir jk start lvl strat Σ st m j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J PMc mo F' fc' c3
    HI FR EN HQ HinL HA0 HAlo Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl Hstrat Hch Hpl Hrd Hwr Hrdd Hcr Hlv Hfc HA3.
  pose proof HI as (Henv & Hfr & Hmi & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_live_range RT AF Σ m (addr p) 248 HART HinL) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
  destruct (GzWalkAS.asta_eq RT Σ _ _ c3 HA3) as (ms & Hret & HAe).
  destruct Hret as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & HC'
                    & MU & WM & MI').
  pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ st m m'
                (addr p) 248 HI ltac:(cbn; right; left; reflexivity) HinL MU WM MI' ltac:(lia) LOW ltac:(lia)) as HI'.
  assert (FR' : rw_cells bsegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
  { apply (rw_cells_transport bsegs _ m m' _ _ FR MU WM). cbn [disjoint_from]. split; [right; lia| exact I]. }
  assert (EN' : errno_cellA m').
  { apply (errno_munch m m' _ EN MU WM). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
  assert (HQ' : u8arr bsegs m' (addr q) (gz_bytes (path ++ [0]))).
  { apply (u8arr_transport bsegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
  exact (goS_fin p q path md fd dir jk start lvl strat Σ st m' j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J t0' t1' t2' a1' a2' a3'
           a4' a5' a6' a7' t3' t4' t5' t6' F' fc' c3 HI' FR' EN' HQ' HC' HA0 HAlo Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl
           Hstrat Hch Hpl Hrd Hwr Hrdd Hcr Hlv Hfc (asta_true RT Σ _ _ c3 HAe)).
Qed.

(** A write handle at gz_reset's tail (0x87810): gz_reset (pure), the tail's stores, the epilogue, the post. *)
Lemma goS_tailW : forall (p q : ptr) (path : list Z) (fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_mid GZ_WRITE dir lvl strat (wz fd) (addr q) J) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) s1 (wz (addr p)) a1 a2
                             a3 a4 a5 a6 a7 (wz (addr p + 24)) s3 s4 s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_WT) fc' None m (seg_rom bsegs))) cf ->
  implMAWk 0 (gbind gops (gz_reset gops (goM_g p q path GZ_WRITE fd dir 0 0 lvl strat)) (fun g3 => gret gops (Some g3)))
    st goQ cf.
Proof.
  intros p q path fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10
    s11 t3 t4 t5 t6 PMc cf F' fc' HI FR EN HQ HC HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hdir Hlvl Hstrat Hch Hpl Hcr Hlv Hfc
    Hms HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  apply goS_reset; [reflexivity|]. rewrite GRET.
  change (goM_reset (goM_g p q path GZ_WRITE fd dir 0 0 lvl strat))
    with (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat).
  eapply (wk_ret_evt RT AF nstep _ st goQ Σ PMc (cfg_model cf) _ _ cf Hms (asta_pin RT Σ PMc _ cf HA)).
  { intros ms <-. eapply goA_w6t; eassumption. }
  intros c3 HA3.
  exact (goS_aret p q path GZ_WRITE fd dir 0 0 lvl strat Σ st m j0 k8 k16 k24 k32 (ga68 J) (ga72 J) (ga80 J) (ga88 J)
           (wz 0) J PMc (cfg_model cf) F' fc' c3 HI FR EN HQ HinL HA0 HAlo Hq0 Hq1 Hpq (or_intror eq_refl) Hfd Hdir
           ltac:(lia) Hlvl Hstrat Hch Hpl ltac:(unfold GZ_WRITE, GZ_READ; intros E; lia)
           (fun _ => conj eq_refl (conj eq_refl eq_refl))
           ltac:(unfold GZ_WRITE, GZ_READ; intros E; lia) Hcr Hlv Hfc HA3).
Qed.

(** The world across stores into the state block only. *)
Lemma goS_wA : forall (p q : ptr) (path : list Z) (Σ : rts RT) (st : St) (m m' : mem) (j0 k8 k16 k24 k32 : list byte),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> addr p + 248 <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  munch [(addr p, addr p + 248)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m'
  /\ rw_cells bsegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
  /\ errno_cellA m' /\ u8arr bsegs m' (addr q) (gz_bytes (path ++ [0])).
Proof.
  intros p q path Σ st m m' j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU WM MI'.
  pose proof HI as (Henv & Hfr & Hmi & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_live_range RT AF Σ m (addr p) 248 HART HinL) as (HA0 & _ & HAseg). unfold SEGTOP_A in HAseg.
  split; [exact (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ st m m'
                   (addr p) 248 HI ltac:(cbn; right; left; reflexivity) HinL MU WM MI' ltac:(lia) LOW ltac:(lia))|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ FR MU WM); cbn [disjoint_from]; split; [right; lia| exact I]|].
  split; [apply (errno_munch m m' _ EN MU WM); cbn [disjoint_from]; unfold TP_A; split; [lia| exact I]|].
  apply (u8arr_transport bsegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(** gz_open's model after open gave [fd] (goM_k's [inl fd'] branch, the start 0). *)
Definition goM_ok (p q : ptr) (path : list Z) (md fd dir lvl strat : Z) : M St (option G) :=
  let g0 : G := goM_g p q path md fd dir 0 0 lvl strat in
  gbind gops (if md =? GZ_APPEND then
                gbind gops (c_lseek gops fd 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g0))
              else gret gops g0) (fun g1 =>
  gbind gops (if g_mode g1 =? GZ_READ then
                gbind gops (c_lseek gops fd 0 SEEK_CUR) (fun r =>
                gret gops (set_start (match r with inl o => o | inr _ => 0 end) g1))
              else gret gops g1) (fun g2 =>
  gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3)))).

(** From open's return with [fd] (0x877a8): the fd field, by the mode: READ's lseek(SEEK_CUR), APPEND's
    lseek(SEEK_END), gz_reset, the epilogue, the post. *)
Lemma goS_ok : forall (p q : ptr) (path : list Z) (md fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_full md dir lvl strat (goA_set32 J (wz (addr q)))) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) -> (dir = -1 \/ dir = 0 \/ dir = 1) ->
  (md = GZ_READ -> dir = 1 \/ dir = -1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) s1 (wz fd) a1 a2 a3 a4
                             a5 a6 a7 (wz (addr p + 24)) s3 s4 (wz (addr p)) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RO) fc' None m (seg_rom bsegs))) cf ->
  implMAWk 0 (goM_ok p q path md fd dir lvl strat) st goQ cf.
Proof.
  intros p q path md fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10
    s11 t3 t4 t5 t6 PMc cf F' fc' HI FR EN HQ HC HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat Hch Hpl Hcr
    Hlv Hfc Hfdo Hms HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CLseek) as HsL. pose proof (Hcstk CLseek) as HcL.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (HXe : forall x, usp + -176 <= x < usp -> outside ERRNO_IV x)
    by (intros x Hx; cbn [outside ERRNO_IV]; unfold TP_A; split; [lia| exact I]).
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. eapply goA_w6k; eassumption. }
  intros ms1 c1 Hpost HA1. unfold goA_w6k_post in Hpost.
  unfold goM_ok. cbv zeta.
  destruct Hmd as [Em|[Em|Em]]; subst md.
  - (* READ: lseek(fd, 0, SEEK_CUR) -> start, gz_reset, the tail *)
    pose proof (Hrdd eq_refl) as Ed.
    rewrite Z.eqb_refl in Hpost. cbv iota in Hpost.
    destruct Hpost as (a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    pose proof HI1 as (Henv1 & Hfr1 & _ & HART1 & Hst1 & _ & _ & _ & _ & Efr1 & Esp1 & Evsh1 & _).
    replace (GZ_READ =? GZ_APPEND) with false by reflexivity. cbv iota.
    rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    replace (g_mode (@goM_g ptr DS IS p q path GZ_READ fd dir 0 0 lvl strat) =? GZ_READ) with true by reflexivity.
    cbv iota.
    rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ st
             (fun g2 s' c' => exists start, g2 = @goM_g ptr DS IS p q path GZ_READ fd dir 0 start lvl strat
                /\ implMAWk 0 (gbind gops (gz_reset gops (@goM_g ptr DS IS p q path GZ_READ fd dir 0 start lvl strat))
                                 (fun g3 => gret gops (Some g3))) s' goQ c') _ c1).
    2: { intros g2 s' c' (start & -> & H). exact H. }
    rewrite GBIND.
    replace GOA_LSEEK with (cpc_of CLseek) in HA1 by (rewrite Hcpc_l; reflexivity).
    eapply (wk_callA0 RT nstep Hnobs).
    1: exact (Hlseek [(q, zlen path + 1); (p, GZ_STATE_SIZE)] fd 0 SEEK_CUR ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_CUR; lia) ltac:(lia)).
    16: exact HA1.
    + intros mo. exact (NB_LSEEK fd 0 SEEK_CUR st mo).
    + exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
    + split; [unfold gzw; rewrite Z.mod_small by lia; reflexivity|]. split; [reflexivity|].
      split; [reflexivity| exact EN1].
    + constructor.
    + rewrite E176. lia.
    + rewrite E176. exact U16'.
    + exact Hfc.
    + exact (pin_fdfs_only PMc _ Hfdo).
    + exact (pin_mat_stable PMc _ Hms).
    + exact HART1.
    + split; [rewrite E176; exact Hst1|]. split; [rewrite Esp1; exact LOW0|].
      split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
    + rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh1). lia.
    + rewrite Efr1. lia.
    + pose proof CRB0. lia.
    + pose proof LVB0. lia.
    + intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
      destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
      destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
      destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
      rewrite (ret_pc_even GOA_RLS_C) in HAe by (unfold GOA_RLS_C; lia).
      pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                    m1 m2 ERRNO_IV HI1 Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
      pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) HXe) as FR2.
      assert (HC2 : rw_cells bsegs m2 (addr p) (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree bsegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree bsegs m1 m2 _ _ HQ1). rewrite goA_len.
        eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
      destruct HR as [Hr EN2].
      rewrite GRET. apply goS_wk_ret.
      exists (match r with inl o => o | inr _ => 0 end). split; [reflexivity|].
      assert (Hst0 : 0 <= match r with inl o => o | inr _ => 0 end < 2 ^ 63)
        by (destruct r as [o|o]; [destruct Hr; lia| lia]).
      apply goS_reset; [reflexivity|]. rewrite GRET.
      change (goM_reset (@goM_g ptr DS IS p q path GZ_READ fd dir 0 (match r with inl o => o | inr _ => 0 end) lvl
                                strat))
        with (@goM_g ptr DS IS p q path GZ_READ fd dir (-1) (match r with inl o => o | inr _ => 0 end) lvl strat).
      eapply (wk_ret_evt RT AF nstep _ st' goQ Σ' (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                (asta_pin RT Σ' _ _ cf' HAe)).
      { intros ms <-. assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp1; exact LOW0).
        pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _).
        assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
          by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
        eapply goA_w6r; eassumption. }
      intros c3 HA3.
      pose proof Hlv' as Hlv''. cbn [Nat.add] in Hlv''.
      exact (goS_aret p q path GZ_READ fd dir (-1) (match r with inl o => o | inr _ => 0 end) lvl strat Σ' st' m2 j0 k8
               k16 k24 k32 (wz (-1)) (wz LOOK) (wz (match r with inl o => o | inr _ => 0 end)) (wz 0) (ga104 J) J
               (fun _ => True) (cfg_model cf') F2 fc2 c3 HI2 FR2 EN2 HQ2
               ltac:(pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2';
                     assumption)
               HA0 HAlo Hq0 Hq1 Hpq (or_introl eq_refl) Hfd Hdir Hst0 Hlvl Hstrat Hch Hpl
               (fun _ => conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))
               ltac:(intros E; exfalso; exact (E eq_refl)) (fun _ => conj Ed eq_refl) ltac:(lia) ltac:(lia) Hfc2 HA3).
  - (* WRITE: gz_reset's tail *)
    replace (GZ_WRITE =? GZ_READ) with false in Hpost by reflexivity.
    replace (GZ_WRITE =? GZ_APPEND) with false in Hpost by reflexivity. cbv iota in Hpost.
    destruct Hpost as (a1' & a2' & a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    replace (GZ_WRITE =? GZ_APPEND) with false by reflexivity. cbv iota.
    rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    replace (g_mode (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat) =? GZ_READ) with false by reflexivity.
    cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    exact (goS_tailW p q path fd dir lvl strat Σ st m1 j0 k8 k16 k24 k32 J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (pin PMc (cfg_model cf)) c1 F' fc' HI1 FR1 EN1 HQ1 HC1 HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hdir Hlvl Hstrat
             Hch Hpl Hcr Hlv Hfc (pin_mat_stable PMc _ Hms) HA1).
  - (* APPEND: lseek(fd, 0, SEEK_END), mode := WRITE, gz_reset's tail *)
    replace (GZ_APPEND =? GZ_READ) with false in Hpost by reflexivity.
    rewrite Z.eqb_refl in Hpost. cbv iota in Hpost.
    destruct Hpost as (a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    pose proof HI1 as (Henv1 & Hfr1 & _ & HART1 & Hst1 & _ & _ & _ & _ & Efr1 & Esp1 & Evsh1 & _).
    rewrite Z.eqb_refl. cbv iota.
    rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ st
             (fun g1 s' c' => g1 = @goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat
                /\ implMAWk 0 (gbind gops (gz_reset gops (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat))
                                 (fun g3 => gret gops (Some g3))) s' goQ c') _ c1).
    2: { intros g1 s' c' (-> & H). cbv beta.
         replace (g_mode (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat) =? GZ_READ) with false
           by reflexivity.
         cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. exact H. }
    rewrite GBIND.
    replace GOA_LSEEK with (cpc_of CLseek) in HA1 by (rewrite Hcpc_l; reflexivity).
    eapply (wk_callA0 RT nstep Hnobs).
    1: exact (Hlseek [(q, zlen path + 1); (p, GZ_STATE_SIZE)] fd 0 SEEK_END ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_END; lia) ltac:(lia)).
    16: exact HA1.
    + intros mo. exact (NB_LSEEK fd 0 SEEK_END st mo).
    + exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
    + split; [unfold gzw; rewrite Z.mod_small by lia; reflexivity|]. split; [reflexivity|].
      split; [reflexivity| exact EN1].
    + constructor.
    + rewrite E176. lia.
    + rewrite E176. exact U16'.
    + exact Hfc.
    + exact (pin_fdfs_only PMc _ Hfdo).
    + exact (pin_mat_stable PMc _ Hms).
    + exact HART1.
    + split; [rewrite E176; exact Hst1|]. split; [rewrite Esp1; exact LOW0|].
      split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
    + rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh1). lia.
    + rewrite Efr1. lia.
    + pose proof CRB0. lia.
    + pose proof LVB0. lia.
    + intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
      destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
      destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
      destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
      rewrite (ret_pc_even GOA_RLS_E) in HAe by (unfold GOA_RLS_E; lia).
      pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                    m1 m2 ERRNO_IV HI1 Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
      pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) HXe) as FR2.
      assert (HC2 : rw_cells bsegs m2 (addr p) (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree bsegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree bsegs m1 m2 _ _ HQ1). rewrite goA_len.
        eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
      destruct HR as [_ EN2].
      assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
        by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2';
            assumption).
      rewrite GRET. apply goS_wk_ret. split; [reflexivity|].
      eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
      { exact mat_stable_true. }
      { exact (asta_pin RT Σ' _ _ cf' HAe). }
      { intros ms <-. assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp1; exact LOW0).
        eapply goA_w6e; eassumption. }
      intros c3 HA3.
      destruct (GzWalkAS.asta_eq RT Σ' _ _ c3 HA3) as (ms3 & Hw & HA3e).
      destruct Hw as (a1'' & m3 & -> & HC3 & MU3 & WM3 & MI3).
      destruct (goS_wA p q path Σ' st' m2 m3 j0 k8 k16 k24 k32 HI2 FR2 EN2 HQ2 HinL2 HAlo Hpq MU3 WM3 MI3)
        as (HI3 & FR3 & EN3 & HQ3).
      exact (goS_tailW p q path fd dir lvl strat Σ' st' m3 j0 k8 k16 k24 k32 J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               _ _ _ (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 HI3 FR3 EN3 HQ3 HC3 HinL2 HA0 HA16 HAlo Hq0 Hq1 Hpq
               Hfd Hdir Hlvl Hstrat Hch Hpl ltac:(lia) ltac:(lia) Hfc2 (pin_mat_stable _ _ mat_stable_true) HA3e).
Qed.

(** gz_open's model from the open on (goM_k's [Some q] branch, fd = -1). *)
Definition goM_open (p q : ptr) (path : list Z) (pm : gzmode) : M St (option G) :=
  gbind gops (c_open gops path (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) 438)
    (fun rfd =>
  match rfd with
  | inr _ => gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None))
  | inl fd' => goM_ok p q path (pm_mode pm) fd' (goA_dir pm) (pm_level pm) (pm_strategy pm)
  end).

(** From snprintf's return (0x8771c): open's flags, open(path, flags, 0666) (its one bit), then the fail path (free
    the copy and the state) or [goS_ok]. *)
Lemma goS_open : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm)
                                                                  (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm)) a0 a1
                             a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7
                             (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom bsegs))) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPcl HPin HP1 HP2 HP8 HPL HQ HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv Hfc
    Hfdo Hms Ho KB HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c COpen) as HsO. pose proof (Hcstk COpen) as HcO.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (HXe : forall x, usp + -176 <= x < usp -> outside ERRNO_IV x)
    by (intros x Hx; cbn [outside ERRNO_IV]; unfold TP_A; split; [lia| exact I]).
  destruct Hpm as [Hmd0 Hdr0]. unfold goA_rej in Hrej. apply orb_false_elim in Hrej as [Er1 Er2].
  assert (Hmd : pm_mode pm = GZ_READ \/ pm_mode pm = GZ_WRITE \/ pm_mode pm = GZ_APPEND).
  { destruct Hmd0 as [E|E]; [rewrite E in Er1; discriminate| exact E]. }
  (* the flags, to open's entry *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. eapply (goA_w5c RT AF lo usp P (addr p)); try eassumption.
    - split; [exact Hmd0| exact Hdr0].
    - unfold goA_rej. rewrite Er1, Er2. reflexivity. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  rewrite (KB c1 (obsF_trans' _ _ _ Ho Ho1)).
  unfold goM_open. replace (-1 >? -1) with false by reflexivity. cbv iota. rewrite GBIND.
  replace GOA_OPEN with (cpc_of COpen) in HA1 by (rewrite Hcpc_o; reflexivity).
  eapply (wk_callAW RT nstep Hnobs env frame addr cl_live cl_frames
            (fun cf0 => if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm)
                                                                   (pm_excl pm) (pm_nonblock pm)) O_LARGEFILE)) (cfg_model cf0)
                        then 1%nat else 0%nat)).
  1: exact (Hopen [(q, zlen path + 1); (p, GZ_STATE_SIZE)] P path (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm) fP kP
              Hmd HPL).
  15: exact HA1.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HPc|].
    split; [exact HPcl|]. split; [exact HPin|]. split; [exact HP1|]. split; [exact HP2|]. split; [exact HP8|].
    split; [exact EN| exact SSP].
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc _ Hfdo).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RO) in HAe by (unfold GOA_RO; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 ERRNO_IV HI Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) HXe) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
    { apply (u8arr_agree bsegs m m2 _ _ HQ). rewrite goA_len.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
    destruct HR as [Hr EN2].
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp; exact LOW0).
    pose proof HART2 as HART2'.
    destruct r as [fd|e]; cbv iota.
    + (* open gave fd *)
      destruct Hr as [-> Hfd].
      assert (Hdir : goA_dir pm = -1 \/ goA_dir pm = 0 \/ goA_dir pm = 1).
      { unfold goA_dir. destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 0)); [right; right; reflexivity|].
        destruct Hdr0 as [E|[E|E]]; rewrite E; auto. }
      assert (Hrdd : pm_mode pm = GZ_READ -> goA_dir pm = 1 \/ goA_dir pm = -1).
      { intros E. unfold goA_dir. rewrite E, Z.eqb_refl. cbn [andb].
        destruct Hdr0 as [D|[D|D]]; rewrite D; cbn [Z.eqb Pos.eqb]; [left; reflexivity| | right; reflexivity].
        rewrite E, D in Er1. cbn in Er1. discriminate Er1. }
      destruct Hlv0 as [Hlvl Hstrat].
      exact (goS_ok p q path (pm_mode pm) fd (goA_dir pm) (pm_level pm) (pm_strategy pm) Σ' st' m2 j0 k8 k16 k24 k32 J
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 EN2 HQ2 HC2 HinL2 HA0 HA16
               HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat (proj2 HPc) HPL ltac:(lia) ltac:(lia) Hfc2
               fdfs_only_true mat_stable_true (asta_true RT Σ' _ _ cf' HAe)).
    + (* open failed: free(q), free(state), NULL *)
      subst h0.
      eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
      { exact mat_stable_true. }
      { exact (asta_pin RT Σ' _ _ cf' HAe). }
      { intros ms <-. eapply goA_w6f; eassumption. }
      intros c3 HA3.
      destruct (GzWalkAS.asta_eq RT Σ' _ _ c3 HA3) as (ms3 & Hw & HA3e).
      destruct Hw as (a2' & a3' & m3 & -> & HC3 & MU3 & WM3 & MI3).
      destruct (goS_wA p q path Σ' st' m2 m3 j0 k8 k16 k24 k32 HI2 FR2 EN2 HQ2 HinL2 HAlo Hpq MU3 WM3 MI3)
        as (HI3 & FR3 & EN3 & _).
      exact (goS_free2 p q (zlen path + 1) Σ' st' m3 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 Hfc2 HI3 FR3 EN3 ltac:(lia) ltac:(lia) ltac:(lia)
               (pin_fdfs_only _ _ fdfs_only_true) (pin_mat_stable _ _ mat_stable_true) HA3e).
Qed.

(** From snprintf's entry (0x470e8 from 0x87718): snprintf(q, len + 1, "%s", path), then [goS_open]. *)
Lemma goS_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> In (addr q, zlen path + 1) (rt_live RT Σ) ->
  0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB))
                              (wz (goA_s1 pm)) (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7
                              (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1))
                              (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 PMc cf F' fc'
    HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HqL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms Ho KB HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CSnprintf) as HsS. pose proof (Hcstk CSnprintf) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  destruct LIT as (Hf0 & Hf1 & Hfacc).
  pose proof (af_acc_live RT AF Σ m _ _ HART HqL) as (_ & Hqacc).
  apply (goS_ret_unbind kb (zlen path) (fun _ => goM_open p q path pm)).
  replace GOA_SNP with (cpc_of CSnprintf) in HA by (rewrite Hcpc_sn; reflexivity).
  eapply (wk_callA0k RT nstep Hnobs).
  1: exact (Hsnp [] [(p, GZ_STATE_SIZE)] q (zlen path + 1) 0x21280 P fP kP path ltac:(lia) ltac:(lia) ltac:(lia)).
  17: exact HA.
  - intros mo tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - intros mo tr r mo' Hp. exact (tpath_ret_keep nstep _ mo tr r mo' Hp).
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [lia|].
    split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
    split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m P path SLK)| reflexivity].
  - cbn [zlen fmt_sA length Z.of_nat Pos.of_succ_nat].
    repeat apply Forall_cons; try apply Forall_nil; intros _.
    + split; [exact Hqacc| left; exists (addr q), (zlen path + 1); split; [exact HqL| lia]].
    + split; [exact (Hfacc Σ m HART)| right; right; right; change (zlen fmt_sA + 1) with 3; split; lia].
    + split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact Hfdo.
  - exact Hms.
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk') Ho1.
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RP) in HAe by (unfold GOA_RP; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m m2 _ [] P 16 xw Hfr2 HPcl ltac:(lia) I). }
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    exact (goS_open path pm p q Σ' st' m2 mo0 kb j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPcl2 HPin HP1 HP2 HP8 HPL HQ2 HinL2 HA0 HA16 HAlo
             Hq0 Hq1 Hpq Hpm Hrej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ Ho Ho1) KB (asta_true RT Σ' _ _ cf' HAe)).
Qed.

(** From strlen's return (0x876dc): malloc(len + 1) (never NULL), the path field := q, snprintf's entry, then
    [goS_snp]. *)
Lemma goS_m2 : forall (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                             (wz (zlen path)) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                             (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom bsegs))) cf ->
  implMAWk kb (goM_k path p pm) st goQ cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openB2 ()) [] "#I@-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g0000S10g000PS11O1g033jp,3ptrg000nS12p,2RTO1p,2Stg002?S13g002bS14g003@S15Q!s%1g003eS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004JS1>Q13Q14Q18!s\%?O1pB1!tn$@g00ZYS1Ag01CjS1BQ10Q1?O1S1CQ!s%-g004lQ11Q1BQ1=!s%[Ap-0!tH%g007[S1Dg006JQ!ud$76S1E!u[$!uS&FO1Q1=O2S1G!u7':!s@%Hg008PS1I!vX$!vr%p,2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!wB$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg009fS1Jg00:FS1K!t?%Q11O2S1Lg00:fS1M!s<+fTg00=RS1NO4g00>lS1OQ1LO1S1PO3fSfRfQODg00?LS1Qg00@`S1RfRg00;FS1S!tM%g00B3S1T!xn1EQ1FO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO2S1[g00BQS1\!v-&fUO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fOfNfMfLfKOCO4Q1QQ1RfS!t?'V!{V$5>S1]g036ZS1^fW!s:$7mS1_!s2&9HS1`!s2&:\S1afWO1fKO5!vW$ClS1bfTO1g029RS1c!y]%g03<3S1dQ1RfVg03=GS1eQ1Jg02M0S1fg03>]S1gf0O1Q1OQ1fO1O3S1hO4i201gpB0120O2g03@0S1i!sn$p,1Pf[O4g03AFS1jQ1RfWp,1PQ1Sg00;cS1kQ11f\O2g00=4S1l!zf%2!sZ$BUS1mfX!sl$]O3p,6clientp,1cfZg00P6S1nQ1<Q1[O2S1o!t%%lQ!}n%pO5g01B@S1qQ1K!|u%O2S1rQ1M!s4%fQfPO4!z~11cO1O3g00JdS1sfRp,1PO2Q1sQ1S!t-%pO2S1tg00RFS1uQ1SfSg03D9S1vfRO1O2!tQ$8O1S1wO2!uQ$KZS1xQ11g01YUS1y!so%wO2S1zg00HOS1{!tC%HS1|Q!v4%cO2!t;$Q!u6,!|&$}!u6'1!y-'bO1!tB$!{7/!s%+!~V&~O1S20O1S21O!s$&S2!w-$0VMS23!}p$faO2O3Q1|Q1{!t''c!uI%x!tA$y!s<'dO1!tk&{O3!v<'!sA%eO1Q22O2!~I$!uu%@S24!sK1f!sK&!u-1!s%GE!s%B2!uP$5!u['!s$,S26!s;5!sI37O1S28!x_&l!t#-!tig!s%3!sk8;O1S29O1S2:!tc';!s,%<O1!s$aS2=!wF-!zZ%3ENfhO1Q1xg01dAS2>g03FkfiO1g03HFO3g03HffjO1!v2$ug00RcS2?!#89%3Σ0O2S2@g03JCS2AQ22!yH$!sH&fi!{j&USS2Bg00UmS2CQ1}Q!z2'j!sG&WbS2DQ!sB0!t,,EO2S2Fg01V5S2Gg01VTS2HO1O2S2I!se$X9S2JfH!u,$KVfL!s/$LmfM!s/$NDS2Kfkg03O\S2LfM!{<%DQ2KfmQ2Lf0!{M+BfmQ2>Q1Bg03PRg03R1g03SKft!sp$Tdg03UAS2MQ1^fs!s:$VUS2N!s2&WkS2O!s2&Y>S2PfsO1O4g03ZUO2O2Q2Lf1!v@%GQ2HO1Q2Hn010!s#$20000O3!#=e$i213cfopB1121g00YGS2Q!vR%pfP!wx$0[kS2Rg00]2S2Sg00^BS2TfcQ1op,2gpp,2tpfbfaf`Q!#6%%Sg03[mS2U!}D-q!#3G5!#3>$2VO1S2WO1S2XO1S2YO2S2Z!|%'!sJ&[!y_$\MS2\!uX$!t8$g03]\S2]fr!vx%!tL%kQ11fsO2O2f_f^f]f\f[fZfY!sF&2Z!sQ,T!#8Z%S2^!s9%!#71$S2_fX!s7'!u5+O2fW!sj'\O2S2`!tT+_6S2a!tT%fVfUfT!#>k%OfN!sJ+`SO2S2bfMg00`fS2cQ1=O1S2dfng00aHS2eQ1RO1O7O2fOO5p,5Hlawsg00bbQ1R!#AiI!#:_%O8g00N]S2fg00d:!sf83envO5S2gQ!sL$eU!sL@h!sL%fl!tW@O5S2i!sP%hI!ss:4S2j!sI%ia!uOKO7S2k!s[%k>!s[CO6S2l!sS%lV!uK@m!sL%mm!sL<!tO+6S2n!sT%oL!sQ&!sK$!sE&3S2o!sE$10j!sE9p!sE%2I!sE9q!sE%3g!sE9r!sE%5F!vMB!xn'6S2sg016d!uPD!sZ,7S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31g03amS32!tA$5nstepQ2K!tL$foQ1>g01:F!tV+DSp,2ISO3S33O1S34g03cDS35fvftfuO3frg018DS36fRO:f0Q2gQ31Q2fQ2hQ30Q!t79sQ34Q35fzfxfyO3fvQ36fV!sf%!s]$2fQ2iQ2~!sf:w!sf&~f|f}O3fzQ36fZ!sf%!s]$2fQ2jQ2}!sf:{!sf%p+01Cp+01Ap+01BO3f~Q36f^!so%!sf$2fQ2kQ2|!so9p+01@!sr,Gp+01Ep+01FO3!t'$Q36fb!su%!sl$2fQ2lQ2{!su=D!su,Kp+01Ip+01J!su%GQ36ff!su%!sl$2fQ2mQ2z!su=H!su,Op+01Mp+01N!su%KQ36fj!su%!sl$2fQ2nQ2y!su=L!su,Sp+01Qp+01R!su%OQ36fn!su%!sl$2fQ2oQ2x!su=P!su,Wp+01Up+01V!su%SQ36fr!su%!sl$2fQ2pQ2w!su=T!su,[p+01Yp+01Z!su%WQ36fv!su%!sl$2fQ2qQ2v!su=X!su,_p+01]p+01^!su%[Q36fz!su%!sl$2fQ2rQ2u!su=\!su,cp+01ap+01b!su%_Q36f~!su%!sl$2fQ2sQ2t!su=`!su,gp+01ep+01f!su%cQ36p+01C!sx%sQ2!sY$CQ!#U+~!#U+-Q1JQ1LQ!#Tg,p+01hQ1NO4Q1P!tt%!u,$f!u2$ODQ2f!tR'!v=%!sD%!so9i!so,S37!#@t$t!tM%O7!sp$!u>'!t{,!sy$!u$$!s~%!#>x$3uspO2S38g01=1S39!sf$g01>MS3:Q1R!vt%2!s;%?_S3;!u}%+01h!w8&!sB%A0S3<!sW'!tY$Q1[O4!#:,$OUS3=!u?$LQ1qQ!#N{4g01BWS3>!#X7+0O3O1g01C4S3?!s=14S3@!#GB'+01iO2O3i222pnpB0122Q37!te'CQS3AQ1}!xA/1cO1!sf/hO2S3B!sX$Q3AQ1r!#Rj4g01DIS3C!sZ1D!sZ%2B!#H~%3BO2Q!#I4&!t@3O2S3E!sA$LQ37O2!#G+$fQ1xQ10Q1rO1S3FQ3DQ!t4'!#Il&3G!t5%!#SB&E`S3H!tW/Q!s5'!sX+I!sX,Cg01G4S3J!sX1J!sX2KO3g01HHS3L!|+'!w_$Q2EQ3BQ1PQ37O6!u+%!s$3!}[=e!}[,lp+01jp+01k!{e%h!}[&HO:f0!{b1i!sF%!{b8k!{b,!{_Lj!{_+iQ38Q!{L&Q!{G+i!wP%!{B-k!s=%!y%%!{='i!{=0Q!{82!zR1lO2S3MO3!zO&!uA8l!}}/N!z>,!zk@kO2S3O!zk@Q!zf-!sU$P!zf3O!zf%!zN,N!zN03FQ3PQ!z60Q!z1-kO2Q!yy0Q!yt-!sC$KO3Q!y_7O!y_$N!y_<!x0<k!x0+j!x08j!x04!z-%!x02j!x0NmO2!x,Am!x,/Q!x,?3M!wvL!yN$R!wv3M!wv3Q!wv4R!wv=l!wv?l!wv?M!wv$Q!wv9!~U=i!~U+2!wz$np+01o!~U%l!~U&L!~U%!x\8m!x\+l!x\8m!x\4o!s=%!x\1m!x\M20O2S3S!x_@20!x_/T!}fJoO2S3U!xnL!sU$V!xn3U!xn3T!xn4V!xn=o!xn?o!xn?U!xn$T!xn:!wY/n!wY3!xh&!wY2n!wYN1!}7B21!wV/W!}7@S!wGK!xw%X!wG3S!wG3W!wG4X!wG<20!wG>!sC%!wG;S!wG$W!wG7!}5=m!}5,4p+022p+023!}5$20!}5&PO:f0!x,+!tS$!x,1!sT$1!x,121!x,N4O2S3Y!x0A4!x0/Z!|`I23O2S3[!x?L!sU$\!x?3[!x?3Z!x?4\!x?=3!x??3!x??[!x?$Z!x?8!wG1!x%%!wG22!wGN5!|NC5!wD/]!|N@Y!w5L!xe$^!w53Y!w53]!w54^!w5=4!w5?4!w5?Y!w5$]!w55!|L<21!|L,8p+026p+027!|L%4!|L&T!|L%!ws,!sK$4!ws25!wsN8O2S3_!wvA8!wv/`!|<J7O2S3a!x,L!sU$b!x,3a!x,3`!x,4b!x,=7!x,?7!x,?a!x,$`!x,6!w-/6!w-N9!{{C9!w'/c!{{@_!vtL!xL$d!vt3_!vt3c!vt4d!vt=8!vt?8!vt?_!vt$c!vt3!{y=5!{y,<p+02:p+02;!{y%8!{y&X!{y%!wZ'8!wZN<O2S3e!w]A<!w]/f!{bJ;O2S3g!wlL!sU$h!wl3g!wl3f!wl4h!wl=;!wl?;!wl?g!wl$f!wl4!vlC=O2S3i!vlA=!vl/j!{K@e!v]L!x5$k!v]3e!v]3j!v]4k!v]=<!v]?<!v]?e!v]$j!v]1!{I=9!{I,@p+02>p+02?!{I%<!{I&\!{I%!wC??O2S3l!wCA?!wC,!w@@l!w@L!tD$m!w@3l!w@2!t[8@!xx/n!wa4m!wa=?!wa??!wa?l!wa$n!wa2!~/G@O2S3o!v6L!sU$p!v63o!v6GA!v6/q!v64p!v6=@!v6?@!v6?o!v6$q!v6/!zo==!zo,Dp+02Bp+02C!zo%@!zo&`!zo%!vtCBO2!vqLCO2S3r!vq2!sr-!sF$s!w$GD!w$/t!w$4r!w$=C!w$?C!w$?s!w$$t!w$0!unIDO2S3u!un=!sF$v!unGE!un/w!un4u!un=D!un?D!un?v!un$w!un,!yn=A!yn,Hp+02Fp+02G!yn%D!yn&d!yn+!vTBF!yp'!vQ7GO2S3x!vQGH!vQ/y!vQ4C!sy/!v]=G!v]?G!v]?x!v]$y!v]-!uI:HO2S3z!uIGI!uI/{!uI>H!uI?H!uI?H!uI?z!uI${!uI'!x~=E!x~,Lp+02Jp+02K!x~%H!x~&h!#vf$!v/6J!uN%!v+CK!#;Y,!v%=K!v%?K!v%?K!v%>!t|-KO2Q1P!tq9L!tq-6!ts>L!ts?L!ts?L!tsIL!ts>M!ts3!xF=I!xF,Pp+02Np+02O!xF%L!xF&l!xF$!uY4N!uY?O!uY?O!uYIO!uY>P!uY4!tT7P!tT?P!tTIP!tT>Q!tT1!w,=M!w,,!s{$Rp+02S!w,%P!w,%20!w,'!u:1R!u:?S!u:IS!u:>T!u:2!t57T!t5IT!t5>U!t5/!vG=Q!vG,Xp+02Vp+02W!vG%T!vG&4!vG+!ts0V!tsIW!ts>X!ts/p,5CALL0g01fj!se%!$'l%2m0Q3!#R9$O5Q!#W&'!$+7$2log01KKS3|Q1<Q38O2S3}O4S3~!vz$sQ1uQ3Ig01h?S40O2S4!#d~$O2S42!sI'S!so'iVO2S43Q3}O2S44!sF+Q3}Q1pO2g01jlS45O2S46!yT&1y!sD'Q1{O3S47O2S48O2S49O2S4:!wF=V!wF,]p+02[p+02\!wF%Y!wF&9!#>6$~Q4:Q2fQ42Q49!sx=Z!sx,ap+02_p+02`!sx%]!sx&=!sx$!so%2fQ44Q48!sx=^!sx,ep+02cp+02d!sx%a!sx&A!sx%!so$2fQ46Q47!sx=b!sx,ip+02gp+02h!sx%e!sx&E!sx%6Q47g01Ie!}`'!xT$1!x+$;Q1[O3g01L5!sD'}!$0'%3g0296S4<!s<%!s+$!yK1f0O4i231zpB0123f?!s`%f0O6!sQ3!sz&4Q!su/1sQ43f0O2!sf%S4=f8!si&1O6!sE%!$1`&!s_31Sf0!$Z&$4>Q45!sj,?f5!sj&2!sj%!$a2&!sT&@!sT$!su1!zA&!sx&!z@$!su'A!su+3O!zk,!sx0B!sW%,6Hstk_cg01lDS4C!$S7%SQ1lQ1YO1S4Dp,9cstack_ofQ4CO1O2p,8!s8'g00T:S4EO1O2S4Fp,5HcstkQ!sq+{!sf6S4Gg01PlS4H!#@V63!sI$IO2S4J!#@\C32!#@\-S4KO2S4LO2Q1sg01O5S4MQ4JO1S4NQ1SQ4MQ3EO1S4OQ4MQ4KO1S4PO2S4QO2S4Rg01QSS4SQ1BQ11Q2BQ4M!sp%R8S4TQ4JQ4Ng01RZS4UQ11Q4NO2Q4LQ4Qg01S4S4V!sa$!s%%1!s%%g01SZS4W!t@$!s%$1Sg01T:S4XQ3EQ4OQ!ss&OO2S4YQ4KQ4P!s:'PO2OBO<fVO4Q4RQ!vQ:2O2S4ZO2S4[Q2I!$[R$4MQ4[O1S4\!up&2FO1S4]Q!$c9'S4^O2S4_Q!uh4Q4TQ4[Q4\!tU'\O2S4`Q2IQ4^Q!u\7Q!uW1Q4XQ2FQ4]!sg']O2S4a!$V?'!tR&!sD&!t`-bOBS4cO<p+027O4Q4_!uj'!$7Q$rQ3GO2S4dp,5f!yk%!z<&eg01T]S4f!uu%!uj%4dO1S4gQ4M!sV11S4hO2S4i!sK$f!sh%j!v#:eQ4i!ukK4dQ4g!uk'gO2S4k!tH0Q4h!sD'hO2OBQ4f!tQ'!s>'!t_,lO<p,4FRB0O4S4mQ4j!v''G!vh'O1S4np,5lv!v&/o!$aC&!$pT'4p!uz%!sN-1S4qO2S4r!um:nQ4p!tb'pO2!sc0Q4q!sA'!sj$sO<S4tp,4Hlv2O4S4uQ4rg01W3S4v!wL&w!~p%!v5&xQ4v!um%!s<&!um,yQ4v!ty4z!sN'!t>${Q4v!{7&|!s?'!yy$}!sb%!xY1~!sI'hO2S50!sb$!#3Y<;!#3Y/51!tq/5!$^F$4v!#3N$52!sA'OO2S53!t$'!}S0<O2S54O2S55!sq05O1O2g01WXS56Q4pQ1lQ25O1S57O2S58!$iK$!wB$S59!s_&57O2!s?%g00O8S5:Q4p!s<$S5;O2!$wv%5<!s/'=!t?'!sl$>g00[OS5?g01X@S5@!sc%f1O3pB0000i242HapB0124S5AQ5>Q5?!tI';O2S5B!t$%pB1!sI$Cg01XdS5D!$m7+5E!sW%!$nF,{!s@&F!s4'zO2S5G!sq+!ty$HQ5D!#:D-5I!sn'!#<>%!sb&!sB$J!uN'BO2S5K!sp1L!sp$4addrp+03B!$lh's!$m<+!s?&O2Q!sr+!$mB'p+03D!s[&!vr'!s+%f4Q4Ug01Z5S5Mg01Z[!v{'O2Q59eS5NO1S5OQ5<!#3+&Og01[<S5PO1Q10Q5PO1g02g2S5Q!#8l$[hS5RQ11f2O2S5Sf!sE$PS5TQ11O1O4S5Ug01\FS5V!s8$g01maS5Wg01]HS5X!s;'^3S5Yg01^RS5ZQ5Zg01_2S5[g01\dS5\Q!sQ&Q5YQ!sG$Q!sB$_RS5]!tX%aGS5^!s1%`=S5_!u6$6O2S5`g01ajS5a!#7U&!$eN&!$lQ&S5bO1S5cO2S5dO3S5eg01nES5fQ!sn&!#49%2S5gO4g01bMS5hO7S5iQ2cQ5ZO1Q!tr9Q!tm$Q5`Q5fg02i8S5j!s7$gQ!t^%4DO2S5kO3O4Q5hO7O8g01bm!sr,[O2S5lg01cOf0f2Q4UQ2>g01daS5mO2Q1x!s6%eAf0f!x8$mO3dg01em!u1${f1O3O4S5ni254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!|_$8i294__x!#C~$9!y6'!#DG%5cO2f!v=$oQ1sf1Q1uf2!uQ$!z@-128!s+$9f!$Q}-fGO3i2:7__arith!tI$:i2;8__sat181!s8$;i2<!s8&77!s8$<i2=!s8'8!s8$=i2>!s8'9!s8$>i2?!sn'0!s8$?!st'@5cstr6!s5$@i2A!s5$5!s5$Ai2B!s5$4!s5$Bi2C!s5$3!s5$Ci2D!s5$2!s5$Di2E!s5$!tv%Ei2F!s5$!t=%Fi2G4cstr!s4$Gi2H4Hlv!sB%Hi2I4FRB!s_%I!s:'J4Hbd!sH%Ji2K2H!s2%Ki2L1H!s1$LQ1s!#{{%u!#3y%!w0%g01fLS5pQ11Q3I!wf'uf0Q40O2S5q!#PS%!#H:%5rf@!#VE,3!sJ$sfM!#I=%uQ5s!s_$!s\&g03df!#RC%2AFp+031p+02ofjO5!sX$!$yQR5Q27O1!s$CS5t!tt/1O2O2!#?0%4[!#H2D3!#;W0uO2S5v!#E;%!#E3$OQ4MQ5uO1S5wO2S5xO2S5y!#E-?`Q5vQ5x!#B6J!#GO%YQ5uQ5w!#?b%5w!#GD%WO4Q5y!#GD:!u+$zO2S5{!#GD-5{O1S5|Q4^O2S5}!t|95{Q5|!t='|O2!#G%&!#Ey%8O4Q5}Q!#Bz%uQ4rQ4wQ!#@k,4yQ4zQ4{Q4|Q4}Q4~Q!#?fC<!w51~!#>s/~!#:Q$2Q!#?S9=O2S60O2S6!#@F/61!s^%8Q5=Q5AQ5CQ5EQ5HQ5IQ!#;u2C!#;u:C!#;u=E!#;u7Q5OQ5<p-0!xI,11Q1JQ5Pg02dHS62g02e4S63Q11g02e]S64!wJ$GQ2GQ4nO1S65O1S66O2S67Q!sO$Q!sJ%65O2S68!s4&2HO2S69O3O3S6:g02fFS6;O2Q1OQ5PO1O3S6<!#<p&Q5Q!x@$!s+%!#<X$f4!s65SO4O4f!sO<!s<3RQ11f3O2S6=O4S6>!sy7!sJ$4O2S6?O4S6@O4O4O4Q!#=s%Q5W!#;J8!#;a?a!s+$tO2Q!#<^'21O2S6A!#;Y%!#<Q+!t,Wj!w4$AQ!#>=4!s%/5b!#3|16BO1S6CO2O3!tf$`!t[h!tR%{O2S6Dg02gnS6E!#?J&EQ1EQ2VO1S6FO1S6GO2S6H!tE&S6I!tHBg02@oS6J!tdVkQ!#@x/~O1S6KO2S6L!tL&g02ASS6M!sk7f6O6S6N!v8/!uyF!#8zT!s%9!%1b<!%3ED!s$ES6OO2S6P!xp0O8!s$%Q5lQ5npB212!#>w$!#?4$7!#Af$!#A^$i2M4__x!#]u$Mi2N4__x4!s4$Ni2O4__p!#B>$O!#3n3sQ5tf3!#4x%uf4Q6C!#BC$!#MX$!}<%Q!#fl%4D!s6%Rf7!sX%6Of4!#4}0!s+2!#Bl'!s+$M!s+$N!s+$Of0Q1|!#?@%5;O2S6S!#<p-EO2!#6:,FO1!#CT-CfDp+02Rp,3USPO!#Bf$:!s+$;!s+$<!s+$=!s+$>!s+$?!sD-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#AH$I!s2-J!ut%!#@y&!#a\&!#`d$!#`t24G!#<e:5O2S6TO2S6U!#?JD6!#;;/6VO2S6W!#=A'6UO1S6X!#?R+6!~B$YO2S6ZO2S6[!#=T86UQ6X!#=T%6XO2Q6WQ6Z!#?ZS6VQ6Y!sm'Y!#?Z%ZO4Q6[!us;6O2S6\O2S6]!#?Z-6]O1S6^!#?Z$6!#_`96]Q6^!t='!sO$`!#?]1;O4Q6_!#?]p?!wH1a!#>}/a!#?]A@O2S6bO2S6c!s^0c!#?]LF!#?]:F!#?]=H!#?]=!xF$!#>:$!#>5+RQ11f1O2S6d!#<a+!#6k?^!s+$`g03f>S6eQ!#7#+TQ1!zV$fO2!s9'pO2S6gO3O3g01``S6h!sg+!sI'!zn$iO3S6j!#;V&!#5\?!s[$!#l3$Sf0g02j]S6kQ6f!t<&lO2!#mq%Z!$MF$1128!#P-&O!#M1$!#3D~!#3D5!t|&!#5V%6lO2S6mQ1[O3!#o'%6mQ4AQ!#M}$4B!uX+f0!#o/,p,3U16Q1yQ6m!#w'%3fa!sz'fQ1p!}2&6]!#3eD7!{C1nO2S6o!#85%^!#3],nO1S6!vu$qO2S6r!}W?6`Q6oQ6q!#3UTnQ6!#e0&6p!#3U%[O4S6sQ6r!#3X:7O2S6tO2S6u!#3X/uO1S6v!#3X%w!u#:uQ6v!t@'vO2S6x!#3X1<O4S6yQ6w!#3[p@!w>1z!~{0z!#3[AAO2O2S6{!s[0{!#3XLG!#3X:G!#3X=I!#3X?!#3U2!#IM$!#3P&g03gBS6|!#DnT6gQ6hQ6D!#AV&6S6}!~u;!|n'p!$#^$6~g03gfS7!#d,&71f!#X?$!~T~!~T5O4O6Q1[f0O!tu%L!$%]+1[!#4Y$7!%SB%!{M%!z+S!y7%1!y/&S73!y,/73!#k^$!zQFA!zQ074O1S75!sp-4O1O2S76!zW>B!zW$77O1S78!sa-!s7$9O2S7:Q5D!un,;!z#'[!z5/7!sk$<!#i1/7=!{AII!{A;I!{A>K!#;sQ!#;i-!#NhU6D!#Ij/S7>!#LM'7>!#IrB!t^$sQ1{f0O2S7!#nB%f!wa$@!#HP-f0Q4M!y1,NO2O1f<O!#b9$!{hHi2P!#ch&!s\%Pi2Q5cstr!#dU$Q!s+$!#G}i1{!%Ox$p+039!y]%AeQ7Ag03hC!wr-8O1!#:}&u!#:}D8!{:1BO2S7C!#:}%v!#:}+7BO1S7DO2S7EO2S7F!#8|>6xQ7CQ7E!#:}S7BQ7D!#9c%7D!#:}%\O4Q7F!#:z:8O2S7GO2S7H!#:z-7HO1S7I!#:z$7J!t|97HQ7I!t='I!#`03=O4Q7J!#:tR75Q!~`+78Q7:Q7;Q!}S?!#wg&1;O1S7KO2S7LQ!#w\'7K!#Q&&Q!#wW$!sH%M!#wW'7N!s/'O!#vr%!#wB$7K!#wB+!#w<%7P!#w</!sk,!#w9%7Q!#310K!#31:K!#31=M!#317f2Q5NO1S7RQ7Nf7!s3&S!#uC,!#`k%Q62!#`8/2GQ66O1S7TO2S7U!sB'7!sK3!%]v%7VQ69O3S7WO3S7XO3Q!#`W0!#`T?3!s65!#`T8!sO56=O4O4S7YO4S7Z!#_y`^!uO$LQ5d!#^<%!#_|$0O2S7[!#5i'\!#^J`!#Jy022O2S7]O3S7^Q5fQ!#\j'S7_!t6`6DQ6E!#7p-`!suC!#_&\!v;-a!sVA7[Q6Eg02hUS7bQ!#NU'4pO2S7cQ14Q25O1O3S7d!#B5&!#_G+!to:7>!#y{C6EQ!t=%7cQ1<O3S7e!t,+!#]nN!#]f$Q!|G,sQ1Sf1!#xW$2!}f&Sf!xE'f!s:%|Q1{f!s7$g!#]N+5O2S7hQ1|f5Q5;!$N#'s!#]z&7iQ1|f4Q7M!~03!s+2!#]h1!#y\/!~|-OO1fQp+02Yp+02[!#]?%!#;t$:i2R!#<=&!#x=$R!s+$!#<a$!#E]@P!sV%i2S!sh'!#y6$S!s+$!#E{f2!$D?0!%e%,!#<c%!v?$!s813fa!%v>'p+02mp+02lO4S7jp!$W/&qQ1rQ7j!$T$,38O2O3g03i]S7k!#xC09p+037p+02n!sw$frf0O8!wz$|Q1{!s?$!x2,S!s6$Q1v!sR$!#5w$lQ1u!#b/-9O2!#z@$7!%;v%!%t+$7l!ye$Q1sg03k:S7n!t&&O2!z4'!%N`/f1f0O4S7o!#=3-;!$aO$!%t}&+031!t[%30O1!zj0!$$O$7pp!#y[&!yo%i2T1n!yh$Ti2U1p!s1$UO!$Z6+!uk'o!uk2o!uk&n!uk%q!uk2:!uk&!uh0q!uh'Q!uc%o!uc47oQ54!uH22!uH&1!t8%r!uK'!uB%2!|E012T!u8,!$Ku;37!$Ku'3>p+03<p+03=O3!u0$!$Ku%!%`V$!uv'31!uv+7r!ub2=!xO+s!ue0r!ue1!ty%!ue3!x;-?O2S7t!ut25!ut&!#Li%u!ut15!ut>!wt-33!sl&2!sl%v!u82>!wt7v!u523!u576b!t~26!t8&5!t8%w!t~16!t~;!wr=;!wr,Bp+03@p+03A!wr%>!wr&!%dY$1sQ7u!uP2@!uP7w!uP26!w_BCO2S7x!u_29!u_&8!|w/!u\%9!u\<!#H2$77!#JUDC!#JU0yO2S7z!t3&9!#JU,yO1S7{O2S7|O2S7!$%a977Q79!#HW&9O2Q7zQ7|!#J]TyQ7{!sm'{!#J]%gO4Q7}!#J]/7xO2S7~!#JN/~O1S80!#JN$81!tu:~Q80!t-&80O2S8!#JQ2HO4Q81!#^Gp!$ha-2S8!#Wc/8!#Wc$!#Vn<MO2O2S84!s[0!}c$!#K]6!#KQ'!#wm$UO1S85O1S86O1S87O2S88!#Ka+8!$D?'!#Ka%!sH%9!#Ka'8:!s/';!#Ka/87!#Ka38<!#Ka/89O2S8=!#Kd/8>!#W{<V!#Kp:V!#Kp=X!#W{;8:Q!#Kb+!#X%p!#HG'6gO3S8?Q5f!#}+r5Q6B!#|LD!s$3S8@O2!$&E3!uA?!u3%!#FP+4Q86O1O3S8!$+j&!#ZII4>Q8@O!#F5+1pO2S8BQ!ya,!#ZO&!#E'&3SPH!#ZG/!#DX$!#c7FP!sV-!#DLk!u<$@!u#$!#6C&~!#6CDD!~81CO2S8D!u~%80!#6C+8CO1S8EO2S8FO2S8G!#4L>82Q8DQ8F!#6;S8CQ8E!#53&E!#6;%hO4Q8!#}=;D!#3c$!#Yo/8HO1S8!#Yo%8!#Yo98HQ8!#Yo&8IO2S8K!#6G1IO4Q8J!#6GpM!w51L!#5j/L!#6GAN!ub%M!s[0M!#6G988Q8;Q8<Q!#4b>W!#4b:W!#4b=Y!#4bC!$-I3!s%2!#Y[92GQ7TO1S8NO1S8OO2S8P!sJ&!#Yl+8!s\04nO2S8Q!#Yg$8RO3S8SO3S8T!#YlI!s+-6?f9!#|P%5O2S8UO4f9!#YU&O4f2!s2-!sl=!sg%9O2S8V!se0!t&'6O2S8W!t&23!#[R7!sY'7O2S8X!sY%!sG88O2S8Y!$<9$O4!#8jf!#[5$XO2S8Z!$9U+2WO1S8[O2S8\O3S8]Q5f!$;f,!$9|'9O1S8!}3$_O3S8!$;@g!$6B%!t2+!$ST$8a!t&g8`Q5fQ!srL!$<8C!w%BgQ6EQ6g!#[p&8b!u3a?!wL,8]!#=_&wO2S8c!$Uk'S8d!#^3|!w[&!{[$!#\<&S8fQ!$>,9;O6S8g!$>,K^!s+-`Q5gO3S8h!#@>,!xw&i!#c/$!x3+!#]c&!#]iR!$<I&V4__x5!s4$Vi2W4__x6!s4$Wi2X4__x!sb%Xi2Y4__x!sj%Yi2Z4__x!sr%Z!s+$O!#5dBsQ1Sf4!#3{$jQ1uf7f8!#N,$sQ6Of3O2S8k!sM$uf9f:O2f4!#Fs&!#3o$l!#^z$!#7o'S!s3+uQ1S!sZ%!y$$!#RQ'4D!s`%mf?!sZ'Q1S!tG%!vs,f9!#_U?!#_gC!s+$!$>Q$V!s+$W!s+$X!s+$Y!s+$Z!s+$Of0Q6SQ40!#QN-Z!#]a/[O!#ZU&NO1p+03O!#`k,!#tC+]O2S8np,1PfIfWfYp!$|X&ip+02k!#`z%!#BF$!#C<~!#C<O!wC$!$gh$!u>'F!xo%!wP'!$Y8+lP!#_s,!#Ub%p,5Hnobs!#Ug'!&:H+3Gp+03E!sy%3p+03C!#Ug$3Dp+02dQ!%;q$cO1Q1xQ2RQ2SQ2!wE$7!&Jq/p+0!s]%!s{$4!&Jz'Q!&Ju-p!$Rh%2YO2S8oQ2[O2Q!&JA$S8p!&H|&]p!$:t&S8q!&JE-!t}$O2S8rO2p+03!t}$!s0$!sA$0p+02op!#bU'!sa&8oO2S8sQ2^Q!%'~$l!#dG3!$ru$8t!xq$Q!&JH&Q2a!tX-up+02j!y@+h!yO+fp+02eOOp+02bQ2bp+02aQ2dp+03BQ!&JE,S8v!vb%g03mmS8w!&K3'oCS8xO2S8y!vr@8pQ!v/,SQ8r!xn,O2S8z!v2G!v#18tQ8zQ2`Q!uUC!uS$!uP$g040^S8{!uU$OS!wP$!%-|$Fg042<S8|!#HJ+p!yY$8v!sJ+CO6Q2R!ya38!um47!ur,!ya=F!ya+}!ya/!y^0!$4z$!y[2HO2!yX%4!vQA!yX'}O2!vT,m!yU4!y8$p!vo$!yR2G!s@'kp!v};!yO%c!yO&b!yO&C!yO,f0!$>V$!vO/9!vO48!vT,!vO=G!vO+~!}2090!vR0!#zD$91!vU3IO2S9!vX&5!v]A!vX'~O2S93!v[,n!v[4!vA$S94!vy%!v^2!tX&5!v{$!vf<!va%d!va&c!va&D!va,!}&$43QS96Q1!z<'8wQ!|~69!vk,!vf=H!vf'97!z7<I!z7/S!vc,J!#7]-O2S9!t;$6!vrA!sn&97!zG/o!vj4!vM$Q98!ve3I!zE'm!vg@!~D$dQ!~:%EOSO2f0O3i2[2mspB012[g044`!#<F'!vU,!w8$2cQ92!vb2!uR$Q90Q91p!yLF!yA1!y'-!xqCp+03DORf1!$<O$012L!u$%Q2RQ1D!xa@!tx4!w|,9!wr29!u;WQ99!u9J!ve'!wH%DOSf1O3Q!&`q%p+03Gg046;S9:!sX$!#=2%f!z$%xQ2Rf2O2f1O5!#36%!uf9:p!wj+!{I=I!{I+;!{I<J!{I:K!{I3<p!#7y0!v_7!{I';!{I-!{_'!tf1O2Q9<!{I3J!{I'!#;-$!w1;!#:l$!w#&FOSS9=Q2R!w%/IQ!v|%i!v|&h!v|-0O2S9>f3O5!#pz<F!#B9+M!v'$p+03L!#B9$IQ36f4O:i2\3HA1pB112\i2]3ms!$`2$]!tX/H!tX&h!tX&g!tX,Q9=O2f2O5g047KS9?!u5,!u22!{`@;p!x}+!xx=J!xx+@!xx<K!xx:L!xx3Ap!}#1p!x}6!xx'@!xx/1!xx4!z<%9A!xx3K!xx'o!x}@!#<l$!xx&GOSO2S9Bf3f0!&<O$!y$/!vq%9B!xg$2K!v{-2Lf3!uQ%!sZ2J!t6$!wC@!{{$!wH%!wC=K!wC+C!wC<L!wC:M!wC3Dp!#7C5p!wH1!wC'C!wC/2!wC4!x_%9D!wC3L!wC&!#EO3!wH1!#5H$!wC&HOSO2f4!vz/i!vz%!#rb$!|y<G!|y,N!tK$!ul%!y\$JQ36f5!%`[$!w],!t'$l!w]@>p+03=p!$y_$!w];M!w]+E!w]<N!w]:O!w]3Fp!}A1p!wg6!w]'E!w]/4!w]4!#fj$9F!w]3N!w]'!#Fe7!wg+!#5~$!w]&J!w]$6!w]/l!w]%7!t4$5pg048bS9G!wW$Q34O2S9Hg04:!'6%$Q1!&Wj%O1Q34g04;DS9IQ!sV&O1!sC%!&h%+p,4gops!vK0Q!vK06S9J!s|/!s1'Q9Hf0g04<WS9K!t/Dg04=hS9L!#YU$O2S9M!tn%>GS9N!seDp+03SQ2MQ1^p+03RO1Q2N!s0+O!s0+P!s0&O4!#v4&!$s>&6GO1S9O!#u''9PO8Q9MQ!ta'!uE$Q!u@FQ33Q34Q2>!sP'Q33O2S9Qg04?YS9R!tr&TO1g04@6S9SO2!t#H9MQ33g04ALS9T!sUDf0Q1{g04B_O8S9UQ9Mg04D4S9V!u9Gg04EDS9W!sH3g00MHS9Xg01;YS9Y!sh4+03Tf!~L$V!u_&UO1f1Q2>Q11g04FYS9ZQ!u|+UO1g00L4S9[O2Q9Rg04G7S9\!sB&Q1{O!#YJ,Q!s?+!&|z0Q1{!s%$`!s]+a!s0&O=O5O7!#~p$O9Q!usIQ!uN9Sf!}`$U!x/,f0!uN%Q!uI/TO1Q!uD&!t~&T!u?;T!u?@T!u?+T!u?$7!sR-100!tw$!zNPQ!w#%HL!sQ3f0O4!u&&!zFKQ!zAG1!zA%I_!|Z&!z9KK4!sE3!}>,11f0!{B$i2^1ri2_1on200112^00021012_10123f1!xi&12^!xiLf0!w,00!w,Rg04LJ!}QFO6!s}$!taG4g019dS9]!tl%2O7i2`2g!$n0$`O9i2a2g!%=3$aO9i2b2g!#F6$bS9!un$!u2F5Z!u2%M^S9_!xoF]!s@%f2!#8N$`Q5Z!t6MQ!t1O!{d%2O6!t1$!vNHQ2cQ33O1!~U'S9aO9!~`'i2c3rfdi2d3fd'!yO&c!yO$112d1112!vx%c!vYO!uITP!uI$9!ww$e2ppi2f1qn10112e!t['f!$4R%eS9bO5Q9H!#BS<KQ34f0p+03NQ36f9O:i2g1m!se$g!$tb%!$2D2!':>1E!s+'X!$1`<!sm$!$uK%8!$uK'!$&m&{O2p,6cpc!%c}&p,6Hcpc_m!%ei&!sE1!si$!tk&8{Q11!#DC-P!#M~$30!#@t%oO1O2S9c!#DU?Bp+03Ap!$qz$!#DU:Q!#DU'd!#_V0e!#DX/R!t?%f!#D[5S!#A6-S9gO2S9hp+03?p!#F&0p!#O579dO2S9i!#Da+8!#Da3Q!t$%jQ9h!#Dd2!tf&kp!#]7B!$Nf&!y,%OSO2f:O!#uq$3f6!wQ1f0O6!wD/O!#RD%o!wD&nO!#RD+!wA9!w<%p!%&r$!wA;P!wA+l!#Hp;Q!#Hp9R!#Hp2mp!w3@p!#YA,9l!#Hp-7!w54P!#Hp$!#cp3Q!#Hp&!#\L@!#M^%!{b1+03M!w;$9O5g04No!#r`%!#r[6!#37&!'2u4!tq%!&~,8!$C$$!#IE-Q!#I@F9gO6!#H~;!#>>K4Q!#HdIU!#Hd+T!#Hd'T!#Hd'T!#Hd'TO1O4Q!#HEfQ!#Bj+VO1Q!#H-PQ9U!#@9LQ!#GG4Q9X!#Dm9V!#G=$X!ti&W!#G=+!#Dm/W!#Dm3W!#Dm:W!#Dm?W!#Dm'W!#G-pU!#G-$W!w&,!#G-7V!u?4V!u?;V!u?@V!u?+V!#G-7!#@uPQ!#@=~!ts%!#=r&!w5'!#?M~!#?M?R!tY+!#?B:p+03OQ3!#8^1!%z`3Q2HQ2AQ9gO1S9n!%u%+!$@|6!&4&,S9oQ1OQ1}O1S9pg02o_S9q!u0'4addrQ9oO3!#4>710!'a0$9rf0!t85f0!#8m/U!#8m/4!th9S!th/sO3!sL9R!sL/t!vW%!#Jy'U!vW&^!#7U%2StQ1@!'f8?xQ1=f7!#:q5_!#?-0u!&a1%!$QR$!s+Di2h2a!t[%h!sP<!ts39p!sQ;!wI-!uL0c!wt'!v@$!&7&%!sQ+f4!#J'+0O2S9vO3S9w!sN'=f!#gI0!'T-$S9xO3S9y!$dv+!sD1z!s?'S!s?-!vX0X!vX1{O2Q5;O2Q2fg04PNS9|Q1Rf2!se/9{!&`x$1cQ!'k_$!tq&1Q!%&i%?f0O2O1S9}!t90Y!t91~O3g04Q^S:0Q1Rf3!t1'1O!$hU$:1O2i2i2b!#wC$iO2Q3=Q1}Q1}Q!'^\21O1Q9~O2Q3>!#R7&O3S:!$8S%3?!s;/!t7/O2S:4O2i2j2iv!t5$jQ!|d3!{@8V!{@-:5O3!&FL&!s$%!sp$UO2i2k3a0'!s5$ki2l2m!s2%l!yE+12^!#HMB9eQ9fQ!#G=H!#G20!#Ft'!#FbLp+03Np,1c!$rS$!#J]$cf:p,7HmallocQ9oQ9g!$P]:PO2O2S:6!$S?/9oO2S:7O2S:!'a`%4MQ:6O1S:!$bF,:7O1S::O2S:;O2S:<!$Q-8:6Q:!$bF&:9O2Q:8Q:;!$S1S:7Q::!sm':!$S1%uO4S:=Q:<!uU;QO2S:>O2S:?!$S7-:?O1S:@!$S7$:A!u/:?Q:@!t@'@O2S:B!$S71VO4S:CQ:A!$S:pZ!zj/DO2S:EO1S:F!$Rc+:!$80$:G!$SC=[O2S:HO2S:IO1S:J!sd-I!sd%K!$SLZ!'j:&S:LQ!$SO2dO1!$SO;fO!$SO6S:M!$a6d!%9d,!$KiW`!$Ki0:N!%#aB!%&`F!$I:&8iO3S:O!t'+P!sdA:OQ5fQ5d!%$6/!$`cD7?Q1|!$`X&:Q!#9Y'Q1Sf!#7o-:RO2S:SQ1sQ:RQ5cO!%#K4!%<W$!#8W'jO2f`p+036O3S:T!tG$!$D{~!$D{Kg04S1S:UQ!&5;%HO!$YN&2GQ8OO1S:VO1S:WO1S:X!~]%!#HM&!#[[%FO1S:YO1S:ZO2S:!%\H9!&:#3bQ:XQ:Z!~}'ZO2O<Q!#49$!~pX:FQ!~++:JQ!}RP:LQ!|Q3!%L#@!$SfAi!$j>+!uO$!$U{%!%Kf::[!%KG/!y%~!y%GO4Q2BQ:7Q:XO2eO4Q1Ap,9NB_MALLOC!#@o/T!#@o-p+03P!$8o$m2mo!|f$mQ1AQ10g04S\O1g04TRQ1K!#D^2O2O1S:\Q1Ag04Uhg04W:!#c1':\Q!#y[RW!te3SO7f3f2f1f0O8p,;KEEP!uF'9{!u@$f4!sH+7i2n2Hp!u7$ni2o3mo!#@T$!uJ%^i2p2tr!s2$!sK%mg04XMp+03NQ8yQ9eQ1og027ES:]Q1qQ!%0O'8yO2S:^g04YgS:_!${D%|!sD&9eO2S:`Q4;O2S:aQ24g00QmS:bQ!%P&':`Q1wO!%P#$O!%ky$;Q:`!#?k$cO2!|^&1!'qa1!#e~1!%o+08^!#f5<O1O1S:dO!%2g&8xQ:^O3S:edQ:e!%]5%8!tl%q!#Mq$:!'1a&3g04[>Q:^!%RC+g04\\S:fQ:aQ:c!#h+&[!s+$|!%3l-!#a96R!#a9%!#a6-O2!&P++g04]6!sV-QO1!#3X~!#3XQ!#='W`!%OiMS:g!vf&!%Ol%:hQ!%Ob0S:if0!v?-h!#bJ$4!$tC~!$tCS!wx~!wxP!$_k0!$n?17Q8S!$mG<!%G2g7[Q6g!$c%%!$z9&S:j!#C+B!%GID!%F[D!%Cs:a!$ew:5O6S:k!$ewJ7^Q6E!uK,!$eHY!$dT1!%<?$!#CB%l!$zs$!s;'5cO2S:m!%zy'Sf2!%DT$:n!s:$2fQ7hf6O!$dR$Sf4!sD&o!$}c0!s+5!$cE6!$by$!%D78hO1fTfjp+032!$b8%!&>G$!#>8~!#>8L3Q1|Q:`!%/?%!#9:$85O1S:pO1S:qO2S:r!$~k':?!#RR0tO2S:sO2S:t!w-%:@!#RJ,sO1S:uO2S:vO2S:w!#PA>:BQ:tQ:v!#RBTsQ:u!#E%&u!#RB%vO4Q:w!#R?:R!#<%$x!#R</xO1S:y!#R<%z!ty:xQ:y!t:'yO2S:{!#R<1WO4Q:z!#R9p[!#R9-|O2S:}O!$}s,:}!#PL$!#R3;\O2S:~O2S;0!s^/;!+4K$!#6,A6Q4pQ:qO2!%5e+!s4$!#M<$:r!%5Z';!+Ko%!%5W/:q!%5W2!%5T/!se,!|U$4!#SD<g!#SD&;!%#m4g!#SD=i!#SD8;3Q5OQ;1Q7SQ8:f:!%ZE$;4!&<8:!#8U+7UQ6:O3S;5!#8X1S;6!$~|>!&:;'6@!$~e:!sI,>!$}8d!%T314Q:pO1!$x8'!$|Se!%W''!#VB`!#;>&5dO3S;7Q5fQ5!#VP';8!twa!#VP$!&9$&6KO1S;9O2S;:!t0+;!${8}!u>,<Q6NO7S;=!$zmI`!#XY,gQ6iO3S;>!$zR3!$zNR!#<261Q1|f0!}@$Q!$y7%Sf4!#<,$;?!#<,$|Q1{f6O2S;@!#;~%8O2S;A!$yH%Sf6!&&7$!$xVD!&7u@6!#Ip-lO1!&s&,!#JFBl!#JF8Jfhfnp+038!#<i%!#<c$:i2q!%Y5&!vX%q!s+$!#<{^qi2r!sz'!wN%!&SU$!#=;ei2s3Hs!#V-$sQ4;fVO6O3O4O5g04^Qp,2!+'J~!+'J&9!#jH$p+03Op!$Su%2lp,3HTPOFQ4UQ1=Q9hO2g02o>!#o&%!+Pq&p-0f0Q:hQ2fQ1jQ1Rp+03Rf2f1O4g04_l!#:L'T!s;%!yc'i2t1xi2u1B!#{\%t00012012u12Ti2v3pat!{?$vO2!#Pk0!&V}'f0!&uy5!#PP&!#KC~!#KC]!#9r07X!%9_M!#9>%5!s648UO4S;BO4S;C!#9y76?f3!s=,O!%83gkQ8a!%lM-1FO2S;D!#93I!#7F[;<!#L#:7O6S;E!#:Vb`!%5f+5gQ;D!#<I5!sfK;>!vA$!#M1`!#8'$V!#819!#MC%Q4Df2O2!#7|,5O2S;F!%1g+3O2!&Hj%f3Q1uf4f!%Z3%sf4!%2H%5!&<N$;Gf6!#8BA!%1`B!#8B3hO1!'%0,Q4E!$,15!&I=-cp+034!#8%$p,5LOSTK!#81&!s+$!#X#~!#X#F!#7R$!#4E+4Af!s;'S;Hp+02Tg04aCp!$EQ0p!';[$g04b]!sA6!+AX%JQ:]!'b@'3N!#5D$4;O!'5r'!%_h/PO2S;I!&dY-S;J!xg'3!#b_$;K!sa'SQ4;!%8,$4!y9$!&3q,!s?'1{O3S;MO2S;NO2S;O!#6~1!th+!&LT$f0O!&P`$!u2$F!v9':]Q;JQ;OQ!&g7'5rf`Q;Ifm!sD&KQ;N!v`-=!#7W~!#7W`!#JH08QQ7W!%J@H6=!#J0A!sM&@f4!#7E-!#7GD!%DsD!#Ei-!#5^d!#81%7O2S;P!#K4h!#9='!%~d&;P!#6hPe!s[$>!#6]f!#Gb5Q1{!#\>&!#6@$2O2f5!#60$2Q1uf3f4!#6@%!#7#$!%z[$!sH%Q;?Q;G!#6BY!#6<H!#CK+!#6%4p,7Hstk_rt!&XP/!%\Q~!%\QJ3Q1[O2e!#3+-LQ;M!~f-?!#lV~!#lVT!&Rf5U!#Au_!%N0%!#PR+Q!{VJ!&/|$j!#gp'!si+!{[I!uD'sQ4>!&`V$!%I/&!&S_%;RQ1p!%py$!zd5f0Q45!%cC/!&$o$!#<}~!#<}S;H!%Wl+!#JO/f0g04d8S;S!$4{-!#JH'!sS%!sC'!+Ib&;T!vN&1[f!s6$U!#Jw~!#JwU!z^y!#8H%!z^,V!z^I6j!zS_f0!zR';R!z@<;T!z@'5CEIL0!zB~!zBU!yr-PO2g04eM!yf-!s=$fiO4O6!#Dk,3FQ3GQ3FQ!'BC,f0O2Q2HO2Q4fO2i2w1l!vJ$wQ!$1Q%DQ4d!&wX$;WQ!'BQ-g!&r9$;XQ4!'=g&!#ie8;WQ;X!'B4QkQ2HQ1!%z;&1{!'Aw3l!$1j~!$1jQ!#M>5!&z^:!#C405!#C4,5!#S~98U!sM/O4!%f\@!#Tc;6?O4S;Y!t7%!#TIi!&PE%!#C3$WO2S;Z!#C1m`Q;Z!#9q1!#fElEQ6KO1O2S;!#hNJ!#Uw98fQ!#U\0!uPH6D!#<C3!#T]w7i!#ea%1f5!&-U%;FQ;A!s<&4!|h$f5!#T,eQ4h!#Dr23usp!}g,gf>fD!#Dl,!#Sg~!#SgRO4!&>M-PO2fq!#Su'2A!$7w'1S;\Q!#96%!,+q&!#=s1p,4CRB0Q1sp,5cr!'M['2@O2p,4Hcr2Q1sQ6kQ4pQ;\O2!sM0O2S;]!#{j&x!#{j0sO2S;^O2S;_!#7&$:y!#{j+;^O1S;`O2S;aO2S;b!#yo>:{Q;_Q;a!#{jS;^Q;`!#79%;`!#{j%wO4Q;b!#{j:SO2O2S;c!#{j-;cO1S;d!#{j$;e!#9'9cQ;d!t:'dO2S;f!#{j1XO4Q;e!#{jp\!#{j,;gO2S;h!#{2/h!#{jA]!ue%iO1S;j!s^-i!xJ%k!$NtZ!$N<&Q!#zS2f!#zS=hO!%{B_!#W,1P!%zj/8NO2S;l!&Uu,9O3O3!%zhT!#:@&8Q8XO4S;mf8!s@5Y!#;=&!s_-8Uf8!#;N,!s2-!#;\;8Q6=!sQ%!s=2!sx&W!#Xf-S;n!%zAe!&y|$7cQ5`!#i4-6FO2S;o!#:uf;o!#<s,!$B<$!'DV$2S;p!#;~r85O2S;q!#H{'r!#>#`!#i-$p!v;,!#>#J!#l>D!vRAqQ5fQ8!#@<&S;s!#><Y!$:6<:O6S;t!u@-;VO!%x4_!#>$,W!s+$X!s+$Y!#>:;!s%,!#9f%f0!&Ep'f3!#\%$|Q1{f7O2S;uQ1s!%wv$3!%w[/!~+$sf:!s/$2fQ8mf>!s9%7f8O!%vq~B!#]36jO1p,1Pp+03^Q2@!#N_'!#<Y-!#=/+iO2Q;\fGfHf\p!%K&%!$eq$;!#?k%!#>{$!#?k~!#?kK!s+$K!s+$LQ9ng04feS;vQ9g!$Ji~!$Ji~!$Ji&!$`nC!$`AD!$_^I!&C_H!,MW6!#Ce$w!$Y%'!$`HFS;xQ!$`K$!$`A$!$`#'!sn$!$`#5S;yQ!$_j~!$_jRO2O6p,4LVB0!#U+&]!'k=$;zg04hKS;{!#F6$lv2Q4oQ:U!sN&:yQ4M!'nX,;|O2S;}Q;{!#Uw':y!$c?,;~!sA%4S!#4C+11f!$<|$t!s4%!%M@$iaQ1sf1!$u,$i2x1y!sJ$x!sP%S<0Q;}Q;~Q4V!#5A6S!s|0!s19!tQ'4U!t@%j?!tK+jb!#MC$0O2!$+j$012!,[E$TS<1Q:y!#Gf&|!uR'g04kFS<2!#Gj0!#Gd$!tM9B!#FT%4M!$y0$!uO'3!$c05O<OBQ;{Q;!#XX&;{O2O<Q4HQ4o!~`$tf0O4S<4!s3$HQ2BQ;c!&G0D!+3k,S<5O2S<6O2S<!'G5%;d!#Jx+<6O1S<8O2S<9O2S<:!#H}>;fQ<7Q<9!#JxS<6Q<8!uY&<8!#Jx%xO4Q<:!#Jx:TO2O2S<;!#Jx-<;O1S<<!#Jx$<=!ty9<;Q<<!t:'<O2S<>!#Jx1YO4Q<=!#Jxp]!w8/?O2S<@!#Jx-<@O1O2Q;jQ;k!&zk&!#7NK;2Q!$Dx$!#IN@!$DH@!s+$6=f6!#G{,6!s='?f6Q8W!#\kI6!#Hp+!ss-S<A!sx%!#\ki7c!#Fv,EQ:YO1S<BO2S<C!#\sg!#hf$!&DP,15!t3&DO2S<EQ8i!#z8n<EQ<C!#G+s!#]K<!#F598O6S<FO7S<G!#]iH!#<g%!#]^2!#F^e!#FR:sQ4p!#Ew$sf1!#]\%!%GH+!#9s$f5f6O2S<Hf3O2S<I!#FK%8O2S<!$-+'Df6O2f:O2S<K!s]'!#:Q,<Lf6!$Dz_!#FS-!#FG3kO!+&8$]!#^f%;!~e$!#5<3!+em$1fCfEfIp+037!#F7%!#>l$!#?+~!#?+Ki2y2H!'KD$yO!&xU$!#FE%f!%6^5Dg04k!&vd'!%I}Z!s~/!%i{$AQ!$q>-VO!${}-<MO!'-3'Q<5Q9p!%3@3<5!%<~9!%<v;9{O4Q:5!%<>:!+H/,!%<;:!%9sK!%9Q$!%91$!%8vE[!us1N!%8v+Q!%8q5<N!%8q:!%8b1\!s}1OO3Q:!#@N&!%8@C<OO2Q:2O2Q:!#B7&!%7eIY!#<$-!s'$Q!%7h8!s-$k!s+$!%7[?!$N}<T!%TX&<R!%TX;UO!%TX+<R!%Sh-;!%Sh3T!sR/MO2!%Sp2!sr$p!%vg+!,GO$3Rp+03Q!$:M$!$xf$Y!wd$!-++&!s0-!%~%+f0Q1AQ5?!%@f%2R!,M@$oFS<S!+F+$!|z0g020_S<T!$NtA!$Nl;f1O9S<U!}c'!|I/!w5LW!w5+V!w5<X!va/V!w5/>!w54W!sR-9~!w55X!w5'!%<z%!w5&U!wq$!$@F$!~x6!zS8W!zS/W!#3AR!}%$!{2%X!t-9!+RX,S<Y!#3G~!#3G6^!~H1Z!#3GAZ!#3G=9u!#3,O9u!#3,E;gO3S<[!~dQf5f4f0ORg024oS<\!{+&Q4;!$:6'Tg026GS<]f0O1O6O2i2z3ms!%&`$zf2!+V[$!+__/f0O2S<^!#sE-U!+j|&1sQ1u!#\}-UO2Q2AQ9!'X#$!,y:&!sh$_!$=R%!'4a$H!s@-`!$Gd-!t&,!+Yd-!sO%a!+Ys,!sO,!#MQ2!sR%bO2S<cQ!,z13!s`%S<dO!,wh'!}H$!+Za2<dQ<bQ:5!{R04!#;m8~O4Q!|1$:5!{-5!+yd0i2{3Σ!w6%{!&'r$f?O1Q2Lf!,|f$!%ly;RQ34!%`b/5!%`btZ!%`b+Y!%`b'Y!%`b'Y!%`b'YO!%`bu[!%`b~!%`bQ[!%`b$]!ti&\!%`b9\!%^I3\O!%^I9\!%^I?!s]$a!s0&!%`bnZ!%`b$\!w&,!%`b7[!u?4[!u?;[!u?@[!u?+[!%`b~!%`bj[!%_/'S<e!w8'!%`e~!%`e?W!%`e=f4Q36f3O!'/$%f0!#AZKQ!#AU7Q!#@iaY!#@i'f!#@i;Z!#@i-f!#@i-@!#@i3Y!sR/N!#@i4Z!#@i&!%Vo%!#@i%Wp+03V!#@i'<Q!#@6P1SQ8n!#Sd,4Q:|O3Q:D!#?w~!#?w6`!#?w0g!#?wAg!#L@Ia!s}1h!#L@Ph!#L@Z^!#Cc-i!%]#:!#@W;7f6f0ORQ!#@R7VQ!#@M+!#@F%4!#@F-!#@:0W!#@:;W!#@:$!vL/Z!vL/!zN$!#@E0!#@90W!#@90!#@,0W!#@,,!#?n9WO2S<j!#?nBjQ<bQ<Y!{206Q<XQ!#G[6!,:94!~v'1!~vM!#MH\2O9!#3Z_Z!#3Z'k!#3Z;[!#3--k!#3Z-A!#3Z3!#4-/O!#3Z4[!#3Z&!%cP%!#3Z%X!wd$!#ME;:D!#L|SZO4Q;gO3Q:|!#3_~!#3_&!}o$!#3E>h!#3EIb!#3E0l!#3EPl!#3EZ_!'5n,!#3BR8f7!#3B/2!#3B-W!#3B45!#Lb61O2!#3K-X!#3K;X!#3K$<N!#L_/!&Vc'!#L\0!s|$H!s|6!#LY/!sL$J!sL5!#LV3!wY$mO2!#3c7XO2S<n!#3cBnQ<mQ<P!{%07!{%9OO4!{`%<P!#3~@!#LD%C!#LD$6!#LD@V!#LD29!#LDt^!#LD+]!#LD']!#LD']!#LD']!#LDv_!#LD~!#LDQ_!#LD$a!ti&`!#LD9`!#J'3`!#J':`!#J'?`!#J''`!#LDp^!#LD$`!w&,!#LD7_!u?4_!u?;_!u?@_!u?+_!#LD~!#LDj_!#LD,o!#LDI<e!#K:58Q36f7!#K:,!#?5&3!#?5~!#?5&4!#?5a\!#?5'p!#?5;]!#>a-p!#?5-C!#?53\!sR/Z!#?54]!#?5&!&A'%!#?5%Zp+03Y!#Ki+[!#>{QgO4Q<iO3S<qQ<?!#K_~!#K_6c!#>A0r!#?@Ar!#?@Id!s}1s!#?@Ps!#?@Za!#K_-t!#?CS:f9!#?C/4!#?C-Y!#?C47!#?C64!#?C0[!#?C;[!#?C%Z!#?C/4!#?C84!#?C0[!#?C84!#?C0[!#?C;4O2S<u!#?C$:I!#?+?:HQ<uQ;g!{20:!#dY8uO4Q<?O3Q;g!#?+B!vU35!vU1\!vU<\!vU%9u!vU05!vU95!vU1\!vU95!vU1\!vU<5O2S<!,YE%;0!vUA~Q<vQ<?!vU0;Q!~C:!,Tr-KQ2LfG!#B>$:!#B>@Z!#B>2=!#B>tb!#B>+a!#B>'a!#B>'a!#B>'a!#B>vc!#B>~!#B>Qc!#B>$e!ti&d!#B>9d!#?}3d!#?}:d!#?}?d!#?}'d!#B>pb!#B>$d!w&,!#B>7c!u?4c!u?;c!u?@c!u?+c!#B>~!#B>jc!#B>,w!#B>Jo!#B>5<Q36f;!#fR-!#5I/7!#5I0^!#5I;_!#8x%l!#5I/8!#5I88!#5I0_!#5I88!#5I0_!#5I;8O2S<!,d=%!#Q=3_O2S<yO!#Q=AyQ<x!#=F8`!#=F-z!#6%/>!#Ad8rO4Q<tO3Q<z!#6D@!ve6`!ve&r!ve09!ve99!ve1`!ve99!ve1`!ve<9O2S<{!ve:`O2S<|O2S<}!vhA|Q<{Q<t!vG0?!vG9sO!&L|9b!#Yt-Q<t!ve=!#:%%K!#:%$>!#:%@^!#:%2A!#:%tf!#:%+e!#:%'e!#:%'e!#:%'e!#:%vg!#:%~!#:%Qg!#:%$i!ti&h!#:%9h!#7h3h!#7h:h!#7h?h!#7h'h!#:%pf!#:%$h!w&,!#:%7g!u?4g!u?;g!u?@g!u?+g!#:%~!#:%jg!#:%,~!#:%Jw!#:%5@Q36f?!#:%-!#5t2bO!#p?3e!#p?3!#63&;!#638<!#630c!#638<!#630c!#63;<O2S=0!#639cO2S=1!#9rA=1Q=0!#5^8d!#9r,=2!#6Q/B!#yC:!v8+g!v80!#6h9e!t0/3O3Q=2!#6k>!vk3=!vk1d!vk9=!vk1d!vk<=O2S=4!vk:dO2S=5!vkC5Q=4Q=3!vJ0C!vJDh!vJGf!#:4/=3!vG;!#:2%O!#:2$B!#:2@b!#:22E!#:2tj!#:2+i!#:2'i!#:2'i!#:2'i!#:2vk!#:2~!#:2Qk!#:2$m!ti&l!#:29l!#7q3l!#7q:l!#7q?l!#7q'l!#:2pj!#:2$l!w&,!#:27k!u?4k!u?;k!u?@k!u?+k!#:2~!#:2jk!#:2+=6!#:2J~!#:25DQ36fC!#M50!#5V,?!#5V0f!#5V8@!#5V0g!#5V;@O2S=7!#5V9gO2S=8!#5VB8Q=7!#4m8!-{J,S=9!#5w/F!#5wCk!#5wF!-{c-=:O3Q=9!#5z<!vC3A!vC1h!vC<AO2S=;!vC:hO2S=<!vCC<Q=;Q=:!uz0G!uzDl!uzGj!#8s0:!uw9!#8q%S!#8q$F!#8q@f!#8q2I!#8qtn!#8q+m!#8q'm!#8q'm!#8q'm!#8qvo!#8q~!#8qQof3p+041!ti%40!#8q840!#6X2!s8$!#6X640!#6X>!s]%a!s0&!#8qnnf2!s|$!w&,!#8q7o!#8q3o!#8q:o!#8q?o!#8q'o!#8q~!#8qjo!#8q,=!#8qI=6!#8q5HQ36fG!#8q1!#5-+C!#5-0j!#5-;DO2S=>!#5-9kO2S=?!#5-B?Q=>!#4E8!/%#-=@!#5O/J!#5OCo!#5OF!-}&-=AO3Q=@!#5R:!us6EO2S=B!us:lO2S=C!usCCQ=BQ=A!uR0K!uRC40!uRGn!#7{0A!uO7!#7y%W!#7y$J!#7y@j!#7y2M!#7ys42!#7y'41!#7y&!s0%O!s0+P!s0&!#7ys43!#7y~!#7yP43!#7y$5!ti&4!#7y94!#7y34!#7y:4!#7y?4!#7y'4!#7yo42!#7y$4!w&,!#7y6!wB%!u?03!u?;3!u?@3!u?+3!#7y~!#7yi43!':=R==!#7v5LQ36fK!$38-!#4[2G!#F@$!#4X5!+r&$!#4U>!sS-oO2!sy+HO!-c984!/-x-=D!#53/N!#53C3!#53E41!#530D!#53=Z!#53$MO1O2g04mFS=E!u6%J!$6L~!$6L&K!$6L`!{5$2YO2S=F!$6L:!}h$!s8'=FO!$6L,Z!$6L2!{{$2!t=,!w=+5!w=0!$6c2!t1%p!$Nd,1c!wN$!x]$!$u9O4!,r&-!$O8Q!u#/7!y>G!/$B-=G!%&194!/,--=H!yb5!$89~04:!u?/S=I!$89@=I!$89H4;!s}1J!$89O=J!$89Y4!/#\-=K!$89SQfP!$89/K!$89,40!$894NfFO6Q1c!}u$!}x$!}~zL!}~b4!}~+L!}~<5!}~/L!}~/[!}~44!}~:6!}~A5!}~'Y!~'%!}~&2!~'%!}~;=H!}`_!+R-/S=M!}c;!,eW,S=NO3Q=G!}B~!}B+!{R$!}$?J!}$J<!u^1!%46P=!%46Z4!/,Y-=!s'$!%46QfRfQ!}'0L!}'/1!}'-S=R!}-&0O!'gF'fK!#<6/9>fOO!-P%&[O2!}S0=!+8V'fL!s\3P!s\,!#KK<o!#KK2R!#KKt7!#KK+6!#KK'6!#KK'6!#KK'6!#KKv8!#KK~!#KKQ8!#KK$:!ti&9!#KK99!#I239!#I2:9!#I2?9!#I2'9!#KKp7!#KK$9!w&,!#KK78!u?48!u?;8!u?@8!u?+8!#KK~!#KKj8!#\F,S!#KNI!t\}4!$|~>QQ36f!/Jm$!#>-%!#>'uN!#>'a6!#>''T!#>';7!#>'-T!#>'-]!#>'36!sR/!%C64!sr%p+03[p+03Z!#=l&4p+043!#=l<N!#=lR=IO4Q=K!#Gn:!,oI,S=U!#Gn~!#Gn6=!#<m0V!#=lAV!#=lI>!s}1W!#=lPW!#=lZ!-Tq,S=X!#GnSTfS!#=i/N!#=i-3!#=i,!#<~'N!#<~2RO5!v\%!|pwO!|pb7!|p+Y!|p<8!|D/Y!|p/^!|p47!#Gu99!#Gu@8!}/'\!}4%!}/&5!}4%!}/<U!}/TJO4Q=PO3Q=K!#G:~!#G:'W!|LBW!|LJ?!|L1Z!|LQZ!|L[!/I6-=[O3S=\!|ORUfTf1!|O-O!|O/4Q<]f1!|O2O!|O0!+Wt$!uk$]fS!+Wt=43!#FQ2V!#FQt;!#FQ+:!#FQ':!#FQ':!#FQ':!#FQv<!#FQ~!#FQQ<!#FQ$>!ti&=!#FQ9=!#D83=!#D8:=!#D8?=!#D8'=!#FQp;!#FQ$=!w&,!#FQ7<!u?4<!u?;<!u?@<!u?+<!#FQ~!#FQj<!#FQ,^!#jyJS!#EG5UQ36f!/_h$!#;OvQ!#;Oa9!#;O'_!#;O;:!#;O-_!#;O-`!#;O39!sR/J!#;84:!#;8&^p+03]!#;8&7p+046!#;8'=!%CWQ=VO4Q=X!#E/::!#7u-`!#E/~!#E/6@!#:b0a!#;aAa!#;aIA!s}1b!#;aPb!#;aZ>!vj/c!#E/SWfVf3!#;^,Q!#;^-6Q<]f3!#;^&!|<vR!|<b:!|<+d!|<<;!{h/d!|</a!|<4!|h0!%@94!sr%p+03!#EM$!|<'8!|A%!#DN;`!#DNSWO4Q=[O3Q=X!#DN~!#DN'b!{kBb!{kJB!{k1e!{kQe!{k[!/^S/!{hRXfWf4!{h-R!{h/7Q<]f4O1!+HO+fS!#DF55O2fW!#DC>7!#DC2Z!#DCt?!#DC+>!#DC'>!#DC'>!#DC'>!#DCv@!#DC~!#DCQ@!#DC$B!ti&A!#DC9A!#B&3A!#B&:A!#B&?A!#B&'A!#DCp?!#DC$A!w&,!#DC7@!u?4@!u?;@!u?@@!u?+@!#DC~!#DCj@!#DC,f!#DCJ^!#DC5YQ36fX!$0>,!#;0sT!#;0a<!#;0'g!#;0;=!#:\-g!#;0-c!#;03<!sR/W!#;04=!#;0&ap+03`!#;0&:p+049!#DF+\!#:vQaO4Q=c!#DF:!/s_,!#DC~!#DC6C!#:W0!%TiA=!%TiI4D!s}1i!#;VPi!#;VZA!#;V]ZfYf6!#;V,U!#;V-:Q<]f7!#;V/V!#;V58O2fZO5Q!1$h&!s/~!s/KG!s%$cQ1H!s%$c!yO$@!x#&2RfK!,Cq$!}H3fAf@f!+^s<4!+c6'=j!}N<RO1O2f>f=f<f;f:f9f8!+K8'=j!}^-4!+bJ34!+_W94!+cl/!}u5R!}u&46p+045f6f5f4f3OOf2g00_RQ8yO1S=kf1Q2df0!,MJ,!$O?$J!z?$2f!#5I^ip,1cfnf0!~w0o!$,6C!+/Y/S=l!$,6:!+Op-=m!#3Z:!+RN-=n!#3]4!x\%!0Tu&@!0Ok2+04Ofnp+04Nf0Q1oQ9pO!0];$29lS=oQ1R!#If4nO3!sX&O4!+NbCpQ9v!$eH+=f?Q9xO3S=p!#4h==l!#4N31!sF2!#4NH!+TG/S=qO3Q!+MQ$2!#47,f0O4S=r!#4eKq!#4eE=m!#4G:!s82lO2i2|3fc!&'5$|O2i2}2F!s4%}O2i2~2t!,EV$~O2i302t5pB0130O2i312t4!s4$1O2i322t3!s4$2O2i332a7!s4$3O2i342a!sl$34O2i352a!sl%5O2i362a!sl%6O2i372a!sl%7O2i382a!tw$38O2i392a1!s4$9!u5&hO2i3:2t!sJ%:O2i3;2t!sJ%;O2i3<2t0!s4$<!#J\<;!#J\2^!#J\tC!#J\+B!#J\'B!#J\'B!#J\'B!#J\vD!#J\~!#J\QD!#J\$F!ti&E!#J\9E!#HC3E!#HC:E!#HC?E!#HC'E!#J\pC!#J\$E!w&,!#J\7D!u?4D!u?;D!u?@D!u?+D!#J\~!#J\jD!#J\,s!#J\Jf!#J\5]Q36f\O:f2!#@:i!#@y~2RfM!#@yXS!#@y't!#@y;T!#@y>t!#@y-:!#@y3S!#KY-q!#@b4T!#@b&!#_U$!#@b-Q!#@X~Tfkp,1cfp!#@X1q!#@XC!&U40=u!#@X:!&i]-=v!#@X:!+j>-=w!#@XVQfpp+04P!#@X/Q!#@S9w!#@S$P!#@SGr!#@S'!#@F@u!#@FAu!#@FI!+KF/S=xO3Q!#@/Mx!#@/FvO3S=y!#@2Jp!#@'%p!#?}%p!#?w%p!#?q%p!#?k%p!#?e%p!#?_%p!#?Y%p!#?S%p!#?M%p!#?G%p!#?A%p!#?;1p!#?5%p!#?/%!#3k~!#3k7!#3}TN!#3}9B!#3}@!&X;'=z!#3};U!#3}>z!#3}-!&XK34!&XK-!z^$!#3}1!&XK&49p+048!#3}~!#3}1lp,1cfq!#3}1r!#YP8x!#3c:!&`o,S={O3Q=v!#3BVRfq!#3I$!#3B5=y!sA&!#30Es!#30Ix!#30Ax!#30I!+t;0=|!#30P|!#30F{!#L9Lp!#3,~!#3,C!#K$<?!#K$2b!#K$tG!#K$+F!#K$'F!#K$'F!#K$'F!#K$vH!#K$~!#K$QH!#K$$J!ti&I!#K$9I!#Hg3I!#Hg:I!#Hg?I!#Hg'I!#K$pG!#K$$I!w&,!#K$7H!u?4H!u?;H!u?@H!u?+H!#K$~!#K$jH!#K$,}!#K$Js!#K$5aQ36f!0SV$1!#=x~!#=xaP!#=x9D!#=x@V!#=x'~!#=x;W!#=x>~!#=x-=!#=x3V!#=x-|!#=x4W!#=x&;p+04:!#=x~!#=x1np,1cfs!#=x1t!#JwC!,-u0>0!#>::!&lm->1!#Jw:!,,O->2!#>[VTfsp+04S!#JwF>2!#Jw$S!#>mGu!#>mH>0!#>m@!vA$!#>mF!&PK/S>3!#>mO>3!#>mE>1O3S>4!#>p~!#>pf!#3c~!#3c7!#3lKQ!#3l9EfA!#3l>!&wl'>5!#3l;X!#3l=>5!#3l-!&w|34!&w|-!zM$!#3l1!&w|&4<p+04;!#3l~!#3l1op,1cft!#3l1u!#3l7>3!#3R:!&x9->6O3Q>1!#31VUft!#38$!#315>4!sA&!~wFv!~wJ3!~wB3!~wJ[!~w17!~wQ7!~wG6!#Jf~!#Jff!#J^<C!#J^2f!#J^tK!#J^+J!#J^'J!#J^'J!#J^'J!#J^vL!#J^~!#J^QL!#J^$N!ti&M!#J^9M!#HE3M!#HE:M!#HE?M!#HE'M!#J^pK!#J^$M!w&,!#J^7L!u?4L!u?;L!u?@L!u?+L!#J^~!#J^jL!#J^+>8!#J^J}!#J^5eQ36fd!#J^~!#J^>!#=gBS!#=g9GfC!#=g>!&tj'>9!#=g;Z!#=g>9!#=g-!&tz34!&tz->7!#=g4!&tz&4>p+04=!#=g~!#=g1qp,1cfv!#=g1w!#JUC!'@h0>:!#>%:!,Hl->;!#JU:!'@?-><!#>JVWfvp+04V!#JUG<!#JU$V!#>\Gx!#>\I:!#>\A:!#>\I]!vx1=!#>\P=!#>\F;O3S>>!#>_~!#>_^!#3[~!#3[WT!#3[9HfDf!,y6<4!&tk'>?!#3[;[!#3[>?!#3[-!&t{34!&t{-!z<$!#3[1!&t{&4?p+04>!#3[~!#3[1rp,1cfw!#3[1x!#JD8=!#3A:!,%t->@O3Q>;!~xWXfw!#3#$!#JD6>!sA&!~fFy!~fJ=!~fB=!~fJ!'E$0>A!~fQA!~fG@!#JD~!#JD^!#J<<G!#J<2j!#J<tO!#J<+N!#J<'N!#J<'N!#J<'N!#J<vP!#J<~!#J<QP!#J<$!ti'Q!#J<9Q!#G{3Q!#G{:Q!#G{?Q!#G{'Q!#J<pO!#J<$Q!w&,!#J<7P!u?4P!u?;P!u?@P!u?+P!#J<~!#J<j!-8t+S>B!#J<I>8!#J<5iQ36fh!#J<~!#J<5!#=VBV!#=V9JfFfB!#=V<!&s4'>!-Yt;4]!#=V>!-Y<-4!&sD34!&sD->A!#=V4!&sD&4Ap+04@!#=V~!#=V1!2Xa$y!#=V1z!#J3C!,zF0>D!#=p:!'x$->E!#J3:!+DH->F!#>9VZfyp+04Y!#J3G!/%7$4Y!#>KG{!#>KID!#>KAD!#>KI!'CT0>G!#>KPG!#>KFEO3S>H!#>N~!#>NV!#3J~!#3JNW!#3J9KfGfC!#3J<]!#3J'I!#3J;^O1O2f?!#3J8I!#3J-D!#3J3!'$<-!z'$!#3J1^!#3J&Bp+04A!#3J~!#3J1up,1cfz!#3J1{!#Iz8G!#30:!'In->JO3Q>E!~gW[fz!~n%!#Iz6H!sA&!~UF|!$^_1@Q9x!s6%!~_;G!~_BG!~_J!'N60>K!~_QK!~_GJ!#J+~!#J+V!#I|<K!#I|2n!#I|t!-fd+4!-fd'4!-fd'4!-fd'4R!#I|vT!#I|~!#I|Q!-e=$4!-e=%4U!#I|9U!#Gc3!-e-:4!-e-?4!-e-'4!-e-p4!-e-$4U!w&,!#I|7!-e-34!-e-:4!-e-?4!-e-'4T!#I|~!#I|jT!#I|,L!#I|JB!#I|5mQ36fl!#I|~!#I|+!#=OBY!#=O9MfIfE!#=O<_!#=O'M!#=O;`O1O2fA!#=O8M!#=O-F!#=O3_!#=O-K!#=O4`!#=O&Dp+04C!#=O~!#=O1wp,1cf|!#=O1}!#IsC!'U10>N!#=i:!&}X->O!#Is:!'T`,S>P!#>2V]f|p+04\!#IsG!2VH$4\!#>DG~!#>D1B!#>DCN!#>DAN!#>DI!'Ar0>Q!#>DPQ!#>DFOO3S>R!#>G~!#>GN!#3C~!#3CEZ!#3C9NfJfF!#3C<`!#3C'S!#3C;aO1O2fBf>!#3C6S!#3C-G!#3C3`!#3C-!'oA4!t&%p+04Ep+04D!#3C~!#3C1xp,1cf}!#3C1~!#Il8Q!#3%:!'G{->TO3Q>O!~`W^f}!~g%!#Il6R!sA&!~NEp+01@!~Q2C!~QDQ!~QBQ!~QJ!'LF0>U!~QQU!~QGT!#Io~!#IoN!#Ig<O!#Ig2r!#IgtW!#Ig+V!#Ig'V!#Ig'V!#Ig'V!#IgvX!#Ig~!#IgQX!#Ig$Z!ti&Y!#Ig9Y!#GN3Y!#GN:Y!#GN?Y!#GN'Y!#IgpW!#Ig$Y!w&,!#Ig7X!u?4X!u?;X!u?@X!u?+X!#Ig~!#IgjX!#Ig,V!#IgJL!#Ig5qQ36fp!#Ig~!#=AC\!#=A9PfLfH!#=A<b!#=A'W!#=A;cO1O2fDf@!#=A6W!#=A-I!#=A3b!#=A-U!#=A4c!#=A&Gp+04F!#=A~!#=A1z!#;m%1@!#=D0p+01A!#IdC!'7O/S>X!#=a:c!#=a-Y!#Id:!'DP,S>Z!#>&V`!u@$p+04_!#IgG!2}d$4_!#>?JB!#>?1E!#>?CX!#>?AX!#>?If!w01[!#>?P[!#>?FYO3S>\!#>B~!#>BF!#3>~!#3><]!#3>9QfMfI!#3><c!#3>']!#3>;dO1O2fEfAf=!#3>4]!#3>-J!#3>3c!#3>-X!#3>4d!#3>&Hp+04G!#3>~!#3>1{!#3>&A!#3>4!'@U8>[!~|;!'AH->^O3Q>Y!~[Wap!36:%4`!#Ib7\!sA&!~IIC!~I2F!~ID[!~IB[!~IJ!'Cj/S>_!~IQ_!~IG^!#Ib~!#IbF!#IZ<S!#IZ2v!#IZt[!#IZ+Z!#IZ'Z!#IZ'Z!#IZ'Z!#IZv\!#IZ~!#IZQ\!#IZ$^!ti&]!#IZ9]!#GA3]!#GA:]!#GA?]!#GA']!#IZp[!#IZ$]!w&,!#IZ7!+Rx34!+Rx:4!+Rx?4!+Rx'4\!#IZ~!#IZj\!#IZ,`!#IZJV!#IZ5uQ36ft!#IZv!#=9B_!#=99SfOfK!#=9<e!#=9'a!#=9;fO1O2!$Z|$!#=94a!#=9-L!#=93e!#=9-_!#=94f!#=9&Jp+04I!#=9~!#=91}!#=9&C!#=94D!#IQC!'SD/S>b!#=S:!'SG,S>!%oo;!'W9->d!#=tV!u@%p+04b!#IQG!2:f$4b!#>-JE!#>-1H!#>-Cb!#>-A!&,9Ji!w01e!#>-P!&,9F>cO3S>f!#>1~!#>1>!#3,~!#3,3`!#3,9TfPfL!#3,<f!#3,'!%z,<gO1O2!$ZN$f<!#3,2!%z=-4M!#3,3f!#3,-b!#3,4g!#3,&Kp+04J!#3,~!#3,1~!#3,&D!#3,4E!#I@8e!~k;g!~E/hO3Q>c!~JWd!t]$!~T$!#I@7f!sA&!~8IF!~82I!~8De!~8Be!~8Jj!~81i!~8Qi!~8Gh!#I@~!#I@>!#I8<W!#I82z!#I8t_!#I8+^!#I8'^!#I8'^!#I8'^!#I8v`!#I8~!#I8Q`!#I8$b!ti&a!#I89a!#Fw3a!#Fw:a!#Fw?a!#Fw'a!#I8p_!#I8$a!w&,!#I87!+Ol34!+Ol:4!+Ol?4!+Ol'4`!#I8~!#I8j`!#I8,j!#I8J`!#I85yQ36fx!#I8m!#=$Bb!#=$9VfR!3uC&!#=$6h!#=$'!+eL;4iO1O2!$Yx$f>!#=$2!+e\-4O!#=$3h!#=$-i!#=$4i!#=$&Mp+04L!#=$~!#=$0!#]]$!#='%F!#='4!'c[C4!'fW/S>!&,G;!'fZ->!&,G;!'h2->!&,GWf!u@$p+04e!#I2G!&,E%e!#=xJH!#=x1K!#=xC!&,EA>!&,EJ!'ge/S>o!#=xPo!#=xFmO3S>p!#={~!#={6!~w~!~w+c!~w:WfSfO!~w=i!~w+q!~w<j!~w$K!#U&'!~w0q!~w/P!~w4i!~w/l!~w5j!~w'N!~|$!~w~!~w6B!~w'G!~w5H!#H|8o!~];!'o=,S>rO3Q>m!~<Wgp!3yc%4f!#H|7p!sA&!~&II!~&2L!~&Do!~&Bo!~&Jm!~&1s!~&Q!+[BF>r!#H|~!#H|6!#Ht<[!#Ht2~!#Httc!#Ht+b!#Ht'b!#Ht'b!#Ht'b!#Htvd!#Ht~!#HtQd!#Ht$f!ti&e!#Ht9e!#F[3e!#F[:e!#F[?e!#F['e!#Htpc!#Ht$e!w&,!#Ht7!+VJ34!+VJ:4!+VJ?4!+VJ'4d!#Ht~!#Htjd!#Ht,t!#HtJj!#Ht5}Q36f|!#Htd!#<rBe!#<r9YfUfQ!#<r<k!#<r'u!#<r;lO1O2!$Xp$fAf=!#<r0u!#<r-R!#<r3k!#<r-s!#<r4l!#<r&Pp+04O!#<r~!#<r4D!#<r&I!#<r4!'vwC4n!#9]0v!#=4:!'x+->w!#Hk:!3|n,S>x!#=UVip!47>%4h!#HkGx!#Hk$h!#=gJK!#=g1N!#=gCv!#=gAv!#=gI!'{%/S>y!#=gPy!#=gFwO3S>z!#=j~!#=j-!~f~f!~f:ZfVfR!~f=!/5N&S>{!~f<m!~f$N!#TU,!~f-{!~f/S!~f4l!~f/v!~f5m!~f'Q!~k$!~f~!~f6E!~f'J!~f5!+$38>y!~L;!+&H->|O3Q>!&@_Wj!t]$!~5$!#HZ7z!sA&!}qIL!}q2O!}qDy!}qBy!}qI5!+'H/S>}!}qQ}!}qG|!#HZ~!#HZ-!#HR<_!#HR1p!$9-$!#HUrg!#HU+f!#HU'f!#HU'f!#HU'f!#HUvh!#HU~!#HUQh!#HU$j!ti&i!#HU9i!#F<3i!#F<:i!#F<?i!#F<'i!#HUpg!#HU$i!w&,!#HU7!+dv34!+dv:4!+dv?4!+dv'4h!#HU~!#HUjh!#HU,!+b]J>t!#HU4p+01B!3N<%A!#H[[!#<jBh!#<j9\fXfT!#<j<n!#<j&?0!#<j;oO1O2!$Wd$!$$E%!#<j+?0!#<j-U!#<j3n!#<j-}!#<j4o!#<j&!zP$R!#<j~!#<j4G!#<j&L!#<j4M!#HRB51!#9U/?1!#=+:o!#=+,?2!#HR:!+>H,S?3!#=MVl!u@$p+04k!#HRF?!42\$4k!#=_JN!#=_1Q!#=_B?1!#=_@!vQ$!#=_F2!w014!#=_O?4!#=_E?2O3S?5!#=b~33!#HJV!~UCi!~U:]fYfU!~U=o!~U+6!~U;5!2'|$Q!#T'/!~U+6!~U/V!~U4o!~U-!xu$!~U1!t&%p+04T!~Z$!~U~!~U6H!~U'M!~U5!+;A8?4!~;:5!+<4-?7O3Q?!&>%Wmp!4bg%4l!}r7?5!sA&!}`IO!}`2R!}`D4!}`B4!}`J!+>V/S?8!}`Q8!}`G7!#HA~0133!#H9<c!#H95G!#H9tk!#H9+j!#H9'j!#H9'j!#H9'j!#H9vl!#H9~!#H9Ql!#H9$n!ti&m!#H99m!#Ex3m!#Ex:m!#Ex?m!#Ex'm!#H9pk!#H9$m!w&,!#H97!+r}34!+r}:4!+r}?4!+r}'4l!#H9~!#H9jl!#H9+?!+MyJ>~!#H98F!#H9%E!#H9R!#<YBk!#<Y9_f[!5&@'!#<Y451!#<Y':!#<Y;2O1O2!$VC$!$#T'!#<Y':!#<Y-X!#<Y2!3P8%!sR&8!#<Y42!#<Y&Vp+04U!#<Y~!#<Y4J!#<Y&O!#<Y4P!#H0C4!#9D0;!#<s:!3`',S?<!#H095!4Uq-?=!#=<Vop!4y&%4n!#H0G!2CL$4n!#=NJQ!#=N1T!#=NC;!#=NA;!#=NI!+Pg/S?>!#=NP>!#=NF<O3S??!#=Qz!~Dll!~D:`f\!55s&!~D72!~D+!1P';53!~D$T!#SP0!}p'!1OK-4Y!~D42!~D/;!~D53!~D'W!~I$!~D~!~D6K!~D'P!~D5Q!#Gw8>!~&;!+Vw,S?AO3Q?!&;KV50!t]$!}k$!#Gw7?!sA&!}OIR!}O2U!}OD>!}OB>!}OJ!+P8/S?B!}OQB!}OGA!#Gwz!#Go<g!#Go5K!#Goto!#Go+n!#Go'n!#Go'n!#Go'n!#Gou50!#Go~!#GoP50f3!#;o%^!#>r%!#Go651!#EV2!3hd$!#EV551!#EV>!s]%a!s0&!#Gonof2!s|$!w&,!#Go6!wB%!u?00!u?;!,%{?!s]%!#WY'!#Go~!#Gof50!#Go,C!#GoI?9!#Go8J!#Go%I!#GoI!#<HBn!#<H9bf^fZ!#<H<!+_z'?D!#<H;5O1O2!$Tz$!#~`+!#;t&D!#<H-!+`235!+`2-?B!#<H4!+_s&4Yp+04X!#<H~!#<H4M!#<H&R!#<H4S!#GfC!+kD/S?E!#<b:!+kG-?F!#Gf:!+kG-?G!#='V2!u@$!}v$!#GfG!4K%$51!#==JT!#==1W!#==CE!#==AE!#==I!+dl0?H!#==PH!#==FFO3S?I!#=@r!~3co!~3:cf_f[!~3=5!~3+J!~3<!vj$!$T6$!#Ru+!}_'J!~3/\!~34!+kk-!xS$!~326!~3'Z!~8$f7!~3~!~34N!~3'S!~35T!#GU8H!}q;!+kU-?KO3Q?!&8mV53p!5KE%52!#GU7I!sA&!}>IU!}>2X!}>DH!}>BH!}>J!+Op/S?L!}>QL!}>GK!#GUr!#GM<k!#GM5O!#GMs53!#GM'!#Q}$N!s0+O!s0+P!s0&!#GMt4!#GM~!#GMQ4!#GM$6!ti&5!#GM95!#E435!#E4:5!#E4?5!#E4'5!#GMo53!#GM$5!w&,!#GM7!,9O35!,9O:5!,9O?5!,9O'54!#GM~!#GMj!+i3+S?M!#GMJC!#GM8N!#GM%M!#GM@!#<7Bq!#<79efaf]!#<7<!+_I'?N!#<7;!2xd$YfU!#}c-!#;c&N!#<7-!+_Y35!+_Y-?L!#<74!+_B&4\p+04[f9!#<7~!#<72P!#<7&U!#<74V!#GDC!,1I0?O!#<Q:!,/S-?P!#GD:!+ju-?Q!#<rV5p!5`=%54!#GDGQ!#GD$4!#=+JW!#=+1Z!#=+CO!#=+AO!#=+I;!w01R!#=+PR!#=+F!w=$S!#=/j!}zZr!}z:ffbf^!}z=8!}z+!+t7;59!}z$Z!#RB0!}N'!+tG-4_!}z4!+k%-?!+Ln4!t&%p+04]!~#$f:f6!}z~!}z2Q!}z'V!}z5W!#G38R!}`;!,03-?UO3Q?!&6,V56!t]$!}I$!#G37S!sA&!},IX!},2[!},DR!},BR!},J!,4Y0?V!},QV!},GU!#G3j!#G'<o!#G'5S!#G't!,2n+56!#G''6!#G''6!#G''6!#G'v!,2n~!,2nQ5!,2n$5!,2n%5!,2n95!,2n35!,2n:5!,2n?5!,2n'5!,2np5!,2n$59!w&,!#G'7!,2n35!,2n:5!,2n?5!,2n'5!,2n~!,2nj5!,2n,?W!#G'JM!#G'8R!#G'%Q!#G'7!#;~Bt!#;~9hfd!65t,!#;~3!+a^'?X!#;~;;O1O2!$Q{$!#|f+!#;R&X!#;~-!+an35!+an-?V!#;~4!+an&4!#Gb$f<f8!#;~~!#;~0S!#;~&X!#;~4Y!#FzC!,0U0?Y!#<@:!,-_-?Z!#Fz:!+lh-?[!#<aV8!u@$p!}k$!#FzF[!#Fz$7!#<sJZ!#<s1]!#<sCY!#<sAY!#<sI!,3`0?\!#<sP\!#<sFZO3S?]!#<vb!}iQu!}i:ifefa!}i=;!}i+^!}i<<!}i$]!#Qg0!}='^!}i/b!}i4!+m,-!x1$!}i2<!}i'`!}n$f=f9f5!}i~!}i0T!}i'Y!}i5Z!#Fi8\!}O;!,/b-?_O3Q?!&32V59p!61J%58!#Fi7!#V>$!|tK[!|t2^!|tD\!|tB\!|tJ!,400?`!|tQ`!|tG_!#Fib!#Fa;53!#Fa5W!#Fat!,2~+5!,2~'5!,2~'5!,2~'5!,2~v5!,2~~!,2~Q5!,2~$5!,2~%5!,2~95!,2~35!,2~:5!,2~?5!,2~'5!,2~p5!,2~$5=!w&,!#Fa7!,2~35!,2~:5!,2~?5!,2~'5!,2~~!,2~j5!,2~,?a!#FaJW!#Fa8V!#Fa%U!#Fa-!#;mBw!#;m9kfgfc!#;m<=!#;m'b!#;m;>O1O2!$PK$!#{i+!#;A&b!#;m-d!#;m3!+mj-?`!#;m4>!#;m&bp+04a!$P^$!#;m~!#;m-V!#;m&[!#;m4\!#FXC!,1~0?c!#</:!,00-?d!#FX:!5c[-?e!#<PV;p!6Fy%5:!#FXGe!#FX$:!#<bJ]!#<b1`!#<bCc!#<bAc!#<bI!,510?f!#<bPf!#<bFdO3S?g!#<eZ!}XHx!}X:lfhfd!}X=>!}X+h!}X<?!}X$`!#Q40!}+'h!}X/e!}X4>!}X/c!}X5?!}X'c!}]$!$|D%4!}X~!}X-!,~X&1\!}X5]!#FG8f!}>;!,1[,S?iO3Q?!&0$V5<!t]$!}#$!#FG7g!sA&!|cI^!|c2a!|cDf!|cBf!|cJ!,6%0?j!|cQj!|cGi!#FGZ!#F?<7!#F?5[!#F?t!,4z+5!,4z'5!,4z'5!,4z'5!,4zv5!,4z~!,4zQ5!,4z$5!,4z%5!,4z95!,4z35!,4z:5!,4z?5!,4z'5!,4zp5!,4z$5A!w&,!#F?7!,4z35!,4z:5!,4z?5!,4z'5!,4z~!,4zj5!,4z,?k!#F?Ja!#F?8Z!#F?%Y!#F?$!#;\?z!#;\9nfjff!#;\<@!#;\'!2ac;!yW$2!$Ns$!#zl+!#;0&!2a'-4g!#;\3@!#;\-j!#;\4A!#;\&ep+04d!%Nh%6!#;\~!#;\+Y!#;\&^!#;\4_!#F6C!,3q0?m!#;v:!5y;-?n!#F6:!5|q-?o!#<?V>!u@$p+05=!#F6G!6Ma$5=!#<QJ`!#<Q1c!#<QCm!#<QAm!#<QI!,6|0?p!#<QPp!#<QFnO3S?q!#<TR!}G?{!}G:ofkfg!}G=A!}G+r!}G<B!}G$c!#PY0!|s'r!}G/h!}G4A!}G/m!}G5B!}G'f!}L$!$z9&OOf3!}G~!}G&!,{i&1_!}G5`!#E}8p!},;B!|_/sO3Q?!&+sV5?p!6nx%5>!#E}7q!sA&!|RIa!|R2d!|RDp!|RBp!|RJE!|R1t!|RQt!|RGs!#E}R!#Eu<;!#Eu5_!#Eut!,0;+5!,0;'5!,0;'5!,0;'5!,0;v5!,0;~!,0;Q5!,0;$5!,0;%5!,0;95!,0;35!,0;:5!,0;?5!,0;'5!,0;p5!,0;$5E!w&,!#Eu7!,0;35!,0;:5!,0;?5!,0;'5!,0;~!,0;j5!,0;,?u!#EuJk!#Eu8^!#Eu%]!#Eu$!#;K6}!#;K9qfmfi!#;K<C!#;K'v!#;K;DO1O2!$MC$!#yo+!#:w&v!#;K-j!#;K3C!#;K-t!#;K4D!#;K&hp+04g!%L;&OOf5!#;K~!#;K$\!#;K&a!#;K4b!#ElCF!#860w!#;e:!6<#-?x!#El:!4I>,S?y!#<-VAp!7'+%5@!#ElGy!#El$@!#<@Jc!#<@1f!#<@Cw!#<@Aw!#<@IG!w01z!#<@Pz!#<@FxO3S?{!#<CJ!}66~!}6:rfnfj!}6=D!}6+|!}6<E!}6$f!#O~0!|b'|!}6/k!}64D!}6/w!}65E!}6'i!};$!$x-&OOf6Q=kf2!}6;2!}6g!,|'&1b!}65c!#E[8z!|t;!6C,-?}O3Q?!&%cV5B!t]$!|]$!#E[7{!sA&!|AId!|A2g!|ADz!|ABz!|AJH!|A1~!|AQ~!|AG}!#E[J!#ES<?!#ES5c!#ESt!,&f+5!,&f'5!,&f'5!,&f'5!,&fv5!,&f~!,&fQ5!,&f$5!,&f%5!,&f95!,&f35!,&f:5!,&f?5!,&f'5!,&fp5!,&f$5I!w&,!#ES7!,&f35!,&f:5!,&f?5!,&f'5!,&f~!,&fj5!,&f,@0!#ESJu!#ES8b!#ES%a!#ES$!#;:+p+01A!#;=9tfpfl!#;=<!4/<'@1!#;=;GO1O2!$Kn$!#xu+!sH&@1!#;=-!4-l3!~#$!#;='!0mG45!4-r&4kp+04j!%Ii&OOf8Q=kf4!#;=:4!#;=f_!#;=&d!#;=4e!#EMCI!#8$/@!-w`:5G!#;W,@3!#EM:F!sL/4!#;xVD!u@$p+05C!#EMF@4!#EM$C!#<2Jf!#<21i!#<2B@2!#<2@!vQ$!#<2F!4/+/S@5!#<2O@5!#<2E@3O3S@6!#<5B!}$0B!}$:ufqfm!}$=!45m'@!42,;5H!}$$i!#OQ0!}$'!41M-4!45935!49z-!wH$!}$2H!}$'l!},$!$v%&OOf9Q=kf5Q2df1!}$65!}$g!,||&1ef1!}$3f!}$8@5!|f;!6]s-@8O3Q@!%~PV5Ep!7Q{%5Df1!|E5@6!sA&!|3Ig!|32j!|3D5!|342!sF2!|3I!4/n/S@9!,}FO@9!|3G8!#E?B!#E7<C!#E75g!#E7t!+}?+5!+}?'5!+}?'5!+}?'5!+}?v5!+}?~!+}?Q5!+}?$5!+}?%5!+}?95!+}?35!+}?:5!+}??5!+}?'5!+}?p5!+}?$5M!w&,!#E77!+}?35!+}?:5!+}??5!+}?'5!+}?~!+}?j5!+}?+!#E4I@0!#E48f!#E4%e!#E4$!#;+&D!#;+9wfsfo!#;+<!4=h'@!%r/<JO1O2!$JD$!#w~+!#:X&!%r/-5!4=035!4Fo-@9!#;+4!4=8&4np+04m!%GB&OOf;Q=kf7Q2df3!#;+/5pQ!4Lc&!uc4xftf!-:@<5!4:S'@!4@M;5K!uc$l!#Gm0!u7';!uc/!49s35!4A195!4;71!uz3!4::&4o!v#$!$m/&OOf<Q=kf8Q2df4!uz,S@<Q2!-5S'p+01d!-5V,5H!-py'!3kW,1e!-5Y/=]p+01i!0K;$2Jf;!#>rff!#>r&kf7!#>r2l!#HtCP!#;]0!+sD:5N!#?4->!#Ht:!4v/,S@?!#?UVKp!7]|%5Jf7!#HtE?O3S@@!sV&!#?jHm!#?j1p!#?jC!+t248!sF2!#?jH!46?/S@A!-0b'9!#?S,f0!1`G'!#?~D!+tFF@>!#?~@S@B!#@%>I!#@%5m!#@%tQ!#@%+P!#@%'P!#@%'P!#@%'P!#@%vR!#@%~!#@%QR!#@%$T!ti&S!#@%9S!#=h3S!#=h:S!#=h?S!#=h'S!#@%pQ!#@%$S!w&,!#@%7R!u?4R!u?;R!u?@R!u?+R!#@%~!#@%j!3lS+S@!%k-J!t\}N!t\+!#A68!7dN&kO:S@D!-Rm$i3=3HAepB113=i3>4Haft!s4$>i3?3ms2pB013?!#;{-c!#;{-GQ<]Q@<!#;|2d!-JW4!#?`9yfufq!#?`<!4Np'@!4J9;5LO1O2fm!#VM0!#?`&!4IY-52!#?`3!4Sq95M!#?`@!4NW&50p+04o!$z~&OOf=Q=kf9Q2df5!#B\,2p+01h!#>u':!#>uf!#<`&1jf6!#>u2k!#>uC!4MN/S@FO4Q@?!#>T:!5D~,S@!%lcWJp!7wK%5If6!#>TE!%lc%If6!#>QHl!#>Q1o!#>QCF!#>Q37!sF2!#>Q<@=!#>7'8!#>7Z!,??6@@!#V}A!#EL+@BQ@Df0Q2Jf=!ydgi!yd'nf:!yd3!-O>C5S!yd1!%hw;!-Np-@I!z,;!71@,S@J!z,WNp!7r{%5Mf:!z,F!87n$5Mf:!z,H20!z,2s!z,D!%iR4;!sF2!#EXH!-SH0@K!zG+<!zG[!+orF@IO3S@L!z\?!zAej!zA'of;!zA22!-bR8@K!z#;!-V?-@MO3Q@I!y^WOp!7xQ%5Nf;!#dj5L!sA&!yLI1!yL2t!yLDK!yL4<!sF2!yLI!-Ub0@N!yL+=!yL[N!yLGM!#K~>!#Kw<M!#Kw421!#Kwt!4;#+5!4;#'5!4;#'5!4;#'5!4;#v5!4;#~!4;#Q5!4;#$5!4;#%5!4;#95!4;#35!4;#:5!4;#?5!4;#'5!4;#p5!4;#$5W!w&,!#Kw7!4;#35!4;#:5!4;#?5!4;#'5!4;#~!4;#j5!4;#+S@O!#d}J!%oX8!7~-'oO:f0!#8Hal!#6n%21f=!#8H22!#?cC!-NI/!#8_:!-NF-@!%l-;!-NF,!#8}V!7|8%+05Qf>!#?]E!+pt$5Qf>!#97H4!#971w!#97B!vE/!-Mn0@!+ef4?!#9Q/!+efI5!-Bc0@R!#9Q'@!#9QZ!%lYF!x+8!7J/-3S@!%lw=!x&6Sp!8,r%5Rf?!#>%5!#Zx%?!wpI5!wp2x!#>%C!%fn4@!sF2!wVI!-3F0@T!wV+A!wV[T!wV[!-4',!#>G<!#>E<Q!#>E5!1pbt5Y!#>E+X!#>E'X!#>E'X!#>E'X!#>EvZ!#>E~!#>EQZ!#>E$!1nI%5[!#>E9!1nI35!1nI:5!1nI?5!1nI'5[!#>EpY!#>E$[!w&,!#>E7Z!u?4Z!u?;Z!u?@Z!u?+Z!#>E~!#>EjZ!#>E,U!#>EJO!#>E8!84#%23O!8G\2+05U!}i$p+05TfA!#;VD!#3K7!7Y7-!z]$UfB!#7&H8!#7&1{!#;tN[!#6E0!/my4C!#7D/!/myI5!,x50@W!#7D'D!#7DZ!/n5Z5Y!#;t0X!#7G;!#;J+Xp+05VfC!wFI9!wF2|!#;JC!/hY4D!sF2!w+I!,xA0@Y!w++E!w+[Y!w+[Z!#;JD!#;H<U!#;H59!#;Ht]!#;H+\!#;H'\!#;H'\!#;H'\!#;Hv^!#;H~!#;HQ^!#;H$!1]M%5_!#;H9!1]M35!1]M:5!1]M?5!1]M'5_!#;Hp]!#;H$_!w&,!#;H7^!u?4^!u?;^!u?@^!u?+^!#;H~!#;Hj^!#;H,Z!#;HJU!#;H8!8?N%27O:f0!#:xN[!#:x2XfE!#6XH<!#6X0p!,6O$!#:{L!,g~0@[!#6u3G!#6u/!+kuI5!,e'0@\!#6u'H!#6uZ\!#6uZ]!#6uE!w/F=!w/5A!#:dC!%o54H!sF2!vmI!,]90@]!vm+I!vm[]!vm[^!vmC!#:b<Y!#:b5!1X2t5a!#:b+`!#:b'`!#:b'`!#:b'`!#:bvb!#:b~!#:bQb!#:b$!1Uq%5c!#:b9!1Uq35!1Uq:5!1Uq?5!1Uq'5c!#:bpa!#:b$c!w&,!#:b7b!u?4b!u?;b!u?@b!u?+b!#:b~!#:bjb!#:b,!/{=J@Z!#:b8!8Jg%2;!#O+$3!#5f:?!#5f4C!#9oN!,Wz0@_!#6$3J!#6$/_!#6$I!,Tu0@`!#6$'K!#6$Z`O2S@a!#6'X`!#6'<!vs8@!xE+f1!15x-!v}$!,tQ0f1O!sI,!4w#-!'B^$!s<%@a!vs2K!uQ2!vsI!,M?0@b!vs+L!su'2!vsM2O1Q@!/zg'1sQ!4un+2!uI$!w$Pa!w$;!#9}<]!#9}5!1X-t5e!#9}+d!#9}'d!#9}'d!#9}'d!#9}vf!#9}~!#9}Qf!#9}$!1Um%5g!#9}9!1Um35!1Um:5!1Um?5!1Um'5g!#9}pe!#9}$g!w&,!#9}7f!u?4f!u?;f!u?@f!u?+f!#9}~!#9}jf!$_FS^!#9z8!8Ur%2?!$_F&!#5|0B!#5|+3O2!5J^%!sH+!sC,4O2!s>/!0z?<5dO2!s5-2>O!0zB85!+}H-@c!#z>-f!0iHC5!+~{0@dO!#z>9!+~{-@eO3Q@!+s65O6!#|W`2?!#|W&Df!2>R01!u?Di!u?1!%wq;!+uO-@gO3Q@!&%hG!#;8+!,CB0!5iU$O3S@h!#;;37!#;;,!#9a+7O1Q@fO2S@i!#;N1Q!sI2!#;NH!+ti0@j!#;N'R!su'8!#;NL8O1Q@j!#;N78!#;N?@g!#;0-S@k!#;3>!'gI2f3!#;0t!'gF+5!'gF'5!'gF'5!'gF'5!'gFv5!'gF~!'gFQ5!'gF$5!'gF%5!'gF95!'gF35!'gF:5!'gF?5!'gF'5!'gFp5!'gF$5m!w&,!#;07!'gF35!'gF:5!'gF3S@l!uB0!'gI'5!'gI~!'gIj5l!#;3R!tY}h!$ZM@2!'hP%2E!0-9&i3@5Henv2pB113@i3A4Hlk1!s4$A!u#$^!#;t>cO2Q3i!#8B8!,Q,-@m!#9A54!#6P/!,Yx/O4Q@mO3!#:yc!2Z{&2CfO!tP65!tP0!1lk2@cO3!#:2>!,bf0!2RR$!#ND56!#:/76O1Q@d!#RI3P!sF2!$V,=f!#9j'!#:a-!#9j@@i!#9Z57!#9Z@e!#Md12fQ@hQ@k!#9`A!#9Rs!1kX+5!1kX'5!1kX'5!1kX'5!1kXv5!1kX~!1kXQ5kf;p!#7911Q!#6BA!#8^kjf:!s|$!v6,!#8^7!1jd35!1jd:5!1jd?5!1jd'5!1jdh!#6PMf:O2!5sq%!#7X{k!#93Q!#7l1!#M'%=p+01!,MS0f9!#4>%5pQ1!/LR0!2Dm$S@nQ1=!$k#,2D!$k#Jp+01Zp!'$Y%1!+XN<5!+d6'@!6[P0@!6[P/!za$2S@qf!'Z|$p!,%E%1Bf}!$l:/@oO2S@r!$kB+!+dH3!y;$2S@s!$kE5!+to/O2S@t!$kH2!tV&up+05Pp+05O!$lp&OOf]Q=kfYQ2dfU!$kK12HO5!$o3,2E!$o3-iQ<]!vd=[p!9ot&S!vd=!+\4'@!%nd<!+\4$1p!9sP&Gp+01Cf~fzfvfr!v^'!%nm-5!+\=35!+\=-!vX/!+ej0@!%dw5!+\W&5Q!vZ$!&7t$fbOOf^Q=kfZQ2dfV!vU-1O6!#;o3=!t+%x!#;r3=!#gW1!+c?0@yO2S@z!#<71W!sc/@!+YNI6!+YN0@{!#<Q'X!su'>!#O=L>O1Q@{!#O=7>O!#ceSm!#ce6S@|!#OY>i!#<wv60!#<w+o!#<w'o!#<w'o!#<w'o!#<wu61!#<w~!#<wP61fAp+063!ti&2!#OK862!#;R2!s8$!#;R662!#;R>!s]%a!s0&!#=km60f@!s|$!w&,!#=k6!wB%!u?01!u?;!'q;?!s]%a!s0&!#=k~!#=k5@!#=k~tr!uK%!#=kT!9$T%2KO:S@}!3_,+3>!%&#&B2w!0=P$B!#=K-C!#=KNYp!:&V&!+z[<!#ZD$YO2S@!/e5;!#<U$Q@np!:-3&Ep+01Af|!%C</@!/e?-5Q!#9f3j!#9f9!1~t0!#9c3k!#9c&Op+05N!%Cf&OOf\Q=kfXQ2dfT!#=:2G!#=:0D!#=:-h!#=:?!#@x-@pQ@q!u>0f!'0z&!#@F7!#@;0@sQ!#?[$!#?IO!#;r6!0YE$!#;o2<O1Q@!&#]4V!sF2!#Pc=y!#;8'!#</-!#PcAz!#;$5=!#;$Tl!#wg8Q2fQ@xQ@|Q@}f0!u}1?!u}8@!#>n062!#=l/A!/fy4Z!s`/A0!#>kI!+Ox0A1!vY+[!su'A!#>kLAO1QA!sn$!#>n6A!vlT60!vl7!vI&A!uw3[!tU2!uwI!+@S0A3!uw+!:^+'B!uwMBO1QA3!#Ad7B!utU1!ut5!#A]<m!#A]w4!#A]'63!#A]&!s0%O!s0+P!s0&!#A]t5!#A]~!#A]Q5fEp+067!ti&6!#A]96!#?D36!#?D:6!#?D?6!#?D'6!#A]p4fD!s|$!w&,!#A]7!'kK36!'kK:6!'kK?6!'kK'65!#A]~!#A]7D!#A]~!#A]$5!#A]U!9?+&O!#XJ$!#8E-C!#8E1!1sY2!#5I0^!s]'D!s]2!1i80!#5`H!+-M0A4!#5`'_!t4'E!#5`LEO1QA4!#5`7E!#5`T4!#5`5!u{+_!tB2!udI!+,%0A5!ud+`!su'F!udMFO1QA5!ud8F!udU5!ud3!#8D;61!#8Dw8!#8D+7!#8D'7!#8D'7!#8D'7!#8Dv9!#8D~!#8DQ9fIp+06;!ti&:!#8D9:!#6'3:!#6'::!#6'?:!#6'':!#8Dp8fH!s|$!w&,!#8D7!'\d36!'\d:6!'\d?6!'\d'69!#8D~!#8D7H!#8D~!#8D$9!#8DU!9M%&SO:f0!#4j%a!#3,&G!#7g19!#7gU;!#5%06!#5%'c!t4'I!#5%LIO1QA6!#5%7I!#5%T8!#5%3!uGG!'k$0A7!uG+d!tY'J!uGMJO1QA7!uG8J!uGU9!uG1!#7H<5!#7Hw<!#7H+;!#7H';!#7H';!#7H';!#7Hv=!#7H~!#7HQ=fMp+06?!ti&>!#7H9>!#5/3>!#5/:>!#5/?>!#5/'>!#7Hp<fL!s|$!w&,!#7H7!'MK36!'MK:6!'MK?6!'MK'6=!#7H~!#7H7L!#7H~!#7H$=!#7HUX!#7H%W!#Hf$!#4MB!'bZ/!#4J'f!#3\&L!#4J3!sxD?!sx8g!sx'M!sx1!#5B<N!#9D1!'I+/!#5Y7N!#5YT=!#5YJ9!#5Yw@!#5Y+?!#5Y'?!#5Y'?!#5Y'?!#5YvA!#5Y~!#5YQAfQp+06C!ti&B!#5Y9B!#3@3B!#3@:B!#3@?B!#3@'B!#5Yp@f!ww$B!w&,!#5Y7!'<e36!'<e:6!'<e?6!'<e'6A!#5Y~!#5Y7P!#5Y~!#5Y$A!#5YU\!#5Y%[!2bv-!#4_<A!#4_7i!#3\&O!#4_&!sg,!6\I'1O2!#4T1B!ss8j!ss'PO1f1O4!#5L<R!sv2!'480A8!#5O7R!#5OTA!#5OJ=!#5OwD!#5O+C!#5O'C!#5O'C!#5O'C!#5OvE!#5O~!#5OQEfUp+06G!ti&F!#5O9F!#363F!#36:F!#36?F!#36'F!#5OpDfT!s|$!w&,!#5O7!'+?36!'+?:6!'+??6!'+?'6E!#5O~!#5O7T!#5O~!#5O$E!#5OU`!#5O%_!3':3!#4`'3O2O1QA8!#4I'm!#3K&SO1f4!#4I>U!#4I1!&zm0A9!#4I7U!#4ITD!#4I12!:\N/^!#~a>!:\l$!&-O%!$&6:6!7u,'A!&H+;6!&eP,!uA0p!&a\%!zB$1\p!+,j%1Tp!,+;%!$CD&QA!&HR/!7tw3!zt$!tB'A!&HR46!7nh&5jp+05ip+01Hp!-[6%1@f{OOfwQ=kfsQ2dfo!$$5-SA;!vU&:Q1RQA;O2!5m<$QA!$&I$Q4;O4!#ei>A!#8CwH!#8C+G!#8C'G!#8C'G!#8C'G!#8CvI!#8C~!#8CQIfYp+06K!ti&J!#8C9J!#6&3J!#6&:J!#6&?J!#6&'J!#8CpHfX!s|$!w&,!#8C7!&w/36!&w/:6!&w/?6!&w/'6I!#8C~!#8C7X!#8C~!#8C$I!#8CUd!#8C%cO:fI!#6$-`!#6$?!sZ$2p+01n!#6$<!&k4'A<!#6$;H!#6$4!0vV&!;85$bp!'U}%!$7#-p!,]_$!#5T$<!#6$-!&kZ36!7~V/!#9w,!&sI/!#6?4!&kq&5lp+05kp!$8$2OOfyQ=kfuQ2dfq!$7N/!#6<,!vb?7p!%m+%1!&Zj<6!7yw'A=!vb<I!vb5!0mL&!;;X$cp!;?u&!$Pw,p+01!&[8&A=!vb/!7ye3!wl/!vb0J!vbA!7z+&5m!vg'!$QL0OOfzQ=kfvQ2dfr!#9{0>!#9m+>!#9m/!vzH8!#=e+!vz=!&^f'A!0Ns;6J!vz5Y!vz'hp!#=e?!vz'!0OA-6!&_436!7~}96K!vzA!&_K&5n!w#'1Lp!#=|0OOf{Q=kfwQ2dfs!v}1@!v},@!v},!#=j<E!#=jwL!#=j+K!#=j'K!#=j'K!#=j'K!#=jvM!#=j~!#=jQMf!z,$O!ti&N!#=j9N!#;Q3N!#;Q:N!#;Q?N!#;Q'N!#=jpLf!tL%!w&,!#=j7!&ob36!&ob:6!&ob?6!&ob'6M!#=j~!#=j7\!#=j~!#=j$M!#=jU!;DS%2gO:!;-m&!#6'?:!#=h+!#6'<!&RL'AA!#6';L!#6'4!0]/&!;FD$!#=h<!#6'&A!#6'-2!#6'3!&Rr96!&Rr@6!&Rr&60p+05op+01Np!#=h0OOf}Q=kfyQ2dfu!#=f/!#6$&!vb?;!#=h+!vb=L!vb+B!vb<M!vb5\!vb'kp!#=h?!vb'B!vb/3!vb4!8#+96N!vbAM!vb'1!vg'!;[d$!#=h,OOf~Q=kfzQ2dfv!vb/!#9Y,!6yP$4;Q!6>|&fx!sD$f!6>y'f0Q!uM$3S!:J'&fw!sg%1[!sg&=Q=k!$nu1h!$XPM!:u@$!{^%!wu=O!wu+!0O{;6P!wu5_!wu'np!{^@!wu'!0PI-66!wu4O!wu:!&l^0A!0D?4!tj%p+064!xw$p!#G`'p!{a+O!x1$Bf0f}Q2dfy!$X}2lO5i3C1bpB013CfSQ8yg04n^Q8x!5JX92gO2O2SAE!3=<66!8wg$AF!3=?+SAGO2Q!5K#$AEO1SAHQ1S!s4$FO1SAI!u[/JO2SAK!5K?8AEQAH!5K?%AHO2QAGQAJ!5MBJAFQA!8l2&AIO!;v`+!#:&&4bOB!5L-$OO4SALQAK!ux:6!8j{$AM!5P7C6O!%/C,ANO2SAOO2SAP!v0,MO1SAQQ!5P?'AOO1SARO2SASO2SAT!v':MQAQ!uE'QO2QAPQAS!5PGSAOQAR!sm'R!5PG$p+044O4SAUQAT!uy;O!uy%V!5PM-AVO1SAW!5PM$AX!u/:VQAW!t@'WO!9#x15TO4SAYQAX!5PM8!#c+$EO2SAZO1SA[Q1!5Oi&AZ!yY%\!5Pu]6!0zZ-A]O2SA^O1SA_!t5-^!t5%`Q4v!:/?$Aa!sD&5|O2SAb!5u6<6[!vT%cO1SAd!sz-!;^G$Ae!5QkM7LQ7OQ7PQ!9L416!5uB:6!5uB=6!5uB97RQ7N!6pl$Q;4!7;eF!7CyY!5b[':dO2SAf!5mp&Ag!saAAfQ6EQ!9E-,!7<Y;2!47x${!t0&hQ1|Q:d!9Co%!7<t/!6gk-!5Iy$!6gkS!s+$ri3!:<k$8pB213!5J0$!9Xqk!s2%!uM,8xO2Q1|Q8x!uJ&eQ!#4r$!}}%!|b;A[Q!|@CA_QA`QAaQ!{A+AdQ!zj85DQ:dQ4pO2QAhQ5>!z$+!s='SAiO2SAj!y{0!5}XF6e!{<;e!{<>g!{<8g02j<SAk!tz+!7<T'4!9gO%AlO!9sP&:dQ1S!5r^$g02k:SAm!uC,nO2QAiO!9sR$!t$%kWSAo!sH%Q4UQ5Mg02l>O2SApQ59!;9,%AjQ1|QAi!:L=%g02ldSAqg02m@SAr!t/,seQAsQAk!uJ-!6{Q&Q:bQ6~O1SAt!ty%!sJ-jO1!u+&1pQAm!s@3!:MZ$!vH0!s>'SAu!uE,QAo!sI4QAp!$ka$!sU$eSA!%lA&!wD$Au!zC%Au!t4'AqQAr!sl-k!t7+weQAw!uR$3!:Q?'AxQ!uE,!s=%!u=/!sO+O2Q4B!tw,SAy!tz$!sF&QAvO3SAzQ2fQ5KQ1|Q4B!s]&SA{!ta'!tD-|eSA}QA|!t\$!:Sc&A~!y/,1w!y/%B0O1SB!y2&!<EC%!tn$w!tn$!sa'B!v~$z!to-B3!to$!sG$!va-!sS$4eSB5O3SB6!u#$G!sC$z!8q;%SB7!u#'!t++8eSB9QB8QAk!9jX'B:!vX+!s:$!vU,!sI'O2Q72!ta/;QAo!sC%!vO%B<Q2fQ7<Q1|Q72!vO'B=!tN%!t8,>eSB?QB>f0Q5?Q5>fD!6IE$i3E1apB013EQ5>Q8=pB113ESB@fEQ5NO1Q8:f3!sZ&J!sZ%!sU%SB!:XN$B!sX'BfK!7'R$BC!5ee$!608Cg0507SBD!6/x$g050cSBE!s1%1LSBF!sP$!<8E'BGQ8PO3SBHQ69O3Q!s_'!60m%:WO2SBI!s4'VO2SBJO3SBKQ62Q7WQ6;O!$pw$!60xV6?!6/l,;mf8!5gB&8!sW:8UO4SBL!60s:!60V1!s64!s<03Q8Y!5hU0!60uI!5dP9!9wiU8c!9wi2BM!5d\H8ZQ!:+V'!629$8c!6E%,GO!$5l$!7+Z+FO1SBNO2SBO!6qQ,!5fuY;t!5ijC6EQ7c!#?s+!5iNB!vrm7!vr3!voIAf!vo37!vo+5QBN!vo'`!v\N!s=:Ag!5lU_!#DS$!v{+!sr+7>O8!tbE!66$D!65%aBO!wF0SBP!t?D!65K]!9/9M`!y-18!s$3!65^pi3F4__p!#7~$F!#7_AB0Q!:&i'BQ!#:[$!%[4$6kQ1wf8!6M2$!#?u'2ff9!7e~$!:g,%Al!sg+!#C54f9!6{i$!#@\+!#Ei+!6N12Q;@!#=%$!9-}$!tW$:Q!<V}%!9/;%!66{$A!sF+9!sF$!sl/!s+P!673UpB113F!6OU$AjQB2QAn!#B9+7<O1Q1z!67E%7!71p%QAif<fDfEfKp+03op+06Hp+06Kp+06M!5ot%!#KD$!#Lm$!#L1$Ri3G2zhpB213!#KJ$!#L[$?!s8%!w5&Ai!u{$ei3H3H13!sB$Hi3I3H12!s3$Ii3J3H11!s3$Ji3K3H10!s3$Ki3L2H9!s2$Li3M2H!#M=$Mi3N2H7!s2$Ni3O2H!zO$3Oi3P2H!za$3Pi3Q2H4!s2$Qi3R2H!tI%Ri3S2H!tH%!u=%y!s+$!5p]%!s+$!#O2W!#N{y!#C5%yQ8x!#KP$!vk$O3!'?v/2g!#c~N=p+029p!;o-$!#c~:N!#c~&B!5kn;!#bt-!#c~&!1#f&1mp!<3U&ep!<?Z&]p!%>v'!sn&B!5lL-65!#c~3!8dD96!'Uk/!#c{4O!#c{&3p+06!t^$Qp!<E[&!%?J$!#c{$AQ8yf|Q2dfx!#c|2kO5g051m!#{D$!#q\&!%gZ3!&b/&!<gB'!%gk<,1!7<'E!<U0&!}+%QA!-eA6_QADO4QANO3SBS!vF$p!8jE%6Mp!8$F%6LfyQ9pp+05jfYfg!#Ff$3HQ39f0O2QAq!yD%pB012tf7f3f1p+02`p!;?/&TfZOW!<C@~!<C@0!u@$!8lZ$mfyODfZ!%kxa!'>1&2n!1:%7`!yh0!8I<0!&#b86!;Gi-!%l>5!td'!tD%o!1-{7a!tD0S!tDG!;GY-3SBT!tG17!$Uk&=!ve%!{n$g02;CSBUO2O3SBVQ!;iqBkO!;r;+B!<0oI2jO2SB!<+l,!;WyA!4<%%!#gO&BWO!;R>0B!<0i%O!&;rB6M!$,^wT!$,^+S!$,^'S!$,^'S!$,^'S!$,^vU!$,^~!$,^QUfep+06!'3l%6V!$,^9!'3l36!'3l:6!'3l?6!'3l'6V!$,^pTfd!s|$!w&,!$,^7!1-G36!1-G:6!1-G?6!1-G'6U!$,^~!$,^7d!$,^~!$,^$U!$,^T3!'6E%2oO!<K3231!1#K7c!#5w/!8GdF6S!#7=<7Q2fQ!#5WEnO2SBX!#5Z'!te5d!te0!'79F6T!#7^0Y!#6UImO2SBZ!#6UKm!#6U1Z!#6U2Y!#6U1!v/IoO!<'u=fe!v+0W!v+G!'4k0B[!v+?BX!uuLn!uu2X!uu3[!#9JHQ!#9JwX!#9J+W!#9J'W!#9J'W!#9J'W!#9JvY!#9J~!#9JQYfip+06!'-q%6Z!#9J9!'-q36!'-q:6!'-q?6!'-q'6Z!#9JpXfh!s|$!w&,!#9J7!0v&36!0v&:6!0v&?6!0v&'6Y!#9J~!#9J7h!#9J~!#9J$Y!#9JU!'1J%33O:f0!#4{;4Z!#4o=h!#4o/Z!#4oF!'1_/SB\!#4o>4I!#4oJ31!#4o&!;Xo1B\!#7\2!uY55z!uY>i!uY0[!uY2A]O3SB!<ER?4!#9{K32!u;+!;9x0B]!#6zFU!#6zw\!#6z+[!#6z'[!#6z'[!#6z'[!#6zv]!#6z~!#6zQ]fmp+06!'&K%6^!#6z9!'&K36!'&K:6!'&K?6!'&K'6^!#6zp\fl!s|$!w&,!#6z7!0cJ36!0cJ:6!0cJ?6!0cJ'6]!#6z~!#6z7l!#6z~!#6z$]!#6zU!'+|%3!'+|$!#4A46T!#4A=k!#4A/]!#6tF[!$w15!#4\76T!#4\K5!#4\&!;/2Bfl!u#0^!u#G\!u#0!#5T,!vI5t!vI,x!&]{:o!tP0!'&Q0B^!tS;!5z^/SB_O3!:Pj1!#f-&pO!$|@0!&uW0B`O4!4^1-9O2SBaO3SBb!#nc$f1!u1%!;xm7fm!t%0!'1K0B!,c::6!'/A/SBdO3!t2?n!t20`!whG!'+[/SBeO3SBfQ4<!t2&9!8r?%!7z#$5?Q7!+GW%w!#3&$2!~`%0i3T1epB013TSBgQAqQB_f0O6Q70g054\SBhQBb!8J_$!#mw$01!=C/$!s0%Q1L!t:$!w^7Q!<}#-1O3O1Q!<|z-!;Wg$Bi!:SA$!#O->3>!#O-+f1!vi,JQ1Lf3f2O3SBj!vu6u!vu0!5?2F6e!}`2!t8/4f!w1$!+'=6v!t80!&h]0B!0FN:6!5<{/SBmO3g055;SBnQ9r!s%&!x4$Q9rf0f5f!x2312U12w!x,'!'~@%f5f4O3SB!=+u5fw!tv0!&h<0Bq!tv;!&h<-BrO3SB!9AZ$!~O%4QBrO3Q!u'%!x}&!u'$1Lf0f7f1!u'@!2k2%f6f5O3SB!2^S6x!u'0!&gP0BvO4SBw!u-9!0J$-BxO3SBy!;{Z$x!t@$QBw!xP%1Lf7!t@0y!t@0!0Ke0BzO4SB{O3!%23%Lf8!sb0z!sb0!0H?0B|O4SB}!&Jc%!u\1{!s^0!0=s0B~O4SC!vs%!w:$9!ug9!0'J-C1O3SC!:b#$}QBi!|^/FO2SC3!}+CHO2SC4!}/'SC5f;!#7%:p+01!&,<171!u90C6O4QC4O3SC7pB112K!s+$L!#~f&012U!uS&8!uS9!0,Q-C8!wF$C2Q5p!}W+!sW3!/{&-C9!#4UG!wX0~!uE0!&FI0C:O4SC;!#5'2Q!s9$!#9e/GO2SC<!w2CIO2SC=!w2,>!#5>$!w2;A!w222!#521!sq%!w+/012w!uvR!%Hm0!5&_1SC?!us5?!us$!yp-C5!wa9!/i9-C@O3f!3SW$S!tv$yf:!8^M&!s8&Kf9!8^_'!#9y/2!s00!sd&0f2!8Gm%12!71K$!sZ&!u|%!s+$t!8cQ'4n2002!#4N$0102014112t!s7&00!yN$!zV$0QBe!#?j;oO1QB^O4Q7G!$/S+!w;$B!0?[$4UQ9rQBeO2!t}'!sp:mO1QBcO4Q6\!yL8!t/%!#BPApQB`!#7u:!'5Q/SCA!z#>6aO1Q22!{81:O2O3SC!;vu%f2QBf!#@k+B_!:&Y$!s4&gQAqQCA!#?9%QBhQCB!#?4IBiQ60!ux9t!#>L5BjQBm!s4,kQBs!#:4'9rQBoQBpQBy!#:W0x!#:W-BtQ!#9v'B{!vZ9!0\q-CCO3!#9F0{!#9F,B}!#8q/C0!#8D7|!|r0!&Un0CDO4!sV$!#8A%C9O3SCE!yM:~O1QC:O4QC<O3SCF!}8'>!#7\?70!xO'C=O3i3U4Hl2'pB113Ui3V3HqL!s3$V!#7N7C1!#7,$E!#7,%C@!s+$7!#5B@JO2SC!{'+SCH!#5B?71!tp+!|h%13U!ta'!|n$!ua-!wz9!/vT,!#4G+H!|K=p+07!/U~-CI!tm?3!|06L!|0%J!|0&0Q!#Ir<!wJ$!t;/K!#JI?!v/$!sU/L!|}6I!|}/J!|}'!#6\'!|}'yQ!|}2!u8-OO2SCM!}48:>!}49!tz8!%wS/!}R,!sR8!%u^/!}p3!sX8!-QD-CN!~901P!~9;!sj2!-RV$SCO!sY$!~-0CO!#DN8p+07!-Hd$SCP!#D7:p+07!%iM$!~W7p+07!-4F&!#C[,!u?$Q!wX8YO2SCR!wX9H!|[,S!~MAB!zl'!sZ%1!y+$112y!#Bf8!uT%CQ!#BE&PQ!#A|Rp+07!%]{$SCT!#>p4T!#Ae2ZO2!uZ9~!z41!uW;C!uW+~!uW3!#A9Tp+07!,qV$SCU!u35U!#@}$!w[,CS!y[&pB013Q!s+$R!#@\,!s8%S!#@\+!}J12!s00!sd&!#@\,3Rp!#A\,i3W2l!&Wg$Wi3X2x!s2%X!#@h80!#@h@CL!vs?2!#5:5K!$JP+!vy&CK!#@w,CL!#@w'!u@%U!s+$V!v+,!#Bz&!#Cb=K!s0,!s@'f9!#Cb'L!s~%i3Y2_H!s2$!$Ms$!#Ch__!#AD>`!u~'Ba!#Ck2e!#Ck-_!#CkBp!#h/%!ss$6t!#UO$XSCV!v}%!;1L&8p!/j7$!#E9-fGf1!;1P-!sC,!#po$!%[r/!#El%2SCW!8F^18!;#H,4Q1sQCW!;#E-!s|/!#qs+!t@0p!t@8pO1QB`O2SCXQ!;2X$!t+%X!t+6p!t+'!#pd<\!#pdw!0fg+6!0fg'6!0fg'6!0fg'6!0fgv6!0fg~!0fgQ6df!w,$!0fg%6!0fg96!0fg36!0fg:6!0fg?6!0fg'6!0fgp6cf!xH$e!w&,!#pd7!0fg36!0fg:6!0fg?6!0fg'6d!#pd~!#pd7s!#pd~!#pd$d!#pdU?!#pd%>!&PY'!#32'r!#327s!#k~1!6%>02SCY!#4c1<!#4c3Y!#3]5s!#3]'!t?3t!t?2f!t?3ZQ!;:k$!t'%Z!t'6t!sQ%!#4`<`!#4`w!0Rr+6!0Rr'6!0Rr'6!0Rr'6!0Rrv6!0Rr~!0RrQ6hfxp+06!0Rr%6!0Rr96!0Rr36!0Rr:6!0Rr?6!0Rr'6!0Rrp6gfw!s|$!w&,!#4`7!0Rr36!0Rr:6!0Rr?6!0Rr'6h!#4`~!#4`7w!#4`~!#4`$h!#4`U!:k>&B!#4`$!#31-vO1QBlO2!#401?!#402!sX,wO1QBqO2!#3;5w!#3;%!<if%!su,AO!;B_$!sn/yO1QBzO2SC[Q5q!%wZ%3f!s^/6gO2SC\p+031!<j~+!se%xO1QBvO2SC]Q1uQC\!t~'!tK3!#tU$!tK2zO1QB|O2SC^!tK/0Q3Ip+04F!t<%C[Q41!;4A1!%<r3i!#6Q$_!%Ex,C`!v8%!;44%MQC_O1SCa!#^3-bO2SCc!;49AC`QCb!%BcJC_QCa!%A@%CaO!%Eh>kO4SCdQCc!%Bm:j!uK%e!$&Q/C8O2SCfO2SCgO!%C'&CeO1SChQ!%EG'CfO1SCiO2SCjO2SCk!uZ9CeQC!<e#&ChO2SClQCgQCj!%EJSCfQCi!sp'i!%EJ+PO4SCmQCk!u[;k!u[%n!%EJ-CnO1SCo!%EJ$Cp!u2:nQCo!t@'oO2SCq!%EM060O4SCrQCp!%EM>aO2SCsO1SC!7vp${!tO$s!y6%u!%EM]7!&cU-2SCvO1SCw!t2-v!t2%!tZ+}QCMO2SCyO1SCz!sO-!s7${O2SC|!%E]<77!vg%}O1SC~!sd-}O1SD0O2SD1!8;pY7@O!%8-%D!%=A37!-MR$!%=A77!<ap&!$w~0SD3!8;vY!;jY4BE!s+$GQ68O3!8;v[;n!8;=1BL!8;a3!s+%8Y!8;g:!8;s@!si/X!siG!8~'t`!93{+8iO3SD4O3SD5Q5!;2Z'_!8;808O1SD!#6#$D7!7r5i!8nK$!t4%:O2SD8QD7O3SD9Q!;6?N!t3@D8Q6hQ8_!7s7~!7s7%!8:'/!tcA5!uW0SD:O!8:T~!8:T<!/r<$Sf!;5R-D;O2SD<Q1uf6f7!#Cs$s!s4%8!9#y&xQ11f7f8O3Q;u!#L[%4Df7O2SD=f<!sY&S!99''!t',>!9$F$!%&[v!;2U+I!#?S,7C!;2X-7DO1!$uQ,!$$V+F!sL/1UO1fJp+04Cp!24^%6P!%&g%!%#x$!7s]c!%$>xi3Z3Hqe!t/$Z!s+%Q1sQC]!$ee$!&g?3C^!&<`5z!#Db$!yW$j!xZ$0!:0x$D?f1!&<p3C8O3SD@O3!#Em3|O1QCD!vv/6!'Pe%s!%${0lO!>a%&!s_+O2O2SDA!#tu%TQ1xQD?!5$p6CCO3SDB!#p=$!sI9!#wA7!6>h/SDC!#t{$!sg%D?!ui%!$?iBpB013TQAqQD@!#uO,DA!$#N>}QD?!vI3!$43&C6O!:'{,1O!9Wz%!:'x'1O3!sX1!#Ug$!&BN9p+01B!$0}1!':H0DD!&BQ6!s^&!xr,!#vl&D!6gp$}!$@H$!wQ5L!#vi&!sO+4f3!sO7I!#vf&D?!s%&!w6$QD?!$>kC!t#&5f4!t#6!#BX7!5x4/!#wP&D?f4Q9p!tT+!w]%!tT%1}!$><C!tT&6f5!tTK!''C/!#x:'}f6!#o\64!w|$!s73NO2O4!#xf%}f7!s_75!s_35!s_-!#x|%}f8!sa76!sa36!tB/5p!#qW97!s]37!s]+!sX$!w1$9!w1$SDE!z^4J!z^2!&wd0DF!94r+DG!{F7K!sf2!&v'/O2SDH!|^,2!|^42!|^0K!|^&!t56L!t52!/QQ0DIO2SDJ!u{-;!#5>67;!#5>%SDK!t&1O2O2i3[3HivpB113[i3\4Hq1!$/5$\!#{h2D?f8!vp$f0QDEQ5p!#4f,sQDH!#8;&!u?%DJ!uy+!x/7;!x/3;!x/+SDL!vQ3QDL!vR0L!vR=M!vR2!&m?0!#=&-<!vL8<!#8d0!sy&!#J^%13[!v:'012wQ!y4+!x_-!ud7:!ud3:!ud-M!ud5M!y88!#Qt$<;!#V|67:!z7%N!#V|,DO!s~%<<!#V|%DNO1SDP!yZ/QO2SDR!8B/><>QDOQDQ!#T=JDNQD!=@J&DP!#V|>3<O4QD!=@`:7;!uH%S!$ZL5CP!#R1&DTO2SDUO!#Te&DSO1SDV!#W++DTO1SDWO2SDXO2SDY!ub9DSQDV!u+'VO2QDUQDX!#W%SDTQD!%t3&DW!#W%+aO4QDY!u`;<!u`%Z!#V~-DZO1SD[!#V~$D\!u+:ZQD[!t='[O!%uJ16AO4QD\!#Vx>rO2SD]O!8F/,D!3Cs$!#Vr]F!#Vr/D^!t+0^!t+'<!9h3/<!9h3A7H!vA%_!ss0!3/E$!#VOYQO!%lg87!5#h$!#VL8S!s[&SD`O2SDa!#J]-!%jm/7R!t,'!%je4!sl%!%je6!t-+O2QD`O!%jO8!sK&Q!%j@&DaQ1|QD`!%j897T!u&+beQDbQAxQAyQAzQA{Q!%hl%~QB3QB6QB7Q!%g#$B:QB;QB<QB=Q!%ej0A!%e6/DcQB@fB!%e&$Dd!%e_-F!sO1eQBBfG!sO&f!<EF0!%xI2!#WP$Sf1Q6=!#VwCg02nZSDg!#RW7D:!#W>F8aQ7]O3SDhQ5!<u9-7SD!=:8+Di!#S+N!uT,!#8o%<!<+j&:nf!#jn0f1Q:RO2SDj!9yD,3!#=I%kf!#9r&!#QW7!:&Z-7eO1!#;>+g!#:a-26O1fZ!8CJ%!#PS-PpB!%T69!#<I5oO!#<I0`!#<I;^!#<I7^!#?o'l!s|1O2O2!#PL$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!u&%Q!s+$!u<$!%TA5!#Ru~!#Ru,i3]4Hlv!%U{$]!s:$I!s2-J!s2'013[!s+$\!$7u,!#Nd&!$7u+Li3^1E!sO$^!$T^:3^f0f9f2!$7z/Y!t1%i3_1W!s1$_!sC$j!$7yLD?!#Ci%0QDC!#S\5{O1QB~!#S\/k!xS76k!xS+m!sb-!{&/!#Ap$B!$8N&D?QDC!$8N,!#Uy%[!sz-i!t88i!#Tn1y!t5%g0573p+06hp+03Hp+06gp!0MP$pQ!?@V'!#oB$1!?@Yrp+06dp+06cp+06bp+06ap+06`OCSDnp!2QY%6DQ!:F^+!s%~!s%~!s%~!s%~!s%~!s%J:XO1SDoO1SDpO1SDqO1SDrO1SDsO1SDtO1SDuO1O1SDvO1SDwO1SDxO1SDyO1SDzO1SD{!8oL8!s$~!s$~!s$~!s$+SD|QD|!#H%%D!=P;$D!<A99D|!sI$UQ1!=Pd%D~!s:&D~O<Q!#{s$!#yD$!#w~:CtQ!#w\BCwQCxQCzQ!#vM'C~Q!#usOD2Q!#tr0!:P/`!:#9%k!#no&!&:L:D}!:P#j!#hYxO4Q2Bg01OUSE0QDnO1!xh$e!xU$fQ;UQ1|!=&8'2!%cX3O:!?Q5$!#9#$1[QDnO4g058\!s;%6hp!/e]$!#;6/1!2mm%6lO1Q1_!s0+`!s0+a!s0&!#8Z$5SE!s0$Dg05:8Q1RQD@!t'<2!#<b1!#<]41NO2SE2p+01@Q:!%`f$!$MX7kO1QE2O4SE3QE3O3Q7!<Gl$}QE!+hL$!$N:$E3QD@O3e!#Qe%8HQ2DQCeQ2!#VX'E!8e}$Q8IQ1SQCh!#VP,E5O2SE6!|k9!<9f$8KQE4QE5!$-NKeQChQCl!tO'!$-F5lO4SE7QE6!u&&Cn!$-/0!th$8O2SE!:Bc%Co!#Uy+E8O1SE:O2SE;O2SE<!$'s>CqQE9QE!:icTE8QE!:ic&E:!#Uq+QO4SE=QE!:if:6lO2O2SE>!#Ut-E>O1SE?!#Ut$E@!u#9E>QE?!t@'?!#Ut31O4SEAQE@!#Uw>bO2SEBO1SECQ!#T#'EB!xY%D!#U}^!=>,0EEO1SE!:j,,E!9Fu$EGQ4v!:nf$EH!sD&:9O2SEI!#V+=8!vQ%JO1SEK!sz-J!sz%L!#V2ZA!#SQ&E!w&$!#V5/A!#V5=!=SV&!$,[1EN!90SN!&&lA!#Qp-!9-]AEO!t:$sf0!#s9$1!s;$P!#P[/!=pF$E!#7E$!#8;~!#8;]Q!~Q%!|L%!{1;ECQ!zgCEFQEGQEHQ!yk+EKQ!y<PEMQ!x;m!<rY$7^!x;H!x8%!$&1$2!{\$RQER!xD'Q!x/~!x/g1sQDmQE2O2eO<O7!#<k+!#;L2E1O4g05;!$?;$p!;i5%6ip!0Wr$op!+=Y%6DO7Q!&cw$WO1g05=@!si$p!;oM%!sb$1X!,_]$p+01FQ!#>X$1sQ1ef0O2!:?W$1SQ1e!&Fi%!#>d3!t6%9Q1!0=m'd!u,&Y!s\$h!&gv%0O2p,8Hcl!,a6-6lp!;fd%!td$1Y!tZ&!?e=$p!&iI%6AO;!?fz/!s[$Q1!&Hz%pO5p,6L_csub!s~'m!sD,!s,$C6p+06B!#9M/C4O2SES!$EV7n!#63$T!#=~-!#jw+ESO1SE!#jw$MQETO1SEW!#>6-XO2SE!#j|9ESQE!#j|&EVO2QEUQE!#j|KETQE!#js&EW!#mh?0O4SEZQE!#k1:6o!u[%!%Vo0CKO2SE\O2SE]!ug,[O1SE!=DH,E\O1SE_O2SE`O2SEa!ub:[QE!=Ny&E^O2QE]QE`!#>mT\QE_!sm'_!#>m+UO4SEbQEa!#mc:0!uX%!9YP/EcO1SE!9YP%E!9YP9EcQE!9YP&EdO2SE!9YP165O4SEgQEe!#>p>fO2SEhO1SEi!#<h,h!y;%j!#>pICNO2SEkO1SEl!sl-!+^[$EmQ4v!97z$En!sD&<<O2SEo!#>R+DZO1SEp!sE&D[O2SEq!#>6ZE!#>6'r!#>63E!#>6=G!#>69s!#8y/EOQ!#<k$1PO!=Nk-!#<^~!#<^Y!|i$!z=%!xw;EiQ!xUCElQEmQEnQ!ww+EpQ!wdPErQ!vc21!9KHb!&IZD!;'t'!;'@J!z9%;!#l,0f!;&c+7KO2SEtp!67n$!sh$!xh~!xh~!xh~!xhI!:#eV!<Vq-!$FuE?!xkJ!s+$!:#8&:QQ1sQDjQ8B!#q{6f0QEt!&G?%6WO!:#-i!#YPy!#?v3!#?X+C6!-Y|$:0!#Xu%mp,1Pg00F^SEug00H2SEv!{[&!%`r$1Q1{Q1O!w;$O3SEwO!+Je$3=!vY&2fQ:h!#Bk%lQ2:!#lL$i3`1cpB013`SEx!su$O3Q1i!#B^%\!&K+&3O4p+06F!ta,!tx%EuQ!tW+4Q!tD2!sw%5O3Q:]!s_+1_!s_46!s_&SEy!sb26O3g05>!:V@%71!sf-yf1Q1=!#EA$!s8$3|Q1<f0O2SEzO2Q1|QEzQ1!<Rb$!']N&!tE07!t~'!,P'%!$c&'!sT88!sT-!vn&!tG02O2SE{!tG&{!tG&!#z9$O!$cM+!#x>-8O2SE|!#Cz-}g05@FSE~!sE%!+[/&!t5/1O2SF!#G}$QF0!uV'E}!t6&,7Hclkeep!yj&75p!910%74p!/_n$!#GD+!tZ-!1?40F1f2p+01Pf7f0QAqO>i3a3Hxw!{u$!&fz$ai3b2x!$A@$bg05Aa!wh2!vd,y!w$$4eO7f0O4i3c3HPr!s_$ci3d3HP!',l$d!9Ug$n20!$m/&12!s/&!zP,[!zP'2O4p,6Hclacc!|O'op!:]D%6n!z|$!uc-DDp+06ep!#sW%1Jp+06C!#IC0GO2SF2Q2DQEc!#I+,F3!#D#'F2O1SF4Q1SQEd!vO/5O2SF!#`49F2QF4!#D7%F4O2QF3QF!#`<K!#Du$Ef!#Ht=2O4SF7QF6!#FB:!$A<$F8!#Ht0IO2SF9O2SF:!uW,8O1SF;!#Ht+F9O1SF<O2SF=O2SF>!uZ:8QF;!uZ';O2QF:QF=!#HtSF9QF!9V2&F<!#Ht+WO4SF?QF>!uX;!{d$SF@!#Ht-F@O1SFA!#Ht$FB!u/:@QFA!t@'A!#`c37O4SFCQFB!#Hq>hO2SFDO1SFE!#H'+FD!y0%F!#HqCDTO1SFG!#@n&WO2SFH!#_n63V!u\%IO1SF!;K3,F!;K3$FK!#`Q=>!sa%LO1SFM!sa-L!sa%N!#IAZ!#Ha&SFO!#IA3!=g;=7!=g;8SFP!#?r/:gQ:if0p+07!4zn$!#C]~!#C]d!#Uw$!}A%!zm%!yR;FEQ!y0CFGQFHQFJQ!xF+FMQ!woPFOQ!vn1!$a>9!$jp&8S!:WdG?!$i}'<A!9\W0!=Ug<!s<0!9]z$!sa1O!:X'e!<uKm!$:#';PO3Q8cO3SFQ!$gdI!:y9\!:#/+<F!$glP!tk+!9[]~Q11Q;FQ1|!;6D%Q1sQ:lQ1uQ8j!<rj,D=f!;6Y+4Q<LO!<s<&6f7O2SFR!sS&!~X/!s+2!9[4X7K!$fV&!<r6$7>O1p+07?!#@w+MO2SFS!#?'%6Wp+06Yp+06!=Sy&!#36$!#f^~!#f^_!#EN,f0O2SFT!#e6&!#CY3!+qD/O!#eN:FOB!:wH'!#Ie$QDDO4g05C7p+070p!:xT%6op!0Y&$!#B1&p!#E&%6Fp!'Oc%6E!to&!td+t!tD:Ap+06@O>Q!&h1$]!sv+!$\S%!%+V-72O2SFUQ5rQ!:g[,p+04CQFU!%#7$6!%-S-LO2SFV!$R/$!>O\&FV!>O\05Da!sV%!<uJ>6o!%;Rv76!%;R'75!%;R&!s0%O!s0+P!s0&!%;Rs77!%;R~!%;RP77p!'hv%7!1:X%78!%;U87!1:X37!1:X:7!1:X?7!1:X'78!%;Uo76!#n%&78!w0,!%;X6!wH%!uB07!uB;7!uB@7!uB+7!%;X~!%;X6!uc$!%;[~!t1$77!%;[U!1=7%3M!7j,0Lp!;UF%!&vWAcp!?'3&!1r3<7!1}@'F!4?#;7!1qO,!s`,1!0+P&2Sp+0!~O$2Kp+02Gp+02Cp+02?p+02!1r\&F!4?P-6!1}i37!7^u97!7^u@7!1~$&!#;B$Xp!'y{0p+01k!&vZ$gQ8yp+01!<ux%1_!&v`-SFXQ2RQ1!01431Q!=$8+5F;O2SFY!w/4ep!?/A&!1a'<76!w/+Z!,OW/F[!w207!#L4$!1ut31!<xy$F!t0'E}O2SF^!tj+GUO2SF_!v}%2Ip+02Ep+02Ap!?[,$!wJ%ZO2SF`!wM%!wH4!#UW%!18X+!u421lQ1:O1SFbO2SFcO2QF^!wU3!u5&!0q{0Fc!uh/p+06Zp!&~2'p+021p!&}90g05I1SFef0O!?wW%!@f9$0!t`3]!#47,1_!s0+!#3Z4g05JLSFfp+06kQF]O2O!/i?$g05KiSFg!$uX$!$sOK22O2O!$vp$p!0=~$!tv$g05M;SFh!#?l%!s=%3:!u2$O2SFi!#@N&!~E$!0M\&z!~/$g05NMSFjQ!=+r,!~X1FX!sO$fU!=+v3!~]7dp!&|,&\!zT=!1}j'F!3^&;!y-%!zN4!='~'Tp!?Di&Lp!?P;&Dp!?^~&!;@I&F!3^S-6!{E4!#3j-!~]07!~]A6!~]'Z!~b'!+%^-p+01l!~]%h!~]&d!~]&`!~],!=,:2!vk7!~A/F[QF\QF]p+02Up+02Qp+02Mp!}-7!|{'p+06]QFa!|A&Fdp+06[!{q<!u&%i!u&&e!u&&a!u&,Q2RQ!='V$!#4e<!#4X5hp!y/+!y&=!7:W'F!0gw;7:!y&8!$;L$F!/yd&DFO2SFnQ!#4E'!y73!y2'!0hP'!y,4!7;;-!ts4!#47$oO2QFn!y/3:!yf12UQFo!#442!x0$<p!yJ6!yH%!#4/@9!#4/-:!#4/':!#4/'!+}M'!s0$!#4&$nQFm!#4&'Q!#3}>9!#3}29!#3}4d!#3}%Q!#3x'!s8%!#3n:SFpf0!$`n%[g05Oi!#JY-2!;K:&p,1P!#5F0!,Im0!'5^'46p+03cp+03OQE|!xx-GO1!#7AJ!#79$!{P$!|u5p!|rK!|o&!|fB!|T$f^f2fGp+06Bp!#O$'!$IU&y!${J75!#=A$q!#jj-rO!$If${Q!$4h$FqO1SFs!#jj-tO2SFu!$Ik9yQC!:BB&C{O2QFrQFt!#h6JFqQFs!#fk&s!$4h?7O4QFu!#h=:6!uP%vQ!'r7B7!>RE0FwO2SFxO!#hq'vO1SF!:gG,FwO1SFzO2SF{O2SF|!#i+9vQF!;b8&FyO2QFxQF{!#k5TwQFz!sm'z!#k5+\O4QF|!xK'}!#js'D!=rg%F!$ZK9C}!sI$!sv$D0!#jk3<O4QF}!#jh>mO2SF!>v]/F!>v]$!$LGNCT!w5'G0!sq/G!;cH$!:Sd$!#jH<C!xJ$G1!sa01!sa$!#jBYLO!$zy9!=e3%!#j?7NO!#j?6!#fLB!:g33;5!%QrH;C!:zx6!>==8!sO';Yf5!>=8%!%P^p6H!%P^$G2!:BH$!>;}'!#eQB!>;MD!;uuD!$4$E!>to+G3!taD\!%P<{7a!:zr0!sM;`!'UQDEQ7!<:j0!%PYg!;Ph;!%P>$3!#Ez-!;1_$|!>Pa%!#gd'!|F$!;wQ'!;b6$G!$}@&5!;AT$6O2Q8lQ!%PO'8O2f;O2SG5Q2fQ;uQ1|f7Q5;O!#hB@!#hTT!#hN3PO!$~1,RO2!'F^/!#=}'aO1fWp!'KV%4=p+04Ip!3=/%6\!#hW%!#h9$!#hW~!#hW]f:fZOe!=Fy51D!'QH,3NQ9:!#Y|5RO1O2!#HQPfp!=Ud&!2,4<77!#HQ&G!36i;78!#HQ7!#@'$G!2y?&F!s4$8!#HQ+Jp!?wr&Bp+02!2,e&G6!#HQ;7!#HQ:7!#HQ&G9O2QG!=MO2!to/!uZ&G9!#HQ2[p!+BK0p!+8r0!#HQA7!#HQ-8!#E?'8!#E?'!#dR/!#HQ%lQG7!#HQH!%IB7!#HQ1b!#HQ3b!#HQ?f0O5Q!=EI,O!yl6SO1!yjQgp!#`}'!yj=!23x'G!+kk;!#N,-!yj-!$&s$G;!t&,!~x+!2<>/O2SG<!z%,!#aD2!z%':!z%<8!z%;8!z%+=O2QG!=L/2!#P51!z%$=!z%3\p!+Ej0p!#aW'p+01g!z%B8!z%/9!z%+9!z%+!,Kb'!#QQ$!z%$mQG;!z%I8!z%38!z%5c!z%4c!#OT@G>!<C%$Q2!=H,/!z11G>f1!=@5,!z;%!A5j%O2!sa2P!#\~0p!:@0$!sa'TO!:<#E73!#t9w:!#t9+9!#t9'9!#t9'9!#t9'9!#t9v;!#t9~!#t9Q;p!+^6%7!1h0%7<!#t99!1h037!1h0:7!1h0?7!1h0'7<!#t9p:p!#}#%7<!w0,!#t97;!uB4;!uB;;!uB@;!uB+;!#t9~!#t9:K!#t9~!#t9$;!#t9UVQ!:;3$f!=Ox/R!#:[0!#:QNjp!#AB'!#:Q<!2#`'G!+h\;7<!#:Q7!$=c$G!#b@&DIO2SGA!#::+Np!#AB0!#::&?!#::;;!#:::;!#::'BO2QG!=YI2!to/!#::&B!#::2!tb$!+T/,p!#AB0!#::A;!#::-<!#::'<!#::'!}V0!#::$70QG@!#::H;O1QDK!#:#,f!#:#3f!#A&@!=WE-!:Yz$Lf!#l_$!8f0%p+03T!#H18!:Z,$!yrPlp!#ia'!yr=!1qe'G!+Wp;7>!yr8N!yr%D!t&,!#AE'?!#AE2E!z1,!#p12!z1'C!z1<=!z1;=!z1+FO2QGE!z13>!z15F!z13ap!#qY'p!#ix5!z1B=!z1/>!z1+>!z1+!,Wx'!s0$!z1%2QGD!z1I=!#AE2=!#AE4h!zD4h!zDA6f5!8b04!ylMmp!=i~&e!yl=!1my'GG!yl<?!yl8O!yl%H!yl6!,So1SGI!yl,!#j62!yl'G!yl<>!yl;>!yl+JO2QGI!yl3?!yl5J!yl3bp!#k^'p!#kF5!ylB>!yl/?!yl+?!yl+?!yl+?!yl+3QGH!ylI>!yl3>!yl5i!yl4i!yl:SGK!#O9'!=G9/U!#4w8!6Wk$9>f7!8_';GK!sn/V!sn9Z!sn'8!8_=E78!#H<w!1lC+7!1lC'7!1lC'7!1lC'7!1lCv7!1lC~!1lCQ7@p!#^<%7!,V_%7!1lF97!,V_37!,V_:7!,V_?7!,V_'7!1lFp7?p!,Ai%7A!w0,!#H<7!1lI37!1lI:7!1lI?7!1lI'7@!#H<~!#H<:!,X~~!,X~$7@!#H<U[Q36f8!#H<$!~w$!#:DLop!=s,&!1b@<7!1la'G!8ta;7A!#:D7!=RO$GM!#:D5B!#:D2N!#:D+!$=y2!#:D&L!#:D;@!#:D:@!#:D'OO2QGN!#:D2A!#:D4O!#:D2dp!$?I0p!,911!#:D@@!#:D-A!#:D'A!#:D'!}W0!#:D%5QGM!#:DH@!#:D2@!#:D4k!#:D3k!#:D9!#9G-X!#9G8\!#9G&:!8[^&!z,52!z,9!=S^$!#H>$!z,=!1iG'GP!z,<B!z,8R!z,%Q!z,6C!z,3R!z,,!$9I2!z,'P!z,<A!z,;A!z,+SO2QGR!z,3B!z,5S!z,3ep!$:q0p!,<<1!z,AA!z,/B!z,+B!z,+!,jX'!s0$!z,%6QGQ!z,IA!z,3A!z,5l!z,4l!z,FY!z,9!%}]$=]f;!8;m=7<!#@Fw!1fl+7!1fl'7!1fl'7!1fl'7!1flv7!1fl~!1flQ7Dp!-]F%7!,aV%7!1fo97!,aV37!,aV:7!,aV?7!,aV'7!1fop7Cp!,DO%7E!w0,!#@F7!1fr37!1fr:7!1fr?7!1fr'7D!#@F~!#@F:!,cu~!,cu$7D!#@FU_Q36f<!-$v'!#9904!#9992p!=J>&!1\}<7!1g5'G!3%e;7D!#997T!#99$U!#995E!#992V!#99+Vp!@e;&!#aa$!#99&T!#99;C!#99:C!#99'WO2QGV!#992D!#994W!#992gp!#}M0p!,?J1!#99@C!#99-D!#99'D!#99'!{50!#99%8QGU!#99HC!#992C!#994n!#993n!#99E\!#998!61w%!ym%O2f>!89W%!z/16!z/:4!#@G+!z/=!,ha'G!2sn;7F!z/8V!z/%Y!z/6G!z/3Z!z/,!+Pr$p!#@G'!z/'X!z/<E!z/;E!z/+[O2QGZ!z/3F!z/5[!z/3ip!$T:5p!#@G'!z/BE!z//F!z/+F!z/+!,uK'!s0$!z/%:QGY!z/IE!z/3E!z/420!z/3!s8&!z/3!#?i<@!#?iw!1a&+7!1a&'7!1a&'7!1a&'7!1a&v7!1a&~!1a&Q7Hp!+^>%7!,h|%7!1a,97!,h|37!,h|:7!,h|?7!,h|'7!1a,p7Gp!,]?%7I!w0,!#?i7!1a037!1a0:7!1a0?7!1a0'7H!#?i~!#?i:!,kC~!,kC$7H!#?iUcQ36f@O:f1!#8Z/8!#8Z96!#?h+!#8Z<!,k;'G\!#8Z;H!#8Z7X!#8Z$]!#8Z5!,jJ1SG^!#8Z+Zp!#?h0!#8Z&\!#8Z;G!#8Z:G!#8Z'_O2QG!$k73H!#8Z4_!#8Z2kp!$>75p!,OT+!#8Z@G!#8Z-H!#8Z'H!#8Z'!{/0!#8Z%<QG]!#8ZHG!#8Z2G!#8Z42!#8Z32!#8Z1!y@,9!y@:7p!=iL%2!,mq<7!,mq'G`!y@<I!y@8Y!y@%a!y@6!>i'2Gb!y@,[p+02Wp!#_I'!y@'`!y@<H!y@;H!y@+cO2QGb!y@3I!y@5!$qN3lp!$wl:p+027QFef1!y@11!tP2!y@+I!y@+I!y@+!#7e/!y@&=QGa!y@IH!y@3H!y@53!>fs$!y@-!s8%!$q:$!%2]+!#>s;D!#>sw!1Zf+7!1Zf'7!1Zf'7!1Zf'7!1Zfv7!1Zf~!1ZfQ7Lp!+v8%7!,j,%7!1Zi97!,j,37!,j,:7!,j,?7!,j,'7!1Zip7Kp!,u9%7M!w0,!#>s7!1Zl37!1Zl:7!1Zl?7!1Zl'7L!#>s~!#>s:\!#>s~!#>s$L!#>sUgQ36fD!/Tb&2Rf;!#8S9!sT$5p!>pA,!#8S5!1XM'G!9#q;7K!#8S7[!#6a0!#8P'!>l82Ge!#8P+]p!?oR&!$oN$!#8P&d!#8P;J!#8P:J!#8P'fO2QGe!#8P2K!#8P4f!#8P2np!$pv:p+029QFef3OS!1\N'!w,9:!#By+!w,=!,pL'G!5tg;7L!w,8\!u>1FS!v{1h!v{,^p!#Bl0!v{'g!v{<K!v{;K!v{+iO2QG!>If27L!v{5i!v{3op!$?a5p!#Bl'QFef4OSSGjQ2!>vU/e!#Y=8!&V|$9>fG!;%M%QQ1Rf!=fT,!#5Q$!#=$&N!#=$'N!#=$'!,{:'!s0$!#=$$B!w74^!vy%O5O4SGk!#=>BM!#=>2M!#=>48f6!#=>1!s8%!#=>$!:Z@%SGl!#=A>I!#=AwP!#=A+O!#=A'O!#=A'O!#=A'O!#=AvQ!#=A~!#=AQQp!,qX%7!1Uh%7R!#=A9!1Uh37!1Uh:7!1Uh?7!1Uh'7R!#=ApPp!,6t%7!w0-!#=A7!7NK37!7NK:7!7NK?7!7NK'7Q!#=A~!#=A:a!#=A~!#=A$Q!#=AUlQ36fIO:SGm!$n[$i3e4HA3!1W;$ei3f3ms!'{j$!$\h/d!#5Y8!?,7,QGjO2fF!#5a-5!#43,L!#5a-M!#5a'M!#5a'!#DU/!#5a%!7al31]!#5a+!#5^BL!#5^2L!#5^47f5!#5^1!s8%!#5^$5O!#R=,GkQGlQGmf0!uT&8!t%-O!uT/P!uT+P!uT+P!uT+P!uT+!7AF31`!uTMP!uT3P!uT5;f9!uT2!s8%!uT%9!uR,!t7?Q!t73Q!t75<f:!t72!s8%!t7%:O!#OY?!,6>w7!,6>+7!,6>'7!,6>'7!,6>'7!,6>v7!,6>~!,6>Q7Up!-'u%7!,6A%7!,6A97!,6A37!,6A:7!,6A?7!,6A'7!,6Ap7Tp!%:Y%7V!w0,!#9>7!,6D37!,6D:7!,6D?7!,6D'7U!#9>~!#9>:e!#9>~!#9>$!,6GU40Q36f!46=$!#3C>S!#3C2S!#3C4>f<!#3C1?f=!#3C'=!#4R'!sD'@f>!sD+>!#3_>!,0Sw7!,0S+7!,0S'7!,0S'7!,0S'7!,0Sv7!,0S~!,0SQ7Yp!$~g%7!,0V%7!,0V97Z!}C4Z!}C;!,0V?!s]%a!s0&!#3_nXp!%G?%7Z!w0,!#3_7!,0Y37!,0Y:7!,0Y?7!,0Y'7Y!#3_~!#3_:i!#3_~!#3_$!,0\U44Q36f!3zq$!~P+Bf@!~P+AO2Q!+=4142p+02!%@v-YO1Q!$l/$Bfj!+=:4!w:'!+-V3!sb,O2SGn!'zQ042!'zQ2Gn!'zA4!t&+!#B<+!tI3Z!tI;Z!tI+o!tI23!tI4o!tI9Z!tI'!#5m<V!#5mw!15++7!15+'7!15+'7!15+'7!15+v7!15+~!15+Q7^p!%-X%7!15/%7!15/97!15/37!15/:7!15/?7!15/'7!15/p7]p!$u[%7_!w0,!#5m7!,1e37!,1e:7!,1e?7!,1e'7^!#5m~!#5m:n!#5m~!#5m$^!#5mU9Q!C29'!#3U2\!#3U:]!#3U'p!#3U16!#3U3p!#3U8!#Su&!t-'D!@V[147!sp3Dl!sp9!#cJ%!#4E<Z!#4Ew!1-g+7!1-g'7!1-g'7!1-g'7!1-gv7!1-g~!1-gQ7bp!$_G%7!1-j%7!1-j97!1-j37!1-j:7!1-j?7!1-j'7!1-jp7ap!%'#%7c!w0,!#4E7!1-m37!1-m:7!1-m?7!1-m'7b!#4E~!#4E922!#4E~!#4E$b!#4EU=Q!C>p'!#4+2!+ZA%!+=N149!+=N;!xG$!s['!#3J7a!#3J$g05QD!#3>$!uM'!,u__2AFp!,udV1!%e=523!#yp/!1+D0G!,1O:7!;\R/SGrp!8vB&@p+02Mf!'k#,!zH$!#F[$Cg05R`SGsQ!'7@:23!#T/1!s7$GqO2O4!#T^6b!#T^2!t;%O2O4SG!@aQ&!t::!sc9!'pJ%GtO3SGuQ70O2Q:fQ!s1$Q4UQ1}QGtO2!'vi$q!s5%!'t13GrO3O3efs!6Yc$!%j'94!'fW$Gv!%lr7a!sC%w!%lr,G!%iv+GvO1SG!%iv$MQGwO1SGz!x%/{O2SG!%i{9GvQG!%i{&GyO2QGxQG!%i{KGwQG!%ir&GzO!%lz>cO4SG}QG|!%l}:b!u[%!@QQD7c!%l}/H0O2SH1!v,,~O1SH2Q!%l}'H0O1SH!sQ$4O2SH5!v$:~QH!>en&H2O2SH6QH1QH4!%m$SH0QH!?La&H3!%m$'5HO4SH7QH5!uy;c!uy$H8!&Y7-H8O1SH9!%mJ$H!=3X9H8QH!?#b&H9O2SH;!%mM1hO4SH<QH:!%mP=p+01ZO2SH=O1SH!-Ug&4MQH!0Tt$H?Q!':z]m!w|1@O1SHA!t2-@!t2%B!%mf64GO2SHCO2SHDO1SH!&[%,H!&[%$HF!%nL=!'%W$HGO1SHH!sa-!&4G$HI!%nRY88O!&Yn%H!%n<%!sB1!%nU:8:O!&Yn7HK!'L&l!=Q?$7]!'L&B!-R:$2!-_=2!%d[~!%d[X^Q!#3D$!|O%!{1;H>Q!zdCHAQHBQHEQ!yI+HHQ!xrPHJQ!wq3!~t%!=x<T!A}{J!%r9'kO!>#G]5!B4o$Sf!'Tu$!=ws:!#>z-+05?!&wj~!&wjeT!-5p~!-5p0!#@l-fKODg05S:Q1R!#m\<c!#??2c!#R8&HL!#m_%SHMp+02NfLQ1[!'ed/7cO1!'edu7]p+07\p+07[p+07Zp+07YOCSHNfhf?f;Q:]!#F`'Q1[Q4MQE0QHNO1O1SHO!'o=/!-ot$HPQ1sQHL!C|o$HQO2Q5?QGsQHPQHQ!#A':!'}z$HRQ2DQG~!#@l,HS!#;F+RO1SHTQ1SQH!#Eg-HUO2SHV!#;V9RQHT!#;V&TO2QHSQHU!#@dK~QH2QH6!#@\=dO4QHV!uN&H8!#@BDd!#;D0WO2SH!?0w%H!?>j,HWO1SHYO2SHZO2SH[!#>->H;QHXQH!Af7THWQH!Af7&HY!#@/+IO4QH!Af::7d!wt%\!#@+/\O1SH]!#@+%^!t|:\QH!BF0&H]O2SH_!#@+1iO4QH^!#@%A!yp$`O!&,$,H!$r+$!#?{]n!w]1!Af\/Ha!t+'!zw4HO2SHbO2SHc!sX0!AfV%!#?o:8!'?n$Hd!s[0!?>H$!#?iY9O!&/=889!#?f=;O!&/=O!>&~4Sf1Q7Y!&--D!>g3a!'O[%[!&-7k!>Vw<!>{]O!>Ese!>{]3:m!&'9&7ff3O2Q!A@X$6R!>{7$sQ:o!>ENV!&&<&!&AX,!xu+=O1p+05@p!$nD%7I!>{3p!#>-y3QAqO4g05TYSHeQHMQ1[QHOO3e!'hx&!#<8$HN!sL$V3p+02OfM!#=;<d!#=;2d!#=;'f!#=;'gfgf@f<!#;b0uQ1!D6,4!?781!?vA4!=e/$X!'qW@!s$'SHh!t3-EQ<D!s@,iO2SHj!sE$7O1SHkO2SHl!u?1!#9[%fQHjO2!#=-$!#<}9=!#4L$mQ2DQH8!#<}-n!#8?+mO1SHoQ1SQH9!#<}-pO2SHq!#8O9mQH!+lA&HoO2QHnQHp!#:UJ!#;3'!#<}<eO4QHq!#<}&\!#<}De!#8F0rO2SHs!vH&]!#<},rO1SHtO2SHuO2SHv!#;#>H_QHsQHu!#<}TrQHt!v='t!#<}+JO4QHv!#<}:e!wt%w!#<}/wO1SHx!#<}%!B>h9HwQHx!t='xO!&DO2jO4QHy!#<zA\O2SH!Anu/Hz!#<zbo!wZ1!AoF/H{!#<z;I!u~%|!sU0|!#<wA!$ZN$H!+Af/H}!#<w^:!#<w::!#<w=<!s[&SH~O2SI!#7w/!+A1/!#=I'!+A15!sl%!+A16!t-+O2QH~!+A19!sK&!+A1'I0Q1|QH~!s_'!+A118=!u&'I1eQI1!+A1^DcQB@Q!+@q,DeQBBQ!+@Y+!'QsS!+@A9!#=gE!?VE'!#T8A!A:mO!@/g3!#8C+SI2O!#8D=O1SI3O2SI4!+Au2I5!#@6'!udW!#VI%j!uC,HhO!B'/&HiO2O3SI6!s6'kO!&It%!'pU,!vjEI6!&FE,!'UmD!#<=$ER!#pH'I!@9|$2SI7!sC&Hl!#AT+!#:g%!#A,-!$~t-8NO1f\O!'9Z4!+BvB!#<#-8!%%L%!#rB08!$~_&!tQ&!+B>$!+B8d!-oSW!#B<^!+B6<QAq!$T/$!#@r-BU!y0$SI8!y$$!#?F9I!<Vc$5?O2eQHeQHgQ!sW%3eO7Q1bfMO1!'m542Q!'m50!sH2fP!'mT2fg!se0S!sF'g01nl!sa0S!sa1f1g05WU!#ZM?i!#D82!+AG&SI9!#D8&I:p+02TfRQ!3hi%fQ1gf1O1Q!DWu+I;f0fE!#DZ0!#DW7!?TZ4!sG$!~{E<Q4MQ:VO1SI=O2SI>!u'1O2SI?!|Z$9QI<O2SI@O2SIAQ5?Q:UQIA!tg,I<!/9a$IB!si5CQI@O2g05Y4QI?QI@Q!s9$Q4!>$%;<0QI>QIBQ4VQ!#LN+!s%+!>#ZH<1QI<QI!'Jd&I<O2QI=Q1wQ!=~{M<3Q:VQ1!BW|&1wO2O<O!u[2!xY2!sQ$!u}3O<g05Y\!ut$@Q4Up-0!v5$O3O!'Nl:4!B%B$ID!#wv7h!sC%E!#H1,IF!#CK'IDO1SIGQ!#wv$IEO1SIH!#H9,IIO2SI!AET9IDQIG!vU'GO2QIFQII!#EiJIEQI!/Yl&IH!#wv?jO4SIKQIJ!#Ev:!,<i$IL!#H[D!+wg-2SIMO2SIN!v,,LO1SIO!#Hc+IMO1SIPO2SIQO2SI!+e@9ILQI!B~B&IOO2SISQINQIQ!#HnSIMQI!+eT&IP!#Hn+OO4SITQI!+eD;!,=?$IU!#Hq-IUO1SIV!#Hq$IW!u2:UQI!'xj&IVO2SIX!#Ht1oO4SIYQIW!#HwAaO2SIZO1SI!/Y4,I!/Y4$I!/Y4^84!w|1]O1SI^!t2-]!t2%_!#I'7NO2SI`O2SIaO1SIb!s^-a!s^%c!#I4=!&lh$IdO1SIe!sa-!s7$fO2SIg!#I=Z?!#F\'hQ!#I@2?!#I@=!+4t'IiO2SI!/RS/SIk!#IC0@!#IC=A!#IC;A!#IC+Ii!#IC:A!#IC1jQ1|QIi!#IC:!,<x&SIleQIl!#IC~!#ICT!#FhhaQ!#98%SImQ8c!#FMVm!#FMO!#F3'IB!#F3,I<!#F3?SO1fa!#F3U!#=K-!AU>%!#F32!$rZ&!tQ&!#F3~!#F3~!#F3=O4!#F55eQI=!#F&/!+^0'I9Q1e!#F&0I:Q1eQ!#u>$I;O1O1O3eO9O4i3g3HsgpB013gi3h2!s2&h!'i^6!?F$$!#F@2O!#F@2Q!'rt,2Qp!'pX2h!'q98h!'r2&fP!'N$&iO4fe!sq,S!sq4j!sq9k!'r+,f!s\5l!'r%&In!s_2lO3g05ZB!#Gj?j!#Gj2j!#Gj'o!#Gj'pp+02U!tK&Inf1fF!'P$%!$?&-!-EP0IqQ11QHe!tI=!+O127!+dh'Ir!tI+!'T#&!$CT$3!#Hs-!t\%q!yM0j!yM+op!Dg^$It!yQ$p!6W`$!s^$+07^!'WU%!9=/%!$D$-7i!$D$+!B%'14Dp!%81%7_p!$Y8&TQ!>y7%C!#?1-Q3FQ1qQ!Dym,p+07!$XS%4!uG+wp+04b!sb-4DO2!#|\$6!B&+07_O2SIu!$SF+!$X:$!u<$!/o_$I!AzL14DO!Awz4I!AzL17_!sF$!#B8%qQ!Awz24!CdA%4!tD,b!tD&!8vY$2!ss&pp!$=m&!#65,!A|U,!$bA-!+pI%!uA/`!s{&_!uA%w!uA2E!uA7!Az=17`!uA7HC!u52c!t8&b!t8%x!u81c!u8=SIy!z:1!{c/!-F'0!zQ/m!#8667m!{R&!zd%O2!$X~'!vd%!v:&Ix!u~2H!u~+SIz!v%-x!v%2c!xDBJ!xD4f!v5&e!v5%{!v51f!v5=!x50d!sl&!$,?$I|!u52I!x57|!u22d!u2BK!u24g!tD&!CA2$I}!u21g!u2;SI~!x?<83!x?;81!#=O71!x?6sQI{!ux2K!ux7}!ux2!0'N$J0!u{3I`!uo2j!uo&!#UW$J1!uo1j!uo;!#<j-p+07h!sm&g!sm%2!t]2h!wWBOO2SJ3!ti2k!sz&j!#3+4k!tf9SJ4!wU=7!wU<5!wU85!#9B&J5!wX-!t,%J1!uW2j!uWBRO2SJ6!uW2!B:+%!~>%!uW1n!uW9!#Dr/8!$R|'J!t#2l!t#&!1dS$!sX0!u_6!&qw&!s`$!u>$!#R>-J6O2SJ7!#X#68!+[j$J!#y2-J!'+e%4MQJ7O1SJ:!#X#%J8O1SJ;!#=v,J<O2SJ!>VH9J7QJ!+`y&J:O2QJ9QJ<!#TzJJ8QJ!+$i&J;!#X#>4:O4QJ=!#U%98!BV[$J>!#W|C8:!#R~/J?O2SJ@!v&,>O1SJA!#W|+J?O1SJBO2SJCO2SJD!u}:>QJ!+$y&JAO2QJ@QJC!#WySJ?QJ!>^Z&JB!#Wy+_O4QJD!us;!,@^$JE!#Wv-JEO1SJF!#Wv$J!A}U9JEQJF!t='F!#yi27?O4QJG!#Wp@2!y8$!wy$!#UF&J!%gw$!#Wj]!B$30JI!t+0I!t+'!#Wd3^!u~%J!sU0JO1SJK!#yl?F!s^%L!s^0!#Ns$!#WUYOO!#yl9!/Zp$!#WR8!,<T&SJMO2SJN!#yl<P!#WO=Q!#WO;Q!#WO+JM!#WO:Q!#WO0JNQ1|QJM!#WO:!,=Q&SJOeQJO!#WOz!,dS?!s%+JQ5P!/y<+!,n&+4Q11QDrO2SJPO3SJQ!/y^/DqO2SJR!s\'J!se37U!,ni%SJS!,nn&2!/{%'[aSJT!s1%\JSJ!#iI'SJ!BZt%JW!t<1sO2SJX!s:&!tY+!tN,!tE'BIO3!s:&;lQ67O3SJY!tN%!,pB'O2SJZ!un&!s/+!B&F1D!wd$[!sq-!,qI&7V!sq-SJ\!so'\!'FM+!sG&!,qG=!'F5%;!s648YO4SJ]!,qO4!sX28V!+-f1;!s4,SJ^!,qR96?f;Q8U!sU%!t+9RQ11f!uP$_!s|3`!B&a4!sd8:O2SJa!sd$8X!sk3b!/}H]!/|ZJ!/s@$!/|Z:!/xi$SJcO3SJdQ6H!/xod6}!tgI8a!tg36!?bQ'EQ8[O1O2O3Q;:O3SJe!tdL!#b-\8\QBOO3SJfQ!,tH/!sa@!,FC$8\!#a~'!tnw!,GP%!$-FH!$,-$!B$c+!,vY`!@0D1<!+zj$J!?V#'Jh!t,c!$]J-SJi!su`;:!/}U0Jj!usf!,zBK!+:?a6H!u32k!su`!+;6-JfQ!B1P,!s}a\!#k+0!srB!@6/]!z2$D6O2!v/+l!>p~:=O6SJm!t\-Di!'S+0!'S8i!,|k4Zi3i5__x1!,s/$ii3j!s5$!-_J$j!sJ$O!#?bG!0%q'!#B['w!#9r$nf7!#BI,7!AA<&!0&@'pf;!B0G$SJo!sM+!#P2$FR!>rA%Q:o!?~:%!#PK&f5!%#z0I3!=od%!'U;$<O2SJpQG!${`$1f=Q1{O3SJqQ!B2Z$9!#Es%!sC$?Q!EZA+f:!#CT%r!+>T%>!B2O$!+>~$1sf?!?:b&1sQ4Df?O2fG!tf/=!s[$!#Tn-!B38+f?!$nO$=O2O!'V&P!s+G!-#uTZpB113i!s+$j!s8$!-$/%B2!#G_0c!#Fc%!s9,34O1!#I30!sJ'Q1z!#U'$8VO1p+08W!$TN3!sQ$!#X<&e!#\6$f<fBfZfqp!'ud%5\p+0!#WY$op+08!sR$2p+083p+08!?UV&!$SN$!,WLR!#Yg1!/BT0!#W--\!#W-7\!#^>1!,W5~!,W5{p!#th?!s2$Li3k3FP!,V5$ki3l3_H!~x%l!+^L<pB0!s`$m3_H!#3\$m!sS+1!sS9!sL$Y!sL?!t[%n4FP1'!to$n!#vW$HeQIp!#p'&3eQ!+`e'InO2O1Q!+c3$lO1O6O9!0l%&3!+gz$!+``CfOp!#t~%hO4g05]3!#r?<gO!#r?1g!%0s'!%^S'!#uw%!#jj/!/=|0JsfefCQ11Q2f!@wu%!+el0!/<N/O!%66$^Q!{:&f!si$tQ89Q1wQ!$4r$!$1}$!$0_:I[Q!$0:BI^QI_QIbQ!$-w'IeQ!$-EOIhQIk!$~?r8!0Ay'!$~?:B4!$~7&SJu!s/$!$a$~!$a$W!wj~!wjc!0QdB!s%+!#Sx6:XO2SJv!#U#&I!#U03JO3SJw!s=&!?[[';lQ8T!#U71Q!0QQM!#ST&!?Yv,!#S&+!#T76!s+$Ja!#R4-!#ST'J_!s=/!#RY0!-Fm:!#UQ+W!sW1!#TR;!#S[%!'u=J!#Ee9Jm!#EhAgQ6EQG2!#Mjh!#Hb%gQD7!$3z$!C19+Jx!t$`JgQ6hQD8!su+y!twa!#Rv$e!@nF5Jz!#Jd`]Q5fQD9!#KXf!@[n$!BU]+J{!suC!0OKa6H!A4Y/!#O}C!BXVZ!?>^<>O6!$tCJ8h!x#0!#M#~!#M#$pB013ip!#Lm-B!0OlE!s%+2ff;!0OE$D>!#JR%Q1uf;f:!-Jw/!&&&$!#J4$6!#G^$!@rQ,8!+c&$uf<!%v&%!s=%7!'z0$8!#LU'=O2SJ|Q1|f=!#k4+Sf8!s3&uQ1S!si%!#eh%}!#L%-<O2fE!sZ+!?`&$89!#K_c!#KMgp!0P3,1sQ1{fKO!=d7-4\O2!BXL08B!#I//C!#K%-EO2SJ~!#K\%6!#K\$7!%4r,fKp,1PfJp!9f/&Lp!4b7%52p+05Fp+07Op!&<n%7S!#KB%!#=t$!$yD~!$yD^5Q1sQAmQJt!A0@$Am!#DG$O2SK0O2g05_6!#Dg&2O2SK1Q1!@sl:4CO2SK!sL$3Q2DQIL!#|7,K!#TR%4MQK3O1SK5Q1SQIO!#FV,K6O2SK7!#w&8K3QK5!#w&%K5O2SK8QK4QK6!$U3KLQIOQIS!$U'=kO4SK9QK7!uW&I!CsiD7k!#w&/K:O2SK;!ua%I!-8B,K:O1SK<O2SK=O2SK>!$RX>IXQK;QK!,#bTK:QK!$[|&K!,#b+5PO4SK?QK!,#b;!-h=$K!,#b/K@O1SK!,#b%K!,#b9K@QK!#}g&KAO2SKC!#{d10O4SKDQKB!$TYAbO2SKEO1SK!,`A,K!,`A$KG!#{m^!-h@0KHO1SKI!t2-!z_&J!#{;+J!sO$KO1SKL!sO-!s7$MO2SKN!#{m=!-h@$KOO1SKP!sd-!s7$QO2SKR!#HBFg05_WSKS!}F,TQ8=Q!DKt'K0!#7'0SKU!#Hu%K!Bc~&fIO2SKV!se&W!s_'VO2!sm,Am!sS'KO2SKX!+u-5SKY!#}M0!$S='KZ!sl%!sB1!#}P;D!#|H'!t,1[f6!-7+$K\Q8:f9!s3&]!#K$<!-iw<8R!#J4V6=!@9n%f5Q;B!?\i4!s2'!#HIZiQ!@eVc!#R0%!?y?'K^!#D0~11Q8Z!#i{/SK!A5hC!?ZgJ!#ow$8h!#C53!+=>_!#B_=2fQ7@f5O2Q6QQ;@Q1sf6f3O2Q!?Z+%{Q<H!#@aE!+<:C!#?w/|fN!#av/!5j_/!#?m/F!#?S$:!#?S$fN!}E$Mp!6rP%7Rp+07W!?Z'5!16|-!#?5Q!16v&p!#W]|!#<8$!#9m$!#8O:KFQ!#8&BKIQKJQKLQ!#6s'KPQ!#6AHQKTQ!#5l+WQKYQKZQK[QK\Q8:QK]Q5<Q!#[=%!vj~!vjeO4!#7T+K!$r&%2!$v]0S!#7p,3!#IA%Q28O2SK`!z5,!#bY,!-;r'IrQK!$OO$!%:z<DO2SKaO2SKbQ2DQIU!#C`-c!#>q+bO1SKdQ1SQIV!#C`-eO2SKf!#?%9bQK!,a[&KdO2QKcQKe!#C]K!#Ah&!#C]<lO4SKgQKf!uT&K@!#C]Dl!#>r0hO2SKi!u^%K!$@E,KhO1SKjO2SKkO2SKl!#A\>KCQKiQKk!#C]ThQKj!v@'j!#C]+QO4SKmQKl!#C]:!,}~$K!/+t/KnO1SK!/+t%K!/+t9KnQK!%?Y&Ko!$@@31O4SKqQKp!#CZAcO2SKrO1SKs!#A?,r!y&%t!#CZ^!,~%0KuO1SKv!t2-u!t2%w!$@O7!AnL$KxO1SKy!s[-x!s[%z!#Cc+J8O1SK{!sJ&J;O2SK|!#d`M!#3{-AkQ!#B=%QB!D6;+!}g$LO2SK}Q!1;g,QK}!#yE'y!s3'SK!%9|0!s>%QB!&\x%!#Ce%~!#UO$K~!sg'!1:2%!t9%M!#U=&L0eQL!$A#1F!$A#=G!$A#;!,ha+!#Cu0!,G>'L1!$A=:!sI%Q!1AP0L1!u8%L1!$AE:H!t$+2eQL2!-V>aE!-Um-QB@fF!1<q0BAQBBQ!1<M&Q!#Eb2!s%G!$Ai@xO2SL3!$?n'BIQJwO3!1<Y4DzO2SL4!$@Z&[Q!$@8$!#G/+JT!s+$!$AT$lQ29!{7$L5Q7V!t++!$A_'!tT3{O2!sK,!so%VQL4!s:+L3!t[1wO!$A81vO2SL6!sh3Jv!uO,H!s=,8Q!#l2+!#l<1!y`%!vQ1L3QBK!ua?!+7L$69!t;,!uU%!1@[&!v&'7!t|'y!ue5!ss%!yn$8Q!wW/!sq11!sq&9QL6!si2L!D[>&Du!t,4!sB,t!sB-!t&%L9QJX!sV5JP!s:6R!s~<o!s~57!$F_-!sV+8!s~67UO3!s4'5!we:!wm2!$F?-!#q/IJ_!#q//A!#oR15!$D@%AO2O4!sF6AQ8VO4!#qZ9!sa%<O2fA!t17!sD$=O2f7!#qZ/A!sj1!t7+!sV%@O2!sJ%!sX,!#r6AA!#r6$!s}A?!s}'!ti->O2f:!t72!sl;8Y!sC$!+i/K!s=9!1DyK\!$GE<5Q;!3^T&!$G?~!$G?25g!$G?;9O!$G:$[!1FDd!#Q|EJ!$#I+!#tc?c!$#v/!#UbE!wya!$H|'!$JK'!']u%L:O3!x<7`O3QJc!vQ~!vQ,L:!vQHL:!AO9+;:!@4r-!v\E!#yYD!#y+D!#xLa!wH&Z!$MF$L;!#xZO!#Z{D!#xOD!%2S]g!-n;$L<Q5!1h;&28O2SL=!x$H!sX&=O2!$L#/!#{Ib[!$Iq/!sr`!$Np%!$Mi'L!B1N`;:!#{sO!$K{a!~:+!A-n'j!|>$;!$L-lZQ!$T_-!~iZ!#}q<C!#}q/!zg^!&1O&L=O3SL?Q!CVm&!@?~+!#3i@!{G$L!-&f'!#~x7!s$5!$#2|i3o5__x1!#KS$oi3p!s5$!'/}$pi3q!s5$!$?F$qi3r!s5$!<u<$ri3s!s5$!<uY$si3t!s5$!td$3!AUG$O!#L-Y!$N5'6!#QZ'fA!$#J$!$N243!#P5'!sJ$;!sJ-!#OI&f@O2Q1|f@!#QY&!t/'Q1Sf9!1PG$!t6'4O2fB!sj7!sL$|fAQ1Sf<!$@>0!sH$ufAf@!AN[&!th$!&l|$1sQJr!$%~-<!@a]$ufBfC!sd$J|!s@'!$&%$=!$N9-<!$Oy$!G$'&2=f<!tA%!t1$E!$OL%|Q1{!s}%|fF!$Om-F!$Om-E!$&a-DfFO!$Oj-E!s6$!$&g'EO2fS!tW-Q1SfC!#7=%@!uu,fD!uN+D!tx%L@O!$Oov!s+G!$'le3o!s+$p!s+$q!s+$r!s+$s!s+$t!s\$!$P_9Y!$P;'y!#XM&aO2SLA!w+$fa!$+G,52!$+Y3XO!#Wv1!su,!#lA&[O!$Q?,LO!@fn&8M!,%k7!sg$AmQ!tN'<fBfDfEf`p!2=P%4b!$+v&5Hp+05L!$QX'bp+07dp+07ep+07gp+07hp+07ip+07j!#m2%UpB!#m2'!#hh$!$Od$!#h+$!#i-$;!s8%!#g`9ZO!#g`-LB!#g`68RO!$Qe6R!%GN&LBO2O2ei3u3H15!t=$ui3v3H1!1W+$v!s+$H!s+$!$Oz$!$R2d!#kxW!%g%~HeQIsQ!#kA,3e!sK$!@jS&HeQI:g05`HQJt!#i++O3ei3w2H!#8]$wi3x1!s1%xO8!,nb$!$OD%JsO4g05aX!$P;<h!$P;2h!%18&LC!%CT&LDp+02SfQ!$Q:&jfefDp+!,hf$76!#mz,t!sp1!xp%LCp!$WD%Q5?!%B{3A!%G}$!&@|-1Q!%B{4g!%B{:!&A_$!%B{2_!%B{-A!%B{$9!%B{3\O!%;N0\!%1z%[!#Lt$E!%8T1A!%8T5LE!%4D1!'WM%!#;\$!%4D&K!%;B+Iv!%3|0_O2!%B[I]!t|2]!t|&\!t|%F!t|2B!t|7F!t|2]!t|8a!t|,!D@00!%C3$!t|9!xr7!%IO$ItO2f0QIuQIy!u80a!u8&`!u8%G!u82F!u87G!u82a!u87H!DBV+I|!u81d!u8;!u67n!#4t67n!%>s4IzQI~Q!%=71e!uU&!BVF%!u,0e!u,7!#n=,L!%Ae,J!%:G1h!u99!u7682!#7,72!u75J0QJ4!%;1/5!%;1'G!%;11i!uN&h!#8B1!%=j'J5p!%hl&!#vM&K!%:k7!,RX$LH!#xx,L!#t4%K!#u8$MQLHO1SLJ!#xx,LKO2SLL!#tD9KQKM!#tD&MO2QLIQLK!#vMJLHQLJ!sd&LJO!%:c>7O4QLL!$=\&d!%:LD!,RA0LMO2SL!%kJ%If!#x}+LMO1SLOO2SLPO2SLQ!$=\9dQIf!%i6&fO2QLNQLP!#y,SLMQL!%l1&LO!#y,+\O4QL!&O|&KO!#xk'KQ!#xc$L!%m%9KO!sI$!wE%Q!#xc3<O4QLR!#x`AnO2SLSO!%7h,L!=2R$!#xZ]!Dv:0LT!t+0TO!%9}:!2DO$LU!sU0!@Y%$!$=3<!,Rx$LV!s[0!<hk$!%9zY!,Rx:8!,Rx=8!,Rx&SLWO2SLX!#HF-!#wy0MO!#wy<!3Hf%!#wy5!,T$+QLW!#wc:N!#wc0LXQ1|QLW!#w[:!%<[&SLYeQLY!%9z~!%9z[JRO3SLZ!#p&&!%75&8PQ!%9K3!#vG+J!$b9&!s_5JwQ!%8\6L[!tP&!s/+!tY+!%9X4J[!#r3+H!s/&7U!%8e'!ta9!%:O3!ta+!%<$4;lO3Q7U!#r?5SL!%9d&L!%9dO!s+$6=f;!$AJ$!$dF'!%8v;!$c2,!$dw%`!s,%!%7d~!%7d6JdQ!24mO!#^P:!#o,O!%6x~!$a~'!#^QO!$DU'!#a3D!t`W!#h#%!%6jN!#glM!%6,D!,]ID!%5'D!#gYD!24FD!$c|DK_!#eS\!%1c0!wm9;Q!wpH`!#dPC!$dN~!%2=YJnf6!#c#8!%1z0<IQ1sQDk!?z8&4Q!&[6$!%1l,!?~%$J!-wb%f;O2QJqQ<JQJq!s9$S!%1b&J}!sZ$f=!24v&!#`K$=O2!#`\$!#H9%f<!sU$!$dc$!s7$=!%1'$!%{,0!s+e!%0}}`!#=f%!s9,31O!%0}1!sJ'!#^q+bO!#^q,S!$L#$T!%123`!#_2$!%0}%np!,x'%5Yp+07kp+07lp!%1&&0p+081!#^A%!$Fu$!%0xO!#Mj-Y!#Mj7Y!%0X~!%0X~!%0XR!}#$k!s+$!%0JC!sL$!%0Ci!#^r'L!F&P%p!&b,%m!#]0,O3g05cB!xp+jp!#d-%2:p!<6g&GfRp!#dS&dp+07cp!#dl&ap!%x='p!%xx%!&w0+!?$R$Tp!BH=&<p!Crl&!+aj'7Mp!,DP0p!-/3$!'z8+f!s9$\p+02!9=O$If!BuE'f!t|$;p!,QQ%79p+078p+077fzf{p!-m}%74p+073p+01jfpfop!-l~%70p+06o!-pk%!?fz07!1E30L]O!#5e$!?g\17i!Bq|$!s9-4C!#3t$!B8q%46Q;\Q;vQL]!%1N~!%1Nb;xQ;yf0QJ~p!8+9%7QO!'%Z~!'%Zd2!-SK'!wV-hO2Q;\!wW1B!wW$!Aj[%;]Q!$Q,$!$Nb$!$MG:KsQ!$LzBKvQKwQKyQ!$Kb'K{Q!$KOO!#Qi/!&<\'L^!#Ql3!/JR=8!/JR9L_!0Q/G!ACZE8U!$=3-f7!#J|17!AC_,!s?2!s614Q8X!$=A'!/wWE!$,CA!2UC&6LO!Ax3m!0Nt/5Q2!CH&$L`!t5+!0Nvh!t5&!s},L!%QMJ!AC:u9!%'ZL!u-+5g!v,2!#F3s!#Es=!Abn&3!,}t&!AbX%4!%'-&!s6$2f5!%&P%<JQG!ETf$u!AC_$!0Nbs!#CT%!#3{+8!0J8/8!B@R'Q;\!#4I-^O2!Ax62fJfKp+07Jp+07Q!,}K~!,}Kj!s+$Li3y4Ec!F6X$3y!A[:02BQ!%#d$2F!FJ_2La!#dV%5Q;zO2!%#N>K8QLaQ;z!#f2J!FO|%a!FJm4sOBO<Q!AXC$!#8\~!#8\OL^Q!#7[F!BqVG6!s648UO4!DqOE6?!ATo7!s~38W!-u|2!0`Sm!ATH$!#6ghL:Q5fQD4!#7[g!AU%,L:!ATnN!#7[[Jl!-vpM!AVq/g!B_s6!-v}|1sQ4p!Ar{&6Q:R!s0%2!%:Z$!$8V,!0_8%D!#Tz$1sf5QFR!#74k!0^d&!ARh48DO2O2!&dK-!#7;,4qQ4]QJKfEfGfI!#6w-!$x$-!#6w~!#6w\K!06m%Lp+02Jg05dfQFjg05fASLbp+07e!+Hl$!=g/$LfdO1Q!s?1!-#K$!sI'!sB0!+r^$!sL'!,-I&4KO5!+If$5f^!s1$6hg05gY!#HB+!+J?74!,/R%x!+]C<!#PB,!+]C<!;11'Lc!+]C;!4vr,!s`,2!-VG-L]O2SLd!+]6'!#QW3!sN'cO!+]6:!;1Z-!tp4FbO2SLeO2QLd!+]62!4x`12UQLe!+]61!#Rz8!#Rl+QFefROSO2fdfMO6Ori3z4SLK!08t$zi3{4HPa!s4%{i3|4HPc!s4%|i3}4SSP!s4%}i3~3EN!s3%~i403FR!s3$40i413HI!s3%1i425HAsegpB014!$G3$!#WQ21!#WQG1!%`n3433MI3!t#$3i443WM!s3%4!#Y#1!t-4i453MU!sS%5!sSE63HC!sS%6!sSC!u0$ef<f0f7O!#5v$L!sZ'1!ud:i472m!t-%7!uj7!&YC$!t$%i482Hw!sR$8!s~+!tZ?f!sx?213Ti493Ho!tM%9p!w?0!t#7213Ei4:3HA!sY%:i4;2c!s2%;ODi4<4LOW2!xk$<i4=4SLK!s4%=i4>4HPa!s4%>i4?4HPc!s4%?i4@5HPcln!s5$@i4A6HPcl16!s6$Ai4B4SSP!sS%Bi4C3EN!s3%Ci4D3HC!s3%Di4E3FR!s3%Ei4F3Hpq!s3$F!u0$\!uV$m!s+$Z!x9H!zCFG5HinL!tB%!#`i$V!sa$li4H3Hl!{Y$4H!xsCp!|#V1!tb<I3HI!t`%!#b?$=i4J5Hstk!s;%J!tb$Ji4K4Hmi!tp%K!zeEL5HART!sU%!{<>i4M4Hsep!sN$Mi4N3H!CqX$4Ni4O3Hbl!s3$O!wGG2i!sL7!{x,!|lGP3Hwr!tA$P!v~Ci4Q3Hq1!sS$Q!sSER3Hq!s3$4R!x$H>!s+$=p!:VA$fNfOO8!u<1!se@@!s+$Ap+02C!5IC$df@!shO2!~l>i4S2HR!uC$Si4T4Hk!3$^$4T!u~EU4Hfr!sT%U!u@I!w|EV4Hfc!sz%V!szH=!s+$>p+01Ef0f|f{!v93!t;=W2m!t9%W!v?=!sR'X3!tf'X!sSEY2F!sR%Y!sREZ2v6!sR$Z!sRE[2v5!sR$[!sRE\2v4!sR$\!sRE]2v!#7r$]!sRE^2w7!sR$^!sRE_2w!uR%_!sRE`2w!uR%`!sREa2w!uR%a!sREb2w!uR%b!sREc2w!w~%c!sREd2w!#38$d!sRCpB013B!sxEe2v!tL%e!sREf2v!tL%f!sREg2v!s2$4g!sRA!|Z'i4h5Hpost!s[$!&rH'!#?W:!sFC!s{$?!tI?!#?w$i3Ho!uv%!$#^$Ai4j4Hl!u^&j!sg7!t5/i4k5Evsh!sU%k!sUEl4Es!FTR$4l!sTC!t_$y!szEm4Efr!sz%!#=lCi4n3HA!uh%n!vc+!sS<o3Σ!t$%o!xaEp2!#4[%pi4q3s!>]B$4q!sE$^p$1!#P/$\!#>w$!+8gG!6'p-4Q9JQ9bO9SLfp,5GBIND!sG84!GC5=3JQ34QLfp+03M!,{|%e!sTB!,1w$Qp!CB-&!6},$!se,i4r3Ho!uc%!/e3$!#FT2!#{@13E!v1$\f3!sN$!#I1$\i4s3Hm!sm%si4t2c!s2%!$kJ$]ODi4u4HPhipB214ui4v3HUT!s3$v!tD%i4w3FP!s\%w!wu2!&/'44x3FP!}Y%x!sS?!#Cl$y5HPin'!t=$yi4z2EP!s2$zi4{4Hpl!sO$4{i4|4U16!sN%|i4}3HcM!s3$}i4~3Hs!s3%~i503LOSpB2150i512W!sg$51i523LOW!s3$2i532LO!s2$3i544U16!sM%4i553UT!s3%5i564LR!s4&6i574STK!s4%7i582Eu!s2$8i594E176!s4$9pB0154!s+$!#NV2!$$^756!vqD5:4LOW!s4$5:!sTC!sL$7!w@D5;3Hlk!sS$;i5<4Evsh!s4$<!u'Ci5=3Esp!sS$=!sSE>3Ef!z}$5>!u_E?3Hbd!sS$?!sSE@3Hcf!sS$@!sSEA3Hcl!sS$A!sSEB2H!sR%B!sREC4Hst'!sT$C!sTED4HART!sT$D!sTEE2MI!sR$E!sREF3H!w-&F!sSEG4Hen!~=$5G!yAEH3Lcw!sS$Hi5I5Lc!#M0%5I!xmEJ6Labove!sV$J!sVEK5Lmono!sU$K!sUEL6Ltrans!sV$L!sVEM5Lref!xK%M!sUEN4Lloc!sT$N!sTEO4Lpo!v8%O!sTEP5Lpu!}'&P!wyEQ4Lown!sT$Q!sTER5Lperm!sU$R!sUES5Ls!xC'S!sUET4Lst!#3C$T!sTEU3Lmi!sS$U!z&EV2HA!sR$Vi5W2KB!s2$Wi5X2H!y'%Xi5Y3H!E?3$5Yi5Z4Hfd!sA%Zi5[3Hf!wv%[i5\3Hl!{K%\i5]3Hc!|-%]!tg$Hi5^4Hrej!s:$^i5_3Hp!vO%_i5`4AOFF!s4$`i5a4HAl!t2%ai5b4HA!%$f$5bi5c3HA!ua$5ci5d4Hin!#7%$di5e3H!&D7$5ei5f3HP8!s3$fi5g3HP2!s3$gi5h3H!#<L$5hi5i4HPi!xU%ii5j4HP!#4e%ji5k3SLK!s3$ki5l3HPa!s3$li5m3HP!um%mi5n3SSP!s3$ni5o2EN!s2$oi5p2HC!s2$pi5q2FR!s2$qi5r2H!#3m$!D-_$|!s+$}i5s2!#6^%si5t3PM!t0%!#>w$~pB013!uo$3!&F^$2i5u3s!&Re$5ui5v3s!&S%$5vi5w2s7!s2$wi5x2s5!s2$x!s^$!%+}$!%+t$!%+k$!%+b$!%+Y$!vQ$3!#`d$:!s+$;!s+$<i5y2r!uw%yi5z2k!ui%zi5{2f!s2%{i5|1J!s1$|i5}3k3!w:%}i5~3k2!#=;$~i603k!x>%60i612k!tB$61i622j!u8$62i632kb!s2$3i643mo!s?%!'=^$gi652!#K%$65i662Σ!s2$!-|y$Ui672!yq%67i684pat!~U$68o").
Qed.

(** strlen(path)'s call: the jal at 0x876d8 to the strlen trampoline (0x470a4). *)
Lemma goA_w4s : forall (ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                        : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m : mem),
  evt bsegs (eq (entry_st (wz GOA_RS) sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F1 fc1 0x47384 m))
    (MS (mkR ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F1 (wz GOA_STRLEN) fc1 None m (seg_rom bsegs)).
Proof. intros. unfold GOA_STRLEN, GOA_RS, entry_st. zstep. apply evt_done. reflexivity. Qed.



(** At strlen(path)'s call (0x876d8), what the rest of gz_open needs. *)
Definition goAt_sq (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (mo0 : Model) (cf1 : config) : Prop :=
  exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
         (j0 k8 k16 k24 k32 b0 b1 b2 b3 b4 b4b b5 : list byte) (PMc1 : Model -> Prop),
    ASTA RT Σ PMc1 (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                                (wz P) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                                (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                           F1 (wz GOA_STRLEN) fc1 None m1 (seg_rom bsegs))) cf1
    /\ fdfs_only PMc1 /\ mat_stable PMc1 /\ frm0 fc1 /\ obsF mo0 (cfg_model cf1)
    /\ goI [(p, GZ_STATE_SIZE)] Σ st m1
    /\ 0 < addr p /\ addr p mod 16 = 0 /\ addr p + 248 <= lo
    /\ (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p)
    /\ rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
    /\ rw_cells bsegs m1 (addr p) (goA_cells (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) b0 b1 b2 b3 b4 b4b b5)
    /\ errno_cellA m1 /\ (exists g, ro_cells bsegs m1 D_iface.SSP_GUARD [C8 g])
    /\ cstr bsegs m1 P path /\ acc bsegs m1 P (zlen path + 1) /\ goS_slk m1 P path /\ client c st (wz (usp + -176)) P 16
    /\ rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat.

(** The unwinder's chain across stores below its lowest frame record, and at a lower sp. *)
Lemma goS_uw_keep : forall ras (m m' : mem) f fp, uw_chain USTACK_TOP m f fp ras -> 0 <= f ->
  (forall a : word, f <= bv_unsigned a -> m' a = m a) -> uw_chain USTACK_TOP m' f fp ras.
Proof.
  induction ras as [|r ras IH]; intros m m' f fp H Hf Hag; cbn [uw_chain] in *; [exact H|].
  destruct H as (H1 & H2 & H3 & fp' & Hfp' & HC & HU). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  exists fp'. split; [exact Hfp'|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ HC). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply Hag. lia.
  - apply (IH m m' fp fp'); [exact HU| lia| intros a Ha; apply Hag; lia].
Qed.

Lemma goS_uw_lower : forall ras (m : mem) f f' fp, uw_chain USTACK_TOP m f fp ras -> f' <= f -> f < fp ->
  uw_chain USTACK_TOP m f' fp ras.
Proof.
  intros [|r ras] m f f' fp H Hf Hfp; cbn [uw_chain] in *.
  - unfold fp_stop in *. lia.
  - destruct H as (H1 & H2 & H3 & rest). split; [lia|]. split; [exact H2|]. split; [exact H3| exact rest].
Qed.


(** gzopen's entry through malloc(248) and the mode: the NULL return, or strlen's call handed to [REST]. *)
Lemma goS_head : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  (forall pm p Σ st cf1, parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
     goAt_sq path pm p Σ st (cfg_model cf) cf1 -> implMAWk (go_bits path mode cf) (goM_k path p pm) st goQ cf1) ->
  implMAWk (go_bits path mode cf) (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo EN0 SSP0
    CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA REST.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof ENV0 as (Henv0 & _ & Hlive0 & Hcl0 & Hcf0 & Hbd0).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI0.
  pose proof (af_sp0_win RT AF Σ0 m0 HART0) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW0; lia).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ0)) by exact (Hcf0 _ HPin).
  pose proof (af_frames_range RT AF Σ0 m0 fP kP HART0 HPin') as (FP0 & FP1 & _).
  pose proof (af_sp0_range RT AF Σ0 m0 HART0) as S0R. pose proof (goS_fs_pos kP) as FSP.
  assert (HPr : 0 < P < 2 ^ 63) by (unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  unfold gzopen, gz_open. rewrite GBIND.
  (* gzopen's entry to malloc(248)'s call *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ0 PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ0 PMc _ cf HA). }
  { intros ms <-. pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos0 & HMtop0).
    eapply goA_w0; try eassumption.
    all: try exact (af_client_consts RT AF Σ0 m0 HART0).
    all: unfold USTACK_TOP, zlen in *; lia. }
  intros ms1 c1 Hm0 HA1.
  destruct Hm0 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m1 & j0 & j8 & j16 & j24
                   & j32 & j40 & j48 & j56 & j64 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
  replace (usp - 176) with (usp + -176) in MU1 by lia.
  assert (HART1 : ART RT Σ0 m1).
  { apply (af_frame RT AF Σ0 m0 m1 (usp + -176) HART0); [unfold STACK_WIN in *; lia| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (goI_init addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP m1 ENV0 MU1 WM1 MI1
                HART1 ST1 ltac:(lia)) as HI1.
  (* malloc(248) *)
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply (wk_callAu0k RT nstep Hnobs).
  1: exact (Hmalloc [] GZ_STATE_SIZE ltac:(unfold GZ_STATE_SIZE; lia) ltac:(cbn; lia)).
  18: exact HA1.
  - intros mo. exact (NB_MALLOC _ s0st mo).
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ s0st mo tr r mo' Hp).
  - destruct CHAIN as (ras & Hin & Huw0). exists ras. split.
    + replace (bv_unsigned (wz GOA_M1)) with GOA_RA1 by (vm_compute; reflexivity). exact Hin.
    + rewrite E176. apply (goS_uw_lower ras m1 usp); [| lia | lia].
      apply (goS_uw_keep ras m0 m1 usp); [exact Huw0| lia|]. intros a Ha. apply MU1. cbn [outside].
      split; [lia| exact I].
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. pose proof (Hstk_c CMalloc). lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC0.
  - exact (pin_fdfs_only PMc _ Hfd).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART1.
  - split; [rewrite E176; exact ST1|]. split; [exact LOW0|]. split; [rewrite E176; unfold RT_STACK; lia|].
    split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176. lia.
  - lia.
  - pose proof CRB0. pose proof Hcr2. unfold GZ_STATE_SIZE. change (mcost 248) with 134217728.
    change (mcost 1) with 134217728 in *. lia.
  - pose proof LVB0. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (p & -> & -> & Hp0 & Hp1 & Hwr & (bs & Hbl & Hbs) & _).
    unfold GZ_STATE_SIZE in *.
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_M1) in HAe by (unfold GOA_M1; lia).
    cbn [app] in Henv2, Hlk1.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ0 Σ1 s0st st1
                  m1 m2 [] HI1 Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    set (A := addr p) in *.
    pose proof Henv2 as (Henv2' & _ & Hl2 & _).
    assert (HinL : In (A, 248) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    pose proof (Halign _ _ _ _ _ _ _ Henv2') as Hal. cbn [fp_of map fst] in Hal. inversion Hal as [|? ? HA16 _].
    cbn [fst] in HA16.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (HA0 & HAe' & _).
    assert (HAlo : A + 248 <= lo) by (rewrite Esp1 in HAe'; lia).
    pose proof (AOFF_ALL Σ1 m2 A 248 HART2 HinL) as AOFF.
    assert (FR2 : rw_cells bsegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells bsegs m2 A [CB 248 bs]).
    { split; [split|].
      - cbn. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
      - cbn [cells_size csize Nat.add]. exact Hwr. }
    (* the mode string at malloc's return *)
    destruct HMc as [HMb HMr].
    pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos & HMtop).
    assert (HMh : Mo + zlen mode + 1 < 2 ^ 47).
    { pose proof RNGM as RNGM'.
      destruct RNGM' as [(p0 & k0 & Hp0' & H1 & H2) | [(f0 & k0 & Hf0 & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
      - pose proof (af_live_range RT AF Σ0 m0 _ _ HART0 Hp0') as (_ & P1 & _).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - pose proof (af_frames_range RT AF Σ0 m0 _ _ HART0 Hf0) as (_ & P1 & _). pose proof (goS_fs_pos k0).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - unfold USTACK_TOP in *; lia.
      - unfold SEGTOP_A in *; lia. }
    assert (Hzm : 0 <= zlen mode) by (unfold zlen; lia).
    assert (HMb1 : bytes_at bsegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport bsegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at bsegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree bsegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc bsegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc bsegs m2 Mo (zlen mode + 1)).
    { pose proof (bs_stack_after RT AF Σ0 Σ1 m1 m2 (usp + -176) [(Mo, zlen mode + 1)] HART1 HART2 Esp1 Evsh1
                    ltac:(unfold STACK_WIN in *; lia) ltac:(constructor; [cbn; lia| constructor])
                    ltac:(constructor; [intros _; split; [exact HMa1| exact RNGM]| constructor])) as HBs.
      inversion HBs as [|? ? H1 _]. exact (proj1 (H1 ltac:(lia))). }
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1; exact LOW0).
    (* malloc's return through the mode to the free of the state or strlen's call *)
    eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_head; eassumption. }
    intros ms3 c3 Hhp HA3. cbv beta iota.
    (* the world after the head's stores into the frame and the state block *)
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono bsegs m2 m' -> mem_inv bsegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr bsegs m' P path /\ acc bsegs m' P (zlen path + 1) /\ goS_slk m' P path).
    { intros m' MU' WM' MI'.
      assert (HPhi : P + zlen path + 1 <= lo) by lia.
      assert (HPin1 : In (fP, kP) (rt_frames RT Σ1)) by (rewrite Efr1; exact HPin').
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 HPin1) as (_ & _ & _ & FPL).
      pose proof (FPL A 248 HinL) as FPA.
      assert (Hzp : 0 <= zlen path) by (unfold zlen; lia).
      assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
      assert (SH1 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp + -176, usp)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (SH2 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp - 176, usp); (A, A + 248)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      destruct HPc as [HPb HPrc].
      assert (HPb1 : bytes_at bsegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport bsegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at bsegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree bsegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc bsegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc bsegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells bsegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport bsegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport bsegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells bsegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport bsegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport bsegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport bsegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
        split; [lia|]. split; [lia| exact I].
      - split; [apply (goH_acc_tr _ m2 m' _ _ HPa2 MU'); intros i Hi; apply SH2; lia|].
        pose proof (goS_slk_of m0 P path SLK0) as SL0.
        pose proof (goS_slk_munch _ m0 m1 P path SL0 MU1 HP8 HPL ltac:(cbn [disjoint_from]; split; [lia| exact I]))
          as SL1.
        pose proof (goS_slk_frame s0st st1 m1 m2 (wz (usp + -176)) [] P path SL1 Hfr2
                      (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia))
                      (fun _ _ => I) HP8 HPL) as SL2.
        exact (goS_slk_munch _ m2 m' P path SL2 MU' HP8 HPL
                 ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])). }
    destruct Hhp as (j0' & Hhp). destruct (parse_mode mode mode0) as [pm|] eqn:Ep.
    + destruct (goA_rej pm) eqn:Erej; cbv iota in Hhp |- *.
      * (* a mode gz_open rejects: the free of the state, NULL *)
        replace (go_bits path mode cf) with 0%nat
          by (unfold go_bits, go_node; rewrite Ep; unfold goA_rej in Erej; rewrite Erej; reflexivity).
        unfold goA_rej in Erej. destruct (pm_mode pm =? GZ_NONE) eqn:E1; cbv iota.
        2: (destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)) eqn:E2; cbv iota;
            [| rewrite ?E1, ?E2 in Erej; cbn [orb] in Erej; rewrite Erej; cbv iota]).
        all: destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                              & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                              & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
        all: destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
        all: apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
                      s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
          [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
          | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
          | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
      * (* a mode gz_open opens with: strlen's call, handed to REST *)
        unfold goA_rej in Erej. apply orb_false_elim in Erej as [E1 E2].
        apply orb_false_elim in E1 as [E1a E1b].
        rewrite E1a, E1b, E2. cbv iota.
        refine (REST pm p Σ1 st1 c3 eq_refl ltac:(unfold goA_rej; rewrite E1a, E1b, E2; reflexivity) _).
        destruct Hhp as (ra & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s5' & s7' & s9' & s10' & t3' & t4'
                         & t5' & t6' & m3 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & FR3 & CL3 & ST3 & MU3 & WM3
                         & MI3).
        destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & SSP3 & HPc3 & HPa3 & SLK3).
        destruct (asta_unpin RT Σ0 PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
        destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
        exists ra, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', s5', s7', s9', s10', t3', t4', t5', t6', F2, fc2, m3,
          j0', k8, k16, k24, k32, b0, b1, b2, b3, b4, b4b, b5, (pin (fun _ => True) (cfg_model c2)).
        split; [exact HA3|].
        split; [exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))|].
        split; [exact (pin_mat_stable (fun _ => True) _ mat_stable_true)|].
        split; [exact Hfc2|].
        split; [exact (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho1 Ho2) Ho3)|].
        split; [exact HI3|].
        split; [exact HA0|]. split; [exact HA16|]. split; [exact HAlo|]. split; [exact AOFF|].
        split; [exact FR3|]. split; [exact CL3|]. split; [exact EN3|]. split; [exact SSP3|]. split; [exact HPc3|].
        split; [exact HPa3|]. split; [exact SLK3|].
        split; [exact (Hclframe c s0st st1 m1 m2 (wz (usp + -176)) [] P 16 Hfr2
                         (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia)))|].
        split; [first [exact Ecr1| lia]| exact Hlv1].
    + (* an unparsable mode: the free of the state, NULL *)
      replace (go_bits path mode cf) with 0%nat by (unfold go_bits, go_node; rewrite Ep; reflexivity).
      cbv iota.
      destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                       & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                       & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
      destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
      apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
               s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
        [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
        | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
        | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
Qed.

(** From strlen's call (0x876d8, [goAt_sq]): strlen(path) (its length back in a0), then [goS_m2]. *)
Lemma goS_rest : forall (path mode : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (cf0 cf1 : config)
    (fP : Z) (kP : nat),
  zlen path < 16 -> In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 ->
  parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
  goAt_sq path pm p Σ st (cfg_model cf0) cf1 ->
  implMAWk (go_bits path mode cf0) (goM_k path p pm) st goQ cf1.
Proof.
  intros path mode pm p Σ st cf0 cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5 & s7 & s9 & s10 & t3 & t4 & t5 & t6 & F1 & fc1 & m1 &
     j0 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & PMc1 & HA & Hfdo & Hms & Hfc & Ho & HI & HA0 & HA16 & HAlo & AOFF
     & FR & HCc & EN & SSP & HPc & HPa & SLK & HPcl & Hcr & Hlv).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  pose proof (Hstk_c CStrlen) as HsS. pose proof (Hcstk CStrlen) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  assert (HinL : In (addr p, 248) (rt_live RT Σ)) by (inversion Hl; assumption).
  destruct (goK_cells_full m1 (addr p) _ _ _ _ _ _ _ _ _ _ _ HCc) as [J HC].
  (* the word's bit is the open's, read at any config the model agrees with *)
  assert (KB : forall cfo, obsF (cfg_model cf0) (cfg_model cfo) ->
             go_bits path mode cf0
             = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                              O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat).
  { intros cfo Hob. unfold go_bits, go_node. rewrite Ep. unfold goA_rej in Erej. rewrite Erej.
    rewrite (ImplMAW.fs_refusable_obs obsF wk_obsF_fdfs _ _ _ Hob). reflexivity. }
  assert (Hpm : goA_pm_ok pm)
    by exact (goA_parse_ok mode mode0 pm Ep ltac:(split; [left; reflexivity| left; reflexivity])).
  assert (Hlv0 : goS_lvl_ok pm) by exact (goS_lvl_parse mode mode0 pm Ep goS_lvl_mode0).
  (* the jal to strlen *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc1 (cfg_model cf1)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc1 _ cf1 HA). }
  { intros ms <-. apply goA_w4s. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc1 (cfg_model cf1) _ c1 HA1) as [_ Ho1].
  apply (goS_ret_unbind _ (zlen path) (fun _ => goM_k path p pm)).
  replace 0x47384 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
  eapply (wk_callA0k RT nstep Hnobs).
  1: exact (goS_cc_retv _ _ _ _ _ _ _ _ _ _ _ _ _ (Hstrlen [(p, GZ_STATE_SIZE)] P fP kP path ltac:(lia))).
  17: exact HA1.
  - intros mo tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - intros mo tr r mo' Hp. exact (tpath_ret_keep nstep _ mo tr r mo' Hp).
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m1 P path SLK)| reflexivity].
  - apply Forall_cons; [| apply Forall_nil]. intros _.
    split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc1 _ Hfdo).
  - exact (pin_mat_stable PMc1 _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - change (mcost 248) with (mcost 1) in Hcr. pose proof CRB0. pose proof Hcr2.
    assert (0 <= mcost 1) by (unfold mcost; cbn; lia). lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk') Ho2.
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (-> & ->).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RS) in HAe by (unfold GOA_RS; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m1 m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st' m1 m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin
                 ltac:(pose proof (af_frames_range RT AF Σ m1 fP kP HART HPin') as (? & _); lia) HP1 ltac:(lia)
                 (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st' m1 m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2; assumption).
    exact (goS_m2 path pm p Σ' st' m2 (cfg_model cf0) (go_bits path mode cf0) j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPa2 SLK2 HPcl2 HPin HP1 HP2 HP8 HPL
             HinL2 HA0 HA16 HAlo AOFF Hpm Erej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho Ho1) Ho2) KB (asta_true RT Σ' _ _ cf' HAe)).
Qed.

(** gzopen from its entry: [goS_head], its rest by [goS_rest]. *)
Lemma goS_main : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  implMAWk (go_bits path mode cf) (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo
    EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA.
  apply (goS_head path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0
           HMc HMo EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA).
  intros pm p Σ st cf1 Ep Erej Hsq. exact (goS_rest path mode pm p Σ st cf cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej Hsq).
Qed.


(** A word-form piece is an implMA piece (the 0-bit stretches after the open). *)
Lemma goS_toA : forall k {X} (act : @M St X) s Q cf, implMAWk k act s Q cf -> implMA bsegs node nstep obsF act s Q cf.
Proof.
  intros k X act s Q cf H. apply goS_implMA_of_implMAW.
  exact (ImplMAW.implMAWk_implMAW bsegs nstep obsF k act s Q cf H).
Qed.

Lemma goF_evt_eq : forall {X} (act : @M St X) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) cc,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm cc -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (pin PMc mo0) (eq ms') c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q cc.
Proof.
  intros X act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw Hk.
  apply (implMA_evt RT AF nstep Hnobs act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw).
  intros c' H. destruct H as (H1 & H2 & H3 & H4).
  apply (Hk _ c' H2). split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Lemma goF_ret_unbind : forall {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMA bsegs node nstep obsF (mbind (mret a) f) s Q cf -> implMA bsegs node nstep obsF (f a) s Q cf.
Proof. intros X Y a f s Q cf H. exact H. Qed.

(** A runtime callee by its [call_contract_Au] whose model paths keep the model, then the rest (implMA). *)
Lemma goF_callAu0k : forall {X Y : Type} (act : @M St X) (k : X -> @M St Y) s Q pc stk fk cr lv O Xs K O' pre Bs R
    (ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F1 : bvmap 5 word) (fc1 : bv 32) (m : mem) (c1 : Cl) (lo1 : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act Xs K O' pre Bs R ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
  unwind_ch m ra s0 sp ->
  env_A Σ c1 s m O sp tp' lo1 ->
  pre c1 s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c1 s m sp) ->
  lo1 <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc1 ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo1 -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F1 fc1 pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp' tp' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c1 s m lo1 Xs K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo1 m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     obsF (cfg_model cf) (cfg_model cf') -> implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros X Y act k s Q pc stk fk cr lv O Xs K O' pre Bs R ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m c1 lo1 Σ PMc cf HC KP Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall
    Hceil Hfk Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | (apply implMA_keep;
                [ exact (HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                           t5 t6 F1 fc1 m c1 s lo1 Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
                           Hlv HA)
                | intros tr r mo' Hp'; exact (KP _ _ _ _ Hp')])
             | (intros r s' c' (H1 & H2); exact (Hk r s' c' H1 H2)) ].
Qed.

Lemma goF_open : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm)) a0 a1
                             a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7
                             (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (goM_open p q path pm) st goQ cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openB2 ()) [] "#;b&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000S10g000PS11O1g033jp,3ptr!s+%g000nS12p,2RTO1p,2Stg002?S13g002bS14g003@S15Q!s%1g003eS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004JS1>Q13Q14Q18!s\%?O1pB1!tt$@Q10Q1?O1S1AQ!s%-g004lQ11g01CjS1BQ1=!s%Vg00ZYS1Cp-0!t?%g007[S1Dg006JQ!u[$76S1E!uR$!uJ&FO1Q1=O2S1G!u-':!s@%Hg008PS1I!vO$!vo'2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!w9$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg009fS1Jg00:FS1K!t?%Q11O2S1Lg00:fS1M!s<+fQg00;FS1Ng00;cS1OQ11fTO2g00=4S1P!uX%2O4Q1JQ1LQ!sb/Rg00=RS1QO4g00>lS1RQ1LO1S1SO3O3fPfOfNODg00?LS1Tg00@`S1UfOQ1N!u-%g00B3S1V!yF1EQ1FO1S1WO1S1XO1!vg%YO1S1ZO2S1[g00BQS1\!va&fSO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fNfMfLfKfJOCO4Q1TQ1UfP!t?'T!|-$5>S1]g036ZS1^fU!s:$7mS1_!s2&9HS1`!s2&:\S1a!s2%5JLS1bfJg00P6S1cQ1<!u?-O2O2O5!vp$ClS1dfQO1g029RS1e!z_'3<3S1fQ1UfSg03=GS1gQ1Jg02M0S1hg03>]f0O1Q1RQ1hO1O3S1iO4i201gpB0120O2g03@0S1j!sk$p,1PfYO4p,6clientp,1cfUQ!tj$Q1[O2S1kp,1PQ1PQ!}l%lO5g01B@S1mQ1KQ11Q1BO2S1nQ1M!s4%fNfMO4!{,11cO1O3g00JdS1ofOp,1PO2Q1o!y$$1PQ1lO2S1pg00RFS1qQ1NfPg03D9S1rfOO1O2!tQ$8O1S1sO2!zf$KZS1t!~U%YUS1u!so%sO2S1vg00HOS1wO3S1xg00JHS1yQ!{L%_O2!t>$g00ENS1zQ1UfZ!wP']O1g00F^S1{g00H2S1|Q11f`!{m$1Q1w!v{$1!v{%}O3O1O4Q!v&,!|}$~!v&'1!s|'_O1!u6$!{Q/!s%+!#3Q$20O1S2!s0$2!{a%O1S23!y#$VMS24!~k$f]O2O3Q1yQ1w!t''`!v=%t!tA$u!s<'aO1!u\$Q1wO3!w0'!sA%bO1Q23O2p,2loO2!st1b!st%!sV/cO1Q1N!v\&f!wQ&!~}%!sj'g00K@S25!s_1d!s_/g!s_3!sJ%e!t>5e!tn+!sm+!xa%3ENfgO1Q1tg01dAS26g03FkS27fh!||$HFS28O3g03HffiO1!s~$qg00RcS29!#6M%3Σ0O2S2:p,5cr_ofg00T:S2;!tX$!sM&fg!y|&USS2<g00UmS2=Q1~Q!wP'h!sG&WbS2>Q!sB0!t2,?O2S2@p,5lv_ofQ!t2%S2A!s`$X9S2BfI!u0$KVfM!s/$LmfN!zB$YGS2C!t9%lfO!uj$0[kS2Dg00]2S2Eg00^BS2FfaQ1kp,2gpp,2tpf`f_f^!}z'Ng03[mS2G!v~-n!zL6!zC&H!s,%IO1S2JO2S2K!sP$!sG,L!wN$\MS2MO2O2!t5%g03]\S2NfoO1O2f]f\f[fZfYfXfWfV!tY&2K!sU'Q1V!xu&S2O!s9%!~o%S2PQ!#5n/n!y3%!uA&!u63:O1S2QO2S2RO2!#4e'2MO2S2S!th+_6S2T!th%!sp+Q2GQ2RQ2LO2!sV$O2fTfSfRfQfPOOfM!sc'5F;O2S2UfLg00`fS2VQ1=O1S2Wfjg00aHS2XQ1UO1O7O2fNO5fLQ!#>0~!#>0-!#=/5n!||,q!||0!#=\6oQ1QO4Q!#=J%mflfkODg00N]S2Y!tz'1cfmfl!sd9!t9'r!t9Dp!t9/S2Z!zn%t!uC%O7Q2Y!v4,!uq+fm!us$fl!y%'3uspO2S2[g01=1S2\!s`$g01>MS2]Q1UflO2!s8%?_S2^!|J%nflO3!s<%A0S2_!sN$!tG$Q1[O4S2`!sC$0OUS2a!u/$LQ1mQ!#7k4g01BWS2b!uM,0O3O1g01C4S2c!s=14S2d!#30'oO2O3i212pnpB0121Q2Z!tb'CQS2eQ1~!x}/1cO1!sc+nO2S2f!sU$Q2eQ1n!#<H4g01DIS2g!sW-h!sW&<!#4G&fO2Q!#4U&!t:3O2S2i!sA$LQ2ZO2!~7$2YQ1tQ10Q1nO1S2jQ2hQ!t1&!#55+k!t5%!#<u&E`S2l!tT+Q!s2&!sU,m!sU,Ag01G4S2n!sU-n!sU2oO3g01HHS2p!|\'!wP$Q2?Q2fQ1SQ2ZO6!t~%!s$3g05hoS2qQ1Ug04W:S2rp,5nstepg03NDS2s!}]$Q1>g01:F!}e+DSp,2ISO3S2tO1S2ug05jCS2vfqfpfsfrO4fng018DS2wfQO:f0!|;-ofn!{f6q!|;,t!|;Dr!|;/!|8Ip!|8%oQ2[Q!{}&Q!{x%o!x8%!{s'qfo!y/&!{n$o!{n,!s;$!{f1!{$-rO2S2xO3!z}&!u'8!uX'u!uXDs!~m1y!{C,!{m=qO2S2z!{m@!z]'!sR%{!{h3z!{h&!{P+y!{P02jQ2{Q!{80!{#'fqO2Q!z{0!zj'!s@%!vr$!za6z!za$y!za;!x;:q!x;%p!x;5p!x;1rfp!x;/p!x;KsO2!x8>s!x8,v!x8Dt!x81|!x8@x!x+I!z&$}!x+3x!x+3|!x+4}!x+:r!x+<r!x+?x!x+$|!x+9Q2qQ1UQ!#3[+Q!#3V&2uQ2vfuftfwfvO4frQ2wfU!#3,$!x[5s!x[%r!x[5s!x[1ufs!x[/s!x[KvO2S2~!x^>v!x^,y!x^Dw!x^030!}pGuO2S31!xjI!sR$2!xj231!xj230!xj332!xj:u!xj<u!xj>31Q1SQ30!xj;!wj't!wj1vft!wj/t!wjKw!}G@w!wg,z!wgDx!wg13!wg@~!w[IvO2S34!}G3~!w[33!w[44!w[:v!w[<v!}G?~!w[$3!w[7!}ECyfxf{fzO4fvQ2wfYO:f0!x2&v!x21yfw!x2/w!x2KzO2S35!x5>z!x5,}!x5D{!x516!|vGyO2S37!xAI!sR$8!|v37!xA36!xA48!xA:y!xA<y!|v?7!xA$6!xA9!w[,zfx!w[/x!w[K{!|g@{!wX,~!wXD|!wX19!wX?35!wLI!yJ$:!wL35!wL39!wL4:!wL:z!wL<z!wL?5!wL$9!wL5!|eC}f|p+01@f~O4fzQ2wf]!|h%!w~&|fz!w~/{!w~K~O2S3;!x%>~!x%+p+01B!x+C!ts$!x/1<!|aG}O2S3=!x;I!sR$>!x;3=!x;3<!x;4>!x;:}!x;<}!x;?=!x;$<!x;7!wN'|!wNJ!vU$!|Q?!vv&!wQ-C!wQGA!wQ1?!|Z@;!wEI!yI$@!wE3;!wE3?!wE4@!wE:~!wE<~!wE?;!wE$?!wE3!|XB!{+$!v9$p+01D!vh%4f~Q2wfa!|a%!x$$~!x$NCO2S3A!x'AC!x'0F!x'GD!x'1B!|VF!}Z&S3C!x:H!sU+D!x=3C!x=3B!x=4D!x=9!#3,&!x@8!sC+!xC;C!xC$B!xC5!wIBD!|KCD!wF0G!wFGE!wF1E!|K@A!w7L!yD$F!w73A!w73E!w74F!w7=C!w7?C!w7?A!w7$E!w71!|RFF!v@$p+01H!vo%4!t9$Q2wfe!|U%!wu?FO2S3G!wxAF!wx0I!wxGG!wx/!wu@G!wuL!ty$H!wu3G!wu2!t];!u8-J!u8GH!z21I!xs4H!xs=F!xs?F!xs?G!xs$I!xs3!#3sEGO2S3J!vkL!sU$K!vk3J!vkGH!vk0K!vkGI!vk1L!vk4K!vk=G!vk?G!vk?J!vk$L!vk/!|^FJ!u#$p+01L!uV%!|^$GQ2wfi!|^%!wQCIO2!wNLJO2S3M!wN2!sr-!sF$N!w]GK!w]0N!w]GL!w]1O!w]4M!w]=J!w]?J!w]?N!w]$O!w]1!vKHKO2S3P!vK=!sF$Q!vKGL!vK0O!vKGM!vK1R!vK4P!vK=K!vK?K!vK?Q!vK$R!vK,!{$FN!t}$p+01P!uT%!{$$KQ2wfm!{$+!w1BMO2!w-=NO2S3S!w-GO!w-0R!w-GP!w-1T!w-3!ts-!{~$!w:;N!w:?N!w:?S!w:$T!w:/!u~9OO2S3U!u~GP!u~0S!u~GQ!u~1V!u~>O!u~?O!u~?O!u~?U!u~$V!u~'!z8FR!u/$p+01!t+$S!z8%OQ2wfq!z8%!vd6Q!t'%!vaCR!va0U!vaGS!#?l/!v^=R!v^?R!v^?R!v^>!uY-!{_$S!ts<!uN-V!uNGT!uN06!uP>S!uP?S!uP?S!uPIS!uP>T!uP0W!uPGU!uP5!z5FV!sa$p+01X!t8%!z5$SQ2wfu!z5$!v64U!v6?V!v6?V!v6IV!v6>W!v60Z!v6GX!v67!u16W!u1?W!u1IW!u1>X!u10[!u1GY!u13!x?FZ!s_$p+01\!t6%!x?$WQ2wfy!x?'!uo1Y!uo?Z!uoIZ!uo>[!uo0^!uoG\!uo5!tj6[!tjI[!tj>\!tj0_!tjG]!tj1!wYF^!s]$p+01`!t4%!wY$[Q2wf}!wY+!uP0]!uPI^!uP>_!uP0b!uPG`!uP1p,5CALL0g01fj!tB%!$8h%2m0Q2[!$,;$5Q2!#a_%!$93%2log01KKS3WQ1<Q2[O2S3XO4S3Y!x4$oQ1qQ2mg01h?S3Z!$CZ'S3[!sF'N!sl'iVO2S3\Q3XO2S3]!sF+Q3X!$Gz%1jlS3^O2S3_!{@&1u!sD'Q1wO3S3`O2S3aO2S3bO2S3c!wxFc!vR$p+01ep+01d!wx%`Q2wp+01C!w{$3YQ3cQ2YQ3[Q3b!s{Fgp+01fp+01ip+01h!s{%d!s{&G!s{%!sr%YQ3]Q3a!s{Fkp+01jp+01mp+01l!s{%h!s{&K!s{%!sr%YQ3_Q3`!s{Fop+01np+021p+020!s{%l!s{&O!s{%_Q3`g01Ie!w>&!x]%1kO2S3dQ1[O3g01L5!sD'X!$<@%3g0296S3e!s<%Q11!yT3f0O4i221zpB0122f?!s`%f0O6!sQ3!sz&4Q!su/1oQ3\f0O2!sf%S3ff8!si&1O6!sE%!$=u&!s_31Nf0!$P+$3gQ3^!sj,hf5!sj&2!sj%!$VZ&!z$%3^!sr3!zJ&!su&!zI$!sr'i!sr+3O6!sP+!su-S3j!sW%,6Hstk_cg01lDS3k!$K%%N!~&$YO1S3lp,9cstack_ofQ3kO1O2p,8!s8+!$Iy$p,5HcstkQ!si+w!s^6g01PlS3m!#EA628O2O2S3n!#EDC29!#4$-2<!#4$E2:!#ED0S3!~n$pO2Q1og01O5S3qQ3nO1S3r!~]$qQ2iO1S3sQ3qQ3oO1S3tO2S3uO2S3vg01QSS3wQ1B!yv$<Q3q!sp%R8S3xQ3nQ3rg01RZS3y!wz$rO2Q3pQ3ug01S4S3z!sa$!s%%1!s%%g01SZS3{!t@$!s%$1Ng01T:S3|Q2iQ3sQ!ss&sO2S3}Q3oQ3t!s:'tO2OBO<fVO4Q3vQ!w':9!w'%~Q2A!ur$!t7$~O1S40!um'@O1S41Q3q!$OL01S42O2S43O2S44Q!ur4Q3xQ3~Q40!t_&40O2S45Q2AQ43Q!uf7Q!ua1Q3|Q2@Q41!sg'!ym%!tQ,Q42!sA'!tX$6OBS47O<p+01@O4Q44!ul'!$DF$nQ2kO2S48p,5f!zj-S49g01T]S4:!uz%!uo%48O1S4;!uo%!sV-1S4<O2S4=!sK$:!sh%>!uw949Q4=!ucK48Q4;!uH';O2S4?!tH0Q4<!sD'<O2OBQ4:!tQ'!xc'!t_,@O<p,4FRB0O4S4AQ4>!v'%g01V5S4BQ4Bg01VTS4C!uJ%D!$Ts1!v#$P!$g2,4E!w-&F!ub:DQ4E!to'E!wr646!tb$Hlv2O4S4GQ4Fg01W3S4H!w3&I!#30$!ut&JQ4H!uT%!s<%!uT-KQ4H!zM4L!sd'!tt$MQ4H!z{&N!s?'!sb$O!sb%!x@1P!sI'!xI$Q!sb$!#3w<B!#3w/E!#3wFC!#3w14R!uN0R!w9$4H!#3l$4S!sA'sO2S4T!t]'!}q0C!}q$4UO1S4V!sq-U!vA%Wg01WXS4XQ4E!tm$EQ22O1S4YO1S4ZO2S4[!$^X$!wt$S4\!uy'ZO!$^q%g00O8S4]Q4E!s<$S4^O2!$nk%4_!s/'`!s^'!sl$ag00[OS4bg01X@S4c!sc%f1O3pB0000i232HapB0123S4dQ4aQ4b!si'^O2S4e!t$%pB1!sI$fg01XdS4g!$d-+4h!sW%!$e=,w!s@$!s1'vO2S4i!sn+!tv$jQ4g!#;9-4k!sk'!#=0%!sb&!sB$l!vo'jO2S4m!sp1n!sp$4addrp+02J!$bh'o!$bF+!s?&O2Q!sr+!$cB'p+02L!s[&!vo'!s+%f4Q3yg01Z5S4og01Z[!vx'O2Q4\eS4pO1S4qQ4_!#3P&Rg01[<S4rO1Q10Q4rO1g02g2S4s!#9:$[hS4tQ11f!yE$uf!sE$PS4v!$fe$4S4wg01\FS4x!s8$g01maS4yg01]HS4z!s;'^3S4{g01^RS4|Q4|g01_2S4}g01\dS4~Q!sQ&Q4{Q!sG$Q!sB$_RS50!tX%aGS5!#:w%`=S52!u6$6O2S53g01ajS54!s9$P!$ve1!s%4!}k%55!$gn&!s$'S56O1S57O2S58O3S59g01nES5:Q!t<&!#4|%2S5;O4g01bMS5<O7Q2VQ4|O1Q!u=9Q!u8$Q53Q5:g02i8S5=!s7$;Q!u%%3lO2S5>O3S5?O4Q5<O7O8g01bm!su,}O2S5@g01cOf0f2Q3yQ26g01daS5AO2Q1t!s6%eAf0f2O2Q5AO3dg01em!u1$wf1O3O4S5Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}&$7i284__x!#E>$8!y\'!#E_%57O2f!#8K$f1Q1qf2!uQ$!zc-127!s+$8f!$`?-fGO3i297__arith!tF$9i2:8__sat181!s8$:i2;!s8&77!s8$;i2<!s8'8!s8$<i2=!s8'9!s8$=i2>!sn'0!s8$>!st'?5cstr6!s5$?i2@!s5$5!s5$@i2A!s5$4!s5$Ai2B!s5$3!s5$Bi2C!s5$2!s5$Ci2D!s5$!tv%Di2E!s5$!t=%Ei2F4cstr!s4$Fi2G4Hlv!sB%Gi2H4FRB!s_%H!s:'I4Hbd!sH%Ii2J2H!s2%Ji2K1!sK%KQ1!$WD&q!#4D%!w0%g01fLS5CQ11Q2m!wc'qf0Q!#Qq,!#IO%5Df@!#YO,2!{_$EfM!#JO%qQ5E!s\/g03df!#S^%2AFp+028p+026fjO!$o@$!}0D!s%bE!s%?4Y!~-3O1S5F!s;5!s$SS5G!vD/8O2O2!#DI%3~!#J}D:!#>+/=!#>+F;!#>+15HO2S5I!#8r$!#H%%sQ3qQ5HO1S5JO2S5KO2S5L!#Go>45Q5IQ5K!#GdK!#JB$}Q5HQ5J!#By%5J!#J7%WO4Q5L!#J7::O2O2S5M!#J7-5MO1S5NQ4!uI$O!ty95MQ5N!t:'NO2!#Ig%!#Hg&AO4Q5OQ!#Eh$4GQ4FQ4IQ!#Cr,4KQ4LQ4MQ4NQ4OQ4PQ!#BmC!$84/2!$84F2D!wg3P!#Bm-5P!#=P$SQ!#BZ9D!v<%Q!s[0Q!s[%[Q4`Q4dQ4fQ4hQ4jQ4kQ!#>q2K!#>q:K!#>q=M!#>q7Q4qQ4_p-0!xx,11Q1JQ4rg02dHS5Rg02e4S5SQ11g02e]S5TQ11Q4B!s%$DO1S5UO1S5VO2S5WQ!sO$Q!sJ%5UO2S5X!s4&4CO2S5YO3S5ZO3S5[g02fFS5\O2Q1RQ4rO1O3!#?l&Q4s!sZ$!s+%!#?T$f4!s65uO4S5]O4f!sR<!s<3tQ11f!w|$^O4S5_!s|7!sJ$4O2S5`O4S5aO4O4O4Q!#@r%Q4y!#=~7!#>=@4!s+$GO2Q!#?7'2!xv$b!#>2%!#?,+!t,W!#?9$bQ!#A<@56!#554cO2O3!tc$3!tXh!tO%wO2S5dg02gnS5e!#Ax&EQ1EQ2HO1S5fO1S5g!|s$5<O7S5h!tEBg02@oS5i!taV>Q!#CK-20O1S5jO2S5k!tL&g02ASS5l!sk7f6O6S5m!#CnK!#E]I!s%J!#;8:5Q!#:{hnO2S5o!xm0O8!s$%Q5@Q5BpB212!#A>$!#AS$6!#D9$!#D1$i2L4__x!#ac$Li2M4__x4!s4$Mi2N4__p!#Di$N!#3k3oQ5Gf3!#4u%qf4Q5c!#Dn&yQ1w!}6%p!#jc%3l!s6%qf7!sX%5nf4!#4z0!s+2!#EB'!s+$L!s+$M!s+$Nf0Q1y!#An%4^O2S5r!#=y-LO2S5s!#6:,NO1!#F,-CfDp+01]p,3USPO!#E?$!s+%:!s+$;!s+$<!s+$=!s+$>!sD-?!s+$@!s+$A!s+$!w&%C!s+$D!s+$E!s+$F!s+$G!s+$H!s2-I!uw%!#CU&!#eM+5khS5t!#eM'!#eE15tO!#eE@!sa+w!s^6!#>&:<!#:l$u!#AAD=!#<X/@!#<XF>!#<X2vO2S5w!#?;+uO1S5x!#AI,vO1S5yO2S5zO2S5{!#?N9uQ5x!#?N&xO2Q5wQ5z!#AQTvQ5y!sm'y!#AQ%ZO4Q5{!vM;=!vM%|!#AQ/|O1S5}!#AQ%~!u%:|Q5}!t:'}O2S60!#AT1DO4Q5~!#ATp!$IH/2!$IHF2!$IH02S61!#@w-61!#ATAGO2S62O2S63O1S64!sa-3O1O2S65!#A]HN!#A]:N!#A]=P!#A]=!x~$!#@7$!#@5+tQ11f!te$6!#>^+!#8n?!yk$53g03f>S67Q!#9&+VQ1WO1S68O2!s9'lO2S69O3O3g01``S6:!sg+!sI'ZO2S6;O3S6<!#=V&!#7_?!s[$!#q|$Nf0g02j]S6=Q68!t<&>O2!#s_%Z!$TP$1127!#T_&O!#Qb$!#5D~!#5D5!t|&!#7Y%6>O2S6?Q1[O3!#tt%6?Q3iQ!#RV$3j!uX+f0!#|C$6@!#RR$p,3U16Q1uQ6?!#}$%3fa!s}'8Q1l!}m&5|!#4}D>!|%0A!|%G?!|%3AO2S6B!#:p%}!#4u+6AO1S6CO2S6DO2S6E!~r?60Q6BQ6D!#4mS6AQ6C!#3Y%6C!#4m%[O4Q6E!#4m:>O!}Q$F!#4m-6FO1S6G!#4m$6H!ty96FQ6G!t:'!~B$I!#4m1EO4Q6H!#4mp!$T}/2!$T}F2H!wj3J!#4m/J!#4mAHO2S6KO2S6L!s^0L!#OFLO!#4g:O!#4g=Q!#4g?!#4d2!#LY$!#4_&g03gBS6M!#H$T69Q6:Q5d!#Dh&6!#4%:!}z'l!}G&Ng03gfS6O!#i1%!#]y$!#3]~!#3]3O4O6Q1[f0O!#a:$K!$0`+1[!#5b%P!%OG%1!$1B&[f0O2S6QQ1y!#5i'!{x$Rg027ES6Sg00QmS6T!$2\+1!%QR4!s5/!s;2!sD-2IO1S6U!#I=DO1S6V!t6-!sj+!}P$WO1S6X!sP,YO2S6Z!#H8%f1Q1qQ!sd05Q!sT/[O2S6\O2O2O1Q4b!~w;?!u}%]!#66D!$oz/2!$ozF2A!}J3^O2S6_!#40+]O1S6`!#6>,^O1S6aO2S6bO2S6c!#4C9]Q6`!#4C&`O2Q6_Q6b!#6FT^Q6a!sm'a!#6F%]O4Q6c!vM;@!vM%d!#6F/dO1S6e!#6F%f!u%:dQ6e!t:'eO2S6g!#6F1GO4Q6f!#6FpI!wz0L!wzGJ!wz3h!#5f/h!#6FAJ!v?%i!s[0i!s[%g!}W,j!#5b&[!#5p-6PO2S6k!#vw/6l!#6|HR!#6|:R!#6|=T!#_D@!s%%!yb,1!#_J%Q5R!#^o/4BQ5VO1S6mO2S6nQ5[O3Q!#^_F!#]W15aO4f4Q!#^W95_!#]dF!#Y_W!#Eq$!#]s$1O2S6oQ6;!#\L2!#YB0!#\QV!#WV$k!#]Eg!u%%kQ58!tv%6o!s}hdQ!#^4+5Q5jO1S6p!#^++6q!t,C!#^#\!u8+S6rQ!#]j97O6!uX-!#>99!tQ:!sy:8O6!#{HDe!#c0&4Q11Q6V!#LX'6[O2O!#\p'7O6!#\t&!#\vH!#\n$!#\f$!#\^$i2O4__p!#uD$Oi2P4__p!#]>$P!}I9!$H=&f2Q1ZO2f0O2f4!#Hj%nf2!~q&Nf3!#{0$!sA$yQ1wf6O2S6s!#]@+!s6$tf9O2Q2Yf;Q1yf5Q!#<2$Q!#A$&!s+D!#]V=!s+$O!s+$Pf0Q1oQ6ZfEO2Q5rQ1yfE!#?~&!#4O,U!#]Y0EfDfIfOp+01d!#]]%!#BH$!#B`Gi2Q!#|B&!#{I$Q!s+$!#Breg02ldS6u!%'H$!#A{,g02;CS6vQ6Y!#a['!#@I%v!yR%!#@/&O2eg053HS6wQ2\!#TI$xei2R2Hx!xl$Ri2S1!s1%S!z8$RQ6x!w=-SQ2YQ2!$I@&1^p+02AO1g05mES6yO3!sC80L4S6z!sC;MHS6{O3!s@54@6S6|!$bR+!sc&g04G7S6}!sN&!#E\$!t$+!s>-!#<t%3!s@5!%g+%!t$$!$LsD2Ap+02@p+02Cp+02BO4p+02>!$Ls%aO:p+01I!uT3CO1Q!v17!s>$z!s>:!v#3!s;$!uz5!uC&D!uu:D!uu<D!uu3g05nYg05o;S6~g04?YS70!tK&E!u8%2g04FYS71Q!s@1zO2S72Q70!t&&E!tD-!t}$S73Q71g05oXS74Q72O1!sT2!%kU&O2S75p+01L!$\k'26Q73Q28!u7%26Q75!s4$!$[H'26Q6~!ta,F!t{&Q!tv/F!tv+6!tH,F!tv3!t401Q74Q76!ty/F!ty1!sU%!yMEF!u]$p+02Hp+02!%,&$2C!yM&f!$e&'!u>1H!u>7H!u>&!tb,H!u;F!sd'I!sd&!uJ/I!uJ8!zP1J!{$:J!{$:J!{$7J!{$-S77!sZ3K!sr:K!sr7K!sr08f6!sD5y!#^6'!s;%LO!#:a$!w-,f0!v~$S79!w%%f0!y9&:!v<,M!v|/S7;!vA+!#^j$f3Q6yf0!$Ta$!x-+6y!t#&<!x&&6y!t$&=!t$,L!w~93e!sn'!sc%=Q!tC'6Q26p-0f0Q4bQ6Oi2T1bn0112T0002!$C?$U1e!tg$US7>Q6uQ28!tk$6Og054\S7?!v|3N!w<:N!w<7N!w<-!$YC$212Ki2V3E!$7>%Vi2W1E!tQ$Wf0O1Q78f0!s5,n20010!s#$2110!s3&Q77g0606!|?,J!zW$!vD$!x>%!|?$G!|?%!|S$1kg03O\S7@p+01jO!xG%DQ2EQ!|}%=!%z0/p+02<p+02;p!$35$!%w+,!%w|'p!zc&2JO2S7A!%wB-S7B!%x&&Np!$+s&S7Cp+029p!$7L&7p+026p+025p+02!u'$3p+02!%xE&7AO2S7DQ2OQ!%y^1!tJ&O2S7E!%yd2!tf+QO2S7FO2S7Gp+021Q!%yZ&Q2T!td-H!uU07F!u?1!vu$0p!$`a-!$a^&Op+01iQ2Up!$af$Wp+02FQ!%yW,S7J!w/%g03mmS7K!%zE&61]S7LO2S7M!w?@7BQ7C!us+g03UAS7N!}n,g03VUS7O!s5,WkS7P!s5,Y>S7Q!uc'4O!%|?'P!#[j/5g!#[<,7RO2S7S!sP-!#~b0!#[S'6pO!#[|42S7!v{$!xA4!x6+7EQ!wW-7HQ!w&>p!$fi'g0637S7U!w&$OSO2p!$f4&Lg042<S7V!#d^+!{X$Q7J!sJ+KO6Q2D!{[3>!wB4=p!wG+!{[=K!{[+W!yB/!{X0LO1!tq$2:p!{ZE!{U'WO2!{R:!zi&X!{R7K!{R+Y!tA%2!{O3!#gN$!{L0Y!u0/p!$hu'!wJ2!{I%j!{I&i!{I&G!{I,f0!#7&%!vt-?!vt4>p!vy+!vt=L!vt+Z!}81[!vw0M!v$%\p!|3+p!w#@!vz'ZO2S7]!v}:!v?$S7^!v}7L!v}+_O2S7`p!wx$!w$2!td&a!w'1_!u?1bp+02!w38!w-%k!w-&j!w-&H!w-,Q2Dg043QS7cQ1U!{-&7KQ!#3E5?p!w8+!w3=M!w3+d!{%<!#zq$!vL'Q!#3}'NO1Q!#3x$!s0$P!s0+Q!s\'4O2Q7SQ!~g%!w\3!su'd!{S<M!zm0!u+3!wQ$e!zs%4!wN3N!{P5e!{P3!#4>$p!wM5l!#3=%Up+02IOSO2f0O3i2X2mspB012Xg064S!$K6,!$pO+p,1P!yK1!w\0!$sk%f@fCfEp!#=I&MQ1`!uN'1a!s0+!y>$BQ7X!t~%!x?-p!#8m0p!{`A7^Q!zm'!z:>p+02Hf|fBp!%%#'p!%%;'Q6S!#@y2M!#F[9M!#AQ9M!#AQ6MO!#N]>M!#N]9M!#N];M!#N]2f9f8O4Q5CQ26Q28Q2!#EI+f0!#I^2N!#I^5N!#I^0!#FE-T!s}8!#Dk$!sM03y!sM%!#K[%!t@-!vK&2S7f!tC/M!tC1f3O!#LR0!wB&!su%f!#Fi%f4!#Gv'!xr%!|5$8O3ep!${y&AObf1!#tC$012K!{3%Q2DQ1D!#3R?!#7_-7[Q7\!~m6M!~m+M!~m+M!~m+M!~m3!zd5!#7;&!zm-2SQ7a!zsB!|a&!}e&HOSf1O3Q!&Aw%p+02Kg046;S7!ux$nQ!#Fy$m!#3#$tQ2Df2O2f1O5!#:^%!ux9@p!}8+!#6L<N!#6L'h!#6L;O!#6L9O!v]+O!v]+O!v]+O!v]3!~M3!su'h!#6L;N!#6L:N!#6L'i!#3o$5!#6L2O!#6L4i!#6L2!#Ci,p!wo0!#CG$!we&JOSS7jQ2D!wg/MQ!wb$20!wb&o!wb-0O2S7kf3O5!#V/E!vS%p+02Rp+02Q!#Ln$MQ2wf4O:i2Y3HA1pB112Yi2Z3ms!$D,$Z!t[/L!t[%1o!t[&n!t[,Q7jO2f2O5!$ch&65n!}]'!&FX,7l!sW&!~x$7lO3Q5Cg048bS7m!u$'O2S7ng04:!&_=&4=hS7oQ11Q1!sk$pQ2ug04>GS7qQ!s^&O1!#u\$!&:K+p,4gops!ui$!yb,Q!yb+Q!yb+Q!yb+QO1O4Q7RO8S7rQ7pQ!tE'Q7nf0g066KS7s!vd,p+02T!t$&SO1f0Q1_!s2&!#:V%S!#:V'SO1O8g04<WS7t!u,DQ4|!u\%M^S7u!sUDg019dS7v!sE&!uA$2O6Q4|Q!t;LQ!t6FQ!t1/SO2O6S7wQ4|g04D4!sdE2uQ2VQ2tO1O7!$rx$S7xO9!s1%O9i2[3rfdi2\3fd'n200112[00021012\1112!#mn$[S7yO5Q7n!{`?f0p+02NQ2wf5O:i2]1m!sc$]!$9g%7U!#Z\%11f0Q7U!#Yx&!#}|%7UO2p,6cpc!$Gs&p,6H!s5$!%/v&!sE1!si$!t&0!|J-P!~#&3!|J%22!{v%z!#9R?Dp!#g>'!#6X<R!#6X'{!#Gr0|!#6[/S!t?%}!#6^5S!{z+S!{z+S!{z+SO1O4S7~O2S80!#6d+!#BG2!s{'{O2S81!#6g9R!tS$8!#6j7R!#6j&83O2S84p+029!#6m2!u<%85!v,083!uo086p!#PY>!#6}$!y3&OSO2f6O5!#_b%!x_2!%7s$!x3,O!x3&2!x3&1!#5W-!x08!x'%p!$/r$!x0;Q!x0'87!#;b;R!#;b9R!x&+R!x&+R!x&+R!#;b2!#G@2!su&87!#;b;Q!#;b:Q!wv+8!#;,$8!ws3R!#;b388!#;b2!#]w;!#@X%!}71+02M!wy$5O5g067!%Eb%!~Z&p,5Hnob!~_%!#41'Cl!&Vb2!u9%!&Vi7Q7pQ2uQ!#9NITQ7~Q7RO8!#8y3Q!#8t$!zr%p+02V!wv&U!#8t,U!#8t'U!#8t'UO1O8!#7ZNw!#82~02UO2O6Q!#7K-!#7=>p!|3$2w!#662!$W<1Q4CQ1w!s+$!$416Q!$4d/TO!$4dER!$4d-S89Q2\g02o_S8:!u\'!xd$Q89O3Q7p!sl<!tG-!%\pF2!%\p/S8;!vD%!z5&2StQ1@!&v`>!%P?%=f7Q2P!#tN'1=f6!~G3_!~G+_!~G+_!~G+_!~G%!sh/5Q7S!s6&jQ1Uf9p,1!s\$`O4Q2Y!&oE'f;f:f8!&n/&5!sW$mQ!&nz,p!{&'R!&o$0f;O!&F@%1o!sJ%!%0h$!#~z%pQ1qQ1!#9r$Q1!#8M+Q!&nj$!sM$x!s+$df9O1Q!&r0&Q!&r'$:Q1gQ1iO!$bs$!&F[%!s$3!w4&!s+:i2^2a!zX%^i2_2a!#FR$_i2`2a!#mZ$`i2a2sp!s2$!%3f$]i2b1!#Wr$bi2c1c!s1$c!x@5RQ1~O1S8<!tM;Q7p!sW/2Y!#3%'p-0f!wp-1!xZ%f0O2S8!&6X%1oQ1wf0O2Q1yf0Q!%6N$1P!%75$8>O2S8!$CA$8@!#9y$!sn$2OO3i2d1ri2e2fd!}a&d!#p'$12e10122Q1df1O1O2i2f3a0'!uW$fi2g2m!s2%g!u<+12dS8A!#@%B7|Q!#?>$!#>^?!#>S'82Q!#=t,85Q!#=GGp+02Np,1c!#\@$!#B1$zf6p,6HopenFQ8!{H+T!#@gJp+02Gp+02Ff8p+01dO;g04^Q!#984!#9&%!&h{p89p!#NY/N!#;:%3HTPOFQ6S!xG%Q2P!~|1Q80Q80O3S8B!s:,7S!~O$S8C!~R+!vR'!v3%O4S8D!~X/!tt$+02OQ!&zo&lO5S8E!~a9!vF%!&zc8S8F!~f,G!&nv%8G!~i6G!~i&F!~i-S8H!~l/p!#\I&!~o0!tw&!~r1S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2S8OO2S8!tZ$QO!#IN$=Q2PO2Q6SQ8BQ8Q!s:&80!s:&CQ8P!s:&7S!s:&DQ8!#lR%6SQ8EQ8!wm$i!s4$FQ8Mp+01h!s4$GQ8Lp+01g!s4$HQ8Kp+01f!x7$xQ8Jp+01e!s4$!u[+8Ip!#e,'!$zM$!s$1g02o>Q1~!s%$K!#3E+0!$:b%!u{$RQ2Yg03AF!vF&Rf2f1O4g04_!$p,+T!s;%!$Fi&i2h1Bi2i1n!#3+%S00012012h12ii2j3pat!w-$jO2!#LD%1[!s+$!%42'f0!$n/5!%3o&!$MY:!wU$SO2S8T!$Q'/89O2S8UO2S8VO!$Mr&8TO1S8WQ!$P0'8UO1S8XO2S8YO2S8Z!$N,88TQ8W!#O/%8WO2Q8VQ8Y!$P0S8UQ8X!sm'X!$P0%nO4S8[Q8Z!uX;QO2S8\O2S8]!$P6-8]O1S8^!$P6$8_!u/:]Q8^!t@'^O2S8`!$P61XO4S8aQ8_!$P9pZ!#A2/]!#A2F[!#A20bO2S8cO1S8dQ!$Ob'8!&pY$8e!$PB=[O2S8fO2S8gO1S8h!sd-g!sd%iQ6jQ!$OpJcO!$kG%8!$Pt%!sB1!$Os;eO!$Os6S8k!%0<+26!yM,!s%3!$P#/g050cS8!'</$51L!sH$!#^E'8mQ6nO3Q5W!$P6'!$Pe96mO1S8nO2S8o!sB34C!uC$5YO3S8p!sp&S8q!ss&!s/f!$Qs&!s$5!$R,E8!s65tQ11f5O2S8rO4O4S8sf2!sh7!sN$8O2S8tf8Q!%K;+8u!s5/!s2/!$S7-!sv:7O2S8v!sg;S8wf4!sA-3!uDJ6O2S8x!#7T&!%31`!y^$5>!%0C,!yE&y!$T9%!s>%FO2S8z!$RLHg069GS8{!sB5!$P35g069kS8|!$Pf78|!u488|!u4'bQ6:!u1-9O1S8}O2S8~!$R5&90!$Py9!sk,!%N/'E!':6$9!$/V$92!t'$!$vm'!v6%9!$Q-+g06:K!t#7O5S94O6S95!$TgB!vC6g02nZS96!u$9!$SU58|f:O6S97!$T278|Q90!uwA!u_0!$={'98!u_+S99O7Q!uI%:!uIC!$WT~5;!xE+;!$VY:;O6S9!$Z1c!{b%!%SB&8zO!%:N4!sfL!|q%;Q6;O3S9=Q8yO!%5U2!$WaVi2k4__x!#a}$ki2l4__x!sT%li2m4__x!s\%mi2n4__x!sd%!'-x$N!s+$O!#9VB!%29%f!#{;$!#pU&!#{{&f6f7!#}4%f8!$Gd3S9>Q!#}r':!$E2%7f8O2S9?Q70f9!$D#-S9@!s^&!#E;%7O2S9A!#ID%3lf5O2f=O2Q1of5Q1qf6f!%M5$1of6!#Ia$f7!%$o$9B!sA%!$Y3ck!s+$l!s+$m!s+$n!$YK-f0Q5r!#~C+g!#~C%S9C!#~u%!s8$z!sE,!#>6,fO1!%5s2!#FU3!$Y{-YfMfNp+025!$Yy$p,5LOSTKO!$Y9$!$ucL!$YukQ3dfOO6!#Ht+3ifC!s;&S9Dp+01Vg04aCS9Ep!#nC0p+01UO3g04b]S9F!sD6TO3p+01CQ6S!%zw%!#Pd$2loQ3d!$[8$1!&%e$l!#I[/9G!%VF-S9H!yW'\Q3dO2S9I!sa'NQ3d!$l'$3^O2S9J!#pm$Q1u!s?+1wO3S9KO2S9LO2S9M!#K[1!th+O!%}4'!#KM$f~!v<'6SQ9HQ9MQ!%Xv'5DfYQ9Gff!sD&IQ9L!vc-fQ!#I]$!#H<W8dQ!#Fs'8hQ!#FAC8jQ!#E@G!#DW7DO2Q!#D1+9N!sM&!s/o!#D:X!s+-8xf7!#B?,!s2-S9Of3!sA-2!#BJ17!s64!#Dn$!#C{?8v!t=;!s23!sa/!t0+5`!sO1!#CdF!#BEIQ!#B@Z!%L7'!#s~$!#BM+:O2S9P!#<~'Q!#BEB8~Q6:Q!#Au,!#?7%R!#AZUQ!#AUP9O6!#AR;Q!u+H!#AB-S!u1&!#@uCh!#A?Y!#@j<:!$q@/!#@ge!x:&7O2S9TO3!$u{m>!$u{'9T!#AqP9!s[$=!#AXe!#AP$!#AH$!#A@$!#A2K!#@v04f5!#@v&6!#@v5U!#@v+8!#@v%5f6O2Q70f7!$]t5S9V!#@s%5!#nR$5qf;!#@Y$4Q1q!sc%!#Za$1NQ3l!$sJ$!%QC%1Nf6!s7$Q9B!#@rw!#@l/!#@Z[!#@I+!#@G8p,7Hstk_rtO!#?s$!#@Q~!#@Q:!#>W$1[O2e!#=G-JQ9K!#=%,h!#=%~!#=%=!zJ'!%<?2w!#UHf3Q69!#U8%;!}VQ!sf$6<!sf5!}WI!uL'oQ3g!%wh%Q1NQ1Nf!%J~%9WQ1lO2f!%ws9Q3^!yt'3SPHO!%u~$!#G#~!#G#A9D!#Z$'!#i$0f0g04d8S9X!#e|-!#hy'!sS%!sC'!'S2&9Y!v}$Q!sK&!z8~!z8~!z8:!z,W6<!yz_f0!yy'9W!yg<9Y!yg'5CEIL0!yi~!yiC!yA-PO2g04eM!y5-!s=$fbO4O6!#N<,2jQ2k!s+$!&>?+f0O2Q4CO2Q4:O2i2o1!#;G$og04S1S9Z!sS&48!%p9$9[Q!&>R,4;!%jr$9\Q!&:%'!#mP89[Q9\!&>5P4?!$0X%!#n-$!t7%]!&={04@O<!#Lv~!#LvZ!#Ly3!#j?'6nQ5YO3!#L|'^!#L4&!s/j!t@,l!s+$m!#l6%X!%=K3!s$5S9_!#MEJr!#M&/!#i,9!#j^78x!sU<!#jQ?!#Lk%!#ia45`!sU$!s?'8w!sJ68u!#i{hd!#i`,!$ou$W!$o[%9`!#G:m3Q9`!#<b;!#OE~!#OE;9PQ6:Q9!%>i'9a!#jLIEQ!#jD&b!#O=6!#O:m!#iN=a!uSBb!#Nz1!tkJ!yBD!%yY,5jO1!%BH'!#io}!t>%9!%C[+9cQ9!#C:Q53Q5d!z>2S9d!#Mxu!#h2Rw!#LK,1f8!#D'$Q!#gf-;Q!#gF+!#g<-7O2S9ef>O2S9f!#M5'1w!#MF$S9g!#g'~!#g'+9CQ4<!#M@I!&;I$!#;0&;f;fA!#M:1!#fS~!#fS@O4!&t>,!#e#$hfjO6p,4CRB0Q1o!+&I&!&RK$2:!%wS'8!%Z,08;O2S9iO2S9j!xJ%8^!$/x+9iO1S9kO2S9lO2S9m!$,o>8`Q9jQ9l!$/pS9iQ9k!#?N%9k!$/p%oO4S9nQ9m!$/p:R!#nM$o!$/m-9oO1S9p!$/m$9q!#AC9oQ9p!t='pO!&8_2YO4S9rQ9q!$/jp!&rb/2!&rbF2!&rb/S9sO2S9tO1S9uQ!$/+'9t!#8,$v!$/j=\O2S9wO2S9xO1S9y!sd-x!sd%z!$/jNd!$/j&9{Q!$/j2dO!$/j<f!$/j89|!#CXM!#C7s9^!#Bq@}!#Bq78s!#@t+!s=/t!$+V/!#B;J!#Aj$u!#A|,!#BM:3Q!$+~j2!s+$fO2S9~!#:X,!$&<$7O1S:0O1S:1O2S:2!#B:g=Q11Q:2Q9~O!&8iP!$&}D!$$|}6rQ9<O7S:3!#=YId!uR0S:4!#=N~!#=NGf1!&5i-!$vu%!#~b09?!#dd$9!#dd4:5!#=t-!#dd$8f9O2S:6Q70f:!#~\/:7!#~\08O2S:8Q!#>2%!%Xe$:9!#>'~!#>'+!#~0'h!#~0&::!#>:%h!#>:-h!#>:/gO1Q2:!#Vh'!#<3-9!#6P'eO2!&7W$mfNfOp+026!#>Q~!#>QF!s+$Kp,4LVB0Q1oQ43g04hKS:;O2Q9Z!#BS$Q8^Q3q!$=u%S:<Q!sD$!sA+1wO2S:=!s<%3w!yY+Q11!%FW%!&g/$1!%W6$ia!yu%0O2O1i2p1y!sJ$!$XA$SQ:<Q:!&n'$!zT5N!sy0!s19N!sS&3y!t=%j?!tH+jb!#EZ$0O2!$K=$012]!s+$iQ8^!#?t%!u_&Q1wg04kF!#?u0!#?o$!tG9B!#>\%3qf0O1!t,&S!#X^%9]O<OBQ:;Q:!&p'&:;O2O<Q!#@=$!#>zW9uQ!#=Y'9yQ!#=#C9{Q!#;~J1Q!#:c9!s+/5^f9!#:L,9!s='`f9!#9i%!$B+=!~k$>!sg/S:?!s51@!s5/!#}2@t!tX3!sl,A!tg+8r!sw29!#;p1!s658v!#<$h!#:[$!vw$!#;{$6XO2!#Px+6WO1O2O3S:B!#;}f:B!#W-O!$?qW!#}=Q;O6Q!$>h+:C!#<j{9c!#|O:<O6S:DO7S:E!t&+!#S$xi2q4__x9!s4$q!s+$!#<fI!#iN$Q1Nf3f4!#xv+!#zC$!%mQ$!#<p,:!%_`$f:!%]44!#<m'!%YV%f9f:!#zS$;!%^I7yQ1w!%n#%Q9ef?O2S:FQ!#Si}q!#<j4!#<XJ42Q4!#Sr&:;Q3q!#L+4e!uS$1fBfD!#<[2!#;q$!#T-~!#T-;!s-$Kf!$kO,DQ1eQ!+k<'!s0-2Y!$}~&f0Q1CQ4b!$l2%2D!+Jq$oFS:G!'7<$!$g@/g020_S:H!$gXA!$gP;f1O9S:I!$gz&Q7p!$k42!$~v<W!$~v&:J!$~v;XO!$|r+:JO!$}|:WO!$}|9W!$}|&:K!$}G$>!$}|2!t0/!ts%:K!$}|2=!$h9&!${W%,2loQ2\Q!$wD2!#Si7V!#TD/Y!#TDFW!#TD/:L!$xB=!'N&/2!'N&F2!'N&/S:M!yA&8Af4f3f0ORg024oS:N!xP&Q3d!$ns'Sg026GS:Of0O1O6O2i2r3ms!$q/$rf1!$w#%!'QE-f0O2S:P!#\<-TO2S:Q!$s0+q!#Fw-TO2Q1wO!+_\+!sf$RO!'Ow4!s@%S!$C?-!t$$TO!'M=4!sR%U!'I6,!sR%V!sR%!#[D2!sU%WO2S:X!#vI&!#39/!sc$YO2S:ZQ4C!#5q$!'I}1:YQ:W!wI9U!w|0X!w|GV!w|/Q7pQ:L!x#%f3!wP%!s$,i2s3Σ!wZ%sO2!#3;XQ!#367Q!~JZX!~J+[!~J<Y!~J/[!~J<X!~J;X!~J+\!%Ru%!~J3Y!~J5\!~J3>!~J'U!xU$!~J<:M!}L>!'VE/2!'VEF2!'VE/S:]!}L,5f4f0ORQ!}G8TQ!}B,!};&2!};/!}/1U!%&B'!}+3U!}+'!|x1!|l1U!%'%-AQ!|]1U!'jp,!|C:UO2S:^!$#v%!|@7^Q:WQ:LQ:!'u'/!uP&s!%I^?!%4--4!%4-%Xp+0!%^g$Z!#>]%Y!%4-,Y!%4-'Y!%4-'Y!%4-R!%3VQW!%Em~!%Em$Y!%4aIf3Q2wf2!%{r$!~s~!~s=Z!~s+_!~s<[!~s/_!~s<Z!~s;Z!~s+`!~>%A!~s3[!~s5`!~s3@!~s'!yc$V!#>?PY!~k0\!~kGZ!~k1a!#3q$8b!~s,7f6!~s=V!~s54!~s=WO2S:b!~v:W!~vG!sh$c!~y=!sF$d!~|C!sL$eO2S:f!#3#;eQ:WQ:]Q:]!++q5!zv&1!zvM!#Fv\2O9!{ZX[!{Z+g!{Z<\!{Z/g!{Z<[!{Z;[!{Z+h!z}%B!{Z3\!{Z5h!{Z3A!{Z'!#6D%!{Z;8b!z\%9s!z\,8f7!z\02!z\/W!z\55!#Df61O2!ze/XO2S:i!ze:XO!#Dc1!#R;%!#D`2!sz$l!sz1j!#D]6!sO$n!sO1k!#DZ91O2S:lO2!{<8!s`$mO2S:n!{<<mQ:lQ:aQ:aO!+1BJ!#;5-8!#;5%\!xk$p+02^!#;5%]!#;5,]!#;5']!#;5']!#;5~!#A0$!#;5~!u9%!#;5I7Q2wf6!'}<$!#30%3!#30~!#30&4!#30Y]!#30'o!#30;^!#30-o!#30;]!#30:]!#30'p!~S%D!#302^!#304p!#302C!#30&Zp+02Y!#;dP!'r;/2!'r;F2!'r;/S:q!#HW=]!t+0`!t+G^!t+1r!#5++:f9!#5+/4!#5+-Y!#5+47!#5+64!#5+0[O2S:s!#5+9[!#5+24!#5+84!#5+0!sz$t!#5+64!#5+0!sO$u!#5+94O2S:v!#5+$8g!#4j:8fQ:vQ:qQ:q!#4j0!un35!un1\O2S:w!un:\!un35!un95!un1!sz$x!un75!un1!sO$y!un:5O2S:!+xg%9x!un;9wQ:zQ:rQ:rO6!#7XS<!#7X%`!{Z$p+02b!#7X%a!#7X,a!#7X'a!#7X'a!#7X~!}7%!#7X~!u9%!#7XI;Q2wf:!+-_4f7!yb1^!#R4;_!y_38!y_98!y_1_O2S:{!y_78!y_1!sO$|!y_:8O2S:}O!#>U8!s`$~O2S;0!#>U;~Q:}!#4R8`!#5,/c!#5,Fa!#5,/;1Q;!#[|,!v[8`!v[39!v[99!v[1`!#U{0!vX'9!vX1`!+Av:f9O2S;2!vU:`O2S;3!#V@<;3Q;2!uw<!vR-d!vRGb!vR14Q;4O6!~IR@!~I&d!wp$p+02f!~I&e!~I-e!~I+e!~I+e!~I~!yM&!~I~!~I$e!~IK?Q2wf>!~I%!zF3b!zF3;!zF9<!zF1c!zF9<!zF1c!zF<<O2S;5!zF:cO2S;6!zF>6Q;5!yk9d!zF0g!zFGe!zF17Q;7O!+@d0!u}-=!u}1d!u}9=!u}1d!u}<=O2S;8!u}:dO2S;9!u}>9Q;8!uJ<!u}-h!u}Gf!u}1:Q;:O6!}CPD!}C&h!wA$p+02j!}C&i!}C-i!}C+i!}C+i!}C~!xv&!}C~!}C$i!}CKCQ2wfB!+?-4f?!yq1f!yq9@!yq1g!yq<@O2S;;!yq:gO2S;<!yq><Q;;!y>9h!yq0k!yqGi!yq1=Q;=O!+Dt/!uU,A!uU1h!uU<AO2S;>!uU:hO2S;?!uU>?Q;>!tz<!uU-l!uUGj!uU1@Q;@O6!|FNH!|F&l!vo$p+02n!|F&m!|F-m!|F+m!|F+m!|F~!xL&!|F~!|F$m!|FKGQ2wfF!+Cs4fC!yI1j!yI<DO2S;A!yI:kO2S;B!yI>BQ;A!xn9l!yI0o!yIGm!yI1CQ;C!yI%!u,6EO2S;D!u,:lO2S;E!u,>EQ;D!tR<!u,,30!u,Gn!u,1FQ;F!+I5A!{N/L!{N%30!vE$p+032!{N%31!{N,31!{N'!s0%a!s0&!{N~!wz$!{N~r!u9%!{NJKQ2wfJ!+]F7fGO!#I1:n!s@$!xs:!sN-oO2!st+HO!#IC830!y003!y0F31!y01GQ;GO6g04mFS;H!t=%I!#aF~!#aF&J!#aFX33!#aF&;I!#aF:34!#`<,;IO!#aF933!#aF9!t2%QO2S;J!#`i$Z!#aF1!t00!ts%;J!#aF2Y!#aF%!|U'!#aFN32!xH05!xHG3!xH/!#aC<33!t%06!t%G4!yK1K!#aC+PfO!#aC/J!#aC-o!#aC4MfEO6Q1!&cO$!yp$!yvzK!yvZ4!yv+L!yv<5!yv/L!yv<4!yv;4!yv+M!yA%[!yv35!yv5M!yv3Z!yv'!~i%!yv<;K!x{>4!x{07!x{G5!x{/!xx,QfP!xx0K!xx-30!xx-S;!$Hf$rf0O!&F\'fJ!#3{/7kfNO5!yL&XO2!yH0;N!s\+K!s\3O!s\,!#;5KQ!#;5%5!v/$!u~$!#;5%6!#;5,6!#;5'6!#;5'6!#;5~!y?$!#;5~!t1$6!#;5JPQ2wf!+X^$!}o&!}lvM!}lZ6!}l+O!}l<7!}l/O!}l<6!}l;6!}l+P!}7%]!}l37!}l5P!}l3\!}l'3p+032!#8dP5!}d08!}dG6!#8dI6!t%09!t%G7!#8d0Q!~j,SfR!~j0M!~j/2!~j-!~#+M!~#3QO!%NI%!y}wN!y}Z7!y}+R!y}<8!y}/R!y}<7!y};7!y}+!&|j$2^!y}38!y}5S!y}3]!y}'4!z&%!#8k;Q!y&>7!y&0:!y&G8!#8k8TfSf1!y#-N!y#/3Q:Of1!y#2N!y#01tQ2Df1O2S;TfR!&c2A!#8&-U!#8&%9!tk$p+03;!#8&%:!#8&,:!#8&':!#8&':!#8&~!}t%!#8&~!wx&!#8&HTQ2wfS!#8&$!|}vP!|}Z9!|}+U!|}<:!|}/U!|}<9!|};9!|}+V!|H%`!|}3:!|}5V!|}3_!|}'6p+035!#7|P8!|u0;!|uG9!#7|I!+hn/3!+hnF3!+hn/S;W!}{,VfUf3!}{-P!}{/5Q:O!$SJ&!y[xQ!y[Z:!y[+X!y[<;!y[/X!y[<:!y[;:!y[+!'28%a!y[3;!y[5!'283`!y['7!y`%!#7Z;W!x`>!+JQ/3!+JQF3;!#7Z8WfVf4!x]-Q!x]/6Q:Of4O1!&ca+fR!#7X55O2fV!#7UMY!#7U%=!zm$p+03?!#7U%>!#7U,>!#7U'>!#7U'>!#7U~!|J%!#7U~!u9%!#7UIXQ2wfWO:!$lx$f0!|{uS!|{Z<!|{+Z!|{<=!|{/Z!|{<<!|{;<!|{+[!|F%c!|{3=!|{5[!|{3b!|{'!#>X%!#7XO;!|s0>!|sG<!#7XI<!t%0?!t%G=!}v9YfXf6!}v-T!}v/9Q:Of7!}v0U!}v68O2fYO5!&SL,!s/~!s/IG!s%$eQ1H!s%$eQ1@Q1@!#tO%2DfK!'@o$!zr3fAf@f?!zx=!&pM';\!zx<RO1O2f>f=f<f;f:f9f8f7!{0'\!{0<!&oc:3!&oc';]!zS$3!&oc23!&oc4;]!{0237f6f5f4f3OOf2g00_RQ7MO1S;^f1Q2Wf0!'LW,!#p~$Bf1O1Q2Y!#3$^hp!-EX$0!zR9!,KP/3!,KPF3!,KP0;_!x,%!-<O&@!-7:2+03Nfmp+03Mf0Q1k!-1[&g029lS;`Q1U!#<$4_O3!sX&!&3y$!&dz-n!yZ&1=f?Q8=O3Q8@O2S;a!s;+2OO3S;b!&d?<0!uV$!s$+pB012gO2i2t3fc!$m`$tO2i2u2F!s4%uO2i2v2t!%$|$vO2i2w2t!&>@$wO2i2x2t!&41$xO2i2y2t!'#E$yO2i2z2a!%%V$zO2i2{2a!sl%{O2i2|2a!sl%|O2i2}2a!sl%}O2i2~2a!sl%~!tq&!,1r&_!s-&`O2i302t!s4$30O2i312t1!s4$1O2i322t0!s4$!#|&L]!#=p%Ap+03@p+03C!#=p%B!#=p,B!#=p'B!#=p'B!#=p~+03@!#=p~!#=p$B!#=pJ\Q2wf[O:f2!#6+i!#6k~2DfM!#6kXS!#6k'c!#6k;T!#6k>c!#6k;S!#6k:S!#6k'd!#66$:!#6k2T!#6k4d!#6k29!#6k-Q!#6a~Tfjp!-K~$!#6a9!&y^/3!&y^F3!&y^0;e!#6aDPfop+03O!#6a/Q!#6\9e!#6\$O!#6\6pQ;aQ!#6:Up!#63%p!#6,%p!#6#%p!#5y%p!#5s%p!#5m%p!#5g%p!#5a%p!#5[%p!#5U%p!#5OAp!#5I%p!#5C%!}2~!}2B!};LN!};:B!};AT!};+f!};<U!};?f!};<T!};;T!};+g!|^%;!};3U!};5g!};3:!};~!};3k!};$p!};;!,_=/3!,_=F3!,_=/S;h!};EQfp!}B%!};Gh!};%P!};7q!};~!};}!#?JKa!#?J%Ep+03Dp+03G!#?J%F!#?J,F!#?J'F!#?J'F!#?J~+03D!#?J~!#?J$F!#?JJ`Q2wf_!$<N$!#5+~!#5+aP!#5+9D!#5+@V!#5+'i!#5+;W!#5+>i!#5+;V!#5+:V!#5+'j!#4O$=!#5+2W!#5+4j!#5+2<!#5+~!#5+1mp,1cfr!#5+:!%;_/3!%;_F3!%;_/S;k!#5+DSf!v[$R!#5+Gk!#5+$R!#5+6s!#5+~!#5+u!}&~!}&bQ!}&:EfA!}&?!%Ja';l!}&<X!}&?l!}&<!%Jq:3!%Jq';m!|M%!%Jq23!%Jq4;m!}&3=!}&~!}&3n!}&$s!}&;!%Kg/3!%KgF3!%Kg0;n!}&ETfs!}1%!}&Gn!}&%S!}&7t!}&~!}&u!#?$Ke!#?$%Ip+03Hp+03K!#?$%J!#?$,J!#?$'J!#?$'J!#?$~+03H!#?$~!#?$$J!#?$JdQ2wfc!#?$~!#?$>!#4sBS!#4s9GfC!#4s>Y!#4s'!%+W;3Z!#4s>!%+g;3Y!#4s:Y!#4s'!%+g$3@!#4s2Z!#4s4!%+g23?!#4s~!#4s1pp,1cfu!#4s:!%N0/3!%N0F3!%N00;q!#4sDVfup+03U!#4sGq!#4s$U!#4s6v!#4s~!#4sm!|q~!|qYT!|q:HfDf@!|q=!%K0';r!|q<[!|q?r!|q<!%K@:3!%K@';s!|<%!%K@23!%K@4;s!|q3@!|q~!|q3q!|q$v!|q;!%L6/3!%L6F3!%L60;t!|qEWfv!|x%!|qGt!|q%V!|q7w!|q~!|qm!#>^Ki!#>^%Mp+03Lp+03O!#>^%N!#>^,N!#>^'N!#>^'N!#>^~+03L!#>^~!#>^$N!#>^JhQ2wfg!#>^~!#>^5!#4bBV!#4b9JfFf!'u/<3\!#4b'u!#4b;]!#4b>u!#4b;\!#4b:\!#4b'v!#4,$C!#4b2]!#4b4v!#4b2B!#4b~!#4b1sp,1cfx!#4b:!&FQ/3!&FQF3!&FQ0;w!#4bDYfxp+03X!#4bGw!#4b$X!#4b6y!#4b~!#4be!|`~!|`PW!|`:KfGfC!|`=!%Mh';x!|`<^!|`$?!|`9x!|`<!%Mx:3!%Mx';y!|'%!%Mx23!%Mx4;y!|`3C!|`~!|`3!/`?$y!|`;!%Nn/3!%NnF3!%Nn0;z!|`EZfy!|g%!|`Gz!|`%Y!|`7zQ!$0%'@!$0%+!s8+2OO3!||~!||_!#>XKm!#>X%Qp+03Pp!#ry$^p!$7&$!#>X'R!#>X'R!#>X'R!#>X~+03P!#>X~!#>X$R!#>XJlQ2wfk!#>X~!#>X+!#4mBY!#4m9MfIfE!#4m<_!#4m'{!#4m;`O1O2fA!#4m8{!#4m;_!#4m:_!#4m'|!#48$F!#4m2`!#4m4|!#4m2E!#4m~!#4m1!/S:${!#4m:^!#4m/a!#4mF_!#4m0}!#4mD\f{p+03[!#4mG}!#4m$[!#4m6|!#4m+B!#4m3B!#4m~!#4m\!|k~!|kGZ!|k:NfJfF!|k=`!|k+~!|k<a!|k$Bf>!|k7~!|k<`!|k;`!|k'<0!|6%G!|k3a!|k4<0!|k3F!|k~!|k3w!|k$|!|k;!-W5/3!-W5F3!-W5/S<1!|kE]f|!|r%!|kF<1!|k%\!|k7}!|k,C!|k4C!|k~!|k\!#>RKq!#>R%Up+03!#~F$!#>R%V!#>R,V!#>R'V!#>R'V!#>R~+03T!#>R~!#>R$V!#>RJpQ2wfo!#>R~!#4\C\!#4\9PfLfH!#4\<b!#4\&<2!#4\;cO1O2fDf@!#4\5<2!#4\;b!#4\:b!#4\'3!#4#$I!#4\2c!#4\43!#4\2H!#4\~!#4\1yp,1cf~!#4\:!%aG/3!%aGF3!%aG0<4!#4\D_f~p+03^!#4\G4!#4\$^!#4\5p+0!yN+1=fE!#4_3E!#4_~!#4_T!|]~!|]>]!|]:QfMfI!|]=c!|]+5!|]<d!|]$EfAf=!|]55!|]<c!|];c!|]+6!|$%J!|]3d!|]56!|]3I!|]~!|]3z!{:&1@!|`;b!|`0e!|`Gc!|`17!|`E`!tQ$!|j%!|cG7!|c%_!|c:A!|c,F!|c4F!|c~!|cT!#><Ku!#><%Yp+03Xp!#d5$^p!#tB$!#><'Z!#><'Z!#><'Z!#><~!$=#$!#><~!u9%!#><ItQ2wfs!#><v!#4TB_!#4T9SfOfK!#4T<e!#4T'8!#4T;fO1O2!$,G$!#4T48!#4T;e!#4T:e!#4T'9!#3w$L!#4T2f!#4T49!#4T2K!#4T~!#4T1|!#4T&B!#4T:!%q7/3!%q7F3!%q70<:!#4TDbp!/Yu%3a!#4TG:!#4T$a!#4T9C!#4T+H!#4T3H!#4T~!#4TL!|R~!|R5`!|R:TfPfL!|R=f!|R+;!|R<g!|R$H!#Ga%!|R2;!|R<f!|R;f!|R+<!{u%M!|R3g!|R5<!|R3L!|R~!|R3}!|R'C!|R;!%wd/3!%wdF3!%wd0<=!|RE!tQ%!|\$!|RH=!|R%b!|R:D!|R,I!|R4I!|R~!|RL!#=xKy!#=x%]p+03\p!#Yq$^p!#sT$!#=x'^!#=x'^!#=x'^!#=x~!$25$!#=x~!u9%!#=xIxQ2wfw!#=xm!#4CBb!#4C9VfRfN!#4C<h!#4C'>!#4C;iO1O2!$+a$f>!#4C2>!#4C;h!#4C:h!#4C'?!#3f$O!#4C2i!#4C4?!#4C2N!#4C~!#4C0!#Il$!#4F%E!#4F:g!#4F/j!#4FFh!#4F0@!#4FDep!/g8%3d!#4FG@!#4F$d!#4F9F!#4F+K!#4F3K!#4F~!#4FD!|D~!|D+c!|D:WfSfO!|D=i!|D+A!|D<j!|D$K!#G7'!|D0A!|D<i!|D;i!|D+B!{g%P!|D3j!|D5B!|D3O!|D~!|D6!&_o&1F!|D;!&/W/3!&/WF3!&/W0<C!|DEfp!/p[%3e!|DHC!|D%e!|D:G!|D,L!|D4L!|D~!|DD!#=\K}!#=\%ap!#W}%3c!#=\%b!#=\,b!#=\'b!#=\'b!#=\~+03`!#=\~!#=\$b!#=\J|Q2wf{!#=\d!#45Be!#459YfUfQ!#45<k!#45'D!#45;lO1O2!$'e$fAf=!#450D!#45;k!#45:k!#45'E!#3X$R!#452l!#454E!#452Q!#45~!#454!&`t&1H!#45:j!#45/m!#45Fk!#450F!#45Dhp!/}`%3g!#45GF!#45$g!#459I!#45+N!#453N!#45~!#45<!|3~f!|3:ZfVfR!|3=l!|3+G!|3<m!|3$N!#Fb,!|3-G!|3<l!|3;l!|3+H!{V%S!|33m!|35H!|33R!|3~!|36D!|3'I!|3;k!|30n!|3Gl!|31I!|3Eip!/}:%3h!|3HI!|3%h!|3:J!|3,O!|34O!|3~!|3<!#=:Jp+01B!#==%ep+03d!~k$!#==%f!#==,f!#=='f!#=='f!#==~!#zR$!#==~!u9%!#==Hp!#pY$wp+01@!#=C[!#4,Bh!#4,9\fXfT!#4,<n!#4,'!'I`;3!0xu$PfL!#a0'!#4,,!'Ip;3n!#4,:n!#4,'!'Ip$3U!#4,2!0xM4<!'Ip23T!#4,~!#4,4F!#4,&K!#4,:!&Gy/4!&GyF3!&Gy0<L!#4,Dk!tQ$p+03j!#4,GL!#4,$j!#4,9L!#4,+Q!#4,3Q!#4,~!#4,4!{zui!{z:]fY!15M+!{z5o!{z+M!{z;4!ur$!$%s$!#F8'!{z+M!{z<o!{z;o!{z+N!{E%V!{z2!t@%!{z1N!{z3U!{z~!{z6G!{z'L!{z;n!{z01!{zG!1$w/S<O!{zElp!0;8%3k!{zHO!{z%k!{z:M!{z,R!{z4R!{z~!{z4!#<yNF!#<y%ip!#I@%3k!#<y%j!#<y,j!#<y'j!#<y'j!#<y~!#oi$!#<y~!u9%!#<yLE!#<y%D!#<yR!#3tBk!#3t9_f[fW!#3t;41!#3t'P!#3t;2O1O2!$%;$!#`?'!#3t'P!#3t:41!#3t9!tB%QO2S<Q!#3?$X!#3t22!#3t4Q!#3t2W!#3t~!#3t4I!#3t&N!#3t94!&Wa/4!&WaF4!&Wa0<R!#3tD!||$!#NU$!#3tGR!#3t$m!#3t9O!#3t+T!#3t3T!#3t~!#3t+!{ill!{i:`f\fX!{i=2!{i+S!{i<3!{i$T!#E]0!{i'S!{i<2!{i;2!{i+T!{4%Y!{i33!{i5T!{i3X!{i~!{i6J!{i'O!{i;1!{i04!{iG2!{i1U!{iEo!tQ$!{s$!{iHU!{i%n!{i:P!{i,U!{i4U!{i~!{i+!#<WNJ!#<W%mp!#?a%3o!#<W%n!#<W,n!#<W'n!#<W'n!#<W~+03l!#<W~!#<W$n!#<WMI!#<W%H!#<WI!#3cBn!#3c9bf^fZ!#3c<!&_c'<V!#3c;5O1O2!$#r$!#_K+!#3c&V!#3c;!&_s:4!&_s'<W!#3-$!&_s24!&_s4<W!#3c2Z!#3c~!#3c4L!#3c&Q!#3c:!&fd/4!&fdF4!&fd0<X!#3cC41p!0NG%40!#3cGXO3!sS&!#3c7R!#3c+W!#3c3W!#3c~!#<FD!{XCo!{X:cf_f[!{X=5!{X+Y!{X<!w{$!$#-$!#E&+!{X'Y!{X<5!{X;5!{X+Z!z{%\!{X36!{X5Z!{X3[f7!{X~!{X4M!{X'R!{X;!&iA/4!&iAF4!&iA/S<[!{XE2p!0V~%41!{XH[!{X%1!{X:S!{X,X!{X4X!{X~x!#<5NN!#<5$!~M$40p!#3d$^!v,$!#<5+42!#<5&!s0%a!s0&!#<5~40!#<5~!t1%2!#<5MM!#<5%L!#<5@!#3RBq!#3R9efaf]!#3R<!&b|'<!&@Q;48O1O2!#~K$!#^N+!#3R&!&@Q;4!&c4:4!&c4'<!&@Q%!&c424!&c44<!&@Q3]f9!#3R~!#3R2O!#3R&T!#3R:!&j+/4!&j+F4!&j+0<^!#3RD4p!0cH%43!#3RG^!#3R$3!#3R9U!#3R+Z!#3R3Z!#3Rx!{GZr!{G:ffb!1j>,!{G48!{G+!'{0;49!{G$Z!#DO0!{G'!'{@;!zd2!tB3!{G$!'{@$3_!{G39!{G5!'{@23^f:f6!{G~!{G2P!{G'U!{G;!&lI/4!&lIF4!&lI/S<a!{GE5p!0d_%44!{GHa!{G%4!{G:V!{G,[!{G4[!{Gw!#;kNR!#;k%5!~9'4!'#+%4!'#+,4!'#+'4!'#+'46!#;k~!#VX$!#;k~!u9%!#;kLQ!#;k%P!#;k7!#3ABt!#3A9hfdf`!#3A<!&g+'<b!#3A;;O1O2!#|s$!#]Q+!#3A&b!#3A;!&g<:4!&g<'<c!~d%!&g<24!&g<4<c!#3A2`f<f8!#3A~!#3A0R!#3A&W!#3A:!&mj/4!&mjF4!&mj0<d!#3AD7!tQ$!yq$!#3AGd!#3A$6!#3A9X!#3A+]!#3A3]!#3Ap!{6Qu!{6:ifefa!{6=;!{6+e!{6<<!{6$]!#Ct0!{6'e!{6<;!{6;;!{6+f!zY%b!{63<!{65f!{63af=f9f5!{6~!{60S!{6'X!{6;!&p@/4!&p@F4!&p@/S<g!{6E8p!0y,%47!{6Hg!{6%7!{6:Y!{6,^!{64^!{6o!#;INV!#;I%9!uh'4!'&K%4!'&K,4!'&K'4!'&K'4!'&K~!t[$!#;I~!#;I$:!#;IMU!#;I%T!#;I-!#30Bw!#309kfgfc!#30<=!#30'!-oZ;4>O1O2!#{C$!#\T+!#30&!-np;4=!#30:=!#30'!-np$3d!#302>!#304!-np23c!#|&$!#30~!#30-U!#30&Z!#30:<!#30/!&qRF4!&qR/S<j!#30D:p!-}k%49!#30Gj!#30$9!#309[!#30+`!#303`!#30h!z}Hx!z}:lfhfd!z}=>!z}+k!z}<?!z}$`!#CA0!z}'k!z}<>!z};>!z}+l!zH%e!z}3?!z}5l!z}3d!$Au%4!z}~!z}-V!z}'[!z};!05Y/4@!z}G!05Y/S<m!z}E;p!/,o%4:!z}Hm!z}%:!z}:\!z},a!z}4a!z}g!#;#NZ!#;#%=p+04<!xw$!#;#%!',u,4!',u'4!',u'4!',u~!t[$!#;#~!#;#$>!#;#MY!#;#%X!#;#$!~w@z!~w:nfjff!~w=@!~w+n!~w<A!~w$bf^!#[W-!~w'n!~w<@!~w;@!~w+o!~B%g!~w3A!~w5o!~w3f!$Zw%6!~w~!~w-X!~w']!~w;?!~w0!1qjF4!1qj0<p!~wE=p!17@%4<!~wHp!~w%<!~w:^!~w,c!~w4c!~wa!zl?{!zl:ofkfg!zl=A!zl+q!zl<B!zl$c!#Bf0!zl'q!zl<A!zl;A!zl+r!z7%h!zl3B!zl5r!zl3g!$?j&OOf3!zl~!zl&!'il&1^!zl;!0+1/4!0+1F4!1u,0<s!zlE>p!1?3%4=!zlHs!zl%=!zl:_!zl,d!zl4d!zl_!#:]N^!#:]%A!ve$!v\$!#:]%!'&b,4!'&b'4!'&b'4!'&b~!t[$!#:]~!#:]$B!#:]M]!#:]%\!#:]$!~f7}!~f:qfmfi!~f=C!~f+t!~f<D!~f$efa!#ZZ-!~f't!~f<C!~f;C!~f+u!~1%j!~f3D!~f5u!~f3i!$XJ&OOf5!~f~!~f&[!~f'`!~f;!1-I/4!1-IF4!1-I/S<v!~fE@p!1Ji%4?!~fHv!~f%?!~f:a!~f,f!~f4f!~fY!z[6~!z[:rfnfj!z[=D!z[+w!z[<E!z[$f!#B30!z['w!z[<D!z[;D!z[+x!y~%k!z[3E!z[5x!z[3j!$=_&OOf6Q;^f2!z[;2!z[g!'kK&1a!z[;!0r7/4!0r7F4!2'E0<y!z[EA!tQ$!ze$!z[Hy!z[%@!z[:b!z[,g!z[4g!z[W!#:;Nb!#:;%E!v&$p+04!&}S%4!&}S,4!&}S'4!&}S'4!&}S~!za%!#:;~r!y7&!#:;Ka!#:;%`!#:;$!~U,p!$t'$!~X8tfp!2eE&!~X7F!~X+z!~X<G!~X$hfd!#Y`-!~X'z!~X<F!~X;F!~X+{!}{%m!~X3G!~X5{!~X3l!$Ux&OOf8Q;^f4!~X;4!~Xg^!~X'c!~X;E!~X0H!~XGF!~X1|!~XECp!1Y0%4B!~XH|!~X%B!~X:d!~X,i!~X4i!~XQ!zM0B!zM:ufqfm!zM=G!zM+}!zM<H!zM$i!#A^0!zM'}!zM<G!zM;G!zM+~!yp%n!zM3H!zM5~!zM3m!$;Z&OOf9Q;^f5Q2Wf1!zM65!zMg!'mN&1df1!yr<!zM-!0jbF4!0jb/S=0!zME!xZ$d!zW$f1!zME=0!zM%Cf1!zM8e!zM,j!zM4j!zMB1!zM/!#9wNf!#9w%I!xZ$p+04!&xJ%4!&xJ,4!&xJ'4!&xJ'4!&xJ~!z7%!#9w~!t1$J!#9wMe!#9w%d!#9w$!~J'D!~J:wfsfo!~J=I!~J'=1!~J<J!~J$kfg!#Xl-!sH&=1!~J<I!~J;I!~J'=!}m%40!~J3J!~J4=2!~J3o!$ST&OOf;Q;^f7Q2Wf3!~J05CQ2!v7;xftf!'j&<4!00A'=3!v7<K!v7$l!#=+0!v7'3!v7<J!v7;!0/u'=4!v7%!0/r2!t@%!v714!v7240!$5S&OOf<Q;^f8Q2Wf4!v7,S=5Q2D!'h$&p+01c!'h',4G!+1X'!/W^,1d!'h-/;!s:$h!1oz%Bf;!#6Mf!#5#&1jf7!#5r8!26P/4!26PF4!26P0=6!#6MD!0-M'4If7!#6ME6!#6M$If7!#6M7k!#6M+p!#6M3p!#6MA7!#6M+S=7!#6PPl!#6P%Op+04!zn$Q!#6P%P!#6P,P!#6P'P!#6P'P!#6P~+04N!#6P~!#6P$P!#6PMk!#6P%jO:S=8!'w=$i333HAepB1133i344Haft!s4$!'ea$X!|M/b!|M/FQ:OQ=5!|N3c!'qV4!#4G9yfufq!#4G<!05,'=9!#4G;LO1O2fm!#B~0!#4G&9!#4G;K!#4G:!04j'=:!#3j$!04j24!04j4=:!#4G21!$:d&OOf=Q;^f9Q2Wf5!#7X,!wU$g!#3\':!#3\fd!#3\&if6!#3%8!2FS/4!2FSF4!2FS0=;!#3\DIp!0;j%4Hf6!#3\E;!#3\$Hf6!#3\7j!#3\+o!#3\3o!#3\A6!#C'0!#7h'=7Q=8f0Q2Bf=!wAgh!wA'mf:!vf9!2CA/4!2CAF4!2CA0=<!wAEMp!/{n%4Lf:!wAF<!wA%Lf:!wA8!'sp,s!wA4s!wAB:!wA,!v~ei!v~'nf;!vK<!v~-!'woF4!'wo0=!&$qD4Np!0+Z%4Mf;!v~F!&$q$4Mf;!v~8o!v~,t!v~4t!v~B;!v~'!#;pM2!/k1%4S!zC$p+04U!#;p%T!#;p,T!#;p'T!#;p'T!#;p~!{x%!#;p~!u9%!#;pLo!#;p%nO:f0!z{bk!yU&20f=!zH9!'p1/4!'p1F4!'p1/!zxEQp!/aR%4Pf>!zxE!tA;!tt-!'gjF4!2H%03!tN&!{s72!+|j'=fw!{s4w!{sB>!{s,!uq4Rp!02j%4Qf?!uqZ!2HJ/4!2HJF4U!uq5Qf?!uq83!uq,x!uq4x!uqB?!uq%!~dO!,ig%4W!x6$p+04Y!~d&X!~d-X!~d+X!~d+X!~d~!yk&!~d~!~d$X!~dM23!0]H%2O!3<'2+04Tp!/k:%4SfA!ynZ!,|~/4!,|~F4X!yn5TfB!yn86!yn,{!yn4{!ynBB!yn'!uGP!'Mo/4!'MoF4Y!uG5UfC!uG87!uG,|!uG4|!uGB!$$F$!|5N!,^g%4[!wb$p+04]!|5&\!|5-\!|5+\!|5+\!|5~!y?&!|5~!|5$\!|5N7!|5&!,^m$!yDN!/du/4!/duF4[!yD5WfE!yD8:!yD+p+01!'2/3!s;%!yJA!#s[$2!38V'p+025Q:O!#R/8p!2oL&Hp!2}0$!#R8:!'9Q'=!&>A;4^O!0`?$1@f{!#cb$!$Y8/=!&>D;4!'9T:4!'9T'=!&>D$4!'9T24!'9T4=!&>D24C!#dI&OOfOQ;^fKQ2Wf!0_j,O1S=!3/n&]Q1UQ=@O2!/K:$Q=@p,!/Lz&!}DQ!,XS%4!}'$!}<$a!}D&`!}D-`!}D+`!}D+`!}D~!vS%!}D~!}D%`!}DN;!}D&:O:fB!zw/7!zw@Np!2wT&!'%n<4!'3['=!&<t;!w5$!zw$Bf}!#[%$!#Z>$!zw'!&<w;4!'3^:4!'3^'=!&<w$4!'3^24!'3^4=!&<w24E!#[h&OOfQQ;^fMQ2WfI!zw/!zt/!vK?Op!%oY%1G!vK=!',;'=C!vK<a!vK'Cf~fzfv!$5Q$!$P^'=C!vK<!',>:4!',>'=D!un%!',>24!',>4=D!vK3F!$68&OOfRQ;^fNQ2WfJ!~D1E!~6,E!~61!vcGP!#6-+!vc=a!vc+F!vc<b!vc'D!#6-3!vf'F!vf<a!vf;a!vf+G!v1%H!vf3b!vf5G!vf3G!#sQ&OOfSQ;^fOQ2WfK!vf1H!vf,H!vf,!#5tN!,[~%4c!tf$p+04e!#5t%d!#5t,d!#5t'd!#5t'd!#5t~!vC$!#5t~!t1$d!#5tM?!#5t%!,\+$!zcER!#5r+!zc=!&yH'=!,<[;!w-$!zc$F!#5r3!zc'!,<q;4!&yN:4!&yN'=!,<q$4!&yN24!&yN4=!,<q24I!#j\&OOfUQ;^fQQ2WfM!#5p/!z`'!vK?S!#5r+!vK=d!vK+K!vK<e!vK'G!#5r3!vK'K!vK<d!vK;d!vK+L!un%K!vK3e!vK5L!vK3J!$E+&OOfVQ;^fRQ2WfN!vK/!}z-!2a7%dQ!/eM&fP!sD$f!/eJ+0Q1[p+02c!2cS&f!/em$!3H3$3eQ1=Q;^Q1=!0R|-?!#ptJp!2wx&!{0%!w^=g!w^+!&#I<h!w^'J!{07!wa'!&#R;4g!wa;g!wa+!&#R$4N!wa3h!wa5!&#R24M!#rf&OOfYf0fUQ2WfQ!#q,12C!0W$%TfJQ7Mg04n^Q7!2<U&6F!,KU64dO2O2S=OQ4CO2S=!2R2%6GQ1NQ3qQ=OO1S=Q!-n,$=RO2S=S!1lQ>6IQ=PQ=R!/,0J=OQ=!0<,$1Q=QO2!-l$+B!/'j$fO4S=TQ=S!/,394e!u7%UQ2!1bYA4fQ!#NS-iO!#NSEg!#jh0VO2S=WO2S=XO!/-G&=UO1S=YQ!/0X'=WO1S=ZO2S=[O2S=\!vN9=UQ=Y!up'YO2Q=XQ=[!/0`S=WQ=Z!sm'Z!/0`$p+03DO4S=]Q=\!vV;f!vV%^!/0c-=^O1S=_!/0c$=`!u/:^Q=_!t@'_O2S=a!/0f03mO4S=bQ=`!-pj0VQ4W!/0lc5!%yn/5!%ynF5!%yn/O2S=cO1S=!09U,=!09U$=!09U=51!vN%fO1S=g!sa-f!sa%h!/0fB!2^K';O1S=iO2Q!2^5'!s4$!2^N%]Q4E!s7$S=jO!2^0&=!1cS%!2]H%!2]p$=i!2]p+!~U$3!2]g/!se,pB1!sC$!/28,5;O!/28%=!/1w%!sB1!/28:5=O!/287=mf2Q4pO1S=nQ=kf7!s3&o!1t-E!/BcX!/'C$!2;t:!1;H1!s%-8}!1;Q5!s$-S=pO2S=q!/+D&=r!tWA=qQ5eg02hU!te$!t_$4EO2S=sQ1<!1]j,!1ur;2!0TU%Q!tH%tQ1yQ=p!x-$O2!1uq&i35!1Yk&3pB213!sd%!-jW$!-jiE35i36!sh'!tN$36i375cstr7!s5$!2Xd$!-k8ei385Hlv'!u0$38!uV,7L!{M%7L!uS&eQ!#8$$!#4V$!#38]=dQ!}r+=gQ!}C,gQ=p!wU$Q=tQ4a!{8+!s='S=uO2S=v!{3/!/;aG5:O!1m?85:!|L><!|L8g02j<S=w!tz+6TQ1t!y_%!0%$$=xO!21+&=pQ1NQ6=Q4Eg02k:S=y!uC,zO2Q=uO!21-$!t$%kWS={!sH%Q3yQ4og02l>O2S=|Q4\e!#Un$=v!z3$u!2fm&6ug02m@S=}!t&,~eQ=~Q=!ua/>!uz'6TQ6NO1S>!,v$%!sJ-?O1!u#&1lQ=y!s@3!v'$!vC1!s>'S>1!u@,Q={!sI4Q=|!#64%1lO2eS>!-4m,wQ>1O2S>3Q1yQ>!t7+6uQ=}!so-@!t:+4eQ>4!uU$3!3$w'!uE,!s:%!u=/!sL+O2Q3j!tw2!sC&Q!t`'4mQ1yQ3j!tU2!sj+S>5eQ>5!tM$1!2n#$!xs,1s!xs$!xp'!sH%!tY%s!tY$!sX&O2Q1v!tW2!sA$!vF-sO2!xa&4i!s:$v!sa'!ta&!sr&S>6eQ>6Q=w!1vk&!v'+!s7$!v$,!sF'O2Q6P!tL0!s@%!uz+6kQ1yQ6P!uz0!1wq'>7eQ>7!1UY$4afD!/gM$i391apB0139Q4aQ4!$<{$9fEQ4pO1!//x'!1v\3!s%+JQ4rg0507S>8!/`=28oO3Q5YO3Q!sB+!2WC-8nO1S>9O1S>:O2!sA&>9O2O3Q5RQ8pQ5!2%N$2S>;!t8%Q!s/o!0ML_!0-N:8vO4f7Q5^O4!0-t,9O!0-b0!/1j>r!0/vP!t^3!s6&2!/b'%O!1z%\!/,F99O6S><!/27DeQ=s!#=2+!/1nB!//U9!25JU=s!25J2!/ECG=qQ!2CC'!2C|$=s!/I@,5Q5f!/dN$O3Q53!0Ed,!uQZ=r!/Iy`dQ5:!w$,!sr+!/GJ$!/I}~!/I}L!/I^K3!wx18!/4'u!/3o&B!1z>%!#5'>2Yf7!0r,%!#=D$=x!1yN'!#>c4!/`J&!#7?+!#A?+!2XR2!/`n/<!/`n0:F!t&%f7Q!3=5$1!/3hF!/3nT!1z}2!/IT,5O!1G{&=vQ=z!/3}$!s;%z!sH,!#=t,!2Yp'Q=ufAfBfHp!,TP&7p+04]!/3c;>i3:2zhpB213:!vs'u!up$ei3;3H1!#HT$;i3<3H12!s3$<i3=3H11!s3$=i3>3H1!#G'$>i3?2H!t/$3?i3@2H8!s2$@i3A2H!#HN$Ai3B2H6!s2$Bi3C2H!ya$3Ci3D2H!#I%$Di3E2H!tI%Ei3F2H!tH%Fi3G2H!tG%!#HT$J!s+$K!s+$!#J=G!s+$!#Izk!st$8!#>o&uQ7L!#FX$!v_$!3Op$!#a$+>!#a$NUp!3a1&M!#a$<!'LM'>=!#a$;g!#a$&Ip!3zw&Af|!$aJ$!$wP'>=!#a$;!'LV:4!'LV'>>!#`K%!#a$2!'LV4>>!#a$2L!$b1&OOfXQ7MfTQ2WfP!#a%2BO5g051!#mk$!#mi'!$Be3!$7G&!0wY'!$Bv<,!0yjFp,5Hlaws!|O%Q=VQ=Vp+04ep!1NC%4dp!0}u%4cfQQ2\p+04D!+`O$1Q!2&{$0!#R=$!1RF'Sf7f3f1p!0}W%!1PO$k!#a;$W!4f:~!4f:0!u@$!1PX$DfQODg0573!uS+E!uS$fRQ2\Q!4{4'p!#fE$!4{7rp!#uN/!$'y$p+04_OCS>?f@!vr$Q!0+i$!2vP%!s%~!s%~!s%~!s%~!s%~!s%M>:!#]f@!s$~!s$~!s$~!s$DS>@Q>@!#j2%l!3;f$>A!#j&8>@!sI$!/\1$!sO$B!s:&>BO<!#q0&dQ2>Q=^!#pq$>C!#pq%eQ1NQ=_!#pi$>DO2S>E!2Nt>6gQ>CQ>!2`7K!#kn$=a!#pa3hO4Q>!2`2:4g!#R1$F!#p^D!'GU/4!'GU/S>G!#pa:!'GX0>HO2S>IO2S>J!#nE'>FO1S>K!#pa+>IO1S>LO2S>MO2S>N!wT:FQ>K!wT&>KO2S>OQ>JQ>M!#pdS>IQ>L!sp'L!#pd+FO4Q>N!vY;h!vY%P!#pa->PO1S>Q!#pa$>R!u/:PQ>!#u\&>QO2S>S!#pa1oO4Q>R!#dL0!/xN5E!tP%TO!2RV,>!,Bk$!#q/c!-?8/5!-?8F5!-?8/S>UO2S>V!tj0!,6Q$!#q+<!24w$>W!s[0!,,&$!#p~@=lQ=m!2cGH!01eG>!#R%&!#l5:>A!2beS!#HI$!#HCqO4!3Xy$OUQ>?O1Q>@O2ep+02YO:!5;:%RQ1[Q>?O4g058\!0ih$4efS!#@\,iO1Q1!$O<&jO1!$5~%!&z1'4!&z1'!s0%bp+04_!#GK3h!y4$2O5S>Xp+04Dg05:8S>Y!$Lx6>HO3S>Z!t[923!tl3N!s73!|G$[f=g05R`S>\Q1tQ!4~j4!te&!sf1hO1Q>G!{/%!sU5iO1Q>[O4S>]O!1uA'~Q>]Q>]O3S>^Q6OO2g04\\S>_Q!s6$!~+$~Q>]O2!#`B$m!sY'ZO3e!0-h:A!{U%`Q2>Q>F!#9#%a!#3S+`O1S>bQ1NQ>K!#9/%cO2S>d!#3^9`Q>b!#3^&bO2Q>aQ>c!#5dJ!#6M$>O!#973iO4S>eQ>d!u=&>P!#8{D!-_T/4!-_T/S>f!#8{:!-_W0>gO2S>hO2S>i!v2%>Q!#8s,hO1S>jO2S>kO2S>l!#6j>>SQ>iQ>k!#8hThQ>j!vq'j!#8h+GO4S>mQ>l!#8k:i!xI%n!#8k/nO1S>o!#8k%p!u#:nQ>o!t@'oO2S>q!#8k040O4S>rQ>p!#8nCF!tS%sO1S>t!#6P,s!wN%u!#8td!&hE/5!&hEF5!&hE0>vO2S>wO1S>x!tp-w!tp%y!#8z=4!uS%zO1S>{!sa-z!sa%|!04hM!#wP'S>}Q!#x02<!#x0=!#ui&!$%V1>~!3+3<!3+%K!2d72!3',Cof0!2Ed$!3&b&!tu+?O1O1S?!#:O/S?!2F%$!#:R~!#:R9Q!#3T$!|N%!{05>tQ!zYI>xQ!y8+>{Q!xaD>}Q!w`h1!wf'4!}s$3O2O3S?2Q5:Q?2!wvN!3/`$23O2S?3Q?3!x&'Q?!#?A~!#?AK!tp%!#=/3O2Q>[O2eO<O7!#?H%!#=T2>XO4g06:o!#?S%ffT!#=T2{Q1|!#8l&Q!5N=$S?4p+04;!0e/%>f!1FF$Aap+04gfU!si-jO1!$Dg+Q!#?F9gO3S?5!tN9>f!#?FB>fO2S?6f>Q>_!#?A<iO1Q?6O4S?7Q?7!#>m-!sS6j!t63j!#@V%O4!sc%6O!1V/%~Q?7O2!#?-'?7Q?5!#?-=BO2O2S?8Q2>Q>P!#?-$?9!#9n'?8O1S?:Q1NQ>!$Bz%?;O2S?<!#9y8?8Q?:!#9y%?:O2Q?9Q?;!#?-K!#<`&!#?-2jO4S?=Q?!#S/&>!4%gD4!'dK/4!'dKF4k!$=U1?>O2S??!#?$%o!#?$+?>O1S?@O2S?AO2S?B!#=#>>qQ??Q?A!#?$S?>Q?@!vk'@!#?$+HO4S?CQ?B!#?$:j!xC%D!#?$-?DO1S?E!#?$$?!3z}9?DQ?!3z}&?EO!0L5141O4S?GQ?F!#6s/64Q65!#>Nd!&w;/5!&w;F55!wv3HO1S?I!#=h+?HO1O2S?J!#>K=5!vK%KO1S?L!sa-!2Mv$?M!#>KN!$@C&S?N!#>K3=!#>K&>!#uj/S?OQ!#<>~!#<>A!|d%!yd%!xI^?IQ!w'+?LQ!vTD?NQ?O!0swK!#<AH!s/%;Q98O3O3S?PQ5:Q?P!#<DG!#|n$!tY'!#<M%!0z6$!zC+2S?QQ?Q!#<Y&!#zG$f0!zr,BO2S?R!#As1!2`q$!#UA~!#UAF!~B$2=Q1?Q?4O2O1g05@Fp+04lO1O6O7Q!5d1$!#;32?4!$xf7I!$xf/O!$xf6!'htBUO1!$etN!'<N%4m!u&$p+04!'<N%4!'<N,4!'<N'4!'<N'4!'<N~!v_%!$et~!t1$!'<NM2!'<N%2HO:f>!w~3K!w~0Q!w~7!'`mBXO1f7!5]v~!5]vA!v-$!#8y/1!#=qF!'\-/p!1r}&LfYO!1si$!u+%!%>c$MfZ!sk<!tF-2!#:AF0!#Qi/?S!%>f07!%;s2!v/&+02M!5J3$Z!5J34ZO!%&-2Hf!5\9$!$d&%Z!$d&,2!5$l@2IO2S?T!2>I%1Q?!2&a%!4rq86K!sD,!4k5@2HO2S?U!sU&<Q6L!#C7/?SO!%sH/jQ?U!4]U;!sr%V!4X\;2HO!4TF<6KQ1SQ?S!/^&-!s$/!v3&!#HA451!#Ky$4Q?TO3!5Z~-p+02Of\!x^9!'N$/5!'N$F5!'N$/!y6LP!y6%]!y65]!y64Kf]!y6/]!y6NLO2S?W!y6+>U!y6?!s^-KO2S?X!yEL!sU$Y!yE+!#C'$?XO!4je&>V!yE2Y!yE=!4tJ>2!4tJ>?XQ1SQ>U!yB<!wS<Q!wS%^!wS5^!wS4Lf^!wS/^!wSNMO2S?Z!wS,v!wS??W!wDL!xS$[!wD3W!wD,w!wD2[!wD25s!w8=L!w8?W!w8$v!w89!}R=5!}R+Z!}R%!w\8S!w\%`!w\5a!w\4Ofa!w\/a!w\C8S!wM+!~38!'7}/5!'7}F5!'7}0?\!|xJOO2S?]!xZL!sU$^!xZ3]O!4t_0?\!{Y+!xb'^!}$=!4w8>2!4w8>?]Q1SQ?\!xn:!wv+b!wv4Pfb!wv/b!wvD\!wvA!'4T/5!'4TF5!'4T0?_!wv?8S!wgA9!5qb+!2,=1?_!wP39h!wP29G!wD=P!wD>8S!wD$_!wD7!}2=9!}2'8\O3!%+/&fd!wh4Sfe!wh/e!whC:Y!whA!&|k/5!&|kF5!&|k0?`!|`JSO2S?a!|`L!sU$b!|`3a!|`3`!x63?b!|`=!4zh>2!4zh>?a!xB$`!xB8!wg1Tff!wg/f!wgD^!wgA!-hy/5!-hyF5!-hy/S?c!wg?:Y!wXA!0Pn&2<Q:Z!wA1c!wA3:Q!wA2:T!w52:V!w%<:Y!w%$c!w%5!|C==!|C':^!|C%!wM,Vfh!wM/i!wMDm!wMA!3rN/5!3rNF5!3rN/S?d!wM@e!wMB!{p,:f!wM1d!wM4!{h3:c!wM3d!wM=e!wM$d!wM6!vk+j!#B;MYO2S?e!vzA?Q1NQ?R!vpE!&ik0?f!vp@m!vpBi!vp,!#in0?f!vp4i!vp3j!vp3k!vp=m!vp$f!vp3!{==A!#Bf'e!{=%`!w,99w!vvA!&Z?/5!&Z?F5!&Z?0?g!w$?8!6/a@Q!01F&2<Q8g!w$1g!w$4s!w$3t!w$3u!#<`<f!w$$g!w$4!z[C]O2S?h!vcA!&VG/5!&VGF5!&VG0?i!vc?9w!vcB!sF'<Q9x!vc1i!vc4w!vc3x!vc3y!vc<9w!vc$i!vc1!zc=E!zc+h!zc%!#6Q4~!vxA!&Ng/5!&NgF5!&Ng/!vu?:!5w#Hp!0,Y%?j!w++;0!#u[C5!&IJ/5!&IJF5!&IJ0?k!x&3?j!x&3{!x&3|!#3i<~!x&$k!x&2!{b@aO!5_#,!69D$LO1S?l!&L795!3rd/5L!ukG!3rd/S?m!#|-'!yf6K!yf';6O3S?n!#q~$f!tk$?l!51q:5G!td0!4'jF5!5Yi0?o!0w_$!t2>!5W0/5!5W0F5!5W00?p!3B[$!t2%?l!w4%!3RR,n10112o0002!3RQ%!%7{&US?qQ6uQ?m!3RO%Q7?Q?n!3Q\'J!sL$Kf0O!2bu$K!~y$l!w-9Q!6AY-1O3O1Q!6AT-!4fc$?!/hU/!/z{%!y`4;?!yT'f1!v_,JQ1Lf3f2O3S?s!v89!&2N/5!&2NF5P!~T2!t;/4f!w#$t!s`<!t;-!&/cF5!&/c/O3g055;S?uQ?l!s%&!x&$Q?lf0f5f0i3H1p!x,213H12o!x,'v!tx&5f4O3S?w!tE<!tx-!2nlF5!2nl,S?xO3!3ZM&?lf4Q?xO3Q!u,%!y#&!u,$1Lf0f7f1!u$@y!u$&6f5O3S?z!tM<!u$-!&'b1S?{!s\9!&'e/!53j$t!t:$Q?!3?a&Lf7!s\6!t:-!&'$1O3!&Rd$1Lf8!s_3!&$n/5!&$n1!&P,$!tr5!-^|/5!-^|3L!w'&9!uX9!-U'0?|!#7,?31O2S?}!#;o@!%|;/5!%|;F5!%|;,S?~!tX$@!5ki@32O2S@1!tX'S@2f;!#7V>Z!#7V&@1O3i3I4Hl2'pB113Ii3J3Hl2!s3$J!$&t&013H!vW&!04y85!-b`/f0Q?|Q5C!}'$~Q?l!u3&@2!ug<!vB-!%}6F5!%}6,S@!#?6%!v??3O2S@4!v?,5!#5P$!v?;[!v?+!sZ$113I!v0'012oQ!wV+@2Q@!tK,@5!vD&!x{:!-6V,S@6!tO?]!tO'!u:-5O2O3S@7!#<L%0!#;@A!-EO,S@8!#;oC!%zb,S@9!#;:/qQ6uQ@6!#:c,@7!#:c&3F!y5$G!#:c&3GQ!#:c-!#://38!#:/9!sI-:!#@i+!#:;,!#:/:!,cS/!sR'!#9F9!,ZE/Q!#8d+vQ!#7~:d!sX,!#7F/1S!#7F/yQ!#6e:!,N2$S@:!sj%!#60-@:!#60<!,E=$!#5q>!%X&$!#5Z:!,8]&!#5C,!xD$;!w[8BO2S@<!w^CDO2S@=!|O,>!#3h@l!|O+=!|O&F!s+$G!#3Y8!w$$Q@;!#3;%!#BG%!#A=B!un3!$?S$S@?!#AT2Q!s9$!|[0CO2S@@!ulCEO2S@A!zO1!ui;m!ui+A!ui3012o!uEU!$Yw$S@B!uE5B!uE$!w|-@>!yy&!vx$D!s+$Ef:!4Fa&!s8&Ff9!s8+!}n02!s00!sd&0f2!%WL%13E!sf%!sZ%i3K2l!x2%Ki3L2x!s2%Lf3f2f1f0O4n2002!#@2$0002014112S!s7+!xL$!xj$0Q@9!vs?\!#5^54!%5h+!vy&@8O1f0Q3yQ?lQ@9O2!u@0I!s+$J!v+-!wY%J!v+,!#HY0212J!s0,!s@'f:!v+'!%%j$3Ii3M2_H!s2$!%8k$!#Bd$S!u~91!u~A?p!u~?J!u~52b!u~4?o!u~-?p!u~'2Ki3N3_H4!ty$N!v,&1f0O2n2111!t[%121!#L&,Ki3O3_H!xl%O!sS'0!sS<P3_H2!sS$P!sSEQ3_H!zh%Q!sSER3_H!yw%R!sSC!wQ%!uP?!4OT$!w+:4o!w+'62!#6Z%!#nA-4nO2S@CQ5D!2V>-p+038Q@C!#35$6Q?Vp+028!5/r'?V!2XR-fA!#i_-If[O3!$=-,!$9Q+f0!#V;&=p+01!+Gx,S@D!s>/2OO3S@E!$9T9!$>MIf1!$>J$55p+054p!#xL$^p+05!+%v,5!+%v'5!+%v'56!$>J~!$b7%!$>J~!$dW$O6S@F!$>M/S@G!$>P<!+%|%2PO:i3S2HrpB113S!s9$Q11Q@D!x+0!+_x%f1O!%X4-!4:j+!37-$!wsA!we$6!wj+8!we&7O1f2!we&7!we+7!we+7O1O8p+02S!u%&R!&yn&!ti%!+T~%f3O!{X'!+?7%f4O2S@H!%x/1Q!%>,Nhp!'$g%1!++J<5!/s,'@!&$4;!%_}$f0p!5qs&Tp!&0w0p!&04'!s]&@!&$C;59O1O2S@J!%><55!/sU'@!,%f$4!/sU25!/sU4@!,%f24_!&1a&OOfkQ7MfgQ2Wfc!%><2U!&jF$:9Q1yf6!xrM;!tV$p+05=!xr&<!$Dn$_!s2&!xr&<!xr+<!xr'X!xr&!/hL'p!&p-%T2h!#6`$T!x[/P!x[Ogp!5gu&_!x[=!+>B'@!&$O/S@M!x^0!wj&NQ@!xI$Wp!&'L0p!&&a,!x_'LO2S@O!xb:8!sv%P!xb7!+>a'@!s'$R!x0$!xe3!t_&S!xh1!+q^/S@Tp+04^!&+B&OOfjQ7MffQ2Wfb!xk3T!0{]%o!2Vu&1yf5!xr'!4;a,5;O!4;a1!%r\$!$94%6!s%$!3qu&26!4o_%!#SC$!sV&=O1n!44N'0000S@U!3q|+!sd,@UQ!4cx$!s4+!#T2%!45p%Q!$}k%!$Tn'!sk,S@V!3t>,!sD'wO3S@W!s<3!s{'S@XO2Q>\Q@WQ@!35w&!#UM'S@Y!#XF$Z!3tL1!{=%!3td4!s>%!t''!s@5!3td+!s_3=!u@1[!sF8!uB$\!s>5!uD,]!~]&2hQ@\!2Q1&w!w]$!sv&f0!w=16@!s>,!w1/pB0122S@^!w8-w!wx71w!tg&_!s7-!t`,`O2Q>_Q@_Q@`Q9]O3O3!u1&>O!3tU+!4:p$25Q@]Q@[O2S@a!ux3>!u`1b!sC5!v],c!sc3?!sF1d!sF8w!wy2?!t@1e!z@&@e!vw'!yd&@^Q@Z!sZ&@!uK4@d!sU'V!sU+>!vJ+!s:&!tj-f!vy-!sD'!th,!s9+!tf,g!$m7%!3,h-@h!w,+!t`4n2!4>h21!#F9'!sF=!4AE/!#IF$T!tx-_!~s+!y86!sC,!u?-!s;,!z5/S@ieQ@i!sK'!#9P&Q6zO3S@j!vi&6zQ!{9-!1jx%71Q!4E5,!y%%wO2S@!%?>,!sB,!#4<2l!}n4@l!}g/!{v%Q!3~L$5A!#5I4Q71f0Q!t;Im!t;5m!t;4!v}$@\Q!{q/!t8%@k!t1En!t15n!t10!0i6$!{U-!vO&3!#3=7!uZ'0f0!vt$!t+'f0!tG3o!tG5o!vg5S@p!~u$XQ@VQ@Y!yE/!t8'!#3`%!vm,1w!t:3q!t:5q!t:/e!~$,f0O6i3U1!#W%$U!#3v'bQ@c!#75$@eQ!~w/!tU+!|U+!t\1!s=+!tc3r!tc5r!tc/!#Fw%!sh-!sW-!#3`1p!4M~-5AO1!s3$!4L~'9!{[3BO!$iO/O!4Mg-!x`%6z!4+r,!4Mj%z!2-p$@s!4Mj&z!4-/$@t!t$,A!t$8!5-}&!tK,!tm-!sv%!sk$!#9T,!te3!sA,!#bx&!sd4!xp,!tO8!}G%!4NT1Q!4NO$!yw$!4Mi-!s+$V!s+%!z27!z&+!z7/!s-%!xW3u!xW5u!z<7A!#7$+!z7&!xn4V!xn2!#8y&pQ>\Q@gQ@fQ@h!|39V!u#7V!u#8v!u#5v!u#H!#9%X!#7G55A!yh,!#@a%2!|b4!#DZ5w!u05w!u01@tg06<HQ6zO!y]$^!sp&!3uQ$!#:%0!#Ak/!s@5!s},S@x!4UK$WQ@jQ@!4e|%Q2!65q'!wC'`p!$xW'1o!s5,Q1PQ:0O1S@yO!$0z&!%8@$a!sW1a!te/7O1S@zO!#NGH=p+05<p!$@R$!uk$>O1f9!uF&!+3N'5!+3N'5>!#NG&Z!#NG%YO:p+04C!uK8?!uK1?O1Q!uC9@!uC1@O1Q!u;%g06<jS@{Q4C!u,,@!ss$p!$>a$!#53&f<!u,&A!tM+A!u,+A!u,'!'w@%2\g06>N!ss\p!1X_&]fjp!#R0/9p+058p+057p+056Q7Mp!%gs/g!#P6/A!#BP$|p+0!t?$!4AJ$!#P=7!#P$-!#Og0!+2u'@}O2S@~p!&Iq$!#Od,!t5%A0!#Od0!'^[/SA1p+04fp!&U/+!#SC-!vS$frfnfHfGfAfEfF!%g$$!'Hk+Mp+04Lp+04Kp+04Jf6p+02gf5f4f1f0g06@1g04Q^!%7+$5<!&1f$!%6x+5BQ!7^7'2a!|g$1Q2YQ8R!%yg$1PQ55!#7h$!|g$c!sZ$!&ss$!,'a%R!%-|%!$G:%!%']2!5=X$A!0to$SA!2ED%3qQ:nO1SA4Q!&PE$A2O1SA5!#D1$A6O2SA7!%/B8:nQA4!#Gh%A4O2SA8QA3QA6!%1NJA2QA5!sg'5!&PP42@O4SA9QA7!%1N95!3oh$A:!$>6D!+-x/5!+-xF5!54'2A;O2SA<!vV+A:O1SA=Q!%4s'A;O1SA>O2SA?O2SA@!vV9A:QA=!um'=O2QA<QA?!%4{SA;QA>!sm'>!%4{+^O4SAAQA@!vS;!541$AB!%4{-ABO1SAC!%4{$AD!u/:BQA!5De&ACO!%4{2GO4SAEQAD!%Lz8?hO2SAFO1SAGQ!%2t'AF!}U%H!%5FdJ!xQ0M!xQGK!xQ3IO1SAJ!tm-I!tm%K!%5F=K!vn%LO1SAM!sa-!4X?$AN!&PmG8!yM$O!&Ph+8>O!&Ph&8?!%LB&SAP!s/'Q!&P`/8>!&P`2SAR!&Pc/!sk,pB1!sF$S!%6i0UO!%6i%AT!sY%!sB1!%N6;WO!%N67AUQ=nQAPQ=o!2F~H!2vVD5`!2F~7!2Dl,rO4SAV!2G-,!2Ed$!2Es'AWO4SAX!3Dd@!2FX:AYf9Q:@!3aR5!tX6xO4SAZO4SA[!2FLd!3>`$!2F;&:1!yo%\!2n@'8y!2[Cl53Q5;O3SA]Q5:QA\!2FRk!2EZf!2Dx,!uA@!u3%!v5+!&8A&SA^!2[#s!2EESQ1qf8Q1w!2E6&!s7$1f2O2f9O2Q!2Zi-<Q!2ZI'SA_Q:!&T@&3lf8O2f?O2SA!6;O$q!3[E$f8!}<1!s+>!2DpaSAa!&811Z!2Z_&Ab!1Qr,5WO2!#Ke%Z!&8=-Z!&8=/Y!&8='!s`,3!5hp$!2p//p+02ep!'0@%!0Ef$Bp+04h!&8]4!&Y]T!s+$!$,8$!%DCr!&+W$:!%b`+A4Q43!32#:!#B7$A8!#<N,Q!#A=$!#=n$!#<S4AGQ!#<0HAJQ!#:j'AMQ!#:;CAOQAQQARQASQATQ!#7{S}!3/SI!#68+:>!#6u0f9Q!#7x%AW!3UFB4!#7`:c!sx03Q!#7;f!2VU$UO2SAd!2Vl,;Q8yO3SAe!#79g!2Wn,AdQ5d!3O}K!#76~!#76+!3&cb9!#Bz$!uG$:DO!3&`J!v4$!w$+!#8++f!#8+~!#8+Hf8!2cz$!$eY%of1Q1Nf9!#ZO&:5Q!#7o$A`!3jK%N!3kM$!#7^~!#7^0g!#7^$AbQ!2Tw55WO2O2!#\@'!#7YG42Q41!ss,?}O2O1fF!&I%$!#7J~!#7JoO4f`g05dfSAhg05NMSAig05gY!$&/'X!$&/N!#XC4!$&/5!+dv'A!09H/Q@!4Yp%f!-k5$!#XlC!t/%AjO2SAk!$%|9@!#Dc$lQ!#Xr&2SQA0Q!#XH4OOfrQ7MfnQ2Wfj!$%12\f7O6OvO7i3V6Hstr!482$3Vi3W4Hlv!|Q$3W!$=A'!#bn&!$<s'i3X4Hrdd!w<$Xi3Y4Hdir!s4$Yi3Z3Hfd!si$Z!s+$3!up$f0fAO!}q%K!t$=!#a'E!$;#81!$;#Bp+02R!#^|%QO:e!ti$S!t^$e!#hf$1Q@E!$6>%2O!$641N!yNOep!+Jv%1!,P<<!tm$!yN%!05l/SAn!#_G/7!xa%o!$6:$!&N=,p!&MR2!yX'mO2SAp!yX:6!su%q!#_m66!#_m&ArO2SAsp+04!1;j2!t^'t!uO0A!+c|/SAup+04\!&O3&OOfhQ7MfdQ2Wf`!zK3!12lC!$>sK@FQ!$?K~58!%Vo3p+02T!yj&SO:pB113!$H=$!$7+/M!ySO!$<\$p!6~/$!yS;!,c='Av!$<a;!xY$Q2Op!$<]?f{!yN'vO!$<_:!,cP:5!,cP'Aw!$<#$!,cP2!tS&!yB0w!$<\2[!'G=&OOfgQ7MfcQ2Wf_!y?3QO5g06@L!vu%!5,,$!yE%!4a%/!yJQ!xrS5!$FJ~!$FJ$7!y}8!$D'&!#470!3}z$RO1!#4ANAnQAo!y/&!#3W?!#3L'AqQ!~m-AtQ!~@LSAxQ2D!,Bq0!s/+!+_[03Q!5C=,AcO2SAy!u>4i!uC,!ze4!6lP$Az!{l0!'/t$@JQ@Jf2f1!u`7!{@7!,Kv&!{z+!s}+!sM5!{g$!+T2$4!,K%25!,K%4A!+T224`!&^7+fhg06CBSA|f0O!4`H&TQ1U!&,V/:O1g06D_SA}!$?K,!$2t,`!s0+a!s0'2O!sg-9O1p+050O!+;8$g05KiSA~Q1J!$Wc9:O1!up63O2O4Q8<O3fdf!8%%$g05M;SB0Q1U!s:']!u5$O2SB!$$K%O!+eR'i3[3a3'pB013[O2i3\3a2!s5%\!sL&r!#=O$AiQ!5EO,!{l1Ax!sJ$!#{4$D!{qCfp!7/W&!,^%<5!,fJ'B!/QQ;!$Ej$!|V&!'FH,p!'E]2!s[&B2!#6_;!,f]:5!,f]'B!$3|$4!,f]25!,f]4B!/Qd24]!'G/&OOfiQ7MfeQ2Wfa!}^,!5E42!$J<B@MQ@N!up&!$IQ?!$IF'@PQ!$Hg,@SQ!$H:IQ2DQ!5Bi$!#3LN!#3?5lp!$R,'!wE4=O1O2SB4!xL0!,:<,!sQ-<!sQ%5QB5!#3U&!#<E2!x67=!#3U2!t;+!sM5!x]$!/Md$4!,C>25!,C>4B!/Md24!wk$!'\\,Q!#3S@=O1Q!#3N'>!#3N'!$%t9!#3N0<!#3N$3!#3N%Q!#3I>=!#3I2=!#3I1g!#3I%Q!#3D$!s5%!#3:4!#33&!#3+&SB!#Jt$rSB8f0!$5p%Xg06F:!#>i-2!5Dp+!tP+8O!5Dl,fjffp+02mp!1lb%32p!$SI$!v8$9!v8+9!v8+9!v8+9!#S^/7!v5$4n!$%s%!|I4p!|FM!|C&@S!|=0fbf6f7f8p+04Gp+04Fp+04Ef>fDOd!5?h51!58^/OQ7g!#?,5!0}Q$!|vbjp!#6a'!|K4;!|K%9!|v0!&CU$AzQAz!|`'!#6A2!|97;!|`49!sM<!|`$!+Fv%!,Y&25!,Y&4B!+Fv3a!'^T/!|]A;!|]/<!yK+!$Zt9!|]1:!|]%1!|]G;!|]3;!|]2e!|]1e!|]J!|Z%f0O5Q!1yG%!{l%!yI8T!yIg!#YX$p+01cQB5!y30!$83$B9QB9!y3'!|<3!xd7<!y345!sM<!y3$;!#68%!y33!1E`4B;!y33b!'a</!y3A<!y3/=O!$<$/!$;>+!$:o'!y30;!y3%2!y3G<!y33<!y32f!y31f!y3Q!$>W$!1r2-B8f!1rl,p+02Q!yH9!$#l$7kf2!1r~;B7!sn/R!sn9V!sn'3!1s8J!#No{9!#Oz~!#Oz$;!#Oz7WQ2wf3!'mG$!$nm$!}<^n!#7d+!#7_3?!#7_$<!}R0@!#AW7>!sQ%=QB=!}h'!#G=2!}A7?!}h4<!sM<!}h$!''c%f!}h3@!}h5!''c3ep!'gF1!}kA?!}k/@!}k+@!}k+@!}k+@!}k3>!}k%5!}kG?!}k3?!}k2i!}k1i!}kJ!|\/T!|\9X!|\'5!1qm&!yaG4!ya:!#jV-AlQ@|QB<QB<!x~'!#iq3!#if'!#iPEfrfn!wvB@!wv/A!wv+!$FI9!wv1?!wv%6!wvG@!wv3@!wv2j!wv1j!wvVU!wv9!0iH$;Tf6!#dlk!#4AR=!#5L~!#5L$?!#5L7[Q2wf7!${J$!zcF6!zc92!zI$mp+01i!#4s3B!#4s$?!#5F/C!#5F7!$Jx$B@QB@!{F'!#_:2!#4w6B!#5F3?!sM<QO2SBA!#4i$i!#5F2C!#5F4A!#5F2hp!';i3!|QBB!|Q/C!|Q+C!|Q+C!|Q+C!|Q3!$P,$58!|QGB!|Q3B!|Q2l!|Q1l!|QVX!|Q9!0[D%!#4w$O2f9!1^e;!yf18!yf:3!#5P+!y;4D!y;%!6'2/5E!yf8!3fn$BCQBC!yf'!#P82!y?7D!yf4B!sM<!yf$!+6B%!,Ct25!,Ct4B!+6B3jp!+%83!yfBD!yf/E!yf+E!yf+E!yf+E!yf3C!yf%:!yfGD!yf3D!yf2n!yf1n!yfH!#6`~!#6`=A!#6`~!#6`$C!#6`7_Q2wf;O:f1!{rB:!{r:5!#6_+!{G4!$OR$BE!{r0G!{r8!zJ$SBFQBF!{r'Yp!'Jc9!t01!{r2E!sM<!{r$!+;N%!,A625!,A64B!+;N3lp!'KJ6!{uBF!{u/G!{u+G!{u+G!{u+G!{u3E!{u%<!{uGF!{u3F!{u2p!{u1p!{uB!xz?;!xz:6p!+c,%1n!xO4!w#$SBH!xz0!,=}$BEQBE!'Jn%!5{j$!+2K6!sr1!xd2H!sM<!xd$I!x/%!,?M25!,?M4BI!xd3mp!+326!xdBG!xd/H!xd+H!xd+H!xd+H!xd3F!xd%=!xdGG!xd3G!xd2q!xd1q!xd@!#5S~!#5S=E!#5S~!#5S$G!#5S7cQ2wf?!-27-!{N1=!{N:8p!5Py&0!{N4!$\/$BJ!{N0J!#5J7!&jz$BKQBKf5!{d%\p!%A+0!{=7I!{d4J!sM<!{d$!+>h$5!,<g25!,<g4B!+>h3op!$+w7fw!{gBI!{g/J!{g+!,CY'5!,CY'!%RK$O!v61p+05?!{gGI!{g3I!{g2s!{g1s!{g:!xl6>!xl:9!#;=+!xA4!6F~$B!%@o0!,0x$BJQBJf6f2p!8/]&!#;#,!x/7J!xV4M!sM<!xV$!+?]$5!,?-25!,?-4B!+?]250p!$+F7fx!xVBJ!xV/K!xV+K!xV+K!xV+K!xV3I!xV%@!xVGJ!xV3J!xV2t!xV1t!xV8!#57~!#57=I!#57~!#57$K!#577gQ2wfC!,]S2f@!{@:;p!5_8&3!{@4!$iT$BO!{@0M!#5-7!&xG$BPQBPf8f4p!$FP5!{/7L!{V4O!sM<!{V$!/;k$5!6D#25M!{V5!/;k25!}<$!#w44fz!{VBL!{V/M!{V+M!{V+M!{V+M!{V3K!{V%B!{VGL!{V3L!{V2v!{V1v!{V2!x[,A!x[:<!#:h+!x04!6Ga$BR!x[0!64c$BOQBOf9f5p!$?b'p!#:R'!wv7M!xE4R!sM<!xE$!2Rj$5!6Dv25!6Dv4B!2Rj253p!$@K=A|f1!xH11!tO2!xH+N!xH+!18o'5!18o'!s0$!xH0L!xH%C!xHGM!xH3M!xH2w!6;{$!xH'!s5&]!t~$!xM,!#4w~!#4w;M!#4w~!#4w$O!#4w7kQ2wfG!,XS+fC!{<:>p!6$9&6!{<4O!{<%T!{<0P!#4q7!z&$SBUQBUf;f7p!$8U'p!#Ki'!{'7O!{R4T!sM<!{R$!2Q?$56!{R3P!{R5!2Q?25!}8$!$9>:A|f3!{R$!,Xd$!vK9?!#8C+!ux4!tP$SBW!vK0!2:}$BTQBTf<!5oh$!$-j$p!#8,'!uf7P!v54!sM=!v5$!6M|$57!v53Q!v55X!v536p!$0;=A|f4OSSB!2t:$!#ao+i!#ao8!/p~$7kfJ!%Z`%TQ1Uf6!u&-R!#3<-S!#3<'!6<~'5!6<~'!s0$!#3</Q!#3<$HO7O4SBZ!#3?BR!#3?2R!#3?1|f6!#3?-!s5&]!u%$!#3=$SB[!#3B~!#3B?!,@l~!,@l$5T!#3B630Q2wfLO:SB\!$e+$i3]4HA3!+?I$]i3^3ms!$T9$^!y&/h!y&9!/we%tQ2DQBYO2fI!y2/5!xN1!y2,R!y2+!13_'5!13_'!x9%O!{r1p+05G!#9HFQ!y/3Q!y/2{f5!y//!s5&!y/$5!#>o-BZQB[QB\f0!uD&8!s{-T!uD/U!uD+!63Z'5!63Z'!s0$!uD0!5|$$5J!uDGU!uD3U!uD1p+01@f9!uG-!s8-!uJ$!9=A,!t7?V!t73V!t75Af:!t72!s8&!t7$:!#<y~!#<yA!,>e~!,>e$5X!|]84Q2wf!-x_$!v|?X!v|3X!v|5Cf<!v|2Df=!v|+=!zU+!sD'Ef>!sD+>!w@~!w@A!,9p~!,9p$5\!w@88Q2wf!-hV$!v1+Gf@!v1+AO2g06GUp+05!}\$]p+05`p!+;P&;p+01IfBp+05Y!wY$p+05W!yd$!|w$fffef_fcf^p+04kp+04hf5f1f0O!0I%$!'9k~!'9kB5!3nX/5!3nXF5!3nX/!u~,fBOD!#7Y+BQ1[!+2?/5^!wl$!+2?r!w:9O!,Cm%!,EE$!'D4%B!t[-]O!'Yi/5`!%Io'!#5=+!w_~!w_F!1>`/5!1>`F5_!w_37p+03<fC!w_/C!w_4_!w_yZ!wd7!w_-C!w_+C!y<1!w_0a!w_0!#4K~!#4K=!3nL~!3nL$5a!#4K7=Q!9Zq'!zL~!zLF!3lX/5!3lXF5a!zL3!uH$>fE!zL/F!zL4b!zLy]p+05\p+05[!z[,!zL-F!zL+F!t[-a!zL2d!zL2!u='G!u=4c!u=y^!uB7!u=-G!u=+G!vr1!u=0e!u=-!|a~!|a?!3ld~!3ld$5e!|a8AQ!9Zj'!x&%I!x&4e!x&y`p+05_!x42!x&-J!x&+J!t[1!x&0h!x&0!s_$K!s_+K!s_-f!s_2i!%]r,!xa~!xa=!3h&~!3h&$5i!xa8EQ!9Vj'1dfM!vL+!#Go-!'q:15l!vL,!%f{+!u-|j!v9~!v9&l!v98HQ2wfdg06I8p+05k!t[$!#8:/!'my/p+03C!s^$fO!yz$!z`$p+05dp+05cp+05bp!46A&Vp!6Z+$!#^&,l!#aO7!0e6$WfS!#bK1p!7@q,!#Le/k!#^:2!sx3!0XB:5!0XB'B!/Yf$5!0XB25!0XB4B!/Yf25Qp!$T_0p!-Tn$!#X$53!-PD$dp!#cn/Lf9f5f1!%aS/@@O2SB^!%g]7!+/c$B_!%g]$B`O!%ai&B^O1SBaQ!%g]$B_O1SBb!%g]$BcO2SB!+509B^QB!7pC&BaO2SBeQB`QB!+53KB_QB!+5q&Bb!%g]5kO4SBfQBd!%d0:!'r,$Bg!%g]D!0Qb/5!0QbF5l!%b21BhO2SBi!vV,gO1SB!{P$!%g]$BhO1SBkO2SBlO2SB!5B^9BgQB!+4m&BjO2QBiQB!5BfTBhQB!5Bf&Bk!%g]'4IO4SBnQB!5Bi:5k!vS%!5Bi/BoO1SB!5Bi%B!5Bi9BoQB!5Bi&B!5Bi352O4SBrQBq!+5YB3H!tP%sO1SB!+5Y,B!+5Y$B!+5Yd6!3M{/6!3M{F66!x]3vO1SBw!tm-v!tm%x!%gi<66!uP%yO1SBz!sa-y!sa%{!'v1M6!+4v&SB|Q!%fF16!$y9$!%fF76!,&/&O!%fF0B}!5-@BJQ!5_l2ZO!5_a%B~!sE&!s/o!6,_drf6!%Ue,!s2;!6,\26!s64!+{P&!%W<>x!t:H!t&6^O!6J0j6o!5~>'!5,zL!6+9~!6+9%8O6Q!6'HK!u^@!+7W$!7who!%Y_&SC0!%XTY9;Q>!t[/!sM:C0!%X<DeQ!8r@+!6&dp!%X%Co!7uo$!8qZ'9UQ9!8~7$Nf3Q23O2f5O2Q!8Sw$6t!48l$YQ6s!&X#$1qf7!8mz%O!%X1p!5D576B!%hT&C!%Wj%!s8%z!sE,!%+=76!$]P$4<p!0NZ&jp+05!$#8$!%W_%!%W5$!+=_~!+=_F!#@g$!#=@$!#;}4BtQ!#;NHBwQ!#:0'BzQ!#9YCB|Q!#8XD!s%'!%fu3!%vq3AY!%eh1!s=%:@f9QAZ!#5Pf=!tW$b!%uzq!%s_$9!8eQ3!%s_~012OQ!%p}&C!5Ki-6?!%pk&!{L6!{A0!%pk3Y!%pk73Mp+05G!{k1P!57/^!%pYyB!,Wc+Ba!%pY=!#K3$Be!%pY-!|P~!|P}!s+0!%p;'!%p$<!%oY$!sU2:?O4!%ofp1EQ1XO1O2SC2!%k[/!%o]kC2!%o]7!%lZ~!}#%g!}#+!%jF56!:4a$1!}4O!%jF1!#LG,Y!ss%!7\f%!}1~!}1`O4Q9E!#Ve8QAhO3Q9F!sD;iO3fJOb!%fB$3Mi3_3EN!$0q$_!%fO11!&~A4`3FR!sS%`!sSEa3HI!sS%a!&~n1!sS02139i3b3M!sS&bi3c3WM!s3%c!t5Ed3MU!sS%d!sSEe3HC!sS%e!sSC!sL$]fDf0f?!%ii211!t/;f2m!t-%f!uj7!6}1$!t--[!sLH\!sLA3]i3g2Hw!s2$g!tr+!uN?^!sx=i3h2e!w^%hi3i3HA!uG%ii3j2c!s2%jOC!s-$3p!/rr$f>O7!#gw?@Gp!%l$<!&Sg+12b01!'%o$!s'%f4O1i3k6HART2'!tc$ki3l4LOW!'@D$li3m5HinL!s5%mi3n3EN!$dd$n!t2%!v/=i3o3HQ!s`%oi3p3HC!s3%pi3q3FR!s3%qi3r3HI!s3%!%p-$3i3s5Hstk!s;%s!t7$si3t4Hmi!tK%t!yBEu5!uM$!sU$u!sU=i3v2HR!sL$vi3w4Hk!8AI$3w!|e?!t1%x4Hfr!sT%x!sTEy5Henv!sU%y!u6Ez4Hfc!sT%z!t'C!sL$!yS%4!$37$0f|f{O!#8c$!|gF{2m!t9%{!|ACi3|3!tf'|!sSE}2F!sR%}!sRE~2u!&[Z$~!sRD402u5pB0140!sRE12u4!sR$1!sRE22u!vf$42!sRE32b7!sR$3!sRE42b!uR$44!sRE52b!uR%5!sRE62b!uR%6!sRE72b!uR%7!sRE82b!w~$48!sRE92b1!sR$9!sRCpB013T!sxE:2u!tL%:!sRE;2u!tL%;!sRE<2u!s2$4<!sRA!|Z'i4=5Hpost!s[$=!s['!#8K:!sFC!s+$X!tI?212Ui4>4Hlk'!tB$>i4?4Hlv!s4%?!sb7!t0/i4@5Evsh!sU%@!sUEA4Esp!sT%A!sTEB4Ecr!sT%B!sTEC4Ef!sT&C!sTED3HA!sS%D!vf+1!vf>s!x]EE3cf!sy%Ei4F3st!s3%F!sF$dp$1!#D>$Y!s+$K!#xhG!7W]%rQ7yO9SC3p,5GBIND!s?04!4VGAC3p!7m&,e!tM&!sX?!7mr$Op!7F:%!7j/$P!7mr$L!%LQ%!&gp$Yf!#4<$!#B2$Yi4G3Hm!|/%Gi4H2c!s2%H!sE$ZO>i4I3HmdpB214Ii4J3E!#:p$4!'IH$V!w++!&-`44K4Hrej!sa$Ki4L4Hdr!|m%Li4M4Hmd!s4%M!sj?N3HX!ux$4Ni4O4U16'!s4$Oi4P3HcO!s3$Pi4Q3Hs!s3%Qi4R3LOS!s3$Ri4S2W!|H$4Si4T3LOW!s3$Ti4U2L!sX%Ui4V4U16!sM%Vi4W3UT!s3%Wi4X4LR!s4&Xi4Y4STK!s4%Yi4Z2Eu!s2$Zi4[4E176!s4$[!uN$V!s+$!&1z=p!zl+4!~T3!'I844\4LOW!vP%\!sTC!sL$Y!sL?2!sz$]3Hlk!sS$]i4^4Evsh!s4$^!u'Ci4_3E!7T^$4_!u2E`3Efr!sS$`!sSEa3Hbd!sS$a!~H2!sS6b3Hcf!sS$b!t$Ec3Hcl!sS$c!sSEd2H!sR%d!tTEe4H!#3D&e!t$Ef4HART!sT$f!sTEg2MI!sR$g!sREh3H!w-&h!sSEi4Henv!sT$i!uY?!yA%j2HA!sR$ji4k3H!83,$4ki4l4Hfdo!s4$li4m3Hfc!s3$mi4n3Hl!t/%ni4o3Hc!tj%!'U7$G!s2$Ki4p3Hpm!s3$pi4q3Hpq!s3$qi4r3Hq!#4>$ri4s3Hq!{e%si4t4HAl!tC%ti4u4HA1!#Av$ui4v3HA!sO%vi4w4HinL!s4$wi4x2HQ!s2$xi4y3HP!s?%yi4z3HP8!s3$zi4{3HP!#5;${i4|3HP!tR%|i4}4HPin!s4$}i4~4HP!yf&~i503HP!up$50i513SSP!s3$1i522EN!s2$2i532HC!s2$3i542FR!s2$4i552H!xT$5!-?g$!7OX$ui562!{E%56i573PM!t0%!#7d$!vy$2w!s+$!8_w$yi583s1!ut$58i592s!sQ$59!sE$!:%Z${!s+$|!s+$}!s+$~!s+$^!s+$_!s+$`pB013!sn$3!'Vb$2i5:2ra!st$:i5;2k!uV%;i5<2f!s2%<i5=1J!s1$=i5>3k3!ve$5>i5?3k24!s3$?i5@3k!wu%5@i5A2k!w@$5Ai5B2j!u2%B!tT$]i5C2!#B<$5Ci5D2Σ!s2$Di5E1!y<$5!'_9$Hi5F2!y[%5Fi5G4path!s4$Go").
Qed.

Lemma goF_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> In (addr q, zlen path + 1) (rt_live RT Σ) ->
  0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB))
                              (wz (goA_s1 pm)) (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7
                              (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1))
                              (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMA bsegs node nstep obsF (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m j0 k8 k16 k24 k32 J fP kP t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6 PMc cf F' fc'
    HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HqL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CSnprintf) as HsS. pose proof (Hcstk CSnprintf) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  destruct LIT as (Hf0 & Hf1 & Hfacc).
  pose proof (af_acc_live RT AF Σ m _ _ HART HqL) as (_ & Hqacc).
  apply (goF_ret_unbind (zlen path) (fun _ => goM_open p q path pm)).
  replace GOA_SNP with (cpc_of CSnprintf) in HA by (rewrite Hcpc_sn; reflexivity).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  1: exact (Hsnp [] [(p, GZ_STATE_SIZE)] q (zlen path + 1) 0x21280 P fP kP path ltac:(lia) ltac:(lia) ltac:(lia)).
  15: exact HA.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [lia|].
    split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
    split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m P path SLK)| reflexivity].
  - cbn [zlen fmt_sA length Z.of_nat Pos.of_succ_nat].
    repeat apply Forall_cons; try apply Forall_nil; intros _.
    + split; [exact Hqacc| left; exists (addr q), (zlen path + 1); split; [exact HqL| lia]].
    + split; [exact (Hfacc Σ m HART)| right; right; right; change (zlen fmt_sA + 1) with 3; split; lia].
    + split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact Hfdo.
  - exact Hms.
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RP) in HAe by (unfold GOA_RP; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m m2 _ [] P 16 xw Hfr2 HPcl ltac:(lia) I). }
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    exact (goF_open path pm p q Σ' st' m2 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPcl2 HPin HP1 HP2 HP8 HPL HQ2 HinL2 HA0 HA16 HAlo
             Hq0 Hq1 Hpq Hpm Hrej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ' _ _ cf' HAe)).
Qed.

Lemma goF_m2 : forall (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                             (wz (zlen path)) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                             (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openB2 ()) [] "#I:3p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g0000S10g000PS11O1g033jp,3ptrg000nS12p,2RTO1p,2Stg002?S13g002bS14g003@S15Q!s%1g003eS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004JS1>Q13Q14Q18!s\%?O1pB1!tn$@Q10Q1?O1S1AQ!s%-g004lQ11g01CjS1BQ1=!s%Yg00ZYS1Cp-0!tB%g007[S1Dg006JQ!u^$76S1E!uU$!uM&FO1Q1=O2S1G!u1':!s@%Hg008PS1I!vR$!vl%p,2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!w<$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg009fS1Jg00:FS1K!t?%Q11O2S1Lg00:fS1M!s<+fRg00=RS1NO4g00>lS1OQ1LO1S1PO3fQfPfOODg00?LS1Qg00@`S1RfPg00;FS1S!tM%g00B3S1T!xh1EQ1FO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO2S1[g00BQS1\!v-&fSO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fOfNfMfLfKOCO4Q1QQ1RfQ!t?'T!{P$5>S1]g036ZS1^fU!s:$7mS1_!s2&9HS1`!s2&:\S1afUO1fKO5!vW$ClS1bfRO1g029RS1c!yb'3<3S1dQ1RfTg03=GS1eQ1Jg02M0S1fg03>]S1gf0O1Q1OQ1fO1O3S1hO4i201gpB0120O2g03@0S1i!sn$p,1PfYO4g03AFS1jQ1RfUp,1PQ1Sg00;cS1kQ11fZO2g00=4S1l!zf%2!sZ$BUS1mfV!sl$[O3p,6clientp,1cfXg00P6S1nQ1<Q1[O2S1o!t%%lQ!}h%pO5g01B@S1qQ1KQ11Q1BO2S1rQ1M!s4%fQfPO4!z~11cO1O3g00JdS1sfRp,1PO2Q1sQ1S!t-%pO2S1tg00RFS1uQ1SfSg03D9S1vfRO1O2!tQ$8O1S1wO2!uQ$KZS1x!~Q%YUS1y!so%wO2S1zg00HOS1{!tC%HS1|Q!v4%aO2!t;$Q!u6,!|&$}!u6'1!y-'`O1!tB$!{7/!s%+!~V&~O1S20O1S21O!s$&S2!w-$0VMS23!}p$f_O2O3Q1|Q1{!t''a!uI%x!tA$y!s<'bO1!tk&{O3!v<'!sA%cO1Q22O2!~I$!uu%@S24!sK1d!sK&!u-1!s%GE!s%B2!uP$5!u['!s$,S26!s;5!sI37O1S28!x_&l!t#-!tig!s%3!sk8;O1S29O1S2:!tc';!s,%<O1!s$aS2=!wF-!zZ%3ENffO1Q1xg01dAS2>g03FkfgO1g03HFO3g03HffhO1!v2$ug00RcS2?!#89%3Σ0O2S2@g03JCS2AQ22!yH$!sH&fg!{j&USS2Bg00UmS2CQ1}Q!z2'h!sG&WbS2DQ!sB0!t,,EO2S2Fg01V5S2Gg01VTS2HO1O2S2I!se$X9S2JfH!u,$KVfL!s/$LmfMO1g00YGS2K!t>%lfN!ud$0[kS2Lg00]2S2Mg00^BS2NfaQ1op,2gpp,2tpf`f_f^Q!#3m%Sg03[mS2O!{0-m!}36!}&%2PO1S2QO1S2RO1S2SO2S2T!ym'!sJ&U!wK$\MS2VO!{v$nQ1<g03]\S2Wfn!}3%!tL%!~t$oO2O2f]f\f[fZfYfXfW!sF&2T!sQ,T!#6F%S2X!s9%!#4u$S2YfV!s7'!u5+O2fU!sj'VO2S2Z!tT+_6S2[!tT%fTfSfR!#<W%OfL!sJ+`!uN$\fKg00`fS2]Q1=O1S2^fjg00aHS2_Q1RO1O7O2fMO5p,5Hlawsg00bbQ1R!#?UI!#8K%O8g00N]S2`g00d:!sf83envO5S2aQ!sL$eU!sL@b!sL%fl!tW@O5S2c!sP%hI!ss:4S2d!sI%ia!uOKO7S2e!s[%k>!s[CO6S2f!sS%lV!uK@g!sL%mm!sL<!tO+6S2h!sT%oL!sQ&!sK$!sE&3S2i!sE$10j!sE9j!sE%2I!sE9k!sE%3g!sE9l!sE%5F!vMB!xn'6S2mg016d!uPD!sZ,7S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zg05hoS2{Q1Rg04W:S2|p,5nstepg03NDS2}!tY$Q1>g01:F!ta+DSp,2ISO3S2~O1S30g03cDS31frfpfqO3fng018DS32fPO:f0Q2aQ2zQ2`Q2bQ2yQ!tB$Q!t=,Q!t8'30Q31fvftfuO3frQ32fT!sg%!s^%`Q2cQ2x!sgCzfxfyO3fvQ32fX!sg%!s^%`Q2dQ2w!sgC~f|f}O3fzQ32f\!sg%!s^%`Q2eQ2v!sgBp+01Cp+01Ap+01BO3f~Q32f`!sp%!sg%`Q2fQ2u!spFGp+01Ep+01FO3!t%$Q32fd!ss%!sj%`Q2gQ2t!ssFKp+01Ip+01J!ss%GQ32fh!ss%!sj%`Q2hQ2s!ssFOp+01Mp+01N!ss%KQ32fl!ss%!sj%`Q2iQ2r!ssFSp+01Qp+01R!ss%OQ32fp!ss%!sj%`Q2jQ2q!ssFWp+01Up+01V!ss%SQ32ft!ss%!sj%`Q2kQ2p!ssF[p+01Yp+01Z!ss%WQ32fx!ss%!sj%`Q2lQ2o!ssF_p+01]p+01^!ss%[Q32f|!ss%!sj%`Q2mQ2n!ssFcp+01ap+01b!ss%_Q32p+01A!sv%mQ2n!s5$Q!#R`~!#R`-Q1JQ1LQ!#RC,p+01dQ1NO4Q1P!tt%!u,$b!u2$ODQ2`!tR'!s?%!sD%!so9e!so,S33!#@d$t!tM%O7!sp$!u>'!t{,!sy$!u$$!s~%!#>h$3uspO2S34g01=1S35!sf$g01>MS36Q1R!vt%2!s;%?_S37!u}%+01d!w8&!sB%A0S38!sW'!tY$Q1[O4!#9u$OUS39!u?$LQ1qQ!#LW4g01BWS3:!#Uk+0O3O1g01C4S3;!s=14S3<!#Dv'+01eO2O3i212pnpB0121Q33!te'CQS3=Q1}!xA/1cO1!sf/dO2S3>!sX$Q3=Q1r!#PF4g01DIS3?!sZ1@!sZ%2B!#FZ%3>O2Q!#Fh&!t@3O2S3A!sA$LQ33O2O2!vu$Q1xQ10Q1rO1S3BQ3@Q3!#HO13C!t5%!#Pv&E`S3D!tW/Q!s5'!sX+E!sX,Ag01G4S3F!sX1F!sX2GO3g01HHS3H!|+'!w_$Q2EQ3>Q1PQ33O6!u+%!s$3!}YFhp+01fp+01g!{c%d!}Y&FO:f0!{`1e!sF%!{`8g!{`,!{]Lf!{]+eQ34Q!{J&Q!{E+e!wN%!{@-g!s=%!y#%!{;'e!{;0Q!{62!zP1hO2S3IO3!zM&!uA8h!}{/J!z<,!zi@gO2S3K!zi@Q!zd-!sU$L!zd3K!zd%!zL,J!zL03BQ3LQ!z40Q!z/-gO2Q!yw0Q!yr-!sC$GO3Q!y]7K!y]$J!y]=!x0;g!x0+f!x08f!x04!z-%!x02f!x0NiO2!x,Ai!x,/M!x,?3I!wvL!yN$N!wv3I!wv3M!wv4N!wv=h!wv?h!wv?I!wv$M!wv9!~SFlp+01jp+01k!~S%h!~S&J!~S%!xZ8i!xZ+h!xZ8i!xZ4k!s=%!xZ1i!xZNlO2S3O!x]Al!x]/P!}dJkO2S3Q!xlL!sU$R!xl3Q!xl3P!xl4R!xl=k!xl?k!xl?Q!xl$P!xl;!wY-j!wY4!xh%!wY2j!wYNm!}5Cm!wV/S!}5@O!wGL!xw$T!wG3O!wG3S!wG4T!wG=l!wG?l!wG?O!wG$S!wG7!}3E2!|Q$np+01o!}3%l!}3&NO:f0!x',l!x'4o!wG%!x'1m!x'M20O2S3U!x-@20!x-/V!|^JoO2S3W!x=L!sU$X!x=3W!x=3V!x=4X!x==o!x=?o!x=?W!x=$V!x=9!wG/!x%&!wG2n!wGN1!|LB21!wD/Y!|L@U!w5K!xe%Z!w53U!w53Y!w54Z!w5<20!w5>!sC%!w5;U!w5$Y!w55!|JF4p+022p+023!|J$20!|J&R!|J%!wq,!sK$0!wq121!wqN4O2S3[!wtA4!wt/\!|:I23O2S3]!x'L!sU$^!x'3]!x'3\!x'4^!x'=3!x'?3!x'?]!x'$\!x'7!w--2!w-N5!{yC5!w'/_!{y@[!vtL!xL$`!vt3[!vt3_!vt4`!vt=4!vt?4!vt?[!vt$_!vt3!{wF8p+026p+027!{w%4!{w&V!{w%!wX'4!wXN8O2S3a!w[A8!w[/b!{`J7O2S3c!wjL!sU$d!wj3c!wj3b!wj4d!wj=7!wj?7!wj?c!wj$b!wj5!vlB9!{FC9!vi/e!{F@a!vZL!x2$f!vZ3a!vZ3e!vZ4f!vZ=8!vZ?8!vZ?a!vZ$e!vZ1!{DF<p+02:p+02;!{D%8!{D&Z!{D%!w>?;O2S3g!wAA;!wA,!w>@g!w>L!tD$h!w>3g!w>2!t[8<!xv/i!w_4h!w_=;!w_?;!w_?g!w_$i!w_3!~&F<O2S3j!v6L!sU$k!v63j!v6G=!v6/l!v64k!v6=<!v6?<!v6?j!v6$l!v6/!zmF@p+02>p+02?!zm%<!zm&^!zm%!vrC>O2S3m!vrL?O2S3n!vr2!su-!sF$o!w%G@!w%/p!w%4n!w%=?!w%??!w%?o!w%$p!w%1!unH@O2S3q!un=!sF$r!unGA!un/s!un4q!un=@!un?@!un?r!un$s!un,!yoFDp+02Bp+02C!yo%@!yo&b!yo+!vRBBO2!vO=CO2S3t!vOGD!vO/u!vO4?!sy/!v[=C!v[?C!v[?t!v[$u!v[/!uI9DO2S3v!uIGE!uI/w!uI>D!uI?D!uI?D!uI?v!uI$w!uI'!x|FHp+02Fp+02G!x|%D!x|&f!#vT$!v,6F!t%%!v&CG!#;V,!v#=G!v#?G!v#?G!v#>!t|-GO2Q1P!tq9H!tq-6!ts>H!ts?H!ts?H!tsIH!ts>I!ts3!xDFLp+02Jp+02K!xD%H!xD&j!xD$!uW4J!uW?K!uW?K!uWIK!uW>L!uW5!tT6L!tT?L!tTIL!tT>M!tT1!w'FPp+02Np+02O!w'%L!w'&n!w''!u81N!u8?O!u8IO!u8>P!u83!t56P!t5IP!t5>Q!t5/!vEF!sw$Rp+02S!vE%P!vE%22!vE+!tq0R!tqIS!tq>T!tq/p,5CALL0g01fj!se%!$'T%2m0Q3!#R'$O5Q!#Vr'!$'w$2log01KKS3xQ1<Q34O2S3yO4S3z!vx$sQ1uQ3Eg01h?S3{O2S3|!$L`%S3}!sI'S!so'iVO2S3~Q3yO2S40!sF+Q3yQ1pO2g01jlS41O2S4!$N++!sD'Q1{O3S43O2S44O2S45O2S4!wDGYp+02Wp+02X!wD%U!wD&7!#>+$zQ46!uq$}Q45!svF]p+02[p+02\!sv%Y!sv&;!sv%!sm%`Q40Q44!svFap+02_p+02`!sv%]!sv&?!sv$!sm&`Q42Q43!svFep+02cp+02d!sv%a!sv&C!sv%2Q43g01Ie!}V'!xL$1oO2S47Q1[O3g01L5!sD'y!$/c%3g0296S48!s<%!s+$!yC1f0O4i221zpB0122f?!s`%f0O6!sQ3!sz&4Q!su/1sQ3~f0O2!sf%S49f8!si&1O6!sE%!$1@&!s_31Sf0!$W>$4:Q41!sj,;f5!sj&2!sj%!$^F&!sT&<!sT$!su1!z9&!sx&!z8$!su'=!su+3O6!sP+!sx0>!sW%,6Hstk_cg01lDS4?!$PK%SQ1lQ1YO1S4@p,9cstack_ofQ4?O1O2p,8!s8'g00T:S4AO!{x$Bp,5HcstkQ!sq+{!sf6S4Cg01PlS4D!#@H7mO2S4EO2S4F!#@NDn!#@N-S4GO2S4HO2Q1sg01O5S4IQ4FO1S4JQ1SQ4IQ3AO1S4KQ4IQ4GO1S4LO2S4MO2S4Ng01QSS4OQ1BQ11Q2BQ4I!sp%R8S4PQ4FQ4Jg01RZS4QQ11Q4JO2Q4HQ4Mg01S4S4R!sa$!s%%1!s%%g01SZS4!tK$!s%%1Sg01T:S4TQ3AQ4KQ!ss&KO2S4UQ4GQ4L!s:'LO2OBO<fVO4Q4NQ!vQ:nO2S4VO2S4WQ2I!$Xf$4IQ4WO1S4X!up&2!u~$YQ!$`M'S4ZO2S4[Q!uh4Q4PQ4WQ4X!tU'XO2S4\Q2IQ4ZQ!u\7Q!uW1Q4TQ2FQ4Y!sg'YO2S4]Q2GQ2H!$T9%6O1!sD&!t`-^OBS4_O<p+025O4Q4[!uj'!$71$rQ3CO2S4`p,5f!yk%!z<&ag01T]S4b!$[]%!t^%`O1S4cQ4I!sV11S4dO2S4e!sK$b!sh%f!v#:aQ4e!ukK4`Q4c!uk'cO2S4g!tH0Q4d!sD'dO2OBQ4b!tQ'!s>'!t_,hO<p,4FRB0O4S4iQ4f!v''G!vh'O1S4jp,5lv!v&/k!$^W&!$mh'4l!uz%!sN-1S4!|y$n!um:jQ4l!tb'lO2!sc0Q4m!sA'!sj$oO<S4pp,4Hlv2O4S4qQ4ng01W3S4r!wL&s!~p%!v5&tQ4r!um%!s<&!um,uQ4r!ty4v!sN'!t>$wQ4r!{7&x!s?'!yy$y!sb%!xY1z!sI'!xb${!sb$!#3Y;37!#3Y0|!tq0|O1O2Q4r!#3N%}!sA'!}r$~!t$'!}S/38O2S50O2S51!sq/51O1O2g01WXS52Q4lQ1lQ25O1S53O2S54!$f_$!wB$S55!s_&53O2!s?%g00O8S56Q4l!s<$S57O2!$u+%58!s/'9!t?'!sl$:g00[OS5;g01X@S5<!sc%f1O3pB0000i232HapB0123S5=Q5:Q5;!tI'7O2S5>!t$%pB1!sI$?g01XdS5@!$jK+5A!sW%!$kZ,{!s@&B!s4'zO2S5C!sq+!ty$DQ5@!#:D-5E!sn'!#<>%!sb&!sB$F!uN'>O2S5G!sp1H!sp$4addrp+03>!$i|'s!$jP+!s?&O2Q!sr+!$jV'p+03@!s[&!vr'!s+%f4Q4Qg01Z5S5Ig01Z[!v{'O2Q55eS5JO1S5KQ58!#3+&Og01[<S5LO1Q10Q5LO1g02g2S5M!#8l$[hS5NQ11f2O2S5Of!sE$PS5PQ11O1O4S5Qg01\FS5R!s8$g01maS5Sg01]HS5T!s;'^3S5Ug01^RS5VQ5Vg01_2S5Wg01\dS5XQ!sQ&Q5UQ!sG$Q!sB$_RS5Y!tX%aGS5Z!s1%`=S5[!u6$6O2S5\g01ajS5]!#7U&!$dv&!$ie&S5^O1S5_O2S5`O3S5ag01nES5bQ!sn&!#49%2S5cO4g01bMS5dO7S5eQ2]Q5VO1Q!tr9Q!tm$Q5\Q5bg02i8S5f!s7$cQ!t^%4@O2S5gO3O4Q5dO7O8g01bm!sr,WO2S5hg01cOf0f2Q4QQ2>g01daS5iO2Q1x!s6%eAf0f!x8$iO3dg01em!u1${f1O3O4S5ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|_$7i284__x!#C~$!y6+!#DG%5_O2f!v=$kQ1sf1Q1uf2!uQ$!z@-127!s+$8f!$Q]-fGO3i297__arith!tI$9i2:8__sat181!s8$:i2;!s8&77!s8$;i2<!s8'8!s8$<i2=!s8'9!s8$=i2>!sn'0!s8$>!st'?5cstr6!s5$?i2@!s5$5!s5$@i2A!s5$4!s5$Ai2B!s5$3!s5$Bi2C!s5$2!s5$Ci2D!s5$!tv%Di2E!s5$!t=%Ei2F4cstr!s4$Fi2G4Hlv!sB%Gi2H4FRB!s_%H!s:'I4Hbd!sH%Ii2J2H!s2%Ji2K1!sK%KQ1s!#{e%u!#3y%!w0%g01fLS5lQ11Q3E!wf'uf0Q3{O2S5!$69$!#I1'5nf@!#V;-lO2S5ofM!#I=%uQ5o!s_$!s\&g03df!#R;%2AFp+02mp+02kfjO!#8/$!$veR5Q27O1!s$CS5p!tt/mO2O2!#?0%4W!#H2Do!#;W/5qO2S5r!#E;%!#E3$KQ4IQ5qO1S5sO2S5tO2S5u!#E-?\Q5rQ5t!#B6J!#GO%UQ5qQ5s!#?b%5s!#GD%WO4Q5u!#GD:oO2S5vO2S5w!#GD-5wO1S5xQ4ZO2S5y!t|95wQ5x!t='xO2!#G%&!#Ey%6O4Q5yQ!#Bz%qQ4nQ4sQ!#@k,4uQ4vQ4wQ4xQ4yQ4zQ!#?fC8!w51z!#>s/z!#?f$}Q!#?S99O2S5!zi$!#@F/5!#@F$54Q59Q5=Q5?Q5AQ5DQ5EQ!#;u2?!#;u:?!#;u=A!#;u7Q5KQ58p-0!xI,11Q1JQ5Lg02dHS5}g02e4S5~Q11g02e]S6!sS$!#F`$4jO1S61O1S62O2S63Q!sO$Q!sJ%61O2S64!s4&2HO2S65O3O3S66g02fFS67O2Q1OQ5LO1O3S68!#<p&Q5M!x@$!s+%!#<X$f4!s65OO4O4f!sO<!s<3NQ11f3O2S69O4S6:!sy7!sJ$4O2S6;O4S6<O4O4O4Q!#=s%Q5S!#;J8!#;a?]!s+$pO2Q!#<^'2!v;$=!#;Y%!#<Q+!t,Wf!w4$=Q!#>=4!s%/5^!#3|16>O1S6?O2O3!tf$\!t[h!tR%{O2S6@g02gnS6A!#?J&EQ1EQ2PO1S6BO1S6CO2S6D!tE&S6E!tHBg02@oS6F!tdVgQ!#@x/~O1S6GO2S6H!tL&g02ASS6I!sk7f6O6S6J!v8/!uyF!#8zT!s%9!%-v<!%0YD!s$ES6KO2S6L!xp0O8!s$%Q5hQ5jpB212!#>h$!#>}$6!#Af$!#A^$i2L4__x!#]u$Li2M4__x4!s4$Mi2N4__p!#B>$N!#3n3sQ5pf3!#4x%uf4Q6?!#BC$!#MX$!}<%M!#fd%4@!s6%Nf7!sX%6Kf4!#4}0!s+2!#Bl'!s+$L!s+$M!s+$Nf0Q1|!#?@%57O2S6O!#<p,3AO2S6P!#6=,BO1!#CW-CfDp+02Pp,3USPO!#Bi$!s+%:!s+$;!s+$<!s+$=!s+$>!sD-?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s2-I!uw%!#@|&!#a_&!#`g$!#`w24C!#<h931O2S6QO2S6R!#?MC32!#;>/6SO2S6T!#=D'6RO1S6U!#?U+6SO1S6VO2S6WO2S6X!#=W86RQ6U!#=W%6UO2Q6TQ6W!#?]S6SQ6V!sm'V!#?]%ZO4Q6X!us;2O2S6YO2S6Z!#?]-6ZO1S6[!#?]$6\!u+:ZQ6[!t='[O2S6]!#?`19O4Q6\!#?`p;!wH1^!#?$-6^!#?`A<O2S6_O2S6`!s^0`!#?`LB!#?`:B!#?`=D!#?`=!xF$!#>=$!#>8+NQ11f!zX$a!#<d+!#6n?Z!s+$\g03f>S6bQ!#7&+TQ1UO1S6cO2!s9'pO2S6dO3O3g01``S6e!sg+!sI'!xh$fO3S6g!#;Y&!#5_?!s[$!#l6$Sf0g02j]S6hQ6c!t<&iO2!#mt%Z!$Di$1127!#P1&O!#M4$!#3D~!#3D5!t|&!#5Y%6iO2S6jQ1[O3!#o-%6jQ4=Q!#N$$4>!uX+f0!#o2,p,3U16Q1yQ6j!#v~%3fa!sz'cQ1p!}2&6Z!#3eD3!{C1kO2S6l!#88%[!#3],kO1S6mO2S6nO2S6o!}W?6]Q6lQ6n!#3UTkQ6!#dp&6m!#3U%[O4S6pQ6o!#3X:!u/$qO2S6r!#3X/rO1S6s!#3X%t!u#:rQ6!#MN&6sO2S6u!#3X1:O4S6vQ6t!#3[p<!w>1w!~{0w!#3[A=O2S6xO2S6y!s^0y!#3[LC!#3[:C!#3[=E!#3[?!#3X2!#IS$!#3S&g03gBS6z!#DtT6dQ6eQ6@!#A\&6S6{!~x;!|q'p!$#\$6|g03gfS6}!#d3%6~f!#XE$!~W~!~W5O4O6Q1[f0O!#[^$K!$%[+1[!#4\$7!~@%Q!{P%!z/S!y:%1!y2'71!y,/71!ye%!zTF=!zT072O1S73!sp-2O1O2S74!zZ>>O2S75O2S76O1S77!sd-!s7$8O2S79Q5@!uq,:!z&'[!z8/70O2S7;!#i:/7<!{DIE!{D;E!{D>G!#;yQ!#;o-!#NqU6@!#Is/S7=!#LV'7=!#I{B!t^$sQ1{f!vD$>!s3&!wd$?!#HY-f0Q4I!y4,JO2O1f<O!#bB$!{kHi2O!#cq&!s\%Oi2P5cstr!#d^$P!s+$!#H'i1{!%OQ$p+035O2O2S7@eQ7@g03hC!wr-4O1!#;'&r!#;'D4!{=1AO2S7B!#;'%s!#;'+7AO1S7CO2S7DO2S7E!#9&>6uQ7BQ7D!#;'S7AQ7C!#9i%7C!#;'%\O4Q7E!#;$:4!v$%F!#:}-7FO1S7G!#:}$7H!ty97FQ7G!t:'G!#`63;O4Q7H!#:wR73Q!~`+77Q79Q7:Q!}P?!#wm&1;O1S7IO2S7JQ!#wb'7I!#Q0&Q!#w]$!sH%K!#w]'7L!s/'M!#vx%!#wH$7I!#wH+!#wB%7N!#wB/!sk,!#w?%7O!#3-0G!#3-:G!#3-=I!#3-7f2Q5JO1S7PQ7Lf7!s3&Q!#uI,!#`q%Q5}!#`>/2GQ62O1S7RO2S7S!sB'3!sK3!%[8%7TQ65O3S7UO3S7VO3Q!#`]0!#`Z?3!s65!#`Z8!sO569O4O4S7WO4S7X!#`#`Z!uO$HQ5`!#^B%!#`&$0O2S7Y!#5f'Z!#^P`!#J|02!|P$[O3S7\Q5bQ!#\p'S7]!t6`6@Q6A!#7m-^!suC!#_0\!v;-_!sVA7YQ6Ag02hUS7`Q!#NX'4lO2S7aQ14Q25O1O3S7b!#B5&!#_M+!to:7=!#z%C6AQ!t=%7aQ1<O3S7c!t,+!#]tN!#]l$Q!|G,sQ1Sf1!#x]$2!}f&Sf!xE'd!s:%|Q1{f!s7$e!#]T+5O2S7fQ1|f5Q57!$My's!#^$&7gQ1|f4Q7K!~03!s+2!#]n1!#yb/!~|-KO1fQp!$EO&Y!#]B%!#;q$9i2Q!#<:&!#xC$Q!s+$!#<^$!#E]@O!sV%i2R!sh'!v\%R!s+$!#E{f2!$DE0!%dW,!#<`%!v?$!s813fa!%sX'p+02kp+02jO4S7hp+0!s{%qQ1rQ7h!$Sz,34O2O3g03i]S7i!#xI/35p+033p+02l!#xS$rf0O8!wz$|Q1{!s?$!x2,S!s6$Q1v!sR$!#5w$jQ1u!#b5-5O2Q3{!xh'!%qC$7j!yb$Q1sg03k:S7k!t#&O2!z1'!%NC/f1f0O4S7l!#=,-7O2S7mO3Q!%r?'!#xe$!t[$!%g^$!zj,!$$U$7n!sJ$!z%,i2S1n!yh$Si2T1p!s1$TO!$Z-+!uk'm!uk2m!t6&l!uk%o!uk26!uk7o!uk'Q!uf%m!uf47lQ50!uH130!t8&o!t8%p!uK'!uB$30!|E012S!u8,!$KyD3:p+038p+039O3!u-$!$Ky%!%_u$!ut+o!ut+7p!u`29!u`&S7q!uc0p!uc1!tw%!uc3!x<-;!$fX$!uo-3!uo%3!#Ld%r!uo13!uo?!wo,31!sl&0!sl%s!u52:!wo7s!u221!u276_!t~24!t8&3!t8%t!t~14!t~;!wmF>p+03<p+03=!wm%:!wm&!%c{$1sQ7r!uN2<!w]+u!uQ0t!uQ24!w]B?O2S7v!u`27!u`&6!|s/!u]%7!u]<!#H'$76!#JND?!#JN0wO2S7x!t3&8!#JN,wO1S7yO2S7zO2S7{!#HS96Q78!#HS&8O2Q7xQ7z!#JVTwQ7y!sm'y!#JV%gO4Q7{!#JV/7vO2S7|!#JJ/|O1S7}!#JJ%~!tu:|Q7}!t-'}O2S80!#JM1FO4Q7~!#^Fp!$hU-2S81!#W_-8!#W_%!#Vj;IO2S82O2S83!s^0!{g$!#K\6!#KP'!#wr$UO1S84O1S85O1S86O2S87!#K`+86O!#K`0!sH%8!#K`'89!s/':!#K`/86!#K`38;!#K`/88O2S8<!#Kc/8=!#Ww<R!#Ko:R!#Ko=T!#Ww;89Q!#Ka+!#W}p!#HF'6dO3S8>Q5b!#}1r5Q6>!#|QD!s$3S8?O2!$&J3!uA?!u3%!#FO+4Q8!#G[$8!#bj'!#ZEH4:Q8?O!#F4+1pO2S8AQ!ya,!#ZK&!#E&&3SPH!#ZC/!#DW$!#c6FO!sV-!#DKk!u<$<!u#$!#6F&|!#6FD@!~;1BO2S8C!#6F%}!#6F+8BO1S8DO2S8EO2S8F!#4O>80Q8CQ8E!#6>S8BQ8D!#56%8D!#6>%hO4Q8F!#Yn:@O2O2S8G!#6J-8GO1S8H!#6J$8I!ty98GQ8H!t:'H!#Yn3GO4Q8I!#6GpI!w21J!#5g/J!#6GAJO2S8KO2S8L!s^0LO1S8M!#6J787Q8:Q8;Q!#4e>S!#4e:S!#4e=U!#4eC!$-Q3!s%2!#Y]92GQ7RO1S8NO1S8OO2S8P!sJ&!#Yn+4!s\04jO2S8Q!#Yi$8RO3S8SO3S8T!#YnI!s+-6;f9!#|U%5O2S8UO4f9!#YW&O4f2!s2-!sl=!sg%9O2S8V!se0!t&'6O2S8W!t&23!#[T7!sY'7O2S8X!sY%!sG88O2S8Y!$<A$O4!#8mf!#[7$RO2S8Z!$9]+2QO1S8[O2S8\O3S8]Q5b!$;n,!$:+'9O1S8^O2S8_O3S8`!$;Hf!$6J%!t2+!$S\$8a!t&g8`Q5bQ!srL!$<@C!w%BcQ6AQ6d!#[r&8b!u3a>!wL,8]!#=b&wO2S8c!$Us'S8d!#^5|!w[&!{[$e!t?+fQ!$>59;O6S8g!$>5KZ!s+-\Q5cO3S8h!#@A,!xw&i!#c1$!x3+!#]e&!#]kR!$<Q&U4__x5!s4$Ui2V4__x!sT%Vi2W4__x!s\%Wi2X4__x!sd%Xi2Y4__x9!s4$Y!s+$N!#5dBsQ1Sf4!#3{$jQ1uf7f8!#N3$sQ6Kf3O2S8!$iQ$uf9f:O2f4!#Fv&!#3o$l!#^|$!#7o'S!s3+uQ1S!sZ%!y$$!#RX'4@!s`%mf!#A,'Q1S!tG%!vs,f9!#_W?!#_iC!s+$!$>Y$U!s+$V!s+$W!s+$X!s+$Y!s+$Nf0Q6OQ3{!#QW-V!#]c/WO!#TV&LO1p+03M!#`m,!#tB+YO2S8np,1PfIfWfYp!$|e&gp+02i!#`|%!#BC$!#C?~!#C?O!wC$!$gp$!u>'B!xo%!wP'!$Y@'606!#UL+Cp+03A!sU%3p+03?!#UL$3@p+02bg03O\S8op+02aO1Q1xQ2LQ2MQ2Np+035!&J&/p+034p!#`i%3!&H:'SQ!&J--p!$RQ%2SO2S8pQ2UO2Q!&IR$S8q!&H5&Wp!$:Z&S8r!&IV-!u&$O2S8sO!tu$!s7$0p+02!tr$np!$[`&!#b8$!sa&8pO2S8tQ2XQ!%+`$j!#d&3!$r^$8u!xR$Q!&IY&Q2[!tX-vp+02h!xy+f!y0+dp+02cOOp+02`Q2\p+02_Q2^p+03>Q!&IV,S8w!vb%g03mmS8x!&JD'oCS8yO2S8z!vr@8qQ!v/,SQ8s!xO,O2S8{!v2G!v#18uQ8{Q2ZQ!uUC!uS$!uP$g040^S8|!uU$OS!wP$!%-h$Dg042<S8}!#H-+p+02bQ8w!sJ+CO6Q2L!ya36!um45!ur,!ya=B!ya+~!ya/!y^0!$4]$!y[2DO2!yX%!y]B!yX'~O2!vT,k!yU4!y8$p!vo$!yR2C!s@'ip!v};!yO%a!yO&`!yO&?!yO,f0!$><$!vO/7!vO46!vT,!vO=C!vO'90!}2091!vR0D!{X$9!vU4EO2S93!vX%3!v]A!sa&90O2S94!v[,l!v[4!vA$S95!vy%!v^2!tX&6!v{$!vf<!va%b!va&a!va&@!va,!}&$43QS97Q1R!z<&8xQ!|~67!vk,!vf=D!vf+8!z7<E!z7/S!vc,F!#7>-O2S99p!~E1!vr7!vm'8!zG/m!vj4!vM$Q99!ve3E!zE'k!vg@!~D$bQ!~:%AOSO2f0O3i2Z2mspB012Zg044`!#<#'!vU,2b!w@%93!vb2!uR$Q91Q9!yLH!yA1!y'-!xqCp+03@ORf1!$<2$012K!u$%Q2LQ1D!xa@!tx4!w|,93!wr1:!u;WQ9:!u9J!ve'!wH%@OSf1O3Q!&`&%p+03Cg046;S9;!sX$Q!#=2$d!z$%xQ2Lf2O2f1O5!#36%!uf98p!wj+!{I=E!{I+<!{I<F!{I:G!{I3=p!#7y0!v_7!{I'<!{I/n!{I4!|e%9=!{I3F!{I'!#;-$!w1;!#:l$!w#&BOSS9>Q2L!w%/EQ!v|%g!v|&f!v|-0O2S9?f3O!%D<E3I!v%$p+03H!#B<$EQ32f4O:i2[3HA1pB112[i2\3ms!$_q$\!tV/D!tV&f!tV&e!tV,Q9>O2f2O5g047KS9@!u3,!u02!{^@9p!x{+!xv=F!xv+A!xv<G!xv:H!xv3Bp!|}1p!x{6!xv'A!xv/o!xv4!z:%9B!xv3G!xv'm!x{@!#<j$!xv&CO!uW$Cf3f0!&;r$!x~/!vq%9C!xe%}!v{-8of3!uQ%!sZ2F!t6$!wC@:p!wH+!wC=G!wC+D!wC<H!wC:I!wC3Ep!#7A5p!wH1!wC'D!wC-!wY'!tf1O2Q9E!wC3H!wC'n!wH@!#5F$!wC&DOSO2f4!vz/g!vz%4!t4$!|wEJ!tI$!uj%!uB$FQ32f5!%`2$!w[,H!tS$!w[@<p+03;p+03:!w[=I!w[+F!w[<J!w[:K!w[3!~~$!}?-p!we6!w['F!w[/2!w[4I!w[%G!w[3J!w[&!#J4=p!#5z'!w[&F!w[$6!w[/j!w[%7!t4$5lg048bS9H!wR'O2S9Ig04:!'2t$Q1>!#i4$O1Q30g04;DS9JQ!sV&O1!sC%!&g'+p,4gops!vK0M!vK06S9K!s|/!s1'Q9If0g04<WS9L!t/Dg04=hS9!$1l%O2S9N!tn%>GS9O!seDp+03Og03UAS9PQ1^p+03NO1g03VUS9Q!s5,WkS9R!s5,Y>S9S!s5&O4!#v$&!$s7&6CO1S9T!#tw'9UO8Q9NQ!tu'!uY$Q!uTFQ2~Q30Q2>!sP'Q2~O2S9Vg04?YS9W!u%&PO1g04@6S9XO2!t#H9NQ2~g04ALS9Y!sUDf0Q1{g04B_O8S9ZQ9Ng04D4S9[!u9Gg04EDS9\!sH3g00MHS9]g01;YS9^!sh4+03Pf!~`$R!u_&QO1f1Q2>Q11g04FYS9_Q!u|+QO1g00L4S9`O2Q9Wg04G7S9a!sB&Q1!$1+$!zA&Q!s?+n010!s#$20000Q1{!s%$`!s]+!sN'O=O5O7!#~d$O9Q!usIQ!uN9Of!}y$Q!x/,f!xV$11Q!uI/PO1Q!uD&!t~&P!u?;P!u?@P!u?+P!u?$7!sR-100!tw$!zNPV!w#%HL!sQ3f0O4!u&&!zFKQ!zAG1!zA%I_!|Z&!z9KK4!sE3!}>,11f0!{B$i2]1ri2^1on200112]00021012^10122f1!xi&12]!xiLf0!w,00!w,Rg04L!#6`Df0O6!s}$!taF30g019dS9b!tl%2O7i2_2g!$m~$_O9i2`2g!%=+$`O9i2a2g!#FH$aS9cO9!u2H5V!u2%M^S9d!xoFb!s@%f2!#8b$eQ5V!t6MQ!t1O!{d%2O6!t1$!vNHQ2]Q2~O1!~U'S9fO9!~`'i2b3rfdi2c3fd'!yO&b!yO$112c1112!vj%b!vYO!uITL!uI$9fO9i2d2ppi2e1qn10112d!t['e!$4F%dS9gO5Q9I!#Be>f0p+03JQ32f9O:i2f1m!sc$f!$tV%!$262!'7I1E!s+'X!$1R<!sm$!$u?%8|!$u?&!$&_&|O2p,6cpc!%ct&p,6Hcpc_m!%e`&!sE1!si$!tk&8|Q11!#DU-L!#N6%n!#A-%mO1O2S9!#ID@@p+03?p+03>!#Dg<M!#Dg'i!#_d0j!#Dj/N!t?%k!#Dm5O!#AH-S9lO2S9mp+03=p!#F<0p!#OE79iO2S9n!#Ds+6!#Ds3M!t$%oQ9m!#Dv2!tf&!#hd2p!#XV4!$NW%!y,%OSO2f:O!#u`$2f6!wQ1!#4=$!wD,K!wD&m!wD&lO!#RT+!wA9!w<%p!$n[$!wA;L!wA+q!#I&;M!#I&9N!#I&2!sx$!w3=p!#YO,9q!#I&-5!w54L!#I&$r!w23M!#I&&!#\Z@!#Mn%!{b1+03I!w;$9O5g06J^!#HZ0Q!#HUF9lO6!#H;;!#=?J30Q!#GyIQQ!#Gt'PO1Q!#Go$!s0$R!s0+!#Ce$O1O4Q!#GFfV!#Ak+RO1Q!#G/PQ9Z!#?:LQ!#FH4Q9]!#Cn9R!#F>$T!ti&S!#F>+!#Cn/S!#Cn3S!#Cn:S!#Cn?S!#Cn'S!#F/pQ!#F/$S!w&,!#F/7R!u?4R!u?;R!u?@R!u?+R!#F/7!#?vPQ!#?>~!ts%!#<s&!w5'!#>N~!#>N?N!tY+!#>C:p+03KQ3!#<S3!%yZ1Q2HQ2AQ9lO1S9s!%s{+!$?t6!&2p,S9tQ1OQ1}O1S9ug02o_S9v!u0'4addrQ9tO3!#4>710!']>$9wf0!t85f0!#7p/Q!#7p/4!th9O!th/xO3!sL9N!sL/y!vW%!#Iz'T!vW&]!'56%2StQ1@!'bN?xQ1=f7!#9t5[!#>10z!&WK%!$PG$!s+Di2g2a!t[%g!sP<!ts39u!sQ;!wI-!uL0c!wt'!v@$!&5r%!sQ+f4!#I++0O2S9{O3S9|!sN'=f1!#;^/f!$^G$9}O3S9~!$cj+!sD0:0!s?'S!s?-!vX0T!vX0:1O2Q57O2Q2`g04PNS:2Q1Rf2!se/:1!&_\$1cQ!'gw$!tq&1Q!%%Z%?f0O2O1S:3!t90U!t914O3g04Q^S:5Q1Rf3!t1'1O!$gL$:6O2i2h2b!#vT$hO2Q39Q1}Q1}Q!'Zj21O1Q:4O2Q3:!#Q8&O3S:!%MC%3;!s;/8!s[-O2S:9O2i2i2iv!t5$iQ!|d3!{@8R!{@-::O3S:;!&E;&!s$%!ss$TO2i2j3a0'!s5$ji2k2m!s2%k!yH+12]!#GSB9jQ9kQ!#FCH!#F80!#Ez'!#EhLp+03Jp,1c!$qJ$!#Ic$hf:p,7HmallocQ9tQ9l!$OU:LO2S:<O2S:=!$R:/9tO2S:>O2S:!$:m%4IQ:=O1S:@Q!$Q|':>O1S:AO2S:BO2S:C!$P%8:=Q:@!#LH%:@O2Q:?Q:B!$R+S:>Q:A!sm'A!$R+%uO4S:DQ:!%PH;MO2O2S:E!$R/-:EO1S:F!$R/$:G!u+:EQ:F!t='FO2S:H!$R21TO4S:IQ:G!$R5pV!zm/JO2S:KO1S:L!$Q[+:K!{t%M!$R>=WO2S:NO2S:OO1S:P!sd-O!sd%Q!$RAZ`O!$Zn%:RQ!$RD2!%Nc%!$RD7!'g'&!$A90S:S!$`-d!%8X,!$J^W\!$J^0:T!$~XB!%%WF!$H/&8iO3S:U!t'+V!sdA:UQ5bQ5`!%#,/!$_[D7>Q1|!$_P&:W!#9\'Q1Sf!#7r/XO2S:YQ1sQ:XQ5_O!$~B4!%;K$!#8Z'fO2f`p+034O3S:Z!tG$!$Cp~!$CpKg04S1S:[Q!&48%HO!$XC&2GQ8!{^$\O1S:]O1S:^!~]%!#HP&!#Za%FO1S:_O1S:`O2S:a!~j9!&8|3^Q:^Q:`!~}'`O2O<Q!#46$!~pX:LQ!~++:PQ!}RP:RQ!|Q3!%Jv@!$R[Ai!$i6+!uO$!$Tp%!%J]::a!%J>/!y%~!y%GO4Q2BQ:>Q:^O2eO4Q1CQ10g04S\O1g04TRQ1K!#C{2!#A7$bQ1Cg04Uh!#aJ-:bQ!#x3RS!#Aq0cp+03OO7f3f2f1f0O8p,;KEEP_MALLOCQ:!s\$Pf4!sH+7i2l2Hp!~:$li2m3mo!#?o$!#bd$]i2n2tr!s2$ni2o2mo!s2$og04XMp+03JQ8zQ9jQ1og027ES:dQ1qQ!%-g'8zO2S:eg04YgS:f!$y`%|!sD&9jO2S:gQ47O2S:hQ24g00QmS:iQ!%NB':gQ1wO!&Ie$O!%j?$7Q:g!#<Z$jO!#cN&1!'oO1!#dM1!%mJ08^!#d\<O1O1S:kO!%1#&8yQ:eO3S:ldQ:l!%[P%8!&KX$q!#M=$:f!#e'&g04[>Q:e!%P[+g04\\S:mQ:hQ:j!#fS&!$Yj$|!%2+-!#_`6N!#_`%!#_]-O2!&NJ+g04]6!#b_0!~y~!~yS!#<LW^!%M~MS:n!vf&!%N%%:oQ!%Mw0S:pf0!v?-d!#`q$2!$r\~!$r\S!wx~!wxP!$^%0!$lU13Q8S!$k]<!%EJg7YQ6d!$a?%!$xR&S:q!#BMB!%EaD!%DsD!%B3:_!$d5:5O6S:r!$d5J7\Q6A!uK,!$c^Y!$bj1!%:W$!#Bc%s!$y4$!s;'5_O2S:t!%y?'Sf2!%Bl$:u!s:$2`Q7ff!%&`&Sf4!sD&v!${|0!s+5!$a[6!$a7$!%BO8dO1fTfjp+030!$`N%!&<e$!#=Y~!#=YL3Q1|Q:g!%,X%!#9:$84O1S:wO1S:xO2S:y!$}+':E!#Qp0yO2S:zO2S:{!w-%:F!#Qh,zO1S:|O2S:}O2S:~!#Ob>:HQ:{Q:}!#Q`TzQ:|!#DJ&|!#Q`%vO4Q:~!#Q]:NO2O2S;0!#Q]-;0O1S;1!#Q]$;2!ty9;0Q;!&T`&;1O2S;3!#Q]1UO4Q;2!#QZpW!#QZ,;4O2S;5O!$|4,;5O1!$|l?XO2S;6O2S;7!s^0!$<:$!#6,A2Q4lQ:xO2!%3~+!s4$!#L]$:y!%3s';!&Q4%!%3p/:x!%3p2!%3m/!se,!|U$3!#Re<c!#Re&;!&R:%!sB1!#Re;e!#Re8;:Q5KQ;8Q7QQ89f:!%X]$;;!&:V:!#8U+7SQ66O3S;<!#8X1S;=!$}:>!&8Y'6<!$|{:!sI,:!${Nd!%RK14Q:wO1!$vN'!$zie!%UC'!#Uc`!#;>&5`O3S;!$xZ$!%TC&S;?!twa!#Uq$!&7F&6GO1S;@O2S;A!t0+B!$yN}!u>,CQ6JO7S;D!$y'I\!#Wz,cQ6fO3S;E!$xh3!$xdR!#<261Q1|f0!}@$Q!$wM%Sf4!#<,$;Ff!&\g'f6O2S;G!#;~%8O2S;H!$w^%Sf6!&$R$!$vlD!&6;@6O!}p-hO1!&qH,!#JFBh!#JF8Jfhfnp+036!#<i%!#<9$9i2p!%WM&!vR%!&Tx$!#<{^pi2q!sz'!#Lh$q!s+$!#=;ei2r3Hs!#UO$rQ47fVO6O3O4O5g04^Qp,!+%H~!+%H'9tp+03Lp+03Kp!$RV%2jp,3HTPO!#f;$=Q9mO2g02o>!#nN%!+LK&p-0f0Q:oQ2`Q1j!'P{$3Nf2f1O4g04_l!#:L'P!s;%!yc'i2s1xi2t1B!#{$%s00012012t12Si2u3pat!{?$uO2!#Pk0!&UC'f0!&t?5!#PP&!#KC~!#KC]!#9r07V!%7uM!#9>%5!s648UO4S;IO4S;J!#9y76;f3!s=,O!%6IggQ8a!%je-1FO2S;K!#93I!#7F[;C!#L#:7O6S;L!#:Vb\!%3|+5cQ;K!#<I5!sfK;E!vA$!#M1`!#8'$U!#819!#MC%Q4@f2O2!#7|,5O2S;!&G3,3O2!&G0%f3Q1uf4f!'7]$1sf4!%0^%5!&:i$;N!sA%!#8<WU!#8B8dO1!'#N,Q4A!$+U5!&GX-cp+032!#8%$p,5LOSTK!#81&!s+$!#X#~!#X#F!#7R$!#4E+4=fJ!s;&S;Op+02Rg04aCp!$Cx0p+02QO3g04b]!sA6!+95%JQ:d!'`H'3J!#5D$47!$#j%!%`W2LO2S;P!&bw-S;Q!sP&3~!#b_$;R!sa'SQ47!%6C$41O2S;S!#bm+!s?'1{O3S;TO2S;UO2S;V!#6~1!th+!&Jo$f0O!&N~$2p+01F!v9':dQ;QQ;VQ!&eU'5nf`Q;Pfm!sD&RQ;U!v`-9!#7W~!#7W`!#JH08QQ7U!%HVH69!#J0A!sM&<f4!#7E-!#7GD!%C1D!#Ei-!#5^d!#81%!yb$W!#K4h!#9='!%||&;W!#6hPa!s[$E!#6]f!#Gb5Q1{!#\>&!#6@$2O2f5!#60$2Q1uf3f!%gi%!#7#%!%xs$!sH%Q;FQ;N!#6BY!#6<H!#CK+!#6%4p,7Hstk_rt!&Vk/!%>Q~!%>QI3~Q1[O2e!#3+-SQ;T!~f-;!#lV~!#lVT!&Q%5Q!#Au_8!#Rj2X!{VJ!&-<$g!#gp'!si+!{[I!uD'sQ4:!&^t$!%GE&!&Qz%;YQ1p!%o=$!zd5f0Q41!%a\/!&#/$!#<}~!#<}S;O!%V&+!#JO/f0g04d8S;Z!$4A0!#JH%!sS%!sC'!+G`&;!sc&!&G$$2S;\!#Jw~!#JwU!z^y!#8H%!z^,]!z^I6g!zS_f0!zR';Y!z@<;[!z@'5CEIL0!zB~!zBU!yr-LO2g04eM!yf-!s=$fiO4O6!#Dk,3BQ3CQ3BQ!'@a,f0O2Q2HO2Q4bO2i2v1l!vJ$vQ!$0r%DQ4`!&uv$;^Q!'@o-c!&pW$;_Q4!'<,&!#ie9^Q;_!'@RQgQ2HQ1{!$#z&{!'@=3h!$13~!$13Q!#M>5!&x|:!#C405!#C4,5!#S~98U!sM/O4!%dr@!#Tc;6;O4S;`!t7%!#TIi!&NZ%!#4g$WO2S;a!#C1m\Q;a!#9q1!#fElEQ6GO1O2S;b!t&J!#Uw98fQ!#U\0!uPH6@!#<C3!#T]w7g!#ea%1f5!&+q%;MQ;H!s<&4!|h$f5!#T,eQ4d!#Dr23usp!}g,cf>fD!#Dl,!#Sg~!#SgRO4!&<e-LO2fq!#Su'2A!$8$'1S;cQ!#96%!,$K&!#=s1p,4CRB0Q1sp,5cr!'Ky'2@O2p,4Hcr2Q1sQ6hQ4lQ;cO2!sM0O2S;d!#ye%;0!#{j0xO2S;eO2S;f!#:X%1!#{j+;eO1S;gO2S;hO2S;i!#yo>;3Q;fQ;h!#{jS;eQ;g!#zV&g!#{j%wO4Q;i!#{j:OO2S;jO2S;k!#{m/kO1S;l!#{m%m!t|:kQ;!'Ok&;lO2S;n!#{m1VO4Q;m!#{mpX!#{m-oO2S;p!#{5/p!#{mAYO2S;qO2S;r!s^0r!#{mF!#zV:!$M]&Q!#zS2b!#zS=dO!%yX_!#W,1P!%y$/8NO2S;s!$4C+!'5S$!%x~T!#:@&8Q8XO4S;tf8!s@5Y!#;=&!s_-8Uf8!#;N,!s2-!#;\;8Q69!sQ%!s=2!sx&W!#Xf-S;u!%xWe!&x?$7aQ5\!#i4-6BO2S;v!#:uf;v!#<s,!$B<$!'Bt$2S;w!#;~r84O2S;x!#H{'y!#>#`!#i-$w!v;,!#>#J!#l>D!vRAxQ5bQ8Z!u>+z!#><Y!$:6<:O6S;{!u@-;]O!%vJ_!#>$,V!s+$W!s+$X!#>:;!s%,!#9f%f0!&D4'f3!#\%$|Q1{f7O2S;|Q1s!%v4$3!%uq/;!sV%:!s/$2`Q8mf>!s9%7f8O!%u/~B!#]36fO1p,1Pp+03\Q2@!#N_'!#<Y-!#=/+eO2Q;cfGfHf\p!%Ic%!$e:$9!#?k%!#>u$!#?k~!#?kK!s+$J!s+$KQ9sg04feS;}Q9l!$Ji~!$Ji~!$Ji&!$`7C!$_bD!$_#I!&AxH!,I16!#Ce$~!$XJ'!$_iFS<!}'$7>Q!$_b$!$_H'!sn$!$_H5S<1Q!$_3~!$_3RO2O6p,4LVB0!#U+&Y!'i[$<2g04hKS<3!#F6$lv2Q4kQ:[!sN&;!$sS$!'lv'<4O2S<5Q<!$Fg'Q;!&,/-<6!sA%4O!#4C+11f!$<|$!'kc$1!%Ke$iaQ1sf1!$tQ$i2w1y!sJ$w!sP%S<7Q<5Q<6Q4R!#5A6S!s|0!s19S!sS&4Q!t@%j?!tK+jb!#MC$0O2!$+j$012f!s+$SS<8Q;1!#Gf%<4!uR'g04kFS<9!#Gj0!#Gd$!tM9B!#FQ%4I!$xT$!uO':!$bQ5O<OBQ<3Q<3!s[&<3O2O<Q4DQ4k!~`$pf0O4S<;!s3$!#JW$k!&EID!+2#-2S<<O2S<=!#Ju%l!#Ju+<<O1S<>O2S<?O2S<@!#Hw>;nQ<=Q<?!#JuS<<Q<>!uV'>!#Ju%xO4Q<@!#Ju:PO2S<AO2S<B!#Ju-<BO1S<C!#Ju$<D!t|9<BQ<!&yP&<CO!&EL2WO4Q<D!#6e8!tV4TO2S<EO2S<FO1S<G!#If+!s7%HO2S<I!#KU^Z!#KU,<JO2S<K!#Ju-<K!#KU,!#8$L;9Q!$ER$!#J$@!$Dz@!s+$69f6!#HU,6!s=';f6Q8W!#]EI6!#IJ+!ss-S<L!sx%!#]Ei7a!#GP,EQ:_O1S<MO2S<N!#]Mg!#i@$!&C@,15!t3&OO2S<PQ8i!#zjn<PQ<N!#G^s!#]}<!#Fg98O6S<QO7S<R!#^CH!#=A%!#^82!#G8e!#G+:sQ4l!#FQ$sf1!#^6%!%FI+!#:M$f5f6O2S<Sf3O2S<T!#F}%8O2S<U!#},+6O2f:O2S<V!s]'!#;'-Wf6!$ET_!#G,-!#Fy3gO!+%0$Y!#_@%<3Q!%1F%!#4A/fO2O2O1fCfEfIp+035!#Fi%!#?@$!#?^~!#?^Ki2x2H!'J9$xO!xZ%!#Fw%f!%6\5DQ1cQ!,vm'!s0-!%su+f0Q1CQ5;!%7G%2L!,BS$oFS<XQ!,Ts4g020_S<Y!$F1A!$F%;f1O9S<Z!$FS&!%=&-!%2H1!$JI<R!%NK&<[!%NK;!&UV$!s8%<[!%M[-;!%M[3R!sR-:1O2!%Mc2!sr$p!%3S+!,@s$3Pp+03O!$7[$9uQ:;!%L_8!%??FVO!$u[-<\!%?B:!+Gb,S<]!%?B:S!sL/^!%?B:!%<zK!%<X$!%<8$!%;}<8n!u8/_!%;s+Q!%;n5<_!%;n:!%;_1Z!v71`O3Q:6!#D#%!%;=C<`O2Q:7O2Q:9!sZ&!%:b4;4O3!%:>8!s-$j!s+$!%:1/f4f3f0ORg024oS<a!{>&Q47!$1]'Og026GS<bf0O1O6O2i2y3ms!$z5$yf1!+L@$!+U@/f0O2S<c!#jl-P!+`Y&1sQ1u!#TL-PO2Q2AQ:!$^w$2!sh/d!$4y%!'&H$D!s@-e!$?3-!t&,!+OI-!sO%f!+OX,!sO,!#D{2!sR%gO2S<hQ2DQ<!%,+'!}C$!+P/2<AQ<g!zn9!+Qk,!|QQ:4O4Q<^O3S<iQ::!{P;f3!wK%!s$,i2z3Σ!wU%zO2!#5|XQ!#5w7Q!#53aS!#53'j!#53;T!#53-j!#53-!'/}4!#5_-:4!#534T!#53&!%Ae%!#53%!%Y8$!#53'!|D3<^!wrS!~4/W!~41k!#5E:U!#4w-lO3S<mQ<]!#5#~!#5#&<`!#4oA`!#4o=9z!#4UO9z!#4UFoO3S<n!#4XQ5f4f0ORQ!#4S7PQ!#4N+!#4G%2!#4G-!#4;0Q!#4;;Q!#4;%1!z$$!#4/0!#3{0Q!#3{0!#3o0Q!#3o,!#3X$!#C#3QO2S<oO2!#3o@oQ<gQ::!zR04Q!#3$9!~v1!~o%!&-2$f?!&-/$!,{w%!&2d=!t7,If5!%cctV!%cc+U!%cc'U!%cc'U!%cc'UO!%ccuW!%cc~!%ccQW!%cc$Y!ti&X!%cc9X!%aJ3XO!%aJ9X!%aJ?!s]$!sN'!%ccnV!%cc$X!w&,!%cc7W!u?4W!u?;W!u?@W!u?+W!%cc~!%ccjW!%b0'S<p!w8'!%cf~!%cf?S!%cf=f4Q32f3O:!#QY$f0!#>|~!#>|EU!#>|'!%tV<V!#>|-!%sf/>!#>|3U!sR/k!#>|4V!#>|&!%Ym%!#>|%!%nI$!#>|<l!#>|R<_O4Q;4O3Q:J!#L?~!#L?,!#@<'\!#@<0r!#>XAr!#LII]!s}1s!#LIPs!#>rE<J!#LIS7f6!#>o<R!#>o44!#>o<S!#>o;S!#>o$<\!#>oCS!#>o>S!#>oD!{p$t!#>oBtQ<gQ<]!zE06Q!#EB9!,;H4!~C'1!~CM!#Y5\2O9!#3#_V!#3#'u!#3#;W!~S/u!#3#-?!#3#3!#3S-!{D/X!{D1v!#3A4W!#3A&!%f5%!#3A%!w~%!#3A;:J!#3AS`O4Q;oO3Q;4!#JY~!#JY's!#3#As!#3#I^!va1w!#3#Pw!#3#E!#N37[!#u7,!#3ER8f7!#3E/2!#3E-S!#3E45!#XW61O2!#3N-T!#3N;T!#3N%kO!#XT-!&X^'!#XQ0!s|$D!s|6!#XN/!sL$F!sL5!#XK3!wY$xO2Q2DQ<F!#3f@EQ<xQ<l!zj07!zj9vO4!{I%<l!#4%@!#Kj%C!#Kj$6!#KjO9!#KjtZ!#Kj+Y!#Kj'Y!#Kj'Y!#Kj'Y!#Kjv[!#Kj~!#KjQ[!#Kj$]!ti&\!#Kj9\!#IQ3\!#IQ:\!#IQ?\!#IQ'\!#KjpZ!#Kj$\!w&,!#Kj7[!u?4[!u?;[!u?@[!u?+[!#Kj~!#Kjj[!#Kj,y!#KjI<p!#J`58Q32f7!#J`,!#?6&3!#?6~!#?6&4!#?6aX!#?6'z!#?6;Y!#?6-z!#?6-A!#?63X!sR/`!#>t4Y!#>t&!&BU%!#>t%Vp+03U!#>t'<n!#>bQrO4Q<JO3S<{!#;\8Y!#bi-|!#KI~!#KI6_!#>I0}!#?HA}!#?HI`!s}1~!#?HP~!#?HZ]!vj-=0!#?KS:f9!#?K/4!#?K-U!#?K47!#?K64!#?K0W!#?K;W!#?K%`!#?K/4!#?K84!#?K0W!#?K84!#?K0W!#?K;4O2S=!tE$DQ:O!#?K?:NQ=1Q;o!{S0:!{S89zO4Q<|O3Q;o!#?KB!vU35!vU1X!vU<X!vU%9z!vU05!vU95!vU1X!vU95!vU1X!vU<5O2S=!t7$DQ;7!vU@;6Q=2Q<|!vU0;Q<{Q!~C7!v:,!#B]%G!#B]$:!#B]O=!#B]t^!#B]+]!#B]']!#B]']!#B]']!#B]v_!#B]~!#B]Q_!#B]$a!ti&`!#B]9`!#@D3`!#@D:`!#@D?`!#@D'`!#B]p^!#B]$`!w&,!#B]7_!u?4_!u?;_!u?@_!u?+_!#B]~!#B]j_!#B]+=3!#B]Jy!#B]5<Q32f;!#f?-!#5G/7!#5G0Z!#5G;[!#8v%w!#5G/8!#5G88!#5G0[!#5G88!#5G0[!#5G;8O2S=4!#5G$!#^B3[O2S=5O2S=6!#5a?=5Q=!#|v9\!#=G-7!#6&/>!#B-8}O4Q=0O3Q=7!#6E@!vh6\!vh&}!vh09!vh99!vh1\!vh99!vh1\!vh<9O2S=8!vh:\O2S=9O!#b+@=9Q=8Q=!#8A-wf?!vD9~!$%/:^!#Yz-Q=0!vb=!#:#%K!#:#$>!#:#OA!#:#tb!#:#+a!#:#'a!#:#'a!#:#'a!#:#vc!#:#~!#:#Qc!#:#$e!ti&d!#:#9d!#7f3d!#7f:d!#7f?d!#7f'd!#:#pb!#:#$d!w&,!#:#7c!u?4c!u?;c!u?@c!u?+c!#:#~!#:#jc!#:#,:!#:#I=3!#:#5@Q32f?!#:#-!#5o2^!#5o$!#O$-a!#O$-!#6-/;!#6-8<!#6-0_!#6-8<!#6-0_!#6-;<O2S=;!#6-9_O2S=<!#6-B<Q=;!#5\8`!#9m-=!#6O/B!$8rCc!v80!#6f9a!t0/>O3Q==!#6i>!vk3=!vk1`!vk9=!vk1`!vk<=O2S=?!vk:`O2S=@O2S=A!vnA@Q=?Q=>!vM0C!vMDd!vMGb!#:50>!vJ;!#:3%O!#:3$B!#:3OE!#:3tf!#:3+e!#:3'e!#:3'e!#:3'e!#:3vg!#:3~!#:3Qg!#:3$i!ti&h!#:39h!#7r3h!#7r:h!#7r?h!#7r'h!#:3pf!#:3$h!w&,!#:37g!u?4g!u?;g!u?@g!u?+g!#:3~!#:3jg!#:3,B!#:3J:!#:35DQ32fC!#M40!#5W,?!#5W0b!#5W8@!#5W0c!#5W;@O2S=C!#5W9cO2S=D!#9DBDQ=C!#4k8!-|i,S=E!#5u/F!#5uCg!#5uF!-}&-=FO3Q=E!#5x<!vC3A!vC1d!vC<AO2S=G!vC:dO2S=H!vCCHQ=GQ=F!uz0G!uzDh!uzGf!#8q0F!uw9!#8o%S!#8o$F!#8oOI!#8otj!#8o+i!#8o'i!#8o'i!#8o'i!#8ovk!#8o~!#8oQk!#8o$m!ti&l!#8o9l!#6V3l!#6V:l!#6V?l!#6V'l!#8opj!#8o$l!w&,!#8o7k!u?4k!u?;k!u?@k!u?+k!#8o~!#8ojk!#8o,I!#8oJB!#8o5HQ32fG!#8o1!#5++C!#5+0f!#5+;DO2S=J!#5+9gO2S=K!#5+BKQ=J!#4C8!/&F-=L!#5M/J!#5MCk!#5MF!-~I-=MO3Q=L!#5P:!us6EO2S=N!us:hO2S=O!usCOQ=NQ=M!uR0K!uRDl!uRGj!#7y0M!uO7!#7w%W!#7w$J!#7wOM!#7wtn!#7w+m!#7w'm!#7w'm!#7w'm!#7wvo!#7w~!#7wQof3p+041!ti%40!#7w840!#5^2!s8$!#5^640!#5^>!s]%!sN'!#7wnnf2!s|$!w&,!#7w7o!#7w3o!#7w:o!#7w?o!#7w'o!#7w~!#7wjo!'<~R=I!#7t5LQ32fK!$3R-!#4Y2G!#F<$!#4V5j!s@%!#4S=!sS-kO2!sy+HO2!#4#8!/0?-=P!#51/N!#51Co!#51Fm!#510P!#51=Z!#51$MO1O2g04mFS=Q!u6%J!$6f~!$6f&K!$6fao!$6f&=R!$6f:!}h$!s8'=RO!$6f,X!$6f3o!sR-!w=-41!w=0!$6}2!t1%p!$6o,!$6}$m!x]$!$Ns;!x&8!,se-!$sR\43!y>F4!/%c-=S!%%n94!/-O-=T!yb5!$82~046!u?/S=U!$82@=U!$82H47!s}1V!$82O=V!$82Y4!/%#-=W!$82SQfP!$82/K!$82-l!$824NfFO6Q1c!}u$!}x$!}~zL!}~a40!}~+X!}~<1!}~/X!}~/Y!}~3!~R0!xe/2!}~A1!}~'!$g8$!}~'n!~'%!}~;=T!}`_4!zH1Y!}c;!,g7,S=ZO3Q=S!}B~!}B+!{R$!}$?V!}$J!+VA/S=[!}$Q[!}$[!/-|-=\O3S=]!}'RRfQ!}'0L!}'/m!}'-S=^!}-&!{5$!$Kv%K!#<6/9?fOO5!t<&ZO2!}S0=^!s\+L!s\3P!s\,!#KIKR!#KIs43!#KI'42!#KI&!s0%R!s0+S!s0&!#KIs44!#KI~!#KIP44!#KI$6!ti&5!#KI95!#KI35!#KI:5!#KI?5!#KI'5!#KIo43!#KI$5!w&,!#KI6!wB%!u?04!u?;4!u?@4!u?+4!#KI~!#KIi44!#\B,_!#KLI!t\}0!$|d>QQ!/vQ+!#>+$!#>%uN!#>%a2!#>%'`!#>%;3!#>%-`!#>%-[!#>%32!sR/Y!#=j43!#=j&!#Ii$!#=j%40p+03o!#=j<Z!#=jR=UO4Q=W!#Gl:!,q#,S=a!#Gl~!#Gl69!#<k0b!#=jAb!#=jI:!s}1c!#=jPc!#=jZ!-VR,S=d!#GlSTfS!#=g/N!#=g-o!#=g,!#<|'N!#<|2RO5!v\%!|pwO!|pb3!|p+e!|p<4!|D/e!|p/\!|p43!#Gs95!#Gs@4!}/'Z!}4%!}/&!#Pb$!}/=a!}/TVO4Q=\O3Q=W!#G8~!#G8'c!|LBc!|LJ;!|L1f!|LQf!|L[!/JY-=gO3S=h!|ORUfTf1!|O-O!|O-40Q<bf1!|O2O!|O0!+Yl$!uk$ifS!+YlA!#FO-V!#FOt7!#FO+6!#FO'6!#FO'6!#FO'6!#FOv8!#FO~!#FOQ8!#FO$:!ti&9!#FO99!#D639!#D6:9!#D6?9!#D6'9!#FOp7!#FO$9!w&,!#FO78!u?48!u?;8!u?@8!u?+8!#FO~!#FOj8!#FO,j!#juJ_!#EE5UQ!0</+!#;MuQ!#;Ma5!#;M'k!#;M;6!#;M-k!#;M-^!#;M35!sR/V!#;646!#;6&\p+03[!#;6&!|c$2!#;6'=]!#:|QbO4Q=d!#E,:6!#7s-l!#E,~!#E,6<!#:`0m!#;_Am!#;_I=!s}1n!#;_Pn!#;_Z:!vj/o!#E,SWfVf3!#;\,Q!#;\-2Q<b!%d_&!|<xR!|<b6!|<+p!|<<7!{h/p!|</_!|<4!|h0[!|<57!|<']!|A%!|<&4!|A%!#DL;!%LQS=cO4Q=gO3Q=d!#DL~!#DL'n!{kBn!{kJ>!{k1q!{kQq!{k[!/_y/!{hRXfWf4!{h-R!{h/3Q<bf4O1!+J7+fS!#DD55O2fW!#DAMZ!#DAt;!#DA+:!#DA':!#DA':!#DA':!#DAv<!#DA~!#DAQ<!#DA$>!ti&=!#DA9=!#B$3=!#B$:=!#B$?=!#B$'=!#DAp;!#DA$=!w&,!#DA7<!u?4<!u?;<!u?@<!u?+<!#DA~!#DAj<!#DA,r!#DAJj!#DA5YQ!0Xa$!$08'!#;-sT!#;-a8!#;-'s!#;-;9!#:Z-s!#;--a!#;-38!sR/c!#;-49!#;-&_p+03^!#;-&6p+045!#DD+h!#:tQmO4Q=o!#DD:!/u%,!#DA~!#DA6?!#:U0t!#;TAt!#;TI@!s}1u!#;TPu!#;TZ=!#;T]ZfYf6!#;T,U!#;T-6Q<bf7!#;T/V!#;T58O2fZO5Q!1#Y&!s/~!s/KG!s%$cQ1H!s%$c!yO$@!x#&2LfK!,Ee$!}H3fAf@f?!}N=!+dt'=v!}N<NO1O2f>f=f<f;f:f9f8!+Ms'=v!}^-4!+d034!+a=94!+eR/!}u5N!}u&!#Eo%f6f5f4f3OOf2g00_RQ8zO1S=wf1Q2^f0!,O>,!$O7$J!z?$2`!#5I^ip,1cfnf!%%s0o!$,0CP!|B1x!$,0:!+RS-=y!#3Z:!+U1-=z!#3]4!x\%!0V4&@!0Q&2+04Kfnp+04Jf0Q1oQ9uO!0^P$29lS={Q1R!#Id4zO3!sX&O4!+QECpQ9{!$e>+=f?Q9}O3S=|!#4h==x!#4N31!sF2!#4NH!+W&/S=}O3Q!+P4$2!#47,f0O4S=~!#4eK}!#4eE=y!#4G:!s82kO2i2{3fc!&6^${O2i2|2F!s4%|O2i2}2t!&Ka$}O2i2~2t!+lK$~O2i302t4pB0130O2i312t3!s4$1O2i322a7!s4$2O2i332a!sl$33O2i342a!sl$34O2i352a!sl%5O2i362a!sl%6O2i372a!tw$37O2i382a1!s4$8!u5&gO2i392t!sJ%9O2i3:2t!sJ%:O2i3;2t0!s4$;!#JZK^!#JZt?!#JZ+>!#JZ'>!#JZ'>!#JZ'>!#JZv@!#JZ~!#JZQ@!#JZ$B!ti&A!#JZ9A!#HA3A!#HA:A!#HA?A!#HA'A!#JZp?!#JZ$A!w&,!#JZ7@!u?4@!u?;@!u?@@!u?+@!#JZ~!#JZj@!#JZ+>0!#JZJr!#JZ5]Q!0{T%2!#@8i!#@w~2LfM!#@wXO!#@w&>1!#@w;P!#@w=>1!#@w-8!#@w3O!#KW-}!#@`4P!#@`&!#KI$!#@`-Q!#@V~Tfkp,1cfp!#@V1q!#@VCR!#<J/>!$QE;!&lr,S>3!#@V:!+lw->4!#@VVMfpp+04L!#@V/Q!#@Q8>4!#@Q$L!#@QGr!#@Q'!#@D?>2!#@D@!vA$!#@DF!+Nd0>5O3Q!#@,L>5!#@,E>3O3S>6!#@0Jp!#@%%p!#?{%p!#?u%p!#?o%p!#?i%p!#?c%p!#?]%p!#?W%p!#?Q%p!#?K%p!#?E%p!#??%p!#?91p!#?3%p!#?,%!#3k~!#3k7!#3}TN!#3}9B!#3}@P!#3}'7!#3};Q!#3}>7!#3}-9!#3}3P!#3},>!#M_5Q!#3}&7p+046!#3}~!#3}1lp,1cfq!#3}1r!#3}7>5!#3c:!&X\,S>8O3Q>3!#3BVNfq!#3I$!#3B5>6!sA&!#30Es!#30I5!#30A5!#30I!+vt0>9!#30P9!#30F8!#L7Lp!#3,~!#3,C!#J~Kb!#J~tC!#J~+B!#J~'B!#J~'B!#J~'B!#J~vD!#J~~!#J~QD!#J~$F!ti&E!#J~9E!#He3E!#He:E!#He?E!#He'E!#J~pC!#J~$E!w&,!#J~7D!u?4D!u?;D!u?@D!u?+D!#J~~!#J~jD!#J~,!%U`J>0!#J~5aQ!1Fb'1!#=v~!#=vaP!#=v9D!#=v@!&v|'>;!#=v;S!#=v>;!#=v-!&w434!&w4->9!#=v4!&w4&49p+048!#=v~!#=v1np,1cfs!#=v1t!#JuCU!#:q0<!#>8:!&w^->=!#Ju:!,0-->>!#>YVPfsp+04O!#JuG>!#Ju$O!#>kGu!#>kI<!#>kA<!#>kI!&{~0>?!#>kP?!#>kF=O3S>@!#>n~!#>nf!#3c~!#3c7!#3lKQ!#3l9EfA!#3l>!&u]'>!,~5;4T!#3l>!,}U-4!&um34!&um-!zM$!#3l1!&um&4:p+049!#3l~!#3l1op,1cft!#3l1u!#Jd8?!#3R:!'+X->BO3Q>=!#31VQft!#38$!#Jd6@!sA&!~wFv!~wJ?!~wB?!~wJ!&yX0>C!~wQC!~wGB!#Jd~!#Jdf!#J\Kf!#J\tG!#J\+F!#J\'F!#J\'F!#J\'F!#J\vH!#J\~!#J\QH!#J\$J!ti&I!#J\9I!#HC3I!#HC:I!#HC?I!#HC'I!#J\pG!#J\$I!w&,!#J\7H!u?4H!u?;H!u?@H!u?+H!#J\~!#J\jH!#J\,D!#J\J!%f16eQ!1iK'1!#=e~!#=eXS!#=e9GfC!#=e>!&tF'>E!#=e;V!#=e>E!#=e-!&tV34!&tV->C!#=e4!&tV&4<p+04;!#=e~!#=e1qp,1cfv!#=e1w!#JSC!&j_0>F!#>#:!,KF->G!#JS:!'5`->H!#>HVSfvp+04R!#JSG!-D_$4R!#>ZGx!#>ZIF!#>ZAF!#>ZIY!vx1I!#>ZPI!#>ZFGO3S>J!#>]~!#>]^!#3[~!#3[WT!#3[9HfDf@!#3[<!&tz'>K!#3[;W!#3[>K!#3[-!&u234!&u2-!z<$!#3[1!&tp&4=p+04<!#3[~!#3[1rp,1cfw!#3[1x!#JB8I!#3A:!,,,->LO3Q>G!~xWTfw!#3#$!#JB6J!sA&!~fFy!~fJI!~fBI!~fJ!'P&0>M!~fQM!~fGL!#JB~!#JB^!#J:Kj!#J:tK!#J:+J!#J:'J!#J:'J!#J:'J!#J:vL!#J:~!#J:QL!#J:$N!ti&M!#J:9M!#Gy3M!#Gy:M!#Gy?M!#Gy'M!#J:pK!#J:$M!w&,!#J:7L!u?4L!u?;L!u?@L!u?+L!#J:~!#J:j!-:P+S>N!#J:JD!#J:5iQ!23j'1!#=T~!#=TOV!#=T9JfFfB!#=T<!&s@'>O!#=T;Y!#=T>O!#=T-!&sP34!&sP->M!#=T4!&sP&4?p+04>!#=T~!#=T1!2WJ$y!#=T1z!#J1C!,|y0>P!#=n:!&tZ->Q!#J1:!+GT->R!#>7VVfyp+04U!#J1G!2:&$4U!#>IG{!#>IIP!#>IAP!#>II!'C%0>S!#>IPS!#>IFQO3S>T!#>L~!#>LV!#3J~!#3JNW!#3J9KfGfC!#3J<Y!#3J'U!#3J;ZO1O2f?!#3J8U!#3J-B!#3J3!'$H-!z'$!#3J1Z!#3J&@p+04?!#3J~!#3J1up,1cfz!#3J1{!#Ix8S!#30:!+-a->VO3Q>Q!~gWWfz!~n%!#Ix6T!sA&!~UF|!$^W1@Q9}!s6%!~_;S!~_BS!~_J!'Mc0>W!~_QW!~_GV!#J&~!#J&V!#IzKn!#IztO!#Iz+N!#Iz'N!#Iz'N!#Iz'N!#IzvP!#Iz~!#IzQ!-fo$4!-fo%4Q!#Iz9Q!#Ga3!-f`:4!-f`?4!-f`'4!-f`p4!-f`$4Q!w&,!#Iz7!-f`34!-f`:4!-f`?4!-f`'4P!#Iz~!#IzjP!#Iz,X!#IzJN!#Iz5mQ!2Uq'1!#=M~!#=MFY!#=M9MfIfE!#=M<[!#=M'Y!#=M;\O1O2fA!#=M8Y!#=M-D!#=M3[!#=M-W!#=M4\!#=M&Bp+04A!#=M~!#=M1wp,1cf|!#=M1}!#IqC!'Tz0>Z!#=g:!&}@->[!#Iq:!'TQ,S>\!#>0VYf|p+04X!#IqG!1Os$4X!#>BG~!#>B1B!#>BCZ!#>BAZ!#>BI!'A[0>]!#>BP]!#>BF[O3S>^!#>E~!#>EN!#3C~!#3CEZ!#3C9NfJfF!#3C<\!#3C'_!#3C;]O1O2fBf>!#3C6_!#3C-E!#3C3\!#3C-Z!#3C4]!#3C&Cp+04B!#3C~!#3C1xp,1cf}!#3C1~!#Ij8]!#3%:!'Gd->`O3Q>[!~`WZf}!~g%!#Ij6^!sA&!~NEp+01@!~Q2C!~QD]!~QB]!~QJ`!~Q1a!~QQa!~QG`!#Im~!#ImN!#IeKr!#IetS!#Ie+R!#Ie'R!#Ie'R!#Ie'R!#IevT!#Ie~!#IeQT!#Ie$V!ti&U!#Ie9U!#GL3U!#GL:U!#GL?U!#GL'U!#IepS!#Ie$U!w&,!#Ie7T!u?4T!u?;T!u?@T!u?+T!#Ie~!#IejT!#Ie,b!#IeJX!#Ie5qQ!2wc'1!#=?~!#=?=\!#=?9PfLfH!#=?<^!#=?'c!#=?;_O1O2fDf@!#=?6c!#=?-G!#=?3^!#=?-a!#=?4_!#=?&Ep+04D!#=?~!#=?1z!#;k%1@!#=B0p!2y8$!#IbA!'7:/S>d!#=_:_!#=_-e!#Ib:!'D9,S>f!#>$V\!u@$p+04[!#IeGf!#Ie$[!#>=JB!#>=1E!#>=Cd!#>=Ad!#>=Ib!w01g!#>=Pg!#>=FeO3S>h!#>@~!#>@F!#3>~!#3><]!#3>9QfMfI!#3><_!#3>'i!#3>;`O1O2fEfAf=!#3>4i!#3>-H!#3>3_!#3>-d!#3>4`!#3>&Fp+04E!#3>~!#3>1{!#3>&A!#3>4!'@@8>g!~|;!'A3->jO3Q>e!~[W]p!36<%4\!#I`7h!sA&!~IIC!~I2F!~IDg!~IBg!~IJ!'CU/S>k!~IQk!~IGj!#I`~!#I`F!#IXKv!#IXtW!#IX+V!#IX'V!#IX'V!#IX'V!#IXvX!#IX~!#IXQX!#IX$Z!ti&Y!#IX9Y!#G?3Y!#G?:Y!#G??Y!#G?'Y!#IXpW!#IX$Y!w&,!#IX7!+RL34!+RL:4!+RL?4!+RL'4X!#IX~!#IXjX!#IX,l!#IXJb!#IX5uQ!3AH'1!#=7~!#=74_!#=79SfOfK!#=7<a!#=7'm!#=7;bO1O2!$Zt$!#=74m!#=7-J!#=73a!#=7-!+O[4!t&%p+04Hp+04G!#=7~!#=71}!#=7&C!#=74D!#IOC!'S&/S>n!#=Q:!'S,,S>!%oa;!'Vz->p!#=rV_p!3M5%4^!#IOGp!#IO$^!#>+JE!#>+1H!#>+Cn!#>+A!&,%Je!w01q!#>+P!&,%F>oO3S>r!#>/~!#>/>!#3,~!#3,3`!#3,9TfP!3`8&!#3,6b!#3,'!%yw<cO1O2!$ZF$f<!#3,2!%z/-4K!#3,3b!#3,-n!#3,4c!#3,&Ip+04H!#3,~!#3,1~!#3,&D!#3,4E!#I>8q!~k;c!~E/tO3Q>o!~JW`!t]$!~T$!#I>7!#M0$!~8KF!~82I!~8Dq!~8Bq!~8Jf!~81u!~8Q!%{eF>t!#I>~!#I>>!#I6Kz!#I6t[!#I6+Z!#I6'Z!#I6'Z!#I6'Z!#I6v\!#I6~!#I6Q\!#I6$^!ti&]!#I69]!#Fu3]!#Fu:]!#Fu?]!#Fu']!#I6p[!#I6$]!w&,!#I67!+Op34!+Op:4!+Op?4!+Op'4\!#I6~!#I6j\!#I6,v!#I6Jl!#I65yQ!3bc'!#<~~!#<~+b!#<~9VfRfN!#<~<d!#<~'w!#<~;eO1O2!$Yp$f>!#<~2w!#<~-M!#<~3d!#<~-u!#<~4e!#<~&Kp+04J!#<~~!#<~0!#]Y$!#=%%F!#=%4!'cAC4!'f=/S>!&,7;!'f@->!&,7;!'gp->!&,7Wb!u@$p+04a!#I0G!&,5%a!#=vJH!#=v1K!#=vC!&,5A>!&,5Jh!w01{!#=vP{!#=vFyO3S>|!#=y~!#=y6!~w~!~w+c!~w:WfSfO!~w=e!~w+}!~w<f!~w$K!#U$'!~w0}!~w/N!~w4e!~w/x!~w5f!~w'L!~|$!~w~!~w6B!~w'G!~w5H!#Hz8{!~];!'n{,S>~O3Q>y!~<W!t]%!~F$!#Hz7|!sA&!~&II!~&2L!~&D{!~&B{!~&Ji!~&0?0!~&P?0!~&G~!#Hz~!#Hz6!#HrK~!#Hrt_!#Hr+^!#Hr'^!#Hr'^!#Hr'^!#Hrv`!#Hr~!#HrQ`!#Hr$b!ti&a!#Hr9a!#FY3a!#FY:a!#FY?a!#FY'a!#Hrp_!#Hr$a!w&,!#Hr7!+V,34!+V,:4!+V,?4!+V,'4`!#Hr~!#Hrj`!#Hr+?1!#HrJv!#Hr5}Q!4'b'!#<p~fe!#<p9YfUfQ!#<p<g!#<p&?2!#<p;hO1O2!$Xh$fAf=!#<p/?2!#<p-P!#<p3g!#<p,?0!#<p4h!#<p&Np+04M!#<p~!#<p4D!#<p&I!#<p4!'v]C4j!#9[03!#=2:!'wj-?4!#Hi:!3}s,S?5!#=SVep!47>%4d!#HiF?5!#Hi$d!#=eJK!#=e1N!#=eB?3!#=e@!vQ$!#=eF!'zg/S?6!#=eP6!#=eE?4O3S?7!#=h~!#=h-!~f~f!~f:ZfVfR!~f=!/8S&S?!0un;4i!~f$N!#TS,!~f-!0u6-4Q!~f4h!~f/3!~f5i!~f'O!~k$!~f~!~f6E!~f'J!~f5!+#q8?6!~L;!+&--?9O3Q?!&@OWf!t]$!~5$!~'7?7!sA&!}qIL!}q2O!}qD6!}qB6!}qJ!+'-/S?:!}qQ:!}qG9!#HX~!#HX-!#HPJp!$8~$!#HSrc!#HS+b!#HS'b!#HS'b!#HS'b!#HSvd!#HS~!#HSQd!#HS$f!ti&e!#HS9e!#F:3e!#F::e!#F:?e!#F:'e!#HSpc!#HS$e!w&,!#HS7!+dY34!+dY:4!+dY?4!+dY'4d!#HS~!#HSjd!#HS,;!#HSI?1!#HS4p+01B!3KL%A!#HY[!#<hBh!#<h9\fXfT!#<h<j!#<h'!1'5;4kO1O2!$W\$!$$?%!#<h,!1&U-4S!#<h3j!#<h-:!#<h4k!#<h&Qp+04P!#<h~!#<h4G!#<h&L!#<h4M!#HPCm!#9S0=!#=&:k!#=&->!#HP:!+>+,S??!#=KVh!u@$p+04g!#HPG!3i9$4g!#=]JN!#=]1Q!#=]C=!#=]A=!#=]In!w01@!#=]P@!#=]F>O3S?A!#=`~32!#HHV!~UCi!~U:]fY!4mV'!~U6k!~U+B!~U<l!~U$Q!#T%/!~U+B!~U/T!~U4k!~U/=!~U5l!~U'R!~Z$!~U~!~U6H!~U'M!~U5!+;#8?@!~;;!+;r-?CO3Q?!&=qWip!4bg%4h!#H?7A!sA&!}`IO!}`2R!}`D@!}`B@!}`J!+></S?D!}`QD!}`GC!#H?~0132!#H7NG!#H7tg!#H7+f!#H7'f!#H7'f!#H7'f!#H7vh!#H7~!#H7Qh!#H7$j!ti&i!#H79i!#Ev3i!#Ev:i!#Ev?i!#Ev'i!#H7pg!#H7$i!w&,!#H77!+r]34!+r]:4!+r]?4!+r]'4h!#H7~!#H7jh!#H7,E!#H7J;!#H78F!#H7%E!#H7R!#<WBk!#<W9_f[!5's'!#<W5m!#<W'!1=K;4!2Bp$SfO!$#N,!#<W'!1<k-4V!#<W3m!#<W-D!#<W4n!#<W&Tp+04S!#<W~!#<W4J!#<W&O!#<W4P!#H-B50!#9B0G!#<q:!3aJ,S?H!#H-:!4Vt-?I!#=:Vkp!4y$%4j!#H-G!1DC$4j!#=LJQ!#=L1T!#=LCG!#=LAG!#=LH51!w01J!#=LPJ!#=LFHO3S?K!#=Oz!~Dll!~D:`f\fX!~D=n!~D+L!~D<o!~D$T!#SN0!}p'L!~D/W!~D4!59$-!xd$!~D2o!~D'U!~I$!~D~!~D6K!~D'P!~D5Q!#Gu8J!~&;!+V[,S?MO3Q?!&;;Wl!t]$!}k$!#Gu7K!sA&!}OIR!}O2U!}ODJ!}OBJ!}OJ2!}O1N!}OQN!}OGM!#Guz!#GmNK!#Gmtk!#Gm+j!#Gm'j!#Gm'j!#Gm'j!#Gmvl!#Gm~!#GmQl!#Gm$n!ti&m!#Gm9m!#ET3m!#ET:m!#ET?m!#ET'm!#Gmpk!#Gm$m!w&,!#Gm7!,%[34!,%[:4!,%[?4!,%['4l!#Gm~!#Gmjl!#Gm,O!#GmJE!#Gm8J!#Gm%I!#GmI!#<FBn!#<F9bf^fZ!#<F;50!#<F'P!#<F:!3pf$!$Tr$!#~Z+!#;r&P!#<F-!+_l35!+_l-?N!#<F35!+_U&4Wp+04V!#<F~!#<F4M!#<F&R!#<F4S!#GdC!+j~/S?Q!#<`95!+k%-?R!#Gd95!+k%-?S!#=%Vn!u@$!}v$!#GdG!49N$4m!#=;JT!#=;1W!#=;CQ!#=;AQ!#=;I!+dN0?T!#=;PT!#=;FRO3S?U!#=>r!~3co!~3:cf_f[!~3=1!~3+V!~3<2!~3$W!#Rs0!}_'V!~3/Z!~34!+kM-!xS$!~322!~3'X!~8$f7!~3~!~34N!~3'S!~35T!#GS8T!}q;!+k7-?WO3Q?!&8]Wop!5KC%4n!#GS7U!sA&!}>IU!}>2X!}>DT!}>BT!}>J!+OT/S?X!}>QX!}>GW!#GSr!#GKNO!#GKto!#GK+n!#GK'n!#GK'n!#GK'n!#GKu50!#GK~!#GKP50f3!|a&^!#3J%!#GK651!#E22!41[$!#E2551!#E2>!s]%!sN'!#GKnof2!s|$!w&,!#GK6!wB%!u?00!u?;!,9/?!s]%!sN'!#GK~!#GKg5!+hm+S?Y!#GKJO!#GK8N!#GK%M!#GK@!#<5Bq!#<59efaf]!#<5<!+_''?Z!#<5;4O1O2!$SK$!#}]+!#;a&Z!#<5-!+_;35!+_;-?X!#<54!+^|&4Zp+04Yf9!#<5~!#<52P!#<5&U!#<54V!#GBC!,1%0?[!#<O:!,/3-?\!#GB:!+jW-?]!#<pU5!#<#$!z]$!#GBG]O3!sS&!#=&HW!#=&1Z!#=&C[!#=&A[!#=&I7!w01^!#=&P^!#=&F\O3S?_!#=,j!}zZr!}z:ffb!5y_,!}z44!}z+!+sq;55!}z$Z!#R@0!}N'`!}z/]!}z4!+jc-?!+LR4!t&%p+04[!~#$f:f6!}z~!}z2Q!}z'V!}z5W!#G18^!}`;!,/k-?aO3Q?!&5uV52!t]$!}I$!#G17_!sA&!},IX!},2[!},D^!},B^!},J!,490?b!},Qb!},Ga!#G1j!#G%NS!#G%s5!,2N+5!,2N'5!,2N'5!,2N'5!,2Nv5!,2N~!,2NQ5!,2N$5!,2N%5!,2N95!,2N35!,2N:5!,2N?5!,2N'5!,2Np5!,2N$55!w&,!#G%7!,2N35!,2N:5!,2N?5!,2N'5!,2N~!,2Nj5!,2N,?c!#G%JY!#G%8R!#G%%Q!#G%7!#;|Bt!#;|9hfdf`!#;|<6!#;|'d!#;|;7O1O2!$Qs$!#|`+!#;P&d!#;|-!+aP356!#;|-b!#;|4!+aP&4]p+04\f<f8!#;|~!#;|0S!#;|&X!#;|4Y!#FxC!,050?e!#<>:!,-?-?f!#Fx:!+lJ-?g!#<_V4!u@$p!}k$!#FxF!5sI$53!#<qJZ!#<q1]!#<qCe!#<qAe!#<qI!,3@0?h!#<qPh!#<qFfO3S?i!#<tb!}iQu!}i:ifefa!}i=7!}i+!/QT;58!}i$]!#Qe0!}='!/Qd-4`!}i4!+lg-!x1$!}i28!}i'^!}n$f=f9f5!}i~!}i0T!}i'Y!}i5Z!#Fg8h!}O;!,/B-?kO3Q?!&2zV55p!61H%54!#Fg7i!sA&!|tI[!|t2^!|tDh!|tBh!|tJ!,3h0?l!|tQl!|tGk!#Fgb!#F_NW!#F_t!,2^+56!#F_'6!#F_'6!#F_'6!#F_v!,2^~!,2^Q5!,2^$5!,2^%5!,2^95!,2^35!,2^:5!,2^?5!,2^'5!,2^p5!,2^$59!w&,!#F_7!,2^35!,2^:5!,2^?5!,2^'5!,2^~!,2^j5!,2^,?m!#F_Jc!#F_8V!#F_%U!#F_-!#;kBw!#;k9kfgfc!#;k<9!#;k'n!#;k;:O1O2!$PC$!#{c+!#;?&n!#;k-b!#;k3!+mL-?l!#;k4:!#;k&`p+04_!$PV$!#;k~!#;k-!,hZ&1[!#;k4\!#FVC!,1^0?o!#<,:!,/h-?p!#FV:!5d_-?q!#<NV7p!6Fu%56!#FVGq!#FV$6!#<`J]!#<`1`!#<`Co!#<`Ao!#<`I!,4i0?r!#<`Pr!#<`FpO3S?s!#<cZ!}XHx!}X:lfhfd!}X=:!}X+t!}X<;!}X$`!#Q20!}+'t!}X/c!}X4:!}X/o!}X5;!}X'a!}]$!$|:%4!}X~!}X-W!}X'\!}X5]!#FE8r!}>;!,1;,S?uO3Q?!&/pV58!t]$!}#$!#FE7!#A7$!|cK^!|c2a!|cDr!|cB!/ZrI5!,5a0?v!|cQv!|cGu!#FEZ!#F=N[!#F=t!,4Z+5!,4Z'5!,4Z'5!,4Z'5!,4Zv5!,4Z~!,4ZQ5!,4Z$5!,4Z%5!,4Z95!,4Z35!,4Z:5!,4Z?5!,4Z'5!,4Zp5!,4Z$5=!w&,!#F=7!,4Z35!,4Z:5!,4Z?5!,4Z'5!,4Z~!,4Zj5!,4Z,?w!#F=Jm!#F=8Z!#F=%Y!#F=$!#;Z?z!#;Z9nfjff!#;Z<<!#;Z'x!#;Z;=O1O2!$Nk$!#zf+!#;-&x!#;Z-e!#;Z3<!#;Z-!/aF4!t&%p!%l,%4b!%NZ%6!#;Z~!#;Z+!,fs&1^!#;Z4_!#F4C!,3Q0?y!#;t:!5z?-?z!#F4:!5}u-?{!#<=V:!u@$p+059!#F4G{!#F4$9!#<OJ`!#<O1c!#<OCy!#<OAy!#<OI!,6\0?|!#<OP|!#<OFzO3S?}!#<RR!}G?{!}G:ofkfg!}G==!}G+!3Ut;5>!}G$c!#PW0!|s'!3UL-4f!}G4=!}G/y!}G5>!}G'd!}L$!$z/&OOf3!}G~!}G&Z!}G'_!}G5`!#E{8|!},;>!|_-@0O3Q?!&+cV5;p!6nt%5:!#E{7}!sA&!|RIa!|R2d!|RD|!|RB|!|RJA!|R0@1!|RP@1!|RF@0!#E{R!#EsN_!#Est!,/s+5!,/s'5!,/s'5!,/s'5!,/sv5!,/s~!,/sQ5!,/s$5!,/s%5!,/s95!,/s35!,/s:5!,/s?5!,/s'5!,/sp5!,/s$5A!w&,!#Es7!,/s35!,/s:5!,/s?5!,/s'5!,/s~!,/sj5!,/s,@2!#EsJw!#Es8^!#Es%]!#Es$!#;I6}!#;I9qfmfi!#;I<?!#;I&@3!#;I;@O1O2!$M;$!#yi+!sH&@3!#;I-h!#;I3?!#;I,@1!#;I4@!#;I&fp+04e!%L,&OOf5!#;I~!#;I$!,h9&1a!#;I4b!#EjCB!#8404!#;c:!6=$-@5!#Ej:!4JO,S@6!#<+V=p!7'$%5<!#EjF@6!#Ej$<!#<>Jc!#<>1f!#<>B@4!#<>@!vQ$!#<>FC!w017!#<>P7!#<>F5O3S@8!#<AJ!}66~!}6:rfnfj!}6=@!}6+9!}6<A!}6$f!#O|0!|b'9!}6/i!}64@!}6/!0V[4!t&%p+04g!};$!$w|&OOf6Q=wf2!}6;2!}6g]!}6'b!}65c!}68@7!|t;!6D--@:O3Q@!&%SV5>p!72N%5=!|S7@8!sA&!|AId!|A2g!|AD7!|AB7!|AJD!|A1;!|AQ;!|AG:!#EYJ!#EQNc!#EQt!,&F+5!,&F'5!,&F'5!,&F'5!,&Fv5!,&F~!,&FQ5!,&F$5!,&F%5!,&F95!,&F35!,&F:5!,&F?5!,&F'5!,&Fp5!,&F$5E!w&,!#EQ7!,&F35!,&F:5!,&F?5!,&F'5!,&F~!,&Fj5!,&F,@<!#EQI@2!#EQ8b!#EQ%a!#EQ$!#;8+p+01A!#;;9tfpfl!#;;<!40d'@=!#;;;CO1O2!$Kf$!#xo+!#:g&=!#;;-!40<3!~#$!#;;';!#;;4!40B&4ip+04h!%I[&OOf8Q=wf4!#;;:4!#;;f_!#;;&d!#;;4e!#EKCE!#7~0>!#;U:C!#;U-?!#EK:B!sL/@!#;vV@p!7E;%5?!#EKG@!#EK$?!#<0Jf!#<01i!#<0C>!#<0A>!#<0I!40T/S@A!#<0PA!#<0F?O3S@B!#<3B!}$0B!}$:ufqfm!}$=!47='@C!}$<D!}$$i!#OO0!|T'C!}$/!46a35!4;J-!wH$!}$2D!}$'j!},$!$uw&OOf9Q=wf5Q2^f1!}$65!}$g`!}$'ef1!}$3f!#E=8A!|f;!6^t-@DO3Q@!%~@V5Ap!7Gj%5@f1!#E=5B!sA&!|3Ig!|32j!|3DA!|342!sF2!|3I!41>/S@E!,|zO@E!|3GD!#E=B!#E5Ng!#E5t!+|w+5!+|w'5!+|w'5!+|w'5!+|wv5!+|w~!+|wQ5!+|w$5!+|w%5!+|w95!+|w35!+|w:5!+|w?5!+|w'5!+|wp5!+|w$5I!w&,!#E57!+|w35!+|w:5!+|w?5!+|w'5!+|w~!+|wj5!+|w+!#E2J<!#E28f!#E2%e!#E2$!#;&&D!#;&9wfsfo!#;&<!4?6'@!%qw;!}:$2!$J<$!#wx+!#:V&!%qw/!4>V35!4H=-@E!#;&4!4>^&4lp+04k!%G4&OOf;Q=wf7Q2^f3!#;&/5lQ!4N1&!uc4xftf!-9r<5!4;{'@G!uc<G!uc$l!#Gk0!u7'G!uc/!4;C35!4BW95!4<_1!uz3!4;b&4m!v#$!$l}&OOf<Q=wf8Q2^f4!uz,S@HQ2L!-5,&p+01d!-50,5D!-pO'!3lo,1e!-53/=ip+01i!0J`$2Jf;!#>pff!#>p&kf7!#>p2l!#HrCL!#;[0!+r|:5J!#?2-J!#Hr:!4w<,S@K!#?SVGp!7T/%5Ff7!#HrEKO3S@L!sV&!#?hHm!#?h1p!#?hC!+sj48!sF2!#?hH!47i/S@M!-0<'9!#?Q,f0!1c8'!#?|D!+s~F@J!#?|@S@N!#@#Pm!#@#tM!#@#+L!#@#'L!#@#'L!#@#'L!#@#vN!#@#~!#@#QN!#@#$!v+'O!#@#9O!#=f3O!#=f:O!#=f?O!#=f'O!#@#pM!#@#$O!w&,!#@#7N!u?4N!u?;N!u?@N!u?+N!#@#~!#@#j!3nf+S@!%jvJ!t\}J!t\+!#A48!7[2&kO:S@P!-RE$i3<3HAepB113<i3=4Haft!s4$=i3>3ms!u/$3>!#;y-c!#;y-CQ<bQ@H!#;z2d!-J/4!#?^9yfufq!#?^<!4P>'@Q!#?^;HO1O2fm!#VI0!#?^&Q!#?^,5!4O^35!4U?95I!#?^@H!#?^&np+04m!$zr&OOf=Q=wf9Q2^f5!#BZ,!w?$h!#>s':!#>sf!#<^&1jf6!#>s2k!#>sC!4Nv/S@RO4Q@K!#>R:!5F1,S@!%lSV5Fp!7le%5Ef6!#>RE!%lS$5Ef6!#>OHl!#>O1o!#>OCR!#>O37!sF2!#>O<@I!#>5'8!#>5Z!,>u6@L!#VyB!#EJ'@NQ@Pf0Q2Jf=!ydgi!yd'nf:!yd3!-NnC5!47m0@!%hg;!-NH-@U!z,;!72A,S@V!z,WJp!7i_%5If:!z,F!84y$5If:!z,H20!z,2s!z,D!%iB4;!sF2!#EVH!-Rx0@W!zG+<!zG[!+oRF@UO3S@X!z\?!zAej!zA'of;!zA22!-b&8@W!z#;!-Uo-@YO3Q@U!y^WKp!7ob%5Jf;!#df5X!sA&!yLI1!yL2t!yLDW!yL4<!sF2!yLI!-U:0@Z!yL+=!yL[Z!yLGY!#K|>!#KuM21!#Kut!4=8+5!4=8'5!4=8'5!4=8'5!4=8v5!4=8~!4=8Q5!4=8$5!4=8%5!4=895!4=835!4=8:5!4=8?5!4=8'5!4=8p5!4=8$5S!w&,!#Ku7!4=835!4=8:5!4=8?5!4=8'5R!#Ku~!#Kuj!4=8+S@[!#dyJ!%oH8!7uS'oO:f0!#8Fal!#6l%21f=!#8F22!#?aC!-My/!#8]:!-Mv-@!%kv;!-Mv,!#8{VNp!7xK%5Mf>!#?[E!+pT$5Mf>!#95H4!#951w!#95B!vE/!-MF0@!+eF4?!#9O/!+eFI5!-B;0@^!#9O'@!#9OZ!%lIF!x+8!7K0-3S@!%lg=!x&6Op+02!wU$Nf?!#>#5_!sA&!wpI5!wp2x!#>#C!%f^4@!sF2!wVIU!wV1`!wV+A!wV[`!wV[!-3],!#>E<!#>CN!1opt5U!#>C+T!#>C'T!#>C'T!#>C'T!#>CvV!#>C~!#>CQV!#>C$!1mW%5W!#>C9!1mW35!1mW:5!1mW?5!1mW'5W!#>CpU!#>C$!w&-!#>C7V!u?4V!u?;V!u?@V!u?+V!#>C~!#>CjV!#>C,a!#>CJ[!#>C8!8'w%23O!8HI2+05Q!}i$p+05PfA!#;TD!#3I7!7Z8-!z]$QfB!#7$H8!#7$1{!#;rN!-2J0@!/mI4C!#7B/!/mII5X!s}1c!#7B'D!#7BZ!/m]Z5U!#;r0d!#7E<!#;H'dp+05RfC!wFI9!wF2|!#;HC!/h%4D!sF2!w+I!,ws0@e!w++E!w+[e!w+[V!#;HD!#;FN9!#;FtY!#;F+X!#;F'X!#;F'X!#;F'X!#;FvZ!#;F~!#;FQZ!#;F$!1]3%5[!#;F9!1]335!1]3:5!1]3?5!1]3'5[!#;FpY!#;F$[!w&,!#;F7Z!u?4Z!u?;Z!u?@Z!u?+Z!#;F~!#;FjZ!#;F,f!#;FJa!#;F8!87y%!7j;%!#:vMW!#:v2TfE!#6VH<!#6V0p!,6'$!#:yL!,gX0@!+kS4G!#6s/!+kSI5!,d]0@h!#6s'H!#6sZh!#6sZY!#6sE!w/F=!w/5A!#:bCh!vm4H!sF2!vmI!,\k0@i!vm+I!vm[i!vm[Z!vmC!#:`N!1WOt5]!#:`+\!#:`'\!#:`'\!#:`'\!#:`v^!#:`~!#:`Q^!#:`$!1U6%5_!#:`9!1U635!1U6:5!1U6?5!1U6'5_!#:`p]!#:`$_!w&,!#:`7^!u?4^!u?;^!u?@^!u?+^!#:`~!#:`j^!#:`,!/zcJ@f!#:`8!8Cl%!7|}$!}a&!#5d6?!#5d4C!#9mN!,WT0@k!#5~3J!#5~/k!#5~I!,TO0@l!#5~'K!#5~ZlO2S@m!#6%X\!#6%<!vs8@!xE+f1!15>-!v}$!,]Z0f1O!sI,!4y2-!&nQ$!s<%@m!vs2K!uQ2!vsI`!vs1n!vs+L!su'2!vsM2O1Q@!/z5'1sQ!4wy+2!uI$!w$P]!w$;!#9{N!1WKt5a!#9{+`!#9{'`!#9{'`!#9{'`!#9{vb!#9{~!#9{Qb!#9{$!1U2%5c!#9{9!1U235!1U2:5!1U2?5!1U2'5c!#9{pa!#9{$c!w&,!#9{7b!u?4b!u?;b!u?@b!u?+b!#9{~!#9{jb!$_:Sj!#9x8!8Ou%!87#%!#5z3B!#5z+3O2!5Kj%!sH+!sC,4O2!s>/!0y_<5`O2Q3m!#3f8!+|p-@!1{@0!0h\C5!+~K0@pO!#z&9!+~K-@qO3Q@!1{{7!#|C`2?!#|C&Df!0{o01!u?D!+|Z0@!%wQ;!+tw-@sO3Q@!&%HG!#;&+!,+W0!5jg$O3S@t!#;,37!#;,,!#9S+7O1Q@rO2S@u!#;@1Q!sI2!#;@H!+t90@v!#;@'R!su'8!#;@L8O1Q@v!#;@78!#;@?@s!#:z-S@w!#:}Lf3!#:zt!'ft+5!'ft'5!'ft'5!'ft'5!'ftv5!'ft~!'ftQ5!'ft$5!'ft%5!'ft95!'ft35!'ft:5!'ft?5!'ft'5!'ftp5!'ft$5i!w&,!#:z7!'ft35!'ft:5!'ft3S@x!uB0!'fw'5!'fw~!'fwj5h!#:}R!tY}d!$Z5@2!'g~%2E!0,Q&i3?5Henv2pB113?i3@4Hlk1!s4$@!u#$]!#;f>_O2!s5-2=O!16J85!,P]-@y!#9K54!#6Z/!,YP/O4Q@yO3!#;'c!2BL&2CfO!tP65!tP0!1l-2@oO3!#:<>I!#:<06!#N@96!#:976O1Q@p!#RE3P!sF2!$Uy=r!#9t'!#:k-!#9t@@u!#9d57!#9d@q!#M`2`Q@tQ@!9e`@!#9\s!1jp+5!1jp'5!1jp'5!1jp'5!1jpv5!1jp~!1jpQ5gf;p!#7C11Q!#6LA!#8hkff:!s|$!v6,!#8h7!1i|35!1i|:5!1i|?5!1i|'5!1i|h!#6ZMf:O2!5tw%!#7b{g!#9=Q!#7v1!#M#%=p+01L!#4<09!#4<%5lQ1=!sA1:!#F<$zQ1=!$jq,2D!$jqJp+01Zp!'$=%1!+X&<5!+cj'@{!$jz-S@|!$j}/h!t^%}f!'Z^$p!,$w%1Bf}!$l+/@{O2S@~!$k4+!+c|3!y;$2SA0!$k75!+tI/O2SA1!$k:2!tV%A2p!$H9%5M!$lb&OOf]Q=wfYQ2^fU!$k=12HO5!$n},2E!$n}-eQ<b!vd=[p!9oV&S!vd=!+[h'A!%nP<!+[h$1p!9s+&Gp+01Cf~fzfvf!6]V&A!%nY-5!+[q35!+[q-!vX/!+eF0A!%dc5!+\3&5O!vZ$!&7^$fbOOf^Q=wfZQ2^fV!vU-1O6!#;m3=!t+%5!#;p3=!#gQ1!+bs0A6O2SA7!#<51W!sc/A!+Y&I5!+Y&0A8!#<O'X!su'>!#OEL>O1QA8!#OE7>O!#c_Si!#c_6SA9!#OaA!#<usl!#<u+k!#<u'k!#<u'k!#<u'k!#<uvm!#<u~!#<uQmfAp+05o!ti&n!#OS9n!#;P3n!#;P:n!#;P?n!#;P'n!#=iplf@!s|$!w&,!#=i7!'ps35!'ps:5!'ps?5!'ps'5m!#=i~!#=i7@!#=i~!#=i$m!#=iU!8}@%2KO:SA:!3a2+3=!%%o&A2w!0<p$A!#=I-C!#=INYp!:&6&!+z5<5f!#9c'!/dY;!#<S$Q@zp!:,e&Ep+01Af|!%C&/A!/dc-5O!#9d3f!#9d9h!#=>0!#9a2g!#9a&Mp+05L!%CT&OOf\Q=wfXQ2^fT!#=82G!#=80D!#=8-d!#=8?!#@v-@|Q@}!u>0f!&^T&!#@D7!#@90A0Q!#?Y$!#?GO!#;p6!&K]$!#;m2<O1QA!&#G4V!sF2!#;P<A6!#;6'!#<,-!#;6@A7!#:~5=!#:~Th!#w_8Q2`QA5QA9QA:f0!u}1?!u}8@!#>l1!+Y70A!/fE4Z!s`/A!/fEI5!+OT0A=!vY+[!su'A!#>iLAO1QA=O2SA>!vl6A!vlUl!vl7!vI&A>!uw2[!tU2!uwH6!+@10A?!uw+!:\='B!uwMBO1QA?!#Ab7B!utUm!ut5!#A[~!#A[360!#A[+o!#A['o!#A['o!#A['o!#A[u61!#A[~!#A[P61fEp+063!ti&2!#A[862!#?B2!s8$!#?B662!#?B>!s]%!sN'!#A[m60fD!s|$!w&,!#A[6!wB%!u?01!u?;!'k'?!s]%!sN'!#A[~!#A[5D!#A[~tr!uK%!#A[T!9<V&OO!#8Y&!#3F'C!#8C061!#?&1!#5G0^!s]'D!s]22!s]0!#5^H!+-'0A@!#5^'_!t4'E!#5^LEO1QA@!#5^7E!#5^S60!#5^6!u{'_!tB2!udI!++_0AA!ud+`!su'F!udMFO1QAA!ud8F!udU1!ud3!#8B~!#8B44!#8B'63!#8B&!s0%R!s0+S!s0&!#8Bt5!#8B~!#8BQ5fIp+067!ti&6!#8B96!#6%36!#6%:6!#6%?6!#6%'6!#8Bp4fH!s|$!w&,!#8B7!'\D36!'\D:6!'\D?6!'\D'65!#8B~!#8B7H!#8B~!#8B$5!#8BUT!#8B%SO:f0!#4h%a!#3'&G!#7e15!#7eU7!#5#0B!#5#'c!t4'I!#5#LIO1QAB!#5#7I!#5#T4!#5#4!uGF!'j^0AC!uG+!4p@&fJ!uGMJO1QAC!uG8J!uGU5!uG1!#7F~!#7F48!#7F+7!#7F'7!#7F'7!#7F'7!#7Fv9!#7F~!#7FQ9fMp+06;!ti&:!#7F9:!#5,3:!#5,::!#5,?:!#5,':!#7Fp8fL!s|$!w&,!#7F7!'M'36!'M':6!'M'?6!'M''69!#7F~!#7F7L!#7F~!#7F$9!#7FUX!#7F%W!#Hb$!#4KB!'b8/!#4H'f!#3Z&L!#4H3!sxD;!sx8g!sx'M!sx1!#5@<N!#9B1!'Hd/!#5W7N!#5WT9!#5W~!#5WB<!#5W+;!#5W';!#5W';!#5W';!#5Wv=!#5W~!#5WQ=f!ur$?!ti&>!#5W9>!#3>3>!#3>:>!#3>?>!#3>'>!#5Wp<fP!s|$!w&,!#5W7!'<E36!'<E:6!'<E?6!'<E'6=!#5W~!#5W7P!#5W~!#5W$=!#5WU\!#5W%[!2b--!#4]<=!#4]7i!#3Z&O!#4]&!sg,!6^D'1O2!#4R1>!ss8j!ss'PO1f1O4!#5J<R!sv2!'3p0AD!#5M7R!#5MT=!#5M~!#5MB@!#5M+?!#5M'?!#5M'?!#5M'?!#5MvA!#5M~!#5MQAfUp+06C!ti&B!#5M9B!#343B!#34:B!#34?B!#34'B!#5Mp@fT!s|$!w&,!#5M7!''w36!''w:6!''w?6!''w'6A!#5M~!#5M7T!#5M~!#5M$A!#5MU`!#5M%_!3&F3!#4^'3O2O1QAD!#4G'm!#3I&SO1f4!#4G>U!#4G1!&zM0AE!#4G7U!#4GT@!#4G2!:]#/^!#~W>!:X|$!&-5%!$&+:6!7v7'A!&Gh;6!&e2,!uA0p!;#S&`p!'[p%1Xp+01Tp!,'g%!$C8&QA!&H6-5!7v%3!zt$!tB'A!&H646!7or&5hp+05gp+01Hp!-ZZ%1@f{OOfwQ=wfsQ2^fo!$$'-SAG!vU&6Q1RQAGO2!5oi$QAGp,!5qQ&!#ea~!#ea6D!#8A+C!#8A'C!#8A'C!#8A'C!#8AvE!#8A~!#8AQEfYp+06G!ti&F!#8A9F!#6$3F!#6$:F!#6$?F!#6$'F!#8ApDfX!s|$!w&,!#8A7!&vg36!&vg:6!&vg?6!&vg'6E!#8A~!#8A7X!#8A~!#8A$E!#8AU!;-:%2cO:fI!#5~-`!#5~?6p!%n2%1n!#5~<!&jl'AH!#5~;D!#5~4!0Ed&!;02$bp!'UY%!$6s-p!,]/$!#5R$H!#5~-!&k:36!8#^/!#9u,!&s%/!#6=4!&kQ&5jp+05ip!$7t2OOfyQ=wfuQ2^fq!$7B/!#6:,!vb?7p!%lj%1!&ZL<6!7{#'AI!vb<E!vb5X!vb'gp!;<-&_p!$Pi0p+01!&Zr&AI!vb/!7zm3!wl/!vb0F!vbA!7{4&5k!vg'!$Q>0OOfzQ=wfvQ2^fr!#9y0J!#9k+J!#9k0!vzG8!#=c+!vz=!&^H'A!0N5;6F!vz5!06n&!;0g$!#=c<!vz'!0N[-5!&^n36!8$,96G!vzA!&_,&5l!w#'1Lp!#=z0OOf{Q=wfwQ2^fs!v}1L!v},L!v},!#=h~!#=h4H!#=h+G!#=h'G!#=h'G!#=h'G!#=hvI!#=h~!#=hQIf]p+06K!ti&J!#=h9J!#;O3J!#;O:J!#;O?J!#;O'J!#=hp!5LS$6J!w&,!#=h7!&oB36!&oB:6!&oB?6!&oB'6I!#=h~!#=h7\!#=h~!#=h$I!#=hU!;9O%2gO:!;/B&!#6%?:!#=f+!#6%<!&R-'AM!#6%;H!#6%4[!#6%&jp!#=f?!#6%&M!#6%,6!&RT36!&RT96!&RT@6!&RT&5np+05mp+01Np!#=f0OOf}Q=wfyQ2^fu!#=d/!#5~&!vb?;!#=f+!vb=H!vb+N!vb<I!vb5!/~b&!;=r$!#=f<!vb'N!vb/1!vb4H!vb:J!vbAI!vb'o!vg'!;[2$!#=f,OOf~Q=wfzQ2^fv!vb/!#9W,!6{y$47Q!6AM&fx!sD$f!6AJ'f0Q!uM$3S!:Jr&fw!sg%1[!sg&=Q=w!$ne1h!$XBM!:n/$!{^%!wu=K!wu+!0O=;6L!wu5!/`{&!;9f$!{^=!wu'!0Oc-64!wu4K!wu:!&l>0A!0CY4!tj%p+06!s'$1p!#G^'p!{a+O!x1$Bf0f}Q2^fy!$Xo2lO5i3B1bpB013BfSQ8zg04n^Q8y!5M+92!7&j$AQ!3<H66I!sC%R!3<K+SASO2Q!5MP$AQO1SATQ1S!s4$RO1SAU!u[/VO2SAW!5Mh8AQQAT!5Mh%ATO2QASQAV!5OnJARQA!9jC&A!xZ$!to%!#:&'4^OB!5NZ$OO4SAXQAW!ux:6J!u[%YQ!5R`B6K!%/1,AZO2SA[O2SA\!v0,YO1SA]Q!5Rk'A[O1SA^O2SA_O2SA`!v':YQA]!uE']O2QA\QA_!5RsSA[QA^!sm'^!5Rs$p+044O4SAaQA`!uy;K!uy%b!5Rv-AbO1SAc!5Rv$Ad!u/:bQA!:It&AcO!5Rv15RO4SAeQAd!5Ry<?fEO2SAfO1SA!6#_${!tL$f!yY%h!5Rf]6!0yr-AiO2SAjO1SAk!t5-j!t5%lQ4r!9bu$Am!sD&6sO2SAn!5w\<6W!vT%oO1SAp!sz-!974$Aq!5SbM7JQ7MQ7NQ!9Lu16!5wk:6!5wk=6!5wk97PQ7L!6s=$Q;;!7=WF!7EkY!5e+':kO2SAr!5pA&As!saAArQ6AQ!9Eo,!7>K;2!46|${!t0&tQ1|Q:k!9DX%!7>f/!6j<-!5Kp$!6j<S!s+$qi3!:=Z$8pB213!5L#$!9YWk!s2%!uM,8yO2Q1|Q8y!uJ&eQ!#4r$!}}%!|b;AgQ!|@CAkQAlQAmQ!{A+ApQ!zj85@Q:kQ4lO2QAtQ5!9aA'y!s='SAuO2SAv!y{0!6$%F6a!{<;a!{<>c!{<8g02j<SAw!tz+!7>}'4lQ1{O3SAxO!9t<&:kQ1S!5u/$g02k:SA!uC-zO2QAuO!9t>$!t$%kWSA{!sH%Q4QQ5Ig02l>O2SA|Q55!;:#%AvQ1|QAu!:M+%g02ldSA}g02m@SA~!t/+B0eQB0QAw!uJ-!6}z&Q:iQ6|O1SB!ty&!sJ-fO1!u+&1pQAy!s@3!v0$!vH1!s>'SB2!uE,QA{!sI4QA|!$kS$!sU$eSB!#q5%!wD%B!t#$|QB2!t4'A}QA~!sl-g!t7+4eQB4!uR$3!:R-'B5Q!uE,!s=%!u=/!sO+O2Q4>!tw,SB6!tz$!sF&QB3O3SB7Q2`Q5GQ1|Q4>!s]&SB8!ta'!tD-9eSB:QB9!t\$!:TR&B;!y/,1w!y/%B<O1SB=!tp'1P!tn'w!tn$!sa+>O2Q1z!to/?!to$!sG$!va-!sS$@eSBAO3SBB!u#$C!sC$z!8qz%SBC!u#'!t++DeSBEQBDQAw!9k>'BF!vX+!s:$!vU,!sI'O2Q70!ta/GQA{!sC%!vO&HQ2`Q7;Q1|Q70!vO+I!tN%!t8,JeSBKQBJf0Q5;Q5:fD!6Kn$i3D1apB013DQ5:Q8<pB113DSBLfEQ5JO1Q89f3!sZ&J!sZ%!sU%SB!9aC$>!sX'NfK!7,{$BO!5g\$!62aCg0507SB!62]%g050cSB!5q0$51LSB!5q}$!<8\'BSQ8PO3SB!9_g$QB!63>0:]O2SBU!s4'\O2SBVO3SBWQ5}Q7UQ67O!$pi$!63IV6;!62=,;tf8!5i9&8!sW:8UO4SBX!63D:!63#1!s64!s<03Q8Y!5jL0!63FI!5fG9!9xRU8c!9xR2BY!5fSH8ZQ!:,B'!64b$8c!6GR,CO!$5f$!7/'+BO1SBZO2SB[!6sz,!5hlY;{!5kaC6AQ7!9#{'!5kED!vrm7a!vr2!voIAr!vo37a!v],BZ!vo'\!v\N!s=:As!5nL_!#DS$7!6Ny37=O8!tbE!68QD!67RaB[!wF0SB\!t?D!67t]!9/xM\!y-18!s$3!68/pi3E4__p!#7~$E!#7_AB<Q!:'R'B]!#:[$!%Zz$6hQ1wf8!6O[$!#?u'2`f9!7gp$!:gt%Ax!sg+!#C54f9!6~:$!#@\+!#Ei+!6PZ2Q;G!#=%$!9/d$!tW$:Q!<U$%!9/z%!69L$A!sF+9!sF$!sl/!s+P!69\UpB113E!6Q~$AvQB>QAz!#B9+78O1Q1z!69n%6n!#@p%Auf<fDfEfK!3GB$+06Fp+06Ip+06K!5qk%!#K>$!#Lm$!#L1$Qi3F2zhpB213!#KJ$!#L[$>!s8%!w5&Au!u{$ei3G3H13!sB$Gi3H3H12!s3$Hi3I3H11!s3$Ii3J3H10!s3$Ji3K2H!tA$3Ki3L2H!#M=$Li3M2H7!s2$Mi3N2H6!s2$Ni3O2H!z[$3Oi3P2H!zm$3Pi3Q2H!tI%Qi3R2H!tH%!u=%x!s+$!5rT%!s+$!#O2W!#N{y!#C5%yQ8y!#KP$!vk$!;9E$!#c~+g!#c~N=p+029p!;f`$!#c~:J!#c~&B^!#c~;K!#c~4^!#c~&mp+01ip!<4'&ap!<@+&!%>h$!sn&B^!#c~-3!#c~3!8eN96!'UK/!#c{4K!#c{&!sS$0p!<D/&Mp!%?<'!#c{$AQ8zf|Q2^fx!#c|2kO5g051mp,!%gH?!&am&!<eE'!%gY<,1!7>TE!<UG&!}+%QA!,;O6_QAPO4QAZO3SB_!vF$p!8fp%!}j$2mp+06HfyQ9up+05hfYfg!#Ff$3HQ35f0O2QA}!yD%pB012sf7f3f1p!924&Xp+02TfZOW!<Cg~!<Cg0!u@$!8i,$mfyODfZ!%kfa!'=k&2n!19C7`!yh0!8J40!&#Z86!;HL-!%l+5!td'!tD%o!1-=7a!tD0O!tDG!;H<-3SB`!tG17!$Ue&=!ve%!{n$g02;CSBaO2O3SBbQ!;jJBkO!;jJ+B!;qT%!;^tCjO2SB!;mlLjO2O3!#gO+B!;mf2B`O2!s$/!$,\~!$,\4P!$,\+O!$,\'O!$,\'O!$,\'O!$,\vQ!$,\~!$,\QQfep+06!'3N%6R!$,\9!'3N36!'3N:6!'3N?6!'3N'6R!$,\pPfd!s|$!w&,!$,\7!1,a36!1,a:6!1,a?6!1,a'6Q!$,\~!$,\7d!$,\~!$,\$Q!$,\T3!'6#%2oO!<KZ231!0~e7c!#5u/!8IWF6O!#7;<7Q2`Q!#5U:4VO!;tR;fd!tV0!'6dF6P!#7M0d!#6D>4E!#65Km!#65&!;HV1Bd!#6,2!ua=5v!ua>e!ua0S!uaG!'3s0B!;|&?4V!uaLn!ua+!;&,0Be!#8f~!#8f@T!#8f+S!#8f'S!#8f'S!#8f'S!#8fvU!#8f~!#8fQUfip+06!ti'V!#8f9!',q36!',q:6!',q?6!',q'6V!#8fpTfh!s|$!w&,!#8f7!0tb36!0tb:6!0tb?6!0tb'6U!#8f~!#8f7h!#8f~!#8f$U!#8fU!'0J%33O:f0!#4e;6Y!#4e=h!#4e/V!#4eF!'0_/SBf!#4e>6!<PsK31!#4e&!:wE1Bf!#7F2!uY6q!uY>i!uY0W!uY2AiO3SBg!u;@Y!u;L2!u;+!:ls0Bg!#6x~!#6x>X!#6x+W!#6x'W!#6x'W!#6x'W!#6xvY!#6x~!#6xQYfmp+06!'%K%6Z!#6x9!'%K36!'%K:6!'%K?6!'%K'6Z!#6xpXfl!s|$!w&,!#6x7!0b&36!0b&:6!0b&?6!0b&'6Y!#6x~!#6x7l!#6x~!#6x$Y!#6xU!''|%3!;o9%!#Uk=35O2SBh!#4N=k!#4N/Y!#7%FW!$vT5!#4i7Bh!#4iK5!#VW1hO!<&PAfl!u/0Z!u/GX!u/0!#5i+!v`57m!vQ,x!&]J:o!tP0!'%h0Bi!tS;!5yB/SBjO3!:Q,1!#e]&pO!${k0!&tp0BkO4Q5{O3SBl!#n'$f!tz&!;xt7fm!sr0!'0S0Bm!t{;!'-I/SBnO3!t2?n!t20\!wYG!''c/SBoO3SBpQ48!t2&9w!8sT$!7{p$5;Q6}!&Q:$v!#32$2!~h%0i3S1epB013SSBqQA}QBjf0O6Q6}g054\SBrQBl!8LP$!#m?$012Kf0O!9:y$KQ1L!t:$!wO7Q!<|n-1O3O1Q!<|i-!;Wv$Bs!:NY$!ya65!ya'f1!v],JQ1Lf3f2O3SB!2d\6u!vi0!5=OF6a!}M2!t8/4f!v}$!2Y$6v!t80!&gi0Bv!t;;!5;=/SBwO3g055;SB!tC$!s%%!x$$Q9wf0f5f0!w~212T12v!wy'!&Tl%f5f4O3SB!#fi6w!tv0!&gH0B!0;E:6!&gH-B|O3SB}!y-$!~4%4QB|O3Q!u'%!xq&!u'$1Lf0f7f1!u'@!1Kl%f6f5O3SC!&kf6x!u'0!&f\0C1O4SC!&X&86!0H^-C3O3SC4!;{]$x!t@$QC2!xP%1Lf7!t@0y!t@0!0JC0C5O4SC6O3!%1C%Lf8!sb0z!sb0!&06/SC7O4SC8!&Ig%!u\1{!s^0!0<Q0C9O4SC:!sY$!w:$9!ug9!0&&-C;O3SC<!|R&Bs!#:o-FO2SC=!|x8!sL-HO2SC>!}/'SC?f;!#6f:p+01!&+B16!/b]0C@O4QC>O3SCApB112J!s+$K!#}z&012T!uS&8!uS9!0+1-CB!wF$C<Q5l!}W+!sW3!/yb-CC!#4IG!wX0~!uE0!&EM0CDO4SCE!#4w2Q!s9$4!vd/GO2SCF!w288!#n&'SCG!#5/$!v{;A!v{2n!#4{18!;<V&!vu+012v!ugR}!t10!5$n1SCH!ud5H!ud$!ya-C?!wR9!/gd-CIO3f!3Qn$R!tv$xf:!8_{&!s8&Jf9!8`5'!#9^/2!s00!sd&0f2!8IC%12x!sf%!sZ%!u|%!s+$s!8e,'4n2002!#4?$0102014112s!s7&00!y?$!zG$0QBo!#?@;oO1QBiO4Q50!$-X+!w;$BnO1f0Q4QQ9wQBoO2!t}'!sp:mO1QBm!yL16O2!yI8!t;%!#B2ApQB!6cA:6!'4L/SCJ!z3>6]O1Q22!tg1:O2O3SC!}n&f2QBp!#@\+Bj!:&p$!s4&qQA}QCJ!#?&%QBrQCK!#>}IBsQ6x!#>I8v!#>I5BtQBw!s4,uQB}!#:1'9wQByQBzQC4!#:T/C3!#:T-B~Q!#9s'C6!vZ9!0[L-CLO3!#9C06!#9C,C8!#8n/C:!#8A7|!|~0!&To0CMO4!sV$!#8>%CCO3SCN!yY:~O1QCDO4QCFO3SCO!}D'G!#7Y?6l!xO'82O3i3T4Hl2'pB113Ti3U3HqL!s3$U!#7K7C;!#7&$N!#7&%CI!s+$A!#5?6K!#5?+P!#5??6m!ta+!sZ$113T!tR'!|k$!uR-!wk9!/t|,!#4D+P!|<=p+06!/TP-CQ!tm?o!tm':<O3SCR!{m&0Q!#IH<!w/$!t//S!#Iw?!u{$!sU/T!|b6Q!|b/R!|b'!#6M'!|b'xQ!|b2;j!|b8<o!|b9!tk77!%v0/!}$,!sR8!%t;/!}F3!sX8!-OY-CU!}g01P!}g;!sj2!-Pk$SCV!sY$!}\1V!#Cy8p+07!-Fy$SCW!#Cb:p+07!%h+$!~,7p+07!-2]&!#C-,!u?$X!wI-q!wI8=!#LP'SCY!}l@7>!zB'!sZ%1!xf$112x!#B&8P!}]%X!#Aa&PQ!#A@Rp+07!%\M$SCZ!#>C4Z!#A%2Z!#:[9=9!y}1!uW;?!uW+9!uW3!#@dTp+07!,o`$SC[!u35!$Qa$!w[-CY!yL&pB013P!s+$Q!#@/,!s8%R!#@/+!}+12!s00!sd&!#@/,3Qp!#A/,i3V2l!&V1$Vi3W2x!s2%W!#@;80!#@;@CT!#4h>n!#=c5K!$I$+!vy&CS!#@J,CT!#@J'!u@%T!s+$U!v+,!#BM&!#C5=J!s0,!s@'f9!#C5'K!s~%i3X2_H!s2$!$LK$!#C;_j!u~?\!u~'5{!#C>2o!#C>-j!#C>Bp!#gG%!ss$7m!#Tk$XSC\!v}%!;0e&8p!/h7$!#Dd-fGf1!;0i-!sC,!#p,$!%ZF/!#E?%2SC]!8G_18O!;%8+4Q1sQC]!:~b-!s|/!#q1+!t@0p!t@8pO1QBkO2SC^Q!;+J$!t+%^!t+6p!t+'!#oz~!#oz4!0da+6!0da'6!0da'6!0da'6!0dav6!0da~!0daQ6`ftp!#\:$!ti$!0da96!0da36!0da:6!0da?6!0da'6!0dap6_f!xH$a!w&,!#oz7!0da36!0da:6!0da?6!0da'6`!#oz~!#oz7s!#oz~!#oz$`!#ozU!:]=&>O!&`V3r!#307s!#W=1!5~u02SC_Q!;44$!#3G$_!#3G5s!#3G+!t'2t!t'2b!t'3`!#5f1=!#5f3`!t?6t!se%!#4^~!#4^4!0Pl+6!0Pl'6!0Pl'6!0Pl'6!0Plv6!0Pl~!0PlQ6dfxp+06!0Pl%6!0Pl96!0Pl36!0Pl:6!0Pl?6!0Pl'6!0Plp6cfw!s|$!w&,!#4^7!0Pl36!0Pl:6!0Pl?6!0Pl'6d!#4^~!#4^7w!#4^~!#4^$d!#4^UC!#4^%B!#4^$!#3C-vO1QBvO2!#3%1?!#3%2!sX,wO1QB{O2!#395w!#39%!;xy%P!}K$!sb/yO1QC5O2SCaQ5m!%uv%2f!<w0-6cO2SCbp+031!<j5+!se%xO1QC1O2SCcQ1uQCb!tr'!<jB%!sk,dO2!tK4zO1QC7O2SCd!tK/0Q3Ep+04F!t<%CaQ3|!95E'!%;423C!#6Q$e!%DW7e!sC%f!%DW,CgO!%?1&CeO1SChQ!%DW$CfO1SCi!#]a-jO2SCk!%?I8CeQCh!%?I%ChO2QCgQCj!%ARJCfQCi!sd'iO!%DW>kO4SClQCk!%A\:f!u[%m!$%i/CBO2SCnO2SCo!ug,mO1SCpQ!%D6'CnO1SCqO2SCrO2SCs!ub:mQCp!t|'pO2SCtQCoQCr!%D9SCnQCq!sp'q!%D9+PO4SCuQCs!u[;!%J-$Cv!%D9-CvO1SCw!%D9$Cx!u2:vQCw!t@'wO2SCy!%D<1nO4SCzQCx!%D<>aO2SC{O1SC!8,4${!tO${!y>%}!%D<]7!&b8-2SC~O1SD0!t2-~!t2$D1Q4r!8>j$D!%:>%!8>G$D3!%D9<73!vT$D4O1SD5!sz,!s7%6O2SD7!8<uY7<O!%6b%D8!t#%!sB1!%;u:7!<a;&!$vZ0SD9!8<{Y!;iv4B!xZ$BSQ64O!8<{\;u!8<B1BX!8<f3!s+%8Y!8<l:!8<x@!si/X!siG!9#0t\!95$+8iO3SD:O3SD;Q5!;1u'_!8<=08O1SD!xM$SD=!7r`i!8oP$!t4%:O2SD>QD=O3SD?Q!;5ZN!t3@D>Q6eQ8_O!7sb~!7sb$!8;0/!tcA;!uW0SD@O!8;Y~!8;Y<!/pB$Sf!8-d-DAO2SDBQ1uf6f!;i|$1s!s4%8!9$~&xQ11f7f8O3Q;|!#Lu%4@f7O2SDCf<!sY&S!9:0'!t',D!9%K$!%%7v!;1p+E!#?g,7?!;1s-7@O1!$t,,!#Ni'7B!sL/1UO1fJp!2X$&ap+06N!%%C%!$~N$!7t0c!$~rxi3Y3Hqe!t/$Y!s+%Q1sQC!9{m$!&ei4Cd!&;85z!#Dj$!yW$!%Ey$0!:1I$DEf1!&;H3CBO3SDFO3!#Eu3|O1QCM!vv/6!'O1%s!%#W0hO!>]`&!s_+!#:]$!<s\%fTQ1xQDE!4~\6CLO3SDH!#p2$!sI9!#t_7!6<L/SDI!#ta$!sg%DE!ui%!$>}BpB013SQA}QDF!#u5,DG!#~q>}QDE!vI3!$3S&C@O!:+L,1O!89>%!:+I'1O3!sX1O2!&k,=p+01B!#W81!'8n0DJ!&A%6!s^&!xr,!#va&D!1rP$}!$?h$!wQ5T!#v^&!sO+4f3!sO7Q!#v[&DE!s%&!w6$QDE!$>3C!t#&5f4!t#6!xX8!5ut/!#wE&DEf4Q9u!tT+!w]%!tT%1}!$=\C!tT&6f5!tTJ7!'%k/!#x/'}f6!#sU6!+?+$!s73NO2O4!#x[%}f7!s_71!s_31!s_-!#xq%}f8!sa72!sa32!tB/5l!#mf873!s]33!s]+!sX$!w1$9!w1$SDK!z^4J!z^17!&v60DL!95w+DM!{F7K!sf2!&tU/O2SDN!|^,2!|^42!|^0K!|^&!t56L!t52!/O[0DOO2SD!<\<,77!#5>677!#5>%SDQ!t&1O2O2i3Z3HivpB113Zi3[4Hq1!$-X$[!#{l2DEf8!vp$f0QDKQ5l!#4f,sQDN!#8;&!u?%DP!uy+!x/77!x/37!x/+SDR!vQ3QDR!vR0L!vR=M!vR2!&kk0!#=&-8!vL88!#8d0!sy&!#J^%13Z!v:'012vQ!y4+!x_-!ud76!ud36!ud-S!ud5S!y88!#Qa$<F!#Vy676!z7%T!#Vy,DU!s~%<H!#Vq%DTO1SDV!yZ/WO2SD!<_%9<FQ<!;aZ&<HO2QDUQD!<_%KDTQD!<^x&DV!#Vq>3<O4QD!<_6:77!uP%!%tG6CW!#Q~&DZO2SD[O!#TZ&DYO1SD\!#Vy+DZO1SD]O2SD^O2SD_!uj9DYQD\!u+'\O2QD[QD^!#VvSDZQD!%tx&D]!#Vv+aO4QD_!u`;8!u`%`!#Vs-D`O1SDa!#Vs$Db!u+:`QDa!t='aO!%t-16?O4QDb!#Vm>rO2SDcO!8F\,D!8,1$!#Vg]B!#Vg/Dd!t+0d!t+'=A!s>/=!&U4$!#V`<D!vA%e!ss0!1j>$!#VWYMO!%kK87!4}^$!#VT8O!s[&SDfO2SDg!#Je-!%iQ/7N!t,'!%iI4!sl%!%iI6!t-+O2QDfO!%i38!sK&Q!%h|&DgQ1|QDf!%ht97P!u&+heQDhQB5QB6QB7QB8Q!%gP$B;QB?QBBQBCQ!%ec$BFQBGQBHQBIQ!%dN0A!%cr/DiQBLfB!%cf$Dj!%dC-F!sO1kQBNfG!sO&l!<Dk0!%w,2!#WX$Of1Q69!#W#Cg02nZSDm!#R_7D@!#WFF8aQ7[O3SDnQ5!<td-7SDo!#Si'Do!#S4N!uT,!#8w%B!<+;&:uf0!#:c/f1Q:XO2SD!<tj+Sf3!#=Q%qf!#9z&!#Q_7!:'g-7aO1!#;F+c!#:i-26O1fZ!8C}%!#P[-OpB!%Rr9!#<Q5oO!#<Q0\!#<Q;Z!#<Q7Z!#?w'r!s|1O2O2!#PT$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!u&%P!s+$!u<$!%R}5!#R}~!#R},i3\4Hlv!%T_$\!s:$H!s2-I!s2'013Z!s+$[!$8%,!#Nl&!$8%+Ki3]1E!sO$]!$T=:3]f0f9f2!$8-/X!t1%i3^1W!s1$!61]$i!$8,LDE!#Cq%0QDI!#Sd5{O1QC9!#Sd/g!xS76g!xS+s!sb-!{&/!#Ax$H!$8Z&DEQDI!$8Z,!#V%%a!sz-e!t88e!#Tv1y!t5%g0573p+06dp!;<&%6cp!0K^$uQ!?=='!#o7$1!?=@rp+06bp+06!$/^$p+06_p+06^OCSDtp!2O]%6BQ!:G4+!s%~!s%~!s%~!s%~!s%~!s%J:^O1SDuO1SDvO1SDwO1SDxO1SDyO1SDzO1SD{O1O1SD|O1SD}O1SD~O1SE0O1SE1O1SE2!8pY8!s$~!s$~!s$~!s$+SE3QE!#<J%4@!=Of$E4!#Gy8E3!sI$QQ1!=P7%E5!s:&E5O<Q!#{h$!#y9$!#ws:C|Q!#wQBD0QD1QD2Q!#vU'D5Q!#u{OD8Q!#tz0!:P]`!:$F%!=$-BQE4!:PUj!#haxO4Q2Bg01OUSE6QDtO1!xh$e!xU$`Q;\Q1|!=%`'2!%b<3O:!?Mt$!#9#$1[QDtO4g058\!s;%6dp!/cq$!#;6/1!2Ia%6hO1Q1_!s0+`!s0+a!s0&!#8Z$5SE7p+06Bg05:8Q1RQDF!t'<2!#<b1!#<]41NO2SE8p+01@Q:m!#_]$!$Md6gO1QE8O4SE9QE9O3Q6!<G=$}QE9O2!$O;'E9QDFO3e!$/1:!#NJ$E:Q2DQCmQ2!#Vw'E;!#Qu'E:O1SE<Q1SQCp!#Vw,E=O2SE>!}2::QE<!}2&E<O2QE;QE=!$-jKmQCpQCt!t_'!$-b5lO4SE?QE>!uQ&Cv!$-K0;O2SE!~S$A!u@%Cw!#VH+E@O1SEBO2SECO2SED!$+7>CyQEAQEC!#V@SE@QE!8zM&EB!#V@+QO4SEEQED!$-8:h!w\%!<pY/EFO1SE!<pY%E!<pY9EFQE!<pY&E!<pY35oO4SEIQEH!#VF>bO2SEJO1SE!#eK${!tL$J!xa%L!#VL^!==|0EMO1SEN!t2-!;8F$EOQ4r!8z&$E!:jb&<!wl$Q!#VS=!<t+$ERO1SES!sz-R!sz%T!#VYZ=!#Sx&EUQ!#V\2=!#V\=!=SP&!$-21EV!92/N!&%wA!#R?-!909AEW!t:$sf0!#sh$1!s;$X!#Q&/!=p@$EY!s_$!#8b~!#8b]Q!~Q%!|L%!{1;EKQ!zgCENQEOQEPQ!yk+ESQ!y<PEUQ!x;m!<rM$7!x;I!x8%!$&`$2!{\$ZQEZ!xD'Q!x/~!x/g1sQDsQE8O2eO<O7!#=:+!#;s2E7O4g05;!$?W$p!:9b%6ep!0VQ$op!+<V%6BO7Q!&c&$WO1g05=@!si$p!::A%!sb$1X!,^N$p+01FQ!#?#$1sQ1ef0O2!:A3$1SQ1e!&Et%!#?33!t6%9Q1!0<N'd!u,&Y!s\$h!&g%%0O2p,8Hcl!,`#-6hp!:;z%!td$1Y!tZ&!?bK$p!&hT%6?O;!?d0/!s[$Q1!?c{%pO5p,6L_csub!s~'i!sD,!s,$C!up$!91m0C>O2SE[!$F&7j!#63$\!#>6-]!#9h+[O1SE^!#n7%E\O1SE_!#>>-`O2SE!:qv9E[QE!&_g&E^O2QE]QE`!#<1JE\QE_!sd'_!#n7?0O4SEbQEa!#<;:k!u[%c!#>]0SO2SEdO2SEe!ug,cO1SEf!#>e,dO1SEgO2SEhO2SE!9Zv9EcQEf!t|'fO2QEeQE!9Z~TEdQE!9Z~&Eg!#>m+UO4SEjQE!9[+:6l!uX%!9[%/EkO1SE!9[%%E!9[%9EkQE!9[%&ElO2SE!9[%163O4SEoQEm!#>p>fO2SEpO1SEq!#<h,p!y;%r!#>pICUO2SEsO1SEt!sl-s!sl%uQ<GQ<I!#>?+D`O1SE!>+H&DaO2SEw!#={ZA!#={'x!#={3A!#={=C!#={9y!#8f/EWQ!#<X$1PO!=NO-!#<K~!#<KY!|V$!z&%!xd;EqQ!xBCEtQ!ww2EvQ!wdPExQ!vc21!9Lib!&HRD!;+^'!;+&J!z9%A!#lA0f!;'M+7GO2SEzp+04BO!:pxi!xh~!xh~!xhc!:%-V!<VP-!$G9E>!xkJ!s+$!td':WQ1sQDpQ8A!#r76f0QE!&F7'UO!:$Oi!#Ydy!#?c3!#?E+C@!-XV$:5!#Y1%ip,1Pg00F^SE{g00H2SE|!{[%6nQ1J!v=${Q1O!w;$O3SE}O!+85$39!vY&2`Q:o!#BX%lQ2:!#l`$i3_1cpB013_SE~!su$O3Q1i!#BK%\!vk'oO4p+06D!ta,k!tx$E{Q!tW'70Q!tD2!sw$71O3Q:d!s_+1_!s_42!s_&SF0!sb22O3g05>!:Wa%6m!sf,F0f1Q1=!#E-$!s8$3xQ1<f0O2SF1O2Q1|QF!#[7$1PQ!'\B&!tE03!t~'!,Ne%!$cZ'!sT84!sT-!vn&!tG02O2SF2!tG&2!tG&!#zM$O!$c}+!#xR-4O2SF!<>j,SF4g05@FSF5!sE%!+Yq&!t5/!sN$!:v?%F6!uV'F4!t6&,7Hclkeep!yj&71p+03U!we$p!/^B$!#G1+!tZ-!1=V0F!0M;$1Pf7f0QA}O>i3`3Hxw!{u$`!yF$`i3a2xw!s2$ag05Aa!wh2!vd+F0!w$$4eO7f0O4i3b3HPr!s_$bi3c3HP!'+d$c!9W0$n20!$mS&12!s/&!zP,[!zP'nO4p,6Hclacc!|O'kp+03Op+06j!z|$!uc-DJp!#t|%6bp!'-T%6A!#Ch%8LQ2DQEk!#Hf,F!:zu%8MQ1SQEl!v</9O2SF:!#Ci88LQ8M!#Ci%8MO2QF8QF9!#HVKkQElQEn!#HN=2O4SF;QF:!#Et:mO!zI$<!#HN0QO2SF=O2SF>!#F2'F<O1SF?!#HN+F=O1SF@O2SFAO2SFB!uZ9F<QF?!uZ&F?O2QF>QFA!#HNSF=QF!#mE&F@!#HN+WO4SFCQFB!uX;n!uX%D!#HN-FDO1SFE!#HN$F!<x{9FDQFE!t@'E!$7Z35O4SFGQFF!#HK>hO2SFHO1SFI!#G]+F!yK&J!#HKCDZO1SF!#`x&D]O2SFL!#_H6!?GF$SFMO1SF!#`D,F!#`D$FO!#`'=:!sa%PO1SFQ!sa-P!sa%R!#I-Z!#HN&SFS!#I-3!=fa=7E!#I-8FT!#?_/:nQ:pf0p+07=p!6RB$pB!#=W~!#=W`p+06@Q!}A%!zm%!yR;FIQ!y0CFKQFLQFNQ!xF+FQQ!woPFSQ!vn1!$aG9!$jy&8S!:XrG;!$j-'<L!9]30!=U5<!s<0!9^V$!sa1O!:Y9e!<tom!$:$';WO3Q8cO3SFU!$gmI!:zG\!:$=+<Q!$guP!tk+!9\9~Q11Q;MQ1|!;7R%Q1sQ:sQ1uQ8j!<r6,DCf9O!$<$&4Q<WO!<r`&6f7O2SFV!sS&!~X/!s+2!9[hX7G!$f_&!<qZ$7<O1p!%O4$!#@d&IO2SFW!#>p&Up+06Wp+06!=SG&!#3N$!#f8~!#f8_!#E;,!#FV$X!#dh&!#CF3!+os/O!#e$:DOB!:xV'!#IR$QDJO4g05C7p+06lp!9Xq%6kp!0W?$!#Av&!#Do&6Dp!'NH%6C!to&!td+t!tD:?p+06>O>Q!&fn$]!sv+!$\\%!%+s/nO2SFYQ5nQ!:hi,p+04CQFY!%#,$6Q;P!$Qy$6Q;Qg06@L!se%,2AF!%;8&p,5Hnobs!%;={72!%;='71!%;=&!s0%R!s0+S!s0&!%;=s73!%;=~!%;=P73p!'g3%7!18E%74!%;@87!18E37!18E:7!18E?7!18E'74!%;@o72!#m5&74!w0,!%;C6!wH%!uB03!uB;3!uB@3!uB+3!%;C~!%;C6!uc$!%;F~!t1$73!%;FU!1:|%3M!&td/8op!<MH&!&tn@cp!?%=&!1ot<70O!&tn%F!1Ze;!>$v%!&sz11!<p''Sp+02Op+02Kp+02Gp+02Cp+02?p!?Q9$!sq$F!1[6-6!1{R37!7\@972!#7}0!&tq1!tj%!#:t'Vp!'x80p+01k!&tq$gQ8zp+01c!<u=$1_!&tw-SF[Q2LQ1!0/#31Q!=#U+5F;O2SF\!w/4ep!<}=&!1^n<7!7He'F]!,M^/F^!w20!=\R$F!1>T31!:V{$F!1?~&F4O2SFa!tj+GUO2SFb!v}%2Ip+02Ep+02Ap!?Pp$!s[%]O2SFc!wM%!wH4!=_u$F!0n~+!u421lQ1:O1SFeO2SFfO2QFa!wU3!u5&!0Pm0Ff!uh/p+06Xp!&|I'p+021p!&{P0g05I1SFhf0O!?v_%!@bS$0!t`3]!#47,1_!s0+!#3Z4g05JLSFip+06iQF`O2O!628$g05KiSFj!$u;$!$s2K22O2O!$vS$p!0;q$!tv$g05M;SFk!#?F%!s=%36!u2$O2SF!?U4%!#^L%!0KM&y!~/$g05NMSFmQ!=+7,!~X1F[!sO$fU!=+;3!~]7dp!&zD&\!zT=1!zT+!0~r;72!~]8!<s?'Tp!??^&Lp!?I3&Dp!?V+&!;A1&F!1#C-6Z!z;41!~]:3!~]A!1|;&!yh$!~b$!+#s-p+01l!~]%h!~]&d!~]&`!~],!=+W2!vk7!~A/F^QF_QF!vy$Up+02Qp+02Mp!}-7!|{'p+06[QFd!|A&Fgp+06Y!{q<!u&%i!u&&e!u&&a!u&,Q2LQ!=&s$!#4e<!#4X5hp!y/+!y&=!77~'Fo!y&<6!y&8!$<`$F!,Dl&DLO2SFqQ!#4E'!y73!y2'o!y2'!y,4!78b-!ts4!#47$rO2QFq!y/36!yf12OQFr!#442[p!?eY&!yJ3!yH%!#4/@5!#4/-6!#4/'6!#4/'6!#4/'6O1Q!#4&$lQFp!#4&'Q!#3}>5!#3}25!#3}4d!#3}%Q!#3x'!s8%!#3n:SFsf!&3$&Zg05O!=xr-!',8$!%8<$1P!#5F0!,Gv0!'3u'46p+03cp+03OQF!$y3-GO1!#7AJ!#79$!{P$!|u5p!|rK!|o&!|fB!|T$f^f2f!#]R$p!#NZ'!#e?%!:AA$!#b+31!#=A$t!#j<-uO2Q!:A4+IQFtO1SFv!#jD-wO2SF!%N09!:A9'FuQFw!#g`JFtQFv!#f=&v!$3l?7O4QFx!$xC:!y4$SFyQ!'pFB7!>Q@0FzO2SF!;dc%4IQFyO1SF|!#j_,zO1SF}O2SF~O2SG0!#hV9yQF!;d+&F|O2QF{QF~!#j_TzQF!=pk&F}!#j_+\O4QG0!us&D4!#jE'D6!#j=$G1!$zq94!sI$!sv$D6!#j=3:O4QG1!#j:>mO2SG2O!$xv,G!#<-$!$KKNCZ!w5'G3!sq03!sq'=6!s>/=!#5D$!#j+<?!x\$G4!ss0!1qT$!#i~Y!z2$!$z^6!+%$$!#i{8JO!#i{6!#f0B!:g}3;<!%Q_H;J!:{j6!><G8!sO';`f5!><B%!%PKp6D!%PK$G5!:B`$!>;/'!#e5B!>:WD!;vgD!$3QE!>t#+G6!taDZ!%P%{7_!:{d0!sM;^!'SrDAQ!><3,!'Spk!;QZ;!%P'$!=@G/!;2Q$|!>Oh%!#gH'!|F$!;xC'!;c$$G!>T?$Sf5!;BF$6O2Q8lQ!%P<'8O2f;O2SG8Q2`Q;|Q1|f!,p?$O!%P-D!#h8N!#h23LO!$}n,NO2!'E#/!#>/'aO1fWp!'Iw%!5nX$Ip+04Sp+06Z!#h;%!#go$!#h;~!#h;]f:fZOe!=FH51D!'Oi,3NQ9;!#Z-5RO1O2!#H[Pfp!=EP&!2'%<73!#H[&G!0^I;74!#H[7!#@5$G!2VJ&F7O2SG;!#H[+Jp!?pt&Bp+02!2'Z&G9!#H[;3!#H[:3!#H[&G<O2QG;!#H[24!#H[3G<!#H[2!tb$!+@l,p!+7;0!#H[A3O!#H[,4!#EI'4!#EI'!#d\/!#H[%jQG:!#H[H!%I/7!#H[1b!#H[3b!#H[?f0O5Q!=Dr,O!yl6SO1!yjQgp!#a/'!yj=!21m'G!0Px;!#N7-!yj-I!yj%!<wS,!~x+!2:3/O2SG?!z%,!#aN2!z%'=!z%<4!z%;4!z%+@O2QG?!z%35!z%5@!z%3Zp!+D30p!#aa'p+01g!z%B4!z%/5!z%+5!z%+!,Iy'!#Q[$!z%$kQG>!z%I4!z%34!z%5c!z%4c!#O^@GA!<Cy$Q2!=GV/!z11GA!:Hp$}!z;-8o!-g{%2!sa2P!#]00s!:<2$!sa'TO!:9:I!#tAs6!#tA+5!#tA'5!#tA'5!#tA'5!#tAv7!#tA~!#tAQ7p!+\S%7!1f#%78!#tA9!1f#37!1f#:7!1f#?7!1f#'78!#tAp6p!#|a%78!w0,!#tA77!uB47!uB;7!uB@7!uB+7!#tA~!#tA:K!#tA~!#tA$7!#tAUVQ!:8F$f!=OI/R!~k0!#:OOjp!#A@'!#:O<!1}U'G!3Nm;78!#:O7L!#:O$!1hq&DOO2SGD!#:8+Np!#A@0!#:8&B!#:8;7!#:8:7!#:8'EO2QGD!#:828!#:84E!#:82]p!+RN0p!#A@0!#:8A7!#:8-8!#:8'8!#:8'!}V0!#:8%nQGC!#:8H7O1QDQ!#9},f!#9}3f!#A$@!=Vl-3!8qk%!#=G$!8c[%p+03T!#H/8!5|F$!yrPlp!#ii'!yr=!1o\'G!,+M;7:!yr8!=7?$GG!t&,!#AC';!#AC2H!z1,!#p92!z1'F!z1<9!z1;9!z1+IO2QGH!z13:!z15I!z13_p!#qa'p!#j$5!z1B9!z1/:!z1+:!z1+!,V7'!s0$!z1$70QGG!z1I9!#AC29!#AC4h!zD4h!zDA6f5!8_[4!ylMmp!=_6&e!yl=!1kp'GJ!yl<;!yl8!<pF$GK!yl6!,R-1SGL!yl,!#j>2!yl'J!yl<:!yl;:!yl+MO2QGL!yl3;!yl5M!yl3`p!#kf'p!#kN5!ylB:!yl/;!yl+;!yl+;!yl+;!yl+1QGK!ylI:!yl3:!yl5i!yl4i!yl:SGN!#O7'!=FP/U!#4w8!5}s$9?f7!8\V;GN!sn/V!sn9Z!sn'8!8\hI!#H:s!1j:+7!1j:'7!1j:'7!1j:'7!1j:v7!1j:~!1j:Q7<p!#^8%7!,Tv%7!1j=97!,Tv37!,Tv:7!,Tv?7!,Tv'7!1j=p7;p!,@&%7=!w0,!#H:7!1j@37!1j@:7!1j@?7!1j@'7<!#H:~!#H::!,W=~!,W=$7<!#H:U[Q32f8!#H:$!~u$!#:BLop!=Kl&!1`7<7!1jX'G!+pA;7=!#:B7Q!#:B$P!#:B5>!#:B2Q!#:B+!$>#2!#:B&O!#:B;<!#:B:<!#:B'RO2QGQ!#:B2=!#:B4R!#:B2bp!$?O0p!,7L1!#:B@<!#:B-=!#:B'=!#:B'!}W0!#:B%3QGP!#:BH<!#:B2<!#:B4k!#:B3k!#:B9!#9E-X!#9E8\!#9E&:!8Y1&!z,52!z,9!=8?$!#H<$!z,=!1g>'GS!z,<>!z,8!%FO$GT!z,6?!z,3U!z,,!$9O2!z,'S!z,<=!z,;=!z,+VO2QGU!z,3>!z,5V!z,3cp!$:w0p!,:W1!z,A=!z,/>!z,+>!z,+!,ho'!s0$!z,%4QGT!z,I=!z,3=!z,5l!z,4l!z,FY!z,9]!vP$=if;!89BA!#@Ds!1dc+7!1dc'7!1dc'7!1dc'7!1dcv7!1dc~!1dcQ7@p!-[S%7!,_m%7!1df97!,_m37!,_m:7!,_m?7!,_m'7!1dfp7?p!,Bh%7A!w0,!#@D7!1di37!1di:7!1di?7!1di'7@!#@D~!#@D:!,b4~!,b4$7@!#@DU_Q32f<!-#1'!#9704!#9792p!=e1&!1Zt<7!1e+'GW!#97;@!#977T!#97$X!#975A!#972Y!#97+Vp!@`t&!#a]$!#97&W!#97;?!#97:?!#97'ZO2QGY!#972@!#974Z!#972ep!#}G0p!,=e1!#97@?!#97-@!#97'@!#97'!{50!#97%6QGX!#97H?!#972?!#974n!#973n!#97E\!#978!:K_$!ym&O2f>!87+%!z/16!z/:4!#@E+!z/=!,fx'G!;GW;7B!z/8V!z/%\!z/6C!z/3]!z/,!+O5$p!#@E'!z/'[!z/<A!z/;A!z/+^O2QG]!z/3B!z/5^!z/3gp!$T>5p!#@E'!z/BA!z//B!z/+B!z/+!,sb'!s0$!z/%8QG\!z/IA!z/3A!z/420!z/3!s8&!z/3!#?g~!#?g4!1^y+7!1^y'7!1^y'7!1^y'7!1^yv7!1^y~!1^yQ7Dp!+\W%7!,g;%7!1^|97!,g;37!,g;:7!,g;?7!,g;'7!1^|p7Cp!,[V%7E!w0,!#?g7!1_#37!1_#:7!1_#?7!1_#'7D!#?g~!#?g:!,iZ~!,iZ$7D!#?gUcQ32f@O:f1!#8X/8!#8X96!#?f+!#8X<!,iR'G!6CC;7D!#8X7X!#8X$`!#8X5!,ha1SGa!#8X+Zp!#?f0!#8X&_!#8X;C!#8X:C!#8X'bO2QG!$k93D!#8X4b!#8X2ip!$>/5p!,Mm+!#8X@C!#8X-D!#8X'D!#8X'!{/0!#8X%:QG`!#8XHC!#8X2C!#8X42!#8X32!#8X1!y@,9!y@:7p!=ia%2!,l0<7!,l0'G!63D;7E!y@8Y!y@%d!y@6!>hJ2Ge!y@,[p!?]&&!#_E$!y@'c!y@<D!y@;D!y@+fO2QGe!y@3E!y@5!$qP3jp!$wn:p+027QFhf1!y@11!tP2!y@+E!y@+E!y@+!#7e/!y@&;QGd!y@ID!y@3D!y@53!>f:$!y@-!s8%!$q<$!%29+!#>q~!#>q3!1X]+7!1X]'7!1X]'7!1X]'7!1X]v7!1X]~!1X]Q7Hp!+tO%7!,hD%7!1X`97!,hD37!,hD:7!,hD?7!,hD'7!1X`p7Gp!,sN%7I!w0,!#>q7!1Xc37!1Xc:7!1Xc?7!1Xc'7H!#>q~!#>q:!,jc~!,jc$7H!#>qUgQ32fD!/Ri&2Lf;!#8Q9!sT$5p!>eI,!#8Q5!1VD'Gg!#8Q;G!#8Q7[!#6_0!#8N'!>kW2Gh!#8N+]p!A5$&!$oN$!#8N&g!#8N;F!#8N:F!#8N'iO2QGh!#8N2G!#8N4i!#8N2lp!$pv:p+029QFhf3OS!1ZE'!w,9:!#Bw+!w,=!,nc'G!3<B;7H!w,8\!u>1FW!v{1k!v{,^p!#Bj0!v{'j!v{<G!v{;G!v{+lO2QG!?%i27H!v{5l!v{3mp!$?Y5p!#Bj'QFhf4OSSGmQ2!>ur/e!#Y98i!tA$9?fG!:~i%QQ1Rf!=g<,!#5Q$!#<~&J!#<~'J!#<~'!,yQ'!s0$!#<~$@!w74^!vy%O5O4SGn!#=<BI!#=<2I!#=<48f6!#=<1!s8%!#=<$!:W`%SGo!#=?~!#=?6L!#=?+K!#=?'K!#=?'K!#=?'K!#=?vM!#=?~!#=?QMp!,om%7!1S_%7N!#=?9!1S_37!1S_:7!1S_?7!1S_'7N!#=?pLp!,51%7N!w0,!#=?7!7Kz37!7Kz:7!7Kz?7!7Kz'7M!#=?~!#=?:a!#=?~!#=?$M!#=?UlQ32fIO:SGp!$nO$i3d4HA3!1U2$di3e3ms!'{O$e!#5W-d!#5W8!';$%xQ2LQGmO2fF!#5_-5!#41,H!#5_-I!#5_'I!#5_'!#DS/!#5_%!7_A31]!#5_+!#5\BH!#5\2H!#5\47f5!#5\1!s8%!#5\$5O!#R9,GnQGoQGpf0!uT&!'97,7K!uT/L!uT+L!uT+L!uT+L!uT+!7>u31`!uTML!uT3L!uT5;f9!uT2!s8%!uT%9!uR,!t7?M!t73M!t75<f:!t72!s8%!t7%:O!#OU~!#OU7!,4S+7!,4S'7!,4S'7!,4S'7!,4Sv7!,4S~!,4SQ7Qp!-&0%7!,4V%7!,4V97!,4V37!,4V:7!,4V?7!,4V'7!,4Vp7Pp!%:U%7R!w0,!#9<7!,4Y37!,4Y:7!,4Y?7!,4Y'7Q!#9<~!#9<:e!#9<~!#9<$!,4\U40Q32f!43|$!#3A>O!#3A2O!#3A4>f<!#3A1?f=!#3A'=!#4P'!sD'@f>!sD+>!#3]~!#3]6!,/J+7!,/J'7!,/J'7!,/J'7!,/Jv7!,/J~!,/JQ7Up!$~W%7!tl'!,/M97V!}A4V!}A;!,/M?!s]%!sN'!#3]nTp!%G9%7V!w0,!#3]7!,/P37!,/P:7!,/P?7!,/P'7U!#3]~!#3]:i!#3]~!#3]$!,/SU44Q32f!3xX$!~N+Bf@!~N+AO2Q!+<m142p+02D!#3j,UO1Q!$ky$Bfj!+<s4!w:'!+-M3!sb,O2SGq!'z6042!'z62Gq!'y~4!t&+!#B8+!tI3V!tI;V!tI+!@>-143!tI4r!tI9V!tI'!#5k~!#5k4!12{+7!12{'7!12{'7!12{'7!12{v7!12{~!12{Q7Zp!%-F%7!12~%7!12~97!12~37!12~:7!12~?7!12~'7!12~p7Yp!$uK%7[!w0,!#5k7!,0\37!,0\:7!,0\?7!,0\'7Z!#5k~!#5k:n!#5k~!#5k$Z!#5kU9Q32fV!+=G3p!|_&!#3S7Y!#3S'!=kR146!#3S3s!#3S8Y!#3S+!t-$D!#4E27!sp3D!#4E9!,{>$!#4C~!#4C5!1+^+7!1+^'7!1+^'7!1+^'7!1+^v7!1+^~!1+^Q7^p!$_7%7!1+a%7!1+a97!1+a37!1+a:7!1+a?7!1+a'7!1+ap7]p!%&m%7_!w0,!#4C7!1+d37!1+d:7!1+d?7!1+d'7^!#4C~!#4C922!#4C~!#4C$^!#4CU=Q32fZ!+=+3p!|i&2!w+$!#35/9!+=/;!xG$!s['!#3H7!#a'%g05QD!uO$!uM+!,sl_2AFp!,sqV1!%e;52!/E8/7`!y|,O2SGtO!+wT87!;Yf/SGup+04;p!7xf%2M!1'a'!zH'!#FW$Cg05R`SGvQ!'6i:2!%L^2!s7$GtO2O4!#TX6^!#TX2^!#TX'SGwO!'NN$!t::!sc9!'o{%GwO3SGxQ6}O2Q:mQ!s1$Q4QQ1}QGwO2!'vB$q!s5%!'sb3GuO3O3efs!6W:$!%j%94;O2O2SGy!%lh7]!sC%z!%lh,G!%it+GyO1SG!%it$IQGzO1SG}!x%/~O2SH!%iy9GyQG!%iy&G|O2QG{QG!%iyKGzQG!%ip&G}O!%lx>cO4SH1QH0!%l{:^!u[$H!BG#D7_!%l{/H!s'$4!v,+H2O1SH5Q!%l{'H3O1SH6O2SH7O2SH8!v$9H2QH5!uB&H5O2SH9QH4QH7!%l~SH3QH!%l-&H6!%l~'5HO4SH:QH8!uy;_!uy%;!&X_-H;O1SH<!%mH$H=!u2:;QH!'>4&H<O2SH>!%mK1fO4SH?QH=!%mN=p+01!t4$@O1SH!AyI%!tR$@!y_$HBQ!'9|]i!w|1CO1SHD!t2-!@+:$HE!%mR64GO2SHFO2SHGO1SHH!s^-!&3Z$HI!%n8=!'$Y$HJO1SH!'<K,H!%~i$HL!%n>Y84O!&Y>%HMQ!%nA18!%V;$!%nA786O!&Y>7HN!'KSl!=Qu$7[!'KSB!-PG$2!-]J2!%dG~!%dGX^Q!#3D$!|O%!{1;HAQ!zdCHDQHEQHHQ!yI+HKQ!xrPHMQ!wq3!~t%!=xrT!A|wJ!%q}'gO!>#}]5!>Pq&!'TF$!=xQ:!#>z-+05?!&w#~!&w#eT!-3}~!-3}0!#@l-fKODg05S:Q1R!#mV<_!#??2_!#R6&HO!#mY%SHPp+02NfLQ1[!'e5/7_O1!'e5u7[p!#[0%7Yp+07Xp+07WOCSHQfhf?f;Q:d!#F`'Q1[Q4IQE6QHQO1O1SHR!'nf/_!#6B$SQ1sQHO!Cy#$HTO2Q5;QGvQHSQHT!#A':<!#7>$UQ2DQH!;5V,SHV!#;F+UO1SHWQ1SQH!=9l-HXO2SHY!#;V9UQHW!#;V&WO2QHVQHX!#=_J!#>H$H9!#@\=dO4QHY!uN&H;!#@BD`!#;D0ZO2SH!+&Q%H<!#@:,ZO1SH\O2SH]O2SH^!#>->H>QH[QH]!#@/TZQH!+'0&H\!#@/+IO4QH^!#@+:`!wt%_!#@+/_O1SH`!#@+%!'?z9H_QH!?2_&H`O2SHb!#@+1gO4QHa!#@%A!yp$!+&G/H!+&Gcj!w]1!+&G/H!+&G'!zw4HO2SHeO2SHf!sX0!0\9$!#?o<!'>p$Hg!s[0!'rc$!#?iY5O!&/%885!#?f=7O!&/%O!>'\4Of1Q7W!&,rD!>gia!'N]%Y!&,{k!>WU<!>|;O!>FQe!>|;3:t!&&}&7df3O2Q!A?N$6N!>{m$sQ:v!>F+V!&&$&!&AN,!xu+9O1p!3Co%7Ep+07G!>{ip!#>-y3QA}O4g05TYSHhQHPQ1[QHRO3e!'hI&!#<8$HQ!sL$V3p+02OfM!#=;<`!#=;2`!#=;'i!#=;'jfgf@f<!#;b0uQ1!D2=4!?7n1!?uF4!=ee$R!'q$@!s$'SHk!t3-EQ<O!s@,lO2SHm!sE$7O1SHnO2SHo!u?1!#9[%iQH!A=$$5;!#<}:=!#4L$pQ2DQH;!#<}-q!#8?+pO1SHrQ1SQH<!#<}-sO2SH!Aj#9HpQHr!#8O&rO2QHqQHs!#<}K!#;3&!#<}<eO4QHt!#<}&_!#<}Da!#8F0uO2SHv!vH&`!#<},uO1SHwO2SHxO2SHy!#;#>HbQHvQHx!#<}TuQH!+nv&Hw!#<}+JO4QH!/;=:7a!wt%z!#<}/zO1SH{!#<}%|!t|:zQH!>>a&H{O!&DM2hO4QH|!#<zA\O2SH}!#:e/}!#<zbk!wZ1~!t+0~!#<z;!/=x$I0!sU/I0!#<wA!'5s$I1!s[01!#<w^6!#<w:6!#<w=8!s[&SI!t]$!-f|/!+@Z/!#=I'!+@Z5!sl%!+@Z6!t-+O2QI2!+@Z9!sK&!+@Z'I3Q1|QI!/&P:89!u&+4eQI4!+@Z^DiQBLQ!+@B,DkQBNQ!+@&+!'Q0S!+?j9!#=gE!?VD'!#T8A!A9dO!@-l3!#8C+SI!=w59!sG,6O2SI7!+AF2I!-tK+!udW!#VI%f!uC,HkO!B&$&HlO2O3SI9!s6'!-H4$!'oW0!vjEI9!&F1,!'U&D!#<=$EZ!#pH'I6!'GW$SI:!sC&Ho!#AT+!#:g%!#A,-!$~h-8JO1f\O!'9&4!+BGB!#<#-8!%%@%!#rB08!$~S&!tQ&!+Ag$!+Aad!-m`W!#B<^!+A_<QA!<i7%!#@r-Ba!y0$SI;!y$$!#?F9I!<A,$5;O2eQHhQHjQ!sW%3eO7Q1bfMO1!'l742Q!'l70!sH2fP!'lV2fg!se0S!sF'g01nl!sa0S!sa1f1g05WU!#ZM?e!#D82!+@p&SI<!#D8&I=p+02TfRQ!3fT%fQ1gf1O1Q!DT,+I>f0fE!#DZ0!#DW7!?U84!sG$!~{E?Q4IQ:\O1SI@O2SIA!u'1O2SIB!|Z$<QI?O2SICO2SIDQ5;Q:[QID!tg,I?!/7n$IE!si5FQICO2g05Y4QIBQICQ!s9$Q4!>$_;<7QIAQI!AAy$1!s%4!>$8H<8QI?QI!'J{&I?O2QI@Q1wQ!>#YM<:Q:\Q1!#B8&1wO2O<OB!u[1!xY2!sQ$!u}3O<g05Y\!ut$CQ4Qp-0!v5$O3O6!#Gr:B!#4n$G!#wv7d!sC%H!#H1,I!#CK+IGO1SI!B{C&IHO1SIK!#H9,ILO2SIM!#Cc8IGQIJ!vU'JO2QIIQIL!#EiJIHQI!Bzz&IK!#wv?jO4SINQIM!#Ev:!,<?$IO!#H[D!+w@-2SIPO2SIQ!v,,OO1SIR!#Hc+IPO1SISO2SITO2SIU!v$:OQIR!uB'RO2SIVQIQQIT!#HnSIPQIS!sp'S!#Hn+OO4SIWQIU!uy;!,<]$IX!#Hq-IXO1SIY!#Hq$IZ!u2:XQI!B|v&IYO2SI[!#Ht1mO4SI\QIZ!#HwAaO2SI]O1SI^Q!#Fh+]!y_%_!#H}]80!w|1`O1SIa!t2-`!t2%b!#I'7NO2SIcO2SIdO1SIe!s^-d!s^%f!#I4<82!vv%gO1SIh!sa-!s7$iO2SIj!#I=Z;!#F\'!/YZ%!sB1!#I@;!+3v'IlO2SIm!#x#/In!#IC0<!#IC==!#IC;=!#IC,l!#IC:=!#IC1mQ1|QIl!#IC:!,<Q&SIoeQIo!#IC~!#ICT!#Fhh]Q!#98%SIpQ8c!#FMVp!#FMO!#F3'IE!#F3,I?!#F3?OO1fa!#F3U!#=K-8H!#F37!$rR&!tQ&!#F3~!#F3~!#F3=O4!#F55eQI@!#F&/!+]Y'I<Q1e!#F&0I=Q1eQ!#u>$I!Aa6$3eO9O4i3f3HsgpB013fi3g2!s2&g!'hs6!?F^$!#F@2O!#F@2Q!'r1,2Qp!'om2d!'pN8d!'qG&fP!'MP&eO4fe!sq,S!sq4f!sq9g!'qA,f!s\5h!'q>&Iq!s_2hO3g05ZB!#Gj?f!#Gj2f!#Gj'r!#Gj'sp+02U!tK&Iqf1fF!'OP%!$?&-!-DI0ItQ11QHh!tI=!+NZ27!+d9'Iu!tI+v!'SO%!'+q$2!#Hs-!t\%t!yM0f!yM+rp!Df&$Iw!yQ$p!6?u$!s^$!$X>$vp!$W'%!$D$17e!$D$+!B#y14Dp!%8#%7]!sl$p+01TQ!>ym%?!#?1-Q3BQ1qQ!Du},p!$LJ%7]O4!uG+vp+04b!sb-4DO2!#|\$6!B$z07]O2SIx!$SD++07]!u<&\!w8%y!$FA1DO!AyG4Iy!$F1-!$?U&!wb%!$@f%!Avt/4F!-Yz$4!tD,`!tD&!8]i$2!ss&np!#yl&!#65,!A{P,!$b=-!$>?$!uA0^!s{&!#@{%z!uA2E!uA7z!uA2^!uA7HF!u52a!t8&!#A%%{!u81a!u8=SI|!z:1!{c/!-E30!zQ/i!#8667i!{R&!zd%O2!$X|'!$H[%!v:%I{!u~2H!u~+SI}!v%-{!v%2a!xDBJ!xD4d!v5&!DSD$I~!v51d!v5=!x50b!sl&a!sl$J0!u52I!x56J0!u22b!u2BK!u24e!tD&!#Ed$J1!u21e!u2;SJ2!x?=o!x?<m!x?8m!x?6sQI~!ux2K!ux71!ux2!#NL$J3!u{3Ic!uo2h!uo&!1t/$J4!uo1h!uo;!#<j-p!#O:$!sm$!#VF$J5!t]2f!wWBOO2SJ6!ti2i!sz&h!#3+4i!tf9SJ7!wU<83!wU;!A~Y%!wU281!#9B&J8!wX-!w6&4!uW2h!uWBRO2SJ9!uW2!B8z%7k!uW5l!uW9!#Dr/4!$R|'J!t#2j!t#&!1u5$!sX0!u_6!&qc&!s`$!u>$!#R>-J9O2SJ:!#X#68!+Zl$J!#y2-J!,U2%4IQJ:O1SJ=!#X#%J;O1SJ>!#=v,J?O2SJ!>X|9J:QJ=!#Rq%J=O2QJ<QJ!>Y+KJ;QJ!>X{&J>!#X#>4:O4QJ!>Y9:8!BUN$JA!#W|C86!#R~/JBO2SJC!v&,AO1SJD!#W|+JBO1SJEO2SJFO2SJ!@MB9JAQJ!Ay_&JDO2QJCQJF!#WySJBQJ!+%8&JE!#Wy+_O4QJG!us;!,@7$JH!#Wv-JHO1SJI!#Wv$JJ!u+:HQJI!t='I!#yi27=O4QJJ!#Wp@2!y8$!>Zd/J!>Zd%!#Wj\!B#&0JL!t+0L!t+'!#Wd3!$Vi$JM!sU0MO1SJN!#yl>8!#aK$JO!s^0!:w1$!#WUYKO!#yl9!v9%!#WR8!,;}&SJPO2SJQ!#yl<L!#WO=M!#WO;M!#WO+JP!#WO:M!#WO0JQQ1|QJP!#WO:!,<z&SJReQJR!#WOz!,d+?!s%+JQ5L!/wI+!,m[+!sb$DxO2SJSO3SJT!/wk/DwO2SJU!s\'V!se37S!,nB%SJ!9WV$3!'Cw'g05[aSJW!s1%\JSJX!tW$!sx$Y!s[&Z!t<1yO2SJ[!s:&!tY+!tN,!tE'BUO!,ou&;sQ63O3SJ\!tN%!,os'O2SJ]!un&!s/+!B%:1DvO2SJ^!sq,!,pz'7T!sq-SJ_!so'_!'F9+!sG&!,px=!'Ey%;!s648YO4SJ`!,q$4!sX28V!+-61;!s4,SJa!,q'96;f;Q8U!sU%!t+9NQ11f;O2SJb!s|3c!B%U4!sd8:O2SJd!sd$8X!sk3e!/{U]!/zgJ!/qM$!/zg:!/vv$SJfO3SJgQ6D!/v|d6{!tgI8a!tg36d!tg,8[O1O2O3Q;AO3SJh!tdL!#b-\8\QB[O3SJiQ!,sy/!sa@!,El$8!$'L+!tnw!,Fy%!$-FH!$,-$8!/~ZM!$adD!,xM'<!+?B$Jj!t+&SJk!t,c!$]J-SJl!su`;A!/{b0Jm!usf!,ysK!+9ga6D!u32n!su`!+:^-JiQ!B0D,!s}a!+{+1!srB!@6e]!z2$D<O2!v/+o!>q&:=O6SJp!t\-Do!'Rp0!'R|i!,|D4Yi3h5__x1!,r`$hi3i!s5$!-_#$i!sJ$N!#?bG!0#~'!#B['w!#9r$qf7!#BI,6~!sM&!0$M'pf;!B/;$SJr!sM+!#P2$FV!>rE%Q:v!?~p%!#PK&f5!%#z0I6!=lv%!'U#$<O2SJsQG7!t<&=Q1{O3SJtQ!B1N$9!#Es%!sC$?Q!EVQ+f:!#CT%u!+=|%>!B1C$!+>N$1sf?!?;@&1sQ4@f?O2fG!tf/=!s[$!#Tn-!B2++f?!$nO$=O2O!'UnP!s+G!-#NTYpB113h!s+$i!s8$!-#`%B>!#G_0_!#Fc%!s9,34O1!#I30!sJ'Q1z!#U'$8TO1p+08U!$TN3!sQ$!#X<&a!#\6$f<fBfZfqp!'uZ%5\p+07lp+07mp+07op+080p+08!s\$!?V4&!$SB$!,VuR!#Yg1!/A20!#W--X!#W-7X!#^>1!,V^~!,V^{p!#th?!s2$Ki3j3FPL!~k$ji3k3_H!~x%k!+]a<pB0!s`$l3_H!#3\$l!sS+1!sS9!sL$X!sL?!t[%m4FP1'!to$m!#vW$HhQIs!#p'&3eQ!+_z'IqO2O1Q!+bH$hO1O6O9!0j6&3!+_uIfOp!#t~%dO4g05]3!#r?<cO!#r?1c!%0s'!%^M'!#uw%!#eQ/!/<u0Jvfef!+EN&!@wt$!+e%0!/;G/O!%66$^Q!{:&f!si$wQ88Q1wQ!$4r$!$1}$!$0_:I^Q!$0:BIaQIbQIeQ!$-w'IhQ!$-EOIkQIn!$~?r8!?/I'!$~?:B@!$~7&SJ!|m%!$a$~!$a$W!wj~!wjc!0OqB!s%+!#Sx6:^O2SJy!#U#&!#U04VO3SJz!s=&!?\9';sQ8T!#U71Q!0O^M!#ST&!?ZT,!#S&+!#T76!s+$Jd!#R4-!#ST'Jb!s=/!#RY0!-FF:!#UQ+W!sW1!#TR;!#S[%!'u%J!#Ee9Jp!#EhAcQ6AQG5!#Mjh!#Hb%jQD=!$3z$!C0/+J{!t$`JjQ6eQD!+|$&SJ|!twa!#Rv$e!@n|5J}!#Jd`]Q5bQD?!#KXf!@\L$!BTQ+J~!suC!0MXa6D!A4X/!#O}C!BWJZ!?>b<>O6!$tCJ8h!x#0!#M#~!#M#$pB013hp!#Lm-B!0MyE!s%+2`f;!0MR$DD!#JR%Q1uf;f:!-JP/!&%z$!#J4$6!#G^$!@s/,8!+bR$uf<!%u|%!s=%7!'yt$8!#LU'=O2SK0Q1|f=!#k4+Sf8!s3&uQ1S!si%!#eh$K1!#L%-<O2fE!sZ+!?``$88!#K_c!#KMgp!0N@,1sQ1{fKO!=aL-4\O2!BW@08>!#I//?!#K%-AO2SK2!#K\%4!#K\$5!%4r,fKp,1PfJp!9cZ&Lp+050p!6w[%5Fp!&<a%7Op+07Q!#KB%!#=b$!$yD~!$yD^5Q1sQAyQJw!A0v$Ay!#DG$O2SK3O2g05_!,&=&f2O2SK4Q1w!$UL:CO2SK5O2SK6Q2DQI!>C~,SK!-G\%4IQK6O1SK8Q1SQIR!#FV,K9O2SK!,#89K6QK!C'p&K8O2SK;QK7QK!,#;K!$Ro$IV!$U'=kO4SK<QK!,#;&IX!$TlDg!#w&/K!|z$!,#B%IY!#{f+K=O1SK?O2SK@O2SKA!$RX>I[QK>QK@!#{^SK=QK!$[|&K?!#{^+PO4SKBQKA!$TY:!-g[$KC!#{a-KCO1SKD!#{a$K!CSw9KCQK!#}g&KDO2SKF!$TY1nO4SKGQKE!$TYAbO2SKHO1SK!t&$!#yU$K!yS&J!#{m^!-g^0KKO1SK!ALS,K!ALS$KM!#{;+J6O2SKNO1SKO!sO-!s7$PO2SK!,`b=8!-gq$KRO1SK!,`b,!s7%TO2SKU!#HBFg05_WSKV!}F,WQ8<Q!DJp'K3!#7'0SKX!#Hu%KV!}h'IO2SKY!se&Z!s_'YO2!sm,Ay!sS'KO2SK[!+tV5SK\!#}M0!$S='K]!sl%!sB1!#}P;@!#|H'!t,1^f6!-6U$K_Q89f9!s3&`!#K$<!-iP<8R!#J4V69!@:L%f5Q;I!?\m4!s2'!#HIZlQ!@f4c!#R0%!?yu'Ka!#D0~11Q8Z!#i{/SK!#lhC!?ZkJ!#ow$8h!#C53!+=&_!#B_=2`Q7?f5O2Q6MQ;GQ1sf6f3O2Q!?Z0%{Q<S!#@aE!+;~C!#?w/|fN!#av/!5hH/!#?m/B!#?S$!Djv&N!}E$Mp+059p!&@C%7U!?Z/5!151-!#?5Q!15'&p!#W]|!#<8$!#9m$!#8O:KIQ!#8&BKLQKMQKOQ!#6s'KSQ!#6AHQKWQ!#5l+ZQK\QK]QK^QK_Q89QK`Q58Q!#[=%!vj~!vjeO4!#7T+K4!#m~&!$v]/S!#7p,3!#IA%Q28O2SKc!z5,!#bY,!-;C'IuQKc!sw$!%:z<DO2SKdO2SKeQ2DQIX!#C`-f!#>q+eO1SKgQ1SQI!Dk=-KhO2SK!,bf9KeQK!,aw&KgO2QKfQK!,bfK!#Ah'!#C]<lO4SKjQK!,bh&KC!#C]Dh!#>r0kO2SK!D&Z%K!$@E,KkO1SKmO2SKnO2SKo!#A\>KFQKlQK!D&ZTKkQK!D&Z&Km!#C]+QO4SKpQK!D&]:!$HU$SKq!#C]/qO1SKr!#C]%!/-F9KqQK!%?Y&Kr!$@@26oO4SKtQKs!#CZAcO2SKuO1SKv!#A?,u!y&%w!#CZ^!,}'0KxO1SKy!t2-x!t2%z!$@O7P!v5%{O1SK!/,{,K!/,{$K}!#Cc+J;O1SK~!sJ&J>O2SL0!#d`M!#3{-AwQ!#B=%Q!19j&!}g'LO2SL!#{Y+QAyQL1!#yE'!s3+SL!%9|0!s>%QBA!$?'$!ts%L!#z~%L!#z-'!18?%!t9%M!#U=&L3eQL3!$A#0B!$A#=C!$A#;!,gv+!#Cu0!,Ff'L4!$A=:!sI%Q!1?]0L4!u8&4!$AE:D!t$+5eQL5!-UgaE!-U>-QBLfF!1:~0BMQBNQ!1:Z&Q!#Eb2!s%G!$Ai@~O2SL6!$?n'BUQJzO3!1:f4E1O2SL7!$@Z&^Q!$@8$!#G/+JW!s+$!$AT$lQ29!{7$L8Q7T!t++!$A_'!tT2E!yr$!so1YQL7!s:+L6!t[0D}O2!s71|O2SL9!sh3Jy!uO,T!s=,8Q!#l2+!#l<1!y`%!vQ1L6QBW!ua?!$z<$65O!/4K1!%0U$T!v&+:!ue'0!ue5!ss%!yn$;Q!wW/!sq11!sq&<QL9!si2L;!v''{!t,4!sB,z!sB-!t&%L<QJ[!sV5JS!s:6U!s~<u!s~5:!$F_-!sV+8P!s:57SO3!s4'8!we:!wm2!$F?-!#q/IJb!#q//A!#oR15!$D@%AO2O4!sF6AQ8VO4!#qZ9!sa%<O2fA!t17!sD$=O2f7!#qZ/A!sj1!t7+!sV%@O2!sJ%!sX,!#r6AA!#r6$!s}A?!s}'!ti->O2f:!t72!sl;8Y!sC$!+hsK!s=9!1C-K!$GE=5Q;!/&6$3!$G?~!$G?35c!$G?;9T!$G:$b!1DQd!#Q|EJf!#p0&!#tc@f!$#v/!#UbE!wya!$H|'!$JK'!']g%L=O3!x<7\O3QJf!vQ~!vQ,L=!vQHL=!AOo+;A!@4v-!v\E!#yYD!#y+D!#xLa!wH&Z!$MF$L>!#xZO!#Z{D!#xOD!%2S]c!-md$L?Q5!1fH&28O2SL@!x$H!sX&=O2!$L#/!#{Ibb!$Iq/!sr`!$Np%!$Mi'LA!tiaA!#{sO!$K{a!~:+!A/L'f!|>$>!$L-lZQ!$T_-!~iZ!#}q<C!#}q/!zg^!&1O&L@O3SLBQ!CUa&!@@&+!#3i@!{G$LB!z_+!#~x6!s$5!$#2|i3n5__x1!#KS$ni3o!s5$!'/u$oi3p!s5$!$?F$pi3q!s5$!<r[$qi3r!s5$!tU$3ri3s!s5$!t^$3!BFm$N!#L-Y!$N5'6!#QZ'fA!$#J$!$N243!#P5'!sJ$;!sJ-!#OI&f@O2Q1|f@!#QY&!t/'Q1Sf9!1NT$!t6'4O2fB!sj7!sL$|fAQ1Sf<!$@>0!sH$ufAf@!AO9&!th$!&lx$1sQJu!$%~-<!@b;$ufBfC!sd$K!&QJ%f<!$&%$=!$N9-<!$Oy$!F|;&2=f<!tA%!t1$E!$OL%|Q1{!s}%|fF!$Om-F!$Om-E!$&a-DfFO!$Oj-E!s6$!$&g'EO2fS!tW-Q1SfC!#7=%C!uu,fD!uN+D!tx%L!uK$!#iSC!s+w!$'le3n!s+$o!s+$p!s+$q!s+$r!s+$s!s\$!$P_9U!$P;'!#dI'aO2SLD!w+$fa!$+G,52!$+Y3TO!#Wv1!su,!#lA&WO!$Q?,JO!@gL&8K!,%W7!sg$AyQ!tN'<fBfDfEf`p!2;]%4b!$+v&5Hp+05L!$QX'`p+07bp+07cp+07ep+07fp+07gp+07h!#m2%UpB!#m2'!#hh$!$Od$!#h+$!#i-$:!s8%!#g`9ZO!#g`-LE!#g`68NO!$Qe6N!%GN&LEO2O2ei3t3H15!t=$ti3u3H14!s3$u!s+$G!s+$!$Oz$!$R2d!#kxW!%g%~HhQIvQ!#kA,3e!sK$!@k1&HhQI=g05`HQJw!#i++O3ei3v2HipB013vi3w1!s1%wO8!,n2$!$OD%JvO4g05aX!$P;<d!$P;2d!%18&LF!%CT&LGp+02SfQ!$Q:&ffefDp+07!-5S$!#mz,t!sp1!xp%LFp!$WD%Q5;!%B{3A!%G}$!&@|-1Q!%B{4c!%B{:!&A_$!%B{2_!%B{-A!%B{$9!%B{3ZO!%;N0Z!%1z%!'ki$LH!%8T1A!%8T5LH!%4D1Z!#7A$!#;\$!%4D&K5!%34'Iy!%3|0]O2!%B[I[!t|2[!t|&!$t$$LI!t|2B!t|7I!t|2[!t|8d!t|,z!t|1^!t|=!xr7!%IO$IwO2f0QIxQI|!u80_!u8&^!u8%J!u82F!u87J!u82_!u87He!u8+J0!u81b!u8;!u67j!#4t67j!%>s4I}QJ!%=73c!uU&!26D%!u,0c!u,7!#n=,L!%Ae,J5!u91f!u99!u77n!u78n!u75J3QJ!%X}01!%;1'G!%;11g!uN&f!#8B11!t;'J8p!$8>&!#vM&N!%:k71O2O2SLK!#xx,LL!sj%KPQ!%:c$LKO1SLM!#xx,LNO2SLO!#tD9NQKP!#tD&PO2QLLQLN!#vMJLKQL!->R&LMO!%:c>7O4QLO!$=\&g!%:LD!,R?0LPO2SL!%kJ%Ii!#x}+LPO1SLRO2SLSO2SLT!$=\9gQI!0$B&IiO2QLQQLS!#y,SLPQL!%l1&LR!#y,+\O4QL!&O|&KR!#xk'KT!#xc$L!%m%9KR!sI$!wE%T!#xc27:O4QLU!#x`AnO2SLVO!%7h,L!'4?$!#xZ]!Du00LW!t+0WO!%9}:[!z_%X!sU0!$kQ$!$=3<!,Rd$LY!s[0!+l=$!%9zYH!#E+'!$;P1!,Rd=8!,Rd&SL!ww$[!#HF-!#wy0IO!#wy<!/aC%!#wy5!,Sl+QLZ!#wc:J!#wc0L[Q1|QLZ!#w[:!%<[&SL\eQL\!%9z~!%9z[JUO3SL]!#p&&!%75&8PQ!%9K3!#vG+J!$>}&!s_5JzQ!%8\6L^!tP&!s/+!tY+!%9X4J^!#r3+!%9~&7S!%8e'!ta9!%:O3!ta+!%<$4;sO3Q7S!#r?5SL!%9d&L!%9dO!s+$69f;!$AJ$!$dF'!%8v;!$c2,!$dw%c!s,%!%7d~!%7d6JgQ!22zO!#^P:!#o,O!%6x~!$a~'!#^QO!$DU'!#a3D!t`W!#h#%!%6jN!#glM!%6,D!,]5D!%5'D!#gYD!22SD!$c|D!$G[D!#eS<!%1c0!wm9;X!wpH\!#dPC!$dN~!%2=YJqf6!#c#8!%1z0<TQ1sQDq!?wJ&4Q!&[6$!%1l,!?{;$J!E}#%f;O2QJtQ<UQJ!-w\$S!%1b&K!#GM$f=!23'&!#`K$=O2!#`\$!#H9%f<!sU$!$dc$!s7$=!%1'$<O!#`:p!%0}}\!#=f%!s9,31O!%0}1!sJ'!#^q+^O!#^q,Q!$L#$R!%123\!#_2$!%0}%np!,wy%5Yp+07ip+07jp!%1&&np+07o!#^A%!$F{$!%0xO!#Mj,8U!#Mj68U!%0X~!%0X~!%0XR!}#$j!s+$!%0JC!sL$!%0Ci!#^r'LGp,!/1m$!&b,$m!#]0,O3g06LGp!#c|&fp!#d8%2:p!;ug&GfRp+07ap!#db&_p!%x3'p!%xn%!&v~+3Xp!@MM&!-L9$p!C4`&!+aR'7Kp!,D40p!--w$!'y~+f!s9$\p+02Xf6f5fIf!Buw'f!zd$9p+078p!,SV%76p+075fzf{p+!-I+$72p!-m:%1jfpfop+06!s'$np+06m!-ov%!?d-07!1Cz0L`O!#5[$!?dh17e!BrP$!s9-4!#l~%!B9E%46Q;cQ;}QL`!%1D~!%1Db<0Q<1f0QK2p+05<p+07OO!'%P~!'%Pd2!Ezs'!wV-dO2Q;c!wW1B!wW$!Ak/%;dQ!$P{$!$NX$!$M=:KvQ!$LpBKyQKzQK|Q!$KX'K~Q!$KEO!#Q_/!&<R'La!#Qb3!/IJ=8!/IJ9Lb!0PVG!ACTE8U!$=%-f7!#Jr17!ACY,!s?2!s614Q8X!$=7'!/vvE!$,9A!2SF&6HO!Ax_m!0NC/5Q20!~]%c!t5+!0NEh!t5&\!s}+L!AC4~!AC4A9!%'PL!u-+5c!v,2!#F%s!#Ei=!AcB&3!,}V&s!Ac+$4!%&|&!s6$2f5!%&F%<UQG!0Z;$u!ACY$!0N1s!#CJ%!#3{+8!&=4/8!B@~'Q;c!#4I-^O2!Axb2fJfKp!+T5%7O!,},~!,},j!s+$Ki3x4Ec!F5J$3x!A[f02BQ!%#Z$2F!FIQ2Ld!#dL%8Q<2O2!%#D>K;QLdQ<2!#f$J!FNn%]!FI_4oOBO<Q!AXo$!#8\~!#8\OLaQ!#7[F!Br&G6!s648UO4!Dp9E6;!ATi7!s~38W!-uB2!0_zm!ATB$!#6ghL=Q5bQD:!#7[g!AT{,L=!AThN!#7[[Jo!-v6M!AVk/c!B`G6!-vC|1sQ4l!AsO&6Q:X!s0%2!%:P$!$8L,!0^_%DC!2a3$sf5QFV!#74k!B3>&!ARb48@O2O2!&dA-!#7;,4mQ4YQJNfEfGfI!#6w-!$wv-!#6w~!#6w\J!064%Kp+02Jg05dfQFmg05gY!#G$+!+Hk74!+]=%x!+[m<!#O$,!+[m<!;,<'L!>{s;7!4sM,!s`,2!,cg-L`O2SLf!+[`'!#P=3!sN'!>|Y'!+[`3!;,e-!tp4FeO2SLgO2QLf!+[`2!4u;12OQLg!+[`1!#Q`8!#QR+QFhfROSO2fdfMO6Oni3y4SLK!06y$yi3z4HPa!s4%zi3{4HPc!s4%{i3|4SSP!s4%|i3}3EN!s3%}i3~3FR!s3%~i403HI!s3$40i415HAsegpB014!%_w$!#V,21!#V,G1!%_J3423MI3!t#$2i433WM!s3%3!#W[1!t-4i443MU!sS%4!sSE53HC!sS%5!sSC!u0$df<f0f7O!#4V$K!sZ'1!ud:i462m!t-%6!uj7!&Ww$!t$%i472Hw!sR$7!s~+!tZ?e!sx?213Si483Ho!tM%8p!w?0!t#7213Di493HA!sY%9i4:2c!s2%:OCi4;4LOW2!xk$;i4<4SLK!s4%<i4=4HPa!s4%=i4>4HPc!s4%>i4?5HPcln!s5$?i4@6HPcl16!s6$@i4A4SSP!sS%Ai4B3EN!s3%Bi4C3HC!s3%Ci4D3FR!s3%Di4E3Hpq!s3$E!u0$[!uV$l!s+$Y!x9H!zCFF5HinL!tB%!#_E$U!sa$ki4G3Hl2!v9$G!xsCp!|#V1!tb<H3HI!t`%!#`s$<i4I5Hstk!s;%I!tb$Ii4J4Hmi!tp%J!zeEK5HART!sU%!{<>i4L4Hsep!sN$Li4M3H!Cp6$4Mi4N3Hb!wG$4N!wGG2h!sL7!{x,!|lGO3Hwr!tA$O!v~Ci4P3Hq1!sS$P!sSEQ3Hq!s3$4Q!x$H=!s+$<p!:RP$fNfOO8!u<1!se@?!s+$@p+02C!5Et$df@!shO2!~l>i4R2HR!uC$Ri4S4Hk!2}G$4S!u~ET4Hfr!sT%T!u@I!w|EU4Hfc!sz%U!szH<!s+$=p+01Ef0f|f{!v93!t;=V2m!t9%V!v?=!sR'W3!tf'W!sSEX2F!sR%X!sREY2v6!sR$Y!sREZ2v5!sR$Z!sRE[2v4!sR$[!sRE\2v!#7r$\!sRE]2w7!sR$]!sRE^2w!uR%^!sRE_2w!uR%_!sRE`2w!uR%`!sREa2w!uR%a!sREb2w!w~%b!sREc2w!#38$c!sRCpB013A!sxEd2v!tL%d!sREe2v!tL%e!sREf2v!s2$4f!sRA!|Z'i4g5Hpost!s[$!&p|'!#?W:!sFC!s{$>!tI?!#?w$h3Ho!uv%!#~:$@i4i4Hl!u^&i!sg7!t5/i4j5Evsh!sU%j!sUEk4Es!FR&$4k!sTC!t_$x!szEl4Efr!sz%!#=lCi4m3HA!uh%m!vc+!sS<n3Σ!t$%n!xaEo2!#4[%oi4p3s!>Y=$4!Ck2$]O|pB212[!#>u$!+7AG!6$C-0Q9KQ9gO9SLhp,5GBIND!sG84!G@YALhp+03I!,zD%e!sR@!D+G$Mp!CA:&LO3!sc0i4q3Ho!u]%qpB!#FN5!#yn13D!v'$[f!#JU$!#I'$[i4r3Hm!sm%ri4s2c!s2%!$ix$\O>i4t4HPhipB214ti4u3HUT!s3$u!tD%i4v3FP!s\%v!wo2!&,Y44w3FP!}S%w!sS?!#Cf$x5HPin'!t=$xi4y2EP!s2$yi4z4Hpl!sO$4zi4{4U16!sN%{i4|3HcM!s3$|i4}3Hs!s3%}i4~3LOS!s3$~i502W!sg$50i513LOW!s3$1i522LO!s2$2i534U16!sM%3i543UT!s3%4i554LR!s4&5i564STK!s4%6i572Eu!s2$7i584E176!s4$8pB0153!s+$!#NP2!$#4755!vqD594LOW!s4$59!sTC!sL$6!w@D5:3Hlk!sS$:i5;4Evsh!s4$;!u'Ci5<3Es!}/$5<!sSE=3Efr!sS$=!u_E>3Hbd!sS$>!sSE?3Hcf!sS$?!sSE@3Hcl!sS$@!sSEA2H!sR%A!sREB4Hst'!sT$B!sTEC4HART!sT$C!sTED2MI!sR$D!sREE3H!w-&E!sSEF4Henv!sT$F!yAEG3Lcw!sS$Gi5H5Lc!#M&%5H!xmEI6Labove!sV$I!sVEJ5Lmono!sU$J!sUEK6Ltrans!sV$K!sVEL5Lref!xK%L!sUEM4Lloc!sT$M!sTEN4Lpo!v8%N!sTEO5Lpu!}'&O!wyEP4Lown!sT$P!sTEQ5Lperm!sU$Q!sUER5Ls!xC'R!sUES4Lst!#3C$S!sTET3Lmi!sS$T!z&EU2HA!sR$Ui5V3H!E<\$5Vi5W4Hfd!y-%Wi5X3Hf!w^%Xi5Y3Hl!{3%Yi5Z3Hc!{n%Z!tO$Gi5[4Hrej!s:$[i5\3Hp!v7%\i5]4AOFF!s4$]i5^4HAl!t2%^i5_4HA!$~|$5_i5`3HA!uI$5`i5a4HinL!s4$ai5b3H!&BM$5bi5c3HP!#8S$ci5d3HP2!s3$di5e3H!#<4$5ei5f4HPi!x=%fi5g4HP!#4M%gi5h3SL!#7n$hi5i3HPa!s3$ii5j3HP!um%ji5k3SSP!s3$ki5l2EN!s2$li5m2HC!s2$mi5n2FR!s2$ni5o2H!#3U$!D,M${!s+$|i5p2!#6F%pi5q3PM!t0%q!sE$}!s+$~pB013!uu$31i5r2s5!sJ$ri5s2s4!s2$si5t2!,3p$5t!sP$!up$3!%'3$!>vB%!s+$!%&p$!%&g$8i5u2!E8C$5!#?V$9!s+$:!s+$;i5v2r!uu%vi5w2k!ug%wi5x2f!s2%xi5y1J!s1$yi5z3k!tF%5zi5{3k2!tk%{i5|3k!x<&|i5}2k!wk%}i5~2j!xG%!u\$2fi602!#JH$60i612Σ!s2$!tr$2Ti622!yV%62i634pat!}z$63o").
Qed.

Lemma goF_head : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  (forall pm p Σ st cf1, parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
     goAt_sq path pm p Σ st (cfg_model cf) cf1 -> implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf1) ->
  implMA bsegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo EN0 SSP0
    CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA REST.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof ENV0 as (Henv0 & _ & Hlive0 & Hcl0 & Hcf0 & Hbd0).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI0.
  pose proof (af_sp0_win RT AF Σ0 m0 HART0) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW0; lia).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ0)) by exact (Hcf0 _ HPin).
  pose proof (af_frames_range RT AF Σ0 m0 fP kP HART0 HPin') as (FP0 & FP1 & _).
  pose proof (af_sp0_range RT AF Σ0 m0 HART0) as S0R. pose proof (goS_fs_pos kP) as FSP.
  assert (HPr : 0 < P < 2 ^ 63) by (unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  unfold gzopen, gz_open. rewrite GBIND.
  (* gzopen's entry to malloc(248)'s call *)
  eapply (goF_evt_eq _ _ _ Σ0 PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ0 PMc _ cf HA). }
  { intros ms <-. pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos0 & HMtop0).
    eapply goA_w0; try eassumption.
    all: try exact (af_client_consts RT AF Σ0 m0 HART0).
    all: unfold USTACK_TOP, zlen in *; lia. }
  intros ms1 c1 Hm0 HA1.
  destruct Hm0 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m1 & j0 & j8 & j16 & j24
                   & j32 & j40 & j48 & j56 & j64 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
  replace (usp - 176) with (usp + -176) in MU1 by lia.
  assert (HART1 : ART RT Σ0 m1).
  { apply (af_frame RT AF Σ0 m0 m1 (usp + -176) HART0); [unfold STACK_WIN in *; lia| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (goI_init addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP m1 ENV0 MU1 WM1 MI1
                HART1 ST1 ltac:(lia)) as HI1.
  (* malloc(248) *)
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply goF_callAu0k.
  1: exact (Hmalloc [] GZ_STATE_SIZE ltac:(unfold GZ_STATE_SIZE; lia) ltac:(cbn; lia)).
  17: exact HA1.
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ s0st mo tr r mo' Hp).
  - destruct CHAIN as (ras & Hin & Huw0). exists ras. split.
    + replace (bv_unsigned (wz GOA_M1)) with GOA_RA1 by (vm_compute; reflexivity). exact Hin.
    + rewrite E176. apply (goS_uw_lower ras m1 usp); [| lia | lia].
      apply (goS_uw_keep ras m0 m1 usp); [exact Huw0| lia|]. intros a Ha. apply MU1. cbn [outside].
      split; [lia| exact I].
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. pose proof (Hstk_c CMalloc). lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC0.
  - exact (pin_fdfs_only PMc _ Hfd).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART1.
  - split; [rewrite E176; exact ST1|]. split; [exact LOW0|]. split; [rewrite E176; unfold RT_STACK; lia|].
    split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176. lia.
  - lia.
  - pose proof CRB0. pose proof Hcr2. unfold GZ_STATE_SIZE. change (mcost 248) with 134217728.
    change (mcost 1) with 134217728 in *. lia.
  - pose proof LVB0. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (p & -> & -> & Hp0 & Hp1 & Hwr & (bs & Hbl & Hbs) & _).
    unfold GZ_STATE_SIZE in *.
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_M1) in HAe by (unfold GOA_M1; lia).
    cbn [app] in Henv2, Hlk1.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ0 Σ1 s0st st1
                  m1 m2 [] HI1 Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    set (A := addr p) in *.
    pose proof Henv2 as (Henv2' & _ & Hl2 & _).
    assert (HinL : In (A, 248) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    pose proof (Halign _ _ _ _ _ _ _ Henv2') as Hal. cbn [fp_of map fst] in Hal. inversion Hal as [|? ? HA16 _].
    cbn [fst] in HA16.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (HA0 & HAe' & _).
    assert (HAlo : A + 248 <= lo) by (rewrite Esp1 in HAe'; lia).
    pose proof (AOFF_ALL Σ1 m2 A 248 HART2 HinL) as AOFF.
    assert (FR2 : rw_cells bsegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells bsegs m2 A [CB 248 bs]).
    { split; [split|].
      - cbn. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
      - cbn [cells_size csize Nat.add]. exact Hwr. }
    (* the mode string at malloc's return *)
    destruct HMc as [HMb HMr].
    pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos & HMtop).
    assert (HMh : Mo + zlen mode + 1 < 2 ^ 47).
    { pose proof RNGM as RNGM'.
      destruct RNGM' as [(p0 & k0 & Hp0' & H1 & H2) | [(f0 & k0 & Hf0 & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
      - pose proof (af_live_range RT AF Σ0 m0 _ _ HART0 Hp0') as (_ & P1 & _).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - pose proof (af_frames_range RT AF Σ0 m0 _ _ HART0 Hf0) as (_ & P1 & _). pose proof (goS_fs_pos k0).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - unfold USTACK_TOP in *; lia.
      - unfold SEGTOP_A in *; lia. }
    assert (Hzm : 0 <= zlen mode) by (unfold zlen; lia).
    assert (HMb1 : bytes_at bsegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport bsegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at bsegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree bsegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc bsegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc bsegs m2 Mo (zlen mode + 1)).
    { pose proof (bs_stack_after RT AF Σ0 Σ1 m1 m2 (usp + -176) [(Mo, zlen mode + 1)] HART1 HART2 Esp1 Evsh1
                    ltac:(unfold STACK_WIN in *; lia) ltac:(constructor; [cbn; lia| constructor])
                    ltac:(constructor; [intros _; split; [exact HMa1| exact RNGM]| constructor])) as HBs.
      inversion HBs as [|? ? H1 _]. exact (proj1 (H1 ltac:(lia))). }
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1; exact LOW0).
    (* malloc's return through the mode to the free of the state or strlen's call *)
    eapply (goF_evt_eq _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_head; eassumption. }
    intros ms3 c3 Hhp HA3. cbv beta iota.
    (* the world after the head's stores into the frame and the state block *)
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono bsegs m2 m' -> mem_inv bsegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr bsegs m' P path /\ acc bsegs m' P (zlen path + 1) /\ goS_slk m' P path).
    { intros m' MU' WM' MI'.
      assert (HPhi : P + zlen path + 1 <= lo) by lia.
      assert (HPin1 : In (fP, kP) (rt_frames RT Σ1)) by (rewrite Efr1; exact HPin').
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 HPin1) as (_ & _ & _ & FPL).
      pose proof (FPL A 248 HinL) as FPA.
      assert (Hzp : 0 <= zlen path) by (unfold zlen; lia).
      assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
      assert (SH1 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp + -176, usp)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (SH2 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp - 176, usp); (A, A + 248)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      destruct HPc as [HPb HPrc].
      assert (HPb1 : bytes_at bsegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport bsegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at bsegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree bsegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc bsegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc bsegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells bsegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport bsegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport bsegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells bsegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport bsegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport bsegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport bsegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
        split; [lia|]. split; [lia| exact I].
      - split; [apply (goH_acc_tr _ m2 m' _ _ HPa2 MU'); intros i Hi; apply SH2; lia|].
        pose proof (goS_slk_of m0 P path SLK0) as SL0.
        pose proof (goS_slk_munch _ m0 m1 P path SL0 MU1 HP8 HPL ltac:(cbn [disjoint_from]; split; [lia| exact I]))
          as SL1.
        pose proof (goS_slk_frame s0st st1 m1 m2 (wz (usp + -176)) [] P path SL1 Hfr2
                      (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia))
                      (fun _ _ => I) HP8 HPL) as SL2.
        exact (goS_slk_munch _ m2 m' P path SL2 MU' HP8 HPL
                 ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])). }
    destruct Hhp as (j0' & Hhp). destruct (parse_mode mode mode0) as [pm|] eqn:Ep.
    + destruct (goA_rej pm) eqn:Erej; cbv iota in Hhp |- *.
      * (* a mode gz_open rejects: the free of the state, NULL *)
        unfold goA_rej in Erej. destruct (pm_mode pm =? GZ_NONE) eqn:E1; cbv iota.
        2: (destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)) eqn:E2; cbv iota;
            [| rewrite ?E1, ?E2 in Erej; cbn [orb] in Erej; rewrite Erej; cbv iota]).
        all: destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                              & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                              & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
        all: destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
        all: apply (goS_toA 0).
        all: apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
                      s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
          [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
          | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
          | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
      * (* a mode gz_open opens with: strlen's call, handed to REST *)
        unfold goA_rej in Erej. apply orb_false_elim in Erej as [E1 E2].
        apply orb_false_elim in E1 as [E1a E1b].
        rewrite E1a, E1b, E2. cbv iota.
        refine (REST pm p Σ1 st1 c3 eq_refl ltac:(unfold goA_rej; rewrite E1a, E1b, E2; reflexivity) _).
        destruct Hhp as (ra & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s5' & s7' & s9' & s10' & t3' & t4'
                         & t5' & t6' & m3 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & FR3 & CL3 & ST3 & MU3 & WM3
                         & MI3).
        destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & SSP3 & HPc3 & HPa3 & SLK3).
        destruct (asta_unpin RT Σ0 PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
        destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
        exists ra, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', s5', s7', s9', s10', t3', t4', t5', t6', F2, fc2, m3,
          j0', k8, k16, k24, k32, b0, b1, b2, b3, b4, b4b, b5, (pin (fun _ => True) (cfg_model c2)).
        split; [exact HA3|].
        split; [exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))|].
        split; [exact (pin_mat_stable (fun _ => True) _ mat_stable_true)|].
        split; [exact Hfc2|].
        split; [exact (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho1 Ho2) Ho3)|].
        split; [exact HI3|].
        split; [exact HA0|]. split; [exact HA16|]. split; [exact HAlo|]. split; [exact AOFF|].
        split; [exact FR3|]. split; [exact CL3|]. split; [exact EN3|]. split; [exact SSP3|]. split; [exact HPc3|].
        split; [exact HPa3|]. split; [exact SLK3|].
        split; [exact (Hclframe c s0st st1 m1 m2 (wz (usp + -176)) [] P 16 Hfr2
                         (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia)))|].
        split; [first [exact Ecr1| lia]| exact Hlv1].
    + (* an unparsable mode: the free of the state, NULL *)
      cbv iota.
      destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                       & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                       & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
      destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
      apply (goS_toA 0).
      apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
               s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
        [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
        | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
        | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
Qed.

Lemma goF_rest : forall (path mode : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (cf0 cf1 : config)
    (fP : Z) (kP : nat),
  zlen path < 16 -> In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 ->
  parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
  goAt_sq path pm p Σ st (cfg_model cf0) cf1 ->
  implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf1.
Proof.
  intros path mode pm p Σ st cf0 cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5 & s7 & s9 & s10 & t3 & t4 & t5 & t6 & F1 & fc1 & m1 &
     j0 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & PMc1 & HA & Hfdo & Hms & Hfc & Ho & HI & HA0 & HA16 & HAlo & AOFF
     & FR & HCc & EN & SSP & HPc & HPa & SLK & HPcl & Hcr & Hlv).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  pose proof (Hstk_c CStrlen) as HsS. pose proof (Hcstk CStrlen) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  assert (HinL : In (addr p, 248) (rt_live RT Σ)) by (inversion Hl; assumption).
  destruct (goK_cells_full m1 (addr p) _ _ _ _ _ _ _ _ _ _ _ HCc) as [J HC].
  assert (Hpm : goA_pm_ok pm)
    by exact (goA_parse_ok mode mode0 pm Ep ltac:(split; [left; reflexivity| left; reflexivity])).
  assert (Hlv0 : goS_lvl_ok pm) by exact (goS_lvl_parse mode mode0 pm Ep goS_lvl_mode0).
  (* the jal to strlen *)
  eapply (goF_evt_eq _ _ _ Σ PMc1 (cfg_model cf1)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc1 _ cf1 HA). }
  { intros ms <-. apply goA_w4s. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc1 (cfg_model cf1) _ c1 HA1) as [_ Ho1].
  apply (goF_ret_unbind (zlen path) (fun _ => goM_k path p pm)).
  replace 0x47384 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  1: exact (goS_cc_retv _ _ _ _ _ _ _ _ _ _ _ _ _ (Hstrlen [(p, GZ_STATE_SIZE)] P fP kP path ltac:(lia))).
  15: exact HA1.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m1 P path SLK)| reflexivity].
  - apply Forall_cons; [| apply Forall_nil]. intros _.
    split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc1 _ Hfdo).
  - exact (pin_mat_stable PMc1 _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - change (mcost 248) with (mcost 1) in Hcr. pose proof CRB0. pose proof Hcr2.
    assert (0 <= mcost 1) by (unfold mcost; cbn; lia). lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (-> & ->).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RS) in HAe by (unfold GOA_RS; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m1 m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st' m1 m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin
                 ltac:(pose proof (af_frames_range RT AF Σ m1 fP kP HART HPin') as (? & _); lia) HP1 ltac:(lia)
                 (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st' m1 m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2; assumption).
    exact (goF_m2 path pm p Σ' st' m2 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPa2 SLK2 HPcl2 HPin HP1 HP2 HP8 HPL
             HinL2 HA0 HA16 HAlo AOFF Hpm Erej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ' _ _ cf' HAe)).
Qed.

Lemma goF_main : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  implMA bsegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo
    EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA.
  apply (goF_head path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0
           HMc HMo EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA).
  intros pm p Σ st cf1 Ep Erej Hsq. exact (goF_rest path mode pm p Σ st cf cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej Hsq).
Qed.

End Entry.

(** gzopen's entry on the ASan image. *)
Hypothesis Hpc_go : pc_of FGzopen = GOA.

(** ** gzopen_okAW *)
Theorem gzopen_okAW : gzopen_stmtAW gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzopen_stmtAW, call_contract_AWe.
  intros path mode P Mo fP kP HPL HML ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HE Hpre HS0 CHAIN HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  destruct Hpre as (-> & -> & HPc & HPcl & HPin & HP1 & HP2 & HP8 & SLK & HMc & HMo & EN & SSP).
  assert (Hsp' : exists usp, sp = wz usp /\ bv_unsigned sp = usp)
    by (exists (bv_unsigned sp); split; [symmetry; apply Z_to_bv_bv_unsigned| reflexivity]).
  destruct Hsp' as (usp & -> & Eu). rewrite Eu in HS0, CHAIN, Hlo, Hsp, Hceil, HMo.
  pose proof Hcall as (STK0 & LOW0 & LRT0 & UT0 & U160). rewrite Eu in STK0, LRT0, UT0, U160.
  pose proof (af_sp0_range RT AF Σ m HART) as S0R.
  assert (USP : 176 <= usp < 2 ^ 63) by (unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  pose proof HE as (_ & HTP & _).
  inversion HB as [|x l HBP HB2]. inversion HB2 as [|x' l' HBM _].
  destruct (HBP ltac:(unfold zlen; lia)) as [ACCP _]. destruct (HBM ltac:(unfold zlen; lia)) as [ACCM RNGM].
  rewrite Hpc_go in HA.
  exact (goS_main c s m Σ usp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp P F fc HE HTP Hlo Hsp Hfc Hcall Hceil
           Hfk Hcr Hlv USP UT0 path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1
           HP2 HP8 SLK HMc HMo EN SSP CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART HA).
Qed.

Theorem gzopen_okA : gzopen_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzopen_stmtA, call_contract_Ae.
  intros path mode P Mo fP kP HPL HML ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HE Hpre HS0 CHAIN HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  destruct Hpre as (-> & -> & HPc & HPcl & HPin & HP1 & HP2 & HP8 & SLK & HMc & HMo & EN & SSP).
  assert (Hsp' : exists usp, sp = wz usp /\ bv_unsigned sp = usp)
    by (exists (bv_unsigned sp); split; [symmetry; apply Z_to_bv_bv_unsigned| reflexivity]).
  destruct Hsp' as (usp & -> & Eu). rewrite Eu in HS0, CHAIN, Hlo, Hsp, Hceil, HMo.
  pose proof Hcall as (STK0 & LOW0 & LRT0 & UT0 & U160). rewrite Eu in STK0, LRT0, UT0, U160.
  pose proof (af_sp0_range RT AF Σ m HART) as S0R.
  assert (USP : 176 <= usp < 2 ^ 63) by (unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  pose proof HE as (_ & HTP & _).
  inversion HB as [|x l HBP HB2]. inversion HB2 as [|x' l' HBM _].
  destruct (HBP ltac:(unfold zlen; lia)) as [ACCP _]. destruct (HBM ltac:(unfold zlen; lia)) as [ACCM RNGM].
  rewrite Hpc_go in HA.
  exact (goF_main c s m Σ usp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp P F fc HE HTP Hlo Hsp Hfc Hcall Hceil
           Hfk Hcr Hlv USP UT0 path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1
           HP2 HP8 SLK HMc HMo EN SSP CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART HA).
Qed.

End GoS.
