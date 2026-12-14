(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzskipB — [BSkipStmtB.gz_skip_stmtB] on gzio's both image (zlib 1.4)

    gz_skip's loop is a fuel induction at its head [GSK_L] over [Gz.GzRead.gz_skip_loop]:
    - bytes in out: [gz_skip_have] ([PGzskipBW.gsk_have_done] / [gsk_have_more]): skip now 0 returns 0, else the
      head again with out empty;
    - out empty at the end of the input ([gz_er]: avail_in = 0): skip := 0, past := 1, return 0, after
      gz_error(state, Z_BUF_ERROR, "unexpected end of file") inside a gzip member with err = Z_OK, by its contract;
    - out empty, eof clear: gz_fetch by its contract ([PGzfetchB.gz_fetch_stmtAE]; once on the empty file: it keeps
      out empty, and its 0 comes with eof set), then -1 returns -1, and 0 goes to the skip test (skip is kept, so to
      the head, now at the end of the input).
    The section's budget: gz_skip's frame (144 bytes) above gz_fetch's and gz_error's stacks; one gz_fetch and one
    gz_error at most. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require PFetch PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB GzReadKitB WalkB KitB GzSkipKitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzfetchB PGzlookB PGzavailB PGzdecompB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require KitBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import BSkipStmtB PGzskipBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzskipB () := KReplay.lz_vm "#%T|K47Corelib4Init5Logic2eq01I!s@+7Numbers7BinNums1Z00K!sD?2!sD=8positive01!sKG!spH3I!u;;0C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDe!s_$en!swoBmsg_unexpected_eofC!u]78eq_ind_r!tKe3GzB?GzLibContractsB7ro_litA!t+e4GzBS9PGzskipBW8GSK_EMSG!z@83and01!x+<2leI!s]<0!tze1B8RT_iface8SEGTOP_A!s|p3rtsI45stdpp9bitvector;definitions2bv!|t@N02!uy29Datatypes6option!v$r3ART!swfA6Shadow3acc!zrfLib6ImageA5bsegsC4!yJ&9micromega;ZifyClasses7rew_iff!yU3Peano2le00K!}{g;Gz!|R+5gz_fn0R!t#{6!#72?1!#3<13Nat3add!|j<6of_nat!vfB9and_morph!sOB5mkrel!zi<3nat!#7M44Znat5Nat2Z6inj_le!t4B6eq_if!#5x9iff_refl!sjCmkapp2!tZ+5!tY$8!y0$Na!vW<!tz-7inj_!sIA9is_nonnegK!v1;4list01I!t|5:ZM!u/,!t$$!y]$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#91-!sF81!t@A=!t@0C!y7<4find!vgE3!#:#o;af_acc_lits!u},5Lists7ListDef6Forall!|%?prod00C!#4H;fst!sC=snd!#?MpACC_LITS!#4q73iff!wK+!u_%4List2In!sV,7!#7A&MorphismsDiff_impl_subrelation!sn7=!vL%_f!s,$K!vQA1!#JR8or!#H|-!#4672!s`<1!#>Hh3Mem7mem_inv!sxm8bytes_at!#IVg5GzRel8gz_!s}$!yy=app!#G#=t!uVm;ro_!uY+!~&5!#;j-;!#Au%_rev!x[<3nat!xz>!sE$!#IR<3pow!tTB3inj!sI68ZifyInst7Inj_Z_Z!#@%D!w&?>pow_po!#=F&!#K774True!#Pu=:pow!sf9!v-,:comparison!sp>7!sL%e!#6kD7!yi<6length!yPi5Image@!yR+b!#:6$!t'o:!t',K!#86A2!#@5E5!#=eH5!t:C1C!#I@r3gzf!s{h!#V;%6g_self!}9<!#P/&1I!tCn4gzst!#Q&f!#5{'7gzf_relC!#MPvok!w8o=GZ_STATE_SIZE!#53<subC!#UN?;bv_unsigne!#?Hp:USTACK_TOP!#Ob<modulo!tFp6rt_sp!#W1p9!uA%WIN!#BcpRT_!t$$!s|p7call!z,h3Lib5Frame3stk!y4qaf_sp0_win!s~p<!s~&range!xrqrt_frames!v#qFRAMES_MAX!xtqrt_liv!#Wo69SatDivModCZ_mod!#>o%!#U~'!sW4!#U^:2!#;#C5Psatz06!sOK2!tLN1!#Vd?3!sD@!#=UF8!#A1D2!#;8C2!skE4I4ELinuxProcessSemantics?!s<25State5Model00C!s\:5Riscv7Prelude5bvmap!t0K3Run6config00C;!zMc4GzBS8!#kI&4Main5Paths5sk!#MHk5RzCPS:mat_stabl!~Tq4AST!#kQe3GzB5WalkB3pin!wUK>!x9$!sE+=machine_state!#A0f3Lib6M!ym$2MS!#9#omkR!#?_@7Z_to_bv!#gt?3!#>y<shift!#t4e!#m7+SHB!sue!#s}15GSK_L!s}e6Common8PropExec7seg_rom!t$e!#I<,x_have!syo3g_x!#\P8not!t7o5g_eofI!#[6:0!t:rhow!sxo4GZIP!v,srr!tqpZ_OK!#3$h2FP4frm!#9W~8sk_facts!#7agA6ImplMA6i!s,$I!#5~hNodes4nod!#7qhGzB<!#Q%,B4obsF!#4~eSpec5Monad4mre!}kp8set_pas!s{p:set_skip14!yw~3skQ!u+h9GzEnvLaws8env_laws!s~r;law_!#hsk!t%07law_!#P%g!s}0=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xush!x/wpo!w&s?law!#S3$_local!t,r>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|Tj!#;]35env!$;cf!#f`2ow!#dog!t~48ERRNO_IV!t&fLib4Step8rw_cell!{Af!#L]19gsk!z=%!v%hR?GzRead!#jg/e!#FVo6g_mod!#Lco7GZ_READ!uyzrd!#f[g!#jQ1v!#9Rf!#d]1credit!{{v9live_keep!#Ci}6skf!#Shg!#Hi4TP_A!$/>64incl!#S676!$MM$!ue~6sk_sp'!t0~7sk_stkf!u;~6sk_!$CE4!$Sg&x!#x|o:head!#6Fj!s|+;GZ_OFF_STRM!s}n7zs_hea!$VBo5s_ain!#73qst!#Hhi!un%9gz_field!wjo6gz_me!tuszsta!#JWi!s{%<ivs_disjoin!$8Zn5gz_fp!xfr!#U]r6g_ski!ttp4LO!#^Af!#XN,g_direc!uotiz!#@_o6x_next!$,<<mul!u9rwan!v4p4g_f!#5So;Z_MEM_ERROR!s~o<Z_DATA!t#u;Z_BUF!s~%!$6Eq_z!#k#p3s_zK!tqt1!syu3!ulh!#PV-6msg!$89q6b_data!syo5g_ou!#4drjun!unp7g_again!#4e<opp!x/t7PO!$1Ci!w5-x_pos!z&uin_i!#6ep7g_star!szsleve!#9Xo:g_strategy!tyrrese!#=fseek!{+=eqb!t>ps_n!~;ss_a!syr4g_!#KAi!$X-%ou!$;6%!x%qpath!#QD75False!$c~3!$TU-1!#U`79!s_$_ind!sE87f_equ!#k9i!$[B+!#cei!$MA-!#QFl!tu&msg_addr!tuopad0_!#y@~s5skpos!#Ym~sk!sG$!v5e3Lib4Exec3evt!v1~5sk!$#Pg!t~+8evt!#p|i!$;9,6ret_p!$~Si!$;=$5munch!sxpw!uni!#lW1;gsk_end_re!#O~<7div_mo!$}R<3div!sC<=mod_pos_boundK!$bmF2!vXi9LiaTuning9zify_done!$KHJ4!$I#=3Pol!$K=7!$JY27!$a0H!$xaE5!t<F6!smE6!smF3K!#eL:1!{7o7outsid!#^gn5fp_o!$cWe3GzP6GzCall;!tt&!#a^h3GzR8GzR!uw$<in_gzfp_self!vxo6sub!#`gg1B6ZA_kit<ART_of_!#5+i!s~,w!#~d%con!$YEp=!$$k&tatic!t%p7in!#E8i!#ve-in_f!#|_i!s}-@!s}+_shad!$F+f!x'+;!x''nil!#?'};!#ri$_m!$/+g3GzB:GzSkipKitB>sk_past!#mrk!t-2@sk!$?j%!t0&!#`@n5gzbuf00!szo6gzstrm!$M?smsg!#87m7gz!}9j!wv2:!x~'!$jUg!t&1<!xz,!t+v!u0+er!u0~_er!#eTqst01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpcf : pc_of FGz_fetch = GSK_FETCH.
Hypothesis Hpce : pc_of FGz_error = GSK_ERR.
Variable skip_stack : Z.
Hypothesis Hstk : 144 + RT_STACK <= skip_stack /\ 144 + stack_of FGz_fetch <= skip_stack
                  /\ 144 + stack_of FGz_error <= skip_stack.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** gz_skip's own budget: gz_fetch once and gz_error once at most. *)
Variables (skip_fk : nat) (skip_cr : Z) (skip_lv : nat).
Hypothesis Hres : (fk_of FGz_fetch <= skip_fk)%nat /\ (fk_of FGz_error <= skip_fk)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error /\ cr_of FGz_fetch + cr_of FGz_error <= skip_cr
                  /\ (lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FETCHAE :
  PGzfetchB.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.
(** errno's cell at every env (GzB/GzErrno14B). *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).
Local Notation rlive := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation sres := (skip_res addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** The loop's model steps with the stops as [mret] (the walks' last stretch, [implMA_ret_evt]). *)
Lemma skm_have : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) <> 0 ->
  (g_skip (gz_skip_have g) = 0 -> implMA (mret (gz_skip_have g, 0)) s Q c) ->
  (g_skip (gz_skip_have g) <> 0 -> implMA (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q c) ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh H0 H1. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gret gops gret_mret nstep). cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0) eqn:E.
  - rewrite gret_mret. apply H0. apply Z.eqb_eq. exact E.
  - apply H1. apply Z.eqb_neq. exact E.
Qed.

Lemma skm_eof : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) = 0 -> g_eof g <> 0 ->
  s_ain (g_strm g) = 0 ->
  implMA (if (g_how g =? GZIP) && (g_err g =? Z_OK)
          then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof) else gret gops g) s
    (fun g' s' c' => implMA (mret (set_past 1 (set_skip14 0 g'), 0)) s' Q c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb].
  apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros g' s' c' H'. cbv beta.
  apply (sk_gret gops gret_mret nstep). cbv beta iota. rewrite gret_mret. exact H'.
Qed.

Lemma skm_fetch : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then implMA (mret (fst r, -1)) s' Q c'
                    else if g_skip (fst r) =? 0 then implMA (mret (fst r, 0)) s' Q c'
                    else implMA (gz_skip_loop gops gfuel n (fst r)) s' Q c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb Z.eqb].
  apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros [ga ra] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota.
  destruct ((ra =? -1) && (x_have (g_x ga) =? 0)).
  - apply (sk_gret gops gret_mret nstep). cbv beta iota. rewrite gret_mret. exact H'.
  - apply (sk_gret gops gret_mret nstep). cbv beta iota.
    destruct (g_skip ga =? 0); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** "unexpected end of file" (0x22d00): a literal the runtime keeps addressable, with one 0 byte of rodata after
    its NUL (PGzungetcOkB's [uA_elit] .. [uA_emsg_cstr] at gz_skip's message). *)
Lemma sk_elit : ro_litA RT GSK_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzskipB ()) [] "#$P$p%1p%2p%3p%4p%5p'2g0000S10g000JS11g000hS12g001FS13Q!s%$g001kS14g002PS15O1O1S16O1S17!s2%8O2g0035S19Q!sl$3OS1:g003l!s6%5=O2Q12Q!sc$2S1;Q18O3g006\Q11Q18!sM%7:S1<p,2RTg008XS1=f0O3i201zpB0120g00:2S1>g00:MS1?!sz$4!s%R!u7&@O1S1AO1S1B!s7%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1!s$'S1J!tG@3!s+'!s/+!t5$KO1S1L!sg%MO1S1NO1S1O!s~,!t-,PO2S1Qg00:iS1RQ1?Q1:Q1PQ18O2S1Sg00;DO2S1Tg00<ZS1U!vS$O1g00=kS1Vg00>NS1WQ1CO1!s=$>lQ1VQ1W!tZ$O1O1pB1!xk$Xg00?N!sf$f1f0O3S1Yg00@_S1Zg00AnS1[f1!tK&4!s\%i211mpB1121i222Σ!s2$2S1\!xw$CAQ1Rg00ChS1]p,5fk_ofg00DBS1^O1p,7skip_fkO2S1_Q1RQ!sM0E[S1`!sM3a!sM$?g00G4S1bp,5cr_ofQ1^!yh%c!sF%Q!sA/`!sA%d!sA':!s\0!sN2!t='crO2S1eQ1]g00GRp,5lv!sY-!s3&!t%&f!s\'lvO2S1gO2S1hO2S1iO2S1jO2S1kO2!u1,iS1l!u`'!u1%1S1mQ1l!uc-!t#$n!u&'!sU-`!sU%o!sU6p!sU$!uz%!ue%e!yK'l!u80O1S1q!s;0!s|&!ul$s!t%-lv!t%%tO2S1uO2S1!uY$wO2S1xO2S1yg00HIS1zQ1_Q1kQ1nQ1xg00I2S1{g00IWS1|!~<$]Q1l!uw%J6S1}!uw0Q1mQ10!sM$m!wK,fk!u[2!sJ'!up4~O<Q1zQ1aQ1jQ1pQ1wQ1{Q!tG1Q!tB/`O1Q1o!sv'o!tB@!t''cQ1i!s+$vg00JXS20!s4$cQ10p-0Q1cO2Q19!s1%Q1cO3eO3!s_$dQ1h!s+$uQ20!s/$d!sZ'd!sZ,dQ1d!sZ,eQ1g!s+$tg00K>Q1eO1!uJ8Q1fQ1sg00K\!sC$|!sI'1!#6L$LB!sQ$!s%%:g00Lb!xz0Q1q!u}'qO2!y$0Q1r!sA'rO2OB!y',!y82!w^4!yM%O<O6!s$'p,4HresO4S21Q!yL$MES22!w01?Q1b!xL523Q22!z~324!sU'qO2S25!sI%!|a026!sI'mO2S27Q!t=,!u'%!t=2!{R&28!t=0!|$%29!sU'rO2S2:!t=0!sI&;!sI'oO2S2<g00MjS2=g00NJS2>O1g00O6S2?Q!s3'VS2@Q1!#7A$P4S2A!s3+RS2Bg00Q6S2C!s;'QaS2Dg00R@S2EQ2Eg00R`S2Fg00S@S2G!x^%SkS2H!wT$JO2g00TNS2IQ!s9&PO2S2JO4g00U5S2KO7g00UUQ!t3&Q2FO2S2Lg00V7f0f2Q10g00ViS2Mg00WIS2N!zo$Q!s6%if0f2O2Q2NO3dg00XU!t4$bf1O3O4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1Qf0i267__arith!s<$6i275cstr4!s5$7i28!s5$3!s5$8i29!s5$2!s5$9i2:!s5$1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<i2=5Hres!sC%=Q1>Q1TQ1\Q!za$Q!z\223Q24Q25Q26Q!yc528Q29Q2:Q2;Q2<Q2=!xS$Q!x[&Q!xV&Q!xQ&Q2B!w:,DQ!x=$Q2FQ!x3'Y4Q11Q2J!w~'8O2O3Q!x6,!#@~I3!#?f,4!s/-!s2%!#A8$2PO1S2QO1!s$IS2RO2O4Q2KO7Q2LQ2O!xJ%!x>%!x5'?Q1SQ2RO2f!vz%6!x%%!wx%!wo%!wf%!w]%!wU%!wL'TeQ!#@Y'Q1XQ1Yg00YW!s8$p,2AFf2f1f0O5g00[0S2Sg00[Q!#5G$O2S2TQ2TQ1ZQ1[f2g00\!#5b%f0O3S2Ug00\N!s8/VO4i2>1rpB012>g00\kS2WO3g00^AQ2SQ!sw/3Q2UQ2VO4!sT%S2XQ2WO3Q2Tg00^ZS2YQ2Tf0!s;$S2Z!s_,5!s_1f!#BZ'i2?1xpB112?S2[!}i$_1!tE34!sd1!tB'Q!t0/6!t0;!t'%!#Gj$@5lemma!sI$@g00_b!sm$!u<%f0O2Q2[f0g00`DS2\!#9>&!#C|$S2]g00`dS2^!~a$TQ!sH,2!z::4!z@1!sA+@O1S2_O1S2`O1S2aO1S2bO1S2cO1S2dO1S2e!z;7f!t9'!#K:$2gO4Q2]O3Q!w?$Q!tp$a>S2h!tmC!tg'!t59i!sY$!u,%6O1S2j!s>%kO4S2lQ!t,E3!s+-!s/$!uT%mO1S2n!t4'o!tE3pQ12Q!v'%qO4S2r!t83!sH%13Q1KO1S2sO1O4S2t!t_I3!te61BO1S2uO1S2vO1S2w!tW%xO1S2yO!v64z!v6-3Q!#3A${O1S2|!sH$4S2}!tZF4Q!uq3!sL$!y&$~O4S30Q!x/K!s212sO1S31O1S32O1S33O1S34!u1$35!t@6BO1S36O4S37!vaH!sk87O1S38O4S39!u,I!sq%4O1S3:O1S3;!s{65!vl$3<!teI!sh3!t]%=!vdK!tU%>!tU5!xJ$3?O4S3@!tXI>!tX8A!v7L!sl%3O!wy$B!ss1!v9&4Q!}D&3CO4S3D!u\L!x\$E!to3!uT$F!uTI!sc3!~n$3G!}\4!|5%G!x2%H!}TO!s%'2v!t91!tC-12Q1I!t%%I!t%L!}f%n!sw<F!sw%J!tzT2m!sz7!s|&E!s|%K!s|I!s/42aO1S3L!t/9O!sm12cO1S3M!sB&4S3N!#3JK!#:E,!t;%S3O!t>D!uz,!#A}$3PO1S3QO1S3R!sU%S3SO4S3T!wjQ!tID!sO$!t<%UO1S3V!t<'WO4S3X!|xO!tQ12`O1S3Y!ss%ZO1S3[O1S3\!t\6!uP%]!xEL3Q!sm8!uK/2_O1S3^O1S3_!sE$4S3`!yNQ3[O!u2$a!t77!t%%bO4S3c!wXK!sp6!w+%d!w+R3Q3Z!sq3!sw'!vi$e!swT1MO1S3fO1S3g!s}6!#<6$h!~,N!sm812Q!wU$4S3i!|^L!ug%!ti$j!sz78O4S3k!uhL3Q3jO1S3l!tl713Q2{!s5$4S3m!tqK!sr6!#9C$n!|MW!#?W$oO1S3pO1S3qO1S3r!t|;QO!sU$sO4S3t!u#Lr!u#:u!veO!tg$!#9O3Q!{|%w!tZL!sh512Q3V!wJ%x!v`O3Q!vP%yO1S3z!s}42qO4S3{!}eL!sh5!w,%|!#4WN!tZ$}!sp412Q2|!uY%~!t_L!sm83Y!sm$4!#FcR3Q!yz$41O1S42!t$3!#6M'3UO!sH$3O4S44!y5N42O1S45!s}42gO4S46!t|K!sh6!tZ%7!y0Q!u^%8O1S49!tb::!tbL!sh512Q3RO1S4;O4S4<!vFO!tb$=!tb5kO4S4>!tbL!sh518O4S4?!tZN!y~&!x$$@O1S4A!s{3!y-&H!z2%B!t&Q!#B-'!sw5D!sw%C!xCO4Q!ts%DO1S4E!s}8!{N%QO1S4FO!xp$GO4S4!#GjK!s}6!sh%I!||L3Q4D!sk3!tl&CO1S4JO4S4!#FQN!w[8!sm%L!uNK!s2%2dO1S4!w[6Q!{,%N!#5?M4MO1S4!#ED3!|i&P!w7L!sh5!~M%Q!y0Q14Q!#V{$O1S4!}O$S!s}212!#<'$4S4!#GzH!sh43CO4S4U!uQLR!sf1O1Q36O4S4V!ybL4Q2xO!uI$WO!uD43P!uD%X!uDI!sh61!#KE'4YO4S4Z!w:K!#Zz4Q!sh%[!sh3!#_X$2uO1S4\O4S4!#Il3!#^k%L!uC%^!sE4!#]I&3^!t8$4S4_!|KN14Q1NO1S4`O1S4!#IQ74FO1S4bO4S4!#IQK!sp6!uU%d!#3-N`!sk3O1Q!tW%!#IG']!svN!$+46!}F$Q2=Q2TO1O3S4fO3S4gO3S4hO3S4iO3S4jO3S4kO3S4lO3S4mO3S4nO3S4oO3S4pO3S4qO3S4rO3S4sO3S4tO3S4uO3S4vO3S4wO3S4xO3S4yO3S4zO3S4{O3S4|O3S4}O3S4~O3S50O3S51O3S52O3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3S5LO3S5MO3S5NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3O3Q!#iH+l!#gu0Q5Z!sE0r!sE3Y!sE0t!sE3X!sE0}!sE3W!sE/30!sE3V!sE07!sE3U!sE09!sE3T!sE0<!sE3S!sE0=!sE3R!sE0@!sE3Q!sE0A!sE3P!sE0D!sE3O!sE0F!sE3N!sE0G!sE3M!sE0H!sE3L!sE0I!sE3K!sE0J!sE3J!sE0K!sE3I!sE0N!sE3H!sE0T!sE3G!sE0X!sE3F!sE0]!sE3E!sE0`!sE3D!sE0c!sE3C!sE0d!sE3B!sE0e!sE3A!sE0h!sE3@!sE0i!sE3?!sE0k!sE3>!sE0m!sE3=!sE0n!sE3<!sE0!}94;!sE0u!sE3:!sE0w!sE39!sE0x!sE38!sE0{!sE37!sE0|!sE36!sE0~!sE35!sE/4!~|44!sE0!#u^1Q5!#5-/46!sE32!sE0!#3b31!sE0:!sE30!sE0!#3b24~!sE0>!sE3}!sE0?!sE3|!sE0B!sE3{!sE0C!sE3z!sE0!~|34y!sE0!~|34x!sE0!~]34w!sE0L!sE3v!sE0!~|34u!sE0P!sE3t!sE0Q!sE3s!sE0T!sE3r!sE0U!sE3q!sE0V!sE3p!sE0!#4H24o!sE0Z!sE3n!sE0[!sE3m!sE0!#5-24l!sE0^!sE3k!sE0_!sE3j!sE0!#5M24i!sE0!#5M24h!sE0!#5M24gO3g00a!sG'2!u24fO3Q10!s4%O2O3!s$~!s$P!tq,2WO3eO2i2A1HpB212A!s+%i2B5Hart0pB012Bi2C2m!s2%Ci2D3Σ!s3%DO4O4Q!$Mg%Q1=Q18O3eQ1;f0O6i2E1E!su$Eo").
Qed.

Lemma sk_emsg_ro : ro_bytes bsegs GSK_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GSK_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma sk_emsg_slack : ro_bytes bsegs (GSK_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GSK_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma sk_emsg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GSK_EMSG msg_unexpected_eof.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzskipB ()) [] "#$1/p%1p%2p%3p'2g00=kS10g00>NS11g001kS12Q!s%1g002PS13O1O1O1S14!s,%5O1S16O1S17O1g00>lQ10Q11Q!sG'8O1pB1000g00b8g00AnS19f0O2g00:2g00cJQ19f1g008Xg00d]g00!s5$0JS1:g005=S1;g00a>S1<Q!s9$G4S1=g00MjS1>Q1:O1O3O3O1S1?O4S1@g00[0Q1:!sT%:iS1Ag00fNS1BQ1=f0O2Q1Bf0g000hS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg00fj!u$$Q!s_,!vL61FS1G!s4$GQ!s/,!v4$!s$=S1HQ1?!tg$CAQ!u'$ChS1Ip,5fk_ofg00DBS1JO1p,7skip_fkO2S1KQ1AQ!sM0E[S1L!sM3M!sy%:MS1NQ1=p,5cr_ofQ1JO1O2S1O!sm$!sA1L!sA%P!sA%g003OS1Q!sa0!sS2!tB'crO2S1RQ1Ig00GRp,5lv!sY-!s3&!t-&S!s\'lvO2S1TO2S1UO2S1VO2S1WO2S1XO2!tS+GiS1Y!ue'!u6%1S1ZQ1Y!uh-!t#$[!uJ'!sU-L!sU%\!sU6]!sU$!v#%!uj%R!sd$Q!sg%!u8,O1S1^!s;0!s|&_O2S1`!t%-lv!t%%aO2S1bO2S1cO2S1dO2S1eO2S1fg00HIS1gQ1KQ1XQ1[Q1eg00I2S1hg00IWS1i!{4$IQ1Y!uw%J6S1j!uw0Q1Zg0000S1k!sR$Z!wP,fk!u`2Q!sJ&!uu4lO<Q1gQ1MQ1WQ1]Q1dQ1hQ!tL1Q!tG/LO1Q1\!sv'\!tB@!t''OQ1V!s+$cg00JXS1m!s4$OQ1kp-0Q1O!~{$35S1n!s6%Q1OO3eO3!sd$PQ1U!s+$bQ1m!s/$P!s_'PO2Q!sZ&PQ1P!sZ,RQ1T!s+$ag00K>S1oQ1RO1!uR8Q1SQ1`g00K\S1p!sF$i!sL'!#3W%LB!sT$!s%%Qg00Lb!y20Q1^!v0'^O2!y80Q1_!sA'_O2OB!y;,!yH2!wi4!y]%O<O6!s$'p,4HresO4S1qQ!y\$MES1r!w;1NQ1=!xW6sQ1r!{64t!sU'^O2S1u!sI%!|q1v!sI'ZO2S1wQ!t=,!u'%!t=2!{b'x!t=0!|8&y!sU'!|A$z!t=0!sI&{!sI'\O2S1|Q1>g00NJS1}O1g00O6S1~Q!s3'VS20Q1:!s3$P4S21!s3+RS22g00Q6S23!s;'QaS24g00R@S25Q25g00R`S26g00S@S27!xY%SkS28!wO$=O2S29g00TNS2:Q!s<&HO2S2;O4g00U5S2<O7g00UUQ!t6&Q26O2S2=g00V7f0f2Q1kg00ViS2>g00WIS2?O2S2@Q1nQ!s9%if0f2O2Q2?O3dg00XU!tM%f1O3O4S2Ai214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!v`'HO2f0i247__arith!sD$4i255cstr4!s5$5i26!s5$3!s5$6i27!s5$2!s5$7i28!s5$1!s5$8i29!s5$0!s5$9i2:4cstr!s4$:i2;5Hres!sC%;g00h@!#6H&HQ1Yg00hkS2BQ!s%dg00iJO1!s$OS2CO1S2DO2S2Eg00ii!#=c&3!sE%F!s6$6O1S2GO2S2HO2!u3-C!#=k&G!sZ,!t#'IO2S2JQ2!y/$KQ1h!#3?&NQ1:f0i2<1xpB012<!s9%!s%$oQ1Nf1f0O2O1i2=1y!sH$=!sN&2EQ2JQ1p!#41'!s%-Q!s|$!sw'!s19Q!sS'k!{:%jF!s7%g00jiQ1Q!tH&4O2i2>1m!s]$>i2?1n!s1$?!uj$H!#4?&HO2Q2DQ2Ig00kM!#5p-!#5h&!tT9i!#5$'f0O1O2!uS'CQ2I!sA&2IO2O<OBQ2HQ2!t?'2HO2O<Q1qQ1fQ!#542sQ1tQ1uQ1vQ!#4;5xQ1yQ1zQ1{Q1|g00l2Q2FQ2GO2Q1BQ1=Q2FO2S2L!|1&!s?/HO2!#F6$S2M!s/%!sK'!sY$Ng00lZS2Og00m6!s|%f1O3pB0000i2@2Ha!uW$@Q2NQ2O!sc'!s}+pB112@f1!~n%mZg00n@!t-'O2Q2LeO1Q2MQ1>Q1}O1Q!#5>%Q!#59%Q!#54%Q22!#3r+4Q25!s%$6Q!#4n&Y4!vb$;!#4^%!w$$3Q2:g00na!s8$!s>%FO2Q17O3O4Q2<O7Q2=Q2A!#3h$!#3\$!#3S%2Kf0!#3@&A6__sat6!s6$Ai2B!s6%5!s6$B!s<%!#3]$!#3T$!#3K$!#3B$!#39$!#31$!#3$$O4!~}2oDQ18Q1?O2O1O2!vZ$eg00odQ19Q1!zT$!#66+11A!s=$HQ1?O3!#6;$O4O8Q1@eg012XS2P!z<$E!}u'2Q!#Hn/!~W&QO1S2R!s2%S!s,%TQ1<!sa$C!sU-!sa+!s^&UO1S2VO1S2WO1S2X!s<%Y!sa-!tA-!sT%ZO1S2[O1S2\!sT%]!t71!s%%GQ2Q!#3f-^!sK6!u#%!sF%_!sF&!st0!u#'2Z!sO,`!so0!uc'a!se72Q!tq'b!s<-5O1S2c!sV3!uj+!sR+!sJ+!tX%!v:'d!vu32[!ti'e!s`3!s8+!vg,2Q2V!uC,f!v432W!sA'g!tp-!#P:&S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3!#4`d!~ZCg0139S2|!~_9!~v>Q29g013]S2}!~^'TO2S2~!~\+!sc@~Q!s^+1DO2S30!s^&!#3>=1A!#6X&T!#6c$2T!sc$O2!#3V&!#30LQ!~%+2YQ2{!w/~!w/&Q!w&Y!vE,2YO2S31!v}H31Q2}Q!vrQY!vr&Y!vr\S32!vu-]Q2z!vu~!vul]O2S33!vuI3!vuU]!vu&]!vu^4!vu-^Q2y!vu~!vul^O2S35!vuI5!vuU^!vu&^!~`g_Q2x!vr~!vrl_O2S36!vrI6!vrU_!vr&_!vrg]Q2wQ!zx0`Q2v!w+~!w+l`O2S37!w+I7!w+U`!w+&`!w+gaQ2u!vr~!vrlaO2S38!vrI8!vrUa!vr&a!zxjt!zx1bQ2s!w+~!w+lbO2S39!w+I9!w+Ub!w+&b!#:i]:!vu-cQ2r!vu~!vulcO2S3;!vuI;!vuUc!vu&c!vu^<!z~1q!z~1YQ2pQ!#B{/bQ2oQ!wS3nQ!sn0dQ2m!we~!weldO2S3=!weI=!weUd!we&d!#3bfeQ2l!vr~!vrleO2S3>!vrI>!vrUe!vr&e!{Y^?!z{1k!z{1eQ2jQ!sJ0fQ2i!wA~!wAlfO2S3@!wAI@!wAUf!wA&f!{5ggQ2h!vr~!vrlgO2S3A!vrIA!vrUg!vr&g!#?eh!#\Q%Q34g014D!s?%O2!#w[+!s$EQ1FeO4i2C3HmipB012C!#kY$o").
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variable Σ : rts RT.
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - skip_stack.
Hypothesis HfkE : (length (rt_frames RT Σ) + skip_fk <= FRAMES_MAX)%nat.
Hypothesis HcrE : skip_cr <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat skip_lv <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.
Hypothesis Hsk0 : 0 < g_skip g0 < 2 ^ 63.
Hypothesis Hpos0 : x_pos (g_x g0) + g_skip g0 <= POS_MAX.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** gz_skip's contract's post at this call. *)
Definition skQ (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r))) (sres g0 A) r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - skip_cr <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + skip_lv)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst r))).

(** The handle's fd is the entry's, its position no lower, the pending skip plus the position no higher, x.have no
    higher (skip_res' conjuncts). *)
Definition skpos (g : G) : Prop :=
  g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g) /\ 0 <= g_skip g
  /\ x_pos (g_x g) + g_skip g <= x_pos (g_x g0) + g_skip g0
  /\ x_have (g_x g) <= x_have (g_x g0).

Definition skfrom (g : G) : Prop := skpos g /\ (g_size g0 <> 0 -> g_size g <> 0).

Lemma sk_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 144 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                 /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 144 /\ 0 < A /\ A + 248 < 2 ^ 47.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzskipB ()) [] "#$;[p%1p%2p%3p%4p'2p,4HgfEg014eg00AnS10p,2Stp,3ptrp,2DSp,2ISp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'2sEp,2mE!sy&g016:!t=52g0O4O1S11g017MS12g017o!sO3O3S13!sT%2S14OBg00:iS15g019BQ10!u?~2mEQ11Q14O@S16Q13g0035S17g00>lQ13O1S18Q14Q12Q13f0O2O3Q!ti$:US19!ti3f1O4!sE$0fNS1:g00G4S1;Q11O2S1<Q!s9$3OS1=Q!v4$;lO2S1>g00iiS1?g000hS1@g001kS1Ag002PS1BO1O1S1CQ!s@%FS1DQ!s%0!sG&E!s,%FO1S1GO1S1HO2S1IO2S1JO2S1KO2pB1000i201gpB1120S1L!u#%:MS1MQ1@Q1A!s%gD!s%:!sA>DQ1GO1!s$3S1N!s;5!s$SS1Op,2loO2S1PQ15Q1M!s6$g01=FS1Qg01=cg00>NS1R!uE7!w$&SO1S1TO1S1U!s7%VO1p,2spO2S1W!v\4DQ!sX%X!tX/YO2S1ZO2S1[!tX%Q1=Q!sc&UO1S1\O2g01>MS1]O2S1^!sL$7g000JS1_g01?eS1`!sY$\O2S1aQ1;O3S1b!su'Qg01@Ep,2RTp,2ΣO2S1cg01AYS1dO2!v$+e!tN+!v''C0S1fO2S1gQ!tq%h!sI$<Q1:!tt$1!uY1F!uL,iO2Q1?Q!zc$!x`4B!sL'j!s,%kO1S1!{a$mO2S1nO2S1!t`$!vf$qO2S1rO2S1sO2S1tO2S1uf0Q16Q1Lf0p,2g0g0000S1vQ!}T$O2O2!tw$9!#449S1wQ1K!sK&wQ1KQ!sx%!s1%!uX%J!s:&<Q1Jp,4HAlo!v;$>!vN&p,6HcallEg01DF!v|,!#5`%2sp!sO%5!~~%E[Q10!sB'loQ1WO4S1x!t<$!w?+gQ1WO2S1y!s7$^Q1bO2S1zO2S1{O2S1|!tb&xQ1|!s`'{!s:&!s1%5Q1yQ1z!s:&!s1%!sq&!s:&^Q1bg01Fk!u%'AF!u-/5HartEO!t^%!~\k!s%;DQ!~+i}Q1c!|4$HC!uLC!{H&g00;DQ1dO2!sa$!s;$cQ1]O2O2p,4Hstk!}D-YQ1fO2p,:skip_stackO2S1~!sI/p,8!s?$_ofg00DBS20O1!s[521!sX:E[S22!sX83O2S24!zl&~Q24!x8&!s1%5Q21Q23!s:%!s1$g00:2S25Q1PQ1tg00CAS26g00ChS27g00GRS28g00oDS29g00[QS2:Q1_g00IWS2;!vi$I]!#38-O2S2<p,7!th$f!te$=g01K4S2>!v]&=g00GiS2?Q2<O1S2@Q2?!sX-1O2S2AQ2?Q2>!s3%Bg00I2S2CQ2;Q1_Q27Q2?Q1Mg00J6S2DQ2=Q2Ag00K\S2EQ2;!s%&1_!s%%g00LBS2F!sz$!s%$!tR$LbS2GQ2<Q2@Q1v!t#$@O2!tX,!te2!sJ'!tz4HOBQ2>!u#'!sM+!u5&O<p,4HfkEO4S2IQ2BQ26!wS$7p,5fk_ofQ20O1!vQ1J!sH32!sH3K!yi';p,5cr!sm'O2S2L!sA6!yG$S2M!zG+!s\0!sN2!t8'crO2S2N!w6$8p,5lv!sW-!s3&!t#&O!sZ'lvO2S2PO2S2QO2S2RO2S2SO2S2T!zW&M!va$!uq-O1S2U!vv6V!sU62!sU%W!sU6X!vR$!us$!u^%2N!|P&!sg$!u3,O1S2Y!s;0!s|&ZO2S2[!t%-lv!t%%\O2S2]O2S2^O2S2_O2S2`O2S2ag00HIS2bQ2JQ2TQ2VQ2`Q!zg4Q2D!uh0Q2U!y='U!z0?2HO<Q2bQ2KQ2SQ2XQ2_!t'B2O1Q2W!t''W!t'HLQ2R!s+$^g00JXS2c!s4$LQ1vp-0Q2LO2Q17!s1%Q2LO3eO3!s_$MQ2Q!s+$]Q2c!s/$M!sZ'M!sZ,MQ2M!sZ,NQ2P!s+$\g00K>Q2NO1!uJ8Q2OQ2[Q!~-7Q!~%1Q2G!xN0Q2Y!uw'YO2!xT0Q2Z!sA'ZO2OB!xW,!xd2!~K4!xy%O<O6!s$'p,4HresO4S2dQ!xx$MES2e!#390MQ1;!zj6fQ2e!#34%!sH&!#5C'g!sA$<O1S2h!sD'@O2S2iQ2e!{-4j!sI'YO2S2k!sI%!|i1l!sI'UO2S2mQ!tq,!u_%!tq2!{Z'n!t=0!|0&o!sU'!|9$p!t=0!sI&q!sI'WO2S2r!uD$9Q2:!x%%O2g01LL!#9$2sO1S2t!v'-s!tS%ug01MaS2v!#F4'2w!sL&1W!#9E%;!s?$!s1'a!#Kr&!s+%S2xg00l2S2yQ1CQ1HO2S2zQ1:!sS$CO2S2{!sa'HO2!s?'I!sl'S2|!s/'}!sN'!s\$~g00lZS30g00m6S31!t,%f1O3pB0000i212HapB0121S32Q2~Q30!si'I!tt-!sF$3Q2v!#GM&TO1S34O2S3!#7m%Q11!uW+34!ub,`Q11!s7$!uj236f2Q1vg00mZg00n@!u,'O2Q2{eS37O1S38Q2|!|a,!#;o&a>S39g00NJS3:g01NRS3;g01O>S3<!sI$1OgS3=!sT%hkS3>Q!s%'g00iJS3?!xw$3@O1S3AO1S3BO2S3CQ!sf$Q!sa$Q3AO2S3D!s4'?O2S3EO3O3g01PPS3FO2g00MjS3GQ3:O1O3g00O6S3H!s5$g01Q<S3I!sc$!s+3g00OVS3JQ1_O1f5g01QZS3KQ1_f5O2O4f5Q!sC&O4S3Lf5!sc'!sX&2!s6'!sY$!wO$M!sZ1NO4O4f1!tI1!sT$3O2S3O!sT/!s2/O4g00P4S3P!s7$g01R8S3Qg00Q6S3R!s;&0QaS3Sg00R@S3TQ3Tg00R`S3Ug00PRS3VQ!sQ&Q3SQ!sG$Q!sB$S@S3W!uv%Y4S3X!s1%SkS3Y!xM$YO2S3ZQ!s4&!#I%CVO!#Gi63[O1S3\O2S3]O3S3^g00TNS3_g01R\S3`!t'$!#I%$!#R[$3aO2S3b!ur$U5S3cO7S3dg01S?S3eQ3TO1Q3Q!uJ7Q!ua9Q!u\$!u>'}O2Q3_Q!tG,AQ3a!t{$2S3fO4Q!t?%gQ!t:^g01SaS3h!tE$f!v`B3[!vQ3iO1S3jO2O3!tx-!{{$k!tn+lQ!v&f!#H_$3]S3m!v/-jO1O2!t7+n!t7ak!u9$!v$%!t0%XO2S3oQ3bO3S3p!t6&!t3,!u,FO!x1&!v+'O8!s$'g00UU!sg,UO2S3qg00V7f0!#5:&ViS3rg00WIS3sO2Q17Q!s6%if0f2O2Q3sO3dg00XU!vC%f1O3O4S3ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9Q!#6q0Q1!#PH&!|c%uf!zw$v!s>$}f5O2S3!#;9$Qf6Q3jO2f2O2S3x!#:I$f6O2S3yQ1Mf4!sI$f5!#W{$MQ1Of5!#8g0!s+8125!s+$6!s+$7!s+$8!s+$9f0Q1cQ11Q1W!#Pz/p,2lofFfKfUf_p,5HlenEO:i2:7__arith!vO$:i2;7__sat19!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=!sN'>!s=%20!s7$>i2?5cstr!s]%?i2@!s5$6!s5$@i2A!s5$5!s5$Ai2B!s5$4!s5$Bi2C!s5$3!s5$Ci2D!s5$2!s5$Di2E!s5$1!s5$Ei2F!s5$!tF%Fi2G4cstr!s4$Gi2H5Hres!sC%Hi2I5HfkE!s5%IQ1PeQ25Q1[Q1sQ!#OQ%dQ2aQ!#DC1!#D+,2gQ2hQ2iQ2jQ2kQ2lQ!#C#42nQ2oQ2pQ2qQ2rQ2tQ2uQ2wQ2xQ2zQ2}Q32Q33Q35Q36Q!#=l6Q39Q3:Q3;!#<p0>Q3BO1O2!s<4?!s<%EO3S3zO3Q3FO2Q!#<v'S3{Q!#<t%!#;F0L!#<#+!#<i&Q!#;p2!s?,OO4O4S3|Q!#;R%!#4<X^!#6O,EO2S3}!#5>'~!#5>C!#8aD!#7;D!#6Ls!#c|%2S40Q3}O3!uF'41!#6QI!sy-40Q3ZO3S42!#6W3Q3qQ3!#5-$!{o%!|+%!#4`$!#4X$6!#4z$!#4r$!#4j;3uf2O2S43Q3wQ3xQ!#4:,5f6O!sB$4Q1Mf5!#4p$1YO2S4!#4Gi!#4D/Q1W!#4G9S4!#3/$:!s+$;!s+$<!s+$=!s8->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$IQ1[!~a%^Q1rf<!s1$bQ1qf;!s1$eQ1pfD!s1$hQ1o!#3&~!#3&T!~4-!}KE!|k~!|kO!{{LX!|%']!#Bb$!{x|!{n/!{^$Q1=f5Q3\O2Q!{\cQ!{,~!{,2h!{,%<Q1nfN!zf~!zf:!#T[%lO2Q!#TM+l!#TM+m!#TM'47!s/%!#Se%!#T5%l!#T5+!#T/$!#T+0m!#T+0!{},47f5Q37O1!|/3!#<02!#R''D!#<+0@O2Q3zO3O3!#;~3!#;{8!#;W%4!#PM%2O2!#Pg4Of4!#P],4!s='M!s=/O4O4!}lDd!#:K`!|S%o!#I+&\!#L?'!#P_I!s%L3i!#Q/4!s$CS48!#LS'!u]gk!uM'iO2O3S49!#?P,jO2S4:!t;g4:!s}$!#MLP49Q3mg00na!tx$!tu%CO2Q1RQ1kO1!#>s'!#51ZQ!{a0!#KQ$=f3!#_N$48!#q}&f2!v<$f5!s7$f6!#>2$!#|C%:Q1=f4!sG$!}#1!#5IIf0!#{E&!#={11fIfPf`!#=t'!#JW$:i2J!#JQ%!#I@$J!s+$!#5{@Ji2K!s[&!v6%K!s+$!#6:ane!}E%!s$'i2L3_H!#47$Li2M2_H!s2$Mf1f0O2n200100001012!s/$00i2N1!sK%Ni2O2S!#Q%$O!sW=!tJ$Ni2P4SP0R!s4$Pi2Q3SPW!s3$Qi2R5USP1!xV%Ri2S4USP!t2%S!s~?012N!u1%!sL+1!sL9i2T3LOW!s3$T!sSC!ux21!uG;U5HAlo'!s5$U!va'V3HA!sn%V!u1H!w0@W1a!t+$Wi2X3Hok!sX$X!tnIo").
Qed.

Lemma sk_sp' : bv_unsigned (wz (usp + -144)) = usp + -144.
Proof. pose proof sk_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** errno's cell at any env of this caller (law_errno_cellA at
    tp = TP_A). *)
Lemma sk_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** a cell at or above lo (gz_skip's frame) is outside
    errno's cell (below lo, errno_cell_lawA). *)
Lemma sk_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** In gz_skip's body: what the gz layer owns at the frame's sp, the client framed since the entry, gz_skip's frame,
    the handle, the runtime at [Σ'] with at most [crs] credits and [lvs] live chunks spent, the live chunks kept. *)
Definition skinv (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) (j : list byte) (b8 b16 b24 : word)
    : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -144)) tp lo
  /\ frame c sE st mE m sp ERRNO_IV
  /\ rw_cells bsegs m (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g))
  /\ skfrom g.

(** The frame's stack from its cells. *)
Lemma sk_stkf : forall (m : mem) j b8 b16 b24,
  rw_cells bsegs m (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  stk bsegs m (usp + -144) usp.
Proof.
  intros m j b8 b16 b24 FR.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as S. unfold gsk_frame in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -144 + Z.of_nat 144) with usp in S by lia. exact S.
Qed.

(** After the frame's own stores (below the entry's sp): the world at the lower sp, the handle as it was. *)
Lemma sk_push : forall (m1 : mem),
  munch [(usp - 144, usp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  envA Σ c sE m1 (owned (Some g0)) (wz (usp + -144)) tp lo /\ ART RT Σ m1 /\ frame c sE sE mE m1 sp []
  /\ gzh sE m1 A (Some g0).
Proof.
  intros m1 MU1 WM1 MI1.
  pose proof sk_facts as (LOS & LO144 & USPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof (Lssep _ _ _ _ _ _ _ HenvE0) as Hssep.
  split.
  { split; [| split; [exact HtpE| split; [exact HliveE| split; [exact HclE| split; [exact HcfE| exact HbdE]]]]].
    apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -144)) tp lo HenvE0);
      [rewrite sk_sp'; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  split.
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul. }
  split.
  { exact (Lloc c sE mE m1 sp [] (usp - 144) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])). }
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps bsegs _ _ mE m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [xa ya] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 HgfE
           (proj1 (pf_api_read g0 Her0 Hm0 g0 eq_refl)) KEEP).
Qed.

(** gz_skip's return with [r] in a0, after writes [W] inside its frame and what the handle owns. *)
Definition skret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp /\ P m'.

(** The return: the contract's post (PGzungetcOkB's [uA_exit_b] at gz_skip). *)
Lemma sk_exit : forall (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  envA Σ' c st m (owned (Some g)) (wz (usp + -144)) tp lo -> frame c sE st mE m sp ERRNO_IV -> ART RT Σ' m ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  rt_credit RT Σ - skip_cr <= rt_credit RT Σ' ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + skip_lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)) ->
  stk bsegs m (usp + -144) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (skret r W P F fc m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono bsegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  skpos g' -> (r = 0 \/ r = -1) -> (r = 0 -> g_skip g' = 0) -> (r = 0 -> g_size g0 <> 0 -> g_size g' <> 0) ->
  frm0 fc ->
  implMA (mret (g', r)) st skQ cf.
Proof.
  intros Σ' PM' mo' st m g g' r W P F fc Pm cf Henv Hfr ART' FRS SP0 VS0 CR LV LK STKf HM' HA Hw Hsub AMW HG Her' Hm'
         Hrok' Eo Hfrom Hr Hr0 Hsz Hfc.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -144)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite sk_sp'; lia) ltac:(rewrite sk_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VS0|
    split; [exact LV| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  pose proof Hfrom as (Ef & Hp1 & Hs0 & Hp2 & Hxh).
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    unfold skip_res. cbn [fst snd].
    split.
    + unfold rd_res. split; [rewrite gzw_wz; reflexivity|]. split; [exact Hr|]. split; [exact Hm'|].
      unfold rd_after. split; [exact (HG m' HP MU WM MI)|]. split; [exact Her'| exact Hrok'].
    + split; [lia|]. split; [exact Ef|]. split; [exact Hr0|]. split; [exact Hsz|]. split; [lia|].
      split; [lia| exact (sk_eca _ _ _ _ _ _ Henv1)].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** The handle's head as the walks take it, and the rest of the relation (PGzungetcOkB's [uA_rel], [gz_head] only). *)
Lemma sk_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
    /\ rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem bsegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [exact H0|]. split; [exact H1|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** The handle after writes to its head only: the relation at the new memory (PGzungetcOkB's [uA_head_move], its
    relation half). *)
Lemma sk_rel_move : forall (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> gz_er (Some g) -> g_mode g = GZ_READ -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 ->
  munch [(A, A + 136)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' A (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> owned (Some g') = owned (Some g) -> gz_ok g' ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hzs Hfields Hmem Hz Hdisj Hrng Hfile Her Hm HA' HA63 MU WM GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Eo Hok'.
  split; [split; [rewrite Eself; exact Hfile|]|].
  - assert (Kt : keeps bsegs (GzKeepB.tail_K addr dblocks iblocks g') m m').
    { apply (disj_all_keeps bsegs _ _ m m' MU WM). unfold disj_all, GzKeepB.tail_K. constructor.
      - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
      - apply Forall_forall. intros iv Hiv.
        assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
        { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
          rewrite <- Eo'. exact Hiv. }
        pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
        destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
        rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
    assert (GH'' : rw_cells bsegs m' (addr (g_self g)) (head_cells addr g' nxt' inp outp start skip' how eof past' rst
                                                         pad0 pad1)) by (rewrite <- Hfile; exact GH').
    rewrite Hfile in Hzs, Hz |- *.
    exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
             skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
             (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
             (or_intror Emsg) Kt GH'' Hf').
  - intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
Qed.

(** gz_skip's loop registers at its head (the walks' [SKR]). *)
Local Notation SKRR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -144)) gp tp t0 t1 t2 (wz A) (wz (A + 112)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 8)) (wz (A + 16)) (wz (A + 88)) (wz (A + 144)) (wz (A ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB))
       t3 t4 t5 t6).

(** The end of the input at the head (x.have = 0, eof set; avail_in is 0 by [gz_er]), when no gz_error is raised:
    skip := 0, past := 1, return 0. *)
Lemma sk_end_go : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs <= skip_cr -> (lvs <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> (g_how g <> GZIP \/ g_err g <> Z_OK) -> frm0 fc ->
  implMA (mret (set_past 1 (set_skip14 0 g), 0)) st skQ cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGzskipB ()) [] "#C<4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4g000JS10g00IWS11g00<Zp,2RTO1g01TDS12p-0pB1000Q12g017op,3ptrp,2DSp,2ISO3S13p,2Stg00=kS14g00>NS15g001kS16Q!s%1g002PS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g00>lS1?Q14Q15Q19!s\%@O1!td%S1Ag00O6S1BQ1@O1S1CQ1>!s%Yg01U:Q!u-%FS1D!t}$!tu&EO1Q1>O2!tV';O1!vB$Ufg00:MS1FfNp,7skip_crO2g00ChS1G!s<,lvO2g01V[S1HfPfOfNfJfIfKfHfGfFfEO:g01X<fN!s~$YS!wN$fPg01ZefOfN!sz$35S1Ig01\5S1Jg01]<S1Kg01^LS1LfFg01_\S1MQ1=g003OS1Ng01=cS1OQ1=p,2spO2S1Pg01`BS1Q!w`1DQ18O1!s$'S1RO1O2S1SO2S1Tp,2gpp,2tpfEfDfCQ!t4$p,4addrg016:S1U!y23p,2g0O4O1S1VO2S1W!s\%Q1NQ1Vg000hS1X!tS4D!w<+YO1S1ZO1S1[!te&2S1\O2S1]fBfAf@f?f>f=f<f;!t$/Q1X!y@$S1^O2S1_O2S1`!sG4!z-$aO2S1bO2S1c!sG4!tb/EO1S1dO1S1e!tX,fO2S1g!s^4RO1S1hO2S1iO2S1j!sG+g01``S1k!sO'!u_,l!y2$a@S1mO2O2S1n!s|-kQ1\Q1lO2Q!sD'o!sD1f!sD1p!sD1b!sD1q!sD1i!sD1r!sD1_!sD1sf:f9f8f7OOf6!sP%g01bOO2S1tf5g01S?S1uQ1>O1S1vfKg01cfS1wg00AnS1xO1O7O2f4O5Q1IQ10g01e@S1yg01fSS1z!yW3fNO4O1g00G4S1{O3g01gcS1|!sd+h<S1}!s\4OO4Q1{O3!|Y$iNS1~Q!sZ-ihS20!sZ4PO4g01k:S21O3O1!sW/lKS22!sW:m]S23O3O1!x0$nnf9O1g020<g00:iS24Q1FQ!{K3!s%\D!s%:!sA>!s%/YO1S25O1S26O1S27!~L,!s$mS28p,2loO2S29Q!uv$!s6$g01=FS2:Q1PQ!|+$2;O2S2<!sI%!z/$PQ1a!ve$>MS2=O2S2>!sD$!wM&?eS2?!sL'S2@!xQ$S2A!sh&2:g01@ES2Bp,2RTp,2ΣO2S2Cg01AYS2DO2!tg+E!tD+!tj'C0O2Q!ta%FQ24g00fNS2GQ1{Q1VO2S2HQ2G!~{626!uo,IO2S2Jg00iiS2K!sM'!~A%2L!~Q'DQ1d!sX'MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2Q24Q29Q2Ug021`S2VQ1xg0234S2Wp,5nstepg024GS2X!#<}&[QS2YQ13Q10O2S2Zg025_S2[!sF$Q2Zg00`DS2\!sI%g0271S2]!{P3!u/$7!{=$8FS2^!sF5{fTO5O5Q1{O4O3fSg029]S2_f;O:f0!u,%!u6$<Q2TQ!u1$Q!u+,Q!u#&Q2ZQ!tj,Q!te'Q!t`=Q!t[9X!t[/WQ2_f?!tV%!tM%4Q2>Q2S!tV~!tV&\!tV/[Q2_fC!tV%!tM%4Q2AQ2R!tV~!tV&`!tV/_Q2_fG!tV%!tM%4Q2EQ2Q!tV~!tV&d!tV/cQ2_fK!tV%!tM%4Q2FQ2P!tV~!tV&h!tV/gQ2_fO!tV%!tM%4Q2HQ2O!tV~!tV&l!tV/kQ2_fS!tV%HQ2Op,5Hlawsg02;<Q1x!t>$!sl+Cl!#BY%p,3envp,5framep,6clientO8Q24g02<T!sa83envO5S2`!sL%=o!sL@a!sL%?F!tR@O5!sM%@c!sp:4!sF%B;!uDKO7!sX%CX!sXCO6!sP%E0!u?>!sI%FG!sI<!tF+!st&Gf!sN&!sH$!sB&3!sB%ID!sB=Jc!sB=LA!sB=M`!v5B!xK'6g02O>!u>D!sW,7O2!s$7S2bO2S2c!{Q~!{Q&q!{Q/pQ2_fX!{Q%`Q2c!}%$aQ2b!tV~!tV&u!tV/tQ2_f\!tV%aQ2bf\Q1Hf}f|f{fwfvfxfuftfsfrO:!wg%P^S2d!wjB7cl_livep,9cl_!wN$s!#O2$|p,1cfxfwg02R7S2e!to3p,7dblocksp,7i!s0%g017MS2fQ13fyO2S2gO6S2hQ1Tp,2tp!#@`$@Q24!xc,1cp,2sEfxp,2mEfwp,2spg02SNS2i!|b'TjS2jQ1xfwQ1Sg02V>S2kfv!uh%!#I{&mO2S2lp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,2raOB!~\&14eS2m!zx4!uw+!vi'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vT5f!uN$VQ2gOB!uf%WYS2n!y$42g!tf$!#E9&2Y5S2!#X03fyO4g02ZHS2p!}a'[\S2q!u::6rd_eofQ2gfx!w5&0?NS2r!xu&fw!sl$!tC$BQ2YQ10Q11O2S2sO1S2tg01I]S2u!sU&O2Q!s2&!#FQ'v!sg,0Q!#Fn%!sO%C!s@,Cg02]8S2w!sE-w!sn1x!sT&!#Gc$2^LS2y!sH1zf~O2Q!s<&f|O2!#E_$1Gg00oDS2{!u6'0O2S2|g01LLS2}!sU+S2~O2g00GRS30Q2{Q2|Q!sE&!t2'31O2S32f}!t'&g02_cS33!vw'!y%$Q31Q2~Q!|BIQ!|=$!#V{$2O6S34Q2hO6g02a@S35fyO1!#5f8!tP%!#42~Q1{fz!#42-yQ2_fa!#42$!#3a\~p,1cfzfy!v@Pf{O2O6!#3QF{!#3Q$zp,2spQ!#3L%Q!#3G$zQ1SQ2kfyfxfwfvQ!#37nQ!#32~!#32&{fzQ1V!v1&|O2S36OB!tK$!#37436!#37,Q!#325|O4Q!#3,%Q!#3$C36f{!vi&!~{%p+01@fz!}{+2t!~Z++01@O2Q!~Z8!sC+!~]/!~L+!sC'!~L/Q2zp+01B!~;,!sM&!~>'!}b2!sC%S37O2Q30Q32p+01A!sU'!}c637Q34!zLK36O6O6Q35f|!}QA!zY6|!zY%{!zY7{!zY&z!z[%!zY~!zYz|f{!zY,}O2S38!zY=8!zYB}!zYP8f|!zY4Af{!zY:A!zY?A!zY?A!zY:C!zY1A!zY?AO2S39!zY/B!zY?9!zYO8!zY'}!zY=!#9&~!#9&$~!#9&-}Q2_feO:f0!{u5~!{u%}!{u7~!{u&!#F`$z!{u~!{uy!#5t$~!{x+!xi+:!{{=:!{{A!si%!{~O:!#5b$!|%3Df~!|%:D!|%?D!|%?D!|%:F!|%1D!|%?DO2S3;!|%/E!|%?;!|%O:!|%&!vc%!|+>!z?&!vX$!zB&~!zD%!zB~!zB}A!u?&!zE-BO2S3<!zE=<!zEEB!zEP<!w;%!zE3E!ti$!zH:E!zH?E!zH?E!zH:G!zH1E!zH?EO2S3=!zH/F!zH?=!zHO<!zH-B!zH;!#7L~ISQ1{p+01C!#7O,!t\$Q2_fi!#IV$!{j'B!{j%p!ya+f~f}!{p~!{p}D!ui$!{p0!xU$>!{p=>!{pEE!{pP>!tW$!{p4H!wT%!{p9H!{p?H!{p?H!{p:J!{p1H!{p?HO2S3?!{p/I!{p??!{pO>!{p-E!{p=!y8~!y81E!wd$!y80FO2S3@!y8=@!y8EF!y8P@!v'%!y83I!ti$!y8:I!y8?I!y8?I!y8:K!y81I!y8?IO2S3A!y8/J!y8?A!y8O@!y8-F!y89!#6$~!#6$'G!#6$1FQ2_fm!#6$$!zZ~!zZ-G!tE%!zZ/HO2!zW<!sK+!wd$B!zdEI!zdPB!tN%!zd3L!vJ%!zd9L!zd?L!zd?L!zd:N!zd1L!zd?LO2S3C!zd/M!zd?C!zdOB!zd-I!zd;!wmAJO2S3D!wmEJ!wmPD!t`%!wm3M!x+%!wm9M!wm?M!wm?M!wm:O!wm1M!wm?MO2S3E!wm/N!wm?E!wmOD!wm-J!wm7!#3Q~!#3Q'K!#3Q1JQ2_fq!#3Q$!y7>LO2!y4EM!y4O!t%+!w:$F!t3%!yA3P!u%%!yA9P!yA?P!yA?P!yA:R!yA1P!yA?PO2S3G!yA/Q!yA?G!yAOF!yA-M!yA9!wPAN!wPXNO2S3H!tC%!wP3Q!wg%!wP9Q!wP?Q!wP?Q!wP:S!wP1Q!wP?QO2S3I!wP/R!wP?I!wPOH!wP-N!wP5!}i~!}i,O!}i2NQ2_fu!}i$!xr?P!xrX!vk$J!sf%!xr3!s'$O!xr:T!xr?T!xr?T!xr:V!xr1T!xr?TO2S3K!xr/U!xr?K!xrOJ!xr-Q!xr7!v~ORO2S3L!sq%!v~3U!w=%!v~9U!v~?U!v~?U!v~:W!v~1U!v~?UO2S3M!v~/V!v~?M!v~OL!v~-R!v~3!|p~!|p,S!|p2RQ2_fy!#;[$!xHLTO!v6$S!xE4X!s=%!xE9X!xE?X!xE?X!xE:Z!xE1X!xE?XO2S3N!xE/Y!xE?N!xEN!v6+UO2!xO-U!xO5!vK0Y!vi%!vK9Y!vK?Y!vK?Y!vK:[!vK1Y!vK?YO2S3O!vK/Z!vK?O!vKWV!vK0V!vK1!{r~!{r,W!{r2VQ2_f}!{r%!wm,[!tm%!wm9\!wm?\!wm?\!wm:^!wm1\!wm?\O2S3P!wm/]!wm?P!wmWY!wm0Y!wm3!v26]!v2?]!v2?]!v2:_!v21]!v2?]O2S3Q!v2/^!v2?Q!v2WZ!v20Z!v2/!zw~!zw,[!zw2ZQ2_p+01B!#A`&!wW1_!wW?`!wW?`!wW:b!wW1`!wW?`O2S3R!wW/a!wW?R!wWW]!wW0]!wW1!uk6a!uk?a!uk:c!uk1a!uk?aO2S3S!uk/b!uk?S!ukW^!uk0^!uk,!zB~!zB,_!zB2^!zB&F!#H|-!w8,c!w8?d!w8:f!w81d!w8?dO2S3T!w8/e!w8?T!w8Wa!w80a!w8/!uL6e!uL:g!uL1e!uL?eO2S3U!uL/f!uL?U!uLWb!uL0b!uL'!y\~!y\,c!y\2b!y\&J!y\+!vq0g!vq:j!vq1h!vq?hO2S3V!vq/i!vq?V!vqWe!vq0e!vq,!u,1k!u,1i!u,?iO2S3W!u,/j!u,?W!u,Wf!u,0f!u,%!xv~!xv,g!xv2f!xv&N!xv%!vR-m!vR1k!vR?lO2S3X!vR/m!vR?X!vRWi!vR0i!vR'!t_9mO2S3Y!t_/n!t_?Y!t_Wj!t_0jO1!x1~!x1/k!x12j!x1&R!x1%!v+6o!ur$!v%'20!v%>!s\,20O2!v5Wm!v50m!v5%!t:C1!t:Yn!t:0nO1!wG~!wG,o!wG2n!wG&V!wG$!u_A3!u_X!wy$!u_+21O1fe!$Q#]p+025p,1c!ss$!t-$!t`T2!$Q3:!tJ%!t&%!z,$1!t&T3O2O6S3Z!t,17!#>;&>!s;$!%$O&2bbO2O3S3[!$ZJ$[0S3\Q2Y!tA%!$X%$3]Q3]g00^ZS3^!|'$\Q10Q10!vP&g00\1S3_!sZ+f0!%#e$0\NS3`!s=14S3a!xA/7O2O3i202pnpB0120Q3ZO3!$XY$d:S3bQ2|!wS/1cO!y%06O2S3c!#<Z$3bQ2s!wv1!sU%u!sU/O3!~E,3c!~9%!s4$!t53O2S3dQ2{Q3]Q3ZO2!s$/!|9~!|9+24!|9123!|9&[!$F}$!yB/4!sF&!yBR5!zF5!y?$!x}$Q3\!uq$]Q!xe%!x#1:O2S3eO3!w|&!tHS6!zd%f!x$,!xU@9O2S3g!xUL9!xU2g!#7h%!x=+f!x=3!ujH;O2!ug\7!ug%h!ug?3e!uXL:!uX2e!uX3h!zm~!zm98!zm27!zm&_!#8$$!v}E>O2S3i!w$\:!w$%j!yiJ=O2S3k!w7L=!w72k!w73j!yg4!ub??!ya^;!u_%l!ya@i!uPL>!uP2i!uP3l!y_~!y_7<!y_2;!y_&c!y_%!vu?AO2S3m!vx\=O2O6!vu@m!vuLA!vu2m!vu2!tjS>!tj$!yx1!{JCBO2S3n!u%LB!u%2n!u%b?!u%/!yQ~!yQ,@!yQ2?!yQ&g!yQ%!vNCD!uw$!vKIE!vK1!sl-!$Oq$!vW_B!vW1!t^HF!t^<F!t^dC!t^,!x5~!x5,D!x52C!x5&k!x5+!v'BH!v'<I!v'dF!v',p+01@p!#Bb%F!xj$!suTG!#Bb3fAO8g01E[S3o!$S=$2E!s?$Q1OQ1=Q!$&;$pO4g02dSS3qQ10Q3p!s+$!sW'G!sp%0O4i211zpB0121f0!%%#$doO6!sQ,!%E:$Q1SO4p+01F!uF'H!sn$!uFTI!uF5CO8g00b8S3r!tm'O2g02fQ!t6,!v`,p+02Dfu!tq/HQ1SQ1PO4g006\S3s!yo$CQ1!#Yl%f0Q!%Ez,!uc%p+01U!#f[,2NO2S3tfZO6!#ZI%3t!s\/g02h4p+02Kp+02Jp+02LfsfkO5g02iVS3u!#Ld$Q!s/~!s/ACQ1C!s/?2!$bJ+2\Q1Vg02j0S3v!x-5!#RH$+02^!%U`,8f7f6f5f3f2O!$Q>%!su/!%Vv$2kFO2S3wg02l]S3xf<g02n0S3y!t-,g02oBS3!%QH3!t?$O4O3f:f;f4f9f1f0O!$qq$g030US3{!tz@@f?fA!%W\&!t~+4OA!sg%1jS3|Q1x!sj;!zu6!uR$!t',<O<!sq%3<S3}!sq8!$N;O!vX$3w!t/%:f9O?!t,%4QS3~g035iS40!t}R^O7S41O1!#E9%2|!s%$4Q!%N/$3_!yG%f0O3O2Q2GQ3`!s8,Q2KQ!%Md$27O1S42O2S43O2O2i222iv!|H$2S44Q41!#i6%I!sd$V!#Z/&!%]?5!xD&!sW%g01:US45!sL:!tw$H!t}'!yi%1;lS46O2S47Q43O2S48!tH+f8Q!%Vn4!y^+!sM,7Q!%Wq4!sM66g037:S49!sR=!sO%=g038MS4:!sO<O2!s$=i232p!#45$3O2i242p1!s4$4O2i254pad!s6%5O2i264pad0!s6$6O2i272ao!s4$7O2i283rst!s5$8O2i294pa!s6&9O2i2:3eof!s5$:O2i2;3how!s5$;O2i2<2t!sq%<O2i2=2ti!s4$=O2i2>2n!sB%>O2i2?2n!sB%?O2i2@4skip!s6$@O2i2A5star!tE%AO2i2B4out!sG%BO2i2C3in!s5%CO2i2D3nx!sT%DO2!#5~~!#5~7!#68`]Q1VQ!#63?_!#63I]Q3wQ3xf<Q!#5t-Q!#5o8_!#5o9Q!#5j?_!#5j?Q!#5eV]!s~,!#5e$Q!#5`i]!#5`%_!#5`'Q3~Q!#5VS_O7S4;!#5V-44Q4;!#4]N_!#4]'Q!#4X8_!#4X-!#4=F_!#4=H!sM26Q!#488_!#48-Q!#438_!#43B!}5$3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!#JU~!#JU'N!#JU1M!#JU$25!#r;$!#4/~!#4/m_!#4/Ca!#4/I_!#4/Na!#4/Wa!#4/t_!s~,!#4/p_!#4/%a!#4/`aO7S4<!#4/2<!#4/Na!#4/Ba!#4/Ra!#4/Ha!#4/Ha!#4/Ea!#4/~!#4/n!~K~!~K9!~TX`!~TDbfB!~TH`!~TOb!~TXb!tW$B!~To`!s~,!~Tq`!~T&b!~TabO7S4=!~T3=!~TOb!~TCb!~TSb!~TIb!~TIb!~TFb!~T~!~Tn!#?U~!#?U'R!#?U1Q!#?U%9!#?U~!#?U>!#3vNb!#3vCdfD!#3vGb!#3vNd!#3vWd!tW$D!#3vnb!s~,!#3vpb!#3v%d!#3v`dO7S4>!#3v2>!#3vNd!#3vBd!#3vRd!#3vHd!#3vHd!#3vEd!#3v~!#3vf!~C~!~Cec!~CDefEfA!~CFc!~COe!~CXe!tW$E!~Coc!s~,!~Cqc!~C&e!~CaeO7S4?!~C3?!~COe!~CCe!~CSe!~CIe!~CIe!~CFe!~C~!~Cf!#?3~!#?3'V!#?31U!#?3%=!#?3~!#?35!#3eNe!#3eCgfGfC!#3eEe!#3eNg!#3eWg!tW$G!#3ene!s~,!#3epe!#3e%g!#3e`gO7S4@!#3e2@!#3eNg!#3eBg!#3eRg!#3eHg!#3eHg!#3eEg!#3e~!#3e^!~2~!~2\f!~2DhfHfDf@!~2Df!~2Oh!~2Xh!tW$H!~2of!s~,!~2qf!~2&h!~2ahO7S4A!~23A!~2Oh!~2Ch!~2Sh!~2Ih!~2Ih!~2Fh!~2~!~2^!#>i~!#>i'Z!#>i1Y!#>i%A!#>i~!#>i+!#3TNh!#3TCjfJfF!#b%%!#3T>h!#3TNj!#3TWj!tW$J!#3Tnh!s~,!#3Tph!#3T%j!#3T`jO7S4B!#3T2B!#3TNj!#3TBj!#3TRj!#3THj!#3THj!#3TEj!#3T~!#3TV!}y~!}ySi!}yDkfK!#I]%!}yAi!}yOk!}yXk!tW$K!tY$!}yji!s~,!}yqi!}y&k!}yakO7S4C!}y3C!}yOk!}yCk!}ySk!}yIk!}yIk!}yFk!}y~!}yV!#>G~!#>G'^!#>G1]!#>G%E!#>G~!#3COk!#3CCmfMfIfEfA!#3CAk!#3CNm!#3CWm!tW$M!tY$!#3Cik!s~,!#3Cpk!#3C%m!#3C`mO7S4D!#3C2D!#3CNm!#3CBm!#3CRm!#3CHm!#3CHm!#3CEm!#3C~!#3CN!}h~!}hJl!}hDnfN!#I&'!}h?l!}hOn!}hXn!tW$N!tY$!}hjl!s~,!}hql!}h&n!}hanO7S4E!}h3E!}hOn!}hCn!}hSn!}hIn!}hIn!}h->!}h:n!}h~!}hN!#=}~!#=}'b!#=}1a!#=}%I!#=}v!#32Nn!#32B30fPfL!#af%!#32>n!#32M30!#32V30!tW$P!#`h$!#32hn!s~,!#32pn!#32$30!#32_30O7S4F!#322F!#32M!w2$!#32>30!#32Q!x+%!#32C!sM3!#329!sM&!sJ%@!#328!sJ%!#32~!#32B!}W~!}WAo!}WD1fQ!#HO'!}W?o!}W&=!}WG1!}WX1!tW$Q!#J&%!}Who!s~,=!}Wpo!}W&1!}Wa1O7S4G!}W3G!}WO1!}WC1!}WS1!}WI1!}WI1!}W-A!}W:1!}W~!}WF!#=[~!#=['f!#=[1e!#=[%M!#=[m!~yN31!~yD3fSfO!#`i%!~y>31!~y&?!~yG3!~yX3!tW$S!#bD%!~yg31!s~,?!~yo!v,$!t&%!~y`3O7S4H!~y3H!~yO3!~yC3!~yS3!~yI3!~yI3!~y-C!~y:3!~y~!~y@!}F~!}F82!}FD4fT!#Gt'!}F?2!}F&@!}FG4!}F&<!}FP4!tW$T!#IO%<!}Fg2!s~,@!}Fp2!}F&4!}Fa4O7S4I!}F3I!}FO4!}FC4!}FS4!}FI4!}FI4!}F-D!}F:4!}F~!}F>!#=9~!#=9'j!#=91i!#=9%Q!#=9d!~hO4!~hD6fVfR!#_l%!~h?4!~h&B!~hG6!~h&>!~hP6!tW$V!#aG3!~h^4!s~,B!~hp4!~h&6!~ha6O7S4J!~h3J!~hO6!~hC6!~hS6!~hI6!~hI6!~h-F!~h:6!~h~!~h8!}5~!}5/5!}5D7fW!#GA'!}5?5!}5&C!}5G7!}5$;f?!}5P7!tW$W!$&_'!}5f5!s~,C!}5p5!}5&7f;!}5_7O7S4K!}53K!}5O7!}5C7!}5S7!}5I7!}5I7!}5-G!}5:7!}5~!}56!#<o~!#<o'n!#<o1m!#<o%U!#<o[!~WO7!~WD9fYfU!#^o%!~W?7!~W&E!~WG9!~W$=fA!~WP9!tW$Y!#`J3!~W^7!s~,E!~Wp7!~W&9f=!~W_9O7S4L!~W3L!~WO9!~WC9!~WS9!~WI9!~WI9!~W-I!~W:9!~W~!~W0!||~+038!||D:fZ!#Ff'!||?8!||&F!||G:!||$>fBf4f:!||L:!tW$Z!$%/'!||f8!s~,F!||p8!||&:f>f:!||]:O7S4M!||3M!||O:!||C:!||S:!||I:!||I:!||-J!||::!||~!||-!#<M~!#<M&32!#<M031!#<M%Y!#<MR!~FO:!~FD<f\fX!#]r%!~F?:!~F&H!~FG<!~F$@fDf4f<!~FL<!tW$\!#_M3!~F^:!s~,H!~Fp:!~F&<f@f<!~F]<O7S4N!~F3N!~FO<!~FC<!~FS<!~FI<!~FI<!~F-L!~F:<!~F~!~F$!|kx;!|kD=f]!#F3'9!|k>;!|k&I!|kG=!|k$AfEf4f=!|kL=!tW$]!$#W'9!|ke;!s~,I!|kp;!|k&=fAf=!|k]=O7S4O!|k3O!|kO=!|kC=!|k;9!|k:=!|kI=!|kI=!|k-M!|k:=!|k~12:!#<'~!#<''6!#<'15!#<'%]!#<'I!~5O=!~5D?f_f[!#\u%;!~5>=!~5&K!~5G?!~5$CfGf4f?!~5L?!tW$_!#^P';!~5e=!s~,K!~5p=!~5&?fCf?!~5]?O7S4P!~53P!~5O?!~5C?!~5;;!~5:?!~5I?!~5I?!~5-O!~5:?!~5{!|Zo>!|ZD@f`!#EX'<f8!|Z<>!|Z&L!|ZG@!|Z$DfHf4f@!|ZL@!tW$`!#~#'!t]'!|Z^>!s~,L!|Zp>!|Z&@fDf@!|Z]@O7S4Q!|Z3Q!|ZO@!|ZC@!|Z;<!|Z:@!|318!|Z:@!|ZI@!|Z-P!|Z:@!|Zy!#;a~!#;a':!#;a19!#;a%a!#;a@!}|O@!}|DBfbf^!#[x%>f:!}|<@!}|&N!}|GB!}|$FfJf4fB!}|LB!tW$b!#]S'!t]'!}|^@!s~,N!}|p@!}|&BfFfB!}|]BO7S4R!}|3R!}|OB!}|CB!}|;>!}|:B!}U1:!}|:B!}|IB!}|-R!}|:B!}|s!|IfA!|IDCfc!#D}'?f;f7!|I:A!|I&O!|IGC!|I$GfKf4fC!|ILC!tW$c!#|O'!t]'!|I^A!s~,O!|IpA!|I&CfGfC!|I]CO7S4S!|I3S!|IOC!|ICC!|I;?!|I:C!{z1;!|I:!sM27!|I:C!|I-S!|I:C!|Iq!#;?~!#;?'>!#;?1=!#;?%e!#;?7!}kOC!}kDEfefa!#Z{%Af=f9!}k:C!}k&Q!}kGE!}k$IfMf4fE!}kLE!tW$e!#\V'!t]'!}k^C!s~,Q!}kpC!}k&EfIfE!}k]EO7S4T!}k3T!}kOE!}kCE!}k;A!}k:E!}D1=!}k:!sM29!}k:E!}k-U!}k:E!}kk!|8]D!|8DFff!#DJ'B!#Bk%!|87D!|8&R!|8GF!|8$JfNf4fF!|8LF!tW$f!#zw'!t]'!|8^D!s~,R!|8pD!|8&FfJfF!|8]FO7S4U!|83U!|8OF!|8CF!|8;B!|8:F!{i1>!|8:!sM2:!|8:F!|8-V!|8:F!|8i!#:u~!#:u'B!#:u1A!#:u%i!#:u-!}ZOF!}ZDHfhfd!#Y~%!$Ui&!}Z7F!}Z&T!}ZGH!}Z$LfPf4fH!}ZLH!tW$h!#[Y'!t]'!}Z^F!s~,T!}ZpF!}Z&HfLfH!}Z]HO7S4V!}Z3V!}ZOH!}ZCH!}Z;D!}Z:H!}31@!}Z:!sM2<!}Z:H!}Z-X!}Z:H!}Zc!|#TG!|#DIfi!#Co'!$u/$9!|#8G!|#&U!|#GI!|#$MfQf5fI!|#LI!tW$i!#yG'!t]'5!|#]G!s~,U!|#pG!|#&IfMfI!|#]IO7S4W!|#3W!|#OI!|#CI!|#;E!|#:I!{X1A!|#:!sM2=!|#:I!|#-Y!|#:I!|#a!#:S~!#:S'F!#:S1E!#:S%!+9L$!}IMI!}IDKfkfg!#Y%%!$sW&!}I7I!}I&W!}IGK!}I$OfSf7fK!}ILK!tW$k!#Z\'!t]'7!}I]I!s~,W!}IpI!}I&KfOfK!}I]KO7S4X!}I3X!}IOK!}ICK!}I;G!}I:K!|z1C!}I:!sM2?!}I:K!}I-[!}I:K!}I[!{nKJ!{nDLfl!#C<'!$r#&4!{n6J!{n&X!{nGL!{n$PfTf8fL!{nLL!tW$l!#wo'!$s^'!{n]J!s~,X!{npJ!{n&LfPfL!{n]LO7S4Y!{n3Y!{nOL!{nCL!{n;H!{n:L!{G1D!{n:!sM2@!{n:L!{n-\!{n:L!{nY!#:1~!#:1'J!#:11I!#:1$31!#:1<!|F/L!}8DNfnfj!#X+%!$pO&6!}86L!}8&Z!}8GN!}8$RfVf:fN!}8LN!tW$n!#Y_'!t]':!}8]L!s~,Z!}8pL!}8&NfRfN!}8]NO7S4Z!}83Z!}8ON!}8CN!}8;J!}8:N!|i1F!}8:!sM2B!}8:N!}8-^!}8:N!}8S!{]BM!{]DOfo!#Ba'!$nw&7f3!{]4M!{]&[!{]GO!{]$SfWf;fO!{]LO!tW$o!#v?'!t]';!{]]M!s~,[!{]pM!{]&OfSfO!{]]OO7S4[!{]3[!{]OO!{]CO!{];K!{]:O!{61G!{]:!sM2C!{]:O!{]-_!{]:O!{]Q!#9g~!#9g'!&y613!&y6%35!#9g3!|5/O!}#DQfqfm!#W/%!$mG&9f5!}#4O!}#&]!}#GQ!}#$UfYf=fQ!}#LQ!tW$q!#Xb'!%qs'!}#]O!s~,]!}#pO!}#&QfUfQ!}#]QO7S4\!}#3\!}#OQ!}#CQ!}#;M!}#:Q!|X1I!}#:!sM2E!}#:Q!}#-a!}#:Q!}#K!{L9P!{LDRfr!#B-'!$ko&:f6!{L4P!{L&^!{LGR!{L$VfZf>fRf2!{LJR!tW$r!#tg'!%oW'!{L]P!s~,^!{LpP!{L&RfVfR!{L]RO7S4]!{L3]!{LOR!{LCR!{L;N!{L:R!z}1J!{L:!sM2F!{L:R!{L-b!{L:R!{LI!#9E~!#9E'!&r~13!&r~%3!&r~%!|n1R!|nDTftfp!#V2%!$j?&<f8!|n4R!|n&`!|nGT!|n$Xf\f@fTf4!|nJT!tW$t!#We'!%m;'!|n]R!s~,`!|npR!|n&TfXfT!|n]TO7S4^!|n3^!|nOT!|nCT!|n;P!|n:T!|G1L!|n:!sM2H!|n:T!|n-d!|n:T!|nC!zI0S!{;DUfu!#AS'!$hg&=f9!{;4S!{;&a!{;GU!{;$Yf]fAfUf5f1!{;HU!tW$u!#s7'!%jw'!{;]S!s~,a!{;pS!{;&UfYfU!{;]UO7S4_!{;3_!{;OU!{;CU!{;;Q!{;:U!zl1M!{;:!sM2I!{;:U!{;-e!{;:U!{;A!#8{~!#8{'!&ln13!&ln%3!&ln$!{n+U!|`DWfwfs!#U8%!$g:&?f;!|`4V!|`&d!|`GX!|`$\f`fDfXf8f4!|`HXftfpfx!#i^'!%^>'!|`]V!s~,d!|`pV!|`&Xf\fX!|`]XO7S4`!|`3`!|`OX!|`CX!|`;T!|`:X!|91P!|`:!sM2L!|`:X!|`-h!|`:X!|`C!zG-W!zG&e!zGGY!zG$]fafEfYf9f5!zGHYfufqfy!#T3'!%D3&E!zG]W!s~,e!zGpW!zG&Yf]fY!zG]YO7S4a!zG3a!zGOY!zGCY!zG;U!zG:Y!yx1Q!zG:!sM2M!zG:Y!zG-i!zG:Y!zG?!#8#~!#8#'!&f+13!&f+%3A!#8#0Y!{l&g!{lG[!{l$_fcfGf[f;f7!{lH\fxftf|!#Jc'!%7[&H!{l]Z!s~,h!{lpZ!{l&\f`f\!{l]\O7S4b!{l3b!{lO\!{lC\!{l;X!{l:\!{E1T!{l:!sM2P!{l:\!{l-l!{l:\!{lA!yNB]fyfuf}!#Hv'!%SK'!yN][!s~,i!yNp[!yN&]faf]!yN]]O7S4c!yN3c!yNO]!yNC]!yN;Y!yN:]!y#1U!yN:!sM2Q!yN:]!yN-m!yN:]!yN=!#6:~!#6:'!&]w13!&]w%3!&]w$!zs@_f{fwp+01@!#G4'!%1#&K!zv]^p+03`f|fxfl!zvp^!zv&`fdf`!zv]`O7S4d!zv3d!zvO`!zvC`!zv;\!zv:`!zO1X!zv:!sM2T!zv:`!zv-p!zv:`!zv?!xhY!z6$af}fyfm!xhp!'g|%3afefa!xh]aO7S4e!xh3e!xhO!'g|B3!'g|;]!xh:!'gU1Y!xh:!sM2U!xh:!'g|-q!xh:!'g|;!#4^~!#4^'!&TX13!&TX%3!&TX$!z5Wap+03c!#4v${fo!z8p!'Vh%3dfhfd!z8]dO7S4f!z83f!z8O!'VhB3!'Vh;`!z8:!'VA1\!z8:!sM2X!z8:!'Vh-t!z8:!'Vh;!wxn!'PE%3efife!wx]eO7S4g!wx3g!wxO!'PEB3!'PE;a!wx:!'Ov1]!wx:!sM2Y!wx:!'PE-u!wx:!'PE9!#30~!#30'!&J,13!&J,%3!&J,$!yEj!'I}%3gfkfg!yE]hO7S4h!yE3h!yEO!'>qB3!'>q;d!yE:!'>J1`!yE:!sM2\!yE:!'>q-x!yE:!'>q9!vt[iO7S4i!vt3i!vtOi!vtCi!vt;e!vt:i!vM1a!vt:!sM2]!vt:i!vt-y!vt:i!vt7!}9~!}9,!&>,13!&>,%3!&>,$!xAWkO7!x>3!siSlO7!xpOl!xpCl!xp;h!xp:l!xI1d!xp:!sM2`!xp:l!xp-|!xp:l!xp9!vd_m!vdQ!'$QB3!'$Q;i!vd:!'$&1e!vd:!sM2a!vd:!'$Q-}!vd:!'$Q5!|T~!|T,!&1j13!&1j%3!&1j$!x1]o!x1P4!&nfB4!&nf;l!x194!&n?1h!x19!sM3d!x194!&nf,p+01!&d894!&ni5!uzM!&g1B4!&g1;m!uz:!&fb1i!uz:!sM2e!uz:1!uz1B!uz:!&g43!{-~!{-+4!%|K14!%|K%3!%|K%!wGH!&_WB4!&U7;p!wG:!&Th1l!wG:!sM2h!wG:4!wG1E!wG:!&U:3!uG=5!uG;q!uG:5!tx1m!uG:!sM2i!uG:5!uG1!&Kq9!sM%!yf~!yf7!%n-14!%n-%3!%n-$!vl9!&EM;t!vl:8!vE1p!vl:!sM2l!vl:8!vl1!&9w9!sM%!y31!u$5u!u$:!&;O1q!u$:!sM2m!u$:9!u$1!&1{94!&;y/!xl~!xl,!%_914!%_9%3!-gT%!vM4x!vM:!&%X1t!vM:!sM2p!vM:<!vM1!%x=94!&&&/!tx3y!tx:!%ye1u!tx:!sM2q!tx:=!tx1N!tx:!%z7,!xE~!xE,!%P?14!%P?%3!%P?$!vE/|!vE:!%hA1x!vE:!sM2t!vE:@!vE1Q!vE:!%hk,!sz,}!tp:A!tI1y!tp:!sM2u!tp:A!tp1!%__9!sM%!x5~!x51!%AW14!%AW%3i!#>&+p+01@!v@:!%Y+1|!v@:D!xY3!v@9D!v@1!%Ni9!sM%!x03!tG9!%P/1y!tG:E!tG1!%Fx9!sM%!w_~!w_/!%2c14!%2c%3m!w_3!uo9G!w_3!uo9H!uo1!%649!sM%!w61!sv9I!sv1Z!sv:!%7w%!ve~!ve'!${?14!${?%41!ve3!uF9K!uF1]!uF:!$~]$!,%B%!|78MO4S4j!sF$!$4U%4!$|CC4Np+01op+01kp+01gp+01cp+01_f!t]$Gp+01Cf~fvfrO@O!$-:@4Op+01lp+01hp+02!sh$dp+01`p+01\p+01Xf1p!-Vs&Dp!#px$O!'w0~!'w0'4P!wo2O!wo&7O:i2E7HfieldspB112Ei2F2GH!s2$FpB!&JS$!vt'K!vtDMp+01np+01jp+01fp+01bp+01^Q4!s8$Fp+01Bf}fufq!vuE!wk$!wf,!wu$!wk%p!,}c&W!y':N!,1]$!x5+zOA!y[&!~39OO4S4k!y[0N!ueDPp!,X'%1mp+01ip+01ep+01!#n<94PO4S4l!yx%Ep+01Afxft!v#EQp!vv/2!,mS$p!v{+p!,y-$!tA8QO4S4m!z;%!wD'!z6~!z6/!$b814!$b8%49O:!z'%!y}-:!w>,!$~YC!|}$!|s%!}&+!|}&!u{:OO4Q4!y_$!}1&wfs!w<EPp!xH/!xW%!xM%p+01]p!#7|$!#S4:P!z@%!xU&|!z>+!#5d8!wm$n!z>0!$o2C4Rp+023p!#4x5!u~:RO4S4o!u#:!sC$p!z[%Cfzfv!v@ES!wO02!ug$!wT-p+01!$0}94SO4S4!#NW:!sC$r!zs%!wx%!zq~!zq/T!zq2S!zq&;!zq69!wq,!$|KC!}x$!}n%!#5u2Q4!#WE:QO4Q4!sU$Bfyfu!wUERp!xy/!y0%!#:x,p+01[Q4oQ4!#Ny:R!zr%Cf~!zm,:!wg<s!zm0!$m1C4Tp+025!#621f!#=m:TO4S4!#QA:!sC$!#J+:!sC$vp+01Ef|fx!vVEU!wc026!wh$!z<%!#:\%!tq9UO4S4w!tq:!sC$!#H]:U!,Dt&+01B!{B~!{B/!$`J14!$`J%4=!{B6@!xF,Q!xFDS!~Z'!#7:-Q4sQ4qQ4r!ux:!,Gn%Df{fw!whET!yL0!y[$1!$SS94T!t$%!#7K$Q4tQ4uQ!x}&p+01AOAp+039!uy$g0000S4yQ1?Q13O1S4z!,Hr'4UO2O2p+035!#If%~!#F,$Q4wg039`S4!/4[+!s<$Q21!s7-g03;1S4|!y3<}Q1{O3S4!/mR-3<FS5!z'<51!sY%52O1S5!#Ss-!ti+}Q1Q!xw$O3Q1~Q4!s?/!y8%!#OG1!$TxE4!$hm%{!u~3x!s:%!s4,!t0,!sO$!uM&Q1yQ1!t#<!uJ%O1!sR'Ng03=YS54!sZ:VO4S55O1Q1yQ55O1S56O2g03>lS57Q2LQ!v^9!s]$8!,b/$1000!u@&52!tF&51g03?IS5!}g;S5:!uO'2!,Dw&5:O2Q2GQ5:!,Dc+16Q25O1O1O2S5;!w2+FQ1{g03@\S5<!v%;!x:1!/rq4!tX+=Q23!xO%!u3&=g03AmS5>!s<4CES5?!wk+!s9$D^S5@O3S5A!yX,!u~$g03F6!t=,O2S5Bg03GIS5C!y;D!w#$DO3g03HY!sk1E!w;/53Q3u!~?&2ISQ1IQ5BQ!t/FWO4O3S5Fg03Il!sA,f0O3S5GO3i2G1!,B}$GO2!t>+g03K?S5H!vj:Q!#~A$10!w8$!wn&f0!xE$f0!x>&16Q1<!/q=%2S5IO2i2H1c!t:$HS5Jg03LWS5K!t2%g03MjS5L!xT<!|U1g03O<S5M!x[<N!~1/!x4%N!|B%!x$%A!~&,!#:%8!w`$O!}T,S5P!yy'!|9=QQ2!sQ$R!vj+!t|'POS5S!vm;!tf%!s$?!{J05QQ!#6D&5R!u>,!#648!tf$T!#5Y%U!#3e+58!s:&VO1S5W!t57T!#5m05U!s?-!#5mE5D!#5V65O!s:%5P!#5F156!#5&2Q!#4};WO4S5X!#4}%XO1O2Q!#4u>W!yW%!#4r0V!v#,!#4m8!vX$Y!#4m4Y!#4m%YQ!#4X1Q!#4S8V!#4SI!t>$Z!#4S2ZQ!#4N1ZQ!#4I-ZQ!#4D$[!x/,!uP%5BQ5FQ!#3L1W!#3LY!$rw$5G!,oe%!#31-Q!#3+8V!#3+-5JQ!~F'Q!~A9V!~A5Q!~<9!vD$\!~<5\!~</[Q!~<BWO4!{&,!w\'!yR;!~3$!~01Q!~'9V!~'F!#F6~!#F6'!-Z914V!#F6%>!#bF$~!ui@XO4S5]Q!#C005]!#C00!#3u9X!ux&!~6-0!sN?!-Ca/~!t%@YO4S5^!#4B0!t1&^!#B2-5^!#C<]Y!#C<8!y\9!t`$_!tJ0_!#CVTY!#CV6!#5R<ZO4S5`!#5R%`O1S5a!#5UA!sX$b!#5X3!we?!uP$c!#8p%d!sQ'c!#6$9!sT$e!#6$4e!#6$%e!#6$IY!#6$I!t>$f!#6$2f!#6$2f!#6$/f!#6$%g!z/,!uP%!#5YH!vc$hO3!#6Q11|Q5dO1!#6VY[!#B|$i!#6YOY!#6YPY!#6YK!vu$j!#6Y4j!#6Y-gQ!#6YA!vG$k!#Ao-l!x;'!z\;!#6_LY!#6_G!#3QC!tr$m!#3Q7m!~,0m!#@xHh!#3:65k!#@x%l!~h25a!~LM[O4S5n!~L&n!#@xC[!#@x5!tC&b!~+&o!s7,!~+9!v;$p!~+5p!~+&p!~+JZ!~+J!t>$q!~+3q!~+3q!~+0q!~+&r!xb,!uP%5BQ5i!}[6o!}[\\!#A3SZ!}XQZ!}XL!vI$s!}X5s!}X/r!}XC[!#A3K[!}ROZ!}RD!#A1~!#A1'!-lK14!-lK%4B!#A10!~w9\O4S5t!~w8t!~w0t!#?J]]!#?JN]O4S5u!tJ0u!#?JT]!#?JP^O4S5v!#3|%vO1S5w!#4#A!sX$x!#?JO!uP$y!#4D%z!sQ'y!#4D9!sT${!#4D4{!#4D%{!#4DI]!#4DI!t>$|!#4D2|!#4D2|!#4D/|!#4D%}!#4D,!uP$!#3pH!vc$~!#?J7z!#4m[_O4O3S60!#4pO]!#4pP]!#4pK]O4S61!#4p361!#4p-}!#4pB^O4S62!#?J,6!#4v@^!#4vN]!#4vE!#>E8~!~5762!s:%6!}c35w!}GM_O4S6!}y$yQ64!#>EC_!#>E<!#hM$S65!s7,!}#9!w&$6!}#466!}#%66!}#J^!}#J!t>$7!}#267!}#267!}#/67!}#%68!w_,!uP%5BQ60!|V565!|V\`O4S69!#>HQ^!|VQ^!|VL!vL$:!|V5:!|V-68!|VC_!#>HK_!|PO^!|PB!#>F~!#>F'!-|O14!-|O%4!-|O-!}u0!xK$!#=+IaO4S6;!#=+-6;!#=+Ta!#=+PbO4S6<!~c&<O1S6=!~fB!sX$>!#=+O!uP$?!#3'%@!uS'?!#3'9!sT$A!#3'4A!#3'%A!#3'Ia!#3'I!t>$B!#3'2B!#3'2B!#3'/B!#3'%C!#3',!uP$!~WI!,i3$!#3Q4@!#3Q[c!#=%$D!#3QOa!#3QPa!#3QK!vr$E!#3Q4E!#3Q-C!#3QB!z%$F!#=%-GQ!#3W>b!#3WNa!#3WC!#<_-F!#<_%G!}>26=!|zMcO4S6H!|z&H!#<_Cc!#<_;6>!|Z&I!s7,!|Z9!v`$J!|Z5J!|Z&J!|ZJb!|ZJ!t>$K!|Z3K!|Z3K!|Z0K!|Z&L!|Z-I!{`&6D!|46I!|4\d!#S~Sb!|1Qb!|1L!vI$M!|15M!|1/L!|1Cc!#<\Kc!|'Ob!|'@!#<Z~!#<Z'!/3M14!/3M%4J!#Sz0!v59dO4S6N!#<:/N!#<:Te!#<:PfO4S6O!~>&O!~>Df!#Gw<0!t\:S6P!~X&Q!uM'P!~X:!sT$R!~X5R!~X&R!~XJe!~XJ!t>$S!~X3S!~X3S!~X0S!~X&T!~X-Q!~+Mf!#<49Q!~~\gO4S6U!#3%Qe!#3%Pe!#3%K!vr$V!#3%4V!#3%-T!#3%Bf!#3%Kf!#3%Ne!#3%?f^!$td9!t2$4!z4,!}3<!wQ$WO1S6X!zq&X!-U#,6O1S6YO2S6!/Wl'!{/,4Q!s_%[O2Q1FQ6[!}>@!t7$\O2S6]!sq0g03QcS6^g03R@S6_O1g03SYS6`!t,&a!t,&aQ6_!s`&g03TkS6b!/iK8!t9%!%`w%6b!}$:gO4!sH%!uG+6\!ux&\Q!ue4^!~^:!t9$d!tp&d!xo$!1+]<!1'g8S6!/FF'6b!#cc9!t{+6b!yk:!uE4g03VCS6f!u+<g!ud&gQ43!tO-!{D9!tO/49!sHBg03WWS6h!sMEXkS6i!sMEZBS6j!x3I!$Fc8!ug$k!ug&k!ug-!}1$g03[VS6l!s`:g00ViS6m!sP%\iS6nQ6kQ1{O2!|i$!~S%n010!s#$20000!#4#$6b!#7m9!u-5!#R-0UO3S6o!t~&o!$Ac,;O1S6pO2S6q!}G3g03]FS6r!sn4s!z]&sQ!}10!s^-^YS6t!s^4u!tN&uQ!t;&!#H]+cQ2p!#=E$FQ!s`0!#8>8!%HX$!~|?hO4S6vO2!#5j&O!#>z06\!#>^/g003lS6wQ10Q!$?,,_lS6x!tN;2!#>f$!x5$Q6n!#3A9hO4Q2!v~$y!#Ar+L!xJ1Q!tw$!#;S+g03a=S6!#6]:!u9'!t|0!#:S9!tw5y!xh'!yy4!tU3!$Bv/2G!$Bv&5IO!&F^$HS6{Q!/;A+BQ10O1g03bQS6!#3{;3S6}!{2%2G!u9&6}O2Q6pO2Q6b!#:S9!,s#$2!s$Q!#Fm~!#Fm'h!#Fm1g!#Fm%!1,G%!#;uCiO4O1S6~!|%&~Q!#;_8!sc9jO4S70O1S71!}I%71!{{@!sV$2O2S73!t316^Q6_O1Q6`Q!sv%4!sv&4!#;j+Q!#;e;!s}$5!#;eAj!#4P37!s~$GQ72!#;eL!t9$6!tk&6Q!#;0Ej!#;0C!th5!#;'8!tJ$7!u&&7!#;'Fj!#;'C!sH/!#:~8!sH0i!sHDj!uXI!#:t8!uX$8!uX&8!#:t2Q!#:o8jO4!#5[+78!#:e_j!#:e@3!{l=9O3S7!$Ud%7:Q!#:l4Q!#:g/!sV%;!y_&;Q!{w0!sY,t!sY4<!t1&<!#:b375!#:bPkO4S7=O3S7>!}k@!sN$?O2S7@!#:k972!#RK0!#8h1!#:a8k!#:aK!tO$A!#:d$7B!#:d<7?!#9506!wt;!#:_N!tu47B!#:_<!tP3!#:_$!#:D5Q6!#32;3S7C!#:?17C!#:?Cj!#:?X!#83F!wE$DO1S7E!zm&EQ7@O!#7f;!sQ$F!sQ&F!#7f07A!#7LAk!#7L4?!{X&?!#7LL!u%$G!tQ&G!#7LFk!#7LCk!#7LI!tJ$H!u&&H!#7LFk!#7LCk!#7LCk!#7LCk!#7LCk!#7LI!uX$I!uX&I!#7LIk!#7L/I!#7L_k!#7L@!#5'$!#hy%7J!#72D!sV$K!yE&K!{C1!zF,>!sw&>!#6x4A!#6xPl!#J\ClO4S7LO!#J\:7?!#6oUl!#6oKl!#JR&7M!#6l=L!#6lFk!#6lP!tr47M!#6l=L!#6l`k!#6l$N!#6l2N!#6lCk!#6lT!#J'~!#J''l!#J'1k!#J'%S!#J'0!#89;mO4O1S7O!{q&O!zb@m!wr%!#8U9!t/9n!t/%P!t/&P!#ITFnO4S7Q!#9-An!~q4!u'9!ss$!#iB%7R!#9HL!s^$S!u,&S!#9HFn!#9HCn!#9HI!tJ$T!u&&T!#9HFn!#9HCn!#9HCn!#9HCn!#9HCn!#9HI!uX$U!uX&U!#9HIn!#9H/U!#9H_n!#9H@3!{3;S7VO3S7W!u1&W!#9bD!sV$X!y_&X!|o&7R!|X0!sa,t!sa4!$kx%7Y!#9|4Q!#9|PoO4S7ZO3S7!#i^@!sN$\O2S7]!#:,:R!#:,Uo!#:,K!tO$^!#:0%_!#:0=\!#:0Fn!#:0P!tu47_!#:0=\!#:0`n!#:0$`!#:02`!#:0Cn!#:0V!#7]Ko!#7]$!#nw%7a!#IK1^!#7CAo!|l47!#nX%7!#nXM!xu$b!tQ&b!#7%Fo!#7%Co!#7%I!tJ$c!u&&c!#7%Fo!#7%Co!#7%Co!#7%Co!#7%Co!#7%I!uX$d!uX&d!#7%Io!#7%/d!#7%_o!#7%@!#4X$!$kL%7e!#6gD!sV$f!yE&fQ7!#m@6Q7[!sw&[!#6M4^!#6MO50!#IKB50O4S7gO!#IK;\!#6DT!tD$!#6DG50!#IK'h!#6A=g!#6AFo!#6AO!tr57h!#6A=g!#6A`o!#6A$i!#6A2i!#6ACo!#6AR!#II~!#II&50!#II1o!#II%W!#II,!#7fB51!#7f$j!{t&j!#HEE52O4S7k!#8$@52!}k4!{a9!ss$l!|z&l!#8BK!s^%m!u,&m!#8BE!t`,!#8B:!u&6!#8B7!tJ%n!u&&n!#8BE!tJ049!sHC!#8B7!sH1i!sHDj!uXI!#8B7!uX%!#}'%7o!#8BH52!#8B/o!#8B^!tw6!#HED!u+%pO3S7q!u1&q!#8\D!sV$r!y_&r!#HE&!/|b%Q!#8d1!#HE0!sa$s!t9&s!#8v4k!#8vP3O4S7tO3S7u!#8|?!sN$vO2S7w!#9#:l!#9#U3!#9#K!tO$x!#9&%!#~{=7v!#9&E!yM$!#9&M!tu47!#~v=7v!#9&_!zE$3S7z!#9&2z!#9&B!{#%O2!s$M!{u&7x!#6WA3!|$47v!zA&v!#6=L!x1${!{\&{!#6=F3!#6=C3!#6=I!tJ$|!u&&|!#6=F3!#6=C3!#6=C3!#6=C3!#6=C3!#6=I!uX$}!uX&}!#6=I3!#6=/}!#6=_3!#6=@!#3l$!$'`%7~!#5{DtO3S80!yE%80Q7wO!#5s57!$5\%7!$5\4!#34$!#5aL4!#GYC4O4S8!|o$!#5X8v!#5XU4!#5XK4!#GY&82!#5U<!tm$!#5UC3!#5UP!tr482!#5U<!tP3!#5UR3O4O3S83!#5U183!#5UC3!#5UP!#GW~!#GW'!0H^15!0H^%4[O:f0Q!#Fm;5!~u-!#7986!||4!zr96O4S84!|3%84!#7SL!s^$5!}4&5!#7SF6!#7SC6!#7SI!tJ$!$ud%86!#7SF6!#7SC6!#7SC6!#7SC6!#7SC6!#7SI!uX$!$5S%87!#7SI6!#7S-87!#7S_6!#7S@!#5x8!u+$8O3S89!u1&9!#7mC!sV%:!y_&:!#6^%8!#qc02!#Fj7!sa%;!t9&;!#8/3!|I96!#5}$!#8FL7O4S8<O3S8=!#8L?!sN$>O2S8?!#8O984!#8OU7!#8OK!tO$@!#8R%A!#8R=>!#8RF6!#8RP!tu48A!#8R=>!#8R`6!#8R$B!#8R2B!#8RC6!#8RR!#6a=7!|248!$&T%8>!#6GL!w|$C!{f&C!#6GF7!#6GC7!#6GI!tJ$D!u&&D!#6GF7!#6GC7!#6GC7!#6GC7!#6GC7!#6GI!uX$E!uX&E!#6GI7!#6G/E!#6G_7!#6G@!#3_$F!to&F!#6,D!sV$!$8;%8GQ8?O!#5}58=!sw&=!#5k3!#3#$!#5TL8!#FtC8O4S8HO!#Ft:8>!#5KU8!#5KK8!#Ft'I!#5H=H!#5HF7!#5HP!tr48I!#5H=H!#5H`7!#5H$J!#5H2J!#5HC7!#5HN!#Fr~!#Fr'!0`c15!0`c%4_!#Fr&!#6m89!|X4!zN9:O4S8K!{g&K!#7/L!s^$L!|h&L!#7/F:!#7/C:!#7/I!tJ$M!u&&M!#7/F:!#7/C:!#7/C:!#7/C:!#7/C:!#7/I!uX$N!uX&N!#7/I:!#7//N!#7/_:!#7/@!#5T8!u+$OO3S8P!u1&P!#7ID!sV$Q!y_&Q!#FP&K!|p'!#FP>!sa$!$7W%8R!#FPI:!#FPR;O4S8SO3S8T!#8$?!sN$UO2S8V!#8':K!#8'U;!#8'K!tO$W!#8-%X!#8-=U!#8-F:!#8-P!tu48X!#8-=U!#8-`:!#8-$Y!#8-2Y!#8-C:!#8-P!#>d-!$9z%8U!#5{L!wX$Z!{B&Z!#5{F;!#5{C;!#5{I!tJ$!$%9%8[!#5{F;!#5{C;!#5{C;!#5{C;!#5{C;!#5{I!uX$!$33%8\!#5{I;!#5{/\!#5{_;!#5{@!#3;$]!to&]!#5aD!sV$^!yE&^Q8VO!#5Y58!$Ct%8T!#F+4W!#50P<!#F+C<O4S8_O!#F+;U!#5#U<!#5#K<!#F+'`!#4|=_!#4|F;!#4|P!tr48`!#4|=_!#4|`;!#4|$a!#4|2a!#4|C;!#4|L!#F&~!#F&'!0y-15!0y-%4c!$Pr1!z&8=O4S8b!{C&b!#6cL>O4S8c!|D&c!#6cF>!#6cC>!#6cI!tJ$!$;`%8d!#6cF>!#6cC>!#6cC>!#6cC>!#6cC>!#6cI!uX$!$<I%8e!#6cI>!#6c/e!#6c_>O!#E`U!u+$fO3S8!%1o%8g!#6}D!sV$h!y_&h!#5n?!t-$i!|h'!#Ez>!s{$j!tS&j!#EzI>!#EzR?O4S8kO3S8l!u-@!sN$mO2S8n!#7y:i!#7yU?!#7yK!tO$o!#7|%p!#7|=m!#7|F>!#7|P!tu48p!#7|=m!#7|`>!#7|$q!#7|2q!#7|C>!#7|N!#5uC!w8$!$54%8r!#5uF?!#5uC?!#5uI!tJ$!$5u%8s!#5uF?!#5uC?!#5uC?!#5uC?!#5uC?!#5uI!uX$t!uX&t!#5uI?!#5u/t!#5u_?!#5u@!~s%!$']%8u!#5[D!sV$v!yE&vQ8nO!#5958!$C5%8l!#EZ4o!#4hP@!#EZC@O4S8wO!#EZ;m!#4_U@!#4_K@!#EZ'x!#4\=w!#4\F?!#4\P!tr48x!#4\=w!#4\`?!#4\$y!#4\2y!#4\C?!#4\J!#EX~!#EX'!19515!195%4g!#EX-!#6%:AO4S8z!{b&z!#6%FB!#6%CB!#6%IBO4S8!&'k%8{!#6%FB!#6%CB!#6%CB!#6%CB!#6%CB!#6%I!uX$!$>3%8|!#6%IB!#6%/|!#6%_BO!#DxU!u+$}O3S8!$;s%8!$;sD!sV$9!$;s%90!#54?BO4S9!|N&Q!#Dx?!s{$!sL$GQ92!#DxIB!#DxRCO4S93O3S94!u-@!sN$5O2S96!#7?991!#7?UC!#7?K!tO$7!#7B$98!#7B<95!#7BFB!#7BP!tu498!#7B<!tP3!#7BRBO4O3S99!#7B199!#7BCB!#7BL!#5;=C!#5;CC!#5;I!wz$!%@W%9:!#5;FC!#5;CC!#5;CC!#5;CC!#5;CC!#5;I!uX$!$5{%9;!#5;IC!#5;-9;!#5;_C!#5;@!~9%!%Co%9<!#4yC!sV%=!#4y%=Q96O!#4W59!$@a%94!#4E3!}Y%!#4-LD!#D>CDO4S9>O!#D>:95!#3}UD!#3}KD!#D>&9?!#3z=!$8BGC!#3zP!tr49?!#3z=!$8BaC!#3z$@!#3z2@!#3zCC!#3zH!#D<~!#D<'!1Q<15!1Q<%4k!$%r&!#5G8E!#5GCF!#5GIFO4S9!&2C%9A!#5GFF!#5GCF!#5GCF!#5GCF!#5GCF!#5GI!uX$B!uX&B!#5GIF!#5G/B!#5G_FO!#C\U!u+$CO3S9!$<~%9D!#5aD!sV$!%Kn%9E!#4R?!t-$F!{P'!#C\=!s{%G!tS&G!#C\IF!#C\RGO4S9HO3S9I!u-@!sN$JO2S9K!#6]:F!#6]UG!#6]K!tO$L!#6`%!%DP=9J!#6`FF!#6`P!tu49!%DP=!tP3!#6`RF!#6`$!%DP29!%DPC!{X%O!#6`E!#4o=G!#4oI!wV$O!z]&O!#4oFG!#4oCG!#4oCG!#4oCG!#4oCG!#4oI!uX$!$3v%9P!#4oIG!#4o/P!#4o_G!#4o@!}m%Q!to&Q!#4UD!sV$R!#4U%RQ9KO!#C86!%Sj%9I!#C84L!#3bPH!#C8CHO4S9SO!#C8;J!#3YUH!#3YKH!#C8'T!#3V=S!#3VFG!#3VP!tr49T!#3V=S!#3V`G!#3V$U!#3V2U!#3VCG!#3VF!#C6~!#C6'H!#C61G!#C6%o!$ev'!yv8I!#4{IJO4S9V!{_&V!#4{FJ!#4{CJ!#4{CJ!#4{CJ!#4{CJ!#4{I!uX$!%JP%9W!#4{IJ!#4{/W!#4{_J!#BlV!u+$XO3S9!%KH%9Y!#5=D!sV$!$;b%9Z!#4-?!t-$!'7`,!#Bl<!s{$!$8a%9\!#BlIJ!#BlRKO4S9]O3S9^!u-@!sN$_O2S9`!#69:[!#69UK!#69K!tO$a!#6<%b!#6<=!$6BGJ!#6<P!tu49b!#6<=!$6BaJ!#6<$c!#6<2c!#6<CJ!#6<H!#4KC!w2$!$2i%9!$2iGK!#4KCK!#4KCK!#4KCK!#4KCK!#4KI!uX$!$2i%9!$2iJK!#4K/!$2i`K!#BHA!}I$f!to&f!#41D!sV$g!#41%gQ9`O!#BH6^!sw&^!#BH4a!#3>PL!#BHCLO4S9hO!#BH;_!#35UL!#35KL!#BH'i!#32=h!#32FK!#32P!tr49i!#32=h!#32`K!#32$j!#322j!#32CK!#32D!#BF~!#BF'L!#BF1K!#BF$53!$BF0!#4W8MO4S9!&Ce%9k!#4WFN!#4WCN!#4WCN!#4WCN!#4WCN!#4WINO4S9!$-a%9l!#4WIN!#4W/l!#4W_N!#A|V!u+$mO3S9!%Jw%9n!#4qD!sV$o!#4q%o!#3b?!t-$pO!#:n-!#A|9!s{$!%Gg%9q!#A|IN!#A|ROO4S9rO3S9s!u-@!sN$tO2S9u!#5m:p!#5mUO!#5mK!tO$v!#5p%w!#5p=t!#5pFN!#5pP!tu49w!#5p=t!#5p`N!#5p$x!#5p2x!#5pCN!#5pF!#3i=O!#3iCO!#3iCO!#3iCO!#3iCO!#3iI!y&$y!|1&y!#3iIO!#3i/y!#3i_O!#ABA!|g$z!to&z!#3OD!sV${!#3O%{Q9uO!#AB6!$CR%9!%RI4!|/%!~\MP!#ABCPO4S9|O!#AB;t!~SVP!~SLP!#AB'}!~P>|!~PGO!~PQ!tr49}!~P>|!~PaO!~P%~!~P3~!~PDO!~PC!#A@~!#A@'!+>~15!+>~%57!#\`&!#3u8Q!#3uCR!#3uCR!#3uCR!#3uCR!#3uIRO4S:!{h$GQ:0!#3uIR!#3u-:0!#3u_R!#@`V!u+$1O3S:2!u1&2!#47C!sV%3!#47$:!#3$@!t-$4!z+'!#@`=!s{%5!tS&5!#@`IR!#@`RSO4S:6O3S:7!u-@!sN$8O2S:9!#539:!%@JVS!#53K!tO$:!#56$:;!#56<:8!#56FR!#56P!tu4:;!#56<!tP3!#56RRO4O3S:<!#561:<!#56CR!#56D!#3E=S!#3ECS!#3ECS!#3ECS!#3EI!x^$!%:D%:=!#3EIS!#3E/=!#3E_S!#3E@!|C%!%CU%:>!#3'D!sV$?!#3'%?Q:9O!~a6:!%O9%:7!~O4!{c%!~8MT!#@<CTO4S:@O!#@<::8!~/VT!~/LT!#@<&:!%KP=!tm$!~+DS!~+Q!tr4:!%KP=!tP3!~+SS!~+%!%KP2:!%KPDS!~+A!#@:~!#@:'!+I715!+I7%5;!$:+'!#3Q7U!#3QCV!#3QCV!#3QCV!#3QIVO4S:C!|g&C!#3QIV!#3Q/C!#3Q_V!#?pV!u+$DO3S:!%Kd%:E!#3kD!sV$!&\[%:F!~\@!t-$G!yb'!#?p>!s{$!&Za%:H!#?pIV!#?pRWO4S:IO3S:J!u-@!sN$KO2S:L!#4g:G!#4gUW!#4gK!tO$M!#4j%N!#4j=K!#4jFV!#4jP!tu4:N!#4j=K!#4j`V!#4j$O!#4j2O!#4jCV!#4jB!~y>W!~yDW!~yDW!~yJ!x:$!$6H%:!$6HJW!~y0!$6H`W!#?LA!{w$!$6H%:!$6HD!sV%!$6H%:RQ:LO!#?L6!&aC%:J!#?L4M!}lQX!#?LCXO4S:!$6H<:!%DOVX!}cLX!#?L'!$6H=:!$6HGW!}`Q!tr4:!$6H=:!$6Ha!+IB$:!$6H2:!$6HDW!}`?!#?J~!#?J'X!#?J1W!#?J%?!#?J&!#3,8Y!#3,CZ!#3,CZ!#3,IZO4S:!$7+%:V!#3,IZ!#3,/V!#3,_Z!#?$V!u+$WO3S:!'CA%:X!#3GD!sV$Y!#3G%Y!~8@!t-$!3E:%Q!#?$?!s{$!%Hg%:[!#?$IZ!#?$R[O4S:\O3S:]!u-@!sN$^O2S:_!#4C:Z!#4CU[!#4CK!tO$`!#4F%a!#4F=^!#4FFZ!#4FP!tu4:a!#4F=^!#4F`Z!#4F$b!#4F2b!#4FCZ!#4F@!~U>[!~UD[!~UJ!wn$!&X5%:c!~UJ[!~U0c!~U`[!#>\A!{S$!$7#%:d!~;E!sV$e!~;&eQ:_O!#>\6!%N}%:]!#>\4`!}HQ\!#>\C\O4S:fO!#>\;^!}?V\!}?L\!#>\'g!}<>f!}<G[!}<Q!tr4:g!}<>f!}<a!+Dz$:h!}<3h!}<D[!}<=!#>Z~!#>Z'\!#>Z1[!#>Z%C!#>Z'!~a8]!~aD^!~aJ^O4S:i!{w&i!~aJ^!~a0i!~a`^!#>8V!u+$jO3S:!$5K%:k!~{E!sV$l!~{&!%Gz@!t-$m!xv'!#>8>!s{$!$2;%:n!#>8I^!#>8R_O4S:oO3S:p!u-@!sN$qO2S:r!#3w:!%<IV_!#3wK!tO$s!#3z%t!#3z=q!#3zF^!#3zP!tu4:t!#3z=q!#3z`^!#3z$u!#3z2u!#3zC^!#3z>!~1>_!~1J!wJ$!&PL%:v!~1J_!~10v!~1`_!#=lA!{/$w!to&w!}oE!sV$x!}o&xQ:r!}M7:p!sw&p!#=l4s!||Q`!#=lC`O4S:yO!#=l;q!|sV`!|sL`!#=l'z!|p>y!|pG_!|pQ!tr4:z!|p>y!|pa!+CD$:{!|p3{!|pD_!|p;!#=j~!#=j'`!#=j1_!#=j%G!#=j'!~=8a!~=JbO4S:!%BR%:!%BRJb!~=0!%BR`b!#=HV!u+$}O3S:!%BR%:!%BRD!sV$;0!~W%;!%BR@bO4S;!xb&Q!#=H?!s{$!sL$GQ;!%BRJb!#=HRcO4S;3O3S;!%BR@!sN$5O2S;!%BR:;!%BRVc!#3SK!tO$!%BR%;!%BR=;!%BRGb!#3VP!tu4;!%BR=;!%BRabO4O3S;!%BR2;!%BRDb!#3V<!}eD!v~$!%AV%;:!}eJc!}e/;:!}e`c!}eA!zc%!%@m%;;!}KD!sV%<!}K&<Q;!%>|7;!%>|%;!%>|4;!%>|Qd!#<|CdO4S;=O!#<|:;!%>|Vd!|OLd!#<|&;>!|L>=!|LGc!|LQ!tr4;>!|L>=!|La!+C?$;?!|L3?!|LDc!|L9!#<z~!#<z'd!#<z1c!#<z%K!$_<0!}q9eO4S;@!{/&@!}qJf!}q/!s~9fO4!~0`f!#<oVfO4S;AO3S;!%=p%;B!~JE!sV$!&Sa%;C!};@!t-$DO!#<oD!s{%!$'z%;E!#<oIf!#<oRgO4S;FO3S;G!u-@!sN$HO2S;I!#3F:D!#3FUg!#3FK!tO$J!#3I%K!#3I=!&NAGf!#3IP!tu4;K!#3I=!&NAaf!#3I$L!#3I2L!#3ICf!#3I:!}BAg!}BEg!}Bb!+-GA!z@%!&K^%;M!}$E!sV$N!}$&NQ;I!|^7;!%E3%;!%E34!y`%!|5M!+,pC5hO4S;OO!#<L;H!|+V!+,fK5!+,f';P!|%>O!|%G!+,aP!tr5;P!|%>O!|%a!+,A$;Q!|%3Q!|%D!+,A7!#<J~!#<J'!++y15!++y%5!++y$!}N?i!}NEi!}Nb!'}0V5jO4S;RO3S;S!|o&S!}hE!sV$T!}h&!&Ou@!t-$UO!#;jE!s{$!$&o%;V!#;jIj!#;jRkO4S;WO3S;X!u-@!sN$YO2S;Z!~d;!&C|V!'}iK!tO%[!~g&\!~g>Y!~gG!'}iP!tu5;\!~g>Y!~ga!'}i$;]!~g3]!~gD!'}i7!|2@!'unA!y0%!%/Q%;^!{pE!sV$_!{p&_Q;Z!{N7;!$0z%;X!#:Z4[!z}Q!'unC5lO4S;`O!#:Z;Y!ztV!'unK5!'un';!$/&=!tm$!zqD!'unP!tr5;!$/&=!tP3!zqS!'un$;!$/&2;!$/&D!'un5!#:X~!#:X'!'uN15!'uN%5S!%KZ'!|>8m!#9JVnO4S;cO3S;!$-F%;!$-FD!sV%!$-F%;e!{I@!t-$fO!#9JE!s{$!&Fz%;g!#9JIn!#9JRo!}KDoO4S;!%:o<;f!}KV!'m4K5o!}K+!%:o=;!%:oG!'m1P!tr5;!%:o=;!%:oa!'m1$;!%:o2;!%:oD!'m15Q!4N]>63!tx%012!#C|$BQ3]O1S;kf!4cnS61O2O6S;lO3Q!4bu0Q1VQ2IO4S;m!tJ/5O2O3S;n!vG%p+03bQ1IQ;kg00MjS;o!tZ&p!tXS5o!tX%q!+bj$;kQ!sjU6!6<\$;rO3Q3q!sj&;k!v@%p-0f0g00lZS;sg03cdS;ti2I1ln10112I!xy%!x|$000i2J1e!w'$Jg03dAS;uQ;lf0O6Q;tg03d]Q;nf0O2i2K2H0pB212Ki2L1H!s[$Lf0O!44L$LQ3]Q;kQ!4ft7Q!4fo-1!};$!z-,!s8%4!wE/8O2O3!y4A:!y4,f!+fW%!wd$a>S;vQ3]f3f2O!4ckS67!4U'%!wb&!sp$4f3!spV8!sp%g03e<S;w!su$k!wm+Q;kf0f5f0i2M1p!wa212M12I!w\%!tR&5f4!tRV9O2O6!x;$!uF$f4g03eYS;x!smG!sg%6O3Q!u4%!xN%!u4%3]f0f7f1!u/E6f5!u/V:!u/$1!u/%3]f6Q2\!yF+!-g786:O4Q4!2/s'3]f7!s[F;!s[+!#Pj$3]f8!s]F<!t:,3sQ3]!sYF=!sY&Q3]!wT&9Q!wOM>O6O3S;y!#<s%6^Q6ZO1S;z!#?:86?O4S;{!#='%{!&ch%S;|!}VF2!}V42!}V3CO2S;}!#6K'!#6:0DO2S;~O3pB112Li2N4Ok18!s4$N!#6N%B012M!u|&8!u|N=O6!wo$;yQ3s!|]$!saL?O6Q;k!v]&!vU<@O4S<0!vU%<0!&g?&!vRD!xmFAO4S<1!xp$S<!w%4Q!s9$4Q;~!vs:EO2S<3!vs'!vk'012IQ!xCG!toF@!z^&S<4!tl54!tl%}!-Q:&!t1'<1O1Q10!tO2f0!{P%!u#%!4VK&Vp+02>O6!#<p5!sT$;~O3f!#9X$L!#9I$!s+$Nf:f0O6!s>%i2O2H!#9g$Of9!s>,!s8$K!#:'$2!#:5'!s@/f:f!#9#&Ki2P2_!#:_$P!t8-Ii2Q1x!s1$Qf3f2f1f0O4n2002!#5:$0102014112Q!s7&00Q;k!{/&0Q!#=$$!x+64!#BS+!w{'qO1f0Q4y!{+$rO2!t~'!sf82!sf$,4HAloQ1FQ47!4W-%Q!4Zn$!+dE:61O4S<5!wj%!-:i&60Q1Vg03fmS<6f0p+03S!'wZ;6!'p&%o!sB:!'7y862O4!zD5!#E/>!t6$3O1!#IR8!t8%9!t8;!0?~&K!&6c8!sd$20!sd>!0G%9!s_$4!tE;!$dN8!s@%i!t;=2c!#by8!s_%l!u6<2!s@:g03h@S<7!sE4!->u'62O5g03iTS<8!sk8p+02[O5p+02WOHO4!}j%p+01N!#R8%RO6!yV+5oQ1VQ<6!sA%3RQ6`Q!yz$!y;91!y;<1!y;T1!y;@1!y;<1!xU%Np+03J!y;:1!y;<!sd&!0Uu9!s_$4!tE;!y;:1!y;<!t;%2!0;99!s_%l!u6<2!s@;!y6@1O5Q!y191p!3W%$p+02V!y1$!4fe$!#3Q+3wQ3xp+03!2gxF!~D%p!2:^&;p!4CH%33p+02Sp+02OO8O4!#5,%!swF!2bu%!#54,2!ta,A!#54$9p!1i]%2ap!2GZ%2Up+02QO8!{S'f0!{5%1C!{P-61!sr,@!{U&8p+03<p!49{%3!v/$Tp+02P!ss$+043!58J$6!#Zs$g03jgS<9p+065O!74]+!{&7!7<t$!#WM%S<:!sS@+066!sS+!#U#&!#]{~!#]{$6!/&J16!/&J%5!/&J$!u_%!sg$!#Wk&!~[98!~u9!uy%S<!4TQ&F!#:89!sN'<O1S<=!#:]<8O4S<>O1S<?!#[V%!$0g<!sS%@!sN,NQ<?Q!s7$1NQ<!3?67!tV'AO2S<B!#_@$1yQ<>O1!s-$!tn$C!#X?'!xBE:!xB~!xB<!/%x16!/%x%5aO:!tT%!#vw'!x;9:O4Q!wy-!wW?;O4S<DO1S<E!wWE!sS$F!wW0EQ!s7$!w2/DO1Q!w&-!tRE<O4S<GO1S<H!tRE!sS$I!tR0HQ!s7$!tR/G!tR-!xTF>!xT~!xT<!/&/16!/&/%5e!xT/!vXA!&~n%!vRC?O4S<J!vR/!sx<!sQ$KO1Q!sV$!vq/K!vq/!t?B@O4S<L!t?H!sQ$MO1Q!sV$!t?/M!t?+!x0FB!x0~!x0<!/&&16!/&&%5i!x01!vE<BO4!vBHCO4S<NO1!sm:C!sm$!vY/N!vY,!t+EDO4S<O!t+<D!t+4O!t+&!w]FF!w]~!w]<!/&$16!/&$%5m!w]2!v2>!&VY$!v/9F!v/3!si9!&IS$!vFJI!vF4!unVI!un%3g03lHp+06Mp+06Lp+06K!sF$p+06!s?$Jf0Q1{Q;v!#UP2!7Tt89!,Gl,<PO2S<QO4Q;oQ2|O1S<RO3S<SQ1A!#C0$f0!#KW/l!w+=K!#R'=K!#Kn;K!#KnSK!#Kn?K!#Kn;K!#K0$hp+03d!#Kn9K!#Kn;!sd&!/e49!s_$!xA'!#K\8K!#K\;!t%&<Q1{!#KE9K!#KE;K!#KEBK!#KE;Kp+034O5p+030OHO4S<Ti2R2m'pB012Rp+06!}$$!-cD$JQ1KQ1!z>$CQ!7^I-p+06Bp+06Ap+06@Q1WQ1]p+06?p+06>p+06=p+06<p+06;p+06:p+069p+068Q1`Q1cQ1gQ1jQ1nQ1oQ1pQ1qQ1rQ1sp+067p+066p+06!#Io%Op+063Q1tp!tj%vp+06HQ1wQ!7YQ&p!#Ms%5>p+05:p+04bp+04^p+04Zp+04Vg00CAS<U!59P66MO2O2S<V!59S^6JO2O6S<WO2S<XO2S<!%96$g00GiS<ZQ<VO1S<[Q1NQ<ZQ3dO1S<\Q<ZQ<XO1S<]O2S<^O2S<_g00I2S<`Q11!~7$GQ<Z!sp%J6S<aQ<VQ<[Q4yQ10Q<[O2S<bQ<YQ<^g00K\S<c!s_$1!se'0!,J&$LBS<d!t>$!s%$1Ng00LbS<eQ3dQ<\!sv'\O2S<fQ<XQ<]!s:']O2OBO<p!/S$$S<gQ<_Q!vj:N!vj%h!5eN'6OO2S<i!#6n$<ZQ<hO1S<j!u~'2O1S<kQ<Z!sQ%1O2S<lO2S<mQ!ux4Q<aQ<hQ<j!tg'jO2Q<iQ<lQ!uk7Q!uf1Q<eQ32Q<k!sd'kO2S<n!tF$!tN,!sC'!t^,!uq'OO4S<oQ<m!uq%p+06P!7i^-!uV%!s=$O1Q<Z!sB-!uL$p!uG8!sV$!s^-!tM/PO1O2!sm,!sz2!sQ,!t72q!t~$!#c5$rQ<p!wq&!5^l%sQ2vO2S<s!s]'f!u~$tg01K4S<u!#;_%!wd$<sO1S<!tG/fk!t2%w!sE$u!s3%x!wq:tQ<w!w`K<sQ<v!uI'v!um,fk!tL2!um4!ta'yOBQ<u!tf'!sM+!tt&O<p,4HfkEO4S<zQ<xQ<UQ24Q1Gp,5fk_ofg00DBS<{O1!v81|!sM4E[S<}!sM3~!#G}'p,5cr_ofQ<{!th$=0!sA6}!sA%1!#Ci'!s\0!sN2!7ps-S=2!x<%p,5lv!sW-!s3&!t#&3!zY/S=4O2S=5O2S=6O2S=7O2S=8O2S=!7c4%!vn$!uW%!u,%1S=:!w'5=;!sU6}!sU%<!sU6=Q24Q!uv%!ua%=!yt,!u60O1S=>!s;0!s|&?O2S=@!{L5=AO2S=BO2S=CO2S=DO2S=EO2S=Fg00HIS=GQ<|Q=8Q=;Q=E!}29!uh/Q=:!yJ&=:!z=?<yO<S=HQ=GQ<~Q=7Q==Q=D!t-B}O1Q=<!t-'<!t-EIQ=GQ=0Q=6!s+$Cg00JXS=J!s4$0Q4yp-0Q=0O2S=KO3!sS$1Q=5!s+$BQ=J!s/$1!sN'!vO$L!sN&2Q=!wN$=Ag00K>Q=2O1!}w9=3Q=@!}wJ!x<0Q=>!ub'>O2!xB0Q=?!sA'?O2OB!xE,!#552<qO<O6S=MO6!s$%p,4HresO4S=NQ!xU$MES=O!v\0!#No$!zG5PQ=O!#:K4SO2S=QO2S=RO1S=S!se+Q!s7%TO2S=UQ=O!#3Y$!sD+!#5O%=VQ=Op+06V!tH/!s6%O2S=W!tC&!#?4US!5Qa$S=XO1S=Y!tg-X!t&%Z!td$sO1S=[!sD'!~H$\Q=O!|i4]!sI&=>O2S=^!sI%!~L1_!sI':O2S=`Q=O!#@3$=a!t,'\O2S=bQ!w8,!wm$!w83!}V'c!tV0!~+&d!t3'!~5$e!tV0!sI&f!sI'<O2S=g!tV$2O1S=h!t9'kO2S=ig01MaS=j!7p&'=k!sG&1!,8Y%1{!s?$!s1&2@O2S=l!#y/&1000S=mg00l2S=nQ2LQ42O2S=oQ!,z<$2LO2S=p!sd&42!$$V$1!'Hq$S=q!si'r!s/'s!t7'!s_$tQ;sg00m6S=u!t'%f1O3pB!$86$S2HapB012SS=vQ!sS$!t7'!t+$w!tu+!sI$xQ!tp%2MO2S=yQ!te+2M!te+2N!$BJ&S=z!s/'{!t&&!tR%2M!tR,!tL'|!tL02NO2S=}!tL1~!tL&6YO2S>0!tL,6Y!tL+6!$V3'S>!8,|&>2!tL06Y!tL4>3!tL06ZO2S>4!tL0>5Q=jQ1VQ1^O2S>6!xG'V!xR,^!xR,?!sP,7O2S>8!x]0>9f2Q4yg00mZS>:g00n@!wx'O2S>;O1S><Q>1f5Q!s3%=Q=zf8!s3&>Q=r!#5X+!s%/;vg00NJS>?g01NRS>@g01O>S>A!7wk$OgS>B!#HU$hkS>CQ!s%-g00iJS>D!#TR'>EO1S>FO2S>GQ!sh$Q!sc$!sU$DO1O2!s6'DO2S>HO3O3g01PPS>IO2Q;oQ>?!,|M$B!s0$g01Q<S>J!sY$!s+3g00OVS>KQ10O1f7g01QZS>LQ10f6O2S>MO4f7Q!s7%4O2S>NO4S>Of2!sq1!sf'!sP&!wB$P!sa-5O2S>QO4O4f1!s9&3O2S>RO4g00P4S>S!sh$g01R8S>Tg00Q6S>U!s;&0QaS>Vg00R@S>WQ>Wg00R`S>Xg00PRS>YQ!sQ&Q>VQ!sG$Q!sB$S@S>Z!wI%SaS>[!s1%R\S>!#Y+$!tv$]Q!s4&6!8#<,7!wQ%^!wZ$2S>_O3g00TNS>`!sU'!sL&2S>a!u<$U5S>bO7Q1uQ>WO1Q>T!td7Q!t{9Q!tv&0SkS>c!t-${O2S>dg013]S>e!ts-6Q>^O1S>!6;G$4Q>bO7S>g!tG_!t+'!}7$hQ>`Q!vK$!s=&>fO2S>iQ!tg&hO2S>jO3!tI+k!tIa!s|$28O2S>l!tI$h!t$+m!t$a_Q!wu,6!wu+n!t,&!t&,!sk@!v#%]Q>nO3!sv$a!sf&O8!s$'g00UU!sj,XO2S>og00V7S>pf0f2Q4yQ6mg00WIS>qO2S>rg00XU!xW%f1O3S>sO4S>ti2T4__ffpB212Ti2U8__varmap!s8$Ui2V5__wit!s5$Vi2W4__x!$7+$Wi2X4__x!,ty$Xi2Y4__x!$6f$Yi2Z4__x!#}9$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]Q!#5H7!5f;%f6O2f!#;a'f!,o'$f6Q2:f5!y?$O2S>u!sT$8!~t%vQ1Ff:f!+cZ%2:f5!sj$7!#95&!s+>12W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0p+06mQ1V!5j=%P!6Bo,6k!#Md-!6C:$50p+05jp!#]T&Bp+06NO<i2^7__arith!w3$^i2_7__sat7!$;`$_i2`!s7%68!s7$`i2a!s7&!$;R$ai2b!s7&4!s7$bi2c!s7&5!s7$c!sN'd!s=&7!s7$d!sv'e!s=&9!s7$e!tF'f!tW&!$:G$fi2g6cstr1!s6%gi2h!s6%!tw%hi2i5cstr!sl%ii2j!s5$!u+%ji2k!s5$!tI%ki2l!s5$!u9%li2m!s5$!t~%mi2n!s5$!uF%ni2o!s5$3!s5$oi2p!s5$2!s5$pi2q!s5$!te%qi2r!s5$!td%ri2s4cstr!s4$si2t5Hres!sC%ti2u5HfkE!s5%ui2v3Hb!s3%vi2w3LV!s3%wi2x4Hbd!s4%xg00h@Q1GQ!#`]%2!#Rf/>w!#ZF%!#_n$k!#F64>xO2!#Wu9VQ<[Q<bQ>wQ>x!#\`P<n!#LV?BO<Q!#_<%!#\O$!#ZU$zQ<xQ=NQ=FQ!#LU1=PQ=SQ!#Ka,!#KQ/=WQ=YQ=ZQ=[Q=\Q=]Q=^Q=_Q=`Q=aQ!#I94=cQ=dQ=eQ=fQ=gQ=hQ=iQ=kQ=mQ=oQ=sQ=vQ=xQ=yQ={Q=|Q=~Q>0Q>2Q>3Q>5Q>6Q>9Q><Q>1Q>=Q=zQ!#Aa?Q>?Q>@!#@h&!#@q1EO2Q!#@a$Q!#@\0S>y!#@_&!#?a0!#?r,!#?l+QO4S>z!#?T$!#@68!s69Pf7!s;'O4O4O4f3!s6/Q!#@5%!#<Q^DQ!6Sw$S>{!#9D/!#;0`]Q>`g00Y4S>|!s7$nQ>{!#=9'!t&D!#>{D!#=zDm!#<>I]!um$!tt+aO3S>}!#<A3Q>oQ>!#;'$T!s+$U!s+$V!#;/$!#;#$!#:w$!#:o$!#:g$!#:_$!#:W@f6f2!#:F$1Q1Nf2f7O!#:`+7O2S>~Q1Ff7Q2:f6!#:c&?!#;9$8f8O2S?1Q1Ff5Q1Nf6!sX$?2!#:]n!#VC%lO1!#:b-!#3<2kQ<Z!#Wx4kO2O2O1fKfL!#:s1O<!v_$^!s+$_!s+$`!s+$a!s+$b!s+$c!s8-d!sJ-e!s\-!#@%$g!s+$!#;_$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#@S$q!s+$!#8E%!s+$!xW%u!s+$v!s+$w!s+$x!$=\$Jp+040p+05mp+05lQ1J!#tR2D!#tR3C!#=b'A!#tR+@p!#tWD!#tRD8p!#tW0!#tR$4!#tR%3!#tR%I!#tR+f0!$gE$!u$/E!u$4Dp!u,+!u$,!#vd$p!u,@!u$E!#v|$p!u,+!u$%5!u$&4!u$&J!u$,S?3Q1Jg03mkQ1xg03o:S?4Q1{Q!#~k<o!#~k<N!#~k=N!#~k;N!#~kSN!#~k?N!#~k;!/}2$3kp+03g!#~k9N!#~k;!sd&c!#~k9N!#~kCN!#~k;!t%&?Q!#~k;N!#~k;N!#~kBN!#~k;Np+037!#~k$3!$Q='Rp!#}2/KO6f0O3i2y2ms!sG$yg040[Q1xQ1JQ3uQ1AQ1A!s/$>Q1>!s/~!s/>2!$Fz$Jf?!}2&,2ra!87S&PO2S?5!8`6,=f<f;!7br+!sN'{O2S?6f!8Zh%!2zs$!7c6V!$]a'OS?!}@$Eg041oS?8!7cP$1p!#4z$vf>!$$p,3Q24!65j$f>!#8_&O4S?9Q2!1IE%f>!}@/4!$>t=\!}@>\!}@<\!}@T\!}@@\!}@<\!#8A$9p+045!}@:\!}@<!sd&1!}@:\!}@D\!}@<!t%%3M!}@=\!}@<\!}@C\!}@<\p+03E!}@%AOHS?!3[B&!xe&<Q!$Rs%i!#7+%ap+03ep!2FP&]p!3>V&9!1F&%g043CS?;Q<!t/$Zf!5WB$g044US?<!$Su%!s=%3r!t4$O2S?=O!$~l,i2z3t6!$2X$zO2i2{3t5!s5%{O2i2|3t4!s5%|O2i2}3t3!s5%}O2i2~3a7!s5%~O2i303a!sq%30O2i313a!sq%31O2i323a!sq%32O2i333a!sq%33O2i343a2!s5%4O2i353a1!s5%5O2i363t!sD&6O2i373t!sD&7O2i383t0!s5%!32U&RO2i393ms!s=%9Q!#;9Bn!|w=M!|w>M!|w<M!|wTM!|w@M!|w<M!{6%jp+03f!|w:M!|w<!sd&!&|W9!s_$!|wAM!|w<!t%&>!|w=M!|w<M!|wCM!|w<Mp!3Ks$p+032!#;90!$9@$p+06JO6Q?3g045g!#HB$,2A!7d{$!xV8L!xV<L!xVTL!xV@L!xV<L!vm%i!~u$!xV:!sJ&a!wr:L!wr<!s_&=!wo:L!wUCL!wU<Lp+035!wU%1p+03Yp+03Qp+03Up!28|%2mp!5+V%5Np,3HA8p+05Mp+06OQ1Pp,2lop+03m!}\=L!}\%!vr<!{E9L!$h5;!s@$:!s@;!zs9!vc&9p!$Hu/Gp+06Fp,2rap!7{j`+06E!#K0;p!#K&Ip!#Jd5p!|&1p+04dp+041!#Q4$8p+044p+05bp+05^p+05ffKfJfH!#O,$!$>B9O!#Sy$>!$B-_LO2O6S??O2S?@O2S?A!$?%'?>O1S?BQ1NQ!$Ay$?@O1S?CO2S?DO2S?!$2M8Q?>Q?B!$-<%?BO2Q?AQ?D!#a@Kd!t<$fQ?@Q?C!sm'C!$>_+6O4S?FQ?E!v6;PO2S?GO2S?H!$AU+QO2S?I!uR,HO1S?J!#ce+!sI$1O2S?KO2S?L!uQ:HQ?J!tb'JO2Q?IQ?K!#ckS+06Q!tC,!$?s/!7Yf$!ua&QO4S?MQ?L!$AB+R!#f#-Q!$AB'R!$AB6?N!$AB;R!s^-!tM/RO!$AB?!$A'&3O4S?OQ?NQ!$={'=9Q=FQ!$8]1!$7g4!$6q3Q!$6l'=KQ1I!$6o$Q=0O3e!$6p==L!sR'1Q=1!sR&!$4q5?P!#g=9!$4U5U!|^%QO1S?R!$%a%<ZQ!s7%SO2S?T!#go4X!$4B1!$3>$?U!$4B\!7V=$2S?VO1S?W!tW-!$5F$?X!#i#~!#i#2g047DS?Y!$+`'?Z!$ZF+1!&S91!$Xk$57Q1^g047eS?[!s^'O2Q>7!%,%+S?\g048BS?]!sH%Q4yQ>:g048iO2S?^!$/W%1^O2eO3S?_Q24Q>8Q2GQ>7!sx&S?`Q;ug049OS?a!tp,beS?cQ?bQ?Y!$4e'?d!u,-!/ip$S?e!u0,P!u0'aQ?[!s\,fO2Q2!'&u,S?gQ?]!sF%Q!tt,a!tt&hQ24Q=lQ2GQ2@!s=$O2S?iQ;uQ?a!s|,jeS?kQ?jf0Q;sQ=tf9f0f1O2i3:1apB013:S?lQ=tQ>4pB1!s5$mf:Q>;Q=peS?nO1S?oQ>1f3!sg&>!sg%!sb'pQ=tQ=}!sb'qf?Q!s[%rQ=zf6!s[&C!s[1s!s[$w!s['tfD!s[&u!#ne8!#nb0g04:iS?v!s1%;R!sK$!/-E%2S?w!$0l,FO1S?xO2O3Q>H!#o%%S?y!sw&?y!#o5+!$0m+Q!$0h9!#n['6Q>NO4f6Q>R!s,%!sD%L!%=c$2S?zf6!#nc-f!sy>Q!sQ/!s2?!tP3!s6CM!#p=$!#p3G!s=8g04<3S?{!$+nZ!z>%|g04<WS?}Q>d!#mi&6!#nVI!$+U'EO1S?~O2S@0Q?}!#ni$g04=>Q10Q?|!sP&2!~S$!#r4,:!x~$@1!#q+'O8S@2!#pEAg04=aS@3!#rQW!u]/S@4!sVH!vK%!#NX$!$2\'!#s$g!tK?@1!t{25!#uE`i!$3i+@0Q!$3S-@6!t$a!$3H$i!su+!v8D!zq:@4!z7,g0139S@8!t]Tg04>E!$7~$naS@9!{U,2LO2S@:Q15!95c$3S@;O2!u2$]!#xC&!#w,CeQ@;!xp+S@<!#v|+!#w$'!$4+$>rQ1I!$4/%if0f2O2Q>qO3dQ>sO4S@=pB!#wNVQ!#6y4?eQ;t!#:0%@>!#:b$f2!#:a'f6O2f!&C%-!/>t&f!0PT%@?!s6,!{K&3!#x''5O2S@!/Yj%f7!sW&AQ>uQ>v!s<&!0@s$!tR+!$WT%;zf!'DB$f7!%N<&@B!#x?C!#xKOf0Q?fQ2@!#xA-!#Q2776O4S@Cf<p+02Bp!#NO&Dp!#S:%6Pp+06VO!wZ%!#x=-ei3;2zhpB213;!s8$!#x'$d!s8-!#xI$c!s8%!ut+!#Rd9lO4S@!+Lw%@D!v8&ei3<2H4!sh$<i3=2H3!s2$=i3>2H2!s2$>!t4$O!s+$K!s+$L!s+$!#y{~!#y{]p+05kQ!#NY$!#K|$!#JA-!#HX:?RQ!#G~:?UQ?WQ!#Fn~!#Fn4Q?ZQ?\Q?_Q?`Q!#Dt%dQ?gQ?hQ?iQ!#C=,?lQ?mQ!#Be,?pQ?qQ!#BA,?sQ?tQ?uQ=rp-0!}}61!#A~,!#A6/!$1t0?v!s+$!#Ay,?xO1!#Av1@E!s]&!s/9!#B0+!s$'!#B8K8!#B8$8!s=23Q!$K1%!s?'?zf8!#B@JM!sQ/!t%,P!sh2!sK8!te,!s6CLQ10f8O2!#BTL!#?pCQ!#?k9@4Q!#:XU!#?U%@:!#:'&!sj9g04>h!s?7f:O6Q!#D<W!#Bn'6Q?~O1S@FO1O2!#?e/O6O7!#A'h!#@VD!#?vD!#?I[!u~G[!uq4S@G!t>+!#>16!#=cZ!s+$]i3?4__x8pB013?i3@4__!6{I$3@!#31>!#>&68O2f6!#>&0@?!#}e&0f1Q2!&Cl$f9Q@A!#=I'!#tN$Q!#=~'!'Y7$!#={/:!#={1!#=br!$7/$pB113?!s+$@!%BQ'!#kE77!%Ir&Q?f!#lM8!sH$2@Q@C!$K]/!sQ;!#>[$N!#>[<@!xF$!#>[/p!#>UU!#jU8lO4S@!'Qa%@H!#>U&!sb$<!s+$!yx$!#>C~!#>Cv!#>>~!#>>~!#>>&f2!#XC$@I!$c#$!s3%J!$c#$!s3%K!#X]%!#<B%!#<6+L!|~$O2!#9[C<!#3a/!#3U@Q1!#H,,!%km$f0!,T,,!s?%1!s?%1!s?&!};/f!/eV96jO4flO!$PQ$!$@>~!$@>up+043p$1NQ1J!$5Z~!$5Z_!$4$$FQ!$3{/E!$3{1S@!&T2%!$3l<>!#w=<]!$%s=]!#|C;]!#|CS]!#|C?]!#|C;]!$3-$:p+046!#|C9]!$%s;!sd&2!#Mn9]!$%sC]!#}#;!t%%3N!$%s<]!#y~;]!#}DB]!#}D;]p!3VH$p+03BOH!$3i9j!$/\%bp+03fp!3JK&^p!4Ae&:!2Rm&!$3d'[!$3d%Q!$3_'!s8%!$3U-S@M!$16%z!s-&{!s-&|!s-&}!s-&~!#g;%0!s-&!#gK&2!s-&!33|%3!3Fm%3!3Z$%3!3m]%3!4%\%!$2N-!s6$9f0O1!}c~!}cY@Q!}:$!v<~!v<B!$5UB4!-m6<6PO4O1S@N!~c:PO4S@O!~f:!sC$P!~iRP!~i%S@Q!~l:!s|$R!~o:!sC$Sp+03mp+03i!~r:!sM$!2fl9!sC%Up+03!1zU9!sH%V!~{B!sK$W!~~:!sC$Xp!4:=$!#3%:P!#3%;!se$Y!#3+@PO5S@Z!#3/9Pp+039O5S@[p+035!$6#0!$,2+Mf2O7f0!|\~!|\SB!#;A+H!#;A0G!$H>7!#;><@!{\=_!#;>=_!#;>;_!#;>S_!#;>?_!#;>;_!#:X$<p+048!{J:_!#;>;!sd&!$5l:_!#;>C_!#;>;!t%%3P!{;=_!{;<_!#;>B_!#;>;_p+03H!#;>$D!#;>;l!#;>%dp!%Ug&Lp+03`p!4K#&<!#;>3]!#;>3]!#;>3!#7}~!#7}8!}B~!}BPC!}B,I!}B1HQ1vf?!$RZ8?!$RZ+!wm,?!}Q0A!}Q=`!}Q>`!}Q<`!}QT`!}Q@`!}Q<`!|k%=p+049!}Q:`!}Q<!sd&5!}Q:`!}QD`!}Q<!t%%3Q!}Q=`!}Q<`!}QC`!}Q<!|l$I!}Q%EOHS@\!xe1!}T+m!}T&ep!$Fe&Mp!$Rf&Ap+03=!}T4^f?!}T2!s8%!$RM$?!}Y/!}[~!}[8!#BRC5!{I=T!{I>T!{I<T!{ITT!{I@T!{I<!1L5$41!w|%4!t&;!{I:!sd%3!25b9!s_$!{IAT!{I<!t%&E!{I=T!{I<T!{ICT!{I<T!z\%!{I$9!#B$0!$HH+Qf6!#B$$!#7[~!#7[FE!#7[+K!#7[0JQ1vfA!#7[8A!#7[6A!{80C!{8=b!{8>b!{8<b!{8Tb!{8@b!{8<b!{8%?p+04;!{8:b!{8<!sd&!4sx9!s_$!{8Ab!{8<!t%%3S!{8=b!{8<b!{8Cb!{8<bp+03K!{8%G!#B-0A!#7X+o!#7X%gp!$q&&Op!2eD%!4Qw$?!#7X3`fA!#7X1!s8%!#7X$A!#7X~!#7X<!}G~!}GGF!$o7-!$o+/>!$o+1!$nypp+06L!~`1KQ1vfB!~`9B!~`7B!~`0D!~`=c!~`>c!~`<c!~`Tc!~`@c!~`<c!}z%@p+04<!~`:c!~`<!sd&!4u~96c!~`Dc!~`<!t%%3T!~`=c!~`<c!~`Cc!~`<!}{$L!~`%H!~`1B!~`+4!&C$%!#Mc$lp!3`5&dp!4TG&@!~`4afB!~`2!s8%!~`%B!~`~!~`<!#C2C9!{>=X!{>>X!{><X!{>TX!{>@X!{><X!#Jo%p+041!{>:X!{><!sd%3!1re9!s_$!{>AX!{><!t%&I!{>=X!{><X!{>CX!{><!#_Z$!{>%=!#C20!$dh+Uf:!#C2~!#C2:!#8`'H!#8`;@!#8`~Op+06N!#8`0MQ1vfD!#8`8D!#8`6D!|H0F!|H=e!|H>e!|H<e!|HTe!|H@e!|H<e!|H%Bp+04>!|H:e!|H<!sd&!4|b9!s_$!|HAe!|H<!t%%3V!|H=e!|H<e!|HCe!|H<ep!3}8$p+03J!#8`0D!#8`+2!#8`%jp+03np!3h#&fp!4[M&B!#8`3cfD!#8`1!s8%!#8`$D!#8`~!#8`4!~O~!~O>I!~O<Af=!~O~p+06O!~O1NQ1vfE!~O9E!~O7E!~O0G!~O=f!~O>f!~O<f!~OTf!~O@f!~O<f!}i%Cp+04?!~O:f!~O<!sd&!4~h96f!~ODf!~O<!t%%3W!~O=f!~O<f!~OCf!~O<!}j$O!~O%K!~O1E!~O,3!~O&kp+03op!3k;&gp!4]u&C!~O4dfE!~O2!s8%!~O%E!~O~!~O4!#D%:?:!#>X-!$|V+Yf>!#>X~!#>X1!~~+K!~~<Cf?!~~~p+06Q!~~1PQ1vfG!~~9G!~~7G!~~0I!~~=hO4S@]O1S@^!#3+9h!#3+;h!#3+Sh!#3+?h!#3+;h!~F%Ep+04A!#3+9h!#3+;!sd&!5$%9!s_$!#3+@h!#3+;!t%%3Y!#3+<h!#3+;h!#3+Bh!#3+;hp+03Q!#3+$MOHS@_!xk1!#3/'5!#3/%mp!#gb&Up!#lX&Ip+03E!#3/3ffG!#3/1!s8%!#3/$G!#3/~!#3/+!~G~!~G5L!~G<Df@f<!~G~06R!~G1QQ1vfH!~G9H!~G7H!~G0J!~G=i!#>G=i!~A<i!~ATi!~A@i!~A<i!}[%Fp+04B!~A:i!~A<!sd&!5&29!s_$!~AAi!~A<!t%%3Z!~A=i!~A<i!~ACi!~A<!}Y$R!~A%N!#>G0H!~>,!%G2'p+042p!3xz&jp!$>^&F!~>4gfH!~>2!s8%!~>%H!~>~!~>+!#>?:@\!#>?-!%<x+]fB!#>?~!#>?$!~m+N!~m<FfBf>!~m~06T!~m1SQ1vfJ!~m9J!~m7J!~m0L!~m=k!~m>k!~m<k!~mTk!~m@k!~m<k!~/%Hp+04D!~m:k!~m<!sd&!2k99!s_$!~mAk!~m<!t%%3\!~m=k!~m<k!~mCk!~m<kp+03T!~m%P!~m1J!~m,8!xg&0p!%D+%3Xp!#gK&Lp+03H!~m4ifJ!~m2!s8%!~m%J!~m~4!#=}~!~,,O!~,<GfCf?!~,1;!~,qU!~,1TQ1vfK!~,9K!~,7K!~,0M!~,=l!~,>l!~,<l!~,Tl!~,@l!~,<l!}G%Ip+04E!~,:lO4Q@!~O$AQ@D!}WBl!}W<!t9%3]!}W=l!}W<l!}WCl!}W<!|r$U!}W%QOHS@`!x71!}Z+9!x<&1p!#m9%!%Sd$mp!$6;&I!}Z4jfK!}Z2!s8%!}Z%K!}Z~4!#q]CE!zS=d!zS>d!zS<d!zSTd!zS@d!zS<d!zS%Ap+04=!zS:d!#9Z;!sd&9!#9Z9d!#9ZCd!{%<!t%%3U!{%=d!{%<d!{%Cd!{%<d!zA$!{%%I!#q]0!&zj+afF!#Bj{!#7Z'Q!#7Z;IfEfA!#7Z0=!#7ZpW!#7Z0VQ1vfM!#7Z8M!#7Z6M!|,0O!|,=n!|,>n!|,<n!|,Tn!|,@n!|,<n!{G%Kp+04G!|,:n!|,<!sd&!53\9!s_$!|,An!|,<!t%%3_!|,=n!|,<n!|,Cn!|,<np+03W!|,%S!#Ba0M!#8,+;!xg&3p+047p!41m&op!'Sc'!#8,3lfM!#8,1!s8%!#8,$M!#8,x!}t~R!}t<JfFfB!}t1>f:!}toX!}t1WQ1vfN!}t9N!}t7N!}t0P!}t=o!}t>o!}t<o!}tTo!}t@o!}t<o!}6%Lp+04H!}t:o!}t<!sd&!55b9!s_$!}tAo!}t<!t%%3`!}t=o!}t<o!}tCo!}t<!}7$X!}t%T!}t1N!}t,<!xg&!ut$8p+03\p!#Mf%!$5|$L!}t4mfN!}t2!s8%!}t%N!}tw!#Y6;_!#=J-Pp+06!{{$efJ!#=Jr!~K+T!~K<LfHfD!~K1!75M/!~KeZ!~K1YQ1vfP!~K9P!~K7P!~K0R!~K<71!~K=7!'_~;7!'_~S7!'_~?7!'_~;!t8$!3:?%4!'_~97!'_~;!sd'!'_~9!s_$!~K@7!'_l;!t%&3b!~K<7!'_U;7!'_UB7!'_U;71p!4PR$p+03V!~K1P!~K,>!xg&6p!%#u%3^p!#du&Rp+03N!~K4ofP!~K2!s8%!~K%P!~Kq!}cuU!}c<MfIfE!}c1!5^g$!}cl[!}c1ZQ1vfQ!}c9Q!}c7Q!}c0!'px<7!'px=7!'px;7!'pxS7!'px?7!'px;!t8$!3>t%4!'px97!'px;!sd'!'px9!s_$!}cA!'pf;!t%&3c!}c=!'pO;!s@$!}c@2!}c<!|~$!'pE$3W!}c1Q!}c,?!xg&7p+04;p!4E3%43p!$-{&O!}c370fQ!}c1!s8&!}c%Q!}co!#=$;`!#=$-!'-7$p+06ifN!#=$i!~:+W!~:<OfKfG!~:1!5_X%!~:k]!~:1\Q1vfS!~:9S!~:7S!~:0U!~:=4!~:>4!~:<4!~:T4!~:@4!~:<4!}T%Qp+04M!~::4!~:<!sd&!5:69!s_$!~:A4!~:<!t%%3e!~:=4!~:<4!~:C4!~:<!tC$]!~:%YOHS@a!xe1!~=+A!xj&9p!$w-%3ap!#dN&Up+03Q!~=42fS!~=2!s8%!~=%S!~=i!}UlX!}U<PfLfH!}U1!5}U&!}Uj^!}U1]Q1vfT!}U9T!}U7T!}U0V!}U=5!}U>5!}U<5!}UT5!}U@5!}U<5!|o%Rp+04N!}U:5!}U<!sd&!5<?9!s_$!}UA5!}U<!t%%3f!}U=5!}U<5!}UC5!}U<!|m$^!}U%Z!#<i0T!}R,B!xg&:p+04>p!%Ds%46p!$,E&R!}R43fT!}R2!s8%!}R%T!}Rg!#nXCQ!zf=0!zf>0!zf<0!zfT0!zf@0!zf<0!z$%M!#8\$4!t&;!zf:!sd&E!zf:0!zfD0!zf<!t%%3a!zf=0!zf<0!zfC0!zf<0!#96$!#8\$!#nX0Xp+06Wp+06mfR!#B2`!#7R'Z!#7R;RfNfJ!#7R0F!6@_'!#7Rg`!#7R0_Q1vfV!#7R8V!#7R6V!{j0X!{j=7!{j>7!{j<7!{jT7!{j@7!{j<7!{+%Tp+04P!{j:7!{j<!sd&!5B{9!s_$!{jA7!{j<!t%%3h!{j=7!{j<7!{jC7!{j<7p+03`!{j%\!#7R0V!#7R+D!xg&<p!$uo%3dp!#cQ&Xp+03T!#7R35fV!#7R1!s8%!#7R$V!#7R`!}Ac[!}A<SfOfK!}A1!6+x'!}Aia!}A1`Q1vfW!}A9W!}A7W!}A0Y!}A=8!}A>8!}A<8!}AT8!}A@8!}A<!+<?%U!#<D$4!t&;!}A:!sd&!5E%9!s_$!}AA8!}A<!t%%3i!}A=8!}A<8!}AC8!}A<!|\$a!}A%]OHS@b!xe1!}D+E!xj&=p!$,>%3ep!#LS%!$1l$U!}D46fW!}D2!s8%!}D%W!}D_!#WK;a!#<?-\p+06[p+071fV!#<?W!}s+]!}s<UfQfM!}s1I!6B:+!}sgc!}s1bQ1vfY!}s9Y!}s7Y!}s0[!}s=:!}s>:!}s<:!}sT:!}s@:!}s<:!}5%Wp+04S!}s::!}s<!sd&O!}s::!}sD:!}s<!t%%3k!}s=:!}s<:!}sC:!}s<:p+03c!}s%_!#<60Y!}p,G!xg&?p!$mt%3gp!#bW&[p+03W!}p48fY!}p2!s8%!}p%Y!}pY!}0Z^!}0<VfRfN!}01J!#FB,!}0fd!}01cQ1vfZ!}09Z!}07Z!}00\!}0=;!}0>;!}0<;!}0T;!}0@;!}0<;!|J%Xp+04T!}0:;!}0<!sd&!&Dy:;!}0D;!}0<!t%%3l!}0=;!}0<;!}0C;!}0<!|K$d!}0%`!}01Z!}0,H!xg&@p+04Dp!%9_%4<p!$&k%3X!}049fZ!}02!s8%!}0%Z!}0W!#;r;b!#;r-`p!%bf%75fZ!#;rN!}_+`!}_<XfTfP!}_1L!88J,!}_ff!}_1eQ1vf\!}_9\!}_7\!}_0^!}_==!}_>=!}_<=!}_T=!}_@=!}_<=!|y%!+8=$!}_:=!}_<!sd&R!}_:=!}_D=!}_<!t%%3n!}_==!}_<=!}_C=!}_<=p!5&K$p+03b!}_1\!}_,J!xg&Bp!$k>%3jp!#aW&^p+03Z!}_4;f\!}_2!s8%!}_%\!}_Q!|wQa!|w<YfUfQ!|w1M!#Ed-!|weg!|w1fQ1vf]!|w9]!|w7]!|w0_!|w=>!|w>>!|w<>!|wT>!|w@>!|w<>!|9%[p+04W!|w:>!|w<!sd&S!|w:>!|wD>!|w<!t%%3o!|w=>!|w<>!|wC>!|w<!|:$g!|w%c!|w1]!|w,K!xg&Cp+04Gp!%1-%4?p!5GH&[!|w4<f]!|w2!s8%!|w%]!|wO!#k-C]!zN=<!zN><!zN<<!zNT<!zN@<!zN<<!yh%Yp+04U!zN:<!zN<!sd&!5e#97<O4S@c!zQB<!zQ<!t+%3m!zQ=<!zQ<<!zQC<!zQ<<p+03e!zQ%a!#k10dp!%Uz%79f^!#@|E!#6z'c!#6z;[fWfS!#6z0O!6Jn+f7!#6zdi!#6z0hQ1vf_!#6z8_!#6z6_!{R0a!{R=@!{R>@!{R<@!{RT@!{R@@!{R<@!zl%]!{W$!{R:@!{R<!sd&!5^=9!s_$!{OA@!{O<!t%&1!{O=@!{O<@!{OC@!{O<@p+03i!{O%eOHS@d!xe1!#6}'M!xj&Ep!$n@%!%4|$Ap!%zG&]!#6}3>f_!#6}1!s8%!#6}$_!#6}H!|iHd!|i<\fXfT!|i1P!#J`-!|iX4!|i/j!|i1iQ1vf`!|i9`!|i7`!|i0b!|i=A!|i>A!|i<A!|iTA!|i@A!|i<A!{$%!+[z$!|i:A!|i<!sd&V!|i:A!|iDA!|i<!t%&2!|i=A!|i<A!|iCA!|i<!|%$j!|i%f!#@e0`!|f,!,4B%!%6q$Jp!%3L&Bp!&K+&^!|f4?f`!|f2!s8%!|f%`!|fG!#U/;d!#;1-hp+06gp+07=fb!#;1<!}=+f!}=<^fZfV!}=1R!9<z,:!}=X6!}=/l!}=1kQ1vfb!}=9b!}=7b!}=0d!}==C!}=>C!}=<C!}=TC!}=@C!}=<C!{T%`p+04\!}=:C!}=<!sd&!5jG9!s_$!}=AC!}=<!t%&4!}==C!}=<C!}=CC!}=<Cp+03l!}=%h!}=1b!}=,P!xg&Hp!$fm&0p!#_`&dp+03`!}=4Afb!}=2!s8%!}=%b!}=A!|U?g!|U<_f[fW!|U1S!#DY-!|UX7f3!|U,m!|U1lQ1vfc!|U9c!|U7c!|U0e!|U=D!|U>D!|U<D!|UTD!|U@D!|U<D!zl%ap+04]!|U:D!|U<!sd&!5n49!s_$!|UAD!|U<!t%&5!|U=D!|U<D!|UCD!|U<!{p$m!|U%iOHS@e!xe1!|X+Q!xj&Ip!$<j&1p!#Df%!&@/$a!|X4Bfc!|X2!s8%!|X%c!|X?!#:g;e!#:g-lp!%=S%7Aff!#:g3!}/+i!}/<af]fY!}/1U!99u,=!}/X9f5!}/,o!}/1nQ1vfe!}/9e!}/7e!}/0g!}/=F!}/>F!}/<F!}/TF!}/@F!}/<F!{F%cp+04_!}/:F!}/<!sd&[!}/:F!}/DF!}/<!t%&7!}/=F!}/<F!}/CF!}/<Fp+03o!}/%k!#:^0e!}+,!,/'%!%,>$Op!%%q&Gp!%h_&c!}+4Dfe!}+2!s8%!}+%e!}+9!|D6j!|D<bf^fZ!|D1V!#C~-!|DX:f6f2!|D&70!|D1oQ1vff!|D9f!|D7f!|D0h!|D=G!|D>G!|D<G!|DTG!|D@G!|D<G!z[%dp+04`!|D:G!|D<!sd&!5zI9!s_$!|DAG!|D<!t%&8!|D=G!|D<G!|DCG!|D<Gp+040!|D%l!|D1f!|D,T!xg&Lp!5+H%!%$A$Hp!,4e'!|D4Eff!|D2!s8%!|D%f!|D7!#gbCi!z6=H!z6>H!z6<H!z6TH!z6@H!z6<!,Y;$4ep+04a!z6:H!z6<!sd&!5|_9!s_$!z6AH!z6<!t%&9!z6=H!z6<H!z6CH!z6<Hp+041!z6%m!#g_/70p!%/g%7Efj!#?k&!#6D'l!#6D;df`f\!#6D0X!9<>,@!#6DW<f8f4!#6D&2!#6D/71Q1vfh!#6D8h!#6D6h!{40j!{4=I!{4>I!{4<I!{4TI!{4@I!{4<I!yK%fp+04!0{&9!sd$20!sd>^!{4:I!{4DI!{4<!t%&:!{4=I!{4<I!{4CI!{4<Ip!5hm$p+03n!#6D0h!#6D+V!xg&Np!$g<&6p!#]c&!+0'$!#6D3Gfh!#6D1!s8%!#6D$!;eW/!'5b%!|3$m!|3<efaf]!|31Y!#Hq-!|3X!$Gm$1!|3%3!|312Q1vfi!|39i!|37i!|30k!|3=J!|3>J!|3<J!|3TJ!|3@J!|3<J!zJ%gp+04c!|3:J!|3<!sd&_!|3:J!|3DJ!|3<!t%&;!|3=J!|3<J!|3CJ!|3<Jp+043!|3%o!|31i!|3,W!xg&Op!55s%!%&b$Kp!+MK'!|34Hfi!|32!s8%!|3%i!|10!#?IB!+1w<7L!z->!+6};7!+6}S7!+6}?7!+6};!t8$+04ip+04!+6}9!sd$20!sd>!62m9!s_$!z-A!+7a;!t%'=!z-=!+4`;7!+7~B7!+7~;7Lp+04!+7~$41!#?I04p+073p+07Ifn!#?I$IQ1Jfo!#66;gfcf_!#660[!9>b,C!#66W!$at$3!#66$5!#6604Q1vfk!#66/3s!+Zu+!tp5hfdf`!tp1\!#A7-!tpX!7}-&!tp$6!tp15Q1vfl!tp,Q1J!#8%+m!#8%+S@f!~H,m!||0!+Zf<7!+Zf=7!+Zf;7!+ZfS7!+Zf?7!+Zf;!t8$+04kp+04!+Zf97!+Zf;!sd'!+Zf97!+ZfC7!+Zf;!t%'!+Zf<7!+Zf;7!+ZfB7!+Zf;7Np+04!+Zf$43!#8+0m!#8++[!xg&Sp!$[k&;p!#8;%!%\c$k!#8+3Lfm!#8+1!s8%!#8+$m!#8&+S@g!#8/D5!'?/<7P!z1>P!z1<P!z1TP!z1@P!z1<!5Xc$4mp+04!'>u9!sd$20!sd>!'>o9!s_$!z1AP!z1<!t%&!'>f<!te%2!s@;!z1@P!z1<Pp+049!z1%!'>],S@hp!$jU%77p+07Mf1O7!'Uf&012y!#4U+l!#EX6l!#4R/!+T#<7!+T#=7!+T#;7!+T#S7!+T#?7!+T#;!t8$+04jp+04!+T#97!+T#;!sd'!+T#97!+T#C7!+T#;!t%'!+T#<7!+T#;7!+T#B7!+T#;7Mp!61l$p+042!#4R0l!#4R+Z!xg&Rp+04Vp!%3Q&Np!&\]&j!#4R3Kfl!#4R1!s8%!#4R$l!#Nc2@fQ@g!#4X+!zn4!#=z;jfffb!#=z0^!9Ay,F!#=zW!$ec%!#=z$8!#=z07Q1vfn!#?l,7f!;xP%fo!|I7p!#6j/2!|I=Q!|I>Q!|I<Q!|ITQ!|I@Q!|I<Q!z`%n!|N$!|I:Q!|I<!sd&f!|I:Q!|IDQ!|I<!t%&B!|I=Q!|I<Q!|ICQ!|I<Q!{n$!|I%6!|I1p!|I,^!|I&!|D$Zp!$Z>%!|X%2!#Xk$!|I3Ofp!|I2!s8%!|I%p!|G1!t?%q!y{03!y{=R!y{>R!y{<R!y{TR!y{@R!y{<!5gX$4op+04k!y{:R!y{<!sd&g!y{:R!y{DR!y{<!t%&C!y{=R!y{<R!y{CR!y{<!y>$;!y{%7!y{1q!y{,_!y{&Wp!$Z{&?p!#E%&3!#V[$!y{3Pfq!y{2!s8%!y{%q!#UtJ5!'AH<7!'AH=7!'AH;7!'AHS7!'AH?7!'AH;!t8$+051p+04!'AH97!'AH;!sd&4!'AH97!'AHC7!'AH;!t%'!'AH<7!'AH;7!'AHB7!'AH;7Tp+04!'AH$49OHS@i!#Uw-<p!$sH%7!&1S<nfjff!#<{0b!#<}-!#<{W!8'Y&O!tT$!#<{0;Q1vfr!#<{1!ze%sQ1VQ@i!|@/t!|@,b!|@&Zp!$JV&Bp!#7L&6p+042!|@4Sft!|@2!s8%!|@%t!#7;4u!t=,c!t=&!}R$_p!$b&&!}f$7p+043!t=4Tfu!t=2!s8%!t=%u!}UJ!'/k<7!'/k=7!'/k;7!'/kS7!'/k?7!'/k;!t8$+055!#QY$4!t&;!}U:!'0Q%!'/k97!'/kC7!'/k;!t%'!'/k<7!'/k;7!'/kB7!'/k;7Xp+04!'/k$4!'/k07@p+07?p+07!%s#<rfnfj!}R1f!}T/!}RX!7s#&!}R$@!}R1?Q1vfv!}R8w!|$,e!|$&]p!$A%&Ep!$g8&!,,^$!|$4Wfx!|$2!s8%!|$%x!}=,!sX+Xfy!sX2!s8%!sX%y!|XH!,1M<7!,1M=7!,1M;7!,1MS7!,1M?7!,1M;!t8$+059!#=F$4!t&;!|X:!sd&!,1M97!,1MC7!,1M;!t%&4!,1M<7!,1M;7!,1MB7!,1M;7\!y}$!|X%A!|X1Dp!$Nv%7Y!|X<vfrfn!|X1j!|Z/!|XX!$:8%!|X%D!|X1CQ1vfz!|X2!{C+Z!>4R&!{C+[f|!{C+!>F@'!sD+\f}!sD+}!{_F!'fU<7!'fU=7!'fU;7!'fUS7!'fU?7!'fU;!t8$+05=!#;P$4!t&;!{_:!sd&!'fU97!'fUC7!'fU;!t%&4!'fU<7!'fU;7!'fUB7!'fU;7`p+04!'fU$4E!{_1Hp!$:Y%7!%Ik<zfvfr!{_1n!{a/!{_X!#ZF%!{_%!'xk07GQ1vf~!{_3!{/'^p!>+i%!{2$!60Z$2g04?LS@jQ!%,pC!s/~!+-J&!$,T&!vp;p!=kN&I!62m$!vy/!uF$f|fx!8$O&!v|X!8tM%!v|%!&;u07Y!,PH$1!&1;,!xi<>f=!&{O2;!&ob-!tkX4!$xx$!tk<f0!$/K2!#5K'o!<M/$!#5,,!s8+!#50$0O2S@kQ!#iM'0!#v|-l!#5?7!&>><8!&>>=8!&>>;8!&>>S8!&>>?8!&>>;!t8$+05Np+05!&>>98!&>>;!sd'!&>>98!&>>C8!&>>;!t%&4!&>><8!&>>;8!&>>B8!&>>;81p+04!&>>$4VO!1wz%!s$%!#5I$!$xD<!s-$!'Eje!s-$!'s`'f}Q!#4B~!#4B?!#49KLp!6[X+!#492@f{!7{i+!~LX!8P|%!~L%Y!~L1X!#49%P!#49D!tw$!#4<~!tn;!#4<=n!#4<3!s8+!#42$!#3x9!%{$<8!%{$=8!%{$;8!%{$S8!%{$?8!%{$;!t8$!,C6%5!%{$98!%{$;!sd'!%{$98!%{$C8!%{$;!t%&4!%{$<8!%{$;8!%{$B8!%{$;80p+04!%{$$4U!#3x~!#3xBfy!#3p~!#3p7!#3gKKp!6d2'!}t1~!#E2$!#aw+!}tT!#EY%!}t%!&a;07W!#3d%O!#3dH!tt%!#3g~!tq9!#3g=m!#3g3m!#3gG!&cF<7!&cF=7!&cF;7!&cFS7!&cF?7!&cF;!t8$+05Lp+05!&cF97!&cF;!sd'!&cF97!&cFC7!&cF;!t%&4!&cF<7!&cF;7!&cFB7!&cF;7op+04!&cF$4T!#3g~!#3g:fu!#3_~!#3_-!#3VKJp!6]K'!}c1}fy!8Fa+!}cX!9Vd%!}c%!&xa07V!#3V%N!#3VH!tt<!#3Yq!tt6!#3Y=l!#3Y3l!#3YG!&zo<7!&zo=7!&zo;7!&zoS7!&zo?7!&zo;!t8$+05Kp+05!&zo97!&zo;!sd'!&zo97!&zoC7!&zo;!t%&4!&zo<7!&zo;7!&zoB7!&zo;7np!6FM$p+04S!#3Y~!#3Y2fq!#3Q~!#3HN!#Yo%+01!','1!#Yo,fd!}RX!91M%!}R%V!}R1U!#3H%M!#3HH!tt>!#3Ho!tt6!#3H=k!#3H3k!#3HG!/14<7m!#3H=m!#3H;m!#3HSm!#3H?m!#3H;m!~b%J!#X}$4!t&;!#3H9!sd&B!#3H9m!#3HCm!#3H;!t%%4^!#3H<m!#3H;m!#3HBm!#3H;m!#YW$5p+04R!#3H~!#3H&fm!#3@x!#37K!75G,!}A1!#Xm,fc!}AX!9FN%!}A%!'Ip07T!#37%L!#37H!tt@!#37m!tt6!#37=j!#373j!#37G!'K~<7!'K~=7!'K~;7!'K~S7!'K~?7!'K~;!t8$+05I!#X<$4!t&;!#379!sd&!9RK9!s_$!#37@!'LT;!t%&4!'LT<7!'LT;7!'LTB7!'LT;7l!#Xn$5p+04Q!#37~fi!#3/o!~~L!7=8&!},1!#X+,!$P|$!},T!$#B%!},%!'`t07S!~{&K!~{I!tq?!~xl!tq6!~x>i!~x4i!~xH!'c#<7!'c#=7!'c#;7!'c#S7!'c#?7!'c#;!t8$+05H!#WM$4!t&;!~x:!sd&!'c#97!'c#C7!'c#;!t%&4!'c#<7!'c#;7!'c#B7!'c#;7k!#X#$!~x$P!~xwfe!~pg!~gL!7Es&!|t1!#W=,fa!|tX!9hW%!|t%S!|t1R!~g&J!~gI!tqA!~gj!tq6!~g>h!~g4h!~gHK!~g=j!~g>j!~g<j!~gTj!~g@j!~g<j!~%%G!#V[$4!t&;!~g:!sd&?!~g:j!~gDj!~g<!t%%4[!~g=j!~g<j!~gCj!~g<j!#W5$!~g$O!~gofa!~_^!~VL!7M7&!|c1!#VK,!%#9$!|cT!%#`%!|c%!+'|07Q!~V&I!~VI!tqC!~Vh!tq6!~V>g!~V4g!~VH!+-/<7!+-/=7!+-/;7!+-/S7!+-/?7!+-/;!t8$+05F!#Ui$4!t&;!~V:!sd&!+-/97!+-/C7!+-/;!t%&4!+-/<7!+-/;7!+-/B7!+-/;7i!#VC$!~V$N!~Vgf]!~NU!~EL!7cz&!|R1!#UY,!%4J$!|RT!%4q%!|R%!+Bd07P!~E&H!~EI!tqE!~Ef!tq6!~E>f!~E4f!~EH!+Do<7h!~E>!+Di;7!+DiS7!+Di?7!+Di;!t8$+05E!#Tw$4!t&;!~E:!sd&!+Di97!+DiC7!+Di;!t%&4!+Di<7!+Di;7!+DiB7!+Di;7h!#UQ$!~E$M!~E_fY!~=L!~4LCf~!?kz$!|>,!#Tg,f^!|>X!$^_%!|>%P!|>1O!~1&G!~1I!tnx!~-0!tn6!~->e!~-4e!~-HH!~-=g!~->g!~-<g!~-Tg!~-@g!~-<g!}H%D!#T,$4!t&;!~-:!sd&<!~-:g!~-Dg!~-<!t%%4X!~-=g!~-<g!~-Cg!~-<g!#T_$!~-$L!~-WfU!}~C!}uLBf}fy!|,1!#Su,!%Y\$!|,T!%Z'%!|,%!+df07N!}u&F!}uI!tnz!}u-!tn6!}u>d!}u4d!}uH!+fn<7!+fn=7!+fn;7!+fnS7!+fn?7!+fn;!t8$+05C!#S;$4!t&;!}u:!sd&!+fn97!+fnC7!+fn;!t%&4!+fn<7!+fn;7!+fnB7!+fn;7f!#Sm$!}u$K!}uOfQ!}m:!}dLAf|fx!{t1!#S',!%mO$!{tT!%Se%!{t%!+zu07M!}d&E!}dI!tn|!}d+!tn6!}d>c!}d4c!}dH!+|}<7!+|}=7!+|};7!+|}S7!+|}?7!+|};!t8$+05B!#RI$4!t&;!}d:!sd&!+|}97!+|}C7!+|};!t%&4!+|}<7!+|};7!+|}B7!+|};7e!#R{$!}d$J!}dGfM!}\1!}SL@f{!@@W$!{c,!#R9,f[!{cX!97p&!{c$M!{c1L!}S&D!}SI!tn~1!tn<!}S>b!}S4b!}SH!+F=<7!+F==7!+F=;7!+F=S7!+F=?7!+F=;!t8$+05A!#QW$4!t&;!}S:!sd&!+F=97!+F=C7!+F=;!t%&4!+F=<7!+F=;7!+F=B7!+F=;7d!#R1$!}S$I!}S?fI!}K$!}BH!$X%$!{O1!#OW,!&9[$!{OT!%;V%OOS@mp!{C$!{R0K!}B&C!}B1!sR<!{~>a!{~4a!{~H!,J4<7!,J4=7!,J4;7!,J4S7!,J4?7!,J4;!t8$+05@!#OO$4!t&;!{~:!sd&!,J497!,J4C7!,J4;!t%&4!,J4<7!,J4;7!,J4B7!,J4;7c!#P%$!{~$H!{~7p+01Bg00:2S@n!{uB}fyfu!{u1!#MW,!&Kp$!{uT!9Rx&Op!{7$!{F0J!{r&!,R?,S@oQ@o!{O2`!sK$O3S@p!{U0!s>,qQ!$yT&!s9%2S@rQ!$yW&p!$U5%!$yZ's!{}%!tI&!|$-!,^p<7!,^p=7!,^p;7!,^pS7!,^p?7!,^p;!t8$+05?!#MZ$4!t&;!|$:!sd&!,^p97!,^pC7!,^p;!t%&4!,^p<7!,^p;7!,^pB7!,^p;7b!#N4$!|$$GOHO4S@tO2S@uO2S@vO2S@wO2Q4yQ1JQ@oO2Q@nQ@pQ@wf5!s1$qQ@vf1!s1$rQ@uf0!s1$sQ@tfAf=!-Uw+!s$Ai3A3MI!-Ng$Ai3B3WM!s3%!;HK$2n20!1Dj$1012!s/$!%k|%Li3C3MU!sS%C!sSED3ZP!sS%D!sS+1!sS;E3G!1+O$3E!sS'1!sS<F3ST!sS%F!t$Cfp!1,D$!s2$!t#B!#=E%!sx612Q!sL1{!sLH|!sLH}!sLH~!sLG30!sLH1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLCi3G2m!z&%G!wnHyO!tn%6!s:/!-r?$?fS@x!0_31!#8R-yg04A:S@!#8;'!#7L$!/0KRK!1EX$O3f!1Rj+24!A+V&f1O2S@{!-N$$!?uD$O1Q@xQ!tE3??O3f1!sh1Q1Vf2O2S@|Q2Gf2Q<!+:t$1Q;sO2f0!t82!-qE$f3!t5@!uTSOO2S@}O6S@~O3f4O2g04BK!94jS6PO7!tQ'!1;_8!-?|$A0Q1NQA0Q46O2SA1f5g04Cd!t;U!1H]$!vf'A0f!3DZ$f5QA!1R}$1!1<Q0!tc9!%ql$1!w0,f0!-t^+1N!1<p$!#BL$!0'o$!1<q+N!tN/1Vf!5eF$f6Q47!wd'n!sG0!s~+!xT-!/?V%?Q!/BO_R!/8,%A2O2SA!3HX%?S!/BD+A2O1SA4O2SA5O2SA6!/?q9QQ?S!/?q&SO2QA3QA5!/BDSA2QA4!sm&A4!/?a+<O4QA6!/BA:VO!u4$7!/B>+WO2SA8!/B>'A7O1SA9!/B>/WO1O2SA:O2SA;!uK9A7QA9!t\'9O2QA8QA:!/B>VW!tC,!/@o/W!/B>-WO4QA;!/B;+X!/B;8X!/B;6A<!/B;;X!s^-!tJ/X!/B;H9O4QA<!-_]A!/@O6[!w\%=!0MZ-A=O1O2!-`-4^!/@F1^!sM'!{<Y[!{<'>!tK0>!s|%!-xM~!-xM~!-xM'!z4,!-ak3!-vu;3!s65RO4O4f2!-uk,1!s2,!-bTB!/0P:!-tdX>`Q!0=8'SA?!sVBnQ>e!0#s&]!/0j&IO2!/7k+7SA@O!-rcD!-qK+!uEQ!tpX<P!tp2AO6!-r^P!xf,!#9g&!~Y$B!#?$%Nf!u}&2O2!-pv+1IQ10f3!/016f2!#>W,Nf2!tq%!sd/!-q;@f0Q@cfaQ1Vf!}l$\O!08}$!-oIZ!#;9-!4:v$fW!#;9'!-o2~!-o2~!-o2+;uO4i3H2X1pB213H!s+%i3I2HxpB013!1`F$P!#F['!1mO&!#M3'Q@xQ<Sf1O2e!sW-Qg04E@Q<S!#FO%@y!#Ca3<WO3O3O2eQ1A!#Y0'6If0O3!#Y#'6Jf1O3g04FS!/dT+p!+me&Kf2Q<Sp,!/`'$!&kC$2f1f0g04GkQ1VQ<QQ<RQ?G!?1O,6PO2SAC!#H$%!0j0'Vf!-n8'!xL%g00`dSADQ24Q!#G7&2=!zH$1~g04ICSAEf1O1!s5%J^!#9^-RO2SAF!{q%G!sG%L3!tS/!sG$Hf1O2g04MJQ!s2%O2SAIO2SAJO2QADQ!t/&AJg00a^SAKQAGQA!#gW$!}&$3u!}3,!1Yd11f0O!1`,/TO!7S#&Ff1!|s0!xJ$!s$%i3J1n!x6$J!#_w%MQ1V!t?,!t64!vX%4Q=!+]t%!#Ir&1N!vr&O!#`j'3JQ2IQ@n!1Ws+A!=E_&!wG$!-r@'2JO2O2fO!#B:/AFO2SAL!#E0/@~O2SAMO2SAN!#B7+LO1SAO!#D],MO1SA!xe$QO2SAR!#B89LQAO!#B8&OO2QANQAQ!#D]TMQAP!sm'P!#B$+9O4SASQAR!uL&=R!#DI+TO2SA!27<%=T!#DA/T!#B%$UO2SAV!0j<9RQ=T!0iB&TO2QATQAU!#DAVT!tC,!#Bu/T!#DA-TO4SAWQAV!#DD+U!#DD8U!#DD7X!#DD;U!s^-!tM/U!#DDH6O4SAYQAX!#DGUX!}3%ZO1SA[!#B},Z!u&%\!#DM4[!#DM1[!sP%]!#DP\X!#DP&^O1SA_!tT-^!t&%`!#DV~!#DV3@IQ>1Q@JQ=zQ!-~P'!#Cf;?z!#C0-SAa!#C3BAA!#@w'A@!#?XHQ!#42'!#?F/!#>`'!#52&!x9$b!#46&f1!#?h'!#>s4f0fOQ1VfNO!0PF$!0?|~!0?|w!s$$3O!1jr%!#<l,NhQ?GQ!#;/%O3O8O<i3K3WM!0#x$Ki3L3MU!s3%Li3M3m'!s3%MQ1AQ<T!#=%+Jf1!#=%-Kf2!%wY'3O2g04P?p!07P%6Mf4p+06Of5p!'Ir&0p!,Tc&!1:`&!/u+7OO4SA!&3a%!+&y%p+03Tp+03!/4P9!sZ%!9oF9!sC%!9cO9!sC%f!#m9&p!-eU'p!1Zk&4p+030p!=g5&dp!9+g&\p+02X!1[#+p+02Lp+053p!&Cr%2Dp+02@f2f!#ZS%Q1{Q!1\{&f5!#qv$f!v:$1Q@NQ@OQ@PQ@QQ@RQ!-s@/@TQ!-rd&!-rJ,@WQ!-qn-!23G&1{Q!2KI?Q@YQ@ZQ!-p|21f3!1Dk<OO4!v;$60!1^>&f4!#t,&!sZ7!1D^WOO5SAgO5SAhO4SAi!t@$40Q6`QAi!#tp7QA!$Z&8!s>$!#tlM!sV$!#tj9!t2&9!t29!{8+!#tf5!s`%Adp!{S$Ae!#t6=!sQ%!#t44!t3+@!#t28!s^%!#t04!s>%!#t->6O!#t-:6O!{b$O5!{d$OHO4e!xa/!9-c;!~H,!~C01{QA!ut/p!|q'!|l%O@O4eg04Qf!s}:QAg!sy0!t0%d!~~0!t0&Af!t'+<g04SF!uu?!sg&!s~4Ac!s~@!~]$OC!~A$OCQ4y!ys'!#e^7OO4O!0x/$4ThSA!3%x%O1!2>N8!sU+Q!sP-!2=+7!sP,!?uv+!{D%O2SAk!#}78!t\/V<!sA,O2!1j\9!t3+!1P6;!sH/!$#G7!sH04!td@Q1?QAkO1g04WQSAl!sR@6mg04Xc!sJ@;kQ@~O2g04Z6!sO3QAgg04[R!sg8!y1%2HQ!#Hu$!#Fb$!#E#FA[Q!#DP:A]QA_Q!#C@~!#C@G!#C:3!#C/$!#C&'!#^aWdQ>`!/kQ,Am!sVEeQ!/hJ$!/h?%!/e+$!/mQ'!#D19!#P0&!#;#$SAnQ=qO2!2+C%!#C7~!#C7v7O5O!#Xw$A!s+$B!s+$C!s+$E!s+$Gg04]!#:-4!#<-;JO5g04^!#367!+;\&nO!&j5%jQ13Q1IQ!9<y&!#S{$!s0$0O2SAo!8$\+!~64f1O!2Mu$Q;wQ4zQ13!s+$?!sy$3f0f0g04_!38=3!#5z5!uC=NO5SApO!7HR6Q!s>$!#>L6p!#>L9pO4!#>47!sV$0!s>:9!sn:x!sV:L!s>94!tF;M!uN:!t^;S!t^:f!s>9!#G24!s>&!#?k=p!#?k9!s>$j!uV::!sV:l!uV:2!s>9A!sV:3!xn9OKi3N1oi3O1gn10113N00021013O0!#zr$J!{6&3!{@+2O2!2C|&13f!2I9$!s2%!2HS$3qQ13f5Q13!@eZ'!#8_$!yk5f0O4SAqO2i3P2g!$+$$Pp!'+W%6OQ4yQ4zQ@}O2!#>i$3f4!$3$,!2960Pi3Q1!~R%Q!so%!@gADAop+06IO7e!#;1%<W!$7p$!}k%Aq!1vpF!u;%rO1SAsO2SAt!#6`+!xE5!sS%uO2SAv!sN'NQAsQAu!1hN%SAw!s<$yQAr!1h:%SAxO2SAyO2SAzO2f?Q@nQAtQAzf;!s1$vQAy!0y`;!#ZW;!0y`~!0y`U!#<VTAm!#;';An!#:p~!#:p|QAve!xA$wQAx!xA~!xA~!xA@!#di'!s%/!0~B:!#{'5!0}i,!05t07!/s;$2Q!0~^&RO!0}na!#x&'!03H&!/nq$SA{!18?%!0z|&!0-X`dQ>`QA{!srK!0}i~!0}i2!ux+d!uh2!/nYnQ!y%81FQ1N!19?$!#pb$!#br$1F!0}d%Q>~Q?0Q?!#g\$Nf5!#ZM$!0}Hq!#_B8hO4!0}X/AQ<=Q@^fQfUp!0}3~!0}3~!0}3-QAwe!#4%~!#4%~!#4%C!#9J2!#jyE?!#jy+?!#jyOABQAb!#jD6Q<CQ1yQ@]O1fP!#jJ~!#jJ|QAxe!$Q\&QAK!#Ah%!#Pd$3SA|!s7-!8OB'!#Wg$!#Q,$}O3QA|QA}!#CC$QA|Q<:f3!2hz&!#CJ$2Pp+05hOWi3R2g'pB213Ri3S3Hsz!sL$Si3T3Hxh!s3$Ti3U3H!?wN$3U!$&B1!$PO3i3V3Hs!s3$3V!sSEW3H!/{w%W!$Jy6!sS1X2Ef!sR$X!sRC!$+8<!w,$Li3Y4Hz!1A3$3Y!s+,2Fi3Z5HAlo!v4%Zi3[3INA!s3$[i3\4_H16!tR$!#6f$N!tX20!u+5]4_H15!sZ$]!sTE^4_H14!sT$^!sTE_4_H1!#pc$_!sTE`4_H1!x6%`!sTEa4_H1!wb%a!sTEb4_H1!xe%b!sTEc3_H9!sS$c!sSEd3_H!0&A$d!sSEe3_H7!sS$e!sSEf3_H!x<%f!sSEg3_H!x5%g!sSEh3_H!x4%h!sSEi3_H!x3%i!sSEj3_H!x2%j!sSEk3_!$\A%k!sSEl3_H!x0%l!sSC!s+$P!sL?!#PO-m4H!@&\%3m!tUEn4Eai!$1U$n!sTEo4Edir!sT$o!sTEp4E!@+#%3p!u4A3:!sZ$E!s+$Fp+01df!$W|$8!s?3F!+7A%!s?4Hf7!s?9Jf9fef]O8i3q3Esk!t_$qi3r3Eps!s3$r!tl+0!uB;s3Ee!vs%s!sSEt3Eh!un%t!sSEu4HA6!zO%u!sTEv3HA!#}'$v!wGEw4Hgo!uf%w!sTEx5Hfil!#bh$x!sUEy4Hrng!sT$y!sTEz5Hdisj!sU$z!sUE{2H!#;c${!sRE|4Hmem!sT$|!sTC!s+$E!szE}3Hz!y2%}!syHF!sLH3!sL7!$`_34!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sL?212Ji3~4LOW!#Bs$~i404STKfpB2140i412MI!s2$1i423STK!s3$2!s+%i433HbdpB0143i443Hcf!s3$!{;,!#51:453Hcl!sS$5!sSE65Hlive!sU$!{K8!sU173H!@=p$47!sSE85Henv!s5$4!{[+1!sU62!sU$95Hfrom!sU$9i4:2LK!s2$:!u<E;2LV!sR$;!sRE<2CR!sR$<!u8E=3VS!u6%=!sSE>3SP!sS%>!sSE?3FRS!sS$?!sSE@4ART'!sT$@!sTEA4Hr!#:L$4A!sTEB2H!w9%B!sREC3Her!sS$C!sSED3Hg!zr%D!sSEE2F!w[%E!y>?!sR%F3Hf!tT%!#8|Ci4G4Henv!sT$G!zAC!sZ$Pi4H4Lst!v_%H!t0EI3Lmi!sS$I!sS?!{J%J3HAh!sS$Ji4K3HA!yG%K!zuEL3LRT!sS$L!sSEM3LOW!sS$M!u7EN5USP!#P-$4!#P$D4O3SPH!sS$O!sSEP2LO!sR$P!sREQ3LO!{y%Q!wpCi4R3Hfc!sS$Ri4S3Hn!#4q$Si4T2H!s2%Ti4U3Eh!w$%Ui4V2HA!s2$Vi4W3H!$BL$4Wi4X4Hi!y:&Xi4Y3Hb2!s3$Yi4Z3Hb1!s3$Zi4[2!#7'%[i4\2!tM&\i4]1F!s1$]i4^2t!vg%^i4_2t5!s2$_i4`2t4!s2$`i4a2t3!s2$ai4b2a7!s2$bi4c2a!sb%ci4d2a!sb%di4e2a!sb%ei4f2a!sb%fi4g2a!tv%gi4h2a!tu%hi4i2a!uj%ii4j2t!sJ%ji4k2t!sJ%ki4l2t!sJ%li4m3xra!s3$mi4n3b2!t<%ni4o3b!y-&oi4p2b8!s2$pi4q1j!s1$qi4r1!#3E$ri4s2!@Q3$4!#Cx$Oi4t3mo!w,%ti4u3P!w:&ui4v3Σ!s3%vi4w3lv!sZ$4wi4x3cr!s3%xo").
Qed.

(** The head at the end of the input (x.have = 0, eof set; avail_in is 0 by [gz_er]), any fuel: skip := 0, past := 1
    and the return; inside a gzip member with no error yet, gz_error(state, Z_BUF_ERROR, "unexpected end of file")
    first, by its contract (it keeps x.have) (PGzungetcOkB's [uA_loop_eof] at gz_skip). *)
Lemma sk_loop_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Eh0 He Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (sk_stkf m _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Ehw & Eef & Eps
    & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  apply skm_eof; [exact Eh0| exact He| exact Eain|].
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb].
  2: { rewrite gret_mret. apply (implMA_retF nstep). cbv beta.
       exact (sk_end_go crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
                ltac:(lia) ltac:(lia) Hinv HM' HA Eh0 He (or_introl Nhg) Hfc). }
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee].
  2: { rewrite gret_mret. apply (implMA_retF nstep). cbv beta.
       exact (sk_end_go crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
                ltac:(lia) ltac:(lia) Hinv HM' HA Eh0 He (or_intror Nee) Hfc). }
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to GSK_ER *)
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (destruct Ehow as [E|(_ & _ & S)]; [rewrite Ehg in E; unfold GZIP, LOOK in E; lia| exact S]).
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz). lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  unfold head_cells in GH. rewrite Eh0, Ehg, Ee0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gsk_end_err RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He | exact MI | lia ]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & -> & HA2). clear HA2x.
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GSK_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start (g_skip g) (g_how g) (g_eof g) (g_past g) rst pad0 pad1
                ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl (conj Hcf LB1))))).
    - cbv beta iota. split; [unfold head_cells; rewrite Eh0, Ehg, Ee0; exact GH|].
      split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (sk_emsg_cstr m MI)|]. split; [exact sk_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GSK_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GSK_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact sk_elit|].
      intros _. exists (gz_bytes [0]). split; [exact sk_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite sk_sp'. pose proof Hstk as (_ & _ & Hs3). lia.
    - rewrite sk_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite sk_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite sk_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA2. }
  { intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite sk_sp' in STK2.
    rewrite ret_pc_even in HC' by (unfold GSK_ER; lia).
    cbv beta.
    destruct Herr' as (h & e' & mg & -> & He' & Hh').
    change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
    assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
    assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
      by (left; reflexivity).
    assert (KPe : keeps bsegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
    { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
        unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
        apply in_or_app. right. apply in_or_app. right. exact Hpn. }
    assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
    { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
      reflexivity. }
    pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
    assert (U2 : u8arr bsegs m2 outp (gz_bytes (b_data (g_out g)))).
    { specialize (Hou (conj Hs (or_introl Hm))).
      apply (GzCall.u8arr_agree bsegs m m2 _ _ Hou).
      eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    assert (ZP2 : rw_cells bsegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
    { rewrite <- Hfile. eapply PGzavailB.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
      rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
    rewrite Hfile in Hz.
    pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
    pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
    assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -144)) tp lo).
    { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                       + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
        by (rewrite <- (Permutation_length P2); exact Hbd2).
      exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
               (conj Hcl2 (conj Hcf2 LB2))))). }
    pose proof (Lmono c st st2 m m2 sp (wz (usp + -144)) [] ERRNO_IV Hfr2 ltac:(rewrite sk_sp'; lia) (fun _ _ => I))
      as Fr2.
    assert (FR2 : rw_cells bsegs m2 (usp + -144)
                    (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c st st2 m m2 (wz (usp + -144)) [] yq Hfr2); [rewrite sk_sp'; lia| exact I]. }
    assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                      (PDecomp.pd_ge g h e' mg)).
    { refine (PGzdecompB.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
                inp outp start (g_skip g) ni no ti to (g_how g) (g_eof g) (g_past g) rst ao pad0 pad1 p1 p2 Hh' Hfields
                Hmem Hz Hdisj Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
      - rewrite <- Hfile. exact GH2.
      - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
    assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
    { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
      split; [| split; [exact HA'| exact HA63]].
      apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
    assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
    { intros g1 E Hm1. injection E as <-.
      exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
    assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
    { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
    subst h.
    set (g2 := PDecomp.pd_ge g 0 e' mg) in *.
    destruct (sk_rel st2 m2 g2 Hgf2 Hm) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
      past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & Hzsb & Hfieldsb & Hmemb & Hzb & Hdisjb & Hrngb & Hfileb &
      Hgokb & HAb & HA63b & Ehwb & Eefb & Epsb & Eskb).
    subst how2 eof2 past2 skip2.
    pose proof Henv3 as (_ & _ & Hlive3 & _).
    assert (INA2 : In (A, 248) (rt_live RT Σ2)).
    { rewrite Hfile. inversion Hlive3 as [|? ? H _]. exact H. }
    destruct (Her2 g2 eq_refl Hm) as (_ & _ & Eain2 & _).
    pose proof Hzsb as Hzsb0. rewrite Eain2 in Hzsb0. unfold GZ_OFF_STRM in Hzsb0.
    unfold head_cells in GHb. change (x_have (g_x g2)) with 0 in GHb.
    (* GSK_ER: skip := 0, past := 1, return 0 *)
    set (g' := set_past 1 (set_skip14 0 g2)).
    assert (Hxg' : x_have (g_x g') <= x_have (g_x g0)) by (change (x_have (g_x g')) with 0; lia).
    eapply (sk_exit Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g2 g' 0 [(A, A + 136)]
              (fun m' => rw_cells bsegs m' A
                           (gz_head 0 nxt2 (x_pos (g_x g2)) (g_mode g2) (g_fd g2) (addr (fst (g_path g2))) (g_size g2)
                              (g_want g2) inp2 outp2 (g_direct g2) (g_how g2) start2 (g_eof g2) 1 (g_level g2)
                              (g_strategy g2) rst2 0 (g_seek g2) (g_err g2) (msg_addr addr g2) (pad0_14 g2 pad02) pad12))
              FF2 fcc2 _ cf2 Henv3 (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) ART2 ltac:(rewrite FRS2; exact FRS)
              ltac:(rewrite SP2; exact SP0) ltac:(rewrite VS2; exact VS0) ltac:(lia) ltac:(lia)
              (live_keep_trans _ _ _ _ _ _ _ LK
                 (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2)))
              (sk_stkf m2 _ _ _ _ FR2) mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    - intros ms <-. eapply evt_mono.
      { eapply (gsk_after_err RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact FR2
                | exact STK2 | exact LOS | exact LO | exact SPH | exact HAlo' | exact GHb | exact Hzsb0 | exact MI2
                | lia ]. }
      intros ms (m3 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST3 & GH3 &
                 ZP3 & MU3 & WM3 & MI3).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m3.
      split; [reflexivity|]. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact ST3| exact GH3].
    - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      change (fp_of addr (owned (Some g2))) with (gz_fp addr dblocks iblocks g2) in Hx.
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g2) Hx) as X1.
      rewrite <- Hfileb in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
    - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m'' _ lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
      split; [exact INA2| lia].
    - intros m3 GH3 MU3 WM3 MI3.
      eapply (sk_rel_move st2 m2 m3 g2 g' nxt2 nxt2 inp2 outp2 start2 (g_skip g2) 0 ni2 no2 ti2 to2 (g_how g2) (g_eof g2)
                (g_past g2) 1 rst2 ao2 pad02 pad12 p12 p22 Hzsb Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb Her2 Hm HAb HA63b
                MU3 WM3);
        [ (unfold g', head_cells;
           change (msg_addr addr (set_past 1 (set_skip14 0 g2))) with (msg_addr addr g2);
           change (pad0_14 (set_past 1 (set_skip14 0 g2)) pad02) with (pad0_14 g2 pad02);
           cbn [set_past set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_direct g_how g_eof g_past
                g_level g_strategy g_skip g_seek g_err x_have x_pos];
           change (x_have (g_x g2)) with 0; exact GH3)
        | (apply (sk_past_fields addr (set_skip14 0 g2) inp2 outp2 nxt2 start2 0 ni2 no2 (g_how g2) (g_eof g2)
                    (g_past g2) rst2 ao2); [| exact Hm];
           exact (sk_skip14_fields addr g2 0 inp2 outp2 nxt2 start2 (g_skip g2) ni2 no2 (g_how g2) (g_eof g2) (g_past g2)
                    rst2 ao2 Hfieldsb))
        | reflexivity ..
        | (apply sk_past_ok; apply sk_skip14_ok; [exact Hgokb| lia]) ].
    - apply sk_past_er. apply sk_skip14_er. exact Her2.
    - exact Hm.
    - intros g1 E _. injection E as <-. exact (Hrok2 g2 eq_refl Hm).
    - reflexivity.
    - split; [exact Ef|]. split; [exact Hp1|]. split; [cbn; lia|].
      split; [cbn; change (x_pos (g_x g2)) with (x_pos (g_x g)); lia| exact Hxg'].
    - left; reflexivity.
    - intros _; reflexivity.
    - intros _ E; exact (Hsz E).
    - exact Hfc2. }
Qed.

(** The head with nothing in out (x.have = 0), any fuel: the end of the input ([sk_loop_eof]), or gz_fetch by its
    contract (once: on the empty file it produces nothing, and its 0 comes with eof set), then -1, or the head again
    at the end of the input (PGzungetcOkB's [uA_loop0] at gz_skip). *)
Lemma sk_loop0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Eh0 Hsk Hfc.
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { exact (sk_loop_eof n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                cf ltac:(lia) ltac:(lia) Hinv HM' HFD HA Eh0 He Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & _ & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold head_cells in GH. rewrite Eh0, He0 in GH.
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  apply skm_fetch; [exact Eh0| exact He0|].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gsk_tofetch RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact GH | exact MI | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
  pose proof (FETCHAE g A Eh0) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm|]; split; [exact Her| exact Hrok]|].
      exact (sk_eca _ _ _ _ _ _ (proj1 Henv)).
    - constructor.
    - rewrite sk_sp'. pose proof Hstk as (_ & Hs2 & _). lia.
    - rewrite sk_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite sk_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite sk_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [g1 r1] st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite sk_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GSK_FR; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells bsegs m2 (usp + -144)
                  (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -144)) ERRNO_IV yq Hfr2); [rewrite sk_sp'; lia| apply sk_out_errno; lia]. }
  pose proof (sk_stkf m2 _ _ _ _ FR2) as STKf2.
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hpos1' : skpos g1).
  { split; [rewrite P5; exact Ef|]. split; [rewrite P1; exact Hp1|]. split; [rewrite P3; exact Hs0|].
    split; [rewrite P1, P3; exact Hp2| rewrite P4; exact Hxh]. }
  assert (Hinv2 : r1 = 0 -> skinv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1 j b8 b16 b24).
  { intros Er0. refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -144)) ERRNO_IV ERRNO_IV Hfr2
                                                               ltac:(rewrite sk_sp'; lia) (fun x H => H)))
             (conj FR2 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj Hpos1' _))))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2).
    - intros _. destruct Hlr1 as [Hl0 _]. exact (Hl0 Er0). }
  destruct (sk_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _ & _
    & Eskb).
  subst skip2.
  pose proof Henv2 as (_ & _ & Hlive2 & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { rewrite Hfileb. inversion Hlive2 as [|? ? H _]. exact H. }
  unfold head_cells in GHb. rewrite P4, Eh0 in GHb.
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: the skip test, then the head again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply evt_cut.
      { eapply gsk_fr_0; exact MI2. }
      intros ms ->.
      eapply (gsk_test_loop RT AF);
        first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact LO
              | exact SPH | exact LOS | exact HAlo' | exact GHb | exact MI2 | (rewrite P3; exact Hsk) | lia ]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & (a03 & a13 & ->) & HA3). clear HA3x.
    exact (sk_loop_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2
             m2 j b8 b16 b24 (wz GSK_FR) v0 v1 v2 a03 a13 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 FF2 fc2 c3
             ltac:(lia) ltac:(lia) (Hinv2 eq_refl) mat_stable_true fdfs_only_true HA3 Eh1 Heof1 Hfc2).
  - (* -1 with nothing pending: return -1 *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4, Eh0; reflexivity).
    cbv iota.
    eapply (sk_exit Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 g1 (-1) [] (fun _ => True) FF2 fc2 _ cf2 Henv2
              (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -144)) ERRNO_IV ERRNO_IV Hfr2
                                             ltac:(rewrite sk_sp'; lia) (fun x H => H)))
              ART2 ltac:(rewrite FRS2; exact FRS) ltac:(rewrite SP2; exact SP0) ltac:(rewrite VS2; exact VS0)
              ltac:(lia) ltac:(lia) (live_keep_trans _ _ _ _ _ _ _ LK LK2) STKf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply evt_mono.
      { eapply (gsk_fr_m1 RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact FR2
                | exact STK2 | exact LO | exact SPH | exact LOS | exact HAlo' | exact GHb | exact MI2 | lia ]. }
      intros ms (t0' & t1' & t2' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST3).
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m2.
      split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI2|].
      split; [exact ST3| exact I].
    + intros x _. exact I.
    + intros m'' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m'' [] lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
      apply wclient_nil.
    + intros m' _ MU' WM' _.
      assert (KEEP : keeps bsegs (fp_of addr (owned (Some g1))) m2 m').
      { apply (disj_all_keeps bsegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
        cbv beta. cbn [disjoint_from]. exact I. }
      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ g1 Hgf2
               (proj1 (pf_api_read g1 Her1 Hm1 g1 eq_refl)) KEEP).
    + exact Her1.
    + exact Hm1.
    + exact Hrok1.
    + reflexivity.
    + exact Hpos1'.
    + right; reflexivity.
    + intros E; discriminate E.
    + intros E; discriminate E.
    + exact Hfc2.
Qed.

(** Writes inside gz_skip's frame and what the handle owns, with the runtime state kept: the invariant for the new
    handle (PGzungetcOkB's [uA_inv_write]). *)
Lemma sk_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z))
    (j : list byte) (b8 b16 b24 : word),
  skinv crs lvs Σ' st m g j b8 b16 b24 -> stk bsegs m (usp + -144) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall m'', munch W m m'' -> wmono bsegs m m'' -> ART RT Σ' m'') ->
  rw_cells bsegs m' (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) -> skfrom g' ->
  skinv crs lvs Σ' st m' g' j b8 b16 b24.
Proof.
  intros crs lvs Σ' st m m' g g' W j b8 b16 b24 Hinv STKf MU Hsub WM MI AMW FR' Hgf' Her' Hm' Hrok' Eo Hfrom'.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & _ & ART' & FRS & SP0 & VS0 & CR & LV & LK & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -144)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite sk_sp'; lia) ltac:(rewrite sk_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -144)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -144)) tp lo Henv1); [rewrite sk_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))
            (conj FR' (conj Hgf' (conj Her' (conj Hm' (conj Hrok'
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV (conj LK Hfrom')))))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The head with a skip pending, any fuel: bytes in out are skipped (then the return, or the head again with
    nothing in out: [sk_loop0]); nothing in out: [sk_loop0] (PGzungetcOkB's [uA_loop] at gz_skip). *)
Lemma sk_loop : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  g_skip g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Hsk Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (sk_loop0 n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
             Hb1 Hb2 Hinv HM' HFD HA Eh0 Hsk Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (sk_stkf m _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Ehw & Eef & Eps
    & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  specialize (Hhv Nh0).
  assert (Hs : g_size g <> 0) by lia.
  pose proof Hfields as (F1 & F2 & F3 & _).
  destruct (F2 (conj Hs (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Enx : nxt = outp + x_next (g_x g)) by exact (F3 (conj Hs (or_introl Hm)) (fun _ => Nh0)).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hs| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng.
  assert (Hzo : zlen (b_data (g_out g)) = 2 * g_size g).
  { rewrite (Ok23 (conj Hs (or_introl Hm))), Hm. reflexivity. }
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold POS_MAX in Ok3, Hpos0.
  assert (Hh0 : 0 <= x_have (g_x g)) by lia.
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| unfold POS_MAX; lia]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) (g_past g) rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hm
                Nh0 Hsk Hh0 Hs0).
  assert (Hxh' : x_have (g_x (gz_skip_have g)) <= x_have (g_x g0))
    by (change (x_have (g_x (gz_skip_have g))) with (x_have (g_x g) - sk_k g); lia).
  assert (Hfrom' : skfrom (gz_skip_have g)).
  { rewrite sk_have_eq. split; [| cbn; exact Hsz].
    split; [exact Ef|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; lia| exact Hxh']. }
  unfold head_cells in GH.
  (* the handle after the step over [k] bytes, from the head the walks leave *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
            rw_cells bsegs m1 A
              (gz_head hv' (nxt + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                 (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g) (g_level g) (g_strategy g) rst sk'
                 (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
            gzh st m1 A (Some (gz_skip_have g))).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'.
    eapply (sk_rel_move st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g) (g_skip g - sk_k g) ni no
              ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao pad0 pad1 p1 p2 Hzs Hfields Hmem Hz Hdisj Hrng Hfile
              Her Hm HA' HA63 MU1 WM1);
      [ (rewrite sk_have_eq; unfold head_cells;
         change (msg_addr addr (set_skip14 (g_skip g - sk_k g) (sk_upd g (sk_k g)))) with (msg_addr addr g);
         change (pad0_14 (set_skip14 (g_skip g - sk_k g) (sk_upd g (sk_k g))) pad0) with (pad0_14 g pad0);
         cbn [sk_upd set_skip14 set_skip set_seek set_pos set_xnext set_have set_x g_x g_mode g_fd g_path g_size
              g_want g_direct g_how g_eof g_past g_level g_strategy g_skip g_seek g_err x_have x_pos x_next];
         exact GH1)
      | exact Hf'
      | reflexivity ..
      | exact Hok' ]. }
  assert (Hsub : sub_fp [(A, A + 136)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I]. }
  assert (AMW : forall m'', munch [(A, A + 136)] m m'' -> wmono bsegs m m'' -> ART RT Σ' m'').
  { intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia]. }
  assert (Hrok' : rd_ok rd_eof (Some (gz_skip_have g)) st).
  { intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm). }
  apply skm_have; [exact Nh0| |].
  - (* nothing left to skip: the return *)
    intros E0. change (g_skip g - sk_k g = 0) in E0.
    assert (Ek : sk_k g = g_skip g) by lia.
    assert (Hle : g_skip g <= x_have (g_x g)).
    { unfold sk_k in Ek. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    eapply (sk_exit Σ' PM' mo' st m g (gz_skip_have g) 0 [(A, A + 136)]
              (fun m' => rw_cells bsegs m' A
                           (gz_head (x_have (g_x g) - g_skip g) (nxt + g_skip g) (x_pos (g_x g) + g_skip g) (g_mode g)
                              (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start
                              (g_eof g) (g_past g) (g_level g) (g_strategy g) rst 0 (g_seek g) (g_err g)
                              (msg_addr addr g) (pad0_14 g pad0) pad1))
              F fc _ cf Henv Hfr ART' FRS SP0 VS0 ltac:(lia) ltac:(lia) LK STKf HM' HA).
    + intros ms <-. eapply evt_mono.
      { eapply (gsk_have_done RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART' | exact LOW' | exact INA | exact FR | exact STK
                | exact LOS | exact LO | exact SPH | exact HAlo' | exact GH | exact MI | lia ]. }
      intros ms (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST1 & GH1 &
                 MU1 & WM1 & MI1).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m1.
      split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1| exact GH1].
    + exact Hsub.
    + exact AMW.
    + intros m1 GH1 MU1 WM1 MI1.
      exact (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 Ek eq_refl ltac:(lia) MU1 WM1 MI1 GH1).
    + exact Her'.
    + rewrite sk_have_eq. exact Hm.
    + exact Hrok'.
    + reflexivity.
    + exact (proj1 Hfrom').
    + left; reflexivity.
    + intros _. rewrite sk_have_eq. cbn. lia.
    + intros _ E. rewrite sk_have_eq. exact (Hsz E).
    + exact Hfc.
  - (* some left: all of out skipped, the head again with nothing in out *)
    intros N0. change (g_skip g - sk_k g <> 0) in N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { unfold sk_k in *. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hlt : x_have (g_x g) < g_skip g) by lia.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gsk_have_more RT AF);
        first [ exact HA0 | exact HA8 | exact HAh | exact ART' | exact LOW' | exact INA | exact FR | exact STK
              | exact LOS | exact LO | exact SPH | exact HAlo' | exact GH | exact MI | lia ]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (m1 & a0' & a1' & a2' & a3' & a4' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    pose proof (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek ltac:(lia) eq_refl MU1 WM1 MI1 GH1) as Hgf1.
    assert (Hinv1 : skinv crs lvs Σ' st m1 (gz_skip_have g) j b8 b16 b24).
    { eapply (sk_inv_write crs lvs Σ' st m m1 g (gz_skip_have g) [(A, A + 136)] j b8 b16 b24 Hinv STKf MU1 Hsub WM1 MI1
                AMW FR1 Hgf1 Her' ltac:(rewrite sk_have_eq; exact Hm) Hrok' eq_refl Hfrom'). }
    exact (sk_loop0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 j b8 b16 b24 xra t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7
             t3 t4 t5 t6 F fc c1 Hb1 Hb2 Hinv1 HM' HFD HA1
             ltac:(rewrite sk_have_eq; cbn; rewrite Ek; lia) ltac:(rewrite sk_have_eq; cbn; lia) Hfc).
Qed.

(** gz_skip from its entry: the frame, then the loop with the whole budget. *)
Lemma sk_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GSK mE)) cf ->
  implMA (gz_skip gops gfuel g0) sE skQ cf.
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hlaws as (Lmi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lmono & _).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0. pose proof HcallE as (ST0 & _).
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold gz_skip.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (gsk_entry RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0 | exact SPH
            | exact LOS | exact HAlo' | exact (af_client_consts RT AF Σ mE HartE) | exact MI0 | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & u0 & u1 & u2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & b8 & b16 & b24 & j & -> &
               FR1 & STK1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  destruct (sk_push m1 MU1 WM1 MI1) as (Henv1 & ART1 & Fr1 & Hgf1).
  assert (INV1 : skinv 0 0%nat Σ sE m1 g0 j b8 b16 b24).
  { unfold skinv. split; [exact Henv1|].
    split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))|]. split; [exact FR1|]. split; [exact Hgf1|].
    split; [exact Her0|]. split; [exact Hm0|]. split; [exact Hrok0|]. split; [exact ART1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; [apply live_keep_refl|].
    split; [| intros E; exact E]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia| lia]. }
  exact (sk_loop gfuel 0 0%nat Σ PMc mo0 g0 sE m1 j b8 b16 b24 ra u0 u1 u2 d0 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 F fc c1
           ltac:(lia) ltac:(lia) INV1 Hms Hfd HA1 ltac:(lia) Hfc).
Qed.

End Paths.

(** gz_skip's statement on the both image, at its entry [GSK] with the section's budget. *)
Theorem gz_skip_okB :
  gz_skip_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT
    nstep GSK skip_stack skip_fk skip_cr skip_lv.
Proof.
  unfold gz_skip_stmtB, call_contract_A. intros g file Hsk Hpos.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply implMA_mono.
  { eapply (sk_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hsk | exact Hpos | exact HA8 | exact HAlo
            | exact Hfd | exact Hms | exact Hfc | exact HA ]. }
  intros r s' c' HQ. exact HQ.
Qed.

End Main.
