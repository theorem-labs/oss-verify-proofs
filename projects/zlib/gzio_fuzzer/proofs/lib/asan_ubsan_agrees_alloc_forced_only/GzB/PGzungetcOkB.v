(* SPDX-License-Identifier: MIT *)
(** * GzB.PGzungetcOkB — gzungetc's contract on gzio's both image (zlib 1.4)

    [gzungetc_okA : GzReadContractsB.gzungetc_stmtA] on GzB/PGzungetcB's walks:
    - NULL and a handle that is not a read handle: -1;
    - a fresh read handle (how = LOOK, x.have = 0): gz_look first, by [gz_look_stmtA] (its result is not used);
    - the entry test ([uB_j1]); a pending skip: gz_skip, by [gz_skip_stmtB] ([uB_sk]); c < 0: -1;
    - the push ([uA_push]: the byte at the end of out, before x.next, or no room: gz_error by [gz_error_stmtA], then
      -1).
    The budget: gz_look's, gz_skip's and gz_error's credits and live chunks within gzungetc's (it takes no fake frame
    of its own; [Hres]); each runs at most once. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzRU Require Import UngModel UngErr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB WalkB KitB GzReadKitB GzSkipKitB PGzungetcB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import BSkipStmtB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require PGzlookB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzungetcOkB () := KReplay.lz_vm "##\>K47Corelib4Init5Logic2eq01I!s@+7Numbers7BinNums1Z00K!sD?2!sD=8positive01!sKG3I!tn;0C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDe!si$en!t%y;msg_no_roomC!uj78eq_ind_r!tNo3GzB?GzLibContractsB7ro_litA!t6s:PGzungetcB8GUNA_MSG!z<83and01!xM<2le!yPG2I!t&<0!uQo1B8RT_iface8SEGTOP_A!t-z3rtsI45stdpp9bitvector;definitions2bv!}Q@N!v549Datatypes6option!v<|3ART!t%pA6Shadow3acc!zkpLib6ImageA5bsegsC4!zI&9micromega;ZifyClasses7rew_iff!z/3Peano2le00K!#39p;Gz!}e+5gz_fn0P!t1~!t1&O!t1~!t1&6!#9L?1!#5n13Nat3add!#30;6of_nat!x,B9and_morph!sOB5mkrel!|N<3nat!#:444Znat5Nat2Z6inj_le!t4B6eq_iff!#8R8iff_refl!sjCmkapp2!tZ+5!tY$8!zO$Na!vW<!tz-7inj_!sIA9is_nonnegK!v1;4list01I!t|5:ZM!u/,!t$$!yg$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#:n-!sF81!t@A=!t@0C!y7<4find!vgE3!#;dy;af_acc_lits!v/,5Lists7ListDef6Forall!|3?prod00C!#4R;fst!sC=snd!#APzACC_LITS!#5,73iff!w_+!ui%4List2In!sV,7!#7U&MorphismsDiff_impl_subrelation!sn7=!vV%_f!s,$K!v[A1!#M$8or!#LD-!#4J72!s`<1!#@,r3Mem7mem_inv!t&w8bytes_at!#L[q5GzRel8gz_!t/$!zI=app!#Iw=t!ujw;ro_!um+!~f5!#<N-;!#Cx%_rev!y'<3nat!yJ>!sE$!#LT<3pow!tTB3inj!sI68ZifyInst7Inj_Z_Z!#@eD!w4?>pow_po!#>&&!#Ml74True!#T@=:pow!sf9!v-,:comparison!sp>7!sL%e!#7OD7!ys<6length!yZs5Image@!y\+b!#:|$!t5y:!t5,K!#8|A2!#A,E5!#>]H5!t:C1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma uA_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** Any handle's model head as [gunA_hd], its junk word whatever the four bytes at 68 hold (a write handle's junk is
    free in [pad0_14]; PGzlookB's [glk_hd_ofA] without the mode premise, for gzungetc's "not a read handle" walk). *)
Lemma uA_hd_any : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                         direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  exists jk, rw_cells bsegs m A
               (gunA_hd have nxt pos mode fd path size want inp outp direct jk how (g_again g) start eof past level
                        strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply GzHead14.head_cells_pad0_len; exact H).
  destruct (RLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (RLook.glk_pad0_split g p L) in H, W.
  destruct (RLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  assert (Ej : exists jk, (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) = le4 (wz jk)).
  { destruct (g_mode g =? GZ_READ); [exists (g_junk g); reflexivity|].
    destruct (le4_of_bytes _ L2) as (z & _ & Ez). exists z. symmetry. exact Ez. }
  destruct Ej as (jk & Ej). rewrite Ej in E2. exists jk.
  unfold gz_head in H, W. rewrite E1, E2, E3, E4 in H, W.
  eapply PGzlookB.glk_recast; [exact H| |].
  - unfold gunA_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold gunA_hd. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzungetc = GUNA.
Hypothesis Hpcl : pc_of FGz_look = GUNA_LOOK.
Hypothesis Hpce : pc_of FGz_error = GUNA_ERR.
(* the both image: gzungetc's frame is 64 (addi sp,sp,-64 at 0x8b554); its callees are gz_look, gz_skip (a call
   here, 0x8c2bc) and gz_error (the stall arm's gz_error(Z_OK) is unreachable under [gz_er]: again = 0; the full
   push's gz_error(Z_DATA_ERROR) runs at most once). *)
Variable skip_stack : Z.
Hypothesis Hstk : 64 + RT_STACK <= stack_of FGzungetc /\ 64 + stack_of FGz_look <= stack_of FGzungetc
                  /\ 64 + skip_stack <= stack_of FGzungetc /\ 64 + stack_of FGz_error <= stack_of FGzungetc.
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
Variables (skip_fk : nat) (skip_cr : Z) (skip_lv : nat).
(** gzungetc takes no fake frame of its own; its credits and live chunks are gz_look's, gz_skip's and gz_error's
    (each runs at most once). *)
Hypothesis Hres : (fk_of FGz_look <= fk_of FGzungetc)%nat /\ (skip_fk <= fk_of FGzungetc)%nat
                  /\ (fk_of FGz_error <= fk_of FGzungetc)%nat
                  /\ 0 <= cr_of FGz_look /\ 0 <= skip_cr /\ 0 <= cr_of FGz_error
                  /\ cr_of FGz_look + skip_cr + cr_of FGz_error <= cr_of FGzungetc
                  /\ (lv_of FGz_look + skip_lv + lv_of FGz_error <= lv_of FGzungetc)%nat.
(** The instance laws, as in PGzlookOkB. *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
(** The callees. *)
Hypothesis LOOKA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
(** gz_skip, a function of its own on this image (GzBS/BSkipStmtB; GzBS/PGzskipB's [gz_skip_okB] at 0x8c2bc). *)
Hypothesis SKIPB :
  gz_skip_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT
    nstep GUNA_SKIP skip_stack skip_fk skip_cr skip_lv.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
(** A stream's blocks: at most 5 (DRV's IB_LEN; the instance's inflate state is one block), so gz_error's other
    blocks (in, out, the path and the stream's) are at most 9, as its statement asks. *)
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.

Lemma uA_lit : ro_litA RT GUNA_MSG (zlen msg_no_room + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzungetcOkB ()) [] "#$UVp%1p%2p%3p%4p%5p'2g0000S10g000JS11g000hS12g001FS13Q!s%'g001kS14O1O1S15O1S16O1S17O1S18O2g002PS19Q!sj$2jS1:g003G!s6%4bO2Q12Q!sf$2S1;Q18O3g006DQ11Q18!sM%6bS1<p,2RTg008JS1=f0O3i201zpB0120g009nS1>g00:IS1?Q!tx$:eS1@Q!s%Q!u?&AO1S1BO1S1C!s7%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1!s$'S1K!uH$!t%5!vP%!s223Q!t5%LO1S1M!sg%NO1S1OO1S1P!s~,!t-,QO2S1Rg00;JS1SQ1?Q1:Q1QQ18O2S1Tg00;eO2S1Ug00=ES1V!vX$O1g00>`S1Wg00?CS1XQ1DO1!s=$?aQ1WQ1X!tZ$O1O1pB1!xn$Yg00@C!sf$f1f0O3S1Zg00A^S1[g00C7S1\f1!tK&4!s\%i211mpB1121i222Σ!s2$2S1]!x|$DTQ1Sg00E;S1^p,5fk_ofg00EUS1_O1!s8-G8S1`!y-%aQ1SQ1^p,7skip_fk!sM'Q!sH'b!sH'!se+H[S1c!sw,!sP+d!sP$?g00J>S1ep,5cr!sF$_!sF%f!sF%Q1e!t='crO2S1g!s>-!sY'c!sY%hQ!wN,:!sw0!si/!s]2!s5,!tg&iQ1^g00J\S1jQ1jp,5lv!sn3lvO2S1k!sB,!tP&l!s8,!st&mO2S1nO2S1oO2S1pO2S1qO2S1!uC$sO2!u}+K3S1t!vE,_!y|%uQ!s;/`!s;%!tL$w!ud't!wV,O1Q!sC%x!sC-!sc'c!sc%y!sI&z!sI$!w,%!vs%!v^%i!va+!sd%!ut,O1S1{!t>-lv!uZ%|!sO0!t5&}O2S1~!s@0!u4%20O2S21O2S22O2S23O2S24O2S25O2S26O2S27O2S28g00KSS29Q1aQ1sQ1wQ27g00L<S2:g00LaS2;Q11Q1^Q1t!vc%M@S2<!vc0Q1uQ10!sM$u!x\$!vi,Q1v!sA'vO2S2=O<Q29Q1bQ1rQ1xQ26Q2:Q!t21Q2<!w5,!wB4!ss%!s;0!tB6!t7+dQ1qQ1zQ25!t7:!x%-Q1y!t-'y!sz?fQ1pQ1fQ24g00MbS2>!s:$fQ10p-0Q1fO2Q19!s1%Q1fO3eO3!s_$gQ1oQ1gQ23Q2>!s5$g!sZ'g!sZ,gQ1g!sZ,hQ1nQ1hQ22!sZ$h!s%$!sZ%h!sZ,hQ1h!sZ,iQ1mQ1iQ21g00NHQ1iO1!uu8Q1lQ1~g00NfS2?Q2;!s%&11!s%%g00OLS2@!sW$!s%%:g00OlS2AQ1kQ1|Q!s]7Q!sX1Q2A!{K0Q1{!w-'{O2!{Q,!{^2!xZ4!{s%OB!{o0Q1}!sO'}!sC1`O1Q20!sC&20O2O<O6!s$/p,4HresO4S2BQ!{r$POS2C!z-1?Q1e!z-4S2DQ2C!},4E!sU&!}6%F!sI0!~;%2G!sx'{O2S2H!sI%!#4%/2I!sI'!|@$J!sI0!sl&K!sI'uO2S2L!t70!~{%2M!sI'}O2S2NQ!uN,!vz%!uN2!#3o%2O!t=0!sr&P!sU'yO2S2Qg00Q4S2Rg00QTS2SO1g00R@S2TQ!s3'`S2UQ1!#<b$S>S2V!s3+\S2Wg00T@S2X!s;'TkS2Yg00UJS2ZQ2Zg00UjS2[g00VJS2\!zH%W5S2]!xW$KO2g00WXS2^Q!s9&QO2S2_O4g00X?S2`O7g00X_Q!t3&Q2[O2S2ag00YAf0f2Q10g00Z3S2bg00ZSS2c!|\$Q!s6$[3f0f2O2Q2cO3dg00[_!t4$ef1O3O4S2di234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1Rf0i267__arith!s<$6i275cstr6!s5$7i28!s5$5!s5$8i29!s5$4!s5$9i2:!s5$3!s5$:i2;!s5$2!s5$;i2<!s5$1!s5$<i2=!s5$0!s5$=i2>4cstr!s4$>i2?5Hres!sC%?Q1>Q1UQ1]Q!{m$Q!{h22DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2LQ2MQ!yp52OQ2PQ2QQ2R!x}$Q!y,&Q!y$&Q!x{&Q2W!wd,YQ!xg$Q2[Q!x]'\>!}n$_!xP'8O2O3Q!x`,2!#FV9!#Eb7!#Ee-!sA/!#G'$2eO1S2fO1!s$IS2gO2O4Q2`O7Q2aQ2d!xt%!xh%!x_'?Q1TQ2gO2f!w-%!xS&!xJ%!xA%!x8%!x/%!w~%!wu%!wm%!wd'UeQ!#FX'Q1YQ1Zg00\a!s8$p,2AFf2f1f0O5g00^DS2hg00^e!#70$O2S2iQ2iQ1[Q1\f2g00_E!sA%f0O3S2jg00_b!s8/kO4i2@1rpB012@g00`?S2lO3g00a_Q2hQ!sw/3Q2jQ2kO4!sT%S2mQ2lO3Q2ig00b8S2nQ2if0!s;$S2o!s_,5!s_1f!#HY'i2A1xpB112AS2p!~G$bO!tE34!sd1!tB'Q!t0/6!t0;!t'%!#Mn$B5lemma!sI$Bg00c@!sm$!u<%f0O2Q2pf0g00cbS2q!#;#&!#I{$S2rg00dBS2sQ19!s^$!sH+2!zF:!#M31!sA+AO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2z!zG7{!t9'!s|+!{8&|O1S2}!s2%~O4Q2rO3Q!wT$Q!u,%\S30!u&C!s~'!tJ83!sY%!tD$!t=$32!s>%3O4S34Q!t,E3!s+-!s/$!ui$35O1S36!t4'7!tE38Q12Q!v@$39O4S3:!t83!sH%13Q1LO1S3;O1O4S3<!t_I3!te61CO1S3=O1S3>O1S3?!tW%@O1S3AO!v64B!v6,13Q2eO1S3!sh$D!sH$4S3E!tZF@Q!uq3!sL$AO1S3FO4S3GQ!x/K!s213;O1S3HO1S3IO1S3JO1S3K!u1%L!t@6!u1$MO4S3N!vaH!sk72}O1S3OO4S3P!u,I!sq%KO1S3QO1S3R!th64!vl%S!teI!sh3!t]%T!vdK!tU%U!tU5!xJ%VO4S3W!tXIU!tX8X!v7L!sl%JO!wy$Y!ss1!v9&@Q!}D'ZO4S3[!u\LYO1S3\!to3!uT$]!uTI!sc4!~n$^!}\4!|5%H!x2%_!}TO!s%'3>!t91!tC-12Q1J!t%%`!t%L!u6%6!sw<G!sw%a!tzT35!sz7!s|&F!s|%b!s|I!s/4!#5`$c!t/9O!sm12xO1S3d!sB&4S3e!#3JK!#:Z,!t;%S3f!t>D16O1S3g!s@%S3hO4S3i!wUR!t4C!sO%5O1S3jO1S3k!t<'lO4S3m!|cO!tQ12uO1S3n!ss%oO1S3pO1S3q!t\6!uP%r!x0L3Q!sm8!uK/2tO1S3sO1S3t!sE$4S3u!y9Q3pO!u2$v!t77!t%%wO4S3x!wXK!sp6!w+%y!w+R3Q3o!sq3!sw'!vi$z!swT1NO1S3{O1S3|!s}7FO4S3}!}pN!sm812Q!wU$4S3~!|IL!ug%{O1S40!sz913Q!#C2%41O4S42!uuL3Q40O1S43!s}:3C!s5$4S44!t~K!sr63ZO4S45!|ZW3HO1S46O1S47O1S48O1S49!t|:!#NA$S4:O4S4;!u#L9!u#:<!veO!tg$=!sp5wO4S4>!tZL!sh512Q3k!wJ%?!v`O3Q!vP%@O1S4!#E=3Q39O4S4B!{8K!sh6!w,%C!#4dM!tZ%D!sp412Q3D!uY%E!t_L!sm9n!sm%F!|lO!tj%!yz$GO1S4H!t$3!#AK+jO!yw$IO4S4J!y5O!{,$K!s}42~O4S4L!y5L!sh5!tZ%M!y0R!u^$NO1S4O!tb:P!tbL!sh512Q3gO1S4QO4S4R!vFO!tb$S!sx433O4S4!#H;K!sh6!#5p$U!tZN!#7n%IO1S4VO1S4W!s{3!y-&I!z2%X!t&Q!#A~'!sw5E!sw%Y!xCO@Q!ts%ZO1S4[!s}8@Q17O!z~$\O4S4]!|yL!su5!sh%^!|tL3Q4Z!sk3!td&DO1S4_O4S4`!#3QK@Q!wS8!sm%!#H-L!s2$2yO1S4b!su7!z}$c!#57NbO1S4!xG4!|a&e!w7L!sh5!~E%f!y$Q1@Q!#Vk$O1S4!}G$h!s}212!#;{$4S4!#H#H!sh4!#;q$j!uQLg!sf1O1Q3MO4S4k!ybL@Q3@O!uI$lO!uD415!uD%m!uDI!sh7!#fU'4nO4S4o!w:K!#Zj4Q!sh%p!sh3!#_]$3=O1S4qO4S4!#Iq3!#^[%M!uC%s!sE4!#]9&3s!t8$4S4t!|KN1PO1S4u!t}418O4S4v!x:L!sh5!uE%w!sh'r!znO3Q1OO1S4x!s|3!#7d%!y7L3Q!sj8!#cN$RQ2iO1O3O3S4yO3S4zO3S4{O3S4|O3S4}O3S4~O3S50O3S51O3S52O3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3S5LO3S5MO3S5NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eO3S5fO3S5gO3S5hO3S5iO3S5jO3S5kO3S5lO3O3Q!#i?'3!#gW1Q5l!sE0:!sE3k!sE0<!sE3j!sE0E!sE3i!sE0G!sE3h!sE0N!sE3g!sE0P!sE3f!sE0S!sE3e!sE0T!sE3d!sE0W!sE3c!sE0X!sE3b!sE0[!sE3a!sE0]!sE3`!sE0^!sE3_!sE0_!sE3^!sE0`!sE3]!sE0a!sE3\!sE0b!sE3[!sE0e!sE3Z!sE0i!sE3Y!sE0m!sE3X!sE0r!sE3W!sE0u!sE3V!sE0x!sE3U!sE0y!sE3T!sE0z!sE3S!sE0}!sE3R!sE0~!sE3Q!sE/42!sE3P!sE0!}94O!sE05!sE3N!sE0;!sE3M!sE0!}X4L!sE0>!sE3K!sE0?!sE3J!sE0B!sE3I!sE0C!sE3H!sE0!~|4G!sE0F!sE3F!sE0J!sE3E!sE0L!sE3D!sE0M!sE3C!sE0!#3b3B!sE0R!sE3A!sE0!#3b3@!sE0U!sE3?!sE0!#3b3>!sE0Y!sE3=!sE0!#3b3<!sE0!#3b3;!sE0!#3C3:!sE0!#3C39!sE0c!sE38!sE0!#3C37!sE0f!sE36!sE0i!sE35!sE0j!sE34!sE0k!sE3!#;L/4!#4H32!sE0o!sE31!sE0p!sE30!sE0!#5-24~!sE0s!sE3}!sE0t!sE3|!sE0v!sE3{!sE0w!sE3zO3g00e<!sG&2!tk4yO3Q1!#DC%O2O3!s$~!s$N!to,2lO3eO2i2C1HpB212C!s+%i2D3HA0pB012Di2E2m!s2%Ei2F3Σ!s3%FO4O4Q!$S?%Q1=Q18O3eQ1;f0O6i2G1E!ss$Go").
Qed.

(** The message and the rodata after its NUL up to the next 8-aligned address (one 0 byte: strlen reads words). *)
Lemma uA_msg_ro : ro_bytes bsegs GUNA_MSG (gz_bytes (msg_no_room ++ [0])).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_slack : ro_bytes bsegs (GUNA_MSG + zlen msg_no_room + 1) (gz_bytes [0]).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GUNA_MSG msg_no_room.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzungetcOkB ()) [] "#$>3p%1p%2p%3p'2g00>`S10g00?CS11g00:eS12Q!s%1g001kS13O1O1O1S14!s,%5O1S16O1S17O1g00?aQ10Q11Q!sG'8O1pB1000g00eVg00C7S19f0O2g009ng00g2Q19f1g008Jg00hOg00img000JS1:g004bS1;g00d\S1<Q!s9$J>S1=g00Q4S1>Q1:O1O3O3O1S1?O4S1@g00^DQ1:!sT%;JS1Ag00jJS1BQ1=f0O2Q1Bf0g000hS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg00jf!u$$Q!s_,!vF1FS1GQ1G!s:'!s2+G!v4&!s$=S1HQ1?!tg$DTQ!u'$E;S1Ip,5fk_ofg00EUS1JO1!s8-G8S1KO1O2S1LQ1AQ1Ip,7skip_fk!sM'Q!sH'M!sH'!se+H[S1N!sw,!sP+O!tN%:IS1PQ1=p,5cr!sF$J!sF%Q!sp$!sA%!t=%crO2S1R!s>-!sY'N!sY%S!sA%g002jS1TQ1T!s|0!sn/!sb2!s5,!tl&UQ1Ig00J\S1VQ1Vp,5lv!sn3lvO2S1W!sB,!tU&X!s8,!st&YO2S1ZO2S1[O2S1\O2S1]O2S1^O2S1_O2!u/+K3S1`!vJ,J!w|%aQ!s;/K!s;%bO2S1c!v+'`!w[,O1Q!sC%d!sC-!sc'N!sc%e!sI&f!sI$!w2%!vx%!vc%U!s^$T!s%$`!ut0O1S1g!t>-lv!uZ%h!sO0!t5&iO2S1j!s@0!u4&kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1!x]$sg00KSS1tQ1LQ1_Q1cQ1rg00L<S1ug00LaS1v!}A$IQ1`!vc%M@S1w!vc0Q1ag0000S1x!sR$a!xa$!vn,Q1bQ!sA&!v5$yO<Q1tQ1MQ1^Q1dQ1qQ1uQ!t71Q1w!w:,!wG4!ss%!s;0!tB7!t7'OQ1]Q1fQ1p!t7:!x--Q1e!t-'e!sz?QQ1\!s+$og00MbS1z!s4$QQ1xp-0Q1QO2g002PS1{!s6%Q1QO3eO3!sd$RQ1[!s+$nQ1z!s/$R!s_'RO2Q!sZ&RQ1R!sZ,SQ1Z!s+$m!sZ$S!s%$!sZ%S!sZ,SQ1S!sZ,UQ1Y!s+$lg00NHS1|Q1UO1!u}8Q1XQ1jg00NfS1}!sF$v!sL'!#73%OLS1~!sW$!s%%Tg00OlS20Q1WQ1hQ!s]7Q!sX1Q20!{X0Q1g!w6'gO2!{^,!{k2!xb4!|$%OB!{|0Q1i!sO'i!sC1!x,$k!sC'kO2O<O6!s$/p,4HresO4S21Q!|#$POS22!z61PQ1=!z64S23Q22!}:324!sU'kO2S25!sI0!~H%26!sI'gO2S27!sI%!#46/28!sI'bO2S29!sI0!sl&:!sI'aO2S2;!t70!#30$2<!sI'iO2S2=Q!uN,!vz%!uN2!#3|%2>!t=0!sr&?!sU'eO2S2@Q1>g00QTS2AO1g00R@S2BQ!s3'`S2CQ1:!s3$S>S2D!s3+\S2Eg00T@S2F!s;'TkS2Gg00UJS2HQ2Hg00UjS2Ig00VJS2J!zC%W5S2K!x5$=O2S2Lg00WXS2MQ!s<&HO2S2NO4g00X?S2OO7g00X_Q!t6&Q2IO2S2Pg00YAf0f2Q1xg00Z3S2Qg00ZSS2RO2S2SQ1{Q!s9$[3f0f2O2Q2RO3dg00[_!tM%f1O3O4S2Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!v`'HO2f0i247__arith!sD$4i255cstr6!s5$5i26!s5$5!s5$6i27!s5$4!s5$7i28!s5$3!s5$8i29!s5$2!s5$9i2:!s5$1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<i2=5Hres!sC%=g00lF!#:F&HQ1`g00m1S2UQ!s%|g00mPO1!s$_S2VO1S2WO2S2Xg00mo!#Co&3!sE%Y!s6$6O1S2ZO2S2[O2!u[-C!#Cw&!s%%!sZ&\!t&']O2S2^Q2[O2S2_Q1u!#58&PQ1:f0i2>1xpB012>!s9%!s%$|Q1Pf1f0O2O1i2?1y!sH$?!sN&2XQ2^Q1}!#6,,!s%+T!s|$!sw'!s19T!sS'x!|'%nL!s7%g00noQ1T!tH&4O2i2@1m!s]$@i2A1n!s1$A!um$H!#5n&HO2Q2WQ2]g00oS!#7l0!#7f$!tT9v!#7E'f0O1O2!uS'VQ2]!sA&2]O2O<OBQ2[Q2[!s;'[O2O<Q21Q1sQ!#6k123Q24Q25Q26Q27Q28Q29Q2:Q2;Q2<Q!#4s42>Q2?Q2@g0108Q2YQ2ZO2Q1BQ1=Q2YO2S2!#;-$=!s?0[O2!#LQ$S2a!s/%!sK'!sY$bg010`S2cg011<!s|%f1O3pB0000i2B2Ha!uc$BQ2bQ2c!sc'!s}+pB112Bf1Q1xg011`g012F!t-'O2Q2`eO1Q2aQ1>Q2AO1Q!#6;%Q!#66%Q!#61%Q2E!#4o+GQ2H!s%$IQ!#5k&\>!vn$N!#5[%!w4$3Q2Mg012g!s8$!s>%YO2Q17O3O4Q2OO7Q2PQ2T!#4e$!#4Y$!#4P%2_f0!#4=&C6__sat8!s6$Ci2D!s6%7!s6$D!s<%!#4Z$!#4Q$!#4H$!#4?$!#46$!#4,$!#3|$!#3t$!#3k$O4!#3h013JQ18Q1?O2O1O2!vf$eg013jQ19Q1?Q1HQ!#7?+15Q!s=$HQ1?O3!#7D$O4O8Q1@eg0172S2d!zT$E!~842!~>/eO1S2fO1S2g!~H'hQ1<!sa$C!sU-2Q2\O1S2i!sJ%j!s,%k!sQ-2Q!s<'l!s<-5O1S2m!s7&!t%0!#Po,!tT%nO1S2o!tT'p!sZ'm!sZ42Q2iO1S2qO1S2r!sU%s!t13!u=5!uX,t!t&3!u%+!se,!tE22Q2q!se'u!sJ'!uu/GQ!tY'v!s`312Q2fO!#7L'w!t17!v%+!u|$x!sR'y!sR'w!uD4!sJ+z!sJ'!uz+!s8+y!uV3!se,!w/+{!se4vQ!#WB'S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3!#6%p!#3{Bg017SS3I!#4$8!#4?=Q2Lg0187S3J!#4#&hO2S3K!#3}'!sc?3KQ!s^+1DO2S3L!s^&!#4_=1A!#7y&h!#8+$2h!sc$O2!#4w&!#4QXS3MQ!#3M'2kQ3H!wJ~!wJ6Q!wEY!v`,2kO2S3N!w@INQ3JQ!w5Qk!w5&k!w5jO!w5-lQ3G!w5~!w5xlO2S3P!w5IP!w5Ul!w5&l!w5jQ!w5-mQ3F!w5~!w5xmO2S3R!w5IR!w5Um!w5&m!w5jS!w5-hQ3EQ!#3e/pQ3D!wG~!wGxpO2S3T!wGIT!wGUp!wG&p!wGh!{S1CQ!wV0sQ3B!wD~!wDxsO2S3U!wDIU!wDUs!wD&s!{ejV!{e1A!{e1hQ3@!s81tQ3?!wY~!wYxtO2S3W!wYIW!wYUt!wY&t!{wv>!{w1lQ3=Q!#8p/hQ3<!wh1mQ3;!s\1uQ3:!wz~!wzxuO2S3X!wzIX!wzUu!wz&u!wzskQ39Q!#Ai/vQ38!wD~!wDxvO2S3Y!wDIY!wDUv!wD&v!#4siZ!w5-wQ37!w5~!w5xwO2S3[!w5I[!w5Uw!w5&w!w5j\!#3t06!#3t0yQ35!wG~!wGxyO2S3]!wGI]!wGUy!wG&y!wGj^!{V14Q!wY0zQ33!wG~!wGxzO2S3_!wGI_!wGUz!wG&z!wGj`!#E{02Q!#A~/zQ31Q!sJ0yQ30Q!w}0lQ2~!#=`0{Q2}!w}~!w}x{O2S3a!w}Ia!w}U{!w}&{!#=<rsQ2|!wz1!#b='Q3Zg018^!s?%O2!$#{0!s$QQ1FeO4i2E3HmipB012E!#rN$o").
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (ch : Z) (Σ : rts RT).
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - stack_of FGzungetc.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGzungetc <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGzungetc <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzungetc) <= LIVE_MAX.
Hypothesis Hch : in_int ch.
Hypothesis HU : gz_used g0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** The registers inside gzungetc's body (GzB/PGzungetcB's [UR] / [UP] at this call). *)
Local Notation UR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -64)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3v s4v s5v s6 s7 s8 s9 s10
       s11 t3 t4 t5 t6).
Local Notation UP xra t0 t1 t2 c a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 :=
  (UR xra t0 t1 t2 (wz c) a1 a2 a3 a4 a5 a6 a7 (wz (A + 120)) s3v (wz ((A + 120) ≫ 3 + SHB)) s5v t3 t4 t5 t6).

(** gzungetc's contract's post at this call. *)
Definition uA_Q (r : option G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (fst r))
                    (fun r s' m' a0' => rapi (Some g0) 0 A r s' m' a0' /\ rd_ok rd_eof (fst r) s'
                                        /\ pot_keep (Some g0) (fst r) /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzungetc <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzungetc)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (fst r)).

Lemma uA_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 64 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                 /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 64 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

Lemma uA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

Lemma uA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** In gzungetc's body: what the gz layer owns at the frame's sp, the client framed since the entry, the handle,
    the runtime at [Σ'], at most [crs] credits and [lvs] live chunks spent (gz_look's, then gz_fetch's too), and the
    live chunks kept. *)
Definition uA_inv (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -64)) tp lo
  /\ frame c sE st mE m sp ERRNO_IV
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

Lemma uA_sp' : bv_unsigned (wz (usp + -64)) = usp + -64.
Proof. pose proof uA_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** gzungetc's return, after writes [W] inside its frame and what the handle owns: the contract's post. *)
Lemma uA_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk bsegs m (usp + -64) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (gunB_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc r W P m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono bsegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> Z.min 0 (x_pos (g_x g0)) - 1 <= x_pos (g_x g') ->
  - 2 ^ 63 <= r < 2 ^ 63 -> frm0 fc ->
  implMA (mret (Some g', r)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g g' r W P F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hsub AMW HG Her' Hm' Hrok' Eo
         Hused Hfd' Hxp' Hr Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -64)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split; [| split; [exact Hrok'| split; [exact (uA_pot_rd g0 g' Hm0 Hm')| exact (uA_eca _ _ _ _ _ _ Henv1)]]].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact (HG m' HP MU WM MI)]|].
    split; [lia|]. split; [| exact (pf_api_read g' Her' Hm')].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| exact Hxp'].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** The return right after a stretch that writes nothing: -1, the handle as it is. *)
Lemma uA_exit_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g -> stk bsegs m (usp + -64) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (gunB_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (-1) []
                                    (fun _ => True) m) ms) ->
  gz_used g <= gz_used g0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  implMA (mret (Some g, -1)) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hused Hfd' Hxp' Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  eapply (uA_exit crs lvs Σ' PM' mo' st m g g (-1) [] (fun _ => True) F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw);
    [intros x _; exact I| | | exact Her| exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfd'| lia| lia| exact Hfc].
  - intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - intros m' _ MU' WM' _.
    assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps bsegs [] _ m m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
      cbv beta. cbn [disjoint_from]. exact I. }
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** [uA_exit] with the invariant's parts given one by one and gzungetc's whole budget: the return after a second
    callee (gz_error, after gz_look). *)
Lemma uA_exit_b : forall (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  envA Σ' c st m (owned (Some g)) (wz (usp + -64)) tp lo -> frame c sE st mE m sp ERRNO_IV -> ART RT Σ' m ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGzungetc <= rt_credit RT Σ' ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzungetc)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)) ->
  stk bsegs m (usp + -64) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (gunB_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc r W P m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono bsegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> Z.min 0 (x_pos (g_x g0)) - 1 <= x_pos (g_x g') ->
  - 2 ^ 63 <= r < 2 ^ 63 -> frm0 fc ->
  implMA (mret (Some g', r)) st uA_Q cf.
Proof.
  intros Σ' PM' mo' st m g g' r W P F fc Pm cf Henv Hfr ART' FRS SP0 VS0 CR LV LK STKf HM' HA Hw Hsub AMW HG Her' Hm'
         Hrok' Eo Hused Hfd' Hxp' Hr Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -64)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VS0|
    split; [exact LV| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    cbn [fst snd].
    split; [| split; [exact Hrok'| split; [exact (uA_pot_rd g0 g' Hm0 Hm')| exact (uA_eca _ _ _ _ _ _ Henv1)]]].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact (HG m' HP MU WM MI)]|].
    split; [lia|]. split; [| exact (pf_api_read g' Her' Hm')].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| exact Hxp'].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** Writes inside gzungetc's frame and what the handle owns (or none), with the runtime state kept: the invariant
    for the new handle. *)
Lemma uA_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z)),
  uA_inv crs lvs Σ' st m g -> stk bsegs m (usp + -64) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall m'', munch W m m'' -> wmono bsegs m m'' -> ART RT Σ' m'') ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) ->
  uA_inv crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' W Hinv STKf MU Hsub WM MI AMW Hgf' Her' Hm' Hrok' Eo.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -64)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite uA_sp'; lia) ltac:(rewrite uA_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -64)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -64)) tp lo Henv1); [rewrite uA_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))
            (conj Hgf' (conj Her' (conj Hm' (conj Hrok'
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV LK)))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition uA_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

Lemma uA_from_upd : forall (g : G) k, uA_from g -> 0 <= k -> uA_from (sk_upd g k).
Proof. intros g k [H1 H2] Hk. split; [exact H1| cbn [sk_upd set_pos set_x g_x x_pos]; lia]. Qed.

(** What a push leaves of what the handle owns. *)
Lemma uA_own_e : forall (g : G), 0 < g_size g -> zlen (b_data (g_out g)) = 2 * g_size g ->
  owned (Some (ug_e ch g)) = owned (Some g).
Proof.
  intros g Hs Hl. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_e.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_self g_size g_in g_out g_path g_msg g_strm b_ptr
       b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

Lemma uA_own_i : forall (g : G), 0 < x_next (g_x g) <= zlen (b_data (g_out g)) ->
  owned (Some (ug_i ch g)) = owned (Some g).
Proof.
  intros g Hn. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_i.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_next g_self g_size g_in g_out g_path g_msg
       g_strm b_ptr b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma uA_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  uA_inv crs lvs Σ' st m g -> stk bsegs m (usp + -64) usp -> munch [] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  uA_inv crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps bsegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  eapply (uA_inv_write crs lvs Σ' st m m' g g [] Hinv STKf MU);
    [intros x _; exact I| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The frame's stack from its cells. *)
Lemma uB_stk : forall (m : mem) j0,
  rw_cells bsegs m (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0) -> stk bsegs m (usp + -64) usp.
Proof.
  intros m j0 FR.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as S. unfold gunB_fr in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -64 + Z.of_nat 64) with usp in S by lia. exact S.
Qed.


(** The handle's head as the walks take it ([gunA_hd]: junk and again as word cells), and the rest of the relation. *)
Lemma uA_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells bsegs m A
         (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                  (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g)
                  (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem bsegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ (16 <= length pad0)%nat
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { pose proof (PGzlookB.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** The push at [GUNA_P]: the byte at the end of out, before x.next, or no room (gz_error, or a pending serious
    error kept). *)
Lemma uA_push : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (j0 : list byte) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs <= cr_of FGzungetc -> (lvs <= lv_of FGzungetc)%nat ->
  (x_have (g_x g) <> 0 ->
   crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat) ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (UP xra t0 t1 t2 ch a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_P) fc None m (seg_rom bsegs))) cf ->
  g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) ->
  0 <= ch < 2 ^ 31 -> frm0 fc ->
  implMA (un_push gops ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 F fc cf Hcrs Hlvs Hbud
         Hinv FR HM' HFD HA Hs Hused [Hfd0 Hxp0] Hp1 Hc Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uB_stk m _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps
    & Esk).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold POS_MAX in Ok3, Hp1.
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F2 Hol) as (op & Eop & Eoutp).
  pose proof Hmem as (_ & Mout & _). specialize (Mout Hol).
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (HS30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (Hin_out : In (addr op, addr op + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (op, zlen (b_data (g_out g)))). apply in_owned_out; [exact Hs| exact Eop]. }
  assert (Bo : addr op + zlen (b_data (g_out g)) <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ Hin_out). }
  assert (Ro : 0 < addr op /\ addr op + zlen (b_data (g_out g)) < 2 ^ 63).
  { pose proof Hrng as R. rewrite Forall_forall in R. exact (R _ Hin_out). }
  destruct (ug_push_sep addr dblocks iblocks g op Hs Eop Hdisj) as [DO _].
  assert (INO : In (outp, 2 * g_size g) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive. pose proof (Hlive _ (in_cons _ _ _ (in_owned_out dblocks iblocks g op Hs Eop))) as H.
    cbn [fst snd] in H. rewrite Elo, <- Eoutp in H. exact H. }
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  rewrite <- Hfile in DO. rewrite <- Eoutp in DO, Bo, Ro. rewrite Elo in DO, Bo, Ro.
  (* what a push writes is inside what the handle owns, and stays client-writable at the runtime *)
  assert (Hsub : sub_fp [(A, A + 136); (outp, outp + 2 * g_size g)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    pose proof (outside_mem _ _ _ _ Hin_out Hx) as X2.
    rewrite <- Hfile, <- Eoutp, Elo in *. unfold GZ_STATE_SIZE in *. split; [lia| split; [lia| exact I]]. }
  assert (AMW : forall m', munch [(A, A + 136); (outp, outp + 2 * g_size g)] m m' -> wmono bsegs m m' -> ART RT Σ' m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx; right; right; left;
      [exists A, 248; split; [exact INA| unfold GZ_STATE_SIZE in *; lia] | exists outp, (2 * g_size g); split; [exact INO| lia]]. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo', DO.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - (* the byte at the end of out *)
    rewrite (un_push_e gops ch g Eh0). rewrite gret_mret.
    rewrite Eh0 in GH.
    eapply (uA_exit crs lvs Σ' PM' mo' st m g (ug_e ch g) ch [(A, A + 136); (outp, outp + 2 * g_size g)]
              (fun m' => rw_cells bsegs m' A
                           (gunA_hd 1 (outp + 2 * g_size g - 1) (x_pos (g_x g) - 1) GZ_READ (g_fd g)
                              (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how
                              (g_again g) start eof 0 (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                              (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
                         /\ u8arr bsegs m' outp (upd (gz_bytes (b_data (g_out g))) (Z.to_nat (2 * g_size g - 1))
                                                   (Z_to_bv 8 ch)))
              F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA).
    + intros ms <-.
      first [eapply (gunB_wp_empty RT AF) | eapply (gunB_wp_empty RT) | eapply gunB_wp_empty];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART' | exact LOW'
              | exact INA | exact INO | exact FR | exact STK | exact GH | exact Mout | exact MI
              | (unfold gz_bytes; rewrite length_map; exact Elo) | lia].
    + exact Hsub.
    + exact AMW.
    + intros m' (GH' & U') MU WM MI'.
      assert (Hf' : gz_fields addr (ug_e ch g) inp outp (outp + 2 * g_size g - 1) start skip ni no how eof 0 rst ao).
      { pose proof (ug_e_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm) as H.
        replace (outp + (g_size g * 2 - 1)) with (outp + 2 * g_size g - 1) in H by lia. exact H. }
      assert (U2 : u8arr bsegs m' outp (gz_bytes (b_data (g_out (ug_e ch g))))).
      { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
        rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
        replace (g_size g * 2 - 1) with (2 * g_size g - 1) by lia. exact U'. }
      assert (Elen : zlen (b_data (g_out (ug_e ch g))) = zlen (b_data (g_out g))).
      { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
        apply zlen_lset1. lia. }
      split; [split; [exact Hfile|]|].
      * assert (GH'' : rw_cells bsegs m' A
                         (gz_head (x_have (g_x (ug_e ch g))) (outp + 2 * g_size g - 1) (x_pos (g_x (ug_e ch g)))
                            (g_mode (ug_e ch g)) (g_fd (ug_e ch g)) (addr (fst (g_path (ug_e ch g))))
                            (g_size (ug_e ch g)) (g_want (ug_e ch g)) inp outp (g_direct (ug_e ch g)) how start eof 0
                            (g_level (ug_e ch g)) (g_strategy (ug_e ch g)) rst skip (g_seek (ug_e ch g))
                            (g_err (ug_e ch g)) (msg_addr addr (ug_e ch g)) (pad0_14 (ug_e ch g) pad0) pad1)).
        { apply PGzlookB.glk_hd_toA; [exact Hm| exact L16|].
          change (msg_addr addr (ug_e ch g)) with (msg_addr addr g).
          unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_have x_pos g_mode g_fd
                            g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_seek g_err].
          rewrite Hm. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
        rewrite Hfile in Hzs, Hz, GH'', MU |- *. rewrite <- Elo in MU.
        exact (ug_rel_push bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 m m' g (ug_e ch g) (outp + 2 * g_size g - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
                 p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GH'' U2 Hf' Eain
                 eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl).
      * intros g1 E. injection E as <-. split; [exact (ug_e_ok ch g Hgok Hm Hs ltac:(unfold POS_MAX; lia))| split; lia].
    + exact (ug_e_er ch g Her Hm Hs).
    + exact Hm.
    + exact (sk_rd_same rd_eof g (ug_e ch g) st Hrok eq_refl eq_refl).
    + exact (uA_own_e g ltac:(lia) Elo).
    + assert (Eu : gz_used (ug_e ch g) = gz_used g - 1)
        by (unfold gz_used, ug_e; cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos g_seek
                                       g_skip]; lia).
      lia.
    + exact Hfd0.
    + unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
    + lia.
    + exact Hfc.
  - destruct (Hbud Eh0) as [Hcre Hlve].
    destruct (Z.eq_dec (x_have (g_x g)) (g_size g * 2)) as [Efull|Enf].
    + (* no room *)
      rewrite Efull in GH. replace (g_size g * 2) with (2 * g_size g) in GH by lia.
      assert (Hed : (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) \/ (g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR))
        by (unfold Z_OK, Z_BUF_ERROR; lia).
      destruct Hed as [Heok|[Hne1 Hne2]].
      2: { (* a serious error pending: -1, the error kept *)
        rewrite (un_push_keep gops ch g Eh0 Efull Hne1 Hne2).
        eapply sk_gbind; first [exact gbind_mbind | exact Hnobs | idtac].
        eapply sk_gret; first [exact gret_mret | idtac]. cbv beta. rewrite gret_mret.
        eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
          [ intros ms <-; first [eapply (gunB_wp_keep RT AF) | eapply (gunB_wp_keep RT) | eapply gunB_wp_keep];
              first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                    | exact INA | exact FR | exact STK | exact GH | exact MI
                    | (unfold Z_OK in Hne1; exact Hne1) | (unfold Z_BUF_ERROR in Hne2; exact Hne2)
                    | (unfold in_int in Ok18; lia) | lia]
          | exact Hused | exact Hfd0 | exact Hxp0 | exact Hfc ]. }
      (* gz_error(state, Z_DATA_ERROR, "out of room to push characters"), then -1 *)
      rewrite (un_push_full gops ch g Eh0 Efull Heok), gbind_mbind.
      destruct (F1 Hs) as (pi & Epi & Einp).
      destruct (Hz1 Hs) as (i & Ezi).
      pose proof Hmem as (_ & _ & _ & Hpath & _).
      pose proof (gz_fp_rlive addr dblocks iblocks g pi op i Hs Epi Eop Ezi) as Efp.
      assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                           (fp_of addr (rerr_rest iblocks g pi op i))).
      { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
        rewrite Forall_forall in D |- *. intros iv Hiv.
        unfold rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
        assert (Hiv' : In iv ((addr pi, addr pi + zlen (b_data (g_in g))) :: (addr op, addr op + zlen (b_data (g_out g)))
                              :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                              :: fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i))).
        { destruct Hiv as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; left; exact E|].
          right; right; right. apply in_or_app. right. exact E. }
        pose proof (D iv Hiv') as D'. cbv beta in D'. cbn [fst snd] in D'. exact D'. }
      assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
      { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
        pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
          as R1.
        cbn [fst snd] in R1. unfold zlen in R1. lia. }
      pose proof (rerr_perm dblocks iblocks g pi op i Hs Epi Eop Ezi) as P1.
      (* to gz_error's call *)
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-.
        first [eapply (gunB_wp_full RT AF) | eapply (gunB_wp_full RT) | eapply gunB_wp_full];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact FR | exact GH | exact MI
                | (unfold Z_OK, Z_BUF_ERROR in Heok; exact Heok) | lia]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & t0'' & ->) & HA2).
      clear HA2x.
      pose proof (ERRA g Z_DATA_ERROR (Some msg_no_room) GUNA_MSG (rerr_rest iblocks g pi op i)
                    nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_DATA_ERROR; lia) Ok18
                    ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25
                    ltac:(unfold rerr_rest; cbn [app]; right; right; left; reflexivity)
                    ltac:(unfold rerr_rest; rewrite length_app; cbn [length]; pose proof (Hiblen i); lia) HOr Hmok Hmr)
        as EC.
      cbv zeta in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames). 16: exact HA2.
      * exact EC.
      * (* the env, in gz_error's order of what is owned *)
        assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                         + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ rerr_rest iblocks g pi op i))%nat)
          by (rewrite <- (Permutation_length P1); exact Hbd).
        exact (conj (Lperm _ _ _ _ _ _ _ _ P1 Henv0) (conj Htp (conj (Permutation_Forall P1 Hlive)
                 (conj Hcl (conj Hcf LB1))))).
      * cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
        split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
        split; [exact (uA_msg_cstr m MI)|]. split; [exact uA_msg_ro|].
        split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
        split; [unfold GUNA_MSG; lia|]. split; [change (zlen msg_no_room) with 30; unfold GUNA_MSG, SEGTOP_A; lia|].
        split; [intros _; exact uA_lit|].
        intros _. exists (gz_bytes [0]). split; [exact uA_msg_slack|].
        split; vm_compute; intros Hc0'; discriminate Hc0'.
      * constructor.
      * rewrite uA_sp'. pose proof Hstk as (_ & _ & _ & Hs4). lia.
      * rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PM' mo' HFD).
      * exact (pin_mat_stable PM' mo' HM').
      * exact ART'.
      * unfold call_ok. rewrite uA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
        clear - USP16. Z.div_mod_to_equations. lia.
      * rewrite uA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
      * rewrite FRS. lia.
      * lia.
      * lia.
      * intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
        destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                           -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
        destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
        cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
        rewrite ret_pc_even in HC' by (unfold GUNA_RE; lia).
        cbv beta. rewrite gret_mret.
        pose proof Herr' as (have' & err' & msg' & -> & _ & _).
        (* the env back in the handle's order of what is owned; the frame; gzungetc's own frame kept *)
        pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
        pose proof (rerr_perm' dblocks iblocks g have' err' msg' pi op i Hs Epi Eop Ezi) as P2. cbv zeta in P2.
        assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (set_msg msg' (set_err err' (set_have have' g)))))
                          (wz (usp + -64)) tp lo).
        { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                           + length (owned (Some (set_msg msg' (set_err err' (set_have have' g))))))%nat)
            by (rewrite <- (Permutation_length P2); exact Hbd2).
          exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
                   (conj Hcl2 (conj Hcf2 LB2))))). }
        pose proof (Lmono c st st2 m m2 sp (wz (usp + -64)) [] ERRNO_IV Hfr2 ltac:(rewrite uA_sp'; lia) (fun _ _ => I)) as Fr2.
        assert (FR2 : rw_cells bsegs m2 (usp + -64)
                        (gunB_fr ra s0 s1 s2 s3 s4 s5 j0)).
        { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
          apply (Labove c st st2 m m2 (wz (usp + -64)) [] yq Hfr2); [rewrite uA_sp'; lia| exact I]. }
        (* the handle after gz_error *)
        rewrite Hfile in Hzs, Hz, GH2, Hk2, Hmsg2.
        assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                          (set_msg msg' (set_err err' (set_have have' g)))).
        { exact (rerr_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzri m m2 g
                   (set_msg msg' (set_err err' (set_have have' g))) Z_DATA_ERROR pi op i nxt inp outp start skip ni no ti to
                   how eof past rst ao pad0 pad1 p1 p2 Hs Hm Eh0 Eain Epi Eop Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
                   Herr' GH2 Hmsg2). }
        assert (Hgf2 : gzh st2 m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
        { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
          split; [exact (rerr_ok g _ Z_DATA_ERROR Hgok Herr' ltac:(unfold in_int, Z_DATA_ERROR; lia))| split; lia]. }
        assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))) by exact (rerr_er g _ Her Hm Herr' Hmo').
        assert (Hrok2 : rd_ok rd_eof (Some (set_msg msg' (set_err err' (set_have have' g)))) st2).
        { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
        (* the return: -1 *)
        eapply (uA_exit_b Σ2 (fun _ => True) (cfg_model cf2) st2 m2 (set_msg msg' (set_err err' (set_have have' g)))
                  (set_msg msg' (set_err err' (set_have have' g))) (-1) [] (fun _ => True) FF2 fcc2 _ cf2 Henv3
                  (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) ART2).
        -- rewrite FRS2. exact FRS.
        -- rewrite SP2. exact SP0.
        -- rewrite VS2. exact VS0.
        -- lia.
        -- lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ LK (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ P1 LK2))).
        -- exact (uB_stk m2 _ FR2).
        -- exact mat_stable_true.
        -- exact (asta_pin RT Σ2 _ _ cf2 HC').
        -- intros ms <-. eapply gunB_wre;
             first [exact FR2 | exact STK2 | exact MI2 | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS
                   | exact LO | exact SPH].
        -- intros x _. exact I.
        -- intros m' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m' [] lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
           apply wclient_nil.
        -- intros m' _ MU' WM' _.
           assert (KEEP : keeps bsegs (fp_of addr (owned (Some (set_msg msg' (set_err err' (set_have have' g)))))) m2 m').
           { apply (disj_all_keeps bsegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
             cbv beta. cbn [disjoint_from]. exact I. }
           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ _ Hgf2
                    (proj1 (pf_api_read _ Her2 Hm _ eq_refl)) KEEP).
        -- exact Her2.
        -- exact Hm.
        -- exact Hrok2.
        -- reflexivity.
        -- exact Hused.
        -- exact Hfd0.
        -- cbn [set_msg set_err set_have set_x g_x x_pos]. lia.
        -- lia.
        -- exact Hfc2.
    + (* the byte before x.next *)
      specialize (Hhv Eh0).
      assert (HH : 0 < x_have (g_x g) < g_size g * 2) by lia.
      assert (Hn0 : x_next (g_x g) <> 0) by lia.
      rewrite (un_push_i gops ch g Eh0 Enf Hn0). rewrite gret_mret.
      pose proof (F3 Hol (fun _ => Eh0)) as Enxt.
      eapply (uA_exit crs lvs Σ' PM' mo' st m g (ug_i ch g) ch [(A, A + 136); (outp, outp + 2 * g_size g)]
                (fun m' => rw_cells bsegs m' A
                             (gunA_hd (x_have (g_x g) + 1) (nxt - 1) (x_pos (g_x g) - 1) GZ_READ (g_fd g)
                                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_junk g) how
                                (g_again g) start eof 0 (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
                                (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
                           /\ u8arr bsegs m' outp (upd (gz_bytes (b_data (g_out g))) (Z.to_nat (nxt - 1 - outp))
                                                     (Z_to_bv 8 ch)))
                F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA).
      * intros ms <-.
        first [eapply (gunB_wp_insert RT AF) | eapply (gunB_wp_insert RT) | eapply gunB_wp_insert];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact INO | exact FR | exact STK | exact GH | exact Mout | exact MI
                | (unfold gz_bytes; rewrite length_map; exact Elo) | lia].
      * exact Hsub.
      * exact AMW.
      * intros m' (GH' & U') MU WM MI'.
        pose proof (ug_i_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm Hs Eh0) as Hf'.
        assert (U2 : u8arr bsegs m' outp (gz_bytes (b_data (g_out (ug_i ch g))))).
        { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
          rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
          replace (x_next (g_x g) - 1) with (nxt - 1 - outp) by lia. exact U'. }
        assert (Elen : zlen (b_data (g_out (ug_i ch g))) = zlen (b_data (g_out g))).
        { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
          apply zlen_lset1. lia. }
        split; [split; [exact Hfile|]|].
        -- assert (GH'' : rw_cells bsegs m' A
                            (gz_head (x_have (g_x (ug_i ch g))) (nxt - 1) (x_pos (g_x (ug_i ch g)))
                               (g_mode (ug_i ch g)) (g_fd (ug_i ch g)) (addr (fst (g_path (ug_i ch g))))
                               (g_size (ug_i ch g)) (g_want (ug_i ch g)) inp outp (g_direct (ug_i ch g)) how start eof 0
                               (g_level (ug_i ch g)) (g_strategy (ug_i ch g)) rst skip (g_seek (ug_i ch g))
                               (g_err (ug_i ch g)) (msg_addr addr (ug_i ch g)) (pad0_14 (ug_i ch g) pad0) pad1)).
           { apply PGzlookB.glk_hd_toA; [exact Hm| exact L16|].
             change (msg_addr addr (ug_i ch g)) with (msg_addr addr g).
             unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_have x_pos g_mode g_fd
                               g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_seek g_err].
             rewrite Hm. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
           rewrite Hfile in Hzs, Hz, GH'', MU |- *. rewrite <- Elo in MU.
           exact (ug_rel_push bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    m m' g (ug_i ch g) (nxt - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
                    p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GH'' U2 Hf' Eain
                    eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl).
        -- intros g1 E. injection E as <-.
           split; [exact (ug_i_ok ch g Hgok Her Hm HH ltac:(unfold POS_MAX; lia))| split; lia].
      * exact (ug_i_er ch g Her Hm Eh0).
      * exact Hm.
      * exact (sk_rd_same rd_eof g (ug_i ch g) st Hrok eq_refl eq_refl).
      * exact (uA_own_i g ltac:(lia)).
      * assert (Eu : gz_used (ug_i ch g) = gz_used g - 1)
          by (unfold gz_used, ug_i; cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos g_seek
                                         g_skip]; lia).
        lia.
      * exact Hfd0.
      * unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
      * lia.
      * exact Hfc.
Qed.

(** gzungetc's continuation after gz_skip with c < 0: -1, whatever gz_skip returned. *)
Lemma uB_k_neg : forall (g : G) (r : Z), ch < 0 -> un_k gops ch (g, r) = gret gops (Some g, -1).
Proof.
  intros g r Hc. unfold un_k. destruct (r =? -1); [reflexivity|].
  replace (ch <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hc). reflexivity.
Qed.

(** The handle's block is live at the runtime state of the invariant. *)
Lemma uB_ina : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  uA_inv crs lvs Σ' st m g -> In (A, 248) (rt_live RT Σ').
Proof.
  intros crs lvs Σ' st m g Hinv.
  pose proof Hinv as (Henv & _ & Hgf & _ & Hm & _).
  pose proof Henv as (_ & _ & Hlive & _).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & _ & _ & _ & _ & _ & _ & _ & _ & Hfile & _).
  inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H.
Qed.

(** From the skip test (SK): no skip pending (c < 0 gives -1, else the push), or gz_skip(state) by [SKIPB], then
    -1 (c < 0, or gz_skip's -1) or the push. *)
Lemma uB_sk : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (j0 : list byte) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + skip_cr + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + skip_lv + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (UP xra t0 t1 t2 ch a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_SK) fc None m (seg_rom bsegs))) cf ->
  g_size g <> 0 -> gz_used g <= gz_used g0 -> uA_from g -> - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implMA (un_j2 gops gfuel ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 F fc cf Hb1 Hb2 Hinv FR HM'
         HFD HA Hs Hused Hfrom Hp1 Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uB_stk m _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & _ & _ & _ & Esk).
  subst skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  pose proof (uB_ina crs lvs Σ' st m g Hinv) as INA.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hch as Hchi. unfold in_int in Hchi.
  unfold un_j2. eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  destruct (Z.eq_dec (g_skip g) 0) as [Ek0|Ek].
  - (* no skip pending *)
    eapply skA_pending0; try first [exact gret_mret | exact Ek0].
    cbv beta. rewrite un_k_ok.
    rewrite Ek0 in GH.
    destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
    + rewrite gret_mret.
      eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
        [ intros ms <-; first [eapply (gunB_wsk_none_neg RT AF) | eapply (gunB_wsk_none_neg RT) | eapply gunB_wsk_none_neg];
            first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                  | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]
        | exact Hused | exact (proj1 Hfrom) | exact (proj2 Hfrom) | exact Hfc ].
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. first [eapply (gunB_wsk_none RT AF) | eapply (gunB_wsk_none RT) | eapply gunB_wsk_none];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                  | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & ->) & HA1). clear HA1x.
      assert (Hbud : x_have (g_x g) <> 0 ->
                     crs + cr_of FGz_error <= cr_of FGzungetc /\ (lvs + lv_of FGz_error <= lv_of FGzungetc)%nat)
        by (intros _; split; lia).
      exact (uA_push crs lvs Σ' PM' mo' st m g j0 xra t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 F fc c1
               ltac:(lia) ltac:(lia) Hbud Hinv FR HM' HFD HA1 Hs Hused Hfrom Hp1 ltac:(lia) Hfc).
  - (* a skip pending: gz_skip(state) *)
    unfold gz_skip_pending. rewrite (proj2 (Z.eqb_neq _ _) Ek). cbn [negb].
    assert (Hsk : 0 < g_skip g < 2 ^ 63) by lia.
    pose proof (gz_used_ok g Hgok) as U0.
    assert (Hroom : x_pos (g_x g) + g_skip g <= POS_MAX) by lia.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. first [eapply (gunB_wsk_call RT AF) | eapply (gunB_wsk_call RT) | eapply gunB_wsk_call];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                  | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & ->) & HA1). clear HA1x.
    pose proof (SKIPB g A Hsk Hroom) as SKC. unfold call_contract_A in SKC.
    eapply implMA_mono.
    { eapply SKC.
      - exact Henv.
      - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm|]; split; [exact Her| exact Hrok]|].
        exact (uA_eca _ _ _ _ _ _ (proj1 Henv)).
      - constructor.
      - rewrite uA_sp'. pose proof Hstk as (_ & _ & Hs3 & _). lia.
      - rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
      - exact Hfc.
      - exact (pin_fdfs_only PM' mo' HFD).
      - exact (pin_mat_stable PM' mo' HM').
      - exact ART'.
      - unfold call_ok. rewrite uA_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
        clear - USP16. Z.div_mod_to_equations. lia.
      - rewrite uA_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
      - rewrite FRS. lia.
      - lia.
      - lia.
      - exact HA1. }
    intros [ga rr] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
    destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as ((Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) & (Hxp1 & Hxp2) & Hfd1 & Hsk1 & Hsz1 & Hu1 & _ & _).
    cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hxp1, Hxp2, Hfd1, Hsk1, Hsz1, Hu1, Henv2.
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
    rewrite ret_pc_even in HC' by (unfold GUNA_SKR; lia).
    subst e0.
    pose proof (Lmono c st s' m m2 sp (wz (usp + -64)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite uA_sp'; lia) (fun x H => H))
      as Fr2.
    assert (FR2 : rw_cells bsegs m2 (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0)).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c st s' m m2 (wz (usp + -64)) ERRNO_IV yq Hfr2); [rewrite uA_sp'; lia| apply uA_out_errno; lia]. }
    pose proof (uB_stk m2 _ FR2) as STKf2.
    assert (Hinv2 : uA_inv (crs + skip_cr) (lvs + skip_lv) Σ2 s' m2 ga).
    { refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) (conj Hgfa (conj Hera (conj Hmga (conj Hroka
               (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
      - rewrite FRS2. exact FRS.
      - rewrite SP2. exact SP0.
      - rewrite VS2. exact VS0.
      - lia.
      - lia.
      - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2). }
    pose proof Hgfa as [_ Hoka]. destruct (Hoka ga eq_refl) as (Hgoka & _).
    pose proof (gz_used_ok ga Hgoka) as U1.
    assert (Hused2 : gz_used ga <= gz_used g0) by lia.
    assert (Hfd2 : g_fd ga = g_fd g0) by (rewrite Hfd1; exact (proj1 Hfrom)).
    assert (Hxp3 : x_pos (g_x g0) <= x_pos (g_x ga)) by (pose proof (proj2 Hfrom); lia).
    assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW').
    pose proof (uB_ina _ _ Σ2 s' m2 ga Hinv2) as INA2.
    destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
    + (* c < 0: -1 *)
      rewrite (uB_k_neg ga rr Hneg), gret_mret.
      eapply (uA_exit_same (crs + skip_cr) (lvs + skip_lv) Σ2 (fun _ => True) (cfg_model cf') s' m2 ga FF2 fc2 _ cf'
                ltac:(lia) ltac:(lia) Hinv2 STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf' HC'));
        [ intros ms <-; first [eapply (gunB_wskr_neg RT AF) | eapply (gunB_wskr_neg RT) | eapply gunB_wskr_neg];
            first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
                  | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact MI2 | lia]
        | exact Hused2 | exact Hfd2 | exact Hxp3 | exact Hfc2 ].
    + destruct Hr as [Er|Er]; subst rr; rewrite gzw_wz in HC'.
      * (* gz_skip returned 0: c back into a0, the push *)
        rewrite un_k_ok. replace (ch <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                  (asta_pin RT Σ2 _ _ cf' HC')).
        { intros ms <-. first [eapply (gunB_wskr_ok RT AF) | eapply (gunB_wskr_ok RT) | eapply gunB_wskr_ok];
            first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
                  | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact MI2 | lia]. }
        intros c3 HA3x.
        destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & (a1'' & a2'' & ->) & HA3). clear HA3x.
        assert (Hs2 : g_size ga <> 0) by exact (Hsz1 eq_refl Hs).
        assert (Hbud2 : x_have (g_x ga) <> 0 ->
                        crs + skip_cr + cr_of FGz_error <= cr_of FGzungetc
                        /\ (lvs + skip_lv + lv_of FGz_error <= lv_of FGzungetc)%nat)
          by (intros _; split; lia).
        exact (uA_push (crs + skip_cr) (lvs + skip_lv) Σ2 (fun _ => True) (cfg_model cf') s' m2 ga j0 (wz GUNA_SKR)
                 v0 v1 v2 a1'' a2'' e3 e4 e5 e6 e7 s3v (wz ch) v3 v4 v5 v6 FF2 fc2 c3 ltac:(lia) ltac:(lia) Hbud2 Hinv2
                 FR2 mat_stable_true fdfs_only_true HA3 Hs2 Hused2 (conj Hfd2 Hxp3) ltac:(lia) ltac:(lia) Hfc2).
      * (* gz_skip returned -1: -1 *)
        rewrite un_k_err, gret_mret.
        eapply (uA_exit_same (crs + skip_cr) (lvs + skip_lv) Σ2 (fun _ => True) (cfg_model cf') s' m2 ga FF2 fc2 _ cf'
                  ltac:(lia) ltac:(lia) Hinv2 STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf' HC'));
          [ intros ms <-; first [eapply (gunB_wskr_fail RT AF) | eapply (gunB_wskr_fail RT) | eapply gunB_wskr_fail];
              first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
                  | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact MI2 | lia]
          | exact Hused2 | exact Hfd2 | exact Hxp3 | exact Hfc2 ].
Qed.

(** From the entry test (J1): refused (a serious error, no stall, no output buffer: -1), or on to the skip test (a
    read handle has no stall: [gz_er]'s again = 0). *)
Lemma uB_j1 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (j0 : list byte) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  crs + skip_cr + cr_of FGz_error <= cr_of FGzungetc ->
  (lvs + skip_lv + lv_of FGz_error <= lv_of FGzungetc)%nat ->
  uA_inv crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (UR xra t0 t1 t2 (wz ch) a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6) F (wz GUNA_J1) fc None m
            (seg_rom bsegs))) cf ->
  same_pos g0 g -> ((g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_size g <> 0) ->
  - POS_MAX < x_pos (g_x g0) -> frm0 fc ->
  implMA (un_j1 gops gfuel ch g) st uA_Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g j0 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s3v s4v s5v t3 t4 t5 t6 F fc cf Hb1 Hb2
         Hinv FR HM' HFD HA Hsp0 Hsz Hp0 Hfc.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite uA_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (uB_stk m _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (uA_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & _ & _ & _ & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf & Eag).
  pose proof Hgok as (_ & _ & _ & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  unfold in_int in Ok18.
  pose proof Hsp0 as (P1 & P2 & P3 & P4 & P5).
  assert (Hused : gz_used g <= gz_used g0) by (rewrite (same_pos_used g0 g Hsp0); lia).
  assert (Hfrom : uA_from g) by (split; [exact P5| lia]).
  assert (Hp1 : - POS_MAX < x_pos (g_x g)) by lia.
  pose proof (uB_ina crs lvs Σ' st m g Hinv) as INA.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  rewrite Eag in GH.
  destruct (un_refused g) eqn:Eref.
  - (* refused: -1 *)
    rewrite (un_j1_refused gops gfuel ch g Eref). rewrite gret_mret.
    assert (Href : g_err g <> 0 /\ g_err g <> -5 /\ g_size g = 0).
    { unfold un_refused, Z_OK, Z_BUF_ERROR in Eref.
      destruct (Z.eqb_spec (g_err g) 0); [discriminate Eref|].
      destruct (Z.eqb_spec (g_err g) (-5)); [discriminate Eref|].
      destruct (Z.eqb_spec (g_size g) 0); [| rewrite andb_false_r in Eref; discriminate Eref].
      split; [assumption| split; assumption]. }
    destruct Href as (N1 & N2 & E3).
    eapply (uA_exit_same crs lvs Σ' PM' mo' st m g F fc _ cf ltac:(lia) ltac:(lia) Hinv STKf HM' HA);
      [ intros ms <-; first [eapply (gunB_wj1_refused RT AF) | eapply (gunB_wj1_refused RT) | eapply gunB_wj1_refused];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact N1 | exact N2 | exact E3
                | lia]
      | exact Hused | exact P5 | lia | exact Hfc ].
  - (* on to the skip test *)
    rewrite (un_j1_go gops gfuel ch g Eref).
    eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
    rewrite (un_unstall0 gops g Eag).
    eapply sk_gret; try exact gret_mret. cbv beta.
    assert (Hgo : g_err g = 0 \/ g_err g = -5 \/ g_size g <> 0).
    { destruct (Z.eq_dec (g_err g) 0) as [E|N1]; [left; exact E|].
      destruct (Z.eq_dec (g_err g) (-5)) as [E|N2]; [right; left; exact E|].
      destruct (Z.eq_dec (g_size g) 0) as [E|N3]; [| right; right; exact N3].
      exfalso. unfold un_refused, Z_OK, Z_BUF_ERROR in Eref. rewrite Eag, E in Eref.
      destruct (Z.eqb_spec (g_err g) 0); [contradiction|].
      destruct (Z.eqb_spec (g_err g) (-5)); [contradiction|]. discriminate Eref. }
    assert (Hs : g_size g <> 0).
    { destruct Hgo as [E|[E|N]]; [apply Hsz; left; exact E| apply Hsz; right; exact E| exact N]. }
    assert (SK : forall (a1' a2' a3' : word) c1,
               ASTA RT Σ' (pin PM' mo')
                 (eq (MS (UP xra t0 t1 t2 ch a1' a2' a3' a4 a5 a6 a7 s3v s5v t3 t4 t5 t6) F (wz GUNA_SK) fc None m
                         (seg_rom bsegs))) c1 ->
               implMA (un_j2 gops gfuel ch g) st uA_Q c1).
    { intros a1' a2' a3' c1 HA1.
      exact (uB_sk crs lvs Σ' PM' mo' st m g j0 xra t0 t1 t2 a1' a2' a3' a4 a5 a6 a7 s3v s5v t3 t4 t5 t6 F fc c1 Hb1 Hb2
               Hinv FR HM' HFD HA1 Hs Hused Hfrom Hp1 Hfc). }
    destruct (Z.eq_dec (g_err g) 0) as [E0|N0]; [| destruct (Z.eq_dec (g_err g) (-5)) as [E5|N5]].
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. first [eapply (gunB_wj1_ok RT AF) | eapply (gunB_wj1_ok RT) | eapply gunB_wj1_ok];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact GH | exact MI | (left; exact E0) | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & ->) & HA1). clear HA1x.
      exact (SK a1' a2' a3' c1 HA1).
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. first [eapply (gunB_wj1_ok RT AF) | eapply (gunB_wj1_ok RT) | eapply gunB_wj1_ok];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact GH | exact MI | (right; exact E5) | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & ->) & HA1). clear HA1x.
      exact (SK a1' a2' a3' c1 HA1).
    + eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. first [eapply (gunB_wj1_ser RT AF) | eapply (gunB_wj1_ser RT) | eapply gunB_wj1_ser];
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
                | exact INA | exact GH | exact MI | exact N0 | exact N5 | exact Hs | lia]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & ->) & HA1). clear HA1x.
      exact (SK a1' a2' a3' c1 HA1).
Qed.

(** At the entry, the frame pushed (writes in [usp - 64, usp) only): the invariant, nothing spent. *)
Lemma uA_entry_inv : forall m1, munch [(usp - 64, usp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  uA_inv 0 0 Σ sE m1 g0.
Proof.
  intros m1 MU WM MI1 Hgf Her Hrok.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hbelow.
  assert (Henv1 : env c sE m1 (owned (Some g0)) (wz (usp + -64)) tp lo).
  { apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -64)) tp lo HenvE0); [rewrite uA_sp'; lia| | exact WM| exact MI1].
    eapply munch_weaken; [| exact MU]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (Lloc c sE mE m1 sp [] (usp - 64) MU WM ltac:(do 3 eexists; split; [exact HenvE0| lia])) as Fr1.
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps bsegs _ _ mE m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 Hgf
                (proj1 (pf_api_read g0 Her Hm0 g0 eq_refl)) KEEP) as Hgf1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  refine (conj _ (conj (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))
            (conj Hgf1 (conj Her (conj Hm0 (conj Hrok (conj ART1 (conj eq_refl (conj eq_refl (conj eq_refl
            (conj _ (conj _ (live_keep_refl _ _ _))))))))))))).
  - split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - lia.
  - lia.
Qed.

(** From gzungetc's entry, a read handle: gz_look when fresh (it returns to LKR, then the entry test), else the entry
    test. *)
Lemma uA_entry : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> - POS_MAX < x_pos (g_x g0) ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz ch) (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GUNA mE)) cf ->
  implMA (gzungetc gops gfuel ch (Some g0)) sE uA_Q cf.
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hgf Her Hrok Hp1 HA.
  pose proof uA_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hfk3 & Hc0 & Hcf0 & Hc1 & Hc2 & Hl2).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _ & _ & _ & _).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  destruct (uA_rel sE mE g0 Hgf Hm0) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst &
    ao & pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & _ & Hgok & _ & Ehw & _ & _ & _).
  subst how.
  pose proof Hgok as (Ok1 & Ok2 & _ & _ & _ & _ & _ & _ & Ok9 & _).
  unfold in_int in Ok9.
  destruct (Her g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & _).
  assert (INA : In (A, 248) (rt_live RT Σ)).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (af_client_consts RT AF Σ mE HartE) as CC.
  rewrite (un_unfold gops gfuel ch g0 Hm0).
  (* not fresh: straight to the entry test *)
  assert (ENT : (g_how g0 <> LOOK \/ x_have (g_x g0) <> 0) ->
                implMA (gbind gops (gret gops g0) (un_j1 gops gfuel ch)) sE uA_Q cf).
  { intros Hne.
    eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
    eapply sk_gret; try exact gret_mret. cbv beta.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. first [eapply (gunB_wentry RT AF) | eapply (gunB_wentry RT) | eapply gunB_wentry];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HartE
              | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hne | lia]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HJ & HA1). clear HA1x.
    destruct HJ as (xra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & s3v' & m1 &
                    j0' & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (uA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    assert (Hsz2 : (g_err g0 = Z_OK \/ g_err g0 = Z_BUF_ERROR) -> g_size g0 <> 0).
    { intros _. destruct Hne as [N|N].
      - destruct Ehow as [E|(_ & _ & Sz)]; [exfalso; exact (N E)| exact Sz].
      - specialize (Hhv N). lia. }
    exact (uB_j1 0 0%nat Σ PMc mo0 sE m1 g0 j0' xra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s1 s3v' s4 s5 t3' t4' t5'
             t6' F fc c1 ltac:(lia) ltac:(lia) Hinv1 FR1 Hms Hfd HA1 (same_pos_refl g0) Hsz2 Hp1 Hfc). }
  destruct (Z.eqb_spec (g_how g0) LOOK) as [Ehl|Nhl]; cbn [andb]; [| exact (ENT (or_introl Nhl))].
  destruct (Z.eqb_spec (x_have (g_x g0)) 0) as [Eh0|Nh0]; [| exact (ENT (or_intror Nh0))].
  clear ENT.
  (* a fresh read handle: gz_look first *)
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  eapply sk_gbind; try first [exact gbind_mbind | exact Hnobs].
  rewrite Eh0, Ehl in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. first [eapply (gunB_wtolook RT AF) | eapply (gunB_wtolook RT) | eapply gunB_wtolook];
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact HartE
            | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (s3v' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & m1 & j0' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  pose proof (uA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
  pose proof Hinv1 as (Henv1 & Hfr1 & Hgf1 & _ & _ & _ & ART1 & _).
  pose proof (LOOKA g0 A Eh0) as LKC. unfold gz_contract_A, call_contract_A in LKC. rewrite Hpcl in LKC.
  eapply implMA_mono.
  { eapply LKC.
    - exact Henv1.
    - cbv beta. split; [split; [split; [exact Hgf1| reflexivity]|]; split; [exact Hm0|]; split; [exact Her| exact Hrok]|].
      exact (uA_eca _ _ _ _ _ _ (proj1 Henv1)).
    - constructor.
    - rewrite uA_sp'. pose proof Hstk as (_ & Hs2 & _). lia.
    - rewrite uA_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite uA_sp'. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite uA_sp'. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [ga ra'] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] _].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite uA_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GUNA_LKR; lia).
  assert (FR2 : rw_cells bsegs m2 (usp + -64) (gunB_fr ra s0 s1 s2 s3 s4 s5 j0')).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE s' m1 m2 (wz (usp + -64)) ERRNO_IV yq Hfr2); [rewrite uA_sp'; lia| apply uA_out_errno; lia]. }
  assert (Hinv2 : uA_inv (cr_of FGz_look) (lv_of FGz_look) Σ2 s' m2 ga).
  { refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c sE s' m1 m2 sp (wz (usp + -64)) ERRNO_IV ERRNO_IV Hfr2
                                                             ltac:(rewrite uA_sp'; lia) (fun x H => H)))
             (conj Hgfa (conj Hera (conj Hmga (conj Hroka (conj ART2 (conj FRS2 (conj SP2 (conj VS2 (conj _ (conj _ LK2)))))))))))).
    - lia.
    - lia. }
  eapply sk_gret; try exact gret_mret. cbv beta.
  assert (Hsz2 : (g_err ga = Z_OK \/ g_err ga = Z_BUF_ERROR) -> g_size ga <> 0).
  { intros Herr0. destruct Hr as [E|E]; [exact (proj1 Hlra E)|].
    destruct (proj2 Hlra E) as [N1 N2]. destruct Herr0; contradiction. }
  (* gz_look's return: c back into a0 (from s1), on to J1 *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ2 _ _ cf' HC')).
  { intros ms <-. first [eapply (gunB_wlkr RT AF) | eapply (gunB_wlkr RT) | eapply gunB_wlkr];
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact MI2 | lia]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & -> & HA3). clear HA3x.
  exact (uB_j1 (cr_of FGz_look) (lv_of FGz_look) Σ2 (fun _ => True) (cfg_model cf') s' m2 ga j0' (wz GUNA_LKR) v0 v1 v2
           e1 e2 e3 e4 e5 e6 e7 (wz ch) s3v' s4 s5 v3 v4 v5 v6 FF2 fc2 c3 ltac:(lia) ltac:(lia)
           Hinv2 FR2 mat_stable_true fdfs_only_true HA3 Hposa Hsz2 Hp1 Hfc2).
Qed.

End Paths.

Theorem gzungetc_okA :
  gzungetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzungetc_stmtA, gz_contract_A, call_contract_A. intros f file ch Hc Hapi Hroom Hpos1.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Ha0 & [Hf Ha1] & Hrok & _). subst a0 a1. rewrite gzw_wz in HA.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hstk as (Hstk1 & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO64 : lo <= usp - 64) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold in_int in Hc.
  (* the frame push's writes: the runtime, the env and the owned blocks after them *)
  assert (AM : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV0 : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned f) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  assert (ENV : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp ERRNO_IV /\ errno_cellA m').
  { intros m' MU' WM' MI'. destruct (ENV0 m' MU' WM' MI') as [E1 F1].
    split; [exact E1|]. split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV F1 (Z.le_refl _) (fun _ _ => I))|].
    destruct (law_errno_cellA _ _ _ _ _ _ _ E1 Htp) as ([e0 Er0] & _). exists e0.
    assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
    rewrite ETP0 in Er0. exact Er0. }
  assert (KEEP : forall m', munch [(usp - 64, usp)] m m' -> wmono bsegs m m' -> keeps bsegs (fp_of addr (owned f)) m m').
  { intros m' MU' WM'. apply (disj_all_keeps bsegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzungetc. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (gunB_wnull RT AF) with (A := 8) | eapply (gunB_wnull RT AF) | eapply gunB_wnull with (A := 8)
            | eapply gunB_wnull];
        first [exact ST0 | exact MI | exact LO64 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    destruct (ENV m' MU' WM' MI') as (Henv' & Hfr' & Hec').
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr'|]. split; [apply keeps_nil|].
      cbn [fst snd]. split; [| split; [intros g' E; discriminate E| split; [exact (pot_keep_refl _)| exact Hec']]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))| intros g' E; discriminate E].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* a handle: its head cells, its block live, 8-aligned and below the stack *)
  pose proof Hf as Hf'. destruct Hf' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof Hgok as (_ & _ & _ & Ok4 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  pose proof (Hroom g eq_refl) as HU. rewrite Z.add_0_r in HU. fold (gz_used g) in HU.
  pose proof (Hpos1 g eq_refl) as Hp1.
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
  2:{ (* not a read handle: -1 *)
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (uA_hd_any g m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead) as (jk & GHj).
    unfold in_int in Ok4.
    rewrite (un_notread gops gfuel ch g Hm). rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (gunB_wnotread RT AF) with (lo := lo);
        first [exact HAp0 | exact HA8 | exact USPH | exact LOS | exact LO64 | exact HART | exact LOW | exact INA
              | exact ST0 | exact CC | exact GHj | exact MI | exact Hm | (unfold GZ_STATE_SIZE in *; lia) | ul | lia]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    destruct (ENV m' MU' WM' MI') as (Henv' & Hfr' & Hec').
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf Hsrc
                  (KEEP m' MU' WM')) as Hfm.
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact Hfr'|]. split; [apply keeps_nil|].
      cbn [fst snd]. split; [| split; [exact Hrok| split; [exact (pot_keep_refl _)| exact Hec']]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact Hfm]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  eapply (uA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g ch Σ);
    first [exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr | exact Hm
          | exact HAp0 | exact HA8 | exact HAlo | exact Hfd | exact Hms | exact Hfc | exact Hf | exact Her | exact Hrok
          | exact Hp1 | exact HA | exact HU | (unfold in_int; lia) | lia].
Qed.

End Main.

