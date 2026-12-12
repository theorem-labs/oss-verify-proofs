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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzRU Require Import UngModel UngErr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB WalkB KitB GzReadKitB GzSkipKitB PGzungetcB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import BSkipStmtB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzlookB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzungetcOkB () := KReplay.lz_vm "#%k}K47Corelib4Init5Logic2eq01I!s@+7Numbers7BinNums1Z00K!sD?2!sD=8positive01!sKG3I!tn;0C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDe!s_$en!swo;msg_no_roomC!uV78eq_ind_r!tDe3GzB?GzLibContractsB7ro_litA!t+i:PGzungetcB8GUNA_MSG!yl83and01!w}<2le!y$G2I!t&<0!uGe1B8RT_iface8SEGTOP_A!s|p3rtsI45stdpp9bitvector;definitions2bv!|m@N!uy49Datatypes6option!v$r3ART!swfA6Shadow3acc!z9fLib6ImageA5bsegsC4!yo&9micromega;ZifyClasses7rew_iff!yU3Peano2le00K!~Ag;Gz!|w+5gz_fn0P!t#{O!t#{6!#8+?1!#4b13Nat3add!~8<6of_nat!wgB9and_morph!sOB5mkrel!{j<3nat!#8l44Znat5Nat2Z6inj_le!t4B6eq_iff!#7F8iff_refl!sjCmkapp2!tZ+5!tY$8!z1$Na!vW<!tz-7inj_!sIA9is_nonnegK!v1;4list01I!t|5:ZM!u/,!t$$!y]$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#:2-!sF81!t@A=!t@0C!y7<4find!vgE3!#;$o;af_acc_lits!u},5Lists7ListDef6Forall!|%?prod00C!#4H;fst!sC=snd!#@NpACC_LITS!#4q73iff!wK+!u_%4List2In!sV,7!#7A&MorphismsDiff_impl_subrelation!sn7=!vL%_f!s,$K!vQA1!#KL8or!#Jh-!#4672!s`<1!#?Ih3Mem7mem_inv!sxm8bytes_at!#Jug5GzRel8gz_!s}$!yy=app!#HM=t!uVm;ro_!uY+!~&5!#;j-;!#Bv%_rev!x[<3nat!xz>!sE$!#Jx<3pow!tTB3inj!sI68ZifyInst7Inj_Z_Z!#@%D!w&?>pow_po!#=F&!#L874True!#R<=:pow!sf9!v-,:comparison!sp>7!sL%e!#6kD7!yi<6length!yPi5Image@!yR+b!#:6$!t'o:!t',K!#86A2!#@5E5!#=eH5!t:C1I4ELinuxProcessSemantics?!s<25State5Model00I!#3Df!#X4&gzst00C!tW:5Riscv7Prelude5bvmap!u'K3Run6config00C;!x<dGzB<!#Vs'OkB4Main5Paths6uA!#7Pl4Step8rw_cellsC!#Td?;bv_unsigned!#MT?3!#Yls7gunB_fr!|6jRzCPS:mat_stable!#?{o9fdfs_only!s}p4AST!#]ei5WalkB3pin!{EK>!|%$!sE+=machine_state!#Z%f3Lib6M!~X$2MS!xUjFrame3mkR!{>A7Z_to_bvC!#3qm6g_self!xpf!#\A'SHB!#V}<shiftr!}-uGUNA_SK!#?};!#_t&2!tIe6Common8PropExec7seg_r!#ge93not!wvsize!syh!#\\-7gz_used!#8a~hs7uA_from!#DM<opp!uRuPOS_MAX!wNo5x_pos!sxo3g_x!#3Vh2FP4frm!#=u~ths8uA_facts!x;=sub!#9Qo:USTACK_TOP!#3h<modulo!tFp6rt_sp!#l7p9!uA%WIN!s}p8RT_!t$$!#6agA6ImplMA6i!s,$I!#;5hNodes4nod!#=$hGzB<!~L-B4obsF!s~e4GzRU8UngModel5un_j!#93e4Spec5Monad1M!}W~ths4uA_Q!v~v5env!#w0f!#oV2ow!#H~/!#=W91!uHv8ERRNO_IV!uKt3gzf!u#hR?GzRead!#r}/er!#9wn6g_mode!syo7GZ_READ!uyzrd_ok!#7<prt_frames!#97svsh!tytcredit!s}p7rt_live!|uv9live_keep!#8DvTP_A!#it64incl!{;h9GzEnvLaws8env_laws!s~r;law_!#iXk!t%07law_stk!s}r=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xu!~Lg!x/5po!w&s?law!#5I$_loca!|8s>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|Tj!#^I,stk!#YD76!$B'$!#i-~!#i-$sp'!t3~!t3$B_stk!u@~!u@&!$6]4!$HF&x!#N<j!#iv1A_h!$I&o6x_hav!#Eno4g_f!trqg_path!syrwan!#aso8g_direc!#bprjunk!syo7g_again!szrlevel!szo:g_strategy!s}o5g_er!#OAh!$,e%msg_addrC!#{B:firstn!sE;5skipn!t_n7gz_hea!}9sseek!ttopad0_14!syn;GZ_OFF_STRM!txozs!vnt5s_!}9r6!|=$m!unn9gz_fields!s{n6gz_me!tuszsta!#K2i!s{%<ivs_disjoin!$9rn5gz_f!#q;t5gz!#ZKg!#5}/how!#6wrof!{Yrpas!#xPskip!sypx_next!#r#<mul!y#t6in_i!#@np7g_star!szsrese!v;>eqb!wSps_nou!yIqs_a!sysb_data!syo4g_i!#?Kn8ou!#cQj!#3%/out!#P&~!#P&$in!vzp=GZ_STATE_SIZE!t$e3GzB:GzSkipKitB8sk_gbin!#?gkRead?gz_skip_pending!t&e!#wy04un_k!$#-<eq_dec!#SB16Specif7sum!$Y?$!vit<skA!uh'!$un=ltb!|9kOps4gret!v~s7un!#d6$!u;;8ltb_sp!w'4!#xC+8BoolSpec!w/g!#|i,4mre!}{~aths<uA!sJ$_sam!$BVp:FRAME!$4@$!$Ky49SatDivModCZ_mod!$Pn%!$g}'!sW4!$g]:2!$L~C5Psatz06!sOK2!tLN1!$hc?3!sD@!$OTF8!sJF3!$STD2!sIE!#PMe3Lib4Exec3evt!#3xi!$~$,gunB_!~_h!t$2A!t$$wsk_none_!z>9!vM26!#fw75proj1!sA=2!u2i!$JO$:!$4\$_!w3w6GUNA_P!s~t=!w10!#3vf6D_defs;ASTA_unpack!$Cc~!$Cc$!#v6h!#9~4k_ok!$oZA2!$^W;4negb!#@hn7!#@h%!$`]<div_mo!$|u<3div!sC<=mod_pos_boun!$5h<!$b8-!$kB8!$cF$!$kDi9LiaTuning9zify_done!#7'E7!$_}H1!#oK75Fals!$>dg!#Qs1:!$L]%!ym$!#;DH4!#5R=3Pol!$:8j!%7&3SKR!t$t9!t$&I!#4x~call!t,i!$2H/?call_c!s6&_!$\Zh!$9S37rd!$5^m!%=M2;errno_cellA!#6-gBS:BSkipStmtB8skip_r!$:cf!$I{,;!#<E%!$&%k!$V~2pos!$:jp:rt_after_fC!$awX6ms!#grk!ue0at_file!#~~~!#~~$eca!vrp9rng_class!#:^@neg!#:^$!sM+5omega8PreOmega1Z;div_0_r_!#cB-!sL5mod!sL'!#KGM!#IsE5!~:i!#EK$=pin_!$jpm!t$,>pin_!$lry7call!$Gkr7rt_ceil!u{o;!sz&!$Gms8LIVE!$aTh!$m2,6ret_pc!#3>s5keeps!#;8x6rd!#9&h!$Rb4w!$418or!#_gi!uB48rd!#8H$!xDp;!xD%_ev!%VCf!$;6+7outsi!$T%f1B5D_kitA!${p&_agree_nw!t~jCells:!t%%size!#_k~!#_k$out_err!#?Zf!v<'8!v3%on!#4Ph!#Et0!$RC'!$Eim!$0D'f_relC!%'rM9cf!$Zu$!#74o?!#:,+_true!t&o8asta_pi!wcj!#K`6r_neg!$p+~hs8uB_k!t5$!u<h4KitB6gzw_wz!$G@;sy!$vW<6ltb_ge!vrt<!vr,!#?+f!#A+,!#B&'!yxn!u/->!u/,fa!#@:f!#]K08un_k_err!#[j<eqb_neq".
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

(** The no-room message (0x23e00, "out of room to push characters") is a literal the runtime keeps addressable:
    its ACC_LITS row. *)
Lemma uA_lit : ro_litA RT GUNA_MSG (zlen msg_no_room + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzungetcOkB ()) [] "#$UVp%1p%2p%3p%4p%5p'2g0000S10g000JS11g000hS12g001FS13Q!s%'g001kS14O1O1S15O1S16O1S17O1S18O2g002PS19Q!sj$2jS1:g003G!s6%4XO2Q12Q!sf$2S1;Q18O3g0060Q11Q18!sM%6NS1<p,2RTg007lS1=f0O3i201zpB0120g009FS1>g009aS1?Q!tx$:=S1@Q!s%Q!u?&AO1S1BO1S1C!s7%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1!s$'S1K!uH$!t%5!vP%!s223Q!t5%LO1S1M!sg%NO1S1OO1S1P!s~,!t-,QO2S1Rg00:bS1SQ1?Q1:Q1QQ18O2S1Tg00;=O2S1Ug00<SS1V!vX$O1g00=dS1Wg00>GS1XQ1DO1!s=$>eQ1WQ1X!tZ$O1O1pB1!xn$Yg00?G!sf$f1f0O3S1Zg00@XS1[g00AgS1\f1!tK&4!s\%i211mpB1121i222Σ!s2$2S1]!x|$C:Q1Sg00CaS1^p,5fk_ofg00D;S1_O1!s8-ETS1`!y-%aQ1SQ1^p,7skip_fk!sM'Q!sH'b!sH'!se+FmS1c!sw,!sP+d!sP$?g00HFS1ep,5cr!sF$_!sF%f!sF%Q1e!t='crO2S1g!s>-!sY'c!sY%hQ!wN,:!sw0!si/!s]2!s5,!tg&iQ1^g00HdS1jQ1jp,5lv!sn3lvO2S1k!sB,!tP&l!s8,!st&mO2S1nO2S1oO2S1pO2S1qO2S1!uC$sO2!u}+I;S1t!vE,_!y|%uQ!s;/`!s;%!tL$w!ud't!wV,O1Q!sC%x!sC-!sc'c!sc%y!sI&z!sI$!w,%!vs%!v^%i!va+!sd%!ut,O1S1{!t>-lv!uZ%|!sO0!t5&}O2S1~!s@0!u4%20O2S21O2S22O2S23O2S24O2S25O2S26O2S27O2S28g00I[S29Q1aQ1sQ1wQ27g00JDS2:g00JiS2;Q11Q1^Q1t!vc%KHS2<!vc0Q1uQ1!#4u$u!x\$!vi,Q1v!sA'vO2S2=O<Q29Q1bQ1rQ1xQ26Q2:Q!t21Q2<!w5,!wB4!ss%!s;0!tB6!t7+dQ1qQ1zQ25!t7:!x%-Q1y!t-'y!sz?fQ1pQ1fQ24g00KjS2>!s:$fQ10p-0Q1fO2Q19!s1%Q1fO3eO3!s_$gQ1oQ1gQ23Q2>!s5$g!sZ'g!sZ,gQ1g!sZ,hQ1nQ1hQ22!sZ$h!s%$!sZ%h!sZ,hQ1h!sZ,iQ1mQ1iQ21g00LPQ1iO1!uu8Q1lQ1~g00LnS2?Q2;!s%&11!s%%g00MTS2@!sW$!s%%:g00N4S2AQ1kQ1|Q!s]7Q!sX1Q2A!{K0Q1{!w-'{O2!{Q,!{^2!xZ4!{s%OB!{o0Q1}!sO'}!sC1`O1Q20!sC&20O2O<O6!s$/p,4HresO4S2BQ!{r$NWS2C!z-1?Q1e!z-4S2DQ2C!},4E!sU&!}6%F!sI0!~;%2G!sx'{O2S2H!sI%!#4%/2I!sI'!|@$J!sI0!sl&K!sI'uO2S2LQ!u',!vW%!u'2!#3L%2M!t`0!#3L$2N!sU'}O2S2O!t=0!sI&P!sI'yO2S2Qg00O<S2Rg00O\S2SO1g00PHS2TQ!s3'hS2UQ1!#<b$QFS2V!s3+dS2Wg00RHS2X!s;'S3S2Yg00SRS2ZQ2Zg00T2S2[g00TRS2\!zH%U=S2]!xW$KO2g00U`S2^Q!s9&QO2S2_O4g00VGS2`O7g00VgQ!t3&Q2[O2S2ag00WIf0f2Q10g00X;S2bg00X[S2c!|\$Q!s6$Y;f0f2O2Q2cO3dg00Yg!t4$ef1O3O4S2di234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1Rf0i267__arith!s<$6i275cstr6!s5$7i28!s5$5!s5$8i29!s5$4!s5$9i2:!s5$3!s5$:i2;!s5$2!s5$;i2<!s5$1!s5$<i2=!s5$0!s5$=i2>4cstr!s4$>i2?5Hres!sC%?Q1>Q1UQ1]Q!{m$Q!{h22DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ!z552MQ2NQ2OQ2PQ2QQ2R!x}$Q!y,&Q!y$&Q!x{&Q2W!wd,YQ!xg$Q2[Q!x]'ZF!}n$_!xP'8O2O3Q!x`,2!#FV9!#Eb7!#Ee-!sA/!#G'$2eO1S2fO1!s$IS2gO2O4Q2`O7Q2aQ2d!xt%!xh%!x_'?Q1TQ2gO2f!w-%!xS&!xJ%!xA%!x8%!x/%!w~%!wu%!wm%!wd'UeQ!#FX'Q1YQ1Zg00Zi!s8$p,2AFf2f1f0O5g00\BS2hg00\c!#70$O2S2iQ2iQ1[Q1\f2g00]C!sA%f0O3S2jg00]`!s8/kO4i2@1rpB012@g00^=S2lO3g00_SQ2hQ!sw/3Q2jQ2kO4!sT%S2mQ2lO3Q2ig00_lS2nQ2if0!s;$S2o!s_,5!s_1f!#HY'i2A1xpB112AS2p!~G$`C!tE34!sd1!tB'Q!t0/6!t0;!t'%!#Mn$B5lemma!sI$Bg00a4!sm$!u<%f0O2Q2pf0g00aVS2q!#;#&!#I{$S2rg00b6S2sQ19!s^$!sH+2!zF:!#M31!sA+AO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2z!zG7{!t9'!s|+!{8&|O1S2}!s2%~O4Q2rO3Q!wT$Q!u,%PS30!u&C!s~'!tJ83!sY%!tD$!t=$32!s>%3O4S34Q!t,E3!s+-!s/$!ui$35O1S36!t4'7!tE38Q12Q!v@$39O4S3:!t83!sH%13Q1LO1S3;O1O4S3<!t_I3!te61CO1S3=O1S3>O1S3?!tW%@O1S3AO!v64B!v6,13Q2eO1S3!sh$D!sH$4S3E!tZF@Q!uq3!sL$AO1S3FO4S3GQ!x/K!s213;O1S3HO1S3IO1S3JO1S3K!u1%L!t@6!u1$MO4S3N!vaH!sk72}O1S3OO4S3P!u,I!sq%KO1S3QO1S3R!th64!vl%S!teI!sh3!t]%T!vdK!tU%U!tU5!xJ%VO4S3W!tXIU!tX8X!v7L!sl%JO!wy$Y!ss1!v9&@Q!}D'ZO4S3[!u\LYO1S3\!to3!uT$]!uTI!sc4!~n$^!}\4!|5%H!x2%_!}TO!s%'3>!t91!tC-12Q1J!t%%`!t%L!u6%6!sw<G!sw%a!tzT35!sz7!s|&F!s|%b!s|I!s/4!#5`$c!t/9O!sm12xO1S3d!sB&4S3e!#3JK!#:Z,!t;%S3f!t>D16O1S3g!s@%S3hO4S3i!wUR!t4C!sO%5O1S3jO1S3k!t<'lO4S3m!|cO!tQ12uO1S3n!ss%oO1S3pO1S3q!t\6!uP%r!x0L3Q!sm8!uK/2tO1S3sO1S3t!sE$4S3u!y9Q3pO!u2$v!t77!t%%wO4S3x!wXK!sp6!w+%y!w+R3Q3o!sq3!sw'!vi$z!swT1NO1S3{O1S3|!s}7FO4S3}!}pN!sm812Q!wU$4S3~!|IL!ug%{O1S40!sz913Q!#C2%41O4S42!uuL3Q40O1S43!s}:3C!s5$4S44!t~K!sr63ZO4S45!|ZW3HO1S46O1S47O1S48O1S49!t|:!#NA$S4:O4S4;!u#L9!u#:<!veO!tg$=!sp5wO4S4>!tZL!sh512Q3k!wJ%?!v`O3Q!vP%@O1S4!#E=3Q39O4S4B!{8K!sh6!w,%C!#4dM!tZ%D!sp412Q3D!uY%E!t_L!sm9n!sm%F!|lO!tj%!yz$GO1S4H!t$3!#AK+jO!yw$IO4S4J!y5O!{,$K!s}42~O4S4L!y5L!sh5!tZ%M!y0R!u^$NO1S4O!tb:P!tbL!sh512Q3gO1S4QO4S4R!vFO!tb$S!sx433O4S4!#H;K!sh6!#5p$U!tZN!#7n%IO1S4VO1S4W!s{3!y-&I!z2%X!t&Q!#A~'!sw5E!sw%Y!xCO@Q!ts%ZO1S4[!s}8@Q17O!z~$\O4S4]!|yL!su5!sh%^!|tL3Q4Z!sk3!td&DO1S4_O4S4`!#3QK@Q!wS8!sm%!#H-L!s2$2yO1S4b!su7!z}$c!#57NbO1S4!xG4!|a&e!w7L!sh5!~E%f!y$Q1@Q!#Vk$O1S4!}G$h!s}212!#;{$4S4!#H#H!sh4!#;q$j!uQLg!sf1O1Q3MO4S4k!ybL@Q3@O!uI$lO!uD415!uD%m!uDI!sh7!#fU'4nO4S4o!w:K!#Zj4Q!sh%p!sh3!#_]$3=O1S4qO4S4!#Iq3!#^[%M!uC%s!sE4!#]9&3s!t8$4S4t!|KN1PO1S4u!t}418O4S4v!x:L!sh5!uE%w!sh'r!znO3Q1OO1S4x!s|3!#7d%!y7L3Q!sj8!#cN$RQ2iO1O3O3S4yO3S4zO3S4{O3S4|O3S4}O3S4~O3S50O3S51O3S52O3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3S5LO3S5MO3S5NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3S5[O3S5\O3S5]O3S5^O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eO3S5fO3S5gO3S5hO3S5iO3S5jO3S5kO3S5lO3O3Q!#i?'3!#gW1Q5l!sE0:!sE3k!sE0<!sE3j!sE0E!sE3i!sE0G!sE3h!sE0N!sE3g!sE0P!sE3f!sE0S!sE3e!sE0T!sE3d!sE0W!sE3c!sE0X!sE3b!sE0[!sE3a!sE0]!sE3`!sE0^!sE3_!sE0_!sE3^!sE0`!sE3]!sE0a!sE3\!sE0b!sE3[!sE0e!sE3Z!sE0i!sE3Y!sE0m!sE3X!sE0r!sE3W!sE0u!sE3V!sE0x!sE3U!sE0y!sE3T!sE0z!sE3S!sE0}!sE3R!sE0~!sE3Q!sE/42!sE3P!sE0!}94O!sE05!sE3N!sE0;!sE3M!sE0!}X4L!sE0>!sE3K!sE0?!sE3J!sE0B!sE3I!sE0C!sE3H!sE0!~|4G!sE0F!sE3F!sE0J!sE3E!sE0L!sE3D!sE0M!sE3C!sE0!#3b3B!sE0R!sE3A!sE0!#3b3@!sE0U!sE3?!sE0!#3b3>!sE0Y!sE3=!sE0!#3b3<!sE0!#3b3;!sE0!#3C3:!sE0!#3C39!sE0c!sE38!sE0!#3C37!sE0f!sE36!sE0i!sE35!sE0j!sE34!sE0k!sE3!#;L/4!#4H32!sE0o!sE31!sE0p!sE30!sE0!#5-24~!sE0s!sE3}!sE0t!sE3|!sE0v!sE3{!sE0w!sE3zO3g00c0!sG&2!tk4yO3Q1!#DC%O2O3!s$~!s$N!to,2lO3eO2i2C1HpB212C!s+%i2D3HA0pB012Di2E2m!s2%Ei2F3Σ!s3%FO4O4Q!$S?%Q1=Q18O3eQ1;f0O6i2G1E!ss$Go").
Qed.

(** The message and the rodata after its NUL up to the next 8-aligned address (one 0 byte: strlen reads words). *)
Lemma uA_msg_ro : ro_bytes bsegs GUNA_MSG (gz_bytes (msg_no_room ++ [0])).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_slack : ro_bytes bsegs (GUNA_MSG + zlen msg_no_room + 1) (gz_bytes [0]).
Proof. unfold GUNA_MSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma uA_msg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GUNA_MSG msg_no_room.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzungetcOkB ()) [] "#$>3p%1p%2p%3p'2g00=dS10g00>GS11g00:=S12Q!s%1g001kS13O1O1O1S14!s,%5O1S16O1S17O1g00>eQ10Q11Q!sG'8O1pB1000g00cJg00AgS19f0O2g009Fg00d\Q19f1g007lg00eog00gCg000JS1:g004XS1;g00bPS1<Q!s9$HFS1=g00O<S1>Q1:O1O3O3O1S1?O4S1@g00\BQ1:!sT%:bS1Ag00g`S1BQ1=f0O2Q1Bf0g000hS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg00h<!u$$Q!s_,!vF1FS1GQ1G!s:'!s2+G!v4&!s$=S1HQ1?!tg$C:Q!u'$CaS1Ip,5fk_ofg00D;S1JO1!s8-ETS1KO1O2S1LQ1AQ1Ip,7skip_fk!sM'Q!sH'M!sH'!se+FmS1N!sw,!sP+O!tN%9aS1PQ1=p,5cr!sF$J!sF%Q!sp$!sA%!t=%crO2S1R!s>-!sY'N!sY%S!sA%g002jS1TQ1T!s|0!sn/!sb2!s5,!tl&UQ1Ig00HdS1VQ1Vp,5lv!sn3lvO2S1W!sB,!tU&X!s8,!st&YO2S1ZO2S1[O2S1\O2S1]O2S1^O2S1_O2!u/+I;S1`!vJ,J!w|%aQ!s;/K!s;%bO2S1c!v+'`!w[,O1Q!sC%d!sC-!sc'N!sc%e!sI&f!sI$!w2%!vx%!vc%U!s^$T!s%$`!ut0O1S1g!t>-lv!uZ%h!sO0!t5&iO2S1j!s@0!u4&kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1!x]$sg00I[S1tQ1LQ1_Q1cQ1rg00JDS1ug00JiS1v!}A$IQ1`!vc%KHS1w!vc0Q1ag0000S1x!sR$a!xa$!vn,Q1bQ!sA&!v5$yO<Q1tQ1MQ1^Q1dQ1qQ1uQ!t71Q1w!w:,!wG4!ss%!s;0!tB7!t7'OQ1]Q1fQ1p!t7:!x--Q1e!t-'e!sz?QQ1\!s+$og00KjS1z!s4$QQ1xp-0Q1QO2g002PS1{!s6%Q1QO3eO3!sd$RQ1[!s+$nQ1z!s/$R!s_'RO2Q!sZ&RQ1R!sZ,SQ1Z!s+$m!sZ$S!s%$!sZ%S!sZ,SQ1S!sZ,UQ1Y!s+$lg00LPS1|Q1UO1!u}8Q1XQ1jg00LnS1}!sF$v!sL'!#73%MTS1~!sW$!s%%Tg00N4S20Q1WQ1hQ!s]7Q!sX1Q20!{X0Q1g!w6'gO2!{^,!{k2!xb4!|$%OB!{|0Q1i!sO'i!sC1!x,$k!sC'kO2O<O6!s$/p,4HresO4S21Q!|#$NWS22!z61PQ1=!z64S23Q22!}:324!sU'kO2S25!sI0!~H%26!sI'gO2S27!sI%!#46/28!sI'bO2S29!sI0!sl&:!sI'aO2S2;Q!u',!vW%!u'2!#3Y%2<!t`0!#3Y$2=!sU'iO2S2>!t=0!sI&?!sI'eO2S2@Q1>g00O\S2AO1g00PHS2BQ!s3'hS2CQ1:!s3$QFS2D!s3+dS2Eg00RHS2F!s;'S3S2Gg00SRS2HQ2Hg00T2S2Ig00TRS2J!zC%U=S2K!x5$=O2S2Lg00U`S2MQ!s<&HO2S2NO4g00VGS2OO7g00VgQ!t6&Q2IO2S2Pg00WIf0f2Q1xg00X;S2Qg00X[S2RO2S2SQ1{Q!s9$Y;f0f2O2Q2RO3dg00Yg!tM%f1O3O4S2Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!v`'HO2f0i247__arith!sD$4i255cstr6!s5$5i26!s5$5!s5$6i27!s5$4!s5$7i28!s5$3!s5$8i29!s5$2!s5$9i2:!s5$1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<i2=5Hres!sC%=g00iR!#:F&HQ1`g00j=S2UQ!s%|g00j\O1!s$_S2VO1S2WO2S2Xg00k;!#Co&3!sE%Y!s6$6O1S2ZO2S2[O2!u[-C!#Cw&!s%%!sZ&!tb&S2]O2S2^Q2[O2S2_Q1u!#58&PQ1:f0i2>1xpB012>!s9%!s%$|Q1Pf1f0O2O1i2?1y!sH$?!sN&2XQ2^Q1}!#6,,!s%+T!s|$!sw'!s19T!sS'x!|'%kX!s7%g00l;Q1T!tH&4O2i2@1m!s]$@i2A1n!s1$A!um$H!#5n&HO2Q2WQ2]g00l_!#7l0!#7f$!tT9v!#7E'f0O1O2!uS'VQ2]!sA&2]O2O<OBQ2[Q2[!s;'[O2O<Q21Q1sQ!#6k123Q24Q25Q26Q27Q28Q29Q2:Q!#5842<Q2=Q2>Q2?Q2@g00mDQ2YQ2ZO2Q1BQ1=Q2YO2S2!#;-$=!s?0[O2!#LQ$S2a!s/%!sK'!sY$bg00mlS2cg00nH!s|%f1O3pB0000i2B2Ha!uc$BQ2bQ2c!sc'!s}+pB112Bf1!#3k$nlg00oR!t-'O2Q2`eO1Q2aQ1>Q2AO1Q!#6;%Q!#66%Q!#61%Q2E!#4o+GQ2H!s%$IQ!#5k&ZF!vn$N!#5[%!w4$3Q2Mg0103!s8$!s>%YO2Q17O3O4Q2OO7Q2PQ2T!#4e$!#4Y$!#4P%2_f0!#4=&C6__sat8!s6$Ci2D!s6%7!s6$D!s<%!#4Z$!#4Q$!#4H$!#4?$!#46$!#4,$!#3|$!#3t$!#3k$O4!#3h010VQ18Q1?O2O1O2!vf$eg0116Q19Q1?Q1HQ!#7?+12S!s=$HQ1?O3!#7D$O4O8Q1@eg013jS2d!zT$E!~842!~>/eO1S2fO1S2g!~H'hQ1<!sa$C!sU-2Q2\O1S2i!sJ%j!s,%k!sQ-2Q!s<'l!s<-5O1S2m!s7&!t%0!#Po,!tT%nO1S2o!tT'p!sZ'm!sZ42Q2iO1S2qO1S2r!sU%s!t13!u=5!uX,t!t&3!u%+!se,!tE22Q2q!se'u!sJ'!uu/GQ!tY'v!s`312Q2fO!#7L'w!t17!v%+!u|$x!sR'y!sR'w!uD4!sJ+z!sJ'!uz+!s8+y!uV3!se,!w/+{!se4vQ!#WB'S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3!#6%p!#3{Bg014KS3I!#4$8!#4?=Q2Lg014oS3J!#4#&hO2S3K!#3}'!sc?3KQ!s^+1DO2S3L!s^&!#4_=1A!#7y&h!#8+$2h!sc$O2!#4w&!#4QXS3MQ!#3M'2kQ3H!wJ~!wJ6Q!wEY!v`,2kO2S3N!w@INQ3JQ!w5Qk!w5&k!w5jO!w5-lQ3G!w5~!w5xlO2S3P!w5IP!w5Ul!w5&l!w5jQ!w5-mQ3F!w5~!w5xmO2S3R!w5IR!w5Um!w5&m!w5jS!w5-hQ3EQ!#3e/pQ3D!wG~!wGxpO2S3T!wGIT!wGUp!wG&p!wGh!{S1CQ!wV0sQ3B!wD~!wDxsO2S3U!wDIU!wDUs!wD&s!{ejV!{e1A!{e1hQ3@!s81tQ3?!wY~!wYxtO2S3W!wYIW!wYUt!wY&t!{wv>!{w1lQ3=Q!#8p/hQ3<!wh1mQ3;!s\1uQ3:!wz~!wzxuO2S3X!wzIX!wzUu!wz&u!wzskQ39Q!#Ai/vQ38!wD~!wDxvO2S3Y!wDIY!wDUv!wD&v!#4siZ!w5-wQ37!w5~!w5xwO2S3[!w5I[!w5Uw!w5&w!w5j\!#3t06!#3t0yQ35!wG~!wGxyO2S3]!wGI]!wGUy!wG&y!wGj^!{V14Q!wY0zQ33!wG~!wGxzO2S3_!wGI_!wGUz!wG&z!wGj`!#E{02Q!#A~/zQ31Q!sJ0yQ30Q!w}0lQ2~!#=`0{Q2}!w}~!w}x{O2S3a!w}Ia!w}U{!w}&{!#=<rsQ2|!wz1!#b='Q3Zg015V!s?%O2!$#{0!s$QQ1FeO4i2E3HmipB012E!#rN$o").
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

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma uA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gzungetc's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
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
  ltac2:(KReplay.run1z (kr_t_PGzungetcOkB ()) [] "#NMlp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp'2p'3p'4p'5p'6g000JS10g00JiS11g00<SS12p,2RTO1g0167S13p-0pB1000Q13p,2Stg00=dS14g00>GS15g00:=S16Q!s%1g001kS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g00>eS1?Q14Q15Q19!s\%@O1!tJ%S1Ag016mp,3ptrp,2DSp,2ISO3S1Bg00PHS1CQ1@O1S1DQ1>!s%Sg018@Q!uB$1FS1E!u9$!u1&FO1Q1>O2S1G!tm';!s@%Hg018lS1Ig009aS1Jg002jS1KQ1KfLp,7skip_crO2p,5cr_ofg00FmS1LO1!s:0ETS1MO1O2g00CaS1Ng00HdS1OQ1O!so,lv!s[$lv_ofQ!sj+!s5&!se&19aS1PfNfMfLfIfHfGO6g01;FS1Qg00AgS1RfIQ1Kg01<ZS1SQ1=p,2spO2S1Tg01=DS1UQ!wb%VO2S1Wg01=bS1Xp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5fGO8O4g01?;fM!yY$@RfN!s/$AiS1Y!yq$fPg01C;S1ZfOfN!uj$2PS1[g01DKS1\g01ERS1]g01FbS1^fIg01H2S1_Q1=Q1WO2S1`p,2gpp,2tpfHfGfFQ!sD$p,4addrg01HXS1a!yD3p,2g0O4O1S1bO2S1c!s\%Q1KQ1bg000hS1d!{&-E!s%'!xx&eO1S1fO1S1gO1S1hO1O1O2S1iO2S1j!tQ'2chO2S1kfEfDfCfBfAf@f?!sD%g01IkS1lO2S1mf>!tN+g01K:Q1iQ1d!t?,O2Q1lO2O2S1nf!wl$6p,2s7p,2s8p,2s9p,3s10!s+$1f<f;f:f9OOf8!t;+KZO2S1of7g01M3S1pQ1>O1S1qfLg01MUS1rQ1RO1O7O2f6O5g01NoS1sQ1[Q10g01OHS1t!vf3fLO4g00HFS1uO3O1Q1Jg01P[S1v!sQ4MO4Q!s=5!wP&S1w!zs$R4!y<%0g`S1xg01SZS1yg01T7S1z!yV$UPS1{g01VbS1|!t44OO4!{f&X2S1}f<!sZ$Y@g00:bS1~Q1JQ!xI0!s%_E!s%:!sA>!s%+fO1S20O1S21O!s$vS22p,2loO2S23Q!un$!s6$g01ZgS24Q1T!u~$<O1S25O2S26O2S27!sQ%!{o$!sG%:O1S28!vp$[DS29O2S2:!sL$!y/&\\S2;Q1TQ28O2S2<Q1uO3S2=!sp&24g01]<S2>!~R$p,2ΣO2S2?g01^PS2@O!tw,A!tL+!tz'_gS2BO2S2CQ!to%DQ1x!}]%!x5020!uo,EO2g00k;S2F!sJ'!}m%2G!|d'!s%%FO1S2HO1S2IO1S2JO1S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2Q1~Q23Q2Rg01a=S2SQ1Rg01bQS2Tp,5nstepg01cdS2U!#;q&\cS2VQ1?Q1BO1S2WQ10O2S2Xg01e<S2Yg01fRS2Z!sV$O1!|754gopsp,5gfuelp,2chfSO8fUg01gaS2[f>O:f0!tf%!to$7Q2QQ!tj$Q!te,Q!t`&Q2XQ2YQ!t>QWO8fYQ2[fB!t9%!t0$1~Q2:Q2P!t9q[O8f]Q2[fF!t9%!t0$1~Q2=Q2O!t9q_O8faQ2[fJ!t9%!t0$1~Q2AQ2N!t9qcO8feQ2[fN!t9%!t0$1~Q2DQ2M!t9qgO8fiQ2[fR!t9%DQ2Mp,4Hres!|u$Np,5fk!#?]$D;S2\O1!s8'!#?'%S2]!sP'!#?^$fk!sH4^!sr1Q1L!sm6_!~6'u!#@y&Q2\!sA%`!sA-!#A\+S2a!sY5!#@w$S2b!#4R,K!sw0!#BG6Q!#BB0!tb+cQ1NQ1OQ1O!#Aq'!si/lvO2S2d!#BD1S2e!#BG1S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2m!xQ$]Q2l!xQqlO8fnQ2[fW!xQ%!t0$1~Q2^Q2k!t9qpO8frQ2[f[!t9%!t0$1~Q2_Q2j!t9qtO8fvQ2[f_!t9%!t0$1~Q2`Q2i!t9qxO8fzQ2[fc!t9%!t0$1~Q2aQ2h!t9q|O8f~Q2[fg!t9%!t0$1~Q2bQ2g!t9pp+01AO8p+01CQ2[fk!t?%!t6$1~Q2cQ2f!t?tE!t?%GQ2[fo!t?%cQ2ffoQ1Pp+01Op+01Np+01Mp+01Jp+01Ip+01HO6Q1~g01iDS2n!tD$!tB+Cl!#I>%p,3envp,7cl_livep,9cl_frames!#?=$!t+$,1cp+01K!t0$g01j]S2o!u857dblocksp,7i!s0%g01l4S2pQ1B!tg$O2S2qO6S2rQ1`p,2tp!#@2$@Q1~p,5!tG$!t<$,2sE!tA%,2m!s0$Jp,2spg01lVS2sO7!uS%n2S2tQ1R!uV1!vr,!u[&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!u=5!us,Q1bQ2qOB!tL%oGS2u!tD3Q2qO4Q!#CO+20cS2!#Hn4!v,$4g0226S2wO3!sx$23JS2x!uC:6rd_eofQ2q!t^$!uy&0?GS2y!ws-+01J!su$!tO$CQ2VQ10Q11O2S2zO1S2{g024fS2|!s[,O2Q!s5'!#Dv&}!sj,0Q!#E;&!sR'?!sC,Dg026=S2~!sH1~!st030!sW&!#F6$27QS31!sH12p+01PO2Q!s?'!sp%!#DB$1Ng010VS33!uE'0O2S34g028hS35!sX/S36O2Q1OQ33Q34Q!sC'!t6'7O2S3!|b$OO2O2g02:=S39!w5'!yH$Q37Q36Q!{JIQ!{E%,2g0O2O6S3:Q2rO6O2!s$7!~~tJ!~~%LQ2[ft!~~%!~K`P!~K'M!s}&!uzO!zU$2O6!~;JN!~;+M!~;$Q!~6&Q!~1~!~1/!#65$!~1$!u5'LO2S3;!~>$Q!~963;!~9-Q!~49LO4Q!~/&Q!~&D3;!zt%!um%!}},Q!ti$!|t+2{Q!}e-QO2Q!}V<Q!}V3Q!}Q-QO2Q!}B0Q!}-%S!}-1Q!}-,!|T2!sC%S3<!|q&!z;$R!sU$!|R7<Q3:!yYK3;O6!|E<!yX:O!yX+N!yX~!yX=!#<l$!yX0MO2S3=!yX==!yXEM!yXP=!tW$!yX4R!ti$!yX:R!yX?R!yX?R!yX:T!yX1R!yX?RO2S3>!yX/S!yX<>!yXO=!yX;!#6usN!#6u$PQ2[fxO:f0!z]8Q!z]+P!z]~!z]=!xr$Q!z]0PO2S3?!z]=?!z]EP!z]P?!x`%!z]3U!ti$!z]:U!z]?U!z]?U!z]:W!z]1U!z]?UO2S3@!z]/V!z]<@!z]O?!z]<!y%~!y%2!x0$R!y%0QO2S3A!y%=A!y%EQ!y%PA!tW$!y%4V!y@%!y%9V!y%?V!y%?V!y%:X!y%1V!y%?VO2S3B!y%/W!y%<B!y%OA!y%9!#4^sR!#4^$TQ2[f|!#DU$!z-~!z--!~F$T!z-0SO2!z'<!sK+TO2S3C!z8ET!z8PC!x;%!z83Y!tx$!z8:Y!z8?Y!z8?Y!z8:[!z81Y!z8?YO2S3D!z8/Z!z8<D!z8OC!z8:!w^BUO2S3E!w^EU!w^PEp!|a$!w^3Z!wu%!w^9Z!w^?Z!w^?Z!w^:\!w^1Z!w^?ZO2S3F!w^/[!w^<F!w^OE!w^7!~ntV!~n%XQ2[p+01A!~q%!xf>WO2!xcEX!xcO!t%+XO2S3G!vs%!xp3]p!{j$!xp9]!xp?]!xp?]!xp:_!xp1]!xp?]O2S3H!xp/^!xp<H!xpOG!xp8!wABY!wAXYO2S3Ip!z|$!wA3^!wX%!wA9^!wA?^!wA?^!wA:`!wA1^!wA?^O2S3J!wA/_!wA<J!wAOI!wA5!}1tZ!}1%\!}1&E!}1$!xI?[!xIX\O2S3K!vL%!xI3ap!z~$!xI9a!xI?a!xI?a!xI:c!xI1a!xI?aO2S3L!xI/b!xI<L!xIOK!xI6!voP!~N$Mp!z'$!vo3b!w-%!vo9b!vo?b!vo?b!vo:d!vo1b!vo?bO2S3N!vo/c!vo<N!voOM!vo3!|8t^!|8%`!|8&I!#:C$!wwL_O!vK$a!wt4e!s=%!wt9e!wt?e!wt?e!wt:g!wt1e!wt?eO2S3O!wt/f!wt<O!wtN!v3+`O2!w~4!v<1fp!yL$!v<9f!v<?f!v<?f!v<:h!v<1f!v<?fO2S3P!v</g!v<<P!v<Wa!v<3!{:tb!{:%d!{:&M!{:%!wD,!sK$d!wD:i!wD?i!wD?i!wD:k!wD1i!wD?iO2S3Q!wD/j!wD<Q!wDWd!wD4!u{7j!u{?j!u{?j!u{:l!u{1j!u{?jO2S3R!u{/k!u{<R!u{We!u{1!z?tf!z?%h!z?&Q!#?e&!w'1l!w'?m!w'?m!w':o!w'1m!w'?mO2S3S!w'/n!w'<S!w'Wh!w'2!u\7n!u\?n!u\920!u\1n!u\?nO2S3T!u\/o!u\<T!u\Wi!u\/!y_tj!y_%l!y_&U!#FF-!vd+!v/$!vd;21!vd:3!vd021!vd>21O2S3U!vd-22!vd<U!vdWl!vd0!u=72!u=:4!u=12!u=?2O2S3V!u=/3!u=<V!u=Wm!u=,!xytn!xy$20!xy&Y!xy+!vE04!vE:7!vE15!vE?5O2S3W!vE/6!vE<W!vEV20!vE-!tv28!tv16!tv?6O2S3X!tv/7!tv<X!tvW1!tv'!x;s22!x;%4!x;&]!x;%!u~-:!u~18!u~?9O2S3Y!u~/:!u~<Y!u~W4!u~+!tP::O2S3Z!tP/;!tP<Z!tPW5!tP%!wNt6!wN%8!wN&a!wN%!uX6<!wG%!uU'=!uU<!sY,=O2!uaW8!ua%f]!$3'`2>!$3'%2;!wh$!tVT9!$3':!tJ%!t&%<!t/$!t&T:!$7'$[!t,17!#8G&>!s;$!$`M&2;ZO2O3S3\!$<:$\BS3]Q2V!tA%!$9\%^Q3^g00_lS3_Q34g00aVS3`Q10Q10!vU&g00]CS3a!s_+f0O3O1g00]`S3b!s=14S3c!x</@O2O3i202pnpB0120Q3[O3!$>O$=2S3dQ34!wX/1cO1!sf/?O2S3e!#7?$3dQ2z!w{1!sU$!#DJ+2?O2O3!zH-e!z<&3!t56O2S3f!sA$^Q3[O2!s$/!|@t;!|@%=!|@&f!$&v$!y&/>!sF&!y&R<!z-5!y#$!xe$Q3]!uT$^Q!xM$Q!wb1CO2S3gO3!w_&!tHS=!zL%h!wc+!x8ABO2S3i!x8LB!x82i!x8&!wx+h!wx2!ujIDO2!ug\>!ug%j!ug@g!uXLC!uX2g!uX3j!zP~02?!zP%A!zP&jO:f0!v`GGO2S3k!vc\A!vc%l!yLJFO2S3m!vrLF!vr2m!vr3l!yJ4!ub?H!yD^B!u_%n!u_@k!uPLG!uP2k!uP3n!yB~C!yB%E!yB&n!yB%!vX?JO2S3o!v[\DO2O6!vX@o!vXLJ!vX2o!vX2!tjSE!tj$!y[1!{,CKO2S3p!u%LK!u%2p!u%bF!u%/!y4tG!y4%I!y4%22!y4%!v1CM!uZ%!v-HN!v-25!s@0!v:aI!v:0!t^IO!t^<O!t^dJ!t^,!wptK!wp%M!wp&6!wp'!ufCQ!uf<R!ufdM!uf,p,5Hlawsg02=K!$7i3!#I>3!$El&6clientO8!#E,$>c!sa83envO5S3q!sL%@>!sL@r!sL%AU!tR@O5S3s!sP%C2!ss:4S3t!sI%DJ!uJKO7S3u!s[%Eg!s[CO6S3v!sS%G?!uK@w!sL%HV!sL<!tO+6S3x!sT%J5!sQ&!sK$!sE&3S3y!sE%KS!sE9z!sE%M2!sE9{!sE%NP!sE9|!sE%Oo!vMB!xi'6S3}g02QM!uPD!sZ,7S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;!}TtP!}T%R!}T&;!}T%qQ4;Q1~Q3rQ4:!tBtT!tB%V!tB&?!tB%!t9$1~Q3sQ49!tBtX!tB%Z!tB&C!tB%!t9$1~Q3tQ48!tBt\!tB%^!tB&G!tB%!t9$1~Q3uQ47!tBt`!tB%b!tB&K!tB%!t9$1~Q3vQ4!#Z8td!tB%f!tB&O!tB%!t9$1~Q3wQ45!tBth!tB%j!tB&S!tB%!t9$1~Q3xQ44!tBtl!tB%n!tB&!$zk$!t9%1~Q3yQ43!tBs30!tB$32!tB&!$zt$!t9%1~Q3zQ4!#=Hs34!tB%6!tB&!$z}$!t9%1~Q3{Q41!tBt8!tB%:!tB&!${-$!t9%1~Q3|Q40!tBt<!tB%>!tB&!${7$!t9%1~Q3}Q3~!tBt@!tB%B!tB&!${:$!t9$f]p!#Z4$3Ep+03D!#@cR3CO2S4<!#Z71fvO8g02RmS4=Q1R!t$$!s?$Q1SQ1=Q1`O2S4>O4g02T=S4?Q10Q4>!s+$!sW'F!sp%0O4i211zpB0121f0Q1Wg02TYS4@O6!sT,E!t,&WO4fc!uI'G!sn$!uITEO2S4A!uI3xO8g00cJS4B!tp'O2g02V>S4C!t<+Ep+02mO3!th,GQ1WQ1TO4g0060S4DQ10Q2!uh$1JQ24f0Q!%==,!u]%S4!sn$R!#wj,3LO2S4Fp+01LO6!#ly%4F!sb/g02W!un$Jp+03Ip+03Hp!$6$&]O5g02YHS4G!#cz$Q!s/~!s/ADQ1D!s/?1~Q1Q!v\&[Q1bg02YbS4Hg02[;S4IQ!%Ep4p+03ZO4S4JO1S4KfAQ1{Q!s3%LQ2wg02\NS4M!s]<N!#kh'!#f{'CQ10O1g02]_S4O!s`:O3O1S4PQ!%I34!t%+Qg02_2S4R!sH<Sf@f?g02`ES4T!sL<Ug02aZS4V!sH:f8g02bmS4W!sG;>f7f6g02dAS4X!t6<Yg02eUS4Z!sH<[f5f=g02flS4\!sL<]g02h>S4^!#4S5addr!sO%5S4_g02iRS4`Q1@g00j=S4aQ!s%'g00j\S4bO1O1S4cO1S4dO1S4ef3O3S4fQ!s]$Q4eg02j1S4g!s4$a!s%:eO1S4hO1S4iO1S4jO1S4k!%FZ'4lf3O!s}$mf2OJ!$S0%!zH2jOS4nQ!yy$4L!$Ib83ZO4Q4NQ4PQ4QQ!xM%Q4Uf8!wH%Q4YQ!vb+kbS4o!sj<]Q!v<$m5S4p!sK8f3O5f2OH!tz5!%Sr$2nHO2S4qg02o_S4rf<g0312S4s!so,g032DS4!{$;O3f:f;f4f9f1f0O8!t9$g033WS4u!xJ?f@f?fAf>f=f<f;f8f7f6f5f4OA!sg%4lS4vQ1R!sj;!#7J5!uR$!t',<O<!sq%6>S4w!sq8!$d+O!vX$4q!t/%:f9O?!t,%7SS4xg038kS4y!t}RZO7S4zO!#?7$]Q34Q3!wr%xQ1uQ3a!#5n$f0O3O2Q1xQ3b!s8,Q2FQ!%Mm$2!z^${O2S4|O2O2i222ivpB0122S4}Q4z!#\P$!$1p$1b!#4}&!%Z;5!xD&1!sW$g03:<S4~!z@;!#}e$!|R0l!|>+50Q33Q1@f3O2O2S51!tP+f8g03;SS52!yk<!sR,7g03<eS53!sRF6g03>7S54!sR>!sO$=g03?JS55!#4N:56O3O2!s$=i232p!#<}$3O2i242p1!s4$4O2i254pad!s6%5O2i264pad0!s6$6O2i272ao!s4$7O2i283rst!s5$8O2i294pa!s6&9O2i2:3eof!s5$:O2i2;3how!s5$;O2i2<2t!sq%<O2i2=2ti!s4$=O2i2>2n!sB%>O2i2?2n!sB%?O2i2@4skip!s6$@O2i2A5star!tE%AO2i2B4out!sG%BO2i2C3in!s5%CO2i2D3nx!sT%DO2!#>b~!#>b7!#>t`\Q1bQ4HQ!#>j;[O4S57O1S58!#>j$!s3%9Q2wQ!#>e8!sX$:!#>e:Q!#>`8[!#>`%5;!#>`9!s|$<Q!#>[8!sC$=!#94$T!sG<>Q!#>Q8[O4f8Q!#>L8[!#>L&Q!#>G8!t#$?Q!#>B8!sC$@f5f=Q!#>=8!sG$AQ!#>8?[O5S5BQ4fQ!#<[7!x/%nQ!we$59!#<V9[O4Q5:Q5;Q5<Q!vH&5>!#<V'5?Q!tv'o!se<AQ5BQ!#<L8[!#<L9\Q4qQ4rf<Q!#<5-Q4!xP;!#<07Q!#<'?[!#<'?Q!#;~V\!s~,!#;~$Q!#;yi\!#;y%[!#;y'Q4xQ!#;oS[O7S5C!#;o-4}Q5C!#:vN[!#:v'Q!#:q8[!wA%!#:H/Q!#:C8[!#:C1Q!#:>8!sM26Q!#:98[!#:9-Q!#:48!|E$D!#:4@pB!#:-$!s-$4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!#WNs!%FF$3L!#WN$35O:f!#9k~!#9kp^!#9kB]O4S5EO1S5F!#9k%!s3$G!#9k<!sX$H!#9kQ]!#9k&I!#9k9!s|$J!#9k9!sC$K!#9k=!sG$L!#9k9]!#9k=]!#9kA!t#$M!#9k9!sC$N!#9k=!sG$O!#9k@]O5S5P!#9k;^!#9k&FfAQ5G!#9k9]O4Q5HQ5IQ5JQ!vH&5L!#9k+MQ!tv'o!se<OQ5P!#9k9]!#9k9^!#9kN]!#9kW]!#9kt^!s~,!#9kp^!#9k%]!#9k`]O7S5Q!#9k2Q!#9kN]!#9kB]!#9kL]!#9kH]!#9kH]!#9kE!#33$!#9h~!#9hi!#8I~!#8I7!#8RW_!#8RB^O4S5RO1S5SfBQ1{Q!s3%T!#8R<!sX$U!#8RQ^!#8R&V!#8R9!s|$W!#8R9!sC$X!#8R=!sG$Y!#8R9^!#8R=^!#8RA!t#$Z!#8R9!sC$[!#8R=!sG$\!#8R@^O5S5]!#8R;_!#8R&SfBQ5T!#8R9^O4Q5UQ5VQ5WQ!vH&5Y!#8R+ZQ!tv'o!se<\Q5]!#8R9^!#8R9_!#8RN^!#8RW^f@f?fB!#8Rn_!s~,!#8Rp_!#8R%^!#8R`^O7S5^!#8R2^!#8RN^!#8RB^!#8RL^!#8RH^!#8RH^!#8RE^!#8R~!#8Rl!#K4s!%Z]$3P!#K4%9!#K4~!#K4>!#9WNa!#9WB`O4S5_O1S5`fDQ1{Q!s3%a!#9W<!sX$b!#9WQ`!#9W&c!#9W9!s|$d!#9W9!sC$e!#9W=!sG$f!#9W9`!#9W=`!#9WA!t#$g!#9W9!sC$h!#9W=!sG$i!#9W@`O5S5j!#9W;a!#9W&`fDQ5a!#9W9`O4Q5bQ5cQ5dQ!vH&5f!#9W+gQ!tv'o!se<iQ5j!#9W9`!#9W9a!#9WN`!#9WW`f@f?fD!#9Wna!s~,!#9Wpa!#9W%`!#9W``O7S5k!#9W2k!#9WN`!#9WB`!#9WL`!#9WH`!#9WH`!#9WE`!#9W~!#9Wf!#8A~!#8Acb!#8ABaO4S5lO1S5mfEQ1{Q!s3%n!#8A<!sX$o!#8AQa!#8A&p!#8A9!s|$q!#8A9!sC$rfA!#8A;!sG$s!#8A9a!#8A=a!#8AA!t#$t!#8A9!sC$u!#8A=!sG$v!#8A@aO5S5w!#8A;b!#8A&mfEQ5n!#8A9aO4Q5oQ5pQ5qQ!vH&5s!#8A+tQ!tv'o!se<vQ5w!#8A9a!#8A9b!#8ANa!#8AWafAf?fE!#8Anb!s~,!#8Apb!#8A%a!#8A`aO7S5x!#8A2x!#8ANa!#8ABa!#8ALa!#8AHa!#8AHa!#8AEa!#8A~!#8Ad!#Jjs!%pi$3T!#Jj%=!#Jj~!#Jj5!#9FNd!#9FBcO4S5yO1S5zfGQ1{Q!s3%{!#9F<!sX$|!#9FQc!#9F&}!#9F9!s|$~!#9F9cO4S60fC!#9F;!sG$1!#9F9c!#9F=c!#9FA!t#$2!#9F9!sC$3!#9F=!sG$4!#9F@cO5S65!#9F;d!#9F&zfGQ5{!#9F9cO4Q5|Q5}Q5~Q!vH&61!#9F'62Q!tv'o!se;64Q65!#9F9c!#9F9d!#9FNc!#9FWcfCf?fG!#9Fnd!s~,!#9Fpd!#9F%c!#9F`cO7S66!#9F166!#9FNc!#9FBc!#9FLc!#9FHc!#9FHc!#9FEc!#9F~!#9F^!#80~!#80Ze!#80BdO4S67O1S68fHQ1{Q!s3%!$:]=!sX$!$:]Rd!#80%6!$:]:!s|$!$:]:!sC$=fDf@!#809!sG$!$:]:d!#80=d!#80A!t#$!$:]:!sC$!$:]>!sG$!$:]AdO5S6!$:]<!x/%nQ!we$6!$:]:dO4Q6:Q6;Q6<Q!vH&6!$:]+6?Q6!$:]>!se$AQ6!$:]:d!#809e!#80Nd!#80WdfDf@fH!#80ne!s~,!#80pe!#80%d!#80`dO7S6!$:]26!$:]Od!#80Bd!#80Ld!#80Hd!#80Hd!#80Ed!#80~!#80\!#JHs!&0C$3!&0C%3A!#JH~!#JH+!#95Ng!#95BfO4S6DO1S6EfJQ1{Q!s3%F!#95<!sX$G!#95Qf!#95&H!#959!s|$I!#959!sC$JfFfB!#959!sG$K!#959f!#95=f!#95A!t#$L!#959!sC$M!#95=!sG$N!#95@fO5S6O!#95;g!#95&EfJQ6F!#959fO4Q6GQ6HQ6IQ!vH&6K!#95+LQ!tv'o!se<NQ6O!#959f!#959g!#95Nf!#95WffFfBfJ!#95ng!s~,!#95pg!#95%f!#95`fO7S6P!#952P!#95Nf!#95Bf!#95Lf!#95Hf!#95Hf!#95Ef!#95~!#95V!#7w~!#7wQh!#7wBgO4S6QO1S6RfKQ1{Q!s3%S!#7w<!sX$T!#7wQg!#7w&U!#7w9!s|$V!#7w9!sC$WfGfC!#7w9!sG$X!#7w9g!#7w=gO4f?!#7w=!t#$Y!#7w9!sC$Z!#7w=!sG$[!#7w@gO5S6\!#7w;h!#7w&RfKQ6S!#7w9gO4Q6TQ6UQ6VQ!vH&6Xf8!uR&6YQ!tv'o!se<[Q6\!#7w9g!#7w9h!#7wNg!#7wWgfGfCfKf?!#7wlh!s~,!#7wph!#7w%g!#7w`gO7S6]!#7w2]!#7wNg!#7wBg!#7wLg!#7wHg!#7wHg!#7wEg!#7w~!#7wT!#I~s!&I8$3!&I8%3E!#I~~!#8|Oj!#8|BiO4S6^O1S6_fMQ1{Q!s3%`!#8|<!sX$a!#8|Qi!#8|&b!#8|9!s|$c!#8|9!sC$dfIfE!#8|9!sG$e!#8|9i!#8|=iO4fA!#8|=!t#$f!#8|9!sC$g!#8|=!sG$h!#8|@iO5S6i!#8|;j!#8|&_fMQ6`!#8|9iO4Q6aQ6bQ6cQ!vH&6ef8!uR&6fQ!tv'o!se<hQ6i!#8|9i!#8|9j!#8|Ni!#8|WifIfEfMfA!#8|lj!s~,!#8|pj!#8|%i!#8|`iO7S6j!#8|2j!#8|Ni!#8|Bi!#8|Li!#8|Hi!#8|Hi!#8|Ei!#8|~!#8|N!#7f~!#7fHk!#7fBjO4S6kO1S6lfNQ1{Q!s3%m!#7f<!sX$n!#7fQj!#7f&o!#7f9!s|$p!#7f9!sC$qfJfF!#7f9!sG$r!#7f9j!#7f=jO4fB!#7f=!t#$s!#7f9!sC$tf5f>!#7f9!sG$u!#7f@jO5S6v!#7f;k!#7f&lfNQ6m!#7f9jO4Q6nQ6oQ6pQ!vH&6rf8!uR&6sQ!tv'o!se<uQ6v!#7f9j!#7f9k!#7fNj!#7fWjfJfFfNfBf>!#7fjk!s~,!#7fpk!#7f%j!#7f`jO7S6w!#7f2w!#7fNj!#7fBj!#7fLj!#7fHj!#7fHj!#7f,>!#7f9j!#7f~!#7fL!#I\s!&b\$3!&b\%3I!#I\v!#8kNm!#8kBlO4S6xO1S6yfPQ1{Q!s3%z!#8k<!sX${!#8kQl!#8k&|!#8k9!s|$}!#8k9!sC$~fLfH!#8k9lO4S70!#8k9l!#8k=lO4fD!#8k=!t#$1!#8k9!sC$2f5f@!#8k9!sG$3!#8k@lO5S74!#8k;m!#8k&yfPQ6z!#8k9lO4Q6{Q6|Q6}Q!vH&70f8!uR&71Q!tv'o!se;73Q74!#8k9l!#8k9m!#8kNl!#8kWlfLfHfP!#}_$!#8khm!s~,!#8kpm!#8k%l!#8k`lO7S75!#8k175!#8kNl!#8kBl!#8kLl!#8kHl!#8kHl!#8k,@!#8k9l!#8k~!#8kF!#7U~!#7U?n!#7UBmO4S76O1S77fQQ1{Q!s3%8!#7U<!sX$9!#7UQm!#7U%7:!#7U9!s|$;!#7U9!sC$<fMfI!#7U9!sG$=!#7U9m!#7U=mO4fE!#7U=!t#$>!#7U9!sC$?f5fA!#7U9!sG$@!#7U@mO5S7A!#7U;!x/%nQ!we$78!#7U9mO4Q79Q7:Q7;Q!vH&7=f8!uR&7>Q!tv'o!se<@Q7A!#7U9m!#7U9n!#7U%=!#7UFm!#7UWmfMfIfQfEfAf=!#7Uhn!s~,=!#7Uon!#7U%m!#7U`mO7S7B!#7U2B!#7UNm!#7UBm!#7ULm!#7UHm!#7UHm!#7U,A!#7U9m!#7U~!#7UD!#I:s!&|\$3!&|\%3M!#I:m!#8ZM40!#8ZBoO4S7CO1S7DfSQ1{Q!s3%E!#8Z<!sX$F!#8ZQo!#8Z&G!#8Z9!s|$H!#8Z9!sC$IfOfK!#8Z9!sG$J!#8Z9o!#8Z=oO4fG!#8Z=!t#$K!#8Z9!sC$Lf5fC!#8Z9!sG$M!#8Z@oO5S7N!#8Z:!x/&nQ!we$7E!#8Z9oO4Q7FQ7GQ7HQ!vH&7Jf8!uR&7KQ!tv'o!se<MQ7N!#8Z9o!#8Z840!#8Z%?!#8ZFo!#8ZWofOfKfSfGfCf?!#8Zg40!s~,?!#8Zn!v,$!t&%!#8Z_oO7S7O!#8Z2O!#8ZNo!#8ZBo!#8ZLo!#8ZHo!#8ZHo!#8Z,C!#8Z9o!#8Z~!#8Z>!#7D~!#7D61!#7DA40O4S7PO1S7QfTQ1{Q!s3%R!#7D;!sX%S!#7DP40!#7D&T!#7D8!s|%U!#7D8!sC%VfPfL!#7D8!sG%W!#7D840!#7D<!sB$H!#7D<!t#%X!#7D8!sC%Yf5fD!#7D8!sG%Z!#7D?40O5S7[!#7D;1!#7D&QfTQ7R!#7D840O4Q7SQ7TQ7UQ!vH&7Wf8!uR&7XQ!tv'o!se<ZQ7[!#7D840!#7D91!#7D%@!#7DE!xq%f:f<!#7DN40fPfLfTfH!#YQ%!#7De1!s~,@!#7Do1!#7D$40!#7D_40O7S7\!#7D2\!#7DM!w2$!#7D>!x`$!#7DH!w~%!#7DC!sM3!#7D9!sM'!sJ$D!#7D8!sJ%!#7D~!#7D8!#Hps!'?5$3!'?5%3Q!#Hpd!#8IN3!#8IB2O4S7]O1S7^fVQ1{Q!s3%_!#8I<!sX$`!#8IQ2!#8I&a!#8I9!s|$b!#8I9!sC$cfRfN!#8I9!sG$d!#8I92!#8I=2O4fJ!#8I=!t#$e!#8I9!sC$ff5fF!#8I9!sG$g!#8I@2O5S7h!#8I;3!#8I&^fVQ7_!#8I92O4Q7`Q7aQ7bQ!vH&7df8!uR&7eQ!tv'o!se<gQ7h!#8I92!#8I93!#8I%B!#8IF2!#8I%>!#8IO2fRfNfVfJfFfBf>!#8If3!s~,B!#8Io3!#8I%2!#8I`2O7S7i!#8I2i!#8IN2!#8IB2!#8IL2!#8IH2!#8IH2!#8I,F!#8I92!#8I~!#8I6!#73~!#73,4!#73B3O4S7jO1S7kfWQ1{Q!s3%l!#73<!sX$m!#73Q3!#73&n!#739!s|$o!#739!sC$pfSfO!#739!sG$q!#7393!#73=3O4fK!#73=!t#$r!#739!sC$sf5fG!#739!sG$t!#73@3O5S7u!#73;4!#73&kfWQ7l!#7393O4Q7mQ7nQ7oQ!vH&7qf8!uR&7rQ!tv'o!se<tQ7u!#7393!#7394!#73%C!#73F!xq$f;f?!#73O3fSfOfWfK!#Xv%!#73e4!s~,C!#73o4!#73%3f;!#73^3O7S7v!#732v!#73N3!#73B3!#73L3!#73H3!#73H3!#73,G!#739!|E$w!#76~!#762!#HQs!'Z#$3!'Z#%3U!#HQ[!#8;N6!#8;B5O4S7xO1S7yfYQ1{Q!s3%!$4<<!sX%!$4<Q45!#8;&!$4<9!s|%!$4<9!sC%~fUfQ!#8;95O4S8!$4<945!#8;=5O4fM!#8;=!t#$!$4<9!sC%2f5fI!#8;9!sG$!$4<@45O5S8!$4<;!x/&nQ!we$7!$4<945O4Q7{Q7|Q7}Q!vH&80f8!uR&81Q!tv'o!se;83Q8!$4<945!#8;96!#8;%E!#8;F!xq$f=fA!#8;O5fUfQfYfMfIfEfA!#8;f6!s~,E!#8;o6!#8;%5f=!#8;^5O7S8!$4<28!$4<N!w2$!#8;?5!#8;L5!#8;H5!#8;H5!#8;,I!#8;95!#HH~!#HH-!#6z~047!#6zB6O4S86O1S87fZQ1{Q!s3%!$3a<!sX%!$3aQ46!#6z%8!$3a9!s|%!$3a9!sC%<fVfR!#6z9!sG$!$3a946!#6z=6O4fN!#6z=!t#$!$3a9!sC%?f5fJ!#6z9!sG$!$3a@46O5S8!$3a;!x/&nQ!we$8!$3a946O4Q89Q8:Q8;Q!vH&8=f8!uR&8>Q!tv'o!se<@Q8!$3a946!#6z97!#6z%F!#6zF!xq$f>fBf4f:!#6zK6fVfRfZfN!#XF%!#6ze7!s~,F!#6zo7!#6z%6f>f:!#6z\6O7S8!$3a28!$3aN!w2$!#6z?6!#6zL6!#6zH6!#6zH6!#6z,J!#6z96!#6z~!#6z+!#H+s!'u2$4!'u2%3Y!#H+R!#8#N9!#8#B8O4S8CO1S8Df\Q1{Q!s3%!$3-<!sX%!$3-Q48!#8#&!$3-9!s|%!$3-9!sC%IfXfT!#8#9!sG$!$3-948!#8#=8O4fP!#8#=!t#$!$3-9!sC%Lf5fL!#8#9!sG$!$3-@48O5S8!$3-<9!#8#&Df\Q8!$3-948O4Q8FQ8GQ8HQ!vH&8Jf8!uR&8KQ!tv'o!se<MQ8!$3-948!#8#99!#8#%H!#8#F!xq$f@fDf4f<!#8#K8fXfTf\fPfLfHfD!#8#f9!s~,H!#8#o9!#8#%8f@f<!#8#\8O7S8!$3-28!$3-N!w2$!#8#?8!#8#L8!#8#H8!#8#H8!#8#,L!#8#98!#8#~2:!#GsM!#6iN:!#6iB9O4S8PO1S8Qf]Q1{Q!s3%!$2S=!sX$S!#6iQ9!#6i&!$2S:!s|$!$2S:!sC$VfYfU!#6i9!sG$!$2S:9O4f9!#6i99O4fQ!#6i=!t#$!$2S:!sC$Yf5fM!#6i9!sG$!$2SA9O5S8!$2S<:!#6i&Qf]Q8!$2S:9O4Q8SQ8TQ8UQ!vH&8Wf9!uR&8XQ!tv'o!se<ZQ8!$2S:9!#6i9:!#6i%I!#6iF!xq$fAfEf4f=!#6iK9fYfUf]fQ!#Wh%9!#6id:!s~,I!#6io:!#6i%9fAf=!#6i\9O7S8!$2S28!$2SO9!#6iB9!#6i49!#6i99!#6iH9!#6iH9!#6i,M!#6i99!#6i~2!'^7s4!+8Y$4!+8Y%3]!#GbI!#7nN<!#7nB;O4S8]O1S8^f_Q1{Q!s3%!$1x=!sX$!$1xR;!#7n&!$1x:!s|$!$1x:!sC$cf[fW!#7n9!sG$!$1x:;O4f;!#7n9;O4fS!#7n=!t#$!$1x:!sC$ff5fO!#7n9!sG$!$1xA;O5S8!$1x<<!#7n&^f_Q8!$1x:;O4Q8`Q8aQ8bQ!vH&8df;!uR&8eQ!tv'o!se<gQ8!$1x:;!#7n9<!#7n%K!#7nF!xq$fCfGf4f?!#7nK;f[fWf_fSfOfKfGf;!#7nd<!s~,K!#7no<!#7n%;fCf?!#7n\;O7S8!$1x28!$1xO;!#7nB;!#7n4;!#7n9;!#7nH;!#7nH;!#7n,O!#7n9;!#7nz!#6Xn=!#6XB<O4S8jO1S8kf`Q1{Q!s3%!$1E=!sX$!$1ER<!#6X&!$1E:!s|$!$1E:!sC$pf\fX!#6X9!sG$!$1E:<O4f<!#6X9<O4fTf8!#6X;!t#$!$1E:!sC$sf5fP!#6X9!sG$!$1EA<O5S8!$1E<=!#6X&kf`Q8!$1E:<O4Q8mQ8nQ8oQ!vH&8qf<!uR&8rQ!tv'o!se<tQ8!$1E:<!#6X9=!#6X%L!#6XF!xq$fDfHf4f@!#6XK<f\fXf`fT!#W5%<f8!#6Xb=!s~,L!#6Xo=!#6X%<fDf@!#6X\<O7S8!$1E28!$1EO<!#6XB<!#6X4<!#6X9<!#6108!#6X9<!#6XH<!#6X,P!#6X9<!#6Xx!#G@s!+TK$4!+TK%3a!#G@@!#7]N?!#7]B>O4S8wO1S8xfbQ1{Q!s3%y!#7]<!sX$z!#7]Q>!#7]&{!#7]9!s|$|!#7]9!sC$}f^fZ!#7]9!sG$~!#7]9>O4f>!#7]9>O4fVf:!#7];>O4S90!#7]9!sC$1f5fR!#7]9!sG$2!#7]@>O5S93!#7];?!#7]&xfbQ8y!#7]9>O4Q8zQ8{Q8|Q!vH&8~f>!uR&90Q!tv'o!se;92Q93!#7]9>!#7]9?!#7]%N!#7]F!xq$fFfJf4fB!#7]K>f^fZfbfVfRfNfJf>f:!#7]b?!s~,N!#7]o?!#7]%>fFfB!#7]\>O7S94!#7]194!#7]N>!#7]B>!#7]4>!#7]9>!#760:!#7]9>!#7]H>!#7],R!#7]9>!#7]r!#6Ge@!#6GB?O4S95O1S96fcQ1{Q!s3%7!#6G<!sX$8!#6GQ?!#6G%99!#6G9!s|$:!#6G9!sC$;f_f[!#6G9!sG$<!#6G9?O4f?!#6G9?O4fWf;f7!#6G9!t#$=!#6G9!sC$>f5fS!#6G9!sG$?!#6G@?O5S9@!#6G;!x/%nQ!we$97!#6G9?O4Q98Q99Q9:Q!vH&9<f?!uR&9=Q!tv'o!se<?Q9@!#6G9?!#6G9@!#6G%O!#6GF!xq$fGfKf4fC!#6GK?f_f[fcfW!#VZ%?f;f7!#6G`@!s~,O!#6Go@!#6G%?fGfC!#6G\?O7S9A!#6G2A!#6GN?!#6GB?!#6G4?!#6G9?!#5x0;!#6G9!sM27!#6G9?!#6G,S!#6G9?!#6Gp!#Fvs:!#Fv$<!#Fv%e!#Fv7!#7LNB!#7LBAO4S9BO1S9CfeQ1{Q!s3%D!#7L<!sX$E!#7LQA!#7L&F!#7L9!s|$G!#7L9!sC$Hfaf]!#7L9!sG$I!#7L9AO4fA!#7L9AO4fYf=f9!#7L9!t#$J!#7L9!sC$Kf5fU!#7L9!sG$L!#7L@AO5S9M!#7L;B!#7L&CfeQ9D!#7L9AO4Q9EQ9FQ9GQ!vH&9IfA!uR&9JQ!tv'o!se<LQ9M!#7L9A!#7L9B!#7L%Q!#7LF!xq$fIfMf4fE!#7LKAfaf]fefYfUfQ!&$I%9!#7L`B!s~,Q!#7LoB!#7L%AfIfE!#7L\AO7S9N!#7L2N!#7LNA!#7LBA!#7L4A!#7L9A!#6}0=!#7L9!sM29!#7L9A!#7L,U!#7L9A!#7Lj!#66\C!#66BBO4S9OO1S9PffQ1{Q!s3%Q!#66<!sX$R!#66QB!#66&S!#669!s|$T!#669!sC$Ufbf^!#669!sG$V!#669BO4fB!#669BO4fZf>f:!#669!t#$W!#669!sC$Xf6fV!#669!sG$Y!#66@BO5S9Z!#66;C!#66&PffQ9Q!#669BO4Q9RQ9SQ9TQ!vH&9VfB!uR&9WQ!tv'o!se<YQ9Z!#669B!#669C!#66%R!#66F!xq$fJfNf4fF!#66KBfbf^fffZ!#V#%B!#V#%!#66]C!s~,R!#66oC!#66%BfJfF!#66\BO7S9[!#662[!#66NB!#66BB!#664B!#669B!#5g0>!#669!sM2:!#669B!#66,V!#669B!#66h!#FTs>!#FT$@!#FT%i!#FT-!#7;NE!#7;BDO4S9\O1S9]fhQ1{Q!s3%^!#7;<!sX$_!#7;QD!#7;&`!#7;9!s|$a!#7;9!sC$bfdf`!#7;9!sG$c!#7;9DO4fD!#7;9DO4f\f@f<!#7;9!t#$d!#7;9!sC$ef8fX!#7;9!sG$f!#7;@DO5S9g!#7;;E!#7;&]fhQ9^!#7;9DO4Q9_Q9`Q9aQ!vH&9cfD!uR&9dQ!tv'o!se<fQ9g!#7;9D!#7;9E!#7;%T!#7;F!xq$fLfPf4fH!#7;KDfdf`fhf\fXfT!%}A'8!#7;^E!s~,T!#7;oE!#7;%DfLfH!#7;\DO7S9h!#7;2h!#7;ND!#7;BD!#7;4D!#7;9D!#6l0@!#7;9!sM2<!#7;9D!#7;,X!#7;9D!#7;b!#5}SF!#5}BEO4S9iO1S9jfiQ1{Q!s3%k!#5}<!sX$l!#5}QE!#5}&m!#5}9!s|$n!#5}9!sC$ofefa!#5}9!sG$p!#5}9EO4fE!#5}9EO4f]fAf=!#5}9!t#$q!#5}9!sC$rf9fY!#5}9!sG$s!#5}@EO5S9t!#5};F!#5}&jfiQ9k!#5}9EO4Q9lQ9mQ9nQ!vH&9pfE!uR&9qQ!tv'o!se<sQ9t!#5}9E!#5}9F!#5}%U!#5}F!xq$fMfQf5fI!#5}KEfefafif]!#UL%E!#UL&!#5}\F!s~,U!#5}oF!#5}%EfMfI!#5}\EO7S9u!#5}2u!#5}NE!#5}BE!#5}4E!#5}9E!#5V0A!#5}9!sM2=!#5}9E!#5},Y!#5}9E!#5}`!#F2sB!#F2$D!#F2%m!#F2$!#7&KH!#7&BGO4S9vO1S9wfkQ1{Q!s3%x!#7&<!sX$y!#7&QG!#7&&z!#7&9!s|${!#7&9!sC$|fgfc!#7&9!sG$}!#7&9GO4fG!#7&9GO4f_!'Uz$X!t#<~!#7&9GO4S:0f;f[!#7&9!sG$1!#7&@GO5S:2!#7&;H!#7&&wfkQ9x!#7&9GO4Q9yQ9zQ9{Q!vH&9}fG!uR&9~Q!tv'o!se;:1Q:2!#7&9G!#7&9H!#7&%W!#7&F!xq$fOfSf7fK!#7&KGfgfcfkf_f[fW!%z9,7!#7&\H!s~,W!#7&oH!#7&%GfOfK!#7&\GO7S:3!#7&1:3!#7&NG!#7&BG!#7&4G!#7&9G!#6[0C!#7&9!sM2?!#7&9G!#7&,[!#7&9G!#7&Z!#5lJI!#5lBHO4S:4O1S:5flQ1{Q!s3%6!#5l<!sX$7!#5lQH!#5l%:8!#5l9!s|$9!#5l9!sC$:fhfd!#5l9!sG$;!#5l9HO4fH!#5l9HO4f`!'S^$X!t#<<!#5l9!sC$=f<f\!#5l9!sG$>!#5l@HO5S:?!+|j'f4O3!s3+Q!+|r%lf4O3O3!#635!xN%nQ!x+$:6!#639HO4Q:7Q:8Q:9Q!vg&:;fH!uq&:<Q!u='o!se<>Q:?!#639Hf4!#637I!#63%X!#63F!y8$fPfTf8fL!#63KHfhfdflf`!#U8%!%y$'!#63\I!s~,X!#63oI!#63%HfPfL!#63\HO7S:@!#632@!#63NH!#63B!x8'NQ!+z7'4O!,WP%!#5$$H!#6B9H!#5s0D!#6B9!sM2@!#6B9H!#6B,\!#6B9H!#6BX!#F>sF!#F>$H!#F>$41!#F><!|2/K!#7GBJO4S:AO1S:BfnQ1{Q!s3%C!#7G<!sX$D!#7GQJ!#7G&E!#7G9!s|$F!#7G9!sC$Gfjff!#7G9!sG$H!#7G9JO4fJ!#7G9JO4fb!'Qp$X!t#<I!#7G9!sC$Jf>f^!#7G9!sG$K!#7G@JO5S:L!#7G+6!#7G76!#7G9K!#7G&BfnQ:C!#7G9JO4Q:DQ:EQ:FQ!vg&:HfJ!uq&:IQ!u='o!se<KQ:L!#7G9Jf6!#7G7K!#7G%Z!#7GF!y8$fRfVf:fN!#7GKJfjfffnfbf^fZ!%w~,:!#7G\K!s~,Z!#7GoK!#7G%JfRfN!#7G\JO7S:M!#7G2M!#7GNJ!#7GBJ!#7G46!#7G0J!#7G9J!#6x0F!#7G9!sM2B!#7G9J!#7G,^!#7G9J!#7GR!#61AL!#61BKO4S:NO1S:OfoQ1{Q!s3%P!#61<!sX$Q!#61QK!#61&R!#619!s|$S!#619!sC$Tfkfg!#619!sG$U!#619KO4fK!#619KO4fc!'P&$X!t#<V!#619!sC$Wf?f_!#619!sG$X!#61@KO5S:Y!#61+7!#6177O3O3f3!#613L!#61&OfoQ:P!#619KO4Q:QQ:RQ:SQ!vg&:UfK!uq&:VQ!u='o!se<XQ:Y!#619Kf7O5f3!#613L!#61%[!#61F!y8$fSfWf;fO!#61KKfkfgfofc!#Ua%!%v|&;!#61\L!s~,[!#61oL!#61%KfSfO!#61\KO7S:Z!#612Z!#61NK!#61BK!#6147!#610K!#619K!#5b0G!#619!sM2C!#619K!#61,_!#619K!#61P!#FJs!,+k$4!,+k%45!#FJ3!{y/N!#76BMO4S:[O1S:\fqQ1{Q!s3%]!#76<!sX$^!#76QM!#76&_!#769!s|$`!#769!sC$afmfi!#769!sG$b!#769MO4fM!#769MO4fe!'N<$X!t#<c!#769!sC$dfAfa!#769!sG$e!#76@MO5S:!,TN+f9!#7679O3O3f5!#763N!#76&\fqQ:]!#769MO4Q:^Q:_Q:`Q!vg&:bfM!uq&:cQ!u='o!se<eQ:f!#769Mf9O5f5!#763N!#76%]!#76F!y8$fUfYf=fQ!#76KMfmfifqfefaf]!%uw,=!#76\N!s~,]!#76oN!#76%MfUfQ!#76\MO7S:g!#762g!#76NM!#76BM!#7649!#760M!#769M!#6g0I!#769!sM2E!#769M!#76,a!#769M!#76J!#5x8O!#5xBNO4S:hO1S:ifrQ1{Q!s3%j!#5x<!sX$k!#5xQN!#5x&l!#5x9!s|$m!#5x9!sC$nfnfj!#5x9!sG$o!#5x9NO4fN!#5x9NO4ff!'LN$X!t#<p!#5x9!sC$qfBfb!#5x9!sG$r!#5x@NO5S:s!#5x+:!#5x7:O3O3f6!#5x3O!#5x&ifrQ:j!#5x9NO4Q:kQ:lQ:mQ!vg&:ofN!uq&:pQ!u='o!se<rQ:s!#5x9Nf:O5f6!#5x3O!#5x%^!#5xF!y8$fVfZf>fRf2!#5xINfnfjfrff!#U=%!%tu&>!#5x\O!s~,^!#5xoO!#5x%NfVfR!#5x\NO7S:t!#5x2t!#5xNN!#5xBN!#5x4:!#5x0N!#5x9N!#5Q0J!#5x9!sM2F!#5x9N!#5x,b!#5x9N!#5xH!#F$s!,#_$4!,#_%4!,#_%!#6}0Q!#6}BPO4S:uO1S:vftQ1{Q!s3%w!#6}<!sX$x!#6}QP!#6}&y!#6}9!s|$z!#6}9!sC${fpfl!#6}9!sG$|!#6}9PO4fP!#6}9PO4fh!'J`$X!t#<}!#6}9!sC$~fDfd!#6}9PO4S;0!#6}@PO5S;1!#6}+<!#6}7<O3O3f8!#6}3Q!#6}&vftQ:w!#6}9PO4Q:xQ:yQ:zQ!vg&:|fP!uq&:}Q!u='o!se;;0Q;1!#6}9Pf<O5f8!#6}3Q!#6}%`!#6}F!y8$fXf\f@fTf4!#6}IPfpflftfhfdf`!%ss,@!#6}\Q!s~,`!#6}oQ!#6}%PfXfT!#6}\PO7S;2!#6}1;2!#6}NP!#6}BP!#6}4<!#6}0P!#6}9P!#6V0L!#6}9!sM2H!#6}9P!#6},d!#6}9P!#6}B!zR0R!#5gBQO4S;3O1S;4fuQ1{Q!s3%5!#5g<!sX$6!#5gQQ!#5g%;7!#5g9!s|$8!#5g9!sC$9fqfm!#5g9!sG$:!#5g9QO4fQ!#5g9QO4fi!'Hr$X!t#<;!#5g9!sC$<fEfe!#5g9!sG$=!#5g@QO5S;>!#5g+=!#5g7=O3O3f9!#5g3!xN%nQ!x+$;5!#5g9QO4Q;6Q;7Q;8Q!vg&;:fQ!uq&;;Q!u='o!se<=Q;>!#5g9Qf=O5f9!#5g3R!#5g%a!#5gF!y8$fYf]fAfUf5f1!#5gGQfqfmfufi!#Tb%!%rq&A!#5g\R!s~,a!#5goR!#5g%QfYfU!#5g\QO7S;?!#5g2?!#5gNQ!#5gBQ!#5g4=!#5g0Q!#5g9Q!#5@0M!#5g9!sM2I!#5g9Q!#5g,e!#5g9Q!#5g@!#E^s!+zS$4!+zS%4!+zS%!{Z'T!#6oBSO4S;@O1fwQ1{Q;@O1!#6i<SO4!#6fQS!#6f$!#6c9SO4!#6`9SO4fsfo!#6]9!s^$V!s^;S!#6Z9SO4fk!'Fr$X!s|<Z!s`;Gfg!#6T9!s^$!#6Q>SO5!#6N+?!#6N7?O3O3f;!#6N3U!#6N%!x,<TO4S;AO1fx!x,$AO1!#6r9TO4!xD:T!xDTT!xD@T!xD<TO4ftfp!xD:TO4fTfl!';>$X!t$<Z!sb;Hfh!#9#9!s^$\!s@<!x&?TO!+|&94Tf@O5f<!#9\3U!#9\%d!#9\F!vh$f\f`fDfXf8f4!#9\GTftfpfxfl!#HG%!%e,&D!#9\\U!s~,d!#9\oU!#9\%Tf\fX!#9\\TO7S;!&N32;!&N3OT!#9\BT!#9\4@!#9\0T!#9\9T!#950P!#9\9T!#Hl34!sM>!sJ$h!#9\9T!#9\A!zP/V!#3KBUO4S;CO1fyQ1{Q;C!#3K;U!#3K;U!#3KSU!#3K?U!#3K;UO4fufq!#3K9UO4fUfmfQfM!#3K9U!#3K;UO4fIfi!#3K9U!#3K;U!#3KBU!#3K;UfAO5f=!#3K3V!#3K%e!#3KF!vh$f]fafEfYf9f5!#3KGUfufqfyfm!#F'%U!#F'&!#3K\V!s~,e!#3KoV!#3K%Uf]fY!#3K\UO7S;D!#3K2D!#3KNU!#3KBU!#3K4A!#3K0U!#3K9U!~|1Q!#3K9U!#FP34!sM>!sJ$i!#3K9U!#3K>!#F#s!+v2$4!+v2%4A!#F#0X!#4SBWO4S;EO1f{Q1{Q;E!#4S;W!#4S;W!#4SSW!#4S?W!#4S;WO4fwfs!#4S9WO4fWfo!'3`$X!t$<Z!sb;Kfk!#4S9W!#4S;W!#4SBW!#4S;WfCO5f?!#4S3Y!#4S%h!#4SFXO4O3f`fdfHf\f<f8!#4SGXfxftf|fp!#@z%X!#@z&!#4S\Y!s~,h!#4SoY!#4S%Xf`f\!#4S\XO7S;F!#4S2F!#4SNX!#4SBX!#4S4D!#4S0X!#4S9X!#4+0T!#4S9X!#AG34!sM>!sJ$l!#4S9X!#4S?!zN/Z!zN&i!zNGY!zN$afefIf]f=f9!zNHYfyfuf}fq!#;}%!%V%&I!zN]Z!s~,i!zNpZ!zN&Yfaf]!zN]YO7S;G!zN3G!zNOY!zNCY!zN5E!zN1Y!zN:Y!z#1U!zN:Y!#<J34!sM>!sJ$m!zN:Y!zN=!#;ys!+h,$4!+h,%4E!#;y0!-PQ&k!{VG!-PQ$cfgfKf_f?f;!{VH\f|fxp+01Aft!#7'%!%?7&L!{Y]]!t%+fl!{Yp]!{Y&\fdf`!{Y]\O7S;H!{Y3H!{YO\!{YC\!{Y5H!{Y1\!{Y:\!{21X!{Y:\!#7P34!sM>!sJ$p!{Y:\!{Y>!yXC]f}fyp+01Bfu!#65%!%6j&M!yX]^!t%+fm!yXp!-DA%4]fefa!yX]]O7S;I!yX3I!yXO!-DAB4]!yX5I!yX1]!yX:!-D%1Y!yX:]!#6Z34!sM>!sJ$q!yX:!-DP;!#61s!+TZ$4!+TZ%4!+TZ$!z`@_p+01@f{p+01Dfwfsfo!%-K,O!zc]a!tW$!#6<$|fp!zfp!-#|%4`fhfd!zf]`O7S;J!zf3J!zfO!-#|B4`!zf5L!zf1`!zf:!-#d1\!zf:`!#5g34!sM>!sJ$t!zf:!-$3;!xr[b!xw'1Bf}fq!xrp!,tU%4afife!xr]aO7S;K!xr3K!xrO!,tUB4a!xr5M!xr1a!xr:!,t=1]!xr:a!#5%34!sM>!sJ$u!xr:!,td9!#4Xs!+?x$4!+?x%4!+?x$!yzWdp+04cp+01D!#4y$s!y}p!,X&%4dflfh!y}]dO7S;L!y}3L!y}O!,X&B4d!y}5P!y}1d!y}:!,Wj1`!y}:d!#4@34!sM>!sJ$x!y}:!,X99!x#nf!x#&efmfi!x#]eO7S;!$xd2;!$xdOe!x#Ce!x#5Q!x#1e!x#:e!wX1a!x#:e!#3M34!sM>!sJ$y!x#:e!x#7!~|t!+&+$4!+&+%4!+&+$!y/j!,@+%4gfofk!y/]hO7S;!&+k2;!&+kOh!y/Ch!y/5T!y/1h!y/:h!x`1d!y/:h!~W44!sM>!sJ$|!y/:h!y/8!v{ZiO7S;!'9C2;!'9CO!,2'B4i!v{5U!v{1i!v{:!,1k1e!v{:i!}S44!sM>!sJ$}!v{:!,2:5!}&t!'j]$4!'j]%4!'j]$!x'WkO7!x$2!siTlO7!xZO!+m2B4l!xZ5X!xZ1l!xZ:!+lr1h!xZ:l!|~44!sM>[Q10p+01!+\m94!+mD5!vnam!vnQ!+`KB4m!vn5Y!vn1m!vn:!+`31i!vn:m!|q44!sM>!vn'B!vn:!+`]3!|Kt!'R|$5!'R|%4!'R|$!wv]o!wvP5!+CIB50!wv5\!wv1p!wv95!+C11l!wv9!sM3h!wv950!wv1E!wv95!+C[3!v%M1!v%C1!v%5]!v%1q!v%:1!uZ1m!v%:1!{H44!sM>!v%'!+5;9!sM%!zw}5!':9$5!':9%4!':9%!w1H!+%#B54!w15`!w11t!w1:4!vb1p!w1:4!z[44!sM>!w1'!'o|9!sM%!z21!uN95!uN5a!uN1u!uN:!'qz1q!uN:5!z$44!sM>!uN'!'bP95!'rL/!yWt!&xP$5!&xP%4!&xP$!vV97!vV5d!vV1x!vV:!'TU1t!vV:8!yM44!sM>!vV'!'E<95!'U#/!u/3e!u/1y!u/:!'Fs1u!u/:9!y-44!sM>!u/'N!u/:!'GE,!x]t!&^7$5!&^7%4!&^7%!v7-g!v71|!v7:!'%b1x!v7:<!xg44!sM>!v7'Q!v7:!'&4,!sz,}!tp:=!tI1y!tp:=!xP44!sM>!tp'!&sG9!sM%!x#x!&Cb$5!&Cb%4i!#87+p+01@!u{:!&fQ1|!u{:@!x<44!sM>!tC'!&VU9!sM%!wk4!tG8A!wk44!sM>!tG'!&Hf9!sM%!wBv!&$r$5!&$r%4m!wB4!uR8C!wB4!uR8D!uR1!&'~9!sM%!vq2!sv8E!sv1Z!sv:!sM%!vHs!%d|$5!%d|%51!vH4!u%8G!u%1]!u%:!%g}$!/xM$!sH9IO4S;PQ1!$,>+5!%f$B5JO4S;QO1p+01oQ1{Q;Q!$a==5J!$A}R5!%ez%!$A}85J!$A}:!t8$+01kp+01!%Vl9!sd%V!sd>!%Vl9!sE'cp+01Gp+01!%Vu9!t0%Z!s@:f~f0!$BQ8!s^%!$BQ=5J!$aO-v!$aO7vO3O3frOJO!%MBs5!0Eu$5!0Eu%56O:i2E2GHpB112EpB012@!y\,J!y\C!z8$R!y\%n!y\$R!y\?I!y\TI!y\@I!y\<I!xW%jp+01!%lU9!sd%V!sd>!%lU9!sE'bp+01Fp+01!%l^9!t0%Z!s@:f}Q;!'J^9!s_%!y]?I!y]/u!y]8u!y]$qOJ!&e>$~!zm;1~!s%$JQ1u!xW=KO4S;SO1S;TO2Q1xQ;T!/sk,0O1S;UO2S;!1^F+!sy&g03@]S;WQ!sd%XO2Q1JQ;Xg03B0S;Y!si$t!tA<ZO2S;[!s{2yQ1zO1!z,$!s{$\!s{&\Q1z!sQ&g03BMS;!%Of9!t&%!/=Q%;]!zl:KO!'7{%!v=+;Z!us&ZQ!u`4dQ19O1S;_!zP:!tA$`!tx&`!2KtA!2J\8S;!#No';!&zI9!u',;!$2h9!uM5g03CeS;b!u+<c!ul&cQ!/y;$!t,'3!tOD4!sHC!|F9!sH0Z!sHBg03E9S;d!x1I!#<08!u]$e!u]&e!u]-1[Q10!$T#85KO4g00X;S;fQ10g03FMS;gQ;eQ1uO2Q1u!xS$7O1n010!s#$2000!1%9%;]!~Y:!u%5!$CpD!u6%hO3S;i!u;&i!}U,1;O1S;jO2S;k!}U6FjS;l!t0-!sn%m!zh&mQ!}51!s^,H=S;n!s^4o!tN&oQ!t;'!2Vk%Q;^Q2w!#7s$JQ!s`0!uJ9LO4O3Q!#3$>LO4S;pO2O2!2a|$!tt&!t?+ZQ!2Wf&[!wg$03GS;q!wr%IPS;r!s{%g03JcS;s!tS;2O2Q;YQ!xT$Q;g!#3Y9!2'?%2S;t!xf'Q2G!xi1Q!t|$3!2eF&~g03L4S;u!xA:!u>'q!s+$!t|,MHS;v!t|It!xr'!zE4!tZ3Q3]Q10!s%$!0,;%f0O2S;wQ1xf0!#4^,<!#49$xO1O2O2i2F1cpB012FS;yQ!0zK+!#=m?KO4O3S;!0,S&x!uZ'zO2Q;jO2!|,$W!|,<O2!s$Q!#A}sL!#A}$N!#A}%7!#Ig$!#<4CMO4O1S;{!|2&{!#9<4uQ;W!sc:NO4S;|O1S;}!}R&}!|+@!sV$~O2S<0O!#<-;|O1S<1!sv%<1!#<-+Q!#<%;NO4S<2!#<%AN!#<%4~!uk&~!uk4!#;y;!t9$3!tk&3Q!#;DEN!#;DC!th6b!tJ<4!u&%<4!#;?FN!#;?CN!#;?CN!#;?C!sH/!#;:8N!#;:I!uX$5!uX&5!#;:INO4!#5_+<5!#;0_N!#;0V!u+$6O3S<7!u1&7Q!#:u4Q!#:p/!sV%8!y_&8Q!{w1!sY+n!sY49!t1&9!#:k3<2!#:kPOO4S<:O3S<;!}k@!sN$<O2S<=!#:t:~!#:t/!#8l1Q!#:e8O!#:eK!tO$>!#:h$<?!#:h<<<!#940!#:c8N!#:c9Q;v!tuH<?!#:^<!tP3!#:^$!#9zLNO4O3S<@!#9z1<@!#9zCN!#9zW1!#83F!wE$AO1S<B!zm&BQ<=O!#7f:!sQ%C!sQ&C!#7f0<>!#7LAO!}74<<!{X&<!#7LL!u%$D!tQ&D!#7LFO!#7LCO!#7LI!tJ$E!u&&E!#7LFO!#7LCO!#7LCO!#7LCO!#7LCO!#7LI!uX$F!uX&F!#7LIO!#7L/F!#7L_O!#7L@!#5'$G!to&G!#72D!sV$H!yE&H!{C2!zF+;!sw&;!#6x4>!#6xPP!#JeCPO4S<IO!#Je:<<!#6oUP!#6oK!2@^%2S<J!#6l=I!#6lFO!#6lP!tr4<J!#6l=I!#6l`O!#6l$K!#6l2K!#6lCO!#6lT!#Ifs!0y-$5!0y-%5;!#If0!#7t;QO4O1S<L!{T&L!zE@Q!wU%O!#888!t/9R!t/%M!t/&M!#I7FRO4S<N!#8iAR!~T4!u'9!ss$O!}c&O!#9'L!s^$P!u,&P!#9'FR!#9'CR!#9'I!tJ$Q!u&&Q!#9'FR!#9'CR!#9'CR!#9'CR!#9'CR!#9'I!uX$R!uX&R!#9'IR!#9'/R!#9'_R!#9'@4!yb=SO3S<!#h2%<T!#9ED!sV$U!y_&U!|o&<O!|X1!sa+n!sa4V!t9&V!#9_4N!#9_PSO4S<WO3S<X!~F@!sN$YO2S<Z!#9h:O!#9hUS!#9hK!tO$[!#9k%\!#9k=Y!#9kFR!#9kP!tu4<\!#9k=Y!#9k`R!#9k$]!#9k2]!#9kCR!#9kU1!#7]KS!#7]$^!zu&^!#I-1[!#7CAS!|l4<Y!{,&Y!#7%L!xu$_!tQ&_!#7%FS!#7%CS!#7%I!tJ$`!u&&`!#7%FS!#7%CS!#7%CS!#7%CS!#7%CS!#7%I!uX$a!uX&a!#7%IS!#7%/a!#7%_S!#7%@!#4X$b!to&b!#6gD!sV$c!yE&cQ<ZO!#6_5<X!sw&X!#6M4[!#6MPT!#I-CTO4S<dO!#I-;Y!#6DUT!#6DKT!#I-'e!#6A=d!#6AFS!#6AP!tr4<e!#6A=d!#6A`S!#6A$f!#6A2f!#6ACS!#6AR!#I+s!1Ap$5!1Ap%5?!#I+-!#7IBU!#7I$g!{W&g!#H$FVO4S<h!#7cAV!}N4!{D9!ss$!#wt%<i!#7}L!s^$j!u,&j!#7}FV!#7}CV!#7}I!tJ$k!u&&k!#7}FV!#7}CV!#7}CV!#7}CV!#7}CV!#7}I!uX$l!uX&l!#7}IV!#7}/l!#7}_V!#7}@4!yb=mO3S<n!u1&n!#8?D!sV$o!y_&o!#H$&i!}b&1!#8G0!#H$0!sa$p!t9&p!#8Y4h!#8YPWO4S<qO3S<r!#8_?!sN$sO2S<t!#8b:i!#8bUW!#8bK!tO$u!#8e%v!#8e=s!#8eFV!#8eP!tu4<v!#8e=s!#8e`V!#8e$w!#8e2w!#8eCV!#8eS!{u%<u!#6WAW!|$4<s!zA&s!#6=L!x1$x!{\&x!#6=FW!#6=CW!#6=I!tJ$y!u&&y!#6=FW!#6=CW!#6=CW!#6=CW!#6=CW!#6=I!uX$z!uX&z!#6=IW!#6=/z!#6=_W!#6=@!#3l$!$&~%<{!#5{D!sV$|!yE&|Q<tO!#5s5<r!sw&r!#5a4u!#5aPX!#G<CXO4S<}O!#G<;s!#5XUX!#5XKX!#G<'~!#5U=}!#5UFW!#5UP!tr4<~!#5U=}!#5U`WO4O3S=0!#5U1=0!#5UCW!#5UP!#G:s!1`h$5!1`h%5!1`h$!#FP;Y!~z/!#6t7Z!|_4!zU9ZO4S=1!{n%=1!#76L!s^$!sQ$JQ=2!#76FZ!#76CZ!#76I!tJ$!1@m%=3!#76FZ!#76CZ!#76CZ!#76CZ!#76CZ!#76I!uX$!$4T%=4!#76IZ!#76-=4!#76_Z!#76@4!yb=5O3S=6!u1&6!#7PC!sV%7!y_&7!#6A%=!}A&!s^'!#FM7!sa%8!t9&8!#7j3!|I9Z!2pF%!#8%K[O4S=9O3S=:!#8/?!sN$;O2S=<!#829=1!#82U[!#82K!tO$=!#85$=>!#85<=;!#85FZ!#85P!tu4=>!#85<!tP3!#85RZ!#85$?!#852?!#85CZ!#85Q!#6a>[!|24=!$%U%=;!#6GL!w|$@!{f&@!#6GF[!#6GC[!#6GI!tJ$A!u&&A!#6GF[!#6GC[!#6GC[!#6GC[!#6GC[!#6GI!uX$B!uX&B!#6GI[!#6G/B!#6G_[!#6G@!#3_$C!to&C!#6,D!sV$!$7<%=DQ=<O!#5}5=:!sw&:!#5k3!#3#$!#5TL\!#FWC\O4S=EO!#FW:=;!#5KU\!#5KK\!#FW&=F!#5H=E!#5HF[!#5HP!tr4=F!#5H=E!#5H`[!#5H$G!#5H2G!#5HC[!#5HN!#FUs!1~{$5!1~{%5G!#FU&!#6P8]!|;4!z19^O4S=H!{J&H!#6jL!s^$I!|K&I!#6jF^!#6jC^!#6jI!tJ$J!u&&J!#6jF^!#6jC^!#6jC^!#6jC^!#6jC^!#6jI!uX$K!uX&K!#6jI^!#6j/K!#6j_^!#6j@4!yb=LO3S=M!u1&M!#7+D!sV$N!y_&N!#F3&H!|S&1!#F3>!sa$!$6X%=O!#F3I^!#F3R_O4S=PO3S=Q!#7c?!sN$RO2S=S!#7f:H!#7fU_!#7fK!tO$T!#7i%U!#7i=R!#7iF^!#7iP!tu4=U!#7i=R!#7i`^!#7i$V!#7i2V!#7iC^!#7iO!z9/=!$8{%=R!#5{L!wX$W!{B&W!#5{F_!#5{C_!#5{I!tJ$!$$:%=X!#5{F_!#5{C_!#5{C_!#5{C_!#5{C_!#5{I!uX$!$24%=Y!#5{I_!#5{/Y!#5{__!#5{@!#3;$!${V%=Z!#5aD!sV$[!yE&[Q=SO!#5Y5=!$Bu%=Q!#Eg4T!#50P`!#EgC`O4S=\O!#Eg;R!#5#U`!#5#K`!#Eg']!#4|=\!#4|F_!#4|P!tr4=]!#4|=\!#4|`_!#4|$^!#4|2^!#4|C_!#4|L!#Ees!2DF$5!2DF%5K!$OV0!ye9aO4S=_!z~&_!#6FLbO4S=!%+G%=`!#6FFb!#6FCb!#6FI!tJ$!$:D%=a!#6FFb!#6FCb!#6FCb!#6FCb!#6FCb!#6FI!uX$!$;,%=b!#6FIb!#6F/b!#6F_bO!#ECU!u+$cO3S=d!u1&d!#6`D!sV$e!y_&e!#5Q?!t-$f!|K&1!#E]>!s{$g!tS&g!#E]Ib!#E]RcO4S=hO3S=i!u-@!sN$jO2S=k!#7\:f!#7\Uc!#7\K!tO$l!#7_%m!#7_=j!#7_Fb!#7_P!tu4=m!#7_=j!#7_`b!#7_$n!#7_2n!#7_Cb!#7_M!#5uD!w8$!$45%=o!#5uFc!#5uCc!#5uI!tJ$!$4v%=p!#5uFc!#5uCc!#5uCc!#5uCc!#5uCc!#5uI!uX$q!uX&q!#5uIc!#5u/q!#5u_c!#5u@!~s%!$&^%=r!#5[D!sV$s!yE&sQ=!sV0!#E='!$B6%=i!#E=4l!#4hPd!#E=CdO4S=tO!#E=;j!#4_Ud!#4_Kd!#E='u!#4\=t!#4\Fc!#4\P!tr4=u!#4\=t!#4\`c!#4\$v!#4\2v!#4\Cc!#4\J!#E;s!2a?$5!2a?%5O!#E;,!#5d;eO4S=w!{E&w!#5dFf!#5dCf!#5dIfO4S=x!|H&x!#5dFf!#5dCf!#5dCf!#5dCf!#5dCf!#5dI!uX$!$<o%=y!#5dIf!#5d/y!#5d_fO!#D[U!u+$zO3S=!$:W%=!$:WD!sV%!$:W%=|!#4o?!t-$}!{k&1!#D[>!s{$!%=?%=~!#D[If!#D[RgO4S>0O3S>1!u-@!sN$2O2S>3!#6z:}!#6zUg!#6zK!tO$!#6}%>5!#6}<>2!#6}Ff!#6}P!tu4>5!#6}<!tP3!#6}RfO4O3S>6!#6}1>6!#6}Cf!#6}K!#5;>g!#5;Cg!#5;I!wz$!%>Y%>7!#5;Fg!#5;Cg!#5;Cg!#5;Cg!#5;Cg!#5;I!uX$!$4|%>8!#5;Ig!#5;->8!#5;_g!#5;@!~9%!%Aq%>9!#4yC!sV%:!#4y$>:Q>3O!#4W5>!$?b%>1!#4E3>!#4-Qh!#CyChO4S>;O!#Cy:>2!#3}Uh!#3}Kh!#Cy&><!#3z=!$7CGg!#3zP!tr4><!#3z=!$7Cag!#3z$=!#3z2=!#3zCg!#3zH!#Cws!2|t$5!2|t%5S!$$s'!#5&7i!#5&Cj!#5&IjO4S>>!{f&>!#5&Fj!#5&Cj!#5&Cj!#5&Cj!#5&Cj!#5&I!uX$?!uX&?!#5&Ij!#5&/?!#5&_jO!#C?U!u+$@O3S>!$;b%>A!#5DD!sV$!%IS%>B!#45?!t-$CO2O!#C?B!s{%D!tS&D!#C?Ij!#C?RkO4S>EO3S>F!u-@!sN$GO2S>H!#6@:C!#6@Uk!#6@K!tO$I!#6C%!%B5=>G!#6CFj!#6CP!tu4>!%B5=!tP3!#6CRj!#6C$!%B52>!%B5Dj!#6CI!#4o>k!#4oI!wV$L!z]&L!#4oFk!#4oCk!#4oCk!#4oCk!#4oCk!#4oI!uX$!$2w%>M!#4oIk!#4o/M!#4o_k!#4o@!}m%N!to&N!#4UD!sV$O!#4U%OQ>HO!#Bs6!%QO%>F!#Bs4I!#3bPl!#BsClO4S>PO!#Bs;G!#3YUl!#3YKl!#Bs'Q!#3V=P!#3VFk!#3VP!tr4>Q!#3V=P!#3V`k!#3V$R!#3V2R!#3VCk!#3VF!#Bqs!3?K$5!3?K%5W!#Bq&!#4^8m!#4^InO4S>S!{B&S!#4^Fn!#4^Cn!#4^Cn!#4^Cn!#4^Cn!#4^I!uX$!%H5%>T!#4^In!#4^/T!#4^_n!#BOV!u+$UO3S>!%I,%>V!#4xD!sV$!$:F%>W!#3i?!t-$XO2O!#BOC!s{$!$7E%>Y!#BOIn!#BORoO4S>ZO3S>[!u-@!sN$\O2S>]!#5t:X!#5tUo!#5tK!tO$^!#5w%_!#5w=!$4~Gn!#5wP!tu4>_!#5w=!$4~an!#5w$`!#5w2`!#5wCn!#5wG!#4KD!w2$!$1j%>!$1jGo!#4KCo!#4KCo!#4KCo!#4KCo!#4KI!uX$!$1j%>!$1jJo!#4K/!$1j`o!#B'A!}I$!&:t%>c!#41D!sV$d!#41%dQ>]O!#B'6[!sw&[!#B'4!&5QP60!#B'B60O4S>eO!#B';\!#35T!tD$!#35G60!#B''f!#32=e!#32Fo!#32O!tr5>f!#32=e!#32`o!#32$g!#322g!#32Co!#32D!#B%r6!3Y2$6!3Y2%5[!%iZ1!#4:661O4S>h!zv&h!#4:E62!#4:B!sH0!#4:7!sH1Z!sHC!#4:7!sH,!#4:@62O4S>!$,E%>i!#4:H62!#4:/i!#4:^!tw6!#A_D!u+%jO3S>!%H\%>k!#4TD!sV$l!#4T%l!#3E?!t-$mO!#:Q/!#A_8!s{$!%EL%>n!#A_H!v^$!#5GO3O4S>oO3S>p!u-@!sN$qO2S>r!#5P:m!#5PU3!#5PK!tO$s!#5S%!&Co=>q!#5SE!vF$!#5SM!tu4>!&Ce=!tP3!#5SQ!zv$3S>u!#5S2u!#5SB!{X%O!#5S@!#3i>3!#3iC3!#3iC3!#3iC3!#3iC3!#3iI!y&$v!|1&v!#3iI3!#3i/v!#3i_3!#@}A!|g$w!to&w!#3OD!sV$!%Gj%>xQ>rO!#@}6!$B6%>!%P-4!|/%!~\M4!#@}C4O4S>yO!#@};q!~SV4!~SL4!#@}'z!~P>y!~PG3!~PQ!tr4>z!~P>y!~Pa3!~P%{!~P3{!~PD3!~PC!#@{s!3qk$6!3qk%5_!#[~'!#3X75!#3XC6!#3XC6!#3XC6!#3XC6!#3XI6O4S>|!|n&|!#3XI6!#3X/|!#3X_6!#@CV!u+$}O3S>!$99%>~!#3rD}O3S?!~-$JQ?0!~c@6O4S?!%>/F!s{%!sL$xQ?2!#@CI6!#@CR7O4S?3O3S?4!u-@!sN$5O2S?6!#4n9?!%>/U67!#4nK!tO$7!#4q$?8!#4q<?5!#4qF6!#4qP!tu4?8!#4q<!tP3!#4qR6O4O3S?9!#4q1?9!#4qC6!#4qC!#3E>7!#3EC7!#3EC7!#3EC7!#3EI!x^$!%8%%?:!#3EI7!#3E-?:!#3E_7!#3E@!|C%!%A:%?;!#3'C!sV%<!#3'%<Q?6O!~a6?!%Lv%?4!~O4!{c%!~8M8!#?wC8O4S?=O!#?w:?5!~/V8!~/L8!#?w&?!%I5=!tm$!~+D7!~+Q!tr4?!%I5=!tP3!~+S7!~+%!%I52?!%I5C!z?%O!~&=!#?ur!41F$6!41F%5c!#?u'!#3479!#34C:!#34C:!#34C:!#34I:O4S?@!|J&@!#34I:!#34/@!#34_:!#?SV!u+$AO3S?!%I+%?B!#3ND!sV$!&X|%?C!~?@!t-$DO2O!#?SB!s{%!&W&%?E!#?SI:!#?SR;O4S?FO3S?G!u-@!sN$HO2S?I!#4J:D!#4JU;!#4JK!tO$J!#4M%K!#4M=H!#4MF:!#4MP!tu4?K!#4M=H!#4M`:!#4M$L!#4M2L!#4MC:!#4MA!~y?;!~yD;!~yD;!~yJ!x:$!$5+%?!$5+I6;!~y0!$5+_!tw6!#?/0!{w$!$5+%?!$5+D!sV%!$5+%?OQ?IO!#?/6!&]d%?G!#?/4J!}lQ<!#?/C<O4S?!$5+<?!%B4U!tD$!}cI<!#?/'!$5+=?!$5+F!xe$!}`N!tr4?!$5+=?!$5+`!y]$3S?!$5+2?!$5+C!z?%O!}^;!#?,r!4H1$6!4H1%5g!$Po'!~h8=!~hD>!~hD>!~hJ>O4S?!$5h%?S!~hJ>!~h0S!~h`>!#>cV!u+$TO3S?U!u1&U!#3&D!sV$V!#3&%V!}s@!t-$WO2O!#>cC!s{$!%F/%?X!#>cI>!#>cR?O4S?YO3S?Z!u-@!sN$[O2S?\!#3~:W!#3~U?!#3~K!tO$]!#4%%^!#4%=[!#4%F>!#4%P!tu4?^!#4%=[!#4%`>!#4%$_!#4%2_!#4%C>!#4%?!~U??!~UD?!~UJ!wn$!&TV%?`!~UJ?!~U0`!~U`?!#>?A!{S$!$5c%?a!~;E!sV$b!~;&bQ?\O!#>?6!%LE%?Z!#>?4]!}HQ@!#>?C@O4S?cO!#>?;[!}?V@!}?L@!#>?'d!}<>c!}<G?!}<Q!tr4?d!}<>c!}<a?!}<%e!}<3e!}<D?!}<=!#>=s!4^+$6!4^+%5k!#>='!~D8A!~DDB!~DJBO4S?f!{Z&f!~DJB!~D0f!~D`B!#=sV!u+$gO3S?!$4/%?h!~^E!sV$i!~^&!%EB?!t-%!57G%!#3$2!#=s0!s{$!$0w%?k!#=sIB!#=sRCO4S?lO3S?m!u-@!sN$nO2S?o!#3Z:!%9iU6C!#3ZK!tO$p!#3]%q!#3]=n!#3]FB!#3]P!tu4?q!#3]=n!#3]`B!#3]$r!#3]2r!#3]CB!#3]=!~1?C!~1J!wJ$!&Lm%?s!~1JC!~10s!~1`C!#=OA!{/$t!to&t!}oE!sV$u!}o&uQ?o!}M7?m!sw&m!#=O4p!||QD!#=OCDO4S?vO!#=O;n!|sVD!|sLD!#=O'w!|p>v!|pGC!|pQ!tr4?w!|p>v!|paC!|p%x!|p3x!|pDC!|p;!#=MsD!#=M$F!#=M%o!#=M&!}x9E!}xJFO4S?!%?r%?!%?rI6F!}x0!%?r_6F!#='V!u+$zO3S?!%?r%?!%?rD!sV%!%?r%?!%?r?!t-%!%?rF!s{%!$,_%?!%?rI!v^$!#3,OGO4S@0O3S@!%?r?!sN%2O2S@!%?r:?!%?rU6G!#36K!tO$!#39%@!%?r=@2!#39FF!#39P!tu4@!%?r=!tP3!#39RFO4O3S@!%?r2@!%?rC!{X%!#397!}eE!v~$!%>v%@7!}eJG!}e/@7!}e`G!}eA!zc%!%>5%@8!}KD!sV%9!}K%@9Q@!%<D7@!%<D%@!%<D4@!|XRH!#<_CHO4S@:O!#<_:@2!|OVH!|OLH!#<_&@;!|L>:!|LGG!|LQ!tr4@;!|L>:!|LaG!|L%<!|L3<!|LDG!|L9!#<]sH!#<]$J!#<]$63!$]>0!}T9IO4S@=!zj&=!}TJJ!}T/!s~9JO!&XM_6J!#<RVJO4S@>O3S@!%;8%@?!~,E!sV$!&Oe%@@!|v@!t-$AO2O!#<RB!s{%!$&^%@B!#<RIJ!#<RRK!~xDKO4S@C!~x=A!~xVK!~xLK!~x+D!~x>C!~xGJ!~xQ!tr4@D!~x>C!~xaJ!~x%E!~x3E!~xDJ!~x9g03NZS@Fp+06Rp+06Qp+06Pp+06Mp+06L!uY$p!~B$7!5ba&!5tg%Q1bQ2EO4S@G!5WR,6!#xv$,4HAlo!zp$!5+|$3P?O2S@H!59b&,3HchQ;]p,2chO1g03QYp,!5Pb-!u4'!#42&;gbind_mbind!#4w&p,5HnobsQ2VQ1BQ10O2S@IQ2Xg03S3S@J!#52L+06NO7g03TOS@K!s^F2chO6!uh$!#5]%9g03U!-5G96NO4S@LQ1u!w;$VDS@M!|%'!s<$3S@NQ1sQ@NO1O2Q!sD+!st9O!#5K$3S@O!s[$OO!5Ew=@IQ!v#RPO7!y$$Q@I!si%1I!#9:?!vNKf2O7f1Q2[f0O:i2G2c'pB012Gi2H2s!s2%Hi2I1a!s1$IS@!zI$!'ZJ%!v->P!v-+Qg03Vd!y`A9gret_mret!#:x+!yf&!{i'SQ!tI%<f0Q4D!uT'Q2XO2S@RQ;fQ@Rg03XBS@S!uQ$!xH$S@Tg03X_S@U!v/DQ2XQ3`Q2WQ10!5D-'6QO2S@VQ1UQ17O1O4!zP$YoS@W!w$I!sj%7!#3~2R!x,?f0p+06!-+x%6=O:i2J1m!wH$JQ!5GF$!w<9QO4S@XQ!+K;,6S!+D]A6RO4S@YO1p+037Q1{Q@YO1S@Z!+D`;6R!+D`R6RO!+D`=6R!+D`:!t8$+033p+02!-,[9!sd%V!sd=2!-,^9!sE'kp+02Op+02!-,g9!t0%Z!si>G!+KA:!sa%!+Db=6R!+Db,p+02!-,m7!s?&O!u~$;OJO4!xz$1fw!+2p$6!x],!-BwB!y9%[!x]%6!x]$[O!+J<<6Q!xZTQ!xZ@Q!xZ<Q!xZ%2p+02n!xZ:Q!xZ<!sd%2R!xZ:!sE&jp+02Np+02J!xZ:Q!xZ<!si&FQ1u!x[:Q!x[CQ!x[2>!x[;>!x[':OJO4g03[G!#5&-\g03[iS@]Q1x!s>/^!#Eg$!#;P$2S@_Q@TO3S@`Q@TQ;fQ@]Q@^Q@_!#91?;fQ@Rf1Q!#60[VO2S@a!#60+S@bO7S@cQ!#61NVO7S@d!#640p+06!,td%6AO:f1Q@^Q4D!#8G$\MS@e!#;F+bO3!#6cGY!sv&BO:!#6^$g03]_S@fp+06]p+06\p+06!sJ$Z!sW$!tT$p+06W!tv$p+06C!sh$Q1[Q1\Q1]Q1^p+06TQ!7v1-p+06!~q%p+06QQ1cQ1jQ1kp!#Ce&Op+06Np!#Co4JQ1mp+06IQ1np+06H!7tDBp+06Gp+06Fp+06Ep+06DO!t,$CQ1op!tz%qp+06WQ!7t:'S@gO2S@!wC$Ag00C:S@iQ!5uR56[O2O2S@j!5uUV@aO6O2S@kO2S@!%&5$g00I;S@mQ@jO1S@nQ1KQ@mQ3fO1S@oQ@mQ@kO1S@pO2S@qO2S@rg00JDS@sQ11Q10Q1NQ@m!sp%KHS@tQ@jQ@ng0000S@uQ10Q@nO2Q@lQ@qg00LnS@v!sa$1!sg'0!+Ea$MTS@w!t@$!s%$1Kg00N4S@xQ3fQ@oQ!ss&oO2S@yQ@kQ@p!s:'pO2OBO<p!18a$S@zQ@rQ!v_:\!v_%{!6Cg'6]O2S@!#fk%@mQ@{O1S@}!v$'8O1S@~Q@!xt$]O1O2SA0O2SA1Q!uz4Q@tQ@{Q@}!tg'}O2Q@|QA0Q!uk7Q!uf1Q@xQ38Q@~!sd'~O2SA2!tF$!tN,!sC'!t^/3!ut'PO4SA4QA1Q@iQ2f!#K7&KQ@m!7f|/O1SA5!s;$!7g+'!so$6!sO/1L!sO%7O2SA8!s@0M!s@%9O2SA:!u~92eQA8!umK2dQA6!sSJ!u?0QA5!v/&A5O2!uE,!uR2!vS,!ug2;OB!uf0QA7!sv'!um$<!sF/MO1QA9!sF'!us$=O<SA>p!+n2$SA?QA:!wA$_!yc%!7mE/O1SA@!s;0!ve&AO2SAB!ve8!sg0QA@!tK'@O2!sm0QAA!sA'!st$CO<SADp!'f5%AEQAB!tf$^!tf'!7oO&!sa$O2SAF!tN:!sO'!s\3!vp3fk!vp%G!tf4!t[%Hp!'CQ%AIQAF!t[$]!vC2!zX'J!ta&K!v1A!xn%J!un'J!v16!tI%Lp!&v`$SAMQAK!~w&!7oy$+06b!7oq/AN!7oq2AO!7oq1!|d0+06bO1!yp6P!yX&Q!y@&R!|59AOQAQ!|5KANQAP!|5K+06b!tp/!#3=,bO1!|;?!{|8!{q8A=O<p!#y9$SASQAR!v{,33Q2zQ2}O2SAT!{Y12SAUg03_JSAV!vm+@mQATO1SAW!xl&X!s9$V!sV%Y!v\:UQAX!v\LTQAW!yD'WO2SAZ!yG7BQAV!tI'!vT+!tW+[O<p,4Hfk!ui$\QAY!{1$mQ1~QAK!s+$F!s+$!7B0$`!s+$a!s+$b!s+$cQA:O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbO2SAcg00I[SAd!7uC%AKQAbQALQAd!7tB%AFQAaQAH!s8$_Q2jQABQA`QAD!s8$!7sJ$`QA_g00KjSAe!s:$`Q@up-0Q2!t>$fO3!sS$!7rd$aQA^QAe!s5$a!sN'!ta$g!sN&!7qy$bQA]!sN$bQ2b!sN'!u+$h!sN&!7q0$cQA:g00LPQ2cO1QA>O6SAiO6!s$,!7}=%O4SAjQ!uj$NWSAk!#3n/!#r5%!#3n3lQAkp+06f!sJ/!s6%O2SAmQAkQ!68'W6!6zS$2SAnO1SAo!t++QAn!t&%p!t&'!#??/gO2O2SAqO1SAr!s[-q!s[%sQAk!yj%!sA,!yj&tQAk!#<J3u!sN&!#3D$v!sI/!#5~&w!sI'5O2SAx!sI%!#9Q0y!sI'!|a$z!sI/!sl'{!sI'JO2SA|!tu$!}?$}!s?'!|:$~!uk$fO1SB0!u9'oO2SB1Q!wx,lv!wx6!#5h%B2!u]0!#;W$B3!t3'7O2SB4!u:0!sI&5!sI'@O2SB6!tV$8O1SB7!t9'~O2SB8g03`bSB9!86b'B:!sG&1T!#3m%u!s?$!s1'<O2SB;!#hN$!s+%SB<g00mDSB=Q2GQ4{O2SB>Q!5gH$2GO2SB?!sd&4!$+}%1uQ4|!#lU&SB@!s/'A!t4'!s\$Bg00mlSBCg00nHSBD!t,%f1O3pB0000i2K2H!#`v$KSBEQBBQBC!t9'|O2SBF!tw+!sI$GQ!tr%2KO2SBHQ!tg+2K!tg+2L!tg,I!s/'J!t&&!tR%2K!tR,!tL'K!tL02LO2SBL!tL1M!tL&;UO2SBN!tL,;U!tL+;V!tL,O!s/'P!tL0;U!tL5Q!tL0;VO2SBR!tL1SQB9Q1bQ;_O2SBT!xT'b!xI+;_!xT,;!sP,!t{$V!x_1Wf2Q@ug00nlSBXg00oRSBY!x$'O2SBZO1SB[QBOf5Q!s3%\QBIf8!s3&]QB@p-0!s%/!#9|+!s%-g00bPSB^g00O\SB_g03aSSB`g03b?SBa!+kL$bhSBbQ10Q4iO2SBcQ!s?$Q!s:&hO2SBd!s:1cO2SBe!s4'bO2SBfO3SBgO3SBhO3g03cQSBiO2g00O<SBjQB_O1O3SBkQ1C!s3$g03d=SBl!s}$!s+3g03d[SBmQ10f4O2SBnf7g00PhSBoQ10O1O4f7!sW'!s8%f7Q!sV%6O2SBpO4SBqO4f2!sL:3O2SBrO4SBsO4f1!tQ5!sX45O2SBt!tG>7O2SBuO4SBv!sL%!ty'O4SBwg00QFSBx!s:$g03e9SByg00RHSBz!s;&0S3SB{g00SRSB|QB|g00T2SB}g014KSB~Q!sQ&QB{Q!sG$QB}g03e]SC0!sB7f9O6SC1Q!s`9Q!s[::O6SC2!s[R;O6SC3!s[R<O6SC4!s[:g00QdSC5!sB:TRSC6!{K%U=SC7!{Y$uO2SC8g00U`SC9g03fASC:!sA$!+pG$eO1SC;O1O2SC<O4g00VGSC=O7!u0<!tN8Q!tI$QC8QC9Q!t/&EQ!t#'>O4QC=O7SC?!up;=O6SC@O7SCAO7!s$'Q1pQB|O1QBy!tZV!tT%:O2SCBQ!us%dSCC!sB,C;O2SCDQ!vJ%25O2SCEO3SCF!t~+G!tQa!t#%2O2SCH!v8$B!t$+I!t$_g00ZFSCJ!t3$J!ud-7O2SCKQC<O3QC>O3!wU-!8Jz%2SCL!tS&!uRa8g014oSCM!x^,1!8Pz'!8L4$CNO1SCOO1SCPO2!uq+Q!tG+!t0AK!u4$!t|'SCRO8SCSO8!s$%SCTg00Vg!sh,}O2SCUg00WISCVf0f2Q@uQ;fg00X[SCWO2SCXg00Yg!t~$uf1O3SCYO4SCZi2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x!5{;$Oi2P4__x!/B@$Pi2Q4__x!6cJ$Qi2R4__x!#np$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__!5|U%Vi2W4__!5|q%Wi2X4__p!t0%Xi2Y4__p!t0%Yi2Z4__p!t0%Z!#;\FQ1~f7Q1~f8Q1~f9Q1~f:!$1S'f!{|$[!s6,6O2SC\f!|I$]!$'>+Q1Jf4Q24f3!|W&^O2SC_Q1JQ22!sk%`!sh$KQ1Kf3f8O2f9O2f!%AV%1uf8O2SCaQ1Jf5f!%KZ'SCb!#>j-!s+212O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$ZSCcf0QA]Q2`QABQAFQAK!8H`/!#Gk&crQ1b!6AP%T!8Hs/p+07AfKp+!#}B%Up+06dp,3HA0OAi2[7__arith!yS$[i2\7__sat23!s7$\i2]!s7&1!s7$]i2^!s7%19!s7$^i2_!s7&7!s7$_i2`!s7&8!s7$`!sN'a!sp&0!s7$a!sv'b!s=&2!s7$b!tF'c!s=&4!s7$ci2d6cstr1!tg%di2e!s6%!s]%ei2f!s6%!tv%fi2g!s6%!t<%gi2h5cstr!u+%hi2i!s5$!tq%ii2j!s5$!u9%ji2k!s5$6!s5$ki2l!s5$5!s5$li2m!s5$!th%mi2n!s5$!tg%ni2o!s5$!tf%oi2p!s5$!te%pi2q!s5$!td%qi2r4cstr!s4$ri2s5Hres!sC%si2t5HfkE!s5%ti2u3Hb!s3%ui2v4Hfk!s4%v!s+/i2w3Hl!s?%wi2x3LV!s3%xi2y4Hbd!s4%yg00iRSCdQ1Np+06\!#]^5!#S:$\O1QA9O2!#_V8+06\!sO-!#\7-\O!8jq2!#[\&Q!#kK$!#h[$!#dF$!#bd$!#a5$!#_p$!#[y$!#Y<$AjQAcQ!#US1!#U</AmQAoQApQArQ!#SU,AtQAuQAvQAwQAxQAyQAzQA{QA|QA}QA~QB0Q!#Q[4B2QB3QB4QB5QB6QB7QB8QB:QB<QB>QBAQBEQBGQBHQBJQBKQBMQBNQBPQBQQBSQBTQBWQB[QBOQB\QBIQB]QB@!#598B^QB_QB`!#I-&!#IK'!#I@1eO2SCeQBfO3O3SCfO3QBiO2Q!#I$+Cg!#I$&Q!#H{9!#G514QBp!#F~0!s202Q!#H@<vf7Q!#H1&!sc7O4SChQ!#Gj%!#=\Y!#C7/16Q!#=E$i!#>h$j!#<j'k!#>ka!#?o/!t,'l!#?og!#A<-KQClO3QCj!#A1%!#@yK!#CoD!#C7+!#?j+O8SCmQCUQCZ!~N$L!s+$M!s+$N!#>Z$!#>R$!#>J$!#>B$!#>:$!#>2$!#>&$Q!zr8C\QC\!#;z+2f7O2f8O2f!,3D$f6Q24f5Q25O2O2SCn!#<Z%7O2SCo!#<C%9O2SCp!sT$f7!#<C&!s+D!#<FISCqf0QA7!#i32!#;l+QA9!#4U$7@O1f>f?fM!#;k,!#;f$=!vL$[!s+$\!s+$]!s+$^!s+$_!s+$`!s8-a!sJ-b!s\-c!s+$d!s+$e!s+$!#CS$g!s+$!#<i$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#C}$q!s+$!#9/$s!s+$!#D-$u!s+$v!s+4w!s+$x!s+$yO4p+06>p+03@p+06<p+06:Q1\!$%_2U!$%_3Tp!$%d'!$%_/!$FK+!$%d7!$%_%J!$%_%I!$%_FHp!$%d0!$%_$D!$%_%C!$%_%X!$%_+f0O3SCrQ4?!u;0V!u;4Up!u@+!u;0!$He1!u@3!u;&K!u;&J!u;GIp!u@1!u;%E!u;&D!u;&Y!$'t,CsQ1\g03gGSCtQ1Rg03hVSCu!#Cf+!8~wC!tgD!v+0!v|%!$24&QBjQ34O1SCvQ1AQBC!#_g$SCwp+06ZOGf0O3i2z2mspB012zg03j0!#i_$,2AF!#E`/!txr!$/W$!$:n9XO4SC!/eMQ6!-uQ$1SC!/eM9!s|%!/eM9!sC%{p+039p+035!$:z9!sM$!/eS9!sC%}p+031!$:W9!sH$!0j\9!sC$D0p+02!2YC@6XO5SD1!$:C/EO3SD2!$:F8EO3O3SD3p+02A!#5f$!s+$!'s~$p+05!{#$!$Pb$!$?z<!tm$4O1SD5p+03=Q1{Q!s6%6p+02Y!$=k9!s]$7p+02Up+02Q!$=,9!sM$8p!$7X/!~:-p!~1Gjp!~10!}i6p!$8j%!vS$3Af<p+06?p+03Df6!$2h:]O2O2SD9!7+x^6X!#ss%D:O2SD;!$3L'D9O1SD<Q1KQ!$6F$D:O1SD=O2SD>O2SD?!#{X8D9QD<!#Hr%D<O2QD;QD>!$3EK!$6$$yQD:QD=!sm'=!$5u+;O4SD@QD?!v3;^!v3%A!$5u+_O2SDB!uO,AO1SDC!t?$!$5m&_O1O2SDDO2SDE!uN:AQDC!t_'CO2QDBQDD!$5mP!$5b$_!tC,!#L:/!tS&F!ua'RO4SDGQDE!$5b%A:Q!$1`$CO4SDH!$1`+ABQ!$09$UO4SDI!$09+AFQ!$-u$ZO4SDJ!$-u+AKQ!$,k$_O4SDK!$,k5d!$,k/DL!$,k2DM!$,kAd!$,k6DN!#vf$DO!#yM$DP!w3:MQDO!vzKDLQDN!$,kMd!tp/!wF-dO!$,kqGO4SDQQDPQ!$'--AcQ!$&4fQ!$&/'AfQ1[!$&2$Q2`O3e!$&3=Ag!sR'aQ2a!sR,!$&76Ah!sR'bQ2b!sR&!$%u9DR!#SC>h!$%Y1h!x{%S!$%Y\c!#4d&TO1SDU!t++QDT!t&%V!$%Y7i!~{%WO1SDX!s[-W!s[%Y!#U&~!#U&If2QBZQB?eSDZO1SD!#xF%!s3%!#xF%!s3%!#xF%Q10!#TO&!#TJ+mQ10f!uJ$^!#S$`KQCMQC8!#Rh&D_!#P8B!#pGUg03kSSD`!99]$03SDaQ!#mV+GO2SDbQ15!98J$3SDcO2QC9QCK!td+d!#pg:3O6SDe!#R`-!tm9DdQD_O7O8O8QCUQ!#j^%CXQ1[!#ja$Y;f0f2O2QCWO3dQCYO4SD!#jN%!s+$!#RU4VSDg!#hD&xf!#t=$!#gp&yQ;VO1SDhf1O2f!$rt&JQDh!s3%xf2!sV$!#Qk3!#QS&VSDif0!$Tp';VO2SDj!$el$Vf^O!#ao$!#Pf~!#Pf~!#Pf=p+03Cp$1Af1f0O6i2{1H!w5${!#JI$p+068g03l6SDk!$z'&!#IC7VO4SDl!sC7!9F%%DmO3SDn!ww$!+z37!9J{'Do!+zU;!t5%pO1SDqO2SDrp+067O3g03lQSDsQDnQ!s;+p+065OGQ@c!$iL-!$W9%2O6i2|4Hneg!ua$|f0O1Q@_g03llSDt!#M6+!$p]2!$X#+dp!$XT,!$W=,Q@hQ1\Q4G!9R~%!s/+1[Q1\f2!#RH+W!#RH3!#G9,!#RH'f1!$Xo$!#G<7!#RB%L!#G7%Kp!#RBE!#G\2!#RB$!9Ok%g03nCO2SDup!#Pu$qp+06Z!#RO+O3i2}3a2!$nQ$}O2i2~3a1!s5%~O2i303m!$no$3!u-$Ap!#WY/!#UG'Cs!s+$tQ1R!vNJZ!vN4!$[J,!vN4!#Js7!vN&O!vN&N!vNG!$[L2!vN%IQ!vA%H!vA&]!vA/!v:'!v3'SDv!v/%SDwf0!sF&zg03o[!#T9/!#T4$!#SiTCxQCyQCzQ!#R=/C|Q!#Qa&C~Q!#Q,&D1QD2Q!#P9=!#P4&!#Oj&!#Ob&!#OH/!#O-$!#O%~p+04ef<f6Q!#Kk$!#I6$!#H{$!#Hh$!#HU$!#HB$!#DK-!#AxDDSQDUQDVQDXQ!#@9~!#@9KQD[QBOQD\QBIQ!#?u>!#?kb8!#>,1x!#?kYDe!#@|FDc!t7+y!#>xExQDy!#>x+!#>RDz!#>R&J!,}#&D{Q1~f2Q1xf!+kM/!sG$!#>M'!s?%!#>M<|f!sz$Dh!$l/&D}!#>M~!#>M~!#>MROt!#>K$!#>F-Q1IQ!9b]%p+06\Q1Zp!#;:'O2SD~!#7gIX!#7g3!#[O,!#7g3!#3O7!#7g%M!#3E%L!#7gF!#7]$p!#3o'!#7g$G!#7g%F!#7g%[!#7g>!#7d$f0O5g041:SE0!#\%+!v,&!$n]$O2SE1!v,JY!v,4!$o5,!v,4!#6[7!v,&N!v,&M!v,G!#:i,p+06I!v,%H!v,&G!v,&\!v,F!y@$!uW$\!s%$~QDwf0O1!yD/^!v=&!$qy$O2!u}&0O2SE2f2O!1U\&z!0^p%!sp+v!sl/_!sl&!#:>$O2SE3QE2f3!se,!%0T@!$uGMZ!%1X$\Q2[f!%B]%!t_$!x?F\!x?4!#DF-!x?3!#<'7!x?&Q!x?&P!x?G!#<Q2!x?%K!x?&J!x?&_!x??!w2/a!w2&`!s\$O2QE2f5O5!#6H$!u|;3!u|,]!u|4!$w`,!u|4!#g17!u|&R!u|&Q!u|G!#?T2!u|%L!u|&K!u|&`!u|Kb!u|&a!s\$!zv+1O2SE4f6O5!z/l^!z/%`Q2[f!-5B$!w';5!w',_!w'4!#CA%!zE%!w'2!${r6U!w'&T!w'&S!w'G!#4-2!w'%N!w'&M!w'&b!w'@!uT;6!uT,`!uT4_p!uY+!uT4!$~M7!uT&U!uT&T!uTG!#6a2!uT%O!uT&N!uT&c!uT=!yW/f!yW&ep+06d!yW+5O2SE5f:!yWnb!yW%dQ2[f;O:!#@`$f0!w%68!w%,b!w%4!{P%p!ys%!w%2!%&Z7!w%&W!w%&V!w%G!#5F2!w%%Q!w%&P!w%&e!w%7!uC39!uC,c!uC4bp!uH+!uC,2!uC%!%+|7!uC&X!uC&W!uCG!#4e2!uC%R!uC&Q!uC&f!uC5!y>/j!y>&ip+06h!y>+9O2SE6f>!y>nf!y>%hQ2[f?!y>1!tB%;!vp,e!vp4dp+06cp!yQ%!vp'4!vp%!}T-p!vz+!vp&Z!vp&Y!vpG!#4R2!vp%T!vp&S!vp&h!vp/Q4D!$+n/f!u04!}8%p!y>%!u0'5f!t?$!{V%p!#6>2!u0$[!u0&Z!u0G!#4-2!u0%U!u0&T!u0&i!$+h,E7!u-$!xx,n!xx&!tK$l!#<g$B!xnnj!xn%lQ2[fC!xn'i313ms1pB013!#C?/m!t\&lp+06kO2SE8!y=%QE7O2fAO5!%W&+!$#7;!'rE%uO3O1SE9g009FSE!$kR$Kp+071!9n2AE;!#vJ$p+070!#v82E<!#v81SE=!#zk:oO2O2SE>!#}x_j!#p:%E?O2SE!%\_&mQE>O1SEA!#}x+E?O1SEBO2SECO2SED!#wC8E>QE!%'3&EAO2QE@QEC!#}xSE?QEB!sm'B!#}x+MO4SEEQED!v3:70!v3%F!#}x'7!vc$G!uO,FO1SEH!#}x-71!w0%IO2SEJ!uN:FQEH!t_'HO2QEGQEI!#}xU71!tC,!#yX-!tS%!u^'dO4SEKQEJ!#}u2UO4SEL!#}u5gO4SEM!#}u5lO4SEN!#}u461O4SEO!#}u476!#}u/EP!zc4Q!#}u@76!#}u6ER!#}u$ES!#}u$ET!w0:QQES!vwKEPQER!#}uL76!tp/!wC-6!#}urYO4SEUQET!#`PF7:!#{J07:!vP%V!#{J[75!~6'WO1SE!#zm,!s7%YO2SEZ!#{M67;!|P%[O1SE\!s^-!s7$]O2SE^!#b=~!#b=^!$_vD!$Qc+h!$Q42E_!$Q48!$Pz%!$r<'q!$P5-SE`O4SEa!$Ps8t!sQ1bf7QBvO4f3!$r54nO4SEcO4O4SEd!#d?B!#|5:!$q4<!$pq<!$pV<4Q!$mG+!$mEfE!-oX$EeO2SEfQC9Q!$mH-1fO2SEgQCEO3!#e9&Eh!tFaHQC9QEf!su+i!$Rlo>O3QCL!$lw/!$ke%2SEj!$lwhQ!$lr+6Q1EQCNO1SEkO1SEl!$le+Em!$leI!u2+LO3SEn!v=$!$W/'EoO8SEp!$T,&!#i#E!$T&A!s+$V!s+$W!s+$X!s+$Y!s+$!$j^\!$j:+Q1Jf5Q24f4!$TY&EqQ!$TY$6O2SErQ!$j5,!$j1%f5O2QCp!s@%!$j-$!$Tm+SEs!$Tjd!#k:$!s+$!$j25f0QA^!$j/0!#5q$!$iz=!$jQ/+07U!$j/$ep!#M{%78!$j/&!wi$!#l8~!#l8~!#l8=QCdQE=!x=&!#;j$0O1!#?7%t!$f]<QE<QEt!#>_M0!t+-!#>_-0!~5%u!#>DLQ!#E~$!#CL$!#C9$!#B~$!#Bk$!#BX$!#>aPEVQEXQEZQE\Q!#<t~!#<t]!}}9!#<e'Cf!#<e3v!#<e1!#<;:!#;x/5QBu!$fx=3Q!#<:$!#yPCk!#8`oj!#8`,!#8PK!#;'D!#:V,!#7E$SEw!#7Hh!wt9!$dI-1f!|q$xf2!$dL%CnQCoQ!#5~0SEy!#6%Xf!%Vt2!$cg1!$d/$+07TO1!$ch&!#5L%!#5G$<!uh$!$ch~!$ch~!$ch?O4i322_HpB0132QE9Q1~QE;QE!-lX'g042QSEzp+071p+070p+06op+06np!#Yl'p+06kp+06j!#8}&6hp+06gp+06f!vp$f7f3p!#bA0p!#^B:p!#hm:fC!#5H~!#5H~!#5H`!#K>H!%?3'QBw!#4D'CT!#BC~012ZQ!%&`h!#?W~!#?W~!#?W`1Np!#`20!%#?0!#?h$!%#?=!#?3/!#>y-!#>d~!#>d~!#>d~10Q!$~>,!$|j,!$xT$!#;-a!$vMMT!$vM-!#9c/!$vM~!$vM~!$vME!$3f8f!$Ct7!zq~!zq~!zqdDzQD|f0Q!$;@&hfp!$;@~!$;@~!$;@G6IO[i334Hbu!tg$33i343HA!#pg$4f<!$;[1}f1f0O2i351xn2011!&%U$121135000!sQ-~!sQ%!sL=!sF'10!sF,!s/%!sl,31!sl=i361!vf$36i374HA1x!sY$7i382c!u8%8OCi394Hpos!s6$9f0O1i3:1bn200213:!sy$02!t+$!s'$i3;2!%9w$3;!s+$:!vL$E!&?zKQ3`!&Di$!|w$Q1uO4SE{O7SE|g0447SE}!&<iO!9COAE|p+06S!$T@%<O:eO>i3<3Ek!vf$3<!$:9$sQ@QO1Q4DQ;fg045OSE~Q;f!&Ck?;f!&@6'@IO2SF0g045oSF1f0O1g046MSF2!&D7ORO7!&1PG@I!ve0R!ve$!&?m2p+06T!&B6%=!&/g$3:!#vH:VO2O2SF3!&+eWVO6O2SF4O2SF5!#sm'F3O1SF6!#v>+F4O1SF7O2SF8O2SF9!#WV8F3QF6!#Vx%F6O2QF5QF8!#v>SF4QF!%}B&F7!#s^+4O4QF9!u~;W!u~%:!$u5+XO2SF!$w^+F:O1SF<!#v;-6XO1O2SF=O2SF>!uK::QF!$w]&F<O2QF;QF=!$u5VX!tC,!$pm/X!#v;-KO4QF>!#v82<O4!#v55NO4!#v25SO4!$t~5XO4!$t{5]!#9s,2SF?!#v+2F@!$t{A]!#v+6FA!#]s$FB!#v+$FC!vy:@QFB!vhKF?QFA!$t{M!&0#-A3!tp,Q!#uuc@O4QFC!$WDGa!$r>1a!vb$!$r;[\!#uo%FD!%ss-FD!s|/!{{0b!{{%E!sU0E!sU'!#@6~!#@6Eg047aSFF!%l4'FG!$-B+;_!&^F01bQ1KQ;YQ;_g048BSFH!s^'O2QBU!&[v+SFIg048_SFJ!sH%Q@uQBXg049FO2SFK!%o'&_O2eO3SFLQ1~QBVQ1xQBU!sx&SFMg049lSFNg04:HSFO!tu,PeSFQQFPQFF!%t@'FR!&b&,8!&Sj$FSO1SFT!u8'T!u8&28QFH!s_,UO2Q2!/B~,SFVQFJ!sF%Q!t|+!sR%W!u#$X!u#$;Q1xQ2<!s@$O2SFYQFNQFO!t#,ZeSF[QFZf0QBCQBBf9f0f1!$@k%IQBBQB!#]m$ISF\f:QDZO1QBOf3!sU&>!sU4L!sU']f?!sU&If6!sU&C!sU4F!sU'^fD!sU&@Q!$^DVg04;bSF_!#clUKg04<FSF`!$wR,FaO6SFb!$^jZx!$^jGaQ10Q!$wE%1O1!#xg+FcO7SFd!$^}B!#v[F!$a/'FeQFc!$_RF!zG$[Q10!$vu$3g04<mSFf!z9%!$_C+1O2SFg!$__$!&n@$SFh!sE$x!$_b/!sB%!#do4f!&XY97AO4f`fgO!%Yg$!#KD-bi3=2zhpB213!#Qd$!#K2$a!s8-!#KP$`!s8%!t]+!t9:7O4SF!+L=%F!+L=&ei3>2H4!sh$>i3?2H!tX$3?i3@2H2!s2$@i3A2H1!s2$Ai3B2H!#G^$B!tL${!s+$!#[e~!#[e~12y!vV,@!'ZD%@!,yM&g04=JSFj!$>;6Rp+01KO5!#4}&!&lT7RO4Q1KQ@!0,&96RO4SFkO2O3!#CN:X!z'%l!$=p_S!#;o&mO2SFn!#D2+lO1SFo!#FX,mO1SFpO2SFqO2SFr!#@89lQF!&K-&FoO2QFnQFq!#FXTmQF!&Ka&F!&Ka,6O4QF!&K^;Y!v0%s!#FX+ZO2SFt!uL,sO1SFu!#FX/Z!#Bh$vO2SFw!uK:sQFu!t\'uO2QFtQFv!#FXVZ!tC,!#FX/Z!#FX-MO4QFw!#FX2>!#FX7P!#FX7U!#FX7Z!#FX7_!#FX0x!#FX3y!#FXA_!#FX7z!#FX%{!#FX%|!vy:yQF{!#FXKxQFz!#FXM!%@u-DF!#FXnBO4QF|!#FXGc!#FX1c!#FX`^!}g'}!#F%/}!#FX;d!{{%~!sU0~!#FX~!#FXM!#g[J1!%gh2g04>fSG0!s1%?!#=E$!&`?%2SG1QBcO3SG2!%h+0dO2SG3!s:1aQ4b!s[%4QBfO3SG5O3SG6!%hH3!%hEJmQ10f8O2SG7f8!$=p,G8!s5/!s202!$%578!$%5$!sj09!%hy:t!sN1:!t-03!t$5!s6%pf4!s\/;O4!$&/G!$=^E;O2SG<QF`QEn!$%Zv!tiWG<!$<t+2IO2SG=!tiKm!tGa=!$+[8Eo!%i?+!$'pfi3C4__x8pB013CQ!|Y;!#FV$7Q1K!#KP$SG>O3QEqQErQ1Jf:f!'>P%1uf:O2SG?!s<%!-dV%1K!%iB$SG@f8O!%iIqpB113Cf!#Al977O4Q1bQ1w!#r0'1zQFi!%;A;77O4O1fTp!$p,&Rp!$_y$!%1u$2HUO>!w'$!#z{~!#z{~!#z{>!#=>%!%>T:!/CR$!#ET8SO4O2Q1zO2Q!%=lD@IQ!#g'QT!$_x$V!#f9%!%:,/[!$c\/R!$c\3!$~D/!%iL,!&n87p!%%3'!$cb%G!$cb%F!$cbF!%8t$p!&p/'!$cb$A!%iL%@!$cb%U!$el,2!%%9E!%>o&4@0SGAO2SGB!%n>Fc!$nR&!${=2p!%n81Q1k!uSG!%n6;!tl&AJSGCO2SG!uw%!%nF4!%%U:p!%an%6:p+068Q!%p~4S!uf4!%?Q/!xC-!ub8p!xH+!ul&H!xC&G!unG!&sZ,p+06C!un%B!xC&A!u^&V!%p~0!%BZ%@gQ!%BZMQ!xG6!%1o5c!%1oJ!xGJ!%1m:!x7%!%1mGSGE!x:%SGF!%BV-4Be!~k,!%BVV!&y_%D!3juQ6V!'&r?V!'&r;V!'&r$7p+033!%nv9V!'&r;!sd%2o!%np9V!'&I;!s_&!3:u@6V!'&+1C!'&+:C!'&+&?!%EN2!$<\%!%n\&Dp!'/>$;QDqp+02W!%n79!tn&Sp+02!4yG9!uT%\!sd=!%F9Lp!&~G,jp!&~G/!&~#5p!|4&4cf:f|!&5ZS!#NK@!&5Z~!&5Z\!%FCl!#dQ9FeQ!%\q/Fb!%DYH!$@8&~Q;wf1O!$}:$0f!$u0$SGGQ!#d>&!#Cm3Vf0Q1!1EH97:O4SGHQ4|O2QGHfX!#cj5!#Bb~!#Bb~!#Bb2!z}~!z}~!z}b!zzY!#lX,Fd!#keG~QD{!%c_$!'ZZ%Fh!#jy1GHf`O!&E:$!%K@~!%K@~!%K@AAOv!%K@CZ!%$a%!#H6$!#E{H!#@J5!&2n5!#@J'!&2hB!#@JI!&2f:!#@J$!&2f5!%K9>Q!%K4,[!uy&!u~%!uy\!%bG5!uy+!%bGB!uyJ!%bE:!uy%!%b87!uy:!%K,4GF!%K,2\QD~Q!%Jo?GE!sV/]QE1!%J`K!#P#TX!#P#$ZQ@P!%JcN!wq7!%cj5!wq+!#@I7!wq&O!wqM!%ch:!wq%!%chG!%Nk0!%N\$!%JSJ!ul7!%?M/!ul2!%bO7!ul&P!ulM!#C`2!ul%J!ul&I!ul&^!ulK`!}P&!$\6$O2Q!%JEB!ylU\!yl%^Q@P!%JHH!vx7!%NK5c!%NKJ!vxJ!%NI:!vx%!%NIH!uP;6!uP=!%?b/!uP2!%??2p!#5Q$!uP$S!uPM!#5r2!uP%M!uP&L!uP&a!%J@Hd!yH&!%B3$O2Q!%J6B!yHU`!yH%bQ@P!%J9H!vv7!%N:5c!%N:J!vvJ!#4r2!%N8&!vv%!%N8?!u?39!u?=!$ff,!u?,!%J3%!$fi7!u?&V!u?M!#4E2!u?%P!u?&O!u?&d!%J1@h!y/&!$i'$O2Q!%J#B!y/Ud!y/%fQ@P!%J&?!ve7!%Mr5c!%J$&!%MrB!veJ!%Mp:!ve%!%Mp7!%I~-!u+7!|t%p!}U%!u+'!%I|%!$le7!u+&Y!u+M!#3f2!u+%S!u+&R!u+&g!%Iz,GIQ!%Iz0l!xi&!$o&$!%IzE!xiUhO7SGJ!t-$Q@P!%J$+p!%Iy3k!t[&!$pZ$!#S=%\QGI!%Iv$p,5SKIPB!uK&bfEfCO4g04DD!t\$!tZ+!:L$;!:nH<!u]'@IQGCp,:skip_stac!#P`,!s0'cr!$%I,!$#nRgO2O6!vaSgO7Q2sQCvQ@I!t@PQ3a!$Tz$!9xi$O6i3D1r!w@$DSGK!vJ&2StQ1A!#5+&!s%8~g04EgSGLQ1!;`x~!s0$!;B\%p+073Q1bf:f9f7ODg04GESGMf9O!$CL$!yZ%!s+Di3E2a!z+%E!'7U,Ji3F1!$]3$F!s=&!v+3Cv!sz;g04HgSGN!v%~!v%2!{X$O@OHg04JB!}S=!|x+!'x>+4GQ!<`w'!s0/!#>['f0Q13!&Z&'!#JY$g04K[SGO!x^4Cl!:x@]f1O9SGP!}H'!u#$!#690!#6&&mp!#8>$!#5bG!:<X$!$}3&,2lo!|=&GKQ!wk~!wk5m!wk$f4f3f0ORg04M4SGQ!uq&Q4>!tj$!tt$g04NLSGRf0O1O6!#Q2+O5!w_$!;<3-f0O2SGS!:[g,71O!39#&!;&k$1!s@/!#4V+!;&|+!sj%TO!+6f,!:=l%!s@%U!:={,!t+-!;1--!sO%V!;1=,!sO-!$>T1!sR%WO2SGX!'SX%!%L601O2SGY!%O<-O2!;$95GYQGW!#6bSlO2O6!#5~Y3!#5~$SGZ!:hC-O2i3G3Σ!&8v$GO2i3H3cf!s5%!&?k$!%+y$DQ@PfCf0!#>P6!%aN5c!%+K&!%aNB!#>PI!%q/7p!#@e&i!|7'j!zF+mQE8fCp+05MQE:Q!#8-~!#8-56hQ1bp!#>0'Q1cODSG[QGM!s6$O1QE:g04OJ!td~!td%!yS,hO2SG\!tf4C!|G-!$Jw7!-[/%3SG]Q1!;o_7G\O4SG^!;VuDG\!tJ$O7SG_O2SG`O2QE:!;ve~!;ve,!uj+bQG\O!'tK$>!zn$cO3p+05EQ@u!s9%O2O4!yL$]QG`p+05=!s4$^QG_p+05Ap!1`W%4O4g04Pc!z=,!t0$!}WJG\O6SGa!|]%loQDk!;'O/!st'!sH'!;&tQ6nO2SGb!#M,%0QG!;Zk%!:p^B6mO2SGc!sS+!:lAA!sU%dO!:lD,GcO2SGe!$PU/GaO2SGfO2SGgO2SG!;&S'!}X$O3O!1hN%!|2/O2eg015V!uQ$4!<Ek'p-0f0Q;!:hR$0@X!+'n%mf2f1!wV$RH!#74+!s;%O!$9K%i3I1Bi3J1nn200!$xD%12013I13Ji3K3patpB013KO2!1W3%1W!s+$!<hP$Q24f0!#Gl/!$Y{$0121p,4Hstk!#:[%1KQ25Q2BO2p,8!sP$!$L_+SGi!sL/!sG/!<\I$!sY7j!sY1!tQ0!sV7k!t-8!%m3&!sV5lO2SG!x;$n!#<;$GiQGn!uo-Q1W!up4SGof0!sP'~QGjQGmQ!s:%!s1$1~QGkQGl!s:&!s1$!%ja9:!sv%p!yM&EWO2SGq!$Sp'GpO1SGr!$V>%EYO2SGsO2SGt!$On8GpQGr!$Rq%GrO2QGqQGs!%m$TWQEY!%kG&Y!$SY+XO4QGt!uB&E[!%lf+<O2SG!+mX%E]!$Uo-7<!w/%vO2SG!$Uo9E[QE]!t=']O2QGuQG!$UoV7<!tC,!%P`/!tS$!u<'oO4QG!$Uo3`!$Uo662!$Uo667!$Uo66<!$Uo67A!$Uo/G!$Uo3G!$UoA7A!$Uo6G!$Uo%G!$Uo%G!$Uo9GyQG!$UoKGxQG!$UoM7A!tp/!w4-AO!%lOqdO4QG!$U~G7E!$U~07!$t''!$U~W7@!#Dl$}O2SG!$UR/G~O!$V%97F!~2$H0!sU/H0O!$V%~!$V%n!'>b2dQG5O3SH1!$TwS!%V>+tO4f5!$TX0!s2+1!sU2!$Sl'n!sY/!$SWd!%V8$EQEj!%gm-2HO2SH2!%ghgK!%k-,LQCEO3SH3!t$hH!&S>0H4!sua!%ia,CiO!uswH2O!up4!sfMJ!va'!'`L$VO2SH!zB$6!x+$!t#&!$UIbQ!{_2!#>x&!%Yu'1Jf1Q24f2!%ih%Q!%ie$!~<$7!$U0%!$T|$!'UJ$5!4<v&!%jH$Q1Kf6!u4$!s>%!$U3^f!24k$!#@O0!#@#/!$Ds$lofUp!%WD%74!$@v&5HlenEO!%<0$!$1x~!$1x~!$1x=i3L3_H!%?Q$Li3M3Hs3!s3$M!%@E'!%@k9i3N3_H!#b,$N!sSC!sL$2!%A@6!sL'212{Q4>Q!:sN$!#Gp-!#Py$;f0!'xF%uO3SH8!#Gj$QFFQ1W!s?%!%'E+WQ!%'E/!sF%SH9O2Q2;!s6,!+nR-FJ!sn,W!#G`&uQH!,yf%H:!%'C%!sU%g04S_SH!sr+Q1x!%+y%2SH<!se$!s7$!se%JQH:!&tx/g04TFSH=!tA,S!u1&H9!uV$!sM,lSH>!sM6:Q1W!u2+H9!s:'0QFRQ!%,k,!uD%FY!sO'!=4%'Q!tt/2!,yz%!=4=$!tt+QH=!sl,!tH'FU!to-QH>!sH52<Q1T!vv,U!s:'0f5!%1U$Q!'w@%!;cj$FWeSH!3c{%!$<;&!sA%f=Q!s?'!wS$f!w{$@Q1xf8!sd'!#<o6g04URSHA!#<t%G!s@$G1QBdO3SHB!s='!$kL'e!sI,G4O3!s$%Q!sf+!'U@'!sL,3O!sc/!sZ&QB`QG5QBiO2SHC!tl$!#>/An!#=c-SHD!#=f+tf3!#=V-!$HCC!$@^9!%0TV!'#W$!w1$EQ!%0Z-O6SHF!#:0HEj!s`$J!$p&$V>SHGQ10QHE!$kb&!;RL$CL!#:/,!%1Y~QHE!t6'!#=AC!s=:!uqK!#<o$EjQH5O3!u|+Q!uw3!v~$HO3QCK!uzN!tHAL!wu0!$FI+a!#>&pFS!$N3'SHI!~S%f3!#6p'f5!''S$O!+r2,!%3e&!}k&!s\'Q1Kf5Q1VO2!sd,6!#?#$!sd,!t,$!+i@%HJQHJ!#>DZf4f;Q1Tf3f:f9f1f@p+06HO!'h7$[pB213Bi3O2H5!s2$Oi3P2!'f~$3Pi3Q2q!s2%Qi3R2H8!s2$Ri3S2H7!s2$Si3T2H6!s2$T!sh%!s+$>!s+$Di3U1q!s1$U!s+$?!s+$@!s+$Ap!%3y,SHK!#;M&p+06Gg04Vap!%p0/MO3g04X;!s<1N!#bs$5!#<'0~!;-x'!#ib%f!2UU&JQ24!#oR,6nO2!;-<-!sJ'Cf!+zV&JQ1K!#7C%SHLQ29O2QH!x@$O!#]j'QE:!t?,i!$p2%W!t@:m!t@1SHM!tC+!=Qg$HN!#]Z+!#;J&29O2SHO!#;O,!y0$PO2SHQO2SHRO2p+03TQE:QHMQHRp+03Q!s4$NQHQQ@iQGhQ!#[k%eO1SHSQ!%3''GfO1SHTO2SHUO2SHV!#Ur9eQHS!#Tg%HSO2QGgQHU!#[sSGfQHT!sm'T!%P$/SHWQHV!#^:/GbO2SHX!%2z+!vR$Y!#^0'HXO1SHZ!#\1-6oO1O2SH[O2SH\!uB9HXQHZ!tS'ZO2QHYQH[!%2zVo!tC,!%2z/o!#\1-bO4SH]QH\!#\42SO4SH^!%3$5eO4SH_!%3'5jO4SH`!%3-5oO4SHa!#\@54!#\@/Hb!#\@2Hc!#\@A4!#\@6Hd!#\@$He!#\@$Hf!w0:cQHe!vwKHbQHd!#\@M4!tp/!#\@,4!#\@rWO4SHgQHf!#\CG8!#\C18!vP%h!#\F\!#z4$HiO2SHjO1SHk!t/+QHj!t,%l!#\L7!wb$mO2SHnO1SH!+IK,H!+IK$Hp!#\U~!#\Ub!'Ew3!#DZ$mQ10!#S_$qf1!#D~-r!#[;fK!#VH&!26W<;xO!26P2HsO1SHtO2O3SHuQC9QH!#WzP!s[&6!#AQ+!#@JE!|0'!#:G%HtO2Q24f1!#W&,1Kf1!s?%1Kf2!#Xn%v!#V_,!#?%'f0!#Um&p+06SO!$gH~!$gH~!$gHDHNeQE:QHOQHPQ!#9m$!#7G$!#74$!#6y$!#6f$!#6S$!~\QHhQHkQHlQHoQ!|o~!|oc!'6nr!|M'HE!#db%!|UC!s%hHs!}B3!s$SSHwO2SHx!#baP!&>`0!#bP$y!ur+!st+!$jsGJQHLQHw!#<k,f1!}`&z!#Wc%w!}h1!}b%!'%'$!su$!}]~!}]~!}]BOeQHK!#l=$O4!#JB&g04YV!#Gx+p!$-0$!$+O$O5e!$#z1f0g04ZkSH{!#Im-!#I3'!sS%!sC'!=H'%H|!#6S&Wf0O2SH}!sT&!#31~!#31~!#31c!#345!#<[ER!#;@IyQ!+EJ/H~!#;CQ!%AH%I!|X%zf2O2SI1!#;#7H|Q1Tp,6HceilE!#;%~!#;%~!#;%F{!#Q'-g04\@!{J,!|G'4iO4O6!#hR-2{Q2}Q2{Q!+o4,f0!#Gu+fkO2QAVO2i3V1lpB013V!&<@$Q1OQAT!sN/SI!sQ%!#5'%AW!#HX,f!+iE$I3Q!+g7'!#J`8I2QI3!#J`J!+oQ$AZ!t4,!tA2QAG!+oO0A[O<!~5~!~5~!~5c!&FS>!&Ti3!#|c0!+]f5!s6%v!+;o0!%RV3!&jG$!#H~'I!%RD,q!&jJ%!#f{G!&jDS!#a|A!+;n-1EQEkO1SI5!z`%!#H_&QC2!&jNd!#>m&I6!&VJ~!#}}bI5!&hP+I!%RX8!&LMq!&gODQ1Jf1f6!+<|$!#3Z$Exf3O2Q!&WIZ!s+$!&fL%f0QA!~E$AA!&Di-!+{U'!#3K1WfKfLp!$f#&g!&Dt%!%QL~!%QL~!%QLCO4QGdp+051O6!#6'~!#6'~!#6'f!&o<E!s%$!$5'2!%c;$jO2SI8!#va+G6!#vB$!$5>Qnf9!$4~,9!$5>0!sO/pf9!%bk$9!#7U13!#Y8%9O2SI9!#7O7!s+&t!t:3!sn09QG7!sb$9!#w`O!&zMU!s@;@!s@<!'w~8>O6SI:!s[R?O6!&$U[!#9N'gO2SI;!#9A'!t89@O6!+kN+!#9ab!&|p-!+gF$8O1!#:q$<!+hu+!+Njw!#;a]!s+%>QCKO3QI;!#;l%f!#;lJ!%fq`!'$J$I<!#U_3R!%fq-!#;Cj3Ci3W4__x9!s4$W!#;W/B!&`~2i3X4__p6!sR$X!#4>P!+h0-f;Q1~f<Q1~f=Q1~QH@f>O!$c2,Q!;}i$6f8!+#H%!%h1&!#W>%;f4O2f<!#<v$!$:5%!&Du$f:!s/'7f8O2SI=!#zV=!#zhO!#=L23C!s+$W!#=X-!s+$!&|~/!sJ$X!&dS%a!&dV<+07SQ1bQ3!'Bo0!#>C'!$j?,Q!$j?-fKp+05I!#>E,!';h$!$;L$4HcrEOF!y/$!#Pn~!#Pn~!#Pn?!#XY~!#XY~!#XYe!s%;!#>61!#>'-H1!#>'Q!#<R%:!#=d+:!#<T-!%yu9:QG7O4!sQ2!$MKGmQ10f:O2SI>!sg1!tQ,u!s~23!tz;!s6&4!s6&I9!s_1!#OKH!&}Xn!$N;$JO2SI?!&}^%j!'7E26!>I#$I@O1SIAO2SIB!#;bJ!$6LB9!tV016Q!t3%CO2SIDQI?O3!#Ol~!#Ol1!#;ja!u@%IDQIB!#Qy:!%{h0!#;ul!#;m$i3Y5__x1!$Gm$YQ!}IA!$A=$9!#jx-9f2O2f:!$M?$Q1Jf2Q1Kf7!5DS&Jf7Q24f6!'9/&IEQ!$NH$8O2SIF!#;9%<!#v[';!#;S+!s6$!#;C%Gf9O2!#;G~!#;G&3Y!&og'+07RO1Q1bQA9Q@~!#:`&g04]X!$%<2@m!#~l4QO2O2O1f>fMfR!#R=2p,4HlvE!&xg~!&xg~!&xgDf1OgQ@I!-+3'!%/&`Q!%-}8!%->La!%->O!'+P&,!%->~!%->@n!%->/Q!%-97oQ!%-4@!%-$02!%-$;2!%-$1!%,t0!%,h02!%,h0!%,\0!sC,NQ!%,E9!~c$H!%,ECIH!%,EVmO2O6Q!%+_2p!%+X%!-/Uh3O7f2Q2[f1!%A5+112G!s+$Hf0!{U~!{UMd!{UQ3!w`$!{U~!{UC71!{U$!&no'f5f4O4SII!{e>72!{eP5!{e<5!{eN5!{e?5!{eE5O2SIJ!{eEJ!{eV70!%6+\!w@,4f3O!3^0$6!|U:!{9~!{9>e!{9Q4!{>%!{9~!{9C2!{926f5O4f4!{6=3!{652!{6=6!{6<6!{6N6!{6?6!{6E6O2SIK!{6EK!{6W1!{6^II!{&=!#8WgQIIO7f3Q2[f!<}N$!{p~!{p1g!{pQ6p+075!{p~!{pD4!{p28f7O4SILf6!{s=5!{s54!{s=8!{s<8!{sN8!{s?8!{sE8O2SIM!{sEMQGWQHi!#7Pb7f6!#7P8!z?/1!z?L!%Or]2O9!z{Kh!z{Q7!{$%!z{~!z{C5!z{29f8O4SINf7!z{02!z{/6!z{55!%Ou61O2!{+/9!{+<9O!%Or81!x]+!%Oo/!s~$>!s~6!%Ol/!sL$~!sL6!%Oi21O2SI!=t-%Hn!{DBHmQIO!#89S4!#89^L!{k5!#81iNO7f7Q2[f!=1g$!|c'3!|c~!|c+4!|cMj!|cQ9p!'Pi$!|c~!|cB7!|c2;f:O4SIPf9!|c04!|c/8!|c57!|c74!|c1<!|c<<!|c:4!|c94!|c1<!|c94!|c1<!|c<4O2SI!=v7&!#9@2<O2SIR!#9@DRQIQ!|zT7!|z_P!|z6!wI45!wI1=!wI<=!wI:5!wI95!wI1=!wI95!wI1=!wI<5O2SIS!wI:=O2SIT!wIETQIS!wIT8!#Nhf<f;!#>>4!#5Oh!t2+=f<O4O7f;Q2[f:!-`B&!xY-7!xY1?!xY<@!xY:8!xY98!xY1@!xY98!xY1@!xY<8O2SIU!xY:@O2SIV!xYEVQIU!xYT;!xYg?f>!xY6!w,7A!w,:9!w,99!w,1A!w,99!w,1A!w,<9O2SIW!w,:AO2SIX!w,EXQI!#P:T<!w,g@f?!w,3!|^rAf@!|^$?Q!?=Y'!x14C!x1:;!x19<!x11D!x19<!x11D!x1<<O2SIY!x1:DO2SIZ!x1EZQIY!x1T?!x1gCfB!x14!vQ4=!vQ1E!vQ9=!vQ1E!vQ<=O2SI[!vQ:EO2SI\!vQE\QI[QG}!uvcDfC!uv1!{#rEfD!{#$CQ!?DG'!vz1?!vz1G!vz9@!vz1H!vz<@O2SI]!vz:HO2SI^!vzE^QI]!zMTC!zMgGfF!wU2!v%4A!v%1I!v%<AO2SI_!v%:IO2SI`!v%E`QI_!v%TD!v%gHfG!v%/!zVrIfH!zV$GQ!?Jd'!w,1C!w,1K!w,<DO2SIa!w,:LO2SIb!w,EbQIa!w,TG!w,gKfJ!w,0!uY7EO2SIc!uY:MO2SId!uYEdQIc!uYTH!uYgLfK!uY,!y^rMfL!y^$KQ!?P1'!v]4G!~#%!vZ6OO2!vWD!sU-PO2!s{+HO2!vlTK!vlgOfN!vl-!&[8%fI!#X1~!#X1&J!#X1K7@!#X1POp+07N!#X1~!#X1BM!#X11QfPO4fO!#X-/J!#X--N!#X-4MfE!&\n1!wOzK!wOMA!wOQP!wT%!wO~!wOCN!wO2RfQO4SIefP!wR0K!wR/O!wR-SIf!wU&0O!&E{'fJ!|-0E2fN!&a6;If!s\+K!s\3O!,+vJ!#c9KeO7fPQ2[fO!&a4,!yJwM!yJMC!yJQRp+07Q!yJ~!yJDP!yJ2TfSO4fR!yG0M!yG/Q!yG-!x\+M!x\3Q!&bv&!wVwN!wVMD!wVQS!w[%!wV~!wVCQ!wV2UfTO4fSf1!wV-N!wV/RQGRf1!wV2N!wV14fR!+u:B!#>}SVfUO4O7fTQ2[fS!/Rb&!xZtP!xZMF!xZQUp+07T!xZ~!xZDS!xZ2WfVO4fUf3!xZ-P!xZ/TQGRf3!xZ'!w4vQ!w4MG!w4QV!w9%!w4~!w4CT!w42XfWO4fVf4!w4-Q!w4/UQGRf4O1O6!|f+R!|f15fV!|ftZfYO4SIgO7fXQ!?iz$!$As$f0!x^uS!x^MI!x^QXp+07W!x^~!x^DV!x^%IgfXf6!xR-T!xR/XQGRf7!xR0U!#J-0!&l$$O2fYO5!&p@5!s/~!s/A!s%$4GQ1HQ1H!s/$A!s%$!#Yk$\fK!&e}8!@0{&cQ1j!;xu':f9f8f7!xX&^!xXI!8u+$f3OOf2g04^nQGBO1SIhf1Q1qf0!&g_/1~Q1}f1!$8A$!zo^hp,1cfmf0!#OrbofnO4SIi!#Ou$!&Gm0!?^p3+07mf!v:$lf0Q1`!?PW&g04`BSIjQ1RQCv!sF&O4!{N~!{N6kQ1bQIifmf0f>O!0fp%O2O2i3Z2m!&T]$ZO2i3[3f!/Vp$3[O2i3\2F!s4%\O2i3]2t!$rB$]O2i3^2t5!s4$^O2i3_2t4!s4$_O2i3`2t!&#^$`O2i3a2a7!s4$aO2i3b2a!sl%bO2i3c2a!sl%cO2i3d2a!sl%dO2i3e2a!sl%eO2i3f2a!#Op$fO2i3g2a!&$u$g!#P-%EO2i3h2t!s4%hO2i3i2t!sJ%iO2i3j2t!$_~$j!#74q^f]O4O7f\Q!?xr%2Q!~\~!~\mM!~\\`!~\UQ!~R~RTfj!~R$o!~ReqfpO4SIk!~RKofop+07n!~R0Q!~M/n!~M~!~M:m!~M$kfo!~M3!{f$Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&eO!}V+!s-$!}P-!s-$h!s-&i!',,74!|+~!|+WN!|+:B!|+Da!|+~!|+Yk!|+$p!|+erfqO4SIl!|+J80fp!|3%!|+<o!|+~!|+:n!|+$lfp!|+~!|+^!#:<qbfaO4O7f`Q!@2u'!},~!},dP!},:D!},Dc!},~!},Ym!},$r!},etfsO4SIm!},K2frp+081!},<81!},~!},980!},$mfr!},~!},X!{s~!{sbQ!{s:EfA!{sBd!{s~!{sYn!{s$s!{seuftO4SIn!{sK3fs!{z%!{s<2!{s~!{s:1!{s$nfs!{s~!{sV!#9rqffeO4O7fdQ!@DV'!|t~!|t[S!|t:GfC!|tBf!|t~!|tYp!|t$u!|tewfvO4SIo!|tK5fup+084!|t=4!|t~!|t:3!|t$ofu!|t~!|tP!{b~!{bYT!{b:HfDf@!{b@g!{b~!{bYq!{b$v!{bexfwO4SIp!{bK6f!{G$5!{b=5!{b~!{b:4!{b$pfv!{b~!{bN!#9PqjfiO4O7fhQ!@Um'!|c~!|cRV!|c:!<g+$!|c?i!|c~!|cYs!|c$x!|cezfyO4SIq!|cK8fxp+087!|c=7!|c~!|c:6!|c$qfx!|c~!|cH!{Q~!{QPW!{Q:KfGfC!{Q&?!{Q8j!{Q~!{QYt!{Q$y!{Qe{fzO4SIr!{QK9fy!{X%!{Q<8!{Q~!{Q:7!{Q$rfyf0f?!{Q~!{QB!#9-qnfmO4O7flQ!@f\'!|R~!|RIY!|R:MfIfE!|R&A!|R8l!|R~!|RYv!|R${!|Re}f|O4SIs!|RK;f{p+08:!|R=:!|R~!|R:9!|R$sf{f0fA!|R~!|R<!{@~!{@GZ!{@:NfJfF!{@&!<KN&!{@1m!{@~!{@Yw!{@$|!{@e~f}O4SIt!{@K<f|!{G%!{@<;!{@~!{@::!{@$tf|f0fB!{@~!{@:!$ODilO7fpQ!@vu'!|5~!|5@!'uD9!7<?$!|5&!<Bp&!|51o!|5~!|5Yy!|5$~!|5dp+01Ap+01@O4SIu!|;K>f~p+08=!|;==!|;~!|;:<!|;$uf~f0fD!|;~!|;4!{5~!{5>]!{5:QfMfI!{5&!<:P&!{5080!{5~!{5Yz!yo&1@!{8hB!{=$O4SIv!{8K?!tL$!{B%!{;<>!{;~!{;:=!{;$v!v:&fE!{>~!{>2!#J1qvfuO4O7ftQ2[fs!#8Wv!|?C_!|?:SfOfK!|?&!96z&!|?12!|?~!|?Y|!|?'B!|?hDp+01CO4SIw!|?KA!|w'8@!|?=@!|?~!|?:?!|?$w!v:&fG!|?~!|?+!{,~!{,5`!{,:TfPfL!{,&!9/t&!{,13!{,~!{,Y}!{,'C!{,hE!{2$O4SIx!{,KB!tL$!{7$!{,=A!{,~!{,:@!{,$x!v:&fH!{,~!{,&!#IciqO7fxQ2[fw!#82m!{zCb!{z:VfRfN!{z&!9$O'!{z05!{z~!{zX!#?n$!{}&E!{}hGp+01FO4SIy!{}KD!|]'8C!{}=C!{}~!{}:B!{}$y!v:&fJ!{}~2!zw~!zw+c!zw:WfSf!,-#%!8y=+!zw06!zw~!zw\A!zw'F!zwhH!z|$O4SIz!zwKEp!6KO%8D!zw=D!zw~!zw:C!zw$z!v:&fK!zw}!#7nitO7f|Q2[f{!#7nd!{lCe!{l:YfUf!0~1%!8qs+!{l08!{l~!{l\C!{l'H!{lh!AVH$O4SI{!{lKG!|L'8F!{l=F!{l~!{l:E!{l${!v:&fM!{lw!zf~f!zf:ZfVf!,;x%!8ja+f:!zf-9!zf~!zf\D!zf'I!zfhK!zk$O4SI|!zfKHp!A^c%8G!zf=G!zf~!zf:F!zf$|!v:&fN!zfu!#YTp!#3|$+01BO4O7p+01!@;o&@!#7d[!{sCh!{s:\fXf!+{,%!8cW+!<T:$!{s&;!{s~!{s\F!{s'K!{shMp!AW#$SI}!{sKJ!|S'8I!{s=I!{s~!{s:H!{s$}!v:&fP!{so!zUui!zU:]fYf!,F{%!8\E+f=f9!zU+<!zU~!zU\G!zU'L!zUhN!zZ$O4SI~!zUKK!tL$!z_$!zU=J!zU~!zU:I!zU$~!v:&fQ!zUm!#Ghiy!#70$!@E]&D!#70R!{PCk!{P:_f[f!,-;%!;Gr'!9yH%!{P&>!{P~!{P\I!{P'N!{PhPp+01OO4SJ0!{PKM!|0'8L!{P=L!{P~!{P:KQ1bQJ!}v%f0fS!{Pg!zDll!zD:`f\f!,2k%!8YW+!#>G$!zD&?!zD~!zD\J!zD'O!zDhQ!zI$O4SJ1!zDKNp!AiE%8M!zD=M!zD~!zD:L!zD$1!v:&fT!zDe!#6fi|!#6f$!@O7%1H!#6fI!{?Cn!{?:bf^f!,72%!;7@'!#OW%!{?&A!{?~!{?\L!{?'Q!{?hSp+01RO4SJ2!{?KP!{w'8O!{?=O!{?~!{?:N!{?$2!v:&fV!{?_!z3co!z3:cf_f!,;m%!;/+'!#=l%!z3&B!z3J7!z3~!z34M!z3'R!z3h!sz$SO4SJ3!z3KQp!Aq4%8P!z3=P!z3~!z3:O!z3$3!v:&fW!z3]!#VHtOp+01N!#VH&!7:~%1L!#6V@!{@Cq!{@:efaf!,@7%!8Ou+!#NZ$!{@&!%f7I!;#R$!{@~!{@0O!{@'T!{@hVp!Af$$SJ4!{@KS!{x'8R!{@=R!{@~!{@:Q!{@$4!v:&fY!{@W!yzZr!yz:ffbf!,Dr%!:vd'!#=K%!yz&E!yzJ:f6!yz~!yz2!B7h'U!yzhW!z#$O4SJ5!yzK!tU$U!z+$!yz=S!yz~!yz:R!yz$5!v:&fZ!yzU!#64hJ2!#5z$Q!#5z%P!#5z7!zuCt!zu:hfdf!,I&%!8V5+!$~2&!zu$!%k@I!:nx$!zu~!zu0R!zu'W!zuhYp!Ao6$SJ6!zuKV!{U'8U!zu=U!zu~!zu:T!zu$6!v:&f\!zuO!yiQu!yi:ifef!,Mg%!8VF+!#<^$!yi&H!yiJ!;=2$!yi~!yi/S!yi'X!yihZ!yn$O4SJ7!yiKW!tL$!ys$!yi=V!yi~!yi:U!yi$7!v:&f]!yiM!#5Xi5!#5X$U!#5X%T!#5X-!zdCw!zd:kfgf!,={%!8VG+!$zK&!zd$!-9$I!;U@%!zd~!zd/U!zd'Z!zdh\p!Asy$SJ8!zdKY!{D'8X!zd=X!zd~!zd:W!zd$8!v:&f_!zdG!yXHx!yX:lfhfd!yX&`!#<'0!yX&!,xmI!;'}'!yX~!yX,V!yX'[!yXh]!y]$O4SJ9!yXKZ!tL$!yb$!yX=Y!yX~!yX:X!yX$9!v:&f`!yXE!#Rvt[!z~$!#Rv&!29y%1X!#5H$!ze@z!ze:nfjff!ze&!:LW&!#Kc%!ze&!-AxI!;C{&!ze~!ze-X!ze']!zeh_p+01^O4SJ:!zeK\!{E'8[!ze=[!ze~!ze:Z!ze$:!v:&fb!ze?!yG?{!yG:ofkfg!yG&c!#;b0!yG&N!yGJ!:s&&Of3!yG~!yG&Y!yG'^!yGh`!yL$O4SJ;!yGK]p!B5_%8\!yG=\!yG~!yG:[!yG$;!v:&fc!yG=!#C6i:!#4l$]!#4l%\!#4l$!zB7}!zB:qfmfi!zB&!::y&!#Jf%!zB&!-']I!$0P&OOf5!zB~!zB&[!zB'`!zBhbp+01aO4SJ<!zBK_!zz'8^!zB=^!zB~!zB:]!zB$<!v:&fe!zB7!y66~!y6:rfnfj!y6&f!#:u0!y6&Q!y6J!:a$&Of6QIhf2!y6;2!y6g\!y6'a!y6h!sq$bO4SJ=!y6K`p!B=h%8_!y6=_!y6~!y6:^!y6$=!v:&ff!y65!#4Ji=!#4J$a!#4J%`!#4J$!z1,p+01A!z4:tfpfl!z4&!:%F&!#Il%!z4&!-2WI!$,~&OOf8QIhf4!z4;4!z4g^!z4'c!z4hep+01dO4SJ>!z4Kb!zl'8a!z4=a!z4~!z4:`!z4$>!v:&fh!z4/!y$0B!y$:ufqfm!y$&i!#:H0!y$&T!y$J!:Nu&Of9QIhf5Q1qf1!y$65!y$g_!y$'df1!y$ff!y,$O4SJ?!y$K!tL%!y2$f1!y$;bf1!y$~!y$8a!y$$?!v:&fi!y$,!#ORtg!vZ$!#OR&e!#4@%d!#4@$!z8'D!z8:wfsfo!z8&kfg!#Hx-!z8&!-9ZI!$'l&OOf;QIhf7Q1qf3!z80!-5^=fxftf!&T%%!9nk'!#5l%!tV&W!tVJ!:8f&Of<QIhf8Q1qf4!tV,SJ@Q1\!&Rv&!}i$!&Ry,8f!&fg'!-3v,1d!&b81p+01h!'J{%}f;!|Zg!{9'1jf7!|Zflp+01kO4SJA!|ZKip!8;A%8!x+$!|Z9hf7!|Z~!|Z8g!|Z$A!v:&fo!|Z'SJB!|]wm!v]$!|]'k!|]&jO:SJC!&]&$i3k3HC'pB113ki3l4Haft!s4$!+e:$0!yt/b!yt/eQGRQJ@!yu3c!&Ys4!|5:yfufq!|5&m!#8y0!|5&!-@ZI!:34'Of=QIhf9Q1qf5!}e-2p+01g!{J+:!{Jgd!{J'if6!{Jfk!w_%4SJD!{JKh!tL$!yl$f6!{J;gf6!{J~!{J8f!{J$D!v:&fn!#8~,!#3j+JBQJCf0Q1}f=!wUgh!wU'mf:!wUfop+01nO4SJE!wUKlp!}#&8kf:!wU;kf:!wU~!wU8j!wU$E!v:&fr!wU'!w:e!-0h&1nf;!w:e2!w?%O4SJF!w:Km!tL$!wD$f;!w:;lf;!w:~!w:8k!w:$F!v:&fs!w:%!#8-s21!vV$!#8-&o!#8-%!A|$$!xJak!w%&20f=!xJf2!t|$O!$;lJ9!uT+8of>!xG;of>!xG~!xG8nQ1b!uO03!uT$!/%X$1f>fv!xY&!uI51!u~'90f?!uI:90f?!uI~!uI8o!uI3!uB$3!uI%2f?fwOD!zzw5!t:$!zz&23!zz%!A}n$!vY33!te'92fA!vY;3fB!vY~!vY792!vY3!uA$6!vY%5fBfz!vY$!tw24fC!tw~!tw83!tw38!t|$!tw%6fCf{OD!xPu9!t8$!xP'7!xP&!'se$!v//6fE!v/~!v/86!v/3!BGo$!v/%9fFf~OD!&r}$aYSJGQ!-?i~!tk0!tf3<!tk$O4SJH!tp$fGp+01@!tl$!s%$!1`::+097O4SJIO1SJ!sK:!#7R+JHO3SJKO4SJLO1SJ!7|}%JMQ1KQJ!9$/997O4O2SJN!#[b-!1b\6QJKO!:,t9!sj$3!sc,3b!t`-!,[v$J!,\/&!tS5!#9c8=!vW$O4SJPO3!3M0%!#L\$Q1~QJO!/xa+!/=x798!sZ&O1!sP?!tJ9!BGG$O4SJQ!tJ+O1!+Sw-!w|'KQJ!9$O6!vJ$O2QJN!vr&JQ4IQJLO1!s-$IO1O2QGMfGO!3Wv/!#g1i!3RX$2;!}b&!'ol$!{f~!{f8JQ!x/$fIp+01B!{Q&[Q1>p+01Cg04c6SJR!yA,!wF/?!wK$O4SJSO3SJT!94W%g04dKSJU!x<&JT!w_$!s4-!/`\%!8vg-!-La5!|?-!t,$V!-Lm%g04deSJW!vF~!vF6!#BN$JVO2!z3$fJOC!}@+!~xA;O4SJXO1SJY!~xC!v{/@!w$$O4SJZO3SJ[O4SJ\O1SJ]!#35%]!{=$!8zh99;!#35$^!#35D[!#35;;!#35:Z!#35'_!#35QA!uQ$O4SJ`!#356_!#35B<!#35]B!tO$O4SJaO3SJb!#38B!8{h6!vM$O2QJ^!#38/\!#38%X!#38&K!#38w!-{C$2?!#38%>!-u=-!}j'EQ!}e/!w,$!9>~%!}H+!sD,!v#$c!}V0c!}VLJ!6`F&Q!}C~!}C?b!}C%@fM!}C,!u[5!xq/C!xv$O4SJdO3SJe!up0e!#4HU!sm$f!u~~!u~Gf!u~%AfNOC!#4AG?O4SJgO1SJh!#4AND!va$O4SJiO3SJjO4SJkO1SJ!5Ol%Jl!|F$!:Ug99?!#4A$m!#4ADj!#4A;?!#4A:i!#4A'n!#4AQE!uQ$O4SJo!#4A6n!#4AB@!#4A]F!tO$O4O3SJp!#4>B!:?e6!vJ$O2QJm!#4>/k!#4>%g!#4>&O!#4>wo!#4>$C!#4>%B!#4>,!#3s5oO3SJq!}%0q!#3sLp!|s~!|sGp!|s%DfQ!|s+!~}D!xY/G!x^$!xY%r!uB~!uBGr!uB%EfR!-hD%!#35@!~Q$sO1SJt!#35NH!um$O4SJ!}N$vO4SJwO1SJ!5OR%Jx!{=$!:%_99C!#35$y!#35Dv!#35;C!#35:u!#35'z!#35QI!uQ$O4SJ{O3SJ|!#384z!#38BD!#38]J!tR$!y]%}!#38B!/ZE6!vM$O2QJy!#38/w!#38%s!#38&S!#38w{!#38$G!#38%F!#@P1!~Y9|!|=~!|=G}!|=%HfU!|=%!-p5~!-p5+2IfV!tS,!x{8K!y$$!#fh$SJ~!Ch7;J~O4!-rsDJ~!yr%7!#?&GGO4SK0O1SK1!~sOL!u-$O4SK2O3SK3O4SK4O1SK!0^z%K5Q1KQK!/z]99G!~s$K6!~sDK3!~s<G!~s:K2!~s'K7!~sRM!uQ$O4SK8O3SK9!~s4K7!~sCH!~s^N!tR$!~s$K:!~sBK5!uL7K3!~s$K6!~s/K4!~s%K0!~s'W!~swK8!~s%K!~s&J!~s-!|y~!|y/KfX!|y,K9!CqjBQK:O2SK;!|dGK;!y2%!|d&!sy<!xG8O!xL$!~?&K<!t>H<!x{%7!}zF!}>$=O1SK>!}zOP!ti$O4SK?O3SK@O4SKAO1SK!2]_%KB!z#$!?w&99K!}z%C!}zE@!}z<K!}z;?!}z+D!}zRQ!uQ$O4SKEO3SKF!}z5D!}zCL!}z^R!tR$!}z%G!}zC!9w&6!vM$O2QKC!}z0A!}z&=!}z'[!}zxE!}z%O!}z&N!}z/!|T<FO2!{9G!sT&G!#<u$P!{AHNO4SKHO1SKI!{AOS!wQ$O4SKJO3SK!|/$LO1SK!#kk%KM!wF$!9oD99N!{A%!#kkDK!#kk<N!{A;J!{A+!#kkRT!uQ$O4SKPO3SKQO4SKR!{D3!#kqCO!{D^U!tU$O4SKSO3SKT!{GC!#kt7K!#kt$K!#kt/K!#kt%KH!{G'^!{G2!yCEOO4SKUO1SKV!yC:!vR%WO1SK!9Oz%KX!tw$!9cl99O!xx%Y!xxEQ!xx<O!xx;P!xx+Z!xx=!w'+!xR-Z!xRCP!xR^V!xW$!#4p$[!xOCXQKRO2QKY!x:0W!x:&U!x:'_!x:/!#4YiS!#4Y$!1%N%2!Dhh$!y8B!8vY$K\!y5;[!sF%!#kb%K]!uZ$!<M+99!8vy0!tD>!8vn$K^!#4pNW!wQ$O4O3!sc%!3`;%K_!ta$!<>F9!t8$!zhC!t=8X!tB$O4SK`O3SKa!{3<S!{3;`!{3+b!#5,QY!tO$O4SKcO3SKd!{V5b!{VCT!{V^Z!tR$!{V%e!{VB!yM:aO4SKf!0H;7!sC$O2Q!0Hw=9SO4SKg!0Hz:9S!xC-!|n%f!|n&!#aN'c!|nvc!|n%W!|n&V!#U:-!{S>T!2%P$!vG9!:S^$2!sg<QKe!se%!vL>U!0LE<!sB$!{fX!uY$ZO4SKhO3SKi!{f<V!{f;h!{f+j!{fR\!tO$O4SKkO3SKlO4SKm!{i3j!{iCW!{i^]!tU$O4SKnO3SKo!{lYiO4SKp!{l:i!{lDVO4SKq!xI<V!{l4p!{l&q!{l'f!{l0!#=D?l!xO<W!xO;k!xO+r!#=D=o!#4l4r!x%CX!x%^^!x-$!#4l$s!w~Y!z/$tO1QKm!wiBWO4SKu!wi<W!wi4t!wi&u!wi'g!wi,!#4Uin!#4U$[!#4U%Z!$c>'!xg9s!xg<Y!xg:!w4/_!w9$O4SKv!x|+w!~MR`!so$O4SKxO3SKyO4SKz!yJ3w!yJC[!yJ^a!tU$O4SK{O3SK|!yMX!t$+KvO3SK}O4SK~!~[:}!~[DZO4SL0!yp<Z!yp4~!yp%L!#]j'j!yp-!}t6x!wv'L1!}t>!#lu4L1!wPC\!wP^b!wU$O4SL2!$:YC!}t:yO4SL3O1QKz!w&B[O4SL!#<&<[!w&3!s|$4IQL4!w&'k!w&'!}rj!#m]%_!}r&^!}r-!x$+L!#fM&!|uRc!v~$O4SL5O3SL6O4SL7!xK2!t935!t9+!xaA_!xa^ep+02dO4SL8!xaZ!uB%9O1QL7!xaB^O4SL:!xa<^!xa49!xa&:!xa'n!xa+!#5p@d!w:$O4SL;!vcJ`!vc^f!vh$O4SL<!vcZ!s}+L;O3SL=O4SL>!#4m8L=!#4mC_O4SL?!w-<_!w-4>!w-&?!w-'!-xS$!|gjL!#kQ%c!|g&b!|g8<!woJb!wo^hp+02!7BR$L@!woa!s}/g!xs$!s}%AO4SLB!x%:A!x%DbO4SLC!x%<b!x%4B!x%&C!x%'rO!,LV+!}m?@O4SLD!tw:@!twD!|k$E!tw<c!tw4D!tw&E!tw'!#~S$!$Vrsi!xW$!$Vr&g!z2&f!z2%!xHSj!sx$!xH%F!#OP9Q!s@$!vLAe!#P4=e!vI3!tkKk!tp$!#Z3&Q!2U4:9!7WE%QGMfv!s/$!t8Tl!t=$!t8Eg!t8,wO1!xJum!t[$!xJ'!$zl%2j!xJ'!uHNn!su$!uHEi!uH,!C+v%!DDX+2iQGR!$zy8p!$MB&<p+028!${&$p!$e1&0p!%$b&hp!%1h%!%M1$\p+01!2f/%9!+T2Ip!&0-&Pp!&Nn%1!0q:$1DQI!t-$@Q1qf{!${T,1SL!8R{%4BQ1RQLGO2!/7o$QLGp,2loQ4>!{:$!x0s31p+03!$nn&2!$nn%2nO:fv!vx/k!vx@Bp!$Y^&:!vx,6p!$j|%1np!:@D'p!DUp'p+01!0>j%9`!vxMVp!D}[&Np+01!0Sz$1F!vx&BQ1qf}!vx/!vu/!u9?Cp!$WQ&;!u9,!v2$3p!$yt&kp!%4~&cp!%Yd&!2f,%9a!u9MWp!&=M&!u2$!0SG$1G!u9&CQ1qf~!y31H!x},H!x}0!uQHDp!{c+!uQ,8p!{cE!uQ&b!uQMXp!{c1!uQ%H!uQ&!0`N%1@!uT1I!uT,I!uT,!{Qu5p+03!$oE&3!$oE%3!,oe$!vdEFp!{O+!vd,:p!{OE!vd&d!vdMZp!{O1!vd%J!vd&!0}X%1B!{M0!va'!u9?Gp!{O+!u9,;p!{OE!u9&e!u9M[p!{O1!u9%K!u9&!3/S%1C!u9/!xi-!CQy3!uM@Ip!$N^&A!uM,=p!$oU&5p!$zW%!%6:$ip!D^,'!uM&g!uMM]p!D{a'p+01QOOSLJp+01M!uP&!0^=%1E!uP4f0!5-4'0Q1WQ!CSx+!uS@Hp!}x+!uS,!#:c$p!}x@!uS&f!uSM!#;3$p!}x+!wz%L!uP&!0cU%1D!wz51W!wz&>QIhQ1>!%93,33!%93Jp!$F5&!|w%!uc,!#9N$p!|w@!uc&h!ucM!#9v$p!E02+!&BJ$f!vj$!31r%1F!%9h137O!+dk$:f~QGBg04fDQGA!0%Z932O2O2SLK!,<[6:9!sC%!E{o/SL!$,W%@mQLKO1SLNQ1K!s4$LO1SLO!/F|4LPO2SLQ!-{78LKQLN!/Ef%LNO2QLMQL!4n|JQLLQLO!sd'O!,>X-!/FE6O!zS$ZO4SLRQLQ!v2::!0+f$LS!v2$!1\dY:!2hF&LTO2SLU!vR,SO1SLVQ!/P_'LTO1SLWO2SLXO2SL!4o&9LSQLV!u`'VO2QLUQLX!/P_SLTQL!4oD&LW!/N3'7XO4SLZQLY!v3;!2j+$L!0,n+:<O2SL\!uO,[O1SL!0,v/:!0,v$L^O2SL_!uN:[QL!0,v&L]O2QL\QL^!/PkU:<!tC,!/LN-:!0,v-7oO4SL`QL_!/Pk18`O4SLa!/Pk492O4SLb!/Pk497O4SLc!/Pk49<O4SLd!/Pk4:!0-,0Le!/Pk2Lf!/Pk@:!0-,7Lg!/Pk$Lh!/Pk$Li!w0:fQLh!|gLeQLg!/PkL:A!tp/!wC-A!tq%j!}OA!/PnO9dO4SLkQLi!-_RF:!0-31:E!t`%l!/Pn[:@!~9'mO1SLn!t++QLm!t&%o!/Pk6:!0-9$LpO1SLq!s[-p!s[%r!-a9L!t+63!t+&sO1SLt!t+-!s7$uO2SLv!-aql!4mi$5O2!4mf,!:FP%1u!:XO%25O2SL!/Bf'SLx!#^l%!4mn/5!4lH2!4lE/L!/CM0K!-c;>LxQD]QBIf;!1yU'!/Rn3!-_{$!-_q+!-u=\!/Hz1!F-#1!s;:EeO1SLy!/H,ALzO2SL{!/,h&L|!t_AL{!1yY0=!/mE+7!-\y:!#`w&uQ!t;%}Q1xQLz!w6$O2f!/|[$[i3m!4T%%!/ig$!-W,$!-XSc3mi3n!t#&!/j+$ni3o!4TR$!1w2$!-X2$!144~!144R!s2$!vT,G!7zV%GA!vQ&eQ!#?8$!#<1$!#9W$!#9D$!#91$!#8v$!#8c$!#4iPLlQLnQLoQLqQ!#3&NLtQ!~PW9QLzQ2GO2QL}QBB!~;';!s='SL~O2SM0!#iv/!-myLFF!t-+!#kO'2!7n?$SM1O!#zw&LzQ!/rN%GQFH!tJ+M2O2QL~O!0&s/!sC$QFKQB!6E}&M0!{5$~!4wA%!2/1%!sk+3eQM3QFGQFIQFLQFMQ!217%!0%O$XQFYQ!2/R0<!2-L/F\f=!2/F3A!sI1]fB!2/:3F!sI1^fG!#4W&!3'+A!0$7+2QBf!0#`/!/09$kO2QI8O3Q!0#<H!-nn%!/?m&I!4T^1f!1lmCp!2n-;!/?{$f7QHq!4vt-!s+5u!si?!s2/r!/@rI!s=9!/}'K:Q10QEkO2SM4!/}'<!#7o$:O1SM5O1O2O3!s@&LyO2SM6!0$<dC!0<yEMQDb!#81+!t6C!s=9!0+$VDb!0'u1!vzIL{!vo3Db!vo-;!vg'!0$vN!s=:L|!-rK`8QC9!v{,!sr+DxO8!0&ZaM6!0&Z8!srWEgQ!0Bm'M4!32G-!uta!32D$g!srK!4uy+!0+o+O!/Fnr!#5p:!0,-'!0+H,7!3-S$!$/E,f8!0,,%!#8W$M1!0,o'!#9_4f8!0,/1!#;G$C[!#~%0!tC$!2Br%M7QIEQIFQG?QM7!sN/!s+J!/HIOf0QM0QFUQM2Q2<!/HF-L~f<fAfBfJp+0:9!#Py$+0:E!/H8%@!wC$!2;f/pB!2;`L!vH%!:d,$!2\;$S!s+$!0-C4!0-2;!s+$!#DVSp!#D;~!#D;c!#@K$;QGA!#@_%uO3eO3!%tG/32!#b:8!#eh&GBp!#eh92p+036O!00{$>QJRp+039O1!#cB14!#cBNKp!#k$'!%uX%0p!#j}D!#c?%i!#c?L!#s|$p!#j}'!#c?$O!ud&!1Ck%1G!ud38O5!#wv,35!#hC?Lp!#hH'!uB&1p!#hED!uB&j!uBM!#|R,p+01!17_$1P!#h@%!1C]%1H!#wv1!#qbDMp!#m,'!u6&!%Mf$p!#m&?!u6&k!u6M!EUK$p!Eie+!u6$Q!u6&!3k]%1I!#q_SNp!#j''!u6&3p!#j$D!u6&l!u6M!#|x,p+01!3^{$1R!u6&!1D,%1J!#l`9!#wGs?p+03>!#wG&!DzR%3<O:i3p4STK2pB113pi3q3MI!s3%qi3r4ART!s4%r!&%'&s2e!,PJ$s!#nJl!#3,+p!#nO~!#nO1!~6&!#nP>!~6/4!yn@!#4R3!uJ&:!uJ%!#4Z~!#4Z/!yv%!#4Z6!~>I!#4N3!u>&;O!#4V~!#4VP!~FG!#4V3!u>&<!u>%!#4^~!#4^J!~N,p!3,}$1cp+0:;!tu$p+0::p!FJ$'!%q~$Q2sfw!/{@3Q1T!#TM%1!#v,:7O2O2SM8!#v,7>!sC%9!#lT/M:!#p0'M8O1SM;!#v,%M9O1SM<!#l>4M=O2SM!2mX9M8QM;!#k$%M;O2QM:QM!2mXKM9QM!2n>&M<!#v,H_O4QM>!#ru:?!uj%?!#v&_:!#jo%M@O2SMA!vO,?O1SMB!#v&+M@O1SMCO2SMDO2SM!4g+9M?QM!3ik&MBO2QMAQMD!#v&SM@QM!4gs&MC!#sJ+]O4QME!v0;@!v0%!3jW+:AO2SM!3jW+MFO1SM!3jW/!#p5%MIO2SM!3jW9MFQM!3jW&MHO2QMGQM!3jWV!#qb/Lj!uL&84O4QM!3jE28e!0|h697!0|h69<!0|h69A!0|h6:F!|31K!#ua2ML!#uaAF!#ua6MM!#ua$MN!#ua$MO!vj:LQM!4h[JQMKQMM!#uaMF!tp/!#ua,FO!0GNp9iO4QMO!#gpGJ!#u[1J!vq$!#uX[!E'n%SMP!s~-QMP!s|/!{{0K!{{%Q!sU0Q!sU'!#uL\!s~&R!s~0R!s~$!0=t~!0=tP!#Yl?!01D%!0y5&!0:\G1Kf!0vx%MSf0O2!#VH$!#:_$!5DM$!/K6i!#T'~!#T'_!00Q&10g04g]Q2sf0!#tg$!0rj'5O<!&1H1!#>P92sO7g04i1Q1R!sL'1KQ1WQ!G0&Gp+0:9O8SMTp!$GJ$>!#s-&W!Di3$f0O2SM!5i#%MUQ!t&%@mg04jMSMV!t5M:O!/nR&MWO2O2!/L2%!uS%>!#Ke&:=!#A`%`Q2sf1fz!#@w5!tf$2O2!#@~B:O2SMXO2SMY!#A%7AO2SMZO2SM[!#7w0!$26+MYO1SM]!#A+&[O1SM^!#7a5_O2SM`!#7V9YQM!$2C&M]O2SMaQM\QM_!#7jK[QM^!sg'^!#A/HbO4SMbQM`!#>$:B!#4'$c!#A2_=!#6I&dO2SMe!vU,cO1SMf!#A2,dO1SMgO2SMhO2SM!$1\9McQMf!u`'fO2QMeQMh!#A2TdQMg!sm'g!#A2+`O4SMjQMi!v3;C!v3%k!#A5+DO2SMl!uO,kO1SMm!#A5/D!xq%nO2SMo!uN:kQMm!t_'mO2QMlQMn!#A5VD!tC,!#=6/!tS$!#AD&7O4SMpQMo!#AG2hO4SMq!#AJ5:O4SMr!#AM5?O4SMs!#AP5DO4SMt!#AS5I!|Z1u!#AS3v!#ASAI!#AS7w!#AS%x!#AS%y!w0:vQMx!|gLuQMw!#ASMI!tp/!wC-I!#ASrlO4SMzQMy!#AVGM!#AV1!1J`$M{!#AY\H!~6'|O1SM}!#@,,|!t&%~QAkQ!#8LNHO8O1SN0O1SN!#@},N0!sv$N!#BW8O!}E$N3O1SN4!s[-!s7$5O2SN6!#B``!t/&7O1SN8!t/-!s7$9O2SN:!2J5~!2J591!0MWV!#}%9H~!0,W:4O6!#u~,!0M^J!#u03~Q1JQMSf!5#K&!0Mb6!#ra'1x!#=T%XO2SN;!#?4'!yaPb!#?/&O2SN<QN;Q1TfW!3T4li3t!$76$!$8G$tp!#Dz~!#Dzig04kd!vz&1O2Q!#>9$!#;2$!#8X$!#8E$!#82$!#7w$!#7d$!#3mPM{QM}QM~QN1QN2QN4Q!}9ON8Q!|_~!|_@!|e&!/}K0Ce!14\,f!/}KK!$3I%2!/{I4r!$3I<!sK,nO4!2w<-!s2/!0;X\!/{eED!10C$!07p/!~z:6!~z0!$&nW!/{Q$F!$&nI!1JV,!5`K&!$&dW!$&R4~Q1JQHvf1!5tz&Jf1QC^O2Q!1GP'6!s=%4f5O2!$$~WVf0QN<Q1bQ1TQN;!$b,$Wp!#Ni%:>!$$X%!1/r,!#R<e!#4F~!#4FcO2O;i3u3HyqpB013ui3v2!s2&vg04m!2U7&H}!1?z$!#Oz%B0135p!#Q~'O3eO7!6lj'!#8|$MTO4Q4Cp!$wb%::!2l-$!1/|%1LQ!E97%QE:!&eg`3:!#QT%!Fr-$M!#A|R3AO2SN=O6SN>!#nX$!&eU;!Fv;%3?!G+L6SN?Q!&$=~!&$=/!ub'1bQN=OBSN@Q!%uE8N=O4SN!'9h'!1t\93A!1t\&N!%w1$!%m;BN=!tS$O7SNC!$~{03:!#rI?Q!#rN+!#rI/@!#rI$A!#rN@!#rI%o!#rIL!$n`$p!#rN'!#rI$U!#rI%!2<x%1M!#vy0SN!&S`&!F?a/3:O2SNEQ2}O3SNF!vr->!sI1GQ2?O3SNH!sI'!F3s-!sI%IQ30O3SNJ!#5Q%24Q32!4\C$:C!#<a&crO2SNKO!F/;-3!$fx$NL!s_$NQ!#Y'%8!#O=%B!#O=/NMO2SNNO2SNO!/#i47QMXQ3:QN>O6SNPO2SNQO2SNRO2SNSO2SNTO2SNUO2SNVO2SNWO2SNXO2SNYO2SNZO2f~QE:QN?QNZp+077!|5/!#[t&!|:&!#[y%!|?'p+08]f2O;!sg$@QNYfc!s1$AQNXf_!s1$BQNWfg!s1$CQNVf^!s1$DQNUf5!s1$FQNT!0iY&|!#[w-Q2{!x,%f0!wu$pB013Vp+08EQN!}z$2O6!si$HQNS!#]S%!x5,!si$1!$<8&0!x=$!#][$p+08AQNGp+02j!si&JQNR!si$!xU/!si%!%{]$Df0!x]$!tT,=QNIp+02f!si&LQNQ!#D<~!#D<$!#N{6N!ye%[O1SN!4UX,!s7%]O2SN^!#N{`!t/&_O1SN`!t/-!5];$Na!0Cs~!0CsK!0j<:!s+/tf8QG8!#DD1!0Z?3!3>Z9SNb!1hy7G9O!1hgc!0Um0IC!vw%c!1hw'HH!$HIg!t5%K!4A''Nc!s}gI<!$JG+CB!4Uh/Nd!$JJe!0UQ'SNe!suC!0j7,!v%J!#I%$L!w1$SNf!w62!0AftQ!{#;!0U9$7!1hI,Q24f1!s6$8O2!$Iz+!s?%5QG@!s@%!$Ivn3Cf0!#:I,:gO2!$Iy-!#:c,`!/QT-p+0:i!FCH$3Tp!'\F%!$JA$=!41Dv!#U|~!#U|_E:QNOQNPQCdQNOQ1JQ!#o:%~!#eM+B!#eM6NgO2SNh!0|_:!#oA$MaQNNQNh!#iFRQNMQN!$vfNB!ty/!#eV,B!#eVDOBO<!#Xd~!#Xd%\Q!#:tNN`Q!#:E~!#:EjG:!#:81!#9i0!#9o/8!s<:G7!#:U0O4!#:Bi!$_1&El!zo%iQC9QNf!#:7g!0T=,NiQHH!$\YK!#9WD!#9&m!0V3-L!s/&Ej!t}%3!#9#~!#9#:f7!4UJ$2O2SNj!#Yj&1Kf8!/tk%!#9&,f5!1z'$IG!#UV$!#9&q!0Qp5:gO2O2O!4C=/!0RN3p+0:hO1!#x3$!#EQ4`!si%fSfU!#9H~!#9H~!#9H`O4g04nb!#O^4Z!#Oa%!#sxR!/j?$N>p+084p+02aO:!0a6+!s$1Q1PQNKQNMp+03:!#W[+!#Vn$6fd!#Xz~!#Xz-@p!GWq23B!&PC%g050ESNk!tV$!tQ}1!?%N$<O@Q1BQ1[Q2W!tZ,DO2!s3%f0O2SN!FGA%!<jr4f!=<V&xQ!6rA'xQ@H!3zN&NmO2SNn!};%i3w1g!|n$w!$V_tDp+03C!$V_&!8?y%!D3;%!vj~!vj&!>u;$A!vj8GO2SNoQ!vc$!v%'!u|%f!u0$GQ@uQ2WQN!83%'!<nz73GO4QNm!sH?H!sH$!vzuI!t'&!vz%!&eQ%3!/bj$!tX9J!tX%!3zc73L!0QD$!%l|$!#a17LO4Q!%ey=3L!%ey<!sB$2!3zy'Ls!$6~7M!z\%p!#]00!2K&%L!3wl$mQNpO1SNr!#FZ5sO2SN!2K69LsQL!3wy&LuO2QNqQN!2K6KNpQN!2Kt&Nr!$6pHnO4QN!2KI&N[!$6V_!FER%SNuO2SNv!v0%N]!$6N+NuO1SNwO2SNxO2SN!$/t9N[QN!$9q&N]O2QNvQNx!$6NSNuQNw!sm'w!$6N+lO4QNy!ui'3!$64+PO2SNz!u,&5!$6+/P!x&%{O2SN!2J99N3QN!7EI&N5O2QNzQN{!$6+VP!tC,!#K7/P!$6+-CO4QN|!$6%194!$PJ7F!$PJ7K!$PJ7P!$PJ7U!{T1}!$5u2N~!$5uAU!#ON6O!7Gs%O!4bj$S!#OW:N~QO1!{lL}QO0!#OEMU!tp/!w4-U!$5uq:8O4QO2!#OEGY!$5r1YO!$PJ_T!}O&!%|<$!#c9&O3O1!3jp$!#dw6ZO2O2SO5!sX05O1SO6!$PPb!t%&7!t%07O1SO8!$PS~!$PS8!s%>!1%c=!s/%HBQBg!287&!3}+Wu!#RB/:!s2:2!sa7!#RC%:Q!1%E&!#S<$7!1%91:!$+NF:!2Pa$!1&27!sI,!s68I9f6!t?/O!1%qH!#PjA!%4+'I?!#g1+C!#5W$3SO9!#SofO9!#Qy+G<!#h@,A!t5':!#T~g!1'a$0O2SO;QF`Q!s}M!1?x~!ux$;Q!1AX7!6hX-!1%Sr!s+$!1%JC!#tW%1Kf8f9O2SO<O!7D>$Kf9f:O2QIGO!3a-&7Q!sD$!5'c$1Jf:f6O2QG?Q!1=5~!1=5+3Yf0Q7wQ7!>Sh9:nO4!#Ee;:!:+J%v!s_<!#V,+1w!sN943O4fVfxp!?l>%:Ep+0:Ip+0:P!4{1v!%2=~!%2=`J!#J29MO4Q1wO!2qC&!&M`7:IO4SO=!z</Dm!#{m&Q!6A$'O=!s=$Q1JQ!6@&=:I!&+~$p+09jO3!t@93NO4SO>f_O6!t''>!t'%D!%M~&!tx9JO4!tSH!84:%SO?p+09kO3QO!6Z|:3I!#=&$@!#La7P!sC%!%d:0O!6[@+O@O1SO!6[@$mQOAO1SOD!#Cu5EO2SO!7b,8QO@QO!$rX&OCO2QOBQOE!#C{JOAQOD!sd'D!#LiG31O4QOF!$YK:Q!uj%G!#M$_L!#BW&HO2SOI!vO,GO1SOJ!#M0+OHO1SOKO2SOLO2SOM!vC:GQO!7c]&OJO2QOIQOL!#M0SOHQOK!sm'K!%k0/QOM!v0;R!v0%N!#MG+SO2SOO!uL,NO1SOP!#MO/S!xh%QO2SO!7co9ONQOP!t\'PO2QOOQOQ!#MOVS!tC,!#IA/S!#MO-FO4QOR!#MO27!#MO7I!#MO7N!#MO7S!#MO7X!|B1S!#MO2OT!#MOAX!#MO7U!#MO%V!#MO%W!vy:TQOV!|RLSQOU!#MOMX!tp/!w4-X!#MOr;O4QOW!#MOG\!#MO1\!#MO`W!}v'X!#Kr/XO!$vs:!6mP$O!#N~-QO!#N|'!#MI\!s~&Z!s~0ZO1!#MF~!#MFG!$30Fn!#J@-!s20!1OI86QBtO4SO[f6!#L'?!s+%p!t+<!s2:!#Kdd!1Ml'M5O2SO\!#KTg\Q!1c4~!1c46!5^y-R!#IfhQ!y851Jf0f!'GG$f6!1_V,!7Gi`f0!#A-;;1!#Gz$!#G`+88QDofV!#qe&:Hp+0:L!#GB%;!uT$!#GB~!#GB~!#GBI!s+${!#D_A3!<~}%!$D-4PO2Q4Ep+07!2ZJ-3IO2SO]p+039O!Fc5&O]!2[w/@F!$I<%S!#4N&crO2!#;c%R!#;c-p!Fc[&O!$Ke&3Qf?!8Rl'!8R[/3!G4t$@\Q!8;KP!#o%WVp+03UO4O7SO^p!EJ_,S!8:K/!8<H[!G\;$!8<E'O_O7SO`!8;,F3!,6T%3T!52D$2JSOa!t\'!8;|+O_O3QOaQ@f!wR&X!wR6W!#@70b!wP$!%LH-g051XSOc!up%1p!$:<%1b!vB'!%P>'!%Lp@fp!&mY&^!$RQ/U!$RQ$Vp!'D~&!%Qe,p!&Fc,mp+0:!0<[J!%Mi5!$RQ$j!%Lp%f!$RQ%!6@3-2SOd!u\$!#m:&7!#M+7!568$Oe!vW1f!#mV%9!#L|&eO1SOg!#CJ5hO2SO!%#99N7QN!82n&N9O2QOfQO!$:IKOeQO!%#0&Og!#L|H7O4SOjQO!%#L;!55w$Ok!#M#_R!#B/&lO2SOm!#JY+kO1SOn!#M#,lO1SOoO2SOpO2SOq!#F_9kQOn!u`'nO2QOmQOp!#M#TlQO!4r>&Oo!#JJ+5O4SOrQOq!v3;!4t\$O!4qR+:YO2SO!4qR+OsO1SO!4qR/!#l<$SO!yE$!3Ba9OsQO!#xW&OuO2SOxQOtQO!3BdV:Y!tF,!#Hw/Y!#M,-LO4SOyQO!3Bg29=O4SOz!#M35OO4SO{!#M65TO4SO|!#M95YO4SO}!#M<5^!|R1~!#M<2P0!#M<A^!#M<6P!5p3%P2!#M<$P3!w39P0QP2!|jL~QP1!#M<M^!tp/!wC-^!#M<rAO4SP4QP3!#M?%!7Y,?:b!#M?1!4mC$P5!#MB\]!~9&P6O1SP!8&`'mQ!s7%8O2SP9!#MK7c!|S$P:O1SP;!s^-!s7$<O2SP=!#MT`!t/&>O1SP?!t/->!uk%@!#MZ}!7[O3!2$fJ!60a,!6/;~!6/;P!23lT?QI:!21hN!2CL~!2CL$!$E@$n!22?'!1r<5!6+6'SPAQ!7Y=c!s+$!6+9<B013XSPB!2-oK!7o}7f;Q1~QC\!@#p$!s$'!2-Y23f4!7oG%5O2Q!6'w~!6'w$pB1!uS$C!2,zC!6+-<!#F$&p+0;>fLp+0:Np+0:Rp+0:a!#O'%!%zR$!#oG~!#oG~!#oGJ!2VD$Ob!#;S8!#7o$W!#;P7D!6+U=ObQPD!#:pMW!t8/!#:p,W!#:pN!5lu-!#EM$!#BF$!#?i$!#?V$!#?C$!#?0$!#>u$!#:~PP5QP7QP9QP;Q!#99NP?Q!#8b~!#8b4!~G9!#_A@!#^j%!84T5vO!2/d$E`!#^w,I!6+G+SPE!#^?`!2C<-hO2SPF!$%^g!#7?&PF!#7?;w!#7;$G!#7;dSPH!w<9!6+/'Njf7!$gd%!2SFZSPI!2$H$!5pz3!yj/!|L$;=O1f>fN!#55,,!6'lt!$TG~!$TG`fDfEg052NSPJg053jSPK!#CF'!#W-/Q!#TK%fKO6Q1\!#VmBgp!'AM&_!#Vm/V!#Vm$Wp!4mH'p!%zi0p!&t?$mp+0:E!#VmL!%{42!#Vm$k!#Vm%g!#Vm%!4F:,!4w/,!u;<hp!'?S&`!u;0W!u;%Xp!'p6&Pp!%zf0p!&qX$!u;$F!u;M<p!%{10!u;%l!u;&h!u;&!4F6,Q!4y7'!7hz|!%-s'!7hz%CvQCwp+01e!7hf$!~7$zg055?!yP$!7h[}!%~6&!22U$+09jp+03Qp,!5n]$:R!vH%!w~0!wxQj!wx'p!&#`9dfLf7f6fHfJ!$'Z:!$$Q$PLQ1OQOs!#Si/P!&r0+PLO1SPNQ1KQOu!#>y5OO2SP!7[U9PLQP!&r$&PNO2QPMQP!7[fK!#X3$Ox!#>r@!#]5$9O4QPP!#Y}:!5LQ$PQ!#]2%O3O2SPR!uY,QO1SP!3Bp&O4O2SPTO2SPU!uM:QQP!3Bh&PSO2QPRQPT!#\DT3QO4!#Zc&4!%]?/QPU!uB&O5!#\&+[O2SP!2rm%O6!#[z/[!wS%WO2SPX!#CN95QO!5pM&O6O2QPVQPW!#[wV[!tC,!#Ch/[!#[w-NO4QPX!#[t2?!$%~7Q!$%~7V!$%~7[!$%~7`!z}1Y!#[h3Z!#[hA`!#G>7[!#[h%\!#[h%]!y#:ZQP\!vhKPYQP[!#GvM`!tp/!w4-`!#GvDSP^!#[kPCO4QP]!$&%Gd!#[h1dO!$&%__!#[e&_!$$R-P_O!$&%:e!~2%`!sU0`O!$&%c!s~&!5pi-QP!5pg$!$&%~!$&%2DgQDif0Q!7[b&Xp!?`X$pB!#Cu~!#Cu~!#CuLfKOe!4x,4f8f7f6p+01XOGQO`!7Y`2O!yY$QO^g056^!#s|&3Uf0O3!sp&!7Yp&!+Yx'!sG$!'_/,!s6&!+Yn&!#x{tW!#E2$!$h~%!#wF-!,]2$!tS'V!tc%!%x5%!~T$!&DA,R!&DANip!'_G&!4]a&JRf0!#?N$Yp!7Sk'p!&=p0p!'9O$!~9$G!#DHL!%Jk2!#DH$m!#DH%i!#DH%e!&D>2VO5QGG!$El%5D!'bp/[!&Zr%!'Z3D:!'x=65J!'YV6!&@tDlp!#C#'!vU,3!vU%\p!#C&?!vU&!5E,L!'Nc-p+024!vU$20!%MN%l!vU&h!'9{:!&EQCmp!xw+!uC,4!uC%]p!xw@!uC&!5$]L!%Pd3!uC%1!uC&m!uC&i!&EN1!%R2,W!uB@np!'X`&f!uB,5!uB%^p!+-:&!#~f7!uB&!5#~L!'OJ-p+026!uB%2!uB&n!uB&j!&J&1!#3=s_f6!#3:&!,vx%3\O:p!&PL+qp!&Ps%x4Hsz1!s4$xi3y4Hsk!s4%yp!&Pt%z2r!4az$zSPb!#3\-Q!#3\N!#Q%6Q1u!#Q#~!#Q#N!#3]$U!$ws+u!&ev$Pc!~u'6!s7&d!~p&Pc!#3dBV!'fqG!wb%!'fS0SPe!#3~Kkp!#W<'!vw5[p!#W:?!vw&I!vwM!'UR$p!#W:'!vw%o!{F&k!vw&g!#4#[!#6D6!uD+!#6E~!#6EJ!#4$0V!#6DS!uC+!#6E~!#6EK!#[p$>!tf'!&g@1X!~?Oop!zK+!uc%!&g@$_p!zE@!u]&!5T#L!'\q-p+027!u]%3!~9&o!u]&k!~93\!'KZ&SPff5!JB<&uO2SPgg058ESPh!uz$!&kC0W!uyO!#9`4P!}O$!#9\~!#9\/!uz%!#9\6!uz$[!&lz$!9cN&Q@T!$>c\_!$>c/PiO7SPj!7CwN3_!9c5V3!=8u%3]!$?I'Pkg059W!uJ$TQE~!#R}&~Q1[!s;$S!479$QE~O3!3?{$2O2SPl!#6a%I0!sO,2f1!sO&!#7/&mQPl!sF,3!$JO$!sF+g05:3!t,%f0!48h/!s-%0i3{1y!z7$!&E%%!tl&PmpB1!s;$1135f0!#=Y$1u!#_b:!#]$%n!$>87`!sC%o!#Wz0p!#]F+nO1SPq!#Wc$QPoO1SP!%2%5PsO2SP!%2%9PnQPq!#]Z&qO2QPpQP!%2%KPoQP!%2%&PrO2SPu!#`4FAO4QPt!#`4:a!um%v!$>@_!6EZ&PwO2SPx!vR,vO1SPy!#`r%@mQPwO1SPzO2SP{O2SP!%0E9PvQPy!u`'yO2SP}QPxQP{!#`}SPwQPz!sp'z!#^g+?O4QP|!v3;!6GI$P~!#a<+cO2SQ0!uO,~O1SQ1!#aD/!Hk6$Q2O2SQ!$:3:~QQ!#\>&Q!sT$4QQ0QQ2!#aGVc!tF,!#]9/c!#aG-VO4QQ3!#aG2G!#aG7Y!#aG7^!#aG7c!#aG7h!|K0Q5!#aG2Q6!#aGAh!#aG6Q7!#aG$Q8!#aG$Q!6Vi9Q6QQ!6VXKQ5QQ7!#aGMh!tp/!w4-hO!$>1qKO4QQ9!#aDGl!#aD1l!#aD`g!}|&Q!7HL-QQ:!#aD;m!|5$Q;!sU0;!#aDd!s~&<!s~0<O1!&\<~!&\<S!$&,9!8&M,Dx!3olFD{QFg!$$S-!#:f%!5[Tr!$#M~!$#M_!3h[${O4!#>`%E~Q@T!#G{$!s4%;!0J2@!9ok$0!#Bd\a!#Bd-O7!#B^Oa!6e~53!+D4%3^!6e~'!8>nH!tFN!,MO$!#CO'Y!$&k0c!#Cc$1!#H:A30p!#P<'!#H:/`p!#P7?!#H:%N!#H:L!'~V,p+028!#H:$4!#}$%0!#H:%l!$ZN/Q=Q!5^8W!:#i%p+02k!uL&!7oL'!#M[8!uF&Q!uFM!$,d,p+02;!uF%7!7g1$23!uF&o!uF-!5R]3!y0$!yE$]QPJQ!$0$,!x;1Q=!sJ$f1!$0$F3!tl$!#S9$!x@0ap!#S4?!ux&!5\?L!#hz%p!#S4'!ux%5!x@&1!ux&m!$/yO!:#7%p+02j!u40!$b8$p!#Og:!u4&!5[_L!$b[-p+02:!u4%6!u4&2!u4&n!$/r6!zRY6!uU,!zR4!uO8!uJ&T!uJM!$e+2!uJ%:!zR&6!uJ%22!zR?SQ>!zU%SQ?!$14/:SQ!6%yT!$ew&,2ch!vx%!xO/p!xFGj!xF'p!w{6!wi%!#OR9!9{@$Q@Q1OQP~!#En0!'$h+Q@O1SQBQ1KQQ!#EP6CO2SQ!7lH9Q@QQ!'$l&QBO2QQAQQ!7lHK!#J%$Q4!#O$FCO4QQ!7lP&P:!#Ni_!6Mk&QEO2SQF!v$%P!8n8,QEO1SQGO2SQHO2SQI!#L99:QP!'-A&P<O2SQJQQFQQH!#NaSQEQQG!vf'G!#L%+AO4QQI!#Na:!6OR$QK!#Na+eO2SQL!xI,KO1SQM!#Na/e!xD%NO2SQ!'#y9QKQQM!t\'MO2QQLQQN!#N^Ve!tC,!#JP/e!#N^-XO4QQO!#N^2I!#N^7[!#N^7`!#N^7e!#N^7j!{n1!7o/3Q!7o/A:j!#N^7!7o/%Q!7o/%Q!7o/9QQQQ!7o/KQPQQ!7o/M:j!tp/!w4-j!#N^rMO4QQ!77pG:n!#N^1n!#N^`i!}q'U!#M//U!#N^;!7{W$QV!sU0V!#N^d!s~&W!s~0W!#N^~!#N^7!79w2bp+04f!$0|~!$0|~!$0|Q5ORf!6&'A3ZQ1Z!#J75^!~8%!#@VW4!#JU+!#@V3!#JO7!#@V%!5saL!#zR-p+02<!#@V$8!#@V%4!#@V%0!#H&D!6&713[!v,9_!v,^5!#HB+!v,4!#H<7!v,&!5t>L!$28-p+02=!v,%9!v,&5!v,&1!v,F!6&C4Q?!6&C13\!vB9!$=9$!6&[?Q!#uL/]!sn9a!sn'!8NUu3!5oW$3bQ!8NUP!xF78!{R,!xF4!#R{7!xF&!5sML!$&~3!xF%<!xF&8!xF&4!xF?!w7/_!w79c!w7'!6'0]!8gS%!{Q$!v+4!#Pg7!v+&W!v+M!$:c2!v+%=!v+&9!v+&5!v+K`!v+9!$Fm$!8N[p3h!z5%fQ!8N[J!w%7;p!6Nz+!w%3!$^#$p!#Wd0!w%&!5tiL!$-63!w%%?!w%&;!w%&7!w%@!uP;!6'9<3<!|^,!uP4!$49$p!|^1!uP&Z!uPM!$-B2!uP%@!uP&<!uP&8!uP=!yQ/d!yQ9h!yQ%!8NUo3l!yQ%jQ!8NUJ!w#7>p!&92&6!w#4!%<F,p!#Sl'!w#&\!w#M!$&K2!w#%B!w#&>!w#&:!w#7!u?3!6'B<!'ej$!{o%!u?,!6'B$!$fp-p!{o+!u?&]!u?M!$/`2!u?%C!u?&?!u?&;!u?5!y8/h!y89!#q4$!8NOp40!y8%nQ!8NOA!vn7Ap+03=p+039!vn,!6'K$!$J~-p!#7g'!vn&_!vnM!#a~2!vn%E!vn&!6b@%2=!vn/Q!6'K@3B!{:,!u+,!6'K$!$25%p!{:1!u+&!+k_L!#\V3!u+%F!u+&!:Y#%2>!u+,SQX!u&$!xr,l!xr840!#<]&!8NSm4!$Dr$42Q!8NS0|3m!5Ax%|!th/k!z\9o!#Fd$[Q1\QQX!6'd$f!'\v&1uO2p!%iV$!$A\+7o!$Ao3!AU?;4!%Sd$!sU$SQYQ!8N~&!%Jz$;7!#Ou&crO2SQZ!8O8AQ[!#W\-;!8Ge0Q\!#W\3]!#W\1SQ^!#aM:n!#Qq$_!$1y6;!3{@$Q!$bu0Qa!#\A+_O1SQb!#X]$QQ`O1SQc!#X^5dO2SQe!#XS9_QQb!#\N&bO2QQaQQ!4}UJQQ`QQc!sd'c!%I;HVO4SQfQQe!v2:;6!um%g!#b6^;1!#WC&hO2SQi!vR,gO1SQj!#b>,hO1SQkO2SQlO2SQm!vF:gQQj!u`'jO2QQiQQl!#b;ThQQk!sm'k!#_^+TO4SQnQQm!v3;!'m8$Qo!#b>';8O2SQ!$7v+QoO1SQq!#b>-;!5$B$Q!{K$s!uN:oQQ!$7i&QqO2QQpQQr!#b>U;8!tC,!#^0-!tS%!u^'kO4SQtQQs!#bA2\O4SQu!#bD5nO4SQv!#bG4:3O4SQw!#bJ4:8O4SQx!#bM4;=!|W1y!}o4z!#bM@;=!#bM7{!#bM%|!#bM%}!w0:zQQ|!|gLyQQ{!#bML;=!tp/!wC-=O!#bMq`O4SQ~QQ}!#bPF;A!#bP0;!'nN$R0!#bS[;<!~6&R1O1SR2!#a#+R!']X$R3!#aY6;!'YJ$R4O1SR5!s[-!&#c$R!'Ks`4!t+&7O1SR!'Ks,R7!t+%9!%of~!%of?!50H8!5N/$r!5dKgEn!&zR4SR:!$3;'R:!%ksTSR;!u<0!}<%G>!&v$-!%5S$3!'>y$!%5J@SR<f0!8H?=!#>J'p+0;]p+0;@O!:/p$!%C2~!%C2~!%C2MQ^!#5;2!8`k7R=!#5;$R>!%C'=Q]QR!9f'KQ\QR=!#58M6!tm/!#58,!8`hESR?!#5;LQ!#@&$!#<{$!#:I$!#:6$!#9{$!#9h$!#9U$!#5^PR0QR2QR3QR5Q!#3wNR8Q!#3H~!#3H5R;QR<f0!v0$!80a3!w<%\O1fN!|4~!|4~!|4SO4!,,T$32QQYQ1~QQ[QQ^!#3{&QEzQQZQQ\!#Ru$!#NA42O1p+!F5^$2Ap+045p+0:o!$,W%E!#Rw+f8f4p!$aW0p!#Rn-:cQ1kp!$aV?fD!z|~!z|~!z|o!%]R`!%YB$!4uimB!%YB8Q!%Vmk]!%Vm$!}L$1p+0;@!%Vm~!%Vm~!%Vm]Q!:Cd6R=!#:J>\QR=Q!#8g-!#8R~!#8R~!#8Rx!|B9!%UD+!%TN,!%RI$!|BaQ!%Q<M\!%Q<+!{\&!%Q<~!%Q<~!%Q<X0fcfeQPJg05<1f2f1fWQE:!#^d&{!&MM-7zO2!39Q$!{9~!{9~!{9~!#8R1!&<i:G;!&=oD!&=i+!&=_6!&=y$!&=;u!7^R%!4xJ~!4xJOD`Q10QCKO2SR@QCMQG<!tiK!:buI!s}%!uh+!&=e~5f1O2QC_QC`Q1xQ1yf3O1f8O2QCa!s7&5O1!:^l+!s+>!&=~_V!&=~2!sP;4!?8@%zp!&2d%!#>Q,6!&>E~!&>E~!&>EV!#5@~!#5@~!#5@m!$?02u!6Y=%!v?$!&D4~!&D4~!&D4J+027O[i3}5Hbud!8-l$}i3~3Hs!s3%~i403HA3pB0140!8RF-i414a2''!s@$!8Q5=!sT'24a1!sT&2f!8RQf|!sl?2136i434HA3x!tB$3i442c!u>%4OCQ@T!uA%212{!%=yYQ!8N&$Q!8Q^M3_O7!tD%3k!u;$!%=o$!'sX$p!s+$!8TK$!%%%$kp+03Wf0fMfefafJfKfLO<i452E!s_$45!$=Z$!%KK,!%Lx'!%KP%!%e2%!%>ws!t6&1SRAp!%?#~!%?#\!up&1uO3SRBQ!%>v'RBQ!%=t_!ug%!%=o~!%=o~!%=o,!u?%!%=j~!%=j~!%=j+!u>%!%=e~!%=eSRAQ!%;+-!8'8'RCQPh!|K,!%;1oRCp!%;1~!%;1[PjQPk!&Q;4PiO3QPk!&Q;+a!#ZJ+O2QPYp!%A73!$/4$\!&Pz$]p!+s=%3_p!%wC'!vTC!%AZ3!vT&!%A[~!%A[JSRD!uU$!$-}:!&Jy$RE!%9x7!8Ps$R!+ei0R!+i#+REO1SR!+i#$mQRFO1SRI!#ny5JO2SR!;X\8QREQR!$3<&RHO2QRGQRJ!#o&JRFQRI!sd'I!$-}H@O4SRLQR!$$+&Po!$iv_[!#{V&MO2SR!?J9%Pr!$-^+RMO1SROO2SRPO2SR!,h~9!%<;$PuQRNQRP!$-VSRMQR!,i#&RO!$'v+>O4SRRQR!,hc&!%<G%8p!%9L$SRS!u$&y!$-7-!&Hx%RTO2SRU!%;Z>P}QRSQRT!$iGVb!t;,!$e9/b!$-/-UO4SRVQRU!$-/2FO4SRW!$-/5XO4SRX!$iP5]O4SRY!$iS5bO4SRZ!$iV5g!{a1[!$-/2R\!$iVAg!#wr7]!#wr%^!$-/$R!,i99R\QR!,i$KR[QR]!$iVMg!tp/!wC-g!$-/rJO4SR`QR_!&<AGk!$iY1!5n^$Ra!$i\\f!}W'bO1SRc!t++QR!{K&d!$ib7!LkO$ReO1SRf!s[-!$rQ$Rg!$ih`!t+&hO1SRi!t+-!:Xj$Rj!&>W~!&>W3PB!#otlG!#ot$Wp+0:[p!$s%$!#ot~!#ot~!#ot[!&#`-!~u+P[!#ot=!%~M$!%}?-!#ot-!#:M$!#7m$!#5b$!#5O$!#5<$!#5%$!#4n$!|wQRaQRcQRdQRfQ!{8ORiQ!za~!za8H!#n_NF!#n_+!zG&!#n_~!#n_~!#n_XMfN!%7i1!#Fr0!#DC%!<7d$!%7iC!%='4!#F^$!%='~!%='H!%7iF!t$$!#OF$!u40!%9w~!%9wHQ!&@]~!&@]%!%5I%!&@]4n!&@]1=L!yB$!&@]}!+J7+:3p+03Z!#]V&:[!$0Z%!wq-p!whGj!wh'p!wE6!w3$f3f@f?fQf5!#C`%O7Q1OQPv!#C^0k!#7H$O8Q1KQPy!#C85lO2SR!$Ph9O7QO8!#Az%O8O2QRkQR!$PhK!#Gm&!#L%FBO4QR!$Pp&!%[T%fQP6O2SR!8gf%!%[J%oQP8O2SRoO2SRp!#9j9!%8@%QRnQRo!#K8SP6QP!um'P8!#I#+@O4QRpQ!%8k/8p!%5x$SR!'nA%P!9-a/!&8E$SRrO2SRs!%8->QJQRqQR!$R>V:d!t;,!#Fp/d!#K5-WO4QR!$R;3H!%5V7Z!%5V7_!%5V7d!%5V7i!zF1t!#J~3u!#J~Ai!#J~7v!#J~%w!#J~%x!#J~9uQR!+wJJQRtQRv!#J~Mi!tp/!w4-i!#J~rLO4QRx!%5VGm!#J{1m!vq$!#Jx[h!#Jx&y!%4#-Ry!s|/!#Jr/!$ac$Rz!sU0z!sU'!#JlKQ!&@l+Qb!%5:~!%5:Eap!BX\$pB!%5:~!%5:~!%5:M4Oc!%5:4!4#j$p+01aOGQPj!&?82PiO2O6!#rm[!%[N+g05>l!#rt~!#rt4!#rn+!%u],!9H>,!sa$9!sF'!9Ha&!sI2!9H[+i464INA2pB2146i474LOW!s4%7i484Hxp3!s4$8i494Hf!#y3$49i4:6Huse!s6&:i4;2U1!s2$;!tQ$2i4<5Hgoka!u$$<f!71K=212Ii4=4H!sT'=!si%f!71YAi4>5Hinv!tR%>i4?5STKf!s5%?i4@3FR!s3%@i4A3F!;_F$4A!w7-q!wO-kp+02>fhf0f7f3!5[Z$!wr%2!sU'!s[&!#zW'1!#zW=r!sLA3N!u[2!751:4B3Hu1!v6$B!#{xGx!tmHy!v|?!tG%C4Hf!Ji@$4C!sTED4Hx!;lA$4Di4E4Hx!;l]$4E!uY21!sb3!t~Ci4F5Hr!y3'Fi4G4Her!s4%G!t'Ci4H4Hgf!sT%H!u=2!sT6I4Hmg!sT%I!t&EJ2H!#}9$J!t$EK3E!,g-$4K!sSC!w4=i4L5Hres!w/%Li4M3Hk!s3%!7;lD4N4Hfr!sT%!7;mCi4O5He!|l$014O!wkEP4Hfc!sT%P!yECp!}#%B013lp!2dd%|f{O8p!y$JQ2m!t9%Q!t97!$,j0R3!tf'R!sSES3FF!sS%S!sSET2v6!sR$T!sREU2v5!sR$U!sREV2v4!sR$V!sREW2v!$-n$W!sREX2e7!sR$X!sREY2e!uR%Y!sREZ2e!uR%Z!sRE[2e!uR%[!sRE\2e!uR%\!sRE]2e!w~%]!sRE^2e!#4J$^!sRCpB013s!sxE_2!|7&_!sRE`2v!tL%`!sREa2v!s2$4a!sRA!|['i4b5Hpo!Jy:$4b!s['!|W;!sF+!#9G>0!tI?213!4xFrPfOO4O7fNQ2[fMO:SR{eQR{ei4c3LK!w,%ci4d3LV!s3%d!to+!#4z;e3VS!sS%e!uD7!sS1f3SP!sS%f!sSEg3CR!sS%g!sSEh4FR!tV&h!sTEi2HC!sR$i!x6Ci4j3Σ!t#%j!{:H!7{f-zi4k2!#;;%k!sd%i4l1p!7n#$4l!#:?$13w12!<'H$IO=i4m3SKCpB214m!sl$!9iV;!tX+1!tX7!9iQ3!sL4!zc21!zc81!sl?213!4O\$!4Op$8OCi4n5Hroom!u7$ni4o2U!sO$4oi4p3Hsk!s3$p!{A=!9fP$F0QF1QE~O1!88MRQ!9f:LE{!9f&6!=%:'O:eQ;gQ@X!&GO$R|!'~H%;fQR|!&B,%!%7F&Fk!&Qx/!s?,@!?-=-;fQ;g!sR&!&A~1@E!t7'f0O4!5'z>!=-VTQO7!uO3i4q2Ek!zX$q!#Ld'13F!9m|$1361113J!xP$FO!I=`s6!DO5$!=2a+!t`$r4Hchi!y6$ri4s5HAlo'!s5$si4t3INA!s3$ti4u4_H1!#;4$ui4v4Ok1!#<B$v!~[Ew4_H1!#;D$w!sTEx4_H1!~^%x!sTEy4_H1!#9z$!#I~Ez4_H!68d$4z!sTE{3_H9!sS${!sSE|3_!7Y5$4|!sSE}3_H!#@M$}!sSE~3_H!w2%~!sSD503_H5pB0150!sSE13_H!xB$51!sSE23_H!x3$52!sSE33_H!x2$53!sSCpB013L!sLHN!sLH!#StC!sR$Ep!1\@%eO7i543Es!}R$5!{J%!x_,!#?5=!xX-!sL?}!sLH~!sLCi554Hgo!tt%5!wIE65Hfile!sU$6!vWG!yHEp!yAHp!y:Hp!y3~!y3G!#VQ>2E!sLH!u48!#>S34!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sL?2136i574LOW'pB2157i584STKf!s4$8i592MI!s2$9i5:3STK!s3$:!s+%i5;3LcwpB015;i5<5Lcsep!s5$!#d6?012{i5=6Labov!#41$=!sVE>5Lmo!KHz$5>!sUE?6Ltrans!sV$?!sVE@5Lrefl!sU$@!sUEA4Lloc!sT$A!sTEB4Lpo!v8%B!sTEC5Lpush!sU$!#boD5D4Lown!sT$D!sTEE5Lperm!sU$E!sUEF5Ls!xC'F!sUEG4Lst!#9{$G!sTEH3Lmi!sS$H!sS?2!sS$I3Hbd!sS$Ii5J3Hcf!s3$J!vnEK3Hc!xG%K!sSEL5Hli!zT&!#9QCi5M3H!KOg$5M!sSEN5Hen!#X6$5!#:/'1!uh<O2LK!sR$Oi5P2LV!s2$P!u9EQ2CR!sR$Q!taER3VS!t_%R!sSES3SP!sS%S!sSET3FRS!sS$T!sSEU4ART'!sT$U!sTEV4Hr!#@y%V!sTEW2H!{U%W!sREX3Her!sS$X!sSEY3Hg!zC%Y!sSEZ3Hf!t$%Z!sSE[4Henv!sT$[!y>E\3Hl!#Gu$\i5]3H!#g'$5]!y@E^3H!:@A$5^!sSE_4Hc!-3V$5_!sTE`3Hc!sS%`!sSEa4Hfk!#J]$a!sTEb4Hf!#lz$5b!vjEc4Hfk!u[%c!sT?!vj%d3HA!#6x$di5e3LRT!s3$e!tdEf3LOW!sS$!#_3D5g5USP!#S&$5!#_5D5h3SPH!sS$!#_4D5i2LO!sR$i!sREj3LO!}[%j!y~Ek3Hf!#;9$ki5l3H!#uN$5li5m5Hfro!|t%mi5n5Huse!#7S$ni5o2H!#<u$oi5p2HA!s2$pi5q3HFD!s3$qi5r3HM!~_%ri5s2F!#4p$si5t4Hi!{r&ti5u3Hb!xi%ui5v3Hb!tR%vi5w2!#8`%wi5x2!tw&xi5y1F!s1$!$#T$]!s+$^!s+$_!s+$`i5z3s5!t0%zi5{3s3!s3%{!sF$a!s+$b!s+$!s{$3!uO$3e!s+$!5Sn$g!s+$!yN$3i!s+$ji5|3x!#wc$5|i5}2j!{t%}!sE$!Kb{$Ji5~2!#i9$5~i603mo!uy$60i613P!v-%6!50+$Gi623lv!vg$62i633cr!s3%3o").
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
  (* 1.4: the contract's frame is ERRNO_IV and its post carries errno's cell (law_errno_cellA) *)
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

