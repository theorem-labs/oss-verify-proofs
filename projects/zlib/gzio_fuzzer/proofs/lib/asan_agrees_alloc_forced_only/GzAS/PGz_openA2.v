(* SPDX-License-Identifier: MIT *)
(** * GzAS.PGz_openA2 — gzopen_okAW, the NULL return

    gz_open's section of record (the callees, the laws, gzopen's entry), gzopen's post [goQ] (gzopen_stmtAW's,
    for the entry), and [goS_free]: from the free of the state (0x87780, a0 = the state; a rejected mode, '+', or
    after open failed and the path copy is freed) through the runtime's free ([RtCalleesA.free_specA]) and gz_open's
    epilogue to the NULL return, refining [gfree (Some p) ;;; ret None] by 0 bits. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS Arr
  ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA KitA WalkA RtCalleesA IcptSnA ImplMAW
  GzContractsAW GzOpenAW GzLibContractsA RzCPSI WPathA GzOpenA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzWriteCallsA GzPotA GzSzA GzStrlenAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import PGz_openAW1 PGz_openAW2 PGz_openAW3 PGz_openAW4 PGz_openAW5 PGz_openAW6
  PGz_openAW7 PGz_openAW8 PGz_openAK0 PGz_openAM PGz_openKit
  PGz_openA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGz_openA2 () := KReplay.lz_vm "#%lrI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K!td=N02!sD=8positive!sKI3!v<<6option00I!uxh4GzAS;PGz_openKit8goA_junk00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uKG1I!sw:?!s<23Run6config!xXk!u^$:!u^'A13goIK!z@A2!z`=prod!xz/!sF81C56Stdlib6ZArith6BinInt1Z3add!uMi2Gz6GzDe!sc$en!z\>Z02!tAs=GZ_STATE_SIZE!vlB1!tLi3Lib4Step8rw_cells!s~m6ImageA5asegs!vi@3C!}3vAW17goA_fr!vJkGzA?GzLibContractsA;errno!vX$A!vXm3Arr5u8arr!yzl5GzRel8gz_bytesC!yt;3app!wr@1!wry6!wr%in!~D<2lt!sB>e!#3d15Logic2or!#;@-!s@/eq!#5bj!}x,7GZ_READ!s~s8GZ_WRITE!uA83and00!#5t<pow!s^,5Lists7ListDef6Forall00C!#=A?7Z_to_bv!#6csLOOKC!uJ8no!x\=3sub!#@?s9rt_creditK!u\k;Gz!#30'5gz_fn01!x03Peano2le00!}I<6length!uht7rt_live!tG23Nat!#<@l3Lib2FP4frm!#E;t4ASTA!#A<J5State5Model!~s:4True00!sxK>Riscv!sE+=machine_state!#3dj3Lib6M!u2$2MS!szm5Frame3mkR!tvt6ret_pc!#@P;!#HB&!#Axi6Common8PropExec7seg_rom!#4\k9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_sep!w=wlaw_perm!u3{own_write!u3|ush!xC{po!w:w?law_frame_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|x%;!t2g!#W-123GoS5Entry3goQ!#9xC1I!u`k!#FP&gzst!#Y[yM5goM_g!t&i3GzA<!#Ev,A8ERRNO_IV!t-jLib3Mem7!#:po!#b?-ART!tym!#AD%stkC4!#K<%!#M@$4List2In!#S7<fst!sC=snd!sw74incl!#^N;3nat!#eiu9rt!#3M$s!t%t6rt_sp0!s~xv!#<$j!{Y49live_keep!#4;~ntry9goS_sp176!#So@;bv_unsigned!tb~!tb$7goS_usp!|Ss?stk_of_!#b/'!#Tu:6of_nat!tNnCells:!tD$_size!}1+9micromega;ZifyClasses7rew_iff!sMB5mkrel!u=34Znat5Nat2Z6inj_leK!#\V:1!t/B6mkapp2!t0+5!t/$8PeanoNa!#T?+!tP=7inj_!#Tbk!}7-:FRAMES_MAXK!#4]?2!sEA1!u3>9is_nonneg!yA<>pow_po!sND:pow!sJ'!w:59SatDivModCZ_mod!sP&!s{C6modulo!#7U;:comparison!#_m=7!sL%eI!tf5:ZM!y,,!s\$!x%$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#r:<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!#vI>!sF$1!t@A=!t@0C!y}<4find!#f=78eq_ind_r!#4?s7call_ok!#ATtSTACK_WIN!t%t8RT_!t+$!#7EtU!u+%TOP!#i+w9gz_callee0;!#3WE8!}/I3!#;p9x!#scj!u<27gz_post!#Duy5env_A!u0x5ow!#D8~!#D8%3goR!zYurt_after_fC!#jnX6ms_mem!yC83and0!#}nm5WalkA9asta!#Ze$!tC76!#5+$!#yF9x!#yFm!xr0keeps!zzz4TP_A!}l+7Sorting;Permutation!s2/03C!sQ?B!s2-_!#yP$!v0x9!v0$_ni!t,j!#Y^2;goM!s1$_ok!#5LE5!sJF3!#5/x!ts&!t'x6api!t&l!w%39goM_fre!#j4m!v70mode!u3pW5GzSzA5sz!s}q6GzPotA9pot!v-~3gzf!#80j6D_defs7!#af$A!#dph!#Tm+4cell00K!s}x2!{4y7goM_!w%l!$D233ga8!t%z4ga4!t&~56!t&z5ga13!t'~152!t'~60!t'~68!t'~76!{J}4!u-~0!v3~12!u0~14!x=~17!{L~184K!#Ve?!#^&/!#ZRD5Psatz06!sOK2!tLN!#[Q6!#_2+3!sD@1!#RSH5!#\9D7!sIE4!#L|+!$Bh82!#b_<div_mod!$AM<mul!sC=div!sC<=mod_pos_boundK!#dWF2!#O=7!$</$!$QRm9LiaTuning9zify_done!#H}E6!w,C!#WOl!$Mo$5fp_of!unm!#qA$9stk_merg!$+bi!#PM3@!#v@'_perm_rI!v5nLib6gzmode0!#;vz8goA_fu!#Q^m!u-%7pm_mode!u,wAW47goA_dir!u+r8pm_leve!v+s;pm_strategy!v0y59goA_set32!|Rm!$]n%o!$]nn1A7D!#h>&SP_GUARD!#LYx!#dyx4cst!#lCuf!#}F%!|=y!y3$pm!#Wsp!}F4rej!#q,A!#Q4x2:goS_lv!#o|xfdfs!s;$!#::mRzCPS:mat_stabl!xez2!xe$flags!xez6goA_s!|wj1A6Shadow3SHB!$#r<shif!}8k!#6D36GOA_RP!xYjGzA6ImplMA6i!s,$!#[qmNodes4n!#>Zm!#j94obsF!#q1~ntry8!#h9&!}pt:af_sp0_win!#xi~lee!#K~F5!#K]<mod_add!#HdE7!#q075Fals!$^mo!#Gc$7outsid!$MEl!$lS,NONE!s~s9GZ_APPEN!$mUl!#CE$9pm_direct!#r\'4Bool!s'$>orb_false_elim!$FH<orb!#Pk<eqb!s`<4and!sD>negb!#wT79!y-$_in!#|-~!}{$:goF_evt_eqC!%&1M9cfg_mod!#H>j!$,H-entry_!$%%j!#8w9O!z#r8gz_oflag!s~r:pm_cloexec!t$r7pm_exc!#MGvnonbloc!#F1y58GOA_OPEN!#<+l!$%z$8asta_pin!#76l4Exec3ev!{4{7goA_w5c!v%s3p!%#u=3gt!$y{i4Spec5Monad1M!syt5mb!$B~>3sum!$-wm5GzOps6c!#AJ$!#7^~try6goM!$%tn!u3%5gbind!s{tfree!s{r4gret!{[s<!#Ib$_ca!%4Ak!x0218goI_env!t,j!#N8+ac!~bj!$^t/ng_class!#nwJ4!#Gu=3Pol!#n07!#GR2:!sJ<!$MH$2!sjF2!y2s=pin_!#VPr!t++>pin_!#VTr!#]<-rt_ce!$9'j!u-,;!s~&_vsh!$[0A;!$\`%_re!$j0t8LIVE_MAX!$NQ8!tE%fl!tqB3inj!sI68ZifyInst7Inj_Z_Z!$^sDapp!#3Fm8Gz!w4$S7asta_eq!x5j!%-5+;!%-5$_even!#yrM3!#5{}call!#<4~ntry<goS_fr_carr!~2mP6GzCall>!$g,&!sS%!t-u!$D:$!sP$_iv!$Ph8or!#zN92or!$Jdm!tb';u8arr!ugz8!ua%on!z5n!#eL-7goA_len!#3K77f_equa!$#M<8eqb!#3l$!$n|~!$n|&toA!#E:~!#E:%S_ok!v+85proj!#t_m3Mem8bytes_a!#C^s>!#=N'_true!t,s?!#=O+!t-x!$TI$!t$w:!#Fo%!#QV{7;GOA_FREE_RQ!t1z9!t1'F!t/y!%Se$mi!%ILm!#e|$5munch!s|tw!%6Jl!v%9w6f!#4%~!#4%'wA!%$&~!%$&'free2".
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma goS_site_free : In GOA_FREE_RA ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_FREE_RA. repeat (first [left; reflexivity | right]). Qed.

(** The level and strategy parse_mode leaves (the last two conjuncts of [pm_ok] in projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzOpenLoop.v). *)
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
  ImplMAW.implMAW asegs nstep obsF act s Q c -> implMA asegs node nstep obsF act s Q c.
Proof.
  intros nstep St A act s Q c H Hpre T c0 E Hk. subst c0.
  apply (rz_conseq' asegs c (t_alt (fun _ : list bool => T))); [| exact (goS_t_alt_const [] T)].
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
Hypothesis Hcpc_f : cpc_of CFree = 0x58868.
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
Hypothesis Hlaws : env_laws asegs addr env frame client.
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
Local Notation gzf := (GzContracts.gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation implMAWk := (ImplMAW.implMAWk asegs nstep obsF).

(** ** strlen(path), malloc(len + 1), snprintf, open, the lseeks *)


Hypothesis Hcpc_s : cpc_of CStrlen = 0x47180.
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

Hypothesis Hcpc_m : cpc_of CMalloc = 0x5886c.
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
  /\ (exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]) /\ sz_ok r /\ pot_fresh r.

Definition goQ (r : option G) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (env_A Σ') frame cra (wz usp) gp tp cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11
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
  intros st st' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree asegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c st st' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c st sp) ltac:(lia) I).
Qed.

(** gz_open's frame cells (above the callee's sp) across a call. *)
Lemma goS_fr_carry : forall st st' m1 m2 X cs, frame c st st' m1 m2 (wz (usp + -176)) X ->
  rw_cells asegs m1 (usp + -176) cs -> (cells_size cs <= 176)%nat ->
  (forall x, usp + -176 <= x < usp -> outside X x) -> rw_cells asegs m2 (usp + -176) cs.
Proof.
  intros st st' m1 m2 X cs Hf H Hs HX. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree asegs m1 m2 _ cs H). intros x Hx. eapply Labove; [exact Hf| rewrite goS_sp176; lia|].
  apply HX. lia.
Qed.

(** The free of the state from free's entry, gz_open's epilogue, the NULL return. *)
Lemma goS_free_e : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells asegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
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
    pose proof (stk_of_rw_cells asegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add goA_fr1] in Hsfr.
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
        apply (stk_merge asegs m2 lo (usp + -176) usp); [exact Hstk2| exact Hsfr| lia]. }
    split; [rewrite Efr', EfrI; reflexivity|]. split; [lia|].
    split; [rewrite Esp', EspI; reflexivity|]. split; [rewrite Evsh', EvshI; reflexivity|].
    split; [lia|]. exact Hlk3.
Qed.

(** The free of the state from its call (0x87780), gz_open's epilogue, the NULL return. *)
Lemma goS_free : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells asegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> bv_unsigned s0 < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 s2
                             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_FREE) fc' None m1 (seg_rom asegs))) cf ->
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
  rw_cells asegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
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
  exists sl : list byte, bytes_at asegs m (P' + zlen bs + 1) sl /\ Z.of_nat (length sl) = (- (P' + zlen bs + 1)) mod 8.

Lemma goS_slk_of : forall m P' bs, str_slackA m P' bs -> goS_slk m P' bs.
Proof.
  intros m P' bs (sl & Hb & Hl). exists (firstn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl). split.
  - rewrite <- (firstn_skipn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl) in Hb.
    exact (proj1 (proj1 (bytes_at_app asegs _ _ _ _) Hb)).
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
  apply (bytes_at_transport asegs W m m' _ _ Hb MU). rewrite Hl. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  clear -HD H H0 H1. induction W as [|[l h] W IH]; cbn [disjoint_from] in *; [exact I|].
  destruct HD as [H2 HW]. split; [lia| exact (IH HW)].
Qed.

Lemma goS_slk_frame : forall st st' m m' sp X P' (bs : list Z), goS_slk m P' bs -> frame c st st' m m' sp X ->
  client c st sp P' 16 -> (forall x, P' <= x < P' + 16 -> outside X x) -> P' mod 8 = 0 -> zlen bs < 16 ->
  goS_slk m' P' bs.
Proof.
  intros st st' m m' sp X P' bs (sl & Hb & Hl) Hf Hcl HX H8 Hz. exists sl. split; [| exact Hl].
  apply (bytes_at_agree asegs m m' _ _ Hb). intros x Hx. rewrite Hl in Hx. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  exact (Hclkeep c st st' m m' sp X P' 16 x Hf Hcl ltac:(lia) ltac:(apply HX; lia)).
Qed.

(** The stack guard's cell across a call. *)
Lemma goS_ssp_frame : forall st st' m m' sp X, frame c st st' m m' sp X ->
  (forall x, D_iface.SSP_GUARD <= x < D_iface.SSP_GUARD + 8 -> outside X x) ->
  (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) -> (exists g, ro_cells asegs m' D_iface.SSP_GUARD [C8 g]).
Proof.
  intros st st' m m' sp X Hf HX (g & Hwf & Hb). exists g. split; [exact Hwf|].
  apply (bytes_at_agree asegs m m' _ _ Hb). intros x Hx. rewrite (cells_bytes_length _ Hwf) in Hx.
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
  intros X a s Q cf H. apply (implMAWk_of_implMA asegs nstep obsF).
  - intros tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - exact (implMA_ret asegs node nstep obsF wk_obsF_refl a s Q cf H).
Qed.

(** gz_reset on a handle with no message: no machine step, no bit (plain GzOpenP.go_reset_ok). *)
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

(** gz_open's return with the handle: gzopen_stmtAW's post for [Some g] (plain GzOpenP's go_gzf). *)
Lemma goS_fin : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St)
    (m : mem) (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F2 : bvmap 5 word) (fc2 : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells asegs m (addr p) (goA_fin md fd dir lvl strat (addr q) w68 w72 w80 w88 w104 J) ->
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
                 cs10 cs11 t3 t4 t5 t6) F2 (ret_pc cra) fc2 None m (seg_rom asegs))) c3 ->
  goQ (Some (goM_g p q path md fd dir jk start lvl strat)) st c3.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openA2 ()) [] "#,|mp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p'4p,3ptr!s+%g0000S10g000PS11O1Q1!s%6g000nS12p,2RTO1p,2Stg002CS13g002fS14g003DS15Q!s%1g003iS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004NS1>Q13Q14Q18!s\%?O1pB1!tx$@Q10Q1?O1S1AQ!s%0=!s%/g0050!s:2!s%>g006RQ!u:$7>S1B!u1$!u%&CO1Q1=O2S1D!te':!s@%Eg007cg008XS1F!v3$!vz'2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!vu$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg00:2S1Gg00:RS1H!t?%Q11O2S1Ig00;2S1J!s<+fWg00;RS1Kg00;oS1LQ11fVO2g00=DS1M!u]%2O4Q1GQ1IQ!sb/Xg00=bS1NO4g00?@S1OQ1IO1S1PO3O3fNfMfLODg00?`S1Qg00A8S1RfMQ1K!u-%g00BOS1S!y&1BQ1CO1S1TO1!s$%S1UO1S1VO2S1Wg00BmS1X!v^&fYO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fLfKfJfIfHOC!uR$DLfNO1g00F2Q1RfO!tJ'Z!s;$GFg00H^Q11fY!vE$1g00I;S1YQ1OQ11O1O3O3O1O4Q1QQ1RfP!sf'\!sf$IYfYfXfWfTfS!s@'[O1!tP%fGfFfEO<!tV$K8S1ZQ1Y!sL']O1!wq$KTS1[!vt$!s>%^O1Q1M!vq1!s%+6!vs'\O1S1]!w',^O2!y_$O2Q!t40^O1O2Q!t/0_O1Q1KQ!yE%^O2Q!y@,!sj'g00L0S1_!s_1`!s_/_!s_3!sJ%a!t>5aO1Q!tn%!sm+O2O2Q1_g00LJS1`!sv$g00LdS1aO3Q!s8,N<O3!t]$OUS1b!s~$Y!tI%Z!sF$P0S1c!vM'!~3&d!s6$]O1S1eO2S1f!t<&!s}'Q1S!sR%3!s;0Y!tG,!uO+3!sa%!tG'^O2S1gQ1Zf^Q1cQ!t8&B!t;&hO1S1iO2S1j!s]/!t;%!w/%[f^!sY'7O1S1k!v%'bQ1g!sE,7!s=%g00PMS1l!#7Q&b!xI%f0!uv%0!y=-;!xx&2O2i202chpB0120ffO3!s[$!wy$g!wy&9O1S1mO2!ue&gQ!w;%b!s6$=fYg00PnS1nQ1<!vJ+2!sH,1fe!va/!s]'XQ!sX$g00QT!sU/=fW!s@%fd!s=%!s:$V!s:%Q1YO2O3S1oO2!s$%!#8[$g00RiS1p!t?&h!tq$O!uz%o!tW0!w},f!s3$!sj,!s=&i!uU,_!su,!xO'!s8,!uH'!v6/!s:,!sy'[g00SBS1qg00S_S1r!#8-%3Σ0O2p,5cr_ofg00U:S1sO1O2S1tQ!sM&fc!xE&VWS1ug00W1S1vQ1H!xP%O2S1wg00WQS1x!sW%d!sW&XjS1yQ1vQ1wQ!sB&!tB'S1zO2S1{p,5lv_ofQ!tE'|!s`$YAS1}fHO1g00ZSS1~!t#%fg00[iS20g00\_S21pB0!vR%g00];S22g00^BS23g00_VS24!#7O$!w}%!#8P$O2S25p,2gpp,2tpfXfWfV!#7p-!sS'!~V%pO1O2fUfTfSfRfQfPfO!#89aNfMfLfKOOfJg00`jS2!sZ$raO1fIg00bBS27Q1=O1S28fdg00bdS29Q1RO1O7O2fHO5p,5Hlawsg00dBQ1R!#>%I6clientO8Q1bg00e^!sa83envO5S2:!sL%g=!sL@;!sL%hX!tR@O5S2<!sP%j9!ss:4S2=!sI%kU!uJKO7S2>!s[%m6!s[CO6S2?!sS%nR!uK@@!sL%om!sL<!tO+6S2A!sT$11P!sQ&!sK$!sE&3S2B!sE%32!sE9C!sE%4U!sE9D!sE%67!sE9E!sE%7Z!vMB!xi'6S2Fg019<!uPD!sZ,7S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2Sg01:`S2Tg01<DS2Ug01<f!tF+DSp,2ISO3S2Vg01>=S2W!sC3fsfrfqfpfofnfmflfkfjO=O2fhfKO3f0Q2:Q2SQ1bQ2;Q2RQ2TQ2UQ2VQ!sq6wfvfuft!sy/!sq$lfO!sq%!sh$1bQ2<Q2Q!sq@{fzfyfx!sy/!sq$pfS!sq%!sh$1bQ2=Q2P!sq?p+01@f~f}f|!s|/!st$tfW!st%!sk$1bQ2>Q2O!stCDp+01Cp+01Bp+01A!t02!t$$xf[!t$%!sw$1bQ2?Q2N!t$CHp+01Gp+01Fp+01E!t<>!t4$|f_!t4%!t'$1bQ2@Q2M!t4CLp+01Kp+01Jp+01I!tHAO=O2!tG$fc!t:%!t1$1bQ2AQ2L!t:CPp+01Op+01Np+01M!tNA!t:'Efg!t:%!t1$1bQ2BQ2K!t:CTp+01!s0$Rp+01Q!tNA!t:'Ifk!t:%!t1$1bQ2CQ2J!t:CXp+01Wp+01Vp+01U!tNA!t:'Mfo!t:%!t1$1bQ2DQ2I!t:C\p+01[p+01Zp+01Y!tNA!t:'Qfs!t:%!t1$1bQ2EQ2H!t:C`p+01_p+01^p+01]!tNA!t:'Ufw!t:%!t1$1bQ2FQ2G!t:Cdp+01cp+01bp+01a!tNA!t:'Yf{!t:%FQ2Gf}Q!#T<~!#T<-!#S;4p+01f!#Lp'p+01e!#Ls/4!sY9gQ1NO4Q!#S_$!u[3DQ1b!u/'!v:%!sD%!sq<!tL-f!tLGh!tL/S2!#Ht%Q1WO2S2Y!u`$!#O[$7!tX$!v['!v@,!ta$!vE$!tf$25g01?YS2Z!sX$g01A9S2[Q!{j%\O2!s;%BOS2\!w4%!xJ'\O3!sB%CdS2]!sW'!tK$Q1WO4Q1bQ1l!u9$Ig01E8S2^Q1wQ1J!#GE$!xU&g01EOS2_!u\+f0O3O1g01ElS2`!s=14S2a!#GW'+01_O2O3i212pnpB0121Q2X!te'FIS2bQ1w!yP/1cO1!sf/^O2S2c!#Jm$2b!#I0$g01FbS2dO2S2!z'21c!tg$GAS2f!sj1g!#KY%u!#IK%2cO2Q!#IY&!tP3O2S2h!sA$IQ2X!#M>$Q!#Ls%0Q2eO1S2iQ2gQ!t4'!#J9&2j!#Nu,g01H\S2k!tW/Q!s5'!sX+l!sX,Ag01J4S2m!sX1m!sX2nO3g01KLS2o!}K'!wo$Q1zQ2cQ1PQ2XO6!#OF&!s$1!#39Bi!{%$!{a$!{X$p+01ep!#3R:!#39&!z,$AO3f0!|i1!#3n$!|69i!|i0h!|iGj!|i/Q!|[K`!|[+_Q25Q!|V&Q!|Q+_!xJ%!|L-!uS$_!z3&!|G'_!|G9Q!|B%!{\1bO2S2pO3!{Y&!uC;!uv-i!uvGk!#3a0q!{},!|R@aO2S2r!sS+!|B7Q!|=-!sU$s!|=3r!|=%!{},q!{}02iQ2sQ!{e0Q!{`-aO2Q!{P0Q!{K-!sC$nO3Q!{67r!{6$q!{6<!xe<a!xe+`!xe8`!xe4!{?$`!xe2`!xeNcO2!xbAk!xb0j!xbGl!xb1t!xb?2p!xSL!z`$u!xS3p!xS3t!xS4u!xS=b!xS?b!xS?p!xS$t!xS9!#4aBm!vE$!v}$!vt$p!#4u?!#4a&!x[$E!#4a$!yV8c!yV+b!yV8c!yV4!t/$c!yV2c!yVNfO2S2v!yYAn!yY0m!yYGo!yY1w!#3=IeO2S2x!yhL!sU$y!yh3x!yh3w!yh4y!yh=e!yh?e!yh?x!yh$w!yh:!x6/d!x64!yD$d!x62d!x6Ng!~fCo!x30n!x3F20!x31z!~f@v!w|L!z1${!w|3v!w|3z!w|4{!w|=f!w|?f!w|?v!w|$z!w|7!~dB2!vC%!v{$!vr$p!~x@!~d'!xY$I!#L]$!y#'f!y#4!sZ$g!y#2g!y#NjO2S2|!y&@22!y&/21!y&G3!y&1}!~7JiO2S2~!y9LiO2S30!y93~!y93}!y9330!y9=i!y9?i!y9?~!y9$}!y98!w|1!x]$h!w|2h!w|Nk!}}B23!wy02!wyG4!wy031!}}@|!wjLjO2S32!wj3|!wj231!wj42!wj=j!wj?j!wj?|Q1PQ31!wj5!}{C5!vA$!vy$!vp$!~7A!}{'!xW$M!}{%!xm,!~V$j!xm2k!xmNnO2S33!xpA6!xp05!xpG7!xp14!}kJmO2S35!y#L!sU$6!y#235!y#34!y#46!y#=m!y#?m!y#>35!y#$4!y#6!wc/l!wcNo!}RC7!w`06!w`G8!w`17!w`?33!wQL!y^$8!wQ33!wQ37!wQ48!wQ=n!wQ?n!wQ?3!wQ$7!wQ3!}PC9!v?$!vw$!vn$!}dA!}P'!}c$Q!}P%!xT'n!xTM22O2S39!xWA:!xW09!xWG;!xW1:!}9I21O2S3;!xfK!sU%<!xf3;!xf3:!xf4<!xf<21!xf>!sC%!xf;;!xf$:!xf4!wIC3!|wC;!wF0:!wFG<!wF1=!|w@9!w7L!yD$>!w739!w73=!w74>!w7=2!w7?2!w7?9!w7$=!w71!|uC=!v=$!vu$!vl$p!}1@!|u&!}0$1U!|u$!x:@5O2S3?!x=A=!x=0<!x=G>!x=/!x:@?!x:L!ty$@!x:3?!x:2!t];!u8-=!u8G?!zO1A!y84@!y8=5!y8?5!y8??!y8$A!y82!#48F6O2S3B!vkL!sU$C!vk3B!vkG?!vk0>!vkG@!vk1D!vk4C!vk=6!vk?6!vk?B!vk$D!vk/!|{CA!t|$!u\$!uS$p!}7@!|{'6p+01Y!#:r$!wnC8!$<F&!wkF9O2S3E!wk2!sr-!sF$F!wzGB!wz0A!wzGC!wz1G!wz4E!wz=9!wz?9!wz?F!wz$G!wz0!vKI:O2S3H!vK=!sF$I!vKGC!vK0B!vKGD!vK1J!vK4H!vK=:!vK?:!vK?I!vK$J!vK,!{ECE!tz$!uZ$!uQ$p!{Y@!{E':p+01]!{E'!wNC<O2!wK==O2S3K!wKGF!wK0E!wKGG!wK1L!wK3!ts-=O!#RD<!sC%!wW;=!wW?K!wW$L!wW-!u~:>O2S3M!u~GG!u~0F!u~GH!u~1N!u~>>!u~?>!u~?>!u~?M!u~$N!u~'!zUCI!u+$!ud$!u[$p!zi@!zU'>p+01a!#@q$!w%6@!uk%!v~CI!v~0H!v~GJ!#@k/!v{=A!v{?A!v{?A!v{>!uY-AO2Q1P!ts<!uN-I!uNGK!uN06!uP>B!uP?B!uP?B!uPIB!uP>K!uP0J!uPGL!uP5!zRCM!s^$!t>$!t5$p!zf@!zR'Bp+01e!zR%!vS3D!vS?E!vS?E!vSIE!vS>N!vS0M!vSGO!vS6!u17F!u1?F!u1IF!u1>O!u10N!u1GP!u13!x\CQ!s\$!t<$!t3$p!xp@!x\'Fp+01i!x\'!v41H!v4?I!v4II!v4>R!v40Q!v4GS!v44!tj7J!tjIJ!tj>S!tj0R!tjGT!tj1!wvCU!sZ$!t:$!t1$p!x2@!wv'J!#bt$!wv'!um0L!umIM!um>V!um0U!umGW!um1g01Lm!yb%g01NWS3OQ1<Q2YO2S3PQ1WO3g01OA!z,&!sD&5O2S3Q!$Zn%3g01Pi!#_?$2NQ1WQ!$kq'p+02Z!$kttp!|:;OCS3!tU$0O5!#`{'!tb&KQ1Wg01RIS3Sg01RiQ3R!$d+%4g01TDS3T!#=m7QO2O2S3U!#=pDZ!wU0Y!wUG[!#=p0S3VO2S3WO2Q1[Q3SQ3UO1S3XQ1KQ3SQ2hO1S3Y!s?$VO1S3ZO2S3[O2S3\g01TkS3]Q2dQ11Q1uQ3SQ1[g01UPS3^Q3UQ3Xg01V2S3_!x:$XO2Q3WQ3[g01VLS3`Q2d!s%&!$x5+1W2S3a!t@$!s%$1Kg01WRS3bQ2hQ3YQ!ss&!yG$cQ3VQ3Z!s:'ZO2OBO<f@O4Q3\Q!v~:R!v~%dQ1|!um,dO1S3e!um&1{O1S3fQ3S!$c501S3gO2S3hO2S3iQ!ur4Q3^Q3dQ3e!t_'eO2Q1|Q3hQ!uc7Q!u^1Q3bQ1{Q3f!sd'fO2!tN0Q3g!sA'!tU$jOBS3kO<!#L'$4Q3i!ui'yQ1vQ2eQ2jO2S3lp,5fk!$eK,3mg01X5S3n!uw%!ul%3lO1S3o!ul%!sV-1S3pO2S3q!sK$n!sh%r!ut:mQ3q!ucK3lQ3o!uH'o!uc$!tE,Q3p!sA'pO2OBQ3n!tN'!s>'!t\'O<p,4FRB0O4S3sQ3r!u}%g01YQS3tQ3tg01Z0S3u!uD%v!$hS1!uy$d!vs&w!uO:v!sI$!tG$1d!w_7j!tU$Hlv2O4S3xQ3wg01ZOS3y!yf&z!$qV$!xF$S3{Q3y!yt4|!sI'!tY$}!sI%!wQ1~!sI'pO2S40Q3y!{H5X!{H$41O1!sS'SQ41!ua$!sU&!#3W9b!#3W/a!#3WFc!#3W142!tD02!tD'!x#$!s>+!y]&43!sA$lO1S44!sD'oO2S45Q3y!#4,$46!s?'YO2S47g01[4S48Q1dQ1iO2S49!$sx$!w^$S4:!sU&!$DL$!s?%j!$p%&S4;!s/'<!sN'!s\$=Q21g01[\S4>!t$%f1O3!$n,$i222HapB0122S4?Q!sS$!sd'jO2S4@!s{%pB1!sI$Ag01\@S4B!#:P$Q1mO2S4C!sY%!$nT&!sg'!sB$D!s4%g01]1S4E!s^0FO2S4G!t0+!u3$HQ!uw&eO2S4IQ!ul,e!ul,f!ul,J!s/'K!u4&!u\&e!u\,!uV'L!uV1fO2S4M!uV1Nf1Q3_g01]QS4Og01^7!vh'O2Q4:eS4PO1S4QQ4Jf5Q!s3%RQ4;!|L$!sW$XS4SO1Q10Q4SO1g01_DS4TQ11f!y-$Ug01_bS4VQ11!sE$`@S4Wg01`dS4X!s;'aOS4Yg01anS4ZQ4Zg01bNS4[g01bnS4\!#9G$cYS4]!tH$6O2S4^g01d<S4_g01dcS4`Q11Q!s+&^g01eFS4a!sU$VO2S4bO3S4cQ!s9&MQ1UO1S4!yJ$eO3O4g01eiS4fO7g01fIQ!tl&Q4[O2S4gg01fkf0f2!vO%g]S4hg01h=S4!z^$`Q!s6%]f0f!v[$iO3dg01iI!t>$Yf1O3O4S4ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!xD$6!sr$`Q11f0!~@$Kf0!uU&kQ4d!#uC$1126f!$\N%O1i277__arith!sw$7i288__sat181!s8$8i29!s8&78!s8$9i2:!s8'7!s8$:!s>';!s>'9!s8$;i2<!st'0!s8$<!sz'=5cstr6!s5$=i2>!s5$5!s5$>i2?!s5$4!s5$?i2@!s5$3!s5$@i2A!s5$2!s5$Ai2B!s5$!t|%Bi2C!s5$!t=%Ci2D4cstr!s4$Di2E4Hlv!sB%Ei2F4FRB!s_%F!s:'G4Hbd!sH%G!vk%!}\'KQ1W!ve$S4lO3g01ihS4m!yg$lQ11!#DG+QQ1Wf0O4i2H1z!w`$Hf!sl&f0O6!sO,PQ1W!wP&4p,5CALL0g01jF!#81$!$a@%2m0Q25!$Ty$5Q!$,''!$ac$2loQ3QO4S4nQ1!%'j$qQ2lg01k_!%/h'S4o!sC'K!s9$g01m:O2Q3QO2S4p!sC+Q3QQ1mO2g01nTO2S4q!#Ho%4E!sA'S4rQ1YO3S4sO2S4tO2S4uO2S4v!#LYB_p+02^p+02]p+02\p+02[p+02Zp+02Yp+02Xp+02Wp+02V!#LY&Tp+027O3f0Q4nQ4vQ1bQ4oQ4u!t=Ccp+02bp+02ap+02`!tQA!t='!tP$;!t=%!t4$1bQ4pQ4t!t=Cgp+02fp+02ep+02d!tQA!t='!tP$?!t=%!t4$1bQ4qQ4s!t=Ckp+02jp+02ip+02h!tQA!t='!tP$C!t=%qQ4sp,6Hstk_cg0200S4w!#=S%KQ4dp,9cstack_ofQ4wO1O2p,8!s8+!#B2$p,5HcstkQ!sa+Y!s^6!#Hq:f!#@O$x!#LqD!$J3/2nO2S4y!#@CC30!#@C2zO2S4{!#J,'4xO1S4|!{_$!#@V$zO1S4}O2S4~O2S50!#DT84xQ4|!#DT%4|O2Q4{Q4~!#G6J!#LN%cQ4zQ4}!sm'}!#LC%UO4Q50!vP;gO2S51O2S52Q1|O2S53!uB&52O1S54Q3hO2S55!u/952Q54!t@&54!#K|+!#J|$22O4Q55Q!#H'%xQ3wQ3zQ3{Q3|Q3}Q3~Q!#E`9m!x7$56!#D&-56!#E`-!wV$6O2S57!sK07!#F,D38!xk/37!#F,E39!xh258!tD08!#F,/43Q44Q45Q46Q47Q4B!#5B'59!s['QO2Q!#CE&Q4rO2S5:!#C2/5;Q49Q4<Q4?Q4AQ4CQ4HQ4IQ4KQ4LQ4NQ4QQ4JQ!#AV,Q!#AQ-Q4UQ!#A='21QS5<!#?J+YQ4Z!s%$[Q4W!s=9\!y[$!#@L$YO2S5=g0225S5>Q4^O4Q4fO7S5?Q27Q4ZO1Q5?O8Q4gQ4jpB212!#<J$!#<_$5!#?3,[!%=9%S5@!s3&!z;$A!#DW,6f0!yw$!xS'DO2O1f=O!#=6$!#>_$!#>w%!s+$:!s2-;!s+$!#>S'I!#>k&!sb%Ii2J5cstr!sk%J!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s2-G!x4'yO2S5BeQ5Bg022\S5CQ!%PH'!s0/bQ!%9_&0Q20Q!%9U'22Q1bg0236S5DQ!%0F4g024SS5E!$xqA!$xi;f1O9!$_g&Q1>Q2VO1S5F!#^5$Q!%:L-!#^Bm!$z,32loQ2ZQ1OQ1wO1S5GQ5Fg0260S5H!#:83,7dblocksp,7i!s0%f0O6i2K1r!ym$KS5Ig027KS5J!#;#>33p+032p+03!#7q$p+02op+02np+02mp+02lp!#;O'O=O2S5Kp+02hf0ORg028oS5L!vf&Q3Q!u?$!uI$g02:KS5Mf0O1O6O2i2L3ms'!tm$Lp+02J!#BE$!#o^/f0!#o[-[Q!%A>,0!#mg7!sW%!#jV6!s@%n!$#B8!|{%NO!#8,$!#fB65NQ1PQ!wBI!w$@!v{Lp+02i!w$%OO6!$790i2M3Σ!v[%Mp+02gg02;IS5P!|C'!s;$!|F5Q!|A8Q!|<]!xj$!|?-!|7~!|7@5GQ5IQ5JQ5O!uq$f0ORQ!zH&!tr$!zK0Q!zF,!z?%S5Qp+02I!zB6!su$!zE&S5R!zH4!sF&O2S5SQ!#u76g!zQ&S5TQ!#p@6g!zW&S5U!wh$!#mZ751!z>j!z9L!xH%=O2O6O6S5VO2S5WO2S5XO2S5YO2S5ZO2g02;d!z0:1`Q22Q23Q!%Ip'!y'0!#KE1,!%Ik9!u'$O1!#Gq$Vp!#qt@,!#nHb!#rZ3!s7$KQ!%J5+p+02JQ!$F}$eQ!%J%,Q!yZ&p+02!|}%!uvD!#NB-!uv?2!uv'!#Nd$p!u{<!uvd!#uW2!uv%L!uv2K!uv&f!uv,f0O3g02=>!ujC!#Q3-!uj?3O1O2S5!sU$!#QX,p!ur7!umd!#xK2!um%M!um2L!um&g!um,S5\!#6X}j!#6X~!#6XR!#3\>4!#>{O!#:t$]p+02i!#7O2j!#7O:i2N2mspB012NQ5P!w6xi!#:h~!#:hS!#B7$Q5\!v@1i!v@3Q5\O1S5^O6S5_Q5C!%ns&2=ZS5`!%o+%!s/~!s/ADQ1D!s/$EQ1E!s/$@!s%$b!#5vE!#:7-,!#32=E!#5v&!#Z:B,!#3/b!#\K2!#3/$_!#3/1^!#3/$39!#3/+!u^<fAf@f?!uU/f>f=f<f;f:f9f8f7!u+af6f5f4f3OOf2!tu-f1Q28f0!#:_,!#G@$}f1!#N<$!|X`3;!{F$+03:f0!#@EfEp+03Dp+03Cp+03Bp+03Ap+03@p+03?p+03>p+03=p+03<!#3g$aO6!w0%!%<A&@!%6Z;3:!|[$f0!%0#,g02>4S5bQ1RQ5G!sF&O4S5c!}T$a!uT&f>O4!#Hh-O2m!#Hg$OO2i2P3fc!s5%PO2i2Q2F!s4%QO2i2R2t6!s4$RO2i2S2t!#U[$SO2i2T2t4!s4$TO2i2U2t!$^b$UO2i2V2a7!s4$VO2i2W2a!sl%WO2i2X2a!sl%XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!#F|$[O2i2\2a!#o6$\O2i2]2a!#tb$]O2i2^2t!sP%^O2i2_2t!sP%_O2i2`2t!sP%`p+02[!#4,'!#3w~!#3w|!#G'-,!#3w=D!#3w&!#g-B,!#3wb!#i?2!#3w$^!#3w1]!#3w%8!#3wE!u^$!#3z~!#3z~!#3z>:!#3z&9!#3zh!#3uKp+03;!#3z$d!#3zM9!#3z4Q!#3c%d!u=&!#3c0!|v$O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&ZO!~l+!s-$\!s-&]O!~Z+!s-$_p+02Z!~F~!~FB!~=_!#R=-,!~=>C!~='!#r@A!|4ap!#tQ6!~=$]!~=2\!~=&7!~=J!u^%!~@~!~@~!~@?9!~@'8!~@i!~;Lp+03:!~@%e!~@N8!~@=e!u=&!~@~!~@Tp+02Y!~8~!~89!~/_!#If-,!~/>B!#VK$!}{$!#~rB,!~2c!$%'2!~2%\!~22[!~2&6!~2J!ua:!~5~!~5~!~518!~5'7!~5i!~0Lp+039!~5%g!~5N7!~5=g!u=&!~5~!~5LQ5!#H]~!#H]/!}z_!#Gi-,!}z>A!}z%!sP$!$1iB,!}zc!$3z2!}z%[!}z2Z!}z&5!}zJ!ua;5h!}{~!}{~!}{/7!}{'6!}{i!}vLp+038!}{%i!}{N6!}{=i!u=+h!}|~!}|Bp+02X!}v~!}mc!#GA-,!}m>@!}m%jp!$<SE,!}mc!$>d2!}m%Z!}m2Y!}m&4!}mJ!ua;!uK&!}p~!}p~!}p,6!}p'5!}pi!}kLp+037!}p%k!}pN5!}p=k!u=+j!}p~!}p:p+02W!}hy!}__!#Fn-,!}_>?!}_%lp!$G/D!{Lap!$I@6!}_$Y!}_2X!}_&3!}_J!ua;!uK/!}b~!}b~!}b'5!}b'4!}bi!}]Lp+036!}b%m!}bN4!}b=m!u=+l!}b~!}b2p+02V!}Zp!}Q_!#tI2!}Q;>!}Q%np!$S$E,!}Qc!$U92!}Q%X!}Q2W!}Q&2!}QJ!ua;!uK4!}T~!}T~!}T%4!}T'3!}Ti!}OLp+035!}T%o!}TN3!}T=o!u=+n!}T~!}T&p+02U!}Lg!}C_!#qm2!}C;=!}C%pp!$]@E,!}Cc!$_Q2!}C%W!}C2V!}C&1!}CJ!ua;!uK9!}F~!}F~!{F&!}F%2!}Fi!}ALp+034!}F%q!}FN2!}F=q!u=+p!}F}p+02T!}>^!}5_!#pe2!}5;<!}5%rp!$gJE,!}5c!$i[2!}5%V!}52U!}5&0!}5J!ua;!uK>!}8~!}8~!{8$!}8%1!}8i!}3Lp+033!}8%s!}8N1!}8=s!u=+r!}8up+02S!}0U!}#_!#oZ2!}#;;!}#%tp!$qFD!z`ap!$sW6!}#$U!}#2T!$Go%o!}#J!ua;!uKC!}&~!}&~1!}&'0!}&i!|}Lp+032!}&%u!}&N0!}&=u!u=+t!}&mp+02R!|zL!|q_!#nQ2!|q;:!|q%vp+!$|_D,!|qc!$Rk2!|q%T!|q2S!|q&n!|qJ!ua;!uK~!uK'!|t~!|t>0!|t&2o!|ti!|oLp+031!|t%w!|tM2o!|t=w!u=+v!|tep+02Q!|lC!|c_!#mG2!|c;9!|c%x!z9B!$^{'!|c`!$\K2!|c%S!|c2R!|c&m!|cJ!ua;!uK~!uK0!|f~!|f;2o!|f'n!|fi!|aLp+030!|f%y!|fNn!|f=y!u=+x!|f]p+02P!|^:!|U_!#l=2!|U;8!|U%z!z'B!$kJ'!z0`!$eu2!|U%R!|U2Q!|U&l!|UJ!ua;!uK~!uK5!|X~!|X:n!|X'm!|Xi!|SLp+02o!|X%{!|XNm!|X={!u=+z!|XUp+02O!|P1!|G_!#k32!|G;7!|G%|p+!%A,C!yze!$o92!|G%Q!|G2P!|G&k!|GJ!ua;!uK~!uK:!|J~!|J8m!|J'l!|Ji!|ELp+02n!|J%}!|JNl!|J=}!u=+|!|JMp+02N!|B$!|9_!#j%2!|9;6!|9%~p!ygA!y%$!yld!|4-p+02QOOS6!wB$P!|<2O!|<&j!|<160!zG~!zG4l!zG'k!zGi!zBLp+02m!zG$61!zGNk!zG<61!u=+~!zGEp+02M!z?$!z6V!#g&2!z6;5!z6$62p!z1A!yK$!z6d!z1-p+02POOS63p!y~%!z60N!z6&i!z62!sS4!z9~p!x9%!z9%j!z9i!z4Lp+02l!z9%4O6S65!z<Lj!z<=4!u@'62!z<=p+02L!z4$!z'M!#d-2!z';4!z'%6p!y~A!y@$!z'd!&#92OOS67p!ys%!z'0M!z'&h!y\,S68!z-$!sV<!z17!sB$!z4gj!z4'i!z4M5]!#4PMi!#;q<!%,%&Q66!y:5p+02gQ5P!y%&5\Q5\!ut/L!utgi!ut'!$Db$!uwLKO6S69!uz2S6:!u}=h!u}$!t4%!v$&S6;!u8$!$zQ-!sG$O4S6<!v@$K!tj/[O4S6!}]$>O2S6?O2S6@O2Q3_!v?%O2!vM$!v<+6@p+023Q5PQ6:Q6?Q5P!v3'!uk0!u?37!}?&1=!s;$!|h%g02?OS6AO2O3S6B!sI$!&[1>jO2S6C!&[1&S6DQ69O3S6EQ!&V^FiO2S6FO3S6GQ!&NOHi!tg%H!%Ic+6FO2S6I!%^6/69!yy%S6JO2S6KO2S6LO2S6MO2p,4ENV0!yh_!%gs%!xg,,2m0Q1P!|;7!wO+!sQ?7S6NQ1bQ!w7<z!&_3+P!|+%!vz:!''6+!vh9jO3!vY${!%a^0P!}M,!vV%O!yY1!$cm$Q!#9&27f0Q6NQ6Op!'$7$!#Rw%p+02l!%\;8!&p=/3!&p=1S6P!%]L;NO4S6Q!&KF&6R!sO&6Q!s/'P!sB&!tp0g02@kS6S!sQ&!sK%4p+01[!t|26R!}f$!'C2,!wx2f}f1Q!%nb$1W!%Zo$f0Q3!#IR&H!sB%!%oG&!%[6$Wf0!sE+!%bd9n!w6%T!z~1RO2S6UO2S6V!%e8'6TO1S6W!%e8+6UO1S6XO2S6YO2S6Z!%c/86TQ6W!%c/%6WO2Q6VQ6Y!%e8S6UQ6X!sm'X!%e8%]O4Q6Z!uR;o!uR%[!&2U-6[O1S6\!%e2$6]!u%:[Q6\!t:'\!%e23:O4Q6]!%e2T35!t_%^O!%cG,6!'{P$!%de@!&b}/3!&b}F3@!%de16_!tD0_O!%de=59Q!%d2l!%cnAcQ!%c^-!%cNG4k!{>%!%{F0!sO$!%c&M!s+$I!s+$!%bgf3QfNO6Q3PfOO6!}_0!%xr'm!}g%4!}g9!sM,!%yj%!sM%fK!t%1O?O:i2a2_H!sF$ai2b5Henv!%6-$bf1f0O2n20110!s#$12!s/&i2c2H!vD%cQ5PQ6BQ6Mp,3HTP!s5$EQ6Lg02AV!~`$D!yl9!'6|/3!'6|1S6`!s\9!'7#$S6a!#6>'b!#65&a!s/'`!#6>&!#6+%a!s9&4fdO6!to$GQ6Kf`!s1$HQ6Jf\fXO4!s$'!s=$;Q6>ft!s1$<Q6=g02BF!%|N'+02gO3g02Ce!#L66!%c'Pp!&b>&6!#4'%!#>@2bO2S6cO2S6d!#4&+IO1S6e!#6@,cO1S6fO2S6gO2S6h!#4=9IQ6!&?G&6eO2Q6dQ6g!#6@TcQ6!&?P&6f!#6@%XO4S6iQ6h!#6C/6CO2S6j!#67/jO1S6k!#67%l!tx:jQ6k!t1'k!#6735O4S6mQ6l!#6:U0!#6:$nO1S6o!#4w,!&9M$6p!#6@A!'%u/3!'%uF3;!#6@2qO1S6r!tJ-q!tJ%s!#6Fip-0!#6IA!%sP8g02EGS6t!#6e75?g02EkS6u!sE7f3O6O7!%sQMi2d4__p!%C2$d!u$'bQ5@f1O2Q!%sU0!s+$df0Q1Zp+03D!&:?$!%;K%2TO!t-%!#7Z~!#7Z?O@!%H_$FOS6v!~r3Q5KO4g02GlS6w!sC8!%m@$!s`7]O4Q!s[7]O4!#W\,p!#FR$2O4f0!sm761!sm:}!tg$IH!#4u6!#r,Pp+02EO!+&<$2JhS6x!t<5{O4!sF%LES6y!sF8g02M\S6z!sC8O!%pa%!t&7y!t&$Q!s}7yO4Q!sx7y!w?$!$-_+p+02nQ5v!vd%!t26u!t2=s!t2:s!xK+!s[6q!s[:q!xK%!$Xr%!w4$Q5n!te%!sm6m!sm:k!#:j$5`!#7z&bg02O8S6{!%]03!xe'!#PF'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!#Vo4!yQ,f0Q5gOB!#TM$Q5f!#TK$f0O2O3O2i2e4file!~b$eS6|!{p=iO4S6}!xm;!sD$~!sD$w!sD970Q1b!$%U+1Q!#AZ$36g02PQS71Q1Gg02QhS72g02S?S73f0O1Q1OQ72O1O3S74O4i2f1v!t}$fO2S75!xJ;!tA$6!w^8!sA$7O2S78O2S79O2S7:O2S7;O2Q5CQ11Q6|!#aO,AO1Q5PQ!w}~!w}/!~K&!tM2i!x1,hQ5hO3g02TV!tW}!u]$!#4%/!%'6Pg02V!#5r$O1g02WO!s2,X!%~[%1p!#Bv:g02ZG!sW,[d!s2,]A!s2,^^!s2,`;!s2,aX!s2,c3!s2,dP!s2,em!s2,gJ!s2,hg!tk-S!#QE9!'F8$S7<!&;%C3@!#@;/?!#@;-S7=!#@>:A!#@>+S7>O3O2S7?O2S7@!#CK'7<O1S7A!#EX+7?O1S7BO2S7CO2S7D!#C^87<Q7A!#C^%7AO2Q7@Q7C!#EXS7?Q7B!sm'B!#EX%fO4S7EQ7D!vV;8!vV%F!#Ed-7FO1S7G!#Ed$7H!u+:FQ7G!t='G!#Ed3CO4S7IQ7H!#EdU>!tb%JO1S7K!#D@+7J!wj%L!#EdAH!xO0G!#EdFI!#Ed17MO1S7N!tJ-M!tJ%O!#U+n!s%2GQ4Sg02jDS7Pg02k0S7QQ11g02kYS7R!xm$t!s%1vO1O1S7S!s,%T!tr%UQ!s^$Q!sY%7TO2S7V!s:1SO2!s703v!s73tQ3uO1O2!s6'uO2O3S7W!v?$3O3g02lBS7XO2!#Gy&O3S7Y!&W$+2lnS7Z!sx$!s+4!&W@$4O2S7[f6g02mLS7\!+Y/$4S7]f2Q!s5+f6!sg<5O2S7^f6!sS1!s27S7_O4f!tY2!sC%!t-2!t$%6O2S7`!st=a!tf/!sn+!sb%!yV$b!#S?%!#Jz@!#Z\@5=Q5>Q!&Yb%!+b`$k!&oX$S7c!&?Q&7d!#J~+!&@XV!&Q+$eQ7cO3S7e!t@-7O2S7f!#\%&!t3`!sw%!+]+$8O1S7g!u<%hQ4_!sD'9O2S7i!t=h!&\k%!&C,&^O2S7jO3S7k!uU-\O2S7l!t>J!#Oe9!tUA!vk$!uI,!sS@7ig02mjS7mg02n!}?$!u4&dO2Q14Q1h!|p%n!su&!vBb7lQ5>g02o4S7o!tO%Q7fO3!v-3!skAkQ7mQ!ta,8!s$,!#RFBg4__x!#j\$gi2h4__x!#ok$hi2i4__x!#`/$ii2j4__x!s^%ji2k4__x!%pJ$kQ!#6B5[Q1Y!~v%p!s3$KQ4d!~+%qf2O!+ZC&6f5O3!sF%f3!y7&rf5!#H8$1[Q4df7O2Q1Zf7Q!+_~&[f7Q1qf8f!'-V%ZQ1Kf6!sc&s!&j2,!s+D!#Tj&g!s+$h!s+$i!s+$j!s+$kf0p!&U22Q!&}E&!#n|%!&Uv0!#Eq,VO1fVfWflp!%Ky%USPp,5LOSTKO!#U?$!#Ui~!#Ui?p+02QQ!#?u$!#>ZF7KQ7LQ7NQ!#<e~11Q!#:U+Q!#:P:7[f7!#8[,!s2/2!sU7`!sU<!s2-!#:14!s+%^!sW03!#:>57O2!s{>!s40!#9yB!#97a!#9%/CO2S7t!#:9'u!t$a!#8l,7gO2S7v!#8lp!s/%!#::'!#Ix%w!&nZ,!#Db$3O3S7x!#7s0!#8~|v!#8~Hv!#6y0!#8\ai!tI$o!t$'t!#8WRx!#8WY!#8O$!#8G$!#8?$!#87$!#8/$i2l4__x!&%o$!+o7'!#8@66O2!#8=+7O2f!+kW+7f6!#8:-Kf4!xI-2f6!#8C-8!#8C$8!#8C,8Q1qf9f7!#8C0Kf7!sl/!#8Lo!s+$l!#8RS!#L`+TO2S7y!#8b,U!#8b-e!#8b1!#7~$!#8b~!#8b?g02oWQ1w!s%$!+y10p!#Y`%!#O4-@!#O4/2Q2!'+p$!+Nv$!xr$2`!s8,!so1O2O2i2m2i!#]C$mS7z!+P52!tA,!s73NO2S7{O4S7|Q5G!#:c~!#:c7g0308S7}!'$X,Q!+u?&Q1m!+ts$1S7~Q!&vI0g030YS80Q1mg0316S81!si-O2Q4F!&zM%000g031SS82!sH+Q3_Q4Og03!'pa$!'%=$mO2eS8!'k&%4GQ1ZQ4F!su&g032`S84g033<S85!'&W-86eQ86Q7}!&ft&Q!t|'!s7$KQ!tt$Q81!sF'O2Q4r!tl,Q82!s@%Q!tK'5:!tK$r!sT'84Q85!&gz'87eQ87f0Q21Q4=f8f0f1O2i2n1!',R$nQ4=Q4M!|}$nf9Q4PO1Q4Jf3!sW&>!sW%!sR-@!sR&?!sR&!#?5-!#s]1!#=C-2O2f1Q7b!#<zCg034Z!#7dUx!#P60!#:g$88!#9?G!#;L$88Q7jO3!$+\/O7S89!#8N'89!#7rN!v7-!~2&f0Q1Kf!#<E-2!#H_$!sC$2Q1^O2!&`p&!sY'1!sA&!sY-!~C&7rf!s6$!#6T:f0!}v-`!#5s-!,,%+p+03_!#b4$nO!u@%!#5\-<i2o2z!''4$o!s+$!#5n-o!#4[6X!#4[1W!#4[0!sP-YO!,-o2!s<&!,-r-!sy&O2O2ei2p2H!''L$pi2q2H!''I$qi2r2H!u3%ri2s2H!w_%si2t2H!&lL$!'-@$c!u3-!$0~~!$0~$!v;6@O1Q7=O2S8:!#7=2!x@${!sR1!ul$!sn&8:!#86'Q7|!#872!s9$!sc6g035>Q1wQ7zO2O6Q1l!s3%g035!+a>%!s\&Q7>O3O3ep!'T7D!#L+~!#L+H!$$NR!~]B^Q7m!#Fp&mO2!#C}O!sc0MQ1:O1S8;!sk+!&uOGZf0!#:l%Zf1Q8;!~21f0Q7yp+0!%{h$!#Qr~!#QrF!'_e+!%#X%mQ3_!#r_$O2!$5>'}Q7;f:!s1$~Q7:f5Q5PQ70Q79f9!s1$5Q78!#vt6Q1qQ6A!vh$!,<r'!s/%C!,<a&!#a5%8<Q74!$9z%f!sq67Q71!sH-!&dw%!sI08Q!sk&!$q\+!sB+:!se1f1f0!sC,9Q71Q1GQ72Q73!$^4$!#x\&O4eO4i2u2H!#B@$u!sf,O2i2v1xn2001!$;A'12v000!v2$6Q77!sN$!$9&'O4i2w4Hpot!sl$wi2x3Hs!'7M$x!$<7'!st-!s/%!sF$ci2y3Hmo!s3$y!sS?212ni2z4Hap!#KA$zi2{3Hok!s3${!saC!t}/!s$EQ5P!+Cc,2iQ5^!$NP%[Q1RQ5^O2S8=!$?R$Q5^p,!'9''8>O2flQ5PQ8=Q8>fp!$@-7Q5MQ68O1!s_$!$@3+g0374!$@M%!+OW'!';,%hfFQ!$9X$!$8IF6oQ6pQ6rQ!$6Ts!s%2GQ4SQ7P!#nQ&!#o8'VQ!#n@$Q!#n70!#Z]8!#XR$f2Q!#lk=3Q!#l:97]!wz&!#Y5c!#XUg7w!#XJm!#DX'!#s7$8?!#D'4!t5`5=Q7mQ8?!#X{~!#X{$!v4+!$</98!$</0!#;gX!#Xi+w!#Xi7!u6X!s}$!wV%7wQ4bO3S8@!#I$G8@!uq0!#Ye0!#Yg`!s+$d!}J9!#jo$7q!#YQ,6f3!#YQ$7s!s<%ZQ1Y!#jX$!#YH&6O2f;O2Q1[f6Q1qf7f8O!''L&[f7Q1Kf8!'Li$8A!#C]$8A!sI%!#YEI!#YKN!$@{%!#63%jO2!#YY8!#Dx'HO1!#k04!#Yw'fHfIf^p!$mq&Z!#YN1!#?T$!$Au~!$Au@8Q3QfIO6!#9o$_eO4f1f0O!xp%c!s+$NO8Q5PQ5RQ5ZfR!s1$SQ5!uD$3!s4$TQ5Xf!&q1$UQ5WfJ!s1$3Q5Vp+022g038N!#Gp0!'$F'!$&E70!#M5-2o!#M5/4S8B!s\91!$QW$8C!$Q;&!sL%8C!s/'B!$QT08C!s9&4fIO9!#<q0i2|4Hpl!#=U$|i2}2H!s2%}i2~1H!s1$~i304U160pB0130i313UT!s3%1!#?_A~i324LR!sT&2!$UF<!sT'34LOW!sT%3!sTE44STK!sT%4!sT?!u;%54HsfrpB213!#P<$~!s2%i362Eu!s2$6i374E176!s4$7i384Hlk3!t0$8i395Evsh!s5%9!uqE:4Esp!sT%:!uCE;4Efr!sT%;!sTE<4Hbd!sT%<!sT'1!sT<=4Hcf!sT%=!t&E>4Hcl!sT%>!sTE?3H!sS&?!tWE@4Hs!&l6$3@!t%EA5HART!sU%A!sUEB4Hmi!sT%B!sTEC4H!w6'C!sTED5Henv!sU%D!u^?!z&%E3Lcw!sS$Ei3F5Lcsep!s5$F!yMEG6Labove!sV$G!sVEH5Lmono!sU$H!sUEI6Ltrans!sV$I!sVEJ5Lrefl!sU$J!sUEK4Lloc!sT$K!sTEL4Lpo!v8%L!sTEM5Lpush!sU$M!wzEN4Lown!sT$N!sTEO5Lperm!sU$O!sUEP5Ls!xC'P!sUEQ4Lstk!sT$Q!sTER3Lmi!sS$R!sS?!z&%S3HA!zW%Si3T4Hfc2!s4$Ti3U3Hlv!s3$Ui3V3Hcr!s3$Vi3W4Hrdd!s4$Wi3X3Hw!sA%Xi3Y3Hr!s@%Yi3Z3Hp!xj%Zi3[3H!,c[$3[i3\6Hstrat!s6$\i3]4Hlv!sQ%]i3^3Hs!sA%^i3_4Hdi!t-%_i3`3Hf!t-%`i3a3Hm!s3%ai3b3Hpq!s3$bi3c3Hq1!s3$ci3d3Hq!v<$3di3e3H!$Zr$3ei3f3Hp!s@%fi3g2HC!s2$gi3h2HQ!s2$hi3i2EN!s2$ii3j2FR!s2$ji3k2HI!s2$ki3l2c!vd%li3m3!vc'mi3n2F!s2%!,@<$!sc$2S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$^!s+$_!s+$`i3o1J!t,$oi3p4w104!s4$pi3q3w88!s3$qi3r3w8!u^%ri3s3w7!tb%si3t3w6!sM%ti3u3k3!s@%ui3v3k2!st%vi3w3k16!s3$wi3x2k!sY%xi3y2j!t#%yi3z1!{g%zi3{2!x/&{i3|2Σ!s2$|i3}5!xe,}i3~3!xd'~i405star!sB$40i412j!{Y$41i423!xq&42i432!xp%43i442!xo%44i454pat!yx$45i461!x{$46i471!|x$47o").
Qed.

(** At gz_open's return after its tail's stores into the state block ([goA_ret]): the post. *)
Lemma goS_aret : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk) (PMc : Model -> Prop) (mo : Model)
    (F' : bvmap 5 word) (fc' : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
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
  assert (FR' : rw_cells asegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
  { apply (rw_cells_transport asegs _ m m' _ _ FR MU WM). cbn [disjoint_from]. split; [right; lia| exact I]. }
  assert (EN' : errno_cellA m').
  { apply (errno_munch m m' _ EN MU WM). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
  assert (HQ' : u8arr asegs m' (addr q) (gz_bytes (path ++ [0]))).
  { apply (u8arr_transport asegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
  exact (goS_fin p q path md fd dir jk start lvl strat Σ st m' j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J t0' t1' t2' a1' a2' a3'
           a4' a5' a6' a7' t3' t4' t5' t6' F' fc' c3 HI' FR' EN' HQ' HC' HA0 HAlo Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl
           Hstrat Hch Hpl Hrd Hwr Hrdd Hcr Hlv Hfc (asta_true RT Σ _ _ c3 HAe)).
Qed.

(** A write handle at gz_reset's tail (0x87850): gz_reset (pure), the tail's stores, the epilogue, the post. *)
Lemma goS_tailW : forall (p q : ptr) (path : list Z) (fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells asegs m (addr p) (goA_mid GZ_WRITE dir lvl strat (wz fd) (addr q) J) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 (wz ((addr p + 120) ≫ 3 + SHB)) (wz (addr p)) a1 a2
                             a3 a4 a5 a6 a7 s2 s3 (wz (addr p + 128)) s5 (wz ((addr p + 128) ≫ 3 + SHB)) s7 (wz SHB) s9
                             s10 s11 t3 t4 t5 t6) F' (wz GOA_WT) fc' None m (seg_rom asegs))) cf ->
  implMAWk 0 (gbind gops (gz_reset gops (goM_g p q path GZ_WRITE fd dir 0 0 lvl strat)) (fun g3 => gret gops (Some g3)))
    st goQ cf.
Proof.
  intros p q path fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s9 s10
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
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> addr p + 248 <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  munch [(addr p, addr p + 248)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m'
  /\ rw_cells asegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
  /\ errno_cellA m' /\ u8arr asegs m' (addr q) (gz_bytes (path ++ [0])).
Proof.
  intros p q path Σ st m m' j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU WM MI'.
  pose proof HI as (Henv & Hfr & Hmi & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_live_range RT AF Σ m (addr p) 248 HART HinL) as (HA0 & _ & HAseg). unfold SEGTOP_A in HAseg.
  split; [exact (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ st m m'
                   (addr p) 248 HI ltac:(cbn; right; left; reflexivity) HinL MU WM MI' ltac:(lia) LOW ltac:(lia))|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ FR MU WM); cbn [disjoint_from]; split; [right; lia| exact I]|].
  split; [apply (errno_munch m m' _ EN MU WM); cbn [disjoint_from]; unfold TP_A; split; [lia| exact I]|].
  apply (u8arr_transport asegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I].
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

(** From open's return with [fd] (0x877e0): the fd field, by the mode: READ's lseek(SEEK_CUR), APPEND's
    lseek(SEEK_END), gz_reset, the epilogue, the post. *)
Lemma goS_ok : forall (p q : ptr) (path : list Z) (md fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells asegs m (addr p) (goA_full md dir lvl strat (goA_set32 J (wz (addr q)))) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) -> (dir = -1 \/ dir = 0 \/ dir = 1) ->
  (md = GZ_READ -> dir = 1 \/ dir = -1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) s3
                             s4 (wz (addr p)) s6 s7 (wz SHB) s9 s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F' (wz GOA_RO) fc' None m (seg_rom asegs))) cf ->
  implMAWk 0 (goM_ok p q path md fd dir lvl strat) st goQ cf.
Proof.
  intros p q path md fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10
    t3 t4 t5 t6 PMc cf F' fc' HI FR EN HQ HC HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat Hch Hpl Hcr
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
      assert (HC2 : rw_cells asegs m2 (addr p) (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree asegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr asegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree asegs m1 m2 _ _ HQ1). rewrite goA_len.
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
    exact (goS_tailW p q path fd dir lvl strat Σ st m1 j0 k8 k16 k24 k32 J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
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
      assert (HC2 : rw_cells asegs m2 (addr p) (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree asegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr asegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree asegs m1 m2 _ _ HQ1). rewrite goA_len.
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
               _ _ (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 HI3 FR3 EN3 HQ3 HC3 HinL2 HA0 HA16 HAlo Hq0 Hq1 Hpq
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

(** From snprintf's return (0x87754): open's flags, open(path, flags, 0666) (its one bit), then the fail path (free
    the copy and the state) or [goS_ok]. *)
Lemma goS_open : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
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
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm)) a0 a1 a2 a3 a4
                             a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7 (wz SHB)
                             (wz ((addr p + 32) ≫ 3 + SHB)) s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom asegs))) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s10 t3 t4 t5 t6 PMc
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
    assert (HC2 : rw_cells asegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree asegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    assert (HQ2 : u8arr asegs m2 (addr q) (gz_bytes (path ++ [0]))).
    { apply (u8arr_agree asegs m m2 _ _ HQ). rewrite goA_len.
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

(** From snprintf's entry (0x470e8 from 0x87750): snprintf(q, len + 1, "%s", path), then [goS_open]. *)
Lemma goS_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> acc asegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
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
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm))
                              (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7 (wz (addr p + 24))
                              (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1)) (wz SHB)
                              (wz ((addr p + 32) ≫ 3 + SHB)) s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6 PMc cf F' fc'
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
    assert (HC2 : rw_cells asegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree asegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m m2 _ [] P 16 xw Hfr2 HPcl ltac:(lia) I). }
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    exact (goS_open path pm p q Σ' st' m2 mo0 kb j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPcl2 HPin HP1 HP2 HP8 HPL HQ2 HinL2 HA0 HA16 HAlo
             Hq0 Hq1 Hpq Hpm Hrej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ Ho Ho1) KB (asta_true RT Σ' _ _ cf' HAe)).
Qed.

(** From strlen's return (0x87714): malloc(len + 1) (never NULL), the path field := q, snprintf's entry, then
    [goS_snp]. *)
Lemma goS_m2 : forall (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s9 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> acc asegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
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
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm)) (wz (zlen path))
                             a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7 (wz SHB) s9
                             s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom asegs))) cf ->
  implMAWk kb (goM_k path p pm) st goQ cf.
Proof.
  intros path pm p Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s9 s10 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HA0 HA16 HAlo AOFF Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms Ho KB HA.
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
  pose proof (Hstk_c CMalloc) as HsM. pose proof (Hcstk CMalloc) as HcM.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  pose proof (af_frames_range RT AF Σ m fP kP HART HPin') as (FP0 & FP1 & _).
  assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
  assert (HPhi : P + zlen path + 1 <= lo) by lia.
  (* malloc(len + 1)'s entry *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w5a. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  unfold goM_k. cbv zeta. rewrite GBIND.
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply (wk_callAu0k RT nstep Hnobs).
  1: exact (Hmalloc [(p, GZ_STATE_SIZE)] (zlen path + 1) ltac:(lia) ltac:(cbn; lia)).
  18: exact HA1.
  - intros mo. exact (NB_MALLOC _ st mo).
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ st mo tr r mo' Hp).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_RM2)) with GOA_RM2 by (vm_compute; reflexivity). exact goS_site_m2.
    + left. rewrite E176. pose proof (goS_flags_rng pm) as Hfl. rewrite unsigned_lit by lia. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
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
  - rewrite (goS_mcost (zlen path + 1)) by lia. change (mcost 248) with (mcost 1) in Hcr.
    pose proof CRB0. pose proof Hcr2. lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & (bs & Hbl & Hbs) & Hsep).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RM2) in HAe by (unfold GOA_RM2; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ1 st st1
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    pose proof Henv2 as (_ & _ & Hl2 & _).
    assert (HqL : In (addr q, zlen path + 1) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ1))
      by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    pose proof (af_live_range RT AF Σ1 m2 (addr q) (zlen path + 1) HART2 HqL) as (_ & Hqe & _).
    assert (Hq1' : addr q + (zlen path + 1) <= lo) by (rewrite Esp1, Esp in Hqe; lia).
    assert (Hpq : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
    { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells asegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree asegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl16 : client c st1 (wz (usp + -176)) P 16) by exact (Hclframe c st st1 m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st1 m m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc asegs m2 P (zlen path + 1))
      by exact (Hclacc c st st1 m m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia) (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st1 m m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (LOW2 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1, Esp; exact LOW0).
    (* the path field := q, to snprintf's entry *)
    eapply (wk_evt RT AF nstep Hnobs _ _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_w5b; try eassumption. lia. }
    intros c3 HA3.
    destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c3 HA3) as (ms3 & Hw & HA3e).
    destruct Hw as (m3 & -> & HC3 & MU3 & WM3 & MI3).
    pose proof (af_live_range RT AF Σ1 m2 (addr p) 248 HART2 HinL2) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
    pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ1 st1 m2 m3
                  (addr p) 248 HI2 ltac:(cbn; right; left; reflexivity) HinL2 MU3 WM3 MI3 ltac:(lia) LOW2 ltac:(lia))
      as HI3.
    assert (FR3 : rw_cells asegs m3 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
    { apply (rw_cells_transport asegs _ m2 m3 _ _ FR2 MU3 WM3). cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (EN3 : errno_cellA m3).
    { apply (errno_munch m2 m3 _ EN2 MU3 WM3). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
    assert (SSP3 : exists g, ro_cells asegs m3 D_iface.SSP_GUARD [C8 g]).
    { destruct SSP2 as (sg & Hsg). exists sg. apply (ro_cells_transport asegs _ m2 m3 _ _ Hsg MU3).
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
    assert (HPc3 : cstr asegs m3 P path).
    { destruct HPc2 as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_transport asegs _ m2 m3 _ _ HPb MU3).
      rewrite goA_len. cbn [disjoint_from]. split; [| exact I].
      pose proof (FP1) as FP1'. pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin'))
        as (_ & _ & _ & FPL). pose proof (FPL (addr p) 248 HinL2). lia. }
    assert (HPa3 : acc asegs m3 P (zlen path + 1)).
    { apply (goH_acc_tr _ m2 m3 _ _ HPa2 MU3). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (P + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (P + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (SLK3 : goS_slk m3 P path).
    { apply (goS_slk_munch _ m2 m3 P path SLK2 MU3 HP8 HPL). cbn [disjoint_from]. split; [| exact I].
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin')) as (_ & _ & _ & FPL).
      pose proof (FPL (addr p) 248 HinL2). lia. }
    exact (goS_snp path pm p q Σ1 st1 m3 mo0 kb j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) c3 F2
             fc2 HI3 FR3 HC3 EN3 SSP3 HPc3 HPa3 SLK3 HPcl16 HPin HP1 HP2 HP8 HPL HinL2 HqL HA0 HA16 HAlo Hq0 Hq1' Hpq
             Hpm Hrej Hlv0 ltac:(rewrite (goS_mcost (zlen path + 1)) in Ecr1 by lia; change (mcost 248) with (mcost 1)
                                   in Hcr; pose proof Hcr2; lia)
             ltac:(pose proof Hlv2; lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho Ho1) Ho2) Ho3) KB
             (asta_true RT Σ1 _ _ c3 HA3e)).
Qed.

(** strlen(path)'s call: the jal at 0x87710 to the strlen trampoline (0x470a4). *)
Lemma goA_w4s : forall (ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                        : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m : mem),
  evt asegs (eq (entry_st (wz GOA_RS) sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F1 fc1 0x47180 m))
    (MS (mkR ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F1 (wz GOA_STRLEN) fc1 None m (seg_rom asegs)).
Proof. intros. unfold GOA_STRLEN, GOA_RS, entry_st. zstep. apply evt_done. reflexivity. Qed.



(** At strlen(path)'s call (0x87710), what the rest of gz_open needs. *)
Definition goAt_sq (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (mo0 : Model) (cf1 : config) : Prop :=
  exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s9 s10 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
         (j0 k8 k16 k24 k32 b0 b1 b2 b3 b4 b4b b5 : list byte) (PMc1 : Model -> Prop),
    ASTA RT Σ PMc1 (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm)) (wz P) a1 a2 a3
                                a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7 (wz SHB) s9 s10
                                (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                           F1 (wz GOA_STRLEN) fc1 None m1 (seg_rom asegs))) cf1
    /\ fdfs_only PMc1 /\ mat_stable PMc1 /\ frm0 fc1 /\ obsF mo0 (cfg_model cf1)
    /\ goI [(p, GZ_STATE_SIZE)] Σ st m1
    /\ 0 < addr p /\ addr p mod 16 = 0 /\ addr p + 248 <= lo
    /\ (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p)
    /\ rw_cells asegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
    /\ rw_cells asegs m1 (addr p) (goA_cells (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) b0 b1 b2 b3 b4 b4b b5)
    /\ errno_cellA m1 /\ (exists g, ro_cells asegs m1 D_iface.SSP_GUARD [C8 g])
    /\ cstr asegs m1 P path /\ acc asegs m1 P (zlen path + 1) /\ goS_slk m1 P path /\ client c st (wz (usp + -176)) P 16
    /\ rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat.

(** The unwinder's chain across stores below its lowest frame record, and at a lower sp. *)
Lemma goS_uw_keep : forall ras (m m' : mem) f fp, uw_chain USTACK_TOP m f fp ras -> 0 <= f ->
  (forall a : word, f <= bv_unsigned a -> m' a = m a) -> uw_chain USTACK_TOP m' f fp ras.
Proof.
  induction ras as [|r ras IH]; intros m m' f fp H Hf Hag; cbn [uw_chain] in *; [exact H|].
  destruct H as (H1 & H2 & H3 & fp' & Hfp' & HC & HU). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  exists fp'. split; [exact Hfp'|]. split.
  - apply (rw_cells_agree asegs m m' _ _ HC). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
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
  zlen path < 16 -> cstr asegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr asegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells asegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc asegs m0 P (zlen path + 1) ->
  acc asegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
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
    assert (FR2 : rw_cells asegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells asegs m2 A [CB 248 bs]).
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
    assert (HMb1 : bytes_at asegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport asegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at asegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree asegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc asegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc asegs m2 Mo (zlen mode + 1)).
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
    pose proof (stk_of_rw_cells asegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono asegs m2 m' -> mem_inv asegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells asegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr asegs m' P path /\ acc asegs m' P (zlen path + 1) /\ goS_slk m' P path).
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
      assert (HPb1 : bytes_at asegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport asegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at asegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree asegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc asegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc asegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells asegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport asegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport asegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells asegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport asegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport asegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport asegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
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

(** From strlen's call (0x87710, [goAt_sq]): strlen(path) (its length back in a0), then [goS_m2]. *)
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
  replace 0x47180 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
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
    assert (HC2 : rw_cells asegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree asegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc asegs m2 P (zlen path + 1))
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
  zlen path < 16 -> cstr asegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr asegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells asegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc asegs m0 P (zlen path + 1) ->
  acc asegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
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
Lemma goS_toA : forall k {X} (act : @M St X) s Q cf, implMAWk k act s Q cf -> implMA asegs node nstep obsF act s Q cf.
Proof.
  intros k X act s Q cf H. apply goS_implMA_of_implMAW.
  exact (ImplMAW.implMAWk_implMAW asegs nstep obsF k act s Q cf H).
Qed.

Lemma goF_evt_eq : forall {X} (act : @M St X) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) cc,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm cc -> (forall ms, Pm ms -> evt asegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (pin PMc mo0) (eq ms') c' -> implMA asegs node nstep obsF act s Q c') ->
  implMA asegs node nstep obsF act s Q cc.
Proof.
  intros X act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw Hk.
  apply (implMA_evt RT AF nstep Hnobs act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw).
  intros c' H. destruct H as (H1 & H2 & H3 & H4).
  apply (Hk _ c' H2). split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Lemma goF_ret_unbind : forall {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMA asegs node nstep obsF (mbind (mret a) f) s Q cf -> implMA asegs node nstep obsF (f a) s Q cf.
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
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n) (Bs c1 s m sp) ->
  lo1 <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc1 ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo1 -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F1 fc1 pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post asegs (env_A Σ') frame ra sp gp' tp' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c1 s m lo1 Xs K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo1 m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     obsF (cfg_model cf) (cfg_model cf') -> implMA asegs node nstep obsF (k r) s' Q cf') ->
  implMA asegs node nstep obsF (mbind act k) s Q cf.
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
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr asegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm)) a0 a1 a2 a3 a4
                             a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7 (wz SHB)
                             (wz ((addr p + 32) ≫ 3 + SHB)) s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (goM_open p q path pm) st goQ cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openA2 ()) [] "#;aPp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000S10g000PS11O1g03:6p,3ptr!s+%g000nS12p,2RTO1p,2Stg002CS13g002fS14g003DS15Q!s%1g003iS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004NS1>Q13Q14Q18!s\%?O1pB1!tt$@Q10Q1?O1S1AQ!s%-g0050Q11g01FbS1BQ1=!s%Vg00[iS1Cp-0!t?%g007cS1Dg006RQ!u[$7>S1E!uR$!uJ&FO1Q1=O2S1G!u-':!s@%Hg008XS1I!vO$!vo'2Clp,4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!w9$p,1cp,4s0stp,2m0p,3Σ0p,3uspp,2lop,2tpg00:2S1Jg00:RS1K!t?%Q11O2S1Lg00;2S1M!s<+fQg00;RS1Ng00;oS1OQ11fTO2g00=DS1P!uX%2O4Q1JQ1LQ!sb/Rg00=bS1QO4g00?@S1RQ1LO1S1SO3O3fPfOfNODg00?`S1Tg00A8S1UfOQ1N!u-%g00BOS1V!yF1EQ1FO1S1WO1S1XO1!vg%YO1S1ZO2S1[g00BmS1\!va&fSO1p,3crap,3cs0!s+$!s8$s2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p,4cs10!s,%1fNfMfLfKfJOCO4Q1TQ1UfP!t?'T!|-$;NS1]g03<nS1^fU!s:$>ES1_!s2&?dS1`!s2&A<S1a!s2&BWS1bfJg00PnS1cQ1<!u?-O2O2O5!vp$DLS1dfQO1g02=ZS1e!z_'3D8S1fQ1UfSg03EPS1gQ1Jg02QhS1hg03Fjf0O1Q1RQ1hO1O3S1iO4i201gpB0120O2g03HAS1j!sk$p,1PfYO4p,6clientp,1cfUQ!tj$Q1[O2S1kp,1PQ1PQ!}l%lO5g01E8S1mQ1KQ11Q1BO2S1nQ1M!s4%fNfMO4!{,11cO1O3g00KTS1ofOp,1PO2Q1o!y$$1PQ1lO2S1pg00SBS1qQ1NfPg03I[S1rfOO1O2!tQ$8O1S1sO2!zf$LJS1t!~U%]1S1u!so%sO2S1vg00I;S1wO3S1xg00K8S1yQ!{L%_O2!t>$g00F2S1zQ1UfZ!wP']O1g00GFS1{g00H^S1|Q11f`!{m$1Q1w!v{$1!v{%}O3O1O4Q!v&,!|}$~!v&'1!s|'_O1!u6$!{Q/!s%+!#3Q$20O1S2!s0$2!{a%O1S23!y#$WQS24!~k$f]O2O3Q1yQ1w!t''`!v=%t!tA$u!s<'aO1!u\$Q1wO3!w0'!sA%bO1Q23O2p,2loO2!st1b!st%!sV/cO1Q1N!v\&f!wQ&!~}%!sj'g00L0S25!s_1d!s_/g!s_3!sJ%e!t>5e!tn+!sm+!xa%3K4fgO1Q1tg01g]S26g03LUS27fh!|p$N4S28O3g03NTfiO1!s~$qg00S_S29!#6M%3Σ0O2S2:p,5cr_ofg00U:S2;!tX$!sM&fg!y|&VWS2<g00W1S2=Q1~Q!wP'h!sG&XjS2>Q!sB0!t2,?O2S2@p,5lv_ofQ!t2%S2A!s`$YAS2BfI!u0$P5fM!s/$QPfN!zB$ZSS2C!t9%lfO!uj$0];S2Dg00^BS2Eg00_VS2FfaQ1kp,2gpp,2tpf`f_f^!}z%g03RkS2Gfo!w+%!s:&TLS2H!s:%f]f\f[fZfYfXfWfV!~Z'!wS+n!zy6!zp&I!s,%JO1S2KO2S2L!t2'Q1V!xW&S2M!s9%!~Q%S2NQ!#5P/n!tg,!tC6:O1S2OO2S2PO2!#4G&g03UjS2QO2S2R!sa+g03W=S2SQ2!#4\$!tu,TO2Q2QO2O2fT!sU+Q2SQ2LQ!sC/SfRfQfPOOfM!t7+W]O2S2UfLg00bBS2VQ1=O1S2Wfjg00bdS2XQ1UO1O7O2fNO5fLQ!#>0~!#>0-!#=/5n!||,q!||0!#=\6oQ1QO4Q!#=J%mflfkODg00OUS2Y!tz'1cfmfl!sd9!t9'r!t9Dp!t9/S2Z!zn%t!uC%O7Q2Y!v4,!uq+fm!us$fl!yG'3uspO2S2[g01?YS2\!s`$g01A9S2]Q1UflO2!s8%BOS2^!|J%nflO3!s<%CdS2_!sN$!tG$Q1[O4S2`!sC$0PMS2a!u/$LQ1mQ!#7k4g01EOS2b!uM,0O3O1g01ElS2c!s=14S2d!#30'oO2O3i212pnpB0121Q2Z!tb'FIS2eQ1~!x}/1cO1!sc+nO2S2f!sU$Q2eQ1n!#<H4g01GAS2g!sW-h!sW&<!#4G&fO2Q!#4U&!t:3O2S2i!sA$LQ2ZO2O2!vf$Q1tQ10Q1nO1S2jQ2hQ!t1&!#55+k!t5%!#<u&H\S2l!tT+Q!s2&!sU,m!sU,Ag01J4S2n!sU-n!sU2oO3g01KLS2p!|\'!wP$Q2?Q2fQ1SQ2ZO6!t~%!s$3g03Y;S2qQ1Ug03ZSS2rp,5nstepg03[jS2s!}]$Q1>g01<f!}e+DSp,2ISO3S2tO1S2ug03]FS2vfqfpfsfrO4fng01:`S2wfQO:f0!|;-ofn!{f6q!|;,t!|;Dr!|;/!|8Ip!|8%oQ2[Q!{}&Q!{x%o!x8%!{s'qfo!y/&!{n$o!{n,!s;$!{f1!{$-rO2S2xO3!z}&!u'8!uX'u!uXDs!~m1y!{C,!{m=qO2S2z!{m@!z]'!sR%{!{h3z!{h&!{P+y!{P02jQ2{Q!{80!{#'fqO2Q!z{0!zj'!s@%!vr$!za6z!za$y!za;!x;:q!x;%p!x;5p!x;1rfp!x;/p!x;KsO2!x8>s!x8,v!x8Dt!x81|!x8@x!x+I!z&$}!x+3x!x+3|!x+4}!x+:r!x+<r!x+?x!x+$|!x+9Q2qQ1UQ!#3[+Q!#3V&2uQ2vfuftfwfvO4frQ2wfU!#3,$!x[5s!x[%r!x[5s!x[1ufs!x[/s!x[KvO2S2~!x^>v!x^,y!x^Dw!x^030!}pGuO2S31!xjI!sR$2!xj231!xj230!xj332!xj:u!xj<u!xj>31Q1SQ30!xj;!wj't!wj1vft!wj/t!wjKw!}G@w!wg,z!wgDx!wg13!wg@~!w[IvO2S34!}G3~!w[33!w[44!w[:v!w[<v!}G?~!w[$3!w[7!}ECyfxf{fzO4fvQ2wfYO:f0!x2&v!x21yfw!x2/w!x2KzO2S35!x5>z!x5,}!x5D{!x516!|vGyO2S37!xAI!sR$8!|v37!xA36!xA48!xA:y!xA<y!|v?7!xA$6!xA9!w[,zfx!w[/x!w[K{!|g@{!wX,~!wXD|!wX19!wX?35!wLI!yJ$:!wL35!wL39!wL4:!wL:z!wL<z!wL?5!wL$9!wL5!|eC}f|p+01@f~O4fzQ2wf]!|h%!w~&|fz!w~/{!w~K~O2S3;!x%>~!x%+p+01B!x+C!ts$!x/1<!|aG}O2S3=!x;I!sR$>!x;3=!x;3<!x;4>!x;:}!x;<}!x;?=!x;$<!x;7!wN'|!wNJ!vU$!|Q?!vv&!wQ-C!wQGA!wQ1?!|Z@;!wEI!yI$@!wE3;!wE3?!wE4@!wE:~!wE<~!wE?;!wE$?!wE3!|XB!{+$!v9$p+01D!vh%4f~Q2wfa!|a%!x$$~!x$NCO2S3A!x'AC!x'0F!x'GD!x'1B!|VF!}Z&S3C!x:H!sU+D!x=3C!x=3B!x=4D!x=9!#3,&!x@8!sC+!xC;C!xC$B!xC5!wIBD!|KCD!wF0G!wFGE!wF1E!|K@A!w7L!yD$F!w73A!w73E!w74F!w7=C!w7?C!w7?A!w7$E!w71!|RFF!v@$p+01H!vo%4!t9$Q2wfe!|U%!wu?FO2S3G!wxAF!wx0I!wxGG!wx/!wu@G!wuL!ty$H!wu3G!wu2!t];!u8-J!u8GH!z21I!xs4H!xs=F!xs?F!xs?G!xs$I!xs3!#3sEGO2S3J!vkL!sU$K!vk3J!vkGH!vk0K!vkGI!vk1L!vk4K!vk=G!vk?G!vk?J!vk$L!vk/!|^FJ!u#$p+01L!uV%!|^$GQ2wfi!|^%!wQCIO2!wNLJO2S3M!wN2!sr-!sF$N!w]GK!w]0N!w]GL!w]1O!w]4M!w]=J!w]?J!w]?N!w]$O!w]1!vKHKO2S3P!vK=!sF$Q!vKGL!vK0O!vKGM!vK1R!vK4P!vK=K!vK?K!vK?Q!vK$R!vK,!{$FN!t}$p+01P!uT%!{$$KQ2wfm!{$+!w1BMO2!w-=NO2S3S!w-GO!w-0R!w-GP!w-1T!w-3!ts-!{~$!w:;N!w:?N!w:?S!w:$T!w:/!u~9OO2S3U!u~GP!u~0S!u~GQ!u~1V!u~>O!u~?O!u~?O!u~?U!u~$V!u~'!z8FR!u/$p+01!t+$S!z8%OQ2wfq!z8%!vd6Q!t'%!vaCR!va0U!vaGS!#?l/!v^=R!v^?R!v^?R!v^>!uY-!{_$S!ts<!uN-V!uNGT!uN06!uP>S!uP?S!uP?S!uPIS!uP>T!uP0W!uPGU!uP5!z5FV!sa$p+01X!t8%!z5$SQ2wfu!z5$!v64U!v6?V!v6?V!v6IV!v6>W!v60Z!v6GX!v67!u16W!u1?W!u1IW!u1>X!u10[!u1GY!u13!x?FZ!s_$p+01\!t6%!x?$WQ2wfy!x?'!uo1Y!uo?Z!uoIZ!uo>[!uo0^!uoG\!uo5!tj6[!tjI[!tj>\!tj0_!tjG]!tj1!wYF^!s]$p+01`!t4%!wY$[Q2wf}!wY+!uP0]!uPI^!uP>_!uP0b!uPG`!uP1p,5CALL0g01jF!tB%!$8h%2m0Q2[!$,;$5Q2!#a_%!$93%2log01NWS3WQ1<Q2[O2S3XO4S3Y!x4$oQ1qQ2mg01k_S3Z!$CZ'S3[!sF'N!sl'm:O2S3\Q3XO2S3]!sF+Q3X!$Gz%1nTS3^O2S3_!{@&1u!sD'Q1wO3S3`O2S3aO2S3bO2S3c!wxFc!vR$p+01ep+01d!wx%`Q2wp+01C!w{$3YQ3cQ2YQ3[Q3b!s{Fgp+01fp+01ip+01h!s{%d!s{&G!s{%!sr%YQ3]Q3a!s{Fkp+01jp+01mp+01l!s{%h!s{&K!s{%!sr%YQ3_Q3`!s{Fop+01np+021p+020!s{%l!s{&O!s{%_Q3`g01Lm!w>&!x]%1kO2S3dQ1[O3g01OA!sD'X!$<@%3g02=>S3e!s<%Q11!yT3f0O4i221zpB0122f?!s`%f0O6!sQ3!sz&4Q!su/1oQ3\f0O2!sf%S3ff8!si&1O6!sE%!$=u&!s_31Nf0!$P+$3gQ3^!sj,hf5!sj&2!sj%!$VZ&!z$%3^!sr3!zJ&!su&!zI$!sr'i!sr+3O6!sP+!su-S3j!sW%,6Hstk_cg0200S3k!$K%%N!~&$YO1S3lp,9cstack_ofQ3kO1O2p,8!s8+!$Iy$p,5HcstkQ!si+w!s^6g01TDS3m!#EA628O2O2S3n!#EDC29!#4$-2<!#4$E2:!#ED0S3!~n$pO2Q1og01RIS3qQ3nO1S3r!~]$qQ2iO1S3sQ3qQ3oO1S3tO2S3uO2S3vg01TkS3wQ1B!yv$<Q3q!sp%UPS3xQ3nQ3rg01V2S3y!wz$rO2Q3pQ3ug01VLS3z!sa$!s%%1!s%%g01W2S3{!t@$!s%$1Ng01WRS3|Q2iQ3sQ!ss&sO2S3}Q3oQ3t!s:'tO2OBO<fVO4Q3vQ!w':9!w'%~Q2A!ur$!t7$~O1S40!um'@O1S41Q3q!$OL01S42O2S43O2S44Q!ur4Q3xQ3~Q40!t_&40O2S45Q2AQ43Q!uf7Q!ua1Q3|Q2@Q41!sg'!ym%!tQ,Q42!sA'!tX$6OBS47O<p+01@O4Q44!ul'!$DF$nQ2kO2S48p,5f!zj-S49g01X5S4:!uz%!uo%48O1S4;!uo%!sV-1S4<O2S4=!sK$:!sh%>!uw949Q4=!ucK48Q4;!uH';O2S4?!tH0Q4<!sD'<O2OBQ4:!tQ'!xc'!t_,@O<p,4FRB0O4S4AQ4>!v'%g01YQS4BQ4Bg01Z0S4C!uJ%D!$Ts1!v#$P!$g2,4E!w-&F!ub:DQ4E!to'E!wr646!tb$Hlv2O4S4GQ4Fg01ZOS4H!y|&I!#30$!xY$S4JQ4H!z24K!sI'!tY$L!sI%!wd1M!sI'!wm$NQ4H!{^5?!{^$4O!#4K&!vY$OO1S4PO2!sX'!#3u9A!#3u/D!#3uFB!#3u14Q!tG0Q!w7$4H!x:%!s>,!x:&R!sA$!zM$S!uR'!y6$T!tx$iO1S4U!s]'sO2S4Vg01[4S4WQ4E!tl$EQ22O1S4XO1S4YO2S4Z!$^U$!wq$S4[!s~'YO!$^n%g00P0S4\Q4E!s<$S4]O2!$nh%4^!s/'_!s^'!sl$`g00\_S4ag01[\S4b!sc%f1O3pB0000i232HapB0123S4cQ4`Q4a!si']O2S4d!t$%pB1!sI$eg01\@S4f!$d'+4g!sW%!$e:,w!s@$!s1'vO2S4h!sn+!tv$iQ4f!#;6-4j!sk'!#=,%!sb&!sB$k!vj'jO2S4l!sp1m!sp$4addrp+02J!$be'o!$bC+!s?&O2Q!sr+!$c?'p+02L!s[&!vo'!s+%f4Q3yg01]QS4ng01^7!vx'O2Q4[eS4oO1S4pQ4^!#3M&Rg01^XS4qO1Q10Q4qO1g02lnS4r!#97$_DS4sQ11f!{U$tf1g02mLS4u!$fb$4S4vg01_bS4w!s8$g021QS4xg01`dS4y!s;&1aOS4zg01anS4{Q4{g01bNS4|g01`@S4}Q!sQ&Q4zQ!sG$Q!sB$bnS4~!tX%dcS!$ts&cYS5!u6%6O2S52g01eFS53!s9$P!$vb1!s%4!~D%54!$gk&!s$'S55O1S5!sy$7O3S58g0225S59Q!t<&!#4y%2S5:O4g01eiS5;O7Q2VQ4{O1Q!u=9Q!u8$Q52Q59g02o4S5<!s7$:Q!u%%3lO2S5=O3S5>O4Q5;O7O8g01fI!su,|O2S5?g01fkf0f2Q3yQ26g01h=S5@O2Q1t!s6&]f0f2O2Q5@O3dg01iI!u1$wf1O3O4S5Ai244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}&$7i284__x!#E;$8!y\'!#E\%56O2f!#8H$f1Q1qf2!uQ$!zc-127!s+$8f!$`<-fGO3i297__arith!tF$9i2:8__sat181!s8$:i2;!s8&77!s8$;i2<!s8'8!s8$<i2=!s8'9!s8$=i2>!sn'0!s8$>!st'?5cstr6!s5$?i2@!s5$5!s5$@i2A!s5$4!s5$Ai2B!s5$3!s5$Bi2C!s5$2!s5$Ci2D!s5$!tv%Di2E!s5$!t=%Ei2F4cstr!s4$Fi2G4Hlv!sB%Gi2H4FRB!s_%H!s:'I4Hbd!sH%Ii2J2H!s2%Ji2K1!sK%KQ1!$WA&q!#4D%!w0%g01ihS5!#<J$m!wc'qf0Q!#Qn,!#IL%5Cf@!#YL,27O2S5DfM!#JL%qQ5D!s\/g03^o!#S[%2AFp+028p+026fjO!$o=$!}0D!s%bE!s%?4X!~-3O1S5E!s;5!s$SS5F!vD/8O2O2!#DF%3~!#JzD:!#>'/=!#>'F;!#>'15GO2S5H!#8r$!#G~%sQ3qQ5GO1S5IO2S5JO2S5K!#Gl>45Q5HQ5J!#GaK!#J?$}Q5GQ5I!#Bv%5I!#J4%WO4Q5K!#J4::O2O2S5L!#J4-5LO1S5MQ4!uI$N!ty95LQ5M!t:'MO2!#Id%!#Hd&AO4Q5NQ!#Ee$4GQ4FQ4IQ4JQ4KQ4LQ4MQ!#C59@!t_%!#C5/5OO1S5!#C5DB!x00E!x0GC!x03!#C5/5!#C504RQ4SQ4TQ4UQ4VQ4ZQ4_Q4cQ4eQ4gQ4iQ4jQ!#>t2K!#>t:K!#>t=M!#>t7Q4pQ4^p-0!x{,11Q1JQ4qg02jDS5Rg02k0S5SQ11g02kYS5TQ11Q4B!s%$DO1S5UO1S5VO2S5WQ!sO$Q!sJ%5UO2S5X!s4&4CO2S5YO3S5ZO3S5[g02lBS5\O2Q1RQ4qO1O3!#?o&Q4r!sZ$!s+%!#?W$f4!s65tO4S5]O4f!sR<!s<3sQ11f!w^$^O4S5_!s|7!sJ$4O2S5`O4S5aO4O4O4Q!#@u%Q4x!#>%8!#>@?3!s+$FO2Q!#?:'2!zV$b!#>5%!#?0+!t,W!#?<$bQ!#A?@55!#584cO2O3!tc$2!tXh!tO%wO2S5dg02mjS5e!#A{&EQ1EQ2IO1S5fO1S5gO!tB'S5h!tEBg02EGS5i!taV=Q!#CN-20O1S5jO2S5k!tL&g02EkS5l!sk7f6O6S5m!#CqK!#E`I!s%J!#;;:5Q!#:~hnO2S5o!xm0O8!s$%Q5?Q5ApB212!#AA$!#AV$6!#D<$!#D4$i2L4__x!#ac$Li2M4__x4!s4$Mi2N4__p!#Dl$N!#3k3oQ5Ff3!#4u%qf4Q5c!#Dq&yQ1w!}6%p!#jc%3l!s6%qf7!sX%5nf4!#4z0!s+2!#EE'!s+$L!s+$M!s+$Nf0Q1y!#Aq%4]O2S5r!#=|-LO2S5s!#6:,NO1!#F0-CfDp+01]p,3USPO!#EB$!s+%:!s+$;!s+$<!s+$=!s+$>!sD-?!s+$@!s+$!v|%B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s2-I!uw%!#CX&!#eM+3`KS5t!#eM'!#eE15tO!#eE@!sa+w!s^6!#>,:<!#<L$u!#ADD=!#<:/@!#<:F>!#<:2vO2S5w!#?>+uO1S5x!#AL,vO1S5yO2S5zO2S5{!#?Q9uQ5x!#?Q&xO2Q5wQ5z!#ATTvQ5y!sm'y!#AT%ZO4Q5{!vM;=!vM%|!#AT/|O1S5}!#AT%~!u%:|Q5}!t:'}O2S60!#AW1DO4Q5~!#AWUC!tb$61!#@6-61!#@6&!x@>E!x@0H!x@GF!x@262!tD02!#ATcN!#AT:N!#AT=P!#AT=!xu$!#@-$!#@++sQ11f1O2S63!#>U+!#8e?0!s+$2g03alS64Q!#8y+VQ1WO1S65O2!s9'lO2S66O3O3g01d<S67!sg+!sI'ZO2S68O3S69!#=M&!#7V?!s[$!#qs$Nf0g030YS6:Q65!t<&;O2!#sV%Z!$TG$1127!#TY&O!#Q\$!#5;~!#5;5!t|&!#7P%6;O2S6<Q1[O3!#tk%6<Q3iQ!#RP$3j!uX+f0!#|:$6=!#RL$p,3U16Q1uQ6<!#|w%3bO!s}'5Q1l!}d&5|!#4tD>!{Z0A!{ZG?!{Z3>O2S6?!#:g%}!#4l+6>O1S6@O2S6AO2S6B!~i?60Q6?Q6A!#4dS6>Q6@!#3P%6@!#4d%[O4Q6B!#4d:>!#3$$C!#4d-6CO1S6D!#4d$6E!ty96CQ6D!t:'DO2S6F!#4d1EO4Q6E!#4dUD!tb%G!#3F/G!#4dE!$WL/2!$WLF2G!x03H!tD0H!#4dcO!#4d:O!#4d=Q!#4d?!#4a2!#LM$!#4\&g03c0S6I!#GtT66Q67Q5d!#D\&6!#3~:!}w'l!}D&Jg03cTS6K!#i$%!#]p$!#3Z~!#3Z3O4O6Q1[f0O!#a1$K!$0T+1[!#5_%L!%O;%1!$16&[f0O2S6MQ1y!#5f'!z9$Ng02;IS6Og00RiS6P!$2P+1!%QF4!#IO4!s/2!s%$2JO1S6Q!#I1DO1S6R!t6-!sm+FO1S6SO1S6T!sP,UO2S6V!#H+%f1Q1qQ!sd05Q!sT/WO2S6XO2O2O1Q4a!~t&4O!#5tD!$oW/2!$oWF2A!|j3YO2S6Z!{r%4P!#5t,YO1S6[O2S6\O2S6]!#yA9OQ4P!#yA&PO2Q6ZQ6\!#5|TYQ6[!#4h&[!#5|%]O4Q6]!#8|&O!#5e'5P!#5]%^!#7X9OQ5!tb'5PO2S6_!#5]1GO4Q6^!#5]UF!zJ%`!#4?/`!#5]E!$`+/2!$`+F2I!wq3a!tD0a!#5]?f!|q,b!#4|&[!#52-6LO2S6c!#v0/6d!#6>HR!#6>:R!#6>=T!#^R@!s%%!yC,1!#^X%Q5R!#]}/4BQ5VO1S6eO2S6fQ5[O3Q!#]mF!#\e15aO4f4Q!#]e95_!#\rF!#XmW!#E0$!#]%$1O2S6gQ68!#[Z2!#XP0!#[_V!#Vd$k!#\Sg!u%%kQ57!tv%6g!s}hdQ!#]B+5Q5jO1S6h!#]:+6i!t,C!#]5\!u8+S6jQ!#\x97O6!uX-!#=S9!tQ:!sy:8O6!#zYDe!#b>&3Q11Q6R!#Ko'6WO2O3!#>H&7O6!#\&&!#\+H!#[|$!#[t$!#[l$i2O4__p!#tU$Oi2P4__p!#\L$P!}I9!$GK&f2Q1ZO2f0O2f4!#7<%nf2!~q&Nf3!#zA$!sA$yQ1wf6O2S6k!#\N+!s6$lf9O2Q2Yf;Q1yf5Q!#;L$Q!#@B&!s+D!#\d=!s+$O!s+$Pf0Q1oQ6VfEO2Q5rQ1yfE!#?@&!#4O,U!#\g0EfDfIfOp+01d!#\k%!#Ab$!#AzGi2Q!#{S&!#zZ$Q!s+$!#B4eg032`S6m!%&V$!#A=,g02?OS6nQ6U!#`i'!#?c%n!yR%!#?I&O2eg03d1S6oQ2\!#S`$pei2R2Hx!xl$Ri2S1!s1%S!z8$NQ6p!w=-SQ2YQ25!#CV&^p+02AO1g03eIS6qO3!sC80LdS6r!sC;N<S6sO3!sz6faS6t!$a`+!sc&g03h;S6u!sN&!#Dv$!t$+!s>-!#<V%3!s@5!%fX%!t$$!$L%D2Ap+02@p+02Cp+02BO4p+02>!$L%%aO:p+01I!uT3CO1Q!v17!s>$r!s>:!v#3!s;$!uz5!uC&D!uu:D!uu<D!uu3g03iTg03j6S6vg03jSS6w!tK&E!u8%2g03k0S6xQ!s@1rO2S6yQ6w!t&&E!tD-!t}$S6zQ6xg03kNS6{Q6yO1!sT2!%k%&O2S6|p+01L!$[y'26Q6zQ28!u7%26Q6|!s4$!$ZV'26Q6v!ta,F!t{&Q!tv/F!tv+}!tH,F!tv3!t40xQ6{Q6}!ty/F!ty1!sU%!yMEF!u]$p+02Hp+02!%+8$2C!yM&f!$d8'!u>1H!u>7H!u>&!tb,H!u;F!sd'I!sd&!uJ/I!uJ8!zP1J!{$:J!{$:J!{$7J!{$-S6~!sZ3K!sr:K!sr7K!sr/70f6!sD5q!#]M'!s;%LO!#:a$!w-,f0!v~$S71!w%%f0!y9%7!v|-M!v|/S73!vA+!#^%$f3Q6qf0!$So$!x-+6q!t#&4!x&&6q!t$&5!t$,L!w~93e!sn&!sc%75Q!tC'6Q26p-0f0Q4aQ6Ki2T1bn0112T0002!$BP$U1e!tg$US76Q6mQ28!tk$6Kg03klS77!v|3N!w<:N!w<7N!w<-!$XQ$212Ki2V3E!$6O%Vi2W1E!tQ$Wf0O1Q70f0!s5,n20010!s#$2110!s3&Q6~g03lK!|?,J!zW$!vD$!x>%!|?$G!|?%!|S$1kg03n6S78p+01jO!xG%DQ2EQ!|}%=!%y>/p+02<p+02;p!$2F$cQ1<Q2Gp!$'M&S79!s;'H!s;-:p+029p!$6>&7p+026p+025p+02!td$3p+02!%xD3p!{W&2KO2S7;O2S7<Q2MQ!%y%1!sM&O2S7=!si<OO2S7>O2S7?p+021Q!%xx,Q2SQ7>!%xI-S7@p+020!sI1;!sI1Ap!$_o-!$`l&Op+01iQ2Up!$`t$Wp+02FQ!%xe,S7B!w/%g03nlS7C!%yS&40FS7DO2S7E!w?@79Q7:!u|+g041dS7F!}n,g043<S7G!s5,4VS7H!s5,5mS7I!s5&O4O!w?+P!#Z4&!#}C$g!#ZV,7JO2S7K!sP-!#}p0!#Zm'6hO!#[>42S7!zC$!x`4!x?+7=Q!w`-!wE'!w&9p!$ew'g047HS7M!w&$OSO2p!$eB&Lg048hS7N!#Vs'!{X%Q7B!sJ+KO6Q2D!{[3>!wB4=p!wG+!{[0LO1!vZ+!{X%!s8$p+02!{ZG!zj7K!{U+OO2!{R:!|e&P!sf<!{R$Q!tW%2!{O4Q!{+/p!w8$!sF0O!sF30!wJ2!{I%j!{I&i!{I&G!{I,f0!#7&%!vt-?!vt4>p!vy+!vt0M!uU%R!vw0!s;&Sp!{l+p!w#@!v:7L!vz+TO2S7U!v}:!x2$S7V!si<!v}$WO2S7Xp!x6$!w$3W!#3-0Yp!#53/!sI$T!sI1Zp!$l8'!w3,!w-%k!w-&j!w-&H!w-,Q2Dg04:AS7[Q1U!{-&7CQ!#3E5!|i$!w8%!w30N!{%4!s8%!v6'Q!#3^'NO1Q7!sZ'Q7!sR'Q!#3O$N!#3O%7KQ!~H%!w\3!vl7M!wW+\!{S<M!to-!sc5!wQ$]!ze%4!wN4]!{033!sF1\!sF3!{u%p!wM0l!#3=%Mp+02IOSO2f0O3i2X2mspB012Xg04;T!$JG,!$o]+p,1P!yT1!w\0!$ry%f@fCfEp!#=I&MQ1`!uW'1a!s0+bp+02BQ7P!ty%!x?-p!#8m0p!|#A7VQ!zv'!zX&p!z:6p+02Hf|fBp!%$5'p!%$I'Q6O!#@y2M!#F[9M!#AQ9M!#AQ6MO!#N]>M!#N]9M!#N];M!#N]2f9f8O4Q5BQ26Q28Q2!#EI+f0!#I^2!#C\%!#I^/N!#I^0!#FE-T!s}8!#Dk$!sM03y!sM%!#K[%!t@-!vK&2S7^!tC/M!tC1f3O!#LR0!wB&!su$7^!#Fi%f4!#Gv'!xr%!|>$8O3ep!${/&AObf1!#s]$012K!{3%Q2DQ1D!#3R?!#7_-7RQ7S!#345M!#34'M!#34'M!#34'M!#342!zd5!#7D&!zm-2R!zp'Q!#6/8!|a,!}e&HOSf1O3Q!&A,%p+02Kg04=3S7_!sX$Q!#Fy$m!#3k$tQ2Df2O2f1O5!#:^%!ux9@p!}8+!#6L/O!#6L3O!#6L9O!v>+O!v>+O!v>+O!v>3!~-3!#5g6N!#6L'`!#6L;N!#6L:N!#6L'a!#3f$5!#6L3a!#6+24!sF1`!#6l3p!#3d4!#CG$!we&JOSS7bQ2D!wg/MQ!wb$20!wb&o!wb-0O2S7cf3O5!#V/EPp+02Op+02Rp+02Q!#Ln$MQ2wf4O:i2Y3HA1pB112Yi2Z3ms!$C;$Z!t[/L!t[%1o!t[&n!t[,Q7bO2f2O5!$by&4>G!}]'!&F+,7d!sW&!~x$7dO3Q5Bg04>dS7e!u$'O2S7fg04@7!s8$g04ANS7gQ11Q1!sk$hQ2ug04AmS7iQ!s^&O1!#u>$!&9Y+p,4gops!ui$!z%,Q!z%+Q!z%+Q!z%+QO1O4Q7JO8S7jQ7hQ!tE'Q7ff0g04CCS7k!vd,p+02T!t$&SO1f0Q1_!s2&!#:V%S!#:V'SO1O8g04DjS7l!u,DQ4{!u\%F?S7m!sUDg01<DS7n!sE&!uA$2O6Q4{Q!t;LQ!t6FQ!t1/SO2O6S7oQ4{g04GT!sdE2uQ2VQ2tO1O7!$r1$S7pO9!s1%O9i2[3rfdi2\3fd'n200112[00021012\1112!#mn$[S7qO5Q7f!{`?f0p+02NQ2wf5O:i2]1m!sc$]!$8~%7!&EW$t!$8~$7M!#Yx&!#}|%7MO2p,6cpc!$G%&p,6H!s5$!%/+&!sE1!si$!t&0!|J-P!~#&3!|J%22!{v%r!#9R?Dp!#g>'!#6X/S!sc%s!#6[/!s;&t!#6^5S!{[+S!{[+S!{[+SO1O4S7!}-$v!#6d+!#B$2!#6#6R!#6d'wO2S7x!#6g9R!ti%y!si<OO2S7zO2S7{p+029!#6m3z!#J@0|p+028!sI1w!sI1}p!#Px9!#6}$!y3&OSO2f6O5!#_b%!x_2!%7%$!x3,O!x3&2!x3&1!#5W-!x08!x'%p!$/K$!x0-R!#;b3R!#;b9R!x&+R!x&+R!x&+R!#;b2!#Fy2!w97Q!w|+~!#;b;Q!#;b:Q!wv'80!#:w$8!ws380!#;B27!wp1~!sF3!#^>6!#@X%!}71+02M!wy$5O5g04Hh!#K/%!~Z%p,5Hnob!~_%!#41'Cl!&Up2!uB%!&Uw7Q7hQ2uQ!#9NITQ7uQ7JO8!#8y3Q!#8t$!yL$Sp+02V!x=&U!#8t,U!#8t'U!#8t'UO1O8!#7ZNo!#82~02UO2O6Q!#7K-!#7=>p!|3$2w!#662!$VJ1Q4CQ1w!s+$!$3k6Q!$4F/TO!$4FER!$4F-S81Q2\g035_S82!u\'!xd$Q81O3Q7h!sl<!tG-!%[~F2!%[~/S8!%-#%!z5&2StQ1@!&un>!%OM%=f7Q2N!#tN'1=f6!~f3_!~f+_!~f+_!~f+_!~f%!sh/5Q7!%qk%!&nM$9p,1Pp+02`O4Q2Y!&nS'f;f:f8!&m=&5!sW$mQ!&n0,p!{&'R!&n60f;O!&EN%1o!sJ%!%/y$!#~z%pQ1qQ1N!vC&!#8V+Q!&mx$!sM$x!s+$df9O1Q!&q>&Q!&q9$:Q1gQ1iO!$b%$!&Ei%!s$3!w4&!s+:i2^2a!zX%^i2_2a!#FR$_i2`2a!#mZ$`i2a2sp!s2$!%2w$]i2b1!#Wr$bi2c1c!s1$c!x@5RQ1~O1S84!tM;Q7h!sW/2Y!#3%'p-0f!wp-!#bQ%f0O2S8!&:{%1oQ1wf0O2Q1yf0Q!%5_$1P!%6F$86O2S87O2O2S88!#9y$!sn$2MO3i2d1ri2e2fd!}a&d!#p'$12e10122Q1df1O1O2i2f3a0'!uW$fi2g2m!s2%g!u<+12dS89!#@%B7sQ!#?]$!#>}?!#>\'7yQ!#=},!#=b&!#=GBp+02Np,1c!#\@$!#B1$rf6p,6HopenFQ81!{H'T!#A-Jp+0!#<~$Ff8p+01dO;g04JE!#984!#9&%!&h1p8!tO$!#NY+N!#;:%3HTPOFQ6O!xG%Q2N!~|1!w/$vO3S8:!s:-K!~O$S8;!~R+!vR'!v3%O4S8<!~X/!tt$+02OQ!&y}&lO5S8=!~a9!vF%!&yq8S8>!~f,G!&nJ%8?!~i6G!~i&F!~i-S8@!~l/p!#\I&!~o0!tw&!~r1S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8GO2S8HO2S8IO!#IN$=Q2NO2Q6OQ8:Q8!%$g$=Q7v!s:&;Q8H!s:'K!s:&<Q8G!#Y>$6OQ8=Q8Fp+01i!s4$>Q8Ep+01h!s4$?Q8Dp+01g!s4$@Q8Cp+01f!x7$xQ8Bp+01e!s4$!u[+8Ap!#e,'!$y[$!s$1g035>Q1~!s%$K!#3E+0!$:b%!u{$JQ2Yg04Kd!vF&Rf2f1O4g04M7!#F;'T!s;%!$Fi&i2h1Bi2i1n!#3+%S00012012h12ii2j3pat!w-$jO2!#LD%1[!s+$!%3C'f0!$m=5!%3$&!$\8:!y1$KO2S8L!$P\/81O2S8MO2S8NO!$\Q&8LO1S8OQ!$Oi'8MO1S8!sj$QO2S8R!$N,88LQ8O!#O/%8OO2Q8NQ8Q!$OiS8MQ8!$Nt&8P!$Oi%nO4S8SQ8R!uX;!tg$TO2S8U!$^m-8UO1S8V!$P6$8W!u/:UQ8V!t@'VO2S8X!$P61XO4S8YQ8W!$P9UWO2S8ZO2S8[O1S8\Q!$Ny'8[O!wF$]!$PBAY!#AY/\!#AYFZ!#AY0^O2S8_O1S8`!tM-_!tM%a!$PK:6bQ!$OpJcO!$j^%8!$Pt%!sB1!$Os;eO!$Os6S8c!%/J+26!yM,!s%3!$P#/g04NRS8d!s1%O;!sH$!#^E'8eQ6fO3Q5W!$P6'!$Pe96eO1S8fO2S8g!sB34C!uC$5YO3S8h!sp&S8i!ss&!s/f!$Qs&!s$5!$R,E8!s65sQ11f5O2S8jO4O4S8kf2!sh7!sN$8O2S8lf8Q!%JL+8m!s5/!s2/!$S7-!sv:7O2S8n!sg;S8of4!sA-3!uDJ6O2S8p!#7T&!%2?`!$R1$=!%/Q,!yE&q!$T9%!s>%FO2S8r!$RLHg04O\S8s!sB5!$P35g04P@S8t!$Pf78t!u488t!u4'bQ67!u1-9O1S8uO2S8v!$R5&8w!$Py9!sk,!se%!$/d$8O1S8x!ux%y!t'$!$v+'!v6&z!$Q-'g04P`!t#7O5S8{O6S8|!$TgB!vC6g034ZS8!u$9!$SU68tf:O6S8~!$T278tQ8w!uwA!u_0!$={'90!u_+S91O7Q!uI$92!uIC!$WT~5:!xE'93!$VY:;O6S94!$Z1b!%;6$!%RS&8r!$Vm'!%S@M!sf'!|q%:Q68O3S95Q8q!$Wc+8!$Wa\i2k4__x!#a}$ki2l4__x!sT%li2m4__x!s\%mi2n4__x!sd%!'--$N!s+$O!#9VB!%1G%f!#{;$!#pU&!#{{&f6f7!#}4%f8!$Gd3S9!#}r,:!$E2%7f8O2S97Q6wf9!$D#-S98!s^&!#E;%7O2S99!#ID%3lf5O2f=O2Q1of5Q1qf6f!%LF$1of6!#Ia$f7!%$-$9:!sA%!$Y3ck!s+$l!s+$m!s+$n!$YK-f0Q5r!#~C+g!#~C%S9;!#~u%!s8$r!sE,!#>6,fO1!%5%2!#FU3!$Y{-YfMfNp+025!$Yy$p,5LOSTKO!$Y9$!$t}L!$YukQ3dfOO6!#Ht+3ifC!s;&S9<p+01Vg04QDS9=p!#nC0p+01UO3g04RbS9>!sD6TO3p+01CQ6O!%z,%!#Pd$2loQ3d!$[8$1!&$s$l!#I[/9?!%UW-S9@!yW'\Q3dO2S9A!sa'NQ3d!$l'$3^O2S9B!#pm$Q1u!s?+1wO3S9CO2S9DO2S9E!#K[1!th+O!%|B'!#KM$f~!v<'6OQ9@Q9EQ!%X/'5CfYQ9?ff!sD&AQ9D!vc-fQ!#I]$!#H<F8\Q8]Q8`Q!#FAZ8bQ!#E@G!#DW7DO2Q!#D1+9F!sM&!s/o!#D:X!s+-8pf7!#B?,!s2-S9Gf3!sA-2!#BJ17!s64!#Dn$!#C{?8n!t=;!s23!sa/!t0+5`!sO1!#CdF!#BEIQ!#B@Z!#AS&!#s~%!#BM+:O2S9H!#<~'I!#BEB8vQ67Q!#Au,!#?7%J!#AZUQ!#AUP9O6!v2;9I!u+G!#AB/K!u1&!#@uCh!#A?Y!#@j<:!$q@/!#@ge!x:&7O2S9L!#@r5!#Jp_!$u{%9L!#AqP8!s[$5!#AXe!#AP$!#AH$!#A@$!#A2K!#@v04f5!#@v&6!#@v5M!#@v+8!#@v%5f6O2Q6wf7!$]t5S9N!#@s%5!#nR$5qf;!#@Y$4Q1q!sc%!#Za$1NQ3l!$sJ$!%PQ%1Nf6!s7$Q9:!#@rw!#@l/!#@Z[!#@I+!#@G8p,7Hstk_rtO!#?s$!#@Q~!#@Q:!#>W$1[O2e!#=G-BQ9C!#=%,h!#=%~!#=%=!zJ'!%;Y2v!#UHf2Q66!#U8%:!}VQ!sf$69!sf5!}WI!uL'oQ3g!%vy%Q1NQ1Nf!%J=%9OQ1lO2f2!%w+8Q3^!yt'3SPHO!%u7$!#G#~!#G#A9<!#Z$'!#i$0f0g04TAS9P!#e|-!#hy'!sS%!sC'!'R@&9Q!v}$!#4j$2!z8~!z8~!z8;2!z,V69!yz_f0!yy'9O!yg<9Q!yg'5CEIL0!yi~!yiC!yA-PO2g04UZ!y5-!s=$fbO4O6!#N<,2jQ2k!s+$!&=M+f0O2Q4CO2Q4:O2i2o1!#;G$og04W6S9R!sS&48!%oG$9SQ!&=`,4;!%j$$9TQ!&6Q'!#mP89SQ9T!&=CP4?!$0X%!#n-$!t7%U!&=104@O<!#Lv~!#LvZ!#Ly3!#j?'6fQ5YO3!#L|'V!#L4&!s/j!t@,d!s+$e!#l6%X!%=K3!s$5S9W!#MEJj!#M&/!#i,9!#j^78p!sU<!#jQ?!#Lk%!#ia45`!sU$!s?'8o!sJ68m!#i{hd!#i`,!$ou$W!$o[%9X!#G:m2Q9X!#<b;!#OE~!#OE;9HQ67Q8y!#O,'Y!#jLIEQ!#jD%9Z!#O=6!#O:m!#iN<9Y!uSBZ!#Nz1!tkJ!yBD!%xg,5jO1O!%yxJ!%xTc9!%C[+9[Q!#i\0!z>H5d!z>2S9\!#Mxu!#h2Rw!#LK,1f8!#D'$Q!#gf-;Q!#gF+!#g<-7O2S9]f>O2S9^!#M5'1w!#MF$S9_!#g'~!#g'+9;Q4<!#M@I!&:Z$!#;0&;f=fA!#M:1!#fS~!#fS@O4!&sL,!#e#$`fjO6p,4CRB0Q1o!+%W&!&QY$2:!%va'8U!$0$03O2S9aO2S9b!xJ%8V!$/x+9aO1S9cO2S9dO2S9e!$,o>8XQ9bQ9d!$/pS9aQ9c!#?N%9c!$/p%oO4S9fQ9e!$/p:R!#nM$g!$/m-9gO1S9h!$/m$9i!#AC9gQ9h!t='hO!&7p2YO4S9jQ9i!$/jUXO2S9kO2S9lO1S9mQ!$-C'!s7%nO2S9o!$/mAZ!$/m/]!$/mF[!$/m/9pO2S9qO1S9r!tP-q!#8W$s!$/med!$/m&9tQ!$/m2dO!$/m<f!$/m89u!#C[M!#C:s9V!#Bt@v!#Bt78k!#@w+!s=/l!$+Y/!#B>J!#Am$t!#B#,!#BP:3Q!$,%j!vr$5fO2S9w!#:[,!$&?$7O1S9xO1S9yO2S9z!#B=g<Q11Q9zQ9wO!&7zP!$'$D!$%#}6jQ94O7S9{!#=\Id!uR0S9|!#=Q~!#=QGf1!&4z-!$vx%!#~e097!#dg$9!#dg5}!#=w-!#dg$8f9O2S9~Q6wf:!#~_/:0!#~_08O2S:1Q!#>5%!%Xh$:!#~3~!#~36h!#~3&:3!#>=%h!#>=-h!#>=/gO1Q2:!#Vk'!#<6-9!#89'eO2!&6h$mfNfOp+026!#>T~!#>TF!s+$Kp,4LVB0Q1oQ43g04WaS:4O2Q9R!#BV$Q8VQ3q!$=x%S:5Q:4!#VP'8V!#U?$:6!s<%3w!yY+Q11!%FZ%!&f#$1!$?e$Y;!yu%0O2O1i2p1y!sJ$!$XD$SQ:5Q:6Q3z!zT7N!sy0!s19N!sS&3y!t=&Y!tH+Z<!#E]$0O2!$K@$012]!s+$iQ8V!#?w%!u_&Q1wg04Z`!#?x0!#?r$!tG9B!#>_%3qf0O1!t,&S!#Xa%9UO<OBQ:4Q:4!sN&:4O2O<Q!#@@$!#>}F9mQ9oQ9rQ!#=#Z9tQ!#;~J1Q!#:c9!s+/5^f9!#:L,9!s='`f9!#9i%!$B/=9O2S:7!sg/S:8!s519!s5/!#}5@l!tX3!sl,:!tg+8j!sw29!#;p1!s658n!#<$h!#dO$!%o?,6TO2!#P{+6!+U&$3S:;!#;}f:;!#W1P|!#U+m!#}@9;O6Q!$>k+:<!#<j{9[!#|R:<O6S:=O7S:>!t&+!#S'xi2q4__x9!s4$q!s+$!#<fI!#iQ$Q1Nf3f4!#xy+!#zF$!%mT$!#<p-~!#<p$:!%]74!#<m'<!#<m%9f:!#zV$;!%^L7yQ1w!%n&%Q9]f?O2S:?Q!#Sl}q!#<j4!#<XJ42Q4!#Su&:4Q3q!#Mm4e!uS$1fBfD!#<[2!xN%!#T1~!#T1;!s-$Kf!$kR,DQ1eQ!+jM'!s0-2Y!$~%&f0Q1CQ4a!$l5%2DQ2Yg0236S:@!'6M$!$gC/g024SS:A!$g[A!$gS;f1O9S:B!$g}&Q7h!$k72!$~y/XO!$~y2!s8/!$}B/W!$~#&:CO!$~#:W!sc@OO2S:D!$}<$>!$~#2:D!$}_2=!sF1C!sF0!$h<%!${Z%,2loQ2\Q!$wG2!#SB7V!#Su/Y!#SuFW!#Su/:E!$xE=!'M;/2!'M;F2!'M;/S:F!yA&89f4f3f0ORg028oS:G!xP&Q3d!$nv'Sg02:KS:Hf0O1O6O2i2r3ms!$q2$rf1!$w&%!'PV-f0O2S:I!#\?-TO2S:J!$s3+q!#Fw-TO2Q1wO!+^m+!sf$KO!'O04!s@%L!$CB-!t$$MO!'LN4!sR%N!'HG,!sR%O!sR%!#[G2!sU%PO2S:Q!#vL&!#39/!sc$RO2S:SQ4C!#5q$!'I61:RQ:P!wI9U!w|0X!w|GV!w|/Q7hQ:E!x#%f3!wP%!s$,i2s3Σ!wZ%sO2!#3;XQ!#367Q!~JMY!~J4Y!}e;X!~J+T!~J<X!sc@!~J$U!%Ro%!~J4U!~J3>!sF1T!~J7U!xU$!~J<:F!}L>!'UV/2!'UVF2!'UV/S:V!}L,5f4f0ORQ!}G8TQ!}B,!};&2!};/!}/1U!%&E'!}+3U!}+'!|x1!|l1U!%'+-AQ!|]1U!'j%,!|C:UO2S:W!$#y%!|@7WQ:PQ:EQ:!'}v1!{1%!%Ia?!%41-4!%41%Xp+0!%^j$Z!#>]%Y!%41,Y!%41'Y!%41'Y!%41R!%3YQW!%Ep~!%Ep$Y!%4dIf3Q2wf2!%{u$!~s~!~s0[!~s4[!~6;Z!~s+X!~s<Z!sc@!~s$Y!~P%A!~s4Y!~s3@!sF1X!~s7!yc$V!~s<8^!~s%9p!}u,7f6!}u=V!}u54!}u=WO2S:Z!}x:W!}xG!sh$[!}{=!sF$\!}~28[!}g;8Z!}g$VQ:V!+&j5!y^&1!y^M!#E^\2O9!zBK\!zB4\!y];[!zB+]!zB<[!sc@!zB$^!yw%B!zB4^!zB3A!sF1]!zB7!#5+%!zB;9p!#:7=!'ev/2!'evF2!'ev/!{=,8f7!{=02!{=/W!{=55!#DI61O2!{F/XO2S:_!{F:X!#DF2!#Qv%!#DC2!sz$l!sz1`!#D@6!sO$n!sO1a!#D=91O2S:bO2Q2>Q9l!{u;9kQ:bQ8^Q8^O!+/tJ!#:V-8!#:V%\!wq$!wh$!#:V%]!#:V,]!#:V']!#:V']!#:V~!#@Q$!#:V~!u9%!#:VI7Q2wf6!'{n$!#3i%3!#3i~!#3i&4!#3iL^!#3i3^!#3+:]!#3i'c!#3i;]!sc@OO2S:d!#3F$D!#3i3d!#3i2C!sF1c!#3i6Zp+02Y!#RFP!'pm/2!'pmF2!'pm/S:e!#4g=]!t+0`!t+G^!t+1f!#4j+:f9!#4j/4!#4j-Y!#4j47!#4j64!#4j0[O2S:g!#4j9[!#4j24!#4j84!#4j0!sz$h!#4j64!#4j0!sO$i!#4j94O2S:j!#4j$!#Ha3!s`$kO2S:!#5+;:kQ:jQ:eQ:e!#5+0!v035!v01\O2S:m!v0:\!v035!v095!v01!sz$n!v075!v01!sO$o!v0:5O2S:p!v0:!s`$qO2S:r!v0<qQ:pQ:fQ:fO6!#84S<!#84%`p+02_p+02b!#84%a!#84,a!#84'a!#84'a!#84~!}k%!#84~!u9%!#84I;Q2wf:!+,m4f7!y|1^!#R1;_!yy38!yy98!yy1_O2S:s!yy78!yy1!sO$t!yy:8O2S:u!yy:!s`$vO2S:w!yy<vQ:u!#5-8`!#5a/c!#5aFa!#5a0xQ:x!zw/!v[6`!v[39!v[99!v[1`!#Ux0!vX'9!vX1`!+A+:!#x6$y!vU:`O2S:z!#V==zQ:y!uw<!vR-d!vRGb!vR1{Q:{O6!~IR@!~I&d!wp$p+02f!~I&e!~I-e!~I+e!~I+e!~I~!yM&!~I~!~I$e!~IK?Q2wf>!~I%!zF3b!zF3;!zF9<!zF1c!zF9<!zF1c!zF<<O2S:|!zF:cO2S:}!zF>}Q:|!yk9d!zF0g!zFGe!zF1~Q:~O!+?r0!u}-=!u}1d!u}9=!u}1d!u}<=O2S;0!u}:dO2S;1!u}=;1Q;0!uJ<!u}-h!u}Gf!u}0;2Q;2O6!}CPD!}C&h!wA$p+02j!}C&i!}C-i!}C+i!}C+i!}C~!xv&!}C~!}C$i!}CKCQ2wfB!+><4f?!yq1f!yq9@!yq1g!yq<@O2S;3!yq:gO2S;4!yq>4Q;3!y>9h!yq0k!yqGi!yq15Q;5O!+D&/!uU,A!uU1h!uU<AO2S;6!uU:hO2S;7!uU>7Q;6!tz<!uU-l!uUGj!uU18Q;8O6!|FNH!|F&l!vo$p+02n!|F&m!|F-m!|F+m!|F+m!|F~!xL&!|F~!|F$m!|FKGQ2wfF!+C%4fC!yI1j!yI<DO2S;9!yI:kO2S;:!yI>:Q;9!xn9l!yI0o!yIGm!yI1;Q;;!yI%!u,6EO2S;<!u,:lO2S;=!u,>=Q;<!tR<!u,,30!u,Gn!u,1>Q;>!+HCA!{N/L!{N%30!vE$p+032!{N%31!{N,31!{N'!s0%a!s0&!{N~!wz$!{N~r!u9%!{NJKQ2wfJ!+\T7fG!xR%!xv6n!s@$!xs:!sN-oO2!st+HO2!xU830!y003!y0F31!y01?Q;?O6g04[ES;@!t=%I!#az~!#az&J!#azK34!#az2!s80!#a=-33!#az&;AO!#az933!sc@OO2S;B!#aW$Z!#az2;B!#az2Y!sF1A!#az5!|U'!#azN32!xH05!xHG3!xH/!#aw<33!t%06!t%G4!yK1C!#aw+PfO!#aw/J!#aw-o!#aw4MfEO6Q1!&cO$!yp$!yvzK!yvM5!yv45!y9;4!yv+D!yv<4!sc@!yv$E!yS%[!yv4E!yv3Z!sF1D!yv7!~i%!yv<;C!x{>4!x{07!x{G5!#u]8QfP!xx0K!xx-30!xx-S;F!x{&0O!&F\'fJ!#3{/7cfNO5!yL&XO2!yH0;F!s\+K!s\3O!s\,!#;5KQ!#;5%5!v/$!u~$!#;5%6!#;5,6!#;5'6!#;5'6!#;5~!yH$!#;5~!t1$6!#;5JPQ2wf!+Wl$!}o&!}lvM!}lM7!}l47!}/;6!}l+G!}l<6!sc@!}l$H!}I%]!}l4H!}l3\!sF1G!}l73p+032!#8dP5!}d08!}dG6!#8dI6!t%09!t%G7!#8d0I!~j,SfR!~j0M!~j/2!~j-!~#+M!~#3QO!%NI%!y}wN!y}M8!y}48!y@;7!y}+J!y}<7!sc@!y}$K!yZ%^!y}4K!y}3]!sF1J!y}74!z&%!#8k;I!y&>7!y&0:!y&G8!#8k8TfSf1!y#-N!y#/3Q:Hf1!y#2N!y#01tQ2Df1O2S;LfR!&c2A!#8&-U!#8&%9!tk$p+03;!#8&%:!#8&,:!#8&':!#8&':!#8&~!}t%!#8&~!wx&!#8&HTQ2wfS!#8&$!|}vP!|}M:!|}4:!|@;9!|}+M!|}<9!sc@!|}$N!|Z%`!|}4N!|}3_!sF1M!|}76p+035!#7|P8!|u0;!|uG9!#7|I!+g|/3!+g|F3!+g|/S;O!}{,VfUf3!}{-P!}{/5Q:H!$SG&!y[xQ!y[M;!y[4;!xv;:!y[+P!y[<:!sc@!y[$!'28%a!y[4!'283`!sF1P!y[77!y`%!#7Z;O!x`>!+Ib/3!+IbF3;!#7Z8WfVf4!x]-Q!x]/6Q:Hf4O1!&ca+fR!#7X55O2fV!#7UMY!#7U%=!zm$p+03?!#7U%>!#7U,>!#7U'>!#7U'>!#7U~!|J%!#7U~!u9%!#7UIXQ2wfWO:!$lu$f0!|{uS!|{M=!|{4=!|>;<!|{+R!|{<<!sc@!|{$!'?:$2c!|{4S!|{3b!sF1R!|{7!#>X%!#7XO;!|s0>!|sG<!#7XI<!t%0?!t%G=!}v9YfXf6!}v-T!}v/9Q:Hf7!}v0U!}v68O2fYO5!&SL,!s/~!s/IG!s%$eQ1H!s%$eQ1@Q1!&,+$!u%$K!'@o$!zr3fAf@f?!zx0!&pM3!s8%f>f=f<f;f:f9f8f7!zK7!&oc';T!{0<!&oc:3!&oc';!$e>$3!&oc3;!$e>23!&oc0;!$e>/f6f5f4f3OOf2g00`jQ7EO1S;Vf1Q2Wf0!'LW,!#p~$Bf1O1Q2Y!#3$^hp!-Df$!$$f83!,J^/3!,J^F3!,J^0;W!x,%!-;]&@!-6H2+03Nfmp+03Mf0Q1k!-0i&g02>4S;XQ1U!#<$4WO3!sX&!&3y$!&dz-n!yZ&1=f?Q85O3Q88O2S;!s;,2MO3S;Z!&d?<0!uV$!s$+pB012gO2i2t3fc!$m]$tO2i2u2F!s4%uO2i2v2t!%$y$vO2i2w2t!&>@$wO2i2x2t!&41$xO2i2y2t!'#E$yO2i2z2a!%%S$zO2i2{2a!sl%{O2i2|2a!sl%|O2i2}2a!sl%}O2i2~2a!sl%~!tq&!,1$&_!s-&`O2i302t!s4$30O2i312t1!s4$1O2i322t0!s4$!#|&L]!#=p%Ap+03@p+03C!#=p%B!#=p,B!#=p'B!#=p'B!#=p~+03@!#=p~!#=p$B!#=pJ\Q2wf[O:f2!#6+i!#6k~2DfM!#6kKT!#6k3T!#6kJS!#6k'[!#6k;S!#6k:S!#6k'\!#6H$:!#6k3!'K:239!sF1[!#6k:Q!#6a~Tfjp!-K4$!#6a9!&y^/3!&y^F3!&y^0;]!#6aDPfop+03O!#6a/Q!#6\9]!#6\$O!#6\6pQ;YQ!#6:Up!#63%p!#6,%p!#6#%p!#5y%p!#5s%p!#5m%p!#5g%p!#5a%p!#5[%p!#5U%p!#5OAp!#5I%p!#5C%!}2~!}2B!};LN!};:B!};4U!};4U!};KT!};+^!};<T!};;T!};+_!|p%;!};4_!};3:!sF1^!};~!};?k!};$p!};;!,^K/3!,^KF3!,^K/S;`!};EQfp!}B%!};G`!};%P!};7q!};~!};}!#?JKa!#?J%Ep+03Dp+03G!#?J%F!#?J,F!#?J'F!#?J'F!#?J~+03D!#?J~!#?J$F!#?JJ`Q2wf_!$<N$!#5+~!#5+aP!#5+9D!#5+3W!#5+3W!#5+JV!#5+'a!#5+;V!#5+:V!#5+'b!#4a$=!#5+3b!#5+2<!sF1a!#5+~!#5+=mp,1cfr!#5+:!%;\/3!%;\F3!%;\/S;c!#5+DSf!vd$R!#5+Gc!#5+$R!#5+6s!#5+~!#5+u!}&~!}&bQ!}&:EfA!}&2!%J^3!s8%!}&G!%Jn';d!}&<!%Jn:3!%Jn';e!|_%!%Jn3;e!}&3!%Jn0;d!}&~!}&?n!}&$s!}&;!%Kd/3!%KdF3!%Kd0;f!}&ETfs!}1%!}&Gf!}&%S!}&7t!}&~!}&u!#?$Ke!#?$%Ip+03!{=$K!#?$%J!#?$,J!#?$'J!#?$'J!#?$~+03H!#?$~!#?$$J!#?$JdQ2wfc!#?$~!#?$>!#4sBS!#4s9GfC!#4s1Z!#4s3Z!#4sJY!#4s'g!#4s;!%M|:!sc%OO2S;h!#4P$@!#4s3h!#4s2?!sF1g!#4s~!#4s=pp,1cfu!#4s:!%N,/3!%N,F3!%N,0;i!#4sDVfup+03U!#4sGi!#4s$U!#4s6v!#4s~!#4sm!|q~!|qYT!|q:HfDf@!|q0!%K,3!s8%!|qG!%K=';j!|q<!%K=:3!%K=';k!|N%!%K=3;k!|q3!%K=0;j!|q~!|q?q!|q$v!|q;!'A2/3!'A2F3!'A20;l!|qEWfv!|x%!|qGl!|q%V!|q7w!|q~!|qm!#>^Ki!#>^%Mp+03Lp+03O!#>^%N!#>^,N!#>^'N!#>^'N!#>^~+03L!#>^~!#>^$N!#>^JhQ2wfg!#>^~!#>^5!#4bBV!#4b9JfFf!'u//3]!#4b3]!#4bJ\!#4b'm!#4b;!%RB:!sc%OO2S;n!#4?$C!#4b3n!#4b2B!sF1m!#4b~!#4b=sp,1cfx!#4b:!%RK/3!%RKF3!%RK/S;o!#4bDYfxp+03X!#4bGo!#4b$X!#4b6y!#4b~!#4be!|`~!|`PW!|`:KfGfC!|`0!%ND3!s8%f?!|`E!%NT';p!|`<!%NT:3!%NT';q!|=%!%NT3;q!|`3!%NT0;p!|`~!|`?!/_M$y!|`;!%OJ/3!%OJF3!%OJ0;r!|`EZfy!|g%!|`Gr!|`%Y!|`7zQ!$0%'@!$0%+!s8+2MO3!||~!||_!#>XKm!#>X%Qp+03Pp!#ry$^p!$8c$!#>X'R!#>X'R!#>X'R!#>X~+03P!#>X~!#>X$R!#>XJlQ2wfk!#>X~!#>X+!#4mBY!#4m9MfIfE!#4m/`!#4m3!s8$fA!#4mD_!#4m's!#4m;_!#4m:_!#4m't!#4J$F!#4m3t!#4m2E!sF1s!#4m~!#4m=!/RH${!#4m:^!#4m/a!#4mF_!#4m0u!#4mD\f{p+03[!#4mGu!#4m$[!#4m6|!#4m+B!#4m3B!#4m~!#4m\!|k~!|kGZ!|k:NfJfF!|k0a!|k4!s8$fBf>!|kC`!|k+v!|k<`!|k;`!|k+w!|H%G!|k4w!|k3F!sF1v!|k~!|k?w!|k$|!|k;!-VC/3!-VCF3!-VC/S;x!|kE]f|!|r%!|kGx!|k%\!|k7}!|k,C!|k4C!|k~!|k\!#>RKq!#>R%Up+03Tp!#qh$^p!#~y$!#>R'V!#>R'V!#>R'V!#>R~+03T!#>R~!#>R$V!#>RJpQ2wfo!#>R~!#4\C\!#4\9PfLfH!#4\/c!#4\3!s8$fDf@!#4\Bb!#4\'y!#4\;b!#4\:b!#4\'z!#49$I!#4\3z!#4\2H!sF1y!#4\~!#4\=yp,1cf~!#4\:!%aG/3!%aGF3!%aG0;{!#4\D_f~p+03^!#4\G{!#4\$^!#4\5p+0!yN+1=fE!#4_3E!#4_~!#4_T!|]~!|]>]!|]:QfMfI!|]0d!|]4!s8$fEfAf=!|]Ac!|]+|!|]<c!|];c!|]+}!|:%J!|]4}!|]3I!sF1|!|]~!|]?z!{:&1@!|`;b!|`0e!|`Gc!|`1~!|`E`!tQ$!|j%!|cG~!|c%_!|c:A!|c,F!|c4F!|c~!|cT!#><Ku!#><%Yp+03Xp!#d5$^p!#tK$!#><'Z!#><'Z!#><'Z!#><~!$=#$!#><~!u9%!#><ItQ2wfs!#><v!#4TB_!#4T9SfOfK!#4T/f!#4T3!s8$!$,$$!#4T@e!#4T&<0!#4T;e!#4T:e!#4T&<!,3I$3L!#4T2<1!#4T2K!sF10!#4T~!#4T=|!#4T&B!#4T:!%q7/3!%q7F3!%q70<2!#4TDbp!/Y'%3a!#4TF<2!#4T$a!#4T9C!#4T+H!#4T3H!#4T~!#4TL!|R~!|R5`!|R:TfPfL!|R0g!|R4!s8$!$+a$f<!|R?f!|R+3!|R<f!|R;f!|R+4!|/%M!|R44!|R3L!sF13!|R~!|R?}!|R'C!|R;!%wd/3!%wdF3!%wd0<5!|RE!tQ%!|\$!|RH5!|R%b!|R:D!|R,I!|R4I!|R~!|RL!#=xKy!#=x%]p+03\p!#Yq$^p!#u5$!#=x'^!#=x'^!#=x'^!#=x~!$25$!#=x~!u9%!#=xIxQ2wfw!#=xm!#4CBb!#4C9VfRfN!#4C/i!#4C3!s8$!$+B$f>!#4C>h!#4C'6!#4C;h!#4C:h!#4C'7!#3x$O!#4C37!#4C2N!sF16!#4C~!#4C<!#Il$!#4F%E!#4F:g!#4F/j!#4FFh!#4F08!#4FDep!/fF%3d!#4FG8!#4F$d!#4F9F!#4F+K!#4F3K!#4F~!#4FD!|D~!|D+c!|D:WfSfO!|D0j!|D4!s8$!$'~$f?f;!|D=i!|D+9!|D<i!|D;i!|D+:!{y%P!|D4:!|D3O!sF19!|D~!|DBA!|D'F!|D;!&/W/3!&/WF3!&/W0<;!|DEfp!/oi%3e!|DH;!|D%e!|D:G!|D,L!|D4L!|D~!|DD!#=\K}!#=\%ap!#W}%3c!#=\%b!#=\,b!#=\'b!#=\'b!#=\~+03`!#=\~!#=\$b!#=\J|Q2wf{!#=\d!#45Be!#459YfUfQ!#45/l!#453!s8$!$'F$fAf=!#45<k!#45'<!#45;k!#45:k!#45'=!#3j$R!#453=!#452Q!sF1<!#45~!#45@C!#45&H!#45:j!#45/m!#45Fk!#450>!#45Dhp!/|n%3g!#45G>!#45$g!#459I!#45+N!#453N!#45~!#45<!|3~f!|3:ZfVfR!|30m!|34!s8$!$&f$!#Fb%!|3:l!|3+?!|3<l!|3;l!|3+@!{h%S!|34@!|33!sF2?!|3~!|3BD!|3'I!|3;k!|30n!|3Gl!|31A!|3Eip!/|H%3h!|3HA!|3%h!|3:J!|3,O!|34O!|3~!|3<!#=:Jp+01B!#==%ep+03d!~k$!#==%f!#==,f!#=='f!#=='f!#==~!#zR$!#==~!u9%!#==Hp!#pY$wp+01@!#=C[!#4,Bh!#4,9\fX!0uT'!#4,$o!#4,3!0x_$PfL!#a0'!#4,9n!#4,'B!#4,;n!#4,:n!#4,'C!#3b$U!#4,3C!#4,2!0w^0<B!#4,~!#4,@F!#4,&K!#4,:!&Gy/4!&GyF3!&Gy0<D!#4,Dk!tQ$p+03j!#4,GD!#4,$j!#4,9L!#4,+Q!#4,3Q!#4,~!#4,4!{zui!{z:]fY!14['!{z$40!{z3!s8%!$%T$!#F8'!{z8o!{z+E!{z<o!{z;o!{z+F!{W%V!{z4F!{z3U!sF1E!{z~!{zBG!{z'L!{z;n!{z01!{zG!1$,/S<G!{zElp!0:F%3k!{zHG!{z%k!{z:M!{z,R!{z4R!{z~!{z4!#<yNF!#<y%ip!#I@%3k!#<y%j!#<y,j!#<y'j!#<y'j!#<y~!#oi$!#<y~!u9%!#<yLE!#<y%D!#<yR!#3tBk!#3t9_f[fW!#3t/2!#3t3!s8$!$$t$!#`?'!#3t641!#3t'H!#3t:41!#3t9!sc%OO2S<I!#3Q$X!#3t3I!#3t2W!sF1H!#3t~!#3t@I!#3t&N!#3t94!&Wa/4!&WaF4!&Wa0<J!#3tDnp!0?D%3m!#3tGJ!#3t$m!#3t9O!#3t+T!#3t3T!#3t~!#3t+!{ill!{i:`f\fX!{i03!{i4!s8$!$$3$!#E]+!{+72!{i+K!{i<2!{i;2!{i+L!{F%Y!{i4L!{i3X!sF1K!{i~!{iBJ!{i'O!{i;1!{i04!{iG2!{i1M!{iEo!tQ$!{s$!{iHM!{i%n!{i:P!{i,U!{i4U!{i~!{i+!#<WNJ!#<W%mp!#?a%3o!#<W%n!#<W,n!#<W'n!#<W'n!#<W~+03l!#<W~!#<W$n!#<WMI!#<W%H!#<WI!#3cBn!#3c9bf^fZ!#3c/!&_c3!s8%!$#S$!#_K+!~~7!&_s'<N!#3c;!&_s:4!&_s'<O!#3@$!&_s3<!-HD23!&_s0<N!#3c~!#3c@L!#3c&Q!#3c:!&fd/4!&fdF4!&fd0<P!#3cC41p!0MU%40!#3cGPO3!sS&!#3c7R!#3c+W!#3c3W!#3c~!#<FD!{XCo!{X:cf_f[!{X06!{X4!s8$!#~g$!#E&+!zs75!{X+Q!{X<!&i2:!sc%!{X$R!{5%\!{X4R!{X3[!sF1!&FL/f7!{X~!{X4M!{X'R!{X;!&iA/4!&iAF4!&iA/S<S!{XE2p!0V4%41!{XHS!{X%1!{X:S!{X,X!{X4X!{X~x!#<5NN!#<5$!~M$40p!#3d$^!v,$!#<5+42!#<5&!s0%a!s0&!#<5~40!#<5~!t1%2!#<5MM!#<5%L!#<5@!#3RBq!#3R9efaf]!#3R/!&b|3!s8%!#~+$!#^N+!~m7!&c4'<T!#3R;!&c4:4!&c4'<!&@Q%!&c43<!&@Q3!&c40<!&@Q09!#3R~!#3R2O!#3R&T!#3R:!&j+/4!&j+F4!&j+0<V!#3RD4p!0bV%43!#3RGV!#3R$3!#3R9U!#3R+Z!#3R3Z!#3Rx!{GZr!{G:ffb!1iL&!{G&9!{G4!s8$!#}@$!#DO+!zb78!{G+W!{G<!&l::!sc%!{G$X!z|%_!{G4X!{G3^!sF1!-bQ/f:f6!{G~!{G2P!{G'U!{G;!&lI/4!&lIF4!&lI/S<Y!{GE5p!0cm%44!{GHY!{G%4!{G:V!{G,[!{G4[!{Gw!#;kNR!#;k%5!~9'4!'#+%4!'#+,4!'#+'4!'#+'46!#;k~!#VX$!#;k~!u9%!#;kLQ!#;k%P!#;k7!#3ABt!#3A9hfdf`!#3A/!&g+3!s8%!#|T$!#]Q+!~\7!&g<'<Z!#3A;!&g<:4!&g<'<[!~v%!&g<3<[!#3A2!&g<0<Z!#3A/<f8!#3A~!#3A0R!#3A&W!#3A:!&mj/4!&mjF4!&mj0<\!#3AD7!tQ$!yq$!#3AG\!#3A$6!#3A9X!#3A+]!#3A3]!#3Ap!{6Qu!{6:ifefa!{60<!{64!s8$!#{h$!#Ct+!zQ7;!{6+!+0L;4!&p1:!sc%!{6$!+0L$3b!{64!+0L23a!sF1!+0L/f=f9f5!{6~!{60S!{6'X!{6;!&p@/4!&p@F4!&p@/S<_!{6E8p!0x;%47!{6H_!{6%7!{6:Y!{6,^!{64^!{6o!#;INV!#;I%9!uh'4!'&K%4!'&K,4!'&K'4!'&K'4!'&K~!t[$!#;I~!#;I$:!#;IMU!#;I%T!#;I-!#30Bw!#309kfgfc!#30/>!#303!s8$!#z|$!#\T+!~K7=!#30'!-np;4!&r>:!sc%OO2S<!-np$3d!#303!-np23c!sF1!-np/!#|I$!#30~!#30-U!#30&Z!#30:<!#30/!&qRF4!&qR/S<b!#30D:p!-}k%49!#30Gb!#30$9!#309[!#30+`!#303`!#30h!z}Hx!z}:lfhfd!z}0?!z}4!s8$!#z8$!#CA+!z@7>!z}+!+7j;!|+0!sc5!z}$!+7j$3e!z}4!+7j23d!sF1!+7j/!$B<%4!z}~!z}-V!z}'[!z};!04g/4!04gF4!04g/S<e!z}E;p!/,o%4:!z}He!z}%:!z}:\!z},a!z}4a!z}g!#;#NZ!#;#%=p+04<!zX$!#;#%!',u,4!',u'4!',u'4!',u~!t[$!#;#~!#;#$>!#;#MY!#;#%X!#;#$!~w@z!~w:nfjff!~w0A!~w4!s8$!#yL$!#[W+!~:7@!~w+f!~w<@!~w;@!~w+g!~T%g!~w4g!~w3f!sF1f!~w0!$[>$6!~w~!~w-X!~w']!~w;?!~w0!1pxF4!1px0<h!~wE=p!16N%4<!~wHh!~w%<!~w:^!~w,c!~w4c!~wa!zl?{!zl:ofkfg!zl0B!zl4!s8$!#x`$!#Bf+!z/7A!zl+i!zl<A!zl;A!zl+j!zI%h!zl4j!zl3g!sF1i!zl0!$@1%OOf3!zl~!zl&Y!zl'^!zl;!0'b/4!0'bF4!1t;0<k!zlE>p!1>A%4=!zlHk!zl%=!zl:_!zl,d!zl4d!zl_!#:]N^!#:]%A!ve$!v\$!#:]%!'&b,4!'&b'4!'&b'4!'&b~!t[$!#:]~!#:]$B!#:]M]!#:]%\!#:]$!~f7}!~f:qfmfi!~f0D!~f4!s8$!#wt$!#ZZ+!~%7C!~f+l!~f<C!~f;C!~f+m!~C%j!~f4m!~f3i!sF1l!~f0!$Xi%OOf5!~f~!~f&[!~f'`!~f;!0iJ/4!0iJF4!0iJ/S<n!~fE@p!1Iw%4?!~fHn!~f%?!~f:a!~f,f!~f4f!~fY!z[6~!z[:rfnfj!z[0E!z[4!s8$!#w0$!#B3+!yv7D!z[+o!z[<D!z[;D!z[+p!z8%k!z[4p!z[3j!sF1o!z[0!$=~%OOf6Q;Vf2!z[;2!z[g\!z['a!z[;!2&S/4!2&SF4!2&S0<q!z[EA!tQ$!ze$!z[Hq!z[%@!z[:b!z[,g!z[4g!z[W!#:;Nb!#:;%E!v&$p+04!&}S%4!&}S,4!&}S'4!&}S'4!&}S~!zj%!#:;~r!y7&!#:;Ka!#:;%`!#:;$!~U,p!$t'$!~X8tfp!2dS&!~X&G!~X4!s8$!#vG$!#Y`+!}s7F!~X+r!~X<F!~X;F!~X+s!~5%m!~X4s!~X3l!sF1r!~X0!$V?%OOf8Q;Vf4!~X;4!~Xg^!~X'c!~X;!0b'/4!0b'F4!0b'/S<t!~XECp!1X>%4B!~XHt!~X%B!~X:d!~X,i!~X4i!~XQ!zM0B!zM:ufqfm!zM0H!zM4!s8$!#u^$!#A^+!yh7G!zM+u!zM<G!zM;G!zM+v!z&%n!zM4v!zM3m!sF1u!zM0!$;y%OOf9Q;Vf5Q2Wf1!zM65!zMg_!zM'df1!yr<!zM-!0[lF4!0[l/S<w!zME!xZ$d!zW$f1!zMFw!zM%Cf1!zM8e!zM,j!zM4j!zMB1!zM/!#9wNf!#9w%I!z;$p+04!&xJ%4!&xJ,4!&xJ'4!&xJ'4!&xJ~!t[$!#9w~!#9w$J!#9wMe!#9w%d!#9w$!~J'D!~J:wfsfo!~J0J!~J4!s8$!#tx$!#Xl+!}e7I!~J+x!~J<I!~J;I!~J+y!~#$40!~J4y!~J3o!sF1x!~J0!$Ss%OOf;Q;Vf7Q2Wf3!~J05BQ2!v7;xftf!'j&/4K!v74!s8$!#p2$!#=++!uR7!0/{'<z!v7<J!v7;!0/u'<{!v7%!0/r3<{!v724!0/o0<!&4+/!$5r&OOf<Q;Vf8Q2Wf4!v7,S<|Q2D!'h$&p+01c!'h',4G!+1X'!/W^,1d!'h-/;Lp+01h!1o0%Bf;!#6Mf!#5#&1jf7!#5r8!25^/4!25^F4!25^0<}!#6MDJp!0-M%4If7!#6ME}!#6M$If7!#6M7k!#6M+p!#6M3p!#6MA7!#6M+S<~!#6PPl!#6P%Op+04Np+04Q!#6P%P!#6P,P!#6P'P!#6P'P!#6P~+04N!#6P~!#6P$P!#6PMk!#6P%jO:S=!,e4%i333HAepB1133i344Haft!s4$!'ea$X!|M/b!|M/FQ:HQ<|!|N3c!'qV4!#4G9yfufq!#4G/!05,3!s8%fm!#B~0!#3b6!04m'=1!#4G;K!#4G:!04j'=!#3|%!04j3=2!#4G2!04j0=!&&@/!$;'&OOf=Q;Vf9Q2Wf5!#7X,!wU$g!#3\':!#3\fd!#3\&if!+gr84!2Ea/4!2EaF4!2Ea0=3!#3\DIp!0;j%4Hf6!#3\D=3!#3\$Hf6!#3\7j!#3\+o!#3\3o!#3\A6!#C'0!#7h'<~Q=0f0Q2Bf=!wAgh!wA'mf:!vf9!2BO/4!2BOF4!2BO0=4!wAEMp!/{n%4Lf:!wAF4!wA%Lf:!wA8!'sp,s!wA4s!wAB:!wA,!v~ei!v~'nf;!vK<!v~-!'woF4!'wo0=!&$qD4Np!0+Z%4Mf;!v~F!&$q$4Mf;!v~8o!v~,t!v~4t!v~B;!v~'!#;pM2!/k1%4S!zC$p+04U!#;p%T!#;p,T!#;p'T!#;p'T!#;p~!{x%!#;p~!u9%!#;pLo!#;p%nO:f0!z{bk!yU&20f=!zH9!'p1/4!'p1F4!'p1/!zxEQp!/aR%4Pf>!zxE!tA;!tt-!'gjF4!2G703!tN&!{s72!+|j'=fw!{s4w!{sB>!{s,!uq4Rp!02j%4Qf?!uqZ!2GX/4!2GXF4U!uq5Qf?!uq83!uq,x!uq4x!uqB?!uq%!~dO!,id%4W!x6$p+04Y!~d&X!~d-X!~d+X!~d+X!~d~!yk&!~d~!~d$X!~dM23!0]H%2O!3;92+04Tp!/k:%4SfA!ynZ!,|{/4!,|{F4X!yn5TfB!yn86!yn,{!yn4{!ynBB!yn'!uGP!'Mo/4!'MoF4Y!uG5UfC!uG87!uG,|!uG4|!uGB!$$O$!|5N!,_C%4[!wb$p+04]!|5&\!|5-\!|5+\!|5+\!|5~!y?&!|5~!|5$\!|5N7!|5&!,_I$!yDN!-[_/4!-[_F4[!yD5WfE!yD8!/rM+p+01!'2/3!s;%!yJA!#sd$2!37d'p+025Q:H!#R/8p!2nZ&Hp!2|>$!#R8,!'9Q3!s8%!tS$f{!#cC$!$Xq/!#QV/!'9T'=!&>D;4!'9T:4!'9T'=!#Q-$4!'9T3=!&>D24!'9T0=!&>D0!#dh%OOfOQ;VfKQ2Wf!0_j,O1S=!3<~&]Q1UQ=8O2!/K:$Q=!+KH%3dO4!}DQ!,XS%4!}'$!}<$a!}D&`!}D-`!}D+`!}D+`!}D~!x7%!}D~!}D%`!}DN;!}D&:O:fB!zw/7!zw@Np!2vb&!'%n/4!'3[3!s8%p+01Bf}!#Zb$!#Z>$!z:7!'3^'=!&<w;4!'3^:4!'3^'=!&<w$4!'3^3=!&<w24!'3^0=!&<w0!#\/%OOfQQ;VfMQ2WfI!zw/!zt/!vK?Op!%oY%1G!vK0!',;3!s8%p+01Cf~fzfv!$52$!$P?'!uf0!',>'=;!vK<!',>:4!',>'=<!v$%!',>3=<!vK3!',>0=!0sk/!$6W&OOfRQ;VfNQ2WfJ!~D1=!~6,=!~61!vcGP!#6-+!vc0b!vc4b!vc'D!#6-3!v%7a!vf+>!vf<a!vf;a!vf+?!vC%H!vf4?!vf3G!sF1!0wv/!#sp&OOfSQ;VfOQ2WfK!vf1@!vf,@!vf,!#5tN!,[~%4c!vM$p+04e!#5t%d!#5t,d!#5t'd!#5t'd!#5t~!x&$!#5t~!t1$d!#5tM?!#5t%!,\+$!zcER!#5r+!zc0!&yH3!s8%p!37_&!#5r/!y~7!&yN'=!,<q;4!&yN:4!&yN'=!,<q$4!&yN3=!,<q24!&yN0=!,<q/!#j{&OOfUQ;VfQQ2WfM!#5p/!z`'!vK?S!#5r+!vK0e!vK4e!vK'G!#5r3!uf7d!vK+!-NZ;!wX0!sc5!vK$!-NZ$4K!vK4!-NZ24J!sF1!&+3/!$EK&OOfVQ;VfRQ2WfN!vK/!}z-!2`E%dQ!/eM&fP!sD$f!/eJ+0Q1[p+02c!2ba&f!/em$!3GA$3eQ1=Q;VQ1=!0R|-?!#ptJp!2w-&!{0%!w^0h!w^4h!w^'J!{07!v|7g!wa+!&#R;4g!wa;g!wa+!&#R$4N!wa4!&#R24M!sF1!&#R0!#s,%OOfYf0fUQ2WfQ!#q,12C!0W$%TfJQ7Eg04\aQ7D!/&t%6C!,KU64dO2O2S=GQ4CO2S=!2=w%6DQ1NQ3qQ=GO1S=I!-n&$=JO2S=K!1kh>6FQ=HQ=!2=wK=GQ=!2=n&=IO2!-k}+B!/'j$fO4S=LQ=!2=}:4e!u7%MQ2!1b2A4fQ!#NS-iO!#NSEg!#jh0NO2S=!xD$!2Tc%3qQ=MO1S=QQ!/0X'=OO1S=RO2S=SO2S=T!vN9=MQ=Q!up'QO2Q=PQ=S!/0`S=OQ=R!sm'R!/0`$p+03DO4S=UQ=T!vV;f!vV%V!/0c-=VO1S=W!/0c$=X!u/:VQ=W!t@'WO2S=Y!/0f03mO4S=ZQ=X!/0fT4l!te%[O1S=!09O,=!09O$=]!/1C7GO2S=^O2S=_O1S=!08`,=!08`$=a!/1@@4o!y2/52!y2F50!y21bO2S=cO1S=d!tM-!4'?$=e!/1@Y!2^9';O1S=fO2Q!2]{'!s4$!2^<%\Q4E!s7$S=gO!2]v&=!2\+%!2]6%!2]^$=f!2]^+pB0123!2]U/!se,pB1!sC$!/2j,5;O!/2j%=i!sV%!sB1!/2j:5=O!/2j7=jf2Q4oO1S=kQ=hf7!s3&l!1s}E!/C@X!/'u$!2;_:!1<$-E!s808u!1<-5!s$-S=mO2S=n!/+v&=o!tWA=nQ5eg02nQ!te$!t_$4EO2S=pQ1<!1^G,!1ui;2!0U2%Q!tH%qQ1yQ=m!x-$O2!1uh&i35!1ZH&3pB213!sd%!-k1$!-kCE35i36!sh'!tN$36i375cstr7!s5$!2XR$!-kjei385Hlv'!u0$38!uV,7D!{M%7D!uS&eQ!#8]$!#53$!#3mF=\Q=]Q=`Q=aQ=dQ!}C=4fQ=m!wO$Q=qQ4!#3M&1u!s='S=rO2S=s!{,/!/<;M5:O!1mt85:!|L><!|L8g0308S=t!u$+6PQ1t!y_%!0%]$=uO!20x&=mQ1NQ6:Q4Eg0316S=v!uI,wO2Q=rO!20z$!t$%1SS=x!sH%Q3yQ4ng032:O2S=yQ4[e!#VK$=s!z3$r!2f[&6mg033<S=z!t&,{eQ={Q=t!uE->!uz'6PQ6JO1S=|!tt%!sJ-?O1!u#&1lQ=v!s@3!v'$!vC1!s>'S=}!u@,Q=x!sI4Q=y!#64%1lO2eS=!3|N%!|\&}O2S>0!uO$}!t7'6mQ=z!so-@!t:'>1eQ>1!uU$3!3$b'!uE,!s:%!u=/!sL+O2Q3j!tw2!sC&Q!t`'4lQ1yQ3j!tU2!sj+S>2eQ>2!tM$1!2mm$!xs,1s!xs$!xp'!sH%!tY%s!tY$!sX&O2Q1v!tW2!sA$!vF-sO2!xa&4h!s:$v!sa'!ta&!sr&S>3eQ>3Q=t!1wH&!v'+!s7$!v$,!sF'O2Q6L!tL0!s@%!uz+6cQ1yQ6L!uz0!1xN'>4eQ>4!1V6$4`fD!/h&$i391apB0139Q4`Q4dpB1139fEQ4oO1!/0R'!1w93!s%+JQ4qg04^>S>5!/`r28gO3Q5YO3Q!sB+!2W--8fO1S>6O1S>7O2!sA&>6O2O3Q5RQ8hQ5\O!$CR$>8!t8%Q!s/o!0N%_!0/':8nO4f7Q5^O4!0/Q,9G!0/?0!/2D>j!00SP!t^3!s6&2!/b`%O!1z^\!/,x99O6S>9!/2iDeQ=p!#=2+!/2HB!/0/9!25AU=p!25A2!/EuG=nQ!2C7'!2Cp$=p!/Ir,5Q5f!/e'$O3Q5!1v~,8!uQZ=o!/JS`dQ59!w$,!/2J+|O8!tbE!/JW~!/JW+!/J8K2!wx18!/4]u!/4I&B!1zs%!#5'>2Yf7!0rb%!#=D$=u!1z''!#>c4!/a#&!#7?+!#AE+!2X=2!/aK/<!/aK0:?!t&%f7Q!3<x$1!/4BF!/4HT!1{Z2!/J-,5O!1HX&=sQ=!1I5%!s;%r!sH,!#=t,!2Y['Q=rfAfBfIp!,U,&7p+04]!/4=;>i3:2zhpB213:!vs'r!up$ei3;3H1!#HT$;i3<3H12!s3$<i3=3H11!s3$=i3>3H1!#G'$>i3?2H!t/$3?i3@2H8!s2$@i3A2H!#HN$Ai3B2H6!s2$Bi3C2H!ya$3Ci3D2H!#I%$Di3E2H!tI%Ei3F2H!tH%Fi3G2H!tG%!#HT$J!s+$K!s+$!#J=G!s+$!#Izk!st$8!#>o&uQ7D!#FX$!v_$!3O[$!#a]+>!#a]NUp!3`t&M!#a]/!'M&3!s8%p!3p^&Ep+01Af|!$a`$!$wf'!#`x/!'M3'>:!#a];!'M3:4!'M3'>;!#a:&!#a]1>;!#a]2!'M30>!#xw/!$c,&OOfXQ7EfTQ2WfP!#a^2BO5g04^jp,!$CB?!$7|&!0x6'!$CS<,!0zGFp,5Hlaws!|O%Q=NQ=Np+04ep!1Nx%4dp!0~R%4cfQQ2\p+04D!+a+$1Q!2'X$0!#R=$!1R{'Sf7f3f1p!0~4%!1Q+$k!#ap$W!4e}~!4e}0!u@$!1Q5$DfQODg04`I!uS+E!uS$fRQ2\Q!4zw'p!#hd$!4zzrp!#v'/!$+V$p+04_OCS><f@!vr$Q!0,F$!2v;%!s%~!s%~!s%~!s%~!s%~!s%M>7!#]f@!s$~!s$~!s$~!s$DS>=Q>!0cS$Q3l!3;T$>!3L~9>=!sI$yQ!3;}&>?!s:&>?O<!2O;,>Q=V!#qN$>@!t%%5PQ1NQ=W!#qF$>AO2S>B!2OQ>6_Q>@Q>!2`'K!#lK$=Y!#q>3hO4Q>!2_~:4g!#R1$C!#q;D!'H2/4!'H2/S>D!#q>:!'H50>EO2S>FO2S>G!#nz'>CO1S>H!#q>+>FO1S>IO2S>JO2S>!#tf9>CQ>!10{$1Q>HO2S>LQ>GQ>!33jT>FQ>!#tz&>I!#qA+FO4Q>!#tn;h!vY%M!#q>->MO1S>N!#q>$>O!u/:MQ>N!t='NO2S>P!#q>1oO4Q>O!#q;Un!tb%!32O/>!32O'!#q53!w&$RO2S>S!sX0S!sX/!x~95!&d2/5!&d2F5!&d20>TO2S>U!tG0U!tG'!#q%T=iQ=j!2cAH!02EG=!#R+&!#l8:>>!2b_S!#HL$!#HFqO4!3Xg$RiQ><O1Q>=O2ep+02YO:!5;$%RQ1[Q><O4g04b6!0jH$4efS!#@_,iO1Q1!$Ot&jO1!$6^%!&zi'4!&zi'!s0%bp+04_!#GW3h!xn$2O5S>Vp+04Dg04cVS>W!$MX6>EO3S>X!t[923!tl3N!s73QO2S>Yf=g04e6S>ZQ1tQ!4~X4!te&!sf1hO1Q>D!zi%!sU5iO1Q>YO4S>[O!1uy'~Q>[Q>[O3S>\Q6KO2g04ePS>]Q!s6$!~/$~Q>[O2!#`E$m!sY'XO3!0/H;A!}g%^Q2>Q>C!#9&%_!#3V+^O1S>`Q1NQ>H!#92%aO2S>b!#3a9^Q>`!#3a&`O2Q>_Q>a!#5gJ!#6P$>L!#9:3iO4S>cQ>b!u=&>!$';E!-`4/4!-`4/S>d!#8~:!-`70>eO2S>fO2S>g!v2%>N!#8v,fO1S>hO2S>iO2S>j!#6m>>PQ>gQ>i!#8kTfQ>!03Q&>h!#8k+GO4S>kQ>j!#8n:i!xI%l!#8n/lO1S>m!#8n%n!u#:lQ>m!t@'mO2S>o!#8n040O4S>pQ>n!#8qUo!te%qO1S>!03A,>!03A$>s!#8w7J!s[%tO1S>u!s[-t!s[%v!#8zA!-R2/5!-R2F5!-R2/S>!{`$xO1S>y!tM-!0Fv$>z!05Ed!#wS'S>{Q!#x32<!#x3=!#ul&!$%Y1>|!3+&<!3'xK2!00O0!3&|Dof0!2FD$!3&Y&!tu+?!#Fj$}!sY$!#:O%S>~!s/$!#:R~!#:R9Q!#3T$!|N%!{0G>rQ>sQ>uQ>vQ>yQ!xa[>{Q!w`h!3/q023O2O3S?0Q59Q?0!wvN!3/W$23O2S?1Q?1!x&'Q!wp1!s+$!wm~!wm<!tp$!#=/3O2Q>YO2eO<O7!#?H%!#=T2>VO4g04e!1VE%4ffT!#=T2{Q1|!#8l&Q!5N'$S?2p+04;!0eg%>!1F~%g!#a&$fU!si-jO1!$EG+Q!#?F9eO3S?3!tN9>d!#?FB>dO2S?4f>Q>]!#?A<iO1Q?4O4S?5Q?5!#>m-!sS6j!t63j!#@V%O4!sc%6K!1Vg%~Q?5O2!#?-'?5Q?3!#?-=BO2O2S?6Q2>Q>M!#?-$?7!#9n'?6O1S?8Q1NQ>N!#?-$?9O2S?:!#9y8?6Q?8!#9y%?8O2Q?7Q?9!#?-K!#<`&!#?-2jO4S?;Q?:!#?-&l!#?-D!'e'/4!'e'F4!'e'/O2S?<O2S?!#U;%>m!#?$+?<O1S?>O2S??O2S?@!#=#>>oQ?=Q??!#?$S?<Q?>!vk'>!#?$+HO4S?AQ?@!#?$:j!xC%B!#?$-?BO1S?C!#?$$?D!x,:BQ?C!t@'CO!0Lm141O4S?EQ?D!#>}T50!tb%FO1S?G!#<y+?FO1O2S?H!#>}7KO2S?IO2S?JO1S?K!s^-!2V&$?L!#?$A!'%K/5!'%KF5!'%K0?MO2S?NO1S?O!tM-N!tM%P!#?$e!$@{&S?Q!#?$3=!#?$&>!#v+/S?RQ!#<s~!#<sA!}A%!zA%!x~G?GQ?HQ?KQ?LQ?OQ!vT[?QQ?R!0u4K!#<vH!1Hg&90!x\%SQ59Q?S!#<yG!#}N$!tY'!#=&%!0{K$!yz+2S?TQ?T!#=6&!#{#$f0!zQ,BO2S?U!#BP1!2b-$!#Uv~!#UvF!~w$2=Q1?Q?2O2O1g04hap+04lO1O6O7Q!5dT$!#;h2?2!$y{7I!$y{/O!$y{6!'j1BUO1!$g1N!'=c%4m!u&$p!$Nt$^p+04!'=c,4!'=c'4!'=c'4!'=c~!v_%!$g1~!t1$!'=cM2!'=c%2HO:f>!w~3K!w~0Q!w~7!'b&BXO1f7!5^A~!5^AA!v-$!#8X/1!#>NF!']C/p!1t:&LfYODQ2!5^K,p+02MfZQ=!&UC17!%<22!u1&+02M!5IX$Z!5IX4ZO!%&E2Hf!/s~%!$dA$Z!$dA,2!5$96>R!2>Q%1Q=b!s`&!4r/A2HO2S?V!sS,!4jZ@!sU%W!sU&!#?h&?VO!4ck&=cO!%5H%1tQ2jQ?W!4\z;!sr%X!4X%;2HO!4Sk<?VQ1SQ=b!/^[-!s$/!v3&!#Gx451!#KX$4!vL$!5ZK-p+02Of\Q>T!x;LP!x;%]!x;5]!x;4Kf]!x;/]!x;C!wj-LO2S?Y!xJ+>w!xJ??I!x;LKO2S?!yy'<Q?J!x3&>x!x32Z!x3=!4r]>2!4r]>?IQ1SQ>w!x0<!w<<Q!w<%^!w<5^!w<4Lf^!w</^!w<NMO2S?[!w<+?M!w<@Y!w<L!x<$\!|Q3Y!|Q+?N!wD2\!wD25s!w8=L!w8?YQ1SQ?M!w89!|@=5!|@'?[!|@%!w\8S!w\%`!w\5a!w\4Ofa!w\/a!w\C8K!wM+!#I07!'7&/5!'7&F5!'7&0?]!xK?!y'-OO2S?^!xZL!sU$_!xZ3^O!4rr0?]!{Y+!xb'_!}$=!4uK>2!4uK>?^!xn$]!xn:!wv+b!wv4Pfb!wv/b!wvDT!wvA!'3Y/5!'3YF5!'3Y0?`!wv?8K!wgA9!sd'<Q!2+B1?`!wP39`!wP29?!wD=P!wD>8K!wD$`!wD7!}2=9!}2'8TO3!%'4&fd!wh4Sfe!wh/e!whC:R!whA!&{p/5!&{pF5!&{p0?a!|`JSO2S?b!|`L!sU$c!|`3b!|`3a!x63?c!|`=!4x{>2!4x{>?b!xB$a!xB8!wg1Tff!wg/f!wgDW!wgA!-g~/5!-g~F5!-g~/S?d!wg?:R!wXA!0Op&2<Q:S!wA1d!wA3:J!wA2:M!w52:O!w%<:R!w%$d!w%5!|C==!|C':W!|C%!wM,Vfh!wM/i!wMC9k!wMA!3pj/5!3pjF5!3pj/S?e!wM?8Z!wMB!#CD+8[!wM1e!wM4!#CL2:[!wM3\!#4l<Z!wM$e!wM6!vk+j!#B;MYO2S?f!vzA?Q1NQ?U!vpE!&hp0?g!vp?9k!vpB!#=D+9!#h;0?g!vp4!#=<2:`!vp3a!vp<9k!vp$g!vp3!{==A!#Bf'f!{=%`!w,9:q!vvA!&YD/5!&YDF5!&YD0?h!w$?:!w$C!wf'<Q:!w$2h!w$4g!w$3h!w$3i!#3A<!w$%h!w$4!z[C]O2S?i!vcA!&UL/5!&ULF5!&UL0?j!vc@q!vcBm!vc,r!vc1j!vc4m!vc3n!vc3o!vc=q!vc$j!vc1!zc=E!zc+i!zc%!z]5v!vxA!&Ml/5!&MlF5!40q0!vu?v!vuA!#?O,_O2S?k!w+,w!#t$C5!&HO/5!&HOF5!&HO0?l!x&3?k!x&3!#Oc2:t!x&=v!x&$l!x&2!{b@aO2S?m!wh,!67Z$LO1S?n!&K?95I!un0L!unGJ!un1o!#zV'!yi6K!#=e'}O3S?!3_&%f!tk$?n!50/:5!5X#/5!5X#F5!5X#0?q!0vd$!t2>!3t@/5!3t@F5!5UF0?r!3Ac$!t2%?n!w4%!3QZ,n10112o0002!3QY%!%6N&US?sQ6mQ?o!3QW%Q77Q?p!3Pd'J!sL$Kf0O!2a}$K!~|$n!w-9Q!6?o-1O3O1Q!6?j-!4d|$?t!y@/!/z'%!yc4;7!yT'f1!v_,JQ1Lf3f2O3S?!05z85!&1V/5!&1VF5P!~W2!t;/4f!w#$v!s`<!t;-!&-kF5!&-k/O3g04j@S?wQ?n!s%&!x&$Q?nf0f5f0i3H1p!x,213H12o!x,'x!tx&5f4O3S?y!tE<!tx-T!txG!2mt,S?zO3!3YU&?nf4Q?zO3Q!u,%!y#&!u,$1Lf0f7f1!u$@{!u$&6f5O3S?|!tM<!u$-!&&j1S?}!s\9!&&m/!52$$t!t:$Q?}!3=q%Lf7!s\6!t:-!&&01O3!&Ql$1Lf8!s_3!&#v/5!&#v1!&O5$!tr5!-^+/5!-^+3L!w'&!/xc85!-T30?~!#70?31O2S@0!#;r@!%{C/5!%{CF5!%{C,S@1!tX$@!#8b@32O2S@3!tX'S@4f;!#7V>Z!#7V&@3O3i3I4Hl2'pB113Ii3J3Hl2!s3$J!$$g&013H!vW&8!u&9!-ah/f0Q?~Q5BQ?nQ@1Q?n!u3&@!ug=!vB-!%|>F5!%|>,S@5!#?9$!v??3O2S@6!v?,7!#5P$!v?;[!v?+!sZ$113I!v0'012oQ!wV+@4Q@5!tK+@7!vD&!x{:!-5^,S@8!tO?]!tO'!u:-5O2O3S@9!#<L%0!#;@A!-DW,S@:!#;oC!%yj,S@;!#;:/sQ6mQ@8!#:c,@9!#:c&3F!y5$G!#:c&3GQ!#:c-!#://38!#:/9!sI-:O2!#:;5!#:/:!,b[/!sR'!#9F9!,YM/Q!#8d+xQ!#7~:d!sX,!#7F/1S!#7F/{Q!#6e:!,M:$S@<!sj%!#60-@<!#60<!,DE$!#5q>!%W2$!#5Z:!,7e&!#5C,!xD$=!w[8BO2S@>!w^CDO2S@?!|O,@!#3h@l!|O+?!|O&F!s+$G!#3Y8!w$$Q@=!#3;%!#BG%!#A=B!un3!$={$S@A!#AT2Q!s9$!|[0CO2S@B!ulCEO2S@C!zO1!ui;m!ui+C!ui3012o!uEU!$XG$S@D!uE5D!uE$!w|-@@!yy&!vx$D!s+$Ef:!4E'&!s8&Ff9!s8+!}n02!s00!sd&0f2!%Uw%13E!sf%!sZ%i3K2l!x2%Ki3L2x!s2%Lf3f2f1f0O4n2002!#@2$0002014112S!s7+!xL$!xj$0Q@!y^@\!#5^54!%4;+!vy&@!'bq$3yQ?nQ@;O2!u@0I!s+$J!v+-!wY%J!v+,!#HY0212J!s0,!s@'f:!v+'!%$=$3Ii3M2_H!s2$!%7>$!#Bd$S!u~91!u~A?r!u~?J!u~52b!u~4?q!u~-?r!u~'2Ki3N3_H4!ty$N!v,&1f0O2n2111!t[%121!#L&,Ki3O3_H!xl%O!sS'0!sS<P3_H2!sS$P!sSEQ3_H!zh%Q!sSER3_H!yw%R!sSC!wQ%!uP?!4Mv$!w+:4o!w+'=^!#6Z%!#nD-4nO2S@EQ5C!2UF-p+038Q@E!#35$6Q?Xp+028!5-3'?X!2WZ-fA!#ib-If[O3!$:y,!$7D+f0!#V>&=p+01!+G$,S@F!s>/2MO3S@G!$7G9!$<@If1!$<=$55p+054p!#xO$^p+05!+$~,5!+$~'5!+$~'56!$<=~!$sL$!$<=~!u9%2O6S@H!$<@/S@I!$<C<!+%+%2PO:i3S2HrpB113S!s9$Q11Q@F!x+0!+\v%f1O!0e',w!49r+!366$!wsA!we$6!wj+8!we&7O1f2!we&7!we+7!we+7O1O8p+02S!u%&R!&xv&!ti%!+Q|%f3!%Io$!75`$!s8$4O2S@J!%w71Q!%<XNhp!'#o%1!+'R/5!/r53!s8%f0p!5oj&Tp!&/`0p!&/<'!%<#55!/rZ'@!+b6;59O1O2S@L!sf<OO2S@M!%<D$!/r]3@M!%<g2!/r]0@!+b90!&10%OOfkQ7EfgQ2Wfc!%<g2U!&iN$:!xr$6!xrM;!vO$p+05=!xr&<!$Ba$_!s2&!xr&<!xr+<!xr'X!xr&!/gT'p!&o6%T2h!#6`$T!x[/P!x[Ogp!5f3&_!x[0!w?&N!x^0!s;&OQ@Jp!++I%!&&5-p!&%i,!ww7!+=c'@PO2S@Q!xb:8!t4%R!si<!xb$SO2S@T!xB%!xe3!/gj/S@Up+04!+=o0@!/qj/S@V!&'i&OOfjQ7EffQ2Wfb!xk3T!0{A%o!2U}&1yf5!xr'!4:i,5;O!4:i1!%q/$w!yC%6!s%$!3p}&26!4m~%!#SC$!sV&=O1n!43V'0000S@W!3q++!sd,@WQ!4bB$!s4+!#T2%!44x%Q!$|;%!$Ra'!sk,S@X!3sF,!sD'wO3S@Y!s<3!s{'S@ZO2Q>ZQ@YQ@Z!$]/%!#UM'S@[!#XF$\!3sT1!{=%!3sl4!s>%!t''!s@5!3sl+!s_3=!u@1]!sF8!uB$^!s>5!uD,_!~x&2hQ@^!2P9&w!w]$!sv&f0!w=16=!s>,!w1/pB0122S@`!w8-w!wx71w!tg&a!s7-!t`,bO2Q>]Q@aQ@bQ9UO3O!1`%%5>O!3s]+!49x$25Q@_Q@]O2S@c!ux3>!u`1d!sC5!v],e!sc3?!sF1f!sF8w!wy2?!t@1!%tw%Q@g!vw'!yd&@`Q@\!sZ&@!uK4@f!sU'V!sU+!$k}%!s:,!tj-h!vy-!sD'!th,!s9+!tf,i!$k_%!3+p-@j!w,+!t`4n2!4=p21!#F9'!sF=!4@M/!#IF$T!tx-_!~s+!y86!sC,!u?-!s;,!z5/S@keQ@k!sK'!#9P&Q6rO3S@l!vi&6rQ!{9-!1i}%6xQ!4D=,!y%%wO2S@!$ka,!sB,!#4<2n!}n4@n!}g/!{v%Q!3}T$5@!#5I4Q6xf0Q!t;Io!t;5o!t;4!v}$@^Q!{q/!t8%@m!t1Ep!t15p!t10!0h>$!{U-!vO&3!#3=7!uZ'wf0!vt$!t+'f0!tG3q!tG5q!vg5S@r!~u$ZQ@XQ@!%4;,!t8,!#3`%!vm,1w!t:3s!t:5s!t:/e!~$,f0O6i3U1!#W%$U!#3v'dQ@e!#75$@gQ!~w/!tU+!|U+!t\1!s=+!tc3t!tc5t!tc/!#Fw%!sh-!sW-!#3`1r!4M--5AO1!s3$!4+d&7!{[4BO!$gB/O!4Lo-!x`%6r!4'z,!4Lr%r!2,u$@u!4Lr&r!4,7$@v!t$,A!t$8!5,D&!tK,!tm-!sv%@!4N~%!te;!sA,!#bx&!sd4!xp,!tO8!}G%!4M\1Q!4MW$!yw$!4Lq-!s+$V!s+%!z27!z&+!z7/!s-%!xW3w!xW5w!z<7A!#7$+!z7&!xn4V!xn2!#8y&rQ>ZQ@iQ@hQ@j!|39V!u#7V!u#8x!u#5x!u#H!#9%X!#7G55@!yh,!#@a%2!|b4!#DZ5y!u05y!u01@vg04j]Q6rO!y]$^!sp&!3tY$!#:%0!#Ak/!s@5!s},S@z!4TS$WQ@lQ@z!#Kv$Q2!64/'!wC'`p!$vJ'1o!s5,Q1PQ9xO1S@{O!$0}&!%6h$a!sW1a!te/7O1S@|O!#NGH=p+05<p!$@U$!uk$>O1f9!uF&!+2V'5!+2V'5>!#NG&Z!#NG%YO:p+04C!uK8?!uK1?O1Q!uC9@!uC1@O1Q!u;%g04k?S@}Q4C!u,,@!ss$p!$>d$!#53&f<!u,&A!tM+A!u,+A!u,'!'vH%2\g04lg!ss\p!1X|&]fjp!#R0/9p+058p+057p+056Q7Ep!%fF/!+&s/!tg$2S@~!#Pj/!s;%A0p+0!tT$!4@g$!#Pq7!#PF-!#P,0!+2C'A!ss$2p!&I6$!#O_,A!'?q/SA!%2q$p!&TV+!#SC-!vS$frfnfHfGfAfEfF!%eS$!'Gs+Mp+04Lp+04Kp+04Jf6p+02gf5f4f1f0g04nNg04ni!%5T$5<!&09$!%5H+5BQ!7\M'2a!|g$1Q2YQ8J!%x:$1PQ54!#7h$!|g$c!sZ$!&r{$X!s,%!3\,&!$G=%!%'n2!5;w$A4!%2i$A5!z3%9nQ!&OE$A4O1SA!2Z=$SA7O2SA8!2SQ9lQ9n!#G`%9nO2SA9QA5QA7!%/nJA4QA6!sg&A6!&OP42@O4SA:QA8!%/n95!6$}$A;!$>1D!+,x/5!+,xF5!52\2A<O2SA!%aH&qQA;O1SA>Q!%3;'A<O1SA?O2SA@O2SAA!vV9A;QA!%2T&A>O2QA=QA@!%3CSA<QA?!sm'?!%3C+^O4SABQAA!vS;!5hC$A!5Ah/ACO1SA!5Ah%A!5Ah9ACQA!5Ah&ADO!%3C2GO4SAFQA!5AhU5!531$AGO1SAHQ!%1<'AG!~e%I!s[,?mO2SAJO1SA!%34,A!%34$A!%34,?oO2SAMO1SAN!sO-!4WI$AOQ!&N=]86O2SAP!&N8+86O!&N8&87!%Ig&SAQ!s/'R!&N0/86!&N02SAS!&N3/!sk,pB1!sF$T!%3Y0UO!%3Y%A!6/G%!sB1!%K[;WO!%K[7AVQ=kQAQQ=l!2E$H!2t[D5`!2E$7!2Bn,jO4SAW!2E0,!2Cf$!2Cu'AXO4SAY!3Bi@!2DZ:AZf9Q:9!3_W5!tX6pO4SA[O4SA\!2DNd!3<e$!vH%EQ9y!z-%]!2lE'8q!2YEl52Q5:O3SA^Q59QA]!2DTk!2C\f!2Bz,!uA@!u3%!v5+!&5i&SA_!2Y%s!2CGSQ1qf8Q1w!2C8&!s7$1f2O2f9O2Q!2Xk-<Q!2XK'SA`Q:1!#Cg%3lf8O2f?O2SA!~>%q!3YJ$f8O!2XX|!2Br/SAb!&5Y1Z!2Xa&Ac!1Ow,5WO2!#Jb%Z!&5e-Z!&5e/Y!&5e'!s`,3!5f'$!2n4/p+02ep!'-E%!0Ck$Bp+04h!&6,4!&W,T!s+$!$+5$!%A3r!&&#$9!%`,+9nQ43!30+;lQ9nQA9!#;S,Q!#@B$!#<s$!#;XFAHQAIQAKQALQANQ!#:;ZAPQARQASQATQAUQ!#7{Sv!3,XI!#68+:7!#6u0f9Q!#7x%AX!3SKB4!#7`:d!sx03Q!#7;f!uW$6QO2SAe!2Tn,:Q8qO3SAf!#79g!2Up,AeQ5d!3N&K!#76~!#76+!3$hb8xO2!uG':=O!3$eJ!v4$!w$+!#8++g!#8+~!#8+Hf8!2a|$!$dY%of1Q1Nf9!#YL&9}Q!#7o$Aa!3hP%N!3iR$!#7^~!#7^0h!#7^$AcQ!2Ry55!5@5$1!#7YN42Q41!ss,@0O2O1fFfH!#7J~!#7JsO4f`g050@SAig051_SAjg053?!$%+'X!$%+N!#W@-@~QA!'|6%f!'8l$!#V~C!#Vx:KO2SAkO2SAl!$$j9@!#DK$mQ!#WB&2RQ!#W&%!#WM0!/o?/SAn!#WH,OOfrQ7EfnQ2Wfj!$$12\f7O6OvO7i3V6Hstr!46:$3Vi3W4Hlv!|T$3W!$<A'!#an&!$;s'i3X4Hrdd!w?$Xi3Y4Hdir!s4$Yi3Z3Hfd!si$Z!s+$3!vI$f0fAO!}t%K!t$=!#`'E!$:#81!$:#Bp+02R!#]|%QO:e!ti$S!t^$e!#gf$1Q@G!$5>%2M!$541N!yQOep!+H~%1!,ND/57!xH%o!#]k/!s;&p!$5:$!&KI,p!&J}2!yj76!yj+qO2SAr!yj:6!t3%s!si<OO2SAtO2SAup+04!19r3A!/Q7/SAvp+04!19u0A!/_I/SAw!&L}&OOfhQ7EfdQ2Wf`!zK3!10tC!$=sK@HQ!$>K~58!%Sb3p+02T!yj&SO:pB113!$G=$!$6+/M!ySO!$;\$p!6{E$!yS-!x1$!yP0!s8%2!y?$!$;]<f{!xc7!,aX'A!+6^;5!,aX:5!,aX'A!+6^%!,aX3A!+6^24!,aX0A!+6^0!'Ed%OOfgQ7EfcQ2Wf_!y?3QO5g054Y!vu%!5'5$!yE%!4_1/!yJQ!xrS5!$EJ~!$EJ$7!y}8!$C'&!#470!3|&$RO1!#4ANAoQAp!yN&!#3v?!#3U'AsQ!~v-!~['!~@GSAzQ2D!,@y0!s/+!+]c03Q!5AE+564O2SA{!u>4i!uC,!zn4!6g$$A|!|30!',G$@LQ@Lf2f1!u`7!{I7!,IP'A}!|-+A|!sP<!{s$~!{P%!,I=3A!4gi24!,I=0A!/?i/!&\5+fhg057WSB0f0OS!$J=%TQ1U!&'2/:O1g0598SB1!$>W,!$2$,`!s0+a!s0'2M!sg-9O1p+050O!+9L$g05:WSB!1a@$!$Vo7:O1!uy63O2O4Q84O3fdf!7~K$g05;mSB3Q1U!s:']!u5$O2SB4O!%$a%pB!+cf$i3[3a3'pB013[O2i3\3a2!s5%\!sL&r!#=[$AjQ!5Cc,!{x1Az!sJ$!#z@$D!{}C!+]$$p+01!,\=/5!,d^3!s8&!|C%!'D=,p!'Cq2!y97!,dq'B5!#6k;!,dq:5!,dq'B6!yS%!,dq3B6!yv3!,dq0B5!yv0!'Eb%OOfiQ7EfeQ2Wfa!}j,!5CH2!$IHB@NQ@O!v7&!$H|?!$H['@RQ!$G|,!$Ga&!$GFDQ2DQ!5@}$!#3XN!#3K5lp!$Q9'!wN4=O1O2SB7!xk0!,8Y,!sQ-<!sQ%8QB8!#3a&!#<p2!x?7!,Aq'B!'`a+B7!sP<!xi$!'`N%!,A^3B!'`N3!,A^0B9!sF2!'[C-Q!#3_@=O1Q!#3Z'>!#3Z'!$%49!#3Z0<!#3Z$3!#3Z%Q!#3U>=!#3U2=!#3U1g!#3U%Q!#3P$!s5%!#3F4!#3?&!#38&SB;!#3;$SB<f!$|y&Xg05=C!#?%-2!5C8+!tP+8O!5C4,fjffp+02mp!1k&%32p!$Ra$!v8$9!v8+9!v8+9!v8+9!#Sy/7!v5$4n!$%3%!|U4p!|RM!|O%!|I3fbf6f7f8p+04Gp+04Fp+04Ef>fDOd!5>051!56~/OQ7_!#?E5!&TN$!}&bjp!#6m'!|W4!7,0$B=!}&0!&A=$A|QA|!|l'!#6l2!|B7!,Wi'B!'cB+B=!sP<!|l$!'c/%!,WV3B!'c/3!,WV0B!'c/0!']G-!|iA;!|i/<!yW+!$Z@9!|i1:!|i%1!|iG;!|i3;!|i2e!|i1e!|iJ!|f%f0O5Q!1ws%!{x%!yU8T!yUg!#Z#$p+01cQB8!y?0!$7W$B=QB=!y?'!|H3!xm7!1DS'B@!y?,8!sP<!y?$A!#6b&!y?3A!y?3!1D@0B!-pR/!'`;/!y?A<!y?/=O!$;X/!$:n+!$:G'!y?0;!y?%2!y?G<!y?3<!y?2f!y?1f!y?Q!$>/$!1pj-B<f!1qL,p+02Q!yT9!$$G$7cf2!1q^;B;!sn/R!sn9V!sn'3!1qpJ!#OG{9!#PR~!#PR$;!#PR7WQ2wf3!'l#$!/Hm$!}H^n!#7|+!#7w3?!#7w$B!}^0@!#A{7>!sQ%CQBC!}t'!#H$2!}J7?!}t+!1{g+BB!sP<!}t$!1{T$4f!}t4!1{T24e!sF1!'iT2!'fQ/!}wA?!}w/@!}w+@!}w+@!}w+@!}w3>!}w%5!}wG?!}w3?!}w2i!}w1i!}wJ!|h/T!|h9X!|h'5!1pY&!ymG4!ym:!#k=-AmQA0QBBQBB!y2'!#k-3!#je'!#jO8!#j4/frfn!wvB@!wv/A!wv+!$F,9!wv1?!wv%6!wvG@!wv3@!wv2j!wv1j!wvVU!wv9!0h=$;Lf6!#ePk!#4MR=!#5X~!#5X$?!#5X7[Q2wf7!${-$!zcF6!zc92!zI$mp+01i!#5#3B!#5#$F!#5R/C!#5R7!$KV$BGQBG!{F'!#_v2!#5$6B!#5R'!-fn+BF!sP<OO2SB!-f[$4i!#5R3!-f[24h!sF1!2#Z2!':K1!|]BB!|]/C!|]+C!|]+C!|]+C!|]3!$Ou$58!|]GB!|]3B!|]2l!|]1l!|]VX!|]9!0ZE%!#5'$O2f9!1]];!yr18!yr:3!#5\+!yG4D!yG%J!yr0E!yr8!3ec$BKQBK!yr'!#Ph2!yH7!,C3'BL!yr,J!sP<!yr$!%%Q%!,Bx3B!%%Q3!,Bx0B!-e+2!+$[1!yrBD!yr/E!yr+E!yr+E!yr+E!yr3C!yr%:!yrGD!yr3D!yr2n!yr1n!yrH!#6x~!#6x=A!#6x~!#6x$C!#6x7_Q2wf;O:f1!{~B:!{~:5!#6w+!{S4!&[U$B!%+x0G!{~8!|<$SBOQBO!{~'Yp!'I27!xb0!,@Y'B!1wf+BN!sP<!{~$!1wS$4!,@F3B!1wS24!,@F0BP!{~3!'JD3!|%BF!|%/G!|%+G!|%+G!|%+G!|%3E!|%%<!|%GF!|%3F!|%2p!|%1p!|%B!y-?;!y-:6p!+b=%1n!x[4!$U@$BR!y-0!,?$$BNQBN!'II%!5zz$!+1[4!uQ0!,>|'BS!xp,R!sP<!xp$T!xM%!,>i3BT!xp3!,>i0B!1sh2!+2m4!xpBG!xp/H!xp+H!xp+H!xp+H!xp3F!xp%=!xpGG!xp3G!xp2q!xp1q!xp@!#5k~!#5k=E!#5k~!#5k$G!#5k7cQ2wf?!-1S-!{Z1=!{Z:8p!5P=&0!{Z4I!{Z%U!{Z0J!#5b7!{p$SBVQBVf5!{p%\p!%A_0!{F7!,<J'B!-RO+!t>+!sP5!{p$!-R<$5!,<73B!-R<24!,<70BW!{p3!$-^4fw!{sBI!{s/J!{s+!,C%'5!,C%'!%Rk$M!vB1p+05?!{sGI!{s3I!{s2s!{s1s!{s:!xx6>!xx:9!#;a+!xM4!$cE$BY!xx0!,0Q$BUQBUf6f!vp$]p!#;K0!x87!,>u'B!-Kp+!t$+!sP5!xb$!-K]$5!,>b3B!-K]25!,>b0BZ!xb3!$,r4fx!xbBJ!xb/K!xb+K!xb+K!xb+K!xb3I!xb%@!xbGJ!xb3J!xb2t!xb1t!xb8!#5O~!#5O=I!#5O~!#5O$K!#5O7gQ2wfC!,]/2f@!{L:;p!5^l&3!{L4!6BR$B\!{L0M!#5F7!6F|$B]QB]f8f4p!$HU5!{87!6D''B!1ha+!t>+!sP5!{b$!1hN$5!6Cg3B!1hN252!sF1!-LQ2!#xT5fz!{bBL!{b/M!{b+M!{b+M!{b+M!{b3K!{b%B!{bGL!{b3L!{b2v!{b1v!{b2!xg,A!xg:<!#;4+!x<4!$q'$B`!xg0!64T$B\QB\f9f5p!$AB'p!#:v'!x#7M!xQ+!1`-+!t$+!sP5!xQ$!1_s$5!6Dj3B!1_s25!6Dj0B!-Er2!$BV;B0f1!xT11!tX2!xT+N!xT+!18c'5!18c'!s0$!xT0L!xT%C!xTGM!xT3M!xT2w!6;o$!xT'!s5&]!t~$!xY,!#57~!#57;M!#57~!#57$O!#577kQ2wfG!,XG+fC!{H:>p!6$L&6!{H4O!{H%c!{H0P!#517!',0$BdQBdf;f7p!$:5'p!#LM'!{47O!{^+e!{^,c!sP<!{^$f!{;%6!{^4f!{^35!sF1!1^o2!$;I;B0f3!{^$!,Xd$!vW9?!#8g+!v+4!vB$SBg!vW0!'\G$BcQBcf<!5oh$!$0J$p!#8Q'!uo7P!vA+h!vA,g!sP<!vA$i!uv%7!vA4i!vA36!sF1!1T=2!$2#;B0f4OSSBjQ2!$19/i!#c'8!/r}$7cfJ!%[d%TQ1Uf6!u3-R!#3T-S!#3T'!6=2'5!6=2'!s0$!#3T/Q!#3T$HO7O4SBk!#3WBR!#3W2R!#3W1|f6!#3W-!s5&]!u%$!#3U$SBl!#3Z~!#3Z?!,@x~!,@x$5T!#3Z630Q2wfLO:SBm!$g3$i3]4HA3!,UR$]i3^3ms!$V=$^!y&/h!y&9!/wz%tQ2DQBjO2fI!y2/5!xN1!y2,R!y2+!13k'5!13k'!x9%M!{{1p+05G!#9`FQ!y/3Q!y/2{f5!y//!s5&!y/$5!#?;-BkQBlQBmf0!uD&8!s{-T!uD/U!uD+!63f'5!63f'!s0$!uD0!5|4$5J!uDGU!uD3U!uD1p+01@f9!uG-!s8-!uJ$!9<[,!t7?V!t73V!t75Af:!t72!s8&!t7$:!#=9~!#=9A!,>q~!,>q$5X!|]84Q2wf!-xk$!v|?X!v|3X!v|5Cf<!v|2Df=!v|+=!x3+!sD'Ef>!sD+>!w@~!w@A!,9|~!,9|$5\!w@88Q2wf!-hb$!v1+Gf@!v1+AO2g05>bp+05!}\$]p+05`p!+;#&;p+01IfBp+05Y!wY$p+05W!yd$!|w$fffef_fcf^p+04kp+04hf5f1f0O!%|,$!'8b~!'8bB5!3o@/5!3o@F5!3o@/!u~,fBOD!#7Y+BQ1[!+1n/5^!wl$!+1nr!w:9O!,Cy%!,EQ$!'C'%B!t[-]O!'Y=/5`!%Js'!#5=+!w_~!w_F!1>l/5!1>lF5_!w_37p+03<fC!w_/C!w_4_!w_yZ!wd7!w_-C!w_+C!y<1!w_0a!w_0!#4K~!#4K=!3nX~!3nX$5a!#4K7=Q!9Z3'!zL~!zLF!3ld/5!3ldF5a!zL3!uH$>fE!zL/F!zL4b!zLy]p+05\p+05[!z[,!zL-F!zL+F!t[-a!zL2d!zL2!u='G!u=4c!u=y^!uB7!u=-G!u=+G!vr1!u=0e!u=-!|a~!|a?!3lp~!3lp$5e!|a8AQ!9Z+'!x&%I!x&4e!x&y`p+05_!x42!x&-J!x&+J!t[1!x&0h!x&0!s_$K!s_+K!s_-f!s_2i!%^v,!xa~!xa=!3h6~!3h6$5i!xa8EQ!9V+'1dfM!vL+!#Go-!'pf15l!vL,!%h#+!u-|j!v9~!v9&l!v98HQ2wfdg05@Ip+05k!t[$!#8:/!'mM/p+03C!s^$fO!yz$!z`$p+05dp+05cp+05bp!47%&Vp!6Z8$!#^6,l!#ag7!0ea$WfS!#bc1p!7AD95!0XZ'BnO!$t3:!0XZ:5!0XZ'Bo!#^6$!0XZ3Bo!#^Y2!0XZ0B!1tA2!$V?-p!-U-$!#X453!-P{$dp!#d:/Lf9f5f1!%bk/@BO2SBp!%hm7!+/C$Bq!%hm$BrO!%c%&BpO1SBsQ!%hu$BqO1SBt!%hu$BuO2SBv!%N_8BpQB!8rp&BsO2SBwQBrQBu!%eHJBqQB!8sE&Bt!%hu5kO4SBxQB!8sT:!{f$2SBy!%huD!0Qz/5!0QzF5l!%hu1BzO2SB{!vV,yO1SB|Q!%hu'BzO1SB}O2SB~O2SC0!vV:yQB|!um'|O2QB{QB~!%huSBzQB!88'&B}!%hu'4IO4SC1QC0!vS;k!vS$C2!%hu-C2O1SC3!%hu$C!8v\9C2QC3!t@&C3O!%hu152O4SC5QC4!%huT61!tb%6O1SC7Q!%g{'C!%<b$C8!s[7!9U@$SC9O1SC:!s[-!&F}$C;!'u7@6!/o&/6!/o&F65!y%2C<O1SC=!tJ-!${V$C>!'u4d6!+4V&SC?Q!%hY16!$|{$!%hY76!,%j&O!%hY0C@!5-UBJQ!5`+2ZO!5_y%CA!sE&!s/o!6,wdjf6!%Wx,!s2;!6,t26!s64!+{3&!%YO>p!t:H!t&6^O!6JHj6g!5~V'!5-7K!6+Q~!6+Q&8O6Q!6'`K!u^@!+77$!7x$o2!sr&SCB!%ZgY93Q>9!t[-!sM:CB!%ZODeQ!8qi+!6&|p!%Z<Co!7v/$!8q''9MQ9!%wf$Nf3Q23O2f5O2Q!8SE$6l!49+$YQ6k!&Y7$1qf7!8mK%O!%ZDp!5DJ76B!%jg&CC!%Y}$!s8%r!sE,!%-576!$^p$4<p!0Nr&jp+05Np+05P!%Yr%!%YH$!+=?~!+=?F!#@g$!#=@$!#;}FC7QC8QC:QC;QC=Q!#9YZC?Q!#8XD!s%'!%i03!%y+3AZ!%g{1!s=%:9f9QA[!#5Pf!5QU$Z!%x5q!%ur$9Z!sr3!%ur~012OQ!%s8&CC!%rD,6?!%r~&!{L6!{A0!%r~3Y!%r~73Mp+05G!{k1P!57D^!%rlyBp!#E]'Bs!%rl=!#K3$Bw!%rl-!|P~!|P}!s+0!%rN'!%r;<!%ql$!sU2:8O4!%qyp1EQ1X!#F:$D!%mn/!%qpkCD!%qp7!%nm~!}#%h!}#+!%lY56!:4/$1!}4O!%lY1!#KX,Y!ss%!7\~%!}1~!}1`O4Q9=!#Ve8QAiO3Q9>!sD;jO3fJOb!%hR$3Mi3_3EN!$0}$_!%h_11!'#Q4`3FR!sS%`!sSEa3HI!sS%a!'#~1!sS02139i3b3M!sS&bi3c3WM!s3%c!t5Ed3MU!sS%d!sSEe3HC!sS%e!sSC!sL$]fDf0f?!%ky211!t/;f2m!t-%f!uj7!6}I$!t--[!sLH\!sLA3]i3g2Hw!s2$g!tr+!uN?^!sx=i3h2e!w^%hi3i3HA!uG%ii3j2c!s2%jOC!s-$3p!/s2$f>O7!#h'?@!7F9$!%n88!&Tw+12b01!''#$!s'%f4O1i3k6HART2'!tc$ki3l4LOW!'AT$li3m5HinL!s5%mi3n3EN!$e`$n!t2%!v/=i3o3HQ!s`%oi3p3HC!s3%pi3q3FR!s3%qi3r3HI!s3%!%r>$3i3s5Hstk!s;%s!t7$si3t4Hmi!tK%t!yBEu5!uM$!sU$u!sU=i3v2HR!sL$vi3w4Hk!8Aa$3w!|e?!t1%x4Hfr!sT%x!sTEy5Henv!sU%y!u6Ez4Hfc!sT%z!t'C!sL$!yS%4!$3C$0f|f{O!#8c$!|gF{2m!t9%{!|ACi3|3!tf'|!sSE}2F!sR%}!sRE~2u!&\j$~!sRD402u5pB0140!sRE12u4!sR$1!sRE22u!vf$42!sRE32b7!sR$3!sRE42b!uR$44!sRE52b!uR%5!sRE62b!uR%6!sRE72b!uR%7!sRE82b!w~$48!sRE92b1!sR$9!sRCpB013T!sxE:2u!tL%:!sRE;2u!tL%;!sRE<2u!s2$4<!sRA!|Z'i4=5Hpost!s[$=!s['!#8K:!sFC!s+$X!tI?212Ui4>4Hlk'!tB$>i4?4Hlv!s4%?!sb7!t0/i4@5Evsh!sU%@!sUEA4Esp!sT%A!sTEB4Ecr!sT%B!sTEC4Ef!sT&C!sTED3HA!sS%D!vf+1!vf>s!x]EE3cf!sy%Ei4F3st!s3%!4BR$dp$1!#D>$Y!s+$K!#xtG!7Wu%jQ7qO9SCEp,5GBIND!s?04!4V_ACEp!7mB,e!tM&!sX?!7n2$Op!7FR%!7jG$P!7n2$L!%N1%!&i$$Yf!#4<$!#B2$Yi4G3Hm!|/%Gi4H2c!s2%H!sE$ZO>i4I3HmdpB214Ii4J3E!#:p$4!'JX$V!w++!&0p44K4Hrej!sa$Ki4L4Hdr!|m%Li4M4Hmd!s4%M!sj?N3HX!ux$4Ni4O4U16'!s4$Oi4P3HcO!s3$Pi4Q3Hs!s3%Qi4R3LOS!s3$Ri4S2W!|H$4Si4T3LOW!s3$Ti4U2L!sX%Ui4V4U16!sM%Vi4W3UT!s3%Wi4X4LR!s4&Xi4Y4STK!s4%Yi4Z2Eu!s2$Zi4[4E176!s4$[!uN$V!s+$!&42=p!zl+4!~T3!'JH44\4LOW!vP%\!sTC!sL$Y!sL?2!sz$]3Hlk!sS$]i4^4Evsh!s4$^!u'Ci4_3E!7Tv$4_!u2E`3Efr!sS$`!sSEa3Hbd!sS$a!~H2!sS6b3Hcf!sS$b!t$Ec3Hcl!sS$c!sSEd2H!sR%d!tTEe4H!#3D&e!t$Ef4HART!sT$f!sTEg2MI!sR$g!sREh3H!w-&h!sSEi4Henv!sT$i!uY?!yA%j2HA!sR$ji4k3H!83E$4ki4l4Hfdo!s4$li4m3Hfc!s3$mi4n3Hl!t/%ni4o3Hc!tj%!'VG$G!s2$Ki4p3Hpm!s3$pi4q3Hpq!s3$qi4r3Hq!#4>$ri4s3Hq!{e%si4t4HAl!tC%ti4u4HA1!#Av$ui4v3HA!sO%vi4w4HinL!s4$wi4x2HQ!s2$xi4y3HP!s?%yi4z3HP8!s3$zi4{3HP!#5;${i4|3HP!tR%|i4}4HPin!s4$}i4~4HP!yf&~i503HP!up$50i513SSP!s3$1i522EN!s2$2i532HC!s2$3i542FR!s2$4i552H!xT$5!-@#$!7Op$ui562!{E%56i573PM!t0%!#7d$!vy$2w!s+$!8`7$yi583s1!ut$58i592s!sQ$59!sE$!:%$${!s+$|!s+$}!s+$~!s+$^!s+$_!s+$`pB013!sn$3!'Wr$2i5:2ra!st$:i5;2k!uV%;i5<2f!s2%<i5=1J!s1$=i5>3k3!ve$5>i5?3k24!s3$?i5@3k!wu%5@i5A2k!w@$5Ai5B2j!u2%B!tT$]i5C2!#B<$5Ci5D2Σ!s2$Di5E1!y<$5!'`I$Hi5F2!y[%5Fi5G4path!s4$Go").
Qed.

Lemma goF_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> acc asegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> In (addr q, zlen path + 1) (rt_live RT Σ) ->
  0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm))
                              (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7 (wz (addr p + 24))
                              (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1)) (wz SHB)
                              (wz ((addr p + 32) ≫ 3 + SHB)) s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMA asegs node nstep obsF (goM_open p q path pm) st goQ cf.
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
    assert (HC2 : rw_cells asegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree asegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m m2 _ _ HPb).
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
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s9 s10 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells asegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells asegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr asegs m P path -> acc asegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz (goA_flags pm)) (wz (goA_s1 pm)) (wz (zlen path))
                             a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7 (wz SHB) s9
                             s10 (wz ((addr p + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (goM_k path p pm) st goQ cf.
Proof.
  intros path pm p Σ st m j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HA0 HA16 HAlo AOFF Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms HA.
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
  pose proof (Hstk_c CMalloc) as HsM. pose proof (Hcstk CMalloc) as HcM.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  pose proof (af_frames_range RT AF Σ m fP kP HART HPin') as (FP0 & FP1 & _).
  assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
  assert (HPhi : P + zlen path + 1 <= lo) by lia.
  (* malloc(len + 1)'s entry *)
  eapply (goF_evt_eq _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w5a. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  unfold goM_k. cbv zeta. rewrite GBIND.
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply goF_callAu0k.
  1: exact (Hmalloc [(p, GZ_STATE_SIZE)] (zlen path + 1) ltac:(lia) ltac:(cbn; lia)).
  17: exact HA1.
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ st mo tr r mo' Hp).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_RM2)) with GOA_RM2 by (vm_compute; reflexivity). exact goS_site_m2.
    + left. rewrite E176. pose proof (goS_flags_rng pm) as Hfl. rewrite unsigned_lit by lia. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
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
  - rewrite (goS_mcost (zlen path + 1)) by lia. change (mcost 248) with (mcost 1) in Hcr.
    pose proof CRB0. pose proof Hcr2. lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & (bs & Hbl & Hbs) & Hsep).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RM2) in HAe by (unfold GOA_RM2; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ1 st st1
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    pose proof Henv2 as (_ & _ & Hl2 & _).
    assert (HqL : In (addr q, zlen path + 1) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ1))
      by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    pose proof (af_live_range RT AF Σ1 m2 (addr q) (zlen path + 1) HART2 HqL) as (_ & Hqe & _).
    assert (Hq1' : addr q + (zlen path + 1) <= lo) by (rewrite Esp1, Esp in Hqe; lia).
    assert (Hpq : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
    { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells asegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree asegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl16 : client c st1 (wz (usp + -176)) P 16) by exact (Hclframe c st st1 m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st1 m m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc asegs m2 P (zlen path + 1))
      by exact (Hclacc c st st1 m m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia) (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st1 m m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (LOW2 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1, Esp; exact LOW0).
    (* the path field := q, to snprintf's entry *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_w5b; try eassumption. lia. }
    intros c3 HA3.
    destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c3 HA3) as (ms3 & Hw & HA3e).
    destruct Hw as (m3 & -> & HC3 & MU3 & WM3 & MI3).
    pose proof (af_live_range RT AF Σ1 m2 (addr p) 248 HART2 HinL2) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
    pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ1 st1 m2 m3
                  (addr p) 248 HI2 ltac:(cbn; right; left; reflexivity) HinL2 MU3 WM3 MI3 ltac:(lia) LOW2 ltac:(lia))
      as HI3.
    assert (FR3 : rw_cells asegs m3 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
    { apply (rw_cells_transport asegs _ m2 m3 _ _ FR2 MU3 WM3). cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (EN3 : errno_cellA m3).
    { apply (errno_munch m2 m3 _ EN2 MU3 WM3). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
    assert (SSP3 : exists g, ro_cells asegs m3 D_iface.SSP_GUARD [C8 g]).
    { destruct SSP2 as (sg & Hsg). exists sg. apply (ro_cells_transport asegs _ m2 m3 _ _ Hsg MU3).
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
    assert (HPc3 : cstr asegs m3 P path).
    { destruct HPc2 as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_transport asegs _ m2 m3 _ _ HPb MU3).
      rewrite goA_len. cbn [disjoint_from]. split; [| exact I].
      pose proof (FP1) as FP1'. pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin'))
        as (_ & _ & _ & FPL). pose proof (FPL (addr p) 248 HinL2). lia. }
    assert (HPa3 : acc asegs m3 P (zlen path + 1)).
    { apply (goH_acc_tr _ m2 m3 _ _ HPa2 MU3). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (P + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (P + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (SLK3 : goS_slk m3 P path).
    { apply (goS_slk_munch _ m2 m3 P path SLK2 MU3 HP8 HPL). cbn [disjoint_from]. split; [| exact I].
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin')) as (_ & _ & _ & FPL).
      pose proof (FPL (addr p) 248 HinL2). lia. }
    exact (goF_snp path pm p q Σ1 st1 m3 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) c3 F2
             fc2 HI3 FR3 HC3 EN3 SSP3 HPc3 HPa3 SLK3 HPcl16 HPin HP1 HP2 HP8 HPL HinL2 HqL HA0 HA16 HAlo Hq0 Hq1' Hpq
             Hpm Hrej Hlv0 ltac:(rewrite (goS_mcost (zlen path + 1)) in Ecr1 by lia; change (mcost 248) with (mcost 1)
                                   in Hcr; pose proof Hcr2; lia)
             ltac:(pose proof Hlv2; lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ1 _ _ c3 HA3e)).
Qed.

Lemma goF_head : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr asegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr asegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells asegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc asegs m0 P (zlen path + 1) ->
  acc asegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  (forall pm p Σ st cf1, parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
     goAt_sq path pm p Σ st (cfg_model cf) cf1 -> implMA asegs node nstep obsF (goM_k path p pm) st goQ cf1) ->
  implMA asegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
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
    assert (FR2 : rw_cells asegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells asegs m2 A [CB 248 bs]).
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
    assert (HMb1 : bytes_at asegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport asegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at asegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree asegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc asegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc asegs m2 Mo (zlen mode + 1)).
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
    pose proof (stk_of_rw_cells asegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono asegs m2 m' -> mem_inv asegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells asegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr asegs m' P path /\ acc asegs m' P (zlen path + 1) /\ goS_slk m' P path).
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
      assert (HPb1 : bytes_at asegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport asegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at asegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree asegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc asegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc asegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells asegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport asegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport asegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells asegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport asegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport asegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport asegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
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
  implMA asegs node nstep obsF (goM_k path p pm) st goQ cf1.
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
  replace 0x47180 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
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
    assert (HC2 : rw_cells asegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree asegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr asegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree asegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc asegs m2 P (zlen path + 1))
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
  zlen path < 16 -> cstr asegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr asegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells asegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc asegs m0 P (zlen path + 1) ->
  acc asegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  implMA asegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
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
