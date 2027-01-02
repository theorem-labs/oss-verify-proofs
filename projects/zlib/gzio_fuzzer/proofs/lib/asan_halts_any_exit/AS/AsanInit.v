(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 136 of its 978 lines of code are new or changed and 134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 7 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#&OYC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!usuhi!us<3add!sC=pow!t\qlen_avI!u}+!s<$5Logic3and00!t=uev!xL@1!t@p9gap_range!s}p3uE0!vS82eq0!s@-!uV6!vpc=AsanPlanSound3APS2uE!uSp2E0K!sva:AxSymExec33AX24expr02!tsgPlan2AP4V_S1!|5=div!t;r2!t;<6modulo!t>n6V_ARGC!sxqENVC!v2qL0!svn3V_W!sun5V_BRKC45stdpp9bitvector;definitions;bv_unsigned!#4@=N!zwp3V_G!xGoe_atr8!~]p5u_sp8!yBoeadd!ukpscaleC!#6~68eq_ind_rI!xj@2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop!#:[c!#6716edenot!s{q5mkAlu!szq4mkMd!vFHmulop01!#9Wv1!x?E7mul_div!~xA7Z_to_bv!#9W<mul!z=86!z=%!v{b?!uT,Sound4AX2S;!w}$_!y#g!t-8:mkMd!t,~!{1%_li!t,x7u_add64!t&zmul64C9!#4qagentLib7u64_litK!#Do:!#@h<6of_nat!{O;?!s<2;StackLayout=block_pad_len!shWClaunch_string_bytes!snW?!tX%head_size!ud+5!uc$8PeanoNat3Nat!#B<&!t5V;!t5%items!w129Datatypes3nat!#P:-!sE71C!sE;6length!sF,5Lists7ListDef3nthI!sb;4list00K!sFA1!#;~nrseq_zC4!w5&9micromega;ZifyClasses7rew_iff!sMB5mkre!#5[88iff_refl!siEappI!wB@0!sjB6!sj$!#Hl34Znat5Nat2Z7inj_mod!sI>9is_nonneg!sK83N!sI?!}R+4of_N!t}69SatDivModCZ_mod!sn&!su'!sWBdiv!sW2!tN;>pow_po!tvD2lt!#Qq74True00!s^<:pow!t&C7div!w3$!t/73not!s`<=mod!u4$bound!y'<:comparison!|J>!sL/2K!uc=1!#7ya9LiaFastAS9zify_doneI!x?5:ZM!zz,!um$!t9$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'!|v7!su%5eKi!wW>4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_s!|6@4bool!#9T>!sF$1!t@A=!t@0C!zM<4fin!#c;<9mod_small!#;2A2K!t\@!|I03!w^D5Psatz06!sOK!tLO2!s{K5!sOK7!sOK4!z$>3Pol!#iJ>1Z!vV8!u\;!{b7!#4/+3!sD@!v@7!~O38!|CE!#Bx<6opti!#8,$!t7D7!}{I!#3\E!~FF3!t_F3!#<o75False!#6J7!wi;!x|D2!sGC3I!#T8u0!#>>2Peano2lt!s>23Nat!#SR$!#IUT:auxv_count!#^=o7usp_fi!s{q8chead_eq!s|p9pad!#oCu>!#LD$_bsb_sum!v|qlstr_!#jMh!s{+6bsb_!u{r8RZ!vyv=!zs,_RZ!#_jp9spli!#YWf!#h/2uxv!#?N<prod!#?N>!sF$!#SH<3fst!sC=snd!uBtb!{6q!w;%u!z:qu_!w=%!#5nJ5StateApage_round_down_Z!#cG=in!sC=sub!tHQ>stack_max!#Zo0!#Sq46inj_lt!#[9>3mul!#T~C!sI5!u5+8min_spec!#}78or!$$cq;kword_!uy$!#g~@6bv_add!vzK6BvBase;nat_to_word!#<-6add!#Q}bRef!#<C$8auxv_o!#[DC;!#[k%_rev!sQB3inj!sI68ZifyInst7Inj_Z!zj-!y%7!$/;5!y%3!vw$!tX@9and_morph!vNb7StepTac<!xg$add_na!#>np9not_argH!#U=F6I!#GKB0!#i1bPropExec3rd!#gaW<!#3#$to_mem!#IJC1!|0R8!wN$le8!{nl>read_!{s$wor!#u0;!#5d86VaSize!#~vh!y%+3inp!swp4Hhi'!#;Spu_e_sp!$+Fn5!sw$!#N4D4!#B&p6a_base!#zDp5saddr!#~br5a_off!szb!#uN76estar!#5/b!$9f49elenZ!#xXz5!t+$!t$w4fla!#w[83and!xFd!tB89kentry_ok!zJq6!s~%07!s}y2!#7hJ>Riscv!sE+8store_ok!#=8doreOk?!sv'_of_all!{2t7u!#ca$!ufZ5wviewI!scJ<MemImageType7Segment!$46<!tJB<find_s!sl%C!tQW<seg_writable!tTZ?!tO&_byte_a!tWY9se!$#v&!#wD;to_N!t'X8!t'$as!$9#89False!$1ke!#D/1Mr0_bel!$Nnh!#R_+str!#D;b7CatExec?!#AZ$rgv_ptr_k!#PAP7in!sb$!s\K3RunA!#5b$!#Dz$image!uAj<cat!u@+!#F^V6ed_top!uyUenv!s\R9in_execfn!$P5=N00!#QA@5bv!#blr8u_!yv&!s|o!wa+0!t~s4Hav!$WEqbsb_nw!#Q=A:impl!#Q>%!sPA6eq_iff!{KjBvali!}g&str_len!$EpM5!#F4p2ev!#5/s!$U#=ltb!#Raj9u64!#g@%!$/+;mul_1_l!#D?v8u_sltu64!$G$v5!s{w3!xWn8e!z~$1w!wB<6ltb_lt!x\kCtotal_ar!#?F%!$At$!#6v&!$=E06firstn!#6Sw1!#=Kjcat!$B_'as!#</j>!s}-off!#;NQkb_rseq!#;NTkernel!xZkE!#e?,_add_mer!#?IkF!w?2_offset!t+jC!#@O-!t%&!$1rA2!|QAg!#Fm87iff_sym!#edB!#:Ud!#_s3rgv_nu!#O&c!|n2inp!#E^$!#4Smkw!#4T$C!#<M?7Prelude6bv_eqbK!$\_C1!{Ok4getr!vep2R0!#>^p4ridx!wZn9init_regs!#joE:!sJ<!$?t$!$3:F!#?s=eqb!#Hk@4BvWf!#ov?eqb!#?Cv:ridx!#@k1!$S[6eqb!#H\d!tP8>!tP%oundtri!#igp<!$\1%!#hr$!uV>7eqb_neq!wlAD!$`t%_obligation_1!#t1Bnot!#Iq%!#6?<8inj_succ!utp=!{h+_nth!}dq6sr_ge!$`#x!u$$!#aGc!v&+7if_h!#9<i!#KD&img_!$whpimg_hi!ujgAcct7A!#^[%!tpa!#d+46allowA!#<&nvis_cos!$42n7BANDLEN!yYk5LIMIT!stk9if_shad!#`xo:!sx%!#rxe!xc58pagedown!yeupageup!s~tE!s~%_minus_!u5j!#6\0;!{p%_in!$D$q<model0_facts!#M8P8m!t'$e!#hhp6!t_%I!#OIPFdEntry!#nkL!s^%5m_fd!#4ft7fds_std!t[Tti!sZR;vm_reserved!x+Tvmmaps!$@m<app!#j]O!#py%s!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!s^QA!s^$materializ!w@Tvm_limit!s]Q6vm_br!#omQ<vm_start!saYmmap!#Zff!#>i':eager_usedI!}+s5cs_ok0!%7]oNX!#l1p5SINV!syrargH!syrFULL!syq9brk!$Qgl!#CT&BRK_ASLR!#<Zq!#ea$initK!zcz!%I|p<!#N:+ok!t$b!#N93!s~$!w{n4a_ss!$`dp6s!$25$!#[kq5s_log!wpp:!wp$kn!wne!#R+8know!t&e!%NB5Mr!xqn2k!#ISufd!{df!zg2f!#=qK2Fs2F!#?gQ4m_f!|ho8a_tidse!%%v82ex!%Ti-!#sb1Forall!%Tlu=resx_!$>d&!th3!$k?%e!#=Lo6n_resx!uAt9sum_size!w{o:!v>$!$8k@3ma!#h{n3KHI!#5+pvto!%\u&!{hP=!#E7'_mi!#zxqmb!t`cax!#JoQpage!$b@$!#b+m!{1f!|'0p!sxl!w2+=!{&,_lo!%C~9x!$~9-!#4+8!%;->!$ep$e!siC!#B7p7!#4k$!$:#q!s{$len!s|vsum!$hG=ax_spec!ydn5a_y!#hic!#6h4:maps_matchI!#=gnmap!#9`pa!#WX$!uvs7hole_ok!#S&s4seps00K!s~y!$#$b>BackingAlgebra6ivs_wf!#6KfCeil!#HJ$sp_ok!#vE'!#3K$4List2In!u5q5iv!u4nE!u4,_!s1$mod!$3bc!u$2!#g3$_!w=&!#;BPalloc_to!#j}t6in_ivs!~gn5mki!%xKj!sy&7am_kindK!ttt3!syu4!wjt8amap_den!t{u2!wlrbas!#\rn6am!%\_N!|<%>page_in!#Ex$s!#E=V!#eljInit8if!#LFl!#DD+!#ME'_app!#6q69app_nil_!#V[n7a_totsz!v;b!{J'cement<ledger_split!t$p;kHighMemB!%X{,!vB/in_app_or!$A#75proj1!s_7=!#G8$_f!s,$!yAk6!#KX$!#IZ8or!#IZ-!s@22!$C78f_equal!#Ejpbrk!yhqeage!zco8a_!#h4$K!#pgi4MInv!%YJ,!xw-5NoDup!%HF,!sB51!#r>j=page_allowedbI!uSp!#]2t3hid!#;Qtin_gh!$3%d!#mR5in_sw!wqc!$H4&8wrap_mem!#kRp3e!wq$!tsa9!sz$Run39env_agre!#ZfQ<sp_window_hi!wPt=!$C1%!tg$'!th\!%rWL!sa%:vm!#Ir$s!#<=+4Bool!s'$8orb_prop!$'X;4andb!$bd=eb!sa<9and!t+&!$TF<eb_l!%Jop5atop!~Wu<lazy_in!#Tlx;iv_disjoint!#=064incl!#buQvdso!$1`\!$\w%!s]Q!tA$top!$6IP;K!t:$Build!%Xw4Lo!&+t%sym!t]QC!t]'!#R\-!#Af8cl_appr!sD=!%wc$!tLO@m_channel_reader".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition LIMIT : Z := source_alloc_limit.

Record img_facts (segs : list Segment) (A : atable) (ph : PhdrInfo) : Prop := IMG_FACTS {
  if_ph    : ph_addr_z A = Z.of_N (ph_addr ph) /\ ph_ent_z A = Z.of_N (ph_ent ph) /\ ph_num_z A = Z.of_N (ph_num ph);
  if_hull  : 0 <= img_lo A <= img_hi A /\ img_hi A <= 2 ^ 32 /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0;
  if_top   : reserved_top (segments_reserved segs) = img_hi A;
  if_res   : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
                    (segments_reserved segs);
  if_sizes : sum_sizes (segments_reserved segs) = img_hi A - img_lo A;
  if_rw    : (0 <= rw_lo A /\ 0 <= rw_len A /\ rw_lo A + rw_len A < 2 ^ 64)
             /\ forall m (x : word), rw_lo A <= bv_unsigned x < rw_lo A + rw_len A -> wview segs m x <> None;
  if_shadow : 0 <= shadow_off A <= 2 ^ 47;
  if_resx  : (2 <= n_resx A)%nat /\ (20 <= p_resx A)%nat
}.

Definition stack_image_size (sp top : word) : Z :=
  (bv_unsigned top - bv_unsigned sp)%Z.

Lemma auxv_words_null : forall la ph entry uid gid hw ar ae,
  nth (Z.to_nat (2 * (26 + 2 * rseq_z (la_rseq la))))
      (auxv_words la ph entry uid gid hw ar ae) (Z_to_bv 64 0) = Z_to_bv 64 0
  /\ nth (Z.to_nat (2 * (26 + 2 * rseq_z (la_rseq la)) + 1))
         (auxv_words la ph entry uid gid hw ar ae) (Z_to_bv 64 0) = Z_to_bv 64 0.
Proof. intros [ehdr c msz [|]] ph entry uid gid hw ar ae; split; reflexivity. Qed.

Section Init.
  Variable segs : list Segment.
  Variable A : atable.
  Variable ph : PhdrInfo.
  Variable apc : N.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.

  Variable uid gid : word.
  Variable hw : word.
  Variable groups : list word.
  Variable net : NetQueue.

  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hapc : Z.of_N apc = a_entry A.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.

  Hypothesis Hfit : entry_stack_fits sp argv envp.

  Hypothesis Huid : valid_id uid.
  Hypothesis Hhw : valid_hwcap hw.
  (* the launch input is general in every field valid_input leaves free (nofile, sigmask,
     abort declaration, urandom, kernel build, execfn, SIGPIPE default); the channel reader is true and SIGPIPE is
     not terminal (valid_input pins both); the private /tmp is folded into fs by the caller, as before. *)
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable lim : Z.
  Hypothesis Hlim : LIMIT <= lim.
  Variable kb : KernelBuild.
  Variable efn : list byte.
  Variable sigdef : bool.
  Definition inp : ProcInput :=
    mkProcInput_full argv envp fs stdin uid gid groups net nof sigm hw abt Sv48 urnd [] (recorded_kernel kb)
      efn true sigdef false.

  Hypothesis Hlaunch : valid_launch inp.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) inp.

  Let rseq : bool := kb_rseq kb.
  Let RZ : Z := rseq_z rseq.
  Let execfn : list byte := efn.
  Let entryw : word := Z_to_bv 64 (Z.of_N apc).
  Let la : LaunchAuxv := launch_auxv inp sp mbase.
  Let top : word := ed_top rdraw.

  Lemma inp_argv : in_argv inp = argv.        Proof. reflexivity. Qed.
  Lemma inp_envp : in_envp inp = envp.        Proof. reflexivity. Qed.
  Lemma inp_uid : in_uid inp = uid.           Proof. reflexivity. Qed.
  Lemma inp_gid : in_gid inp = gid.           Proof. reflexivity. Qed.
  Lemma inp_hwcap : in_hwcap inp = hw.        Proof. reflexivity. Qed.
  Lemma inp_kernel : in_kernel inp = recorded_kernel kb. Proof. reflexivity. Qed.
  Lemma inp_execfn : in_execfn inp = execfn.  Proof. reflexivity. Qed.
  Lemma inp_rseq : kb_rseq (in_kernel inp) = rseq. Proof. reflexivity. Qed.
  Lemma la_rseq_eq : la_rseq la = rseq.       Proof. reflexivity. Qed.
  Lemma RZ_range : 0 <= RZ <= 1.              Proof. exact (rseq_z_range rseq). Qed.
  Lemma auxv_count_RZ : Z.of_nat (auxv_count rseq) = 27 + 2 * RZ.
  Proof. unfold RZ, rseq, rseq_z, auxv_count. destruct (kb_rseq kb); reflexivity. Qed.

  Let bsb := entry_stack_image inp mbase ph entryw sp rdraw.
  (* at the whole image is bsb. *)
  Let SIMG := bsb.
  Let usp := bv_unsigned sp.
  (* CEIL is AsanPlanCore's constant (our stack-window design), not a run parameter. *)
  Lemma ceil_le_sp : CEIL <= usp - stack_max_size.
  Proof.
    destruct Hsp as (Hlo & _ & _). unfold sp_window_lo in Hlo. unfold CEIL, stack_max_size, usp in *. lia.
  Qed.

  Let utop := bv_unsigned top.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let L0 := Z.of_nat (length (nth 0 argv [])).
  Let L1 := Z.of_nat (length (nth 1 argv [])).
  Let G := Z.of_nat (block_items argv envp mod 2).
  Let CHEAD := Z.of_nat (block_head_size rseq argv envp).
  Let LSTR := Z.of_nat (launch_string_bytes argv envp execfn).
  Let W := Z.of_nat (block_pad_len rseq sp top argv envp execfn).
  Let STR0 := usp + CHEAD + W.

  Definition vals0 : list word :=
    [Z_to_bv 64 (usp / 32768); Z_to_bv 64 argc; Z_to_bv 64 envc; Z_to_bv 64 L0; Z_to_bv 64 W;
     Z_to_bv 64 (bv_unsigned brk0 / 4096); Z_to_bv 64 ((usp mod 32768) / 16); Z_to_bv 64 L1; uid; hw;
     Z_to_bv 64 G;
     gid; vdso_text_base (recorded_kernel kb) sp mbase; at_execfn_ptr top execfn].
  Definition E0 : env := Env (fun n => nth n vals0 (Z_to_bv 64 0))
                             (fun k => if Nat.eqb k K_RND then at_random_bytes (ed_random rdraw) else []).

  Definition argH0 (E : env) (a : word) : bool :=
    let z := bv_unsigned a in
    (((usp + 8 * argc + 16 <=? z) && (z <? usp + 8 * argc + 8 * envc + 24))
     || ((STR0 <=? z) && (z <? utop)))%bool.

  Definition SINV0 (E : env) (M : word -> option byte) : Prop :=
    (forall n, (n < NX0)%nat -> ev E n = ev E0 n)
    /\ (forall a, argH0 E a = true -> M a = wrap_mem inp mbase ph entryw sp rdraw a).

  Lemma argH0_high : forall E a, argH0 E a = true -> CEIL <= bv_unsigned a.
  Proof using Hsp Hva apc.
    intros E a H. unfold argH0 in H. pose proof ceil_le_sp as HCs. unfold stack_max_size in HCs.
    pose proof (valid_argv_len argv Hva).
    assert (HC : 0 <= CHEAD) by (unfold CHEAD; lia).
    assert (HW : 0 <= W) by (unfold W; lia).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0 in H; lia.
  Qed.

  Lemma argH0_agree : forall E E' a, env_agree NX0 E E' -> argH0 E a = argH0 E' a.
  Proof using . reflexivity. Qed.

  Lemma SINV0_frame : forall E M M', (forall a, argH0 E a = true -> M' a = M a) -> SINV0 E M -> SINV0 E M'.
  Proof using . intros E M M' Hf [H1 H2]. split; [exact H1|]. intros a Ha. rewrite (Hf a Ha). apply H2. exact Ha. Qed.

  Lemma SINV0_agree : forall E E' M, env_agree NX0 E E' -> SINV0 E M -> SINV0 E' M.
  Proof using .
    intros E E' M [Hag _] [H1 H2]. split; [|exact H2]. intros n Hn. rewrite <- (Hag n) by (unfold NX0 in *; lia). apply H1. exact Hn.
  Qed.

  Lemma Hlo' : (sp_window_lo <= bv_unsigned sp)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hhi' : (bv_unsigned sp <= sp_window_hi)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hal' : (bv_unsigned sp mod 16 = 0)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hav0 : (0 < length argv)%nat. Proof using G Hva LSTR RZ STR0 apc envc utop. destruct Hva as [[? ?] _]; lia. Qed.

  Lemma len_av : 1 <= argc <= 1024.
  Proof using G Hva L0 L1 LSTR RZ STR0 apc envc utop. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof using G Hve L0 L1 LSTR RZ STR0 apc argc utop. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof using Hsp. unfold usp. destruct Hsp as [H _]. exact H. Qed.
  Lemma usp_al : usp mod 16 = 0.
  Proof using Hsp. unfold usp. destruct Hsp as (_ & _ & H). exact H. Qed.

  Lemma gap_range : 0 <= G <= 1.
  Proof. unfold G. pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia. Qed.

  Lemma chead_eq : CHEAD = 8 * argc + 8 * envc + 472 + 32 * RZ + 8 * G.
  Proof.
    pose proof (AUXSZ_of rseq) as HA. unfold AUXSZ in HA. change (rseq_z rseq) with RZ in HA.
    unfold CHEAD, G, argc, envc, block_head_size, block_items.
    lia.
  Qed.

  Lemma chead_range : 480 <= CHEAD <= 10752.
  Proof.
    pose proof chead_eq. pose proof len_av. pose proof len_ev. pose proof gap_range. pose proof RZ_range. lia.
  Qed.

  Lemma lstr_lo : 2 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map]. rewrite !length_app. cbn [length]. lia.
  Qed.

  Lemma s0_in_strings : L0 + 1 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes, L0.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map nth]. rewrite !length_app. cbn [length]. lia.
  Qed.

  Lemma lstr_hi : LSTR + 8 * argc + 8 * envc <= 2097152.
  Proof.
    destruct Hlaunch as [_ Hb]. unfold launch_bytes, e2big_limit in Hb.
    rewrite inp_argv, inp_envp, inp_execfn in Hb. unfold LSTR, argc, envc. lia.
  Qed.

  Lemma pad_bounds_Z : 0 <= utop - 8 - LSTR - usp - CHEAD <= 4110.
  Proof.
    destruct Hlau as (_ & Hsw & _). destruct Hsw as (_ & Hslo & Hshi).
    unfold launch_sp_lo, launch_sp_hi, align_down16 in Hslo, Hshi.
    rewrite inp_argv, inp_envp, inp_execfn, inp_rseq in Hslo, Hshi.
    change (ed_top rdraw) with top in Hslo, Hshi.
    fold LSTR in Hslo, Hshi. fold CHEAD in Hslo, Hshi. fold utop usp in Hslo, Hshi.
    pose proof (Z.mod_pos_bound (utop - 8 - LSTR) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (utop - 8 - LSTR - 4095) 16 ltac:(lia)).
    lia.
  Qed.

  Lemma pad_eq : W = utop - 8 - LSTR - usp - CHEAD.
  Proof.
    pose proof pad_bounds_Z.
    unfold W, block_pad_len, LSTR, CHEAD, utop, usp in *.
    rewrite Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma pad_range : 0 <= W <= 4110.
  Proof. pose proof pad_bounds_Z. pose proof pad_eq. lia. Qed.

  Lemma length_bsb_eq : Z.of_nat (length bsb) = stack_image_size sp top.
  Proof using Hlau entryw ph.
    unfold bsb, stack_image_size.
    exact (length_entry_stack_image_launch Sv48 inp mbase ph entryw sp brk0 rdraw Hlau).
  Qed.

  Lemma length_bsb_sum : Z.of_nat (length bsb) = CHEAD + W + LSTR + 8.
  Proof.
    pose proof pad_eq. rewrite length_bsb_eq. unfold stack_image_size. fold utop usp. lia.
  Qed.

  Lemma bsb_nw : usp + Z.of_nat (length bsb) < 2 ^ 64.
  Proof.
    unfold usp, bsb.
    exact (entry_stack_image_no_wrap Sv48 inp mbase ph entryw sp brk0 rdraw Hlau).
  Qed.

  Lemma bsb_len_hi : Z.of_nat (length bsb) <= 2101782.
  Proof. unfold bsb. exact (bsb_bound Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau). Qed.

  Lemma usp_fit : usp + Z.of_nat (length bsb) <= 2 ^ 47.
  Proof using G Hlau L0 L1 LSTR RZ STR0 argc entryw envc ph utop.
    rewrite length_bsb_eq. unfold stack_image_size. fold utop usp.
    pose proof (entry_page_top_within_window Sv48 inp mbase sp brk0 rdraw Hlau) as H.
    unfold entry_page_top, va_stack_top, sp_window_hi in H. fold top utop in H. lia.
  Qed.

  Lemma bsb_ge : 8 * argc + 8 * envc + 482 <= Z.of_nat (length bsb).
  Proof using G Hfit Hlau Hva L0 L1 LSTR RZ STR0 entryw ph utop.
    pose proof length_bsb_sum. pose proof chead_eq. pose proof lstr_lo. pose proof pad_range.
    pose proof gap_range. pose proof RZ_range. lia.
  Qed.

  Lemma str0_hi : STR0 + LSTR + 8 = utop.
  Proof. unfold STR0. pose proof pad_eq. lia. Qed.


  Lemma brk_range : img_hi A <= bv_unsigned brk0 <= img_hi A + BRK_ASLR /\ bv_unsigned brk0 mod 4096 = 0.
  Proof using G Hbrk IMG L0 L1 LSTR RZ STR0 apc argc envc utop.
    destruct Hbrk as (H1 & H2 & H3). unfold brk_aslr_max in H2. unfold page_size in H3.
    rewrite (if_top _ _ _ IMG) in H1, H2. unfold BRK_ASLR. lia.
  Qed.

  Lemma usp_hi : usp + 192 <= 2 ^ 47.
  Proof using G Hfit Hlau Hva Hve L0 L1 LSTR RZ STR0 argc bsb envc utop. pose proof usp_fit. pose proof bsb_ge. pose proof len_av. pose proof len_ev. lia. Qed.

  Lemma uE0 :
    uE E0 (EVar V_S1) = usp / 32768 /\ uE E0 (EVar V_S2) = (usp mod 32768) / 16
    /\ uE E0 (EVar V_ARGC) = argc /\ uE E0 (EVar V_ENVC) = envc /\ uE E0 (EVar V_L0) = L0
    /\ uE E0 (EVar V_W) = W /\ uE E0 (EVar V_BRK) = bv_unsigned brk0 / 4096
    /\ uE E0 (EVar V_G) = G.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof gap_range.
    pose proof (u64_range brk0) as [B1 B2].
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. }
    unfold uE. cbn [edenot E0 ev nth vals0 V_S1 V_S2 V_ARGC V_ENVC V_L0 V_W V_BRK V_G].
    rewrite !u64_lit by lia. repeat split; reflexivity.
  Qed.

  Lemma uE0_envc : uE E0 (EVar V_ENVC) = envc.
  Proof. destruct uE0 as (_ & _ & _ & H & _). exact H. Qed.

  Lemma L1_range : 0 <= L1 <= 131071.
  Proof using G Hva L0 LSTR RZ STR0 apc argc envc utop.
    unfold L1. destruct (Nat.lt_ge_cases 1 (length argv)) as [Hl|Hl].
    - pose proof (valid_argv_str_len argv 1 Hva Hl). lia.
    - rewrite nth_overflow by lia. cbn. lia.
  Qed.

  Lemma uE0_L1 : uE E0 (EVar V_L1) = L1.
  Proof using Hva apc. pose proof L1_range. unfold uE. cbn [edenot E0 ev nth vals0 V_L1]. rewrite u64_lit by lia. reflexivity. Qed.

  Lemma uE0_uid : uE E0 (EVar V_UID) = bv_unsigned uid.
  Proof using . reflexivity. Qed.

  Lemma edenot_hw : hw = edenot E0 (EVar V_HW).
  Proof. reflexivity. Qed.
  Lemma uE0_hw : uE E0 (EVar V_HW) = bv_unsigned hw.
  Proof. reflexivity. Qed.
  Lemma hw_range : 0 <= bv_unsigned hw <= 0x3FFFFF.
  Proof. destruct Hhw as [Hx | Hx]; rewrite Hx; split; vm_compute; intros Hc; discriminate Hc. Qed.

  Lemma u_e_sp0 : uE E0 e_sp0 = usp.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _).
    unfold e_sp0, eadd, escale, uE in *. rewrite mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma edenot_e_sp0 : edenot E0 e_sp0 = sp.
  Proof using Hfit Hlau Hsp Hva Hve bsb. apply bv_eq. exact u_e_sp0. Qed.

  Lemma argH0_high2 : forall E M a, SINV0 E M -> argH0 E a = true -> uE E e_sp0 <= bv_unsigned a.
  Proof.
    intros E M a [HE _] H.
    assert (U : uE E e_sp0 = uE E0 e_sp0).
    { unfold e_sp0, eadd, escale, uE. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit. cbn [edenot].
      rewrite !HE by (unfold NX0, V_S1, V_S2; lia). reflexivity. }
    rewrite U, u_e_sp0. unfold argH0 in H. pose proof (valid_argv_len argv Hva).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0, CHEAD, W in H |- *; lia.
  Qed.

  Lemma u_sp8 : uE E0 (eadd (escale 4096 (EVar V_S1)) (escale 2 (EVar V_S2))) = usp / 8.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_al. destruct uE0 as (U1 & U2 & _).
    unfold eadd, escale, uE in *. rewrite mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite u_add64, !u_mul64, !u64_lit by lia. rewrite U1, U2.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_envp : uE E0 e_envp = usp + 8 * argc + 16.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. destruct uE0 as (_ & _ & U3 & _).
    pose proof u_e_sp0 as US. unfold e_envp, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite US, U3.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_auxv : uE E0 e_auxv = usp + 8 * argc + 8 * envc + 24.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. destruct uE0 as (_ & _ & _ & U4 & _).
    pose proof u_e_envp as UE. unfold e_auxv, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UE, U4.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_atrandom : uE E0 (e_atrandom RZ) = usp + CHEAD - 16.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof gap_range. pose proof chead_eq. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & _ & _ & U8).
    pose proof u_e_auxv as UA. unfold e_atrandom, eadd, eaddz, escale, uE, AUXSZ in *.
    rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UA, U8. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str0 : uE E0 (e_str0 RZ) = STR0.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof chead_eq. pose proof gap_range. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & U6 & _).
    pose proof u_e_atrandom as UA. unfold e_str0, eadd, eaddz, uE, STR0 in *.
    rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64, !u64_lit by lia. rewrite UA, U6. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str1 : uE E0 (e_str1 RZ) = STR0 + L0 + 1.
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof chead_eq. pose proof gap_range. pose proof bsb_ge. pose proof RZ_range.
    pose proof length_bsb_sum. pose proof lstr_hi.
    destruct uE0 as (_ & _ & _ & _ & U5 & _).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    pose proof u_e_str0 as US. unfold e_str1, eadd, eaddz, uE, STR0 in *. rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64, !u64_lit by lia. rewrite US, U5. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_atr8 : uE E0 e_atr8 = usp / 8 + argc + envc + G.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+3kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001DS1!s-$`S11g002>S12Q!s%|g002cS13Q!s%Lg003HS14O1O1S15O1!s$/S16O1S17!s8/8!sI1!s$US19p,3uspO2g003mQ!v?$5AS1:!s>%Q11!uS73Q!tt';O1S1<O1S1=O1S1>!s~'?!sx$5^S1@!sj'!sX&A!s6$!uo/!sB,BO1S1CO1S1DO1S1EO1S1FO2S1G!su$6;g007OS1HQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&IO1S1JO1S1K!s7%L!s,%M!s,%NO1S1OO2!tL$7jQ!tG$g009>S1Pp,4envcO2S1Q!tJ%env!tJ%MO1S1R!s^&9\!s^%Q1Pp,1G!tw&1G!u7'!sM&;3Q1Hg00<DS1Sg00<^S1Tg00=<S1Ug00>PS1Vg00?`S1Wg00A5S1XO1!sb$BES1Y!wx=N!uD%Z!wc'[O1S1\O2S1]O3S1^!tn$SQ1TQ1UQ1VQ!t-$BbS1_O1O2Q1Yg00D2S1`!t1'!sb$a!t9$KO1S1bO2S1cO3S1d!sr8DRS1eO1O2!ws'3S1f!sP8EdS1g!sP&!v|$3S1h!sP8G6!sM%2L0O3S1i!sK8HF!sK%1WO3S1j!sJ8IU!u\,JfS1kg00KPS1lQ1LO1S1mp,4brk0O2S1n!uj$ZO1S1oO2S1pO3S1q!sz5KnS1r!tI&GO3S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!ti$^Q1y!ss/g00M=O2Q1:!s%'!xT/!zv$zO2S1{!{k+!zS+!z%%S1|O3S1}f0!t''HQ1dQ1xQ!s:%!s1%HQ1fQ1w!s:&!s1%HQ1hQ1v!s:&!s1%HQ1iQ1u!s:&!s1%HQ1jQ1t!s:&!s1%HQ1qQ1s!s:&qQ1sg00NO!uP2Obg00Q2S1~Q1oQ1WQ!{5%Q1~Q1A!s6$!z=$O2O2Q1{O3g00RDS20g00RbS21Q1mO1S22g00SES23g00SmS24g00TYS25!t4%UnS26Q!s<$WBS27g00XUS28g00YAS29Q1oO1S2:!tO+3S2;Q27Q28Q29Q1AO1S2<!t]+3S2=O3S2>O2S2?Q!t4$Q!t/$!sI$eO1!s4-gO1!s-$r!s_%@O3S2AO2S2BO3Q22!v-'kQ1mf0O2S2CQ1|O3i201bpB0120Q20Q22Q23Q24!t;';O2S2D!s4'=O2S2EO3S2F!sy2!s\%f0Q2BO3O2!t%$!s|<!u3&O2S2G!t%'@O2S2H!ty4!s^'Ff0!s~I!~-$S2I!s9-!|&$S2JO3S2K!t-;!s/'G!t7$!t97g00ZVS2L!s\$8!u-':O2S2M!t<-!yn$S2NO4S2O!t<:!vJ'!vi$P!tI+Q2KO3S2Q!u`:!tH2<O2S2R!tH-!{$$S2SO4S2T!tH>Q2Of0O3S2UQ!t::g00[@S2VQ1mQ1oO2S2W!sv@!th&f0Q2NO4Q2TO3S2X!t+;Q!t#&!z\$Y!t#GQ2W!t$$S2Z!t;0SO4O3S2[!t891TQ1`Q1:!t#1!sh,Q2Y!si$S2\O3S2]O2S2^!sS'QO2S2_O2Q1@Q!#?,%LO1S2`O2S2aO2!t+$SQ1Tf0!|V&11z!tJ$1S2b!tM7ZO2S2c!s4'\O2S2dO2Q2aO2S2e!sv+!s[%f0Q!tL$!t9%!uM'1!s~7GO2S2f!s4'KO2S2g!s`+!s{0Q2ef0!s{IIO2S2h!s4'JO2S2i!t{+j!s~5!s/'f!t/+!t6>g00[fS2k!t,'WO2S2l!s4'NO2S2mO2S2n!t>&o!t>3!vA+!v_,p!tP+Q2j!s<+q!ud?!tO,YO2S2r!s4'SO2S2sO2S2t!sm&u!tO8Q2o!ud+S2vQ!t<?!u99!tT%f0Q2m!sa'2u!sx+w!sx@A!sx>Q1o!sy$S2x!sr&y!t9,s!wg1S2z!t68g00\CS2{!}g$?!}\,2CQ1{!|u'f0Q2Fg00\_S2|Q1V!|p$;Q2=O4S2}O6!~81FO!#<K$Q!s|&D!~Z4P!sH&!t+,Og00^?S2~!t+$8Q!#<',4S30!t13!#56%Q2E!~o%!t<-E!t<4U!t<4TQ!t7,!#<v+4S31!t7<T!t74M!t74X!t74Wg00_^S32Q1V!#6a$33!t19Z!t17R!t14[!t14YQ!t+&AO2S34!t++2^!sq+!s4&!#4x,!sh'1S35f0Q2eg00a=S36!tW$\O2S37!sp,e!sp0c!zP,2p!sq-f0Q2og00bYS3!#7q&2S39!uf,!|\&!~-,!s~0d!s~-v!s~2uQ3!#7n&2S3:!sy6uO2S3;!{Q%3<!t#0l!t#-w!t#11og00d5S3=!s1%eES3>!sU$:Q!#Qf&p,5CHEAD!#Ij%2S3?O!w\&p,4STR0Q3?O3S3@eS3AQ3@Q!si$g00e_S3Bg00f?p,4rseqp,2spp,3top!#H+$v!#H&$pp,6execfnO6S3CO1S3D!t2,1WQ3DO3S3EeS3FQ3E!t/%Q!t&$gA!sp;3S3GO1S3H!t|-LSTRQ3HO3S3IeS3JQ3I!ss/hI!tw+!sz/O3S3KO1S3L!sq,!v2%Q3LO3S3MeS3NQ3M!sr/iMS3Og00j0!ss22S3Pg00k0S3QQ3Qg00kOS3RO1O1S3!xN$TO1S3U!uw-GQ3UO3S3VeS3WQ3V!t6/knS3XQ21Q1lQ1J!sl%Yg00lNS3Zg00ljS3[Q3YO1S3\Q3QQ3R!#U7&vg00mJS3]!sE&^O4O2S3_O1S3`!tM,2L1Q3`O3S3aeS3bQ3a!tN+Q3XQ3YQ3ZQ3\Q3R!s}&Q!sp'cO1S3d!sp/0Q3dO3S3eeS3fQ3e!sp1\!vB-gO1S3h!x&-envcQ3hO3S3ieS3jQ3i!sd5argvO2S3kO1S3l!sd-argcQ3lO3S3meS3nQ3m!sd&1kQ1m!zS%O2S3o!s[-utopQ3oO3S3peS3qQ3p!s[12s!sZ$r!sZ,3uspQ3rO3S3seS3tQ3s!{v+mjS3u!yx&!#NU$!v5&RZQ!s?/3S3veS3wQ3vg00o<Q3V!xy-1`!ug$PO1S3x!#5M%yO3S3zg00o!#4L$!~N&O1Q1Tf0i221x!~R$2!s>-!tb$10!#Tl%f1f0O3O1i231y!sR$!#3+$2p,1G!zA%>!tP&O2Q3U!t#$!sz&3yO1g010fg011KS3{!tR'!wa%B!sR/!s]/{!x-+f0O1O2!s>'TQ3yg011j!sI$!s%$!sw,O!sz&3BQ1`g012PQ3PQ3x!sr'xO2Q3SQ1A!wp'AO2OBO<O<f7O4S3|Q3zg0133S3}Q!{R%~!#\8$Q3`O2S40g013XS41p,3apcO1!sD%g014;!s9'O2S42Q3}Q3CO1S43!sg'DO2S44!s?$cO1S45!s?'dO2S46!s?$kO1S47!s?'lO2S48!s?$GO1S49!s?'HO2S4:!s?$gO1S4;!s?'hO2S4<!s?$KO1S4=!s?'LO2S4>!s?$PO1S4?!s?'xO2S4@g014YS4AQ!#Cv&4B!sG&2tO2!s1'!s?$C!s4'uO2S4DpB1000!s+%S4EQ4A!#]K-4F!#_o&!#c|$S4G!se&!sE%!#`6%Q1!t%$I!ss1Jg015JS4KQ1n!#>_$4L!sV'n!td+!s?%M!s4'pO2!sl1NQ4AQ!#;D%!uk';O2Q!u?+3<O2S4O!s\/Q4K!u<'zO2S4PQ!u-,z!tH,{!t:3Q!s_-!uV$RQ4GQ!u\,]!sW3Sg016;S4!#FK$FO2S4Ug016cS4V!sX$AO2S4W!sf'FO2Q!s?&G!sq3X!sK'!sY$Yg017?S4Zg017[S4[!t/%f1O3pB0000i242Ha!|d$4S4\Q4YQ4Z!si'!t'/!sF$]!vc$xQ1Af8O3S4^Q4Y!v]'yO2S4_!tU'`Q!uC%2!|>$aQ!u3+2`!u3+!y_%b!u61c!tQ&!ty%2`!ty,!ts'd!sH'C!tk1eQ4KQ1aQ1bO2S4fQ4I!u>'!s7$g!s4'c!vQ3hQ4AQ!#My%!tt'n!y1/2!yr$i!s\/g018?S4j!t?,kg018`S4l!#6'$Q1bQ1PO3S4mO1!s9'aQ1:Q2k!sB$cO2Q1`!sf,nO2O3!ta'og0199S4p!sF%Q3>g019`g01:!y4$q!xn'bO2eO3S4r!#ic'Q4!u2$VQ4n!t$&sO2S4tg01:lS4ug01;HS4v!tH,weS4xQ4wQ4j!zt0yQ!uC,\!uC&z!uC'!sP'!uF%\!{;$!}v$!u;,{Q4p!sw+Q!u&,\!u&&|Q1HQ4I!s=$a!s=$O2S4}Q4uQ4v!tX0~eS50Q4~!tp-zO2S51!tp-z!tp%52!tp9z!}^$Q!#jk+!sg$3!t~-54!t~-z!t~-z!t~%55!w&,53!w&%53!sE$O2S56!u-1!t,$7eS58Q57Q4j!#4k'59!u'-o!u'$!y7,n!t}'oQ1p!y7&!s^':!tz/;Q4p!sA%!tw-o!tw&<!tw-:!tw&:!sE$O2S5=!tw%!t#,>eS5?Q5>Q4j!{m+!tq+2a!vv&@O1S5A!s<'!tw'2aQ1Y!s\'O2!|9$!tt'Q4p!s@%!tq$beS5BO3!xb$iQ4VQ2o!s['!t^%!#X3&5CeQ5CQ4jQ!#@J&5D!vQ-A!vQ13x!vQ'AQ1Y!sY'O2Q3y!vN/EQ4p!sC%!t[$W!vF$F!t[$_Q4VQ3y!s^&S5G!t^&!tL+HeS5IQ5H!v>$!#;_%5JQ!v',t!v'1t!v'+u!tQ/K!v-$tQ2aQ5BO3S5L!tM$D!v&$u!sZ&S5M!v,'!t8'NeS5OQ5N!v0$!#:_%!tJ+3;!tJ0!sF&O2Q3<!wO1!s@$Q!wH+O!uk$<!wH1!#P'&5PeQ5PQ3]g01<[S5QO1Q3[Q5QO1g01=GS5RQ1T!s3%eS5S!s3'>CS5Tg01>gS5U!s;'?RS5Vg01@1S5WQ5Wg01@QS5Xg01A1S5YQ!sQ&Q5VQ!sG$Q!sB%US5Z!#EV$B@S5[!xj$PO2S5\g01BcS5]Q!s<&!{'$^O4g01CJS5_O7Q!s}9Q!sx$Q5^g01CjS5`g01DQS5a!s<$!ss%!x`$bQ1mO3S5cO4Q5_O7O7g01E4!sz,XO2S5dg01EVf0f2!#7F$FHS5eg01FhS5f!#I1$!s6$GHf0f2O2Q5fO3dg01H4!uD%f1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!x0$M!~T$!|R'S5hf0i287__arith!sO$8Q5heS5ii293H27!s:$9i2:3H26!s3$:i2;3H25!s3$;i2<3H24!s3$<i2=3H23!s3$=i2>3H22!s3$>i2?3H21!s3$?i2@3H20!s3$@i2A3H19!s3$Ai2B3H18!s3$Bi2C3H1!tP%Ci2D3H1!tP%Di2E3H1!tP%Ei2F3H1!tP%Fi2G3H1!tP%Gi2H3H1!tP%Hi2I3H1!tP%Ii2J3H1!tP%Ji2K2H!tO%Ki2L2H!tN%Li2M2H!tM%Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q7__sat!t#&Qi2R!s7&!tE%Ri2S!s7&!tc%Si2T!s7&!u%%Ti2U!s7&!s{%Ui2V!s7&!t@%Vi2W!s7&!t]%Wi2X!s7&!tz%Xi2Y!s7&!u?%Yi2Z!s7&!u\%Zi2[!s7%!wK&[i2\!s7&!tx%\i2]!s7&!tx%]i2^5cstr!t2%^i2_!s5$!tR%_i2`!s5$!tr%`i2a!s5$!u:%ai2b!s5$!uZ%bi2c!s5$!t$%ci2d!s5$!tH%di2e!s5$!th%ei2f4cstr!s4$fi2g6heq_G!sD%gi2h!s6$RZ!s6$hi2i7heq_us!{k%ii2j8!s7$to!s8%ji2k!s8$argc!s8$ki2l!s8$env!s8%li2m!s}$L!t5%mi2n!s6%!tr%ni2o5!tU$!s5$oi2p9heq_CHEAD!s9$pi2q!sz$LSTR!s8$qi2r!sZ$W!s5$ri2s!sG$STR!t3%sO2!#_e2y!#M?$5j!#6`%k!#_e/r!sP$!#9C$z!#_e1AQ3=!s+$!#^v$!#]s$!#]+$!#\>$!#[4$!#Yj$!#X~$!#XF$!#Wf$!#W7$!#Vb$wQ3vQ3|Q3zQ3~Q40Q!#Qw,42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ!#jn%!#GH&x!#GV/yO2S5l!#GV-Q4BQ4EQ4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4AQ!vK&!#@X&j!t1/5kO2S5m!t11aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ!#Fa%yQ4{Q4|Q4}Q!#E%$51Q54Q55Q56Q!#C3$59Q5;Q5<Q5=Q!#AO+x!#<h12x!#>40x!#>4'y!#A91x!#<h-5lQ4V!x~$!#A2/!#n\%5neQ5nQ5JQ5KQ5LQ5MQ!#>:'!v,'!tP+5j!tP0!sF&O2!v;$!tP/!s@$!tP,mQ4VQ5k!tP1!zX+oeQ5oQ5DQ5EQ5FQ5GQ!#A3$3]Q!#>G-Q!#>B%Q!#>=%Q5T!#<a8!#<x?\Q5]Q5b!#<U%!sSBbQ5`Q!#=&,Q5dQ5g!}$$!#4[$!#4p$!#;e$YQ4VQ1A!#;e'pf!}R%8Q5peS5q!s3$!#6B$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#3&$E!s+$F!s+$!#3O$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#3l$S!s+$T!s+$U!s+$V!s+$!#3{$X!s+$Y!s+$!#6/$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#5v$d!s+$e!s+$!#?e$!vo%!#?#$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#78$!vt%!#8/$!#5[7!#w:%A!#vz+S5r!#oP0!#wz$]!#5h+!#wz6!#}S+!se+S5s!#xt9!#6b$m!sx,5s!#6b1]fT!tz2!#y3'1]O2S5!#HZ&uQ!t}9c!t}95u!uh+!#~L2S5v!t}@s!t}-!#rI11cfQ!t}2!t7-Q1cO2S5w!t4&xO2S5!#3t$S5z!u'-!$BS'!u/15z!s/%f0!#~|+O!#|i9!$Ar'!si9!t0+!sv'i!sv1!s}=1G!szH!tN&!vy3!s~;!snC!$<j%5{!vL&|O2S5}!s3&~O2S60Q!$-O'5y!tq-:f0Q5~!tA75t!sM/!sP&xO2S61!sX;w!sX2Q5tf0O2S62!sX5!yB$5zQ35f0Q5yg01HSS63Q!x`$!#>q~!#>qT!#>8-!#>2$!#>>$!#>8-!#b;&6O3S64Q4`!#=j6AQ!{6'6!#jZ&5yO2S66!#>],zO2S67!#>]-S68!sb$!|#&6!#jd&5wO2S6:!sb-!we$;!sb1<!sb$!~e&6!#jn&5tO2S6>!sb-uO2S6?!sb1@!#?\5!#@$5j!t-,A!#={,!#V[0!sI+BO2!t<$!#V^'6CQ4p!sF%!#V^$6DQ1HQ6?Q4VQ5!#V^$S6EO2S6F!#>2&!ss'GeS6HQ6G!tS$!v?'I!tS-w!tS1!sI'JO2!vM$!tS,K!tS$w!tS,L!tS$;!tS$!#@s%6MO2S6N!tS'!ss'OeS6PQ6O!#BpJ!xt+Q!tw-y!tw1!sI'RO2!y&$!tw,S!tw$y!tw,T!tw$7!tw$z!s]$O2S6U!tt'!sp'VeS6WQ6V!#AX4p-0p-!#3n$!s%9g01I6S6XQ5Qg01IVS6Yg01JBS6!#X7%JkS6[Q1TQ3Q!s%CSO1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO2S6gQ!t?$Q!t:%6cO2S6h!s4&3RO2S6iO3O3g01KTS6jQ!tm'L@S6k!s1&iS6!$+b$AO2S6mQ6iO3!s}0!ty+6fO1S6nO1O1S6oO2!su+MRS6p!s1%N;S6q!s1&\S6r!$Sg%S6s!ts'nO2S6tO3S6u!t5'gQ!se$Q!sK,dO2S6vO3S6wO3!s$%g01O:S6xO2O2Q!wA$Q6Y!sh'tQ6gO3!s7-i!sp'_O2S6y!sB0g!sB'eO2S6z!s^9`O2S6{O3Q!vU'Q!vP$Q!vK&!$X-C!s%~!s%F[O1!s$~!xo$|O1S6}O1S6~!s;&2S70!yJ'SO2S71!y`,!vZ$70!yt0!xb%q!s+$r!$-M$2S72!z5,6oO1S73O2S74!s]272Q6t!s:,g!sz1sQ!xE%!s:2hO3S75!s='y!x@1zO2S76!xm']O2S77!z:'!s$,Q!z?%!s$%!#M`&!s?$!#e,+OfS78!ts$!s+:!#N/%f9g01PDS79Q1Tf9O2S7:O4f9!sF'!s2$!sX14!sn'!sY$6O2S7;!sW/O4O4f2!t53!s625!sk07O2S7<!sk3O4f1!smB3!sF:!s}%8O2S7=!s}5O4Q!#h5+PbS7>!#P78!#Q:Zg01QFS7?Q1T!{p$!#4,$7@!#QOG7@!#QO1S7Ag01QiS7BQ5WO1Q!t}:!s=9g01RKS7C!uAVcg01RoS7DQ5\!t\'6S7EQ!tW'!se?g01SVS7F!sp$bQ!v',5!v'%GO3S7HQ7Dg01T9S7I!ur$!sU%c!sU'>O2S7JO3S7KQ7@O3!tT'8Q!v&B!#V=\!tH&4O2S7L!wwIL!#VH2!woXQ!vwJ!vC'^!ty'<O2S7MO3S7NQ7DQ!vh9EO2S7OO3S7PQ7L!vh~!vh42Q1D!xa%Q!tC&S7Rg01T\S7S!sk7f;O6!vc]!{OW!#qb$bO2S7TQ!{U3U!w\J!ud+2Q1CO1S7V!ul%W!w[37TQ!{d%XQ7Q!wPe!vc:<O6S7Y!u&BW!zx$!uu%\O2S7Z!{'d!wFV7Z!w;4[!w;P5O2S7\!w-4ZQ!{}%]Q7W!w-N!wE;!{XFW!{H+^!x<D!suFT!#4-&!v'H!s[&G!u_+!ua~Q7!wt'S7_!uag!z7'S7`!udPM!s^+a!ug^!u:E!te-7^!t8G!zvA!ze%\!}2'?O2S7bO3Q5]Q!#~~%bQ1lQ1EO1O3S7c!xw3!w0X!t:%9O2S7d!x20!w8,!#8;\!uH%LQ7@O3S7e!t$'!u}Ae!#<$1O8O8S7fO8!s$7!#kg:i2t4__x1pB012ti2u4__x!$Hi$ui2v4__x!#]x$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$yi2z4__x7!s4$zi2{4__x8!s4${i2|4__x9!s4$|i2}4__p!tL%}i2~4__p!tL%~!#TrC!$5p'f1O2Q4Vf1!#V%%Q5@g01U@S7g!#Va%7h!#W;%!#f~$6O2!#WB'f:O2f!$92,!s|,2O2S7iQ4Vf!#cR'!sn0of7!sn/;O2S7jf4!sq7:O2f=O2Q4mQ!tb,k!sr%f!$2U&1b!sN$!$2K-1Hf@Q4Vf;!$<A%Q4z!sg-!$6F%f:!sg'\f;!t7%!sg,!tM$=O2S7mQ!$An&f>O2S7n!#^X-!s?&!u:$oQ4HQ!sE'S7p!sH0<O2S7q!$G#'fA!$B`17r!s?$:f=!}O$Q!%'4%Q19f>O2!$:k+1:f=!tV%s!$:t$7s!w'&!su/!s+h12t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~f0Q4IQ4sQ6JQ6BQ4nQ1aQ1cQ1]!$>^%5xQ5uf>f?fAfBfDfEfGfHfLfSfUp+01Zp+01[O!#t4$8Q1HQ66Q4V!#]]&O!#rP%!#uV~!#uV~!#uV~!#uVl3S7t!#q^'5y!$'x-5!$on,61!#r=05tQ63!#fG%!#l0~!#l0v!#k{:69Q6<Q6=Q!#j'I!#g%F6AQ6CQ6DQ6FQ!#i4$6IQ6KQ6LQ6NQ!#gq%!$$U3!#7o'!#aC+i!#`<9\O2!#\h/y!s/'!#[3$^O2S7uQ71!#[&/!s~'j!sS1\O2S7v!#\J277O3S7w!s=&71!#^0&6!tF$S7x!t%-!#[}-S7y!$&f'!#[i63!#YE%2O2!#Z153!sZ;!#Z#,3O2S7zf3!#Z#-S7{!s71O!#Z4'!#LpQ!#QBL!%>i'BO1S7|O1S7}!#Nd$~!#Dv&80!#@BA~Q5`!#F-+O7S81!#ELZ!#LTP;O2S82!#LT6LO3S83Q7~!#LT~!#LT'82!vJ+4!#G]M80O8S85!#G`g82Q!#GU&!#GBh!#G7$!uP-6!#G:f!#ZG'!wg$7!#G:G87!#G:68!#G&A!#Fz$!#Fr$!#Fj$Q!#E:-!#D2&!$W|%89Q!#BX'3!#BX+2O2!#D&00Q1Pf3O2!#Ab+6O2S8:!#@+-!#Ab%4!#Ab35O2S8;!#Ae+!#EF$!s<$<!#Af$8<!#AfJ!#A61S8=f0Q1a!$X+&]fDfEfQp+01Wp+01XO!$Ev$!#@9$>Q4V!#z;&O2S8>!#=6$!#@&~!#@&~!#@&0!#?|~!#?|G!$2Y+:Q5tQ5xO!$~c/5xQ!#@%+2!#@%1wQ63!#}u%!#@%~!#@%}!$+r$!#@/,!#@%$!$Cpj!#?iO!#?lGb!#?l%S8?!#>f&!#?-&7uQ!#st&!#?d:y!sQ,!#?b2vO3Q!#?H;!#?E7!#>o04!s6:!#?#$4O2f4!#si14!sn@7z!sW1f2!s40!$D`'!#?\~!#?\%2Q!#?L%8!#r`&S8A!#8TA@!#?L3B!#;#C!#gF9^!#;AAW!t9$!#bJ&!#fx\!#jGI8@!#j/6LO3S8C!#f#g!#?|PAO8S8DO8S8E!s]C!#>Snb!ui&F!#>SHF!#>S3S8GO!#>SS!#^7$Q!#39-89!#[&+4O2S8HQ4Vf4Q1b!#[u$!#[%&5!#[%+3O2f6!#>f,8H!#>_+7O2S8!${y/Q!#>C2A!#>C$J!#>C%J!#>CY!#XS$f0!#Wu$!#>I&cf>fAfBfMp+01UO!#W9$!#>F$:Q4V!$8-&O2S8K!#;X$!#>4~!#>4t!#>-~!#>-WwO2S8L!#>1$!#=[~!#=[~!#=[24AQ!$H8&8!%'J&5}!$[7/~O2S8N!z`/S8O!s_$!$H~%8P!sQ'{!s_0|O2S8Q!s_1R!#WlY4j!tv,S!$?],}!$?]0!sI'TO!$I&$!$?]'8UQ4p!sF%!$?]$8VQ1HQ8N!|8$~!|8+W!$?]&!sp'XeS8YQ8X!tP$!ug'Z!tP-{!tP1!sI'[O2!ux$!tP,\!tP${!tP,]!tP$Q!tP$|!tP+^!tP'!sp'_eS8`Q8_!#Ak5!$AA6!#5I/!s%A!$=,2!$7='h!#A&3uO3Q!$@+$!$<R=6!#>:%a!#BV%b!#Az&4!sV'u!t94!#Zb&!#[5%!uh$c!#C,,vO!$7w6!u14!$9''g!#\e'!$91'7u!u16!tk+!$:]'73O1S8dO2S8e!sB't!s/'z!s/'v!t~1bO2S8f!tT38c!$:m5{O3S8gQ!$:E4!uJ'!#DtH!#D86>!#Dj%>O2S8hO4f>!#E%/:O2S8if>!#DE/!#E\28!sY0<O2S8j!sY1!$:J,!tM4!sa-;O2S8k!t<26!#Ei1!uN<:!s_/!s205!s2-!$:k27!t`@=O2S8l!uC3!#_m~!#_m'2Q12Q7|O1S8m!|'%n!#A=HnQ5`!$ew+!#[:E!#G9^!$78~!$781!#]k'\O3!#GD,K!#G6P!#dMf!$?Q$8o!wVIo!vF~!vF<!t{&BO2S8p!v@$!vQ-PQ8o!#Jad7a!#J?+D!#c8a!w$3K!w$%q!w$'!t&_!$4c$!|L,!sr_!#h%$!tfj!{7%7!#L\,@O3O3S8r!wr$!v'%IO2S8s!t>K!$:\O@O6!udD!%1%+RO2S8t!#3\b!xtA!t8%!&'3&S8uQ5]Q8p!|vIp!t{-OO2S8v!t{M!wn@!$1~$M!wJ3!xKGr!|x$!}1-!s+-8sQ8pO3Q82O3Q7\!}G-!s$;!#QzR!s+$!%U9$!%Tk$!%qZ${!s+$|i305__x10pB0130i31!s5$1!s5$1i32!s5$2!s5$2i33!s5$3!s5$3i34!s5$4!s5$!$2J$}!#DqP!#SW'9O2S8wQ4Vf9!%=_&1HQ7qQ4Vf!%:L'!$0`'1:f8f9!$0_-@O2f>!$0\65!$2M$5!sj79f@!sj/AO2f7!sj-7rQ7n!#U'%=f@O3S8xQ8x!#O<+!#ko$9O2!#T\%:O2O2f<O3Q1HfHQ10f?!|A$!$/2+!{<%f?O2!sD&O!sD%0Q19fCO!%iH'!$1\'of=!t,+>!t,$!sb$!&,w%f@!u'$BO2fC!u/,!s+n!$/uY3!sb$31!s+$2!s+$3!s+$4!sJ$}f0Q1QQ8[Q8TQ5|Q1aQ3yQ3h!#WA$!%\D$!$r8%!$rL%{Q5~!$0V$f2f8f9f;f<fQfTf[f`fh!#o5+p+01ZO!#VY$8!vk,8L!$q9+!#o:~!#o:~!#o:~!#o:Yi352U9pB2135!s+/Q5x!#nn~!#nn~!#nn=5Q68!$/w0!#nzj!$/wE6QQ6SQ6TQ6UQ!$o-ZQ1!#o^9!#oH+7!#Q,&yQ7uO!#oH>!#Sl'!#oQ+w!#o=_:!s62!#n]';f:!#PU1:!sm@8i!sI/9Q1Tf5O2!sk1!$dd3!sV+=!t<3!#P~?!se-:!tD$!#Pr+:!t0;<!uF=z!sA3!$1^~!$1^%!$Y4%8y!#?`%S8zQ7Y!#Kh~!yV%F!$_%<!&Ky$<O1S8{O1O2O3Q8yO3S8|!#OHb7^!#G-:=!$^I^!$b-YCO2S8}!#DI/!v$23Q1=!ux%S8~!#RBP!#u]D!s=;!$6'I!$5x7!uE$8!$gge7R!vjBQ!#w3~!#w3@8C!$b-P!#v/D!uaAM!tI$L!#KB2!#u-+!#J>|!#J5$!#IQ%B!$SqITQ1HQ8:f:!$Rd2Af2!#F<$7jf8!#H|08If=!$S;4!$T'/<O2f9!#IZ68!#IZ$8!$RW&!$6q'7!$6q+8O2f:!sc17mQ4Vf=!#wg3<!#wg+8!#H?$!#wg+wQ!$RB+!sS%f9O!%x2$9f;!$Qk-!uf%;O2S90!#wg$90!#wgJ!#Hi~!sb%!$Qf+6EQ6M!$Qf+5xQ5uQ1aQ2s!$Ql+1c!#HC'!$Qi&Up+01O!$Qe$!#G1$8Q!#xw&!$QU~!$QU~!$QU~!$QUmO6Q5u!$Pz~!$Pz~!$Pz=!#H/4!$Q$~!$Q$1!#H/E!#55+!$O,D!s<%{!$5b\!#=U~!#=U38!#=JQ!#:o,!$GVU!$E&3!#3V'!$^=%!$E&&!$Do&!#3V~!#3V~!#3V~!#3VqzQ!$^2$`Q6!#:D$Q63!s1%!#3f~!#3f~!#3f98MQ8O!#3l/8PQ!$,-I!#3&4!#3`F8SQ8UQ8VQ8WQ!$+:$8ZQ8\Q8]Q8^Q!$&z%!#4tE!#UG9!#eGQ!s%=!$%J2!$$g&!s%M8dO1S9!%>0$92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<!s_%=!%DZ&!tQ&98O2S9>!s:17O2S9!#W]&!$,G48fO3Q8g!$%[-!#XA$!uT+!%B}1!&u4-!s%>!&xa@!sb}7O1!s$~!s$32S9@!w/';O2S9AO!%By09@Q9?!s:5!sY&6O2S9BO!%C@9!$1\$Q6hO3!wL7!vJe!sb_6!v<F!s$Y2!#_7'!zM,g01U]g01VI!uw$3Q8{O1S9Cg01Vj!vS,11Q6|!si$14!s9,!uF,3!usL!s%q!t=/!'$jc!s$D2O4O3!#4M89=O1S9DO1S9EO2S9F!~m3!zW&DO2O3S9G!zv076!{2$S9H!s=3!s\&5O2S9I!{T2!sE,4O2S9J!sE6vO3Q6{O3!xd2!sL%i!s/&!tz272Q9>O!%L'3!|\472Q!ta-9J!ug:2O2!}=3sQ8eO3!sm,6z!tp/!tv4!#8S09EO1S9!'&Z$9L!#7N+!tE2K!tE/!vM29!sB-!w959BO3S9M!uN4!sb%3!#8h21O2!t/-g!u@7!$>j1m!uI-R!#5A$N!tz2!$?6+~!#4X$i!sG28a!$Y{$!s:2!%V6$!vU49L!z}%!uJ'G!vS:<!wr7!sB&:O2S9O!sE5!yB46s!#7?-!$A/+!$@~'vQ8c!vE5!vM,!%Qf'!vX39@!v#/9N!t$,8f!sc/3!sg,!#mG09A!s/'O!s/'M!u2072!va/9N!#md'O!#mhQ!#NQ6G!#lx%AO2!$?c$:O4fG!sQ@E!sQ$7!#mM7!s+/8i!sY+C!sY$!$?S,!t1BG!sV$!$A10?O2fG!#nAU!sz'B!sz$!%Td&8j!ss1!t_BF!sc$!sJ'8h!tX3!se2!sM&k!sf+D!sf1l!tK23!tE5!up-@!up7!#oj~!#oj'!$AS%9P!$3'G9P!$ASh!tpM!#<X';O1S9Q!#3W$S9R!t}IR!%JZ,zO2S9S!#jSc!%JZU9S!%JZ1!#pBI!%JL39S!v5'=O2S9TO3Q9R!$CC~!$CC+O!w7H7O!$C3~!$C3A3Q1I!y4%U!s9&7|O2S9V!#smA2Q9QO1S9W!#vo%7O!$CcNA!uY~!uY4JO2S9X!tp$!#y:>!uA,!#t=h!#y/9I!#y/~!#y/&H!u_<9C!uZ%!%WFe8z!uZ;J!uZ~!uZ+NQ7DQ!#}yM!yih8y!vY$!#d9,~!%_\~!%_\/J!#3THJ!#{/~!#{/47~!z&-XQ7J!#g>N!%6_~!t_$!#8\-]!%6Fg!%VP,!%5Jc!#=K5JO1S9Y!#78$!$y[&!t2`9VQ7DQ!#@9+!sr`XQ!$P3+3Q!tv%!t#hU!ts$!ugh7L!sr$T!srK!$QuOK!$QuB9UQ5]Q!$Qj~1TQ!$QZ$9X!~oH9X!t`$!$QO6!%Z-9!s$=!$+[z3!$Og$!$O^$!$OU$4i365__x15!s5$6i37!s5$6!s5$7i38!s5$!tI$38i39!s5$8!s5$9i3:!s5$9!s5$:i3;5__x2!t:%;i3<!s5$!tC%<i3=!s5$!tL%=i3>!s5$!tU%>p!$-J,i3?4__p!s@%?!#jnq1HQ7o!%YG%A!$O'-PfG!$-/$G!&ls%Q52!%Y`'!$~C2zf;O2fI!$-u6BO2S9[Q4VfB!$QT8:!$/d-JO2fD!$0B1:Q4Vf6!sc7:fF!sc/KO2!$1#2!tR%EO2fN!$1]4!$Rv/LO2fG!sc7FO2fQ!$1k4A!sc/MO2S9\fH!sf-!tv/IfJ!sT%9\!%]c1!t2&L!w1%L!$1\3J!$1\+!u;&!sc5JO2S9]Q4VfJ!$2z3B!$2z+FO2fL!sf-9[!%',+N!$1e0Q9]!sf&GfMO3!s2&F!s2-H!s2-E!s2%Hf_Q10fJ!$Uc8!uw$!sD$!$Uc+:fJ!%Cm3KO!%^Q0JfKO2S9^!$3c%^!$3cn!s+}!$VPw36!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>p!$5[,!s8$?!$W:$!$5d$53!$WC%!$5m$6RQ4nQ5|!$5s+3yQ3lQ3hQ1{!%`m&!$W[2!%a#&~Q5z!$W[,!%a1-HfJfKfMfNf]f`fgfkflftp+01`p+01ap+01bp+01cO!#~~$8!xn,6!$9J%!#~+%O2ei3@3H33pB213@i3A3H32!s3$Ai3B3H31!s3$Bi3C3H30!s3$Ci3D3H!$&}$3Di3E3H28!s3$!$&H$!$'>~!$'>~!$'>Ci3F!&j9%!vN%Fi3G!s7&4!s7$!tt%!$'`~!$'`J2if=O6Q2hfJO6Q2ffNO6p!$Y\$2sfQ!s3,mfT!s3'!s+YQ2r!&hA~!&hAZ!&g`E!&PA;!$Z?i!$8X4!&a~%!{Q~!{Q^!&a6~!&a6J2l!yb$o!yb~!yb~!yb~!yb6!w4%!yb~!yb~!yb~!yb,dQ3:O6Q2cQ39O6Q2gQ36Q2IQ2J!sF%_!s6$GQ2K!s6%^Q!'YY$!'[K-]!'iX&36!s3&!sQ$RQ34O6Q2MQ33O6Q2EQ31O6Q2DQ30O6Q2HQ!'_|'!'s%2!s^$B!sF1eO1Q2@!sA%?Q2}O6!'sz/2>Q2A!tT$!'`z+!s9$4O6Q1}!va$35i3H2U!#MO$Hi3I2U!#Mj$If1f0O2n20010!s#$12!s/&pB012Pi3J2U!#NM$J!sR+1!sR;K2U!#O0$K!sREL2U!$x3$L!sREM2U!#NN$M!sREN2U!#OK$N!sREO2U!#P-$O!sR=i3P1!z^$3Pi3Q2H!#=t$Qi3R2H!#AC$Ri3S2H!#AB$Si3T2H!#AA$Ti3U1!|m$3Uo").
Qed.

  Definition R0 : bvmap 5 word := regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp.
  Definition FULL0 : word -> option byte := wrap_mem inp mbase ph entryw sp rdraw.
  Definition model0 : Model :=
    with_vdso (vdso_run_init (ed_vdso rdraw))
      (init_model (segments_reserved segs) brk0 mbase sp lim inp).

  Let cs0 := init_acs_of RZ A.
  Let cs0z := init_acs_of_zero RZ A.   (* carried under the leave-out rule; no user *)
  Let hid0 := hid A argH0 E0 cs0 model0.
  Let Mr0 := Mr A argH0 E0 cs0 model0 FULL0.

  Let VTOP : Z :=
    page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)).
  Let RESX : list (word * word) := vdso_reserved (in_kernel inp) VTOP.

  Lemma model0_facts :
    m_halted model0 = None /\ m_fds model0 = fds_std /\ m_tid model0 = None
    /\ vm_reserved (m_vmmaps model0) = segments_reserved segs ++ RESX /\ vm_maps (m_vmmaps model0) = []
    /\ vm_noaccess (m_vmmaps model0) = [] /\ m_vm_lazy model0 = [] /\ m_vm_materialized model0 = []
    /\ vm_limit (m_vmmaps model0) = lim /\ vm_brk (m_vmmaps model0) = brk0 /\ vm_start_brk (m_vmmaps model0) = brk0
    /\ vm_mmap_base (m_vmmaps model0) = mbase /\ eager_used model0 = 0.
  Proof using . repeat split; reflexivity. Qed.

  Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
  Proof.
    induction l1 as [|iv l1 IH]; intro l2; cbn [app sum_sizes]; [lia|]. rewrite IH. lia.
  Qed.

  Lemma mb_range : mmap_base_min <= bv_unsigned mbase <= mmap_base_max
                   /\ bv_unsigned mbase mod page_size = 0.
  Proof. destruct Hmb as (Y1 & Y2 & Y3). repeat split; assumption. Qed.

  Lemma vtop_range : mmap_base_min - 4095 <= VTOP <= bv_unsigned mbase
                     /\ VTOP mod 4096 = 0.
  Proof.
    pose proof mb_range as ((Y1 & Y2) & Y3). pose proof usp_lo.
    unfold VTOP, page_round_down_Z, page_size, stack_max_size,
           mmap_base_min, mmap_base_max, sp_window_hi, usp in *.
    split; [split|]; lia.
  Qed.

  Lemma resx_eq : RESX = [(Z_to_bv 64 (VTOP - 24576), Z_to_bv 64 16384);
                          (Z_to_bv 64 (VTOP - 24576 + 16384), Z_to_bv 64 8192)].
  Proof.
    pose proof vtop_range as [[T1 T2] T3].
    unfold RESX, vdso_reserved. cbv zeta.
    replace (vdso_len (in_kernel inp)) with 24576 by (vm_compute; reflexivity).
    replace (vdso_vvar_pages * page_size)%Z with 16384 by (vm_compute; reflexivity).
    replace (vdso_text_pages (in_kernel inp) * page_size)%Z with 8192 by (vm_compute; reflexivity).
    replace (VTOP - 24576 <? page_size)%Z with false
      by (symmetry; apply Z.ltb_ge; unfold page_size, mmap_base_min in *; lia).
    reflexivity.
  Qed.

  Lemma resx_len : (length RESX <= 2)%nat.
  Proof. rewrite resx_eq. cbn [length]. lia. Qed.

  Lemma resx_sum : sum_sizes RESX = 24576.
  Proof.
    pose proof vtop_range as [[T1 T2] T3]. pose proof mb_range as ((Y1 & Y2) & Y3).
    rewrite resx_eq. cbn [sum_sizes fst snd].
    rewrite !u64_lit by (unfold mmap_base_min, mmap_base_max, sp_window_hi in *; lia). lia.
  Qed.

  Lemma resx_bytes_lo : 81920 <= resx_bytes A.
  Proof.
    pose proof (if_resx _ _ _ IMG) as [RX1 RX2]. unfold resx_bytes. lia.
  Qed.

  (* their band's low end: at the stack reservation still starts stack_max_size (8 MiB) below sp *)
  Lemma atop0 : alloc_top (m_vmmaps model0) = usp - 8388608.
  Proof using . unfold model0, alloc_top, stack_max_size. reflexivity. Qed.

  Lemma hid0_eq : forall a : word, hid0 a = (argH0 E0 a || negb (APS.in_hull A (bv_unsigned a) || (usp - 8388608 <=? bv_unsigned a)))%bool.
  Proof using fs gid groups mbase net segs stdin.
    intros a. unfold hid0, hid, vis. destruct model0_facts as (_&_&_&_&Hm&Hn&Hl&_). rewrite Hm. cbn [in_ivs existsb andb].
    rewrite atop0. rewrite orb_false_r. reflexivity.
  Qed.

  Lemma Mr0_visible : forall a : word, usp - 8388608 <= bv_unsigned a -> argH0 E0 a = false -> Mr0 a = FULL0 a.
  Proof using hid0.
    intros a Hc Ha. unfold Mr0, Mr, mrestrict. fold hid0. rewrite hid0_eq, Ha.
    replace (usp - 8388608 <=? bv_unsigned a) with true by (symmetry; apply Z.leb_le; exact Hc). rewrite orb_true_r. reflexivity.
  Qed.

  Lemma FULL0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> FULL0 a = Some (Z_to_bv 8 0).
  Proof using Hlau Hlaunch Mr0.
    generalize (eq_refl Mr0); intros _.
    intros a Ha. unfold FULL0, wrap_mem.
    assert (HW : stack_window_lo (in_kernel inp) mbase rdraw
                 <= bv_unsigned sp + stack_window_reach - stack_max_size)
      by exact (stack_window_lo_valid inp sp brk0 mbase rdraw Hlaunch Hlau).
    assert (Hs : stack_to_mem sp bsb a = None).
    { unfold stack_to_mem. replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; unfold usp in Ha; lia). reflexivity. }
    fold bsb. rewrite Hs.
    unfold stack_window_reach, stack_max_size, usp in *.
    replace (Z.leb (stack_window_lo (in_kernel inp) mbase rdraw) (bv_unsigned a)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.ltb (bv_unsigned a) (bv_unsigned sp)) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  Qed.

  Lemma FULL0_low : forall a : word, bv_unsigned a < usp - 8388608 -> FULL0 a = None.
  Proof using Hlau.
    intros a Ha. unfold FULL0, wrap_mem.
    (* Run.stack_window_lo = max (ed_top - stack_max_size) (mbase + guard), and the image
       runs from sp to ed_top (length_bsb_eq), so the window starts at or above sp - 8 MiB: their band's low end *)
    assert (HW : usp - 8388608 <= stack_window_lo (in_kernel inp) mbase rdraw).
    { unfold stack_window_lo. pose proof length_bsb_eq as HL. unfold stack_image_size in HL.
      pose proof (Nat2Z.is_nonneg (length bsb)). unfold stack_max_size, usp, top in *. lia. }
    assert (Hs : stack_to_mem sp bsb a = None).
    { unfold stack_to_mem. replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; unfold usp in Ha; lia). reflexivity. }
    fold bsb. rewrite Hs. unfold stack_max_size, usp in *.
    replace (Z.leb (stack_window_lo (in_kernel inp) mbase rdraw) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  Lemma rdn_Mr0_stack : forall (a : word) n,
    usp <= bv_unsigned a -> bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
    (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n -> argH0 E0 x = false) ->
    rdn segs Mr0 a n = rdn segs (stack_to_mem sp bsb) a n.
  Proof using Hsp hid0.
    intros a n Ha Hn Hvis. pose proof usp_lo. unfold bsb.
    rewrite <- (rdn_wrap_stack_above segs inp mbase ph entryw sp rdraw a n) by (unfold usp in *; lia).
    apply rdn_ext; [exact Hn|]. intros x Hx. apply Mr0_visible; [pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply Hvis; exact Hx].
  Qed.

  Lemma split_u : forall E e b k, split_lit e = (b, k) -> 0 <= k -> k <= uE E e ->
    bv_unsigned (edenot E b) + k = uE E e.
  Proof using Mr0 hid0.
    intros E e b k Hs Hk Hle. unfold uE in *. rewrite (split_lit_denot E e b k Hs) in Hle |- *.
    pose proof (u64_range (edenot E b)) as Rb.
    rewrite Z_to_bv_unsigned in Hle |- *. unfold bv_wrap, bv_modulus in *. change (2 ^ Z.of_N 64) with (2 ^ 64) in *.
    destruct (Z_lt_le_dec (bv_unsigned (edenot E b) + k) (2 ^ 64)).
    - rewrite Z.mod_small by lia. reflexivity.
    - exfalso.
      assert ((bv_unsigned (edenot E b) + k) mod 2 ^ 64 = bv_unsigned (edenot E b) + k - 2 ^ 64).
      { replace (bv_unsigned (edenot E b) + k) with ((bv_unsigned (edenot E b) + k - 2 ^ 64) + 1 * 2 ^ 64) at 1 by lia.
        rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
      lia.
  Qed.

  Lemma adenot_SA : forall E b k, adenot E (SA b k) = Z_to_bv 64 (bv_unsigned (edenot E b) + k).
  Proof using . intros. unfold adenot, v_addi. cbn [a_base a_off]. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

  Lemma argH0_range : forall a : word, argH0 E0 a = true ->
    usp + 8 * argc + 16 <= bv_unsigned a < usp + 8 * argc + 8 * envc + 24
    \/ STR0 <= bv_unsigned a < utop.
  Proof using Hva Hve Mr0 hid0.
    intros a H. unfold argH0 in H.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; [left|right]; lia.
  Qed.

  Lemma not_argH0 : forall a : word,
    (bv_unsigned a < usp + 8 * argc + 16 \/ (usp + 8 * argc + 8 * envc + 24 <= bv_unsigned a < STR0)
     \/ utop <= bv_unsigned a) -> argH0 E0 a = false.
  Proof using Hfit Hlau Hva Hve Mr0.
    generalize (eq_refl Mr0); intros _.
    intros a H. destruct (argH0 E0 a) eqn:Ha; [|reflexivity]. apply argH0_range in Ha.
    pose proof len_av. pose proof len_ev. pose proof chead_eq. pose proof pad_range.
    pose proof gap_range. pose proof str0_hi. pose proof lstr_lo. pose proof RZ_range. unfold STR0 in *. lia.
  Qed.

  Lemma kword_stack : forall b k v (w : word),
    bv_unsigned (edenot E0 b) + k = bv_unsigned w ->
    usp <= bv_unsigned w -> bv_unsigned w + 8 <= usp + Z.of_nat (length bsb) ->
    (forall x : word, bv_unsigned w <= bv_unsigned x < bv_unsigned w + 8 -> argH0 E0 x = false) ->
    rdn segs (stack_to_mem sp bsb) w 8%nat = Some (word_le8 (edenot E0 v)) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof using Hlau Hsp RESX entryw hid0 ph.
    intros b k v w Hw Hlo Hhi Hvis Hrd. pose proof usp_fit. pose proof usp_lo. pose proof (u64_range w).
    cbn [kentry_ok]. split; [lia|].
    assert (Hfl : flat E0 (SA b k) (Z.of_nat 8)) by (unfold flat, estart; cbn [a_base a_off]; change (Z.of_nat 8) with 8; lia).
    split; [exact Hfl|].
    rewrite adenot_SA. cbn [a_base a_off]. rewrite Hw, Z_to_bv_bv_unsigned.
    rewrite rdn_Mr0_stack; [| lia | change (Z.of_nat 8) with 8; lia | exact Hvis].
    rewrite Hrd. rewrite n_to_le_8_spec. reflexivity.
  Qed.

  Lemma spb_eq : split_lit e_sp0 = (e_sp0, 0).
  Proof using . reflexivity. Qed.

  Let AUXW := auxv_words la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn).

  Lemma auxv_word_ok : forall (j : nat) v,
    (j < 2 * auxv_count rseq)%nat ->
    nth j AUXW (Z_to_bv 64 0) = edenot E0 v ->
    kentry_ok segs E0 Mr0 (KWord (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) 8 v).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0 la.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&yFp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g011KS10g01WKS11g01X`S12f1g01Y8S13g00k0S14Q14g00kOS15O1O1S16g01YOS17p,4rseqO1O2S18O2g00<DS19g00RbS1:g00KPS1;g002>S1<Q!s%1g003HS1=!s|%>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg00lNS1EQ1Df2p,4AUXWg00[@S1FQ1Cg009>S1GO2S1HO4g00TYS1Ig00>PS1Jf1O2O3g0000g001DS1Kg001`S1LQ!tf4!s%ng002cS1MQ!s%N!v-&NO1S1OO1S1PO1!s$wS1Qp,3uspO2g01ZNQ!v2$5AS1R!s>%g00e_S1Sg00knS1TQ1:Q1;Q1?!sd%Up,3bsbO2S1VO1S1WO2S1Xg005^S1YQ!vx&!uD&Z!s6$!u]/!sB,[O1S1\O1S1]O1S1^O1S1_O2S1`!yi$6;g007OS1aQ1K!sm$=O1p,4argcO2Q1K!s2&Q!x:3B!t,%b!ug&2S1c!sw$7jQ!sr&Gp,4env!sm+env!sm%bO1O2!v6$[cQ!{7$<^S1dp,5CHEADQ1R!s%+g00[fS1e!s^$!z~$f!tk+S1gQ1eQ!s8$!t6%S1hO2S1i!t{1!v0+!xc$j!wl1kO2Q!t,&!{{$lp,2RZO2!s=&fp,1GO2!{F%1]9!uR-1W!uO&1W!t>'!wE+b!t3-!u`$09\!sa/G!sa'G!w9'!v/&^PQ19Q1dQ1W!uz+!v6'!tA%p,4LSTRO2Q1f!te&_l!t#$Z!sA+g01aA!s:$RQ!v+,M!v2-!{a$m!tt/Q1W!s_$bU!tw-!v%$!tx$2RZ!ty2ck!ty'SQ!#4\-1S1n!tG$L!wA-!}0,oO1S1p!s2%q!w&$Z!w9+!uD$eFS1rg01f^S1sO1g01h0S1tQ11Q1dO2S1uQ!s4'!tO$uf0g01hPS1v!s<%g01i0S1w!s4%f0!s|$iMS1x!s8,O4O3f0!sV'0eES1yQ1uQ!sj'Q!se'!s8+f1f0O4S1zO3Q!sp'Q1z!sq$2i201zpB0120i211e!s1$1!sY$2i221pn2001122000120121120pB2122!u:%Q1rQ1sO1!tO5g01ijS1{O3S1|!tH-!s7$}O4O3S1~eQ1~Q1|!sB$}!s[%k<Q1JQ1sf1f0f2O5!xA%f0!x>$f1g00=!sH&O2S2!s=$!x<%Rg00JfS21Q1CQ1IQ1Jf3O2O2f2O2Q20O3pB1000!s+%g00\CS22Q1dQ20!sf$!t5$2O2S23Q1Kf3f1!t&-Q!s}/5O!sM$4f4!t+$!t#0!vk%f0!{l-3uspQ1gO2S25Q1hO2!~E-oO1S26O1S27O1S28O2S29g01lQO6!ta&!tU$Kf2Q29!t_;4!u^$3O!sJ$3S2:!t`/Q1y!u\$8!sd,}Q28O3!zE%df2!s4$S2;f1!sR&1}O2S2<!sF&3Q1}O3S2=eS2>Q2=!sK%g01mgg01ng!tY%p,5mbaseO2S2?g01oD!s>'2spO2S2@g01oaO2S2AO2S2BO1S2C!tb'p,4VTOPQ2CO3S2DeS2EQ2D!t]'!vf,!#3Z&O2!#3\$S2F!si-STR0Q2FO3S2GeS2HQ2G!si'Sg00f?!~L&!tb$p,3top!#7<$v!#71$pp,6execfnO6S2IO1S2J!t,,1WQ2JO3S2KeS2LQ2K!t&/gA!sp;3S2MO1S2N!tw-LSTRQ2NO3S2OeS2PQ2O!ss/hI!tw+!sz/O3S2QO1S2R!sq,!#9q%2RO3S2SeS2TQ2S!sr/iMS2Ug00j0!ss22S2VQ16O2S2WO1S2X!u`-GQ2XO3S2YeS2ZQ2Y!sw+Q1TQ1UQ1Eg00ljS2[Q1UO1S2\Q14Q15!#<q&vg00mJS2]!sE&^O4O2S2_O1S2`!t6,2L1Q2`O3S2aeS2bQ2a!t75Q2\Q15!s}&Q!sp'cO1S2d!sp/0Q2dO3S2eeS2fQ2e!sp02\!ul-gO1S2hO2S2i!wW+envcQ2hO3S2jeS2kQ2j!sg5argvO2S2lO1S2mO2S2n!sg+argcQ2mO3S2oeS2pQ2o!}/'!{l%3to!tL$q!xu-utopQ2qO3S2reS2sQ2r!s['@O2S2t!sP'3uspQ2@O3S2ueS2vQ2u!}<'0mjS2w!#HC,!v1+RZQ!s?/3S2xeS2yQ2xg00o<S2z!xH$!xa'g00D2S2{Q1SQ2VO1S2|Q1ZO2S2!~\$~g00ocS3!#6'$!#3B%O!#:6$i231xpB0123!s>-!#3'$0HS31!s<%f1f0O3O1i241y!sU$4!s[%S32p,!#?G$!uM%!#?Q%2X!t,$!t$&2}O1g010fS33Q1!tV+!wi%S!sP/!s1/!#5V&1Sf0O1O2!t@'4Q2WQ2}g011jS35!sO$0!s}02U!t$'SQ2{g012PQ2VQ2|!wj'|O2Q16Q1Z!t1'ZO2S36OBO<O<f7O4S37Q2~Q2zQ12fTQ!#L|$16cS38Q1SfTO1!#?/$Q1nO2S39O2S3:Q3!tU+2Q1SQ38g020^S3;fT!s\+!uI'TO1O2S3<Q18Q39Q!u>7g021@S3=!uC,1eg021`S3>!u5&36!#A@-Q1n!t/'nO2OBS3?O<fRO4S3@Q3:g0133S3AQ1VO1S3B!#:E$Q1WO2S3CQ3AQ!~F$3D!s?&2`O2S3EQ3A!#BM13F!sa'!ut$GQ3AfXO1!s;'SfX!uS%Hg013XS3Ip,3apc!sH'g014;!s9'O2S3J!tJ$IO1S3K!tJ'JO2S3L!s?$cO1S3M!s?'dO2S3N!s?$lO1S3O!s?'mO2S3P!s?$MO1S3Q!s?'NO2S3R!s?$gO1S3S!s?'hO2S3T!s?$QO1S3U!s?'RO2S3V!s?$!vI$W!s?'|O2S3Xg022CQ2?Q2AO2S3Yg022eS3ZQ1aQ38!s?'!|I%Q2BQ2?O3O2!#Fd%2AQ2?!sD0AO3O2O2S3[Q2B!}2%6;S3\!yv$_O2S3]Q38!vy$!zf$^!w/'_O2!s?'`O2!#>y-S3_!sK'!sY$`g017?S3ag017[S3b!t&%f1O3pB0000i252Ha!|q$5S3cQ3`Q3!#Hc%!t'1!sF$dg014Y!|_$Zf4O3S3eQ3`!vC'}O2S3f!tW'gg018?Q!#4B&3hg018`!uu&1ZQ1GO3O!#3n%!sL$R!|i%g00BE!s]'O2!s}$!#C8&S3ig0199!sE%Q1yg019`g01:FO2Q3^eO3S3j!wU$f!wX$}!tK&kO2S3lg01:lg01;H!te,meS3nQ3mp-!#4N-!#5a%I6S3og01<[S3pg01KTS3qg01JBS3r!sI%MRS3s!s1%N;S3t!s1&\S3u!#L2%S3vg01JkS3w!t#$4Q16O1S3xO2S3yO3S3zQ!sA&5O2S3{O3g01O:S3|O2Q2]Q3pO1O3Q2[!s0$g01OfS3}Q1dQ!s+-g01PDS3~Q1df3O2S40f5!s@+=GS41Q1dO1f5Q!sJ%5O2S42O4S43O4!s<+2O2O4f1!t#/!s@&4O2S44f5Q!so&O!s20O4g01=eS45!s7$g01PbS46g01>gS47!s;'?RS48g01@1S49Q49g01@QS4:g01A1S4;Q!sQ&Q48Q!sG$Q!sB%US4<!u@%B@S4=!vJ$GO2S4>g01BcS4?g01QFS4@!sA$<Q1j!w@$4A!tg$CJS4BO7S4Cg01QiS4DQ49O1Q46!t?7Q!tV9Q!tQ$Q!t1&MQ1>O1S4EO2S4Fg01RoS4GQ4AO4Q4BO7Q!t2f=O2S4HQ4GQ!ui%28O2S4I!t0&S4J!t3Bg01>CS4K!tOV!w%%!#T4&S4LQ4?!te'?O2!tQ&g01T\S4M!sp7f7O6S4N!v$c!tW%QO2S4O!tR-oO2S4P!w24!sq@>!sf$H!s[&O8!s$'g01E4!s_,:O2S4Qg01EVf0f2!#3k$FHS4Rg01FhS4S!#7k$!s6$GHf0f2O2Q4SO3dg01H4!z[%f1O3O4S4Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#A9$:i2;4__x3!s4$;i2<4__x!#Bo$<i2=4__x5!s4$=i2>4__p!sl%>!#514!#7X$!~2%U!#Cq%4f5O3S4VQ2;Q!#`2/f5O2f!z9$!#;U$Q!#3B$X!sk&5!#9x0!s+8129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1cQ2h!#IO%!#Hm%!#Gm$fXf;fKfUfdffO;S4Yi2?7__arith!vS$?!tX&WO2ei2@3H14!s>$@i2A3H13!s3$Ai2B3H12!s3$Bi2C7__sat!s7&Ci2D!s7&!sU%Di2E!s7&!ss%Ei2F3z11!s3$Fi2G3H!s3&Gi2H6cstr1!#Y_$Hi2I5cstr9!s5$Ii2J!s5$8!s5$Ji2K!s5$7!s5$Ki2L!s5$6!s5$Li2M!s5$5!s5$Mi2N!s5$!tR%Ni2O!s5$!tr%Oi2P!s5$!u:%Pi2Q!s5$!te%Qi2R!s5$!td%Ri2S4cstr!s4$Si2T3Hj!sA%Ti2U6heq_G!s6%Ui2V!s6$RZ!s6$Vi2W7heq_us!zs%Wi2X8!s7$to!s8%Xi2Y!s8$!w}$B212Yi2Z!s8$!x>$B212Zi2[!s}$L!t5%[i2\!s6%!u#%\i2]5!tU$!s5$]i2^9heq_!#bq$B212^i2_!sz$LSTR!s8$_i2`!sZ$W!s5$`i2a!sG$STR!t3%ai2b!s8$VTOP!s8$bi2c!tE$ak!s6$cQ!#Xr$!#Wf$!#W%$!#V'$!#U<$!#TN$!#S[$!#RP$!#Qd$!#Q%$!#PF$!#Oo$!#OL$2yQ2xQ!#Jf$3@Q3:Q3BQ3CQ3DQ3EQ3FQ!#G^+3HQ!#GJ,3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ!#De&Q3]Q3_Q3cQ3dQ3eQ3gQ3hQ3iQ3jQ3lQ!#@l9Q3oQ3pQ3qQ!#@X&L@S4Z!s1&iS4[!sN$fO2S4\Q!#@I+4Q3xO1S4]O1S4^O2S4_O3S4`!sm%Q3s!s+$t!s+$u!#m{$2S4a!sh&4]O2S4bO3S4c!sX'y!s/&!tK$Q!t;,6O2S4dO3!sN'!tQ+5!sz%eQ3{O3S4fO3S4gO3O3O3Q!#Aj8Q!#Ae3!#@I&f4Q43O4f2!#@f,1Q40O4Q!#@Z%!#:V;C!#=zf>O2S4hQ!#>yO!#>6BQ!#>1W!#=y-M!#>7'i!tc+!#=ac!#=V-<!t/+j!#=[PHQ4?g01T9S4k!s7$!s+/jg01SVS4lQ!#>y+!{#$mQ4iO3S4nO3S4oQ!sG&mQ4hO3S4pO3Q4IO3S4q!#>[3Q4QQ4TpB212!#7H$!#7]$8!#=6$!#=-$!#<~$!#<v$!#<n$!#<f;4UQ!#<P$4WQ4XQ1Kf5!#hF'f6!#rg$f7O2S4rO!#rv%!#<i$sO2Q28O2!#<[fQ4Y!u;$?Q1KfWQ29O2e!s7$@!s+$A!s+$B!s+$C!s+$!#6|$E!s+$F!s+$!#7I$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#7#$Q!s+$!#7f$S!s+$!v~%U!s+$V!s+$!#7u$X!s+$!t{%!#:%$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cO2Q2:g023?!w0$f4!vs%Q1SfF!#sg$S4tfEg024XS4u!#iu&g025=S4vg0268S4wg026O!#ee34xQ13!#5l%14Q4^O1S4yO1S4zO1S4{fFO2S4|O2S4}O1O3S4~g00RDS50Q1DQ1FQ1CQ1RQ2@Q1SQ!sJ$2S5!s'$2!sG$!#S2$!#mQ06!#y%$Rf5!uA,G!uA%O2S53!sS%f0O2S54O3i2d1b!zN$dQ5!zN$5!#`y$!t&$53f0O!#E#$0!sE&1R!t[$w!s%${Q13Q4{Q4wQ2l!#6{,55O2S56O2S57!sI-g!sI/8O2S59O2S5:O1S5;!s}$|O1S5<O2S5=!tT/!u|%!u'%>!t_857O1S5?!s1$9O1S5@O2S5A!sk5Q1Rf0Q1S!te%fGO2S5BO1S5C!v?%D!uf9{O1S5E!t,$6O1S5FO2S5G!t,8!t0%!tO%HQ!s~'I!s~3eQ!sv&5O1S5JO2S5K!sv;Q1RQ5Ef0O2!s~&L!s~+M!s~<8O1S5NO2S5O!s~AQ5KO2S5P!v~%Q!t%+R!t%:!|%%S5S!s}<5PQ5OO2S5Tf0!sr%U!sr+!#t5'4!#t5$5VeS5WQ5VQ!#s%3Q2@!#r~35X!#r~25XO3S5YeS5ZQ5Y!#B{dg027aS5[!|n9C!|n'B!|n,!#f3$5\!ua%]!v%,5T!vS,!sK&^O2S5_O2S5`O!#j{%Q!sY/!s%&f!t+'RQ2m!#Sq,5aO2S5bO2S5c!sI-h!sI/dO2S5eO2S5fQ5\O2S5gO2S5hO3Q!#l\7!w_$!#lW+32Q5]!tb$!wP$5]O2Q5`Q5hQ35!sd'!s%/R!#kp:!s1-R!sS'!#oJ$28LS5i!s:%g028oS5jQ1R!$$6$!$$V$e1m!sc$ei2f1n!s1$fS5kQ2@!s%$tQ5_Q5g!ta`5kQ5TQ5f!skdPQ5c!skdEQ1fQ!#ooM34Q4{!xn$!|?%fO2S5lO<S5mQ5KQ5b!t`:e!t`Fe!sS'!xp%!wp&Q5jQ1e!wk,!wf%!wa'n!u9&5mQ5JQ5a!uBR55!sZ$!#oV89SS5oQ!#oV+Rg02:3S5pQ2lQ2mQ2n!#9P&!{n'!v4'!{|,qOBS5rO<S5sOBOBQ5OQ5e!vB`!ui0NQ5d!uiS8!sZ$!#tY6!ud1Q5pQ2gQ2hQ2i!u_4!uO%tO<S5u!uO%^Q5\!uOl!#tO&!s,%3<OBOBOBS5vO<Q!#ud-UQ18!#n6%SfUO1Q39O2S5w!#uT4Q3;fU!sL'!#uO'UO1O2!#uL&?O<fSO4S5xQ5w!#S#8Y!#s_-Y!xQ%y!#S6~!#S6-!vy7!s%$!#S<0!#Qj,yO3S5zQ4g!#Q;&!sP2!#Rw$4a!sP$!s:3!#RE-!#SG$vQ4eO3!#R@$5{!#R95!#R;I!#l'$7O2S5|O4f2!s7&6O2S5}!#lY3!#m;28O2S5~O4f3!#lY-!#RxC!#RVD26O2S60Q4G!#Ox&[O2S61!#j\mpO2S62!t0$P!s}h!#Pr$HQ4jO3!s}$!#Q74h!#Pi+60!wj$!s6,2!s6%IO3!#RPP!tE+o!tE0h!tN7m!#R9,!s8$61Q4L!#Xi%!sA24P!sA-n!s/$!#R[-!#RWXi2g4__x6!s4$gi2h4__x7!s4$hi2i4__x!sh%!#9h&!s%69!z_$f4!#At&f8f6!#B$'1Rf!$;>$!#B$&f5Q4s!#S2'9!#y%$8O2!sX/3!#O`,f5O2S63!#Ck&6!#Bq7f7!$Dq-!t+'Q1Rf8!s?2!sp%!$>P2!#T8Ig!s+$h!s+$if0!#is0Q2hQ2m!#P&$fkO1fY!#E}/ZO2O2fJfKfUO;!wa$?!#FN8Y!ua'X!#FN+!#ut$64!sA&!#FK&fQ!s9%S65O3!#Ui~!#UiKO!#io$!#Ukq!vG-4Q4tO2S66!u}-TQ5S!u}%7O3eQ5<Q3>Q!#T|%68O6Q5@!s8%Q58O2S69O6Q5F!s9'!yv$:O6Q5?Q5p!s9$6O2S6;O6Q5;Q5pQ57Q59O2S6<O6Q!#Sr$5:Q4|O2O1S6=!sI$!s6%S6>O6!t|&66Q51O3e!xK&5!to$?g00d5S6@Q51Q!#M{-!#MAiQ5[!$M{'!v@'!u#'!#Sf$TO2S6AO2S6BO1S6CO2S6DO2S6EQ38Q6DQ1YQ!$UM%!sG$!vc$GO2S6H!$/A'1GQ5hO2S6IQ38Q5hQ!sG%JO2g02:VS6KQ6EQ6HQ6IQ6J!#LR,K!#@f/!#Sd$dQ31Q1K!#FD%!#uY$!$9l&6L!u>$!$DR'!t5$MQ6D!#Lkb!#K~-6CQ5g!#DXQ6B!#LZ&!#DXE5:!#LB&!sSG7!#L&&!sSF!#K6$5lQ56!#J~&!s\4!$9N0!{\&!s\&5Q5aQ5r!#E|$9!#HM&!siP8Q5dQ5tOBOBS6NQ6A!#Fj&!slN!$;}+!#FM%<OBS6OO<!yQ,38!wH08!s='1Q38!yQ9P!y=&6OQ6GQ6!yZ'!zi%QO<O6!#GU%!#FRA!#FC|\Q1ZQ!|o%RQ!$8<'6F!$8<'6G!$8<16S!$7W%!$8#$6F!$8#+!um$5S6T!$7y/!sh0!sF$U!#ss7!$#Y6!s%@!#G~;!#t#,!s%24{O1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O2!#H$'!sz26Z!sB>WO2S6]!sE+5zQ4f!#Ab$!#IU9!u#56\O1!t0-!t#&[O2!tA:YO2O3S6^!#JN3!sE%XO2S6_!#JY4!tt-!sY3VO2S6`!#Jx4!#w1%{O2S6a!uy3!#xE$LQ1@O1S6bO2S6c!sX'zO2S6!#w824yO2S6e!#L,3_O3S6f!s=4b!t?,dQ3{!vs'!s$3!#L\3S6g!#L_=!$9`-<O2S6hf?!s5&>O2S6iO4f4Q5~!#Lq$!sS$5}!sI+:O2S6jO4O4S6kf1!t$<=O2S6l!$:V-S6m!sl+9O2S6nO4f3!sg<?O2f?!sd/of7!#yo,!sp';O2S6pO4S6q!#N-G!#x=V>!#x=0M!$i'$6r!#DH$s!$8s&6tQ!$7F9AO6S6uO7S6v!#Mn`!tX%!#y_&S6w!sug!#Pt$7O2S6x!t$+y!t$gh!su+z!suahg01CjS6{Q!#zO/ZO2S6|!u8&6rO2S6}!#NZ'S6~!#RzfjO2S70Q4GQ!xX,71!t$g<Q1[!yY$7!#T%$!#}u&S73!t,g\O2S74!t$$!yG+75!t$gOO2S76!v1$!yG+7!#V0`6}!#T^,!xK%qO2!x\&6|!#Ui%S78!t>+9!t>a|!~2-@O2S7:!t$+;!vBaF!#X?860Q76O3Q7:O3Q4mO3S7<!#Ybf!#[`%!#X/4!s+%!#Wo&72!#W}-74O3O3!w0'kO2S7=!sF,!s<%lO2!w=$S7>!sa00O3S7?!|u,7@!u6D!$02[7!$F}&S7A!#6[:BO6S7!#]HlFO3!$/^$DQS7C!w$$|Q1;Q1^O1!#\~5!t:WO!$GD/!sr,!#::\!u4+!#]~E4j!#]~<i!sA-p!}$%D!tu+!tV?7DQ6{Q!vN,C!#^a+!$2@,O8O8S7E!s71!$2Yag!s+$h!s+$ii2j4__x!sX%ji2k5__x1!#Ho$ki2l!s5$!#Ks$li2m!s5$!#qq$mi2n!s5$!#}1$ni2o!s5$!#LB$oi2p!s5$!$Ik$p!s+$>i2q4__p!sg%q!#IAV!#U&&f>O2S7Ff?O2S7G!s:&3O2!s0&!s=$H!s3&6O2Q38f7Q1eQ1Zf@!#]/$9Q1df>fC!#a@';f7O3S7I!s5&=f9!sA+BfE!s2+EQ1RQ!$}J&fA!#`0$!t8$ZfE!t#+?!#a1'!sc$2fFO!%$9&!sH&C!sH+!s%$eQ1ffAO2S7J!s3&B!tv%!%&y&lfD!#ad+fE!tF'!$L{/BO2fM!u{&Rf>fBO2Q1`!s7&Qf?!#Xc-1Rf!#~q8fA!#b~:B!s?7fCO2S7KO2O2S7L!#Ou$7LQ6GO!$8^F!s+e!#d6O!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$>!s+$qS7M!$Oj$3kQ2}Q2JQ1n!$vu%p,1W!$n'$2RZ!%,y+!#eB/1WQ1SfmO1!#eL'f2f=fAfCfGfHfLfMfSf^fafbfefgfhfiO!#c:$?!#^]3RQ5!wo+Sfl!wP'S7N!w?&N!w?&!#e7Gi2r!$PU%!$O8$ri2s!s7&!#3[$s!s+$!#eY~!#eYy!#a0'1!v6%51!v6'O2S7OO6Q4~g02;?S7Pp,2spQ4}O2S7QO6Q!$;F$!$;'%K!$v+%5!$$@&!$:G1!sF&f0!sE&0!#dW{KQ2@Q6D!~'%2@Q5hO2!#c4=6L!#ak,!#\J%!#|c'!#\4~!#\4?!$OaJg01IVS7RQ3{!#{+,{!#U3&_!s/'b!sA'yQ4d!#U5/!$N$C4!#T\+42!$gU0!$M{I!#P[D!#O+D!#L$E!#@s87A!$Ld1!#A'?HQ4?Q!#@$'O!$J^x23Q!$`?'6f3!#:<37!$`9$Q1Kf4!#v3%!#9u65!#9u:6!s?24r!s/%!#8k]!$`j$!#7O'Sfk!#7L-;fAfJfeO:!v5$?!}:'5!$KY~!$KYM!#6;z!#5J'1O2eQ6?Q!#6/%Q!#5u5Q1RQ54!$8N$7SQ1X!#5}9Q!$Fw$!sM$T!sM,!$Cc&!$H?%!su%>!sN&U!#;<&WO2S7V!sY3A!sY-D!sY$Q!sK5G!sK-I!sK;K!sK-M!sK;O!sK-R!sK;S!sK-U!u=&W!sN0!#8l{1RQ5`!tA&X!tA$!s<'h!s<&Y!s<%!#9&?7XQ7Y!$?4c`Q5hQ5v!}n$fQ5lOBQ7VQ7V!#o=%7VO2!#:&~!#:&k!s%A!#kl:!#jh,6]!sC4`O3S7Z!#k03a!#kD5d!s:6eO3S7[!t,'f!t,06c!#iy-!$cB'!#j>+dO3Q5!#j57!$bz@!#i/96l!#h?-f5Q!#hp%!#h$H!#fYD!#e&D!#c8D!#bXD!#<qD!#a;D!#`[D!#_eD!#_,a61Q4GQ!#^aK!#\s-!#[-D7DQ4mO3!#Y1/61!$7<1!#WJz!s+$j!s+$k!s+$l!s+$!$N`$!$N[$o!s+$!#Vd%!~#T7GQ7FQ38!$]L%Zf>O!#Uy+<fAO3S7\!s5&9f5O3Q!#U|'@!#V?,!#U$$!#Up&?!#NW$]!#Us'!%J|'f=!#A/'!sf$2fD!#Us2AQ!#Us4?!#Sx'!#Wh%!#Up+!#V%$7K!#W1'!t&$;Q!#B>7<!#B>:=!#U57>O2S7^!s7%fO2!t#$!uS%!#Tm~!#Tmhf0!#Ta_!#D;/2f?fEfFfJfKfQf\f_f`fcO!#CG$!$}{$RQ65!#>W+!#DQ~!#DQ~!#DQH!ud$7!ud-Q5<Q!$9v&!$9k&!$9`&!$9U&6<O6Q6=Q!$9/$!#@'$1!yl&X!#EB61D!%?F&1Q1CQ!$iy+Q4vQ4wQ4xQ5BO2O1O3S7_O2S7`Q54!#UI%4Q1RQ7!#AI$O2O2g02<Sf1Q22Q1D!sr8!$9'$H!}o%aO1O3!tP,54!$i2%!sC$b!#Ye%bQ7S!{q%012df0!$jU2!sl$!sX$cQ!#Vh&7aO2O6!uO07cO2S7!%N[%f1O2S7e!t0&e!u<$d!u<+Q!%[l%!$A{$!$kk1!u<-I!sU$!sq$!s`$Q1!#dk%f0!t5&3O2S7g!t5&gQ7T!u?+0f0Q7fQ6@Q7f!$d`+7!$d`$7heQ7h!$=`~!$=`6WO2S7iO2S7jO1S7kO2S7lO2S7m!u5$l!$5A$7nO2!#^rAW!v2%oO2S7pO2S7qO2S7r!sl$q!sl&sO2Q6KQ7mQ7nQ7rQ7s!#G[@!$=M$6MQ7lQ7q!$=Bk7kQ7p!$=BQ7j!sZ$!$=BN6NQ7iQ7o!$:gSW!vn&!$Y=+!v{$!$:s'7t!$:s?6P!vN&7t!$:S%!$:H/!$Zw$X!$Zw-X!$Zw&7u!$Zw8X!sL'!t`+XO!$Zw1VO4Q7u!#K68\!$Zt-\!s`$!#KBx6RQ6SQ6TQ!$:@j!$4-E6h!#H{/!$3w1!#^G%!$YY%6Q6iO4f?Q!$4#$!#Is1!$3]$!s1%of9!#^x/!$3e&5|f?Q6pO4!$3&~!$3&-<Q4EO1S7v!~>%w!#G,&6u!#G2D!$24m1<Q1p!tQ%x!#HXI!#a[D!$0fa!$0[$!v1,!#L~~!#L~%!t^A6!t^$!v>4!#{-~!s+$!#JbNB012qQ!#rWfp!#rW@afdfefhfjfkfl!#rWIo!#rW+y!#=W%y!#rWN!s+$!%Ac$!#rA~!#rA~!#rA'7f!ux&f!#rA+!#B='7fQ!#C2,1RQ7f!#B$2!#?O1JO2S7zO2O!#c?$!#D&$>!#Ai%4O2S7{!sv&{Q7U!#Ai/1RQ!%+w$7z!~`%|!#<S%!sv$!ta'!x?%7|O2S7}Q!#B_,1RQ7}!tl35;!tU,!xy'!%+p-LO2O1S7~!x{$8!#Ca&5O2S8!#uQ%81Q1RQ80!t$+!t~+5A!#H`$!t+1Q5A!t,,K!#Dr$O2S82Q!up-1RQ82!tz4?!tz5Q5H!st,M!t{$8!%aO$8!#Gw&6O2S85!t{&5!t%$4!t{6G!#Je$!t,21RQ5GQ5@O2Q!u{'6Q!uq26!tw4F!tw7L!tw,N!tw%7!sw%8!tw&7O2S89!t%&9!t%$8!tw6K!#Lf$!tw6P!tw%!uw':Q!um2:!tw4@!tw7Q!tw,O!tw%;!sw%<!tw&8O2S8=!t%&=!t%$<!tw6O!#Ng$!t,3TQ!uo'>Q!ue2>!to38!z]-5U!tM&9O2S8?!s_&?Q7W!tE0!%,i'O!|3$8!$c5%!uA$!t[8@!t[%AQ!uI2A!t[-!#Kj&>!#Kj$8BeQ8B!#Kjq!#Em+!tr4!uJ+_!uJ%CO2S8DO2S8E!v2&HO2S8FO2S8G!u9$F!u9$E!u9$S8!sD$I!#L&+!#8B6_!#8B'8JQ8!$Y-%!sn&J!v%+S8KQ6KQ8GQ8I!z>3!#KI1fO1S8LQ1eQ8L!s?/5aO1S8MO2S8NO2S8O!sI6dO1S8PO2S8QO2S8R!sI5!u$&1S8SO2S8TO2S8UO2S8V!u33V!u{&WO!#nZA8EQ8V!#Mtk8DQ8U!#oPcTQ8R!skdPQ8O!skdEQ8LQ!%0L$8N!%&_e!st&JQ8MQ!%-3+8Q!t%mNQ8PQ!%+e%8CQ8T!t%l!z;%Q8!&,Q&8!%c]%1d!sA,O3e!%+|%8XQ8F!zL$!sS%!}]$Y!#QrB!sY%8YQ8HQ8W!x,c!{B%8X!#v1,O<O6f?O4Q8K!#Rk%`!#Rk-`!#Rk&8Z!#Rk8`!sL'!#Rk'`!#Rk2^O4Q8Z!#Rk8d!#Rk-d!#RkH!#Re$!#Rq$!#w/_!#RbS!#w21!$c0'6!$2I&!#vq'6d!s8'[!#v[24!#w_+!%Z`+z!#va3!#vD:!$eR-7R!t='a!sf'`!so04\!#wR%!so&!$4U/!#y8$!$441!%/{?!#T=%nf>!#U:/!sC0i!sC0>!#Tf/2!#UX3!s618!#T{'!%0d;5|!$b=96l!tG;f>!sI'jf>Q6h!t0%!#V/[!$aF<@O6!$PRb!#U;-]O2S8[!$QQg!#V:0!#We%8\!t&g8\Q!$`N'6|Q7:!$STL!#Z/V!$RJ'!$RqF!ug%PO2S8]!$R|<!sL%mO2S8^!sL68\!s8%S8_!$U71!$:kA6{!t0&8_Q4m!$S@,!#XHC!$bfaiQ4GQ8]!yPhh!sr$^!srhP!sr$!{8h7:Q4GQ!$an'!sr`!$$b$!yg6!s+%nQ4pO3Q7=O3Q7>O3Q!$^d,!tF'g02=jS8`!t486uQ!s@:!{hXq!zDZ!|I+61O3Q4P!zO/7!$Zp5!#^[~!#^[?!#^U%i2t4__p!$ZW$t!#=EV!#Z\&f<O2f>O!$Ym&:O2Q7HQ38f@Q!$%|$;O2!#M,,!%gw,!$$a/?!$$a:>!s?27J!#M;$af!#xt$!$Dr$8a!#PY+!$'o'8fA!$&m':!s2-=!s2-AQ!$'f$!#Q2&!$':3<!$%}'=O2S8bO!$'=/@!tb,3Q3ZfJQ!&;u$!#Nv$!s%$f<Q!s\$7^!%>9%f;!u/%!$'c%f<f?O2!sp%O2fKO!$&v~!$&vd!$X_%!s+$tf0!&bp$!&JV$1Q1Cf_O2S8c!#P,%c!u|&2@!&Vn$8dQ6bO2S8eO2Q3kQ1SfvO1Q2}Q2mQ2h!#eu&!#ej'1W!#en92@Q8cf2f?fAfEfFfGfKfLfRfgfnO!#cl$?Q3ZQ3!#[?&^O2S8fQ!tF%!wh18d!&XR$28O2S8gQ8!#bl%8fQ5X!zJ%!uY+8!yz&!$+H~!$+HEi2u3Hx!&#$$u!s+$!%n[w!v`&8?!vV28gQ!#[c+!%d4%!vG3?!vG&i2v2Hx!sv$v!s+A!t<&!#du$25!y?$!tD/29!#eA,!tD97g!we/!s~&!#]O%v!s+$3!$+j%!&qX$F!&qX%Q1HO4!%o8$g02>NQ2\O1g02?0p,4segsg02@<!&ZC&bs!~,$_Q4{O4g02A=Q2\g02A_!&O7$!%h8%dg02BW!sg,Cog02Df!&],&p,2php,6entryw!t&&4brk0p,5rdrawp,7Hlaunchp,4Hlaug02F7fFfDO>!%Gc%EO2fCO6O9i2w2H!#lw$wi2x3H!&+l%!w@%w!s?'y2!s>&yi2z2a!xV%zi2{3H!s3&{i2|3H!&2I%|i2}2H!&2F$}i2~2H!&2C$~i302H7pB2130i312H6!s2$1i322H5!s2$2i332H4!s2$3i342H3!s2$4i352H2!s2$5i362H1!s2$6i372H!tF$37i381!|<$38i392H!x'$39i3:2Hj!s2$:i3;1!s=%;i3<1!s<%<o").
Qed.

  Lemma rseq_z_one : forall b, rseq_z b = 1 -> b = true.
  Proof. intros [|] H; [reflexivity | discriminate H]. Qed.

  (* a key-only auxv fact *)
  Lemma auxk_ok : forall i ty,
    (0 <= i < Z.of_nat (auxv_count rseq)) ->
    nth (Z.to_nat (2 * i)) AUXW (Z_to_bv 64 0) = Z_to_bv 64 ty ->
    know_ok segs E0 Mr0 (auxk i ty).
  Proof.
    intros i ty Hi H1. unfold auxk.
    constructor; [|constructor].
    replace (snd e_auxb + 16 * i) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i))) by lia.
    apply auxv_word_ok; [lia|]. rewrite H1. reflexivity.
  Qed.

  Lemma auxw_ok : forall i ty v,
    (0 <= i < Z.of_nat (auxv_count rseq)) ->
    nth (Z.to_nat (2 * i)) AUXW (Z_to_bv 64 0) = Z_to_bv 64 ty ->
    nth (Z.to_nat (2 * i + 1)) AUXW (Z_to_bv 64 0) = edenot E0 v ->
    know_ok segs E0 Mr0 (auxw i ty v).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0 la.
    intros i ty v Hi H1 H2. unfold auxw.
    constructor; [|constructor; [|constructor]].
    - replace (snd e_auxb + 16 * i) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i))) by lia. apply auxv_word_ok; [lia|]. rewrite H1. reflexivity.
    - replace (snd e_auxb + 16 * i + 8) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i + 1))) by lia. apply auxv_word_ok; [lia|]. exact H2.
  Qed.

  Lemma kr_ok : forall e lo hi, lo <= uE E0 e <= hi -> kentry_ok segs E0 Mr0 (KRange e lo hi).
  Proof using cs0 fs gid groups mbase net stdin. intros e lo hi H. cbn [kentry_ok]. unfold uE in H. exact H. Qed.

  Lemma Mr0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> Mr0 a = Some (Z_to_bv 8 0).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve LSTR RESX bsb hid0.
    intros a Ha. pose proof usp_lo. pose proof len_av.
    rewrite Mr0_visible; [apply FULL0_below; exact Ha | pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply not_argH0; lia].
  Qed.

  Lemma stack_window_ok :
    kentry_ok segs E0 Mr0 (KWr (SA e_sp0 (-6144513)) (ELit 6144513))
    /\ kentry_ok segs E0 Mr0 (KZero (SA e_sp0 (-6144513)) (ELit 6144513)).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$crp%1p%2p%3p%4p'2g0000g001DS1!s-$`S11g002>S12Q!s%|g002cS13Q!s%Lg003HS14O1!s$~1S15p,3uspO2g003mQ!v3$5AS16!s>%Q11!uG73Q!th5S17!sl$5^S18!s^'!sL$S19!s6$!uW/!sB,:!s,%;O1S1<O1S1=O2S1>O2g02GIg00<DS1?g00<^S1@g00=<g00>PS1Ag02H^S1BO2!u<&3g00RDS1CQ1@!u7'@Q1?!s+$6f0g01N\!tN'2!uP:!s52!t~+;O1!s$ES1DO1S1EO2S1Fg01oDS1G!vj-!sD$HO2S1IO3i201zpB0120g00eES1JQ1@g01mgg01ngg00JfS1Kg00KPS1L!u#7!vd&MO1S1N!tR'OO1S1Pp,5mbaseO2S1QQ1GQ1KQ1Pp,2spO2S1Rg01oaO2S1SO2S1TO1S1UO2!vM%p,4VTOPQ1UO3S1VeS1WQ1VQ!to$Q16Q!y7'p,5CHEADO2p,1WO2S1X!si-STR0Q1XO3S1YeS1ZQ1Y!si%g00e_S1[g00f?p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S1\O1S1]!t2,1WQ1]O3S1^eS1_Q1^!tr'[g00gA!sp;3S1`O1S1a!t|-LSTRQ1aO3S1beS1cQ1b!ss/hI!tw+!sz/O3S1dO1S1e!sq,!v2%Q1eO3S1feS1gQ1f!sr/iMS1hg00j0!ss22S1ig00k0S1jQ1jg00kOS1k!xE%lO2S1mO1S1n!uw-GQ1!uF$oeS1pQ1o!t6/knS1qg00RbS1rQ1LQ1NO1S1sO1S1tg00lNS1ug00ljS1vQ1tO1S1wQ1jQ1kO1!ti&g00mJS1x!sE&yO4O2S1zO1S1{!tU,2L1Q1{O3S1|eS1}Q1|!tV+Q1qQ1tQ1uQ1wQ1k!s}&Q!sp'~O1S20!sp/0Q20O3S21eS22Q21!sp1w!vJ,23O1S24!x2-envcQ24O3S25eS26Q25!sd5argvO2S27O1S28!sd-argcQ28O3S29eS2:Q29!sd'!|I%3to!tF$;!s[-utopQ2;O3S2<eS2=Q2<!s['R!sM,!~`%RO3S2>eS2?Q2>!{q+mjS2@!ys&O1!v$-RZQ!s?/3S2AeS2BQ2Ag00o<!x[$!xt'g00D2S2C!u_$iO1S2DQ19O2S2EO3S2Fg00oc!td$!#5h%O1Q1@f0i211xpB0121!s>-!#46$0H!s9%f1f0O3O1i221y!sR$2!sX%p,1G!zA%J!tU&O2Q1n!t#$!sz&2EO1g010fg011KS2G!tR'!wY%[!sR/!s]/G!w~+f0O1O!t?&Q1mQ2Eg011jQ2G!s%&!sw,h!sz'[Q2Cg012PQ1iQ2D!sr&2DO2Q1lQ1!xE+9O2OBO<O<f7O4S2HQ2Fg0133S2IQ!{J$2J!#;[$9>S2KQ1{O2S2Lg013XS2Mp,3apcO1Q10Q2Kg014;S2N!s<'O2S2OQ2IQ1\O1S2P!sL%Q1]O2S2Q!s?$!{b$R!s?&20O2S2SQ2IQ!zY%T!s?'8O2S2U!sX$`O1S2V!sq'aO2S2W!sX$!{q$X!sX'4O2S2Y!sX$dO1S2Z!sX'eO2S2[!s?$!y;$\!sX'DO2S2]g022CQ1QQ1SO2S2^g022eg007OS2_g016cS2`!sF'!y3%Q1TQ1QO3O2Q2_Q10Q1SQ1Q!sD0SO3O2O2S2a!s5$@g016;S2b!wO$=O2S2cQ2`!tn$!zp$d!t|'=O2!s?'>O2pB1000!s+%S2e!sK'!sY$fg017?S2gg017[S2h!t&%f1O3pB0000i232Ha!y\$3S2iQ2fQ2g!si'!t'/!sF$jg014Y!yP$9f4O3S2kQ2f!vJ'EO2S2l!tW'mg018?Q!|~+ng018`S2!}S&Q19Q2KO3O!|n&!sO$6g00[fQ19g00BE!sb'O2!t&$O3!t%'pg0199!sE%Q1Jg019`g01:FO2Q2deO3S2qQ2_Q2l!vE$E!sl&S2rg01:lS2sg01;H!tj,teS2uQ2t!tf$xg01<[S2vO1Q1vQ2v!}`$PDS2w!~S$O2S2xg01=eS2y!~x$g01A1S2zg01>gS2{!s;'?RS2|g01@1S2}Q2}g01@QS2~g01AUS30!xb%T9S31!s1%QFS32!tS$4O2S33g01B@S34!s9$!uy$g01Rog02IoQ1@Q33Q!sC&HO2S35O3S36O4g01CJS37O7g01E4Q!t`&Q2~O2S38g01EVf0f2!vZ%FHS39g01FhS3:!z_%!s6$GHf0f2O2Q3:O3dg01H!t9$2Kf1O3O4S3;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z+$7!u,$!xx%FQ1Gf0!u;&<!xV$127f0!#F>%1i287__arith!sp$8!s_'!#H^'EO2Q1IO3ei292H3!sL$9i2:2H2!s2$:i2;2H1!s2$;i2<6__sat9!s6$<i2=7!s6$10!s7$=i2>!s7&!sX%>i2?2z8!s2$?i2@2H!s2%@i2A5cstr7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$!t{%Ei2F!s5$!t~%Fi2G!s5$!tO%Gi2H!s5$!to%Hi2I4cstr!s4$Ii2J6heq_G!sD%Ji2K!s6$RZ!s6$Ki2L7heq_us!w^%Li2M8!s7$to!s8%Mi2N!s8$argc!s8$Ni2O!s8$env!s8%Oi2P!s}$L!t5%Pi2Q!s6%!tr%Qi2R5!tU$!s5$Ri2S9heq_CHEAD!s9$Si2T!sz$LSTR!s8$Ti2U!sZ$W!s5$Ui2V!sG$STR!t3%Vi2W!s8$VTOP!s8$W!#?[$g00TYS3=Q1AQ1BO2O2f0O6i2X1U!sM$X!y9+!sV%Q!sQ$g02JRg02KgQ1B!yL$S3>O1O2O2g02M=Q!s4%!ya%!sh%g02NQQ1AQ3>O2S3?!sB$S3@eQ3@g02Ol!tP$HQ!#J$%!#IC$!#H@$!#GQ$!#Fc$!#EY$}Q1|Q!#CC$!#Bc$!#B'$!#AT$!#A4$2BQ2AQ2HQ2FQ2JQ2LQ!#<?,2OQ2PQ2QQ2RQ2SQ2TQ2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q!#9P&Q2cQ2eQ2iQ2jQ2kQ2mQ!#9]%1Q1OO1S3AO2S3BQ!#9Z'3A!#9Z+8Q19!s7$S3C!#9e13D!#9$%!#9P$3A!#9P+!#9J%3E!#9J/!sh0!sF$FQ2nQ2pQ2qQ2rQ!#7,%xQ!#6}1=GS3G!#4t%!#6s'>CS3H!#54+|Q2}!s%$~Q2z!s=830Q1@!#61%2KO2S3Ig01BcS3JQ35O4Q37O7S3K!sfB5g01CjS3Lg01DQS3M!s|,19O2S3NQ1PO3S3O!sy&O7Q38Q3;!zY$!~^%!~s%6!#>[%2K!#5T%PQ2`Q1H!vF$O2S3Qf!{o%8Q3Qe!s0$!#4c$:!s+$!sw%<!s+$=!s+$>i2Y!#4j%!#3P$Yi2Z!s7&!#3p$!~s%?!s+$@!s+$A!s+$B!s+$C!s+$!}f%E!s+$F!s+$!~3%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!}i%Q!s+$!~P%S!s+$T!s+$!}`%V!s+$WO3!|~+QG!}a$0YAQ1HO1S3RO2S3SQ1HO3Q1C!w,$I!x1$!vZ&f0O2S3TQ2_Q2`f0!v[$!vw,3SO2Q10Q16f0!s3%!v{%O2!#Ge%0!s{'H!s{/Q1IO2S3U!s|%Q1I!s]$S3VQ2_Q3T!sx%Q1If0!sx8!~m~!~mw3BQ3DQ3EQ!}F9@!}I3Q2x!}?-PbS3W!}?V1Q!#@S/7O2O3Q3JQ!|`&NQ1LQ1<O1O3!}R+Xg01QiS3YQ2}O1Q!tEX!t<%5O2!t:$!t&,ZQ!s}+!#3]VI!su$6!su&!sjY6Q3LQ!#3>'!sj;!#4PC1!ss'5!vo&!#48+!s$$8O8!#4@:!#B|,!|B&17O2Q1>!|T&5f1!|l/1Gf2!#4j%[!s>%2`Q3[!}:+3P!|8&3[!sM$!|90!#9@+!#Cy0fTfUO!#4]$8!sk$!}<$!}1&!sw'1I!sw3!#5wG!s+$Y!s+$!#5a~!#5a]Q3Sf0O6Q3?f1O6g02Ra!#?g$Q3SO3S3\eQ3\g02T:S3]g02TUS3^p,4segsQ1Ap,3Mr0g02V3!sZ$RO2O4S3_Q!sK8WJ!sK/`Q3]Q3\Q1@Q2G!#6[%1O2S3a!x|&2Q1[f1O!s:$bQ3SO2S3c!#JQ&2XaS3d!t3&!t0'0[@S3eQ1P!xs$?f3O2O2f2O4Q3:!#O9&!s+%i2[1m!xw$[i2\1d!s1$\f0!#8B/!th%3aQ!tE'Q!t@2Q!t;'f4!t:>!t5%!t0%!#8S5!t4+10Q3bf3!#M,&!t;<Q1If3O2S3fO2S3g!tBL!t60!{6$g02Ya!t3&f2!t5'g!tm&3f!}P0[f3O1!{j&!#9p~!#9p<IfC!#[0&Q1[fC!y1%h!#:1~!#:1'!#_v%I6S3iQ2vg01KTS3jg01JBS3k!sD%JkS3l!sR$lO2S3mQ!s?$Q!s:&!#fR$O2!s6'kO2S3nO3S3oO3g01O:S3pO2!#;E&O3!#Ej,OfS3q!u2$wQ1@f2O2S3rf1!s5&!x|$sO4!#;m&Q!#;h]!#Uj$!#o>%2S3t!s9'3!s9+u!#87%!#FD&Q!#;hA3X!sH+!tPG!#9G'tO3S3vQ!t>+!#9O'!#9ICi2]4__x!zf%]i2^4__x3!s4$^!x=+!{A&1f2O!#9M$!s7'!#9|+S3w!#8P&6Q3[f3O2f4!{j+!#9I2!s+$]!s+$^!|@%UO1fV!#9^%SfZO!ts%8!sz,1IfUO2S3xQ1[fT!|n+!#9T:!#9N5i2_!#HB%!u~%_i2`2z!sa%`i2a2H!s2%ai2b5cstr!#VN$b!s+$!#9z~!#9zL!#S<%gO2S3yg02[8S3zQ3f!#3f~!#3f<!#3W~!#3W1Q3iQ2vQ3j!#3/3!s%%lO1S3{O1S3|!y1%!sL-3|O2S3}!s:'mQ!#3Q$~O3O3Q3pO2!t'93{O2S40Q3o!sM'!#3u'!#3w+Q!#3r$3rf!s1+!s+%sf3Q!#Rz%O4!s2/!#4&b!#FN$!#3o'MO1O2S41!#GU&42Q!#HT_!#3Y$tQ41!#4iQ!u+Gt!tt+3!#5`M!sH;!#J7gv!uU'!sSAv!#Ix/!#6W$S44O8!#6`D!#6X$!#6P52K!#6N$!#CI$!#@]$!#6Z%2K!s5%!sA$3!#Ib34!#Ib/6Q1Gf5!sb$f6O2S45!#[l$45!#HT%!#6~1!s+5!#78CAfSfTfZf[O!#5j$8!#Tw,x!t<%3x!t<&!#78M!s+$_!s+$`!s+$a!s+$!#6p~!#6pQO2S46O6!#Cn0rQ1PO1S47!u|%f1!#7>$f0O2S48!wC&8!#;g%[f4!#cR$O2Q2oQ1?g02>NS49!$$2$4:g02\Q!#F>/f!}2$Y!sG&;O3O1S4<!wt-!#ks$0Q!tP'!#;f%4O2S4=Q!tQ0Q4=!#Eg'!tR$1CQ!tB$A=S4>Q1tQ3eQ1sQ2KO2O2S4?Q4:!tv%Q4:Q!tt$Q4:f0Q!sS$f0O2Q49g02]N!sm%^M!#L,'!uz$!t1$1!#A7$3Q39!sL%_Qf0O1g02`Sg02aZ!s4&bY!$1a'!{V$2Ng02c7f0O1!t~$1O2Q4;n010!s#$20000Q4;i2c3segn10112100021012c00i2d1b!s=2d01Q!vb%i2e1o!vX$e!uU'?!sA$S4@g00\C!s9'!un&p-0f0Q2gg01U@S4A!t#%e!t#%!s#$i2f1e!sx$fQ2sQ4;f0O6Q4Ag02d5Q4Af0O!#oP%!sK$;Q2oQ4@O1e!xV+1g02dTS4Bf1!#=Z~!#=Z8E!#JB-E!w4$!#i9e!#=Z<1!#=]340Q3~!#<t:}!#<i8S4C!#<l2!s+%!#<P$f2Q!#Iv-4O2f4!#<l-!#=?4!sE-!sQ1!#=?B!#9mW!#I&&41O3S4D!#;^/!saBtQ3L!sg&4D!#KF,:!#>B$E!#_w'!#=Db!t1%1Q4E!#>CQ!#?d-!#_OY!v,S3!#=&/!#<{Ni2g4__x4!s4$gQ!ze/!#6T'3<f2O2S4F!#_F$`f1Q16Q4F!#Wk$!#=9+f4!#=T0!#=8+1Gf3!#_q$4G!s=%`!#XR&!#<zF!s+$g!#=$,!#6,%R!$D7&fQfSfTO!#{3$!#=-&1I!sM&QO2S4H!#8^%H!$G#&!#=;N!#=/~!#=/_O6Q4<ei2h2H!$7z$h!s+$1Q3yQ46O6O6i2i3Hdm!s=$ii2j2Hd!s2$j!s+$[!s+$\Q3Sf1!#`f$2O6O4Q3_e!#_V,_Q3T!#n~%S!#;h$I!#93$!#\Y23?f!#<Q$1Q4?!#\Q&i2k1i!x1$k!#^p4!sp:f2!so6!sj%!#>5%!#^R2!tr+!s_%!tn91If1O2S4JO2S4K!t'>!uk01H!sx$4BQ4K!tF&4J!|0-!#pw$2`!$+E'!#p{~!#p{~!#:W=!#pr1!#OX-!#8z&S4L!#8{Y43!#5<G!#7#&O7S4M!#6bf!#LfO!#6b-!#6^F!zW-a!#63%!y^$S4N!#5l+!s;%S4OQ16Q4O!#6f$P!#4Y%P!{1%!#5l4f0fQ!#5O%P!#nK-!#5K%!{N$PO2S4Q!sp&Q!#5KD!#nH4!#n<~!#n<X!#[@$4KO2Q3z!}:$!#zj~!#zj~!#zj;@Q!#C`,!|_E!{n-44!zVP4NQ!#c4%5f2!#SQ1!#=;$S4R!yU&R!#SJ>!zT/S!zT&RfWfX!#cE'!#TT/IfRO2S4S!t%&S!#S7A!#uw~!#uwuO2O6O2i2l2Hi!w5$l!s+$k!#<O4`eO4i2m3Hfl!sa$mi2n2H!s2%ni2o3Hs!$?C$oi2p2H!$0:$pi2q1!u5%qo").
Qed.

  Lemma argc_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 0) 8 (EVar V_ARGC)).
  Proof using Hfit Hlau Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    apply (kword_stack e_sp0 0 (EVar V_ARGC) sp).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. unfold usp. lia.
    - unfold usp. lia.
    - unfold usp in *. lia.
    - intros x Hx. apply not_argH0. unfold usp in *. lia.
    - pose proof (read_argc inp mbase ph entryw segs sp rdraw) as RW.
      assert (Hv : len_word argv = edenot E0 (EVar V_ARGC)).
      { apply bv_eq. destruct uE0 as (_ & _ & U3 & _). unfold uE in U3. rewrite U3.
        pose proof len_av. unfold len_word, argc in *. rewrite u64_lit by lia. reflexivity. }
      rewrite inp_argv in RW. rewrite <- Hv. apply RW. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
  Qed.

  Lemma cat_argv0_eq :
    bv_unsigned (cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0) = STR0.
  Proof.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof RZ_range.
    rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0 Hav0).
    change (total_arg_bytes_nat (firstn 0 (in_argv inp))) with 0%nat.
    rewrite (cat_string_base_offset Sv48 inp mbase sp brk0 rdraw Hlau).
    change (kb_rseq (in_kernel inp)) with rseq. change (in_execfn inp) with efn.
    change (in_argv inp) with argv. change (in_envp inp) with envp.
    unfold STR0, CHEAD, W, usp, rseq, top, execfn, cat_string_off in *.
    rewrite nat_to_word_add_merge, word_add_nat, u64_lit by lia. lia.
  Qed.

  Lemma argv0_word_ok : kentry_ok segs E0 Mr0 (KWord (SA e_sp0 8) 8 (e_str0 RZ)).
  Proof using Hfit Hlau Hsp Hva Hve RESX bsb hid0.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$qVp%1p%2p%3p%4p%5p'2g0000g001DS1!s-$`S11g002>S12Q!s%|g002cS13Q!s%Lg003HS14O1O1S15O1S16O1!s$yS17p,3uspO2g01ZNQ!v9$5AS18!s>%g00e_S19g00knS1:g00RbS1;g00KPS1<!ua-4!sy'=!s,%>p,3bsbO2S1?O1S1@O2S1Ag005^S1BQ11!s\,S1C!s6$!u~/!sx/D!s,%EO1S1FO2S1GO2g006;g007OS1HQ10!sg$4O1p,4argcO2Q10!s2&!t:'!s%5=O1S1I!t+%J!s,%K!v:&2S1L!t4$7jQ!t/$g009>S1Mp,4env!t/+env!t/%KO1O2!vf$aA!t^$8Q18g00[fS1N!sH$!t<$O!to+S1PQ1NQ!s8$!sx%S1QO2!t|'3!tv-!xo0S1RO2Q1@O2g023?g02H^S1SQ1Og02ekS1Tp,2RZO1g024XQ1<Q1JO1S1Up,2spg025=g0268g00k0S1VQ!s%7g00kOS1W!t?%XO1S1YO1S1Z!tT,[g01Y8Q1[Q1WO2S1\O2S1]O1O3S1^g02GIg00<DS1_g00<^S1`g00=<S1ag00>PS1bQ1SO2!z?&3g00RDS1cQ1`!s9%Q1`Q1_!s+$8f0Q1OO2S1dg00JfS1eQ1UQ1^O2S1fO3i201zpB0120Q1cQ1;Q1UO1S1gg00[@!sQ$8Q!sZ$!uz$O2S1hQ19Q1]O1S1iO2S1jO2S1kQ1g!tB+!tT'!tF$l!se%f0O2S1mO3i211b!t@$1!t@$`Q1j!u#-lf0O3!t_%g00eES1nQ1`g01mgg01ng!t['5mbaseO2S1og01oDQ1hg01oaO2S1!tu$qO1S1rO2!t#%p,4VTOPQ1rO3S1seS1tQ1sQ!t'$!z/%Q1hp,5CHEADO2p,!w`%u!sf-STR0Q1uO3S1veS1wQ1v!sf'9g00f?p,4rseq!vG$p,3top!zp%v!ze%pp,6execfnO6S1xO1S1y!t,,1WQ1yO3S1zeS1{Q1z!t&/gA!sp;3S1|O1S1}!tw-LSTRQ1}O3S1~eS20Q1~!ss/hI!tw+!sz/O3S21O1S22!sq,!v,%Q22O3S23eS24Q23!sr/iMS25g00j0!ss22S26Q1XO2S27O1S28!u`-GQ28O3S29eS2:Q29!sw+Q1:Q1>g00lNS2;g00ljS2<Q1>O1S2=!|m$W!#4V&vg00mJS2>!sE&?O4O2S2@O1S2A!t;,2L1Q2AO3S2BeS2CQ2B!t<2Q2;Q2=Q1W!s}&Q!sp'DO1S2E!sp/0Q2EO3S2FeS2GQ2F!sp02=!uq-HO1S2I!wY-envcQ2IO3S2JeS2KQ2J!sd5argvO2S2LO1S2M!sd-argcQ2MO3S2NeS2OQ2N!sd'!{s%3to!tF$P!s[-utopQ2PO3S2QeS2RQ2Q!s['hO2S2S!sP'!}b%hO3S2TeS2UQ2T!sO%g00mjS2V!yE&O1!v'-RZQ!s?/3S2WeS2XQ2Wg027aS2Y!~l+Q1h!~i%2ZQ1jO3!s?&2Z!sB'8Q1O!#7v$Q1MO2S2[O2S2\O2S2]O3S2^g00ocS2!sv%!#30%O1Q1`f0i221xpB0122!s>-!#38$0HS2!sT&f1f0O3O1i231y!sU$!#3j$2S2aQ2Z!t[$!v:$2ZO2Q1jQ2]g011jS2b!tC'!s%/8!tJ$!tE'!s198!sS'!vi%28L!tg'28oQ18!ta$2O4O2i241m!s]$4i251n!s1$5S2c!v<$hQ2SQ1iQ2\g010fS2dg011KS2e!t_-9!s%$!tW82e!z$+f0O1O2!uo'fQ1]Q2\Q2bQ2e!s%&!sx'g029S!s}'9Q18g02:3Q1[!wk$!su%!xA$gQ1\Q2[!sk;1@!sk-Ng021`!sk&2gQ1WQ1M!st'!xg$hOBOBO<S2iOBS2jO<g00o<S2kQ29!#3E+g00D2S2lQ19Q26O1S2mQ1CO2S2nO3S2oQ!y@8!y;22ap,1Gp,1G!tP%p,1GO2Q2!xI02nO1Q2dQ!w2LfQ27Q2n!v,8Q25!v',2lg012PQ26Q2m!z:'mO2Q1XQ1C!v3'CO2OBO<O<f7O4S2pQ2og0133S2qQ1?O1S2rQ10!vd$@O2S2sQ2qQ!#5Z$t!s?&2AO2S2ug013XS2vp,3apcO1!sD%g014;!s9'O2S2wQ2qQ1xO1S2x!t$'yO2S2y!t$$DO1S2z!t$'EO2S2{!s?$LO1S2|!s?'!x:$}!sq$|O1S2~!sq'}O2S30!sX$HO1S3!tU&Q2IO2S32!s?$1O1S33!s?'2O2S34!s?$6O1S35!s?'mO2S36g022CQ1oQ1pO2S37g022eS38Q1Hg016cS39!sD'!#4>&qQ1oO3O2!#Er$Q1pQ1o!sD0pO3O!tE$:!s5$`g016;S3;!w^$FO2S3<Q39!uF$CO2S3=!uT'FO2!s?'GO2pB1000!s+%S3>!sK'!sY$?g017?S3@g017[S3A!t&%f1O3pB0000i262Ha!yl$6S3BQ3?Q3@!si'!t'/!sF$Cg014Y!y_$Cf4O3S3DQ3?!vH'nO2S3E!tW'Fg018?Q!|A'3Gg018!#B\'CQ1MO3O1!#7J&mQ18Q1NQ1Cg00BE!s]'O!|%$2O3!s|'Hg0199!sE%Q1ng019`g01:!v1$=eO3S3IQ1HQ3EQ39Q2n!sl&S3Jg01:lg01;H!tb,KeS3LQ3K!tQ$>g01<[S3MO1Q2<Q3MO1g01PDS3NQ1`f1O2S3Og01=eS3P!~:$g01A1S3Qg01>gS3R!s;'?RS3Sg01@1S3TQ3Tg01@QS3Ug01AUS3V!xZ%T9S3W!s1%QFS3X!v6$4O2S3Yg01B@S3Z!s9$OO2S3[O3g01RoS3\Q!s\$Q3Y!s/'[g01SVS3]!s4%Q!s^&MO2S3^O3O3S3_O3S3`O4g01CJS3aO7g01E4Q!u&&Q3UO2S3bg01EVf0f2!vy%FHS3cg01FhS3d!zy%!s6$GHf0f2O2Q3dO3dg01H4!t@%f1O3O4S3ei274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!zF$:Q!#6O&Q1d!#Jw$2\O2S3f!xu$12:f0Q1hO1S3gi2;7__arith!sp$;Q2^ei2<2H6!s6$<i2=2H5!s2$=i2>2H4!s2$>i2?7__sat10!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ai2B2z9!s2$Bi2C2H!s2%Ci2D5cstr8!s5$Di2E!s5$7!s5$Ei2F!s5$!t^%Fi2G!s5$!ta%Gi2H!s5$!td%Hi2I!s5$3!s5$Ii2J!s5$!tO%Ji2K!s5$!to%Ki2L!s5$!u7%Li2M4cstr!s4$Mi2N6heq_G!sD%NO4i2O!s8$RZ!s8$Oi2P7heq_us!wZ%Pi2Q8!s7$to!s8%Qi2R!s8$argc!s8$Ri2S!s8$env!s8%Si2T!s}$L!t7%Ti2U!s6%!tt%Ui2V5!tW$!s5$Vi2W9heq_CHEAD!s9$Wi2X!sz$LSTR!s8$Xi2Y!sZ$W!s5$Yi2Z!sG$STR!t3%Zi2[!s8$VTOP!s8$[!yG'lQ1jO3e!#F-$Q1kO2S3hg00d5S3iQ1jQ!#NM%!#Mk${Q1zQ!#K~$!#K8$!#JE$!#I5$!#HI$!#Gi$!#G1$!#FZ$!#F7$2XQ2WQ2Y!#8+&MQ1jO2S3jQ39!t6$BQ!#Y%%JO1S3!tW$lO2S3mO2S3n!s],2]O2S3oQ39Q2]Q!sJ%pO2S3qg02:VS3rQ3jQ3mQ3oQ3p!#?Y,0!#>Z/0!s=&2`Q10!#Cy%!|^%!#EW&3s!tt$MQ2h!#EO$Q2jO<!sw,3!#?S/!s4$!sw&39!sw9t!sn+Q3lQ3l!#?4%3lO2O<O6S3uQ2pQ2oQ2rQ2sQ2tQ2uQ!#>Y,2wQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q30Q31Q32Q33Q34Q35Q36Q37Q!#;o&Q3<Q3>Q3BQ3CQ3DQ3FQ!#;|$!w,%vQ!#;q'3k!#;q'3l!#;q2w!#;4%!#;\$3k!#;\+!#;V&x!#;V/!sh0!sF$yQ3GQ3HQ3IQ3JQ!#9A'1`g01I6S3zQ3Mg01KTS3{g01JBS3|!sD%JkS3}!sR$YO2S3~Q!s?$Q!s:&XO2S40!s4'WO2S41O3O3g01O:S42O2Q2>Q3MO1O3!#:J,OfS43Q1`Q!s+$g01=GS44Q1`O1f2Q!#:e$2O2S45O4f1Q!sA&O4Q!#:n+PbS46!#8e+SQ3T!s%$UQ3Q!s=9V!u-$^g01BcS47Q!#:g%!#^]$!#ar$48O2S49O4Q!#9p%QiS4:Q3TO1Q!t<X!#;G&49O3Q47g01DQS4;!s<$!#;C$CO2S4<Q1<Q1EO1O3S4=!tM&Q!tH`!t+%7O2Q47Q3Y!sz2g01>CS4>!v_W!sw$`!sw'!sSA`g01CjS4?Q!uk%4<Q1UO3S4@!sf&O7O8O8O8Q3bQ3epB212!#:-$!#:C$9!#<W$i2\4__x!#Ng$\S4AQ!#3a+Mf1O!#3]$8f1!yL%BQ1G!s:&7f2!#FW+MQ18f3!#=;$4C!}#%4C!~e%!}%0!|K-:!s+$\S4Df0Q1@Q1hfDfWfXO!#;_$;Q3q!u,%<!s+$=!s+$>!s+$?!s+$@!s+$Ai2]!#=<%!#;z$]i2^!s7&!#<B$^!s+$B!s+$C!s+$!#9m$E!s+$F!s+$!#::$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$NO!s|%O!s+$!#9r$Q!s+$!#:Y$S!s+$T!s+$U!s+$V!s+$!#:h$X!s+$Y!s+$!#<t$[Q3neO2O6Q1^g02;?p,2spQ1]O2S4EO6!#:f$g00TYS4FQ!#ef%O2f0O6i2_1!t2%_Q1cQ1gQ!#dK%0!#Ya&m!#T2%!#d-1!sF&f0!sE&0!#;[u0Q1hQ1j!yE&h!#;+$4G!#:]=3s!#W+,!#:=,!#97~!#97-!#7o6!#6c%!#6a&Q3O!#6%&!}WBY!~+2!}<?!v+%f0Q3f!|=$12:Q3g!sH$;Q4G!{mH!s+$!{K~!{Kb!zQ,jO2eQ3hQ!#Bky3nQ3qQ!#?^~!#?^2vQ3wQ3xQ!#>J74AQ!#57/VfW!#57R!s+$]!s+$!#4y~!#4ykS4HO6Q1^Q!#4m$!#4F/Q18Q1m!#R0$4IQ1A!#4N9Q1d!sC,!#4Ly8!t<$!tX$J!#gF&@O2S4K!#;=&Q2]!sG&LQ4KO2S4M!#4m@4JQ4LQ!#fG^2c!#Gx+1O!#cD$OBQ4KQ4K!#H'%4KO2!#5m~!#5mBp-0!uS33zQ3MQ3{Q!#F[&L@S4N!s1&i!sK$!ve$O!#FO&ZO2O3!sT+MR!s-%N;!s-&\Q1=O1O2Q3~!sM'Q40!s/'N!s+$!sr+!#qa$!sw$!#GJ$S4PO3O3Q!#GL8Q!#GG,!s+&!#G>$4O2f5!#G9+f2!sJ'!#Gf%5!sT05!sT1O4!#Gw$!sX2!sR%3O2S4QO4!#H6+!#EQX!#DP$!#H+'DO1O2S4R!#FUg!s|%=O2S4SQ3\Q!s}jW!s+-!#]4'!t:%5O2S4TO3!s?,4S!w~$!#H1%R!xA%!uh/4!uh%U!tiJ!#HUW!tK%1!t;+VQ47Q4T!#L%+T\S4W!sh7f7O6S4X!tf-!v:G`Q3[!u^&!#LC'UO3S4!#Jy&!#I>$!#I@B!#I8$i2`4__x!#TN$`i2a4__x4!s4$ai2b4__x5!s4$bi2c4__p!#T~$c!~26!#Iy$4!#h~&f4f5O3!#67&!#f$$Of4O2S4Z!s3&5O2O2!w~$f!#ik,!vh%!|>$8!#6W'18f4Q2\O2!~w$!s5$!se%!#JK7!#JQ1!s+$`!s+$a!s+$b!s+$cf0Q1LQ2I!#{K%!$2w'@Q1hf;fHfQfSO:!vS$;Q4M!#B5~!#B5~!#B50Q4JQ1A!#B2%!#<h0g!wI'fQ1m!#XT%!#k+$f!w=$!$4x$2<Sf1g00\CS4[!s[$^!sa-m!$/y%2O2S4\!#O@%\Q4I!ws%0121f0Q1k!tA&!s[$3h!s[&!|N$]!s[&]Q18!sA$!tH&Q4[!{U$h!z'$H!#G#$!s^%3O2S4^!s^&^Q1d!t;+!sJ$j!#Dj~!#Dj~!#DjaYfZ!#Dj~!#Dj~!#DjJ!yZ+1jQ!z,/J!#3a$!x_q!xS%k!t@,!z<%AO2S4_O2S4`!tM$_!tM$S4a!#5&'2]Q4_!tk&_Q4LO!|+$bQ3rQ4`Q4a!#5;&h!#}G/\O1S4cO2S4d!se/18Q4d!#AV%eO2!#R~AjQ4d!#E7c!$'q,4cQ2iOBS4f!uA$_!#E:&!uv$g!#gC?3t!sY&4gQ4JQ4e!#Fwe4dQ4f!#Fw,O<O6f>O4Q4b!#Fi~!#Fi=!s%%!uE,!#Fi'4P!#E7A5f1Q4Q!#CzD!#@49!#?J95O6!#VxD?!#BW/4UQ3_O3Q3[O3!#aT'!#Arv!#Ab$!#C5%3!#Ax'h!#C5'!uI96O6!#do-2=j!#C=U!ul8!#E/'h!#E/-1Q1IO1S4iO2!v/+Q4X!#BH$!#BDF!s+$`!#Ap$i2d4__p!#:=$di2e4__p!#B^$e!yU61Hf3Q39f!#A<&1!#A<+O2!#Ak33O2f5O2Q38Q39f!$7P$8f3Q4ZO2Q!u6$2f7!#Ak3!#A_6c!s+$d!s+$ef0Q38!t9'8!s%'hQ1PO2S4jQ!$Kh-2Q48!$J'%4kO2S4!$GK&UO2S4!#?=%4m!$EK%!u:%0!$=j&4m!s7%L!#64&mO2!#Bu'hQ4mfCfXO!w$%;!u\%!t+&TO2S4nQ18Q4j!u`&!u&,4lQ4n!tH&n!tH:n!vo%!#Ck~!#Ck3i2f3Hx!#z@$!$%/$N!s+$!#;km8!#AJ&8!$L',!w}$o!vE4!xF%4o!x>%4kO2Q!#B4+!vU:^!vU&i2g2Hx!tD$!#bg$g!#B`%g!#7Y$g02g=p,4segsg02DfS4p!$LX&p,2php,6entryw!$K&%5rdrawQ1WO8g01X`S4qQ1W!$E#$g02hTS4rQ4p!#38$sO2S4t!x|$!zW%!$H>'2iJQ!t8HO6S4uO2S4vO1S4wO2!#|G$4xQ1_g02>NQ2=O1S4yg02?0S4z!uC,@<S4{!#kM$4uO2Q1^Q1[O4g02A=S4|!u#%A_S4}g02jHg02k\!tE+1Q!u>&g02lW!s0'mM!s0$Q1WO5S4~!#WU$S5!#z#&51!s/'2g02nES53Q1;f0O1Q1;f1O1!x@$_Q1;f2O1!$DP$!$$~&ef3!#qA$ef3f!s~&4!su%!sI,2!#r&$ef2f0O2!sc&;f3O1!sA$!$5s&55Q54!sB&4O1!t$$!sB&g02ncf2!tJ%f0n20010!s#$12!s-%0i2h2b!y<%hi2i2b!#Pk$i!s+$5Q!uJ455pB112h!s+$i!s+$5f0Q1UQ4~Q!#oR%!$X5&O2S5!#b'$!$R>+!$GW&!#JU%Q56O2S57!$TB+2oG!uy'a!st2!{e'3!sz9!s6&!$U7+!$BX&!|C&Q57f0O!$1H$_!tM&4~O2g030]O6!#GC%>!ss$gQ4~Q56O3Q!#Mv$4~!$W#%4yQ!z5+Q!z0&!$_6&!z3'Q!z-$Q4}!$G7$!t]&1f1g0327g033I!|5$A!{E$!#GHz5!$>l'9Q4sO1S58O2S59Q!zw,:g034]Q4tQ51Q59!#;>$f1f!sG&!u,$!$+e%!~6-!#D1+4w!#a#$lO2Q50O2S5;Q2_!$Ek%4qQ19Q39g020^!$H[%2hQ4sQ58!#F0%58O2O<g035G!tP$;Q1np-0Q5;O2Q1_!s1$1Q5;O3eO3O6f@O4Q5:!#E'0qQ4v!$EF&Q4wO2!#E>U2q!v@$!sk&58O2!#Ope!#>z$!#t:2!#E>-!$'O2!#`<W4YQ47Q!$%^4!s[D?Q!$#^+!#AxG!#AD&0Q18f0!#4K$G!#:9%B!$052!#@\%!#Rh'\O!#~$$;!sU$K!#8#$5<ei2j2H!tA%j!s+$!#>5-!#Ri/i2k!#~a%!#SV$ki2l!s7&!~2%li2m3z!$=_%mi2n3H!s3&ni2o6cstr!$>5%oi2p5cstr!$=b$!$;>$!#>~[q3RW!s~%q!s+$!#>~r5<!w_%>Q4xeO2Q56!$#-$r2Hv!s?$ri2s2R!sg%sO9i2t2H!w4%ti2u2H!$?/$ui2v2H!v/%vi2w2H!u'%wi2x1!u[%xo").
Qed.

  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 (e_argv1w RZ)).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&{zp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001DS1!s-$`S11g002>S12Q!s%|g002cS13Q!s%Lg003HS14O1O1S15O1S16O1!s$9S17!sA;!s$KS18p,3uspO2g01ZNQ!v<$5AS19!s>%g00e_S1:g00knS1;g00RbS1<g00KPS1=!ud-!u&&>O1S1?!s2%@p,3bsbO2S1AO1S1BO2S1Cg005^S1DQ11!s_/E!s6$!v+/!sB,FO1S1G!s2%HO1S1IO2S1JO2g006;g007OS1KQ10!sj$4O1p,4argcO2Q10!s2&!t='!s%5?O1S1LO1S1MO1S1N!t6%O!s,%PO1O2S1Q!t:$7jQ!t5$g009>S1Rp,4env!t5+env!t5%OO1O2!vr$aA!td$9Q19g00[fS1S!sH$!tB$T!tu+S1UQ1SQ!s8$!sx%S1VO2S1W!u,'3!u#-!y%0S1XO2Q1BO2g035m!sy%vg00kOS1Yp,3Hvag0327S1ZO4!t\$:Q1;Q1@g00lNS1[g00ljS1\Q1@O1S1]Q1Y!sl,mJS1^!s@&_O4O2S1`O1S1a!wu'!zC$S1!xT$cg00eES1dg00<^S1eg01mgg01ngg00JfS1fQ1=Q1NO1S1gp,5mbaseO2S1hg01oDQ1fQ1gp,2spO2S1ig01oaO2S1jO2S1kO1S1l!wO$<DS1mQ1ep,4VTOPQ1lO3S1neS1oQ1nQ1dQ1e!w<%!{-%p,5CHEADO2p,1WO2S1pO2Q!si'STR0Q1pO3S1qeS1rQ1q!si':g00f?S1sp,4rseq!tj$p,3top!vB&!wx%pp,6execfnO6S1tO1S1u!t0,1WQ1uO3S1veS1wQ1v!t,/gAS1x!ss;3S1yO1S1z!t}-LSTRQ1zO3S1{eS1|Q1{!sv/hIS1}!t}+!s}/O3S1~O1S20!st,!v6%Q20O3S21eS22Q21!su/iMS23g00j0!ss22S24g00k0S25Q25Q1Y!xx$26O2S27O1S28!ux-GQ28O3S29eS2:Q29!t1+!zJ%Q1[Q1]!sm'!t8&Q!z0&2;O1S2<!st,2L1Q2<O3S2=eS2>Q2=!su'a!sK/0Q1aO3S2?eS2@Q2?!tB1]!u?-AO1S2B!w&-!~%$2BO3S2CeS2DQ2C!sd5argvO2S2EO1S2FO2S2G!sg+argcQ2FO3S2HeS2IQ2H!sg'!{J%3to!tI$J!tD-utopQ2JO3S2KeS2LQ2K!s['iO2S2M!sP'3uspQ1iO3S2NeS2OQ2N!sO%g00mjS2P!xn&O1!v--RZQ!s?/3S2QeS2RQ2Qg00o<S2S!w^$!ww'g00D2S2TQ1:Q24O1S2UQ1EO2S2VO3S2Wg00ocS2X!tm$e!s^%O1Q1ef0i201xpB0120!s>-!tm$10HS2Y!s<%f1f0O3O1i211y!sU$1!s[%S2Zp,1G!yM$!uM$p,1GO2Q28!t,$!t$&2VO1g010fS2[g011KS2\!t['!wn%:!sU/!s`/\!x;+f0O1O2!tE']Q27Q2Vg011jS2^Q2\!s%&!s}+23!t$':Q2Tg012PQ24Q2U!sx&2UO2Q26Q1E!t1'EO2OBO<O<f7O4S2_Q2Wg0133S2`Q1!z7$aQ10Q1RQ1BO2S2bQ2`Q!{Y%c!s?&2<O2S2dg013XS2ep,3apcO1!sD%g014;!s9'O2S2fQ2`Q1tO1S2g!t$'uO2S2h!s?$`O1S2i!s?'aO2S2j!tA$!{,$k!tA'!{6$l!sX$yO1S2m!sX'zO2S2n!sX$!u4$o!sX'!u4$p!sX$~O1S2q!s?'0O2S2r!sX$!y^$s!s?'UO2S2tg022CQ1hQ1jO2S2ug022eS2vQ1Kg016cS2w!sD'!yN%Q1kQ1hO3O2!#<}$Q1jQ1h!sD0jO3O2O2S2x!s5$eg016;S2y!w^$IO2S2zQ2w!uF$!{9${!uT'IO2!s?'JO2pB1000!s+%S2|!sK'!sY$}g017?S2~g017[S30!t&%f1O3pB0000i222Ha!yq$2S31Q2}Q2~!si'!t'/!sF$2g014Y!y_$Ef4O3S33Q2}!vH'VO2S34!tW&35g018?Q!}G'36g018`!uu'EQ1RO3O1!s6&2UQ19Q1SQ1Eg00BES37!s`'O2!t$$O3!t#'8g0199!sE%Q1dg019`g01:FO2Q2{eO3S39Q1KQ34Q2wQ2V!sl&S3:g01:lg01;H!te,;eS3<Q3;!td$^g01<[S3=O1Q1\Q3=!}s$PDS3>!~i$O2S3?g01=eS3@Q1e!sE%bS3Ag01>gS3B!s;'?RS3Cg01@1S3DQ3Dg01@QS3Eg01A1S3FQ!sQ&Q3CQ!sG$Q!sB%US3G!xy%B@S3H!td$RO2S3Ig01BcS3Jg01QFS3K!sA$4O2S3LO4g01CJS3MO7S3Ng01QiS3OQ3DO1Q3A!t:7Q!tQ9Q!tL$Q3LQ3JQ!tM&bO2S3PO4Q!t,%QQ!t$&g01>CS3R!sn9NQ3QO7O8O8g01E4!sK,!w<$Sg01EVf0f2!x0%FHS3Tg01FhS3U!|3%!s6$GHf0f2O2Q3UO3dg01H4!v1%f1O3O4S3Vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x!#7j$6!sr$0Q1Rf0O2S3WQ10f1!uh$!}k'R!tL$1!tw$bO2!||1!{}$6f0Q1af>fQO3i277__arith!t=$7Q1KQ2jQ1cO2ei282H7!s>$8i292H6!s2$9i2:2H5!s2$:i2;7__sat10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>2z9!s2$>i2?2H!s2%?i2@5cstr8!s5$@i2A!s5$!tO%Ai2B!s5$!tR%Bi2C!s5$!tU%Ci2D!s5$4!s5$Di2E!s5$3!s5$Ei2F!s5$!tO%Fi2G!s5$!to%Gi2H!s5$!u7%Hi2I4cstr!s4$Ii2J6heq_G!sD%Ji2K!s6$RZ!s6$Ki2L7heq_us!x,%Li2M8!s7$to!s8%Mi2N!s8$argc!s8$Ni2O!s8$env!s8%Oi2P!s}$L!t5%Pi2Q!s6%!tr%Qi2R5!tU$!s5$Ri2S9heq_CHEAD!s9$Si2T!sz$LSTR!s8$Ti2U!sZ$W!s5$Ui2V!sG$STR!t3%Vi2W!s8$VTOP!s8$Wi2X2H!vb%X!yg+p,2L0!yj$!#D,%!ym$S3XeQ3Xg00;3!sQ$m!#A_$=<S3Yg00>PS3Zg00?`S3[g00A5O1O2Q37!#BF&!#PG4PO1O1S3\!#NC'3]O2O3S3^!t/+Q3YQ3ZQ!sx$Bb!sx&Q2T!s{&3]O2!t$$LO1S3_!sd%`!sd8DRS3aO1O2!#P=&3S3b!sP8Ed!sM&envcO3!sJ8G6!sJ%2L0!sH:HF!sH%1W!sG:IU!uE'!#FJ%4brk!w>$1Q!v2$2O3!s\5Kn!s}&G!#=2$!wa%cO2S3dO2S3e!~x%3^Q3!#D|$<Q1gO1S3fg00ZVQ1gg00XUS3gg00SEg037GS3hg00[@S3iQ1g!#UT&O2S3jg0383!tK$aO2S3kO3S3lg00TYS3mQ3Zg039DS3np,2RZ!sZ%oO4S3pQ3TQ3fg03:VS3q!#VP3S3rQ3oQ!t?&RO2S3sn010!s#$20000S3tO3S3uf0!uC'KQ3`Q3dQ!s:%!s1$1KQ3bQ3c!s:&bQ3cg02nES3vQ1<f0O1Q1<f1O1!wH'<f2O1!#GX$!#>#&ff3!#6A$ff3f!w<$S3w!#6=$!sI,2f1!sI%2f0!w_+<f3O1!sA$!#>9'xQ3w!sB&4O1!t$$!sB&g02ncf2!tJ%f0n20!ue'1!uf$000i2Y2b!#Gl$Yi2Z2b!#8S$Zi2[1n!s1$[S3yQ!uR43xpB112Y!s+$Z!s+$[S3zf0Q1gQ3pQ3tg00RDS3{Q1eQ2TQ1S!z2%Q3lO2S3|!s4'oO2S3}O2Q1DQ!#\9%NO1S3~O2S4!zY$!#Kh%f0!sY'tO2S41O3i2\1z!tr$\Q!t6%3T!s+$q!sP'jO2S42!s4'kO2S43!}t&4O1Q1R!xn1!t:+!u#%f0Q!th$!tU$4!#DL$!t:,!sk+!sZ0!tQ+f0Q!t:A!t%=!#^6'!t$9!sy'f0!t,Sg03;3Q3o!zZ&0Q1R!sN%2wQ3}!sT$O2S44Q3r!|Z$T!tN5f0!tAG!w7&TQ3ff0!}'$!|x2O2O3f0!w|'}!ua/f0!sj%3}!w72!sM-!w`%!sE'!#Nm$!u?%T!u?'g01HS!s3%Q!#\J%!#[e$!#Zd$|Q1{Q!#Y%$!#W|$!#W3$!#Vl$!#V4$!#UQ$!#Tz$!#TW$2RQ2QQ2_Q2WQ2aQ2bQ2cQ2dQ!#O?,2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ2uQ!#LU&Q2zQ2|Q31Q32Q33Q35Q!#Lb$!{o%5Q!#LW'3~!#LW'40O2S46!#LZ/47!#Ku%!#LE$3~!#LE+!#L?%48!#L?/40!#L?149Q36Q38Q39Q3:Q!#J#,Q!#Iz-Q3?Q!#If%!#Gu;!#G,<!#H7@g01CjS4:g01DQS4!tM$!#HG%EO2S4<Q1gO3S4=!#HO%O7S4>!#HQ&Q4>O8Q3SQ3VpB212!#C#$!#?X$5!#Fa,KQ3WQ2w!z-&!#F\-1O2S4?Q2wf1!sB&!#FY13}fTO!#Cp$7Q44e!s0$!#E&$!#E?$:!s+$;!s+$<!s+$=i2]!#Ez%!t_%]i2^!s7&!tj%^!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#Bm$E!s+$F!s+$!#C:$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#Bp$Q!s+$!#CW$S!s+$T!s+$U!s+$!vb%WO3O6Q!#iy%4O1!||$g03<EQ3}O1O6!#5k&RQ!#4d1!#3i&40O2f0!}j21RO2S4@!#36&sO2g00d5S4A!sp$!}m~!}m}45Q47Q48Q!|V9!|S1g01=GS4!{q'!|]'R!#QTUIQ3JQ3I!{x&!sSD4:Q!|M-!|=;!#8v+1RO2Q46O2S4Cf!#IS$7Q4C!{aH!s+$]!s+$!{K~!{Kf2O6i2_1bn0112_0102010!#M5$_!s+$XQ43f2O6Q42Q4A!#;Q+!zh~!zh~!zhOQ!zcn!#7p$!#Ii'4D!zsH4D!zsU!t2'Q2w!ws+!#@u&E!{,,E!{,%!{#/X!s+$!{,~!{,~2O6Q3|g03<fQ3jQ3k!s8$!#6c%pO2g00bYQ3lQ3oO2O6O!#T<%i2`3_H!#Iw$`i2a2U!#7T$af1f0O2n201100001012!#CS%!sF$Xi2b3_H!s3%b!sSEc2_H!s2$c!sR=i2d1a!te$dQ1mQ3fQ!#Ob&>CQ3gg03?XQ3hg00Y!}=+O1Q3[Q3aO1O3Q!#P-+3O2Q3tO!#QR$!so-@mS4F!#PS+4G!sL$S4HeQ4Hg023?g02H^S4IQ3_Q!sQ+g024XS4J!#{6&g025=S4Kg0268S4LQ!#vS$!s%06O1S4MO1S4NO1S4OO1S4PO1S4QO1S4Rg01Y8S4SQ4R!#w6'2S4TO2S4UO1O3S4Vg02GIQ!#TJ-4IO2!$+3%3!#JW&!#XE$!#<p&19f0Q3_O2S4W!xm&4VO2S4X!#H%-3f!#Rr&9Q1iQ1:Q4UO1S4YO2S4ZO2S4[Q3f!sy+!#XU&!s}$\!s}%f0O2S4]!s|&_!#>K%4Z!tY,4\!#>;-!#~&2Q1i!#~#34^O!#~#14^O3S4_eS4`Q4_!#6gdg027aS4a!uQ+Q1i!uN&bQ4Z!#T]'4b!v9'9Q1!#@c$T!#4m-cO2S4dO2S4eO3S4fQ!#vY7!ur$!#vT+2ZQ4b!t%$!u}$4bO2Q4ZQ4eQ2^!sd'!s%/9!#uh9!s1/9!sS'!#yG$28L!s7%g028oQ19!|}%O4O2i2e1m!s]$e!s+$[S4g!uX$iQ2MQ4YQ4dQ2[Q!#w=K]Q4U!sZ$!#vx5g029SS4h!#v}+19g02:3S4iQ4R!vk$!xy%!{W$jQ4TQ4c!sq;1@!sn-Sg021`!sk&4j!|K'!#=-+!s~%!wq,kOBOBO<S4lOBS4mO<!#<[~!#<[/!#MiS!#;Q=g01T9S4nQ1!#nT$H!s/$!zw$oO3g01RoS4pQ!sG+!s/&H!w',qg01SVS4rQ1eQ4qQ4DO3O3S4sO3S4t!#<}'!#MZC!|-%W!#3p$!{j%uO3!#lq+iO1S4v!s]$7Q4f!#<UL!#<Ik!#:{%!#<Kk!#4~'Q4ZO3!$+C%Q4[O2S4wQ4AQ4Z!#56%!#4TiQ4a!#@_+!#76$xQ2wQ4Z!#UV%yO2S4z!sJ-eO2S4{!sJ$e!sJ&|O2S4}g02:VS4~Q4xQ4yQ4{Q4|!#4[,!#3S0!#^L$eQ2YQ10!#3@%!#>Z$!$'r&5!#J7%Q4@!#4i%!|`%!sw'2w!#3&/w!sw,2w!sw%S51!sz3!#5\&4mQ40Q40!#5v&!sT$3O<O6S54!#GI~!#GIN!#4B$1I6S55Q3=g01KTS56g01JBS57!sD%JkS58!u:$MO2S59Q!s?$Q!s:%26O2S5:!s4&1YO2S5;!}B$5<g01O:S5=O2!#3/&O3!#PG,OfS5>!sp$!s+$!#Hn%f2Q!#}-$2O2S5?O4f!#I1'O4!#ZOC!#I3E!#|R$!$@#$!$C+$5@O2S5A!#3<'!#|R]!#4a'5AO3Q3JQ!#[B$4<Q1=Q1HO1O3S5B!t8g!#5d%8O2!uL$L!#}a&5C!s},!#LP[!#6A,!ud@t!#L@1O8O8!#]RBi2f4__x!#kz$fS5D!zE%Q4?!}j$9f1!xi%EQ1JO2!s:$8f!#]u-Q19f3!#7S$5F!#M1$5F!#]~2!#}e1!s+$fS5Gf0Q1BQ1ifDfYfZO!#{a$7Q4}!#MX~!#MXE!#85s4zeO2O6Q4Vg02;?S5Hp,2spQ4UO2S5I!#Mf+m!#HZ&O2f0O6i2g1!sp%g!#H'%!#Ge%0!#G_%4]!$9l%!#GM1!sF&f0!sE&\!#9=u0Q1iQ4Z!y,&i!#8y$5J!#8R=50!#DE,!#82,!#Al~!#Aly!$17%!#@mN0f0Q4u!{}$126Q!#@X'5J!#@X~!#@X~!#@X/!zQ+ZO2eQ!#@M|4zQ4}Q!#=M~!#=MO5DQ!#4w/XfY!#4w~!#4w~!#4wJS5KO6Q4VQ5I!#kr$!#4F,Q19Q4]!#J7$5LQ1C!#4N9!#I[$!sM%M!sM,!#4Vy9!tF$!t;$N!#T,&BO2S5O!#4l%9Q4!#L<%5PQ5OO2S5Q!#4w@5NQ5P!#Se_4g!#Et+1T!#Q'$OBQ5OQ5O!#F#%5OO2!#5w~!#5wBp-0!uS355Q3=Q56Q!#Eh&L@S5R!s1&i!sK$!ve$S!#E\%4NO2S5TO3!sW+MRS5U!s1%N;S5V!s1&\S5WQ1?O1O2S5XQ59!sY'Q5:!s/'R!s+$!t%'!#]t+5YO3Q!#Fi$O3O3Q!#Fe8Q!#F`-!s+%!#F\$4O2S5Zf5!#FZ+f2!#G/15!sW05O2S5[!sW/O4O4f1!s[4!sU%3O2O4!#GWqG!uo%\!#F=g!s|%?O2S5]Q4pQ!s}i!#HN$!s+&!#Us&!t:&!v`$^O3!s?,5]!x%$!#Gq%XO2!#I&$!uh,!#Yl$5_!tiK!#H?U4DQ3JQ5^!t1&g01T\S5`!sX7f7O6S5a!tV/!v&FtQ4q!#KR%!#Kc'_O3S5b!#I,&8!#I,F!#H}$i2h4__x!#d7$hi2i4__x4!s4$ii2j4__x!sV%ji2k4__p!#Rv$k!~4610Q1Rf4!#dS&f4f5O3!#5p%!$O]%T!sE%!s0$!x+$cO2!wn$f!$SH,!$2k%5O2f8!#6Y'19f4Q4dO2!~y$!s5$f5!#J?;!#JE1!s+$h!s+$i!s+$j!s+$kf0Q1QQ2B!$@5%!$4U'BQ1if;fHfSfUO!#<a$7Q5Q!#BA~!#BA~!#BA0Q5NQ1C!#B>%!#<t0f!wI&4XQ4]!#NG$4]Q19Q4X!w=$O2O2g02<Sf1g00\CS5dQ3fQ4V!sa-]!#kG%2O2S5e!#O4%eQ5L!ws%012_f0Q4[!tA%!s[&w!s[&!}S$f!s[&f!tH$w!tH+Q5!#Yo$!#ZU$K!#G3$!s^%3O2S5g!s^&gQ5M!t;+\f0Q4Z!#Dv~!#Dv~!#Dva[f\!#Ro~!#Ro~!#RoM!yZ&ZQ!z,/N!$5W$!x_p!xS&S!t@,!z<%AO2S5hO2S5i!tM$h!tM$S5j!#5&'4eQ5h!tk&hQ5PO!|+$kQ4~Q5iQ5j!#5;&i!#Ce-4dO1S5lO2S5m!se/19Q5m!#AX%nO2!#E9@4ZQ5m!#E9b!#q>-5lQ4lOBS5o!uA$h!#E<&!uv$p!#eD?52!sY&5pQ5NQ5n!#Fye5mQ5o!#Fy,O<O6f>O4Q5k!#Fk~!#Fk=!s%%!uH0!#eb&IV!#E[&!#eJ'U!s+$XQ5:!#ET'!#G?'Q5;!sV-:!#El'!#En>?f!#Ey6!#D{&4Q5ZO4f4!#E{,3!#EV-!$A6Y!#@l96O6!#XNC4:!#Ci/5_Q4sO3Q4qO3!$/},!#End3!#D&'qQ4p!s<-2Q5@O1S5rO1O2!#DE~!#DE$q!t1'!#C}-g02=j!uQV!v]8!#G2'q!yG$4o!vh+!wn;8O6!#fhH!s+$f!s+$h!s+$i!#D;$i2l4__p!#<`$li2m4__p!#E%$m!{x91Kf4!$F%$!#Cb$1!#Cb+!{F%mQ1ef3f4!$[>%!#DE+4O2f7O2Q2vQ2wf3!#DJ'5cO2Q3_O2O2f9!#g^B!#D?3k!s+$l!s+$mf0Q2v!tE'9!s%'iQ1UO2S5sQ1VO!$Q^$2Q!yM$1S5tO2S5u!#8^%!sM$v!#7V%v!$+[%!uM%0!$|I&5v!s7%Q!#8m&!sV$F!#EY'iQ5vfCfHfZ!#EW'!uh$!t1&TO2S5wQ19Q5s!ul&!u&,5uQ5w!tM&w!tM:w!w/%!#FQ~!#FQ3i2n3Hx!$:B$n!s+$!$8vq!vA&5!$2X$!$27&!w}%x!vE4!xF%5x!x>%5tO2Q!#Dr+!vU:g!vU&i2o2Hx!tD$o!s+%!#EF%o!#:?%!$45%t!$3o$g02>NQ1]O1S5yg02?0S5zp,4segsg02@<S5{!%1F&bsbO2Q4VQ4RO4S5|g02A=S5}Q1]g02A_S5~!$~h$!$4K&S60!$X-%1dQ3T!$Y<$mQ3TQ3rf0O3S61Q3TQ61!$8}%4G!$Wo%1!$Wo73Q1mQ5yQ5|Q!tC$Q5~!sV&2!sV8!tX$i2p3Hw1!|N$pi2q2Hc!s2$qf1!tZ+Q3U!t'%!tR&oO3!~l+!sK'q!#|u%6!$rj$Q2w!$al$!$Ub%63Q5!sw+q!sA%S64!sR$S65!sL%Q65!~y$f!#P+'g03BA!t$%f1!$ak6!vg$!$3?%!tb&6!$+c$e!s+$[f!%<~2f2O3S66Q!$Be+!$em'!$Gcq4ag01X`S67!$2l'2EO2S68!tK-!%%[$69Q2X!$3e%67Q1:Q2wg020^S6:!$3Q34kQ2EQ2FQ2GO<S6;!#pQ~!#pQ`!#[}VDQ4:!#|3,6<!#=j'6<!$YCF!vy,!|^$!s5-1!$Y332FfQ!$Y3'69!#U}~!#U}~!#U}-68g02g=!#4Q+DfS6=!%@u&p,2php,6entryw!#4g%5rdraw!#e#'8Q!zo-1;!#4l$hTS6>Q6=O!}n$?O2S6@!vz$!$C/&!%CT%2iJQ!t=HO6S6AO2S6BO1S6C!$Z5%S6D!#4s&!#6d&Q!#6_%Q!sU%E!#6_'6F!#5='g02jHg02k\S6G!t0+1Q!u%&g02lWS6H!s3'mMS6I!s3$!uk+5S6J!#5g$S6K!#4b&L!s/'MQ3yQ!$mi&6JQ3og01[c!#@{$!%@N'!#?X+!%GX'2!$-]&!%Ga$5O!%Lk02!$]^&MO1!$IJ$2!s:&T!%9d$O2O3g01]9!$&Q'!$Ei$Q10!%CX$1!t/-3!%Ik$!t'+O2g009\!sa/G!sa'G!$?q+O2g01^P!$9D%1B!u>+!uO'!tA%!%C{%!#Cr&3g01bU!t&-!u4$!${|$RZ!t+/Q1\!#</$6N!s1%Q67Q1Y!yq%!#9&$O!#Dg&Q1:g03BaS6Pg03D=S6Q!%Bq,f1O3O1O1!tm$!%C;01Yf1!%C1%!#6$+!%3\,6Rf0!tF/Q1^!tc&SO2!#8Hs!#Vn'!t@&YO!%7w'RO2S6T!#8<4Q6:!sQ$RQ4@!s/+O<f>O4Q6T!sr$M!#9,-1:Q6?O1S6UO2S6VQ!zk,Wg034]Q6@Q6LQ6V!#I:$f1f1!#5S&!$;&+!}x-!#TP+6C!zX$40O2Q6KO2S6X!t}9!#:656?Q6!%?l&6UO2O<g035G!tX$XQ1dp-0Q6X!x\$!s1$LQ6XO3eO3O6S6YfGO4S6ZQ6!vZ%8Q69Q6;fIO4S6[Q69!#;%0`Q!#3B$\!z@%Q6CO2S6]!#;B8`Q6PQ!yc0Q6SO3O1S6^O!%@S%!vr$^O1S6_O2!#;uB`!z=2Q6S!%JI&6`!sx0`O1S6aO2!tS$!wy$b!u$'!x&$c!#avdp-0!$^cD!#s}X4:!$fH-!#<x%!#QE92O6!#=8Ak!xd$T!zJ,!#l;&!~[$6_Q19Q6a!}v/S6dfK!#=:+dei2r3H!%6+%ri2s3H!%6J%s!s+$!#=&$^i2t!$o8%!#du$ti2u!s7&!%5i$ui2v!s7&!%61$vi2w!s7&!$gj$wi2x3z!$p1%xi2y3H!s3&yi2z6cstr!%7J%zi2{!s6%!te%{i2|!s6%!th%|i2}5cstr!#?A$}!s+$!#NI[~4Hav!tG%~i303RW!t4$30i313Hl!s3%!tW%!#Ndqi322HlpB0132Q1]Q6N!#6Q/55Q1]!%Mf%!#6Rt!$Xk+:Q4LQ4L!}7%f?O2S6!#~M-6f!$F;$6gO1S6h!#8{%6eO1S6i!yq,S6j!%/++9Q6j!#7B%kQ!s?$!$Y/I6hQ6k!$WFQ6g!sZ$!%O@6!$WA0Q4iQ6fQ6j!sSLeQ6i!#6}&iO2!#7I5OB!#9T+BO<Q6j!uq$!sY%j!$,G-S!xK6@f?O3O2S6l!#:p+:Q6lO1S6mO2S6n!#:xA6lQ6m!t='mO2!#;$&n!#;$%6WQ6YfKO4!#8S2MO4!#8P26\Q!#8=:!#7b$!#7J%fIO2S6o!#7;/oO1O2!#8+6`!uf0MfL!uf%p!sd0p!sd%qQ2rQ6bQ!#7ifQ1!$?4\!#b#-3LQ4DO3S6qQ3IO3Q4pQ6q!$?ML!$b]'9!#S?+O2S6r!$vt$6r!$YI-!#Ba%f\O2O1O!#3y$7!sj/!sI,[!#Bv0S6s!sw&sO3!#N5$!%Dp$!#7k/!s+$!%IO$u!s+$!$A'$w!s+$!#Zb$y!s+$z!s+${!s+$|!s+$!#6b_!s+$~pB213!#6L/!$Z_y1:Q6P!z/&2!#?}%!#Fc9!sL'f1O3!#Fm7e!#7D$i331t!s1$!#\Y$!$Y+%i341ln101134!$yI$21134134!sR$4Q6NQ6RpB1134f!%eB&Q1Z!#Hm,!#A~3!%bb&3O1S6tO1S6u!u1$!#=\/g03D\!sj&!%Bm%!%A'+!#K4&4STR0!%Ge'!yA,v!$mk$3fQ4JQ1gg03F2Q!#ON6Q!#OI%Q!#OD%O4S6wQ4K!#D&5!#R&%!w0$S6xO3!$mn+4]!%78+_!tG/!$N4%Kg03GIS6yg03H_S6zg03IU!sv%1!#Qa%!tkG6!$r{$!$o5'!$`L$JQ1gf0Q6x!$s3$}!$o/16v!}]-!sX,!to1Q6y!%mA-!t]0!%lS23efn!tY&4KQ!x/%{!#5J$|!$p6,!u}6!#<t&}Q6zp,2kb!t'3O3S6}Q1s!sF/!t]IS6~O2S70Q6tO2S71O1O3S72!wj0!#St+!#W%&6}O1S73O2!s3$~O1S74O2S75!%kY%!yh+76!#eX'77!$s~871O1S78O2S79O2S7:Q!sP%1eQ79!wI+f0Q!sr+!$sR075O!$s9175O3S7;eS7<Q7;!sM'!to$=!sP'1WQ74O3S7>eS7?Q7>!$mM&:Q!%qU4!vI$3S7@O1S7A!t=-LSTRQ7AO3S7BeS7CQ7B!t='3O2S7D!sP'!#W^%73O3S7EeS7FQ7E!#BwA!t_&!z9$!x7/O2S7GO!%m]17GO3S7HeS7IQ7HQ!%m:,Q2P!y,,O1S7!%nA,2RZQ7JO3S7KeS7LQ7K!#D'+79!w8$!#9[,!$ub$9Q73!vl&MQ6uO2S7NO2S7O!sU$S7P!#CWJ79Q7O!$&Uk78Q7N!#DMQ71!sZ$!#CxH70Q7M!#DMK}!vD$DQ6~Q74Q7=OBQ6tQ6u!#Bo&u!%m=%BS7QQ76Q76!yO'6!#DH,!#TP$!#T@5!#Bh0iQ2j!#AT%!#C0%`!}Y&R!#B%%!zM%S!s?$!}e$T!s?'!x7$UQ2`Q!{E%V!s?'AO2S7W!#C?&`!#4_$7X!#SW&!xg$Y!#CR&!$jth!s%,!$L+0!$+1&V!s+$W!#3c'ZQ!$Jo'!$JiGZf2!$'\,!sC+[!$'gQ!$&%E>O2S7[Q!$w6+!s=%FO2S7\!$vw$!$%}2!#EMD!$w{'!$$W'5qO3S7]Q7[O3O3S7^!t@,!sP0b!sP$Q7\O3!tK/!$$ZYjQ!wt2!#7H$3!$#K$!#?r,!#3B'f!#BB$9f2f3O2f4!#Qk$!#9J&5E!s<$5!#90-!#b,&!$#x?jf0Q1aQ6u!|r$3Q1ifYO!#Vs$7Q7P!#Fl:!$<i-!#Fr/i353z!#Vh$35i363H!s3&!sz%!#Ft{!#FnvfQ1gQ7:O2Q4AQ79!#;y%!#;X$!#;7$!#:M$!#:$F!#9J-!#8t+!$mp&!#=M$_Q2wQ79!#mr$7`O!$n9,7OO2S7a!sG$O!sG&bO2S7cQ4~Q7_Q7`Q7aQ7b!$haA!$ym&!#9/$7Q!$;OB!sN'!$yJ%!$y?$!#6Xa7RQ7SQ7TQ7UQ7VQ!#5w'7XQ!#5dl!$O_6!#5p:!$YX&4RO1S7dO2!s?04R!s73Q!s7,UQ1eQ7Z!s@'!wl$e!$Zl+Y!$ZH,!#6_&!tL;7dO1!t#<P!~j$!sB%7e!sK4TO3Q5<!$[Z9!$[\?!$<a+!$Z^$6O2O4!#828!#88&8!$[f/8O2f8!#8J-f3!t%28!sP&7!$[a$O!$[cm!#tW$F!#sH$S7f!$Zif!t/%!$;H+!srf_!srm!uo%5rO2S7g!s}h!vh%6O2S7hQ4pQ!vdi!#=P-7g!#=E8!$A]_>!xa%i!#=E27]Q7h!$By0!$A^Y!#mN9:!$D]B7g!wo$!&$3&!$b8g3LQ7i!$_4$!%'MK!%&pg7!$aW&!ujB^!%&p7!s$1!#A`Xi374__x!sF$37i384__x7!s4$8i394__x8!s4$9!sV$k!#8H>10Q1Rf7O!$`=$Rf3O2S7jQ7!$R8$Rf!&Av'f:f;!#B[&f8Q19f:!#Bt4f:!#B_'f7f8O2f<O!$#W&Q1Kf?Q10f<!%|B%!t0$9f8!sJ%!%,8+9O!%,80!sz&f;f<O2f=O2O2S7k!#i7$7k!%,E>!s+M!$bPA37!s+$8!s+$9!#uM'2jQ7A!&G4'aQ1B!#De/?f@fAfDfTfYf\fjfnfoO!#CQ$7Q7c!#DwSpB2135p!#Di~!#Di{O2O6Q72Q!%-z&71!%/9$!#^;570O1O3Q6{O3g03JM!sW&0Q6t!%fy$mQ1eQ6|Q6vO3eQ3}f0O6Q6wg03Kkg02CoS7l!$430sp!&#F%!#X>&p,4HlauO7O6Q6Jg03MI!#a'G!$-H':O6!#J2%gi3:3TF!#h7$:i3;2T!w$$3;i3<2H8!s2$!$92$!%bz4X!%X?&Q!$B<$6J!$B<$!$eu$6JQ60f1f2g033IQ2wQ1C!$'^$!$^]y!#qw'@!#qw4B!#qw4!#qq=!#qI$!#po,!#VA%!#UN$!#U5p!#q+1!$YF,!%?Th5b!#9[9!s[B!#8M/!#89G!#7:,9f0!&&S$J!$LG%E!%uu2!#4_%!$g\'fO!s~%7!sU$!#M%&m!%j5:!$gW4!#3s%i3=3z!$%@$3!sK%!#4R$!#3nw!s+$!#QWl!ue'XQ6DeO2Q3of0O6i3>2H!#6=$>i3?2RW!s2$?i3@4Hav!ua%!uI%q!se%!wU$p!s+$qQ!$Lu&g03NdS7n!$Lz/s!$Lz462Q!sK%!}r$!$Lq'7oQ10!xD'!sO%4!sO$S7p!sI%Q7pQ10!#Wu$!s8%g03OD!$LnC!$7t&!tV%7o!y/$!$O9$0Q66!&b^14!#qj$Z!#~]%2EO2S7q!$'tw2\Q2E!$'a'3S7r!#7d%2F!tY+3S7s!$#[+!s[$!$:}$!#fS'\Q2\g03Od!#[@&:!&4B$!&S>$!wS$2\!$-6$g03P!$P>%!#lE%!$;0'!$MH%!$&16!$%i,7q!$%M%2FO2S7t!$%EA!$NF+f>O4Q7t!#5vU!#5jR!$ND~!$ND&!$8G%L!#Kgg!%@z$D!#6=O3LQ4p!s[,!#GRDQ!#ZM%R!$Y<$0f!#|E,!#Er%!#a?+3!#D+4!$Ot$CfS!#6D'7s!%yHL!$Ovj!t-%!#B\s!s+$XQ7rg03Pd!$Mo&!#A\2!$Ni4!#Aj17Hlaunch!#At%g02F7O<Q!$No26E!#y_5RQ!%mk$6?O2O2!#zN$RO4!$]@,s!#Qu$u!#A5$6N!#Bb+N!t1RO!t117u!~j%!$%J,g03R<!#Dz$!s~M2E!s~5Q5d!#5<&\!stPf0!ts92[f0!#E<'2!tq+6F!sH$f!#E=$?!s+4!#:\;!%~~0!&St$!sR-_Q4Gf0O6O!{F%pi3A3H!&Mm$3Ai3B2H!{u$3Bi3C2H!#i-$Ci3D2H!#;|$Di3E2H!sV%Ei3F1!{4$3Fg02TU!u~'3Zp,3Mr0g03SR!%tm+O1O4eo").
Qed.

  Lemma atrandom_ok : kentry_ok segs E0 Mr0 (KBlob (SA (fst (e_atrb RZ)) (snd (e_atrb RZ))) (ELit 16) K_RND).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof lstr_lo.
    pose proof RZ_range.
    assert (Hab : split_lit (e_atrandom RZ) = (fst (e_atrb RZ), snd (e_atrb RZ)))
      by (unfold e_atrb; destruct (split_lit (e_atrandom RZ)); reflexivity).
    set (ab := fst (e_atrb RZ)) in *. set (ak := snd (e_atrb RZ)) in *.
    pose proof (split_u E0 (e_atrandom RZ) ab ak Hab) as Hs. rewrite u_e_atrandom in Hs.
    assert (Hak : ak = 24 + AUXSZ RZ) by exact (e_atrb_off rseq). unfold AUXSZ in Hak.
    specialize (Hs ltac:(lia) ltac:(lia)).
    assert (Hst : estart E0 (SA ab ak) = usp + CHEAD - 16) by (unfold estart; cbn [a_base a_off]; lia).
    assert (Hl : elenZ E0 (ELit 16) = 16) by (apply elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl.
    assert (HE : eb E0 K_RND = at_random_bytes (ed_random rdraw)) by (unfold E0; cbn [eb]; rewrite Nat.eqb_refl; reflexivity).
    rewrite HE.
    split; [unfold flat; rewrite Hst; unfold usp in *; lia|].
    split; [rewrite length_at_random_bytes; reflexivity|].
    intros i Hi.
    destruct (at_random_off segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as [off (Hp & Hoff & Hmod & Hrd)].
    rewrite inp_argv, inp_envp, inp_rseq in Hp, Hoff, Hrd.
    assert (Hu : bv_unsigned (at_random_ptr sp rseq argv envp) = usp + CHEAD - 16).
    { rewrite Hp, word_add_nat, u64_lit by (unfold usp in *; lia). unfold CHEAD. lia. }
    specialize (Hrd (Z.to_nat i) 1%nat ltac:(lia)). fold bsb in Hrd.
    rewrite (AsanCeil.firstn1_skipn_nth _ _ (Z_to_bv 8 0)) in Hrd by (rewrite length_at_random_bytes; lia).
    assert (Ha : (at_random_ptr sp rseq argv envp + nat_to_word (Z.to_nat i))%bv = Z_to_bv 64 (usp + CHEAD - 16 + i)).
    { apply bv_eq. rewrite word_add_nat, Hu, u64_lit, u64_lit; unfold usp in *; lia. }
    rewrite Ha in Hrd.
    rewrite Mr0_visible; [| rewrite u64_lit; pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply not_argH0; rewrite u64_lit; unfold STR0, usp in *; lia].
    unfold FULL0. rewrite (wrap_above_sp inp mbase ph entryw sp rdraw) by (rewrite u64_lit; unfold usp in *; lia). fold bsb.
    cbn [rdn] in Hrd.
    destruct (stack_to_mem sp bsb (Z_to_bv 64 (usp + CHEAD - 16 + i))) as [b|] eqn:Hstk.
    - cbn in Hrd. injection Hrd as ->. reflexivity.
    - exfalso. unfold stack_to_mem in Hstk. fold usp in Hstk. rewrite u64_lit in Hstk by (unfold usp in *; lia).
      replace (usp <=? usp + CHEAD - 16 + i) with true in Hstk by (symmetry; apply Z.leb_le; lia).
      cbv zeta in Hstk.
      replace (usp + CHEAD - 16 + i - usp <? Z.of_nat (length bsb)) with true in Hstk by (symmetry; apply Z.ltb_lt; lia).
      apply nth_error_None in Hstk. lia.
  Qed.

  Lemma kimg_ok : kentry_ok segs E0 Mr0 (KImg (img_lo A) (img_hi A)).
  Proof using Hlau Hsp IMG bsb lim.
    pose proof usp_lo. pose proof (if_hull _ _ _ IMG) as (H1 & H2 & H3 & H4). cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    unfold Mr0, Mr, mrestrict. destruct (hid A argH0 E0 cs0 model0 (Z_to_bv 64 i)); [reflexivity|].
    apply FULL0_low. rewrite u64_lit; lia.
  Qed.

  Lemma rw_window_ok : kentry_ok segs E0 Mr0 (KWr (SA (ELit 0) (rw_lo A)) (ELit (rw_len A))).
  Proof using IMG hid0.
    pose proof (if_rw _ _ _ IMG) as ((R1 & R0 & R2) & R3).
    assert (Hst : estart E0 (SA (ELit 0) (rw_lo A)) = rw_lo A) by (unfold estart; cbn [a_base a_off]; rewrite edenot_lit, u64_lit; lia).
    assert (Hl : elenZ E0 (ELit (rw_len A)) = rw_len A) by (apply elenZ_lit; lia).
    cbn [kentry_ok]. rewrite Hst, Hl. split; [unfold flat; rewrite Hst; lia|].
    intros d m Hd Hdm. destruct m as [|m']; [reflexivity|].
    assert (Hu : bv_unsigned (Z_to_bv 64 (rw_lo A + d)) = rw_lo A + d) by (apply u_small; rewrite Nat2Z.inj_succ in Hdm; lia).
    apply store_ok_of_all; rewrite Hu; [lia|].
    intros x Hx. apply R3. lia.
  Qed.

  Lemma atr_ptr_eq : at_random_ptr sp rseq argv envp = edenot E0 (e_atrandom RZ).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve bsb segs.
    pose proof usp_lo. pose proof usp_fit. pose proof chead_eq. pose proof gap_range.
    pose proof len_av. pose proof len_ev. pose proof bsb_ge. pose proof RZ_range.
    destruct (at_random_off segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as [off (Hp & Hoff & _ & _)].
    rewrite inp_argv, inp_envp, inp_rseq in Hp, Hoff.
    apply bv_eq. rewrite Hp, word_add_nat, u64_lit by (unfold CHEAD, usp in *; lia).
    pose proof u_e_atrandom as U. unfold uE in U. rewrite U. unfold CHEAD, usp. lia.
  Qed.

  Lemma auxv_null_ok : know_ok segs E0 Mr0 (auxw (26 + 2 * RZ) 0 (ELit 0)).
  Proof.
    pose proof auxv_count_RZ. pose proof RZ_range.
    destruct (auxv_words_null la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn)) as [N1 N2].
    apply auxw_ok; [lia | exact N1 | rewrite edenot_lit; exact N2].
  Qed.

  Lemma init_kn_with_ok : forall atr, kentry_ok segs E0 Mr0 atr -> know_ok segs E0 Mr0 (init_kn_with RZ atr A).
  Proof using AUXW Hapc Hbrk Hfit Hlau Hlaunch Hsp Huid Hva Hve IMG RESX bsb hid0.
    intros atr Hatr.
    pose proof usp_lo. pose proof usp_hi. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof gap_range. pose proof chead_eq. pose proof length_bsb_sum. pose proof lstr_lo.
    pose proof brk_range as [B1 B2]. pose proof bsb_ge. pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    pose proof (if_ph _ _ _ IMG) as (P1 & P2 & P3). pose proof RZ_range. pose proof auxv_count_RZ.
    destruct uE0 as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8).
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    unfold init_kn_with.
    destruct stack_window_ok as [SW1 SW2].
    apply Forall_app; split.
    { apply Forall_cons; [apply kr_ok; rewrite U1; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U2; lia|].
      apply Forall_cons; [apply kr_ok; unfold eaddz, uE; rewrite mkAlu_denot, edenot_lit, u_add64, u64_lit by lia;
                          pose proof u_e_atrandom as U; unfold uE in U; rewrite U; rewrite Z.mod_small by lia; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_atr8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_sp0; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_sp8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U3; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U4; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U5; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_L1; pose proof L1_range; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_uid; unfold valid_id in Huid; pose proof (u64_range uid); lia|].
      apply Forall_cons; [apply kr_ok; rewrite U8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U6; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U7; unfold BRK_ASLR in *; lia|].
      apply Forall_cons; [exact SW1|].
      apply Forall_cons; [exact SW2|].
      apply Forall_cons; [exact argc_word_ok|].
      apply Forall_cons; [exact argv0_word_ok|].
      apply Forall_cons; [exact argv1_word_ok|].
      apply Forall_nil. }
    repeat (apply Forall_app; split).
    10: exact auxv_null_ok.
    9: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           reflexivity
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           exact atr_ptr_eq ].
    1-8: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           try reflexivity .. ].
    all: try (rewrite edenot_lit; reflexivity).
    1: rewrite edenot_lit, P1; reflexivity.
    1: rewrite edenot_lit, P2; reflexivity.
    1: rewrite edenot_lit, P3; reflexivity.
    apply Forall_cons; [exact Hatr|].
    apply Forall_cons; [exact kimg_ok|].
    apply Forall_cons; [exact rw_window_ok|].
    apply Forall_nil.
    (* the rest of the auxv (auxv_more) *)
    all: try unfold auxv_more.
    all: repeat (apply Forall_app; split).
    all: try (apply auxk_ok;
              [ lia
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                reflexivity ]).
    all: try (apply auxw_ok;
              [ lia
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                reflexivity
              | unfold AUXW, auxv_words, auxv_entries;
                cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
                first [ reflexivity | rewrite edenot_lit; reflexivity | rewrite edenot_lit, <- Hapc; reflexivity ] ]).
    all: destruct (Z.eqb RZ 1) eqn:E1; [|constructor].
    all: apply Z.eqb_eq in E1.
    all: assert (Hk : kb_rseq kb = true)
           by (pose proof E1 as E2; unfold RZ in E2; apply rseq_z_one in E2; unfold rseq in E2; exact E2).
    all: pose proof auxv_count_RZ as HC.
    all: repeat (apply Forall_app; split).
    all: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries, la, launch_auxv, inp, recorded_kernel; cbn [la_rseq in_kernel kb_rseq];
           rewrite Hk;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           reflexivity
         | unfold AUXW, auxv_words, auxv_entries, la, launch_auxv, inp, recorded_kernel; cbn [la_rseq in_kernel kb_rseq];
           rewrite Hk;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           first [ reflexivity | rewrite edenot_lit; reflexivity ] ].
  Qed.

  Lemma init_kn_ok : know_ok segs E0 Mr0 (init_kn RZ A).
  Proof using AUXW Hapc Hbrk Hfit Hlau Hlaunch Hsp Huid Hva Hve IMG RESX bsb hid0. exact (init_kn_with_ok _ atrandom_ok). Qed.


  Lemma init_regs_nth : forall n, nth n init_regs (ELit 0) = if Nat.eqb n 2 then e_sp0 else ELit 0.
  Proof using .
    intros n. unfold init_regs.
    do 32 (destruct n as [|n]; [reflexivity|]). cbn. destruct n; reflexivity.
  Qed.

  Lemma init_regs_ok : regs_ok E0 init_regs R0.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&:dp%1p%2p%3p%4p%5p%6p%7p%8p'2g00RbS10g00KPS11g002cS12g002>S13g003HS14O1O1O1S15O1S16g03TfS17Q15f0g03USS18Q15g009>S19g01:lS1:O3S1;O3S1<g01FHS1=g00eES1>Q1=f0O2S1?g00<DS1@Q1=Q!sx%1Q1;O3f0O3!s:$!s@-3!s@-@Q10Q11Q13!s%4!t|+A!s,%B!s,%CO1S1Dg03V6S1Eg03WCS1Ff4O2S1Gg00TYS1Hg00>PS1IQ1=g01WKS1Jf1g00YAS1KQ19O1g00lNS1LQ1Jg03XSS1Mf4O1g03YfS1NQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!uR02!uR$S1Og01FhS1PO3g02nES1QQ10f0O1Q10f1!tN$7OS1R!uy%f2O1f1!v1&g00<^S1Sg00JfS1Tf3f2O2Q!s/$1O2O3S1UpB1000!sc$SQ1Tf2f1!sI%2f!tr$!s}&3O1!sA$3!sV%S1VQ1U!sB&4O1!t$$!sB&g02ncf2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1WQ!ua3Q1V!vJ$1!s+$2!s+$3S1Xf0Q15f4Q1;Q1>Q1Sg01mgg01ngQ1TQ1Cp,5mbaseO2S1Yg01oD!s>'2spO2S1Zg01oaO2S1[O2S1\O1S1]O2!v4%p,4VTOPQ1]O3S1^eS1_Q1^!t8'05AS1`Q1`p,3uspp,5CHEADO2p,1WO2S1a!sn-STR0Q1aO3S1beS1cQ1b!sn+e_S1dg00f?p,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1eO1S1f!t2,1WQ1fO3S1geS1hQ1g!t/%Q!t&$gA!sp;3S1iO1S1j!t|-LSTRQ1jO3S1keS1lQ1k!ss/hI!tw+!sz/O3S1mO1S1n!sq,!v2%Q1!t6$oeS1pQ1o!sr/iMS1qg00j0!ss22S1rg00k0S1sQ1sg00kOS1t!}x%uO2S1vO1S1w!uw-GQ1wO3S1xeS1yQ1x!t6/knS1z!#30&!~m&{Q1Lg00ljS1|Q1{O1S1}Q1sQ1tO1!t\&g00mJS1~!sE%20O4O2S21O1S22!tH,2L1Q22O3S23eS24Q23!tI+Q1zQ!t7$Q1}Q1t!s}&Q!sp'5O1S26!sp/0Q26O3S27eS28Q27!sp1}!v=,29O1S2:!w}-envcQ2:O3S2;eS2<Q2;!sd5argvO2S2=O1S2>!sd-argcQ2>O3S2?eS2@Q2?!sd'!|A%3to!tF$A!s[-utopQ2AO3S2BeS2CQ2B!s['Z!sM,3uspQ1ZO3S2DeS2EQ2D!{d+mjS2F!yf&O1!v$-RZQ!s?/3S2GeS2HQ2Gg00o<S2I!xQ$!xj'g00D2S2J!ub$rO1S2Kg001`S2L!#8Z+S2MO2S2NO3S2Og00ocS2P!t|$S!sp%O1Q1Sf0i241xpB0124!s>-!#3g$0H!s9%!#5=$O1i251y!sR$5!sX%p,1G!zL%>!tj&O2Q1w!t#$!sz&2NO1g010fS2Qg011KS2R!tU'!wt%d!sU/!s`/R!xA+f0O1O2!sI'vQ2Ng011jQ2R!s%&!sw,q!sz'dQ2Jg012PQ1rQ2K!sr&2KO2Q1uQ2M!s7'!vE$SOBO<O<f7O4S2TQ2Og0133S2UQ!{h%Vg001DS2WQ19Q22O2S2Xg013XS2Yp,3apcO1Q!sD$g014;!s9'O2S2ZQ2UQ1eO1S2[!sI%Q1fO2S2\Q2UQ!{}%]!s?&26O2S2^!sX$iO1S2_!sX'jO2S2`!s?$mO1S2a!s?'nO2S2b!sq$!{N$c!sq'>O2S2d!s?$!|M$e!s?':O2S2f!sq$!yS$g!s?'KO2S2hg022CQ1YQ1[O2S2ig022eQ1Rg016cS2j!sA'!y1%Q1\Q1YO3O2Q1R!so$[Q1Y!sD0[O3O!vP$k!s5$Sg014YQ2KQ2Mf2O3S2l!tO'MO2!s1'NO2S2m!#<w%2ng018?!sZ%O2S2og018`S2p!t5&2MQ19O3O1!s6'KQ1`g00[fQ2Mg00BE!sb'O2!t&$!#=z'2qg0199!sE%Q1>g019`g01:FO2Q2j!te'eO3S2r!uY$mQ2jQ2N!st&S2sQ1:g01;H!tm,teS2uQ2t!|W+I6g01<[S2vg01KTg01JB!s@%MR!s-%N;!s-&\!}v%2g01JkS2w!sj$!#7O$O2O3Q!s8&tO2O3g01O:O2Q1~Q2vO1O3Q1|!s0$g01OfS2x!sz%PDS2yQ1Sf2O2f1g01=GS2z!~I$O4g01=eS2{!s5$g01PbS2|g01>gS2}!s;'?RS2~g01@1S30Q30g01@QS31g03[;Q!sN&Q2~Q!sD'A1S32!s?63[_S33g01AUS34!tm%QFS35!uK$4!um$RoS36Q!s9&!#4}%2O4S37g01CJS38O7g03\?!t-4Q33O5O6g01QiS39Q30O1Q!tV6Q31Q37Q38O7O8g01E4!sI+31O2S3:g01EVf0f2Q1>Q1=Q1P!{9&=g01GHf0!#E;$PO3dg01H4!tz$9f1O3O4S3;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#DO$9i2:4__x!#5E$:!#5-&!tJ%3\cf0!#F<$P!#F6%Sf1!#En+pB1129!s+$:f0Q1TQ15Q1;O2S3<!s4%fRO2fOO3i2;7__arith!tS$;!}h'!sK$QO2Q3<O3ei2<2H1!sH$<i2=2H0!s2$=i2>1H!s1$>i2?6__sat9!s6$?i2@2z8!s2$@i2A2H!s2%Ai2B5cstr7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!tv%Hi2I!s5$!ty%Ii2J4cstr!s4$Ji2K6heq_G!sD%Ki2L!s6$RZ!s6$Li2M7heq_us!wr%Mi2N8!s7$to!s8%Ni2O!s8$argc!s8$Oi2P!s8$env!s8%Pi2Q!s}$L!t5%Qi2R!s6%!tr%Ri2S5!tU$!s5$Si2T9heq_CHEAD!s9$Ti2U!sz$LSTR!s8$Ui2V!sZ$W!s5$Vi2W!sG$STR!t3%Wi2X!s8$VTOP!s8$XO!v^%>!xK$6f3Q18!y$$9Q1:g03]@S3=!s7%O2dO3O3g00RDS3>Q16Q1;!s+$!#No$<!z0,DQ1EQ1F!zE%HQ1I!#Of'2S3?!zI$120i2Y1r!{&$Y!sj'7!zL%Q1;O3!su&>Q1DQ3?!#=s%0f4!{E$!y9%>!s:%!sd'Og03NdS3@O3Q3>Q1J!s<$Jg03]cS3AQ1Mf3O1Q1uO2g02H^S3B!tg'!#QM0!sa$!u>%G!u7%!#Om$i2Z1e!tB$Zg03^Cf3O1g01X`S3C!t++s!s%|uO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO2Q!v{%4!v{&!w=$?!w\&!sA%5!sA&!#Wg0!sB%7!sB0!yU-8O2S3b!yX'=Q1Jf1Q!wz;!wf%[2H!#Rp$[!#VH'!t3%6!t3&S3c!yo%!#DE%R!sL+f1f0O2S3d!{-+2R!#UD$S3e!#>K%3f!s>&1f0O3S3g!sd,2f!{D$h!sd$S3i!#VQ%3i!sX&3f2O3S3j!#Uu&3_b!t@%f1!#Us8\1m!z%$\!#Ua$!u#&3f!uU$\!#UM$f0Q1Mf8!uR$!tx%k!t=%!s=,O3S3l!{u$Dp,2sp!v}$!w'-:!w?%i2]1b!t8$]g00\CS3mQ16g00[@S3n!}M$dQ1Mf9O1!}}%o!~Y'6f0!#3;%2MQ1:O3S3pO3!~6&3>!t[$u!s+$@Q16Q!ss'!#I$$S3qQ!sU+3Q1WQ!#Wo%!sN+!{]$O2S3rQ3p!#NC,5Q3pO2O2!#4o+!tk$f0O6f9g03`ES3s!t}$!tu'9!tu/Q!#5,$2M!#5,%!v@$6!t1$!#5$,3@O3S3tQ!~=%1O1Q3!#Wp%!w%%2!w%&!vp03O2!#YJ$!#5>$[i2^3Hlt!s3$^!#5Q$!#5L53p!#5L$!#4l$CQ1MQ3pO1S3u!tB/3u!t>&!x>+!#5o%[!s+$^!#5{%:f0f7f6f1O9!v<'!|S$3BO2g03ahO!#<C$[!#6E,[!{2'cQ!#6@'D!wM$CQ19O2S3v!yR,3bf0!w|&]!|Y4d!sg%2pQ3eO1!|I'w!s7$gO!}N+h!v}&x!|9'x!sH$j!sY'g03cB!|2?!tM$!#Pw%!|,'w!w#$5!s+$4Q3k!sy$lO1Q!{6$Q!zu,!wt'!~R$yQ3v!zr/!yD%6Q3t!s:%f!s`$!yf0!w~+o!w~-1Mf:O1!v/'!sL/q!xL0f!y_&!#Kf$2Rf2!xE$!v:&!ti&!|9,3O1O2O2!ts&1!w~$!yc,f0!t91!|G+t!|G%z!yo2t!tJ1Q1t!tK'3m!sm$P!s+$=p-0f0g017?g01U@S3{n0112]!#6p&!#;O$!|Z$@f2O6Q3{g02d5S3|!u='8!yS%g03cf!y^'O3S3}Q3}O3f0O2!#?d,!um+z!ua&d!{@5!vv4!uc+sf0!#4I$!ud,S3~!ug$s!}p+S40!un-s!}v+O1S4!w}$3~Q40Q4!wN9Q1s!wQ$!wS@3!tn;!wV%1O2S42!wX2!sB%!w]3!s<&!y/'!}E%}O2S4!#3v/Q42!vNX!vQ+S44!vV245!te'!vY$O1S46!v^&7!to1!va$O1S48!vf+9Q2RQ45Q47Q49!vf;!vi+S4:!vnPr!vY2!#5t$S4;!tf-!#5z$S4<O1S4=Q!zM,!tT%r!t;&Q!#i9%!#hO$!#gL$!#f]$!#eo$yQ1xQ!#cH$!#b\$!#a|$!#aD$!#`m$!#`M$2HQ2GQ2TQ2OQ2IQ4=Q!#Vv-2MO3S4>O1S4?g03dYS4@Q4<Q4>Q2PQ!#]1%@Q2RO1!v:$!#_I%2RQ2Rg03O!s9&Q1d!#ll$!#<$$3Q3gg03P!#@E%!#4k%!#5c%S4A!#]Y%2S!s/+O<O3f>O4Q4?!tt$;Q2j!s@$LQ1BO1S4BO2S4C!tc,3CQ1dQ2jg020^S4D!sy,3aQ4!#cb&!s]%EO<f@O4Q4CQ2VQ2XQ!#^4-ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ!#[M&Q2lQ2nQ2oQ2qQ2rQ2sQ2uQ2tp-0!#Ww&!#Wu&Q!#WT%Q!#WM%Q2|!#U&6g01RKS4F!#UF8!#U]9!#W'%B@S4GQ!#aF&4HQ36Q4HO4!#U{$6Q!#VL%g01T\S4I!sr7f2O6O8Q3:Q3;pB212!#<s$!#L:$8i2_4__p!#U:$_p-0Q4>Q3{!#;R$f1!#Tm,_f0Q3{fA!#6<%;Q3{e!s0$<!s+$=!#=k&212?!s+$@!s+$A!s+$B!s+$C!s+$!#PW$E!s+$F!s+$!#P|$!#Tf$I!s+$Ji2`4Hlt!#PP$`!t0-K!s+$L!s+$M!s+$N!s+$O!s+$!#Pn$Q!s+$!#QU$S!s+$T!s+$U!s+$V!s+$!#Qd$X!#@W6!#4m>44O1S4J!#4i2K!#4i%46O1S4L!~}&M!#4e/48O1S4N!#4a'OQ2RQ4KQ4MQ4O!#4a;4:O1S4P!#8MW3D!#8H$Q!#4m03D!#8C13D!#8>&!#832Q!#83X4JO1S4R!vD3S!vD'LO1S4T!vD&U!vD1NO1S4V!vD+W!vD$SQ4UQ4W!vD=PO1S4X!vDYE!vD%Y!vD2E!vD3E!vD;Y!vDZRO1S4Z!vD3[!vD'TO1S4\!vD&]!vD1VO1S4^!vD+_!vD$[Q4]Q4_!vD=XO1S4`!vDYF!vD%a!vD2F!vD3F!vD;a!vDZZO1S4b!vD3c!vD'\O1S4d!vD&e!vD1^O1S4f!vD+g!vD$cQ4eQ4g!vD=`O1S4h!vDYG!vD%i!vD2G!vD3G!vD;i!vDZbO1S4j!vD3k!vD'dO1S4l!vD&m!vD1fO1S4n!vD+o!vD$kQ4mQ4o!vD=hO1S4p!vDYH!vD%!#Ke0Q3H!vD3H!vD;q!vDZjO1S4r!vD3s!vD'lO1S4!#Kp$S4u!vD1nO1S4v!vD+w!vD$sQ4uQ4w!vD=pO1S4x!vDYI!vD%y!vD2I!vD3I!vD;y!vDZrO1S4z!vD3{!vD'tO1S4|!vD&}!vD1vO1S4~!vD'5!t6$4{Q4}Q50!vD=xO1S5!#LQX3J!vD$5!#LL13J!vD3J!vD:5!#L7Y4zO1S53!vD254!vD'|O1S55!vD%56!vD1~O1S57!vD+8Q2RQ54Q56Q58!vD<51O1S59!vDYK!vD%:!vD2K!vD3K!vD;:!vDY5!uW$;!vD3<!vD&55O1S5=!vD&>!vD057O1S5?!vD+!s>$5<Q5>Q5@!vD=9O1S5A!vDYL!vD%B!vD2L!vD3L!vD;B!vDZ;O1S5C!vD3D!vD'=O1S5!#?v$S5F!vD1?O1S5!#9E&S5H!vD$DQ5FQ5H!vD=AO1S5I!vDYM!vD%J!vD2M!vD3M!vD;J!vDZCO1S5K!vD3L!vD'EO1S5!tT%S5N!vD1GO1S5O!vD+P!vD$LQ5NQ5P!vD=IO1S5Q!vDYN!vD%R!vD2N!vD3N!vD;R!vDZKO1S5S!vD3T!vD'MO1S5U!vD&V!vD1OO1S5W!vD+X!vD$TQ5VQ5X!vD=QO1S5Y!vDYO!vD%Z!vD2O!vD3O!vD;Z!vDZSO1S5[!vD3\!vD'UO1S5]!vD&^!vD1WO1S5_!vD+`!vD$\Q5^Q5`!vD=YO1S5a!vDYP!vD%b!vD2P!vD3P!vD;b!vDZ[O1S5c!vD3d!vD']O1S5e!vD&f!vD1_O1S5g!vD+h!vD$dQ5fQ5h!vD=aO1S5i!vDY!}_$S5j!vD2Q!vD3Q!vD;j!vDZcO1S5k!vD3l!vD'eO1S5m!vD&n!vD1gO1S5o!vD+p!vD$lQ5nQ5p!vD=iO1S5q!vDYR!vD%!#cY13R!vD3R!vD;r!vDZkO1S5s!vD3t!vD'mO1S5!#e/%5v!vD1oO1S5w!vD+x!vD$tQ5vQ5x!vD=qO1S5y!vDYS!vD%!#o+13S!vD3S!vD;!#meXQ5sO1S5{!vD3|!vD'uO1S5}!vD&~!vD1wO1S60!vD'61!vD$|Q5~Q6!#mq;Q5yO1S62!vDYT!vD$63!vD2T!vD3T!vD:63!vDZ{O1S6!#mW26!#mW&5}O1S6!#mS%6!#mS060O1S6!#mO'69Q2RQ65Q67Q6!#mO<62O1S6:!vDYU!vD%;!vD2U!vD3U!vD;;!vDY64O1S6<!vD3=!vD&66O1S6>!vD&?!vD18O1S6@!vD+A!vD$=Q6?Q6A!vD=:O1S6B!vDYV!vD%C!vD2V!vD3V!vD;C!vDZ<O1S6D!vD3E!vD'>O1S6!#]|$S6G!vD1@O1S6!#WK&S6I!vD$EQ6GQ6I!vD=BO1S6J!vDYW!vD%K!vD2W!vD3W!vD;K!vDZDO1S6L!vD3M!vD'FO1S6!#FZ$S6O!vD1HO1S6!#@%&S6Q!vD$MQ6OQ6Q!vD=JO1S6R!vDYX!vD%S!vD2X!vD3X!vD;S!vDZLO1S6T!vD3U!vD'NO1S6!{8%S6W!vD1PO1S6!t_'S6Y!vD$UQ6WQ6Y!vD=RO1S6Z!vDYY!vD%[!vD2Y!vD3Y!vD;[!vDZTO1S6\!vD3]!vD'VO1S6^!vD&_!vD1XO1S6`!vD+a!vD$]Q6_Q6a!vD=ZO1S6b!vDY!v{$S6c!vD2Z!vD3Z!vD;c!vDZ\O1S6d!vD3e!vD'^O1S6f!vD&g!vD1`O1S6h!vD+i!vD$eQ6gQ6i!vD=bO1S6j!vDY[!vD%k!vD2[!vD3[!vD;k!vDZdO1S6l!vD3m!vD'fO1S6n!vD&o!vD1hO1S6p!vD+q!vD$mQ6oQ6q!vD=jO1S6r!vDY!{Z$S6s!vD2\!vD3\!vD;s!vDZlO1S6t!vD3u!vD'nO1S6v!vD&w!vD1pO1S6x!vD+y!vD$uQ6wQ6y!vD=rO1S6z!vDY]!vD%{!vD2]!vD3]!vD;{!vDZtO1S6|!vD3}!vD'vO1S6~!vD%7!$79/Q6xO1S7!$7='72!vD$}Q70Q72!vD=zO1S73!vDY^!vD$74!vD2^!vD3^!vD:74!vDZ|O1S75!vD276!vD'~O1S77!vD&8!vD071O1S79!vD+:Q2RQ76Q78Q7:!vD<7!sR$;!vDY_!vD%<!vD2_!vD3_!vD;<!vDY75O1S7=!vD3>!vD&77O1S7?!vD&@!vD19O1S7A!vD+B!vD$>Q7@Q7B!vD=;O1S7C!vDY`!vD%D!vD2`!vD3`!vD;D!vDZ=!$A42!v>'?!$?@67A!$?@+!$;f2!s|/C!$@}/!$;xz!th/!s%~sf!${3$7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7c!wW$S7dO1!v0&1SQ1`!s%~1`Q1dfAO1Q2L!$je%!s0~!s0~!s0~!s0JM!#3h$eQ4@Q7!$C9'SQ1`f0!sN,!}~$4S7fQ!s%~f!xC&O1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87!vS$!$G&?4AQ7cQ87Q2QQ!$}]/s!sL$dQ7fg03eBS88Q7bQ86!sO>Q88Q7aQ85!sJC`Q84!sJC_Q83!sJC^Q82!sJC]Q81!sJC\Q80!sJC[Q7~!sJCZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJB!#>T$Q7g!sNAfA!#;q&!%39'!$/@$<!s$a!$TM47eQ2I!#CC%!s%~sf!%I8$89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8!#e]&j!#@`T!s%SdfB!#A8~!#A8~!#A8~!#A8Q4BO2S8X!$\,4Q4DQ8WQ!#@UU!s%P!x5%O1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO!#>$B8VQ8!#:hB8UQ8!#:hB8TQ8!#:hB8SQ8!#:hB8RQ8!#:hB8QQ8!#:hB8PQ8!#:hB8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:dAQ8EQ8f!sJCDQ8e!sJCCQ8d!sJCBQ8c!sJCAQ8b!sJC@Q8a!sJC?Q8`!sJC>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJB!#=a$Q8Y!sNAfB!#;1&!#@P'!$#F$<!s$a!$l|%!$lq'8X!$lqPUfIO!%LI%Q1dfI!#9N$!$m/[S!$m24x!sZ$!s+%!$m>$f1!s6EyQ1Sf1O2O4O4O4f!$mz'O4!$m|A!$m`?Q!$m[$19O2g01Bc!%E],2!s%'4O1!s$&2S8x!$my%!$mw&!tCWg01T9S8yQ1SQ!s+~!s+~!s+$x!v[&!#?['S8zO3Q!s'~!s'bS8{g01Cj!u-&4BO2!x<J!$tRUQ8{!$tB9Q!$t=93O6O8O8!$tA<pB0129!s+$_!|k&!}^$f0O!#Hi~!#Hi&f!#Hd~!#Hd~!#Hd~!#HdT!#gp~!#gp+f!v'~!v'j!s0~!s0iMO3!$~0+4!$~0'!s+/!%T'&!$~B$Q1dfTO1f:fAfBO!%R8$!$~M9i2a7__sat1!$}`$ai2b2z!%=u$bi2c2H!s2%ci2d5cstr!%S[$d!s+$!$~sS!s+$!$~k~!$~k5!s+$3f0O1n0112301020111123!%vG&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%jM$212!s+%0f9!%Ob'!s7$!%S=%Q3?g00_^Q1I!%LH$6!t8%!sz$!%M=$101f0O1!s\-]!s+$^Q1LQ1J!%ak'!&58,g03ef!s?&!t@%0120!sz&1!sz2!#>J$]!$1w%3y!%U>$g03gAQ1Nf0O2O2O3!%c:$Yg03hV!t{$NQ1FO3eo").
Qed.

  Lemma SINV0_sp : forall E M, SINV0 E M -> uE E e_sp0 = usp.
  Proof using Hfit Hlau Hsp Hva Hve.
    intros E M [H1 _]. rewrite <- u_e_sp0. unfold e_sp0, eadd, escale, uE. rewrite !mkAlu_denot, !mkMd_denot. cbn [edenot].
    rewrite (H1 V_S1) by (unfold NX0, V_S1; lia). rewrite (H1 V_S2) by (unfold NX0, V_S2; lia). reflexivity.
  Qed.

  Lemma u_e_band : uE E0 e_band = usp - 8388608.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. rewrite APS.e_band_eq. unfold eaddz, uE. rewrite mkAlu_denot, edenot_lit, u_add64, u_lit64.
    change (bv_unsigned (edenot E0 e_sp0)) with (uE E0 e_sp0). rewrite u_e_sp0. change ((-8388608) mod two64) with 18446744073701163008.
    replace (usp + 18446744073701163008) with ((usp - 8388608) + 1 * 2 ^ 64) by lia.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
  Qed.
  Lemma u_e_bandlen : uE E0 e_bandlen = 2 ^ 47 + 8388608 - usp.
  Proof using Hfit Hlau Hsp Hva Hve bsb.
    pose proof usp_lo. pose proof usp_hi. unfold e_bandlen, esub, uE. rewrite mkAlu_denot, edenot_lit, u_sub64, u64_lit by lia.
    change (bv_unsigned (edenot E0 e_sp0)) with (uE E0 e_sp0). rewrite u_e_sp0. apply Z.mod_small. lia.
  Qed.

  Lemma allowA_init : allowA A E0 cs0 =
    [(pagedown (img_lo A), pageup (img_lo A + (img_hi A - img_lo A)));
     (pagedown (shadow_off A + img_lo A / 8), pageup (shadow_off A + (img_lo A + (img_hi A - img_lo A)) / 8));
     (pagedown (usp - 8388608), pageup (usp - 8388608 + (2 ^ 47 + 8388608 - usp)));
     (pagedown (shadow_off A + (usp - 8388608) / 8), pageup (shadow_off A + (usp - 8388608 + (2 ^ 47 + 8388608 - usp)) / 8))].
  Proof using Hfit Hlau Hsp Hva Hve IMG bsb.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    unfold allowA, cs0, init_acs_of, init_acs_of_with, init_vis. cbn [a_vis a_ghost app flat_map allow1 fst snd].
    unfold sh_lo, sh_hi. cbn [fst snd]. rewrite u_e_band, u_e_bandlen.
    unfold uE. rewrite !edenot_lit, !u64_lit by (unfold KHI in *; lia). reflexivity.
  Qed.

  Lemma abytes_init : A_bytes (allowA A E0 cs0) <= vis_cost (img_hi A - img_lo A) + vis_cost BANDLEN
                      /\ vis_cost (img_hi A - img_lo A) + vis_cost BANDLEN <= LIMIT.
  Proof using Hfit Hlau Hsp Hva Hve IMG bsb.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4). pose proof (if_shadow _ _ _ IMG) as S1.
    pose proof usp_lo. pose proof usp_hi.
    rewrite allowA_init. cbn [A_bytes fst snd]. unfold vis_cost, BANDLEN, LIMIT, source_alloc_limit.
    replace (img_lo A + (img_hi A - img_lo A)) with (img_hi A) by lia.
    replace (usp - 8388608 + (2 ^ 47 + 8388608 - usp)) with (2 ^ 47) by lia.
    assert (P1 : forall z, z mod 4096 = 0 -> pagedown z = z) by (intros z Hz; unfold pagedown; lia).
    assert (P2 : forall z, z mod 4096 = 0 -> pageup z = z) by (intros z Hz; unfold pageup; lia).
    rewrite (P1 (img_lo A) I3), (P2 (img_hi A) I4).
    pose proof (pageup_minus_pagedown (shadow_off A + img_lo A / 8) (shadow_off A + img_hi A / 8) ltac:(lia)).
    pose proof (pageup_minus_pagedown (usp - 8388608) (2 ^ 47) ltac:(lia)).
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    pose proof (pageup_minus_pagedown (shadow_off A + (usp - 8388608) / 8) (shadow_off A + 2 ^ 47 / 8) ltac:(lia)).
    unfold sp_window_lo in *.
    split; lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
  Qed.

  Theorem init_cs_ok : cs_ok segs A NX0 LIMIT SINV0 argH0 fs E0 cs0 R0 FULL0 model0.
  Proof using Hapc Hbrk Hfit Hlau Hlaunch Hlim Hmb Hsp Huid Hva Hve IMG.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#02lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g04<]g007OS10g00<DS11g02>NS12g00RbS13g00KPS14g002>S15Q!s%1g003HS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g04>7S1?g04>nS1@O1g01QiS1AQ!sH%BO3S1CQ10Q11g00ljS1Dg01h0S1EQ1=g04@BO2O1S1Fg04A:Q!sj%4AnS1GO3S1H!sb%Q!t:$CGS1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg04D;g04E5S1M!s\$O1S1Ng04ElS1OQ1Kg04FIS1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg04GGQ!sn-Sg00mJS1TQ!t=%UO3S1V!sV/H=!sV/WQ!sI%X!sI/I7S1Y!uG&!sD$Z!uG-!v_$[g04IoS1\!sL&T!s>&]O3S1^!vw+<^S1_g04Jo!tB/`p,3limO3S1a!t#'=g04Kf!sL/bp,4brk0O3S1c!sM/L[!sM/d!sM-e!sM/MV!sM/fp,5mbaseO3S1g!sK$_g04NQS1h!xL&09>S1iO3S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!tO$CQ1ug04Od!x/&p,1Ag04Q=S1vg0435S1wg04RLS1xg04S_S1yp,2fsg00>PS1zp,3cs0g03WCS1{g04U2S1|Q1@O<S1}f!t1&!t:$HQ1tQ!s:%!s1%0Q1JQ1s!s:&!s1%0Q1RQ1r!s:&!s1%0Q1VQ1q!s:&!s1%0Q1XQ1p!s:&!s1%0Q1ZQ1o!s:&!s1%0Q1^Q1n!s:&!s1%0Q1aQ1m!s:&!s1%0Q1cQ1l!s:&!s1%0Q1eQ1k!s:&!s1%0Q1gQ1j!s:&gQ1jg03j2!v]-p,2php,3IMGO4!sW$0g001DS1~Q1ig03kBS20p,1AO1O2S21Q1~Q!s7'g03lTS22!sE,3O2S2!sn%~Q!s?'g005^S25g001`S26Q15Q!#3|%27Q26Q1:O1S28O2S29O2S2:!z,'_g00D2S2;!tA+Q!se&!s%2;O1S2<O1S2=!s~%>!s,%?O1S2@O2S2AQ!zA$2B!t#%Q2;!tn+Q!sH%C!sH&DO2S2EO2S2F!z6%24Q2F!vb%!s1&0Q2:Q2E!s:&!s1%0Q2BQ2D!s:&BQ2Dg04V!s?$!v,4JfS2GQ1<!|q'2S2HO2!sK$Hg005AS2I!sV-4W\O2O2O2S2J!u5-H!u/&K!u/&L!t}&JQ2L!tU&JQ2Lg03;3!t8'1!t[&1iQ2HO2S2Mg016cS2N!sv$5Q!wX&!vo$OO2S2PO2S2Q!t%&MQ2Q!t%&MQ2Qg04Y!uU&g03mfg03o6p,1AQ!|z'O3S2RO1S2SQ2Ig040NS2Tg01oDS2U!wH-!yy-VO1S2WQ2Tg041bS2X!s=%YO2S2Z!vB$YQ1wO2S2[!td&ZQ2[!td&ZQ2[g04ZI!{J-Q1vQ1wQ1xQ!~m&!tl+Q1{Q!~^$g04[bg03hVQ1zg04]<g04^QS2\!u=&1O1Q1{O3eg00eES2]Q1Dg04_aS2^!#7N$2^O1O2!#7s%2^!w~$a8Q!sh1!sM&3eg04bLg04c!#4z&!tF%e@!u#%y!tq-@Q1|O6g04fT!sq+4eg00RDS2_Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2]!sJ%O2S2`Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g04gb!tU%i:!t8'Q1@O3eQ2]g04jJS2a!v_$!u^%2ag04k8!sv$!s=%3eQ!t`1g01FHS2bg03NdS2cQ2cO3S2d!t{&!#=n$pB1000!t|'dQ2`pB0000Q!#>;%fqO6!t>$bg04kk!ti+2cO3Q1J!se%!tH%LQ1Q!#<Y$m?S2e!s7$L!#3T&Lf1Q1OQ1KQ!#>A,f!za$fO3Q10g04mYS2g!#>i$n:S2h!zU%!sK%i!sI%oYS2jg00knS2kQ1Kf0O2g0503S2l!{+,m!{}'51ES2nf0O1g052`S2o!sK,pQ!t;$!s%$~g0546S2q!|7$54SS2r!~?&sQ2rO2S2tQ2GQ1<g01i0S2u!#A7$f0O3O2S2vO2i212iv!vg$1S2w!u+%x!#3A&yO2i222rx!sG$2O2i231l!s3$3g055bS2z!#4\,Ug057:S2{Q26g002cS2|Q!s%A!#7{&}O1S2~O1!s$3S30O2p,4VTOPO2S31Q1~!s5&!uP%!#?2'2S32O2S33O2S34!#5J'!sS+@O2S35!#5N$36O2S37Q10Q34Q36Q!xf4Q1QQ!xQ$2yO2!ut%S38O2S39f!s[$10Q31Q33Q36Q39!yg%f!s:,g0586S3:!v<-{Q!to%;Q1~Q32g059LO2S3<O2S3=!#7K+!sA$:HS3>O2S3?!u$&!u5$A!tE$=Q3@Q!tV%=!s7$;Q3<!s:%!tV,!s:&g05;@!#=S>!zV%0S3BQ3Bg00kOS3C!w@%DQ!z\-3EQ2jQ!sL$!s%UDO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3P!xz3Qg05<PS3R!te,S!#7w$3EQ3S!v3&EQ3Sg05=bS3T!w@$!#>>7!s%:2|!s/$!zU%3UO1S3VO1S3W!zZ5!tf,XQ!}Y-3Yg05?=S3ZQ1LQ38!#JP%g02T:S3[!yv,1QO3!wI$!~/$!#3?&!#K#+3\!wg%Q2kQ1K!s>'2S3]!w_0^!yw'n!sI'1!t]0_!t/'w!t%-`O2S3aO2S3bO2Q2]!ta%O2Q3[Q3\Q3b!#5r$g01I6S3cQ1Kg01hPS3d!#3I$g00[@S3eQ1<Q2U!|s+6!w,O!w&&fO1S3gO1S3hO1S3i!w%9jO2S3kO2S3lQ!tE&!t;'2?O1S3mO1S3nO1S3oO2S3pO4S3qQ!u1$Q!u+'!s`'IQ3kQ!sN%rO2S3s!sy,!sn%tO2S3uO4S3v!#N5$3wO3S3xQ1LQ2ii24!vg$!~v$4g05?WS3y!x3/Q3qQ3wQ3[Q2NQ1i!#7'+MS3z!tZ'qO3O2S3{!#Kq%!#C''G!tY$u!sM2|Q2@O2!~l&}!sX03{!sB/~Q!#Dk0Q3|O2S4!#46's!s7&!#Hf$IQ3|Q!tR$!#CP'!#7C'!{e$42O1S43O1S44O1S45O2S46O2S47O2S48O2S49O2S4:!y_$g019`g01:FO2S4;!yf$}Q4:!yf$_Q3kQ1_!u0+f0!u/-4<i251z!vs$5S4=!zT$_g01mgg01ngQ32Q2U!#8D&2spO2S4>g01oaO2S4?O2S4@O1S4A!#B2%_!zU'4AO3S4BeS4CQ4B!s~%Q2IQ2Ip,3uspp,5CHEADO2p,1WO2S4D!si-STR0Q4DO3S4EeS4FQ4E!ti'0e_S4Gg00f?p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4HO1S4I!t2,1WQ4IO3S4JeS4KQ4J!tr&!t&$gA!sp;3S4LO1S4M!t|-LSTRQ4MO3S4NeS4OQ4N!ss/hI!tw+!sz/O3S4PO1S4Q!sq,!v2%Q4QO3S4ReS4SQ4R!sr/iMS4Tg00j0!ss22S4UQ3DO2S4VO1S4W!u`-GQ4WO3S4XeS4YQ4X!sw+Q2kQ13Q14Q18O1S4ZO1S4[g00lNS4\Q1DQ4[O1S4]Q3BQ3CO1!tC&Q1T!s@&^O4O2S4_O1S4`!tA,2L1Q4`O3S4aeS4bQ4a!tB04[Q4\Q4]Q3C!sx'!sp'cO1S4d!sp/0Q4dO3S4eeS4fQ4e!sp1]!uw-gO1S4h!w_-envcQ4hO3S4ieS4jQ4i!sd5argvO2S4kO1S4l!sd-argcQ4lO3S4meS4nQ4m!{-'!{v%3to!tF$o!s[-utopQ4oO3S4peS4qQ4p!tA'>O2S4r!sP'3uspQ4>O3S4seS4tQ4s!{I+mjS4u!yK&!#Ku'_p,2RZQ!s?/3S4veS4wQ4vg00o<S4xQ4X!xf-2;Q4GQ4UO1S4yQ27O2S4zO3S4{g00ocS4|!~y$!~|&O1Q1_f0i261!#ET$6!s>-!~v%0H!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%]!tS&O2Q4W!t#$!sz&4zO1g010fg011KS4}!tR'!w]$4G!sR/!s]/}!x&+f0O1!#DQ%6Q4VQ4zg011jQ4}!s%&!sw,T!sz&4GQ2;g012PQ4UQ4y!sr'yO2Q3DQ27!xI'!vB$~OBO<O<f7O4S50Q4{Q4xQ3S!#@h%3WO1S51Q4GQ!#AM'1S52O2S53Q4|!tP&2j!uC$~g05@8S54Q3QQ51!t6&51O2!sd+Q52!s='2O2O<S55f?O4S56Q53!tI$E!tI$7!u=$l!tA,7O2S58!tA5Q54!uL&4~!sW+Q5!u['!s^%9O<S5:fAO4S5;Q58g0133S5<Q!~,$5=!#W#%4`O2S5>g013XS5?p,3apcO1!sD%g014;!s9'O2S5@Q5<Q4HO1S5A!sg'IO2S5B!s?$cO1S5C!s?'dO2S5D!s?$LO1S5E!s?'MO2S5F!s?$PO1S5G!s?'QO2S5HQ5<!w@0I!sE&!wI%J!s^$kO1S5K!s^'lO2S5LQ5<!v]0M!s^'!v-$N!s^$gO1S5O!s^'hO2S5P!s?$UO1S5Q!s?'yO2S5Rg022CQ32Q4?O2S5Sg022eS5TQ10Q2N!s?'!|A%Q4@Q32O3O!#?a$~Q4?Q32!sD/4?O3O!u9$UQ4@!}#%4YS5V!#\3$fkO3S5W!tP&2@O2S5X!s4'KO2S5Y!#KR$S5ZQ5V!#^w15[!sQ'!#a?'Q!se,CO2S5\!#U9&!sk%]g016;S5^!|+$8O2S5_!#B:&!vO$`!sd'8O2!s?'9O2!sl1a!sK'!sY$bg017?S5cg017[S5d!t&%f1O3!#VL$i282Ha!~9$8S5eQ5bQ5c!si'!t'/!sF$fQ5V!~'$7f6O3S5gQ5b!wh'zO2S5h!tU'iQ5V!#QN/5j!sO%!#RG'!v+,35O2S5k!u>1lQ!v#&OO2S5mQ!ut,O!ut,P!ut3n!u7&!u_&O!u_,!uY'o!uY1P!uY3pQ5VQ32Q3>O2S5q!tq'!yO$!s1%>!s1,!zD$r!tQ1s!xz$0!xz0tQ21!xl-AO2S5u!s]1v!tF$k!sW&w!t0'kO2S5x!sb-;!sK,!{z$z!sm1{g018?S5|!sM,}g018`S5~!{`&2@!#Ec$60O1S61!s<&3kQ2Ig00[fS62Q2@g00BES63!sn+64O2Q5yO2!#]1&S65g0199S66!sK%Q4;!w_'@O2eS67O3S68Q10Q5zQ2NQ5y!s@$O2S69g01:lS6:g01;HS6!uM,6<eS6=Q6<Q5|!vf26>Q!t~+!s@,IQ!u#$Q63!sU1O2!w0$!t},?Q66!sI/Q!to%@!to$uQ2NQ2A!to+AQ6:Q6;!tP3BeS6CQ6BQ5|!y<+6DQ!v{+3>!v{$O!vu+2!to&3>Q63!sY'O2!yR$!ti,EQ66!sC%!vc,3>O2eO3S6F!to$rQ2NQ3?!sf&S6G!to&!tT+HeS6IQ6HQ5|!}006J!vT+!s>+!vR,!sQ1KO2!}E$!th,LQ66!sJ,!vQ&M!t`$k!t`$5!vQ+N!t`%!sx1OeS6PQ6OQ5|Q!#AJ&6Q!vO,27!vO14y!tl'7Q63!sY'O2Q4z!te/RQ66!sC%Q4;Q5`!vG$S!te$hQ2NQ4z!s^&S6T!vG&!tL+UeS6VQ6U!yw$!#7[/6W!yw-2!yw7!sU1XO2Q2C!tf/Y!yz$2!yz3Z!th$\!yz$C!vO+[!yz'!s|1\eS6]Q6\!tn$!#o5%6^!th-H!tb1!sI'_O2S6`Q2K!t_/a!t_$H!tY,b!tY$Y!tY$K!tY+c!tY'!ss'deS6eQ6dp-0p-0Q!#Ch'!s%>3cg01<[S6fg01IVS6gg01JBS6h!#<J$MRS6i!s1%N;S6j!s1&\S6k!#Xx$2S6lg01JkS6m!sw$OO2O3Q!sf$Q!s9&MO2S6n!s:1LO2S6oQ!t'$Q6l!s='HO2S6pO3S6qO3O3O3Q6g!s_1PO2!s7'!sb+nO3S6r!sN1IO2S6s!s4'!#NZ$O2S6t!s~%g01KTS6u!s['t!sP'CO2S6vO3S6wg01O:S6xO2S6y!{7$1TQ6fO1O3S6zQ1D!s3$g01OfS6{!sm$!s+3g01=GS6|Q1_O1f2!sA'!s6&<g01PDS6}Q1_f;O2S6~O4O4f<!so1!sT&7Q!sO%9O2S70!sM%!sA%!s[7!sQ$5O2S71!sA,!tF'!sE&<O2!sa'!so-1!so63O2S72!tg:8!sK&:O2S73!tgH6O2S74f4!sO,S75!s^1O4S76g01=eS77!s<$g01PbS78g01>gS79!s;'?RS7:g01@1S7;Q7;g01@QS7<Q78Q!sL&Q7:Q!sB$Q7<g01RK!s?:A1S7=!sB;US7>!xB%B@S7?Q1_!}/%7@g01RoS7AQ!s<%1iO2S7BO4g01CJS7CO7O6S7DQ1AQ7;O1Q!t29Q!t,'QFS7E!t,$|Q17O1S7FO2S7GQ7Ag01T9S7H!sO%SVS7IQ1_Q7@Q!sX%!#gR'2}O1S7JO1S7KO1!}K$!sH%42O2S7LO3O4Q!th$8S7M!th,!vQ8!s=<!uII!tj,7F!}<$7NQ7AQ!u<$Q!u7515Q!u/%O!u/%S7P!sC&3WO2S7Q!u20R!u2Bg01>CS7S!sB:T\S7T!sB7f>O6!uLG2|Q3VO1S7UO2S7Vg01CjS7W!uE02|Q3fO1S7XO1S7Y!uz%Z!u;'7S7[!wGD!u68Q!u1:?!u1I1!}=$\Q7WQ7@!t\&S7]O7S7^!y$~!zz$2IoS7_!tZ$N!|E&3jO2S7`O3S7a!y6<2|Q!v_%O3Q7\O3S7b!x{+!u&[!vH@Bg01BcS7cQ7a!t8&!t6D!swAQ7c!w6/d!|RJ!s^%\!s^+eO8S7f!ulF!s|@V!w0$B!s|+g!sua!#5l$!#q#H!#|]+5!s+`!#qr+5Q7U!#q_6!s$aS7hO2S7i!wF$!zC+!#4x%j!vX+k!vXaQ!wO2l!sua!|i%i!|i'0!#6G$m!u:$N!{-hL!u#2n!#4rZ!{\F!#4]$8O2S7o!t?+p!saBo!sa$G!#6e,q!|yJ\!uQ0O8O8S7rO8!s$%S7s!s1'O8O8g01E4!ss,<O2S7tg01EVf0f2Q2]Q2bg01FhS7uO2S7vQ!$1x%1GHf0f2O2Q7uO3dg01H4!u]$if1O3O4S7wi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#g'$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!#i2$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#ZV$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H4__p!sC%Hi2I4__p!sB%I!#L-M60g01U@S7x!#MS%7y!#kD%3!#N/'f!wY$zf4!#Mz,7{Q!sP+6Q2IQ7zf8!sF/|Q10f>Q2Nf9f:O2O2S7}Q10f@Q2Nf3!#C~%~O2S80!sp+Q2Uf9!#:d$8!#Q:+f>O2f5O2S8!t,+!#[_%8!#b?-f7O2S8!tN'84!sP'!tq$=!#[E$85Q1~Q7hf<!#dB&f!#Wb$Q1~Q2UQ7h!~G$S86f=O2Q85!#du%1i!sX%~f<f=O!#e#'f<!sc$!#\|-!s+;S87!sMGpB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q5zQ5rQ6XQ6KQ64Q3>Q3?Q35Q3!$6B&Q2C!$Ay4Q5yf6f<f>fDfEfFftfvf}p+01@p+01Vp+01_OJi2J7__arith!|S$!$E-&5y!w:&8ei2K3H21!sE$Ki2L3H20!s3$Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H16!s3$Pi2Q3H15!s3$Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!tC%Ti2U3H1!tC%Ui2V2H!tB%Vi2W2H!tA%Wi2X2H!t@%Xi2Y2H!t?%Yi2Z2H!t>%Zi2[2H4!s2$[i2\2H!tI%\i2]2H!tH%]i2^2H!tG%^i2_2H!tF%_i2`7__sat!u3&`i2a!s7&!t8%ai2b!s7&!tU%bi2c!s7&!tr%ci2d!s7&!u7%di2e!s7%!vq&ei2f!s7&!tQ%fi2g!s7&!tn%gi2h!s7&!u3%hi2i!s7&!uP%ii2j!s7&!tx%ji2k3z1!sD%ki2l3H!s3&li2m5cstr!t]%mi2n!s5$!t}%ni2o!s5$!uE%oi2p!s5$!ue%pi2q!s5$!t3%qi2r!s5$!t$%ri2s!s5$!ts%si2t!s5$!u;%ti2u!s5$!u[%ui2v!s5$!u{%vi2w4cstr!s4$wi2x3RX!sA%x!s+%i2y6heq_G!s<%yi2z!s6$RZ!s6$zi2{7heq_us!#8x${i2|8!s7$to!s8%|i2}!s8$argc!s8$}i2~!s8$env!s8%~i30!s}$L!t5$30i31!s6%!u,$31i325!tU$!s5$2i339heq_CHEAD!s9$3i34!sz$LSTR!s8$4i35!sZ$W!s5$5i36!sG$STR!t3%6i37!s8$VTOP!s8$7Q88e!$3G%3lO2S89g00d5S8:Q3kQ!$/e$!$/$$!$,}$!$,6$!$+H$!$'U$!$&?$!$%S$!$$s$!$$;$!$#d$!$#A$4wQ4vQ!#zj$!#yM$5;Q58Q5=Q5>Q!#w},5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ!#tf&Q5WQ5ZQ5[Q5]Q5_Q5aQ5eQ5fQ5gQ5iQ5jQ5lQ5mQ5nQ5oQ5pQ5qQ5sQ5tQ5vQ6>Q6?Q6@Q6AQ!#iQ$6DQ6EQ6FQ6GQ!#gx$6JQ6LQ6MQ6NQ!#fL$6QQ6RQ6SQ6TQ!#d{$6WQ6YQ6ZQ6[Q!#cE$6^Q6aQ6bQ6cQ!#b&&!#<\+3cQ6fQ!#^s+p!#_Y0FO2S8;Q6vO3S8<O3Q6x!#^r/8=!#^r&!#^g4!#[^%2O2S8>f3!#[O+f3!sM072!sC3!#]P0!#\='8?Q!#[}%!#F\XNQ7c!#Gl&!#LCN!s%b3nO1S8@!#KI38AO1!s$SS8BO2!#SF&I!u@02<O1S8CO2!s9->O1S8DO2S8EO3Q8EO3!#Y^'S8F!#JJ`i!#K>/S8G!sua\!su2H!suam!#S`08I!#L8Zp!#Z/:5O6O7S8J!t#,!#Lz\_!uy'`O3S8K!#O2&!sa@8KQ7Wg01DQS8L!xx-7O2S8MQ1<O3S8!vn'!#L`$!s$%Q7tQ7wpB212!#;i$:!s+$;!#K%$!#Jy$!#Jq$!#I@$S8O!#I20~f2Q2UQ8BQ62Q62Q8CQ8DO2!s'$O2S8PO2S8Q!#FV%3O2S8R!s[$f4O2S8SQ1~Q86!s?%T!#FM+5O2!#GW$U!s:+Q2Uf5!#HL%V!$#V$8VQ2PO2!$#X0!#F4KHS8Wf0Q23Q32!#E''!#EG%fqfrfzf{p+01[O9S8X!v5$JQ10Q5xQ2NQ3k!tJ&S8Ye!sC$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$!t,%Y!s+$!#=y$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#=h$d!s+$!t^%!#Pd$g!s+$!#Fz$i!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#>|$q!s+$!#@-$s!s+$!#Q9$u!s+$v!s+$!yL%x!s+-y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#>C$!#?F$2!s+$3!s+$4!s+$5!s+$6p!#>U%YeO2S8ZO6Q3}eQ3[Q3~Q49!$7%%1iO2S8[Q3[Q40Q48!$Hz0!$Jh+f0!$;/%5S8\!#?4~!#?4~!#?4~!#?4y!s%2!#?C%!#x=1KO2S8]!#x@3!sC%JO2S8^O3S8_!sH'qQ8<!#y02!sf,sQ6pO3S8`O3!#@U'g01L@S8a!s1&iS8bQ!#r8&8cQ6t!#zm'!sJ$Q8c!#@p%d!s|'!#yp'q!tg'GO2S8e!tV%!#A>%!#y618f!#AB>!#v]2!#vm78O2S8gO4O4f8!#A/-h!#y^+!#Ai$1!sF/!su,!s{87O2S8i!sy3j!#xg572!sJ1k!t$+75!s@/O4O4S8l!#BlC!#mf_!#`A&!#mH$PQ!#u608m!#m0Z!#u6R!$%J%8n!#u6>2|Q7XO1S8o!sS%pO3Q7jO3S8q!u&-r!u&C!#A{bj!#f>08s!#A{e8n!su+t!suDn!#D3e!#@\$8MQ14Q1:!|i%u!tR+v!#ha}!#g~&S8w!#C|::O6S8xO7S8y!{+M!#Ch&8n!#Ch%z!y'-{!#hH-!#B|S?!s+$@!s+$A!s+$B!s+$C!#CB$!#7D>!#d\'!#c_,8O2S8|!#C/$}!#di'8~Q!#e[08|f7!#e1,90!#Cs%6O2S9!$57%f8!#_T$92!#Cw%5O2S93Q!s6$f6Q29O2S94!#D/+!s6$5f?O2S96Q1~f8Q81!#CoE!#c7fH!#DD$!#bn$35Q32Q2C!#DP2!#?E+6f<frfy!#D[$Rp+01W!#De$AS9!#\G$J!#?u-!$D/$98!#Dc~!#Dc~!#Dc~!#Dcf98eQ89Q8ZO6Q40eQ3[Q41Q47!#DM3s!#DG,99!#DG~!#DG~!#DG~!#DGl!w:$!#AS$!#AN+}Q1_f1O2S9:!#>|B!#Ta-!#6_?!#=%$!#ZoW!$~4C!s%23m!#ZAD!s$AS9;O2S9<Q7@O3S9=Q7cQ!#UG'!#8LB!{,&86f0O2S9>!{:$IQ9;!#FY$9?Q2Uf1!#S7$9@!$Rr/<f0!#RF&{O2S9A!s~$JQ1~Q9?Q3kO2!#4K~!#4K~!#4K~!#4Kf!$tx%kO2!#4S,1e!#4J3If0!#j/&pO2S9BO2Q46!#4]&!sU'o!sU+Q3kf0!sJ1!#4~~!#4~~!#4~,^Q27Q45O2S9C!$[t+45!$[t'!ue%!#>,+S9D!$[t/45!$[t39E!$[t/!sh0!sF$F!#6F0!$^[&8O3S9G!#St~!#Stf!#Sk2sQ!#ko$!#lA&!#R3'!#SX+s!#T'28eO3S9HQ8;!#R?1!#R=,9I!#R==8>f5!#QG,5!#Pe2!sC=!#Qd&5Q7!sC&!#Pt-!#QW+!sM+!sc0}Q1_f4O2S9J!t23!#Qc/9K!#Qc~!#Qc'!#OT-9L!#OTCF!#Ovd!#OID!#jhE!#iqR7O6S9MO7S9N!#=:N8K!$9q&oO2S9OO3S9P!#OX244!z+%Q!$6h,!#M2e!#Lx6!#Lo65O2!$2t/9RQ1~f3Q8PO2S9S!#LV%!z0$T!$33'!#LV$UQ1~f4!#Lr$V!#LE+!s6$Wf:O2S9X!#7a%2Uf6Q3jO2!v%&Y!#5,3!#LL]!#L:&!#L7'!#i^1<fsftf{f|p+01]O<S9!#=C$JQ1~Q3r!tY$S9[!#>N~!#>Ntji38!$+O%!#<g$!$'u$!#L2~!#L2q[eQ9BQ8:Q3o!#K_~!#K_~!#K_~!#K_n!#K\2!#8y$!#8p+!#\0[9O!#waG9OQ7WQ!#wC,!#5/:!#u`+3o!#A8$3o!#t2&9\f!$2H$JQ9\!#VX~!#VX~!#VX~!#VXg\eO2O6!#I/+7e!#?8$O4O4Q!%AA2vQ1U!%AA1Q!%A<+vO3O2S9]O!%A<@!sM&^Q2!%>o'9_!sX09]!sB/`Q!%A<19^O2S9a!s='s!s7&b!#P<&^Q!tR$!#85$cO2S9dO2S9eO2S9fO2Q!%@Z$9_Q9f!#K<&rQ4=!#4C~!#4C~!#4C]5VQ3!%Vf$!}<'rO2S9g!$}_0!%W0%9hO2S9i!#=C-Q5|!sg+!$}9+r!$rV/!se+jO2Q9h!#?a+Q66!sC%Q67!%MU$9iQ2NQ9h!$rM%!$y0&!sg'keQ9k!#KS~!#KS5!$NSK!$p&'Q76!#HYC!$hJD!$f`BQ!$dmE!$cV~Q!#]/+aQ!#Fh$lQ7AQ!$bx~!#9|+l!#9|&!t1+!$aJ/s!#n-{D!s+$E!s+$F!s+$G!#HL%B!$TtQ7{Q7|Q7}Q!$SS/IQ81!#GY%mQ!$SC39mO2Q!$S,'!$QU~!$QUC9i!$QU+9j!$QUK9h!$QUE!wf$!$QJ&9h!#8U%n!#<a$K!s+$L!s+$M!s+$!#I8~!#I8o!s+$!#>Y~!#>Yqn!$KG'sO2S9oQ8:Q3r!$34~!$34~!$34~!$34y!$J[,!$IQD!#Ycg!#YAC!$DVD!$Cwg9P!#K-HP!#K-1!#8E[HS9p!wB1QQ8RQ8SQ8TQ!$BP/IQ8V!#7I%q!#Ky$9q!$BQ`9rQ!$B&-9gQ2NQ3r!#Lv's!#Lk~!#Lk~!#Lk~!#LkgseO2S9tO6Q9_eQ3[Q9`Q9eQ!$Aw$9aQ9d!#J?+!$A^~!$A^~!$A^~!$A^~!$A^-!$>x,!$<DD!$;@D!$9^f!#hfE!$8\e!$7tD!$6eQ!#hv$zQ9O!$>k-9uO!$6b~!$6b=8~Q90Q91Q92Q!$5R$94Q!$54&9m!$54~!$54-Q!$4D8rO2S9v!#6}~!#6}~!#6}~!#6}gveQ9oQ!#6~$a!#6~$bQ9c!#6r+!$41~!$41~!$41~!$41~fO1Q!$4#l!$1s$!#CQ'!$1sF!$1i$9?Q2IQ9@Q3o!#B5/12<Q!$1O2r!$1O~!$1O~!$1O~!$1OorO2!}^-b!$1O'r!yT$!$1O0uO2S9w!$1O7t!sU+Q3r!$1O~!$1O~!$1O<9CQ9DQ9EQ!$0;1!$0-~!$0-h!$-v,!$+tD!$'{~!$'{p!$'AP9P!$'A&tO2S9xO3Q7cQ!$''~!$''&9RQ9SQ9TQ9UQ9VQ!$%y'9Y!tZ$!$%ooQ!$%@-!}?$!t2,S9y!$%H~!$%HupB!$%=~!$%=zyeQ9wQ8:Q3t!$%=~!$%=~!$%=~!$%=~!$%=lx!#]5Hx!$%=Tt!$%=%t!#[E'z!$%=+z!#KQ~!#KQ~!#KQ~!#KQgz!$%=$!#@u'c!$%=,g05@ZS9{!$%B-O2O6O6!&IG'5A;S9|O6Q3[Q3^Q3ag05BPQ2jQ3]!&;F$9}!~Lqg027aQ3^Q1~Q4GQ3]O1S9~!&,J$:0!&129]Q9~!$xx%9~O2S:1!&1=/59O<Q!&3_'9}Q1~!sW$!sz$2!sz?:1!&27'O<f>O4Q:2!&4K%53Q55fAO4!&3;+58Q5:fCO4!#4RG<!uS$!#uY&~O2!#4eZ!&-o&nO3!$y0~!$y0~!$y02u!$Kx3pQ6v!$Kf'!$Kd+!$vxM7!$v\$71O4!$vT'9Jf8Q!$ui18kf8Q8hO4O4!$JZ~1!$sq&3VO2S:3!%cl?!%k}03gO2S:4!#^$,!#_xC!#8a88x!toHhO2S:5Q7WQ8p!#8B+!tAC!t#?8M!$sh/!sr`!$sC%M!srg:5!$vG/!sra4!$w;0:6!wl[w!uwBGQ7cQ:!x|+7S:7!#dkN!$x7+:8!#d^~!#d^>!$NQ'4!$sm%!&-D,Q10f9Q2Nf6f!&+z$1~Q27f3!%Wm$3Q27!%Wl'9!$&3$:9Q:9!$NH+8O2S::Q1~f8f9O2O2S:;Q1~f7!s@%<!#e\~!$NV%!$,'$!$+}$!%WG87Q9~f6f>f[f]fsp+01Up+01^O@!w:$JQ:0!#?|$!$+L~!$+L2!#A\ei396cstr!%WY$3!%Sc%!s+$!#Alj!tz%yO!%St$!#Atk!s\$_Q3[Q3_Q3`!#[7&j!zq$~f0!&bb,!#[5~!#[5~!#[53!#fS~!#fS~!#fS;!#5V@!#Xi$XO2S:=Q!%Io-!#6>I`!s[0!$q}I3Xf0!#4t$3jf1!$qd2!yl+fjO!%[g$!$Z>$j!z,-!#ME~!#ME~!#ME~!#MEf!&mw,g05CfS:>O6!&|2%!&j9%!&ZI$!$Oi'w!&i~%!$r32t!%#W,:?!~w~!~wrg05E<Q9?Q9;O2S:@Q!&Sd'!s:+A!$Bs&q!s:,BQ9;!&Sr,9;Q9?O2S:C!sR&:BQ9!&Su&:DQ:BQ1_!#L38mO3S:E!#4?8!#hB~!#hBX!$FW;!$qS2!%F+'s!&@`+p!$qD3;O3S:F!#LX%!%F5/^!s/'e!$qb%Q!&?,3:G!#L{>!#Lu%6!$qQ&!s1$!$p9+f2!%CF,:H!%Cf4!sT-!sk+!#MZ'!sC-S:I!sF2!tI,74!sc%!$qX-O4S:J!#M~~!%<,%!#Ms<!%BY$O3S:KQ!&8^0:!#m'Bg02=j!#IAN!#yNCWQ9<!#_j'!$q;88O6S:MO7!&7nQ9!&7nC\Q7AQ9=!#Je'O7S:N!#KzC!&-iD!&-<C!$2p,!%@d-!#KDc!$Q4%i3:4__p3pB013:!}l?!#KL'2!$rw+6O2S:O!#KV-S:P!#5m%:Af7O2Q10f8!$sX'!#5>+!%]`&5O2S:R!sG&!&RN$S:SQ93Q10Q83f=O2S:T!%@k%Uf7!%1>$:U!#p-k!#KY$!$Q[%pB113:!$s1$!#7F&fOQ9;O!$sA=Of<fPftf{!$QM$]O?S:!#?5$JQ1~fN!%2g,!#Ke:!#?|v!$s9[;3z!%zX$3;!s9$!#Ao$!$$Q~!$$Qtt!%2z1!s:&|O2e!#@+,vQ1U!$$h+!#?q~!#?qrQ:@Q!#>j7!#>]~!#>]~!#>],!#=B,!#;DD!#9}CQ!#7M~!#7M7!$AO-!#7Mj!#7ED:PQ:QQ:RQ!#6<$!#62'IQ:U!$5j2!#60sQ!#5G1r!#5G~!#5Gqp!#5@~!#5@~!#5@'!$6k/!s:%9^!s:$!#tm$w!#tg/Q9|O6!#u?+i3<1H!sv$<i3=3RX2!z&$=i3>3RX1!s3$>f1f0O2n200100001012!s/$00!s`'?2Y!#?&$?i3@2Y!sk%@i3A2Y!sj%A!sj?013<!t2EB2T!t2%Bi3C2T!t2%Ci3D2T!t2%D!t2cQ1NfmO!'IG7N!'IG$10Q2i!s+$m!s+$!'Mg/Q2qQ2sg05E^S:W!'SB'2Q2v!#RO%!'-&$2!s$%!s8$2O2!$;d%!'dz$!~,$~Q1w!#S'+p,4H!s@$`fY!xP%1wQ1`!s_'LQ1UQ1Lg05FoS:XQ1zQ1Tg05HKS:Y!'PY$!sn$3Q2!'C/$UO2Q1SfiO6Q!sU$g05I]S:Z!'T1+S!'S_&!'R=%Q2gQ:Yg05JoS:[Q1zQ2r!'R8$f0!sT$S:\O3Q1TQ:YO1!t>,!tl,!sh%Q!sc1Q1Qf0O3S:]!sc69{!sW8!'B/$:^!#SX$!u<%!w|'!t1-!wE,!s`'N!tw&_O3Q!ub,!u_-!vc&LHS:`f0O!&GY$3g05M`!vM+`Q1SO1!sY0Q10g05O8S:af!'^,%:aQ1W!s1,!'kG$O1g05PM!'iA,:bO2S:c!xy+!vO1!sc&UO1S:d!s4%!t-$!sW@d!s+-!sU&b!z'-3Q3[!sK1d!sG$S:eO2Q1Kg05Q`S:f!xG&UO3Q7xg05R7f2O1f0n!|F%!|^+i3E1q!s1$EQ:deS:g!t/&:eQ!s2,bQ:gg05S!'XU/!'aV%!'T/&!'A0&limg02DfS:hp,3HspO7!%,-%!ve&faO6Q1WfeO6!w\&g05TiS:i!sE$eQ!s/+!z<2!}[&0!%,_7!'Wz%:jO2S:kQ!%,a/v!%,/,:l!sB0:j!sB/m!t+-v!#[6$5!'PQ$IQ2vQ!t'%n!'bY,Q!$V7-2vO2S:o!s<%:ng05VD!yC/pO2S:q!#3B&!#3V&S:r!~?-!#8?$:r!|%,!uo%:r!~21!v24:oQ:q!sz,s!sz5sO2!wI0!t#&s!{E+!t+21_Q!&T-%5W<S:tf0Q1W!&T2%S:u!sC%Q:tf1!&TI'!#?h,5!{F7_!s[,0f1!s[&!so-!#50$!sp:!sd0!sP,f0i3F2Hz!{'$!$}4$5!yu1Q1_Q!t~0Q1S!t56e!#5D6Y!xo$1g05XTS:vg05YgS:w!'`&%[:!u5%:vQ!s:+\M!zG%xQ!}<$g05]`Q1zf1O2S:yf!#Sn'i3G1m!u'$G!#68:YQ!sl'Q:y!~'$!t~'013GO2!u]'!tz+!sU0W!sU1!#61<!sf,!uA2_:O3S:!|o%!%64$!'Q}$0TYS:{!#9n$`Mf2O1!#Ui$|!sG%f0O2S:}!$:q$:}Q2IQ!sA'Q!s]'a`!s]'!s$%S:!'Qm$!wj&!so&1O2S;0f4O2!'f8%!zN&c2S;1g05coS;2f1O1!{&+!z]&;3!#GS&i3H1apB113H!v+0!#;0EYQ!ur%!ti2;!z;%S;4!'hi$;5!sB&;1Q!t\%!u#$7uO3!#od-!tNB!xa,!tB-!t%5!{^,!t&=!~F2!y;4!uK;W!w,';!u/?!y]8Q!s+$~Q2nQ:\!',,$2V!'\t-;6!#;88!sY%]O1Q!sH5!s{,f0!sG5!'Tp$n!#:0-O1S;!#oM/O2!#Bk$f0!sd,!$WA&2V!#C/%!$Wp$!s[0!sS4!#{]&!uO%f0!sJ13TQ3Y!#Vyx!#VmN!#Vg$!$;NBPO3S;8!#{Z?!#V\-!#VV:!#{&[!s%%!$Hs2!$9R$>f1Q72!$9PE!$3`?!#{2$!#iw&!&-#%;9!#{BP!#jm$!t{$7\Q8nO3S;:Q7`!$Uy$!sE%;:Q;9!$9^-!#V&K!v$-~Q3Xf!$1n&IQ2U!#<>$S;;!%XY$2IQ;;f3O!$dA1!#U7-!#|E,!'=%,!%}+&^!$+h%!$UU&2V!t#%;6!#U:&!#|5~!#|5>!#TV-!#TJX!#T>q!s+$<!'jh/:>O6Q;7g05dg!'pV:O6Q2nQ1QO1g05f8Q!+8=52O6Q:^g05gS!#Lt$O2S;<!#@1,!#Lo$!#5f%_!sp$h1!#Q7+!#O31e!yT'!#=,$rf0O2S;=Q10Q4<!s<%!$eu'1fO!yf$>g05iDS;?!#O^%!#P4$g05j^S;@!#R5+i3I1YpB013I!#7Z7!tK/!tA/;>Q!t&'Q1Qf1O3Q!s}/!sx6=!#JZ&Q1=!s}<!#7d$0O2Q;?Q:^!sz&S;A!s}1i3J1b!s3$JQ2zQ!'x'2!t$<32O2Q!ss1S;BO2S;C!'x74;C!}9%!'x7,Q3:Q!'w>-!s]%!'w>0!s]/!'wR'ZQ1_Q;BQ3kQ3[!x4%!&/7$;DQ10Q88!tq%!sF$!x-$E!uw+Q3kO3S;FO2S;GO2!#9p~!#9pnaO3S;H!$uy~!$uy~!$uyn<Q!&$nR!$uy%;Q!&$O<qO!$5g,9;!#tc,!$5[~!$5['3<!s2$!$5aj!#8^~!#8^KQ;DeQ3[Q88Q;G!|u~!|ug!|h_5wQ5{Q5}Q65Q68Q69Q!'Vc$!$XE~!$XEM!s%+!$3>2r!$2_26sQ9HO3S;I!'LA7N!'LA'!%~4+pQ!'Kp&!$3;3!%}p@;!$1~7;Q70O4f;!$3E/!s4-f!$4->3!ss4!'Kn%!t:'7!t$6!st<5Q8gO!'Iq/!u&:7Q73!u&3!$[#~!$[#&G!$Zt?!'Ej%!&QX0!#x6C!tabj!ta,:KQ7V!$\4d!$3w9=!'DgH43O2S;JQ!'Fe'!&;x%gO1S;!$^6$!$4?&!tn[eQ7]!sdF!vwb_!v}'`O!$`[7Z!'E<%!w5M!t=?;J!$]@P!'Bj,r!$['}!%a?4H!#5NG!'6j6;O2S;L!&&t-!'6g1;L!&P\-Q10f=Q2N!$['&Q!$[F'3O2Q7~O2!%b/+!'6R-=!'6R$!sm,!t/$;!#jO$;MQ;M!s9&:!s9&NQ10Q95Q1~!'7w&Q:9!#@@'!s+S!%bdf!$\P+!'5+0!'5%Lj!$\a$Lp+01UOE!xp$JQ8!&Q0%!%b5~!%b5=!#BOe!%b;4!#BU~!#BUL3[Q;EQ;F!#BQ~!#BQ~!#BQE!#L;~!#L;6!#_Z?!#>6'!$6kC8!#8=H8K!$jY/!#6EH!tv'~!#r{%1~Q9@f!#^67f0!%mJ+fpO!y`$2JQ;E!#L_~!#L_~!#L_~!#L_N!#\T-;?f0!#Vl&p!#ZT+!$[3&;?Q2f!sF04!&'3%!#t2$!+G[&f1f0O4!+XU4Q3xO3S;OO3g05l7!sD5!sh,2f1O4S;Pf0O5Q5T!t/&;P!#lk/3!s=,3xO3O2!sP,!so+3f2O4S;Q!s_9Q!s_$!#~1,GQ1<f4O2S;R!s3&3O2S;SO2Q;!&%5%3kQ;RO2O2f0!t;34f3O4S;T!t;1g05lU!#}Q/1!+iU+!$#]%~Q:n!#:2'O!#~i+;U!sr1S;VQ1KQ!$'u'!uK0;Uf1O1!|J-6S;W!#=\%;WQ;V!s2%g05m0!uu$U!tw4mR!+UQ;!u\+5f4O4S;Xf0O6Q;UQ;XO1!uL4!&1C1!sb'6f5O4S;YO!vu$Z!#i{';Z!&2E2!sJ%O2!v4-!wn37O2S;[!s3&6O2S;\!wn2[!wn&!tiG8f7O4S;]!tE&!t7-!sS69f8O4S;!$4A$!u03^!u04g05na!u20:O2S;!+Bj%f9O2S;`!u2&S;a!u5'_O2S;b!#`|~!#`|nl!%0>~!%0>}!%0218;!#VA0DO2!'$d$;c!%0=I!#Sk%!%/{,!'w3-;d!&~n6!sH0e!s5/!#usa!#N5%!#u$&f!%%R/!#N1_:3Q7cQ!&yI'!#QDY!&xq<6O6S;g!#wfJ!uP%!$ad'!#O2]!#N`4!#~q$f1O2!%&D&4Q29!#Mi-4O2S;hf6!#3?&f3f4O2Q9;O2!#LTQ!&Q+%!#Kf4!#31$oO2S;!$:i%fpO2ffp+01Xp+01\O!%LS$!#xE&!sM+nO2!tZ&!#gD~!#gD~!#gD~!#gDOaeO3i3K2R!#s@$Ki3L2R!$KP$L!$K0&111!$L<9M3Hin!sS$M!$C/$!#?l$TQ3xO3g05o;!#8r/5O2S;jQ;R!#:t1j!#;Q%1Q1KQ3qQ;X!#@`+XQ3w!'c;$3kQ;\!#;D$!sO+Y!$5i$!s4%!s/$f1Q;^O3Q;b!zZ%!sU/!#;4'7f6O4S;k!sd/;]!u%%US;lQ1K!sP$K!,5H'Q1=f0f0i3N1pn200113N00012013J13Ji3O1e!v$$OS;m!sv$^f0!+w%$1=Q3pf8O3Q!t$=1!s{7!sv'n!u30:f9O4S;of1!t,,lf!$<v%!s3%;O3!un&!s5$<O3g00\CS;p!s8%!sp$!tg'=O3S;q!w$'0O2S;!+F2'013J!sP,<!s}$;qQ!sn&!s+$!s^%89O2S;s!sX&!t63!wD10f?O4O3Q;si3P2HepB113P!t;-!sU0Q3lf>!sV%!tD/!sM70!s}&!sw%i3Q2s!$AK$Q!sV-qO!$6<&!$}d'!&p?$pB0125S;t!#@-~!#@-nsO3S;u!#z+~!#z+~!#z+/!#T8E!'Qs+!%0QE2Uf0!$pu$;vQ;vO2!#:A$!#ya'O1!s[$!%0H$k!#y_~!#y_~!#y_~!#y_S89Q!'e:}!#^0l!|?~!|?o8OQ!'VQ=yfzp+01Cp+01Dp+01cO!{s%JQ!'VA&!{0~!{0~!{0~!{0MYeO2O6pB013Pf?f2f0O7!s4+3f8O7f>f0O!sV$2]pB012^f=!s8+^!s8$_!$_f$2!s00!sl$<!$`$&3<n2012!#>4$010101Q1K!#@V%0Q;]!#A/+`!#HF+013NQ;kO1f!,9]$KQ;]O2!t0%3<!tv&!#Bl,Y!#Ax$!#B?+vQ;k!#B?+k!$^b$!t6%!#C-$8O2S;w!#BI-v!t[&!s4'!tq%1!#=j+;f:O4S;x!sp2<O2S;y!u2'!sv0^!sv/;o!#AT-;m!s:$x!#Aw-uf:!sI0nQ3v!tM,<f;O4!#AG-sf<!#AG+sf=!#AG-sf>!#?4+sQ!#AB+uf?O3S;zQ!#A78uf>!#A7$z!sc'!#Y=$!uf$9oO2S;{!#A70!t'+K!t|00fA!#@8${!#A16!sO,Q3sf@!#A1-u!sv8Q3s!#A1&!sw/Q!sP-v!#A'+rQ!#@p~!#@ppuO3S;|!#@p~!#@p~!#@pQ!&Nz,!#@pE;vQ2IQ;v!${^+!#@n>r!#@n~!#@n~!#@n~!#@nP!&Zf~!#@nn!|=~!|=o9pQ9r!#@n;!',[%Ep+01Fp+01e!#@n'!&U,&!{0~!{0~!{0~!{0Ms!#@n-A!#@n/A!#@n%@!#@n3?!#@nto!#>l1;O2!#@u2^!#@u-o!#@u>]!$x:&Q;b!$x44f0O1!#]`'002!s/$11!sFF!#xh$!#]w$!#^J,!sh0213M!sL%!#<h$!#=g%;?Q;O!#yV&e!%-:-Q:^Q;<!%-B+!sW$?!s+$@!s+$!%,Ac!sL$B!s+$C!s+$!%,/effM!$ZN3!$Z#1!%$B+f0!#gv$!$Xi-:_!$X_7e!$XZ&4brk0!#Bo'f0!$p;&0Q!+yj%?`S;}g00IUS;~!$q'%<!wi'J!sm%g00ZVS<1!$q_$XUS<2!sn+YAQ2@O1S<3O!s;&Q;}Q!sq&4S<4!tK+!t[&!$y;&3Jg02nES<5Q13!z5$13!$nL$!#E,$3f2O1!,6E$!s6$_Q2Gf3f2O2!s/%!%PP$<6!#z\%!sI+2f1!sI%2f0O2!sc&3f3O1!sA$!%Jp&<7Q<!#FZ$3f4O1!t$$!sB&g02ncf2!tJ%f0!x-+0012!s-%0i3R2b!w4%Ri3S2b!}T%Si3T1!#f=$TQ!uO4<7pB113R!s+$S!s+$Tf0!,dn+Q!w$$Q<2!,Ip&@O2S<8g0383S<9!vy$~O2S<:O4S<;!$n2&;Q6!#yW&<8O2S<<!s4':O2S<=O2Q2P!$nt%!vC%H!$}_'5S<>!sn'@!sH/!s}%f0Q!sf+!sX'g00;3!wk'_g00=<S<?!xf%g00A5O1O2Q63!,=X%26Q8!y6$@!wv%A!sa+Q!s\-Bb!s\&Q2;!s_&<@O2Q26Q19O1S<B!sd%C!sd8DRO1O2!,?x%O3S<D!sM8Ed!sM&env!sM$E!sM8G6!sM%2L0O3S<F!sK8HF!sK%1WO3S<G!sJ5!{i&Q6_O3S<H!sh5Kn!sh&GO3S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<O!~W%<AQ<O!wi2Q2@!wj/S<Pf!sO+0Q<CQ<NQ!s:%!s1$10Q<DQ<M!s:&!s1$10Q<EQ<L!s:&!s1$10Q<FQ<K!s:&!s1$10Q<GQ<J!s:&!s1$10Q<HQ<I!s:&!s1$!yf%6_!yf5Q2@f0!yf2!sU'`Q<>!#D8~!#D8e!%Lu,g015J!#Mj%oO3S<Q!'3p+6_!#<b&S<R!#Da0!'WV&7O3S<S!$uo9!#C`3!$v%X!#z>/!s%'!+D3:8e!&1d/!sM3q!s/&9H!&238!$W~?!$Ui,!&2$-!sI98i!$V]17Q74O!+%777!sL0!$%DN!$Q-`!&2X=15Q!$SH%3S<TQ!&2PP!$Rla\!td68nO3S<U!tl&7JO2S<V!$Roj<!+n<1<W!suC!&0_D!&/nNAQ<U!$'R/!$SbhQ!|G8!&/U0!#4y$7!$Q~1!%cS63!+@z$!sJ+:SQ:SQ10Q9WQ1~!&0/+!s^$5Q:OO3!$+=7!s+/!$QwIf0Q6XQ2K!$QC86_Q2Hf3f<p+01Hp+01Mp+01VO!#N_$!,}8'HQ6`O3!#NP$!#Od~!#OdD!$FX~!$FXY;Q6`Q2PO2g01HS!s3%!#:c~!#:cpQ<QQ!#:@1!#:3~!#:3;!$kL/v!'j-56oQ8`!'ib-!%x;:8]!+>-48^O3Q!$l'&!t%5!sa%j!s+$kQ2?O1O2!sn&t!'j}7!$l2B!&F/%8!#;,@g!+=<0!&Fl%!&FS2!s1%9J!+=%2!$jd~!$jd1<T!$jL~!$jL3!&Bb%!#<K1\O3S<XQ!#:Zl!,42%\!$@4g4!&YS/!tfaBQ7cQ:4!srJ!#<aD!+=>E!+|F,!&\v[<X!#k1'!#>q?X!';,;!$j9pQ!#3o:!$im,!+;=+!$i\1!#=P$2!#=P1!sG%8f2O3Q2Nf7!#S\$::Q;NQ:9Q:!&^z,8|!%K/$8|!'<>J!#={[!s+$C!#>%$<=Q2KQ2H!#>/:f3f<f`!$$u0!#>8-!&F6&!u>+6`!u>%!#;'%!#oY&!#>E~!#>E~!#>EyO3O6Q<=f1O6i3U3_H5pB013Ui3V2U!#g,$V!#aaBi3W3_H!#c<$W!sS+1!sS;X3_H!#_+$X!sSEY3_H!#]B$Y!sSEZ3_H!#]c$Z!sSE[3_H!s3%[!sSE\2_H!s2$\!sR?213HQ<<Q8:Q2@!#rx~!#rxf!%Ky~!%Ky>!&meYd!#7pA@!&m;M5XQ2NQ2@!&m3&<Y!&m3'<Y!#3,~!#3,D!#3#~!#3#X2O6!#ej&;O2g00bYQ<8Q<:O2O6!%Ly$3<Q1!#jD,Q<4O3e!#k+'WBQ<2Q<3!#b7'3!sm$^?Q1z!s@24!$1%&!sp+0O3eQ1bfU!$1C'1b!t$'602!%IG+!%Y3&!#mN/!%_H%Q1dO2S<ZQ:}!#m}%J!sR7:}Q2H!sG+!$/;~!$/;mOO3S<[!%V}~!%V}@!$-cY!'G/%\!$-cMf0!$Mn$!&Qo&H!$-U-2H!x&$!}s~!}s~!}s|Q1dfQO6!|O+~Q<!$m`&1bO!%|W+Q1i!w&'Q1i!$Qs&!{i~!{ig!{\~!{\A!#:`B!#K8D!%6G+!#:D;~!wZ$iO2S<!+&`+<\!{G~!{G~!{G~!-hp$fL!{E%!-i#'61C!%[3,f!-B:$Sg062V!s>-g063jQ2RQ1@!{o$[Q1]Q1[g0659Q1=!$Zf'3g065UQ1=O1Q!-lF%f]!&ZJ%!sZ&Q!$}~%=f0f1O3S<]!#bc&;Q;0!,}_%!,F2-13N!t&%!s`-Q1]O3S<^Q7x!sd,!$/4$2O2S<_!sn,!$-S4!s+$N!tn?!tb%2bg0661S<`Q2R!%y+'!tf9!tY+2bQ!sV%!%z9&!tN_Q;1f!%si2!tNE;1f2!s[2!tSL!&2i02I!y?'Q2SO2!xU+5!#5d1!%o1%SO2!-qL%!#5o~!#5o~!#5o~!#5o,_!s%<!'&G>w!'&GW!#br/8!%P3$!#vy-9!s2-!&\\,!#w021!,='/9!s='4f9Q8i!%Nt~!%NtF3i!%NoU!t:@!t4%!%Lg$~O2!#xH&9!#xC$a!%rG+3UO2S<b!#aMg\Q7cQ<!,hQK!#a'O!t^V<bQ!'+<8!vXFBQ7\!%t`$!%<z,O!%LKyQ!|_>!#a''5!#a'+9O2f6!#a'-~Q2I!'#]$!$}/&2Q2I!%Kx'92Q10Q83Q:!,YZ%7!$}8+!+Oy%f7!#a6K!%JxU!#x3%TQ2XO1Q2W!#a281w!#7c%2Sf6f^f_fmfv!&CH%O?!w#$!$}j&1i!#7T/!#Ac~!#Ac~!#Ac~!#Ac'`fYO6O7g067G!#A9$!&F}1!$@K%2bg068Vp!-u'4f0O6!&2=$<cQ!&-x,!#>b'!s;,<_!&/5,!&0Q-3!&323!$b9%!tE$9kS<d!tA,;RO3!&4#/6;ES<eQ;RO1!&1:%!{|$2!-W#$<fQ1|f5O1g02A=Q4[Q3eQ4ZQ1i!#[<$g!$AG+!-D9&<!+AO%S<j!{E33!&V7$!&0>1=Q!ur+;4!v'&k!un/!}0$!u&$<i!|F9!t#>!sq1!&5=$<l!vd8!&5:'Q!uC'!t<B!t0+;pQ2bQ<lQ2bQ2bp-0f0Q7xQ5cn0113J0002!#B>'OQ6:Q7u!xh%xg02d5!xh-S!&5d$!tm44!&5~-!xN+Q!xI0j!xI0Q<eQ;j!xD0!x<%6O1Q!x#,!s+/!#CL$!%+x$]2H!&=a$]!s+$\!s+$H!&Fo<!x60!&6|%!&?y&Q!xy7!+}S$}g01X`f0Q1vO2S<m!z;$=Q<9!&?F&<nQ<n!#FZ/T!|d+!|[%f0!&;i&<o!u\,1O1g06<\Q:h!&IE,php,6entryw!&IS%5rdrawf1O7S<p!t60HQ4}Q<!-]&$=Q<nO2!+n&+!tS%<oQ2]Q<fQ<p!sC0HO4Q1xQ1zQ1|!#M9$=mS<qg06?!/&e$zf0O3S<rQ!-pJ%_Q4>Q<?f1g02H^S<sO2S<tO3S<uQ1~Q4>g06@TS<!vB$w!$hK%!$MD$!sR%x!v2&!sp%:}!$AT$3JS<y!#`5&2spQ<yQ4rQ<xg03ahO6Q:{f1!sh$g06AO!ti&1Q<sf0Q7vO6O6Q<ue!&Lb$!#ru$g06Bn!-_R$<zQ10Q<wQ!#M}'4>Q<B!#Ms%S<{O2S<|!$EQ%zQ<|Q<wf!s1'!s`%<{!s:&wQ<{f!#n6$[i3^3Hhi!s3$^!#pG1!$MZ,p!#Ks+\!sL6!s/&i3_1v!{:$_O4i3`3Hag!sZ$`i3a2E'!s2$aQ<qQ<!/9l$!uB%GQ1<g06Ci!&L[+O2S<}Q<t!$Xq$<}Q<v!#x%/13ae!y''_!sk$U!$L2,AO1S<~O2S=!%=P$~f0Q<_!#L|&g006!#y6&26Q16!-g1&cO2!-~\$argc!,S=%g007j!#wK'!$KV&!sN&envcQ26Q2=O1!sS%6Dbg06E>S=1g06E\S=2Q!-m?,Q6!$M=$8O1S=3!tD+O2S=4!x<$S=5Q;SO2g03:VS=6Q;S!sf%Q=4Q62Q!s[$!tQ%!$N0$3h!vK$=!-H]$=8Q=1Q=2!-n4&;SO2Q!sl$!-fL%!sL%9f2!#5--=8!#;D-=9!#4s&!sG,1Q=2Q=5!%9r$=6Q;RQ!t@%!s_0!tH0!sP+!tH-!sT&~Q=0Q;j!$v`&!t/0j!s]&j!t//g06F9S=:!sK'\O2S=;!sN$\!sN$S=<!$Vz$!sw+;!th0<!#7>'!sG+!sp%[!u926Q;[!sx$!ty0wO2S==f!sb2`!sb5_!sb/!#Fy$!s[,!|F%!t#'!$XJ$!{7%S=>Q1~!sF&!sU+2!#X:'S=?!sO%Q=?Q1~!$YP$!s8%g06F!}H&!%;L%!}p7G!#6E$S=!$V6$_Q=>!|S$G!#82$S=Af0!uJ$y!y0$1~!s3%!&2y'!-gu%!zG$4>Q4QO2!-d8$=BO!-mE+!xg$=BO3S=CeS=DQ=C!#nH~!#nHb]O3S=E!#Vy~!#Vy;!&qz5!%Q,2!$;X$b!ws$3O2Q8;O3Q!%Q&D!%fM$!s1$!%PF$!s1%d!%PQ0!#U{E!$3dV!,8;'6!#GD$cQ!-6s'Q!%Ny0!#Ub\!%Qv&!,k,-!v?$7jO3O3!s8&!$\r$Q!'XTO!%QG;9M!#S|K_!tl'!tT%~!tT4S=F!#T%]!+[7=!#:m-f3!+|]$!#Pt%2If1!#93$f4O2O2!v<$!&JQ$0Q;h!'0s$~Q2Uf3!u%$f4O!%Q]S!s+$I!$u$$1~Q4l!,hJ$4l!%Qh2kO2S=GQ4>fif^p+01E!$u2'!tR$Q4>!tS$!sU&j!#:P$H!#Qe$!'T#~!'T#>!#Ry~!#RyY~Q=!&Ho%!-3/$S=I!u-%!%UL$^p!#Jg'28!$1z@2!-8r$8!$iu$!#=a5!#=&'!#=a3=:!sN/\O2S=J!#=,$!sQ+S=K!#=11J!#;|/K!#=15!sx+!#=56!t$+!tQ&!#=--!s_+!#=26!s_3@Q=Af0!sY+!#;A&!s7,!#;E'!#:i~!#:i^!#:\~!#:\@Q!#`p4!$c4>!s/$:FQ;cO3!#j\D!'GG9!#i`&!'H$0!s?'!'G?$!#;%O!#{>EQO!$JFk7V!srhj!$Lzl!#<@/jQ7QO3Q7V!#;}k:!#;}-!#;=&!#hDg!&5K9;hQ9W!#Ed$f5!#FG&!#;F$6f7O2f8!#;]%!+5D%Uf5!#;6$!+5BF!#gUH!%f,%4IQ4Q!#QG&!#;F&!#;<$JfMfR!#;@&!$`M&!#:~~!#:~~!#:~|!#:lF0!#:lBn21!sJ'!%-/1!s~&!#jM%Q:pg06G<!%24$!sh%3H!#V^%1~Q:pQ;0!#V|/HeQ!%|f-!&{G&!'#@81!%xO%;pQ1L!sS'Q1L!sf&3!&|Y+f1Q1UfdO6!sA&2!%1L'2!t?$!&}A%f!'0E+!#D#&v!tC&!/YY'5O3O2S=L!#D4'=L!tf35!tf&:nO!%,g+OO2!$$4'100i3b3Hi!#Zs$b!wL,!s2%21g06HOS=!#ZU$eQ!s/+2!'#L:l!s+$mQ:kO!&$e+=N!'#T3=NO!&z=-!s8$Q1W!'3\5!t&%!/^@%6ImS=Of0O1!,P}%12!&c,$!t'&!tf8!t-&!s]$Q1Q!s^'S=P!te5PO!'3:5!sm7N!tM0!u+0g06KJS=Q!u$%KcS=Rg06L_S=SQ!$2+%!/t_/=TO2S=U!t[-2]g06NMS=VQ!sZ&!#T5$=Vg03IUS=WQ:hO1!sC+3Q;pQ=VQ!s>+VQ!tM$Q=Rf0Q=TO2!un$i3c1k!xM$cg06OIQ1_Q=T!%?<%g06Oe!'16HQ:hO6O4!#Uo'VTOPQ=T!%NH%!s8+1_!tT+!th'!#XP$!wI'5g06Pg!sH1!%Hq&2!&jD5g06QE!/WQ-O5Q=T!%<h&3<!v-'!s8-!x3&!tV&U!w~$eQ!-[A+6Qc!}e%7uO3eO^i3d3AB!|9%di3e3AB!#dx$e!#dE<!t9$Hi3f2B!$V3$fi3g2B!#g\$g!s^B<i3h2!t?&hi3i2!t>&i!s^Ej2I!t>%ji3k2I!t>%k!s^?!$US$l2I!t>%l!#JW1!sR6m2I!t^%m!sR?!t^%n3M1!tS%ni3o3M!-\P$3o!t`Ep3M!-]4$3p!sSEq3M!-]p$3q!sSEr2M9!s2$r!ubEs2M!#8i$s!sREt2M!$\<$t!sR'1!sR<u2M!%D}$u!sREv2M!$]H$v!sREw2M!xn%w!sREx2M!wa%x!uREy2M!x$%y!sREz2M!x#%z!y6BHo").
Qed.

  Theorem init_cfg_eq :
    init_config segs apc ph sp brk0 mbase rdraw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.
    unfold init_config, cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.

  (* the run's list is segs ++ vsegs (Run.run_segments).  A tail that reserves
     nothing (the vDSO pair: TopLevel.run_segments_reserved) leaves the launch's model as it is over segs alone *)
  Variable vsegs : list Segment.
  Hypothesis VRES : segments_reserved vsegs = [].

  Theorem init_cfg_eq_run :
    init_config (segs ++ vsegs) apc ph sp brk0 mbase rdraw lim inp = cfg_of (segs ++ vsegs) R0 (a_entry A) FULL0 model0.
  Proof.
    assert (Hr : segments_reserved (segs ++ vsegs) = segments_reserved segs).
    { pose proof VRES as V. unfold segments_reserved in V |- *.
      rewrite list_basics.list.filter_app, map_app, V, app_nil_r. reflexivity. }
    unfold init_config. rewrite Hr. unfold cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.
End Init.
