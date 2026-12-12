(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 136 of its 978 lines of code are new or changed and 134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 9 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#&I$C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!uy{hi!uy<3add!sC=pow!tb{alI!v1+!s<$5Logic2eq00I!w[?0!t}<6modulo!xA@1!uFv3uE0!uC83and00!t@h=AsanPlanSound3APS2uE!uBv2E0K!s|g:AxSymExec33AX24expr02!u#mPlan2AP4V_S1!z~=div!tAx!u?u6V_ARGC!s~wENVC!u|wL0!s|t3V_W!s{t5V_BRKC45stdpp9bitvector;definitions;bv_unsigned!#3F=N!{%v3V_G!ujue_sp0C!#4C68eq_ind_rI!v0@2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop!#7#i!#3e16edenot!t%w4mkMd!uVHmulop01!#6=|1!wUE7mul_div!{TA7Z_to_bv!#67<mulK!#=5:!#6n<6of_nat!tu;?!s<2;StackLayout=block_pad_len!shWClaunch_string_bytes!snW?!tX%head_size!ud+5!uc$8PeanoNat3Nat!#?X%!t5W;!t5%items!w129Datatypes3nat!#E7-!sE71C!sE;6length!sF,5Lists7ListDef3nthI!sb;4list00K!sFA1!#:Ntrseq_zC4!w;&9micromega;ZifyClasses7rew_iff!sMB5mkrel!#5\8iff_refl!siEappI!wH@0!sjB6!sj$2!|E34Znat5Nat2Z7inj_mod!sI>9is_nonneg!sK83N!sI?!}X+4of_N!t}69SatDivModCZ_mod!sn&!su'!sWBdiv!sW2!tN;>pow_po!tvD2lt!#Gx74True!#Iy=:pow!t&C7div!w3$!#I%7not!s`<=mod!u4$bound!y'<:comparison!|P>!sL/2K!uc=1C9!|rf9LiaFastAS9zify_done!~;B2I!xe5:ZM!{H,!v;$!t_$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#T,>1Z!t_M2!sOK5!sOK7!vVN2!sRN1!sR66VarMap1t!ug8!sD,2!sD@1I!sD?!xv75Tauto8GFormula08I!v;C7!sQ'!#6X6!su%5eKi!}9>4uni!t\?4kind!vD8!t|37!sJF4K!uHL1!zi>5PExpr!sI8!st13Op2!{:/!us8!sF=6opti!#3|$!tZC!sIF3!sIE5!vbF5!ulI3!sMI5!yO<8B!t@&!sH6!|\-CZ!sT$Checker_s!#8??4bool!#Ac>!sF$1!t@A=!t@0!sR6!|t&4f!{_5!#8~$5Fals!#;d>9mod_small!wzE7!#9mg8AgentLib7u64_li!#Nah?!#M4+Sound4AX2S7u_mul64!t0~u_add!t0~S:!#Q~$!vG~X2S:mkMd_!#S7{5mkAlu!u5};!t-$!u6n!#]m/eadd!#LCtescale!s~mI!#f,&7usp_fit!t%v6len_av!t${e!t$w9gap_rang!w2w8chead_eq!v1wbsb_!u+yRZ!v0s!{<&:e_atrandom!#\7<sub!uKwu_e_aux!#lLt6!s~%!#;fD4!#@bE!#@;6!#I$:!#L2C2!sGC3!v'xtr8!x/v5u_sp8!#T076!#hn$I!#:9u3env00!t$w!#ew$0!#DP<pro!#xYj!tI29split_litK!tLA!#`;h!#z#4?!tO+!#='%!#DggPropExec9u64!#4o%!#iJ@bv_wrap!sLA@!#ip%!#rK'!#H6'!#4h%:!s,%_dec;Z_lt_le_dec!xG26Specif7sum!#Iq$!#g$J5StateApage_round_down_Z!#kP=in!t'Q>stack_max!#i50!t$38min_sp!uR4!#lW%or0!#sF89False_in!#_#,7!#cp%9MorphismsMtrans_co_!~,$v_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$/A$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sUM8symmetry!t$IS!sT%ic!u6??eq!va&!ub&!#dp;mod_ad!#dp3Peano2lt!s>23Nat3mul!#p5V:auxv_coun!#Fbv9pad!#D^{>!#q5$_bsb_sum!#Itvlstr_lo!t%v=!w>,_RZC!#9P:3fst!sC=snd!#C#y!#E'v7!#:f$u!#q;=6inj_lt!#xa>!{O$!#rHBul!u6v;kword_stack!#;L@6bv!}u%!}FI6BvBase;nat_to_word!~@7add!#nihRef!~[%8!zC$o!#x6C;!#x]%_rev!sQB3inj!sI68ZifyInst7Inj_Z!#=#,!xQ7!$A&5!xQ3!v}$!tX@9and!#;W$!vTh7StepTac<!xs$add_na!#61wnot_argH!#lYF6!#G7;!#hR&0!#D\p3rd!$+kW<!#Ak$to_mem!#jWC1!|HR8!wZ$le8!|-r>read_!|3$wor!$3l;!#DV86VaSize!$:0n!y;+3inp!s}v4Hhi'!#8Hvu_!$;6$!#N]u6a_base!$7|v5saddr!$;Xx5a_off!t$h!#fD76estart!#QIy9elenZ!#je~2S5!t2$!t-}4flat!$+F73an!#T|j!tH89kentry_ok!ztw6!t+%07!t'~02!#7HJ>Riscv!sE+8store_ok!#=&joreOk?!s|'_of_all!{\z7u!#x'$!urZ5wviewI!scJ<MemImageType7Segment!#XWL!tJ2<find_s!sl%C!tQW<seg_writable!tTZ?!tO&_byte_a!tWY9se!$Dl&!$<4;to_N!t'X8!t'$as!#Qfv9Mr0_below!ti;!$JF$7Prelude6bv_eqbK!$OmC1!#Cjp4getr!uvv2R!#>?w4ridx!t}m!#Re%9init_regs!$cs=N00!#Oo@5!x1$!#I?E:!sJ<!$5`$2!sjF!$_N=eqb!twA4BvWf!$0-A2!#Nr?eqb!#;x|:ridx!#\7%!tS>6eqb!#y6j!tV8>!tV%oundtri!#HQv<!$,x%!#GV$!ub>7eqb_neq!xFAD!#kV&obligation_1!#S?Bnot!#S?%!#AT67iff_sym!#TPBiff!sI>8inj_succ!vbv=!}r+_nth!#K;wsr_ge!$6'~!u4$!#A]i!v<+7if_hull!#6+s6img!#dVo!s~/hi!u|mAcct7A!#>}%!#DTx6allowA!v&t8vis_cos!$6St7BANDLEN!z'q5LIMIT!szq9if_shad!${=n!$0<&!s~%!#TDk!y/58pagedown!z7{pageup!t+zE!t+%_minus_!uAp!#7d0;!|N%_in!$;}w<model0_facts!#~8P8m!t'$ed!tev6!te%I!t_P7FdEntry!$%VR5m_fd!#5Vz7fds_std!taTti!sZR;vm_reserved!x8Tvmmaps!#vZ<app!szK3RunA!#R9%s!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!s^QA!s^$materializ!w@Tvm_limit!s]Q6vm_brk!s[Q<vm_start!saYmmap!#Ub$!#?eo:eager_use!$<2h!}855cs_ok0!%+,uNX0!#5Ru5SINV!t#xargH!t#xFULL!t#w9brk!$J,y8BRK_ASLR!#=Jwbytes_initK!{;~k!%=vw<!#P>+ok!t-h!#P=3!t+$!xAt4a_ss!$GUv6s!#lU$!#`?w5s_log!x6v:!x6$kn!x4k!#TH8know!t0k!%C|5Mr!y=t2k!#K9{fd!|Bl!{?2f!#??K2Fs2F!#A5Q4m_f!}Fu8a_tidse!%%R82ex!$Q8-!%1c06Forall!%Jl{=resx_!#yn&I!$DG8e!#>ru6n_resx!uMz9sum_size!x;u:!vP$!#so@3ma!#n9t3KHI!#5tvvto!$eS&!|:P=!#G/'_mi!#UHv8mb!tfcax!#LmQpage!$T-$!#e8s!{Ul!|U0p!s~r!wD+=!{N,_!%YS-!#4h1!%$=,!#4h82!$HfCe!siC!#Ccv7!#5O$!$m'v8!t%$len!t&|su!$l%<8max_spec!z&t5a_y!#l;i!#7X4:maps_matchI!#>utmap!#:bva!#Z:$!v0y7hole_ok!#Udy4seps00K!t+~!$,Xi>BackingAlgebra6ivs_wf!#7GlCeil!#JB$sp_ok!#{M'!#4;$4List2In!uAw5iv!u@tE!u@,_!s1$model!u4w!#jQ$_!wU&!#<VPalloc_to!#nUz6in_ivs!#3Qs5mki!%lKk!t#/7am_kindK!u$z3!t#{4!x0z8amap_den!u/{2!x2x!$={p!#9_'m!%^]N!|r%>page_in!#Gj$s!#G/V!#i\pInit8if!#NVr!#F0+!#O['_app!#7m69app_nil_!#YCt7a_totsz!vMh!{t'cement<ledger_split!t-v;kHighMemB!%[9,!vT/in_app_or!$7_75proj1!s_7=!#I6$_f!s,$!y_q6!#Mh$!#K^8or!%Lu3!s@,2!$9u8f_equa!$4rh!#c`12ev!#H[vbrk!{,weage!|-u8a_!#l{$K!#v4o4MInv!%WC,!z<-5NoDup!%Uc,!sB51!#wip=page_allowedbI!u_v!#a=z3hid!#=^zin_gh!$9Vj!#r_5in_sw!x7i!$Qa&8wrap_mem!s}h9!~l$Run39env_agre!#]iQ<sp_window_hi!vfz=!$J@%!tm$'!tn\!%ulL!sa%:vm!#Km$s!#=H+4Bool!s'$8orb_prop!$0_;4andb!#e_<le!sC?tb!s~<9and!tI&!sf;6leb_!%OEw5atop!~J{<lazy_in!#Wb~;iv_disjoint!#>X64incl!#fUQvdso!$7>\kerne!tAR8!tA$top!$<,P;K!t:$Build!$<1R9in!ty+!#@456eq_sym!szQC!u='!#Uf-!#Cn8cl_appr!sD=!%|%$!tLO@m_channel_reader".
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#%e}p%1p%2p%3p%4p%5p%6p'2g0000g001JS1!s-$fS11g002DS12Q!s%|g002iS13Q!s%Lg003NS14O1O1S15O1!s${S16p,3uspO2g0043Q!v6$5MS17!s>%Q11!uJ73Q!tk'8O1S19!sx/:!sr$5jS1;!sd'!sR&<!s6$!u`/!sB,=!se'>O1S1?O2S1@!so$6Gg007aS1Ag008;S1Bg008YS1C!tp:!sw&DO1S1EO1S1FO1S1GO2S1Hg0099S1IO3g009Wg00:nS1JQ1AQ!s~$;IS1Kg00<cS1Lg00>9S1Mg00?TS1NO1!t_$@jS1O!v<@!s%2F!t_%P!w?1Q!s/'RO1S1SO2S1TO3S1UQ!t^'Q1KQ1LQ!tO$AGS1VO1O2Q1OQ!uq,!s]$WQ!uT%XO3S1Y!se8B]O1O2p,4argcO3!sJ8D5!sJ&env!sJ;EM!sJ%2L0!sH:Fc!sH%1W!sG:H8!u=&g00IOS1Zg00J9S1[Q1PO1S1\p,4brk0O2!v|$QO1O2O3!sn5JW!t7&GO3O2!s$'S1]O2S1^O2!tK$UQ1^!sa/g00KlO2!{Z&3S1_f0!sL'JQ1YQ1]Q!s:%YQ1]g00MCS1`g00MaS1aQ1\O1S1bg00NDS1cg00NlS1dg00OXS1e!t/%Q3S1fg00RLS1gg00S8S1hQ1SO1S1iQ1MQ!y`$3S1jO2S1kQ!s^$Q1fQ1gQ1hQ1GO1S1l!sO$V!sO%mO2S1nO3Q1b!uC'ZQ1\f0!u@,i201bpB0120Q1`Q!tr$TSS1oQ1\!t#$!t3%iO2S1p!s4'!tY&2S1qO4S1r!t-2Q1cQ1df0Q1nO3!t9,!t4/Q!t/3lO2S1s!t/-!zs$S1tO4S1u!t/8Q1rf0!t/;g00U=S1v!sT$!{T$w!sk:!tW&f0Q1qO4Q1u!u&=!st%!|B$x!stAQ1w!su$S1y!t00tO4!t,:BQ1CQ17!st'yO2S1z!s4'!s|+x!si$S1{O2S1|O2Q1;Q!#5u%!{k$}O2S1~O2!sv$AQ1Bf0!xX,11z!t?$1S!tB-g00UcS21!t9'wO2S22!s4'qO2S23O2Q1~O2S24!s~+!t|%f0Q!tT%~!uJ21!uJ,!t%,xO2S25!s4'tO2S26!t%+7!t%2Q24f0!t%@S!sX3!t;$f0Q!u#+Q27!sh@G!sh8Q1S!si-!s{+!ty'!sx@T!sx;!uB+!s8'G!sxJX!tr<1TO2S28!v^&9!t#+!t9+!s~@7Q!sY-Q1XO2S2:!sr&;O2S2<Q!y<+28!tS-7f0Q2;!s}:2:!sP/Q28!#3r-!sP%g00V@S2=!sI&!#>o&p,5CHEAD!#8R%2S2>O2!sp%p,4STR0Q2>O3S2?eS2@Q2?Q!si$g00VZS2Ag00W:p,4rseqp,2spp,3top!#:X$v!#:;$pp,6execfnO6S2BO1S2C!t2,1WQ2CO3S2DeS2EQ2D!t/%Q!t&$X<!sp;3S2FO1S2G!t|-LSTRQ2GO3S2HeS2IQ2H!ss/YD!tw+!sz/O3S2JO1S2K!sq,!v2%Q2KO3S2LeS2MQ2L!sr/ZHS2Ng00Zk!ss22S2Og00[kS2PQ2Pg00\JS2QO1O1S2RO2S2SO1S2T!uw-GQ2TO3S2UeS2VQ2U!t6/\iS2WQ1aQ1[Q1E!sl%Xg00]IS2Yg00]eS2ZQ2XO1S2[Q2PQ2QO1!ta&g00^ES2\!sE&]O4O2S2^O1S2_!tM,2L1Q2_O3S2`eS2aQ2`!tN+Q2WQ2XQ2YQ2[Q2Q!s}&Q!sp'bO1S2c!sp/0Q2cO3S2deS2eQ2d!sp1[!vB-fO1S2g!x&-envcQ2gO3S2heS2iQ2h!sd5argvO2S2jO1S2k!sd-argcQ2kO3S2leS2mQ2l!sd&1ZQ1\!zS%O2S2n!s[-utopQ2!ya$oeS2pQ2o!s[12s!sZ$q!sZ,3uspQ2qO3S2reS2sQ2r!{v+^eS2t!yx&!#Ai$!v5&RZQ!s?/3S2ueS2vQ2ug00`=Q2U!xy-1C!ug$OO1S2wQ1<O2S2xO3S2yg00`d!tl$!~H&O1Q1Bf0i221x!~B$2!s>-!tb%aI!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%=!tP&O2Q2T!#:`$!sz%2xO1g00agg00bLS2z!tR'!wa%A!sR/!s]/z!x-+f0O1O2!s>'SQ2xg00bk!sI$!s%$!sw,N!sz&2A!#;j$cQQ2OQ2w!sr'wO2Q2RQ1<!wp'<O2OBO<O<f7O4S2{Q!vG$d4S2|Q!{R%}Q10Q1IQ2_O2S2~g00dYS30p,3apcO1!sD%g00e<!s9'O2S31Q2|Q2BO1S32!sg'CO2S33!s?$bO1S34!s?'cO2S35!s?$jO1S36!s?'kO2S37!s?$FO1S38!s?'GO2S39!s?$fO1S3:!s?'gO2S3;!s?$JO1S3<!s?'KO2S3=!s?$OO1S3>!s?'wO2S3?g00eZS3@!zb&1SO2S3A!sJ%!#8W%2S3B!s[&!sE%C!s4'WO2S3DpB1000!s+%S3Eg00fKS3F!sx0GQ3BQ!s_,TO2!s\1Hg00g<S3IQ1<Q1?O2S3Jg00gdS3K!sX$<O2S3L!sf'?O2Q!s?&@!sq3M!sK'!sY$Ng00h@S3Og00h\S3P!t/%f1O3pB0000i242Ha!y{$4S3QQ3NQ3O!si'!t'/!sF$RQ!vI,!wR$SQ!v;,!s7$T!s4'HO2S3U!tj1VQ3@Q!}V$f5O3S3WQ3N!wV'xO2S3X!sP'YQ3FQ!#OY&3ZQ3DQ!t%,X!uj3[g00i@S3\!w;0]g00iaS3!#M1'SQ1IO3S3_O1!#4H/17Q28!x=$O3!sy'`g00j:S3a!sy+Q2=g00jag00k!td$b!wJ'SO2eO3S3cQ1J!tx$K!u1$SO2O2S3dg00kmS3eg00lIS3f!ts0geS3hQ3gQ3\!uf,iQ!u',G!u'&!|0$k!s<'W!u'$:Q1C!s\,l!u6/mQ3a!sA%Q!tw,GO2eS3nO3S3oQ1J!vn&3l!ye%3l!sH$O2S3pQ3eQ3f!t&,qeS3rQ3qQ3\Q!#6_&3s!tu-<!tu$!vw'!sJ$7Q21!s?$O!sY'O2!xV$!tt,tQ3a!sC%!tt$L!ve$u!ve$XQ3KQ2x!s^&S3v!ta&!tL+weS3xQ3wQ!xe,!ty$yQ!vE'!xM-!#De$O!sO0zO2!ze$!t],{Q!x^,GQ!vG%|!t\$U!va$H!v?+}!t\%!sv0~eS40Q3~!#7>+!s%4g00mbS41g00nBS42g00nnS43g00oZS44!sI$10CS45!s1&lS46!s1%1MS47!#[>$2S48g011kS49!w4$P!s%:RO1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO2S4BO3S4CQ!tT$Q!t#%4?O2S4D!s:1>O2S4E!s:1=O2S4F!s:'5!s+$6!s+$7!#[`$2S4G!sS';O2S4HO3S4I!sX:R!sX%J!sX':O2S4KO3S4L!sR'8!sB&2RO2S4MO3S4NO3!s$,Q43!tq02PQ4AO1S4OO2S4PQ!w3'2TS4Q!s1%3=S4RQ!}'$O2S4S!tL'<O2S4TO3S4U!sy'Q!s+$!sS%SO2S4VQ!uH%W!sH'K!tF,2Q!uE%XO3S4Y!tm%g013fS4Z!sU'X!sU'QO2S4[!sG$4RS4\!#[7$Q41Q42!uJ-!wn+!va+L!s/'NQ4[!u|,Z!u%1S!sC$S4]!s='!v$&Q4B!wR18Q4DO3!s:4E!s:,!v'+WQ4K!wA/O3Q!u-%Q2\Q42O1!s9$2Z!s2$g015>S4^!s`$!s+,g015\S4_Q1Bf4O2S4`f9g016:S4aQ1BO1O4f2Q!s]4Q!sX%7O2S4bf9Q!sS,6!s2-!s>-O4f1!sg65O2S4cf9!sA69O2S4d!t&0!sv13!te<8O2S4e!sa;!sm1O4g016XS4f!s9$g0176S4gg017ZS4h!s;'8ES4ig018dS4jQ4jg019DS4kQ4gQ!sL&Q4iQ!sB$Q4kg019dS4l!sB::HS4m!sB;lS4n!w`%;WS4oQ!|#+pg01<:S4qQ!s<&IO2S4r!u8$<aS4sO7O6S4tg01=AS4uQ4jO1Q!t79Q!t2'=cS4v!st$3!#5;'wQ4qg01>FS4x!sL%>iS4y!w#$pQ!sU,!#kq$DO1S4zO1S4{!se%|O3S4}!sN'EO2S4~O3O4Q!tp$8Q!th+!vY;?LS50!u+9!uC>Q4rg01@0S51!tr-3Q1EO1S52!tj$5!tU'!spA53g01@WS54Q4p!u/'7S55!u2B!s=<tQ!wUG!u,'2Q!t}'6Q4qQ!wK$Q!wF3!#nJ%2S57O3S58Q53!w'M!s=<l!w=V!zK%SO2S59!t~$r!tU'6S5:!upJw!u`359!u`'4O2S5;O3S5<Q56O3S5=!u^d!y^AQ51Q4w!yA+!t1B!srE59!sr&S5>!v-J!s^%6!s^+?O8S5@!ugF!yvH1=O1S5AO2S5BQ4qQ57!uch!t,$4zO2S5C!s}$;!s}h~!yl0S5D!sua!zn%6O2S5E!xX:!sf@!zc$5<Q58O3!th$!sf'O8!s$3g01A>!sr,kO2S5Fg01A`f0f2Q2=g01BRS5Gg01C2S5H!#Z#$!s6%Rf0f2O2Q5HO3dg01D>!u/$If1O3O4S5Ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#X7$9i2:4__x!#Y^$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@!u2$!s%:3jg01D]S5J!#J1%5K!#[P%3!#Je'f9O2S5Lf4!#JX+!#Mb'f8O2Q3Kf8!#JG%Q!sf+9!sf,4O2f:!sc-3_Q!t>,M!sV&6!sV'S!sV4!t8%!yM$N!#VS'f<O2S5O!#Rv/5P!ss&:f6O3S5QQ5Q!s8'Q1IO3!sa$6f:!#_\&!tB,!uZ$R!u#&:O2O2f;!tO'!s+V128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q3zQ3lQ1WQ26Q23Q1H!#N,&XQ1Tf3f8f9f<fCf[f_fcfeOBi2A7__arith!z$$A!uM-8Q2:!#lK+ei2B3H13!sM$Bi2C3H12!s3$Ci2D3H11!s3$Di2E3H10!s3$Ei2F2H9!s2$Fi2G2H8!s2$Gi2H2H7!s2$Hi2I2H6!s2$Ii2J2H5!s2$Ji2K2H4!s2$Ki2L2H!tI%Li2M2H!tH%Mi2N6__sat!s~%Ni2O!s6%!tB%Oi2P7!s6$!t_&Pi2Q!s7&!t}%Qi2R!s7&!sy%Ri2S!s7&!t>%Si2T!s7&!t[%Ti2U5cstr!u6%Ui2V!s5$!u9%Vi2W!s5$!u<%Wi2X!s5$!sb%Xi2Y!s5$!t&%Yi2Z!s5$!tJ%Zi2[!s5$!tj%[i2\!s5$!u2%\i2]4cstr!s4$]i2^6heq_G!sD%^i2_!s6$RZ!s6$_i2`7heq_us!#3Y$`i2a8!s7$to!s8%ai2b!s8$argc!s8$bi2c!s8$env!s8%ci2d!s}$L!t5%di2e!s6%!tr%ei2f5!tU$!s5$fi2g9heq_CHEAD!s9$gi2h!sz$LSTR!s8$hi2i!sZ$W!s5$ii2j!sG$STR!t3%jQ2;g01E:S5SQ2:Q1~Q!#rp%!#qm$!#p~$!#p8$!#o-$!#md$!#lx$!#l@$!#k`$!#k1$!#j\$vQ2uQ2{Q2yQ2}Q2~Q!#eq,31Q32Q33Q34Q35Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3AQ3EQ3GQ3HQ3JQ3MQ3QQ3RQ3SQ3VQ3WQ3YQ3ZQ3[Q!#b|%}O2S5TQ!#bl+}!#bl+~O2S5!#a'05V!#b2%!#bZ%}!#bZ+!#bT%5W!#bT0!sk$X!#3B,4S5YQ3iQ3mQ3oQ3pQ!#\y%]Q3`Q3cQ3dQ!#_&%sQ3tQ3uQ3vQ!#[b%yQ3{Q3|Q3}Q!#Z;@!#Sg2!#RP'PO3S5!#SL'!#XZ'!#X;'T!sX1GQ4KO3Q!#W3-!s|$X!#T96XO3S5[!s='!#TB'!#Zs,4OO1S5\O1S5]O2S5^!tN4C!#T>,H!#T35!#V;4!uD,!#X-$@O2S5_!uX-!u2&!u$-!ti15\O2!vF35_O3S5`!vF4!vf+FO3S5aQ!#XO&!#U}A!#ST0!#S,$f8!#Sp;6O2S5bf8!#Sd,5Q!#V8/!#UW<`!s~3e!sn08!sb0!tQ8b!sW;f3!#U90Q!#U4%!#Nu~Q18O2S5c!#L6,!#Rb'5O2S5d!#N],S5e!#FBB!#R`95?!#QqA6Q54!#K7+O7S5f!#M;Y!#NzJ!uj0!#Nz&5CO3Q56!#QIM!#Sd~!v9'!#ST4!#Pg$g!#SDh!#O8Ec!#K225@O8S5h!#LA_!#O'%!#N+g5d!#N+1i!suaE!um0S5j!up,0!vd\g!u`+!tJ@gQ54g01E]S5k!sd$!#Oa$<O2S5lQ1\O3S5m!|8+!#N}4Q5FQ5IpB212!#Bh$!#B}$!#L\$!#LT$!#LL$:!#M@$!#M8$!#M0$!#M$$!#Lx$Q!#;D:!#Kn'2!#Kn+8O2S5nf3!#LV05NQ3Kf6!#u5%Q!#Kw'4!#J[+6O2f8!#M469O2S5oQ3Kf9!#M73:!tG,5O2f;!sf-5P!#L#+9!#L#-9O2!#tu+5L!#?n$5L!$8]%!#Kt~!#Kt+!#Kn11T!#Kn-!#Kk%;f<fEf]fefgOA!x$$A!u-,2:O2S5pQ3K!#DL$O2O2e!sK$B!s+$C!s+$!#EU$E!s+$F!s+$!#Ez$H!s+$!y1%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#F?$S!s+$Ti2k!#J7%!yx%ki2l!s7&!z'%l!s+$U!s+$V!s+$!#Fp$X!s+$Y!s+$!#H|$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#Hk$d!s+$!up%!#VH$g!s+$!#O1$i!s+$jO3O6Q29Q5SQ28!#Gq~!#Gqz5TQ5VQ5WQ5!#G}'!#FE4!#Fi4!#FWW!#C}%Z!#F$25a!s8'M!#s1'Q4\!#DW5!#CU'E!#EM3!#C^$JQ4HO3!#Cl,!#rg,!#Fu2!#Fg+!#F~$V!tK$!s:'P!sC4F!sC,T!t#2!#FW&!#DgC!#Ch&!#rl-6!sI7c!sI3!#DjH!#Eo%!sy15b!ss;!s4%_Q1Bf3O2!#D@F!#B~E!#B5~!#B5+!#ibM!#?'a!#e=$!#?'K!#>Va!#dt%c!#=&&:O2S5qO3Q51Q!#=C$5lQ1[Q1>O1O3S5r!teK!#?Fg<!#?FH<Q54Q!#?$=!#>~^Q!#>lH6O2!#>i2!#>3$5!#dA$5!#>p>3O2f7!#ci34O2Q3CQ5o!#=6-!sc&7f4!$^,&f7!#>R+7f7!x1$Q1@O!$?#$6f8!#>d-!t>%8O2S5s!#>n%s!#>n\!#>hC!#>\$1W!#cF0Tf3!#>R%afefffgO>!wV$!#>T-!tq$tQ3K!#;/$!#>T~!#>T=!s+$k!s+$!#>>~!#>>P1CQ2<!$V]$5S!s1%!#>F~!#>FZ@!x$'Q5tQ5X!xG'9O2S5u!{90!#>q;!$@|&6O3Q3Y!s6$!#DQ$Q5p!sy-;O2S5v!sy0!#?NY\!u&+!$=1+~!$?$$5wO1S5x!s<&28!}t'~Q1O!s\'S5yO2!uY$!#oD+a!#C0%3bQ5UeS5z!$ih$5u!{B$9!$ZZ&!$=4%!sn'{eQ5{!t^$!ug'!tH+:!tH1!$Ze%5|O2!v$$!tH0:Q1~Q!tA+v!tA$;!tA2!sg'}eQ5}!#az_1!#BX1!$983!s%%5]O1S5~O1S60O1S61O2S6!#_7&5^!#Br%!#_d;!sn+61O1S63O!s,$4!#_y4!sU%63O2S65O3S66!sH&62!sK35~O2O3S67!#`%2!u@265Q62O!$;c-[!$7z%3!t&-!tF%0O!sP4DO!$9H4!$;K$!$s$F!s%~!s%:RO1!s$~!s$'2S68Q4M!#Fm+!v7$68!#GF/!$@D1PQ64O!$rR$!w>&!xK/!s/%7!yi'!w8+F!#gI1!#Gt/!#GxP;!#d12;!#Fq;!$<f'c!s\3d!s\0;!#d[0f!tH8!#H@%!so+_Q1Bf;O2!sd1!t73e!t7=!sQ,!t%&!$<~1!t/$:!t/1!ty3O!#fX~Q!#^K+!$6?73Q12Q5A!ya%O3Q!$:CN!#Er^7!#ErH7!#Er1!#KtY!$7xV5m!$7m269!w6I!w&39O2S6:O3S6;!#h23m!$=</4zO1S6<!wR&57!wR~!wR-;!wRI;!wRi!vdQ59Q5BO3S6=!vY=2Q!vQ,;!vQ~!vQ,4|!vQH4|Q!$As0!z}[!$ApR!$E[%6>!vS,6;Q4|!v;~!v;,6>!t3&S6!#rEA6>!#rE1!v>Z!#W3K!#5_,6=Q6>!#p<d6?!s_D!yeF!y8'S6@!xXJ!w0%:!u5+!#rM~5d!tm+A!yMD!$CaPB!u7e!tbP6?!t8G!$B:b!#[\$dQ!#[Q'!#[>J!z|AE!wS0!sr+!#4u]!tw%;Q57O3S6B!#5'G6B!#[vAO!#\+k!#t+-!s+$@i2m5__x1!$1u$mi2n!s5$!$CT$!tm$!s%A!$B16;O2!$B-82!#\k$!%+P'5w!$Ab+6C!#P`%5n!#P`'f<!sp;3!sp%3!sp'!sd,R!sd,=O2f5!#v-1OQ3Kf<!#uF3=!u4,<O2f>!tB7=O2S6DQ3Kf=!#^|3;!#^|+=O2f?!#^|3?O2!$oZ'f@O2S6E!#Ux0OQ3CQ!s;26D!$D@+C!#^Q0!tF&?!#_S-?!#_S3@!#_S-17f?!tI%F!#_R$6F!#_R\!s+M!$D\U!s+$m!s+$n!#`B$5|Q5y!#w~%1X!#w~/2;Q29!#x%,>f?fAfBfCfKfMfmfnfoO!#_\$!#`_-<!uy%!#]P%O2ei2o3H1!$Bz$oi2p3H1!$C?$pi2q3H1!$B0$qi2r3H!#w&%ri2s3H!#wH%si2t3H!$Bf%!$M1$!#aR~!#aR?i2u!#x{%!u+%ui2v!s7&!uJ%v!s+$!#y4~!#y4K6f1O6Q23f5O6Q25g01F@S6GQ1G!#yD~!#yD~!#yD-!$@ui!#U^%!#UZ+!#RM$!#RE'!#:P96@!#:SAp!#KH2!#9R9Q1JQ3TQ3KQ1G!|?&S6Hf!$G9$AQ6H!#j'~!#j'~!#j'n2O6Q22Q6GQ1S!zz~!zz~!zz~!zzT5>!#CCA9!zzOC!zz$S!zz+I!zz,I!zz~!zz~!zzu1|g01GVS6J!%Nj%!s;$zQ6J!%Ox%!s6$!%P?-yQ1{O3O2g01I8!s5&!sK$sg01JZS6!%W`$G!s;%pQ!s6&S!s6%ng01L?S6L!s;$gQ!%UV,4O6Q1kQ!sA,!%VB+!sA$!%Vt$1Md!tU$jQ1m!tU&O>!sX$!s;'!sS$_ei2w2_HpB012wi2x2U!$b}$xf1f0O2n20110!s#$12!s/&!sF$Mi2y2U!#G1$y!sR=i2z1!w>%zi2{2H!$V|${i2|2H!y|%|i2}1!yS%}o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#%q~p%1p%2p%3p%4p%5p%6p'2g0000g001JS1!s-$fS11g002DS12Q!s%|g002iS13Q!s%Lg003NS14O1O1S15O1!s${S16p,3uspO2g0043Q!v6$5MS17!s>%Q11!uJ73Q!tk'8O1S19!sx/:!sr$5jS1;!sd'!sR&<!s6$!u`/!sB,=O1S1>!s2%?O1S1@O2S1A!sr$6Gg007aS1Bg008;S1Cg008YS1D!ts:!sz&EO1S1FO1S1GO1S1HO2S1Ig0099S1JO3g009Wg00:nS1KQ1BQ!s~$;IS1Lg00<cS1Mg00>9S1Ng00?TS1OO1!t_$@jS1P!v?@!s%2G!t_%Q!wB1R!s/'SO1S1TO2S1UO3S1VQ!t^'Q1LQ1MQ!tO$AGS1WO1O2Q1PQ!uq,!s]$XQ!uT%YO3S1Z!se8B]O1O2p,4argcO3!sJ8D5!sJ&env!sJ;EM!sJ%2L0!sH:Fc!sH%1W!sG:H8!u=&g00IOS1[g00J9S1\Q1QO1S1]p,4brk0O2!v|$RO1S1^O2O3!sq5JW!t:&GO3O2!s$'S1_O2S1`O2!tN$VQ1`!sa/g01Pdg01R:S1aQ1^Q1NQ!xJ%Q1aQ1<!s6$!t#$O2!tv$!xY-!ye$bO2S1cO3S1df0!t-'KQ1ZQ1_Q!s:%ZQ1_g00MCS1eg00MaS1fQ1]O1S1gg00NDS1hg00NlS1ig00OXS1j!ti$0Q3S1kg00RLS1lg00S8S1mQ1^O1S1n!ty+3S1oO2S1pQ!s^$Q1kQ1lQ1mQ1<O1S1q!u:+3S1rO2S1sO3Q1g!u}'[Q1]f!w#$cO3i201bpB0120Q1eQ!to$TSS1tQ1]!s|$!t0%nO2S1u!s4'!vQ'S1vO4S1w!t'2Q1hQ1if0Q1sO3!t6&!t1/Q!t+3qO2S1x!t+-!wG$S1yO4S1z!t+8Q1wf0!t+8g00U=S1{!sQ$^O2S1|!sh:!tT&f0Q1vO4Q1z!t|:!sq%<O2S1}!sqAQ1|!sr$S1~!t,0yO4!t&7CQ1DQ17!sq'~O2S20!s4'!sy+}!sf$S21O2S2!zS$;Q!#6N%QO1S23O2S24O2!sv$BQ1Cf0!xI&11z!t<$1S25!t?+g00UcS26!t6'|O2S2!tR+vO2S28O2Q24O2S29!s{+!ty%f0Q!tQ$!t>%!uD'1!uD,!s~,}O2S2:!s4'yO2S2;!s~+<!s~2Q29!zQ$!s~:^!sU3!t8$f0Q!ty+Q2<!se=<!se8Q1^!sf-!sx+!ts'!su=U!su;!u9-!s8%<!suGY!tl<1UO2S2=!vR&>!s|+!t6+!s{=7Q!sV-Q1YO2S2?!so&@O2S2AQ!y&+2=!tP-!xQ$@!sz72?!sM/Q2=!#3K'!sM%g00V@S2!sF'!#?,&p,5CHEAD!#8e%2S2CO2!sm%p,4STR0Q2CO3S2DeS2EQ2DQ!si$g00VZS2Fg00W:p,4rseqp,2spp,3top!#:k$v!#:N$pp,6execfnO6S2GO1S2H!t2,1WQ2HO3S2IeS2JQ2I!t/%Q!t&$X<!sp;3S2KO1S2L!t|-LSTRQ2LO3S2MeS2NQ2M!ss/YD!tw+!sz/O3S2OO1S2P!sq,!v2%Q2PO3S2QeS2RQ2Q!sr/ZHS2Sg00Zk!ss22S2Tg00[kS2UQ2Ug00\JS2VO1O1S2!v~$XO1S2Y!uw-GQ2YO3S2ZeS2[Q2Z!t6/\iS2\Q1fQ1\Q1F!sl%]g00]IS2^g00]eS2_Q2]O1S2`Q2UQ2VO1!ta&g00^ES2a!sE&bO!yu$cO1S2d!tM,2L1Q2dO3S2eeS2fQ2e!tN+Q2\Q2]Q2^Q2`Q2V!s}&Q!sp'gO1S2h!sp/0Q2hO3S2ieS2jQ2i!sp1`!vB-kO1S2l!x&-envcQ2lO3S2meS2nQ2m!sd5argvO2S2oO1S2p!sd-argcQ2!x9$qeS2rQ2q!sd&1[Q1]!zS%O2S2s!s[-utopQ2sO3S2teS2uQ2t!s[12s!sZ$v!sZ,3uspQ2vO3S2weS2xQ2w!{v+^eS2y!yx&!#@@$!v5&RZQ!s?/3S2zeS2{Q2zg00`=Q2Z!xy-1D!ug$TO1S2|!#:u$2}O3S2~g00`d!tl$!~E&O1Q1Cf0i221x!~B$2!s>-!tb%aI!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%!tP'O2Q2Y!t#$!sz&2}O1g00agg00bLS30!tR'!wa%F!sR/!s1-30!x-+f0O1O2!su'XQ2}g00bkQ30!s%&!sw,S!sz&2F!#;R$cQQ2TQ2|!sr'|O2Q2WQ1<!wp'<O2OBO<O<f7O4S31Q!vG$d4S32Q!{R$33Q10Q1JQ2dO2S34g00dYS35p,3apcO1!sD%g00e<!s9'O2S36Q32Q2GO1S37!sg'HO2S38!s?$gO1S39!s?'hO2S3:!s?$oO1S3;!s?'pO2S3<!s?$KO1S3=!s?'LO2S3>!s?$kO1S3?!s?'lO2S3@!s?$OO1S3A!s?'PO2S3B!s?$TO1S3C!s?'|O2S3Dg00eZS3E!#KC-3F!sJ%!#PW&S3G!s[&!sE%H!s4'XO2S3IpB1000!s+%S3Jg00fKS3K!sx0LQ3GQ!s_,UO2!s\1MQ!sW,bO2Q!t@,bO2!s1'c!s\1g00g<S3NQ1<Q1@O2S3Og00gdS3P!sU$<O2S3Q!sc'@O2Q!s?&A!tL3R!sK'!sY$Sg00h@S3Tg00h\S3U!t/%f1O3pB0000i242Ha!zV$4S3VQ3SQ3T!si'!t'/!sF$WQ!v|,!xx$X!uT-!s7$Y!s4'IO2S3Z!tj1[Q3EQ!~1$f6O3Q3S!x-'}O2S3\!sM']Q3KQ!#PD&3^Q3IQ!s~,Y!ug3_g00i@S3`!wk0ag00iaS3b!~[%Q1TQ1JO3S3!{U$!#4x,17Q26!sE$UO2!xu$O3!t%'dg00j:S3e!t%+Q2Bg00jag00kGO2S3f!wO'TO2eO3S3gQ1K!u$$P!u9$TO2O2S3hg00kmS3ig00lIS3j!t{0keS3lQ3kQ3`!un,mQ!u3,H!u3&nO1S3o!s<'X!u3'H!v5$Q1D!sd,p!u>/qQ3e!sA%Q!u#,HO2eS3rO3S3sQ1K!v~&3p!yr%3!xP%O2S3tQ3iQ3j!t&,ueS3vQ3uQ!w:,!{N$!t}+b!t}&w!w29b!{e$!#U|,bO2S3x!u$,Q!w8,b!u$-b!w%$!tz-x!tz&x!sB$O2!tw%!s|0yeQ3yQ3`Q!#9@&3z!tw-<!tw$!tt'!sJ$7!#Eg&P!sY'O2!z_$!vm,{Q3e!sC%!tk$Q!xf$|!xf$\Q3PQ2}!s^&S3}!vZ&!tL+~eS40Q3~!vZ-HO2S41Q!xF'!vJ1H!#U7,!sO$2O2!|k$!t]+43!vM-HQ!x@$44!t\$Z!vX$I!x8'45!v?1!sv$6eS47Q46!#9w+!s%:g00mbS48g00nBS49g00nnS4:g00oZS4;!sI$10CS4<!s1&lS4=!s1%1MS4>!#^8$2S4?g011kS4@!w:$U!s%CWO1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO2S4LO3S4MQ!tl$Q!t?%4FO2S4N!s:1EO2S4O!s:1DO2S4P!s:'<!s+$=!s+$>!#^r$2S4Q!sS'BO2S4RO3!sU:S!sU%S!sU'AO2S4TO3!sO'?!s?&2WO2S4UO3S4VO3!s$,g013fS4WQ!w-'2TS4X!s1%3=S4!#N`$!x?$Z!sq'VO2S4[O3S4\!uO02UQ4KO1S4]O2S4^!sB'L!u11!t`'4IO2S4_O3S4`!sH'X!s+$!t7'4CO2S4aO3S4b!sH1!td%TO2S4cQ!v</T!sH1bO2S4d!tm,2V!vM%eO3O3S4f!v$24RS4g!}N$48Q49Q4:!s~'!xX+_!x91!v7$hQ!vr'Q!vg'!tU'dQ!vG%i!s='!v4+h!v44N!xS3?Q4OO3Q!tu/Q!tn&2aQ49O1!s9$2_!s2$g015>S4j!sa$!s+,g015\S4kQ1Cf4O2S4lf;!sF/Q!sA%9O2f;g016:S4mQ1CO1O4f;Q!s2+S4nO4f2!sZ06O2S4o!sL/O4f1!t'65O2S4p!tF8:O2!sg/!tA1qO4f3Q!uI4!sa&8O2S4r!sX1sf7!ss1!s\4;!t?1S4t!u71O4O4g016XS4u!s;$g0176S4vg017ZS4w!s;'8ES4xg018dS4yQ4yg019DS4zQ4vQ!sL&Q4xQ!sB$Q4zg019dS4{!sB::HS4|!sB;lS4}!x9%;WS4~Q!}I'50g01<:S51Q!s<&JO2S52!u8$<aS53O7O6S54g01=AS55Q4yO1Q!t79Q!t2'=cS5!#7\$FO2S57Q51g01>FS58!sG%>iS59Q1CQ50Q!sP&!#oA'EO1S5:O1S5;!|y$5<O3!sK&5:O2S5=O3O4Q!th$8Q!t`+!vQ;?LS5>!t|9!u;>Q52g01@0S5?!to-2Q!tg%@!tg%A!tU&S5B!ssBAg01@WS5C!w+'bO2S5D!u='7!u=B!s=<{!uOVDQ51Q52!tJ'6Q!xCGQ!x3$Q!x-$Q!x%&D!v8-!#<,$5EO3Q5A!wfMQ!waYQ!w\,2Q!wT'F!wT+G!sfBFQ5CQ50!wDc54!vYJ!{G/FO1S5H!u$%I!vq4!{t+2!vq+JO3Q5F!vqN!yBn!zk&TO2S5K!yM2S5L!yP\K!u]'4O2S5MO3S5NQ5I!u[f!yNF7!t3&!t1D!srFK!z2+O!v'J!s^%I!s^+PO8!udF!yuF>O2!w-$J!uUh!zD+=O1S5QO2S5R!t,$M!u0+S!t0a=!yf0!sr`!ze&6O2S5T!xR:!tZ@!zZ-!sr&^O2S5UQ!zZ%V!sB1<O2S5WQ5JO3O3!u<$E!zv+!s$7g01A!#5=,zO2S5Xg01A`f0f2Q2Bg01BRS5Yg01C2S5Z!#b{$!s6%Rf0f2O2Q5ZO3dg01D>!tR$Jf1O3O4S5[i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#a3$9i2:4__x!#bZ$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!#bd$Ai2B!s5$!t\%!#RV$!s%@3ng01D]S5!#Z/&5]!#dp%4!#QL'f;O2S5^f5!#Tc,!#TF&f:O2Q3Pf:!#TD'wQ!sr'!so&6!#Ua'f5O2f<!sl7;!sl%;!#Qt%Q!tT+<!tT,!zL$_f=!#V9-c!t;+S5!$&7%f9!#[,'!sY%a!sY0!t>%9O2S5b!#`g'f?O2S5c!#\Z-!ss&=f8O3S5dQ5d!s8'Q1JO!#e:$6f=!#im&!tB'^!uA$!#um$<O2O2f=!tI'!s+b128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q42Q3xQ3pQ1XQ2;Q28Q1I!#Uu&cQ1YQ1Uf3f8f9f;f<f?fGf_fcfgfiOFi2C7__arith!{\$!#vw/Q2?O!#vx$ei2D3H16!sJ$Di2E3H15!s3$Ei2F3H14!s3$Fi2G3H13!s3$Gi2H3H12!s3$Hi2I3H11!s3$Ii2J3H10!s3$Ji2K2H9!s2$Ki2L2H8!s2$Li2M2H7!s2$Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q2H!tI%Qi2R2H!tH%Ri2S6__sat!s~%Si2T!s6%!tB%Ti2U7!s6$!t_&Ui2V!s7&!t}%Vi2W!s7&!sy%Wi2X!s7&!t>%Xi2Y!s7&!t[%Yi2Z!s7&!tx%Zi2[5cstr!uG%[i2\!s5$!uJ%\i2]!s5$!sS%]i2^!s5$!ss%^i2_!s5$!t;%_i2`!s5$!t[%`i2a!s5$!t{%ai2b!s5$!uC%bi2c4cstr!s4$ci2d6heq_G!sD%di2e!s6$RZ!s6$ei2f7heq_us!#5j$fi2g8!s7$to!s8%gi2h!s8$argc!s8$hi2i!s8$env!s8%ii2j!s}$L!t5%ji2k!s6%!tr%ki2l5!tU$!s5$li2m9heq_CHEAD!s9$mi2n!sz$LSTR!s8$ni2o!sZ$W!s5$oi2p!sG$STR!t3%pQ2@g01E:S5eQ2?Q24Q!#}}%!#|z$!#|3$!#{E$!#z;$!#xq$!#x,$!#wM$!#vm$!#v>$!#ui${Q2zQ31Q2~Q33Q34Q!#p~,36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ3FQ3JQ3LQ3MQ3OQ3RQ3VQ3WQ3XQ!#jp-5O3S5fQ3]Q3^Q3_Q!#mc$23O2S5gQ!#mS'23!#mS'24O2S5h!#3[-S5i!#lq%!#mA$23!#mA+!#m;%5j!#m;/!sk%k!#4B,4S5lQ3mQ3qQ3sQ3tQ!#gS%aQ3dQ3gQ3hQ!#id%zQ3{Q3|Q3}Q!#dC$41Q43Q44Q45Q!#bt@!#[@2!#]2'!#`g'!#`H'a!#ZM0QQ!#__$!#_F,!sn$e!#[\3ZQ4eO3S5m!s='!#_-'L!t34!#[Q'h!#[e+bQ4R!t3,!#[\'!#]N5!u4+!#]E$GO2S5n!uH-!#]N4!#`a04JO2!tX35nO3S5o!v64!tx+PO3S5p!#]NJ!#ZB0!#Z#$f8!#[<6of8!#Z{,5!s2-2!#\q>l!st3r!sn08!sb08!#\];7O2S5q!sa;f3!#\30Q!#\+%!#QL~Q18O2S5r!#Q?6A!#Ym'15O2S5s!#N],S5t!#U0~!#U0&!#S-%u!#K:'v!sfBuQ5C!#NT+O7S5w!#U3Z!#R<Jr!#R<6=O3Q5u!#XVd5P!tLBI!#Wq~!#Wq5u!y@7MO3!#Tl~!#Tl/r!#P?I!#T?,5vO8O8S5x!sZD!#R1as!#R1/S5y!suaT!ug0S5z!uH,!|j]!w{%W!#R8%{!vl'!saA{Q5Cg01E]S5|!sf&1]O3S5}!z7+!#RU4Q5XQ5[pB212!#D/$!#DD$!#P4$!#P+$!#O|$:!#Pp$!#Ph$!#P`$!#PX$!#PP$Q!#<V:!#N4'2!#N4+8O2f3!#Nq66O2S5~Q3Pf6!$%0%Q!#NA'4Q17Q5af8!s_15bQ3Pf9!#OK3:!t=,5O2f;!s\-5~!#Nc+<O2S6!#M,/!sf'f6!$SX&f9!#N]-9O2!$#$+!#NS$9O2S61!#AM$61!$EM%!#NMU!#NSU!#NA%!#N>&1U!#N>,Y!#N8,Ef]fefgOA!xM$C!u8-?O2S6!u1$!$F|%O2e!sK$!#GH$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#Ge$S!s+$T!s+$U!s+$V!s+$!#Gt$X!s+$Y!s+$Zi2q!#L%%!zE%q!s+$!z]%\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#J$$d!s+$!uA%!#Yn$g!s+$!#P{$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pO3O6Q2>Q5eQ2=!#IR~!#IRt!#IE$5gQ5iQ5jQ5l!#IQ&!#Gq4!#H=4!#H'W!#Eo%W!#Gb25p!s8'UQ4i!#D[,!#FI2!#EG+O!#GJ9S!#~H%!#E^'TO!#HW;!#HI+!#H`$cQ4[!#H-+_!sC4P!sC,a!t#2!#HI&!#FYC!#Ed&6!#Dd,6!sI7p!sI3!#FfH!#Ga%!sy2o!ss;!s4%kQ1Cf3O2!#F2F!#DeE!#C7~!#C73N!#C+Qx!#=h`7!#ja/!t<D!#>~a!uY%r!#i,&:O2S63O3Q5?Q!#=]+\Q1?O1O3S64!teK!#?ngV!#?`HVQ5CQ!#?M=!#?K^Q!#?9B5_!#?285!#f}$5!#?/8!#fJ$3O2f7!#fG34O2Q3HQ5b!#>U57f4!#>U'7!#>U+7f7!x&$Q1A!$H1%6f8!#>g2^f8O2S6!tg%Q65!#>g\!#>aC!#>U$1X!#eg0Uf3!#>K%afefffgO>!wO$!#>M-=O2S66Q3P!#;3$!#>M~!#>MC!s+$!#>B~!#>BP1DQ2A!$b+$5e!s1%!#>J~!#>J~!#>J-E!#D#&Q62Q5k!xw'@O2S67!{i03E!y''Q66!sQ->O2S68!sQ1!#?HF`!su+!$G8'24!$I1$69O1S6:!s<'=!}j&24Q1!zX+S6;O2!tL$!$I-,!#C&%3fQ5heS6<!$H~$68!{8$>!$g9&!$G;%!sn'=eQ6=!t^$!v$'!tH+?!tH1!$gG%6>O2!vA$!tH0?Q24Q!tA+7!tA$@!tA2!sg'?eQ6?!#cH_!#BR2:!#``/!$F:$4]O1S6@O1S6AO2S6B!sJ'LQ4[O!$?p6!$AG$<O2!#A`/!$GP06AO1S6CO1O1S6D!#ap4!sU%6CO2S6E!sk+6B!sH-^O3S6F!#am2!u@26EQ6B!#C[%!t0%[!$@y%:!sz-!t;%!wR$!sP1N!uU<!%#{F!s%~!s%CSO1!s$~!s$12S6GQ4U!xY,!vF$6G!xm0!$Jk1F!s^%H!y-,6DO1!wG%!sW-6HQ!xm2!s/%F!sL'!#i+'P!$G-,!#ih/!#HK1!#HOP!$C]05q!$Do/!#GH0!$F/'pf;Q4n!#HE6!#HK/;Q4t!$Dg-s!$F\1;!sV23Q4q!#gW~!#gW+s!$9e<!$@j$!%04$2O3Q57!$=Z~!$=Z+J!#DtHJ!#Dt1!#K%Y!$AeW}!$;>26I!w6J!#`9'!w&%9O2S6J!$38%!wL/}Q!$Fa$J!w:~!w:-M!w:IM!w:i!vLRUQ5R!vA9!#mk';!zb'M!#kfe!$I/C!#kf~!#kf5F!}Z6!yK%!$G|e!$G?IK!uddL!#4@[K!xn&!$Foe5G!s_D!|<F0!#S\3!s[E6!#5,&O8!#pZ~5s!t5&S6K!y$D!$EvPR!u7e!tbP5GO!$G,c7!$E#l!zQ&sQ!#Yf&!#YSK!s}AT!w}0!ut,!#7s\!tw%MQ5JO3S6L!#8%G6L!#Z3AO!#ZAk!#rf-!s+$@!s+$A!s+$!$=%$!s%@!#Zn'3Q17Q5^f4!#Zn62!#Zn$!%7<'69!$BF+6M!#Nm&6Q1<!#Yp$!#Nt%f<O2!sw9!$46$f3!sw+!sk/^!#rF$!sk'=O2!$EA260Q3Pf<!#t#3=!#t#+<O2f>!tI7=O2S6NQ3Pf=!#]53;!#]5+=O2f?!#tg-c!$y~'f@O2S6O!#Sz/60Q3HQ!s;3N!#uC+C!#\[0!t?&?!#]]-?!#]]3@!#]]-17f?!tI%P!#]\%P!#]\\!s+M!$E>g6>Q6;!#v%%1Y!#v%/2@Q2>!#v+,>f?fAfBfEfLfMfmfnfoO!#^+$!#^i-A!uy%!#[Z%O2ei2r3H1!$Bz$ri2s3H1!$C?$si2t3H1!$Aw$!$Nb$!$>k$E!s+$F!s+$!#_G~!#_G?i2u!#vt%!to%ui2v!s7&!u5%v!s+$!#w,~!#w,K;f1O6Q28f5O6Q2:g01F@S6QQ1<!#_q~!#_q~!#_q-!$@Bi!#S$%!#R|+!#Q<$!#Q1'!#:%]W!#JvHW!#Jv3!#9U8Q1KQ3SQ3P!x/$!|T$S6Rf!$G=$CQ6R!#hJ~!#hJ~!#hJn2O6Q27Q6QQ1^!{L~!{L~!{L~!{LxU!{LIU!{LN!#<-%^!$Lk%^!{T+S!{T,S!{T~!{T~!{Tv2g01GVS6T!%Z:%!s;$0Q6T!%[E%2O6!%[d0~Q21O3O2g01I8!s5&!sK$xg01JZS6UQ1M!%5+$6Q1uQ!s6&^!s6%sg01L?S6V!s;$lQ!%`o,4O6Q1pQ!sA,!%a[+!sA$!%b5$1Md!tU$oQ1r!tU&O>!sX$!s;'!sS$dei2w2_HpB012wi2x2U!$el$xf1f0O2n20110!s#$12!s/&!sF$Ri2y2U!$dp$y!sR=i2z1!wb%zi2{2H!$WZ${i2|2H!y|%|i2}1!yq%}o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#%qyp%1p%2p%3p%4p%5p%6p'2p'3g0000g001JS1!s-$fS11g002DS12Q!s%|g002iS13Q!s%Lg003NS14O1O1S15O1S16O1S17O1!s$7S18!s?9!s$ES19!s1,:p,3uspO2g01SRQ!vB$5MS1;!s>%g00VZS1<g00\iS1=g00MaS1>g00J9S1?!uj-!u0&@O1S1A!s2%Bp,3bsbO2S1CO1S1DO2g005jS1EQ11!s\/F!s6$!v//!sB,GO1S1H!s2%IO1S1JO2S1K!u%$Tmg00:nS1LQ10!sj$4O1p,4argcO2Q10!s2&!t='!s%5AO1S1MO1S1NO1S1O!t6%P!s,%QO1S1RO2!t:$VGQ!t5$g0099S1Sp,4envcO2S1T!t8%env!t8%PO1S1U!s^&Wa!s^%Q1Sp,1G!te&1G!t}'!sM&Y>g007aS1Vg008;S1Wp,5CHEADQ1;!s%+g00UcS1X!sc$!u2$Y!ue+S1ZQ1XQ!s8$!th'[O2S1\!uu1!w#+5!u\%]!y2/^O2Q!t,&!v/$_p,2RZO2S1`!s@&Y!u<%S1aO2O3g01ZZ!uT$;Q!t7,3!t=-!{,$b!t2/!wa$!x{$1\4!v;-!t7&d!v?$2RZ!v@109W!sR$VQ1Wg00;IS1eg00<cS1fg00>9S1gg00?TO1!sU$@jS1h!{,%!xm7Q!tZ%i!s,%jO1S1kO1S1lO2O3S1m!t:+Q1eQ1fQ!t'$AGO1O2Q1hg008YS1n!t-'lO2!t3$!y`$o!si%p!si8B]O1O2!w{'3S1q!sM8D5!sM&!x8$3S1r!sM8EM!sM%2L0O3S1s!sK8Fc!sK%1WO3S1t!sJ8H8!uP,IOS1uQ1?Q1OO1S1vp,4brk0!uY&i!wW$3S1w!sl5JWS1x!t;&GO3S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S2!sy$LQ1mQ20!ss/g01]P!x~%!x:$1^lS21Q!#4D&!|#'O2S22Q1oO2S23O3S24f0!ss'LQ1pQ1~Q!s:%!s1$1LQ1qQ1}!s:&!s1$1LQ1rQ1|!s:&!s1$1LQ1sQ1{!s:&!s1$1LQ1tQ1z!s:&!s1$1LQ1wQ1y!s:&wQ1yg01_I!u@2`eS25O2!}y+!yI'ZO2Q1[!vs&!}S/!#5N$26O1S27!s2%8O2S29O3g00MCS2:Q1>Q1vO1S2;g00NDS2<g00NlS2=g00OXS2>!tK%MdS2?Q2=Q25g00S8S2@!tT$!{v2!~q$!t@%AO1S2B!}e-2CQ1`O2S2DO1S2EO3S2FO2S2GQ!t3&0Q3g00RLS2HQ2@Q1YO1S2IQ1gQ!xz$3S2JO2S2KO3Q2;!v;'uQ1vf0O2Q23O3i201bpB0120Q2:Q2;Q2<!u'$>Q1fQ25O2S2L!s4'EO2S2MO3S2N!sv2!s\%f0Q2KO3!t%&!s|/g00TSS2O!sQ$H!sv'IO2S2P!s4&!u''2S2QO4S2R!t18Q2Nf0!t1;U=S2S!sQ$!z_$T!sh:!s+%Lf0O3Q2R!ss8Q!sn%1YO2S2U!snAQ2TO3S2VQ!uU'f0Q2QO4!t#61WQ1n!xt$!sn%VO2S2!s|+!v<+U!sf$S2XO2S2YO2Q1EQ!#=?%OO1S2ZO2S2!z~$W!tf%f0!x;&11z!t<$1S2\!t?7LO2S2]!s4'TO2S2^O2Q2[O2S2_!sv+!s[%f0Q!tL$!t9$!u?+1!s~-X!sp'UO2S2`!s4'QO2S2a!s~+b!s~2Q2_!z>%!s~82D!sU3!s[&]!s[-b!te=Y!se;!y+$!s\%!u2$f0Q!ts+!t\=9!su8f0!st3Q1Y!suE!#?c$!tm89!zs&c!vS&d!s}+!um+!uj=;Q!sV&a!sd&eO2S2fQ!xs+2c!tE-!u4$e!so8a!sM/Q2c!#3-'!sM%g00V@S2g!sF'!#:x$2S2hO2!s]%p,4STR0Q2hO3S2ieS2jQ2iQ!sY&<g00W:p,4rseqp,2spp,3top!#=&$v!#<b$pp,6execfnO6S2kO1S2l!t,,1WQ2lO3S2meS2nQ2m!t&/X<!sp;3S2oO1S2p!tw-LSTRQ2pO3S2qeS2rQ2q!ss/YD!tw+!sz/O3S2sO1S2t!sq,!#D\%2tO3S2ueS2vQ2u!sr/ZHS2wg00Zk!ss22S2xg00[kS2yQ2yg00\JS2z!#8M${O2S2|O1S2}!uw-GQ2}O3S2~eS30Q2~!t6+Q1=Q1Bg00]IS31g00]eS32Q1BO1S33Q2yQ2z!#Hr&vg00^ES34!sE&5O4O2S36O1S37!t;,2L1Q37O3S38eS39Q38!t<2Q31Q33Q2z!s}&Q!sp':O1S3;!sp/0Q3;O3S3<eS3=Q3<!sp033!v0,3>O1S3?!wp-envcQ3?O3S3@eS3AQ3@!sd5argvO2S3!uF$C!sd-argcQ3CO3S3DeS3EQ3D!sd'uQ1v!zA%O2S3F!s[-utopQ3FO3S3GeS3HQ3G!s[12s!sZ$I!sZ,3uspQ3IO3S3JeS3KQ3J!sY%g00^eS3L!yf&!#Cu$!v5&RZQ!s?/3S3MeS3NQ3Mg00`=Q2~!xg-1nQ1<Q2xO1S3OQ1FO2S3PO3S3Qg00`d!tl$!}v&O1Q1Wf0i221x!}s$2!s>-!tb%a!#Af%f1f0O3O1i231y!sR$!~M%2p,1G!z/%g!tP&O2Q2}!t#$!sz&3PO1g00agg00bLS3R!tR'!wa%<!sR/!s]/R!x-+f0O1O2!s>&2|Q3Pg00bkQ3R!s%&!sw+2w!sz'<Q1ng00cQQ2xQ3O!sr&3OO2Q2{Q1F!t''FO2OBO<O<f7O4S3SQ!vG$d4S3TQ1CO1S3U!#Lp$Q1DO2S3VQ3TQ!{k%W!s?&37O2S3Xg00dYS3Yp,3apcO1!sD%g00e<!s9'O2S3ZQ3TQ2kO1S3[!sg&2lO2S3\!t$$!{{$]!t$';O2S3^!s?$!zr$_!s?'CO2S3`!sq$oO1S3a!sq'!z0$b!sX$!|2$c!sX'?O2S3d!sX$sO1S3e!sX'tO2S3f!s?$!yL$g!sX'OO2S3hg00g<S3iQ1FQ1JO2S3jg00gdS3k!v4$!yx$l!vB'JO2Q!s?&KO2pB1000!s+%S3m!sK'!sY$ng00h@S3og00h\S3p!t/%f1O3pB0000i242Ha!xd$4S3qQ3nQ3o!si'!t'/!sF$rg00eZS3sQ!{]$f2O3S3tQ3n!uD'PO2S3u!tZ'vg00i@S3wQ!|4+xg00iaS3y!{Y%!t]$SO3S3zO1!s9&3OQ1;Q1X!sB$h!sa,{O!{M$2O3!t-'|g00j:S3}!sK%Q2gg00jag00kGO2S3~Q3leO3S40Q1LQ3uQ3kQ3P!zM%2S41g00kmS42g00lIS43!t:+44eS45Q44!|T-W!}f+mbS46g00nBS47g013fS48g00oZS49!sI$10CS4:!s1&lS4;!s1%1MS4<!#T~%S4=g011kS4>!|b$!#8c$O2S4?O3Q!s;&zO2S4@O3g014RS4AO2Q34Q47O1O3Q32!s0$g015>S4BQ1WQ!s+$g015\S4CQ1Wf4O2S4Df2Q!s5%6O2S4EO4f1!sQ%!s=&5O2S4Ff3g016:S4GQ1WO1O4O4g016XS4H!s7$g0176S4Ig017ZS4J!s;'8ES4Kg018dS4LQ4Lg019DS4Mg01:HS4NQ!sQ&Q4KQ!sG$Q!sB%lS4O!t}%=cS4P!ug$!to$Qg01<:S4Rg01>FS4S!tx$!s+3g01>iS4T!s1%;WS4U!wh$YO2S4VQ!sw%12!w5+WO3S4XQ!sW$Q!sG,!#P|%2O3S4YO3S4ZQ!so&^O2S4[O3!sY'!s<%_O2S4\!sd'@O2S4]O3S4^O3S4_!t,4G!t$%`O3!vl$<aS4aO7g01=AS4bQ4LO1Q!vA9Q!v<$Q!ut:!s+'!t4%!xU$cQ4XO3Q4YO3!t{&28O2S4dO3!sT'!s<%CO2S4eQ4^O3O3S4fQ4`O3Q!w5$b=!t&-cQ4Q!sr+!#Zq$O4Q4aO7O8g01A>!u,,MO2S4gg01A`f0f2!}@$1BRS4hg01C2S4i!#<Y$!s6%Rf0f2O2Q4iO3dg01D!{T$1Sf1O3O4S4ji254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#:i$9i2:4__x!#<8$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$!u~$!s%3V!|;$Q!#bk,!#J8%1O!#aO%f2O2S4kO2Q!#a}'_f3O2!sF+4O2O2O3!#5T&!sp/;f1Q!sa%!sP$!s\%28O2Q1;Q2C!ss&!sg%!sK'5!sK%1!sd$f6O!#[R$!#5x&pB1128!s+$9!s+$:!s+$;!s+$<!s+$=f0!#G]&!#?L$2RZ!#Co%!#C8%!#B-$fnO7i2>7__arith!w>$>!u<,2cQ1a!#Ki%ei2?2H9!sI$?i2@2H8!s2$@i2A2H7!s2$Ai2B6__sat!sN%Bi2C7!s6$10!s7$Ci2D!s7&1!s7$Di2E5cstr!ss%Ei2F!s5$!sv%Fi2G!s5$6!s5$Gi2H!s5$5!s5$Hi2I!s5$4!s5$Ii2J!s5$3!s5$Ji2K!s5$2!s5$Ki2L!s5$!tF%Li2M!s5$!tf%Mi2N4cstr!s4$Ni2O6heq_G!sD%Oi2P!s6$RZ!s6$Pi2Q7heq_us!zx%Qi2R8!s7$to!s8%Ri2S!s8$!w2$B212Si2T!s8$!wK$B212Ti2U!s}$L!t5%Ui2V!s6%!tr%Vi2W5!tU$!s5$Wi2X9heq_!xE%B212Xi2Y!sz$LSTR!s8$Yi2Z!sZ$W!s5$Zi2[!sG$STR!t3%[Q2eg01E:S4l!#R/$Q!#PR%!#OT$!#Ne$vQ2uQ!#Lm$!#K]$!#Jq$!#J9$!#IY$!#I&$!#HU$3NQ3MQ3SQ3QQ3UQ3VQ3WQ3XQ!#CW,3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3bQ3cQ3dQ3eQ3fQ3gQ3hQ3jQ3mQ3qQ3rQ3tQ3vQ!#Az$2ZO2S4mQ!#Aj'2Z!#Aj'2[O2S4n!#Am/4o!#A0%!#AX$2Z!#AX+!#AR%4p!#AR/!sk%q!#AU/4rQ3xQ3|Q40Q41Q!#?#-46Q47g00nnS4sQ4@Q48Q49!s@$@!s/'!#>F'yQ2{O1S4tO1S4uO2S4vQ4:!sJ$=!sM'{O2S4wO3O3O3Q4A!~e$!t3$!t$+g012TS4x!s1%3=S4y!t[$YO2S4zQ4wO3!tH'x!s+$zQ!#?a$@!sz+!#?S+!#?U+Q!#?P,Q!#>i%f2!s6ECQ1Wf2O2O4O4!#?g$!#?M&Q!#?F%Q4I!#>i9?LS4{!#;j8!#<%?!#:W$SO2S4|g01@0S4}!#;y&bO2S4~!#:n%!snB~g01@WS50!sy'FO2S51!sc&S52O7Q!#=c'I!twVcQ4RQ!t\-!sr'!ukW|Q4}!#?m,cO3S53!u^H53Q50g01E]S5!zw$51Q1vO3S55!#>6&7O8O8Q4gQ4jpB212!#6^$!#6s$7!#<m$!#<e$Q!#;y%!#u0%f1!}5$f1!#HK%!#RO'2O3!sK+!#;D$3kQ4k!#_N%!}Z/!#:k-f0Q3Pp,1Gf2fCO!#7|$>!sn,1aO2S56!~N$!#_p$O2e!sK$?!s+$@!s+$A!s+$B!s+$C!s+$Di2\!#9k%!#8Z$\i2]!s7&!#8z$]!s+$E!s+$F!s+$!#6q$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#76$S!s+$T!s+$U!s+$V!s+$!#7E$X!s+$Y!s+$!#9Q$[O3O6Q2dQ4lQ2c!#7D~!#7Dn4mQ4oQ4pQ!#6&6p-0p-0Q!#BW5!s%'!#580!#4g&!#5-$_O2S57!#6E+4uO1S58O2!#5>+v!s/'w!#5<%!#5>&!s~9z!#7:0!s%$58O1S59O1S5:O1S5;O1S5<O2S5=!t6,!s\$5;O2S5>!sy95:!tf/!#8&059O2S5?!su24tO2S5!#8{'?!u8+!u>/!#7VCD!#7A+Ef9!#7L19!#7L%9!#7L-!sd/Ff9!#7]+f3!sC1!sa$8O2f7!sJ-!sV-O4!#89C!#5G9g01b`S5A!sB7f;O6Q!#7#d!#63$!#Ox'3Q1@O1S5BO1O2S5C!#7?3!t2W!#QG'GO1S5DO2S5E!#8F9!t,]HO2S5FQ4RQ!u+M!#9\8!w6:<O6!tWB]!vj$!#;o$!$-<&S5G!#99'!u]a!#QQ$!#TS'cO2S5HO3!x-,5BO2S5I!vrg!vg%!tA&!#U2,5EO3S5J!#Rm'!uHgcQ5I!u=%!#<j+?Q1IO1O3S5K!t8h!vQ%:O2S5L!vO$c!#?Xmf!#B&HfQ50Q!#?71!s$1!#?EF!#T|$!#Tt$!#Tl$!#Td$i2^4__x!sR%^i2_4__x!sZ%_i2`4__x!sb%`i2a4__p!#V2$ai2b4__p!#V2$b!#:#D1Lf9Q3kf8!#@^'0Q1Sf8!#@h'7f:!#U<&f9!s2%Lf>Q10f7!$7:-!s^$!#VG,6!#U0'7O2S5MO2!{I$f9!t#+<!#V3/5M!sU&8!st%!#Vs+9!#U|,;O2S5N!#Vv$0Q1;f7f;O2Q1K!tO&:!u/%!#Au'!#W9,9!si&!yK$OO2Q5N!#W<6<!#W<$S5P!#CH$5P!#CH8!s+M!#W_C!s+$^!s+$_!s+$`!s+$a!s+$bf0Q1dQ3uQ3PQ2t!#X1-Q1D!#X4<2f:fCfLfnfofpftfuO!#SF$!#E3,2cO2S5QQ3k!#BV$!#E3K!s+$\!s+$!#Du~!#DuV1nQ2f!$$c$4l!s1%!#D}~!#D}xs!wV'Q5QQ4q!wu'dO2S5R!yt/Q3s!#J6&Q56!sQ-eO2S5S!sQ1w!s|+!#nr'2[!#nr$5TO1S5U!s<'c!}}&2[Q1h!s\'S5VO2!tS$!#_{&Q3}!#I#%3~Q4neS5W!#Lr$5R!yj$d!$,:&42Q43!sn,XeQ5XQ3w!u1,!tH'1a!tH0!$,S&5YO2!uJ$!tH/!#Zg$!tA+S!tA$e!tA1!sg+ZeQ5Z!#Hv7!#5r?!s%@!#H9%s!#XD6!s%:5<O1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5!xc$e!#H^0!}n$f!#HB0;!s+$<Q1NO1O2!sP'_!#Hk4!sO+A!#@]$g!sR']O2S5h!sU2!sE,\O2S5iO3Q4?!#H{-s!#L06!$N~1!s%D2!sVR!s%J8O1S5jO1!s$SS5kO1S5lO1S5m!sUGnO2Q4@!w0<!$B6'jO1S5o!sZ%p!wn/`O2S5q!sg;!sY$2S5r!sU'^O2S5s!wq3rQ!x,/!wV1!t=&!#OB-!sG2!t2&tQ!#No$!sD$5tQ4v!#N[-!x`&@g01cDS5ug01d0S5v!sk$]g01dQS5w!u3,!v8$14!v&-3!$E@0!xh/2!s%4!sSP!s%}!tC+9!xyC!s$~!s$%2O4!}+J!zx,S5!$FD$5y!#U]6dO1S5zO1S5{O1S5|O1S5}O2S5~!yA2!se+5|O2S60!{UB!s%~!s%4k!vR@!s$HS6!s/+2!s,%3!|@%f!u^;!sW$!}x+bO2S64!sR<2!wH$65!sU'aO2S66!sU265Q!~c/!w<%7!~4/5i!}U$!}I7Q5uQ!}?&3!$Vz$67Q!}B/11!vb?!ue$!v24!$U_%4!si-!}883!s%d2!s%Q!#7}V!s$3S6!~-?!|x9z!#=~A5}!t$%:!t1';O1S6<!s2%=O2S6>O!#^M06<O2!s71;O2S6?!#<o+60!xX'S6@!t`-!#p~7yQ6=O1S6!$eM$6BO2!#_|26AO2!su'CQ!#q{2!#3W1!w3$6!$h-%S6DO2S6EQ4@O3S6F!sZ06EQ5!s=$G!vP<6B!vv$3S6H!|51=Q6>O3S6I!s=4?O3S6J!sx96:!ss%K!|?4fO3S6L!s=&64!|K'h!}4'[O2S6M!|V3O!#t-&!#Dp$!v1@!zhNxO1!s$D!#>}0?!u#'@!uo3!#7;4!#gN&5{O2S6N!sE24zQ5e!sY5!#4$$!sH+i!u~9!$'>$!#9b;!~US2Q5l!v%ES6O!#6%$P!#wk%!yy/P!uc'zO2S6QO!#@Z9!t?+!tfJ!tl&!#9<J2S6R!#8f/!tk'!#7w-!s:%RQ!#C,$!sH'5>!w,1!#7_0!#7W16D!#6z5!#AL1!s%+!uB16!#@8B!#54'!#3X$!~g5!~<+!~-+5!zU'!}t+!}f+!}X+!}B+5~!s8'L!zO4q!zc6sO3Q!}H7O!}LM!yO$!|Y;!y864!x;'SQ!|F%!wk%S!x5$O!{n3!s+&!#pp3!u_,Q!$#WP!s+5CQ1Wf?O2fC!#n6,4!s2-C!sV6C!sV28!#nf-!#p2+!s^4A!s^26!s>&;O2!t8/!#p_%C!sD&=!#p_:!t-4@!t-25!u>7!sP$:O2!#pl0!u^3!sR-B!s|27!s>&<!u+$3!u+:>!u+'!#qnZ!#q&MNO2S6T!#ghG6TQ50Q!$&\'!#j2E!$,,:9dS6U!#m+U1Q4RQ4|!tO'6Q!$BgH!u`$67O2!#mk,T!sw'!#r{'2Q5!$mQ$2O3Q6T!$Ai,!#q~Y!wKGW!#l&HW!#l&1!w@YQ!w;X5!w;2S6V!w>J!#ql'FO3S6W!wD45!#xG0AO1S6X!wG&4W!wG~!wG-!#q?&S6Y!sVBc!wJj!v\K!$JW@5O2S6Z!w&-IO3S6[O3Q5JO3Q!$JZ-e!sL'!$Lk&2AO2S6\O3S6]!#8P$!w_;2Q!wW,c!wWO!#4-K3Q5D!#:u$^!#vhg!t&/2Q2!#ak$6_!t&g!#z3$!#6',!sr^6\!w;$!tv%7O2!szhZ!$$cl5I!tn,2B!tni!$&S$!wRi!th&7O2S6`!s}$!yUL!#32[6\!#7SG6\Q4}Q!$&Uq!s+$6[!~;$S6aQ!$&X01!~/$b!y[h`!~l-!tJ/aQ4[O3Q6]O3Q6W!$&`L!$-bOE!$-bB5E!$-b,U!zV+!xey5G!x8$I!xeH5I!th-R!thO!xmE6ZQ6b!x_%!$,gh!$,\$6Z!sr4!#<7\!$/s&4WO3S6c!|9Ic!$,jC!s$;!$-&^!$,z$!$,r$!$,j&c5__x1!$PB$ci2d!s5$!$,z$di2e!s5$!$,{$ei2f!s5$!$]0$fi2g!s5$!$]1$gi2h!s5$!$]2$hi2i!s5$!$]3$ii2j!s5$!tv%ji2k!s5$!u#%ki2l!s5$!u0%l!s+$a!#xC_!$I='>!$I=$>!$/]&3zg01D]S6d!#zA%!$-c$A!$/8&FfDO2f@!#zb,!sq+3!sq%3!#zZ&5TQ!sl'S6e!#{a%5!$lz&2[fEO2f5!sp74!sp%4!sp'!sd+!$//-8Q!$-}=>!#RD%!t:+FO2f6!t:/!t7$?!$0>%SfA!$1F'>fF!$2G'AfFO3S6f!$1a&!sA-?!s2$!sA+D!sA%!u8'F!t#$fF!$2y>C!$2,'DO2S6gO!$2y%B!tY+G!ug/Q6g!sU&EO!$2y1HO!$2y+!x5$!$4L$T!tQ&U!sE%!%J--!to-R!tj,fEfFO2S6h!$3P-F!sb,SQ6h!$2m$6h!$2mb!s+k!$3]Zc!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$af0Q1TQ3{Q5YQ5VQ3OQ3P!%#T-Q3IQ3CQ3?Q2t!$4J%!$ei-!$4V-Q1D!%$o%2eQ2df2f3f5f6f8f9fBfCfKfLfMfOfPfTfvfwfxfzf{f|f}O!$2T$!$4w-f!wc%!$2X%O2ei2m3H1!#5_$mi2n3H1!$Sb$ni2o3H!$Rb%oi2p3H!$S$%pi2q3H!$ez%qi2r3H!$f@%!$dP$!$5jMi2s!$Sr%!tC%si2t!s7&!ta%!$l\$!$T'~!$T'Qaf1O6!%:o$6Q2`g01F@S6iQ1Y!$T;~!$T;~!$T;+!#`Y&!#`U+!#\M$!#\9+!#={\V!#=mG4V!#S13!#=C8!$@H,Y!$fd%Y!{9&S6jf!zM%>Q6j!$==~!$==~1!uC$6Q2^Q6iQ2D!yt~!yt~!yt01!$8X-!$j,1wO!$iI2!sJ45@!sJ,!#hB7CQ1Wf1O2!#d$Y!#ZeE!#N\:!#Fzb!#Y^-cO3O3S6k!#G,Hk!#G,3!#F]@!#C`/0!#=x$0!#?i0!$J1,!#Ac'!sA$S6l!#=q%l!#=q2128f!%\l$fnO!#8t$!#9l-D!#9l%D!#9l&!sH$!}K~!}K~!}K$Yg01GV!%OT%!s8$Wg01I8S6m!%Pd%2O6!%Q$0VQ2XO3O2Q6m!s3&!s^$Pg01JZS6nQ1fQ1Y!s;%MQ!s6%2D!s6%Kg01L?!s8$HQ!%U{,4O6Q2Gg01O>S6o!sF$=Q25Q2E!sA%!%TY$!%Wp$FQ2J!tN%!sO+!s9$!sO$4ei2u2U!wL%ui2v2U!#Jw$vi2w3_H!#KY$wf1f0O2n20010!s#$12!s/&!sF$Ai2x3_H!#L=$x!sS+1!sS;y3_H!#Ly$y!sSEz3_H!#M]$z!sSE{3_H!#NA${!sSE|3_H!s3%|!sSE}2_H!s2$}!sR=i2~1a!vi$~i302H!}8$30i312H!}J$31i322H4!s2$2i332H3!s2$3i342H!|O$34i352H1!s2$5i362H0!s2$6i371!{`$37o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+3kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001JS1!s-$fS11g002DS12Q!s%|g002iS13Q!s%Lg003NS14O1O1S15O1!s$/S16O1S17!s8/8!sI1!s$US19p,3uspO2g0043Q!v?$5MS1:!s>%Q11!uS73Q!tt';O1S1<O1S1=O1S1>!s~'?!sx$5jS1@!sj'!sX&A!s6$!uo/!sB,BO1S1CO1S1DO1S1EO1S1FO2S1GO2g01Tmg00:nS1HQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&IO1S1JO1S1K!s7%L!s,%M!s,%NO1S1OO2!tL$VGQ!tG$g0099S1Pp,4envcO2S1Q!tJ%env!tJ%MO1S1R!s^&Wa!s^%Q1Pp,1G!tw&1G!u7'!sM%09WQ1Hg007aS1Sg008;S1Tg00;IS1Ug00<cS1Vg00>9S1Wg00?TS1XO1!sb$@jS1Y!wx=N!uD%Z!wc'[O1S1\O2S1]O3S1^!tn$SQ1TQ1UQ1VQ!t-$AGS1_O1O2Q1Yg008YS1`!t1'!sb$a!t9$KO1S1bO2S1cO3S1d!sr8B]S1eO1O2!ws'3S1f!sP8D5S1g!sP&!v|$3S1h!sP8EM!sM%2L0O3S1i!sK8Fc!sK%1WO3S1j!sJ8H8!u\,IOS1kg00J9S1lQ1LO1S1mp,4brk0O2S1n!uj$ZO1S1oO2S1pO3S1q!sz5JWS1r!tI&GO3S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!ti$^Q1y!ss/g01e2O2Q1:!s%'!xT/!zv$zO2S1{!{k+!zS+!z%%S1|O3S1}f0!t''HQ1dQ1xQ!s:%!s1%HQ1fQ1w!s:&!s1%HQ1hQ1v!s:&!s1%HQ1iQ1u!s:&!s1%HQ1jQ1t!s:&!s1%HQ1qQ1s!s:&qQ1sg01fJ!uP2Pdg01R:S1~Q1oQ1WQ!{5%Q1~Q1A!s6$!z=$O!uw${O3g00MCS20g00MaS21Q1mO1S22g00NDS23g00NlS24g00OXS25!t4%MdS26Q!s<$Q3S27g00RLS28g00S8S29Q1oO1S2:!tO+3S2;Q27Q28Q29Q1AO1S2<!t]+3S2=O3S2>O2S2?Q!t4$Q!t/$!sI$eO1!s4-gO1!s-$r!s_%@O3S2AO2S2BO3Q22!v-'kQ1mf0O2S2CQ1|O3i201bpB0120Q20Q22Q23Q24!t;';O2S2D!s4'=O2S2EO3S2F!sy2!s\%f0Q2BO3O2!t%$!s|<!u3&O2S2G!t%'@O2S2H!ty4!s^'Ff0!s~I!~-$S2I!s9-!|&$S2JO3S2K!t-;!s/'G!t7$!t97g00TSS2L!s\$8!u-':O2S2M!t<-!yn$S2NO4S2O!t<:!vJ'!vi$P!tI+Q2KO3S2Q!u`:!tH2<O2S2R!tH-!{$$S2SO4S2T!tH>Q2Of0O3S2UQ!t::g00U=S2VQ1mQ1oO2S2W!sv@!th&f0Q2NO4Q2TO3S2X!t+;Q!t#&!z\$Y!t#GQ2W!t$$S2Z!t;0SO4O3S2[!t891TQ1`Q1:!t#1!sh,Q2Y!si$S2\O3S2]O2S2^!sS'QO2S2_O2Q1@Q!#?,%LO1S2`O2S2aO2!t+$SQ1Tf0!|V&11z!tJ$1S2b!tM7ZO2S2c!s4'\O2S2dO2Q2aO2S2e!sv+!s[%f0Q!tL$!t9%!uM'1!s~7GO2S2f!s4'KO2S2g!s`+!s{0Q2ef0!s{IIO2S2h!s4'JO2S2i!t{+j!s~5!s/'f!t/+!t6>g00UcS2k!t,'WO2S2l!s4'NO2S2mO2S2n!t>&o!t>3!vA+!v_,p!tP+Q2j!s<+q!ud?!tO,YO2S2r!s4'SO2S2sO2S2t!sm&u!tO8Q2o!ud+S2vQ!t<?!u99!tT%f0Q2m!sa'2u!sx+w!sx@A!sx>Q1o!sy$S2x!sr&y!t9,s!wg1S2z!t68g01gcS2{!}g$?!}\,2CQ1{!|u'f0Q2Fg01O>S2|Q1V!|p$;Q2=O4S2}O6!~81FO!#<K$Q!s|&D!~Z4P!sH&!t+,Og01L?S2~!t+$8Q!#<',4S30!t13!#56%Q2E!~o%!t<-E!t<4U!t<4TQ!t7,!#<v+4S31!t7<T!t74M!t74X!t74Wg01JZS32Q1V!#6a$33!t19Z!t17R!t14[!t14YQ!t+&AO2S34!t++2^!sq+!s4&!#4x,!sh'1S35f0Q2eg01I8S36!tW$\O2S37!sp,e!sp0c!zP,2p!sq-f0Q2og01GVS3!#7q&2S39!uf,!|\&!~-,!s~0d!s~-v!s~2uQ3!#7n&2S3:!sy6uO2S3;!{Q%3<!t#0l!t#-w!t#11og01F@S3=!s1$0V@S3>!sU$:Q!#Qf&p,5CHEAD!#Ij%2S3?O!w\&p,4STR0Q3?O3S3@eS3AQ3@Q!si$g00VZS3Bg00W:p,4rseqp,2spp,3top!#H+$v!#H&$pp,6execfnO6S3CO1S3D!t2,1WQ3DO3S3EeS3FQ3E!t/%Q!t&$X<!sp;3S3GO1S3H!t|-LSTRQ3HO3S3IeS3JQ3I!ss/YD!tw+!sz/O3S3KO1S3L!sq,!v2%Q3LO3S3MeS3NQ3M!sr/ZHS3Og00Zk!ss22S3Pg00[kS3QQ3Qg00\JS3RO1O1S3!xN$TO1S3U!uw-GQ3UO3S3VeS3WQ3V!t6/\iS3XQ21Q1lQ1J!sl%Yg00]IS3Zg00]eS3[Q3YO1S3\Q3QQ3R!#U7&vg00^ES3]!sE&^O4O2S3_O1S3`!tM,2L1Q3`O3S3aeS3bQ3a!tN+Q3XQ3YQ3ZQ3\Q3R!s}&Q!sp'cO1S3d!sp/0Q3dO3S3eeS3fQ3e!sp1\!vB-gO1S3h!x&-envcQ3hO3S3ieS3jQ3i!sd5argvO2S3kO1S3l!sd-argcQ3lO3S3meS3nQ3m!sd&1kQ1m!zS%O2S3o!s[-utopQ3oO3S3peS3qQ3p!s[12s!sZ$r!sZ,3uspQ3rO3S3seS3tQ3s!{v+^eS3u!yx&!#NU$!v5&RZQ!s?/3S3veS3wQ3vg00`=Q3V!xy-1`!ug$PO1S3x!#5M%yO3S3zg00`!#3L$!~N&O1Q1Tf0i221x!~R$2!s>-!tb%aI!s9%f1f0O3O1i231y!sR$!#3+$2p,1G!zA%>!tP&O2Q3U!t#$!sz&3yO1g00agg00bLS3{!tR'!wa%B!sR/!s]/{!x-+f0O1O2!s>'TQ3yg00bk!sI$!s%$!sw,O!sz&3B!#BA$cQQ3PQ3x!sr'xO2Q3SQ1A!wp'AO2OBO<O<f7O4S3|Q!vG$d4S3}Q!{R%~!#\8$Q3`O2S40g00dYS41p,3apcO1!sD%g00e<!s9'O2S42Q3}Q3CO1S43!sg'DO2S44!s?$cO1S45!s?'dO2S46!s?$kO1S47!s?'lO2S48!s?$GO1S49!s?'HO2S4:!s?$gO1S4;!s?'hO2S4<!s?$KO1S4=!s?'LO2S4>!s?$PO1S4?!s?'xO2S4@g00eZS4AQ!#Cv&4B!sG&2tO2!s1'!s?$C!s4'uO2S4DpB1000!s+%S4EQ4A!#]K-4F!#_o&!#c|$S4G!se&!sE%!#`6%Q1!t%$I!ss1Jg00fKS4KQ1n!#>_$4L!sV'n!td+!s?%M!s4'pO2!sl1NQ4AQ!#;D%!uk';O2Q!u?+3<O2S4O!s\/Q4K!u<'zO2S4PQ!u-,z!tH,{!t:3Q!s_-!uV$RQ4GQ!u\,]!sW3Sg00g<S4!#FK$FO2S4Ug00gdS4V!sX$AO2S4W!sf'FO2Q!s?&G!sq3X!sK'!sY$Yg00h@S4Zg00h\S4[!t/%f1O3pB0000i242Ha!|d$4S4\Q4YQ4Z!si'!t'/!sF$]!vc$xQ1Af8O3S4^Q4Y!v]'yO2S4_!tU'`Q!uC%2!|>$aQ!u3+2`!u3+!y_%b!u61c!tQ&!ty%2`!ty,!ts'd!sH'C!tk1eQ4KQ1aQ1bO2S4fQ4I!u>'!s7$g!s4'c!vQ3hQ4AQ!#My%!tt'n!y1/2!yr$i!s\/g00i@S4j!t?,kg00iaS4l!#6'$Q1bQ1PO3S4mO1!s9'aQ1:Q2k!sB$cO2Q1`!sf,nO2O3!ta'og00j:S4p!sF%Q3>g00jag00kGO2S4q!xn'bO2eO3S4r!#ic'Q4!u2$VQ4n!t$&sO2S4tg00kmS4ug00lIS4v!tH,weS4xQ4wQ4j!zt0yQ!uC,\!uC&z!uC'!sP'!uF%\!{;$!}v$!u;,{Q4p!sw+Q!u&,\!u&&|Q1HQ4I!s=$a!s=$O2S4}Q4uQ4v!tX0~eS50Q4~!tp-zO2S51!tp-z!tp%52!tp9z!}^$Q!#jk+!sg$3!t~-54!t~-z!t~-z!t~%55!w&,53!w&%53!sE$O2S56!u-1!t,$7eS58Q57Q4j!#4k'59!u'-o!u'$!y7,n!t}'oQ1p!y7&!s^':!tz/;Q4p!sA%!tw-o!tw&<!tw-:!tw&:!sE$O2S5=!tw%!t#,>eS5?Q5>Q4j!{m+!tq+2a!vv&@O1S5A!s<'!tw'2aQ1Y!s\'O2!|9$!tt'Q4p!s@%!tq$beS5BO3!xb$iQ4VQ2o!s['!t^%!#X3&5CeQ5CQ4jQ!#@J&5D!vQ-A!vQ13x!vQ'AQ1Y!sY'O2Q3y!vN/EQ4p!sC%!t[$W!vF$F!t[$_Q4VQ3y!s^&S5G!t^&!tL+HeS5IQ5H!v>$!#;_%5JQ!v',t!v'1t!v'+u!tQ/K!v-$tQ2aQ5BO3S5L!tM$D!v&$u!sZ&S5M!v,'!t8'NeS5OQ5N!v0$!#:_%!tJ+3;!tJ0!sF&O2Q3<!wO1!s@$Q!wH+O!uk$<!wH1!#P'&5PeQ5PQ3]g00nBS5QO1Q3[Q5QO1g016:S5RQ1T!s3%XS5S!s3'?LS5Tg017ZS5U!s;'8ES5Vg018dS5WQ5Wg019DS5Xg01:HS5YQ!sQ&Q5VQ!sG$Q!sB%lS5ZQ1Tg01;WS5[!xj$PO2S5\g01@0S5]Q!s<&!{'$^O4g01<aS5_O7Q!s}9Q!sx$Q5^g01@WS5`g01E]S5a!s<$!ss%!x`$bQ1mO3S5cO4Q5_O7O7g01A>!sz,XO2S5dg01A`f0f2Q3>g01BRS5eg01C2S5f!#I1$!s6%Rf0f2O2Q5fO3dg01D!#EL$Pf1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!x0$M!~T$!|R'S5hf0i287__arith!sO$8Q5heS5ii293H27!s:$9i2:3H26!s3$:i2;3H25!s3$;i2<3H24!s3$<i2=3H23!s3$=i2>3H22!s3$>i2?3H21!s3$?i2@3H20!s3$@i2A3H19!s3$Ai2B3H18!s3$Bi2C3H1!tP%Ci2D3H1!tP%Di2E3H1!tP%Ei2F3H1!tP%Fi2G3H1!tP%Gi2H3H1!tP%Hi2I3H1!tP%Ii2J3H1!tP%Ji2K2H!tO%Ki2L2H!tN%Li2M2H!tM%Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q7__sat!t#&Qi2R!s7&!tE%Ri2S!s7&!tc%Si2T!s7&!u%%Ti2U!s7&!s{%Ui2V!s7&!t@%Vi2W!s7&!t]%Wi2X!s7&!tz%Xi2Y!s7&!u?%Yi2Z!s7&!u\%Zi2[!s7%!wK&[i2\!s7&!tx%\i2]!s7&!tx%]i2^5cstr!t2%^i2_!s5$!tR%_i2`!s5$!tr%`i2a!s5$!u:%ai2b!s5$!uZ%bi2c!s5$!t$%ci2d!s5$!tH%di2e!s5$!th%ei2f4cstr!s4$fi2g6heq_G!sD%gi2h!s6$RZ!s6$hi2i7heq_us!{k%ii2j8!s7$to!s8%ji2k!s8$argc!s8$ki2l!s8$env!s8%li2m!s}$L!t5%mi2n!s6%!tr%ni2o5!tU$!s5$oi2p9heq_CHEAD!s9$pi2q!sz$LSTR!s8$qi2r!sZ$W!s5$ri2s!sG$STR!t3%sO2!#_e2y!#M?$5j!#6`%k!#_e/r!sP$!#9C$z!#_e1AQ3=!s+$!#^v$!#]s$!#]+$!#\>$!#[4$!#Yj$!#X~$!#XF$!#Wf$!#W7$!#Vb$wQ3vQ3|Q3zQ3~Q40Q!#Qw,42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ!#jn%!#GH&x!#GV/yO2S5l!#GV-Q4BQ4EQ4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4AQ!vK&!#@X&j!t1/5kO2S5m!t11aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ!#Fa%yQ4{Q4|Q4}Q!#E%$51Q54Q55Q56Q!#C3$59Q5;Q5<Q5=Q!#AO+x!#<h12x!#>40x!#>4'y!#A91x!#<h-5lQ4V!x~$!#A2/!#n\%5neQ5nQ5JQ5KQ5LQ5MQ!#>:'!v,'!tP+5j!tP0!sF&O2!v;$!tP/!s@$!tP,mQ4VQ5k!tP1!zX+oeQ5oQ5DQ5EQ5FQ5GQ!#A3$3]Q!#>G-Q!#>B%Q!#>=%Q5T!#<a8!#<x?\Q5]Q5b!#<U%!sSBbQ5`Q!#=&,Q5dQ5g!}$$!#4[$!#4p$!#;e$YQ4VQ1A!#;e'pf!}R%8Q5peS5q!s3$!#6B$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#3&$E!s+$F!s+$!#3O$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#3l$S!s+$T!s+$U!s+$V!s+$!#3{$X!s+$Y!s+$!#6/$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#5v$d!s+$e!s+$!#?e$!vo%!#?#$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#78$!vt%!#8/$!#5[7!#w:%A!#vz+S5r!#oP0!#wz$]!#5h+!#wz6!#}S+!se+S5s!#xt9!#6b$m!sx,5s!#6b1]fT!tz2!#y3'1]O2S5!#HZ&uQ!t}9c!t}95u!uh+!#~L2S5v!t}@s!t}-!#rI11cfQ!t}2!t7-Q1cO2S5w!t4&xO2S5!#3t$S5z!u'-!$BS'!u/15z!s/%f0!#~|+O!#|i9!$Ar'!si9!t0+!sv'i!sv1!s}=1G!szH!tN&!vy3!s~;!snC!$<j%5{!vL&|O2S5}!s3&~O2S60Q!$-O'5y!tq-:f0Q5~!tA75t!sM/!sP&xO2S61!sX;w!sX2Q5tf0O2S62!sX5!yB$5zQ35f0Q5yg01E:S63Q!x`$!#>q~!#>qT!#>8-!#>2$!#>>$!#>8-!#b;&6O3S64Q4`!#=j6AQ!{6'6!#jZ&5yO2S66!#>],zO2S67!#>]-S68!sb$!|#&6!#jd&5wO2S6:!sb-!we$;!sb1<!sb$!~e&6!#jn&5tO2S6>!sb-uO2S6?!sb1@!#?\5!#@$5j!t-,A!#={,!#V[0!sI+BO2!t<$!#V^'6CQ4p!sF%!#V^$6DQ1HQ6?Q4VQ5!#V^$S6EO2S6F!#>2&!ss'GeS6HQ6G!tS$!v?'I!tS-w!tS1!sI'JO2!vM$!tS,K!tS$w!tS,L!tS$;!tS$!#@s%6MO2S6N!tS'!ss'OeS6PQ6O!#BpJ!xt+Q!tw-y!tw1!sI'RO2!y&$!tw,S!tw$y!tw,T!tw$7!tw$z!s]$O2S6U!tt'!sp'VeS6WQ6V!#AX4p-0p-!#3n$!s%9g00mbS6XQ5Qg00nnS6Yg00oZS6!#X7%1kS6[Q1TQ3Q!s%CSO1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO2S6gQ!t?$Q!t:%6cO2S6h!s4&3RO2S6iO3O3g013fS6jQ!tm'2TS6k!s1%3=S6!$+b$AO2S6mQ6iO3!s}0!ty+6fO1S6nO1O1S6oO2!su+0CS6p!s1&lS6q!uz&MS6r!$Sg%S6s!ts'nO2S6tO3S6u!t5'gQ!se$Q!sK,dO2S6vO3S6wO3!s$%g014RS6xO2O2Q!wA$Q6Y!sh'tQ6gO3!s7-i!sp'_O2S6y!sB0g!sB'eO2S6z!s^9`O2S6{O3Q!vU'Q!vP$Q!vK&!$X-C!s%~!s%F[O1!s$~!xo$|O1S6}O1S6~!s;&2S70!yJ'SO2S71!y`,!vZ$70!yt0!xb%q!s+$r!$-M$2S72!z5,6oO1S73O2S74!s]272Q6t!s:,g!sz1sQ!xE%!s:2hO3S75!s='y!x@1zO2S76!xm']O2S77!z:'!s$,Q!z?%!s$%!#M`&!s?$!#e,+5>S78!ts$!s+:!#N/%f9g015\S79Q1Tf9O2S7:O4f9!sF'!s2$!sX14!sn'!sY$6O2S7;!sW/O4O4f2!t53!s625!sk07O2S7<!sk3O4f1!smB3!sF:!s}%8O2S7=!s}5O4Q!#h5+76S7>!#P78!#Q:Zg01=cS7?Q1T!{p$!#4,$7@!#QOG7@!#QO1S7Ag01=AS7BQ5WO1Q!t}:!s=9g019dS7C!uAVcg01<:S7DQ5\!t\'6S7EQ!tW'!se?g01>iS7F!sp$bQ!v',5!v'%GO3S7HQ7Dg01>FS7I!ur$!sU%c!sU'>O2S7JO3S7KQ7@O3!tT'8Q!v&B!#V=\!tH&4O2S7L!wwIL!#VH2!woXQ!vwJ!vC'^!ty'<O2S7MO3S7NQ7DQ!vh9EO2S7OO3S7PQ7L!vh~!vh42Q1D!xa%Q!tC&S7Rg01b`S7S!sk7f;O6!vc]!{OW!#qb$bO2S7TQ!{U3U!w\J!ud+2Q1CO1S7V!ul%W!w[37TQ!{d%XQ7Q!wPe!vc:<O6S7Y!u&BW!zx$!uu%\O2S7Z!{'d!wFV7Z!w;4[!w;P5O2S7\!w-4ZQ!{}%]Q7W!w-N!wE;!{XFW!{H+^!x<D!suFT!#4-&!v'H!s[&G!u_+!ua~Q7!wt'S7_!uag!z7'S7`!udPM!s^+a!ug^!u:E!te-7^!t8G!zvA!ze%\!}2'?O2S7bO3Q5]Q!#~~%bQ1lQ1EO1O3S7c!xw3!w0X!t:%9O2S7d!x20!w8,!#8;\!uH%LQ7@O3S7e!t$'!u}Ae!#<$1O8O8S7fO8!s$7!#kg:i2t4__x1pB012ti2u4__x!$Hi$ui2v4__x!#]x$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$yi2z4__x7!s4$zi2{4__x8!s4${i2|4__x9!s4$|i2}4__p!tL%}i2~4__p!tL%~!#TrC!$5p'f1O2Q4Vf1!#V%%Q5@g01D]S7g!#Va%7h!#W;%!#f~$6O2!#WB'f:O2f!$92,!s|,2O2S7iQ4Vf!#cR'!sn0of7!sn/;O2S7jf4!sq7:O2f=O2Q4mQ!tb,k!sr%f!$2U&1b!sN$!$2K-1Hf@Q4Vf;!$<A%Q4z!sg-!$6F%f:!sg'\f;!t7%!sg,!tM$=O2S7mQ!$An&f>O2S7n!#^X-!s?&!u:$oQ4HQ!sE'S7p!sH0<O2S7q!$G#'fA!$B`17r!s?$:f=!}O$Q!%'4%Q19f>O2!$:k+1:f=!tV%s!$:t$7s!w'&!su/!s+h12t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~f0Q4IQ4sQ6JQ6BQ4nQ1aQ1cQ1]!$>^%5xQ5uf>f?fAfBfDfEfGfHfLfSfUp+01Zp+01[O!#t4$8Q1HQ66Q4V!#]]&O!#rP%!#uV~!#uV~!#uV~!#uVl3S7t!#q^'5y!$'x-5!$on,61!#r=05tQ63!#fG%!#l0~!#l0v!#k{:69Q6<Q6=Q!#j'I!#g%F6AQ6CQ6DQ6FQ!#i4$6IQ6KQ6LQ6NQ!#gq%!$$U3!#7o'!#aC+i!#`<9\O2!#\h/y!s/'!#[3$^O2S7uQ71!#[&/!s~'j!sS1\O2S7v!#\J277O3S7w!s=&71!#^0&6!tF$S7x!t%-!#[}-S7y!$&f'!#[i63!#YE%2O2!#Z153!sZ;!#Z#,3O2S7zf3!#Z#-S7{!s71O!#Z4'!#LpQ!#QBL!%>i'BO1S7|O1S7}!#Nd$~!#Dv&80!#@BA~Q5`!#F-+O7S81!#ELZ!#LTP;O2S82!#LT6LO3S83Q7~!#LT~!#LT'82!vJ+4!#G]M80O8S85!#G`g82Q!#GU&!#GBh!#G7$!uP-6!#G:f!#ZG'!wg$7!#G:G87!#G:68!#G&A!#Fz$!#Fr$!#Fj$Q!#E:-!#D2&!$W|%89Q!#BX'3!#BX+2O2!#D&00Q1Pf3O2!#Ab+6O2S8:!#@+-!#Ab%4!#Ab35O2S8;!#Ae+!#EF$!s<$<!#Af$8<!#AfJ!#A61S8=f0Q1a!$X+&]fDfEfQp+01Wp+01XO!$Ev$!#@9$>Q4V!#z;&O2S8>!#=6$!#@&~!#@&~!#@&0!#?|~!#?|G!$2Y+:Q5tQ5xO!$~c/5xQ!#@%+2!#@%1wQ63!#}u%!#@%~!#@%}!$+r$!#@/,!#@%$!$Cpj!#?iO!#?lGb!#?l%S8?!#>f&!#?-&7uQ!#st&!#?d:y!sQ,!#?b2vO3Q!#?H;!#?E7!#>o04!s6:!#?#$4O2f4!#si14!sn@7z!sW1f2!s40!$D`'!#?\~!#?\%2Q!#?L%8!#r`&S8A!#8TA@!#?L3B!#;#C!#gF9^!#;AAW!t9$!#bJ&!#fx\!#jGI8@!#j/6LO3S8C!#f#g!#?|PAO8S8DO8S8E!s]C!#>Snb!ui&F!#>SHF!#>S3S8GO!#>SS!#^7$Q!#39-89!#[&+4O2S8HQ4Vf4Q1b!#[u$!#[%&5!#[%+3O2f6!#>f,8H!#>_+7O2S8!${y/Q!#>C2A!#>C$J!#>C%J!#>CY!#XS$f0!#Wu$!#>I&cf>fAfBfMp+01UO!#W9$!#>F$:Q4V!$8-&O2S8K!#;X$!#>4~!#>4t!#>-~!#>-WwO2S8L!#>1$!#=[~!#=[~!#=[24AQ!$H8&8!%'J&5}!$[7/~O2S8N!z`/S8O!s_$!$H~%8P!sQ'{!s_0|O2S8Q!s_1R!#WlY4j!tv,S!$?],}!$?]0!sI'TO!$I&$!$?]'8UQ4p!sF%!$?]$8VQ1HQ8N!|8$~!|8+W!$?]&!sp'XeS8YQ8X!tP$!ug'Z!tP-{!tP1!sI'[O2!ux$!tP,\!tP${!tP,]!tP$Q!tP$|!tP+^!tP'!sp'_eS8`Q8_!#Ak5!$AA6!#5I/!s%A!$=,2!$7='h!#A&3uO3Q!$@+$!$<R=6!#>:%a!#BV%b!#Az&4!sV'u!t94!#Zb&!#[5%!uh$c!#C,,vO!$7w6!u14!$9''g!#\e'!$91'7u!u16!tk+!$:]'73O1S8dO2S8e!sB't!s/'z!s/'v!t~1bO2S8f!tT38c!$:m5{O3S8gQ!$:E4!uJ'!#DtH!#D86>!#Dj%>O2S8hO4f>!#E%/:O2S8if>!#DE/!#E\28!sY0<O2S8j!sY1!$:J,!tM4!sa-;O2S8k!t<26!#Ei1!uN<:!s_/!s205!s2-!$:k27!t`@=O2S8l!uC3!#_m~!#_m'2Q12Q7|O1S8m!|'%n!#A=HnQ5`!$ew+!#[:E!#G9^!$78~!$781!#]k'\O3!#GD,K!#G6P!#dMf!$?Q$8o!wVIo!vF~!vF<!t{&BO2S8p!v@$!vQ-PQ8o!#Jad7a!#J?+D!#c8a!w$3K!w$%q!w$'!t&_!$4c$!|L,!sr_!#h%$!tfj!{7%7!#L\,@O3O3S8r!wr$!v'%IO2S8s!t>K!$:\O@O6!udD!%1%+RO2S8t!#3\b!xtA!t8%!&'3&S8uQ5]Q8p!|vIp!t{-OO2S8v!t{M!wn@!$1~$M!wJ3!xKGr!|x$!}1-!s+-8sQ8pO3Q82O3Q7\!}G-!s$;!#QzR!s+$!%U9$!%Tk$!%qZ${!s+$|i305__x10pB0130i31!s5$1!s5$1i32!s5$2!s5$2i33!s5$3!s5$3i34!s5$4!s5$!$2J$}!#DqP!#SW'9O2S8wQ4Vf9!%=_&1HQ7qQ4Vf!%:L'!$0`'1:f8f9!$0_-@O2f>!$0\65!$2M$5!sj79f@!sj/AO2f7!sj-7rQ7n!#U'%=f@O3S8xQ8x!#O<+!#ko$9O2!#T\%:O2O2f<O3Q1HfHQ10f?!|A$!$/2+!{<%f?O2!sD&O!sD%0Q19fCO!%iH'!$1\'of=!t,+>!t,$!sb$!&,w%f@!u'$BO2fC!u/,!s+n!$/uY3!sb$31!s+$2!s+$3!s+$4!sJ$}f0Q1QQ8[Q8TQ5|Q1aQ3yQ3h!#WA$!%\D$!$r8%!$rL%{Q5~!$0V$f2f8f9f;f<fQfTf[f`fh!#o5+p+01ZO!#VY$8!vk,8L!$q9+!#o:~!#o:~!#o:~!#o:Yi352U9pB2135!s+/Q5x!#nn~!#nn~!#nn=5Q68!$/w0!#nzj!$/wE6QQ6SQ6TQ6UQ!$o-ZQ1!#o^9!#oH+7!#Q,&yQ7uO!#oH>!#Sl'!#oQ+w!#o=_:!s62!#n]';f:!#PU1:!sm@8i!sI/9Q1Tf5O2!sk1!$dd3!sV+=!t<3!#P~?!se-:!tD$!#Pr+:!t0;<!uF=z!sA3!$1^~!$1^%!$Y4%8y!#?`%S8zQ7Y!#Kh~!yV%F!$_%<!&Ky$<O1S8{O1O2O3Q8yO3S8|!#OHb7^!#G-:=!$^I^!$b-YCO2S8}!#DI/!v$23Q1=!ux%S8~!#RBP!#u]D!s=;!$6'I!$5x7!uE$8!$gge7R!vjBQ!#w3~!#w3@8C!$b-P!#v/D!uaAM!tI$L!#KB2!#u-+!#J>|!#J5$!#IQ%B!$SqITQ1HQ8:f:!$Rd2Af2!#F<$7jf8!#H|08If=!$S;4!$T'/<O2f9!#IZ68!#IZ$8!$RW&!$6q'7!$6q+8O2f:!sc17mQ4Vf=!#wg3<!#wg+8!#H?$!#wg+wQ!$RB+!sS%f9O!%x2$9f;!$Qk-!uf%;O2S90!#wg$90!#wgJ!#Hi~!sb%!$Qf+6EQ6M!$Qf+5xQ5uQ1aQ2s!$Ql+1c!#HC'!$Qi&Up+01O!$Qe$!#G1$8Q!#xw&!$QU~!$QU~!$QU~!$QUmO6Q5u!$Pz~!$Pz~!$Pz=!#H/4!$Q$~!$Q$1!#H/E!#55+!$O,D!s<%{!$5b\!#=U~!#=U38!#=JQ!#:o,!$GVU!$E&3!#3V'!$^=%!$E&&!$Do&!#3V~!#3V~!#3V~!#3VqzQ!$^2$`Q6!#:D$Q63!s1%!#3f~!#3f~!#3f98MQ8O!#3l/8PQ!$,-I!#3&4!#3`F8SQ8UQ8VQ8WQ!$+:$8ZQ8\Q8]Q8^Q!$&z%!#4tE!#UG9!#eGQ!s%=!$%J2!$$g&!s%M8dO1S9!%>0$92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<!s_%=!%DZ&!tQ&98O2S9>!s:17O2S9!#W]&!$,G48fO3Q8g!$%[-!#XA$!uT+!%B}1!&u4-!s%>!&xa@!sb}7O1!s$~!s$32S9@!w/';O2S9AO!%By09@Q9?!s:5!sY&6O2S9BO!%C@9!$1\$Q6hO3!wL7!vJe!sb_6!v<F!s$Y2!#_7'!zM,g01cDg01d!}x%3Q8{O1S9Cg01dQ!vS,11Q6|!si$14!s9,!uF,3!usL!s%q!t=/!'$jc!s$D2O4O3!#4M89=O1S9DO1S9EO2S9F!~m3!zW&DO2O3S9G!zv076!{2$S9H!s=3!s\&5O2S9I!{T2!sE,4O2S9J!sE6vO3Q6{O3!xd2!sL%i!s/&!tz272Q9>O!%L'3!|\472Q!ta-9J!ug:2O2!}=3sQ8eO3!sm,6z!tp/!tv4!#8S09EO1S9!'&Z$9L!#7N+!tE2K!tE/!vM29!sB-!w959BO3S9M!uN4!sb%3!#8h21O2!t/-g!u@7!$>j1m!uI-R!#5A$N!tz2!$?6+~!#4X$i!sG28a!$Y{$!s:2!%V6$!vU49L!z}%!uJ'G!vS:<!wr7!sB&:O2S9O!sE5!yB46s!#7?-!$A/+!$@~'vQ8c!vE5!vM,!%Qf'!vX39@!v#/9N!t$,8f!sc/3!sg,!#mG09A!s/'O!s/'M!u2072!va/9N!#md'O!#mhQ!#NQ6G!#lx%AO2!$?c$:O4fG!sQ@E!sQ$7!#mM7!s+/8i!sY+C!sY$!$?S,!t1BG!sV$!$A10?O2fG!#nAU!sz'B!sz$!%Td&8j!ss1!t_BF!sc$!sJ'8h!tX3!se2!sM&k!sf+D!sf1l!tK23!tE5!up-@!up7!#oj~!#oj'!$AS%9P!$3'G9P!$ASh!tpM!#<X';O1S9Q!#3W$S9R!t}IR!%JZ,zO2S9S!#jSc!%JZU9S!%JZ1!#pBI!%JL39S!v5'=O2S9TO3Q9R!$CC~!$CC+O!w7H7O!$C3~!$C3A3Q1I!y4%U!s9&7|O2S9V!#smA2Q9QO1S9W!#vo%7O!$CcNA!uY~!uY4JO2S9X!tp$!#y:>!uA,!#t=h!#y/9I!#y/~!#y/&H!u_<9C!uZ%!%WFe8z!uZ;J!uZ~!uZ+NQ7DQ!#}yM!yih8y!vY$!#d9,~!%_\~!%_\/J!#3THJ!#{/~!#{/47~!z&-XQ7J!#g>N!%6_~!t_$!#8\-]!%6Fg!%VP,!%5Jc!#=K5JO1S9Y!#78$!$y[&!t2`9VQ7DQ!#@9+!sr`XQ!$P3+3Q!tv%!t#hU!ts$!ugh7L!sr$T!srK!$QuOK!$QuB9UQ5]Q!$Qj~1TQ!$QZ$9X!~oH9X!t`$!$QO6!%Z-9!s$=!$+[z3!$Og$!$O^$!$OU$4i365__x15!s5$6i37!s5$6!s5$7i38!s5$!tI$38i39!s5$8!s5$9i3:!s5$9!s5$:i3;5__x2!t:%;i3<!s5$!tC%<i3=!s5$!tL%=i3>!s5$!tU%>p!$-J,i3?4__p!s@%?!#jnq1HQ7o!%YG%A!$O'-PfG!$-/$G!&ls%Q52!%Y`'!$~C2zf;O2fI!$-u6BO2S9[Q4VfB!$QT8:!$/d-JO2fD!$0B1:Q4Vf6!sc7:fF!sc/KO2!$1#2!tR%EO2fN!$1]4!$Rv/LO2fG!sc7FO2fQ!$1k4A!sc/MO2S9\fH!sf-!tv/IfJ!sT%9\!%]c1!t2&L!w1%L!$1\3J!$1\+!u;&!sc5JO2S9]Q4VfJ!$2z3B!$2z+FO2fL!sf-9[!%',+N!$1e0Q9]!sf&GfMO3!s2&F!s2-H!s2-E!s2%Hf_Q10fJ!$Uc8!uw$!sD$!$Uc+:fJ!%Cm3KO!%^Q0JfKO2S9^!$3c%^!$3cn!s+}!$VPw36!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>p!$5[,!s8$?!$W:$!$5d$53!$WC%!$5m$6RQ4nQ5|!$5s+3yQ3lQ3hQ1{!%`m&!$W[2!%a#&~Q5z!$W[,!%a1-HfJfKfMfNf]f`fgfkflftp+01`p+01ap+01bp+01cO!#~~$8!xn,6!$9J%!#~+%O2ei3@3H33pB213@i3A3H32!s3$Ai3B3H31!s3$Bi3C3H30!s3$Ci3D3H!$&}$3Di3E3H28!s3$!$&H$!$'>~!$'>~!$'>Ci3F!&j9%!vN%Fi3G!s7&4!s7$!tt%!$'`~!$'`J2if=O6Q2hfJO6Q2ffNO6p!$Y\$2sfQ!s3,mfT!s3'!s+YQ2r!&hA~!&hAZ!&g`E!&PA;!$Z?i!$8X4!&a~%!{Q~!{Q^!&a6~!&a6J2l!yb$o!yb~!yb~!yb~!yb6!w4%!yb~!yb~!yb~!yb,dQ3:O6Q2cQ39O6Q2gQ36Q2IQ2J!sF%_!s6$GQ2K!s6%^Q!'YY$!'[K-]!'iX&36!s3&!sQ$RQ34O6Q2MQ33O6Q2EQ31O6Q2DQ30O6Q2HQ!'_|'!'s%2!s^$B!sF1eO1Q2@!sA%?Q2}O6!'sz/2>Q2A!tT$!'`z+!s9$4O6Q1}!va$35i3H2U!#MO$Hi3I2U!#Mj$If1f0O2n20010!s#$12!s/&pB012Pi3J2U!#NM$J!sR+1!sR;K2U!#O0$K!sREL2U!$x3$L!sREM2U!#NN$M!sREN2U!#OK$N!sREO2U!#P-$O!sR=i3P1!z^$3Pi3Q2H!#=t$Qi3R2H!#AC$Ri3S2H!#AB$Si3T2H!#AA$Ti3U1!|m$3Uo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$Fgp%1p%2p%3p%4p'2g01h?g01iYS10Q10g008;S11g007aS12g01k4Q10Q11O!s3$Tf2O1g01m2!s<%f1f0O4O3g001JS13g0099S14f1O2Q13f2g00;IS15f5f4O2O2g00MCS16g00MaS17g00J9S18g002DS19Q!s%1g003NS1:O1O1S1;O1S1<O1!s4%=O1S1>O1S1?g00U=S1@Q1>g005MS1Ag00IOS1B!s9%OXS1Cf6!tR%f3O2S1DO2S1EQ1?Q12Q11Q1AQ!sT$Q1Cf7f5O2S1FO2S1Gf4O2!sA%f0O2S1HO3i201bpB0120g01gcS1I!so$Cf6!s`%J!s5$3f4Q1HO2!sP%f0Q1Eg01mRf6f5f4f3f2O5S1KO6Q13f3!tM'E!vF%1o9Q1FO1g00:nS1LQ13Q14Q1G!vc$gdS1MQ1Gg005jg001fS1N!vR$!vJ&OQ1NQ!vB%PO2S1QO2O2Q16Q11g020QS1R!t<$!ul-8f6!v=$!u8$SO2S1T!v7$!v=49f7!sO$6O2S1Uf0O3i211z!u]$1Q1I!sV$!sS%@!s+$SO2O2S1V!s?$3f6f0!v3&1f1Q1Tg0217!sO'S1W!v/%5Q1TO2g021fQ1UQ1Q!s3$2MS1XQ1M!s9'!v5$QQ1U!uV%!sA%!tz-:f8!tz$7O2S1Y!sY0YO2!uS6;f9!sW$8O2S1Zg008YS1[Q1Z!sb$O3f0!t1$!s5%!vo%!sf0<f:!sf$9O2S1\!v_9=f;!sJ$:O2S1]f0O3!v+%g00V@S1^!sV$\O2Q1[Q1\!t8$S1_g01E:S1`!s9%Q!sM$g022mg023m!t+%p,5mbaseO2S1ag01^lS1b!sA'2spO2S1cg024JO2S1dO2S1eO1S1f!v&'p,4VTOPQ1fO3S1geS1hQ1g!t;%!u:$Ap,3uspp,5CHEADO2p,1WO2S1i!si-STR0Q1iO3S1jeS1kQ1j!t~'0VZS1lg00W:p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S1mO1S1n!t2,1WQ1nO3S1oeS1pQ1o!tr'lg00X<!sp;3S1qO1S1r!t|-LSTRQ1rO3S1seS1tQ1s!ss/YD!tw+!sz/O3S1uO1S1v!sq,!v2%Q1vO3S1weS1xQ1w!sr/ZHS1yg00Zk!ss22S1zg00[kS1{Q1{g00\JS1|!~'%}O2S1~O1S20!uw-GQ20O3S21eS22Q21!t6/\iS23Q17Q18Q!#61$S24g00]IS25g00]eS26Q24O1S27Q1{Q1|O1!ta&g00^ES28!sE&9O4O2S2:O1S2;!tM,2L1Q2;O3S2<eS2=Q2<!tN+Q23Q24Q25Q27Q1|!s}&Q!sp'>O1S2?!sp/0Q2?O3S2@eS2AQ2@!sp17!vB,2BO1S2C!x&-envcQ2CO3S2DeS2EQ2D!sd5argvO2S2FO1S2G!sd-argcQ2GO3S2HeS2IQ2H!sd'!|A%3to!tF$J!s[-utopQ2JO3S2KeS2LQ2K!s['c!sM,3uspQ1cO3S2MeS2NQ2M!{i+^eS2O!yk&O1!v$-RZQ!s?/3S2PeS2QQ2Pg00`=!xS$!xl+1[Q1lQ1zO1S2RQ1OO2S2SO3S2Tg00`d!t_$!sV&O1Q11f0i221xpB0122!s>-!tb%aI!s9%f1f0O3O1i231y!sR$!#4K$2p,1G!tF%^!tP&O2Q20!t#$!sz&2SO!sq$gg00bLS2U!tR'!wT$1l!sR/!s]/U!wy+f0O1!#8j%2Q1~Q2Sg00bkQ2U!s%&!sw,y!sz'lQ1[g00cQQ1zQ2R!sr&2RO2Q1}Q1O!t''OO2OBO<O<f7O4S2VQ!vG$d4S2WQ!{E%X!#<S%2;O2S2Yg00dYS2Zp,3apcO1!sD%g00e<!s9'O2S2[Q2WQ1mO1S2\!#=<&nO2S2]Q2WQ!{U%^!t$'?O2S2_!s?$!zL$`!s?'GO2S2a!sq$qO1S2b!sq'rO2S2c!sX$!{d$d!sX'CO2S2e!sX$uO1S2f!sX'!{R$g!s?$!y3$h!sX'RO2S2ig025GQ1aQ1dO2S2jg025iQ1LQ1M!s<'!xy%Q1eQ1aO3O2Q!#?f%dQ1a!sD0dO3O2O2S2k!s5$1g00eZS2l!wN$Of2O3S2m!tf'!z`$n!t['SO2S2opB1000S2pQ2l!#;j/VfTO2O2f!sM$q!#;J$2r!sc'qO2!s|'!s?$s!s4'[!sk0XfV!sk$UO2!#=U$2!t>%!tD'tg00g<!y:$PO2S2u!uz$!ty'v!s{'PO2!s?'!t<$w!sl1xQ2ng00h@S2yg00h\!sw%f1O3pB0000i242Ha!{<$4S2zQ2nQ2yQ2s!sm+!s>${g00i@S2|!u90YfW!u9$VO2S2}!tO&~g00iaS30!wQ'QQ14O3S31O1S3!wg+!sm-ZfX!sm$WO2S33Q1Ag00UcS34Q1Qg00@jS35Q33!vD&Q1[!s3'S36O2O3!ub&37g00j:S38!sF%Q1^g00jag00kGO2S39Q2weS3:O3S3;!yM'4Q36!va%36!t0&S3<g00kmS3=g00lIS3!#Ec0[fY!t~$XO2S3?!tX&@eS3AQ3@Q2|Q!#5I&3BQ!u},O!u}$O!#BR&2RQ1AQ34Q1OQ35!sY'O2!z;$!uJ,CQ38!sC%Q39Q2veO3S3DQ1LQ2oQ1MQ2S!s^&S3EQ3=Q3>!tL,FeS3GQ3Fp-0!#4J,1g00mbS3Hg00nBS3Ig013fS3Jg00oZS3K!sI$11kS3L!sW$}O2Q!s<$Q!s7&!#=$$O2!s6'|O2O3S3MO3S3Ng014RS3OO2Q28Q3IO1O3Q26!s0$g015>S3P!t0%5\S3QQ11f!u4$Rf1Q!s@$Q!sF'6:S3SQ11O1f4!sA/Q!s\%4O2f4Q!sH&O4!s2/!s4%!sL$3O2S3TO4O4g016XS3U!sJ$g0176S3Vg017ZS3W!s;'8ES3Xg018dS3YQ3Yg019DS3Zg01?LS3[Q!sQ&Q3XQ!sG$Q!sB$:HS3\!sB;lS3]!uH%;WS3!#8>$4O2S3_g01@0S3`g01=cS3a!wc%2iS3bQ3b!#MF%O2S3c!u5$<aS3dO7Q!t99Q!t4$Q3cg01@WS3eg01E!s9%!#9Z'Q1>O3S3fO4Q3dO7S3gO7g01=AS3hQ3YO1Q3V!t&9V!uT:9d!sV9!tq@fg01<:S3iQ3_!tY&O6S3jQ!tT+!se>g01>FS3k!sp$a!uP$:O2S3l!s4'!#Pw%2S3mO3S3nQ3iQ!sU$g01>iS3o!tR%!sU&3bQ19!s+$;!#Tl$O2O3Q3cO3!th'8Q!v;C!uc@nQ3eQ!w9-p!suD[!t4V_Q3`Q3l!t4&g01b`S3q!sX7f6O6S3rO7!uMa!t?%m!t?&!sr,!u3]n!sr+pO7O8!s$'g01A>!sd,ZO2S3sg01A`f0f2Q1^g01BRS3tg01C2S3u!#>C$!s6%Rf0f2O2Q3uO3dg01D>!}5%f1O3O4S3vi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#DB$9i2:4__x!#Ei$:i2;4__x4!s4$;i2<4__p!s^%<!#771!#:%'!ty$1Mf!#>O$S3wO2Q31g01D]S3x!#8a&y!#<1'f!#[v$3z!#9A&Qf5O2f4!#97+Q1MQ3z!#Uf%!t4'3!#Vr$!s4&5!sA-Q1Af5f6O2S3{!#;[%{!#@'5!s+8128!s+$9!s+$:!s+$;!s+$<!#W>%!#<-&`f^!#:P$|!tg%35!u6$|f]O2S3!#?-$Q1[Q!s1&f]Q3|f5f6fTfXf[O:i2=7__arith!w\$=!u6/!t5,_f]O2O2f\O2S3~!uE&~!uE&ei2>2H4!sf$>i2?2H3!s2$?i2@2H2!s2$@i2A2H1!s2$Ai2B2H0!s2$Bi2C1H!s1$Ci2D6__sat9!s6$Di2E7!s6$1!sR%Ei2F!s7&!so%Fi2G!s7&!t4%Gi2H2z8!s2$Hi2I2H!s2%Ii2J5cstr7!s5$Ji2K!s5$6!s5$Ki2L!s5$5!s5$Li2M!s5$!uH%Mi2N!s5$!uK%Ni2O!s5$!t@%Oi2P!s5$!t`%Pi2Q!s5$!u$%Qi2R4cstr!s4$Ri2S6heq_G!sD%Si2T!s6$RZ!s6$Ti2U7heq_us!|@%Ui2V8!s7$to!s8%Vi2W!s8$argc!s8$Wi2X!s8$env!s8%Xi2Y!s}$L!t5%Yi2Z!s6%!tr%Zi2[5!tU$!s5$[i2\9heq_CHEAD!s9$\i2]!sz$LSTR!s8$]i2^!sZ$W!s5$^i2_!sG$STR!t3%_i2`!s8$VTOP!s8$`O3O6i2a1l!}_$af0!#Mp%QQ1ZO2g026C!}4'\Q1_O3Q!#\r%!#\5$!#[2$!#ZC$xQ1wQ!#XK$!#W%$!#V=$!#U]$!#T}$!#TN$!#T-$2QQ2PQ2VQ2TQ2XQ2YQ!#OC,2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ2jQ!#La&Q2mQ2pQ2rQ2tQ2uQ2xQ2zQ2{Q2~Q37Q3;Q3<Q!#F5$3BQ3CQ3DQ3EQ3GQ3F!#4J%!#CK%!#CI&!#Ba&Rf1!#BN+Q!#B4%!#85A!#<r%b=S40!#;a&fO3S41Q!#='%!#@7$N!#=W%!sD$O3Q3i!#8k-sQ3v!ws$!{`%!{u%7!#77$!#7/$!#6T&!#K/'bQ1Af0f1O2S4!#6Z$Q34!t6'!#6j$43O2Q4!#66$!#4x'f0f]Q3|O!|E%=!sx0!#3P%Q!s_$3~O3e!sK$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!zo%E!s+$F!s+$!{<%!#3Y$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!zr%Q!s+$!{Y%S!s+$T!s+$U!s+$V!s+$!{h%X!s+$Y!s+$!}t%[!s+$\!s+$]!s+$^!s+$_!s+$`!va1!#fk%44!uj%1\O3!sG1]!sG&5!sG$S46Q1]O3g026b!wV+O1g027\!y:%!#Rp1>f<O2O2f;O2S47!#8U'!t+%!s7&S48!t+&9!s6$g028L!x_'1!w}$0i2b1a!s1$bS4:g0299S4;!sK2!#\S'!s@,!s7&!s-&O4S4<O4S4=g029`Q4:Q!s1$:VS4>!ss34<Q!s;,!u^+;M!sp&O4O3Q1[Q47Q49g02<<!sO1<g!tZ&9Q47f0O6Q1QQ1Qg02=VS4?!sS$QO2O:Q48!s%$!s9$48O2O9i2c5lemm!#Tr$cf0!#lg&[Q45!vc&!t:&f0Q48!#l?&Q1`!sG%!#4q~!#4ql!#Yx0WfU!yA$TO2S4@!y0&A!#>C%4@O2Q!#Ym-!#WB%!#YX14B!#5i0|!#VU'4CQ!#WO'3?!#B;'Q35Q!#UF%!#@/%!#US%4D!#Ta,4EQ38!sA%Q3:O3S4F!#@-+4D!#?n$4D!sm&S4G!#Te%!uU/\fZ!uU$YO!#D9%4HeS4IQ4H!#7N4p-0!#D~/3HQ3IQ3J!#Tb3{Q1}O1S4J!#6Z$NO3Q!#TU8!#82/!s1%!#T6%3Q!#SR$!#8?+!#L1P!#KW85O6Q3gO7S4K!#KZ`f!#Jf1!#M~Xr!t4Bl!#O7/!#M^bm!u&$c!#M^l41!sr+!sS?41!u=2!#N-&!#<PF!#LQ$!#L;$i2d4__p!#Ls$d!zL31Lf3Q3wO!#zx'Af1f2!|O%Lf6!sA'f!#KN2bQ1A!s;'!{g$L!|G&L!~%6!#KPE<!s+$df0!t/'!|y'af_!}>%MO2S4N!#f&/4Mf^!tO+OO2Q4Of^Q4Mf5fUfYfXO!#Ik$!#KF-b!#K|&S4!#ep%4P!u$&!#>_~!#>_~!#>_=!#:t%6!#<y&>BQ45!#B7,!#9Q~!#9Qk4AQ!#8Y14CQ4EQ4FQ4GQ!#6t9!#G>4!#5y$!#5p+j!|W;Q3yf!#KG$=Q3!y+~!y+~!y+B4O6!#GZ%!#MD'_Q44!#MD~!#MDm!x~X!#<tG4JO2Q3M!#<gC!#<b2RO4f3!#is/1O2!#<{L!#9&?!#db&!#h>-4QQ3iQ!#Nc%!#e?$c!#d]/!sP,RO3S4S!#Nh$!#<eI!#=YD4S!srJ!#>oa4R!t<$Q!t<4r!#;SZ!#;K92!wz$!#:t%2f0!#9K%O3!#;\+3f1!#;\&5Q1Mf4!#E>'3f3f4O2f8!#;9[3xQ4NQ4MQ4Of^fT!#:[13xei2e2H!uW%!#4>F!#48~!#48o!s+$C!$';%af0O1i2f1sn200112f01021112a!s'$!sS$f!#4_&UQ!$?+%UO2O3ei2g3Hl!v;%gQ1VQ1WO6i2h2Rb!s:$h!s@'JQ!$A+$!sl%DQ15!$Ao$O3e!tT$gi2i2Hk!s2$ii2j2Hs!s2$ji2k1!s=%!s+%0i2l1!sZ%li2m1E!s1$mo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&yFp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g00bLS10g01iYS11g02>cS12f1g02?;S13g00[kS14Q14g00\JS15O1O1S16g02?RS17p,4rseqO1O2S18O2g007aS19g00MaS1:g00J9S1;g002DS1<Q!s%1g003NS1=!s|%>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg00]IS1EQ1Df2p,4AUXWg00U=S1FQ1Cg0099S1GO2S1HO4g00OXS1Ig00<cS1Jf1O2O3g0000g001JS1Kg001fS1LQ!tf4!s%ng002iS1MQ!s%N!v-&NO1S1OO1S1PO1!s$wS1Qp,3uspO2g01SRQ!v2$5MS1R!s>%g00VZS1Sg00\iS1TQ1:Q1;Q1?!sd%Up,3bsbO2S1VO1S1WO2S1Xg005jS1YQ!vx&!uD&Z!s6$!u]/!sB,[O1S1\O1S1]O1S1^O1S1_O2S1`!th$Tmg00:nS1aQ1K!sm$=O1p,4argcO2Q1K!s2&Q!x:3B!t,%b!ug&2S1c!sw$VGQ!sr&Gp,4env!sm+env!sm%bO1O2!sS$Y>Q!{7$8;S1dp,5CHEADQ1R!s%+g00UcS1e!s^$!z~$f!tk+S1gQ1eQ!s8$!t6%S1hO2S1i!t{1!v0+!xc$j!wl1kO2Q!t,&!{{$lp,2RZO2!s=&fp,1GO2!{F%2@Q!uR-1W!uO&1W!t>'!wE+b!t3-!u`%Wa!sa/G!sa'G!w9'!sM%2AnQ19Q1dQ1W!uz+!v6'!tA%p,4LSTRO2Q1f!te&CP!t#$Z!sA+g01ZZ!s:$RQ!v+,M!v2-!{a$m!tt/Q1W!s_$\4!tw-!v%$!tx$2RZ!ty2Dk!ty'SQ!#4\-1S1n!tG$L!wA-!}0,oO1S1p!s2%q!w&$Z!w9+O3g01kTS1rg01`eS1sO1g01k4S1tQ11Q1dO2S1uQ!s4'!tO$uf0g01m2S1v!s<%g02FLS1w!s4%f0!vB$FiS1x!s8,O4O3f0!sV'0V@S1yQ1uQ!sj'Q!se'!s8+f1f0O4S1zO3Q!sp'Q1z!sq$2i201zpB0120i211e!s1$1!sY$2i221pn2001122000120121120pB2122!u:%Q1rQ1sO1!tO5g02GFS1{O3S1|!tH-!s7$}O4O3S1~eQ1~Q1|!sB$}!s[%H^Q1JQ1sf1f0f2O5!xA%f0!x>$f1g00;I!sH%O2S2!s=$!x<%Rg00IOS21Q1CQ1IQ1Jf3O2O2f2O2Q20O3pB1000!s+%g01gcS22Q1dQ20!sf$!t5$2O2S23Q1Kf3f1!t&-Q!s}/5O!sM$4f4!t+$!t#0!vk%f0!{l-3uspQ1gO2S25Q1hO2!~E-oO1S26O1S27O1S28O2S29g01_IO6!ta&!tU$Kf2Q29!t_;4!u^$3O!sJ$3S2:!t`/Q1y!u\$8!sd,}Q28O3!zE%df2!s4$S2;f1!sR&1}O2S2<!sF&3Q1}O3S2=eS2>Q2=!sK%g022mg023m!tY%p,5mbaseO2S2?g01^l!s>'2spO2S2@g024JO2S2AO2S2BO1S2C!tb'p,4VTOPQ2CO3S2DeS2EQ2D!t]'!vf,!#3Z&O2!#3\$S2F!si-STR0Q2FO3S2GeS2HQ2G!si'Sg00W:!~L&!tb$p,3top!#7<$v!#71$pp,6execfnO6S2IO1S2J!t,,1WQ2JO3S2KeS2LQ2K!t&/X<!sp;3S2MO1S2N!tw-LSTRQ2NO3S2OeS2PQ2O!ss/YD!tw+!sz/O3S2QO1S2R!sq,!#9q%2RO3S2SeS2TQ2S!sr/ZHS2Ug00Zk!ss22S2VQ16O2S2WO1S2X!u`-GQ2XO3S2YeS2ZQ2Y!sw+Q1TQ1UQ1Eg00]eS2[Q1UO1S2\Q14Q15!#<q&vg00^ES2]!sE&^O4O2S2_O1S2`!t6,2L1Q2`O3S2aeS2bQ2a!t75Q2\Q15!s}&Q!sp'cO1S2d!sp/0Q2dO3S2eeS2fQ2e!sp02\!ul-gO1S2hO2S2i!wW+envcQ2hO3S2jeS2kQ2j!sg5argvO2S2lO1S2mO2S2n!sg+argcQ2mO3S2oeS2pQ2o!}/'!{l%3to!tL$q!xu-utopQ2qO3S2reS2sQ2r!s['@O2S2t!sP'3uspQ2@O3S2ueS2vQ2u!}<'0^eS2w!#HC,!v1+RZQ!s?/3S2xeS2yQ2xg00`=S2z!xH$!xa'g008YS2{Q1SQ2VO1S2|Q1ZO2S2!~\$~g00`dS3!#6'$!#3B%O!#:6$i231xpB0123!s>-!tm%aIS31!s<%f1f0O3O1i241y!sU$4!s[%S32p,!#?G$!uM%!#?Q%2X!t,$!t$&2}O1g00agS33Q1!tV+!wi%S!sP/!s1/!#5V&1Sf0O1O2!t@'4Q2WQ2}g00bkS35!sO$0!s}02U!t$'SQ2{g00cQQ2VQ2|!wj'|O2Q16Q1Z!t1'ZO2S36OBO<O<f7O4S37Q2~Q2zQ12fTQ!#L|%gdS38Q1SfTO1!#?/$Q1nO2S39O2S3:Q3!tU+2Q1SQ38g02J9S3;fT!s\+!uI'TO1O2S3<Q18Q39Q!u>7g02J[S3=!uC,1eg02K;S3>!u5&36!#A@-Q1n!t/'nO2OBS3?O<fRO4S3@Q3:g00d4S3AQ1VO1S3B!#:E$Q1WO2S3CQ3AQ!~F$3D!s?&2`O2S3EQ3A!#BM13F!sa'!ut$GQ3AfXO1!s;'SfX!uS%Hg00dYS3Ip,3apc!sH'g00e<!s9'O2S3J!tJ$IO1S3K!tJ'JO2S3L!s?$cO1S3M!s?'dO2S3N!s?$lO1S3O!s?'mO2S3P!s?$MO1S3Q!s?'NO2S3R!s?$gO1S3S!s?'hO2S3T!s?$QO1S3U!s?'RO2S3V!s?$!vI$W!s?'|O2S3Xg025GQ2?Q2AO2S3Yg025iS3ZQ1aQ38!s?'!|I%Q2BQ2?O3O2!#Fd%2AQ2?!sD0AO3O2O2S3[Q2B!}2%g<S3\!yv$_O2S3]Q38!vy$!zf$^!w/'_O2!s?'`O2!#>y-S3_!sK'!sY$`g00h@S3ag00h\S3b!t&%f1O3pB0000i252Ha!|q$5S3cQ3`Q3!#Hc%!t'1!sF$dg00eZ!|_$Zf4O3S3eQ3`!vC'}O2S3f!tW'gg00i@Q!#4B&3hg00ia!uu&1ZQ1GO3O!#3n%!sL$R!|i%g00@j!s]'O2!s}$!#C8&S3ig00j:!sE%Q1yg00jag00kGO2Q3^eO3S3j!wU$f!wX$}!tK&kO2S3lg00kmg00lI!te,meS3nQ3mp-!#4N-!#5a%mbS3og00nBS3pg013fS3qg00oZS3r!sI$10CS3s!s1&lS3t!s1%1MS3u!#L2%S3vg011kS3w!t#$4Q16O1S3xO2S3yO3S3zQ!sA&5O2S3{O3g014RS3|O2Q2]Q3pO1O3Q2[!s0$g015>S3}Q1dQ!s+-g015\S3~Q1df3O2S40f5!s@+6:S41Q1dO1f5Q!sJ%5O2S42O4S43O4!s<+2O2O4f1!t#/!s@&4O2S44f5Q!so&O!s20O4g016XS45!s7$g0176S46g017ZS47!s;'8ES48g018dS49Q49g019DS4:g01:HS4;Q!sQ&Q48Q!sG$Q!sB%lS4<!u@%;WS4=!vJ$GO2S4>g01@0S4?g01=cS4@!sA$<Q1j!w@$4A!tg$<aS4BO7S4Cg01=AS4DQ49O1Q46!t?7Q!tV9Q!tQ$Q!t1&MQ1>O1S4EO2S4Fg01<:S4GQ4AO4Q4BO7Q!t2f=O2S4HQ4GQ!ui%28O2S4I!t0&S4J!t3Bg01?LS4K!tOV!w%%!#T4&S4LQ4?!te'?O2!tQ&g01b`S4M!sp7f7O6S4N!v$c!tW%QO2S4O!tR-oO2S4P!w24!sq@>!sf$H!s[&O8!s$'g01A>!s_,:O2S4Qg01A`f0f2Q1yg01BRS4Rg01C2S4S!#7k$!s6%Rf0f2O2Q4SO3dg01D>!z[%f1O3O4S4Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#A9$:i2;4__x3!s4$;i2<4__x!#Bo$<i2=4__x5!s4$=i2>4__p!sl%>!#514!#7X$!~2%U!#Cq%4f5O3S4VQ2;Q!#`2/f5O2f!z9$!#;U$Q!#3B$X!sk&5!#9x0!s+8129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1cQ2h!#IO%!#Hm%!#Gm$fXf;fKfUfdffO;S4Yi2?7__arith!vS$?!tX&WO2ei2@3H14!s>$@i2A3H13!s3$Ai2B3H12!s3$Bi2C7__sat!s7&Ci2D!s7&!sU%Di2E!s7&!ss%Ei2F3z11!s3$Fi2G3H!s3&Gi2H6cstr1!#Y_$Hi2I5cstr9!s5$Ii2J!s5$8!s5$Ji2K!s5$7!s5$Ki2L!s5$6!s5$Li2M!s5$5!s5$Mi2N!s5$!tR%Ni2O!s5$!tr%Oi2P!s5$!u:%Pi2Q!s5$!te%Qi2R!s5$!td%Ri2S4cstr!s4$Si2T3Hj!sA%Ti2U6heq_G!s6%Ui2V!s6$RZ!s6$Vi2W7heq_us!zs%Wi2X8!s7$to!s8%Xi2Y!s8$!w}$B212Yi2Z!s8$!x>$B212Zi2[!s}$L!t5%[i2\!s6%!u#%\i2]5!tU$!s5$]i2^9heq_!#bq$B212^i2_!sz$LSTR!s8$_i2`!sZ$W!s5$`i2a!sG$STR!t3%ai2b!s8$VTOP!s8$bi2c!tE$ak!s6$cQ!#Xr$!#Wf$!#W%$!#V'$!#U<$!#TN$!#S[$!#RP$!#Qd$!#Q%$!#PF$!#Oo$!#OL$2yQ2xQ!#Jf$3@Q3:Q3BQ3CQ3DQ3EQ3FQ!#G^+3HQ!#GJ,3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ!#De&Q3]Q3_Q3cQ3dQ3eQ3gQ3hQ3iQ3jQ3lQ!#@l9Q3oQ3pQ3qQ!#@X&2TS4Z!s1%3=S4[!sN$fO2S4\Q!#@I+4Q3xO1S4]O1S4^O2S4_O3S4`!sm%Q3s!s+$t!s+$u!#m{$2S4a!sh&4]O2S4bO3S4c!sX'y!s/&!tK$Q!t;,6O2S4dO3!sN'!tQ+5!sz%eQ3{O3S4fO3S4gO3O3O3Q!#Aj8Q!#Ae3!#@I&f4Q43O4f2!#@f,1Q40O4Q!#@Z%!#:V;C!#=zf>O2S4hQ!#>yO!#>6BQ!#>1W!#=y-M!#>7'i!tc+!#=ac!#=V-<!t/+j!#=[PHQ4?g01>FS4k!s7$!s+/jg01>iS4lQ!#>y+!{#$mQ4iO3S4nO3S4oQ!sG&mQ4hO3S4pO3Q4IO3S4q!#>[3Q4QQ4TpB212!#7H$!#7]$8!#=6$!#=-$!#<~$!#<v$!#<n$!#<f;4UQ!#<P$4WQ4XQ1Kf5!#hF'f6!#rg$f7O2S4rO!#rv%!#<i$sO2Q28O2!#<[fQ4Y!u;$?Q1KfWQ29O2e!s7$@!s+$A!s+$B!s+$C!s+$!#6|$E!s+$F!s+$!#7I$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#7#$Q!s+$!#7f$S!s+$!v~%U!s+$V!s+$!#7u$X!s+$!t{%!#:%$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cO2Q2:g02K^!w0$f4!vs%Q1SfF!#sg$S4tfEg02M=S4u!#iu&g02MbS4vg02N]S4wg02O4!#ee34xQ13!#5l%14Q4^O1S4yO1S4zO1S4{fFO2S4|O2S4}O1O3S4~g00MCS50Q1DQ1FQ1CQ1RQ2@Q1SQ!sJ$2S5!s'$2!sG$!#S2$!#mQ06!#y%$Rf5!uA,G!uA%O2S53!sS%f0O2S54O3i2d1b!zN$dQ5!zN$5!#`y$!t&$53f0O!#E#$0!sE&1R!t[$w!s%${Q13Q4{Q4wQ2l!#6{,55O2S56O2S57!sI-g!sI/8O2S59O2S5:O1S5;!s}$|O1S5<O2S5=!tT/!u|%!u'%>!t_857O1S5?!s1$9O1S5@O2S5A!sk5Q1Rf0Q1S!te%fGO2S5BO1S5C!v?%D!uf9{O1S5E!t,$6O1S5FO2S5G!t,8!t0%!tO%HQ!s~'I!s~3eQ!sv&5O1S5JO2S5K!sv;Q1RQ5Ef0O2!s~&L!s~+M!s~<8O1S5NO2S5O!s~AQ5KO2S5P!v~%Q!t%+R!t%:!|%%S5S!s}<5PQ5OO2S5Tf0!sr%U!sr+!#t5'4!#t5$5VeS5WQ5VQ!#s%3Q2@!#r~35X!#r~25XO3S5YeS5ZQ5Y!#B{dg02PLS5[!|n9C!|n'B!|n,!#f3$5\!ua%]!v%,5T!vS,!sK&^O2S5_O2S5`O!#j{%Q!sY/!s%&f!t+'RQ2m!#Sq,5aO2S5bO2S5c!sI-h!sI/dO2S5eO2S5fQ5\O2S5gO2S5hO3Q!#l\7!w_$!#lW+32Q5]!tb$!wP$5]O2Q5`Q5hQ35!sd'!s%/R!#kp:!s1-R!sS'!#oJ$2Q7S5i!s:%g02QZS5jQ1R!$$6$!$$V$e1m!sc$ei2f1n!s1$fS5kQ2@!s%$tQ5_Q5g!ta`5kQ5TQ5f!skdPQ5c!skdEQ1fQ!#ooM34Q4{!xn$!|?%fO2S5lO<S5mQ5KQ5b!t`:e!t`Fe!sS'!xp%!wp&Q5jQ1e!wk,!wf%!wa'n!u9&5mQ5JQ5a!uBR55!sZ$!#oV8R>S5oQ!#oV+Rg02R^S5pQ2lQ2mQ2n!#9P&!{n'!v4'!{|,qOBS5rO<S5sOBOBQ5OQ5e!vB`!ui0NQ5d!uiS8!sZ$!#tY6!ud1Q5pQ2gQ2hQ2i!u_4!uO%tO<S5u!uO%^Q5\!uOl!#tO&!s,%3<OBOBOBS5vO<Q!#ud-UQ18!#n6%SfUO1Q39O2S5w!#uT4Q3;fU!sL'!#uO'UO1O2!#uL&?O<fSO4S5xQ5w!#S#8Y!#s_-Y!xQ%y!#S6~!#S6-!vy7!s%$!#S<0!#Qj,yO3S5zQ4g!#Q;&!sP2!#Rw$4a!sP$!s:3!#RE-!#SG$vQ4eO3!#R@$5{!#R95!#R;I!#l'$7O2S5|O4f2!s7&6O2S5}!#lY3!#m;28O2S5~O4f3!#lY-!#RxC!#RVD26O2S60Q4G!#Ox&[O2S61!#j\mpO2S62!t0$P!s}h!#Pr$HQ4jO3!s}$!#Q74h!#Pi+60!wj$!s6,2!s6%IO3!#RPP!tE+o!tE0h!tN7m!#R9,!s8$61Q4L!#Xi%!sA24P!sA-n!s/$!#R[-!#RWXi2g4__x6!s4$gi2h4__x7!s4$hi2i4__x!sh%!#9h&!s%69!z_$f4!#At&f8f6!#B$'1Rf!$;>$!#B$&f5Q4s!#S2'9!#y%$8O2!sX/3!#O`,f5O2S63!#Ck&6!#Bq7f7!$Dq-!t+'Q1Rf8!s?2!sp%!$>P2!#T8Ig!s+$h!s+$if0!#is0Q2hQ2m!#P&$fkO1fY!#E}/ZO2O2fJfKfUO;!wa$?!#FN8Y!ua'X!#FN+!#ut$64!sA&!#FK&fQ!s9%S65O3!#Ui~!#UiKO!#io$!#Ukq!vG-4Q4tO2S66!u}-TQ5S!u}%7O3eQ5<Q3>Q!#T|%68O6Q5@!s8%Q58O2S69O6Q5F!s9'!yv$:O6Q5?Q5p!s9$6O2S6;O6Q5;Q5pQ57Q59O2S6<O6Q!#Sr$5:Q4|O2O1S6=!sI$!s6%S6>O6!t|&66Q51O3e!xK&5!to$?g01F@S6@Q51Q!#M{-!#MAiQ5[!$M{'!v@'!u#'!#Sf$TO2S6AO2S6BO1S6CO2S6DO2S6EQ38Q6DQ1YQ!$UM%!sG$!vc$GO2S6H!$/A'1GQ5hO2S6IQ38Q5hQ!sG%JO2g02SAS6KQ6EQ6HQ6IQ6J!#LR,K!#@f/!#Sd$dQ31Q1K!#FD%!#uY$!$9l&6L!u>$!$DR'!t5$MQ6D!#Lkb!#K~-6CQ5g!#DXQ6B!#LZ&!#DXE5:!#LB&!sSG7!#L&&!sSF!#K6$5lQ56!#J~&!s\4!$9N0!{\&!s\&5Q5aQ5r!#E|$9!#HM&!siP8Q5dQ5tOBOBS6NQ6A!#Fj&!slN!$;}+!#FM%<OBS6OO<!yQ,38!wH08!s='1Q38!yQ9P!y=&6OQ6GQ6!yZ'!zi%QO<O6!#GU%!#FRA!#FC|\Q1ZQ!|o%RQ!$8<'6F!$8<'6G!$8<16S!$7W%!$8#$6F!$8#+!um$5S6T!$7y/!sh0!sF$U!#ss7!$#Y6!s%@!#G~;!#t#,!s%24{O1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O2!#H$'!sz26Z!sB>WO2S6]!sE+5zQ4f!#Ab$!#IU9!u#56\O1!t0-!t#&[O2!tA:YO2O3S6^!#JN3!sE%XO2S6_!#JY4!tt-!sY3VO2S6`!#Jx4!#w1%{O2S6a!uy3!#xE$LQ1@O1S6bO2S6c!sX'zO2S6!#w824yO2S6e!#L,3_O3S6f!s=4b!t?,dQ3{!vs'!s$3!#L\3S6g!#L_=!$9`-<O2S6hf?!s5&>O2S6iO4f4Q5~!#Lq$!sS$5}!sI+:O2S6jO4O4S6kf1!t$<=O2S6l!$:V-S6m!sl+9O2S6nO4f3!sg<?O2f?!sd/of7!#yo,!sp';O2S6pO4S6q!#N-G!#x=V>!#x=0M!$i'$6r!#DH$s!$8s&6tQ!$7F9AO6S6uO7S6v!#Mn`!tX%!#y_&S6w!sug!#Pt$7O2S6x!t$+y!t$gh!su+z!suahg01@WS6{Q!#zO/ZO2S6|!u8&6rO2S6}!#NZ'S6~!#RzfjO2S70Q4GQ!xX,71!t$g<Q1[!yY$7!#T%$!#}u&S73!t,g\O2S74!t$$!yG+75!t$gOO2S76!v1$!yG+7!#V0`6}!#T^,!xK%qO2!x\&6|!#Ui%S78!t>+9!t>a|!~2-@O2S7:!t$+;!vBaF!#X?860Q76O3Q7:O3Q4mO3S7<!#Ybf!#[`%!#X/4!s+%!#Wo&72!#W}-74O3O3!w0'kO2S7=!sF,!s<%lO2!w=$S7>!sa00O3S7?!|u,7@!u6D!$02[7!$F}&S7A!#6[:BO6S7!#]HlFO3!$/^$E]S7C!w$$|Q1;Q1^O1!#\~5!t:WO!$GD/!sr,!#::\!u4+!#]~E4j!#]~<i!sA-p!}$%D!tu+!tV?7DQ6{Q!vN,C!#^a+!$2@,O8O8S7E!s71!$2Yag!s+$h!s+$ii2j4__x!sX%ji2k5__x1!#Ho$ki2l!s5$!#Ks$li2m!s5$!#qq$mi2n!s5$!#}1$ni2o!s5$!#LB$oi2p!s5$!$Ik$p!s+$>i2q4__p!sg%q!#IAV!#U&&f>O2S7Ff?O2S7G!s:&3O2!s0&!s=$H!s3&6O2Q38f7Q1eQ1Zf@!#]/$9Q1df>fC!#a@';f7O3S7I!s5&=f9!sA+BfE!s2+EQ1RQ!$}J&fA!#`0$!t8$ZfE!t#+?!#a1'!sc$2fFO!%$9&!sH&C!sH+!s%$eQ1ffAO2S7J!s3&B!tv%!%&y&lfD!#ad+fE!tF'!$L{/BO2fM!u{&Rf>fBO2Q1`!s7&Qf?!#Xc-1Rf!#~q8fA!#b~:B!s?7fCO2S7KO2O2S7L!#Ou$7LQ6GO!$8^F!s+e!#d6O!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$>!s+$qS7M!$Oj$3kQ2}Q2JQ1n!$vu%p,1W!$n'$2RZ!%,y+!#eB/1WQ1SfmO1!#eL'f2f=fAfCfGfHfLfMfSf^fafbfefgfhfiO!#c:$?!#^]3RQ5!wo+Sfl!wP'S7N!w?&N!w?&!#e7Gi2r!$PU%!$O8$ri2s!s7&!#3[$s!s+$!#eY~!#eYy!#a0'1!v6%51!v6'O2S7OO6Q4~g02SjS7Pp,2spQ4}O2S7QO6Q!$;F$!$;'%K!$v+%5!$$@&!$:G1!sF&f0!sE&0!#dW{KQ2@Q6D!~'%2@Q5hO2!#c4=6L!#ak,!#\J%!#|c'!#\4~!#\4?!$OaJg00nnS7RQ3{!#{+,{!#U3&_!s/'b!sA'yQ4d!#U5/!$N$C4!#T\+42!$gU0!$M{I!#P[D!#O+D!#L$E!#@s87A!$Ld1!#A'?HQ4?Q!#@$'O!$J^x23Q!$`?'6f3!#:<37!$`9$Q1Kf4!#v3%!#9u65!#9u:6!s?24r!s/%!#8k]!$`j$!#7O'Sfk!#7L-;fAfJfeO:!v5$?!}:'5!$KY~!$KYM!#6;z!#5J'1O2eQ6?Q!#6/%Q!#5u5Q1RQ54!$8N$7SQ1X!#5}9Q!$Fw$!sM$T!sM,!$Cc&!$H?%!su%>!sN&U!#;<&WO2S7V!sY3A!sY-D!sY$Q!sK5G!sK-I!sK;K!sK-M!sK;O!sK-R!sK;S!sK-U!u=&W!sN0!#8l{1RQ5`!tA&X!tA$!s<'h!s<&Y!s<%!#9&?7XQ7Y!$?4c`Q5hQ5v!}n$fQ5lOBQ7VQ7V!#o=%7VO2!#:&~!#:&k!s%A!#kl:!#jh,6]!sC4`O3S7Z!#k03a!#kD5d!s:6eO3S7[!t,'f!t,06c!#iy-!$cB'!#j>+dO3Q5!#j57!$bz@!#i/96l!#h?-f5Q!#hp%!#h$H!#fYD!#e&D!#c8D!#bXD!#<qD!#a;D!#`[D!#_eD!#_,a61Q4GQ!#^aK!#\s-!#[-D7DQ4mO3!#Y1/61!$7<1!#WJz!s+$j!s+$k!s+$l!s+$!$N`$!$N[$o!s+$!#Vd%!~#T7GQ7FQ38!$]L%Zf>O!#Uy+<fAO3S7\!s5&9f5O3Q!#U|'@!#V?,!#U$$!#Up&?!#NW$]!#Us'!%J|'f=!#A/'!sf$2fD!#Us2AQ!#Us4?!#Sx'!#Wh%!#Up+!#V%$7K!#W1'!t&$;Q!#B>7<!#B>:=!#U57>O2S7^!s7%fO2!t#$!uS%!#Tm~!#Tmhf0!#Ta_!#D;/2f?fEfFfJfKfQf\f_f`fcO!#CG$!$}{$RQ65!#>W+!#DQ~!#DQ~!#DQH!ud$7!ud-Q5<Q!$9v&!$9k&!$9`&!$9U&6<O6Q6=Q!$9/$!#@'$1!yl&X!#EB61D!%?F&1Q1CQ!$iy+Q4vQ4wQ4xQ5BO2O1O3S7_O2S7`Q54!#UI%4Q1RQ7!#AI$O!%_S$UDf1Q22Q1D!sr8!$9'$H!}o%aO1O3!tP,54!$i2%!sC$b!#Ye%bQ7S!{q%012df0!$jU2!sl$!sX$cQ!#Vh&7aO2O6!uO07cO2S7!%N[%f1O2S7e!t0&e!u<$d!u<+Q!%[l%!$A{$!$kk1!u<-I!sU$!sq$!s`$Q1!#dk%f0!t5&3O2S7g!t5&gQ7T!u?+0f0Q7fQ6@Q7f!$d`+7!$d`$7heQ7h!$=`~!$=`6WO2S7iO2S7jO1S7kO2S7lO2S7m!u5$l!$5A$7nO2!#^rAW!v2%oO2S7pO2S7qO2S7r!sl$q!sl&sO2Q6KQ7mQ7nQ7rQ7s!#G[@!$=M$6MQ7lQ7q!$=Bk7kQ7p!$=BQ7j!sZ$!$=BN6NQ7iQ7o!$:gSW!vn&!$Y=+!v{$!$:s'7t!$:s?6P!vN&7t!$:S%!$:H/!$Zw$X!$Zw-X!$Zw&7u!$Zw8X!sL'!t`+XO!$Zw1VO4Q7u!#K68\!$Zt-\!s`$!#KBx6RQ6SQ6TQ!$:@j!$4-E6h!#H{/!$3w1!#^G%!$YY%6Q6iO4f?Q!$4#$!#Is1!$3]$!s1%of9!#^x/!$3e&5|f?Q6pO4!$3&~!$3&-<Q4EO1S7v!~>%w!#G,&6u!#G2D!$24m1<Q1p!tQ%x!#HXI!#a[D!$0fa!$0[$!v1,!#L~~!#L~%!t^A6!t^$!v>4!#{-~!s+$!#JbNB012qQ!#rWfp!#rW@afdfefhfjfkfl!#rWIo!#rW+y!#=W%y!#rWN!s+$!%Ac$!#rA~!#rA~!#rA'7f!ux&f!#rA+!#B='7fQ!#C2,1RQ7f!#B$2!#?O1JO2S7zO2O!#c?$!#D&$>!#Ai%4O2S7{!sv&{Q7U!#Ai/1RQ!%+w$7z!~`%|!#<S%!sv$!ta'!x?%7|O2S7}Q!#B_,1RQ7}!tl35;!tU,!xy'!%+p-LO2O1S7~!x{$8!#Ca&5O2S8!#uQ%81Q1RQ80!t$+!t~+5A!#H`$!t+1Q5A!t,,K!#Dr$O2S82Q!up-1RQ82!tz4?!tz5Q5H!st,M!t{$8!%aO$8!#Gw&6O2S85!t{&5!t%$4!t{6G!#Je$!t,21RQ5GQ5@O2Q!u{'6Q!uq26!tw4F!tw7L!tw,N!tw%7!sw%8!tw&7O2S89!t%&9!t%$8!tw6K!#Lf$!tw6P!tw%!uw':Q!um2:!tw4@!tw7Q!tw,O!tw%;!sw%<!tw&8O2S8=!t%&=!t%$<!tw6O!#Ng$!t,3TQ!uo'>Q!ue2>!to38!z]-5U!tM&9O2S8?!s_&?Q7W!tE0!%,i'O!|3$8!$c5%!uA$!t[8@!t[%AQ!uI2A!t[-!#Kj&>!#Kj$8BeQ8B!#Kjq!#Em+!tr4!uJ+_!uJ%CO2S8DO2S8E!v2&HO2S8FO2S8G!u9$F!u9$E!u9$S8!sD$I!#L&+!#8B6_!#8B'8JQ8!$Y-%!sn&J!v%+S8KQ6KQ8GQ8I!z>3!#KI1fO1S8LQ1eQ8L!s?/5aO1S8MO2S8NO2S8O!sI6dO1S8PO2S8QO2S8R!sI5!u$&1S8SO2S8TO2S8UO2S8V!u33V!u{&WO!#nZA8EQ8V!#Mtk8DQ8U!#oPcTQ8R!skdPQ8O!skdEQ8LQ!%0L$8N!%&_e!st&JQ8MQ!%-3+8Q!t%mNQ8PQ!%+e%8CQ8T!t%l!z;%Q8!&,Q&8!%c]%1d!sA,O3e!%+|%8XQ8F!zL$!sS%!}]$Y!#QrB!sY%8YQ8HQ8W!x,c!{B%8X!#v1,O<O6f?O4Q8K!#Rk%`!#Rk-`!#Rk&8Z!#Rk8`!sL'!#Rk'`!#Rk2^O4Q8Z!#Rk8d!#Rk-d!#RkH!#Re$!#Rq$!#w/_!#RbS!#w21!$c0'6!$2I&!#vq'6d!s8'[!#v[24!#w_+!%Z`+z!#va3!#vD:!$eR-7R!t='a!sf'`!so04\!#wR%!so&!$4U/!#y8$!$441!%/{?!#T=%nf>!#U:/!sC0i!sC0>!#Tf/2!#UX3!s618!#T{'!%0d;5|!$b=96l!tG;f>!sI'jf>Q6h!t0%!#V/[!$aF<@O6!$PRb!#U;-]O2S8[!$QQg!#V:0!#We%8\!t&g8\Q!$`N'6|Q7:!$STL!#Z/V!$RJ'!$RqF!ug%PO2S8]!$R|<!sL%mO2S8^!sL68\!s8%S8_!$U71!$:kA6{!t0&8_Q4m!$S@,!#XHC!$bfaiQ4GQ8]!yPhh!sr$^!srhP!sr$!{8h7:Q4GQ!$an'!sr`!$$b$!yg6!s+%nQ4pO3Q7=O3Q7>O3Q!$^d,!tF'g02VaS8`!t486uQ!s@:!{hXq!zDZ!|I+61O3Q4P!zO/7!$Zp5!#^[~!#^[?!#^U%i2t4__p!$ZW$t!#=EV!#Z\&f<O2f>O!$Ym&:O2Q7HQ38f@Q!$%|$;O2!#M,,!%gw,!$$a/?!$$a:>!s?27J!#M;$af!#xt$!$Dr$8a!#PY+!$'o'8fA!$&m':!s2-=!s2-AQ!$'f$!#Q2&!$':3<!$%}'=O2S8bO!$'=/@!tb,3Q3ZfJQ!&;u$!#Nv$!s%$f<Q!s\$7^!%>9%f;!u/%!$'c%f<f?O2!sp%O2fKO!$&v~!$&vd!$X_%!s+$tf0!&bp$!&JV$1Q1Cf_O2S8c!#P,%c!u|&2@!&Vn$8dQ6bO2S8eO2Q3kQ1SfvO1Q2}Q2mQ2h!#eu&!#ej'1W!#en92@Q8cf2f?fAfEfFfGfKfLfRfgfnO!#cl$?Q3ZQ3!#[?&^O2S8fQ!tF%!wh18d!&XR$28O2S8gQ8!#bl%8fQ5X!zJ%!uY+8!yz&!$+H~!$+HEi2u3Hx!&#$$u!s+$!%n[w!v`&8?!vV28gQ!#[c+!%d4%!vG3?!vG&i2v2Hx!sv$v!s+A!t<&!#du$25!y?$!tD/29!#eA,!tD97g!we/!s~&!#]O%v!s+$3!$+j%!&qX$F!&qX%Q1HO4!%o8$g02WEQ2\O1g02Wgp,4segsg02Y9!&ZC&bs!~,$_Q4{O4g02Z:Q2\g02Z\!&O7$!%h8%dg02[T!sg,]2g02]i!&],&p,2php,6entryw!t&&4brk0p,5rdrawp,7Hlaunchp,4Hlaug02_@fFfDO>!%Gc%EO2fCO6O9i2w2H!#lw$wi2x3H!&+l%!w@%w!s?'y2!s>&yi2z2a!xV%zi2{3H!s3&{i2|3H!&2I%|i2}2H!&2F$}i2~2H!&2C$~i302H7pB2130i312H6!s2$1i322H5!s2$2i332H4!s2$3i342H3!s2$4i352H2!s2$5i362H1!s2$6i372H!tF$37i381!|<$38i392H!x'$39i3:2Hj!s2$:i3;1!s=%;i3<1!s<%<o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$crp%1p%2p%3p%4p'2g0000g001JS1!s-$fS11g002DS12Q!s%|g002iS13Q!s%Lg003NS14O1!s$~1S15p,3uspO2g0043Q!v3$5MS16!s>%Q11!uG73Q!th5S17!sl$5jS18!s^'!sL$S19!s6$!uW/!sB,:!s,%;O1S1<O1S1=O2S1>O2g02`Xg007aS1?g008;S1@g00;Ig00<cS1Ag00KlS1BO2!u<&3g00MCS1CQ1@!u7'@Q1?!s+$6f0g011M!tN'2!uP:!s52!t~+;O1!s$ES1DO1S1EO2S1Fg01^lS1G!vj-!sD$HO2S1IO3i201zpB0120g00V@S1JQ1@g022mg023mg00IOS1Kg00J9S1L!u#7!vd&MO1S1N!tR'OO1S1Pp,5mbaseO2S1QQ1GQ1KQ1Pp,2spO2S1Rg024JO2S1SO2S1TO1S1UO2!vM%p,4VTOPQ1UO3S1VeS1WQ1VQ!to$Q16Q!y7'p,5CHEADO2p,1WO2S1X!si-STR0Q1XO3S1YeS1ZQ1Y!si%g00VZS1[g00W:p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S1\O1S1]!t2,1WQ1]O3S1^eS1_Q1^!tr'[g00X<!sp;3S1`O1S1a!t|-LSTRQ1aO3S1beS1cQ1b!ss/YD!tw+!sz/O3S1dO1S1e!sq,!v2%Q1eO3S1feS1gQ1f!sr/ZHS1hg00Zk!ss22S1ig00[kS1jQ1jg00\JS1k!xE%lO2S1mO1S1n!uw-GQ1!uF$oeS1pQ1o!t6/\iS1qg00MaS1rQ1LQ1NO1S1sO1S1tg00]IS1ug00]eS1vQ1tO1S1wQ1jQ1kO1!ti&g00^ES1x!sE&yO4O2S1zO1S1{!tU,2L1Q1{O3S1|eS1}Q1|!tV+Q1qQ1tQ1uQ1wQ1!uh'Q!sp'~O1S20!sp/0Q20O3S21eS22Q21!sp1w!vJ,23O1S24!x2-envcQ24O3S25eS26Q25!sd5argvO2S27O1S28!sd-argcQ28O3S29eS2:Q29!sd'!|I%3to!tF$;!s[-utopQ2;O3S2<eS2=Q2<!s['R!sM,!~`%RO3S2>eS2?Q2>!{q+^eS2@!ys&O1!v$-RZQ!s?/3S2AeS2BQ2Ag00`=!x[$!xt'g008YS2C!u_$iO1S2DQ19O2S2EO3S2Fg00`d!td$!#5h%O1Q1@f0i211xpB0121!s>-!tg%aI!s9%f1f0O3O1i221y!sR$2!sX%p,1G!zA%J!tU&O2Q1n!t#$!sz&2EO1g00agg00bLS2G!tR'!wY%[!sR/!s]/G!w~+f0O1O!t?&Q1mQ2Eg00bkQ2G!s%&!sw,h!sz'[Q2Cg00cQQ1iQ2D!sr&2DO2Q1lQ1!xE+9O2OBO<O<f7O4S2HQ!vG$d4S2IQ!{J$2J!#;[$99S2KQ1{O2S2Lg00dYS2Mp,3apcO1Q10Q2Kg00e<S2N!s<'O2S2OQ2IQ1\O1S2P!sL%Q1]O2S2Q!s?$!{b$R!s?&20O2S2SQ2IQ!zY%T!s?'8O2S2U!sX$`O1S2V!sq'aO2S2W!sX$!{q$X!sX'4O2S2Y!sX$dO1S2Z!sX'eO2S2[!s?$!y;$\!sX'DO2S2]g025GQ1QQ1SO2S2^g025ig00:nS2_g00gdS2`!sF'!y3%Q1TQ1QO3O2Q2_Q10Q1SQ1Q!sD0SO3O2O2S2a!s5$@g00g<S2b!wO$=O2S2cQ2`!tn$!zp$d!t|'=O2!s?'>O2pB1000!s+%S2e!sK'!sY$fg00h@S2gg00h\S2h!t&%f1O3pB0000i232Ha!y\$3S2iQ2fQ2g!si'!t'/!sF$jg00eZ!yP$9f4O3S2kQ2f!vJ'EO2S2l!tW'mg00i@Q!|~+ng00iaS2!}S&Q19Q2KO3O!|n&!sO$6g00UcQ19g00@j!sb'O2!t&$O3!t%'pg00j:!sE%Q1Jg00jag00kGO2Q2deO3S2qQ2_Q2l!vE$E!sl&S2rg00kmS2sg00lI!tj,teS2uQ2t!tf$xg00nBS2vO1Q1vQ2vO1g015\S2w!~S$O2S2xg016XS2y!~x$g01:HS2zg017ZS2{!s;'8ES2|g018dS2}Q2}g019DS2~g01:lS30!xb$1>FS31!s1%=cS32!tS$4O2S33g01;WS34!s9$!uy$g01<:g01b=Q1@Q33Q!sC&HO2S35O3S36O4g01<aS37O7g01A>Q!t`&Q2~O2S38g01A`f0f2!vZ$1BRS39g01C2S3:!z_%!s6%Rf0f2O2Q3:O3dg01D>!wn$Kf1O3O4S3;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z+$7!u,$!xx%FQ1Gf0!u;&<!xV$127f0!#F>%1i287__arith!sp$8!s_'!#H^'EO2Q1IO3ei292H3!sL$9i2:2H2!s2$:i2;2H1!s2$;i2<6__sat9!s6$<i2=7!s6$10!s7$=i2>!s7&!sX%>i2?2z8!s2$?i2@2H!s2%@i2A5cstr7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$!t{%Ei2F!s5$!t~%Fi2G!s5$!tO%Gi2H!s5$!to%Hi2I4cstr!s4$Ii2J6heq_G!sD%Ji2K!s6$RZ!s6$Ki2L7heq_us!w^%Li2M8!s7$to!s8%Mi2N!s8$argc!s8$Ni2O!s8$env!s8%Oi2P!s}$L!t5%Pi2Q!s6%!tr%Qi2R5!tU$!s5$Ri2S9heq_CHEAD!s9$Si2T!sz$LSTR!s8$Ti2U!sZ$W!s5$Ui2V!sG$STR!t3%Vi2W!s8$VTOP!s8$W!#?[$g00OXS3=Q1AQ1BO2O2f0O6i2X1U!sM$X!y9+!sV%Q!sQ$g02b3g02cNQ1B!yL$S3>O1O2O2g02djQ!s4%!ya%!sh%g02fDQ1AQ3>O2S3?!sB$S3@eQ3@g02ge!tP$HQ!#J$%!#IC$!#H@$!#GQ$!#Fc$!#EY$}Q1|Q!#CC$!#Bc$!#B'$!#AT$!#A4$2BQ2AQ2HQ2FQ2JQ2LQ!#<?,2OQ2PQ2QQ2RQ2SQ2TQ2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q!#9P&Q2cQ2eQ2iQ2jQ2kQ2mQ!#9]%1Q1OO1S3AO2S3BQ!#9Z'3A!#9Z+8Q19!s7$S3C!#9e13D!#9$%!#9P$3A!#9P+!#9J%3E!#9J/!sh0!sF$FQ2nQ2pQ2qQ2rQ!#7,%xQ!#6}16:S3G!#4t%!#6s'?LS3H!#54+|Q2}!s%$~Q2z!s=830Q1@!#61%2KO2S3Ig01@0S3JQ35O4Q37O7S3K!sfB5g01@WS3Lg01E]S3M!s|,19O2S3NQ1PO3S3O!sy&O7Q38Q3;!zY$!~^%!~s%6!#>[%2K!#5T%PQ2`Q1H!vF$O2S3Qf!{o%8Q3Qe!s0$!#4c$:!s+$!sw%<!s+$=!s+$>i2Y!#4j%!#3P$Yi2Z!s7&!#3p$!~s%?!s+$@!s+$A!s+$B!s+$C!s+$!}f%E!s+$F!s+$!~3%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!}i%Q!s+$!~P%S!s+$T!s+$!}`%V!s+$WO3!|~+iF!}a$0S8Q1HO1S3RO2S3SQ1HO3Q1C!w,$I!x1$!vZ&f0O2S3TQ2_Q2`f0!v[$!vw,3SO2Q10Q16f0!s3%!v{%O2!#Ge%0!s{'H!s{/Q1IO2S3U!s|%Q1I!s]$S3VQ2_Q3T!sx%Q1If0!sx8!~m~!~mw3BQ3DQ3EQ!}F9@!}I3Q2x!}?-76S3W!}?V1Q!#@S/7O2O3Q3JQ!|`&NQ1LQ1<O1O3!}R+Xg01=AS3YQ2}O1Q!tEX!t<%5O2!t:$!t&,ZQ!s}+!#3]VI!su$6!su&!sjY6Q3LQ!#3>'!sj;!#4PC1!ss'5!vo&!#48+!s$$8O8!#4@:!#B|,!|B&17O2Q1>!|T&5f1!|l/1Gf2!#4j%[!s>%2`Q3[!}:+3P!|8&3[!sM$!|90!#9@+!#Cy0fTfUO!#4]$8!sk$!}<$!}1&!sw'1I!sw3!#5wG!s+$Y!s+$!#5a~!#5a]Q3Sf0O6Q3?f1O6g02jf!#?g$Q3SO3S3\eQ3\g02lES3]g02l`S3^p,4segsQ1Ap,3Mr0g02nD!sZ$RO2O4S3_Q!sK8oa!sK/`Q3]Q3\Q1@Q2G!#6[%1O2S3a!x|&2Q1[f1O!s:$bQ3SO2S3c!#JQ&31>S3d!t3&!t0'0U=S3eQ1P!xs$?f3O2O2f2O4Q3:!#O9&!s+%i2[1m!xw$[i2\1d!s1$\f0!#8B/!th%3aQ!tE'Q!t@2Q!t;'f4!t:>!t5%!t0%!#8S5!t4+10Q3bf3!#M,&!t;<Q1If3O2S3fO2S3g!tBL!t60!{6$g032>!t3&f2!t5'g!tm&3f!}P0[f3O1!{j&!#9p~!#9p<IfC!#[0&Q1[fC!y1%h!#:1~!#:1'!#_v%mbS3iQ2vg013fS3jg00oZS3k!#SZ$1kS3l!sR$lO2S3mQ!s?$Q!s:&!#fR$O2!s6'kO2S3nO3S3oO3g014RS3pO2!#;E&O3!#Ui->S3q!u2$wQ1@f2O2S3rf1!s5&!x|$sO4!#;m&Q!#;h]!#Uj$!#o>%2S3t!s9'3!s9+u!#87%!#FD&Q!#;hA3X!sH+!tPG!#9G'tO3S3vQ!t>+!#9O'!#9ICi2]4__x!zf%]i2^4__x3!s4$^!x=+!{A&1f2O!#9M$!s7'!#9|+S3w!#8P&6Q3[f3O2f4!{j+!#9I2!s+$]!s+$^!|@%UO1fV!#9^%SfZO!ts%8!sz,1IfUO2S3xQ1[fT!|n+!#9T:!#9N5i2_!#HB%!u~%_i2`2z!sa%`i2a2H!s2%ai2b5cstr!#VN$b!s+$!#9z~!#9zL!#S<%gO2S3yg033[S3zQ3f!#3f~!#3f<!#3W~!#3W1Q3iQ2vQ3j!#3/3!s%%lO1S3{O1S3|!y1%!sL-3|O2S3}!s:'mQ!#3Q$~O3O3Q3pO2!t'93{O2S40Q3o!sM'!#3u'!#3w+Q!#3r$3rf!s1+!s+%sf3Q!#Rz%O4!s2/!#4&b!#FN$!#3o'MO1O2S41!#GU&42Q!#HT_!#3Y$tQ41!#4iQ!u+Gt!tt+3!#5`M!sH;!#J7gv!uU'!sSAv!#Ix/!#6W$S44O8!#6`D!#6X$!#6P52K!#6N$!#CI$!#@]$!#6Z%2K!s5%!sA$3!#Ib34!#Ib/6Q1Gf5!sb$f6O2S45!#[l$45!#HT%!#6~1!s+5!#78CAfSfTfZf[O!#5j$8!#Tw,x!t<%3x!t<&!#78M!s+$_!s+$`!s+$a!s+$!#6p~!#6pQO2S46O6!#Cn0rQ1PO1S47!u|%f1!#7>$f0O2S48!wC&8!#;g%[f4!#cR$O2Q2oQ1?g02WES49!$$2$4:g035:!#F>/f!}2$Y!sG&;O3O1S4<!wt-!#ks$0Q!tP'!#;f%4O2S4=Q!tQ0Q4=!#Eg'!tR$1CQ4:g02Z:S4>Q1tQ3eQ1sQ2KO2O2S4?Q4:!tv%Q4:Q!tt$Q4:f0Q!sS$f0O2Q49g0367!sm$376!#L,'!uz$!t1$1!#A7$3Q39!sL%8:f0O1g039<g03:C!s4&;B!$1a'!{V$2Ng03;`f0O1!t~$1O2Q4;n010!s#$20000Q4;i2c3segn10112100021012c00i2d1b!s=2d01Q!vb%i2e1o!vX$e!uU'?!sA$S4@g01gc!s9'!un&p-0f0Q2gg01D]S4A!t#%e!t#%!s#$i2f1e!sx$fQ2sQ4;f0O6Q4Ag026CQ4Af0O!#oP%!sK$;Q2oQ4@O1e!xV+1g03<^S4Bf1!#=Z~!#=Z8E!#JB-E!w4$!#i9e!#=Z<1!#=]340Q3~!#<t:}!#<i8S4C!#<l2!s+%!#<P$f2Q!#Iv-4O2f4!#<l-!#=?4!sE-!sQ1!#=?B!#9mW!#I&&41O3S4D!#;^/!saBtQ3L!sg&4D!#KF,:!#>B$E!#_w'!#=Db!t1%1Q4E!#>CQ!#?d-!#_OY!v,S3!#=&/!#<{Ni2g4__x4!s4$gQ!ze/!#6T'3<f2O2S4F!#_F$`f1Q16Q4F!#Wk$!#=9+f4!#=T0!#=8+1Gf3!#_q$4G!s=%`!#XR&!#<zF!s+$g!#=$,!#6,%R!$D7&fQfSfTO!#{3$!#=-&1I!sM&QO2S4H!#8^%H!$G#&!#=;N!#=/~!#=/_O6Q4<ei2h2H!$7z$h!s+$1Q3yQ46O6O6i2i3Hdm!s=$ii2j2Hd!s2$j!s+$[!s+$\Q3Sf1!#`f$2O6O4Q3_e!#_V,_Q3T!#n~%S!#;h$I!#93$!#\Y23?f!#<Q$1Q4?!#\Q&i2k1i!x1$k!#^p4!sp:f2!so6!sj%!#>5%!#^R2!tr+!s_%!tn91If1O2S4JO2S4K!t'>!uk01H!sx$4BQ4K!tF&4J!|0-!#pw$2`!$+E'!#p{~!#p{~!#:W=!#pr1!#OX-!#8z&S4L!#8{Y43!#5<G!#7#&O7S4M!#6bf!#LfO!#6b-!#6^F!zW-a!#63%!y^$S4N!#5l+!s;%S4OQ16Q4O!#6f$P!#4Y%P!{1%!#5l4f0fQ!#5O%P!#nK-!#5K%!{N$PO2S4Q!sp&Q!#5KD!#nH4!#n<~!#n<X!#[@$4KO2Q3z!}:$!#zj~!#zj~!#zj;@Q!#C`,!|_E!{n-44!zVP4NQ!#c4%5f2!#SQ1!#=;$S4R!yU&R!#SJ>!zT/S!zT&RfWfX!#cE'!#TT/IfRO2S4S!t%&S!#S7A!#uw~!#uwuO2O6O2i2l2Hi!w5$l!s+$k!#<O4`eO4i2m3Hfl!sa$mi2n2H!s2%ni2o3Hs!$?C$oi2p2H!$0:$pi2q1!u5%qo").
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
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    apply (kword_stack e_sp0 8 (e_str0 RZ) (sp + nat_to_word (8 + 8 * 0))%bv).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold usp in *; lia.
    - pose proof (read_argv_ptr_k segs inp mbase ph entryw sp rdraw 0) as RW.
      assert (Hv : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0
                   = edenot E0 (e_str0 RZ)).
      { apply bv_eq. rewrite cat_argv0_eq. pose proof u_e_str0 as U. unfold uE in U. rewrite U. reflexivity. }
      rewrite <- Hv. apply RW; [exact Hav0|]. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
  Qed.

  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 (e_argv1w RZ)).
  Proof using Hfit Hlau Hlaunch Hsp Hva Hve RESX bsb hid0.
    unfold kw_argv1.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev. pose proof bsb_ge.
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva Hav0). lia. }
    assert (Hw1 : edenot E0 (e_argv1w RZ) = if (1 <? argc) then edenot E0 (e_str1 RZ) else Z_to_bv 64 0).
    { unfold e_argv1w. cbn [edenot]. destruct uE0 as (_ & _ & U3 & _). unfold uE in U3. cbn [edenot] in U3.
      apply bv_eq. rewrite u_mul64, u_sltu64, u64_lit, U3 by lia.
      pose proof (u64_range (edenot E0 (e_str1 RZ))).
      destruct (1 <? argc); [rewrite Z.mul_1_l, Z.mod_small by lia; reflexivity | rewrite u64_lit by lia; reflexivity]. }
    apply (kword_stack e_sp0 16 (e_argv1w RZ) (sp + nat_to_word (8 + 8 * 1))%bv).
    - pose proof u_e_sp0 as U. unfold uE in U. rewrite U. rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold usp in *; lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold usp in *; lia.
    - rewrite Hw1. destruct (1 <? argc) eqn:Hc.
      + apply Z.ltb_lt in Hc. assert (Hav1 : (1 < length argv)%nat) by (unfold argc in Hc; lia).
        pose proof (read_argv_ptr_k segs inp mbase ph entryw sp rdraw 1) as RW.
        assert (Hv : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 1
                     = edenot E0 (e_str1 RZ)).
        { apply bv_eq.
          pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum. pose proof RZ_range.
          assert (TF : forall l : list (list byte), (0 < length l)%nat ->
                        Z.of_nat (total_arg_bytes_nat (firstn 1 l)) = Z.of_nat (length (nth 0 l [])) + 1)
            by (intros [|x t] Hl; [cbn in Hl; lia|]; change (firstn 1 (x :: t)) with [x]; cbn -[Z.of_nat Z.add]; lia).
          pose proof (TF argv Hav0) as TF0.
          pose proof u_e_str1 as U. unfold uE in U.
          rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 1 Hav1).
          rewrite (cat_string_base_offset Sv48 inp mbase sp brk0 rdraw Hlau).
          change (kb_rseq (in_kernel inp)) with rseq. change (in_execfn inp) with efn.
          change (in_argv inp) with argv. change (in_envp inp) with envp.
          rewrite U. unfold STR0, CHEAD, W, usp, L0, rseq, top, execfn, cat_string_off in *.
          rewrite nat_to_word_add_merge, word_add_nat, u64_lit by lia. lia. }
        rewrite <- Hv. apply RW; [exact Hav1|]. fold bsb. pose proof bsb_nw. unfold usp in *. lia.
      + apply Z.ltb_ge in Hc. assert (Hav1 : length argv = 1%nat) by (unfold argc in Hc; pose proof Hav0; lia).
        pose proof (read_argv_null segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as RW.
        rewrite inp_argv in RW. rewrite Hav1 in RW.
        exact RW.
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&:dp%1p%2p%3p%4p%5p%6p%7p%8p'2g00MaS10g00J9S11g002iS12g002DS13g003NS14O1O1O1S15O1S16g03>;S17Q15f0g03>hS18Q15g0099S19g00kmS1:O3S1;O3S1<g01BRS1=g00V@S1>Q1=f0O2S1?g007aS1@Q1=Q!sx%1Q1;O3f0O3!s:$!s@-3!s@-@Q10Q11Q13!s%4!t|+A!s,%B!s,%CO1S1Dg03?KS1Eg03@^S1Ff4O2S1Gg00OXS1Hg00<cS1IQ1=g01iYS1Jf1g00S8S1KQ19O1g00]IS1LQ1Jg03B4S1Mf4O1g03CMS1NQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!uR02!uR$S1Og01C2S1PO3g03DhS1QQ10f0O1Q10f1!tN$:nS1R!uy%f2O1f1!v1&g008;S1Sg00IOS1Tf3f2O2Q!s/$1O2O3S1UpB1000!sc$SQ1Tf2f1!sI%2f!tr$!s}&3O1!sA$3!sV%S1VQ1U!sB&4O1!t$$!sB&g03EFf2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1WQ!ua3Q1V!vJ$1!s+$2!s+$3S1Xf0Q15f4Q1;Q1>Q1Sg022mg023mQ1TQ1Cp,5mbaseO2S1Yg01^l!s>'2spO2S1Zg024JO2S1[O2S1\O1S1]O2!v4%p,4VTOPQ1]O3S1^eS1_Q1^!t8'05MS1`Q1`p,3uspp,5CHEADO2p,1WO2S1a!sn-STR0Q1aO3S1beS1cQ1b!sn+VZS1dg00W:p,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1eO1S1f!t2,1WQ1fO3S1geS1hQ1g!t/%Q!t&$X<!sp;3S1iO1S1j!t|-LSTRQ1jO3S1keS1lQ1k!ss/YD!tw+!sz/O3S1mO1S1n!sq,!v2%Q1!t6$oeS1pQ1o!sr/ZHS1qg00Zk!ss22S1rg00[kS1sQ1sg00\JS1t!}x%uO2S1vO1S1w!uw-GQ1wO3S1xeS1yQ1x!t6/\iS1z!#30&!~m&{Q1Lg00]eS1|Q1{O1S1}Q1sQ1tO1!t\&g00^ES1~!sE%20O4O2S21O1S22!tH,2L1Q22O3S23eS24Q23!tI+Q1zQ!t7$Q1}Q1t!s}&Q!sp'5O1S26!sp/0Q26O3S27eS28Q27!sp1}!v=,29O1S2:!w}-envcQ2:O3S2;eS2<Q2;!sd5argvO2S2=O1S2>!sd-argcQ2>O3S2?eS2@Q2?!sd'!|A%3to!tF$A!s[-utopQ2AO3S2BeS2CQ2B!s['Z!sM,3uspQ1ZO3S2DeS2EQ2D!{d+^eS2F!yf&O1!v$-RZQ!s?/3S2GeS2HQ2Gg00`=S2I!xQ$!xj'g008YS2J!ub$rO1S2Kg001fS2L!#8Z+S2MO2S2NO3S2Og00`dS2P!t|$S!sp%O1Q1Sf0i241xpB0124!s>-!u#%aI!s9%!#5=$O1i251y!sR$5!sX%p,1G!zL%>!tj&O2Q1w!t#$!sz&2NO1g00agS2Qg00bLS2R!tU'!wt%d!sU/!s`/R!xA+f0O1O2!sI'vQ2Ng00bkQ2R!s%&!sw,q!sz'dQ2Jg00cQQ1rQ2K!sr&2KO2Q1uQ2M!s7'!vE$SOBO<O<f7O4S2TQ!vP$d4S2UQ!{h%Vg001JS2WQ19Q22O2S2Xg00dYS2Yp,3apcO1Q!sD$g00e<!s9'O2S2ZQ2UQ1eO1S2[!sI%Q1fO2S2\Q2UQ!{}%]!s?&26O2S2^!sX$iO1S2_!sX'jO2S2`!s?$mO1S2a!s?'nO2S2b!sq$!{N$c!sq'>O2S2d!s?$!|M$e!s?':O2S2f!sq$!yS$g!s?'KO2S2hg025GQ1YQ1[O2S2ig025iQ1Rg00gdS2j!sA'!y1%Q1\Q1YO3O2Q1R!so$[Q1Y!sD0[O3O!vP$k!s5$Sg00eZQ2KQ2Mf2O3S2l!tO'MO2!s1'NO2S2m!#<w%2ng00i@!sZ%O2S2og00iaS2p!t5&2MQ19O3O1!s6'KQ1`g00UcQ2Mg00@j!sb'O2!t&$!#=z'2qg00j:!sE%Q1>g00jag00kGO2Q2j!te'eO3S2r!uY$mQ2jQ2N!st&S2sQ1:g00lI!tm,teS2uQ2t!|W+mbg00nBS2vg013fg00oZ!s@$10C!s-&l!s-%1M!}v%2g011kS2w!sj$!#7O$O2O3Q!s8&tO2O3g014RO2Q1~Q2vO1O3Q1|!s0$g015>S2x!sz%5\S2yQ1Sf2O2f1g016:S2z!~I$O4g016XS2{!s5$g0176S2|g017ZS2}!s;'8ES2~g018dS30Q30g019DS31g03EjQ!sN&Q2~Q!sD':HS32!s?63FNS33g01:lS34!tm%=cS35!uK$4!um$<:S36Q!s9&!#4}%2O4S37g01<aS38O7g03Fn!t-4Q33O5O6g01=AS39Q30O1Q!tV6Q31Q37Q38O7O8g01A>!sI+31O2S3:g01A`f0f2Q1>Q1=Q1P!{9&=g01CRf0!#E;$PO3dg01D!#4U$9f1O3O4S3;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#DO$9i2:4__x!#5E$:!#5-&!tJ%3GRf0!#F<$P!#F6%Sf1!#En+pB1129!s+$:f0Q1TQ15Q1;O2S3<!s4%fRO2fOO3i2;7__arith!tS$;!}h'!sK$QO2Q3<O3ei2<2H1!sH$<i2=2H0!s2$=i2>1H!s1$>i2?6__sat9!s6$?i2@2z8!s2$@i2A2H!s2%Ai2B5cstr7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!tv%Hi2I!s5$!ty%Ii2J4cstr!s4$Ji2K6heq_G!sD%Ki2L!s6$RZ!s6$Li2M7heq_us!wr%Mi2N8!s7$to!s8%Ni2O!s8$argc!s8$Oi2P!s8$env!s8%Pi2Q!s}$L!t5%Qi2R!s6%!tr%Ri2S5!tU$!s5$Si2T9heq_CHEAD!s9$Ti2U!sz$LSTR!s8$Ui2V!sZ$W!s5$Vi2W!sG$STR!t3%Wi2X!s8$VTOP!s8$XO!v^%>!xK$6f3Q18!y$$9Q1:g03GoS3=!s7%O2dO3O3g00MCS3>Q16Q1;!s+$!#No$<!z0,DQ1EQ1F!zE%HQ1I!#Of'2S3?!zI$120i2Y1r!{&$Y!sj'7!zL%Q1;O3!su&>Q1DQ3?!#=s%0f4!{E$!y9%>!s:%!sd'Og03HRS3@O3Q3>Q1J!s<$Jg03I2S3AQ1Mf3O1Q1uO2g00KlS3B!tg'!#QM0!sa$!u>%G!u7%!#Om$i2Z1e!tB$Zg03IRf3O1g02>cS3C!t++s!s%|uO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO2Q!v{%4!v{&!w=$?!w\&!sA%5!sA&!#Wg0!sB%7!sB0!yU-8O2S3b!yX'=Q1Jf1Q!wz;!wf%[2H!#Rp$[!#VH'!t3%6!t3&S3c!yo%!#DE%R!sL+f1f0O2S3d!{-+2R!#UD$S3e!#>K%3f!s>&1f0O3S3g!sd,2f!{D$h!sd$S3i!#VQ%3i!sX&3f2O3S3j!#Uu'K7!t@%f1!#Us8\1m!z%$\!#Ua$!u#&3f!uU$\!#UM$f0Q1Mf8!uR$!tx%k!t=%!s=,O3S3l!{u$Dp,2sp!v}$!w'-:!w?%i2]1b!t8$]g01gcS3mQ16g00U=S3n!}M$dQ1Mf9O1!}}%o!~Y'6f0!#3;%2MQ1:O3S3pO3!~6&3>!t[$u!s+$@Q16Q!ss'!#I$$S3qQ!sU+3Q1WQ!#Wo%!sN+!{]$O2S3rQ3p!#NC,5Q3pO2O2!#4o+!tk$f0O6f9g03KZS3s!t}$!tu'9!tu/Q!#5,$2M!#5,%!v@$6!t1$!#5$,3@O3S3tQ!~=%1O1Q3!#Wp%!w%%2!w%&!vp03O2!#YJ$!#5>$[i2^3Hlt!s3$^!#5Q$!#5L53p!#5L$!#4l$CQ1MQ3pO1S3u!tB/3u!t>&!x>+!#5o%[!s+$^!#5{%:f0f7f6f1O9!v<'!|S$3BO2g03MCO!#<C$[!#6E,[!{2'cQ!#6@'D!wM$CQ19O2S3v!yR,3bf0!w|&]!|Y4d!sg%2pQ3eO1!|I'w!s7$gO!}N+h!v}&x!|9'x!sH$j!sY'g03Nc!|2?!tM$!#Pw%!|,'w!w#$5!s+$4Q3k!sy$lO1Q!{6$Q!zu,!wt'!~R$yQ3v!zr/!yD%6Q3t!s:%f!s`$!yf0!w~+o!w~-1Mf:O1!v/'!sL/q!xL0f!y_&!#Kf$2Rf2!xE$!v:&!ti&!|9,3O1O2O2!ts&1!w~$!yc,f0!t91!|G+t!|G%z!yo2t!tJ1Q1t!tK'3m!sm$P!s+$=p-0f0g00h@g01D]S3{n0112]!#6p&!#;O$!|Z$@f2O6Q3{g026CS3|!u='8!yS%g03OG!y^'O3S3}Q3}O3f0O2!#?d,!um+z!ua&d!{@5!vv4!uc+sf0!#4I$!ud,S3~!ug$s!}p+S40!un-s!}v+O1S4!w}$3~Q40Q4!wN9Q1s!wQ$!wS@3!tn;!wV%1O2S42!wX2!sB%!w]3!s<&!y/'!}E%}O2S4!#3v/Q42!vNX!vQ+S44!vV245!te'!vY$O1S46!v^&7!to1!va$O1S48!vf+9Q2RQ45Q47Q49!vf;!vi+S4:!vnPr!vY2!#5t$S4;!tf-!#5z$S4<O1S4=Q!zM,!tT%r!t;&Q!#i9%!#hO$!#gL$!#f]$!#eo$yQ1xQ!#cH$!#b\$!#a|$!#aD$!#`m$!#`M$2HQ2GQ2TQ2OQ2IQ4=Q!#Vv-2MO3S4>O1S4?g03P:S4@Q4<Q4>Q2PQ!#]1%@Q2RO1!v:$!#_I%2RQ2Rg03Pc!sq&1d!#ll$!#<$$3Q3gg03Q@!#5w$!#4k%!#5c%S4A!#]Y%2S!s/+O<O3f>O4Q4?!tt$;Q2j!s@$LQ1BO1S4BO2S4C!tc,3CQ1dQ2jg02J9S4D!sy,3aQ4!#cb&!s]%EO<f@O4Q4CQ2VQ2XQ!#^4-ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ!#[M&Q2lQ2nQ2oQ2qQ2rQ2sQ2uQ2tp-0!#Ww&!#Wu&Q!#WT%Q!#WM%Q2|!#U&6g019dS4F!#UF8!#U]9!#W'%;WS4GQ!#aF&4HQ36Q4HO4!#U{$6Q!#VL%g01b`S4I!sr7f2O6O8Q3:Q3;pB212!#<s$!#L:$8i2_4__p!#U:$_p-0Q4>Q3{!#;R$f1!#Tm,_f0Q3{fA!#6<%;Q3{e!s0$<!s+$=!#=k&212?!s+$@!s+$A!s+$B!s+$C!s+$!#PW$E!s+$F!s+$!#P|$!#Tf$I!s+$Ji2`4Hlt!#PP$`!t0-K!s+$L!s+$M!s+$N!s+$O!s+$!#Pn$Q!s+$!#QU$S!s+$T!s+$U!s+$V!s+$!#Qd$X!#@W6!#4m>44O1S4J!#4i2K!#4i%46O1S4L!~}&M!#4e/48O1S4N!#4a'OQ2RQ4KQ4MQ4O!#4a;4:O1S4P!#8MW3D!#8H$Q!#4m03D!#8C13D!#8>&!#832Q!#83X4JO1S4R!vD3S!vD'LO1S4T!vD&U!vD1NO1S4V!vD+W!vD$SQ4UQ4W!vD=PO1S4X!vDYE!vD%Y!vD2E!vD3E!vD;Y!vDZRO1S4Z!vD3[!vD'TO1S4\!vD&]!vD1VO1S4^!vD+_!vD$[Q4]Q4_!vD=XO1S4`!vDYF!vD%a!vD2F!vD3F!vD;a!vDZZO1S4b!vD3c!vD'\O1S4d!vD&e!vD1^O1S4f!vD+g!vD$cQ4eQ4g!vD=`O1S4h!vDYG!vD%i!vD2G!vD3G!vD;i!vDZbO1S4j!vD3k!vD'dO1S4l!vD&m!vD1fO1S4n!vD+o!vD$kQ4mQ4o!vD=hO1S4p!vDYH!vD%!#Ke0Q3H!vD3H!vD;q!vDZjO1S4r!vD3s!vD'lO1S4!#Kp$S4u!vD1nO1S4v!vD+w!vD$sQ4uQ4w!vD=pO1S4x!vDYI!vD%y!vD2I!vD3I!vD;y!vDZrO1S4z!vD3{!vD'tO1S4|!vD&}!vD1vO1S4~!vD'5!t6$4{Q4}Q50!vD=xO1S5!#LQX3J!vD$5!#LL13J!vD3J!vD:5!#L7Y4zO1S53!vD254!vD'|O1S55!vD%56!vD1~O1S57!vD+8Q2RQ54Q56Q58!vD<51O1S59!vDYK!vD%:!vD2K!vD3K!vD;:!vDY5!uW$;!vD3<!vD&55O1S5=!vD&>!vD057O1S5?!vD+!s>$5<Q5>Q5@!vD=9O1S5A!vDYL!vD%B!vD2L!vD3L!vD;B!vDZ;O1S5C!vD3D!vD'=O1S5!#?v$S5F!vD1?O1S5!#9E&S5H!vD$DQ5FQ5H!vD=AO1S5I!vDYM!vD%J!vD2M!vD3M!vD;J!vDZCO1S5K!vD3L!vD'EO1S5!tT%S5N!vD1GO1S5O!vD+P!vD$LQ5NQ5P!vD=IO1S5Q!vDYN!vD%R!vD2N!vD3N!vD;R!vDZKO1S5S!vD3T!vD'MO1S5U!vD&V!vD1OO1S5W!vD+X!vD$TQ5VQ5X!vD=QO1S5Y!vDYO!vD%Z!vD2O!vD3O!vD;Z!vDZSO1S5[!vD3\!vD'UO1S5]!vD&^!vD1WO1S5_!vD+`!vD$\Q5^Q5`!vD=YO1S5a!vDYP!vD%b!vD2P!vD3P!vD;b!vDZ[O1S5c!vD3d!vD']O1S5e!vD&f!vD1_O1S5g!vD+h!vD$dQ5fQ5h!vD=aO1S5i!vDY!}_$S5j!vD2Q!vD3Q!vD;j!vDZcO1S5k!vD3l!vD'eO1S5m!vD&n!vD1gO1S5o!vD+p!vD$lQ5nQ5p!vD=iO1S5q!vDYR!vD%!#cY13R!vD3R!vD;r!vDZkO1S5s!vD3t!vD'mO1S5!#e/%5v!vD1oO1S5w!vD+x!vD$tQ5vQ5x!vD=qO1S5y!vDYS!vD%!#o+13S!vD3S!vD;!#meXQ5sO1S5{!vD3|!vD'uO1S5}!vD&~!vD1wO1S60!vD'61!vD$|Q5~Q6!#mq;Q5yO1S62!vDYT!vD$63!vD2T!vD3T!vD:63!vDZ{O1S6!#mW26!#mW&5}O1S6!#mS%6!#mS060O1S6!#mO'69Q2RQ65Q67Q6!#mO<62O1S6:!vDYU!vD%;!vD2U!vD3U!vD;;!vDY64O1S6<!vD3=!vD&66O1S6>!vD&?!vD18O1S6@!vD+A!vD$=Q6?Q6A!vD=:O1S6B!vDYV!vD%C!vD2V!vD3V!vD;C!vDZ<O1S6D!vD3E!vD'>O1S6!#]|$S6G!vD1@O1S6!#WK&S6I!vD$EQ6GQ6I!vD=BO1S6J!vDYW!vD%K!vD2W!vD3W!vD;K!vDZDO1S6L!vD3M!vD'FO1S6!#FZ$S6O!vD1HO1S6!#@%&S6Q!vD$MQ6OQ6Q!vD=JO1S6R!vDYX!vD%S!vD2X!vD3X!vD;S!vDZLO1S6T!vD3U!vD'NO1S6!{8%S6W!vD1PO1S6!t_'S6Y!vD$UQ6WQ6Y!vD=RO1S6Z!vDYY!vD%[!vD2Y!vD3Y!vD;[!vDZTO1S6\!vD3]!vD'VO1S6^!vD&_!vD1XO1S6`!vD+a!vD$]Q6_Q6a!vD=ZO1S6b!vDY!v{$S6c!vD2Z!vD3Z!vD;c!vDZ\O1S6d!vD3e!vD'^O1S6f!vD&g!vD1`O1S6h!vD+i!vD$eQ6gQ6i!vD=bO1S6j!vDY[!vD%k!vD2[!vD3[!vD;k!vDZdO1S6l!vD3m!vD'fO1S6n!vD&o!vD1hO1S6p!vD+q!vD$mQ6oQ6q!vD=jO1S6r!vDY!{Z$S6s!vD2\!vD3\!vD;s!vDZlO1S6t!vD3u!vD'nO1S6v!vD&w!vD1pO1S6x!vD+y!vD$uQ6wQ6y!vD=rO1S6z!vDY]!vD%{!vD2]!vD3]!vD;{!vDZtO1S6|!vD3}!vD'vO1S6~!vD%7!$79/Q6xO1S7!$7='72!vD$}Q70Q72!vD=zO1S73!vDY^!vD$74!vD2^!vD3^!vD:74!vDZ|O1S75!vD276!vD'~O1S77!vD&8!vD071O1S79!vD+:Q2RQ76Q78Q7:!vD<7!sR$;!vDY_!vD%<!vD2_!vD3_!vD;<!vDY75O1S7=!vD3>!vD&77O1S7?!vD&@!vD19O1S7A!vD+B!vD$>Q7@Q7B!vD=;O1S7C!vDY`!vD%D!vD2`!vD3`!vD;D!vDZ=!$A42!v>'?!$?@67A!$?@+!$;f2!s|/C!$@}/!$;xz!th/!s%~sf!${3$7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7c!wW$S7dO1!v0&1SQ1`!s%~1`Q1dfAO1Q2L!$je%!s0~!s0~!s0~!s0JM!#3h$eQ4@Q7!$CL%!x-%f0!sN,!}~$4S7fQ!s%~f!xC&O1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87!vS$!$G&?4AQ7cQ87Q2QQ!$}]/s!sL$dQ7fg03QcS88Q7bQ86!sO>Q88Q7aQ85!sJC`Q84!sJC_Q83!sJC^Q82!sJC]Q81!sJC\Q80!sJC[Q7~!sJCZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJB!#>T$Q7g!sNAfA!#;q&!%39'!$/@$<!s$a!$TM47eQ2I!#CC%!s%~sf!%I8$89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8!#e]&j!#@`T!s%SdfB!#A8~!#A8~!#A8~!#A8Q4BO2S8X!$\,4Q4DQ8WQ!#@UU!s%P!x5%O1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO!#>$B8VQ8!#:hB8UQ8!#:hB8TQ8!#:hB8SQ8!#:hB8RQ8!#:hB8QQ8!#:hB8PQ8!#:hB8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:dAQ8EQ8f!sJCDQ8e!sJCCQ8d!sJCBQ8c!sJCAQ8b!sJC@Q8a!sJC?Q8`!sJC>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJB!#=a$Q8Y!sNAfB!#;1&!#@P'!$#F$<!s$a!$l|%!$lq'8X!$lqPUfIO!%LI%Q1dfI!#9N$!$m/[S!$m24x!sZ$!s+%!$m>$f1!s6EyQ1Sf1O2O4O4O4f!$mz'O4!$m|A!$m`?Q!$m[$19O2g01@0!%E],2!s%'4O1!s$&2S8x!$my%!$mw&!tCWg01>FS8yQ1SQ!s+~!s+~!s+$x!v[&!#?['S8zO3Q!s'~!s'bS8{g01@W!u-&4BO2!x<J!$tRUQ8{!$tB9Q!$t=93O6O8O8!$tA<pB0129!s+$_!|k&!}^$f0O!#Hi~!#Hi&f!#Hd~!#Hd~!#Hd~!#HdT!#gp~!#gp+f!v'~!v'j!s0~!s0iMO3!$~0+4!$~0'!s+/!%T'&!$~B$Q1dfTO1f:fAfBO!%R8$!$~M9i2a7__sat1!$}`$ai2b2z!%=u$bi2c2H!s2%ci2d5cstr!%S[$d!s+$!$~sS!s+$!$~k~!$~k5!s+$3f0O1n0112301020111123!%vG&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%jM$212!s+%0f9!%Ob'!s7$!%S=%Q3?g01JZQ1I!%LH$6!t8%!sz$!%M=$101f0O1!s\-]!s+$^Q1LQ1J!%ak'!&58,g03RG!s?&!t@%0120!sz&1!sz2!#>J$]!$1w%3y!%U>$g03ShQ1Nf0O2O2O3!%c:$Yg03UC!t{$NQ1FO3eo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#02Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g03jdg00:nS10g007aS11g02WES12g00MaS13g00J9S14g002DS15Q!s%1g003NS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g03lDS1?g03m;S1@O1g01=AS1AQ!sH%BO3S1CQ10Q11g00]eS1Dg01k4S1EQ1=g03nUO2O1S1Fg03oMQ!sj%40AS1GO3S1H!sb%Q1>g041`S1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg042Tg043NS1!t#%O1S1Ng044ES1OQ1Kg044bS1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg045`Q!sn-Sg00^ES1TQ!t=%UO3S1V!sV/6V!sV/WQ!sI%X!sI/7PS1Y!uG&!sD$Z!uG-!v_$[g048HS1\!sL&T!s>&]O3S1^!vw+8;S1_g049H!tB/`p,3limO3S1a!t#'=g04:?!sL/bp,4brk0O3S1c!sM/;4!sM/d!sM-e!sM0o!sM/fp,5mbaseO3S1g!sK$_g04<jS1h!xL&099S1iO3S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!tO$CQ1ug04>C!x/&p,1Ag04?bS1vg03`RS1wg04A7S1xg04BPS1yp,2fsg00<cS1zp,3cs0g03@^S1{g04CiS1|Q1@O<S1}f!t1&!t:$HQ1tQ!s:%!s1%0Q1JQ1s!s:&!s1%0Q1RQ1r!s:&!s1%0Q1VQ1q!s:&!s1%0Q1XQ1p!s:&!s1%0Q1ZQ1o!s:&!s1%0Q1^Q1n!s:&!s1%0Q1aQ1m!s:&!s1%0Q1cQ1l!s:&!s1%0Q1eQ1k!s:&!s1%0Q1gQ1j!s:&gQ1jg03Ve!v]-p,2php,3IMGO4!sW$0g001JS1~Q1ig03X;S20p,1AO1O2S21Q1~Q!s7'g03YSS22!sE,3O2S2!sn%~Q!s?'g005jS25g001fS26Q15Q!#3|%27Q26Q1:O1S28O2S29O2S2:!z,'_g008YS2;!tA+Q!se&!s%2;O1S2<O1S2=!s~%>!s,%?O1S2@O2S2AQ!zA$2B!t#%Q2;!tn+Q!sH%C!sH&DO2S2EO2S2F!z6%24Q2F!vb%!s1&0Q2:Q2E!s:&!s1%0Q2BQ2D!s:&BQ2Dg04EB!vr%!v,2IOS2GQ1<!|q'2S2HO2!sK$Hg005MS2I!sV-4F_O2O2O2S2J!u5-H!u/&K!u/&L!t}&JQ2L!tU&JQ2Lg01o9!t8'1!t[&1iQ2HO2S2Mg00gdS2N!sv$5Q!wX&!vo$OO2S2PO2S2Q!t%&MQ2Q!t%&MQ2Qg04H9!sx%g03Zkg03\Ap,1AQ!|z'O3S2RO1S2SQ2Ig03]_S2Tg01^lS2U!wH-!yy-VO1S2WQ2Tg03_9S2X!s=%YO2S2Z!vB$YQ1wO2S2[!td&ZQ2[!td&ZQ2[g04IX!{J-Q1vQ1wQ1xQ!~m&!tl+Q1{Q!~^$g04K7g03UCQ1zg04LWg04N2S2\!u=&1O1Q1{O3eg00V@S2]Q1Dg04OHS2^!#7N$2^O1O2!#7s%2^!w~$PeQ!sh1!sM&3eg04R?g04S]!tw&!tF%U?!u#%y!tq-@Q1|O6g04VY!sq+4eg00MCS2_Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2]!sJ%O2S2`Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g04Wm!tU%YK!t8'Q1@O3eQ2]g04ZaS2a!v_$!u^%2ag04[O!sv$!s=%3eQ!t`1g01BRS2bg03HRS2cQ2cO3S2d!t{&!#=n$pB1000!t|'dQ2`pB0000Q!#>;%fqO6!t>$bg04\B!ti+2cO3Q1J!se%!tH%LQ1Q!#<Y$]\S2e!s7$L!#3T&Lf1Q1OQ1KQ!#>A,f!za$fO3Q10g04^6S2g!#>i$^WS2h!zU%!sK%i!sI%`<S2jg00\iS2kQ1Kf0!vZ$`VS2l!{+,m!{}'4anS2nf0!y#$cOS2o!sK,pQ!t;$!s%$~g04dkS2q!|7$4eHS2r!~?&sQ2rO2S2tQ2GQ1<g02FLS2u!#A7$f0O3O2S2vO2i212iv!vg$1S2w!u+%x!#3A&yO2i222rx!sG$2O2i231l!s3$3g04f]S2z!#4\,Ug04h;S2{Q26g002iS2|Q!s%A!#7{&}O1S2~O1!s$3S30O2p,4VTOPO2S31Q1~!s5&!uP%!#?2'2S32O2S33O2S34!#5J'!sS+@O2S35!#5N$36O2S37Q10Q34Q36Q!xf4Q1QQ!xQ$2yO2!ut%S38O2S39f!s[$10Q31Q33Q36Q39!yg%f!s:,g04i7S3:!v<-{Q!to%;Q1~Q32g04jSO2S3<O2S3=!#7K+!sA$kOS3>O2S3?!u$&!u5$A!tE$=Q3@Q!tV%=!s7$;Q3<!s:%!tV,!s:&g04lG!#=S>!zV$[kS3BQ3Bg00\JS3C!w@%DQ!z\-3EQ2jQ!sL$!s%UDO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3Q!x}1Rg04m]S3S!th,T!#7z$3EQ3T!v6&EQ3Tg04o5S3U!wC$!#>A7!s%:2|!s/$!zX%3VO1S3WO1S3X!z]5!tf,YQ!}\-3Zg050VS3[Q1LQ38!#JS%g02lES3\!yy,1QO3!wL$!~2$!#3B&!#K&+3]!wj%Q2kQ1K!s>'2S3^!wb0_!yz'n!sI'1!t]0`!t/'w!t%-aO2S3bO2S3cO2Q2]!ta%O2Q3\Q3]Q3c!#5u$g00mbS3dQ1Kg01m2S3e!#3L$g00U=S3fQ1<Q2U!|v+6!w,O!w&&gO1S3hO1S3iO1S3j!w%9kO2S3lO2S3mQ!tE&!t;'2?O1S3nO1S3oO1S3pO2S3qO4S3rQ!u1$Q!u+'!s`'IQ3lQ!sN%sO2S3t!sy,!sn%uO2S3vO4S3w!#N8$3xO3S3yQ1LQ2ii24!vg$!~y$4g0510S3z!x3/Q3rQ3xQ3\Q2NQ1i!#7-+iS3{!tZ'rO3O2S3|!#Kt%!#C-'G!tY$u!sM2}Q2@O2!~o&~!sX03|!sB-4!#Dn2Q3}O2S4!#CP&2s!s7&!#Dn$IQ3}Q!tR$!#CS'!#7F'!{e$43O1S44O1S45O1S46O2S47O2S48O2S49O2S4:O2S4;!y_$g00jag00kGO2S4<!yf$~Q4;!yf$_Q3lQ1_!u0+f0!u//=i251z!vs$5S4>!zT$_g022mg023mQ32Q2U!#8G&2spO2S4?g024JO2S4@O2S4AO1S4B!#B5%_!zU'4BO3S4CeS4DQ4C!s~%Q2IQ2Ip,3uspp,5CHEADO2p,1WO2S4E!si-STR0Q4EO3S4FeS4GQ4F!ti'0VZS4Hg00W:p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4IO1S4J!t2,1WQ4JO3S4KeS4LQ4K!tr&!t&$X<!sp;3S4MO1S4N!t|-LSTRQ4NO3S4OeS4PQ4O!ss/YD!tw+!sz/O3S4QO1S4R!sq,!v2%Q4RO3S4SeS4TQ4S!sr/ZHS4Ug00Zk!ss22S4VQ3DO2S4WO1S4X!u`-GQ4XO3S4YeS4ZQ4Y!sw+Q2kQ13Q14Q18O1S4[O1S4\g00]IS4]Q1DQ4\O1S4^Q3BQ3CO1!tC&Q1T!s@&_O4O2S4`O1S4a!tA,2L1Q4aO3S4beS4cQ4b!tB04\Q4]Q4^Q3C!sx'!sp'dO1S4e!sp/0Q4eO3S4feS4gQ4f!sp1^!uw-hO1S4i!w_-envcQ4!{O$jeS4kQ4j!sd5argvO2S4lO1S4m!sd-argcQ4mO3S4neS4oQ4n!{-'!{v%3to!tF$p!s[-utopQ4!xK$qeS4rQ4q!tA'?O2S4s!sP'3uspQ4?O3S4teS4uQ4t!{I+^eS4v!yK&!#Kx'_p,2RZQ!s?/3S4weS4xQ4wg00`=S4yQ4Y!xf-2;Q4HQ4VO1S4zQ27O2S4{O3S4|g00`dS4}!~y$!~|&O1Q1_f0i261!#EW$6!s>-!th%aI!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%]!tS&O2Q4X!t#$!sz&4{O1g00agg00bLS4~!tR'!w]$4H!sR/!s]/~!x&+f0O1!#DT%6Q4WQ4{g00bkQ4~!s%&!sw,U!sz&4HQ2;g00cQQ4VQ4z!sr'zO2Q3DQ27!xI'7O2S50OBO<O<f7O4S51Q4|Q4yQ3T!#@h%3XO1S52Q4HQ!#AM'1S53O2S54Q4}!tP&2j!uC$~g051QS55Q3RQ5!#>7$_Q52O2!sd+Q53!s='3O2O<S56f?O4S57Q54!tI$E!tI$7!u=$l!tA,8O2S59!tA5Q55!uL&50!sW+Q58!t4'!s^$:O<S5;fAO4S5<Q59g00d4S5=Q!~,$5>!#W&%4aO2S5?g00dYS5@p,3apcO1!sD%g00e<!s9'O2S5AQ5=Q4IO1S5B!sg'JO2S5C!s?$dO1S5D!s?'eO2S5E!s?$MO1S5F!s?'NO2S5G!s?$QO1S5H!s?'RO2S5IQ5=!w@0J!sE&!wI%K!s^$lO1S5L!s^'mO2S5M!s?$hO1S5N!s?'iO2S5OQ5=!vv0P!sw'!vG$Q!s^$VO1S5R!s^'zO2S5Sg025GQ32Q4@O2S5Tg025iS5UQ10Q2N!s?'!|A%Q4AQ32O3O!#?a$~Q4@Q32!sD/4@O3O2O2S5VQ4A!}#%eZS5W!#\6$fkO3S5X!tP&2!t@$Y!s4'KO2S5Z!#KU$S5[g00g<S5\!{?$!u;$]!#AM&!{G$^!s^'8O2!s?'9O2!#U=&!sl%_!sK'!sY$`g00h@S5ag00h\S5b!t&%f1O3!#Ub$i282Ha!}L$8S5cQ5`Q5a!si'!t'/!sF$dQ5W!}>$7f5O3S5eQ5`!v{'{O2S5f!tU'gQ5W!#b;,!un$hQ21Q!ut,AO2S5i!u41jQ5W!#QC/5k!sU%!#R<'!sg,35O2S5l!sg1mQ!v^&OO2S5nQ!vS,O!vS,P!vS3o!un&!v>&O!v>,!v8'p!v81P!v83qQ5WQ32Q3>O2S5r!tq'!yA$!s1%>!s1,?O2S5s!tQ1t!sg$l!ul&u!sQ'lO2S5v!vT-;!sK,wO2S5x!sm1y!w>$!#eW/5z!sb'!#gw'!sv-CO2S5{!sk1|g00i@S5}!t:,~g00iaS6!#Gt'@!#Ec$61O1S6!{v'3lQ2Ig00UcS63Q2@g00@jS64!sn+65O2Q5wO2!#]4&S66g00j:S67!sK%Q4<!wm'@O2eS68O3S69Q10Q5xQ2NQ5w!s@$O2S6:g00kmS6;g00lIS6<!t6,=eS6>Q6=Q5}!v,26?Q!t~+!s@,IQ!u#$Q64!sU3@O2!vD$!u$,AQ67!sL/Q!tr%B!tr${Q2NQ2C!tr+CQ6;Q6<!s|3DeS6EQ6DQ5}!yM+6FQ!v~+3>!v~$O1!s6'2!tr&3>Q64!sY'O2!yc$!ti,GQ67!sC%!vf,3>O2eO3S6H!to$sQ2NQ3?!sf&S6I!to&!tT+JeS6KQ6JQ5}!}A06L!vW+!s>+!vU,!sQ1MO2!}V$!th,NQ67!sJ,!vQ&O!t`$l!t`$5!vQ+P!t`%!sx1QeS6RQ6Q!x?$!#3^/6S!x?-0!x?7!sU/O2Q2A!tg/T!x<$0!x<3U!ti$i!x<$A!ti+V!x<'!tP1WeS6XQ6WQ5}Q!#C:&6Y!x<,27!x<14z!to'7Q64!sY'O2Q4{!ti/ZQ67!sC%Q4<Q5^!x4$[!tg$fQ2NQ4{!s^&S6\!tg&!tL+]eS6^Q6]!vN$!#o8%6_!vH-H!vB1!sI'`O2S6aQ2K!tW/b!vB$H!v<,c!tS$Z!v<$K!v<+d!v<'!ss'eeS6fQ6ep-0p-0Q!#Ch'!s%>3dg00nBS6gg00nnS6hg00oZS6iQ1_g010CS6j!s1&lS6k!s1%1MS6l!#Xx$2S6mg011kS6n!sw$PO2O3Q!sf$Q!s9&MO2S6o!s:1LO2S6pQ!t'$Q6m!s='HO2S6qO3S6rO3O3O3Q6h!s_1QO2!s7'!sb+o!t@3IO2S6s!s4'!#NW$O2S6t!s{%g013fS6u!s['t!sP'CO2S6vO3S6wg014RS6xO2S6y!yD$1TQ6gO1O3S6zQ1D!s3$g015>S6{!sm$!s+3g016:S6|Q1_O1f2!sA'!s6&<g015\S6}Q1_f<O2O4O4f<!sl1!sQ&7Q!sL%9O2S6~!sM%!sA%!s[7!sQ$5O2S70!sO/!t&:<!sW&;O2S71!t&3O4f1!t+63O2S72!sx:8!sK&:O2S73!t|H6O2S74f4!sO,S75!tX3S76g016XS77!s<$g0176S78g017ZS79!s;'8ES7:g018dS7;Q7;g019DS7<Q78Q!sL&Q7:Q!sB$Q7<g019d!s?::HS7=!sB;lS7>!xT%;WS7?Q1_!}>%7@g01<:S7AQ!s<%1iO2S7BO4g01<aS7CO7O6S7DQ1AQ7;O1Q!t29Q!t,'=cS7E!so$!#c$$7O1S7F!{8$7GQ7Ag01>FS7H!sT%>iS7IQ1_Q7@Q!s]+!#bq%}O1S7JO1O1!}\$!sE%3XO2S7KO3O4Q!tj$8S7L!tj,!vS;?LS7M!sB:b`S7N!sB7f>O6!ue@!tb&2|Q3WO1S7OO2S7Pg01@WS7Q!uG02|Q3gO1S7RO1S7S!v-%T!u;'7S7U!u;B!s=<!w`I!t[&7FO2S7VQ7AQ!wI$Q!wD52|Q!ts%W!ts%XO3S7Y!sF&4!|[$Z!wE0[!u0D!w@8Q!w;:?!w;I1!}=$\Q7QQ7@!t\&S7]O7S7^!vi~!zu%b=S7_!tZ$G!|E&3kO2S7`O3S7a!v|<2|Q!xi%O3S7bQ7\O3S7c!vi+!u,[!vK@Bg01@0S7dQ7a!t8&!t6D!swAQ7d!w9/e!z>J!s^%\!s^+fO8S7g!ulF!s|@P!w3$B!s|+h!sua!#5o$!#q9H!#|r+5!s+`!st+15Q7O!#qq6!s$aS7iO2S7j!wF$!zF+!#79%k!vX+l!vXaK!wO2m!sua!|l%j!|l'0!|B%n!u:$G!{-hZ!u#2o!#4uZ!{\F!#4`$8O2S7p!t?+q!saBp!sa$V!#8r,r!|yJ\!uQ0O8O8S7sO8!s$%S7t!s1'O8O8g01A>!ss,<O2S7ug01A`f0f2Q2]Q2bg01C2S7vO2S7wQ!$25%1CRf0f2O2Q7vO3dg01D!tL$1if1O3O4S7xi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#g=$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!#iD$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#Zv$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H4__p!sC%Hi2I4__p!sB%I!#L@M61g01D]S7y!#Me%7z!#kV%5!#NA'f!wY${f7!#N4,7|Q10f=Q2Nf8f9O2O2S7}Q!sc7=O2S7~f6!sc-80Q10f@Q2Nf3!#D3$81O2S82!sg+Q2Uf9!#:q$83!sr,>O2f5O2S84!sr'!#[p%83!#[~,f7O2S85!t;'6!sP'!th$=!#[a$87Q1~Q7if<!#d^&f!#W{$Q1~Q2UQ7i!~Q$S88f=O2Q87!#e9%1!sX&~f<f=O!#eC'f<!sc$!#]@-!s+;S89!sMGpB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q5xQ5sQ6MQ6@Q65Q3>Q3?Q35Q3!$6a&Q2C!$B@4Q5wf<f>fBfDfEfGftfvf}p+01@p+01Vp+01_OJi2J7__arith!|]$!$EM&5w!w:&:ei2K3H21!sE$Ki2L3H20!s3$Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H16!s3$Pi2Q3H15!s3$Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!tC%Ti2U3H1!tC%Ui2V2H!tB%Vi2W2H!tA%Wi2X2H!t@%Xi2Y2H!t?%Yi2Z2H!t>%Zi2[2H4!s2$[i2\2H!tI%\i2]2H!tH%]i2^2H!tG%^i2_2H!tF%_i2`7__sat!u3&`i2a!s7&!t8%ai2b!s7&!tU%bi2c!s7&!tr%ci2d!s7&!u7%di2e!s7%!vq&ei2f!s7&!tQ%fi2g!s7&!tn%gi2h!s7&!u3%hi2i!s7&!uP%ii2j!s7&!tx%ji2k3z1!sD%ki2l3H!s3&li2m5cstr!t]%mi2n!s5$!t}%ni2o!s5$!uE%oi2p!s5$!ue%pi2q!s5$!t3%qi2r!s5$!t$%ri2s!s5$!ts%si2t!s5$!u;%ti2u!s5$!u[%ui2v!s5$!u{%vi2w4cstr!s4$wi2x3RX!sA%x!s+%i2y6heq_G!s<%yi2z!s6$RZ!s6$zi2{7heq_us!#9&${i2|8!s7$to!s8%|i2}!s8$argc!s8$}i2~!s8$env!s8%~i30!s}$L!t5$30i31!s6%!u,$31i325!tU$!s5$2i339heq_CHEAD!s9$3i34!sz$LSTR!s8$4i35!sZ$W!s5$5i36!sG$STR!t3%6i37!s8$VTOP!s8$7Q8:e!$3c%3mO2S8;g01F@S8<Q3lQ!$0%$!$/D$!$-A$!$,R$!$+d$!$'q$!$&[$!$%o$!$%7$!$$W$!$$$$!$#]$4xQ4wQ!#{-$!#yi$5<Q59Q5>Q5?Q!#xA,5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ!#u&&Q5XQ5[Q5]Q5_Q5cQ5dQ5eQ5gQ5hQ5jQ5kQ5mQ5nQ5oQ5pQ5qQ5rQ5tQ5zQ5|Q6?Q6AQ6BQ6CQ!#ij$6FQ6GQ6HQ6IQ!#h9$6LQ6NQ6OQ6PQ!#fe$6SQ6TQ6UQ6VQ!#e2$6YQ6ZQ6[Q6\Q!#ca$6_Q6bQ6cQ6dQ!#bF&!#<f+3dQ6gQ!#_:+q!#_x0FO2S8=Q6vO3S8>O3Q6x!#_9/8?!#_9&!#_-4!#[k%2O2S8@f3!#]i,3!sM072!sC3!#\e,1!#\J,8AQ!#\2%!#FfXGQ7d!#Gv&!#LMN!s%b3oO1S8B!#KS38CO1!s$SS8DO2!#SS&I!u@02<O1S8EO2!s9->O1S8!x2$GO3Q8GO3!#WV'S8H!#JT`j!#KH/S8I!sua\!su2J!suan!#Sj08K!#LBZq!#Z<:5O6O7S8!#_Y,!#M+\_!uy'`O3S8M!#O<&!sa@8MQ7Qg01E]S8N!xx-7O2S8OQ1<O3S8P!#MJ'!#LV+Q7uQ7!#9k$!#;i$:!s+$;!#K3$!#K'$!#J{$!#IJ$S8Q!#I<0~f2Q2UQ8DQ63Q63Q8EQ8FO2!s'$O2S8RO2S8S!#FV%3O2S8T!s[$f4O2S8UQ1~Q88!s?%V!#FM+5O2!#GW$W!s:+Q2Uf5!#HL%X!$$$$8XQ2PO2!$$&0!#F4KHS8Yf0Q23Q32!#E''!#EG%fqfrfzf{p+01[O9S8!#<f$JQ10Q5vQ2NQ3l!tJ&S8[e!sC$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!t9%[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#=h$d!s+$!t^%!#Pn$g!s+$!#Fz$i!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#>|$q!s+$!#@-$s!s+$!#QC$u!s+$v!s+$w!s+$x!s+-y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#>C$!#?F$2!s+$3!s+$4!s+$5!s+$6p!#>U%[eO2S8\O6Q3~eQ3\Q40Q4:!$7E%1iO2S8]!s=$1Q49!$I>0!$K++f0!$;K%5S8^!#?4~!#?4~!#?4~!#?4y!s%2!#?C%h!#xH3!#?C$KO2S8_O3S8`!#?\0JO2S8a!s:'rQ8>!#yL3p!s/'sQ6qO3O3S8b!#@U'g012TS8c!s1%3=S8dQ!#rE&8eQ6t!#yo'!sJ$Q8e!#@p%f!tx4p!#zB+r!tm'GO2S8g!ta%!#AI%!#y`18h!#AM>!#vo+!#w,=7O2S8iO4f8!#A8-jO4!#z0+!#At$0!sH/!s{B8O2S8kO4S8l!s~1m!#y&572!sJ1n!t'+75!s@/O4O4S8o!#BzC!#n%_!#sI,!$$N$8p!#ms,YQ7kO3S8q!#`w'S8r!#m[ZD!#b:O!#oD1TO3S8sQ!#rw08t!tZC!#Atbk!#fA08u!#Ate8!#ew'8v!suDo!#D+e!#@U$8OQ14Q1:!|W%w!tR+x!#hd}!#h%&S8y!#Cu::O6S8zO7S8{!y6M!#Ca&8p!#Ca%|!y'-}!#hK-!#BuS?!s+$@!s+$A!s+$B!s+$C!#C;$!#7=>!#dL'2!#cX+!~x$!#dL090!sP28~f!$9d-91!#Ci%6O2S9!#b_&8!#_J$93!#Cm%5O2S94Q!s6$f6Q29O2S95!#C}+!s6$6f?O2S97Q1~f8Q83!#CeE!#c,fH!#D:$!#bd$35Q32Q2C!#DF2!#?;+<fBfrfy!#DQ$Rp+01W!#D[$AS9!#\L$J!#?k-!$E-$99!#DY~!#DY~!#DY~!#DYf99eQ8;Q8\O6Q41!#DZ$2Q48!#DC3s!#D=,9:!#D=~!#D=~!#D=~!#D=l!w:$!#A>$!#A9+}Q1_f1O2S9;!#>dB!#TW-!#6\?!#<f$!#ZeW!$~IC!s%23n!#Z7D!s$AS9<O2S9=Q7@O3S9>Q7dQ!#U='!#8IB!{,&88f0O2S9?!{:$IQ9<!#FO$9@Q2Uf1!#S,$9A!$S:/<f0!#R<&{O2S9B!s~$JQ1~Q9@Q3lO2!#4K~!#4K~!#4K~!#4Kf!$u2%lO2!#4S,2e!#4J3If0!#i}&qO2S9CO2Q47!#4]&!sU'p!sU+Q3lf0!sJ1!#4~~!#4~~Q5[!$\6%46O2S9D!$\6+46!$\6'!u_%!#>#+S9E!$\6/46!$\639F!$\6/!sh0!sF$G!#6F0!$_T&7O3S9H!#Sj~!#Sjl!#Sa2sQ!#ke$!#l7&!#R%48aO3S9I!#S>,!sF2gO3S9JQ8=!#R81!#R6,9K!#R6=8@f5!#Q@,5!#P[2!sC=!#Q]&5Q70!sC%!#Pj-!#QM+!sM+!sc0}Q1_f4O2S9L!t23!#QY/9M!#QY~!#Ox'!#Q;-9N!#O_CH!#P%d!#OTD!#jlE!#iuR7O6S9OO7S9P!#=HN8M!$:#&pO2S9QO3S9R!#Oc245!z+%S!$6v,!#M=e!#M'6!#LP'!$]d+f5O2f4!#LW-TQ1~f3Q8RO2S9U!#Ld%!z0$V!sd&6!#Ld%WQ1~f4!#M$$X!#LS+!s6$Yf:O2S9!%I<$IQ2Uf6Q3kO2!v%&[!#5A3!#LZ]!#LH+!#LE%!#ib1<fsftf{f|p+01]O<S9!#=E$JQ1~Q3s!tY$S9]!#>\~!#>\tji38!$+S%!#<u$!#NS$!#L@~!#L@q]eQ9CQ8<Q3p!#Km~!#Km~!#Km~!#Kmn!#Kj2!#8y$!#8p+!#\;[9Q!#weG9QQ7QQ!#wG,!#5/:!#ud+3p!#AL$3p!#t6&9^f!$2L$JQ9^!#Vf~!#Vf~!#Vf~!#Vfg^eO2O6!#I=+8e!#?8$O4O4Q!%Aa2wQ1U!%Aa1Q!%A\+wO3O2S9_O!%A\@!sM&`Q2!%?7'9a!sX09_!sB/bQ!%A\19`O2S9c!s='s!s7&d!#PJ&`Q!tR$!#85$eO2S9fO2S9gO2S9hO2Q!%@z$9aQ9h!#KJ&sQ4>!#4C~!#4C~!#4CXWQ3s!w+&!}6%sO2S9i!$~f0!sH%S9jO2S9k!#==-!#5+%5}!sm+!$}Y+s!$rv/!sk+lO2Q9j!#?a+Q67!sC%Q68!%Mu$9kQ2NQ9j!$rm%!$yM&!sg'meQ9m!#Ka~!#Ka5!$NaK!$pM'Q76!#HYC!$hYBQ!$ffE!$d~D!$cg~Q!#]=+aQ!#Fh$nQ7AQ!$c-~!#9|+n!#9|&!t1+!$aX/t!#n9{D!s+$E!s+$F!s+$G!#HL%B!$U&Q7|Q7}Q80Q!$SW/IQ83!#GY%oQ!$SG39oO2Q!$S1'!$QY~!$QYC9k!$QY+9l!$QYK9j!$QYE!wf$!$QN&9j!#8U%p!#<a$K!s+$L!s+$M!s+$!#I8~!#I8o!s+$!#>Y~!#>Yqp!$KK'tO2S9qQ8<Q3s!$38~!$38~!$38~!$38y!$J_,!$IUD!#Ycg!#YAC!$DZD!$C{g9R!#K-HR!#K-1!#8E[HS9r!wB1SQ8TQ8UQ8VQ!$BT/IQ8X!#7I%s!#Ky$9s!$BU`9tQ!$B--9iQ2NQ3!s{'S9u!#Lk~!#Lk~!#Lk~!#LkgueO2S9vO6Q9aeQ3\Q9bQ9gQ!$A{$9cQ9f!#J?+!$Ab~!$Ab~!$Ab~!$Ab~!$Ab-!$>q,!$<:D!$:{D!$9if!#hfE!$8ge!$8#D!$6pQ!#hv$|Q9Q!$<r-9wO!$6m~!$6m=90Q91Q92Q93Q!$5`$95Q!$5B&9o!$5B~!$5B-Q!$4R8sO2S9x!#6}~!#6}~!#6}~!#6}gxeQ9qQ!#6~$c!#6~$dQ9!$#-'sQ!$4?~!$4?~!$4?~!$4?~gO1Q!$45l!$2%$!#CQ'!$2%F!$1w$9@Q2IQ9AQ3p!#B5/12<Q!$1]2s!$1]~!$1]~!$1]~!$1]osO2!}^-d!}U-1!$1]3vO2S9y!$1]7u!sU+Q3s!$1]~!$1]~!$1]69DQ9EQ9FQ!$0I1!$0<~!$0<n!$-v,!$+tD!$'{~!$'{p!$'AP9R!$'A&uO2S9zO3Q7dQ!$''~!$''&9TQ9UQ9VQ9WQ9XQ!$%y'9[!tZ$!$%ooQ!$%@-!}?$!t2,S9{!$%H~!$%HupB!$%=~!$%=z{eQ9yQ8<Q3u!$%=~!$%=~!$%=~!$%=~!$%=lz!#]5Hz!$%=Tu!$%=%u!#[E'|!$%=+|!#KQ~!#KQ~!#KQ~!#KQg|!$%=$!#@u'e!$%=,g0523S9}!$%B-O2O6O6!&Ig'52TS9~O6Q3\Q3_Q3bg053oQ2jQ3^!&;f$:0!~Lqg02PLQ3_Q1~Q4HQ3^O1S:1!&,Q$:2!&1R9^Q:1!$x|%:1O2S:3!&1]/5:O<Q!&4#':!zR$:1!%%l$:4!sz?:3!&2W'O<f>O4Q:!&3H$TQ54Q56fAO4!&3[+59Q5;fCO4!#4RG=!uS$!|-&:1O2!#4eZ!&/7&nO3!$y4~!$y4~!$y42u!$Kx3qQ6v!$Kf'!$Kd+!$vq>!$J^/8Q74O4f8!$K4$!$vM&9Lf8Q8j!$K8/!$uJ,!sc,!$v'$O4!$%9C!#6z88z!#6}A!%kd$iO2S:5Q7QQ7X!#6[+!#_TB!s=:!$vbO3WO2S:6!%eR?W!%eR%:7!s['hO2S:8!#_X,!tzD!tX?8O!$t0/!sr`!$sc%O!srg:5!$vg/!sra8!$w[0:9!suD!yh:y!uwBVQ7dQ:6!y]+S::!#e$N!$xW+:;!#ds~!#ds>10f8Q2Nf5f6O2O2!%Z@79O2!$to/:<Q1~Q27f3!%X8$3Q27!%X7'9!$&R$:=Q:=!$Ng+8O2S:>Q1~!%[T':?Q1~f7!s@%@!#e{~!$Nu%5sQ6@!$,D%!%Wj88Q:1f>fBf[f]fsp+01Up+01^O@!wD$JQ:!#@C%!$+k~!$+k2!#A{ei396cstr!%W|$3!%T-%!s+$!#B3j!tz%yO!%T?$!#B;k!s\$_Q3\Q3`Q3a!#[V&k!zx$~f0!&cI,!#[T~!#[T~!#[T,!#fr~!#fr~!#frA!#5`@!#Y0$YO2S:AQ!%J:-!#6HI`!s[0!$rRI3Yf0!$EU$3kf1!$r92!yl+fjO!%\2$!$Z]$k!z,-!#Md~!#Md~!#Md~!#Mdf!&n^,g055KS:BO6!&|t%!&jx%!&[0$!$P0'w!&je%!$r`2t!%$+,:C!~w~!~wrg056gQ9@Q9<O2S:DQ!&TK'!s:+E!$C:&q!s:,FQ9<!&TY,9<Q9@O2S:G!sR&:FQ9!&T\&:HQ:FQ1_!#LR8mO3S:I!#4?2!#ha~!#ha^!$Fv;!%Fc;s!%Di+q!$qc3=O3S:J!#Lw%!%FX-!%Fv'8g!$r%%Q!&?o3:K!%E5E6!$qp&0f6!$pX-f2!%C[,:L!%C{4!sT-!sk+!#My'!sC-S:M!sF2!tI,74!sc%!$qw-O4S:N!$qy~!%<W%!#Le&:7Q!&:}0:O!#HoAg02Va!#I0N!#yRCQQ9=!#_n'!$q?88O6S:PO7!&8'Q9!&8'C\Q7AQ9>!#JT'O7S:Q!#KiC!&-{D!&-NC!$2t,!%@s-!#K3c!$Q8%i3:4__p3pB013:!}Q?!%@w66O2S:R!%@W/:S!#5R%:Ef7O2!#Kr$!$s\&!#4{+TQ!$s?$5O2S:U!sG&!&Q&$S:VQ94Q10Q85f=O2S:W!%@}%Uf7!%1P$:X!#p2k!#K>$!$Q_%pB113:!$s5$!#7'&fOQ9<O!$sE=Of<fPftf{!$QQ$]O?S:!#>`$JQ1~fN!%2y,!#KJ:!#?av!$s=[;3z!%z`$3;!s9$!#AT$!$$U~!$$Utt!%341!s:&}O2e!#?i,wQ1U!$$l+!#?V~!#?VrQ:DQ!#>O7!#>B~!#>B~!#>B,!#=#,!#;%D!#9}CQ!#7M~!#7M7!$AS-!#7Mj!#7ED:SQ:TQ:UQ!#6<$!#62'IQ:X!$5n2!#60sQ!#5G1s!#5G~!#5Gqp!#5@~!#5@~!#5@'!$6o/!s:%9`!s:$!#tq$w!#tk/Q9~O6!#uC+i3<1H!sv$<i3=3RX2!z&$=i3>3RX1!s3$>f1f0O2n200100001012!s/$00!s`'?2Y!#?&$?i3@2Y!sk%@i3A2Y!sj%A!sj?013<!t2EB2T!t2%Bi3C2T!t2%Ci3D2T!t2%D!t2cQ1NfmO!'In7N!'In$10Q2i!s+$m!s+$!'N6/Q2qQ2sg057IS:Z!'Si'2Q2v!#R4%!'-N$2!s$%!s8$2O!%FG&!'eI$!~,$~Q1w!#Rh+p,4H!s@$`fY!xP%1wQ1`!s_'LQ1UQ1Lg058`S:[Q1zQ1Tg05:BS:\!'Q$$!sn$!'+'$LQ1UO2Q1SfiO6Q!sU$g05;ZS:]!'TX+S!'T-&!'Rd%Q2gQ:\g05=2S:^Q1zQ2r!'R_$f0!sT$S:_O3Q1TQ:\O1!t>,!tl,!sh%Q!sc1Q1Qf0O3S:`!sc69}!sW8!'BS$:a!#S=$!u<%!w|'!t1-!wE,!s`'N!tw&bO3Q!ub,!u_-!vc&>QS:cf0O!&Gk$3g05?o!vM+cQ1SO1!sY0Q10g05AMS:df!'^T%:dQ1W!s1,!'kn$O1g05Bh!'ih,:eO2S:f!xy+!vO1!sc&UO1S:g!s4%!t-$!sW@g!s+-!sU&e!z'-3Q3\!sK1g!sG$S:hO2Q1Kg05DAS:i!xG&UO3Q7yg05DXf2O1f0n!|F%!|^+i3E1q!s1$EQ:geS:j!t/&:hQ!s2,eQ:jg05F2Q!'p?0brk0!'TV&!'AT&limg02]iS:kp,3HspO7!#yW%!ve&faO6Q1WfeO6!w\&g05GVS:l!sE$eQ!s/+!z<2!}[&0!%,c7!'XI%:mO2S:nQ!%,e/v!%,3,:o!sB0:m!sB/p!t+-v!#Zs$5!'Pu$IQ2vQ!t'%q!'c$,Q!$V;-2vO2S:r!s<%:qg05I7!yC/sO2S:t!#3B&!#3V&S:u!~?-!#8?$:u!|%,!uo%:u!~21!v24:rQ:t!sz,v!sz5!uG$!wI-!t#&v!{E+!t+21_Q!&T@%5IoS:wf0Q1W!&TD%S:x!sC%Q:wf1!&T['!#?h,5!{F7_!s[,0f1!s[&!so-!#50$!sp:!sd0!sP,f0i3F2Hz!{'$!$}8$5!yu1Q1_Q!t~0Q1S!t56e!#5D6\!xo$1g05KMS:yg05LfS:z!'`Q$5N?!u5%:yQ!s:+OX!zG%{Q!}<$g05Q1Q1zf1O2S:|f!#Sn'i3G1m!u'$G!#68:\Q!sl'Q:|!~'$!t~'013GO2!u]'!tz+!sU0W!sU1!#61<!sf,!uA2RQO3S:}!|o$!%68$!'RI$0OXS:~!#9n$Sjf2O1O2O2S;!$O{%f0O2S;1!$:u$;1Q2IQ!sA'Q!s]'UC!s]'!s$%S;!%8Q&!wj$!so&1O2S;3f4O2!'f_%!zN&V[S;4g05WXS;5f1O1!{&+!z]&;6!#GS&i3H1apB113H!v+0!#;0E\Q!ur%!ti2;3!z;$S;7!'i8$;8!sB&;4Q!t\%!u#$7vO!%qo-!tNC!xa,!tB-!t%5!{^,!t&=!~F2!y;4!uK;W!w,'!v\,!u/6!y]8Q!s+$~Q2nQ:_!'/1$2V!']@-;9!#;88!sY%`O1Q!sH5!s{,f0!sG5!'U<$n!#:0-O1S;:!#o2-O2!#Bk$f0!sd,!$WE&2V!#C/%!$Wt$!s[0!sS4!#{B&!uO%f0!sJ13UQ3Z!#Vyx!#VmN!#Vg-!$;R<PO3S;;!#{??!#V\-!#VV:!#zg[!s%%!$Hw2!$9V$@f1Q72!$9BE!$3O?!#zo$!$7C&!&/G%;<!#{#P!$89$!t{$7\Q8pO3S;=Q7`!$U}$!sE%;=Q;<!$82-!#V&K!v$-~Q3Yf!'BR%!%XV$1f2O2S;>!%X]$2IQ;>f3O!$dE1!#U7-!#|&,!'84,!%}>&^!$+M%!$UY&2V!t#%;9!#U:&!#{r~!#{r>!#TV-!#TJX!#T>q!s+$<!'k4/:BO6Q;:g05XP!'p}:O6Q2nQ1QO1g05YgQ!+8d52O6Q:ag05[H!#Lt$O2S;?!#@1,!#Lo$!#5f%b!sp$[f!#Q7+!#O31!|Y+!#=,$r!#<a$@Q10Q4!#=C%!$ey'1f!#<O$Ag05]?S;B!#O^%!#P4$g05^_S;C!#R5+i3I1YpB013I!#7Z7!tK/!tA/;AQ!t&'Q1Qf1O3Q!s}/!sx6=!#JZ&Q1=!s}<!#7d$3O2Q;BQ:a!sz&S;D!s}1i3J1b!s3$JQ2zQ!'xR2!t$<32O2Q!ss1S;EO2S;F!'x^4;F!}9%!'x^,Q3:Q!'we-!s]%!'we0!s]/!'wy'[Q1_Q;EQ3lQ3\!x4%!&/I$;GQ10Q8!'yX$~!sF$!x-$H!uw+Q3lO3S;IO2S;JO2!#9p~!#9pnaO3S;K!$u}~!$u}~!$u}n=Q!&%$R!$u}%<Q!&$a<qO!$5L,9<!#tc,!$5@~!$5@'3<!s2$!$5Fj!#8^~!#8^KQ;GeQ3\Q8:Q;J!|u~!|ug!|hZuQ5y!%Z9&~Q66Q69Q6:Q!'W/$!$XI~!$XIM!s%+!&R`AN!'ML,!&RO+sQ9JO3S;LO!'Lx6O!'Lx'!%~K+qQ!'LR&!$333!%~/@;!$1v7;Q6~O4f;!$3=/!s4-!$3:4;!$2f:3!sn7!tX4!sW'5Q8kO!'J//!t$:7Q71!t$3!$ZrG!$3e`!&M~%!$3e'P!$X~N!$2=O=!'CBH44O2S;MQ!'GJ'!&:P%hO1O1O2!$2Z'!tkD!v6b!'G--b!&R\0!v6[fQ7]!u/~!u/&_!xE'`O3!u:,8sQ7\!$^Jj;M!$\bP!'BW,s!$ZM}!%`v4H!#5%G!$ZX6;!$ZX0Q10f<Q2N!$Ym$!$[437{!sS2Q!$Z[$3O2Q81!sU-Q!'62$7!&Q-/!sp&;!#ix$;NQ;N!s9&:!s9&OQ10Q96Q1~f9f:!tO$:=!#?i'!s+S!%b9f!$[^&!'4]2!'4ZLj!$[o$Lp+01UOE!xf$JQ8:!#@-$!%ab~!%ab=!#Axe!%ah4!#A~~!#A~L3\Q;HQ;I!#Az~!#Az~!#Az@!#Kd~!#Kd;!#_'?!#=^'!$6<C;!#8$H8M!$iq/!#6;H!tv'~!#rL%1~Q9Af!#]_7f0!%lw+fpO!y`$2JQ;H!#L0~!#L0~!#L0~!#L0N!#[}-;Bf0!#V=&p!#Y}+!$ZA&;BQ2f!sF04!&&`%!#s[$!+GP&f1f0O4!+XM4Q3yO3S;PO3g05`>!sD5!sh,2f1O4S;Qf0O5Q5U!t/&;Q!#l</3!s=,3yO3O2!sP,!so+3f2O4S;R!s_9R!s_$!#}Z,GQ1<f4O2S;S!s3&3O2S;TO2Q;C!z`%3lQ;SO2O2f0!t;34f3O4S;U!t;1g05`\!#|z/1!+iM+!$#-%~Q:q!#:2'O!#~:+;V!sr1S;WQ1KQ!$'F'!uK0;Vf1O1!|J-6S;X!#=\%;XQ;W!s2%g05a7!uu$V!tw4aY!+UI;!u\+5f4O4S;Yf0O6Q;VQ;YO1!uL4!&0p1!sb'6f5O4S;ZO!vu$[!#iL';[!&1r2!sJ%O2!v4-!wn37O2S;\!s3&6O2S;]!wn2\!wn&!tiG8f7O4S;^!tE&!t7-!sS69f8O4S;_!z4$!u03_!u04g05bn!u20:O2S;`!s3&9O2S;a!u2&S;b!u5'`O2S;c!#`M~!#`Mnl!%/k~!%/k}!%/_18=!#UW0DO2!'$=$;d!%/jI!#S;%!%/P,!'vq-;e!#U$6!sH0f!s5/!#uDa!#P4%!#tQ&g!%$j/!#N#_:6Q7dQ!&y%'!#Q/Y!&xQ<6O6S;h!#w7J!uP%!$a5'!#O$]!#NV4!#~B$f1O2!%%R&4Q29O2!#Mb+4O2S;if6!#3?&f!$,k$9<O2!#LTQ!&PY%!#Kf4!#31$oO2S;j!s3&pO2ffp+01Xp+01\O!%h@-IQ!sM+nO2!tZ&!#fm~!#fm~!#fm~!#fmObeO3i3K2R!#ri$Ki3L2R!$Jy$L!$JY&111!$Ke9M3Hin!sS$M!$BX$!#?l$UQ3yO3g05cH!#8r/5O2S;kQ;S!#:t1k!#;Q%1Q1KQ3rQ;Y!#@`+YQ3x!'bl$3lQ;]!#;D$!sO+Z!$5:$!s4%!s/$f1Q;_O3Q;c!zZ%!sU/!#;4'7f6O4S;l!sd/;^!u%%bS;mQ1K!sP$K!,5@'Q1=f0f0i3N1pn200113N00012013J13Ji3O1e!v$$OS;n!sv$_f0!+vy$1=Q3qf8O3Q!t$=1!s{7!sv'o!u30:f9O4S;pf1!t,,mf:!uB&!s3$;O3!un&!s5$<O3g01gcS;q!s8%!sp$!tg'=O3S;r!w$'3O2S;!+F5'013J!sP,<!s}$;rQ!sn&!s+$!s^%8;O2S;t!sX&!t63!wD10f?O4O3Q;ti3P2HepB113P!t;-!sU0Q3mf>!sV%!tD/!sM70!s}&!sw%i3Q2s!$@t$Q!sV-rO!$5e&!$|r'!&oz$pB0125S;u!#@-~!#@-nsO3S;v!#yU~!#yU~!#yU/!#T8E!'QL+!%/_E2Uf0!$pF$;wQ;wO2!#:A$!#y2'O1!s[$!%/V$l!#y0~!#y0~!#y0~!#y0S8;Q!'dk}!#^0l!|?~!|?o8QQ!'V&=yfzp+01Cp+01Dp+01cO!{s%JQ!'Ur&!{0~!{0~!{0~!{0M[eO2O6pB013Pf?f2f0O7!s4+3f8O7f>f0O!sV$2]pB012^f=!s8+^!s8$_!$_7$2!s00!sl$<!$_Q&3<n2012!#>4$010101Q1K!#@V%0Q;^!#A/+a!#HF+013NQ;lO1f!,9U$KQ;^O2!t0%3<!tv&!#Bl,Z!#Ax$!#B?+wQ;l!#B?+l!$^3$!t6%!#C-$8O2S;x!#BI-w!t[&!s4'!tq%1!#=j+;f:O4S;y!sp2<O2S;z!u2'!sv0_!sv/;p!#AT-;n!s:$y!#Aw-vf:!sI0oQ3w!tM,<f;O4!#AG-tf<!#AG+tf=!#AG-tf>!#?4+tQ!#AB+vf?O3S;{Q!#A78vf>!#A7${!sc'vQ!#A7'9qO2S;|!#A70!t'+K!t|00fA!#@8$|!#A16!sO,Q3tf@!#A1-v!sv8Q3t!#A1&!sw/Q!sP-w!#A'+sQ!#@p~!#@ppuO3S;}!#@p~!#@p~!#@pQ!&NO,!#@pE;wQ2IQ;w!${/+!#@n>s!#@n~!#@n~!#@n~!#@nP!&Z;~!#@nn!|=~!|=o9rQ9t!#@n;!',0%Ep+01Fp+01e!#@n'!&TZ&!{0~!{0~!{0~!{0Mu!#@n-A!#@n/A!#@n%@!#@n3?!#@ntp!#>l1;O2!#@u2_!#@u-p!#@u>^!$wc&Q;c!$w]4f0O1!#]`'002!s/$11!sFF!#xh$!#]w$!#^J,!sh0213M!sL%!#<h$!#=g%;BQ;P!#yV&e!%,c-Q:aQ;?!%,k+!sW$?!s+$@!s+$!%+jc!sL$B!s+$C!s+$!%+XeffM!$Yw3!$YP1!%#k+f0!#gv$!$X:-:b!$X07e!$X'&4brk0!#Bo'f0!$od&1R:!+y_$>9S;~g00H8S<0!$pT%<!$m&%3J!sm%g00TSS<2!$q0$RLS<3!sn'0S8Q2@O1S<4O2!s;%Q;~Q!sq&4S<5!tK+!t[&!$xd&3Jg03DhS<6Q13!z5$13!$mu$!#E,$3f2O1!,6:$!s6$_Q2Gf3f2O2!s/%!%uE$<7!#z\%!sI+2f1!sI%2f0O2!sc&3f3O1!sA$!%JA&<8Q<7!sB&4O1!t$$!sB&g03EFf2!tJ%f0!x-+0012!s-%0i3R2b!w4%Ri3S2b!}T%Si3T1!#f=$TQ!uO4<8pB113R!s+$S!s+$Tf0!,df+Q!w$$Q<3!,Ie&@O2S<9g05d?S<:Q1zQ<0O2S<;O4S<<!$m[&;Q63!#yW%<9O2S<=!s4';O2S<>O2Q2P!$nE%!vC%H!$}0'5S<?!sn'@!sH/!s}%f0Q!sf+!sX'g009W!wk'_g00;IS<@!xf%g00?TO1O2Q64!,=M%26Q8BO1S<A!wv%B!sa+Q!s\-AG!s\&Q2;!s_&<AO2Q26Q19O1S<C!sd%D!sd8B]O1O2!,?m%O3S<E!sM8D5!sM&env!sM$F!sM8EM!sM%2L0O3S<G!sK8Fc!sK%1WO3S<H!sJ5!{i&Q6`O3S<I!sh5JW!sh&GO3S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<!x,$0Q<BQ<P!wi2Q2@!wj/S<Qf!sO+0Q<DQ<OQ!s:%!s1$10Q<EQ<N!s:&!s1$10Q<FQ<M!s:&!s1$10Q<GQ<L!s:&!s1$10Q<HQ<K!s:&!s1$10Q<IQ<J!s:&!s1$!yf%6`!yf5Q2@f0!yf2!sU'aQ<?!#D8~!#D8e:IQ5[g00fK!&1K+S<R!'3E+6`!#<\&S<S!#Da0!'W9&6O3S<T!$u@?!#C`3!$uRX!#z>/!$$X9!%cN'8g!&19/!sM3r!$WG&J!&1`8O!&1bE!$UE18iO4f7!$Un,7!&1t37Q74O!+$U7!s^1!$%?N!$Pl`!&0S=3j!}6%UQ!&0CP!$RMa!+$B68pO3S<V!+u-&JO2S<W!$R[j<W!&/K0<X!suC!&/mD!&-|NAQ<V!$'H/!$SNhQ!|=8!$RE'4!$Ry+7!+`y$!$Qt'!%br63!+@I$!sJ+:VQ:VQ10Q9YQ1~f6!sC$!&-w&5Q:RO3!$+37!s+/!$QmIf0Q6@Q2K!$Q986`Q2Hf9f<p+01Hp+01Mp+01VO!#NU$!,|~'HQ6aO3!#NF$!#OZ~!#OZD!$FN~!$FNY;Q6aQ2PO2g01E:!s3%!#:Y~!#:YjQ<RQ!#:61!#:%~!#:%A!$jk/v!'i_/8b!'hz+!$k71!+>X'!+=?'8aO3Q!$jy&!'jL:k!s+$lQ2?O1O2Q8_O3!$k$%!'j23!#:jE8l!%vr-!&EN&!+<X08i!+<u1!#:j1!&E`,9L!+<+2!$il~1!$f\0<U!$f\Q!#<0a8!#<06\O3S<YQ!#:Dl7G!t5$\!$?lg8!&X`/!tfaBQ7dQ:8!srJ!#<KD!+<VE!',1,!&\'[<Y!#ji'!#>[?Y!'::;!$igpQ!#3Y:!#<|'3Q!+:?$4!#=A66!#=A+2!#=A1!sG%8f2O3Q2Nf7!#SC$:>Q;OQ:=Q:?Q!$Bq&Q8~!%J?$8~!';RJ!#=l[!s+$C!#=r$<>Q2!#KH$!#=x8f9f<f`!$$\0!#>%-!&E'&!u>+6a!u>%!#:t%!#o@&!#>6~!#>6~!#>6yO3O6Q<>f1O6i3U3_H5pB013Ui3V2U!#fl$V!#aHBi3W3_H!#b{$W!sS+1!sS;X3_H!#^k$X!sSEY3_H!#]%$Y!sSEZ3_H!#]J$Z!sSE[3_H!s3%[!sSE\2_H!s2$\!sR?213HQ<=Q8<Q2@!#r_~!#r_f!%K1~!%K1>!&lyYe!#7wA@!&lOM5YQ2NQ2@!&lG&<Z!&lG'<Z!#3,~!#3,D!#3#~!#3#X2O6!#eQ&<O2g01GVQ<9Q<;O2O6!%L1$3<Q1!#j',Q<5O3e!#jk'Q3Q<3Q<4!#av'3!sm$L?Q1z!s@24!$0h&!sp+1O3eQ1bfU!$1&'1b!%]C'eV!%HW+!%XC&!#m5/!%^X%Q1dO2S<[Q;!&R8%!#lr&!sR1;1Q2H!sG+!$-z~!$-zmOO3S<\!%V5~!%V5@!$-JY!'FC%\!$-JMf0!$MU$!&Pd&H!$-<-2H!x&$!}s~!}s~!}s|Q1dfQO6!|O+~Q<!$mG&1bO!%{g+Q1i!w&'Q1i!$QZ&!{i~!{ig!{\~!{\A!#:`B!#K?D!%5|+!#:D;~!wZ$iO2S<]!#:<+]!{G~!{G~!{G~!-hO$fL!{E%!-h^'5fm!%ZC,f!-cY$Sg05hF!s>-g05i`Q2RQ1@!{o$[Q1]Q1[g05k5Q1=!$ZM'3g05kQQ1=O1Q!-k}%f]!&Y?%!sZ&Q!$}e%=f0f1O3S<^!#bT&;Q;3!,}I%!,EJ-13N!t&%!s`-Q1]O3S<_Q7y!sd,!$-s$2O2S<`!sn,!$-:4!s+$N!tn?!tb%2bg05kmS<aQ2R!%x<'!tf9!tY+2bQ!sV%!%yI&!tN_Q;4f!%ry2!tNE;4f2!s[2!tSL!&1y02I!y?'Q2SO2!xU+5!#5d1!%nA%SO2!-q'%!#5o~!#5o~!#5o~!#5o,_!s%<!'%[>w!'%[V8k!%MU/9!s2-!,t929!s6;~!s]/O!#w;70!,<b/!s`'74f9Q8i!#c\~!#c\7!,kB444!#Fz$!#ctQ!t?@!t9%!%M}$~O2!t;'9!#xX$b!%q{+3VO2S<c!#axg\Q7dQ<b!srK!#aVO!t^V<cQ!''_8!vXFBQ7\!%t<$!%=,,O!%LLyQ!}'>!'#?%I!%Kf$!$|q&2Q2I!&~u&Q93Q10Q85Q:!+8N$f7!$|z+!+O8%f!'K|l!%Jb5!#x#%TQ2XO1Q2W!#a581w!#7f%2Sf<f^f_fmfv!&B[%O?!v^$!$}T&1i!#7W/!#Af~!#Af~!#Af~!#Af'`fYO6O7g05mI!#A<$!&F81!$@5%2bg05n^p!-te4f0O6!&1P$<dQ!&-3,!#>e'!s;,<`!&-H,!&/d-3!&2E3!$a{%2bg0609S<e!tA,;SO3!&3:/61YS<fQ;SO1!&0M%Q11Q12!-V^$<gQ1|f5O1g02Z:Q4\Q3fQ4[Q1i!#[?$h!$A1+!-D+%S<j!s/'k!{E33!&UJ$!&/Q1=Q!ur+;7!v'&l!un/!}0$!u&$!t&'!t#N!sq1!&4P$<m!vd8!&4M'Q<i!}\?!t<+!t0+;qQ2bQ<mQ2bQ2bp-0f0Q7yQ5an0113J0002!#BA'OQ6;Q7v!xh%yg026C!xh-T!&4w$!tm44!&59-!xN+Q!xI0k!xI0Q<fQ;k!xD0!x<%6O1Q!x#,!s+/!#CO$!%+b$]2H!&<t$]!s+$\!s+$H!&F&<!x60!&67%!&?4&Q!xy7!+|x$~g02>cf0Q1vO2S<n!z;$=Q<:!&>Y&<oQ<o!#F]/T!|d+!|[%f0!&:|&<p!u\,1O1g0636Q:k!&HX,php,6entryw!&Hf%5rdrawf1O7S<q!t60HQ4~Q<!-\a$=Q<oO2!+mU+!tS%<pQ2]Q<gQ<q!sC0HO4Q1xQ1zQ1|O2eg01h?S<rg064MQ1v!u&%3S<sQ!-p%%_Q4?Q<@f1g00KlS<tO2S<uO3S<vQ1~Q4?g065fS<wO2S<x!$h5%!$M-$!sR%y!v2&!sp%;!$N%'S<z!#`8&2spQ<zQ4sQ<yg03MCO6Q:~f1!sh$g066a!ti&1Q<tf0Q7wO6O6Q<ve!&Ku$!#rx$g068F!-_1$<{Q10Q<xQ!#N$'4?Q<C!#Mv%S<|O2S<}!$E;%{Q<}Q<xf!s1'!s`%<|!s:&xQ<|f!#n9$[i3^3Hhi!s3$^!#pJ1!$MD,p!#Kv+\!sL6!s/&i3_1v!{:$_O4i3`3Hag!sZ$`i3a2E'!s2$aQ<rQ<!/9b$!uB%GQ1<g069A!&Kn+O2S<~Q<u!$X[$<~Q<w!#x+/13ae!y''_!sk$U!$Kt,CO1S=0O2S=!t/$1~f0Q<`!#M#&g01T!/%C%Q26Q16!-fh&cO2!-~>$argc!,RX%g01VG!#wN'!$K@&!sN&envcQ26Q2=O1!sS%6::g06:VS=2g06;4S=3Q!-lv,Q63!tA$8O1S=4!tD+O2S=5!x<$S=6Q;T!sp$;QS=7Q;T!sf%Q=5Q63Q!s[$!tQ%!$Mr$3i!vK$=8!sl%9Q=2Q=3!-mk&;TO2Q!sl$!-f'%!sL%:f2!#5--=9!#;D-=:!#4s&!sG,2Q=3Q=6!%9\$=7Q;SQ!t@%!s_0!tH0!sP+!tH-!sT&~Q=1Q;k!$vJ&!t/0k!s]&k!t//g06;nS=;!sK']O2S=<!sN$]!sN$S==!$Vd$!sw+<!th0=!#7>'!sG+!sp%\!u927Q;\!sx$!ty0xO2S=>f!sb2a!sb5`!sb/!#FX$!s[,!|F%!t#'!$X4$!{7%S=?Q1~!sF&!sU+2!#X='S=!'Fc%Q=@Q1~!$Y:$!s8%g06<Q!s`%!%;6%!}p7G!#6E$S=A!te&=?!|S$G!#82$S=Bf0!uJ$z!y0$1~!s3%!&24'!-gT%!zG$4?Q4RO2!-co$=CO!-R8+!xg$=CO3S=DeS=EQ=D!#nK~!#nKb]O3S=F!#V|~!#V|;!&q55!%Po2!$;b$d!ws$4O2Q8=O3Q!%PlD!%f7$!s1$!%P0$!s1%e!%P;0O!'XwZ!#Pa@!,7`'6!#GD$dQ!-6@'Q!%Nc0!#UA\!%Q`&!,jH-!v?$7kO3O3!s8&!$\\$Q!'WVO!%Q1;9O!#S[K_!tl'!tf%0!tT4S=G!#S`]!+ZN=!#:m-f3!+{t$!#Pt%2If1!#93$f4O2O2!v<$!&Id$0Q;i!'0-$~Q2Uf3!u%$f4O!%QGS!s+$I!$tj$1~Q4m!,ge$4m!%QR2kO2S=HQ4?fif^p+01E!$tt'!tR$Q4?!tS$!sU&j!#:P$I!#Qe$!'Rw~!'Rw>!#Ry~!#RyY~Q=!vq'=!vB%J!u-%!%U6$^p!#Jg'28!$1}@2!-8?$8!$i_$!#=a5!#=&'!#=a3=;!sN/]O2S=K!#=,$!sQ+S=L!#=11K!#;|/L!#=15!sx+!#=56!t$+!tQ&!#=--!s_+!#=26!s_3AQ=Bf0!sY+!#;A&!s7,!#;E'!#:i~!#:i^!#:\~!#:\@Q!#`O4!$bv>!s/$:JQ;dO3!#j_D!'F?9!#iD&!'Fx0!s?'!'F7$!#;%O!#{AEKO!$JPk7!$KDhk!$M+l!#<@/kQ7KO3Q7P!#;}k:P!sd-!#;=&!#g{g!&5'9;iQ9!/2-%f5!#FG&!#;F$6f7O2f8!#;]%!+4[%Uf5!#;6$6!#g[E!#gUH!%eo%4JQ4R!#QG&!#;F&!#;<$JfMfR!#;@&!$`A&!#:~~!#:~~!#:~|!#:lF0!#:lBn21!sJ'!%,q1!s~&!#jM%Q:sg06=1!%1v$!sh%3H!#V^%1~Q:sQ;!&oQ1eQ!%|P-!&zZ&!&~S81!%x9%;qQ1L!sS'Q1L!sf&3!&{l+f1Q1UfdO6!sA&2!%16'2!t?$!&|T%i!'/X+!#D#&v!tC&!/Y;'5O3O2S=M!#D4'=M!tf35!tf&:qO!%,Q+OO2!$$7'100i3b3Hi!#Zs$b!wL,!s2%21g06>JS=N!uI$eQ!s/+2!&~_:o!s+$pQ:nO!&$O+=O!&~g3=OO!&yP-!s8$Q1W!'2o5!t&%!/]z%6?nS=Pf0O1!,PP%12!&b@$!t'&!tf8!t-&!%5P$1Q!s^'S=Q!te5QO!'2M5!sm7N!tM0!u+0g06AQS=R!u$%AjS=Sg06BfS=T!v]$g06C]!'':,=UO2S=V!t[-2]g06DTS=WQ!sZ&!#T5$=Wg06EPS=XQ:kO1!sC+3Q;qQ=WQ!s>+WQ!tM$Q=Sf0Q=UO2!un$i3c1k!xM$cg06FHQ1_Q=!/SB&g06Fd!'0IHQ:kO6O4!#Uo'VTOPQ=U!%N2%!s8+1_!tT+!th'!#XP$!wI'5g06Gf!sH1!%H[&2!&iW5g06HD!/W0-O5Q=U!%<R&3<!v-'!s8-!x3&!tV&V!w~$eQ!-Zf+6Hb!}e%7vO3eO^i3d3AB!|9%di3e3AB!#dx$e!#dE<!t9$Hi3f2B!$V6$fi3g2B!#g\$g!s^B<i3h2!t?&hi3i2!t>&i!s^Ej2I!t>%ji3k2I!t>%k!s^?!$UV$l2I!t>%l!#JW1!sR6m2I!t^%m!sR?!t^%n3M1!tS%ni3o3M!-[u$3o!t`Ep3M!-\Y$3p!sSEq3M!-]=$3q!sSEr2M9!s2$r!ubEs2M!#8i$s!sREt2M!$\?$t!sR'1!sR<u2M!%Dg$u!sREv2M!$]K$v!sREw2M!xn%w!sREx2M!wa%x!uREy2M!x$%y!sREz2M!x#%z!y6BHo").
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
