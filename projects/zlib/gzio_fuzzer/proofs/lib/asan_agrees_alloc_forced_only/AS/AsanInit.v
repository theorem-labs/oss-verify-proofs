(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 136 of its 978 lines of code are new or changed and 134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/AS/AsanInit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#%k\C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!u}~_hi!u}<3add!sC=pow!tf{len_avI!v9+!s<$5Logic3and00!tG~_ev!xj@1!tJz9gap_range!t/z3uE0!vq82eq0!s@-!uj6!w6m=AsanPlanSound3APS2uE!ugz2E0K!t$k:AxSymExec33AX24expr02!u/qPlan2AP4V_S1!},=div!tE|2!tE<6modulo!tHx6V_ARGC!t&{ENVC!vP{L0!t$x3V_W!t#x5V_BRKC45stdpp9bitvector;definitions;bv_unsigned!#5`=N!{ez3V_G!xyye_atr8!#3sy5u_sp8!y~yeadd!v1zscaleC!#8d68eq_ind_rI!yD@2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop!#<Um!#7a16edenot!t,{5mkAlu!t+{4mkMd!vdHmulop01!#;G~r01!xgE7mul_div!#3z@7Z_to_bv!#;=<mul!ze86!ze%!w7l?!u^,Sound4AX2S;!xC$_!yOq!t88:mkMd!t7~!t7,!{m%_li!t7~AX2S7u_add64!t4~!t4%mul64C9!#5}kgentLib7u64_litK!#Ga:!#C2<6of_nat!|3;?!s<2;StackLayout=block_pad_len!shWClaunch_string_bytes!snW?!tX%head_size!ud+5!uc$8PeanoNat3Nat!#DT&!t5V;!t5%items!w129Datatypes3nat!#S^-!sE71C!sE;6length!sF,5Lists7ListDef3nthI!sb;4list00K!sFA1!#=<xrseq_zC4!w?&9micromega;ZifyClasses7rew_iff!sMB5mkre!#6I88iff_refl!siEappI!wL@0!sjB6!sj$!#K634Znat5Nat2Z7inj_mod!sI>9is_nonneg!sK83N!sI?!}\+4of_N!t}69SatDivModCZ_mod!sn&!su'!sWBdiv!sW2!tN;>pow_po!tvD2lt!#Tm74True00!s^<:pow!t&C7div!w3$!t/73not!s`<=mod!u4$bound!y'<:comparison!|T>!sL/2K!uc=1!#85k9LiaFastAS9zify_doneI!xI5:ZM!{+,!uw$!tC$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'!}$7!su%5eKi!wa>4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_s!|@@4bool!#9h>!sF$1!t@A=!t@0C!zM<4fin!#fi<9mod_small!#;FA2K!t\@!|I03!w^D5Psatz06!sOK!tLO2!s{K5!sOK7!sOK4!z$>3Pol!#m&>1Z!vV8!u\;!{b7!#4/+3!sD@!v@7!~O38!|CE!#C4<6opti!#87$!t7D7!}{I!#3\E!~FF3!t_F3!#<y75False!#6J7!wi;!x|D2!sGC3!#T3@7Prelude6bv_eqbK!#ZlC!#<Kl8PropExec4getr!#__y2R0I!#X3~!#ocm!t,3ridx!#JPw9init_regs!#r5=N00!#Z3@5!yH$!#O3J5StateApage_round_down_Z!#Zq=in!sC=sub!tHQ>stack_max!#Q]0!t$38min_spec!#ub8or!#BwG:!sJ<!#Ae$!#5'F!#rC=eqb!wbA4BvWf!#>ZA2!#TY>!t1$!z:w5e_sp0!#]S~2S:ridx!#{s%!x42!uZ$2lt!#WM?eqb_eq!tr~X2S>!tr%oundtrip!#5Ty<!#`U%!w;%!uj>7eqb_neq!#OH79False_ind!z4AD!#e}%_obligation_1!#U@A9not_morph!tI87iff_sym!#U==7inj_iff!sI>6inj_lt!sH>8inj_succ!wOz=!#6q'_nth!#9%z6sr_ge!#f0~X2S7!u<$ok!#dzm!vH&7if_hull!#^eximg_!$$1zimg_hi!v0qAcct7A!#ep%!u+k!$0/46allowA!v6x8vis_cost!t+x7BANDLEN!zGu5LIMIT!s~u9if_shad!$:yr!v/&:!t&%_off!#V6<prod!#V6>!sF$1!z/~8pagedown!{;~6pageup!#O3D4!tS~E!tS%_minus_!ul'!#c>73and!$>9{;!~@%_init!#?Nzmodel0_factsI!#U%B0!#I1P8m_halted!u3z6!u3%I!tcP7FdEntry!uCS5m_fd!#7v~7fds_std!teTti!sZR;vm_reserved!x@Tvmmaps!#w3;3app!szK3RunAsegments!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!#SGQ!s^$materializ!w@Tvm_limit!s]Q6vm_brk!s[Q<vm_start!saYmmap_base!#B5t:eager_usedI!}@}5cs_ok0!$CJyNX!$Q]z5SINV!t'|argH!t'|FULL!t'{9brk!$SHv!#GR&BRK_ASLR!#e6t9u64!$UR~t;abytes_initK!|_~!|_%!#A^z<!#TR+ok!t2l!#TQ3!t0$!yYx4a_ss!#idz6se!#@~%!t/z5s_log!xJz:!xJ$kn!xHo!#Xl8know!t4o!$]i5Mr!yUx2k!#NQ~6fd!|fp!{_2f!#A?K2Fs2F!#C5Q4m_f!}jy8a_tidse!$6{82ex!$dj-!$?806Forall!$dm~S=resx_!~X$_okI!#jl8e!#@ry6n_resx!uU~9sum_size!xKy:!v\$!#`P$!#u><a!#x4x3KHI!#Mv<fs!#Ubz:vto!$n%&!|sP=!#Ih'_min!tlz8mb!tjcax!#ORQpage!#yl$!#jQw!|2p!}60p!t&v!wP+=!|',_lo!$R^9x!$4]-!#5U82!{K=snd!#rtCe!t-C!#EEz7!#6Y$q!{O{!t,$len!#w#A;!$O?%_rev!tY~x_sum!$&T=ax_spec!$%NE6!{Rx5a_y!#r|m!#9a4:maps_matchI!#A:xmap!#<wza!#^[$!v<}7hole_ok!#Z,}4seps00K!t0~!t0$!$;#l>BackingAlgebra6ivs_wf!#9;pCeil!#M3$sp_ok!#33'!#5b$4List2In!uI{5iv!uHxE!uH,_!s1$model!#55y3inp!v?{!#pg$_!xh&!#?]P!t,%top!}n~6in_ivs!#5$w5mki!%6Lt!t'&7am_kindK!u0~3!t'~!#zX~S8amap_den!u7~!%'fy7am!#mK$!#;Nxm!$p>N!}>%>page_in!#K=$s!#JZV!#oltInit8if!#RZv!#IW+!#Sc'_app!#9P69app_nil_!#]gx7a_totsz!vYl!|8'cement<ledger_split!t2z;kHighMemB!$m&,!v`/in_app_or!$A575proj1!s_7=!#LL$_f!s,$!ysu6!#QO$!#O=8or!#O=-!s@22!$CO8f_equa!#=Zl!#hL12ev!#Jvzbrk!{E{eage!|Jy8a_!#r3$K!#|ls4MInv!$n|,!zT-5NoDup!$S%,!sB51!#~Mt=page!sI$wedbI!ugz!#e}~3hid!#>N~in_gh!$Bfn!#x'5in_sw!$fMC!$auu8wrap_mem!#v9z3e!xm$!u/k9!t+$Run39env!sP%!$0,Qsp_window_hi!xB~=!$V=%!s[$'!tr\!%1iL!sa%:vm!#O\$s!#?\+4Bool!s'$8orb_prop!#an;4andb!#kw<le!sC?tb!s~<9and!tI&!sf;6leb_l!$'-z5atop!#46~<lazy_in!#[u~3APS;iv_disjoint!#@l64incl!#lPQvdso!$?v\kerne!tAR8!tA$top!$DiP;K!t:$Build!$DmR9in!ty+!#BD56eq_sym!szQC!u='!#Ya-!#F&8cl_appr!sD=!%8-$!tLO@m_channel_reader".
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+3kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001NS1!s-$jS11g002HS12Q!s%|g002mS13Q!s%Lg003RS14O1O1S15O1!s$/S16O1S17!s8/8!sI1!s$US19p,3uspO2g0047Q!v?$5US1:!s>%Q11!uS73Q!tt';O1S1<O1S1=O1S1>!s~'?!sx$62S1@!sj'!sX&A!s6$!uo/!sB,BO1S1CO1S1DO1S1EO1S1FO2S1G!su%Og007mS1HQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&IO1S1JO1S1K!s7%L!s,%M!s,%NO1S1OO2!tL$8HQ!tG$g009fS1Pp,4envcO2S1Q!tJ%env!tJ%MO1S1R!s^&:D!s^%Q1Pp,1G!tw&1G!u7'!sM&;eQ1Hg00=@S1Sg00=ZS1Tg00>8S1Ug00?VS1Vg00A0S1Wg00BOS1XO1!sb$CiS1Y!wx=N!uD%Z!wc'[O1S1\O2S1]O3S1^!tn$SQ1TQ1UQ1VQ!t-$DFS1_O1O2Q1Yg00E`S1`!t1'!sb$a!t9$KO1S1bO2S1cO3S1d!sr8F@S1eO1O2!ws'3S1f!sP8G\S1g!sP&!v|$3S1h!sP8I8!sM%2L0O3S1i!sK8JR!sK%1WO3S1j!sJ8Kk!u\,MFS1kg00N0S1lQ1LO1S1mp,4brk0O2S1n!uj$ZO1S1oO2S1pO3S1q!sz5NNS1r!tI&GO3S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!ti$^Q1y!ss/g00OgO2Q1:!s%'!xT/!zv$zO2S1{!{k+!zS+!z%%S1|O3S1}f0!t''HQ1dQ1xQ!s:%!s1%HQ1fQ1w!s:&!s1%HQ1hQ1v!s:&!s1%HQ1iQ1u!s:&!s1%HQ1jQ1t!s:&!s1%HQ1qQ1s!s:&qQ1sg00QC!uP2R`g00T:S1~Q1oQ1WQ!{5%Q1~Q1A!s6$!z=$O2O2Q1{O3g00UVS20g00V4S21Q1mO1S22g00VWS23g00W?S24g00WkS25!t4%YJS26Q!s<$ZhS27g00\ES28g00]1S29Q1oO1S2:!tO+3S2;Q27Q28Q29Q1AO1S2<!t]+3S2=O3S2>O2S2?Q!t4$Q!t/$!sI$eO1!s4-gO1!s-$r!s_%@O3S2AO2S2BO3Q22!v-'kQ1mf0O2S2CQ1|O3i201bpB0120Q20Q22Q23Q24!t;';O2S2D!s4'=O2S2EO3S2F!sy2!s\%f0Q2BO3O2!t%$!s|<!u3&O2S2G!t%'@O2S2H!ty4!s^'Ff0!s~I!~-$S2I!s9-!|&$S2JO3S2K!t-;!s/'G!t7$!t97g00^PS2L!s\$8!u-':O2S2M!t<-!yn$S2NO4S2O!t<:!vJ'!vi$P!tI+Q2KO3S2Q!u`:!tH2<O2S2R!tH-!{$$S2SO4S2T!tH>Q2Of0O3S2UQ!t::g00_:S2VQ1mQ1oO2S2W!sv@!th&f0Q2NO4Q2TO3S2X!t+;Q!t#&!z\$Y!t#GQ2W!t$$S2Z!t;0SO4O3S2[!t891TQ1`Q1:!t#1!sh,Q2Y!si$S2\O3S2]O2S2^!sS'QO2S2_O2Q1@Q!#?,%LO1S2`O2S2aO2!t+$SQ1Tf0!|V&11z!tJ$1S2b!tM7ZO2S2c!s4'\O2S2dO2Q2aO2S2e!sv+!s[%f0Q!tL$!t9%!uM'1!s~7GO2S2f!s4'KO2S2g!s`+!s{0Q2ef0!s{IIO2S2h!s4'JO2S2i!t{+j!s~5!s/'f!t/+!t6>g00_`S2k!t,'WO2S2l!s4'NO2S2mO2S2n!t>&o!t>3!vA+!v_,p!tP+Q2j!s<+q!ud?!tO,YO2S2r!s4'SO2S2sO2S2t!sm&u!tO8Q2o!ud+S2vQ!t<?!u99!tT%f0Q2m!sa'2u!sx+w!sx@A!sx>Q1o!sy$S2x!sr&y!t9,s!wg1S2z!t68g00`=S2{!}g$?!}\,2CQ1{!|u'f0Q2Fg00`YS2|Q1V!|p$;Q2=O4S2}O6!~81FO!#<K$Q!s|&D!~Z4P!sH&!t+,Og00bCS2~!t+$8Q!#<',4S30!t13!#56%Q2E!~o%!t<-E!t<4U!t<4TQ!t7,!#<v+4S31!t7<T!t74M!t74X!t74Wg00clS32Q1V!#6a$33!t19Z!t17R!t14[!t14YQ!t+&AO2S34!t++2^!sq+!s4&!#4x,!sh'1S35f0Q2eg00eUS36!tW$\O2S37!sp,e!sp0c!zP,2p!sq-f0Q2og00g;S3!#7q&2S39!uf,!|\&!~-,!s~0d!s~-v!s~2uQ3!#7n&2S3:!sy6uO2S3;!{Q%3<!t#0l!t#-w!t#11og00haS3=!s1%j;S3>!sU$:Q!#Qf&p,5CHEAD!#Ij%2S3?O!w\&p,4STR0Q3?O3S3@eS3AQ3@Q!si$g00jUS3Bg00k5p,4rseqp,2spp,3top!#H+$v!#H&$pp,6execfnO6S3CO1S3D!t2,1WQ3DO3S3EeS3FQ3E!t/%Q!t&$l7!sp;3S3GO1S3H!t|-LSTRQ3HO3S3IeS3JQ3I!ss/m?!tw+!sz/O3S3KO1S3L!sq,!v2%Q3LO3S3MeS3NQ3M!sr/nCS3Og00nf!ss22S3Pg00ofS3QQ3Qg010ES3RO1O1S3!xN$TO1S3U!uw-GQ3UO3S3VeS3WQ3V!t6-10dS3XQ21Q1lQ1J!sl%Yg011DS3Zg011`S3[Q3YO1S3\Q3QQ3R!#U7&vg012@S3]!sE&^O4O2S3_O1S3`!tM,2L1Q3`O3S3aeS3bQ3a!tN+Q3XQ3YQ3ZQ3\Q3R!s}&Q!sp'cO1S3d!sp/0Q3dO3S3eeS3fQ3e!sp1\!vB-gO1S3h!x&-envcQ3hO3S3ieS3jQ3i!sd5argvO2S3kO1S3l!sd-argcQ3lO3S3meS3nQ3m!sd&1kQ1m!zS%O2S3o!s[-utopQ3oO3S3peS3qQ3p!s[12s!sZ$r!sZ,3uspQ3rO3S3seS3tQ3s!{v'12`S3u!yx&!#NU$!v5&RZQ!s?/3S3veS3wQ3vg014<Q3V!xy-1`!ug$PO1S3x!#5M%yO3S3zg014!#4L$!~N&O1Q1Tf0i221x!~R$2!s>-!tb%5!#Tl%f1f0O3O1i231y!sR$!#3+$2p,1G!zA%>!tP&O2Q3U!t#$!sz&3yO1g015fg016KS3{!tR'!wa%B!sR/!s]/{!x-+f0O1O2!s>'TQ3yg016j!sI$!s%$!sw,O!sz&3BQ1`g017PQ3PQ3x!sr'xO2Q3SQ1A!wp'AO2OBO<O<f7O4S3|Q!vG$83S3}Q!{R%~!#\8$Q3`O2S40g018XS41p,3apcO1!sD%g019;!s9'O2S42Q3}Q3CO1S43!sg'DO2S44!s?$cO1S45!s?'dO2S46!s?$kO1S47!s?'lO2S48!s?$GO1S49!s?'HO2S4:!s?$gO1S4;!s?'hO2S4<!s?$KO1S4=!s?'LO2S4>!s?$PO1S4?!s?'xO2S4@g019YS4AQ!#Cv&4B!sG&2tO2!s1'!s?$C!s4'uO2S4DpB1000!s+%S4EQ4A!#]K-4F!#_o&!#c|$S4G!se&!sE%!#`6%Q1!t%$I!ss1Jg01:JS4KQ1n!#>_$4L!sV'n!td+!s?%M!s4'pO2!sl1NQ4AQ!#;D%!uk';O2Q!u?+3<O2S4O!s\/Q4K!u<'zO2S4PQ!u-,z!tH,{!t:3Q!s_-!uV$RQ4GQ!u\,]!sW3Sg01;;S4!#FK$FO2S4Ug01;cS4V!sX$AO2S4W!sf'FO2Q!s?&G!sq3X!sK'!sY$Yg01<?S4Zg01<[S4[!t/%f1O3pB0000i242Ha!|d$4S4\Q4YQ4Z!si'!t'/!sF$]!vc$xQ1Af8O3S4^Q4Y!v]'yO2S4_!tU'`Q!uC%2!|>$aQ!u3+2`!u3+!y_%b!u61c!tQ&!ty%2`!ty,!ts'd!sH'C!tk1eQ4KQ1aQ1bO2S4fQ4I!u>'!s7$g!s4'c!vQ3hQ4AQ!#My%!tt'n!y1/2!yr$i!s\/g01=?S4j!t?,kg01=`S4l!#6'$Q1bQ1PO3S4mO1!s9'aQ1:Q2k!sB$cO2Q1`!sf,nO2O3!ta'og01>9S4p!sF%Q3>g01>`g01?!y4$q!xn'bO2eO3S4r!#ic'Q4!u2$VQ4n!t$&sO2S4tg01?lS4ug01@HS4v!tH,weS4xQ4wQ4j!zt0yQ!uC,\!uC&z!uC'!sP'!uF%\!{;$!}v$!u;,{Q4p!sw+Q!u&,\!u&&|Q1HQ4I!s=$a!s=$O2S4}Q4uQ4v!tX0~eS50Q4~!tp-zO2S51!tp-z!tp%52!tp9z!}^$Q!#jk+!sg$3!t~-54!t~-z!t~-z!t~%55!w&,53!w&%53!sE$O2S56!u-1!t,$7eS58Q57Q4j!#4k'59!u'-o!u'$!y7,n!t}'oQ1p!y7&!s^':!tz/;Q4p!sA%!tw-o!tw&<!tw-:!tw&:!sE$O2S5=!tw%!t#,>eS5?Q5>Q4j!{m+!tq+2a!vv&@O1S5A!s<'!tw'2aQ1Y!s\'O2!|9$!tt'Q4p!s@%!tq$beS5BO3!xb$iQ4VQ2o!s['!t^%!#X3&5CeQ5CQ4jQ!#@J&5D!vQ-A!vQ13x!vQ'AQ1Y!sY'O2Q3y!vN/EQ4p!sC%!t[$W!vF$F!t[$_Q4VQ3y!s^&S5G!t^&!tL+HeS5IQ5H!v>$!#;_%5JQ!v',t!v'1t!v'+u!tQ/K!v-$tQ2aQ5BO3S5L!tM$D!v&$u!sZ&S5M!v,'!t8'NeS5OQ5N!v0$!#:_%!tJ+3;!tJ0!sF&O2Q3<!wO1!s@$Q!wH+O!uk$<!wH1!#P'&5PeQ5PQ3]g01AeS5QO1Q3[Q5QO1g01BQS5RQ1T!s3%oS5S!s3'CMS5Tg01D1S5U!s;'D\S5Vg01E;S5WQ5Wg01E[S5Xg01F;S5YQ!sQ&Q5VQ!sG$Q!sB%_S5Z!#EV$GJS5[!xj$PO2S5\g01GmS5]Q!s<&!{'$^O4g01HTS5_O7Q!s}9Q!sx$Q5^g01I4S5`g01I[S5a!s<$!ss%!x`$bQ1mO3S5cO4Q5_O7O7g01J>!sz,XO2S5dg01J`f0f2!#7F$KRS5eg01L2S5f!#I1$!s6%Rf0f2O2Q5fO3dg01M!#EL$Pf1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!x0$M!~T$!|R'S5hf0i287__arith!sO$8Q5heS5ii293H27!s:$9i2:3H26!s3$:i2;3H25!s3$;i2<3H24!s3$<i2=3H23!s3$=i2>3H22!s3$>i2?3H21!s3$?i2@3H20!s3$@i2A3H19!s3$Ai2B3H18!s3$Bi2C3H1!tP%Ci2D3H1!tP%Di2E3H1!tP%Ei2F3H1!tP%Fi2G3H1!tP%Gi2H3H1!tP%Hi2I3H1!tP%Ii2J3H1!tP%Ji2K2H!tO%Ki2L2H!tN%Li2M2H!tM%Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q7__sat!t#&Qi2R!s7&!tE%Ri2S!s7&!tc%Si2T!s7&!u%%Ti2U!s7&!s{%Ui2V!s7&!t@%Vi2W!s7&!t]%Wi2X!s7&!tz%Xi2Y!s7&!u?%Yi2Z!s7&!u\%Zi2[!s7%!wK&[i2\!s7&!tx%\i2]!s7&!tx%]i2^5cstr!t2%^i2_!s5$!tR%_i2`!s5$!tr%`i2a!s5$!u:%ai2b!s5$!uZ%bi2c!s5$!t$%ci2d!s5$!tH%di2e!s5$!th%ei2f4cstr!s4$fi2g6heq_G!sD%gi2h!s6$RZ!s6$hi2i7heq_us!{k%ii2j8!s7$to!s8%ji2k!s8$argc!s8$ki2l!s8$env!s8%li2m!s}$L!t5%mi2n!s6%!tr%ni2o5!tU$!s5$oi2p9heq_CHEAD!s9$pi2q!sz$LSTR!s8$qi2r!sZ$W!s5$ri2s!sG$STR!t3%sO2!#_e2y!#M?$5j!#6`%k!#_e/r!sP$!#9C$z!#_e1AQ3=!s+$!#^v$!#]s$!#]+$!#\>$!#[4$!#Yj$!#X~$!#XF$!#Wf$!#W7$!#Vb$wQ3vQ3|Q3zQ3~Q40Q!#Qw,42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ!#jn%!#GH&x!#GV/yO2S5l!#GV-Q4BQ4EQ4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4AQ!vK&!#@X&j!t1/5kO2S5m!t11aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ!#Fa%yQ4{Q4|Q4}Q!#E%$51Q54Q55Q56Q!#C3$59Q5;Q5<Q5=Q!#AO+x!#<h12x!#>40x!#>4'y!#A91x!#<h-5lQ4V!x~$!#A2/!#n\%5neQ5nQ5JQ5KQ5LQ5MQ!#>:'!v,'!tP+5j!tP0!sF&O2!v;$!tP/!s@$!tP,mQ4VQ5k!tP1!zX+oeQ5oQ5DQ5EQ5FQ5GQ!#A3$3]Q!#>G-Q!#>B%Q!#>=%Q5T!#<a8!#<x?\Q5]Q5b!#<U%!sSBbQ5`Q!#=&,Q5dQ5g!}$$!#4[$!#4p$!#;e$YQ4VQ1A!#;e'pf!}R%8Q5peS5q!s3$!#6B$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#3&$E!s+$F!s+$!#3O$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#3l$S!s+$T!s+$U!s+$V!s+$!#3{$X!s+$Y!s+$!#6/$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#5v$d!s+$e!s+$!#?e$!vo%!#?#$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#78$!vt%!#8/$!#5[7!#w:%A!#vz+S5r!#oP0!#wz$]!#5h+!#wz6!#}S+!se+S5s!#xt9!#6b$m!sx,5s!#6b1]fT!tz2!#y3'1]O2S5!#HZ&uQ!t}9c!t}95u!uh+!#~L2S5v!t}@s!t}-!#rI11cfQ!t}2!t7-Q1cO2S5w!t4&xO2S5!#3t$S5z!u'-!$BS'!u/15z!s/%f0!#~|+O!#|i9!$Ar'!si9!t0+!sv'i!sv1!s}=1G!szH!tN&!vy3!s~;!snC!$<j%5{!vL&|O2S5}!s3&~O2S60Q!$-O'5y!tq-:f0Q5~!tA75t!sM/!sP&xO2S61!sX;w!sX2Q5tf0O2S62!sX5!yB$5zQ35f0Q5yg01M]S63Q!x`$!#>q~!#>qT!#>8-!#>2$!#>>$!#>8-!#b;&6O3S64Q4`!#=j6AQ!{6'6!#jZ&5yO2S66!#>],zO2S67!#>]-S68!sb$!|#&6!#jd&5wO2S6:!sb-!we$;!sb1<!sb$!~e&6!#jn&5tO2S6>!sb-uO2S6?!sb1@!#?\5!#@$5j!t-,A!#={,!#V[0!sI+BO2!t<$!#V^'6CQ4p!sF%!#V^$6DQ1HQ6?Q4VQ5!#V^$S6EO2S6F!#>2&!ss'GeS6HQ6G!tS$!v?'I!tS-w!tS1!sI'JO2!vM$!tS,K!tS$w!tS,L!tS$;!tS$!#@s%6MO2S6N!tS'!ss'OeS6PQ6O!#BpJ!xt+Q!tw-y!tw1!sI'RO2!y&$!tw,S!tw$y!tw,T!tw$7!tw$z!s]$O2S6U!tt'!sp'VeS6WQ6V!#AX4p-0p-!#3n$!s%9g01N@S6XQ5Qg01N`S6Yg01OLS6!#X7%P5S6[Q1TQ3Q!s%CSO1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO2S6gQ!t?$Q!t:%6cO2S6h!s4&3RO2S6iO3O3g01P^S6jQ!tm'QJS6k!s1%R3S6!$+b$AO2S6mQ6iO3!s}0!ty+6fO1S6nO1O1S6oO2!su+R\S6p!s1%SES6q!s1&fS6r!$Sg%S6s!ts'nO2S6tO3S6u!t5'gQ!se$Q!sK,dO2S6vO3S6wO3!s$%g01TDS6xO2O2Q!wA$Q6Y!sh'tQ6gO3!s7-i!sp'_O2S6y!sB0g!sB'eO2S6z!s^9`O2S6{O3Q!vU'Q!vP$Q!vK&!$X-C!s%~!s%F[O1!s$~!xo$|O1S6}O1S6~!s;&2S70!yJ'SO2S71!y`,!vZ$70!yt0!xb%q!s+$r!$-M$2S72!z5,6oO1S73O2S74!s]272Q6t!s:,g!sz1sQ!xE%!s:2hO3S75!s='y!x@1zO2S76!xm']O2S77!z:'!s$,Q!z?%!s$%!#M`&!s?$!#e,+U0S78!ts$!s+:!#N/%f9g01UNS79Q1Tf9O2S7:O4f9!sF'!s2$!sX14!sn'!sY$6O2S7;!sW/O4O4f2!t53!s625!sk07O2S7<!sk3O4f1!smB3!sF:!s}%8O2S7=!s}5O4Q!#h5+UlS7>!#P78!#Q:Zg01VPS7?Q1T!{p$!#4,$7@!#QOG7@!#QO1S7Ag01W3S7BQ5WO1Q!t}:!s=9g01WUS7C!uAVcg01X9S7DQ5\!t\'6S7EQ!tW'!se?g01X`S7F!sp$bQ!v',5!v'%GO3S7HQ7Dg01YCS7I!ur$!sU%c!sU'>O2S7JO3S7KQ7@O3!tT'8Q!v&B!#V=\!tH&4O2S7L!wwIL!#VH2!woXQ!vwJ!vC'^!ty'<O2S7MO3S7NQ7DQ!vh9EO2S7OO3S7PQ7L!vh~!vh42Q1D!xa%Q!tC&S7Rg01YfS7S!sk7f;O6!vc]!{OW!#qb$bO2S7TQ!{U3U!w\J!ud+2Q1CO1S7V!ul%W!w[37TQ!{d%XQ7Q!wPe!vc:<O6S7Y!u&BW!zx$!uu%\O2S7Z!{'d!wFV7Z!w;4[!w;P5O2S7\!w-4ZQ!{}%]Q7W!w-N!wE;!{XFW!{H+^!x<D!suFT!#4-&!v'H!s[&G!u_+!ua~Q7!wt'S7_!uag!z7'S7`!udPM!s^+a!ug^!u:E!te-7^!t8G!zvA!ze%\!}2'?O2S7bO3Q5]Q!#~~%bQ1lQ1EO1O3S7c!xw3!w0X!t:%9O2S7d!x20!w8,!#8;\!uH%LQ7@O3S7e!t$'!u}Ae!#<$1O8O8S7fO8!s$7!#kg:i2t4__x1pB012ti2u4__x!$Hi$ui2v4__x!#]x$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$yi2z4__x7!s4$zi2{4__x8!s4${i2|4__x9!s4$|i2}4__p!tL%}i2~4__p!tL%~!#TrC!$5p'f1O2Q4Vf1!#V%%Q5@g01ZJS7g!#Va%7h!#W;%!#f~$6O2!#WB'f:O2f!$92,!s|,2O2S7iQ4Vf!#cR'!sn0of7!sn/;O2S7jf4!sq7:O2f=O2Q4mQ!tb,k!sr%f!$2U&1b!sN$!$2K-1Hf@Q4Vf;!$<A%Q4z!sg-!$6F%f:!sg'\f;!t7%!sg,!tM$=O2S7mQ!$An&f>O2S7n!#^X-!s?&!u:$oQ4HQ!sE'S7p!sH0<O2S7q!$G#'fA!$B`17r!s?$:f=!}O$Q!%'4%Q19f>O2!$:k+1:f=!tV%s!$:t$7s!w'&!su/!s+h12t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~f0Q4IQ4sQ6JQ6BQ4nQ1aQ1cQ1]!$>^%5xQ5uf>f?fAfBfDfEfGfHfLfSfUp+01Zp+01[O!#t4$8Q1HQ66Q4V!#]]&O!#rP%!#uV~!#uV~!#uV~!#uVl3S7t!#q^'5y!$'x-5!$on,61!#r=05tQ63!#fG%!#l0~!#l0v!#k{:69Q6<Q6=Q!#j'I!#g%F6AQ6CQ6DQ6FQ!#i4$6IQ6KQ6LQ6NQ!#gq%!$$U3!#7o'!#aC+i!#`<9\O2!#\h/y!s/'!#[3$^O2S7uQ71!#[&/!s~'j!sS1\O2S7v!#\J277O3S7w!s=&71!#^0&6!tF$S7x!t%-!#[}-S7y!$&f'!#[i63!#YE%2O2!#Z153!sZ;!#Z#,3O2S7zf3!#Z#-S7{!s71O!#Z4'!#LpQ!#QBL!%>i'BO1S7|O1S7}!#Nd$~!#Dv&80!#@BA~Q5`!#F-+O7S81!#ELZ!#LTP;O2S82!#LT6LO3S83Q7~!#LT~!#LT'82!vJ+4!#G]M80O8S85!#G`g82Q!#GU&!#GBh!#G7$!uP-6!#G:f!#ZG'!wg$7!#G:G87!#G:68!#G&A!#Fz$!#Fr$!#Fj$Q!#E:-!#D2&!$W|%89Q!#BX'3!#BX+2O2!#D&00Q1Pf3O2!#Ab+6O2S8:!#@+-!#Ab%4!#Ab35O2S8;!#Ae+!#EF$!s<$<!#Af$8<!#AfJ!#A61S8=f0Q1a!$X+&]fDfEfQp+01Wp+01XO!$Ev$!#@9$>Q4V!#z;&O2S8>!#=6$!#@&~!#@&~!#@&0!#?|~!#?|G!$2Y+:Q5tQ5xO!$~c/5xQ!#@%+2!#@%1wQ63!#}u%!#@%~!#@%}!$+r$!#@/,!#@%$!$Cpj!#?iO!#?lGb!#?l%S8?!#>f&!#?-&7uQ!#st&!#?d:y!sQ,!#?b2vO3Q!#?H;!#?E7!#>o04!s6:!#?#$4O2f4!#si14!sn@7z!sW1f2!s40!$D`'!#?\~!#?\%2Q!#?L%8!#r`&S8A!#8TA@!#?L3B!#;#C!#gF9^!#;AAW!t9$!#bJ&!#fx\!#jGI8@!#j/6LO3S8C!#f#g!#?|PAO8S8DO8S8E!s]C!#>Snb!ui&F!#>SHF!#>S3S8GO!#>SS!#^7$Q!#39-89!#[&+4O2S8HQ4Vf4Q1b!#[u$!#[%&5!#[%+3O2f6!#>f,8H!#>_+7O2S8!${y/Q!#>C2A!#>C$J!#>C%J!#>CY!#XS$f0!#Wu$!#>I&cf>fAfBfMp+01UO!#W9$!#>F$:Q4V!$8-&O2S8K!#;X$!#>4~!#>4t!#>-~!#>-WwO2S8L!#>1$!#=[~!#=[~!#=[24AQ!$H8&8!%'J&5}!$[7/~O2S8N!z`/S8O!s_$!$H~%8P!sQ'{!s_0|O2S8Q!s_1R!#WlY4j!tv,S!$?],}!$?]0!sI'TO!$I&$!$?]'8UQ4p!sF%!$?]$8VQ1HQ8N!|8$~!|8+W!$?]&!sp'XeS8YQ8X!tP$!ug'Z!tP-{!tP1!sI'[O2!ux$!tP,\!tP${!tP,]!tP$Q!tP$|!tP+^!tP'!sp'_eS8`Q8_!#Ak5!$AA6!#5I/!s%A!$=,2!$7='h!#A&3uO3Q!$@+$!$<R=6!#>:%a!#BV%b!#Az&4!sV'u!t94!#Zb&!#[5%!uh$c!#C,,vO!$7w6!u14!$9''g!#\e'!$91'7u!u16!tk+!$:]'73O1S8dO2S8e!sB't!s/'z!s/'v!t~1bO2S8f!tT38c!$:m5{O3S8gQ!$:E4!uJ'!#DtH!#D86>!#Dj%>O2S8hO4f>!#E%/:O2S8if>!#DE/!#E\28!sY0<O2S8j!sY1!$:J,!tM4!sa-;O2S8k!t<26!#Ei1!uN<:!s_/!s205!s2-!$:k27!t`@=O2S8l!uC3!#_m~!#_m'2Q12Q7|O1S8m!|'%n!#A=HnQ5`!$ew+!#[:E!#G9^!$78~!$781!#]k'\O3!#GD,K!#G6P!#dMf!$?Q$8o!wVIo!vF~!vF<!t{&BO2S8p!v@$!vQ-PQ8o!#Jad7a!#J?+D!#c8a!w$3K!w$%q!w$'!t&_!$4c$!|L,!sr_!#h%$!tfj!{7%7!#L\,@O3O3S8r!wr$!v'%IO2S8s!t>K!$:\O@O6!udD!%1%+RO2S8t!#3\b!xtA!t8%!&'3&S8uQ5]Q8p!|vIp!t{-OO2S8v!t{M!wn@!$1~$M!wJ3!xKGr!|x$!}1-!s+-8sQ8pO3Q82O3Q7\!}G-!s$;!#QzR!s+$!%U9$!%Tk$!%qZ${!s+$|i305__x10pB0130i31!s5$1!s5$1i32!s5$2!s5$2i33!s5$3!s5$3i34!s5$4!s5$!$2J$}!#DqP!#SW'9O2S8wQ4Vf9!%=_&1HQ7qQ4Vf!%:L'!$0`'1:f8f9!$0_-@O2f>!$0\65!$2M$5!sj79f@!sj/AO2f7!sj-7rQ7n!#U'%=f@O3S8xQ8x!#O<+!#ko$9O2!#T\%:O2O2f<O3Q1HfHQ10f?!|A$!$/2+!{<%f?O2!sD&O!sD%0Q19fCO!%iH'!$1\'of=!t,+>!t,$!sb$!&,w%f@!u'$BO2fC!u/,!s+n!$/uY3!sb$31!s+$2!s+$3!s+$4!sJ$}f0Q1QQ8[Q8TQ5|Q1aQ3yQ3h!#WA$!%\D$!$r8%!$rL%{Q5~!$0V$f2f8f9f;f<fQfTf[f`fh!#o5+p+01ZO!#VY$8!vk,8L!$q9+!#o:~!#o:~!#o:~!#o:Yi352U9pB2135!s+/Q5x!#nn~!#nn~!#nn=5Q68!$/w0!#nzj!$/wE6QQ6SQ6TQ6UQ!$o-ZQ1!#o^9!#oH+7!#Q,&yQ7uO!#oH>!#Sl'!#oQ+w!#o=_:!s62!#n]';f:!#PU1:!sm@8i!sI/9Q1Tf5O2!sk1!$dd3!sV+=!t<3!#P~?!se-:!tD$!#Pr+:!t0;<!uF=z!sA3!$1^~!$1^%!$Y4%8y!#?`%S8zQ7Y!#Kh~!yV%F!$_%<!&Ky$<O1S8{O1O2O3Q8yO3S8|!#OHb7^!#G-:=!$^I^!$b-YCO2S8}!#DI/!v$23Q1=!ux%S8~!#RBP!#u]D!s=;!$6'I!$5x7!uE$8!$gge7R!vjBQ!#w3~!#w3@8C!$b-P!#v/D!uaAM!tI$L!#KB2!#u-+!#J>|!#J5$!#IQ%B!$SqITQ1HQ8:f:!$Rd2Af2!#F<$7jf8!#H|08If=!$S;4!$T'/<O2f9!#IZ68!#IZ$8!$RW&!$6q'7!$6q+8O2f:!sc17mQ4Vf=!#wg3<!#wg+8!#H?$!#wg+wQ!$RB+!sS%f9O!%x2$9f;!$Qk-!uf%;O2S90!#wg$90!#wgJ!#Hi~!sb%!$Qf+6EQ6M!$Qf+5xQ5uQ1aQ2s!$Ql+1c!#HC'!$Qi&Up+01O!$Qe$!#G1$8Q!#xw&!$QU~!$QU~!$QU~!$QUmO6Q5u!$Pz~!$Pz~!$Pz=!#H/4!$Q$~!$Q$1!#H/E!#55+!$O,D!s<%{!$5b\!#=U~!#=U38!#=JQ!#:o,!$GVU!$E&3!#3V'!$^=%!$E&&!$Do&!#3V~!#3V~!#3V~!#3VqzQ!$^2$`Q6!#:D$Q63!s1%!#3f~!#3f~!#3f98MQ8O!#3l/8PQ!$,-I!#3&4!#3`F8SQ8UQ8VQ8WQ!$+:$8ZQ8\Q8]Q8^Q!$&z%!#4tE!#UG9!#eGQ!s%=!$%J2!$$g&!s%M8dO1S9!%>0$92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<!s_%=!%DZ&!tQ&98O2S9>!s:17O2S9!#W]&!$,G48fO3Q8g!$%[-!#XA$!uT+!%B}1!&u4-!s%>!&xa@!sb}7O1!s$~!s$32S9@!w/';O2S9AO!%By09@Q9?!s:5!sY&6O2S9BO!%C@9!$1\$Q6hO3!wL7!vJe!sb_6!v<F!s$Y2!#_7'!zM,g01Zgg01[!#hv$3Q8{O1S9Cg01\4!vS,11Q6|!si$14!s9,!uF,3!usL!s%q!t=/!'$jc!s$D2O4O3!#4M89=O1S9DO1S9EO2S9F!~m3!zW&DO2O3S9G!zv076!{2$S9H!s=3!s\&5O2S9I!{T2!sE,4O2S9J!sE6vO3Q6{O3!xd2!sL%i!s/&!tz272Q9>O!%L'3!|\472Q!ta-9J!ug:2O2!}=3sQ8eO3!sm,6z!tp/!tv4!#8S09EO1S9!'&Z$9L!#7N+!tE2K!tE/!vM29!sB-!w959BO3S9M!uN4!sb%3!#8h21O2!t/-g!u@7!$>j1m!uI-R!#5A$N!tz2!$?6+~!#4X$i!sG28a!$Y{$!s:2!%V6$!vU49L!z}%!uJ'G!vS:<!wr7!sB&:O2S9O!sE5!yB46s!#7?-!$A/+!$@~'vQ8c!vE5!vM,!%Qf'!vX39@!v#/9N!t$,8f!sc/3!sg,!#mG09A!s/'O!s/'M!u2072!va/9N!#md'O!#mhQ!#NQ6G!#lx%AO2!$?c$:O4fG!sQ@E!sQ$7!#mM7!s+/8i!sY+C!sY$!$?S,!t1BG!sV$!$A10?O2fG!#nAU!sz'B!sz$!%Td&8j!ss1!t_BF!sc$!sJ'8h!tX3!se2!sM&k!sf+D!sf1l!tK23!tE5!up-@!up7!#oj~!#oj'!$AS%9P!$3'G9P!$ASh!tpM!#<X';O1S9Q!#3W$S9R!t}IR!%JZ,zO2S9S!#jSc!%JZU9S!%JZ1!#pBI!%JL39S!v5'=O2S9TO3Q9R!$CC~!$CC+O!w7H7O!$C3~!$C3A3Q1I!y4%U!s9&7|O2S9V!#smA2Q9QO1S9W!#vo%7O!$CcNA!uY~!uY4JO2S9X!tp$!#y:>!uA,!#t=h!#y/9I!#y/~!#y/&H!u_<9C!uZ%!%WFe8z!uZ;J!uZ~!uZ+NQ7DQ!#}yM!yih8y!vY$!#d9,~!%_\~!%_\/J!#3THJ!#{/~!#{/47~!z&-XQ7J!#g>N!%6_~!t_$!#8\-]!%6Fg!%VP,!%5Jc!#=K5JO1S9Y!#78$!$y[&!t2`9VQ7DQ!#@9+!sr`XQ!$P3+3Q!tv%!t#hU!ts$!ugh7L!sr$T!srK!$QuOK!$QuB9UQ5]Q!$Qj~1TQ!$QZ$9X!~oH9X!t`$!$QO6!%Z-9!s$=!$+[z3!$Og$!$O^$!$OU$4i365__x15!s5$6i37!s5$6!s5$7i38!s5$!tI$38i39!s5$8!s5$9i3:!s5$9!s5$:i3;5__x2!t:%;i3<!s5$!tC%<i3=!s5$!tL%=i3>!s5$!tU%>p!$-J,i3?4__p!s@%?!#jnq1HQ7o!%YG%A!$O'-PfG!$-/$G!&ls%Q52!%Y`'!$~C2zf;O2fI!$-u6BO2S9[Q4VfB!$QT8:!$/d-JO2fD!$0B1:Q4Vf6!sc7:fF!sc/KO2!$1#2!tR%EO2fN!$1]4!$Rv/LO2fG!sc7FO2fQ!$1k4A!sc/MO2S9\fH!sf-!tv/IfJ!sT%9\!%]c1!t2&L!w1%L!$1\3J!$1\+!u;&!sc5JO2S9]Q4VfJ!$2z3B!$2z+FO2fL!sf-9[!%',+N!$1e0Q9]!sf&GfMO3!s2&F!s2-H!s2-E!s2%Hf_Q10fJ!$Uc8!uw$!sD$!$Uc+:fJ!%Cm3KO!%^Q0JfKO2S9^!$3c%^!$3cn!s+}!$VPw36!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>p!$5[,!s8$?!$W:$!$5d$53!$WC%!$5m$6RQ4nQ5|!$5s+3yQ3lQ3hQ1{!%`m&!$W[2!%a#&~Q5z!$W[,!%a1-HfJfKfMfNf]f`fgfkflftp+01`p+01ap+01bp+01cO!#~~$8!xn,6!$9J%!#~+%O2ei3@3H33pB213@i3A3H32!s3$Ai3B3H31!s3$Bi3C3H30!s3$Ci3D3H!$&}$3Di3E3H28!s3$!$&H$!$'>~!$'>~!$'>Ci3F!&j9%!vN%Fi3G!s7&4!s7$!tt%!$'`~!$'`J2if=O6Q2hfJO6Q2ffNO6p!$Y\$2sfQ!s3,mfT!s3'!s+YQ2r!&hA~!&hAZ!&g`E!&PA;!$Z?i!$8X4!&a~%!{Q~!{Q^!&a6~!&a6J2l!yb$o!yb~!yb~!yb~!yb6!w4%!yb~!yb~!yb~!yb,dQ3:O6Q2cQ39O6Q2gQ36Q2IQ2J!sF%_!s6$GQ2K!s6%^Q!'YY$!'[K-]!'iX&36!s3&!sQ$RQ34O6Q2MQ33O6Q2EQ31O6Q2DQ30O6Q2HQ!'_|'!'s%2!s^$B!sF1eO1Q2@!sA%?Q2}O6!'sz/2>Q2A!tT$!'`z+!s9$4O6Q1}!va$35i3H2U!#MO$Hi3I2U!#Mj$If1f0O2n20010!s#$12!s/&pB012Pi3J2U!#NM$J!sR+1!sR;K2U!#O0$K!sREL2U!$x3$L!sREM2U!#NN$M!sREN2U!#OK$N!sREO2U!#P-$O!sR=i3P1!z^$3Pi3Q2H!#=t$Qi3R2H!#AC$Ri3S2H!#AB$Si3T2H!#AA$Ti3U1!|m$3Uo").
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
    intros j v Hj Hv. pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof chead_eq. pose proof pad_range. pose proof gap_range. pose proof length_bsb_sum.
    pose proof lstr_lo. pose proof bsb_ge. pose proof RZ_range. pose proof auxv_count_RZ.
    assert (Hab : split_lit e_auxv = (fst e_auxb, snd e_auxb)) by (unfold e_auxb; destruct (split_lit e_auxv); reflexivity).
    set (ab := fst e_auxb) in *. set (ak := snd e_auxb) in *.
    pose proof (split_u E0 e_auxv ab ak Hab) as Hs. rewrite u_e_auxv in Hs.
    assert (Hak : ak = 24) by (subst ak; vm_compute; reflexivity).
    specialize (Hs ltac:(lia) ltac:(lia)).
    apply (kword_stack ab (ak + 8 * Z.of_nat j) v (sp + nat_to_word (auxv_off argv envp + 8 * j))%bv).
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; [|lia]. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; lia.
    - rewrite word_add_nat, u64_lit; unfold auxv_off, usp in *; [|lia]. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - intros x Hx. apply not_argH0. rewrite word_add_nat, u64_lit in Hx; unfold auxv_off, usp in *; [|lia].
      rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. unfold STR0. lia.
    - rewrite <- Hv.
      exact (read_auxv_word segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi' j Hj).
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
    pose proof usp_lo. pose proof usp_hi.
    assert (Hst : estart E0 (SA e_sp0 (-6144513)) = usp - 6144513).
    { unfold estart. cbn [a_base a_off]. pose proof u_e_sp0 as U. unfold uE in U. rewrite U. lia. }
    assert (Hl : elenZ E0 (ELit 6144513) = 6144513) by (apply elenZ_lit; lia).
    assert (Hfl : flat E0 (SA e_sp0 (-6144513)) (elenZ E0 (ELit 6144513))).
    { unfold flat. rewrite Hst, Hl. lia. }
    split; cbn [kentry_ok]; (split; [exact Hfl|]); rewrite Hst, ?Hl.
    - intros d m Hd Hdm. apply store_ok_of_all; rewrite u_small by lia; [lia|].
      intros x Hx. unfold wview. rewrite (Mr0_below x) by lia. discriminate.
    - intros i Hi. apply Mr0_below. rewrite u_small by lia. lia.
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&:dp%1p%2p%3p%4p%5p%6p%7p%8p'2g00V4S10g00N0S11g002mS12g002HS13g003RS14O1O1O1S15O1S16g01\US17Q15f0g01]BS18Q15g009fS19g01?lS1:O3S1;O3S1<g01KRS1=g00j;S1>Q1=f0O2S1?g00=@S1@Q1=Q!sx%1Q1;O3f0O3!s:$!s@-3!s@-@Q10Q11Q13!s%4!t|+A!s,%B!s,%CO1S1Dg01]eS1Eg01_<S1Ff4O2S1Gg00WkS1Hg00?VS1IQ1=g01`VS1Jf1g00]1S1KQ19O1g011DS1LQ1Jg01b5S1Mf4!s=$cRS1NQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!uR02!uR$S1Og01L2S1PO3g01e1S1QQ10f0O1Q10f1O1g007mS1R!uy%f2O1f1!v1&g00=ZS1Sg00MFS1Tf3f2O2Q!s/$1O2O3S1UpB1000!sc$SQ1Tf2f1!sI%2f!tr$!s}&3O1!sA$3!sV%S1VQ1U!sB&4O1!t$$!sB&g01eOf2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1WQ!ua3Q1V!vJ$1!s+$2!s+$3S1Xf0Q15f4Q1;Q1>Q1Sg01f3g01g3Q1TQ1Cp,5mbaseO2S1Yg01gP!s>'2spO2S1Zg01gmO2S1[O2S1\O1S1]O2!v4%p,4VTOPQ1]O3S1^eS1_Q1^!t8'05US1`Q1`p,3uspp,5CHEADO2p,1WO2S1a!sn-STR0Q1aO3S1beS1cQ1b!sn+jUS1dg00k5p,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1eO1S1f!t2,1WQ1fO3S1geS1hQ1g!t/%Q!t&$l7!sp;3S1iO1S1j!t|-LSTRQ1jO3S1keS1lQ1k!ss/m?!tw+!sz/O3S1mO1S1n!sq,!v2%Q1!t6$oeS1pQ1o!sr/nCS1qg00nf!ss22S1rg00ofS1sQ1sg010ES1t!}x%uO2S1vO1S1w!uw-GQ1wO3S1xeS1yQ1x!t6-10dS1z!#30&!~m&{Q1Lg011`S1|Q1{O1S1}Q1sQ1tO1!t\&g012@S1~!sE%20O4O2S21O1S22!tH,2L1Q22O3S23eS24Q23!tI+Q1zQ!t7$Q1}Q1t!s}&Q!sp'5O1S26!sp/0Q26O3S27eS28Q27!sp1}!v=,29O1S2:!w}-envcQ2:O3S2;eS2<Q2;!sd5argvO2S2=O1S2>!sd-argcQ2>O3S2?eS2@Q2?!sd'!|A%3to!tF$A!s[-utopQ2AO3S2BeS2CQ2B!s['Z!sM,3uspQ1ZO3S2DeS2EQ2D!}f+2`S2F!yf&O1!v$-RZQ!s?/3S2GeS2HQ2Gg014<S2I!xQ$!xj'g00E`S2J!ub$rO1S2Kg001jS2L!#8Z+S2MO2S2NO3S2Og014cS2P!t|$S!sp%O1Q1Sf0i241xpB0124!s>-!u#%5H!s9%!#5=$O1i251y!sR$5!sX%p,1G!zL%>!tj&O2Q1w!t#$!sz&2NO1g015fS2Qg016KS2R!tU'!wt%d!sU/!s`/R!xA+f0O1O2!sI'vQ2Ng016jQ2R!s%&!sw,q!sz'dQ2Jg017PQ1rQ2K!sr&2KO2Q1uQ2M!s7'!vE$SOBO<O<f7O4S2TQ!vP$83S2UQ!{h%Vg001NS2WQ19Q22O2S2Xg018XS2Yp,3apcO1Q!sD$g019;!s9'O2S2ZQ2UQ1eO1S2[!sI%Q1fO2S2\Q2UQ!{}%]!s?&26O2S2^!sX$iO1S2_!sX'jO2S2`!s?$mO1S2a!s?'nO2S2b!sq$!{N$c!sq'>O2S2d!s?$!|M$e!s?':O2S2f!sq$!yS$g!s?'KO2S2hg01hjQ1YQ1[O2S2ig01iLQ1Rg01;cS2!sA+!y1%Q1\Q1YO3O2Q1R!so$[Q1Y!sD0[O3O!vP$k!s5$Sg019YQ2KQ2Mf2O3S2l!tO'MO2!s1'NO2S2m!#<w%2ng01=?!sZ%O2S2og01=`S2p!t5&2MQ19O3O1!s6'KQ1`g00_`Q2Mg00Ci!sb'O2!t&$!#=z'2qg01>9!sE%Q1>g01>`g01?FO2Q2j!te'eO3S2r!uY$mQ2jQ2N!st&S2sQ1:g01@H!tm,teS2uQ2t!|W+N@g01AeS2vg01P^g01OL!s@%R!v0&SE!s-&f!}v%2g01P5S2w!sj$!#7O$O2O3Q!s8&tO2O3g01TDO2Q1~Q2vO1O3Q1|!s0$g01U0S2x!sz%UNS2yQ1Sf2O2f1g01BQS2z!~I$O4g01BoS2{!s5$g01UlS2|g01D1S2}!s;'D\S2~g01E;S30Q30g01E[S31g01ifQ!sN&Q2~Q!sD'F;S32!s?7jJS33g01F_S34!tm%VPS35!uK$4!um$X9S36Q!s9&!#4}%2O4S37g01HTS38O7g01jj!t-4Q33O5O6g01W3S39Q30O1Q!tV6Q31Q37Q38O7O8g01J>!sI+31O2S3:g01J`f0f2Q1>Q1=Q1P!{9&=g01LRf0!#E;$PO3dg01M!#4U$9f1O3O4S3;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#DO$9i2:4__x!#5E$:!#5-&!tJ&kNf0!#F<$P!#F6%Sf1!#En+pB1129!s+$:f0Q1TQ15Q1;O2S3<!s4%fRO2fOO3i2;7__arith!tS$;!}h'!sK$QO2Q3<O3ei2<2H1!sH$<i2=2H0!s2$=i2>1H!s1$>i2?6__sat9!s6$?i2@2z8!s2$@i2A2H!s2%Ai2B5cstr7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!tv%Hi2I!s5$!ty%Ii2J4cstr!s4$Ji2K6heq_G!sD%Ki2L!s6$RZ!s6$Li2M7heq_us!wr%Mi2N8!s7$to!s8%Ni2O!s8$argc!s8$Oi2P!s8$env!s8%Pi2Q!s}$L!t5%Qi2R!s6%!tr%Ri2S5!tU$!s5$Si2T9heq_CHEAD!s9$Ti2U!sz$LSTR!s8$Ui2V!sZ$W!s5$Vi2W!sG$STR!t3%Wi2X!s8$VTOP!s8$XO!v^%>!xK$6f3Q18!y$$9!#4c$kkS3=!s7%O2dO3O3g00UVS3>Q16Q1;!s+$!#No$<!z0,DQ1EQ1F!zE%HQ1I!#Of'2S3?!zI$120i2Y1r!{&$Y!sj'7!zL%Q1;O3!su&>Q1DQ3?!#=s%0f4!{E$!y9%>!s:%!sd'Og01lNS3@O3Q3>Q1J!s<$Jg01lnS3AQ1Mf3O1Q1uO2g01mNS3B!tg'!#QM0!sa$!u>%G!u7%!#Om$i2Z1e!tB$Zg01nif3O1g020RS3C!t++s!s%|uO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO2Q!v{%4!v{&!w=$?!w\&!sA%5!sA&!#Wg0!sB%7!sB0!yU-8O2S3b!yX'=Q1Jf1Q!wz;!wf%[2H!#Rp$[!#VH'!t3%6!t3&S3c!yo%!#DE%R!sL+f1f0O2S3d!{-+2R!#UD$S3e!#>K%3f!s>&1f0O3S3g!sd,2f!{D$h!sd$S3i!#VQ%3i!sX&3f2O3S3j!#Uu&20j!t@%f1!#Us8\1m!z%$\!#Ua$!u#&3f!uU$\!#UM$f0Q1Mf8!uR$!tx%k!t=%!s=,O3S3l!{u$Dp,2sp!v}$!w'-:!w?%i2]1b!t8$]g00`=S3mQ16g00_:S3n!}M$dQ1Mf9O1!}}%o!~Y'6f0!#3;%2MQ1:O3S3pO3!~6&3>!t[$u!s+$@Q16Q!ss'!#I$$S3qQ!sU+3Q1WQ!#Wo%!sN+!{]$O2S3rQ3p!#NC,5Q3pO2O2!#4o+!tk$f0O6f9g021MS3s!t}$!tu'9!tu/Q!#5,$2M!#5,%!v@$6!t1$!#5$,3@O3S3tQ!~=%1O1Q3!#Wp%!w%%2!w%&!vp03O2!#YJ$!#5>$[i2^3Hlt!s3$^!#5Q$!#5L53p!#5L$!#4l$CQ1MQ3pO1S3u!tB/3u!t>&!x>+!#5o%[!s+$^!#5{%:f0f7f6f1O9!v<'!|S$3BO2g023:O!#<C$[!#6E,[!{2'cQ!#6@'D!wM$CQ19O2S3v!yR,3bf0!w|&]!|Y4d!sg%2pQ3eO1!|I'w!s7$gO!}N+h!v}&x!|9'x!sH$j!sY'g024^!|2?!tM$!#Pw%!|,'w!w#$5!s+$4Q3k!sy$lO1Q!{6$Q!zu,!wt'!~R$yQ3v!zr/!yD%6Q3t!s:%f!s`$!yf0!w~+o!w~-1Mf:O1!v/'!sL/q!xL0f!y_&!#Kf$2Rf2!xE$!v:&!ti&!|9,3O1O2O2!ts&1!w~$!yc,f0!t91!|G+t!|G%z!yo2t!tJ1Q1t!tK'3m!sm$P!s+$=p-0f0g01<?g01ZJS3{n0112]!#6p&!#;O$!|Z$@f2O6Q3{g025BS3|!u='8!yS%g025a!y^'O3S3}Q3}O3f0O2!#?d,!um+z!ua&d!{@5!vv4!uc+sf0!#4I$!ud,S3~!ug$s!}p+S40!un-s!}v+O1S4!w}$3~Q40Q4!wN9Q1s!wQ$!wS@3!tn;!wV%1O2S42!wX2!sB%!w]3!s<&!y/'!}E%}O2S4!#3v/Q42!vNX!vQ+S44!vV245!te'!vY$O1S46!v^&7!to1!va$O1S48!vf+9Q2RQ45Q47Q49!vf;!vi+S4:!vnPr!vY2!#5t$S4;!tf-!#5z$S4<O1S4=Q!zM,!tT%r!t;&Q!#i9%!#hO$!#gL$!#f]$!#eo$yQ1xQ!#cH$!#b\$!#a|$!#aD$!#`m$!#`M$2HQ2GQ2TQ2OQ2IQ4=Q!#Vv-2MO3S4>O1S4?g026TS4@Q4<Q4>Q2PQ!#]1%@Q2RO1!v:$!#_I%2RQ2Rg027!#Ac$SQ1d!#ll$!#<$$3Q3gg027Z!#5w$!#4k%!#5c%S4A!#]Y%2S!s/+O<O3f>O4Q4?!tt$;Q2j!s@$LQ1BO1S4BO2S4C!tc,3CQ1dQ2jg028=S4D!sy,3aQ4!#cb&!s]%EO<f@O4Q4CQ2VQ2XQ!#^4-ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ!#[M&Q2lQ2nQ2oQ2qQ2rQ2sQ2uQ2tp-0!#Ww&!#Wu&Q!#WT%Q!#WM%Q2|!#U&6g01WUS4F!#UF8!#U]9!#W'%GJS4GQ!#aF&4HQ36Q4HO4!#U{$6Q!#VL%g01YfS4I!sr7f2O6O8Q3:Q3;pB212!#<s$!#L:$8i2_4__p!#U:$_p-0Q4>Q3{!#;R$f1!#Tm,_f0Q3{fA!#6<%;Q3{e!s0$<!s+$=!#=k&212?!s+$@!s+$A!s+$B!s+$C!s+$!#PW$E!s+$F!s+$!#P|$!#Tf$I!s+$Ji2`4Hlt!#PP$`!t0-K!s+$L!s+$M!s+$N!s+$O!s+$!#Pn$Q!s+$!#QU$S!s+$T!s+$U!s+$V!s+$!#Qd$X!#@W6!#4m>44O1S4J!#4i2K!#4i%46O1S4L!~}&M!#4e/48O1S4N!#4a'OQ2RQ4KQ4MQ4O!#4a;4:O1S4P!#8MW3D!#8H$Q!#4m03D!#8C13D!#8>&!#832Q!#83X4JO1S4R!vD3S!vD'LO1S4T!vD&U!vD1NO1S4V!vD+W!vD$SQ4UQ4W!vD=PO1S4X!vDYE!vD%Y!vD2E!vD3E!vD;Y!vDZRO1S4Z!vD3[!vD'TO1S4\!vD&]!vD1VO1S4^!vD+_!vD$[Q4]Q4_!vD=XO1S4`!vDYF!vD%a!vD2F!vD3F!vD;a!vDZZO1S4b!vD3c!vD'\O1S4d!vD&e!vD1^O1S4f!vD+g!vD$cQ4eQ4g!vD=`O1S4h!vDYG!vD%i!vD2G!vD3G!vD;i!vDZbO1S4j!vD3k!vD'dO1S4l!vD&m!vD1fO1S4n!vD+o!vD$kQ4mQ4o!vD=hO1S4p!vDYH!vD%!#Ke0Q3H!vD3H!vD;q!vDZjO1S4r!vD3s!vD'lO1S4!#Kp$S4u!vD1nO1S4v!vD+w!vD$sQ4uQ4w!vD=pO1S4x!vDYI!vD%y!vD2I!vD3I!vD;y!vDZrO1S4z!vD3{!vD'tO1S4|!vD&}!vD1vO1S4~!vD'5!t6$4{Q4}Q50!vD=xO1S5!#LQX3J!vD$5!#LL13J!vD3J!vD:5!#L7Y4zO1S53!vD254!vD'|O1S55!vD%56!vD1~O1S57!vD+8Q2RQ54Q56Q58!vD<51O1S59!vDYK!vD%:!vD2K!vD3K!vD;:!vDY5!uW$;!vD3<!vD&55O1S5=!vD&>!vD057O1S5?!vD+!s>$5<Q5>Q5@!vD=9O1S5A!vDYL!vD%B!vD2L!vD3L!vD;B!vDZ;O1S5C!vD3D!vD'=O1S5!#?v$S5F!vD1?O1S5!#9E&S5H!vD$DQ5FQ!$/N%!vD8AO1S5I!vDYM!vD%J!vD2M!vD3M!vD;J!vDZCO1S5K!vD3L!vD'EO1S5!tT%S5N!vD1GO1S5O!vD+P!vD$LQ5NQ5P!vD=IO1S5Q!vDYN!vD%R!vD2N!vD3N!vD;R!vDZKO1S5S!vD3T!vD'MO1S5U!vD&V!vD1OO1S5W!vD+X!vD$TQ5VQ5X!vD=QO1S5Y!vDYO!vD%Z!vD2O!vD3O!vD;Z!vDZSO1S5[!vD3\!vD'UO1S5]!vD&^!vD1WO1S5_!vD+`!vD$\Q5^Q5`!vD=YO1S5a!vDYP!vD%b!vD2P!vD3P!vD;b!vDZ[O1S5c!vD3d!vD']O1S5e!vD&f!vD1_O1S5g!vD+h!vD$dQ5fQ5h!vD=aO1S5i!vDY!}_$S5j!vD2Q!vD3Q!vD;j!vDZcO1S5k!vD3l!vD'eO1S5m!vD&n!vD1gO1S5o!vD+p!vD$lQ5nQ5p!vD=iO1S5q!vDYR!vD%!#cY13R!vD3R!vD;r!vDZkO1S5s!vD3t!vD'mO1S5!#e/%5v!vD1oO1S5w!vD+x!vD$tQ5vQ5x!vD=qO1S5y!vDYS!vD%!#o+13S!vD3S!vD;!#meXQ5sO1S5{!vD3|!vD'uO1S5}!vD&~!vD1wO1S60!vD'61!vD$|Q5~Q6!#mq;Q5yO1S62!vDYT!vD$63!vD2T!vD3T!vD:63!vDZ{O1S6!#mW26!#mW&5}O1S6!#mS%6!#mS060O1S6!#mO'69Q2RQ65Q67Q6!#mO<62O1S6:!vDYU!vD%;!vD2U!vD3U!vD;;!vDY64O1S6<!vD3=!vD&66O1S6>!vD&?!vD18O1S6@!vD+A!vD$=Q6?Q6A!vD=:O1S6B!vDYV!vD%C!vD2V!vD3V!vD;C!vDZ<O1S6D!vD3E!vD'>O1S6!#]|$S6G!vD1@O1S6!#WK&S6I!vD$EQ6GQ6I!vD=BO1S6J!vDYW!vD%K!vD2W!vD3W!vD;K!vDZDO1S6L!vD3M!vD'FO1S6!#FZ$S6O!vD1HO1S6!#@%&S6Q!vD$MQ6OQ6Q!vD=JO1S6R!vDYX!vD%S!vD2X!vD3X!vD;S!vDZLO1S6T!vD3U!vD'NO1S6!{8%S6W!vD1PO1S6!t_'S6Y!vD$UQ6WQ6Y!vD=RO1S6Z!vDYY!vD%[!vD2Y!vD3Y!vD;[!vDZTO1S6\!vD3]!vD'VO1S6^!vD&_!vD1XO1S6`!vD+a!vD$]Q6_Q6a!vD=ZO1S6b!vDY!v{$S6c!vD2Z!vD3Z!vD;c!vDZ\O1S6d!vD3e!vD'^O1S6f!vD&g!vD1`O1S6h!vD+i!vD$eQ6gQ6i!vD=bO1S6j!vDY[!vD%k!vD2[!vD3[!vD;k!vDZdO1S6l!vD3m!vD'fO1S6n!vD&o!vD1hO1S6p!vD+q!vD$mQ6oQ6q!vD=jO1S6r!vDY!{Z$S6s!vD2\!vD3\!vD;s!vDZlO1S6t!vD3u!vD'nO1S6v!vD&w!vD1pO1S6x!vD+y!vD$uQ6wQ6y!vD=rO1S6z!vDY]!vD%{!vD2]!vD3]!vD;{!vDZtO1S6|!vD3}!vD'vO1S6~!vD%7!$79/Q6xO1S7!$7='72!vD$}Q70Q72!vD=zO1S73!vDY^!vD$74!vD2^!vD3^!vD:74!vDZ|O1S75!vD276!vD'~O1S77!vD&8!vD071O1S79!vD+:Q2RQ76Q78Q7:!vD<7!sR$;!vDY_!vD%<!vD2_!vD3_!vD;<!vDY75O1S7=!vD3>!vD&77O1S7?!vD&@!vD19O1S7A!vD+B!vD$>Q7@Q7B!vD=;O1S7C!vDY`!vD%D!vD2`!vD3`!vD;D!vDZ=!$A42!v>'?!$?@67A!$?@+!$;f2!s|/C!$@}/!$;xz!th/!s%~sf!${3$7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7c!wW$S7dO1!v0&1SQ1`!s%~1`Q1dfAO1Q2L!$je%!s0~!s0~!s0~!s0JM!#3h$eQ4@Q7!$CL%!x-%f0!sN,!}~$4S7fQ!s%~f!xC&O1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87!vS$!$G&?4AQ7cQ87Q2QQ!$}]/s!sL$dQ7fg028_S88Q7bQ86!sO>Q88Q7aQ85!sJC`Q84!sJC_Q83!sJC^Q82!sJC]Q81!sJC\Q80!sJC[Q7~!sJCZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJB!#>T$Q7g!sNAfA!#;q&!%39'!$/@$<!s$a!$TM47eQ2I!#CC%!s%~sf!%I8$89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8!#e]&j!#@`T!s%SdfB!#A8~!#A8~!#A8~!#A8Q4BO2S8X!$\,4Q4DQ8WQ!#@UU!s%P!x5%O1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO!#>$B8VQ8!#:hB8UQ8!#:hB8TQ8!#:hB8SQ8!#:hB8RQ8!#:hB8QQ8!#:hB8PQ8!#:hB8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:dAQ8EQ8f!sJCDQ8e!sJCCQ8d!sJCBQ8c!sJCAQ8b!sJC@Q8a!sJC?Q8`!sJC>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJB!#=a$Q8Y!sNAfB!#;1&!#@P'!$#F$<!s$a!$l|%!$lq'8X!$lqPUfIO!%LI%Q1dfI!#9N$!$m/[S!$m24x!sZ$!s+%!$m>$f1!s6EyQ1Sf1O2O4O4O4f!$mz'O4!$m|A!$m`?Q!$m[$19O2g01Gm!%E],2!s%'4O1!s$&2S8x!$my%!$mw&!tCWg01YCS8yQ1SQ!s+~!s+~!s+$x!v[&!#?['S8zO3Q!s'~!s'bS8{g01I4!u-&4BO2!x<J!$tRUQ8{!$tB9Q!$t=93O6O8O8!$tA<pB0129!s+$_!|k&!}^$f0O!#Hi~!#Hi&f!#Hd~!#Hd~!#Hd~!#HdT!#gp~!#gp+f!v'~!v'j!s0~!s0iMO3!$~0+4!$~0'!s+/!%T'&!$~B$Q1dfTO1f:fAfBO!%R8$!$~M9i2a7__sat1!$}`$ai2b2z!%=u$bi2c2H!s2%ci2d5cstr!%S[$d!s+$!$~sS!s+$!$~k~!$~k5!s+$3f0O1n0112301020111123!%vG&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%jM$212!s+%0f9!%Ob'!s7$!%S=%Q3?g00clQ1I!%LH$6!t8%!sz$!%M=$101f0O1!s\-]!s+$^Q1LQ1J!%ak'!&58,g029!%b+&!t@%0120!sz&1!sz2!#>J$]!$1w%3y!%U>$g02:hQ1Nf0O2O2O3!%c:$Yg02<G!t{$NQ1FO3eo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#02Np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g02Tbg007mS10g00=@S11g02VFS12g00V4S13g00N0S14g002HS15Q!s%1g003RS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g02VhS1?g02W_S1@O1g01W3S1AQ!sH%BO3S1CQ10Q11g011`S1Dg02LJS1EQ1=g02Y=O2O1S1Fg02Z5Q!sj%2ZiS1GO3S1H!sb%Q!t:$\LS1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg02]@g02^:S1M!s\$O1S1Ng02_1S1OQ1Kg02_NS1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg02`LQ!sn-Sg012@S1TQ!t=%UO3S1V!sV/aB!sV/WQ!sI%X!sI/b<S1Y!uG&!sD$Z!uG-!v_$[g02c4S1\!sL&T!s>&]O3S1^!vw'0=ZS1_g02d4!tB/`p,3limO3S1a!t#'=g02dk!sL/bp,4brk0O3S1c!sM/e`!sM/d!sM-e!sM/f[!sM/fp,5mbaseO3S1g!sK$_g02gVS1h!xL&09fS1iO3S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!tO$CQ1ug02i3!x/&p,1Ag02jVS1vg02H6S1wg02koS1xg02mLS1yp,2fsg00?VS1zp,3cs0g01_<S1{g02niS1|Q1@O<S1}f!t1&!t:$HQ1tQ!s:%!s1%0Q1JQ1s!s:&!s1%0Q1RQ1r!s:&!s1%0Q1VQ1q!s:&!s1%0Q1XQ1p!s:&!s1%0Q1ZQ1o!s:&!s1%0Q1^Q1n!s:&!s1%0Q1aQ1m!s:&!s1%0Q1cQ1l!s:&!s1%0Q1eQ1k!s:&!s1%0Q1gQ1j!s:&gQ1jg02=m!v]-p,2php,3IMGO4!sW$0g001NS1~Q1ig02?GS20p,1AO1O2S21Q1~Q!s7'g02@cS22!sE,3O2S2!sn%~Q!s?'g0062S25g001jS26Q15Q!#3|%27Q26Q1:O1S28O2S29O2S2:!z,'_g00E`S2;!tA+Q!se&!s%2;O1S2<O1S2=!s~%>!s,%?O1S2@O2S2AQ!zA$2B!t#%Q2;!tn+Q!sH%C!sH&DO2S2EO2S2F!z6%24Q2F!vb%!s1&0Q2:Q2E!s:&!s1%0Q2BQ2D!s:&BQ2Dg030!sS$!v,4MFS2GQ1<!|q'2S2HO2!sK$Hg005US2I!sV-31gO2O2O2S2J!u5-H!u/&K!u/&L!t}&JQ2L!tU&JQ2Lg033E!t8'1!t[&1iQ2HO2S2Mg01;cS2N!sv$5Q!wX&!vo$OO2S2PO2S2Q!t%&MQ2Q!t%&MQ2Qg034!#3p$~g02B?g02CYp,1AQ!|z'O3S2RO1S2SQ2Ig02E;S2Tg01gPS2U!wH-!yy-VO1S2WQ2Tg02FYS2X!s=%YO2S2Z!vB$YQ1wO2S2[!td&ZQ2[!td&ZQ2[g036D!{J-Q1vQ1wQ1xQ!~m&!tl+Q1{Q!~^$g037gg02<GQ1zg039Kg03:jS2\!u=&1O1Q1{O3eg00j;S2]Q1Dg03<DS2^!#7N$2^O1O2!#7s%2^!w~$=eQ!sh1!sM&3eg03?Cg03@e!tw&!tF%BK!u#%y!tq-@Q1|O6g03Ci!sq+4eg00UVS2_Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2]!sJ%O2S2`Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g03EA!tU%Fc!t8'Q1@O3eQ2]g03H=S2a!v_$!u^%2ag03Hk!sv$!s=%3eQ!t`1g01KRS2bg01lNS2cQ2cO3S2d!t{&!#=n$pB1000!t|'dQ2`pB0000Q!#>;%fqO6!t>$bg03I^!ti+2cO3Q1J!se%!tH%LQ1QQ1Lg03K<S2e!s7$L!#3T&Lf1Q1OQ1KQ!#>A,f!za$fO3Q10g03KVS2gQ1Kg03L7S2h!zU%!sK%i!sI%M`S2jg010dS2kQ1Kf0!vZ$N:S2l!{+,m!{}'3OVS2nf0!y#$Q;S2o!sK,pQ!t;$!s%$~g03R[S2q!|7$3S8S2r!~?&sQ2rO2S2tQ2GQ1<g03TQS2u!#A7$f0O3O2S2vO2i212iv!vg$1S2w!u+%x!#3A&yO2i222rx!sG$2O2i231l!s3$3g03TnS2z!#4\,Ug03VPS2{Q26g002mS2|Q!s%A!#7{&}O1S2~O1!s$3S30O2p,4VTOPO2S31Q1~!s5&!uP%!#?2'2S32O2S33O2S34!#5J'!sS+@O2S35!#5N$36O2S37Q10Q34Q36Q!xf4Q1QQ!xQ$2yO2!ut%S38O2S39f!s[$10Q31Q33Q36Q39!yg%f!s:,g03WLS3:!v<-{Q!to%;Q1~Q32g03XlO2S3<O2S3=!#7K+!sA$YhS3>O2S3?!u$&!u5$A!tE$=Q3@Q!tV%=!s7$;Q3<!s:%!tV,!s:&g03Z`!#=S>2jg00ofS3BQ3Bg010ES3C!w@%DQ!z\-3EQ2jQ!sL$!s%UDO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3Q!x}1Rg03\:S3S!th,T!#7z$3EQ3T!v6&EQ3Tg03]VS3U!wC$!#>A7!s%:2|!s/$!zX%3VO1S3WO1S3X!z]5!tf,YQ!}\-3Zg03_;S3[Q1LQ38!#JS%g02RdS3\!yy,1QO3!wL$!~2$!#3B&!#K&+3]!wj%Q2kQ1K!s>'2S3^!wb0_!yz'n!sI'1!t]0`!t/'w!t%-aO2S3bO2S3cO2Q2]!ta%O2Q3\Q3]Q3c!#5u$g01N@S3d!#L{$LjS3e!#3L$g00_:S3fQ1<Q2U!|v+6!w,O!w&&gO1S3hO1S3iO1S3j!w%9kO2S3!|A$mQ!tE&!t;'2?O1S3nO1S3oO1S3pO2S3qO4S3rQ!u1$Q!u+'!s`'IQ3lQ!sN%sO2S3t!sy,!sn%uO2S3vO4S3w!#N8$3xO3S3yQ1LQ2ii24!vg$!~y$4g03_US3z!x3/Q3rQ3xQ3\Q2NQ1i!#7-'`6S3{!tZ'rO3O2S3|!#Kt%!#C-'G!tY$u!sM2}Q2@O2!~o&~!sX03|!sB-4!#Dn2Q3}O2S4!#CP&2s!s7&!#Dn$IQ3}Q!tR$!#CS'!#7F'!{e$43O1S44O1S45O1S46O2S47O2S48O2S49O2S4:O2S4;!y_$g01>`g01?FO2S4<!yf$~Q4;!yf$_Q3lQ1_!u0+f0!u//=i251z!vs$5S4>!zT$_g01f3g01g3Q32Q2U!#8G&2spO2S4?g01gmO2S4@O2S4AO1S4B!#B5%_!zU'4BO3S4CeS4DQ4C!s~%Q2IQ2Ip,3uspp,5CHEADO2p,1WO2S4E!si-STR0Q4EO3S4FeS4GQ4F!ti'0jUS4Hg00k5p,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4IO1S4J!t2,1WQ4JO3S4KeS4LQ4K!tr&!t&$l7!sp;3S4MO1S4N!t|-LSTRQ4NO3S4OeS4PQ4O!ss/m?!tw+!sz/O3S4QO1S4R!sq,!v2%Q4RO3S4SeS4TQ4S!sr/nCS4Ug00nf!ss22S4VQ3DO2S4WO1S4X!u`-GQ4XO3S4YeS4ZQ4Y!sw+Q2kQ13Q14Q18O1S4[O1S4\g011DS4]Q1DQ4\O1S4^Q3BQ3CO1!tC&Q1T!s@&_O4O2S4`O1S4a!tA,2L1Q4aO3S4beS4cQ4b!tB04\Q4]Q4^Q3C!sx'!sp'dO1S4e!sp/0Q4eO3S4feS4gQ4f!sp1^!uw-hO1S4i!w_-envcQ4!{O$jeS4kQ4j!sd5argvO2S4lO1S4m!sd-argcQ4mO3S4neS4oQ4n!{-'!{v%3to!tF$p!s[-utopQ4!xK$qeS4rQ4q!tA'?O2S4s!sP'3uspQ4?O3S4teS4uQ4t!}4+2`S4v!yK&!#Kx'_p,2RZQ!s?/3S4weS4xQ4wg014<S4yQ4Y!xf-2;Q4HQ4VO1S4zQ27O2S4{O3S4|g014cS4}!~y$!~|&O1Q1_f0i261!#EW$6!s>-!th%5H!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%]!tS&O2Q4X!t#$!sz&4{O1g015fg016KS4~!tR'!w]$4H!sR/!s]/~!x&+f0O1!#DT%6Q4WQ4{g016jQ4~!s%&!sw,U!sz&4HQ2;g017PQ4VQ4z!sr'zO2Q3DQ27!xI'7O2S50OBO<O<f7O4S51Q4|Q4yQ3T!#@h%3XO1S52Q4HQ!#AM'1S53O2S54Q4}!tP&2j!uC$~g03`SS55Q3RQ5!#>7$_Q52O2!sd+Q53!s='3O2O<S56f?O4S57Q54!tI$E!tI$7!u=$l!tA,8O2S59!tA5Q55!uL&50!sW+Q58!t4'!s^$:O<S5;fAO4S5<Q59g0183S5=Q!~,$5>!#W&%4aO2S5?Q5=!ud0@!sE&!um%Ag018XS5Bp,3apcO1!sD%g019;!s9'O2S5CQ5=Q4IO1S5D!t-'JO2S5E!s?$dO1S5F!s?'eO2S5GQ5=!uj0H!tG'!u;$I!s^$MO1S5J!s^'NO2S5K!s?$QO1S5L!s?'RO2S5M!s?$lO1S5N!s?'mO2S5O!s?$hO1S5P!s?'iO2S5Q!s?$VO1S5R!s?'zO2S5Sg01hjQ32Q4@O2S5Tg01iLS5UQ10Q2N!s?'!|A%Q4AQ32O3O!#?a$~Q4@Q32!sD/4@O3O2O2S5VQ4A!}#%9YS5W!#\6$fkO3S5X!tP&2!t@$Y!s4'KO2S5Z!#KU$S5[Q5W!#_v,!sQ$\Q21Q!sW,AO2S5]!#U-&!s]%^g01;;S5_!{v$!v~$`!#B+&!{~$a!sd'8O2!s?'9O2!sl1b!sK'!sY$cg01<?S5dg01<[S5e!t&%f1O3!#VA$i282Ha!~'$8S5fQ5cQ5d!si'!t'/!sF$gQ5W!}u$7f6O3S5hQ5c!wZ'{O2S5i!tU'jQ5W!#QC/5k!sO%!#R<'!v+,35O2S5l!u>1mQ!v#&OO2S5nQ!ut,O!ut,P!ut3o!u7&!u_&O!u_,!uY'p!uY1P!uY3qQ5WQ32Q3>O2S5r!tq'!yA$!s1%>!s1,?O2S5s!tQ1t!xl$!#dh/5u!t='!#g0'!xz-CO2S5v!sk1w!tT$l!se&x!t>'lO2S5y!sb-;!sK,!{z${!sm1|g01=?S5}!sM,~g01=`S6!#Gt'@!#Ec$61O1S6!{v'3lQ2Ig00_`S63Q2@g00CiS64!sn+65O2Q5zO2!#]4&S66g01>9S67!sK%Q4<!wm'@O2eS68O3S69Q10Q5{Q2NQ5z!s@$O2S6:g01?lS6;g01@HS6<!t6,=eS6>Q6=Q5}!vt26?Q!t~+!s@,IQ!u#$Q64!sU3@O2!w3$!u$,AQ67!sL/Q!tr%B!tr$vQ2NQ2C!tr+CQ6;Q6<!s|3DeS6EQ6DQ5}!yM+6FQ!v~+3>!v~$O1!s6'2!tr&3>Q64!sY'O2!yc$!ti,GQ67!sC%!vf,3>O2eO3S6H!to$sQ2NQ3?!sf&S6I!to&!tT+JeS6KQ6JQ5}!}A06L!vW+!s>+!vU,!sQ1MO2!}V$!th,NQ67!sJ,!vQ&O!t`$l!t`$5!vQ+P!t`%!sx1QeS6RQ6QQ5}Q!#AM&6S!vO,27!vO14z!tl'7Q64!sY'O2Q4{!te/TQ67!sC%Q4<Q5a!vG$U!te$iQ2NQ4{!s^&S6V!vG&!tL+WeS6XQ6W!yz$!#7^/6Y!yz-0!yz7!sU/O2Q2A!tc/Z!yw$0!yw3[!te$]!yw$A!vL+\!yw'!tP1]eS6^Q6]!tk$!#o8%6_!te-H!t_1!sI'`O2S6aQ2K!t_/b!t_$H!tY,c!tY$Z!tY$K!tY+d!tY'!ss'eeS6fQ6ep-0p-0Q!#Ch'!s%>3dg01AeS6gg01N`S6hg01OLS6i!#<J$R\S6j!s1%SES6k!s1&fS6l!#Xx$2S6mg01P5S6n!sw$PO2O3Q!sf$Q!s9&MO2S6o!s:1LO2S6pQ!t'$Q6m!s='HO2S6qO3S6rO3O3O3Q6h!s_1QO2!s7'!sb+o!t@3IO2S6s!s4'!#NW$O2S6t!s{%g01P^S6u!s['t!sP'CO2S6vO3S6wg01TDS6xO2S6y!yL$1TQ6gO1O3S6zQ1D!s3$g01U0S6{!sm$!s+3g01BQS6|Q1_O1f2!sA'!s6&<g01UNS6}Q1_f<O2O4O4f<!sl1!sQ&7Q!sL%9O2S6~!sM%!sA%!s[7!sQ$5O2S70!sO/!t&:<!sW&;O2S71!t&3O4f1!t+63O2S72!sx:8!sK&:O2S73!t|H6O2S74f4!sO,S75!tX3S76g01BoS77!s<$g01UlS78g01D1S79!s;'D\S7:g01E;S7;Q7;g01E[S7<Q78Q!sL&Q7:Q!sB$Q7<g01WU!s?:F;S7=!sB;_S7>!xT%GJS7?Q1_!}>%7@g01X9S7AQ!s<%1iO2S7BO4g01HTS7CO7O6S7DQ1AQ7;O1Q!t29Q!t,'VPS7E!so$!#c$$7O1S7F!{8$7GQ7Ag01YCS7H!sT%X`S7IQ1_Q7@Q!s]+!#bq%}O1S7JO1O1!}\$!sE%3XO2S7KO3O4Q!tj$8S7L!tj,!vS;CMS7M!sB:YfS7N!sB7f>O6!ue@!tb&2|Q3WO1S7OO2S7Pg01I4S7Q!uG02|Q3gO1S7RO1S7S!v-%T!u;'7S7U!u;B!s=<!w`I!t[&7FO2S7VQ7AQ!wI$Q!wD52|Q!ts%W!ts%XO3S7Y!sF&4!|[$Z!wE0[!u0D!w@8Q!w;:?!w;I1!}=$\Q7QQ7@!t\&S7]O7S7^!vi~!$6%$PPS7_!tZ$G!|E&3kO2S7`O3S7a!v|<2|Q!xi%O3S7bQ7\O3S7c!vi+!u,[!vK@Bg01GmS7dQ7a!t8&!t6D!swAQ7d!w9/e!z>J!s^%\!s^+fO8S7g!ulF!s|@P!w3$B!s|+h!sua!#5o$!#q9H!#|r+5!s+`!st+15Q7O!#qq6!s$aS7iO2S7j!wF$!zF+!#79%k!vX+l!vXaK!wO2m!sua!|l%j!|l'0!|B%n!u:$G!{-hZ!u#2o!#4uZ!{\F!#4`$8O2S7p!t?+q!saBp!sa$V!#8r,r!|yJ\!uQ0O8O8S7sO8!s$%S7t!s1'O8O8g01J>!ss,<O2S7ug01J`f0f2Q2]Q2bg01L2S7vO2S7wQ!$25%1LRf0f2O2Q7vO3dg01M!tL$1if1O3O4S7xi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#g=$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!#iD$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#Zv$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H4__p!sC%Hi2I4__p!sB%I!#L@M61g01ZJS7y!#Me%7z!#kV%5!#NA'f!wY${f7!#N4,7|Q10f=Q2Nf8f9O2O2S7}Q!sc7=O2S7~f6!sc-80Q10f@Q2Nf3!#D3$81O2S82!sg+Q2Uf9!#:q$83!sr,>O2f5O2S84!sr'!#[{%83!#\m,f7O2S85!t;'6!sP'!th$=!#[a$87Q1~Q7if<!#d^&f!#W{$Q1~Q2UQ7i!~Q$S88f=O2Q87!#e9%1!sX&~f<f=O!#eC'f<!sc$!#]@-!s+;S89!sMGpB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q5{Q5sQ6MQ6@Q65Q3>Q3?Q35Q3!$6a&Q2C!$B@4Q5zf<f>fBfDfEfFftfvf}p+01@p+01Vp+01_OJi2J7__arith!|]$!$EM&5z!w:&:ei2K3H21!sE$Ki2L3H20!s3$Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H16!s3$Pi2Q3H15!s3$Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!tC%Ti2U3H1!tC%Ui2V2H!tB%Vi2W2H!tA%Wi2X2H!t@%Xi2Y2H!t?%Yi2Z2H!t>%Zi2[2H4!s2$[i2\2H!tI%\i2]2H!tH%]i2^2H!tG%^i2_2H!tF%_i2`7__sat!u3&`i2a!s7&!t8%ai2b!s7&!tU%bi2c!s7&!tr%ci2d!s7&!u7%di2e!s7%!vq&ei2f!s7&!tQ%fi2g!s7&!tn%gi2h!s7&!u3%hi2i!s7&!uP%ii2j!s7&!tx%ji2k3z1!sD%ki2l3H!s3&li2m5cstr!t]%mi2n!s5$!t}%ni2o!s5$!uE%oi2p!s5$!ue%pi2q!s5$!t3%qi2r!s5$!t$%ri2s!s5$!ts%si2t!s5$!u;%ti2u!s5$!u[%ui2v!s5$!u{%vi2w4cstr!s4$wi2x3RX!sA%x!s+%i2y6heq_G!s<%yi2z!s6$RZ!s6$zi2{7heq_us!#9&${i2|8!s7$to!s8%|i2}!s8$argc!s8$}i2~!s8$env!s8%~i30!s}$L!t5$30i31!s6%!u,$31i325!tU$!s5$2i339heq_CHEAD!s9$3i34!sz$LSTR!s8$4i35!sZ$W!s5$5i36!sG$STR!t3%6i37!s8$VTOP!s8$7Q8:e!$3c%3mO2S8;g00haS8<Q3lQ!$0%$!$/D$!$-A$!$,R$!$+d$!$'q$!$&[$!$%o$!$%7$!$$W$!$$$$!$#]$4xQ4wQ!#{-$!#yi$5<Q59Q5>Q5?Q5@Q5AQ!#x$,5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ5TQ!#u&&Q5XQ5[Q5\Q5^Q5`Q5bQ5fQ5gQ5hQ5jQ5kQ5mQ5nQ5oQ5pQ5qQ5rQ5tQ5uQ5wQ6?Q6AQ6BQ6CQ!#ij$6FQ6GQ6HQ6IQ!#h9$6LQ6NQ6OQ6PQ!#fe$6SQ6TQ6UQ6VQ!#e<$6YQ6ZQ6[Q6\Q!#ca$6_Q6bQ6cQ6dQ!#bF&!#<f+3dQ6gQ!#_:+q!#_x0FO2S8=Q6vO3S8>O3Q6x!#_9/8?!#_9&!#_-4!#[k%2O2S8@f3!#]i,3!sM072!sC3!#\e,1!#\J,8AQ!#\2%!#FfXGQ7d!#Gv&!#LMN!s%b3oO1S8B!#KS38CO1!s$SS8DO2!#SS&I!u@02<O1S8EO2!s9->O1S8!x2$GO3Q8GO3!#WV'S8H!#JT`j!#KH/S8I!sua\!su2J!suan!#Sj08K!#LBZq!#Z<:5O6O7S8!#_Y,!#M+\_!uy'`O3S8M!#O<&!sa@8MQ7Qg01I[S8N!xx-7O2S8OQ1<O3S8P!#MJ'!#LV+Q7uQ7!#9k$!#;i$:!s+$;!#K3$!#K'$!#J{$!#IJ$S8Q!#I<0~f2Q2UQ8DQ63Q63Q8EQ8FO2!s'$O2S8RO2S8S!#FV%3O2S8T!s[$f4O2S8UQ1~Q88!s?%V!#FM+5O2!#GW$W!s:+Q2Uf5!#HL%X!$$$$8XQ2PO2!$$&0!#F4KHS8Yf0Q2!$CE$!#E'%!#EG%fqfrfzf{p+01[O9S8!#<f$JQ10Q5yQ2NQ3l!tJ&S8[e!sC$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!t9%[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#=h$d!s+$!t^%!#Pn$g!s+$!#Fz$i!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#>|$q!s+$!#@-$s!s+$!#QC$u!s+$v!s+$w!s+$x!s+-y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#>C$!#?F$2!s+$3!s+$4!s+$5!s+$6p!#>U%[eO2S8\O6Q3~eQ3\Q40Q4:!$7E%1iO2S8]!s=$1Q49!$I>0!$K++f0!$;K%5S8^!#?4~!#?4~!#?4~!#?4y!s%2!#?C%h!#xH3!#?C$KO2S8_O3S8`!#?\0JO2S8a!s:'rQ8>!#yL3p!s/'sQ6qO3O3S8b!#@U'g01QJS8c!#{S%3S8dQ!#rE&8eQ6t!#yo'!sJ$Q8e!#@p%f!tx4p!#zB+r!tm'GO2S8g!ta%!#AI%!#y`18h!#AM>!#vo+!#w,=7O2S8iO4f8!#A8-jO4!#z0+!#At$0!sH/!s{B8O2S8kO4S8l!s~1m!#y&572!sJ1n!t'+75!s@/O4O4S8o!#BzC!#n%_!#sI,!$$N$8p!#ms,YQ7kO3S8q!#`w'S8r!#m[ZD!#b:O!#oD1TO3S8sQ!#rw08t!tZC!#Atbk!#fA08u!#Ate8!#ew'8v!suDo!#D+e!#@U$8OQ14Q1:!|W%w!tR+x!#hd}!#h%&S8y!#Cu::O6S8zO7S8{!y6M!#Ca&8p!#Ca%|!y'-}!#hK-!#BuS?!s+$@!s+$A!s+$B!s+$C!#C;$!#7=>!#dL'2!#cX+!~x$!#dL090!sP28~f!$9d-91!#Ci%6O2S9!#b_&8!#_J$93!#Cm%5O2S94Q!s6$f6Q29O2S95!#C}+!s6$6f?O2S97Q1~f8Q83!#CeE!#c,fH!#D:$!#bd$35Q32Q2C!#DF2!#?;+<fBfrfy!#DQ$Rp+01W!#D[$AS9!#\L$J!#?k-!$DA$99!#DY~!#DY~!#DY~!#DYf99eQ8;Q8\O6Q41!#DZ$2Q48!#DC3s!#D=,9:!#D=~!#D=~!#D=~!#D=l!w:$!#A>$!#A9+}Q1_f1O2S9;!#>dB!#TW-!#6\?!#<f$!#ZeW!$~IC!s%23n!#Z7D!s$AS9<O2S9=Q7@O3S9>Q7dQ!#U='!#8IB!{,&88f0O2S9?!{:$IQ9<!#FO$9@Q2Uf1!#S,$9A!$S:/<f0!#R<&{O2S9B!s~$JQ1~Q9@Q3lO2!#4K~!#4K~!#4K~!#4Kf!$u2%lO2!#4S,2e!#4J3If0!#i}&qO2S9CO2Q47!#4]&!sU'p!sU+Q3lf0!sJ1!#4~~!#4~~!#4~,_Q27Q46O2S9D!$\<+46!$\<'!ue%!#>,+S9E!$\</46!$\<39F!$\</!sh0!sF$G!#6F0!$^{&8O3S9H!#Sj~!#Sjf!#Sa2sQ!#ke$!#l7&!#R%48aO3S9I!#S>,!sF2gO3S9JQ8=!#R81!#R6,9K!#R6=8@f5!#Q@,5!#P[2!sC=!#Q]&5Q70!sC%!#Pj-!#QM+!sM+!sc0}Q1_f4O2S9L!t23!#QY/9M!#QY~!#Ox'!#Q;-9N!#O_CH!#P%d!#OTD!#jlE!#iuR7O6S9OO7S9P!#=HN8M!$:#&pO2S9QO3S9R!#Oc245!z+%S!$6v,!#M=e!#M'6!#LP'!$\%+f5O2f4!#LW-TQ1~f3Q8RO2S9U!#Ld%!z0$V!sd&6!#Ld%WQ1~f4!#M$$X!#LS+!s6$Yf:O2S9!%I<$IQ2Uf6Q3kO2!v%&[!#5;3!#LZ]!#LH+!#LE%!#ib1<fsftf{f|p+01]O<S9!#=E$JQ1~Q3s!tY$S9]!#>\~!#>\tji38!$+S%!#<u$!#NS$!#L@~!#L@q]eQ9CQ8<Q3p!#Km~!#Km~!#Km~!#Kmn!#Kj2!#8y$!#8p+!#\;[9Q!#weG9QQ7QQ!#wG,!#5/:!#ud+3p!#AF$3p!#t6&9^f!$2L$JQ9^!#Vf~!#Vf~!#Vf~!#Vfg^eO2O6!#I=+8e!#?8$O4O4Q!%Aa2wQ1U!%Aa1Q!%A\+wO3O2S9_O!%A\@!sM&`Q2!%?7'9a!sX09_!sB/bQ!%A\19`O2S9c!s='s!s7&d!#PJ&`Q!tR$!#85$eO2S9fO2S9gO2S9hO2Q!%@z$9aQ9h!#KJ&sQ4>!#4C~!#4C~!#4C]5WQ3s!w2&!}<%sO2S9i!$~#0!sH%S9jO2S9k!#=C-Q5}!sg+!$}Y+s!$rv/!se+lO2Q9j!#?a+Q67!sC%Q68!%Mu$9kQ2NQ9j!$rm%!$yM&!sg'meQ9m!#Ka~!#Ka5!$NaK!$pM'Q76!#HYC!$hYBQ!$ffE!$d~D!$cg~Q!#]=+aQ!#Fh$nQ7AQ!$c-~!#9|+n!#9|&!t1+!$aX/t!#n9{D!s+$E!s+$F!s+$G!#HL%B!$U&Q7|Q7}Q80Q!$SW/IQ83!#GY%oQ!$SG39oO2Q!$S1'!$QY~!$QYC9k!$QY+9l!$QYK9j!$QYE!wf$!$QN&9j!#8U%p!#<a$K!s+$L!s+$M!s+$!#I8~!#I8o!s+$!#>Y~!#>Yqp!$KK'tO2S9qQ8<Q3s!$38~!$38~!$38~!$38y!$J_,!$IUD!#Ycg!#YAC!$DZD!$C{g9R!#K-HR!#K-1!#8E[HS9r!wB1SQ8TQ8UQ8VQ!$BT/IQ8X!#7I%s!#Ky$9s!$BU`9tQ!$B--9iQ2NQ3!s{'S9u!#Lk~!#Lk~!#Lk~!#LkgueO2S9vO6Q9aeQ3\Q9bQ9gQ!$A{$9cQ9f!#J?+!$Ab~!$Ab~!$Ab~!$Ab~!$Ab-!$>q,!$<:D!$:{D!$9if!#hfE!$8ge!$8#D!$6pQ!#hv$|Q9Q!$<r-9wO!$6m~!$6m=90Q91Q92Q93Q!$5`$95Q!$5B&9o!$5B~!$5B-Q!$4R8sO2S9x!#6}~!#6}~!#6}~!#6}gxeQ9qQ!#6~$c!#6~$dQ9!$#-'sQ!$4?~!$4?~!$4?~!$4?~gO1Q!$45l!$2%$!#CQ'!$2%F!$1w$9@Q2IQ9AQ3p!#B5/12<Q!$1]2s!$1]~!$1]~!$1]~!$1]osO2!}^-d!}U-1!$1]3vO2S9y!$1]7u!sU+Q3s!$1]~!$1]~!$1]<9DQ9EQ9FQ!$0I1!$0<~!$0<h!$-v,!$+tD!$'{~!$'{p!$'AP9R!$'A&uO2S9zO3Q7dQ!$''~!$''&9TQ9UQ9VQ9WQ9XQ!$%y'9[!tZ$!$%ooQ!$%@-!}?$!t2,S9{!$%H~!$%HupB!$%=~!$%=z{eQ9yQ8<Q3u!$%=~!$%=~!$%=~!$%=~!$%=lz!#]5Hz!$%=Tu!$%=%u!#[E'|!$%=+|!#KQ~!#KQ~!#KQ~!#KQg|!$%=$!#@u'e!$%=,g03a5S9}!$%B-O2O6O6!&Ig'3aVS9~O6Q3\Q3_Q3bg03c5Q2jQ3^!&;f$:0!~Lqg03dUQ3_Q1~Q4HQ3^O1S:1!&-]$:2!&1R9^Q:1!$x|%:1O2S:3!&1]/5:O<Q!&4#':!zR$:1!%%l$:4!sz?:3!&2W'O<f>O4Q:!&3H$TQ54Q56fAO4!&3[+59Q5;fCO4!#4RS=!u_$!|:&:1O2!#4eN!&/7&nO3!$y4~!$y4~!$y42u!$Kx3qQ6v!$Kf'!$Kd+!$vq>!$J^/8Q74O4f8!$K4$!$vM&9Lf8Q8j!$K8/!$uJ,!sc,!$v'$O4!$%9C!#6z88z!#6}A!%kd$iO2S:5Q7QQ7X!#6[+!#_TB!s=:!$vbO3WO2S:6!%eR?W!%eR%:7!s['hO2S:8!#_X,!tzD!tX?8O!$t0/!sr`!$sc%O!srg:5!$vg/!sra8!$w[0:9!suD!yh:y!uwBVQ7dQ:6!y]+S::!#e$N!$xW+:;!#ds~!#ds>10f8Q2Nf5f6O2O2!%Z@79O2!$to/:<Q1~Q27f3!%X8$3Q27!%X7'9!$&R$:=Q:=!$Ng+8O2S:>Q1~!%[T':?Q1~f7!s@%@!#e{~!$Nu%5sQ6@!$,D%!%Wj88Q:1f>fBf[f]fsp+01Up+01^O@!wD$JQ:!#@C%!$+k~!$+k2!#A{ei396cstr!%W|$3!%T-%!s+$!#B3j!tz%yO!%T?$!#B;k!s\$_Q3\Q3`Q3a!#[V&k!zx$~f0!&cI,!#[T~!#[T~!#[T3!#fr~!#fr~!#fr;!#5`@!#Y0$YO2S:AQ!%J:-!#6HI`!s[0!$rRI3Yf0!$EO$3kf1!$r92!yl+fjO!%\2$!$Z]$k!z,-!#Md~!#Md~!#Md~!#Mdf!&n^,g03e@S:BO6!&|t%!&jx%!&[0$!$P0'w!&je%!$r`2t!%$+,:C!~w~!~wrg03f`Q9@Q9<O2S:DQ!&TK'!s:+E!$C:&q!s:,FQ9<!&TY,9<Q9@O2S:G!sR&:FQ9!&T\&:HQ:FQ1_!#LR8mO3S:I!#4?8!#ha~!#haX!$Fv;!%Fc;s!%Di+q!$qc3=O3S:J!#Lw%!%FX-!%Fv'8g!$r%%Q!&?o3:K!%E5E6!$qp&0f6!$pX-f2!%C[,:L!%C{4!sT-!sk+!#My'!sC-S:M!sF2!tI,74!sc%!$qw-O4S:N!$qy~!%<W%!#Le&:7Q!&:}0:O!#HoAg03gB!#I0N!#yRCQQ9=!#_n'!$q?88O6S:PO7!&8'Q9!&8'C\Q7AQ9>!#JT'O7S:Q!#KiC!&-{D!&-NC!$2t,!%@s-!#K3c!$Q8%i3:4__p3pB013:!}Q?!%@w66O2S:R!%@W/:S!#5R%:Ef7O2!#Kr$!$s\&!#4{+TQ!$s?$5O2S:U!sG&!&Ro$S:VQ94Q10Q85f=O2S:W!%@}%Uf7!%1P$:X!#p2k!#K>$!$Q_%pB113:!$s5$!#7'&fOQ9<O!$sE=Of<fPftf{!$QQ$]O?S:!#>`$JQ1~fN!%2y,!#KJ:!#?av!$s=[;3z!%z`$3;!s9$!#AT$!$$U~!$$Utt!%341!s:&}O2e!#?i,wQ1U!$$l+!#?V~!#?VrQ:DQ!#>O7!#>B~!#>B~!#>B,!#=#,!#;%D!#9}CQ!#7M~!#7M7!$AS-!#7Mj!#7ED:SQ:TQ:UQ!#6<$!#62'IQ:X!$5n2!#60sQ!#5G1s!#5G~!#5Gqp!#5@~!#5@~!#5@'!$6o/!s:%9`!s:$!#tq$w!#tk/Q9~O6!#uC+i3<1H!sv$<i3=3RX2!z&$=i3>3RX1!s3$>f1f0O2n200100001012!s/$00!s`'?2Y!#?&$?i3@2Y!sk%@i3A2Y!sj%A!sj?013<!t2EB2T!t2%Bi3C2T!t2%Ci3D2T!t2%D!t2cQ1NfmO!'In7N!'In$10Q2i!s+$m!s+$!'N6/Q2qQ2sg03gfS:Z!'Si'2Q2v!#R4%!'-N$2!s$%!s8$2O!%FG&!'eI$!~,$~Q1w!#Rh+p,4H!s@$`fY!xP%1wQ1`!s_'LQ1U!'Q`$iAS:[Q1zQ1Tg03jgS:\!'Q$$!sn$!'+'$LQ1UO2Q1SfiO6Q!sU$g03lCS:]!'TX+S!'T-&!'Rd%Q2gQ:\g03m_S:^Q1zQ2r!'R_$f0!sT$S:_O3Q1TQ:\O1!t>,!tl,!sh%Q!sc1Q1Qf0O3S:`!sc69}!sW8!'BS$:a!#S=$!u<%!w|'!t1-!wE,!s`'N!tw&bO3Q!ub,!u_-!vc&oBS:cf0O!&Gk$3g040d!vM+cQ1SO1!sY0Q10g042FS:df!'^T%:dQ1W!s1,!'kn$O1g043e!'ih,:eO2S:f!xy+!vO1!sc&UO1S:g!s4%!t-$!sW@g!s+-!sU&e!z'-3Q3\!sK1g!sG$S:hO2Q1Kg045BS:i!xG&UO3Q7yg045Yf2O1f0n!|F%!|^+i3E1q!s1$EQ:geS:j!t/&:hQ!s2,eQ:jg0477Q!'p?0brk0!'TV&!'AT&limg048_S:kp,3HspO7!#yW%!ve&faO6Q1WfeO6!w\&g04::S:l!sE$eQ!s/+!z<2!}[&0!%,c7!'XI%:mO2S:nQ!%,e/v!%,3,:o!sB0:m!sB/p!t+-v!#Zs$5!'Pu$IQ2vQ!t'%q!'c$,Q!$V;-2vO2S:r!s<%:qg04;_!yC/sO2S:t!#3B&!#3V&S:u!~?-!#8?$:u!|%,!uo%:u!~21!v24:rQ:t!sz,v!sz5!uG$!wI-!t#&v!{E+!t+21_Q!&T@%4<WS:wf0Q1W!&TD%S:x!sC%Q:wf1!&T['!#?h,5!{F7_!s[,0f1!s[&!so-!#50$!sp:!sd0!sP,f0i3F2Hz!{'$!$}8$5!yu1Q1_Q!t~0Q1S!t56e!#5D6\!xo$1g04>9S:yg04?VS:z!'`Q$4A3!u5%:yQ!s:+BP!zG%{Q!}<$g04CmQ1zf1O2S:|f!#Sn'i3G1m!u'$G!#68:\Q!sl'Q:|!~'$!t~'013GO2!u]'!tz+!sU0W!sU1!#61<!sf,!uA2EQO3S:}!|o$!%68$!'RI$0WkS:~Q1zg04Fnf2O1O2O2S;!$O{%f0O2S;1!$:u$;1Q2IQ!sA'Q!s]'HK!s]'!s$%S;!%8Q&!wj$!so&1O2S;3f4O2!'f_%!zN&IgS;4g04JdS;5f1O1!{&+!z]&;6!#GS&i3H1apB113H!v+0!#;0E\Q!ur%!ti2;3!z;$S;7!'i8$;8!sB&;4Q!t\%!u#$7vO!%qo-!tNC!xa,!tB-!t%5!{^,!t&=!~F2!y;4!uK;W!w,'!v\,!u/6!y]8Q!s+$~Q2nQ:_!',N$2V!']@-;9!#;88!sY%`O1Q!sH5!s{,f0!sG5!'U<$n!#:0-O1S;:!#o2-O2!#Bk$f0!sd,!$WE&2V!#C/%!$Wt$!s[0!sS4!#{B&!uO%f0!sJ13UQ3Z!#Vyx!#Vm$!#Vg<!$;RTPO3S;;!#{??!#V\-!#VV:!#zg[!s%%!$Hw2!$9V$@f1Q72!$9BE!$3O?!#zo$!$7C&!&/G%;<!#{#P!$89$!t{$7\Q8pO3S;=Q7`!$U}$!sE%;=Q;<!$82-!#V&K!v$-~Q3Yf!'BR%!%XV$1f2O2S;>!%X]$2IQ;>f3O!$dE1!#U7-!#|&,!'6Q,!%}>&^!$+M%!$UY&2V!t#%;9!#U:&!#{r~!#{r>!#TV-!#TJX!#T>q!s+$<!'k4/:BO6Q;:g04K\!'p}:O6Q2nQ1QO1g04M!#GK2!'lH$O6Q:ag04N\!#Lt$O2S;?!#@1,!#Lo$!#5f%b!sp$O:!#Q7+!#O31!|Y+!#=,$r!#<a$@Q10Q4!#=C%!$ey'1f!#<O$Ag04PWS;B!#O^%!#P4$g04R;S;C!#R5+i3I1YpB013I!#7Z7!tK/!tA/;AQ!t&'Q1Qf1O3Q!s}/!sx6=!#JZ&Q1=!s}<!#7d$3O2Q;BQ:a!sz&S;D!s}1i3J1b!s3$JQ2zQ!'xR2!t$<32O2Q!ss1S;EO2S;F!'x^4;F!}9%!'x^,Q3:Q!'we-!s]%!'we0!s]/!'wy'[Q1_Q;EQ3lQ3\!x4%!&/I$;GQ10Q8!'yX$~!sF$!x-$H!uw+Q3lO3S;IO2S;JO2!#9p~!#9pnaO3S;K!$u}~!$u}~!$u}n=Q!&%$R!$u}%<Q!&$a<qO!$5L,9<!#tc,!$5@~!$5@'3<!s2$!$5Fj!#8^~!#8^KQ;GeQ3\Q8:Q;J!|u~!|ug!|h_5xQ5|Q5~Q66Q69Q6:Q!'W/$!$XI~!$XIM!s%+!&R`AN!'ML,!&RO+sQ9JO3S;LO!'Lx6O!'Lx'!%~K+qQ!'LR&!$333!%~/@;!$1v7;Q6~O4f;!$3=/!s4-!$3:4;!$2f:3!sn7!tX4!sW'5Q8kO!'J//!t$:7Q71!t$3!$ZrG!$3e`!&M~%!$3e'P!$X~N!$2=O=!'CBH44O2S;MQ!'GJ'!&:P%hO1O1O2!$2Z'!tkD!v6b!'G--b!&R\0!v6[fQ7]!u/~!u/&_!xE'`O3!u:,8sQ7\!$^Jj;M!$\bP!'BW,s!$ZM}!%`v4H!#5%G!$ZX6;!$ZX0Q10f<Q2N!$Ym$!$[437{!sS2Q!$Z[$3O2Q81!sU-Q!'62$7!&Q-/!sp&;!#ix$;NQ;N!s9&:!s9&OQ10Q96Q1~f9f:!tO$:=!#?i'!s+S!%b9f!$[^&!'4]2!'4ZLj!$[o$Lp+01UOE!xf$JQ8:!#@-$!%ab~!%ab=!#Axe!%ah4!#A~~!#A~L3\Q;HQ;I!#Az~!#Az~!#AzE!#Kd~!#Kd6!#_'?!#=^'!$6<C;!#8$H8M!$iq/!#6;H!tv'~!#rL%1~Q9Af!#]_7f0!%lw+fpO!y`$2JQ;H!#L0~!#L0~!#L0~!#L0N!#[}-;Bf0!#V=&p!#Y}+!$ZA&;BQ2f!sF04!&&`%!#s[$!+GP&f1f0O4!+XM4Q3yO3S;PO3g04S^!sD5!sh,2f1O4S;Qf0O5Q5U!t/&;Q!#l</3!s=,3yO3O2!sP,!so+3f2O4S;R!s_9R!s_$!#}Z,GQ1<f4O2S;S!s3&3O2S;TO2Q;C!z`%3lQ;SO2O2f0!t;34f3O4S;U!t;1g04T<!#|z/1!+iM+!$#-%~Q:q!#:2'O!#~:+;V!sr1S;WQ1KQ!$'F'!uK0;Vf1O1!|J-6S;X!#=\%;XQ;W!s2%g04T!sl$!t'3g04U9!+UI;!u\+5f4O4S;Yf0O6Q;VQ;YO1!uL4!&0p1!sb'6f5O4S;ZO!vu$[!#iL';[!&1r2!sJ%O2!v4-!wn37O2S;\!s3&6O2S;]!wn2\!wn&!tiG8f7O4S;^!tE&!t7-!sS69f8O4S;_!z4$!u03_!u04g04VR!u20:O2S;`!s3&9O2S;a!u2&S;b!u5'`O2S;c!#`M~!#`Mnl!%/k~!%/k}!%/_18=!#UW0DO2!'$=$;d!%/jI!#S;%!%/P,!'vq-;e!#U$6!sH0f!s5/!#uDa!#P4%!#tQ&g!%$j/!#N#_:6Q7dQ!&y%'!#Q/Y!&xQ<6O6S;h!#w7J!uP%!$a5'!#O$]!#NV4!#~B$f1O2!%%R&4Q29O2!#Mb+4O2S;if6!#3?&f!$,k$9<O2!#LTQ!&PY%!#Kf4!#31$oO2S;j!s3&pO2ffp+01Xp+01\O!%h@-IQ!sM+nO2!tZ&!#fm~!#fm~!#fm~!#fmObeO3i3K2R!#ri$Ki3L2R!$Jy$L!$JY&111!$Ke9M3Hin!sS$M!$BX$!#?l$UQ3yO3g04Vl!#8r/5O2S;kQ;S!#:t1k!#;Q%1Q1KQ3rQ;Y!#@`+YQ3x!'bl$3lQ;]!#;D$!sO+Z!$5:$!s4%!s/$f1Q;_O3Q;c!zZ%!sU/!#;4'7f6O4S;l!sd/;^!u%$WFS;mQ1K!sP$K!,5@'Q1=f0f0i3N1pn200113N00012013J13Ji3O1e!v$$OS;n!sv$_f0!+vy$1=Q3qf8O3Q!t$=1!s{7!sv'o!u30:f9O4S;pf1!t,,mf:!uB&!s3$;O3!un&!s5$<O3g00`=S;q!s8%!sp$!tg'=O3S;r!w$'3O2S;!+F5'013J!sP,<!s}$;rQ!sn&!s+$!s^%8;O2S;t!sX&!t63!wD10f?O4O3Q;ti3P2HepB113P!t;-!sU0Q3mf>!sV%!tD/!sM70!s}&!sw%i3Q2s!$@t$Q!sV-rO!$5e&!$|r'!&oz$pB0125S;u!#@-~!#@-nsO3S;v!#yU~!#yU~!#yU/!#T8E!'QL+!%/_E2Uf0!$pF$;wQ;wO2!#:A$!#y2'O1!s[$!%/V$l!#y0~!#y0~!#y0~!#y0S8;Q!'dk}!#^0l!|?~!|?o8QQ!'V&=yfzp+01Cp+01Dp+01cO!{s%JQ!'Ur&!{0~!{0~!{0~!{0M[eO2O6pB013Pf?f2f0O7!s4+3f8O7f>f0O!sV$2]pB012^f=!s8+^!s8$_!$_7$2!s00!sl$<!$_Q&3<n2012!#>4$010101Q1K!#@V%0Q;^!#A/+a!#HF+013NQ;lO1f!,9U$KQ;^O2!t0%3<!tv&!#Bl,Z!#Ax$!#B?+wQ;l!#B?+l!$^3$!t6%!#C-$8O2S;x!#BI-w!t[&!s4'!tq%1!#=j+;f:O4S;y!sp2<O2S;z!u2'!sv0_!sv/;p!#AT-;n!s:$y!#Aw-vf:!sI0oQ3w!tM,<f;O4!#AG-tf<!#AG+tf=!#AG-tf>!#?4+tQ!#AB+vf?O3S;{Q!#A78vf>!#A7${!sc'vQ!#A7'9qO2S;|!#A70!t'+K!t|00fA!#@8$|!#A16!sO,Q3tf@!#A1-v!sv8Q3t!#A1&!sw/Q!sP-w!#A'+sQ!#@p~!#@ppuO3S;}!#@p~!#@p~!#@pQ!&NO,!#@pE;wQ2IQ;w!${/+!#@n>s!#@n~!#@n~!#@n~!#@nP!&Z;~!#@nn!|=~!|=o9rQ9t!#@n;!',0%Ep+01Fp+01e!#@n'!&TZ&!{0~!{0~!{0~!{0Mu!#@n-A!#@n/A!#@n%@!#@n3?!#@ntp!#>l1;O2!#@u2_!#@u-p!#@u>^!$wc&Q;c!$w]4f0O1!#]`'002!s/$11!sFF!#xh$!#]w$!#^J,!sh0213M!sL%!#<h$!#=g%;BQ;P!#yV&e!%,c-Q:aQ;?!%,k+!sW$?!s+$@!s+$!%+jc!sL$B!s+$C!s+$!%+XeffM!$Yw3!$YP1!%#k+f0!#gv$!$X:-:b!$X07e!$X'&4brk0!#Bo'f0!$od&0T:!+y_$A0S;~g00KkS<0!$pT%<!$m&%3J!sm%g00^PS<2!$q0$\ES<3!sn+]1Q2@O1S<4O2!s;%Q;~Q!sq&4S<5!tK+!t[&!$xd&3Jg01e1S<6Q13!z5$13!$mu$!#E,$3f2O1!,6:$!s6$_Q2Gf3f2O2!s/%!%uE$<7!#z\%!sI+2f1!sI%2f0O2!sc&3f3O1!sA$!%JA&<8Q<7!sB&4O1!t$$!sB&g01eOf2!tJ%f0!x-+0012!s-%0i3R2b!w4%Ri3S2b!}T%Si3T1!#f=$TQ!uO4<8pB113R!s+$S!s+$Tf0!,df+Q!w$$Q<3!,Ie&@O2S<9g04WcS<:Q1zQ<0O2S<;O4S<<!$m[&;Q63!#yW%<9O2S<=!s4';O2S<>O2Q2P!$nE%!vC%H!$}0'5S<?!sn'@!sH/!s}%f0Q!sf+!sX'g00;!,pO'_g00>8S<@!xf%g00BOO1O2Q64!,=M%26Q8BO1S<A!wv%B!sa+Q!s\-DF!s\&Q2;!s_&<AO2Q26Q19O1S<C!sd%D!sd8F@O1O2!,?m%O3S<E!sM8G\!sM&env!sM$F!sM8I8!sM%2L0O3S<G!sK8JR!sK%1WO3S<H!sJ5!{i&Q6`O3S<I!sh5NN!sh&GO3S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<!x,$0Q<BQ<P!wi2Q2@!wj/S<Qf!sO+0Q<DQ<OQ!s:%!s1$10Q<EQ<N!s:&!s1$10Q<FQ<M!s:&!s1$10Q<GQ<L!s:&!s1$10Q<HQ<K!s:&!s1$10Q<IQ<J!s:&!s1$!yf%6`!yf5Q2@f0!yf2!sU'aQ<?!#D8~!#D8e:IQ5[g01:J!&1K+S<R!'3?+6`!#<\&S<S!#Da6!'W9&7O3S<T!$u@9!#C`3!$uRX!#z>/!$$X9!%cN'8g!&19/!sM3r!$WG&J!&1`8O!&1bE!$UE18iO4f7!$Un,7!&1t37Q74O!+$U7!s^1!$%?N!$Pl`!&0S=3j!}6%UQ!&0CP!$RMa!+$B68pO3S<V!+u-&JO2S<W!$R[j<W!&/K0<X!suC!&/mD!&-|NAQ<V!$'H/!$SNhQ!|=8!$RE'4!$Ry+7!+`y$!$Qt'!%br63!+@I$!sJ+:VQ:VQ10Q9YQ1~f6!sC$!&-w&5Q:RO3!$+37!s+/!$QmIf0Q6@Q2K!$Q986`Q2Hf9f<p+01Hp+01Mp+01VO!#NU$!,|~'HQ6aO3!#NF$!#OZ~!#OZD!$FN~!$FNY;Q6aQ2PO2g01M]!s3%!#:Y~!#:YjQ<RQ!#:67!#:%~!#:%;!$jk/v!'i_/8b!'hz+!$k71!+>X'!+=?'8aO3Q!$jy&!'jL:k!s+$lQ2?O1O2Q8_O3!$k$%!'j23!#:jE8l!%vr-!&EN&!+<X08i!+<u1!#:j1!&E`,9L!+<+2!$il~1!$f\0<U!$f\Q!#<0a8!#<06\O3S<YQ!#:Dl7G!t5$\!$?lg8!&X`/!tfaBQ7dQ:8!srJ!#<KD!+<VE!',1,!&\'[<Y!#ji'!#>[?Y!'::;!$igpQ!#3Y:!#<|'3Q!+:?$4!#=A66!#=A+2!#=A1!sG%8f2O3Q2Nf7!#SC$:>Q;OQ:=Q:?Q!$Bq&Q8~!%J?$8~!';RJ!#=l[!s+$C!#=r$<>Q2KQ2H!#=x:f9f<f`!$$\0!#>%-!&E'&!u>+6a!u>%!#:t%!#o@&!#>6~!#>6~!#>6yO3O6Q<>f1O6i3U3_H5pB013Ui3V2U!#fl$V!#aHBi3W3_H!#b{$W!sS+1!sS;X3_H!#^k$X!sSEY3_H!#]%$Y!sSEZ3_H!#]J$Z!sSE[3_H!s3%[!sSE\2_H!s2$\!sR?213HQ<=Q8<Q2@!#r_~!#r_f!%K1~!%K1>!&lyYe!#7wA@!&lOM5YQ2NQ2@!&lG&<Z!&lG'<Z!#3,~!#3,D!#3#~!#3#X2O6!#eQ&<O2g00g;Q<9Q<;O2O6!%L1$3<Q1!#j',Q<5O3e!#jk'ZhQ<3Q<4!#av'3!sm$bCQ1z!s@24!$0h&!sp+1O3eQ1bfU!$1&'1b!%]C'Y>!%HW+!%XC&!#m5/!%^X%Q1dO2S<[Q;!&R8%!#lr&!sR1;1Q2H!sG+!$-z~!$-zmOO3S<\!%V5~!%V5@!$-JY!'FC%\!$-JMf0!$MU$!&Pd&H!$-<-2H!x&$!}s~!}s~!}s|Q1dfQO6!|O+~Q<!$mG&1bO!%{g+Q1i!w&'Q1i!$QZ&!{i~!{ig!{\~!{\A!#:`B!#K?D!%5|+!#:D;~!wZ$iO2S<]!#:<+]!{G~!{G~!{G~!-hO$fL!{E%!-h^'4ZY!%ZC,f!-cY$Sg04\6!s>-g04]TQ2RQ1@!{o$[Q1]Q1[g04^mQ1=!$ZM'3g04_IQ1=O1Q!-k}%f]!&Y?%!sZ&Q!$}e%=f0f1O3S<^!#bT&;Q;3!,}I%!,EJ-13N!t&%!s`-Q1]O3S<_Q7y!sd,!$-s$2O2S<`!sn,!$-:4!s+$N!tn?!tb%2bg04_eS<aQ2R!%x<'!tf9!tY+2bQ!sV%!%yI&!tN_Q;4f!%ry2!tNE;4f2!s[2!tSL!&1y02I!y?'Q2SO2!xU+5!#5d1!%nA%SO2!-q'%!#5o~!#5o~!#5o~!#5o,_!s%<!'%[>w!'%[V8k!%MU/9!s2-!,t929!s6;~!s]/O!#w;70!,<b/!s`'74f9Q8i!#c\~!#c\7!,kB444!#Fz$!#ctQ!t?@!t9%!%M}$~O2!t;'9!#xX$b!%q{+3VO2S<c!#axg\Q7dQ<b!srK!#aVO!t^V<cQ!''_8!vXFBQ7\!%t<$!%=,,O!%LLyQ!}'>!'#?%I!%Kf$!$|q&2Q2I!&~u&Q93Q10Q85Q:!+8H$f7!$|z+!+O8%f!'K|l!%Jb5!#x#%TQ2XO1Q2W!#a581w!#7f%2Sf<f^f_fmfv!&B[%O?!v^$!$}T&1i!#7W/!#Af~!#Af~!#Af~!#Af'`fYO6O7g04aE!#A<$!&F81!$@5%2bg04b^p!-te4f0O6!&1P$<dQ!&-3,!#>e'!s;,<`!&-H,!&/d-3!&2E3!$a{%!tE$d=S<e!tA,;SO3!&3:0eaS<fQ;SO1!&0M%Q11Q12!-V^$<gQ1|f5O1g04gBQ4\Q3fQ4[Q1i!#[?$h!$A1+!-C~&<j!s/'k!{E33!&UJ$!&/Q1=Q!ur+;7!v'&l!un/!}0$!u&$!t&'!t#N!sq1!&4P$<m!vd8!&4M'Q!uC'!t<B!t0+;qQ2bQ<mQ2bQ2bp-0f0Q7yQ5dn0113J0002!#BA'OQ6;Q7v!xh%yg025B!xh-T!&4w$!tm44!&59-!xN+Q!xI0k!xI0Q<fQ;k!xD0!x<%6O1Q!x#,!s+/!#CO$!%+b$]2H!&<t$]!s+$\!s+$H!&F&<!x60!&67%!&?4&Q!xy7!+|x$~g020Rf0Q1vO2S<n!z;$=Q<:!&>Y&<oQ<o!#F]/T!|d+!|[%f0!&:|&<p!u\,!&K\$gdQ:k!&HX,php,6entryw!&Hf%5rdrawf1O7S<q!t60HQ4~Q<!-\a$=Q<oO2!+mO+!tS%<pQ2]Q<gQ<q!sC0HO4Q1xQ1zQ1|!#M<$i?S<rg04j]Q1v!u&%3S<sQ!-p%%_Q4?Q<@f1g01mNS<tO2S<uO3S<vQ1~Q4?g04l:S<wO2S<x!$h5%!$M-$!sR%y!v2&!sp%;!$N%'S<z!#`8&2spQ<zQ4sQ<yg023:O6Q:~f1!sh$g04m5!ti&1Q<tf0Q7wO6O6Q<ve!&Ku$!#rx$g04n^!-_1$<{Q10Q<xQ!#N$'4?Q<C!#Mv%S<|O2S<}!$E;%{Q<}Q<xf!s1'!s`%<|!s:&xQ<|f!#n9$[i3^3Hhi!s3$^!#pJ1!$MD,p!#Kv+\!sL6!s/&i3_1v!{:$_O4i3`3Hag!sZ$`i3a2E'!s2$aQ<rQ<!/9b$!uB%GQ1<g04oY!&Kn+O2S<~Q<u!$X[$<~Q<w!#x+/13ae!y''_!sk$U!$Kt,CO1S=0O2S=!t/$1~f0Q<`!#M#&g00!-Gf$1!-w`$6!-fh&cO2!-~>$argc!,RX%g008H!#wN'!$K@&!sN&envcQ26Q2=O1!sS%50Rg050nS=2g051LS=3Q!-lv,Q63!tA$8O1S=4!tD+O2S=5!x<$S=6Q;T!sp$1iS=7Q;T!sf%Q=5Q63Q!s[$!tQ%!$Mr$3i!vK$=8!sl%9Q=2Q=3!-mk&;TO2Q!sl$!-f'%!sL%:f2!#5--=9!#;D-=:!#4s&!sG,2Q=3Q=6!%9\$=7Q;SQ!t@%!s_0!tH0!sP+!tH-!sT&~Q=1Q;k!$vJ&!t/0k!s]&k!t//g052FS=;!sK']O2S=<!sN$]!sN$S==!$Vd$!sw+<!th0=!#7>'!sG+!sp%\!u927Q;\!sx$!ty0xO2S=>f!sb2a!sb5`!sb/!#FX$!s[,!|F%!t#'!$X4$!{7%S=?Q1~!sF&!sU+2!#X='S=!'Fc%Q=@Q1~!$Y:$!s8%g052i!s`%!%;6%!}p7G!#6E$S=A!te&=?!|S$G!#82$S=Bf0!uJ$z!y0$1~!s3%!&24'!-gT%!zG$4?Q4RO2!-cP$=CO!-R8+!xg$=CO3S=DeS=EQ=D!#nK~!#nKb]O3S=F!#V|~!#V|;!&q55!%Po2!$;b$d!ws$4O2Q8=O3Q!%PlD!%f7$!s1$!%P0$!s1%e!%P;0O!'XwZ!#Pa@!,7`'6!#GD$dQ!-6@'Q!%Nc0!#UA\!%Q`&!,jH-!v?$7kO3O3!s8&!$\\$Q!'WVO!%Q1;9O!#S[K_!tl'!tf%0!tT4S=G!#S`]!+ZN=!#:m-f3!+{t$!#Pt%2If1!#93$f4O2O2!v<$!&Id$0Q;i!'0-$~Q2Uf3!u%$f4O!%QGS!s+$I!$tj$1~Q4m!,ge$4m!%QR2kO2S=HQ4?fif^p+01E!$tt'!tR$Q4?!tS$!sU&j!#:P$I!#Qe$!'Rw~!'Rw>!#Ry~!#RyY~Q=!vq'=!vB%J!u-%!%U6$^p!#Jg'28!$1}@2!-8?$8!$i_$!#=a5!#=&'!#=a3=;!sN/]O2S=K!#=,$!sQ+S=L!#=11K!#;|/L!#=15!sx+!#=56!t$+!tQ&!#=--!s_+!#=26!s_3AQ=Bf0!sY+!#;A&!s7,!#;E'!#:i~!#:i^!#:\~!#:\@Q!#`O4!$bv>!s/$:JQ;dO3!#j_D!'F?9!#iD&!'Fx0!s?'!'F7$!#;%O!#{AEKO!$JPk7!$KDhk!$M+l!#<@/kQ7KO3Q7P!#;}k:P!sd-!#;=&!#g{g!&5'9;iQ9!/2-%f5!#FG&!#;F$6f7O2f8!#;]%!+4[%Uf5!#;6$6!#g[E!#gUH!%eo%4JQ4R!#QG&!#;F&!#;<$JfMfR!#;@&!$`A&!#:~~!#:~~!#:~|!#:lF0!#:lBn21!sJ'!%,q1!s~&!#jM%Q:sg053I!%1v$!sh%3H!#V^%1~Q:sQ;!&oQ1eQ!%|P-!&zZ&!&~S81!%x9%;qQ1L!sS'Q1L!sf&3!&{l+f1Q1UfdO6!sA&2!%16'2!t?$!&|T%i!'/X+!#D#&v!tC&!/Y;'5O3O2S=M!#D4'=M!tf35!tf&:qO!%,Q+OO2!$$7'100i3b3Hi!#Zs$b!wL,!s2%21g054fS=N!uI$eQ!s/+2!&~_:o!s+$pQ:nO!&$O+=O!&~g3=OO!&yP-!s8$Q1W!'2o5!t&%!/]z%56NS=Pf0O1!,PJ%12!&b@$!t'&!tf8!t-&!%5P$1Q!s^'S=Q!te5QO!'2M5!sm7N!tM0!u+0g0585S=R!u$%8NS=Sg059JS=T!v]$g05:A!'':,=UO2S=V!t[-2]g05;8S=WQ!sZ&!#T5$=Wg05<4S=XQ:kO1!sC+3Q;qQ=WQ!s>+WQ!tM$Q=Sf0Q=UO2!un$i3c1k!xM$cg05<lQ1_Q=!/SB&g05=H!'0IHQ:kO6O4!#Uo'VTOPQ=U!%N2%!s8+1_!tT+!th'!#XP$!wI'5g05>J!sH1!%H[&2!&iW5g05>h!/W0-O5Q=U!%<R&3<!v-'!s8-!x3&!tV&V!w~$eQ!-Zf+5?F!}e%7vO3eO^i3d3AB!|9%di3e3AB!#dx$e!#dE<!t9$Hi3f2B!$V6$fi3g2B!#g\$g!s^B<i3h2!t?&hi3i2!t>&i!s^Ej2I!t>%ji3k2I!t>%k!s^?!$UV$l2I!t>%l!#JW1!sR6m2I!t^%m!sR?!t^%n3M1!tS%ni3o3M!-[u$3o!t`Ep3M!-\Y$3p!sSEq3M!-]=$3q!sSEr2M9!s2$r!ubEs2M!#8i$s!sREt2M!$\?$t!sR'1!sR<u2M!%Dg$u!sREv2M!$]K$v!sREw2M!xn%w!sREx2M!wa%x!uREy2M!x$%y!sREz2M!x#%z!y6BHo").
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
