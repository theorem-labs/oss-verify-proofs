(* TRIAL NOT-OFFICIAL: AS/AsanInit = our text + 's own edits to theories/Common/AsanInit.v, 3-way merged (proposal md5 ); the old text is kept aside *)
(* TRIAL NOT-OFFICIAL: AS/AsanInit = our text + 's own edits to theories/Common/AsanInit.v, 3-way merged (proposal md5 ); the old text is kept aside. t9: init_cs_ok proves co_rdr *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanCeil.  (* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import Zify.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#&7`C;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v;~!v;:hi!v;<3add!sC=pow!t|~!t|6len_avI!ve+!s<$5Logic3and00!t]~!t]:ev!yT@1!t`~!t`59pad_range!tE~!tE6gap!tE&9!tEx2AS8PropExec9u64!t;&45stdpp9bitvector;definitions;bv_unsigned!wi>N02!~y>t!z&82eq00I!xe?!zG~!zG$=AsanPlanSound3APS2uE!xb~!xb52E0K:!x[{:AxSymExec33AX24expr02!uV~!uV+Plan2AP4V_S1!#5O<div!t[~!t[7!zc=6modulo!t^~!t^36V_ARGC!t@~!t@6ENVC!w:~!w:6L0!t>~!t>33V_W!t=~!t=35V_BRK!uV~!uV6G!#8k|7CatExecBvalid_argv_str_lenK!#7g09Datatypes3nat0!~B=6of_natC!se;6lengthI!sF;4list00I!#:B?2bv00C4ELinuxProcessSemantics?!s<23Run?total_arg_bytes!tM,5Lists7ListDef6Forall00C!#Ab7notC4!uo&!s_%4List2In!#<B@7Z_to_bv!u%K2Fs4pa!vD?bool00C6!uyJSys2Fs5Namei>path_has_slashK!t2A2!u&N8!t$$eqb!tfX;dotdot_path!w+8tl!w\3Peano2ltK!#?T:1!u4K;StackLayout=block_pad_len!shWClaunch_strin!z1&!snW?!tX%head_size!}++5!}'$8!uv$Nat3Nat!#:n&!t5V;!t5%items!~VA2C!|G:3nt!y`>!~2$1!#;?~!#;?2rseq_z!y]+9micromega;ZifyClasses;rew_iff_rev!sQB5mkrelI!v;@0!#5k24Znat5Nat2Z6inj_lt!t4B7!t_&!#4+78!tx%fl!tyEapp!sKB6!sK$2!u$>7inj_mod!sI>9is_nonneg!sK83N!sI?!#9$'4of_N!sD<>pow_po!sl'!#Jv74True!wE5!sj+:pow!tT'!v559SatDivModCZ_mod!sP&!t?+!sW4:ZM!vq,!t8$!{3$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#9O<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!t~I5!x:<8B!t;&C!zc@CZ!sT$Checker_sound!#>4A1!sxA=!sx0C!{?<4find!#4{8eq_ind_r!#=Q73and01!#Xc}AgentLib7u64_lit!y%E7!#3@Bdiv!#3@0!#4=;7div!#6X6!#S-+mul!sC<=mod_pos_bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#=}A!{<7!#60:!{hE5Psatz06!sOK!sxL4!xa>3Pol!#hD>1Z!#3K7!t685!sOK7!vVN!#4-6!#9B+3!sD@!#4jF7!#4HH!#7:E!#6kE5!#=j75False00C!#^k~!#^k-6edenot!#m]~!#m]8al!tB~!tB53uE!#Z?~!#Z?25e_sp!#mv~!#mv5uE0_sp!#bH~!#bH5P!#N8:5Riscv3Sem5alu64K!sN@5Instr5aluop01!{d~!{d14mkMd!thHmulop01!#i;~!#i;5!v$~!v$25mkAlu!x;E7mul_div!#7]M3!sRN!#:>C2!sGC3!#>Z;9mod_small!vt}?!vt,Sound4AX2S7u_mul64!tE~!tE:add!tE~!tE9:!#9H$_lit!tH~!tH8mkMd_!#:n$!tH~!tH6;!|L$_!#<9~!#<9/!#7#&e_p!#Gv=sub!#?nD4!t~~!t~5add!#^N~!#^N2escale!t@~!t@5_atr8!#>7~!#>735u_sp8!#P~76!#P~$!t]~!t]58mb!$&O&!#ejH5State=mmap_base_min!sb]ax!sbQ9page!#h50!#QO4in!sC<8min_spec!$+&8or!$+&-!#Xa9!#^EF6!tP<<eq_decidable!#=X@7Prelude6bv_eqbK!#suC1K!#bX<1!$15~!$15%4getr!z}~!z}52R0I!#Ck~!#Ck4!#OS~!#OS04ridx!#5d~!#5d19init_regs!$4m=N00!#y=@5!zk$!~4QA!~4$round_down_Z!sfQ>stack_max!~y$!}VF:!sJ<!#gc$2!sjF!$2b=eqb!vDA4BvWf!#]a+!se$!#v$/!si$!#Bo~!#Bo5ridx!#8[%!th>6eqb_eq!tk~!tk7>!tk%oundtrip!#3k~!#3k3<!#GJ%!#U|$!v9>7eqb_neq!#=t79False_ind!y1AD!$&f%_obligation_1!#v$A9not_morph!tI87iff_sym!zo3!#vH2iff!sI>8inj_succ!wC~!wC5=!#4D'_nth!#_P~!#_P0sr_ge!#K`~!#K`67!u^$ok!tEz!w$47if_hull!#HB~!#HB2img_!$?y~!$?y4img_hi!#q`~sanAcct7A!$/m%!uS~!$IW76allowA!vs~!vs38vis_cos!#SG~!#SG28STK_WMAX!|,~!|,05LIMIT!t<~!t<09if_shad!$Y/~!$Y/+!vr&:!t@%_off!$&N<prod00K!sFA1!{\~!{\98pagedown!|~~!|~:pageup!{b~!{b9TOP!ub~!ub9E!ub%_minus_!w9~!w9/!#>B0;!#55$_ini!#uR~!#uR4<model0_facts!#KZP8m_halte!#Zm~!#Zm46!u#%I!tyP7FdEntry!$K5L!s^%5m_fd!#;3~!#;387fds_std!t{Tti!sZR;vm_reserved!xlTvmmaps!$P2;3app!szK3RunAsegments!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!#UbQ!s^$materializ!w@Tvm_limit!s]Q6vm_brk!s[Q<vm_start!saY!#d6'!#Eq~!#Eq%:eager_usedI!}g~!}g85cs_ok!$q7~!$q755SINV!tA~!tA7argH!tA~!tA7FULL!tA~!tA69brk!$sN~!$sN0!#A5&BRK_ASLR!#?^~!#?^5bytes_initK!|D~!|D?!$xs~!$xs4<!#Yd+!#W+{!#Yc6!tA$!yf~!yf34a_ss!#mP~!#mP/6se!#B>%!t@~!t@05s_log!yQ~!yQ5:!yQ$kn!yO~!#^t:know_ok!#E`~!#E`72Mr!zr~!zr32k!#RG~!#RG9fds!vx~!vx&!}P2f!#CyK2Fs2F!#EoQ4m_f!#3q~!#3q28a_tidse!%+]:x!%+?~!%+?9=resx_entry_ok!tg3!$n0%e0!$Gj~!$Gj26n_resx!v%~!v%99sum_size!y&~!y&4:!wF$!#gR~!#gR&!tD/9MBASE_MIN!#QL<fs!#YX~!#YX4:vto!%8-&!#o[~!#o[1!z%~!z%'!{C0p!t@~!t@1!vx+=!yz,_lo!$y49x!$2R-!$~e82!yC=sn!$=v~!$=v23KHI!#hr;:comparis!$6_$!sLF!$rv>!$tx$e!v9C!#Hj~!#Hj47!#7[$q!tC~!tC58!tC$len!tD~!tD;sum!yu~!yu35a_y!#z6~!#9v9:maps_matchI!#BD~!#BD2map!#=v~!#=v4a!#b]$!v~~!v~87hole_ok!#^4~!#^474seps00K!tF~!tF>!$C5}>BackingAlgebra6ivs_wf!#cJ~sanCeil!#Pp$sp_ok!uT~!uT15iv!uS~!uS-E!uS,_!s1$mode!$jT~!$jT5inp!vw~!vw1!#vY$_!yS&!#6t~!#6t7hull_clear!tJ~!tJ94atop!#QjP:vm!y'%s!$@H~!$@H47u_!$oA~!$oA/!#:8&CEIL!#:6~!#:62TOPMAX!xt~!xt96in_ivs!#>2~!#>215mki!%cN~!%cN-!tA&7am_kindK!u\~!u\93!tA~!tA:4!yZ~!yZ98amap_den!uc~!uc:2!y\~!y\7bas!$fX~!$fX3am!%LFN!#7L$>page_in!#Wu$!$%fR!sc$!u]$!#XV~!#XV,8if!#^7~!#^70!#9I'=!#_V'_!%HP-!%Qz,9app_nil_!#j{~!#j{27a_totsz!#qX~!#qX/2e!%fe~!%fe25a_brk!vn~!vn6eage!x1~!x148a_!#}F$K!$/u~!$/u$4MInv01I!z}65NoDup!$lT,!sB51!$1g~!$1g%=page!sI$wedbI!v1~!v10!#o2~!#o283hid!#<h~!#<h8in_ghost!%L/C!%Zp~!%Zp23NX0!$q]~!$q]%8wrap_mem!w=~!w=9;iv_disjoin!%h374incl!#<fP=vdso!$C+\kerne!tAR8!tA$top!$H5P;K!t:$Build!$H9R9in!ty+!#lw56eq_sym!szQC!u='!#WV-!#=f6incl_appr!sD=!%`A$!tLO@m_channel_reader".
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
(* [comment removed for export] *)
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); Zify.zify_saturate; Zify.zify_post_hook; xlia zchecker
        | Zify.zify; xlia zchecker ].

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* [comment removed for export] *)
Definition LIMIT : Z := source_alloc_limit.

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
  if_resx  : (2 <= n_resx A)%nat /\ (20 <= p_resx A)%nat
}.

(* [comment removed for export] *)
Definition stack_image_size (sp top : word) : Z :=
  (bv_unsigned top - bv_unsigned sp)%Z.

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
  Variable apc : N.
  Variable sp : word.
  Variable rdraw : EntryDraw.   (* [comment removed for export] *)
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  (* [comment removed for export] *)
  Variable uid gid : word.
  Variable hw : word.   (* [comment removed for export] *)
  Variable groups : list word.
  Variable net : NetQueue.

  Hypothesis IMG : img_facts segs A ph.
  Hypothesis Hapc : Z.of_N apc = a_entry A.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk segs brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  (* [comment removed for export] *)
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  (* [comment removed for export] *)
  Hypothesis Huid : valid_id uid.
  (* [comment removed for export] *)
  Hypothesis Hhw : valid_hwcap hw.
  (* a worker : the launch input is general in every field valid_input leaves free (nofile, sigmask,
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
    (* [comment removed for export] *)

  (* [comment removed for export] *)
  Hypothesis Hlaunch : valid_launch inp.
  (* [comment removed for export] *)
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) inp.

  (* [comment removed for export] *)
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
  (* [comment removed for export] *)
  Lemma auxv_count_RZ : Z.of_nat (auxv_count rseq) = 27 + 2 * RZ.
  Proof. unfold RZ, rseq, rseq_z, auxv_count. destruct (kb_rseq kb); reflexivity. Qed.

  Let bsb := entry_stack_image inp mbase ph entryw sp rdraw.   (* [comment removed for export] *)
  (* a worker : carried under the leave-out rule (a worker): at the whole image is bsb. *)
  Let SIMG := bsb.
  Let usp := bv_unsigned sp.
  (* a worker : CEIL is AsanPlanCore's constant (our stack-window design), not a run parameter. *)
  Lemma ceil_le_sp : CEIL <= usp - stack_max_size.
  Proof.
    destruct Hsp as (Hlo & _ & _). unfold sp_window_lo in Hlo. unfold CEIL, stack_max_size, usp in *. lia.
  Qed.

  Let utop := bv_unsigned top.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let L0 := Z.of_nat (length (nth 0 argv [])).
  Let L1 := Z.of_nat (length (nth 1 argv [])).
  (* [comment removed for export] *)
  Let G := Z.of_nat (block_items argv envp mod 2).
  (* [comment removed for export] *)
  Let CHEAD := Z.of_nat (block_head_size rseq argv envp).
  (* [comment removed for export] *)
  Let LSTR := Z.of_nat (launch_string_bytes argv envp execfn).
  (* [comment removed for export] *)
  Let W := Z.of_nat (block_pad_len rseq sp top argv envp execfn).
  (* [comment removed for export] *)
  Let STR0 := usp + CHEAD + W.

  Definition vals0 : list word :=
    [Z_to_bv 64 (usp / 32768); Z_to_bv 64 argc; Z_to_bv 64 envc; Z_to_bv 64 L0; Z_to_bv 64 W;
     Z_to_bv 64 (bv_unsigned brk0 / 4096); Z_to_bv 64 ((usp mod 4096) / 16); Z_to_bv 64 L1; uid; hw;
     Z_to_bv 64 ((usp mod 32768) / 4096); Z_to_bv 64 G;
     (* a worker : V_GID, V_EHDR, V_EFN, the auxv values musl stores *)
     gid; vdso_text_base (recorded_kernel kb) sp mbase; at_execfn_ptr top execfn].
  (* [comment removed for export] *)
  Definition E0 : env := Env (fun n => nth n vals0 (Z_to_bv 64 0))
                             (fun k => if Nat.eqb k K_RND then at_random_bytes (ed_random rdraw) else []).

  (* [comment removed for export] *)
  Definition argH0 (E : env) (a : word) : bool :=
    let z := bv_unsigned a in
    (((usp + 8 * argc + 16 <=? z) && (z <? usp + 8 * argc + 8 * envc + 24))
     || ((STR0 <=? z) && (z <? utop)))%bool.

  Definition SINV0 (E : env) (M : word -> option byte) : Prop :=
    (forall n, (n < NX0)%nat -> ev E n = ev E0 n)
    /\ (forall a, argH0 E a = true -> M a = wrap_mem inp mbase ph entryw sp rdraw a).

  (* [comment removed for export] *)
  Lemma argH0_high : forall E a, argH0 E a = true -> CEIL <= bv_unsigned a.
  Proof.
    intros E a H. unfold argH0 in H. pose proof ceil_le_sp as HCs. unfold stack_max_size in HCs.
    pose proof (valid_argv_len argv Hva).
    assert (HC : 0 <= CHEAD) by (unfold CHEAD; lia).
    assert (HW : 0 <= W) by (unfold W; lia).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0 in H; lia.
  Qed.

  Lemma argH0_agree : forall E E' a, env_agree NX0 E E' -> argH0 E a = argH0 E' a.
  Proof. reflexivity. Qed.

  Lemma SINV0_frame : forall E M M', (forall a, argH0 E a = true -> M' a = M a) -> SINV0 E M -> SINV0 E M'.
  Proof. intros E M M' Hf [H1 H2]. split; [exact H1|]. intros a Ha. rewrite (Hf a Ha). apply H2. exact Ha. Qed.

  Lemma SINV0_agree : forall E E' M, env_agree NX0 E E' -> SINV0 E M -> SINV0 E' M.
  Proof.
    intros E E' M [Hag _] [H1 H2]. split; [|exact H2]. intros n Hn. rewrite <- (Hag n) by (unfold NX0 in *; lia). apply H1. exact Hn.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma Hlo' : (sp_window_lo <= bv_unsigned sp)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hhi' : (bv_unsigned sp <= sp_window_hi)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hal' : (bv_unsigned sp mod 16 = 0)%Z. Proof. destruct Hsp as (?&?&?); assumption. Qed.
  Lemma Hav0 : (0 < length argv)%nat. Proof. destruct Hva as [[? ?] _]; lia. Qed.

  Lemma len_av : 1 <= argc <= 1024.
  Proof. unfold argc. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof. unfold envc. destruct Hve as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof. unfold usp. destruct Hsp as [H _]. exact H. Qed.
  Lemma usp_al : usp mod 16 = 0.
  Proof. unfold usp. destruct Hsp as (_ & _ & H). exact H. Qed.

  Lemma gap_range : 0 <= G <= 1.
  Proof. unfold G. pose proof (Nat.mod_upper_bound (block_items argv envp) 2 ltac:(lia)). lia. Qed.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Lemma lstr_lo : 2 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map]. rewrite !length_app. cbn [length]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma s0_in_strings : L0 + 1 <= LSTR.
  Proof.
    unfold LSTR, launch_string_bytes, L0.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings envp))).
    pose proof (Nat2Z.is_nonneg (length execfn)).
    pose proof Hav0 as Hnz.
    destruct argv as [|a t] eqn:Ea; [cbn in Hnz; lia|].
    cbn [flatten_strings flat_map nth]. rewrite !length_app. cbn [length]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma lstr_hi : LSTR + 8 * argc + 8 * envc <= 2097152.
  Proof.
    destruct Hlaunch as [_ Hb]. unfold launch_bytes, e2big_limit in Hb.
    rewrite inp_argv, inp_envp, inp_execfn in Hb. unfold LSTR, argc, envc. lia.
  Qed.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Lemma length_bsb_eq : Z.of_nat (length bsb) = stack_image_size sp top.
  Proof.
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
  Proof.
    rewrite length_bsb_eq. unfold stack_image_size. fold utop usp.
    pose proof (entry_page_top_within_window Sv48 inp mbase sp brk0 rdraw Hlau) as H.
    unfold entry_page_top, va_stack_top, sp_window_hi in H. fold top utop in H. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma bsb_ge : 8 * argc + 8 * envc + 482 <= Z.of_nat (length bsb).
  Proof.
    pose proof length_bsb_sum. pose proof chead_eq. pose proof lstr_lo. pose proof pad_range.
    pose proof gap_range. pose proof RZ_range. lia.
  Qed.

  Lemma str0_hi : STR0 + LSTR + 8 = utop.
  Proof. unfold STR0. pose proof pad_eq. lia. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma brk_range : img_hi A <= bv_unsigned brk0 <= img_hi A + BRK_ASLR /\ bv_unsigned brk0 mod 4096 = 0.
  Proof.
    destruct Hbrk as (H1 & H2 & H3). unfold brk_aslr_max in H2. unfold page_size in H3.
    rewrite (if_top _ _ _ IMG) in H1, H2. unfold BRK_ASLR. lia.
  Qed.

  Lemma usp_hi : usp + 192 <= 2 ^ 47.
  Proof. pose proof usp_fit. pose proof bsb_ge. pose proof len_av. pose proof len_ev. lia. Qed.

  (* [comment removed for export] *)
  Lemma uE0 :
    uE E0 (EVar V_S1) = usp / 32768 /\ uE E0 (EVar V_S2) = (usp mod 4096) / 16
    /\ uE E0 (EVar V_ARGC) = argc /\ uE E0 (EVar V_ENVC) = envc /\ uE E0 (EVar V_L0) = L0
    /\ uE E0 (EVar V_W) = W /\ uE E0 (EVar V_BRK) = bv_unsigned brk0 / 4096
    /\ uE E0 (EVar V_G) = G.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#%=1p%1p%2p%3p%4p%5p'2g0000g001dS10g002@S11g002^S12Q!s%|g003CS13Q!s%Lg003hS14O1!s$%S15!s1'!s$1S16!s?9!s$MS17p,3uspO2g004MQ!v9$6AS18!s>%Q11!uM73Q!tn%S19!su1:!so$6^S1;!sa'!sO&<!s6$!u`/!sB'O1S1=!s,%>O1S1?O2S1@!so$7;g008oS1AQ10!sg$4O1p,4argcO2Q10!s2&!tu:!s%/!t9+BO1S1CO1S1DO1S1E!s<%F!s,%GO1S1HO2!tL$9JQ!tG$g00;>S1Ip,4env!tG+env!tG%FO1S1J!s[&;\!s[%Q1Ip,1W!sS&1W!tq'!uu+F!vV/K!sd&=S!sd/G!sd'G!ur'!sM&?Jp,4brk0O1!sV+g00A7S1Lg00AaS1MQ1EO1S1N!sP'2S1OO2S1Pg00B?S1QQ1OQ1;Q!w`&!sS$RO2S1SO2S1TO2!t$$PQ1TQ1Ag00B[S1Ug00C5S1Vg00CSS1Wg00EGS1Xg00G7S1Yg00HgS1ZO1!tv$JWS1[!y`=G!us%\!u|']O1S1^O2S1_O3!tM$UQ1VQ1WQ1XQ!t'$K4S1`O1O2Q1[g00LdS1a!t--\O1S1bO2S1!w`%!xU$dO2S1e!sw:MDS1fO1O2!yl'!sM9O6S1g!sM&!xr$!sM9PhS1h!sM%2L0!sK:RXS1i!sK%1W!sJ:TGS1j!u^&!wn$!uK$kO3!sQ5V8S1l!su&GO3O2!s$/S1mf0!x4%g00Wg!u\%vg00Y\S1np,3Hva!s+%!tV$!|v/g00Z;S1og00Z[S1pg00[;S1qg00[[Q1MQ!|Y%rO1S1sO1S1t!t+&O2S1uO1S1v!z~$Q1vQ1HO2S1wO2S1x!|c+\>!sW'1!}w:]O!#4_02!zI%]:S1yQ1t!s%$0Q1oQ1pQ1sf0O2!sq&3Q!#5s$S1zO2i201apB012!#36%v!w<&!sj&g00][S1{g00^4Q1sg00^KS1|Q1rQ1IO2f0O3O1!sg4yg00_1S1}Q1}!x3%g00_aS1~g00`Af0!va$aES20!w~&~g00aef0g00bYO2Q20O3O2!t#%g00cZQ!vb-!x9'S2!un%Q1xQ21g00d1S22Q1nQ1uO2S23f0!sA,IS24!y6$8Q!#7i&p,5CHEAD!z-&2S25O2!y]%p,4STR0Q25O3S26eS27Q26Q!si&og00dcp,4rseqp,2spp,3top!tp&!{p%pp,6execfnO6S28O1S29!t,,1WQ29O3S2:eS2;Q2:!t&/ee!sp;3S2<O1S2=!tw-LSTRQ2=O3S2>eS2?Q2>!ss/fm!tw+!sz/O3S2@O1S2A!sq,!v,%Q2AO3S2BeS2CQ2B!sr/h1S2Dg00hT!ss22S2Eg00iTS2FQ2FQ1n!yz$2GO2S2HO1S2I!ur-GQ2IO3S2JeS2KQ2J!t1+!zl%g00j3S2LQ1t!sr'!}T,jOS2MQ!|e$2NO4O2S2OO1S2P!t-,2L1Q2PO3S2QeS2RQ2Q!t/2Q!t&%1n!s}&Q!sp'SO1S2T!sp/0Q2TO3S2UeS2VQ2U!sp1t!uv-WO1S2X!w^-envcQ2XO3S2YeS2ZQ2Y!sd'vO2S2[!sP+!#=?$vO3S2\eS2]Q2\!sP'LQ1N!ys%O2S2^!t,-utopQ2^O3S2_eS2`Q2_!s[12s!sZ$a!sZ,3uspQ2aO3S2beS2cQ2b!sY%g00joS2d!y@&!#3V$!uy&RZQ!s?/3S2eeS2fQ2eg00laQ23Q1QQ1I!uL$g00mLS2gg00n1S2hQ1VQ22!vM$Qg00nP!}T$I!tw'!y'$uQ1vQ2[O<g00o2Q2J!y>-1aQ1oQ2EO1S2iQ1<O2S2jO3S2kQ2g!si$V!sT%O1Q1Vf0i211xpB0121!s>-!uX%oY!s9%f1!#4e$i221y!sR$!#3o$1p,1G!z\%4!tN&O2S2lQ2I!t&$!s}&2jO1g0107Q!uU%!s%&o!s%$!sM,!sX/h!yL+f0O1!#5-%1Q2HQ2jg010\!sI$h!sw02D!sz'oQ1ag011BQ2EQ2i!sr&2iO2Q2GQ1<!t''<O2OBO<O<f7O4S2mQ2kg011eS2nQ!|2%o!#AF$Q2PO2S2pg012JS2qp,3apcO1!#Ad&12m!s9'O2S2rQ2nQ!#4o$s!sg'9O2S2t!s?$!|B$u!s?'TO2S2vQ2nQ1uO1S2w!s?&!{Y%x!sX$<O1S2y!sX'=O2S2z!s?$!|Q${!s?'XO2S2|!s?$@O1S2}!s?'AO2S2~!s?$EO1S30!s?'iO2S31g013KS32Q1<Q1?O2S3!z`+<O2S34!ta'?O2!s?'@O2pB1000!s+%S35!sK'!sY$6g0143S37g014OS38!t&%f1O3pB0000i232H!#<8$3S39Q36Q37!si'!t'/!sF$:g0153S3;Q!{;$f2O3S3<Q36!u?'jO2S3=!tZ'>Q!uC&RO2S3?Q!u8,R!u8,S!u83@!tS&!t{&R!t{,!tu'A!tu1S!tu3Bp-0!z%$Mg015dS3CO1Q1qQ3C!{h$6PS3D!|^$O2S3Eg016nS3F!}'$g017LS3Gg0180S3H!s;'8[S3Ig019:S3JQ3Jg019ZS3Kg01::S3LQ!sQ&Q3IQ!sG$Q!sB%^S3M!sB:;BS3N!~@$1;mS3O!{r$!#J2&S3Pg01<PS3Qg01=7S3R!sF$4O2S3SO4g01=ZS3TO7S3Ug01>:S3V!t77f3O6O7g01>^S3WQ3JO1Q!ta9Q!t\$Q!tW&IO2S3Xg01?@S3YQ3SO4Q3TO7O8g01?g!sg,KO2S3Zg01@If0f2!~3$~g01A;S3[!#75%!s6$[f0f2O2Q3[O3dg01BG!t7%f1O3O4S3\i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#CL$7i284__p!s4%8!xo&!#F{/f0O2S3]f1!z:'f1!yO07!s+$8f0Q1wQ1vfMO3i297__arith!tB$9i2:6__sat8!s6$:i2;!s6%9!s6$;i2<7!s6$10!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>i2?5cstr7!s5$?i2@!s5$6!s5$@i2A!s5$5!s5$Ai2B!s5$4!s5$Bi2C!s5$3!s5$Ci2D!s5$!t$%Di2E!s5$!tH%Ei2F!s5$!th%Fi2G4cstr!s4$Gi2H6heq_G!sD%HO4i2I!s8$RZ!s8$Ii2J7heq_us!wU%Ji2K8!s7$to!s8%Ki2L!s8$argc!s8$Li2M!s8$env!s8%Mi2N!s}$L!t7%Ni2O!s6%!tt%Oi2P5!tW$!s5$Pi2Q9heq_CHEAD!s9$Qi2R!sz$LSTR!s8$Ri2S!sZ$W!s5$Si2T!sG$STR!t3%Ti2U2_H!y1$Ui2V2Hl!s2$!#<@$2n21110!s#$12!s/&i2W1v!sc$WO4Q10Q2TQ1zO2Q!#Gv%!#Fx$!#F1$!#EC$!#D>$!#C;$!#BO$!#Ao$!#AK$!#@t$!#@G$fQ2eQ2mQ2kQ2oQ2pQ!#:h,2rQ2sQ2tQ2uQ2vQ2wQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q30Q31Q33Q35Q39Q3:Q3<Q3>Q3?Q3@Q3AQ3B!#5W$Q!#5R-Q3EQ!#5>%Q3G!~b9!~y@XQ3Q!~i,S3^Q!#3Y'!suWS!su$!#3v$zO2!s}+_!s},!#6W7Q3^Q3_O7S3`O8O8Q3ZQ3\!ws$!{~%!|;%6!~w%!t+$0Q1I!~^%aQ10f1!x:%!#Y^&f2O2Q10f2!tU%!#:-/!~y%f0Q2Tf;fLO!|y%!~M%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!{3%E!s+$F!s+$!{X%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!{u%S!s+$Ti2X2H!v$%X!u`+!#Wk$!#\q$2L0!uf&S3beQ3bg01BfS3c!vP$_!#6>&UQ1Vf0Q!#Z^1LQ1NQ1|!s+$e!sj%dQ!#Z11!sJ,!#`n'O2S3e!#Z66!sR0!#_y$O2S3f!#Z;6!sR/!uE$O2S3g!#Z>4!sN/1W!sM%h!#Z@3!u@/k!sK%iQ!#Z6-!sm0G!sH%j!#Z8$S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2O2i2Y1z!zE$YQ!vv&e!vv/!w,$_O3S3q!w20eO3Q!sh%!sc/!#N/'!sg$!sY-!s|$eO3S3r!sm-!w,,3o!#Vv$!ss2!#ct$!ss-!se-!sc&!sj+S3s!t%1!w\&3n!t%%!t'3!ys$!t%4!sk-!si&!sp+S3t!t/0!x;%3m!t,'!t/31W!t-<!sp-!sn$!ss&S3u!t00!xv$3l!t/,!t11Q1k!t0B!sv-p,1W!sx%S3v!t4-!y_%3k!t3/!u@4G!t6H!s~-!ti$kO3S3w!uE-!#a`3!t5%g01CDS3x!t,H!sw'!#P`&O3S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2!#O%&_O2Q3xQ3rQ3~!s:'e!s:&sQ3}!#QP&!~e&!s>$tQ3|!s>+!#kL%3xQ3uQ3{!s>'!#4\$3xQ3vQ3z!#R>'W!s;&wQ3y!t='kO2Q2lO4!s$/Q3jg01C_S4!#k9$!#=S~!#=S~!#=SJ!#;t<!#<vEP!#IX&7!#<mF!swCYg01EJS41Q!#Jr+<O2S42Q1NO3S43!t=+S44!#=[GAQ!#=T$0!#pI-!{{$0!#ID%Q1Qf1Q1SO2O2S45!#=X0p,1GfRO!#GC$!#=W~!#=WiO2O6Q3iQ40Q1k!zy~!zyTg01EmS46!#o+$fHO3!#T8&bO2S4!#TF'k!#B$&!{R1!#V;&3O3S48!{_2g01F^S49!#p0&Q1{!#5J&bQ1IO3S4:O1S4;!s<'OQ18g01G?S4<!sJ$kO2Q1a!#pp'4=O2O3!tV%g01G\S4>!t',Q!u,,?!y`+Q4=!sB%4=!sB$!u='g01HCS4@!se0!td$2S4!#px$!s7$!se%0!se$I!se1jS4B!se+4:!#7u,I!ts-IPS4C!sM54=Q1O!sM'!#:=%4=!s+$9Q!#bD&4D!vQ-<!vQ&EO!#b4%!sM$8Q4<!sB$[!s\,FO2Q2j!vI,S4GQ4>!sF,HQ34!}8$=Q1QQ2j!#`D$!uP&S4IQ4@!sS,J!v#$<!#dU%!v5%<!t,$Q10!sc$!v5-S4KQ4B!sc,LQ4E!ug'F!v6-S4MQ4C!sN,N!sN,2jQ2i!sN,O!s_$!s=$1V!#U`&!#dz$1J6S4PQ3Cg01JVS4Qg01KBS4R!sD%KkS4S!sa$F!s%$GO1S4TO1S4UO2S4VQ!sO'LTS4W!s1%M=!s-&^!#ZY&4XQ!sl%4TO2O3!s[%Q!t#+1n!#|9$1N<S4Y!sc%NeS4Z!ts$!x`$!sQ$1nO2S4[O3!s$%g01ONS4\O2!#8h&O3!#]k,P:S4]!ss%PXS4^Q1VO1f1Q!s;$Q!s6'3!s6&!#^>$2O2S4_!s;+!sK,!sE%3O2S4`O4S4a!#<=&!#9vA!#PbYY!#8o&!}?$b!#On&4c!#:#C!#QdE!#^v$5O2S4d!t$+eQ!#^l95O6O7S4fO8!#R9C!s=8g01Q6S4g!t}U4bg01QZS4hQ3X!#;b&6Q!#`BH!u[%=O2S4iQ4hg01RAS4j!x~%RdS4!#33$bQ3SO3Q4dO!#<l'!u^Z!wAG!x8-l!t4,^!tAF!vF@iQ3YQ!#>}'!sr+44O8!s$%!#?1@i2Z4__x!#GD$Zi2[4__x3!s4$[!#as0!s%$!#8f,!{w%mf4O2S4n!#7,%4:g01SGS4o!#7>&U!|J$!#6e&bf2O2f4!#6X+Q47Q4m!sS'Qf4Q1SO2S4p!t6,!t/$qQ4p!#W13!#W=1!s+$Z!s+$[!#cD+Qf8!|Y$f8Q1Of9f=f>fDf\O!#c:$9i2\2!#a;%\i2]2q!s2%]i2^3H1!vP%^i2_3H1!#X;$_i2`3H!#c6%`i2a3H!#cT%ai2b3H!#cr%bi2c1!#b,$ci2d1q!s1$di2e2H!#BM$ei2f2H!tU%fi2g2H!#c{$gi2h2H!#cx$!#e?$X!s+$!#B};i2i!#ds%!tp%i!s+$!#C6~!#C6KhQ4!$8'$!#K2~!#K2~!#K2~!#K2'!#8=$K!#a&'!}~2!#J'PKO2O2Q!#Ie5WfS!#Ie~!#Ievg!yU$2L0!yV~!yV~!yVN`!x`^z!x`:2L0fL!xa~!xaxf!xa$!$0D%!#3;~!#3;~!#3;~!#3;0J!#3;hJ!yY:!wN$fT!y[~!y[xe!y[%arg!y[~!y[~!y[fU!y[NH!y[a]!y[&H!y[;argcfU!y[~!y[xdQ40Q1e!yW~!yWb;!$O?&b!#VI$1I!$WR&S4rQ!#\h+cO2S4s!#GV-Q!#\X3Q46Q1cQ1dO2Q4!$8-&1dO2S4t!s4'e!#HO0Q49!sY+!#Y[+d!#Y[%u!#Y['1c!#It&d!#i}$1a!s^'S4v!#J%->!sv,Q!tN,w!#\y,v!#\y%v!sB$!#_8'4@!s`0d!#Yb/d!s]&0!s]$!#Yb,Q4B!uj,u!t|'e!#Y\,Q4C!sH54vQ1c!#\g+e!s:'VQ49!wX/!#_|&!s:'!#Lp%Q!$UG+bO2S4xO2!wi$!u}-!sl0?Q1A!wY$Q!tY$b!um0!sP0!#_[,1!$Y{$!sX$!uh1!sX0!#_2'x!uk1!sK81c!yu&!sN+x!xM'VQ4DQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ!#\p3!#P`/1VQ4PQ3CQ4Q!#[a22FQ4UO1S4yO1O2!sD04yO2S4z!s:'W!s+$XQ4VO3S4{Q4Y!s7$!#\2$!x'$!#\#'Q!#[z8!#[;&!s+:!#[I$4O2f4!#[_&O4!s2?_O4!#\]34!s6E`!#qb+!#\KW!#[kE!#[086O6!#VgAdQ3Y!#Wk+!#Xz~!#^?'!~]$|!#X%2!#^<cDO2S4}!s}+!v/97O6!uZ^!#^1W|Q!#^+V4dQ4hQ4j!s2$!#]o$|!#]o%}!#]od4e!#]5_!#^9%!x25^!#]1$!#_Sz!xX&9O2S4~!#_^&50!t?C!#`$,4e!tpH!tY@!{+%7O2!u{$~!#`26S51!#`7&!#BMB!#`1$!#`%$i2j4__x4!s4$j!#`7$i2k4__p!#`Y$k!#6f6?Q1Af5Q1Qf3!#9?1!#<R+f5O2S52f7!sC,uQ!#`]15!#=g'f3O2f6!#:[,52Q4tQ5!#>g052!#?t'f8O2S53!sE010Q17f6O!#z\,!s3$Qf6!#z\%!sU/!s+>!#a:6j!#a@$!s+$k!#aF$?!#8b$53f?f!$a:%f@f=fDfEfFfJfnO!#Eh$9i2l2!$Cv%li2m2q!s2%mi2n3H1!#FG$ni2o3H1!#`U$oi2p3H1!#`V$pi2q3H1!#`W$qi2r3H1!x?%!#aM$!xW%]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!$Cs$d!s+$e!s+$!$IL$g!s+$!#aZG!s+$ii2s!#a`%!yv%s!s+$!#H<~!#H<J!$9//_!#Jg$0Q1_!#HL~!#HLS46!#AO&^O2Q4r!#G?&^O2S5!$T<'_!#GM1!#I&-!#HF59!sz/!#Gn+^!#Gn$55!#Gn&!#Du0^!$3+$!$r;+!tR$6!#Du7^!#Gw+!sL$7!#Gw+5!|w%Q56!sB$!#E05!sc'^!#Gz/^!s`&0!s`$!#E88^O2Q55!uF'_!#E88!sK056!#E81!$An$56Q1!#E8PQ!#E2;!#Da'{!#ED0GO2!#Dd0^!#DdT!#yL+!#D+6!#yN4!#y?~!#y?/!xd$8!#9u3f!#@m~!#@m358!#@mX~!#@m258!#w^l!#>QD!#?SE!vy5!#@mI!un@!uh%~!x2':O2O3Q3QQ!$8R$42Q1MQ1>O1O!#xJ3!#?9+!#?7L!#x:557Q!#w~'55Q!#wy:^!#wy4mQ54Q4q!#5\/10Q18f4!u?$Q1@!#QU%7f5!#3[$52Q1Qf5!#>-J!#x<@^O2!#=o'!#x?&effO!#=H$!s+%!#<l~!#<l9!s+$!#<[~!#<[K!$Nm/g01SdS59!%%g$Q!%,r$O2!$QZ7!sL,`!sL'e!sL?f!sL%!$QZ;!sP,g!sP+!$QX8!sP,h!sP'!$QX7!sN,i!sN'!$QY6!sM,j!u?'!$Q[2!sI,l!sp+!$J43eQ1mei2t3H!$_i%ti2u2B!#HS$ui2v2B!$ds$v!$^\&00100001!$^\+!s^$Xi2w2H!}\%wi2x2H!#}c$xi2y2H!#di$yi2z2H!#E[$zi2{2H!sb%{i2|1!y9%|o").
Qed.
  (* [comment removed for export] *)
  Lemma uE0_sp : uE E0 (EVar V_SP) = (usp mod 32768) / 4096.
  Proof.
    pose proof usp_lo. pose proof usp_hi. unfold uE. cbn [edenot E0 ev nth vals0 V_SP]. rewrite u64_lit by lia. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma uE0_envc : uE E0 (EVar V_ENVC) = envc.
  Proof. destruct uE0 as (_ & _ & _ & H & _). exact H. Qed.

  Lemma L1_range : 0 <= L1 <= 131071.
  Proof.
    unfold L1. destruct (Nat.lt_ge_cases 1 (length argv)) as [Hl|Hl].
    - pose proof (valid_argv_str_len argv 1 Hva Hl). lia.
    - rewrite nth_overflow by lia. cbn. lia.
  Qed.

  Lemma uE0_L1 : uE E0 (EVar V_L1) = L1.
  Proof. pose proof L1_range. unfold uE. cbn [edenot E0 ev nth vals0 V_L1]. rewrite u64_lit by lia. reflexivity. Qed.

  Lemma edenot_uid : uid = edenot E0 (EVar V_UID).
  Proof. reflexivity. Qed.

  Lemma uE0_uid : uE E0 (EVar V_UID) = bv_unsigned uid.
  Proof. reflexivity. Qed.

  Lemma edenot_hw : hw = edenot E0 (EVar V_HW).
  Proof. reflexivity. Qed.
  Lemma uE0_hw : uE E0 (EVar V_HW) = bv_unsigned hw.
  Proof. reflexivity. Qed.
  Lemma hw_range : 0 <= bv_unsigned hw <= 0x3FFFFF.
  Proof. destruct Hhw as [Hx | Hx]; rewrite Hx; split; vm_compute; intros Hc; discriminate Hc. Qed.

  Lemma u_e_sp0 : uE E0 e_sp0 = usp.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+5|p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001dS10g002@S11g002^S12Q!s%|g003CS13Q!s%Lg003hS14O1O1S15O1!s${S16p,3uspO2g004MQ!v6$6AS17!s>%Q11!uJ73Q!tk'8O1S19!s2%:!s{';!su$6^S1<!sg'!sU&=!s6$!uc/!sB,>O1S1?O1S1@O1S1AO1S1BO2S1CO2g01UTg00B[S1Dg00C5S1Eg00LdS1F!ty:!s}&GO1S1HO1S1IO1S1JO2S1Kg00;>S1LO3g01WHg008oS1MQ1DQ!s~$CSS1Ng00EGS1Og00G7S1Pg00HgS1QO1!uV$JWS1R!vE@!s%2I!t_%S!s,%T!wK,U!s/'VO1S1WO2S1XO3S1YQ!ta'Q1NQ1OQ!tR$K4S1ZO1O2Q1RQ!ut0UO1S1[O2S1\Q!u_%]O3S1^!sm8MDO1O2p,4argcO3!sJ8O6!sJ&env!sJ;Ph!sJ%2L0!sH:RX!sH%1W!sG:TG!uE&g00A7S1_g00AaS1`Q1SO1S1ap,4brk0O2Q1[O2O3!si5V8!t2&GO3O2!s$'S1bO2S1cO2!tF$YQ1c!sa/g01Y9O2!{i&3S1df0!sL'MQ1^Q1bQ!s:%^Q1bg01Zj!tH41\^S1e!wU5!x4$f!t~$S1g!y~$BfS1hg00[[S1iQ1aO1S1jg01^NS1kg01_6S1lg01SdS1m!tm%_bS1ng01aPS1og01b<S1!t'$1S1qQ1PQ!zL$3S1rO2S1sQ!s^'clS1tQ1lQ1nQ1oQ1pQ1JO1S1u!sZ$Z!sZ%v!sD-[O1S1w!sD$e!sD%xO3S1yO2S1zO3Q1!up+_Q1af0!vT,i201bpB0120Q1h!sO$k!tH$m!vA$vO2S1{!s4'xO2S1|O3S1}!sy2!s\'sf0O3!t+,!t#/g01e[S1~!sT$o!sy'qO2S20!s4'!v0&2S21O4S22!t48f0Q1}!t4;Q!t/3uO2S23!t/-!}3$S24O4S25!u=922!t8,|O3!t:LwO2S26!t:-!yp$S27O4S28!t:AQ25!vZ$!v\<0^KS29!s_$WO2S2:!wI:!tb&f0Q21O4!t'+Q28!u@>!t#&JO2S2;!t#AQ2:!t$$S2<!tA64O4!t8H[O2S2=!v1:!t#3Q2;!t$$S2>!t;07O4!t8<EQ1FQ17!t#&2<O2S2?!t51!ss,Q2=!st$S2@O3S2AO2S2BO2Q1<Q!#;;%SO1S2CO2S2DO2!t+$DQ1Ef0!|V,11z!tM$1S2E!tP7>O2S2F!s4'@O2S2GO2Q2DO2S2H!sy+!s[&2?f0!sD&!uS01!t%+g01G?S2I!sx':O2S2J!s4'!z6$K!t-+L!t-2f0Q2H!t-AQ!t%,;O2S2M!s4'4O2S2N!t%+O!u14L!t2,!uX'!t9L=O2S2P!s4'7O2S2Q!t9+R!t9;Q2O!vM+!t9@W!sh3!tK$f0Q!vJ+!sw+Q2R!sxGJ!sx8Q1W!sy,S2S!t<3!v]'!t3J[!uo4!sx0Q1J!sy,S2T!t6,Q!t+1!t3@X!u@;!vy+!tK'!t/&Q1[!t0,S2U!t3G]!vM<1XO2S2V!ss&W!uV2!tR,!t6Ig!vP4!sx3Q1]O2S2X!t?&Y!uJ+!y`3!t6@!t#-!si-Q1gO2S2Z!t&&[O2S2\!s3&!tD$^Q!#3''2V!ty-!|C$]!t;:2\!sP/Q2V!#=_-!sP1X!sP2!t$&[O2!sX3g00dIS2_!sQ&!#JY&p,5CHEA!un$!#9f$`O2!sx%p,4STR0Q2`O3S2aeS2bQ2aQ!si$g00Z;S2cg00dcp,4rseqp,2spp,3top!#F-$v!#Ei$pp,6execfnO6S2dO1S2e!t2,1WQ2eO3S2feS2gQ2f!t/%Q!t&$ee!sp;3S2hO1S2i!t|-LSTRQ2iO3S2jeS2kQ2j!ss/fm!tw+!sz/O3S2lO1S2m!sq,!v2%Q2mO3S2neS2oQ2n!sr/h1S2pg00hT!ss22S2qg00iTS2rQ2rg00Y\S2sO1O1S2tO2S2uO1S2v!uw-GQ2vO3S2weS2xQ2w!t6/Z[S2yQ1iQ1`Q1H!sl%zg00j3S2{g00[;S2|Q2zO1S2}Q2rQ2sO1!ta&g00jOS2~!sE%30O4O2S31O1S32!tM,2L1Q32O3S33eS34Q33!tN+Q2yQ2zQ2{Q2}Q2s!s}&Q!sp'5O1S36!sp/0Q36O3S37eS38Q37!sp1}!vB,39O1S3:!x&-envcQ3:O3S3;eS3<Q3;!sd5argvO2S3=O1S3>!sd-argcQ3>O3S3?eS3@Q3?!sd&1_Q1a!zS%O2S3A!s[-utopQ3AO3S3BeS3CQ3B!s[12s!sZ$D!sZ,3uspQ3DO3S3EeS3FQ3E!{v+joS3G!yx&!#K/$!v5&RZQ!s?/3S3HeS3IQ3Hg00o2Q2w!xy-1F!ug$qO1S3JQ1=O2S3KO3S3Lg00m!#=u$!~P&O1Q1Ef0i221x!~B$2!s>-!tb%oY!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%_!tP&O2Q2v!#A%$!sz%3KO1g0107g00n1S3M!tR'!wa%c!sR/!s]/M!x-+f0O1O2!s>&2uQ3Kg010\Q3M!s%&!sw,p!sz&2c!#A0$1BQ2qQ3J!sr&3JO2Q2tQ1=!wp'=O2OBO<O<f7O4S3NQ3Lg011eS3OQ!{R%PQ10Q1LQ32O2S3Qg012JS3Rp,3apcO1!sD%g012m!s9'O2S3SQ3OQ2dO1S3T!sg&2eO2S3UQ3OQ!{b%V!t$'6O2S3W!s?$!zY$X!s?'>O2S3Y!sq$hO1S3Z!sq'iO2S3[!sX$!{q$\!sX':O2S3]!sX$lO1S3^!sX'mO2S3_!s?$!y3$`!sX'JO2S3ag0153S3b!zb&1WO2S3c!sJ%!#8W%2S3d!s[&!sE%e!s4'fO2S3fpB1000!s+%S3gg01EmS3h!sx0iQ3dQ!s_,XO2!s\1jg013KS3kQ1=Q1BO2S3lg00B?S3m!sX$!{7$n!sf'BO2Q!s?&C!sq3o!sK'!sY$pg0143S3qg014OS3r!t/%f1O3pB0000i242Ha!y{$4S3sQ3pQ3q!si'!t'/!sF$tQ!vI,[O2S3uQ!v;,!s7$v!s4'\O2S3w!tj1x!se-!wF$y!se-!s7$z!s4'KO2S3{!se1|Q3bQ!~=$f6O3S3}Q3p!x='!sV$~!sP&40Q3bQ!#?F&4!zk&Q2ZO2!s1'!s?$!s4+[!vd243Q3hQ!#X0&44Q3fQ!uQ,g!sT35Q!x$%2CO2S46Q!wp+2C!wp+!t@%7!s_18!w6&!w^%2C!w^,!wX&49!sH&4!wP14:!to$!#^H%4;Q3wQ!v[,]!to3<g01F^S4=!zT/4>g00][S4?!#5D$Q1WQ1LO3S4@O1!#7a/!#AZ%fO2O3!sy'Ag01G\S4B!sy0C!zV'!s4$DQ1M!vY$m!vj$WO2!tg'S4Eg01HCS4!#\B/4G!sR$!tV$2!sc$!s4%f!x#&f!s?$!sk,Hg01HjS4I!sk0JQ4@!uI'X!uI$!sV'Kg01IPS4L!sV0M!sV-f!#D,+!sY%N!#Ip&fQ1EQ4=!w;,OQ!vX,J!vX&PO1S4Q!s<'\!vX$XQ1F!s\,R!vc/SQ4B!sA,T!v['!s4$UQ1M!x?&4R!y]%4R!sB$!uv,VQ4!t%-W!sf$!tY$2S4X!v^'J!sf%10!sf$!v^0YQ4I!sf,ZQ4P!u1']!vV0[Q4L!sN,\!sN,4RQ1\!sN,]!#L0%4R!vK%f7!|P&^!vJ-[!vJ&_O1S4`!#<X%8!vI$!#J;$Rf8!#d9$2Q1F!s2+!t4,aQ4B!s=&S4b!vS'!s4$c!vS,1Ff9!s<&d!v]&d!sq&!so'eQ4!sK,!ze%[!v\&g!v\'[Q1Ff:!sJ&h!vf&h!vf2iQ4I!sK+jQ4_!ub'Rf;!s<$!vl0kQ4L!s>&S4l!sT-Ff<!s<$f<!sS,mQ1R!s=&S4n!sM&=!s6&o!zR&!#NW$1!#Oj&!w2+2D!w2&pO1S4q!s<'!sT$2O2S4r!w=&2DQ1RQ4r!#O8&1F!s3,!tZ'Q4B!s;'Q47!w//!sx&3O2S4s!#5@%t!w:&t!sl&!sj'FQ!sI&Q3m!tn&2S4u!w5&2D!su,4O2S4v!su&w!w@&w!w@0Q4IQ!sI&Q4p!w;+!sg&5O2S4x!sD%!wF,Q4LQ!s<'!sZ,!tC'6O2S4y!sD&y!sZ+1RQ!s<'!sT/7!#UP'EQ!#6[+!wa$zQ!{B'!#6C,!{F&!sO0{O2Q1\!{F/|Q!#6T+!sI$}Q!{?%3w!zQ$\!{,2~Q!#6D+[O2S50Q!z~0\!#6<%\!zt151Q!#67+!s^$2!zJ,4{!zq/53Q!#62+!sQ$4!zu-\!#62155!se$!#5W$!z^$!#Hb&56!~f-=!zZ%57!#9d&!sM$!vD%=Q1R!s\,8O2Q3K!vA-59Q4B!sF,:Q3n!uf$~Q3mQ3K!#F^$!u^+;Q4F!sS,<!v5$!tK$!#9Y'=!t,$Q10!sc$!vC0=Q4I!sc,>Q57!t{&58!v@0?Q4L!sN,@!sN,3KQ3J!sN,A!s_$!s=$!yK0JO2S5BQ!#93&!yK1J!yK-!sO$CO2Q1!v00D!yK-!sI$EQ!#99$3{!uY$K!#9105F!yK-!sV$GQ!#9%-1!v-&1!v-3H!yK-!s^$I!#8\+5C!v10J!yK-!sQ$K!#9W,K!yK3L!se$E!t@$E!s%Pg01J6S5Mg015dS5Ng01fES5Og01KBS5P!sI%KkS5QQ1EQ2r!s%RtO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO2S5bQ!t\%5`O2S5cO3Q5OQ!tz$!s?&2sO2S5d!sM'WO2S5e!sM-g01LTS5f!s1%M=S5g!s1&^S5h!#~`$2S5iQ!ul>5aO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO2S5qO3S5r!tn'f!s+$!t$'5jO2S5sO3S5t!sH1g!s+$h!#~[$2S5u!sX'UO2S5vO3!sU:V!sU%w!sU'TO2S5x!sU3!tN+SO2S5yO3!u`'tO2S5zO3!s$'!vx-!s`12rQ5pO1S5{O2S5|O3S5}!wJ05nO2S5~!s:1^O2S60!s:1]O2S61!t41!ud+VO2S62O3!tM-xO3S6!to+O3S64!xn4!#]+$O2S65Q5d!xh1N<S66!s1&eS67Q1E!|r%68!sR$S69!ss4rQ5{O1S6:O1S6;O2S6<!sJ'!xH+b!w%:_O2S6=O3S6>!sH&!tM$Q68!sH'XO2S6?O3Q62!uM,!wBA6;O1S6@O2O3S6A!t~06:O2S6B!s:'|!sd-eO3S6C!t+%g01JVS6D!tb1!v+%!$-3F!s%~!s%:VO1!s$kS6E!s95F!s5-2S6GQ!|F-!v=0[O2Q65O3S6H!sE'!yI46@O1S6IO2S6J!sB'~!y8:lO2S6KO3S6L!sH360O3S6M!tT7WO2S6N!sj'YO2S6OO3Q6?!yZ/!xX&ONS6PO2!s$1Q5MQ5Ng01g1g01g!#pN$!w4+>O1S6QO1S6RO1S6Sg01h>!t9$!#og$1Q!vb$2Q14!#4,,5O1O2O4!z{>5oO2S6TO3S6U!uM'!sQ'6?!sZ1wQ!#4J$!sh2RO2S6V!~Z%WO3S6X!|=1!wT,q!s/'e!t[:mO2S6YO3S6Z!t:$!s$%S6[!u6-!#5-&6T!x7,!#4/&Q!|O,!xz4!wt&GQ6VO3S6\!s='!}Q+!x~'!xe,!tc%kO2S6]!u$4bO3S6^!u?:[O2S6_O3S6`!tM1NQ62O3S6aQ5v!y03!u8%!y/+!v`-!wa+=!s/'0Q!w,%!w/%!v?%!#6x-!uM+6K!tO18Q!#<j$!s:%a!u6'v!w6-!vf0!#471T!y{$5z!si,5!si'd!sS3!}y$2!t#-Q!{\03Q2~Q5NO1!sA$2|!s2$g01P:S6b!so$!s+3g01PXS6cQ1EO1f?!s;+6PS6dQ1Ef<O2S6ef?Q!sJ&O4S6fO4f4!sl'!sa1Q!s\%?O2S6g!s\1hO4O4f2!tR1!sd&6!sd0>O2S6i!sd/O4S6j!t2,!sR-:O2S6k!t81l!sa1O4f1!up5!tJ+5!sv0=O2S6m!sv1nO4!tJ89O2S6o!sR1pf8!tJ/f3!sX07O2S6q!ss8;O2S6r!ss1s!u?3O4g016nS6t!s;$g017LS6ug0180S6v!s;'8[S6wg019:S6xQ6xg019ZS6yQ6uQ!sL&Q6wQ!sB$Q6yg01Q6S6z!sB::^S6{!sB:;BS6|!yI%;mS6}Q!#?R'~g01QZS70Q!s<&LO2S71!u8$=ZS72O7O6S73g01>^S74Q6xO1Q!t79Q!t2'=7S75!st$GO2S76Q70g01RAS77!sG%RdS78!vs$~Q!sP&!#8<$?O1S79O1O2S7:O3!sC'3Q1GO1S7;O2S7<O3O4Q!th$8Q!t`+!vQ8!s=<!u6>Q71g01?@S7=!v2'[O2S7>!tC&S7?!tD'g01::S7@!t2Z<PS7A!uv-3Q7;O1S7B!uv%C!t?+D!ssBCQ7=Q!to+!v6_z!uAV>Q70Q71!tL'6S7EQ!y?GQ!y/$Q!y&$Q!x}%7>!v,06QO1S7F!v,%GO3Q7C!xj~!xj%Q7=g01EJS7H!z_$!xp%=O2S7IQ1aO3S7J!w_+K!tR+!xsYQ!xn,!$Q%%2S7L!t,&!scBL!xc$J!xc~!xc?J!xc4M!xcJ!xW23Q18!un%NO3S7O!y%4J!sP,6R!sP%PO3Q7L!xye!~$,!x-d6SO2S7Q!y0+R!saBQ!}ik!|{L!w5+2!#3m%S!vk%T!w8-OQ7Q!|p~!|p+Q6~!vH+U!|Ro!#6:&V!t,+W!sfBV!t]0!wO_3!wOJC!{I3!#;K/!~c&XO3S7YQ7V!wU~!wU-!#5<$WO2S7Z!vY+[!w`gT!su+\!sVBT!{y$Z!#5#~!#5#=Z!#5#3]!#:d[Z!x>'4O2S7^O3S7_Q7T!#4_e\!s_D!wYF!#@X+`!uYJ!s^%N!u5+!zJ}AQ76!tm+a!t4C!u7-7D!te^!t8E!u/G!|H,b!te,\!teH!#7`E?O2!z#$X!t4&!szf6QO2S7c!s}$^!u3+d!t$a<!|W0!sr`!#4E%6O2S7e!y20!zvJ!}K%_!s/'Y!#>t$3!tp$6!{4-!s$Cg01?g!t7,yO2S7fg01@If0f2Q2_g00_aS7gg01A;S7hO2Q1DQ!s6%[f0f2O2Q7hO3dg01BG!uL$Lf1O3O4S7ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!$>c$9i2:4__x!$@2$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!$4M$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%F!v4$!s%L4Pg01SGS7j!#t+%7k!#tF$f4!#vq'f?O2S7lf5!$%8-!$,6+f;O2S7mQ3m!$'Q%!$#z+_Q!s~,n!s~&6!#~>'f@O2S7of<!s~/!$&,+f!zo$pQ3mf6!$%q1p!s~-!$'R0<O2S7!$'R+fAO2f7!u-:AO2S7sQ3mfA!u-1!tz+?!tz,>O2S7tfB!sr/!$3_+fBO2S7uQ3mfB!#yU/Q!vn+B!vn,:O2S7vfC!sr/DQ1MQ!sh+!$8/,Q4@!ud-!$Hy%f>!st'Wf;O2!sq0!t_%CO2!$<W'fDO2S7x!sF%!sL0?!sL/GO2S7y!sL6@O2Q3eQ!sB3!tW$Df?O3S7zQ7z!s8'!$$\$7{!sd$6!tK%|!#{4&!u+'!vO$}!v2,CO2S7~f!xU$fE!uC'!s+~!s+1128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0f2f@fGfMfTf?f[fNQ2NQ2Kf1!#~3$fFfUf\f7fDfEfKfLfRfSfYfZf`fafefifmp+01Gp+01Kp+01Op+01QOQi2G7__arithpB212Gi2H2r5!s2$Hi2I2q!s2%Ii2J3H36!s3$Ji2K3H3!s@%Ki2L3H34!s3$Li2M3H33!s3$Mi2N3H32!s3$Ni2O2r!sL%Oi2P2q!s2%Pi2Q3H31!s3$Qi2R3H30!s3$Ri2S3H29!s3$Si2T3H28!s3$Ti2U3H27!s3$Ui2V2r!t@%Vi2W2q!s2%Wi2X3H2!u$%Xi2Y3H2!u$%Yi2Z3H2!tN%Zi2[3H2!sZ%[i2\3H2!u$%\i2]2r!s2%]i2^2q!s2%^i2_3H2!u$%_i2`3H2!u$%`i2a3H1!u$%ai2b3H1!u$%bi2c3H1!u$%ci2d2r!sf%di2e2q!s2%ei2f3H1!u$%fi2g3H1!u$%gi2h3H1!u$%hi2i3H1!u$%ii2j3H1!th%ji2k2r!tZ%ki2l2q!s2%li2m3H1!t4%mi2n3H1!s@%ni2o2H!u#%oi2p2H!t~%pi2q2H!t}%qi2r1r!s1$ri2s1q!s1$si2t2H!tz%ti2u2H!ty%ui2v2H!tx%vi2w2H!tw%wi2x2H!tv%xi2y7__sat!tU&yi2z!s7&!ts%zi2{!s7&!sY%{i2|!s7&!sv%|i2}!s7&!t;%}i2~!s7&!tX%~i30!s7&!tu$30i31!s7&!uP$31i32!s7&!um$32i33!s7&!v2$33i34!s7%!xQ%34i35!s7&!tx$35i365cstr!sy%6i37!s5$!tA%7i38!s5$!ta$38i39!s5$!u%$39i3:!s5$!uI$3:i3;!s5$!ui$3;i3<!s5$!t7%<i3=!s5$!tW%=i3>4cst!w_$3>i3?6heq_G!sD%?i3@!s6$RZ!s6$@i3A7heq_usp!s7$Ai3B8!s7$to!s8%Bi3C!s8$argc!s8$Ci3D!s8$env!s8%Di3E!s}$L!t5%Ei3F!s6%!tr%Fi3G5!tU$!s5$Gi3H9heq_CHEAD!s9$Hi3I!sz$LSTR!s8$Ii3J!sZ$W!s5$Ji3K!sG$STR!t3%KQ2Yg01h_S80Q2XQ2DQ!$f>%!$e;$!$dL$!$c^$xQ2wQ!$a2$!$`F$!$_f$!$_-$!$^W$!$^&$3IQ3HQ3NQ3LQ3PQ3QQ!$Y?,3SQ3TQ3UQ3VQ3WQ3XQ3YQ3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3gQ3iQ3jQ3lQ3oQ3sQ3tQ3uQ3xQ3yQ3|Q3}Q40Q46Q48Q49Q4:Q44Q45Q4;Q4<Q4OQ4SQ4TQ4VQ4WQ4YQ4ZQ4[Q4\Q!$I53!$R`'81!$@\'!s:$7Q2ZQ1F!sF,!$Hn-83Q4B!sA,4!#@L-Q82!$D$$82!$@S085Q4!sv-6!$@P/!s[$10!s[$!$:'-87Q4I!s[,8!$?z,g!$:$-89Q4L!sN,:!sN,82Q1f!sN,;!$p$%8!$CX$>Q4AQ4CQ4EQ4GQ4HQ4JQ4KQ4MQ!$O}2zQ4|Q4}Q4~Q50Q51Q52Q53Q54Q!$AC156Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q!$>Y15BQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ!$;rL5MQ5N!#{f,!#}-'!$$s&62!#{R,!s/%!$4l&6V!$%,/zO3S8<!#{t,5OQ65!#{z38!$,l$8!#}J'!$#p'1!tA4!#~}1ZO2!$-j28!$-~%!#}<,!#|?,!uU=!$'S,!u&'!tx-!$/O05\O2S8>!tc36OO3S8?!vO3!sF,2O3S8@!sF'V!un$!ts4!#~+6!#{/6!#{5/9!#yl/8O2S8Af9!#zR/9!#z=55O2S8B!sO/!s[A!t<&!#~e'o!sU2!#~F1q!t$=!#}U4!u@3!tu-6O2S8C!tuA!sO$3O2S8DO4O4Q!#|;%!#ZxR!#elJ!#Y[$!w/$E!#ew6G!#z++!w'$F!#`\,S8G!#\gZ!#n@C!#deI!#m`~!#m`1!v>57>Q7QO3!#cih!#l~C!#{UH!#lA~!#lA3T!yH7^O3S8H!#zR~!#zR+AQ8E!#`O&8I!t4C!#de-\O8O8S8J!thZ!t;Fb!vcJ!#r$-2Q!#tM%8K!uM+L!tx%M!t?D!#cG`8F!#cG/S8N!su`!#c?$!wd-O!{FC!x[GH!#d6&!uAAH!#~b3!s$5Q7fQ7ipB21!#Qe%!#Mz$!#aA$!#a9$!#a1$:!#a}$!#au$!#am$!#ae$!#a]$!#aU$Q!#?p=!#\@'2!#Y4+9O2S8Pf3!#^$97O2S8QQ3m!$gm%!#^$4!#`|'[f:O2S8Rf8!#^$9!sE$SQ3mf:!#^$9:!tf,5O2f;!so-7p!#\]+<O2S8T!#Y~-Q8QQ3eQ!s;2!s{&f7!%NO&f:Q1LO3!#\M%:!$\k$!#G;$7v!#G;$7v!#ah/!s+\!#[]U!#[9%Tf?fFQ2N!#[0'U!#[+%YfZfafef~!#Zx'IOC!yB$G!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#jh$g!s+$!#\U$!{F%j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#k:$!#Vr$!#W'$s!s+$!#kC$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#\T$!#\g$!#]:$!#]M$!#]`$!#^$$3!#U'$!#Us$!#Uh$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!w^$3!#Ra$E!s+$F!s+$!#S-$H!s+$I!s+$J!s+$KO3O6Q2]Q80Q2\!#RQ~!#RQ]bQ!%?2&8U!|E&2XO2Q!$}[+Y!|F1S8V!#S/B!%#4&7O3Q40Q41Q43!#S?e81Q83Q84Q85Q86Q87Q88Q89Q8:Q!#Pp2!$qq$Jf8!$qq'!#m/&8P!$qQ/8P!~y&Q1F!s3,!#5A+B!s;'!$qQ2!#3Z%S8W!#T#%W!#nT1!sI+Q!$q<5Jf;O2S8!w@'Y!#T6%Y!$q<3!sI&!$q<3J!#6/$!%&i$!$q<1!s<'!$q<2Jf=O2S8[!sD%8[!#m:+RQ!s<'!sT/>O2S8\!s>+!$uf'8O2S8]!vv2!sA%9O2S8^!w$1^!w$/!s3%S8_!w'2^!w'88R!sU&`!w'&`!w'4!sI&!w'7[!w'%a!sj&b!w'&b!w'5a!w'57r!vy7!s<'!$u74!vy$c!t9&dQ8c!v|0c!v|/7!$wb$S8eQ!#X\~!#X\~!#X\0!s%5!#V?15cQ6=!$[>/dQ!$hv$!#VO'=Q60!sH26?O3S8f!sK-!$cS&!$cH8v!#Y9-!#VT2JO3S8g!s='!$[B&6TQ8@!#Wn3!$Z:&!$\O$!s:2!$Vk+!#Z&5!$Vq-!y$$h!$a+,IO1S8i!#Z',!tl,<!s:,!$gZ&6Z!s8'!$ll'!$gl&!$gS+0!sp38>!u%28h!$YY%!$[#7O!#YL0O!$a61!wf0!uk&>Q5dO!#[>9s!t]3!$q7$!sh+!uf+1!tI4!#ZoW4Q6l!$V_$j!$Xn;5Q6f!$W'38A!$Uu-f7Q!$YY$!$X=A?Q6s!sq%!s`+?!sO;n!$Wg-p!$W34!#Yq~!#N/+!$@_:@!#On$j!#Yv+HO2S8k!$I5~!$I5&!$D+H!#Ys~!#Ys3F!#Ys6:O3!$Cqg!$C9D!$VJI!$Bd-S8l!t][]!v3\ZQ7cO3S8m!#Yv0S8n!tZ[!$TZgX!#TfG7X!#Tf3S8o!u/[!$S_Y2!$ol%S8pO3S8q!$S_>!$YZ%8rO3Q7X!zFf!w3h^!w3I^!w36s!w3~!w3,!#5>+9O2S8tO3S8u!w-7GO3Q7^!$WW~!$WWNP!#]b'v!sVBP!#5u3S8w!#5x~1!$R~08qQ7P!#hb~!#hb'!$ZNG!#hb~!#hb3V!u}-u!$Z6g7W!s_D!yTE!$ZX+8x!u@J!#cy$t!#7k,y!u:]D!s_C!$R3P8p!te+O8S8z!teZ!t8GF!vW+{!u:N7WO!$R6\!t8F!$Qa,D!uz%|!y<`8k!#kE1}!z3ae!vZ0!t{,!#5U\!#7B$^Q7XO3S8~!#9[G8~!#9[490!#kU6O!#ke~@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!$M^Q!#j['3Q17Q7lf4!#l93!#k;'!#l/75!s^$o!#k4/!$J3%!$Mq&!$J3-!$J#'7!$Gy+9O2S91!$Me5!#mQ&!#Z$/!$MO'8c!$ME+CO2!#mO0!$NM,8O2Q3mf8!sm;\!sm,DO2f9!uw47xQ3mfD!uw:!$M6'[fAO2fE!#n}9EO2S9!tW$E!#n}9!$K''JfBO2S93fF!sr-92Q3zQ!$L{19!$Lt,FO2S94!sE07s!sE,IO2S95!sE1uQ3eQ!s;3{Q7|!#^Y,7fCfDO2S96!#^W$9!$R20!s+~!s+7!$L]~@fNfUf[fbf?fFf\fcfG!#pS'MfT!$L[9gfhfifjfpfup+01Wp+01YO!#pI$Gi3L2!$By%Li3M2q!s2%Mi3N3H4!#mb$Ni3O3H4!#mu$Oi3P3H!#mR%Pi3Q3H!#me%Qi3R3H!#mx%!t,%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!#r:~!#r:~!#r:~!#r:L5i3S!$HS%!sC%!vU$!#rQ~!#rQLWQ80Q2V!$E|~!$E|~!$E|=!#h{L!$FNL^Q4aQ4bQ4eQ4fQ4iQ4jQ4kQ4lQ4mQ!%e2$!%e$%!#iw~!#iwX!#dU$!#d9'5x!#dU&!$?g&5z!#d^%!#cp%!#e/2!$@X'!%Du'62Q6W!sX&!$CR1!#h@+!%B^&!%Q7$!s:%_!sC4!%Ty,xQ!%FT$!#fn1!#eMJdQ1Ef4O2f7!#dv0Bf7!#dv0!$>n,7!#dJ7!s<+q!sU22!s401!scA!tL%C!tL@!$@2H!$>e\!#`fC8L!#F?AK!$|Lj!#`cK!$>e-_Q8K!#QwM!$:,D!$8UD!#KlF^!#Ju2!t<;!$8Ra!#Tt$!$u#';O2S97O3Q7AQ!%8u$7IQ1`Q1AO1O3S98!teK!$9Bf7_!#LpG7_!$9BC!#LYdQ1!#Ki?!$9-,7O2!$9'0!#K8$!$q'%!#K88!$8y'Wf3!$pl1!#GI$4!$mk$8S!#EK-!sB&5!$ma$!sB3!t#$8f5!$81'8!$81+7f8!xZ$Q1C!%jh%6f9!$8C-91!#Gy%1!#Gyb!#G=If0f2f?fT!$l7-Uf7!$8%&p+01C!$8+'H!$81$@!x3$!$81~!$81~!$81~!$81~!$81z1FQ2!$/#%80!s1%!$89~!$89]!&Q^$!$8$&V!$86/W!|91!#E>%8UQ8V!sb$\!sb0\!sb0!&501!$8iD9!$8iG!#F+~!#F+D!$5F$Wf?O2S99!$2W%!$5F-Wf@O2S9:!$5F/9:!#3~%Q1F!s3,!$5C-!s;&!&'s6WfAO2S9;!$3#$9<!#4y%<!#Y\04FQ!sI&!$5M27}!s`&=!wp%9=!$5C3!sI&!$9H3WfCO2S9>!xT&!$5M/!s<'!$5M2W!#Wk$?!sD%9?!$5J-!s<'!sT/EO2S9@!s>+4=Q!&X$$7l!s:&FQ!$9O%!$=N3!&YK-@!sD'8_O2S9A!wF1A!sg'1F!s3,!wF0!s;%!wF3!t0/A!t0+`O2S9B!vt&!&>u%9C!s|&!wV-!sI%!wV3!sz%93!ss&bO2S9D!ss&E!wi&E!wi4!sI&!wi0!vG&~!vG+!$:%%O2S9F!s;&!wz1F!sk3!uY1!tR$G!tg&dO2S9H!s3%9H!x50!s<&!sg5E!vB+e!&0}/!sE&F!x14!s>%GO2S9I!wy1I!uA&!vK$!s3'!wy0!s;%!|A7JfHO2S9J!vt&K!wi&K!sl&!wi-!sI%!$Bm8IO2S9!&D<%9M!w`&M!w`5L!vs3!$Bm&JO2S9N!wO8N!wO5!sZ%KO2S9O!w<&O!w<0O!w</!sT%L!w+5[!w+:[!w+%!$Fi09!$Fi-9!$Fi69P!w+<[!w+%Q!v@&!&A/%9R!w+5Q!w+<[!w+%S!sj&T!w+&T!w+5S!w+9[!w+%U!w+8U!w+9[!w+%!#;?%9V!w+0V!w+3[!w+1!#WV~!#WVBp-0p-0!s5$!s%X!$Ba2|!#V\&!%tX&!%qB'5b!#X1'!$=m8!$=M'BO3S9W!s='r!sx4Z!t%-tO!$?F4!tcFYQ6KO3S9!%w]'!$D/$!s+%9X!s2,!tj2!&&n-!s%+8iO1S9YO1S9ZO1S9[O1O1S9\!$Bb-!s^$9[O2S9]!s:1ZO2Q!&%H&!v5-!%wR'!%wi'5!#Zb+!%~&39\!%s}$!t|19]O!&0D99Y!tk-!$F/'!w;+!%v{'!%xo4!%xd'!%xV'!%~Z+!#];-!$D7?O!$D;7!$BzO!#[7/C!#\i%BO2!%uP-kfC!#[3/C!s]2!%u''i!sO1!$Cl4!t<8C!t<$!%tL'e!t<;!#\t$A!sE/!#]9+!sp$@O2!tP3!$DSA!t'+r!uZB!s6+g!uZ4C!t$Am!t$23!sU1o!uF0C!uF0A!uF7!$Ed~!$EdF3Q!'<|$!{`$!$E[O!$5O~!u0:!$=c+:!t~$!$5bg!$=1C7Rg01>:S9^!sE7fEO6!tM_!$<OI!$@>>A!v'%Q!v'~!v',WQ!u~:F!u~~!u~-!$?66!$Mc$!$JNN!$ET~!$ET$!tp%V!%#/%!$EA=9!}3&!$E>O!$CW~!w-%m!u'7:!$C>~!$C>R8r!$4YHr!$R2~!$R26!$C818r!$C8~!$C8&!#j8FG!#j8HG!$Cb~!$Cb7P!$Cb0G!{pO!$T;C!$S%[8v!s_+!$C$F!$Ac[!$A6O8vO!$A6~!$A6,!yhGc!wn+!v>F!$B#C!$ARb!yW%FQ!#t:&!#t#4!$@2H!s$/!$@>~!$@>8i3T5__x16pB013Ti3U!s5$!t@$3Ui3V!s5$!tI$3Vi3W!s5$!tR$3Wi3X4__p1!s4$Xi3Y4__p2!s4$Y!#R4b!$AP1~!$AP6TQ3m!&ka%!$>W45!$>W+DO2f=O!$@,8=O2fG!sd,!$?}'a!#YI'fEO2f>!se:>O2fJ!se6Z!se,FO2f?!se:9!$AS$9!#YT0!sm+17fAfBO2!ss,GO2f:!ss4!$DR&!sl999!sf,H!%0h1!%2M-HO2S9_Q3mfH!vr:D!vr,CO2fIO!$BK295Q3mfI!$BA9IQ17Q9GfJO!#yq3yQ3mfG!#yq9C!s^$@fHO!#yj2KO2Q3zQ9_!s<%!sB&95!$BW+JO2S9`!sE1!$C=,O!t<'!sB'4Q3eQ!sW27y!'+j'fN!sW2!uP+!#zV+I!#zV3JO!#zV,17fI!te%a!#_C%a!x#0!s+~!s+[!$C~ypB113T!s+$U!s+$V!s+$W!s+$X!s+$Yf0Q3mfM!#`9$3mf!#ic$!%j=%NfUf\fbfif?fFfMfpfcfjfq!#}4'Tf[!$Df=nfofufvfwfx!%6U$Dp+01Fp+01gp+01hp+01iO!#|K$Gi3Z2r!#yo$Zi3[2q!s2%[i3\3H5!#zT$\i3]3H5!#zg$]i3^3H4!#zD$^i3_3H4!sZ%_i3`3H4!#zj$`i3a2!%b-%ai3b2q!s2%bi3c3H4!#{=$ci3d3H4!%b6$di3e3H4!#{]$ei3f3H4!#{p$fi3g3H4!#|'$g!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$FN~!$FN~!$FN~!$FN}!s+$Si3h!$FT%!sC%hi3i!s7&!sN%!u@$!$Fe~!$FeLQf0O6Q2Nf2O6Q2Kf6O6Q2Pg01C_S9bQ1[!$F|~!$F|~!$F|9!#d5%!#d1+!#_,$!#^{'!#WU:`!#DaA>!$7l1!#Cu:Q1MQ3vQ!%eS$!#8j$f!%pJ$!$2h$!$/t~!$/t~!$/t+!y_$MQ9bQ1J!yS~!yS~!ySs8x!ySA6~!ySOz!yS$J!yS~!yS~!ySHJ!yS$W!#4$~!#4$~!#4$qb!#4$AZ!ySOe!yS$W!yS~!yS~!ySHGg01iBS9c!'p$%!s;$FQ9c!'qA%!s6$?!s6$:Q21!s6%Bg01k9S9dQ2>Q2@!s;$!'r612AO3O2Q9d!s3&!s^$6g01m0S9eQ1O!#Mo$6Q23Q!s6&J!s6%0!s6'W!s~%|g01njS9f!s;$oQ!'{E,4O6Q1{Q!sA,!'{~+!sA$s!sA-!'|u+!sA$zg020dS9g!sF$lQ1vQ1x!sA%!'w{$!'},$rQ1y!u?%!sO+!s9$!sO$dei3j2U!w|%ji3k2_HpB013ki3l2U!#UV$lf1f0O2n20110!s#$12!s/&pB012xi3m2U!#V8$m!sR=i3n1a!t7$ni3o2H!yk%oi3p2H!y}%pi3q1!xV%qo").
Qed.
  (* [comment removed for export] *)
  Lemma u_e_pd : uE E0 e_pd = usp - usp mod 4096.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&3sp%1p%2p%3p%4p%5p%6p'2p'3g0000g001dS10g002@S11g002^S12Q!s%|g003CS13Q!s%Lg003hS14O1O1S15O1!s${S16p,3uspO2g004MQ!v6$6AS17!s>%Q11!uJ73Q!tk'8O1S19!sx/:!sr$6^S1;!sd'!sR&<!s6$!u`/!sB,=O1S1>!s2%?O1S1@O2S1AO2g01UTg00B[S1Bg00C5S1Cg00LdS1D!ts:!sz&EO1S1FO1S1GO1S1HO2S1Ig00;>S1JO3g01WHg008oS1KQ1BQ!s~$CSS1Lg00EGS1Mg00G7S1Ng00HgS1OO1!uS$JWS1P!v?@!s%2G!t_%Q!wB1R!s/'SO1S1TO2S1UO3S1VQ!t^'Q1LQ1MQ!tO$K4O1O2Q1PQ!un0RO1S1WO2S1XQ1HO2O3!sd8MDO1O2p,4argc!sJ:O6!sJ&env!sJ;Ph!sJ%2L0!sH:RX!sH%1W!sG:TG!u?&g00A7S1Yg00AaS1ZQ1QO1S1[p,4brk0O2Q1W!uG%!si3V8!t2&GO3O2!s$,S1\O2!tC$VQ1\!s^/g022_O2g024OS1]!v_'XO2S1^O3S1_f0!s\%g01Zj!tA41\^S1`!wH5!w|$a!tw$S1b!yk$BfS1cg00[[S1dQ1[O1S1eg01^NS1fg01_6S1gg01SdS1h!ti$1_bS1ig01aPS1jg01b<S1kQ1TO1S1lQ1NQ!z9$3S1mO2S1nQ!s^$Q1iQ1jQ1kQ1WO1S1o!sO$`!sO%pO2S1qO3Q1e!uB'YQ1[f!vt$^O3i201bpB0120Q1cQ!to$e[S1rQ1[!s|$!t0%lO2S1s!s4'!tV&2S1tO4S1u!t'2Q1fQ1gf0Q1qO3!t6&!t1/Q!t+3oO2S1v!t+-!w#$S1wO4S1x!t+8Q1uf0!t+8g00^KS1y!sQ$!w]$z!sh:!tT&f0Q1tO4Q1x!t|:!sq%!xH${!sqAQ1z!sr$S1|!t,0wO4!t&7CQ1DQ17!sq'|O2S1}!s4'!sy+{!sf$S1~O2S2!w~$;Q!#6B%QO1S21O2S22O2!sv$BQ1Cf0!xI&11z!t<$1S23!t?+g01G?S24!t6'zO2S25!s4'tO2S26O2Q22O2S27!s{+!ty%f0Q!tQ$!t>%!uD'1!uD,!s~,{O2S28!s4'wO2S29!s~+:!s~2Q27f!s~>T!sU3!t8$f0Q!ty+Q2:!se=W!se8Q1T!sf-!sx+!ts'!su=U!su;!u9-!s8%W!suGb!tl<1UO2S2;!vR&<!s|+!t6+!s{=7Q!sV-Q1bO2S2=!so&>O2S2?Q!y&+2;!tP-!xQ$>!sz72=!sM/Q2;!#3K'!sM%g00dIS2@!sF&!#>y&p,5CHEAD!#8Z%2S2AO2!sm%p,4STR0Q2AO3S2BeS2CQ2BQ!si$g00Z;S2Dg00dcp,4rseqp,2spp,3top!#:`$v!#:C$pp,6execfnO6S2EO1S2F!t2,1WQ2FO3S2GeS2HQ2G!t/%Q!t&$ee!sp;3S2IO1S2J!t|-LSTRQ2JO3S2KeS2LQ2K!ss/fm!tw+!sz/O3S2MO1S2N!sq,!v2%Q2NO3S2OeS2PQ2O!sr/h1S2Qg00hT!ss22S2Rg00iTS2SQ2Sg00Y\S2TO1O1S2!yG$VO1S2W!uw-GQ2WO3S2XeS2YQ2X!t6/Z[S2ZQ1dQ1ZQ1F!sl%[g00j3S2\g00[;S2]Q2[O1S2^Q2SQ2TO1!ta&g00jOS2_!sE&`O4O2S2aO1S2b!tM,2L1Q2bO3S2ceS2dQ2c!tN+Q2ZQ2[Q2\Q2^Q2!u`'Q!sp'eO1S2f!sp/0Q2fO3S2geS2hQ2g!sp1^!vB-iO1S2j!x&-envcQ2jO3S2keS2lQ2k!sd5argvO2S2mO1S2n!sd-argcQ2!y+$oeS2pQ2o!sd&1YQ1[!zS%O2S2q!s[-utopQ2qO3S2reS2sQ2r!s[12s!sZ$t!sZ,3uspQ2tO3S2ueS2vQ2u!{v+joS2w!yx&!#?h$!v5&RZQ!s?/3S2xeS2yQ2xg00o2Q2X!xy-1D!ug$RO1S2zQ1<O2S2{O3S2|g00mL!tl$!~E&O1Q1Cf0i221x!~B$2!s>-!tb%oY!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%@!tP&O2Q2W!t#$!sz&2{O1g0107g00n1S2}!tR'!wa%D!sR/!s]/}!x-+f0O1O2!s>'VQ2{g010\!sI$!s%$!sw,Q!sz&2D!#;R$1BQ2RQ2z!sr'zO2Q2UQ1<!wp'<O2OBO<O<f7O4S2~Q2|g011eS30Q!{R$31Q10Q1JQ2bO2S32g012JS33p,3apcO!sD&g012m!s9'O2S34Q30Q2EO1S35!sg'FO2S36!s?$eO1S37!s?'fO2S38!s?$mO1S39!s?'nO2S3:!s?$IO1S3;!s?'JO2S3<!s?$iO1S3=!s?'jO2S3>!s?$MO1S3?!s?'NO2S3@!s?$RO1S3A!s?'zO2S3Bg0153S3C!#Fp-3D!sJ%!#PK&S3E!s[&!sE%F!s4'aO2S3GpB1000!s+%S3Hg01EmS3I!sx0JQ3EQ!s_,UO2!s\1Kg013KS3LQ1<Q1@O2S3Mg00B?S3N!sX$<O2S3O!sf'@O2Q!s?&A!sq3P!sK'!sY$Qg0143S3Rg014OS3S!t/%f1O3pB0000i242Ha!y{$4S3TQ3QQ3R!si'!t'/!sF$UQ!vI,WO2Q!v8,WO2S3V!s4'XO2S3W!tg/!s_-HO2S3X!sb-HO2!s1'IO2S3Y!uH1ZQ3CQ!~4$f6O3S3[Q3Q!x4'{O2S3\!sP']Q3IQ!#Kw&3^Q3GQ!tb,b!vH3_g01F^S3`!wq0ag00][S3b!~a%Q1TQ1JO3S3!{[$!#4~,17Q2;!xs$O3!sy'dg01G\S3e!sy0f!ws'!s4$gQ1K!th$N!ty$TO2!tg'S3hg01HCS3i!sf0j!sR$!tV$2!sc$!s4%a!vU&a!s?$!sk,kg01HjS3l!sk0mQ3c!uI'U!uI$!sV'ng01IPS3o!sV0p!sV-a!{q&!sY+q!#D^&aQ1CQ3`f0!w:&rQ!vW,W!vW&sO1S3t!#6P&!vV$!#CF$Pf1!#Rc$2Q1D!s2+!t4,uQ3e!s=&S3v!vc'!s4$wQ1K!xG'Df!#SR$S3x!{~%3x!sq&!so'yQ3i!sK+z!so$!tk$2S3{!vo'WQ1Df3!sJ&|!vy%3|!vy2}Q3l!sK+~Q3s!ub'Pf4!{x%!vw-40Q3o!s>&S41!sT-Df5!s<$f5!sS,2Q1P!s=&S43!sM&6!s6&4!w,%!}10t!zL4!vt&!sL-S45O2!}E$!t7'Q!zZ,!sl$!vg$3W!uy$X!vU0Q!zD,!sP$!vH/X!z9&X!v>0Q!z1,!sX$!uf'45!v5-Q!y~,!sK01X!y{1!s\$C!t1$CQ3`Q!#=m&46!yy-<!yy%47!}R'!sM$!v%%<Q1P!s\,8O2Q2{!yt-49Q3e!sF,:Q3O!uW$\Q3NQ2{!#;i$!xg'4;Q3i!sS,<!u~$<!}G0<!t,$Q10!sc$!yL/4=Q3l!sc,>Q47!v7'8!yF0?Q3o!sN,@!sN,2{Q2z!sN,A!s_$!s=$!y,0HO2S4B!v=-H!v=&C!#4i54!sE$P!sb0DO2Q1I!vC/E!yF-!sI$F!}='H!uq&Y!s7$I!#`,$!ui+G!yT-!s^$H!sM$H!vQ0H!t;$!y_$I!vQ2I!yb-!sf$JQ4!#Ne&4D!vT0K!yh-!sQ$L!sQ,1I!#4h14M!se$C!t@$C!s%Dg01J6S4Ng015dS4Og01fES4Pg01KBS4Q!sI%LTS4R!s1%M=S4S!s1&^S4T!#f,$2S4Ug01KkS4VQ1CQ2S!s%CUO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO2S4bO3S4cQ!tl$Q!t?%4\O2S4d!s:1[O2S4e!s:1ZO2S4f!s:'R!s+$S!s+$TQ1R!uA%g!sS'XO2S4hO3!sU:S!sU%i!sU'WO2S4jO3!sO'U!s?&2UO2S4kO3S4lO3!s$,Q4P!tk1_O2S4mQ!w='N<S4n!s1&eS4oQ1C!#5K%p!sX'YO2S4qO3S4r!sq'n!s+$!sS%TO2S4sQ!u:%!w`+T!u-%t!tT%g01JVS4u!sf7!z,$vQ4tO3S4w!sH1!tR'2!t3$xO3S4y!uE0!xX%4aO1S4zO1S4{O2S4|!ui1zO2S4}!w#1!vV'4`O2S4~O3S50!u:$!s$'g01ONS51O!#YC$4NQ4O!vk-!y1+m!t:1^O2S52Q!wK'!sX-!tF+mO3S5!x^2gQ4q!xr3i!t^$S54Q!ve'Q!v`,!vG+!v-+|!t`4!u`2]O2S55O3S56!sH4d!tK,!w@+f!s:3s!ts&!vD-!tf&!vE+2_Q4OO1!s;$2]!s2$g01P:S57Q1CQ!s+-g01PXS58Q1CO1f4!sA26PS59Q1Cf9O2f;Q!sM&O4!s2/S5:O4f2!s`'!sU$6O2S5;!sL/O4f1!t'/!sO&5O2S5<f;!sA6:!tA?=O4f3Q!uD4!sa&8O2S5>!sX1?f7!ss1!s\4;!t?1S5@!u71O4O4g016nS5A!s;$g017LS5Bg0180S5C!s;'8[S5Dg019:S5EQ5Eg019ZS5FQ5BQ!sL&Q5DQ!sB$Q5Fg01Q6S5G!sB::^S5H!sB:;BS5I!wq%;mS5JQ!~$'5Kg01QZS5LQ!s<&JO2S5M!u8$=ZS5NO7O6S5Og01>^S5PQ5EO1Q!t79Q!t2'=7S5!zH$!#yN&2S5RQ5Lg01RAS5!#8{%RdS5T!vu$KQ!sU,!s%%EO1S5UO1S5V!se%WO3!sK&5UO2S5XO3O4Q!tm$8Q!te+!vV8!s=<!u;>Q5Mg01?@S5Y!v7'WO2S5Z!tC&S5[!tD'g01::S5\!t2Z<PS5]!uv'EO2S5^!t2&!scB^Q5YQ!t_+!u~_G!u1VZQ5LQ5M!tL'6S5_Q!y4GQ!xw$Q!xr$Q!xm&Z!xm-2Q!xe%!#s?$5aO3Q5^!xZf!wu+Q!wpYQ!wk,2Q!tl'b!x|+c!sfBb!wsl!w,K!|_/FO1S5d!u&%e!wE=2!}c+fO3S5gQ5b!w@f!ytW!}$%TO2S5h!z#4i!z#\h!u`'4O2S5jO3S5kQ5e!#3Q~!yS,R!~5+!t1B!srFh!z7+l!v'J!s^%e!s^+mO8!udF!yxF>O2!w-$f!uUh!zG+=O1S5nO2S5o!t,$j!u0+p!t0aX!yf0!sra!ze%6O2S5q!xR:!sf@!zZ%kQ5gO3Q5Lg024l!zy'!#5K-!s$7g01?g!t',FO2S5rg01@If0f2Q2@g00_aS5sg01A;S5!#nY%!s6%[f0f2O2Q5tO3dg01BG!u@$Jf1O3O4S5ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#l5$9i2:4__x!#m\$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!#mf$Ai2B!s5$!t\%!#Rr$!s%@4Cg01SGS5v!#S8%5w!#`H%3!#V5'f;O2S5xf5!#\E-!#_x+f5O2Q3N!#]c%!#[c+sQ!s{,y!s{&5!#]O'f<O2S5zf6!s{:!sE${Q3Nf<!s~1!sr+<!sr,6O2f=!so/c!tJ-|!sV&8!sV'T!#HJ$}!sY0!tD%8O2!#k~'f?O2S5~!sF%!sL'!sp$=f8O3S60Q6!s8+Q1JO3!s^$6f<!#u+&!t?,;O2S61Q5zO2Q1]f=f>!tI,!s+b128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0f2f@fFfMQ29Q26f1f?!#Y;$fGfNf7fDfEfKfLfSf[frftfxfzOFi2C7__arith!{l$Ci2D2r3!s2$Di2E2q!s2%Ei2F3H26!s3$Fi2G3H25!s3$Gi2H3H24!s3$Hi2I3H2!sZ%Ii2J3H22!s3$Ji2K2r!s2%Ki2L2q!s2%Li2M3H21!s3$Mi2N3H20!s3$Ni2O3H19!s3$Oi2P3H18!s3$Pi2Q3H17!s3$Qi2R2r!sf%Ri2S2q!s2%Si2T3H1!u$%Ti2U3H1!u$%Ui2V3H1!u$%Vi2W3H1!u$%Wi2X3H1!th%Xi2Y2r!tZ%Yi2Z2q!s2%Zi2[3H1!t4%[i2\3H1!s@%\i2]2H!u#%]i2^2H!t~%^i2_2H!t}%_i2`1r!s1$`i2a1q!s1$ai2b2H!tz%bi2c2H!ty%ci2d2H!tx%di2e2H!tw%ei2f2H!tv%fi2g7__sat!tU&gi2h!s7&!ts%hi2i!s7&!sY%ii2j!s7&!sv%ji2k!s7&!t;%ki2l!s7&!tX%li2m!s7&!tu%mi2n!s7&!uP%ni2o5cstr!s5%oi2p!s5$!sU%pi2q!s5$!su%qi2r!s5$!t=%ri2s!s5$!t]%si2t!s5$!t}%ti2u!s5$!uE%ui2v!s5$!ue%vi2w4cst!vs%wi2x6heq_G!sD%xi2y!s6$RZ!s6$yi2z7heq_us!#8U$zi2{8!s7$to!s8%{i2|!s8$argc!s8$|i2}!s8$env!s8%}i2~!s}$L!t5%~i30!s6%!tr$30i315!tU$!s5$1i329heq_CHEAD!s9$2i33!sz$LSTR!s8$3i34!sZ$W!s5$4i35!sG$STR!t3$35Q2>g01h_S62Q2=Q22Q!$3j%!$2g$!$1x$!$12$!$0$$!$-^$!$,r$!$,:$!$+Z$!$+'$!$'V$yQ2xQ2~Q2|Q31Q32Q!#~k,34Q35Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3HQ3JQ3KQ3MQ3PQ3TQ3UQ3XQ!#xZ-5O3S63Q3]Q3^Q3_Q!#|'$21O2S64Q!#{s'21!#{s'22O2S65!#6--S66!#{9%!#{a$21!#{a+!#{[%67!#{[/!sk%8!#6m,4S69Q3`!#yo&!#qP'!s7$7Q2=Q1D!#z4'6:!#qB/!s[,!#u$,6:!u%%6:!#qG2!sU,!#qD,!sU$10!sU$!#qD0!sU,!#pt'b!#qA0!sH56:Q1a!#;L+b!s:'CQ3aQ3dQ3fQ3hQ3jQ3kQ3mQ3nQ3pQ!#x_146Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q!#n{14BQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ!#kqI!#cd1!#b|+!#id'!#iE'q!#c?3jO3Q!#hC-!sn$t!#c2?b!s}4!#bh&52!#bT+r!#bI1Q!#ed:!t~+55!u/-!#eY'!#hE1vQ4x!t3,~!sa'6!uj4!#dL'fO3S6;!s='j!#ef'!te0!#d&6!#`{0!#cr%8!#au6;f8!#a\,5!s2-2!#cRC4O2S6<!s~3>!sx08!sl08!#cH;7O2S6=!sa;f3!#bv0Q!#bo%!#R<RO!#VrO8O2S6>!#T'3KQ!#Zl$!sK%5O2S6?!#LR,S6@!#T'zY!#S7,6A!#[Oo!#YK$6B!t,+C!sfA6B!t]0!uo%D!uo[!#XXI!wS6hQ5XO3Q6B!#_A~!#_A'm!vsBe!#^\~!#^\66B!#^D6jO3S6E!#[W~!#[W-6>!#W&J!#[&+6CO8O8S6F!sZD!#Xt`6?!#Xt/S6G!#Xw`q!ug0S6H!};f6E!v^+!uA@EQ5Yg01EJS6!#ZT-<O2S6JQ1[O3S6K!z9-!s$3Q5rQ5upB21!#Nt%!#Hc$!#W>$!#W6$!#W-$:!#Wz$!#Wr$!#Wj$!#Wb$!#WZ$Q!#=d:!#Vl'2!#Vl+8O2f3!#Al-g!#Ul+7!#Vi$7!$;N/Q!#U9'4Q17Q5}f8!#VS9!#BG$f:!#VP9:!#VP+5O2f;!#Uu36O2S6LQ3FQ5{!#E,-!sf'f6!$ew&f9!#Uh-9!$/'$!#E$%!t/$9O2S6M!#D#%M!$Wo%!sz/!s+P!#U[Of0f2fFf?Q29f@f1!#UD'!#UB+UflfrftOA!x]$C!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#Mx$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#Mg$d!s+$e!s+$!#`@$g!s+$!#W=$i!s+$j!s+$k!s+$l!s+$m!s+$ni36!#QA%8pB213!{D%o!s+$!#O:$!#Sm$!#P1$s!s+$!#a+$!{z%v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#NS$!#OV$2!s+$3!s+$4!s+$5O3O6Q2<Q62Q2;!#Nj~!#Njt!#N]$64Q66Q67Q69!#Ni&!#JhK3rQ3uQ3vQ3yQ3zQ3}Q3~Q40Q41Q42Q!$@v$!$@l$!#K:~!#K:+!#I4%!#He'!#Jq&!#H1+kQ4x!#H',!#If3!#Hz'!$68'!#Jg&54!#I-,jO!#K[E!$-Z'!#J3,m!sC4!$/3,q!t#1!$-z>!#H556<f6!#Gw,6!#HX6!sI4!#J'H!#J~%!sy2;!ss;!s4%9Q1Cf3O2!#IEF!#GxD!#EQ~!#EQ4k!#EFP!#@tE!#KTEFO2S6N!#sJ/!tGD!#@|aS!up'!#?P$:O2S6OO3Q5]Q!#?i$6JQ1ZQ1?O1O3S6P!teK!#Alf5k!#AlG5kQ5YQ!#AN=!#AL^Q!#A:H6!#A:76LQ3Nf6!#A3>!#n,$3O2f7!#@L34O2S6Q!#oF+9!#?W0!sm&7f4!#@S'7!#@S+7f7!x=$Q1A!$HR%6f8!#@e2Tf8O2S6R!#@e%R!#@e\!#@_C!#@S$Q26!#@O/!#@K$nfrfsftO>!w^$!#@M~!#@M~!#@MCp!#@B~!#@BT1DQ2?!$w1$62!s1%!#@J~!#@JZC!#B5$!{'&JQ2;O2Q68!s4'<!{{2!#hf;[Q3]!st$=!st0=!st0>!st2!#AR~!#AR+3`!}2'!$U3+2!$\Z$S6SO1S6T!s<'!}k$9O2S6U!#3E%22Q1PQ6U!$|J&1D!s3,!#i@-!s;&Q65!~b,!$~B':O2S6V!#j[%W!~m&W!~m0Q3iQ!sI&Q3N!tn&2S6X!#i`%2!tI%1!sk&Y!#ik%Y!#ik3!sI&Q6S!#ik&P!tT&<O2S6Z!we&!#i}/!s<'!sZ,!u0'=O2S6[!sD&[!#6@+PQ!s<'!sT/>!%#c'!$\c$4Q1W!#5Z$\!si&!w0'6M!v~1M!v~/M!v~7M!v~<W!v~%]!v9&^!v~&^!v~5!sI%Q!vs2!sj%;O2S6_!sj&`!v}&`!v}5_!v}55z!vs7!s<'!vs3W!vs%a!sD&a!vs0a!vs3W!vs0!#I]up-0p-0Q!#<w4!s%2!$Rf2}!#HA,xO!#ku0!$TY7{O1O1S6bO2!sD'!#Ie'|O3S6!$S_'}Q50!#ki2!tL3|Q4}!$Sk/xQ4e!s70}Q4b!sH3d!#mk5!$W2$!%BHF!s%~!s%:SO1!s$~!s$'2S6dQ4k!$UK16d!#Mo/!$\c1SQ6bO1O!#rR+!x,/!s/&!s8'!#tC+f!$VA>!#NIP!$SU06=!$Tg/!#MB0!$V#'!s\$:!#N?6!#NE/;Q5@!$T_-?!$VT1;!sV23Q5=!#pd~!#pd'!#eb%!#pY1!vy$!$L_%n!x?%O3Q6N!#i1~!#i1%!#J6,S6e!#KZff!#KZHf!#KZ3!uY[!$JrU6K!$Jg26f!x/I!$M=29O2S6gO3S6h!xH36KQ!$WP$f!x6e!waij!waIj!wak!vsRhQ5oO3S6i!vh7!w5%2Q!$[J$O3Q5j!$U`~!$U`Na!tU&g01>:S6j!sX7f=O6!#ub~!#ub%5b!vZ,6hQ5a!z9f!#|SC!uh:>O6!t{E!#|-1!v=[i!#6}T6i!$Wyhc!s_D!yYF!$b%'6k!xWJ!#v5$g!u5+!#z|~6?!tm+l!t4D!$W'Po!u7e!tbQcO!$X:b!#b_%!$V4h!zI%?Q!#b2'P!s}hq!w}0!}wC!woG!#75$jQ5fO3S6m!#9@G6m!#bWAO!#bek!#}3-!s+$@!s+$A!s+$Bi374__p1pB0137i384__p2!s4$8!#MTJ!$U^05xf4!#R=,!#R2,f3!#}&$3!#Qs06S!$T0+6n!#SJ&\!#SJ'f<O2!sy66QQ3Nf4!sr2!sf+!#X2+f=O2!$W7;=O2S6ofA!#~`4=!uC$z!$T,-!#er$fDQ3Nf>!#eq9;Q17Q6[f?!s]-5~!%>k'f@O2S6p!s?%!sE'{Q3FQ!s;26o!#f<+C!#f<7?!#f0-?!#f03@!#f0-17f?!tI%q!#V@%q!vW0!s+z!$VoapB1137!s+$8f!#iQ&T!y[%MQ1WO2f2f@fGfMfTfNfU!#gF'?fF!$$q,RfSfYfZf[fcfep+01Cp+01Dp+01EO!#gM$Ci392!$P8$39i3:2q!s2%:i3;3H!#d<%;i3<3H!#dO%<i3=3H29!s3$=i3>3H2!$#A$>i3?3H27!s3$?!t,$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$!#i2~!#i2~!#i2Ci3@!$&_%!vQ%@i3A!s7%!$Z'$3!$,W$!$&p~!$&pK9f0O6Q26f2O6Q28g01C_S6rQ1W!$'$~!$'$~!$'$,!#W+%!#W$+!#U@$!#U5+!#FI9k!#;SAZ!#:p1!#:R:Q1KQ3V!$QW%!#42$f!$X0$!#qt$!#o|~!#o||!y@$5Q6rQ1T!y;~!y;~!y;g5l!y;Bh!y;O!%D?$T!y;~!y;~!y;<0g01iBS6s!%tX%2O6Q1}Q6s!%uc%!s6$!%v&-|Q1~O3O2g01k9!s5&!sK$vg01m0S6tQ1!#;T$O6Q1sQ!s6&T!s6%qg01njS6u!s;$jQ!%{5,4O6Q1nQ!sA,!%{y+!sA$!%|S%cl!tU$mQ1p!tU%20d!sX$!s;'!sS$_ei3B2U!#8'$Bi3C2_HpB013Ci3D2U!#E7$Df1f0O2n20110!s#$12!s/&i3E1a!sc$Ei3F2H!vd%Fi3G2H!vv%Gi3H1H!s1$Ho").
Qed.

  Lemma edenot_e_sp0 : edenot E0 e_sp0 = sp.
  Proof. apply bv_eq. exact u_e_sp0. Qed.

  (* [comment removed for export] *)
  Lemma argH0_high2 : forall E M a, SINV0 E M -> argH0 E a = true -> uE E e_sp0 <= bv_unsigned a.
  Proof.
    intros E M a [HE _] H.
    assert (U : uE E e_sp0 = uE E0 e_sp0).
    { unfold e_sp0, uE. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit. cbn [edenot].
      rewrite !HE by (unfold NX0, V_S1, V_S2, V_SP; lia). reflexivity. }
    rewrite U, u_e_sp0. unfold argH0 in H. pose proof (valid_argv_len argv Hva).
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H _]; apply Z.leb_le in H;
      unfold usp, argc, envc, STR0, CHEAD, W in H |- *; lia.
  Qed.

  Lemma u_sp8 : uE E0 (eadd (escale 4096 (EVar V_S1)) (eadd (escale 2 (EVar V_S2)) (escale 512 (EVar V_SP)))) = usp / 8.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+<]p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001dS10g002@S11g002^S12Q!s%|g003CS13Q!s%Lg003hS14O1O1S15O1!s${S16p,3uspO2g004MQ!v6$6AS17!s>%Q11!uJ73Q!tk'8O1S19!s2%:!s{';!su$6^S1<!sg'!sU&=!s6$!uc/!sB,>O1S1?O1S1@O1S1AO1S1BO2S1CO2g01UTg00B[S1Dg00C5S1Eg00LdS1F!ty:!s}&GO1S1HO1S1IO1S1JO2S1Kg00;>S1LO3g01WHg008oS1MQ1DQ!s~$CSS1Ng00EGS1Og00G7S1Pg00HgS1QO1!uV$JWS1R!vE@!s%2I!t_%S!s,%TO1S1U!vQ'V!s/'WO1S1XO2S1YO3S1ZQ!td'Q1NQ1OQ!tU$K4S1[O1O2Q1RQ!uw0VO1S1\O2S1]Q!ub%^O3S1_!sm8MDO1O2p,4argcO3!sJ8O6!sJ&env!sJ;Ph!sJ%2L0!sH:RX!sH%1W!sG:TG!uE&g00A7S1`g00AaS1aQ1SO1S1bp,4brk0O2Q1\O2O3!si5V8!t2&GO3O2!s$'S1cO2S1dO2!tF$ZQ1d!sa/g025OS1eg027?S1fQ1\Q1PQ!xS%Q1eQ1fQ1=!s9$!w7&f!w-$UO1S1g!tG$1\^S1!ux$!s$%Q!y+0!z8$iO2S1jO3S1kf0!tS'MQ1_Q1cQ!s:%_Q1cg01Zj!uO2Q!t%%!xW1!y6$l!v$$S1m!{'$BfS1ng00[[S1oQ1bO1S1pg01^NS1qg01_6S1rg01SdS1s!uo$1_bS1tg01aPS1ug01b<S1vQ1\O1S1w!u|+3S1xO2S1yQ!s^'clS1zQ1rQ1tQ1uQ1vQ1=O1S1{!vE+3S1|!sD-gO1S1}!uC+3S1~O3S20O2S21O3Q1p!uk'`Q1bf!xS$jO3i201bpB0120Q1n!sL$q!tE$s!v9$|O2S22!s4'~O2S23O3S24!sv2!s\'yf0O3!t%&!s|/g01e[S25!sQ$u!sv'wO2S26!s4'!y$'S27O4S28!t18f0Q24!t18Q!t+3{O2S29!t+-!ys$S2:O4S2;!u7928!t5,3O3!t7I}O2S2<!t7-!yd$S2=O4S2>!t7AQ2;!vQ$!vS90^KS2?!s\$\O2S2@!ss:!t_&f0Q27O4!t$+Q2>!u:<!s|%=O2S2A!s|AQ2@!s}$S2B!t>6:O4!t5EgO2S2C!t5:!s|3Q2A!s}$S2D!t80=O4!t59EQ1FQ17!s|&2BO2S2!t22!sp,Q2C!sq$S2FO3S2GO2S2HO2Q1<Q!#<$%SO1S2IO2S2JO2!t+$DQ1Ef0!|>&11z!tJ$1S2K!tM7DO2S2L!s4'FO2S2MO2Q2JO2S2N!sv+!s[&2E!}A$!t9%!uM'1!s~+g01G?S2O!su'@O2S2P!s4'7O2S2Q!t'+R!t'2f0Q2N!t'>Q!s~,AO2S2S!s4':O2S2T!s~+U!u'4R!t/,!uR'!t6ICO2S2V!s4'!z<$W!t6+X!t6;Q2U!vD+!t6=\!se3!tH$f0Q!vA+!st+Q2X!suD=!su8Q1\!sv,S2Y!t93!vT'!t0Gg!uf4!su0Q1=!sv,S2Z!t3,W!t%1!t0=Y!u:;!z3-!tH%!t+&Q1g!t,,S2[!t0D^!vD<1YO2S2\!sp&]!uP2!tO,!t3Fm!vG4!su3Q1^O2S2^!t<&_!uD+!yN3!t3=!s|-!sf-Q1mO2S2`!t#&aO2S2b!s3&cO2S2dQ!~e+2!z@/!|'$c!t872b!sM/Q2\!#<{'!sM1^!sM2!sz&a!#A6$!sU+g00dIS2e!sN&!#Jt&p,5CHEAD!#D@%2S2fO2!su%p,4STR0Q2fO3S2geS2hQ2gQ!si$g00Z;S2ig00dcp,4rseqp,2spp,3top!#FF$v!#F%$pp,6execfnO6S2jO1S2k!t2,1WQ2kO3S2leS2mQ2l!t/%Q!t&$ee!sp;3S2nO1S2o!t|-LSTRQ2oO3S2peS2qQ2p!ss/fm!tw+!sz/O3S2rO1S2s!sq,!v2%Q2sO3S2teS2uQ2t!sr/h1S2vg00hT!ss22S2wg00iTS2xQ2xg00Y\S2yO1O1S2zO2S2{O1S2|!uw-GQ2|O3S2}eS2~Q2}!t6/Z[S30Q1oQ1aQ1H!sl$31g00j3S32g00[;S33Q3!s>$4Q2xQ2yO1!ta&g00jOS35!sE&6O4O2S37O1S38!tM,2L1Q38O3S39eS3:Q39!tN+Q30Q31Q32Q34Q2y!s}&Q!sp';O1S3<!sp/0Q3<O3S3=eS3>Q3=!sp14!vB,3?O1S3@!x&-envcQ3@O3S3AeS3BQ3A!sd5argvO2S3CO1S3D!sd-argcQ3DO3S3EeS3FQ3E!sd&1`Q1b!zS%O2S3G!s[-utopQ3GO3S3HeS3IQ3H!s[12s!sZ$J!sZ,3uspQ3JO3S3KeS3LQ3K!{v+joS3M!yx&!#JE$!v5&RZQ!s?/3S3NeS3OQ3Ng00o2Q2}!xy-1FQ2iQ2wO1S3P!#BW$3QO3S3Rg00mL!tl$!~M&O1Q1Ef0i221x!~B$2!s>-!tb%oY!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%e!tP&O2Q2|!t#$!sz&3QO1g0107g00n1S3S!tR'!wa$2i!sR/!s]/S!x-+f0O1O2!s>&2{Q3Qg010\Q3S!s%&!sw,v!sz&2i!#@d$1BQ2wQ3P!sr&3PO2Q2zQ1!yq'1=O2OBO<O<f7O4S3TQ3Rg011eS3UQ!{R%VQ10Q1LQ38O2S3Wg012JS3Xp,3apcO1!sD%g012m!s9'O2S3YQ3UQ2jO1S3Z!sg&2kO2S3[Q3UQ!{b%\!t$'<O2S3]!s?$!zY$^!s?'DO2S3_!sq$nO1S3`!sq'oO2S3a!sX$!{q$b!sX'@O2S3c!sX$rO1S3d!sX'sO2S3e!s?$!y3$f!sX'PO2S3gg0153S3h!#QM-3i!sJ%!#\F&S3j!s[&!sE%k!s4'lO2S3lpB1000!s+%S3mg01EmS3n!sx0oQ3jQ!s_,YO2!s\1pQ!sW,iO2Q!t@,iO2!s1'j!s\1g013KS3qQ1=Q1BO2S3rg00B?S3s!sU$!{j$t!sc'BO2Q!s?&C!tL3u!sK'!sY$vg0143S3wg014OS3x!t/%f1O3pB0000i242Ha!zV$4S3yQ3vQ3w!si'!t'/!sF$zQ!v|,\O2S3{!uT-!s7$|!s4']O2S3}!tj1~!se-JO2S40!se-!s7$!zI&Q1KO2S4!uQ143Q3hQ!~p$f7O3S44Q3v!xp'QO2S45!sP'6Q3nQ!#W8&47Q3lQ!th,m!vQ248Q!w?%2IO2S49Q!w/+2I!w/+2!tm$:!s_1;!vM&!vu%2I!vu,!vo&4<!vo0!sk%=!vr04>Q3hQ!#Al&4?!sQ'`O2Q4=!s4'a!u&3@!uX$!#_;%4AQ3}Q!v[,^!sT3Bg01F^S4C!{//4Dg00][S4!#Aq'XQ1LO3S4FO1!#8</17Q2O!sE$YO2!|9$O3!t%'Gg01G\S4H!t%0I!z^'!s4$JQ1M!wJ$s!w[$XO2!to'S4Kg01HCS4L!sf0M!sR$!t^$2!sc$!s4%l!|O&l!s?$!sk,Ng01HjS4O!sk0PQ4F!uQ'Y!uQ$!sV'Qg01IPS4R!sV0S!sV-l!#37%!sY+T!#JA&lQ1EQ4C!wC,UQ!v`,J!v`&VO1S4W!s<']!v`'J!wb$Q1F!sd,X!vk/YQ4H!sA,Z!vc'!s4$[Q1M!xO&4X!zV%4X!sB$!u~,\Q4L!sf,]!sf$!ta$2S4^!vf'J!sf%10!sf$!vf0_Q4O!sf,`Q4V!u9'^!v^0aQ4R!sN,b!sN,4XQ1]!sN,c!#Ld%4X!vS%f7!}I&d!vR-\!vR&eO1S4f!#=C%8!vQ'\Q1Rf8!#e<$2Q1F!s2+!t4,gQ4H!s=&S4h!vS'!s4$i!vS,1Ff9!s<&j!v]&j!sq&!so'kQ4L!sK+!zm%\!v\&m!v\'\Q1Ff:!sJ&n!vf&n!vf2oQ4O!sK+pQ4e!ub'Rf;!s<$!vl0qQ4!s>'S4r!sT-Ff<!s<$f<!sS,sQ1R!s=&S4t!sM&=!s6&u!w,%!#9t-!w-,i!w-&v!~<9iQ1j!w$$!sd-S4w!w/,Q!~B,i!#9w+!sL$x!zZ-w!v{&w!sB$!v2'Q!~?,!sc'i!~<0i!s`%10!s`$!vl-Q!~4,!uF$v!uF'j!vc-Q!~%,!sK04w!}~1!s\$E!t1$!}{$!#RW$8O2S4y!#7$%z!vQ,2!~,'{O1S4|!s<'!sZ$9O2S4}!v[&2JQ1RQ4}!#S>&1F!s3'S4~!zi-50Q4H!sA+51Q4:!z_/!t%&:O2S5!#VV%53!vL%53!t&&!sp'4Q4LQ!sL+5Q3s!t}&2S56!vs&2J!s{,;O2S57!sU&8!w0%58!zv159Q4OQ!sL+:Q4{!zw+!sm&<O2S5;!#Uo%!{&,5<Q4RQ!s?&S5=!s`-!tO'=O2S5>!sG&?Q5>!sc,@Q1RQ!sB+A!s]0>!#YX&5B!{C1\O2S5CQ!#38&!{31\!#o\,!sO$DO2Q1]!wQ/E!{6-!sI$FQ!#35$3}!zO$]!~{15G!{%-!sV$HQ!~t0]!#::%]!vr2I!{#-!s^$J!~@,5D!vc0K!{,-!sQ$L!~k-]!#:015M!se$!#9U$!{3$!#MC&5N!~T-=!{%%5O!~T'!sM$7!#[R&R!s\,PO2Q3Q!vA/QQ4H!sF,RQ3tQ1MQ4!z'$3Q!#K?$!u^+SQ4L!sS,T!v5$=!~A0=!t,$Q10!sc$!vC0UQ4O!sc,VQ5O!v@'P!v@0WQ4!u$-X!sN,3QQ3P!sN,Y!s_$!s=$!yK0!y_$ZQ!#=1&!yK1J!yK-!sO$[O2Q1K!v0/\!yK-!sI$]Q!#=/$4!#5&$K!#=#05^!yK-!sV$_Q!#<w-1K!yK&K!v-2`!yK-!s^$a!#<R+5[!v10b!yK-!sQ$c!#=M,K!yK3d!se$E!t@$E!s%Vg01J6S5eg015dS5fg01fES5gg01KBS5h!sI%LTS5i!s1%M=S5j!s1&^S5k!$%?$2S5lg01KkS5mQ1EQ2x!s%jzO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5!sg${O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O2S67O3Q!uy$Q!uL%5}O2S68!s:1|O2S69Q!v>$Q5l!s=&2zO2S6:O3S6;O3O3O3Q5g!s_02yO2S6<!s:'!se161O2S6=!tN,!sE%j!s+$k!$,V+O2!tU'pO2S6>!sW<V!sR/oO2S6?O3Q!ws,y!x3$6@!tz%!t|%6<!u&-!uU2!wg'66O1S6AO1S6BO1S6CO2S6DO3S6E!ud06AO2S6F!s:&67!sw,6>O3S6G!vC2g01N<S6H!s1&eS6IQ1E!{x%6JQ6<O3S6K!vo1xQ6CO1S6LO2S6M!tM10O2S6N!uC368!vO3!uW'5wO2S6OO3S6P!u''H!s+$!tV%XO2S6Q!sS'rO2S6R!vo+5qO2S6S!vj'!vn76FQ!yu%!s7+<!sc'!y-$TO3g01JVS6U!tM7!$2-F!s%~!s%CWO1!s$qS6V!s95!t4/2S6X!y+$!vL7\O2S6YQ6:!sE3J!z<&Z!y_3!{F,LO1S6[O1S6\!tD%]O2S6^!yL96[O2S6_O3S6`!t8'=!yw:~O2S6a!t`6O!y^,uO2S6b!y^/O3!y/$ONS6cO2!s$3Q5eQ5f!yk-7!v,7iO2S6dQ6N!tK,a!|$49O3S6e!tk4?!u#3!{j+nO2S6f!sE,:!sH'd!w^$O3S6g!{x5g01g1g01g]!ti$2!$<c&>O1S6hO1S6iO1S6jg01h>!t6$j!sO$1Q!y$$2Q14!#5<,5O1O2O4!|f0!#46&6O!xS05vO2S6k!un1!so+W!yi%lQ6SO3Q!#4L$S6mO!#7n/!#4-'!#3s'6b!vf4FO3Q!~i,S6n!sf-!y:+D!ti06BO2S6o!sk-RO3S6p!vV&!~p3YQ6@!w=,K!sC1XQ6fO3S6q!t01!{x$r!sQ1dQ6oO!#96:H!v/%sQ!#;[362O2S6t!uo4NO3S6u!s=4TO3S6v!tH1!yZ+tO2S6w!{f,sO2S6xO3!s$5Q!{e,!xZ7!#=:&69Q!w|%!z-&!wD8o!sS,!uO/5{O2S6y!v/:I!v/%zQ!t~$!wc'!wg8!#7Y'T!zp$!wt/<!sP96!z>$!x%$!}%$!uh2!$?#$Q35Q5fO1!sC$33!s2$g01P:S6{!st$!s+3g01PXS6|Q1EO1fA!s;+6PS6}Q1Ef<O2S6~fAQ!sJ&O4O4f4!si'!s^&8!s6'!sY$@O2S70!sY1O4f2!tL1!sa&6!sa0>O2S71!t<2A!s_1!sO$:O2S72!sO/f9!sG0AO2S73!tS3O4f1!u{5!t[+5!si0=O2S74!t[5!t@+3!sk87!sk0?O2S75!uHF;O2S76!t-0!u34g016nS77!s;$g017LS78g0180S79!s;'8[S7:g019:S7;Q7;g019ZS7<Q78Q!sL&Q7:Q!sB$Q7<g01Q6S7=!sB::^S7>!sB:;BS7?!yF%;mS7@Q!#Bl&7Ag01QZS7BQ!s<&LO2S7C!u8$=ZS7DO7O6S7Eg01>^S7FQ7;O1Q!t79Q!t2'=7S7G!st$3Q1GO1S7HO2S7IQ7Bg01RAS7J!sO%RdS7KQ1EQ7AQ!sX&2Q1@!}T$7LO3S7M!s>&6hO2S7NO3O4Q!tc$8Q!t[+!vL8!s=<!u1>Q7Cg01?@S7O!v,'\O2S7P!tC&S7Q!tD'g01::S7R!t2Z<PS7SQ!vC,3Q7HO1S7T!uq%U!t?+V!ssBUQ7OQ!to+O7O8S7W!v9[=!uDVPQ7BQ7C!tO'6S7XQ!y=GQ!x}$Q!xx$Q!xs&P!xs-2Q1?O1S7Y!v0%ZO3Q7UO3S7[!xp~EQ7CQ7Og01EJS7\!s7$!xv%=O2S7]Q1bO3S7^!we+_!tR,!xyXQ!xt0!#T;$7`!t,&!scB`!xi$^!xi-!xf~!xf4^!xf4a!xfJK!vu-gO2S7b!xe-5!uy%cO3S7d!y74^!vK,6i!sP%eO3S7fQ7`!~y~!~y%Q!~t,iO2S7g!wm+!xqj6jO2S7h!ys+i!saBh!t`$g!xo~!xo?g!xo2!~T\g!xC'GO2S7jO3Q7h!x;fQ!}Qp2Q6hO1S7k!z4%l!wk+m!snBl!#7G5n!uJ[!#6YJ!|]'!#9F&o!#6i6!|r$pQ7l!w3-S7q!|K~A!vT+r!wcm2Q!w['s!t,+t!sfBs!t]0!uo%u!uo[E!w[JU!wK4!#A'-!#8J%vO3Q7s!#4z~!#4z2XO2S7w!vY+x!w`go!su+y!sVBo!tX$!tM,z!wS%{!#4x~!#4x2w!#:i3|!#4{[w!xA'4O2S7}O3S7~Q7o!x?fy!s_D!w_F!#FH'80!uYJ!s^%c!u5+O8S81!zS{SQ7I!tp+2!t4C!u:/VO8S83!v|\!t;E!u2G!{,+84!su,yO8S85!thF!#7xE9O2S86!z3$v!t:&!s}g?O2!sz$}!szhN!|]0!sra!#4Q$6O2S87!y50!z|J!#;91}O3S88!s=1]Q!#6s$`O3O3!u1$j!{S-!s$Gg01?g!tT,<O2S89g01@If0f2Q2eg00_aS8:g01A;S8;O2Q1DQ!s6%[f0f2O2Q8;O3dg01B!wY%Lf1O3O4S8<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!$Kr$9i2:4__x!$MA$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!$Aj$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%Fi2G!s5$!ta%Gi2H!s5$!tb%H!vR$!s%R4Vg01SGS8!$CJ%S8>!#}@$f5!$#k'fAO2f6!$65-!$9{+f!xW$?Q3s!$7i%!#~p'8@Q4eQ!s~,A!s~&7!$/8'fBO2S8Bf=!t%/!$3E+f!{X$CQ3sf6!$31/Q4{!s~-D!$#k&>!$4i'fCO2S8Ef7!t#/!$7x+!sE%FQ3sfC!$7y1v!t#+!t|&;!$9C'f:O2fD!u|:DO2S8GQ3sfD!u|2HQ!up+B!up,AO2S8IfE!$'P,8JQ!$AH,fEO2S8KQ3sfE!$'H08LQ!wj+E!wj,<O2fF!tl/JQ1MQ!sh+!$Ex,Q4F!v]-!$~i%fA!$G:'f=!sq2!t_%FO2S8N!$K<'fGO2S8O!sI%!sO0!xD$P!sO,JO2S8Q!t>'R!sR&8FQ3kQ!s>,S!w=0GfAO3S8TQ8T!s8'Q1LO3!sy$6f!$[7'!vp,!wH$U!$2f'!v^%V!u>$2fG!uB'!s+~!s+=128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hf0f2f@fGfMfTf[f?fbfUQ2TQ2Qf1!$0?$fNfFf\fcf7fDfEfKfLfRfSfYfZf`fafgfhfmfpfup+01Op+01Sp+01Wp+01YOUi2I7__arithpB212Ii2J2r6!s2$Ji2K2q!s2%Ki2L3H41!s3$Li2M3H40!s3$Mi2N3H39!s3$Ni2O3H38!s3$Oi2P3H37!s3$Pi2Q2r5!s2$Qi2R2q!s2%Ri2S3H3!t4%Si2T3H3!s@%Ti2U3H34!s3$Ui2V3H33!s3$Vi2W3H32!s3$Wi2X2r!sL%Xi2Y2q!s2%Yi2Z3H3!u$%Zi2[3H3!u$%[i2\3H2!u$%\i2]3H2!u$%]i2^3H2!u$%^i2_2r!t@%_i2`2q!s2%`i2a3H2!u$%ai2b3H2!u$%bi2c3H2!tN%ci2d3H2!sZ%di2e3H2!u$%ei2f2r!s2%fi2g2q!s2%gi2h3H2!u$%hi2i3H2!u$%ii2j3H1!u$%ji2k3H1!u$%ki2l3H1!u$%li2m2r!sf%mi2n2q!s2%ni2o3H1!u$%oi2p3H1!u$%pi2q3H1!u$%qi2r3H1!u$%ri2s3H1!th%si2t2r!tZ%ti2u2q!s2%ui2v3H1!t4%vi2w3H1!s@%wi2x2H!u#%xi2y2H!t~%yi2z2H!t}%zi2{1r!s1${i2|1q!s1$|i2}2H!tz%}i2~2H!ty%~i302H!tx$30i312H!tw$31i322H!tv$32i337__sat!tU%33i34!s7&!ts$34i35!s7&!sY%5i36!s7&!sv%6i37!s7&!t;%7i38!s7&!tX$38i39!s7&!tu$39i3:!s7&!uP$3:i3;!s7&!um$3;i3<!s7&!v2$3<i3=!s7%!xQ%3=i3>!s7&!tx%>i3?!s7&!tx%?i3@5cstr!t2%@i3A!s5$!tR%Ai3B!s5$!tr%Bi3C!s5$!u:%Ci3D!s5$!uZ%Di3E!s5$!t$%Ei3F!s5$!tH%Fi3G!s5$!th%Gi3H4cst!wp$3Hi3I6heq_G!sD%Ii3J!s6$RZ!s6$Ji3K7heq_usp!s7$Ki3L8!s7$to!s8%Li3M!s8$argc!s8$Mi3N!s8$env!s8%Ni3O!s}$L!t5%Oi3P!s6%!tr%Pi3Q5!tU$!s5$Qi3R9heq_CHEAD!s9$Ri3S!sz$LSTR!s8$Si3T!sZ$W!s5$Ti3U!sG$STR!t3%UQ2_g01h_S8WQ2^Q2JQ!$vC%!$u@$!$tQ$!$sc$~Q2}Q!$q7$!$pK$!$ok$!$o3$!$n\$!$n/$3OQ3NQ3TQ3RQ3VQ3WQ!$iD,3YQ3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3bQ3cQ3dQ3eQ3fQ3gQ3iQ3mQ3oQ3pQ3rQ3uQ3yQ3zQ3{Q3~Q40Q!$bU-6O3S8XQ46Q49Q4;Q4<Q4>Q47Q48Q4AQ4BQ4UQ4YQ4ZQ4\Q4]Q4_Q4`Q4aQ4bQ!$X\3!$c$'8Y!$L5'!s:$!$L2'm!$PZ$!sN+Z!#A8-[Q4H!sA,\!#B@-Q8Z!$PE$8Z!#B?1]Q4L!s[,^!$L1/!s[$10!s[$!$Ed-8!$[]$!s['`!$K[,m!$Ea-8!$[]$!sN'b!sN,8ZQ1l!sN,c!%$6%8Z!v#$DQ4GQ4IQ4KQ4MQ4NQ4PQ4QQ4SQ!$_\15CQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ!$L|15NQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ5XQ!$J:15ZQ5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ!$GSL!$6E2!$>A'w!s/'R!s/'S!$,6/6z!$'{%;!$+~,5gQ6@!$,+3JQ6@O3S8d!s='!$1p'T!t33!$0L+k!$,Q+Z!$,0'!$,61!u4=b!u=,!$El'!te,!$B+05xO2S8e!tP4bO3S8f!v-4p!s/'f!$3U,@!tn/!tp+!$-v6!$'n6!$'//!$+_08O2S8gf9!$'//9!$'/55O2S8h!sO/!s[A!t<&4!sk09O2S8i!s_22!t<67O2S8j!t<=!$-P4!uT3!ss-6O2S8k!u1A!sO$3O2S8lO4O4Q!$,D%!#_zR!#i5J!#W>$!wC$m!#i@6hO3!sK'!w?$n!#mm-8o!#aiZ!#q}r7HO1S8pO1O2S8q!#`?'r!snA8q!#q}3!uG[!#qzI!w'6PQ7sO3Q8q!#gte!#q7D!#l$HA!v0f!z@J8q!z57}O3!#j~h!y]E8m!yE+s!t4C!#hj,8rO8O8S8t!thZ!t;F4!}zJ!#v60!{l'u!uM+v!tx%w!txD!#g#E!#gsg8n!#gs/S8x!sua7!x62y!#3df!#gn'}O3S8z!un+!tX@z!$143!s$5Q89Q8<pB21!#SE%!#OZ$!#cz$!#eV$!#eN$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!#ji$!s%:!#_='2!#_=+9O2f3!#a'97O2S8{Q3s!$xS%!#_G'!#a$'4!#]6+:O2f8!so/!#`z,:O2S8|Q3sf:!#`z/!t`,:!t`,5O2f;!so-8CQ3|Q8?!#\c-Q8{Q3k!s;3!sq&f7!%`'&f:!#_;-:!$iN$!#H=$!#_'$!tg$}!#HG%}!#e[/!s+\!#^LU!#]t%Tf?fFQ2T!#]i'U!#]c%YfZfafef~p+01Gp+01IOC!y<$I!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#nI$g!s+$!#^R$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#ns$!#Wn$!#X#$s!s+$!#n|$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#]P$!#]c$!#^6$!#^I$!#^\$!#^o$!#_&$!#_U$!#_h$!#_{$3:!s+$;!s+$!|~$3=!s+$@!s+$A!s+$B!s+$!vz$3!#SF$E!s+$F!s+$!#Sk$H!s+$!w@$3J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#T0%!s+$T!s+$UO3O6Q2cQ8WQ2b!#Sr~!#Srz!#Se$3hQ!%Pp&8~!|s'^!%5%/_!|j1S90!#TC6?Q4@!#TIS8YQ8[Q8\Q8]Q8^Q8_Q8`Q8aQ8bQ!#Qr2!%#%$=f8!%RL&!$~e/=f9O2S91!#pz'Q1RQ91!~y&Q1F!s3,!#5A+H!s;'!$~\2!#3Z%S92!#3j$92!#rG1L!sI'Q!$~A5=f;O2S9!%#-$S94!#UB$94Q!%&K1Q!sI&!$~;3=f<O2S95!sD%!%&Z/Q!s<'!$~52=f=O2S9!#t@$Q96!#p4+RQ!s<'!sT/>O2S97!s>+4zQ50Q51Q54Q55Q59Q5:Q5<Q5=Q5@Q!$~h$!$~V%!#VC~!#VC~!#VC+!s%5!#TG29Q6y!$b//<!$bN$!s7,y!#T<&zO2S98!sS3wO3S99!$^?6!$px7!$be'!sX,!sC,M!$`f25O2S9:!s:14O2S9;Q!$bj;X!$gH5X!$k?-!#X=5!$^9-!yt$<Q6_!$bg2l!$b{5lQ9:O3S9!$k$06sQ6tO3S9>!s=4!$k4,8!t,4y!sC+9!sC48e!uK29<Q6xO3!#X:,SO3S9!#Z//!s$3Q!$kx2!x~4!$bJ&8e!$jQ%!v~39<!$uP$9@!s='!$l#&!$kq+yQ6v!tA2!#YhW!#XR&72f?!#Vv/?!sO2!$`d&71!sO1!$a=;!$_`'~!t$;!s+$8g!sE/!$_Q'75!t53!$`wA!s|'76!t=5!t++?!saA4!sa2!$aD08i!sr3!tm1!#Z6~!#M8+!#Rt$!$^+&1HO2S9A!#RtN!$[;[X!tvP!$YtM!$CJ[|!vXV!$B\'N!#VN2S9B!tW[!$Z|gv!#P^G7v!#P^3S9C!u/[!$Z%J!$YX-fQ7v!#Y}e!vRh}!vRI}!vR6D!vR~!vR$!#V+&86O3S9E!zB4^!#dy%}!vkO!$UhD!$TFD!$Qw~!$Qw;!u|%F!$QjhV!s_D!yRFA!#]N3!s[E86!#35,G!u7E!$Lp~8n!#]t&9H!t4+!$LI]!sl/5O8S9I!w+`9A!#``09J!su`!#``%n!w{4!#3C\J!~z'vO3S9K!#3QG9K!#3Q5L!#`b6O!#`r~@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$FQ!#K}O!#_n'3!#_n+?O2f4!#aP3!#`U'!#aF7!$G:'\f@O2S9M!#`X/!$BQ$!#aI$;O2Q3sf;!$BX0!$BL'!$G''Xf9O2f<!$G$3!#bv&!#SU/!$Fj18E!#bp0!$Ga,8!tM%8!sf:97!$GR+DO2f9!#bn-HQ8JQ!$E<9B!$DI18KQ41Q8G!s5%!s;,3|Q8N!s;0!tf%AO2!$DG+IO2S9!sL18PQ3kQ!s;2!tT%D!#cr-D!#cr-17fCfDO2S9O!#W,%O!un0!s+~!s+7!$Cuy!#ds%NfUf[fbf?!$CU%G!#d|'MfT!$Cc=ifkfq!$Ce$!$C[%R!}Z$!#e8$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!sb%S!s+$T!s+$U!s+$V!s+$W!s+$!#f4~!#f4~!#f4~!#f4L>!s+$?!s+$!#f@~!#f@K]Q8WQ2\!#f@~!#f@~!$;#=!#`7K!$;QMdQ4gQ4hQ4kQ4lQ4oQ4pQ4qQ4rQ4sQ!%i\$!%iR$!#a3~!#a3Y!#Zs$!#ZW+!#\u&6pQ!%F?$Q6c!#[B4!$5i+x!s/'!$7d06l!#_A%!#]G'f!#\I,!$8q1!#_L+!%AW&!%LI-O!sC4S!sC,>!t#1!$8c'!#\1I}Q1Ef4O2!%:x+!#Xp$hf7!#Zj0!#YC,7!#Yr7!s<'8j!sU22!s401!sc@!si&k!tL@!$5SH!$4-\!$ufC8v!#F`Au!$u9/!#M6^!#XgJ!$3A-~Q8u!#NYM!$-dD!$,4a!#J^%!$,4J!$+_a!u{%8m!$m`&;O2S9PO3Q7SQ!%7F%]Q1aQ1AO1O3S9Q!teK!$,Of88!#KbG88!$,AC!#KKdQ1!#J[?!$,,,7!$,,2!$eD$!$h{%!#Ij8!$+{'Xf3O2!$hk/!#G6$4!#GC$8|!#E#-!sB&5O2Q3k!sB4!t#$8f5!$+@'8!#GL+7f8!xZ$Q1C!%kZ%6f9!$+R2\!#x^$R!#G_%R!#G_b!#F{If0f2f?f!$c#/Uf7!$+8&p+01C!$+;'H!$+@$@!x=$!$+@~!$+@~!$+@~!$+@~!$+@z1FQ2d!#|E$8W!s1%!#E-~!#E-`h!$-9$!|U&LQ2b!$+#/c!|?1!#E^;44Q46Q8~Q!$+H=3h!#H3$!t:,\!t:0]!t:2!#FB~!#FBJ!$,J%\f?O2S9S!$&W%!$,M&9M!$,C0M!#3j%Q1F!s3,!$,C/!s;%!$,C3I!s=$S9T!#4[%T!#X+04L!sI'!$,C28B!s`&U!$,9%U!$,93!sI&!$,93\fCO2S9V!wX&!$,90V!sZ3FQ8U!{:&U!$,/-!s<'1!$,/'\fE!&\<'!$^x$!&]u,?!&_F,!&1<%!$1C3!sV/@!sD+~O2S9W!w61W!sg'1F!s3,!w60!s;%!w63!t0/A!t0'53O2S9X!vn&Y!wP&Y!s|&!wP,!sI&!wP3!sz/B!sz+8O2S9Z!sz&[!wj&[!$1}4!sI%!wj0!sw/C!vU-!&1/%O2S9!|\'!x&1\!sr3!tk1D!tk+!{:$]!s3%9]!$2M/!s<&!sd/8!y&&5B!xM1!s|%F!$6R9GO2S9^!w}1!$8{$!w}&!s3'!w}0!s;%!&606=fHO2S9_!vq&`!wm&!&Gy$!wm0!sI%!$6\8IO2S9a!sj&b!w]&b!w]5a!vi3!$6\&!s_$c!wE8c!wE5!sZ%KO2S9!#8g%9d!w50d!w5/!sT%L!w+5g!w+:g!w+%e!w+1e!w+/e!w+7e!w+<g!w+%f!v@&g!w+&g!w+5f!w+<g!w+%h!sj&!&Rn%9i!w+5h!w+9g!w+%j!w+8j!w+9g!w+%k!w+&k!w+0k!w+3g!w+0!#WV~!#WVCp-0!s%+!s;$!s%X!#W_19;!#V8&t!$3Z3y!$45%O!$49/!$4''9!%zy963O2!#W7+!s}+u!t-,6eO!$5o4!thFNQ6aO3S9l!#Y'&!$;C$!s+&l!s2,!tf26^!t^,!%uL'_!sF-x!u]5!%v1'!$:e+!%ve5!uh%2xQ6]O1O2!tG4r!$:S16s!$<X/!s:+o!s:59!$;|+!$:j'!&#4'!vl/!s/&!$kr39!&-\+!$ko+xQ!$:D@O!$:H7!$97O!#Zh/C!#\B%BO2!%sS,72fC!#Zd/C!s]2!$9K,!sO0!$9K4!t<8C!t<$!$9_,!t<:!#\M$g!sE/!$9_+0!tI3!$9_A!s|'76!uSB!sO+5!uS4C!t$A4!t$2!$9~3!u?/!s\+3!u?5O!$:3~!$:33!%WR43Q!'B5$O2O3Q!$:EP!%^9~!u0:!%ml':!t~$!%^-/!t\[!$5<Dtg01>:S9m!sE7fEO6!tM_!$8-V!$4L'!v'%A!v'%s!v'~!v',VQ!u~:F!u~~!u~,!$7L8L!%sY%!uvL!$<~~!$<~$!tp%U!$s-$!x%<3Q!%ul$O3!$=IP!$;b~!$;b-P!$Bd%!u65Z!$;_S!s=:!$yLge!#f=&!z[:G!z[a!%ksJ!%kc-pQ7e!$xl~!$xl'!%sbH!$xl~!$xl17l!u},9F!%rah!#rZC!xg:HO6Q!%hX$!|aD!$Jz[m!s_+!$?W~!$><-!t%;!%dt,mO8!w4\!t8F!${,PN!xn+!wNF!$@cC!$@6a!#t7%nQ!#t+&!#sq4!$>nH!s$/!$>z~!$>z8!s+$G!s+$Hi3V5__x1!t7$3Vi3W!s5$!t@$3Wi3X4__p1!s4$Xi3Y4__p2!s4$Yi3Z4__p3!s4$Zi3[4__p4!s4$[!#RFh!$@D6C!$@D18@!$@+18U!%_6;=O2fG!$?35!$>K,EO2f>!se:>O2fJ!$?255!se,FO2f?!se:9!$?y$9!#YT0!sm+17fAfBO2!ss,GO2f:!ss4!$C#&!sl99S!sf,H!$|W1!$~9-HO2S9nfQ!sh,!vc'DQ17Q9VfI!s`/[Q1MQ9NQ3sfI!$}x9I!wj,D!vG%!se,JQ1MfVQ3sfG!#yR9C!sd'X!wI$HO!#yR2KO2Q41Q9n!s<%!sB&9NQ!%_7+K!$B8+O!#m{18NQ!%_G'8O!'1a'fN!sN2!uA+!#yz+I!#yz3JO!$BZ0I!#]X$o!#^}%o!wa0!s+~!s+[!%_u~!%_u%pB113V!s+$W!s+$X!s+$Y!s+$Z!s+$[f!xI'p!|#%!'ZE$Q3sf!#pM%3sfF!s0$!%`i%NfUf\fbfif?fFfMfpfcfjfq!#|n'Tf[!$D-=nfofufvfwfzp+01Ap+01Ep+01Fp+01gp+01hp+01iO!#|Z$Ii3\2r!#z+$\i3]2q!s2%]i3^3H5!#zo$^i3_3H5!#{&$_i3`3H4!#zY$`i3a3H4!sZ%ai3b3H4!#{#$bi3c2!%WC%ci3d2q!s2%di3e3H4!#{R$ei3f3H4!#{e$fi3g3H4!#{x$gi3h3H4!#|3$hi3i3H4!#|F$!#~+$!$FH~!$FH~!$FH~!$FH~!$FHKi3j!%]>%!sy%ji3k!s7&!t+%!uj$!$Fj~!$FjLWf0O6Q2Tf2O6Q2Qf6O6Q2Vg01C_S9pQ1g!$G%~!$G%~!$G%9!#dK%!#dG+!#_Q$!#_G+!#Pn\b!$8,G7b!$8,1!#DD:!#9p,!#qf%1!#qf&f!%gy$!xy%!$03~!$03~!$03+!z9$SQ9pQ1=!z,~!z,~!z,~!z,<]!z,I]!z,N3v!y}$=!y}~!y}~!y}HP!y}$\!y}~!y}~!y}s80!ySBP!ySO|!yS$\!yS~!yS~!ySHMg01iBS9q!'ut%!s;$LQ9q!'w2%!s6$E!s6$@Q27!s6%Hg01k9S9!'v]$F!s;$!'x#12GO3O2Q9!s3'!s^$<g01m0S9!'{u$g!s;%9Q!s6&!tK&6!s6'\!s6%3g01njS9t!s;$uQ!+$y,4O6Q22Q!sA,!+%Z+4O6Q1y!sA-!+&Q+!s\$1g020dS9u!sF$rQ1|Q1~!s\%!tL%!+&a$xQ2!+$e$!sO,!s9$!sO$kei3l2U!xT%li3m2_HpB013mi3n2U!#Vi$nf1f0O2n201100001012!s/$00!sF$2i3o2U!#WK$o!sR=i3p1a!t7$pi3q2H!#Cl$qi3r2H!#C~$ri3s1!y:%so").
Qed.

  Lemma u_e_envp : uE E0 e_envp = usp + 8 * argc + 16.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. destruct uE0 as (_ & _ & U3 & _).
    pose proof u_e_sp0 as US. unfold e_envp, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite US, U3.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_auxv : uE E0 e_auxv = usp + 8 * argc + 8 * envc + 24.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev. destruct uE0 as (_ & _ & _ & U4 & _).
    pose proof u_e_envp as UE. unfold e_auxv, eadd, escale, uE in *. rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UE, U4.
    rewrite !Z.mod_small by lia. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma u_e_atrandom : uE E0 (e_atrandom RZ) = usp + CHEAD - 16.
  Proof.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof gap_range. pose proof chead_eq. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & _ & _ & U8).
    pose proof u_e_auxv as UA. unfold e_atrandom, eadd, eaddz, escale, uE, AUXSZ in *.
    rewrite !mkAlu_denot, !mkMd_denot, !edenot_lit.
    rewrite !u_add64, !u_mul64, !u64_lit by lia. rewrite UA, U8. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str0 : uE E0 (e_str0 RZ) = STR0.
  Proof.
    pose proof usp_lo. pose proof usp_fit. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof chead_eq. pose proof gap_range. pose proof bsb_ge. pose proof RZ_range.
    destruct uE0 as (_ & _ & _ & _ & _ & U6 & _).
    pose proof u_e_atrandom as UA. unfold e_str0, eadd, eaddz, uE, STR0 in *.
    rewrite !mkAlu_denot, !edenot_lit.
    rewrite !u_add64, !u64_lit by lia. rewrite UA, U6. rewrite !Z.mod_small by lia. lia.
  Qed.

  Lemma u_e_str1 : uE E0 (e_str1 RZ) = STR0 + L0 + 1.
  Proof.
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
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#0Tnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001dS10g002@S11g002^S12Q!s%|g003CS13Q!s%Lg003hS14O1O1S15O1S16O1S17O1S18O1!s>%9O1S1:O1S1;!s9%!s=%<!s3,!s$YS1=p,3uspO2g004MQ!vK$6AS1>!s>%Q11!u_73Q!u$'?O1S1@O1S1AO1S1B!s~'C!sx$6^S1D!sj'!sX&E!s6$!u{/!sB,FO1S1GO1S1HO1S1IO1S1JO2S1K!su$7;g008oS1LQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&MO1S1NO1S1O!s7%P!s,%QO1S1RO1S1SO1S1TO2!tO$9JQ!tJ$g00;>S1Up,4envcO2S1V!tM%env!tM%!sh$W!s^&=S!s^%Q1Up,1G!tz&1G!u:'!sM%1WHQ1Lg00B[S1Xg00C5S1Yg00CSS1Zg00EGS1[g00G7S1\g00HgS1]O1!t1$JWS1^!w{=S!uN%_!wf'`O1S1aO2S1bO3S1c!tn$XQ1YQ1ZQ1[Q!t-$K4S1dO1O2Q1^g00LdS1e!t1-_O1S1fO2S1g!s6$OO1S1hO2S1iO3S1j!sz8MDS1kO1O2!w~'3S1l!sP8O6S1m!sP&!w+$3S1n!sP8Ph!sM%2L0O3S1o!sK8RX!sK%1WO3S1p!sJ8TG!ud,A7S1qg00AaS1rQ1PO1S1sp,4brk0O2S1tQ!ur%uO3S1v!sr5V8S1w!tA&GO3S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2!ta$cQ1~!ss/g029!tb$>!s%'!xT/NO1S20O2S2!{n,!zS+!z%%S22O3S23f0!t''LQ1jQ1}Q!s:%!s1$1LQ1lQ1|!s:&!s1$1LQ1nQ1{!s:&!s1$1LQ1oQ1z!s:&!s1$1LQ1pQ1y!s:&!s1$1LQ1vQ1x!s:&vQ1xg02:c!uP25OS24g027?S25Q1fQ1\Q!{8%Q24Q25Q1E!s9$!zC%25!uj$RO1S26!w'$1\^S27!|N%O2O2Q21O3g01Zj!wV2Q!sL%Q1^Q!{%,aO2S28!x5%29!s_$BfS2:g00[[S2;Q1sO1S2<g01^NS2=g01_6S2>g01SdS2?!u:$1clS2@Q!s<$_bS2Ag01aPS2Bg01b<S2CQ1fO1S2D!uR+3S2EQ!sY$Q2AQ2BQ2CQ1EO1S2F!uc+3S2G!sD,26O1S2H!u>+3S2IO3S2JO3S2KO2S2LQ!t]$!s}&1\Q1kO1!s4-mO1!s-$w!sd%MO3S2NO2S2OO3Q2<!vL'qQ1sf!ye$PQ22O3i201bpB0120Q2:Q2<Q2=!u-$!t;%EO2S2Q!s4'JO2S2RO3S2S!sy2!s\%f0Q2OO3O2!t%$!s|=!zr$T!s4'IO2S2UO3S2V!s|8!s+'Qf0O3S2W!t2H!v?&O2S2X!t7'MO2S2Y!v,4!t42Q2VO3S2Zf0!t4Im!t4%[!s9-!~s$S2\O3S2]!t<:Z!s/'X!t7$!t97g01e[S2^!s\$B!u<'DO2S2_!t<-!|\$S2`O4S2a!uR>f0!uQ&b!tI+Q2]O3S2c!u`:!tH2FO2S2d!tH-!}k$S2eO4S2f!vt@a!tQ,UO3O3S2gQ!tEKHO2S2h!tE,!~G%S2iO4S2j!tEGQ2f!w'%S2k!tE;g00^KS2lQ1s!#36%m!t%@!ts&f0Q2`O4!t6+Q2jO3S2nO3S2o!uY=!t5%!|l$p!t5GQ2m!t6$S2q!tO6eO4!tF$O3S2r!tCB26O2S2s!tC@!t23Q2p!t3$S2t!tF0iO4!tC%u!tC91YQ1eQ1>!t21!t++!ss,Q2s!st$S2vO3S2wO3S2xO2S2y!sa'cO2S2zO2Q1DQ!#E7%PO1S2{O2S2|O2!t:$XQ1Yf0!#5-%11z!tX$1S2}!t[7qO2S2~!s4'wO2S30O2Q2|O2S31!sv+!s[%f0Q!tL$!t9$!u[+1!s~7tO2S32!s4'vO2S33!s~+4!s~2!s+&2~f!tJ,5!t9LXO2S36!s4']O2S37!s`'!t6:Q34!t7+8!tC+!t6B[O2S39!s4'\O2S3:!sl+;!t9338!s/'6!t/+!t6>g01G?S3<!t,'mO2S3=!s4'`O2S3>O2S3?!t>&@!uQ8f0!uP/A!tP+Q3;!s<+B!ud?!tO,pO2S3C!s4'eO2S3DO2S3E!sm&F!vz93@!tX,3!um1S3GQ!tLKsO2S3H!s4'iO2S3IO2S3J!sp&K!tLAQ3F!w;3S3L!tL@f!sx9!td$f0Q3>!sa'!t/'Q3KO2S3M!t+&N!t6+O!t6@E!t6>Q1f!t7$S3P!sr&Q!tU3D!t$'3K!uV3R!tF?26!vP:!t00Q1E!t1$S3S!s{&T!tI,I!t?1!tF+U!tF8g02<VS3VQ2<Q2L!#6g+2PQ21!#5u&f1Q2Sg020dS3WQ1[Q2>Q2EQ2JO4S3XO6!#7C0SO!#Fw$Q!s|&R!#7e3W!sH&!t+&0Q2VQ!t#,GQ2IO4S3Y!t#3Z!t#2Q!t#4b!t#4ag01njS3Z!t+$BQ!#Fw,4S3[!t13!#<x'V!#8p$!t<-T!t<4g!t<4fQ!t7,!#Gd+4S3\!t7<!#<y'U!#B7&!tB-U!tB4k!tB4j!tB-!#Hb+4S3]!tB<n!t74_!t74o!t74mg01m0S3^Q1[!#?\$3_!t19q!t17d!t14r!t14pQ!t+&EO2S3`!t+<!#=%'j!vS6h!t74u!t74s!t7&26O2S3a!t7+2y!sq+!s4%1!#=@,!sh'1S3bf0Q31g01k9S3c!tb$wO2S3d!sp+31!sp/30!sp+Q35!sq-f0Q34Q3c!uD$vO2S3e!si,8!t[0~!si-A!si2@g01iBS3f!#BZ%2S3g!v\,!#6s&!#9k'!ti0!#<m,3G!s~2FQ3f!#B/%2S3h!sy5!#6e+!#9=1!t103!t1-L!t12K!t1$!#95&i!u+6NO2S3j!#4u%k!t#0=!t#-O!t#11fg01C_S3l!s1$0dIS3m!sU$>Q!#b-&p,5CHEAD!#Z#%2S3nO2!sv%p,4STR0Q3nO3S3oeS3pQ3oQ!si$g00Z;S3qg00dcp,4rseqp,2spp,3top!#XI$v!#XG$pp,6execfnO6S3rO1S3s!t2,1WQ3sO3S3teS3uQ3t!t/%Q!t&$ee!sp;3S3vO1S3w!t|-LSTRQ3wO3S3xeS3yQ3x!ss/fm!tw+!sz/O3S3zO1S3{!sq,!v2%Q3{O3S3|eS3}Q3|!sr/h1S3~g00hT!ss22S40g00iTS41Q41g00Y\S42O1O1S43O2S44O1S45!uw-GQ45O3S46eS47Q46!t6/Z[S48Q2;Q1rQ1N!sl%9g00j3S4:g00[;S4;Q49O1S4<Q41Q42!#eW&vg00jOS4=!sE&>O4O2S4?O1S4@!tM,2L1Q4@O3S4AeS4BQ4A!tN+Q48Q49Q4:Q4<Q4!#aV%vQ!sp'CO1S4D!sp/0Q4DO3S4EeS4FQ4E!sp1<!vB-GO1S4H!x&-envcQ4HO3S4IeS4JQ4I!sd5argvO2S4KO1S4L!sd-argcQ4LO3S4MeS4NQ4M!sd&1qQ1s!zS%O2S4O!s[-utopQ4OO3S4PeS4QQ4P!s[12s!sZ$R!sZ,3uspQ4RO3S4SeS4TQ4S!{v+joS4U!yx&!#]q$!v5&RZQ!s?/3S4VeS4WQ4Vg00o2Q46!xy-1e!ug$0O1S4X!#8T$4YO3S4Zg00mL!tl$!~N&O1Q1Yf0i221x!~R$2!s>-!tb%o!#7b&1f0O3O1i231y!sR$!#3+$2p,1G!tF$!u<$!#j%%45!t#$!sz&4YO1g0107g00n1S4[!tR'!wa$3q!sR/!s]/[!x-+f0O1O2!s>'4Q4Yg010\Q4[!s%&!sw,~!sz&3q!#K1$1BQ40Q4X!sr&4XO2Q43Q1!yq'1EO2OBO<O<f7O4S4\Q4Zg011eS4]Q!{R%^!#lU$Q4@O2S4_g012JS4`p,3apcO1!sD%g012m!s9'O2S4aQ4]Q3rO1S4b!sg&3sO2S4cQ4]Q!{b%d!t$'DO2S4e!s?$!zY$f!s?'LO2S4g!sq$vO1S4h!sq'wO2S4i!sX$!{q$j!sX'HO2S4k!sX$zO1S4l!sX'{O2S4m!sX$!y3$n!sX'XO2S4og0153S4pQ!#K@&4q!s`'JO2!s1&!s?%r!s?'KO2pB1000!s+%S4sQ4pQ!#MO&4t!sN'EO2Q!s\,F!s\3uQ4p!#f@-4v!#pg&!#tw$S4w!sb&!sE%x!t\'8O2S4y!ss1zg01EmS4{Q!#l>&4|!sd't!u?+!s?%}!s4'u!ta3~Q4{!ta&20O2S50Q!tS+20!v-,1!s_251!s_,!t{$52Q4wQ!u%+1b!sW33g013KS54Q1EQ1JO2S55g00B?S56!sX$EO2S57!sf'JO2Q!s?&!wD358!sK'!sY$9g0143S5:g014OS5;!t/%f!#=w$000i242Ha!|d$4S5<Q59Q5:!si'!t'/!sF$=!wk-fO2S5>!uO$!va+gO2S5?!t_1@Q4pQ4XQ1Ef9O3S5AQ59!sV&4YO2S5B!sP'CQ!uw%2{O2S5DQ!ug+2{!ug+!yk$5E!t11F!u,&!uU%2{!uU,!uO'G!sH&4r!uG1HQ4{Q!#mC&5IQ4y!uD,29!vz3J!{@$!#Ra%5K!sN&3M!{@0N!s\3L!s\$!#BV$!sK'j!sY0k!sY1!sV$?!sV0?!sV0@!sV3{Q1gQ1hO2S5MQ5?!wU'!s7$N!s4'i!tg3OQ4=g015dS5PO1Q4;Q5PO1g01PXS5QQ1!#7Y$6nS5R!s3'::S5Sg0180S5T!s;'8[S5Ug019:S5VQ5Vg019ZS5Wg01:^S5XQ!sQ&Q5UQ!sG$Q!sB$;BS5!#9X$1;mS5ZQ1YQ1UO2S5[g01<PS5\Q!s<&!wd$]O4g01=ZS5^O7S5_Q!t$9Q!s{$Q5]g01?@S5`g01EJS5a!s<$Z!#8>&S5bQ1sO3S5cO4Q5^O7O7g01?g!sz,WO2S5dg01@If0f2Q3mg00_aS5eg01A;S5f!#=6$!s6%[f0f2O2Q5fO3dg01BG!uG%f1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q1LQ4}!{]$f!#J/%f0i287__arith!sL$8i297__sat11!s7$9S5hi2:!s:&2!s:$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C!s7&!t{%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J5cstr!s5%Ji2K!s5$!sU%Ki2L!s5$!su%Li2M!s5$!t=%Mi2N!s5$!t]%Ni2O!s5$!t}%Oi2P!s5$!uE%Pi2Q!s5$!ue%Qi2R4cstr!s4$Ri2S6heq_G!sD%Si2T!s6$RZ!s6$Ti2U7heq_us!x~%Ui2V8!s7$to!s8%Vi2W!s8$argc!s8$Wi2X!s8$env!s8%Xi2Y!s}$L!t5%Yi2Z!s6%!tr%Zi2[5!tU$!s5$[i2\9heq_CHEAD!s9$\i2]!sz$LSTR!s8$]i2^!sZ$W!s5$^i2_!sG$STR!t3%_O2!#P}2Q!#P}$5i!#6'%j!#P}/CQ!#EU&Q3R!#P}1EQ3l!s+$!#P6$!#O3$!#ND$}Q3|Q!#LL$!#K&$!#J>$!#I^$!#H~$!#HO$!#Gz$4WQ4VQ4\Q4ZQ4^Q4_Q!#C7,4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4qQ!#@e$!uF&!#6Q%5i!#7=-5j!#7m5!#c`%5k!#7b&P!#7p/Q!#7:2lQ4tQ4uQ4vQ4zQ4|Q4~Q50Q51Q52Q53Q55Q58Q5<Q5=Q5>Q!#<L-;O3Q5CQ5DQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5OQ4=Q!#8;-Q!#86%Q!#81%Q5S!#6R8!#6i?[Q5\Q5b!#6F%!sSBbQ5`Q!#6s,Q5dQ5g!y^$!}9%!}N%7Q1LQ59Q56Q1E!#5V'!sA$!#3v$9S5m!s/$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!{Y%E!s+$F!s+$!{~%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!|C%S!s+$T!s+$U!s+$V!s+$!|R%X!s+$Y!s+$!~^%[!s+$\!s+$]!s+$^!s+$!|j8!s/&T!#k[$5n!y{&oO2S5p!s3&q!}$0H!}$-U!}$126Q3l!s+$!}$~!}$Y5kQ5l!{rH4pQ!#l3%!|i'S!|w0T!}R2!|J2:!|J;4pQ!vp&!~D'p!~R0q!s~3!|t%pQ!w[&!sN'n!s\0o!#302!}L}ZQ1Y!#eu$5r!}WIr!}WN!uF%26!#Hn$26!}_2S5s!s/$!#>O$!}_~!}_~!}_i!#sv$26!#s^+S5t!s0+u!#fk/!#v9%b!}i,!#v96!#}^+!se+S5v!#uk8!~c&>!sx,5v!#<e1bf[!u52!#wJ'1bO2S5w!t1&xQ!t}9i!t}95x!su1E!u--t!#ia0S5y!u5@D!u5-y!u52ifX!u52!tG4Q1iO2S5z!t:&{!tN6|!uH-!$JS'!uL15|!s/%f0!$#L+!u%6!si'!$Io$!si9!t0+!sv':!sv1!s}=1G!szH!tN&!#~Z2!s~;Q29!x2B5{!vl&26!s{:S5}!tW=!$EP%5~!sQ%60O2S61!s3&!te7!xg&I!xg-}!#:[19fB!xg;!t|-Q29O2S63!t:&4O2S65!s3&6O2S67!s3&8!{:0>Q68Q62O2S69Q!$2p'67!vE->f0!sH$!vl55w!sM/!sP&!t;$:!sX:65!sX2Q5wf!vC$;!t2;z!sX5!t8&4O!u-$<!s`4!vs%68Q3bf0Q67g01h_S6=Q!u{$!#>D~!#>DT!#>8,4pQ!wl+>!#9o%67!#<E-68!#Gt16?!#>h%4pQ!x]+@!sT'5!sb06!sb3A!#?R&!#H@35AQ5CQ4pQ!#3R&6B!#=o&z!#=}/{!sz3!#?H9!zV+D!t\'3!tj04!sn3E!tL$!#78%6F!t>'w!tL0x!s\3G!#@+$g01F^S6H!#c$-6Ig00][S6J!yc'aQ1UO3S6KO1!s9%!sU'>Q3<!sE$bO2Q28O!yo$!t/%Lg01G\S6M!t%0N!#c2&!s4$OQ1LQ4yQ56Q28!s:$!tu'S6Pg01HCS6Q!sf0R!sf$!t^$2Q1L!s4&28!#B;$28!s?$!sk,Sg01HjS6T!sk0UQ6K!uQ'b!uQ$!sV'Vg01IPS6W!sV0X!sV,28!#hR%!sY+!#=3&28!|X$H!#_d'6ZQ!v`,h!v`&[!v`'!sM$!v]%hQ1iO!$5s$!sa'\!vh/]Q6M!sA,^!v`'!s4$_!#BW+6\!#BW$6\!sB$!u{,`Q6Q!sf,a!sf$h!v`0h!sc%10!sc$!v`0bQ6T!sc,cQ6[!u6'i!vX0dQ6W!sN,e!sN,6\Q1g!sN,f!#>[%6\!vM%f7!#``$6g!vL-f!vL&hO1S6i!s<%f8!vN'fQ1^f!#e}$!vU$!s2+!t4,jQ6M!s=&S6k!vP'!s4$l!vP,1ef9!s<&m!vZ&m!sq&!so'nQ6Q!sK+o!#_g%1UO2S6p!v\'fQ1ef:!sJ&q!vf&q!vf2rQ6T!sK+sQ6h!ub'^f;!s<$!vl0tQ6W!s>&S6u!sT-ef<!s<$f<!sS,vQ1^!s=&S6!#9^$ef=!s6&x!zT&!#DU$?O2S6y!#<I$!w5+2|!w5&zO1S6{!s<&!sW%@O2S6|!w@&2|Q1^Q6|!#=z&1e!s3'S6}!wE,Q6M!s>'Q5E!w5/!s{&AO2S6!#>6%70!w@%70!s|&!sj'QQ!sI&!~|$!tq$2S71!w;&2|!su,BO2S7!#?X%73!wF%73!wF0Q6TQ!sI&Q6z!wA+!sg&CO2S74!sD%!wL,Q6WQ!s<'!sZ,!tC'DO2S7!#9=%76Q75!s]+1^Q!s?&!sW0E!#AK&77!wY&!#G--?O2S78!s\&!#B4&8O2S79!w4'!tW%!we'!sc/@!sD'!s`+9O2S7:!t>&;O2S7<!x207<!s|'1e!s3,!x//!s;&!x/3!tE/A!tE4:O2S7=!tE&>O2S7!$HB%7@!xT&@!t9&!xT,!sI&Q!xI2!t7/!xO$A!t:2!uL$B!t,&!x0$D!s3&E!xq&E!xq5!sI%!xq0!t7/!sm$F!t72<O2S7G!u-&S7H!sE&!y>1H!t#3!u81D!vI4=O2S7I!u$&JO2S7K!u~&K!y`0!s<&!sy5E!sy4!w7$L!sy&M!sE+YQ!#=u'20O2S7N!~Y-0!~Y%7O!#=p720Q21!t1$!sg0P!#6i,7QQ!#=y'!sD%!#=9$!#{\$S7!$o<+Q7P!xs&P!sB$!#5r'7TQ!#=|'!s[%U!xv$0!#:B-20!sf%10Q7P!#6Z07VQ!#=w'!sf%WQ7O!uX'1!#6W-7XQ!#=r'!sQ%Y!sQ,7P!#=r17Z!se$Y!t@$!}i%!$#$%7[Q!#:6&!s:$!#:7'u!wW%!sN+!#=_-7!#=_$!sA'^Q!#:&-7!#=T%7\!#9x07_Q6Q!s[,`Q!#9n-7!#=L%7!#=L17aQ6T!s[,b!#97,u!v,0cQ6W!sN,d!sN,7\Q1t!sN,e!s_$!s=%!#9E'EfT!#4E3!s>%UO2S7f!#3x0!#tf&Q1e!s3,!#3x/!s;%!#9%6EfVO2S7g!{B&h!vI&h!sl&!#3S,!sI%Q!#8v5EfWO2S7!#nB%7j!vX&j!#3'4i!~&3!#8v$EfXO2S7k!|e&!~^1k!sZ3!tC'YO2S7l!td&l!~90l!~9/!sT%Z!}l0!~6&!w+826!w+%m!w+1m!w+/m!w+7m!w+;26!w+%!#gg%7o!w+&o!w+5n!w+;26!w+%!#hF%7!#AD%7q!w+5p!w+826!w+%r!w+8r!w+826!w+%s!td&s!w+0s!w+226!w+2!$-B-7t!~6+!#LQ0f!$vR,!sO$!~G$g!~</v!#5_+!sI%w!~?&5?!}e$g!~72x!#5L+!sV%y!~:01g!vZ%1g!~:2z!#5D+!s^%{!}m-!~=1|!#5D+!sQ%}!~h-g!#5D2~!se$!#K`$!z=$!$>,&80!#Hj,E!#9$$81!#L8'4X!vD'EQ1^!s\,2O2Q4Y!vA-83Q6M!sF,4Q5!#r7$BQ56Q4!$<%%!u^'85Q6Q!sS,6!v5$E!#8a-1E!t,$Q10!sc$!vC/87Q6T!sc,8Q8!t{'8!#H7/89Q6W!sN,:!sN,4YQ4X!sN,;!s_$!s=$!#CC&fa!y_+S8<!#Bx-fbf[O2S8=!}R08=!}R-!s3+!t1,>Q6M!s>'S8?!#BX4fcf\O2S8!#Az$S8A!}W%8A!}W0S8BQ6QQ!sL+C!#B84fdf]O2S8!#Ag%8!#Ag%8!#Ag0S8FQ6TQ!sL+G!#Am1fef^O2S8!#AG3S8IQ6WQ!s?&S8J!#AM1fff_O2S8!#@i%8!#A#'S8L!vG$!s?%S8M!sY,gf`!w2+NQ1Yp-0p-!$Tn$!s%Ng01J6S8OQ5Pg01fES8Pg01KBS8Q!sD%KkS8RQ1YQ41!s%g3O1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO2S8jQ!uG$Q!uB%8gO2S8k!s:1eO2S8l!s4'dO2S8mO3S8nO3O3Q8P!sT042O2S8o!sT'XO2S8pO3S8q!sP$!s+%n!s2%g01JVS8rQ!vr'N<S8s!s1&eS8t!wQ$!%6;C!s%~!s%F`!%4r%8uO1!s$]S8v!sIEw!s3+2S8x!w7'3O2S8yO3S8z!wP's!s+$xQ8oO3S8{!wg1!z=78iO1S8|O1S8}O1S8~!t?$90O1S9!s0$2O2!wl+LTS93!s1%M=S94!s1&^S95!$U=$2S96!t<&90O2S97O3S98!tU&!sb$Q!sH+8~O2S99O3!sE4jO3S9:!s\:fO2S9;!s\+8l!sN14!s+$5!%:m%S9<!s^'cO2S9=O3S9>!{L1bO2S9?!sl1!s\+`O2S9@O3S9A!sH:]O2S9BO3S9C!s~1WO2S9D!wZ'!{9$2!v3$E!sH'UO2S9FO3!s$=g01ONS9GO2!s$,Q8OQ5P!}5-!~$+!}u+m!tX1aO2S9H!y'$!s$%Q!}1'!tl01EO2!yP%9I!uc:|O2!wv3!sB+hO2S9J!w_,k!sN4l!sC,m!s=,9?O3S9K!um/Q!uh%!$$u&!s9$!$D\,:S9L!sc$!s+:!$%D%f@g016PS9MQ1Yf8O2S9NO4f@!sF'O4S9Of@!sa9Q!s\%<O2S9PO4S9Qf4!s_,O4f2!tG?!sd&:O2S9RO4S9S!t6+!sJ3@O2S9TO4S9U!tk$!sv?>O2S9VO4f5!sM'!s=$7O2S9W!uO1XO4S9Y!tx$1!vGE!so&9O2S9ZO4S9[!t~<?O2S9\O4S9]!t~D=O2S9^O4S9_!tl1`!sa4!sg9;O2S9aO4S9b!s:+6O2S9cO4f3!sx/dO4O4Q!$JW+7LS9e!$-47!s=:!$/BC`Q5]!$-b%S9fg01>^S9gQ5V!$0>^g01=7S9hQ1YQ1!%L@$@O1S9i!#4l$j!t?+k!ssA9j!to2lO7O8S9mQ!tq'!v+u!$1h&S9nQ!v#dQ!uz&3Q1A!ur%o!t,+pg01>:S9q!sk7fBO6S9r!ue%s!ueYg01Q6S9t!u2Vcg01QZS9uQ5[!$4p&6S9v!v0,!se>g01RdS9w!sp$r!uy-3Q1?O1S9xO1S9yO2S9zO3S9{Q9ug01RAS9|!xd$!s`%cQ!yW02Q15O1S9}O1S9~O1O2O3S:0Q9oO3!tq'8!y-Z!xYoBO2S:1!xT':2Q!xO:CO6!xL$:3!u'[!wTI!vm'b!to&9}O2S:4O3S:5Q9uQ!w:9!w7$!w2$:6!zw$:7O3S:8Q:1!w5~!w5V!%Vl%2S:9!$=-G:9!$=-1O8S::!wI~!wI$!w&$:1!zk$S:;!w>=2Q9yO1S:<O2S:=O3Q:9O3S:>!w9~!w9T4O2S:?!{H+@!w7B?!w76A!{Z~!{Z-]!u%'@O2S:BO3S:C!{ZCxO1S:D!yi%EO3S:FQ:?O3S:G!wJdf!{]o!tr'H!wO+I!wOBH!#<;/!wO%J!uB[!#9LV]Q!#9G1:K!x=J!~J+H!uk%L!x44]Q9zO3S:MQ:H!#4P,S:N!uXZ!#>jF!$d5$hO2S:O!wM+P!xTm3Q!#Ai%:Q!t,+R!xTBQQ5`Q!t]+!uz%S!xT~!xT3:O!xT4T!xTJj!xD3:OQ!#:H$UQ:Q!xD0V!xD~!xD%aO2S:W!w=+X!xDf:L!su+Y!vcBL!x4$W!x40Z!x4~!x44W!x44[!}bP5O2S:\!x?4WQ!#7,$]Q:L!x?0^!uS[k!s_C!w_G!}t,_!u\I!s^&4!u8-`O8S:a!u=Z:Y!u=D!thP9z!th+O8S:b!|={\Q:\!vZ+c!u:N9kO8S:dO8S:e!vR[c!xig!~A,f!xiPB!w#-!u7|!tb-:Y!x9%g!uk`!#E`%!$xa'CO2S:hO3Q5\Q!$x&%bQ1rQ1IO1O3S:i!u\&!w0a!t:%=O2S:j!yJ0!w8,!#;q\!uH%?!#GP%k!t$'!#55@k!#Ek5lO8S:mO8!s$I!$`^:i2`4__x1pB012`i2a4__x!%6/$ai2b4__x!$PQ$bi2c4__x4!s4$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x9!s4$hi2i5__x1!%'9$ii2j!s5$!t\%ji2k!s5$!t]%ki2l!s5$!t^%li2m!s5$!t_%mi2n!s5$!t`%ni2o!s5$!ta%oi2p4__p!t#%pi2q4__p!s~%q!#tQX!$23-f:O2S:nQ56!$D$%!$%w'!#xj$:nfB!$&2+zg01SGS:o!#vK%:p!#~S&9!#y~'fBO2S:qf;O2S:r!$%^'!#ya,!sA%sfE!t#+!sn+!$,y$9O2S:t!sx,!|J$uf<!$,=,!su/7O2S:vQ56f7!#zE0:w!t$,1>f>f?O2!s|,DO2S:xf8!s|:8O2S:yQ56f!$A&$S:z!t~9ff<O2S:{!t$,EO2S:|f9!$/=-!w9-!sE$}Q56fE!$%j$:~!w%,hQ!v|+;0!t4%fAQ1>Q6|fFO2S;1!sz,!$Mp+!sA%2Q56fF!$Mq/Q6[!sw-3!sw&F!$&+&hfAO2fG!tw/O!s{,DO2S;4Q56fD!$RX/Q6K!s{-5!tt/3<Q1afBO2fE!s{-!su%HO2S;6Q5NQ:}!s?%!si'7Q;2!%47'fGO2S;8!sH1!%6A%!xy$;:!sR,L!tb'!sO';Q;4Q4xQ!sg1Q:}!%:-'fKO2S;<!sE010Q1>fFQ1CO2Q1K!$/=%=fG!$+8$!$%X%>fF!tk%=!$%M$;=!z-0!s+~!s+I12`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$qf0Q56f!%8g%;>!z5%!s3%?fGfNfcfjfpfwf?fFfMf~fqfxp+01@!$2-$fbfifDfKfLfRfSfgfhfnfofufvf|f}p+01Dp+01Ep+01Fp+01Ip+01Np+01Sp+01Vp+02bp+02cO!$oW$8i2r3r1!$q}$ri2s3q!s3&si2t3H6!%/6$ti2u3H6!%/4$ui2v3H6!%,>$vi2w3H6!sZ%wi2x3H5!$rd$xi2y2r!s2%yi2z2q!s2%zi2{3H5!$}s${i2|3H5!%1$$|i2}3H5!#:E$}i2~3H5!#:X$~i303H54pB2130i312r!sf$31i322q!s2%2i333H5!u$$33i343H5!u$$34i353H5!u$$35i363H5!u$$36i373H4!th$37i382!%2\$38i392q!s2%9i3:3H4!t4%:i3;3H4!s@%;i3<3H4!u$$3<i3=3H4!u$$3=i3>3H4!u$%>i3?2!%3N$3?i3@2q!s2%@i3A3H4!u$%Ai3B3H4!u$%Bi3C3H4!u$%Ci3D3H4!u$%Di3E3H3!u$%Ei3F2!%4@$3Fi3G2q!s2%Gi3H3H3!u$%Hi3I3H3!u$%Ii3J3H3!tN%Ji3K3H3!sZ%Ki3L3H3!u$%Li3M2!%52$3Mi3N2q!s2%Ni3O3H3!u$%Oi3P3H3!u$%Pi3Q3H3!u$%Qi3R3H3!u$%Ri3S3H!$xj$3Si3T2!%5|$3Ti3U2q!s2%Ui3V3H!%'y$3Vi3W3H!%7=$3Wi3X3H!#@K$3Xi3Y3H!#@^$3Yi3Z3H!%8?$3Zi3[2!%6n$3[i3\2q!s2%\i3]3H!%8u$3]i3^3H!%9;$3^i3_3H!%9Y$3_i3`3H!%9w$3`i3a3H!%:=$3ai3b2!%7`$3bi3c2q!s2%ci3d3H!%:s$3di3e3H!%;9$3ei3f3H!%;W$3fi3g3H!%;u$3gi3h3H!%<;$3hi3i2!%8R$3ii3j2q!s2%ji3k3H!%<q$3ki3l3H!%=7$3li3m3H!%=X$3mi3n3H!}d%3ni3o2H!u#%oi3p1r!s1$pi3q1q!s1$qi3r2H!t|%ri3s2H!t{%si3t2H!tz%ti3u2H!ty%ui3v2H!tx%vpB!$}s~!$}s~!$}sS3S;@!$so'67!%0'-5xQ1!$q;&6:!$tN05wQ6=!$kq$!$ph~!$ph_!$p2$6@Q!$oZ=!%/P'8O3S;AQ5CQ6BQ!$o776DQ6EQ6FQ!$n/&Q6IQ6LQ6NQ6PQ6RQ6SQ6UQ6VQ6XQ!$jj2ZQ6]Q6^Q6`Q6aQ6bQ6cQ6dQ6eQ!$gm2gQ6jQ6kQ6nQ6oQ6rQ6sQ6tQ6uQ6vQ!$dB$!$d8$7NQ7QQ7RQ7TQ7UQ7VQ7WQ7XQ7YQ!$UD17[Q7]Q7^Q7_Q7`Q7aQ7bQ7cQ7dQ!$Rm17tQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q!$Gz4!#FS$!$O9&S;B!$SB0ffUO2S;C!$Dh/;C!#AA%Q1e!s3,!$Al';DQ6M!s>'S;E!$eK8VO2S;!#?/&G!#BB%G!#IJ0;HQ6QQ!sL+I!$SN6ffWO2S;!%Zr%;!#CU%;K!$Dj0;LQ6TQ!sL+M!$eL5XO2S;N!sG$!$Dk-;OQ6WQ!s?&S;P!$eR5YO2S;Q!s`%;Q!s`,R!vK$!s?%S;S!sZ0!$Hy';TQ!$Sc-!$^f&S;U!$Sf2NO2S;V!wP1V!wP/V!wP4W!wP$!s>%S;X!$Sl8OO2S;Y!sJ&Z!wP&Z!wP2[!wP$!sL'\!$Sr8PO2S;]!sJ&^!wP&^!wP2_!wP$!sL'`!$Sx5QO2S;a!wP5b!wP$!s?%S;c!$S~5RO2S;d!wP&d!s`,e!vK$!s?%S;f!sZ0S!w8+!{z/Ef[!s>+h!$\>2\O2S;i!wP1i!wP/i!wP4j!wP$!$[4%;k!$\D8]O2S;!$Y}$S;!$ra%;m!wP2n!wP$!sL'o!$\J8^O2S;!$XD%;!$XD%;!$rb1;r!wP$!sL's!$\P5_O2S;t!wP5u!wP$!s?%S;v!$\V5`O2S;!$~C$Q;w!s`,x!vK$!$~\%;y!sZ0a!w8+zQ1YQ80Q83Q84Q85Q86Q87Q88Q89Q8:Q!$R^77f!&1O&S;{!$R^/8f?O2S;!$s>0;!$s>-!s3+!tx,}!wx$!$sV%;~!$R^59f@O2S<!$s0$S<1!ww%<1!ww1<2Q6QQ!sL+3!$R^5:fAO2S<!$r;$S<5!wv%<5!wv1<6Q6TQ!sL+7!$R^2;fBO2S<8!wu4<9Q6WQ!s?&S<:!$R^2<fCO2S<;!s_%<;!s_,<Q1^Q!s?&S<=!sY,=!$mY'S<!%<h$!s%-!$Dc+o!$D+9a!$D+%!$C=&D!$Ds0VO2S<?Q8y!$C%0!s~&r!sS1SO2S<@!$D/29FO3S<!$Go&8y!tN&9E!$EL$<B!t%-!$D&-S<C!%F$'!$>l64!$>X%2O2S<D!$A$G!sY'4O2S<EO4!$Cc-S<Ff4!sV5!sl%!s\$3O2S<G!$D?0S<H!sm1O!$?u'!#jKR!#w$f!$'p-1GO1S<IO1O2S<J!#lt&<K!snA<J!#w@4<L!#loZ!#vRP?O2S<M!#vR6?O3S<NQ<J!$6[d!vdF<M!vL+O!#rQNpO!#p:\!t8E!#p:,<KO8S<PO8S<Q!#p=e<MQ!#p2&!#owh!#ol$!ve-R!{Bg!$//&!x|%S!#ooG<S!#oo3O8S<T!#oLBpB012`!s+$!%te$!&\w$!%H3$!#l?'!#f3,!~{$UQ56f3!#f30!#f#'3!#f#+2O2f4!#f#,<UQ4}Q:v!s5%!s;&!s~%4O2S<VQ4x!sE7>f5!#dj36O2S<W!#;g+!#Fc$!s<$X!#;]%X!#;]/!s+D!#cf7S<Yf0fTfw!#b:%x!#az&G!#ak&2[p+02\O!#UI$!#`?$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#[=%!#WL$!#W_$!#Wr$!#VK$!#V]$!#Vo$!#_R%!s+$!#Wc$!t:$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$!{>$3h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$!#[=$!#[N$s!s+$t!s+$u!s+$!#Zq~!#Zq+!#Zk~!#ZkG!%OY+>Q5wQ66O!&@w/6!&N},6;!#Zp065Q6=!%J,$!#Zp~!#Zp~>Q5@Q!#ZcF!#Z]%!#Z3LH!&%C'<Z!%/U+2!%Bf,29!#J+$!sN+[!#J/,<\Q6M!sA,]!%/U/<[!#5<%[!$|D0<^Q6Q!s[,_!$|A/!s[$10!s[$!#I_/`Q6T!s[,a!${k+29!#IN/bQ6W!sN,c!sN,<[Q28!sN,d!%XL%<[Q!#R@-8O2S<e!#I<%f!#MH+!#|},Q1^Q:t!#M?,!s3&S<!%#R-<hQ6M!sA,i!#R<8:O2S<!&H1%<k!vN&k!#MC1lQ6QQ!sL+m!#R<8;O2S<!%+F%<o!vc&o!vc2pQ6TQ!sL+q!#R<5<O2S<!%'`3S<sQ6WQ!s?&S<t!#R<5=O2S<u!sG&vQ<u!sc,wQ1^Q!sB+x!s]0>O2S<!%F,$S<z!wR&!%AH%S<!#Qj,7:!wH0!%A1%O2Q7;!w=/|Q6M!sC'S<}!w=07>!%/V%>!w$2~Q6QQ!%@d&=0!w$07C!vk%7C!vk1=1Q6TQ!%@,&=!%/M0!%?3%!va/=3Q6W!s?'S=4!sV,7JQ7I!sN,5!sg$!%>v%=6!sH$MQ!#dGO!#f?L!#dqv!#WKRZ!#\^'!#WH/[fTO2S=7!xe0=!$-a&Q1e!s3,!#CF'6M!s;'!#WB5\fUO2S=!#UJ%=9!x{%=9!x{0Q6QQ!sI&!#W<5]fVO2S=!yu&=;!y1%=;Q!%5R2!sI&!#W62^fWO2S=<!y43Q6WQ!s<'!#W01_fXO2S=!z[%Q==!sY+1^Q!s<'!sS+`fY!%5O,!s%D!$ty19@!#V?&_O2S=>O3S=?!$u@,o!#VA$=@!s:,=>!sY'^O2S=AO3S=B!%#X&!#W<'!${g'!${Y&9J!s/';!#WL06Q9=!$z149@!s:+=!$y5&!$x>2\O2S=C!#XB2!sC&ZO2S=DO3!#XA,!s?%!yy$EO3S=!$xW/S=G!$uc1O!$xK7!t\+=C!$x-%!ul,!$wl+!$z|'A!s],9C!t/2S=H!$vo6!#YA;!#Xo0;Q9WO4f;!#XN+f;!sO;a!sO1!$vKA;Q9Z!t$:!#Z<3c!s~1!$uUI;Q9N!t04!u>;!sa4R!sI%MQ1Yf5O2S=I!$tJ0!#[P]!$^FD:2!#T-A1!$]a3!#V\C!$SDC!$g+~!$g+${!$bZ5:H!$fc%!#[>K!$dk~!v|%!$m-6:QO3Q:?!#]6N!$wLZ!$aLJ!$a<-:MQ9j!#^{d!$`KD9p!xSBo!$_f3!tZ[!$^uI:1!u}-U!$ufg:2!s_+:`!zPF!$V]Z!$V0O:2!#b]F!$R~,:lO8S=JO!$O%S!#^[:!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$jQ!#>bC!#O9$!$J>&!$LQ/!#_]$!sA+!#_S-!#B\$<VQ56f4!#B?0!$Lc7>O2f5!$Jh95O2S=KQ56f5!sp:!$L[-?O2f6!$JX9?O2S=LQ56f?!u@1!$JI'=Q1>Q:{f@!sh/!$JF,@O2S=MQ56f@!$JF0!$J:'@!$J:+=O2S=NfA!sr-=MQ5NQ=L!#Ic&O!s>,!$Hb'AO2S=P!s?%!#Cr&!s?$>O2S=QQ4}Q;4!sE0=LQ4x!s;3!#bd$@O!$HP0?!u9%R!#F{%R!vp0!s+z!$G~af0f\fcfifpf?fMfjfq!#cq%[fbfDfRf`fa!$G'/wfyf~!$F{&2UO!#]U$!$DX%!s+$!#cU~!#cU~!#cU~!#cU~!#cU~!#cUN!#cO~!#cOW5!#cO05{!sB$!sH$6<!$?A1zQ6=!&,Z$!#cO~!#cOe!$?;C7O3S=S!#cVt<ZQ<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ!#a#1!#YB~!#YBn;UQ;WQ;XQ;[Q;\Q;_Q;`Q;bQ;cQ;eQ!$6u$!$6c$;hQ;jQ;kQ;nQ;oQ;rQ;sQ;uQ;vQ;xQ!$2u$!$2cR!s%2!$-CDh!%KI&=T!#RI&E!s/&<?Q!%MC&!$-;9!$-q'<!%O53=EO3Q!$,w;!#S2Q5Q=IO4f5!#Pr,!s21!$-C5!sb,!s69<G!sj/O4!%I[,!saDE!sa3!#Qi~!$-;MIO2S=U!#~y&=V!saA=U!#RIS!#LJ[!#S}H!#LJ~!#LJ2=U!%+A6?O3S=W!%?1g!$/#O=VO8S=X!t;E!$-4D!$+`nb!v0&Y!$+`G=Y!$uQ4=Z!#M'bQ!#LM7!#Ko&!#LM0!#In,!&WX$f6!#Ik96!#Ik+3O2f7!$,%-VQ4}Q:!'#X/Q=KQ4x!s;3!$+[2Ef6O2S=!#vE%=[!#HyP!#HC=f0fifFf!%si%fjfKfnfofwf}p+02NO!#BR$!#F~$!#G+~!#G+~!#G+~!#G+~!#G+~!#F~~!#F~X1>Q5z!&Q2%!#G-%!#FX~!#FX{!#FK$!&pM%!#FK,4pQ!&WW&=\!~9&61!&Nk/2O2S=]!}s/S=^!#F~/4pQ!&XQ&=_!s]&5~!sk00O2S=`!sk1a!$_n~!$_no<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q=4Q=5Q!#{I-6H!vn,b!#x|+61!#xs/!sI+cO2!w#$!#|K+dQ6M!sF,e!#\V%=]Q56Q62!#6`/S=fQ6Q!sS,g!#x^/62!#xJ$62!#~U1hQ6T!s[,i!#wu+=c!#~M/jQ6W!sN,k!sN,62Q6!%$3'S=l!s_$!s=$!#K&O6H!yL,m!vI,5~!vI0!sI+nO2!y]$!tG,oQ6M!sF,p!vI'`!vI$!&HY0S=qQ6Q!sS,r!vI1!':Z%60!vI2sQ6T!s[,!$,',=n!vI0uQ6W!sN,!$Xi,60Q5~!sN,w!s_$!s=$!$$?x!%2N$!%2QV!s%%!#|^2K!#LV3>!#{C+F!%rP'!#N'91Q8wO1!#N0'x!sJ'!%qp'=!s/'H!s/'!$U&&!#{D%YO2S=y!tS38p!%s'49DO3S=zQ=EO3!s$1!#O31!uR+!#O&&!#{i'<A!uG6!u++!#~G+>!sh3!#{}'8p!s8'FQ<@!tU9!#O}\BQ9\O4f8!#Oq,4!sU1afB!sC-!s2-!#|1ABQ9T!sW$9RO4f6!s^0!#Pu@!sn4MQ1Y!#gG${O4f9!sM'^!t\1O4f3!sh;!s<%P!u527!t?@BO2S=|!u9%!sM%V!t?3!#Qj]!#J_C`!'+[,!#R<k!+>3'FO1S=}!&&}%=~!#KbH~!td0O7O8S>0!#OAY!%c9D!$#MIc!#RNd!%fgQ!vl+NO2S>1O3!%bS>9y!%o3$!%jy~!%jyWMO2S>2!xgH>2!w0~!w0><M!vT$!#|/,FQ>2!vef!#[vC!%r49DO6S>3Q!%zG$!tKZ!$%vJ<J!%d46!x&$:DO2S>4O3S>5!$&7h!$f<C<K!v2;EO6S>6!#['^K!s_C!%XkP>!%ZU+!tb\!|UL9xO2S>7!t@&S>!t?,!#\xF!s=:!sl-<P!slE!~RM2!%|]&MO1S>9O1S>:O1S>;O2S><!u;+=!t@`>1Q9uQ!#9J+!sr_!%bB$!ti+!sr`!#3Z%S!|b1bQ:9O3!#;f,!+Oy$3O3S>>!}8$!s@%FO2S>?!tVK!#3\OFO6S>!%vfB\Q!'TX+WO2S>A!#74'!t\Z!yMA!t8%!+S%&S>B!$j2/!#4iAM!t{-TO2S>C!t{M!u|@j!~?$7!wM3!xfF>>Q>2!#=A/!s+->?Q<MO3Q:\O3Q>!#=?-!s$E!$3m|!s+$k!s+$l!s+$m!s+$n!s+$oi3w5__x1!t7$3wi3x!s5$8!s5$!'m|$p!s+$qi3y4__p3!s@$y!#O5b5!'?z+f<O2S>DQ56f<!&WK/!#S=&!$2R%2!$4-71>f9f:O2Q1>Q:x!$2O/!%Y:1:fC!sM&|!%Y0/6lQ1LfHQ!%Wq,!$4B'CQ!%W[-OQ1LQ;4f!'eC'Q;4Q4}Q;:!s5%!s;&=P!s;$6!s;0!ua%BO2Q4x!sB3:}!t='fGO3S>EQ>E!#`z+!$n{$>!u2%78f@O2O2fBO3Q1LfSQ10fE!~'$!$3t+!|~%f!&Vw$fE!|L$O!$p&&IO2!t&,1>Q7!s~%FfD!s~$!s[$!s?$;=fHO2fI!vI,!s+~!s+1!%Ud~opB113w!s+$x!s8$!%Up%!s8$yf0Q1VQ56f!',u$!w~&bO2f@fNfbf?f8fpf1Q4Hfc!#ls$!'vQ$!';|%4argcf\fMfTfjfqf6fDfE!%V%'u!$r}$@!%Ut0Pp+01Up+01]p+02Tp+02Up+02WO!#gM$!$6=~!$6=~!$6=~!$6=~!$6=~!$6=~!$6=}i3z2U!yh%z!s+5Q5{!$5w~!$5wh6>Q!'?L'!$rN@5!$rNLFQ6G!#lqN!#mmLHf0Q1fO2!$rz'f!#kp&!'6a$1!#|`%Q1e!s2+!#:I+M!s:&Q!'6P12!$qT$>F!#{`$>F!#}N1Q!sH&!&p;0ef3!s^&!+o`$Q>G!$eM2!sH&!'69/!#~S$!$eB0!s;'!'63-5!s9$f!'1[-!s:&!sG&6!s3+!%Pp~!%PpMMO!&y'51ffNO2S>H!#m=/>!&ko$!wo$!s3,!wp-!s;'!%Pg8OO2S>!$nP%>!+#4%>J!#AC06QQ!sI&!%Pa8PO2S>!&le%>L!x0&L!$jW3!sI&!$tI3ffQO2S>!%jR$!$jX1!s<'!$tC2ffRO2S>!%Q7%>N!xI-Q!s<'!sT/S!$jZ,!$<gL!$y2'bO2S>O!wY6EfcO2S>P!wY1P!wY/!'lf%>Q!w\2P!w\<EfdO2S>!$O#$S>S!w\&S!w\5R!w\<EfeO2S>T!sj&U!w\&U!w\5T!w\9Ef!}G$V!w\8V!w\9EfgO2S>W!tC&XQ>W!w_0W!w_3Efh!%G?&>YQ!$@OO;{Q;}Q;~Q<2Q<3Q<6Q<7Q<9Q<:Q<<Q!%HL$!%H;$!$t9$L!+^a+>Z!$t</Mf1O2S>[!x21[!x2/!s3'!#u#'>\!x2$!s>%S>]!$tB5Nf2O2S>^!sI&_!x4&_!x40S>`!x7$!sL'a!$tH5Of3O2S>b!sI&!,$W$Q>c!#wY0>d!x<$!sL'e!$tN2Pf4O2S>f!x>3S>g!xA$!s?%S>h!$tT2Qf5O2S>!'/~%>i!s_,j!vG$!%TT%>k!sY,Rf6!w2+l!#wC-!#O:Y!%L98[O2S>m!#t/3!#un&<?!$E/3!$Fd7!$FN'9F!sr,9D!#tj][f@Q9_!&dw,!#qk&!$p\,@Q9T!#rn%!&eE1bf@Q9]!#tf,!sd'@Q9XO!$q0=!&i@45Q9V!t1&!#us+!t=2Q!$p`-!&h&6!sM%N!sj/!#s\a!#m7D=VQ!&ao$!#bzY!$m}K!&Wm?12Q16O1S>n!&`9%>oQ=UO3S>p!#iBK!&^Y~!u9$=Y!#n8,0Q:1O3S>q!#n;c!wiD9pQ>3!#ps~!#ps&!w]%!&eZ&9iO!#^_/:8!&dl~!&dl,:YQ!#mW_!&[=ZGO2S>r!#we>2Q!&cf$O3S>s!&KZ0!tzD!$uv[!#qBC!#gRB!u3+!%XM%>t!%W{/S>u!#s1^!%W{I!%Wp7!w4$>t!${UN!&WCZ!&VUV=W!&VG0!zN[!&Q'C!&PV,:@O!%Y,g:dO8S>v!soe!u%;!&LnO>t!z'+wO8O8S>x!t/C!#9D@BQ9uQ:!#q63!$R9-O!#kg~!#kgU!s+$!#kI%pB013yi3{4__p4!s4${i3|4__p5!s4$|!#COb!#GL$:yfA!#k07:f;O!&Du,AO2S>y!&Cs/!sg&sfD!sg5!#Jo$4!sh%:q!&FS5=QfG!s^57!$xh$uf?O!$zD8=O2S>zfJ!tA9f!#m5,>!#lf2Q;:Q56fC!#XU1OQ1LfN!$zL%!%\x7!'`@&1af=O2!$zS5;8Q56fG!$W\9GQ1>Q=NfH!s^-;8Q!$z3+L!$z3+JO2S>{!s?%!sE'MQ4xQ;2!s;0!t$%Cf@O3!#lZ%BO!$yx,7!'Eh%7!'Eh0!s+~!s+1!&C%~!&C%/pB113y!s+${!s+$|f!#q6&w!$\:$!#S|&|Q;>Q;?Q:zf9fGfNfUf~f[fMfFf8fTfwfqQ3Dfx!#lV%+01@f=f>!&CD'YfZf`!&C>4!%`L'!&C4$W!&C4$!#l9,2!+JF$!+6/$!+Oj$u!s+$!#gk$w!s+$x!s+$!%`{~!%`{~!%`{~!%`{~!%`{~!%`{~!%`{$!&<n~!&<nMO6Q66!%`I~!%`Ih!#m#~!#m#J!${}L<fQ<hQ<iQ<lQ<mQ<pQ<qQ<sQ<tQ<wQ!%Z9$!%Y|$!$ZrM!$|OL!#k>~!#k>LF!#k>9GO2S>}!#aW0}!#aW-}!#aW1Q6M!s;'!#k>8HO2S>!$XF%?!'{L%?!'{L4!sI&!#k>8IO2S?!$\U%?!$&`%?2!#f`3!sI&!#k>5JO2S?3!#aH2Q6WQ!s<'!#k>4KO2S?!'{_%?4!#f]-!s<'!sT/LO2S?!'{V+!#f]L8<Q8>Q8?Q8BQ8CQ8FQ8GQ8IQ8JQ8LQ!'[c$8NQ!#f]'>!+D;+!#fZ-?f1O2S?6!x%0?6!x%-!s3+!x%/!s;&!#fT5@f2O2S?!+95%?8!x$&8!x$4!sI&!#fN5Af3O2S?!%cO%?:!x#&:!x#59!x#51>fBf4O2S?;!w~8;!w~51>fCf5O2S?!%\5%?<!w}0<!w}/1>fD!#f<'!'_Q[!#e@%=H!#eI+!%[u$!%[g$!%[NF!'R[-!%Yi:!#elI!'Oq,Qf4Q9UO!$Zu5S!#eM&@Q!'Mt>[!#dz2!'L_%d!#d>G!'FDY!#cVLk!#U~+>o!#^XP!#c0~!tk%CQ9uQ!#bzN!#]4C!%X`E!'&sC!%Y&~!%Y&,!'@NM!%Xl~!%Xl,!'=dM!';jD!'9ZD!#^cD!'5$D!',rD!%TvD!''2,!%S_>O!#Z9~!#Z9T!#Yf^!#QR$9O2S?=!#Yp92f3!#Wk$>yf:!#Yf4n!#Yf:ff7O2Q!&z',!#XD$=QQ56f>!#XD5Q!$Gp'!#XE79!#XE+:O2f=!tY4?=Q56f!%qO1!#Zi+L!#\++FO2!uA8Q56f:!sf;8!sf,GO2f;!#Zn4!#Ym&!%Uz7CQ1>Q72!#Ym/!#ZM%6Q56fH!#ZM9!$1I&1hfC!$FR0Q;7Q;9Q!&v{'!#ZG1!#Y~$EO!%Tx0DfEO2S?!%zr%?!%zr0!s+~!s+=!&v>~!&v>2!#Yg+jfqfwf~fMf8fFfb!&v$%!$G?&fifp!#Yf,!&v&?Gp!&v&/V!#Yj$!#Qx$!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj&5x!&o#~!&o#h!#Yjp!&nx~!&nx~!&nxr;BQ;DQ;EQ;HQ;IQ;LQ;MQ;OQ;PQ;RQ!&k2$!&jx$!%W;~!%W;D!$=jL>ZQ>\Q>]Q>`Q>aQ>dQ>eQ>gQ>hQ>jQ!$:&$>lQ!#B,1!&]D9!$5I04Q!&[v%!s=%<Ff2!%&n/!+}&'O!&\5|>wQ!$%v~!$%v7<N!$%kP!#~ED!#|},!&T|]<Yf0f[f~!#pt,!#=r0!#=h+!'4g%!&R+-!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~6Q68Q!'-N$eQ6!#bO&=!s1%!#=}~!#=}~!#=}K=\Q!%Mh'!#>'-=_Q!%M;~!%M;G!+fb'!+k9&1e!s7&!&PT%!#k+%26f1!#f-%!s,1!#j#-Q6!,&'%Q<g!s^,!sW2O2S??!#jH0?!sF'1e!s3,!#jH/!+eW%!#jH3Q70!t@'k!t@,3!t@5!+K1%?!$+m%?!$+m0Q6QQ!sI&!#ji4Q73!t2'o!t2,4!t25!&Ma%?!&N/%?C!#k24!sI%!#k21Q1e!+l4'!wE,!&Q{&!t?'5!t?5!+gQ%!#kc1!+gg3!u;%6!u;'v!sz,6!sz5!,ER$Q?E!#l+/!s<&!st,7!st'z!st,7!y791YQ=bQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ!%Pn2!#EYu=mQ=oQ=pQ=qQ=rQ=sQ=tQ=uQ=vQ!%Nq1!#wI'b!{D4!s>%cO2S?F!z|1F!ud'1e!s3,!z|0!+ku%!#wI7dO2S?!&S[%?H!z\&!$dO&!z\-!&T?%!#wI7eO2S?!$dM%?!,i/%?J!z<5I!y03!#wI&fO2S?!+l5&!yd1!$d=3!tC'gO2S?!+l9$Q?L!yD0L!yD/!sT%h!x|-!#3z'!$c3&!yX+[!yQ2!#3b->Q!sN,\!zo-M!wT1M!sg'1e!s3,!wT0!$f'%!#3R4>S!t0,]!t0-!'86%?O!wd&!u+%!wd0!$fK%!#3B4>!'6S,^!sz-!$eF%?Q!wt&Q!wt5!$eQ%!#324!$cu'!t#'_!t#-!$eC%!x42R!sr3!tk%X!sj,`!sj-!,Jw%?S!xD0!,K5&!sd+Y!sd,a!~R5!$he'i!|Z8EfjO2S?T!x+1T!sl'1e!s3,!x+0!$g/%!$h_7kO2S?!,jR%?V!wt&!';H&!wt-!sI%!$h_8lO2S?!$gB%?X!wd&X!wd5W!vp3!$h_&mO2S?Y!wL8Y!wL5!sZ%nO2S?!'<M$Q?Z!w<0Z!w</!sT%o!w+426!w+926!w+%!$g\0?!$g\-?[!w+7[!w+;26!w+%\!v@&]!w+&]!w+5\!w+;26!w+%!$gu%?_!w+&_!w+5^!w+826!w+%`!w+8`!w+826!w+%!'?&%?a!w+0a!w+226!w+0!%`Y~!$Ktb!s%M!$ho2!$%2&!&]c'!&\K+k!&]Z4<?!+SE+RQ!+Zo%2O1O2S?b!$i9'!$i=6!sZ2!s%:92O1S?cO1O1S?dO1S?e!+\r,?f!+[O&Q99!sy08}!s@+=D!u'1<Q=yO3Q=z!tj-!$jv%P!ui0!+a$+!-qD-!s%>!-tz>!sb~!-uN-!s$~!s$'2S?g!w+&9!s4$h!xq,!vV$?gQ!+Yi-!s:'!yU5!+^U&!%gW%!&cQ,!wA0!v?e!sb_:!uy5S?i!v66!s$W2Q!+_Q-!zE9!&fU'!{{+?f!se%S?jO!+^936Q!wW-97!{b3!+cb-:!t639B!w}2!%lB+v!wi%C!sG29E!w}&!s:2yO3S?k!|]:!w^J!s%\!-~9c!%n~$!%n/+<?Q=!+dA9!#3AB!+R\'2!s24!s%5!uD82!s/-!s\;!sb>!sA$!zoWS?l!sKEO!sO$mO1S?n!~z%oQ8y!~G;!ty,!uf>!sJ2!vA8!yRA!vGA9!uHE!s$YS?p!|3%A!#4v4!sA'y!yL/g01g1g01g]Q1YQ>;g01h>!vO,!#5U2!s/~!s/&>!#9@p2Q14!xk1!wi5!xb2!s/m:!~dg!s$,2O4O3!#7AD!#7G%j!s`0!#7H3!s[%?e!sB-!s9&d!#@_+!&x;0?c!so/8!#7`3?!#7'5>!s:6A!s:6!#7{+>mQ?k!#5=>!%~10?o!'TK-8!%}J&<@!sF,!{X'!$F~,!%~w;1!y/22!s%=!yb1!#4XJO1!'VM0!#;'2u!sG$?b!sG;?m!sG$<@!~?5!t{?!s%=?n!u%F1!#>g$D!vg13O2!s$1!&#KU!s+&MQ1YfNO2fN!$J>,N!%~]$!'Vr29!sU&G!{x$!sM$!sq/afN!sG&DO2!%}X,!se'!sD'J!se%!&$1ANQ=|O4f6!&$1$N!sJ:!sx%F!t>$8!sD:L!t>'!&}RGNQ={!&RJ5!ss'H!ur9P!sG+E!tZ$!sE+V!s?+K!um+N!tM@!sT%C!sm1^!s?+I!tO&3!s_5!sQ%\!sQ+M!uo,!#~3D!%~k\!'#:DR!%j|:PO!%,r^!&zLK!+R'3!%,~+PO2O3!%$$h!%3BDk!u~;QO!%0r~!%0r1rQ>4!%0g>8!v1$!%zYf!%6MG!v1:R!v1~!v1,!+pW>2Q1!/;I$3!%6j~!%6j-!+sx;S!y6~!y6-!u}%o!xj$!v6=3Q!%>X&!&/^~!&/^,=V!v6;T!y;~!y;-!$[H$p!xp~!xp'!+lwH!&1c~!&1c7!xh%>9O2S?q!s4&=}O2S?r!&5xA!+~,%!+lI0!u&Z!%52C!+g$&20O2S?s!%4?2!&6U\:!%zt'!weA7Q5`Q!tG+!we_!+fwU?sQ!+fw0!{DJ!#;d3?s!x/'AO2S?tO3Q:7!$eiN!+}'~!+}'+>1!'<q$!$ga+s!'<}P!s=;!&98ZUO6!w1B=!&mhk!&9_U>5Q:=!&9FeP!v=ZV!v=DE!'<o~!'<o7Q!v=,:UQ:E!v=N!'yq~!}O4:]!'yXg:!&ob+!'>\F!sl;!'>:ORO!+k,g!&;sF!&:{a?rQ!&:{k!&;o$!#Ah+:!#\6$!t#e?qQ!&;|k:?Q9uQ?t!srK!~MPW!~MC?qQ5\Q!&;2~1YQ!&:z$>1!#=VG>1!sS$!&:o5!+msL!s$=!$qG~!$qGB3w!s+$xi3}5__x19!s5$}i3~5__x20!s5$~i40!s5$1pB0140i41!s5$2!s5$1i42!s5$3!s5$2i43!s5$4!s5$3i44!s5$5!s5$4i45!s5$6!s5$5i46!s5$!uc$46i47!s5$8!s5$7i48!s5$!td$48i495__x3!td$4!+p,$!%Nj/!s+${!s+$|i4:4__p!t6%:i4;4__p!t5%;i4<4__p!t4%<!$&?~!$&?9!&<>$>zQ56f=!&<40!$qN%4fP!$qF45Q1>Q>K!+ih/!$rf%}fS!$r^5!$sF,QO2fF!s^4;2fV!s^5<y!s^,R!+k}1!s^&8fY!s^51>fIfJO!%Qj,SO!$sD0!sd&6f\!sd56!&kw+fT!$s=1!$xH-!$;d$f!$;c1!tS/A!%NI$!ss'UO2f!-',,Q!-&f,fU!ss%U!-&d/Q7O!+n5'!wA&!+n2&20fGO!vS$!tj2=PQ56fA!tc=DfT!tc/WO2fBO!$w61feQ56fW!$w59PQ1>Q?5fXO!$w51fhQ56fX!$w49WQ!$w4'LO2f!,t3,!+2,/!%|F$fS!$zi9I!sl'afMO2fT!sl-!sf%YO2Q!-{Z&!z{,!sI&>{!%Sg+\!sB2;<!+p@+X!sB2!s<%!vW$!uy%fWO!uN'O!s2-Q!s2-NfV!&BL$tQ10fS!&BL8SO2!sD&!&BL+>fS!+3b3TO!$z&0SfTO2S?u!$:+%u!x^0!s+~!s+~!s+<!&C^~!&C^33}!s+$~pB114!tL$41!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!t$$!%W=;!sJ$:!s+$;!s+$<!&Dl$!xJ$p+01F!xd&Uf~O2Q!%WU'56f!$Ul&6!-G-%f9f@!%Wh%\fifq!'SK%f[f8!+t8%Tp+01Mf1Q4LQ4H!$}?$j!$|i'N!&E\4!$}[%pfwf6f=f>fDfE!%XI1a!$}g&!$fo0Kp+01Lp+01Rp!+tg&!uF$^p+01fp+01ip+020p+024p+025p+02=p+030p+031p+032p+033O!$fu$8i4=3r!+jc$4=i4>3q!s3&>i4?3H73!s3$?i4@3H7!s@%@i4A3H71!s3$Ai4B3H70!s3$Bi4C3H69!s3$Ci4D3r!+kY$4Di4E3q!s3&Ei4F3H68!s3$Fi4G3H67!s3$Gi4H3H66!s3$Hi4I3H65!s3$Ii4J3H64!s3$!$b]$!$iY~!$iY~!$iY~!$iY~!$iY~!$iY~!$iYSi4K!/-}%!za%Ki4L!s7&!{A%!$ii$!$i{~!$i{IpB213zQ3IfBO6Q3:fDO6Q39fQO6Q36fU!sH,DfX!s3,>f[!s3'!s+}Q3H!-{\~!-{\Z!/+DK!':_%!/+:4MQ5OQ!-w=q!yb~!ybH2O6Q3C!/2V~!/2VZ!wve!/-bj!wj~!wjM=!wj$f!wj~!wj~!wj=!/B&$!wj~!wj~!wj43Q3iO6Q32Q3hO6Q2~Q3gO6Q37Q3cQ2[Q2\!sN$2z!s6$XQ2]!s^%0Q3eO6Q2yQ!/kD$!/mA-x!0'q&3c!s3&!si$hQ3aO6Q2dQ3`O6Q2_Q3_O6Q2UQ3]O6Q2TQ3\O6Q2QQ3[O6Q2Y!/tL+!09t24O6Q2O!sF1kO1Q2M!sA%RQ3YO6Q2LQ3XO6!0:u/2KQ2N!tl%!/uR'!s9$!s_$3ei4M3U!,0^$4!#@H$zi4N2U!#Z6$Ni4O2U!#ZP$Of1f0O2n20010!s#$12!s/&pB013vi4P2U!#[2$P!sR+1!sR;Q2U!#\}$Q!sRER2U!#]`$R!sRES2U!#^C$S!sRET2U!#^~$T!sREU2U!#_a$U!sR=i4V1a!vi$Vi4W2H!#Hp$Wi4X2H!#Ho$Xi4Y2H!#H:$Yi4Z2H!wA%Zi4[1H!s1$[o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Definition R0 : bvmap 5 word := regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp.
  Definition FULL0 : word -> option byte := wrap_mem inp mbase ph entryw sp rdraw.
  (* [comment removed for export] *)
  Definition model0 : Model :=
    with_vdso (vdso_run_init (ed_vdso rdraw))
      (init_model (segments_reserved segs) brk0 mbase sp lim inp).

  Let cs0 := init_acs_of RZ A.
  Let cs0z := init_acs_of_zero RZ A.   (* a worker: carried under the leave-out rule; no user *)
  Let hid0 := hid A argH0 E0 cs0 model0.
  Let Mr0 := Mr A argH0 E0 cs0 model0 FULL0.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Let VTOP : Z :=
    page_round_down_Z (Z.min (bv_unsigned mbase) (bv_unsigned sp - stack_max_size)).
  Let RESX : list (word * word) := vdso_reserved (in_kernel inp) VTOP.

  Lemma model0_facts :
    m_halted model0 = None /\ m_fds model0 = fds_std /\ m_tid model0 = None
    /\ vm_reserved (m_vmmaps model0) = segments_reserved segs ++ RESX /\ vm_maps (m_vmmaps model0) = []
    /\ vm_noaccess (m_vmmaps model0) = [] /\ m_vm_lazy model0 = [] /\ m_vm_materialized model0 = []
    /\ vm_limit (m_vmmaps model0) = lim /\ vm_brk (m_vmmaps model0) = brk0 /\ vm_start_brk (m_vmmaps model0) = brk0
    /\ vm_mmap_base (m_vmmaps model0) = mbase /\ eager_used model0 = 0.
  Proof. repeat split; reflexivity. Qed.

  Lemma sum_sizes_app : forall l1 l2, sum_sizes (l1 ++ l2) = sum_sizes l1 + sum_sizes l2.
  Proof.
    induction l1 as [|iv l1 IH]; intro l2; cbn [app sum_sizes]; [lia|]. rewrite IH. lia.
  Qed.

  Lemma mb_range : mmap_base_min <= bv_unsigned mbase <= mmap_base_max
                   /\ bv_unsigned mbase mod page_size = 0.
  Proof. destruct Hmb as (Y1 & Y2 & Y3). repeat split; assumption. Qed.

  (* [comment removed for export] *)
  Lemma vtop_range : mmap_base_min - 4095 <= VTOP <= bv_unsigned mbase
                     /\ VTOP mod 4096 = 0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$qHp%1p%2p%3p%4p%5p'2p'3g02=2g008oS10Q10g001dS11g02>hS12g00A7S13g00AaS14g002^S15Q!s%1g003hS16O1O1S17O1S18O1S19!s7%:O1S1;p,5mbaseO2S1<O2S1=Q11Q1<g02?dO2S1>O2S1?g00B[S1@g00C5S1Ag00LdS1B!sP%@`O2g00;>S1CO3S1DO2Q10Q1?Q1D!s/$0Q!u4$4OS1EQ!u7$2@S1Fg003CS1GQ!s%B!u9&HO1!s$3S1IO1S1JO2p,4VTOPO2Q11!s2&Q1<O2O2Q1@Q1AQ1B!s=+FQ!vK4Q1:!sz,K!s/'LO2Q1CO3O2S1Mf!uH%0Q1=Q1>!uQ$MpB1000f!s:,g0000!va$!t38!s%n!v?/I!v85!s$YS1Np,3uspO2g01CDS1O!x+%Q1E!uIL!te+5!s+a5!s>:6!tz'PO1!s$uS1QQ1JO2S1Rg01G?S1Sg00JWS1Tg02AXQ1<!v'$3Q1;p,2spO2S1UQ1S!s%$FQ!|s%V!s1$KO1S1WO2Q1WO2S1XO2S1YO2S1ZQ!yr%LO2S1[O2S1\!w'$[!zr$S1]!zu-!s<$!zH'Q1OQ1\Q1]g00dIS1^!sJ$[!sU'!{I+[O3S1_eS1`Q1_Q!sM$g006AS1aQ1aQ1Up,5CHEADO2p,!tl%b!sk-STR0Q1bO3S1ceS1dQ1c!sk+Z;S1eg00dcp,4rseq!u|$p,3topp,4argvp,4envpp,6execfnO6S1fO1S1g!t2,1WQ1gO3S1heS1iQ1h!t/%Q!t&$ee!sp;3S1jO1S1k!t|-LSTRQ1kO3S1leS1mQ1l!ss/fm!tw+!sz/O3S1nO1S1o!sq,!v2%Q1oO3S1peS1qQ1p!sr/h1S1rg00hT!ss22S1sg00iTS1tQ1tg00Y\S1u!yh%vO2S1wO1S1x!uw-GQ1xO3S1yeS1zQ1y!t6/Z[S1{g00[[Q14!yj$O1S1|g00j3S1}g00[;S1~Q1|O1S20Q1tQ1uO1!tc&g00jOS21!sE&2O4O2S23O1S24!tO,2L1Q24O3S25eS26Q25!tP+Q1{Q1|Q1}Q20Q1u!s}&Q!sp'7O1S28!sp/0Q28O3S29eS2:Q29!sp020!vD,2;O1S2<!x+-envcQ2<O3S2=eS2>Q2=!sd5argvO2S2?O1S2@!sd-argcQ2@O3S2AeS2BQ2A!sd'!}X%3to!tF$C!s[-utopQ2CO3S2DeS2EQ2D!s['U!sM,3uspQ1UO3S2FeS2GQ2F!{k+joS2H!ym&O1!v$-RZQ!s?/3S2IeS2JQ2Ig00o2!xU$!xn,B!uZ$sO1S2K!#6^&!#;4$2LO2S2MO3S2Ng00mL!tl$A!sc%O1Q1Af0i201xpB0120!s>-!to%oY!s9%f1f0O3O1i211y!sR$1!sX%p,1G!tS%^!t]&O2Q1x!t#$!sz&2MO1g0107g00n1S2O!tR'!wa%e!sR/!s]/O!x-+f0O1O2!sI'wQ2Mg010\Q2O!s%&!sw,r!sz'eQ1Bg011BQ1sQ2K!sr&2KO2Q1vQ2L!s7'LO2OBO<O<f7O4S2PQ2Ng011eS2QQ!{R%RQ11Q1CQ2!zs$Sg012JS2Tp,3apcO1!sD%g012m!s9'O2S2UQ2QQ1fO1S2V!sg&1gO2S2WQ2QQ!{b%X!t$'8O2S2Y!s?$!zY$Z!s?'@O2S2[!sq$jO1S2\!sq'kO2S2]!sX$!{q$^!sX'<O2S2_!sX$nO1S2`!sX'oO2S2a!s?$!y@$b!sX'KO2S2cg02B5Q1<Q1YO2S2dg02BWS2e!#Dh$B?S2f!sD,g!y+%Q1ZQ1<O3O2!#=u&Y!#9p$2h!sG-YO3O2O2S2i!s5$Ag01Emf0!#:U$2j!tU%f0O2!tx'!s>$k!s4'Tf!#;$$O2!#A]$!s+%S2lg0153S2mQ2KQ2Lf3O3S2n!uK'L!su+2MO2S2o!s]'pQ2m!u?$!t4$q!t4'<O2Q!tB,B!sH,rO2S2s!tI1tg01F^S2uf3!sL&vg00][S2w!un'LQ1!~w$xO1S2!}c&f4Q1aQ1S!sD$Tf4!uM&Q1B!s2+O3!t2'zg01G\S2{!sB&S2|Q2f!v>,}!w9'CQ1Bf5!s<&~O2Q2fQ2~!vQ0S30g01HCS31!sP'3!sN$!tu%2S33Q10!s7'Bf6!sJ&4!vc%34!sL$!st,5g01HjS36!sP+7Q2x!uq'Tf7!#?P+!sY'8g01IPS39!sC&S3:!sY-Bf8!s<$f8!sX,;Q1T!s=&S3<!sM&9!s6&=!}r$u!wm+3>Q!w+'!s:$!w,,!sI,?O2Q2r!w&-3@Q2{!sF,AQ!vs%2s!va$r!va2BQ31!sS,CQ!vR/2r!vH%2r!vH2DQ36!s[,E!ui,3?!v=0FQ39!sN,G!sN,2r!|p$!sN'H!s_$!s=%!uw$!{b$O2S3IQ!z;+2!z;&3JO1!s9'K!v2&2!v2$!s\+KO2!|/$!t0,LQ2{!sF,M!z2&!|^%0Q2o!v:$M!#66$!u]+NQ31!s[,O!sJ$!yq%!vB&2L!t5$!vB$M!vB2PQ36!sc,QQ3J!vB'K!vB0RQ39!sN,S!sN,2MQ2K!sN,T!s_$!s=$1Ap,3Mr0!#=V%1g02C!#@]%3Up,4hid!sB-0_aS3Vp-0!s%%Q!#9L+!s%,g01J6S3Wg015dS3Xg01fES3Yg01KBS3!#56%LTS3[!s1%M=!s-&^!#=&$2S3\g01KkS3]!sy$t!s%1vO1S3^O1S3_O1S3`O1S3aO1S3bO2S3cO3S3dQ!t6$Q!sg%3aO2S3e!s:1`O2S3f!s:'[!s+$\!sC'_O2S3gO3S3h!sB31vO2S3iO3S3jO3S3kO3O3O3g01JVS3lQ!uW'N<S3m!s1&e!s_$!w[$n!sm'uO2S3oO3S3p!tg01tQ3bO1S3qO2S3r!u'1^O2S3s!s:'i!sY,1u!vW%t!t\%!t^$ONS3uO2O2Q3WQ3XQ!tk'Q!v%,!uv+h!s/'sQ3o!sj'Q3uO2Q21Q3XO1!s7$1~!s2$g01P:S3v!sX$!s+,g016PS3wQ1Af4O2S3xf7g01PXS3yQ1AO1O4S3zf7Q!s`4Q!s[%6O2S3{f7Q!sV+!s2/S3|f2!s5,O4f1!sp7!sv-5O2!ss;!s23!sh:7O2S3}!s_<3!t]/S3~O4g016nS40!s<$g017LS41g0180S42!s;'8[S43g019:S44Q44g019ZS45Q41Q!sL&Q43Q!sB$Q45g01Q6S46!sB::^S47!sB:;BS48!wa%;mS49Q!zG'4:g01QZS4;Q!s<&CO2S4<!u8$=ZS4=O7O6S4>g01>^S4?Q44O1Q!t79Q!t2'=7S4!#9X$!#VC$!#V@$2S4AQ4;g01RAS4B!sQ%RdS4CQ1AQ4:Q!sZ&!#Ws$8O1S4D!s]%EO3!sC'HO2S4FO3S4GO4Q!tm$8Q!te+!vV8!s=<!u;>Q4<g01?@S4HQ4:!t8&S4I!t9'g01::S4J!w6:>:S4K!sB7f9O6S4L!tJB!vZ'!uv'MQ!tU/!ui_>Q!x1G!wP-9!tP%NQ4;Q!wz$Q!wu36O2S4OO3Q4MO3!wZ+S4P!trBg02CSS4Q!tU9!vx8Q!vs::O6S4R!uIB!u9%A!vc+!t2R;O6S4S!t2Fg024lS4T!vf-8O2S4U!vX'!s+%!||%VO2!s1'WO2S4VO3Q4VO3O3S4W!z5+X!t~%!xaB!th@!t2%NO2g01<PS4YQ4U!t-+Z!t&aF!vx$<!su+[!tygQO2S4\Q4Y!wz,S4]!z}J!wC%\!sr'JO2O3!sq$!wB%OQ4:O3S4^!zm+!s$/g01?g!t+,5O2S4_g01@If0f2Q1^Q3Vg01A;S4`!#W0$!s6%[f0f2O2Q4`O3dg01BG!tK$Cf1O3O4S4ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x!#V>$5i264__x!#U3$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__p!t0%<i2=4__p!t0%=i2>4__p!t0%>!#Cr@Q2xg01SGS4b!#E2%4c!#O0%2!#K%'f7O2f3!#Gh,4d!#Jf$f9Q2f!#L\%!#Fk&Q!sg+7!sg,3O2f8!sg/eQ2eQ10f;!sR'f4O3O2S4fQ10f<!sh,Ef6Q1XO2S4gO3S4h!#P\$1Q1Nf7O2S4i!sQ,CO3S4!#Sr$Q!sC%!#RK$RQ1S!#NQ&4l!#Sj0!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q2hQ2g!#UR%AO2f;fAfKQ1Uf:Q1<fBf@fFfGfLfdfefgOAi2?7__arith!y]$?i2@!#I5$B212@i2A3Mr!s3%Ai2B2r1!s2$Bi2C2q!s2%Ci2D3H15!s3$Di2E3H14!s3$Ei2F3H13!s3$Fi2G3H12!s3$Gi2H3H1!sg%Hi2I2!t3&Ii2J2q!s2%Ji2K3H1!s3%Ki2L2H9!s2$Li2M2H7!s2$Mi2N2H6!s2$Ni2O2H!tW%Oi2P1r!s1$Pi2Q1q!s1$Qi2R2H!tl%Ri2S2H!tk%Si2T2H!tj%Ti2U2H!ti%Ui2V2H!tP%Vi2W6__sat!tT%Wi2X7!s6$!tq&Xi2Y!s7&!sd%Yi2Z2z8!s2$Zi2[2H!s2%[i2\5cstr!u9%\i2]!s5$!u<%]i2^!s5$!u?%^i2_!s5$!u+%_i2`!s5$!u/%`i2a!s5$!u2%ai2b!s5$!tO%bi2c!s5$!to%ci2d4cst!v5%di2e6heq_G!sD%ei2f!s6$RZ!s6$fi2g7heq_us!#3x$gi2h8!s7$to!s8%hi2i!s8$argc!s8$ii2j!s8$env!s8%ji2k!s}$L!t5%ki2l!s6%!tr%li2m5!tU$!s5$mi2n9heq_CHEAD!s9$ni2o!sz$LSTR!s8$oi2p!sZ$W!s5$pi2q!sG$STR!t3%qi2r!s8$VTOP!s8$rQ!#p{%!#p<$!#o9$!#nJ$!#m\$zQ1yQ!#k-$!#jB$!#ib$!#i&$!#hS$!#h3$2JQ2IQ2PQ2NQ2RQ2SQ!#c;,2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ!#`K&Q2jQ2lQ2nQ2pQ2qQ2tQ2vQ2zQ2|Q30Q32Q35Q37Q38Q3:Q3;Q!#ZY$!#ZO$3>Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ!#X$13IQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ!#U6>Q!#U+3Q!#U#&!#808!#PJ%Y!#P/&!#Sa'jQ3oO3S4mO3!#Pi,!#R''!#Qp'c!#Sj3eO3!#Q7,sO3S4n!#Q&/!#Qi+Y!sc4rO3S4oQ!tE;!#SJ'qO1S4pO2S4q!ta4!u:+eQ!tH,!tJ,!#RP5!#P%0zf2!s1'|!#Ov-!#QI$~O4Q!#Og%!#Ht~!#o&'2S4rQ4;Q!#M/e!#LU'!#GJ;!#MQ@Q4YQ4M!tU&Q4L!tZH!#JNBQ!#JIQ!#J-Hr!#J-D!sl@W!ub$!sl'Q!#HyI!#H?D!#Gja\!te2!yeH^!s[0!#G;0Q4_Q4apB212!#:7$!#:L$!#EI$!#EA$!#E9$!#E1$8!#ES$!#EK$!#EC$!#E;$!#E3$!#3p>!#DE&!#A%%7O2f9!#DE+eQ2eQ4f!sF&4gf4O2Q!#CW%4iQ4jQ!#C6$4lf8!#C'~!#C'$f0Q2gQ2ff!#YE$!#BzA@!vQ$?!s+$!s2%A!s+$B!s+$C!s+$!#;g$E!s+$F!s+$!#<4$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#;j$Q!s+$!#<Q$S!s+$T!s+$U!s+$V!s+$!#<`$X!s+$Y!s+$!#>l$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!y#%b!s+$!#>[$d!s+$e!s+$!#LW$g!s+$!#Ec$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#?u$!#Cj$rO4!#>&~!#>&lmQ1SQ1Tf1!x|$!#JJ%s!s3&1Q1CQ4s!#v=2!sW$3!sW,!#Lu/!{\&!#wa'4O3!#?5,u!#uH%!#r0'f5!#v6/!#tp$O2Q2~!#ML+Q2{!s?&!|u/Q34!#ug$34!#NF031!#ti%Q!#uQ1!#Ly&t!uR%4t!#nk/Q36!#u3&!#r$+<!#nd,Q39!#tb%!sG-=f9!sF+1T!#tr%!~u$Bf:!s3+2uQ1S!w&/!#u$,S!#{J%S4u!#u2/4u!v&'1B!s3,!v2-!s;'!v30!wf$!#zY&4v!s-&w!vH%4w!vH3Q!sI&!vI2Q1S!#z9&4x!s-&y!vT&y!vT3Q!sI&!#xu-Q1S!#z+&4z!um&!vg/Q!s<'!#xv,Q1S!#yj&4{!sD%4{!v{-Q!s<'!sT%4l!s4+!#ER~!#ER<g02D7fHfAO2Q2e!{5&HfAO3S4|Q2wQ4|!#@r$}eQ4}!#W5A1!#F11f!#EpQfO3Q3g!#D>1S4~!#Ee<!#tP,4pO1S50O1S51O2!#Fb+!t5+eQ!#s4&!sp$e!tk-m!s+$nQ3t!s^,!#FR31tQ51O1S52O1O2!sD'gQ3s!u$2O2S53!#rT3!t2+!sv$52!tr/fQ4o!sg+S54!sc&!s/+!up+4oQ3o!u7&!tl-50O2Q4q!#Hb/t!sP&!ta+5!s|'!s/+!ts'!w$+!sJA!#Hg,!s$7!#H{8!s+%xf9!#r=58O2f9!#r-,9!#IB/9!so7{!sW05!s2-!#tJ?!s@%!tS89!tSU}!sW;!#t@0!#KOEQ!#E:U!#3p$PO2S56Q4;!#KU,!#rT$7O!zd$7!}n$58!#fC&59Q!#tr8Q59O6!#GcE!#MKaA!#o1<GQ!t|%O3Q4F!#o3,!#M^~!#M^CO!vW+:!sVBO!#s,~!#s,7!v^$56!#jm$5;!vx658O3Q4O!vk~!vk,!#qTBE!v>~!v>9M!v076O3Q4E!v0f!ySE5;!#Oh3!sr\!vW+!sr+5:!#P$$!t%B!#x0f<O6!w1H!#x,[=!t/JW!yT,!#U=~!#U=+!#uIJO!#w'/!#Tk0!#Tsli2s4__x!s@%si2t4__x!sH%t!#U7/B!#s<E!s%%!#Ct'4f7O3S5<Q5<Q!#sO&O2!#rh+3!#rh+:O2S5=f4!#I9-!#V2,3O2Q2f!#I/%!#sY3Q1S!#KA&!sw+;O2!st5f>Q2ff;!sl9f;Q1aQ5=f<!s]-!#JU%S!#Kt%!#OR,!#W42!#th%!$P/%f<f8!$IT%fB!s9'Q1Ef:Q1XO2!$IN$!#t_%;O2!tP,CO3S5>!#t\%;O2Q5>!t4/!s+\!#XZNs!s+$t!#Xf-!s+$!#tk2IO2f<fCfIfTfJQ1Uf;!#Xs$1fAfGfHfNfOfRfUfmfnfpO!#XE$?i2u3H2!#mo$u!s+$!#Y0%i2v2!#p2%vi2w2q!s2%wi2x3H2!#mK$xi2y3H1!#r<$yi2z3H1!#qg$zi2{3H1!#qe${i2|3H1!#qc$|!s+$!#Z1~!#Z1Qi2}!#t2%!uX%}!s+$!#ZB~!#ZB[Mei2~1!v6%~i302Y3pB0130i312Y2!s2$1i322Y1!s2$2f1f0O2n200100001012!s/$0!$WB$~!sF?212~o").
Qed.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Lemma atop0 : atop model0 = usp - 8388608.
  Proof. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma hid0_eq : forall a : word, hid0 a = (argH0 E0 a || negb (APS.in_hull A (bv_unsigned a) || (usp - 8388608 <=? bv_unsigned a)))%bool.
  Proof.
    intros a. unfold hid0, hid, vis. rewrite atop0. destruct model0_facts as (_&_&_&_&Hm&Hn&Hl&_). rewrite Hm. cbn [in_ivs existsb andb].
    rewrite orb_false_r. reflexivity.
  Qed.

  Lemma Mr0_visible : forall a : word, usp - 8388608 <= bv_unsigned a -> argH0 E0 a = false -> Mr0 a = FULL0 a.
  Proof.
    intros a Hc Ha. unfold Mr0, Mr, mrestrict. fold hid0. rewrite hid0_eq, Ha.
    replace (usp - 8388608 <=? bv_unsigned a) with true by (symmetry; apply Z.leb_le; exact Hc). rewrite orb_true_r. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma FULL0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> FULL0 a = Some (Z_to_bv 8 0).
  Proof.
    generalize (eq_refl Mr0); intros _.   (* [comment removed for export] *)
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
  Proof.
    generalize (eq_refl Mr0); intros _.   (* [comment removed for export] *)
    intros a Ha. unfold FULL0, wrap_mem.
    pose proof (stack_window_lo_ge_sp inp sp brk0 mbase rdraw Hlau) as HW.
    assert (Hs : stack_to_mem sp bsb a = None).
    { unfold stack_to_mem. replace (Z.leb (bv_unsigned sp) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; unfold usp in Ha; lia). reflexivity. }
    fold bsb. rewrite Hs. unfold stack_max_size, usp in *.
    replace (Z.leb (stack_window_lo (in_kernel inp) mbase rdraw) (bv_unsigned a)) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma rdn_Mr0_stack : forall (a : word) n,
    usp <= bv_unsigned a -> bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
    (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat n -> argH0 E0 x = false) ->
    rdn segs Mr0 a n = rdn segs (stack_to_mem sp bsb) a n.
  Proof.
    intros a n Ha Hn Hvis. pose proof usp_lo. unfold bsb.
    rewrite <- (rdn_wrap_stack_above segs inp mbase ph entryw sp rdraw a n) by (unfold usp in *; lia).
    apply rdn_ext; [exact Hn|]. intros x Hx. apply Mr0_visible; [pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply Hvis; exact Hx].
  Qed.

  Lemma split_u : forall E e b k, split_lit e = (b, k) -> 0 <= k -> k <= uE E e ->
    bv_unsigned (edenot E b) + k = uE E e.
  Proof.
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
  Proof. intros. unfold adenot, v_addi. cbn [a_base a_off]. apply bv_eq. rewrite !Z_to_bv_unsigned. reflexivity. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma argH0_range : forall a : word, argH0 E0 a = true ->
    usp + 8 * argc + 16 <= bv_unsigned a < usp + 8 * argc + 8 * envc + 24
    \/ STR0 <= bv_unsigned a < utop.
  Proof.
    intros a H. unfold argH0 in H.
    apply orb_prop in H as [H|H]; apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; [left|right]; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma not_argH0 : forall a : word,
    (bv_unsigned a < usp + 8 * argc + 16 \/ (usp + 8 * argc + 8 * envc + 24 <= bv_unsigned a < STR0)
     \/ utop <= bv_unsigned a) -> argH0 E0 a = false.
  Proof.
    generalize (eq_refl Mr0); intros _.   (* [comment removed for export] *)
    intros a H. destruct (argH0 E0 a) eqn:Ha; [|reflexivity]. apply argH0_range in Ha.
    pose proof len_av. pose proof len_ev. pose proof chead_eq. pose proof pad_range.
    pose proof gap_range. pose proof str0_hi. pose proof lstr_lo. pose proof RZ_range. unfold STR0 in *. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma kword_stack : forall b k v (w : word),
    bv_unsigned (edenot E0 b) + k = bv_unsigned w ->
    usp <= bv_unsigned w -> bv_unsigned w + 8 <= usp + Z.of_nat (length bsb) ->
    (forall x : word, bv_unsigned w <= bv_unsigned x < bv_unsigned w + 8 -> argH0 E0 x = false) ->
    rdn segs (stack_to_mem sp bsb) w 8%nat = Some (word_le8 (edenot E0 v)) ->
    kentry_ok segs E0 Mr0 (KWord (SA b k) 8 v).
  Proof.
    intros b k v w Hw Hlo Hhi Hvis Hrd. pose proof usp_fit. pose proof usp_lo. pose proof (u64_range w).
    cbn [kentry_ok]. split; [lia|].
    assert (Hfl : flat E0 (SA b k) (Z.of_nat 8)) by (unfold flat, estart; cbn [a_base a_off]; change (Z.of_nat 8) with 8; lia).
    split; [exact Hfl|].
    rewrite adenot_SA. cbn [a_base a_off]. rewrite Hw, Z_to_bv_bv_unsigned.
    rewrite rdn_Mr0_stack; [| lia | change (Z.of_nat 8) with 8; lia | exact Hvis].
    rewrite Hrd. rewrite n_to_le_8_spec. reflexivity.
  Qed.

  Lemma spb_eq : split_lit e_sp0 = (e_sp0, 0).
  Proof. reflexivity. Qed.

  Let AUXW := auxv_words la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn).

  (* [comment removed for export] *)
  Lemma auxv_word_ok : forall (j : nat) v,
    (j < 2 * auxv_count rseq)%nat ->
    nth j AUXW (Z_to_bv 64 0) = edenot E0 v ->
    kentry_ok segs E0 Mr0 (KWord (SA (fst e_auxb) (snd e_auxb + 8 * Z.of_nat j)) 8 v).
  Proof.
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

  (* a worker : a key-only auxv fact *)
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
  Proof.
    intros i ty v Hi H1 H2. unfold auxw.
    constructor; [|constructor; [|constructor]].
    - replace (snd e_auxb + 16 * i) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i))) by lia. apply auxv_word_ok; [lia|]. rewrite H1. reflexivity.
    - replace (snd e_auxb + 16 * i + 8) with (snd e_auxb + 8 * Z.of_nat (Z.to_nat (2 * i + 1))) by lia. apply auxv_word_ok; [lia|]. exact H2.
  Qed.

  Lemma kr_ok : forall e lo hi, lo <= uE E0 e <= hi -> kentry_ok segs E0 Mr0 (KRange e lo hi).
  Proof. intros e lo hi H. cbn [kentry_ok]. unfold uE in H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma Mr0_below : forall a : word, usp - 6144513 <= bv_unsigned a < usp -> Mr0 a = Some (Z_to_bv 8 0).
  Proof.
    intros a Ha. pose proof usp_lo. pose proof len_av.
    rewrite Mr0_visible; [apply FULL0_below; exact Ha | pose proof ceil_le_sp; unfold usp, stack_max_size in *; lia | apply not_argH0; lia].
  Qed.

  Lemma stack_window_ok :
    kentry_ok segs E0 Mr0 (KWr (SA e_sp0 (-6144513)) (ELit 6144513))
    /\ kentry_ok segs E0 Mr0 (KZero (SA e_sp0 (-6144513)) (ELit 6144513)).
  Proof.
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
  Proof.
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

  (* [comment removed for export] *)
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
  Proof.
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

  (* [comment removed for export] *)
  Lemma argv1_word_ok : kentry_ok segs E0 Mr0 (kw_argv1 (e_argv1w RZ)).
  Proof.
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

  (* [comment removed for export] *)
  Lemma atrandom_ok : kentry_ok segs E0 Mr0 (KBlob (SA (fst (e_atrb RZ)) (snd (e_atrb RZ))) (ELit 16) K_RND).
  Proof.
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
  Proof.
    pose proof usp_lo. pose proof (if_hull _ _ _ IMG) as (H1 & H2 & H3 & H4). cbn [kentry_ok]. split; [lia|]. split; [lia|]. intros i Hi.
    unfold Mr0, Mr, mrestrict. destruct (hid A argH0 E0 cs0 model0 (Z_to_bv 64 i)); [reflexivity|].
    apply FULL0_low. rewrite u64_lit; lia.
  Qed.

  Lemma rw_window_ok : kentry_ok segs E0 Mr0 (KWr (SA (ELit 0) (rw_lo A)) (ELit (rw_len A))).
  Proof.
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
  Proof.
    pose proof usp_lo. pose proof usp_fit. pose proof chead_eq. pose proof gap_range.
    pose proof len_av. pose proof len_ev. pose proof bsb_ge. pose proof RZ_range.
    destruct (at_random_off segs Sv48 inp mbase ph entryw sp brk0 rdraw Hlaunch Hlau Hhi') as [off (Hp & Hoff & _ & _)].
    rewrite inp_argv, inp_envp, inp_rseq in Hp, Hoff.
    apply bv_eq. rewrite Hp, word_add_nat, u64_lit by (unfold CHEAD, usp in *; lia).
    pose proof u_e_atrandom as U. unfold uE in U. rewrite U. unfold CHEAD, usp. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma auxv_null_ok : know_ok segs E0 Mr0 (auxw (26 + 2 * RZ) 0 (ELit 0)).
  Proof.
    pose proof auxv_count_RZ. pose proof RZ_range.
    destruct (auxv_words_null la ph entryw uid gid hw
                (at_random_ptr sp rseq argv envp) (at_execfn_ptr top execfn)) as [N1 N2].
    apply auxw_ok; [lia | exact N1 | rewrite edenot_lit; exact N2].
  Qed.

  Lemma init_kn_with_ok : forall atr, kentry_ok segs E0 Mr0 atr -> know_ok segs E0 Mr0 (init_kn_with RZ atr A).
  Proof.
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
      apply Forall_cons; [apply kr_ok; rewrite uE0_sp; lia|].   (* [comment removed for export] *)
      apply Forall_cons; [apply kr_ok; unfold eaddz, uE; rewrite mkAlu_denot, edenot_lit, u_add64, u64_lit by lia;
                          pose proof u_e_atrandom as U; unfold uE in U; rewrite U; rewrite Z.mod_small by lia; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_atr8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_sp0; lia|].
      apply Forall_cons; [apply kr_ok; rewrite u_e_pd; lia|].   (* [comment removed for export] *)
      apply Forall_cons; [apply kr_ok; rewrite u_sp8; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U3; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U4; lia|].
      apply Forall_cons; [apply kr_ok; rewrite U5; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_L1; pose proof L1_range; lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_uid; unfold valid_id in Huid; pose proof (u64_range uid); lia|].
      apply Forall_cons; [apply kr_ok; rewrite uE0_hw; pose proof hw_range; lia|].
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
    (* [comment removed for export] *)
    10: exact auxv_null_ok.
    (* [comment removed for export] *)
    9: apply auxw_ok;
         [ lia
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           reflexivity
         | unfold AUXW, auxv_words, auxv_entries;
           cbn [flat_map fst snd app nth Z.to_nat Z.mul Pos.to_nat Pos.mul Z.add Pos.add Pos.iter_op Nat.add Nat.mul];
           exact atr_ptr_eq ].
    (* [comment removed for export] *)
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
    (* a worker : the rest of the auxv (auxv_more) *)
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
  Proof. exact (init_kn_with_ok _ atrandom_ok). Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma init_regs_nth : forall n, nth n init_regs (ELit 0) = if Nat.eqb n 2 then e_sp0 else ELit 0.
  Proof.
    intros n. unfold init_regs.
    do 32 (destruct n as [|n]; [reflexivity|]). cbn. destruct n; reflexivity.
  Qed.

  Lemma init_regs_ok : regs_ok E0 init_regs R0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&7zp%1p%2p%3p%4p%5p%6p%7p%8p'2g00B[S10g00[[S11g00AaS12g002^S13Q!s%1g003hS14O1O1O1S15!s,%6!s,%7O1S18g02C1Q11Q12Q!sG'9O1pB1000S1:p,3Mr0!s+%O3!sO%g003CS1;!t4$!t++<O1S1=g02D]S1>Q1<f0g02EJS1?Q1<g00;>S1@g02EmS1AO3S1BO3S1Cg00_aS1Dg00dIS1EQ1Df0O2S1FQ10Q1DQ!ss%1Q1BO3f!tS$D!s@03!s@-0Q!uI$FIS1Gg02H1S1Hf4O2S1Ig01SdS1Jg00EGS1KQ1Dg02IaS1Lf1g01b<S1MQ1@O1g00j3S1NQ1Lg02KQS1Of4O1g02M?S1PQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!tv02!tv$S1Qg01A;S1RO3g02O4S1SQ11f0O1Q11f1!tN$8oS1T!sd$1f2O1f1!uU&g00C5S1Ug00A7S1Vf3f2O2Q!s/$1O2O3S1W!x&%!sc$UQ1Vf2f1!sI%2f!tr$!s}&3O1!sA$3!xZ'XQ1W!sB&4O1!t$$!sB&g02ORf2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1YQ!ua3Q1X!vJ$1!s+$2!s+$3S1Zf0Q1<f4Q1BQ1EQ1Ug02P6g02AXQ1VQ17p,5mbaseO2S1[g024O!s>'2spO2S1\g02Q6O2S1]O2S1^O1S1_O2!v4%p,4VTOPQ1_O3S1`eS1aQ1`!t8'06AS1bQ1bp,3uspp,5CHEADO2p,1WO2S1c!sn-STR0Q1cO3S1deS1eQ1d!sn+Z;S1fg00dcp,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1gO1S1h!t2,1WQ1hO3S1ieS1jQ1i!t/%Q!t&$ee!sp;3S1kO1S1l!t|-LSTRQ1lO3S1meS1nQ1m!ss/fm!tw+!sz/O3S1oO1S1p!sq,!v2%Q1!sC$qeS1rQ1q!sr/h1S1sg00hT!ss22S1tg00iTS1uQ1ug00Y\S1v!#3K$wO2S1xO1S1y!uw-GQ1yO3S1zeS1{Q1z!t6/Z[S1|Q19Q1Ng00[;S1}Q19O1S1~Q1uQ1vO1!tO&g00jOS20!sE%21O4O2S22O1S23!t;,2L1Q23O3S24eS25Q24!t<+Q!t7'Q1~Q1v!s}&Q!sp'6O1S27!sp/0Q27O3S28eS29Q28!sp1~!v0,2:O1S2;!wp-envcQ2;O3S2<eS2=Q2<!sd5argvO2S2>O1S2?!sd-argcQ2?O3S2@eS2AQ2@!sd'!|4%3to!tF$B!s[-utopQ2BO3S2CeS2DQ2C!s['\!sM,3uspQ1\O3S2EeS2FQ2E!{W+joS2G!yY&O1!v$-RZQ!s?/3S2HeS2IQ2Hg00o2S2J!xD$!x]'g00LdS2K!ub$tO1S2Lg002@S2M!#9j+S2NO2S2OO3S2Pg00mLS2Q!t|$U!sp%O1Q1Uf0i241xpB0124!s>-!u#%oY!s9%!#50$O1i251y!sR$5!sX%p,1G!z?%E!tj&O2Q1y!t#$!sz&2OO1g0107S2Rg00n1S2S!tU'!wt%f!sU/!s`/S!xA+f0O1O2!sI'xQ2Og010\Q2S!s%&!sw,s!sz'fQ2Kg011BQ1tQ2L!sr&2LO2Q1wQ2N!s7'!vE$TOBO<O<f7O4S2UQ2Pg011eS2VQ!{h%Wg001dS2XQ1@Q23O2S2Yg012JS2Zp,3apcO1Q!sD$g012m!s9'O2S2[Q2VQ1gO1S2\!sI%Q1hO2S2]Q2VQ!{}%^!s?&27O2S2_!sX$kO1S2`!sX'lO2S2a!s?$oO1S2b!s?'!zf$c!sq$!{N$d!sq'?O2S2e!s?$!|M$f!s?';O2S2g!sq$!yS$h!s?'LO2S2ig02B5Q1[Q1]O2S2jg02BWQ1Tg00B?S2k!sA'!y1%Q1^Q1[O3O2Q1T!so$]Q1[!sD0]O3O2O2S2l!s5$Ug0153Q2LQ2Nf2O3S2m!tO'NO2!s1'OO2!#<g%2n!zN'1J6g015dS2og01JVg01KB!s@%LT!s-%M=!s-&^!{m%2g01KkS2p!sj$!#5F$O2O3Q!s8&vO2O3g01O!tI$0Q2oO1O3Q1}!s0$g01P:S2q!sz%6PS2rQ1Uf2O2f!sB$XS2s!|@$O4g016nS2t!s5$g017LS2ug0180S2v!s;'8[S2wg019:S2xQ2xg019ZS2yg02R3Q!sN&Q2wQ!sD':^S2z!s?62RWS2{g01;BS2|!tm%=7S2}!uK$4!um$QZS2~Q!s9&!~t&2O4S30g01=ZS31O7g02S7!t-4Q2{O5O6g01>^S32Q2xO1Q!tV6Q2yQ30Q31O7O8g01?g!sI,yO2S33g01@If0f2!|{$DQ1R!y0&Dg01A[f0!#B}$RO3dg01BG!tz$@f1O3O4S34i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#B9$9i2:4__x!#3<$:!~}'!tJ%2S[f0!#C~$R!#Cx%Uf1!#CX+pB1129!s+$:f0Q1VQ1<Q1BO2!s1%fOO2fLO3i2;7__arith!tP$;i2<6__sat9!s6$<i2=2z8!s2$=i2>2H!s2%>i2?5cstr7!s5$?i2@!s5$6!s5$@i2A!s5$5!s5$Ai2B!s5$4!s5$Bi2C!s5$3!s5$Ci2D!s5$2!s5$Di2E!s5$1!s5$Ei2F!s5$0!s5$Fi2G4cstr!s4$Gi2H6heq_G!sD%Hi2I!s6$RZ!s6$Ii2J7heq_us!w6%Ji2K8!s7$to!s8%Ki2L!s8$argc!s8$Li2M!s8$env!s8%Mi2N!s}$L!t5%Ni2O!s6%!tr%Oi2P5!tU$!s5$Pi2Q9heq_CHEAD!s9$Qi2R!sz$LSTR!s8$Ri2S!sZ$W!s5$Si2T!sG$STR!t3%Ti2U!s8$VTOP!s8$UO4i2V1H!s3$V!xa$=f3Q1?!xI$@Q1Ag02T8S35!s7%O2dO3!~z$BfS36Q1=Q1B!s+$!#Kz$C!yQ,8Q1GQ1H!yf%JQ1K!#Lq'2S37!yj$120i2W1r!zK$W!sj'>!ym%Q1BO3!su&EQ18Q37!#;3%0f4!zf$!y>%V!s:%!sd'Qg00aES38O3Q36Q1L!s<$Lg02T[S39Q1Of3O1Q1w!~m$Y9S3:!tg'!#NX0!sa$!u>%I!u7%!#Lx$i2X1e!tB$Xg02U;f3O1g00d1S3;!t++u!s%|wO1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2Q!v{%4!v{&!w=$!#T<&!sA%5!sA&!#T>0!sB%7!sB0!yU-8O2S3Z!yX'DQ1Lf1Q!wz;!wf%Y2H!#O{$Y!#SS'!t3%6!t3&S3[!yo%!#A]%T!sL+f1f0O2S3\!{-+2S!#RO$S3]!#<i%3^!s>&1f0O3S3_!sd,2f!{D$`!sd$S3a!#S\%3a!sX&3f2O3S3b!#S$'W5!t@%f1!#R~8Z1m!z%$Z!#Rl$!u#&3^!uU$Z!#RX$f0Q1Of8!uR$!tx%c!t=%!s=,O3S3d!{u$8p,2sp!v}$!w'-:!w?%i2[1b!t8$[g02<VS3eQ1=g00^KS3f!}M$fQ1Of9O1!}}%g!~Y'=f0!#3;%2NQ1AO3S3hO3!~6&36!t[$w!s+$0Q1=Q!ss'!#F@$S3iQ!sU+3Q1YQ!#Tz%!sN+!{]$O2S3jQ3h!#K[,<Q3hO2O2O4!#4o&!tk$f0O6f9g02WXS3k!t}$6!tu&9!tu/Q!#5,$2N!#5,%!v@$=!t1$!#5$,38O3S3lQ!~=%1O1Q!{U$!w%+2!w%&!vp03O2!#VU$!#5>$Yi2\3Hlt!s3$\!#5Q$!#5L53h!#5L$!#4l$;Q1OQ3hO1S3m!tB/3m!t>&E!x>'!#5o%Y!s+$\!#5{%:f0f7f6f1O9!v<'!|S$3:O2g02YVO!#<H$Y!#6E,Y!{2'[Q!#6@'8!wM$7Q1@O2S3n!yR,3Zf0!w|&[!|Y4\!sg$g00][S3oQ3]!#aV'3pQ3oQ3_O!}S+`!w&&q!|>'q!sH$b!sY'g02[P!|7?!tR$!#N<%!|2'p!w+$5!s+$4Q3c!sy$dO1Q!{;$Q!zz,!wy'!~W$rQ3n!zw/!yI%=Q3l!s:%f6Q3gQ!yk0!x'+g!x'-1Of:O1!v4'!sL/i!xQ0f!yd&3o!xK%f2!xJ$!v:&!ti&!|>,3O1O2O2!ts&1!x'$!yh,f0!t91!|L+v!|L%s!yt2v!tJ1Q1v!tK'3e!sm$R!s+$Dp-0f0g0143g01SGS3tn0112[!#6u&!#;T$!|_$8f2O6Q3tg02\4S3u!u='?!yX%g02\S!yc'O3S3vQ3vO3f0O2!#?i,!um+s!ua&d!{E5!vv4!uc+uf0!#4N$!ud,S3w!ug$u!}u+S3x!un-u!}{+O1S3y!yV$wQ3xQ3y!wN8Q1u!wQ$!wS@3!tn;!wV%!wX$z!wX2!sB%!w]3!s<&!y/'!#AD$vO2S3{!tm1z!vNX!vQ+S3|!vV3}!te'!vY$O1S3~!v^%40!to1!va$O1S4!vf+42!vf$}Q40Q42!vf;!vi+S43!vnPj!vY2w!tf&4!tf-w!#;B$45O1S46Q!zM,!tT%j!t;&Q!#fI%!#e_$!#d\$!#cm$!#c#${Q1zQ!#`e$!#_y$!#_A$!#^a$!#^2$!#]j$2IQ2HQ2UQ2PQ2JQ46!tZ&1UQ2NQ2NO3S47O1S48g02]FS49Q45Q47Q2QQ!#ZN%0Q2SO1!v:$!#\f%2SQ2Sg02]!sq'1f!#i|$!#<,$3Q3_g02^L!#5w$!#4k%!#5c%S4:!#Zv%2T!s/+O<O3f>O4Q48!tt$4Q2k!s@$MQ16O1S4;O2S4<!tc,3;Q1fQ2kg00nPS4=!sy,3YQ4;!#=#%!s]%>O<f@O4Q4<Q2WQ2YQ!#[Q-[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ2jQ!#Xj&Q2mQ2np-0!#W3&!#W1&Q!#Vh%Q!#Va%Q2u!#T>6g01Q6S4?!#TZ7!#Tq9!#V?&;mS4@Q!#^Q&4AQ2~Q4AO4!#U7$6Q!#U`%g01>:S4B!sr7f2O6O8Q33Q3!#@6$!#<f$!#L,$8i2]4__p!#TN$]p-0Q47Q3t!#;@$f1!#T%,]f0Q3tf>!#6&%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#PK$E!s+$F!s+$Gi2^4Hlt!#P2$^i2_2H!s2%_!s+$!#P'$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#Ph$Q!s+$!#QO$S!s+$T!s+$U!#@:6!#4K>3|O1S4C!#4G14D!#4G%3~O1S4E!~[&F!#4C/41O1S4G!#4?'HQ2SQ4DQ4FQ4H!#4?;4!sR$I!#8'W3<O1O2S4J!#4K03<!#7y13<!#<X'!#7i04J!#7iX4CO1S4K!vD3L!vD&4EO1S4M!vD&N!vD1GO1S4O!vD+P!vD$LQ4NQ4P!vD=IO1S4Q!vDY=!vD%R!vD2=!vD3=!vD;R!vDZKO1S4S!vD3T!vD'MO1S4U!vD&V!vD1OO1S4W!vD+X!vD$TQ4VQ4X!vD=QO1S4Y!vDY>!vD%Z!vD2>!vD3>!vD;Z!vDZSO1S4[!vD3\!vD'UO1S4]!vD&^!vD1WO1S4_!vD+`!vD$\Q4^Q4`!vD=YO1S4a!vDY?!vD%b!vD2?!vD3?!vD;b!vDZ[O1S4c!vD3d!vD']O1S4e!vD&f!vD1_O1S4g!vD+h!vD$dQ4fQ4h!vD=aO1S4i!vDY!#_^$4!#Ak13@!vD3@!vD;j!vDZcO1S4k!vD3l!vD'eO1S4!#R<$S4n!vD1gO1S4o!vD+p!vD$lQ4nQ4p!vD=iO1S4q!vDYA!vD%r!vD2A!vD3A!vD;r!vDZkO1S4s!vD3t!vD'mO1S4u!vD&v!vD1oO1S4w!vD+x!vD$tQ4vQ4x!vD=qO1S4y!vDYB!vD%!#L&13B!vD3B!vD;!#KmY4sO1S4{!vD3|!vD'uO1S4}!vD&~!vD1wO1S50!vD'51!vD$|Q4~Q51!vD=yO1S52!vDYC!vD$53!vD2C!vD3C!vD:53!vDZ{O1S54!vD255!vD'}O1S56!vD%57!vD050O1S58!vD+9Q2SQ55Q57Q59!vD<52O1S5:!vDYD!vD%;!vD2D!vD3D!vD;;!vDY54O1S5<!vD3=!vD&56O1S5!#<X$S5?!vD18O1S5!#6#&S5A!vD$=Q5?Q5A!vD=:O1S5B!vDYE!vD%C!vD2E!vD3E!vD;C!vDZ<O1S5D!vD3E!vD'>O1S5F!vD&G!vD1@O1S5H!vD+I!vD$EQ5GQ5I!vD=BO1S5J!vDYF!vD%K!vD2F!vD3F!vD;K!vDZDO1S5L!vD3M!vD'FO1S5N!vD&O!vD1HO1S5P!vD+Q!vD$MQ5OQ5Q!vD=JO1S5R!vDYG!vD%S!vD2G!vD3G!vD;S!vDZLO1S5T!vD3U!vD'NO1S5V!vD&W!vD1PO1S5X!vD+Y!vD$UQ5WQ5Y!vD=RO1S5Z!vDYH!vD%[!vD2H!vD3H!vD;[!vDZTO1S5\!vD3]!vD'VO1S5^!vD&_!vD1XO1S5`!vD+a!vD$]Q5_Q5a!vD=ZO1S5b!vDYI!vD%c!vD2I!vD3I!vD;c!vDZ\O1S5d!vD3e!vD'^O1S5f!vD&g!vD1`O1S5h!vD+i!vD$eQ5gQ5i!vD=bO1S5j!vDYJ!vD%k!vD2J!vD3J!vD;k!vDZdO1S5l!vD3m!vD'fO1S5n!vD&o!vD1hO1S5p!vD+q!vD$mQ5oQ5q!vD=jO1S5r!vDYK!vD%!#nb13K!vD3K!vD;!#mCXQ5lO1S5t!vD3u!vD'nO1S5!#p8$S5w!vD1pO1S5x!vD+y!vD$uQ5wQ5!#mO;Q5rO1S5z!vDYL!vD%{!vD2L!vD3L!vD;{!vDZtO1S5!#m525!#m5&5vO1S5!#m1%6!#m105xO1S6!#m,'62!vD$}Q60Q6!#m,<5zO1S63!vDYM!vD$64!vD2M!vD3M!vD:64!vDZ|O1S65!vD266!vD'~O1S67!vD&8!vD061O1S69!vD+:Q2SQ66Q68Q6:!vD<6!sR$;!vDYN!vD%<!vD2N!vD3N!vD;<!vDY65O1S6=!vD3>!vD&67O1S6!#Z^$S6@!vD19O1S6!#T,&S6B!vD$>Q6@Q6B!vD=;O1S6C!vDYO!vD%D!vD2O!vD3O!vD;D!vDZ=O1S6E!vD3F!vD'?O1S6!#C<$S6H!vD1AO1S6!#<c&S6J!vD$FQ6HQ6J!vD=CO1S6K!vDYP!vD%L!vD2P!vD3P!vD;L!vDZEO1S6M!vD3N!vD'GO1S6!wr%S6P!vD1IO1S6Q!vD+R!vD$NQ6PQ6R!vD=KO1S6S!vDYQ!vD%T!vD2Q!vD3Q!vD;T!vDZMO1S6U!vD3V!vD'OO1S6W!vD&X!vD1QO1S6Y!vD+Z!vD$VQ6XQ6Z!vD=SO1S6[!vDYR!vD%\!vD2R!vD3R!vD;\!vDZUO1S6]!vD3^!vD'WO1S6_!vD&`!vD1YO1S6a!vD+b!vD$^Q6`Q6b!vD=[O1S6c!vDY!zA$S6d!vD2S!vD3S!vD;d!vDZ]O1S6e!vD3f!vD'_O1S6g!vD&h!vD1aO1S6i!vD+j!vD$fQ6hQ6j!vD=cO1S6k!vDYT!vD%l!vD2T!vD3T!vD;l!vDZeO1S6m!vD3n!vD'gO1S6o!vD&p!vD1iO1S6q!vD+r!vD$nQ6pQ6r!vD=kO1S6s!vDY!~x$S6t!vD2U!vD3U!vD;t!vDZmO1S6u!vD3v!vD'oO1S6!$1O%6!$6o/Q6qO1S6y!vD+z!vD$vQ6xQ6z!vD=sO1S6{!vDYV!vD%|!vD2V!vD3V!vD;|!vDZuO1S6}!vD3~!vD'wO1S70!vD%71!vD1yO1S7!$>R&S73!vD$~Q71Q73!vD={O1S74!vDYW!vD$75!vD2W!vD3W!vD:75!vDZ}O1S76!vD277!vD&70O1S78!vD&9!vD072O1S7:!vD+;Q2SQ77Q79Q7;!vD<74O1S7<!vDYX!vD%=!vD2X!vD3X!vD;=!vDY!v?$!vA0!v>'8O!$>v57:!$>v+!$;D2!s|/<!$@[/!$;Vz!th/!s%~ufAO1O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\!wW$S7]O!~J'1UQ1b!s%~1bQ1ffAO1Q2M!$ii%!s0~!s0~!s0~!s0JN!#3h$^Q49Q7]!x''UQ1bf0!sN,!}~$4S7_Q!s%~_!xC&O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80!vS$!$F`?4:Q7\Q80Q2RQ!$zX/u!sL$fQ7_g02^oS81Q7[Q7~!sO>Q81Q7ZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJCDQ7g!sJCCQ7f!sJCBQ7e!sJCAQ7d!sJC@Q7c!sJC?Q7b!sJC>Q7a!sJB!#>T$Q7`!sNAfA!#;q&!%04'AO1O2O<!s$a!$T'47^Q2J!#CC%!s%~ufBO1O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8!#b?%2k!#@`T!s%SffB!#A8~!#A8~!#A8~!#A8Q4;O2S8Q!$[c4Q4=Q8PQ!#@UU!s%P!x5%O1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1!#48A8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:hB8EQ8!#:hB8DQ8!#:hB8CQ8!#:hB8BQ8!#:hB8AQ8!#:hB8@Q8!#:hB8?Q8!#:dAQ8>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJC8Q8Y!sJC7Q8X!sJC6Q8W!sJC5Q8V!sJC4Q8U!sJC3Q8T!sJC2Q8S!sJB!#=a$Q8R!sNAfB!#;1&!#@P'!$EL$<!s$a!$lZ%!$lO'8Q!$lOPVfIO!%ID%Q1ffI!#9N$!$leH1U!$lh4q!s<$!s+%!$lt$f1!s6ErQ1Uf1O2O4O4O4f!$mX'O4!$mZA!$m>?Q!$m9$1@O2g01<P!%DO,;!s%'4O1!s$&2S8q!$mW%!$mU&!tCWg01RAS8rQ1UQ!s+~!s+~!s+$q!v[&!#?I'S8sO3Q!s'~!s'bS8tg01?@!u-&4;O2!x<J!$t0UQ8t!$sx9Q!$ss93O6O8O8!$sw<pB0129!s+$]!|k'XQ1@f0O!#HW~!#HW&f!#HR~!#HR~!#HR~!#HRT!#g^~!#g^+f!v'~!v'j!s0~!s0iNO3!$}f+4!$}f'!s+/!%Ru&!$}x$Q1ffQO1f7f>f?O!%Qf$;i2`7__sat1!$}2$`i2a2z!%=0$ai2b2H!s2%bi2c5cstr!%Rs$!%P<$!$~QS!s+$^!s+$!$~C~!$~C/!s+$3f0O1n0112301020111123!%re&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%i%$212!s+%0f9!%Np'!s7$!%RP%Q37g01m0Q1K!%KV$6!t8%!sz$!%LK$101f0O1!s\-[!s+$\Q1NQ1L!%`~'!&1V,g02_S!s?&!t@%0120!sz&1!sz2!#>J$[!$1O%3r!%TQ$g02aNQ1Pf0O2O2O3!%bM$Wg02c>!t{$PQ1HO3ei2d2_H!sC$!&+o$!&68%O2O1o").
Qed.

  (* [comment removed for export] *)
  Let pdu := usp - usp mod 4096.
  Lemma u_stkwin : uE E0 (eaddz e_pd STK_OFF) = pdu - 8388608.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof u_e_pd as U.
    unfold eaddz, uE in *. rewrite mkAlu_denot, edenot_lit, u_add64, U. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    change (bv_modulus 64) with (2^64)%Z. unfold STK_OFF, pdu. rewrite Zplus_mod_idemp_r, Z.mod_small by lia. lia.
  Qed.
  Lemma u_stkwlen : uE E0 e_stkwlen = STK_WTOP - pdu.
  Proof.
    pose proof usp_lo. pose proof usp_hi. pose proof u_e_pd as U.
    unfold e_stkwlen, esub, uE in *. rewrite mkAlu_denot, edenot_lit, u_sub64, U. unfold STK_WTOP, STK_OFF, pdu.
    rewrite u64_lit by lia. rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma allowA_init : allowA A E0 cs0 =
    [(pagedown (img_lo A), pageup (img_lo A + (img_hi A - img_lo A)));
     (pagedown (shadow_off A + img_lo A / 8), pageup (shadow_off A + (img_lo A + (img_hi A - img_lo A)) / 8));
     (pagedown (pdu - 8388608), pageup (pdu - 8388608 + (STK_WTOP - pdu)));
     (pagedown (shadow_off A + (pdu - 8388608) / 8), pageup (shadow_off A + (pdu - 8388608 + (STK_WTOP - pdu)) / 8))].
  Proof.
    pose proof (if_hull _ _ _ IMG) as (I1 & I2 & I3 & I4).
    unfold allowA, cs0, init_acs_of, init_acs_of_with, init_vis. cbn [a_vis a_ghost app flat_map allow1 fst snd].
    unfold sh_lo, sh_hi. cbn [fst snd]. rewrite u_stkwin, u_stkwlen.
    unfold uE. rewrite !edenot_lit, !u64_lit by lia. reflexivity.
  Qed.

  Lemma abytes_init : A_bytes (allowA A E0 cs0) <= vis_cost (img_hi A - img_lo A) + vis_cost STK_WMAX
                      /\ vis_cost (img_hi A - img_lo A) + vis_cost STK_WMAX <= LIMIT.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+W'p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g02e5p,4segsp,1Ap,2php,3IMGO4g008oS10Q10g001dS11g00;>S12g02feS13p,1AO1O2S14Q11Q!s7'g02hWS15!sE,6O2S17Q10!sM$!s?&g006^S18g002@S19g002^S1:g003hS1;O1O1S1<Q19Q1:!s%1!sB&=O1S1>O1S1?O1S1@O1S1AO2S1BO2S1C!u0%B[S1Dg00C5S1Eg00LdS1F!tz+!t+7!s%%!st$GO1!s$,S1HO1S1IO2S1JQ12O3S1KQ1DQ1EQ1F!uN+Q!sH%L!sH&MO2S1NO2S1OO2!uy$7Q1O!v&%g02jIS1Pg02l4p,1Ag00EGp,3cs0O3S1Q!vD%AS1Rg02mlS1Sg024OS1T!t=-!wN-UO1Q!sJ$o`!s7%VO2!w:$Vg031TO2S1WO2S1Xf!tV/CQ1NQ!s:%!s1%0Q1KQ1M!s:&KQ1Mg033B!yA;!xG'2g0354S1Y!t_'!s<$!s4&Q18Q!x<$g003CS1ZQ!s%,!xA,[O1S1\O1S1]O1S1^O1S1_O2S1`O2O2g000!t9%!w|;!s%kZ!s%O!u2&aO1S1bO1S1cO1S1d!yR1e!s5/!s$_S1fp,3usp!v-$4M!v-$R!s9%!v7:!tr,gO1S1hO1S1iO1S1j!sy'kO2Q1`O2g01BfS1lg00[;S1mg036j!{G$EO2S1nO1S1og01J6S1pQ1ng037JS1q!sI%g037jS1r!zR,1S1sg039dS1tQ1R!}--UO2S1uO1O4Q!sp$Q!sk'Q1r!sP$Y!#3,'JWS1v!}i1!~T$wO2S1xO2S1yO1S1zQ!t2&!z0+vQ1uQ1wO2O2!t7;Tp,3pdu!yhI!~^${O1S1|!w^7}O1S1~O2S20O1S21!t^&20Q1Tg03;\S22!t=%O2O2S23O1S24!uwCQ1v!si$wO2S25O2S26O1S27!ud623!ud+S28O4g00jOS29Q1nO1O3!s$%S2:Q1o!}j'Pf0O1Q!#3-$WO2i201lpB0120g00dIS2;!t`$T!yv'F!s/'IO2S2<O2S2=O2!#5\$!vi&2=O3S2>eS2?Q2>Q!sh$g02P6g02AXg00A7S2@g00AaS2AQ1GO1S2Bp,5mbaseO2S2CQ1TQ2@Q2Bp,2spO2S2Dg02Q6O2S2EO2S2FO1S2G!tG,4VTOPQ2GO3S2HeS2IQ2H!tH%!vB$!|,&p,5CHEADO2p,1WO2S2J!si-STR0Q2JO3S2KeS2LQ2K!u3'0Z;S2Mg00dcp,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S2NO1S2O!t2,1WQ2OO3S2PeS2QQ2P!tr&!t&$ee!sp;3S2RO1S2S!t|-LSTRQ2SO3S2TeS2UQ2T!ss/fm!tw+!sz/O3S2VO1S2W!sq,!v2%Q2WO3S2XeS2YQ2X!sr/h1S2Zg00hT!ss22S2[g00iTS2\Q2\g00Y\S2]!{t$2^O2S2_O1S2`!uw-GQ2`O3S2aeS2bQ2a!t6/Z[S2cg00[[Q2A!~B$O1S2dg00j3S2eQ1mQ2dO1S2fQ2\Q2]O1!t^&Q29!s@&gO4O2S2hO1S2i!tE,2L1Q2iO3S2jeS2kQ2j!tF+Q2cQ2dQ2eQ2fQ2]!sx+!sp&lO1S2m!sp/0Q2mO3S2neS2oQ2n!sp1f!v:-pO1S2q!wz-envcQ2qO3S2reS2sQ2r!sd5argvO2S2tO1S2u!sd-argcQ2uO3S2veS2wQ2v!sd'!|9%3to!tF$x!s[-utopQ2xO3S2yeS2zQ2y!s['D!}n-uspQ2DO3S2{eS2|Q2{!{a+joS2}!yc&!#=k$!v$&RZQ!s?/3S2~eS30Q2~g00o2Q2a!xd-1F!uZ$[O1S31Q1<O2S32O3S33g00mL!#5P&DQ1EO1Q1Ef0i211xpB0121!s>-!tb%oY!s9%f1f0O3O1i221y!sR$2!sX%p,1G!z+%;!tP&O2Q2`!t#$!sz&32O1g0107g00n1S34!tR'!wT%M!sR/!s]/4!wy+f0O1O!t?&Q2_Q32g010\Q34!s%&!sw,Z!sz&2MQ1Fg011BQ2[Q31!sr&31O2Q2^Q1<!#4c&<O2OBO<O<f7O4S35Q33g011eS36Q!{E$37!#BR$Q2iO2S38g012JS39p,3apcO1!#Bp&12m!s9'O2S3:Q36Q2NO1S3;!sg'OO2S3<!s?$lO1S3=!s?'mO2S3>!s?$RO1S3?!s?'SO2S3@!s?$VO1S3A!s?'WO2S3B!s?$tO1S3C!s?'uO2S3D!s?$pO1S3E!s?'qO2S3F!s?$!y3$G!s?&3!t}$Hg02B5Q2CQ2EO2S3Ig02BW!#IP%?S3J!sA'!x~%Q2FQ2CO3O!#H8$1Q2EQ2C!sD0EO3O2O2S3KQ2F!yd$13KS3LQ1<Q1_O2S3MQ3JQ12!zc&N!t^&1_O2!s?'`O2pB1000!s+%S3O!sK'!sY$Pg0143S3Qg014OS3R!t&%f1O3pB0000i232Ha!yO$3S3SQ3PQ3Q!si'!t'/!sF$TQ!tl&AO2S3UQ!ta,A!ta,B!ta3V!s|&!tL&A!tL,!tF'W!tF1B!tF3Xg0153S3Y!#LI13Z!sY'!#OI+3[!s:'!sH$\!s4'LO2S3]!th1^Q3Y!#?+-3_!sT%!#FT&Q!se+2!vm$`!se1aQ3YQ31Q1<f8O3S3bQ3P!yJ'!xG$c!sP'dQ3Y!#De,!t:$eQ14!t/,1JO2S3f!t/1g!}k'9g015dS3hO1Q1mQ3hO1g01P:S3i!yO%6PS3jQ1Ef!tF$kf!sE$XS3lQ1EO1O4S3mg016nS3n!s8$g01:^S3og0180S3p!s;'8[S3qg019:S3rQ3rg019ZS3sg01;BS3t!t<%=7S3u!tj$;O2S3vg01QZS3wg01RAS3xQ1EQ!sG&!#Mg%2S3yg024lS3z!sD$vQ3yO3S3{O3O4g01=ZS3|O7g01?gQ!t^&Q3sO2S3}g01@If0f2Q2;g00_aS3~g01A;S40!|`%!s6%[f0f2O2Q40O3dg01BG!tQ$2f1O3O4S41i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!ze$7i284__x!#6d$8Q!#8u,f0Q1Rf1Q1Tf0f1O2S42O2O3!z|$7!s+$8f0!xm-!zk+i297__arith!t@$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B2z8!s2$Bi2C2H!s2%Ci2D5cstr7!s5$Di2E!s5$!s\%Ei2F!s5$!s|%Fi2G!s5$!tD%Gi2H!s5$!td%Hi2I!s5$!u+%Ii2J!s5$!uL%Ji2K!s5$!ul%Ki2L4cstr!s4$Li2M6heq_G!sD%Mi2N!s6$RZ!s6$Ni2O7heq_us!xE%Oi2P8!s7$to!s8%Pi2Q!s8$argc!s8$Qi2R!s8$env!s8%Ri2S!s}$L!t5%Si2T!s6%!tr%Ti2U5!tU$!s5$Ui2V9heq_CHEAD!s9$Vi2W!sz$LSTR!s8$Wi2X!sZ$W!s5$Xi2Y!sG$STR!t3%Yi2Z!s8$VTOP!s8$Zi2[!uD$pdu!s7$[!#98%!#5`+uO3g02<VS43!s?1E!#Mq&RQ1TQ1t!#Mw$sO2!s8+!#Nu1f0!#Nt+44Q1z!sQ+24Q21!s4,8Q27O2Q12O!s$&!#Nv-\1z!|2$\Q!#N5%!#Lq$!#L4$!#K1$!#JB$!#IT$!#HJ$!#G0$!#FD$!#Ed$!#E+$!#DU$|Q2{Q30Q2~Q35Q33Q37Q38Q!#?J,3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ3IQ!#<c&Q3MQ3OQ3SQ3TQ3UQ3VQ3WQ3XQ3ZQ3^Q3_Q3aQ3bQ3dQ3eQ!#78,Q!#73-Q3mQ!#6X%Q3o!#4n+qQ3r!s%$sQ3t!t<$!#5T%g01;mS45!su$~O2S46O3S47Q3wQ!#6>%!sP%yQ46O3Q!#5~$Q3|O7Q3}Q4!zB%!|i%!|~%6!#4T$!#4L4Q1Tf0!t3$!x+%f1!s3%!#4S6!#S>&2O!}N%!#45%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!{q%E!s+$F!s+$!|>%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!{t%Q!s+$!|[%S!s+$T!s+$U!s+$V!s+$!|j&!s+$Y!s+$!~v%!|G+TQ22!w;&8Q23O3Q!|G%48!|A5!#7S+1S49!|K$S4:!|N;!}2-wO2S4;O2S4<O1!|X$S4=!}@1!|_-44!|_=!|Z~!|Z~!|ZH3YQ2=Q1IO2!#BE&=!#BS-1F!sE'!#E%0g01F^S4>!#CA-4?g00][S4@!xU'I!#im$4AO1S4B!#Pn/1Rg01G?S4C!sM$v!so0DO!#Cu$!|&$000S4Eg01G\S4!#\`/4G!#Fo&!s4$HQ10Q3`Q3JQ2<!u&0S4Ig01HCS4J!sf0K!sf$!tt$2S4L!sf$!s7$2<!v-%2<!x~&!sn'Mg01HjS4N!sn0OQ4A!uj&4D!uj$!sV'Pg01IPS4Q!sV0R!sV,2<!#Fh%!sY+S!sj$E!tJ$EQ4>!#_V'f0O!ua%Q!vj'!sA,1O2S4TQ1RQ!vo'Q4T!uz&Q1F!s3,!t6'Q4!s;+Q!vX%!x_+!s{+!v4$U!u&&V!#J}$4V!vx0Q4JQ!sI&Q!v_/!sm/3O2S4W!sm&X!vw%4X!vw0Q4NQ!sI&!v9,1v!sj,4O2S4Y!sG%!v~,Q4QQ!s<'!s],!tI-5O2S4Z!sG&Z!s]+1vQ!s<'!sW26!w%'!wA&!#JN/4[!w@-!s@+!w9-!sU2\O!#Js$!xJ,]Q4F!sL3^!wF&3f!vZ$J!v~0S4_Q4J!sY3`!w21J!}s&J!zk2aQ4N!sa3b!zi-\!zi0cQ4Q!sT3d!vu-!tT,!sZ,e!sk$!sC%!vO$!#Zm&4fQ!~e,<!~e&gO!#Z[%!sM$!vV%<Q1v!s\,hO!#Nv$!t0,iQ4F!sF,jQ3N!uo$cQ3JQ3!#Sj$!ug,kQ4J!sS,l!v>$!}x%!vL'<!t,$Q11!sc$!vL0mQ4N!sc,nQ4g!vF'h!vF0oQ4Q!sN,p!sN,32Q3!v:-q!s_$!s=$!yc&!#S?/4r!yc-5!yc7!sU1sO!#SH$!t/,t!yc$!sL1u!yc']!ue$L!yc2v!yc$!sY1w!yc1L!yc&L!v=2x!yc$!sa1y!yc-s!vC0z!yc$!sT1{!yc-L!#=l+!sZ+|!sk$!sC%Ep,3Mr0!#cM%1g02C1!#fT$4}p,4hid!sB+Q3~p-0!s_$!s%;pQ3hg01fES4~g01KBS50!#SM$LTS51!s1%M=!s-&^S52!#S9&53g01KkS54Q1EQ2\!s%7^O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O2S5<O3Q!tF$Q!st%59O2S5=!s4&2]O2S5>O3O3Q4~!sO0!t6%5;O1S5?O1S5@O2S5A!ss1?O2S5BQ!uD$Q53!s=':O2S5CO3S5DO3O3g01JVS5E!t-4]!ue%FQ5>!sL$ONS5GO2S5HO2O2S5I!vd%!ti-!t7+=O3S5J!s_$!sE-<!s/'C!tY'7O2S5K!uW$!s|'L!s|&!s/,I!#IN&!#tP&!#IV+iQ1E!s+1jQ1Ef4O2S5Mf9Q!#Y`'f2!sM1!s>%f9!s]0!t\$N!s]/O4!sI,!sY8!wv$O!sY1!s]$1!te65O2S5P!sS/S5Qf3!th86!s`08O2S5R!th5!tC/Q!#\3+7LS5S!#L^7!s=9g01Q6S5T!#M98!#MP>!#MB%IO2S5UQ3w!s7'!x9$V!#M2%O6S5Wg01>^S5XQ3r!#NMC!#];$ZQ1=O1S5YO2S5Z!#NB'g01RdS5[Q1EQ5U!#]h,!zn$O3!s8'\O2S5\!#N_'O8Q!tK'!v:P!tyA5Vg01?@S5]Q5U!t8&S5^!t9'g01::S5_!t#Z<PS5`!v,-!#4/%a!t7+b!skBaQ!tg/!u{^5WQ!x%I{!#S2+!wi3!$1B'[O1S5cO1S5d!uG%eO3Q5a!wqe!w?,Q!w:9g01>:S5f!sB7f;O6S5g!uVBy!vp~!vp9v!vp=:Q!v`%O3Q3y!{P~!{P%Q5`Q3{!#X>&!t1B!srF!|?-h!su,bO8!u7~Q3v!u7J!tb-!s}Gy!uB+i!u7G!#6SFfO2S5j!u'P!txA\Q3wQ!#7<'!uwD_!w&\!z\%>O2S5k!#^^'!s^@k!y#$Z!|e+!}~B!tkYj!{$1!#4wB!w?/!u7Da!vz0O7O8!s$5!#aZFi2]4__x3!s4$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__x!sd%`i2a4__x!sl%ai2b4__x8!s4$bi2c4__x9!s4$ci2d4__p!#pN$d!#GNA4Ag01SGS5l!#Ha%5m!#H~$f5!#K`'!#A;$nf6!#VI-!#V>+f4O2Q3Jf4!#K?/Q!so'Q1Tf3!#C8$o!sy,:O2f5!sv3f=Q3Jf5!sn9!t_/;O2S5p!t_/S5q!#Wt&Tf5!s@$!#]i+!u7%r!sP's!t$&!sB%6O2Q!s90ff7O!#~o%f=Q12O3!ua,<O2S5tQ11f<f=!#Y_$0!sD'fQ1Tf:!tj%u!#Mh$5uf:!sL%!st$!#Rs%5v!#_?0!s+V!#gc'!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$df!u@'OO2S5wf4fIfPf3!$J+4fHfO!#Xo%9fMfNfTfUfVfYf|f~p+01HO!#h2$9i2e!#NZ$B212ei2f3M!#sG%fi2g2!#t$%gi2h2q!s2%hi2i3H2!#tn$ii2j3H!|8&ji2k3H!|K&ki2l3H2!sZ%li2m3H2!#j>$mi2n2!#tr%ni2o2q!s2%oi2p3H2!}8%pi2q3H2!tY%qi2r3H1!#jw$ri2s3H1!#v\$si2t3H1!#vZ$ti2u2!#ud%ui2v2q!s2%vi2w3H!#wN%wi2x3H!#wl%xi2y3H!#x2%yi2z3H!#xP%zi2{3H!#xn%{i2|2!v5&|i2}2q!s2%}i2~3H!#yL%~i303H!#yj$30i312H!u#$31i322H!tq$32i332H!tX$33i341r!s1$4i351q!s1$5i362H!tm$36i372H!tl$37i382H!tk$38i392H!tj$39i3:2H!tQ$3!#n2$!#n8Mi3!#{q&!tm%!s[%!#nI~!#nI_!}c,!$Gn&Q11!s1%!#ej%2S5!$;E'!$F+$pdu!#Lo%y!}v$O2S5zeQ5z!sH$!sN&f0!sJ$!~?&{!#mN~!#mN~!#mN$YfO!uD%5w!#m,-fQ!#7@/!#61%3ZQ3^g01EmS5|!sI&!#3j%Q!#mm/vfS!sf8!#n^$!$1I&:O3S5}Q3d!$2C$!wC,~!sn%!w~+!t#+5yO2S6!#5x/S61!#oR%4>f!#i4$!#_`'fW!#_Y-f!#hP$O!uV$!s2'!#jO,!s:&!#jN1fX!tc%62!#j@$62!#:R04J!sH&!#j?1f!#i/$S63!vB%63!#j12f!#iQ3vfZ!yq,!sN'Q!s;'!#iy,f[!s9$f[!#ij,!s:&!sG&\!s3+4[Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ!#f_3!wL/64Q!#r3,!s=$!vj,!sO05O!w`%!#=7'66Q4!|]067!vt&6!v?$5y!vb0S68Q4J!sV09!vl05y!#<R%y!#c<06:Q4N!s^0;!vD,65!#c9-6<Q4Q!sQ0=!sQ,5y!z%&!sT+>!se$E!t@$EQ4fQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ!#g-2?Q4EQ4GQ4IQ4KQ4MQ4OQ4PQ4RQ!#rX2rQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q!#dY>Q!#dO9!#dRFQ!#aO+J!#`u3!#`S$8O2S6?O3S6@Q5>O3S6AO3Q5GO2!si4=!s/&6?!sP&B!sP'!#`q,!#`m>!#`R75O!#^L0S6Cf9Q5N!#a,-!sS&3Q5R!#`-/5Q!#``16O2S6Df4!su/E!#_F-!#U>z!#MK$aO2S6F!#UI<jO2O3Q5Z!#X{e!tgKy!t\7vO3S6G!#_d,aO1S6HO2S6I!tjN!tH@6I!#Mk/S6J!#QjY!#P<]!uV%hO2S6K!tV+LQ5gO7Q!#\69<O6S6M!#T[b!tM$5\!tB+N!suaZ!#UR~!#UR4gO2S6O!#SpG6OQ5`Q6F!#UR4!t=A!zI$3vQ5UO3!z`$!#Yy&!#Ss$S6P!#S~N!#Sv$!#Sn$!#Sf$!#S^$!#SV$!#SN$!#SF$!#S>$i3<4__p2pB013<!#6KD!#Q]'4Q1RQ5n!#R</!sC+3!#Qz+2O2f9!sJ-!sG%9!#Dp$6Q!#F&-f9O2S6Rf<O2f=O2Q6RQ!sG&1Q12f8O2S6SQ11f8!sx$!#F<&4Cf7!#>Q$8!t4'!s+J!#Pm[pB113<f!uD'H!uD&TQ5xf4fV!#H8-!#Q'6p+01DfWf9f\p+01Cp+01Ep+01Ip+01Kp+01TO!#J{$!#O1$e!s+$fi3=2!$F0$3=i3>2q!s2%>i3?3H3!#LI$?i3@3H3!#Mt$@i3A3H!sk%3Ai3B3H28!s3$Bi3C3H2!#L<$!#L0$g!s+$!$Ib$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$F2$q!s+$!$G%$s!s+$!$Kl$!$DD$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!u9&!uL%!#O%$!#O;$!uk%!#O_%!s+$!u<%!uO%!ub%!#OGS!s\$;i3D!#OM%!ss%Di3E!s7&!s~%!#OF$!$?%~!$?%erf1O1f1O3S6Uei3F2Hz!~=$F!~Q$\!}}${Q6U!{n-!s;'!#O6~!#O6j5|Q1RfKQ19Q1eO1S6VO2S6!#L/%!#L%$6W!#NQ0Q1RfMQ6VO!#L/0!#4A%!#P/=P!s|-fPO2S6X!#P9/R!sv8!$?7,!#OJ$5~Q!#Ni,Q1RfV!t\,!$/S,RfW!s>$S6Y!$/W/6!#ME$O2Q1F!s3,!#N~,!s;'!$:O3RfX!sx&!#M`$S6[!#O2%[!u10Q4JQ!sI&!$:L3RfY!sj&!#Mp$S6]!#O>%]!#O>2Q!sI&!$:I0RfZ!sg&^!vn&!#OJ-Q!s<'!$:F/Rf[!sZ&_!sD%6_!#OW,Q!s<'!sT+\!vo-!#O`O64Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q!#Ly~!#LyRQ4>p+01A!yI1p+01B!#QS/!s7%!yC'!s5/!yE-!s=,!yG2p+01C!xS&`!y?&`!y?3!sK,!yA2p+01D!sd&a!y9&a!y93!sK,!y;/p+01E!y36!s>-!y5-p+01F!s<$!s0$!y/-!s@,!sP,G!s6'!#P]h!s%%!$2Q:AO3S6bQ6A!$4[75@O1S6cO2S6d!sB'B!s/'DQ5=!$28%!$2d$!t44AQ!#Px$!#Q?%g01N<S6e!s1&eS6fQ!vL'5>!$6R+!tk'6d!s:,!$43-J!$3X'5G!tF$!#Q|I!#QC%;!s627!#QJ&Of;!$1R-S6g!$404!sp3jQ1Ef;O2O4!sc/S6h!#RR4!snE:O2S6iO4f5!sq,!s}/f;Q!#Rs~!#Rs+y!$%3>1ZQ1hO1O1O2S6jO3Q!#Q1O!tib!#TS>ZQ1i!td%kO3S6l!#T^h!$-[B!#N]M!%35$\O1S6m!tw%n!#NjHn!$-}~!$-}7!$^u$y!$%K%6V!$-l$!w@'6GQ6n!vzN!#VAr6L!#U\:=O6S6o!#U|<>O6S6p!#RL,!#Qf+!#Qjti3G5__x10pB013Gi3H!s5$1!s5$H!#R0$!#R$J!s%%!#Qi'2Q1RQ5pf8!#R--q!#~?/;O2S6qQ3Jf;!#;Y0!#~B+Rf5!#?n%!#R^&4O2f<!#R^3;!#P@%r!#R^/!t/$sf@O2fAO2Q6sQ!sG&!tM$:O2Q11!#|i$O!#R[,9!t[$f:!#R[Q!#Rge3G!s+$H!#Rs7O!$#:$5xf4f;f]f3!#Rt/:!#Rt8Kf^f9f@fbfcp+01Jp+01Mp+01Qp+01Sp+01\O!#M}$!#Rx1I2!$r9$3Ii3J2q!s2%Ji3K3H!#P4%Ki3L3H!#PG%Li3M3H!#PZ%Mi3N3H!#Pm%Ni3O3H!#Q$%O!s+$=!s+$>!s+$?!s+$@!s+$!#PD$B!s+$!#SJ~!#SJ~!#SJs!s+$D!s+$!#S4~!#S4kt!#S4+te!#S-6t!|5-\Q1l!s\$!$[S'!$kZ049!$bi$RQ!$jn,!s+$T!%Mco}!%G>4O1O1S6u!s?9!sE'vQ52!sd$S6wO2S6x!$n%$6yO1S6zQ21O2S6{Q!$mX:6y!$mR$6|O2S6}O1Q27O2S6~!#I[%O2S7!uv&!s%&UQ1v!s+$wO2S71O2!u}$|O1S72!sO,TQ6x!$>#$73Q1vQ7!%H/$S74O2Q7!t#&5!#Jp$75Q19Q6uO1S76O2S77O!$nD&!wb&!$yY8!%$s,O2Q!tu$!sy$!sf,g03=PS78Q1yQ4<!#XZ~!#XZo!$r4/79Q!%3&+!s7$:!s4&4;!#WM0S7;!$oyH!$$A&9O3S7<!#Wu+5|!{m-!t9$=Q14Q!t?+1x!t?3>!#XQ,!s`1?!$dB,w!#;b$7@O1S7!#OZ'!$g{1w!t,$Q!%\Q/!sp$B!#|z,7C!$g{0!sG$DQ!$p$%!s4$!y9+2Q7B!#RO$7B!%#N%!sl'F!$h60!s^$!$pn$!ty$2S7H!#Rd&w!sl%11!sl$!#}F-7I!$hA0!sl$JQ7!um+x!#}I-7K!$hA0!sT$L!sT,7B!$hA47M!sk$!sC%!$e,1!sf$NQ!vm,!$e,1w!y5$!%_E0!sZ$O!vm/P!$e,0!sG$QQ!vb0O!vb&O!vb2R!$e50!sa$SQ!vW0O!vW&O!vW2T!$e50!sa$U!v%,4;!vW0V!$e50!sT$W!vW-O!$e547X!sk$!sC%!#\%~!#\%~!#\%=!#XEK!#XKcB!#V^8!$&G15O2S7Y!#Vr+!$&5&6e!s+$!#Wj$!x#$Z!$&=$7[!#XO+!s|,!s/%J!#YY/56O2S7\!#Ym0^O2S7]!t,&7ZQ5FO3S7^!tO'!#XG7!#XE=5P!#X@38!s6&6i!#X@0!#X=,6D!sA1!#Wl16h!#W>/!$d;&6g!$'H-!#WP~!#WP%5k!#QK,l!#Sn%5cO2S7_!$YP~!$YP%]!$UK&!xm$`!#~t&7a!#V2B6o!#UHF!sx+!#UH^!$gEU7`!$Ru06S7b!wVU!#Z=$7`Q5aO3S7c!#V1P!s=:!vyE!#Z,E5e!#Ym&6p!tZ_b!#]JZ7`!%H@$7dQ5e!v3O!#Xti?O6S7e!#Xt<@O6S7f!$-/D!$/Ea7_!$/E~!$/E,!$-e'S7g!wrD5`Q!$^>'!$/=J!#^n%!%M_$Q5`!s7,!$j?,S7hO!$\LWpB!$/LN3Gp!#\N3i3P4__p3!s4$Pi3Q4__p4!s4$Q!#<;P5q!#Ax$!$Zt$;!#An/Q7@Q!$\a'7i!#YP%7!#C<'f5O2S7j!#\O/!#Bm$5tf@!sl,!s`'8!s`,6O2S7kf=!#]1-!#\y,<O2S7lfBO2fCO2Q7lQ5vQ10Q6qQ11f;!t@$!#{^$Rf9!#]1$Rf9!#]1$!su%!s+V!#\um!s+$P!s+$Qf0Q6TQ5xQ3Jf]!v~$!#_8%VO2S7mf4fVf]!$1&BfWf^!#Rj'f9f[f\!#]<&Lp+01Pp+01Rp+01[O!#Wt$!#]7/pB213I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!#\`~!#\`~!#\`~!#\`~!#\`~!#\`1O3Q11!#[_+4<Q1y!#X_%{O1S7n!|b$78Q20Q6y!#V~~!#V~k79Q!#VEI!#V8-7=Q!#Ub&!#5y3!$M@1K!s/&!#IJ'7YQ!%2%$!$MH3!$MFC5M!#Gs-!s23!sO%jQ1Ef3O2!#HE0!#H{+k!s?1!#H\Y!#<PE7_!#=[J!$wGP!#v7$?O2S7o!#A]'!$Kga!$}2%z!wf$_Q7o!%T}+!s}`!#Wt$_!#J2&kO2S7pO3Q5`g01EJS7qQ1!$xu'<O2S7rQ2AQ1^O1O3S7s!tSg!$KG$!wTM!#zqb[O2S7t!t<+!#D}86O6!#B#J47!t'$!%Yf$z!vN,6vO2!s1'wO2O3S7uQ46O3S7v!y--!#B2]!$vR41Q12f!$sx/5O2S7w!#>E-!#@8%1Q5o!#6-$1Rf4Q!&5O'!#@,%5O2Q10Q7wf8!s:&Tf5!%[@$6y!#?hE!#?P<df0Q16!%PK'!#tL+,3pduf5fUf\f]fhO!#:E$!%\2W!#:Q~!#:Qv!#m$'6yQ20O2Q!#:I,6Q6}!#:I~!#:Iq5|!&7K'7x!#c;%!uI%!#i,&25!#i,2y!#;#G!$C0-!#;#,Q5|!#pE'7z!t2&6y!t@/6|!t@3{Q4>!tv,|!#f6+20!#f0+2!{k$F!sN,}!#f&-~Q4!sA,80!#e|0}!#e|%}!#e|081Q4J!s[,2!#ev0}!#ev%}!#ev083Q4N!s[,4!#eB+2!$gl/85Q4Q!sN,6!#ej,}Q20!sN,7!s_$!s=$!#i=$!v]'88!v#,6y!v#,6|!v#%!sN+!$V-,S8:Q4!sA-;!v#089!v#%89!v#2<Q4J!s[,=!v#0!s[$11!s[$!v#0>Q4N!s[,?!uW,6|!v#0@Q4Q!sN,A!sN,89Q6y!sN,B!s_$!s=$1EQ7?Q7CQ7DQ7FQ7GQ7IQ7JQ7KQ7LQ!#lh17NQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ7WQ!#ia~!#ia~!#iay!$lkJ!%N:/C!#i&-!#hiF6?!#FC+!#hE\!#h:&!$km&5Nf6!#Ez/!#h8'C!%LO1!$@~D9Q5R!$mR0!s20!#h\&5P!#h\j!$=Zo5!&62$8C!#Al'g!#d?~Q6M!#^1Aj!#h:j!#d?J7!%F[,7cQ6j!#g>~!#g>M6!%@E'6o!u}~!u}'!#F^$6K!%yL%!v0+dQ6k!$qCkK!#LZ+5\Q8C!#LZK!#h:S6pO7Q!#g|$!#M\c5\Q!#MQ%Q!#M-K!#h[D!u2:7gQ!#ic/!#e}6!$nMxp!$CC$B013P!s+$Qi3R4__p5!s4$Ri3S4__p!t2$3S!#8YP!$CQ-7O2f:!#e6+EQ10f<Q3Jf:!#?//!#eP'!#@>%7jf;!#f%36qf?!sW51Tf:!&$f'7k!$D25:Q1T!#eI%!%Aq$0Q6s!#f0'!#MP$;!#MP,7l!#g?%G!sE+:f;!#f8$:f<!#f8_!#MlB!$ovGp!#f2,!s+$R!s+$S!#NP$!#fA'k!#Ao%D!wR&dO2S8E!wC&IO2fdfkf:!#fN-!#fC+efl!#fC+?fifjfpfqp+01Yp+01^p+01ap+01bp+01mO!#N'$!$DY1T2!&82$3Ti3U2q!s2%Ui3V3H4!#cU$Vi3W3H4!s@%Wi3X3H4!#c{$Xi3Y3H4!#d6$Yi3Z3H4!#dI$Zi3[2!&8|$3[i3\2q!s2%\i3]3H4!#dt$]i3^3H4!#e/$^i3_3H!|Q%3_i3`3H4!#eU$`i3a3H!#e+%a!s+$!#hJ%i3b3H!#eK%bi3c3H!#e^%c!s+$!#hd4!#hX-!#hp-!#hd3!#hX-!#hp/!#hd4!#hX-!#hp-!#hd4!#hX-!#hp-!#hd4!#hX-!#hp-!#hd4!#hX-!#hp-!#hd3!#U,`i3d!$rY$!%GB$3di3e!s7&!tV%!yf%!#UO~!#UOd~!#UO&}Q26!#UO'g01C!}4%RQ1U!$AB/!#Ua~!#Uaq7xQ!#U1=5|!$Dt'8F!#S>&3!#Te-74!#Te18G!$A/8;O3S8HQ3dQ5|!$FJ'8I!sm&1U!s{01!s{3J!#VR57zQ7{!#ONM!#PJL88Q8:Q8;Q8<Q8=Q8>Q8?Q8@Q8AQ!#QF2|Q7~Q80Q81Q82Q83Q84Q85Q86Q!#Tq4!ul+K!$?&,U!#Tq+!$IP$F!sN,!%|}-8MQ4!sA-N!#Tq0L!#Tq%L!#Tq1OQ4J!s[,P!#Tq0!%|y%8!%|y18QQ4N!s[,R!#WJ,1!#Tq/SQ4Q!sN,T!#Tq,LQ1U!sN,U!s_$!s=%!v#$!yj+V!v#,73!v#-4!v#%!sN+W!v#/XQ4!sA-Y!v#1W!v#&W!v#2ZQ4J!s[,[!v#1W!v#&W!v#2\Q4N!s[,]!v#-4!v#0^Q4Q!sN,_!v#-WQ73!sN,`!s_$!s=$!#Vv~!#Vv~!#Vvs!#V|E!s%_!$BC:!&&N=!s%46cO1S8aO1S8bO1S8!s5$dO1O1S8eO1S8fO1S8g!$Uu%8hO1S8iO1S8jO2S8kO3S8l!$B'/8hO2!s71gO2S8m!s:1fO2S8n!u037\O3Q!$D#+!$uw-!t4+!s\,!sp%eO2Q6b!sU<!sL&dO2S8o!s:1cO2S8p!vV-K!tE6k!sT'iO2!$Ea47Z!t}$!s:4]!s:+7^!s/'[!tL0!wJ/8!&~<&8!&lF$!tt0q!s7+!vb,!u$'8n!t6+!uS,!sC+pO!&/Z08b!sq+!$Fh+!s@%a!uS%!sB1!$x[,!sV,A!s:2!$H[%9Q5Y!#ZB$r!$I[/C!v3-\!#^W-!s$9!#^m%!s$%!#~7M!#}l$=O2!$H7'!#^7&D!sB&HO2O4!#~F3@O2fM!#_J7!sL/?O2f:!s~2M!sB&J!s~&6!#_]7B!sL&F!$zM&!sj8L!sj%!#`Y<!sL$>O2!&023!sh'I!tT&5!tT8A!sL&E!tT$!uf1!&/{8M!t6:K!t6&7!s\8C!sL&G!t6$<!sj:M!ud,O!$|E~!tJ$!%~R=dO!&/&,bO2S8s!%P:~!%P:1!$|-'>!|E%t!$~>?c!&1$0iO2S8u!%R8~!%R8F!u9+ZQ6HO1S8v!tt&!%$+f!#b|D!$%p9OO6!wAH:Q!t~%S8w!#fK~!#fK6!$/n%uQ5jO3S8x!$Kr57_O3Q8w!vf~!vfCP!vfJZQ1:!xn&y!vn%z!vn~!vn9{!$Ra6ZO3Q8z!v`~!v`CQ!zHM!vX&{!zH~!zH>!#pv+!#=Z%|!$2F$8}!$SL6!sS%]O2S8~O3Q8{!#nI~!#nIM!#4>-1ZQ1gO1S90O1S91!uL$92!#j4'!wv9RO6!#r$~!#r$5!vs26mO2S93O3Q92!zv~!zvCS!zvL!vx'4!zv~!zv9y!vc<5dO2S95O3Q94!zX~!zXY:Q90O!vS&6!tj&S9!zP<T!zP~!zP,3!zP78CO3Q96!#vSj8|!#vS+8tQ!#@K,!s}`!#x^%FQ5kO3S98!$[N,!#50$!#^7$oQ!|d$!s4+8~O3O3!$@k%7nO2S99!t_o7tQ6OO3S9:!t_37vQ8}O3Q!t>q5a!yz'=O2S9;O3S9<!v&<!xI$!v8,5!v&$!t_N!#{,P!|-AjQ5`Q8|!#7@AU!$FL$!sC9V!$Fi/!vcW!tT&t!wWg8s!$e7O!%BE\i!#5xC!&B50S9=!~mJ!yJ%{!s/&9<!s/':!s/'8Q5V!#T`+!y|+!s+/{!#B^$!|p&2O2S9>!z4+!s+%8x!#Fd$9!$T[$!#3m&!s$Q!$fJ|i3f5__x1!%nw$fi3g!s5$!$fN$gi3h!s5$!$fO$hi3i!s5$!$#k$ii3j!s5$!$#l$ji3k!s5$!t^$3ki3l!s5$!tg$3li3m!s5$9!s5$mi3n5__x2!%EX$ni3o!s5$!%EX$oi3p!s5$!td%pi3q!s5$!td%qi3r!s5$!td%ri3s!s5$!td%si3t!s5$!td%ti3u!s5$!td%ui3v!s5$!td%vi3w!s5$!td%wp!$&[9!s+$R!s+$Si3x4__p!sv%xi3y4__p!su%y!#dJ~!#dJ6!%HD'!&lF+fMO2S9?!$&F/!sM+?Q1RQ9?fE!sC74!sC&=!$'`2fQQ3JfM!#kU/!$'g+!#ld,f>O2fN!se4TQ3JfN!se:1Tf7!$Qs$!sk'?O2fO!sk4WQ3JfO!sk=G!$,;'!sl%KO2fP!$,z4XfZ!$-S:!s^%LO2fQ!tL4]Q3JfQ!tL9f>!sd,MO2fR!tD4!$'f$RO2f`!sd5?!sd,NO2fSO!$/F2MQ1TfL!s}%!sq$TfF!$-z$!%?D$RfLfQ!$-}$!sL%!$QN'!sS%EfF!sS+6yQ1TfO!vJ$!sN3DfE!s{/N!s{'N!s{2!$p+,QO2S9@ffO2fgO2Q9!#pC%fP!%9q$9AQ9A!uw,H!t9$fHfG!tD+RQ1TfHfIO2S9B!s5&JfK!tV'fLfM!s2+NfOO!'/c0!%AT&9BfPO!%@o$!s8&73!u4$!%A%$!$2-c!s+w!$rBe3f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$wp!$4JE!s+$x!s+$y!$sn-!$OD%9!'S_%frO2Q8DQ8!$^D&]O2Q7mf4f;fPfVf]fdfkfrfyf:feflfsfz!$4o0!$4b&3fO!$t8$!'hJ/feO2O1!%H?1fl!s;$21Q6z!sV3s!sV7z!s;%!%>s'5!$uC'@fU!$uG&!$62&fwfx!&QY$@p+01ip+01jp+01kp+01lp+01op+023p+025p+026p+02>O!$2I$!$6Q1z2r!$4[$zi3{2q!s2%{i3|3H5!s3%|i3}3H5!$4h$}i3~3H5!$1b$~i403H56pB2140i413H55!s3$1i422r!sY$42i432q!s2%3i443H54!s3$4i453H53!s3$5i463H52!s3$6i473H51!s3$7i483H50!s3$!tT%T!s+$Ui493H4!tt$!s+%3V!s+$W!s+$X!s+$Y!s+$[!s+$\!s+$Z!s+$]!s+$^!s+$_!s+$`!s+$!$xx-!$7f$b!s+$!$7L4!$7F-!$y>4!$7L,!$7F/!$y>4!$7L-!$7F-!$y>4!$7L-!$7F-!$y>4!$7L-!$7F-!$y>4!$7L-!$7F-!$y>4!$7L,!$eMd3d!s+$ei4:!$7A%!xh%:i4!&Sv%!&Xf$4!&Sv~!&Svd!$6r~!$6r~!$6r28FQ!$6B1!$65$8IQ!$5]=8KQ8MQ8NQ8OQ8PQ8QQ8RQ8SQ8TQ!$1618VQ8XQ8YQ8ZQ8[Q8\Q8]Q8^Q8_Q!$-_1!$5]M!$_}L!$6/K!$`O~!$`O~!$`O~!$`O8Q!#JC;!%#-1!%Jm'D!s/'!&MZ'@!$%$/8r!$'z48r!$'z$7[!$$\3!$`IO4Q6D!&Mc58!sS88!$_z$8!$_W0!$#$2!siCN!si3!$`[-!t&2!#}DY!#dsg94!#[kA:!#d[~!#d['!#wT79;!#h=~!#h=/9!$cCb!#vRU7c!#g0P!$]^TM!$a7%!#^mC!%F<`3vQ5`Q!%+C$!%+8%@O1!#d#K!#_$Q!#^N1a!#^&%!#^C2!yS%>!#_3&!#^q%6O2!#^Q9!#^1o!#Zq6!#6<F!#V3%Sf9!#XF:7j!&Ml/!%Dc%rf<!#WK74!%'7$RQ7kf:!#U?-!$]L$Rf>O2f?!&N1$11f6Q1B!#Sx$!&N-&7!#S@-!%lb%!&NE$f:!#R`3;!#R`'!w/$!#Q[~!#Q['!%De>9CQ3JfrQ1wO2frfy!%DY/sfz!#N15!#Ms0!#M_+:!#MZ$!&xb%!s+$!%DO-z!s+${!s+$|!s+$}!s+$~pB21!$[b$!yr%!$\0$!$\C$!$\n$!$]%$!$]<$!$]O$!#LT0p!#LM~!#LM~!#LM~!#LM~!#LMmpB214!st$!#L7~!#L7dO!v:%!%II/Q49f0!|#,8O2O6Q1sf!%Mp,9O2O6i4<2P!{<%<i4=2P!{N%=!#_m&RQ!'hh$!%|F-48!'h70!%zO448!#d&%!%zI%!#_m/!'hR&ei4>4H!'t1%4>Q23f0O!x7%:Q1u!s3/!tZ%PQ2:O!+Bl,eQ1Qg03?WO6i4?2H!}_%?i4@1!wL$4@i4A2S!uH%Ai4B2I4pB014Bi4C2I3!s2$Cf1f0O2n20010!s#$12!s/&!sF$@i4D2I2!s2$D!sR+1!sR;E2I1!s2$E!sR?214@o").
Qed.

  (* [comment removed for export] *)
  Theorem init_cs_ok : cs_ok segs A LIMIT SINV0 argH0 fs E0 cs0 R0 FULL0 model0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#,mbp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g03APg008oS10g00B[S11g02C1S12g00[[S13g00AaS14g002^S15Q!s%1g003hS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g03CJS1?g03DAS1@O1g01>^S1AQ!sH%BO3S1CQ10Q11g00[;S1Dg036jS1EQ1=g03F5O2O1S1Fg03FmQ!sj%3GaS1GO3S1H!sb%Q!t:$IZS1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg03JNg03KHS1M!s\$O1S1Ng03L?S1OQ1Kg03L\S1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg03MZQ!sn-Sg00jOS1TQ!t=%UO3S1V!sV/NP!sV/WQ!sI%X!sI/OJS1Y!uG&!sD$Z!uG-!v_$[g03PBS1\!sL&T!s>&]O3S1^!vw+C5S1_g03QB!tB/`p,3limO3S1a!t#'=g03R9!sL/bp,4brk0O3S1c!sM0n!sM/d!sM-e!sM/Si!sM,p,5mbaseO3S1f!sH$_g03TdS1g!xI&0;>S1hO3S1iO2S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2!tL$CQ1tg03VR!x+&p,1Ag031TS1ug03XKS1vg03Z>S1wp,2fsg00EGS1xp,3cs0g02H1S1yg03\1S1zQ1@O;S1{f!t%&!t2$HQ1sQ!s:%!s1%0Q1JQ1r!s:&!s1%0Q1RQ1q!s:&!s1%0Q1VQ1p!s:&!s1%0Q1XQ1o!s:&!s1%0Q1ZQ1n!s:&!s1%0Q1^Q1m!s:&!s1%0Q1aQ1l!s:&!s1%0Q1cQ1k!s:&!s1%0Q1eQ1j!s:&!s1%0Q1fQ1i!s:&fQ1ig02e5!vU-p,2php,3IMGO4S1|!sZ$0g001dS1}Q1hg02feS1~p,1AO1O2S20Q1}Q!s7'g02hWS21!sE,2O2S23!sn$}Q!s?'g006^S24g002@S2!#3|$!#3t$26Q25Q1:O1S27O2S28O2S29!y}'_g00LdS2:!tA+Q2!#4l2!s%$;O1S2;O1!s{%<!s,%=O1S2>O2S2?Q!z9$2@!s|%Q2:!tk+Q!sH%A!sH&BO2S2CO2S2DO2S2EQ10Q23Q2D!ve%!s1&0Q29Q2C!s:&!s1%0Q2@Q2B!s:&@Q2Bg03]d!vr%!v,2A7S2FQ1<!|i'2S2GO2!sK$Gg006AS2H!sV-3_[O2O!vz$I!u8-G!u2&J!u2&K!|0%2IQ2K!tU&IQ2Kg00?J!t8'1!t[&1hQ2GO2S2Lg00B?S2M!sv$4Q!wX&!vo$NO2S2OO2S2P!t%&LQ2P!t%&LQ2Pg03aO!sx%g02jIg02l4p,1AQ!|}'O3S2QO1S2RQ2Hg02mlS2Sg024OS2T!wK,!yy/UO1S2VQ!sM$o`S2W!s=%XO2S2Y!vB$XQ1uO2S2Z!td&YQ2Z!td&YQ2Zg03cH!{M-Q1uQ1vQ!~m&!ti+Q1yQ!~^$g03eAg02c>Q1xg03g;g03hkS2[!u:&1O1Q1yO3eg00dIS2\Q1Dg03j[S2]!#7C$2]O1O2!#7h%2]!w{$lMQ!sh1!sM&3eg03n<g0404!tt&!tF$41k!t|%w!tq-@Q1zO6g043_!sq+4eg01BfS2^Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2\!sJ%O2S2_Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g045M!tU%7E!t8'Q1@O3eQ2\g0495S2`!v_$!u^%2`g049c!sv$!s=%3eQ!t`1g00_aS2ag00aES2bQ2bO3S2c!t{&!#=c$pB1000!t|'cQ2_pB0000Q!#>0%fqO6!t>$ag04:V!ti+2bO3Q1J!se%!tH%LQ1QQ1Lg04<JS2d!s7$L!#3Q&Lf1Q1OQ1KQ!#>6,f!z^$eO3!#5M$]:S2fQ1Kg04<dS2g!zR%!sK%h!sI$4>cS2ig00Z[S2jQ1Kf0!vZ$?=S2k!{%,l!{z'4@oS2mf0O1g04BjS2n!sK,oQ!t;$!s%$}Q2Tg04D`Q!sH/pQ2FQ1<g04FUS2q!#@w$f0O3O2S2rO2i212iv!vZ$1S2s!tw%t!#31&uO2i222rx!sG$2O2i231l!s3$3g04G2!#4I,Tg02>hS2vQ25g003CS2wQ!s%A!#7h&xO1S2y!#6y$!s$,S2zO1S2{O2p,4VTOPO2S2|Q1}!s5&!uP%!#>u'2S2}O2S2~O2S30!#5:'!sS+>O2S31!#5>$32!~U%30Q32Q!xV4Q1QQ!xA$2uO2!uq%S33O2S34f!s[$10Q2|Q2~Q32Q34!yW%f!s:,g02=!v9/vQ!ti$35!s4$}g02?dO2S36O2S37!#75,}g02@`S38O2S39!tz&:!tz&7Q3:Q!tP%7!s7$5Q36!s:%!tP+!s:+1|Q!#9p-!s]$!#9p1!s:%!#9p0!s:%!#9p$4Hj!#>#:!sW$ig00iTS3;Q3;g00Y\S3!#;|$3=Q!{0-3>Q2iQ!sL$!s%U=O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3G!yT03HO1S3I!s2%Jg04JZS3K!te,L!vu&>Q3L!vu&>Q3Lg04LLS3M!wq$!#>g7!s%:2w!s/$!{9%3NO1S3OO1S3P!{>3!tr/Q!}c/3Rg04NGQ1LQ33!#Jn%g01CDS3S!zW,1QO3!wF$!~X$!#3h&!#KE+3T!wd%Q2jQ1K!s>'2S3U!w\0V!z['m!sI'1!tZ0W!t/'s!t%-!sn$YO2S3ZO2Q2\!ta%O2Q3SQ3TQ3Z!#6C$g01J6S3[!#M>$7JS3\!#4#$g00^KS3]Q1<Q2T!}Q+!w&P!w#&^O1S3_!vh,`!v{5aO2S3bO2S3cQ!tB&!so+!yo$dO1S3eO1S3fO2S3gO4S3hQ!u-$Q!u%'!s`'HQ3bQ!sN%iO2S3j!sy,!sn%kO2S3lO4S3m!#NP$3nO3S3oQ1LQ2hi24!vd$pB0124g04NaS3p!x0/Q3hQ3nQ3SQ2MQ1h!#7^'OBS3!#7^%Q3hO3O2S3r!#L7%!#3?'F!tY$!sM3sQ2>O2!#3M%t!sX03r!sB/uQ!#E60Q3sO2S3v!s='Hg04O_!#6B%w!sD&x!sA%Q3sQ!t_$!#D$'!#8-'!{l%y!wT%zO1S3{O2S3|O2S3}O2S3~O2S40O2S41!yf$g04QNg04R4O2S4!ym%tQ41!ym$_Q3bQ1_!u:+f0!u9,i251z!vz$5S43!zX$_!yx$3uspQ2:!s/'>O2S4!t'$5!#BJ%_p,3pduQ45O3S46eS47Q46!sh%g02P6g02AXQ2}Q2T!#9h&2spO2S48g02Q6O2S49O2S4:O1S4;!s},!{C%4;O3S4<eS4=Q4<!th'HQ2H!tb%p,5CHEADO2p,1WO2S4>!si-STR0Q4>O3S4?eS4@Q4?!ti'0Z;S4Ag00dcp,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4BO1S4C!t2,1WQ4CO3S4DeS4EQ4D!tr&!t&$ee!sp;3S4FO1S4G!t|-LSTRQ4GO3S4HeS4IQ4H!ss/fm!tw+!sz/O3S4JO1S4K!sq,!v2%Q4KO3S4LeS4MQ4L!sr/h1S4Ng00hT!ss22S4OQ3=O2S4PO1S4Q!u`-GQ4QO3S4ReS4SQ4R!sw+Q2jQ13Q14Q18O1S4TO1S4Ug00j3S4VQ1DQ4UO1S4WQ3;Q3<O1!tC&Q1T!s@&XO!yl$YO1S4Z!tA,2L1Q4ZO3S4[eS4\Q4[!tB04UQ4VQ4WQ3<!sx'!sp']O1S4^!sp/0Q4^O3S4_eS4`Q4_!sp1W!uw-aO1S4b!w_-envcQ4bO3S4ceS4dQ4c!sd5argvO2S4eO1S4f!sd-argcQ4fO3S4geS4hQ4g!{-'!{v%3to!tF$i!s[-utopQ4iO3S4jeS4kQ4j!tA'8!}1-uspQ48O3S4leS4mQ4l!{F+joS4n!yH&!#M1'_p,2RZQ!s?/3S4oeS4pQ4og00o2S4qQ4R!xc-2:Q4AQ4OO1S4rQ2!}h$sO3S4tg00mLS4uQ1_!#3`'O1Q1_f0i261!#Fu$6!s>-!th%oY!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%\!tS&O2Q4Q!t#$!sz&4sO1g0107g00n1S4v!tR'!wZ$4A!sR/!s]/v!x#+f0O1!#Eu%6Q4PQ4sg010\Q4v!s%&!sw,N!sz&4AQ2:g011BQ4OQ4r!sr'rO2Q3=Q2!#5N%!vB&wOBO<O<f7O4S4xQ4tQ4qQ3L!#AP%3!|m$yQ4AQ!#B5'1S4zO2S4{Q4u!tP&2i!uC$}g04RZS4|Q3JQ4y!tG'yO2!sd+Q4z!s='zO2O<S4}f@O4S4~Q4{!tI$>!tI$6!u=$!#@Y&1S50O2S51!tA5Q4|!uL&4w!sW+Q5!#R0$_Q!s^%2O<S53fBO4S54Q51g011eS55Q!~&$56!#X8%4ZO2S57g012JS58p,3apcO1!sD%g012m!s9'O2S59Q55Q4BO1S5:!sg'CO2S5;!s?$]O1S5<!s?'^O2S5=!s?$FO1S5>!s?'GO2S5?!s?$JO1S5@!s?'KO2S5AQ55!w@/5B!sE'zO2S5CQ55!vD0D!sE&!um%E!s}$eO1S5F!s^'fO2S5G!s?$aO1S5H!s?'bO2S5I!s?$OO1S5J!s?'rO2S5Kg02B5Q2}Q49O2S5Lg02BWS5MQ10Q2M!s?'!|A%Q4:Q2}O3O!#@O$}Q49Q2}!sD/49O3O2O2S5NQ4:!}#$153S5O!#]D$fyO3S5P!tP&2>O2S5Q!s4'JO2S5R!#L|$S5Sg013KS5T!{?$7O2S5U!#B;&6O2S5V!s^'7O2!s?'8O2!#VN&!sl%W!sK'!sY$Xg0143S5Yg014OS5Z!t&%f1O3!#Vs$i282Ha!}L$8S5[Q5XQ5Y!si'!t'/!sF$\Q5O!#a~15]!sT'!#dC'Q!uX,AO2S5^!tp1_Q5O!#@o-5`!sT%!s:%!se/44O2S5a!se1bQ5!~j%6f7O3S5cQ5X!sV'sO2S5d!sP'e!t7$!#SV,5f!t8'!#TO%!t9,3!{o$g!t91hQ!wS&NO2S5iQ!wH,N!wH,O!wH3j!vc&!w3&N!w3,!w,'k!w,1O!w,3l!w,$}Q38O2S5m!sN'!z6$!t|%8!s1,!{'$n!tQ1oQ5OQ3b!#EG%!sN%!{|$p!wb-:!sH'S5qO2S5r!sj/Q5O!#hP,!sK$sQ20!se-?O2S5t!tF1ug01F^S5v!t%'g00][S5w!|>&2>!#I8$5xO1S5y!s<&3bQ2Hg01G?S5zQ2>g00JWS5{!tn,|O2Q5qO2!#^{&g01G\S5}!uZ+!wR&!sS$~Q10Q5rQ2MQ5q!s:$!v~'g01HCS60!s]/!ta%2S61!~^'>!t9$Q1}Q5q!sB$!se/jS62!se+5x!u8&5|!uN$!sM+IPS63!sM6qQ3b!sM'!s[$!s:$1_Q5v!w4264Q!v>+!s@,HQ!v?$Q5{!sU35O2!wY$!t+'S66Q5}!sL37Q!v<&t!u`$?!v<0S68Q60!sY39Q!v8/2?!v8%!#mv$!sa-:Q62!sa3;!up,65!v?-S6<Q63!sT3=!sT,2?!#j=+!sZ+>!sk$!sC%!vO$!|/'6?Q!yw+38!yw%6@O1!ss'}!vV&38Q5{!s\,AO2!|K$!t0,BQ5}!sF,C!yk&!|z%0Q5nQ2MQ39!s7$!uo,DQ60!s[,E!sJ$!tS$!#ko$!s4$39!vT%!#^b$!sc-FQ62!sc,GQ6!#qe&6A!vN0HQ63!sN,I!sN,39Q2}!sN,J!s_$!s=$!vB$!#5T/6K!yi+!s>+!yg,!sQ1LO2Q31!v;/MQ5}!sJ1N!yc'g!u]$1!yc2OQ60!sW1P!ya031!v3&1!v32QQ62!s_1R!y_-L!v70SQ63!sR1T!sR,31!#87&!sV+U!sg$_!tC$!y[$!#H0&6V!y[,26!y[&W!y[+4r!vJ'6Q5{!s\,XO2Q4s!vF/YQ5}!sF,ZQ5V!vB$dQ2MQ4s!s=$!ua,[Q60!sS,\!v8$6!yS/!#HH$!vF$4s!vF2]Q62!sc,^Q6W!vB'X!vB0_Q63!sN,`!sN,4sQ4r!sN,a!s_$!s=$!yS&!#=:+6b!yR-!s=%!yQ/!sO-cO2Q44!v0/d!yP$!sI-e!yO'a!v3$4!yO2f!yO$!sV-g!yN044!v-&4!v-2h!yN$!s^-i!yM-c!v10j!yM$!sQ-k!sQ,44!#?o%!sT+l!se$_!t@$!#4$$!#A8/6m!#7Q+!s@,!#7Q,!sU2nO2Q2A!v@/oQ5}!sL3p!vC'^!un$A!vC2qQ60!sY3r!#7Q0A!#7Q%A!vF2sQ62!sa3t!vI-n!vI0uQ63!sT3v!#7Q,A!#D#+!sZ+w!sk$!sC$!vO&!#}O%6x!vI-G!vC1!sI'yO2S6zQ2J!v@/{!v@$!sI'|!v:'R!ub$J!v:2}!v:$!sS'~!v41J!v4&J!v4170!v4$!s[&71!v--y!v-/72!v-$!sN'3!v$-JQ2G!sN,4!s_$!s=$!|B$Mr0!#Vx%1Q12!#Y}$75p,4hid!s@,2ap-0!s%+Q!#Rq'!s%A3[g015dS76g01fES77g01KBS78!#KV$LTS79!s1%M=S7!#Kl%M^S7;!#ho$2S7<g01KkS7=!sw$HO2O3Q!sf$Q!s9&GO2S7>!s:1FO2Q!t$$Q7<!s:'?O2S7?O3!s$%Q77!sY1IO2!s7'!s_+>!t:3@O2S7@!s4'!#]Z$O2S7A!s{%g01JVS7B!s['A!sP'<O2S7CO3S7Dg01ONS7EO!#xj$7FQ3[Q76Q!s/~!s/@1TQ76O1!v6'!s$9S7GQ1D!sO$g01P:S7H!uW$!s+,g016PS7IQ1_f!uN$Jf=!sF'!s;$7O2S7Kf=g01PXS7LQ1_O1O4O4!sN,!sT-5O2S7M!sA,!sU%f=!sE&<O2!sa7!sL29O2!sJ%!t;,O4f1Q!u34!s`+3!sp:;!t>3!s<$8O2S7N!ts<=!s[%!uX:6O2S7Of4!tl,!uDB:!uD7O4S7Pg016nS7Q!s>$g017LS7Rg0180S7S!s;'8[S7Tg019:S7UQ7Ug019ZS7VQ7RQ!sL&Q7TQ!sB$Q7Vg01Q6S7W!sB::^S7X!sB:;BS7Y!y%%;mS7ZQ1!#oY%7[g01QZS7\Q!s<%1hO2S7]O4g01=ZS7^O7O6S7_Q1AQ7UO1Q!t29Q!t,'=7S7`!t,$wQ17O1S7aO2S7bQ7\g01RAS7c!sO%RdS7d!vs$[Q!sX,5Q!$%d%2O3!s=&3yO2S7eO3O4Q!t]$8S7f!t],!vI8!s=<!u>I!tH&15Q7a!#3T$gQ7\Q!u1$Q!u+2!#{f'2xO1S7h!u43PO2S7i!u40j!u4[!u%H!#tO%^O1S7kO1S7l!u9%m!u9$]!tV&S7n!v%O2wQ3OO1S7oO2S7p!sq$!s?'!vB'q!uY-r!uY[!tdS15Q!w:'S7s!uY0O8S7t!w1xmg01?@S7u!t;,!t6'g01::S7v!s|WQ7uQ7p!sw&g01>:S7w!sX7f?O6!uV%x!uVx]!tX$m!uQ2Q!uL;!tr9@O6!t5Bp!t50!uG%y!uG[W!yf:O6!yhJq!~A4mQ7sO3Q7p!}t0z!w9~[!w9aA!w9D!#3'$6O2S7{!t@0!uR%|!#6V~1_g024lS7}!tY$g!#9h%3aO2S7~O3S80!#6d;2wQ!#4v$O3Q7{O3S81!wY+!wVyg01<PS82Q80!w[4!xOY82!w5,S83!zUJ!s^%{!z?,84!uiF!sy@e!#8X085!suDv!ug\!z/%8O2S86!t?+7!saA86!sa$b!zY+S8!uhbp!uh0!sra!#As$!$7<K!$CV%5!s+`!$82+5Q7o!$7v2!s$eS89O2S8:!w>$!#=^&S8;!vHai!w<n}!y/$:!wE'{O2O3S8<!u#$g!t0K!{,987!#6N:BO6!s|/!to@{!#?b1!s$/S8=!s71!s$%g01?g!sz,VO2S8>g01@If0f2Q2\Q2ag01A;S8?O2S8@Q!$Ni%1A[f0f2O2Q8?O3dg01BG!|v$hf1O3O4S8Ai294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!$&`$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!$+g$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#uL$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H!s5$!t^%Hi2I4__p!sR%Ii2J4__p!sQ%Ji2K4__p!sP%Ki2L4__p!u0%L!#Y3V5xg01SGS8B!#ZY%8C!#Zp$f3!#]7'f=O2S8Df!#c^-8EQ!sP+6Q2HQ8Df8!sF/F!sC&:!#gt$8G!s6'f8!sK,H!s;&;!sK$!s3&!#u|%8I!sL'JQ2Mf<!#g?,f=f<O2fB!#]V'8K!#nm$f=!sI$fD!sK%!#^V-8LQ8IQ!u]'!t9&<!uZ%f?fAO2!sU$!ti+M!#_L$fGQ2Mf8!#_J08N!us+Q2Tf=!#>/$8O!vP,BO2f9O2S8!#kD'!#y/%8O!#|f,f;!sy,Q!tg0=!v/&!s]&f<O2Q1}f<f=O2O!$&^%fC!sK&}Q89fB!s=+D!s=+2TQ89Q2{O2S8RfCO2!sw,AO2fP!sY+!#p~-!s+GS8S!sSM!s+812<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0Q2!#~>%fdO!s0'V!vh%V!ye$f;fPfWfeQ38fVfOQ2!#rC&f:!$bJ4fdf@fUfXfYfZf[f\fifjflp+01\p+01ep+01ip+01kp+022p+024p+02SORS8Ti2M7__arithpB212Mi2N!#d+$B212Ni2O3Mr!s3%Oi2P2r6!s2$Pi2Q2q!s2%Qi2R3H4!sK%Ri2S3H39!s3$Si2T3H38!s3$Ti2U3H37!s3$Ui2V3H3!sg%Vi2W2r5!s2$Wi2X2q!s2%Xi2Y3H3!s3%Yi2Z3H34!s3$Zi2[3H33!s3$[i2\3H32!s3$\i2]3H31!s3$]i2^2r!sY%^i2_2q!s2%_i2`3H3!u$%`i2a3H2!u$%ai2b3H2!u$%bi2c3H2!u$%ci2d3H2!u$%di2e2r!tM%ei2f2q!s2%fi2g3H2!u$%gi2h3H2!tA%hi2i3H2!sM%ii2j3H2!u$%ji2k3H2!u$%ki2l2r!s?%li2m2q!s2%mi2n3H2!u$%ni2o3H1!u$%oi2p3H1!u$%pi2q3H1!u$%qi2r3H1!u$%ri2s2r!t3%si2t2q!s2%ti2u3H1!u$%ui2v3H1!ts%vi2w3H1!tN%wi2x3H1!sZ%xi2y3H1!t[%yi2z2!y8&zi2{2q!s2%{i2|2H!tr%|i2}2H!tq%}i2~2H!tp%~i302H!to$30i312H!tV$31i321r!s1$2i331q!s1$3i342H!vm$34i352H!tw$35i362H!tv$36i372H!tu$37i382H!t\$38i397__sat!ua%39i3:!s7&!tN%:i3;!s7&!tk$3;i3<!s7&!u0$3<i3=!s7&!uM$3=i3>!s7%!w_%3>i3?!s7&!tQ%?i3@!s7&!tn%@i3A!s7&!u3%Ai3B!s7&!uP%Bi3C!s7&!tx%Ci3D!s7&!tx%Di3E3z1!sU%Ei3F3H!s3&Fi3G5cstr!tn%Gi3H!s5$!u6%Hi3I!s5$!uV%Ii3J!s5$!s|%Ji3K!s5$!tD%Ki3L!s5$!t$%Li3M!s5$!u+%Mi3N!s5$!uL%Ni3O!s5$!ul%Oi3P!s5$!v4%Pi3Q4cst!x?%Qi3R3RX!sA%R!s+%i3S6heq_G!s<%Si3T!s6$RZ!s6$Ti3U7heq_usp!s7$Ui3V8!s7$to!s8%Vi3W!s8$argc!s8$Wi3X!s8$env!s8%Xi3Y!s}$L!t5%Yi3Z!s6%!u,%Zi3[5!tU$!s5$[i3\9heq_CHEAD!s9$\i3]!sz$LST!u1%]i3^!sZ$W!s5$^i3_!sG$STR!t3%_i3`!s8$VTOP!s8$`i3a!uD$pdu!s7$a!#=I%!$4G$3e!$Y@%3cO2S8Ug01C_S8VQ3bQ!$Um$!$Ts$!$T6$!$S3$!$RD$!$QV$!$Pc$!$OM$!$Na$!$N%$!$MI$!$Lr$!$LR$4pQ4oQ!$G{%~Q4{Q54Q51Q56Q57Q!$E6,59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ!$Aw&Q5PQ5SQ5UQ5WQ5[Q5\Q5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ5iQ5jQ5kQ5lQ5mQ5oQ5sQ5u!#Dl/!#qx%B!#tP0AO2S8W!s:'?Q7CO3O3Q7EO2!#rI+S8X!#r,&!#os6Jf3!#nT,3!#n{53O2S8Y!sM3!s2'S8Z!#pv$!s7,[Q!#n]%!#NOXgQ82!#NU%!#RqO!s%b3eO1S8\!#Qw4]O1!s$SS8^O2!#\X&d!u@02;O1S8_O2!s9-<O1S8`O2S8aO3Q8aO3!#aN'S8b!#R=_!#T$%!#R#&S8c!#S4`{!su2d!tla<!#\r/S8e!#Sps5O6S8fO7S8g!t&,!#\d\!zU%{Q!#b5$h!#Uv&!u\AhQ7ug01EJS8i!x{-6O2S8jQ1<O3S8k!#]&'!#Tu+Q8>Q8ApB21!#C5%:!s+$;pB012<!s+$=!s+$>!#QZ$!#Q#0}f2Q2TQ8^Q5zQ5zQ8_Q8`O2!s'$O2O2S8l!#K{%!~@$m!sX$f4O2S8n!s?$R!s?%o!#Ku+5O2S8pf7O2S8q!s=+Q2Tf5!#N;%r!$Eg$8rQ2O!#Ni+!#KHQI!#JR$2!$D%+!#J-&nfofwfxp+01XO9S8s!v/$MpB21!#HR$3!vA$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!vw$3B!s+$C!s+$E!s+$F!s+$!#;[$H!s+$I!s+$J!s+$K!s+$L!s+$!tF%N!s+$O!s+$!#;9$Q!s+$R!s+-S!s+$T!s+$U!s+$V!s+$!#<5$X!s+$Y!s+$!#>A$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$aQ10Q5pQ2MQ3b!w5&eO2S8tO6Q3teQ3SQ3uQ4!$Yr&1hO2S8u!s=$vQ3~!$lO0!$7b+f0O!#X4$5S8v!#<r~!#<r~!#<ru!#<u5@!#<~0=O2Q7CO3S8w!#<u5x!#<u8!$+$%2!#<h5!}B$y!$+e/!s2-S8z!$-`38Y!sH1{!s5/O4S8|!#=2`{Q82Q!#4s$8jQ14Q1:O1!#:K,}!#7fB!#9va!#9#%!$#x&!$8F%8~!tO'90!#n0}!#mM&S91!#9d:6O6O7S92!#fYK!#9J'8~!#9J$93!#fg1!#8SQ?!#8Y6_Q1}f0Q28O2S94!#8D%4O2S95Q8oQ8qQ1}f4Q8r!#7W?!#[s<!#7W;!#3[+efo!#7^+9!#TS$!#7^~!#7^~!#7^c!$~4-bO2eQ8UQ!#7]$v!#7]$xQ3}!#7F23w!#7@,97!#7@~!#7@~!#7@h!v2$!#6Z$!#6U+IQ1_f1O2S98!#5=B!#E@-!}Y@!#~r$!#KNW!%<:C!s%23d!#JxD!s$AS99O2Q7[O3S9:Q82Q!#Ex'!#3NB!yz&8Rf0O2S9;!zb$HQ99!$<|$9<Q2Tf1!#Ck$9=!#3,,12<f!$Xq&fxO2S9!}h$!~:~!~:~!~:i3w!~43xe!#BK3Hf0!#XG&gO2S9?O2Q3|!~>'!sU'f!sU+Q3bf0!sJ1!~_~!~_~!~_0TQ26Q3{O2S9@!$nX+3{!$j+'!ue%!#9}+S9A!$nX/3{!$nX39B!$nX/!sh0!sF$C!#4#<!$qK&9O3S9D!#DNP!#Cg,!#XQD!#U,D!#A`D!#T'D!#RR-!#5<D8h!$5O&fO2S9EO3S9F!#Cw23zO1O3S9G!#@5`!#@/08lQ8mQ8n!#Px+4O2S9Hf6O2S9I!{h&2Tf4Q3aO2!to&J!y44!#Pj_pfqfyp+01ZO8S9Kp!#4tnDi3b!#iK%!#h\$b!s+$!#53~!#53zi!w<$eQ9?Q8VQ3f!#?n~!#?n~!#?nj!#?k2!#N+$!~^,!#K6[9E!#\LG9EQ7uQ!#\-,!}@;!#ZN+3f!#6^$3f!#V5%S9Lf!#tu$!#=M~!#=M~!#=Mb9LeO2O6!#=I+}e!$Y'&O4Q!%Il2mQ1U!%Il1Q!%Ig+mO3O2S9MO!%Ig@!sM&NQ2!%IK'9O!sX09M!sB/PQ!%Ig19NO2S9Q!s=&3w!s7&R!#CB&NQ!tR$3|O2S9SO2S9TO2S9UO2S9VO2Q!%H{$9OQ9V!#?V&iQ43!~/~!~/~!~/gOQ3i!w8&!|6%iO2S9W!%,E0!sH%S9XO2S9Y!#9h-!~p&5v!sm+!%+L+i!$m>/!sk+ZO2Q9X!$4_+Q5}!sc,~Q10Q9YQ2MQ9X!$4i/Q60!sM+!$m/-9X!u2%9X!$m//Q62!s|,!$lY&9Z!$34,Q63!sH6XQ3i!sH+9Z!s:&1_Q64Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q!%$q16?Q6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ!$~#16KQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ!${816VQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q!$xN16bQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ!$ug16mQ6oQ6pQ6qQ6rQ6sQ6tQ6uQ6vQ!$rh16xQ6{Q6|Q6}Q6~Q70Q71Q72Q73Q!$p>?!$p6j!$j|+Q7P!#`\C!$bnD!$a&D!$^qD!$]cD!$[UD!$YVD!$X-D!$U|~Q!#GN+0Q!#GC$[Q7\Q!$UF~!#>J+!$Yv3!$Ss/!$I<8!#apW@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!#IE%B012J!s+$K!s+$!$FEW8EQ8FQ8HQ8JQ8KQ8LQ8MQ!$C,/HQ8O!#Iu%\Q!$Bu39\O2Q!$Bb'!$@l~!$@ljQ8Tp!#BV'2N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!sV%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$Nc$g!s+$!$@~$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$O5$q!s+$r!s+$!#wS$!$O>$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!$?n$!$@A$!$@T$!$@g$!$@z$!$A5$!$A`$!$As$!$B-$!#O'f!s+$!#Nr~!#Nrw!#=b&!$6'/jO2S9]Q8VQ3i!#x2~!#x2~!#x2u!$5B,!#Zb~!#ZbO!$/:C!$-Xg9F!#P|HF!#P|1O8!#[Hp!#t=%!$,1'HQ8r!#8?%^!#Ql$9^!$,2_Q!$+c~!$+c~!$+cl9WQ2MQ3i!$+c,9_O6Q9OeQ3SQ9PQ9UQ!$+X$9QQ9T!#P++!$+?~!$+?~!$+?z!#fr-!$&9C!$%Tf!$$oD!$#cQc!~4$3!#FP%`!$#cw94Q!$#O09^!$#OZQ!#~y~!#~y~!#~yviO2eQ9]Q!}s%Q!}s%RQ9S!}g,!#~f~!#~f~!#~f~!#~\l!#|S$!#<%'!#|SF!#|I$9<Q2HQ9=Q3f!#:h/12<Q!#|/~!#|/~!#|/p!{B1R!#|/'i!x@$!#|/0lO2S9a!#|/7k!sU+Q3i!#|/~!#|/~!#|/<9@Q9AQ9BQ!#zs=!#zf~!#zf~!#zf[9F!#zf&kO2S9bO3!}\$!#zPx!#z<'9J!t>$!#z2WQ!#yer!s+$!#yZ~!#yZ~!}c%!vl,eQ9aQ8VQ3k!#yb~!#yb~!#yb~!#ybhb!#OdHb!#ybTk!#yb%k!#yb'c!#yb~!#yb~!#ybjc!#yb$!#:|'S!#yb,g04S<S9d!#yg-O2O6O6!&J<'4S]S9eO6Q3SQ3VQ3Yg04URQ2iQ3U!&;M$9!$&twg00laQ3VQ1}Q4AQ3UO1S9gQ50O2!&1?9UQ9!&9,&9gO2S9h!&1J/52O<!}5'qQ9fQ1}!sW$6O2S9i!sz?9h!&2D'O<f?O4Q9i!&4X%4{Q4}fBO4!&3H+51Q53fDO!~;I5!uP$!#gx&gO2!~N[!&-|&|O3!$l:~?Q!$V,5!$V&2Jf1Q8ZO4!$Tm_8jQ82Q!$S4'!#=LB!#Q5E8j!srK!#51891Q8f!%:hM!u5/!#>De1}Q26f!%wj$f1!zw$Q10Q9Hf5!s:%3f4!#>L9!$9R=!%~R'50Q9gfJfLp+01[O!$~C$!#64qi3c6cstr!%$,$3!$xI$!#6Dp!#kL$SO!#kf$!#6Lq!s+$8Q3SQ3WQ3X!#In&a!we%f0!&X/,!#Il~!#Il~!#Il3!#Rn~!#Rn7!|eA!#H:$QO2S9jQ!$qF/9k!}PJ~!s^0!$P{I3Q!$P{$l!s3$af1!$Pe2!xj+fZO!%0f$!#?Y~!#?Y~!#?Yb!&a$,g04WHS9mO6!&od%!&]E%t!vz$!$:J's!&]2%!$Q-2p!$\3-n!#g4~!#g4~!#g4~!#<e2!$jx%{f4Q8zO4O4S9o!}#C!|G/!#Rq9;!#gQ~!#gQ1!%QZ'{O3S9pQ82Q!$h6y9l!#gQ-!%F9$!$O3$q!$h,w!#3#'!$h,/!$$>$!#h2~!#h2~!#h2fp!$\q1!s:&sO2e!#3$,mQ1U!#h:,!~m~!~m~!~m~!~m+!~P~!~Px!~B&`!~B~!~B+9q!#rn_!}b~!}b~!}br!#jL/!s:%9N!s:$!#VG$s!#VA/Q9eO6!#Vq+i3d1!u\%di3e3RX2pB013ei3f3RX1!s3$ff1f0O2n200100001012!s/$00!s`'g2G4!sR$gi3h2G3!s2$h!s^?0!s^$i2G!t?%i!sR+1!sR;j2G!t^%j!sR?!t^%k2Y!tR%ki3l2Y!t2%li3m2Y!sj%m!tjC!ujEn2T!t2%ni3o2T!t2%oi3p2T!t2%p!t2cQ1NfmO6!'-/6N!'-/$10Q2h!s+$l!s+$!'2?/g04Y>S9s!'4o+r!#CE%!&i>$2!s$%!s8$2O2!#pu%!'I?$!}e$}Q1u!#Cy+p,4H!s@$`fY!z$%1uQ1`!s_'LQ1U!'5a$ZoS9tQ1xQ1Tg04\kS9u!'5%$!sn$!&wT$LQ1UO2Q1SfiO6Q!sU$g04^]S9v!'8Y+S!'8/&!'6e%Q2fQ9ug04`OS9wQ1xQ2p!'6`$f0!sT$S9xO3Q1TQ9u!&B,$!t>%!tl,!sh%Q!sc1Q1Qf0O3S9y!sc69d!sW8!&~1$9z!&c`$!u<%!wt'!t1-!wC-!s`&N!tw&{O3Q!ub,!u_-!vc&bHS9|f0O!%g%$3g04d@!vM+|Q1SO1!sY0!'8z$f8S9}f!'BR%9}Q1W!s1,!'Od$O1g04gh!'N,,9~O2S:0!xy+!vO1!sc&UO1S:!sq&!t-$!sW?!sO%!sU09~!z'-3Q3S!sK0:!sG%S:2O2Q1Kg00^4S:3!xG&UO3Q8Bg04iVf2O1f0n!|>%!|V+!s+$3Q:1eS:4!t&&:2Q!s2+9~Q:4g04kEQ!'T00brk0!'8_&!&|<&limg04m>S:5p,3HspO7!$`X%!v`&faO6Q1WfeO6!wW&g04noS:6!sE$eQ!s/+!z72!}N&0!$a17!'<R%:7!$a02!''?,!s?0:7!s?1!s{&!'+Y$g050ep,1Af0!$Zt$2HQ2rQ:7O2g052a!xj%2O2S:8!~f01S:9!}a-!#99$:9!{K,!u>%:9!}T1!uY1:8!sr':!sr5:O2!vh0!sw&:!z_+3!#47+uspQ1!'+0'!'/G$54W!z{,O2S:;!t2+5!&v~&!&i~$g00CSS:<Q1xg01Y9O2S:=g055PS:>!'Ci$1_Q:;Q:=!tC7!'/1'57EQ25Q8]O1S:?O2S:@!vu&f0!sG%95Q!s?%A!vg+5g0!$Pj%!%PQ~Q!%+Y2z!%'S%:BO1S:CO1!s$aS:D!vl-4!';+$!'-H%Q25Q3`O1S:E!#wS%!#Iy}!#ImO!#kaHR!#ka$!$%}M!#Iq-!#_7z!%2R${!#_@%:EO2!$$Q1!#k@`!s|%DO2!#_[/!sz,v!u%\!%X}o!%4U:15Q:B!zuE!s$CS:F!%XS'!}o%G!w+%!v0,!$A6K!uo~!uo-!~%gHO2Q:G!&=M+7!#O=D!{H$!$6/%!~E,1}Q:D!#oa$!#5{%Q:F!vg$f2!#5n$2!s:$H!s:$O!$N,4!%7_%3uspfVfWO!%ol$!#O-v!#NzX!$MT{1}Q:@!&}>'1!&fU&!#9-$e!sN$!$\`$dQ:=Q!#:D$!s\&Q:=!wA&=!sV'!#BV0_Q!&/o%5:gS:If0Q1W!&/s%S:J!sC%Q:If1!&02'!wV-5!#CP6_!s[,0!x]$8?!&'%$!so&!#I:$!sp:!sd0!sP,f0i3q2HzpB013q!#=M%!#B+/!}K$!t~/Q1S!t56e!#IN6uQ5MQ11g05<_S:Kg05>RS:L!'X\$5@E!u5%:KQ!s:+B8!#BV$MQ:3Q1Kg05CkQ1xf1O2S:Nf!$v\'i3r1m!u'$r!#JB:uQ!sl'Q:NQ1U!t~,01!'HQ$!u]%!tz+!sU0W!sU1!#J;<!sf,!uA2EeO3S:OQ1=!}N'!#Ah$1SdS:PQ1xg05GXf2!#D$&Q!sG%f0O2S:R!$0y$:R!}p$!sA&Q!s]'IK!s]'!s$%S:S!#Ec%!wj$!so&!vR$Tf4O2!'^j%!zN&K=S:Ug05L:S:Vf1O1!#Cr'!z]'W!#3%&i3s1apB113s!v+0!#O:EuQ!ur%!ti2:T!z;$S:X!'aC$:Y!sB'UQ!t\%!u#$8?O3!#sJ-!tNB!xa,!tB-!t%5!{^,!t&=!#G61!y;4!uK;W!w,'!v\,!u/6!y]8Q!s+$}Q2mQ9x!&p{$2U!'T}-:Z!#OB8!sY%yO1Q!sH5!s{,!#P/$!sG1!'L3$m!#N?-O1S:[!#tM-O2!#9f$f0!sd,!$H\&2U!#:&-!s[1!sS4!#~A&!uO%f0!sJ13MQ3R!#F&~!#F&tQO3S:\!#hrE!#Ey7!s%%!$>?2!$2;,Y!$2;a!#~:%!&\m'!%^Y$:!&Fc4!#DvE!%oL&8~O3S:^Q7~!#By%!sE$:^Q:]!&Vx,!#hdL!v$-}Q3Q!#@8%!%Cb%1f2O2S:!&S~$Q2HQ:_f3O!$Sd1!#hV-!$#G,!'0V,!%\_&T!$-n$!#@`_!#@T~!#@T]!s+$d!'a=/9mO6Q:[g05M2!'g$:O6!~[$QO1g05NcQ!+/052O6Q9zg05P^!#_J$!s8$!#_B0!#4/%{!sm$Q<!#51'!#AB%=!#Zr%Q1=Q11Q1=f0!#:a&27?!':x$G7S:`g00TGS:a!#;Q&bO3i3t1bpB013t!sr%g01e[S:c!#<2$aPS:d!ss'1b<Q2>O1S:eO2!s;%Q:`Q!sv&4S:f!tP+!t`&!#WJ&3tg0!sH$gQ13!#`7$3!#8w$!#Zy$3f2O1!'P6$Q!#XE&f3!zk$!s/$1O2O3S:h!zV%!sI,2f1!sI%2f0O2!sc&3f3O1!sA$!&Ej&:iQ:h!sB&4O1!t$$!sB&g02ORf2!tJ%f0!#hd'0012!#_T%i3u2b!#i^$ui3v2b!#i^$vi3w1n!s1$wQ!uO4:ipB113u!s+$v!s+$wf0!+#p+Q!w$$Q:d!'dO&>O2S:jg05RoS:k!vy$aO2S:lO4S:m!#8]&:Q5z!#@3&jO2S:n!s4'lO2S:oO2Q2O!#9G%!vC%G!#[n+S:p!sn'>!sH/!s}%f0Q!sf+!sX'g01W!+8/'_Q:<!xa%g00HgO1O2!'1<,5Q8\O!wn&q!sY8K4!sY&Q44Q25Q19!sV'r!sV8MDO1O2!'YP%O3S:s!sM8O6!sM&env!sM$t!sM8Ph!sM%2L0O3S:u!sK8RX!sK%1WO3S:v!sJ5!{S&Q6yO3S:w!sh5V8!sh&GO3S:xO2S:yO2S:zO2S:{O2S:|O2S:}O2S:~!#PY$:qQ:~!wS2Q2>!wT/S;0f!sO+0Q:rQ:}Q!s:%!s1$10Q:sQ:|!s:&!s1$10Q:tQ:{!s:&!s1$10Q:uQ:z!s:&!s1$10Q:vQ:y!s:&!s1$10Q:wQ:x!s:&!s1$!yP%!%<\$!t{4f0!yP2!sU'zQ:p!#?[~!#?[tnO3S;1Q5Sg01Em!s;&oO3S;!'Nv,6y!#;k&S;3!%]sD8O3S;4!#@98!%@lK!%D2N!%C6~!%C6B!%BdEQ!#?|+!s%-!$Ne1!&;n+@!&;n/!$O42!'2-&8W!'2-+!'2B'@O3S;5!&<V8!$OZ4!%~d57Q7MO4!%~k'8yf7Q7OO4!%~G67!sh;KO4f7!%~U-!s41!#E\C!s=:!'$PO3OO2S;6!&pe>15Q7kO1!#7=%;7!s`'_O2S;8!#EV-!#edB!u#b{!tt68~O3S;9!tb&7hO2S;:!tbO!t@?;:!&on0;!&ie`;8!&ieP!$TY;!vEAbQ82Q;!&pZ&!&hmP;9!$4X1!%F<fQ!~68!&cv'4!%TA'f7O2f5!%T4,!sJ+2!sJ,3O2f7!sJ-!sG%7!%Z;$;<Q;<Q1!%i4&6!#eX$6!sW$!&`+&5!so&6!sk,!s+>!%ERIf0f4fOf3!&]~5PQ2Gf9fUp+01cp+01hp+021O<pB!%EG7!%Cy-!%Cs:!%Cg$!%Cy-!%Cs:!%Cg$!%Cy-!%Cs:!%Cg$!%Cy-!%Cs:!$W#$!%Cy-!%Cs:d!s+$!#i=^!#i7~!#i7^2:Q6zQ2OO2g01h_!s3%!#@b~!#@bk;1Q5SQ;2Q!#@2=!#?}~!#?}~!#?}~!#?}0!#@$+7Q7C!#?_'g01N<S;=!s1&e!t7$>O2S;>!&?9$;?!&?R0E!'KI+!s7%BO2S;@Q8W!'HT$Q!'JT$!t;-!#@Z1!s\%DO2S;A!#@y'!tO$Q;>!sE'CO!'MY+;@Q;5!t''!#Af&!te,!t#%!y@$7;Q2=O1O2Q!t%%A!t_/!#AgIJf8!#Ab$8!s>1Kf8!&AE,8!#At;8!#At78Q7N!s]%!#At,8!#Bl+!s?0!#B%~!#B%$b!#@$+;7Q!'Dy/!#AK~!#?:+!#CA1{O3S;BQ!#A@l!'Eu%{O!$&Ve;8!${C/!tfa]Q82Q;8!srJ!#CGD!'4YD!'30-!$~f[;BO!$&:F;B!%OL;!#B{j!s+$CQ!#5::!'$N68O2S;C!'$N-!'$K1!sM%2!#C/78f2O3Q2Mf7!#]&%}Q1h!sy%DQ!'$e'9!$<y';DQ1}f8f9!#3{$!%%E&;C!#wJ$;C!%Q;J!#Ca[!s+$Cf0f4Q:ofOQ2G!#Cm8f9fUf{p+01^p+01_!#Cv2@!wa$!#Cv~!#Cv~!#Cv~!#Cv~!#CviO3O6Q:of1O6i3x3_H5pB013xi3y2U7!s2$y!$TQDz3_H!$U2$z!$TRD{3_H!#jF${!sSE|3_H!#h\$|!sSE}3_H!#h}$}!sSE~3_H!s3%~!sSD402_HpB0140!$VVAsQ:nQ8VQ2>!#GZ~!#GZk!#yfY!%8vX83!#99A[!%8LM5Q!'n'&OO2O2!%8Ae!}X~!}X`2O6!#o]&mO2g01iBQ:jQ:lO2O6!%%k%dQ1!#t7,Q:fO3e!#tw'_bQ:dQ:e!#l@'3!sm$njQ1x!s@24!$La%!sp,bO3eQ1bfU!s@'Q1b!$2Q'T!+m_+2!$,Q&!#wF/!$3f%Q1dO2S;EQ:R!$'$$!#v~&!sR1:RQ2G!sG+!#jf~!#jfsPO3S;F!$'CZ!$J>=!#]rA!$Ef/!$C,Ef0!$`;$!%%7&GO!'2b$!|G~!|G~!|G@Q1dfQO6!z{+}Q;E!zM'b!$AR+_Q1h!v:'Q1h!$2`'!#XA~!#XAkF!#7ew!#I^D!#fk+!#7I;}!vv$h!#7A~!#7A~!#7AFQ!,2e%fL!$ib%!,2t&5VL!$-5,f1Q1}Q2Rg05X?!s>-g05Z3Q2QQ1@!zH$[Q1]Q1[g05[]!$`|$!$;c%g05\9Q1=O1Q!,68%f]!%0m%!sZ&Q1=Q:3!s[$f1O3S;!#K7%Q2:Q:T!+;e%!&<<'i411ppB114!$g`%!se-Q1]O3S;HQ8B!si,!$CA$2O2S;I!ss,!$e;84!ts@!tg%2ag05\US;JQ2Q!$JT'!#L/+!tf/!tY+2aQ!sV%!$Ka&!tN_Q:Uf!$E92!tNE:Uf2!s[2!tSL!$pC02H!yD'Q2RO2!$pP+!#4B1!$@Y%RO2!,;C%!#4M~!#4M~!#4MM!#br=!#{t7D!#{45!#`I>!#`7&!&zV-!#z@,f2!s2-!sg2M!'8u/7!#`L1!#{r&O4!$`nf!#zF$yO!&yF'9!#zG$K!$A~+3NO2S;L!#\`g{Q82Q;K!srJ!'g~a;LQ!%OP8!v6F]Q7{!$Cu$!%N%1!#wz|!}>%5f6!$]T+1Q2H!#w#+0Q8pQ1}!sI%!sG%5f4!$Dl'!&ag$f5O2!#ZUdf0Q2SQ2WO1Q2V!#ZN4Q1u!#3o%2RfTfUfl!$}&%O;p!#<u~!#<u~!#<uO`fYO6O7g05^F!#<K$!$^D3=!#9z'`0p!,::4f0O6!$Vr$;MQ!$SU,!#9o'!s;,;I!$Sj,!$U--3!$Wg3!tB+aeS;N!t>,!#<J$4O2O3!sm+75Q1zf5O1g05c_Q4UQ3]Q4T!&S;%S;O!$C3';P!s/'!&E+%S;R!yn33s!#:l%!u{2!uT,X!ue&S!uP/f3!uO'!t&'!t#N!sq1!$YT$;T!vF8!$YQ'Q!uC'!t<B!t0'g02<VS;UQ2aQ;TQ2a!&Qh$f0Q8BQ5Yn0113t00020000i421epB0142g02EmQ8?!xV%Bg02\4!t|,!wV%3O2!$Z6$!u$44!$ZP-!#?~&!x>45!x>66O1Q!x%,!s+/!#>=$213di432Hm!tv$3!s+$!#?;$s!%#?<!x81!$[=$!$d:&Q!x{7eQ3SQ4vg00d1f0g05dAO2S;VQ!#U5$:!$ca';WQ;!$bP,113w!|J+!|A%f0!$`+&;X!u^,1!zv$f0Q:5!%%o,php,6entryw!%%}%5rdrawf1O7S;Y!t60sQ4vQ;VQ2\!uT$WO2!&v@+!tS%;XQ2\Q75Q;Y!sC0sO4Q1vQ1xQ1z!~V-!%28&!%#b$!,AD%5g\S;Zf0O1!&wJ%12!%2o$!{<6!sb1Q!s]%Q1Q!s^'S;[!%$U3;[O!%1n5!sm7N!tM0!u+0g05iYS;\!u$%j2S;]g05jnS;^!#K3&ke!%0x,;_O2S;`!%5a/g05l\S;aQ!sZ&!$2Q$;ag05mXS;bQ:5O1!sC+3Q;UQ;aQ!s>+aQ!tM$Q;]f0Q;_O2!un$i441k!za$4g05nPQ1_Q;!+]K&g05nl!%/oHQ:5O6O!}7$!+^2+;_!tU%!s8,1_!tT+!th'!z<$!wI+5g05on!sH1!+\I&2!$VJ5g060L!,:+-O5Q;_f0O!#ll$d!v-'!s8-!x3&!tV&`!w~$eQ!'yT+60j!#II$8?O3eOZi453AB2!vC$5i463AB1!s3$6!#jq10!#gl2i472B4!sR$7i482B!~k%8!s^Bdi492!t?&9i4:2!t>&:!s^E;2I!t>%;i4<2I!t>%<!s^?!#j8$=2I!t>%=!#j81!sR6>2I!t^%>!sR?!t^%?3M!'zG$4?i4@3M!'zc$4@!t`EA3M!'{G$4A!sSEB3M!'|'$4B!sSEC2M9!sR$C!ubED2M8!sR$D!sREE2M7!sR$E!sR'1!sR<F2M6!sR$F!sREG2M5!sR$G!sREH2M!xn%H!sREI2M!wa%I!uREJ2M!x$%J!sREK2M!x#%K!y6Bso").
Qed.

  (* [comment removed for export] *)
  Theorem init_cfg_eq :
    init_config segs apc ph sp brk0 mbase rdraw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.
    (* [comment removed for export] *)
    unfold init_config, cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.

  (* a worker (A1 split): the run's list is segs ++ vsegs (Run.run_segments).  A tail that reserves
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
