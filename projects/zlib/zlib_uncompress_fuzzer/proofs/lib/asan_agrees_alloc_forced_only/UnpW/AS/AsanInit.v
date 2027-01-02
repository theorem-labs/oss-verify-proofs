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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCeil.  (* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import Zify.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#&#XC;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v5~!v54hi!v5<3add!sC=pow!tv~!tv4alI!vY+!s<$5Logic2eq00I!x'?0!u9<6modulo!xi@1!uZ~!uZ/3uE0!uW83and00!tT|=AsanPlanSound3APS2uE!uj~!uj/2E0K:!t8r2AS:AxSymExec33AX24expr02!uJ~!v`&2AP4V_S1!|A=div!tU~!tU1!ug~!ug-6V_ARGC!t:~!t:0ENVC!v`~!v`0L0!t8~!t8,3V_W!t7~!t7,5V_BRKC45stdpp9bitvector;definitions;bv_unsigned!#5m=N!|]~!|]/3V_G!v:~!v:-e_sp0!#:m~!#:m/E0_sp!~h~!~h1PC!#9N68eq_ind_rI!y$@2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop01C!#8H~!#8H$6edenot!t8~!t8'4mkMd!utHmulop01!#;>~!#;>/!w-~!w-+5mkAlu!y;E7mul_div!#42@7Z_to_bv!#<5<mulK!#D::!#<l<6of_nat!tu;?!s<2;StackLayout=block_pad_len!shWClaunch_string_bytes!snW?!tX%head_size!ud+5!uc$8PeanoNat3Nat!#F]%!t5W;!t5%items!w129Datatypes3nat!#Ld-!sE71C!sE;6length!sF,5Lists7ListDef3nthI!sb;4list00K!sFA1!#?|~!#?|+rseq_zC4!wO&9micromega;ZifyClasses7rew_iff!sMB5mkrel!#7V8iff_refl!siEappI!w\@0!sjB6!sj$2!|Y34Znat5Nat2Z7inj_mod!sI>9is_nonneg!sK83N!sI?!}l+4of_N!t}69SatDivModCZ_mod!sn&!su'!sWBdiv!sW2!tN;>pow_po!tvD2lt!#N}74True!#Q:=:pow!t&C7div!w3$!#P-7not!s`<=mod!u4$bound!sMAneg!sM25!vW$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!}YB2I!wo5:ZM!zR,!tv$!}q$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!sOK4!sO67EnvRing3Pol!#[I>1Z!u0M5!sOK7!vVN2!sRN1!sRN!v3D2!sGC!v676VarMap1t!sDB1!sD@!zB7!sD,!z475Tauto8GFormula08I!wQC7!sQ'!#6x6!su%5eKind!#;9<uni!t\?4kind!u`8!t|37!sJF4K!uHL1!x$>5PExpr!sI8!st13Op2!|#/!us8!sF=6option!y\@!tZ&!sIF3!sIE5!uHI5!w1F!sqJ!tcF7!yr<8B!t<&!sH6!}i-CZ!sT$Checker_sou!zO?bool!#Bb>!sF$1!t@A=!t@0!sR6!}?&4f!|&5!#;E$5Fals!#<O>9mod_small!wSF3C9!#MDt8AgentLib7u64_li!#QGw?!#NQ+Sound4AX2S7u_mul64!t?~!t?4add!t?~!t?3:!#U9$!vt~!vt5:mkMd_!#VY{!tB8;mkAlu!tC&!#\#~!#\#'e_p!#r[=sub!#4?D4!tx~!tx/add!#OQ~!#OQ+escale!#a]~!#a]-len_av!t<~!t<4e!t<~!t<09gap_range!x#~!x#/_atr8!uS~!uS/5u_sp8!#Nk76!#eK$!tW~!tW/8mb!w'&!#[II5State=mmap_base_min!sb]ax!sbQ9page_size!#`l73and!#`m=3min!sC<8min_spec!$#&8or00I!#E3B!#J$F6!tP<<eq_decidable!#dY@7Prelude6bv_eqbK!#kfC1K!#Vx<1!#@`wPropExec4getr!{4~!{4/2R0I!#jT~!#jT-0!#mJ~!#mJ&ridx!#5U~!#5U'9init_regs!$/O=N00!#k^@5!zM$!~1QA!~1$round_down_Z!sfQ>stack_max!~v&!}8D:!sJ<!#S$$2!sjF!#3k=eqb!vDA4BvWf!#M'A!#e/+!#k|5!t1$!#FI~!#FI/ridx!#8r&!#3J0!tb$2lt!tz?6eqb_eq!t}~!t}1>!t}%oundtrip!#4#~!#4#,<!#K&%!#~b$!v,>7eqb_neq!#>979False_ind!yWAD!#uU%_obligation_1!#kvA9not_morph!tI87iff_sym!{=3!#l>2iff!sI>6inj_lt!sH>8inj_succ!w_~!w_/=!#5-'_nth!$#7~!$#7&sr_ge!#Tn~!#Tn1!uR$ok!t?t!vn47if_hull!#H]~!#H]+img_lo!t:~!t:2hi!#ZvxsanAcct7A!#}g%!uG{!$BC46allowA!va~!va,8vis_cos!#Vw~!#Vw+8STK_WMAX!{[~!{[&5LIMIT!t6~!t6&9if_shad!$L_~!v`-:!t:%_off!#f<<prod!#f<>!sF$1!{8~!{838pagedown!|T~!|T4pageup!{>~!{>3TOP!uV~!uV3E!uV%_minus_!w#~!w#%!#=40;!#4Q$_init!#C0~!#C0-model0_facts!#K0P8m_halte!#Z:~!#Z:-6!ty%I!tsP7FdEntry!$B0<!s^95m_fd!#:=~!#:=27fds_std!tuTti!sZR;vm_reserved!x`Tvmmaps!$9Y;3app!szK3RunAsegments!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!#U+Q!s^$materializ!w@Tvm_limit!s]Q6vm_brk!s[Q<vm_start!saY!#cU'!#Do~t:eager_usedI!}[~!}[25cs_ok0!$Qm~!$Qm-5SINV!t;~!t;1argH!t;~!t;1FULL!t;~!t;09brk!#pI~!#pI18BRK_ASLR!#gn~c9u64!uK~!uK+!#@',bytes_initK!}%~!}%9!$m'~!$m'-<!#Xo+!#VCu!#Xn6!t;$!zW~!zW,4a_ss!#m#~!#m#%6se!#BQ%!t:~!t:&5s_log!y3~!y3/:!y3$kn!y1z!#]g8know_ok!#Ea~!#Ea12Mr!zN~!zN,2k!#Qp~!#Qp3fds!vf~!|x3f!#ChK2Fs2F!#E^Q4m_f!#3;~!#3;+8a_tidse!$Sr82ex!#~F-!$\?06Forall!$|9~!$|93=resx_entry_okI!#qX8e0!$so~!$so+6n_resx!uu~!uu39sum_size!y3~!y3-:!w4$!#fH~!t>19MBASE_MIN!#Q8<fs!#Y2~!#Y2-:vto!$6R&!#n,~!#n,'!yc~!zw2p!t:~!t:'!vf+=!y\,_!%2:-!#3n1!$1&,!#3n82!y'=sn!$@>~!$@>+3KHI!#gh;:comparis!$51$!sLF2!#ySCe!v3C!#G_~!#G_-7!#6w$q!t=~!t=/8!t=$len!#}~A;!$lt%_r!$BH~!$BH/!ti%sum!z0~!z0,5a_y!#xg}!#9Y4:maps_matchI!#B&~!#B&+map!#=G~!#=G-a!#b+$!vl~!vl27hole_ok!#][~!#][14seps00K!t@~!t@8!$ANw>BackingAlgebra6ivs_wf!#bY{Ceil!#Ol$sp_ok!#4''!#6z$4List2In!u_~!u_'5iv!u^~!u^$E!u^,_!s1$model!#6C~!#6C,3inp!ve~!ve'!#uU$_!yL&!#6C~!#6C1hull_clear!tD~!tD34atop!#PwP:vm!xk%s!$>:~!$>:-7u_!%=q~!%=q%!#9S&CEIL!#9Q~!#9Q+TOPMAX!x\~!x\36in_ivs!#=;~!#=;'5mki!%RS~!t;07am_kindK!uP~!uP33!t;~!t;44!y<~!y<38amap_den!uW~!uW42!y>~!y>1bas!$cw~!$cw,am!%?PN!#6\$>page_in!#VC$!$#rR!sc$!uW$!#V|~nInit8if!#\E~!#\E&!#8S'=!#]^'_app!#BE69app_nil_!#hz~!#hz+7a_totsz!#o9~!#o9%2e!%\a~!%\a+5a_brk!v\~!v\0eage!wq~!wq-8a_!#zI$K!$,W~4MInv01I!zY65NoDup!$i4,!sB51!$/C~t=!~x$allowedbI!u}~!u}&!#lP~!#lP23hid!#;f~!#;f2in_ghost!%4yC!%L'~!%L'+3NX0!$,/~c8wrap_mem!w'~!w'3;iv_disjoint!#8;64incl!#;dP=vdso!$@6\kerne!tAR8!tA$top!$E9P;K!t:$Build!$E=R9in!ty+!#jU56eq_sym!szQC!u='!#UL-!#<p6incl_appr!sD=!%R\$!tLO@m_channel_reader".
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
    pose proof usp_lo. pose proof usp_hi. pose proof len_av. pose proof len_ev.
    pose proof pad_range. pose proof gap_range.
    pose proof (u64_range brk0) as [B1 B2].
    assert (HL0 : 0 <= L0 <= 131071).
    { unfold L0. pose proof (valid_argv_str_len argv 0 Hva ltac:(destruct Hva as [Hl _]; lia)). lia. }
    unfold uE. cbn [edenot E0 ev nth vals0 V_S1 V_S2 V_ARGC V_ENVC V_L0 V_W V_BRK V_G].
    rewrite !u64_lit by lia. repeat split; reflexivity.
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+5|p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001^S10g002:S11g002XS12Q!s%|g003=S13Q!s%Lg003bS14O1O1S15O1!s${S16p,3uspO2g004GQ!v6$65S17!s>%Q11!uJ73Q!tk'8O1S19!s2%:!s{';!su$6RS1<!sg'!sU&=!s6$!uc/!sB,>O1S1?O1S1@O1S1AO1S1BO2S1C!su%og008]S1Dg0097S1Eg009US1F!ty:!s}&GO1S1HO1S1IO1S1JO2S1Kg00:5S1LO3g00:Sg00<>S1MQ1DQ!s~$<YS1Ng00>GS1Og00@1S1Pg00A[S1QO1!t_$CES1R!vE@!s%2I!t_%S!s,%T!wK,U!s/'VO1S1WO2S1XO3S1YQ!ta'Q1NQ1OQ!tR$CbS1ZO1O2Q1RQ!ut0UO1S1[O2S1\Q!u_%]O3S1^!sm8ELO1O2p,4argcO3!sJ8G8!sJ&env!sJ;Hd!sJ%2L0!sH:JN!sH%1W!sG:L7!uE&g00MbS1_g00NLS1`Q1SO1S1ap,4brk0O2Q1[O2O3!si5Nj!t2&GO3O2!s$'S1bO2S1cO2!tF$YQ1c!sa/g00PSO2!{i&3S1df0!sL'MQ1^Q1bQ!s:%^Q1bg00R>!tH5SlS1e!wU5!x4$f!t~$S1g!y~$UVS1hg00V4S1iQ1aO1S1jg00VWS1kg00W?S1lg00WkS1m!tm%YUS1ng00[=S1og00[iS1!t'$1S1qQ1PQ!zL$3S1rO2S1sQ!s^']SS1tQ1lQ1nQ1oQ1pQ1JO1S1u!sZ$Z!sZ%v!sD-[O1S1w!sD$e!sD%xO3S1yO2S1zO3Q1j!up'_Q1af0!vT,i201bpB0120Q1h!sO$k!tH$m!vA$vO2S1{!s4'xO2S1|O3S1}!sy2!s\'sf0O3!t+,!t#/g00_<S1~!sT$o!sy'qO2S20!s4'!v0&2S21O4S22!t48f0Q1}!t4;Q!t/3uO2S23!t/-!}3$S24O4S25!u=922!t8,|O3!t:LwO2S26!t:-!yp$S27O4S28!t:AQ25!vZ$!v\>fS29!s_$WO2S2:!wI:!tb&f0Q21O4!t'+Q28!u@>!t#&JO2S2;!t#AQ2:!t$$S2<!tA64O4!t8H[O2S2=!v1:!t#3Q2;!t$$S2>!t;07O4!t8<EQ1FQ17!t#&2<O2S2?!t51!ss,Q2=!st$S2@O3S2AO2S2BO2Q1<Q!#;;%SO1S2CO2S2DO2!t+$DQ1Ef0!|V,11z!tM$1S2E!tP7>O2S2F!s4'@O2S2GO2Q2DO2S2H!sy+!s[&2?f0!sD&!uS01!t%+g00`LS2I!sx':O2S2J!s4'!z6$K!t-+L!t-2f0Q2H!t-AQ!t%,;O2S2M!s4'4O2S2N!t%+O!u14L!t2,!uX'!t9L=O2S2P!s4'7O2S2Q!t9+R!t9;Q2O!vM+!t9@W!sh3!tK$f0Q!vJ+!sw+Q2R!sxGJ!sx8Q1W!sy,S2S!t<3!v]'!t3J[!uo4!sx0Q1J!sy,S2T!t6,Q!t+1!t3@X!u@;!vy+!tK'!t/&Q1[!t0,S2U!t3G]!vM<1XO2S2V!ss&W!uV2!tR,!t6Ig!vP4!sx3Q1]O2S2X!t?&Y!uJ+!y`3!t6@!t#-!si-Q1gO2S2Z!t&&[O2S2\!s3&!tD$^Q!#3''2V!ty-!|C$]!t;:2\!sP/Q2V!#=_-!sP1X!sP2!t$&[O2!sX3g00`iS2_!sQ&!#JY&p,5CHEA!un$!#9f$`O2!sx%p,4STR0Q2`O3S2aeS2bQ2aQ!si$g00aCS2cg00acp,4rseqp,2spp,3top!#F-$v!#Ei$pp,6execfnO6S2dO1S2e!t2,1WQ2eO3S2feS2gQ2f!t/%Q!t&$be!sp;3S2hO1S2i!t|-LSTRQ2iO3S2jeS2kQ2j!ss/cm!tw+!sz/O3S2lO1S2m!sq,!v2%Q2mO3S2neS2oQ2n!sr/e1S2pg00eT!ss22S2qg00fTS2rQ2rg00g3S2sO1O1S2tO2S2uO1S2v!uw-GQ2vO3S2weS2xQ2w!t6/gRS2yQ1iQ1`Q1H!sl%zg00h2S2{g00hNS2|Q2zO1S2}Q2rQ2sO1!ta&g00hnS2~!sE%30O4O2S31O1S32!tM,2L1Q32O3S33eS34Q33!tN+Q2yQ2zQ2{Q2}Q2s!s}&Q!sp'5O1S36!sp/0Q36O3S37eS38Q37!sp1}!vB,39O1S3:!x&-envcQ3:O3S3;eS3<Q3;!sd5argvO2S3=O1S3>!sd-argcQ3>O3S3?eS3@Q3?!sd&1_Q1a!zS%O2S3A!s[-utopQ3AO3S3BeS3CQ3B!s[12s!sZ$D!sZ,3uspQ3DO3S3EeS3FQ3E!{v+iNS3G!yx&!#K/$!v5&RZQ!s?/3S3HeS3IQ3Hg00k:Q2w!xy-1F!ug$qO1S3JQ1=O2S3KO3S3Lg00ka!tl$!~P&O1Q1Ef0i221x!~B$2!s>-!tb%lF!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%_!tP&O2Q2v!#A%$!sz%3KO1g00ldg00mIS3M!tR'!wa%c!sR/!s]/M!x-+f0O1O2!s>&2uQ3Kg00mhQ3M!s%&!sw,p!sz&2c!#A0$nNQ2qQ3J!sr&3JO2Q2tQ1=!wp'=O2OBO<O<f7O4S3NQ!vG$o1S3OQ!{R%PQ10Q1LQ32O2S3Qg00oVS3Rp,3apcO1!sD%g0109!s9'O2S3SQ3OQ2dO1S3T!sg&2eO2S3UQ3OQ!{b%V!t$'6O2S3W!s?$!zY$X!s?'>O2S3Y!sq$hO1S3Z!sq'iO2S3[!sX$!{q$\!sX':O2S3]!sX$lO1S3^!sX'mO2S3_!s?$!y3$`!sX'JO2S3ag010WS3b!zb&1WO2S3c!sJ%!#8W%2S3d!s[&!sE%e!s4'fO2S3fpB1000!s+%S3gg011HS3h!sx0iQ3dQ!s_,XO2!s\1jg0129S3kQ1=Q1BO2S3lg012aS3m!sX$!{7$n!sf'BO2Q!s?&C!sq3o!sK'!sY$pg013=S3qg013YS3r!t/%f1O3pB0000i242Ha!y{$4S3sQ3pQ3q!si'!t'/!sF$tQ!vI,[O2S3uQ!v;,!s7$v!s4'\O2S3w!tj1x!se-!wF$y!se-!s7$z!s4'KO2S3{!se1|Q3bQ!~=$f6O3S3}Q3p!x='!sV$~!sP&40Q3bQ!#?F&4!zk&Q2ZO2!s1'!s?$!s4+[!vd243Q3hQ!#X0&44Q3fQ!uQ,g!sT35Q!x$%2CO2S46Q!wp+2C!wp+!t@%7!s_18!w6&!w^%2C!w^,!wX&49!sH&4!wP14:!to$!#^H%4;Q3wQ!v[,]!to3<g014=S4=!zT/4>g014^S4?!#5D$Q1WQ1LO3S4@O1!#7a/!#AZ%fO2O3!sy'Ag0157S4B!sy0C!zV'!s4$DQ1M!vY$m!vj$WO2!tg'S4Eg015^S4!#\B/4G!sR$!tV$2!sc$!s4%f!x#&f!s?$!sk,Hg016ES4I!sk0JQ4@!uI'X!uI$!sV'Kg016kS4L!sV0M!sV-f!#D,+!sY%N!#Ip&fQ1EQ4=!w;,OQ!vX,J!vX&PO1S4Q!s<'\!vX$XQ1F!s\,R!vc/SQ4B!sA,T!v['!s4$UQ1M!x?&4R!y]%4R!sB$!uv,VQ4!t%-W!sf$!tY$2S4X!v^'J!sf%10!sf$!v^0YQ4I!sf,ZQ4P!u1']!vV0[Q4L!sN,\!sN,4RQ1\!sN,]!#L0%4R!vK%f7!|P&^!vJ-[!vJ&_O1S4`!#<X%8!vI$!#J;$Rf8!#d9$2Q1F!s2+!t4,aQ4B!s=&S4b!vS'!s4$c!vS,1Ff9!s<&d!v]&d!sq&!so'eQ4!sK,!ze%[!v\&g!v\'[Q1Ff:!sJ&h!vf&h!vf2iQ4I!sK+jQ4_!ub'Rf;!s<$!vl0kQ4L!s>&S4l!sT-Ff<!s<$f<!sS,mQ1R!s=&S4n!sM&=!s6&o!zR&!#NW$1!#Oj&!w2+2D!w2&pO1S4q!s<'!sT$2O2S4r!w=&2DQ1RQ4r!#O8&1F!s3,!tZ'Q4B!s;'Q47!w//!sx&3O2S4s!#5@%t!w:&t!sl&!sj'FQ!sI&Q3m!tn&2S4u!w5&2D!su,4O2S4v!su&w!w@&w!w@0Q4IQ!sI&Q4p!w;+!sg&5O2S4x!sD%!wF,Q4LQ!s<'!sZ,!tC'6O2S4y!sD&y!sZ+1RQ!s<'!sT/7!#UP'EQ!#6[+!wa$zQ!{B'!#6C,!{F&!sO0{O2Q1\!{F/|Q!#6T+!sI$}Q!{?%3w!zQ$\!{,2~Q!#6D+[O2S50Q!z~0\!#6<%\!zt151Q!#67+!s^$2!zJ,4{!zq/53Q!#62+!sQ$4!zu-\!#62155!se$!#5W$!z^$!#Hb&56!~f-=!zZ%57!#9d&!sM$!vD%=Q1R!s\,8O2Q3K!vA-59Q4B!sF,:Q3n!uf$~Q3mQ3K!#F^$!u^+;Q4F!sS,<!v5$!tK$!#9Y'=!t,$Q10!sc$!vC0=Q4I!sc,>Q57!t{&58!v@0?Q4L!sN,@!sN,3KQ3J!sN,A!s_$!s=$!yK0JO2S5BQ!#93&!yK1J!yK-!sO$CO2Q1!v00D!yK-!sI$EQ!#99$3{!uY$K!#9105F!yK-!sV$GQ!#9%-1!v-&1!v-3H!yK-!s^$I!#8\+5C!v10J!yK-!sQ$K!#9W,K!yK3L!se$E!t@$E!s%Pg017QS5Mg0181S5Ng018]S5Og019IS5P!sI%:2S5QQ1EQ2r!s%RtO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO2S5bQ!t\%5`O2S5cO3Q5OQ!tz$!s?&2sO2S5d!sM'WO2S5e!sM-g01:[S5f!s1%;DS5g!s1&eS5h!#~`$2S5iQ!ul>5aO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO2S5qO3S5r!tn'f!s+$!t$'5jO2S5sO3S5t!sH1g!s+$h!#~[$2S5u!sX'UO2S5vO3!sU:V!sU%w!sU'TO2S5x!sU3!tN+SO2S5yO3!u`'tO2S5zO3!s$'!vx-!s`12rQ5pO1S5{O2S5|O3S5}!wJ05nO2S5~!s:1^O2S60!s:1]O2S61!t41!ud+VO2S62O3!tM-xO3S6!to+O3S64!xn4!#]+$O2S65Q5d!xh1<CS66!s1&lS67Q1E!|r%68!sR$S69!ss4rQ5{O1S6:O1S6;O2S6<!sJ'!xH+b!w%:_O2S6=O3S6>!sH&!tM$Q68!sH'XO2S6?O3Q62!uM,!wBA6;O1S6@O2O3S6A!t~06:O2S6B!s:'|!sd-eO3S6C!t+%g01=US6D!tb1!v+%!$-3F!s%~!s%:VO1!s$kS6E!s95F!s5-2S6GQ!|F-!v=0[O2Q65O3S6H!sE'!yI46@O1S6IO2S6J!sB'~!y8:lO2S6KO3S6L!sH360O3S6M!tT7WO2S6N!sj'YO2S6OO3Q6?!yZ/!xX&>AS6PO2!s$1Q5MQ5Ng01>mg01?Y!s|$!w4+>O1S6QO1S6RO1S6Sg01@:!t9$!#og$1Q!vb$2Q14!#4,,5O1O2O4!z{>5oO2S6TO3S6U!uM'!sQ'6?!sZ1wQ!#4J$!sh2RO2S6V!~Z%WO3S6X!|=1!wT,q!s/'e!t[:mO2S6YO3S6Z!t:$!s$%S6[!u6-!#5-&6T!x7,!#4/&Q!|O,!xz4!wt&GQ6VO3S6\!s='!}Q+!x~'!xe,!tc%kO2S6]!u$4bO3S6^!u?:[O2S6_O3S6`!tM1NQ62O3S6aQ5v!y03!u8%!y/+!v`-!wa+=!s/'0Q!w,%!w/%!v?%!#6x-!uM+6K!tO18Q!#<j$!s:%a!u6'v!w6-!vf0!#471T!y{$5z!si,5!si'd!sS3!}y$2!t#-Q!{\03Q2~Q5NO1!sA$2|!s2$g01@[S6b!so$!s+3g01A9S6cQ1EO1f?!s;,WS6dQ1Ef<O2S6ef?Q!sJ&O4S6fO4f4!sl'!sa1Q!s\%?O2S6g!s\1hO4O4f2!tR1!sd&6!sd0>O2S6i!sd/O4S6j!t2,!sR-:O2S6k!t81l!sa1O4f1!up5!tJ+5!sv0=O2S6m!sv1nO4!tJ89O2S6o!sR1pf8!tJ/f3!sX07O2S6q!ss8;O2S6r!ss1s!u?3O4g01B5S6t!s;$g01BSS6ug01C7S6v!s;'CbS6wg01DAS6xQ6xg01DaS6yQ6uQ!sL&Q6wQ!sB$Q6yg01EAS6z!sB;eS6{!sB:FIS6|!yI%G4S6}Q!#?R'~g01GWS70Q!s<&LO2S71!u8$H>S72O7O6S73g01H^S74Q6xO1Q!t79Q!t2'I@S75!st$GO2S76Q70g01IcS77!sG%JFS78!vs$~Q!sP&!#8<$?O1S79O1O2S7:O3!sC'3Q1GO1S7;O2S7<O3O4Q!th$8Q!t`+!vQ8!s=<!u6>Q71g01JiS7=!v2'[O2S7>!tC&S7?!tD'g01KPS7@!t2ZL4S7A!uv-3Q7;O1S7B!uv%C!t?+D!ssBCQ7=Q!to+!v6_z!uAV>Q70Q71!tL'6S7EQ!y?GQ!y/$Q!y&$Q!x}%7>!v,06QO1S7F!v,%GO3Q7C!xj~!xj%Q7=g01L[S7H!z_$!xp%=O2S7IQ1aO3S7J!w_+K!tR+!xsYQ!xn,!$Q%%2S7L!t,&!scBL!xc$J!xc~!xc?J!xc4M!xcJ!xW23Q18!un%NO3S7O!y%4J!sP,6R!sP%PO3Q7L!xye!~$,!x-d6SO2S7Q!y0+R!saBQ!}ik!|{L!w5+2!#3m%S!vk%T!w8-OQ7Q!|p~!|p+Q6~!vH+U!|Ro!#6:&V!t,+W!sfBV!t]0!wO_3!wOJC!{I3!#;K/!~c&XO3S7YQ7V!wU~!wU-!#5<$WO2S7Z!vY+[!w`gT!su+\!sVBT!{y$Z!#5#~!#5#=Z!#5#3]!#:d[Z!x>'4O2S7^O3S7_Q7T!#4_e\!s_D!wYF!#@X+`!uYJ!s^%N!u5+!zJ}AQ76!tm+a!t4C!u7-7D!te^!t8E!u/G!|H,b!te,\!teH!#7`E?O2!z#$X!t4&!szf6QO2S7c!s}$^!u3+d!t$a<!|W0!sr`!#4E%6O2S7e!y20!zvJ!}K%_!s/'Y!#>t$3!tp$6!{4-!s$Cg01M>!t7,yO2S7fg01M`f0f2Q2_g01NRS7gg01O2S7hO2Q1DQ!s6%Rf0f2O2Q7hO3dg01P>!uL$Lf1O3O4S7ii254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!$>c$9i2:4__x!$@2$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!$4M$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%F!v4$!s%L4Pg01P]S7j!#t+%7k!#tF$f4!#vq'f?O2S7lf5!$%8-!$,6+f;O2S7mQ3m!$'Q%!$#z+_Q!s~,n!s~&6!#~>'f@O2S7of<!s~/!$&,+f!zo$pQ3mf6!$%q1p!s~-!$'R0<O2S7!$'R+fAO2f7!u-:AO2S7sQ3mfA!u-1!tz+?!tz,>O2S7tfB!sr/!$3_+fBO2S7uQ3mfB!#yU/Q!vn+B!vn,:O2S7vfC!sr/DQ1MQ!sh+!$8/,Q4@!ud-!$Hy%f>!st'Wf;O2!sq0!t_%CO2!$<W'fDO2S7x!sF%!sL0?!sL/GO2S7y!sL6@O2Q3eQ!sB3!tW$Df?O3S7zQ7z!s8'!$$\$7{!sd$6!tK%|!#{4&!u+'!vO$}!v2,CO2S7~f!xU$fE!uC'!s+~!s+1128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0f2f@fGfMfTf?f[fNQ2NQ2Kf1!#~3$fFfUf\f7fDfEfKfLfRfSfYfZf`fafefifmp+01Gp+01Kp+01Op+01QOQi2G7__arithpB212Gi2H2r5!s2$Hi2I2q!s2%Ii2J3H36!s3$Ji2K3H3!s@%Ki2L3H34!s3$Li2M3H33!s3$Mi2N3H32!s3$Ni2O2r!sL%Oi2P2q!s2%Pi2Q3H31!s3$Qi2R3H30!s3$Ri2S3H29!s3$Si2T3H28!s3$Ti2U3H27!s3$Ui2V2r!t@%Vi2W2q!s2%Wi2X3H2!u$%Xi2Y3H2!u$%Yi2Z3H2!tN%Zi2[3H2!sZ%[i2\3H2!u$%\i2]2r!s2%]i2^2q!s2%^i2_3H2!u$%_i2`3H2!u$%`i2a3H1!u$%ai2b3H1!u$%bi2c3H1!u$%ci2d2r!sf%di2e2q!s2%ei2f3H1!u$%fi2g3H1!u$%gi2h3H1!u$%hi2i3H1!u$%ii2j3H1!th%ji2k2r!tZ%ki2l2q!s2%li2m3H1!t4%mi2n3H1!s@%ni2o2H!u#%oi2p2H!t~%pi2q2H!t}%qi2r1r!s1$ri2s1q!s1$si2t2H!tz%ti2u2H!ty%ui2v2H!tx%vi2w2H!tw%wi2x2H!tv%xi2y7__sat!tU&yi2z!s7&!ts%zi2{!s7&!sY%{i2|!s7&!sv%|i2}!s7&!t;%}i2~!s7&!tX%~i30!s7&!tu$30i31!s7&!uP$31i32!s7&!um$32i33!s7&!v2$33i34!s7%!xQ%34i35!s7&!tx$35i365cstr!sy%6i37!s5$!tA%7i38!s5$!ta$38i39!s5$!u%$39i3:!s5$!uI$3:i3;!s5$!ui$3;i3<!s5$!t7%<i3=!s5$!tW%=i3>4cst!w_$3>i3?6heq_G!sD%?i3@!s6$RZ!s6$@i3A7heq_usp!s7$Ai3B8!s7$to!s8%Bi3C!s8$argc!s8$Ci3D!s8$env!s8%Di3E!s}$L!t5%Ei3F!s6%!tr%Fi3G5!tU$!s5$Gi3H9heq_CHEAD!s9$Hi3I!sz$LSTR!s8$Ii3J!sZ$W!s5$Ji3K!sG$STR!t3%KQ2Yg01Q:S80Q2XQ2DQ!$f>%!$e;$!$dL$!$c^$xQ2wQ!$a2$!$`F$!$_f$!$_-$!$^W$!$^&$3IQ3HQ3NQ3LQ3PQ3QQ!$Y?,3SQ3TQ3UQ3VQ3WQ3XQ3YQ3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3gQ3iQ3jQ3lQ3oQ3sQ3tQ3uQ3xQ3yQ3|Q3}Q40Q46Q48Q49Q4:Q44Q45Q4;Q4<Q4OQ4SQ4TQ4VQ4WQ4YQ4ZQ4[Q4\Q!$I53!$R`'81!$@\'!s:$7Q2ZQ1F!sF,!$Hn-83Q4B!sA,4!#@L-Q82!$D$$82!$@S085Q4!sv-6!$@P/!s[$10!s[$!$:'-87Q4I!s[,8!$?z,g!$:$-89Q4L!sN,:!sN,82Q1f!sN,;!$p$%8!$CX$>Q4AQ4CQ4EQ4GQ4HQ4JQ4KQ4MQ!$O}2zQ4|Q4}Q4~Q50Q51Q52Q53Q54Q!$AC156Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q!$>Y15BQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ!$;rL5MQ5N!#{f,!#}-'!$$s&62!#{R,!s/%!$4l&6V!$%,/zO3S8<!#{t,5OQ65!#{z38!$,l$8!#}J'!$#p'1!tA4!#~}1ZO2!$-j28!$-~%!#}<,!#|?,!uU=!$'S,!u&'!tx-!$/O05\O2S8>!tc36OO3S8?!vO3!sF,2O3S8@!sF'V!un$!ts4!#~+6!#{/6!#{5/9!#yl/8O2S8Af9!#zR/9!#z=55O2S8B!sO/!s[A!t<&!#~e'o!sU2!#~F1q!t$=!#}U4!u@3!tu-6O2S8C!tuA!sO$3O2S8DO4O4Q!#|;%!#ZxR!#elJ!#Y[$!w/$E!#ew6G!#z++!w'$F!#`\,S8G!#\gZ!#n@C!#deI!#m`~!#m`1!v>57>Q7QO3!#cih!#l~C!#{UH!#lA~!#lA3T!yH7^O3S8H!#zR~!#zR+AQ8E!#`O&8I!t4C!#de-\O8O8S8J!thZ!t;Fb!vcJ!#r$-2Q!#tM%8K!uM+L!tx%M!t?D!#cG`8F!#cG/S8N!su`!#c?$!wd-O!{FC!x[GH!#d6&!uAAH!#~b3!s$5Q7fQ7ipB21!#Qe%!#Mz$!#aA$!#a9$!#a1$:!#a}$!#au$!#am$!#ae$!#a]$!#aU$Q!#?p=!#\@'2!#Y4+9O2S8Pf3!#^$97O2S8QQ3m!$gm%!#^$4!#`|'[f:O2S8Rf8!#^$9!sE$SQ3mf:!#^$9:!tf,5O2f;!so-7p!#\]+<O2S8T!#Y~-Q8QQ3eQ!s;2!s{&f7!%NO&f:Q1LO3!#\M%:!$\k$!#G;$7v!#G;$7v!#ah/!s+\!#[]U!#[9%Tf?fFQ2N!#[0'U!#[+%YfZfafef~!#Zx'IOC!yB$G!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#jh$g!s+$!#\U$!{F%j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#k:$!#Vr$!#W'$s!s+$!#kC$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#\T$!#\g$!#]:$!#]M$!#]`$!#^$$3!#U'$!#Us$!#Uh$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!w^$3!#Ra$E!s+$F!s+$!#S-$H!s+$I!s+$J!s+$KO3O6Q2]Q80Q2\!#RQ~!#RQ]bQ!%?2&8U!|E&2XO2Q!$}[+Y!|F1S8V!#S/B!%#4&7O3Q40Q41Q43!#S?e81Q83Q84Q85Q86Q87Q88Q89Q8:Q!#Pp2!$qq$Jf8!$qq'!#m/&8P!$qQ/8P!~y&Q1F!s3,!#5A+B!s;'!$qQ2!#3Z%S8W!#T#%W!#nT1!sI+Q!$q<5Jf;O2S8!w@'Y!#T6%Y!$q<3!sI&!$q<3J!#6/$!%&i$!$q<1!s<'!$q<2Jf=O2S8[!sD%8[!#m:+RQ!s<'!sT/>O2S8\!s>+!$uf'8O2S8]!vv2!sA%9O2S8^!w$1^!w$/!s3%S8_!w'2^!w'88R!sU&`!w'&`!w'4!sI&!w'7[!w'%a!sj&b!w'&b!w'5a!w'57r!vy7!s<'!$u74!vy$c!t9&dQ8c!v|0c!v|/7!$wb$S8eQ!#X\~!#X\~!#X\0!s%5!#V?15cQ6=!$[>/dQ!$hv$!#VO'=Q60!sH26?O3S8f!sK-!$cS&!$cH8v!#Y9-!#VT2JO3S8g!s='!$[B&6TQ8@!#Wn3!$Z:&!$\O$!s:2!$Vk+!#Z&5!$Vq-!y$$h!$a+,IO1S8i!#Z',!tl,<!s:,!$gZ&6Z!s8'!$ll'!$gl&!$gS+0!sp38>!u%28h!$YY%!$[#7O!#YL0O!$a61!wf0!uk&>Q5dO!#[>9s!t]3!$q7$!sh+!uf+1!tI4!#ZoW4Q6l!$V_$j!$Xn;5Q6f!$W'38A!$Uu-f7Q!$YY$!$X=A?Q6s!sq%!s`+?!sO;n!$Wg-p!$W34!#Yq~!#N/+!$@_:@!#On$j!#Yv+HO2S8k!$I5~!$I5&!$D+H!#Ys~!#Ys3F!#Ys6:O3!$Cqg!$C9D!$VJI!$Bd-S8l!t][]!v3\ZQ7cO3S8m!#Yv0S8n!tZ[!$TZgX!#TfG7X!#Tf3S8o!u/[!$S_Y2!$ol%S8pO3S8q!$S_>!$YZ%8rO3Q7X!zFf!w3h^!w3I^!w36s!w3~!w3,!#5>+9O2S8tO3S8u!w-7GO3Q7^!$WW~!$WWNP!#]b'v!sVBP!#5u3S8w!#5x~1!$R~08qQ7P!#hb~!#hb'!$ZNG!#hb~!#hb3V!u}-u!$Z6g7W!s_D!yTE!$ZX+8x!u@J!#cy$t!#7k,y!u:]D!s_C!$R3P8p!te+O8S8z!teZ!t8GF!vW+{!u:N7WO!$R6\!t8F!$Qa,D!uz%|!y<`8k!#kE1}!z3ae!vZ0!t{,!#5U\!#7B$^Q7XO3S8~!#9[G8~!#9[490!#kU6O!#ke~@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!$M^Q!#j['3Q17Q7lf4!#l93!#k;'!#l/75!s^$o!#k4/!$J3%!$Mq&!$J3-!$J#'7!$Gy+9O2S91!$Me5!#mQ&!#Z$/!$MO'8c!$ME+CO2!#mO0!$NM,8O2Q3mf8!sm;\!sm,DO2f9!uw47xQ3mfD!uw:!$M6'[fAO2fE!#n}9EO2S9!tW$E!#n}9!$K''JfBO2S93fF!sr-92Q3zQ!$L{19!$Lt,FO2S94!sE07s!sE,IO2S95!sE1uQ3eQ!s;3{Q7|!#^Y,7fCfDO2S96!#^W$9!$R20!s+~!s+7!$L]~@fNfUf[fbf?fFf\fcfG!#pS'MfT!$L[9gfhfifjfpfup+01Wp+01YO!#pI$Gi3L2!$By%Li3M2q!s2%Mi3N3H4!#mb$Ni3O3H4!#mu$Oi3P3H!#mR%Pi3Q3H!#me%Qi3R3H!#mx%!t,%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!#r:~!#r:~!#r:~!#r:L5i3S!$HS%!sC%!vU$!#rQ~!#rQLWQ80Q2V!$E|~!$E|~!$E|=!#h{L!$FNL^Q4aQ4bQ4eQ4fQ4iQ4jQ4kQ4lQ4mQ!%e2$!%e$%!#iw~!#iwX!#dU$!#d9'5x!#dU&!$?g&5z!#d^%!#cp%!#e/2!$@X'!%Du'62Q6W!sX&!$CR1!#h@+!%B^&!%Q7$!s:%_!sC4!%Ty,xQ!%FT$!#fn1!#eMJdQ1Ef4O2f7!#dv0Bf7!#dv0!$>n,7!#dJ7!s<+q!sU22!s401!scA!tL%C!tL@!$@2H!$>e\!#`fC8L!#F?AK!$|Lj!#`cK!$>e-_Q8K!#QwM!$:,D!$8UD!#KlF^!#Ju2!t<;!$8Ra!#Tt$!$u#';O2S97O3Q7AQ!%8u$7IQ1`Q1AO1O3S98!teK!$9Bf7_!#LpG7_!$9BC!#LYdQ1!#Ki?!$9-,7O2!$9'0!#K8$!$q'%!#K88!$8y'Wf3!$pl1!#GI$4!$mk$8S!#EK-!sB&5!$ma$!sB3!t#$8f5!$81'8!$81+7f8!xZ$Q1C!%jh%6f9!$8C-91!#Gy%1!#Gyb!#G=If0f2f?fT!$l7-Uf7!$8%&p+01C!$8+'H!$81$@!x3$!$81~!$81~!$81~!$81~!$81z1FQ2!$/#%80!s1%!$89~!$89]!&Q^$!$8$&V!$86/W!|91!#E>%8UQ8V!sb$\!sb0\!sb0!&501!$8iD9!$8iG!#F+~!#F+D!$5F$Wf?O2S99!$2W%!$5F-Wf@O2S9:!$5F/9:!#3~%Q1F!s3,!$5C-!s;&!&'s6WfAO2S9;!$3#$9<!#4y%<!#Y\04FQ!sI&!$5M27}!s`&=!wp%9=!$5C3!sI&!$9H3WfCO2S9>!xT&!$5M/!s<'!$5M2W!#Wk$?!sD%9?!$5J-!s<'!sT/EO2S9@!s>+4=Q!&X$$7l!s:&FQ!$9O%!$=N3!&YK-@!sD'8_O2S9A!wF1A!sg'1F!s3,!wF0!s;%!wF3!t0/A!t0+`O2S9B!vt&!&>u%9C!s|&!wV-!sI%!wV3!sz%93!ss&bO2S9D!ss&E!wi&E!wi4!sI&!wi0!vG&~!vG+!$:%%O2S9F!s;&!wz1F!sk3!uY1!tR$G!tg&dO2S9H!s3%9H!x50!s<&!sg5E!vB+e!&0}/!sE&F!x14!s>%GO2S9I!wy1I!uA&!vK$!s3'!wy0!s;%!|A7JfHO2S9J!vt&K!wi&K!sl&!wi-!sI%!$Bm8IO2S9!&D<%9M!w`&M!w`5L!vs3!$Bm&JO2S9N!wO8N!wO5!sZ%KO2S9O!w<&O!w<0O!w</!sT%L!w+5[!w+:[!w+%!$Fi09!$Fi-9!$Fi69P!w+<[!w+%Q!v@&!&A/%9R!w+5Q!w+<[!w+%S!sj&T!w+&T!w+5S!w+9[!w+%U!w+8U!w+9[!w+%!#;?%9V!w+0V!w+3[!w+1!#WV~!#WVBp-0p-0!s5$!s%X!$Ba2|!#V\&!%tX&!%qB'5b!#X1'!$=m8!$=M'BO3S9W!s='r!sx4Z!t%-tO!$?F4!tcFYQ6KO3S9!%w]'!$D/$!s+%9X!s2,!tj2!&&n-!s%+8iO1S9YO1S9ZO1S9[O1O1S9\!$Bb-!s^$9[O2S9]!s:1ZO2Q!&%H&!v5-!%wR'!%wi'5!#Zb+!%~&39\!%s}$!t|19]O!&0D99Y!tk-!$F/'!w;+!%v{'!%xo4!%xd'!%xV'!%~Z+!#];-!$D7?O!$D;7!$BzO!#[7/C!#\i%BO2!%uP-kfC!#[3/C!s]2!%u''i!sO1!$Cl4!t<8C!t<$!%tL'e!t<;!#\t$A!sE/!#]9+!sp$@O2!tP3!$DSA!t'+r!uZB!s6+g!uZ4C!t$Am!t$23!sU1o!uF0C!uF0A!uF7!$Ed~!$EdF3Q!'<|$!{`$!$E[O!$5O~!u0:!$=c+:!t~$!$5bg!$=1C7Rg01Q]S9^!sE7fEO6!tM_!$<OI!$@>>A!v'%Q!v'~!v',WQ!u~:F!u~~!u~-!$?66!$Mc$!$JNN!$ET~!$ET$!tp%V!%#/%!$EA=9!}3&!$E>O!$CW~!w-%m!u'7:!$C>~!$C>R8r!$4YHr!$R2~!$R26!$C818r!$C8~!$C8&!#j8FG!#j8HG!$Cb~!$Cb7P!$Cb0G!{pO!$T;C!$S%[8v!s_+!$C$F!$Ac[!$A6O8vO!$A6~!$A6,!yhGc!wn+!v>F!$B#C!$ARb!yW%FQ!#t:&!#t#4!$@2H!s$/!$@>~!$@>8i3T5__x16pB013Ti3U!s5$!t@$3Ui3V!s5$!tI$3Vi3W!s5$!tR$3Wi3X4__p1!s4$Xi3Y4__p2!s4$Y!#R4b!$AP1~!$AP6TQ3m!&ka%!$>W45!$>W+DO2f=O!$@,8=O2fG!sd,!$?}'a!#YI'fEO2f>!se:>O2fJ!se6Z!se,FO2f?!se:9!$AS$9!#YT0!sm+17fAfBO2!ss,GO2f:!ss4!$DR&!sl999!sf,H!%0h1!%2M-HO2S9_Q3mfH!vr:D!vr,CO2fIO!$BK295Q3mfI!$BA9IQ17Q9GfJO!#yq3yQ3mfG!#yq9C!s^$@fHO!#yj2KO2Q3zQ9_!s<%!sB&95!$BW+JO2S9`!sE1!$C=,O!t<'!sB'4Q3eQ!sW27y!'+j'fN!sW2!uP+!#zV+I!#zV3JO!#zV,17fI!te%a!#_C%a!x#0!s+~!s+[!$C~ypB113T!s+$U!s+$V!s+$W!s+$X!s+$Yf0Q3mfM!#`9$3mf!#ic$!%j=%NfUf\fbfif?fFfMfpfcfjfq!#}4'Tf[!$Df=nfofufvfwfx!%6U$Dp+01Fp+01gp+01hp+01iO!#|K$Gi3Z2r!#yo$Zi3[2q!s2%[i3\3H5!#zT$\i3]3H5!#zg$]i3^3H4!#zD$^i3_3H4!sZ%_i3`3H4!#zj$`i3a2!%b-%ai3b2q!s2%bi3c3H4!#{=$ci3d3H4!%b6$di3e3H4!#{]$ei3f3H4!#{p$fi3g3H4!#|'$g!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$FN~!$FN~!$FN~!$FN}!s+$Si3h!$FT%!sC%hi3i!s7&!sN%!u@$!$Fe~!$FeLQf0O6Q2Nf2O6Q2Kf6O6Q2Pg01RAS9bQ1[!$F|~!$F|~!$F|9!#d5%!#d1+!#_,$!#^{'!#WU:`!#DaA>!$7l1!#Cu:Q1MQ3vQ!%eS$!#8j$f!%pJ$!$2h$!$/t~!$/t~!$/t+!y_$MQ9bQ1J!yS~!yS~!ySs8x!ySA6~!ySOz!yS$J!yS~!yS~!ySHJ!yS$W!#4$~!#4$~!#4$qb!#4$AZ!ySOe!yS$W!yS~!yS~!ySHGg01SfS9c!'p$%!s;$FQ9c!'qA%!s6$?!s6$:Q21!s6%Bg01UWS9dQ2>Q2@!s;$!'r612AO3O2Q9d!s3&!s^$6g01WHS9eQ1O!#Mo$6Q23Q!s6&J!s6%0!s6'W!s~%|g01Y<S9f!s;$oQ!'{E,4O6Q1{Q!sA,!'{~+!sA$s!sA-!'|u+!sA$zg01[0S9g!sF$lQ1vQ1x!sA%!'w{$!'},$rQ1y!u?%!sO+!s9$!sO$dei3j2U!w|%ji3k2_HpB013ki3l2U!#UV$lf1f0O2n20110!s#$12!s/&pB012xi3m2U!#V8$m!sR=i3n1a!t7$ni3o2H!yk%oi3p2H!y}%pi3q1!xV%qo").
Qed.
  (* [comment removed for export] *)
  Lemma u_e_pd : uE E0 e_pd = usp - usp mod 4096.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&3sp%1p%2p%3p%4p%5p%6p'2p'3g0000g001^S10g002:S11g002XS12Q!s%|g003=S13Q!s%Lg003bS14O1O1S15O1!s${S16p,3uspO2g004GQ!v6$65S17!s>%Q11!uJ73Q!tk'8O1S19!sx/:!sr$6RS1;!sd'!sR&<!s6$!u`/!sB,=O1S1>!s2%?O1S1@O2S1A!sr%og008]S1Bg0097S1Cg009US1D!ts:!sz&EO1S1FO1S1GO1S1HO2S1Ig00:5S1JO3g00:Sg00<>S1KQ1BQ!s~$<YS1Lg00>GS1Mg00@1S1Ng00A[S1OO1!t_$CES1P!v?@!s%2G!t_%Q!wB1R!s/'SO1S1TO2S1UO3S1VQ!t^'Q1LQ1MQ!tO$CbO1O2Q1PQ!un0RO1S1WO2S1XQ1HO2O3!sd8ELO1O2p,4argc!sJ:G8!sJ&env!sJ;Hd!sJ%2L0!sH:JN!sH%1W!sG:L7!u?&g00MbS1Yg00NLS1ZQ1QO1S1[p,4brk0O2Q1W!uG%!si3Nj!t2&GO3O2!s$,S1\O2!tC$VQ1\!s^/g01\eO2g01^OS1]!v_'XO2S1^O3S1_f0!s\%g00R>!tA5SlS1`!wH5!w|$a!tw$S1b!yk$UVS1cg00V4S1dQ1[O1S1eg00VWS1fg00W?S1gg00WkS1h!ti$0YUS1ig00[=S1jg00[iS1kQ1TO1S1lQ1NQ!z9$3S1mO2S1nQ!s^$Q1iQ1jQ1kQ1WO1S1o!sO$`!sO%pO2S1qO3Q1e!uB'YQ1[f!vt$^O3i201bpB0120Q1cQ!to$_<S1rQ1[!s|$!t0%lO2S1s!s4'!tV&2S1tO4S1u!t'2Q1fQ1gf0Q1qO3!t6&!t1/Q!t+3oO2S1v!t+-!w#$S1wO4S1x!t+8Q1uf0!t+8g00_fS1y!sQ$!w]$z!sh:!tT&f0Q1tO4Q1x!t|:!sq%!xH${!sqAQ1z!sr$S1|!t,0wO4!t&7CQ1DQ17!sq'|O2S1}!s4'!sy+{!sf$S1~O2S2!w~$;Q!#6B%QO1S21O2S22O2!sv$BQ1Cf0!xI&11z!t<$1S23!t?+g00`LS24!t6'zO2S25!s4'tO2S26O2Q22O2S27!s{+!ty%f0Q!tQ$!t>%!uD'1!uD,!s~,{O2S28!s4'wO2S29!s~+:!s~2Q27f!s~>T!sU3!t8$f0Q!ty+Q2:!se=W!se8Q1T!sf-!sx+!ts'!su=U!su;!u9-!s8%W!suGb!tl<1UO2S2;!vR&<!s|+!t6+!s{=7Q!sV-Q1bO2S2=!so&>O2S2?Q!y&+2;!tP-!xQ$>!sz72=!sM/Q2;!#3K'!sM%g00`iS2@!sF&!#>y&p,5CHEAD!#8Z%2S2AO2!sm%p,4STR0Q2AO3S2BeS2CQ2BQ!si$g00aCS2Dg00acp,4rseqp,2spp,3top!#:`$v!#:C$pp,6execfnO6S2EO1S2F!t2,1WQ2FO3S2GeS2HQ2G!t/%Q!t&$be!sp;3S2IO1S2J!t|-LSTRQ2JO3S2KeS2LQ2K!ss/cm!tw+!sz/O3S2MO1S2N!sq,!v2%Q2NO3S2OeS2PQ2O!sr/e1S2Qg00eT!ss22S2Rg00fTS2SQ2Sg00g3S2TO1O1S2!yG$VO1S2W!uw-GQ2WO3S2XeS2YQ2X!t6/gRS2ZQ1dQ1ZQ1F!sl%[g00h2S2\g00hNS2]Q2[O1S2^Q2SQ2TO1!ta&g00hnS2_!sE&`O4O2S2aO1S2b!tM,2L1Q2bO3S2ceS2dQ2c!tN+Q2ZQ2[Q2\Q2^Q2!u`'Q!sp'eO1S2f!sp/0Q2fO3S2geS2hQ2g!sp1^!vB-iO1S2j!x&-envcQ2jO3S2keS2lQ2k!sd5argvO2S2mO1S2n!sd-argcQ2!y+$oeS2pQ2o!sd&1YQ1[!zS%O2S2q!s[-utopQ2qO3S2reS2sQ2r!s[12s!sZ$t!sZ,3uspQ2tO3S2ueS2vQ2u!{v+iNS2w!yx&!#?h$!v5&RZQ!s?/3S2xeS2yQ2xg00k:Q2X!xy-1D!ug$RO1S2zQ1<O2S2{O3S2|g00ka!tl$!~E&O1Q1Cf0i221x!~B$2!s>-!tb%lF!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%@!tP&O2Q2W!t#$!sz&2{O1g00ldg00mIS2}!tR'!wa%D!sR/!s]/}!x-+f0O1O2!s>'VQ2{g00mh!sI$!s%$!sw,Q!sz&2D!#;R$nNQ2RQ2z!sr'zO2Q2UQ1<!wp'<O2OBO<O<f7O4S2~Q!vG$o1S30Q!{R$31Q10Q1JQ2bO2S32g00oVS33p,3apcO!sD&g0109!s9'O2S34Q30Q2EO1S35!sg'FO2S36!s?$eO1S37!s?'fO2S38!s?$mO1S39!s?'nO2S3:!s?$IO1S3;!s?'JO2S3<!s?$iO1S3=!s?'jO2S3>!s?$MO1S3?!s?'NO2S3@!s?$RO1S3A!s?'zO2S3Bg010WS3C!#Fp-3D!sJ%!#PK&S3E!s[&!sE%F!s4'aO2S3GpB1000!s+%S3Hg011HS3I!sx0JQ3EQ!s_,UO2!s\1Kg0129S3LQ1<Q1@O2S3Mg012aS3N!sX$<O2S3O!sf'@O2Q!s?&A!sq3P!sK'!sY$Qg013=S3Rg013YS3S!t/%f1O3pB0000i242Ha!y{$4S3TQ3QQ3R!si'!t'/!sF$UQ!vI,WO2Q!v8,WO2S3V!s4'XO2S3W!tg/!s_-HO2S3X!sb-HO2!s1'IO2S3Y!uH1ZQ3CQ!~4$f6O3S3[Q3Q!x4'{O2S3\!sP']Q3IQ!#Kw&3^Q3GQ!tb,b!vH3_g014=S3`!wq0ag014^S3b!~a%Q1TQ1JO3S3!{[$!#4~,17Q2;!xs$O3!sy'dg0157S3e!sy0f!ws'!s4$gQ1K!th$N!ty$TO2!tg'S3hg015^S3i!sf0j!sR$!tV$2!sc$!s4%a!vU&a!s?$!sk,kg016ES3l!sk0mQ3c!uI'U!uI$!sV'ng016kS3o!sV0p!sV-a!{q&!sY+q!#D^&aQ1CQ3`f0!w:&rQ!vW,W!vW&sO1S3t!#6P&!vV$!#CF$Pf1!#Rc$2Q1D!s2+!t4,uQ3e!s=&S3v!vc'!s4$wQ1K!xG'Df!#SR$S3x!{~%3x!sq&!so'yQ3i!sK+z!so$!tk$2S3{!vo'WQ1Df3!sJ&|!vy%3|!vy2}Q3l!sK+~Q3s!ub'Pf4!{x%!vw-40Q3o!s>&S41!sT-Df5!s<$f5!sS,2Q1P!s=&S43!sM&6!s6&4!w,%!}10t!zL4!vt&!sL-S45O2!}E$!t7'Q!zZ,!sl$!vg$3W!uy$X!vU0Q!zD,!sP$!vH/X!z9&X!v>0Q!z1,!sX$!uf'45!v5-Q!y~,!sK01X!y{1!s\$C!t1$CQ3`Q!#=m&46!yy-<!yy%47!}R'!sM$!v%%<Q1P!s\,8O2Q2{!yt-49Q3e!sF,:Q3O!uW$\Q3NQ2{!#;i$!xg'4;Q3i!sS,<!u~$<!}G0<!t,$Q10!sc$!yL/4=Q3l!sc,>Q47!v7'8!yF0?Q3o!sN,@!sN,2{Q2z!sN,A!s_$!s=$!y,0HO2S4B!v=-H!v=&C!#4i54!sE$P!sb0DO2Q1I!vC/E!yF-!sI$F!}='H!uq&Y!s7$I!#`,$!ui+G!yT-!s^$H!sM$H!vQ0H!t;$!y_$I!vQ2I!yb-!sf$JQ4!#Ne&4D!vT0K!yh-!sQ$L!sQ,1I!#4h14M!se$C!t@$C!s%Dg017QS4Ng0181S4Og018]S4Pg019IS4Q!sI%:[S4R!s1%;DS4S!s1&eS4T!#f,$2S4Ug01:2S4VQ1CQ2S!s%CUO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO2S4bO3S4cQ!tl$Q!t?%4\O2S4d!s:1[O2S4e!s:1ZO2S4f!s:'R!s+$S!s+$TQ1R!uA%g!sS'XO2S4hO3!sU:S!sU%i!sU'WO2S4jO3!sO'U!s?&2UO2S4kO3S4lO3!s$,Q4P!tk1_O2S4mQ!w='<CS4n!s1&lS4oQ1C!#5K%p!sX'YO2S4qO3S4r!sq'n!s+$!sS%TO2S4sQ!u:%!w`+T!u-%t!tT%g01=US4u!sf7!z,$vQ4tO3S4w!sH1!tR'2!t3$xO3S4y!uE0!xX%4aO1S4zO1S4{O2S4|!ui1zO2S4}!w#1!vV'4`O2S4~O3S50!u:$!s$'g01>AS51O!#YC$4NQ4O!vk-!y1+m!t:1^O2S52Q!wK'!sX-!tF+mO3S5!x^2gQ4q!xr3i!t^$S54Q!ve'Q!v`,!vG+!v-+|!t`4!u`2]O2S55O3S56!sH4d!tK,!w@+f!s:3s!ts&!vD-!tf&!vE+2_Q4OO1!s;$2]!s2$g01@[S57Q1CQ!s+-g01A9S58Q1CO1f4!sA3WS59Q1Cf9O2f;Q!sM&O4!s2/S5:O4f2!s`'!sU$6O2S5;!sL/O4f1!t'/!sO&5O2S5<f;!sA6:!tA?=O4f3Q!uD4!sa&8O2S5>!sX1?f7!ss1!s\4;!t?1S5@!u71O4O4g01B5S5A!s;$g01BSS5Bg01C7S5C!s;'CbS5Dg01DAS5EQ5Eg01DaS5FQ5BQ!sL&Q5DQ!sB$Q5Fg01EAS5G!sB;eS5H!sB:FIS5I!wq%G4S5JQ!~$'5Kg01GWS5LQ!s<&JO2S5M!u8$H>S5NO7O6S5Og01H^S5PQ5EO1Q!t79Q!t2'I@S5!zH$!#yN&2S5RQ5Lg01IcS5!#8{%JFS5T!vu$KQ!sU,!s%%EO1S5UO1S5V!se%WO3!sK&5UO2S5XO3O4Q!tm$8Q!te+!vV8!s=<!u;>Q5Mg01JiS5Y!v7'WO2S5Z!tC&S5[!tD'g01KPS5\!t2ZL4S5]!uv'EO2S5^!t2&!scB^Q5YQ!t_+!u~_G!u1VZQ5LQ5M!tL'6S5_Q!y4GQ!xw$Q!xr$Q!xm&Z!xm-2Q!xe%!#s?$5aO3Q5^!xZf!wu+Q!wpYQ!wk,2Q!tl'b!x|+c!sfBb!wsl!w,K!|_/FO1S5d!u&%e!wE=2!}c+fO3S5gQ5b!w@f!ytW!}$%TO2S5h!z#4i!z#\h!u`'4O2S5jO3S5kQ5e!#3Q~!yS,R!~5+!t1B!srFh!z7+l!v'J!s^%e!s^+mO8!udF!yxF>O2!w-$f!uUh!zG+=O1S5nO2S5o!t,$j!u0+p!t0aX!yf0!sra!ze%6O2S5q!xR:!sf@!zZ%kQ5gO3!#;e$^l!zy'!#5K-!s$7g01M>!t',FO2S5rg01M`f0f2Q2@g01NRS5sg0!~1$!#nY%!s6%Rf0f2O2Q5tO3dg01P>!u@$Jf1O3O4S5ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#l5$9i2:4__x!#m\$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!#mf$Ai2B!s5$!t\%!#Rr$!s%@4Cg01P]S5v!#S8%5w!#`H%3!#V5'f;O2S5xf5!#\E-!#_x+f5O2Q3N!#]c%!#[c+sQ!s{,y!s{&5!#]O'f<O2S5zf6!s{:!sE${Q3Nf<!s~1!sr+<!sr,6O2f=!so/c!tJ-|!sV&8!sV'T!#HJ$}!sY0!tD%8O2!#k~'f?O2S5~!sF%!sL'!sp$=f8O3S60Q6!s8+Q1JO3!s^$6f<!#u+&!t?,;O2S61Q5zO2Q1]f=f>!tI,!s+b128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0f2f@fFfMQ29Q26f1f?!#Y;$fGfNf7fDfEfKfLfSf[frftfxfzOFi2C7__arith!{l$Ci2D2r3!s2$Di2E2q!s2%Ei2F3H26!s3$Fi2G3H25!s3$Gi2H3H24!s3$Hi2I3H2!sZ%Ii2J3H22!s3$Ji2K2r!s2%Ki2L2q!s2%Li2M3H21!s3$Mi2N3H20!s3$Ni2O3H19!s3$Oi2P3H18!s3$Pi2Q3H17!s3$Qi2R2r!sf%Ri2S2q!s2%Si2T3H1!u$%Ti2U3H1!u$%Ui2V3H1!u$%Vi2W3H1!u$%Wi2X3H1!th%Xi2Y2r!tZ%Yi2Z2q!s2%Zi2[3H1!t4%[i2\3H1!s@%\i2]2H!u#%]i2^2H!t~%^i2_2H!t}%_i2`1r!s1$`i2a1q!s1$ai2b2H!tz%bi2c2H!ty%ci2d2H!tx%di2e2H!tw%ei2f2H!tv%fi2g7__sat!tU&gi2h!s7&!ts%hi2i!s7&!sY%ii2j!s7&!sv%ji2k!s7&!t;%ki2l!s7&!tX%li2m!s7&!tu%mi2n!s7&!uP%ni2o5cstr!s5%oi2p!s5$!sU%pi2q!s5$!su%qi2r!s5$!t=%ri2s!s5$!t]%si2t!s5$!t}%ti2u!s5$!uE%ui2v!s5$!ue%vi2w4cst!vs%wi2x6heq_G!sD%xi2y!s6$RZ!s6$yi2z7heq_us!#8U$zi2{8!s7$to!s8%{i2|!s8$argc!s8$|i2}!s8$env!s8%}i2~!s}$L!t5%~i30!s6%!tr$30i315!tU$!s5$1i329heq_CHEAD!s9$2i33!sz$LSTR!s8$3i34!sZ$W!s5$4i35!sG$STR!t3$35Q2>g01Q:S62Q2=Q22Q!$3j%!$2g$!$1x$!$12$!$0$$!$-^$!$,r$!$,:$!$+Z$!$+'$!$'V$yQ2xQ2~Q2|Q31Q32Q!#~k,34Q35Q36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3DQ3HQ3JQ3KQ3MQ3PQ3TQ3UQ3XQ!#xZ-5O3S63Q3]Q3^Q3_Q!#|'$21O2S64Q!#{s'21!#{s'22O2S65!#6--S66!#{9%!#{a$21!#{a+!#{[%67!#{[/!sk%8!#6m,4S69Q3`!#yo&!#qP'!s7$7Q2=Q1D!#z4'6:!#qB/!s[,!#u$,6:!u%%6:!#qG2!sU,!#qD,!sU$10!sU$!#qD0!sU,!#pt'b!#qA0!sH56:Q1a!#;L+b!s:'CQ3aQ3dQ3fQ3hQ3jQ3kQ3mQ3nQ3pQ!#x_146Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q!#n{14BQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ!#kqI!#cd1!#b|+!#id'!#iE'q!#c?3jO3Q!#hC-!sn$t!#c2?b!s}4!#bh&52!#bT+r!#bI1Q!#ed:!t~+55!u/-!#eY'!#hE1vQ4x!t3,~!sa'6!uj4!#dL'fO3S6;!s='j!#ef'!te0!#d&6!#`{0!#cr%8!#au6;f8!#a\,5!s2-2!#cRC4O2S6<!s~3>!sx08!sl08!#cH;7O2S6=!sa;f3!#bv0Q!#bo%!#R<RO!#VrO8O2S6>!#T'3KQ!#Zl$!sK%5O2S6?!#LR,S6@!#T'zY!#S7,6A!#[Oo!#YK$6B!t,+C!sfA6B!t]0!uo%D!uo[!#XXI!wS6hQ5XO3Q6B!#_A~!#_A'm!vsBe!#^\~!#^\66B!#^D6jO3S6E!#[W~!#[W-6>!#W&J!#[&+6CO8O8S6F!sZD!#Xt`6?!#Xt/S6G!#Xw`q!ug0S6H!};f6E!v^+!uA@EQ5Yg01L[S6!#ZT-<O2S6JQ1[O3S6K!z9-!s$3Q5rQ5upB21!#Nt%!#Hc$!#W>$!#W6$!#W-$:!#Wz$!#Wr$!#Wj$!#Wb$!#WZ$Q!#=d:!#Vl'2!#Vl+8O2f3!#Al-g!#Ul+7!#Vi$7!$;N/Q!#U9'4Q17Q5}f8!#VS9!#BG$f:!#VP9:!#VP+5O2f;!#Uu36O2S6LQ3FQ5{!#E,-!sf'f6!$ew&f9!#Uh-9!$/'$!#E$%!t/$9O2S6M!#D#%M!$Wo%!sz/!s+P!#U[Of0f2fFf?Q29f@f1!#UD'!#UB+UflfrftOA!x]$C!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#Mx$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#Mg$d!s+$e!s+$!#`@$g!s+$!#W=$i!s+$j!s+$k!s+$l!s+$m!s+$ni36!#QA%8pB213!{D%o!s+$!#O:$!#Sm$!#P1$s!s+$!#a+$!{z%v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#NS$!#OV$2!s+$3!s+$4!s+$5O3O6Q2<Q62Q2;!#Nj~!#Njt!#N]$64Q66Q67Q69!#Ni&!#JhK3rQ3uQ3vQ3yQ3zQ3}Q3~Q40Q41Q42Q!$@v$!$@l$!#K:~!#K:+!#I4%!#He'!#Jq&!#H1+kQ4x!#H',!#If3!#Hz'!$68'!#Jg&54!#I-,jO!#K[E!$-Z'!#J3,m!sC4!$/3,q!t#1!$-z>!#H556<f6!#Gw,6!#HX6!sI4!#J'H!#J~%!sy2;!ss;!s4%9Q1Cf3O2!#IEF!#GxD!#EQ~!#EQ4k!#EFP!#@tE!#KTEFO2S6N!#sJ/!tGD!#@|aS!up'!#?P$:O2S6OO3Q5]Q!#?i$6JQ1ZQ1?O1O3S6P!teK!#Alf5k!#AlG5kQ5YQ!#AN=!#AL^Q!#A:H6!#A:76LQ3Nf6!#A3>!#n,$3O2f7!#@L34O2S6Q!#oF+9!#?W0!sm&7f4!#@S'7!#@S+7f7!x=$Q1A!$HR%6f8!#@e2Tf8O2S6R!#@e%R!#@e\!#@_C!#@S$Q26!#@O/!#@K$nfrfsftO>!w^$!#@M~!#@M~!#@MCp!#@B~!#@BT1DQ2?!$w1$62!s1%!#@J~!#@JZC!#B5$!{'&JQ2;O2Q68!s4'<!{{2!#hf;[Q3]!st$=!st0=!st0>!st2!#AR~!#AR+3`!}2'!$U3+2!$\Z$S6SO1S6T!s<'!}k$9O2S6U!#3E%22Q1PQ6U!$|J&1D!s3,!#i@-!s;&Q65!~b,!$~B':O2S6V!#j[%W!~m&W!~m0Q3iQ!sI&Q3N!tn&2S6X!#i`%2!tI%1!sk&Y!#ik%Y!#ik3!sI&Q6S!#ik&P!tT&<O2S6Z!we&!#i}/!s<'!sZ,!u0'=O2S6[!sD&[!#6@+PQ!s<'!sT/>!%#c'!$\c$4Q1W!#5Z$\!si&!w0'6M!v~1M!v~/M!v~7M!v~<W!v~%]!v9&^!v~&^!v~5!sI%Q!vs2!sj%;O2S6_!sj&`!v}&`!v}5_!v}55z!vs7!s<'!vs3W!vs%a!sD&a!vs0a!vs3W!vs0!#I]up-0p-0Q!#<w4!s%2!$Rf2}!#HA,xO!#ku0!$TY7{O1O1S6bO2!sD'!#Ie'|O3S6!$S_'}Q50!#ki2!tL3|Q4}!$Sk/xQ4e!s70}Q4b!sH3d!#mk5!$W2$!%BHF!s%~!s%:SO1!s$~!s$'2S6dQ4k!$UK16d!#Mo/!$\c1SQ6bO1O!#rR+!x,/!s/&!s8'!#tC+f!$VA>!#NIP!$SU06=!$Tg/!#MB0!$V#'!s\$:!#N?6!#NE/;Q5@!$T_-?!$VT1;!sV23Q5=!#pd~!#pd'!#eb%!#pY1!vy$!$L_%n!x?%O3Q6N!#i1~!#i1%!#J6,S6e!#KZff!#KZHf!#KZ3!uY[!$JrU6K!$Jg26f!x/I!$M=29O2S6gO3S6h!xH36KQ!$WP$f!x6e!waij!waIj!wak!vsRhQ5oO3S6i!vh7!w5%2Q!$[J$O3Q5j!$U`~!$U`Na!tU&g01Q]S6j!sX7f=O6!#ub~!#ub%5b!vZ,6hQ5a!z9f!#|SC!uh:>O6!t{E!#|-1!v=[i!#6}T6i!$Wyhc!s_D!yYF!$b%'6k!xWJ!#v5$g!u5+!#z|~6?!tm+l!t4D!$W'Po!u7e!tbQcO!$X:b!#b_%!$V4h!zI%?Q!#b2'P!s}hq!w}0!}wC!woG!#75$jQ5fO3S6m!#9@G6m!#bWAO!#bek!#}3-!s+$@!s+$A!s+$Bi374__p1pB0137i384__p2!s4$8!#MTJ!$U^05xf4!#R=,!#R2,f3!#}&$3!#Qs06S!$T0+6n!#SJ&\!#SJ'f<O2!sy66QQ3Nf4!sr2!sf+!#X2+f=O2!$W7;=O2S6ofA!#~`4=!uC$z!$T,-!#er$fDQ3Nf>!#eq9;Q17Q6[f?!s]-5~!%>k'f@O2S6p!s?%!sE'{Q3FQ!s;26o!#f<+C!#f<7?!#f0-?!#f03@!#f0-17f?!tI%q!#V@%q!vW0!s+z!$VoapB1137!s+$8f!#iQ&T!y[%MQ1WO2f2f@fGfMfTfNfU!#gF'?fF!$$q,RfSfYfZf[fcfep+01Cp+01Dp+01EO!#gM$Ci392!$P8$39i3:2q!s2%:i3;3H!#d<%;i3<3H!#dO%<i3=3H29!s3$=i3>3H2!$#A$>i3?3H27!s3$?!t,$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$!#i2~!#i2~!#i2Ci3@!$&_%!vQ%@i3A!s7%!$Z'$3!$,W$!$&p~!$&pK9f0O6Q26f2O6Q28g01RAS6rQ1W!$'$~!$'$~!$'$,!#W+%!#W$+!#U@$!#U5+!#FI9k!#;SAZ!#:p1!#:R:Q1KQ3V!$QW%!#42$f!$X0$!#qt$!#o|~!#o||!y@$5Q6rQ1T!y;~!y;~!y;g5l!y;Bh!y;O!%D?$T!y;~!y;~!y;<0g01SfS6s!%tX%2O6Q1}Q6s!%uc%!s6$!%v&-|Q1~O3O2g01UW!s5&!sK$vg01WHS6tQ1!#;T$O6Q1sQ!s6&T!s6%qg01Y<S6u!s;$jQ!%{5,4O6Q1nQ!sA,!%{y+!sA$!%|S%]S!tU$mQ1p!tU&[0!sX$!s;'!sS$_ei3B2U!#8'$Bi3C2_HpB013Ci3D2U!#E7$Df1f0O2n20110!s#$12!s/&i3E1a!sc$Ei3F2H!vd%Fi3G2H!vv%Gi3H1H!s1$Ho").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+<]p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001^S10g002:S11g002XS12Q!s%|g003=S13Q!s%Lg003bS14O1O1S15O1!s${S16p,3uspO2g004GQ!v6$65S17!s>%Q11!uJ73Q!tk'8O1S19!s2%:!s{';!su$6RS1<!sg'!sU&=!s6$!uc/!sB,>O1S1?O1S1@O1S1AO1S1BO2S1C!su%og008]S1Dg0097S1Eg009US1F!ty:!s}&GO1S1HO1S1IO1S1JO2S1Kg00:5S1LO3g00:Sg00<>S1MQ1DQ!s~$<YS1Ng00>GS1Og00@1S1Pg00A[S1QO1!t_$CES1R!vE@!s%2I!t_%S!s,%TO1S1U!vQ'V!s/'WO1S1XO2S1YO3S1ZQ!td'Q1NQ1OQ!tU$CbS1[O1O2Q1RQ!uw0VO1S1\O2S1]Q!ub%^O3S1_!sm8ELO1O2p,4argcO3!sJ8G8!sJ&env!sJ;Hd!sJ%2L0!sH:JN!sH%1W!sG:L7!uE&g00MbS1`g00NLS1aQ1SO1S1bp,4brk0O2Q1\O2O3!si5Nj!t2&GO3O2!s$'S1cO2S1dO2!tF$ZQ1d!sa/g01_OS1eg01a9S1fQ1\Q1PQ!xS%Q1eQ1fQ1=!s9$!w7&f!w-$UO1S1g!tG%SlS1hO1!t@'Q!y+0!z8$iO2S1jO3S1kf0!tS'MQ1_Q1cQ!s:%_Q1cg00R>!uO2Q!t%%!xW1!y6$l!v$$S1m!{'$UVS1ng00V4S1oQ1bO1S1pg00VWS1qg00W?S1rg00WkS1s!uo$0YUS1tg00[=S1ug00[iS1vQ1\O1S1w!u|+3S1xO2S1yQ!s^']SS1zQ1rQ1tQ1uQ1vQ1=O1S1{!vE+3S1|!sD-gO1S1}!uC+3S1~O3S20O2S21O3Q1p!uk'`Q1bf!xS$jO3i201bpB0120Q1n!sL$q!tE$s!v9$|O2S22!s4'~O2S23O3S24!sv2!s\'yf0O3!t%&!s|/g00_<S25!sQ$u!sv'wO2S26!s4'!y$'S27O4S28!t18f0Q24!t18Q!t+3{O2S29!t+-!ys$S2:O4S2;!u7928!t5,3O3!t7I}O2S2<!t7-!yd$S2=O4S2>!t7AQ2;!vQ$!vS;fS2?!s\$\O2S2@!ss:!t_&f0Q27O4!t$+Q2>!u:<!s|%=O2S2A!s|AQ2@!s}$S2B!t>6:O4!t5EgO2S2C!t5:!s|3Q2A!s}$S2D!t80=O4!t59EQ1FQ17!s|&2BO2S2!t22!sp,Q2C!sq$S2FO3S2GO2S2HO2Q1<Q!#<$%SO1S2IO2S2JO2!t+$DQ1Ef0!|>&11z!tJ$1S2K!tM7DO2S2L!s4'FO2S2MO2Q2JO2S2N!sv+!s[&2E!}A$!t9%!uM'1!s~+g00`LS2O!su'@O2S2P!s4'7O2S2Q!t'+R!t'2f0Q2N!t'>Q!s~,AO2S2S!s4':O2S2T!s~+U!u'4R!t/,!uR'!t6ICO2S2V!s4'!z<$W!t6+X!t6;Q2U!vD+!t6=\!se3!tH$f0Q!vA+!st+Q2X!suD=!su8Q1\!sv,S2Y!t93!vT'!t0Gg!uf4!su0Q1=!sv,S2Z!t3,W!t%1!t0=Y!u:;!z3-!tH%!t+&Q1g!t,,S2[!t0D^!vD<1YO2S2\!sp&]!uP2!tO,!t3Fm!vG4!su3Q1^O2S2^!t<&_!uD+!yN3!t3=!s|-!sf-Q1mO2S2`!t#&aO2S2b!s3&cO2S2dQ!~e+2!z@/!|'$c!t872b!sM/Q2\!#<{'!sM1^!sM2!sz&a!#A6$!sU+g00`iS2e!sN&!#Jt&p,5CHEAD!#D@%2S2fO2!su%p,4STR0Q2fO3S2geS2hQ2gQ!si$g00aCS2ig00acp,4rseqp,2spp,3top!#FF$v!#F%$pp,6execfnO6S2jO1S2k!t2,1WQ2kO3S2leS2mQ2l!t/%Q!t&$be!sp;3S2nO1S2o!t|-LSTRQ2oO3S2peS2qQ2p!ss/cm!tw+!sz/O3S2rO1S2s!sq,!v2%Q2sO3S2teS2uQ2t!sr/e1S2vg00eT!ss22S2wg00fTS2xQ2xg00g3S2yO1O1S2zO2S2{O1S2|!uw-GQ2|O3S2}eS2~Q2}!t6/gRS30Q1oQ1aQ1H!sl$31g00h2S32g00hNS33Q3!s>$4Q2xQ2yO1!ta&g00hnS35!sE&6O4O2S37O1S38!tM,2L1Q38O3S39eS3:Q39!tN+Q30Q31Q32Q34Q2y!s}&Q!sp';O1S3<!sp/0Q3<O3S3=eS3>Q3=!sp14!vB,3?O1S3@!x&-envcQ3@O3S3AeS3BQ3A!sd5argvO2S3CO1S3D!sd-argcQ3DO3S3EeS3FQ3E!sd&1`Q1b!zS%O2S3G!s[-utopQ3GO3S3HeS3IQ3H!s[12s!sZ$J!sZ,3uspQ3JO3S3KeS3LQ3K!{v+iNS3M!yx&!#JE$!v5&RZQ!s?/3S3NeS3OQ3Ng00k:Q2}!xy-1FQ2iQ2wO1S3P!#BW$3QO3S3Rg00ka!tl$!~M&O1Q1Ef0i221x!~B$2!s>-!tb%lF!s9%f1f0O3O1i231y!sR$!~t%2p,1G!zA%e!tP&O2Q2|!t#$!sz&3QO1g00ldg00mIS3S!tR'!wa$2i!sR/!s]/S!x-+f0O1O2!s>&2{Q3Qg00mhQ3S!s%&!sw,v!sz&2i!#@d$nNQ2wQ3P!sr&3PO2Q2zQ1!yq'1=O2OBO<O<f7O4S3TQ!vG$o1S3UQ!{R%VQ10Q1LQ38O2S3Wg00oVS3Xp,3apcO1!sD%g0109!s9'O2S3YQ3UQ2jO1S3Z!sg&2kO2S3[Q3UQ!{b%\!t$'<O2S3]!s?$!zY$^!s?'DO2S3_!sq$nO1S3`!sq'oO2S3a!sX$!{q$b!sX'@O2S3c!sX$rO1S3d!sX'sO2S3e!s?$!y3$f!sX'PO2S3gg010WS3h!#QM-3i!sJ%!#\F&S3j!s[&!sE%k!s4'lO2S3lpB1000!s+%S3mg011HS3n!sx0oQ3jQ!s_,YO2!s\1pQ!sW,iO2Q!t@,iO2!s1'j!s\1g0129S3qQ1=Q1BO2S3rg012aS3s!sU$!{j$t!sc'BO2Q!s?&C!tL3u!sK'!sY$vg013=S3wg013YS3x!t/%f1O3pB0000i242Ha!zV$4S3yQ3vQ3w!si'!t'/!sF$zQ!v|,\O2S3{!uT-!s7$|!s4']O2S3}!tj1~!se-JO2S40!se-!s7$!zI&Q1KO2S4!uQ143Q3hQ!~p$f7O3S44Q3v!xp'QO2S45!sP'6Q3nQ!#W8&47Q3lQ!th,m!vQ248Q!w?%2IO2S49Q!w/+2I!w/+2!tm$:!s_1;!vM&!vu%2I!vu,!vo&4<!vo0!sk%=!vr04>Q3hQ!#Al&4?!sQ'`O2Q4=!s4'a!u&3@!uX$!#_;%4AQ3}Q!v[,^!sT3Bg014=S4C!{//4Dg014^S4!#Aq'XQ1LO3S4FO1!#8</17Q2O!sE$YO2!|9$O3!t%'Gg0157S4H!t%0I!z^'!s4$JQ1M!wJ$s!w[$XO2!to'S4Kg015^S4L!sf0M!sR$!t^$2!sc$!s4%l!|O&l!s?$!sk,Ng016ES4O!sk0PQ4!#8J%Q1Y!uQ$!sV'Qg016kS4R!sV0S!sV-l!#37%!sY+T!#JA&lQ1EQ4C!wC,UQ!v`,J!v`&VO1S4W!s<']!v`'J!wb$Q1F!sd,X!vk/YQ4H!sA,Z!vc'!s4$[Q1M!xO&4X!zV%4X!sB$!u~,\Q4L!sf,]!sf$!ta$2S4^!vf'J!sf%10!sf$!vf0_Q4O!sf,`Q4V!u9'^!v^0aQ4R!sN,b!sN,4XQ1]!sN,c!#Ld%4X!vS%f7!}I&d!vR-\!vR&eO1S4f!#=C%8!vQ'\Q1Rf8!#e<$2Q1F!s2+!t4,gQ4H!s=&S4h!vS'!s4$i!vS,1Ff9!s<&j!v]&j!sq&!so'kQ4L!sK+!zm%\!v\&m!v\'\Q1Ff:!sJ&n!vf&n!vf2oQ4O!sK+pQ4e!ub'Rf;!s<$!vl0qQ4!s>'S4r!sT-Ff<!s<$f<!sS,sQ1R!s=&S4t!sM&=!s6&u!w,%!#9t-!w-,i!w-&v!~<9iQ1j!w$$!sd-S4w!w/,Q!~B,i!#9w+!sL$x!zZ-w!v{&w!sB$!v2'Q!~?,!sc'i!~<0i!s`%10!s`$!vl-Q!~4,!uF$v!uF'j!vc-Q!~%,!sK04w!}~1!s\$E!t1$!}{$!#RW$8O2S4y!#7$%z!vQ,2!~,'{O1S4|!s<'!sZ$9O2S4}!v[&2JQ1RQ4}!#S>&1F!s3'S4~!zi-50Q4H!sA+51Q4:!z_/!t%&:O2S5!#VV%53!vL%53!t&&!sp'4Q4LQ!sL+5Q3s!t}&2S56!vs&2J!s{,;O2S57!sU&8!w0%58!zv159Q4OQ!sL+:Q4{!zw+!sm&<O2S5;!#Uo%!{&,5<Q4RQ!s?&S5=!s`-!tO'=O2S5>!sG&?Q5>!sc,@Q1RQ!sB+A!s]0>!#YX&5B!{C1\O2S5CQ!#38&!{31\!#o\,!sO$DO2Q1]!wQ/E!{6-!sI$FQ!#35$3}!zO$]!~{15G!{%-!sV$HQ!~t0]!#::%]!vr2I!{#-!s^$J!~@,5D!vc0K!{,-!sQ$L!~k-]!#:015M!se$!#9U$!{3$!#MC&5N!~T-=!{%%5O!~T'!sM$7!#[R&R!s\,PO2Q3Q!vA/QQ4H!sF,RQ3tQ1MQ4!z'$3Q!#K?$!u^+SQ4L!sS,T!v5$=!~A0=!t,$Q10!sc$!vC0UQ4O!sc,VQ5O!v@'P!v@0WQ4!u$-X!sN,3QQ3P!sN,Y!s_$!s=$!yK0!y_$ZQ!#=1&!yK1J!yK-!sO$[O2Q1K!v0/\!yK-!sI$]Q!#=/$4!#5&$K!#=#05^!yK-!sV$_Q!#<w-1K!yK&K!v-2`!yK-!s^$a!#<R+5[!v10b!yK-!sQ$c!#=M,K!yK3d!se$E!t@$E!s%Vg017QS5eg0181S5fg018]S5gg019IS5h!sI%:[S5i!s1%;DS5j!s1&eS5k!$%?$2S5lg01:2S5mQ1EQ2x!s%jzO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5!sg${O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O2S67O3Q!uy$Q!uL%5}O2S68!s:1|O2S69Q!v>$Q5l!s=&2zO2S6:O3S6;O3O3O3Q5g!s_02yO2S6<!s:'!se161O2S6=!tN,!sE%j!s+$k!$,V+O2!tU'pO2S6>!sW<V!sR/oO2S6?O3Q!ws,y!x3$6@!tz%!t|%6<!u&-!uU2!wg'66O1S6AO1S6BO1S6CO2S6DO3S6E!ud06AO2S6F!s:&67!sw,6>O3S6G!vC2g01<CS6H!s1&lS6IQ1E!{x%6JQ6<O3S6K!vo1xQ6CO1S6LO2S6M!tM10O2S6N!uC368!vO3!uW'5wO2S6OO3S6P!u''H!s+$!tV%XO2S6Q!sS'rO2S6R!vo+5qO2S6S!vj'!vn76FQ!yu%!s7+<!sc'!y-$TO3g01=US6U!tM7!$2-F!s%~!s%CWO1!s$qS6V!s95!t4/2S6X!y+$!vL7\O2S6YQ6:!sE3J!z<&Z!y_3!{F,LO1S6[O1S6\!tD%]O2S6^!yL96[O2S6_O3S6`!t8'=!yw:~O2S6a!t`6O!y^,uO2S6b!y^/O3!y/$>AS6cO2!s$3Q5eQ5f!yk-7!v,7iO2S6dQ6N!tK,a!|$49O3S6e!tk4?!u#3!{j+nO2S6f!sE,:!sH'd!w^$O3S6g!{x5g01>mg01?!#T;$2!$<c&>O1S6hO1S6iO1S6jg01@:!t6$j!sO$1Q!y$$2Q14!#5<,5O1O2O4!|f0!#46&6O!xS05vO2S6k!un1!so+W!yi%lQ6SO3Q!#4L$S6mO!#7n/!#4-'!#3s'6b!vf4FO3Q!~i,S6n!sf-!y:+D!ti06BO2S6o!sk-RO3S6p!vV&!~p3YQ6@!w=,K!sC1XQ6fO3S6q!t01!{x$r!sQ1dQ6oO!#96:H!v/%sQ!#;[362O2S6t!uo4NO3S6u!s=4TO3S6v!tH1!yZ+tO2S6w!{f,sO2S6xO3!s$5Q!{e,!xZ7!#=:&69Q!w|%!z-&!wD8o!sS,!uO/5{O2S6y!v/:I!v/%zQ!t~$!wc'!wg8!#7Y'T!zp$!wt/<!sP96!z>$!x%$!}%$!uh2!$?#$Q35Q5fO1!sC$33!s2$g01@[S6{!st$!s+3g01A9S6|Q1EO1fA!s;,WS6}Q1Ef<O2S6~fAQ!sJ&O4O4f4!si'!s^&8!s6'!sY$@O2S70!sY1O4f2!tL1!sa&6!sa0>O2S71!t<2A!s_1!sO$:O2S72!sO/f9!sG0AO2S73!tS3O4f1!u{5!t[+5!si0=O2S74!t[5!t@+3!sk87!sk0?O2S75!uHF;O2S76!t-0!u34g01B5S77!s;$g01BSS78g01C7S79!s;'CbS7:g01DAS7;Q7;g01DaS7<Q78Q!sL&Q7:Q!sB$Q7<g01EAS7=!sB;eS7>!sB:FIS7?!yF%G4S7@Q!#Bl&7Ag01GWS7BQ!s<&LO2S7C!u8$H>S7DO7O6S7Eg01H^S7FQ7;O1Q!t79Q!t2'I@S7G!st$3Q1GO1S7HO2S7IQ7Bg01IcS7J!sO%JFS7KQ1EQ7AQ!sX&2Q1@!}T$7LO3S7M!s>&6hO2S7NO3O4Q!tc$8Q!t[+!vL8!s=<!u1>Q7Cg01JiS7O!v,'\O2S7P!tC&S7Q!tD'g01KPS7R!t2ZL4S7SQ!vC,3Q7HO1S7T!uq%U!t?+V!ssBUQ7OQ!to+O7O8S7W!v9[=!uDVPQ7BQ7C!tO'6S7XQ!y=GQ!x}$Q!xx$Q!xs&P!xs-2Q1?O1S7Y!v0%ZO3Q7UO3S7[!xp~EQ7CQ7Og01L[S7\!s7$!xv%=O2S7]Q1bO3S7^!we+_!tR,!xyXQ!xt0!#T;$7`!t,&!scB`!xi$^!xi-!xf~!xf4^!xf4a!xfJK!vu-gO2S7b!xe-5!uy%cO3S7d!y74^!vK,6i!sP%eO3S7fQ7`!~y~!~y%Q!~t,iO2S7g!wm+!xqj6jO2S7h!ys+i!saBh!t`$g!xo~!xo?g!xo2!~T\g!xC'GO2S7jO3Q7h!x;fQ!}Qp2Q6hO1S7k!z4%l!wk+m!snBl!#7G5n!uJ[!#6YJ!|]'!#9F&o!#6i6!|r$pQ7l!w3-S7q!|K~A!vT+r!wcm2Q!w['s!t,+t!sfBs!t]0!uo%u!uo[E!w[JU!wK4!#A'-!#8J%vO3Q7s!#4z~!#4z2XO2S7w!vY+x!w`go!su+y!sVBo!tX$!tM,z!wS%{!#4x~!#4x2w!#:i3|!#4{[w!xA'4O2S7}O3S7~Q7o!x?fy!s_D!w_F!#FH'80!uYJ!s^%c!u5+O8S81!zS{SQ7I!tp+2!t4C!u:/VO8S83!v|\!t;E!u2G!{,+84!su,yO8S85!thF!#7xE9O2S86!z3$v!t:&!s}g?O2!sz$}!szhN!|]0!sra!#4Q$6O2S87!y50!z|J!#;91}O3S88!s=1]Q!#6s$`O3O3!u1$j!{S-!s$Gg01M!tT-<O2S89g01M`f0f2Q2eg01NRS8:g01O2S8;O2Q1DQ!s6%Rf0f2O2Q8;O3dg01P>!ui$Lf1O3O4S8<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!$Kr$9i2:4__x!$MA$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A5__x1!$Aj$Ai2B!s5$!t\%Bi2C!s5$!t]%Ci2D!s5$!t^%Di2E!s5$!t_%Ei2F!s5$!t`%Fi2G!s5$!ta%Gi2H!s5$!tb%H!vR$!s%R4Vg01P]S8!$CJ%S8!$uv%f5!$#k'fAO2f6!$65-!$9{+f!xW$?Q3s!$7i%!#~p'8@Q4eQ!s~,A!s~&7!$/8'fBO2S8Bf=!t%/!$3E+f!{X$CQ3sf6!$31/Q4{!s~-D!$#k&>!$4i'fCO2S8Ef7!t#/!$7x+!sE%FQ3sfC!$7y1v!t#+!t|&;!$9C'f:O2fD!u|:DO2S8GQ3sfD!u|2HQ!up+B!up,AO2S8IfE!$'P,8JQ!$AH,fEO2S8KQ3sfE!$'H08LQ!wj+E!wj,<O2fF!tl/JQ1MQ!sh+!$Ex,Q4F!v]-!$~i%fA!$G:'f=!sq2!t_%FO2S8N!$K<'fGO2S8O!sI%!sO0!xD$P!sO,JO2S8Q!t>'R!sR&8FQ3kQ!s>,S!w=0GfAO3S8TQ8T!s8'Q1LO3!sy$6f!$[7'!vp,!wH$U!$2f'!v^%V!u>$2fG!uB'!s+~!s+=128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hf0f2f@fGfMfTf[f?fbfUQ2TQ2Qf1!$0?$fNfFf\fcf7fDfEfKfLfRfSfYfZf`fafgfhfmfpfup+01Op+01Sp+01Wp+01YOUi2I7__arithpB212Ii2J2r6!s2$Ji2K2q!s2%Ki2L3H41!s3$Li2M3H40!s3$Mi2N3H39!s3$Ni2O3H38!s3$Oi2P3H37!s3$Pi2Q2r5!s2$Qi2R2q!s2%Ri2S3H3!t4%Si2T3H3!s@%Ti2U3H34!s3$Ui2V3H33!s3$Vi2W3H32!s3$Wi2X2r!sL%Xi2Y2q!s2%Yi2Z3H3!u$%Zi2[3H3!u$%[i2\3H2!u$%\i2]3H2!u$%]i2^3H2!u$%^i2_2r!t@%_i2`2q!s2%`i2a3H2!u$%ai2b3H2!u$%bi2c3H2!tN%ci2d3H2!sZ%di2e3H2!u$%ei2f2r!s2%fi2g2q!s2%gi2h3H2!u$%hi2i3H2!u$%ii2j3H1!u$%ji2k3H1!u$%ki2l3H1!u$%li2m2r!sf%mi2n2q!s2%ni2o3H1!u$%oi2p3H1!u$%pi2q3H1!u$%qi2r3H1!u$%ri2s3H1!th%si2t2r!tZ%ti2u2q!s2%ui2v3H1!t4%vi2w3H1!s@%wi2x2H!u#%xi2y2H!t~%yi2z2H!t}%zi2{1r!s1${i2|1q!s1$|i2}2H!tz%}i2~2H!ty%~i302H!tx$30i312H!tw$31i322H!tv$32i337__sat!tU%33i34!s7&!ts$34i35!s7&!sY%5i36!s7&!sv%6i37!s7&!t;%7i38!s7&!tX$38i39!s7&!tu$39i3:!s7&!uP$3:i3;!s7&!um$3;i3<!s7&!v2$3<i3=!s7%!xQ%3=i3>!s7&!tx%>i3?!s7&!tx%?i3@5cstr!t2%@i3A!s5$!tR%Ai3B!s5$!tr%Bi3C!s5$!u:%Ci3D!s5$!uZ%Di3E!s5$!t$%Ei3F!s5$!tH%Fi3G!s5$!th%Gi3H4cst!wp$3Hi3I6heq_G!sD%Ii3J!s6$RZ!s6$Ji3K7heq_usp!s7$Ki3L8!s7$to!s8%Li3M!s8$argc!s8$Mi3N!s8$env!s8%Ni3O!s}$L!t5%Oi3P!s6%!tr%Pi3Q5!tU$!s5$Qi3R9heq_CHEAD!s9$Ri3S!sz$LSTR!s8$Si3T!sZ$W!s5$Ti3U!sG$STR!t3%UQ2_g01Q:S8WQ2^Q2JQ!$vC%!$u@$!$tQ$!$sc$~Q2}Q!$q7$!$pK$!$ok$!$o3$!$n\$!$n/$3OQ3NQ3TQ3RQ3VQ3WQ!$iD,3YQ3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3bQ3cQ3dQ3eQ3fQ3gQ3iQ3mQ3oQ3pQ3rQ3uQ3yQ3zQ3{Q3~Q40Q!$bU-6O3S8XQ46Q49Q4;Q4<Q4>Q47Q48Q4AQ4BQ4UQ4YQ4ZQ4\Q4]Q4_Q4`Q4aQ4bQ!$X\3!$c$'8Y!$L5'!s:$!$L2'm!$PZ$!sN+Z!#A8-[Q4H!sA,\!#B@-Q8Z!$PE$8Z!#B?1]Q4L!s[,^!$L1/!s[$10!s[$!$Ed-8!$[]$!s['`!$K[,m!$Ea-8!$[]$!sN'b!sN,8ZQ1l!sN,c!%$6%8Z!v#$DQ4GQ4IQ4KQ4MQ4NQ4PQ4QQ4SQ!$_\15CQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ!$L|15NQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ5XQ!$J:15ZQ5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ!$GSL!$6E2!$>A'w!s/'R!s/'S!$,6/6z!$'{%;!$+~,5gQ6@!$,+3JQ6@O3S8d!s='!$1p'T!t33!$0L+k!$,Q+Z!$,0'!$,61!u4=b!u=,!$El'!te,!$B+05xO2S8e!tP4bO3S8f!v-4p!s/'f!$3U,@!tn/!tp+!$-v6!$'n6!$'//!$+_08O2S8gf9!$'//9!$'/55O2S8h!sO/!s[A!t<&4!sk09O2S8i!s_22!t<67O2S8j!t<=!$-P4!uT3!ss-6O2S8k!u1A!sO$3O2S8lO4O4Q!$,D%!#_zR!#i5J!#[q$!wC$m!#i@6hO3!sK'!w?$n!#mm-8o!#aiZ!#q}r7HO1S8pO1O2S8q!#`?'r!snA8q!#q}3!uG[!#qzI!w'6PQ7sO3Q8q!#gte!#q7D!#l$HA!v0f!z@J8q!z57}O3!#j~h!y]E8m!yE+s!t4C!#hj,8rO8O8S8t!thZ!t;F4!}zJ!#v60!{l'u!uM+v!tx%w!txD!#g#E!#gsg8n!#gs/S8x!sua7!x62y!#3df!#gn'}O3S8z!un+!tX@z!$143!s$5Q89Q8<pB21!#SE%!#OZ$!#cz$!#eV$!#eN$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!#ji$!s%:!#_='2!#_=+9O2f3!#a'97O2S8{Q3s!$xS%!#_G'!#a$'4!#]6+:O2f8!so/!#`z,:O2S8|Q3sf:!#`z/!t`,:!t`,5O2f;!so-8CQ3|Q8?!#\c-Q8{Q3k!s;3!sq&f7!%`'&f:!#_;-:!$iN$!#H=$!#_'$!tg$}!#HG%}!#e[/!s+\!#^LU!#]t%Tf?fFQ2T!#]i'U!#]c%YfZfafef~p+01Gp+01IOC!y<$I!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#nI$g!s+$!#^R$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#ns$!#Wn$!#X#$s!s+$!#n|$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#]P$!#]c$!#^6$!#^I$!#^\$!#^o$!#_&$!#_U$!#_h$!#_{$3:!s+$;!s+$!|~$3=!s+$@!s+$A!s+$B!s+$!vz$3!#SF$E!s+$F!s+$!#Sk$H!s+$!w@$3J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#T0%!s+$T!s+$UO3O6Q2cQ8WQ2b!#Sr~!#Srz!#Se$3hQ!%Pp&8~!|s'^!%5%/_!|j1S90!#TC6?Q4@!#TIS8YQ8[Q8\Q8]Q8^Q8_Q8`Q8aQ8bQ!#Qr2!%#%$=f8!%RL&!$~e/=f9O2S91!#pz'Q1RQ91!~y&Q1F!s3,!#5A+H!s;'!$~\2!#3Z%S92!#3j$92!#rG1L!sI'Q!$~A5=f;O2S9!%#-$S94!#UB$94Q!%&K1Q!sI&!$~;3=f<O2S95!sD%!%&Z/Q!s<'!$~52=f=O2S9!#t@$Q96!#p4+RQ!s<'!sT/>O2S97!s>+4zQ50Q51Q54Q55Q59Q5:Q5<Q5=Q5@Q!$~h$!$~V%!#VC~!#VC~!#VC+!s%5!#TG29Q6y!$b//<!$bN$!s7,y!#T<&zO2S98!sS3wO3S99!$^?6!$px7!$be'!sX,!sC,M!$`f25O2S9:!s:14O2S9;Q!$bj;X!$gH5X!$k?-!#X=5!$^9-!yt$<Q6_!$bg2l!$b{5lQ9:O3S9!$k$06sQ6tO3S9>!s=4!$k4,8!t,4y!sC+9!sC48e!uK29<Q6xO3!#X:,SO3S9!#Z//!s$3Q!$kx2!x~4!$bJ&8e!$jQ%!v~39<!$uP$9@!s='!$l#&!$kq+yQ6v!tA2!#YhW!#XR&72f?!#Vv/?!sO2!$`d&71!sO1!$a=;!$_`'~!t$;!s+$8g!sE/!$_Q'75!t53!$`wA!s|'76!t=5!t++?!saA4!sa2!$aD08i!sr3!tm1!#Z6~!#M8+!#Rt$!$^+&1HO2S9A!#RtN!$[;[X!tvP!$YtM!$CJ[|!vXV!$B\'N!#VN2S9B!tW[!$Z|gv!#P^G7v!#P^3S9C!u/[!$Z%J!$YX-fQ7v!#Y}e!vRh}!vRI}!vR6D!vR~!vR$!#V+&86O3S9E!zB4^!#dy%}!vkO!$UhD!$TFD!$Qw~!$Qw;!u|%F!$QjhV!s_D!yRFA!#]N3!s[E86!#35,G!u7E!$Lp~8n!#]t&9H!t4+!$LI]!sl/5O8S9I!w+`9A!#``09J!su`!#``%n!w{4!#3C\J!~z'vO3S9K!#3QG9K!#3Q5L!#`b6O!#`r~@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$FQ!#K}O!#_n'3!#_n+?O2f4!#aP3!#`U'!#aF7!$G:'\f@O2S9M!#`X/!$BQ$!#aI$;O2Q3sf;!$BX0!$BL'!$G''Xf9O2f<!$G$3!#bv&!#SU/!$Fj18E!#bp0!$Ga,8!tM%8!sf:97!$GR+DO2f9!#bn-HQ8JQ!$E<9B!$DI18KQ41Q8G!s5%!s;,3|Q8N!s;0!tf%AO2!$DG+IO2S9!sL18PQ3kQ!s;2!tT%D!#cr-D!#cr-17fCfDO2S9O!#W,%O!un0!s+~!s+7!$Cuy!#ds%NfUf[fbf?!$CU%G!#d|'MfT!$Cc=ifkfq!$Ce$!$C[%R!}Z$!#e8$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!sb%S!s+$T!s+$U!s+$V!s+$W!s+$!#f4~!#f4~!#f4~!#f4L>!s+$?!s+$!#f@~!#f@K]Q8WQ2\!#f@~!#f@~!$;#=!#`7K!$;QMdQ4gQ4hQ4kQ4lQ4oQ4pQ4qQ4rQ4sQ!%i\$!%iR$!#a3~!#a3Y!#Zs$!#ZW+!#\u&6pQ!%F?$Q6c!#[B4!$5i+x!s/'!$7d06l!#_A%!#]G'f!#\I,!$8q1!#_L+!%AW&!%LI-O!sC4S!sC,>!t#1!$8c'!#\1I}Q1Ef4O2!%:x+!#Xp$hf7!#Zj0!#YC,7!#Yr7!s<'8j!sU22!s401!sc@!si&k!tL@!$5SH!$4-\!$ufC8v!#F`Au!$u9/!#M6^!#XgJ!$3A-~Q8u!#NYM!$-dD!$,4a!#J^%!$,4J!$+_a!u{%8m!$m`&;O2S9PO3Q7SQ!%7F%]Q1aQ1AO1O3S9Q!teK!$,Of88!#KbG88!$,AC!#KKdQ1!#J[?!$,,,7!$,,2!$eD$!$h{%!#Ij8!$+{'Xf3O2!$hk/!#G6$4!#GC$8|!#E#-!sB&5O2Q3k!sB4!t#$8f5!$+@'8!#GL+7f8!xZ$Q1C!%kZ%6f9!$+R2\!#x^$R!#G_%R!#G_b!#F{If0f2f?f!$c#/Uf7!$+8&p+01C!$+;'H!$+@$@!x=$!$+@~!$+@~!$+@~!$+@~!$+@z1FQ2d!#|E$8W!s1%!#E-~!#E-`h!$-9$!|U&LQ2b!$+#/c!|?1!#E^;44Q46Q8~Q!$+H=3h!#H3$!t:,\!t:0]!t:2!#FB~!#FBJ!$,J%\f?O2S9S!$&W%!$,M&9M!$,C0M!#3j%Q1F!s3,!$,C/!s;%!$,C3I!s=$S9T!#4[%T!#X+04L!sI'!$,C28B!s`&U!$,9%U!$,93!sI&!$,93\fCO2S9V!wX&!$,90V!sZ3FQ8U!{:&U!$,/-!s<'1!$,/'\fE!&\<'!$^x$!&]u,?!&_F,!&1<%!$1C3!sV/@!sD+~O2S9W!w61W!sg'1F!s3,!w60!s;%!w63!t0/A!t0'53O2S9X!vn&Y!wP&Y!s|&!wP,!sI&!wP3!sz/B!sz+8O2S9Z!sz&[!wj&[!$1}4!sI%!wj0!sw/C!vU-!&1/%O2S9!|\'!x&1\!sr3!tk1D!tk+!{:$]!s3%9]!$2M/!s<&!sd/8!y&&5B!xM1!s|%F!$6R9GO2S9^!w}1!$8{$!w}&!s3'!w}0!s;%!&606=fHO2S9_!vq&`!wm&!&Gy$!wm0!sI%!$6\8IO2S9a!sj&b!w]&b!w]5a!vi3!$6\&!s_$c!wE8c!wE5!sZ%KO2S9!#8g%9d!w50d!w5/!sT%L!w+5g!w+:g!w+%e!w+1e!w+/e!w+7e!w+<g!w+%f!v@&g!w+&g!w+5f!w+<g!w+%h!sj&!&Rn%9i!w+5h!w+9g!w+%j!w+8j!w+9g!w+%k!w+&k!w+0k!w+3g!w+0!#WV~!#WVCp-0!s%+!s;$!s%X!#W_19;!#V8&t!$3Z3y!$45%O!$49/!$4''9!%zy963O2!#W7+!s}+u!t-,6eO!$5o4!thFNQ6aO3S9l!#Y'&!$;C$!s+&l!s2,!tf26^!t^,!%uL'_!sF-x!u]5!%v1'!$:e+!%ve5!uh%2xQ6]O1O2!tG4r!$:S16s!$<X/!s:+o!s:59!$;|+!$:j'!&#4'!vl/!s/&!$kr39!&-\+!$ko+xQ!$:D@O!$:H7!$97O!#Zh/C!#\B%BO2!%sS,72fC!#Zd/C!s]2!$9K,!sO0!$9K4!t<8C!t<$!$9_,!t<:!#\M$g!sE/!$9_+0!tI3!$9_A!s|'76!uSB!sO+5!uS4C!t$A4!t$2!$9~3!u?/!s\+3!u?5O!$:3~!$:33!%WR43Q!'B5$O2O3Q!$:EP!%^9~!u0:!%ml':!t~$!%^-/!t\[!$5<Dtg01Q]S9m!sE7fEO6!tM_!$8-V!$4L'!v'%A!v'%s!v'~!v',VQ!u~:F!u~~!u~,!$7L8L!%sY%!uvL!$<~~!$<~$!tp%U!$s-$!x%<3Q!%ul$O3!$=IP!$;b~!$;b-P!$Bd%!u65Z!$;_S!s=:!$yLge!#f=&!z[:G!z[a!%ksJ!%kc-pQ7e!$xl~!$xl'!%sbH!$xl~!$xl17l!u},9F!%rah!#rZC!xg:HO6Q!%hX$!|aD!$Jz[m!s_+!$?W~!$><-!t%;!%dt,mO8!w4\!t8F!${,PN!xn+!wNF!$@cC!$@6a!#t7%nQ!#t+&!#sq4!$>nH!s$/!$>z~!$>z8!s+$G!s+$Hi3V5__x1!t7$3Vi3W!s5$!t@$3Wi3X4__p1!s4$Xi3Y4__p2!s4$Yi3Z4__p3!s4$Zi3[4__p4!s4$[!#RFh!$@D6C!$@D18@!$@+18U!%_6;=O2fG!$?35!$>K,EO2f>!se:>O2fJ!$?255!se,FO2f?!se:9!$?y$9!#YT0!sm+17fAfBO2!ss,GO2f:!ss4!$C#&!sl99S!sf,H!$|W1!$~9-HO2S9nfQ!sh,!vc'DQ17Q9VfI!s`/[Q1MQ9NQ3sfI!$}x9I!wj,D!vG%!se,JQ1MfVQ3sfG!#yR9C!sd'X!wI$HO!#yR2KO2Q41Q9n!s<%!sB&9NQ!%_7+K!$B8+O!#m{18NQ!%_G'8O!'1a'fN!sN2!uA+!#yz+I!#yz3JO!$BZ0I!#]X$o!#^}%o!wa0!s+~!s+[!%_u~!%_u%pB113V!s+$W!s+$X!s+$Y!s+$Z!s+$[f!xI'p!|#%!'ZE$Q3sf!#pM%3sfF!s0$!%`i%NfUf\fbfif?fFfMfpfcfjfq!#|n'Tf[!$D-=nfofufvfwfzp+01Ap+01Ep+01Fp+01gp+01hp+01iO!#|Z$Ii3\2r!#z+$\i3]2q!s2%]i3^3H5!#zo$^i3_3H5!#{&$_i3`3H4!#zY$`i3a3H4!sZ%ai3b3H4!#{#$bi3c2!%WC%ci3d2q!s2%di3e3H4!#{R$ei3f3H4!#{e$fi3g3H4!#{x$gi3h3H4!#|3$hi3i3H4!#|F$!#~+$!$FH~!$FH~!$FH~!$FH~!$FHKi3j!%]>%!sy%ji3k!s7&!t+%!uj$!$Fj~!$FjLWf0O6Q2Tf2O6Q2Qf6O6Q2Vg01RAS9pQ1g!$G%~!$G%~!$G%9!#dK%!#dG+!#_Q$!#_G+!#Pn\b!$8,G7b!$8,1!#DD:!#9p,!#qf%1!#qf&f!%gy$!xy%!$03~!$03~!$03+!z9$SQ9pQ1=!z,~!z,~!z,~!z,<]!z,I]!z,N3v!y}$=!y}~!y}~!y}HP!y}$\!y}~!y}~!y}s80!ySBP!ySO|!yS$\!yS~!yS~!ySHMg01SfS9q!'ut%!s;$LQ9q!'w2%!s6$E!s6$@Q27!s6%Hg01UWS9!'v]$F!s;$!'x#12GO3O2Q9!s3'!s^$<g01WHS9!'{u$g!s;%9Q!s6&!tK&6!s6'\!s6%3g01Y<S9t!s;$uQ!+$y,4O6Q22Q!sA,!+%Z+4O6Q1y!sA-!+&Q+!s\$1g01[0S9u!sF$rQ1|Q1~!s\%!tL%!+&a$xQ2!+$e$!sO,!s9$!sO$kei3l2U!xT%li3m2_HpB013mi3n2U!#Vi$nf1f0O2n201100001012!s/$00!sF$2i3o2U!#WK$o!sR=i3p1a!t7$pi3q2H!#Cl$qi3r2H!#C~$ri3s1!y:%so").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#0Tnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001^S10g002:S11g002XS12Q!s%|g003=S13Q!s%Lg003bS14O1O1S15O1S16O1S17O1S18O1!s>%9O1S1:O1S1;!s9%!s=%<!s3,!s$YS1=p,3uspO2g004GQ!vK$65S1>!s>%Q11!u_73Q!u$'?O1S1@O1S1AO1S1B!s~'C!sx$6RS1D!sj'!sX&E!s6$!u{/!sB,FO1S1GO1S1HO1S1IO1S1JO2S1KO2g01beg00<>S1LQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&MO1S1NO1S1O!s7%P!s,%QO1S1RO1S1SO1S1TO2!tO$dSQ!tJ$g00:5S1Up,4envcO2S1V!tM%env!tM%!sh$W!s^&fA!s^%Q1Up,1G!tz&1G!u:'!sM%0:SQ1Lg008]S1Xg0097S1Yg00<YS1Zg00>GS1[g00@1S1\g00A[S1]O1!sb$CES1^!w{=S!uN%_!wf'`O1S1aO2S1bO3S1c!tn$XQ1YQ1ZQ1[Q!t-$CbS1dO1O2Q1^g009US1e!t1-_O1S1fO2S1g!s6$OO1S1hO2S1iO3S1j!sz8ELS1kO1O2!w~'3S1l!sP8G8S1m!sP&!w+$3S1n!sP8H!ts$p,2L0O3S1o!sK8JN!sK%1WO3S1p!sJ8L7!ud,MbS1qg00NLS1rQ1PO1S1sp,4brk0O2S1tQ!ur%uO3S1v!sr5NjS1w!tA&GO3S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2!ta$cQ1~!ss/g01h2O2Q1>!s%'!xT/NO1S20O2S2!{n,!zS+!z%%S22O3S23f0!t''LQ1jQ1}Q!s:%!s1$1LQ1lQ1|!s:&!s1$1LQ1nQ1{!s:&!s1$1LQ1oQ1z!s:&!s1$1LQ1pQ1y!s:&!s1$1LQ1vQ1x!s:&vQ1xg01i^!uP2_OS24g01a9S25Q1fQ1\Q!{8%Q24Q25Q1E!s9$!zC%25!uj$RO1S26!w'%SlS2!wz$!s$%Q21O3g00R>!wV2Q2!xH'Q!{%,aO2S28!x5%29!s_$UVS2:g00V4S2;Q1sO1S2<g00VWS2=g00W?S2>g00WkS2?!u:$0]SS2@Q!s<$YUS2Ag00[=S2Bg00[iS2CQ1fO1S2D!uR+3S2EQ!sY$Q2AQ2BQ2CQ1EO1S2F!uc+3S2G!sD,26O1S2H!u>+3S2IO3S2JO3S2KO2S2LQ!t]$!s}&1\Q1kO1!s4-mO1!s-$w!sd%MO3S2NO2S2OO3Q2<!vL'qQ1sf!ye$PQ22O3i201bpB0120Q2:Q2<Q2=!u-$!t;%EO2S2Q!s4'JO2S2RO3S2S!sy2!s\%f0Q2OO3O2!t%$!s|=!zr$T!s4'IO2S2UO3S2V!s|8!s+'Qf0O3S2W!t2H!v?&O2S2X!t7'MO2S2Y!v,4!t42Q2VO3S2Zf0!t4Im!t4%[!s9-!~s$S2\O3S2]!t<:Z!s/'X!t7$!t97g00_<S2^!s\$B!u<'DO2S2_!t<-!|\$S2`O4S2a!uR>f0!uQ&b!tI+Q2]O3S2c!u`:!tH2FO2S2d!tH-!}k$S2eO4S2f!vt@a!tQ,UO3O3S2gQ!tEKHO2S2h!tE,!~G%S2iO4S2j!tEGQ2f!w'%S2k!tE;g00_fS2lQ1s!#36%m!t%@!ts&f0Q2`O4!t6+Q2jO3S2nO3S2o!uY=!t5%!|l$p!t5GQ2m!t6$S2q!tO6eO4!tF$O3S2r!tCB26O2S2s!tC@!t23Q2p!t3$S2t!tF0iO4!tC%u!tC91YQ1eQ1>!t21!t++!ss,Q2s!st$S2vO3S2wO3S2xO2S2y!sa'cO2S2zO2Q1DQ!#E7%PO1S2{O2S2|O2!t:$XQ1Yf0!#5-%11z!tX$1S2}!t[7qO2S2~!s4'wO2S30O2Q2|O2S31!sv+!s[%f0Q!tL$!t9$!u[+1!s~7tO2S32!s4'vO2S33!s~+4!s~2!s+&2~f!tJ,5!t9LXO2S36!s4']O2S37!s`'!t6:Q34!t7+8!tC+!t6B[O2S39!s4'\O2S3:!sl+;!t9338!s/'6!t/+!t6>g00`LS3<!t,'mO2S3=!s4'`O2S3>O2S3?!t>&@!uQ8f0!uP/A!tP+Q3;!s<+B!ud?!tO,pO2S3C!s4'eO2S3DO2S3E!sm&F!vz93@!tX,3!um1S3GQ!tLKsO2S3H!s4'iO2S3IO2S3J!sp&K!tLAQ3F!w;3S3L!tL@f!sx9!td$f0Q3>!sa'!t/'Q3KO2S3M!t+&N!t6+O!t6@E!t6>Q1f!t7$S3P!sr&Q!tU3D!t$'3K!uV3R!tF?26!vP:!t00Q1E!t1$S3S!s{&T!tI,I!t?1!tF+U!tF8g01kKS3VQ2<Q2L!#6g+2PQ21!#5u&f1Q2Sg01[0S3WQ1[Q2>Q2EQ2JO4S3XO6!#7C0SO!#Fw$Q!s|&R!#7e3W!sH&!t+&0Q2VQ!t#,GQ2IO4S3Y!t#3Z!t#2Q!t#4b!t#4ag01Y<S3Z!t+$BQ!#Fw,4S3[!t13!#<x'V!#8p$!t<-T!t<4g!t<4fQ!t7,!#Gd+4S3\!t7<!#<y'U!#B7&!tB-U!tB4k!tB4j!tB-!#Hb+4S3]!tB<n!t74_!t74o!t74mg01WHS3^Q1[!#?\$3_!t19q!t17d!t14r!t14pQ!t+&EO2S3`!t+<!#=%'j!vS6h!t74u!t74s!t7&26O2S3a!t7+2y!sq+!s4%1!#=@,!sh'1S3bf0Q31g01UWS3c!tb$wO2S3d!sp+31!sp/30!sp+Q35!sq-f0Q34Q3c!uD$vO2S3e!si,8!t[0~!si-A!si2@g01SfS3f!#BZ%2S3g!v\,!#6s&!#9k'!ti0!#<m,3G!s~2FQ3f!#B/%2S3h!sy5!#6e+!#9=1!t103!t1-L!t12K!t1$!#95&i!u+6NO2S3j!#4u%k!t#0=!t#-O!t#11fg01RAS3l!s1$0`iS3m!sU$>Q!#b-&p,5CHEAD!#Z#%2S3nO2!sv%p,4STR0Q3nO3S3oeS3pQ3oQ!si$g00aCS3qg00acp,4rseqp,2spp,3top!#XI$v!#XG$pp,6execfnO6S3rO1S3s!t2,1WQ3sO3S3teS3uQ3t!t/%Q!t&$be!sp;3S3vO1S3w!t|-LSTRQ3wO3S3xeS3yQ3x!ss/cm!tw+!sz/O3S3zO1S3{!sq,!v2%Q3{O3S3|eS3}Q3|!sr/e1S3~g00eT!ss22S40g00fTS41Q41g00g3S42O1O1S43O2S44O1S45!uw-GQ45O3S46eS47Q46!t6/gRS48Q2;Q1rQ1N!sl%9g00h2S4:g00hNS4;Q49O1S4<Q41Q42!#eW&vg00hnS4=!sE&>O4O2S4?O1S4@!tM,2L1Q4@O3S4AeS4BQ4A!tN+Q48Q49Q4:Q4<Q4!#aV%vQ!sp'CO1S4D!sp/0Q4DO3S4EeS4FQ4E!sp1<!vB-GO1S4H!x&-envcQ4HO3S4IeS4JQ4I!sd5argvO2S4KO1S4L!sd-argcQ4LO3S4MeS4NQ4M!sd&1qQ1s!zS%O2S4O!s[-utopQ4OO3S4PeS4QQ4P!s[12s!sZ$R!sZ,3uspQ4RO3S4SeS4TQ4S!{v+iNS4U!yx&!#]q$!v5&RZQ!s?/3S4VeS4WQ4Vg00k:Q46!xy-1e!ug$0O1S4X!#8T$4YO3S4Zg00ka!tl$!~N&O1Q1Yf0i221x!~R$2!s>-!tb%lF!s9%f1f0O3O1i231y!sR$!#3+$2p,1G!tF$!u<$!#j%%45!t#$!sz&4YO1g00ldg00mIS4[!tR'!wa$3q!sR/!s]/[!x-+f0O1O2!s>'4Q4Yg00mhQ4[!s%&!sw,~!sz&3q!#K1$nNQ40Q4X!sr&4XO2Q43Q1!yq'1EO2OBO<O<f7O4S4\Q!vG$o1S4]Q!{R%^!#lU$Q4@O2S4_g00oVS4`p,3apcO1!sD%g0109!s9'O2S4aQ4]Q3rO1S4b!sg&3sO2S4cQ4]Q!{b%d!t$'DO2S4e!s?$!zY$f!s?'LO2S4g!sq$vO1S4h!sq'wO2S4i!sX$!{q$j!sX'HO2S4k!sX$zO1S4l!sX'{O2S4m!sX$!y3$n!sX'XO2S4og010WS4pQ!#K@&4q!s`'JO2!s1&!s?%r!s?'KO2pB1000!s+%S4sQ4pQ!#MO&4t!sN'EO2Q!s\,F!s\3uQ4p!#f@-4v!#pg&!#tw$S4w!sb&!sE%x!t\'8O2S4y!ss1zg011HS4{Q!#l>&4|!sd't!u?+!s?%}!s4'u!ta3~Q4{!ta&20O2S50Q!tS+20!v-,1!s_251!s_,!t{$52Q4wQ!u%+1b!sW33g0129S54Q1EQ1JO2S55g012aS56!sX$EO2S57!sf'JO2Q!s?&!wD358!sK'!sY$9g013=S5:g013YS5;!t/%f!#=w$000i242Ha!|d$4S5<Q59Q5:!si'!t'/!sF$=!wk-fO2S5>!uO$!va+gO2S5?!t_1@Q4pQ4XQ1Ef9O3S5AQ59!sV&4YO2S5B!sP'CQ!uw%2{O2S5DQ!ug+2{!ug+!yk$5E!t11F!u,&!uU%2{!uU,!uO'G!sH&4r!uG1HQ4{Q!#mC&5IQ4y!uD,29!vz3J!{@$!#Ra%5K!sN&3M!{@0N!s\3L!s\$!#BV$!sK'j!sY0k!sY1!sV$?!sV0?!sV0@!sV3{Q1gQ1hO2S5MQ5?!wU'!s7$N!s4'i!tg3OQ4=g0181S5PO1Q4;Q5PO1g01A9S5QQ1Y!s3$B5S5R!s3'KPS5Sg01C7S5T!s;'CbS5Ug01DAS5VQ5Vg01DaS5Wg01EeS5XQ!sQ&Q5UQ!sG$Q!sB$FIS5!#9X$1G4S5ZQ1YQ1UO2S5[g01L4S5\Q!s<&!wd$]O4g01H>S5^O7S5_Q!t$9Q!s{$Q5]g01JiS5`g01L[S5a!s<$Z!#8>&S5bQ1sO3S5cO4Q5^O7O7g01M>!sz,WO2S5dg01M`f0f2Q3mg01NRS5eg01O2S5f!#=6$!s6%Rf0f2O2Q5fO3dg01P>!uG%f1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q1LQ4}!{]$f!#J/%f0i287__arith!sL$8i297__sat11!s7$9S5hi2:!s:&2!s:$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%20!s7$Bi2C!s7&!t{%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J5cstr!s5%Ji2K!s5$!sU%Ki2L!s5$!su%Li2M!s5$!t=%Mi2N!s5$!t]%Ni2O!s5$!t}%Oi2P!s5$!uE%Pi2Q!s5$!ue%Qi2R4cstr!s4$Ri2S6heq_G!sD%Si2T!s6$RZ!s6$Ti2U7heq_us!x~%Ui2V8!s7$to!s8%Vi2W!s8$argc!s8$Wi2X!s8$env!s8%Xi2Y!s}$L!t5%Yi2Z!s6%!tr%Zi2[5!tU$!s5$[i2\9heq_CHEAD!s9$\i2]!sz$LSTR!s8$]i2^!sZ$W!s5$^i2_!sG$STR!t3%_O2!#P}2Q!#P}$5i!#6'%j!#P}/CQ!#EU&Q3R!#P}1EQ3l!s+$!#P6$!#O3$!#ND$}Q3|Q!#LL$!#K&$!#J>$!#I^$!#H~$!#HO$!#Gz$4WQ4VQ4\Q4ZQ4^Q4_Q!#C7,4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4qQ!#@e$!uF&!#6Q%5i!#7=-5j!#7m5!#c`%5k!#7b&P!#7p/Q!#7:2lQ4tQ4uQ4vQ4zQ4|Q4~Q50Q51Q52Q53Q55Q58Q5<Q5=Q5>Q!#<L-;O3Q5CQ5DQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5OQ4=Q!#8;-Q!#86%Q!#81%Q5S!#6R8!#6i?[Q5\Q5b!#6F%!sSBbQ5`Q!#6s,Q5dQ5g!y^$!}9%!}N%7Q1LQ59Q56Q1E!#5V'!sA$!#3v$9S5m!s/$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!{Y%E!s+$F!s+$!{~%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!|C%S!s+$T!s+$U!s+$V!s+$!|R%X!s+$Y!s+$!~^%[!s+$\!s+$]!s+$^!s+$!|j8!s/&T!#k[$5n!y{&oO2S5p!s3&q!}$0H!}$-U!}$126Q3l!s+$!}$~!}$Y5kQ5l!{rH4pQ!#l3%!|i'S!|w0T!}R2!|J2:!|J;4pQ!vp&!~D'p!~R0q!s~3!|t%pQ!w[&!sN'n!s\0o!#302!}L}ZQ1Y!#eu$5r!}WIr!}WN!uF%26!#Hn$26!}_2S5s!s/$!#>O$!}_~!}_~!}_i!#sv$26!#s^+S5t!s0+u!#fk/!#v9%b!}i,!#v96!#}^+!se+S5v!#uk8!~c&>!sx,5v!#<e1bf[!u52!#wJ'1bO2S5w!t1&xQ!t}9i!t}95x!su1E!u--t!#ia0S5y!u5@D!u5-y!u52ifX!u52!tG4Q1iO2S5z!t:&{!tN6|!uH-!$JS'!uL15|!s/%f0!$#L+!u%6!si'!$Io$!si9!t0+!sv':!sv1!s}=1G!szH!tN&!#~Z2!s~;Q29!x2B5{!vl&26!s{:S5}!tW=!$EP%5~!sQ%60O2S61!s3&!te7!xg&I!xg-}!#:[19fB!xg;!t|-Q29O2S63!t:&4O2S65!s3&6O2S67!s3&8!{:0>Q68Q62O2S69Q!$2p'67!vE->f0!sH$!vl55w!sM/!sP&!t;$:!sX:65!sX2Q5wf!vC$;!t2;z!sX5!t8&4O!u-$<!s`4!vs%68Q3bf0Q67g01Q:S6=Q!u{$!#>D~!#>DT!#>8,4pQ!wl+>!#9o%67!#<E-68!#Gt16?!#>h%4pQ!x]+@!sT'5!sb06!sb3A!#?R&!#H@35AQ5CQ4pQ!#3R&6B!#=o&z!#=}/{!sz3!#?H9!zV+D!t\'3!tj04!sn3E!tL$!#78%6F!t>'w!tL0x!s\3G!#@+$g014=S6H!#c$-6Ig014^S6J!yc'aQ1UO3S6KO1!s9%!sU'>Q3<!sE$bO2Q28O!yo$!t/%Lg0157S6M!t%0N!#c2&!s4$OQ1LQ4yQ56Q28!s:$!tu'S6Pg015^S6Q!sf0R!sf$!t^$2Q1L!s4&28!#B;$28!s?$!sk,Sg016ES6T!sk0UQ6K!uQ'b!uQ$!sV'Vg016kS6W!sV0X!sV,28!#hR%!sY+!#=3&28!|X$H!#_d'6ZQ!v`,h!v`&[!v`'!sM$!v]%hQ1iO!$5s$!sa'\!vh/]Q6M!sA,^!v`'!s4$_!#BW+6\!#BW$6\!sB$!u{,`Q6Q!sf,a!sf$h!v`0h!sc%10!sc$!v`0bQ6T!sc,cQ6[!u6'i!vX0dQ6W!sN,e!sN,6\Q1g!sN,f!#>[%6\!vM%f7!#``$6g!vL-f!vL&hO1S6i!s<%f8!vN'fQ1^f!#e}$!vU$!s2+!t4,jQ6M!s=&S6k!vP'!s4$l!vP,1ef9!s<&m!vZ&m!sq&!so'nQ6Q!sK+o!#_g%1UO2S6p!v\'fQ1ef:!sJ&q!vf&q!vf2rQ6T!sK+sQ6h!ub'^f;!s<$!vl0tQ6W!s>&S6u!sT-ef<!s<$f<!sS,vQ1^!s=&S6!#9^$ef=!s6&x!zT&!#DU$?O2S6y!#<I$!w5+2|!w5&zO1S6{!s<&!sW%@O2S6|!w@&2|Q1^Q6|!#=z&1e!s3'S6}!wE,Q6M!s>'Q5E!w5/!s{&AO2S6!#>6%70!w@%70!s|&!sj'QQ!sI&!~|$!tq$2S71!w;&2|!su,BO2S7!#?X%73!wF%73!wF0Q6TQ!sI&Q6z!wA+!sg&CO2S74!sD%!wL,Q6WQ!s<'!sZ,!tC'DO2S7!#9=%76Q75!s]+1^Q!s?&!sW0E!#AK&77!wY&!#G--?O2S78!s\&!#B4&8O2S79!w4'!tW%!we'!sc/@!sD'!s`+9O2S7:!t>&;O2S7<!x207<!s|'1e!s3,!x//!s;&!x/3!tE/A!tE4:O2S7=!tE&>O2S7!$HB%7@!xT&@!t9&!xT,!sI&Q!xI2!t7/!xO$A!t:2!uL$B!t,&!x0$D!s3&E!xq&E!xq5!sI%!xq0!t7/!sm$F!t72<O2S7G!u-&S7H!sE&!y>1H!t#3!u81D!vI4=O2S7I!u$&JO2S7K!u~&K!y`0!s<&!sy5E!sy4!w7$L!sy&M!sE+YQ!#=u'20O2S7N!~Y-0!~Y%7O!#=p720Q21!t1$!sg0P!#6i,7QQ!#=y'!sD%!#=9$!#{\$S7S!yU,7P!xs&P!sB$!#5r'7TQ!#=|'!s[%U!xv$0!#:B-20!sf%10Q7P!#6Z07VQ!#=w'!sf%WQ7O!uX'1!#6W-7XQ!#=r'!sQ%Y!sQ,7P!#=r17Z!se$Y!t@$!}i%!$#$%7[Q!#:6&!s:$!#:7'u!wW%!sN+!#=_-7!#=_$!sA'^Q!#:&-7!#=T%7\!#9x07_Q6Q!s[,`Q!#9n-7!#=L%7!#=L17aQ6T!s[,b!#97,u!v,0cQ6W!sN,d!sN,7\Q1t!sN,e!s_$!s=%!#9E'EfT!#4E3!s>%UO2S7f!#3x0!#tf&Q1e!s3,!#3x/!s;%!#9%6EfVO2S7g!{B&h!vI&h!sl&!#3S,!sI%Q!#8v5EfWO2S7!#nB%7j!vX&j!#3'4i!~&3!#8v$EfXO2S7k!|e&!~^1k!sZ3!tC'YO2S7l!td&l!~90l!~9/!sT%Z!}l0!~6&!w+826!w+%m!w+1m!w+/m!w+7m!w+;26!w+%!#gg%7o!w+&o!w+5n!w+;26!w+%!#hF%7!#AD%7q!w+5p!w+826!w+%r!w+8r!w+826!w+%s!td&s!w+0s!w+226!w+2!$-B-7t!~6+!#LQ0f!$vR,!sO$!~G$g!~</v!#5_+!sI%w!~?&5?!}e$g!~72x!#5L+!sV%y!~:01g!vZ%1g!~:2z!#5D+!s^%{!}m-!~=1|!#5D+!sQ%}!~h-g!#5D2~!se$!#K`$!z=$!$>,&80!#Hj,E!#9$$81!#L8'4X!vD'EQ1^!s\,2O2Q4Y!vA-83Q6M!sF,4Q5!#r7$BQ56Q4!$<%%!u^'85Q6Q!sS,6!v5$E!#8a-1E!t,$Q10!sc$!vC/87Q6T!sc,8Q8!t{'8!#H7/89Q6W!sN,:!sN,4YQ4X!sN,;!s_$!s=$!#CC&fa!y_+S8<!#Bx-fbf[O2S8=!}R08=!}R-!s3+!t1,>Q6M!s>'S8?!#BX4fcf\O2S8!#Az$S8A!}W%8A!}W0S8BQ6QQ!sL+C!#B84fdf]O2S8!#Ag%8!#Ag%8!#Ag0S8FQ6TQ!sL+G!#Am1fef^O2S8!#AG3S8IQ6WQ!s?&S8J!#AM1fff_O2S8!#@i%8!#A#'S8L!vG$!s?%S8M!sY,gf`!w2+NQ1Yp-0p-!$Tn$!s%Ng017QS8OQ5Pg018]S8Pg019IS8Q!sD%:2S8RQ1YQ41!s%g3O1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO2S8jQ!uG$Q!uB%8gO2S8k!s:1eO2S8l!s4'dO2S8mO3S8nO3O3Q8P!sT042O2S8o!sT'XO2S8pO3S8q!sP$!s+%n!s2%g01=US8rQ!vr'<CS8s!s1&lS8t!wQ$!%6;C!s%~!s%F`!%4r%8uO1!s$]S8v!sIEw!s3+2S8x!w7'3O2S8yO3S8z!wP's!s+$xQ8oO3S8{!wg1!z=78iO1S8|O1S8}O1S8~!t?$90O1S9!s0$2O2!wl+:[S93!s1%;DS94!s1&eS95!$U=$2S96!t<&90O2S97O3S98!tU&!sb$Q!sH+8~O2S99O3!sE4jO3S9:!s\:fO2S9;!s\+8l!sN14!s+$5!%:m%S9<!s^'cO2S9=O3S9>!{L1bO2S9?!sl1!s\+`O2S9@O3S9A!sH:]O2S9BO3S9C!s~1WO2S9D!wZ'!{9$2!v3$E!sH'UO2S9FO3!s$=g01>AS9GO2!s$,Q8OQ5P!}5-!~$+!}u+m!tX1aO2S9H!y'$!s$%Q!}1'!tl01EO2!yP%9I!uc:|O2!wv3!sB+hO2S9J!w_,k!sN4l!sC,m!s=,9?O3S9K!um/Q!uh%!$$u&!s9$!$D\+@[S9L!sc$!s+:!$%D%f@g01AWS9MQ1Yf8O2S9NO4f@!sF'O4S9Of@!sa9Q!s\%<O2S9PO4S9Qf4!s_,O4f2!tG?!sd&:O2S9RO4S9S!t6+!sJ3@O2S9TO4S9U!tk$!sv?>O2S9VO4f5!sM'!s=$7O2S9W!uO1XO4S9Y!tx$1!vGE!so&9O2S9ZO4S9[!t~<?O2S9\O4S9]!t~D=O2S9^O4S9_!tl1`!sa4!sg9;O2S9aO4S9b!s:+6O2S9cO4f3!sx/dO4O4Q!$JW+BSS9e!$-47!s=:!$/BC`Q5]!$-b%S9fg01H^S9gQ5V!$0>^g01I@S9hQ1YQ1!%L@$@O1S9i!#4l$j!t?+k!ssA9j!to2lO7O8S9mQ!tq'!v+u!$1h&S9nQ!v#dQ!uz&3Q1A!ur%o!t,+pg01Q]S9q!sk7fBO6S9r!ue%s!ueYg01EAS9t!u2Vcg01GWS9uQ5[!$4p&6S9v!v0,!se>g01JFS9w!sp$r!uy-3Q1?O1S9xO1S9yO2S9zO3S9{Q9ug01IcS9|!xd$!s`%cQ!yW02Q15O1S9}O1S9~O1O2O3S:0Q9oO3!tq'8!y-Z!xYoBO2S:1!xT':2Q!xO:CO6!xL$:3!u'[!wTI!vm'b!to&9}O2S:4O3S:5Q9uQ!w:9!w7$!w2$:6!zw$:7O3S:8Q:1!w5~!w5V!%Vl%2S:9!$=-G:9!$=-1O8S::!wI~!wI$!w&$:1!zk$S:;!w>=2Q9yO1S:<O2S:=O3Q:9O3S:>!w9~!w9T4O2S:?!{H+@!w7B?!w76A!{Z~!{Z-]!u%'@O2S:BO3S:C!{ZCxO1S:D!yi%EO3S:FQ:?O3S:G!wJdf!{]o!tr'H!wO+I!wOBH!#<;/!wO%J!uB[!#9LV]Q!#9G1:K!x=J!~J+H!uk%L!x44]Q9zO3S:MQ:H!#4P,S:N!uXZ!#>jF!$d5$hO2S:O!wM+P!xTm3Q!#Ai%:Q!t,+R!xTBQQ5`Q!t]+!uz%S!xT~!xT3:O!xT4T!xTJj!xD3:OQ!#:H$UQ:Q!xD0V!xD~!xD%aO2S:W!w=+X!xDf:L!su+Y!vcBL!x4$W!x40Z!x4~!x44W!x44[!}bP5O2S:\!x?4WQ!#7,$]Q:L!x?0^!uS[k!s_C!w_G!}t,_!u\I!s^&4!u8-`O8S:a!u=Z:Y!u=D!thP9z!th+O8S:b!|={\Q:\!vZ+c!u:N9kO8S:dO8S:e!vR[c!xig!~A,f!xiPB!w#-!u7|!tb-:Y!x9%g!uk`!#E`%!$xa'CO2S:hO3Q5\Q!$x&%bQ1rQ1IO1O3S:i!u\&!w0a!t:%=O2S:j!yJ0!w8,!#;q\!uH%?!#GP%k!t$'!#55@k!#Ek5lO8S:mO8!s$I!$`^:i2`4__x1pB012`i2a4__x!%6/$ai2b4__x!$PQ$bi2c4__x4!s4$ci2d4__x5!s4$di2e4__x6!s4$ei2f4__x7!s4$fi2g4__x8!s4$gi2h4__x9!s4$hi2i5__x1!%'9$ii2j!s5$!t\%ji2k!s5$!t]%ki2l!s5$!t^%li2m!s5$!t_%mi2n!s5$!t`%ni2o!s5$!ta%oi2p4__p!t#%pi2q4__p!s~%q!#tQX!$23-f:O2S:nQ56!$D$%!$%w'!#xj$:nfB!$&2+zg01P]S:o!#vK%:p!#~S&9!#y~'fBO2S:qf;O2S:r!$%^'!#ya,!sA%sfE!t#+!sn+!$,y$9O2S:t!sx,!|J$uf<!$,=,!su/7O2S:vQ56f7!#zE0:w!t$,1>f>f?O2!s|,DO2S:xf8!s|:8O2S:yQ56f!$A&$S:z!t~9ff<O2S:{!t$,EO2S:|f9!$/=-!w9-!sE$}Q56fE!$%j$:~!w%,hQ!v|+;0!t4%fAQ1>Q6|fFO2S;1!sz,!$Mp+!sA%2Q56fF!$Mq/Q6[!sw-3!sw&F!$&+&hfAO2fG!tw/O!s{,DO2S;4Q56fD!$RX/Q6K!s{-5!tt/3<Q1afBO2fE!s{-!su%HO2S;6Q5NQ:}!s?%!si'7Q;2!%47'fGO2S;8!sH1!%6A%!xy$;:!sR,L!tb'!sO';Q;4Q4xQ!sg1Q:}!%:-'fKO2S;<!sE010Q1>fFQ1CO2Q1K!$/=%=fG!$+8$!$%X%>fF!tk%=!$%M$;=!z-0!s+~!s+I12`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$qf0Q56f!%8g%;>!z5%!s3%?fGfNfcfjfpfwf?fFfMf~fqfxp+01@!$2-$fbfifDfKfLfRfSfgfhfnfofufvf|f}p+01Dp+01Ep+01Fp+01Ip+01Np+01Sp+01Vp+02bp+02cO!$oW$8i2r3r1!$q}$ri2s3q!s3&si2t3H6!%/6$ti2u3H6!%/4$ui2v3H6!%,>$vi2w3H6!sZ%wi2x3H5!$rd$xi2y2r!s2%yi2z2q!s2%zi2{3H5!$}s${i2|3H5!%1$$|i2}3H5!#:E$}i2~3H5!#:X$~i303H54pB2130i312r!sf$31i322q!s2%2i333H5!u$$33i343H5!u$$34i353H5!u$$35i363H5!u$$36i373H4!th$37i382!%2\$38i392q!s2%9i3:3H4!t4%:i3;3H4!s@%;i3<3H4!u$$3<i3=3H4!u$$3=i3>3H4!u$%>i3?2!%3N$3?i3@2q!s2%@i3A3H4!u$%Ai3B3H4!u$%Bi3C3H4!u$%Ci3D3H4!u$%Di3E3H3!u$%Ei3F2!%4@$3Fi3G2q!s2%Gi3H3H3!u$%Hi3I3H3!u$%Ii3J3H3!tN%Ji3K3H3!sZ%Ki3L3H3!u$%Li3M2!%52$3Mi3N2q!s2%Ni3O3H3!u$%Oi3P3H3!u$%Pi3Q3H3!u$%Qi3R3H3!u$%Ri3S3H!$xj$3Si3T2!%5|$3Ti3U2q!s2%Ui3V3H!%'y$3Vi3W3H!%7=$3Wi3X3H!#@K$3Xi3Y3H!#@^$3Yi3Z3H!%8?$3Zi3[2!%6n$3[i3\2q!s2%\i3]3H!%8u$3]i3^3H!%9;$3^i3_3H!%9Y$3_i3`3H!%9w$3`i3a3H!%:=$3ai3b2!%7`$3bi3c2q!s2%ci3d3H!%:s$3di3e3H!%;9$3ei3f3H!%;W$3fi3g3H!%;u$3gi3h3H!%<;$3hi3i2!%8R$3ii3j2q!s2%ji3k3H!%<q$3ki3l3H!%=7$3li3m3H!%=X$3mi3n3H!}d%3ni3o2H!u#%oi3p1r!s1$pi3q1q!s1$qi3r2H!t|%ri3s2H!t{%si3t2H!tz%ti3u2H!ty%ui3v2H!tx%vpB!$}s~!$}s~!$}sS3S;@!$so'67!%0'-5xQ1!$q;&6:!$tN05wQ6=!$kq$!$ph~!$ph_!$p2$6@Q!$oZ=!%/P'8O3S;AQ5CQ6BQ!$o776DQ6EQ6FQ!$n/&Q6IQ6LQ6NQ6PQ6RQ6SQ6UQ6VQ6XQ!$jj2ZQ6]Q6^Q6`Q6aQ6bQ6cQ6dQ6eQ!$gm2gQ6jQ6kQ6nQ6oQ6rQ6sQ6tQ6uQ6vQ!$dB$!$d8$7NQ7QQ7RQ7TQ7UQ7VQ7WQ7XQ7YQ!$UD17[Q7]Q7^Q7_Q7`Q7aQ7bQ7cQ7dQ!$Rm17tQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q!$Gz4!#FS$!$O9&S;B!$SB0ffUO2S;C!$Dh/;C!#AA%Q1e!s3,!$Al';DQ6M!s>'S;E!$eK8VO2S;!#?/&G!#BB%G!#IJ0;HQ6QQ!sL+I!$SN6ffWO2S;!%Zr%;!#CU%;K!$Dj0;LQ6TQ!sL+M!$eL5XO2S;N!sG$!$Dk-;OQ6WQ!s?&S;P!$eR5YO2S;Q!s`%;Q!s`,R!vK$!s?%S;S!sZ0!$Hy';TQ!$Sc-!$^f&S;U!$Sf2NO2S;V!wP1V!wP/V!wP4W!wP$!s>%S;X!$Sl8OO2S;Y!sJ&Z!wP&Z!wP2[!wP$!sL'\!$Sr8PO2S;]!sJ&^!wP&^!wP2_!wP$!sL'`!$Sx5QO2S;a!wP5b!wP$!s?%S;c!$S~5RO2S;d!wP&d!s`,e!vK$!s?%S;f!sZ0S!w8+!{z/Ef[!s>+h!$\>2\O2S;i!wP1i!wP/i!wP4j!wP$!$[4%;k!$\D8]O2S;!$Y}$S;!$ra%;m!wP2n!wP$!sL'o!$\J8^O2S;!$XD%;!$XD%;!$rb1;r!wP$!sL's!$\P5_O2S;t!wP5u!wP$!s?%S;v!$\V5`O2S;!$~C$Q;w!s`,x!vK$!$~\%;y!sZ0a!w8+zQ1YQ80Q83Q84Q85Q86Q87Q88Q89Q8:Q!$R^77f!&1O&S;{!$R^/8f?O2S;!$s>0;!$s>-!s3+!tx,}!wx$!$sV%;~!$R^59f@O2S<!$s0$S<1!ww%<1!ww1<2Q6QQ!sL+3!$R^5:fAO2S<!$r;$S<5!wv%<5!wv1<6Q6TQ!sL+7!$R^2;fBO2S<8!wu4<9Q6WQ!s?&S<:!$R^2<fCO2S<;!s_%<;!s_,<Q1^Q!s?&S<=!sY,=!$mY'S<!%<h$!s%-!$Dc+o!$D+9a!$D+%!$C=&D!$Ds0VO2S<?Q8y!$C%0!s~&r!sS1SO2S<@!$D/29FO3S<!$Go&8y!tN&9E!$EL$<B!t%-!$D&-S<C!%F$'!$>l64!$>X%2O2S<D!$A$G!sY'4O2S<EO4!$Cc-S<Ff4!sV5!sl%!s\$3O2S<G!$D?0S<H!sm1O!$?u'!#jKR!#w$f!$'p-1GO1S<IO1O2S<J!#lt&<K!snA<J!#w@4<L!#loZ!#vRP?O2S<M!#vR6?O3S<NQ<J!$6[d!vdF<M!vL+O!#rQNpO!#p:\!t8E!#p:,<KO8S<PO8S<Q!#p=e<MQ!#p2&!#owh!#ol$!ve-R!{Bg!$//&!x|%S!#ooG<S!#oo3O8S<T!#oLBpB012`!s+$!%te$!&\w$!%H3$!#l?'!#f3,!~{$UQ56f3!#f30!#f#'3!#f#+2O2f4!#f#,<UQ4}Q:v!s5%!s;&!s~%4O2S<VQ4x!sE7>f5!#dj36O2S<W!#;g+!#Fc$!s<$X!#;]%X!#;]/!s+D!#cf7S<Yf0fTfw!#b:%x!#az&G!#ak&2[p+02\O!#UI$!#`?$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#[=%!#WL$!#W_$!#Wr$!#VK$!#V]$!#Vo$!#_R%!s+$!#Wc$!t:$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$!{>$3h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$!#[=$!#[N$s!s+$t!s+$u!s+$!#Zq~!#Zq+!#Zk~!#ZkG!%OY+>Q5wQ66O!&@w/6!&N},6;!#Zp065Q6=!%J,$!#Zp~!#Zp~>Q5@Q!#ZcF!#Z]%!#Z3LH!&%C'<Z!%/U+2!%Bf,29!#J+$!sN+[!#J/,<\Q6M!sA,]!%/U/<[!#5<%[!$|D0<^Q6Q!s[,_!$|A/!s[$10!s[$!#I_/`Q6T!s[,a!${k+29!#IN/bQ6W!sN,c!sN,<[Q28!sN,d!%XL%<[Q!#R@-8O2S<e!#I<%f!#MH+!#|},Q1^Q:t!#M?,!s3&S<!%#R-<hQ6M!sA,i!#R<8:O2S<!&H1%<k!vN&k!#MC1lQ6QQ!sL+m!#R<8;O2S<!%+F%<o!vc&o!vc2pQ6TQ!sL+q!#R<5<O2S<!%'`3S<sQ6WQ!s?&S<t!#R<5=O2S<u!sG&vQ<u!sc,wQ1^Q!sB+x!s]0>O2S<!%F,$S<z!wR&!%AH%S<!#Qj,7:!wH0!%A1%O2Q7;!w=/|Q6M!sC'S<}!w=07>!%/V%>!w$2~Q6QQ!%@d&=0!w$07C!vk%7C!vk1=1Q6TQ!%@,&=!%/M0!%?3%!va/=3Q6W!s?'S=4!sV,7JQ7I!sN,5!sg$!%>v%=6!sH$MQ!#dGO!#f?L!#dqv!#WKRZ!#\^'!#WH/[fTO2S=7!xe0=!$-a&Q1e!s3,!#CF'6M!s;'!#WB5\fUO2S=!#UJ%=9!x{%=9!x{0Q6QQ!sI&!#W<5]fVO2S=!yu&=;!y1%=;Q!%5R2!sI&!#W62^fWO2S=<!y43Q6WQ!s<'!#W01_fXO2S=!z[%Q==!sY+1^Q!s<'!sS+`fY!%5O,!s%D!$ty19@!#V?&_O2S=>O3S=?!$u@,o!#VA$=@!s:,=>!sY'^O2S=AO3S=B!%#X&!#W<'!${g'!${Y&9J!s/';!#WL06Q9=!$z149@!s:+=!$y5&!$x>2\O2S=C!#XB2!sC&ZO2S=DO3!#XA,!s?%!yy$EO3S=!$xW/S=G!$uc1O!$xK7!t\+=C!$x-%!ul,!$wl+!$z|'A!s],9C!t/2S=H!$vo6!#YA;!#Xo0;Q9WO4f;!#XN+f;!sO;a!sO1!$vKA;Q9Z!t$:!#Z<3c!s~1!$uUI;Q9N!t04!u>;!sa4R!sI%MQ1Yf5O2S=I!$tJ0!#[P]!$^FD:2!#T-A1!$]a3!#V\C!$SDC!$g+~!$g+${!$bZ5:H!$fc%!#[>K!$dk~!v|%!$m-6:QO3Q:?!#]6N!$wLZ!$aLJ!$a<-:MQ9j!#^{d!$`KD9p!xSBo!$_f3!tZ[!$^uI:1!u}-U!$ufg:2!s_+:`!zPF!$V]Z!$V0O:2!#b]F!$R~,:lO8S=JO!$O%S!#^[:!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$jQ!#>bC!#O9$!$J>&!$LQ/!#_]$!sA+!#_S-!#B\$<VQ56f4!#B?0!$Lc7>O2f5!$Jh95O2S=KQ56f5!sp:!$L[-?O2f6!$JX9?O2S=LQ56f?!u@1!$JI'=Q1>Q:{f@!sh/!$JF,@O2S=MQ56f@!$JF0!$J:'@!$J:+=O2S=NfA!sr-=MQ5NQ=L!#Ic&O!s>,!$Hb'AO2S=P!s?%!#Cr&!s?$>O2S=QQ4}Q;4!sE0=LQ4x!s;3!#bd$@O!$HP0?!u9%R!#F{%R!vp0!s+z!$G~af0f\fcfifpf?fMfjfq!#cq%[fbfDfRf`fa!$G'/wfyf~!$F{&2UO!#]U$!$DX%!s+$!#cU~!#cU~!#cU~!#cU~!#cU~!#cUN!#cO~!#cOW5!#cO05{!sB$!sH$6<!$?A1zQ6=!&,Z$!#cO~!#cOe!$?;C7O3S=S!#cVt<ZQ<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ!#a#1!#YB~!#YBn;UQ;WQ;XQ;[Q;\Q;_Q;`Q;bQ;cQ;eQ!$6u$!$6c$;hQ;jQ;kQ;nQ;oQ;rQ;sQ;uQ;vQ;xQ!$2u$!$2cR!s%2!$-CDh!%KI&=T!#RI&E!s/&<?Q!%MC&!$-;9!$-q'<!%O53=EO3Q!$,w;!#S2Q5Q=IO4f5!#Pr,!s21!$-C5!sb,!s69<G!sj/O4!%I[,!saDE!sa3!#Qi~!$-;MIO2S=U!#~y&=V!saA=U!#RIS!#LJ[!#S}H!#LJ~!#LJ2=U!%+A6?O3S=W!%?1g!$/#O=VO8S=X!t;E!$-4D!$+`nb!v0&Y!$+`G=Y!$uQ4=Z!#M'bQ!#LM7!#Ko&!#LM0!#In,!&WX$f6!#Ik96!#Ik+3O2f7!$,%-VQ4}Q:!'#X/Q=KQ4x!s;3!$+[2Ef6O2S=!#vE%=[!#HyP!#HC=f0fifFf!%si%fjfKfnfofwf}p+02NO!#BR$!#F~$!#G+~!#G+~!#G+~!#G+~!#G+~!#F~~!#F~X1>Q5z!&Q2%!#G-%!#FX~!#FX{!#FK$!&pM%!#FK,4pQ!&WW&=\!~9&61!&Nk/2O2S=]!}s/S=^!#F~/4pQ!&XQ&=_!s]&5~!sk00O2S=`!sk1a!$_n~!$_no<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q=4Q=5Q!#{I-6H!vn,b!#x|+61!#xs/!sI+cO2!w#$!#|K+dQ6M!sF,e!#\V%=]Q56Q62!#6`/S=fQ6Q!sS,g!#x^/62!#xJ$62!#~U1hQ6T!s[,i!#wu+=c!#~M/jQ6W!sN,k!sN,62Q6!%$3'S=l!s_$!s=$!#K&O6H!yL,m!vI,5~!vI0!sI+nO2!y]$!tG,oQ6M!sF,p!vI'`!vI$!&HY0S=qQ6Q!sS,r!vI1!':Z%60!vI2sQ6T!s[,!$,',=n!vI0uQ6W!sN,!$Xi,60Q5~!sN,w!s_$!s=$!$$?x!%2N$!%2QV!s%%!#|^2K!#LV3>!#{C+F!%rP'!#N'91Q8wO1!#N0'x!sJ'!%qp'=!s/'H!s/'!$U&&!#{D%YO2S=y!tS38p!%s'49DO3S=zQ=EO3!s$1!#O31!uR+!#O&&!#{i'<A!uG6!u++!#~G+>!sh3!#{}'8p!s8'FQ<@!tU9!#O}\BQ9\O4f8!#Oq,4!sU1afB!sC-!s2-!#|1ABQ9T!sW$9RO4f6!s^0!#Pu@!sn4MQ1Y!#gG${O4f9!sM'^!t\1O4f3!sh;!s<%P!u527!t?@BO2S=|!u9%!sM%V!t?3!#Qj]!#J_C`!'+[,!#R<k!+>3'FO1S=}!&&}%=~!#KbH~!td0O7O8S>0!#OAY!%c9D!$#MIc!#RNd!%fgQ!vl+NO2S>1O3!%bS>9y!%o3$!%jy~!%jyWMO2S>2!xgH>2!w0~!w0><M!vT$!#|/,FQ>2!vef!#[vC!%r49DO6S>3Q!%zG$!tKZ!$%vJ<J!%d46!x&$:DO2S>4O3S>5!$&7h!$f<C<K!v2;EO6S>6!#['^K!s_C!%XkP>!%ZU+!tb\!|UL9xO2S>7!t@&S>!t?,!#\xF!s=:!sl-<P!slE!~RM2!%|]&MO1S>9O1S>:O1S>;O2S><!u;+=!t@`>1Q9uQ!#9J+!sr_!%bB$!ti+!sr`!#3Z%S!|b1bQ:9O3!#;f,!+Oy$3O3S>>!}8$!s@%FO2S>?!tVK!#3\OFO6S>!%vfB\Q!'TX+WO2S>A!#74'!t\Z!yMA!t8%!+S%&S>B!$j2/!#4iAM!t{-TO2S>C!t{M!u|@j!~?$7!wM3!xfF>>Q>2!#=A/!s+->?Q<MO3Q:\O3Q>!#=?-!s$E!$3m|!s+$k!s+$l!s+$m!s+$n!s+$oi3w5__x1!t7$3wi3x!s5$8!s5$!'m|$p!s+$qi3y4__p3!s@$y!#O5b5!'?z+f<O2S>DQ56f<!&WK/!#S=&!$2R%2!$4-71>f9f:O2Q1>Q:x!$2O/!%Y:1:fC!sM&|!%Y0/6lQ1LfHQ!%Wq,!$4B'CQ!%W[-OQ1LQ;4f!'eC'Q;4Q4}Q;:!s5%!s;&=P!s;$6!s;0!ua%BO2Q4x!sB3:}!t='fGO3S>EQ>E!#`z+!$n{$>!u2%78f@O2O2fBO3Q1LfSQ10fE!~'$!$3t+!|~%f!&Vw$fE!|L$O!$p&&IO2!t&,1>Q7!s~%FfD!s~$!s[$!s?$;=fHO2fI!vI,!s+~!s+1!%Ud~opB113w!s+$x!s8$!%Up%!s8$yf0Q1VQ56f!',u$!w~&bO2f@fNfbf?f8fpf1Q4Hfc!#ls$!'vQ$!';|%4argcf\fMfTfjfqf6fDfE!%V%'u!$r}$@!%Ut0Pp+01Up+01]p+02Tp+02Up+02WO!#gM$!$6=~!$6=~!$6=~!$6=~!$6=~!$6=~!$6=}i3z2U!yh%z!s+5Q5{!$5w~!$5wh6>Q!'?L'!$rN@5!$rNLFQ6G!#lqN!#mmLHf0Q1fO2!$rz'f!#kp&!'6a$1!#|`%Q1e!s2+!#:I+M!s:&Q!'6P12!$qT$>F!#{`$>F!#}N1Q!sH&!&p;0ef3!s^&!+o`$Q>G!$eM2!sH&!'69/!#~S$!$eB0!s;'!'63-5!s9$f!'1[-!s:&!sG&6!s3+!%Pp~!%PpMMO!&y'51ffNO2S>H!#m=/>!&ko$!wo$!s3,!wp-!s;'!%Pg8OO2S>!$nP%>!+#4%>J!#AC06QQ!sI&!%Pa8PO2S>!&le%>L!x0&L!$jW3!sI&!$tI3ffQO2S>!%jR$!$jX1!s<'!$tC2ffRO2S>!%Q7%>N!xI-Q!s<'!sT/S!$jZ,!$<gL!$y2'bO2S>O!wY6EfcO2S>P!wY1P!wY/!'lf%>Q!w\2P!w\<EfdO2S>!$O#$S>S!w\&S!w\5R!w\<EfeO2S>T!sj&U!w\&U!w\5T!w\9Ef!}G$V!w\8V!w\9EfgO2S>W!tC&XQ>W!w_0W!w_3Efh!%G?&>YQ!$@OO;{Q;}Q;~Q<2Q<3Q<6Q<7Q<9Q<:Q<<Q!%HL$!%H;$!$t9$L!+^a+>Z!$t</Mf1O2S>[!x21[!x2/!s3'!#u#'>\!x2$!s>%S>]!$tB5Nf2O2S>^!sI&_!x4&_!x40S>`!x7$!sL'a!$tH5Of3O2S>b!sI&!,$W$Q>c!#wY0>d!x<$!sL'e!$tN2Pf4O2S>f!x>3S>g!xA$!s?%S>h!$tT2Qf5O2S>!'/~%>i!s_,j!vG$!%TT%>k!sY,Rf6!w2+l!#wC-!#O:Y!%L98[O2S>m!#t/3!#un&<?!$E/3!$Fd7!$FN'9F!sr,9D!#tj][f@Q9_!&dw,!#qk&!$p\,@Q9T!#rn%!&eE1bf@Q9]!#tf,!sd'@Q9XO!$q0=!&i@45Q9V!t1&!#us+!t=2Q!$p`-!&h&6!sM%N!sj/!#s\a!#m7D=VQ!&ao$!#bzY!$m}K!&Wm?12Q16O1S>n!&`9%>oQ=UO3S>p!#iBK!&^Y~!u9$=Y!#n8,0Q:1O3S>q!#n;c!wiD9pQ>3!#ps~!#ps&!w]%!&eZ&9iO!#^_/:8!&dl~!&dl,:YQ!#mW_!&[=ZGO2S>r!#we>2Q!&cf$O3S>s!&KZ0!tzD!$uv[!#qBC!#gRB!u3+!%XM%>t!%W{/S>u!#s1^!%W{I!%Wp7!w4$>t!${UN!&WCZ!&VUV=W!&VG0!zN[!&Q'C!&PV,:@O!%Y,g:dO8S>v!soe!u%;!&LnO>t!z'+wO8O8S>x!t/C!#9D@BQ9uQ:!#q63!$R9-O!#kg~!#kgU!s+$!#kI%pB013yi3{4__p4!s4${i3|4__p5!s4$|!#COb!#GL$:yfA!#k07:f;O!&Du,AO2S>y!&Cs/!sg&sfD!sg5!#Jo$4!sh%:q!&FS5=QfG!s^57!$xh$uf?O!$zD8=O2S>zfJ!tA9f!#m5,>!#lf2Q;:Q56fC!#XU1OQ1LfN!$zL%!%\x7!'`@&1af=O2!$zS5;8Q56fG!$W\9GQ1>Q=NfH!s^-;8Q!$z3+L!$z3+JO2S>{!s?%!sE'MQ4xQ;2!s;0!t$%Cf@O3!#lZ%BO!$yx,7!'Eh%7!'Eh0!s+~!s+1!&C%~!&C%/pB113y!s+${!s+$|f!#q6&w!$\:$!#S|&|Q;>Q;?Q:zf9fGfNfUf~f[fMfFf8fTfwfqQ3Dfx!#lV%+01@f=f>!&CD'YfZf`!&C>4!%`L'!&C4$W!&C4$!#l9,2!+JF$!+6/$!+Oj$u!s+$!#gk$w!s+$x!s+$!%`{~!%`{~!%`{~!%`{~!%`{~!%`{~!%`{$!&<n~!&<nMO6Q66!%`I~!%`Ih!#m#~!#m#J!${}L<fQ<hQ<iQ<lQ<mQ<pQ<qQ<sQ<tQ<wQ!%Z9$!%Y|$!$ZrM!$|OL!#k>~!#k>LF!#k>9GO2S>}!#aW0}!#aW-}!#aW1Q6M!s;'!#k>8HO2S>!$XF%?!'{L%?!'{L4!sI&!#k>8IO2S?!$\U%?!$&`%?2!#f`3!sI&!#k>5JO2S?3!#aH2Q6WQ!s<'!#k>4KO2S?!'{_%?4!#f]-!s<'!sT/LO2S?!'{V+!#f]L8<Q8>Q8?Q8BQ8CQ8FQ8GQ8IQ8JQ8LQ!'[c$8NQ!#f]'>!+D;+!#fZ-?f1O2S?6!x%0?6!x%-!s3+!x%/!s;&!#fT5@f2O2S?!+95%?8!x$&8!x$4!sI&!#fN5Af3O2S?!%cO%?:!x#&:!x#59!x#51>fBf4O2S?;!w~8;!w~51>fCf5O2S?!%\5%?<!w}0<!w}/1>fD!#f<'!'_Q[!#e@%=H!#eI+!%[u$!%[g$!%[NF!'R[-!%Yi:!#elI!'Oq,Qf4Q9UO!$Zu5S!#eM&@Q!'Mt>[!#dz2!'L_%d!#d>G!'FDY!#cVLk!#U~+>o!#^XP!#c0~!tk%CQ9uQ!#bzN!#]4C!%X`E!'&sC!%Y&~!%Y&,!'@NM!%Xl~!%Xl,!'=dM!';jD!'9ZD!#^cD!'5$D!',rD!%TvD!''2,!%S_>O!#Z9~!#Z9T!#Yf^!#QR$9O2S?=!#Yp92f3!#Wk$>yf:!#Yf4n!#Yf:ff7O2Q!&z',!#XD$=QQ56f>!#XD5Q!$Gp'!#XE79!#XE+:O2f=!tY4?=Q56f!%qO1!#Zi+L!#\++FO2!uA8Q56f:!sf;8!sf,GO2f;!#Zn4!#Ym&!%Uz7CQ1>Q72!#Ym/!#ZM%6Q56fH!#ZM9!$1I&1hfC!$FR0Q;7Q;9Q!&v{'!#ZG1!#Y~$EO!%Tx0DfEO2S?!%zr%?!%zr0!s+~!s+=!&v>~!&v>2!#Yg+jfqfwf~fMf8fFfb!&v$%!$G?&fifp!#Yf,!&v&?Gp!&v&/V!#Yj$!#Qx$!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj~!#Yj&5x!&o#~!&o#h!#Yjp!&nx~!&nx~!&nxr;BQ;DQ;EQ;HQ;IQ;LQ;MQ;OQ;PQ;RQ!&k2$!&jx$!%W;~!%W;D!$=jL>ZQ>\Q>]Q>`Q>aQ>dQ>eQ>gQ>hQ>jQ!$:&$>lQ!#B,1!&]D9!$5I04Q!&[v%!s=%<Ff2!%&n/!+}&'O!&\5|>wQ!$%v~!$%v7<N!$%kP!#~ED!#|},!&T|]<Yf0f[f~!#pt,!#=r0!#=h+!'4g%!&R+-!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~!#pY~6Q68Q!'-N$eQ6!#bO&=!s1%!#=}~!#=}~!#=}K=\Q!%Mh'!#>'-=_Q!%M;~!%M;G!+fb'!+k9&1e!s7&!&PT%!#k+%26f1!#f-%!s,1!#j#-Q6!,&'%Q<g!s^,!sW2O2S??!#jH0?!sF'1e!s3,!#jH/!+eW%!#jH3Q70!t@'k!t@,3!t@5!+K1%?!$+m%?!$+m0Q6QQ!sI&!#ji4Q73!t2'o!t2,4!t25!&Ma%?!&N/%?C!#k24!sI%!#k21Q1e!+l4'!wE,!&Q{&!t?'5!t?5!+gQ%!#kc1!+gg3!u;%6!u;'v!sz,6!sz5!,ER$Q?E!#l+/!s<&!st,7!st'z!st,7!y791YQ=bQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ!%Pn2!#EYu=mQ=oQ=pQ=qQ=rQ=sQ=tQ=uQ=vQ!%Nq1!#wI'b!{D4!s>%cO2S?F!z|1F!ud'1e!s3,!z|0!+ku%!#wI7dO2S?!&S[%?H!z\&!$dO&!z\-!&T?%!#wI7eO2S?!$dM%?!,i/%?J!z<5I!y03!#wI&fO2S?!+l5&!yd1!$d=3!tC'gO2S?!+l9$Q?L!yD0L!yD/!sT%h!x|-!#3z'!$c3&!yX+[!yQ2!#3b->Q!sN,\!zo-M!wT1M!sg'1e!s3,!wT0!$f'%!#3R4>S!t0,]!t0-!'86%?O!wd&!u+%!wd0!$fK%!#3B4>!'6S,^!sz-!$eF%?Q!wt&Q!wt5!$eQ%!#324!$cu'!t#'_!t#-!$eC%!x42R!sr3!tk%X!sj,`!sj-!,Jw%?S!xD0!,K5&!sd+Y!sd,a!~R5!$he'i!|Z8EfjO2S?T!x+1T!sl'1e!s3,!x+0!$g/%!$h_7kO2S?!,jR%?V!wt&!';H&!wt-!sI%!$h_8lO2S?!$gB%?X!wd&X!wd5W!vp3!$h_&mO2S?Y!wL8Y!wL5!sZ%nO2S?!'<M$Q?Z!w<0Z!w</!sT%o!w+426!w+926!w+%!$g\0?!$g\-?[!w+7[!w+;26!w+%\!v@&]!w+&]!w+5\!w+;26!w+%!$gu%?_!w+&_!w+5^!w+826!w+%`!w+8`!w+826!w+%!'?&%?a!w+0a!w+226!w+0!%`Y~!$Ktb!s%M!$ho2!$%2&!&]c'!&\K+k!&]Z4<?!+SE+RQ!+Zo%2O1O2S?b!$i9'!$i=6!sZ2!s%:92O1S?cO1O1S?dO1S?e!+\r,?f!+[O&Q99!sy08}!s@+=D!u'1<Q=yO3Q=z!tj-!$jv%P!ui0!+a$+!-qD-!s%>!-tz>!sb~!-uN-!s$~!s$'2S?g!w+&9!s4$h!xq,!vV$?gQ!+Yi-!s:'!yU5!+^U&!%gW%!&cQ,!wA0!v?e!sb_:!uy5S?i!v66!s$W2Q!+_Q-!zE9!&fU'!{{+?f!se%S?jO!+^936Q!wW-97!{b3!+cb-:!t639B!w}2!%lB+v!wi%C!sG29E!w}&!s:2yO3S?k!|]:!w^J!s%\!-~9c!%n~$!%n/+<?Q=!+dA9!#3AB!+R\'2!s24!s%5!uD82!s/-!s\;!sb>!sA$!zoWS?l!sKEO!sO$mO1S?n!~z%oQ8y!~G;!ty,!uf>!sJ2!vA8!yRA!vGA9!uHE!s$YS?p!|3%A!#4v4!sA'y!yL/g01>mg01?YQ1YQ>;g01@:!vO,!#5U2!s/~!s/&>!#9@p2Q14!xk1!wi5!xb2!s/m:!~dg!s$,2O4O3!#7AD!#7G%j!s`0!#7H3!s[%?e!sB-!s9&d!#@_+!&x;0?c!so/8!#7`3?!#7'5>!s:6A!s:6!#7{+>mQ?k!#5=>!%~10?o!'TK-8!%}J&<@!sF,!{X'!$F~,!%~w;1!y/22!s%=!yb1!#4XJO1!'VM0!#;'2u!sG$?b!sG;?m!sG$<@!~?5!t{?!s%=?n!u%F1!#>g$D!vg13O2!s$1!&#KU!s+&MQ1YfNO2fN!$J>,N!%~]$!'Vr29!sU&G!{x$!sM$!sq/afN!sG&DO2!%}X,!se'!sD'J!se%!&$1ANQ=|O4f6!&$1$N!sJ:!sx%F!t>$8!sD:L!t>'!&}RGNQ={!&RJ5!ss'H!ur9P!sG+E!tZ$!sE+V!s?+K!um+N!tM@!sT%C!sm1^!s?+I!tO&3!s_5!sQ%\!sQ+M!uo,!#~3D!%~k\!'#:DR!%j|:PO!%,r^!&zLK!+R'3!%,~+PO2O3!%$$h!%3BDk!u~;QO!%0r~!%0r1rQ>4!%0g>8!v1$!%zYf!%6MG!v1:R!v1~!v1,!+pW>2Q1!/;I$3!%6j~!%6j-!+sx;S!y6~!y6-!u}%o!xj$!v6=3Q!%>X&!&/^~!&/^,=V!v6;T!y;~!y;-!$[H$p!xp~!xp'!+lwH!&1c~!&1c7!xh%>9O2S?q!s4&=}O2S?r!&5xA!+~,%!+lI0!u&Z!%52C!+g$&20O2S?s!%4?2!&6U\:!%zt'!weA7Q5`Q!tG+!we_!+fwU?sQ!+fw0!{DJ!#;d3?s!x/'AO2S?tO3Q:7!$eiN!+}'~!+}'+>1!'<q$!$ga+s!'<}P!s=;!&98ZUO6!w1B=!&mhk!&9_U>5Q:=!&9FeP!v=ZV!v=DE!'<o~!'<o7Q!v=,:UQ:E!v=N!'yq~!}O4:]!'yXg:!&ob+!'>\F!sl;!'>:ORO!+k,g!&;sF!&:{a?rQ!&:{k!&;o$!#Ah+:!#\6$!t#e?qQ!&;|k:?Q9uQ?t!srK!~MPW!~MC?qQ5\Q!&;2~1YQ!&:z$>1!#=VG>1!sS$!&:o5!+msL!s$=!$qG~!$qGB3w!s+$xi3}5__x19!s5$}i3~5__x20!s5$~i40!s5$1pB0140i41!s5$2!s5$1i42!s5$3!s5$2i43!s5$4!s5$3i44!s5$5!s5$4i45!s5$6!s5$5i46!s5$!uc$46i47!s5$8!s5$7i48!s5$!td$48i495__x3!td$4!+p,$!%Nj/!s+${!s+$|i4:4__p!t6%:i4;4__p!t5%;i4<4__p!t4%<!$&?~!$&?9!&<>$>zQ56f=!&<40!$qN%4fP!$qF45Q1>Q>K!+ih/!$rf%}fS!$r^5!$sF,QO2fF!s^4;2fV!s^5<y!s^,R!+k}1!s^&8fY!s^51>fIfJO!%Qj,SO!$sD0!sd&6f\!sd56!&kw+fT!$s=1!$xH-!$;d$f!$;c1!tS/A!%NI$!ss'UO2f!-',,Q!-&f,fU!ss%U!-&d/Q7O!+n5'!wA&!+n2&20fGO!vS$!tj2=PQ56fA!tc=DfT!tc/WO2fBO!$w61feQ56fW!$w59PQ1>Q?5fXO!$w51fhQ56fX!$w49WQ!$w4'LO2f!,t3,!+2,/!%|F$fS!$zi9I!sl'afMO2fT!sl-!sf%YO2Q!-{Z&!z{,!sI&>{!%Sg+\!sB2;<!+p@+X!sB2!s<%!vW$!uy%fWO!uN'O!s2-Q!s2-NfV!&BL$tQ10fS!&BL8SO2!sD&!&BL+>fS!+3b3TO!$z&0SfTO2S?u!$:+%u!x^0!s+~!s+~!s+<!&C^~!&C^33}!s+$~pB114!tL$41!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!t$$!%W=;!sJ$:!s+$;!s+$<!&Dl$!xJ$p+01F!xd&Uf~O2Q!%WU'56f!$Ul&6!-G-%f9f@!%Wh%\fifq!'SK%f[f8!+t8%Tp+01Mf1Q4LQ4H!$}?$j!$|i'N!&E\4!$}[%pfwf6f=f>fDfE!%XI1a!$}g&!$fo0Kp+01Lp+01Rp!+tg&!uF$^p+01fp+01ip+020p+024p+025p+02=p+030p+031p+032p+033O!$fu$8i4=3r!+jc$4=i4>3q!s3&>i4?3H73!s3$?i4@3H7!s@%@i4A3H71!s3$Ai4B3H70!s3$Bi4C3H69!s3$Ci4D3r!+kY$4Di4E3q!s3&Ei4F3H68!s3$Fi4G3H67!s3$Gi4H3H66!s3$Hi4I3H65!s3$Ii4J3H64!s3$!$b]$!$iY~!$iY~!$iY~!$iY~!$iY~!$iY~!$iYSi4K!/-}%!za%Ki4L!s7&!{A%!$ii$!$i{~!$i{IpB213zQ3IfBO6Q3:fDO6Q39fQO6Q36fU!sH,DfX!s3,>f[!s3'!s+}Q3H!-{\~!-{\Z!/+DK!':_%!/+:4MQ5OQ!-w=q!yb~!ybH2O6Q3C!/2V~!/2VZ!wve!/-bj!wj~!wjM=!wj$f!wj~!wj~!wj=!/B&$!wj~!wj~!wj43Q3iO6Q32Q3hO6Q2~Q3gO6Q37Q3cQ2[Q2\!sN$2z!s6$XQ2]!s^%0Q3eO6Q2yQ!/kD$!/mA-x!0'q&3c!s3&!si$hQ3aO6Q2dQ3`O6Q2_Q3_O6Q2UQ3]O6Q2TQ3\O6Q2QQ3[O6Q2Y!/tL+!09t24O6Q2O!sF1kO1Q2M!sA%RQ3YO6Q2LQ3XO6!0:u/2KQ2N!tl%!/uR'!s9$!s_$3ei4M3U!,0^$4!#@H$zi4N2U!#Z6$Ni4O2U!#ZP$Of1f0O2n20010!s#$12!s/&pB013vi4P2U!#[2$P!sR+1!sR;Q2U!#\}$Q!sRER2U!#]`$R!sRES2U!#^C$S!sRET2U!#^~$T!sREU2U!#_a$U!sR=i4V1a!vi$Vi4W2H!#Hp$Wi4X2H!#Ho$Xi4Y2H!#H:$Yi4Z2H!wA%Zi4[1H!s1$[o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$qHp%1p%2p%3p%4p%5p'2p'3g01kgg00<>S10Q10g001^S11g01mWS12g00MbS13g00NLS14g002XS15Q!s%1g003bS16O1O1S17O1S18O1S19!s7%:O1S1;p,5mbaseO2S1<O2S1=Q11Q1<g01nSO2S1>O2S1?g008]S1@g0097S1Ag009US1B!sP%oOO2g00:5S1CO3S1DO2Q10Q1?Q1D!s/$0Q!u4$^OS1EQ!u7$2:S1Fg003=S1GQ!s%B!u9&HO1!s$3S1IO1S1JO2p,4VTOPO2Q11!s2&Q1<O2O2Q1@Q1AQ1B!s=+FQ!vK4Q1:!sz,K!s/'LO2Q1CO3O2S1Mf!uH%0Q1=Q1>!uQ$MpB1000f!s:,g0000!va$!t38!s%n!v?/I!v85!s$YS1Np,3uspO2g020GS1O!x+%Q1E!uIL!te+5!s+a5!s>:6!tz'PO1!s$uS1QQ1JO2S1Rg00`LS1Sg00CES1Tg020bQ1<!v'$3Q1;p,2spO2S1UQ1S!s%$FQ!|s%V!s1$KO1S1WO2Q1WO2S1XO2S1YO2S1ZQ!yr%LO2S1[O2S1\!w'$[!zr$S1]!zu-!s<$!zH'Q1OQ1\Q1]g00`iS1^!sJ$[!sU'!{I+[O3S1_eS1`Q1_Q!sM$g0065S1aQ1aQ1Up,5CHEADO2p,!tl%b!sk-STR0Q1bO3S1ceS1dQ1c!sk+aCS1eg00acp,4rseq!u|$p,3topp,4argvp,4envpp,6execfnO6S1fO1S1g!t2,1WQ1gO3S1heS1iQ1h!t/%Q!t&$be!sp;3S1jO1S1k!t|-LSTRQ1kO3S1leS1mQ1l!ss/cm!tw+!sz/O3S1nO1S1o!sq,!v2%Q1oO3S1peS1qQ1p!sr/e1S1rg00eT!ss22S1sg00fTS1tQ1tg00g3S1u!yh%vO2S1wO1S1x!uw-GQ1xO3S1yeS1zQ1y!t6/gRS1{g00V4Q14!yj$O1S1|g00h2S1}g00hNS1~Q1|O1S20Q1tQ1uO1!tc&g00hnS21!sE&2O4O2S23O1S24!tO,2L1Q24O3S25eS26Q25!tP+Q1{Q1|Q1}Q20Q1u!s}&Q!sp'7O1S28!sp/0Q28O3S29eS2:Q29!sp020!vD,2;O1S2<!x+-envcQ2<O3S2=eS2>Q2=!sd5argvO2S2?O1S2@!sd-argcQ2@O3S2AeS2BQ2A!sd'!}X%3to!tF$C!s[-utopQ2CO3S2DeS2EQ2D!s['U!sM,3uspQ1UO3S2FeS2GQ2F!{k+iNS2H!ym&O1!v$-RZQ!s?/3S2IeS2JQ2Ig00k:!xU$!xn,B!uZ$sO1S2K!#6^&!#;4$2LO2S2MO3S2Ng00ka!tl$A!sc%O1Q1Af0i201xpB0120!s>-!to%lF!s9%f1f0O3O1i211y!sR$1!sX%p,1G!tS%^!t]&O2Q1x!t#$!sz&2MO1g00ldg00mIS2O!tR'!wa%e!sR/!s]/O!x-+f0O1O2!sI'wQ2Mg00mhQ2O!s%&!sw,r!sz'eQ1Bg00nNQ1sQ2K!sr&2KO2Q1vQ2L!s7'LO2OBO<O<f7O4S2PQ!vG$o1S2QQ!{R%RQ11Q1CQ2!zs$Sg00oVS2Tp,3apcO1!sD%g0109!s9'O2S2UQ2QQ1fO1S2V!sg&1gO2S2WQ2QQ!{b%X!t$'8O2S2Y!s?$!zY$Z!s?'@O2S2[!sq$jO1S2\!sq'kO2S2]!sX$!{q$^!sX'<O2S2_!sX$nO1S2`!sX'oO2S2a!s?$!y@$b!sX'KO2S2cg021?Q1<Q1YO2S2dg021aS2eQ10g012aS2f!sD,g!y+%Q1ZQ1<O3O2!#=u&Y!#9p$2h!sG-YO3O2O2S2i!s5$Ag011Hf0!#:U$2j!tU%f0O2!tx'!s>$k!s4'Tf!#;$$O2!#A]$!s+%S2lg010WS2mQ2KQ2Lf3O3S2n!uK'L!su+2MO2S2o!s]'pQ2m!u?$!t4$q!t4'<O2Q!tB,B!sH,rO2S2s!tI1tg014=S2uf3!sL&vg014^S2w!un'LQ1!~w$xO1S2!}c&f4Q1aQ1S!sD$Tf4!uM&Q1B!s2+O3!t2'zg0157S2{!sB&S2|Q2f!v>,}!w9'CQ1Bf5!s<&~O2Q2fQ2~!vQ0S30g015^S31!sP'3!sN$!tu%2S33Q10!s7'Bf6!sJ&4!vc%34!sL$!st,5g016ES36!sP+7Q2x!uq'Tf7!#?P+!sY'8g016kS39!sC&S3:!sY-Bf8!s<$f8!sX,;Q1T!s=&S3<!sM&9!s6&=!}r$u!wm+3>Q!w+'!s:$!w,,!sI,?O2Q2r!w&-3@Q2{!sF,AQ!vs%2s!va$r!va2BQ31!sS,CQ!vR/2r!vH%2r!vH2DQ36!s[,E!ui,3?!v=0FQ39!sN,G!sN,2r!|p$!sN'H!s_$!s=%!uw$!{b$O2S3IQ!z;+2!z;&3JO1!s9'K!v2&2!v2$!s\+KO2!|/$!t0,LQ2{!sF,M!z2&!|^%0Q2o!v:$M!#66$!u]+NQ31!s[,O!sJ$!yq%!vB&2L!t5$!vB$M!vB2PQ36!sc,QQ3J!vB'K!vB0RQ39!sN,S!sN,2MQ2K!sN,T!s_$!s=$1Ap,3Mr0!#=V%1g022;!#@]$3Up,4hid!sB-1NRS3Vp-0!s%%Q!#9L+!s%,g017QS3Wg0181S3Xg018]S3Yg019IS3!#56%:[S3[!s1%;D!s-&e!#=&$2S3\g01:2S3]!sy$t!s%1vO1S3^O1S3_O1S3`O1S3aO1S3bO2S3cO3S3dQ!t6$Q!sg%3aO2S3e!s:1`O2S3f!s:'[!s+$\!sC'_O2S3gO3S3h!sB31vO2S3iO3S3jO3S3kO3O3O3g01=US3lQ!uW'<CS3m!s1&l!s_$!w[$n!sm'uO2S3oO3S3p!tg01tQ3bO1S3qO2S3r!u'1^O2S3s!s:'i!sY,1u!vW%t!t\%!t^$>AS3uO2O2Q3WQ3XQ!tk'Q!v%,!uv+h!s/'sQ3o!sj'Q3uO2Q21Q3XO1!s7$1~!s2$g01@[S3v!sX$!s+,g01AWS3wQ1Af4O2S3xf7g01A9S3yQ1AO1O4S3zf7Q!s`4Q!s[%6O2S3{f7Q!sV+!s2/S3|f2!s5,O4f1!sp7!sv-5O2!ss;!s23!sh:7O2S3}!s_<3!t]/S3~O4g01B5S40!s<$g01BSS41g01C7S42!s;'CbS43g01DAS44Q44g01DaS45Q41Q!sL&Q43Q!sB$Q45g01EAS46!sB;eS47!sB:FIS48!wa%G4S49Q!zG'4:g01GWS4;Q!s<&CO2S4<!u8$H>S4=O7O6S4>g01H^S4?Q44O1Q!t79Q!t2'I@S4!#9X$!#VC$!#V@$2S4AQ4;g01IcS4B!sQ%JFS4CQ1AQ4:Q!sZ&!#Ws$8O1S4D!s]%EO3!sC'HO2S4FO3S4GO4Q!tm$8Q!te+!vV8!s=<!u;>Q4<g01JiS4HQ4:!t8&S4I!t9'g01KPS4J!w6:Q]S4K!sB7f9O6S4L!tJB!vZ'!uv'MQ!tU/!ui_>Q!x1G!wP-9!tP%NQ4;Q!wz$Q!wu36O2S4OO3Q4MO3!wZ+S4P!trBg022]S4Q!tU9!vx8Q!vs::O6S4R!uIB!u9%A!vc+!t2R;O6S4S!t2Fg01^lS4T!vf-8O2S4U!vX'!s+%!||%VO2!s1'WO2S4VO3Q4VO3O3S4W!z5+X!t~%!xaB!th@!t2%NO2g01L4S4YQ4U!t-+Z!t&aF!vx$<!su+[!tygQO2S4\Q4Y!wz,S4]!z}J!wC%\!sr'JO2O3!sq$!wB%OQ4:O3S4^!zm+!s$/g01M>!t+,5O2S4_g01M`f0f2Q1^Q3Vg0!{}$`!#W0$!s6%Rf0f2O2Q4`O3dg01P>!tK$Cf1O3O4S4ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x!#V>$5i264__x!#U3$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__p!t0%<i2=4__p!t0%=i2>4__p!t0%>!#Cr@Q2xg01P]S4b!#E2%4c!#O0%2!#K%'f7O2f3!#Gh,4d!#Jf$f9Q2f!#L\%!#Fk&Q!sg+7!sg,3O2f8!sg/eQ2eQ10f;!sR'f4O3O2S4fQ10f<!sh,Ef6Q1XO2S4gO3S4h!#P\$1Q1Nf7O2S4i!sQ,CO3S4!#Sr$Q!sC%!#RK$RQ1S!#NQ&4l!#Sj0!s+D125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q2hQ2g!#UR%AO2f;fAfKQ1Uf:Q1<fBf@fFfGfLfdfefgOAi2?7__arith!y]$?i2@!#I5$B212@i2A3Mr!s3%Ai2B2r1!s2$Bi2C2q!s2%Ci2D3H15!s3$Di2E3H14!s3$Ei2F3H13!s3$Fi2G3H12!s3$Gi2H3H1!sg%Hi2I2!t3&Ii2J2q!s2%Ji2K3H1!s3%Ki2L2H9!s2$Li2M2H7!s2$Mi2N2H6!s2$Ni2O2H!tW%Oi2P1r!s1$Pi2Q1q!s1$Qi2R2H!tl%Ri2S2H!tk%Si2T2H!tj%Ti2U2H!ti%Ui2V2H!tP%Vi2W6__sat!tT%Wi2X7!s6$!tq&Xi2Y!s7&!sd%Yi2Z2z8!s2$Zi2[2H!s2%[i2\5cstr!u9%\i2]!s5$!u<%]i2^!s5$!u?%^i2_!s5$!u+%_i2`!s5$!u/%`i2a!s5$!u2%ai2b!s5$!tO%bi2c!s5$!to%ci2d4cst!v5%di2e6heq_G!sD%ei2f!s6$RZ!s6$fi2g7heq_us!#3x$gi2h8!s7$to!s8%hi2i!s8$argc!s8$ii2j!s8$env!s8%ji2k!s}$L!t5%ki2l!s6%!tr%li2m5!tU$!s5$mi2n9heq_CHEAD!s9$ni2o!sz$LSTR!s8$oi2p!sZ$W!s5$pi2q!sG$STR!t3%qi2r!s8$VTOP!s8$rQ!#p{%!#p<$!#o9$!#nJ$!#m\$zQ1yQ!#k-$!#jB$!#ib$!#i&$!#hS$!#h3$2JQ2IQ2PQ2NQ2RQ2SQ!#c;,2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ!#`K&Q2jQ2lQ2nQ2pQ2qQ2tQ2vQ2zQ2|Q30Q32Q35Q37Q38Q3:Q3;Q!#ZY$!#ZO$3>Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ!#X$13IQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ!#U6>Q!#U+3Q!#U#&!#808!#PJ%Y!#P/&!#Sa'jQ3oO3S4mO3!#Pi,!#R''!#Qp'c!#Sj3eO3!#Q7,sO3S4n!#Q&/!#Qi+Y!sc4rO3S4oQ!tE;!#SJ'qO1S4pO2S4q!ta4!u:+eQ!tH,!tJ,!#RP5!#P%0zf2!s1'|!#Ov-!#QI$~O4Q!#Og%!#Ht~!#o&'2S4rQ4;Q!#M/e!#LU'!#GJ;!#MQ@Q4YQ4M!tU&Q4L!tZH!#JNBQ!#JIQ!#J-Hr!#J-D!sl@W!ub$!sl'Q!#HyI!#H?D!#Gja\!te2!yeH^!s[0!#G;0Q4_Q4apB212!#:7$!#:L$!#EI$!#EA$!#E9$!#E1$8!#ES$!#EK$!#EC$!#E;$!#E3$!#3p>!#DE&!#A%%7O2f9!#DE+eQ2eQ4f!sF&4gf4O2Q!#CW%4iQ4jQ!#C6$4lf8!#C'~!#C'$f0Q2gQ2ff!#YE$!#BzA@!vQ$?!s+$!s2%A!s+$B!s+$C!s+$!#;g$E!s+$F!s+$!#<4$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#;j$Q!s+$!#<Q$S!s+$T!s+$U!s+$V!s+$!#<`$X!s+$Y!s+$!#>l$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!y#%b!s+$!#>[$d!s+$e!s+$!#LW$g!s+$!#Ec$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#?u$!#Cj$rO4!#>&~!#>&lmQ1SQ1Tf1!x|$!#JJ%s!s3&1Q1CQ4s!#v=2!sW$3!sW,!#Lu/!{\&!#wa'4O3!#?5,u!#uH%!#r0'f5!#v6/!#tp$O2Q2~!#ML+Q2{!s?&!|u/Q34!#ug$34!#NF031!#ti%Q!#uQ1!#Ly&t!uR%4t!#nk/Q36!#u3&!#r$+<!#nd,Q39!#tb%!sG-=f9!sF+1T!#tr%!~u$Bf:!s3+2uQ1S!w&/!#u$,S!#{J%S4u!#u2/4u!v&'1B!s3,!v2-!s;'!v30!wf$!#zY&4v!s-&w!vH%4w!vH3Q!sI&!vI2Q1S!#z9&4x!s-&y!vT&y!vT3Q!sI&!#xu-Q1S!#z+&4z!um&!vg/Q!s<'!#xv,Q1S!#yj&4{!sD%4{!v{-Q!s<'!sT%4l!s4+!#ER~!#ER<g023AfHfAO2Q2e!{5&HfAO3S4|Q2wQ4|!#@r$}eQ4}!#W5A1!#F11f!#EpQfO3Q3g!#D>1S4~!#Ee<!#tP,4pO1S50O1S51O2!#Fb+!t5+eQ!#s4&!sp$e!tk-m!s+$nQ3t!s^,!#FR31tQ51O1S52O1O2!sD'gQ3s!u$2O2S53!#rT3!t2+!sv$52!tr/fQ4o!sg+S54!sc&!s/+!up+4oQ3o!u7&!tl-50O2Q4q!#Hb/t!sP&!ta+5!s|'!s/+!ts'!w$+!sJA!#Hg,!s$7!#H{8!s+%xf9!#r=58O2f9!#r-,9!#IB/9!so7{!sW05!s2-!#tJ?!s@%!tS89!tSU}!sW;!#t@0!#KOEQ!#E:U!#3p$PO2S56Q4;!#KU,!#rT$7O!zd$7!}n$58!#fC&59Q!#tr8Q59O6!#GcE!#MKaA!#o1<GQ!t|%O3Q4F!#o3,!#M^~!#M^CO!vW+:!sVBO!#s,~!#s,7!v^$56!#jm$5;!vx658O3Q4O!vk~!vk,!#qTBE!v>~!v>9M!v076O3Q4E!v0f!ySE5;!#Oh3!sr\!vW+!sr+5:!#P$$!t%B!#x0f<O6!w1H!#x,[=!t/JW!yT,!#U=~!#U=+!#uIJO!#w'/!#Tk0!#Tsli2s4__x!s@%si2t4__x!sH%t!#U7/B!#s<E!s%%!#Ct'4f7O3S5<Q5<Q!#sO&O2!#rh+3!#rh+:O2S5=f4!#I9-!#V2,3O2Q2f!#I/%!#sY3Q1S!#KA&!sw+;O2!st5f>Q2ff;!sl9f;Q1aQ5=f<!s]-!#JU%S!#Kt%!#OR,!#W42!#th%!$P/%f<f8!$IT%fB!s9'Q1Ef:Q1XO2!$IN$!#t_%;O2!tP,CO3S5>!#t\%;O2Q5>!t4/!s+\!#XZNs!s+$t!#Xf-!s+$!#tk2IO2f<fCfIfTfJQ1Uf;!#Xs$1fAfGfHfNfOfRfUfmfnfpO!#XE$?i2u3H2!#mo$u!s+$!#Y0%i2v2!#p2%vi2w2q!s2%wi2x3H2!#mK$xi2y3H1!#r<$yi2z3H1!#qg$zi2{3H1!#qe${i2|3H1!#qc$|!s+$!#Z1~!#Z1Qi2}!#t2%!uX%}!s+$!#ZB~!#ZB[Mei2~1!v6%~i302Y3pB0130i312Y2!s2$1i322Y1!s2$2f1f0O2n200100001012!s/$0!$WB$~!sF?212~o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&7zp%1p%2p%3p%4p%5p%6p%7p%8p'2g008]S10g00V4S11g00NLS12g002XS13Q!s%1g003bS14O1O1O1S15!s,%6!s,%7O1S18g022;Q11Q12Q!sG'9O1pB1000S1:p,3Mr0!s+%O3!sO%g003=S1;!t4$!t++<O1S1=g023gS1>Q1<f0g024TS1?Q1<g00:5S1@g0257S1AO3S1BO3S1Cg01NRS1Dg00`iS1EQ1Df0O2S1FQ10Q1DQ!ss%1Q1BO3f!tS$D!s@03!s@-0Q!uI$5SS1Gg0275S1Hf4O2S1Ig00WkS1Jg00>GS1KQ1Dg028_S1Lf1g00[iS1MQ1@O1g00h2S1NQ1Lg02:IS1Of4O1g02<1S1PQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!tv02!tv$S1Qg01O2S1RO3g02=`S1SQ11f0O1Q11f1!tN$<>S1T!sd$1f2O1f1!uU&g0097S1Ug00MbS1Vf3f2O2Q!s/$1O2O3S1W!x&%!sc$UQ1Vf2f1!sI%2f!tr$!s}&3O1!sA$3!xZ'XQ1W!sB&4O1!t$$!sB&g02>>f2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1YQ!ua3Q1X!vJ$1!s+$2!s+$3S1Zf0Q1<f4Q1BQ1EQ1Ug02>bg020bQ1VQ17p,5mbaseO2S1[g01^O!s>'2spO2S1\g02?bO2S1]O2S1^O1S1_O2!v4%p,4VTOPQ1_O3S1`eS1aQ1`!t8'065S1bQ1bp,3uspp,5CHEADO2p,1WO2S1c!sn-STR0Q1cO3S1deS1eQ1d!sn+aCS1fg00acp,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1gO1S1h!t2,1WQ1hO3S1ieS1jQ1i!t/%Q!t&$be!sp;3S1kO1S1l!t|-LSTRQ1lO3S1meS1nQ1m!ss/cm!tw+!sz/O3S1oO1S1p!sq,!v2%Q1!sC$qeS1rQ1q!sr/e1S1sg00eT!ss22S1tg00fTS1uQ1ug00g3S1v!#3K$wO2S1xO1S1y!uw-GQ1yO3S1zeS1{Q1z!t6/gRS1|Q19Q1Ng00hNS1}Q19O1S1~Q1uQ1vO1!tO&g00hnS20!sE%21O4O2S22O1S23!t;,2L1Q23O3S24eS25Q24!t<+Q!t7'Q1~Q1v!s}&Q!sp'6O1S27!sp/0Q27O3S28eS29Q28!sp1~!v0,2:O1S2;!wp-envcQ2;O3S2<eS2=Q2<!sd5argvO2S2>O1S2?!sd-argcQ2?O3S2@eS2AQ2@!sd'!|4%3to!tF$B!s[-utopQ2BO3S2CeS2DQ2C!s['\!sM,3uspQ1\O3S2EeS2FQ2E!{W+iNS2G!yY&O1!v$-RZQ!s?/3S2HeS2IQ2Hg00k:S2J!xD$!x]'g009US2K!ub$tO1S2Lg002:S2M!#9j+S2NO2S2OO3S2Pg00kaS2Q!t|$U!sp%O1Q1Uf0i241xpB0124!s>-!u#%l!#9Z$U!#50$O1i251y!sR$5!sX%p,1G!z?%E!tj&O2Q1y!t#$!sz&2OO1g00ldS2Rg00mIS2S!tU'!wt%f!sU/!s`/S!xA+f0O1O2!sI'xQ2Og00mhQ2S!s%&!sw,s!sz'fQ2Kg00nNQ1tQ2L!sr&2LO2Q1wQ2N!s7'!vE$TOBO<O<f7O4S2UQ!vP$o1S2VQ!{h%Wg001^S2XQ1@Q23O2S2Yg00oVS2Zp,3apcO1Q!sD$g0109!s9'O2S2[Q2VQ1gO1S2\!sI%Q1hO2S2]Q2VQ!{}%^!s?&27O2S2_!sX$kO1S2`!sX'lO2S2a!s?$oO1S2b!s?'!zf$c!sq$!{N$d!sq'?O2S2e!s?$!|M$f!s?';O2S2g!sq$!yS$h!s?'LO2S2ig021?Q1[Q1]O2S2jg021aQ1Tg012aS2k!sA'!y1%Q1^Q1[O3O2Q1T!so$]Q1[!sD0]O3O2O2S2l!s5$Ug010WQ2LQ2Nf2O3S2m!tO'NO2!s1'OO2!#<g%2n!zN'17Qg0181S2og01=Ug019I!s@%:[!s-%;D!s-&e!{m%2g01:2S2p!sj$!#5F$O2O3Q!s8&vO2O3g01>AO2Q20Q2oO1O3Q1}!s0$g01@[S2q!sz%AWS2rQ1Uf2O2f1g01A9S2s!|@$O4g01B5S2t!s5$g01BSS2ug01C7S2v!s;'CbS2wg01DAS2xQ2xg01DaS2yg02@_Q!sN&Q2wQ!sD'EeS2z!s?62ACS2{g01FIS2|!tm%I@S2}!uK$4!um$GWS2~Q!s9&!~t&2O4S30g01H>S31O7g02Ac!t-4Q2{O5O6g01H^S32Q2xO1Q!tV6Q2yQ30Q31O7O8g01M>!sI,yO2S33g01M`f0f2!|{$DQ1R!y0&Dg01ORf0!#B}$RO3dg01P>!tz$@f1O3O4S34i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#B9$9i2:4__x!#3<$:!~}'!tJ%2BGf0!#C~$R!#Cx%Uf1!#CX+pB1129!s+$:f0Q1VQ1<Q1BO2!s1%fOO2fLO3i2;7__arith!tP$;i2<6__sat9!s6$<i2=2z8!s2$=i2>2H!s2%>i2?5cstr7!s5$?i2@!s5$6!s5$@i2A!s5$5!s5$Ai2B!s5$4!s5$Bi2C!s5$3!s5$Ci2D!s5$2!s5$Di2E!s5$1!s5$Ei2F!s5$0!s5$Fi2G4cstr!s4$Gi2H6heq_G!sD%Hi2I!s6$RZ!s6$Ii2J7heq_us!w6%Ji2K8!s7$to!s8%Ki2L!s8$argc!s8$Li2M!s8$env!s8%Mi2N!s}$L!t5%Ni2O!s6%!tr%Oi2P5!tU$!s5$Pi2Q9heq_CHEAD!s9$Qi2R!sz$LSTR!s8$Ri2S!sZ$W!s5$Si2T!sG$STR!t3%Ti2U!s8$VTOP!s8$UO4i2V1H!s3$V!xa$=f3Q1?!xI$@Q1Ag02BdS35!s7%O2dO3O3g00UVS36Q1=Q1B!s+$!#Kz$C!yQ,8Q1GQ1H!yf%JQ1K!#Lq'2S37!yj$120i2W1r!zK$W!sj'>!ym%Q1BO3!su&EQ18Q37!#;3%0f4!zf$!y>%V!s:%!sd'Qg02CGS38O3Q36Q1L!s<$Lg02CgS39Q1Of3O1Q1wO2g00PSS3:!tg'!#NX0!sa$!u>%I!u7%!#Lx$i2X1e!tB$Xg02DGf3O1g02F;S3;!t++u!s%|wO1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2Q!v{%4!v{&!w=$!#T<&!sA%5!sA&!#T>0!sB%7!sB0!yU-8O2S3Z!yX'DQ1Lf1Q!wz;!wf%Y2H!#O{$Y!#SS'!t3%6!t3&S3[!yo%!#A]%T!sL+f1f0O2S3\!{-+2S!#RO$S3]!#<i%3^!s>&1f0O3S3_!sd,2f!{D$`!sd$S3a!#S\%3a!sX&3f2O3S3b!#S$'F!sl%2f1!#R~8Z1m!z%$Z!#Rl$!u#&3^!uU$Z!#RX$f0Q1Of8!uR$!tx%c!t=%!s=,O3S3d!{u$8p,2sp!v}$!w'-:!w?%i2[1b!t8$[g01kKS3eQ1=g00_fS3f!}M$fQ1Of9O1!}}%g!~Y'=f0!#3;%2NQ1AO3S3hO3!~6&36!t[$w!s+$0Q1=Q!ss'!#F@$S3iQ!sU+3Q1YQ!#Tz%!sN+!{]$O2S3jQ3h!#K[,<Q3hO2O2O4!#4o&!tk$f0O6f9g02G6S3k!t}$6!tu&9!tu/Q!#5,$2N!#5,%!v@$=!t1$!#5$,38O3S3lQ!~=%1O1Q!{U$!w%+2!w%&!vp03O2!#VU$!#5>$Yi2\3Hlt!s3$\!#5Q$!#5L53h!#5L$!#4l$;Q1OQ3hO1S3m!tB/3m!t>&E!x>'!#5o%Y!s+$\!#5{%:f0f7f6f1O9!v<'!|S$3:O2g02HnO!#<H$Y!#6E,Y!{2'[Q!#6@'8!wM$7Q1@O2S3n!yR,3Zf0!w|&[!|Y4\!sg$g014^S3oQ3]!#aV'3pQ3oQ3_O!}S+`!w&&q!|>'q!sH$b!sY'g02Jb!|7?!tR$!#N<%!|2'p!w+$5!s+$4Q3c!sy$dO1Q!{;$Q!zz,!wy'!~W$rQ3n!zw/!yI%=Q3l!s:%f6Q3gQ!yk0!x'+g!x'-1Of:O1!v4'!sL/i!xQ0f!yd&3o!xK%f2!xJ$!v:&!ti&!|>,3O1O2O2!ts&1!x'$!yh,f0!t91!|L+v!|L%s!yt2v!tJ1Q1v!tK'3e!sm$R!s+$Dp-0f0g013=g01P]S3tn0112[!#6u&!#;T$!|_$8f2O6Q3tg02KFS3u!u='?!yX%g02Ke!yc'O3S3vQ3vO3f0O2!#?i,!um+s!ua&d!{E5!vv4!uc+uf0!#4N$!ud,S3w!ug$u!}u+S3x!un-u!}{+O1S3y!yV$wQ3xQ3y!wN8Q1u!wQ$!wS@3!tn;!wV%!wX$z!wX2!sB%!w]3!s<&!y/'!#AD$vO2S3{!tm1z!vNX!vQ+S3|!vV3}!te'!vY$O1S3~!v^%40!to1!va$O1S4!vf+42!vf$}Q40Q42!vf;!vi+S43!vnPj!vY2w!tf&4!tf-w!#;B$45O1S46Q!zM,!tT%j!t;&Q!#fI%!#e_$!#d\$!#cm$!#c#${Q1zQ!#`e$!#_y$!#_A$!#^a$!#^2$!#]j$2IQ2HQ2UQ2PQ2JQ46!tZ&1UQ2NQ2NO3S47O1S48g02LXS49Q45Q47Q2QQ!#ZN%0Q2SO1!v:$!#\f%2SQ2Sg02MA!sq&1f!#i|$!#<,$3Q3_g02M^!#5w$!#4k%!#5c%S4:!#Zv%2T!s/+O<O3f>O4Q48!tt$4Q2k!s@$MQ16O1S4;O2S4<!tc,3;Q1fQ2kg02NAS4=!sy,3YQ4;!#=#%!s]%>O<f@O4Q4<Q2WQ2YQ!#[Q-[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ2jQ!#Xj&Q2mQ2np-0!#W3&!#W1&Q!#Vh%Q!#Va%Q2u!#T>6g01EAS4?!#TZ7!#Tq9!#V?&G4S4@Q!#^Q&4AQ2~Q4AO4!#U7$6Q!#U`%g01Q]S4B!sr7f2O6O8Q33Q3!#@6$!#<f$!#L,$8i2]4__p!#TN$]p-0Q47Q3t!#;@$f1!#T%,]f0Q3tf>!#6&%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#PK$E!s+$F!s+$Gi2^4Hlt!#P2$^i2_2H!s2%_!s+$!#P'$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#Ph$Q!s+$!#QO$S!s+$T!s+$U!#@:6!#4K>3|O1S4C!#4G14D!#4G%3~O1S4E!~[&F!#4C/41O1S4G!#4?'HQ2SQ4DQ4FQ4H!#4?;4!sR$I!#8'W3<O1O2S4J!#4K03<!#7y13<!#<X'!#7i04J!#7iX4CO1S4K!vD3L!vD&4EO1S4M!vD&N!vD1GO1S4O!vD+P!vD$LQ4NQ4P!vD=IO1S4Q!vDY=!vD%R!vD2=!vD3=!vD;R!vDZKO1S4S!vD3T!vD'MO1S4U!vD&V!vD1OO1S4W!vD+X!vD$TQ4VQ4X!vD=QO1S4Y!vDY>!vD%Z!vD2>!vD3>!vD;Z!vDZSO1S4[!vD3\!vD'UO1S4]!vD&^!vD1WO1S4_!vD+`!vD$\Q4^Q4`!vD=YO1S4a!vDY?!vD%b!vD2?!vD3?!vD;b!vDZ[O1S4c!vD3d!vD']O1S4e!vD&f!vD1_O1S4g!vD+h!vD$dQ4fQ4h!vD=aO1S4i!vDY!#_^$4!#Ak13@!vD3@!vD;j!vDZcO1S4k!vD3l!vD'eO1S4!#R<$S4n!vD1gO1S4o!vD+p!vD$lQ4nQ4p!vD=iO1S4q!vDYA!vD%r!vD2A!vD3A!vD;r!vDZkO1S4s!vD3t!vD'mO1S4u!vD&v!vD1oO1S4w!vD+x!vD$tQ4vQ4x!vD=qO1S4y!vDYB!vD%!#L&13B!vD3B!vD;!#KmY4sO1S4{!vD3|!vD'uO1S4}!vD&~!vD1wO1S50!vD'51!vD$|Q4~Q51!vD=yO1S52!vDYC!vD$53!vD2C!vD3C!vD:53!vDZ{O1S54!vD255!vD'}O1S56!vD%57!vD050O1S58!vD+9Q2SQ55Q57Q59!vD<52O1S5:!vDYD!vD%;!vD2D!vD3D!vD;;!vDY54O1S5<!vD3=!vD&56O1S5!#<X$S5?!vD18O1S5!#6#&S5A!vD$=Q5?Q5A!vD=:O1S5B!vDYE!vD%C!vD2E!vD3E!vD;C!vDZ<O1S5D!vD3E!vD'>O1S5F!vD&G!vD1@O1S5H!vD+I!vD$EQ5GQ5I!vD=BO1S5J!vDYF!vD%K!vD2F!vD3F!vD;K!vDZDO1S5L!vD3M!vD'FO1S5N!vD&O!vD1HO1S5P!vD+Q!vD$MQ5OQ5Q!vD=JO1S5R!vDYG!vD%S!vD2G!vD3G!vD;S!vDZLO1S5T!vD3U!vD'NO1S5V!vD&W!vD1PO1S5X!vD+Y!vD$UQ5WQ5Y!vD=RO1S5Z!vDYH!vD%[!vD2H!vD3H!vD;[!vDZTO1S5\!vD3]!vD'VO1S5^!vD&_!vD1XO1S5`!vD+a!vD$]Q5_Q5a!vD=ZO1S5b!vDYI!vD%c!vD2I!vD3I!vD;c!vDZ\O1S5d!vD3e!vD'^O1S5f!vD&g!vD1`O1S5h!vD+i!vD$eQ5gQ5i!vD=bO1S5j!vDYJ!vD%k!vD2J!vD3J!vD;k!vDZdO1S5l!vD3m!vD'fO1S5n!vD&o!vD1hO1S5p!vD+q!vD$mQ5oQ5q!vD=jO1S5r!vDYK!vD%!#nb13K!vD3K!vD;!#mCXQ5lO1S5t!vD3u!vD'nO1S5!#p8$S5w!vD1pO1S5x!vD+y!vD$uQ5wQ5!#mO;Q5rO1S5z!vDYL!vD%{!vD2L!vD3L!vD;{!vDZtO1S5!#m525!#m5&5vO1S5!#m1%6!#m105xO1S6!#m,'62!vD$}Q60Q6!#m,<5zO1S63!vDYM!vD$64!vD2M!vD3M!vD:64!vDZ|O1S65!vD266!vD'~O1S67!vD&8!vD061O1S69!vD+:Q2SQ66Q68Q6:!vD<6!sR$;!vDYN!vD%<!vD2N!vD3N!vD;<!vDY65O1S6=!vD3>!vD&67O1S6!#Z^$S6@!vD19O1S6!#T,&S6B!vD$>Q6@Q6B!vD=;O1S6C!vDYO!vD%D!vD2O!vD3O!vD;D!vDZ=O1S6E!vD3F!vD'?O1S6!#C<$S6H!vD1AO1S6!#<c&S6J!vD$FQ6HQ6J!vD=CO1S6K!vDYP!vD%L!vD2P!vD3P!vD;L!vDZEO1S6M!vD3N!vD'GO1S6!wr%S6P!vD1IO1S6Q!vD+R!vD$NQ6PQ6R!vD=KO1S6S!vDYQ!vD%T!vD2Q!vD3Q!vD;T!vDZMO1S6U!vD3V!vD'OO1S6W!vD&X!vD1QO1S6Y!vD+Z!vD$VQ6XQ6Z!vD=SO1S6[!vDYR!vD%\!vD2R!vD3R!vD;\!vDZUO1S6]!vD3^!vD'WO1S6_!vD&`!vD1YO1S6a!vD+b!vD$^Q6`Q6b!vD=[O1S6c!vDY!zA$S6d!vD2S!vD3S!vD;d!vDZ]O1S6e!vD3f!vD'_O1S6g!vD&h!vD1aO1S6i!vD+j!vD$fQ6hQ6j!vD=cO1S6k!vDYT!vD%l!vD2T!vD3T!vD;l!vDZeO1S6m!vD3n!vD'gO1S6o!vD&p!vD1iO1S6q!vD+r!vD$nQ6pQ6r!vD=kO1S6s!vDY!~x$S6t!vD2U!vD3U!vD;t!vDZmO1S6u!vD3v!vD'oO1S6!$1O%6!$6o/Q6qO1S6y!vD+z!vD$vQ6xQ6z!vD=sO1S6{!vDYV!vD%|!vD2V!vD3V!vD;|!vDZuO1S6}!vD3~!vD'wO1S70!vD%71!vD1yO1S7!$>R&S73!vD$~Q71Q73!vD={O1S74!vDYW!vD$75!vD2W!vD3W!vD:75!vDZ}O1S76!vD277!vD&70O1S78!vD&9!vD072O1S7:!vD+;Q2SQ77Q79Q7;!vD<74O1S7<!vDYX!vD%=!vD2X!vD3X!vD;=!vDY!v?$!vA0!v>'8O!$>v57:!$>v+!$;D2!s|/<!$@[/!$;Vz!th/!s%~ufAO1O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\!wW$S7]O!~J'1UQ1b!s%~1bQ1ffAO1Q2M!$ii%!s0~!s0~!s0~!s0JN!#3h$^Q49Q7]!x''UQ1bf0!sN,!}~$4S7_Q!s%~_!xC&O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80!vS$!$F`?4:Q7\Q80Q2RQ!$zX/u!sL$fQ7_g02NcS81Q7[Q7~!sO>Q81Q7ZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJCDQ7g!sJCCQ7f!sJCBQ7e!sJCAQ7d!sJC@Q7c!sJC?Q7b!sJC>Q7a!sJB!#>T$Q7`!sNAfA!#;q&!%04'AO1O2O<!s$a!$T'47^Q2J!#CC%!s%~ufBO1O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8!#b?%2k!#@`T!s%SffB!#A8~!#A8~!#A8~!#A8Q4;O2S8Q!$[c4Q4=Q8PQ!#@UU!s%P!x5%O1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1!#48A8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:hB8EQ8!#:hB8DQ8!#:hB8CQ8!#:hB8BQ8!#:hB8AQ8!#:hB8@Q8!#:hB8?Q8!#:dAQ8>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJC8Q8Y!sJC7Q8X!sJC6Q8W!sJC5Q8V!sJC4Q8U!sJC3Q8T!sJC2Q8S!sJB!#=a$Q8R!sNAfB!#;1&!#@P'!$EL$<!s$a!$lZ%!$lO'8Q!$lOPVfIO!%ID%Q1ffI!#9N$!$leH1U!$lh4q!s<$!s+%!$lt$f1!s6ErQ1Uf1O2O4O4O4f!$mX'O4!$mZA!$m>?Q!$m9$1@O2g01L4!%DO,;!s%'4O1!s$&2S8q!$mW%!$mU&!tCWg01IcS8rQ1UQ!s+~!s+~!s+$q!v[&!#?I'S8sO3Q!s'~!s'bS8tg01Ji!u-&4;O2!x<J!$t0UQ8t!$sx9Q!$ss93O6O8O8!$sw<pB0129!s+$]!|k'XQ1@f0O!#HW~!#HW&f!#HR~!#HR~!#HR~!#HRT!#g^~!#g^+f!v'~!v'j!s0~!s0iNO3!$}f+4!$}f'!s+/!%Ru&!$}x$Q1ffQO1f7f>f?O!%Qf$;i2`7__sat1!$}2$`i2a2z!%=0$ai2b2H!s2%bi2c5cstr!%Rs$!%P<$!$~QS!s+$^!s+$!$~C~!$~C/!s+$3f0O1n0112301020111123!%re&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%i%$212!s+%0f9!%Np'!s7$!%RP%Q37g01WHQ1K!%KV$6!t8%!sz$!%LK$101f0O1!s\-[!s+$\Q1NQ1L!%`~'!&1V,g02OG!s?&!t@%0120!sz&1!sz2!#>J$[!$1O%3r!%TQ$g02Q<Q1Pf0O2O2O3!%bM$Wg02Rf!t{$PQ1HO3ei2d2_H!sC$!&+o$!&68%O2O1o").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+W:p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g02TWp,4segsp,1Ap,2php,3IMGO4g00<>S10Q10g001^S11g00:5S12g02VAS13p,1AO1O2S14Q11Q!s7'g02WmS15!sE,6O2S17Q10!sM$!s?&g006RS18g002:S19g002XS1:g003bS1;O1O1S1<Q19Q1:!s%1!sB&=O1S1>O1S1?O1S1@O1S1AO2S1BO2S1C!u0%8]S1Dg0097S1Eg009US1F!tz+!t+7!s%%!st$GO1!s$,S1HO1S1IO2S1JQ12O3S1KQ1DQ1EQ1F!uN+Q!sH%L!sH&MO2S1NO2S1OO2!uy$7Q1O!v&%g02YYS1Pg02[>p,1Ag00>Gp,3cs0O3S1Q!vD%5S1Rg02]0S1Sg01^OS1T!t=-!wN-UO1Q1Sg02^^!s7%VO2!w:$Vg02`LO2S1WO2S1Xf!tV/CQ1NQ!s:%!s1%0Q1KQ1M!s:&KQ1Mg02b4!yA;!xG'2g02c`S1Y!t_'!s<$!s4&Q18Q!x<$g003=S1ZQ!s%,!xA,[O1S1\O1S1]O1S1^O1S1_O2S1`O2O2g000!t9%!w|;!s%kZ!s%O!u2&aO1S1bO1S1cO1S1d!yR1e!s5/!s$_S1fp,3usp!v-$4G!v-$R!s9%!v7:!tr,gO1S1hO1S1iO1S1j!sy'kO2Q1`!sx$UVS1lg00hNS1mg02eP!{G$EO2S1nO1S1og017QS1pQ1ng02f0S1q!sI%g02fPS1r!zR,1S1sg02hDS1tQ1R!}--UO2S1uO1O4Q!sp$Q!sk'Q1r!sP$Y!#3,'CES1v!}i1!~T$wO2S1xO2S1yO1S1zQ!t2&!z0+vQ1uQ1wO2O2!t7;Tp,3pdu!yhI!~^${O1S1|!w^7}O1S1~O2S20O1S21!t^&20Q1Tg02j6S22!t=%O2O2S23O1S24!uwCQ1v!si$wO2S25O2S26O1S27!ud623!ud+S28O4g00hnS29Q1nO1O3!s$%S2:Q1o!}j'Pf0O1Q!#3-$WO2i201lpB0120g00`iS2;!t`$T!yv'F!s/'IO2S2<O2S2=O2!#5\$!vi&2=O3S2>eS2?Q2>Q!sh$g02>bg020bg00MbS2@g00NLS2AQ1GO1S2Bp,5mbaseO2S2CQ1TQ2@Q2Bp,2spO2S2Dg02?bO2S2EO2S2FO1S2G!tG,4VTOPQ2GO3S2HeS2IQ2H!tH%!vB$!|,&p,5CHEADO2p,1WO2S2J!si-STR0Q2JO3S2KeS2LQ2K!u3'0aCS2Mg00acp,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S2NO1S2O!t2,1WQ2OO3S2PeS2QQ2P!tr&!t&$be!sp;3S2RO1S2S!t|-LSTRQ2SO3S2TeS2UQ2T!ss/cm!tw+!sz/O3S2VO1S2W!sq,!v2%Q2WO3S2XeS2YQ2X!sr/e1S2Zg00eT!ss22S2[g00fTS2\Q2\g00g3S2]!{t$2^O2S2_O1S2`!uw-GQ2`O3S2aeS2bQ2a!t6/gRS2cg00V4Q2A!~B$O1S2dg00h2S2eQ1mQ2dO1S2fQ2\Q2]O1!t^&Q29!s@&gO4O2S2hO1S2i!tE,2L1Q2iO3S2jeS2kQ2j!tF+Q2cQ2dQ2eQ2fQ2]!sx+!sp&lO1S2m!sp/0Q2mO3S2neS2oQ2n!sp1f!v:-pO1S2q!wz-envcQ2qO3S2reS2sQ2r!sd5argvO2S2tO1S2u!sd-argcQ2uO3S2veS2wQ2v!sd'!|9%3to!tF$x!s[-utopQ2xO3S2yeS2zQ2y!s['D!}n-uspQ2DO3S2{eS2|Q2{!{a+iNS2}!yc&!#=k$!v$&RZQ!s?/3S2~eS30Q2~g00k:Q2a!xd-1F!uZ$[O1S31Q1<O2S32O3S33g00ka!#5P&DQ1EO1Q1Ef0i211xpB0121!s>-!tb%lF!s9%f1f0O3O1i221y!sR$2!sX%p,1G!z+%;!tP&O2Q2`!t#$!sz&32O1g00ldg00mIS34!tR'!wT%M!sR/!s]/4!wy+f0O1O!t?&Q2_Q32g00mhQ34!s%&!sw,Z!sz&2MQ1Fg00nNQ2[Q31!sr&31O2Q2^Q1<!#4c&<O2OBO<O<f7O4S35Q!vG$o1S36Q!{E$37!#BR$Q2iO2S38g00oVS39p,3apcO1!#Bp&10!s9+O2S3:Q36Q2NO1S3;!sg'OO2S3<!s?$lO1S3=!s?'mO2S3>!s?$RO1S3?!s?'SO2S3@!s?$VO1S3A!s?'WO2S3B!s?$tO1S3C!s?'uO2S3D!s?$pO1S3E!s?'qO2S3F!s?$!y3$!#@^$2!v1$S3Hg021?Q2CQ2EO2S3Ig021aQ10g012aS3J!sA'!x~%Q2FQ2CO3O!#H8$1Q2EQ2C!sD0EO3O2O2S3KQ2F!yd$129S3LQ1<Q1_O2S3MQ3JQ12!zc&N!t^&1_O2!s?'`O2pB1000!s+%S3O!sK'!sY$Pg013=S3Qg013YS3R!t&%f1O3pB0000i232Ha!yO$3S3SQ3PQ3Q!si'!t'/!sF$TQ!tl&AO2S3UQ!ta,A!ta,B!ta3V!s|&!tL&A!tL,!tF'W!tF1B!tF3Xg010WS3Y!#>1-3Z!sV%!#EY&!sd'!sB$[!xC'!u}$\!t_1]Q3Y!#M;13^!se'!#P;+3_Q!sn+1LO2S3`!sn1aQ3YQ31Q1<f8O3S3bQ3P!yJ'!xG$c!sP'd!t@$3!t@0eQ14!t/-JO2S3f!t/1g!}k'9g0181S3hO1Q1mQ3hO1g01@[S3i!yO%AWS3jQ1Ef!tF$kf1g01A9S3lQ1EO1O4S3mg01B5S3n!s8$g01EeS3og01C7S3p!s;'CbS3qg01DAS3rQ3rg01DaS3sg01FIS3t!t<%I@S3u!tj$;O2S3vg01GWS3wg01IcS3xQ1EQ!sG&!#Mg%2S3yg01^lS3z!sD$vQ3yO3S3{O3O4g01H>S3|O7g01M>Q!t^&Q3sO2S3}g01M`f0f2Q2;g01NRS3~g01O2S40!|`%!s6%Rf0f2O2Q40O3dg01P>!tQ$2f1O3O4S41i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!ze$7i284__x!#6d$8Q!#8u,f0Q1Rf1Q1Tf0f!te$2O2O3!z|$7!s+$8f0!xm-!yy+i297__arith!t@$9i2:6__sat9!s6$:i2;7!s6$10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A!s7&6!s7$Ai2B2z8!s2$Bi2C2H!s2%Ci2D5cstr7!s5$Di2E!s5$!s\%Ei2F!s5$!s|%Fi2G!s5$!tD%Gi2H!s5$!td%Hi2I!s5$!u+%Ii2J!s5$!uL%Ji2K!s5$!ul%Ki2L4cstr!s4$Li2M6heq_G!sD%Mi2N!s6$RZ!s6$Ni2O7heq_us!xE%Oi2P8!s7$to!s8%Pi2Q!s8$argc!s8$Qi2R!s8$env!s8%Ri2S!s}$L!t5%Si2T!s6%!tr%Ti2U5!tU$!s5$Ui2V9heq_CHEAD!s9$Vi2W!sz$LSTR!s8$Wi2X!sZ$W!s5$Xi2Y!sG$STR!t3%Yi2Z!s8$VTOP!s8$Zi2[!uD$pdu!s7$[!#98%!#4n+uO3g01kKS43!s?1E!#Mq&RQ1TQ1t!#Mw$sO2!s8+!#Nu1f0!#Nt+44Q1z!sQ+24Q21!s4,8Q27O2Q12O!s$&!#Nv-\1z!|2$\Q!#N5%!#Lq$!#L4$!#K1$!#JB$!#IT$!#HJ$!#G0$!#FD$!#Ed$!#E+$!#DU$|Q2{Q30Q2~Q35Q33Q37Q38Q!#?J,3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ3IQ!#<c&Q3MQ3OQ3SQ3TQ3UQ3VQ3WQ3XQ3ZQ3]Q3^Q3aQ3bQ3dQ3eQ!#78,Q!#73-Q3mQ!#6X%Q3o!#4n+qQ3r!s%$sQ3t!t<$!#5T%g01G4S45!su$~O2S46O3S47Q3wQ!#6>%!sP%yQ46O3Q!#5~$Q3|O7Q3}Q4!zB%!|i%!|~%6!#4T$!#4L4Q1Tf0!t3$!x+%f1!s3%!#4S6!#S>&2O!}N%!#45%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!{q%E!s+$F!s+$!|>%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!{t%Q!s+$!|[%S!s+$T!s+$U!s+$V!s+$!|j&!s+$Y!s+$!~v%!|G+TQ22!w;&8Q23O3Q!|G%48!|A5!#7S+1S49!|K$S4:!|N;!}2-wO2S4;O2S4<O1!|X$S4=!}@1!|_-44!|_=!|Z~!|Z~!|ZCYQ2=Q1I!#C='2=O2!#AD,F!sE'!#D{0!}:%g014=S4>!#D<-4?g014^S4@!xU'I!#im$4AO1S4B!#Pn/1Rg00`LS4C!sM$v!so0DO!#De$!|&$000S4Eg0157S4!#\`/4G!#Fo&!s4$HQ10Q3\Q3JQ2<!u00S4Ig015^S4J!sf0K!sf$!tt$2S4L!sf$!s7$2<!v4%2<!x~&!sn'Mg016ES4N!sn0OQ4A!uj&4D!uj$!sV'Pg016kS4Q!sV0R!sV,2<!#Gc%!sY+S!sj$E!tJ$EQ4>!#_V'f0O!ua%Q!vj'!sA,1O2S4TQ1RQ!vo'Q4T!uz&Q1F!s3,!t6'Q4!s;+Q!vX%!xe+!s{+!v4$U!u&&V!#J}$4V!vx0Q4JQ!sI&Q!v_/!sm/3O2S4W!sm&X!vw%4X!vw0Q4NQ!sI&!v9,1v!sj,4O2S4Y!sG%!v~,Q4QQ!s<'!s],!tI-5O2S4Z!sG&Z!s]+1vQ!s<'!sW26!w%'!wA&!#JN/4[!w@-!s@+!w9-!sU2\O!#Js$!xJ,]Q4F!sL3^!wF&3f!vZ$J!v~0S4_Q4J!sY3`!w21J!}y&J!zk2aQ4N!sa3b!zi-\!zi0cQ4Q!sT3d!vu-!tT,!sZ,e!sk$!sC%!vO$!#Zm&4fQ!~e,<!~e&gO!#Z[%!sM$!vV%<Q1v!s\,hO!#Nv$!t0,iQ4F!sF,jQ3N!uo$cQ3JQ3!#Sj$!ug,kQ4J!sS,l!v>$!}x%!vL'<!t,$Q11!sc$!vL0mQ4N!sc,nQ4g!vF'h!vF0oQ4Q!sN,p!sN,32Q3!v:-q!s_$!s=$!yc&!#RM/4r!yc-5!yc7!sU1sO!#Ra$!t/,t!yc$!sL1u!yc'`!ue$L!yc2v!yc$!sY1w!yc1L!yc&L!v=2x!yc$!sa1y!yc-s!vC0z!yc$!sT1{!yc-L!#=l+!sZ+|!sk$!sC%Ep,3Mr0!#cM%1g022;!#fT$4}p,4hid!sB+Q3~p-0!s_$!s%;pQ3hg018]S4~g019IS50!#SM$:[S51!s1%;D!s-&eS52!#S9&53g01:2S54Q1EQ2\!s%7^O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O2S5<O3Q!tF$Q!st%59O2S5=!s4&2]O2S5>O3O3Q4~!sO0!t6%5;O1S5?O1S5@O2S5A!ss1?O2S5BQ!uD$Q53!s=':O2S5CO3S5DO3O3g01=US5E!t-4]!ue%FQ5>!sL$>AS5GO2S5HO2O2S5I!vd%!ti-!t7+=O3S5J!s_$!sE-<!s/'C!tY'7O2S5K!uW$!s|'L!s|&!s/,I!#IN&!#tP&!#IV+iQ1E!s+1jQ1Ef4O2S5Mf9Q!#Y`'f2!sM1!s>%f9!s]0!t\$N!s]/O4!sI,!sY8!wv$O!sY1S5P!s`$1!th65O2S5Q!sV/S5Rf3!tk86!s`08O2S5S!tk5!s4,O4Q!#\6+BSS5T!#La7!s=9g01EAS5U!#M<8!#MS>!#ME%IO2S5VQ3w!s7'!x<$W!#M5%O6S5Xg01H^S5YQ3r!#NPC!#]>$ZQ1=O1S5ZO2S5[!#NE'g01JFS5\Q1EQ5V!#]k,!zq$O3!s8'\O2S5]!#Nb'O8Q!tK'!v:P!tyA5Wg01JiS5^Q5V!t8&S5_!t9'g01KPS5`!t#ZL4S5a!v,-!#42%b!t7+c!skBbQ!tg/!u{^5XQ!x%I{!#S5+!wi3!$1E'[O1S5dO1S5e!uG%fO3Q5b!wqe!w?,Q!w:9g01Q]S5g!sB7f;O6S5h!uVBy!vp~!vp9v!vp=:Q!v`%O3Q3y!{P~!{P%Q5aQ3{!#XA&!t1B!srF!|?-i!su,cO8!u7~Q3v!u7J!tb-!s}Gy!uB+j!u7G!#6SFfO2S5k!u'P!txA]Q3wQ!#7<'!uwD`!w&\!z\%>O2S5l!#^a'!s^@l!y#$[!|e+!}~B!tkYk!{$1!#4wB!w?/!u7Db!vz0O7O8!s$5!#a]Fi2]4__x3!s4$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__x!sd%`i2a4__x!sl%ai2b4__x8!s4$bi2c4__x9!s4$ci2d4__p!#pQ$d!#GQA4Ag01P]S5m!#Hd%5n!#I%$f5!#Kc'!#A>$of6!#VL-!#VA+f4O2Q3Jf4!#KB/Q!so'Q1Tf3!#C;$p!sy,:O2f5!sv3f=Q3Jf5!sn9!t_/;O2S5q!t_/S5r!#Ww&Tf5!s@$!#]r+!u7%s!sP't!t$&!sB%6O2Q!s90ff7O!#~r%f=Q12O3!ua,<O2S5uQ11f<f=!#Yb$0!sD'fQ1Tf:!tj%v!#Mk$5vf:!sL%!st$!#Rv%5w!#_H0!s+V!#gf'!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$df!u@'OO2S5xf4fIfPf3!$J/4fHfO!#Xr%9fMfNfTfUfWfZf|f~p+01HO!#h5$9i2e!#N]$B212ei2f3M!#sJ%fi2g2!#t'%gi2h2q!s2%hi2i3H2!#tq$ii2j3H!|8&ji2k3H!|K&ki2l3H2!sZ%li2m3H2!#jA$mi2n2!#tu%ni2o2q!s2%oi2p3H2!}8%pi2q3H2!tY%qi2r3H1!#jz$ri2s3H1!#v_$si2t3H1!#v]$ti2u2!#ug%ui2v2q!s2%vi2w3H!#wQ%wi2x3H!#wo%xi2y3H!#x5%yi2z3H!#xS%zi2{3H!#xq%{i2|2!v5&|i2}2q!s2%}i2~3H!#yO%~i303H!#ym$30i312H!u#$31i322H!tq$32i332H!tX$33i341r!s1$4i351q!s1$5i362H!tm$36i372H!tl$37i382H!tk$38i392H!tj$39i3:2H!tQ$3!#n5$!#n;Mi3!#{t&!tm%!s[%!#nL~!#nL_!}c,!$Gq&Q11!s1%!#em%2S5y!}g'!$F/$pdu!#Lo%z!}v$O2S5{eQ5{!sH$!sN&f0!sJ$!~?&|!#mQ~!#mQ~!#mQ$YfO!uD%5x!#m6-fQ!#7@/!s+%g011HS5}fP!uw&1Q12fPO2S5~!sc-vfR!sc6!#nd0!$1O&:O3S60!#nq$!wF/6!$:5%!x%+!t,+5zO2S6!t%0S63!#y4%4>f!#i:$!#_f'fW!#__-f!#hV$O!uY$!s2'!#jU,!s:&!#jT1fX!tc&!#;D$Q6!#;E14J!sH&!#jE1f!#i5$S65!vK%65!#j72f!#iW3vfZ!yt,!sN'Q!s;'!#j#,f[!s9$f[!#ip,!s:&!sG&\!s3+4[Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ!#fe3!wL06Q!#r9,!s=$!vj,!sO07O!w`%!#=:'68Q4!|`069!vt&6!vb$5z!vb0S6:Q4J!sV0;!vl05z!#<U%z!#cB06<Q4N!s^0=!vD,67!#c?-6>Q4Q!sQ0?!sQ,5z!z%&!sT+@!se$E!t@$EQ4fQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ!#g42rQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q!#d50Q4?Q4EQ4GQ4IQ4KQ4MQ4OQ4PQ4RQ!#s00!#d_0Q!#dU9!#dXFQ!#aU+J!#`{3!#`Y$8O2S6AO3S6BQ5>O3S6CO3Q5GO2!si4=!s/&6A!sP&D!sP'!#`w,!#`s>!#_q'5N!#`i-!s=&3Q5S!#_g/5R!#`D16O2S6Ef4Q!#`8$O!#^w'!#Toz!#L|$aO2S6F!#Tz<^O2O3Q5[!#XTe!tgKy!t\7vO3S6G!#_=,aO1S6HO2S6I!tjN!tH@6I!#MD/S6J!#QCY!#Om]!uV%hO2S6K!tV+LQ5hO7Q!#[g9<O6S6M!#T4b!tM$5]!tB+N!sua[!#U'~!#U'4gO2S6O!#SIG6OQ5aQ6F!#U'4!t=A!zI$3vQ5VO3!z`$!#YR&!#SL$S6P!#SWN!#SO$!#SG$!#S?$!#S7$!#S/$!#S#$!#Rw$!#Ro$i3<4__p2pB013<!#5yD!#Q6'4Q1RQ5o!#Qm/!sC+3!#QS+2O2f9!sJ-!sG%9!#DI$6Q!#E[-f9O2S6Rf<O2f=O2Q6RQ!sG&1Q12f8O2S6SQ11f8!sx$!#Em&4Cf7!#>#$8!t4'!s+J!#PF[pB113<f!uD'H!uD&TQ5yf;fV!#Gi-f:!#P\4p+01DfWf@f\p+01Cp+01Ep+01Ip+01Kp+01TO!#JT$!#Nb$e!s+$fi3=2!$Ed$3=i3>2q!s2%>i3?3H3!#Kz$?i3@3H3!#MM$@i3A3H!sk%3Ai3B3H28!s3$Bi3C3H2!#Km$!#Ka$g!s+$!$I>$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$Ef$q!s+$!$F]$s!s+$!$KH$!$Cx$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!u9&!uL%!#NZ$!#Nl$!uk%!#O8%!s+$!u<%!uO%!ub%!#NxS!s\$;i3D!#N~%!ss%Di3E!s7&!s~%!#Nw$!$>]~!$>]erf1O1f1O3S6Uei3F2Hz!~=$F!~Q$!#;A$|Q6U!{n-!s;'!#Ng~!#Ngj5}Q1RfKQ19Q1eO1S6VO2S6!#K]%!#KW$6W!$<z/vQ1RfMQ6VO2!#Gy/!#4A%!#O`=!#O,%!#N{/F!#N{D!#Nn$61Q!#N5,Q1RfV!tR,!$-},RfW!s>$S6X!$/%/6!#MI$O2Q1F!s3,!#NJ,!s;'!$9y3RfX!sx&!#Mv&Z!#NV%Z!u10Q4JQ!sI&!$9v3RfY!sj&!#MI$S6\!#Nb%\!#Nb2Q!sI&!$9s0RfZ!sg&]!wb&!#Nn-Q!s<'!$9p/Rf[!sZ&^!sD%6^!#N{,Q!s<'!sT+\!vo-!#O+O66Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q!#LE~!#LERQ4>p+01A!yI1p+01B!#Pw/!s7%!yC'!s5/!yE-!s=,!yG2p+01C!xS&!$eq%6_!y?3!sK,!yA2p+01D!sd&`!y9&`!y93!sK,!y;/p+01E!y36!s>-!y5-p+01F!s<$!s0$!y/-!s@,!sP,G!s6'!#P%h!s%%!$1{:AO3Q6C!$4&75@O1S6aO2S6b!sB'B!s/'DQ5=!$1_%!$23$!t14AQ!#PA$!#P`%g01<CS6c!s1&lS6dQ!vI'5>!$5y+!th'6b!s:,!$3Z-J!$3#'5G!tF$!#QEI!#QQ5;!#Px%:O2S6eO4f;!$3R,;!sS27!#Q^&O!sM/O4S6f!$4$4!t58;O2O4S6g!t50!#Rf3!t4&Q!t[86Ef4!$2l8!#Q2~!#Q23!#Q&'ZQ1hO1O1O2S6hO3Q!#Q1O!tib!#TS>jO2O3S6i!#TVh!$-+B!#NUM!%2a$\O1S6j!vU%k!#NbHk!$-N~!$-N7!$^I$y!$$t%6V!$-=$!w8'6GQ6k!vzN!#V9r6L!#UT:=O6S6l!#Ut<>O6S6m!#RD,!#Q^+!#Qbti3G5__x10pB013Gi3H!s5$1!s5$H!#R$$!#QxJ!s%%!#Qa'2Q1RQ5qf8!#Q~-r!#}h/;O2S6nQ3Jf;!#;[0!#}k+Rf5!#?p%!#RV&4O2f<!#RV3;!#P8%o!#RV/!t/$pf@O2fAO2Q6pQ6!%8c'2f:O2Q11!#|:$O!#RS,9!t[$f:!#RSQ!#R_e3G!s+$H!#Rk7O!#~c$5yf4fBf]f3!#Rl/A!#Rl8Kf^f9fGfbfcp+01Jp+01Mp+01Qp+01Sp+01\O!#Mu$!#Rp1I2!$qe$3Ii3J2q!s2%Ji3K3H!#P+%Ki3L3H!#P?%Li3M3H!#PR%Mi3N3H!#Pe%Ni3O3H!#Px%O!s+$=!s+$>!s+$?!s+$@!s+$!#P<$B!s+$!#SB~!#SB~!#SBs!s+$D!s+$!#S+~!#S+kt!#S++qe!#R~6q!|5-\Q1l!s\$!$[#'!$k-049!$b=$RQ!$jB,!s+$T!%M7o}!%Fj4O1O1S6r!s?9!sE'sQ52!sd$S6tO2S6u!$mU$6vO1S6wQ21O2S6xQ!$m+:6v!$l~$6yO2S6zO1Q27O2S6{!#I]%O2S6|!uv%!s%&UQ1v!s+$!s]$}O2!u}$|O1S6~!sO,TQ6u!$=P$70Q1vQ7!%H&%71O2Q6~!t#$7!$\`%7!si$6rO1S73O2S74O!$mp&!wb&!$y,8!%$G,O2Q!tu$!sy$!sf,g02kdS75Q1yQ4<!#XR~!#XRo!$q`/76Q3_!#O7&!s7$!%:2&4;!#WO0S78!$oMH!$#g&9O3S79!#Ww+5}!{m-!t9$:Q14Q!t?+1x!t?3;!#XS,!s`1<!$cn,w!#;b$7=O1S7>!s<'!$gO1w!t,$Q!%[}/!sp$?!#|H,7@!$gO0!sG$AQ!$oT%!s4$B!#R^+7?!#RQ$7?!$~z%!sl'C!$gb0!s^$D!sl$!ty$2S7E!#Rf&w!sl%11!sl$!#|l-7F!$gm0!sl$GQ7=!uW'x!#|o-7H!$gm0!sT$I!sT,7?!$gm47J!sk$!sC%!$dY1!sf$KQ!vm,!$dY1w!y5$!%^q0!sZ$!$dY-7M!$dY0!sG$NQ!vb0L!vb&L!vb2O!$da0!sa$PQ!vW0!$da%7!$da17Q!$da0!sa$R!v%,4;!vW0S!$da0!sT$T!vW-!$da57U!sk$!sC%!#\'~!#\'~!#\'=!#XGK!#XMcBO3S7V!#Vf6!$%p15O2S7W!#Vz+!$%^&6c!s+$!#Wr$!x&$X!$%f$7Y!#XW+!s|,!s/%J!#Ya/56O2S7Z!#Yu0^O2S7[!t,&7XQ5FO3S7\!tO'!#XO7!#XMC6gf5!#X1=8!sM'e!#X10!#X-,6E!sA1!#W]+!$'^'!sO&f!#WP~!#WP55l!#QS,i!#Sv%5dO2S7!$aS~!$aS$Q5^!$T|&!xr$^!#~t&7!#V:C6l!#UPF!sx+!#UP^!$fvU7^!$RN06S7`!wVU!#Z=$7^Q5bO3S7a!#V9P!s=:7!#Z5f5f!#Yu&6m!tZ_`!#]JZ7^!%Gt$7bQ5f!v3O!#X|i?O6S7c!#X|<@O6S7d!$-/D!$/Ea7!$]J~!$]J-!$-e'S7e!wrD5aQ!$]o'!$/=J!#^v%!%M;$Q5a!s7,!$ip,S7fO!$[}WpB!$/LN3Gp!#\V3i3P4__p3!s4$Pi3Q4__p4!s4$Q!#<CP5r!#B$$!$ZM$;!#Av/Q7=Q!$\:'7!%%`%f7!#CD'f5O2S7h!#\W/!#Bu$5uf@!sl,!s`'8!s`,6O2S7if=!#]9-!#]%,<O2S7jfBO2fCO2Q7jQ5wQ10Q6nQ11f;!t@$!#|\$Rf9!#]9$Rf9!#]9$!su%!s+V!#\}m!s+$P!s+$Qf0Q6TQ5yQ3Jf]!v~$!#_@%VO2S7kf;fVf]!$1&BfWf^!#Rr'f@f[f\!#]D&Lp+01Pp+01Rp+01[O!#W|$!#]?/pB213I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!#\h~!#\h~!#\h~!#\h~!#\h~!#\h1O3Q11!#[g+4<Q1y!#Xg%{O1S7l!|b$75Q20Q6v!#W-~!#W-k76Q!#VMI!#V@-7:Q!#Uj&!#5y3!$Ln1K!s/&!#IO'7WQ!%1]$!$Lv3!#I-C5M!#Gs-!s23!sO%jQ1Ef3O2!#HE0!#Hn+k!s?1!#H\Y!#<PE7]!#=[J!$vxP!#v?$?O2S7m!#A]'!$Kga!$|c%z!wf$]Q7m!%TY+!s}`!#W|$]!#J2&kO2S7nO3Q5ag01L[S7oQ1!$xN'<O2S7pQ2AQ1^O1O3S7q!tSg!$KG$!wTM!#zyb[O2S7r!t<+!#D}86O6!#B#J47!t'$!%YB$z!vN,6sO2!s1'tO2O3S7sQ46O3S7t!y--!#B2]!$v'41Q12f!$sQ/5O2S7u!#>E-!#@8%1Q5p!#6-$1Rf4Q!&5''!#@,%5O2Q10Q7uf8!s:&Tf5!%Zt$6v!#?hE!#?P<df0Q16!%P#'!#tT+,3pduf6fUf\f]fhO!#:E$!%[fW!#:Q~!#:Qv!#m0'6vQ20O2Q!#:I,6Q6z!#jQ~!#jQn!&6y&7v!#c=%!uC%!%}T'5!#i/2w!#;#M!$C:-!#;#$5}!#pG'7x!t2&6v!t@/6y!t@3y!#jI+!t|+z!#f>+20!#f8+2!{k$F!sN,{!#f2-|Q4!sA-}!#f+0{!#f+%{!#f+1~Q4J!s[+80!#e~0{!#e~%{!#e~081Q4N!s[,2!#eJ+25!#ex-83Q4Q!sN,4!#er,{Q20!sN,5!s_$!s=$!#iE$!vc'86!v#,6v!v#,6y!v#%!sN+7!v#-88Q4!sA-9!v#087!v#%87!v#18:Q4J!s[,;!v#0!s[$11!s[$!v#0<Q4N!s[,=!uW,6y!v#0>Q4Q!sN,?!sN,87Q6v!sN,@!s_$!s=$1EQ7<Q7@Q7AQ7CQ7DQ7FQ7GQ7HQ7IQ!#lp17KQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ!#ii~!#ii~!#iiy!$lAJ!%Mn/C!#i/-!#hnF6A!#FC+!#hJ]!#gA%!$ke&5Nf6!#Ez/!$A3>9Q5O!%L20!%LL1!$C3=!si,S!si=!#i$'5Q!#i$j!$>-o5dO1O2S8A!#B8'h!#dc~Q6M!#^UAh!#h^j!#dcJ7t!#dc+7aQ6h!#gb~!#gbM!%Ku+i!wi%B!wi'6l!v5~!v5'!#G:$6K!%y\%!v@+bQ8B!$qwkK!#M6+5]Q8A!#M6K!#hnS6mO7Q!#hX$!#N8c5]Q!#N,%Q!#MbK!#i7D!u2:7eQ!#j?/!#fY6!$o%xp!$D#$B013P!s+$Qi3R4__p5!s4$Ri3S4__p!t2$3S!#95P!$D5-7O2f:!#ej+BQ10f<Q3Jf:!#?c/!#f+'!#@r%7hf;!#f]36nf?!sW51Tf:!&$v'7i!$Dn5:Q1T!#e}%!%A~$0Q6p!#fd'!#N+$;!#N+,7j!#gs%G!sE+:f;!#fl$:f<!#fl_!#NHB!$pRGp!#ff,!s+$R!s+$S!#O+$!#fu'k!#BK%!&FB%fdO2S8DQ3Jf3!$G+$dfk!$E@0!#fw+efl!#fw+8fifjfpfqp+01Yp+01^p+01ap+01bp+01mO!#N_$!$E=1T2!&8B$3Ti3U2q!s2%Ui3V3H4!#d1$Vi3W3H4!s@%Wi3X3H4!#dW$Xi3Y3H4!#dj$Yi3Z3H4!#d}$Zi3[2!&94$3[i3\2q!s2%\i3]3H4!#eP$]i3^3H4!#ec$^i3_3H!|Q%3_i3`3H4!#f1$`i3a3H!#e`%a!s+$!#h~%i3b3H!#f#%bi3c3H!#f:%c!s+$!#i@4!#i4-!#iL-!#i@3!#i4-!#iL/!#i@4!#i4-!#iL-!#i@4!#i4-!#iL-!#i@4!#i4-!#iL-!#i@4!#i4-!#iL-!#i@3!#Ua`i3d!$s5$!%GO$3di3e!s7&!tV%!yf%!#V'~!#V'd{!#V'&zQ26!#V''g020!&iV%Q1U!$A~/!#i`~!#i`q7vQ7w!#Ue;5}!$EX'8!&Rs&7!#Va/71!#UG18F!$Ak8;O3S8GQ3dQ5}!$G-'8H!sm&1U!#VD/}!s{3I!#W-/7xQ!#VV'!#P&L!#P~L86Q88Q89Q8:Q8;Q8<Q8=Q8>Q8?Q!#Qz2zQ7|Q7}Q7~Q80Q81Q82Q83Q84Q!#UM4!ul+J!$?f,U!#UM,}!#UM$!sN+K!#UM-LQ4!sA-M!#UM0K!#UM%K!#UM1NQ4J!s[,O!#UM0K!#UM%K!#UM1PQ4N!s[,Q!#UM,}!#UM/RQ4Q!sN,S!#UM,KQ1U!sN,T!s_$!s=%!v#$!yj+U!v#,7!#[O,71!v#%!sN+V!v#/WQ4!sA-X!v#1!&2u%8V!v#2YQ4J!s[,Z!v#1!&z#%8V!v#2[Q4N!s[,\!#[#,1!v#0]Q4Q!sN,^!v#-VQ7!#[O,_!s_$!s=$!#WR~!#WR~!#WRs!#WXE!s%_!$C#:!&&^=!s%46aO1S8`O1S8!s0$bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8!$nw$1S8iO1S8jO2S8kO3S8l!$Bg/8eO2!s71dO2Q7V!#Y=%!u$+!s]3iO2S8m!s:1h!sq3gO2S8n!uj4KO3S8oQ7Z!#ZN,!t7<cO2S8p!s:1bO2S8qQ8o!sc4kQ8m!$F=47XQ7W!$vm'!s:,[!s:+7\!s/'Y!t90!wE/8!&~G&8rO1!ua3r!s7+!ug6!sI%fO2!t>+!uH,!sK'8qO!&/m08a!sy+!$GL+!s@%`!sp-!sB+!$yG,!sV,A!s:2!$I?%9Q5Z!#Uj$sQ5B!tG,C!v;-!wd-!s$;!#_L%!s$%!#~nM!#~K$=O2!$Ha'!#^J&D!sB&HO2O4!#~}3@O2fM!#`%>!sL$?O2f:!s~2M!sB&J!s~&6!#_p7B!sL&FO2!$J]5!sj'L!sj%!#`l<!sL$>O2!&0E3!sh'I!tT&5!tT8A!sL&E!tT$!uf1!&038M!t6:K!t6&7!s\8C!sL&G!t6$<!sj:M!ud,O!%Pq~!%Pq,Z!&zu$2S8t!${I<dO!&/J,iO2S8u!%Q%~!%Q%1!&$[?1c!&180bO2S8v!%Ro~!%RoF!vz+ZQ6HO1S8w!tt&!%$cf!#c7D!$&O9OO6!y&H:Q!t~%S8x!#f^~!#f^6!$0M%sQ5kO3S8y!$LQ57]O3Q8x!vf~!vfCP!vfJZQ1:!xn&z!vn%{!vn~!vn9{!$S@6[O3Q8{!v`~!v`CQ!zHM!vX&|!zH~!zH>!#q1+!#=Z%}!$2}$8~!$T'6!sS%]O2S90O3Q8|!#n\~!#n\W!s%%gO1S91O1S92!uL$9!#l8+!wv9RO6!#r;~!#r;5!vs26jO2S94O3Q93!zv~!zvCS!zvL!vx'5!zv~!zv9y!vc<5eO2S96O3Q95!zX~!zXY:Q9!$}?$2S97!tj&S98!wP;T!zP~!zP,!#?b47^Q8AO3Q97!#vVj8}!#vV+8tQ!#B9,!s}`!#xa%FQ5lO3S99!$\,,!#50$!#^:$mQ!|d$!s4,0O3O3!$AJ%7lO2S9:!t_o7rQ6OO3S9;!t_37tQ8~O3Q!t>q5b!yz'=O2S9<O3S9=!v&<!xI$!v&,6!v&$!t_N!#{0P!|-AkQ5aQ8}!#7@AU!$G'$!sC9V!$GH/!vcW!tT&t!wWg8v!$enO!%C+\j!#5xC!&BE0S9>!~mJ!yJ%{!s/&9=!s/';!s/'9Q5!$x#,!y|+!s+/{!#B^$!$K<%~O2S9?!z4+!s+%8y!#Fd$9?O!#;4-!s$Q!$g%|i3f5__x1!%oV$fi3g!s5$!$g,$gi3h!s5$!$g-$hi3i!s5$!$#n$ii3j!s5$!$#o$ji3k!s5$!t^$3ki3l!s5$!tg$3li3m!s5$9!s5$mi3n5__x2!%F?$ni3o!s5$!%F?$oi3p!s5$!td%pi3q!s5$!td%qi3r!s5$!td%ri3s!s5$!td%si3t!s5$!td%ti3u!s5$!td%ui3v!s5$!td%vi3w!s5$!td%wp!$&^9!s+$R!s+$Si3x4__p!sv%xi3y4__p!su%y!#dM~!#dM6!%I''>!#kC&IfMO2S9@fD!$&I,!%IR09@f=O2S9A!sF54Q!s<-!$+?$QQ3JfM!#kT/!$'f+!#lc,f>O2fN!$+F2fTQ3JfN!se:1Tf7!$RN$!sk'?O2fO!sk4WQ3JfO!sk=G!$,:'!sl%KO2fP!$,y35~fZ!$-R:!s^%LO2fQ!tL4]Q3JfQ!tL9!w?,wfMO2fR!tD4!$'e$RO2f`!sd5?!sd,NO2fS!$/E3MQ1TfL!s}%!sq$TfF!$-y$!%@#$RfLfQ!$-|$!sL%!$R%'!sS%EfF!sS+6vQ1TfO!vJ$!sN3DfE!s{/N!s{'N!s{2!$p_,QO2S9BffO2fgO2Q9!&;C&P!%:T$9CQ9C!uw,H!t9$fHfG!tD+RQ1TfHfIO2S9D!s5&JfK!tV'fLfM!s2+NfOO!'/r0!%B7&9DfP!%AR%!s8&70!u4$!%Ad$!$2,c!s+w!$rue3f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$wp!$4IE!s+$x!s+$y!$tI-y!#vO$9!$^g&rO2Q8CQ8D!s6&]O2Q7kf4f;fPfVf]fdfkfrfyf3feflfsfz!$4n0!$4a&:fO!$tk$!'hY/feO2O1!%Hz1fl!s;$21Q6w!sV3s!sV7z!s;%!%?V'!$v4%f9f@fU!$uz&!$61&fwfx!&Qe$@p+01ip+01jp+01kp+01lp+01op+023p+025p+026p+02>O!$2H$!$6P1z2r!$4Z$zi3{2q!s2%{i3|3H5!s3%|i3}3H5!$4g$}i3~3H5!$1a$~i403H56pB2140i413H55!s3$1i422r!sY$42i432q!s2%3i443H54!s3$4i453H53!s3$5i463H52!s3$6i473H51!s3$7i483H50!s3$!tT%T!s+$Ui493H4!tt$!s+%3V!s+$W!s+$X!s+$Y!s+$[!s+$\!s+$Z!s+$]!s+$^!s+$_!s+$`!s+$!$yS-!$7e$b!s+$!$7K4!$7E-!$yq4!$7K,!$7E/!$yq4!$7K-!$7E-!$yq4!$7K-!$7E-!$yq4!$7K-!$7E-!$yq4!$7K-!$7E-!$yq4!$7K,!$f$d3d!s+$ei4:!$7@%!xh%:i4!&T&%!&Xr$4!&T&~!&T&d!$6q~!$6qkvQ!$eXC8EQ!$6A1!$64$8HQ!$5\=8JQ8LQ8MQ8NQ8OQ8PQ8QQ8RQ8SQ!$1518UQ8WQ8XQ8YQ8ZQ8[Q8\Q8]Q8^Q!$-^1!$5\M!$`Xu!$6XM!%Km~!%Km~!%Km~!s%$!%#a1!%KM'D!s/'!&Mc'B!$$|/8s!$'~48s!$'~$7Y!$$X3!$`|O4Q6E!&N658!sS88!$`1$8!$_f0!#~|2!siCN!si3!$`j-!t&2!#}@Y!#dog95!#[gA:!#dW~!#dW'!#wP79<!#h9~!#h9/98!$cRa!#vNU7a!#g+P!$]]TM!$a6%!#^iC!%Fo`3vQ5aQ!%+v$!%+k%@O1!#c{K!#^|Q!#^J1b!#]~%!#^?2!yS%?!#_/&!#h_%3O2!#^M9!#^,o!#Zm6!#6<F!$]-%Sf9!#XF:7h!&NG/!#Vd%sf<!#WK74!%'j$RQ7if:!#U?-!$]K$Rf>O2f?!&Nd$11f6Q1B!#Sx$!&Na&7!#S@-!%mE%!&Nx$f:!#R`3;!#R`'!w/$!#Q[~!#Q['!%E@>9EQ3JfrQ1wO2frfy!%E4/sfz!#N15!#Ms0!#M_+:!#MZ$!&xn%!s+$!%E&-z!s+${!s+$|!s+$}!s+$~pB21!$[a$!yr%!$\/$!$\B$!$\m$!$]$$!$];$!$]N$!#LT0p!#LM~!#LM~!#LM~!#LM~!#LMmpB214!st$!#L7~!#L7dO!v:%!%I|/Q49f0!|#,8O2O6Q1sf!%NK,9O2O6i4<2P!{<%<i4=2P!{N%=!#_m&RQ!'hw$!%}%-48!'hF0!%{2448!#d&%!%{+%!#_m/!'ha&ei4>4H!'t@%4>Q23f0O!x7%:Q1u!s3/!tZ%PQ2:O!+B{,eQ1Qg02meO6i4?2H!}_%?i4@1!wL$4@i4A2S!uH%Ai4B2I4pB014Bi4C2I3!s2$Cf1f0O2n20010!s#$12!s/&!sF$@i4D2I2!s2$D!sR+1!sR;E2I1!s2$E!sR?214@o").
Qed.

  (* [comment removed for export] *)
  Theorem init_cs_ok : cs_ok segs A LIMIT SINV0 argH0 fs E0 cs0 R0 FULL0 model0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#,mlp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g02oXg00<>S10g008]S11g022;S12g00V4S13g00NLS14g002XS15Q!s%1g003bS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g031LS1?g032CS1@O1g01H^S1AQ!sH%BO3S1CQ10Q11g00hNS1Dg02ePS1EQ1=g0341O2O1S1Fg034iQ!sj%35]S1GO3S1H!sb%Q!t:$7PS1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg038Dg039>S1M!s\$O1S1Ng03:5S1OQ1Kg03:RS1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg03;PQ!sn-Sg00hnS1TQ!t=%UO3S1V!sV/<F!sV/WQ!sI%X!sI/=@S1Y!uG&!sD$Z!uG-!v_$[g03>8S1\!sL&T!s>&]O3S1^!vw+97S1_g03?8!tB/`p,3limO3S1a!t#'=g03?o!sL/bp,4brk0O3S1c!sM/@d!sM/d!sM-e!sM/A_!sM,p,5mbaseO3S1f!sH$_g03BZS1g!xI&0:5S1hO3S1iO2S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2!tL$CQ1tg03DB!x+&p,1Ag02`LS1ug03F5S1vg03GbS1wp,2fsg00>GS1xp,3cs0g0275S1yg03IOS1zQ1@O;S1{f!t%&!t2$HQ1sQ!s:%!s1%0Q1JQ1r!s:&!s1%0Q1RQ1q!s:&!s1%0Q1VQ1p!s:&!s1%0Q1XQ1o!s:&!s1%0Q1ZQ1n!s:&!s1%0Q1^Q1m!s:&!s1%0Q1aQ1l!s:&!s1%0Q1cQ1k!s:&!s1%0Q1eQ1j!s:&!s1%0Q1fQ1i!s:&fQ1ig02TW!vU-p,2php,3IMGO4S1|!sZ$0g001^S1}Q1hg02VAS1~p,1AO1O2S20Q1}Q!s7'g02WmS21!sE,2O2S23!sn$}Q!s?'g006RS24g002:S2!#3|$!#3t$26Q25Q1:O1S27O2S28O2S29!y}'_g009US2:!tA+Q2!#4l2!s%$;O1S2;O1!s{%<!s,%=O1S2>O2S2?Q!z9$2@!s|%Q2:!tk+Q!sH%A!sH&BO2S2CO2S2DO2S2EQ10Q23Q2D!ve%!s1&0Q29Q2C!s:&!s1%0Q2@Q2B!s:&@Q2Bg03K<!vr%!v,2MbS2FQ1<!|i'2S2GO2!sK$Gg0065S2H!sV-3LmO2O!vz$I!u8-G!u2&J!u2&K!|0%2IQ2K!tU&IQ2Kg03N[!t8'1!t[&1hQ2GO2S2Lg012aS2M!sv$4Q!wX&!vo$NO2S2OO2S2P!t%&LQ2P!t%&LQ2Pg03PB!sx%g02YYg02[>p,1AQ!|}'O3S2QO1S2RQ2Hg02]0S2Sg01^OS2T!wK,!yy/UO1S2VQ2Sg02^^S2W!s=%XO2S2Y!vB$XQ1uO2S2Z!td&YQ2Z!td&YQ2Zg03R5!{M-Q1uQ1vQ!~m&!ti+Q1yQ!~^$g03Shg02RfQ1xg03U\g03WFS2[!u:&1O1Q1yO3eg00`iS2\Q1Dg03Y0S2]!#7C$2]O1O2!#7h%2]!w{$Z\Q!sh1!sM&3eg03\Eg03^7!tt&!tF%_h!t|%w!tq-@Q1zO6g03aV!sq+4eg00UVS2^Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2\!sJ%O2S2_Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g03c>!tU%e0!t8'Q1@O3eQ2\g03fZS2`!v_$!u^%2`g03gH!sv$!s=%3eQ!t`1g01NRS2ag02CGS2bQ2bO3S2c!t{&!#=c$pB1000!t|'cQ2_pB0000Q!#>0%fqO6!t>$ag03h;!ti+2bO3Q1J!se%!tH%LQ1Q!#<N$iiS2d!s7$L!#3Q&Lf1Q1OQ1KQ!#>6,f!z^$eO3Q10g03jCS2f!#>^$jdS2g!zR%!sK%h!sI%l]S2ig00gRS2jQ1Kf0!vZ$m7S2k!{%,l!{z'3ncS2mf0O1g040XS2n!sK,oQ!t;$!s%$}Q2Tg042HQ!sH/pQ2FQ1<g0447S2q!#@w$f0O3O2S2rO2i212iv!vZ$1S2s!tw%t!#31&uO2i222rx!sG$2O2i231l!s3$3g044T!#4I,Tg01mWS2vQ25g003=S2wQ!s%A!#7h&xO1S2y!#6y$!s$,S2zO1S2{O2p,4VTOPO2S2|Q1}!s5&!uP%!#>u'2S2}O2S2~O2S30!#5:'!sS+>O2S31!#5>$32!~U%30Q32Q!xV4Q1QQ!xA$2uO2!uq%S33O2S34f!s[$10Q2|Q2~Q32Q34!yW%f!s:,g01kg!v9-vQ!ti$35!s4$}g01nSO2S36O2S37!#75,}g01oOS38O2S39!tz&:!tz&7Q3:Q!tP%7!s7$5Q36!s:%!tP+!s:+1|Q!#9p-!s]$!#9p1!s:%!#9p0!s:%!#9p$46F!#>#:!sW$ig00fTS3;Q3;g00g3S3!#;|$3=Q!{0-3>Q2iQ!sL$!s%U=O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3G!yT03HO1S3I!s2%Jg0480S3K!te,L!vu&>Q3L!vu&>Q3Lg049\S3M!wq$!#>g7!s%:2w!s/$!{9%3NO1S3OO1S3P!{>3!tr/Q!}c/3Rg04;QQ1LQ33!#Jn%g020GS3S!zW,1QO3!wF$!~X$!#3h&!#KE+3!}K$2iQ2jQ1K!s>'2S3U!w\0V!z['m!sI'1!tZ0W!t/'s!t%-!sn$YO2S3ZO2Q2\!ta%O2Q3SQ3TQ3Z!#6C$g017QS3[Q1Kg02f0S3\!#4#$g00_fS3]Q1<Q2T!}Q+!w&P!w#&^O1S3_!vh,`!v{5aO2S3bO2S3cQ!tB&!so+!yo$dO1S3eO1S3fO2S3gO4S3hQ!u-$Q!u%'!s`'HQ3bQ!sN%iO2S3j!sy,!sn%kO2S3lO4S3m!#NP$3nO3S3oQ1LQ2hi24!vd$pB0124g04;kS3p!x0/Q3hQ3nQ3SQ2MQ1h!#7^'<LS3!#7^%Q3hO3O2S3r!#L7%!#3?'F!tY$!sM3sQ2>O2!#3M%t!sX03r!sB/uQ!#E60Q3sO2S3v!s='Hg04<i!#6B%w!sD&x!sA%Q3sQ!t_$!#D$'!#8-'!{l%y!wT%zO1S3{O2S3|O2S3}O2S3~O2S40O2S41!yf$g04>Rg04?8O2S4!ym%tQ41!ym$_Q3bQ1_!u:+f0!u9,i251z!vz$5S43!zX$_!yx$3uspQ2:!s/'>O2S44O2S45!#BJ%_p,3pduQ45O3S46eS47Q46!sh%g02>bg020bQ2}Q2T!#9h&2spO2S48g02?bO2S49O2S4:O1S4;!s},!{C%4;O3S4<eS4=Q4<!th'HQ2H!tb%p,5CHEADO2p,1WO2S4>!si-STR0Q4>O3S4?eS4@Q4?!ti'0aCS4Ag00acp,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4BO1S4C!t2,1WQ4CO3S4DeS4EQ4D!tr&!t&$be!sp;3S4FO1S4G!t|-LSTRQ4GO3S4HeS4IQ4H!ss/cm!tw+!sz/O3S4JO1S4K!sq,!v2%Q4KO3S4LeS4MQ4L!sr/e1S4Ng00eT!ss22S4OQ3=O2S4PO1S4Q!u`-GQ4QO3S4ReS4SQ4R!sw+Q2jQ13Q14Q18O1S4TO1S4Ug00h2S4VQ1DQ4UO1S4WQ3;Q3<O1!tC&Q1T!s@&XO!yl$YO1S4Z!tA,2L1Q4ZO3S4[eS4\Q4[!tB04UQ4VQ4WQ3<!sx'!sp']O1S4^!sp/0Q4^O3S4_eS4`Q4_!sp1W!uw-aO1S4b!w_-envcQ4bO3S4ceS4dQ4c!sd5argvO2S4eO1S4f!sd-argcQ4fO3S4geS4hQ4g!{-'!{v%3to!tF$i!s[-utopQ4iO3S4jeS4kQ4j!tA'8!}1-uspQ48O3S4leS4mQ4l!{F+iNS4n!yH&!#M1'_p,2RZQ!s?/3S4oeS4pQ4og00k:S4qQ4R!xc-2:Q4AQ4OO1S4rQ26O2S4sO3S4tg00kaS4uQ1_!#3`'O1Q1_f0i261!#Fu$6!s>-!th%lF!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%\!tS&O2Q4Q!t#$!sz&4sO1g00ldg00mIS4v!tR'!wZ$4A!sR/!s]/v!x#+f0O1!#Eu%6Q4PQ4sg00mhQ4v!s%&!sw,N!sz&4AQ2:g00nNQ4OQ4r!sr'rO2Q3=Q2!#5N%!vB&wOBO<O<f7O4S4xQ4tQ4qQ3L!#AP%3!|m$yQ4AQ!#B5'1S4zO2S4{Q4u!tP&2i!uC$}g04?^S4|Q3JQ4y!tG'yO2!sd+Q4z!s='zO2O<S4}f@O4S4~Q4{!tI$>!tI$6!u=$!#@Y&1S50O2S51!tA5Q4|!uL&4w!sW+Q5!#R0$_Q!s^%2O<S53fBO4S54Q51g00o1S55Q!~&$56!#X8%4ZO2S57g00oVS58p,3apcO1!sD%g0109!s9'O2S59Q55Q4BO1S5:!sg'CO2S5;!s?$]O1S5<!s?'^O2S5=Q55!vf/5>!sE'zO2S5?!s^$FO1S5@!s?'GO2S5A!s?$JO1S5B!s?'KO2S5CQ55!vD0D!sE&!um%E!s^$eO1S5F!s^'fO2S5G!s?$aO1S5H!s?'bO2S5I!s?$OO1S5J!s?'rO2S5Kg021?Q2}Q49O2S5Lg021aS5MQ10Q2M!s?'!|A%Q4:Q2}O3O!#@O$}Q49Q2}!sD/49O3O2O2S5NQ4:!}#$10WS5O!#]D$fyO3S5P!tP&2>O2S5Q!s4'JO2S5R!#L|$S5Sg0129S5T!{?$7O2S5U!#B;&6O2S5V!s^'7O2!s?'8O2!#VN&!sl%W!sK'!sY$Xg013=S5Yg013YS5Z!t&%f1O3!#Vs$i282Ha!}L$8S5[Q5XQ5Y!si'!t'/!sF$\Q5O!#@&-5]!sQ%!s:%O2Q!uR+44O2S5^!tj1_Q5O!#be15`!t;'!#e&'!sk,2AO2S5a!sk1bQ5!~j%6f7O3S5cQ5X!tC'sO2S5d!sP'e!t|$!#SV,5f!t}'!#TO%!t9,3!{o$g!t91hQ!wS&NO2S5iQ!wH,N!wH,O!wH3j!vc&!w3&N!w3,!w,'k!w,1O!w,3l!vF$}Q38O2S5m!sN'!z6$!t|%8!s1,!{'$n!tQ1oQ5OQ3b!#EG%!sN%!{|$p!v{-:!sH'S5qO2S5r!sj/Q5O!#hP,!sK$sQ20!se-?O2S5t!tF1ug014=S5v!t%'g014^S5w!|>&2>!#I8$5xO1S5y!s<&3bQ2Hg00`LS5zQ2>g00CES5{!tn,|O2Q5qO2!#^{&g0157S5}!uZ+!wR&!sS$~Q10Q5rQ2MQ5q!s:$!v~'g015^S60!s]/!ta%2S61!~^'>!t9$Q1}Q5q!sB$!se-6ES62!se+5x!u8&5|!uN$!sM,kS63!sM6qQ3b!sM'!s[$!s:$1_Q5v!w4264Q!v>+!s@,HQ!v?$Q5{!sU35O2!wY$!t+'S66Q5}!sL37Q!v<&t!u`$?!v<0S68Q60!sY39Q!v8/2?!v8%!#mv$!sa-:Q62!sa3;!up,65!v?-S6<Q63!sT3=!sT,2?!#j=+!sZ+>!sk$!sC%!vO$!|/'6?Q!yw+38!yw%6@O1!ss'}!vV&38Q5{!s\,AO2!|K$!t0,BQ5}!sF,C!yk&!|z%0Q5nQ2MQ39!s7$!uo,DQ60!s[,E!sJ$!tS$!#ko$!s4$39!vT%!#^b$!sc-FQ62!sc,GQ6!#qe&6A!vN0HQ63!sN,I!sN,39Q2}!sN,J!s_$!s=$!vB$!#5T/6K!yi+!s>+!yg,!sQ1LO2Q31!v;/MQ5}!sJ1N!yc'g!u]$1!yc2OQ60!sW1P!ya031!v3&1!v32QQ62!s_1R!y_-L!v70SQ63!sR1T!sR,31!#87&!sV+U!sg$_!tC$!y[$!#H0&6V!y[,26!y[&W!y[+4r!vJ'6Q5{!s\,XO2Q4s!vF/YQ5}!sF,ZQ5V!vB$dQ2MQ4s!s=$!ua,[Q60!sS,\!v8$6!yS/!#HH$!vF$4s!vF2]Q62!sc,^Q6W!vB'X!vB0_Q63!sN,`!sN,4sQ4r!sN,a!s_$!s=$!|o&!#=@/6b!#4@+!s@,!#4@,!sU2cO2Q2A!v9/d!|n$!sL1e!y['a!ue$A!y[2f!|l$!sY1g!#4@0A!#4@%A!v=2h!|j$!sa1i!y_-c!vC0j!|p$!sT1k!#4@,A!#@/+!sZ+l!sk$!sC$!||&!#AP+6m!|{-!s=%!|z/!sO-nO2Q44!vF/o!|y$!sI-p!vC'^!y\$4!vC2q!|x$!sV-r!v@044!yW&4!v@2s!|w$!s^-t!v=-n!v=0u!|v$!sQ-v!sQ,44!#D,%!sT+w!se$_!t@$!y`%!#}O%6x!yZ-G!yT1!sI'yO2S6zQ2J!v1/{!yQ$!sI'|!v-'R!uY$J!v-2}!yK$!sS'~!yE1J!yE&J!v'170!yE$!s[&71!v$-y!v$/72!y?$!sN'3!y9-JQ2G!sN,4!s_$!s=$!xq$Mr0!#Vx%1Q12!#Y}$75p,4hid!s@,2ap-0!s%+Q!#Rq'!s%A3[g0181S76g018]S77g019IS78!#KV$:[S79!s1%;DS7!#Kl%;eS7;!#ho$2S7<g01:2S7=!sw$HO2O3Q!sf$Q!s9&GO2S7>!s:1FO2Q!t$$Q7<!s:'?O2S7?O3!s$%Q77!sY1IO2!s7'!s_+>!t:3@O2S7@!s4'!#]Z$O2S7A!s{%g01=US7B!s['A!sP'<O2S7CO3S7Dg01>AS7EO!#xj$7FQ3[Q76Q!s/~!s/@1TQ76O1!v6'!s$9S7GQ1D!sO$g01@[S7H!uW$!s+,g01AWS7IQ1_f!uN$Jf=!sF'!s;$7O2S7K!s;'g01A9S7LQ1_O1f=!sJ&=O2O4O4O4!sb,!sh-5O2S7M!sA,!sc2<!sc%!sa3!sL29O2!sJ%!s>%!t=&1Q!uG4!s`+3!sp:;!t>3!s<$8O2S7N!t/1!uD86O2S7Of4!sO,!u0B:!u07O4S7Pg01B5S7Q!s>$g01BSS7Rg01C7S7S!s;'CbS7Tg01DAS7UQ7Ug01DaS7VQ7RQ!sL&Q7TQ!sB$Q7Vg01EAS7W!sB;eS7X!sB:FIS7Y!xR%G4S7ZQ1_!#4D%[g01GWS7\Q!s<%1hO2S7]O4g01H>S7^O7O6S7_Q1AQ7UO1Q!t29Q!t,'I@S7`!t,$wQ17O1S7aO2S7bQ7\g01IcS7c!sO%JFS7d!vs$[Q!sX%!#tn%!$%d$2O3!s=&3yO2S7eO3O4Q!t]$8S7f!t],!vI8!s=<!u>I!t_,7a!#3T$gQ7\Q!u1$Q!u+5!#{f$2xO1S7h!u43PO2S7i!u40j!u4[!u%H!#tO%^O1S7kO1S7l!u9%m!u9$]!tV&S7n!v%O2wQ3OO1S7oO2S7p!sq$!s?'!vB'q!uY-r!uY[!tdS15Q!w:'S7s!uY0O8S7t!w1xmg01JiS7u!t;,!t6'g01KPS7v!s|WQ7uQ7p!sw&g01Q]S7w!sX7f?O6!uV%x!uVx]!tX$m!uQ2Q!uL;!tr9@O6!t5Bp!t50!uG%y!uG[W!yf:O6!yhJq!~A4mQ7sO3Q7p!}t0z!w9~[!w9aA!w9D!#3'$6O2S7{!t@0!uR%|!#6V~1_g01^lS7}!tY$g!#9h%3aO2S7~O3S80!#6d;2wQ!#4v$O3Q7{O3S81!wY+!wVyg01L4S82Q80!w[4!xOY82!w5,S83!zUJ!s^%{!z?,84!uiF!sy@e!#8X085!suDv!ug\!z/%8O2S86!t?+7!saA86!sa$b!zY+S8!uhbp!uh0!sra!#As$!$7<K!$CV%5!s+`!$82+5Q7o!$7v2!s$eS89O2S8:!w>$!#=^&S8;!vHai!w<n}!y/$:!wE'{O2O3S8<!u#$g!t0K!{,987!#6N:BO6!s|/!to@{!#?b1!s$/S8=!s71!s$%g01M>!sz,VO2S8>g01M`f0f2Q2\Q2ag01O2S8?O2S8@Q!$Ni%1ORf0f2O2Q8?O3dg01P>!|v$hf1O3O4S8Ai294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!$&`$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!$+g$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#uL$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H!s5$!t^%Hi2I4__p!sR%Ii2J4__p!sQ%Ji2K4__p!sP%Ki2L4__p!u0%L!#Y3V5xg01P]S8B!#ZY%8C!#Zp$f3!#]7'f=O2S8Df!#`5-8EQ!sP+6Q2HQ8Df8!sF/!$0D&:!#gt$8G!s6'f8!sK,H!s;&;!sK$!s3&!#u|%8I!sL'JQ2Mf<!#g?,f=f<O2fB!#]V'8K!#nm$f=!sI$fD!sK%!#^V-8LQ8IQ!u]'!t9&<!uZ%f?fAO2!sU$!ti+M!#_L$fGQ2Mf8!#_J08N!us+Q2Tf=!#>/$8O!vP,BO2f9O2S8!#kD'!#y/%8O!#|f,f;!sy,Q!tg0=!v/&!s]&f<O2Q1}f<f=O2O!$&^%fC!sK&}Q89fB!s=+D!s=+2TQ89Q2{O2S8RfCO2!sw,AO2fP!sY+!#p~-!s+GS8S!sSM!s+812<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0Q2!#~>%fdO!s0'V!vh%V!ye$fBfPfWfeQ38fVfOQ2!#rC&fA!$bJ4fdfGfUfXfYfZf[f\fifjflp+01\p+01ep+01ip+01kp+022p+024p+02SORS8Ti2M7__arithpB212Mi2N!#d+$B212Ni2O3Mr!s3%Oi2P2r6!s2$Pi2Q2q!s2%Qi2R3H4!sK%Ri2S3H39!s3$Si2T3H38!s3$Ti2U3H37!s3$Ui2V3H3!sg%Vi2W2r5!s2$Wi2X2q!s2%Xi2Y3H3!s3%Yi2Z3H34!s3$Zi2[3H33!s3$[i2\3H32!s3$\i2]3H31!s3$]i2^2r!sY%^i2_2q!s2%_i2`3H3!u$%`i2a3H2!u$%ai2b3H2!u$%bi2c3H2!u$%ci2d3H2!u$%di2e2r!tM%ei2f2q!s2%fi2g3H2!u$%gi2h3H2!tA%hi2i3H2!sM%ii2j3H2!u$%ji2k3H2!u$%ki2l2r!s?%li2m2q!s2%mi2n3H2!u$%ni2o3H1!u$%oi2p3H1!u$%pi2q3H1!u$%qi2r3H1!u$%ri2s2r!t3%si2t2q!s2%ti2u3H1!u$%ui2v3H1!ts%vi2w3H1!tN%wi2x3H1!sZ%xi2y3H1!t[%yi2z2!y8&zi2{2q!s2%{i2|2H!tr%|i2}2H!tq%}i2~2H!tp%~i302H!to$30i312H!tV$31i321r!s1$2i331q!s1$3i342H!vm$34i352H!tw$35i362H!tv$36i372H!tu$37i382H!t\$38i397__sat!ua%39i3:!s7&!tN%:i3;!s7&!tk$3;i3<!s7&!u0$3<i3=!s7&!uM$3=i3>!s7%!w_%3>i3?!s7&!tQ%?i3@!s7&!tn%@i3A!s7&!u3%Ai3B!s7&!uP%Bi3C!s7&!tx%Ci3D!s7&!tx%Di3E3z1!sU%Ei3F3H!s3&Fi3G5cstr!tn%Gi3H!s5$!u6%Hi3I!s5$!uV%Ii3J!s5$!s|%Ji3K!s5$!tD%Ki3L!s5$!t$%Li3M!s5$!u+%Mi3N!s5$!uL%Ni3O!s5$!ul%Oi3P!s5$!v4%Pi3Q4cst!x?%Qi3R3RX!sA%R!s+%i3S6heq_G!s<%Si3T!s6$RZ!s6$Ti3U7heq_usp!s7$Ui3V8!s7$to!s8%Vi3W!s8$argc!s8$Wi3X!s8$env!s8%Xi3Y!s}$L!t5%Yi3Z!s6%!u,%Zi3[5!tU$!s5$[i3\9heq_CHEAD!s9$\i3]!sz$LST!u1%]i3^!sZ$W!s5$^i3_!sG$STR!t3%_i3`!s8$VTOP!s8$`i3a!uD$pdu!s7$a!#=I%!$4G$3e!$Y@%3cO2S8Ug01RAS8VQ3bQ!$Um$!$Ts$!$T6$!$S3$!$RD$!$QV$!$Pc$!$OM$!$Na$!$N%$!$MI$!$Lr$!$LR$4pQ4oQ!$G{%~Q4{Q54Q51Q56Q57Q!$E6,59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ!$Aw&Q5PQ5SQ5UQ5WQ5[Q5\Q5]Q5_Q5`Q5bQ5cQ5eQ5fQ5hQ5iQ5jQ5kQ5lQ5mQ5oQ5sQ5u!#Dl/!#qx%B!#tP0AO2S8W!s:'?Q7CO3O3Q7EO2!#rI+S8X!#r,&!#o_6Jf3!#nT,3!#n{53O2S8Y!sM3!s2'S8Z!#pb$!s7,[Q!#n]%!#NOXgQ82!#NU%!#RqO!s%b3eO1S8\!#Qw4]O1!s$SS8^O2!#\X&d!u@02;O1S8_O2!s9-<O1S8`O2S8aO3Q8aO3!#aN'S8b!#R=_!#T$%!#R#&S8c!#S4`{!su2d!tla<!#\r/S8e!#Sps5O6S8fO7S8g!t&,!#\d\!zU%{Q!#b5$h!#Uv&!u\AhQ7ug01L[S8i!x{-6O2S8jQ1<O3S8k!#]&'!#Tu+Q8>Q8ApB21!#C5%:!s+$;pB012<!s+$=!s+$>!#QZ$!#Q#0}f2Q2TQ8^Q5zQ5zQ8_Q8`O2!s'$O2O2S8l!#K{%!~@$m!sX$f4O2S8n!s?$R!s?%o!#Ku+5O2S8pf7O2S8q!s=+Q2Tf5!#N;%r!$Eg$8rQ2O!#Ni+!#KHQI!#JR$2!$D%+!#J-&nfofwfxp+01XO9S8s!v/$MpB21!#HR$3!vA$3;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!vw$3B!s+$C!s+$E!s+$F!s+$!#;[$H!s+$I!s+$J!s+$K!s+$L!s+$!tF%N!s+$O!s+$!#;9$Q!s+$R!s+-S!s+$T!s+$U!s+$V!s+$!#<5$X!s+$Y!s+$!#>A$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$aQ10Q5pQ2MQ3b!w5&eO2S8tO6Q3teQ3SQ3uQ4!$Yr&1hO2S8u!s=$vQ3~!$lO0!$:s+f0O!#X4$5S8v!#<r~!#<r~!#<ru!#<u5@!#<~0=O2Q7CO3S8w!#<u5x!#<u8!$+$%2!#<h5!}B$y!$+e/!s2-S8z!$-L38Y!sH1{!s5/O4S8|!#=2`{Q82Q!#4s$8jQ14Q1:O1!#:K,}!#7fB!#9va!#9#%!$'\'!$8F$8~!tO'90!#n0}!#mM&S91!#9d:6O6O7S92!#fYK!#9J'8~!#9J$93!#fg1!#8SQ?!#8Y6_Q1}f0Q28O2S94!#8D%4O2S95Q8oQ8qQ1}f4Q8r!#7W?!#[s<!#7W;!#3[+efo!#7^+9!#TS$!#7^~!#7^~!#7^c!$~4-bO2eQ8UQ!#7]$v!#7]$xQ3}!#7F23w!#7@,97!#7@~!#7@~!#7@h!v2$!#6Z$!#6U+IQ1_f1O2S98!#5=B!#E@-!}Y@!#~r$!#KNW!%<:C!s%23d!#JxD!s$AS99O2Q7[O3S9:Q82Q!#Ex'!#3NB!yz&8Rf0O2S9;!zb$HQ99!$<|$9<Q2Tf1!#Ck$9=!#3,,12<f!$Xq&fxO2S9!}h$!~:~!~:~!~:i3w!~43xe!#BK3Hf0!#XG&gO2S9?O2Q3|!~>'!sU'f!sU+Q3bf0!sJ1!~_~!~_~!~_0TQ26Q3{O2S9@!$nX+3{!$j+'!ue%!#9}+S9A!$nX/3{!$nX39B!$nX/!sh0!sF$C!#4#<!$qK&9O3S9D!#DNP!#Cg,!#XQD!#U,D!#A`D!#T'D!#RR-!#5<D8h!$5O&fO2S9EO3S9F!#Cw23zO1O3S9G!#@5`!#@/08lQ8mQ8n!#Px+4O2S9Hf6O2S9I!{h&2Tf4Q3aO2!to&J!y44!#Pj_pfqfyp+01ZO8S9Kp!#4tnDi3b!#iK%!#h\$b!s+$!#53~!#53zi!w<$eQ9?Q8VQ3f!#?n~!#?n~!#?nj!#?k2!#N+$!~^,!#K6[9E!#\LG9EQ7uQ!#\-,!}@;!#ZN+3f!#6^$3f!#V5%S9Lf!#tu$!#=M~!#=M~!#=Mb9LeO2O6!#=I+}e!$Y'&O4Q!%Il2mQ1U!%Il1Q!%Ig+mO3O2S9MO!%Ig@!sM&NQ2!%IK'9O!sX09M!sB/PQ!%Ig19NO2S9Q!s=&3w!s7&R!#CB&NQ!tR$3|O2S9SO2S9TO2S9UO2S9VO2Q!%H{$9OQ9V!#?V&iQ43!~/~!~/~!~/gOQ3!%MG$!|6'iO2S9W!%,E0!%Mi%9XO2S9Y!#9h-!~p&5v!sm+!%+L+i!$m>/!sk+ZO2Q9X!$4_+Q5}!sc,~Q10Q9YQ2MQ9X!$4i/Q60!sM+!$m/-9X!u2%9X!$m//Q62!s|,!$lY&9Z!$34,Q63!sH6XQ3i!sH+9Z!s:&1_Q64Q66Q67Q68Q69Q6:Q6;Q6<Q6=Q!%$q16?Q6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ!$~#16KQ6MQ6NQ6OQ6PQ6QQ6RQ6SQ6TQ!${816VQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q!$xN16bQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ6kQ!$uO16mQ6oQ6pQ6qQ6rQ6sQ6tQ6uQ6vQ!$rh16xQ6{Q6|Q6}Q6~Q70Q71Q72Q73Q!$p>?!$p6j!$j|+Q7P!#`\C!$bnD!$a&D!$^qD!$]cD!$[UD!$YVD!$X-D!$U|~Q!#GN+0Q!#GC$[Q7\Q!$UF~!#>J+!$Yv3!$Ss/!$I<8!#apW@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!#IE%B012J!s+$K!s+$!$FEW8EQ8FQ8HQ8JQ8KQ8LQ8MQ!$C,/HQ8O!#Iu%\Q!$Bu39\O2Q!$Bb'!$@l~!$@ljQ8Tp!#BV'2N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$!sV%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!$Nc$g!s+$!$@~$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$O5$q!s+$r!s+$!#wS$!$O>$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!$?n$!$@A$!$@T$!$@g$!$@z$!$A5$!$A`$!$As$!$B-$!#O'f!s+$!#Nr~!#Nrw!#=b&!$6'/jO2S9]Q8VQ3i!#x2~!#x2~!#x2u!$5B,!#Zb~!#ZbO!$/:C!$-Xg9F!#P|HF!#P|1O8!#[Hp!#t=%!$,1'HQ8r!#8?%^!#Ql$9^!$,2_Q!$+c~!$+c~!$+cl9WQ2MQ3i!$+c,9_O6Q9OeQ3SQ9PQ9UQ!$+X$9QQ9T!#P++!$+?~!$+?~!$+?z!#fr-!$&9C!$%Tf!$$oD!$#cQc!~4$3!#FP%`!$#cw94Q!$#O09^!$#OZQ!#~y~!#~y~!#~yviO2eQ9]Q!}s%Q!}s%RQ9S!}g,!#~f~!#~f~!#~f~!#~\l!#|S$!#<%'!#|SF!#|I$9<Q2HQ9=Q3f!#:h/12<Q!#|/~!#|/~!#|/p!{B1R!#|/'i!x@$!#|/0lO2S9a!#|/7k!sU+Q3i!#|/~!#|/~!#|/<9@Q9AQ9BQ!#zs=!#zf~!#zf~!#zf[9F!#zf&kO2S9bO3!}\$!#zPx!#z<'9J!t>$!#z2WQ!#yer!s+$!#yZ~!#yZ~!}c%!vl,eQ9aQ8VQ3k!#yb~!#yb~!#yb~!#ybhb!#OdHb!#ybTk!#yb%k!#yb'c!#yb~!#yb~!#ybjc!#yb$!#:|'S!#yb,g04@@S9d!#yg-O2O6O6!&J<'4@aS9eO6Q3SQ3VQ3Yg04BPQ2iQ3U!&;M$9!$&twg04D@Q3VQ1}Q4AQ3UO1S9gQ50O2!&1?9UQ9!&9,&9gO2S9h!&1J/52O<!}5'qQ9fQ1}!sW$6O2S9i!sz?9h!&2D'O<f?O4Q9i!&4X%4{Q4}fBO4!&3H+51Q53fDO!~;O5!uV$!#g~&gO2!~NU!&-|&|O3!$l:~?Q!$V,5!$V&2Jf1Q8ZO4!$Tm_8jQ82Q!$S4'!#=LB!#Q5E8j!srK!#51891Q8f!%:hM!u5/!#>De1}Q26f!%wj$f1!zw$Q10Q9Hf5!s:%3f4!#>L9!$9R=!%~R'50Q9gfJfLp+01[O!$~C$!#64qi3c6cstr!%$,$3!$xI$!#6Dp!#kL$SO!#kf$!#6Lq!s+$8Q3SQ3WQ3X!#In&a!we%f0!&X/,!#Il~!#Il~!#Il3!#Rn~!#Rn7!|eA!#H:$QO2S9jQ!$qF/9k!}PJ~!s^0!$P{I3Q!$P{$l!s3$af1!$Pe2!xj+fZO!%0f$!#?Y~!#?Y~!#?Yb!&a$,g04DkS9mO6!&od%!&]E%t!vz$!$:J's!&]2%!$Q-2p!$\3-n!#g4~!#g4~!#g4~!#<e2!$jx%{f4Q8zO4O4S9o!}#C!|G/!#Rq9;!#gQ~!#gQ1!%QZ'{O3S9pQ82Q!$h6y9l!#gQ-!%F9$!$O3$q!$h,w!#3#'!$h,/!$$>$!#h2~!#h2~!#h2fp!$\q1!s:&sO2e!#3$,mQ1U!#h:,!~m~!~m~!~m~!~m+!~P~!~Px!~B&`!~B~!~B+9q!#rn_!}b~!}b~!}br!#jL/!s:%9N!s:$!#VG$s!#VA/Q9eO6!#Vq+i3d1!u\%di3e3RX2pB013ei3f3RX1!s3$ff1f0O2n200100001012!s/$00!s`'g2G4!sR$gi3h2G3!s2$h!s^?0!s^$i2G!t?%i!sR+1!sR;j2G!t^%j!sR?!t^%k2Y!tR%ki3l2Y!t2%li3m2Y!sj%m!tjC!ujEn2T!t2%ni3o2T!t2%oi3p2T!t2%p!t2cQ1NfmO6!'-/6N!'-/$10Q2h!s+$l!s+$!'2?/g04F[S9s!'4o+r!#CE%!&i>$2!s$%!s8$2O2!#pu%!'I?$!}e$}Q1u!#Cy+p,4H!s@$`fY!z$%1uQ1`!s_'LQ1UQ1Lg04HFS9tQ1xQ1Tg04J<S9u!'5%$!sn$!&wT$LQ1UO2Q1SfiO6Q!sU$g04KhS9v!'8Y+S!'8/&!'6e%Q2fQ9ug04MTS9wQ1xQ2p!'6`$f0!sT$S9xO3Q1TQ9u!&E>$!t>%!tl,!sh%Q!sc1Q1Qf0O3S9y!sc69d!sW8!&~1$9z!&c`$!u<%!wt'!t1-!wC-!s`&N!tw&{O3Q!ub,!u_-!vc&OGS9|f0O!%g%$3g04Q9!vM+|Q1SO1!sY0Q10g04RkS9}f!'BR%9}Q1W!s1,!'Od$O1g04TU!'N,,9~O2S:0!xy+!vO1!sc&UO1S:!sq&!t-$!sW?!sO%!sU09~!z'-3Q3S!sK0:!sG%S:2O2Q1Kg04V=S:3!xG&UO3Q8Bg04VTf2O1f0n!|>%!|V+!s+$3Q:1eS:4!t&&:2Q!s2+9~Q:4g04X=Q!'T00brk0!'8_&!&|<&limg04Z0S:5p,3HspO7!$`X%!v`&faO6Q1WfeO6!wW&g04[[S:6!sE$eQ!s/+!z72!}N&0!$a17!'<R%:7!$a02!''?,!s?0:7!s?1!s{&!'+Y$g04]Kp,1Af0!$Zt$2HQ2rQ:7O2g04_A!xj%2O2S:8!~f01S:9!}a-!#99$:9!{K,!u>%:9!}T1!uY1:8!sr':!sr5:O2!vh0!sw&:!z_+3!#47+uspQ1!'+0'!'/G%a1!z{,O2S:;!t2+5!&v~&!&jk$g00<YS:<Q1xg00PSO2S:=g04ajS:>!'Ci$1_Q:;Q:=!tC7!'/1+cYQ25Q8]O1S:?O2S:@!vu&f0!sG%eCQ!s?%A!vg+5g0!$Pj%!%PQ~Q!%+Y2z!%'S%:BO1S:CO1!s$aS:D!vl-4G!v1%!&R#&5Q3`O1S:E!#wS%!#Iy}!#ImC!#Ig-!#kaHR!#ka$!$%}M!#Iq-!#_7z!%2R${!#_@%:EO2!$$Q1!#k@`!s|%DO2!#_[/!sz,v!u%\!%X}o!%4U:15Q:B!zuE!s$CS:F!%XS'!}o%G!w+%!v0,!$A6K!uo~!uo-!~%gHO2Q:G!&=M+7!#O=D!{H$!$6/%!~E,1}Q:D!#oa$!#5{%Q:F!vg$f2!#5n$2!s:$H!s:$O!$N,4!%7_%3uspfVfWO!%ol$!#O-v!#NzX!$MT{1}Q:@!&~''1!&c+&!#9-$e!sN$!$\`$dQ:=Q!#:D$!s\&Q:=!wA&=!sV'!#BV0_Q!&/o%4foS:If0Q1W!&/s%S:J!sC%Q:If1!&02'!wV-5!#CP6_!s[,0!x]$8?!&'%$!so&!#I:$!sp:!sd0!sP,f0i3q2HzpB013q!#=M%!#B+/!}K$!t~/Q1S!t56e!#IN6uQ5MQ11g04haS:Kg04jNS:L!'X\%l;!u5%:KQ!s:+m!'Fz$:MQ:3!#EQ$oUQ1xf1O2S:Nf!$v\'i3r1m!u'$r!#JB:uQ!sl'Q:NQ1U!t~,01!'HQ$!u]%!tz+!sU0W!sU1!#J;<!sf,!uA151IO3S:OQ1=!}N'!#Ah$0WkS:PQ1xg0536f2!#D$&Q!sG%f0O2S:R!$0y$:R!}p$!sA&Q!s]'4c!s]'!s$%S:S!#Ec%!wj$!so&!vR$Tf4O2!'^j%!zN%56OS:Ug057LS:Vf1O1!#Cr'!z]'W!#3%&i3s1apB113s!v+0!#O:EuQ!ur%!ti2:T!z;$S:X!'aC$:Y!sB'UQ!t\%!u#$8?O3!#sJ-!tNB!xa,!tB-!t%5!{^,!t&=!#G61!y;4!uK;W!w,'!v\,!u/6!y]8Q!s+$}Q2mQ9x!&t4$2U!'T}-:Z!#OB8!sY%yO1Q!sH5!s{,!#P/$!sG1!'L3$m!#N?-O1S:[!#tM-O2!#9f$f0!sd,!$H\&2U!#:&-!s[1!sS4!#~A&!uO%f0!sJ13MQ3R!#F&~!#F&tQO3S:\!#hrE!#Ey7!s%%!$>?2!$2;,Y!$2;a!#~:%!&\m'!%^Y$:!&Fc4!#DvE!%oL&8~O3S:^Q7~!#By%!sE$:^Q:]!&Vx,!#hdL!v$-}Q3Q!#@8%!%Cb%1f2O2S:!&S~$Q2HQ:_f3O!$Sd1!#hV-!$#G,!'0V,!%\_&T!$-n$!#@`_!#@T~!#@T]!s+$d!'a=/9mO6Q:[g058D!'g$:O6!~[$QO1g059oQ!+/052O6Q9zg05;d!#_J$!s8$!#_B0!#4/%{!sm$<B!#51'!#AB%=!#Zr%Q1=Q11Q1=f0!#:a&1a9!':x$@1S:`g00L7S:a!#;Q&bO3i3t1bpB013t!sr%g00_<S:c!#<2$[=S:d!ss'0[iQ2>O1S:eO2!s;%Q:`Q!sv&4S:f!tP+!t`&!#WJ&3tg02=`S:gQ13!#`7$3!#8w$!#Zy$3f2O1!'P6$Q!#XE&f3!zk$!s/$1O2O3S:h!zV%!sI,2f1!sI%2f0O2!sc&3f3O1!sA$!&Ej&:iQ:h!sB&4O1!t$$!sB&g02>>f2!tJ%f0!#hd'0012!#_T%i3u2b!#i^$ui3v2b!#i^$vi3w1n!s1$wQ!uO4:ipB113u!s+$v!s+$wf0!+#p+Q!w$$Q:d!'dO&>O2S:jg05=oS:k!vy$aO2S:lO4S:m!#8]&:Q5z!#@3&jO2S:n!s4'lO2S:oO2Q2O!#9G%!vC%G!#[n+S:p!sn'>!sH/!s}%f0Q!sf+!sX'g00!#<q'1_Q:<!xa%g00A[O1O2!',k,5Q8\O!wn&q!sY8Cb!sY&Q44Q25Q19!sV'r!sV8ELO1O2!'YP%O3S:s!sM8G8!sM&env!sM$t!sM8Hd!sM%2L0O3S:u!sK8JN!sK%1WO3S:v!sJ5!{S&Q6yO3S:w!sh5Nj!sh&GO3S:xO2S:yO2S:zO2S:{O2S:|O2S:}O2S:~!#PY$:qQ:~!wS2Q2>!wT/S;0f!sO+0Q:rQ:}Q!s:%!s1$10Q:sQ:|!s:&!s1$10Q:tQ:{!s:&!s1$10Q:uQ:z!s:&!s1$10Q:vQ:y!s:&!s1$10Q:wQ:x!s:&!s1$!yP%!%<\$!t{4f0!yP2!sU'zQ:p!#?[~!#?[tnO3S;1Q5Sg011H!s;&oO3S;!'Nv,6y!#;k&S;3!%]sD8O3S;4!#@98!%@lK!%D2N!%C6~!%C6B!%BdEQ!#?|+!s%-!$Ne1!&;n+@!&;n/!$O42!'2-&8W!'2-+!'2B'@O3S;5!&<V8!$OZ4!%~d57!s<;KO4f5!%~%-!&#7'8yf7Q7OO4!%~k67!&#A,!s2-!#EaE!s=:!'$UO3OO2S;6!'$P>15Q7kO1!#7B%;7!s`'_O2S;8!#E[-!#eiB!u#b{!tt68~O3S;9!tb&7hO2S;:!tbO!t@?;:!&os0;!&ij`;8!&ijP!$T^;!vEAbQ82Q;!&p_&!&hrP;9!$4]1!%FAfQ!~;8!&c{'4!%TF'f7O2f5!%T9,!sJ+2!sJ,3O2f7!sJ-!sG%7!%Z@$;<Q;!+C?$}Q1hf6!#e]$6!sW$!&`1&5!so&6!sk,!s+>!%EWIf0f;fOf:!&^'5PQ2Gf@fUp+01cp+01hp+021O<pB!%EL7!%C~-!%Cx:!%Cl$!%C~-!%Cx:!%Cl$!%C~-!%Cx:!%Cl$!%C~-!%Cx:!$W+$!%C~-!%Cx:d!s+$!#iB^!#i<~!#i<^2:Q6zQ2OO2g01Q!s3&!#@g~!#@gk;1Q5SQ;2Q!#@7=!#@&~!#@&~!#@&~!#@&0!#@,+7Q7C!#?d'g01<CS;=!s1&l!ta$>O2S;>!&?>$;?!&?W0E!'KN+!s7%BO2S;@Q8W!'HY$Q!'JY$!t;-!#@_1!s\%DO2S;A!#@~'!tO$Q;>!sE'CO!'M^+;@Q;5!t''!#Ak&!te,!t#%!y@$7;Q2=O1O2Q!t%%A!t_/!#AlIJf8!#Ag78Q7N!#Ag3!sQ2Kf8!#AS,8!#Ay;!sL2!#BR&!s=-!#B-~!#B-&b!#@,+;7Q!'E'/!#AP~!#??+!#CF1{O3S;BQ!#AEl!'F#%{O!$&`e;8!${M/!tfa]Q82Q;8!srJ!#CLD!'4cD!'3:-!$~p[;BO!$&DF;B!%OV;!#C$j!s+$CQ!#5?:!'$X68O2S;C!'$X-!'$U1!sM%2!#C478f2O3Q2Mf7!#]4%}Q1h!sy%DQ!'$o'9!$='';DQ1}f8f9!#4$$!%%O&;C!#wT$;C!%QEJ!#Cf[!s+$Cf0f;Q:ofOQ2G!#Cr8f@fUf{p+01^p+01_!#C{2@!wa$!#C{~!#C{~!#C{~!#C{~!#C{iO3O6Q:of1O6i3x3_H5pB013xi3y2U7!s2$y!$T[Dz3_H!$U<$z!$T\D{3_H!#jP${!sSE|3_H!#hf$|!sSE}3_H!#i/$}!sSE~3_H!s3%~!sSD402_HpB0140!$V`AsQ:nQ8VQ2>!#G_~!#G_k!#ypY!%9$X83!#99A[!%8VM5Q!'n5&OO2O2!%8Ke!}X~!}X`2O6!#og&mO2g01SfQ:jQ:lO2O6!%%u%dQ1!#tA,Q:fO3e!#u%'YUQ:dQ:e!#lJ'3!sm$Y!#l@$!s@04!$Lk%!sp,bO3eQ1bfU!s@'Q1b!$2['?U!#wN+!$,[&!#wP/!$3p%Q1dO2S;EQ:R!$'2$!#w0&!sR1:RQ2G!sG+!#jp~!#jpsPO3S;F!$'MZ!$JH=!#]wA!$Ep/!$C7Ef0!$`E$!%%A&GO!'2l$!|G~!|G~!|G@Q1dfQO6!z{+}Q;E!zM'b!$A\+_Q1h!v:'Q1h!$2j'!#XF~!#XFkF!#7ew!#I^D!#fp+!#7I;}!vv$h!#7A~!#7A~!#7AFQ!,2o%fL!$il%!,2~&5A@!$-?,f1Q1}Q2Rg05Bm!s>-g05D[Q2QQ1@!zH$[Q1]Q1[g05F?!$a-$!$;m%g05F[Q1=O1Q!,6B%f]!%0w%!sZ&Q1=Q:3!s[$f1O3S;!#K7%Q2:Q:T!+;o%!&<F'i411ppB114!$gj%!se-Q1]O3S;HQ8B!si,!$CK$2O2S;I!ss,!$eE84!ts@!tg%2ag05G7S;JQ2Q!$J^'!#L/+!tf/!tY+2aQ!sV%!$Kk&!tN_Q:Uf!$EC2!tNE:Uf2!s[2!tSL!$pM02H!yD'Q2RO2!$pZ+!#4B1!$@c%RO2!,;M%!#4M~!#4M~!#4MM!#bw=!#{~7D!#{>5!#`N>!#_p&4!#zE8f2!s2-!sg2M!'9#/7!#a71!#{X&O4!$`xf!$Aj$yO!&yP'9!#zL$K!$B0+3NO2S;L!#\`g{Q82Q;K!srJ!'h0a;LQ!%OZ8!v6F]Q7{!$D#$!%N31!#x#|!}>%5f6!$]^+1Q2H!#w++0Q8pQ1}!sI%!sG%5f4!$Dv'!&aq$f5O2!#ZUdf0Q2SQ2WO1Q2V!#ZN4Q1u!#3o%2RfTfUfl!$}4%O;p!#<u~!#<u~!#<uO`fYO6O7g05Hb!#<K$!$^N3=!#9z'JFp!,:D4f0O6!$V|$;MQ!$S_,!#9o'!s;,;I!$St,!$U8-3!$Wq3!tB+L5S;N!t>,!#<J$4O2O3!sm+75Q1zf5O1g05MiQ4UQ3]Q4T!&SE%S;O!$C=';P!s/'!&E6%S;R!yn33s!#:l%!u{2!uT,X!ue&S!uP/f3!uO'!t&'!t#N!sq1!$Y^$;T!vF8!$Y['Q!uC'!t<B!t0'g01kKS;UQ2aQ;TQ2a!&Qr$f0Q8BQ5Yn0113t00020000i421epB0142g0257Q8?!xV%Bg02KF!t|,!wV%3O2!$Z@$!u$44!$ZZ-!#?~&!x>45!x>66O1Q!x%,!s+/!#>=$213di432Hm!tv$3!s+$!#?;$s!%#I<!x81!$[G$!$dD&Q!x{7eQ3SQ4vg02F;f0g05NKO2S;VQ!#U5$:k!$ck&;WQ;!$bZ,113w!|J+!|A%f0!$`6&;X!u^,1!zv$P4Q:5!%%y,php,6entryw!%&/%5rdrawf1O7S;Y!t60sQ4vQ;VQ2\!uT$WO2!&vJ+!tS%;XQ2\Q75Q;Y!sC0sO4Q1vQ1xQ1z!~V-!%2B&!%#l$!,AN%5QZS;Zf0O1!&wT%12!%2y$!{<6!sb1Q!s]%Q1Q!s^'S;[!%$_3;[O!%1x5!sm7N!tM0!u+0g05SQS;\!u$%SjS;]g05TfS;^!#K3&U]!%1&,;_O2S;`!%5k/g05VTS;aQ!sZ&!$2V$;ag05WPS;bQ:5O1!sC+3Q;UQ;aQ!s>+aQ!tM$Q;]f0Q;_O2!un$i441k!za$4g05XHQ1_Q;!+]U&g05Xd!%/yHQ:5O6O4!z<$!+^<';_!tU%!s8,1_!tT+!th'!z<$!wI+5g05Yf!sH1!+\S&2!$VT5g05ZD!,:6-O5Q;_f0O!#ll$d!v-'!s8-!x3&!tV&`!w~$eQ!'y^+5Zb!#II$8?O3eOZi453AB2!vC$5i463AB1!s3$6!#jq10!#gl2i472B4!sR$7i482B!~k%8!s^Bdi492!t?&9i4:2!t>&:!s^E;2I!t>%;i4<2I!t>%<!s^?!#j8$=2I!t>%=!#j81!sR6>2I!t^%>!sR?!t^%?3M!'zQ$4?i4@3M!'zm$4@!t`EA3M!'{Q$4A!sSEB3M!'|5$4B!sSEC2M9!sR$C!ubED2M8!sR$D!sREE2M7!sR$E!sR'1!sR<F2M6!sR$F!sREG2M5!sR$G!sREH2M!xn%H!sREI2M!wa%I!uREJ2M!x$%J!sREK2M!x#%K!y6Bso").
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
