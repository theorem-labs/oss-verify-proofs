(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanInit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 136 of its 978 lines of code are new or changed and 134 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/AS/AsanInit.v of this fuzz target, with its module paths changed; 4 of its 978 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StreamSim StepTac ShapeAlg AgentLib StartupAux RefLayout ArgvEnv
  AsanAcct AsanAcctShape AsanPlacement BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanInit () := KReplay.lz_vm "#&i=C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8AsanInit4Init6usp_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v'~!v'&hi!v'<3add!sC=pow!tl~it6len_avI!vE+!s<$5Logic3and00!tM~!tM&ev!x|@1!tP~it9gap_range!t5~it3uE0!w'82eq0!s@-!uv6!wHs=AsanPlanSound3APS2uE!us~it2E0K!t-q:AxSymExec33AX24expr02!u;wPlan2AP4V_S1!}]=div!tK~4V_S2!tK<6modulo!tN~6V_ARGC!t0~6V_ENVC!vb~4V_L0!t-~3V_W!t,~5V_BRKC45stdpp9bitvector;definitions;bv_unsigned!#6P=N!|7~!u~$G!y?~6e_atr8!#4]~t5u_sp8!zJ~4eadd!vC~6escaleC!#9f68eq_ind_rI!yb@2bv00C4ELinuxProcessSemantics5Riscv3Sem5alu64K!sN@5Instr5aluop!#=cs!#8W16edenot!t3~AX25mkAlu!t2~AX24mkMd!vvHmulop01!#<O~!#<O&1!y#E7mul_div!#4X@7Z_to_bv!#<?<mul!z}86!z}%!wCr?!ud,Sound4AX2S;!xU$_!ygw!t>8:mkMd!t=~!t=3!|9%_li!t=~!t=,7u_add64!t:~!t:/mul64C9!#6aqgentLib7u64_litK!#IG:!#DX<6of_nat!|W;?!s<2;StackLayout=block_pad_len!shWClaunch_string_bytes!snW?!tX%head_size!ud+5!uc$8PeanoNat3Nat!#Et&!t5V;!t5%items!w129Datatypes3nat!#Ub-!sE71C!sE;6length!sF,5Lists7ListDef3nthI!sb;4list00K!sFA1!#=~~rseq_zC4!wE&9micromega;ZifyClasses7rew_iff!sMB5mkre!#6s88iff_refl!siEappI!wR@0!sjB6!sj$!#L\34Znat5Nat2Z7inj_mod!sI>9is_nonneg!sK83N!sI?!}b+4of_N!t}69SatDivModCZ_mod!sn&!su'!sWBdiv!sW2!tN;>pow_po!tvD2lt!#VY74True00!s^<:pow!t&C7div!w3$!t/73not!s`<=mod!u4$bound!y'<:comparison!|Z>!sL/2K!uc=1!#8Aq9LiaFastAS9zify_doneI!xO5:ZM!{2,!u}$!tI$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'!}-7!su%5eKi!wg>4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_s!|F@4bool!#9t>!sF$1!t@A=!t@0C!zM<4fin!#hs<9mod_small!#;RA2K!t\@!|I03!w^D5Psatz06!sOK!tLO2!s{K5!sOK7!sOK4!z$>3Pol!#o:>1Z!vV8!u\;!{b7!#4/+3!sD@!v@7!~O38!|CE!#C@<6opti!#8=$!t7D7!}{I!#3\E!~FF3!t_F3!#=#75False!#6J7!wi;!x|D2!sGC3I!#Up~!#Up%0!#>^2Peano2lt!s>23Nat!#U2$!#J,T:auxv_count!#a5~t7usp_fi!t3~nit8chead_eq!t4~it9pad!#u3~!#u3%>!#M\$_bsb_sum!wd~it7lstr_!#oUx!t3+6bsb_!vS~!xp$RZ!wa~!wa'=!|C,_RZ!#c:~X29spli!#\?v!#lo2uxv!#AN<prod!#AN>!sF$!#Uh<3fst!sC=snd!uR~!uR%b!|N~it7!wk%u!{B~it8u_!wm%!#86J5StateApage_round_down_Z!#gG=in!sC=sub!tHQ>stack_max!#]g0!#VY46inj_lt!#^1>3mul!#WfC!sI5!u5+8min_spec!$+_8or!$0c~nit;kword_!v1$!#l6@6bv_add!w2K6BvBase;nat_to_word!#>^6add!#TurRef!#?'$8auxv_o!#^LC;!#^s%_rev!sQB3inj!sI68ZifyInst7Inj_Z!{2-!yI7!$7k5!yI3!w/$!tX@9and_morph!v^r7StepTac<!y/$add_na!#AV~it9not_argH!#XUF6I!#JcB0!#lyrPropExec3rd!#kQW<!#3w$to_mem!#LrC1!|pR8!wn$le8!|V|>read_!|[$wor!#zH;!#6l86VaSize!$,^x!yY+3inp!t/~it4Hhi'!#=C~t7u_e_sp!$3~~5!t/$!#RTD4!#Dj~X26a_base!$$T~X25saddr!$,Z~!t4$a_off!t2r!#{-76estar!#7/r!$Cf49elenZ!#~h~!#~h-5!t<$!t8~!t8+4fla!#}[83and!y>t!tR89kentry_ok!{b~AX26!t6%07!t5~!t5-2!#:PJ>Riscv!sE+8store_ok!#@PtoreOk?!t-'_of_all!|J~!|J%7u!#j9$!v-Z5wviewI!scJ<MemImageType7Segment!$<v<!tJB<find_s!sl%C!tQW<seg_writable!tTZ?!tO&_byte_a!tWY9se!$-n&!#~+;to_N!t'X8!t'$as!$Ag89False!$9ku!#GW1Mr0_below!|HsCatExecBvalid_argv_str_len!#B<~t4Hav0!$DHM5!#=l~X22e!$TP~6e_str!$Uw=ltb!$['=N00!#TW@5bv_eq!#Lsz9u64!#cR%!$+v;mul_1_l!#<A~!#<A&8u_sltu64!$FR~!$FR&5!t3~!t3+3!z9~8e!~2$1w!x&<6ltb_lt!#3^y?!#PX$rgv_ptr_k!#`GP7in!sb$!s\K3RunA!#BP$!#T0$image!uQz<cat!uP+!#U|V6ed_top!v1Uenv!s\R9in_execfn!#3+zCtotal_ar!#<x%!$FF$!#5&&!$Ao06firstn!#^-A:impl!#^/%!sPA6eq_i!#NSs!#ik5str1!|7{cat!$HI'as!zs{>!t5-off!z:Rkb_rseq!z:Ukernel!z:{E!#hA,_add_mer!~U|F!wo2_offse!#6>zC!#3k-!t9'!{N~!#{c$nw!$90A2!#9E@g!#GS87iff_sym!#j&Biff!#ca~!#:/&nu!#P0s!#3:1inp!#:^$!#=w}kw!#=x$C!#Gs?7Prelude6bv_eqbK!$f]C1!}c{4getr!w=~it2R0!#JL~X24ridx!xB~9init_regs!#p,E:!sJ<!$HJ$!$;hF!#Ka=eqb!#KC@4BvWf!#uT?eqb!#J7~!#J7&:ridx!#Ko1!$\a6eqb!$6Xt!t`8>!t`%oundtri!#nm~it<!$f/%!#mh$!uv>7eqb_neq!xDAD!$kJ%_obligation_1!#z?Bnot!#C6%!#8/<8inj_succ!v+~it=!|P+_nth!~l~AX26sr_ge!$jE~!$jE+!uH$ok!y`~it<model0_facts!#CqP8m_halte!#^K~it6!to%I!#F:PFdEntry!#d^L!s^%5m_fds!uFr!#go5fds_std!tkTti!sZR;vm_reserved!xLTvmmaps!$;H<app!#TZO!#f|%s!t`Z7vm_!t_%!uxSnoacces!s`R9m_vm_lazy!s^QA!s^$materializ!w@Tvm_limit!s]Q6vm_br!#YjQ<vm_start!saYmmap!#Qwv!~a$Acct:eager_usedI!}L~!}L$5cs_ok0!%8$~3NX0!vIw!#N4$IMIT!#72~t5SINV!$?W~it5argH!t1~nit5FULL!wM|7if_h!#Pzy!#mx&img_!%C+~!t0%hi!wM~it9brk!$RT|!#S7&BRK_ASLR!uA~it;a!#d4$init!#5`z7A!#{;%!#5]~3APS6allowA!w[~8vis_cos!$Ur~7BANDLENK!#9+~!#9+,!%VX~it<!#LP+!#J-s!#LO3!t6$!wa~4a_ss!$hX~X26s!$4%$!#[a~AX25s_log!xh~it:!xh$kn!xfu!#Q&8know!t:u!%[n5Mr!yy~2kn!#5~~!#5~$fd!#TLz!|7,f!#JZK2Fs2F!#LPQ4m_f!~H~P8a_tidse!%3Z82ex!%c5-!#y+1Forall!%c8~!%c8%=resx_!$BX&!tx3!$tk%e!#J5~P6n_resx!ua~!ua%9sum_size!xc~P:!vn$!$<O@3ma!#jq~3KHI!#7<~t:vto!%lY&!}$P=!#S8'_mi!$;{~it8mb!tpcax!#Y$Qpage!$jT$!#Mt}!|9v!}C0p!t0|!wb+=!|2,_lo!%Ob9x!%1U-!#5t8!%FZ>!$n\$e!siC!#F7~it7!#6[$!%$i~it8!t3$!$E[~!t4,sum!$qc=ax_spec!z\~5a_y!#UQs!#8x4:maps_matchI!#@o~map!#<H~P6a!#gY$!vN~!vN$7hole_ok!#c'~!t7$4seps00K!t6~!t6-!$+Fr>BackingAlgebra6ivs_wf!#8{vCeil!#MR$sp_ok!#zk'!#5[$4List2In!uU~bra5iv!uT~E!uT,_!s1$mod!$;|s!uH2!#x|$_!w}&!#>ZP!t,%top!}C~!}C%6in_ivs!#4g}5mki!&4?z!t1&7am_kindK!u<~!u<%3!t1~!t1&4!xb~!xb%8amap_den!uC~!uC&2!xd~7am!#vN$!#;Y~m!%lcN!}t%>page_in!#Jp$s!#J5V!#xuzInit8if!#R6|!#I++!#SE'_app!#9I69app_nil_!#]s~7a_totsz!vkr!|b'cement<ledger_spl!#o:s!t81;kHighMemB!%ig,!vr/in_app_or!$JE75proj1!s_7=!#LP$_f!s,$!z9{6!#QH$!#O&8or!#O&-!s@22!$Le8f_equal!#Jb~a_brk!z`~7a_eage!{k~P8a_!#vs$K!#vny4MInv!%jv,!yo-5NoDup!%Yr,!sB51!#xUz=page!sI$wedbI!us~v!#eR~!#eR%3hid!#>Y~!#>Y$in_gh!#yet!#xZ5in_sw!$Rjz8wrap_mem!#v:~X23e!xi$!u;q9!t2$Run39env!sP%!$8}Qsp_window!$,ot!#m'5!$M7%!s[$'!tx\!&-'L!sa%:vm!#O2$s!#?E+4Bool!s'$8orb_prop!$B1;4andb!$y0=eb!sa<9and!t+&!$`<<eb_l!%\S~it5atop!#4#~!#4#$<lazy_in!#[d~!#[d+;iv_disjoint!#@864incl!#kmQvdso!$Hi\!$k%%!s]Q!tA$top!$MbP;K!t:$Build!%lK4Lo!&B$%sym!t]QC!t]'!#XL-!#Dn8cl_appr!sD=!&3W$!tLO@m_channel_reader".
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
  Let SIMG := bsb.
  Let usp := bv_unsigned sp.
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#+3kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001TS10g0020S11g002NS12Q!s%|g0033S13Q!s%Lg003XS14O1O1S15O1!s$/S16O1S17!s8/8!sI1!s$US19p,3uspO2g004=Q!v?$5aS1:!s>%Q11!uS73Q!tt';O1S1<O1S1=O1S1>!s~'?!sx$6>S1@!sj'!sX&A!s6$!uo/!sB,BO1S1CO1S1DO1S1EO1S1FO2S1G!su%[g008?S1HQ10!sm$4O1p,4argcO2Q10!s2&!u+:!s%/!t?&IO1S1JO1S1K!s7%L!s,%M!s,%NO1S1OO2!tL$8ZQ!tG$g00:>S1Pp,4envcO2S1Q!tJ%env!tJ%MO1S1R!s^&:\!s^%Q1Pp,1G!tw&1G!u7'!sM&<CQ1Hg00=dS1Sg00>>S1Tg00>\S1Ug00@@S1Vg00A`S1Wg00CES1XO1!sb$DeS1Y!wx=N!uD%Z!wc'[O1S1\O2S1]O3S1^!tn$SQ1TQ1UQ1VQ!t-$EBS1_O1O2Q1Yg00FbS1`!t1'!sb$a!t9$KO1S1bO2S1cO3S1d!sr8GBS1eO1O2!ws'3S1f!sP8HdS1g!sP&!v|$3S1h!sP8JF!sM%2L0O3S1i!sK8Kf!sK%1WO3S1j!sJ8ME!u\,NfS1kg00OPS1lQ1LO1S1mp,4brk0O2S1n!uj$ZO1S1oO2S1pO3S1q!sz5OnS1r!tI&GO3S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!ti$^Q1y!ss/g00QMO2Q1:!s%'!xT/!zv$zO2S1{!{k+!zS+!z%%S1|O3S1}f0!t''HQ1dQ1xQ!s:%!s1%HQ1fQ1w!s:&!s1%HQ1hQ1v!s:&!s1%HQ1iQ1u!s:&!s1%HQ1jQ1t!s:&!s1%HQ1qQ1s!s:&qQ1sg00Ro!uP2TRg00V2S1~Q1oQ1WQ!{5%Q1~Q1A!s6$!z=$O2O2Q1{O3g00WTS20g00X2S21Q1mO1S22g00XUS23g00Y=S24g00YiS25!t4%[NS26Q!s<$]2S27g00^US28g00_AS29Q1oO1S2:!tO+3S2;Q27Q28Q29Q1AO1S2<!t]+3S2=O3S2>O2S2?Q!t4$Q!t/$!sI$eO1!s4-gO1!s-$r!s_%@O3S2AO2S2BO3Q22!v-'kQ1mf0O2S2CQ1|O3i201bpB0120Q20Q22Q23Q24!t;';O2S2D!s4'=O2S2EO3S2F!sy2!s\%f0Q2BO3O2!t%$!s|<!u3&O2S2G!t%'@O2S2H!ty4!s^'Ff0!s~I!~-$S2I!s9-!|&$S2JO3S2K!t-;!s/'G!t7$!t97g00`fS2L!s\$8!u-':O2S2M!t<-!yn$S2NO4S2O!t<:!vJ'!vi$P!tI+Q2KO3S2Q!u`:!tH2<O2S2R!tH-!{$$S2SO4S2T!tH>Q2Of0O3S2UQ!t::g00aPS2VQ1mQ1oO2S2W!sv@!th&f0Q2NO4Q2TO3S2X!t+;Q!t#&!z\$Y!t#GQ2W!t$$S2Z!t;0SO4O3S2[!t891TQ1`Q1:!t#1!sh,Q2Y!si$S2\O3S2]O2S2^!sS'QO2S2_O2Q1@Q!#?,%LO1S2`O2S2aO2!t+$SQ1Tf0!|V&11z!tJ$1S2b!tM7ZO2S2c!s4'\O2S2dO2Q2aO2S2e!sv+!s[%f0Q!tL$!t9%!uM'1!s~7GO2S2f!s4'KO2S2g!s`+!s{0Q2ef0!s{IIO2S2h!s4'JO2S2i!t{+j!s~5!s/'f!t/+!t6>g00b6S2k!t,'WO2S2l!s4'NO2S2mO2S2n!t>&o!t>3!vA+!v_,p!tP+Q2j!s<+q!ud?!tO,YO2S2r!s4'SO2S2sO2S2t!sm&u!tO8Q2o!ud+S2vQ!t<?!u99!tT%f0Q2m!sa'2u!sx+w!sx@A!sx>Q1o!sy$S2x!sr&y!t9,s!wg1S2z!t68g00bSS2{!}g$?!}\,2CQ1{!|u'f0Q2Fg00boS2|Q1V!|p$;Q2=O4S2}O6!~81FO!#<K$Q!s|&D!~Z4P!sH&!t+,Og00d_S2~!t+$8Q!#<',4S30!t13!#56%Q2E!~o%!t<-E!t<4U!t<4TQ!t7,!#<v+4S31!t7<T!t74M!t74X!t74Wg00fNS32Q1V!#6a$33!t19Z!t17R!t14[!t14YQ!t+&AO2S34!t++2^!sq+!s4&!#4x,!sh'1S35f0Q2eg00h=S36!tW$\O2S37!sp,e!sp0c!zP,2p!sq-f0Q2og00iiS3!#7q&2S39!uf,!|\&!~-,!s~0d!s~-v!s~2uQ3!#7n&2S3:!sy6uO2S3;!{Q%3<!t#0l!t#-w!t#11og00kUS3=!s1%m5S3>!sU$:Q!#Qf&p,5CHEAD!#Ij%2S3?O!w\&p,4STR0Q3?O3S3@eS3AQ3@Q!si$g00mOS3Bg00mop,4rseqp,2spp,3top!#H+$v!#H&$pp,6execfnO6S3CO1S3D!t2,1WQ3DO3S3EeS3FQ3E!t/%Q!t&$o1!sp;3S3GO1S3H!t|-LSTRQ3HO3S3IeS3JQ3I!ss-109!tw+!sz/O3S3KO1S3L!sq,!v2%Q3LO3S3MeS3NQ3M!sr/1=S3Og011`!ss22S3Pg012`S3QQ3Qg013?S3RO1O1S3!xN$TO1S3U!uw-GQ3UO3S3VeS3WQ3V!t6/3^S3XQ21Q1lQ1J!sl%Yg014>S3Zg014ZS3[Q3YO1S3\Q3QQ3R!#U7&vg015:S3]!sE&^O4O2S3_O1S3`!tM,2L1Q3`O3S3aeS3bQ3a!tN+Q3XQ3YQ3ZQ3\Q3R!s}&Q!sp'cO1S3d!sp/0Q3dO3S3eeS3fQ3e!sp1\!vB-gO1S3h!x&-envcQ3hO3S3ieS3jQ3i!sd5argvO2S3kO1S3l!sd-argcQ3lO3S3meS3nQ3m!sd&1kQ1m!zS%O2S3o!s[-utopQ3oO3S3peS3qQ3p!s[12s!sZ$r!sZ,3uspQ3rO3S3seS3tQ3s!{v'15ZS3u!yx&!#NU$!v5&RZQ!s?/3S3veS3wQ3vg017<Q3V!xy-1`!ug$PO1S3x!#5M%yO3S3zg017!#4L$!~N&O1Q1Tf0i221x!~R$2!s>-!tb%8!#Tl%f1f0O3O1i231y!sR$!#3+$2p,1G!zA%>!tP&O2Q3U!t#$!sz&3yO1g018fg019KS3{!tR'!wa%B!sR/!s]/{!x-+f0O1O2!s>'TQ3yg019j!sI$!s%$!sw,O!sz&3BQ1`g01:PQ3PQ3x!sr'xO2Q3SQ1A!wp'AO2OBO<O<f7O4S3|Q!vG$;3S3}Q!{R%~!#\8$Q3`O2S40g01;XS41p,3apcO1!sD%g01<;!s9'O2S42Q3}Q3CO1S43!sg'DO2S44!s?$cO1S45!s?'dO2S46!s?$kO1S47!s?'lO2S48!s?$GO1S49!s?'HO2S4:!s?$gO1S4;!s?'hO2S4<!s?$KO1S4=!s?'LO2S4>!s?$PO1S4?!s?'xO2S4@g01<YS4AQ!#Cv&4B!sG&2tO2!s1'!s?$C!s4'uO2S4DpB1000!s+%S4EQ4A!#]K-4F!#_o&!#c|$S4G!se&!sE%!#`6%Q1!t%$I!ss1Jg01=JS4KQ1n!#>_$4L!sV'n!td+!s?%M!s4'pO2!sl1NQ4AQ!#;D%!uk';O2Q!u?+3<O2S4O!s\/Q4K!u<'zO2S4PQ!u-,z!tH,{!t:3Q!s_-!uV$RQ4GQ!u\,]!sW3Sg01>;S4!#FK$FO2S4Ug01>cS4V!sX$AO2S4W!sf'FO2Q!s?&G!sq3X!sK'!sY$Yg01??S4Zg01?[S4[!t/%f1O3pB0000i242Ha!|d$4S4\Q4YQ4Z!si'!t'/!sF$]!vc$xQ1Af8O3S4^Q4Y!v]'yO2S4_!tU'`Q!uC%2!|>$aQ!u3+2`!u3+!y_%b!u61c!tQ&!ty%2`!ty,!ts'd!sH'C!tk1eQ4KQ1aQ1bO2S4fQ4I!u>'!s7$g!s4'c!vQ3hQ4AQ!#My%!tt'n!y1/2!yr$i!s\/g01@?S4j!t?,kg01@`S4l!#6'$Q1bQ1PO3S4mO1!s9'aQ1:Q2k!sB$cO2Q1`!sf,nO2O3!ta'og01A9S4p!sF%Q3>g01A`g01B!y4$q!xn'bO2eO3S4r!#ic'Q4!u2$VQ4n!t$&sO2S4tg01BlS4ug01CHS4v!tH,weS4xQ4wQ4j!zt0yQ!uC,\!uC&z!uC'!sP'!uF%\!{;$!}v$!u;,{Q4p!sw+Q!u&,\!u&&|Q1HQ4I!s=$a!s=$O2S4}Q4uQ4v!tX0~eS50Q4~!tp-zO2S51!tp-z!tp%52!tp9z!}^$Q!#jk+!sg$3!t~-54!t~-z!t~-z!t~%55!w&,53!w&%53!sE$O2S56!u-1!t,$7eS58Q57Q4j!#4k'59!u'-o!u'$!y7,n!t}'oQ1p!y7&!s^':!tz/;Q4p!sA%!tw-o!tw&<!tw-:!tw&:!sE$O2S5=!tw%!t#,>eS5?Q5>Q4j!{m+!tq+2a!vv&@O1S5A!s<'!tw'2aQ1Y!s\'O2!|9$!tt'Q4p!s@%!tq$beS5BO3!xb$iQ4VQ2o!s['!t^%!#X3&5CeQ5CQ4jQ!#@J&5D!vQ-A!vQ13x!vQ'AQ1Y!sY'O2Q3y!vN/EQ4p!sC%!t[$W!vF$F!t[$_Q4VQ3y!s^&S5G!t^&!tL+HeS5IQ5H!v>$!#;_%5JQ!v',t!v'1t!v'+u!tQ/K!v-$tQ2aQ5BO3S5L!tM$D!v&$u!sZ&S5M!v,'!t8'NeS5OQ5N!v0$!#:_%!tJ+3;!tJ0!sF&O2Q3<!wO1!s@$Q!wH+O!uk$<!wH1!#P'&5PeQ5PQ3]g01DkS5QO1Q3[Q5QO1g01EWS5RQ1T!s3$F5S5S!s3+SS5Tg01G7S5U!s;'GbS5Vg01HAS5WQ5Wg01HaS5Xg01IAS5YQ!sQ&Q5VQ!sG$Q!sB%eS5Z!#EV$JPS5[!xj$PO2S5\g01K3S5]Q!s<&!{'$^O4g01KZS5_O7Q!s}9Q!sx$Q5^g01L:S5`g01LaS5a!s<$!ss%!x`$bQ1mO3S5cO4Q5_O7O7g01MD!sz,XO2S5dg01Mff0f2!#7F$NXS5eg01O8S5f!#I1$!s6%Xf0f2O2Q5fO3dg01PD!uD%f1O3O4S5gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!x0$M!~T$!|R'S5hf0i287__arith!sO$8Q5heS5ii293H27!s:$9i2:3H26!s3$:i2;3H25!s3$;i2<3H24!s3$<i2=3H23!s3$=i2>3H22!s3$>i2?3H21!s3$?i2@3H20!s3$@i2A3H19!s3$Ai2B3H18!s3$Bi2C3H1!tP%Ci2D3H1!tP%Di2E3H1!tP%Ei2F3H1!tP%Fi2G3H1!tP%Gi2H3H1!tP%Hi2I3H1!tP%Ii2J3H1!tP%Ji2K2H!tO%Ki2L2H!tN%Li2M2H!tM%Mi2N2H!tL%Ni2O2H!tK%Oi2P2H!tJ%Pi2Q7__sat!t#&Qi2R!s7&!tE%Ri2S!s7&!tc%Si2T!s7&!u%%Ti2U!s7&!s{%Ui2V!s7&!t@%Vi2W!s7&!t]%Wi2X!s7&!tz%Xi2Y!s7&!u?%Yi2Z!s7&!u\%Zi2[!s7%!wK&[i2\!s7&!tx%\i2]!s7&!tx%]i2^5cstr!t2%^i2_!s5$!tR%_i2`!s5$!tr%`i2a!s5$!u:%ai2b!s5$!uZ%bi2c!s5$!t$%ci2d!s5$!tH%di2e!s5$!th%ei2f4cstr!s4$fi2g6heq_G!sD%gi2h!s6$RZ!s6$hi2i7heq_us!{k%ii2j8!s7$to!s8%ji2k!s8$argc!s8$ki2l!s8$env!s8%li2m!s}$L!t5%mi2n!s6%!tr%ni2o5!tU$!s5$oi2p9heq_CHEAD!s9$pi2q!sz$LSTR!s8$qi2r!sZ$W!s5$ri2s!sG$STR!t3%sO2!#_e2y!#M?$5j!#6`%k!#_e/r!sP$!#9C$z!#_e1AQ3=!s+$!#^v$!#]s$!#]+$!#\>$!#[4$!#Yj$!#X~$!#XF$!#Wf$!#W7$!#Vb$wQ3vQ3|Q3zQ3~Q40Q!#Qw,42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4=Q4>Q4?Q4@Q4AQ!#jn%!#GH&x!#GV/yO2S5l!#GV-Q4BQ4EQ4FQ4JQ4LQ4NQ4PQ4QQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4AQ!vK&!#@X&j!t1/5kO2S5m!t11aQ4cQ4dQ4eQ4fQ4hQ4kQ4oQ4rQ4tQ!#Fa%yQ4{Q4|Q4}Q!#E%$51Q54Q55Q56Q!#C3$59Q5;Q5<Q5=Q!#AO+x!#<h12x!#>40x!#>4'y!#A91x!#<h-5lQ4V!x~$!#A2/!#n\%5neQ5nQ5JQ5KQ5LQ5MQ!#>:'!v,'!tP+5j!tP0!sF&O2!v;$!tP/!s@$!tP,mQ4VQ5k!tP1!zX+oeQ5oQ5DQ5EQ5FQ5GQ!#A3$3]Q!#>G-Q!#>B%Q!#>=%Q5T!#<a8!#<x?\Q5]Q5b!#<U%!sSBbQ5`Q!#=&,Q5dQ5g!}$$!#4[$!#4p$!#;e$YQ4VQ1A!#;e'pf!}R%8Q5peS5q!s3$!#6B$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#3&$E!s+$F!s+$!#3O$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#3l$S!s+$T!s+$U!s+$V!s+$!#3{$X!s+$Y!s+$!#6/$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#5v$d!s+$e!s+$!#?e$!vo%!#?#$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#78$!vt%!#8/$!#5[7!#w:%A!#vz+S5r!#oP0!#wz$]!#5h+!#wz6!#}S+!se+S5s!#xt9!#6b$m!sx,5s!#6b1]fT!tz2!#y3'1]O2S5!#HZ&uQ!t}9c!t}95u!uh+!#~L2S5v!t}@s!t}-!#rI11cfQ!t}2!t7-Q1cO2S5w!t4&xO2S5!#3t$S5z!u'-!$BS'!u/15z!s/%f0!#~|+O!#|i9!$Ar'!si9!t0+!sv'i!sv1!s}=1G!szH!tN&!vy3!s~;!snC!$<j%5{!vL&|O2S5}!s3&~O2S60Q!$-O'5y!tq-:f0Q5~!tA75t!sM/!sP&xO2S61!sX;w!sX2Q5tf0O2S62!sX5!yB$5zQ35f0Q5yg01PcS63Q!x`$!#>q~!#>qT!#>8-!#>2$!#>>$!#>8-!#b;&6O3S64Q4`!#=j6AQ!{6'6!#jZ&5yO2S66!#>],zO2S67!#>]-S68!sb$!|#&6!#jd&5wO2S6:!sb-!we$;!sb1<!sb$!~e&6!#jn&5tO2S6>!sb-uO2S6?!sb1@!#?\5!#@$5j!t-,A!#={,!#V[0!sI+BO2!t<$!#V^'6CQ4p!sF%!#V^$6DQ1HQ6?Q4VQ5!#V^$S6EO2S6F!#>2&!ss'GeS6HQ6G!tS$!v?'I!tS-w!tS1!sI'JO2!vM$!tS,K!tS$w!tS,L!tS$;!tS$!#@s%6MO2S6N!tS'!ss'OeS6PQ6O!#BpJ!xt+Q!tw-y!tw1!sI'RO2!y&$!tw,S!tw$y!tw,T!tw$7!tw$z!s]$O2S6U!tt'!sp'VeS6WQ6V!#AX4p-0p-!#3n$!s%9g01QFS6XQ5Qg01QfS6Yg01RRS6!#X7%S;S6[Q1TQ3Q!s%CSO1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO2S6gQ!t?$Q!t:%6cO2S6h!s4&3RO2S6iO3O3g01SdS6jQ!tm'TPS6k!s1%U9S6!$+b$AO2S6mQ6iO3!s}0!ty+6fO1S6nO1O1S6oO2!su+UbS6p!s1%VKS6q!s1&lS6r!$Sg%S6s!ts'nO2S6tO3S6u!t5'gQ!se$Q!sK,dO2S6vO3S6wO3!s$%g01WJS6xO2O2Q!wA$Q6Y!sh'tQ6gO3!s7-i!sp'_O2S6y!sB0g!sB'eO2S6z!s^9`O2S6{O3Q!vU'Q!vP$Q!vK&!$X-C!s%~!s%F[O1!s$~!xo$|O1S6}O1S6~!s;&2S70!yJ'SO2S71!y`,!vZ$70!yt0!xb%q!s+$r!$-M$2S72!z5,6oO1S73O2S74!s]272Q6t!s:,g!sz1sQ!xE%!s:2hO3S75!s='y!x@1zO2S76!xm']O2S77!z:'!s$,Q!z?%!s$%!#M`&!s?$!#e,+X6S78!ts$!s+:!#N/%f9g01XTS79Q1Tf9O2S7:O4f9!sF'!s2$!sX14!sn'!sY$6O2S7;!sW/O4O4f2!t53!s625!sk07O2S7<!sk3O4f1!smB3!sF:!s}%8O2S7=!s}5O4Q!#h5+Y2S7>!#P78!#Q:Zg01YVS7?Q1T!{p$!#4,$7@!#QOG7@!#QO1S7Ag01Z9S7BQ5WO1Q!t}:!s=9g01Z[S7C!uAVcg01[?S7DQ5\!t\'6S7EQ!tW'!se?g01[fS7F!sp$bQ!v',5!v'%GO3S7HQ7Dg01\IS7I!ur$!sU%c!sU'>O2S7JO3S7KQ7@O3!tT'8Q!v&B!#V=\!tH&4O2S7L!wwIL!#VH2!woXQ!vwJ!vC'^!ty'<O2S7MO3S7NQ7DQ!vh9EO2S7OO3S7PQ7L!vh~!vh42Q1D!xa%Q!tC&S7Rg01\lS7S!sk7f;O6!vc]!{OW!#qb$bO2S7TQ!{U3U!w\J!ud+2Q1CO1S7V!ul%W!w[37TQ!{d%XQ7Q!wPe!vc:<O6S7Y!u&BW!zx$!uu%\O2S7Z!{'d!wFV7Z!w;4[!w;P5O2S7\!w-4ZQ!{}%]Q7W!w-N!wE;!{XFW!{H+^!x<D!suFT!#4-&!v'H!s[&G!u_+!ua~Q7!wt'S7_!uag!z7'S7`!udPM!s^+a!ug^!u:E!te-7^!t8G!zvA!ze%\!}2'?O2S7bO3Q5]Q!#~~%bQ1lQ1EO1O3S7c!xw3!w0X!t:%9O2S7d!x20!w8,!#8;\!uH%LQ7@O3S7e!t$'!u}Ae!#<$1O8O8S7fO8!s$7!#kg:i2t4__x1pB012ti2u4__x!$Hi$ui2v4__x!#]x$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$yi2z4__x7!s4$zi2{4__x8!s4${i2|4__x9!s4$|i2}4__p!tL%}i2~4__p!tL%~!#TrC!$5p'f1O2Q4Vf1!#V%%Q5@g01]PS7g!#Va%7h!#W;%!#f~$6O2!#WB'f:O2f!$92,!s|,2O2S7iQ4Vf!#cR'!sn0of7!sn/;O2S7jf4!sq7:O2f=O2Q4mQ!tb,k!sr%f!$2U&1b!sN$!$2K-1Hf@Q4Vf;!$<A%Q4z!sg-!$6F%f:!sg'\f;!t7%!sg,!tM$=O2S7mQ!$An&f>O2S7n!#^X-!s?&!u:$oQ4HQ!sE'S7p!sH0<O2S7q!$G#'fA!$B`17r!s?$:f=!}O$Q!%'4%Q19f>O2!$:k+1:f=!tV%s!$:t$7s!w'&!su/!s+h12t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~f0Q4IQ4sQ6JQ6BQ4nQ1aQ1cQ1]!$>^%5xQ5uf>f?fAfBfDfEfGfHfLfSfUp+01Zp+01[O!#t4$8Q1HQ66Q4V!#]]&O!#rP%!#uV~!#uV~!#uV~!#uVl3S7t!#q^'5y!$'x-5!$on,61!#r=05tQ63!#fG%!#l0~!#l0v!#k{:69Q6<Q6=Q!#j'I!#g%F6AQ6CQ6DQ6FQ!#i4$6IQ6KQ6LQ6NQ!#gq%!$$U3!#7o'!#aC+i!#`<9\O2!#\h/y!s/'!#[3$^O2S7uQ71!#[&/!s~'j!sS1\O2S7v!#\J277O3S7w!s=&71!#^0&6!tF$S7x!t%-!#[}-S7y!$&f'!#[i63!#YE%2O2!#Z153!sZ;!#Z#,3O2S7zf3!#Z#-S7{!s71O!#Z4'!#LpQ!#QBL!%>i'BO1S7|O1S7}!#Nd$~!#Dv&80!#@BA~Q5`!#F-+O7S81!#ELZ!#LTP;O2S82!#LT6LO3S83Q7~!#LT~!#LT'82!vJ+4!#G]M80O8S85!#G`g82Q!#GU&!#GBh!#G7$!uP-6!#G:f!#ZG'!wg$7!#G:G87!#G:68!#G&A!#Fz$!#Fr$!#Fj$Q!#E:-!#D2&!$W|%89Q!#BX'3!#BX+2O2!#D&00Q1Pf3O2!#Ab+6O2S8:!#@+-!#Ab%4!#Ab35O2S8;!#Ae+!#EF$!s<$<!#Af$8<!#AfJ!#A61S8=f0Q1a!$X+&]fDfEfQp+01Wp+01XO!$Ev$!#@9$>Q4V!#z;&O2S8>!#=6$!#@&~!#@&~!#@&0!#?|~!#?|G!$2Y+:Q5tQ5xO!$~c/5xQ!#@%+2!#@%1wQ63!#}u%!#@%~!#@%}!$+r$!#@/,!#@%$!$Cpj!#?iO!#?lGb!#?l%S8?!#>f&!#?-&7uQ!#st&!#?d:y!sQ,!#?b2vO3Q!#?H;!#?E7!#>o04!s6:!#?#$4O2f4!#si14!sn@7z!sW1f2!s40!$D`'!#?\~!#?\%2Q!#?L%8!#r`&S8A!#8TA@!#?L3B!#;#C!#gF9^!#;AAW!t9$!#bJ&!#fx\!#jGI8@!#j/6LO3S8C!#f#g!#?|PAO8S8DO8S8E!s]C!#>Snb!ui&F!#>SHF!#>S3S8GO!#>SS!#^7$Q!#39-89!#[&+4O2S8HQ4Vf4Q1b!#[u$!#[%&5!#[%+3O2f6!#>f,8H!#>_+7O2S8!${y/Q!#>C2A!#>C$J!#>C%J!#>CY!#XS$f0!#Wu$!#>I&cf>fAfBfMp+01UO!#W9$!#>F$:Q4V!$8-&O2S8K!#;X$!#>4~!#>4t!#>-~!#>-WwO2S8L!#>1$!#=[~!#=[~!#=[24AQ!$H8&8!%'J&5}!$[7/~O2S8N!z`/S8O!s_$!$H~%8P!sQ'{!s_0|O2S8Q!s_1R!#WlY4j!tv,S!$?],}!$?]0!sI'TO!$I&$!$?]'8UQ4p!sF%!$?]$8VQ1HQ8N!|8$~!|8+W!$?]&!sp'XeS8YQ8X!tP$!ug'Z!tP-{!tP1!sI'[O2!ux$!tP,\!tP${!tP,]!tP$Q!tP$|!tP+^!tP'!sp'_eS8`Q8_!#Ak5!$AA6!#5I/!s%A!$=,2!$7='h!#A&3uO3Q!$@+$!$<R=6!#>:%a!#BV%b!#Az&4!sV'u!t94!#Zb&!#[5%!uh$c!#C,,vO!$7w6!u14!$9''g!#\e'!$91'7u!u16!tk+!$:]'73O1S8dO2S8e!sB't!s/'z!s/'v!t~1bO2S8f!tT38c!$:m5{O3S8gQ!$:E4!uJ'!#DtH!#D86>!#Dj%>O2S8hO4f>!#E%/:O2S8if>!#DE/!#E\28!sY0<O2S8j!sY1!$:J,!tM4!sa-;O2S8k!t<26!#Ei1!uN<:!s_/!s205!s2-!$:k27!t`@=O2S8l!uC3!#_m~!#_m'2Q12Q7|O1S8m!|'%n!#A=HnQ5`!$ew+!#[:E!#G9^!$78~!$781!#]k'\O3!#GD,K!#G6P!#dMf!$?Q$8o!wVIo!vF~!vF<!t{&BO2S8p!v@$!vQ-PQ8o!#Jad7a!#J?+D!#c8a!w$3K!w$%q!w$'!t&_!$4c$!|L,!sr_!#h%$!tfj!{7%7!#L\,@O3O3S8r!wr$!v'%IO2S8s!t>K!$:\O@O6!udD!%1%+RO2S8t!#3\b!xtA!t8%!&'3&S8uQ5]Q8p!|vIp!t{-OO2S8v!t{M!wn@!$1~$M!wJ3!xKGr!|x$!}1-!s+-8sQ8pO3Q82O3Q7\!}G-!s$;!#QzR!s+$!%U9$!%Tk$!%qZ${!s+$|i305__x10pB0130i31!s5$1!s5$1i32!s5$2!s5$2i33!s5$3!s5$3i34!s5$4!s5$!$2J$}!#DqP!#SW'9O2S8wQ4Vf9!%=_&1HQ7qQ4Vf!%:L'!$0`'1:f8f9!$0_-@O2f>!$0\65!$2M$5!sj79f@!sj/AO2f7!sj-7rQ7n!#U'%=f@O3S8xQ8x!#O<+!#ko$9O2!#T\%:O2O2f<O3Q1HfHQ10f?!|A$!$/2+!{<%f?O2!sD&O!sD%0Q19fCO!%iH'!$1\'of=!t,+>!t,$!sb$!&,w%f@!u'$BO2fC!u/,!s+n!$/uY3!sb$31!s+$2!s+$3!s+$4!sJ$}f0Q1QQ8[Q8TQ5|Q1aQ3yQ3h!#WA$!%\D$!$r8%!$rL%{Q5~!$0V$f2f8f9f;f<fQfTf[f`fh!#o5+p+01ZO!#VY$8!vk,8L!$q9+!#o:~!#o:~!#o:~!#o:Yi352U9pB2135!s+/Q5x!#nn~!#nn~!#nn=5Q68!$/w0!#nzj!$/wE6QQ6SQ6TQ6UQ!$o-ZQ1!#o^9!#oH+7!#Q,&yQ7uO!#oH>!#Sl'!#oQ+w!#o=_:!s62!#n]';f:!#PU1:!sm@8i!sI/9Q1Tf5O2!sk1!$dd3!sV+=!t<3!#P~?!se-:!tD$!#Pr+:!t0;<!uF=z!sA3!$1^~!$1^%!$Y4%8y!#?`%S8zQ7Y!#Kh~!yV%F!$_%<!&Ky$<O1S8{O1O2O3Q8yO3S8|!#OHb7^!#G-:=!$^I^!$b-YCO2S8}!#DI/!v$23Q1=!ux%S8~!#RBP!#u]D!s=;!$6'I!$5x7!uE$8!$gge7R!vjBQ!#w3~!#w3@8C!$b-P!#v/D!uaAM!tI$L!#KB2!#u-+!#J>|!#J5$!#IQ%B!$SqITQ1HQ8:f:!$Rd2Af2!#F<$7jf8!#H|08If=!$S;4!$T'/<O2f9!#IZ68!#IZ$8!$RW&!$6q'7!$6q+8O2f:!sc17mQ4Vf=!#wg3<!#wg+8!#H?$!#wg+wQ!$RB+!sS%f9O!%x2$9f;!$Qk-!uf%;O2S90!#wg$90!#wgJ!#Hi~!sb%!$Qf+6EQ6M!$Qf+5xQ5uQ1aQ2s!$Ql+1c!#HC'!$Qi&Up+01O!$Qe$!#G1$8Q!#xw&!$QU~!$QU~!$QU~!$QUmO6Q5u!$Pz~!$Pz~!$Pz=!#H/4!$Q$~!$Q$1!#H/E!#55+!$O,D!s<%{!$5b\!#=U~!#=U38!#=JQ!#:o,!$GVU!$E&3!#3V'!$^=%!$E&&!$Do&!#3V~!#3V~!#3V~!#3VqzQ!$^2$`Q6!#:D$Q63!s1%!#3f~!#3f~!#3f98MQ8O!#3l/8PQ!$,-I!#3&4!#3`F8SQ8UQ8VQ8WQ!$+:$8ZQ8\Q8]Q8^Q!$&z%!#4tE!#UG9!#eGQ!s%=!$%J2!$$g&!s%M8dO1S9!%>0$92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<!s_%=!%DZ&!tQ&98O2S9>!s:17O2S9!#W]&!$,G48fO3Q8g!$%[-!#XA$!uT+!%B}1!&u4-!s%>!&xa@!sb}7O1!s$~!s$32S9@!w/';O2S9AO!%By09@Q9?!s:5!sY&6O2S9BO!%C@9!$1\$Q6hO3!wL7!vJe!sb_6!v<F!s$Y2!#_7'!zM,g01]mg01^Y!uw$3Q8{O1S9Cg01_:!vS,11Q6|!si$14!s9,!uF,3!usL!s%q!t=/!'$jc!s$D2O4O3!#4M89=O1S9DO1S9EO2S9F!~m3!zW&DO2O3S9G!zv076!{2$S9H!s=3!s\&5O2S9I!{T2!sE,4O2S9J!sE6vO3Q6{O3!xd2!sL%i!s/&!tz272Q9>O!%L'3!|\472Q!ta-9J!ug:2O2!}=3sQ8eO3!sm,6z!tp/!tv4!#8S09EO1S9!'&Z$9L!#7N+!tE2K!tE/!vM29!sB-!w959BO3S9M!uN4!sb%3!#8h21O2!t/-g!u@7!$>j1m!uI-R!#5A$N!tz2!$?6+~!#4X$i!sG28a!$Y{$!s:2!%V6$!vU49L!z}%!uJ'G!vS:<!wr7!sB&:O2S9O!sE5!yB46s!#7?-!$A/+!$@~'vQ8c!vE5!vM,!%Qf'!vX39@!v#/9N!t$,8f!sc/3!sg,!#mG09A!s/'O!s/'M!u2072!va/9N!#md'O!#mhQ!#NQ6G!#lx%AO2!$?c$:O4fG!sQ@E!sQ$7!#mM7!s+/8i!sY+C!sY$!$?S,!t1BG!sV$!$A10?O2fG!#nAU!sz'B!sz$!%Td&8j!ss1!t_BF!sc$!sJ'8h!tX3!se2!sM&k!sf+D!sf1l!tK23!tE5!up-@!up7!#oj~!#oj'!$AS%9P!$3'G9P!$ASh!tpM!#<X';O1S9Q!#3W$S9R!t}IR!%JZ,zO2S9S!#jSc!%JZU9S!%JZ1!#pBI!%JL39S!v5'=O2S9TO3Q9R!$CC~!$CC+O!w7H7O!$C3~!$C3A3Q1I!y4%U!s9&7|O2S9V!#smA2Q9QO1S9W!#vo%7O!$CcNA!uY~!uY4JO2S9X!tp$!#y:>!uA,!#t=h!#y/9I!#y/~!#y/&H!u_<9C!uZ%!%WFe8z!uZ;J!uZ~!uZ+NQ7DQ!#}yM!yih8y!vY$!#d9,~!%_\~!%_\/J!#3THJ!#{/~!#{/47~!z&-XQ7J!#g>N!%6_~!t_$!#8\-]!%6Fg!%VP,!%5Jc!#=K5JO1S9Y!#78$!$y[&!t2`9VQ7DQ!#@9+!sr`XQ!$P3+3Q!tv%!t#hU!ts$!ugh7L!sr$T!srK!$QuOK!$QuB9UQ5]Q!$Qj~1TQ!$QZ$9X!~oH9X!t`$!$QO6!%Z-9!s$=!$+[z3!$Og$!$O^$!$OU$4i365__x15!s5$6i37!s5$6!s5$7i38!s5$!tI$38i39!s5$8!s5$9i3:!s5$9!s5$:i3;5__x2!t:%;i3<!s5$!tC%<i3=!s5$!tL%=i3>!s5$!tU%>p!$-J,i3?4__p!s@%?!#jnq1HQ7o!%YG%A!$O'-PfG!$-/$G!&ls%Q52!%Y`'!$~C2zf;O2fI!$-u6BO2S9[Q4VfB!$QT8:!$/d-JO2fD!$0B1:Q4Vf6!sc7:fF!sc/KO2!$1#2!tR%EO2fN!$1]4!$Rv/LO2fG!sc7FO2fQ!$1k4A!sc/MO2S9\fH!sf-!tv/IfJ!sT%9\!%]c1!t2&L!w1%L!$1\3J!$1\+!u;&!sc5JO2S9]Q4VfJ!$2z3B!$2z+FO2fL!sf-9[!%',+N!$1e0Q9]!sf&GfMO3!s2&F!s2-H!s2-E!s2%Hf_Q10fJ!$Uc8!uw$!sD$!$Uc+:fJ!%Cm3KO!%^Q0JfKO2S9^!$3c%^!$3cn!s+}!$VPw36!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>p!$5[,!s8$?!$W:$!$5d$53!$WC%!$5m$6RQ4nQ5|!$5s+3yQ3lQ3hQ1{!%`m&!$W[2!%a#&~Q5z!$W[,!%a1-HfJfKfMfNf]f`fgfkflftp+01`p+01ap+01bp+01cO!#~~$8!xn,6!$9J%!#~+%O2ei3@3H33pB213@i3A3H32!s3$Ai3B3H31!s3$Bi3C3H30!s3$Ci3D3H!$&}$3Di3E3H28!s3$!$&H$!$'>~!$'>~!$'>Ci3F!&j9%!vN%Fi3G!s7&4!s7$!tt%!$'`~!$'`J2if=O6Q2hfJO6Q2ffNO6p!$Y\$2sfQ!s3,mfT!s3'!s+YQ2r!&hA~!&hAZ!&g`E!&PA;!$Z?i!$8X4!&a~%!{Q~!{Q^!&a6~!&a6J2l!yb$o!yb~!yb~!yb~!yb6!w4%!yb~!yb~!yb~!yb,dQ3:O6Q2cQ39O6Q2gQ36Q2IQ2J!sF%_!s6$GQ2K!s6%^Q!'YY$!'[K-]!'iX&36!s3&!sQ$RQ34O6Q2MQ33O6Q2EQ31O6Q2DQ30O6Q2HQ!'_|'!'s%2!s^$B!sF1eO1Q2@!sA%?Q2}O6!'sz/2>Q2A!tT$!'`z+!s9$4O6Q1}!va$35i3H2U!#MO$Hi3I2U!#Mj$If1f0O2n20010!s#$12!s/&pB012Pi3J2U!#NM$J!sR+1!sR;K2U!#O0$K!sREL2U!$x3$L!sREM2U!#NN$M!sREN2U!#OK$N!sREO2U!#P-$O!sR=i3P1!z^$3Pi3Q2H!#=t$Qi3R2H!#AC$Ri3S2H!#AB$Si3T2H!#AA$Ti3U1!|m$3Uo").
Qed.

  Definition R0 : bvmap 5 word := regupd (regupd bvmap_empty 10 (Z_to_bv 64 0)) 2 sp.
  Definition FULL0 : word -> option byte := wrap_mem inp mbase ph entryw sp rdraw.

  Definition model0 : Model :=
    with_vdso (vdso_run_init (ed_vdso rdraw))
      (init_model (segments_reserved segs) brk0 mbase sp lim inp).

  Let cs0 := init_acs_of RZ A.
  Let cs0z := init_acs_of_zero RZ A.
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


  (* their band's low end: in the model the stack reservation still starts stack_max_size (8 MiB) below sp *)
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&yFp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g019KS10g01_[S11g01a@S12f!s0$XS13g012`S14Q14g013?S15O1O1S16g01aoS17p,4rseqO1O2S18O2g00=dS19g00X2S1:g00OPS1;g002NS1<Q!s%1g003XS1=!s|%>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1Dg014>S1EQ1Df2p,4AUXWg00aPS1FQ1Cg00:>S1GO2S1HO4g00YiS1Ig00@@S1Jf1O2O3g0000g001TS1Kg0020S1LQ!tf4!s%ng0033S1MQ!s%N!v-&NO1S1OO1S1PO1!s$wS1Qp,3uspO2g01bnQ!v2$5aS1R!s>%g00mOS1Sg013^S1TQ1:Q1;Q1?!sd%Up,3bsbO2S1VO1S1WO2S1Xg006>S1YQ!vx&!uD&Z!s6$!u]/!sB,[O1S1\O1S1]O1S1^O1S1_O2S1`!yi$6[g008?S1aQ1K!sm$=O1p,4argcO2Q1K!s2&Q!x:3B!t,%b!ug&2S1c!sw$8ZQ!sr&Gp,4env!sm+env!sm%bO1O2!v6$dSQ!{7$>>S1dp,5CHEADQ1R!s%+g00b6S1e!s^$!z~$f!tk+S1gQ1eQ!s8$!t6%S1hO2S1i!t{1!v0+!xc$j!wl1kO2Q!t,&!{{$lp,2RZO2!s=&fp,1GO2!{F%1f9!uR-1W!uO&1W!t>'!wE+b!t3-!u`$0:\!sa/G!sa'G!w9'!v/&g`Q19Q1dQ1W!uz+!v6'!tA%p,4LSTRO2Q1f!te&iL!t#$Z!sA+g01k1!s:$RQ!v+,M!v2-!{a$m!tt/Q1W!s_$lU!tw-!v%$!tx$2RZ!ty2n;!ty'SQ!#4\-1S1n!tG$L!wA-!}0,oO1S1p!s2%q!w&$Z!w9+!uD$ofS1rg021NS1sO1g0230S1tQ11Q1dO2S1uQ!s4'!tO$uf0g023PS1v!s<%g0240S1w!s4%f0O3g024MS1x!s8,O4O3f0!sV'0m5S1yQ1uQ!sj'Q!se'!s8+f1f0O4S1zO3Q!sp'Q1z!sq$2i201zpB0120i211e!s1$1!sY$2i221pn2001122000120121120pB2122!u:%Q1rQ1sO1!tO5g024jS1{O3S1|!tH-!s7$}O4O3S1~eQ1~Q1|!sB$}!s[%6LQ1JQ1sf1f0f2O5!xA%f0!x>$f1g00>\!sH%O2S2!s=$!x<%Rg00NfS21Q1CQ1IQ1Jf3O2O2f2O2Q20O3pB1000!s+%g00bSS22Q1dQ20!sf$!t5$2O2S23Q1Kf3f1!t&-Q!s}/5O!sM$4f4!t+$!t#0!vk%f0!{l-3uspQ1gO2S25Q1hO2!~E-oO1S26O1S27O1S28O2S29g0281O6!ta&!tU$Kf2Q29!t_;4!u^$3O!sJ$3S2:!t`/Q1y!u\$8!sd,}Q28O3!zE%df2!s4$S2;f1!sR&1}O2S2<!sF&3Q1}O3S2=eS2>Q2=!sK%g029Wg02:W!tY%p,5mbaseO2S2?g02;4!s>'2spO2S2@g02;QO2S2AO2S2BO1S2C!tb'p,4VTOPQ2CO3S2DeS2EQ2D!t]'!vf,!#3Z&O2!#3\$S2F!si-STR0Q2FO3S2GeS2HQ2G!si'Sg00mo!~L&!tb$p,3top!#7<$v!#71$pp,6execfnO6S2IO1S2J!t,,1WQ2JO3S2KeS2LQ2K!t&/o1!sp;3S2MO1S2N!tw-LSTRQ2NO3S2OeS2PQ2O!ss-109!tw+!sz/O3S2QO1S2R!sq,!#9q%2RO3S2SeS2TQ2S!sr/1=S2Ug011`!ss22S2VQ16O2S2WO1S2X!u`-GQ2XO3S2YeS2ZQ2Y!sw+Q1TQ1UQ1Eg014ZS2[Q1UO1S2\Q14Q15!#<q&vg015:S2]!sE&^O4O2S2_O1S2`!t6,2L1Q2`O3S2aeS2bQ2a!t75Q2\Q15!s}&Q!sp'cO1S2d!sp/0Q2dO3S2eeS2fQ2e!sp02\!ul-gO1S2hO2S2i!wW+envcQ2hO3S2jeS2kQ2j!sg5argvO2S2lO1S2mO2S2n!sg+argcQ2mO3S2oeS2pQ2o!}/'!{l%3to!tL$q!xu-utopQ2qO3S2reS2sQ2r!s['@O2S2t!sP'3uspQ2@O3S2ueS2vQ2u!}<'15ZS2w!#HC,!v1+RZQ!s?/3S2xeS2yQ2xg017<S2z!xH$!xa'g00FbS2{Q1SQ2VO1S2|Q1ZO2S2!~\$~g017cS3!#6'$!#3B%O!#:6$i231xpB0123!s>-!tm%8HS31!s<%f1f0O3O1i241y!sU$4!s[%S32p,!#?G$!uM%!#?Q%2X!t,$!t$&2}O1g018fS33Q1!tV+!wi%S!sP/!s1/!#5V&1Sf0O1O2!t@'4Q2WQ2}g019jS35!sO$0!s}02U!t$'SQ2{g01:PQ2VQ2|!wj'|O2Q16Q1Z!t1'ZO2S36OBO<O<f7O4S37Q2~Q2zQ12fTQ!#L|$1>cS38Q1SfTO1!#?/$Q1nO2S39O2S3:Q3!tU+2Q1SQ38g02<NS3;fT!s\+!uI'TO1O2S3<Q18Q39Q!u>7g02=0S3=!uC,1eg02=PS3>!u5&36!#A@-Q1n!t/'nO2OBS3?O<fRO4S3@Q3:g01;3S3AQ1VO1S3B!#:E$Q1WO2S3CQ3AQ!~F$3D!s?&2`O2S3EQ3A!#BM13F!sa'!ut$GQ3AfXO1!s;'SfX!uS%Hg01;XS3Ip,3apc!sH'g01<;!s9'O2S3J!tJ$IO1S3K!tJ'JO2S3L!s?$cO1S3M!s?'dO2S3N!s?$lO1S3O!s?'mO2S3P!s?$MO1S3Q!s?'NO2S3R!s?$gO1S3S!s?'hO2S3T!s?$QO1S3U!s?'RO2S3V!s?$!vI$W!s?'|O2S3Xg02>3Q2?Q2AO2S3Yg02>US3ZQ1aQ38!s?'!|I%Q2BQ2?O3O2!#Fd%2AQ2?!sD0AO3O2O2S3[Q2B!}2%>;S3\!yv$_O2S3]Q38!vy$!zf$^!w/'_O2!s?'`O2!#>y-S3_!sK'!sY$`g01??S3ag01?[S3b!t&%f1O3pB0000i252Ha!|q$5S3cQ3`Q3!#Hc%!t'1!sF$dg01<Y!|_$Zf4O3S3eQ3`!vC'}O2S3f!tW'gg01@?Q!#4B&3hg01@!#K;'ZQ1GO3O!#3n%!sL$R!|i%g00De!s]'O2!s}$!#C8&S3ig01A9!sE%Q1yg01A`g01BFO2Q3^eO3S3j!wU$f!wX$}!tK&kO2S3lg01Blg01CH!te,meS3nQ3mp-!#4N-!#5a%QFS3og01DkS3pg01SdS3qg01RRS3r!sI%UbS3s!s1%VKS3t!s1&lS3u!#L2%S3vg01S;S3w!t#$4Q16O1S3xO2S3yO3S3zQ!sA&5O2S3{O3g01WJS3|O2Q2]Q3pO1O3Q2[!s0$g01X6S3}Q1dQ!s+-g01XTS3~Q1df3O2S40f5!s@+EWS41Q1dO1f5Q!sJ%5O2S42O4S43O4!s<+2O2O4f1!t#/!s@&4O2S44f5Q!so&O!s20O4g01F5S45!s7$g01Y2S46g01G7S47!s;'GbS48g01HAS49Q49g01HaS4:g01IAS4;Q!sQ&Q48Q!sG$Q!sB%eS4<!u@%JPS4=!vJ$GO2S4>g01K3S4?g01YVS4@!sA$<Q1j!w@$4A!tg$KZS4BO7S4Cg01Z9S4DQ49O1Q46!t?7Q!tV9Q!tQ$Q!t1&MQ1>O1S4EO2S4Fg01[?S4GQ4AO4Q4BO7Q!t2f=O2S4HQ4GQ!ui%28O2S4I!t0&S4J!t3Bg01FSS4K!tOV!w%%!#T4&S4LQ4?!te'?O2!tQ&g01\lS4M!sp7f7O6S4N!v$c!tW%QO2S4O!tR-oO2S4P!w24!sq@>!sf$H!s[&O8!s$'g01MD!s_,:O2S4Qg01Mff0f2!#3k$NXS4Rg01O8S4S!#7k$!s6%Xf0f2O2Q4SO3dg01PD!z[%f1O3O4S4Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#A9$:i2;4__x3!s4$;i2<4__x!#Bo$<i2=4__x5!s4$=i2>4__p!sl%>!#514!#7X$!~2%U!#Cq%4f5O3S4VQ2;Q!#`2/f5O2f!z9$!#;U$Q!#3B$X!sk&5!#9x0!s+8129!s+$:!s+$;!s+$<!s+$=!s+$>f0Q1cQ2h!#IO%!#Hm%!#Gm$fXf;fKfUfdffO;S4Yi2?7__arith!vS$?!tX&WO2ei2@3H14!s>$@i2A3H13!s3$Ai2B3H12!s3$Bi2C7__sat!s7&Ci2D!s7&!sU%Di2E!s7&!ss%Ei2F3z11!s3$Fi2G3H!s3&Gi2H6cstr1!#Y_$Hi2I5cstr9!s5$Ii2J!s5$8!s5$Ji2K!s5$7!s5$Ki2L!s5$6!s5$Li2M!s5$5!s5$Mi2N!s5$!tR%Ni2O!s5$!tr%Oi2P!s5$!u:%Pi2Q!s5$!te%Qi2R!s5$!td%Ri2S4cstr!s4$Si2T3Hj!sA%Ti2U6heq_G!s6%Ui2V!s6$RZ!s6$Vi2W7heq_us!zs%Wi2X8!s7$to!s8%Xi2Y!s8$!w}$B212Yi2Z!s8$!x>$B212Zi2[!s}$L!t5%[i2\!s6%!u#%\i2]5!tU$!s5$]i2^9heq_!#bq$B212^i2_!sz$LSTR!s8$_i2`!sZ$W!s5$`i2a!sG$STR!t3%ai2b!s8$VTOP!s8$bi2c!tE$ak!s6$cQ!#Xr$!#Wf$!#W%$!#V'$!#U<$!#TN$!#S[$!#RP$!#Qd$!#Q%$!#PF$!#Oo$!#OL$2yQ2xQ!#Jf$3@Q3:Q3BQ3CQ3DQ3EQ3FQ!#G^+3HQ!#GJ,3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ!#De&Q3]Q3_Q3cQ3dQ3eQ3gQ3hQ3iQ3jQ3lQ!#@l9Q3oQ3pQ3qQ!#@X&TPS4Z!#@c%9S4[!sN$fO2S4\Q!#@I+4Q3xO1S4]O1S4^O2S4_O3S4`!sm%Q3s!s+$t!s+$u!#m{$2S4a!sh&4]O2S4bO3S4c!sX'y!s/&!tK$Q!t;,6O2S4dO3!sN'!tQ+5!sz%eQ3{O3S4fO3S4gO3O3O3Q!#Aj8Q!#Ae3!#@I&f4Q43O4f2!#@f,1Q40O4Q!#@Z%!#:V;C!#=zf>O2S4hQ!#>yO!#>6BQ!#>1W!#=y-M!#>7'i!tc+!#=ac!#=V-<!t/+j!#=[PHQ4?g01\IS4k!s7$!s+/jg01[fS4lQ!#>y+!{#$mQ4iO3S4nO3S4oQ!sG&mQ4hO3S4pO3Q4IO3S4q!#>[3Q4QQ4TpB212!#7H$!#7]$8!#=6$!#=-$!#<~$!#<v$!#<n$!#<f;4UQ!#<P$4WQ4XQ1Kf5!#hF'f6!#rg$f7O2S4rO!#rv%!#<i$sO2Q28O2!#<[fQ4Y!u;$?Q1KfWQ29O2e!s7$@!s+$A!s+$B!s+$C!s+$!#6|$E!s+$F!s+$!#7I$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#7#$Q!s+$!#7f$S!s+$!v~%U!s+$V!s+$!#7u$X!s+$!t{%!#:%$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cO2Q2:g02>o!w0$f4!vs%Q1SfF!#sg$S4tfEg02@XS4u!#iu&g02A=S4vg02B8S4wg02BO!#ee34xQ13!#5l%14Q4^O1S4yO1S4zO1S4{fFO2S4|O2S4}O1O3S4~g00WTS50Q1DQ1FQ1CQ1RQ2@Q1SQ!sJ$2S5!s'$2!sG$!#S2$!#mQ06!#y%$Rf5!uA,G!uA%O2S53!sS%f0O2S54O3i2d1b!zN$dQ5!zN$5!#`y$!t&$53f0O!#E#$0!sE&1R!t[$w!s%${Q13Q4{Q4wQ2l!#6{,55O2S56O2S57!sI-g!sI/8O2S59O2S5:O1S5;!s}$|O1S5<O2S5=!tT/!u|%!u'%>!t_857O1S5?!s1$9O1S5@O2S5A!sk5Q1Rf0Q1S!te%fGO2S5BO1S5C!v?%D!uf9{O1S5E!t,$6O1S5FO2S5G!t,8!t0%!tO%HQ!s~'I!s~3eQ!sv&5O1S5JO2S5K!sv;Q1RQ5Ef0O2!s~&L!s~+M!s~<8O1S5NO2S5O!s~AQ5KO2S5P!v~%Q!t%+R!t%:!|%%S5S!s}<5PQ5OO2S5Tf0!sr%U!sr+!#t5'4!#t5$5VeS5WQ5VQ!#s%3Q2@!#r~35X!#r~25XO3S5YeS5ZQ5Y!#B{dg02D1S5[!|n9C!|n'B!|n,!#f3$5\!ua%]!v%,5T!vS,!sK&^O2S5_O2S5`O!#j{%Q!sY/!s%&f!t+'RQ2m!#Sq,5aO2S5bO2S5c!sI-h!sI/dO2S5eO2S5fQ5\O2S5gO2S5hO3Q!#l\7!w_$!#lW+32Q5]!tb$!wP$5]O2Q5`Q5hQ35!sd'!s%/R!#kp:!s1-R!sS'!#oJ$2D\S5i!s:%g02E?S5jQ1R!$$6$!$$V$e1m!sc$ei2f1n!s1$fS5kQ2@!s%$tQ5_Q5g!ta`5kQ5TQ5f!skdPQ5c!skdEQ1fQ!#ooM34Q4{!xn$!|?%fO2S5lO<S5mQ5KQ5b!t`:e!t`Fe!sS'!xp%!wp&Q5jQ1e!wk,!wf%!wa'n!u9&5mQ5JQ5a!uBR55!sZ$!#oV8EcS5oQ!#oV+Rg02FCS5pQ2lQ2mQ2n!#9P&!{n'!v4'!{|,qOBS5rO<S5sOBOBQ5OQ5e!vB`!ui0NQ5d!uiS8!sZ$!#tY6!ud1Q5pQ2gQ2hQ2i!u_4!uO%tO<S5u!uO%^Q5\!uOl!#tO&!s,%3<OBOBOBS5vO<Q!#ud-UQ18!#n6%SfUO1Q39O2S5w!#uT4Q3;fU!sL'!#uO'UO1O2!#uL&?O<fSO4S5xQ5w!#S#8Y!#s_-Y!xQ%y!#S6~!#S6-!vy7!s%$!#S<0!#Qj,yO3S5zQ4g!#Q;&!sP2!#Rw$4a!sP$!s:3!#RE-!#SG$vQ4eO3!#R@$5{!#R95!#R;I!#l'$7O2S5|O4f2!s7&6O2S5}!#lY3!#m;28O2S5~O4f3!#lY-!#RxC!#RVD26O2S60Q4G!#Ox&[O2S61!#j\mpO2S62!t0$P!s}h!#Pr$HQ4jO3!s}$!#Q74h!#Pi+60!wj$!s6,2!s6%IO3!#RPP!tE+o!tE0h!tN7m!#R9,!s8$61Q4L!#Xi%!sA24P!sA-n!s/$!#R[-!#RWXi2g4__x6!s4$gi2h4__x7!s4$hi2i4__x!sh%!#9h&!s%69!z_$f4!#At&f8f6!#B$'1Rf!$;>$!#B$&f5Q4s!#S2'9!#y%$8O2!sX/3!#O`,f5O2S63!#Ck&6!#Bq7f7!$Dq-!t+'Q1Rf8!s?2!sp%!$>P2!#T8Ig!s+$h!s+$if0!#is0Q2hQ2m!#P&$fkO1fY!#E}/ZO2O2fJfKfUO;!wa$?!#FN8Y!ua'X!#FN+!#ut$64!sA&!#FK&fQ!s9%S65O3!#Ui~!#UiKO!#io$!#Ukq!vG-4Q4tO2S66!u}-TQ5S!u}%7O3eQ5<Q3>Q!#T|%68O6Q5@!s8%Q58O2S69O6Q5F!s9'!yv$:O6Q5?Q5p!s9$6O2S6;O6Q5;Q5pQ57Q59O2S6<O6Q!#Sr$5:Q4|O2O1S6=!sI$!s6%S6>O6!t|&66Q51O3e!xK&5!to$?g00kUS6@Q51Q!#M{-!#MAiQ5[!$M{'!v@'!u#'!#Sf$TO2S6AO2S6BO1S6CO2S6DO2S6EQ38Q6DQ1YQ!$UM%!sG$!vc$GO2S6H!$/A'1GQ5hO2S6IQ38Q5hQ!sG%JO2g02FfS6KQ6EQ6HQ6IQ6J!#LR,K!#@f/!#Sd$dQ31Q1K!#FD%!#uY$!$9l&6L!u>$!$DR'!t5$MQ6D!#Lkb!#K~-6CQ5g!#DXQ6B!#LZ&!#DXE5:!#LB&!sSG7!#L&&!sSF!#K6$5lQ56!#J~&!s\4!$9N0!{\&!s\&5Q5aQ5r!#E|$9!#HM&!siP8Q5dQ5tOBOBS6NQ6A!#Fj&!slN!$;}+!#FM%<OBS6OO<!yQ,38!wH08!s='1Q38!yQ9P!y=&6OQ6GQ6!yZ'!zi%QO<O6!#GU%!#FRA!#FC|\Q1ZQ!|o%RQ!$8<'6F!$8<'6G!$8<16S!$7W%!$8#$6F!$8#+!um$5S6T!$7y/!sh0!sF$U!#ss7!$#Y6!s%@!#G~;!#t#,!s%24{O1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O2!#H$'!sz26Z!sB>WO2S6]!sE+5zQ4f!#Ab$!#IU9!u#56\O1!t0-!t#&[O2!tA:YO2O3S6^!#JN3!sE%XO2S6_!#JY4!tt-!sY3VO2S6`!#Jx4!#w1%{O2S6a!uy3!#xE$LQ1@O1S6bO2S6c!sX'zO2S6!#w824yO2S6e!#L,3_O3S6f!s=4b!t?,dQ3{!vs'!s$3!#L\3S6g!#L_=!$9`-<O2S6hf?!s5&>O2S6iO4f4Q5~!#Lq$!sS$5}!sI+:O2S6jO4O4S6kf1!t$<=O2S6l!$:V-S6m!sl+9O2S6nO4f3!sg<?O2f?!sd/of7!#yo,!sp';O2S6pO4S6q!#N-G!#x=V>!#x=0M!$i'$6r!#DH$s!$8s&6tQ!$7F9AO6S6uO7S6v!#Mn`!tX%!#y_&S6w!sug!#Pt$7O2S6x!t$+y!t$gh!su+z!suahg01L:S6{Q!#zO/ZO2S6|!u8&6rO2S6}!#NZ'S6~!#RzfjO2S70Q4GQ!xX,71!t$g<Q1[!yY$7!#T%$!#}u&S73!t,g\O2S74!t$$!yG+75!t$gOO2S76!v1$!yG+7!#V0`6}!#T^,!xK%qO2!x\&6|!#Ui%S78!t>+9!t>a|!~2-@O2S7:!t$+;!vBaF!#X?860Q76O3Q7:O3Q4mO3S7<!#Ybf!#[`%!#X/4!s+%!#Wo&72!#W}-74O3O3!w0'kO2S7=!sF,!s<%lO2!w=$S7>!sa00O3S7?!|u,7@!u6D!$02[7!$F}&S7A!#6[:BO6S7!#]HlFO3!$/^$LaS7C!w$$|Q1;Q1^O1!#\~5!t:WO!$GD/!sr,!#::\!u4+!#]~E4j!#]~<i!sA-p!}$%D!tu+!tV?7DQ6{Q!vN,C!#^a+!$2@,O8O8S7E!s71!$2Yag!s+$h!s+$ii2j4__x!sX%ji2k5__x1!#Ho$ki2l!s5$!#Ks$li2m!s5$!#qq$mi2n!s5$!#}1$ni2o!s5$!#LB$oi2p!s5$!$Ik$p!s+$>i2q4__p!sg%q!#IAV!#U&&f>O2S7Ff?O2S7G!s:&3O2!s0&!s=$H!s3&6O2Q38f7Q1eQ1Zf@!#]/$9Q1df>fC!#a@';f7O3S7I!s5&=f9!sA+BfE!s2+EQ1RQ!$}J&fA!#`0$!t8$ZfE!t#+?!#a1'!sc$2fFO!%$9&!sH&C!sH+!s%$eQ1ffAO2S7J!s3&B!tv%!%&y&lfD!#ad+fE!tF'!$L{/BO2fM!u{&Rf>fBO2Q1`!s7&Qf?!#Xc-1Rf!#~q8fA!#b~:B!s?7fCO2S7KO2O2S7L!#Ou$7LQ6GO!$8^F!s+e!#d6O!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$>!s+$qS7M!$Oj$3kQ2}Q2JQ1n!$vu%p,1W!$n'$2RZ!%,y+!#eB/1WQ1SfmO1!#eL'f2f=fAfCfGfHfLfMfSf^fafbfefgfhfiO!#c:$?!#^]3RQ5!wo+Sfl!wP'S7N!w?&N!w?&!#e7Gi2r!$PU%!$O8$ri2s!s7&!#3[$s!s+$!#eY~!#eYy!#a0'1!v6%51!v6'O2S7OO6Q4~g02GOS7Pp,2spQ4}O2S7QO6Q!$;F$!$;'%K!$v+%5!$$@&!$:G1!sF&f0!sE&0!#dW{KQ2@Q6D!~'%2@Q5hO2!#c4=6L!#ak,!#\J%!#|c'!#\4~!#\4?!$OaJg01QfS7RQ3{!#{+,{!#U3&_!s/'b!sA'yQ4d!#U5/!$N$C4!#T\+42!$gU0!$M{I!#P[D!#O+D!#L$E!#@s87A!$Ld1!#A'?HQ4?Q!#@$'O!$J^x23Q!$`?'6f3!#:<37!$`9$Q1Kf4!#v3%!#9u65!#9u:6!s?24r!s/%!#8k]!$`j$!#7O'Sfk!#7L-;fAfJfeO:!v5$?!}:'5!$KY~!$KYM!#6;z!#5J'1O2eQ6?Q!#6/%Q!#5u5Q1RQ54!$8N$7SQ1X!#5}9Q!$Fw$!sM$T!sM,!$Cc&!$H?%!su%>!sN&U!#;<&WO2S7V!sY3A!sY-D!sY$Q!sK5G!sK-I!sK;K!sK-M!sK;O!sK-R!sK;S!sK-U!u=&W!sN0!#8l{1RQ5`!tA&X!tA$!s<'h!s<&Y!s<%!#9&?7XQ7Y!$?4c`Q5hQ5v!}n$fQ5lOBQ7VQ7V!#o=%7VO2!#:&~!#:&k!s%A!#kl:!#jh,6]!sC4`O3S7Z!#k03a!#kD5d!s:6eO3S7[!t,'f!t,06c!#iy-!$cB'!#j>+dO3Q5!#j57!$bz@!#i/96l!#h?-f5Q!#hp%!#h$H!#fYD!#e&D!#c8D!#bXD!#<qD!#a;D!#`[D!#_eD!#_,a61Q4GQ!#^aK!#\s-!#[-D7DQ4mO3!#Y1/61!$7<1!#WJz!s+$j!s+$k!s+$l!s+$!$N`$!$N[$o!s+$!#Vd%!~#T7GQ7FQ38!$]L%Zf>O!#Uy+<fAO3S7\!s5&9f5O3Q!#U|'@!#V?,!#U$$!#Up&?!#NW$]!#Us'!%J|'f=!#A/'!sf$2fD!#Us2AQ!#Us4?!#Sx'!#Wh%!#Up+!#V%$7K!#W1'!t&$;Q!#B>7<!#B>:=!#U57>O2S7^!s7%fO2!t#$!uS%!#Tm~!#Tmhf0!#Ta_!#D;/2f?fEfFfJfKfQf\f_f`fcO!#CG$!$}{$RQ65!#>W+!#DQ~!#DQ~!#DQH!ud$7!ud-Q5<Q!$9v&!$9k&!$9`&!$9U&6<O6Q6=Q!$9/$!#@'$1!yl&X!#EB61D!%?F&1Q1CQ!$iy+Q4vQ4wQ4xQ5BO2O1O3S7_O2S7`Q54!#UI%4Q1RQ7!#AI$O2O2g02I3f1Q22Q1D!sr8!$9'$H!}o%aO1O3!tP,5!%V?%f!sC$b!#Ye%bQ7S!{q%012df0!$jU2!sl$!sX$cQ!#Vh&7aO2O6!uO07cO2S7!%N[%f1O2S7e!t0&e!u<$d!u<+Q!%[l%!$A{$!$kk1!u<-I!sU$!sq$!s`$Q1!#dk%f0!t5&3O2S7g!t5&gQ7T!u?+0f0Q7fQ6@Q7f!$d`+7!$d`$7heQ7h!$=`~!$=`6WO2S7iO2S7jO1S7kO2S7lO2S7m!u5$l!$5A$7nO2!#^rAW!v2%oO2S7pO2S7qO2S7r!sl$q!sl&sO2Q6KQ7mQ7nQ7rQ7s!#G[@!$=M$6MQ7lQ7q!$=Bk7kQ7p!$=BQ7j!sZ$!$=BN6NQ7iQ7o!$:gSW!vn&!$Y=+!v{$!$:s'7t!$:s?6P!vN&7t!$:S%!$:H/!$Zw$X!$Zw-X!$Zw&7u!$Zw8X!sL'!t`+XO!$Zw1VO4Q7u!#K68\!$Zt-\!s`$!#KBx6RQ6SQ6TQ!$:@j!$4-E6h!#H{/!$3w1!#^G%!$YY%6Q6iO4f?Q!$4#$!#Is1!$3]$!s1%of9!#^x/!$3e&5|f?Q6pO4!$3&~!$3&-<Q4EO1S7v!~>%w!#G,&6u!#G2D!$24m1<Q1p!tQ%x!#HXI!#a[D!$0fa!$0[$!v1,!#L~~!#L~%!t^A6!t^$!v>4!#{-~!s+$!#JbNB012qQ!#rWfp!#rW@afdfefhfjfkfl!#rWIo!#rW+y!#=W%y!#rWN!s+$!%Ac$!#rA~!#rA~!#rA'7f!ux&f!#rA+!#B='7fQ!#C2,1RQ7f!#B$2!#?O1JO2S7zO2O!#c?$!#D&$>!#Ai%4O2S7{!sv&{Q7U!#Ai/1RQ!%+w$7z!~`%|!#<S%!sv$!ta'!x?%7|O2S7}Q!#B_,1RQ7}!tl35;!tU,!xy'!%+p-LO2O1S7~!x{$8!#Ca&5O2S8!#uQ%81Q1RQ80!t$+!t~+5A!#H`$!t+1Q5A!t,,K!#Dr$O2S82Q!up-1RQ82!tz4?!tz5Q5H!st,M!t{$8!%aO$8!#Gw&6O2S85!t{&5!t%$4!t{6G!#Je$!t,21RQ5GQ5@O2Q!u{'6Q!uq26!tw4F!tw7L!tw,N!tw%7!sw%8!tw&7O2S89!t%&9!t%$8!tw6K!#Lf$!tw6P!tw%!uw':Q!um2:!tw4@!tw7Q!tw,O!tw%;!sw%<!tw&8O2S8=!t%&=!t%$<!tw6O!#Ng$!t,3TQ!uo'>Q!ue2>!to38!z]-5U!tM&9O2S8?!s_&?Q7W!tE0!%,i'O!|3$8!$c5%!uA$!t[8@!t[%AQ!uI2A!t[-!#Kj&>!#Kj$8BeQ8B!#Kjq!#Em+!tr4!uJ+_!uJ%CO2S8DO2S8E!v2&HO2S8FO2S8G!u9$F!u9$E!u9$S8!sD$I!#L&+!#8B6_!#8B'8JQ8!$Y-%!sn&J!v%+S8KQ6KQ8GQ8I!z>3!#KI1fO1S8LQ1eQ8L!s?/5aO1S8MO2S8NO2S8O!sI6dO1S8PO2S8QO2S8R!sI5!u$&1S8SO2S8TO2S8UO2S8V!u33V!u{&WO!#nZA8EQ8V!#Mtk8DQ8U!#oPcTQ8R!skdPQ8O!skdEQ8LQ!%0L$8N!%&_e!st&JQ8MQ!%-3+8Q!t%mNQ8PQ!%+e%8CQ8T!t%l!z;%Q8!&,Q&8!%c]%1d!sA,O3e!%+|%8XQ8F!zL$!sS%!}]$Y!#QrB!sY%8YQ8HQ8W!x,c!{B%8X!#v1,O<O6f?O4Q8K!#Rk%`!#Rk-`!#Rk&8Z!#Rk8`!sL'!#Rk'`!#Rk2^O4Q8Z!#Rk8d!#Rk-d!#RkH!#Re$!#Rq$!#w/_!#RbS!#w21!$c0'6!$2I&!#vq'6d!s8'[!#v[24!#w_+!%Z`+z!#va3!#vD:!$eR-7R!t='a!sf'`!so04\!#wR%!so&!$4U/!#y8$!$441!%/{?!#T=%nf>!#U:/!sC0i!sC0>!#Tf/2!#UX3!s618!#T{'!%0d;5|!$b=96l!tG;f>!sI'jf>Q6h!t0%!#V/[!$aF<@O6!$PRb!#U;-]O2S8[!$QQg!#V:0!#We%8\!t&g8\Q!$`N'6|Q7:!$STL!#Z/V!$RJ'!$RqF!ug%PO2S8]!$R|<!sL%mO2S8^!sL68\!s8%S8_!$U71!$:kA6{!t0&8_Q4m!$S@,!#XHC!$bfaiQ4GQ8]!yPhh!sr$^!srhP!sr$!{8h7:Q4GQ!$an'!sr`!$$b$!yg6!s+%nQ4pO3Q7=O3Q7>O3Q!$^d,!tF'g02JZS8`!t486uQ!s@:!{hXq!zDZ!|I+61O3Q4P!zO/7!$Zp5!#^[~!#^[?!#^U%i2t4__p!$ZW$t!#=EV!#Z\&f<O2f>O!$Ym&:O2Q7HQ38f@Q!$%|$;O2!#M,,!%gw,!$$a/?!$$a:>!s?27J!#M;$af!#xt$!$Dr$8a!#PY+!$'o'8fA!$&m':!s2-=!s2-AQ!$'f$!#Q2&!$':3<!$%}'=O2S8bO!$'=/@!tb,3Q3ZfJQ3!&`E'!sn&f<Q!s\$7^!%>9%f;!u/%!$'c%f<f?O2!sp%O2fKO!$&v~!$&vd!$X_%!s+$tf0!&bp$!&JV$1Q1Cf_O2S8c!#P,%c!u|&2@!&Vn$8dQ6bO2S8eO2Q3kQ1SfvO1Q2}Q2mQ2h!#eu&!#ej'1W!#en92@Q8cf2f?fAfEfFfGfKfLfRfgfnO!#cl$?Q3ZQ3!#[?&^O2S8fQ!tF%!wh18d!&XR$28O2S8gQ8!#bl%8fQ5X!zJ%!uY+8!yz&!$+H~!$+HEi2u3Hx!&#$$u!s+$!%n[w!v`&8?!vV28gQ!#[c+!%d4%!vG3?!vG&i2v2Hx!sv$v!s+A!t<&!#du$25!y?$!tD/29!#eA,!tD97g!we/!s~&!#]O%v!s+$3!$+j%!&qX$F!&qX%Q1HO4!%o8$g02K>Q2\O1g02K`p,4segsg02M<!&ZC&bs!~,$_Q4{O4g02N=Q2\g02N_!&O7$!%h8%dg02OW!sg,Q?g02R6!&],&p,2php,6entryw!t&&4brk0p,5rdrawp,7Hlaunchp,4Hlaug02SWfFfDO>!%Gc%EO2fCO6O9i2w2H!#lw$wi2x3H!&+l%!w@%w!s?'y2!s>&yi2z2a!xV%zi2{3H!s3&{i2|3H!&2I%|i2}2H!&2F$}i2~2H!&2C$~i302H7pB2130i312H6!s2$1i322H5!s2$2i332H4!s2$3i342H3!s2$4i352H2!s2$5i362H1!s2$6i372H!tF$37i381!|<$38i392H!x'$39i3:2Hj!s2$:i3;1!s=%;i3<1!s<%<o").
Qed.

  Lemma rseq_z_one : forall b, rseq_z b = 1 -> b = true.
  Proof. intros [|] H; [reflexivity | discriminate H]. Qed.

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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#$crp%1p%2p%3p%4p'2g0000g001TS10g0020S11g002NS12Q!s%|g0033S13Q!s%Lg003XS14O1!s$~1S15p,3uspO2g004=Q!v3$5aS16!s>%Q11!uG73Q!th5S17!sl$6>S18!s^'!sL$S19!s6$!uW/!sB,:!s,%;O1S1<O1S1=O2S1>O2g02U9g00=dS1?g00>>S1@g00>\g00@@S1Ag02V^S1BO2!u<&3g00WTS1CQ1@!u7'@Q1?!s+$6f0g01Vl!tN'2!uP:!s52!t~+;O1!s$ES1DO1S1EO2S1Fg02;4S1G!vj-!sD$HO2S1IO3i201zpB0120g00m5S1JQ1@g029Wg02:Wg00NfS1Kg00OPS1L!u#7!vd&MO1S1N!tR'OO1S1Pp,5mbaseO2S1QQ1GQ1KQ1Pp,2spO2S1Rg02;QO2S1SO2S1TO1S1UO2!vM%p,4VTOPQ1UO3S1VeS1WQ1VQ!to$Q16Q!y7'p,5CHEADO2p,1WO2S1X!si-STR0Q1XO3S1YeS1ZQ1Y!si%g00mOS1[g00mop,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S1\O1S1]!t2,1WQ1]O3S1^eS1_Q1^!tr'[g00o1!sp;3S1`O1S1a!t|-LSTRQ1aO3S1beS1cQ1b!ss-109!tw+!sz/O3S1dO1S1e!sq,!v2%Q1eO3S1feS1gQ1f!sr/1=S1hg011`!ss22S1ig012`S1jQ1jg013?S1k!xE%lO2S1mO1S1n!uw-GQ1!uF$oeS1pQ1o!t6/3^S1qg00X2S1rQ1LQ1NO1S1sO1S1tg014>S1ug014ZS1vQ1tO1S1wQ1jQ1kO!vZ'g015:S1x!sE&yO4O2S1zO1S1{!tU,2L1Q1{O3S1|eS1}Q1|!tV+Q1qQ1tQ1uQ1wQ1k!s}&Q!sp'~O1S20!sp/0Q20O3S21eS22Q21!sp1w!vJ,23O1S24!x2-envcQ24O3S25eS26Q25!sd5argvO2S27O1S28!sd-argcQ28O3S29eS2:Q29!sd'!|I%3to!tF$;!s[-utopQ2;O3S2<eS2=Q2<!s['R!sM,!~`%RO3S2>eS2?Q2>!{q'15ZS2@!ys&O1!v$-RZQ!s?/3S2AeS2BQ2Ag017<!x[$!xt'g00FbS2C!u_$iO1S2DQ19O2S2EO3S2Fg017c!td$!#5h%O1Q1@f0i211xpB0121!s>-!tg%8H!s9%f1f0O3O1i221y!sR$2!sX%p,1G!zA%J!tU&O2Q1n!t#$!sz&2EO1g018fg019KS2G!tR'!wY%[!sR/!s]/G!w~+f0O1O!t?&Q1mQ2Eg019jQ2G!s%&!sw,h!sz'[Q2Cg01:PQ1iQ2D!sr&2DO2Q1lQ1!xE+9O2OBO<O<f7O4S2HQ!vG$;3S2IQ!{J$2J!#;[$:>S2KQ1{O2S2Lg01;XS2Mp,3apcO1Q10Q2Kg01<;S2N!s<'O2S2OQ2IQ1\O1S2P!sL%Q1]O2S2Q!s?$!{b$R!s?&20O2S2SQ2IQ!zY%T!s?'8O2S2U!sX$`O1S2V!sq'aO2S2W!sX$!{q$X!sX'4O2S2Y!sX$dO1S2Z!sX'eO2S2[!s?$!y;$\!sX'DO2S2]g02>3Q1QQ1SO2S2^g02>Ug008?S2_g01>cS2`!sF'!y3%Q1TQ1QO3O2Q2_Q10Q1SQ1Q!sD0SO3O2O2S2a!s5$@g01>;S2b!wO$=O2S2cQ2`!tn$!zp$d!t|'=O2!s?'>O2pB1000!s+%S2e!sK'!sY$fg01??S2gg01?[S2h!t&%f1O3pB0000i232Ha!y\$3S2iQ2fQ2g!si'!t'/!sF$jg01<Y!yP$9f4O3S2kQ2f!vJ'EO2S2l!tW'mg01@?Q!|~+ng01@`S2!}S&Q19Q2KO3O!|n&!sO$6g00b6Q19g00De!sb'O2!t&$O3!t%'pg01A9!sE%Q1Jg01A`g01BFO2Q2deO3S2qQ2_Q2l!vE$E!sl&S2rg01BlS2sg01CH!tj,teS2uQ2t!tf$xg01DkS2vO1Q1vQ2v!}`$XTS2w!~S$O2S2xg01F5S2y!~x$g01IAS2zg01G7S2{!s;'GbS2|g01HAS2}Q2}g01HaS2~g01IeS30!xb%\IS31!s1%YVS32!tS$4O2S33g01JPS34!s9$!uy$g01[?g02X!vR$33Q!sC&HO2S35O3S36O4g01KZS37O7g01MDQ!t`&Q2~O2S38g01Mff0f2!vZ%NXS39g01O8S3:!z_%!s6%Xf0f2O2Q3:O3dg01PD!wn$Kf1O3O4S3;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z+$7!u,$!xx%FQ1Gf0!u;&<!xV$127f0!#F>%1i287__arith!sp$8!s_'!#H^'EO2Q1IO3ei292H3!sL$9i2:2H2!s2$:i2;2H1!s2$;i2<6__sat9!s6$<i2=7!s6$10!s7$=i2>!s7&!sX%>i2?2z8!s2$?i2@2H!s2%@i2A5cstr7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$!t{%Ei2F!s5$!t~%Fi2G!s5$!tO%Gi2H!s5$!to%Hi2I4cstr!s4$Ii2J6heq_G!sD%Ji2K!s6$RZ!s6$Ki2L7heq_us!w^%Li2M8!s7$to!s8%Mi2N!s8$argc!s8$Ni2O!s8$env!s8%Oi2P!s}$L!t5%Pi2Q!s6%!tr%Qi2R5!tU$!s5$Ri2S9heq_CHEAD!s9$Si2T!sz$LSTR!s8$Ti2U!sZ$W!s5$Ui2V!sG$STR!t3%Vi2W!s8$VTOP!s8$W!#?[$g00YiS3=Q1AQ1BO2O2f0O6i2X1U!sM$X!y9+!sV%Q!sQ$g02Xbg02ZGQ1B!yL$S3>O1O2O2g02[mQ!s4%!ya%!sh%g02]QQ1AQ3>O2S3?!sB$S3@eQ3@g02_<!tP$HQ!#J$%!#IC$!#H@$!#GQ$!#Fc$!#EY$}Q1|Q!#CC$!#Bc$!#B'$!#AT$!#A4$2BQ2AQ2HQ2FQ2JQ2LQ!#<?,2OQ2PQ2QQ2RQ2SQ2TQ2UQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2^Q!#9P&Q2cQ2eQ2iQ2jQ2kQ2mQ!#9]%1Q1OO1S3AO2S3BQ!#9Z'3A!#9Z+8Q19!s7$S3C!#9e13D!#9$%!#9P$3A!#9P+!#9J%3E!#9J/!sh0!sF$FQ2nQ2pQ2qQ2rQ!#7,%xQ!#6}1EWS3G!#4t%!#6s'FSS3H!#54+|Q2}!s%$~Q2z!s=830Q1@!#61%2KO2S3Ig01K3S3JQ35O4Q37O7S3K!sfB5g01L:S3Lg01LaS3M!s|,19O2S3NQ1PO3S3O!sy&O7Q38Q3;!zY$!~^%!~s%6!#>[%2K!#5T%PQ2`Q1H!vF$O2S3Qf!{o%8Q3Qe!s0$!#4c$:!s+$!sw%<!s+$=!s+$>i2Y!#4j%!#3P$Yi2Z!s7&!#3p$!~s%?!s+$@!s+$A!s+$B!s+$C!s+$!}f%E!s+$F!s+$!~3%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!}i%Q!s+$!~P%S!s+$T!s+$!}`%V!s+$WO3!|~+`g!}a$0_AQ1HO1S3RO2S3SQ1HO3Q1C!w,$I!x1$!vZ&f0O2S3TQ2_Q2`f0!v[$!vw,3SO2Q10Q16f0!s3%!v{%O2!#Ge%0!s{'H!s{/Q1IO2S3U!s|%Q1I!s]$S3VQ2_Q3T!sx%Q1If0!sx8!~m~!~mw3BQ3DQ3EQ!}F9@!}I3Q2x!}?-Y2S3W!}?V1Q!#@S/7O2O3Q3JQ!|`&NQ1LQ1<O1O3!}R+Xg01Z9S3YQ2}O1Q!tEX!t<%5O2!t:$!t&,ZQ!s}+!#3]VI!su$6!su&!sjY6Q3LQ!#3>'!sj;!#4PC1!ss'5!vo&!#48+!s$$8O8!#4@:!#B|,!|B&17O2Q1>!|T&5f1!|l/1Gf2!#4j%[!s>%2`Q3[!}:+3P!|8&3[!sM$!|90!#9@+!#Cy0fTfUO!#4]$8!sk$!}<$!}1&!sw'1I!sw3!#5wG!s+$Y!s+$!#5a~!#5a]Q3Sf0O6Q3?f1O6g02b!#?g%Q3SO3S3\eQ3\g02d:S3]g02dUS3^p,4segsQ1Ap,3Mr0g02fC!sZ$RO2O4S3_Q!sK8gj!sK/`Q3]Q3\Q1@Q2G!#6[%1O2S3a!x|&2Q1[f1O!s:$bQ3SO2S3c!#JQ&2iQS3d!t3&!t0'0aPS3eQ1P!xs$?f3O2O2f2O4Q3:!#O9&!s+%i2[1m!xw$[i2\1d!s1$\f0!#8B/!th%3aQ!tE'Q!t@2Q!t;'f4!t:>!t5%!t0%!#8S5!t4+10Q3bf3!#M,&!t;<Q1If3O2S3fO2S3g!tBL!t60!{6$g02jQ!t3&f2!t5'g!tm&3f!}P0[f3O1!{j&!#9p~!#9p<IfC!#[0&Q1[fC!y1%h!#:1~!#:1'!#_v%QFS3iQ2vg01SdS3jg01RRS3k!sD%S;S3l!sR$lO2S3mQ!s?$Q!s:&!#fR$O2!s6'kO2S3nO3S3oO3g01WJS3pO2!#;E&O3!#Ui-6S3q!u2$wQ1@f2O2S3rf1!s5&!x|$sO4!#;m&Q!#;h]!#Uj$!#o>%2S3t!s9'3!s9+u!#87%!#FD&Q!#;hA3X!sH+!tPG!#9G'tO3S3vQ!t>+!#9O'!#9ICi2]4__x!zf%]i2^4__x3!s4$^!x=+!{A&1f2O!#9M$!s7'!#9|+S3w!#8P&6Q3[f3O2f4!{j+!#9I2!s+$]!s+$^!|@%UO1fV!#9^%SfZO!ts%8!sz,1IfUO2S3xQ1[fT!|n+!#9T:!#9N5i2_!#HB%!u~%_i2`2z!sa%`i2a2H!s2%ai2b5cstr!#VN$b!s+$!#9z~!#9zL!#S<%gO2S3yg02l8S3zQ3f!#3f~!#3f<!#3W~!#3W1Q3iQ2vQ3j!#3/3!s%%lO1S3{O1S3|!y1%!sL-3|O2S3}!s:'mQ!#3Q$~O3O3Q3pO2!t'93{O2S40Q3o!sM'!#3u'!#3w+Q!#3r$3rf!s1+!s+%sf3Q!#Rz%O4!s2/!#4&b!#FN$!#3o'MO1O2S41!#GU&42Q!#HT_!#3Y$tQ41!#4iQ!u+Gt!tt+3!#5`M!sH;!#J7gv!uU'!sSAv!#Ix/!#6W$S44O8!#6`D!#6X$!#6P52K!#6N$!#CI$!#@]$!#6Z%2K!s5%!sA$3!#Ib34!#Ib/6Q1Gf5!sb$f6O2S45!#[l$45!#HT%!#6~1!s+5!#78CAfSfTfZf[O!#5j$8!#Tw,x!t<%3x!t<&!#78M!s+$_!s+$`!s+$a!s+$!#6p~!#6pQO2S46O6!#Cn0rQ1PO1S47!u|%f1!#7>$f0O2S48!wC&8!#;g%[f4!#cR$O2Q2oQ1?g02K>S49!$$2$4:g02ma!#F>/f!}2$Y!sG&;O3O1S4<!wt-!#ks$0Q!tP'!#;f%4O2S4=Q!tQ0Q4=!#Eg'!tR$1CQ!tB$N=S4>Q1tQ3eQ1sQ2KO2O2S4?Q4:!tv%Q4:Q!tt$Q4:f0Q!sS$f0O2Q49g02n^!sm%o]!#L,'!uz$!t1$1!#A7$3Q39!sL$30af0O1g031cg032j!s4&3i!$1a'!{V$2Ng034Gf0O1!t~$1O2Q4;n010!s#$20000Q4;i2c3segn10112100021012c00i2d1b!s=2d01Q!vb%i2e1o!vX$e!uU'?!sA$S4@g00bS!s9'!un&p-0f0Q2gg01]PS4A!t#%e!t#%!s#$i2f1e!sx$fQ2sQ4;f0O6Q4Ag035EQ4Af0O!#oP%!sK$;Q2oQ4@O1e!xV+1g035dS4Bf1!#=Z~!#=Z8E!#JB-E!w4$!#i9e!#=Z<1!#=]340Q3~!#<t:}!#<i8S4C!#<l2!s+%!#<P$f2Q!#Iv-4O2f4!#<l-!#=?4!sE-!sQ1!#=?B!#9mW!#I&&41O3S4D!#;^/!saBtQ3L!sg&4D!#KF,:!#>B$E!#_w'!#=Db!t1%1Q4E!#>CQ!#?d-!#_OY!v,S3!#=&/!#<{Ni2g4__x4!s4$gQ!ze/!#6T'3<f2O2S4F!#_F$`f1Q16Q4F!#Wk$!#=9+f4!#=T0!#=8+1Gf3!#_q$4G!s=%`!#XR&!#<zF!s+$g!#=$,!#6,%R!$D7&fQfSfTO!#{3$!#=-&1I!sM&QO2S4H!#8^%H!$G#&!#=;N!#=/~!#=/_O6Q4<ei2h2H!$7z$h!s+$1Q3yQ46O6O6i2i3Hdm!s=$ii2j2Hd!s2$j!s+$[!s+$\Q3Sf1!#`f$2O6O4Q3_e!#_V,_Q3T!#n~%S!#;h$I!#93$!#\Y23?f!#<Q$1Q4?!#\Q&i2k1i!x1$k!#^p4!sp:f2!so6!sj%!#>5%!#^R2!tr+!s_%!tn91If1O2S4JO2S4K!t'>!uk01H!sx$4BQ4K!tF&4J!|0-!#pw$2`!$+E'!#p{~!#p{~!#:W=!#pr1!#OX-!#8z&S4L!#8{Y43!#5<G!#7#&O7S4M!#6bf!#LfO!#6b-!#6^F!zW-a!#63%!y^$S4N!#5l+!s;%S4OQ16Q4O!#6f$P!#4Y%P!{1%!#5l4f0fQ!#5O%P!#nK-!#5K%!{N$PO2S4Q!sp&Q!#5KD!#nH4!#n<~!#n<X!#[@$4KO2Q3z!}:$!#zj~!#zj~!#zj;@Q!#C`,!|_E!{n-44!zVP4NQ!#c4%5f2!#SQ1!#=;$S4R!yU&R!#SJ>!zT/S!zT&RfWfX!#cE'!#TT/IfRO2S4S!t%&S!#S7A!#uw~!#uwuO2O6O2i2l2Hi!w5$l!s+$k!#<O4`eO4i2m3Hfl!sa$mi2n2H!s2%ni2o3Hs!$?C$oi2p2H!$0:$pi2q1!u5%qo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&{zp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001TS10g0020S11g002NS12Q!s%|g0033S13Q!s%Lg003XS14O1O1S15O1S16O1!s$9S17!sA;!s$KS18p,3uspO2g01bnQ!v<$5aS19!s>%g00mOS1:g013^S1;g00X2S1<g00OPS1=!ud-!u&&>O1S1?!s2%@p,3bsbO2S1AO1S1BO2S1Cg006>S1DQ11!s_/E!s6$!v+/!sB,FO1S1G!s2%HO1S1IO2S1JO2g006[g008?S1KQ10!sj$4O1p,4argcO2Q10!s2&!t='!s%5?O1S1LO1S1MO1S1N!t6%O!s,%PO1O2S1Q!t:$8ZQ!t5$g00:>S1Rp,4env!t5+env!t5%OO1O2!vr$k1!td$9Q19g00b6S1S!sH$!tB$T!tu+S1UQ1SQ!s8$!sx%S1VO2S1W!u,'3!u#-!y%0S1XO2Q1BO2g037K!sy%vg013?S1Yp,3Hvag0395S1ZO4!t\$:Q1;Q1@g014>S1[g014ZS1\Q1@O1S1]Q1Y!sl,5:S1^!s@&_O4O2S1`O1S1a!wu'!zC$S1!xT$cg00m5S1dg00>>S1eg029Wg02:Wg00NfS1fQ1=Q1NO1S1gp,5mbaseO2S1hg02;4Q1fQ1gp,2spO2S1ig02;QO2S1jO2S1kO1S1l!wO$=dS1mQ1ep,4VTOPQ1lO3S1neS1oQ1nQ1dQ1e!w<%!{-%p,5CHEADO2p,1WO2S1pO2Q!si'STR0Q1pO3S1qeS1rQ1q!si':g00moS1sp,4rseq!tj$p,3top!vB&!wx%pp,6execfnO6S1tO1S1u!t0,1WQ1uO3S1veS1wQ1v!t,/o1S1x!ss;3S1yO1S1z!t}-LSTRQ1zO3S1{eS1|Q1{!sv-109S1}!t}+!s}/O3S1~O1S20!st,!v6%Q20O3S21eS22Q21!su/1=S23g011`!ss22S24g012`S25Q25Q1Y!xx$26O2S27O1S28!ux-GQ28O3S29eS2:Q29!t1+!zJ%Q1[Q1]!sm'!t8&Q!z0&2;O1S2<!st,2L1Q2<O3S2=eS2>Q2=!su'a!sK/0Q1aO3S2?eS2@Q2?!tB1]!u?-AO1S2B!w&-!~%$2BO3S2CeS2DQ2C!sd5argvO2S2EO1S2FO2S2G!sg+argcQ2FO3S2HeS2IQ2H!sg'!{J%3to!tI$J!tD-utopQ2JO3S2KeS2LQ2K!s['iO2S2M!sP'3uspQ1iO3S2NeS2OQ2N!sO%g015ZS2P!xn&O1!v--RZQ!s?/3S2QeS2RQ2Qg017<S2S!w^$!ww'g00FbS2TQ1:Q24O1S2UQ1EO2S2VO3S2Wg017cS2X!tm$e!s^%O1Q1ef0i201xpB0120!s>-!tm%8HS2Y!s<%f1f0O3O1i211y!sU$1!s[%S2Zp,1G!yM$!uM$p,1GO2Q28!t,$!t$&2VO1g018fS2[g019KS2\!t['!wn%:!sU/!s`/\!x;+f0O1O2!tE']Q27Q2Vg019jS2^Q2\!s%&!s}+23!t$':Q2Tg01:PQ24Q2U!sx&2UO2Q26Q1E!t1'EO2OBO<O<f7O4S2_Q!vY$;3S2`Q1!z7$aQ10Q1RQ1BO2S2bQ2`Q!{Y%c!s?&2<O2S2dg01;XS2ep,3apcO!#9Q$Rg01<;!s9'O2S2fQ2`Q1tO1S2g!t$'uO2S2h!s?$`O1S2i!s?'aO2S2j!tA$!{,$k!tA'!{6$l!sX$yO1S2m!sX'zO2S2n!sX$!u4$o!sX'!u4$p!sX$~O1S2q!s?'0O2S2r!sX$!y^$s!s?'UO2S2tg02>3Q1hQ1jO2S2ug02>US2vQ1Kg01>cS2w!sD'!yN%Q1kQ1hO3O2!#<}$Q1jQ1h!sD0jO3O2O2S2x!s5$eg01>;S2y!w^$IO2S2zQ2w!uF$!{9${!uT'IO2!s?'JO2pB1000!s+%S2|!sK'!sY$}g01??S2~g01?[S30!t&%f1O3pB0000i222Ha!yq$2S31Q2}Q2~!si'!t'/!sF$2g01<Y!y_$Ef4O3S33Q2}!vH'VO2S34!tW&35g01@?Q!}G'36g01@`!uu'EQ1RO3O1!s6&2UQ19Q1SQ1Eg00DeS37!s`'O2!t$$O3!t#'8g01A9!sE%Q1dg01A`g01BFO2Q2{eO3S39Q1KQ34Q2wQ2V!sl&S3:g01Blg01CH!te,;eS3<Q3;!td$^g01DkS3=O1Q1\Q3=!}s$XTS3>!~i$O2S3?g01F5S3@Q1e!sE$Y2S3Ag01G7S3B!s;'GbS3Cg01HAS3DQ3Dg01HaS3Eg01IAS3FQ!sQ&Q3CQ!sG$Q!sB%eS3G!xy%JPS3H!td$RO2S3Ig01K3S3Jg01YVS3K!sA$4O2S3LO4g01KZS3MO7S3Ng01Z9S3OQ3DO1Q3A!t:7Q!tQ9Q!tL$Q3LQ3JQ!tM&bO2S3PO4Q!t,%QQ!t$&g01FSS3R!sn9NQ3QO7O8O8g01MD!sK,!w<$Sg01Mff0f2!x0%NXS3Tg01O8S3U!|3%!s6%Xf0f2O2Q3UO3dg01PD!v1%f1O3O4S3Vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x!#7j$6!sr$0Q1Rf0O2S3WQ10f1!uh$!}k'R!tL$1!tw$bO2!||1!{}$6f0Q1af>fQO3i277__arith!t=$7Q1KQ2jQ1cO2ei282H7!s>$8i292H6!s2$9i2:2H5!s2$:i2;7__sat10!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>2z9!s2$>i2?2H!s2%?i2@5cstr8!s5$@i2A!s5$!tO%Ai2B!s5$!tR%Bi2C!s5$!tU%Ci2D!s5$4!s5$Di2E!s5$3!s5$Ei2F!s5$!tO%Fi2G!s5$!to%Gi2H!s5$!u7%Hi2I4cstr!s4$Ii2J6heq_G!sD%Ji2K!s6$RZ!s6$Ki2L7heq_us!x,%Li2M8!s7$to!s8%Mi2N!s8$argc!s8$Ni2O!s8$env!s8%Oi2P!s}$L!t5%Pi2Q!s6%!tr%Qi2R5!tU$!s5$Ri2S9heq_CHEAD!s9$Si2T!sz$LSTR!s8$Ti2U!sZ$W!s5$Ui2V!sG$STR!t3%Vi2W!s8$VTOP!s8$Wi2X2H!vb%X!yg+p,2L0!yj$!#D,%!ym$S3XeQ3Xg00<C!sQ$m!~d$0>\S3Yg00@@S3Zg00A`S3[g00CEO1O2Q37!#BF&!#PG4PO1O1S3\!#NC'3]O2O3S3^!t/+Q3YQ3ZQ!sx$EB!sx&Q2T!s{&3]O2!t$$LO1S3_!sd%`!sd8GBS3aO1O2!#P=&3S3b!sP8Hd!sM&envcO3!sJ8JF!sJ%2L0!sH:Kf!sH%1W!sG:M!v?'!#FJ&4brk!w>$1Q!v2$2O3!s\5On!s}&G!#=2$!wa%cO2S3dO2S3e!~x%3^Q3!#D|$<Q1gO1S3fg00`fQ1gg00^US3gg00XUg03:WS3hg00aPS3iQ1g!#UT&O2S3jg03;C!tK$aO2S3kO3S3lg00YiS3mQ3Zg03<dS3np,2RZ!sZ%oO4S3pQ3TQ3fg03>FS3q!#VP3S3rQ3oQ!t?&RO2S3sn010!s#$20000S3tO3S3uf0!uC'KQ3`Q3dQ!s:%!s1$1KQ3bQ3c!s:&bQ3cg03>cS3vQ1<f0O1Q1<f1O1!wH'<f2O1!#GX$!#>#&ff3!#6A$ff3f!w<$S3w!#6=$!sI,2f1!sI%2f0!w_+<f3O1!sA$!#>9'xQ3w!sB&4O1!t$$!sB&g03?Af2!tJ%f0n20!ue'1!uf$000i2Y2b!#Gl$Yi2Z2b!#8S$Zi2[1n!s1$[S3yQ!uR43xpB112Y!s+$Z!s+$[S3zf0Q1gQ3pQ3tg00WTS3{Q1eQ2TQ1S!z2%Q3lO2S3|!s4'oO2S3}O2Q1DQ!#\9%NO1S3~O2S4!zY$!#Kh%f0!sY'tO2S41O3i2\1z!tr$\Q!t6%3T!s+$q!sP'jO2S42!s4'kO2S43!}t&4O1Q1R!xn1!t:+!u#%f0Q!th$!tU$4!#DL$!t:,!sk+!sZ0!tQ+f0Q!t:A!t%=!#^6'!t$9!sy'f0!t,Sg03?eQ3o!zZ&0Q1R!sN%2wQ3}!sT$O2S44Q3r!|Z$T!tN5f0!tAG!w7&TQ3ff0!}'$!|x2O2O3f0!w|'}!ua/f0!sj%3}!w72!sM-!w`%!sE'!#Nm$!u?%T!u?'g01Pc!s3%Q!#\J%!#[e$!#Zd$|Q1{Q!#Y%$!#W|$!#W3$!#Vl$!#V4$!#UQ$!#Tz$!#TW$2RQ2QQ2_Q2WQ2aQ2bQ2cQ2dQ!#O?,2fQ2gQ2hQ2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ2uQ!#LU&Q2zQ2|Q31Q32Q33Q35Q!#Lb$!{o%5Q!#LW'3~!#LW'40O2S46!#LZ/47!#Ku%!#LE$3~!#LE+!#L?%48!#L?/40!#L?149Q36Q38Q39Q3:Q!#J#,Q!#Iz-Q3?Q!#If%!#Gu;!#G,<!#H7@g01L:S4:g01LaS4!tM$!#HG%EO2S4<Q1gO3S4=!#HO%O7S4>!#HQ&Q4>O8Q3SQ3VpB212!#C#$!#?X$5!#Fa,KQ3WQ2w!z-&!#F\-1O2S4?Q2wf1!sB&!#FY13}fTO!#Cp$7Q44e!s0$!#E&$!#E?$:!s+$;!s+$<!s+$=i2]!#Ez%!t_%]i2^!s7&!tj%^!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#Bm$E!s+$F!s+$!#C:$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!#Bp$Q!s+$!#CW$S!s+$T!s+$U!s+$!vb%WO3O6Q!#iy%4O1!||$g03AGQ3}O1O6!#5k&RQ!#4d1!#3i&40O2f0!}j21RO2S4@!#36&sO2g00kUS4A!sp$!}m~!}m}45Q47Q48Q!|V9!|S1g01EWS4!{q'!|]'R!#QTUIQ3JQ3I!{x&!sSD4:Q!|M-!|=;!#8v+1RO2Q46O2S4Cf!#IS$7Q4C!{aH!s+$]!s+$!{K~!{Kf2O6i2_1bn0112_0102010!#M5$_!s+$XQ43f2O6Q42Q4A!#;Q+!zh~!zh~!zhOQ!zcn!#7p$!#Ii'4D!zsH4D!zsU!t2'Q2w!ws+!#@u&E!{,,E!{,%!{#/X!s+$!{,~!{,~2O6Q3|g03AhQ3jQ3k!s8$!#6c%pO2g00iiQ3lQ3oO2O6O!#T<%i2`3_H!#Iw$`i2a2U!#7T$af1f0O2n201100001012!#CS%!sF$Xi2b3_H!s3%b!sSEc2_H!s2$c!sR=i2d1a!te$dQ1mQ3fQ!#Ob&CUQ3gg03E:Q3hg00_!}=+O1Q3[Q3aO1O3Q!#P-+3O2Q3tO!#QR$!so-F_S4F!#PS+4G!sL$S4HeQ4Hg02>og02V^S4IQ3_Q!sQ+g02@XS4J!#{6&g02A=S4Kg02B8S4LQ!#vS$!s%06O1S4MO1S4NO1S4OO1S4PO1S4QO1S4Rg01aXS4SQ4R!#w6'2S4TO2S4UO1O3S4Vg02U!#rB%!#TJ%4IO2!$+3%3!#JW&!#XE$!#<p&19f0Q3_O2S4W!xm&4VO2S4X!#H%-3f!#Rr&9Q1iQ1:Q4UO1S4YO2S4ZO2S4[Q3f!sy+!#XU&!s}$\!s}%f0O2S4]!s|&_!#>K%4Z!tY,4\!#>;-!#~&2Q1i!#~#34^O!#~#14^O3S4_eS4`Q4_!#6gdg02D1S4a!uQ+Q1i!uN&bQ4Z!#T]'4b!v9'9Q1!#@c$T!#4m-cO2S4dO2S4eO3S4fQ!#vY7!ur$!#vT+2ZQ4b!t%$!u}$4bO2Q4ZQ4eQ2^!sd'!s%/9!#uh9!s1/9!sS'!#yG$2D!#uU%g02E?Q19!|}%O4O2i2e1m!s]$e!s+$[S4g!uX$iQ2MQ4YQ4dQ2[Q!#w=K]Q4U!sZ$!#vx5g02EcS4h!#v}+19g02FCS4iQ4R!vk$!xy%!{W$jQ4TQ4c!sq;=0!sn-Sg02=P!sk&4j!|K'!#=-+!s~%!wq,kOBOBO<S4lOBS4mO<!#<[~!#<[/!#MiS!#;Q=g01\IS4nQ1!#nT$H!s/$!zw$oO3g01[?S4pQ!sG+!s/&H!w',qg01[fS4rQ1eQ4qQ4DO3O3S4sO3S4t!#<}'!#MZC!|-%W!#3p$!{j%uO3!#lq+iO1S4v!s]$7Q4f!#<UL!#<Ik!#:{%!#<Kk!#4~'Q4ZO3!$+C%Q4[O2S4wQ4AQ4Z!#56%!#4TiQ4a!#@_+!#76$xQ2wQ4Z!#UV%yO2S4z!sJ-eO2S4{!sJ$e!sJ&|O2S4}g02FfS4~Q4xQ4yQ4{Q4|!#4[,!#3S0!#^L$eQ2YQ10!#3@%!#>Z$!$'r&5!#J7%Q4@!#4i%!|`%!sw'2w!#3&/w!sw,2w!sw%S51!sz3!#5\&4mQ40Q40!#5v&!sT$3O<O6S54!#GI~!#GIN!#4B$1QFS55Q3=g01SdS56g01RRS57!sD%S;S58!u:$MO2S59Q!s?$Q!s:%26O2S5:!s4&1YO2S5;!}B$5<g01WJS5=O2!#3/&O3!#|p-6S5>!sp$!s+$!#Hn%f2Q!#}-$2O2S5?O4f!#I1'O4!#ZOC!#I3E!#|R$!$@#$!$C+$5@O2S5A!#3<'!#|R]!#4a'5AO3Q3JQ!#[B$4<Q1=Q1HO1O3S5B!t8g!#5d%8O2!uL$L!#}a&5C!s},!#LP[!#6A,!ud@t!#L@1O8O8!#]RBi2f4__x!#kz$fS5!#~:$eQ4?!}j$9f1!xi%EQ1JO2!s:$8f!#]u-Q19f3!#7S$5F!#M1$5F!#]~2!#}e1!s+$fS5Gf0Q1BQ1ifDfYfZO!#{a$7Q4}!#MX~!#MXE!#85s4zeO2O6Q4Vg02GOS5Hp,2spQ4UO2S5I!#Mf+m!#HZ&O2f0O6i2g1!sp%g!#H'%!#Ge%0!#G_%4]!$9l%!#GM1!sF&f0!sE&\!#9=u0Q1iQ4Z!y,&i!#8y$5J!#8R=50!#DE,!#82,!#Al~!#Aly!$17%!#@mN0f0Q4u!{}$126Q!#@X'5J!#@X~!#@X~!#@X/!zQ+ZO2eQ!#@M|4zQ4}Q!#=M~!#=MO5DQ!#4w/XfY!#4w~!#4w~!#4wJS5KO6Q4VQ5I!#kr$!#4F,Q19Q4]!#J7$5LQ1C!#4N9!#I[$!sM%M!sM,!#4Vy9!tF$!t;$N!#T,&BO2S5O!#4l%9Q4!#L<%5PQ5OO2S5Q!#4w@5NQ5P!#Se_4g!#Et+1T!#Q'$OBQ5OQ5O!#F#%5OO2!#5w~!#5wBp-0!uS355Q3=Q56Q!#Eh&TPS5R!s1%U!#V2$!ve$S!#E\%4NO2S5TO3!sW+UbS5U!s1%VKS5V!s1&lS5WQ1?O1O2S5XQ59!sY'Q5:!s/'R!s+$!t%'!#]t+5YO3Q!#Fi$O3O3Q!#Fe8Q!#F`-!s+%!#F\$4O2S5Zf5!#FZ+f2!#G/15!sW05O2S5[!sW/O4O4f1!s[4!sU%3O2O4!#GWqG!uo%\!#F=g!s|%?O2S5]Q4pQ!s}i!#HN$!s+&!#Us&!t:&!v`$^O3!s?,5]!x%$!#Gq%XO2!#I&$!uh,!#Yl$5_!tiK!#H?U4DQ3JQ5^!t1&g01\lS5`!sX7f7O6S5a!tV/!v&FtQ4q!#KR%!#Kc'_O3S5b!#I,&8!#I,F!#H}$i2h4__x!#d7$hi2i4__x4!s4$ii2j4__x!sV%ji2k4__p!#Rv$k!~4610Q1Rf4!#dS&f4f5O3!#5p%!$O]%T!sE%!s0$!x+$cO2!wn$f!$SH,!$2k%5O2f8!#6Y'19f4Q4dO2!~y$!s5$f5!#J?;!#JE1!s+$h!s+$i!s+$j!s+$kf0Q1QQ2B!$@5%!$4U'BQ1if;fHfSfUO!#<a$7Q5Q!#BA~!#BA~!#BA0Q5NQ1C!#B>%!#<t0f!wI&4XQ4]!#NG$4]Q19Q4X!w=$O2O2g02I3f1g00bSS5dQ3fQ4V!sa-]!#kG%2O2S5e!#O4%eQ5L!ws%012_f0Q4[!tA%!s[&w!s[&!}S$f!s[&f!tH$w!tH+Q5!#Yo$!#ZU$K!#G3$!s^%3O2S5g!s^&gQ5M!t;+\f0Q4Z!#Dv~!#Dv~!#Dva[f\!#Ro~!#Ro~!#RoM!yZ&ZQ!z,/N!$5W$!x_p!xS&S!t@,!z<%AO2S5hO2S5i!tM$h!tM$S5j!#5&'4eQ5h!tk&hQ5PO!|+$kQ4~Q5iQ5j!#5;&i!#Ce-4dO1S5lO2S5m!se/19Q5m!#AX%nO2!#E9@4ZQ5m!#E9b!#q>-5lQ4lOBS5o!uA$h!#E<&!uv$p!#eD?52!sY&5pQ5NQ5n!#Fye5mQ5o!#Fy,O<O6f>O4Q5k!#Fk~!#Fk=!s%%!uH0!#eb&Qf!#E[&!#eJ'U!s+$XQ5:!#ET'!#G?'Q5;!sV-:!#El'!#En>?f!#Ey6!#D{&4Q5ZO4f4!#E{,3!#EV-!$A6Y!#@l96O6!#XNC4:!#Ci/5_Q4sO3Q4qO3!$/},!#End3!#D&'qQ4p!s<-2Q5@O1S5rO1O2!#DE~!#DE$q!t1'!#C}-g02JZ!uQV!v]8!#G2'q!yG$4o!vh+!wn;8O6!#fhH!s+$f!s+$h!s+$i!#D;$i2l4__p!#<`$li2m4__p!#E%$m!{x91Kf4!$F%$!#Cb$1!#Cb+!{F%mQ1ef3f4!$[>%!#DE+4O2f7O2Q2vQ2wf3!#DJ'5cO2Q3_O2O2f9!#g^B!#D?3k!s+$l!s+$mf0Q2v!tE'9!s%'iQ1UO2S5sQ1VO!$Q^$2Q!yM$1S5tO2S5u!#8^%!sM$v!#7V%v!$+[%!uM%0!$|I&5v!s7%Q!#8m&!sV$F!#EY'iQ5vfCfHfZ!#EW'!uh$!t1&TO2S5wQ19Q5s!ul&!u&,5uQ5w!tM&w!tM:w!w/%!#FQ~!#FQ3i2n3Hx!$:B$n!s+$!$8vq!vA&5!$2X$!$27&!w}%x!vE4!xF%5x!x>%5tO2Q!#Dr+!vU:g!vU&i2o2Hx!tD$o!s+%!#EF%o!#:?%!$45%t!$3o$g02K>Q1]O1S5yg02K`S5zp,4segsg02M<S5{!%1F&bsbO2Q4VQ4RO4S5|g02N=S5}Q1]g02N_S5~!$~h$!$4K&S60!$X-%1dQ3T!$Y<$mQ3TQ3rf0O3S61Q3TQ61!$8}%4G!$Wo%1!$Wo73Q1mQ5yQ5|Q!tC$Q5~!sV&2!sV8!tX$i2p3Hw1!|N$pi2q2Hc!s2$qf1!tZ+Q3U!t'%!tR&oO3!~l+!sK'q!#|u%6!$rj$Q2w!$al$!$Ub%63Q5!sw+q!sA%S64!sR$S65!sL%Q65!~y$f!#P+'g03HC!t$%f1!$ak6!vg$!$3?%!tb&6!$+c$e!s+$[f!%<~2f2O3S66Q!$Be+!$em'!$Gcq4ag01a@S67!$2l'2EO2S68!tK-!%%[$69Q2X!$3e%67Q1:Q2wg02<NS6:!$3Q34kQ2EQ2FQ2GO<S6;!#pQ~!#pQ`!#[}VDQ4:!#|3,6<!#=j'6<!$YCF!vy,!|^$!s5-1!$Y332FfQ!$Y3'69!#U}~!#U}~!#U}-68g03Hc!#4Q+R6S6=!%@u&p,2php,6entryw!#4g%5rdraw!#e#'8Q!zo-1;Q1]g03JJS6>Q6=O!}n$?O2S6@!vz$!$C/&!%CT%3K@Q!t=HO6S6AO2S6BO1S6C!$Z5%S6D!#4s&!#6d&Q!#6_%Q!sU%E!#6_'6F!#5='g03L>g03MbS6G!t0+1Q!u%&g03N]S6H!s3'OSS6I!s3$!uk+5S6J!#5g$S6K!#4b&L!s/'MQ3yQ!$mi&6JQ3og01dS!#@{$!%@N'!#?X+!%GX'2!$-]&!%Ga$5O!%Lk02!$]^&MO1!$IJ$2!s:&T!%9d$O2O3g01f9!$&Q'!$Ei$Q10!%CX$1!t/-3!%Ik$!t'+O2g00:\!sa/G!sa'G!$?q+O2g01g!%1p'B!u>+!uO'!tA%!%C{%!#Cr&3g01lU!t&-!u4$!${|$RZ!t+/Q1\!#</$6N!s1%Q67Q1Y!yq%!#9&$O!#Dg&Q1:g03PKS6Pg03R7S6Q!%Bq,f1O3O1O1!tm$!%C;01Yf1!%C1%!#6$+!%3\,6Rf0!tF/Q1^!tc&SO2!#8Hs!#Vn'!t@&YO!%7w'RO2S6T!#8<4Q6:!sQ$RQ4@!s/+O<f>O4Q6T!sr$M!#9,-1:Q6?O1S6UO2S6VQ!zk,Wg03RVQ6@Q6LQ6V!#I:$f1f1!#5S&!$;&+!}x-!#TP+6C!zX$40O2Q6KO2S6X!t}9!#:656?Q6!%?l&6UO2O<g03S!tX%XQ1dp-0Q6X!x\$!s1$LQ6XO3eO3O6S6YfGO4S6ZQ6!vZ%8Q69Q6;fIO4S6[Q69!#;%0`Q6PQ!y60Q6SO3O1S6\O!%?~%!vE$\O1S6]O2!#;\2`Q!#4'$^!sR&6CO2S6_!#;uB`!w?&`!s]'!wH$a!#<6&`!zV2Q6S!%Jb&6b!tf0bO1S6cO2!#avdp-0!$^cD!#s}X4:!$fH-!#<x%!#QE92O6!#=8Ak!xd$T!zJ,!#l;&!~[$6]Q19Q6c!}v/S6dfK!#=:+dei2r3H!%6+%ri2s3H!%6J%s!s+$!#=&$^i2t!$o8%!#du$ti2u!s7&!%5i$ui2v!s7&!%61$vi2w!s7&!$gj$wi2x3z!$p1%xi2y3H!s3&yi2z6cstr!%7J%zi2{!s6%!te%{i2|!s6%!th%|i2}5cstr!#?A$}!s+$!#NI[~4Hav!tG%~i303RW!t4$30i313Hl!s3%!tW%!#Ndqi322HlpB0132Q1]Q6N!#6Q/55Q1]!%Mf%!#6Rt!$Xk+:Q4LQ4L!|v%f?O2S6!#~M-6f!$F;$6gO1S6h!#8{%6eO1S6i!yq,S6j!%/++9Q6j!#7B%kQ!s?$!$Y/I6hQ6k!$WFQ6g!sZ$!%O@6!$WA0Q4iQ6fQ6j!sSLeQ6i!#6}&iO2!#7I5OB!#9T+BO<Q6j!uq$!sY%j!$,G-S!xK6@f?O3O2S6l!#:p+:Q6lO1S6mO2S6n!#:xA6lQ6m!t='mO2!#;$&n!#;$%6WQ6YfKO4!#8S2MO4!#8P3!#7u/6^Q!#7b2!#71%fIO2S6o!#6z/oO1O2!#8+56`Q6a!s`'!ul'NfM!ul%p!sj0p!sj%!$O$m!$?4Y!#b#-3LQ4DO3S6qQ3IO3Q4pQ6q!$?ML!$b]'9!#S?+O2S6r!$vt$6r!$YI-!#Ba%f\O2O1O!#3y$7!sj/!sI,[!#Bv0S6s!sw&sO3!#N5$!%Dp$!#7k/!s+$!%IO$u!s+$!$A'$w!s+$!#Zb$y!s+$z!s+${!s+$|!s+$!#6b_!s+$~pB213!#6L/!$Z_y1:Q6P!z%&2!#@R%!#Fc9!sL'f1O3!#Fm7e!#7D$i331t!s1$!#\Y$!$Y+%i341ln101134!$yI$21134134!sR$4Q6NQ6RpB1134f0!%d0'Z!#Hm,!#BS3!%bb&3O1S6tO1S6u!u1$a!te/g03S!$k~&!%Bm%!%A'+!#K4&4STR0!%Ge'!yA,v!$mk$3fQ4JQ1gg03ULQ!#ON6Q!#OI%Q!#OD%O4S6wQ4K!#DW5!#R&%!w0$S6xO3!$mn+4]!%78+_!tG/!$N4%Kg03W3S6yg03XYS6zg03YO!sv%1!#Qa%!tkG6!$r{$!$o5'!$`L$JQ1gf0Q6x!$s3$}!$o/16v!}]-!sX,!to1Q6y!%mA-!t]0!%lS23efn!tY&4KQ!x/%{!#5D$|!$p6,!u}6!#<t&}Q6zp,2kb!t'3O3S6}Q1s!sF/!t]IS6~O2S70Q6tO2S71O1O3S72!wj0!#St+!#W%&6}O1S73O2!s3$~O1S74O2S75!%kY%!yh+76!#eX'77!$s~871O1S78O2S79O2S7:Q!sP%1eQ79!wI+f0Q!sr+!$sR075O!$s9175O3S7;eS7<Q7;!sM'!to$=!sP'1WQ74O3S7>eS7?Q7>!$mM&:Q!%qU4!vI$3S7@O1S7A!t=-LSTRQ7AO3S7BeS7CQ7B!t='3O2S7D!sP'!#W^%73O3S7EeS7FQ7E!#BwA!t_&!z9$!x7/O2S7GO!%m]17GO3S7HeS7IQ7HQ!%m:,Q2P!y,,O1S7!%nA,2RZQ7JO3S7KeS7LQ7K!#D'+79!w8$!#9[,!$ub$9Q73!vl&MQ6uO2S7NO2S7O!sU$S7P!#CWJ79Q7O!$&Uk78Q7N!#DMQ71!sZ$!#CxH70Q7M!#DMK}!vD$DQ6~Q74Q7=OBQ6tQ6u!#Bo&u!%m=%BS7QQ76Q76!yO'6!#DH,!#TP$!#T@5!#Bn6!#Bh&6tO1S7R!#S:&!wh$S!s?$!}l$T!s?&!z`%U!s?$!}x$V!s?'!xJ$WQ2`Q!{X%X!s?'AO2S7Y!#CR&!#CL-!$jth!s%,!$L+0!$+1&V!s+$W!#3c'ZQ!$Jo'!$JiGZf2!$'\,!sC+[!$'gQ!$&%E>O2S7[Q!$w6+!s=%FO2S7\!$vw$!$%}2!#EMD!$w{'!$$W'5qO3S7]Q7[O3O3S7^!t@,!sP0b!sP$Q7\O3!tK/!$$ZYjQ!wt2!#7H$3!$#K$!#?r,!#3B'f!#BB$9f2f3O2f4!#Qk$!#9J&5E!s<$5!#90-!#b,&!$#x?jf0Q1aQ6u!|r$3Q1ifYO!#Vs$7Q7P!#Fl:!$<i-!#Fr/i353z!#Vh$35i363H!s3&!sz%!#Ft{!#FnvfQ1gQ7:O2Q4AQ79!#;y%!#;X$!#;7$!#:M$!#:$F!#9J-!#8t+!$mp&!#=M$_Q2wQ79!#mr$7`O!$n9,7OO2S7a!sG$O!sG&bO2S7cQ4~Q7_Q7`Q7aQ7b!$haA!$ym&!#9/$7Q!$;OB!sN'!$yJ%!$y?$!#6X[7RQ7SQ7TQ7UQ7VQ7WQ7XQ!#5dx!$O_6!#5p:!$YX&4RO1S7dO2!s?04R!s73Q!s7,UQ1eQ7Z!s@'!wl$e!$Zl+Y!$ZH,!#6_&!tL;7dO1!t#<P!~j$!sB%7e!sK4TO3Q5<!$[Z9!$[\?!$<a+!$Z^$6O2O4!#828!#88&8!$[f/8O2f8!#8J-f3!t%28!sP&7!$[a$O!$[cm!#tW$F!#sH$S7f!$Zif!t/%!$;H+!srf_!srm!uo%5rO2S7g!s}h!vh%6O2S7hQ4pQ!vdi!#=P-7g!#=E8!$A]_>!xa%i!#=E27]Q7h!$By0!$A^Y!#mN9:!$D]B7g!wo$!&$3&!$b8g3LQ7i!$_4$!%'MK!%&pg7!$aW&!ujB^!%&p7!s$1!#A`Xi374__x!sF$37i384__x7!s4$8i394__x8!s4$9!sV$k!#8H>10Q1Rf7O!$`=$Rf3O2S7jQ7!$R8$Rf!&Av'f:f;!#B[&f8Q19f:!#Bt4f:!#B_'f7f8O2f<O!$#W&Q1Kf?Q10f<!%|B%!t0$9f8!sJ%!%,8+9O!%,80!sz&f;f<O2f=O2O2S7k!#i7$7k!%,E>!s+M!$bPA37!s+$8!s+$9!#uM'2jQ7A!&G4'aQ1B!#De/?f@fAfCfTfYf\fjfnfoO!#CQ$7Q7c!#DwSpB2135p!#Di~!#Di{O2O6Q72Q!%-z&71!%/9$!#^;570O1O3Q6{O3g03ZG!sW&0Q6t!%fy$mQ1eQ6|Q6vO3eQ3}f0O6Q6wg03\5g02Q?S7l!$430sp!&#F%!#X>&p,4HlauO7O6Q6Jg03]c!#a'G!$-H':O6!#J2%gi3:3TF!#h7$:i3;2T!w$$3;i3<2H8!s2$!$92$!%bz4X!%X?&Q!$B<$6J!$B<$!$eu$6JQ60f1f2g03_NQ2wQ1C!$'^$!$^]y!#qw'@!#qw4B!#qwU!#qO$!#po$!#U5|!#q+1!$YF,!%?Th5b!#9[9!s[B!#8M/!#89G!#7:,9f0!&&S$J!$LG%E!%uu2!#4_%!$g\'fO!s~%7!sU$!#M%&m!%j5:!$gW4!#3s%i3=3z!$%@$3!sK%!#4R$!#3nw!s+$!#QWl!ue'XQ6DeO2Q3of0O6i3>2H!#6=$>i3?2RW!s2$?i3@4Hav!ua%!uI%q!se%!wU$p!s+$qQ!$Lu&g03a2S7n!$Lz/s!$Lz462Q!sK%!}r$!$Lq'7oQ10!xD'!sO%4!sO$S7p!sI%Q7pQ10!#Wu$!s8%g03aR!$LnC!$7t&!tV%7o!y/$!$O9$0Q66!&b^14!#qj$Z!#~]%2EO2S7q!$'tw2\Q2E!$'a'3S7r!#7d%2F!tY+3S7s!$#[+!s[$!$:}$!#fS'\Q2\g03b!#ts+!&4B$!&S>$!wS$2\!$-6$g03bO!%P0%3!v:0!$MH&!$&16!$%i,7q!$%M%2FO2S7t!$%EA!$NF+f>O4Q7t!$NDJ!#5p9!$ND~!$NDN!$8G%L!#Kgg!%@z$D!#6=O3LQ4p!s[,!#GRDQ!#ZM%R!$Y<$0f!#|E,!#Er%!#a?+3!#D+4!$Ot$CfS!#6D'7s!%yHL!$Ovj!t-%!#B\s!s+$XQ7rg03c2!$Mo&!#A\2!$Ni4!#Aj17Hlaunch!#At%g02SWO<Q!$No26E!#y_5RQ!%mk$6?O2O2!#zN$RO4!$]@,s!#Qu$u!#A5$6N!#Bb+N!t1RO!t117u!~j%!$%J,g03dZ!#Dz$!s~M2E!s~5Q5d!#5<&\!stPf0!ts92[f0!#E<'2!tq+6F!sH$f!#E=$?!s+4!#:\;!%~~0!&St$!sR-_Q4Gf0O6O!{F%pi3A3H!&Mm$3Ai3B2H!{u$3Bi3C2H!#i-$Ci3D2H!#;|$Di3E2H!sV%Ei3F1!{4$3Fg02dU!u~'3Zp,3Mr0g03f@!%tm+O1O4eo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#&:dp%1p%2p%3p%4p%5p%6p%7p%8p'2g00X2S10g00OPS11g0033S12g002NS13g003XS14O1O1O1S15O1S16g03gdS17Q15f0g03hQS18Q15g00:>S19g01BlS1:O3S1;O3S1<g01NXS1=g00m5S1>Q1=f0O2S1?g00=dS1@Q1=Q!sx%1Q1;O3f0O3!s:$!s@-3!s@-@Q10Q11Q13!s%4!t|+A!s,%B!s,%CO1S1Dg03i4S1Eg03jQS1Ff4O2S1Gg00YiS1Hg00@@S1IQ1=g01_[S1Jf1g00_AS1KQ19O1g014>S1LQ1Jg03l1S1Mf4O1g03mTS1NQ!sM&O4n010!s#$20000O2O3i203Hr0pB1120f1!uR02!uR$S1Og01O8S1PO3g03>cS1QQ10f0O1Q10f1O1g008?S1R!uy%f2O1f1!v1&g00>>S1Sg00NfS1Tf3f2O2Q!s/$1O2O3S1UpB1000!sc$SQ1Tf2f1!sI%2f!tr$!s}&3O1!sA$3!sV%S1VQ1U!sB&4O1!t$$!sB&g03?Af2!tT%f0n20!uo'1!up$000i212b2pB0121i222b1!s2$2i231n!s1$3S1WQ!ua3Q1V!vJ$1!s+$2!s+$3S1Xf0Q15f4Q1;Q1>Q1Sg029Wg02:WQ1TQ1Cp,5mbaseO2S1Yg02;4!s>'2spO2S1Zg02;QO2S1[O2S1\O1S1]O2!v4%p,4VTOPQ1]O3S1^eS1_Q1^!t8'05aS1`Q1`p,3uspp,5CHEADO2p,1WO2S1a!sn-STR0Q1aO3S1beS1cQ1b!sn+mOS1dg00mop,4rseq!tl$p,3topp,4argvp,4envpp,6execfnO6S1eO1S1f!t2,1WQ1fO3S1geS1hQ1g!t/%Q!t&$o1!sp;3S1iO1S1j!t|-LSTRQ1jO3S1keS1lQ1k!ss-109!tw+!sz/O3S1mO1S1n!sq,!v2%Q1!t6$oeS1pQ1o!sr/1=S1qg011`!ss22S1rg012`S1sQ1sg013?S1t!}x%uO2S1vO1S1w!uw-GQ1wO3S1xeS1yQ1x!t6/3^S1z!#30&!~m&{Q1Lg014ZS1|Q1{O1S1}Q1sQ1tO!vM'g015:S1~!sE%20O4O2S21O1S22!tH,2L1Q22O3S23eS24Q23!tI+Q1zQ!t7$Q1}Q1t!s}&Q!sp'5O1S26!sp/0Q26O3S27eS28Q27!sp1}!v=,29O1S2:!w}-envcQ2:O3S2;eS2<Q2;!sd5argvO2S2=O1S2>!sd-argcQ2>O3S2?eS2@Q2?!sd'!|A%3to!tF$A!s[-utopQ2AO3S2BeS2CQ2B!s['Z!sM,3uspQ1ZO3S2DeS2EQ2D!{d'15ZS2F!yf&O1!v$-RZQ!s?/3S2GeS2HQ2Gg017<S2I!xQ$!xj'g00FbS2J!ub$rO1S2Kg0020S2L!#8Z+S2MO2S2NO3S2Og017cS2P!t|$S!sp%O1Q1Sf0i241xpB0124!s>-!u#%8H!s9%!#5=$O1i251y!sR$5!sX%p,1G!zL%>!tj&O2Q1w!t#$!sz&2NO1g018fS2Qg019KS2R!tU'!wt%d!sU/!s`/R!xA+f0O1O2!sI'vQ2Ng019jQ2R!s%&!sw,q!sz'dQ2Jg01:PQ1rQ2K!sr&2KO2Q1uQ2M!s7'!vE$SOBO<O<f7O4S2TQ!vP$;3S2UQ!{h%Vg001TS2WQ19Q22O2S2Xg01;XS2Yp,3apcO1Q!sD$g01<;!s9'O2S2ZQ2UQ1eO1S2[!sI%Q1fO2S2\Q2UQ!{}%]!s?&26O2S2^!sX$iO1S2_!sX'jO2S2`!s?$mO1S2a!s?'nO2S2b!sq$!{N$c!sq'>O2S2d!s?$!|M$e!s?':O2S2f!sq$!yS$g!s?'KO2S2hg02>3Q1YQ1[O2S2ig02>UQ1Rg01>cS2j!sA'!y1%Q1\Q1YO3O2Q1R!so$[Q1Y!sD0[O3O!vP$k!s5$Sg01<YQ2KQ2Mf2O3S2l!tO'MO2!s1'NO2S2m!#<w%2ng01@?!sZ%O2S2og01@`S2p!t5&2MQ19O3O1!s6'KQ1`g00b6Q2Mg00De!sb'O2!t&$!#=z'2qg01A9!sE%Q1>g01A`g01BFO2Q2j!te'eO3S2r!uY$mQ2jQ2N!st&S2sQ1:g01CH!tm,teS2uQ2t!|W+QFg01DkS2vg01Sdg01RR!s@%Ub!s-%VK!s-&l!}v%2g01S;S2w!sj$!#7O$O2O3Q!s8&tO2O3g01WJO2Q1~Q2vO1O3Q1|!s0$g01X6S2x!sz%XTS2yQ1Sf2O2f1g01EWS2z!~I$O4g01F5S2{!s5$g01Y2S2|g01G7S2}!s;'GbS2~g01HAS30Q30g01HaS31g03o9Q!sN&Q2~Q!sD'IAS32!s?63o]S33g01IeS34!tm%YVS35!uK$4!um$[?S36Q!s9&!#4}%2O4S37g01KZS38O7g040=!t-4Q33O5O6g01Z9S39Q30O1Q!tV6Q31Q37Q38O7O8g01MD!sI+31O2S3:g01Mff0f2Q1>Q1=Q1P!{9&=g01OXf0!#E;$PO3dg01PD!tz$9f1O3O4S3;i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#DO$9i2:4__x!#5E$:!#5-&!tJ%40af0!#F<$P!#F6%Sf1!#En+pB1129!s+$:f0Q1TQ15Q1;O2S3<!s4%fRO2fOO3i2;7__arith!tS$;!}h'!sK$QO2Q3<O3ei2<2H1!sH$<i2=2H0!s2$=i2>1H!s1$>i2?6__sat9!s6$?i2@2z8!s2$@i2A2H!s2%Ai2B5cstr7!s5$Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!tv%Hi2I!s5$!ty%Ii2J4cstr!s4$Ji2K6heq_G!sD%Ki2L!s6$RZ!s6$Li2M7heq_us!wr%Mi2N8!s7$to!s8%Ni2O!s8$argc!s8$Oi2P!s8$env!s8%Pi2Q!s}$L!t5%Qi2R!s6%!tr%Ri2S5!tU$!s5$Si2T9heq_CHEAD!s9$Ti2U!sz$LSTR!s8$Ui2V!sZ$W!s5$Vi2W!sG$STR!t3%Wi2X!s8$VTOP!s8$XO!v^%>!xK$6f3Q18!y$$9Q1:g041>S3=!s7%O2dO3O3g00WTS3>Q16Q1;!s+$!#No$<!z0,DQ1EQ1F!zE%HQ1I!#Of'2S3?!zI$120i2Y1r!{&$Y!sj'7!zL%Q1;O3!su&>Q1DQ3?!#=s%0f4!{E$!y9%>!s:%!sd'Og03a2S3@O3Q3>Q1J!s<$Jg041aS3AQ1Mf3O1Q1uO2g02V^S3B!tg'!#QM0!sa$!u>%G!u7%!#Om$i2Z1e!tB$Zg042Af3O1g01a@S3C!t++s!s%|uO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO2Q!v{%4!v{&!w=$?!w\&!sA%5!sA&!#Wg0!sB%7!sB0!yU-8O2S3b!yX'=Q1Jf1Q!wz;!wf%[2H!#Rp$[!#VH'!t3%6!t3&S3c!yo%!#DE%R!sL+f1f0O2S3d!{-+2R!#UD$S3e!#>K%3f!s>&1f0O3S3g!sd,2f!{D$h!sd$S3i!#VQ%3i!sX&3f2O3S3j!#Uu&440!t@%f1!#Us8\1m!z%$\!#Ua$!u#&3f!uU$\!#UM$f0Q1Mf8!uR$!tx%k!t=%!s=,O3S3l!{u$Dp,2sp!v}$!w'-:!w?%i2]1b!t8$]g00bSS3mQ16g00aPS3n!}M$dQ1Mf9O1!}}%o!~Y'6f0!#3;%2MQ1:O3S3pO3!~6&3>!t[$u!s+$@Q16Q!ss'!#I$$S3qQ!sU+3Q1WQ!#Wo%!sN+!{]$O2S3rQ3p!#NC,5Q3pO2O2!#4o+!tk$f0O6f9g044SS3s!t}$!tu'9!tu/Q!#5,$2M!#5,%!v@$6!t1$!#5$,3@O3S3tQ!~=%1O1Q3!#Wp%!w%%2!w%&!vp03O2!#YJ$!#5>$[i2^3Hlt!s3$^!#5Q$!#5L53p!#5L$!#4l$CQ1MQ3pO1S3u!tB/3u!t>&!x>+!#5o%[!s+$^!#5{%:f0f7f6f1O9!v<'!|S$3BO2g046FO!#<C$[!#6E,[!{2'cQ!#6@'D!wM$CQ19O2S3v!yR,3bf0!w|&]!|Y4d!sg%2pQ3eO1!|I'w!s7$gO!}N+h!v}&x!|9'x!sH$j!sY'g048!|2@!tM$!#Pw%!|,'w!w#$5!s+$4Q3k!sy$lO1Q!{6$Q!zu,!wt'!~R$yQ3v!zr/!yD%6Q3t!s:%f!s`$!yf0!w~+o!w~-1Mf:O1!v/'!sL/q!xL0f!y_&!#Kf$2Rf2!xE$!v:&!ti&!|9,3O1O2O2!ts&1!w~$!yc,f0!t91!|G+t!|G%z!yo2t!tJ1Q1t!tK'3m!sm$P!s+$=p-0f0g01??g01]PS3{n0112]!#6p&!#;O$!|Z$@f2O6Q3{g035ES3|!u='8!yS%g048T!y^'O3S3}Q3}O3f0O2!#?d,!um+z!ua&d!{@5!vv4!uc+sf0!#4I$!ud,S3~!ug$s!}p+S40!un-s!}v+O1S4!w}$3~Q40Q4!wN9Q1s!wQ$!wS@3!tn;!wV%1O2S42!wX2!sB%!w]3!s<&!y/'!}E%}O2S4!#3v/Q42!vNX!vQ+S44!vV245!te'!vY$O1S46!v^&7!to1!va$O1S48!vf+9Q2RQ45Q47Q49!vf;!vi+S4:!vnPr!vY2!#5t$S4;!tf-!#5z$S4<O1S4=Q!zM,!tT%r!t;&Q!#i9%!#hO$!#gL$!#f]$!#eo$yQ1xQ!#cH$!#b\$!#a|$!#aD$!#`m$!#`M$2HQ2GQ2TQ2OQ2IQ4=Q!#Vv-2MO3S4>O1S4?g049GS4@Q4<Q4>Q2PQ!#]1%@Q2RO1!v:$!#_I%2RQ2Rg03b!#Xx'd!#ll$!#<$$3Q3gg03bO!#5w$!#4k%!#5c%S4A!#]Y%2S!s/+O<O3f>O4Q4?!tt$;Q2j!s@$LQ1BO1S4BO2S4C!tc,3CQ1dQ2jg02<NS4D!sy,3aQ4!#cb&!s]%EO<f@O4Q4CQ2VQ2XQ!#^4-ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ!#[M&Q2lQ2nQ2oQ2qQ2rQ2sQ2uQ2tp-0!#Ww&!#Wu&Q!#WT%Q!#WM%Q2|!#U&6g01Z[S4F!#UF8!#U]9!#W'%JPS4GQ!#aF&4HQ36Q4HO4!#U{$6Q!#VL%g01\lS4I!sr7f2O6O8Q3:Q3;pB212!#<s$!#L:$8i2_4__p!#U:$_p-0Q4>Q3{!#;R$f1!#Tm,_f0Q3{fA!#6<%;Q3{e!s0$<!s+$=!#=k&212?!s+$@!s+$A!s+$B!s+$C!s+$!#PW$E!s+$F!s+$!#P|$!#Tf$I!s+$Ji2`4Hlt!#PP$`!t0-K!s+$L!s+$M!s+$N!s+$O!s+$!#Pn$Q!s+$!#QU$S!s+$T!s+$U!s+$V!s+$!#Qd$X!#@W6!#4m>44O1S4J!#4i2K!#4i%46O1S4L!~}&M!#4e/48O1S4N!#4a'OQ2RQ4KQ4MQ4O!#4a;4:O1S4P!#8MW3D!#8H$Q!#4m03D!#8C13D!#8>&!#832Q!#83X4JO1S4R!vD3S!vD'LO1S4T!vD&U!vD1NO1S4V!vD+W!vD$SQ4UQ4W!vD=PO1S4X!vDYE!vD%Y!vD2E!vD3E!vD;Y!vDZRO1S4Z!vD3[!vD'TO1S4\!vD&]!vD1VO1S4^!vD+_!vD$[Q4]Q4_!vD=XO1S4`!vDYF!vD%a!vD2F!vD3F!vD;a!vDZZO1S4b!vD3c!vD'\O1S4d!vD&e!vD1^O1S4f!vD+g!vD$cQ4eQ4g!vD=`O1S4h!vDYG!vD%i!vD2G!vD3G!vD;i!vDZbO1S4j!vD3k!vD'dO1S4l!vD&m!vD1fO1S4n!vD+o!vD$kQ4mQ4o!vD=hO1S4p!vDYH!vD%!#Ke0Q3H!vD3H!vD;q!vDZjO1S4r!vD3s!vD'lO1S4!#Kp$S4u!vD1nO1S4v!vD+w!vD$sQ4uQ4w!vD=pO1S4x!vDYI!vD%y!vD2I!vD3I!vD;y!vDZrO1S4z!vD3{!vD'tO1S4|!vD&}!vD1vO1S4~!vD'5!t6$4{Q4}Q50!vD=xO1S5!#LQX3J!vD$5!#LL13J!vD3J!vD:5!#L7Y4zO1S53!vD254!vD'|O1S55!vD%56!vD1~O1S57!vD+8Q2RQ54Q56Q58!vD<51O1S59!vDYK!vD%:!vD2K!vD3K!vD;:!vDY5!uW$;!vD3<!vD&55O1S5=!vD&>!vD057O1S5?!vD+!s>$5<Q5>Q5@!vD=9O1S5A!vDYL!vD%B!vD2L!vD3L!vD;B!vDZ;O1S5C!vD3D!vD'=O1S5!#?v$S5F!vD1?O1S5!#9E&S5H!vD$DQ5FQ5H!vD=AO1S5I!vDYM!vD%J!vD2M!vD3M!vD;J!vDZCO1S5K!vD3L!vD'EO1S5!tT%S5N!vD1GO1S5O!vD+P!vD$LQ5NQ5P!vD=IO1S5Q!vDYN!vD%R!vD2N!vD3N!vD;R!vDZKO1S5S!vD3T!vD'MO1S5U!vD&V!vD1OO1S5W!vD+X!vD$TQ5VQ5X!vD=QO1S5Y!vDYO!vD%Z!vD2O!vD3O!vD;Z!vDZSO1S5[!vD3\!vD'UO1S5]!vD&^!vD1WO1S5_!vD+`!vD$\Q5^Q5`!vD=YO1S5a!vDYP!vD%b!vD2P!vD3P!vD;b!vDZ[O1S5c!vD3d!vD']O1S5e!vD&f!vD1_O1S5g!vD+h!vD$dQ5fQ5h!vD=aO1S5i!vDY!}_$S5j!vD2Q!vD3Q!vD;j!vDZcO1S5k!vD3l!vD'eO1S5m!vD&n!vD1gO1S5o!vD+p!vD$lQ5nQ5p!vD=iO1S5q!vDYR!vD%!#cY13R!vD3R!vD;r!vDZkO1S5s!vD3t!vD'mO1S5!#e/%5v!vD1oO1S5w!vD+x!vD$tQ5vQ5x!vD=qO1S5y!vDYS!vD%!#o+13S!vD3S!vD;!#meXQ5sO1S5{!vD3|!vD'uO1S5}!vD&~!vD1wO1S60!vD'61!vD$|Q5~Q6!#mq;Q5yO1S62!vDYT!vD$63!vD2T!vD3T!vD:63!vDZ{O1S6!#mW26!#mW&5}O1S6!#mS%6!#mS060O1S6!#mO'69Q2RQ65Q67Q6!#mO<62O1S6:!vDYU!vD%;!vD2U!vD3U!vD;;!vDY64O1S6<!vD3=!vD&66O1S6>!vD&?!vD18O1S6@!vD+A!vD$=Q6?Q6A!vD=:O1S6B!vDYV!vD%C!vD2V!vD3V!vD;C!vDZ<O1S6D!vD3E!vD'>O1S6!#]|$S6G!vD1@O1S6!#WK&S6I!vD$EQ6GQ6I!vD=BO1S6J!vDYW!vD%K!vD2W!vD3W!vD;K!vDZDO1S6L!vD3M!vD'FO1S6!#FZ$S6O!vD1HO1S6!#@%&S6Q!vD$MQ6OQ6Q!vD=JO1S6R!vDYX!vD%S!vD2X!vD3X!vD;S!vDZLO1S6T!vD3U!vD'NO1S6!{8%S6W!vD1PO1S6!t_'S6Y!vD$UQ6WQ6Y!vD=RO1S6Z!vDYY!vD%[!vD2Y!vD3Y!vD;[!vDZTO1S6\!vD3]!vD'VO1S6^!vD&_!vD1XO1S6`!vD+a!vD$]Q6_Q6a!vD=ZO1S6b!vDY!v{$S6c!vD2Z!vD3Z!vD;c!vDZ\O1S6d!vD3e!vD'^O1S6f!vD&g!vD1`O1S6h!vD+i!vD$eQ6gQ6i!vD=bO1S6j!vDY[!vD%k!vD2[!vD3[!vD;k!vDZdO1S6l!vD3m!vD'fO1S6n!vD&o!vD1hO1S6p!vD+q!vD$mQ6oQ6q!vD=jO1S6r!vDY!{Z$S6s!vD2\!vD3\!vD;s!vDZlO1S6t!vD3u!vD'nO1S6v!vD&w!vD1pO1S6x!vD+y!vD$uQ6wQ6y!vD=rO1S6z!vDY]!vD%{!vD2]!vD3]!vD;{!vDZtO1S6|!vD3}!vD'vO1S6~!vD%7!$79/Q6xO1S7!$7='72!vD$}Q70Q72!vD=zO1S73!vDY^!vD$74!vD2^!vD3^!vD:74!vDZ|O1S75!vD276!vD'~O1S77!vD&8!vD071O1S79!vD+:Q2RQ76Q78Q7:!vD<7!sR$;!vDY_!vD%<!vD2_!vD3_!vD;<!vDY75O1S7=!vD3>!vD&77O1S7?!vD&@!vD19O1S7A!vD+B!vD$>Q7@Q7B!vD=;O1S7C!vDY`!vD%D!vD2`!vD3`!vD;D!vDZ=!$A42!v>'?!$?@67A!$?@+!$;f2!s|/C!$@}/!$;xz!th/!s%~sf!${3$7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7c!wW$S7dO1!v0&1SQ1`!s%~1`Q1dfAO1Q2L!$je%!s0~!s0~!s0~!s0JM!#3h$eQ4@Q7!$CL%!x-%f0!sN,!}~$4S7fQ!s%~f!xC&O1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87!vS$!$G&?4AQ7cQ87Q2QQ!$}]/s!sL$dQ7fg04:0S88Q7bQ86!sO>Q88Q7aQ85!sJC`Q84!sJC_Q83!sJC^Q82!sJC]Q81!sJC\Q80!sJC[Q7~!sJCZQ7}!sJCYQ7|!sJCXQ7{!sJCWQ7z!sJCVQ7y!sJCUQ7x!sJCTQ7w!sJCSQ7v!sJCRQ7u!sJCQQ7t!sJCPQ7s!sJCOQ7r!sJCNQ7q!sJCMQ7p!sJCLQ7o!sJCKQ7n!sJCJQ7m!sJCIQ7l!sJCHQ7k!sJCGQ7j!sJCFQ7i!sJCEQ7h!sJB!#>T$Q7g!sNAfA!#;q&!%39'!$/@$<!s$a!$TM47eQ2I!#CC%!s%~sf!%I8$89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8!#e]&j!#@`T!s%SdfB!#A8~!#A8~!#A8~!#A8Q4BO2S8X!$\,4Q4DQ8WQ!#@UU!s%P!x5%O1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO!#>$B8VQ8!#:hB8UQ8!#:hB8TQ8!#:hB8SQ8!#:hB8RQ8!#:hB8QQ8!#:hB8PQ8!#:hB8OQ8!#:hB8NQ8!#:hB8MQ8!#:hB8LQ8!#:hB8KQ8!#:hB8JQ8!#:hB8IQ8!#:hB8HQ8!#:hB8GQ8!#:hB8FQ8!#:dAQ8EQ8f!sJCDQ8e!sJCCQ8d!sJCBQ8c!sJCAQ8b!sJC@Q8a!sJC?Q8`!sJC>Q8_!sJC=Q8^!sJC<Q8]!sJC;Q8\!sJC:Q8[!sJC9Q8Z!sJB!#=a$Q8Y!sNAfB!#;1&!#@P'!$#F$<!s$a!$l|%!$lq'8X!$lqPUfIO!%LI%Q1dfI!#9N$!$m/[S!$m24x!sZ$!s+%!$m>$f1!s6EyQ1Sf1O2O4O4O4f!$mz'O4!$m|A!$m`?Q!$m[$19O2g01K3!%E],2!s%'4O1!s$&2S8x!$my%!$mw&!tCWg01\IS8yQ1SQ!s+~!s+~!s+$x!v[&!#?['S8zO3Q!s'~!s'bS8{g01L:!u-&4BO2!x<J!$tRUQ8{!$tB9Q!$t=93O6O8O8!$tA<pB0129!s+$_!|k&!}^$f0O!#Hi~!#Hi&f!#Hd~!#Hd~!#Hd~!#HdT!#gp~!#gp+f!v'~!v'j!s0~!s0iMO3!$~0+4!$~0'!s+/!%T'&!$~B$Q1dfTO1f:fAfBO!%R8$!$~M9i2a7__sat1!$}`$ai2b2z!%=u$bi2c2H!s2%ci2d5cstr!%S[$d!s+$!$~sS!s+$!$~k~!$~k5!s+$3f0O1n0112301020111123!%vG&!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[~!s[|1f7!%jM$212!s+%0f9!%Ob'!s7$!%S=%Q3?g00fNQ1I!%LH$6!t8%!sz$!%M=$101f0O1!s\-]!s+$^Q1LQ1J!%ak'!&58,g04:T!s?&!t@%0120!sz&1!sz2!#>J$]!$1w%3y!%U>$g04<?Q1Nf0O2O2O3!%c:$Yg04=d!t{$NQ1FO3eo").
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
    ltac2:(KReplay.run1z (kr_t_AsanInit ()) [] "#03_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g04?Pg008?S10g00=dS11g02K>S12g00X2S13g00OPS14g002NS15Q!s%1g003XS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g04A:S1?g04B1S1@O1g01Z9S1AQ!sH%BO3S1CQ10Q11g014ZS1Dg0230S1EQ1=g04CUO2O1S1Fg04DMQ!sj%4EAS1GO3S1H!sb%Q!t:$FjS1I!sI$Q!t$%J!sD'DQ!sv$Q1=O2S1KO1S1Lg04G^g04HXS1!t#%O1S1Ng04IOS1OQ1Kg04IlS1Pp,4segsO1p,4RESXO3S1QO3S1R!t-'Lg04JjQ!sn-Sg015:S1TQ!t=%UO3S1V!sV/K`!sV/WQ!sI%X!sI/LZS1Y!uG&!sD$Z!uG-!v_$[g04MRS1\!sL&T!s>&]O3S1^!vw'0>>S1_g04NR!tB/`p,3limO3S1a!t#'=g04OI!sL/bp,4brk0O3S1c!sM/P>!sM/d!sM-e!sM/Q9!sM/fp,5mbaseO3S1g!sK$_g04R4S1h!xL&0:>S1iO3S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2!tO$CQ1ug04SW!x/&p,1Ag04U@S1vg04V_S1wg04X=S1xg04Y`S1yp,2fsg00@@S1zp,3cs0g03jQS1{g04[CS1|Q1@O<S1}f!t1&!t:$HQ1tQ!s:%!s1%0Q1JQ1s!s:&!s1%0Q1RQ1r!s:&!s1%0Q1VQ1q!s:&!s1%0Q1XQ1p!s:&!s1%0Q1ZQ1o!s:&!s1%0Q1^Q1n!s:&!s1%0Q1aQ1m!s:&!s1%0Q1cQ1l!s:&!s1%0Q1eQ1k!s:&!s1%0Q1gQ1j!s:&gQ1jg04\f!v]-p,2php,3IMGO4!sW$0g001TS1~Q1ig04^FS20p,1AO1O2S21Q1~Q!s7'g04_hS22!sE,3O2S2!sn%~Q!s?'g006>S25g0020S26Q15Q!#3|%27Q26Q1:O1S28O2S29O2S2:!z,'_g00FbS2;!tA+Q!se&!s%2;O1S2<O1S2=!s~%>!s,%?O1S2@O2S2AQ!zA$2B!t#%Q2;!tn+Q!sH%C!sH&DO2S2EO2S2F!z6%24Q2F!vb%!s1&0Q2:Q2E!s:&!s1%0Q2BQ2D!s:&BQ2Dg04a!#4`$!v,3NfS2GQ1<!|q'2S2HO2!sK$Hg005aS2I!sV-4c1O2O2O2S2J!u5-H!u/&K!u/&L!t}&JQ2L!tU&JQ2Lg03?e!t8'1!t[&1iQ2HO2S2Mg01>cS2N!sv$5Q!wX&!vo$OO2S2PO2S2Q!t%&MQ2Q!t%&MQ2Qg04dU!sx%g04f>g04g^p,1AQ!|z'O3S2RO1S2SQ2Ig04iFS2Tg02;4S2U!wH-!yy-VO1S2WQ2Tg04jjS2X!s=%YO2S2Z!vB$YQ1wO2S2[!td&ZQ2[!td&ZQ2[g04lM!{J-Q1vQ1wQ1xQ!~m&!tl+Q1{Q!~^$g04n6g04=dQ1zg04o`g051ES2\!u=&1O1Q1{O3eg00m5S2]Q1Dg052eS2^!#7N$2^O1O2!#7s%2^O1g054LQ!sh1!sM&3eg0560g057X!tw&!tF$59D!u#%y!tq-@Q1|O6g05:h!sq+4eg00WTS2_Q1>Q1B!s+$1Q1>f0Q1BO3i201opB0120Q2]!sJ%O2S2`Q1?Q1@O1fyO6Q1Ce!sD$FQ1GO2g05<F!tU%=n!t8'Q1@O3eQ2]g05?NS2a!v_$!u^%2ag05@<!sv$!s=%3eQ!t`1g01NXS2bg03a2S2cQ2cO3S2d!t{&!#=n$pB1000!t|'dQ2`pB0000Q!#>;%fqO6!t>$bg05@o!ti+2cO3Q1J!se%!tH%LQ1QQ1Lg05BSS2e!s7$L!#3T&Lf1Q1OQ1KQ!#>A,f!za$fO3Q10g05BmS2gQ1Kg05CNS2h!zU%!sK%i!sI%E=S2jg013^S2kQ1Kf0!vZ$EWS2l!{+,m!{}'5G9S2nf0!y#$HdS2o!sK,pQ!t;$!s%$~g05JJS2q!|7$5JgS2r!~?&sQ2rO2S2tQ2GQ1<g0240S2u!#A7$f0O3O2S2vO2i212iv!vg$1S2w!u+%x!#3A&yO2i222rx!sG$2O2i231l!s3$3g05LFS2z!#4\,Ug05MnS2{Q26g0033S2|Q!s%A!#7{&}O1S2~O1!s$3S30O2p,4VTOPO2S31Q1~!s5&!uP%!#?2'2S32O2S33O2S34!#5J'!sS+@O2S35!#5N$36O2S37Q10Q34Q36Q!xf4Q1QQ!xQ$2yO2!ut%S38O2S39f!s[$10Q31Q33Q36Q39!yg%f!s:,g05NjS3:!v<-{Q!to%;Q1~Q32g05P!uI$<O2S3=!#7K+!sA$QLS3>O2S3?!u$&!u5$A!tE$=Q3@Q!tV%=!s7$;Q3<!s:%!tV,!s:&g05RD!#=S>!zV$2`S3BQ3Bg013?S3C!w@%DQ!z\-3EQ2jQ!sL$!s%UDO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3P!xz3Qg05SdS3R!te,S!#7w$3EQ3S!v3&EQ3Sg05UFS3T!w@$!#>>7!s%:2|!s/$!zU%3UO1S3VO1S3W!zZ5!tf,XQ!}Y-3Yg05W1S3ZQ1LQ38!#JP%g02d:S3[!yv,1QO3!wI$!~/$!#3?&!#K#+3\!wg%Q2kQ1K!s>'2S3]!w_0^!yw'n!sI'1!t]0_!t/'w!t%-`O2S3aO2S3bO2Q2]!ta%O2Q3[Q3\Q3b!#5r$g01QFS3cQ1Kg023PS3d!#3I$g00aPS3eQ1<Q2U!|s+6!w,O!w&&fO1S3gO1S3hO1S3i!w%9jO2S3kO2S3lQ!tE&!t;'2?O1S3mO1S3nO1S3oO2S3pO4S3qQ!u1$Q!u+'!s`'IQ3kQ!sN%rO2S3s!sy,!sn%tO2S3uO4S3v!#N5$3wO3S3xQ1LQ2ii24!vg$!~v$4g05WKS3y!x3/Q3qQ3wQ3[Q2NQ1i!#7'+MS3z!tZ'qO3O2S3{!#Kq%!#C''G!tY$u!sM2|Q2@O2!~l&}!sX03{!sB/~Q!#Dk0Q3|O2S4!#46's!s7&!#Hf$IQ3|Q!tR$!#CP'!#7C'!{e$42O1S43O1S44O1S45O2S46O2S47O2S48O2S49O2S4:!y_$g01A`g01BFO2S4;!yf$}Q4:!yf$_Q3kQ1_!u0+f0!u/-4<i251z!vs$5S4=!zT$_g029Wg02:WQ32Q2U!#8D&2spO2S4>g02;QO2S4?O2S4@O1S4A!#B2%_!zU'4AO3S4BeS4CQ4B!s~%Q2IQ2Ip,3uspp,5CHEADO2p,1WO2S4D!si-STR0Q4DO3S4EeS4FQ4E!ti'0mOS4Gg00mop,4rseq!tg$p,3topp,4argvp,4envpp,6execfnO6S4HO1S4I!t2,1WQ4IO3S4JeS4KQ4J!tr&!t&$o1!sp;3S4LO1S4M!t|-LSTRQ4MO3S4NeS4OQ4N!ss-109!tw+!sz/O3S4PO1S4Q!sq,!v2%Q4QO3S4ReS4SQ4R!sr/1=S4Tg011`!ss22S4UQ3DO2S4VO1S4W!u`-GQ4WO3S4XeS4YQ4X!sw+Q2kQ13Q14Q18O1S4ZO1S4[g014>S4\Q1DQ4[O1S4]Q3BQ3CO!v4'Q1T!s@&^O4O2S4_O1S4`!tA,2L1Q4`O3S4aeS4bQ4a!tB04[Q4\Q4]Q3C!sx'!sp'cO1S4d!sp/0Q4dO3S4eeS4fQ4e!sp1]!uw-gO1S4h!w_-envcQ4hO3S4ieS4jQ4i!sd5argvO2S4kO1S4l!sd-argcQ4lO3S4meS4nQ4m!{-'!{v%3to!tF$o!s[-utopQ4oO3S4peS4qQ4p!tA'>O2S4r!sP'3uspQ4>O3S4seS4tQ4s!{I'15ZS4u!yK&!#Ku'_p,2RZQ!s?/3S4veS4wQ4vg017<S4xQ4X!xf-2;Q4GQ4UO1S4yQ27O2S4zO3S4{g017cS4|!~y$!~|&O1Q1_f0i261!#ET$6!s>-!th%8H!s9%f1f0O3O1i271y!sR$7!sX%p,1G!tI%]!tS&O2Q4W!t#$!sz&4zO1g018fg019KS4}!tR'!w]$4G!sR/!s]/}!x&+f0O1!#DQ%6Q4VQ4zg019jQ4}!s%&!sw,T!sz&4GQ2;g01:PQ4UQ4y!sr'yO2Q3DQ27!xI'!vB$~OBO<O<f7O4S50Q4{Q4xQ3S!#@h%3WO1S51Q4GQ!#AM'1S52O2S53Q4|!tP&2j!uC$~g05WlS54Q3QQ51!t6&51O2!sd+Q52!s='2O2O<S55f?O4S56Q53!tI$E!tI$7!u=$l!tA,7O2S58!tA5Q54!uL&4~!sW+Q5!u['!s^%9O<S5:fAO4S5;Q58g01;3S5<Q!~,$5=!#W#%4`O2S5>g01;XS5?p,3apcO1!sD%g01<;!s9'O2S5@Q5<Q4HO1S5A!sg'IO2S5BQ5<!vM0C!sE&!vV%D!s^$cO1S5E!s^'dO2S5F!s?$LO1S5G!s?'MO2S5H!s?$PO1S5I!s?'QO2S5JQ5<!vD0K!t8'!um$L!s^$kO1S5M!s^'lO2S5N!s?$gO1S5O!s?'hO2S5P!s?$UO1S5Q!s?'yO2S5Rg02>3Q32Q4?O2S5Sg02>US5TQ10Q2N!s?'!|A%Q4@Q32O3O!#?a$~Q4?Q32!sD/4?O3O!v+$UQ4@!}#%<YS5V!#\3$fkO3S5W!tP&2@O2S5X!s4'KO2S5Y!#KR$S5ZQ5V!#_s,!sQ$[Q21Q!sW,AO2S5\!#U'&!s]%]g01>;S5^!{v$8O2S5_!#B+&!vZ$`!sd'8O2!s?'9O2!sl1a!sK'!sY$bg01??S5cg01?[S5d!t&%f1O3!#V>$i282Ha!~'$8S5eQ5bQ5c!si'!t'/!sF$fQ5V!}u$7f6O3S5gQ5b!wZ'zO2S5h!tU'i!uz$!#as/5j!s~'!#d;'!v0-CO2S5k!uB1lQ5V!#R,/5m!sU%!#R~'!sg,35O2S5n!sg1oQ!vl&OO2S5pQ!va,O!va,P!va3q!u|&!vL&O!vL,!vF'r!vF1P!vF3sQ5VQ32Q3>O2S5t!tq'!z-$!s1%>!s1,!z{$u!tQ1v!sg$k!ul&w!sQ'kO2S5x!vT-;!sK,!{z$z!sm1{g01@?S5|!sM,}g01@`S5~!{`&2@!#Ec$60O1S61!s<&3kQ2Ig00b6S62Q2@g00DeS63!sn+64O2Q5yO2!#]1&S65g01A9S66!sK%Q4;!w$'@O2eS67O3S68Q10Q5zQ2NQ5y!s@$O2S69g01BlS6:g01CHS6!uM,6<eS6=Q6<Q5|!vp+6>Q!u6+3>!u6$O!u0+2Q2IQ62Q3>Q63!sY'O2!w-$!t{,?Q66!sC%!tv,3>O2eO3S6@!ts$uQ2NQ3?!sf&S6AQ6:Q6;!tT,BeS6CQ6BQ5|!zd06DQ!vg'!s>+!ta$2@Q63!sQ1EO2!zy$!th,FQ66!sJ,Q!vU%G!t`$n!t`$5!vU+H!t`%!sx1IeS6JQ6IQ5|!}726K!tf+!s@-!th,!sU3LO2!}N$!tj,MQ66!sL/!tl&N!tl$kQ2NQ2C!tl+O!vN&!s|2PeS6QQ6PQ5|Q!#AM&6R!x?,27!x?14y!tr'7Q63!sY'O2Q4z!ti/SQ66!sC%Q4;Q5`!x7$T!tg$hQ2NQ4z!s^&S6U!tg&!tL+VeS6WQ6V!vQ$!#7^/6X!vQ-0!vQ7!sU/O2Q2A!tc/Y!vN$0!vN3Z!te$\!vN$A!vN+[!vN'!tP1\eS6]Q6\!tk$!#o5%6^!te-H!t_1!sI'_O2S6`Q2K!t_/a!t_$H!tY,b!tY$Y!tY$K!tY+c!tY'!ss'deS6eQ6dp-0p-0Q!#Ch'!s%>3cg01DkS6fg01QfS6gg01RRS6h!#<J$UbS6i!s1%VKS6j!s1&lS6k!#Xx$2S6lg01S;S6m!sw$OO2O3Q!sf$Q!s9&MO2S6n!s:1LO2S6oQ!t'$Q6l!s='HO2S6pO3S6qO3O3O3Q6g!s_1PO2!s7'!sb+nO3S6r!sN1IO2S6s!s4'!#NZ$O2S6t!s~%g01SdS6u!s['t!sP'CO2S6vO3S6wg01WJS6xO2S6y!yO$1TQ6fO1O3S6zQ1D!s3$g01X6S6{!sm$!s+3g01EWS6|Q1_O1f2!sA'!s6&<g01XTS6}Q1_f<O2O4O4f<!sl1!sQ&7Q!sL%9O2S6~!sM%!sA%!s[7!sQ$5O2S70!sO/!s[21!s[63O2S71!tS:8!sK&:O2S72!tSH6O2S73f4!sO,S7!uZ;<!sZ&;O2S75!t,3O4O4S76g01F5S77!s>$g01Y2S78g01G7S79!s;'GbS7:g01HAS7;Q7;g01HaS7<Q78Q!sL&Q7:Q!sB$Q7<g01Z[!s?:IAS7=!sB;eS7>!xT%JPS7?Q1_!}A%7@g01[?S7AQ!s<%1iO2S7BO4g01KZS7CO7O6S7DQ1AQ7;O1Q!t29Q!t,'YVS7E!t,$|Q17O1S7FO2S7GQ7Ag01\IS7H!sO%[fS7IQ1_Q7@Q!sX%!#cc+}O1S7JO1S7KO1!}]$!sH%42O2S7LO3O4Q!th$8S7M!th,!vQ8!s=<!uII!tj,7F!}N$7NQ7AQ!u<$Q!u72!#a/+fO1S7OO1S7P!u7%S7Q!sK&3WO2S7R!u:0S!u:Bg01FSS7T!sB:\lS7U!sB7f>O6!uTG2|Q3VO1S7VO2S7Wg01L:S7X!w^0!uE%Y!uz%Z!u3'7S7[!wGD!u-8Q!u%:?!u%I1!}f$\Q7XQ7@!t\&S7]O7S7^!y$~!#e$$X?S7_!tZ$N!|E&3jO2S7`O3S7a!y6?!v_%O3S7bQ7\O3S7c!xv+!u,[!vK@Bg01K3S7dQ7a!t8&!t6D!swAQ7d!w9/e!|UJ!s^%\!s^+fO8S7g!ulF!s|@W!w3$B!s|+h!sua!#5o$!#q<H!#|r+5!s+`!st+15Q7V!#qt6!s$aS7iO2S7j!wF$!zF+!#4{%k!vX+l!vXaR!wO2m!sua!|l%j!|l'0!|B%n!u:$N!{-hL!u#2o!#4uZ!{\F!#4`$8O2S7p!t?+q!saBp!sa$G!#6h,r!|yJ\!uQ0O8O8S7sO8!s$%S7t!s1'O8O8g01MD!ss,<O2S7ug01Mff0f2Q2]Q2bg01O8S7vO2S7wQ!$25%1OXf0f2O2Q7vO3dg01PD!u]$if1O3O4S7xi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#g@$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!#iG$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#Z4$Ei2F!s5$!t\%Fi2G!s5$!t]%Gi2H4__p!sC%Hi2I4__p!sB%I!#LCM60g01]PS7y!#Mh%7z!#kY%3!#ND'f!wY${f4!#N7,7|Q!sP+6Q2IQ7{f8!sF/}Q10f>Q2Nf9f:O2O2S7~Q10f@Q2Nf3!#D%$80O2S81!sp+Q2Uf9!#:g$82!tM,>O2f5O2S83!t,'!#[t%82!#^o,f7O2S84!tN&85!sP'!tq$=!#[Z$86Q1~Q7if<!#dW&f!#Yd$Q1~Q2UQ7i!~G$S87f=O2Q86!#e2%1!sX&~f<f=O!#e<'f<!sc$!#]9-!s+;S88!sMGpB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q5zQ5uQ6LQ6EQ64Q3>Q3?Q35Q3!$6W&Q2C!$B64Q5yf<f?fAfDfEfFftfvf}p+01@p+01Vp+01_OJi2J7__arith!|S$!$EC&5y!w:&9ei2K3H21!sE$Ki2L3H20!s3$Li2M3H19!s3$Mi2N3H18!s3$Ni2O3H17!s3$Oi2P3H16!s3$Pi2Q3H15!s3$Qi2R3H13!s3$Ri2S3H12!s3$Si2T3H1!tC%Ti2U3H1!tC%Ui2V2H!tB%Vi2W2H!tA%Wi2X2H!t@%Xi2Y2H!t?%Yi2Z2H!t>%Zi2[2H4!s2$[i2\2H!tI%\i2]2H!tH%]i2^2H!tG%^i2_2H!tF%_i2`7__sat!u3&`i2a!s7&!t8%ai2b!s7&!tU%bi2c!s7&!tr%ci2d!s7&!u7%di2e!s7%!vq&ei2f!s7&!tQ%fi2g!s7&!tn%gi2h!s7&!u3%hi2i!s7&!uP%ii2j!s7&!tx%ji2k3z1!sD%ki2l3H!s3&li2m5cstr!t]%mi2n!s5$!t}%ni2o!s5$!uE%oi2p!s5$!ue%pi2q!s5$!t3%qi2r!s5$!t$%ri2s!s5$!ts%si2t!s5$!u;%ti2u!s5$!u[%ui2v!s5$!u{%vi2w4cstr!s4$wi2x3RX!sA%x!s+%i2y6heq_G!s<%yi2z!s6$RZ!s6$zi2{7heq_us!#8x${i2|8!s7$to!s8%|i2}!s8$argc!s8$}i2~!s8$env!s8%~i30!s}$L!t5$30i31!s6%!u,$31i325!tU$!s5$2i339heq_CHEAD!s9$3i34!sz$LSTR!s8$4i35!sZ$W!s5$5i36!sG$STR!t3%6i37!s8$VTOP!s8$7Q89e!$3\%3lO2S8:g00kUS8;Q3kQ!$/z$!$/=$!$-:$!$,K$!$+]$!$'j$!$&T$!$%h$!$%0$!$$P$!$#y$!$#V$4wQ4vQ!#{#$!#yb$5;Q58Q5=Q5>Q!#x:,5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5SQ!#t{&Q5WQ5ZQ5[Q5]Q5_Q5aQ5eQ5fQ5gQ5iQ5jQ5lQ5mQ5oQ5pQ5qQ5rQ5sQ5tQ5vQ6>Q6?Q6@Q6AQ!#ih$6DQ6FQ6GQ6HQ!#h<$6KQ6MQ6NQ6OQ!#f^$6RQ6SQ6TQ6UQ!#e5$6XQ6YQ6ZQ6[Q!#cZ$6^Q6aQ6bQ6cQ!#b?&!#<\+3cQ6fQ!#_0+p!#_n0FO2S8<Q6vO3S8=O3Q6x!#_//8>!#_/&!#^|4!#[V%2O2S8?f3!#]_,3!sM071!sC3!#]|0!#\i'8@Q!#\$%!#F\XNQ7d!#Gl&!#LCN!s%b3nO1S8A!#KI38BO1!s$SS8CO2!#SI&I!u@02<O1S8DO2!s9->O1S8EO2S8FO3Q8FO3!#YY'S8G!#JJ`j!#K>/S8H!sua\!su2I!suan!#S`08J!#L8Zq!#Z2:5O6O7S8K!t#,!#Lz\_!uy'`O3S8L!#O2&!sa@8LQ7Xg01LaS8M!xx-7O2S8NQ1<O3S8O!#M@'!#LL+Q7uQ7!#9k$!#;i$:!s+$;!#K%$!#Jy$!#Jq$!#I@$S8P!#I20~f2Q2UQ8CQ62Q62Q8DQ8EO2!s'$O2S8QO2S8R!#FV%3O2S8S!s[$f4O2S8TQ1~Q87!s?%U!#FM+5O2!#GW$V!s:+Q2Uf5!#HL%W!$#4$8WQ2PO2!$#60!#F4KHS8Xf0Q23Q32!#E''!#EG%fqfrfzf{p+01[O9S8Y!v5$JQ10Q5xQ2NQ3k!tJ&S8Ze!sC$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!t3%!#=y$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#=h$d!s+$!t^%!#Pd$g!s+$!#Fz$i!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#>|$q!s+$!#@-$s!s+$!#Q9$u!s+$v!s+$w!s+$x!s+-y!s+$z!s+${!s+$|!s+$}!s+$~pB213!#>C$!#?F$2!s+$3!s+$4!s+$5!s+$6p!#>U%ZeO2S8[O6Q3}eQ3[Q3~Q49!$7>%1iO2S8\Q3[Q40Q48!$I70!$J}+f0!$;D%5S8]!#?4~!#?4~!#?4~!#?4y!s%2!#?C%!#xR1KO2S8^!#xU3!sC%JO2S8_O3S8`!sH'qQ8=!#yE2!sf,sQ6pO3S8aO3!#@U'g01TPS8b!#{L%9S8cQ!#r;&8dQ6t!#{&'!sJ$Q8d!#@p%e!s|'!#z,'q!tg'GO2S8f!tV%!#A>%!#yK18g!#AB8!#y52!#A'$0f8!#A',8!#wX?8O2S8hO4S8i!s\/!#xU571!sqB7O2S8j!t@%!#B7+k!tQ-74!t23S8l!#BWC!#mT_!#`+&!#m6615Q!#s6$S8mO3S8nQ!#uB08o!#m9Z!#uBR!$%h%8p!tz-bQ7kO3S8q!t_-r!t_C!#Aabk!#e|08s!#Aae8!#eZ'8t!suDo!#Cqe!#@B$8NQ14Q1:!|O%u!tR+v!#hG}!#gd&S8w!#Cb::O6S8xO7S8y!{#M!#CN&8p!#CN%z!y'-{!#h--!#BbS?!s+$@!s+$A!s+$B!s+$C!#C$$!#7&>!#dB'!$5k+!#3V$|!#Bm$}!#dO'8~Q!#eA08|f7!#do,90!#CY%6O2S9!$52%f8!#_:$92!#C]%5O2S93Q!s6$f6Q29O2S94!#Cm+!s6$5f?O2S96Q1~f8Q8!#CUF!#bufH!#D&$!#bT$35Q32Q2C!#D62!#?'+<f?frfy!#DA$Rp+01W!#DK$AS9!#\,$J!#?[-!$D&$98!#DI~!#DI~!#DI~!#DIf98eQ8:Q8[O6Q40eQ3[Q41Q47!#D33s!#D,,99!#D,~!#D,~!#D,~!#D,l!w:$!#A9$!#A4+}Q1_f1O2S9:!#>wB!#TG-!#6_?!#<^$!#ZUW!$~/C!s%23m!#Z#D!s$AS9;O2S9<Q7@O3S9=Q7dQ!#U,'!#8LB!{,&87f0O2S9>!{:$IQ9;!#F?$9?Q2Uf1!#Ru$9@!$R6/<f0!#R+&{O2S9A!s~$JQ1~Q9?Q3kO2!#4K~!#4K~!#4K~!#4Kf!$ts%kO2!#4S,1e!#4J3If0!#im&pO2S9BO2Q46!#4]&!sU'o!sU+Q3kf0!sJ1!#4~~!#4~~!#4~,^Q27Q45O2S9C!$[8+45!$[8'!ue%!#>,+S9D!$[8/45!$[839E!$[8/!sh0!sF$F!#6F0!$^d&8O3S9G!#SZ~!#SZf!#SQ2sQ!#kU$!#l#&!#Qq'!#S>+s!#Si28fO3S9HQ8<!#Q}1!#Q{,9I!#l?=8?f5!#Qk,5!#Q12!sC2!#l50!#QK55!s<:70!sg4!sQ2}Q1_f4O2S9J!tD=O4S9K!#Qp~!#Qp'!#Of-9L!#OfCG!#P0d!#O[D!#j`E!#iiR7O6S9MO7S9N!#=LN8L!$9i&oO2S9OO3S9P!#Oj244!z>%Q!$6`,!#MDe!#M26!#M%65O2!$2l/9RQ1~f3Q8QO2S9S!#Lh%!z0$T!$3''!#Lh$UQ1~f4!#M+$!#i2+!s6%Wf:O2S9X!#7s%2Uf6Q3jO2!v%&Y!#5?3!#L^]!#LL&!#LI'!#iV1?fsftf{f|p+01]O<S9!#=U$JQ1~Q3r!tY$S9[!#>`~!#>`tji38!$+G%!#<y$!$'m$!#LD~!#LDq[eQ9BQ8;Q3o!#Kq~!#Kq~!#Kq~!#Kqn!#Kn2!#8y$!#8p+!#\B[9O!#wYG9OQ7XQ!#w;,!#5/:!#uX+3o!#AJ$3o!#t&&9\f!$2@$JQ9\!#Vj~!#Vj~!#Vj~!#Vjg\eO2O6!#IA+7e!$bd&O4Q!%AN2vQ1U!%AN1Q!%AI+vO3O2S9]O!%AI@!sM&^Q2!%>|'9_!sX09]!sB/`Q!%AI19^O2S9a!s='s!s7&b!#PN&^Q!tR$!#85$cO2S9dO2S9eO2S9fO2Q!%@g$9_Q9f!#KN&rQ4=!#4C~!#4C~!#4C]5VQ3!%Vs$!}<'rO2S9g!$}l0!%W=%9hO2S9i!#=C-Q5|!sg+!$}F+r!$rc/!se+jO2Q9h!#?a+Q66!sC%Q67!%Mb$9iQ2NQ9h!$rZ%!${&&!sg'keQ9k!#Ke~!#Ke5!$NKK!$p7'Q76!#HYC!$hED!$fSBQ!$dhE!$cQ~Q!#]A+aQ!#Fh$lQ7AQ!$bp~!#9|+l!#9|&!t1+!$aB/t!#n@{D!s+$E!s+$F!s+$G!#HL%B!$TlQ7|Q7}Q7~Q!$SK/IQ8!#GY&mQ!$S;39mO2Q!$R}'!$QM~!$QMC9i!$QM+9j!$QMK9h!$QME!wf$!$QB&9h!#8U%n!#<a$K!s+$L!s+$M!s+$!#I8~!#I8o!s+$!#>Y~!#>Yqn!$K?'sO2S9oQ8;Q3r!$3+~!$3+~!$3+~!$3+y!$JS,!$IID!#Ycg!#YAC!$DND!$Cog9P!#K-HP!#K-1!#8E[HS9p!wB1RQ8SQ8TQ8UQ!$BH/IQ8W!#7I%q!#Ky$9q!$BI`9rQ!$Az-9gQ2NQ3r!#Lv's!#Lk~!#Lk~!#Lk~!#LkgseO2S9tO6Q9_eQ3[Q9`Q9eQ!$Ao$9aQ9d!#J?+!$AV~!$AV~!$AV~!$AV~!$AV-!$>p,!$<QD!$;/D!$9pf!#hfE!$8ne!$8-D!$6wQ!#hv$zQ9O!$>Z-9uO!$6t~!$6t=8~Q90Q91Q92Q!$5d$94Q!$5F&9m!$5F~!$5F-Q!$4V8rO2S9v!#6}~!#6}~!#6}~!#6}gveQ9oQ!#6~$a!#6~$bQ9c!#6r+!$4C~!$4C~!$4C~!$4C~fO1Q!$49l!$2,$!#CQ'!$2,F!$1{$9?Q2IQ9@Q3o!#B5/12<Q!$1a2r!$1a~!$1a~!$1a~!$1aorO2!}^-b!$1a'r!yT$!$1a0uO2S9w!$1a7t!sU+Q3r!$1a~!$1a~!$1a<9CQ9DQ9EQ!$0M1!$0@~!$0@h!$/0,!$+tD!$'{~!$'{p!$'AP9P!$'A&tO2S9xO3Q7dQ!$''~!$''&9RQ9SQ9TQ9UQ9VQ!$%y'9Y!tZ$!$%ooQ!$%@-!}?$!t2,S9y!$%H~!$%HupB!$%=~!$%=zyeQ9wQ8;Q3t!$%=~!$%=~!$%=~!$%=~!$%=lx!#]5Hx!$%=Tt!$%=%t!#[E'z!$%=+z!#KQ~!#KQ~!#KQ~!#KQgz!$%=$!#@u'c!$%=,g05XNS9{!$%B-O2O6O6!&IT'5XoS9|O6Q3[Q3^Q3ag05ZTQ2jQ3]!&;S$9}!~Lqg02D1Q3^Q1~Q4GQ3]O1S9~!&,p$:0!&1?9]Q9~!$xp%9~O2S:1!&1J/59O<Q!&3l'9}Q1~!sW$!sz$2!sz?:1!&2D'O<f>O4Q:2!&4X%53Q55fAO4!&3H+58Q5:fCO4!#4RM<!uY$!#u_&~O2!#4eT!&-|&nO3!$y$~!$y$~!$y$2u!$L23pQ6v!$Kx'!$Kv+!%94>!$uV173O4f8!$Jz$!$w2&9Jf8Q8k!$Ki6!sd03Q8i!$v20!$uz0!$K'~1!$t1&3VO2S:3!%d8?!%lI03gO2S:4!#^Q,!#`IC!#9288x!toHhO2S:5Q7XQ8m!#8k+!tAC!t#?8N!$tK/!sr`!$s~%!%^$g:5!$w&/!sra4!$wv0:6!wl[w!uwBGQ7dQ:!x|+7S:7!#e<N!$xr+:8!#e/~!#e/>!$Nz'4!$tP%!&0g,Q10f9Q2Nf6f!&,U$1~Q27f3!%X6$3Q27!%X5'9!$&\$:9Q:9!$Nq+8O2S::Q1~f8f9O2O2S:;Q1~f7!s@%<!#f,~!$O#%!$,T$!$,N$!%Wh87Q9~f<fAf[f]fsp+01Up+01^O@!w:$JQ:0!#@M$!$+u~!$+u2!#B,ei396cstr!%Wz$3!%T+%!s+$!#B=j!tz%yO!%T=$!#BEk!s\$_Q3[Q3_Q3`!#[`&j!zq$~f0!&c@,!#[^~!#[^~!#[^3!#f|~!#f|~!#f|;!#5V@!#Y:$XO2S:=Q!%J8-!#6>I`!s[0!$r`I3Xf0!#4t$3jf1!$rG2!yl+fjO!%\0$!$Zg$j!z,-!#Mn~!#Mn~!#Mn~!#Mnf!&nU,g05\:S:>O6!&|h%!&jo%!&[#$!$P:'w!&j\%!$rn2t!%$:,:?!~w~!~wrg05]`Q9?Q9;O2S:@Q!&TB'!s:+A!$CD&q!s:,BQ9;!&TP,9;Q9?O2S:C!sR&:BQ9!&TS&:DQ:BQ1_!#L\8mO3S:E!#4?8!#hk~!#hkX!$G$;!$r62!%FM's!&A>+p!$r#3<O3S:F!#M%%!%FV/_!s/'f!$rE%Q!&?c3:G!#ML>!#L`%6!s6&70f6!#LX-S:H!&?o36!sh:73O4!sd1!%EF6!sG-!sp29J!sC3!s2'S:I!t[%J!#N8~!%<z%!#N,&8nQ!&8q0:K!#HwAg02JZ!#I8N!#ynCXQ9<!#`2'!$q[88O6S:LO7!&81Q9!&81C\Q7AQ9=!#J\'O7S:!$T`D!&/%D!&-TC!$38,!%A>-!#K;c!$QT%i3:4__p3pB013:!}c?!#KC'!%}a,6O2S:N!#KM-S:O!#5d%:Af7O2Q10f8!$sx'!#55+PQ!$s[$5O2S:Q!sG&!&Rx$S:RQ93Q10Q84f=O2S:S!%AE%Uf7!%1p$:T!#pNk!#KP$!$Q{%pB113:!$sQ$!#7=&fOQ9;O!$sa=Of?fPftf{!$Qm$]O?S:!#?2$JQ1~fN!%3A,!#K\:!#?sv!$sY[;3z!%zp$3;!s9$!#Af$!$$q~!$$qtt!%3T1!s:&|O2e!#?{,vQ1U!$%0+!#?h~!#?hrQ:@Q!#>a7!#>T~!#>T~!#>T,!#=9,!#;%D!#9}CQ!#7M~!#7M7!$Ao-!#7Mj!#7ED:OQ:PQ:QQ!#6<$!#62'IQ:T!$622!#60sQ!#5G1r!#5G~!#5Gqp!#5@~!#5@~!#5@'!$73/!s:%9^!s:$!#u5$w!#u//Q9|O6!#u_+i3<1H!sv$<i3=3RX2!z&$=i3>3RX1!s3$>f1f0O2n200100001012!s/$00!s`'?2Y!#?&$?i3@2Y!sk%@i3A2Y!sj%A!sj?013<!t2EB2T!t2%Bi3C2T!t2%Ci3D2T!t2%D!t2cQ1NfmO!'It7N!'It$10Q2i!s+$m!s+$!'N</Q2qQ2sg05^BS:V!'So'2Q2v!#RF%!'-W$2!s$%!s8$2O2!$<+%!'eO$!~,$~Q1w!#Rz+p,4H!s@$`fY!xP%1wQ1`!s_'LQ1U!'Qf$_cS:WQ1zQ1Tg05aOS:X!'Q-$!sn$3Q2!'C\$UO2Q1SfiO6Q!sU$g05c1S:Y!'T^+S!'T4&!'Rj%Q2gQ:Xg05dSS:ZQ1zQ2r!'Re$f0!sT$S:[O3Q1TQ:XO1!t>,!tl,!sh%Q!sc1Q1Qf0O3S:\!sc69{!sW8!'B\$:]!#SO$!u<%!w|'!t1-!wE,!s`'N!tw&^O3Q!ub,!u_-!vc&f<S:_f0O!&Gq$3g05gd!vM+_Q1SO1!sY0!'U#$iLS:`f!'^Z%:`Q1W!s1,!'kt$O1g05k1!'in,:aO2S:b!xy+!vO1!sc&UO1S:c!s4%!t-$!sW@c!s+-!sU&a!z'-3Q3[!sK1c!sG$S:dO2!'WX$lTS:e!xG&UO3Q7yg05lkf2O1f0n!|F%!|^+i3E1q!s1$EQ:ceS:f!t/&:dQ!s2,aQ:fg05nOQ!'pE0brk0!'T\&!'A]&limg02R6S:gp,3HspO7!%,N%!ve&faO6Q1WfeO6!w\&g060=S:!'m@$eQ!s/+!z<2!}[&0!%-#7!'XO%:iO2S:jQ!%-%/v!%,O,:k!sB0:i!sB/l!t+-v!#[,$5!'P~$IQ2vQ!t'%m!'c-,Q!$VW-2vO2S:n!s<%:mg061h!yC/oO2S:p!#3B&!#3V&S:q!~?-!#8?$:q!|%,!uo%:q!~21!v24:nQ:p!sz,r!sz5rO2!wI0!t#&r!{E+!t+21_Q!&TF%62`S:sf0Q1W!&TJ%S:t!sC%Q:sf1!&Ta'!#?h,5!{F7_!s[,0f1!s[&!so-!#50$!sp:!sd0!sP,f0i3F2Hz!{'$!$}T$5!yu1Q1_Q!t~0Q1S!t56e!#5D6X!xo$1g064HS:ug065kS:v!'`W$67N!u5%:uQ!s:+91!zG%wQ!}<$g06:TQ1zf1O2S:xf!#Sn'i3G1m!u'$G!#68:XQ!sl'Q:x!~'$!t~'013GO2!u]'!tz+!sU0W!sU1!#61<!sf,!uA2<>O3S:y!|o$!%6T$!'RR$0YiS:zQ1zg06=af2O1!#Ui${!sG%f0O2S:|!$;9$:|Q2IQ!sA'Q!s]'?D!s]'!s$%S:!'R^&!wj$!so&!vR$~f4O2!'fe%!zN&@fS;0g06AcS;1f1O1!{&+!z]&;!#GS'i3H1apB113H!v+0!#;0EXQ!ur%!ti2:~!z;$S;3!'i>$;4!sB&;0Q!t\%!u#$7vO3!#o[-!tNB!xa,!tB-!t%5!{^,!t&=!~F2!y;4!uK;W!w,';2!u/>!y]8Q!s+$~Q2nQ:[!',W$2V!']I-;5!#;88!sY%\O1Q!sH5!s{,f0!sG5!'UE$n!#:0-O1S;6!#oD-O2!#Bk$f0!sd,!$Wa&2V!#C/%!$X8$!s[0!sS4!#{T&!uO%f0!sJ13TQ3Y!#Vyx!#Vm<!#Vg4!$;nHPO3S;7!#{QE!#V\,!#zyn!s%%!$I;2{Q!%_G$1Q71!$9GE!$3W?!#{%$!$8c&!&-6%;8!#{9P!$9Y$!t{$7\Q8pO3S;9Q7`!$VA$!sE%;9Q;8!$9U-!#V&K!v$-~Q3Xf!$1e&IQ2U!#<>$S;:!%Xy$2IQ;:f3O!$da1!#U7-!#|<,!'6Z,!%}^&^!$+_%!$Uu&2V!t#%;5!#U:&!#|+~!#|+>!#TV-!#TJX!#T>q!s+$<!'k=/:>O6Q;6g06B[!'q':O6Q2nQ1QO1g06D<Q!+8j52O6Q:]g06E!#C:$QO2S;;!#@1,!#Lo$!#5f%^!sp$FE!#Q7+!#O31e!yT'!#=,$rf0O2S;<Q10Q4!s+$!$1/$GQ1<Q1fO!yf$=g06GhS;>!#O^%!#P4$g06IRS;?!#R5+i3I1YpB013I!#7Z7!tK/!tA/;=Q!t&'Q1Qf1O3Q!s}/!sx6=!#JZ&Q1=!s}<!u@$:~O2Q;>Q:]!sz&S;@!s}1i3J1b!s3$JQ2zQ!'xX2!t$<32O2Q!ss1S;AO2S;B!'xd4;B!}9%!'xd,Q3:Q!'wk-!s]%!'wk0!s]/!'x#'ZQ1_Q;AQ3kQ3[!x4%!&/i$;CQ10Q8!$=/&3k!'y[$;D!uw+Q3kO3S;EO2S;FO2!#9p~!#9pnaO3S;G!$vA~!$vA~!$vAn<Q!&%HR!$vA%;Q!&%%<qO!$5^,9;!#tc,!$5R~!$5R'3<!s2$!$5Xj!#8^~!#8^KQ;CeQ3[Q89Q;F!|u~!|ug!|h_5wQ5{Q5}Q65Q68Q69Q!'W8$!$Xe~!$XeM!s%+!$352r!$2V26sQ9HO3S;H!'Ln7N!'Ln'!%~f+pQ!'LE&!$323!%~J@;!$2V7;Q6~O4f;!$2V-!sQ,!sK,!sa872!sa3!$396!sd'73!t5;!t'65Q8hO4!'Jj-!tT:7Q75!tT5O!$['~Q!$TL%!$Zx'Q!&Q\0!#x'C!tIbk!$5<0W!$[xd!$3l9=!'DwH43O2S;IQ!'Fm'!&<G%gO1O1O2!$41'!tk[fQ7]!sdF!vtb_!vz'`O!$`D7ZO3Q7\!w2O!t=?;I!$]%P!'Bt,s!$Zl}!%aQ4H!#5@G!'6t6;O2S;J!&'--!'6q1;J!&Q$-Q10f=Q2N!$Zl&Q!$[/'3O2Q80O2!%bA+!'6\-=!'6\$!sm,!t/$;!#jA$;KQ;K!s9&:!s9&LQ10Q95Q1~!'8%&Q:9!#@2'!s+S!%bvf!$\9+!'560!'53Lj!$\J$Lp+01UOE!xp$JQ89!#@O$!%bG~!%bG=!#BAe!%bM4!#BG~!#BGL3[Q;DQ;E!#BC~!#BC~!#BCE!#L,~!#L,6!#_L?!#=s'!$6]C8!#8=H8L!$jB/!#6EH!tv'~!#rm%1~Q9@f!#^$7f0!%m\+fpO!y`$2JQ;D!#LQ~!#LQ~!#LQ~!#LQN!#\F-;>f0!#V^&p!#ZF+!$Zt&;>Q2f!sF04!&'E%!#s|$!+Gz&f1f0O4!+Xt4Q3xO3S;MO3g06K;!sD5!sh,2f1O4S;Nf0O5Q5T!t/&;N!#l]/3!s=,3xO3O2!sP,!so+3f2O4S;O!s_9O!s_$!#}{,GQ1<f4O2S;!+VK%f3O2S;QO2Q;?!z`%3kQ;PO2O2f0!t;34f3O4S;R!t;1g06KY!#}C/1!+it+!$#O%~Q:m!#:2'O!#~[+;S!sr1S;TQ1KQ!$'g'!uK0;Sf1O1!|J-6S;U!#=\%;UQ;T!s2%g06L4!uu$S!tw4LV!+Up;!u\+5f4O4S;Vf0O6Q;SQ;VO1!uL4!&1U1!sb'6f5O4S;WO!vu$X!#im';X!&2W2!sJ%O2!v4-!wn37O2S;Y!s3&6O2S;Z!wn2Y!wn&!tiG8f7O4S;[!tE&!t7-!sS69f8O4S;\!z4$!u03\!u04g06N5!u20:O2S;]!s3&9O2S;^!u2&S;_!u5']O2S;`!#`n~!#`nnl!%0P~!%0P}!%0D18<!#V30DO2!'$n$;a!%0OI!#SP%!%05,!'wi-;b!#U'6!sH0c!s5/!#uea!#N5%!#tr&d!%%;/!#N1_:3Q7dQ!&ym'!#QDY!&y=<6O6S;e!#wXJ!uP%!$aV'!#O2]!#N`4!#~c$f1O2!%&,&4Q29!#Mi-4O2S;ff6!#3?&f3f4O2Q9;O2!#LTQ!&Q>%!#Kf4!#31$oO2S;g!s3&pO2ffp+01Xp+01\O!%Le$!#x7&!sM+nO2!tZ&!#g6~!#g6~!#g6~!#g6O_eO3i3K2R!#s2$Ki3L2R!$KB$L!$Jz&111!$L-9M3Hin!sS$M!$By$!#?l$RQ3xO3g06NO!#8r/5O2S;hQ;P!#:t1h!#;Q%1Q1KQ3qQ;V!#@`+VQ3w!'cE$3kQ;Z!#;D$!sO+W!$5[$!s4%!s/$f1Q;\O3Q;`!zZ%!sU/!#;4'7f6O4S;i!sd/;[!u%%iS;jQ1K!sP$K!,5g'Q1=f0f0i3N1pn200113N00012013J13Ji3O1e!v$$OS;k!sv$\f0!+wH$1=Q3pf8O3Q!t$=1!s{7!sv'l!u30:f9O4S;mf1!t,,lf:!uB&!s3$;O3!un&!s5$<O3g00bSS;n!s8%!sp$!tg'=O3S;o!w$&:~O2S;p!~6'013J!sP,<!s}$;oQ!sn&p!sn$!s^$8:O2S;!$G`$JQ!t63!wD10f?O4O3Q;qi3P2HepB113P!t;-!sU0Q3lf>!sV%!tD/!sM70!s}&!sw%i3Q2s!$A=$Q!sV-qO!$6-&!$}M'!&pc$pB0125S;r!#@-~!#@-nsO3S;s!#yv~!#yv~!#yv/!#T8E!'Q}+!%0:E2Uf0!$pg$;tQ;tO2!#:A$!#yS'O1!s[$!%01$k!#yQ~!#yQ~!#yQ~!#yQS8:Q!'eD}!#^0l!|?~!|?o8PQ!'V[=yfzp+01Cp+01Dp+01cO!{s%JQ!'VK&!{0~!{0~!{0~!{0MZeO2O6pB013Pf?f2f0O7!s4+3f8O7f>f0O!sV$2]pB012^f=!s8+^!s8$!$_X%2!s00!sl$<!$_r&3<n2012!#>4$010101Q1!#nL$Kf0Q;[!#A/+^!#HF+013NQ;iO1f!,9|$KQ;[O2!t0%3<!tv&!#Bl,W!#Ax$!#B?+vQ;i!#B?+i!$^T$!t6%!#C-$8O2S;u!#BI-v!t[&!s4'!tq%1!#=j+;f:O4S;v!sp2<O2S;w!u2'!sv0\!sv/;m!#AT-;k!s:$v!#Aw-uf:!sI0lQ3v!tM,<f;O4!#AG-sf<!#AG+sf=!#AG-sf>!#?4+sQ!#AB+uf?O3S;xQ!#A78uf>!#A7$x!sc'!#Y=$!uf$9oO2S;y!#A70!t'+K!t|00fA!#@8$y!#A16!sO,Q3sf@!#A1-u!sv8Q3s!#A1&!sw/Q!sP-v!#A'+rQ!#@p~!#@ppuO3S;z!#@p~!#@p~!#@pQ!&O4,!#@pE;tQ2IQ;t!${P+!#@n>r!#@n~!#@n~!#@n~!#@nP!&Zx~!#@nn!|=~!|=o9pQ9r!#@n;!',m%Ep+01Fp+01e!#@n'!&U?&!{0~!{0~!{0~!{0Ms!#@n-A!#@n/A!#@n%@!#@n3?!#@ntm!#>l1;O2!#@u2\!#@u-m!#@u>[!$x+&Q;`!$w~4f0O1!#]`'002!s/$11!sFF!#xh$!#]w$!#^J,!sh0213M!sL%!#<h$!#=g%;>Q;M!#yV&e!%-+-Q:]Q;;!%-4+!sW$?!s+$@!s+$!%,3c!sL$B!s+$C!s+$!%+yeffM!$Z@3!$Yq1!%$4+f0!#gv$!$X[-:^!$XQ7e!$XL&4brk0!#Bo'f0!$p,&0V!+z1%A`S;{g00MES;|!$pu%;}!wi&J!sm%g00`fS;~!$qQ$^US<!sn,_AQ2@O1S<1O2!s;%Q;{Q!sq&4S<2!tK+!t[&!$y,&3Jg03>cS<3Q13!z5$13!$n>$!#E,$3f2O1!,6d$!s6$_Q2Gf3f2O2!s/%!+\@$<!+HL%!sI,2f1!sI%2f0O2!sc&3f3O1!sA$!%Jb&<5Q<!,T_$3f4O1!t$$!sB&g03?Af2!tJ%f0!x-+0012!s-%0i3R2b!w4%Ri3S2b!}T%Si3T1!#f=$TQ!uO4<5pB113R!s+$S!s+$Tf0!,e5+Q!w$$Q<0!,J7&@O2S<6g03;CS<7!vy$|O2S<8O4S<9!$m|&;Q6!#yW&<6O2S<:!s4'8O2S<;O2Q2P!$nf%!vC%H!$}Q'5S<<!sn'@!sH/!s}%f0Q!sf+!sX'g00<!,v8%!,Ee$>\S<=!xf%g00CEO1O2Q63!,=w%26Q8AO1S<>!wv%?!sa+Q!s\-EB!s\&Q2;!s_&<>O2Q26Q19O1S<@!sd%A!sd8G!sd$!,@?%O3S<B!sM8Hd!sM&env!sM$C!sM8JF!sM%2L0O3S<D!sK8Kf!sK%1WO3S<E!sJ5!{i&Q6_O3S<F!sh5On!sh&GO3S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<M!~W%<?Q<M!wi2Q2@!wj/S<Nf!sO+0Q<AQ<LQ!s:%!s1$10Q<BQ<K!s:&!s1$10Q<CQ<J!s:&!s1$10Q<DQ<I!s:&!s1$10Q<EQ<H!s:&!s1$10Q<FQ<G!s:&!s1$!yf%6_!yf5Q2@f0!yf2!sU'`Q<<!#D8~!#D8e!%Lg,g01=J!#Mj%oO3S<O!'4&+6_!#<b&S<P!#Da0!'Wz&7O3S<Q!$ua9!#C`3!#DPX!#z>/!s%'!+D=:8f!&1v/!sM3q!s/&9H!&2E8O!&2GE!$UZ18jO4f7!$V',7!&2Y37Q73!$WG8!s^1!$%?N!$Q%`!&2<=3i!}6%RQ!&2/P!$Rba!+&w68pO3S<S!tg&7JO2S<T!$Rej<T!&/t0<U!suC!&0>D!&/MNAQ<S!$'H/!$SXhQ!|=8!&/40!#4o$7!$Qt1!%c;63!+@z$!sJ+:RQ:RQ10Q9WQ1~!&/f+!s^$5Q:NO3!$+37!s+/!$QmIf0Q6LQ2K!$Q986_Q2Hf9f<p+01Hp+01Mp+01VO!#NU$!,}M'HQ6`O3!#NF$!#OZ~!#OZD!$FN~!$FNY;Q6`Q2PO2g01Pc!s3%!#:Y~!#:YpQ<OQ!#:61!#:%~!#:%;!$k4/v!'jH56oQ8a!'i|-!%wr:8^!+>-48_O3Q!$kk&!t%5!sa%j!s+$kQ2?O1O2!sn&t!'k?7!#;$E8if2!#:6,!&FI%!+=E08j!&E{1!#;$:!+>{69J!+=P2!$jQ~!$jQ1<R!$jQ~!$jQ3!&BS%!#<X1\O3S<VQ!#:ll!,4G%\!$@<g4!&Ym/!tfaBQ7dQ:4!srJ!#<sD!+=jE!',t,!&]8[<V!#k9'!#?'?V!';G;!$jApQ!#4%:!$iu,!+;i+!$id1!#=b$2!#=b1!sG%8f2O3Q2Nf7!#Sd$::Q;LQ:9Q:!&_<,8!%K%%8|!'<XJ!#>5[!s+$C!#>;$<;Q2KQ2H!#>A:f9f<f`!$$}0!#>J-!&F#&!u>+6`!u>%!#;=%!#oa&!#>W~!#>W~!#>WyO3O6Q<;f1O6i3U3_H5pB013Ui3V2U!#g5$V!#aiBi3W3_H!#cD$W!sS+1!sS;X3_H!#_4$X!sSEY3_H!#]J$Y!sSEZ3_H!#]k$Z!sSE[3_H!s3%[!sSE\2_H!s2$\!sR?213HQ<:Q8;Q2@!#s$~!#s$f!%Ks~!%Ks>!&n#Ye!#7pA@!&mUM5XQ2NQ2@!&mM&<W!&mM'<W!#3,~!#3,D!#3#~!#3#X2O6!#er&9O2g00iiQ<6Q<8O2O6!%Ls$3<Q1!#jL,Q<2O3e!#k4']2Q<0Q<1!#b?'3!sm$d_Q1z!s@24!$11&!#h+'}O3eQ1bfU!$1K'1b!%^,'OF!%IA+!%Y,&!#mV/!%_B%Q1dO2S<XQ:|!#n,%J!sR7:|Q2H!sG+!$/C~!$/CmOO3S<Y!%Vw~!%Vw@!$-kY!'GI%\!$-kMf0!$Mv$!&Q`&H!$-]-2H!x&$!}s~!}s~!}s|Q1dfQO6!|O+~Q<!$mh&1bO!%|Q+Q1i!w&'Q1i!$Q{&!{i~!{ig!{\~!{\A!#:`B!#K8D!%6O+!#:D;~!wZ$iO2S<Z!#:<+Z!{G~!{G~!{G~!%zt$fL!{E%!-iN'6Pg!%[,,f!-Ba$Sg06RJ!s>-g06SnQ2RQ1@!{o$[Q1]Q1[g06UMQ1=!$Zn'3g06UiQ1=O1Q!-lm%f]!&Z;%!sZ&Q!$~-%=f0f1O3S<[!#bu&;Q:~!,}O%!,FD-13N!t&%!s`-Q1]O3S<\Q7y!sd,!$/<$2O2S<]!sn,!$-[4!s+$N!tn?!tb%2bg06VES<^Q2R!%x~'!tf9!tY+2bQ!sV%!%z3&!tN_Q;0f!%sc2!tNE;0f2!s[2!tSL!&2c02I!y?'Q2SO2!xU+5!#5d1!%o'%SO2!-qs%!#5o~!#5o~!#5o~!#5o,_!s%<!'&a>w!'&aV8h!%N3/9!s2-!&\829!s6;~!s]/!%O}80!,=\/!s`'73f9Q8j!%O$~!%O$8!+y|343!#Fz$!#cmQ!t?@!t9%!%M8$~O2!t;'9!#xy$_!%re+3UO2S<`!#aqg\Q7dQ<_!srK!#aOO!t^V<`Q!'+Q8!vXFBQ7\!%t~$!%=N,O!%LwyQ!}'>!#aO'5!#aO+9O2f6!#aO-~Q2I!'#r$!$}[&2Q2I!%LL'92Q10Q84Q:!,Z8%7!$}d+!+P_%f7!#aZK!%KLU!#xi%TQ2XO1Q2W!#aV81w!#8/%2Sf<f^f_fmfv!&Cf%O?!w#$!$~>&1i!#7x/!#B/~!#B/~!#B/~!#B/'`fYO6O7g06Wk!#A]$!&GC1!$@w%2bg06YJp!-uv4f0O6!&2[$<aQ!&/>,!#?-'!s;,<]!&/S,!&0o-3!&3P3!$be%!tE$ZoS<b!tA,;PO3!&4E0\YS<cQ;PO1!&1X%!{|$2!-Wr$<dQ1|f5O1g02N=Q4[Q3eQ4ZQ1i!#[`$e!$As+f!s/'g!s/'h!{E33!&VU$!&0\1=Q!ur+;3!v'&i!un/!}0$!u&$!t&'!t#N!sq1!&5[$<j!vd8!&5X'Q!uC'!t<B!t0+;nQ2bQ<jQ2bQ2bp-0f0Q7yQ5cn0113J0002!#Bb'OQ6:Q7!$eM$7yg035E!tp,;Q!&6&$!tm44!&6D-!xN+Q!xI0h!xI0Q<cQ;h!xD0!x<%6O1Q!x#,!s+/!#Cp$!%,L$]2H!&>#$]!s+$\!s+$H!&G5<!x60!&7B%!&@?&Q!xy7!+~K$}g01a@f0Q1vO2S<k!z;$=Q<7!&?d&<lQ<l!#F~/T!|d+!|[%f0!&</&<m!u\,1O1g06^@Q:g!&Ic,php,6entryw!&Iq%5rdrawf1O7S<n!t60HQ4}Q<kQ2]!t`$lO2!+nz+!tS%<mQ2]Q<dQ<n!sC0HO4Q1xQ1zQ1|!#M]$_aS<og06aEQ1v!u&%3S<pQ!-q=%_Q4>Q<=f1g02V^S<qO2S<rO3S<sQ1~Q4>g06bhS<tO2S<u!$hw%!$Mp$!sR%v!v2&!sp%:|!$B$$3JS<w!#`Y&2spQ<wQ4rQ<vg046FO6Q:zf1!sh$g06cc!ti&1Q<qf0Q7wO6O6Q<se!&M$$!#sA$g06eR!-`E$<xQ10Q<uQ!#NI'4>Q<!&K^'<yO2S<z!$E}%xQ<zQ<uf!s1'!s`%<y!s:&uQ<yf!#nZ$[i3^3Hhi!s3$^!#pk1!$N-,p!#L?+\!sL6!s/&i3_1v!{:$_O4i3`3Hag!sZ$`i3a2E'!s2$aQ<oQ<!uX%!uB%GQ1<g06fM!&Ly+O2S<{Q<r!$YE$<{Q<t!#xM/13ae!y''_!sk$U!$L^,BO1S<|O2S<}Q1!#\9%<]!#MH&g006[!#wB%26Q16!-g|&cO2!/#O$argc!,Ss%g008Z!#wo'!$L&&!sN&envcQ26Q2=O1!sS%6gFg06gbS<~g06h@S=0Q!-n2,Q6!$Mi$8O1S=!tD,O2S=2!x<$S=3Q;QO2g03>FS=4Q;Q!sf%Q=2Q62Q!s[$!tQ%!$N\$3h!vK$=5!sl%6Q<~Q=0!-o#&;QO2Q!sl$!-g?%!sL%7f2!#5--=6!#;D-=7!#4s&!#5O+~Q=0Q=3!%:F$=4Q;PQ!t@%!s_/!tH1!sP+!tH-!sT&~Q<}Q;h!$w4&!t/0h!s]&h!t//g06h]S=8!sK'ZO2S=9!sN$Z!sN$S=:!$WN$!sw'=9!uI0:!#7>'!sG+!sp%Y!u91=4Q;Y!sx$!ty0uO2S=;f!sb2^!sb5]!sb/!#Fy$!s[,!|F%!t#'!$Xv$!{7%S=<Q1~!sF&!sU+2!#X^'S==!sO%Q==Q1~!$Y|$!s8%g06i@!s`%!%;x%!}p7G!#6E$S=>!te&=<!|S$G!#82$S=?f!uJ%w!y0$1~!s3%!&3?'!-hh%!zG$4>Q4QO2!-e'$=@O!-n8+!xg$=@O3S=AeS=BQ=A!#nl~!#nlb]O3S=C!#WE~!#WE;!&r@5!%QY2!$<6$c!ws$1O2Q8<O3Q!%QVD!%fy$!s1$!%Pr$!s1%b!%P}0!#V$E!$40V!,93'6!#GD$dQ!-7Q'Q!%OM0!#Ub\!%RJ&!,kc-!v?$7kO3O3!s8&!$]F$Q!'XiO!%Qs;9M!#S|K_!tl'!tT%|!tT4S=D!#T%]!+[u=!#:m-f3!+}C$!#Pt%2If1!#93$f4O2O!#9`$!&Jo$0Q;f!'19$~Q2Uf3!u%$f4O!%R1S!s+$I!$uT$1~Q4l!,i$$4l!%R<2kO2S=EQ4>fif^p+01E!$u^'!tR$Q4>!tS$!sU&j!#:P$F!#Qe$!'T<~!'T<>!#Ry~!#RyY~Q<}!vB&=!vB%G!u-%!%Ux$^p!#Jg'28!$2F@2!-9P$8!$jI$!#=a5!#=&'!#=a3=8!sN/ZO2S=H!#=,$!sQ+S=I!#=11H!#;|/I!#=15!sx+!#=56!t$+!tQ&!#=--!s_+!#=26!s_3>Q=?f!sY,!#;A&!s7,!#;E'!#:i~!#:i^!#:\~!#:\@Q!#`p4!$c`>!s/$:FQ;aO3!#k$J!'Gn$!#if'!'G=6!#iw&!'Gi/f6Q!'F{$!%e&`!#{b$RO!$Jjk7W!srhk!$MFl!#<@/kQ7RO3Q7W!#;}k:L!sd-!#;=&!#hDg!&5w9;fQ9W!#Ed$f5!#FG&!#;F$6f7O2f8!#;]%!+6&%Uf5!#;6$!+6$F!#gUH!%fY%4IQ4Q!#QG&!#;F&!#;<$JfMfR!#;@&!$a'&!#:~~!#:~~!#:~|!#:lF0!#:lBn21!sJ'!%-[1!s~&!#jM%Q:og06i`!%2`$!sh%3H!#V^%1~Q:oQ:~!#V|/H!&vB$!%}:&!&{e&!'#^81!%x{%;nQ1L!sS'Q1L!sf&3!&|w+f1Q1UfdO6!sA&2!%1x'2!t?$!&}_%e!'0c+!#D#&v!tC&!/ZL'5O3O2S=J!#D4'=J!tf35!tf&:mO!%-;+OO2!$$X'100i3b3Hi!#Zs$b!wL,!s2%21g06kCS=K!uI$eQ!s/+2!'#j:k!s+$lQ:jO!&%9+=L!'#r3=LO!&z[-!s8$Q1W!'3z5!t&%!/_3%6m1S=Mf0O1!,Qu%12!&cK$!t'&!tf8!t-&!%kw$1Q!s^'S=N!te5NO!'3X5!sm7N!tM0!u+0g06n^S=!/xx$6o7S=Pg0703S=Q!v]$g070!/xb-=RO2S=S!t[-2]g071aS=TQ!sZ&!#T5$=Tg03YOS=UQ:gO1!sC+3Q;nQ=TQ!s>+TQ!tM$Q=Pf0Q=RO2!un$i3c1k!xM$cg07!#UK$=R!%?h%g0739!'1THQ:gO6O4!#Uo'VTOPQ=R!%Nt%!s8+1_!tT+!th'!#XP$!wI'5g074;!sH1!%IE&2!&jb5g074Y!/XD-O5Q=R!%=<&3<!v-'!s8-!x3&!tV&S!w~$eQ!-[w+757!}e%7vO3eO^i3d3AB!|9%di3e3AB!#dx$e!#dE<!t9$Hi3f2B!$VW$fi3g2B!#g\$g!s^B<i3h2!t?&hi3i2!t>&i!s^Ej2I!t>%ji3k2I!t>%k!s^?!$Uw$l2I!t>%l!#JW1!sR6m2I!t^%m!sR?!t^%n3M1!tS%ni3o3M!-]-$3o!t`Ep3M!-]j$3p!sSEq3M!-^N$3q!sSEr2M9!s2$r!ubEs2M!#8i$s!sREt2M!$\`$t!sR'1!sR<u2M!%EQ$u!sREv2M!$]l$v!sREw2M!xn%w!sREx2M!wa%x!uREy2M!x$%y!sREz2M!x#%z!y6BHo").
Qed.


  Theorem init_cfg_eq :
    init_config segs apc ph sp brk0 mbase rdraw lim inp = cfg_of segs R0 (a_entry A) FULL0 model0.
  Proof.

    unfold init_config, cfg_of, FULL0, entryw. rewrite init_mkst, Hapc. reflexivity.
  Qed.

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
