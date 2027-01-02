(* TRIAL NOT-OFFICIAL: AS/AsanNodesStartX = our text + 's own edits to theories/Common/AsanNodesStartX.v, 3-way merged (proposal md5 ); the old text is kept aside *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk StepTac ShapeAlg SpinAlg AgentLib Hoare RefLayout
  AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import AsanNodesAux. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanStartLoops. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import AsanPlanCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanNodesStartX () := KReplay.lz_vm "#&&@I47Corelib4Init9Datatypes4list00I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS:AxSymExec33AX24expr00I;!t>x4UnpW2AS8AsanPlan2AP3acs!uW~!uW33env00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!wb+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!yb<6option00I!ut:?!s<25State5Model00C9!wi{8ShapeAlg4TSet!z:~W2AS=!z:'Sound3APS5cs_ok!vW45Logic2eq!vq>4bool00C!u%~!u%86alwaysK!tfA1C!}}~!}}26node_xK!t@~!t@25xnode07K!{VC1!xG83and!{;~S9AxSymRun39env!sP%!wV~!wV33nxtC!~FJ2Fs2FsC!~tP4m_fsI!v\|7SpinAlg9srealizes00C!xW;3app!#5&J<MemImageType7Segment!}x~!}x<cfg_of!y$~!y$32pc!t<~!t<37reg_lit!}T<3nat!#;;-!sE7!}p-!#<j3Z00K!#7W:1!~rD2I!#<\E!z0=4andbC56Stdlib6ZArith6BinInt1Z3eqb!w1~!w138x_pnscan!xM~!xM4len_!u]~!u]62k!uW~!uW43reg!t=~!t=35eaddz!#=F~!#=F2e_str0!#F[=Z02!t^~!t^39kwritableK!#LZ~!#LZ41!uy@1!~C=le!{d~!{d46img_lo!t]=add!t]~!t]8hi!#5<~!#5<2fresh_ok!#5<~!#5<2with_ss!~g~!~g4mk!t?~!t?6:!#94&_kC!}0~!}006sr_upd!t>~!t>3_reg!vt~!vt44a_ss!#4x~!#4x5!#7U~!#7U28kn_havo!#E%~!#E%28kimg_cutC!#C~66eq_ind!#OR75False!#U894True!#D{9!sB%1!t?89!s{$_ind!sE87f_equal!#Rp~!#Rp13acs!#UK~!#UK4a_map!|f~!|f47a_tots!#A`~!#A`25a_ylo!uZ~!uZ6eager!uZ~!uZ6vi!x6~!x67ghost!#3E~!#3E2a_abyte!#=d~!#=d3a_brk!#9n~!#9n4fd!vs~!vs6tidse!#U><!#o$$2!sFB1!#Sq;9andb_prop!#Fz;6eqb_eq!sF<2le!sb=leb_l!#`$~W2AS?AsanNodesStartX6!s2$D6len_av!tK~!tKCe!tK~!tK@usp_!#6T~!tKD!#L'~!w=Ds0!zO=of_nat!{v<6length!u3~!u3>7str0_ge!tL~!tLDnw!~G>t!#S#<pow!x`~!x`?bsb_nw!#j~J>Riscv!sE+8is_ecall!#rKA!#It~W!#i977hull_ok!{1=modu!#Aq~!#Aq33KHI!u~~!u~:co_sinv!tG~!tG92uE!vz~!vz36e_envp!#Tc~!#Tc/2!#::~!uT5V_ENVCC!$&>?7Z_to_bv!yy~!yy=know!wC}?!wC,!tD$4AX2S7know!#_Y~!#_Y$!{@6Mr!tB~!tB9=!#t`%_sound!#~W|7CatExec>cat_string_off!#:W<mul!zUA;bv_unsignedC4!sm&9micromega;ZifyClasses;rew_iff_rev!#W]2Peano2lt!siB9and_morph!sOB5mkrel!$/b;3nat0!#A>34Znat5Nat2Z6inj_!#=h4!sH-9is_nonneg!tY69SatDivModCZ_mod!sP&!sW'!w5;>pow_pos!sNC:pow!sJ&I!tK5:ZM!v1,!s_$!yZ$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eK!#_04!#?V,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PE!#r$%!stB3Op205K!uOA1!v6<8B!t\&C!x_@CZ!sT$Checker!#3U%!sX@=!sX0C!xs<4fi!#4H~8PropExec4getr!#>#~!#>#/5two64!$'q=N00!#5W@5bv_eqK!$@jC1!smA4BvWf!#fK78!#h'$_!v3{!#:4&<!#J`'Aux=!$&B%!yX&!#p;~!#p;/edenot!#<n~!#<n79reg!|;'!$H+>3Sem5alu64K!sN@5Instr5aluop!#l198!#;P$fl!#:hA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#;}Dapp!#8v?2!#5cD3!sIE2!#6-H!$%9<9mod_smallK!#55?!#;H/!tDE5Psatz06!sOK2!tLN1!s{K4!v^>3Pol!$+fA3!x-@3!#;bE8!wdI!sqG!xzF7!#9L}AgentLib7u64_lit!#L3~!#L36u_add64!tE~!tE7:!#6E$!ug~!#<85mkAlu!u_~!u_7;!tC$_!#9'$!#;e~!#;e1?!$8@'!#9+@!#_FBstore_ok!vU~!vU76estart!$+R~!$+R/5saddr!#7t=6to_na!#do<7add_0_l!xR~!xR42Hv!#4G~sanAcct9mrestrict!#H&~!#H&&mks!|6~!|6$!#hW2>asanreflect_fx!u\~!u\'7seg_romI!}KY=machine_state!$Y]~7StoreOk=!~e'_mono!{J~!{J4;Mr_grows_!{S~!w`,8wrap_mem!uZ~!uZ4A!|p+_Hv_high!#fY~!#fY15e_sp!#vo<3sub!#AWD4!$]uP:vm_init_sp!s_Q8m_vm!$5k~!$5k%!$\@6o_top!tF~!tF94atop!{_}>AsanStartLoops7pn_loop!$[B8or01!#fx~!#fx$Avalid_argv_str_nz!y:Q7in!sc$!s\K3Run?total_arg_bytes!#Ye+5Lists7ListDef6Forall!$]R3!$ik%no!#gE+!s_%4List2In!$gSM4pathC6!u3JSys2Fs5Namei>path_has_slash!tBN8!s`$eqb!tFX;dotdot_!u/$!uv7t!#i^2!#jl&e!$gB~!#>'7!$#\%9rd_str0_jC!xY:5skipn!#kGCe!}R~!}R1<cellrel_refl!$vL9x00!$mL|6CatSim6msteps!#?]~!up2!#C#~!#C#/!#5d5post!t?~!t?2!xQ&!#IL~!#IL%!#Fs~!#Fs0!t@'8!#Je~!#Je%!t:'=!#B/'mk!x-~!#=F$AcctShapeGsrz_!|+%_!tO'ed_T!#Dz~!#Dz2BH_off_s!$vy$s!$K?~!$K?%!%%v7lowA!um~!um4>lazy_cover!ui$!tI~!tI3<A_wf!sR$wA'!$-z~!$-z;m!$5u~!$5u:7co_haltI!~+~!~+&4MInv!%59~!t8+Esame_but_materialized!tG~!tG'6hclean!t8~!t8';mun!#4K&I!#I]:!#VQ~!#VQ%9mem!#U0$!#Mj~!#Mj8ext1!tD~!tD9:ext1!s^%!tJ~!tJ9>!$r=&_part!$og~!$og3sr_vars_l!$\|~!$\|2:kn!tD~!tD;<maps!tF~!tF;=pair!tG+!$3`<prod!#N/~!v/5exp!xm~!xm=fd!tD'K!#U\M6config0!~z~!~z:;cs_ok!~{~!~{?9hid!tI~!tI?3hid!#\Z73and!wN~!wN;<!%D;'_le!#Ds~!tL4!#NN2!z@~!z@?fram!xu~!xu:<allowA!zC&!#?a{5Hoare:regs!t9&!$&J~!$&J5!tH$!#|:{!v~'!$;,0!tB&_post2!#JD~!#JD;regs!$7<A7!$MO%!$~&8iff_sym!#_r=7inj!sf%!t5@9not!$Ms$!$26E7!vK~!vK:!#DP$t!%_U~!%_U/6sentry00!$0R~!$0R/6s!$Y`$!vy~!vy8=!$Yb%!%/}%!#W@~!#W@2!%/~&!$E?~!#3y;5elenZ!{TF6!%Tn<orb!|f+4Bool!s'$=orb_f!%0s$!}o4!#EK,negb!#?>~!#?>8vis!u&68or!${3$!#u6;!%7L~!%7L24CEIL!%flP7FdS!$'z%!%[VSd!t9Q6VmMaps!t8S9m_vm_lazy!uPRIo!uP[io!vcSs!t9X6m_fsys!t;Q9Proc!t=[proc!t=Q8Lim!t<X5m_lim!uRRTime!uR[time!{cTE!#:M%!uQSfd!%doQ7PipeBuf!s\Rm_pipe!y9R;InputStream!uRS7m_stdin!$/mShalted!vgTti!sZR=m_rlimit_core!uSTclock!#dD~!#dD%:eager_us!#fl~!#fl'K!#h57!#N;~!#N;=:node1_stm!$]+~!$]+86x!tF$".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section NodesD.
  (* [comment removed for export] *)
  Variable SEGS : list Segment.
  (* a worker A1: SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  (* [comment removed for export] *)
  Variable rz : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.
  Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.
  Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
  Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
  Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  (* [comment removed for export] *)
  #[local] Notation Hv := (AsanNodesAux.Hv A).
  #[local] Notation lazy_cover_vis := (AsanNodesAux.lazy_cover_vis SEGS A LIMIT SINV argH FS0 HULL_ok).
  #[local] Notation H_off_segments_vis := (AsanNodesAux.H_off_segments_vis SEGS A SEGS_in_hull).
  #[local] Notation mrestrict_Hv_high := (AsanNodesAux.mrestrict_Hv_high A).
  #[local] Notation Mr_grows_Hv := (AsanNodesAux.Mr_grows_Hv A argH).

  (* [comment removed for export] *)
  Variables we1 we2 we3 wp0 wp1 wp2 wp3 wp4 : bv 32.
  Hypothesis Xenv : 0 <= x_envscan A /\ x_envscan A + 12 < 2 ^ 64 /\ x_envscan_k A = x_envscan A + 12.
  Hypothesis Fe1 : fetch_word SEGS (Z_to_bv 64 (x_envscan A)) = Some we1.
  Hypothesis Fe2 : fetch_word SEGS (Z_to_bv 64 (x_envscan A + 4)) = Some we2.
  Hypothesis Fe3 : fetch_word SEGS (Z_to_bv 64 (x_envscan A + 8)) = Some we3.
  Hypothesis Ee : is_ecall we1 = false /\ is_ecall we2 = false /\ is_ecall we3 = false.
  Hypothesis De1 : decode_any we1 = Some (Load SZ8 true 10 9 0, 4%Z).
  Hypothesis De2 : decode_any we2 = Some (OpImm ALU_ADD 9 9 8, 4%Z).
  Hypothesis De3 : decode_any we3 = Some (Branch BC_NE 10 0 8184, 4%Z).
  Hypothesis Xpn : 8 <= x_pnscan A /\ x_pnscan A + 12 < 2 ^ 64 /\ x_pnscan_k A = x_pnscan A + 12.
  Hypothesis Fp0 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A - 8)) = Some wp0.
  Hypothesis Fp1 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A - 4)) = Some wp1.
  Hypothesis Fp2 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A)) = Some wp2.
  Hypothesis Fp3 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A + 4)) = Some wp3.
  Hypothesis Fp4 : fetch_word SEGS (Z_to_bv 64 (x_pnscan A + 8)) = Some wp4.
  Hypothesis Ep : is_ecall wp0 = false /\ is_ecall wp1 = false /\ is_ecall wp2 = false /\ is_ecall wp3 = false /\ is_ecall wp4 = false.
  Hypothesis Dp0 : decode_any wp0 = Some (Store SZ8 10 11 0, 4%Z).
  Hypothesis Dp1 : decode_any wp1 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
  Hypothesis Dp2 : decode_any wp2 = Some (Load SZ1 false 13 11 4095, 4%Z).
  Hypothesis Dp3 : decode_any wp3 = Some (Branch BC_EQ 13 12 8180, 4%Z).
  Hypothesis Dp4 : decode_any wp4 = Some (Branch BC_NE 13 0 8180, 4%Z).

  (* [comment removed for export] *)
  Variable ph : PhdrInfo.
  (* [comment removed for export] *)
  Variable inp : ProcInput.
  Variable mbase : word.
  Variable entry : word.
  Variable sp : word.
  Variable brk : word.
  Variable rdraw : EntryDraw.   (* [comment removed for export] *)
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis Hvl : valid_launch inp.
  (* [comment removed for export] *)
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rdraw) inp.
  Hypothesis Hsp_lo : sp_window_lo <= bv_unsigned sp.
  Hypothesis Hsp_hi : bv_unsigned sp <= sp_window_hi.

  Let argv := in_argv inp.
  Let envp := in_envp inp.
  Let execfn := in_execfn inp.
  Let rseq := kb_rseq (in_kernel inp).
  Let top := ed_top rdraw.
  Let usp := bv_unsigned sp.
  Let argc := Z.of_nat (length argv).
  Let envc := Z.of_nat (length envp).
  Let s0 := nth 0 argv [].
  Let bsb := entry_stack_image inp mbase ph entry sp rdraw.
  (* [comment removed for export] *)
  Let EA := usp + 8 * argc + 16.
  Let STR0 := usp + Z.of_nat (cat_string_off rseq sp top argv envp execfn).

  Hypothesis SINV_vals : forall E M, SINV E M ->
    uE E e_envp = EA /\ ev E V_ENVC = Z_to_bv 64 envc /\ uE E (e_str0 rz) = STR0.
  (* a worker : ours, the stack window: the plan's e_sp0 is the entry sp *)
  Hypothesis SINV_sp0 : forall E M, SINV E M -> uE E e_sp0 = usp.
  Hypothesis SINV_envp : forall E M (a : word), SINV E M ->
    EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a.
  Hypothesis SINV_str0 : forall E M (a : word), SINV E M ->
    STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) -> M a = wrap_mem inp mbase ph entry sp rdraw a.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma len_av : 1 <= argc <= 1024.
  Proof. unfold argc, argv. destruct Hva as [H _]. lia. Qed.
  Lemma len_ev : 0 <= envc <= 256.
  Proof. unfold envc, envp. destruct Hve as [H _]. lia. Qed.
  Lemma len_s0 : Z.of_nat (length s0) <= 131071.
  Proof. unfold s0, argv. apply (valid_argv_str_len (in_argv inp) 0 Hva). destruct Hva as [H _]. lia. Qed.
  Lemma usp_lo : 0x7fff80000000 <= usp.
  Proof. unfold usp. unfold sp_window_lo in Hsp_lo. lia. Qed.
  Lemma usp_hi : usp <= 0x800000000000.
  Proof. unfold usp. unfold sp_window_hi in Hsp_hi. lia. Qed.
  Lemma bsb_nw : usp + Z.of_nat (length bsb) < 2 ^ 64.
  Proof.
    unfold usp, bsb.
    exact (entry_stack_image_no_wrap Sv48 inp mbase ph entry sp brk rdraw Hlau).
  Qed.

  (* [comment removed for export] *)
  Lemma length_bsb_sum : Z.of_nat (length bsb)
    = Z.of_nat (cat_string_off rseq sp top argv envp execfn)
      + Z.of_nat (launch_string_bytes argv envp execfn) + 8.
  Proof.
    unfold bsb. rewrite entry_stack_image_block, length_build_stack_bytes.
    unfold cat_string_off, rseq, argv, envp, execfn, top.
    change (la_rseq (launch_auxv inp sp mbase)) with (kb_rseq (in_kernel inp)). lia.
  Qed.

  (* [comment removed for export] *)
  Lemma s0_le_strings :
    Z.of_nat (length s0) + 1 <= Z.of_nat (launch_string_bytes argv envp execfn).
  Proof.
    unfold launch_string_bytes, s0, argv, envp.
    pose proof (Nat2Z.is_nonneg (length (flatten_strings (in_envp inp)))).
    pose proof (Nat2Z.is_nonneg (length (in_execfn inp))).
    destruct (in_argv inp) as [|a t] eqn:Ea.
    - destruct Hva as [[Hc _] _]. cbn in Hc. lia.
    - cbn [flatten_strings flat_map nth]. rewrite !length_app. cbn [length]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma str0_hi : STR0 + Z.of_nat (length s0) + 9 <= usp + Z.of_nat (length bsb).
  Proof.
    pose proof s0_le_strings. pose proof length_bsb_sum. unfold STR0, usp in *. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma str0_ge : usp <= STR0.
  Proof. unfold STR0, usp. lia. Qed.

  Lemma str0_nw : STR0 + Z.of_nat (length s0) + 2 < 2 ^ 64.
  Proof. pose proof str0_hi. pose proof bsb_nw. lia. Qed.

  Lemma STR0_eq : cat_argv_ptr (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0 = Z_to_bv 64 STR0.
  Proof.
    pose proof len_av. pose proof len_ev. pose proof usp_hi. pose proof usp_lo. pose proof bsb_nw.
    unfold STR0, usp, rseq, argv, envp, execfn, top in *.
    rewrite (cat_argv_ptr_offset (ed_top rdraw) (in_argv inp) (in_envp inp) (in_execfn inp) 0)
      by (destruct Hva as [Hl _]; lia).
    change (total_arg_bytes_nat (firstn 0 (in_argv inp))) with 0%nat.
    rewrite (cat_string_base_offset Sv48 inp mbase sp brk rdraw Hlau).
    rewrite nat_to_word_add_merge, word_add_nat. f_equal. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma rd_envp_k : forall M k, (k < length envp)%nat ->
    (forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (EA + 8 * Z.of_nat k)) 8 = Some (word_to_le_bytes 8 (cat_envp_ptr top argv envp execfn k)).
  Proof.
    intros M k Hk HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi.
    assert (Hk' : Z.of_nat k < envc) by (unfold envc; lia).
    rewrite (rdn_ext SEGS 8 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; unfold EA in *; lia | rewrite u64_lit; unfold EA in *; [change (Z.of_nat 8) with 8|]; lia].
      unfold argv, envp, execfn, top.
      rewrite <- n_to_le_8_spec.
      rewrite <- (read_envp_ptr_k SEGS Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi k Hk).
      f_equal. rewrite word_add_nat. f_equal. unfold envp_off, EA, argc, argv, envp, usp. lia.
    - rewrite u64_lit; unfold EA in *; [change (Z.of_nat 8) with 8|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by (unfold EA in *; lia). change (Z.of_nat 8) with 8 in Ha. apply HM. lia.
  Qed.

  Lemma rd_envp_null : forall M,
    (forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (EA + 8 * Z.of_nat (length envp))) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0)).
  Proof.
    intros M HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi.
    rewrite (rdn_ext SEGS 8 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; unfold EA, envc in *; lia | rewrite u64_lit; unfold EA, envc in *; [change (Z.of_nat 8) with 8|]; lia].
      unfold argv, envp, execfn, top.
      rewrite <- n_to_le_8_spec.
      rewrite <- (read_envp_null SEGS Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_hi).
      f_equal. rewrite word_add_nat. f_equal. unfold envp_off, EA, argc, argv, envp, usp. lia.
    - rewrite u64_lit; unfold EA, envc in *; [change (Z.of_nat 8) with 8|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by (unfold EA, envc in *; lia). change (Z.of_nat 8) with 8 in Ha. apply HM. unfold envc. lia.
  Qed.

  Lemma rd_str0_j : forall M j, (j <= length s0)%nat ->
    (forall a : word, STR0 <= bv_unsigned a <= STR0 + Z.of_nat (length s0) -> M a = wrap_mem inp mbase ph entry sp rdraw a) ->
    rdn SEGS M (Z_to_bv 64 (STR0 + Z.of_nat j)) 1 = Some [byte_at s0 j].
  Proof.
    intros M j Hj HM. pose proof len_av. pose proof len_ev. pose proof usp_lo. pose proof usp_hi. pose proof len_s0.
    pose proof bsb_nw. pose proof str0_hi. pose proof str0_ge. pose proof str0_nw.
    rewrite (rdn_ext SEGS 1 M (wrap_mem inp mbase ph entry sp rdraw)).
    - rewrite rdn_wrap_stack_above; [| rewrite u64_lit; lia | rewrite u64_lit; [change (Z.of_nat 1) with 1|]; lia].
      unfold byte_at, s0, argv, envp, execfn, top.
      rewrite <- (read_argv_byte_k Sv48 SEGS inp mbase ph entry sp brk rdraw 0 j Hlau ltac:(destruct Hva as [Hl _]; lia) Hj).
      f_equal. rewrite STR0_eq, word_add_nat, u64_lit by lia. reflexivity.
    - rewrite u64_lit; [change (Z.of_nat 1) with 1|]; lia.
    - intros a Ha. rewrite u64_lit in Ha by lia. change (Z.of_nat 1) with 1 in Ha. apply HM. lia.
  Qed.

  Lemma envp_ptr_nz : forall k, (k < length envp)%nat ->
    bv_unsigned (cat_envp_ptr top argv envp execfn k) <> 0.
  Proof.
    intros k Hk.
    exact (cat_envp_ptr_nz Sv48 inp mbase ph entry sp brk rdraw Hvl Hlau Hsp_lo Hsp_hi k Hk).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Theorem x_sound_envscan : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XEnvScan.
  Proof.
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold node_envscan in Hn.
    destruct (Z.eqb (pc cs) (x_envscan A) && len_eqb (kn cs) (reg cs 9) e_envp)%bool eqn:Hc; [|discriminate].
    injection Hn as <-. apply andb_prop in Hc as [Hpc Heq]. apply Z.eqb_eq in Hpc.
    pose proof len_av as Lav. pose proof len_ev as Lev. pose proof usp_lo as U1. pose proof usp_hi as U2.
    destruct Xenv as (X1 & X2 & X3). destruct Ee as (Ee1 & Ee2 & Ee3).
    pose proof (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) as HS.
    destruct (SINV_vals E FULL HS) as (V1 & V2 & V3).
    pose proof (len_eqb_sound SEGS E _ (kn cs) (reg cs 9) e_envp (co_know _ _ _ _ _ _ _ _ _ _ _ HC) Heq) as H9e.
    pose proof (reg_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 9 HC ltac:(lia)) as H9.
    replace (Z_to_bv 5 (Z.of_nat 9)) with (9%bv : bv 5) in H9 by (apply bv_eq; reflexivity). rewrite H9e in H9.
    assert (H9' : getr R 9%bv = Z_to_bv 64 (EA + 8 * Z.of_nat 0)).
    { rewrite H9. apply bv_eq. rewrite u64_lit by (unfold EA; lia). unfold uE in V1. rewrite V1. lia. }
    (* [comment removed for export] *)
    set (H2 := Hv E cs model).
    set (ms := mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))).
    assert (HM : forall a : word, EA <= bv_unsigned a < EA + 8 * envc + 8 -> mrestrict H2 FULL a = wrap_mem inp mbase ph entry sp rdraw a).
    { intros a Ha. unfold H2. rewrite mrestrict_Hv_high by (unfold atop; rewrite (co_top _ _ _ _ _ _ _ _ _ _ _ HC), (SINV_sp0 E FULL HS); unfold EA in *; lia). eapply SINV_envp; [exact HS | exact Ha]. }
    destruct (env_loop SEGS (x_envscan A) we1 we2 we3 ltac:(lia) Fe1 Fe2 Fe3 Ee1 Ee2 Ee3 De1 De2 De3
                (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)) EA (length envp) (cat_envp_ptr top argv envp execfn)
                ltac:(unfold EA, envc in *; lia)
                ltac:(intros k Kk; split; [apply rd_envp_k; [exact Kk | exact HM] | apply (envp_ptr_nz k Kk)])
                (rd_envp_null _ HM) (length envp) 0%nat R ltac:(lia) H9') as [R' [Hms Hpost]].
    unfold cfg_of. fold ms.
    assert (Hms' : msteps SEGS (restrict H2 ms) (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)))).
    { unfold ms. rewrite restrict_mkst, Hpc. exact Hms. }
    apply (srz_msteps_restricted_T SEGS H2 (H_off_segments_vis E cs model) SEGS_wx VSEGS VSEGS_nx (allowA A E cs)
             ms _ model T (lazy_cover_vis E cs R FULL model HC) (A_wf_allowA' A E cs)
             (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) Hms').
    intros model' Hinv' Hsame Hclean.
    change (unrestrict H2 (ms_mem ms) (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS))))
      with (mkst R' (Z_to_bv 64 (x_envscan A + 12)) (munrestrict H2 FULL (mrestrict H2 FULL)) (seg_rom (SEGS ++ VSEGS))).
    rewrite munrestrict_mrestrict.
    specialize (Hk E R' FULL model' (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
    unfold cfg_of, pc in Hk. cbn [set_pc set_reg with_ss a_ss mk_ss s_pc] in Hk. rewrite X3 in Hk.
    apply Hk; [| apply (same_but_materialized_frame _ _ Hsame)].
    (* [comment removed for export] *)
    unfold set_pc, set_reg. rewrite !a_ss_with_ss, !with_ss_idem. cbn [s_regs s_know s_next].
    eapply cs_ok_frame; [exact SINV_frame | exact HC | exact Hsame | exact Hinv' | | reflexivity | exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | intros; reflexivity].
    cbn [s_regs]. destruct Hpost as (P9 & P10 & Pag).
    eapply (regs_ok_post2 E _ R R' 9 9%bv _ 10 10%bv); [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) | lia | lia | lia | reflexivity | reflexivity | | |].
    - rewrite P9. unfold eadd, escale. rewrite !mkAlu_denot, mkMd_denot, !edenot_lit. fold (reg cs 9). rewrite H9e.
      apply bv_eq. rewrite !u_add64, u_mul64, !u64_lit by lia. cbn [edenot]. rewrite V2, u64_lit by lia. unfold uE in V1. rewrite V1.
      rewrite (Z.mod_small (8 * envc)) by lia. rewrite (Z.mod_small (8 * envc + 8)) by lia.
      rewrite Z.mod_small by (unfold EA; lia). unfold envc. lia.
    - rewrite P10. rewrite edenot_lit. reflexivity.
    - intros r N1 N2. apply (Pag r). intros [H|H]; [exact (N1 H) | exact (N2 H)].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Theorem x_sound_pnscan : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XPnScan.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanNodesStartX ()) [] "#15<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000S10g000PS11O1g002@S12Q12g0041S13g005`g006LS14g006jS15g007OS16g0084S17O1O1S18O1S19g008YS1:Q14Q16!s%4!sR$O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g009<S1BQ!ss&!sX$CO1S1DO1S1EpB1!u7$Fg009^S1Gg00:Tg00<<S1Hp,4SEGSp,1Ap,5LIMITp,4SINVp,4argHp,3FS0f4f6f3f2f1O;g00>5S1Ig00>OS1Jg00>oS1Kf7!v9$@gS1LO3Q1IQ1BQ12!s;$AGS1M!t:03nx0p,2rzg00C9S1Nf9f8O7g00DlS1OQ12f7O2O3Q13Q1AQ1FQ!u0$ENS1Pg00EiS1Q!sl%f;f3O3Q1Qg00GWS1Rf=O1!s;%O2Q!uYO=!uY'Q!uT$IFS1Sg00J4S1Tf2O1Q1Tf:O1O3g00JgS1Ug00LUS1Vg00M2!t6+5VSEGSO3S1Wg00N1S1XQ1Wf5g00OiS1Yf?O1f4f3O5f:O3!wf%!s+/i206model'pB1120i215FULL!s5%1i222R!s2%2i232E!s2%3g00QWS1Zf:g00SJS1[Q!s%=g00SiS1\!y|%]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1c!sK%dO2Q1Bg00THS1e!xE$TfS1f!xU$eO1f0O2S1g!xg'eO1Q1Zf;Q1dO2f0O3!s<%!sE2=!sE-!yG+!sP'!s4%f!s62Q1Zf?!u?'dO1S1hO1S1iO2S1j!s^/0g00U@S1k!zD'UbS1l!sE,Q!s3X!st%!s;:!s-'J!sC'g00VGS1mQ!s%-g00VeS1nQ1YfF!sI$WBS1op,1AO1O2g00Y6S1pg00ZiS1q!sJ&\WS1rfFQ1h!sI$^Fg00`7S1s!|T$!sI$aiS1t!#3C$2S1uO3O2S1vg00bGS1wQ!sq%Q!sx+d<S1xg00elS1yO1f7Q1t!#3F%zO5!t4$fJS1{g00fgS1|!to%!}M$2Q!s=$hYS1}f7Q1zO2S1~g00i6S20!u@'!si$jhS21!}`&FO2S2!sd$O!#6;$l\S23fFg00nOS24g010@S25!sg%g0126S26Q26g013fS27g015VS28fFO1O1Q1hg017FS29Q1R!s:%O3!y-$iO1S2:Q1xQ1yO1O3S2;g0196S2<g01:jS2=!v#&!u5%3!sQ'f7!s0$zO1S2>O4!ss$!t%&S2?O4!us%!xV%n010!s#$20100i242p5i252p6n01124000310125!s'$0!y6+i262p4!sJ$6!sJ'41!sX%!yb3i272p3!sR$7!sR$112610!s`$!sR582p2!sR$8!sR'710!s`$!sR592p1!sR$9!sR'810!s`$!sR5:2p0!sR$:!sR'910!s`$!sJ,;1z!sI$;0003001112:1012:!sI,<1xn10112<00021!sS%!sE,=1p!sE2=00!yB%f=O2S2@O3Q1UQ1WQ!#6Q$<Q!#6L%;f:O5f9O3S2Ai2>2HnpB112>i2?4Hp10!s4$?f1!#4/4>Q!#5/$OQ1ef0O2S2B!#4:=Q!#3h1!~m:!#3^~!#3^$!#3V-Q1vQ!~=3!{5+8Q!~'%Q1{Q!}y+8!}y&Q1}!sG%2Q!}l/Q!}Z,Q23fFQ24Q!}K'Q2;Q2<Q!|M,8!|M18Q!|E$!|9A!|,A!|#I!{yI!{sI!{mI!{gA!{bA!{]7!{>$>!#@s$Zf@Q1iO2!zY,!#<72A!sF$!#<7;C!sE-!#<7=!zz~!zzZmQ!#;P$KO1Q!#;K+Q1pQ1q!s;%rfKQ1hO2Q!#:q$!{R&!sA$!s,&!z:&=!{R7=!{R-=!{R7!#:;&KO!{\0K!{\16!s%$7Q28fK!#9r%Q!#9m$K!#9m%!#9e-!|1,K!tf'!|1,=Q!#9P,!sd%!|:~!|:~!|:TS2C!|=bCO2S2D!#8U1BQ1YfEO1fAf@O5f?O3S2E!#8O&@4Hp12!s4$@!#8O6D!}-%!#8E3!|E0!uS&!u5E!ts$D!~2%!t83G!t8N!}J~!}JNNO!}J6!s;$rfN!}J6!sA$!s,&!{S&@!}J7@!}J-@!}J?N!}J1N!}J<N!}J1N!}J@N!tf'!}J,@!}J/N!}J~!}J~!}J3S2F!sO8!#:aS!{;$GO2S2G!}02FQ1YfIO1fEfDO5fCO3S2H!}0%!}$&2!{k2F!#;,%O!{^$y!|8%!{s-!t~'!tB$FO2O3g01<^S2!sJ6B!s--p-0f0g01=:S2Jg01=WS2Ki2A1o!#3R$A0002!x2&i2B1epB012BS2Lg01>3S2MQ2Gf0O6Q!se$>OS2NQ2Hf0O2i2C1HpB212C!s[$>!s+$@!|i$!uR0H!uR$S2O!uU'tf0O1O2S2P!u\2!}K,1Q!wlM!v2$HO2S2QO3!tM5K!#3f%!t;?!#3Q~!#3Q?QO!#3Q5!s;$rfQ!#3Q5!sA$!s,&!}Z&C!#3Q6C!#3Q,C!#3Q>Q!#3Q0Q!#3Q;Q!#3Q0Q!#3Q?Q!tf'!#3Q+C!#3Q-Q!#3Q~!#3QfS2R!sO8!#G4[!zc$KO2S2S!#331JQ1YfMO1fIfHO5fGO3S2T!#332!{;3L!|b&U!|b+Q15!|e$!|g$V!|g?!uPL!u&$LO2S2W!|g7O!|g&V!|gf!|ZgTO!|Z6!s;$rfT!|Z6!sA$!s,&!zc&F!|Z7F!|Z-F!|Z?T!|Z1T!|Z<T!|Z1T!|Z@T!tf'!|Z,F!|Z/T!|Z~!|ZBS2X!|]I!z0POO2S2Y!|42N!#6+%fMfLO5fKO3S2Z!|4CP!|4&[!|4/!|7+S2\!|<%]!|<?!uXL!u2$PO2S2^!|<7S!|<&]!|<Y!|/gWO!|/6!s;$rfW!|/6!sA$!s,&!z8&I!|/7I!|/-I!|/?W!|/1W!|/<W!|/1W!|/@W!tf'!|/,I!|//W!|/wS2_!|2I!yUPSO2S2`!{a2RQ1YfUO1fQfPO5fOO3S2a!{aCT!{a&b!{a02\O1S2c!{]%d!{]?!uTL!u-$TO2S2e!{]7W!{]&d!{]L!{PgZ!{P7!s;$rfZ!{P6!sA$!s,&!yY&L!{P7L!{P-L!{P?Z!{P1Z!{P<Z!{P1Z!{P@Z!tf'!{P,L!{P/Z!{PYS2f!{SA!xzPWO2S2g!{&2VQ1YfYO1fUfTO5fSO3S2h!{&CX!{&&i!{&1cO1S2j!{&%k!ym?!u'&!uTE!u-$XO2S2l!{&7[!{&&!t;G!zu`]!zu7!s;$rf]!zu6!sA$!s,&!x~&O!zu7O!zu-O!zu?]!zu1]!zu<]!zu1]!zu@]!tf'!zu,O!zu/]!zuCS2m!#@SX!xG$[O2S2n!zO2Z!w6&fYfXO5fWO3S2o!zOC\!zO&p!zO1j!#HE$O!#Ta=\O2S2qO3Q!#T_52LQ2M!sN&]O2!#St%Q2N!u#0\Q1Yf_O1f[fZO5fYO3f0O2!#T-4i2D2pc!s2$Df0!zP&!u<,!u22!s%,6!#AK&rO1S2sO1S2t!#Jm&u!{_G!uD'!wq;!uu$!vq4_!|j&!t1O!|UC`O!|U6!s;$rf`!|U6!sA$!s,&!z^&R!|U7R!|U-R!|U?`O2O2S2v!|X,`!|X<`!|X1`!|X@`!ti'!|X,R!|X/`!#@yZ!z;$_!{&%!z3-^Q1YfaO1f]f\O5f[O3!|1C`!|1&w!y};!#Q^+!s$,!|I@`!sE$!|FBa!|F<`Q1YfcO1f_f^O5f]!|F5S2x!|I%!|C=!uD>6!uD8!sy7!vF0^!#a#/!s}/8O1S2y!sr%S2z!v;4!{cB_!{c7!s;$rf_!{c6!sA$!s,&!yi&Q!{c7Q!{c-Q!{c?_!#9:0_!{`<_O!{`0!s5$!{`<_!tf'!{`,Q!{`/!sd%!{`>!y?&^!we%v!vf$fQ1J!$$l${!w%$J!vq9a!vq7!s;$rfa!vq6!sA$!s,&!tz&S!vq7S!vq-S!vq?aO2!#zc&J!tw?c!tw7!s;$rfc!tw6!sA$!s,&!tw&U!tw7U!tw-U!tw?c!tw,!zp7f1!y-,d!y-<d!{`%|!y1,!s8&}!y4<dO1fV!y41V!y4$S2~!y7&!sj%30!y:%S31!y=@cO2S3!#5d2bQ1YfeO1faf`O5f_O3S3!#5g%i2E2Hc!s2$Ef1!wj?b!wj7!s;$rfb!wj6!sA$!s,&!uQ&T!wj7T!wj-T!wj?b!uv%4Q!$D~1!wa,c!wa<c!}i1c!}i@c!ye'!w[,U!}i/c!}i/!w<$bO2S35O3g01>n!tf,2!s1,B!s4$2f!#o<$?!$#t<e!x]%6!t{,!s8&7!t~<eO1fW!t~1W!y[%38!u%&!sj&9O4g01A<S3:feO1g01Bn!s/&Da!s/&FR!s/&HES3;!s2&J6S3<!s2&Ki!s/&M]S3=!s2&ONS3>!s2&Q!s/$O;i2F1a!#qe/12F01!#q`$Q31Q3!#;B$1I!|i810Q1!s+&!s442|g01S2S3?!s<$!ul%Q!s4~!s4Z2}g01SRS3@!u-$O3!s$9!sT%f!u\2f0!uH~!uH\!zR$f!|^$!uL@S3A!uM~!uMe!u?%h!u?CS3B!u=~!u=W!u/%j!u/AS3C!u,~!u,I!tw%l!tw?S3D!tu~!tu;!tg%n!tg=S3E!te~!te,!tW%p!tW;S3F!tUz!tG%r!tG9S3G!tEl!t7%t!t77S3H!t5^!t#%v!t#5S3I!s}P!so%x!so3S3J!smB!s_%z!s_1S3K!sE0|!#<g$Lf0O3i2G2sri2H2e0i2I1t!#;b$G0002002012H12IO3i2J1h!sB4J!sB$!s=H1!s=~!s=O1!s=Y!y{T!s4~!s4]!y$,MO3S3NO3S3OO3S3PO3S3QO3S3RO3S3SO3S3TO3S3UO3S3VO3S3WO3S3XO3S3YO3S3Z!t&%!zH7Y!sA=X!sA=W!sA=V!sA=U!sA=T!sA=S!sA=R!sA=Q!sA=P!sA=O!sA=N!sA=M!x%1f0!|u6H!}4M!}K~!}Kg!}bqO3S3[!}|92~Q!#Ql$fc!#Nn%2Q23fe!#I[K36!|pA!s4~!s4K37Q!#IQ~!#IQ~!#IQ:g!#IQD!uJ~!uJe!u<%i!u<C!u:~!u:W!u+%k!#IKB\!u,~!u,I!tw%m!#IK@]!tu~!tu;!tg%o!#IK>^!te~!te,!tW%q!#IK<_!tUz!tG%s!#IK:`!tEl!t7%u!#IK8a!t5^!t#%w!#IK6b!s}P!so%y!#IK4c!smB!s_%{!#IK2d!sE0}!#IK$e!#>h~!#>h~!#>hI!#I5[ZQ!#>R:38Q39O4O2fd!#ur%2Q23ff!#a/L7Q28!#\m&!xg1A!#7{LB!sQMC!sQMD!sQME!sQMF!sQMG!sQMH!sQMI!sQMJ!sQMK!sQD3L!}8,!s9&!}5%~O!sM$!}2~!}2~!}2~!}2B!#mF'fO1fX!#mF0X!#oF-!|l$O4O2Q12!%6--Q1PQ!%5|'i!%5|%!#@E%!s6%O!%5wP5!%5w,Q1SQ!%5m+h!xc$!#tr-5Q1Yf7!%5@'h!%5@6pB112!s+%1!s+$!$lV$!so1eQ1YfhO1fdfcO5fbO3i2K2Hk!sQ$Ki2L3cs'pB012L!us<h!us-jO1!s6%!usQQ23fk!#5MQk!#5M6!s4?\!#<+$!}JK!s4?]!#<w&f!stg^!st'g!stg_!st'h!stg`!st'i!stga!st'j!stgb!st'k!stgc!st'l!stgd!st'm!st^3e!#D#2n!stP29Q1Rp+01@!#D&4o!spB!sb+B!#D,2p!sH3D!#D0$q!#9|~!#9|~!#9|~!#9|IkO1f]!#9|0]!#9|-k!#9|&!#8s;g!#8s7Q23fm!#6WQm!#6W6f!#67Lg!sQMh!sQMi!sQMj!sQMk!sQMl!sQMm!sQMn!sQMo!sQMp!#D~Dq!#D~8p+01F!#E%~!#E%~!#E%~!#E%MmO1f_!~'1_!~'/m!~''!#CG'g!#CGNg01T2S3r!$9M5gO!$9M5!s;$rfg!$9M5!sA$!s,&!tx&Y!$9M6Y!$9M,Y!$9M4S3s!$9P+gO2S3tf4O3Q1P!$;J%3s!$9^+JQ3t!s4$O2!sG,!uA5h!uA7!s;$rfh!uA6!sA$!s,&!uA&Z!uA7Z!uA-Z!$;h5!tv-!uI+h!s>+!#6],fQ1YfiO1fefdO5fcO3f0!uD<j!uD7!s;$rfj!uD6!sA$!s,&!uD&\!uD7\!uD-\!uDJk!s>'!yY0!tu$l!tu7!s;$rfl!tu6!sA$!s,&!tu&^!tu7^!y<%u!tx&^!tx3S3vf1!yG0u!yG0v!yG>!u/$m!u/7!s;$rfm!u/6!sA$!s,&!}Y+!u/6_!vd3!u7%_!u73!y55kQ1YfnO1fjfi!#Na$!y56!u2$o!u27!s;$rfo!u26!sA$!s,&!u2&a!u27a!u29b!u29!x{,!tc$q!tc7!s;$rfq!tc6!sA$!s,&!tc&c!tc&S3w!tf0cO2S3x!x^2w!x^0x!x^;!tj$r!tj7!s;$rfr!tj6!sA$!s,&!tj&d!vO+!v=1!tr'd!xA7pQ1YfsO1fofnO5fm!xA5!tm$t!tm7!s;$rft!tm6!sA$!s,&!tm&f!tmBg!w|2!tF$v!tF7!s;$rfv!tF/S3y!tI&!sD$!s,&!tI&h!tI$S3z!wg2y!wg0z!wg8!tU$w!tU7!s;$rfw!uu1!uS-w!sL+!s,&!t]&i!t]$!wR5uQ1YfxO1ftfsO5fr!wR2!tX$y!tX7!s;$rfy!tXAz!tX%z!tX-l!tX-3r!t1&{!t10S3{!t4&!s>$rf{!t4,S3|!vp2{!vp0|!vp5!t0$|!u;2!tx-!t8$!sF$rf|!t8,!vK5zQ1Yf}O1fyfxO5fw!vK/!t3$~!t3A!#PQ%Q1r!s0$!t94e!s%$!u-,f1f0!sm/ef2f1!#@q&S3}!s;&1f0O3S3~!s^,2f!tM'S4!#A<%Q4!ty%ef3f2!sj'g01TU!t4%f1n20!$Tk&12!s-%0i2M1mpB012Mi2N1n!s1$N!tx&3}pB112M!s+$Nf0Q1Y!#RG%!u{+f!$_V&e!sC6!ui6{!ui-g01U5S41!uD%!uk&42Q41!sK%S4!~1,!uh04!uh'4Q41!ue$2!ue+UQ!ue?!u`%!u[%S45!tm&42!u^/S46f0!#3I+uf=O3Q41!s8-O2Q45Q!sM%}fwQ1zO2S47!#8y'fD!sX%!s9-O2g01V1Q1P!sq$!%j?$!#`k$cO2Q4!s2'!sA$!%w'->O1O1S48!s,%9O1S4:O2!su$Wn!su'yp,4env!sp+env!sp$!s]$!sS%Yk!tG'6!s%~!$fm/!s%D!%z'$4;O1S4<O1S4=O1!s$5S4>O1S4?!sB7!s$OS4@p,3usp!v-$[h!vI$3usp!v4~!v4&!s%449!t`%AO1S4B!tx5C!s,%DO1!s$T2g01]eQ41g01_bS4Eg01`BS4FQ1Dp,2s!|g$GO1S4H!$jh%!vy%S4I!sb$`b!v7+p,4STR0!s=$b`g01d^S4JQ1}Q1}!sB&Q4HO2S4K!vb'!xA&L!sZ$e:Q4L!s@$!x0$MO2S4N!s@%WQ!so$!wG&4EQ!tn&3bsbO2S4OO1S4PO2Q4NO2p,3Xp!{S+z!#9?-4Q!s=$!tc%!s=&!x>-!y{,RO1S4SO1S4TO2S4U!t#$S4V!#4k%!#[='4UO3S4WO2S4X!#9[$4QQ4X!#8u-p+01N!#5E%QO1p+01Mp+01LO5p+01KO3f0!s\'PQ4VQ4W!se3R!se&U!se%Qp+01P!se%O!se%VQ4Wp,2Ep!#6;'g01gTS4Yp,3wp0O1g01hTS4ZO3S4[!#6a+!sG&1O1Q!sB%\!sB42!sB+]!sB43!sB+^!s?14!s?+_O2S4`O2S4aO2S4b!vE&[Q4b!u^3W!u^&Z!u^%V!uj%!u^$T!u^%!s\%PQ4\Q4a!se3[!se&^!se%Zp+01Y!se%X!se%!s\%PQ4]Q4`!se3_!se&b!se%^p+01]!se%\!se%!s\%PQ4^Q4_!se3c!se&f!se%bp+01a!se%`!se%^Q4_p,7HULL_okg01i4!zA'!#7?%!#9+'O2S4c!w4'eg01jmS4d!sE+Q1tQ!~l%eO2S4fQ1yO3S4g!sX+Q4d!#9C'Q!sK%h!sK&iQ41!sB+g01k!|w$jO2S4kO2S4l!uO3h!uO&k!uO%g!u[%!uO$e!uO%cQ4l!u:$gQ4k!se3l!se&o!se%kp+01j!se%i!se%!s\%PQ4iQ4j!se22!#?,%23!se%op+01n!se%!#JH$!s\$g01m<!#unIp+024p+026!s~$p+022p+02!t-%O<!sZ'!sM'2O2p,9SINV_valsp+025!s`$!$qB$!wj,o5S4m!sE$g020iS4nO2p,2EA!sM,@g022[S4o!sM'4GS4pO2g0269S4qQ1?!#=3'S4r!#Ad'!s~&Q!&%q'O2!#6m&3!#QF$P!sP06Q!tK7Q!tF%6Q4pO2Q!t,46!t,:!wY36!wY&9!wY$!v'%4!wY$23!#G&'!s{'8!tX?9!tX:9!tX<!sf1:!sf::!sf8!u>3:!u>&=!u>%9!t}$!u>%7!u>+!t9'<!t9:=!t98g026_S4s!zQN>p+02@!sy$!t>$p+02;!tf$O<g028XS4t!su'+02>g02:OS4u!t&%!ss%!sm0!sc$<O6!#K0$2@O1O4g02<CS4v!tfN?p+02A!t%+!tk%Q1dp!|K':Q1fQ1e!#=6-g02>Bp,4rseqp,2spp,3top!t&%v!{H%pp,6execfnO6S4wO1S4xO2S4yO!%eV$e!#>r'yO3S4zeS4{Q4z!t;+!t>+g02@3Q1z!#GF'O2Q1tQ1<!#6E$|!sv,2EAQ4|O3S4}eS4~Q4}!st&!#?8%0Q1DO1S50!tp&O2S51O1S52!tb-envcQ52O3S53eS54Q53!sl0!sd$argvO2S55O1S56!sd-argcQ56O3S57eS58Q57!sd%g02@PS59!~`$2s!tJ$:!s_,!vw$5:O3S5;eS5<Q5;g02A:S5=Q1Pg02AeS5>Q1\Q1dO2S5?Q5>Q1dQ1[!s%Z2:O1!s$GS5@O2S5A!#=m%JQ1y!#B0&!#KL$5BO2S5CQ4JQ5B!sA$=O1S5DO2S5EO2S5Fg02B=S5GQ5?Q5AQ5CQ5Eg02BfS5Hg02CKS5!}#$5>!w%$Jg02CjS5J!ud$y!y#'yO2S5KQ1d!t5$!s:$!tI%LO<Q5HQ!sj1Q5J!sQ&5LQ5@Q5D!sZ'!tg$MO<O6g02DLS5NQ4OO1S5O!#=:%4PO2S5PQ5NQ4GO1S5Q!s?'HO2S5R!s?$wO1S5S!s?'xO2S5TQ5NQ!y$%U!s?&56O2S5V!s?$!vJ$W!s?'2O2S5Xg02E1S5Y!#=b15Z!sM&!#bL,!t8&!sE$[!s4'h!#RI&!#S5%5\g02EbQ4LQ4MO2S5]!wx&4L!si,MO2!s<'NO2S5^!si1_!sN'LO2S5`Q2Kg02FJ!sz%!#W6$!#V%$O2HapB012OS5aQ!sP$!sa'N!tf-!sF$bQ5Y!#@l+4efQO3Q!u>,f!#UG'5cQ3@g02FnS5dO1Q10Q5dO1g02GZS5eQ1e!s3$H8S5f!s3+VS5gg02I:S5h!s;'IeS5ig02JDS5jQ5jg02JdS5kg02KDS5lQ!sQ&Q5iQ!sG$Q!sB%hS5m!}e%LSS5n!z9,og02M6S5pQ!s<%!z;%qO4g02M]S5rO7Q!s}9Q!sx$Q5qQ!sc,!zD$sO4Q5rO7O7g02N=!sb,kO2S5tg02N_f0f2!%6'$Q1L!#36%Jg02OQf0f!#hx&dg02P=!tz%f1O3O4S5ui2P4__ffpB212Pi2Q8__varmap!s8$Qi2R5__wit!s5$RQ5Ff0i2S7__arith!s<$Si2T7__sat13!s7$Ti2U!s7&4!s7$Ui2V!s7&5!s7$Vi2W!s7&6!s7$Wi2X5cstr!sh%Xi2Y!s5$!%>F$Yi2Z!s5$1!s5$Zi2[!s5$0!s5$[i2\4cstr!s4$\O4i2]7heq_us!u<%]i2^8heq_argc!s8$^i2_!s8$env!s8%_i2`6heq_EA!s6$`i2a!sH$STR!t5%ap+022O@!#CM-P\S5vp+02>Q4qQ19Q4EQ1dO1O2S5wO2!s;$?p+023!%>d$!#Yr&!s8%Q4J!s0$g02RDS5xO2!#CM-@Q!t%%?Q!sq14!sq44!sq+4Q!sl%!#@t2@!#@t%C!#@t$!sn$>!#@t$=!#@t,!t?%A!t?26!t?47!t?+7!t?&g02T3S5yQ1:!%B&$:f1!#LB$1IQ1:f2O!#`0$!#An&59!#_k$!s/%1O2O3S5z!#`3%!sI+!#`P$!s/$0!%BE':f3O1!#c|/5{Q5z!sB&4O1!#cT02TQf2!tJ%f0!#cV8b2b2pB012bi2c2b!%1o$!%N`$NS5|Q!uM45{pB112b!s+$!%9K$NS5}f0Q19g02U5S5~Q19Q5BQ2MO3S60Q5w!#9R&9!s@$w!x[$!|,%C!u2%Q19O1S61Q!sc-g02UXS62!s7%O2dO3Q61eQ5wO3g02V;S63Q61Q5wQ61!x40Ef0!x3/:O2O3i2d1b!uN$df2Q60!%4D'!s['DQ6!s\09!w<$!#DYOFp+02H!tP$!sx$!z5$Q1iQ2z!ys%!#CH$!#BX$!#Ap$!#A8$5<Q5;Q5=Q1PQ!#@T%iO2S64!s4$iQ5@O2S65!#?J-4TO2S66Q4JQ4T!#6-$67O2S68Q5GQ64Q65Q66Q67!#>:9\Q1yQ5KQ1iQ4T!#CG&!sz$9!#>n;!sQ$69!#>n%!#>c$Q5OQ5PQ5QQ5RQ5SQ5TQ5UQ5VQ5WQ5XQ5ZQ5\Q5]Q5_Q5aQ!#;/4XO3Q5cQ3@Q!#:n-Q!#:i%Q!#:d%Q5g!#908!#9G?o!#9G+!uQ%:!#9G%!s^A6:!s^$!#9t+Q5tQ5u!zn$P!s+$Q!s+$RQ68f!#5w$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!{k&]!s+$^!s+$_!s+$`!s+$ap+01Y!#6u,!{F'!#6p,iO1O2S6;!zy'Q2zO2S6<!#4e,!s9$Q4JQ2z!#4a%S6=!#6k4FQ!sl$!sa$6=!#6E2G!#6E%J!#6E$!{Q$E!#6E$D!#6E3H!sq15|Q!#3$%!~>&4T!~{&>Q6;!~{06;!~{3!~s+!s[$Q!~n%4T!~n,6;O3Q!~i%6;!~i3L!~i$6<O3!~Z,>!~Z4KQ6>!sM&g02VY!#Pv,MQ!#Pq3Mp+02O!v'$!sc$!#Pq'O!#t{&2OQ1hO2S6?Q1uf>f~O8Q!#;~&XSS6@!t$%6?O2Q!s3'1u!&5P$2ZC!#3yMNp+02P!td+L!uD%1hp+02I!#3vN!t}$A!s4$h!#3v%BO2S6C!#LE/2yO1S6DO2S6!~t$6D!#4%%FO2S6GQ5GQ6AQ6BQ6EQ6F!#4%BhQ6!#K=&!sz%H!#4%;!sQ$6H!#4%/S6I!#4+b`!#4+~!#4++!uT%J!#4+HJ!#4+KG!#4+&S6K!s/$!#4/sO>!|60M!#4#,hO1S6LO2S6M!{++N!{e&P!yf$O2O3!~Z56D!~Z&NQ6M!~Z1M!~Z<!s[$!~Z&6D!~Z$S6O!~]%M!~],M!~]3P!~]%!tk$Q!tk&S!tk&S6P!~t+1Q6N!~t4OQ6N!sd+P!sd&R!uQ,2!sR$6PQ1@!s^0Q!s^$S6Qf0!t/+0!tS,uO2S6Rf3!t<2P!t<&R!uE%1@!sX&R!sX&S!t5+f0!#89%!#sa0EQ1!&+b$6T!#{y&O2S6UO2S6V!tW'S6W!t+%g02\>S6Xg02\fS6Y!t<,!#`]+!s:,x!sx+1S6ZO2S6[O3Q!sr'!t]'!tC,\!v2,6XQ!t++S!t+/S6]f0O3Q!tk,!yC,?!s]']Q6\O3S6^Q6V!t;$eQ4dQ1}!yI$?Q6]O2S6_!s4'\O2S6`O!#u^$Q1!&NL$ef0!sF'VO2S6a!t=&;!sv&!u,&!sU+!t/1!u-$T!u-/O2S6b!#E8$!ww$!sv36U!sq36b!v:,!s[$!y/+!sZ&!x2'!s^1f0!vq/c!t=&U!u53!xp+!sS-d!us/!sY-!#8_D!tM$6d!s[$!s4,!z$01yO2S6e!t>/fO3Q5HQ!$->%I!#52$1ef!$+q$<!s9-!#V:$]RS6gQ3~O1i2e1y!sL$!&Hm$<!tK$d!#8e&d!ui$Q6fg02^0S6h!t2'!s%/}!t90!s19}!sS'!#bK%^V!t[+_9Q1}!$/-$O4O!#L}$!$-t&6iQ6TQ6eQ!tH_6i!vY&!v`+f!xc,O2!}q'Q1yg02_]!#;F%!s%%4E!sE$!t%85I!#eP'!&K<$!sI'!#<P%O<OB!{E,!s-'!#ae$!x&'OBS6jO<!#<7beO3S6kQ5cQ1e!#<=2g02`BS6lQ1ef!yD$m!#<G+!#;P=g02``S6n!s1%aCS6o!u0$7O2S6!#<H&!zB-qO3S6rg02afS6sQ!s_$!s+'pQ5oO3Q!sJ%t!#<v'!#<G8i2f4__x!#Rj$!vL%!{n%c!{n%f!{i%!vb-!%e?$ff!xO'O!#ZK$!#J4yQ4!|0$!$+K$2bM!s3%!~:C!xNR!x;$p-0Q!{\53?Q5dg02c0S6ug02c\S6v!wl%dES6w!sM$aO2Q!s<$Q!s7&^O2S6x!s4'\O2S6yO3O3g02dnS6zO2!t#%Q6u!s_1b!sp'g02eZS6{!s1%fC!s-&dS6|!xs+}!s\'`O2S6~O3!sr1]O2S70Q!tH%O3Q!tE%!zm%O3O3S7!zt/gBS72Q1eQ!s+5!{4%5O2S73f6!#D_&O4f6!sA&3O2S74!s7$!sC,1!sp6!sD&!s_+6O2!s\26!tB02O2S75!sU+4O2S76O4O4O4S77Q!#fu+g`S78!#F6Vg02hDS79Q!}#&5Q4S!v|$7!#SF&S7;Q1kQ5jO1Q!t2YQ!t,,<O2S7<!t$+=!t$`6pQ!~Z,!t-$4!t-$>Q7:O3!t3+?!t3Dg!uLa2yO2S7@!t?&g02hkS7A!sc7f8O6O7S7B!una!#5D07<O3!#XH&LO2S7CO3Q5pg02iO!z9$CQ1?O3S7D!v1+E!x@a!t:%@O2S7FQ79Q7>!t$+G!uPf7@!#8?&zO2S7HO3!w2,4SO2S7I!t>+J!t>+!x4^r!#NkHrQ5pQ!vd+O7O8!s$/!#9X:!#9P$i2g4__x!#=L$gi2h4__x!#C0$hi2i4__x4!s4$ii2j4__x5!s4$ji2k4__x6!s4$ki2l4__p!#:L$l!#7X841Q1y!#4\$KQ7K!#DH%2Q1}f5!';z$S7L!#[v'!#3Z$Mf9O2S7N!$>,&}f4f8O2!#v%%NO2S7OQ41Q4@f8O2S7!sc%~!s3%Q!#\k+!'2L$!#=='7R!#\z$7R!sk$!#wG0!s+D12f!s+$g!s+$!&BC$i!s+$j!s+$!%+P$lf0!#kj%VQ5xO2Q4xQ4H!$#'%!#y&&!sE$!#=F%f7f8f>fNp+01Gp+01Kp+01NO>S7!#=Z$!#=`Y!s+$!#Sc<3O6Q6_fEO6Q6ag02j2S7TQ6U!#ZVG!v|%6UO2S7UQ4J!s^$!w]$V!#gN%!sG%fO2S7W!sG$f!sG&XO2Q5GQ7UQ7VQ7WQ7X!#I3+4!#I-/4!#I%%Q6gQ43O!y{%!#Hw&1y!#Zg%6UQ6fQ!#Du$!sn+J!sn0J!sn-J!#H:%!st1!sk'Q4NQ4N!#FW&NO2!#h4W!#@M=!#=y+Q!#;v+!#4I:!#;/D!#:OD!#9dD!#8KD!#7ED!#6eD!#5oht!#5oHt!#5o]!#5g$!#5_$!#5W$!#5O$!#5G$!#5?>!#55$7LQ7NQ7OQ7PQ!#490!#4<%!#I4/S7Y!#4A%Y!#4A}Q!#3P`!#`7C2O6Q6`Q7!#[B'!#J-v!#dWz79Q6q!ynIq!yn2!#dL;!xd,!#Yq+J!v;,!xW$!#qt`!s+$!wXA!#\3%^O2g02k]!#]f%2O6!#cl'6[g02mTS7Z!#_Q%!#Pc'6!#_e&g02oNQ6Y!#\s+Q6ZO3O2g031=!s]%!sD34!#b<'6SQ6VO3eQ6Q!#ch3QQ6OO2!sF$g0338!#o^,S!#o^4!s>$Up!#n/&QO6S7[!#oa%UO1!s0/!$hk$p!#s>$zfDfDp+01J!zR~!zR>!z;E7H!#Dk'\!yg<!yd&zO2S7]!yP~aO<!#wA&Jg0354S7^!w_&Q7[!#eB$g0364S7_!w]$g037jS7`!w=0O2O2S7a!y;$9[Q1zO1S7bO!&;`&!|''7aO!$:W$}Q7a!$w%$!|%%!#xn+JQ!tN,!y&4T!#A}$+02Q!zG$O6!#g3%!tj%TQ!te1H!te%cO2Q!t[7c!t[,c!t[/!#z'2T!#z'%W!s|%!zW$R!#z'$Q!$m\,!u->!u%$X!sc+T!u-2V!u-2J!v1&!u'7!sW$W!sW2K!u_%d!uG,d!uG1!se1X!se2L!se%e!se,e!se,!v+3X!v+&[!sb%!s:$V!v+%U!$U9$!t8-Z!t82!x['!t5&!sJ$[!sJ2!&_I%!tN+!#o_%@p+02\!sO'O2!#lb&!w?@]p+02!tX%!u&%6S7f!#o6+59Q1?f0O2S7gp!x=$!w=0pB012df5!sW'yO2S7hQ!#6;$\!s6$!#59%!tS@\p+02^p+02!vW$Z!xl+!#lf'7hO2S7ip+02P!xh22IQ1eQ7iQ1e!t8E!t3$`!u`$!tG$O6S7j!t;+f0p!zx$!uZ5;f0!wz$TQ1y!#64q!#f81o!#{I~Q79Q5o!#=pG!#{v$!#=pPyO2Q5^!#=^+S7k!s/$!#=av!xY3!zt/!$=q$Q!y?8!sE+R!#tA+!yI@!|'$a!ze+]!z['!{|%l!y?5!t'$g03:;!t5%1!t|7j!$:8+R!tt/g03:\S7m!tS$!tL1O4!~0$J!$>M&3<KS7n!t>%^O2Q1Fg03>8S7og03?`S7pp+02`!v5'!|i$cO1O2!s~$g03A^Q1WO1S7qO5g03CIS7rg03DP!tt'1c!v,5bp+02d!ti+`O6f1!uB,VO2S7sg03F@!s^E3O7!v73f1Q7sQ1c!#7}'@!yu%!#q`&7g!#5r$7gQ4!#7z%tQ63Q1E!uT$!$C0$E!s|$Ef0g03H8S7up,3inpp,5mbasep,2php,5entry!$Zm%5rdrawf2O7!x6&A!$dR&str!w$$e!t/&f`f0O5Q7nQ!wk,!sB$g!u\$O4!tW'3g03Id!sI6!sG&!#|,&m!sE$g03KbO2S7v!s;$1g03MSS7w!#yk$4DO1S7xO2!#77%!uo$y!#sg%;S7z!#zV&3uspQ7z!#4Q~efwO3!#T|2!#mA170!#lV0[!$%B%Q6yO3S7{O3S7|!#l\1S7}!#U_+!#kW$5!#kh774f3!#kU,!s2:O4!#VJB!#j1L5Q1;!#QQ$~!#6:&!#h~u!#gT+~!#d}-!$yO&2S80!tL'!#i195O6!ti-!t;?g03N0!t=&!#fG$7xO2!tE%!t5+!#UpU!#U^041Q1yf!#B>,}f1f3O2f2O2f4!~$&wf2!tK$f3!#U@3!#Tz6l!#Aw$!{n%@O2S81Q1}Q4!$]F$!#b;$8!$}Y%f7f?O!$TD$!#J8w!u6%!}+'!}U,!ws$2O2eQ7vp,8!#3N$p!#3M-`O3!#QE&g03NSg03OLS83!#3J$1O1O2g03P!$>yN!#3h+d!t2$!#3r'`O<O6!#3Y$R;!t/&Q!tm$O7!#:9%Ef4f1O1Q!#6%M1O7O3S84!#af$O!s+$FQ1@Q7tQ84!x1-Fg03T1!#9I'!%$5%!$}^$!$}C$!$},$!$|o$!$|\$!#4n~efvO3S85!#4q+!#BJ2!$%G,!~=n7H!~2$p!#R9&86!#3+`6:O3!#C%/S8!~w<3O6S88O7!~|/!tJ986Q87O7!~WH!~K+!~;%z!%::$!%,g%f0Q4T!#Kh%f1!#M{-zf!#[C&}f1!sK,!$dr/f!~J,W!yJ/XpnO!$_>$!~/xp,3F!zT$F!zT$F!zT$F!zT$Fp4fzfvfrfnfmp,3D!sN$D!sN$D!sN$D!sN$Dp4f3Q7qp+02X!#@E%p,2s0!{:r!{#/1eQ!#<'3!$$V&!s632!#<K+2!#;t-!#;vE!#b'\!{[,9!za;4!#:Z/!#=IV7@Q79!$3N,!%9LO!%<iO5Q!%9m4!s$SS8:O2S8;!#?7J!#>xHHO3S8<Q79Q!$${'!~PD9!t'A!su&!#mQ2!#>WK!#>Q-!#zp&0O2S8=f!#X7$f2Q8:!#XA&f!#X#$S8>f3!#Z6,f3O2S8?!sJ&3!sJ&@!#m7>!#>{0!#yz+g!#yz$!#yn-gf_fop+01_!#>l~!uC+!~y$!ug'!s3$!uF&A!uF&e!#32v!wJ'!#H~6!#Hu%_O2S8B!s:'{!s+$}Q6xO3Q7{!$6_5!#H~2!#Hy64!#Hm,!s2/2!$6FI4Q76O!sm<!#4dD!$51a!$4/-7<!$3|-!}hg!}n'80O3Q!$23%!#=g-C!#5g`!$1p$<!~gM8C!#xh+!#xbRQ!yv/8?!$-S%!}f%f!$rH$!$-9'2!~;$!$-9'Q!$-6$!$j/%7M!$-b-5O2S8D!sR,!#x]?!#xK7f0Q4x!%1B&Hp!$,9'>p+01Xp+01\O8!uR$!~Uxg03UbQ41Q8A!tJ&O2S8E!~\%Q!%Is%!#OG%F!~y+!~^~Q!~a9~!~V38B!$BM+xQ7|O3S8G!~dW!~%'5Q73O4f5Q74!~_:!sP-!s636!#@3I!#U'K6!$A=&8H!~0g80!#3/,>Q8H!#3/h7IQ79Q!#>e'S8I!$,Od!#>,FI!#3;3!s[E!#V7,S8J!$,2`Q!zl27M!$;+'8!%[g$f4!#>u'4@f6!#?#'4Q1zO2!s7-5!s7+!#3@=!$+kC!#3L-!#>z'!#IU%+02gf7f>!#?'$\!#?0$:!u]$!#?0x8EeO3g03V<g03X0S8K!#Tf$O1Q1\p,3Hva!s+%Q1P!#?]&!$&H&!%=+%Q!sZ,O2S8LO1S8M!vR%8MQ4:O2S8NO2S8O!sg%g03Xf!s[/!%N4$C!#sp$Pg03YbS8PQ50Q50!w[$!%W=%!$8j$Q4I!#c5%F!sk/3Q1PQ!s\'g03ZCS8Qg03Z\Q1DQ4qQ1CQ1y!$_H$!$9W%!sf28Pg03[3S8RQ8RQ!#}?,[cf0!%S|%!s:+\gf0g03][O2!s?$!ta'g03^\!v33!%Ji$O2S8S!#:7$8OQ8S!$po%8LO2S8Tf0!s<&!$=yC8T!$q,%!w+$!$pX@8LQ8!$jj&8MO2!$Zn8NQ8LO1!#E%$!s|&!#XTN|!#fD-!#XQ~!#XQ+6q!#Ot/Q88!#3gJ!#t<$!s`+!#WEV!{f%!%iT$!#V~%y!%jY+!#Vt18NQ8MfA!#VjBi2m5cstr!$2\$m!s+$!$8B[i2n2_H!u1$ni2o2Hl!s2$o!$B=$n2111!%1f&!s/&i2p1v!sc$!v7$Ig03_3S8Uf0Q4GO2g03_Mf5f1f0f2O4i2q2H!$<c$qi2r1!s1%rf1!#WE$1\!#by$3Q1f!}C%aMQ1DQ1\!%d#$3!#?}D=Q8UQ1\!tK$!zg$!{L'8U!{L$1g03akS8V!{Q,4GQ4H!$DL&H!{Q;!#@lH!{'U89!z=+89!ykC!u?$=!#QF%!yO2f0Q4Hf8O!%=;$!$>SyfNfAfGg03bMf3!#DX%O\g03dCS8WQ1AQ1AQ8WQ1F!s%$Pg03d]S8X!#yk'og03fGS8Yp+02e!#xg&!%g6+8Zf5Q7qO5Q7oQ8Y!#x#&Q4UO2S8[f0!sC$S8\O3!t,%h?S8]!#]{-!t#$f1O4g03j0S8^f5p+02Zf!%Z7%i2s2M!&TY$sO2i2t5reg!&Tj%tO2Q!u=7Q!u8/Q!u3%fQ8Zf6!tz%!t]&Q!tX5ff1O4Q8^f6p+02[!tS'!tM'!tD%!$152!%w2%2h!#Ur$!#jk$!$15$b!$4;$!tlDhQ8Zf8!tlCh!tl'8p+02]!tl3!t3CiQ8Zf9!wu/2Q!wj+!tB;if2!tB%9p+02^!tB1!v$3i!v$&l!v$%hp+02g!v$%f!v$%!tj;kQ8Zf;!tj/4!tjEkf4!tj%;p+02`f!%`Z,!t16lQ8Zf<!t1/5Q8[f1!t1@lf5!t1%<p+02af1!%`^6m!um%30!um%l!tj$!um%j!um$!t\6nQ8Zf>!t\/7Q8[f3!t\@of8!t\%?p+02df4!%`b&!sQ430f9!sQ%@p!|p$!sz$!u,031!u,&4!u,$3!t0%!u,%n!u,%!s|42f;!s|%Cp!zN$8!%$:$7r!#31$kaS8_!sy$!$+r-3!#Qb%`Q7nfEp+033O2!up&r!v:,f0Q7oQ7pf>Q8[f:!#3@%!$|K&M!${4&!%s|'e!vu2!tG$5Q7lQ7nfF!uO%!t5&!sl+;f5!tb,p+01eO6g03mSS8bfE!sm,4Q8`!tw$!wU%2g03o?!u2%!sA26!tT-8bfEfCO2!u>&=Q8[!|~&O3S8ceQ8cg0410!ug'Fg043!s4'!#wX$<SEGS_in_hullp+036p+038!vS%6p,7!sF$wx!+s8&p,8!s-$_nxg044oS8!$+o&!s`&O3fDQ8a!sg$p+032g046gp!#xtI!%p{'!tY15!v#$!sz+1O=g048b!tH3g04:[!t9K!t/A<g04<T!srjf0Q1Gg04>MS8eQ!vP,7p+039O3f0O2g04@!s6$5f1!s4$B0fI!xG&AQ8[f=!y1+4CZfJ!t=$f>O3Q1FQ1@g04EIS8fQ4JQ7gp!~{$!#f>+30!$B'$7g!#JM$gfM!$3O$JQ!'f'&fNf2!&Qd$Q1!'dE%fPf4O!%Oo+E!s?$Ef!}s$?f5O1fEf5!'a%/000!sC+O3i2u3H!+0'%uf!'`V%fOf3O1!$5R%f!$5,$3>f4O!%#4&u!sN0!#M3$PQ1@Q!uS/5!uS/5!uS/!#~l%Ff1O1fQf1O!%Q1'!tV$Fg04EcS8hfOfD!sT+!u>$!u0-f;!t?37!t?/7!t?6H!t?$S!t?5Q8hfRfGO2!$7l$fSf8!$7i/p+03Cf9!s]%012A!sN$JQ4Z!wO'!w?'!+%9$DO1S8i!s\+!wD5!ss/d!w&,Bf8O1O2fTf8O1f!$T]&!t^&!sG,3efH!sH$1f8f7O2O6!#If&v3HM!#R?$v!#Ig'0!#Ig2!x1%n0112d!tc&1f!%$,&!#F7$d!tG&2f1!tG%;!vS%S8j!$'138gQ8j!vl01R!yG$O1Q5Ig04GOS8kp+03=f0Q5vfEQ6O!%V|$3g04I!yt&1Q5vfFQ6N!sA%Q!{&%>f0O3g04K!,'q&+03Ap+02E!z2&!#TB$4MAS8l!tG&A!&`m&!s3&O!&=~+!sW,O7S8m!sW-1q!sT'!sR5PmS8n!sR-3:!sR=ReS8o!s~/Vg04T^S8pQ11Q11O2S8qQ3;!sr+<!sr'3!st6U>S8r!tH/=!tH=W6S8s!sR/>!sR28U!vb%!sJ,!#WA$!s$'!ss+Q!vi+B!vi/B!vi7Q!vd+B!vd+B!sM7n!sM-!v_%!sM8o!st/VQ!vJ+B!vJ+B!vJ7Q!vE+B!vE+!t-8s!sM/>!sM2!v@2B!v@1!#Ab$g04XlS8t!#8F%IQ8[!#Jb%f:O2p+03!%a8+!vh-D!vh/D!vhAE!vh+E!vh?E!vh+E!vh?E!vh2E!vh+E!vhAE!vh+E!vh?E!vh+E!vh<E!vh3!uj4F!uj+F!uj?F!uj+F!uj?F!uj2F!uj+F!ujAF!uj+F!uj?F!uj+F!uj<F!uj/!#H6%!yM+M!#FN+f>!yM%A!yM/!v5'H!v5+H!v5?I!v5+I!v5?I!v52I!v5+I!v5AI!v5+I!v5?I!v5+I!v5<I!v51!uA4J!uA+J!uA?J!uA2J!uA+J!uAAJ!uA+J!uA?J!uA+J!uA<J!uA,!xN3QQ8[!#O1%fB!xN%E!xN/!ud'L!ud+L!ud?M!ud2M!ud+M!udAM!ud+M!ud?M!ud+M!ud<M!ud/!tp4N!tp2N!tp+N!tpAN!tp+N!tp?N!tp+N!tp<N!tp'!wT3UQ8[fB!wT%F!wT%I!wT/!u;'P!u;2P!u;+P!u;AQ!u;+Q!u;?Q!u;+Q!u;<Q!u;,!t54R!t5+R!t5?R!t5+R!t5<!s@$!vH5YQ8[fF!vH%J!vH%M!vH/!tX'T!tX+T!tX?U!tX+U!tX<U!tX'!sd4V!sd+V!sd<!s@&!u<1]Q8[fJ!u<%N!u<%!$lq-!t/+X!t/+X!t/<YO!#OR$Ya!#Px/3nx0!#P~::argH_agreep,:SINV!s3'!#Q@&X!#P'$Zp+03W!u=$!v$$fIp!$gE%3SOB!'8dM!st8O;g04[^!t~/!to5fL!u[$fKp+03[!sc$fJf1f:O!%Sg$!$`z%12FS8ug04]YS8vp!$_<+!s_/O5Q!sB0!t$$!sE/O3!#\g$LfbfOfSg04_N!';c'!u9$f!y^$QfM!s4+g04_i!sH%!s<+fKf2O6fKO4O5!vDNLQ23p+03\!'+TP!sY$O!'<0Q!s4~!s4=!'$e&!t}'!'_r>O!'=tg!uO~!uO8^!uOES8w!uP~!uPe!uB+`!uBCS8x!u@~!u@W!u2+b!u2AS8y!u0~!u0I!tz+d!tz?S8z!tx~!tx;!tj+f!$ND${!tm9S8|!tk~!tk,!t]+!+4D;S8}!tXz!tJ+!+3_9S8~!tHl!t:+!+2z7S90!t8^!t&+!+2=5S91!t$P!sr'40!sr3S92!spB!sb+2!sb1S9!':[244!z;$94f!':^~!':^~!':^~!':^G!#<Z%p+03NQ!':d-!s8%!':g+!#=''O4O2!#A4$!'Eo-TO1Q1Tp!#E_%!&zp0d!'Er$p+03^!#@GT^!#@G58w!#>;K8x!sQMy!sQMz!sQM|!sQM}!sQM~!sQL90!sQM1!sQM2!sQM!#C1D94Q!'Ex:46O!sP$!~@~!~@~!~@~!~@AS95!~C0!&n}$3P!~C$S96!~F/P!+RR$97!~I,!}+$S98!'F8%Qf!&p@$3XO!'F;/!%2+%!~0,e!#L<MN!~s-f0Q95Q97Q!tA%fd!tA$!#3g,V!#3g'Z!#8[$9!#S:-g04agS9:f!%4,%f2O2fS!#SF$W!#SF$Z!u01!$%p%0Q4Up+026O6!u0NM!u0&]Q24Q4U!{;1!s42!#4w']!#4w5!s4~!s4Z!#>D']!#ISBO!#N@~!#N@}_!uOES9;!uP~!uPe!uB+a!uBCS9<!u@~!u@W!u2+c!u2AS9=!u0~!u0I!tz+e!tz?S9>!tx~!tx;!tj+!+9m=S9?!th~!th,!tZ+!+93;S9@!tXz!tJ+!+8Q9S9!+_4l!t:+!+7l7S9!+^/^!t&+!+7/5S9!+]&P!#Ar'1!sr3S9!+[}B!sb+3!sb1S9E!sH35!#>c$F!#N=~!#N=~!#N=~!#N=L]!#Bc$O!#N=3O!#N=1!,5K'fcfPfT!#AT-U!#AT'Y!wr%G!#mh/9:feQ8[fR!#AH$V!#AH$Y!#AH0f0g04cc!#A:E!#m$$fram!#m$%fNp+03^p!#jH&Z!t,$!#AS%!#C^+S9H!#C_$f3fSQ63Q10Q8p!$hi$O2O1S9I!$?_,\!sz$O3Q9IQ8ef0fVO2i2w1!$Zn$wfT!sR&!tK&O3g04e`!s8$O!sf$!s?&fMf=!%<Q$!#qV$@Q5vfd!&J6$!$H_$8FO2S9J!#r_+!sI&!&M<$1!'?G$R!{S%K!&M~$9LO2Q7h!tC$g^S9MQ61Q8fQ1IQ61f0Q6NO3S9N!s6+9LO3O2i2x1r!u5$xS9!ts$[fdO3O2g04iIS9PfOQ27!#E'N_!#E'59;!#NYL<!sQM=O3S9Q!sTK>O3S9R!sTK?O3S9S!sTK@O3S9T!sTKAO3S9U!sTKBO3S9V!sTKCO3S9W!sTKDO3S9X!sTKEO3S9Y!sTB9F!#7H-!+^,%!#7H+7!zs%[!#7H~!#7H~!#7H~!#7HL_!#76$Q!#7H3Q!#7H1!,3Y%S9\O1feO3fX!#3U+f!#3x$!#3m3gQ!#3R'Q9MQ!~u%^fg!$Wl&!sO+h!sO7_f!s5$PfS!#3?Qc!#3?5!z?2QO!#OHZ9R!sa]S!sa]T!sa]U!sa]V!sa]W!sa]X!sa]Y!sa]Z!saT9[!#EU-!saB!#4f'9!#ER0!sE3;O!s\$!#5&~!#5&~!#5&~!#5&Jc!#4p$U!#5&3U!#5&1!,6r&1fi!&t@/fj!#4>6bfkO3g04k@fV!#3s+fO!$SL%cflQ1hQ6NQ8{Q2:Q9L!tI'g04m:!#_fJV!s{$!sw$!tC$p+03af;O<Q1fQ5I!u0&f!$5%$IQ5IfW!s:-3S9]eS9^Q9]!$w1D6CQ6GQ6Ig04o3S9_!sv&]!sv&l!z]$1!&b=$Ef]!%+I$!sB,1S9`O3S9a!$wl+!sg$!sN&!&`O%5I!$V#$oZ!sq,1!sI$f0!t/'5I!',J$g0507!&>&%!$Y6$!&>&%S9bf]!tS'!&]X']!u{%!t_'Q9`!sB&9`O2S9cO<f5O4S9dQ9aQ9_!$8K2m!se$41Q4E!s>%!uW/m!uW%eO2S9f!$zE4Q8V!sr&!sc-!tg'!s7'O2S9g!sv,Q9!&b'%Q9eO2O<fCO4S9hQ9f!$zo<N!~t&2!t]%i!%'R%!tu'!s>%O2S9j!${C&N!uB,!sQ&!t]/kQ5Nff!sC-f!y`$S9l!%+=Cp!'4n$S9mQ5cQ!&sF%!%$z1y!'9^%7!s7$yi2z5cstr!%La$zi2{!s5$!':5${!s+$!%%HAi2|4Fle!%x<$|i2}6heq_v!s6%}!%%fD~5!sV$!s5$~Q!{~J!&{&'2:O2S9nQ5>Q2:!&{&$9oO!%\p'yQ9KO2S9pQ4JQ9K!&zw$9qO2S9rQ5GQ9nQ9oQ9pQ9q!%1EA2:Q9K!y3'!sz$s!&zw:!sQ%9s!'/z0!{J&!yc@9iQ!y=7!y&,!xs8!x]%!&{6~!uk,!&DXH9t!&{6J9r!&6t/!%&G4y!s+$z!s+$!zNH!s+$|!s+$!z<D!s+$!z3L8Q!#5`$Q1hQ2:O3S9uO1!s<&1eQ6DQ9KO3S9vO1g050ZQ9uQ9v!#6y?9b!'%=+!yM'O<O3!yD~!yDHg051C!%8&UJQ6sQ!y;+O6!xf=vQ2!&$S%!xo~!xoK!&tG%LO2!#8p'!'UC$!$nP$@Q5vfl!&~@$9wQ!&~Y,fm!s<$!&xJ'!$mc$@Q9wO2Q4oQ!$k?$d!#>=+Q9wO3!#>`-g051g!sK7!&C]'9wQ4ofV!s[/O3e!sC,6@fVQ8{!s<%!t}%7hQ!'#?,6@fW!#@w&!#=M'd!sQ5Q7h!u?47hO2!t0%!sg+Q7ZfVQ!&7=%!v7$9LO2f1O6Q6!{u$9N!{}+61f1!#\l$1f3f2!#]:+2Q6N!#?@$!s3$!#]7$S9x!sH,3!sH/3!sH$Q2J!#D1$61f4!sE$f4!$pH$012C!,c;&!sC$9LO3f3!sC1!'Fl,!$qB$!s'$i302H0pB0130!u4$xO1eO2i312N2!s=$1i322N!so$3!$w#$xOCi333Pag!s;$3i343P1!vX$34!$rX&0!%=A$10!$rX0Ci353P1!su%5!%=n1!sS-Q9PfNQ27Q9HO1fd!xa$fQ10g053`S9y!#Kh$9y!zd'8u!$Od4!#cK$p+03YO5S9zQ8uQ!'d`'fOQ7nf0fR!zC$5RS9{Q9\O1O!&c#$dg057B!sR'NQ7nQ9zp+03ZO2S9|!s6%fQO2S9}Q!$'X4g059A!sd,9|!$+84Q!'g2K!#f`8f3O<!uE-N!&3n0!sZ-Y!u,%6!tQ,O4Q2I!vQ4!#f8$_!sT%5!vK1PQ!&5}%3\O2!so&`!vK,f0!wD5]!st/S9~f3O6!wE2Q9~!uK$!sy+_O1O4f0i363HK'pB2136!s+%O7Q!$|_,Q7_fO!&CY03QO2O2S:!%$d'Q:0g05;<!,z[$2!$|}+!&@|-!sw&y!&@H&3SO2S:1!sj,!&&E%!%2\&z!t3%!st$yO!%9,&!&@i/!#Lt-`!#Lt,Q!s:-3S:3eQ:3!#<dA9_Q9]Q!#K\'W!#Iv-!$I2$:4O3S:5!#<TAfW!se'!#Ka'W!#Ka,fO1Q:4!sB&:4O2!#K^$Q:5!#K[5g!#K[>g!tc%6O2S:7!#K[I!#KH'gO1Q:6!tU'!sj$8O<f=O4Q:7!#KHC!$G|%!#JU$9`O2!#>Y:`!#J{-!wg%!#JxF7!&E'$!&BmA!#=?Y!s+$!#==AO2O6!zn&82!&Bb'3RO2S:9!zo,9Q!z\$82!{R-:2!{R,!&0m$3O2S::!sl,TO2S:;!sl,;f0O2Q::!{I1z!{I$z!{I0a!{I-R!s:-3S:<eQ:<!{IE!sb%X!yY-!#U',X!y'$O3S:=!{KCX!sV'!{K+X!{K-!yt&!yi$!{C$=!{C6h!{C?h!{C%>O2S:?!{CShO1Q:>!{C'!sj$@O<f>O4Q:?!{CEm!{C/e!{C=a!{C/a!{CL8!&MH_7\!%f?AH!&LvM7!'n?$z!&cVN!}+~!}+-7y!|>,SO2S:A!|>,A!%7W%y!}+$!&Gt&3^!%:%$!%71%Q1JQ1E!#;p4ap!#_3&^f4O6S:BQ8if0!%6w0!sc&!sB$p+03_f4!%7B2!%8-'1f!t<>`p!#`D&]f3O6S:C!sx&!t{$!sx22fUf3O1fT!%Xb%!~T'b!~T-S!s:-3S:DeQ:D!~TKY!|j-!~T-Y!|<$O3S:E!~TCY!sV'!~T+Y!~T-!},&!|z$!~T$E!~T6i!~T?i!~T%FO2S:G!~TSiO1Q:F!~T'FO2O<f?O4Q:G!~QEn!~Q-!t\+!s;$!~]=b!~]/b!~]L9!~]%!%uk%!~c2!&5B'!~n+!%t1Cg05=1S:H!#SIUpQ5p!%sI%5oQ80O3S:I!#YlG!s[%:IQ!'/q'!%dY'!%e8+!tb]!&JX+!tTF80!tT7!%rgH!wM&8fQ4Jf0!#3y$f1O2S:J!#3v+J!%r/$0O2O2!sQ&1!&2j%Q8>!&>k$!%r14!#Fa$i!#>B%HO2fE!&>IG!#6^~!&\w&EQ7n!#4[?O5S:KfUf3O3Q7nQ:K!#4b&3O3ei372HxpB2137!s+'0!s+&2<Q1@!#]?&E!#K=,f0O3Q8iO3O1!tH5^!tM+[f1O6S:LQ!%L;,!sV5_p!#7p&\f2O6!%LV/Q:B!t:%Q!#8W-f1!#6w%`!%LS4!te+!sX12Q8ifXf6!sU:pB1137i382Hh!s2$8f!--[&:C!%#F%!sw'8i!s[&!'-P$!vO&8!sU,4Z!sU-p!#9h&!tg'1J!s%$!%%l%g05=US:M!+YS%!%Mj'IQ1Jf!s6%S:N!s6&!+I=%:O!za'S:PQ1PQ:O!sG&0!%tG%!tZ'M!'xI%!s]%Q!$Wd%:Q!t1,3!tA%:!++t'g05>2!+Z#C!'uT$c!uC&:P!|4$!'wn%f0!xK-cf6O2S:Rg05>SS:Sg05?1S:Tp!$;5%cp+03e!x:%6O5O1S:U!+]0$!%,,&:R!%w,,Q:U!uY+!sG&!t;-df7!vb+!sT%SQ!t9,dp!#v}&af7O5O1!wo1!y?&u!%N2&cf8O1fif8!yI:!%,m&!tN-ff9!tN>gp+03!zu$df:!tN,!%Pa-!tZ20!s]$f<O1fmf<!zy<!#_]$!%T73]O!%Rv,]!%Rv5nf1O1fy!%Rv8wflO2!t_+!tN%!up'c!t93_!t9/_!t96p!t9${!t99zfoO2f0f?!v&@!~Q&kf@!v#@f:!}10jf?!u-+e!wV1lp+03n!w[$f?O5!%T$%!uh+{!s`/O2i393HM!#`g$9!t9$n!%Sq<!sl,lf;!tN;h!tn$p+03ef;!tN$0!tN-!um%!&ff+!sU3p!z-$;O1!t1%!v08e!vc3xf;!{C%!s`Di3:3Hvx!ue$:!ue10!%VX5213!&:d$C!uq,Wf5!uq,!#6$-!%W%%10!%W%%!+g+$!si+d!#9h/!#9U>O5S:VfSf1!#:+'e!#:[/8hQ9|Q9}O2eO;!#`A1!#`t,O5f2!#_H/!#aH=fQO6Q9{Q9HO1O4S:WeQ:We!#j%&J!#aN<!'0>$L!&ri$!#aw3P!uK/Q8!%_O&0!,:Y$!&{3+0Q:V!%[g'JQ:L!sC$g05@f!#<@-f2O2S:X!z-1!#<V05O1S:Y!#<K$f!su'X!%=g%!s4%Y!s4$O!#kD&!#5A/`f!%AM+!#5A4!#M@05!u:&!y-&Vf!%m|%_f4O1!%=6+!#O>-f4!t+&fVf5g05AB!#Yx+5O2S:Zp+03V!#3}-V!#3}$:ZO2p,9argH_hig!|D$bf5!u_$41g05A\!sJ$!#NS/e!#NS,V!s:-3S:[eQ:[!#NSJ\!sb&k!#NS0\!#M,-k!#M,$\O3S:]!#NbB\!se'!#Nb'\!#Nb,kO1Q:\!#M;&\!#b]+]!#Nj5l!#Nj59`O2S:^!#N[R!$0`%9cO<fBO4Q:^!$-eD1!#NS5!s;%!#NS<e!#NS-e!#NSK<!#NS-!&EC-8G!&DlL!&D+&3!&D_6!#O5J!$%\A!&[tX!s%;!&[w:6Q4>!w-$!s$`S:_O2!&BG/!&CpB!&D\,!&Bo$!&BkL!x&,41Q:_!#FB$1f3!&BS'8>!&qy&8@f4O!&Y{Fhf0!+Ny+!#3P$K!$[X$lfEp!+^z&d!&Y{G!#O=}!#5#+W!#5#$!ty%6O2O2e!sI$CO!&>y&O!-^n'!#6~1!#^V0!#6~'!#B=$1LQ1!%n|1!#6r$6O1fg!#M94!sC+!%nw4`f5!}L$!tK0bp!#H;&_f5!#@f'1!#@c7!sR2!sz+ff!%tm8!t?%!$$T%!u5'r!%s%&!saN!#@+$!s>/!vp,!#~-/100!#}#$!wB$O!s+'!%or+O!,`y$Ig05CLg05DDS:`fUO1Q:`p!$by&!sI+E7S:aQ83!sG$83!sG2Q!$aQ%@Q1@O2O1S:bg05EnS:c!sx%c!sx5FfS:dg05G^S:e!sL%e!sL5HQS:fg05IIS:g!sL%g!sL5J>S:hg05K8S:i!sL%i!sL5KmS:jg05LfS:k!sL%k!sL5MZS:lg05NTS:m!sL%m!ue;g05OI!ug%ng05PAS:o!sY%o!sY>Q5!sY%pg05QkS:q!sY%q!tZ5RaS:rg05S]S:s!sL%s!sL09!x3&Q1BQ1@O1S:tg05TSS:u!sU%u!tV3!sG$UJS:v!sG%v!tw4BQ50O1S:wg05V>S:x!sO%x!sO4@g05W:S:y!sG%y!sG-IQ1eg05X0S:z!sD%z!sD+O2!s$?S:{!tx'!z-$V!z-+!%+x$:|!sE'bQ:c!sE$!yt%Z!u[/dQ:e!sB%e!sB4fQ:g!sB%g!sB4hQ:i!sB%i!sB4jQ:k!sB%k!sB4lQ:m!sB%m!sB4nQ:o!sB%o!sB4pQ:q!sB%q!sB4rQ:s!sB%s!sB099!x9+Q:u!sH%u!sd4tQ:v!sB%v!sB4wQ:x!sB%x!sB31@Q:y!sB%y!sB-!#yK$z!s?%z!s?+!x7A}O2g05Y!#KG%UfSO!+SI$!$1q+!#4[$0Q!xb%:|Q:}!xL0W!xL+[!xk%~!xO0W!xO+[!xO4W!xO+[!xO4W!xO+[!xO4W!xO+[!xO4W!xO+[!xO4W!xO+[!xO4W!xO+[!xO4W!xO+!sB/!$s-$WO!$s-&[!xI2u!s^%u!sB7v!sB%v!sB4!xe$W!xe+[!xe4W!xe+[!xe1W!xe+[!xeAS;0O2f0!xU;!xL$:~Q;0!x60X!x6+\!xU$;1!x90X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+\!x94X!x9+!sB3v!sB%v!sB4!x9$X!x9+\!x94X!x9+\!x91X!x9+\!x9?S;2!x7>!x-%;1Q;2!wp0Y!wp+]!x7%!ws1Y!ws+]!ws4Y!ws+]!ws4Y!ws+]!ws4Y!ws+]!ws4Y!ws+]!ws4Y!ws+]!ws4Y!ws+]!ws4Y!ws+!sB3v!sB%v!sB4!ws$Y!ws+]!ws4Y!ws+]!ws1Y!ws+]!ws=S;4!wq?!wh$;3Q;4!wR0Z!wR+^!wq%5!wU0Z!wU+^!wU4Z!wU+^!wU4Z!wU+^!wU4Z!wU+^!wU4Z!wU+^!wU4Z!wU+^!wU4Z!wU+!sB3v!sB%v!sB4!wU$Z!wU+^!wU4Z!wU+^!wU1Z!wU+^!wU;S;6!wS?!wJ$;5Q;6!w40[!w4+_!wS%7!w70[!w7+_!w74[!w7+_!w74[!w7+_!w74[!w7+_!w74[!w7+_!w74[!w7+!sB3v!sB%v!sB4!w7$[!w7+_!w74[!w7+_!w71[!w7+_!w79S;8!w5?!w+$;7Q;8!vn0\!vn+!$B9$;9!vq0\!vq+`!vq4\!vq+`!vq4\!vq+`!vq4\!vq+`!vq4\!vq+!sB3v!sB%v!sB4!vq$\!vq+`!vq4\!vq+`!vq1\!vq+`!vq7S;:!vo?!vf$;9Q;:!vP0]!vP+!$=_$;;!vS0]!vS+a!vS4]!vS+a!vS4]!vS+a!vS4]!vS+!sB3v!sB%v!sB4!vS$]!vS+a!vS4]!vS+a!vS1]!vS+a!vS5S;<!vQ?!vH$;;Q;<!v20^!v2+!$5\$;=!v50^!v5+b!v54^!v5+b!v54^!v5+!sB3v!sB%v!sB4!v5$^!v5+b!v54^!v5+b!v51^!v5+b!v53S;>!v3?!v&$;=Q;>!ul0_!ul+c!v3%?!uo0_!uo+c!uo4_!uo+!sB3v!sB%v!sB4!uo$_!uo+c!uo4_!uo+c!uo1_!uo+c!uo1S;@!um?!ud$;?Q;@!uN0`!uN+!'Z3$;A!uQ0`!uQ+d!uQ4`!uQ+d!uQ4`!uQ+d!uQ4`!uQ+d!uQ1`!uQ+d!uQ/S;B!uO?!uF$;AQ;B!uL,a!uL+eO1O3f0f1!sc+!$&v,Q;Af0i3;3H!,'t$3;i3<3H!,+:$3<i3=2H9!s2$=i3>2H8!s2$>i3?2H!$1p$?i3@2H!$UM$@i3A2H5!s2$Ai3B2H!s{%Bi3C2H!sz%Ci3D2H1!s2$D!s+$!#^c$C!&nH%!$rf$Ki3E4Hhid!sH$Ei3F3HC!$V`$Fi3G3Fl!#w[$Gi3H3Ffd!s3$H!#yc>!$]c$I4Fbrk!sT$I!sTEJ6Fallow!sV$J!sVEK5Fmaps!sU$K!sUEL3Fkn!sS$L!$_m1!sS6M3Fsr!sS$M!sS?212Fi3N3Hag!vL$N!s9$!$9+$pi3O2HF!s>$!#br$1i3P6Hclea!tV%Pi3Q5Hsam!v|%Qi3R5Hinv'!s5$!#k:$0OAi3S4Hms!wV%S!%F}1p!&c&3p+032!#jT$!#dz$!&g,04!&d@/!&a\%!s\%1O3ei3T3H!&q8$3Ti3U5Hpost!s5$U!w&EV3Hm!wW%V!&WKA!/K6$s!v{7!07<$!sL-2!sL?212Bi3W2HM!v>$Wi3X4Hst!$%#$Xi3Y2ms!s2$Yi3Z2M!s>%Zi3[2H!$$`$[i3\3HKW!s3$\!s+/i3]3_!$f~%]!tX$n!uyC!sR$\!$&e@2Fi3^4H11!x@%^i3_3H1!}Z%_!s+,2C!s2%i3`4H11e!s4$`i3a3H1!u0%a!sM'012!yh%a!w<?!tH%b3H1!u{%b!se%i3c3Hp!{S%c!s+$b!slEd2HK!sk$di3e2V!$iU$ei3f2V!$0N$f!yCEg2V!$i`$g!vNEh2HS!t>$hi3i3HU!t?%ii3j3HU!t@%j!t@Ek3HU!tA%k!sSEl3HU!xj%l!~a=i3m2HU!th$mi3n3Ep4!sY$ni3o3Ep!tu%o!t;Ep3Ep!u=%p!sSEq3E!+N~$3q!sSEr3Ep!u=%r!w,Es2X!u%%si3t2X!t`%t!t3Eu2X!t_%u!t2Ev3Sn!z9$3vi3w3Snw!s3$wi3x3Sg!{M%xi3y3Ls!zf%yi3z2U!{Y%zi3{2U!|:%{i3|3Lev!s3$|i3}3La!s3%}i3~3Hhi!s3$~!tG$Ci403HlopB214!#;J%i413Hpc!s9$1!s9'23HeqpB014!ut$!,uE&!uH<Ei433Hw!|N$4!#v|$E!sYC!sR$0!sR11!sR>3~!sRIi446Hfresh!t0$4!t0M2Kfef0f\O!$6V$C!&g['!/d~-!$-u$JQ34!$A7+!/\v135O!/]6=3!/]/-3!/f38E!$91,1!$91-2E!s+$d!sR-@!sR$=01!/q3$=!s'$0!wx&!sN/!s+$!/\i6Z!/\i14=O1O2!uR9!/NV$Z!+}b'!uY82n!uY-2o!uY8!u,X!/_k0!/re,2t!u%=2lO!/aeCYO!/ae:XQ1Yf[O1fWfVO5fUO!/k,9!v|<V!v|3<!v|CV!v|Bg!v|/h!v|{!/~g,2s!v|>e!v|EU!v|<TQ!0,]$fSfRO5fQ!v|TR!v|3;!v|CR!v|B`!v|/a!v|{!03H,2r!v|>^!v|EQ!v|<PQ1YfSO1fOfNO5fM!v|TN!/hc57O1!w%CN!w%BY!w%/Z!w%{!0@Y-!/k[&!w,;W!w,EM!w,<LQ1YfOO1fKfJO5fI!w,TJ!w,37!w$CJ!w$BS!w$/T!w${!0N?&6|!v}$!v{;Q!v{EI!v{<HQ!0c;$fGfFO5fE!v{E!uN$;010301!uP,!uN5i451cpB0145!wZ6B!wZ&k!$A8$!wR>B!wRBD!wR/E!wR:10112A010!0_o%!#>2-@!s+$A!sV-?!s+$=!u,6<!0pv%!u,E<!u,B@!u,/A!u,8?!u,83!sP&?!u,-K!s\-ni462H!sn$46i471T!s1$7i485model!s5$8i494FULL!s4$9i4:1R!s1$:i4;1!#Dl$;!sv$Li4<2cs!s8$<g05[]!%5L'!'8?&1!&cXA3FS0Q1KQ!1/c:Q1Nf0O6O:ei4=4arg!t<%=g05]Y!t<F2rz!tA9NO:eo").
Qed.

End NodesD.

Lemma some_inj_acs : forall a b : acs, Some a = Some b -> a = b.
Proof. intros a b H. exact (f_equal (fun o => match o with Some x => x | None => a end) H). Qed.

Section LayoutSound.
  Variable SEGS : list Segment.
  (* a worker A1: SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  (* [comment removed for export] *)
  Variable rz : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.

  (* [comment removed for export] *)
  Lemma e_argv1w_ge2 : forall E, 2 <= bv_unsigned (ev E V_ARGC) -> edenot E (e_argv1w rz) = edenot E (e_str1 rz).
  Proof.
    intros E H. unfold e_argv1w. cbn [edenot]. apply bv_eq. rewrite u_mul64, u_sltu64, u64_lit by lia.
    replace (1 <? bv_unsigned (ev E V_ARGC)) with true by (symmetry; apply Z.ltb_lt; lia).
    pose proof (u64_range (edenot E (e_str1 rz))). rewrite Z.mul_1_l. apply Z.mod_small. lia.
  Qed.

  Lemma e_argv1w_le1 : forall E, bv_unsigned (ev E V_ARGC) <= 1 -> edenot E (e_argv1w rz) = edenot E (ELit 0).
  Proof.
    intros E H. unfold e_argv1w. cbn [edenot]. apply bv_eq. rewrite u_mul64, u_sltu64, !u64_lit by lia.
    replace (1 <? bv_unsigned (ev E V_ARGC)) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  Qed.

  Lemma kw_argv1_respell : forall E M v v',
    kentry_ok SEGS E M (kw_argv1 v) -> edenot E v' = edenot E v -> kentry_ok SEGS E M (kw_argv1 v').
  Proof. intros E M v v' HK Hv. unfold kw_argv1 in *. cbn [kentry_ok] in *. rewrite Hv. exact HK. Qed.

  Theorem x_sound_layout : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XLayout.
  Proof.
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold node_layout in Hn.
    destruct (existsb (kentry_eqb (kw_argv1 (e_argv1w rz))) (kn cs)) eqn:Hex; [|discriminate]. cbn [negb] in Hn.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    (* [comment removed for export] *)
    apply existsb_exists in Hex as [K0 [Hin Heqb]]. apply kentry_eqb_eq in Heqb. subst K0.
    pose proof (proj1 (Forall_forall _ _) HK _ Hin) as HK0.
    assert (HK' : know_ok SEGS E (Mr A argH E cs model FULL)
                    (List.filter (fun K => negb (kentry_eqb (kw_argv1 (e_argv1w rz)) K)) (kn cs)))
      by (apply know_ok_filter; exact HK).
    assert (FIN : forall v, edenot E v = edenot E (e_argv1w rz) ->
                  cs' = set_kn cs (kw_argv1 v :: List.filter (fun K => negb (kentry_eqb (kw_argv1 (e_argv1w rz)) K)) (kn cs)) ->
                  srealizes (SEGS ++ VSEGS) (cfg_of (SEGS ++ VSEGS) R (pc cs) FULL model) T).
    { intros v Hv ->. specialize (Hk E R FULL model (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
      rewrite pc_set_kn in Hk. apply Hk; [|reflexivity].
      apply cs_ok_set_kn; [exact HC|]. constructor; [|exact HK'].
      eapply kw_argv1_respell; [exact HK0 | exact Hv]. }
    (* [comment removed for export] *)
    destruct args as [|[z| | | | | | |] [|e2 l2]]; try discriminate; destruct z as [|pz|pz]; try discriminate;
      try (destruct pz; try discriminate).
    - (* [comment removed for export] *)
      destruct (xhi (kn cs) (EVar V_ARGC)) as [hi|] eqn:Hhi; [|discriminate].
      destruct (Z.leb hi 1) eqn:Hle; [|discriminate]. apply Z.leb_le in Hle. apply some_inj_acs in Hn.
      pose proof (xhi_sound SEGS E _ (kn cs) (EVar V_ARGC) hi HK Hhi) as B. cbn [edenot] in B.
      apply (FIN (ELit 0)); [|symmetry; exact Hn]. symmetry. apply e_argv1w_le1. lia.
    - (* [comment removed for export] *)
      destruct (xlo (kn cs) (EVar V_ARGC)) as [lo|] eqn:Hlo; [|discriminate].
      destruct (Z.leb 2 lo) eqn:Hle; [|discriminate]. apply Z.leb_le in Hle. apply some_inj_acs in Hn.
      pose proof (xlo_sound SEGS E _ (kn cs) (EVar V_ARGC) lo HK Hlo) as B. cbn [edenot] in B.
      apply (FIN (e_str1 rz)); [|symmetry; exact Hn]. symmetry. apply e_argv1w_ge2. lia.
  Qed.
End LayoutSound.

