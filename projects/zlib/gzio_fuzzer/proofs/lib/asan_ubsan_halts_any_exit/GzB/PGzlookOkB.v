(* SPDX-License-Identifier: MIT *)
(* REWALK lk1 (twin was behind the RED PGzlookB): on GzB/PGzlookB's lk1 walks of the both
   image.  gz_look's frame is 112 (it saves s11 too; [glk_frame] carries 8 junk bytes and s11); the walks' shadow
   registers moved (s8 / s11 where A used s7 / s10), so the composition lemmas take the registers the walks do not
   read as variables ([x2] .. [x11]); and the both build zeroes zalloc / zfree / opaque inline, so the __asan_memset
   step and its hypothesis [MEMSETA] are gone: [glk_wz3] ends at inflateInit2_'s entry with the three words 0. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzKeepB WalkB KitB RtCalleesB GzReadKitB GzLookKitB PGzlookB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzlookOkB () := KReplay.lz_vm "#&BIK47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3GzB8PGzlookB6GLK_M!s|f1B8RT_iface9ALLOC_RASI45stdpp9bitvector;definitions2bv!xV@N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!sR:?!s<25State5Model00!s\K3Run6config00!vMqfdfs_only!xJfLib5RzCPS:mat_stable!s}i2FP4frm0C!zY73not!t5e2Gz6GzDefs6g_size!~c@!zsq4ASTA!x{K>!z=$!sE+=machine_state!y5r8entry_stC!|[@7Z_to_bv!wLself!#3yq3GLKC;!syg:!sy&OkB4Main5Paths9glA_facts!#9r73and00C5!#7x%6ZArith6BinInt1Z2lt!sB<3add!sC=pow!s|>e!s_=sub!xJA;bv_unsigned!yrp:USTACK_TOP!tm<6modulo!tFp6rt_sp!#6Eq!uA%WIN!}5qRT_!t$$!{lhA6ImplMA6i!s,$!#7@h6ImageA5bsegsI!#9:hNodes4nod!#4}g3GzB<GzContractsB4obsFI!#AU;prod00I!#4ym4gzst!uAg!sy%Read7gz_look!sze4Spec5Monad1M!#5q~5glA_Q!u{h9GzEnvLaws8env_laws!s~r;law_mem_inv!t%r7law_stk!s}r=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xush!x/wpo!w&s?law_frame_local!t,r>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|Tj!#;x35env_A!u/h;!s~-5owned!#WO;6option!#Vuj!#>B0TP_A!#>B+!#YQ$7ListDef6Forall!#Uv-!#>c71C!sF;3fst!sC=sn!#Gpp7rt_live!#[p64incl!#@{;3nat!#VPrrt!|Z%!#Lp3Peano2le00!v9<6length!sF23Nat3ad!vSrcall_!#Axf3Lib5Frame3!#=mg3Lib3Mem7!#?f%I!#`8:!#E$h5GzRel5fp_of!#YV76eq_sym!uOi6MStateC!#V0%_!#Plo!t/-<!s|'_lit!#Zi?!#e7+9micromega;ZifyClasses7rew_iff!#Q[<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8!|j$Na!|9,!t6=7inj_addK!#7usgz_fn0P!}]p:FRAMES_MAX!v8B9and_morph!vaCeq_iff!uv{V!#Yc<mul!v;p5mcos!#d&e4GzIB8IA_Calls>GIA_STATE_SIZEK!#93?2!sEA1!zG>9is_nonneg!ww69SatDivModCZ_mod!sP&!sW'!w%;>pow_po!t#'!#6974True!#_l=:pow!sf9!uS,:comparison!sp>7!sL%eI!uV5:ZM!zZ,!s\$!x$$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!#Y9<list!u@86VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A1!#J?C2!tZI5!w1F5!t~E7!y#<8B!sm&!sH6!|T-CZ!sT$Checker_sou!y\?boo!#KP?!sF$1!t@A=!t@0!sR6!|L&4f!{7?!w5'!#cOkDefs5g_how!sxo4LOOK!swpGZIP!swo8g_direc!#zTo5s_ain!sxo6g_st!#a%i!x\,eof!tspx_ha!#ZQi!sy&3g_x!tqrnex!$$1rwan!syp4g_fd!xZsrr!tqpZ_!~8q;Z_MEM_ERROR!s~o<Z_DATA!t#u;Z_BUF!s~%!#tPq_z!#8#p3s_zK!tqt1!$=%9x00!t;u3!v-h!#P1-6msg!#\bg!~i-b_data!}prou!#4^rjun!unp7g_ag!#;8j!wj/3gz!#:@h!#_?$7gzf_rel!tvt5gz!yar=GZ!#UN,!uzn6gz_!#^;5!#Xg+opp!v>t7PO!#[}$!|$ox_pos!~uuin_in!}$smode!}$rstar!tuspast!turlev!}#j!sz&:g_strategy!tyrrese!$ETskip!syseek!}u=eqb!t>ps_n!#9wrs_a!syr7GZ_READ!szo4zle!#O&o4g_!#;ii!#7p$8ou!#yb%!~cst!$0ue3Lib4Step8rw_cells!uqn7gz_head!vlomsg_addr!tuopad0_14!syn;GZ_OFF_STRM!txozs!vos9gz_field!xgo6gz_mem!turzsta!$:Qi!s{%<ivs_disjo!#?1j!#~X%gz_fp!#~X;!#ah4!sB%5False!#c@3!#q9-1!s{89!s_$_ind!sE87f_equ!$:}i!}=&gz_owne!t?98!u[%_rC!$_TM9cf!#B_$!tvf3GzB5WalkB8asta_p!#7xf!s{,3!svr:!$P,$_evt!#7xh!$'X%2MS!svi!$0z%mk!#Z9e1A6Shadow3SHB!$+P<shiftr!w+i!$\z'7GLK_TST!s}e6Common8PropExec7seg_rom!u#r9glk!$8&$!x7o5munch!sxpw!$DSh3Lib4Exec3!{ri!xk0glk_wnz!{%f!$+~+@af!$D9&consts!#udD6!tOg6D_defs;ASTA_unpack!s}hZA_kit<ART_of_!y>j!s~,w!vJ-!wNp=!$Id&tatic!t%p7in!#I6i!$C:-in_f!~7j!zM/!s}+_shad!#xuf!x'+;!x''ni!$6Rp3ART!#A&73a!$'u9!$$951!#4}n<!{_$_weak!#Pkf!t#,7outsid!$m4<7div_mo!$n6=div!sC<=mod_pos_boun!$OM<!$6I-2!uUi9LiaTuning9zify_done!$+kE7!#6,D!$,ZF3!wjo6sub_fp!#9tgP6GzCall>disj_all_keeps!$PE6;!$Ra$_impl!uEo=!#LO&_from!vkF!#:>e!#f'18!ut'!t$t5!vm%!wqgB7GzKeepB9gzf!wm'!#Nd6proj1!u@t6src!#n[j!s~0wr_api!s~ue!s~j3GzB:!$pq$KitB;pf_api_read!%5,9x01!$pD~7glA_ts!#EUi!#OH$=pin_!%1on!t$+>pin_!%1soGzR?!wV%!x[+=same_pos!$i?i!$~Z1v!$mGf!$^O1credi!$UxB;!$Vg%_rev!w[i!$cy/>live_keep!vVu3rt!#5Ni!%=s12C<!|j}1Z6glA_O2!%$FiCells4cell!$-Lf!sy35!v%~!v%'p!$`ti3Arr5u8arr!{/v9!{/+C:!v0w9glA_zcont!w8~s1Z:!t6$parts!t7~s1Z=glA!#dO$_ou!$nV,!$o\03ma!#gL83if!$g?,7!$_U&MorphismsDiff_impl_subrelation!#E'6=!#E'%f!s,$!uj~s1Z!x3$in_O1!t6~s1Z>glA_self!#hP%!#@hf5GzOps6gfresh!$qr<sum!$lqlOps8gi_init2!szh!$0@&set_z!#BwkLookKitB5gk_gb!y{7:!$sI$_map!tDt>gk_bytes_range!t-t:gk_split64!#96t!$zL=a!$6}f!t>,:cells_siz!#\>g6Zh_kit<!#~R&_ap!#4W88!#As$fl!#BGA3inj!sI68ZifyInst7Inj_Z_Z!$r0D!vWi!#A,3II!s|r8GLK_ZVER!s~r>INFLATEINIT2!%+Pf3!#jB4z3!#_ZC!$i4%5!sOK7!twhR8GzRFrame:!#_/%_in!#:t~!#:t,!#^gi!#Z3$B!|h+transpor!#KqB8or!$vi%!ue~1Z<!#Ej$!#lhj!#6l1;gk_u8_!#t,s3ivl!#Hz~!#Hz%z2!$z`s9gz_callee0;!w5j!u8,!x;$mc_!$/^i!t+;mall!~f6!$tt:3!#Jbx;!t]$odel!#A3f!#C%'7gmallo!#sYp8e_!s|k!#7e61!uvk!$1`%byte!$8,h!#Ey&g_msg!#NA~!#NA/!$Chg!t:$RtC!}c$sB@call_c!}~&_Au!#4~h3Mem5wr_at!svm8!#Gg$!syg!#_K-unwind_!#~_g!$22'ac!|xq9rng_clas!$#Up7rt_ce!#{Nq8LIVE!$Y6k!$Z7/gz_p!%3~g!%86-rt_after_fC!%ooX6ms!$Cmh!%dY,;!$;R%!$3Vh!ue-<!{V&ok_!#APk!#4i+9glA_site!%&Z,!%LQ81!#~<@neg!#~<$!%?V+!#N%$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#I\J4!#}e=3Pol!$'+j!$@-%6ret_pc!szp;!sz%_ev!#9'f1B5D_kitA!#SP+gree_nw!t&m8!sy%o!#;&i!#{M&>!u%+!#|Ri!$MM+!$U,%!#WU$!$CH;to_na!$Mmn;ZSTREAM_PU!$Dg<3max!#WP>@!%JY$_!tl%_eq!sp<8max_spec!vYo!$To%!vY%!#Op~!#Op'!xl%!#C1~!#C1$gzo!#fOj3!#{d'?!#{`+_tru!#Lsi!#H>2!#v1~!#v1'!%Hf>8inj_succ!#:6|2!w]o>!$%A'!w\n!t%%;!#Bx%!$#;h!#5g-;u8arr!{v~!{v+!#Vk$!#>HC!wYj!#x8/?!$$A+trans".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** malloc's two call sites in gz_look are allocation sites the unwinder knows. *)
Lemma glA_site1 : In GLK_M1 ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "##a#p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$-!t1/!s555!s5'7O1S1<O1S1=!sn'S1>O1S1?!t-3!sB%@O3g003OS1AQ12Q1@g003fS1B!s4$3!uU75Q1;O1S1C!sr3DQ!s]3!to/!sU4E!sU:!ug5:!sa1!si,F!si7!wT85Q19!s\'G!sq7HQ!uj<!s%+!s_8I!tR:!tL24!s54!sz%!y1$JO1S1K!sv%L!t#'M!s,%N!tC7O!vZ=!s2+!s_8P!vP@!sn8!zm&Q!su5!s{'R!uyC!s5+MO1S1S!s^'T!so3U!tl@!sU4VQ!zfB!s+%S!s^1!sd'W!sd7!sj/5!s84LO1S1X!se%Y!s|7O1S1Z!v+=!v{2YO1S1[O1S1\!so7]!|^@!s5%!s_8^!ve=!uG/!tH$_!sg7`!v9:!u3/!s_8a!s_@!y+2!sD/K!sl/b!s,%c!t07d!xb:!s+/!s_8e!x]=!tZ2!tM&fO1S1g!so5h!z4C!sZ6i!u+=!s2+f!s]3O1S1j!~G=!s/25!sG1<O1S1k!sk%l!t$5!t0,m!tiC!v<2!ss@n!~h@!|e8!s++J!so/o!t2=p!x7@!t82!sn-S1q!sq3r!zm=5Q!sU5s!vI@!u`2QO1S1t!si1!sq,u!#4'?!wH;=O1S1vO1S1wO1S1x!t+9O1S1y!|5@!yQ/!tq-S1z!sl1{!v>=!sP2|!zf=!tJ5!u-$S1}!si/!sq,~!w+C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{8:!te4!si=3!#4$B!yY5v!sr9!sx'4!sxC!su+!sx%X!sc/5!s,%6!sy17!vV<!sP38!wfB25O1S29O!u&2:!s]:!t2%!sU4;!sU'@!wG:!wM2?O1S2<!sl1O1O1!tD?!tJ&!s\M4!s%15Q1>!sX'S2=!siB!vA/=O1S2>!sUF5Q!sME5!s/1!tp24Q!#8U$!s$%S2!vG$@!sz/!t$:!w&42@O1S2A!s_D5!ub1!sWH!u-42!#Kw7g004FQ12O1O3!s$3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3O3Q10Q11!vB$DQ1@O3Q!#N\&Q2i!sE0E!sE3h!sE0F!sE3g!sE0H!sE3f!sE0I!sE3e!sE0O!sE3d!sE0P!sE3c!sE0R!sE3b!sE0U!sE3a!sE0V!sE3`!sE0W!sE3_!sE0Z!sE3^!sE0]!sE3]!sE0^!sE3\!sE0`!sE3[!sE0a!sE3Z!sE0d!sE3Y!sE0e!sE3X!sE0h!sE3W!sE0i!sE3V!sE0j!sE3U!sE0m!sE3T!sE0n!sE3S!sE0p!sE3R!sE0r!sE3Q!sE0s!sE3P!sE0u!sE3O!sE0y!sE3N!sE0{!sE3M!sE0|!sE3L!sE0~!sE3K!sE/20!sE3J!sE02!sE3I!sE03!sE3H!sE04!sE3G!sE07!sE3F!sE08!sE3E!sE0:!sE3D!sE0;!sE3CO3g004f!v7'@!sG3B!sG$5@!s6%O2!#7i4!s$c!t;%g005Zg0070O3eo").
Qed.
Lemma glA_site2 : In GLK_M2 ALLOC_RAS.
Proof. unfold GLK_M2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

(** A small malloc's charge (RT_iface's flat 2^27 up to 64512 bytes), the inflate state's among them. *)
Lemma glA_mc_small : forall n, n <= 64512 -> mcost n = 134217728.
Proof. intros n Hn. unfold mcost. destruct (Z.leb_spec n 64512); [reflexivity| lia]. Qed.
Lemma glA_mc_state : mcost GIA_STATE_SIZE = 134217728.
Proof. apply glA_mc_small. unfold GIA_STATE_SIZE. lia. Qed.

(* ---- GzR.LookKit14's reset kit, at bsegs ---- *)
Lemma kit_disj_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

Section Kit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation own := (owned dblocks iblocks).

Lemma kit_kx_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** The handle an inflateReset arm returns, from the handle [g] it starts with and the reset stream state [i]. *)
Definition reset_of (g : G) (i : IS) : G :=
  set_direct 0 (set_junk (if g_junk g =? -1 then 0 else 1) (set_how GZIP (set_z (ZInf i) g))).

Ltac kit_rec g :=
  destruct g as [gself [gxh gxn gxp] gmode gfd gpath gsize gwant [gip gid] [gop god] gdirect gjunk ghow gagain gstart
                 geof gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [reset_of set_z set_strm set_direct set_junk set_how g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z b_ptr b_data x_have x_next x_pos] in *.

Lemma own_reset : forall (g : G) i i', s_z (g_strm g) = ZInf i -> iblocks i' = iblocks i ->
  own (Some (reset_of g i')) = own (Some g).
Proof.
  intros g i i' Hz Hb. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs. kit_rec g. subst gz.
  rewrite Hb. reflexivity.
Qed.

Lemma ok_reset : forall (g : G) i, gz_ok g -> g_mode g = GZ_READ -> gz_ok (reset_of g i).
Proof.
  intros g i H Hm. unfold gz_ok, out_live, in_int in *. kit_rec g. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - unfold GZIP. lia.
  - intros [Hs _]. apply H23. split; [exact Hs| left; reflexivity].
Qed.

Lemma fields_reset : forall (g : G) i inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (reset_of g i) inp outp nxt start skip ni no GZIP eof past rst ao.
Proof.
  intros g i inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm.
  unfold out_live, comp_live in *. kit_rec g. subst gmode.
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj F7 (conj _ _)))))))).
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  -
    intros Hw. exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

(** The empty-read invariant after a 'G' handle's first look (junk -1 to 0). *)
Lemma er_reset : forall (g : G) i, gz_er (Some g) -> g_mode g = GZ_READ -> g_size g <> 0 -> g_junk g = -1 ->
  gz_er (Some (reset_of g i)).
Proof.
  intros g i H Hm Hs Hj g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  clear H. kit_rec g. subst gjunk. cbn [Z.eqb Pos.eqb].
  refine (conj (or_intror (conj eq_refl (conj eq_refl Hs))) (conj (or_intror (or_introl eq_refl)) (conj H3 (conj H4
         (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj _ (conj _ (conj H12 (conj H13 (conj (or_intror eq_refl)
         (conj _ _))))))))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists i. reflexivity.
  - intros E. destruct (H15 E) as [E1 _]. exact (conj E1 eq_refl).
  - (* (R) slot 16: a reset handle has again 0 *)
    first [reflexivity | exact H16].
Qed.

(** What a handle owns besides its block and its stream's blocks. *)
Definition noz (g : G) : list (ptr * Z) :=
  (buf_allocs (g_in g) ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.

Lemma ivs_disjoint_app_sep : forall L1 L2, ivs_disjoint (L1 ++ L2) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) L2) L1.
Proof.
  induction L1 as [|a L1 IH]; intros L2 H; [constructor|]. cbn [app ivs_disjoint] in H. destruct H as [Ha H].
  constructor; [| apply IH; exact H]. apply Forall_app in Ha. exact (proj2 Ha).
Qed.

(** Each of them misses the state block and every block of the stream. *)
Lemma noz_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => (snd iv <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= fst iv)
                    /\ Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (z_allocs dblocks iblocks g)))
         (fp_of addr (noz g))
  /\ Forall (fun jv => addr (g_self g) + GZ_STATE_SIZE <= fst jv \/ snd jv <= addr (g_self g))
            (fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (EL : fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g)
               = fp_of addr (noz g) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold noz, fp_of, msg_allocs. rewrite <- map_app. f_equal. rewrite <- !app_assoc. reflexivity. }
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
           :: fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g))) in H.
  rewrite EL in H. cbn [ivs_disjoint fst snd] in H. destruct H as [Hself H].
  pose proof (ivs_disjoint_app_sep _ _ H) as Hz. apply Forall_app in Hself. destruct Hself as [Hs1 Hs2].
  split; [|exact Hs2].
  rewrite Forall_forall in Hz, Hs1 |- *. intros iv Hiv. split; [| exact (Hz iv Hiv)].
  pose proof (Hs1 iv Hiv). cbv beta in *. lia.
Qed.

Lemma in_noz_in : forall (g : G) pi, b_ptr (g_in g) = Some pi ->
  In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (noz g)).
Proof.
  intros g pi E. apply (in_fp addr (noz g) (pi, zlen (b_data (g_in g)))). unfold noz, buf_allocs. rewrite E.
  left. reflexivity.
Qed.

Lemma in_noz_out : forall (g : G) po, b_ptr (g_out g) = Some po ->
  In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (noz g)).
Proof.
  intros g po E. apply (in_fp addr (noz g) (po, zlen (b_data (g_out g)))). unfold noz. apply in_or_app. left.
  apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_noz_path : forall g : G,
  In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (noz g)).
Proof.
  intros g. apply (in_fp addr (noz g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold noz.
  apply in_or_app. right. left. reflexivity.
Qed.

Lemma in_noz_msg : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  In (addr p, addr p + (zlen bs + 1)) (fp_of addr (noz g)).
Proof.
  intros g p bs E. apply (in_fp addr (noz g) (p, zlen bs + 1)). unfold noz, msg_allocs. rewrite E.
  apply in_or_app. right. right. left. reflexivity.
Qed.

(** A callee that keeps the handle's arrays (besides its stream's blocks) keeps [gz_mem]. *)
Lemma gz_mem_keeps_noz : forall (m m' : mem) (g : G) inp outp ni nxt start skip no how eof past rst ao K,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  g_size g <> 0 -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps bsegs K m m' -> (forall iv, In iv (fp_of addr (noz g)) -> In iv K) ->
  gz_mem bsegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp ni nxt start skip no how eof past rst ao K Hf (Hin & Hout & Huser & Hpath & Hmsg) Hs Hsrc HK HKi.
  destruct Hf as (Fi & Fo & _).
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (noz g)) -> n = Z.of_nat (length bs) ->
                u8arr bsegs m (addr p) (gz_bytes bs) -> u8arr bsegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hi En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hi| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split; [|split; [|split; [|split]]].
  - intros _. destruct (Fi Hs) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_in g)))); [exact (in_noz_in g p Ep)| unfold zlen; reflexivity| exact (Hin Hs)].
  - intros Hol. destruct (Fo Hol) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_out g)))); [exact (in_noz_out g p Ep)| unfold zlen; reflexivity| exact (Hout Hol)].
  - intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Es). rewrite Es in Huser |- *. exact Huser.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1));
      [exact (in_noz_path g)| rewrite <- zlen_app1; reflexivity| exact Hpath].
  - intros p bs Em.
    apply (T p (zlen bs + 1)); [exact (in_noz_msg g p bs Em)| rewrite <- zlen_app1; reflexivity| exact (Hmsg p bs Em)].
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation after head writes                                            *)
(* ------------------------------------------------------------------------- *)

Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [GzRFrame.gz_rel_hz] for a read handle whose pending input may stay ([s_ain] and [s_src] as [g]'s) and whose
    direct flag and stream may change (the stream's state at [g'] given before the writes, its blocks [g]'s). *)
Lemma rel_hd : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                      nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch (hz_iv addr g) m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  (s_ain (g_strm g') = 0 \/ (s_ain (g_strm g') = s_ain (g_strm g) /\ s_src (g_strm g') = s_src (g_strm g))) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> z_allocs dblocks iblocks g' = z_allocs dblocks iblocks g ->
  g_size g' = g_size g -> g_mode g' = GZ_READ -> g_mode g = GZ_READ ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Hain Eself Ein Eout Epath Emsg Ez Esize Emode' Emode.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. intros [Hs _]. split; [rewrite <- Esize; exact Hs| left; exact Emode]. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz bsegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
        apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz bsegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - destruct Hain as [E0|[Ea Es]].
      + rewrite E0. intros Hc. exfalso. apply Hc. reflexivity.
      + intros Ha'. rewrite Es. rewrite Ea in Ha' |- *. specialize (Huser Ha').
        destruct (s_src (g_strm g)) as [off|bs off]; [rewrite Ein; exact Huser|].
        destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [exact Eni|]. split; [| split; [rewrite Efp; exact Hsep| tauto]].
        pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as Hs0.
        cbn [fst snd] in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold hz_iv. cbn [disjoint_from].
        unfold gz_bytes, zlen, GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. rewrite length_map. split; [lia| exact I].
    - rewrite Epath.
      apply (u8arr_owned_hz bsegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)).
        apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz bsegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g')) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

End Kit.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Variables (cpc_of cstack_of : gz_callee -> Z).
Variable init2_stack : Z.
Hypothesis Hpc : pc_of FGz_look = GLK.
Hypothesis Hpca : pc_of FGz_avail = GZ_AVAIL_A.
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.
(* gz_look's frame is 112 (add sp,sp,-112 at 0x8bb80; it saves s11 too). *)
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGz_look /\ 112 + stack_of FGz_avail <= stack_of FGz_look
                  /\ 112 + cstack_of CMalloc <= stack_of FGz_look /\ 112 + init2_stack <= stack_of FGz_look.
(** zlib 1.4: gz_look calls inflateReset (0x8dc1c on the both image) on a handle whose buffers exist.  Its stack budget, inside gz_look's 112-byte frame, as plain PLook's [Hsr]; an
    instance takes [xs XAInflateReset], under GzStackB's [leafA]. *)
Variable reset_stack : Z.
Hypothesis Hsr : 112 + reset_stack <= stack_of FGz_look.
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
(** gz_look takes no fake frame of its own; its credits and live chunks are its two mallocs', inflateInit2_'s and
    gz_avail's. *)
Hypothesis Hres : (fk_of FGz_avail <= fk_of FGz_look)%nat /\ 0 <= cr_of FGz_avail
                  /\ 2 * 134217728 + mcost GIA_STATE_SIZE + cr_of FGz_avail <= cr_of FGz_look
                  /\ (3 + lv_of FGz_avail <= lv_of FGz_look)%nat.
(** The instance laws, as in PGzgetcOkB: [law_A_keep], 8-aligned owned blocks, the owned blocks below the stack, the
    stream relations framed at [bsegs], and the file behind the handle kept by a call that frames the client (plain
    PLook's [rd_frame]). *)
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
(** Gap (e): the want bound, gz_ok's seventh clause. *)
Lemma glA_want : forall g : G, gz_ok g -> g_want g <= 32256.
Proof using. intros g (_ & _ & _ & _ & _ & _ & Hw & _). exact (proj2 Hw). Qed.
(** The callees. *)
Hypothesis MALLOCA : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FRESHA : gfresh_specA gops nstep.
Hypothesis INIT2A : iinit2_specA gops init2_stack addr zri i_tin i_tout iblocks env frame cl_live cl_frames RT nstep.
(** zlib 1.4: inflateReset(strm) by GzIB.IA_CallsReset's [ireset_specA] (plain PLook's [IRESET], ASan's call). *)
Hypothesis IRESETA : ireset_specA gops reset_stack addr zri i_tin i_tout iblocks env frame cl_live cl_frames RT nstep.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rpos := (GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rlive := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).

(** [GzLookKitB.gk_zcont] / [gk_model_z] with the continuation as gz_look on the new handle (1.4: it goes to the
    direct / junk test). *)
Definition glA_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> config -> Prop) (c2 : config) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implMA (gfresh gops i (g_want g)) s2 (fun inb s3 c3 =>
        implMA (gfresh gops o (g_want g * 2)) s3 (fun outb s4 c4 =>
          implMA (gi_init2 gops) s4 (fun ri s5 c5 =>
            match ri with
            | inl is => implMA (gz_look gops gfuel (set_z (ZInf is) (gk_gb g i o inb outb))) s5 Q c5
            | inr _ => False
            end) c4) c3) c2
  | _, _ => False
  end.

Lemma glA_model_z : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_size g = 0 -> 0 < g_want g ->
  implMA (gmalloc gops (g_want g)) s (fun pi s1 c1 =>
    implMA (gmalloc gops (g_want g * 2)) s1 (fun po s2 c2 => glA_zcont g pi po s2 Q c2) c1) c ->
  implMA (gz_look gops gfuel g) s Q c.
Proof.
  intros g s Q c Hsz Hw H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros pi s1 c1 H1. cbv beta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H1|]. intros po s2 c2 H2. cbv beta.
  unfold glA_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *; [| contradiction H2| contradiction H2|
                                                                       contradiction H2].
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H2|]. intros inb s3 c3 H3. cbv beta zeta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H3|]. intros outb s4 c4 H4. cbv beta zeta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H4|]. intros ri s5 c5 H5. cbv beta.
  destruct ri as [is|e]; cbv beta iota in H5 |- *; [| contradiction H5].
  apply (gk_gret gops gret_mret nstep). cbv beta iota.
  pose proof H5 as HL.
  unfold gz_look in HL. replace (g_size (set_z (ZInf is) (gk_gb g i o inb outb)) =? 0) with false in HL
    by (symmetry; apply Z.eqb_neq; cbn; lia).
  cbv beta iota in HL. apply (gk_gbind_gret gops gret_mret gbind_mbind nstep) in HL. cbv beta iota in HL.
  unfold gk_gb in HL. exact HL.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
(** The budgets of gz_avail ([crA], [lvA]) and of gz_look ([crL], [lvL]), and gz_avail's contract at its budget: the
    table's entries and [gz_avail_stmtA] for [gz_look_okA]; 0 and [gz_avail_stmt2A] for [gz_look_ok2A]. *)
Variables (crA crL : Z) (lvA lvL : nat).
Hypothesis AVb : forall (g1 : G) (file : Z), g_size g1 <> 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_avail) (stack_of FGz_avail) (fk_of FGz_avail)
    crA lvA (owned (Some g1)) (gz_avail gops gfuel g1) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g1 file s m a0 /\ errno_cellA m) (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g1 file r s' m' a0' /\ errno_cellA m').
Hypothesis HbN : 0 <= crA <= crL /\ (lvA <= lvL)%nat.
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_look <= FRAMES_MAX)%nat.
Hypothesis HcrE : crL <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lvL <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** gz_look's contract's post at this call. *)
Definition glA_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r)))
                    (fun r s' m' a0' => rpos g A r s' m' a0' /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - crL <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvL)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma glA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 112
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 112.
Proof using HAlo HgfE HfkE HlenE HcallE HartE HbN lvL lvA crL crA mE sE Hres lv_of cr_of fk_of AF iblocks dblocks i_tout i_tin d_tout d_tin zri zrd Hstk init2_stack cstack_of stack_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW| lia].
Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma glA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a gz_look-frame cell (at or above lo) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma glA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** The gz_avail call at a config at its entry (gz_look's frame pushed, the handle [g1] at [A]), and gz_look's
    return: the contract's post. *)
Lemma glA_avail : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 : word) (jf : list byte)
    (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_avail gops gfuel g1) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' glA_Q c') cf.
Proof using HAlo HA8 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE HbN AVb Hres lv_of cr_of fk_of AF Hlaws client Hstk Hpca init2_stack cstack_of stack_of pc_of law_errno_cellA.
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 jf cf Hfd Hms HA FR
         Henv HART Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (AVb g1 A Hsz1) as AV. unfold call_contract_A in AV. rewrite Hpca in AV.
  eapply implMA_mono.
  { eapply AV.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm1|]; split; [exact Her1| exact Hrok1]|].
      exact (glA_eca _ _ _ _ _ _ Henv0).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [ga ra'] s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] Hec2].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_AV; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfa; inversion Hlive2; assumption).
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh2 & Hzs2 & _).
  rewrite Eaina in Hzs2. unfold GZ_OFF_STRM in Hzs2.
  (* gz_look's frame: gz_avail left it (law_frame_above) *)
  assert (FR2 : rw_cells bsegs m2 (usp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
  (* gz_avail's return carries no model predicate: re-pin there *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_waft RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2 | exact STK2
      | lia | exact USPH | exact LOS | exact HAlo | exact Hzs2 | exact Hr | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6'). intros ms (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 &
                                                               u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split bsegs m2 lo (usp + -112) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2)|].
    split; [apply keeps_nil|].
    split; [| exact Hec2].
    unfold rd_pos. split; [| split; [exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hmga|]. split; [exact Hgfa0| split; [exact Hera| exact Hroka]].
  - cbn [ms_mem]. split; [exact ART2| split; [exact MI2| exact STK6]].
Qed.

(** The gz_avail call at a config at its entry (gz_look's frame pushed, the handle [g1] at [A]), and gz_look's
    return: the contract's post. *)
Lemma glA_avail2 : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x5 x7 x9 x10 x11 : word) (jf : list byte)
    (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 x2 x3 (wz (A + 144)) x5 (wz SHB) x7 (wz ((A + 144) ≫ 3 + SHB)) x9 x10
                            x11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_avail gops gfuel g1) s
    (fun z s' c' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ implMA (mret z) s' glA_Q c') cf.
Proof using HAlo HA8 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE HbN AVb Hres lv_of cr_of fk_of AF Hlaws client Hstk Hpca init2_stack cstack_of stack_of pc_of law_errno_cellA.
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x5 x7 x9 x10 x11 jf cf Hfd Hms HA FR Henv
         HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (AVb g1 A Hsz1) as AV. unfold call_contract_A in AV. rewrite Hpca in AV.
  eapply implMA_mono.
  { eapply AV.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm1|]; split; [exact Her1| exact Hrok1]|].
      exact (glA_eca _ _ _ _ _ _ Henv0).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [ga ra'] s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]] Hec2].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_AV2; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfa; inversion Hlive2; assumption).
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh2 & Hzs2 & _).
  rewrite Eaina in Hzs2. unfold GZ_OFF_STRM in Hzs2.
  (* gz_look's frame: gz_avail left it (law_frame_above) *)
  assert (FR2 : rw_cells bsegs m2 (usp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
  (* gz_avail's return carries no model predicate: re-pin there *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_waft2 RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2 | exact STK2
      | lia | exact USPH | exact LOS | exact HAlo | exact Hzs2 | exact Hr | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6'). intros ms (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 &
                                                               u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split bsegs m2 lo (usp + -112) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2)|].
    split; [apply keeps_nil|].
    split; [| exact Hec2].
    unfold rd_pos. split; [| split; [exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hmga|]. split; [exact Hgfa0| split; [exact Hera| exact Hroka]].
  - cbn [ms_mem]. split; [exact ART2| split; [exact MI2| exact STK6]].
Qed.

(** gz_look's 'G' arm: the model after inflateReset's return. *)
Lemma glA_model_reset : forall (g0 : G) (i : IS) s (Q : G * Z -> St -> config -> Prop) cc,
  g_size g0 <> 0 -> g_direct g0 = -1 -> g_junk g0 = -1 -> s_z (g_strm g0) = ZInf i ->
  implMA (gret gops (gi_reset gops i)) s (fun i' s' cc' => implMA (mret (reset_of g0 i', 0)) s' Q cc') cc ->
  implMA (gz_look gops gfuel g0) s Q cc.
Proof.
  intros g0 i s Q cc Hnz Hd Hj Hz H. rewrite gret_mret in H. unfold gz_look.
  replace (g_size g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gret gops gret_mret nstep). cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g0 =? -1) with true by (symmetry; apply Z.eqb_eq; exact Hd). cbn [orb]. cbv beta iota.
  replace (g_junk g0 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Hj; discriminate). cbn [andb].
  cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gret gops gret_mret nstep). cbv beta iota.
  rewrite Hz. rewrite gret_mret.
  pose proof (implMA_bindK nstep Hnobs (mret (gi_reset gops i)) (fun i' => mret (reset_of g0 i', 0)) s Q cc H) as H2.
  exact H2.
Qed.

(** inflateReset's call, from its entry: the handle is the model's reset one, then the return. *)
Lemma glA_rst : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 x11 : word) (jf : list byte) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_IR) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                            (wz (A + 136)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) x4
                            (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB)) x8 x9 x10 x11 t3 t4 t5 t6)
                         F (wz INFLATERESET_A) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gret gops (gi_reset gops i)) s (fun i' s' c' => implMA (mret (reset_of g1 i', 0)) s' glA_Q c') cf.
Proof using All.
  intros Σa PMa g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 x11 jf cf Hfd Hms HA FR Henv HART
         Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hd1 Hj1 Hz1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [HA0' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain & _).
  rewrite Eain in Hzs.
  unfold gz_zstate in Hz. rewrite Hz1 in Hz. destruct Hz as (Hzr0 & Eti & Eto). subst ti to.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose (O := (g_self g1, GZ_STATE_SIZE) :: noz g1).
  assert (Eown : owned (Some g1) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz1.
    replace (g_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz1).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g1 Hsz1 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz1 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g1)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (usp + -112)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  (* ireset_specA's new premise (the stream apart from the inflate blocks); on B too, from Hzs_self: every
     inflate block lies outside the gz_state chunk [A, A + 248), which holds the stream [A + 136, A + 248). *)
  assert (Hsepi : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                    (fp_of addr (iblocks i))).
  { eapply Forall_impl; [| exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_SIZE in *. lia. }
  pose proof (IRESETA O (A + GZ_OFF_STRM) ni 0 no ao i p1 p2 Kx Hdk Hoi Hsepi ltac:(unfold GZ_OFF_STRM; lia)
                ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia)) as IC.
  unfold call_contract_A in IC.
  eapply implMA_mono.
  { eapply IC.
    - rewrite <- Eown. exact Henv.
    - cbv beta. split; [exact Hzs|]. split; [exact Hzr0|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx].
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros i' s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta.
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GLK_IR; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (INA2 : In (A, 248) (rt_live RT Σ4)) by (rewrite Hfile; inversion Hlive2; assumption).
  assert (FR2 : rw_cells bsegs m2 (usp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells bsegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact Hhead]. }
  pose proof (glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  assert (Hzs2' : rw_cells bsegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')).
  { unfold GZ_OFF_STRM in Hzs2. exact Hzs2. }
  assert (Hzs2'' : rw_cells bsegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')) by exact Hzs2'.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ4 _ _ cf' HC')).
  { intros ms <-. eapply (glk_wrst RT AF);
      [ exact HA0 | exact HA8 | exact HAh | exact ART2 | rewrite SP4, SPa; exact LOW | exact INA2 | exact FR2
      | exact STK2 | lia | exact USPH | exact LOS | exact HAlo | exact GG2 | exact Hzs2'' | exact MI2 ]. }
  intros c6 HA6. exists Σ4.
  destruct (asta_unpin RT Σ4 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  rewrite Eown in LKa.
  split; [| split; [rewrite FRS4; exact FRSa| split; [lia| split; [rewrite SP4; exact SPa| split; [rewrite VS4; exact VSa|
    split; [lia| cbn [fst]; rewrite (own_reset dblocks iblocks g1 i i' Hz1 Hib), Eown;
                 exact (live_keep_trans _ _ _ _ _ _ _ LKa LK4)]]]]]].
  apply (asta_mono RT Σ4 (fun _ => True) _ _ c6 HA6').
  intros ms (m3 & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK6 & GH3 & ZP3 & MU3 &
             WM3 & MI3).
  assert (HinA : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g1)))).
  { rewrite Eown. unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (HW : forall x, outside (fp_of addr (owned (Some g1))) x -> outside [(A, A + 136)] x).
  { intros x Hx. cbn [outside]. split; [|exact I]. pose proof (outside_in _ _ _ _ Hx HinA). unfold GZ_STATE_SIZE in *. lia. }
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (owned (Some g1))) m2 m3).
  { eapply munch_weaken; [| exact MU3]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s' m2 m3 (owned (Some g1)) (wz (usp + -112)) tp lo Henv2a MUo WM3 MI3) as [Henv3 Hfr3].
  destruct (stk_split bsegs m3 lo (usp + -112) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m3 (owned (Some g1)) sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv3 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  pose proof (Lmono c s' s' m2 m3 sp (wz (usp + -112)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr3.
  assert (Hmem2 : gz_mem bsegs addr dblocks iblocks m2 g1 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz1| | exact Hk2|].
    - intros Ha. exfalso. exact (Ha Eain).
    - intros iv Hiv. unfold Kx. right. exact Hiv. }
  set (g' := reset_of g1 i').
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [cbn [fst]; rewrite (own_reset dblocks iblocks g1 i i' Hz1 Hib);
            split; [exact Henv6| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I)) Fr2) Fr3)|].
    split; [apply keeps_nil|].
    split; [| exact (glA_eca _ _ _ _ _ _ Henv6)].
    unfold rd_pos, rd_res, rd_after. cbn [fst snd].
    split; [|split].
    2: { exact Hpos1. }
    2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz1| intros E; discriminate E]. }
    split; [rewrite gzw_wz; reflexivity|].
    split; [left; reflexivity|]. split; [exact Hm1|].
    split; [|split].
    2: { exact (er_reset g1 i' Her1 Hm1 Hsz1 Hj1). }
    2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok1 g1 eq_refl Hm1)). }
    split; [split; [exact Hfile|]|].
    2: { intros g0 E. injection E as <-. exact (conj (ok_reset g1 i' Hgok Hm1) (conj HA0' HA63)). }
    rewrite Hfile.
    eapply (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame m2 m3 g1 g' nxt inp outp
              start skip ni no (i_tin i') (i_tout i') GZIP eof past rst ao pad0 pad1 p1' p2');
      [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| | reflexivity| exact Hm1| exact Hm1].
    + unfold gz_zstate, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
      rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
    + eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx.
      cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
    + rewrite <- Hfile. apply (glk_hd_toA g'); [exact Hm1| exact L16|].
      replace (g_junk g') with 0 by (unfold g', reset_of; cbn [set_direct set_junk g_junk]; rewrite Hj1; reflexivity).
      exact GH3.
    + rewrite <- Hfile. change (s_ain (g_strm g')) with (s_ain (g_strm g1)). rewrite Eain.
      eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
      rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
    + exact (fields_reset addr g1 i' inp outp nxt start skip ni no how eof past rst ao Hfields Hm1).
    + right. split; reflexivity.
    + unfold z_allocs, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz1. exact Hib.
  - cbn [ms_mem]. split; [| split; [exact MI3| exact STK6]].
    apply (ART_of_munch RT AF Σ4 m2 m3 _ lo ART2 ltac:(rewrite SP4, SPa; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA2| lia].
Qed.

(** The direct / junk test, at its entry: the three arms. *)
Lemma glA_tst : forall (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 ra' : word) (jf : list byte)
    (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                            x2 x3 x4 x5 (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6)
                         F (wz GLK_TST) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_look gops gfuel g1) s glA_Q cf.
Proof using All.
  intros Σa PMa g1 s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 ra' jf cf Hfd Hms HA
         FR Henv
         HART Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (Her1 g1 eq_refl Hm1) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok &
                                     Hob & Hjk & Hbuf).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold GZ_OFF_STRM in Hzs.
  pose proof (glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead) as GH.
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σa PMa _ cf HA) as HAp. fold mo0 in HAp.
  destruct Hjk as [Ej|Ej].
  - destruct (Z.eq_dec (g_direct g1) (-1)) as [Ed|Ed].
    + destruct (Hz1 Hsz1) as [i Ei].
      apply (glA_model_reset g1 i s glA_Q cf Hsz1 Ed Ej Ei).
      rewrite Ed, Ej in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
      { intros ms <-. eapply (glk_tst_reset RT AF);
          [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs | exact MI ]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
      clear HA1x.
      eapply glA_rst; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                       exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Ed|
                       exact Ej| exact Ei| exact Hfc| exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
    + apply (gk_model_nz gops gret_mret gbind_mbind gfuel nstep Hnobs); [exact Hsz1| exact Ed| rewrite Ej; lia|].
      rewrite Ej in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
      { intros ms <-. eapply (glk_tst_avail RT AF);
          [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs
          | destruct Edir as [E|[E|E]]; [exfalso; exact (Ed E)| left; exact E| right; exact E] | exact MI ]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
      clear HA1x.
      eapply glA_avail; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                         exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc|
                         exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
  - apply (gk_model_avail2 gops gret_mret gbind_mbind gfuel nstep Hnobs); [exact Hsz1| exact Ej| exact Eain|].
    rewrite Ej in GH.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (glk_tst_avail2 RT AF);
        [ exact HA0 | exact HA8 | exact HAh | exact HART | exact INA | exact GH | exact Hzs | exact Edir | exact MI ]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & ->) & HA1).
    clear HA1x.
    eapply glA_avail2; [exact (pin_fdfs_only PMa mo0 Hfd)| exact (pin_mat_stable PMa mo0 Hms)| exact HA1| exact FR| exact Henv|
                        exact HART| exact Hfr| exact Hgf0| exact Hm1| exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc|
                        exact FRSa| exact SPa| exact VSa| exact CRa| exact LVa| exact LKa].
Qed.

(** The buffers exist: the frame push, gz_avail, the return. *)
Lemma glA_nz : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc -> g_size g <> 0 ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  ltac2:(KReplay.run1z_chk (kr_t_PGzlookOkB ()) [] "#32Up%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g008GS10g008jS11g001`S12Q!s%1g002jS13O1O1O1S14O1S15O1S16O1S17O1S18O1S19Q!s%Ig009HQ!t>$2ES1:!t5$!t,$S1;O1Q19O2Q10Q11Q16O1O1g00:4S1<p-0pB1000g00:jS1=g00;_f!sH%=6f2!s/$>Mf4!s/$?[S1>g000JS1?g000dS1@g00@4p,3ptrp,2DSp,2ISp,1gO4S1Ag00AGS1BO3S1CO1S1Dg00AeS1Ep,2RTp,2Σf5Q!su$C7S1Fg00D>S1Gp,2rap,2spp,2gpp,2tpfEfDfCp,2s0p,2s1g00ETS1HQ18p,4addrg00F:!t[;IO1S1JO2S1KfBfAf@f?f>f=f<p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f;f:f9f8f7f6g00GMS1Lp,2mEOSO2f4O5g00H`g00JFS1Mg00JaS1NQ1BQ!tQ%OQ1MQ1Ng00K=S1PQ1Jg001BS1Q!yA-:!s%-!x>&RO1S1SO1S1T!yV%O1S1UO2g00KZS1VQ!sg&!sU&W!s6$!sk+;!sZ,XO2S1YO2S1ZQ!to$L7S1[Q!tN0!s%_:!s%:!sA>!s%%TO1S1\!tw'!s$oS1]p,2loO2S1^!wF$[!s6$g00LSS1_g00M0S1`!yf$2spO2S1a!v04!wH$bO1S1c!s{%dO1S1eO2S1fO2S1g!t$%Q1PQ!sd&!~:$h!wj$MZS1iO2S1j!sL$?Q!|O$O2S1k!sT$hO2Q!|<%l!sm'_g00OR!|=,O2S1mg00PfO2!uE+n!t@%!uE'R=O2S1oQ!t`%!u?$qO2S1rO2S1sO2S1tO2S1uO2S1vO2!t9$OQ1vg00SSS1wg00TgS1xg00V:S1yp,5nstepg00WMS1zp,2Stg00XeS1{g00YE!}'3O3S1|Q1@O2S1}g00ZXg00[l!s_$O1!}Y54gopsp,5gfuel!}h$7S1~p,2sEg00];S20f7O:S21f0!tz%!u'$ZQ1uQ1wQ1xQ!tt,Q!to&Q1}Q!sj&Q20f;O:S22f0!s\'MQ1^Q1t!seK?O:S23f0!s\'MQ1gQ1s!seKCO:S24f0!s\'MQ1jQ1r!seKGO:S25f0!s\'MQ1lQ1q!seKKO:S26f0!s\'MQ1nQ1p!seKOO:S27f0!s\%p,5Hlawsg00^]Q1x!sX$!xA+Cl!#73%p,3envp,5framep,6clientO8!#3v$`5!sa83envO5S2!sL&aP!sL@9!sL%bg!tR@O5S2:!sP%dD!ss:4S2;!sI%e\!uJKO7S2<!s[%g9!s[CO6S2=!sS%hQ!uK@>!sL%ih!sL<!tO+6S2?!sT%kG!sQ&!sK$!sE&3S2@!sE%le!sE9A!sE%nD!sE9B!sE%ob!sE9C!sE$11A!vMB!xi'6S2Dg012_!uPD!sZ,7S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2Q!{JKTO:f0Q28Q2QQ1MQ29Q2P!sbKX!sb%!sY%MQ2:Q2O!sbK\!sb%!sY%MQ2;Q2N!sbK`!sb%!sY%MQ2<Q2M!sbKd!sb%!sY%MQ2=Q2L!sbKh!sb%!sY%MQ2>Q2K!sbKl!sb%!sY%MQ2?Q2J!sbKp!sb%!sY%MQ2@Q2I!sbKt!sb%!sY%MQ2AQ2H!sbKx!sb%!sY%MQ2BQ2G!sbK|!sb%!sY%MQ2CQ2F!sbJp+01A!se%!s\%MQ2DQ2E!seNE!se%DQ2Ep,5HenvEg014?S2R!}jB7cl_livep,9cl_!}K$s!#?l+p,1c!t6$p,2mEg015X!#=k47dblocksp,7i!s0%g016oS2SQ1|p,1gO2S2TO6S2Up!#Ia%tp!#@b$@Q1M!tX'!t8/Q!sQ57S2VQ!#B+%9!s>$Q1HQ18g017QO2O3S2W!#4V$8iS2XQ1{!tx%!#@+$2YQ2Yg003OS2ZQ1{Q1@!s?&[g019JS2\!s9%!#K%'19jS2]!sj+f0O3O1g01:GS2^!s=14g01:d!#CB/2_O3i202pnpB0120S2`Q2UO3S2a!ts%<9S2bQ2[!wH/1cO1Q2_O3S2c!xt$b!tx%g01<RS2dO2S2!wo21c!tc$=1!tL1fO3S2gg01>HS2hg01>bS2iQ2[Q2_O2S2jg01?BS2kQ!s<$!tS3O2S2l!sA$YQ2UO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2s!ziNJ!zi%VQ2s!uZ$WQ2r!seNN!se%!s\%MQ2aQ2q!seNR!se%!s\%MQ2cQ2p!seNV!se%!s\%MQ2gQ2o!seNZ!se%gQ2op,6HcallEg01?Y!}$/2mE!{b'loO5!yE%@nS2t!#<=$!sE$loQ1aO4S2!#F`$nQ!#Je%!s=$2S2!#G^$jQ1lO2S2wO2S2xO2S2y!t|N_!t|%uQ2y!t3&2x!seNc!se$!s\&MQ2vQ2w!seNg!tL%!s\%!uB&!seNk!tL%jQ1lp+01H!#3fBfRO8g01B>S2z!w-'O2p+01A!saDSO8Q2X!|l$[g01CPS2{Q1[Q2^!#3Z$f0O3S2|!#O,&2}!wq$aQ2]!sF/~O2O2i212ivpB0121g01Cj!#6m&4addr!#3I$30O3Q1a!~w%E;Q19!#5`$f0O2S31!tl$g01EW!s0$O1O4!#63'spQ31O3g01G8Q1Pf1g01HRS32Q1dO1S33O2S34g005@S35!tl$aO2S36!#Q{$f1Q1aO3S37eQ37g01I0S38!{j$[g01IWS39Q2jO1S3:Q1PQ39Q2lO1S3;!s1$mO1S3<O2S3=O2S3>g01J7S3?Q2dQ1@Q2hQ39!sp%J\S3@Q2jQ3:Q!tV%3:O2S3AQ2nQ3=g01K>S3BQ2d!s%&!vf$!v0%KdS3CQ39!s%&1Pg01LDS3DQ2lQ3;!sv';O2Q2mQ3<!s7'<O2OBO<S3EfFO4Q3>Q38Q2hQ!#5{%eQ2fO2S3Fp,5fk_ofg01LgS3GO1O2S3Hg01N@S3IO2!#Um%39Q3FO1S3JQ39!s['Q!sV$1S3KO2S3L!sK$I!sh%MQ!v$4Q3@Q3HQ3LQ!ub7Q!u]1Q3DQ3FQ3J!uG'JO2!tE0Q3K!sA'!tL$NOBQ3I!tQ'!sA'!t_'O<p,4HfkEO4S3OQ3MQ38!}?$!#3o$Bp,3crAO2S3PQ1[!s4%!s+$LO2S3QO2S3RQ2hp,3lvA!s+$!s?$SO2S3TQ1MQ3R!uX$9!sH%O1!s1'L!v,%UO2S3Vg01OXS3WQ3RQ3S!s+$Ug01PAS3X!s4$RQ35p-0Q3RO2Q1?!s1%Q3RO3eO3!vp8!t>%!tG0!up&!s7'O2S3Y!tZ%!tc-!sM1!tt&ZO<S3[O6p,3HbNO4S3\Q3V!vI&2h!yB-PgS3]O1!xw12S3^!vp-5cr!sA$]!sA%_!sA'P!{+%R@S3`Q!#`|%2!s%a7!zE%a!#^|33bO!#_=83cO1O2g01R]g01T0O1!yv$!u%/!s5,!uS&d!|O%g01UOS3eQ!s%$g01UnS3f!s|%gO1S3hp,5lv!ur/i!s8,!sr&jO2S3kO2S3l!#]b%[!|g0]!sv%m!{D&n!yz$!va$3d!vd'!#dT$!#dd$3o!se%!tF-1S3pO2S3q!s@0!}h&rO2S3sO2S3tO2S3uO2S3vQ3WQ3^Q3lQ3nQ3u!z/:!tq-Q3m!y_'m!}V7NO<!sz$_Q3k!s+$tQ3X!s/$_!{P'_!{P,_Q3_!{P&WQ3dQ3j!s+$s!sZ$d!s%$!sZ%d!sZ,dQ3d!|+=Q3iQ3q!#3vKhQ3o!uF'o!uF$!vm,Q3p!sA'pO2OB!vp0Q3r!sC'rO2O<O6O6O6p,4HresO4S3wQ3vg01VMS3x!}9+!|6$!}92yQ3x!#9R%z!sG'<O2S3{Q3x!#51$!s]'!#6j'|Q!s{&A!s{3!~]&}!sG$!xp2~!sQ'rO2S40!sI%!#7}/4!st+KO2S42!tP$FO1S43!s?'JO2S44!u&$lO1S45!s?';O2S46!tF0!zR%47!sI'pO2S48!tF0!sI&9!sI'mO2S4:!t,$jO1S4;!s?':O2S4<g01W2S4=Q1J!{t$4O1S4>O2S4?!sO&1J!#:`%BQ4>!s1+1kQ1J!s7$S4@O2S4A!#sY$!s+%S4Bg01WcS4CQ1WQ1XO2S4DQ!#op%WO2S4E!so'XO2!s?'YO2!sf'F!s/'G!sN'!s\$Hg01XKS4Ig01XgS4J!t,%f1O3pB0000i222HapB0122S4KQ4HQ4I!si'YO2S4L!tw+!sI$MQ4=fD!#kI%[Q1BfD!u[,hO2S4N!ui+fF!s9$!tt'!s+%Q!uZ&QQ17O1S4OO2Q!uT+!s4$!uT&VQ1W!s7$S4P!u_,Q!sl'!tw$!uG%4O!uG,!uA%!u>0!se,!u;%f1Q35g01YKS4Rg01Z1!vO'!tY$eS4SO1S4TQ4Qf5Q4SO1Q4F!}|+g003fS4Ug01ZRS4Vg01[>S4Wg01[jS4X!#A{$\SS4Y!}T$eQ3hO1S4ZO2S4[Q!sG$Q!sB&gO2!s1'fO2S4\O3O3g01]<S4]O2g004FS4^Q4VO!#EL$]hS4_!s5$g01^HS4`!st$!s+3g01^fS4aQ1@O1f3g01_DS4bQ1@f3O2S4cO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S4dO4O4f1!sU,g01_bS4e!s5$g01`@S4fg01`dS4g!s;'aOS4hg01anS4iQ4ig01bNS4jg01bnS4kQ!sQ&Q4hQ!sG$Q!sB$cRS4l!u8%d=S4m!s1&`S4n!wE$bO2S4og01eCS4p!s9$QQ3bO1S4qO2S4r!vE$efS4sg01fMS4t!uO$!sd%!us$uQ!s_&eO2S4vO3S4w!uK$g0S4xO7g01gPS4yQ4iO1Q4f!tx7Q!u79Q!u2$Q!u,$Q!t7,!{}$zO3Q4s!s9'!#?g`3cO1!s$KS4{O2S4|O4Q4xO7Q!uO`!u3%]O2S4}!uD$o!s}nBO2S4~g01h2S50!wz'!um+!#?_'5!s'$2O1O2!tL2g01hYS53!tQV~!uE$!x#133O2S54O3S55!t8+!sl?55Q50g01i=S56!uP-WO2S57Q18O3!sn&O7O8!s$%g01i`!sz,jO2S58g01jBf0f2!#4X$k4S59g01kTS5:O2Q1?Q!s6$l4f0f2O2Q5:O3dg01l!}}$1Bf1O3O4S5;i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8Q!#@d'1[Q1Pf1Q!}7$5<Q1_f0!|k$!#O0&f1!#8}$4{!s8&]f!vw$=!#88$f5!#Ee'1BQ1Pf4!w?&>!#8Z$5>Q4P!#9<2!s+2126!s+$7!s+$8f0Q1J!#VZ$Jp+01ip+022p+02:p+02BO7i297__arith!up$9i2:8__sat101!s8$:i2;7!s8$98!s7$;i2<!s7&7!s7$<!s='=!s=&9!s7$=i2>!sq'0!s8$>!sw'?!s>'2!s8$?i2@5cstr!s_%@i2A!s5$!t>%Ai2B!s5$!t<%Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$!tF%Gi2H!s5$!u`%Hi2I!s5$!t|%Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L4HbN!s4%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O7heq_us!z+%O!xU,34!xK%34!xK&e!{=%1@Q1`Q18!#Z0$!sM$O2Q34O3p,3Herp,1g!{z%m?S5?Q1|O1S5@Q2TO2S5Ap,5HmodeO3Q1MQ2{!$+j&1ma!#k>41gO4S5Bg01o3!sW%!tO%5Bg020DO3S5C!s<+g021U!sj;D!$,d$5EQ1DO2O2O2S5F!tP/Q5DQ3!$36%3Q2{Q5E!s?,1Q!s?&!s_%G!tB/2j!t<,g024<!tQ;HO3S5I!tV&J!ut125O!s];K!sX$!tZ'K!tZ,S5LO2S5!#WV$>!sp+6ag028!$:$:5NO1S5O!sz$O1!x>'Pg029DQ!sC%PQ5OO2Q!#T6%AO2S5QO3!#Cd%5R!u/'C!sc'Ag02:W!t>;SO3O2S5TQ!#YO%NQ1BQ5S!#3?%S!#Ds%!#<\%SO1S5UO1S5VO2S5W!w5%X!zS+g02;j!t8;YO2S5Z!vv2=;!sU;[g02>M!xZ%!v{&[g02?^!s94A6!wF,[g02BOO3S5\!y]']!tm$CQ1?g02Cg!$2Y,2S5^g02E:!s:,Q!xu%_g02FJ!sQ/!w$,`!sv$Dg02G]S5a!u'&2ISQ1?Q5^Q!sc$H7!sc,f0O3O3i2P1ipB012!#HZ+5bQ1Mg02IJ!u|;!#q<$X!#8w&!w-&f0O2S5dQ1Nf0Q1QQ3aO1O2S5eO2i2Q1c!t5$Qg02JbS5f!t&%g02L5!t59O2S5g!~O32MG!tc;h!}@-!w>&h!zp%2Q1MQ5\!s+$LQ5C!u`'!s{+NZ!s{;i!sh&!w{%jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5u!tP&FQ5u!#kqL25O:f0!s\'MQ5GQ5t!seN9!se%!s\%MQ5JQ5!#t>M2=!se%!s\%MQ5MQ5!#t>M2!#}O$!s\&MQ5RQ5!#t>M2!#}O$!s\&MQ5TQ5!#t>M2I!se%!s\%MQ5XQ5!#t>M2M!se%!s\%MQ5ZQ5n!seNQ!se%!s\%MQ5]Q5m!seNU!se%!s\%MQ5`Q5!#r@M2Y!se%!s\%MQ5bQ5k!seN]!se%!s\%MQ5cQ5j!seNa!se%cQ5jp,4HgfEg02OnS5v!$4c3!|y+!$&W&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!$&<4p!#t:+1JQ2TOBS5w!tS&Q5w!#5'$QC!tV$!tQ}!tL+@S5xQ1|Q1?Q5@Q2TQ2SQ1|f0O2O3!tZ%RVS5y!tZ3f1O4Q1!$E$$NQ!$LJ%2SmS5zO2!#;?,\!#6[${!#4H$|!#5&&i2R1gpB112RS5}!x#N!#yN$5xQ!#Af'1JQ1JO3S5~g02UG!vV~!vV+p,1gO@S60Q!u2PkO:!ut%f0Q5~Q!se$f0p,1gQ5A!#6{%y!#81961Q5|!sJ%!s1$!tEM30!vQ$!s\$f1Q61Q1!#re+!#AE$1NQ5O!w{-TO1S62O2S6!#DC$64!sZ1P!#M`$5PQ5Q!sG%5!sG+g02VYS66g02W6S67O1g02XO!#B^$68!s`%68Q67!s`%!$Cc$2YaS6:g02[9!uw;;O1S6<!uw$:Q5YO1S6=!te01!vb$NQ1AQ63O2S6>O2S6?!sJ,4>!#B{%[Q5S!#XSB!$QS82!wI&:Q5DO1!s1'BO!vs0g02\L!u=;@!ts%6@Q!{{%!sj'K!su'g02]`!#?R9!sI,_3!t/;A!sL-`!#?m:6B!sL-a^!t=?!uL-c2!su;C!uL&C!uL-!#@E&dE!s\;DQ59!sJ%eXS6EQ6CQ1BO2!x;$!#J$$n010!s#$20000!#BE$6:Q5[!tj1Q5I!{,&I!{,-6O1S6FO2S6G!tb+!uC,f5!t_,!#F8$6H!z\&H!{>&!sX'!s[,gH!s[4!tH&6IQ!t5'!#Kv%Q6;g02h[S6J!#KV$[Q6I!t$$!~d%!t-&D!vG+ioS6KQ1@Q!#EM,k@!wb:2!#L5$!v_$Q6EQ6;Q6JO2S6L!vZ'Q1W!v]1!|0$!#HZ&!},%lQ!t,9!u8'!t]%g!t:0L!v~'!wf4!t/3!#HK0N!#HK%Q5eO!#Zs$QQ!$<:'4_!#f9%2me!yE;MO3S6N!#S2%N!tk&6NO2Q6FO2!y-$i!}Z%!s$ES6OO2S6PO2S6QO2S6RO2S6SO2S6T!#6ZM!#F{$64Q6T!zY$5Q6S!seN!#F{$!s\&MQ69Q6R!seN!#F{$!s\&MQ6<Q6Q!seN!#F{$!s\&MQ6=Q6P!seN!#F{$!s\&MQ6?Q6O!seN!#F{$!s\%5a!y>&!s/~!s/@4_!$jZ&4O1O1S6UO1S6VQ6VQ5aQ!s/;!|Q$o8S6W!$9&&Q1Jg030LS6XQ5OfAQ68Q6;Q5Y!$7i']!{W1Q6MO3O1S6YQ1AQ5Sf@f?Q5Df8f>f7f6Q6AQ6Bf5f=Q6DQ5[g031_!#@n;1gO5S6Zg0333S6[!|V7f3O5S6\f2OH!#CG$!u2/!#CL$34FO2S6]g035]S6^f<Q5If:f;f4f9f1f0O8O4S6_!uu$370S6`!t`>f@f?fA!$kJ$f;!$jj$f5f4O!$W;$38ES6a!#C;>!#Be9!t&+<O!$Z<$39WS6b!sp8!#C~P2mEQ6]!t-$:f9O!$Yq$3:lg03<D!tuP1gO7S6cO1S6d!$>a'!#5b'Q2~!#91$2|!#;|%!$>7$Q6cO3S6eO2S6fO2S6gO2S6h!#4f$i2S2p!sO%SO2i2T2p!#jM$TO2i2U4pad!s6%UO2i2V4pad!#z3$VO2i2W2ao!s4$WO2i2X3rst!s5$XO2i2Y4pa!s6&YO2i2Z3eof!s5$ZO2i2[3how!s5$[O2i2\2t!sq%\O2i2]2t!#Z>$]O2i2^2n!sB%^O2i2_2n!sB%_O2i2`4skip!s6$`O2i2a5star!tE%aO2i2b4out!sG%bO2i2c3in!s5%cO2S6ii2d3nx!sW%d!#3vMMO:fOQ1@Q6iQ!#3m~!#3m>!#3XE!}G0JQ!#3N$B!#3N'Q!#3/IQ6ZQ!~E0_!s+$!}`DB!}`8!z<'!w;$S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!xcN!#X2$!xW~!xWrD!xW~!xW1D!xW~!xWe!wv~!wvpE!wv6A!wvtAf?fE!#<19Q!#<+\A!#<+%6g!#G<&!xe~!xeF!~6NU!~6~!~66!y5[G!y56C!y5tCf?fG!y5uC!y5~!y5Q!xT~!xTgH!xT6Df@!xTrDf@fH!xTuDf@!xT~!xTM!~[NY!~[~!~[,!x|[J!x|6FfB!x|rFfBfJ!x|uFfB!x|~!x|G!xC~!xC^K!xC6GfC!xC%?!xCkGfCfKf?!xCsGfC!xC~!xCE!~9N]!~9~!xk\M!xk6IfE!xk%A!xkkIfEfMfA!xksIfE!xk~!xk?!x2~!x2UN!x26JfF!x2%B!x20>!x2]JfFfNfBf>!x2qJfF!x2~!x2=!}oNa!}ov!xZ[P!xZ6LfH!xZ%D!xZ0@!xZ]LfHfP!#Au$!xZoLfH!xZ~!xZ7!wy~!wyLQ!wy6MfI!wy%E!wy0A!wy:!s|,6]Q6^f=!#i+5!xDEMfIfQfEfAf=!xDoMfIf=!xD~!xD3!}pNe!}pm!xl[S!xl6OfK!xl%G!xl0C!xlJ?!xlXOfKfSfGfCf?!xloOfKf?!xl~!xl,!x3~!x3CT!x36PfL!x3%H!x30D!x3J@!x3%<!x3QPfLfTfH!#7A%!x3lPfLf@!x3~!x3'!}qNi!}qd!x[[V!x[6RfN!x[%J!x[0F!x[JB!x[%>!x[QRfNfVfJfFfBf>!x[mRfNfB!x[~!}`_!wz[W!wz6SfO!wz%K!wz0G!wzJCQ5If;f?!wzQSfOfWfK!#6f%!wzlSfOfCO!$=x$!#~Fq;f9O?Q6f!x{'!x}s!~RNm!~R[!yM[Y!yM6UfQ!yM%M!yM0I!yMJEQ5If=fA!yMQUfQfYfMfIfEfA!yMmUfQfE!yMy=!yM|!xl~!xl1Z!xl6VfR!xl%N!xl0J!xlJFQ5If>fBf4f:!xlMVfRfZfN!#89%!xllVfRfF!xly>f:!xlx!#33L41!#33Q!y<[\!y<6XfT!y<%P!y<0L!y<JHQ5If@fDf4f<!y<MXfTf\fPfLfHfD!y<mXfTfH!y<y@f<!y<r!x[~!x[$]!x[6YfUQ5Df9fQ!x[0M!x[JIQ5IfAfEf4f=!x[MYfUf]fQ!#8a%9!x[kYfUfI!x[yAf=!x[p!~iN5!~iI!y'[_!y'6[fWQ5Df;fS!y'0O!y'JKQ5IfCfGf4f?!y'M[fWf_fSfOfKfGf;!y'k[fWfK!y'yCf?!y'j!xJz`!xJ6\fXQ5Df<fTf8!xJ-P!xJJLQ5IfDfHf4f@!xJM\fXf`fT!#8-%<f8!xJi\fXfL!xJyDf@!xJh!~GN9!~G@!xr[b!xr6^fZQ5Df>fVf:!xr-R!xrJNQ5IfFfJf4fB!xrM^fZfbfVfRfNfJf>f:!xri^fZfN!xryFfB!xrb!x9qc!x96_f[Q5Df?fWf;f7!x9+S!x9JOQ5IfGfKf4fC!x9M_f[fcfW!#7S%?f;f7!x9g_f[fO!x9yGfC!x9`!}}N=!}}7!xa[e!xa6af]Q5DfAfYf=f9!xa+U!xaJQQ5IfIfMf4fE!xaMaf]fefYfUfQ!$${%9!xagaf]fQ!xayIfE!xaZ!x$hf!x$6bf^Q5DfBfZf>f:!x$&6fV!x$JRQ5IfJfNf4fF!x$Mbf^fffZ!#6x%B!#6x%!x$dbf^fR!x$yJfF!x$X!}[NA!}[-!xP[h!xP6df`Q5DfDf\f@f<!xP&8fX!xPJTQ5IfLfPf4fH!xPMdf`fhf\fXfT!$$g'8!xPedf`fT!xPyLfH!xPR!wo_i!wo6efaQ5DfEf]fAf=!wo&9fY!woJUQ5IfMfQf5fI!woMefafif]!#6E%E!#6E&!wocefafU!woyMfI!woP!}9N!$sL%!x?Wk!x?6gfcQ5DfGf_fCf?!x?&;f[!x?JWQ5IfOfSf7fK!x?Mgfcfkf_f[fW!$#e,7!x?cgfcfW!x?yOfK!x?J!w^Vl!w^6hfdQ5DfHf`fDf@!w^&<f\!w^-!$t^84O5!wv>XQ5IfPfTf8fL!wvMhfdflf`!#6&%!$#P'!wvchfdfX!wvyPfL!wvH!}/NI!}/=!xF:n!xF6jffQ5DfJfbfFfB!xF&>f^!xFD6!xF@ZQ5IfRfVf:fN!xFMjfffnfbf^fZ!$#;,:!xFcjfffZ!xFyRfN!xFB!weMo!we6kfgQ5DfKfcfGfC!we&?f_!weD7O5f3!we<[Q5IfSfWf;fO!weMkfgfofc!#6#%!#~~&;!weckfgf[!weySfO!we@!|}NM!|}4!x5:q!x56mfiQ5DfMfefIfE!x5&Afa!x5D9O5f5!x5<]Q5IfUfYf=fQ!x5Mmfifqfefaf]!#}f,=!x5cmfif]!x5yUfQ!x5:!wTDr!wT6nfjQ5DfNfffJfF!wT&Bfb!wTD:O5f6!wT<^Q5IfVfZf>fRf2!wTKnfjfrff!#5L%!#|N&>!wTcnfjf^!wTyVfR!wT8!|[NQ!|['!w|:t!w|6pflQ5DfPfhfLfH!w|&Dfd!w|D<O5f8!w|<`Q5IfXf\f@fTf4!w|Kpflftfhfdf`!#{6,@!w|cpflf`!w|yXfT!w|2!wC;u!wC6qfmQ5DfQfifMfI!wC&Efe!wCD=O5f9!wC<aQ5IfYf]fAfUf5f1!wCIqfmfufi!#4q%!#yv&A!wCcqfmfa!wCyYfU!wC0!|9N!${p$!wn7w!wn6sfoQ5DfSfkfOfK!wn&Gfg!wnD?O5f;!wn<dQ5If\f`fDfXf8f4!wnItfpfxfl!|5&!#s=&D!wnctfpfd!wny\fX!wn2!v'6eQ5If]fafEfYf9f5!v'Iufqfyfm!zu&U!zu'!v'cufqfe!v'y]fY!v'-!zqNY!zq3!vV%gQ5If_fcfGf[f;f7!vVIxftf|fp!y]&X!y]'!vVcxftfh!vVy`f\!vV0!uXCyfuf}fq!y2&!#kb&I!uXcyfufi!uXyaf]!uX+!y-N!$r{$!v'A{fwp+01@fsfo!#J8$!#tO&!v-c|fxfl!v-ydf`!v--!ts_}fyfm!tsyefa!ts&!wyN!$m,$!uF\!x9%{fo!uIyhfd!uI+!t+uife!t+$!vMN!$eb$!tWskfg!tW&MQ6dQ6e!t`N!$\Q$!s\$g03=US6jQ1@Q5IQ1@!#7I4zf0frfvfZfnfNfJO8O4i2e1zpB012efAQ1Bp+02^O6!sb5yQ1BfqfufYfmfMfIO8O4Q2XQ2YQ2`Q1?Q4_Q2YO1S6kf1Q2UO3Q2ZQ2[Q!&vz&Q1JQ1UO4!&uZ$6l!&;e%+03JQ1?Q6kQ4^!sh&m!&j%$6nQ6nQ6jQ6kQ6m!sH$_Q2Yp-0f0Q4Ig03>1S6oi2f1ln10112f!%c1$2!%c;$0i2g1e!uS$gg03>NS6pQ2Uf0O6Q6og03>jQ6lf0O2i2h2H!&8f$hi2i1H!s[$if0O!%St$iQ2YQ6k!uH2!|1&Q!&y?-1O3O1Q!&y:-1O3!uk+q!vP+f1O3S6r!up'UQ2Yf3f2O3!vY%!s=/4f3!s=&g03?IS6s!v/$k!v/+Q6kf0f5f0i2j1p!v$212j12!%U>$g!sw&5f4!sw$!v#$!t8$f4g03?f!{;5!~[71gO6S6tO3Q!tX%!v9%!tX%2Yf0f7f1!tSE6f5!tS%1!tS%2Yf6Q2\!vV+Q1IQ5zO4S6u!v-%2Yf7Q6uO3f0!s5&8!s5$g03A:S6v!tV$uQ2Y!uI&9Q6tO3S6wQ!w=/;O3Q!z:$12h!s+$i!&C,&012j!sa&8!sa$f0Q6wQ6v!w1$t!xmH!t_$!xn1!s9%!xo'xQ6r!tN4012fQ6x!|\,!tL$1i2k2H!#T'$ki2l2H!zJ%lf:f0O!&BF$k!s8$hf9!s8+h!zx/2!s00!sd&0f2!&W7%12l!sf%!sZ%!tW%i2m1x!s1$mf3f2f1f0O4n2002!x>%0102014112m!s7&00Q6k!vX&0!z}%!~<+!uR%2UO1f0Q35!vc$UO2!ta'Q6lg03AXS6yp+04nO1Q1<g03BN!&{z,+05!&5;$FQ!'Oz8p+05@p+05?p+05>p!'P''Q1Kp+05=p+05<p+05;p+05:p+059p+058p+057p!'OaUp+056p+055p+054p+053p+052p+051Q!'On,S6zp+04op+04jO6Q!'RT-g03CcS6{p!uY$!uz%oO1O2Q!s[&O5Q6j!&x''19!sd0Q!s_%2f2O2!v>1f0!v;1Bp+05Ap!vE$!v;3!vR&!vE<!v;Z!vy&!vE6!v;/p+051O5i2n2s!%a;$nf0!&H+$p+030O2S6|p+02o!vX2!ur&1f1!ur3Q6|!us1!un&!ua$!us3!un>!u:$!usZ!un8p+052!us30O5g03E3!uP'AF!#>2&p,5Hnobs!#>76!{}'2f!us3!vY+1O2!xr~!xroQ1FQ5aQ19Q5?Q6UO1!&CG%6}Q6}!s@&19!s/~!s/S!#h_'!wA$fBg03FJS6~g03GZS70!wP-Q1Pp+03D!&V2$7!w[0!'\j$Q1K!sQ+Q!&k}%!&\C-4O1S72!&,w+S7!sp$4!%?-%!'\n'!sk=;!sc/5O2S76!x:2!';q&3HjS77O2S78f5!sw+g03J9Q75Q3oO2Q7!&1N$79!x`4f4!#8~$OOp+05G!s{+JYO2S7!y`$FQ4yQ19O1S7;fAg03L0S7<Q1xO1O7!&++%WQ1xfAQ71g03MJS7=f0!zn,!zHX,2raO>S7>!#W6$2t!t0$!'5}$71!#^Q,fA!#_d'p+01!$=r5p+01bp+01^Q5Dp+01Bp+01Zf}fy!#_s%up+01V!#_vCmO5fi!#_v/fAQ73Q6^p+01R!#HW$1Jp+01Nfqp+01Ffefa!#YJ%g03NcS7?Q4U!#H00_!z+%1eO2!s0$O4Q4^Q2[O1S7@O3!}&$fA!&=P%3P5S7A!#I]&!s=$2z!tX$!xQ%B!#^e&O2O2i2o1jpB012oO2i2p3t6'!s5$pO2i2q3t5!s5%qO2i2r3t4!s5%rO2i2s3t3!s5%sO2i2t2x7!s4$tO2i2u3a7!sC%uO2i2v3a!t#&vO2i2w3a!t#&wO2i2x3a!t#&xO2i2y3a!t#&yO2i2z3a2!s5%zO2i2{3a1!s5%{O2i2|3a0!s5%|O2i2}3t!sS&}O2i2~3t!sS&~O2i303t!sS%30O2i312m!s4%1O2i323ms!s5%!#:_$p+04of0Q1F!#74:2!#742Cp!#79+!#742!#@Y-!#796!#74Y!#A$-!#790!#74+f0O3Q6j!u:83!u:3Dp!u?,!u:3!#<c-!u?7!u:Z!#CA3!u?+!u:,Q1Fg03QGQ1x!#9Q%!#9@~!#9@oQ6~Q!#966G!#96%C!#968!#8\5!#82478f5Q!#7]CJQ!#7P$IQ7;fAQ!#7C:CQ!#6L8C!#6L<i!#6L8ep+01a!#6L%Ep+01]p+01Af|!#6O%xp+01Y!#6OCpO5fl!#6O;U!#6O%Mp+01Qftp+01Ifhfd!#hs&!#6J:G!#6J'GO4Q!#6B0!#5w0p!#5r%p!#5k%p!#5d%p!#5]%p!#5V%p!#5P%p!#5I%p!#5B%p!#5;%p!#54%p!#5,%p!#4~%p!#4w%p!#4p%p!#4i%p!#4b%p!#4[%p!#4U%S7D!s1$2S7Ef0O3i332ms!s9$3g03RV!#EI+Q1J!wk&U!wk05SQ5Dfp!vK%lfh!wX&d!wq$!wXD\O5fXfxf|f`ftfTfPp+04jp,3HA8p+04f!#FE&33!'Ky%A!wd$!wn+A!#OR&!#3zBp!#3w~!#3w:!#d3%5HartEp+04Rf5p+03CQ!'G6&!uQ$!'G9$7FeS7GQ7FQ!'G7$3>Q3Ep+03HO4S7H!s6$!'A|$!'>_$wQ3vQ!'50,3yQ3zQ!'4b,!'4R03}Q3~Q40Q41Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4;Q4<Q4?Q4BQ4DQ4GQ4KQ4MQ4=p+03!'/5$S7!',o%!s9$O2Q!'/X,!u#$!'/[5S7J!'/^%62O2S7K!'/Y+62O!'/Y&63!s\'S7!'1,%S7M!'/Q/62!'/Q2S7N!'/T/63O2S7O!tL+!sI$P!tL&5VO2S7Q!tL,5V!tL+5W!tL,R!s/'S!tL05V!tL5T!tL05WO2S7U!tL1VQ4TQ7Rf4Q4SO1S7WQ7Lf8!s3&X!'0k+!'/P%Q!'/I%!'-S&d!'-;-Q!'-6%!'$7XuQ4sQ!',%/!&gq%2S7YQ4v!&}v'S7Z!'%I'7ZO8Q58Q5;pB212!&w9$!&wN$5!u|$6!s+$7S7[!#5p&[f0Q1_f1!&|6+f1Q1_f2!'-4$7\O2S7]!vD-!&{E%S7^f0p+03O!~O$!|n$O!t?%9i34!&yu&!s8$3!tQ%!&z;$!ti%<!s2-=!sD-:!s+$?!s\%i35!sn'!sh$3!&yx$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Op+04Zp+04bp,4HAlog03Sm!#U#-!'ZW+!#34$O5fLf6p+04oQ!~t%!~a~!~aI7IQ7JQ7KQ7MQ7NQ7PQ7QQ7SQ7TQ!{G'Q!{@$Q!{9+!{64b!#id$2!{'C!'/$]u!'-gG4uQ50Q!'-b$57Q11Q1TO1O3S7_!{g+`!'24,!t_Vg03UKQ1@Q7_O2!ti17`O7!|aC!|U$MQ!&sm&!&_-$Q!&VG$66Q63O!#]p%Nf1!sD&!|]/f0!#;s$25O!'%j$9p!|A^p!|5~!|5035p$1!$iJ$!#3[$i!#?u$Q1=!#`k63f3!#[d'!#I9~!#I9~!#I9'E!#I9%a!#I9~Op+05H!#I9%G!#I9@a!#I99a!#I9<g!#I98cp+01_!#I9%Cp+01[f~fz!#D\%vp+01W!#D\CnO5fj!#I6;S!#I6%Kp+01Ofrp+01Gfffb!#I6BE!#I6'E!#I6~!#I6u!s-$2f!#gG$Un!|+44f4!|+~!|+~!|+7F!|+&b!|+~!|+%I!|+&H!|+Ab!|+:b!|+=h!|+9dp+01`!|+&!s'$\p!$/]$!|/&wp+01X!|/DoO5fk!|/<T!|/&Lp+01Pfsp+01Hfgfc!|/CF!|/+F!|/~!|/~1f0O6!z3$F!s%$MQ7Ef0O1!#9H65!'Bl$!zJ$0O2S7cf2O5!sq&3!$~Q%!sm+D!si76f6O2Q7cf3!s_,!$0~If3!$z,$!t+$!}l~!}l~!}l1I!}l&d!}l~!}l%L!}l&K!}lAd!}l:d!}l=k!}l9gp+01c!}l&Gp+0!|<$1Cf~!}l&zp+01[!}lDrO5fn!}l<W!}l&!tX$S!#;q$Kfjff!}lCI!}l+I!}l~!}lw!|b78f8!|b%5O!'MD%!|+~!|+sC!|+;J!|+&e!|+~!|+%M!|+&L!|+Ae!|+:e!|+=l!|+9hp+01d!|+&Hp+01`p!#:|&!$xK&{p+01!$xNDsO5fo!|/<X!|/&Pp+01T!#;q$Lfkfg!|/CJ!|/+J!|/~!|/~!|/09f9!#:V'1O2S7ff6O5Q21f0Q!|9~!|9sE!|9;L!|9&g!|9~!|9%O!|9&N!|9Ag!|9:g!|9=n!|99jp+01f!|9&Jp!#~~&Fp+01!$|>&}p+01!$|ADuO5fq!|9<Z!|9&Rp+01Vfyp+01Nfmfi!|9CL!|9+L!|9~!|9x!{b~!{bsF!{b;M!{b&h!{b~!{b%P!{b&O!{bAh!{b:h!{b=o!{b9kp+01g!{b&Kp!#V%&Gp+01!%$;&~p+01!%$>DvO5fr!{b<!#nn%1!tD$W!#Bz$Ofnfj!{bCM!{b+M!{b~!{bu!#8s6=f=!#8s'5O2f:O5Q2!#am%f0!|4~!|4nH!|4;O!|4&i!|4~!|4%R!|4&Q!|4Ai!|4:i!|4<21!|49mp+01i!|4&Mp!$%J&Ip!#|T$AQ6!{B$Ap+01!%+@DxO5ft!|7<]!|7&Up+01Yf|p+01Qfpfl!|7CO!|7+O!|7~!|7oQ!{T~!{TjI!{T;P!{T&j!{T~!{T%S!{T&RQ7;fB!{T9BQ7j!{T2B!{T&j!y~/B!{T02!{T9np+01j!{T&Np+01fp!#AP&F!{T,!s'$!%0@DyO5fu!{T1B!{T,^!{T&Vp!$BC$p+01Rfqfm!{TCP!{T+P!{T0B!v5%!$A',B!$A''!{k0!{o~!{oR!#8x6AfA!#8x'9O2f>O5Q23!#8x'!|A~!|AdK!|A;R!|A&k!|A~!|A%U!|A&TQ7;fD!|A9DQ7k!|A2D!|A&k!zk/D!|A04!|A820p+01l!|A&Pp!#T-&Lp+01H!|A,!sE$!%4]D{O5fw!|A1D!|A,`!|A&Xp!#hw'p+01Tfsfo!|DCR!|D+R!|D0D!|D4D!|D+D!|D~!|DX!{a~!{abL!{a;S!{a&l!{a0A!{avV!{a&UQ7;fE!{a9EQ7l!{a2!+b1%7l!z3/E!{a05!{a91p+01m!{a&Qp!+-k%!#A\$I!{a,Ep+01!%8{D|O5fx!{a1E!{a,a!{a&Yp!$Ds'p+01Uftfp!{aCS!{a+S!{a0E!{a4E!{a+E!{a~!{aV!#8w6EfE!#8w'=O2fBO5Q24!#8w~!#8wS!|32N!|3;U!|3&m!|30C!|3vX!|3&WQ7;fG!|39GQ7m!|32G!|3&m!z]/G!|307!|393p+01o!|3&!#T#+Op+01K!|3,Gp!$'I$!|3B~O5fz!|31G!|3,c!|3&[p!#oy'p+01Wfvfr!|3CU!|3+U!|30G!|34G!|3+G!|3~!|3P!{P~!{PYO!{P;V!{P&n!{P0Df@!{PtY!{P&XQ7;fH!{P9HQ7n!{P2H!{P&n!yz/H!{P08!{P94p+020!{P&Tp+0!+q5$Pp+01L!{P,Hp!$&m$!{PAp+01@O5f{!{S1H!{S,d!{S&\p!#oH/Xfwfs!{SCV!{S+V!{S0H!{S4H!{S+H!{S~!{SN!#8X6IfI!#8X'AO2fFO5Q25!#8X~!#8XJ!{}2Q!{};X!{}&o!{}0FfB!{}t[!{}&ZQ7;fJ!{}9JQ7o!{}2!+Ha$Q7o!zL/J!{}0:!{}96!#Sv$!{}%Vp!#Sl&Rp+01N!{},Jp+01j!{}GBO5f}!{}1J!{},f!{}&!s3$!#o4+Zfyfu!{}CX!{}+X!{}0J!{}4J!{}+J!{}~!{}H!{B~!{BPR!{B;Y!{B&p!{B0GfCf?!{Br\!{B&[Q7;fK!{B9KQ7p!{B2K!{B&p!yi/K!{B0;!{B97p+023!{B&Wp+01op!#@u&O!{B,Kp!$1B$!{BECO5f~!{B1K!{B,g!{B&_p!#nl/[fzfv!{BCY!{B+Y!{B0K!{B4K!{B+K!{B~!{BF!#896MfM!#89'EO2fJO5Q26!#89~!#89A!{l2T!{l;[!{l&q!{l0IfEfA!{lr^!{l&]Q7;fM!{l9MQ7q!{l2M!{l&q!z;/M!{l0=!{l99!#S&$!{l%Y!#Rx'Up+01Q!{l,Mp+01m!{lGEO5p+01A!{o1M!{o,i!{o&ap!#nO/]f|fx!{oC[!{o+[!{o0M!{o4M!{o+M!{o~!{o@!{4~!{4GU!{4;\!{4&r!{40JfFfB!{4&>!{4j_!{4&^Q7;fN!{49NQ7r!{42N!{4&r!yX/N!{40>!{49:p+026!{4&Zp!+b\%!#@H$R!{4,Np!$/}$!{4EF!{4%B!{41N!{4,j!{4&bp!#n//^f}fy!{4C\!{4+\!{40N!{44N!{4+N!{4~!{4>!#7u6QfQ!#7u'IO2fNO5Q27!#7u~!#7u8!{^2W!{^;^!{^&s!{^0LfHfD!{^&@!{^ja!{^&`Q7;fP!{^9PQ7s!{^2!,iW$Q7s!z&/P!{^0@!{^9<p+028!{^&\p!#R/%!#k2$T!{^,Pp+020!{^GH!{^%D!{^1P!{^,l!{^&dp!#mL/`p!$V@$!{aC^!{a+^!{a0P!{a4P!{a+P!{a~!{a8!z~~!z~>X!z~;_!z~&t!z~0MfIfE!z~&!'Ir$!z~eb!z~&aQ7;fQ!z~9QQ7t!z~2Q!z~&t!yJ/Q!z~0A!z~9=p+029!z~&]p+02!z=$Yp!%+$$!z~'Qp!$-k$!z~EI!z~%E!z~1Q!z~,m!z~&ep!#li/ap!%1Y$!z~C_!z~+_!z~0Q!z~4Q!z~+Q!z~~!z~6!#7Y6UfU!#7Y'MO2fRO5!$[iJS!+Tr,!{x~!{x7Z!{x;a!{x&u!{x0OfKfG!{x&!&L?$!{xed!{x&cQ7;fS!{x9SQ7u!{x2S!{x&u!zD/S!{x0C!{x9?p+02;!{x&_p!#Qf%!#j<$W!{x,!#km$!{xGK!{x%G!{x1S!{x,o!{x&!sT$!#lV+cp!$\L$!{xCa!{x+a!{x0S!{x4S!{x+S!{x~!{x0!zm~!zm5[!zm;b!zm&v!zm0PfLfH!zm&!&O6$!zmee!zm&dQ7;fT!zm9TQ7v!zm2T!zm&v!y9/T!zm0D!zm9@p+02<!zm&`p+028p!#iV&X!zm,Tp!$,c$!zmEL!zm%H!zm1T!zm+20!zm&hp!#ks/dp!$[5'!zpCb!zp+b!zp0T!zp4T!zp+T!zp~!zp-!#7b6YfY!#7b'QO2fV!#7bLW!#7b~!#7b$!{j2]!{j;d!{j&w!{j0RfNfJ!{j&!&RZ%!{jdg!{j&fQ7;fV!{j9VQ7w!{j2V!{j&w!z6/V!{j0F!{j9Bp+02>!{j&bp!#QE%!#iC$Z!{j,Vp+026!{jGN!{j%J!{j1V!{j,2!{j&jp!#k`/fp!$Zf'!{jCd!{j+d!{j0V!{j4V!{j+V!{j~!{j$!z_~!z_+^!z_;e!z_&x!z_0!'fU$!z_%!&dU&!z_ch!z_&gQ7;fW!z_9WQ7x!z_2W!z_&x!y'/W!z_0G!z_9Cp+02?!z_&cp+02;p!#h`&[!z_,Wp!$+@$!z_EO!z_%K!z_1W!z_,3!z_&kp!#j}/!sc$!$Yc$!z_Ce!z_+e!z_0W!z_4W!z_+W!z_~12x!#7C6]f]!#7C'UO2fZ!#7CL[!#7C{!{Y2`!{Y;g!{Y&y!{Y0UfQfM!{Y&I!&rK'!{Yaj!{Y&iQ7;fY!{Y9YQ7y!{Y2Y!{Y&y!y}/Y!{Y0I!{Y9Ep+02A!{Y&ep!#Py%!#OM$]!{Y,Yp+029!{YGQ!{Y%M!{Y1Y!{Y,5!{Y&mp!#jj/ip!$Y0'!{YCg!{Y+g!{Y0Y!{Y4Y!{Y+Y!{Y{!zN~a!zN;h!zN&z!zN0VfRfN!zN&!&j@'!zNbk!zN&jQ7;fZ!zN9ZQ7z!zN2Z!zN&z!xr/Z!zN0J!zN9Fp+02B!zN&fp+02>p!%q0+!zN+Zp!$&r$!zNER!zN%N!zN1Z!zN,6!zN&np!#j+/jp!$X&'!zNCh!zN+h!zN0Z!zN4Z!zN+Z!zNy!#6y6afa!#6y'YO2f^!#6yL_!#6yr!{H2c!{H;j!{H&{!{H0XfTfP!{H&L!'xV0!{H\m!{H&lQ7;f\!{H9\Q7{!{H2\!{H&{!yl/\!{H0L!{H9Hp+02D!{H&hp!#P&%!%>k&!{H+\p+02<!{HGT!{H%P!{H1\!{H,8!{H%20p!#in/lp!$W1'!{HCj!{H+j!{H0\!{H4\!{H+\!{Hs!z=ud!z=;k!z=&|!z=0YfUfQ!z=&M!#>1,!z=_n!z=&mQ7;f]!z=9]Q7|!z=2!-\x$Q7|!xa/]!z=0M!z=9Ip+02E!z=&ip+02Ap!%qC+!z=+]p!$%I$!z=EU!z=%Q!z=1]!z=,9!z=&1p!#i,/mp!$Ue'!z=Ck!z=+k!z=0]!z=4]!z=+]!z=q!#6W6ef!,Z{&Ff]O2fb!#6WLc!#6Wi!{72f!{7;m!{7&}!{70[fWfS!{7&O!&}M+!{7_60!{7&oQ7;f_!{79_Q7}!{72_!{7&}!y[/_!{70O!{79Kp+02G!{7&kp!#O,%!zZ%c!{7,_p+02?!{7GW!{7%S!{71_!{7,;!{7&3p!#hD/op!$Ti'!{7Cm!{7+m!{70_!{74_!{7+_!{7k!z+lg!z+;n!z+&~!z+0\fXfT!z+&P!#=V/!z+]1!z+%60Q7;f`!z+9`Q7~!z+2`!z+&~!xP/`!z+0P!z+9Lp+02H!z+&lp+02!#=^'1d!z+,`p!$#r$!z+EX!z+%T!z+1`!z+,<!z+&4p!#g[-!$mq$Pp+01L!z+Cn!z++n!z+0`!z+4`!z++`!z+i!#656ifi!#65'aO2ff!#65Lg!#65`!z~2i!z~:40!z~%80!z~0^fZfV!z~&R!'&n+f:!z~^3!z~&2Q7;fb!z~9bQ80!z~2b!z~%80!yJ/b!z~0R!z~9Np+02J!z~&np!#N0%!%@:&!z~+bp+02B!z~GZ!z~%V!z~1b!z~,>!z~&6p!#fo-!#N$$!$RF$!z~B40!z~'40!z~0b!z~4b!z~+b!z~c!yscj!ys;1!ys&!&IH0_f[fW!ys&S!#<{0!ys\4!ys&3Q7;fc!ys9cQ81!ys2c!ys&!&F^/c!ys0S!ys9!sB$K!ys&op+02Gp!%>K+!ys+cp!#}m$!ysE[!ys%W!ys1c!ys,?!ys&7p!#f'-!$jv$Sp+01O!ysC1!ys+1!ys0c!ys4c!ys+c!ysa!#5k6mfm!#5k'eO2fj!#5kLk!#5kW!zm2l!zm;3!zm&2!zm0af]fY!zm&!'$@'!#L}$!zm\6!zm&5Q7;fe!zm9eQ82!zm2e!zm&2!y9/e!zm0U!zm9Qp+02M!zm%!#Kd$Ip!%=++!zm+ep+02E!zmG]!zm%Y!zm1e!zm,!&p5&9p!#e?-!#M'$!$Ox$!zmC3!zm+3!zm0e!zm4e!zm+e!zm[!ybZm!yb;!-/#%8!&J-/!'@-$!yb&V!#<H0!yb96!ybE7!yb&6Q7;ff!yb9fQ83!yb2f!yb&3!x-/f!yb0V!yb9Rp+02N!yb&2p+02Jp!%;:+!yb+fp!#{e$!ybE^!yb%Z!yb1f!yb,B!yb&:p!#dS-26p!$NN'!ybC4!yb+4!yb0f!yb4f!yb+f!ybY!#5I561fq!#5I'iO2fn!#5ILo!#5IN!z\2o!z\;6!z\&4!z\0df`f\!z\&!'3&'!#L$$!z\98!z\E9!z\&8Q7;fh!z\9hQ84!z\2h!z\&4!y$/h!z\0X!z\9Tp+02P!z\&4p!#L6&!%9U%!z\+hp+02H!z\G`!z\%\!z\1h!z\,D!z\&<p!#cg-!#L-$!$ML$!z\C6!z\+6!z\0h!z\4h!z\+h!z\S!yQQp!yQ;7!yQ&5!yQ0efaf]!yQ&Y!#;m0!yQ99!yQ85!yQ/:!yQ&9Q7;fi!yQ9iQ85!yQ2i!yQ&5!wu/i!yQ0Y!yQ9Up+02Q!yQ&5p+02Mp!%7E+!yQ+ip!#yZ$!yQEa!yQ%]!yQ1i!yQ,E!yQ&=p!#b{-29p!$Kw'!yQC7!yQ+7!yQ0i!yQ4i!yQ+i!yQQ!#5#65fu!#5#'mO2fr!#5#Ls!#5#E!zK2r!zK;9!zK&6!zK0gfcf_!zK&!';@'!$so%!zK8;!zK87!zK/<!zK&;Q7;fk!zK9kQ86!zK2k!zK&6!xo/k!zK0[!zK9Wp+02S!zK&7p!#K9&!%5]%!zK+kp+02K!zKGc!zK%_!zK1k!zK,G!zK&?p!#b7-!#K1$!$JJ$!zKC9!zK+9!zK0k!zK4k!zK+k!zKK!y@Hs!y@;:!y@&7!y@0hfdf`!y@&\!#;:0!y@9<!y@88f4!y@,=!y@&<Q7;fl!y@9lQ87!y@2l!y@&7!wd/l!y@0\!y@9Xp+02T!y@&8p+02Pp!%3M+!y@+lp!#wO$!y@Ed!y@%`!y@1l!y@,H!y@&@p!#aK-2<p!$Hu'!y@C:!y@+:!y@0l!y@4l!y@+l!y@I!#4]69fy!#4]'qO2fv!#4]Lw!#4]<!z:2u!z:;<!z:&8!z:0jfffb!z:&^!+3Z'!$pI$!z:8>!z:8:f6!z:,?!z:&>Q7;fn!z:9nQ88!z:2n!z:&8!x^/n!z:0^!z:9Zp+02V!z:&:p!#J<&!%1b%!z:+np+02N!z:Gf!z:%b!z:1n!z:,J!z:&!s'$!#`_'!#J4$^p+01Z!z:C<!z:+<!z:0n!z:4n!z:+n!z:C!y/?v!y/;=!y/&9!y/0kfgfc!y/&_!#:_0!y/9?!y/8;f7f3!y/'@!y/&?Q7;fo!y/9oQ89!y/2o!y/&9!wS/o!y/0_!y/9[p+02W!y/&;p+02!s=$!%/O%!y/+op!#uD$!y/Eg!y/%c!y/1o!y/,K!y/&Cp!#_s-2?p!$Em'!y/C=!y/+=!y/0o!y/4o!y/+o!y/A!#4;6=f}!#4;'uO2fz!#4;L{!#4;3!z%2x!z%;?!z%&:!z%0mfife!z%&a!+6K'!$lu$!z%8A!z%8!+F?$!z%&B!z%&AQ7;fq!z%9qQ8:!z%2q!z%&:!xM/q!z%0a!z%9]p+02Y!z%&=p!#I?&!%,d%!z%'!#^4$Q!z%Gi!z%%e!z%1q!z%,M!z%&Ep!#_/-!#I7$!$D=$!z%C?!z%+?!z%0q!z%4q!z%+q!z%;!xv6y!xv;!-iH%8;!xv0nfjff!xv&b!#:+0!xv9B!xv8!+G5$2!xv%C!xv&BQ7;fr!xv9rQ8;!xv2r!xv&;!wB/r!xv0b!xv9!wa$Z!xv&>p+02Vp!%'N+!xv+2p!#s9$!xvEj!xv%f!xv1r!xv,N!xv&Fp!#^C-2Bp!$Be'!xvC@!xv+@!xv0r!xv4r!xv+r!xv9!#3q6!zP$B!#3t'yO2f~!#3tKp+01@!#3w,!yv/{!yv;B!yv&<!yv0pflfh!yv&d!+9&'!$h|$!yv8D!yv8!+H[&!yv$E!yv&DQ7;ft!yv9tQ8<!yv2t!yv&<!xB/t!yv0d!yv9`p+02\!yv&@p!#HH&!%%f%!yv+4p+02T!yvGl!yv%h!yv1t!yv,P!yv&Hp!#]]-!#H@$!$A;$!yvCB!yv+B!yv0t!yv4t!yv+t!yv3!xe,|!xe;C!xe&=!xe0qfmfi!xe&e!#9W0!xe9E!xe8!+IQ&!xe$F!xe&EQ7;fu!xe9uQ8=Q7=f1p!'@bf!yT/u!yT&=!wx/u!yT0e!yT9ap+02]!yT&Ap+02Yp!%$<+!yT+5p!#q{$!yTEm!yT%!'@n1u!yT,Q!yT&Ip!#]`-2!%m]$p+01a!yTCC!yT+C!yT0u!yT4u!yT+u!yR3!#4D4!tP$F!#4D'}!t1$1C!#4GOD!#A@-!sm$~!zZ;!&mk$!zW0sfofk!zW&g!+<;'!$eo$!zW8G!zW8!+Ki&!zW$!&mh%6GQ7;fw!zW06vQ1!&@i:4!&fT%8>!tp0tfpfl!tp&h!#620!tp9H!tp8!+Hc&!tp$!&fT%6HQ7;fx!tp,!&_S%!yW%y!te&!';T%8?Q7=f!|9$!|WfS8@!|Z,y!|Z&?!z~/y!|Z0!':m82e!|_$!|Z&Ep!#D2&!|d$=!|Z,9p!#fj$!|ZD21!|Z%m!|Z1y!|Z,!':y%!|U%Qp!}_'Ip!$_u&e!|ZC!';&'4!';&0y!|Z4y!|Z+y!|X/S8A!|]9!tS$JO2S8BQ7fp+01G!|YPHO:S8C!|\%!s+%i363ms1pB0136!v-,xQ8>Q7=f4p!#6Urx!xy&>!wE/x!xy0!&mO82dp+02!&mO%2!s'$\p!%#&+!xy+8p!#s8$!xyE0!xy%!'@t1x!xy,!&m[%!#<~$!#_P+!%kU$p+01!'@}B4!&md'4!&md0x!xy4x!xy+x!#6U2MQ8@Q8A!y#18B!#5c$!#3r:H!#5a4vfrfn!#3o%j!+A9'!$dO$!#3o7J!#3o7!+P4&Op+06K!#3o%JQ7;fz!#5a,2!z\'!z-'!+-a&f{!tp&!&jL$Q7=f7!y|t!/a4$!t7&!&bW$!xR/|!z-0!&`c82h!z3$!z-&Hp!#DE&!#DB$!z-,<p!#f-$!z-E4!z-$20!z-1|!z-,!&`l%!z%%Tp!{3'Lp!$]-&h!z-C!&`u'4!&`u0|!z-4|!z-+|!z+3!va%}!va/K!va4}!va0m!va9ip+02e!va&Ip!#AR&!$pm%!va+=p+02]!vaG5!va%1!va1}!va,Y!va&Qp!#Us/!%\7$p+01!&[EB4K!va+K!va0}!va4}!va+}O!#A<?!tL$N!#A<&!}h;L!}h5zfvfr!}h&n!}j1!}h9N!}h8!+LR&!}h$!&a$%6NQ7;f~!}h3K!#9FOL!#By,!yL$p+01@!yO/M!yO3p+01!&Om/30!yR9lp+02h!yR&Lp!#8O&!$gO%!yR+@p+02`!yRG8!yR%4!yR0!t]%!yU+\!yU&!}3$!#OZ+!}G$!$,-$!yUCN!yU+N!yU/!t6$!yX3!s;'!y[$!s3%!}?0!tp+!&Jh/3!&S>82mp+02!&S>%!#@L$ep!$ca+!vO+Ap!#_F$!vOE9!vO%5!vO4!&Jq+2!&SG%!|y%!#LU+!%MI$!}'$!vOC!&SP'4O!vO3B!vO7B!vO/B!},?Qp+01R!},CP!},5~fzfv!},&r!}/1!},9R!},8!#rA%!},%!&Pg%6RQ7;p+01C!}03O!}0PP!#ZL-!w^'!&Gd/33!y=9op+02k!y=&Op+02!x[$!$ag%!y=+Cp+02c!y=G;!y=%7!y=4!&?2+2!&Gm%!|a%!#C=+!%Bw$p+020!y=C!&Gs'4R!y=3E!y=7E!y=/E!|d8F!tn,!&@z%!{$%!#K$+!{<$!#9h%!tnB!&A$'4S!tn3F!tn7F!tn/F!{'=Up+01V!{'CT!{'4!yz$f~fz!{-&v!{01!{-9V!{-8!#gE%!{-%W!{-&V!{-&G!{-3S!{-PT!{-7!&3y+2!&<N%!#sk$_p!zW'!%8{$p+023!w_C!&4#'4V!w_3I!w_7I!w_/I!yM,!t-;W!t-+W!t-3J!t-7J!t-/J!xe;Yp+01Z!xeCX!xe8!%;%$f~!xh&z!xj1!xh9Z!xh8!#m1%!xh%!&1}%6Z!xh&K!xh3W!xhPX!xh-!vz;!&#h'4Y!vz3L!vz7M!vz/M!x$+!sJ0N!sJ/N!wD9]p+01^!wDC\!wD8K!wI,!wG&~!wI1!wG9^!wG8!#N]%!wG%!%u-%6^!wG&O!wG3[!wGP\!wG/!vA0P!vA/Q!vA9`p+01a!vAC_!vA8Np!&ch+!vA$p+01Bf}fyfu!+TG&!vD9a!vD8!#h;%!vD%!%gl%6a!vD&R!vD3^O5g03W!uI+!'\@/+01S!zJ9`!zJ$S8D!s3$!zM,lo!'i',6?f6f2g03X]Q!sP&Q7@Q2_Q2!$SL%1!/LH'!s|$!%]V$S8Ef0O2Q1Nf0!s<$O2!/l>$f!sS%!sa$f1O2S8F!'Wj$1iO2O2S8GQ2{g03Z5f1O1!s2%[PQ2_f1O2!s5%\eQ2ff1O2g03^<!s2&!#5,%!'jx,4b!'jx$8HeQ8H!'ju157!00q%!'jr~!'jrE55!/sQ,!s6$!'jo357!/sL6!'_oO!s%+4UQ4VQ4W!/q=0eQ4ZO1S8IO2S8J!sB1hO2Q!/qN$Q4]O2!sh<8IO1S8KO2!s?'[!s]1!/q{&O3!'iU2!/q0/2!s624Q4c!/q6&!/rJ4!sK,bQ1@f4O2S8LO4f4!/r:,!s2-!'j\D!'bWW!'jm$oQ4vO3S8MQ4sQ7Y!'beG7YQ50!/m[+!/m]b!/l+'r!/pz$8M!/n\gm!uV'!/qy&!/pZh}!'f-1!sr_~Q!/p?+:Q52O1S8N!/p,3!xMYu!x?U|!/oL3!'pPH!s+$8i374__x4pB0137Q!}v/!#6g$7\!'fy'f!#CT%[Q!/n8$!$g^$!#3W%Pf4!/n8,!/n-'7!#?'$1[f5f6!sn%6!sI$O!/my>!'q`1!/n#$pB1137f0Q1Jp+05>!&;G%fLp+06\p+06ep+06mp+075O!/lU$!'hX~!'hXiQ8GeO3i382Hx!wL$8!w`$mg03_Z!#;B,O3O8O<g03a!0R^,p+01SO3g03bBS8O!0V]2+01TQ2U!#?;/!%v~%8PO2S8Q!#?<$!t-$7Q2sp+05g!0Iz0!sk'p,2spQ!sX/p+05FQ6vQ1@Q8P!yI+!w\%0!y-$f0Q1aO!$0I&e!#;y/a!#;y%ReQ8R!#;y26!#;y~!#;yM4!#;y14!#;y46!#;yi!'}$>cO4S8S!'|~_7Yg03b]S8T!#4k+!'|}%8U!#5oI!'}?,!#55\!#82$7YQ54O3S8V!#5CG8VQ4sQ!tw+!#5C$!#5=L!#5+,?Q1@f1f2O3Q7!/l_$[f2Q1Pf!$z4&W!x^%8Wf4!#4U5!/{D5ap+05=!{]%Kp+06hO!#3<$!#4+~!#4+j!/xP$8Q!#P7$_O6g03cD!#I;28E!#H#$!#I-$S8X!sG2!#Hl%aO4Q30O3S8Y!#3B,1@g03d]S8ZQ8Yf!/Op&>Q1MQ!#H_'aO2O2O1Q8ZQ30!#9h$!sJ'!#Id'!%o^$S8[!+[i$Nf!u%$d!s`&4IO2f0!sZ+!wU%3!sO%3!t/34O2Q8O!t/3!%`S$S8\!'eo$Nf5!s<$!t/+!#4m/g!#4m%]eQ8]!#4m2<!#4m~!#4mM:!#4m1:!#4m4<!#4mMg03f1S8^p+05?!t%&!/UV&1!/r7$S8_O1S8`!vG+5@Q1PQ3`Q1hg03fRS8a!s<&!tE$!tT&!06x%8b!/SY+g03foS8c!sE'Q35Q4Rg03gVO2S8d!+5a%1hO2eS8!%$;%!uP%8bO2S8fQ1NQ8b!t7'6pg03h<S8gp+05A!t?&heQ8hQ8^Q!0Cy&8i!uJ,4>!/|M1J!uB&4>Q8a!sY'O2Q4@!/xF,8jQ8c!sC%Q!tu+4>O2eO3S8kQ1MQ4AQ1NQ4@!sf&S8lQ6pQ8g!tT,meS8nQ8mf0Q4IQ4Hf8f!{~$i391apB0139S8oQ4HQ7UpB1!s5$pf9!+7O$8qQ7Rf3!s`&=!s`%!s['r!s[$O!s['sf>!s[&tQ7Lf6!s[&C!s[1uQ4HQ4L!s['vfD!s[&wQ4Fp-0Q!#Dh/!#OlE!s%%8KO1O1S8xO1!#O4+!sI$8xO2S8y!#Ov>8y!s/'J!s~-fO1O2!#Os5S8z!#Ov:!s+;bQ1@f8O2f8!#O>+S8{!0Bm/8!s21!#P:/8!si&5O2O4S8|O4!#Q&+!#Pi5!sU'7!sU%}f8Q8L!s}>6!sN%~!0Cz2!#>eC!s=8g03iVS90!#=mUzQ8TQ4~!#=2&6S91!#?0+!#>OA8T!#>O$g03j:S92!sw&!#@1%7O2O3!s3&5UO2S93!0=,+8!#O-`!tJ%!+?@&8NO1O2S94!#AAI!vG:!#AMW!tR%5O2S95!#OgS!u$+O7O6!u+C!+:K]!ts%cO2S96!t@&g03j]!s`7f:O6S9!#Vbb93!yn0!sra!vw$4w!#VLl95!#VLs2Q1:Q51O1S98!0GX5!zIR!v-A6!}j2!t3+!{?ow!#WuTu!{4-!#Ww+!#X#T!#Ww$i3:4__x!sF$3:i3;4__x!sN$3;i3<4__!+f;$3<i3=4__x!s^%=i3>4__!/\[$3>!#:~>8_Q6o!#>7%99!#J}&!#A%'f8O2S9:f6!/mA-!#KI%!$SQ%1[f4!#F#'f8!#@:$!sy&!#@a'f7O2S9;f;O!#mJ$@f9!#BM$9<Q1[f7Q1_f5!#Z--]!tH%!#Y~&:O2S9!#@e%f<!0?/$!u-,?!#G,'f!%#A$f:!t^%:f9!t^0!s+\!#Zj7!s+$:!s+$;!s+$<!s+$=!s+$>f0Q6>Q!#D\$O!#EC%a!#D]%!s6'A!0JZ']!s=$f?fWfYp+045p+072p+07:p+07>p+07Fp+07KO!#MY$!#N[-?i3?2zh!s8$?!s8$!#NO$=!s8-!#Ny,3?!#JX15!+=/$f!0@[$fS!s9$!#JU$ei3@2H!#O4$@i3A2H!+Ow$!#O4$k!s+$l!s+$!0LK$i!t5,!#P0~!#P0M6pO4i3B2_H!{t$Bi3C3Hxq!s3$!-<-$2n20!/uq&12!s/&Q8Z!#ri8c!#z5'c!#P^&9@f1O2e!sy%i3D2!t,&Dg03kAQ8XQ8YO2ef7O6f3f2O>Q8O!1/>$p+05B!s4$aQ2qp+05!sB%cQ2p!#Lo$8O!1,[%!+^&'O4!s$'Q!18Ak!#_P&!#_8/@g03lTQ1x!v#9!&KR'4!&KR&S9AQ30!#SA'Uf8f4g03n0!sd$[Q2{Q2}Q1[!ve%!1%|$pB0121Q2[g03nPS9BQ9@Q2~Q1_Q2|!sJ%3!sJ+!17t'!sq0d!sq&Q9B!tx9!&=#$S9C!s3$!t{&!1'Y+1O3S9D!t@$^!s9,Q9D!#5K+f0!tF,!1+\,!t7+!,6W$S9E!#xd%O2!tj&g!t5+Q9E!0C<$!xA${!#hD%2Q1_!#hi+!t|$!&-z$S9F!sk+h!sF&!#Tq1h!#Tq$9GeQ9G!#Tq2=!#Tq~!#TqM;!#Tq1;!#Tq4=!#b`N!#Tl$!#Sv$Q!#TV-A!#:S'!#6s%A!#TQ0!#S8%9H!#:i,!#TL$A!sZ$!#T0/9HO2Q1NQ9H!#T,+Q!#T$$!0n:%9IeQ9IQ8iQ8jQ8kQ8lQ!#RO,8oQ8pQ!#Q~,8rQ8sQ!#QZ,8uQ8vQ!#Q6C8z!#e#7!#OY98{!#wv/!#OC08~!0kE,8|f8Q8}!#3N%!#N0WQ!#M=J8U!#M='Q!#M82:!1i7$!#M=+1TO2S9J!#M=Lg03ojS9K!#CfT7Y!#J8+72O2S9L!#CqG8U!#w5/S9M!#FcD!#L$c:Q1b!#OI$N!ts'!#KhdJ!#KhmLQ!+if'8U!#}w$9O!#KvmL!#Kvs:Q!#Kn~!#Kn$N!#Kn;!zoV!$$D+t!z~'u!#[q$sQ!w2,9M!#|:-!#K?X!#K7$!#K/$!#K#$!#Jw$!#JoD!#Jc'3Q1PQ9:f7!#6n,2{Q1[f2!+X{$[f3f!0BC'9;f:O2Q!#J,,6!#J,&9=Q9>Q9?!#;{+8Q1_f9!#K2%1_f:!#JX+f:!s=%!#IZ~!#IZ8P!#;/%k!s3/!#IW'!s;$fYfZf?fXp+046p+073p+07;p+07?p+07Gp+07LO!#G-$!#IW/p!#IQL!vD+PQ1_fO!'#i$!#I^%F!vG,!s5$!sC%e!s`$@p!#IN~!#INx!#Cx59Fp+04h!#Ck2!#C0+2f1O4S9PO3S9Q!#C{-Q9PO3Q9QO2O3ei3E3Hxy!{V$Ei3F1!s1%F!|3$m!#JU,12j01012112e1!#Iz%9Q30!#J?$6g040NQ9AQ30O2eO8g041hQ1x!#GN/O4g043?!#IB0!$S/'!#IG&!,bpO!,[164H!si$4H!sj$!$%W$!$%\,V!0RK%!0Xr'44Wg045!0I~9Q1Mg046!0eg9g047b!sA9O2g049!1}k7!0q/&!0ph$p!0S3%8O3f0OHQ!0ZN~!0ZN/!v'&Q2TOBp+05b!$,%4!1N/$Q7@Q8[f:f6g04:WS9R!,`X%!%VB/!#5q$!1^;7f2!sn$!yf$7!$,G$8\O2O2i3G2lo!yd$GO2i3H2!05}$3HO2i3I1O!s3$IQ2UQ9R!t:I!$/'&!t;/!#K8$f!~u&!#p>%G!s-&Hp,2tp!t-$!s}F!$^<$!t$+9C!sv,!#|M$8OQ2V!#zy&Q8[O2p+05!#LA0d!#LA%SeQ9S!#LA29!#LA~!#LAM7!#LA17!#LA49!#LAN!$/{47[Q!,&|%5@!#95&6k!,&|&pB!$&u~!$&uf!#WI':!1r\+!yJ,!|U7O7g04;1!$P3-fp+01gO2!~w%!}N&Xp+06hp+06gp!'i,&Pp!&S<'p!&|8'f{fw!,z6%!%1-%!$O{4fg!$Ox6p,2rafSp+01dg04<U!t[,p+06dO3g04=o!s<1cO3f5fKf3f4f0f1!#4q+!#5#$4Hrokp+06ag04?!#629!$Q7$35Q4_Q2eO1Q2fO2!1G`%1m!s1%6Vg04@!+t/,!y|$,3HbNQ!1Sr'3S!#`i$g04BB!sQ/S9TQ1_!1Ti$!1U'&O2Q9TO2S9Uf0Q3R!si$PQ3QQ3SQ9U!#XM'!s:+!}e/n!}e&VeQ9V!}e3C!}e~!}eOA!}e2A!}e5C!}ea!#F{'!$:b2!$:Ra!#Pw$!#n?,!#StF!$M:%!#JC,8U!#JC&!#n]+!$93X[f2!$4K$[!,9%%_f2f3O2O!s=$!#Gp:f0!1[y-Q9TfMO!t<%!,/P~!,/PjB!#g[$J4Hcr!#p_$Ji3K4Hcr0!s4$K!#gj<!v^$i!sF?212i!}t6!1bi%j!{o&2S9W!s7-LO2S9XO2S9Y!}i%!}L2j!}L&ZeQ9Zg04CYQ9Y!#J3$Q3:!1R\09!s<2!1So$9\O2!1V189WQ9[!1V1J!1fS%!1aI$!1_m0YOBQ9XQ9\!srX!1`:0ZOBO<Q38!u~$UQ3[f1O4!s0$!#4?0@!#4?~!#4?M>!#4?1>!#4?$8f!#4,~!#4,U!#^^$!$GD5!#WJG7Y!#3z%!s7'8U!#`c-!#4,X1f!#xo&P!s2'Pf1f!,<B3!#4,0!yD0!zC-:fK!#47~!#47ji3L4Hlv0!t6$L!u$&Oi3M4Hlv!#4A$M!#4U$!#3qBg04D!0]l'!-$~%_Q2UO4Ofi3N3F!1BE$3Ni3O4Hgf!s4%Oi3P4KEEP!s4$Pi3Q5Henv!sC%Qi3R4ART!s4%Ri3S3HA!tc%Si3T3MI!s3%Ti3U3WM!s3%U!tw21!#622i3V3MU!sS%V!sSEW3ZP!sS%W!sSEX3G!-&[$3X!sS'11!sS;Y4STK!sT%Y!t%+!sT<Z3FR!sS%Z!sSC!#E{$!,Ar'!tX2!#9;3i3[2jf!t%$[!t%2!sR$12m!t%,B012p!sLHq!sLHr!sLHs!sLCi3\3x!,m5$3\!syHu!sLHv!sLHw!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!x=E]2m!{T%]!sRC!sF'1!#AZ9!sl$6!sl?212gi3^4HA!-4?$3^i3_2c!tN%_OCi3`3HAppB213`!s+%i3a3mo!#65$ai3b3INA!s3$bi3c3Hzs!s3$ci3d4Hrng!sp$di3e5Hdisj!s5$e!ta+!u/:i3f2Hz!sR$f!u57!sR1g4Hmem!sT$g!sTEh7Hfield!,ff$h!sWC!sL$c!s}Ei5Hhead!sU$!#3~C!s+$S!ymHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH!#7HH!#5YH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLA3Bi3j3Ok!$@m$j!sS7!s/%!sy%i3k3Ok!$AP$k!sSEl3Ok!$s+$l!sSEm3Ok3!sS$m!sSEn3Ok!#dV$n!sSEo3Ok!#5I$o!sS?!-Cg&3Bi3p4Hgok!s4$!#>R+!#DN739i3q3H!sS&qi3r4Hrel!s4$r!su%!sg2!#@d3!tcA3Oi3s4Hgf!s4%s!tq't4Hm!tD&t!uzEu3Hz!uz%u!sSEv3Hz!y5%v!sSEw4Her!u`%w!sTEx4Hfdn!sT$x!sTEy5Hwant!sU$y!sUEz5Hsiz!#sU$z!sUE{3Hhv!sS${!sSE|4H!0~'%3|!sTE}4Eai!u]%}!sTE~4Edi!va%~!sTD404E!1#N%40!yQB9i414ESP1pB2141i423ESP!s3$2i433!1f7%43i445Hsse!s5%4i452MI!s2$5i463_!-M[$46i473_!#J#$47!|#?!ty%83_H!s3$48!uNCp!|91!ut<93ST!sy%9!usA2ii4:4HbdE!sT$:i4;4Hcf!s4%;!u2E<4Hcl!sT%<!sTE=6Hlive!sV%=!u=E>4Htp!sT%>!sTE?6HenvE!un%?!unE@3Lc!y8%@i4A5Lc!xH$014A!u@EB6Labov!|T$4B!sVEC5Lmo!1-L$4C!sUED6Ltrans!sV$D!sVEE5Lrefl!sU$E!sUEF4Lloc!sT$F!sTEG4Lpo!v8%G!sTEH5Lpush!sU$H!w{EI4Low!~b$4I!sTEJ5Lperm!sU$J!sUEK5Ls!xC'K!sUEL4Lstk!sT$L!sTEM3Lm!}G$4M!z&EN3LRT!sS$Ni4O3LOW!s3$O!vnEP5USP16!sU$P!sUEQ4USPH!sT$Q!u:ER4LO9!t&%R!sTES3LOS!sS$!#I,'!#VS;4T3HA!xt%T!t$EU3HA!s3$4U!vjEV2HA!sR$Vi4W3Hnz!s3$Wi4X3Hf!{<%Xi4Y3H!-45$4Yi4Z3Hfd!s3$Zi4[2cf!s2$[i4\3PM!sY%\i4]2!se&]i4^1F!s1$^i4_2t!vA%_i4`2t5!s2$`i4a2t4!s2$ai4b2t3!s2$bi4c2a7!s2$ci4d2a!sb%di4e2a!sb%ei4f2a!sb%fi4g2a!sb%gi4h2a!#9;$hi4i2a!#9:$ii4j2t!s>%ji4k2t!s>%ki4l2t!vV%lo").
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0: what the handle is at the entry                                 *)
(* ------------------------------------------------------------------------- *)

Section Z.
Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells bsegs mE A (hd 0 inp outp).
Hypothesis Hzs : rw_cells bsegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr bsegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells bsegs mE (A + 184) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hsz0 : g_size g = 0.
(** The two mallocs and inflateInit2_'s on top of gz_avail's budget. *)
Hypothesis HbZ : 2 * 134217728 + mcost GIA_STATE_SIZE + crA <= crL /\ (3 + lvA <= lvL)%nat.

Lemma glA_zparts : s_ain (g_strm g) = 0 /\ 0 < g_want g < 2 ^ 30 /\ s_z (g_strm g) = ZNone /\ g_want g <= 32256
                   /\ gz_ok g.
Proof using Hsz0 Her Hmode HgfE mE sE iblocks dblocks i_tout i_tin d_tout d_tin zri zrd addr St.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _].
  exact (conj Eain (conj Hwant (conj (Hz0 Hsz0) (conj (glA_want g Hgok) Hgok)))).
Qed.

Lemma glA_owned_len : (length (owned (Some g)) <= 3)%nat.
Proof using HbZ Hsz0 Hmsg Her Hmode HgfE HfkE HbN lvL lvA crL crA Σ mE sE Hres lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr St.
  destruct glA_zparts as (_ & _ & Ez & _).
  unfold GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hsz0, Ez.
  destruct (g_msg g) as [[p bs]|]; cbn; lia.
Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma glA_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                             (fp_of addr (gz_owned dblocks iblocks g)).
Proof using HbZ Hdisj HfkE HenvE HbN lvL lvA crL crA Σ mE sE c tp sp Hheap Hres lv_of cr_of fk_of RT cl_frames cl_live env Cl St.
  pose proof Hdisj as H. change (gz_fp addr dblocks iblocks g)
    with ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)) in H.
  cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof HenvE as (HenvE0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged. *)
Definition glA_pm (m : mem) : Prop :=
  u8arr bsegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma glA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr bsegs m (addr p) bs -> u8arr bsegs m' (addr p) bs) ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> P m m' (fst iv) (snd iv - fst iv)) ->
  glA_pm m -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros P m m' T HP [Hp Hm]. split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)).
    + apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1) (in_owned_path dblocks iblocks g))) as H.
      cbn [fst snd] in H. replace (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) - addr (fst (g_path g)))
        with (zlen (snd (g_path g)) + 1) in H by lia. exact H.
    + exact Hp.
  - intros p bs E. apply (T p (zlen bs + 1)).
    + apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E))) as H.
      cbn [fst snd] in H. replace (addr p + (zlen bs + 1) - addr p) with (zlen bs + 1) in H by lia. exact H.
    + exact (Hm p bs E).
Qed.

Lemma glA_pm_munch : forall m m' W, glA_pm m -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (glA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma glA_pm_keeps : forall m m' K, glA_pm m -> keeps bsegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros m m' K H HK HKi.
  apply (glA_pm_gen (fun _ _ a n => In (a, a + n) K) m m'); [| | exact H].
  - intros p n bs _ En Hin Hu. exact (u8arr_keeps K m m' (addr p) n bs HK Hin ltac:(lia) Hu).
  - intros [x y] Hiv. cbn [fst snd]. replace (x + (y - x)) with y by lia. exact (HKi _ Hiv).
Qed.

Lemma glA_pm_pres : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp' d n m m', glA_pm m ->
  rt_pres_ex live frames sp' d n m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
     forall x, fst iv <= x < snd iv -> aclient live frames sp' x /\ ~ (d <= x < d + n)) ->
  glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros live frames sp' d n m m' H HP HX.
  apply (glA_pm_gen (fun _ _ a k => forall x, a <= x < a + k -> aclient live frames sp' x /\ ~ (d <= x < d + n)) m m');
    [| | exact H].
  - intros p k bs _ Ek HXk Hu. apply (gk_pres_u8 live frames sp' d n m m' (addr p) bs HP); [| exact Hu].
    intros x Hx. apply HXk. lia.
  - intros [x y] Hiv z Hz. cbn [fst snd] in Hz. apply (HX _ Hiv). cbn [fst snd]. lia.
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition glA_O1 (pi : ptr) : list (ptr * Z) := (pi, g_want g) :: owned (Some g).
Definition glA_O2 (pi po : ptr) : list (ptr * Z) := (po, g_want g * 2) :: glA_O1 pi.

Lemma glA_in_O1 : forall pi iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (glA_O1 pi)).
Proof using. intros pi iv H. unfold glA_O1, fp_of in *. cbn [map In]. right. exact H. Qed.
Lemma glA_in_O2 : forall pi po iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (glA_O2 pi po)).
Proof using. intros pi po iv H. unfold glA_O2. unfold fp_of at 1. cbn [map In]. right. apply glA_in_O1. exact H. Qed.
Lemma glA_self_owned : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g))).
Proof using. exact (in_gzfp_self addr dblocks iblocks g). Qed.
Lemma glA_gzo_owned : forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv (fp_of addr (owned (Some g))).
Proof using. intros iv H. exact (in_gzfp_owned addr dblocks iblocks g iv H). Qed.

(** gz_avail on the handle gz_look built, from inflateInit2_'s return. *)
Lemma glA_z3 : forall (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (i : IS)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 : word) (p1' p2' : list byte)
    (jf : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GLK_II) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GLK_II) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (glA_O2 pi po ++ iblocks i) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells bsegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells bsegs m (A + 136) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + 136) i -> i_tin i = 0 -> i_tout i = 0 ->
  glA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po ++ iblocks i)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po ++ iblocks i)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + mcost GIA_STATE_SIZE) <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 3)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (glA_O2 pi po ++ iblocks i) ->
  implMA (gz_look gops gfuel (set_z (ZInf i) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi)
                                                           (map (fun b => bv_unsigned b) bso)))) s glA_Q cf.
Proof using All.
  intros Σ3 PMb mob pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 p1' p2'
         jf cf
         Hfd Hms Hli Hlo HA FR Henv HART Hfr Hrd GH ZS Hz Hti Hto PM Bi Bo Hd Hr Hfc FRS3 SP3 VS3 CR3 LV3 LK3.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  set (g1 := set_z (ZInf i) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
  assert (Hli' : zlen (map (fun b => bv_unsigned b) bsi) = g_want g) by (unfold zlen; rewrite length_map; exact Hli).
  assert (Hlo' : zlen (map (fun b => bv_unsigned b) bso) = g_want g * 2) by (unfold zlen; rewrite length_map; exact Hlo).
  pose proof (gk_perm_g1 dblocks iblocks g pi po _ _ i Hsz0 Ezn ltac:(lia) Hli' Hlo') as P1.
  fold g1 in P1.
  assert (Henv1 : envA Σ3 c s m (owned (Some g1)) (wz (usp + -112)) tp lo).
  { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv0)|]. split; [exact Htp|].
    split; [exact (gk_forall_perm _ _ _ P1 Hlive)| split; [exact Hcl| split; [exact Hcf| rewrite <- (Permutation_length P1); exact Hbd]]]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (gk_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (gk_forall_perm _ _ _ P2 Hr).
  assert (Hrel1 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g1).
  { exact (gk_gen_rel_g1 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks g pi po bsi bso i m A nxt inp outp start
             skip ni no how eof past rst ao pad0 pad1 p1' p2' Hsz0 Hmode Hhave Hfields Hli Hlo GH ZS Hz Hti Hto
             (proj1 PM) (proj2 PM) ltac:(destruct Bi as [Hb Hw]; split; [rewrite <- Hli; exact Hw| exact Hb])
             ltac:(destruct Bo as [Hb Hw]; split; [rewrite <- Hlo; exact Hw| exact Hb]) Hd1 Hr1). }
  assert (Hgf1 : gzh s m A (Some g1)).
  { split; [split; [exact (f_equal addr (eq_sym (gk_g1_self g pi po _ _ i)))| exact Hrel1]|]. intros g' E. injection E as <-.
    idtac.
    exact (conj (gk_gen_ok_g1 g pi po _ _ i Hgok Hsz0 Hmode Hwant Hli' Hlo') (conj HA0' HA63)). }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    unfold glA_O2, glA_O1. apply in_or_app. left. right. right. left. reflexivity. }
  (* inflateInit2_ returned Z_OK: back to the avail check, to gz_avail(state) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. exact (glk_wz5 A (usp + -112) (wz GLK_II) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                           x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc m (Lmi _ _ _ _ _ _ _ Henv0)). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & -> & HA1).
  clear HA1x.
  pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1). rewrite glA_mc_state in Hcr1, CR3.
  eapply glA_tst; [exact (pin_fdfs_only PMb mob Hfd)| exact (pin_mat_stable PMb mob Hms)| exact HA1| exact FR|
                     exact Henv1| exact HART| exact Hfr| exact Hgf1| unfold g1; rewrite gk_g1_mode; exact Hmode|
                     exact (gk_gen_er_g1 g pi po _ _ i (gk_bytes_range bso) Her Hmode Hhave)| | | | exact Hfc|
                     exact FRS3| exact SP3| exact VS3| lia| lia| exact (live_keep_perm_r _ _ _ _ _ _ P1 LK3)].
  - intros g' E _. injection E as <-. unfold g1. rewrite gk_g1_fd. exact Hrd.
  - unfold g1. rewrite gk_g1_size. lia.
  - exact (gk_same_pos_g1 g pi po _ _ i).
Qed.

Lemma glA_z2 : forall (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 : word) (zm zst : word) (zr : list byte)
    (jf : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_II) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz (A + 136)) (wz 31) (wz GLK_ZVER) (wz 112) a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                                      x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz INFLATEINIT2_A) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells bsegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells bsegs m (A + 136) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr] ->
  glA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (glA_O2 pi po) ->
  implMA (gi_init2 gops) s
    (fun ri s5 c5 =>
       match ri with
       | inl is =>
           implMA (gz_look gops gfuel (set_z (ZInf is) (gk_gb g pi po (map (fun b => bv_unsigned b) bsi)
                                                                     (map (fun b => bv_unsigned b) bso)))) s5 glA_Q c5
       | inr _ => False
       end) cf.
Proof using All.
  intros Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 x11 zm zst zr
         jf cf Hfd Hms Hli Hlo HA FR Henv HART Hfr Hrd GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1).
  rewrite glA_mc_state in Hcr1.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof glA_owned_out as Hout.
  (* at inflateInit2_(strm, 31, ZLIB_VERSION, 112)'s entry ([glk_wz3] ends there on the both image) *)
  pose proof HA as HA1.
  (* inflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + 136) :: fp_of addr ((po, g_want g * 2) :: (pi, g_want g) :: gz_owned dblocks iblocks g)).
  assert (Dpo : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { unfold glA_O2, glA_O1 in Hd. unfold fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ (glA_in_O1 pi _ glA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { unfold glA_O2, glA_O1 in Hd. unfold fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [_ [Hd2 _]]. rewrite Forall_forall in Hd2. pose proof (Hd2 _ glA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (HKx : disj_all [(A + 136, A + 136 + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    unfold fp_of at 1. cbn [map].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    eapply Forall_impl; [|exact Hout]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  assert (HOS : owned_in addr (glA_O2 pi po) [(A + 136, A + 136 + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (glA_in_O2 pi po _ glA_self_owned)|]. cbn [fst snd]. unfold ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (glA_O2 pi po) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (glA_in_O2 pi po _ glA_self_owned)|]. cbn [fst snd]. unfold GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      unfold glA_O2, glA_O1. unfold fp_of in Hxy |- *. cbn [map In fst snd] in Hxy |- *.
      destruct Hxy as [E|[E|Hxy]]; [left; exact E| right; left; exact E| right; right].
      apply (glA_gzo_owned (x, y)). exact Hxy. }
  pose proof (INIT2A (glA_O2 pi po) (A + 136) 0 0 ti no ao to p1 p2 zm zst zr Kx HKx HOS ltac:(lia)
                ltac:(clear - HA8; Z.div_mod_to_equations; lia)
                ltac:(unfold glA_O2, glA_O1; cbn [length]; pose proof glA_owned_len; lia)) as IC.
  assert (ZP1 : rw_cells bsegs m (A + 136)
                  (zs_head 0 0 ti no ao to p1 p2 ++ [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])).
  { apply gk_rw_cells_app; [exact ZS|]. rewrite zs_head_size. unfold ZSTREAM_PUB.
    replace (A + 136 + Z.of_nat (Z.to_nat 48)) with (A + 184) by lia. exact ZQ. }
  unfold call_contract_A in IC.
  eapply implMA_mono.
  { eapply IC.
  - exact Henv.
  - cbv beta. split; [exact ZP1|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity| exact (HKO _)].
  - constructor.
  - rewrite ESP1. lia.
  - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
  - exact Hfc.
  - exact (pin_fdfs_only PMb mob Hfd).
  - exact (pin_mat_stable PMb mob Hms).
  - exact HART.
  - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP2; exact LOW|]. split; [lia|].
    split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
  - rewrite ESP1, (rt_ceil_vsh RT Σ Σ2 VS2). lia.
  - rewrite FRS2. lia.
  - rewrite glA_mc_state. lia.
  - lia.
  - exact HA1. }
  - intros ri s' cf' (Σ3 & HC & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3).
    destruct (ASTA_unpack RT Σ3 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as (i & -> & Ee0 & Hti & Hto & (p1' & p2' & ZS2) & Hz2 & Hdi & Hri & Hxi).
    cbv iota.
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
    rewrite ret_pc_even in HC' by (unfold GLK_II; lia).
    rewrite gzw_wz in Ee0. unfold Z_OK in Ee0. subst e0.
    (* what the caller knew, across inflateInit2_ *)
    assert (FR2 : rw_cells bsegs m2 (usp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
    assert (GH2 : rw_cells bsegs m2 A (hd (g_want g) (addr pi) (addr po))).
    { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
    assert (PM2 : glA_pm m2).
    { apply (glA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
      unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
    assert (Bi2 : u8arr bsegs m2 (addr pi) bsi).
    { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g) bsi Hk2); [| lia| exact Bi].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
    assert (Bo2 : u8arr bsegs m2 (addr po) bso).
    { apply (u8arr_keeps Kx m m2 (addr po) (g_want g * 2) bso Hk2); [| lia| exact Bo].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
    pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
    eapply (glA_z3 Σ3 (fun _ => True) (cfg_model cf') pi po bsi bso i s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ3 _ _ cf' HC')
      | exact FR2 | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)
      | exact (rd_frame c s s' m m2 _ [] (g_fd g) Hfr2 Hrd) | exact GH2 | exact ZS2 | exact Hz2 | exact Hti
      | exact Hto | exact PM2 | exact Bi2 | exact Bo2 | | | exact Hfc2 | rewrite FRS3; exact FRS2
      | rewrite SP3; exact SP2 | rewrite VS3; exact VS2 | rewrite glA_mc_state in CR3 |- *; lia | lia | exact (live_keep_trans _ _ _ _ _ _ _ LK2 LK3) ].
    + unfold fp_of. rewrite map_app. apply gk_disj_app; [exact Hd| exact Hdi| exact Hxi].
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [exact Hr| exact Hri].
Qed.

(** Both blocks allocated: the model learns their bytes, gz_look sets up the stream and clears zalloc / zfree /
    opaque (inline on the both image), then [glA_z2] at inflateInit2_'s entry. *)
Lemma glA_z1 : forall (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x7 x10 : word) (jf : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_M2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 40)) (wz (A + 48)) x4 (wz (A + 44))
                                      (wz SHB) x7 (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) x10
                                      (wz ((A + 44) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GLK_M2) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -112) (glk_frame jf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells bsegs m A (hd 0 (addr pi) outp) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz] ->
  glA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (glA_O2 pi po) ->
  glA_zcont g (Some pi) (Some po) s glA_Q cf.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "#5@Vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g04Efp,2RTO1g00:4S10p-0pB1000Q10p,3ptr!s+%g01]hS11g008GS12g008jS13g001`S14Q!s%$g002jS15O1O1S16O1S17O1S18O1S19O1S1:Q1:p,2StQ12Q13Q!s`'Q!sO%;O1S1<O1S1=O1S1>O1S1?g01m?Q19O1!ti%S1@g009HQ!tM$2ES1A!sh$!tE&BO1Q1?O2!t0'<O1!s8$!s%U:g00:jS1Cg00;_fL!vE$=6fM!s/$0JS1Dg000dS1Eg01IWS1Fg01>bS1GQ19fJO2O1S1Hg02:W!vk'2DSp,2ISp,1gO4S1IO3Q1DQ1EQ1Hg01R@S1JQ1Ig001BS1K!uO/LO2S1MO3g00AeS1N!x%$fQg03CcS1OfPfOO2Q!tb$C7S1Pg03FJS1Qg03GZS1Rg00ETS1SQ1>g04G7O2S1TQ!s6&0K=S1Ug00M0S1VQ1>p,2spO2S1Wg01HR!wp-4Q1A!s%$!tf&XO1S1Y!s2%ZO1S1[O1S1\O2S1]O2S1^p,2gpp,2tpfFfEfD!tB%p,4addrg00F:!v<;_O1S1`O2S1a!s[%Q1UQ1`Q!v7&!t[+7O1!s$+2S1bO2S1c!t50fMO1O2fCfBfAf@f?f>f=!sy=B!st/dO2S1e!sS=4!v'/fO1S1gO1S1h!sf'iO2S1jf8!sh:A!t=$S1k!t@,lO2S1m!wa'3HjS1nO2S1of7!sk+g03J9S1pQ1d!ss$!tQ,qO2Q1nO2O2S1r!tC-pQ1iQ!sD0sf6!sF1l!sF1tf<f;f:f9OOfHQ1TfGg01gPS1uQ1?O1S1vfIg03L0S1wg00TgS1xO1O7O2f4O5g02o8S1yQ1xfJQ1]g03MJS1zf6p,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s!sI$7p,2s8p,2s9p,3s10!s+$1p,2raO>O4g014?S1{p,2St!yY+Cl!xa&p,3envp,7cl_livep,9cl_frames!|J%Sp,1cfLfKg04HMS1|!|R'^!zl$p,2loO@g03a1S1}!sZ%TfLO3p,5!sn$p,1cp,2sEfNp,2mEfM!|E$g004FS1~g00XeS20!~=$EO2S21O1S22O7p,6rd_eoffOg02;j!{g:23O2Q!v`%OQ1`g030LS24g026ag0284!s^;5O1S26p,3nxtg02XOQ!s9%7g02[9!s\;8Q23!}M+19jS2!sQ&Q11Q1EO1g02me!sd9O3O1S2:g00AGS2;Q1I!}0'TO1p,4outpg021U!tK;<p,3howp,5startp,3eofp,4pastg02_3!s_;=g02`G!sD;>p,3rstp,4skipg02dE!sQ;?g02=;!sD;@g031_!sD5!z&&1gO5S2Ag033!tx8!u@$d0O5S2B!s2%1OHO4!xL&PQ1bg035]S2Cp,2niQ2;p,2tip,2nop,2aop,2top,2p1p,2p2O8!sc+Q!#5l9kO1S2D!#4y&S2!z@$Fg003fS2Gg04J2S2Hg04KES2Ig01UOS2JQ!s%~!s%~!s%%g01UnS2K!ug%LO1S2MO1S2NO1S2O!s<%P!#8''!s$+S2Q!s95R!sN5!s$ap,2jzO2Q1~Q2HO1O3O4g04LXS2SfRO1g04N=S2TQ1xf!yn'fXO1fVO4Q!s=%T!s=2g03:lS2Ug01CjS2V!z7'!sK$Q1|fZfYO2O3O1g018iS2WQ21Q21g00JFS2Xg00JaS2YQ2;Q29!#4U$f0O3S2ZO2Q2Yg01:GS2[!s@/\g00KZS2]Q1L!#9p&!s%%XO1S2^O1S2_O1S2`O1S2aO2S2bO2O2i202ivpB0120S2cQ!t|6[fZ!t|$3g00>MfUO1Q1DQ11Q20Q1Eg01<RS2dO2S2e!uH$=1S2!#F@$f`O2Q!s2&p,2ΣO2S2g!#B:&g00ORS2h!sQ%aO2Q!s2&!sQ+i!sQ&:g04@nS2j!sQ%bO2Q!s2&!sQ&!tj$L7S2kg00LSS2lg04BBS2m!sL/Q1J!v<'4!s%a=!y_7S2n!s=7O1S2oO1O2S2pO2Q!ta&fcO2O2g01>HS2qQ1G!xn$1:dS2r!sG%d!sG&?BS2s!sG%Q!sB&!v?+tO2S2uQ2LO2S2vO2g04OM!x/12t!s\'fe!sv$5X!#5_47dblocksp,7i!s0%g016oS2wg00Y!#7A3O3S2xp,1gO2O6S2yQ1|fbfaO2O6g00H`Q2XQ!z}%1`O2S2z!s7&!#5g42_!vC,{O2S2|Q!{%/2DO1S2}O1S2~O2S30O2S31!st$k!x6g!s%%A!s%:!sA>AQ2`!x[9!s$aS32!#@n$2S33!u^%!s6$Q2lQ1W!ui$[O1S34O2S35O2S36!v+'U!sG';O1S37O2g00MZS38O2S39Q2X!}+,2S3:Q1WQ37O2Q2;O3S3;!sm&2lQ2ig00PfS3<O!t[,=!t2%!s6$g00R=O2Q!tO%>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2!t$$zQ3Dg04PjS3Ep,1gQ2w!yl%feO2!s3,dO2fag00];S3FfKO6f0!sb%Q2XQ31Q3CQ!sf3i!sf/hO2feQ3FfO!sa$!sX%2XQ33Q3B!sa4m!sa/lO2fiQ3FfS!sa%!sX$2XQ36Q3A!sa4q!sa/pO2fmQ3FfW!sa%!sX$2XQ39Q3@!sa4u!sa/tO2fqQ3Ff[!sa%!sX$2XQ3;Q3?!sa4y!sa/xO2fuQ3Ff_!sa%!sX$2XQ3=Q3>!sa4}!sa/|O2fyQ3Ffc!sa%=Q3>g04RJ!y=-22j!~P,g024<!#3>41gO4S3GO3!y\&H!xZ$!~[+IO2!~U$I!~3-4Q2^O1S3IO1S3JO2S3KO2O2S3L!tJ%g02Cg!#3q,2g02E:!s7,Q3GO3g02FJ!sK/O3S3M!{p'I!~yB!}q:2S3Ng02RV!u^;OO2S3PO2S3QO2S3R!{A%3HQ3R!w53p+01C!w8-p+01BO2f~Q3Ffh!w;%!s^$2XQ3LQ3Q!sg7G!sg2FO2!s~$Q3Ffl!sj%!sa$2XQ3MQ3P!sj7K!sj2J!sj%GQ3Ffp!sj%!sa$2XQ3NQ3O!sj7O!sj2N!sj%KQ3Fft!sj%NQ3Op,5Hlawsg00^]Q1x!#OgA!#Nj&6clientO8Q2Xg00`5!sa83envO5S3S!sL%aP!sL@T!sL%bg!tR@O5S3U!sP%dD!ss:4S3V!sI%e\!uJKO7S3W!s[%g9!s[CO6S3X!sS%hQ!uK@Y!sL%ih!sL<!tO+6S3Z!sT%kG!sQ&!sK$!sE&3S3[!sE%le!sE9\!sE%nD!sE9]!sE%ob!sE9^!sE$11A!vMB!xi'6S3_g012_!uPD!sZ,7S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3l!{O7T!{O2S!{O%PQ3Ffy!{O%SQ3l!|;$TQ3k!sj7X!sj2W!sj%TQ3Ff}!sj%!sa$2XQ3UQ3j!sj7\!sj2[!sj%XQ3Fp+01B!sm%!sd$2XQ3VQ3i!sm7`!sm2_!sm%\!sm&F!sm%!sd$2XQ3WQ3h!sm7d!sm2c!sm%`!sm&J!sm%!sd$2XQ3XQ3g!sm7h!sm2g!sm%d!sm&N!sm%!sd$2XQ3YQ3f!sm7l!sm2k!sm%h!sm&R!sm%!sd$2XQ3ZQ3e!sm620!sm2o!sm%l!sm&V!sm%!sd$2XQ3[Q3d!sm74!sm123!sm$20!sm&Z!sm%!sd$2XQ3\Q3c!sm78!sm27!sm%4!sm&^!sm%!sd$2XQ3]Q3b!sm7<!sm2;!sm%8!sm&b!sm%!sd$2XQ3^Q3a!sm7@!sm2?!sm%<!sm&f!sm%!sd$2XQ3_Q3`!sm7D!sm2C!sm%@!sm&j!sm%_Q3`!s|$Q!#ai\p+02Jp,1c!t5$p+02BQ1|p+02Gp+02F!#as3Q2X!s{'!s[%D!s`$!s[&H!s`$O2S3m!s^17Q!#AU%?!s;$!#g1&17Q!#?h$nQ2XQ2WQ2!#q\%!#b=$3oQ3og003OS3p!#OM$9JS3q!#Tm$!#Nf'!#`c'Ef0O3O1S3rQ2[!s;0S3sO4S3!#O8'p+02LO2O3i212pnpB0121Q3mO3!#7#$<9S3uQ21!vY/1cO1!sf/KO2S3v!sX$Q3uQ2!v|2!sU%f!sU/O3Q!#Qh&Q3vO2Q!#QU&!t53O2S3wQ1GQ3oQ3mO2!s$/!yG7I!yG2H!yG%E!yG&oO6f0!w}1F!sF%!w}%J!sj'!wz5!w`+!wR$Q!wM$Q!vf1OO2S3xO3!vc&!sy%K!s~$O2S3y!v@,!vm@NO2S3z!vmLN!vm2z!vm%!vU,y!vU2!uCIPO2!u@2L!xZ+{!u@?3x!u1LO!u12x!u13{!x^CM!x^2L!x^%I!x^%23!#3#$!udESO2S3|!ug2O!wT+}!x%JRO2S3~!uvLR!uv2~!uv3}!x#3!u;@T!wy4P!w+&S40!wy@|!u%LS!u%2|!u%240!wwAQ!ww2P!ww%M!ww&7!ww$!u\@VO2S41!u_2R!t&&!u\?41!u\LV!u\141!u\2!tC%S!x2'!|j1!y;CWO2S42!tZLW!tZ22!tZ8!wc+!wB>U!wB2T!wB%Q!wB&;!|;%!u5CYO!u2MZ!u21!sl-ZO!u>9W!wE'!vp2!t7B[!t7<[!t7:X!vz'!vM<Y!vM2X!vM%U!vM&?!vM+!tjB]!tj<^!tj:[!v@+!sG$1W!#jC$G8Q1Uf0Q1\O2S43g005@S44Q1EQ1!yk$5!#Yo$f0Q1WO3S46eQ46g01I0S47!tP8aO2O2S48!tS6^!u2&S49O2S4:O2S4;O2Q2kQ1FQ48O1S4<Q1UQ1FQ3wO1S4=!s?$:O1S4>O2S4?O2S4@g01J7S4AQ2dQ1E!tT$FQ2kg01J\S4BQ48Q4<Q!u=%4<O2Q4;Q4?g01K>S4CQ2d!s%&1E!s%%g01KdS4DQ1F!s%'Ug01LDS4EQ3wQ4=!ss'=O2S4FQ4:Q4>!s:'>O2OBO<f2O4Q4@Q!v5:b!v5%GQ2v!uh,GO1S4H!uh&2uO1S4IQ1LO2S4JO2S4KQ!u[4Q4BQ4GQ4H!tM'HO2Q2vQ4JQ!uQ7Q!uL1Q4EQ2uQ4I!sd'IO2Q2LQ1L!s7&1LO2OBS4LO<p+01mO4Q4K!uJ$!#fN'UQ2pg01R]g01T0O1O2S4Mp,3crAO2!s-$!u7$NQ2qQ2sQ2Mp,3lvAO2S4O!s1$!sE$P!}?%4N!s}'qQ1F!sP&!sy$Q!s6'L!s6%RO2S4Sg01OXS4TQ4NQ4P!s+$Rg01PAS4U!s4$NQ44p-0Q4NO2Q1D!s1%Q4NO3eO3!vm:OQ4Q!v\LMQ1q!vK'qO2S4V!u+%!u5-!sE'!uF0WOB!uE%!uN-!sO1!u_&XO<O6p,3HbZO4S4YQ4S!yk&!#FQ%eQ2gO2S4Zp,5fk_ofg01LgS4[!sf%\g01N@S4]!y~&!ys$4ZO1S4^!t9$!s[%Q!sV$1S4_O2S4`!sK$]!sh%a!vF:\Q4`!vFK4ZQ4^!y|'^O2!tE0Q4_!sA'!tL$bOBQ4]!tQ'!v4+!t_&O<p,4HfkEO4S4cQ4a!zN'!#m2$;!z:'Q2k!s1%!zC'O2S4dQ2q!wM%!z:,e!z:&d!}>%!w}+!wN1fO2S4gQ4TQ4dQ4e!s+$fQ4U!s/$d!y}'d!y},dQ4d!y}=!y<6W!y#6!xl,NO4S4hQ4g!ue'q!x^-PgS4iO1!x;12S4j!v4-5cr!sA$i!sA%k!}z,4M!sD2!s5,!sn&l!}t-5lv!sn/m!s8,!sS&nO2S4oO2S4p!vx%!vu&!tj'i!z#%q!x\&r!wC$!t]$4l!~]1!t9/1S4sO2S4t!s@0!zs&uO2S4vO2S4wO2S4xO2S4y!wr$jQ4pQ4rQ4x!wM:!td-Q4!~%'4q!za7bO<!sz$kQ4o!s+$w!xn$k!s%$!xn%k!xn,kQ4k!xn&TQ4lQ4n!s+$v!sZ$l!s%$!sZ%l!sZ,lQ4l!#4I>mQ4t!#4IQV!ve0Q4s!uY'sO2OB!vh0Q4u!sC'uO2O<O6O6O6p,4HresO4S4zQ4yg01VMS4{!zb+!yu$!|;2|Q4{!#>&/ep+02d!}:%}!s[-Q4}O1O2!sU&19p+02cO2S4~!sK0~!sK'!~o$!s>,!#4P$50Q!t^&A!t^3!#6l$51!sG$!yK152!sQ&!yT$53!sI%!#5c/54!sI'_O2S55!tP$ZO1S56!s?'^O2S57!u60jO2S58!tv/58!u[-!#>G/30!v2$59!sU09!sU'3wO1S5:!t;'=O2S5;!uB0!|%%5<!sI'sO2S5=!uB0!sI&>!sI'qO2S5?Q4{!#?J$5@!s?'IO2S5Ag01W2S5B!$%=&7O1S5CO2S5D!tq'`O!vZ'5C!s1+3:Q1`!s7$S5EO2S5F!$MK$!$MQ%5Gg01WcS5HQ1LQ2~O2S5I!#w'&LO2S5J!so&2~O2!s?&30O2!sf'K!s/'L!tU'!s\$Mg01XKS5Ng01XgS5O!t,%f!#O#$000i222HapB0122S5PQ5MQ5N!u&'0O2S5Q!tw+!sI$RQ5BfH!$#_%kQ2;fH!u[,7O2S5S!ui+fJ!s9$!tt'!$Qx%!uZ%1KQ1=O1S5TO2Q!uT+!s4$!$5N%]Q1L!s7$S5U!u_,V!sl'!tw$!uG%5T!uG,!uA%!u>0!se,!u;%!tP&3JO2S5W!tK,3J!vy,K!t@,X!s/'Y!tC03J!tC3S5Z!v^1KO2S5[!v^1\f1Q44g01YKS5]g01Z1!wu'!v#$eS5^O1S5_Q5Xf4Q5^O1Q5Vf8!s0$S5`Q5K!#5-+2Gg01ZRS5ag01[>S5bg01[jS5c!#Hx$\SS5!#5~$NO2S5eQ!s?$Q!s:&!y8$f!s4'!t{$g!$84$1]<S5h!$;Y$5aO1O3Q11!s0$g01^HS5i!sm$!s+3g01^fS5jQ1EO1f3g01_DS5kQ1Ef3O2S5lO4f3Q!sF&!s2%!sc%!sX'Q!sS%!~S$mO4O4f1!sU,g01_bS5n!$Fp%1`@S5og01`dS5p!s;'aOS5qg01anS5rQ5rg01bNS5sg01bnS5tQ!sQ&Q5qQ!sG$Q!sB$cRS5u!u8%d=S5v!s1&`S5w!w1$YO2S5xg01eCS5y!s9$KQ2nO1S5zO2S5{!vT$efS5|g01fMS5}!uO$!sd%5O2S5~Q!s_%34O2S60!$?L$1g0S61O7Q1uQ5rO1Q5o!tp7Q!u/9Q!u&$Q!t}$Q!t/,7O2S62O3Q5|Q!t{+!$&+=!s%D2o!$&K5!s$:S63O2S64O4Q!uOe!uF%2O2S65!uD$x!s}m2;O2S66g01h2S67!wr'hO2!t22g01hYS68!t7U66!u'$!we11\O2O3S69!t5'!siA9Q67g01i=S6:!u3,1LO2S6;Q1>O3!sn&O7O8!s$%g01i`!sz,sO2S6<g01jBf0f2!#4+$k4S6=g01kTS6>O2Q1DQ!s6$l4f0f2O2Q6>O3dg01l`!vK%f1O3O4S6?i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#b&$8Q!#5,+kQ1Uf1Q5zO2Q2lf0!|C$!#Na&f1!#9t$63!s8%32f3!#7_&f5!#G{'2;Q1Uf4!#ZM$6@!sH%6@Q5U!#:02!s+2126!s+$7!s+$8f0Q1`p,2lofQp+01np+027p+02?p+02GO7i297__arith!uj$9i2:8__sat103!s8$:i2;!s8'0!s8$;i2<7!s8$98!s7$<i2=!s7&7!s7$=!s='>!s=&9!s7$>!se'?!sw'1!s8$?i2@!s8'2!s8$@!tI'A!s>'4!s8$Ai2B6cstr1!sN%Bi2C!s6%!sp%Ci2D!s6%!ty%Di2E5cstr!tO%Ei2F!s5$!u-%Fi2G!s5$!u+%Gi2H!s5$6!s5$Hi2I!s5$5!s5$Ii2J!s5$!tX%Ji2K!s5$!vD%Ki2L!s5$!tf%Li2M!s5$!te%Mi2N!s5$!td%Ni2O4cstr!s4$Oi2P5Hres!sC%Pi2Q4HbN!s4%Qi2R5HfkE!s5%Ri2S4HbZ!s4%Si2T3LV!s3%Ti2U4Hbd!s4%Ui2V7heq_us!{B%V!yq,4!z1&43!yg&e!|S%1EQ1VQ1>!$`N%43!zv$43O3ftp!#uJ%Zp+02YQ49!$`s'f1!ze&AO2S6B!#uS+fC!~,$@nS6CQ1x!s_$!$D=$!t4%6BO2O4g03=US6!tL41Uf2!t#&E!#cQ$EQ!sn+[!t/%0O4i2W1z!}:$Wf0Q6Ef1O6!sN,Z!t>%6EO4fz!u9'\!sh$!#L,%`p+02_O2!tD,3!#5<$2!u?-E!u?$B>S6F!tO'O2g04T3Q!$R\&!v|'\!$EJ&6Gg01CPS6H!~X%Q1`g02SmS6IO2S6JQ!$Rm$kQ2\Q1`!#f,$S6K!$R&%6L!$R&2g03?f!$$+'!$Lj=p,1gO6S6MO3S6NO3p,4HAloQ2kQ6J!tl&p,5Hheap!v1'_p+02^!v1&!s8$bO2S6O!v4,6!v45HO8!uu,6G!u0'P!$T436OO3O!vI'6P!$T-&1O1S6Qf1Q2!#rn$!$#y<Q3q!s2+p+02eQ1MO4S6RO3O1S6SQ1UQ6S!$$>-Q!sB$2O4!t'UfQ1IO4S6T!t'%U!t'$U!t'1T!t'%g04U_S6VQ3o!t3$o!t6+Q3rQ1UQ3rQ3sO2O4!#sx$S6WQ2yO4S6XO3O3S6YO3!#mU6gO!#mU0fO2S6!}0$c!#mX%MO6S6!#Hl%f0Q1DQ6QQ22!udUc!vi&\!ud%]!ud$]!ud1\!vi[d!vi&^!t'%_!t'$_!t'1^!t'&!v1'`!$Y+$!uEZd!uE&a!t@%b!t@$b!t@1a!uE[e!uE&c!t'%d!t'$d!t'1c!uE2eO3Q6!uE'6Q!{_%p-0f0Q5Ng03>1S6fi2X1ln10112X0002!s%$!s#$i2Y1e!yS$YS6gg03>NS6hQ6Yf0O6Q6fg03>jS6iQ6[f0O2i2Z2H!#8O$Zi2[1H!sa$[f0O!#@R$[!}8$QQ2kQ!$_g'1O3S6j!#4e'k!}^+!s@%l!wT'GQ21f3f2O3S6m!v[Uk!w`&n!v[%o!v[$o!v[1n!w`[l!w`&p!t'%q!t'$q!t'1p!w`0!y|,!uN$4f!wt$r!tIX!uN$s!tI%t!tI$t!tI1s!uN[m!uN&u!t'%v!t'$v!t'1u!uN2g03?IS6wQ6Q!s%&!z2$Q6Qf0f5f0i2\1p!z'212\12X!y~'x!v3&5f4O3S6y!u-X!v3$z!u-%{!u-${!u-1z!v3[n!v3&|!t'%}!t'$}!t'1|!v30!|;$!x]$f!t>:!s~$O1Q1U!s73I!ts6Q1`Q6JO4S6~Q!#8L'6WQ6MO4O3S70!yv$!wI%!}#%!wI%21f0f7f1!wD?7!#;V%f6f5O3S72!v?XMO4S73!v?$74Q1UQ74!v?0!sB$!wDXo!wD%75!t'%6!t'$6!t'15!wD11!wD%21f6!w>MMO2O4!}\%21f7!s_7o!s_3o!s_-!#;\$21f8!sa630!sa2!s7%!sa&g03A:S77!y>931!sb31!sb+Q21!y~&9!y~<33!sf33!y~,!yQ%S78Q!#7/-;!#>e736O2S79!s905O2p+032!#>e%\O6i2]4HHB'pB112]i2^6Hpo_lo!s6$^!#PG&012\!u0&8!u0=2!u032!u03f0Q78Q77!#6X'!sm74!sm34!sm1!#:@1!siM!x-&!#:j%Q6!$S,637O2S7:Q79!wA$!vG&]O!#S>$]!v5'01!#IG%!tS>!x79!tS2!#Ft'!v,<5!sm35!vt3!#Ga/!#GY<p+038!ss38!ss1S7!yc:9!#EJ038O2S7<!t]$!vB&_O6S7=!#EJIp!z^$!tZ26!tZ3>!#CsC!wx%!sn27!sn3?!#BD/gQ6hQ7;!#AY%Q6iQ7=f0O!#TH$Z!#AI96kQ!#@z'!#@n:p+03>!t[3>!wt4!sk&r!sk=?!sk3?!sk4!#=W+xQ!#<q:p+03@!sq3@!sq1!#;B/!vL%@!#:9+71Q7!w@>A!t'3A!t'+S7A!t-%!#8+-7A!#7X?3B!sv3B!sv+!#7XBC!sa3C!sa-Q!#7S;D!s]3D!v=,!#7S,!v7%B!}dFF!sw3F!x%3S7C!#H//2O3S7D!~n'!}16HO2S7E!s90G!#7n$D!}1&nO6i2_6Hpi!#7`&_!#4]'!#7f4!uC%Ff0Q7B!#72%70!x_$!uTDG!uT3G!x_-G!#4='!#5n@H!sk3H!wq-!u~>IO2Q7Ep+03!$S;%2o!#7=%!ud+012XQ!v~1Q7G!s|+p+02\!#W;&!%+=6!t\$!w#&!#6X,2c!#6X@!#AG=3J!#BL%H!#AG$IQ1UQ7I!#AG0H!#BLY3KQ!#BL$J!t'%K!t'$K!t'1J!#Q%07L!#8/8L!#8/1KO2S7M!v/$!w4%32O6S7N!#VSd3H!v1&O!u+%P!u+$P!u+1O!v1[I!v1&Q!t'%R!t'$R!t'1Q!v12S!#VS^3I!uE&!#[X$7U!t@$!#[X07T!uE[J!uE&V!t'%W!t'$W!t'1V!uE2X!#;55L!#;5-N!#;5C2!${,&!%6a'1O3S7Y!#n%%jQ!$E_%7Z!|1+!sH%[!#;jA!ub?P!vg&!#\[$7]!ub$!#\[07!#\[Z3Q!vg&!#\[$7_!t'$!#\[07^!#UZ8!#UNU3Q!uB&`!t=%a!t=$a!t=1`!uB[R!uB&b!t'%c!t'$c!t'1b!uB3!#>pF!tCB!uH$d!tC%e!tC$e!tC1d!uH[S!uH&f!t'%g!t'$g!t'1f!#TcT3S!#9b2SO!#B$8!#@{@!u1B!v6$h!u1%i!u1$i!u11h!v6[T!v6&j!t'%k!t'$k!t'1j!#SUN!v0:!#SUD3T!s_3TO!#SUJU!sa3U!tB/!#B{;V!s]3VO!#SPOX!sf3X!#Bj4lQ!#4q-!#Lk9[O2S7m!s90Z!#B`$W!#;b%AO6i2`4Hr'!#SP$`i2a5Hpo_r!s5$a!#SOPW!u/3W!u/3f0Q7l!#SOBY!sm3Y!sm1!#877!soM!wO$S7nO!$$1&!#BP'nO3!#8o%Q7[!vo7\O2S7oQ7m!w\$!vb&B!#CT%`!vQ'!#Sk$!toG!xX9!to&p!to5p!to,!#D<+!ve;Z!t'3Z!wT3!#DUIp+03]!ss3]!ss1S7q!zB9^!#B~1]O2S7!t]%!v^&DO6S7s!#T/M[!tZ3[!tZ3t!#T/G\!sn3\!sn3u!#?x5q!#?x-s!#?xC7ZQ!#?CCp+03c!t[3c!wt4!#T/Dd!sk3dO!#9,8!#T/De!sq3e!sq1!u|$!#SzMf!sv3f!sv+S7v!#Sz5v!#7}@g!sv3g!sv+!#7}Bh!sa3h!sa-!#7}<i!s]3i!v0,21Q!#Sm'!}J?k!sj3k!wg3S7w!#FD52!~j'7D!~_'!|z6mO2S7x!s90l!#8>$i!|z&SO6i2b5Hpi!#80%b!#4i'!#86+!#Sj<!uQ?l!uQ3l!xO-y!#3x'!#5mFm!sq3m!sq-z!#5m4z!#5m+!v46nO2Q7xp+03j!u|&T!#7X%!us+!#T-$!w?6Q7y!t=5y!t=+p+03BQ2U!#TA9m!wH&O3O!$/p$!$,,'!$/d%!uY-!#m4&S7{!$/j,!sG1O2O2i2c2j!%Zz$!wS>!#n;23!#rS&S7|!#BQ'!taCo!sZ+}!ta9!%XP$7~O!$>;$c!s~$Q2UQ6XO1S80O2!s}&7{!$SJ'6J!uJ3S81O2!$zB$!tY;4!#o-&!tV84!$kL$82!tV+!v6;4!#p/2!s7%IO2S83!v6K4!#m5&S84!t^92!t^%5!v6180O2g04V;S86!t-EMO2S87!t-%!sp,S8!#B]<!s^$84!u=&S89O3!sO$pQ21f0!s]=!#l^24!#qo&S8:!ss+;!ss%!t|64!wa@4!v%%<!u7'f1!&#B&i2d1x!}7$dS8=!v9%TS8>!v9@3!t;@3!t;%?!w>+!u,'!uzD!#q/24!#qr&S8@!y--!tb85!tb@5!}m%!ut3!uo%f0O3i2e5lemm!#Dg$eg04WES8AQ21Q88Q89O3f1O2Q8=f0Q6~g04Wg!ub$!s3%YOS8BO3!|x+87!#4j+6~O3S8!$]G&[!s<0D!zm3O2Q!${4&p+01H!${7$8EeQ8E!$w{948O2O2S8F!${2445!vc%!sF$GO2S8!$\A%1FQ8FO1S8IQ1UQ!${#$8GO1S8JO2S8KO2S8L!$g388FQ8!$w_&8IO2Q8HQ8K!$gDJ!$zf%FQ8GQ8J!sm'J!$z[$p+01JO4Q8L!ua;9!uA%M!$z^-8MO1S8NQ4!u1$O!u+:MQ8N!t='NO!$zK'!$yX$3DO4Q8OQ!$u=%!$r<$!$o[$zQ4yQ!$hE,!$h234<p+04;!tg%P!$d~-8P!$h224:O2S8Q!sK0Q!$h2/!$gz051Q52Q53Q54Q55Q56Q!$fr04AO2S8R!sv0R!$fr:4G!tr%S!sU0S!sU$5:Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5DQ5G!$`d%2aO2S8T!$`d+2aO!$b1'b!$`d'8U!s/'V!$`d/2a!$`d38W!$`d/2bO2S8X!}P-2S8YQ5IQ5LQ5PQ5RQ5Bp+01b!$dS,!%HK$2Q!$dK,p!%Li$!$dN5WQ5YQ5ZQ5\g03f1S8Zp+01eQ!%fQ%?[S8[!}3%Q37!%_^$8\O1S8]!}I,fQ1UQ1JQ37g03fRS8^!s<%!t>%!tM&!s5%S8_!%9p$1000g03foS8!%H_%37Q44Q5]g03gVO2S8a!vh&37O2eS8b!#;F%!uI$8_!w/%8_!t4'6hg03h<S8cp+01g!t<&deQ8dQ8Z!$j/'8eQ!uG+5C!uG$O!%sh$EQ1`!u?&5CQ8^!sY'O2Q5E!u',S8fQ8`!sC%Q!tr+5CO2eO3S8gQ2XQ5FQ2YQ5E!sf&S8hQ6hQ8c!tT,ieS8jQ8if0!x}$Mf8f0f1O2i2f1!#6n$fS8k!xz$[!xf$fS8lf9!$eo$8mQ5Xf3!s`&>!s`%!s['n!s[$Q!s['of?!s[&pQ5Kf6!s[&C!s[1qQ5MQ!y~$!s5$rfD!s[&sQ8U!#4k+1E!$e{&!$ey&!$en0kQ1Ef4O2S8tf2!$eR,1Q5lO4S8uQ!$e$%!$_19g03ojS8v!$bu\g03j:S8wQ!$d?+!&;C%2S8xQ6;O3!$c2%!sC%A!sC+yO!$^aF!t6%8y!sf'6O!$d&&~!sf&S8zO7S8{!$al'8{O8Q6<Q6?pB212!$V}$!$W:$5!wF$6!s+$7!s+$8i2g4__x!$KG$g!wA0!#=x&f0Q1Jf1!$l5%f!$]B+2f3O2f0O2S8|!#<f'!$UG$Jf2!sV'3!sV+3f4O2f!ut$}!~v-!$]&1!s+$gf0Q6I!|0$I!#=7,`O1f]O!$Yf$!$ZP$:!s+$@i2h2z!$]8$!s+%!us%;!s8-<!s+$!$\h$h!#@M6!#b{&!#Hp74V!#>Z$ei2i2H!tP%ii2j2H!vy%ji2k2H!w3%ki2l2H!#X\$li2m2H!$[+$m!s+$Z!tV-!tb%>!tz-!u-%!$]u%!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$[i2n3Hd!u=%ni2o2_!$JY$o!s+$nf1f0O2n2111!$K^$12!s/&i2p3Hd'!s_$p!#Mr6l!w<?3l!#Dc%+03C!#Pm<np!#UJ$!#PmFo!#E{/!#Nq,!#PQ;oO1Q7}!#M'>83!#Ke%2!#LW4!sI,!ym80!uW%!#O\A1!#H$?1!#H$-!#IQ<!$?~2!s7%!#Yi$!uQ=:!uQ&?!uQ6!sU6@!sU&<!sU3!sG,!u~84!u~H!$8o&!u~96!u~0!tF'!#PrA!$;F&S8~!s|98!s|/S90!#U2%!#Mb+6XO3S9!t-;:!u%@:!#M'>S92O2Q!#OoA9!t-@9!v1521Q!t{<;!ss@;O!#O$A!s@$eQ!#Nr$!vH&f1O2Q92f0Q6~Q8B!{w,~Q!#NP&!#NB/!w5&!#NB/M!#NB$93eQ93!#K_:=O2O2S94!#NB5:p!#L#'95O2S96O!#L%&94O1S97!#NB+95O1S98O2S99O2S9:!#L<894Q97!#L<%97O2Q96Q99!#NBS95Q98!sm'8!#NB+OO4Q9:!ua;>!uA%;!#NB-9;O1S9<!#NB$9=!u+:;Q9!%L?&9<O!#NB2IO4Q9=!#NBXAp+04@!tg%>!#LN-9>O!#NB2?O2S9?!sK0?O!#NB]FO2S9@!sv0@O!#NB:!%CV$9!%8?-Q9AO!#NBD8TQ8VQ8WQ!#M$7g!#M$1g!#M$4i!#M$AQ!#L{$j!sp%!#L`-k!#L`'Q!#L[$k!#L[0!s5%S9B!#JV+Q!#LV$k!sZ$!#L:/9BO2Q2YQ9B!#L:+Q!#L5$l!sn&CeQ9CQ8eQ8fQ8gQ8hQ!#J\,8kQ8lQ!#J3,8nQ8oQ!#Ig,8qQ8rQ!#ICD!#HoCQ!#Hj^Q8xO3S9DQ5|Q!#H='S9EQ8zO7S9F!#GX'9F!#GXN!s+$!#GP:f1!#GH%!#G81f!#G0&!#FxZf!#Fx:!s+$!#Fr[!#x7&!#='8\!#Fr%!sf$i!s+$j!s+$k!s+$l!s+$!#FT~!#FT~12[i2q3Hd!#Hw$qi2r3_H!#Xg$r!s+$q!#FU'0!#FU2!sF$[!s+$o!#F{<!t#$!#Ft&7|!w'%81O2!#?{%!%gp;43O!%jN'S9G!#Fe%o!#m@$2S9HO3!s`&3of0!#7$%0!#F'$2S9I!sE+!t#45!t#,!#?U4J!#?U'!th=4!sg,Q!t7-!tV-1!t[$O2!tS=6!tS=!#?,03oQ9GQ9HO3p+01MO2Q9Jf0!$5z-Q1_Q6IO4S9Kg0000S9LQ1D!$vi$!$6G/oQ1MO4Q9KO3!t~%Q9KQ2G!sP540Q1!sw$MQ2yO3O3Q!sy+9M!sf3yO3g004fS9N!sJ'K!sJ26MO3Q44!s4%!$Jt$!sE/9IO3eO2i2s5Hliv!|z%s!vU'!#I<%Q1`Q2{O4S9O!vf/2!vf$,6FRESHA!u2'p+03l!&^<&p,2StQ1Cg00SSS9PQ1xg00V:S9Qp,5nstepg00WMS9R!sQ&!&^t&4[<S9Sg00[lS9T!sC$O1!#N<&!&\9,gops!t[$Q1MO7f1!tH3Q!tC$Q!t>,Q!t9&g04\NS9U!&@G$1EO2S9Vg04\mQ!t>CO5S9Wf1Q9V!t4,!sn+p-0f2!tD<Q20Q2x!t=&Xg00ZXS9Y!t@Dp,5gfuelg04^AS9Z!sM3g02H7!s5,f0O3S9[g04_SS9\!s{51gp!#Eo'f9f6O8O5O7f2Q3Ff1O:Q6fi2t2rii2u2isn200112t00021012u1012Wi2v2c!#:@$vi2w2s!s2%w!s+$tf0O:i2x2c!#Zz$xi2y2s!s2%yi2z4outb!s4$z!sP%{2c!}0%{i2|2s!s2%|i2}3in!sO%}p+03VQ6VQ1!#ph$9Q1VQ18!$yP$~1!sL%~S9]!#4W$4S9^Q77Q2d!#C1'3nO2!s6$!#d/$Ff!#ym%3i301npB0130p!$B2$GQ1EQ9^O2g04`jS9_!tD&!t++!$/J$1Eg02ioS9`!sV'!sv$eg04aIS9a!sS%1!|4/!~j$!|48!yL=9VQ!z0\9XQ!yxNQ!ys5Q9[Q!y[=7p+046!w],!v?$45O4!yl7!y`01!y`'!yZ%!yT3!yN%!yH%!y@%S9b!xr2!wT%mO4S9c!xZ3m!xZ7M!#8-$!xU%R!xU'cO2Q!xP2m!xP,Q!xK&cO2!sg$eQ!xF%mO1g04bip+03kQ2Fp,2jzp!#L7$g02G]S9d!&{_%!s/K:!s%$y!%7,$41Q2FQ2GQ2Hg04dES9ef5O!$=s$HQ9ef4!s3/3!s3/2!s3/1!s3+2IQ2Rf0O!&e#,S9fO3S9gO3S9hO3S9iO3S9jO3S9kO4i312zr!vP$1O2i322zo!s4$2O2i332zf!s4$3O2i342za!s4$4O2i353zst!s5$5O2i362zm!s4$6O2Q!v5b2Q2FQ9k!%3}$3!#lF%3!#Uq%33!s-&4!s-&!$':%36!|lB!}`$!|o~!|o\6!|^$!|o34O4!s933O4!}$]p+03XO:f0!w^]4!w^S!t6Z5!{}+Q9ef6O1Q9jO3!tEK!xuE42!xu~!xu\!#=C$!xb38!xu57!xuc\!xuJ!w\17!w\08!w\L!t4Q8!t409!#5=-5O1Q9iO3!tCE!xqF6!xq~!xq\>p+04=!x^3<!xq5;!xqc`!xqA!wZ1:!wZ0;!wZ/7!wZF!t2H;!t20<!t2/8!#;Y29h!#LT$!tA;!xmF:!xm~!xm\Bp+04A!xZ3@!xm5?!xmcd!xm8!wX1=!wX0>!wK/:!s3/6!wX@!t0?>!t00?!s{/!y{4!s3+3O1Q9g!t=&!t?4!xiF>!xi~!xi\Fp+04E!xV3D!xi5C!xich!xi/!wV1@!wV0A!w</=!s3/!#7<4!wV6!t-6A!t-0B!sl/!yuA!s3+2O1Q9f!t;+!t=+!xeFB!xe~!xe\Jp+04I!xR3H!xe5G!xecl!xe%!wT-C!wT0D!w,/@!s3/!#72A!wT0Q1@Q1EQ11Q2H!#kO$!s-$2X!'6U%3f2g04eXS9lQ2Hf1f0!s\$!sF+4f3f2!'7''4!%]f%Fg04f5S9mf2O1O1O2f1O4O2S9n!$9z%9o!t10f1!si+3!%_o%FQ9mf!%p5$2f0O4O2!t@,Q!t[%2!%k,%9p!s|'qQ9p!t#,5f4f3!t#+5!%iX%!t#$3!t#&2O4O!#kE%g04gL!t[%f0O4S9rf1!wv$!#fB&!s-%0i373cs!#4l$7i383cs1!s3$8i391A!s1$9i3:1!#Mt$:S9s!w':9opB1137!s+$8!s+$9!s+$:S9tf0!#3g$!xa/F!x:/BO1!'6C,3S9u!v5%!}YK!sb-O3!sA&!#QD$2!#QD-O3S9vf1O5!vv+!tf+9u!v{'!s9%1UQ2F!w#%Q9u!w$%Q9v!x&$!sc/F!uK0G!tg/C!uK3w!t1/F!t11w!t1'!um1!#:5@!um=3!um1O!#EkFH!#4R~!#4RZPp+04O!#4?2N!#4R4M!#4Ra42!#4R$!wf'H!xG0I!wA/E!wA2!xD-I!xD0!sX+J!se/F!se2!xg8!#:>@!xg=6!xg5sQ!}8'K!tl9L!t,/H!tl7S9x!sH,!#7S@!ti0S9y!tl08!#[b0z!}B4KQ9xQ9y!vq/!u'$9x!|7'y!vN'z!}B4L!uU9M!tq/I!uU9{!xL1!s3+!#?m3!uU2|!tx/!tN$9{!tx'|!tx&!uw/9!we0!}LGN!}L~!}L\Vp+04U!}93T!}L5S!}Lc8!}L1N!xQ9O!wm/K!|n8!sE+!#7J3!s3+?!xN3!xK/OQ!&TE%!tK4P!sj/L!tK8!sX2H!sX/!|]4!tQ1!yZ5<!yZ2!$8[-i!$8[%}eQ9}g04CYS9~!#hs&!'Pb7gO1S:0!&1;':1O2S:2!u`,2QO1S:3O2S:4O3S:!t;&Q!sJ+37O2S:6O3S:7Q4AQ!#wz%D!$-@$1Ef!$#6$d!s9-Q1Eg04hdS:8!s<%!#Bj%1i3;1ypB013;!s[%S:9Q:2Q:2!$7>%:2O2S::Q:4Q:6Q4CQ!$-$-!s%&U!tC0!s19!$11&!s|$g04iB!te+ie!$-S$0O2S:;O!#`h&:!s+$0S:<Q2FQ2F!t_&2FO2Q:3Q37g04jIS:=!$:|/!$:v%!tS82d!&T2'f0O!$UW&dS:>Q2Q!$Yx%1!&7<$O<OBS:?O<S:!&^::4YO!v:$A!$=y5!}e%!sF%BO2S:C!$;`':AO1S:DQ!$=y':BO1S:EO2S:FO2S:G!$;s8:AQ:D!w['DO2Q:CQ:F!$=yS:BQ:!wL&Q:E!$=y+kO4Q:G!ua;Z!uA%H!$=y-:HO1S:I!$=y$:J!u+:HQ:!$gC&:I!$=y3eO4Q:J!$=yX]p+04\!tg%KO!$<,,:KO!$=y2[O2S:!&OK-Q:LO!$=y]bO2S:M!sv0MO!$=y:h!tr%N!sU0NO!$=ya2C!$=y02C!$=y32E!$=yB!&F:$5!$^,$:OQ5KQ5`!$;n&!$^&2k!%HF$2S:P!$;o+!&@|M!#5@$QO3S:Rg03b]S:S!sJ'!sP12EO2O3S:TQ6!s-$U!$]4&!$;]?!u'$!#6w%f0!t=&V!#9<$f0!s{$S:!'M_$S:XO3!$;9$f0Q1`O1S:Y!sr$!$:l-!t8%!$:T-<S:!$9Q$!$9E~!$9E]O!v/%VQ:5Q77!w;$!#5G$!#<C&R!$vl%!#=N'9w!#YM&2Wf2Q:2!%FG$!sV'QQ:!#=`,JO1Q9u!#;J3k!#;J$:[eQ:[Q!#;E8!&W/$:\O2S:]Q1U!tg$FQ2RO1S:^O2S:_O3S:`!#;3&!sJ%6!se$hO1S:aO2S:b!&\@$1!#;8B:9Q:]Q:]!#4$&]O2S:cQ:_Q:b!#:c_:<!#;P%:?Q:^Q:aQ!#9vM:>Q2RQ:a!td'aO2O<S:dOBO<!#6x:[!#3C$e!#9[5Xp+04W!sF%fO2S:g!#7B+eO1S:h!#9[,fO1S:iO2S:jO2S:k!#7U9eQ:h!tm'hO2Q:gQ:j!#9[TfQ:i!sm'i!#9[+mO4Q:k!ua;!#7r%l!#9[/lO1S:m!#9[%n!u+:lQ:m!t='m!#9[3gO4Q:n!#9[X_p+04^!tg%o!#7g/o!#9[3!y{$p!sK0p!#9[^dO2S:q!sv0q!#9[;j!tr%r!sU0r!#9[cE!#9[1E!#9[4G!#9[GQ!#9TA!#9JZ\O2S:sO3S:tQ!#9E':U!sE'aO2S:!#4`$!#97T!t&$v!~U$X!}d%!#9&%Q!#8{H!s+$!#8x~!#8xg`!#8x&_!up$!#8H&T!#8x'!#Ls$A!#Ls0!#9$%3Q:]!#9$0SQ:]!s_0@!s_1g03E3!zu%,2AF!#SO&p,5Hnobs!#T;1U!#T;~!#T;Z!#EP$!#T$2[!#T;4Z!#T;b\!t#$!sq$!zX$PQ1QQ1RQ!+3<&Q1Up+01m!&F,+!+2E%p+04Qp!#`]+1aQ!+1E1p+04XO1O2p+04Np+04Mp+04Lp+04Kp!#nk'p+04HQ1eQ1jp+04CQ1mQ1op+04BQ1rQ1sp+04AQ1!t}$Gp!#u2'p+04DOOp!y$$1Tp+04RQ1vp+04TQ1wQ!+-e&Q1PQ9dQ1@Q1@!#~x9!s/p!'J3%Pf<!vi'!'J6$4jnO2S:w!vv/2:!&NQ$:x!vy/f:f9f8!vp'!vs&Q1K!'p-$2S:y!sz+lDO2S:z!sI&34O2S:{f7f6f5f4!vs%!+2\,!#Ab$Z!sk%|O2S:}!w4,O!w4%!+33/:|!+33/:~Q1t!#nB'!wA$`!tY+m\O2S;0p+04_Q1vf;!wK-3!#o\+;Q:xQ1zp!x}$!+3&hQ2X!&QY$f;!&QV$:x!#rb-;Q1`Q24Q!+0:&Q27Q28Q23Q2:Q1I!$\f3!s4-eO1Q!+-s?Q2=Q!+-=1Q2?Q2@Q2AQ!++s0!t^/bQ2CQ2;!++oES;1O4S;2!v_0!#GW+!wt&2;O2O1S;!#g_&!s//!#ce0;4O4S;5Q2Xg03NcS;6!sP$!$T%0!#\E8AQ16O1S;!+<w,S;8O2S;9!%fh3Q:2Q:]O4Q22O3S;:O3S;;p+04af;!x|$g03P5S;<!#7z%!s=%6F!uW$O2S;=O2!s$1i3<3t6'pB013<O2i3=3t5!s5%=O2i3>3t4!s5%>O2i3?3t3!s5%?O2i3@3a7!s5%@O2i3A3a!sq&AO2i3B3a!sq&BO2i3C3a!sq&CO2i3D3t2!s5%DO2i3E3t1!s5%EO2i3F3t0!s5%FO2i3G2m!s4%GO2i3H3ms!s5%Hp+04?p+04=p+04:Q1P!#6n>n!#6n7Rp!#6s'!#6n9Y!#6n&!}S$!#6s<!#6n+D!~`,C!#6n+B!#6n%!u,$!#6s,!~S%T!#6n%S!#6n%U!~I,f0!%^8$!uO;o!uO8Sp!uT+!uO:Z!uO'!#9e$p!uT;!uO,E!uO,D!uO,C!uO&!#9m$p!uT+!uO%U!uO&T!uO&V!uO,Q1Pg03QGQ1x!#9H~!#9HG!#9;1=!#9;$;>!#9;>:yQ:zQ!#8k3!#8P-R!#8P%!#855cQ!#8$$b!#8$?;>!#8$%P!#8$z;>!#8$[i!#8$/h!#8$p!#7G$;5!s+$6Q!#5B$d!#5B%Q!#5='!s8%!#534!#5+&!#4}&!#4v&!#4o&!#4h&!#4a&!#4Z&!#4S&!#4L&!#4E&!#4>&!#48&S;?!#44$S;@f0O3i3I2ms!s9$Ig04o:!#GU+!vq$!vn:!vOf!#;6@p+03dp,3HA8p+03`p+04^p+01o!xm$!+E9%p,2ni!x:-[!xH0ZO1p+04BfOfKfG!ya$!zLd!#4Y8p!#4=Dp!#F$'p+04Cp!#4$5p+04Up+04Tp!#lF&9!#MG%2i!s+$k!&uN%!+0P+pB012WS;Ap+03L!+;0'!#VH$!$6\$6f[p+04;!${,$!#_3-o!#_3$;BeS;CQ;B!#X|:_O2O2S;D!#[_5!#JT$!sF%EO2S;F!#YF';DO1S;G!#[_+;EO1S;HO2S;IO2S;!#l69;DQ;G!#YY%;GO2Q;FQ;I!#[_S;EQ;!'Na&;H!#[_'21O4S;KQ;J!ud;`!uD%L!#[b-;LO1S;M!#[b$;N!u/:LQ;M!t@'M!#[b3kO4S;OQ;N!#[eXcp!#l{$O2S;PO1S;Q!#Yt+;PO1O2S;R!#Zs/aO2S;SO1S;T!sQ-S!sQ%U!#[qZhO2S;VO1S;W!s|-V!s|%X!#[w7!#JR$;YO1S;Z!s[-Y!s[%[!#[}_I!#k+$;\!#\$+I!#\$4K!#\$5S;]!#\'E!%M`;m!'3M-S;^!%'XB!#\Z@~Q5|Q!'2>$8xQ!'2$$!%'>$;_!%'6';_!%'6H!u/&2kf0Q2lf1!'%`+f1Q2lf2!s7&!%&n4f0p+02P!#6c$+049O!t3%!#\m~!#\m~!%%-++03Tp+03\!&w]%p!$cf'f4Q!#5U$!~u%!}ZO;QQ;RQ;TQ!|^Q;WQ;XQ;ZQ!{b\;\Q!z|H!#d%=!zd9!'4@Y67!%S_,;`!{SD67Q!'4$$6;Q13Q3I!$-n%!'3z$S;a!{Z,a!{ZC!{Q$!%vu%f0O2Q2Yf0Q!+>>$!s?,1O2S;bQ2Yf1!sB&!{d/f!$~~&dO!%/<$!{W~!{W~!{W-!{:~!{:~!{:Bp-!+e5%!s%02GQ5aQ5b!'E_0PO2S;c!s:%g050QS;d!s1%1!z8$1LO2S;e!sU'OO2S;fO3!sk&!sR$Q;eQ5e!s:6!sY%MO2S;g!sE+!s<&JQ2K!#:w$h!sX-!$W-+3O3Q!'G,8!%`20!'F=%6!s6EkQ1Ef6O2S;iO4!'F_&!'Gs4!sW+8tO4!sn42!sn&5O2S;j!sl$!t96l!t/%S;k!#;5_!'@R%wQ1EQ3IO2S;l!#3C'm!'BeB!#4Q9;`g03j]S;n!sE7f8O6O7S;o!'G;i!%bt'!#@S%p!%c4-2^O2S;qO!'E,f!t@$;qQ5{!t0&!'Iz-AQ1f!tN%r!#>r-!t@grQ!'Id&!'HEh!#8s%!u-$:0!%Y2$!szc;lQ:SQ!%gk$;pQ6;O3S;s!t$3!yF<!#:DR2}!#:D/!'G@&S;t!s/%!%G1Ri3J4__x!sF$3Ji3K4__x!sN$3Ki3L4__p!$Yh$L!#5N9k!'Es%S;uQ2XQ;bf7O2S;vQ!%Gc$2f6O2f4!#L4%Uf5!'Fz'4!'Fz05!#|i$6!'Fp+8O!'?_%f;Q1Jf:!%hb$!&6;+!t7%wQ2Yf7Q!'_8$!#H%-!#H50x!sA8!%I:7pB113J!s+$K!s+$Lf0Q2Y!%HJ/5<O!%Yc&b!$Gf$!#Kc&59!#it$yQ1I!'H-&!#FN%!sc/fGp+01@p+01ep+03lp!&#U&E!#S@$!#=o$!#>A~!#>A~!#>A+!wt'!#Xq0!xS$!s91!x1&e!#>s~!#>s~!#>sd!#>h&Q;f!#=e&!']o&;g!s/'h!#=^/!#=\:!#;bD!#;&D!#:Fj;s!#7j$!#:'4!#4cZ!#4[$!#4S$!#4K>;uQ!#47+Q1Jf6!#BP%z!#4B%!~ut;O!%lZ&bO2Q!~c@;!~c'Sp+028!~c~!~c~!~c]Z!~c5Z!~c,p+01kp$1Of1f0O!xq%[!xY$IQ1CQ!,9B%p+04]Q1Op!#a<,!#ov~!#ovV;!#ov%{!#ovaP!#ov<a!#ov%`!#ov@{!#ov%Np!#ovz{!#ov[g!#jT/f!#ov~!#ov%b!#ov3b!#ov~!#ov=!s-$Hf0O5g03Un!#j\+!{@&!$Th&!{@~!{@X<!{@&|!{@bQ!{@=b!{@&a!{@A|!{@&O!{@||!{@\h!{@0g!{@~!{@'c!{@4c!{@~!{@F1f0O6!yn$PQ1P!th$@!%P^$!#7m+_!{S&^!{X$!#Ip%Pf0O2S;}f2O!%KN&I!%/b%!sp+?!sl/`!sl&!$KN&Q;}f3!sb,!$o5EY!$Ax~!$AxZa!uR%!$Ae1_!$Ax4^!$Ax^f3!$o2$!vv$!#3o~!#3oR?!#3o%~!#3oaT!#3o<e!#3o%d!#3o@~!#3o%R!#3o{~!#3o[k!#3o/j!#3o~!#3o%f!#3o3f!#3o~!#3o=!~b/b!~b&!|C%!~b%5O!'v=%!{=~!{===!{=9@!{=%<0!{=bU!{==f!{=&e!{=@<0!{=&S!{={<0!{=\l!{=0k!{=~!{='g!{=4g!{=~!{=Kc!{=&b!{B$!#;g'1O2S<1f6O!%Z8F]!#:{~!#:{Zep+04d!#:h2c!#:{4b!#:{_7O:f0!~^~!~^>?!~^9B!~^&2!~^bW!~^=h!~^&g!~^A2!~^&U!~^|2!~^\n!~^0m!~^~!~^'i!~^4i!~^~!~^@!zm~!zm=@!zm9C!zm&3!zmbX!zm=i!zm&h!zmA3!zm&V!zm|3!zm\o!zm0n!zm~!zm'j!zm4j!zm~!zm=!#:K-g!#:K%fp+04!+2_&Pf5O2f:!#:HGa!#:H~!#:HZi!zZ%!#:51g!#:H4f!#:H_;O:!#hX$f0!~Y~!~Y8B!~Y9!+Bz$S<4!~YbZ!~Y=k!~Y&j!~YA4!~Y&X!~Y|4!~Y[51!~Y/50!~Y~!~Y'l!~Y4l!~Y~!~Y7!z\~!z\5C!z\9F!z\&5!z\b[!z\=l!z\&kQ1vf<!z\9<Q<5!z\&Y!z\t<!z\&5!z\/<!z\O2!z\01!$lzv<Q1bQ;1!s91:2Q;!|b&!zv+mf<!zv2!s8%!$jQ$<!z{3!z}{!#:P-k!#:P%jp+04i!#:P'9O2f>!#:PGe!#:P~!#:PZm!z{%!#:=1k!#:P4j!#:P_?!#:P-!~i~!~i,E!~i9H!~i&6!~ib]!~i=n!~i&mQ1vf>!~i9>Q<6!~i&[!~it>!~i&6!|v/>!~iO4!~i03!~iw>!~i5>!~i8of>!~i2!s8%!~i%>!~i~!~i&!zl~!zl+F!zl9I!zl&7!zl0;!zlT^!zl=o!zl&nQ1vf?!zl9?Q<7!zl&\!zlt?!zl&7!xy/?!zlO5!zl04!zlw?!zl5?!zl750f?!zl1!s8&!zl%?!zl~!zl$!#:O-o!#:O%np+04m!#:O'=O2fB!#:OGi!#:O~!#:OY51!vr$!#:<2o!#:O4n!#:O_C!#:O~!~X/H!~X9K!~X&8!~X0=!~XT`!~X<51!~X%50Q1vfA!~X9AQ<8!~X&^!~XtA!~X&8!|e/A!~XO7!~X06!~XwA!~X5A!~X82fA!~X2!s8%!~X%A!~X}!z[~I!z[9L!z[&9!z[0>f:!z[Ra!z[=2!z[&1Q1vfB!z[9BQ<9!z[&_!z[tB!z[&9!xh/B!z[O8!z[07!z[wB!z[5B!z[83fB!z[2!s8%!z[%B!z[{!#:,,53!#:,$52!xE$!#:,'AO2fF!#:,Gm!#:,~!#:,Z5p+05!#9r253!#:,352!#:,_G!#:,x!~G+K!~G9N!~G&:!~G0@f<!~GRc!~G=4!~G&3Q1vfD!~G9DQ<:!~G&a!~Gt!+AQ$Q<:!|T/D!~GO:!~G09!~GwD!~G5D!~G85fD!~G2!s8%!~G%D!~Gu!zJuL!zJ9O!zJ&;!zJ0Af=f9!zJPd!zJ=5!zJ&4Q1vfE!zJ9EQ<;!zJ&b!zJtE!zJ&;!xW/E!zJO;!zJ0:!zJwE!zJ5E!zJ86fE!zJ2!s8%!zJ%E!zJs!#9c-7!#9c%6!xE$!#9c'EO2fJ!#9cF5!&r%~!&r%Z59p+058!#9P27!#9c46!#9c_K!#9co!~6+N!~69Q!~6&<!~60Cf?f;!~6Pf!~6=7!~6&6Q1vfG!~69GQ<<!~6&d!~6tG!~6&<!|C/G!~6O=!~60<!~6wG!~65G!~688fG!~62!s8%!~6%G!~6m!z9lO!z99R!z9&=!z90Df@f<!z968!z9<g!z9=8!z9&7Q1vfH!z99HQ<=!z9&e!z9tH!z9&=!xF/H!z9O>!z90=!z9wH!z95H!z989fH!z92!s8%!z9%H!z9k!#9A-;!#9A%:!t<$!#9A'IO2fN!#9AG5!#9A~!#9AZ=p+05<!#9-2;!#9A4:!#9A_O!#9Af!}}+Q!}}9T!}}&>!}}0FfBf>!}}6:!}}<i!}}=:!}}&9Q1vfJ!}}9JQ<!%Zo&g!}}t!,;A$Q<>!|2/J!}}O@!}}0?!}}wJ!}}5J!}}8;fJ!}}2!s8%!}}%J!}}e!z$cR!z$9U!z$&?!z$0GfCf?!z$6;f7!z$:j!z$=;!z$&:Q1vfK!z$9KQ<?!z$&h!z$tK!z$&?!x5/K!z$OA!z$0@!z$wK!z$5K!z$8<fK!z$2!s8%!z$%K!z$c!#8w-?!#8w%>p+05=!#8w'MO2fR!#8wG9!#8w~!#8wZA!x2$!#8d2?!#8w4>!#8w_S!#8w]!}l+T!}l9W!}l&@!}l0IfEfA!}l6=f9!}l:l!}l==!}l&<Q1vfM!}l9MQ<@!}l&j!}ltM!}l&@!{y/M!}lOC!}l0B!}lwM!}l5M!}l8>fM!}l2!s8%!}l%M!}l]!yoZU!yo9X!yo&A!yo0JfFfB!yo6>f:f6!yo8m!yo=>!yo&=Q1vfN!yo9NQ<A!yo&k!yotN!yo&A!w|/N!yoOD!yo0C!yowN!yo5N!yo8?fN!yo2!s8%!yo%N!yo[!#8U-C!#8U%Bp+05A!#8U'QO2fV!#8UG=!#8U~!#8UZE!x8$!#8B2C!#8U4B!#8U_W!#8UT!}[+W!}[9Z!}[&B!}[0LfHfD!}[6@f<f8!}[8o!}[=@!}[&?Q1vfP!}[9PQ<B!}[&m!}[t!%hY$Q<B!{h/P!}[OF!}[0E!}[wP!}[5P!}[8AfP!}[2!s8%!}[%P!}[U!y^QX!y^9[!y^&C!y^0MfIfE!y^6A!#?-$!y^550!y^=A!y^&@Q1vfQ!y^9QQ<C!y^&n!y^tQ!y^&C!wk/Q!y^OG!y^0F!y^wQ!y^5Q!y^8BfQ!y^2!s8%!y^%Q!y^S!#83-G!#83%F!|<%!#83&UO2fZ!#83GA!#83~!#83ZIp+05H!#7x2G!#834F!#83_[!#83K!}J+Z!}J9]!}J&D!}J0OfKfG!}J6Cf?f;f7!}J62!}J=C!}J&BQ1vfS!}J9SQ<D!}J%50!}JtS!}J&D!{W/S!}JOI!}J0H!}JwS!}J5S!}J8DfS!}J2!s8%!}J%S!}JM!yMH[!yM9^!yM&E!yM0PfLfH!yM6D!$-o&!yM43!yM04!yM/D!yM&CQ1vfT!yM9TQ<E!yM&1!yMtT!yM&E!wZ/T!yMOJ!yM0I!yMwT!yM5T!yM8EfT!yM2!s8%!yM%T!yMK!#7i-K!#7i%J!uT%!#7i&YO2f^!#7iGE!#7i~!#7iZMp+05L!#7V2K!#7i4J!#7i__!#7iB!}9+]!}99`!}9&F!}90RfNfJ!}96FfBf>f:!}965!}906!}9/F!}9&EQ1vfV!}99VQ<F!}9&3!}9tV!}9&F!{F/V!}9OL!}90K!}9wV!}95V!}98GfV!}92!s8%!}9%V!}9E!y<?^!y<9a!y<&G!y<0SfOfK!y<6G!$+d&!y<46!y<07f3!y<,G!y<&FQ1vfW!y<9WQ<G!y<&4!y<tW!y<&G!wI/W!y<OM!y<0L!y<wW!y<5W!y<8HfW!y<2!s8%!y<%W!y<C!#7G-O!#7G%N!uZ%!#7G&]O2fb!#7GGI!#7G~!#7GZQp+05P!#742O!#7G4N!#7G_c!#7G9!}$+`!}$9c!}$&H!}$0UfQfM!}$6IfEfAf=!}$68!}$09f5!}$,I!}$&HQ1vfY!}$9YQ<H!}$&6!}$t!-<u%<!{H0Y!}$OO!}$0N!}$wY!}$5Y!}$8JfY!}$2!s8%!}$%Y!}$=!y'6a!y'9d!y'&I!y'0VfRfN!y'6J!$&Y&!y'49!y'0:f6f2!y''J!y'&IQ1vfZ!y'9ZQ<I!y'&7!y't!-Ab%<I!w8/Z!y'OP!y'0O!y'wZ!y'5Z!y'8KfZ!y'2!s8%!y'%Z!y';!#6}-S!#6}%Rp+05Q!#6}'aO2ff!#6}GM!#6}~!#6}ZUp+05T!#6j2S!#6}4R!#6}_g!#6}0!|o+c!|o9f!|o&J!|o0XfTfP!|o6LfHfDf@!|o6;!|o0<f8f4!|o'L!|o&KQ1vf\!|o9\Q<J!|o&9!|ot!-J9$Q<J!z|/\!|oOR!|o0Q!|ow\!|o5\!|o8Mf\!|o2!s8%!|o%\!|o5!xr,d!xr9g!xr&K!xr0YfUfQ!xr6M!$$N&!xr4<!xr0!$$\$1!xr%M!xr&LQ1vf]!xr9]Q<K!xr&:!xrt]!xr&K!w#/]!xrOS!xr0R!xrw]!xr5]!xr8Nf]!xr2!s8%!xr%]!xp4!#6[,W!#6[%Vp+05U!#6['eO2fj!#6[GQ!#6[~!#6[ZYp+05X!#6H2W!#6[4V!#6[_k!#6[-!vV$f!|a9i!|a$!|^0[fWfS!|^6OfKfGfC!|^6>!|^0?f;f7f3!|^%O!|^&NQ1vf_!|^077!&}&+!td2j!~G&L!tg0\fXfT!tg6P!#zI&!tg4?!tg0!#zW%!tg%P!tg&OQ1vf`!tg,!%v9%!{;%a!t^&k!t^&M!~U&>!~UjS<N!~X,a!~X&M!|e/a!~XOW!~X0V!~Xwa!~X5a!~X8Rfa!~X2!s8%!~X%a!~V1S<O!~[1[!~[&Zp+05YO2S<PQ<1fn!~WH!'A7~!'A7Z5!~3$!'A725!'A745!'A7_foO:S<Q!&@Y-i3M3m!+\G$!/y9$!w|%`Q<L!{4&=p!#:cr!&@{$Q<L!y>/`!{1OV!{10U!{1w`!{15`!{18Qf`!{12!s8%!{1%`!#:c32XQ<NQ<O!{71<!'5u0!#5H1l!#7-4^fZfV!#5E5RfNfJfF!#5E5A!#5E/B!$;U$!#5E$R!#5E%QQ1vfb!#7-,2!|c$!yI'f!'tu%fc!tf&!'GM$!y?&@!y?td!y?%!t:%!'8q%!wV-d!yIOZ!yI0Y!yIwd!yI5d!yI8Ufd!yI2!s8%!yI%d!yG5!v,%e!v,/o!v,4e!v,O!',Z/5Z!v,we!v,5e!v,8Vfe!v,2!s8%!v,%e!v'0!|C-!&8^%5^p+05!&8^'!|O830!|O5bf^fZ!|O6V!#pS&!|O4E!|O0!#pa%!|O%V!|O&UQ1vff!|O0r!#:4G!&9K~!&9KZ5ap+05!&9K25!&9K45!&9K`s!#Ee,!{P%g!{P-31!{P4h!{PO^!{P0]!{Pwh!{P5h!{P8Yfh!{P2!s8%!{P%h!~U3!sq%i!udO_!ud0^!udwi!ud5i!ud8Zfi!ud2!s8%!ud%i!~49!&/'%5b!z?$!~4A4!~45ffbf^!~46Z!#eD&!~44I!~40!#eR%!~4%Z!~4&YQ1vfj!~40v!~4H!&0\~!&0\Z5ep+05!&0\25!&0\45!&0\`w!#Ps-!y<$k!{/Oa!{/0`!{/wl!{/5l!{/8]fl!{/2!s8%!{/%l!}k7m!t&5m!t&8^fm!t&2!s8%!t&%m!|17!%|i%5f!x<$!|1A8!|15jfffb!|16^!|3%!|16M!|10N!|3%!|1%^!|1&]Q1vfn!|10z!|1H!%~E~!%~EZ5ip+05!%~E25!%~E45!%~E`{!|14o!yM5p!yM8afp!yM2!s8%!yM%p!zO5q!sm8bfq!sm2!s8%!sm%q!z:5!%pS%5j!vE$!z:A<!z:5nfjff!z:6b!#L>&!z:4!&[A0!#LL%!z:%!&[A%5aQ1vfr!z:0~!z:H!%r/~!%r/Z5mp+05!%r/25!%r/45!%r/_p+01@!z=4s!y;8eft!y;2!s8%!y;%t!z$,!sX+ffu!sX2!s8%!sX%u!yk3!%co%5n!uv$!ykA@!yk5rfnfj!yk6f!#IZ&!yk4!&L~0!#Ih%!yk%!&L~%5eQ1vfv!yk/p+01C!ynH!%eN~!%eNZ61p+06!%eN25!%eN45n!yncD!yn-!y%+hfw!y%2ifx!y%+x!yY+!sD'jfy!sD+y!yE06!%W/%62!uM$!yEAD!yE5vfrfn!yE6j!#Dk&!yE4Y!yE0!#Dy%!yE%j!yE&iQ1vfz!yE3G!yEH!%Xf~!%XfZ65p+06!y236!%Xf462!yEcH!yE/!xm'lf{!xm+|!xm16!xm&!tp%!xmAG!xm5yfufq!xm6mfifefa!xm6\!xm0]!#yI$!xm%m!xm&lQ1vf}!xm3JO5g03cDQ;;!'s61!#R>%!/K6/p!-ip$!#{A&4!,o3864!wN%2O3O3S<R!}{$f~Q1Eg03d]S<S!t9J!%z9$O2S<T!t<>!w''S<UO!-_;$!}]$8[Q2!0j}'!&V`$V!'K;$!t75J!t7+!$?d&1Q<S!t>:6!tC$O2S<!,gB&<SQ;;f!,lj$!tE1!'7n$f3!tB6L!tB+Y!tBE9p+068O2O3f4O2g051!-rY96:!sU$O2S<ZO3f5Q1`Q6Jf0g053=!sF,!,i@%4O6!u#+Q1`!/YU$Yf5Q6!%5v$1g03bBS<[!sL06!sL%6Q;9!u-&!w5-Q:2!sG,:!#{g$1S<\Q5N!,j103O!'c{$<]eS<^Q<]!'a=96?!vD%_!'c{46<p+06!-5L$<`O2S<aO!'a_&<_O1S<b!'c{+<`O1S<cO2S<dO2S<e!'ar8<_Q<b!'ar%<bO2Q<aQ<d!'c{S<`Q<c!sm'c!'c{'3QO4S<fQ<e!ud;@O2S<gO2S<h!'c~-<hO1S<i!'c~$<j!u2:hQ<!+Ay&<iO2S<k!'d%05KO4S<lQ<j!'d%W6Cp+06B!w6%mO1S<n!'a{+!s7%oO2S<p!'c--6AO2S<qO1S<r!sT-qO!}I$s!'d+Y6HO2S<tO1S<u!s|-t!s|%v!'d+66N!u/%wO1S<x!s[-w!s[%y!'d+^3!,j8$S<zQ!'d+&3i!'d+33k!'d+6<{!,ja43!,i>%<|!,jd-3mQ!,jd03m!,iw&!t-%!s5%S<}!-6<,<~!,jg$!sC$Q8bO3S=0Q!,jj'<}O2S=1Q2YQ<}!st&S=!,jp+3n!sz%=3eS=4Q=3!,jso!'^U1!'f;Cg03iVS=5!'<a7!'^qV!'fn$8!/n8&S=6!sVA8xQ67!+Vz3{O2S=7!'^w-=8O6S=9!'=|'!u%Q!tTX;8O2S=:O3S=;!tW-<O6!'h{PXQ2k!,lv$S==!#;y%Uf0!u\$!z&$6f!yq&=>!sT&1f!yL$?Q2Yf2!-5W$;8!sT2!s++!'iZ,fcQ1`f]O3S=!'=@$!,m/Z!#:>-!-}x$fY!#:>'!,bp$!,lf@[!su-!'?3~!'?3j<[Q<\Q5NQ!#<&$!#9J$!#8%N<nQ<pQ<rQ!#7&P<uQ<vQ<xQ!#6-[<zQ!#5H1<|Q<~Q=0Q=2Q!#3i~!#3iHQ!}l\!}i@:R!#3o/!~>G:t!}}-A!}}R!}R'!}D%:!,w|&!}W,:\!}WDQ!}Lk:2!}L,!#DC&!}L~!}L~!}LA6hO4O4!#J/%6O2ei3N2HnpB213Ni3O3HxqpB013O!wr$!,vw'!,7[%1!,wE03Oi3P2!sX&Pg03kAQ;;Q<RO2ef6O6Q;6Q!#Mu'O3p+04@!/nn%!#YB%p+01@Q<UQ<Tp,!/nU&p+03[f0f3f2O<!0p82!s_$!sZ5O7p!1SC-!t/'!t40TQ22O7O2!sy42p+01AQ<XQ<W!sy?2!s'+1!sX&W!sy$!#WGD63!#WG~!#WGZ;p+06:!#W429!#WG48!#WGbNO:!0pI164p+01!0uH%68p+067O2Q<Y!wG?5!s'+!sd$D!#Qg/M!#Qg%!wY%<[!t=16p+01EQ<Z!sZ0N!#RC&=!/{<,!0qiJ6>O2S=C!,}B'<ZO3S=!1>$$!0d6A6=O2S=EO3S=FQ!0c'G6=O2O3S=G!#NT+=EO!0a60<!$^S%S=HO2S=IO2S=JO2S=KO2f1Q<[Q3nQ=Kp+03\Q<[Q=DQ=Jp+03X!s4$FQ=Ip+03T!s4$GQ=Hp+03Pp+03O!'r+$O4O4!0{m`6=!wW5!wB0@g03WE!sU%,2AF!w-$!sV+FQ;;!#3&&5Y!+:R+;A!%WC$!+:5+6>O2p+05LO6f=f9g03X]S=LQ1`Q;9Q;:Q=C!v|/!x9$!%V?%!#E:&Q1`!'~d+!#C2$Q9LQ2XQ!#ZH&3!-g|$=NQ6Hg03Z5S=Of1O1!s5%[PQ<g!#E}$P!s8%\e!tB/@O2S=Qf1O2g03^<Q!s2%O2S=RO2S=SO2S=TQ9LQ!s{&=SQ9NQ=PQ=Rg04:WS=!#?&&9d!#GB+!-$e0f1f0O4S=V!z;/BO2S=!$u:%2kf1!#[M+:;!yX%pB01!0Hn$012\S=XQ1`Q!t=+!t44!vH%4!t2/AO2S=!$lD%!vi%!#=t,!vx&!t:/S=ZQ2{!zb$!t%$9OQ<gO3S=!#G_,!'\z$f1Q2|!vF%\p+02>!#ZT/Q!#ZT$=]eS=^Q=!#ZT0=YO2S=!#ZH6>!|q'2S=`O2S=!#ZH+=_O1S=!#ZH,=`O1S=cO2S=dO2S=!#ZH9=_Q=!#ZH&=bO2S=fQ=aQ=!#ZKT=`Q=!#ZK&=!#ZK,SO4S=gQ=!#ZK0=WO2S=!#Z</=hO1S=!#Z<%=!#Z<9=hQ=!#Z<&=iO!+?<15MO4S=kQ=!#Z9YEp+06D!w#%lO1S=m!#X0+=lO!|4$n!#Y8/CO2S=oO1S=p!sQ-!-}^$=q!#Z6Z!ux$rO1S=s!s|-r!s|%t!#Z67P!u+%uO1S=v!s[-u!s[%w!#Z6_!-DF%=!#[7%!s9$!#Z6$=1!#Y|/=y!+?&W!#JmE<!#Jm+8!#T8R!#T//!#U7$z!#<s$XQ!#Su/!#TK&S={!#So7RQ1`fQO3S=|!t>$!'jm~!'jm~!'jm'!#;v%3O3O3i3Q3Hy!#GZ$Qi3R2!s2&RQ=LQ:2Q:]Q22Q=CQ!#9y3:2!#9y+!#K_$Q9LQ=NQ!#8h:!#7L%!#7X-!#6X'=[Q!#61&!#5r$!#3C$!~4O=mQ=nQ=pQ!}8Q=sQ=tQ=vQ!|<\=xQ!{h}A!{h^2kQ:V!#:9+:v!wk$!{L7Q!{A~!{A~!{AA!{:%!{4%g03_Z!{,-O3O8O8O<Q!1{+%!#<W&1FO3g054eS=}Q1x!$$m$67p+01G!,X?-p+02!,k/-p+025!,Kb0S=~p+01_f>f:Q<[!-I?%:4!1f7$>0Q2kQ;9Q2FO2S>1O2S>!$T|$!sM':2O2S>3!s4$]!sM&4O2S>5!#ro4P!#?A$>6eS>7Q>6Q9~Q>!-PQ&:6!tA&8Q>1O2g056DS>9Q>0Q>1Q!s<$!,7L+2k!,HQ/k!s=&:8!#Bm$0O2!/H$$!,KG'>:!,6a+1`Q1`!#=>%!tA%;O<Q:!tF$1O6!#>J%<h!#@t5=p+06<O!uj$<O2S>=!#>a$<i!#@l+><O1S>>O2S>?O2S>@!#r&><kQ>=Q>?!#@aS><Q>!1&5&>>!#@a+RO4S>AQ>!,K#&=_!#@V'=b!#@N$>B!#BN>=f!#@F1LO4S>CQ>B!#@FXD!#?q%O2S>DO1S>E!#>@+>DO!yi$F!#?H/BO2S>GO1S>H!sQ-G!sQ%I!#@FZIO2S>JO1S>K!s|-J!s|%L!#@F7O!u+%MO1S>N!s[-M!s[%O!#@F_!-^A$S>PQ!#@F'j!#sV4l!#sV6>Q!+P^_!-\_V:U!-}$/!sSA=;Q5|Q:T!#cc'!+O|D!~b&X!#=C$kQ=zQ:W!uo&!,5r~!,5r~!,5r9<[Q>5Q5NQ!#5Z+5!#5Z+!#6N$RQ>4O2Q>9Q>3Q>4Q!s7$!#5U=!#55-!,Y_$::!#5&%4O1O6Q!~q%!}}O>EQ>FQ>HQ!}%Q>KQ>LQ>NQ!|,\>PQ!{G~!{GA:R!{GH:t!{G\Q:V!{H%:v!{H~!{H~!{HF!#jC$g03nPS>SQ;;!,eE+=~O1O1O3eO!-#++!#@B$=~O4Q!#@]-8p+01H!,>71p+01fO!,n=->Tp+01Uf?f;!#@N+1UQ:]Q:^O2S>U!#={%VQ!#@Y$:]O2S>WO2S>X!#@Y+>U!}1&Y!wc$]!sM&ZO2S>[!#@Y$!#Ii$9~Q>X!t51aO2S>!0\q$S>]Q>W!}q&VQ>WQ!s7$!}qA>UQ>\!,PPc]!s%$c!,PP&dOBS>^!#@{%!#@p'W!~l$!#K}~!#K}~!#K}=!~lq!,Ih%tQ:uO3S>_!#;CTt!~zT1U!~r$!yc$`!#;N-v!#;N~!#;N~!#;ND[Q5N!|f-!}u'>\!}C&aQ>Z!|[&YQ>ZQ!s7$!|[G>^!#;N2Z!{`~!{`~!{`~!{`8!{R%!#;NP!{RU>`!#;N/v!#;N~!#;N~!#;NFQ!#;I$:]!#;I%>T!#;I5HQ:]Q>T!-:\>9oQ9qQ9n!$]~%5f4!-9'%3f2!,SC$1000Q9rf0!$#V'!-83,pB0137!s+$8!s+$9!s+$:S>b!tB:9qp!-7s:>cf0p+01J!#Vl2<!#Vl18!#Vl1>d!-/I%;4!#=m2hO!-7J0>eQ<[!v@,!t9$>d!,}c,1JQ!,}`->d!,|T%>eO4S>ff!#V{0S!#V{%geQ>gQ9~Q:5Q:7Q!,w0;!#Qj&!#U]6@p!$K='>iO2S>j!#m@'>hO1S>k!#Ue,iO1S>lO2S>mO2S>!,bM9>hQ>k!#T~&kO2Q>jQ>m!#UmTiQ>l!sm'l!#Um+UO4Q>n!ua;!#mm$>o!#oY->oO1S>p!#V1%q!u+:oQ>p!t='pO2S>r!#V<1OO4Q>q!#V9XGp+06F!tj%sO!,bb,>sO!,dV16EO2S>t!sK0tO!,dV\6LO2S>u!sv0uO!,dV96R!tr%v!sU0vO!,dVa!$H{%Q!#Uv'm!#Uv4o!,dV6!,sU~!,sUp!1$B$:2!{?$!~5'Lf0!#3';j!#Ir0!,sn,Q>bQ!#4E&L!$lr$Q>w!#3I/L!$m1'!s9-1U!tN$FQ9mQ;4!#3I&wO4S>xfG!#3I/U!#3I%yeS>zQ>y!,tD+!,s`%2!#K9%{O3S>|!sB4aO2S>}!,stR:cQ>{Q>}!#J?c!#AF%!#J?,!,s$;!1+^$S>~!#5S5Bp!$$+$O2S?0O2S?1!#3:+~O1S?2!#5S+?0O1S?3O2S?4O2S?5!#3M9~Q?!-2:&?!t#$6Q?1Q?4!#5VS?0Q?3!sp'3!#5V+WO4S?7Q?5!ug;!#3m$?8!#5Y-?8O1S?9!#5Y$?!/Fd9?8Q?9!t@'9O2S?;!#5Y1QO4S?<Q?:!#5\XIp!$Wt$O2S?=O1S?>!#3k+?=O1O2S??!#4j/GO2S?@O1S?A!sQ-@!sQ%B!#5hZNO2S?CO1S?D!s|-C!s|%E!#5n7T!u+%FO1S?G!s[-F!s[%H!#5t_!#5Q$S?I!#5w+o!#5w341!#do6?J!,sR|!,s9/RQ!,s-U!,r|%V!,r|~!,r|~!,r|C>|!#8G&]Q!#8G-N!,r|0p!2=C%!,s#44Q>{!+ig$212[Q>xeO4!/D#%[Q:4!sA/f!sA/!t8+I!#F62;!#F61!-fm+!,e77!tt2g!#F90!s$+4g056lp!$jt%1J!$y>%WfAf=g03n0Q21Q6LQ21!#JC%2ZQ2lQ2\Q2Z!/>>'!sK$!2ss&Q6K!sQ&7YQ2lQ6jQ7Y!$`Z+f!sM'!$`L%!/}^&=VO3S?!&vT$!/HC'6J!/~=+=V!04%$kQ?K!1;R'!#_6-f2Q2l!$Ze%?LO2S?M!/G7';9f!sV%!#_4'?MQ:2!#OF%]!sC%S?N!#x`4Y!#<@$?OeS?PQ?O!#7D:I!sh%Q!#:,5F!#:M+?RO2S?S!#7f+QO1S?T!#:,,RO1S?UO2S?VO2S?W!#7y9QQ?T!#7y&TO2Q?SQ?V!#:&TRQ?U!sm'U!#:&+[O4S?XQ?W!ud;J!uD%Y!#:&/YO1S?Z!#:&%[!u/:YQ?Z!t@'ZO!$982UO4S?\Q?[!#:#XMp!#G>$O2S?]O1S?^!#7y,!1gS$?_!#9%/KO2S?`O1S?a!sQ-`!sQ%b!#:#Z!xT$cO1S?d!s|-!2>m$?e!#:#7X!u+%fO1S?g!s[-!,6Q$?h!#:#^43!#:#%iQ!#:#&43!#:#45!#:#7j!$lH446!sv&k!$lH-47Q!$lH047!$lH/!s5&S?l!$lH,?m!$lH$!sC$!$lH$?n!~z';Q?lO2Q2YQ?!#y\&S?o!$lE'48!sw&peS?qQ?p!$_Zg!,#h0!,Su=lO4S?r!,L2Y!,>W95O6!#g4]8yQ=7!/yP2?s!$`6C!/YQ-O7O7S?t!$5D'!/ZZ_!,VB'5~O3O3S?u!t:0!uJK:!uJ4vO7!,,DR!,,212Xf3!#91/{!/{L$Q=!#Y+$?w!sD,!,WN$!$N8%?x!/{S-Q;8!/{T$O!,Wg5!s+$!#],$Lf0Q2kf^!#:~&1`f^f_f]O5S?y!u,$!/[VbfUQ2lfTf!-SE$?z!#;B-!1Tn$!sW$!$mY~!$mY~!$mY;?NQ5NQ!#=2$!#:R$!#97N?^Q?_Q?aQ!#8;P?dQ?eQ?gQ!#7?[?iQ!#6Y1?kQ?mQ?nQ?oQ!#4}~!#4},!#4mD!~hb!~O%!~$+:QO3S?{!~]Q:s!~]4|!~]d!~=+?x!}~%:!/t_$!~5':\!~5IQ!}th?z!#Ec-!}d~!}d~!}dF!#n+-f2Q?LO3e!#Ju&!#I]&!$]+'2f1O4S?}O3S?~Q2l!#JI+?}O3Q?~O2O3ei3S3Hx!-ea$Sp!$AF,!$nU,12\!$nU$12W!$hM&fQ6Np+03NO6O7Q2Sp+01JO1g058WS@0!$'g%;p+01K!%]x+6@O1p!$Ex%5WfBf>!#KG-!sN1Q1!,J&+6>O2O1S@1O2S@!/km+;9!sY1O2O2S@3!#Kk+@2!y--!sR74Q5NO2S@5!#Kz/T!#Kz$@6eS@7Q@!$Cv&>o!#Kc5A!sv%!st$8O2S@9!t>%>p!#K[+@8O1S@:O2S@;O2S@<!#k1>>rQ@9Q@;!#KSS@8Q@:!#J9%@:!#KS+VO4S@=Q@!#a@&>~!#K<'?2!#K4$@>!#`D>?6!#K+1PO4S@?Q@>!#K+XHp!#]X$O2S@@O1S@!#]Z,@!#]Z$@B!#J-/FO2S@CO1S@!#]/,@!#]/$@E!#K+ZMO2S@FO1S@!#]P,@!#]P$@H!#K+7S!u+%IO1S@J!s[-I!s[%K!#^,_!%5|%@!20o%p!/a_%!#K+10!#K+6@M!#K+5!#^W$S@N!#K+/2!#K+22!#K+0!s5%S@O!#K+,@P!#K+%2!#K+'@Q!#K++@OO2S@RQ2YQ@O!#K/&@S!#K/+!#MV%@TeS@UQ@T!/|Cu!s%-!,Ot:5fQ;h!,OS5S@VQ!,f47!s+-8tf8!,dp18!,e;%8O2O4O4!sF,!s+%!sB$7O2f8!0Gz,!s2-O4S@Wf2!s[0;j!sH/S@X!tC6;iO4S@YO4!0Hq+@Z!,f?C!$Z495!#?yT62Q:SQ66!#L^&6!,R;+!#?u?!,ck$;O2S@[!#dn+!,`~$62!sF'!2\?$!0I{+4Q;7O1S@\!|o%]!%;f+8S@^!,S^B!#N;_;l!#An$!#N,+?sO7S@_!,T|_@]!v]0S@`!,Us`!vH$@\O2S@aQ!,gy'@[!-#]/@b!,fm`5Q5|Q@a!su+c!sua6Q67!0,c,@d!su`8xQ:SQ!,n3+@e!#HAB9EQ?vO7S@f!,fu&!,Y5di3T4__x!$0M$Ti3U4__x!#G`$!#4X<8\!%68'!#7G$f4!#7D'f8O2f7!#7'-g!#SX,f6!0O{0!#T-$!|2$hO2S@i!sv&8!0[D$@jQ2kf7Q2lf6!,gU%S@kQ!2/B$8O2S@lQ;w!sZ&7f!sY$m!t=,!t[$S@nf9!t@+9!#Th$!#8:%o!#:+-!s+D!,[]HT!s+$Uf0!#:F%AQ37!#:D'!s3&1I!%$9&4AQ1`!#Db/k!#Db$p!#C~,mO1f?p+02op!&&[&jp!%kY%!%Z3$PO?S@q!xe$!#VOb!tF-c!#FM1aO!0r2$@r!#FJ8c!#Ev&s!#Vs~!#Vs~!#VsA@4Q5NQ!#H'$!#Er$!#D~N@AQ@BQ@DQ!#D&P@GQ@HQ@JQ!#C-[@LQ!#BH1@NQ@PQ@QQ@SQ!#@i~!#@i%!#@8,!#>3D!#;fD!#:jD!#:=D!#9RD!#8}D!#8PD!#7{D!#8r?!0@N$!#Y0+?|O7S@t!#8Ml!#8E$!#8=A@gQ@iQ@jQ@kQ!#6o$!#6c'@n!#6S$!#Y=/9!#Y=$!#6b%u!#6b|Q!#5Ig@r!#St8!#4|'v!#Z3~!#Z3~!#Z3J!#Wh1@1O3S@weO9!3fD$!#X\:O4Q!#Y%'<p+01L!#Y%;Cf?Q<[Q@3Q@5Q!$9Y$!$4c$!$3EN?>Q??Q?AQ!$2IP?DQ?EQ?GQ!$1M[?IQ!$0g1!#Q`$!#Q&&x!#Q`/3!#Q`23!#Q`0!#Pd&y!#A[-z!#Q`%3!#Q`+{!#Q`,y!#uf$@y!#Q]'|!#Q]+4!sw&}eS@~Q@}!#7r~!#7r/!#Oj-!#O{,!#Of$!#P?+!-7q+!2Wu+!#P+1!#P#$O4SA0!#8md!0PF`!0r,,2_O2!-1H$A1!#Mk7A2!#:#~!#:#n!#KQEA1!#KQ&A3!su+!#K2n!#9cJ!#w#,;z!#JN%@hO2SA4!#9|/!#Im%Q1Jf!2a^%3SA5Q!#IL~!#IL'B!#IL-B!#IL3BQ1`Q!#I:731p+05cp+05kp+05op!%-_%6PO?SA!$8,$!#:oZ!#HG~!#HG~!#HGI!#9/~!#9/~!#9/,@xQ@zQ@{Q@|Q!#7S~!#7S4!#6Xf!#5F~!#5Fp!#4q-!#GV~!#GV9!#4X1A5Q!#G-~Q!#3=b!#F`~!#F`~!#F`F!#FG1!#Ez6O4p+045!%\-&>!s'+=p+01!4;%$!%`k/VQ1\O2SA7O2SA8Q22Q1~g05:4SA9O1f8!%\,%A!%\3$kf0Q1W!%XA%W!#wY/V!#wY$A:eQA!0rP&?!3@D&<mO2SA!3@&%?9!#w?%<oO2SA<O2SA=!$Tg>?;QA;QA<!&17TmQ<o!&/r&o!#w7+XO4QA=!$Ca:!#uo$A>!$Ca-A>O1SA?!#wS$A!%>,9A>QA?!t=&A?O!$Ca2RO4QA@!#wXXJp!$H0'AA!$cI-A!0rQ$!%wx$!#w,YOO2SAB!s|0BO!$dv:!$6\$AC!sU0CO!$dva!#vS%Q!$B|'0!#vv$@R!#3T-!%LIy!#Gu@~Q:S!%xA,!#7T'!#k#?9Q!%xv-!%MEO!#D:$0f1O3Q2kQ6Af!$1:7!}@$p+047fP!-m,~!-m,~!-m,2!&AX%A8!-{t$UO6!}p$SQ1~QA9O1f0O2!$d`%!0ns$dO<!%oe2!#5I9!sg%O7g05;Dp!$QJ'p!%F<'p!$de'p!$sD'p+01N!sq'!#Uo$Jp+01Fp+01Bf}!&Hs$!&Ha6p!&H;$!&H^+p+02@p+02!sl$l!#io&1Zp+05hp+05gp!&dZ'f?fYf8f7p+04:!uO$,2sE!ta'6?p,2mE!u^'1N!uY%22p+05`f0O;p+05_fQfM!05?$f1p+05Xp+05Wp!'?3'p+05Tp+05Sp!'N|'p+05POmi3V3F!2r-$3Vi3W3Bo!s3%Wi3X3Bi!s3%Xi3Y3PM!s3%Yi3Z3ZQ!s3%Zi3[4ZQc!s4%[i3\4ZQa!s4%\i3]4ART!s4%]i3^5Henv!s5%^i3_4Hfr!{~$3_i3`6!sC$!0[V$`!%|X>212fi3a4MU5'!sr$ai3b3HA!sq%bi3c3MI!s3%ci3d3WM!s3%d!%}U@2[i3e3MU!sS%e!sS'1!sS<f4ZQb!sT%f!sT+1!sT;g3ZS!sS%g!tV+!sS<h3GH!sS%h!t$Ei4STK!sT%i!t%Ej3FR!sS%j!sSCfg!-KN+!tUEk2u!-_&$k!s~712d!sR-l2u!tR%l!sREm2u!0Br$m!sREn2u!%Yy$n!sREo2d!#y8$o!sREp2d!uR%p!sREq2d!uR%q!sREr2d!uR%r!sREs2u!%r{$s!sREt2u!%Y$$t!sREu2u!s2$3u!sREv2m!uR%v!sRC!yF+!|M:!sl$M!sl?212Yi3w4HA5x!sT$!&%w$vOCi3x3ZQc!~Z$x!sO$[i3y3ZQb!s9$!$E|$!t0%!s`%y!z|=i3z4ZQb!ss%z!s`-zi3{3ZQ!#4>${!tw7!sg'|3ZQ!#47$|!sf-|!s+$1!vFC!sL$2!sLH3!sLH4!sLH5!sLH6!wfC!&1aD3l!&1a~!&1aY44!#i,$!&1N042O!&1a241!&1aa3VO:eO9!u_=!0wv%Q9S!udE!1+C&7!vv&b!t/-!1{D44!4/:13!2Ou$3!4/:%3VO6ei3}3INA!z{$}i3~3Dpi!s3$~i403DpopB214!y%%!0{s$`f:!$r/'m!s8$Zf9!s8+!2/1/212Z!s0,!s@'f9f!$pZ&!13U%!t+-!2lb$d!+;v'4n2002!2m0$0102014112d!s7&00Q6QQ!24/$0Q7u!23M+7rQ7op+03Y!uc&CO6!#H#&!1~0$tO1f0Q44Q6QQ7u!%h0$!}r'!1~V%a!uad2!1hM%!s~2!uaeX!ua-M!xS0!4CW$3G!un&1!un3S!un/X!un,i413Hr'!x^$!245$_!s+$]!x^z_!u{e?!u{-<Q7:p+03!45y%2^!un3>!un/?!x^2!2Y>$^!x^t!s~&!uad6e!ua,6Z!x^/2e!2[&$b!un&L!un26`!un-6e!x^/23HHB!x^$2i435HAlo!xm%3i444Hout!s4$4i452MI!s2$5i463STK!s3$!v5$46i474ESP!s}$47i483!3;g%48i493HbdpB0149i4:3Hcf!s3$:!#9N'!1?N9i4;3Hcl!sS$;!sSC!s+$s!syE<3Htp!sy$<!#:v1!sS6=5Henv!s5$4=!sU?!vk%>3Lcw!sS$>i4?5Lcse!t9%?!tfE@6Labove!sV$@!sVEA5Lmon!|U$4A!sUEB6Ltrans!sV$B!sVEC5Lref!wB%C!sUED4Lloc!sT$D!sTEE4Lpo!v8%E!sTEF5Lpush!sU$F!wzEG4Lown!sT$G!sTEH5Lper!~G$4H!sUEI5Ls!xC'I!sUEJ4Lstk!sT$J!sTEK3Lmi!sS$K!z&EL4Hgo!t%%Li4M4Hw32!s4$M!vpEN3Ez!v@%N!sSEO5Hwant!sU$O!u;EP4Eai!t'%P!u<EQ3LRT!sS$Qi4R3LOW!s3$R!teES5USP16!sU$S!sUET4USPH!sT$T!u;EU4LO9!t&%U!sTEV3LOS!sS$V!sS'1!sS<W3HA!{2%W!t$EX3HA!s3$4X!vjEY3LK!xq%Yi4Z3LV!s3%Zi4[3CR!s3%[i4\3VS!s3%\i4]3SP!s3%]i4^4FR!sA&^i4_3Hf!~0%_i4`2Hr!s2$`i4a2H!#7t$ai4b2B!#41$bi4c2B!z|%ci4d2PM!s2$di4e2ZQ!s2$ei4f2Z!vH%fi4g2G!wW%gi4h3Hr!s{%hi4i3Hf!t<%ii4j4HA!y9&ji4k4Henv!s4$ki4l2FR!s2$li4m2HA!s2$mi4n3Hl!te%ni4o3Hl!tf%oi4p3H!/d_$4pi4q3Hf!tC%qi4r2!#:5%ri4s2j!s2%si4t3x1!wI%ti4u2!$P>$4ui4v2!1y5$4vi4w2t!yD%wi4x2t5!s2$xi4y2t!sJ%yi4z2t3!s2$zi4{2a!sn%{i4|2a!sb%|i4}2a!sb%}i4~2a!sb%~i502a!sb$50i512a!wj$51i522a1!s2$2i532t!s>%3i542t!s>%4i552t!u6$55i562!xA%56i571F!s1$!#XM$:i581!v8$58i593bs!v_$59i5:3bs!v_$5:i5;2p!s?%;i5<2p!s>%<i5=3mob!s3$=i5>3PM!s3%>i5?3Σ!tg%?o").
Qed.

(** size = 0, from the entry: the frame, malloc(want), in = it, malloc(want * 2), then [glA_z1]. *)
Lemma glA_z0 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "#Kp'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5p'6p'7g008GS10g008jS11g001`S12Q!s%1g002jS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig009HQ!tA$2ES1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g00:4S1?p-0pB1000g00:jS1@g00;_S1Af1O1g00=6S1Bf2!s2$>MS1Cf4!s2$AeS1Dp,2RTp,2Σf4g000JS1Eg00C7S1Fg00D>S1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00ETS1HQ19p,4addrg00F:p,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g00GMS1Lp,2mEOSO2f3O5g00H`g00JFS1Mg00JaS1Ng00AGS1OQ!tV%PQ1MQ!s<$K=S1QQ1Jg001BS1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg00KZS1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$L7S1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g00LSS1dg00M0S1e!yw$2spO2S1f!v04!wT$gO1S1h!s{%iO1S1jO2S1kO2S1l!t$%Q1QQ!sd&!}o$mO2g00MZS1nO2S1o!sL$Eg000dS1pg00O2S1q!sY$mO2Q1OO3S1r!sr'dg00ORS1s!|[,O2S1tg00PfS1uO2!uP+v!tK%!uP'R=S1wO2S1xQ!tn%yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2!tB$PQ20g00SSS21g00TgS22g00V:S23p,5nstepg00WMS24p,2Stg00XeS25g00YE!}J3O3S26Q1pO2S27g00ZXg00[lS28!sb$O1!}{54gopsp,5gfuel!~2$7S2!w^$Eg00];S2:f6O:f0!tz%!u'$_Q1~Q21Q22Q!tt,Q!to&Q27Q!sg&Q2:f:!sb%!sY$1MQ1cQ1}!sbK>!sb%!sY$1MQ1lQ1|!sbKB!sb%!sY$1MQ1oQ1{!sbKF!sb%!sY$1MQ1rQ1z!sbKJ!sb%!sY$1MQ1vQ1y!sbKN!sb%vQ1yg04RJ!zz%Q1pg022j!w|,g024<!#7692;O3!{<%2<!sf$MQ1NQ1Og02:W!sZ;=O2Q1NQ2=Q1XQ!#5+%2Q1TO1S2>O1S2?O2S2@O2S2AO2S2B!|d'2Cg!z<-2g02E:!s7,Q2;O3g02FJ!sK/O3S2C!}#&2=!#5`B!#4P5S2DO1S2EO2S2Fg02RV!uN;GO2S2HO2S2IO2S2J!}'%2<Q2J!wZKS!wZ$!sY%1MQ2BQ2I!sbKW!sb%!sY$1MQ2CQ2H!sbK[!sb%!sY$1MQ2FQ2G!sbK_!sb%FQ2Gp,5Hlawsg00^]Q22!sU$!vM+Cl!#=x%p,3envp,5framep,6clientO8!#:R$`5!sa83envO5S2K!sL%aP!sL@L!sL%bg!tR@O5S2M!sP%dD!ss:4S2N!sI%e\!uJKO7S2O!s[%g9!s[CO6S2P!sS%hQ!uK@Q!sL%ih!sL<!tO+6S2R!sT%kG!sQ&!sK$!sE&3S2S!sE%le!sE9T!sE%nD!sE9U!sE%ob!sE9V!sE$11A!vMB!xi'6S2Wg012_!uPD!sZ,7S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2d!{GKd!{G%KQ2d!|'$LQ2c!sbKh!sb%!sY$1MQ2MQ2b!sbKl!sb%!sY$1MQ2NQ2a!sbKp!sb%!sY$1MQ2OQ2`!sbKt!sb%!sY$1MQ2PQ2_!sbKx!sb%!sY$1MQ2QQ2^!sbK|!sb%!sY$1MQ2RQ2]!sbJp+01A!se%!s\$1MQ2SQ2\!seNE!se%!s\$1MQ2TQ2[!seNI!se%!s\$1MQ2UQ2Z!seNM!se%!s\$1MQ2VQ2Y!seNQ!se%!s\$1MQ2WQ2X!seNU!se%WQ2Xp,5HenvEg014?S2e!}vB7cl_livep,9cl_!}W$!#FL,p,1c!t6$p,2mEg015X!#<'47dblocksp,7i!s0%g016oS2fQ26p,1gO2S2gO6S2hp!#PZ%tp!#G?$@Q1M!tX'!t8/Q!sQ57S2iQ!#@p%:!s>$Q1HQ19g017Q!#>e$j!#4b$8iS2kQ25!tx%!#F^%lQ2lg003OS2mQ25Q1p!s?&ng019JS2o!s9%!#Qz'19jS2p!sj+f0O3O1S2qg01:GS2r!s@0S2sO4S2tg01:dS2u!#J-/2vO3i202pnpB0120S2wQ2hO3S2x!u#%<9S2yQ2n!wT/1cO1Q2vO3S2z!y$$y!u+%g01<RS2{O2S2|!w{11cO1g01=1S2}!tO1~O3S30g01>HS31g01>bS32Q2nQ2vO2S33g01?BS34Q!s<$!tV3O2S35!sA$lQ2hO2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<!zxNZ!zx%iQ3<!u]$jQ3;!seN^!se%!s\$1MQ2xQ3:!seNb!se%!s\$1MQ2zQ39!seNf!se%!s\$1MQ30Q38!seNj!se$!s\$p,6HcallEg01?YS3=!}:/2mE!{t'loO5!yK%@nS3>!#<[$!sE$loQ1fO4S3?Q!#Jg%!#QZ$xQ1fO2S3@Q!#LF%rO2S3AO2S3BO2S3C!u#No!u#%?Q3!#H`$vQ3B!seM23!se$!s\%1MQ3@Q3A!seN7!tL%!s\$!uB'!seN;!tL%oQ1rp+01H!#3xBfRO8g01B>S3D!w-'O2p,4Hstk!v|'QQ1jQ1wO2p,8stack_ofg01LgS3E!|G%F!sQ/!sL1PgS3GO1!sc0Q!s^'H!s^19c!s_,5<iS3I!s_;J!s\-;init2_!sJ$!sT9KO2S3LO2S3M!#L]$3FQ3M!vuN!#=L$!s\%1MQ3HQ3L!seN!#=L$!s\%1MQ3JQ3K!seN!#=L$!s\$p,4Hres!sl$1p,5f!u^%GO!s3-!uk&N!vz'Op,5cr!sN'O2S3O!w=-Qg01R@S3P!#RC,!s%_8O!#^=63Q!s=7O1S3RO1S3SO2S3Tg01R]S3Ug01T0S3V!t{%W!u52!s5,!u_&XQ31Q34g01UOS3YQ!s%$g01UnS3Z!t3%[O1S3\p,5lv!u~/]!s8,!sr&^O2S3_O2S3`O2S3a!w/$NQ3`!wuN!#WY$!s\$p,3Hb!wO%!wR+3crAO2S3bQ1`!s4%!s+$!z]$cO2S3d!xI$3lvA!s+$!s?$eO2S3f!t\$dQ3e!t\N!#T[$3d!sb$bQ3c!seQWO:!#kE$f0!se+!uL$Z!yZ,3W!uL'!u@,g!w[%Q3\!uA%O2S3h!uF,iO2S3j!tb$gQ3i!t_N\!uF%gQ3ig03=US3kQ1pQ3UQ3VO1Q1p!{?+Q3Tf0!tb&!tj-i211zpB0121f1Q3Sg05>FO6!s]/Q!zO%l!sa3g04T3Q2kQ2nQ2n!uw&2r!#B3$f0O3S3m!#d;&3ng01CPS3o!t$'Jg02SmS3pO2S3qQ2p!s^/rO2Q1`Q3mQ1JO2O2O2S3si222iv!tz$2S3tg01CjS3u!#Et&!#CK%3?f!#F-Fp,1gO6S3vO3S3wO3p,4HAl!tl$3q!u+&Q1f!#B]$E;Q1:!#ER$f0O2S3xp,2s!s@$W!s0$O1O4!#E}'spQ3xO3g01G8S3yQ1Qf1g01HRS3zQ1iO1S3{O2S3|g005@S3}!up$fO2S3~!#`\$f1Q1fO3S40eQ40g01I0S41Q3i!v['!#mj$!#mz$42g01IWS43!yr&1O2S44Q!s6&L!s6%5g01J7S46Q2{!y8$1Q43Q1`g01J\S47Q3hQ44g01K>S48Q2{!s%&1!w^&g01KdS49Q43!s%&1Qg01LDS4:Q3\Q42Q!u?%42O2S4;!tZ%Q!tc,!sE'!tt0<OB!ts%!t|-!sO1!u5&=O<S4>f6O4Q45Q41Q3NQ1`!sK$!#8D,O1S4?!s;0E!s;%@O2S4AQ!ut4Q47!sg0Q4?!tM'?O2!sm0Q4@!sA'!st$BO<S4CfFO4Q4A!t`$8!t`%Q33O1S4DQ1Q!s4$5O1S4E!s1$6O1S4FO2S4GO2S4H!t_8Q33Q4D!t:'DO2S4IQ37Q4GQ!w_7Q!wZ1Q4:Q35Q4E!sg'EO2S4JQ36Q4F!s:'!tQ$KO!u9$LfjO4Q4H!u9$!#42&45O2S4Mg01OXS4N!#4E%!s?$g01PAS4O!s:$gQ3}p-0Q3gO2Q1E!s1%Q3gO3eO3Q4>O6!#5t$O4S4PQ4M!t3$!#5`$2Q2|Q2~O2S4Q!#=D24Rg01N@S4S!~f%!vh%4QO1S4T!wF&U!s9$S!sV%V!vh94RQ4U!vTK4QQ4T!v@'TO2S4W!xo44BOBQ4S!tI'!zi+!tW+XO<p,4HfkEO4S4YQ4V!ui$!#:J&!zq&!{x&!{I1ZO2S4[Q4N!#:s%3dQ4ZQ4O!s5$d!w/'d!w/,dQ3d!w/&!{>8!}734<!|z54=O<!wk&NO4S4\Q4[!u$$aQ1MQ4A!u-$O!s+$X!wP'2!|p%!#>{,1S4]O2S4^!s@0!}2&_O2S4`O2S4aO2S4bO2S4c!u]$NQ3`!|K$bQ4C!s8$OQ3_Q3OQ4a!uo$!s%%!uo%O!uo,OQ3O!uo&NQ3XQ3^Q3XQ4`!sZ$X!s%$!sZ%X!sZ,XQ3X!vK=Q3]Q4^!|nL\!u{$;!u{0Q4]!x}']O2OB!u~0Q4_!sC'_O2O<O6O6O6!#F=%O4S4dQ4cg01VMS4e!wc+1`Q1O!y<2fQ4e!#3O%g!sG'!~,$hQ4e!zS%!s]'!zS+iQ!s{&A!s{3!#7,%j!sG$!w~2k!sQ'!x/$l!sI%!#6U0m!sI'!}H$n!tP$!}[$o!s?'!|V$p!u&$5O1S4q!s?'EO2S4r!tF0!y`&s!sI'!yi$t!tF0!sI&u!sI'?O2S4v!t,$3O1S4w!s?'DO2S4xg01W2S4yQ1JQ1RQ1!tQ$zO2S4{!sO&1JO2S4|!s]'z!#3v%OQ1qQ1J!s7$S4}O2S4~!#D#$!s+%S50g01WcS51Q1YQ1]O2S52!#vF$Q1YO2S53!so']O!s?+^O2!sf'4!s/'5!sN'!s\$6g01XKS57g01XgS58!t,%f1O3pB0000i232HapB0123S59Q56Q57!si'^O2S5:!tw+!sI$;Q4yfG!$$Z%`Q1OfG!u[,mO2S5<!ui+fI!s9$!tt'!s+%Q!uZ&RQ18O1S5=O2S5>Q!uW+5=!uW,XQ1Y!s7$S5?!ub,@!s/'A!t}&!uM%5=!uM,!uG'B!uG0!sk,!uD'C!t\&2?O2S5D!tT,2?!tT+2@!tI,E!s/'F!tI02?!tI5G!tI02@O2S5H!tL1If1Q3}g01YKS5Jg01Z1S5K!x+'O2Q53eS5LO1S5MQ5Ef4Q!s3%NQ5@f8!s3&OQ54!#3d'g003fS5Pg01ZRS5Qg01[>S5Rg01[jS5S!#BX$\SS5TQ1pQ3YQ3\O1S5UO2S5VQ!sG$Q!sB&[O2S5W!s4'ZO2S5XO3S5YO3g01]<S5ZO2g004FS5[Q5QO1!s?%hS5\!s5$g01^HS5]!sz$!s+3g01^fS5^Q1pO1f3g01_DS5_Q1pf3O2S5`O4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S5aO4O4f1!sU,g01_bS5b!s5$g01`@S5cg01`dS5d!s;'aOS5eg01anS5fQ5fg01bNS5gg01bnS5hQ!sQ&Q5eQ!sG$Q!sB$cRS5i!u8%d=S5j!s1&`S5k!wK$gO2S5lg01eCS5m!s9$RQ3QO1S5nO2S5o!vE$efS5pg01fMS5q!uO$!sd%!us$rQ!s_&jO2S5sO3S5t!uK$g0S5uO7g01gPS5vQ5fO1Q5c!tx7Q!u79Q!u2$Q!u,$Q!t7,!}p$wO3S5xQ5p!s<'!#WW`3RO1!s$KS5yO2S5zO4Q5uO7Q!uR`!u3%bO2S5{!uD$l!s}nOO2S5|g01h2S5}!w}'!um+!#M^'5~O1S60O1S61O2!tO2g01hYS62!tTV|!uH$!x,13{O2S63O3S64!t8+!sl?64Q5}g01i=S65!uS-YO2S66Q19O3S67!sq&O7O8!s$%g01i`!s},gO2S68g01jBf0f2!#4z$k4S69g01kTS6:O2Q1EQ!s6$l4f0f2O2Q6:O3dg01l`!vn%f1O3O4S6;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9S6<Q!#B^'1`Q1Qf1Q!}C$6=Q1df0!|w$!#J:&f1!#:|$5y!s8&bf3O2S6>!#8^$f5O2!#\_'Q1Qf4!wE&!#9$%6?Q5?!#;;2!s+2127!s+$8!s+$9S6@f0Q1J!#g[$Pp+02bp+02kp+033p+03;O7i2:7__arith!uv$:i2;8__sat103!s8$;i2<!s8'0!s8$<i2=7!s8$98!s7$=i2>!s7&7!s7$>!s='?!s=&9!s7$?!se'@!sw'1!s8$@i2A!s8'2!s8$A!tI'B!s>'4!s8$Bi2C5cstr!sw%Ci2D!s5$!tV%Di2E!s5$!tT%Ei2F!s5$6!s5$Fi2G!s5$5!s5$Gi2H!s5$!t$%Hi2I!s5$!ul%Ii2J!s5$!t^%Ji2K!s5$!u#%Ki2L!s5$!v/%Li2M4cstr!s4$Mi2N5Hres!sC%Ni2O4HbN!s4%Oi2P5HfkE!s5%Pi2Q4HbZ!s4%Qi2R5Hbd!sC&Ri2S4Hfk!s4%Si2T4Hlv!s4%Ti2U7heq_us!{-%U!yT,3|!yJ%3|!yJ&e!|?%1pQ1eQ19!#[j$!sM$O2Q3|O!#^^$lQ2wQ1EQ5\Q2lO1S6Af1Q2hO3Q2mQ2nQ!#z$&Q1JQ1VO4S6B!#xW$6C!zA%fq!}M$AQ5[!sh&D!#yF$6EQ6EQ3kQ6AQ6D!sH$\Q2lp-0f0Q57g03>1S6Fi2V1ln10112V0002!s%$!s#$i2W1e!}+$Wg03>NS6GQ2hf0O6Q6Fg03>jS6HQ6Cf0O2i2X2H!vC%Xi2Y1H!s^$Yf0O!~2%YQ2lQ6A!uK2!#`$%Q!#|H-1O3O1S6IQ!#|C-1O3S6JO4!uq&K!vY+!s@%L!uy'PQ2lf3f2O3!vb%!s=/4f3!s=&g03?IS6M!v8$A!v8+Q6Af0f5f0i2Z1p!v1212Z12V!v+%!sw&5f4!sw$!v0$!t8$f4Q3vO3Q!t%%!uh%!t%%2lf0f7f1!s|E6f5!s|%1!s|%2lf6Q2o!v&+Q1IQ3pO4S6N!uW%2lf7Q6NO3f0!s5&8!s5$g03A:S6O!tV$NQ2l!tr&9!tr$S6PQ!vf/;O3Q!yi$12X!s+$Y!#58&012Z!sa&8!sa$f0Q6PQ6OQ6AQ3v!xDH!t_$O1!xB/!s9%!x@'QQ6L!tN4012VQ6Q!|6,!tL$1i2[2H!#8k$[i2\2H!yy%\f:f0O!#3|$[!s8$Xf9!s8+X!zO/2!s00!sd&0f2!#Ip%12\!sf%!sZ%!tW%i2]1x!s1$]f3f2f1f0O4n2002!x>%0102014112]!s7&00Q6A!vX&0!zN%!}k'!uR&2hO1f0Q3}!vc$hO2!ta'Q6Cg05?dS6RQ2=Q!#f{'3!#f{$6SeQ6SQ!#fv$45Q4>f8!#d,-4AQ4CfH!#b^-4HQ4Lfl!#`^%!#_W$!#\r$!#Zv$dQ4cQ!#V_,4fQ4gQ!#V9,!#V%04jQ4kQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4tQ4uQ4vQ4wQ4xQ4{Q50Q52Q55Q59Q!#Q-$I!#Q--IO2Q!#P{-K!#P{7DQ5FQ5GQ5IQ!#M[$5!#MN$6T!#MN%!#L&%Q!#K{%!#Ju%1O2S6UQ!#J`%!#D^Xr!#Gp+2E!#D1'S6V!#E]+!sfK!#HX$2DO1O1S6WO2S6X!#B|&8Q68Q6;!xs$!#;h$!#;}$6!yG$7!#A&$f0!tR$S6YQ1`f1Q6W!#Ri/7f0Q2=p+02QO!#<6$:!s+$@!s+$=!s+$>!s2-!#>^%!sJ-!#>F$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#;r'3UQ2=O1S6ZQ3SO3Q6RQ3PQ2=!#FN%[!{r,4!{r&\eQ6\!{r09!{r5I!{r5m!{r~!{rRJ!{r/J!{r2L!{rHQ!{k+!s%+5PQ5Qg05ABS6]Q5XQ5R!#Ul&X!#Ua&YQ5UO1S6^O2S6_O3Q5Z!#WT$!#U\&!|Z,!#UR8Q5`f4!#U2,!s22!sO/!#UD%4!}M&4O2S6`O4S6af4Q!#UN4S6b!}jC!}5/!~4W!#OV$6O2S6c!}W$!#Tl$lQ5sO3S6d!~E+e!t6a{Q5pQ6c!su+f!sua|Q!#Qc/;Q!#QV$gO1S6h!#4K,i!#4KGg03j:S6!#Q<&66O3S6k!u$$!#4F+!s$%!#4L@!s+$8!s+$9i2^4__x4!s4$^Q!zU/!#4e$3Q1df2!#Xd$6lO2S6!#gX$b!y-%n!#N_%!wb$!#|i$Pf4!~c$!#5F0!#NOC!s+$^!#NR-!#5t%Rp+02o!#NU,!#L=$!#6'~!#6'u6[O1S6pQ3S!#Cx$XS6qp+02hO1Q1?g03BNS6r!$>>,+02j!se$FQ!$qI8p+03:p+039p+038p!$qR'Q1Kp+037p+036p+035p+034!v`+2p+031p!$q0Up+030!wU'2np+02mp+02lp+02kQ!$q=,S6sp+02ip+02eO6Q!$t$-g03CcS6t!uY%!u}%iO1O2Q!s[&O5Q3k!$&g'1:!sd0Q!s_%lf2!v}&!v>+f0!v;1<!yE$!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2_2sp!}0$_f0!$,r%7O2S6uf6!vR2!ul&kf1!ul3Q6u!um1!uh&!u[$!um3!uh>!u4$!umZ!y/=!um3jO5g05Anp,1gp!$4s,kp,4Hsz0!#>u+8!#>u%veQ6v!#>u/=!#>u4M!#>u4q!#>u~!#>uPN!#>u-N!#>u1P!#>uMp-0Q!#Ge5!#G[D!#c|Z}Q5r!#:E'wg03j]S6x!s[7f3O6O7S6y!#:j'6w!#:#Bi2`4__p!#O}$`!uS&1!$nJ%f0O2S6z!{W%!s7$1O2S6{!#963`f0Q2A!#8{%^O!#]8$!#8l~!#8lig03E3S6|!~C'AF!$>&&p,5Hnobsp,2Stg01m?S6}!#T?$O1g05CPS6~Q!$wVBQ2=O6S7!~^$EQ!sg,!$?,$1@!$?I<!sR,Q!t6G6[O6S71f1!t36g04PjS72p,1gf5f2f1Q2:f0O6i2a2c!#Us$ai2b2s!s2%bi2c2po!s2$cf0O:i2d2c!y8%di2e2s!s2%ei2f2pi!s2$fS73!#;z'lf!#5v2!#6V$8O2!#8l~!#8lmQ1Fg02G]S74Q1:Q6}!%2#&5O1O1S75O1!{j%S76Q76Q!sM%1:!s/~!s/J5\Q75O1S77Q77!~#$EQ1FfAg03FJS78g03GZS7!#e9%g005ZS7:O2S7;!#eL%1QfJ!#lI$7<!ww/!%2O$Q1K!sN+!$+>&!#rc-!tJ$=O1S7>!#u8%7?O2S7@O2S7A!sa&2=O2S7Bf<f;!%2g+!s}=<O1S7CO1S7D!sz$2S7EO2S7F!xn,!sc:Z!#vf%2S7GO2S7H!um'3HjS7IO2S7Jf5!sc+g03J9S7KQ7EQ42O2Q7IO2O2S7L!yb-!t9,7KQ7G!sO1Mf4!#^0$OOp+03@!t>'5DcS7NO2S7!s>$?Q5vQ1:O1S7Pf@g03L0S7QQ22O1O7O3Q1Mg02o8S7RQ22f@Q7<g03MJS7Sf0!|8,!{jX,2raO>S7TO4Q1MQ3>!t0$!$]]$7<!s;%!tE'1Jg030LS7Ug026ag0284!#4041gO4S7VO1S7Wp,3nxtg02XOQ!s9%Xg02[9!s\;Yg02;j!sD;Z!#dM35\Q1pO1g02me!s\;[O3O1S7\Q1OQ2=p,3inpp,4outpg021U!s^;]p,3howp,5startp,3eofp,4pastg02_3!s_;^g02`G!sD;_p,3rstp,4skipg02dE!sQ;`g02=;!sD;ag031_!#8P5!$ml$1gO5S7bg033!tx8!u@$d0O5S7c!s2%1OHS7dO4S7e!xd/7@g035]p,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S7fO4S7g!zs$3NcS7hQ5P!#qF0dfJQ1jO2fJO4Q5[Q2nO1S7iO3p,2mEf@!{Y&3P5S7j!$a%&!s=$3D!tc$!|l%k!$Q;$!s$%i2g1jpB012gO2i2h3t6'!s5$hO2i2i3t5!s5%iO2i2j3t4!s5%jO2i2k3t3!s5%kO2i2l2x!#T@$lO2i2m3a7!sC%mO2i2n3a!t#&nO2i2o3a!t#&oO2i2p3a!t#&pO2i2q3a!t#&qO2i2r3a2!s5%rO2i2s3a1!s5%sO2i2t3t!sD&tO2i2u3t!sD&uO2i2v3t0!s5%vO2i2w2m!s4%wO2i2x3ms!s5%x!#I1$+02if0Q1F!#<h79!#<h2=!#<m,!#<h2:!#<mA!#<hY3!#<m;!#<h+f0O3Q3k!u75:!u73>!u<-!u73;!u<B!u7Z4!u<<!u7,Q1Fg03QGS7lQ22Q1FQ74Q!#>b~!#>bV!#>Z2Q78Q79Q!#>@-M!#>@%m!#>@87AQ!#=U3!#<}/7HQ7Jf5Q!#<$0!#;e2CQ!#;U$BQ7Pf@Q!#;H0!#4>+mQ!#:L8m!#:L%!#4l$g!s+$!#4&6M!#4&$MO4Q!#3z0!#3W0!|]$g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&wO2S7!$zM$xS7of0O3i2y2ms!s9$yg05F9!#Kt+Q1JQ!#<c&Q7XQ7YQ7ZQ7\Q2=Q!#:n?Q7^Q!#:81Q7`Q7aQ7bQ!#8n'!#8I@p+02ep,3HA8p+02a!%QI$:!wc$!#<d/p,2ni!#^}&!}zCp!}w~!}w<!$wq%5HartEp+02Mf7fl!#XW+:!#XW$7peS7qQ7p!#XZ/?O4S7r!#X]2OO4S7s!#X`2sO4S7t!#Xc~!#XcN!#XF$S7!$O/%fP!#Xf1R!#Xf5S7v!#p`A!#yP3!#o9$a!#no/7w!#y[f!$D0-!%T\%2S7x!#nR$7y!#Y,&7z!#X`'7z!#kaHS7!$Vz'`f0Q1df1!$;4+f1Q6lO2S7|!#jh4S7}f0fV!{l%+035!#X\~!#X\pp+0!s'%]!$kM%g03Sm!#Xj-!%%K+!|9%O5p,5Hheadp,3HzsQ!|+%!{t%!{d%!{T~!{TO7uQ!zwA!#`_k6w!zyE}Q!$Dm$66Q11Q2>O1O3!$Dd'S7~!zm,~!zmCS8!#`A&6zQ1Nf0Q2@!ze%MQ6{Q1Nf1!s8&!zj/S81!$%1'`O!$%1~!$%1of^p$1Df1!$3q$!$37'yQ1@!#kq6mf3O!#Bc~!#Bc~1QfK!#Bc$82!#Bc~3A!#Bc%@!#Bc?82!#Bc882!#BcIK!#Bc$K!#Bc~!#Bcm!s-$xf0O5g03UnS83!yt4nf4!yt~!yt~!yt%L!yt&4!yt~03B!yt&A!ytA4!yt:4!ytJL!yt%L!yt~!ytv1f0O!yL%F!s%$MQ7of0O1!#4z6o!$SG$!x=$0O2S85f2O5!sq&yO2!sm1n!si630f6O2Q85f3!s_,!#n@G!#o#&73f!%>H%!t4%!{^~!{^}O!{^&6!{^~03E!{^&D!{^A6!{^:6!{^JO!{^%O!{^~!{^o!zT72f8!zT%5O!$[i%!yn~!ynjB!yn6P!yn&7!yn~03F!yn&E!ynA7!yn:7!ynJP!yn%P!yn~!yn~!yn$3f9!#6/'1O2S88f6O5!#5FR!%L%$!zP~!zPjD!zP6R!zP&9!zP~03H!zP&G!zPA9!zP:9!zPJR!zP%R!zP~!zPp!yI~!yIjE!yI6S!yI&:!yI~03I!yI&H!yIA:!yI::!yIJS!yI%S!yI~!yIm!#4q67f=!#4q'5O2S8;f:!#4qT;!%L\,!zN~!zNdG!zN6U!zN&<!zN~03K!zN&J!zNA<!zN:<!zNJU!zN%U!zN~!zNg!y8~!y8bH!y86V!y8&=!y8~03L!y8&KQ7PfA!y89AQ8=!y82A!y8&=!y8&!sN&1JQ7d!s917@Q7fO4S8>!yU<V!yU%V!yU0A!tP&!$%l+A!$%l'AO2S8?!yq/!ys~!ysH!#5;6;fA!#5;'9O2S8@f>!#5;T?!#5;,!zx~!zx[J!zx6X!zx&A!zx~03N!zx&MQ7PfC!zx9CQ8A!zx2C!zx&A!ze/C!zx5C!zx'!zu<X!zu%X!zu0C!zu4C!zu+C!zp1!zr~!zrB!y\~!y\YK!y\6Y!y\&B!y\0@!y\rO!y\&NQ7PfD!y\9DQ8B!y\2D!y\&B!yI/D!y\5D!#5V+C!y_<Y!y_%Y!y_0D!y_4D!y_+DO2S8D!yb~!ybL!#5N6?fE!#5N'=O2S8EfB!#5NTC!#5N~!#5NL!zg2M!zg6[!zg&F!zg0B!zgrQ!zg&PQ7PfF!zg9FQ8F!zg2F!zg&F!zT/F!zg5F!#5EC[!zd%[!zd0F!zd4F!zd+F!#5E~!#5EF!yK~!yKPN!yK6\!yK&G!yK0Cf?!yKpR!yK&QQ7PfG!yK9GQ8G!yK2G!yK&G!y8/G!yK5G!#54+H!yN<\!yN%\!yN0G!yN4G!yN+GO2S8I!yQ~!yQD!#5+6CfI!#5+'AO2S8JfF!#5+TG!#5+~!#5+C!zV2P!zV6^!zV&K!zV0EfA!zVpT!zV&SQ7PfI!zV9IQ8K!zV2I!zV&K!zC/I!zV5I!#4{C^!zS%^!zS0I!zS4I!zS+I!#4{~!#4{>!y:~!y:GQ!y:6_!y:&L!y:0FfBf>!y:nU!y:&TQ7PfJ!y:9JQ8L!y:2!$}7$Q8L!y#/J!y:5J!#4j+M!y=<_!y=%_!y=0J!y=4J!y=+JO2S8N!y@~!y@<!#4b6GfM!#4b'EO2S8OfJ!#4bTK!#4b~!#4b:!zE2S!zE6a!zE&P!zE0HfDf@!zEnW!zE&VQ7PfL!zE9LQ8P!zE2L!zE&P!z2/L!zE5L!#4YCa!zB%a!zB0L!zB4L!zB+L!#4Y~!#4Y6!y%~!y%>T!y%6b!y%&Q!y%0IfEfA!y%,=!y%cX!y%&WQ7PfM!y%9MQ8Q!y%2M!y%&Q!xn/M!y%5M!#4H+R!y+<b!y+%b!y+0M!y+4M!y++MO2S8S!y/~!y/4!#4@6KfQ!#4@'IO2S8TfN!#4@TO!#4@~!#4@1!z42V!z46d!z4&U!z40KfGfC!z4,?!z4cZ!z4&YQ7PfO!z49OQ8U!z42O!z4&U!yy/O!z45O!#47Cd!z1%d!z10O!z14O!z1+O!#47~!#47-!xp~!xp5W!xp6e!xp&V!xp0LfHfD!xp,@f<!xpa[!xp&ZQ7PfP!xp9PQ8V!xp2P!xp&V!x]/P!xp5P!#3~+W!xs<e!xs%e!xs0P!xs4P!xs+PO2S8X!xv~!xv+!#3v6Of!%@7&F!#5X$YfR!#3vTS!#3v~!#3v$!y{2Y!y{6g!y{&Z!y{0NfJfF!y{,Bf>!y{a]!y{&\Q7PfR!y{9RQ8Z!y{2R!y{&Z!yh/R!y{5R!#3mCg!yx%g!yx0R!yx4R!yx+R!#3m~2p!#3ey!x_2Z!x_6h!x_&[!x_0OfKfG!x_,Cf?f;!x__^!x_&]Q7PfS!x_9SQ8[!x_2S!x_&[!xL/S!x_5S!#3\+\!xb<h!xb%h!xb0S!xb4S!xb+SO2S8]!xe~p!#3T6SfY!#3T'QO2S8^fV!#3TTW!#3T{!yj2\!yj6j!yj&_!yj0QfMfI!yj,EfAf=!yj_`!yj&_Q7PfU!yj9UQ8_!yj2U!yj&_!yW/U!yj5U!#3KCj!yg%j!yg0U!yg4U!yg+U!#3Kz!xN~]!xN6k!xN&`!xN0RfNfJ!xN,F!#8u%!xN\a!xN&`Q7PfV!xN9VQ8`!xN2!$lk$Q8`!x;/V!xN5V!#3:+a!xQ<k!xQ%k!xQ0V!xQ4V!xQ+VO2S8b!xTw!#326Wf]!#32'UO2S8cfZ!#32T[!#32r!yY2_!yY6m!yY&d!yY0TfPfL!yY,HfDf@f<!yY]c!yY&bQ7PfX!yY9XQ8d!yY2X!yY&!yF0X!yY5X!#3%Cm!yV%m!yV0X!yV4X!yV+X!#3%r!x=u`!x=6n!x=&e!x=0UfQfM!x=,I!#8B'!x=Zd!x=&cQ7PfY!x=9YQ8e!x=2Y!x=&e!x&/Y!x=5Y!~p,f!x@<n!x@%n!x@0Y!x@4Y!x@+YO2S8g!xCo!~h7[fa!~h+!t@$hf^!~hU_!~hj!yH2b!yH6!&=V%8i!yH0WfSfO!yH,KfG!#ER%!yHZf!yH&eQ7Pf[!yH9[Q8i!yH2[!yH&i!y5/[!yH5[!~_D!&FM$fp!yE0[!yE4[!yE+[!~_k!x+lc!x+6q!x+&j!x+0XfTfP!x+,L!#7g,!x+Xg!x+&fQ7Pf\!x+9\Q8j!x+2\!x+&j!wq/\!x+5\!~N,k!x/<q!x/%q!x/0\!x/4\!x/+\O2S8l!x2g!~F7_f!&;t&Ff]O2S8mfb!~FUc!~Fa!y72e!y76s!y7&n!y70ZfVfR!y7,NfJ!#DU'!y7Xi!y7&hQ7Pf^!y79^Q8n!y72^!y7&n!x|/^!y75^!~=Ds!y4%s!y40^!y44^!y4+^!~=c!wscf!ws6t!ws&o!ws0[fWfS!ws,O!#74-!wsWj!ws&iQ7Pf_!ws9_Q8o!ws2_!ws&o!w`/_!ws5_!~+,p!wv<t!wv%t!wv0_!wv4_!wv+_O2S8q!wy_!}|7cfi!}|+aO2S8rff!}|Ug!}|X!x~2h!x~6v!x~&s!x~0]fYfU!x~,QfM!#CX+!x~Wl!x~&kQ7Pfa!x~9aQ8s!x~2a!x~&s!xk/a!x~5a!}sDv!x{%v!x{0a!x{4a!x{+a!}s[!wbZi!wb6w!wb&t!wb0^fZfV!wb,R!#6Y-!wb76!wbBm!wb&lQ7Pfb!wb9bQ8t!wb2!'mh$Q8t!wO/b!wb5b!}b,u!we<w!we%w!we0b!we4b!we+bO2S8v!whW!}Z7gfm!}Z+eO2S8wfj!}ZUk!}ZO!xm2k!xm6y!xm&x!xm0`f\fX!xm,TfP!#B[+!xm78!xmBo!xm&nQ7Pfd!xm9dQ8x!xm2d!xm&x!xZ/d!xm5d!}QDy!xj%y!xj0d!xj4d!xj+d!}QS!wQQl!wQ6z!wQ&y!wQ0af]fY!wQ,U!#5~-!wQ79!wQ55!wQ-40!wQ&oQ7Pfe!wQ9eQ8y!wQ2e!wQ&y!w>/e!wQ5e!}@,z!wT<z!wT%z!wT0e!wT4e!wT+!|>${!wWO!}87kfq!}8+iO2S8|fn!}8Uo!}8F!x\2n!x\6|!x\&}!x\0cf_f[!x\,WfS!#A^+!x\7;!x\57!x\/2!x\%41Q7Pfg!x\9gQ8}!x\2g!x\&}!xI/g!x\5g!}/D|!xY%|!xY0g!xY4g!xY+g!}/K!w@Ho!w@6}!w@&~!w@0df`f\!w@,X!#5K-!w@7<!w@58f4!w@,3!w@&2Q7Pfh!w@9hQ8~!w@2h!w@&~!w,/h!w@5h!|v+90!wC<}!wC%}!wC0h!wC4h!wC+hO2S91!wFG!|n7ofu!|n+mO2S92fr!|nUs!|n=!xK2q!xK5p+01@!xN%93!xN0ffbf^!xN,ZfV!#@d+!xN7>!xN5:f6!xN,5!xN&4Q7Pfj!xN9jQ93!xN2j!xN%93!x;/j!xN5j!|hC!u`%1jO2!s0$!xQ0j!xQ4j!xQ+j!|nC!w8?r!w89A!w8&!%J[0gfcf_!w8,[!#4|-!w87?!w85;f7f3!w8'6!w8&5Q7Pfk!w89kQ9!%J[2k!w8&4!v}/k!w85k!w8GA!w8+A!w80k!w84k!w8+k!w8A!|X643fy!|X+qO2S95fv!|XUw!|X4!x=2t!x=9C!x=&!%G:0ifefa!x=,]fY!#?s+!x=7A!x=5=f9f5!x='8!x=&7Q7Pfm!x=9mQ9!%G:2!'Q4$Q96!x&/m!x=5m!#5w+7!x@?C!x@+C!x@0m!x@4m!x@+mO2S98!xC9!w,6u!w,9D!w,&!%=#0jfffb!w,,^!#4X-!w,7B!w,5>!#4X$!w,%9!w,&8Q7Pfn!w,9nQ9!%=#2n!w,&9!vr/n!w,5n!|DGD!w&+D!w&0n!w&4n!w&+n!|D9!|<77f}!|<+uO2fz!|9U{!%5l-!x%-w!x%9F!x%&!%;_0lfhfd!x%,`f\!#?,+!x%7D!x%5!#iS$4!x%%;!x%&:Q7Pfp!x%9pQ9!%;_2p!x%&:!wn/p!x%5p!|0,;!x+?F!x++F!x+0p!x+4p!x++pO2S9<!x/1!vt,x!vt9G!vt&!%1s0mfife!vt,a!#4$-!vt7E!vt5!#xs$5!vt%<!vt&;Q7Pfq!vt9qQ9=Q7Sf1p!&;ef!wc/!'\u$Q9!%2b/q!wc5q!wc,>!wc?G!wc+G!wc0q!wc4q!wc+qO2S9!%2h/!|d7;p+01B!|g+yO2f~!|gTp+01@!#9}-!sr$z!xn9I!xn$!xk0ofkfg!xk,cf_!#?-+!xk7G!xk5!#h0%!xk%>!xk&=Q7Pfs!xk06OQ1F!tg9!&F@%9@!tj0!~O$!tj,d!~O/!tj7H!tj5!#t|%!tj%?!tj&>Q7Pft!tj,!%_F&!y-$u!ta&!%l|%9AQ7Sf!zG$!zefS9B!zh,u!zh&!%2R/u!zh5u!zh,C!zh?K!zh+!%ld0u!zh4u!zh+uO2S9!%'z,S9E!zk9?!#4M$2S9FQ88p+01C!zjXDO:S9G!zm%!s+%i2z3m!&QZ%z!ul,tQ9@Q7Sf4p!#3$rt!w>&@!w'/t!w>5t!w>,H!w>?J!w>+J!w>0t!w>4t!w>+tO2S9I!#7c29BQ9E!wD19!&>`&!|F8L!~/5rfnfj!|C,ffb!#@q+!|C7J!|C5!#hU%!|C%!%t^%4@Q7Pfv!~/-!#CY%5Q!x='f0!vW&w!tl&!&:4$Q7Sf7!x3tx!x3%!t7%N!u}%!x&-x!x=5x!x=,J!x=?N!x=+N!x=0x!x=4x!x=+xO2S9K!x;1!tv%y!tv/O!tv4y!tv5y!tv,L!tv?O!tv+!%h]0y!tv4y!tv+yO2S9MO!#:3=C!{-%2!z4?P!z45vfrfn!z4,j!z6/!z47N!z45!#oe%!z4%!%l>%4DQ7Pfz!z43G!#4%WH!#;m,!wc%{!wc/Q!wc4|!wc5|!#H\FR!w`+!%^}0|!w`4|!w`+|O2S9N!yV/!t?%}!tR5}!y7,O!tU?S!tU+!%Z10}!tU4}!tU+}O2S9P!y5=G!{~%!y5@T!y55zfvfr!y5,n!y7/!y57R!y55!#\8%!y5%!%]h%4HQ7Pf~!y53K!y5XL!#Kh-RQ2!#[=$!wE4p+01A!xtGV!wE+!%PQ/!sf$!wH3!s;'!wK$!s3%2S9Q!x{2p+01B!tIGW!tI+W!tI3B!tI7B!tI/BO2S9R!xo;Kp!{=$!xo@X!xo5~fzfv!xo,r!xq/!xo7V!xo5!#TQ%!xo%M!xo&LQ7Pp+01C!xr3O!xrXP!xr7D!w9GZ!w9+Z!w93E!w97E!w9/EO2S9S!xZ+!t1:[!t1+[!t13F!t17F!t1/F!x?;Op!z`$!x?@\!x?4!w:$f~fz!xB,v!xD/!xB7Z!xB5!#Yo%!xB%!%Dz%4P!xB&G!xB3S!xBXT!xB/!vy:]!vy+]!vy3H!vy7I!vy/I!x#+!sJ0J!sJ/J!wC9Sp!yG$!wC@`!wC8G!wH&!wF,z!wH/!wF7^!wF5!#DF%!wF%!%51%4T!wF&K!wF3W!wFXX!wF/!v@0L!v@/M!v@9V!w[%!v@@c!v@8Jp+01Fp+01B!vC,}fyfufq!#XB%!vC6a!vC5!#X]%!vC%!%'+%4W!vC&N!vC3ZO5g03WES9T!uC'!&HY/+01O!zC9!${P$S9U!s3$!zF,lo!&RI,46f6f2g03X]S9VQ!sS&Q7iQ2vQ2~!#@_%!&~R$`!t#&!$v\$S9Wf0O2Q1Nf0!s<$O2!'o?$fS9X!sV%!sd$f1O2S9Y!&Ea$1nO2O2S9ZQ3og03Z5S9[f1O1!s5%[PS9\Q2vf1O2!s8%\eS9]Q2~f1O2g03^<S9^!s5&!#:k%!&TS&p+01f!&TV$9_eS9`Q9_!&TV-p+01kO4S9a!&TY1p+02;O4S9b!&T\1p+02_O4S9c!&T_~!&T_Mp+02<!&Tb$9d!&TU$!s9$!&Te0p+02>!&Th69e!'FJL!'F?+6_!'u60\O2S9fQ5XO3S9g!'FE%!s[3!'Fq'6^O1S9hO2S9i!sB'V!sc&j!sc+!'G$&!'G&:!'FM%2!'F]4`!'FI&!sU-!'Fc$!'GM6O4!'0tv6dQ5pQ7x!'mYG7xQ5}!'pi+!'pkb!'o7'oO3Q5pQ!'Go'!s}glQ5w!s}%!'shi!'s]$!'4='9k!'Hkl;Q60O1S9l!'Hc+9m!'4w+!'6;Vr!xE0S9n!xHH!vH'!'IA+!'ICN!s+$!'I;0!#6x$6l!'6E%f1f!#I<%`Q!'q>$3!#75%oO!'qA&4!'qA,!'q7'7O2S9!su&f5f6!st%6!sL$O!'I\>!'IbC+02B!%>6%fL!#?m&4\p+04dp+04lO!'o4$!&V`~!&V`iQ9ZeO3i2{2H!'b`${!s+$]g03_ZS9q!#;\,O3O8O<g03a1S9!'Im01OO3p+03M!+]A0p+01P!+]F&!#?X/!%6X%9sO2S9t!#?Y$,!&ax$2lQ6OQ1pQ9s!x|+!w1%0!x^$f0!+K<$9!%wL&1!#;Y/e!#;Y%veQ9v!#;V2j!'Be3p+02:!'Bh3p+02^!'Bk~!'BkOp+02;!'Bn,!#=W$!#;J3=!'ZkW!&i4>`O4S9!&i/`7xg03b]S9x!#4g+!&i-%9y!#6bI!&iE,!#5-\!#81$7xQ63O3S9z!#:[G9zQ5pQ!tw+!#59$!#53L!#5&,!+R~$f2O3Q7!,6w$`f2Q1Qf3!{p&{!xL%9{f4!#4M5!#4;1!{j$p+02!&'7$fKp+04_O!tW%!#3|~!#3|j!'zU$9t!#Ii$cO6g03cDS9|!#IP29W!#H9$!#IC$S9}!sG2!#H~%fO4Q!+YJ1!'zH$9~O3S:0!#4=,1pg03d]S:1Q:0!#3Z$Mg00?[S:!#mZ$!#I0&fO2O2O1Q:1Q9~!#:'$MQ:2!#J8/!%58$S:3!'U1$Nf!uF$h!s`&57O2f0!sZ+!wr%3O2S:4Q1N!'q$$!t2/4O2g03bBS:5!t73!%&5$S:6!&Xe$Nf5!#IV$!t7'!#5Z/k!#5Z$:7eS:8Q:7!#5]120O4S:9!#5`5@O4S::!#5c5dO4S:;!#5f~!#5fQA!#J5$:<!#5i+A!#5i4C!#J56:=!#5l-g03f1S:!v6$D!#6c$:!#S3$pQ1m!,>p$:?O1S:@!w#+2EQ1QQ3PQ1mg03fRS:A!s<&!t<$!tK&!s5%S:BO2O3!tJ%g03foS:C!sE'Q3}Q5Jg03gVO2S:D!+Eg&!s^$EeS:!#]-%!uJ%:B!xi$Q:B!t7'6Gg03h<S:Gp+02F!s_&HeQ:HQ:>Q!+J%&:I!uJ,4z!uJ$O1!uZ'J!uB&4zQ:A!sY'O2Q4}!u-,S:JQ:C!sC%Q!tu+4zO2eO3S:KQ1MQ4~Q1NQ4}!sf&S:LQ6GQ:G!tT,MeS:NQ:Mf0Q57Q56f8f0f1O2i2|1!+J:$|S:OQ56Q5HpB1!s5$Pf9!'w/$:QQ5Ef3!s`&>!s`%!s['R!s[$:!s['Sf?!s[&!#OS31!#O\9!#O#'9hO1S:UO2S:!+F#&9iQ5X!#Nk$!#Oa5!#ON/!+Fm'ZO1O2S:W!s]-!#O[B!'o_07!&~{,:Xf7!#P/77!'oV%7O2S:YO4!s\1ZO4!#PQ+!s^26`O4S:[!s~,!sx25O2S:\O4S:]!#Q$0!sN,!s69!s+%!sj$6O2S:^!tb/!s2/!s$%!#?CC!s=8g03iVS:_!#>KUwQ9xQ5|!#=h&6S:`!'|VK9x!#?,%!'o8%w!'&j+6hO1O2O3!s8&2>O2S:a!&{++8!#O``!tJ%!#Aw'!s%%4O1S:b!'No%:c!#B+I!vT:!#U_Wc!#U_S!tu+O7O6!v2`:a!x80S:d!su`!'wL%t!vdJ!'vfD!'uy,!w9n5t!#YrTr!w9-!#TR+!#TVVi2}4__x5!s4$}i2~4__x!sT%~i304__!'J7$3!''&$!s%4:?Q6F!#9I&e!#G<&!#<;'!#4v$f!#4'$g!#9s&!#Gc'6!#;S&f4!'$w$Nf3f7!#;O$F!sR07Q1OO3Q1`f6Q1df4!#As%h!#MX%b!t7%i!#V#%9O2S:j!#BM'f7!sU&kf8!t4%8!t42!s+P!#VF7!s+$}!s+$~pB1130f0Q!#?+$Q!#OP%f!#?,%!s6'!'yY%[!s:$f<fUfWp+04gp+04op+053p+05;O!#Ic$!#I{-<i312zhpB213!+7k$!#J5,31!#EA12!'Q1%T!ur%T!s9$!#E>$ei322H!y@$32i332H3!s2$!'7X$[!s+$\!s+$X!s+$Y!t5,!#KD~!#KDS6GO4i342_H!zk$4i353Hxq!s3$5f1f0O2n2001!+;p$12!s/&Q:1!#n78!%]r$S:l!s3$!#Kr&:mf1O2e!s|%i362!t0&6g03kAS:nQ9}Q:0O2ef7O6f3f2O>!,DQ2!#Y7%Q!#Xr-O7p+03F!#Ya4Q!#Y^$7i!te&f!te&of8f4g04:WS:p!+E+%!$h%/!uA%!,Ev7f2!s{$!v3$7!'=r&p+01i!t'&qO2O2i372lo!uT$7O2i382tp!s4$8O2i391O!s3$9Q2hQ:p!tGI!#[}&!tH/:3!#IC$!t5%!t/%!v6$!s|$!ssF!$&&$!sv,l!sv,!#PW$:5Q2i!#Ni&Q:oO2p+02mQ!#pl$!#pY$!#pF$!#p3~!#p3M9dQ!#oM=7{Q7}f0p+02B!#_F&4`!'B@~!'B@p!#DT&O:!,YJ+!xF,!{a7O7g054eS:rQ22Q:m!sH+R!'jH6[O1S:s!'k?%:tO2S:uQ5Pg04J2S:vg04KEQ!,9D&!s%~!s%k:UO1S:w!uE%xO1!s$~!s$2S:yp,2jz!#LW$:vO1O3S:zp,3Hzzf9f5Q:5Q!,5]':uQ43Q34Q:y!+la$:{O1S:|O2S:}!}M$Q1`!#6X$:uO2O2!#X02g!#X0%~eQ:~g04CYS;0!t-&:}Q:3O2S;1!sk&h!sk$S;2O2!tQ01QQ5=!+e@$;!sW$4!s_&5Q;2O2g056DS;6Q;1Q;2Q!s<$Q46!#3o&`Q1pf!+MD$]!s4%Q1pg04hdS;7Q1`!#9>$O1i3:1ypB013:!sS%S;8Q:}Q;4Q48Q!#AZ41Q!t#0!s19Q!sS&3}!tC%iB!tN+ieQ1Q!tK%S;9O4O2i3;1m!tP$;i3<1n!s1$<S;:Q:uQ:u!+}y%:uO2Q:|Q;3g04jIS;;!,#60!,#0$!t]82{!,,%'f0O!#TF&]S;<Q:{Q;3!,$0J:yQ5=!sq&5=O2Q3ZQ1O!s7&!wn%=OBO<OBS;>Q:3Q:3!u3'3O2O<Q;7Q;2O1O6!#lg2l!#lg7<!#lg7`!#lg~!#lgS=!#lg1=!#]|4?!#lgM!+-0&!s%$!#XR2VQ!$$o,!#WU&S;?!#WVF!+vC1!s2+2!s2-!'Ww-;@!'Ww`!+s_1VO2S;AO3S;B!+FO0;C!#O}e!'Xi+;D!#P$ew!sH'g03ojS;E!uv\!u|1:tO2O3S;F!s?'!s<$!|X$5|O3O3S;G!uE0Q!+5/95O6S;H!+H'V!s+$`!y|01`Q1Qf0!wj&If2O2S;JQ6mQ!+Gq'3O2S;K!#7C+1Qf4!uD$Q;3O2Q1df5!#EE$;LO2f7O!+H2R`f0!#8Z$2CQ:!--'&!s5%!#}e$Dp+04ap+04ep+04m!+H?~!+H?jO!wQ%!#L=$g03nPS;MQ:m!#<L$g04f5S;NQ:zO1O1S;OO3eO:!$G|+RQ:uQ:zO4g056lS;P!#Aa'S!#LT2:3p+01!%}]&Q:5g04N=S;Q!$?3&Q7\g05GPS;Rg04eXS;SQ1p!+e%+!+#m%Q7[O3Q5P!s}$OQ5[!~k%3S;TO3O1O4!sU21EQ6}!,iV+!s=&O2S;UO1g05Hd!#rP&!'~:0Q2fQ;U!+hh+!s_&!+dF$O2O3Q!u1,!#s4%f2O1Q;RQ!u/$f1Q!t`+!ym$i3=2bspB113=!yg$Zp,5Hpathp,4HmsgO4f:f6g03n0S;VQ2nQ3tQ2nQ;M!vj4qp+01i!vj'3rQ1dQ3mQ3rO2S;W!+fc%!,i%$!,l'%Q3s!so76p!$=8$!so%!,PX'!vn$XQ1d!,QK+!s9$YQ;XO2S;Z!#YN&f!}Z+!,Qy/!t0+!vM%S;[O3S;!%`p$!#Aw'!,Qq,Q;[O!}[$`Q;\!,Qo+;]!#Cx-f!}{$1!~Z%^O2S;_!#PV%!%lL$S;`!#Cz'n!$1f%!#Cy1n!#Cy$;aeQ;a!#u$23!#=v7C!#=v7g!#=v~!#=vSD!#=v1D!#=v4F!#=vB!#tl$!,;4%!#tV-H!#_A'!#\K%H!#tQ0!s5%S;b!#rI+Q!#tL$H!sZ$!#t,/;b!#t,$;b!#t,+Q!#t$$!+jO$S;ceQ;cQ:IQ:JQ:KQ:LQ!#rO,:OQ:PQ!#q~,:RQ:SQ:!#?}%!#9&0!s%-!#p~4!#@45!$->7!#@636!#pf0;df7Q:Z!,7],:]!#o@5:^O4S;e!#no^Q!#m|J9y!#m|<;!#m|21UO2S;f!#m|M!#hAV7!,6i$!t@$7=O2S;g!#>}A9O6S;h!$B2h!uq+g!#8H$iQ;A!$BB$!tU,!t5_;f!#m]0;j!suag!'vg+9y!'vW$;k!twg!$D;$!uk+S;l!sua|Q5}Q;i!su+!$D'+!#Ef]r!uq&7xQ5r!#EH$n!u,$k!yIB:O6S;o!$D2-!#n^V!s+$}!s+$~pB013!#QX$`i3>4__p!#`y$>!#3s>!#nT'3Q1QQ:ff6!#5q,!$6u%f4O!'Y{$!#:y$6Q1VO2!'bM'pf8!$+d$;pQ1`f7Q1df6Q1j!#;\$!,Op$bf8O2S;r!#F}%:O2S;s!#;s+!sZ$!#n3&1df9!se&f?!$ENE!#n:U!#GJ$!s2$>!#GP'TfX!#>,,!s3$1`fW!#=x%!#9F%T!#:\%q!s3/J!#H,'TfWfXf<fVp!'{q%4jp+052p+056p+05>O!#G_$!#nm/p!#ng:!v?+QQ1dfPfQ!v?&p+02!+3{$!#?'&2M!sC%e!s`$2p!#nd~!#nd~!#C~5;!#A[$!#m|&;tf2Q;^O3eQ;MQ;t!#Bv+!#CN'2f1O4S;uO3S;v!#DG-Q;uO3Q;vO2S;wO3ei3?3Hx!#]C$?p!#]I,!#oz,12Z010121!s%%!sF$|Q3wp+01jO6O7g04LXS;xp+01SO1p,7MALLOCAQ2h!,+_-p!#m[$fO3S;yeQ;y!#ZR2n!#CZ7>!#CZ7b!#CZ~!#CZS?!#CZ1?!#CZ4A!#ZRT!+&PU!+yzC!+cB-!+&}\pQ5o!$#J+!#7^H!#Uz&6YQ1MQ6{!$A7$!+d7&!~#%f2Q5nO!$FL<!+d5-4Fp+04N!#Rs%!+d:~!+d:k5J6S;zQ31Q36!$a^$;{!|,0j!|,&|eQ;|Q;0!sQ&:x!ys%4FQ1RQ7CO1S;}O2!,fa96Q4FQ4KQ:xQ;}!#d]%;}O2S;~O<Q41Q;{!ss&42O2S<0!snB!,g,&O<f1O4S<1Q<0Q!$D<$!$D%$!$Cn~!$CnM:<Q!$C00!+40d!{oGmQ1!,x\%<!$_?'<3!#IsH!si/!wi$<4!#IP+!,6<H!tH%5!+;{$;}O!+44/f0Q4FfKO!+4-~!+4-nX!#]y&!s+$YO4g05KbS<6p,!-YdG!-I%=!$v;%!$v3+p,6cpc_ofQ3IO1!-9=-!s7$Q3ZQ6ZQ3!$By$Q2hQ70Q7iQ9~!$vw-!s1'!,AM$5PQ2l!,F^-f0Q2=O4!$Ph$<7Q2hi3@1rn10113@00021012Z00S<8pB013@S<9!uW&2StQ76!$%r%!s%9EQ1:f7Q7B!,fb,!s+Di3A2a0!t<$A!sP<!tQ37i!sQ;S<:!vs0!sZ-!+cQ'!v+%M!#`m$!sQ'f4Q2!--A%f0O2S<;O3S<!-eA$!uO$1!$a7$!#`>&0O1O2S<=O3S<>!#9/'!sD2?!s?'Q!s?-Q!-em$!-eg'aO1S<@O2S<AO2S<BQ1Mg05MDS<CQ22f2!sa2!%,\$!%]Y1pQ43Q32Q75!#xC$S<DQ2!tj$Eg05NTS<FQ22f3!sr'1O!#_C$<G!$,V%=O2!-2r+!#Ff&!sT-!+l2$<HQ!-2C+!sD-O2S<I!#vu%2Q9~O3S<!#_o%O2S<K!#<2$012ZO2i3B3a!+^$$3B!s;$w!,m$+3@S<LOHQ3kQ1p!{y1Q1p!z<@!s%e=Q1>Q76!z+-1pg04EfS<M!}m$O1Q!-}b,Q1@g05Ogf6fWfPfVO4S<NQ!-Tv\f3f6f5f7Q2hfWfUf4O@S<O!z<&P!|e$S<P!wl,!#eu&!,Vt$6z!yN%Q>S<QQ22f=!#HF$g05RMS<R!t1%9!s;%!#7=&i3C1B!#G}%]00012013C13<i3D3pat!wY$D!#I_$<S!#P]&!$^<$fZO2!#4U3!x^%T!zR&1q!sQ&[O2!#Ei%OO3S<UQ1Cf=O1Q1Af8O1Q1Bf9O1Q!$k[%f;f?O3S<VQ!-Ms%f<f@f`f=O5S<W!zX$!s{$aO2g05SdS<X!sM%=!tL%Y!--j0!-Sh$f>O2O2Q3ZO2Q4SO2S<ZQ1`Q6Zg04BBS<[!sL%?O2S<\O2S<!$&2$!-2j$!#j+$!-V&$f!}`$^O2S<_O1!sE$!$S5%1S<`!ta$U9S<aO2S<b!%-O&fAf!#dD$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!/%o$?O5S<c!%0bIfD!#5p31@Q74Q!{D,!{N-M!u2+0Q1?Q57!}[%!%X9$g05VOS<d!#o'$!{T0!{g_1O9S<e!#<-&!#7C-lfkfjfi!vW$!vG7JfIfKfH!#;X%<9Q<Lf4f3f0ORg05WhS<f!t1&!yS&kO2fHfKg05Y@S<gf0O1O6S<!%|+&xf1O5!#6[%5\Q2|O1S<i!yc+0O2S<j!s5+FO2O3S<!-Pz'dQ!yf'FO2S<lQ6ZO2!s:+!sc$mO!%eD'pQ!/#}%!s@%n!s5+!s}&!/$y%Q77g04@nS<p!sT-qQ!s5'!sT&rQ1M!{g$!zs0!sR$sO2S<t!|%'!sC,!ts$uO2!{0+!|U$vg04OMS<w!x8'!$hd$<uQ<sQ2h!#?R/3Q<7Q2h!#?/6xO6!#8W&O2O2i3E3Σ!#8L$EO2i3F3cf!s5%Fi3G2!+oL$3G!#8[$f@O:S<y!#\bO!s+Vi3H2cfpB113Hi3I3PMc!s3$Ii3J2Σ!s2$J!s+$7i3K1!#w/$Ki3L1!sN%L!s+$;i3M2f!s8%Mi3N1F!s1$Ni3O2t6!s2$Oi3P2t5!s2$Pi3Q2t4!s2$Qi3R2t3!s2$Ri3S3s11!s3$Si3T3s10!s3$Ti3U2s9!s2$Ui3V2s8!s2$Vi3W2s7!s2$Wi3X2s!t<%Xi3Y2s!t<%Yi3Z2s!t<%Zi3[2s!t<%[pB112bi3\2a!sh%\i3]2a!sh%]i3^2a!sh%^i3_2a!sh%_i3`2a!sh%`i3a2a2!s2$ai3b2a!u1%b!s+$A!t-$ei3c2s!u<%ci3d2t!sV%di3e2t!sV%ei3f2t!sJ%!wR%8i3g2gp!s2$g!sn$_i3h2ra!s8$h!}_$1f0Q7Np,5HcpcmO6!#>4T!s%P!#>a6Q!#>\:Q<NQ<OQ<PQ<SQ<TQ!#;>:<VQ<WQ<YQ<ZQ<]Q!#9,{Q7N!#9--zQ!|h~!|h&!wp$H!s+$I!s+$!|U&!s+$K!s+$!|K&!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!{H&!s2$\!s+$]!s+$^!s+$_!s+$!#hJ$!yn%!zv0!s2$!~1%d!s+$!s8%!z^&!s+$!zX&!s2$hg05Z>S<{!%FbL!#=%jQ!#<|8!#<=7!%F~120!$}Z$<|O2S<}!%G++!%Fu&!%Fd4n!%Fd3!$UJ/!&j+%!#<|5Q!#<w1Q<}!$4}+1[Q!#<y&!#<v5<iQ<jQ2~O3S<~!#<Y3p,!-pQ$=0Q6ZO2S=1Q<mO2S=!#<V,<nQ1tO3S=3!#<A'Q!#<0+!sh+4O3S=5!#<6%!#;w%!#Cm+2S=6O2S=7Q!#;a22v!#;a%!#;;0S=8!#M{%E!s-&F!#;&-!%LT%bf0!%K]2!'%k%=9O2S=:!%Kc0Rp+01Np!%mT$!%Kc%p!%Kv'!%Km+!x'7i!%Ki4e!%}L$p+04`p+04_p+01V!$Qc-lo!%Ml-^p!%Iw$!u0$g05[WS=;!sZ$!u;$KQ=:Q:5Q2!$@k$!xW$7;O2S=<g0070S==O3Q3oQ1N!,}X&KO2S=>!s4&=:O2S=?O2S=@Q3o!$zp,qQ=>!-Cw%!$xT%`Q<AQ=>!w0%AO2!%6<%7:Q1p!tO%f0Q==!$4G%1S=Bg05]1Q=<Q3yQ7:Q!%#I$!#ax~!#ax`>Q5AQ5BQ5C!#b+55NQ5@Q!-@+$!%4y3!$+p$!#b4'!-5^]!-:F1;!s/-;!s57;Q!,CV&O1O1S=C!$Sz7=DO2S=E!#c,&=F!tZA=EQ5}Q!-6-,!#br:!~{'OQ!t0%GQ1NQ=D!-+k%f!-&&$:S=!#ad$!sg%!#bH$!#bfL!s\%B!s+$!%3B~!%3B5!uS'7:O2Q1NQ7:!uP&S=IeO2O6Q9XQ=@Q=A!{r&1J!s+$Nf0!-/V/!#3l$l!#3l%!#ZN%!|4%!s_&=!%7i$NQ1Jf0!sB'S=K!|B~!|Bi!%>4B!$Oz,!$O/D!$NAD!$Mlp!#kkD}Q!%=W'!$-%TS=L!v#-!$L7&;KQ1Nf4Q1Qf5!y$&MO!$KnMS=Nf0!$&W'G!$K^%H!$KY'ip+051O!-:#$!%=9~!%=9j=?Q3yQ=9!#8n~!#8n~!#8n46<Q!-A8-p+02Jp+04[p!%Nw'p+054!wk0!#5t~!#5t~Q=9!#5t$=9!->3+O6Q=>Q3yQ1J!xE~!xE~!xE7!#yAt;B!,-121\O1O3S=O!$>HI!#4{,!#?\]!%\#'=P!#5jF!-M`1!,/nA=!$hR$NQ;IQ1^O2Q6{!yS+!%FL'!-K&8!se$R!%XZ&50!|D%!$tD-!|D~!|D{4|!#>#$!#?2'S!|?$O3O4O5Q:5!$}q5VQ2hQ=:!$}q-Q3<!$p:$2jQ3;p+02n!s4$xQ3:p+02j!s4$zQ39p+02fQ:5!/;]%!-NK&a!$v2'4Q3}Q1:Q7BO2g05^LS=T!#oa<Q<Q!$[_%Z!#oJ$Q!#oZ%p,2Σ!#o]0!#oX6pB013D!#J]'!#A0%!$|7%1df0!#oR7!#AH&U!#AH~!#AH~!#AH'!s%%!%lz::W!%l2$=VO3S=W!$QsW!$QG&5Q:\O4f5!$k70!$R>&5!%AX0!$k'fsQ9y!%iM%!$NL$ZO2S=X!#4yI!%Yt,!sH:!%iMD!%hh,!$1Q]!$K`&=X!$S8'!$1NO!$O;$z!v+$!#Dl1!$KqZS=YQ!yY2!#v5$1jf2O2f3O2Q7!-q^$bf2O2Q9pQ1`f4Q1df5!$J?&`f5Q1d!$KQ$3{!$j?$O!$JGD!$J;=S=Z!#@v%!/A>0!}z4p+02G!#AD'_!#F+1p,5HlenEO!#7{$!#F4~!#F4lp+01iO6!#4v0!#Y3%f0!#|u,=[!#4l&\Q:>!sP$!$_f-Q=J!$_d-!s5$!$_b&!s3,!$_],!s;'Q:E!#Bd+1q!#Pu%!'Yu%=]!$_Q$=^!#B|%^!$Dw/g05^mS=_Q!sN&Q1N!%W+%2S=`!s}$!s7%!s}'!'U]%=a!s}&b!$,t$=b!sZ$!s}-_TS=cQ!sN&Q:?!u[&:A!so&o!so&d!v@,!sb+`:S=eQ!sA'!sb+1qQ<|!s:%<|!v#,A!s<+!sJ%!#e:$1!t-&!/yV&p!$c|%2!w<1p+023!$c|23!w@,!s5/!$cy13!wD7p+02!%r|$S=g!w9&g!w90Q=_!sK,Q!w'1p+025!sd&!%Dk%=h!vx0Q=c!sK,!vu/p+026!vj3Q=e!s>-!vg-p+027!s<$!s0$!vk-!s@,!sP,8!s6'f5!%\0$Q!-wu%!vD%:EeS=iO1S=!%FS'O!&-8'!sK&S=kf=Q!sL%!/~p'O!%Fo'!sL+m!$FO-2;!$FO$=neQ=nQ!#<&76]!#;y$g05``S=o!s1%aIQ1pQ3z!%lj&=pQ!-II$!$g9$f!%$P&WQ!sX$Q=pQ!%Y2$O3O3!sz+!%Yb+!sL+9f!sl+5W!sZ+Q5RQ=VQ5ZO2S=q!v3$!-JT@6`!%$w-S=r!#=X':\!%%E-O!$gf~!$gfB<O2O3Q7x!$gVd!#JnH5w!#bH+!#=UB!ula!uf%9y!%qS$=s!uz=4O2S=tO3!$b}$!u}K!tK@7x!$gh/!#?9K!$hE/=u!#?/bvQ!|^2!$cQ0!%S#$5O2f2!$cX2!-8w%!%nu%!~b&!sc&Q=M!sd,6!#?x$!%S_14!#;U%wQ=w!#?UZxf0f5f<p+02=f4f;f:f2fAp+04S!&%B/!$J$$Xi3i2H!v6$3ii3j2!-pE$3ji3k2q!s2%ki3l2H8!s2$li3m2H7!s2$mi3n2H6!s2$n!sh%p!$aZ+@i3o1q!s1$op!$ak?S=y!#>k+p+04Zg04<US=z!#r>+p+04\O3g04=oS={!s?1[O3f!#?L1!&\b%p+01W!%T\$0!$EE$!/c',!%sx%!#DU$!#75%S=|Q1nO2Q=[!#6t$}O!#hX+:5!s|,!'vh%=9!s}4Q!#u|$!#xf'Q!#@^'1nO2S>0!#sG,9!#:5+S>1O2S>2O2S>3O2fIQ:5Q1vQ>3p+04=Q:5Q=~Q>2!#OE~!#OE~!#OE'!#[h2!&$ea!$p='7xO3S>4!$p20!#3HG!s[%=sO!$UxH!#3?-S>5!#30,!y_%f!x7$6Q6!%Gc$!%D2$!xF$7Q9{O2!}~;S>8!%P/$GQ1w!%P2'X!$_n~!$_npQ:5Q>0Q>1!zb~!zb~!zb'!z_3!,rObxQ!%gN0!#<uL64!&@U'!sf+!,rcI>!&-q'`Q=|!#:3$`Q1QQ3!#J0$f2!zG7S>:f0Q1n!zD$p+04a!%WH~!%WHpQ=y!#`='!#Q2+!/u+/+01V!#a\$loO5e!#_G1f0Q!$N>%!$0N&>;!#8J+!{8~!{8~!{8[9n!zfI64!z[0S><!z^K=!z^+!#60&>Q1`Q3|!#6%$?!z[7@f0Q>;!z[%,6HceilE!z_~!z_t!zT+!yd%!$nE%4Q4Q!%Yr$>A!$U$$>B!}c&4T!#Vo$>C!/SU,>D!$mn8>AQ>C!/\[P4W!%U/%;=!/\F04XO<S>E!{W]!{+%!{]N!#glx1!#go6!&Tm5S>F!%:VK6!#gU,!s2-S>Gf6!#h57!s<':^!#gz0f6!&U\%!#h'b|!#gx,!$4a$CO1S>H!yE%I!#h,I!#BEH>I!#:/1!s}`!%7K-!u7&TO2S>JQ5s!#Pd'S>K!t3C!%7%D!%6T,!u_I5|!#<h3O8O8S>L!%5fbQ!zc5!#PI$5O2S>!#KW&1f6!#==$!#he$:hO2S>N!sC$bf6O2S>O!$}y%8O2S>P!s]&5Q1OO2f6!#i,`!s+$~S>Qf0Q4@!$'--G!#3&+Tf=fF!$/}2!v2%!%T]~!%T]mOQ1pQ3!~v$1`f0Q=0!#>/~!#>/~!#>/%!%<?;!%I14=WO3S>R!#5_3SQ!%bBE!#5Z9!#5W2!#5M&!#5}/T!sX3!/'['!#6l8:\!t35!#a<L!%0[:2!#6f`7>O2S>U!#5Z&!%B&98O6O7Q!%HOj!#_m,66!/Tw&SO2S>VO3S>WQ!s-%XQ>U!%HfQ!/-9D!$>4D!#yPa!#8X%r!#ThPV!$0l0>YO!%F2m2`pB!%E|@MQ1MQ>Mf6!#xy$!#My&l!s7$4!#7a$4Q9oO2S>Z!#7a%5O2S>[Q>PQ1`f8!%F'$`Q3S!#7YG!#7_I!s+$!%Du+4ZQ3c!0/d$Q1J!0/e$!#7w,=0fEp!$<1&!#yk/4HcrE!&465!#H0~!#H0^6Zp+01g!#H0-!#Go%DQ<`O2S>\Q<a!wo+4DQ1R!#oo&>]!sA%!%yN<;8Q>\Q>]!%x|_;:Q4D!s%$IQ<`!tN'Q!%x2M;<!%/c'!sd'!%w>%!uB,^O<S>_OBQ<aQ<a!sF&<aO2S>`O<!#:ub!#:8$!#:{_!#:uS!w87pQ!#:L@!#HN%!%\6&:\!&K|0!%uh2!#9u6!%\b$!&Lh2!t,8!t3&Y!%]o/>a!#tc-S>b!#Ifk!&JEK!#;19;h!#9kF<2Q:c!$3y-7DO2S>!&Ir+!tLC!#I2f!$3{b!#L&'c!#L&;!#J1H!$\''!|u&dO3S>e!#XQ1fO!%Y-u!{h<!#JX$6O2S>gQ1Mf8!#52&2f7!%XZ$O2Q>NQ>OQ:j!#JB&f9!#JA$!s6&6!uJ/h!%w|A!#:#S!%W|&!0Cn$!02-,1J!0,2,!#:-,<aQ4Df?fG!#:-5lv!#:-~!#:-k!#K%&f7Oh!$p#6!$p:~!$p:J!&nn$O2S>i!$p7Fq!$p7@^!$p7L>i!$p7,^!$p7'S>jO!$p:-!$n'@f!/^[$3!vV~!vV4=fO2S>k!vLGo!vLA\!vL55f4!vL9k!vL-\!$s]42!$s]$!$sO$!$s&$!$rt$!$rW$!$r<>!%-w-4!%-w:!%-t0!wW%!%6fH1f3!{O8!/6N$7f!/6N+!uA$!&g_$b!s+$cf2O:f0!x>|!{Y{7f6!x3$!{1-4!wfi6!wfI!vF/1!vFL!%:H]2O9S>l!#3uE4!#3u'm!wBGr!wBA_!wB58f7!|O02!|O'm!|O-_!|O55!$}--!%:g&1O2S>nQ2~!%|f'=1!%:V'!sC$oO!%:V5!s@$pQ1!'i#%!$}/%p!sC-qQ=4!sC%!%:93!sF$rO2S>sQ=6O2!y/7>r!y/37!y/G!}gK7!}g>;!}gA!1;I%!z:&3!z:~!z:+4O9S>t!z:F6!z:+u!z:Gt!z:Aa!z:5:f9!z:04!z:'!&:A,1a!z:57!z:74O2S>v!z::!sC$w!z:7!s@$x!z::!sC$y!z:=!sF$zO2S>{!z:=z!z:3:!z:H!uW45O2S>|!uW:!sC$}!uW7!s@$~!uW:5O2S?0!uW=!sF$1O2S?2!uW<?1!uW3;!uWE!|iK;!|i>?!|iA!1DP%!vb07O2S?3!vb:8O2S?4!vb7!s@$5!vb:!sC$6!vb=!sF$!tG$8!vb=7!vb3>!vbF!u849O2S?9!u87!s@$:!u8:!sC$;!u8=!sF$<O2S?=!u8=<!u83?!u8C!xrK?!xr>C!xrA!1I`%!vC0;O2S?>!vC7!uY$?!vC:!sC$@!vC=!sF$AO2S?B!vC=A!vC3B!vCD!tt4=O2S?C!tt:!sC$D!tt=!sF$EO2S?F!tt=E!tt3C!ttA!x7KC!x7>G!x7A!1N5%!v#0?O2S?G!v#:@O2S?H!v#/<_!uh<<^!uh3F!uhB!t>4!xh$I!w?=!sF$JO2S?K!w?=J!tU3G!tU?!w=KG!w=>K!w=A!1Qh%!u`0CO2S?L!u`=DO2S?MO2S?N!u`=M!u`3J!u`@!t67!{+$OO2S?P!t6=O!t63K!t6=!vnKK!vn>O!vnA!1Tt$!uA4GO2O2S?Q!u><!sO'HO2S?R!uJ3N!uJ>!-z#%fI!#E1~!#E1&JO9S?S!#E1E!+2V&S?T!#E1Ep!'l{$!#E4=27!#E44PfO!#E4/J!#E4%?T!&XO,7!#E44MfE!-vd1!vLzKO9S?U!vLFM!vL+V!vLJL!vLA8!vL5QfP!vL0K!vL'V!vL-8!vL-S?W!vO&!-yx,fJ!y}085fNO5S?X!v{&!-yn2?W!s_+K!s_3OO5S?Y!s_'!}RKP!}R>T!}RAO!-zI,!x]wMO9S?Z!x]FO!x]+[!x]JN!x]A:!x]5SfR!x]0M!x]'[!x]-:!x]-!wo+M!wo3QO5S?\!#;Z%!vVvNO9S?]!vVF!+7}&S?^!vVJO!vVA;!vV5TfSf1!vV-!%Q6&?^!vV-;Q<gf1!vV2N!vV18fRO5S?_!{?KT!{?>X!{?A!14l$!wawPO9S?`!waFR!wa+a!waJQ!waA=!wa5VfUf3!wa-P!wa'a!wa-=Q<gf3!wa'!v1vQO9S?b!v1FS!v1+c!v1JR!v1A>!v15WfVf4!v1-Q!v1'c!v1->Q<gf4O1!0,U+fR!zj1;fVO5S?d!zjKX!zj>\!zjA!,g+-!wbtSO9S?!#rCF!-m]$!+'W-!w_@T!w_A@!w_5YfXf6!w_-T!%S_42!-hx$!tU&!wq%AQ<gf7!wq0U!#C^0EQ1Ff8O2fYO5S?fQ!,,J@!s/~!s/5=Q1=!s/$>Q1>Q7!-{6&!#R>%!-]D7p+02j!|6+g!wU,!2+@$!w[%!2+F&!,x/&!wk:!%c<56f5f4f3OOf2g05ajS?hQ7;O1S?if1Q7Pf0!+a321Cf1!#pe$!zE^hp,1cfmf0!#I;/n!#I;:Q!uo$!1^G0!'7s1fm!zt$f0Q?gQ7iO7Q1Mg041hS?jQ22Q9~!sF&O4!&9~CoQ<;O3S?k!w`':f?Q<=O3S?lQ1MQ!&9K$<B!s+$CQ22f1!up&!&8p;<EQ!&8N$!&9B'!&8N&?!,[i%3=O2Q!&7Y,?nO2S?!,s|&Z!s>'O!$ru&wO2i3p3fc!%~,$pO2i3q2F!s4%!-6%%3O!s-&P!s-&Q!s-&R!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&A!s-&d!s-&e!s-&f!#5vJ\!#5v=`!#5v@[O:f2Q!~-~!~-mM!~-9l!~-+p!~-`k!~-@Q!}y~RTfj!}y$o!}y2p!}y=p!}yDop+02Wf0Q?p!}y'Q!}t/W!}tHq!}t&qQ!|LA!zo$!-2B%!|?~!|?<Q!z~~!z~jN!z~9m!z~+r!z~-B!z~Tl!z~~!z~Dk!z~$p!z~2q!z~=r!z~Dpp+02Xf0Q?r!z~8X!z~Hr!z~&s!z~~!z~e!#87J`!#87=d!#87@!20:$!|-~!|-dP!|-9o!|-+t!|--D!|-Tn!|-~!|-Dm!|-$r!|-2s!|-=t!|-Drp+02Zf0Q?t!|-8Z!|-Ht!|-&u!|-~!|-_!zm~!zmbQ!zm830!zm+v!zm-EfA!zmRo!zm~!zmDn!zm$s!zm2t!zm=v!zmDsp+02[f0Q?v!zm8[!zmHu!zm&w!zm~!zm]!#7mJd!#7m=h!#7m@c!#7m~!#7m>!{uCS!{u92!{u+x!{u-!,Ut$!{uN21!{u~!{uDp!{u$u!{u2v!{u=x!{uDup+02]f0Q?x!{u8]!{uHw!{u&y!{u~!{uW!z\~!z\YT!z\9!$SC'?z!z\-!-nZ,!z\J2!z\~!z\Dq!z\$v!z\2w!z\=z!z\Dvp+02^f0Q?z!z\8^!z\Hx!z\&{!z\~!z\U!#7KJh!#7K=l!#7K@g!#7K~!#7K5!{dCV!{d95!{d+|!{d-!,\N$!{dO4!{d~!{dDs!{d$x!{d2y!{d=|!{dDxp+02`f0Q?|!{d8`!{dHz!{d&}!{d~!{dO!zK~!zKPW!zK9!$OC'?~!zK-!-qT,f?!zKH5!zK~!zKDt!zK$y!zK2z!zK=~!zKDyp+02af0Q?~!zK8a!zKH{!zK%@0!wN':f@!#kK$@1Q?n!zN+!z`~!z`C!#7>Jl!#7>=p!#7>@k!#7>~!#7>+!{hCY!{h98!{h'@!#xv,!,c4%!{h%A!{hH7!{h~!{hDv!{h${!{h2|!{h<!ub$!{hA{p+02cf0Q@2!{h8c!{hH}!{h&3!{h,B!{h&4!{h~!{hI!zO~!zOGZ!zO99!zO+5!zO-!-tx,fBf>!zOF8!zO~!zODw!zO$|!zO2}!zO=5!zOD|p+02df0Q@5!zO8d!zOH~!zO&!wN+:fC!zO&7!zO~!zOG!#71Jp!#71=t!#71@o!#71~!{WD\!{W9;!{W+8!{W-!,j+$!{W%!,^=$!{WC:!{W~!{WDy!{W$~!{W1p+01@!{Z=8!{ZD!{?$ff0Q@8!{Z8f!{ZGp+01A!{]&9!{],E!{]&:!{]~!{]A!zD~!zD>]!zD9<!zD+;!zD-!-xJ,!-JQ%!zDC;!zD~!zDDz!yQ$+01@!zG5A!zG=;!zGC!sy$p+02gf0Q@;!zJ8g!zJKB!zJ&!'FT,F!zJ&=!zJ~!zJ?!#6yJt!#6y=x!#6y@s!#6yv!{RC_!{R9>!{R+>!{R-!,p;$!{R%!-Y#&!{RA=!{R~!{RD|!{R'B!{R5!$hx;Q!uh$!{RDBp!1$h%@>!{R8i!{RKD!{R&?!{R,H!{R&@!{R~!{R9!z9~!z95`!z99?!z9+A!z9-!-|-,!-kB'!z9A>!z9~!z9D}!z9'C!z95D!z9=A!z9GCp+02jf0Q@A!z98j!z9KE!z9&B!z9,I!z9&C!z9~!z97!#6]Jx!#6]=|!#6]@w!#6]m!{ACb!{A9A!{A+D!{A-!,t`$!{A%!-mL+!{A?@!{A~!{AC!#>#$!{D&E!{D5!$ug;Q!uk$!{DDEp+02lf0Q@D!{D8l!{DKG!{D&E!{D,K!{D&F!{D~!{D1!z'~!z'+c!z'9B!z'+G!z'-!/#m,!-o\,!z'?A!z'~!z'GA!z''F!z'5!${=;Q!uk$!z'DFp+02mf0Q@G!z'8m!z'KH!z'&H!z',L!z'&I!z'~!z'/!#6AJ|!#6A<!w5$!#6D@{!#6Dd!{6Ce!{69D!{6+J!{6-YfUfQ!{6&!-ql,!{6>C!{6~!{6GC!{6'H!{65I!{6=J!{6GHp+02of0Q@J!{68o!{6KJ!{6&K!{6,N!{6&L!{6~!{6%!yr~f!yr9E!yr+M!yr-!/'Z,!/'W/!yr=D!yr~!yrGD!yr'I!yr5!%/_;Q!uk$!yrDIp+030f0Q@M!yr730!yrKK!yr&N!yr,O!yr&O!yr~013]!#5zIp+01A!#5}@E!#5}?p!-EC$!#6$Y!{'Ch!{'9G!{'+P!{'-\fXfT!{'&P!/9o/!{';F!{'~!{'GF!{''K!{'5L!{'=P!{'GKp+032f0Q@P!{'82!{'KM!{'&Q!{',Q!{'&R!{'|!yaui!ya9H!ya+S!ya-!//M,!//J0!ya<G!ya~!yaGG!ya'L!ya5M!ya=S!yaGLp+033f0Q@S!ya83!yaKN!ya&T!ya,R!ya&U!yaz!#5^ME!#5^@I!#5^CD!#5^R!zrCk!zr9J!zr+!%:[,!-TT$!zr&S!/=@Cp+02I!zr~!zrGI!zr'N!zr5O!zr=V!zrGNp+035f0Q@V!zr85!zrKP!zr&W!zr,T!zr&X!zrt!yPll!yP9K!yP+Y!yP-!/3@,!/3=0f8!yP:J!yP~!yPGJ!yP'O!yP5P!yP=Y!yPGOp+036f0Q@Y!yP86!yPKQ!yP&Z!yP,U!yP&[!yPr!#5<MI!#5<@M!#5<CH!#5<I!zaCn!za9!%Hh'@\!za-!-DD$!za%V!/@iCp+02L!za~!zaGL!za'Q!za5R!za=\!zaG!$<[$f0Q@\!za88!zaKS!za&]!za,W!za&^!zal!y?co!y?9N!y?+_!y?-!/73,!/700f;!y?:M!y?57!y?~!y?4M!y?'R!y?5S!y?=_!y?GRp+039f0Q@_!y?89!y?KT!y?&`!y?,X!y?&a!y?j!#4rMM!#4r@Q!#4rCL!#4r@!zPC!/4s83!%MD'@b!zP-efaf]!zP&Y!/D:Cp+02!%MZ4f9!zP~!zP4O!zP'T!zP5U!zP=b!zPGTp+03;f0Q@b!zP8;!zPKV!zP&c!zP,Z!zP&d!zPd!y-Z!/6i83Q!y-+e!y--!/:{,!/:x0f>!y-:P!y-5:f6!y-~!y-2P!y-'U!y-5V!y-=e!y-GUp+03<f0Q@e!y-8<!y-KW!y-&f!y-,[!y-&g!y-b!#4PMQ!#4P@U!#4PCP!#4P7!z?C!/8k83!%Rw'@h!z?-hfdf`!z?&\!/GcCp+02!-eZ5<f8!z?~!z?2R!z?'W!z?5X!z?=h!z?GWp+03>f0Q@h!z?8>!z?KY!z?&!4%h+f]!z?&j!z?\!xuQ!/:[83!-kL&S@!&D%,!/>b-!/>_0f!%TK92S!xu5!/>d$!xu~!xu/S!xu'X!xu5Y!xu=k!xuGXp+03?f0Q@k!xu8?!xuKZ!xu&l!xu,^!xu&m!xuZ!#4-MU!#4-@Y!#4-CT!#4--!z-C!/<`83!%Ye&S@n!z--kfgfc!z-&_!/K$Cp+02U!z-5!0+=$!z-~!z-/U!z-'Z!z-5[!z-=n!z-GZp+03Af0Q@n!z-8A!z-K\!z-&o!z-,`!z-&p!z-T!xdH!/>P83W!xd+q!xd-!/BF,!/BC0fD!xd:!-rN5!/BH'!xd~!xd+V!xd'[!xd5\!xd=q!xdG[p+03Bf0Q@q!xd8B!xdK]!xd&r!xd,a!xd&s!xdR!#3dMY!#3d@]!#3dCX!#3d$!yu@!/?W83Y!yu+!%G3-nfjff!yu&b!/N?Cp+02X!yu5!0,[%!yu~!yu-X!yu']!yu5^!yu=t!yuG]p+03Df0Q@!%G?73D!yuK_!yu&u!yu,c!yu&v!yuL!xS?{!xS9Z!xS+w!xS-!/E/,!/E+0fG!xS:Y!xS5!/E1'f3!xS~!xS&Y!xS'^!xS5_!xS=w!xSG^p+03Ef0Q@w!xS8E!xSK`!xS&x!xS,d!xS&y!xSJ!#3BM]!#3B@a!#3BC!408$!yd8}!yd9!/$:&S@!%;&-qfmfi!yd&e!/QYCp+02[!yd5!#~U%OOf5!yd~!yd&[!yd'`!yd5a!yd=z!ydG`p+03Gf0Q@!%;673G!ydKb!yd&{!yd,f!yd&|!ydD!xB6~!xB9]!xB+!+]t,!/F$-!/E}0fJ!xB:\!xB5!/F&'f6Q?if2!xB;2!xBg\!xB'a!xB5b!xB=}!xBGap+03Hf0Q@}!xB8H!xBKc!xB&~!xB,g!xB%A0!xBB!~xNa!~xAe!~xD`!~x$!yS-p!/<G$!yV7_!yV'A1!yV-tfpfl!yV&h!/UtCp+02!//h5!#|'%OOf8Q?if4!yV;4!yVg^!yV'c!yV5d!yV<!uk$!yVDcp+03Jf0QA1!yV8J!yVKe!yV%A!&SA':fi!yV&3!yV<!x40B!x49!/4w&SA4!x4-!+dU$!x4%i!#8&0!x4:_!x45!#ki%OOf9Q?if5Q7Pf1!x465!x4g_!x4'df1!x43e!x4=4!x4Gdp+03Kf1QA4!x48Kf1!x4If!x4&5!x4,j!x4&6Q!,7x0!x2+!~\Me!~\Ai!~\D!4m@$!yH+D!yH9!1<#$!&3N-fwfsfo!yE&k!/{H$!#E1&!yE:!/7x5!#y\%OOf;Q?if7Q7Pf3!yE0!/c2<3!/9d&SA7!tf-xftf!&5<%!#SE$!#4=+!tf:b!tf5!#fO%OOf<Q?if8Q7Pf4!tf,SA8Q1F!&5K&!~S$!&5N43d!tn+9!&5Q+3O!&Eb'!/<T'!/9i$!&B3/p+01hO5SA:!|?&;!|?ge!|?'j!&rI,!|?&k!|?<!uJ/f!uJ+!$}HGjp+03Qf7QA!$}H73Qf7!|TIl!|T&!$}H,p!|T&=Q!&2'78!v7&!&2'D!,Ea'!&2'&A>!#Hp%!&2'0!}a5SA?!}dPk!}dAo!}dDjO:SA!43V%i3r3HC'pB113ri3s4Haft!s4$si3t3m!39L$3t!ze/b!ze&A7!zP-NQ<gQA8!zQ3c!&=#4!}>,A9!}%-yfufq!}%&m!#920!}%:c!}%5!#92%OOf=Q?if9Q7Pf5!~i-2p+01g!&v/%Cf:!{vgd!{v'if6!{v3j!{vHe!{v+!$vYGip+03Pf6QA!$vY73Pf6!{vIk!{v&!$vY,o!{v&C!{v97!{vL8!{v4D!{vJ!#?e%!#4\$A?QA@f0Q!,1a&!wsch!ws'mf:!ws3n!wsHi!ws+E!wsGmp+03Tf:QAE!ws8Tf:!wsI!&?p%AF!ws,s!ws&G!ws9;!wsL<!ws4H!wsJ!wXei!wX'n!&z},!wX&o!wXH!&G:'AI!wXGnp+03Uf;QAI!wX8Uf;!wXH20!wX&!5>@':ft!wX&K!wX9<!wXL=!wX4L!wXH!#9>Mo!#9>?23!#9>CnO:f0!xlbk!xl&20f=!xl221!xlHl!#E++!xiC21p+03Xf>!sg0!&:a&!x{8Xf>!x{I3!x{&M!x{,w!x{&N!x{9?!x{L@!x{4O!x{I!u}:2p+03Yf?!u}0n!u}?Yf?!u}I4!u}&P!u},x!u}&Q!u}9@!u}LA!u}4R!u}F!{xM23!{xA7!{xC22O:f0!w984p+03[fA!w9/40!w9?\fB!w9I7!w9&S!w9,{!w9&T!w99C!w9LD!w94U!w9G!uA2]fC!uAI8!uA&V!uA,|!uA&W!uA9D!uALE!uA4X!uAD!yRN7!yRA;!yRD!'@J$!vU/_fE!vUI;!vU&Y!vU+p!%Sx$!vX$Z!vX9G!vXLH!vX4[!vXE!u,F<!u,&\!u,0A!u,&]!u,9H!u,LI!u,4^!u,B!x]N;!x]A?!x]D:!#31$!v;<>!v;&_!v;0!%`2%A`!v;9J!v;LK!v;4a!v;<!tn8?!,qW+1O2O3SAb!tx0D!#5@$!t5-!sL%!$Ij$!,qT-!,np$Ad!s?&<HQ<A!&nM%C!ty3!uKAL!sP'2!uK'e!uK-!,p_;2!,rd&!,p\42!tj%f!y8&2Q9~O3!v8-!yGM?!yGAC!yGD!'<k%!wN3A!wN,3!w$%gQ6O!tN/!sF+4O2SA!&,/-!'0&=p!-gC$SAiQ2hQ<8O6!#Co`2>!#Co&C!'#|,Q6Af!#ClG4?!#Cl8!z-,J!z-17!z-'j!z-4!sA$SAk!s?'Q!s?-!,vW$Al!zA2!sI3!zA=R!sP'8!zA'm!zAG8!zA=8!t}%n!zA8SAo!zDPE!zD=!0eC$!zA@D!&t=&i3u5Henv!,an$ui3v3LK!,ao$vi3w3ri!-ru$w!yxB<O2SApQ2h!-%T54Q!-%T'!z;d=!z;'BfO!t965!t9,!z30>!z3CI!z316!z3'q!z34!sA$SAr!z346!xh'!z01P!sF2!z0=!zZ/!z0%s!z0=Al!yx6!{w&t!#5;:1MQAjQAo!y~i!#4>+;O2!z1G!#mp%!w7$L!w719!w7'u!w74:!uK%v!w74:!w79T!sF2!w7=U!sP';!w7'w!~AG;!#3d'x!wJ6;!t}%y!wJ8!uS4!sT&!5nz$NQAx!uC2U!tC2!uC=V!sP'<!uC'{!uCG<!#4^<<!tj%|!u@6!yWNI!yWG?!yWF!$uI%!v\/=!tp%}!y14>!y19X!sF2!vl=Y!sP'?!vl'~!vlG?!y1'B0!vo6?!t}$B1!vo7!u8%B0!u$2Y!t$2!u$=!3q[&f@!u$&B2!u$G@!xn=@!t}%3!t}4!xlNM!xlGC!xlFL!xl+!u1+A!xS9\!sF'B!vQC]!sP'C!vQ'4!vQGC!vQ=C!vQ%5!vQ5!tm+]!sm2!tm=^!sP'D!tm'6!tmGD!tm=D!tm%7!tm2!x>NQ!x>GG!x>F!$e1$!v1%_!tn'E!v1Ca!sP'G!v1'8!v1GG!v1=!5Nl$B9!v13!tP;b!s_'H!tP':!tPGH!tP=!+Xg$B;!tP0!wYNU!wYGK!wYF!$\\$!ul8d!t{'J!ul'<!ul-!sY8e!sY'K!sY'=!sY'!vE=L!vE=!57X$B>!vE[Y!vEGO!vEFX!0uH3!uj+g!t{'M!uj'?!#8%%EQ!-D:-1O2O1SB@Q2=O3!sb&h!sb'NO1f1O4SBA!vF=P!vF=P!vF%B!vF[]!vFGS!vFF\!0n|1!uv-3!uv%C!uv/k!u7'QO1f4O4SBD!uv=S!uv=!+he$BE!uv16OQ1:!#EI0!sO&F!s?$!$$v'2\!$$v>!#Jr-!$F{'B!%i#,p+023p+01op!/v/$KQ7A!0Bv$cp+01_p!$\g%1Wp+01Sp!%:J%1K!$%Q83!$GA4p!0JD,fzOOfvQ?ifrQ!1$412p+02`O5!$'v,2]!$3]44^!u=+HO2SBI!$+6&4IQ<g!up,BH!u[14p+02!uN$!$C1&1p!$;-%!/'5$\p!$l7%1Tp+01Pp!'Yu$!u[8]!u[8Hp+01Dp+01@f{OOfwQ?ifsQ7Pfo!u^-1!'c#Kp+02c!{DGY!{DFbO:SB!-0D$s!$0B&x2e!-MD$x!yg/[!ygK!0T<7!,1W$np!-a,$KQ7AQBFp+01bp!$V}%1Zp+01Vp!-$L1!w09[!w08!-$l+OOfuQ?ifqQ!12z1!ye$_!ye1\!ye&BG!$2]+4H!yM1!|&C!}J1T!}J%Kp!|>~!|>:1O6Q1M!-L[&!|<%!{gP!u@1U!u@%Lp!{{~!{{>SB!2TL%3DQ22QBMO2!,8=$QB!2Uo%BIO4O2QBJf0!uk/_!uk0!z]/!0WV726!zb,!u}7W!u}%!zR$fp!zu@!u}:_!u}8Jp!zu-OOfyQ?ifuQ!1,o11!uz/!uN;a!#5W'O!uQ17!zo,!uQ7X!uQ%!x2$gp!zo@!uQ:`!uQ8!{c$!zo'OOfzQ?ifvQ7Pfr!xP1Q!xB,!6LE$!}E'OO2O!+'6%!uqA!$HV&SBR!uq18!{H,!uq7Y!uq%!uS$hp!{H@!uq:a!uq8!|<$!{H-OOf{Q?ifwQ!1,K11SBT!ut,T!ut0RO2O4!#8aMg!#8aF]!#8aE!6$[$!w8Ad!|S8:!|X,!w57[!w5%Up!$G%%!|X>!w5:c!w58!#8x$p!|X+OOf}Q?ifyQ7Pfu!|V0!w2'!uN;!$@G'BV!uQ1;!|X,!uQ7\!uQ%!|:$kp!|X@!uQ:d!uQ8!#8r$p!|X+OOf~Q?ifzQ!1$|11!yR0V!yR$!5rT$!#Aa4!$Kt$SBXO2SBYO2Q1p!v5Bg!x]8=p+029p!,Z~$!v25^!v2%!xD$mp!$Cm%1ep!$b'%1]p+01Yp+01U!v2:f!v28Qp+01!s0$Ip+01EOOSB!v~$AQ?if|Q7Pfx!v84f0O!4u$$1f0QBX!{&$O6!um6BY!u[1<!#3N+!u[7]!u[%\p+01lp!#3N?!u[:e!u[8!#<A$p!#3N'O!xx$@Q?if{Q7Pfw!xj5BX!xb&:Q?i!#J+1g!#CCJh!xX8>!~<,!u{7_!u{%!x?$!#Ci$p!~<;!u{:g!u{8!#D6,p+01!0vZ$1Bf0f}Q7Pfy!#C^2kO5i3y1bpB013yf:Q7;g05c>SB^Q7:!,`9-4!/j@%B_eSB`QB!0fY$!+'>1!vW$!~l%a!+'A$!5r%$BaO1SBbQ>]O2SBc!,8G8BaQBb!+m:%BbO2SBdQ=6!+oO%!5gvG3!+o7%!+nV2>^OBSBeO!zX$OO4SBfQBc!/2}14mO4SBg!/3$45=O4SBh!/3'45aO4SBi!,&m~e!#S>%QO2SBjO1SB!5gu'3QBj!y\%l!sN&!wN037O2SBmO2SBnO1SBo!s^-n!s^%!,'uC1Q1YQ<@O2SBq!5aY+<@O!,m]$OQ<AO!+ez%SBr!s/'s!5aY/<@!5aY3Bt!5aY/<AO2SBu!+fL,3SBv!/5\45!0E<$!s\%!s6$!/5\35!/R[$O!+g_/!-1pLf;!0C+$BwQBrQ=Hi3z!5OC&!,\J$zpB!-,bf3zi3{!t$'!,\h${i3|6cstr11!s6$|i3}!s6%!,]T$}!sd$!+g]~!+g],i3~3LV!tG%~!s9$UQ=IeQ!~V%!|K%!|8%!{}%!{j~pQBkQBlQBoQ!zn?yQ=D!5/W$=GQ56!y&+!s='SBxO2SB!-_E/!{L&BqQBsQBtQ!z28C!z22C!z25E!z28!/YD/!tl+!-S>+Y!,^m$BzO1SB{!s<&=D!,e2&YQ:A!u3,|O2QBx!,xk1D!sL$DQ53eSB!17i%ByQ1NQBx!5jg&!0L_$!sn+~eQB~!,u~$5!5E&%!,u~,5J!,u~15!,z@,!s5,SC0!,v%2!s@$!/Z|1C!,s#$QC!,s$&!/Z|'5!5F0$SC1eQC1!/Z|:56f;!0Mk/C2Q:Pf<!}Y%C3!0N<-A!sO14Q:SfB!sO&5Q54f!#4?$6fF!sO/Q56QBupB1!s[$6fG!sX$QBr!/\$A!,sD'!,s;+iO3Q5X!,s`-!0N8$:wO2Q:VO3Q!,s<2SC7!+~r=!0Mw$!+}F'C8f7!,#:?!s6'4Q:YO4!+~\52Q:\O4SC9!,:C;!sy,;eO4SC:!0M><!,ta~1pQ5l!0LG>1;Q1gO!$?3%Q!0LAO!,#iZ!-@[$6!,#S'SC;!+~HC!uy:!0P0U66!0P02C<!vgI=E!vg366!,Mw,hO1O2SC=!,uSS!s=9=F!,%U`|Q5p!w+,!sr+=PO8SC>!teE!0N-D!,>^f!0M\,!,wI+SC?!,&H~!,&H/!,wl'2Q!0KY+SC@!,&T%Nf1!#8K%SCAQBz!0LN+CB!#9\4f8!,wh$SCC!-,%+GQ56Q>M!s]'D!s>&;pQ;qQ;rQ;sQ;p!#;4-!s+/SCE!sA;!,'0UBy!#:$%Y!#:L$B|!#:%%!s6&!,O8+5YQBxf?fAfBfKp+07op+087p+08;p+08C!/[_/!wg%ApB!/[_'!sD%<!s8-!#Ca,3!0b{&BxQ1OO3!/[L$mp!,y&8!/[^d!#DZ/!s+$|p!#D4~!#D47p!#D,-!#@D%qQ7:!#@X$!u}$O3!$x9/2f!#S;8!#Vk&7;!#Vk42p!5?x$!#Yr%6Z!t6$`Q1dQ=!0ot$!-sV&+02hO2SCF!#=V%1p+02[Q3S!#WA&!s\'Q3S!s]1gO2SCGO2fZ!$Dsa!$sA&2mfz!$Ds5`Q!$Ds8i!$Ds8!tA'!sy%nf{!sy6a!sy,SCH!s|0j!s|57Q1MQ2j!s+$!5g-$l!5h>&t!#TR-j!#CG$0120QC!1FN%!6i~9!s[,iO2SCI!sS,!6iz5!+m,&!sU&O3!#Ux+CIO2Q34Q!6iE'CHO!$V_,!$3ROo!#f7Fe!#f7En!$Yx%!wM,30f}!wM6c!xH:l!wJ]mO2SCJ!wM+!tB5d!xi/K!wkJlO2SCL!wkLl!wk2LO2SCM!wn1K!wn2!uUIn!yy-!uR5e!uR/N!uR?CJ!uCLm!uC2JO2SCO!uC1N!z1Y33!z1Gi!z1E3!,2o$!v_E31O2SCP!vb>h!vb/Q!y6I30O2SCR!vqK30!vq2R!}{3Q!y14!uJ?2!y'@i!uG/S!y'@P!u8L1!u82PO2SCT!u;1S!y%X7!y%Gm!y%F!$le$!vW@4O2SCU!vZ>k!vZ,!vW@U!vWL4!vW2UO2SCV!vW0!tU5l!tU-!y,1!zWC5O2SCW!tlL5!tl2W!zW2!ti5m!ti5!x[N;!x[Gq!x[F!,%{$!v,9Bm!uvL8!uv1!vg-8!uP$!v&Ap!v&6!tFI9!tF<9!tFFq!tF3!wHN?!wHGu!wHF>!wH+!ubB;!ub<<O2O2SCX!ueBt!ue3!4|[%pp!#?S%Bp+01P!s`6u!#5a-Y!#?Y-5!$bp4fAO8!$A$,!53C$2SCZ!1983CY!~}$!sR%CZQ!/Rk%nO1SC[f1!sV4!tg5x!#3n-SC\!$DPN3F!x1G|!x1FEO:SC]!#Pd$!$DS$C[Q7i!u6Fv!u61^O3!sdOw!sd1_O3Q3k!sd&C[!vj%!68B&Q6Fn1!6885!u<$WQ6GQC\f!68-$Q6HQC]!/1G$!60M2!67v$nQC[Q1`Q;!347$!$P?'CZf1!u9+5PQ2nf!678$!uBE~!uB/!sj24f3!sjG!#|O$!sm16MQC[!s%&!v-$QC[!688$!v+2!6753nf!683$!tEHA!tE/f!68c%C[f4!sq%!0ug,JQ3qO4SC`Q3wO3SCa!ts+!vt%!ts%2n!69&Hnf!69&$!tsHB!ts0!69Z&nf6!1Ct,!#Q3$+01BO1!$Kn+!s7'2=O2O4!wd%2nf7!s_7C!s_3C!s_-!|+%2nf8!sa7D!sa3D!tB/6O!vh/!sL-E!s]3E!s]+Q2n!wP&9QCaO3SCb!#3u+!vSHG!yg1SCcQ!6zn-2!1ix%!#92O!$X8Fp+01L!#4&ETO:i406Hpi_lopB1140i414HHB2!s4$!5aO%!sW$Z!v&&8!v&$f0QCbQ6O!|+$a!z@$!v8PH!}h3!0S&5!w[-I!wl3I!xK-!vbUV!vbJM!vbFUO:!vX%!vP'012VQ!xX1!uI7H!uI3H!uI5g04V;SCd!#Gw@Q!#KP+SCe!w69I!#<s-fO3!sr'l!/|y6p+01J!sW$SCg!sZ&h!sZ,!tN3S!tN,f1!5gs&pB112]SCi!u<%TSCj!u<AR!#Zf-h!tpFK!yY/!s|;TO2SCk!tm;f0O3i425lemm!xG$42g04WESC!tu$CeQCfO3fLO2QCif0Q6Ng0000SCmQ1E!sH$gQ6N!6N2%!6GT$hO3Q9X!sE&6N!sE23vO3Q3}!s4%O2!{c$2i436Hlive2pB214!6O$&6B!u?/PO2O3Q!xy&!$[U6!v1$!yY&SCn!$[[4!sG&O!%8-&2SCo!$^V%n!tA%f0!/{e$Cp!t-:MO!$\`:!sD&!t',!xx5qO2Q!xs&!u6;L!t-@L!t-/!u0+!t{<N!ss@N!t{?f0!yH%42QCl!t3$!vH%ffO2QCqf0QC`g04YOSCrO!0I>&Cn!0DM+C`!$j^$!~a-C`O3!wP5!$9M-5T!$9M$CseSCtQCs!$9M/CkO2SCu!#Hu@!wM$!{~-2SCvO2SCwO!$9u&CuO1SCxQ1QQ!7+p$CvO1SCyO2SCzO2SC{!$:08CuQCx!$:0%CxO2QCwQCz!7+mP4JQCvQCy!sm'yO2OBO<fGO4SC|QC{!$<693U!#Kj$}!$<6-C}O1SC~!$<6$D!0<G9C}QC~!t='~O2SD1!$<6%!$;I%3=O4SD2QD0!$;I15[O4SD3!$;I5kO4SD!0GN56OO4SD5!$;I~!$;I%p+01@O2SD6O1SD!$92&43QD!%0f$D8!$;L7e!vd$D9O1SD:!s[-9!s[%;!s['!yn:_!yn0D<O1SD=!sm-!%%`$D>!$<8A!$3j?6!-pr$SD?Q!$3m&61!$3m363!$3m5SD@!0f6464!$28365!$28165!$28/!s5&SDAO!$281!s@$!$281DAO2SDBQ1NQDA!$2;26!/#r$SDCeQDC!0f9V!$1c'C!$24/DDQC6fD!$24$DEQBr!}3,1!1mM:!-|f$`!$-qD!0]9V!-k7$!1kS'SDF!-'GF9yQ!-yf$!->0,O7SDG!$#~'DG!$#mT!v&0!#7B$>6!-N5%Q1Qf2f3O2f0!#6}$!sE%7!1Kz$!sE$3f4O2f1!yv0!#~&7f0Q3pQ1JQ2=!#8#+2<O1f`!1l\/!#}7T!#:l42!%Hd'!2;t$!7DA$!sD/O!0Z0'!#}VF!#}PMi44!$B\$!#@,$!wI$!#}Z~!#}Z@i454Hbd0pB214!w+%!0F@%i463Dp!us$46!#>O6J!va?1J!va%g05dWSDH!-xc$5>p!1zU$Qp+05!5,g%DIQ7Sp+04>p!6$MgDJp+04!/~\$!-V%%!#>L$!t<%!,MC%f0O2SDLO2Q1NQDLQ1QQDKQ43Q;N!t]&?!t]h!$9E$SDM!{g$+06!%`H/3Yp+05@p!1=}$!#`Y,!5%S%DNO2SDOQ7i!$ua$!-T@&DN!}F$`f!/fd%!0y}$!}f$1SDP!#A=/U!#A=$DQeSDRQDQ!#>T%C}!#A2DN!#:B0SO2SDT!x[%C~!#A&+DSO1SDUO2SDVO2SDW!#>|>D1QDTQDV!#@zSDSQDU!#?c%DU!#@z%HO4SDXQDW!#@z:V!#=<$Y!#@z-DYO1SDZ!#@z%[!t|9DYQDZ!t='ZO2SD\!#@z1>O4SD]QD[!#@z2\O4SD^!#@z5lO4SD_!#@z5PO4SD`!#@zU!zl+L!zljSDaO!7?G,DaO1O2!#B4ZBO2SDbO1SDc!sy-b!{x%d!#B47!$[&$DeO1SDf!s[-e!s[%g!#B4Aa!zp1hO1SDi!sm-!$@#$Dj!#B4_!#Af$SD!$Y#%!s9$!#B4$DB!#Az0l!-kM;5O!$J+/!-t/T!$EH9><!-Ya:4O6SDm!$A5,!-t9J!s+$`SDn!$>w,!/23+3{!#=u$f2O2Q!-tD6!$<`$SDo!%Ab%eQ19fVO2SD!-Oy$Qp+06:!#5F%q!#7%/e!{;hSDr!$IK%2QDp!t<$fU!/+c/!uw%!-A`R!#=g'7!#=g$3pB2147p!#=m~!#=mIp!#=e,!$n3%DOO2p+05SO6Q6GO;i483HyqpB0148i492!s2&9g05f3SD!29H+QDK!/Gy+!#:g%B012]!#=h+O3eO7!1<^+eQDIQDJO4g05gFSDt!%n2$5?p!1`9$JQ7d!#kE$p+01PQCrQ!#TP$!#Qm$!#PO$!#P<$!#P%$!#On~QD7QD8QD:QD;QD=Q!#N1[D?Q!#MK1!~O4!~I7!/l/-!$P:B!-a6-!0e;G!#s@$!0e#%1JO1SDu!sN$!{_BSDv!s/$!$DuE!{R~!{RU6OQ2{!1\$A!s%~!s%~Q3YQ:y!00&6!s$~!s$DSDwQ2!7Sq$Q!-Qe$f0O1O2Q!'$''<SDx!~<&!-bK'!sO$QDwO1SDyO2SDzQ1WO2SD!sp$7@!s4&|!-bI@DzQ7@!-bIb1JQ1J!-aU&JO2SD}QDyQ7?!-bOQDwQ7!7h$&7?O2O<OBQ1WQ1W!t''!uI$~O<SE0!#5>~!#5>~!#5>~!#5>+!-\;07?O2SE1O3SE2Q5pQ;B!#5WM!#@1$!si%3Q;I!#5c&Q!#5\IE!t$%!#5\~!#5\o!-}O'1`QDz!};$SE5!#JE$dO1g05hcSE6!6=o8!6R24!6>#fOHO6p+03oO<!#>_+!#>B%O4Q!#>Z'!#Rc%7@Q7f!#>Z+QQCrQ!#Qm$!#OM$!#N/$!#Mt$!#Ma$!#MNW!#L<VAO2SE7O1SE8!#Jp+E!%oF$E9!#L<7fO2O2SE:O1SE;!s[-!%mV$E<!#L<A`!#L</E=O1SE>!sm-!%h:$E?!#L<_!0k5&!#L9&2!#gG44!#gG5!#@w~Q5pQE2!#@wOQE3!~;T!s;%!#@q~!#@q{g05j;SEAg05j[SEBO1!#<u+7@!#<u7EC!|W&!#<u'!sO$QEA!0H|%61O1SEDO1SEEO1SEFO1SEGO2SEH!#:\$EI!s_+g05l2SEJQ1OQEEO2SEKO2SEL!sO&M!#=P@EHQEL!#=Pb7@Q7!7}G&7@O2QEGQEK!#=MQEF!sZ&1p!s],EA!sL/!se$Q!ua$!0FW']g05lOQEEQE!7|u&EEO2O<!#>5,!#>&$N!#4f~!#4f<E8QE9QE;QE<QE>Q!#3%<g05m<!x4,OQ3!'=~$N!s:,P!#b&$QEKQEE!%hW&1`QEE!/Gb$EQ!sG,1O!$Eg$SER!s5$p!#41G4!#4114!#4146!#41S!/,k/!#YVT!#qm9!#Ym9Dm!#5&@!/k?%m!y@'SES!-xo+!/6%VESQ5p!/l8,;H!-yb0!#B@DE2Q7x!/4u%B!$wH+!#[WKpB!/1q3!yR$!6wH%pf1!yE-EQf!%sz%!#Iw$Qf1!#Bu%T!#sQ$Qf1!1pD$EU!#s/;!1Nu,!t/$<!z,$QEPf<Q1Jf=!#s,/!0;a$!#7q$!#81$!#Zl%SEV!s/$!%5^B4:3z!7_y$4:i4;3H!s3&!sL$!#Cu~!#CuX!#7v-EBO1!#8M'SEW!#D/$fO1SEXg05m^!6kGKEY!#CD$l!#CD-!3~#+!#CD'Ap!2,S%Q:z!#CD+RQCr!#nJ/V!#nJ$EZeSE[QEZ!#k|%DY!#nJDO!#AB0\O2SE]!yg%DZ!#nJ+E\O1SE^O2SE_O2SE`!#lL>D\QE]QE_!#nJSE\QE^!#8G&^!#nJ%IO4SEaQE`!#nJ:W!#5p$b!#nJ-EbO1SEc!#nJ$Ed!t|9EbQEc!t='cO2!#nG1?O4SEeQEd!#nG2]O4SEf!#nG5mO4SEg!#nG5QO4SEh!#Q;~cQDdQDfQDgQDiQ!#kP[DkQ!#j|BQ!#EZc;F!#EZP1Qf0Q:tO2SEi!#EdSj!s/$!#Ed~!#Edv!}}%!#E%$:}!#D,%kQ1`Q;4!s4&l!#D;@!28-$;>!#Am/mQ!|X%!{=%!{&%!zo%!z\~!z\~!z\q!2-Y$!#XXRQEiQ;3O2SEn!#XYVo!s/$!#XY~!#XY{:}!#;P%pe!v%&:uQ;O!#;g'qep+03_!#;&-h!2+a,o6SErp+05Bp+01i!&^?&p+01Sg060aSEsO6Q!1a>$iO1Q:5!&##$p+01j!$/;,PO1frO4!&3%$!sC6Q!&#t'rO2O1SEtO4fm!$'z%2=Q1p!sa,k!sa-Q!&'a$!x^$1fyQEtfnO6O4!2+&%!tT9p+06m!$,c/]p+05D!t'&!3,]15!5sS%EuO2SEvQ7iQ5[g05:4SEw!&xR$Y!tw&EuQ1pQ9u!t]%SEx!#>A/Y!#>A%yeQEy!#;p:!%8t$Ez!#>UDR!#>U0!tq$|!#<L+zO1SE}!#>],{O1SE~O2SF0O2SF1!#<_9zQE!1\/&E}O2QE|QF0!#>eT{QE!$Fn&E~!#>e%LO4QF1!up;Z!up$F2!#>b-F2O1SF3!#>b$F4!u%9F2QF!2Ci&F3!#>b3BO4QF4!#>_2`!1hF660!1hF66T!1hF~!#_O/EO2SF5!$,]-F5!$,]&!vO4!1ss$F6!sU06!sU/!yP:d!yP0F7!sg0!%mv$!#_=^6!#R216!#R248!#_=W1!0%wtrQ9x!/H/,F8!$+RSSF!0%E'EQ1pf0f1O3SF:!$+@7SF;f!30d%6=fSO!0d<4!$&iYp!$&Y~!$&Y\Ev!$&Y$WO6Q1pQ:1Q5[QEwO1f0!1#I$!6n+']SF<O<!&wJ6!#7C4!sj&O7Q!7aO&+03Y!%m2I5Z!%m26!7$A$lp+02h!%m25p+01RO1!&7,%p+02\p+02Xp+02Tp+02Pp+02Lp+02H!%m284Y!%m262Dp+02@p!%qX'OOp!,ir$;p+020!3We%l!%Bz-SF=!v4$fb!%Cn/3YQ6t!uz06q!sN$!~-$!sZ&O5Q!7S^C!$ht4_!$htIV!$htEZ!tq6^O1!ww?[!ww81p!7_2&i!ww:S!ww'ap+02]p+02Yp!6||&Qp+02!wI$!'by94Z!ww8Ep+02Ap!%y-'!ww%5!ww&1!ww&!&6j/!uO$!'_k&7!+VLI!s/y!&F;%Ff?!w1&!vR$g04G7SF>O2SF!',S/5!1;c%F!41h0=f<f;!w;/Q6[O2SFA!,2X&!+O=$Q7F!ss+Q1J!#a4$FBO2SFC!w22jQ7L!sR,7KQFB!7O%/FD!wK+!4Z5$f0!w?%!3yx%2AQ7Pf>!w<-3Q1!3w0&>QF@!$;]%Vp!4$pr!-bn%F!4,}/>Q1JQ7U!#yc?!ze+cO1!#ykp!tW0!3y{&FE!s<$!3jx4JQ7!4RT&SFF!{?$f>!v]&j!#Gj$!s8&!3yr$!y<$GO2!s$/!~=$!4vpB!5z^U!s-$!6rPCp+03^g062MSFHf!7H=,!#3T7!&Bv73!u]$np!7sb$!#3T7T!#3T&bp+02^p+02Zp+02Vp!7w1&Np!+_m$!#3T7!&C172!w6$Bp!&$&'!{;%6!#3T%2!#3T%!&@g,!7HZ,!uT8]!uT83p!7IM&k!uT:U!uT'cp!0lQ%2[p+02Wp+02Sp+02!th$!&C-94!&C-72Gp+02Cp+02?p+02;!uT%7!uT&3!uT&!&@x,!uM$!7Hr~!7HrU!#613!#5y1!0jz%FI!#5y;!#5n6!#5X3mQ7LQ!#5=;!6g5%2D!#5=@!$[V&Yp!#5=zI!#5=[f!#5=w!#5,'!#4i$@!#4i3!s8%!#4_~!#4_NSFJ!#4b$SFK!$x&&2yg063i!#Bt+!vt$!7J^~!7J^A8G!7J^'8Cp+03\p+05]!%fS$!7Ja5!#3K-p+04H!7Jt&!zAa!#4n8p!#4RD!t9-+04\!t&/!#4C5p!&J:0f!3aO&1tQ!#au%df0Q!9n;,!wz$1SFLp+07o!/BF&!vF$O2p+03LO6f;f9ff!#[D/]!#[D$FMeSFNQFM!#XU:]!#A#$O!#[GDV!#Tu0PO2SFQ!#Y1+OO1SFR!#[G+FPO1SFSO2SFTO2SFU!#YD9OQFR!#YD&RO2QFQQFT!#[GSFPQFS!sm'S!#[G%PO4SFVQFU!us;^!us%W!#[J/WO1SFX!#[J%Y!u+:WQFX!t='X!#[J3FO4SFZQFY!#[M2dO4SF[!#[P54O4SF\!#[S5XO4SF]!#[V~!#[V,IO2SF^O1SF_!#ZA,!&E%$F`!#[\7n!va%aO1SFb!s[-a!s[%c!#[bAh!yk1dO1SFe!sm-d!sm%f!#[h_:!$a=$Fg!#[k+:!#[k4<!$|K6Fh!#[nA!34<+6A!%t6&8_!#Y`~!#Y`~!#Y`D!%vP'?!7P-%f8f7Q!#3i$!|z%!{_%!{L%!{9%!z~~pQF_QF`QFbQFcQFeQ!yA\FgQ!x[D80Q!7MJ+8JO!2@B-!#_6~!#_6~!#_68!x?~!x?~!x?S!&&?5!3^G>!1+F'Y!%HL%!1Ah@!&5c%!1Am@6`!1Am$a!s,%!sD2!s613Q:\O4O!1AzkrQ;f!$9N$>J!&0A2!$o3:w!&5wY!&1nC}Q;f!#|U'!$p#87O6!0J]g>J!409'!0Yf-6gO2SFi!0Yf-!t;fFi!40OT!4-sD!7\OH!1U1'!2i:0!&3f]!&3Z7!$Z\$f4!$sb%!1Sz$6o!0I~+f5Q5nO2Q!3WS'Qf!19S%5yO2Q>P!sW%!4-I$1^!#<t2!s+>!&2kB!2Z+'!&2E,6A!%2`,9O1f`p!&aw%8Jp+08Rp+08[p+08kO!#7X$!#p@~!#p@~!#p@?!'D;0!#Z4'Q1N!s91!wW&efhp$1L!7_^@+03[!#m-8_!t&%!#Y^~!#Y^o!1pP%Fj!#Y^`k!#Y^?!7I?%2B!#Y^@j!#Y^%Wp!#Y^zj!#Y^[d!#Y^~!#Y^&>!#Y^3>!#Y^~!#Y^S!s-$xf0O5!/fY&p+03\!{p9`!{p~!{pw!1OK%Fk!{pal!{p@G!{p&C!{pAk!{p&X!{p|k!{p\e!{p~!{p+?!{p4?!{p~!{p\1f!7c[2FKf!7c[-+03]!|,9!%9~$!7c`?FJ!sn/^!sn9b!sn'!7coS1p+03c!$#kIZ!$#kA!7d[~!7d[Z!~PB6!2>9%Fl!~Pao!~P@J!~P&F!~PAl!~P&[!~P|l!~P\h!~P~!~P+B!~P4B!~P~!~PU!}A/`!}A9d!}A'!7f\~!7f\V!{o+@!{o9!1`n%Fm!{o`50!{o@!7Q/%2G!{oAm!{o&\!{o|m!{o\i!{o~!{o+C!{o4C!{o~!{oaa!{o9e!{o%!7hSM1p+03g!#:&I^!#:&B!7i?~!7i?S!}3+B!}39!4Ok%Fn!}3a2!}3@!4~1%2I!}3An!}3&^!}3|n!}3\k!}3~!}3+E!}34E!}3~!}3V!{;~!{;XC!{;9!9WW%Fo!{;a3!{;@!7UE%2J!{;Ao!{;&_!{;|o!{;\l!{;~!{;+F!{;4F!{;~!{;S!#9F-e!#9F8!90<$!7m$N1p+03k!#9FIb!#9FB!7ml~!7mlS!}1+E!}19!/5s$SFp!}1a5!}1@P!}1&L!}1Ap!}1&a!}1|p!}1\n!}1~!}1+H!}14H!}1~!}1M!{&~!{&PF!{&97!{&&q!{&a6!{&@!5;9%2MQ7Pf?!{&9?QFq!{&&b!{&t?!{&&q!{&/?!{&Oo!$Q[}?!5BX1!{7%If?!{72!s8%!$Q<$!7q71!{>~!{>8!#9A-i!#9A8m!#9A$!7q-M1p+03o!#9AIf!#9AB!7qr~!7qrJ!}4+H!}49!/7r$SFr!}4a8!}4@S!}4&OQ!7y\>Fr!}4&d!}4t!7zN%Fr!{[/A!}4N21!}4x!7{\'!}#%K!7{=0!s8+!7{37!|x~!|x'!zq~!zqGI!zq3D!#8r0>!zdS9!zd@!7]+%2PQ7PfB!zd9BQDqQDr!yr/!4N/$QD!#8$/B!yrO2!#8$}B!#8$7LfB!z#2!s8%!#8$$B!#8$~!#8$<!#7x-m!#7x74!%DG$!7sXN1p+043!#7xIj!#7xB!7tD~!7tDA!{|+K!#7o8!/8l$SF!6\H0@!|1S;!|1@V!|1&RQ!7{u>Fs!#7o%g!#7osD!#7o%!6]9/D!|{O4!#7oxC!|n0N!7}V0!s8+!7}L7!|g~!z`~!z`>L!z`9=!z`&!6_F0Af=!z`Q<!z`@!7`>%2SQ7PfE!z`9EQFt!z`&h!z`t!:zX%F!6`7/E!z`O5!#8]}E!#8]7OfE!zm2!s8%!#8]$E!#8]~!#8]4!#8U,41!#8U8!%6O$!7w%N1p+047!#8UIn!#8UB!7wm~!7wm8!|j+N!|j9!+l3$SFu!|j0!-Ho$!|jN>!|j@Y!|j&UQ!8#5>Fu!|j&j!|jt!8$#%Fu!{9/G!|jO7!#8LxH!|]0Q!8$n0!s8+!8$d7!|Vv!zO~!zO5O!zO9!6Vy%Fv!zO0!6jU$!zON?!zO@!7dB%2VQ7PfH!zO9HQFv!zO&k!zOtH!zO&v!zO/H!zOO8!#8;}H!#8;7RfH!z\2!s8%!#8;$H!#8;~!#8;+!#83-5!#8389!#83$!7zRM1p+04;!#83H22!#83B!7{>~!7{>/!|Y+Q!|Y9!/<7$SFw!|Y0!8&N-!|YHA!|Y@\!|Y&XQ!8&M>Fw!|Y&m!|Yt!8'?%Fw!{$/J!|YO:!#8&xM!|L0T!8+-0!s8+!8'|7!|En!z>~!z>+R!z>9!6^C%F!6{_0!0BI,QFA!7bb+!z><B!z>@!7hF%2YQ7PfK!z>9KQFx!z>&n!z>tK!z>&!6|P/K!z>O;!#7q}K!#7q7UfK!zK2!s8%!#7q$K!#7q~!7}v,+049!#7i8=!#7i$!7}{M1p+04?!#7iI6!#7iB!7~g~Q!|H/T!|H9!/=m$SF!7$V0!8,f-F!7e@,!|H<D!|H@_!|H&[Q!8,e>Fy!|H%50!|Ht!+Wf%F!7%G/M!|HO=!#7`xR!|;0W!8/F0!s8+!8/<7!|4f!z,~U!z,9!6eb%Fz!z,0!0BV,QFA!7fw+!z,<E!z,@!7lJ%2\Q7PfN!z,9NQFz!z,&1!z,tN!z,&z!z,/N!z,O>!#7O}N!#7O7XfN!z:2!s8%!#7O$N!#7Ox!#7G-=!#7G8A!#7G$!8%LM1p+04C!#7GI:!#7GB!8&8y!|7+W!|79!/?E$SF{!|70!80~-FA!7iU+!|7<G!|7@b!|7&^Q!80}>F{!|7&3!|7t!81o%F{!z^/P!|7O@!#7>xW!|&0Z!82^0!s8+!82T7!{{^!ytuX!yt9!6l'$SF|!yt0!0BN,QFA!7k4+!yt<H!yt@!7pN%2_Q7PfQ!yt9QQF|!yt&4!ytt!+iX%F|!yt/Q!ytOA!#7,}Q!#7,7[fQ!z%2!s8%!#7,$Q!#7,p!#6}-A!#6}8E!#6}$!8+uM1p+04G!#6}I>!#6}B!8,ap!{~+Z!{~9!6q_%F!7C-0!84>-FA!7mj+!{~<J!{~@e!{~&aQ!84=>F}!{~&6!{~t!85/%F!7Cw/S!{~OC!#6tx\!{q0]!85v0!s8+!85l7!{jV!ycl[!yc9!9_L%F!7EQ0!0B1,QFA!7oI+!yc<K!yc@!7tR%2bQ7PfT!yc9TQF~!yc&7!yct!+vG%F!7FB/T!ycOD!#6c}T!#6c7^fT!yp2!s8%!#6c$T!#6ch!#6[-E!#6[8I!#6[$!80FM1p+04K!#6[IB!#6[B!812g!{m+]!{m9!/BM$SG0!{m0!87V-FA!7r#+!{m<M!{m@h!{m&dQ!87U>G0!{m&9!{mt!3@]%G0!z</V!{mOF!#6Rxa!{`0`!8960!s8+!89+7!{YN!yRc^!yR9!9f/%G1!yR0!0AZ,QF!0A]+7!yR<N!yR@!7xV%2eQ7PfW!yR9WQG1!yR&:!yRt!3H/$QG1!yR/W!yROG!#6A}W!#6A7afW!y_2!s8%!#6A$W!#6A`!#69-I!#698M!#69$!83oM1p+04O!#69IF!#69B!84[^!{\+`!{\9!/C}$SG2!{\0!8:n-FA!/mp,!{\;P!{\@k!{\&gQ!8:m>G2!{\&<!{\t!8;_%G!7%]/Y!{\OI!#60xf!{O0c!8<N0!s8+!8<D7!{HF!yAZa!yA9!9ff%G!7^=0!0@},QF!0A$-6!yA:Q!yA@!7|Z%2hQ7PfZ!yA9ZQG3!yA&=!yAtZ!yA&!7_-/Z!yAOJ!#5w}Z!#5w7dfZ!yN2!s8%!#5w$Z!#5wX!#5o-M!#5o8Q!#5o$!87@M1p+04S!#5oIJ!#5oB!88+U!{K+c!{K9!'`i%G!7bP0!8>--FA!0'=/!{K9S!{K@n!{K&jQ!8>,>G4!{K&?!{Kt!2d@%G!7cA/\!{KOL!#5fxk!{>0f!8?f0!s8+!8?\7!{7>!y0Qd!y09!'du%G5!y00!0@?,QF!0@B05!y08T!y0@!8$^%2kQ7Pf]!y09]QG5!y0&@!y0t!&/;$QG5!y0/]!y0OM!#5U}]!#5U7gf]!y=2!s8%!#5U$]!#5UP!#5M-Q!#5M8!%cK$!8:iN1p+04W!#5MIN!#5MB!8;UL!{:+f!{:9!/G,$SG!7kW0!8AF-FA!0'+3!{:5V!{:?31!{:&mQ!8AE>G6!{:&B!{:t!2i5%G!7lH/_!{:OO!#5Dxp!{,0i!8B~0!s8+!8Bt7!z~6!xwHg!xw9!9gK%G7!xw0!0?S,QFA!0&S3!xw5W!xw34!xw/!8+b%2nQ7Pf`!xw9`QG7!xw&C!xwt!4B5%G7!xw/`!xwOP!#53}`!#537jf`!y+2!s8%!#53$`!#53H!#5'-U!#5'8Y!#5'$!8>:M1p+04[!#5'IR!#5'B!8>~C!{%+i!{%9!&cL$SG!;15/!8D^/FA!0&s3!{%5Y!{%36!{%/4!{%%30Q!8D]>G8!{%&E!{%t!8EO%G8!yP/b!{%OR!#4zxu!zt0l!8F>0!s8+!8F47!zm-!xf?j!xf9!9fo%G!7{40!0>g,QFA!0&B3!xf5Z!xf37f3!xf,!80c%31Q7Pfc!xf9cQG9!xf&F!xftc!xf&!7{}/c!xfOS!#4i}c!#4i7mfc!xs2!s8%!#4i$c!#4i@!#4a-!&l784!&l7$!8AcN1p+04!&l'I2!&l'B!8BO;!zp+l!zp9!&]%$SG!7}{0!8Gv-FA!0&b3!zp5\!zp39f5!zp,7!zp&3Q!8Gu>G:!zp&H!zpte!zp&!7~l/e!zpOU!#4Xxz!zc0o!8IV0!s8+!8IL7!89|/!xU+m!xU9!9f;%G;!xU0!0={,QFA!0&13!xU5]!xU3!8>+$!xU&!84[%34Q7Pff!xU9fQG;!xU&I!xUtf!xU&;!xU/f!xUOV!#4G}f!#4G630ff!xb1!s8&!#4G$f!#4G8!#4?-!%yO84!%yO$!8E4N1p+04!%xWI2!%xWC!8Ex1!z_+o!z_9!-%$$SG!:@D0!8K6-FA!0&Q3!z_5_!z_3!0&M$!z_&:!z_&6Q!8K5>G<!z_&K!z_t!8L#%G!;C{/h!z_OX!z_x!8M5'!zR%2!8Ln0!s8+!8Ld2!xD,p!xD9!9e_%G!84[0!0=7,QFA!0%x3!xD5`!xD3!8AZ-3!88P%37Q7Pfi!xD9iQG=!xD&L!xDti!xD&=!xD/i!xDOY!#3}}i!#3}73fi!xQ2!s8%!#3}$i!xV3!#3u+!%rJ84!%rJ$!8HQN1p+04!%rJI2!%rJC!8I=/!zQ$r!zQ9!7c/4!8NB/FA!0&@3!zN5b!zN3!0&<'p+03=!zN&9Q!8NA3!/R1-!tf2!9aa%G>!ti0!09%,QFA!/~E3!ti5c!ti3!8Ac-3!88$%3:Q7Pf!'3~,!&1#&!yG$m!t`&!7Mw%G?!|G&P!|GjSG@!|J,!8Kp%G?!zq/m!|JO]!#5hx7!|=07!8LY0!s8+!8LO-SGA!|91!%i=84iO1O2SGBQ88!8HTL!|<$!%i@I2!%i@C{O:SG!<7S'1000i4<3ms!+nM$<!wP,lQG>!xm&Op!#66rl!xj&>!xj/l!xjO\!#66}l!#6676fl!xw2!s8%!#66$!#rj1Q1MQG@QGA!y+1G!,aM$!~g:f!#4O4!8RM-FA!0'43!~d5e!~d3!0'0'p!;-5$!s-$<Q!-Q>2!zN$!y/'f!88Z&!80l%6!-5x$!x}&R!x}tp!x}%!t:%!-1Z%!wV-p!y/O`!~sy;!xz0:!8OD0!s8+!8O:-!uU,q!uU/i!uU4q!uUOa!uUy!%\a/3;!8M60!s8+!8M++!{=/!%e?84!%e?$!{U>j!{U5!03b,QFA!/z43!{U5i!{U3!8A4-3D!{U&@Q!-Hf1!8NjM1p+04!%f|I2!%f|Bp!8OV1!y6%s!y6/k!y64t!y6O!&Vex9!%@Z/3>!8GD0!s8+!8G:+!u4,u!u4O!&P%x9!%T6/3?!8Mj0!s8+!8M`&!{B/!%\a851!{BCn!{B5!8IQ-FA!8IQ3!{B5!'913!8BB-!:y@'DQ!8IP:!{EL5!%^II2j!{EFD!{E-!xp%w!xpOg!xpyJ!xp0B!8J,0!s8+!8I{&!sY$L!sY0C!8Hh0!s8+!8H^$!yI-5!%QU855!yIB72!yI5!8Hf-FA!8Hf3!yI461!yI3!8BV-!:k^'HQ!8He_!yI$!%S=I2n!yIFH!yI4{!#B`7F!8HR0!s8+!8HH$!sQ0G!8GN0!s8+9P!ws1!%E=859!wsC6!ws5!8GL-FA!8GL3!ws5!&0/3!8AZ-3!&0/%3LQ!8GK_!ws$!%F}I32!wsF!8H7/!w5'I!#:w$!w81Jp!8G>%9Q!wd&!s@'Kp!8F5%9R!wS/!%9#85=!wSC:!wS5!8F0-FA!8F03!wS5!%rd3!8@k-!:Pj'P!8F/c!wV$!%:jI36!wVF!8Fs/!w#'M!#70$3Q9S!w#/<!w#9@!w#C=!w#4p!-nI&!w&,!8=/'faf]!w&8!%e{3!#a6%!w&%!:G;&S!w&&F!w&3RO5Q9|QFF!'X:1!#At%!-[O27!,`K&!-[t$!=Lb265@SGD!w+%1O3O3SGE!xQ$p!8mM$p!7No4!t7;!1r{'GF!t:7Q!t5%7!t5%!4~A&!7s61!s{4@!s{+!&88&1Q:1!t&:8O1O3f1O2Q:1QFFf2!7sA,!7s5'!t14!1ec'GH!t1E;!t1$4O2g051c!sK:<!sK$5Q1JQ3qf0g04WgSGI!sA$QC`QCrO3O6!7V2,J!7t@'Q3q!tQ'!7tn-J!80I+7@!sG&!6~Z07E!'HP$GJeSGKQGJ!'E[95EO2SGLO2SGM!'HSC3>!'Af/GNO2SGOO!'F:&GMO1SGP!'HS+GNO1SGQO2SGRO2SGS!'FM8GMQGP!'FM%GPO2QGOQGR!'HSSGNQGQ!sm'Q!'HS$p+029O4SGTQGS!uy;FO2SGUO2SGV!'HY-GVO1SGW!'HY$GX!u2:VQG!+f9&GWO2SGY!'H\04nO4SGZQGX!'H\17LO4SG!'H\57\O4SG!'H\58@O4SG!'H\~!'H\,31O2SG^O1SG!'H\,G!'H\$G!'H\75VO2SGaO2SGbO1SG!,'S,G!,'S$Gd!'H_@3P!yw1eO1SG!,'e,G!,'e$Gg!'H_^7!7'3$SGh!'H_'7b!'H_37d!'H_6Gi!,F+47e!'3S$!,F+,7fQ!,F+07f!,E<&!t'%!s5%SGj!,F+2!s@$!,F+1GjO2SGkQ1NQGj!sn'!,F+&7!5HI$SGleQGl!,F+\DDQC6Q!,El-!+#dT!7k[P!8@[H!+Q&+7SGm!7oG,!t;w!+b''O7SGnO6!':KH!#4L&MQ>>!#:W$;!8Y6$!7ja+MQ1`!53C%Go!5g,$ET!sJ0!s++!'9J'f0ffQ1Jf`!'O55!,EmN!#9,-\!#9,$\!#9,'!6x\p!'9d~!'9d^6GO4!#>C%6O2ei4=2Hn!sH$=pB0135!s+$4f1f!7hv9!sL-6Q:nQFFQGEO2ef6O6Q7hQ!#A\-O3p+08!0+B&5Cp+03Qp+01H!#A&+QGF!#D`$,!3Tu%Cf0f3f2O<!-B42!sf$!sa<O7!++s/!sU&!tB1FQ7i!'}0$!t$2Dp+01I!#Ac+QGG!t$?D!s''3R!s_&!1|x%!#IYLE!#IYI<!#IYEV!-A035Fp+01K!uG&:O1QGH!uG?G!s''3Up!/_}+!#D5%!%fI$O!0$e%!8^7/!w#'Vp+01MQFF!x4+T!'d}+FLp+09V!'d`,5C!+2=$3O6f<f8Q9!%']$@Q7i!#<3-CO2SGp!-+4,!s8%!#jM&!,;['J!,6'+!~'%QCmQ9ZQ3oQ!8]f'Q9\QGLf1O2SGr!s6$]!t#/EO2SGsf1O2Q9^Q!s0%O2SGtO2SGu!sx&!sr%GuQ9XQGrQGt!7m0+7!7n-+!,it%;[!uA/GO2SGv!#:i&f1!7yY'Q;9!#H&$!|`$!/Mf%2ZQ1J!7n5-!,m1&!'}T+f0O4QGU!#;c+J!5vU+1Q!v2&!t$/Q1V!6>3%!,ka$GL!sb/1O!5OH&W!sY$!8Lt$!#Gk,F!#Gk%weQGw!#Dm%GV!#GND?!#@U0xO2SG!=E&%GW!#GF,xO1SGzO2SG{O2SG|!#E:>GYQGyQG{!#G>TxQGz!#Ey&z!#G>+:O4QG|!#G;/GvO2SG!,f//G}O1SG!,f/%H!,f/9G}QG!+F?&G~O2SH!,f/14oO4QH!,f+27M!+E-67]!+E-68A!+E-~!+E--32O2SH2!+Cn-H2O1!+E-85!+`;$H3!sU03!sU/!y::Q!y:0H4!sg04!sg%!#Fc]c!+E-07c!#F`4e!+E-~!+E-0G!5?m+Gm!#B4ZE!/b,'!#Az'U!u60!#Aq-UQ1JfT!'j$~!'j$~!'j$D!'_p%3O3O3i4>3Hy0pB014>i4?2!s2&?Q9qQGpQ!#93%!8[t$!/Fp,!#?B$MO3Q!7x&$!#c=$Wp+01N!+W~$p+01_f=f9!7Vx+:}!,:_$H5Q!,<3$:uO2SH6O2SH7Q57Q!#Vm$;0QH7!sY&;4!sY&8QH6O2Q;6QH5QH6Q!s7$!+a,JJQ1JQD}!7nR$H6O1O6Q!#U-$!#Se$!#SR$!#S?$!#S+~QG_QG`QGcQGdQGfQ!#QD[GhQ!#P^1!+a4R!,lbV!+aK$!5'f,!+y5?2!+iV/!+azF!xa%En!#@,$`QE3QEi!}]&!+a~L!s+$!+a{~!+a{x!7E7&FF!+aq%!7gG0!|d&O4Q;Pp+03Xp+01O!}-%1_f>f:Q!7cq1FFQ3rQ!7cK?FFQ;XQ!7bc5!7af-;_!,j^'7@!,fE$!#ah2L!#@{$H9eQH9!#^j:L!#;5$:!#A:DE!#:~0;O2SH<!#?='H:O1SH=!#AB+H;O1SH>O2SH?O2SH@!#?P8H:QH!7zn&H=O2SHAQH<QH?!#AMSH;QH>!sp'>!#AM+@O4QH@!uv;M!uv%B!#AY-HBO1SHC!#AY%!5O;9HBQHC!t='C!+':255O4QHD!#AV2S!#AV7c!#AV7G!#AV~!#AV/8O2SHEO1SHF!#@A,!>0?$HG!#A\7!v8$HO2SHI!#@v/I!#A_EW!y_1J!sg0J!#A_ci!#A_1i!#A_4k!#A_B!#a>$l!#a>4m!#a>2m!#a>0!s5%SHK!#a>3m!#a>4HKO2Q1NQHK!#a;3n!sn&LeQHL!#a;g!'px/!#9y29!,g]Z;H!7^I]9y!7c/'!5>h+HM!#`gD!8mF0!'uV+!#<,Wn!sv0!u-JE1!u-4N!5n_P!s+$!'uV1Mf3!,{x'f2!7^r$0O2QGo!y4$!sA+1Q1df!-%S%!-%i-Q7?!-%jG!7~&$!:EK%O2Q1Jfafb!-%fkfXQ1dfW!:fu$!#:E-!s7$!#c$~!#c$~!#c$U;MQFF!7\j-FFQ;vQ;wO3!8Kz$!7\0U7H!5L%$xp+01OO1g058W!#I`%Yp!1o{$!$8v&3?!0Me$b!#?u$?f;!7yg-!sN1Q!+yz&!$S#%O1SHO!x,0!sV1!#?X6G!#?X%PeQHP!#YU&!,~nD3@!#8`0QO2SHR!tE%G!,~n,HQO1SHSO2SHTO2SHU!#Wc>H1QHRQH!+CBTHQQH!+CB&HS!#?-+;O4QH!+CB:5H!#?-$!#yg/HVO1SH!#yg%H!#yg9HVQH!#yg&HWO2SH!#yg150O4QH!#yd3N!#?17^!#?17B!#?1~!#?1/!x-$Z!#=h/Z!#Ya;!~m$SH[!sU0[!#?$E!+~;0H\!sg0\!#?$cd!#?$1d!#?$$Gk!#>nAg!#>n4h!#>n2h!#>n0!s5%SH]!#>n3h!#>n5!y^$^Q1NQH]!#>q3!#A-$SH_eQH_!#y-n!s%5!+:41!8q|-!8qE7Q!5J%=!s+$6`f8!/J;,H!s50!8po1:\!sR1a!s5/!/J$A8!s65_Q1pf8O2SHb!se$!tG/3!sq6:Y!sI0!s22!t+2:^!+;gK!#|p9!/K#I6c!/K#5C=O3Q!8%2O!7zu`!/HU&7!,b>$H!5IK%!#B:+HM!+:ba!,Rm$H!5MwJ!8$7a!/N_':!$-l$Hd!+=:+6c!+=/l{Q5pQH!9GLh|Q5}Q!97]4!xG:DFQ!#F6$O!5M0oi4@4__x!sL$4@Q!#3M:!/In'4!#5|'f8!5Ln$!#5c'!#Fr+f7!#Fk11V!#Fk&!sm&3f8O3Q!8#:$8Q:k!sR&bf9!+=l$!sr+7!t5$9!sr+9!#G_$!6[ZH!$'b7!+>-9!/Is,4@!8n=&8!6Pz%2=!#8S$!s6&!#yk&87Q!,{-$!#<C'RO!':E$!#B\&oO1f?p!+}b%3Np+0:Mp+0:Up+0:Yp+0:aO!#GV$!-L$l3e!#DQ03HO!#pR$!#DN7eO1!#Ia~!#Ia~!#Ia^!#Gx1HOO3eO9!,B++!#Hi6O4p+08!1_\&5L!s''3Zp!8eK+!$$W-!&N@%HeO2SHf!,B/$!,2t$4!$$<%HeQ!,As07H!#Hg%geQHg!#FA%H!#{>EA!#BG0hO2SHi!x^%H!#{>,HhO1SHjO2SHkO2SHl!#Fi>HYQHiQHk!#HgThQHj!#GP&j!#Hg+<O4QHl!#Hg:!,%y$Hm!#Hg/mO1SHn!#Hg%o!t|:mQHn!t='nO2SHp!#Hg11O4QHo!#Hg2O!#Hg7_!#Hg7C!#Hg~!#Hg/4O2SHq!#GO/q!#Hg;YO2SHrO2SHs!sX0s!#HjES!yI1t!sg0t!#Hjce!#Hj1e!#`l4g!#`lB!#qL4F9Q!,?B+7l!,?B~!,?B~!,?BMHfO2p+07FO6Q!,>z3!#46;!,>z'!83y,!$6\$AO1Q!>0m,p+07I!#3{%ueQHu!#3{&m!#3{DB!yX1vO2SH!-o`%Hn!#3{,vO1SHxO2SHyO2SHz!}}?HpQHwQHy!#3{TvQH!-p?&Hx!#3{+=O4QHz!#3{:JO2SH{O2SH|!#3~/|O1SH}!#3~%~!u#:|QH!,PR&H}!#mo32O4QH~!#3{2P!#3{7`!#3{7D!#3{~!#3{/5O2SI0!~`/I0!#3{;ZO2SI1O2SI!$0y/I2!#3{ET!yI0I!$13/I3!#3{cf!#3{1f!#3{$H^!#3iL!+]?2!/vv+!>6W0!/vv$!1>o$!#Sm0g050Q!s-%1:!sl$YO2Q5V!/wN&!9F@;!>5_f!+a-<!+dK96!+dKF!/n|q!+fj\6k!#lmG!>5-$!8<w1!#MK]!+cE3!8=@'5O2Q>ZQ>[Q!9j=%NQ1OQ3Pf5!0%-$I!6-B$QI4!8=U8!#KqN!+bs%!+bp+7mQ2=p+09np+0:6p+0:Kp+0:Op+0:WO!#;[$!#;a~!#;a~!#;a>;zQ!8>]07J!#:b$I5eQI5!6O>&Y!>{m$I!8>e+1Q!8>h%!5wR%I7Q!8>m<I6QI7!-36%!#9|'3Y!#9v&p!,rm$!ss+!#m3$g066e!8>`'O<!8?R%;~O<Q!8>^$!#:%9KO2SI8O2SI9!#<iDD!#6F0:O2SI;!#:]'I9O1SI<!#<q+I:O1SI=O2SI>O2SI?!ug:9QI<!#:p%I<O2SI@QI;QI>!#<|SI:QI!$+\&I=!#<|+?O4SIAQI?!#?M&:!#<e'H=!#<]$IB!$,W>HA!#<U14O4SICQIB!#<X2RO4SID!#<[5bO4SIE!#<^5FO4SIF!#<a~!#<a,7O2SIGO1SIH!#;I,!0x$$II!#<g7\O2O2SIJO1SIK!s[-J!s[%L!#<jA!,6G0IMO1SIN!sm-M!sm%O!#<p_!#jF%IP!#<s+h!#Ip4j!#Ip5SIQ!,vO`!#9m8!8EFJ!6,[$!8E;O<!?'?$Qf1!#3X-R!8EA9SO!,'}~!,'}~!,'}B!8Eq1!~6$hQ:xO2e!#5@&l!#KD+O2!sA%O4Q!8F;~!8F;?!9b6'!#M',71!/Z#6!u,,!%8d-!s1+Q!8F[;6[O4SIS!sg&C!sg$!s2%BO1!1JM4pB013@!uz&2!8F^KFAO!0Kg+!s+G!8FX=Q!8F,M!8Ec$!8EC$!8E096[!14T%SI!1`W$CQ!8Dp2!vB%UQ1!1-601E!|l$DQ6[O3SIVQ!8DH-SIW!0|Q<1!tF&SIX!/Du$!8D8+SIY!xK:F!#HU$O2!s$,!sY$Z!tC&!8DG5!8DD~!8DDR!8+a?!0,J\!8D0'!vC%lO1!8D7&!z;&P!z;$SIZ!8,hM1`Q6pQ<\O2SI[Q<bQ!8>oJ1!8>om!6-hN!8>'N!yt84@!#3AF!#3-&4B!#3-+4A!#3-<!}^^!}C%!}'%!|Y+!|&;4EO1O3SI\O3SI]!|0Of!69q'!&+k&!8&]'!8@&/lQ6pO2!8&=$I^!sE$o!s+$!u5%v!1T13!8>2$!tl%?!vm23!vm3@!vm-?!vm7O!66Y5!s-&!6;20!%Q]'!s+~B!84N~!84N~!84NX!y+$!8;z~!8;zf!#6?kk!#6?,!#62O!#6#%z!#6#~!#6#~!#6#J?!#6#OA!~8-@!#6#~!#6#ID!#6#$_!#?-P!#5|C!#5iS>!#5iB?!vW->!#5i~!#5i~!#5i~!#5i~!#5iBQ!8C4G1p+05O!~E~!~E=!%Ly2!=bW%I`O2SI!5fM6!%Le4O!%Le1!#tw&Tp!2nu$2!5^]$!#Hz8H!#3'N3J!#N4,I!#3'~!#3'H3M!#K0Tf!6Tq:I!5i@,1Y!8F&E!%+l+NO2!$ED+!8F3+!s@%!#Bn+Q!#NI+n!%/4-!se,!8F32!sC/!8F,+!#]]2NO2SIbO!8[%/!#5&3Ib!#5&'3G!#5&A!y+&!sS+!#5&\!|b8!%4T4F!%4TE`f0!|;3!'IS%IcO2SId!%V<0!1+1,!%VB'p!1A+,!2[r$fk!|a8!'Ie3!2\9%p+03ep+03ap+01T!|x'O!yN'5J!%XP8NO!-%]$1`Q!8Gp$T!uA$KQId!8Gp2F?O2SIeQ!8Gk,!8G`'IdO2SIfO2SIgQ!8G5,F>Q=Bg067IQIeQ3yQF>!#l:/K!#l:%heSIiQIhQ!#gX$!#fd$!#fQ$!#f>$!#f'~QIHQIIQIKQILQINQ!#dF[IPQIQ!80QM!0}X$!#co2!$K1%!#ct'!7%t]!8Gf7;!9wp,;Q!8GJ9IjO2SI!#w%&SIl!t>AIk!8GJS!t0%mQ1NQIj!8GJ1pB!1$UPSIn!s/$!#do9!0b|%{pB!,Xp~!,XpY!v'$F>O2Q1NQF>!8/n&Io!8Gz'!|a$!%?\&!8Gz=7!'Ol%Ip!#9g,!8Gz&IcQ=KQ!|s~!|s~!|s7!#mU?=LQ!8DF-7o!861$80!$G~'Qp+0:Y!8?Y5!#{~~!#{~~!#{~2IfQ3yQIcQ!#6V~!#6V~!#6Vc!8EN482p+0:Cp+0:Lp+0:Tp+0:\!xs/!15Rlp!#3x~!#3xeIc!#3x$Ic!8E~8!yM~!yM~!yMf=QQ!8BC+:X!y9%!$Di,!y9~!y9~!y9N!8B`=+05O!#DS$!#HP$CO1QId!%T--Q1!0k><I8O!0aQ;!st$!$$D+SIqO3SIrQ!0_{;H{O3SIsQ!0[WG5JO2SItO3SIuQ31QH|!$0F/I!''$%SIvO2SIwO2SIxO2SIyO2f8!8E,%Iyp+02KQ:5QIrQIxp+02G!s4$sQIwp!9{k$5QIuQIvp!-<;&>O!8E,2FAO2Q!8E$HXf!8E$0+05Nf!8E$RIcQ=U!#>6~!#>6~!#>6SYQ!8<qM7o!#8g'G!#>W1!8<q7!#>_~!#>_~!#>_:p+07I!8=I'IcQ!8=$$Ic!$uJ0QIp!$uH-!s5$!$uF&!s3,!$uA,!s;'!8=$77!>qj%Iz!$2]%{!#9~%{!$2G/Q=_Q!sI&Q!8<p67!'fi%I!7p0$SI}!$As%}!88v2Q!sI&!8<k47!'a%%I~!$J&%!89#-Q!s<'!8<f-I`!s:%I`!ue,A!s<+1!8<f+7!'YN%J!8A0&!8<f%7R!vz1p+07S!$yF2S!v~,!s5/!$yC1S!w&7p+07!9gv$SJ1!vw%J1!vw3!sK,!8<f47U!sd&!tN$`QJ2!8<f5!sK&!8<f17V!ve6!s>-!8<f07W!s<$!s0$!vk-!s@,!sP,X!s6+=jQ=kQ=lQ!8;g07[!#VE$J3eQJ3Q=vQ!80$,7]!80$/:3!80$6!|-$!06\$j!s+$k!s+$l!s+$!15X:!~D$!8/WCJ4!|y,p+03SQ=z!#Z#8g068dSJ5O3Q={!sI9QFH!8/f,Ic!vC$!&S4%p!3g+$!8/f-`Q1d!#`^-KO2!-Nw-Q!8/X;!'vh%Ic!so:JO2SJ6!sr/SJ7!sP'xQIcO2SJ8!s7'Q!#3Z'1nO2SJ9!|`-c!yK,SJ:O2SJ;O2SJ<O2fOQ:5QJ7QJ<!%k92]QJ6p+05:O6!sJ$8QJ;!#;&~!#;&~!#;&R>5Q!8,R%7o!8,R,:@!0#mlp!#:J~!#:JV:5QJ9QJ:!xR~!xR~!xRV9Q!8'c+7!xM$I!$i5~!$i5~!$i5EJ!#GK+!#?|+!8+;&+05J!#K:$I!<Ym$!8+;+!#5V%!8+;-!#5;$!#^:1>;!sN%QIp!/_]'1!yb~!yb~!ybV=Q!8&j+7o!8&j8!yf~!yf~!yf;!x{-JO2g06:?!s7%!82w%!yg$56O4O6!#G,0<iQ2~Q<iQ3!9Z%+f0O!9Yw,!yR$V!yR&;0Q>BQ>DQ>E!y^~!y^~!y^O1p!s%3!8&e4!%;1/2!%<c=6!7`8$!8&|:J=!%=K,!8'1=:\O4SJ>f!8&zv2Q9lO1O2SJ?!%7+g!%;Y&J?O!7]n9!8$;e!7~B47oQ4!7~B+DfL!#iy2!t9%!~e~!~e~!~e:!%kq'Itp+05B!#RB'!7~|,!$%A,!#9#-!#8c~!#8c~!#8cP!:InM:VQ>R!$t93SJ@!~Z8!1l13:\!7k\,!7~z6;d!7kv8!~Y%a!1ke<O!8#4~!8#48!%E;+;hO7Q;o!~rcqQ1pQHdQ>V!%aq1!#3qe>XQ!%H<&!8#A~!8#A3!@,:-!u3V!8#A$!%Fx4!7~l0!1hPmB!:ErB1!7~w$gf7!:EV,df5Q3S!%EC$SJA!#RE%3lf8!:Ej%!7l4$;sQ1`f9f:!s]%3S!7kvM!$@c%!%D}L!8#';Q=0!8#-07o!#5V-nO2f!@'N'!#uz$!#d9/!8#?$!#8@$!#D]~!#D]~!#D]>6pp!%5L%!#C]'!#W\%<!8#o$JB!8#o-I<!$l2,JC!8#oEJBQJC!0,zbI<!s%$@!8#o-!7~t,>`O<!#:Vm!&-x$!#:\MHFQHG!#:V~!#:V%!}Z:pQ!#:09!#Da08QHa!;Mu;8Q:Y!%ZQ7!s6%Hb!%\D0!#:k5!%];$!#;?$^!%\r1!s}6!#F2r:sO2SJD!#8;J!%we9o!#9TF<2QJDO!8#Q,>HO2SJE!$7g+!#:`_!;fz,>cQ>d!%YLK!8$Pf!#:`a!u,+JE!#I`;f!#:kv4@!#:q%!|4>1`!;vb%Q1Mf9!#5$%42!%YZ'2Q1`f2Q>!-om$f6Q;LO2Q!;HB'!%+g%1Qf:f;!8;N-f7!#5k+f8!#;&|4@!#;0$!8$-@Q4D!#;1-aQ!:/52!#;=%O2O1fEfMfQ!#;;5lv!#;;~!#;;~!#;;?!8$|'=!8$|~!8$|Q!$Lm1!4fJ'JF!$V#GR!$V#9Wp!7}U/!$Sq8K!#L?$G!$V&KM!$PR,L!$V&<SJH!$V,~!$V,/P!$V,TSJI!$V0;JF!$V0,!8$U+SJJO!$V3E!Aid$JK!#s@+!#EC,Q!$V6-SJL!sk&!$V93!sk&!3gL&!$V<3!sF&NQ!$V??QO2SJO!$V?0SJP!$VB3JO!$VB+J!$VBB!yG&Q!sV,!$dI]!+,3$3!|r~!|r4J0O2SJR!|hHP!|h:Up+01Z!|hBI!$_i@!v`ApB!$_W~!$_W3N!xC%S!$_ZQ5!82#9JR!|P-Z!82#;!|M7O!$_Z;O!$_ZFO!$_Z>O!$_ZDOO2SJT!$_ZAJT!|>,H!xG24!|>3I!#6-,H!|;K!$_36HO2f4f3Q2:f2O6!838zF?Q!#9mpJGQJHQJIf7!837%!#6E,!837%!#6'$!#5d$!#5J$!#50$!#4YQ6Q!#4DN!vS/!83EL!82^8!#=W1!4w+'JU!vhHS!vh:Xp+01]!#3mAL!$lXON!zL-M!#4#~!#4#IQ!$lXU8!85T9JU!#3|,]!85TA>n!#3|-R!#3|;R!#3|&!85\0>p!#3|-R!#3|0>!#3|/R!#3|,>s!#3|7RO2SJV!#3|BVQ>!#C<,!xV07!xV3L!xV-K!{sC!#3t6LO2f8f7Q2:f6O6f!85EV!84^8!|:2!4y8'JW!|:HU!|::Zp!8;q/JS!{yLP!#;B$X!s5&O!{|~!{|KS!{|V:!87>9JW!{|-_!87>A>v!{|/U!{|<U!{|+!87F/>x!{|/U!{|2y!{|/U!{|/{!{|8UO2SJY!{|CYQ>z!#53+!xY0:!xY3O!{|-N!{|D!v4,|!v4/V!v4<V!v4+!87{/>~!v4/V!v41?0!v4/V!v4-?2Q34QGb!uu@GaQ?1!uT,!uu0;Q!{;A!uc,!~_7PO2f<f;Q2:f:!~_%!v&$?3!v&/X!v&<Y!v&'!87C0?5!v&/Y!v&26!v&/Y!v&/8Q34QHs!v&@HrQ?!%8T&R!v&2>!xy3S!xy-R!v<B!uV7Z!uV+!87a/?:!uV/Z!uV2;!uV/Z!uV/=Q34QI!$~%A1Q?<!u5,!uV0?!uV3T!uV-S!uV?!xj7TO2f@f?Q2:f>!xj%!uu3\!uu+!87;/??!uu/]!uu2@!uu/]!uu/B!xM$I!xMAHQ?!%|K&V!uu2B!uu3W!uu-V!uu@!u2,C!u2/^!u22D!u2/^!u2/F!#4k7^O2SJZ!#4kBZQ?E!u$,!uI0C!uI3X!uI-W!uI=!x>7XO2fDfCQ2:fB!~&'1pQ?G!uh/`!uh2H!uh/a!uh-<_!uh8aO2SJ[!uhC[Q<^!u;&Z!uh2F!uh3[!uh-Z!uh>!u&,I!u&/b!wl/K!u&8bO2SJ\!u&C\Q?J!ta,!u&0G!u&3\!u&-[!u&;!wj7\O2fHfGQ2:fF!wj'77Q?L!uI/d!uI/N!uI8eO2SJ]!uIC]Q?M!tt&^!uI2J!uI3_!uI-^!uI<!tc&P!tc8fO2SJ^!tcC^Q?O!tB,!tc0K!tc3`!tc-_!tc9!w+7`O2fLfKQ2:fJ!w+$31Q?Q!u&8h!ts$!u#?!sS-iO2Q?R!t^&b!u32N!u33c!u3-b!u3:!88RT!87k8!#H>1!7g0'J_!#H>Gk!#H>860p+025!#QRAd!#QROf!v4-e!#HT~!#HTIi!#HTU!8:^:J_!#HT+25!8:^b!89w8!xX2!7db'J`!xXHl!xX:1p+026!xXBe!xXPg!xX-f!xX~!xXKjO1O3SJa!x[R!8<m:J`!x[-6!8<m-J!%@G$!8<m$!8<P;JbQ!8<3,!#4t5eO2fQfPQ2:fO!#8z$!yI%!yF<Z!yFF!7az'Jc!yFHn!yF:3p!8@;/!w89g!yFPi!yF-h!yF~!yFKl!~xV!8=S:J!825-!8C2-Q!8=6C!8<O8!xE18!7_R'Jd!xEHo!xE:4p+029!xEBh!xEPj!xE-i!xE~!xEKm!~e%e!xHR!8?E:Jd!xH-9!8?E-?_!~47iO2fUfTQ2:fS!~4%!xg<`!xgF!7\D'Jf!xgG71!xg:6p!8B4/Ja!xNLl!xN-k!xN~!xNKo!}mV!8@/:Jf!xK-;!8@/G!8?H8!w|2!7Yd'Jg!w|H2!w|:7p+02<!}eBk!}ePm!x=-l!x=~!x=J40!x=V!8B;:Jg!x=-<!8B;+?d!}`7mO2fYfXQ2:fWO6!$70$!8A2;?!$1jE8!7Ve&!xbH4!xb:9p!8E$/Je!xILo!xI-n!xI~!xIK2!xIV!8B}E8!+;F&!x[-?!8B}+!8BY~!8BY|!y`2!6I1'J!5wp-!87Q@!yy5I!%^$26f!6,5,hQF?O1SJ!5R,~!8BP;!zy14!&7X,4!&7X7QJ!5x+?+06N!8Bi$Sf0QJ!5x%2!z^9BO1O3!sZ&!4j[7!8Bh$!8B[-!&6[-!&t&&!&6[+JjQ!&6[1IVQ!8BG-SJk!|CCC!|C=!s82!6D+S!s-&!7xKc!s-&!8B[+!#6[441O2f]f\Q2:f[O6!8Ao~!8Aov!}D2!8jR'Jl!}D^K!}D?!}<~!8Ak=!}<2E!}<-D!}<9l!}<BP!8B+$Uf0QJl!}<2I_p!8Lz=?q!|{9!|c%JkQ!&5i8!{{~!{{ZQ!{N~!{Nj!-}J88!6Mj'J!9@A,!8B?A!{N5L!{N~!{NB!8B;:!{N2F!{N-E!{N9m!{NBQ!8BT$Vf0QJm!{N3\!sA&!{N9s!{NB!#8oAF!#8o~!#8op!#8g65O2faf`Q2:f_!#R~$!|6~!|6cP!|69!8s,'J!6-o-D!|6RN!|6~!|6B!8BC:!|62!%~h,4!%~h7QJn!|6BS!8B\$Xf0QJn!#BtGG!#Bt&!8K}:?u!|Oa!uL$SJo!|R~!|Rh!{}~!{}b!-~U88!6R6'Jp!{}-!8CW@!{}5O!{}~!{}B!8CS:!{}2!$O3,4!$O37Q!uw$!{}?T!8Cl$Yf0QJ!8\c2Jo!sA&!{d9w!{daI!#95~!#95h!#9,69O2fefdQ2:fc!#9,~!#9,>!{}CS!{}9!8|p'J!6;/-!8C_@!{}5Q!{}~!{}B!8C[:!{}2K!{}-!$T%7QJq!{}BV!8Ct$[f0QJq!#8|GJ!#8|&!8M+:?y!|>a!$cp%r!|A~!|A`!{l~!{lY!/#`88!$o6+s!{l-!8Do@!{l5R!{l~!{lB!8Dk:!{l2!$Sz,4!$Sz7Q!uw$!{l?W!8E+$\f0QJs!#8k2r!sA&!{S9{!{SaL!#8k~!#8k`!#8c6=O2fifhQ2:fg!#8c~!#8c5!{lCV!{l9!9-]&SJ!6El-!8Dw@!{l5T!{l~!{lB!8Ds:!{l2!$b@,4!$b@7QJt!{lBY!8E4$^f0QJt!#8ZGM!#8Z&!8N3:?}!|,a!$p/%u!|0~!|0X!{[~!{[P!/$k88!$`l+!8fg-!8F/@!{[5U!{[~!{[B!8F':!{[2!$\G,4!$\G7QJv!{[BZ!8FD$_f0QJ!8f|2Ju!sA&!{B8!8F/$@1!{B[O!#8I~!#8IX!#8A6AO2fmflQ2:fk!#8A~!#8A+!{[CY!{[9!>Q@&SJ!6QQ-!8Ez@!{[5W!{[~!{[B!8Ev:!{[2Q!{[-P!{[9w!{[B\!8F7$af0QJw!#88GP!#88&!8O::!8F;$@4!{t[!%Z@%x!{w~!{wP!{J~!{JG!/%v88!6_J'Jy!{J-!8Fu@!{J5X!{J~!{JB!8Fq:!{J2R!{J-Q!{J9y!{JB]!8G2$bf0QJy!#8#2x!sA&!{19!wN$@7!{1[R!#8#~!#8#P!#7w6EO2fqfpQ2:fo!#7w~!{JD\!{J9!1x7&SJ!6[[-!8Fh@!{J5Z!{J~!{JB!8Fd=!{M2!$mD,4!$mD7QJz!{MB_!8F}$df0QJz!#7qGS!#7q&!8Or:!8F~$@:!{f[!uL$SJ{!{i~!{iH!{<~!{<>!/'+88!6cq'J!8o7-!8G`@!{<5[!{<~!{<B!8G\@!{?2U!{?-T!{?9|!{?B`p!8Gu&ef0QJ!8oU2J{!sA&!{%9<!s+$=!{%[U!#7i~!#7iH!#7a6IO2fuftQ2:fs!#7av!{BC_!{B9!5D]'J}!{B-!8GP@!{B5]!{B~!{BB!8GL@!{B2!${&,4!${&7Q!u}$!{B?bp!8Ge&gf0QJ}!#7^GV!#7^&!8PR:!8Gf$@@!{[[!uO$SJ~!{^~!{^@!{1~!{15!/+I88!6hL'K0!{1-!8HH@!{15^!{1~!{1B!8HD@!{12!%$j,4!%$j7Q!u}$!{1?!t:%p+02hf0QK0!#7M2~!sA&!zp9B!s+$C!zp[X!#7M~!#7M@!#7E6MO2fyfxQ2:fw!#7Em!{1Cb!{19!5FB'K1!{1-!8H8@!{15`!{1~!{1Ap!8H4C!{42Z!{4-Y!{491!{4Bep!8HM&jf0QK1!#7?GY!#7?&!8Q+:!8HN$@F!{M[!uO$SK2!{P~!{P8!z{~!z{+!/,i88!5KL'K3!z{-!8I0@!z{5a!z{~!z{E!8I+@!z{2!%63,4!%637Q!v$$!z{?fp!8IE&kf0QK3!z{2K2!sA&!zb9H!s+$I!zb[[!#71~!#718!#7%6QO2f}f|Q2:f{!#7%d!z{Ce!z{9!6qL'K4!z{-!8Hu@!z{5c!z{~!z{E!8Hq@!z{2]!z{-\!z{94!z{Bhp!8I2&mf0QK4!#6xG\!#6x&!8Q[:!8I3$@L!{<[!uO$SK5!{?~!{?0!zj~!//488!5TS'K6!zj-!8Im@!zj5d!zj~!zjE!8Ii@!zj2^!zj-]!zj96!zjBip!5S6%2nf0QK6!#6g25!sA&!zQ9N!s+$O!zQ[^!#6g~!#6g0!#6_6U!'Lh$Bp!4TX$!6VJ$!#6h[!zsCh!zs9!5Y9&SK7!zs-!8I]@!zs5f!zs~!zsE!8IY@!zs2!%G],4!%G]7Q!v$$!zs?kp!8Ir&0f0QK7!#6_G_!#6_%!8R8;!8Is$@R!{4[!uO$SK8!{7~!{7$!zYu!/0`88!5[:&SK!7$M-!8JU@!zY5g!zY~!zYE!8JQ@!zY2a!zY-`!zY99!zYBlp!8Jj&1f0QK9!#6N28!sA&!z@9!z-$@U!z@[a!#6N~!#6N$!#6F6Y!#6F$Fp+01!Dl8&D!#6FR!zbCk!zb9!6{Y'K!=$8,!8JEA!zb5i!zb~!zbE!8JA@!zb2!%Tg,4!%Tg7QK:!zbBnp!8JZ&3f0QK:!#6=Gb!#6=&!8Rg:!8J[$@X!z{[!uO$SK;!z~{!zHl!/2488k!zH+<!zH-!8K=@!zH5j!zH~!zHE!8K9@!zH2d!zH-c!zH9<!zHBop!8KR&4f0QK<!#6+2;!sA&!z/9Z!s+$[!z/[d!#6+|!#5|6]!#5|$J!~P$!#5|%H!#5|I!zQCn!zQ9!%Yv'K=!zQ-!8K,@!zQ5l!zQ~!zQE!8K%@!zQ2!%`N,4!%`N7Q!v$$!zQ>71p!8KB&6f0QK=!#5sGe!#5s&!8S>:!8KC$@^!zj[!uO$SK>!zms!z7c!/3`88!-`S&SK?!z7-!8K}@!z75!-`U37!z7~!z74!8Ky@!z72!%b,,4!%b,7Q!v$$!z7?!~|$Rp+037f0QK?!#5b2>!sA&!yv9`!s+$a!yv[g!#5bt!#5Z6a!#5Z$N!v~$!#5Z%L!#5Z@!z@Cq!z@89!%\b'K@!z@-!8Km@!z@5!22~39!z@~!z@4!8Ki@!z@2!%c#,4!%c#7Q!v$$!z@?4p!8L&&9f0QK@!#5QGh!#5Q&!8Sm:!8L'$@d!zY[!uO$SKA!z\k!y~Z!/51891!y~+B!y~-!8Le@!y~48!2153!8La-!y~~!y~%!8La@!y~2!%d`,4!%d`7Q!v$$!y~?5p!8Lz&:f0QKB!#5@2A!sA&!ye9f!s+$g!ye[j!#5@l!#586!=Pk%Rp+01Q!#58%P!#587!z/Ct!z/9!%`+'KC!z/-!8LU@!z/5!2-13!8LQ-!z/~!z/%!8LQ@!z/2!%fA,4!%fA7Q!v$$!z/?7p!8Lj&<f0QKC!#5/Gk!#5/&!8TD:!8Lk$@j!zH[!uO$SKD!zKc!ymQu!ym9!;a#'KE!ym-!8MM@!ym5!2+c3!8MI-!ym~!ym%!8MI@!ym2!%gq,4!%gq7QKE!ymB8p!8Mb&=f0QK!7]M2KD!sA&!yT9l!s+$m!yT[m!#4vd!#4n6i!#4n$Vp+01U!#4n%T!#4n-!yvCw!yv9!:8F'K!&`%,!8M=A!yv5!-xG3!8M9-!yv~!yv%!8M9@!yv2!%iF,4!%iF7QKF!yvB!wC$Zp!8TZ%KF!#4eGn!#4e&!8Ts:!8MS$@p!z7[!uO$SKG!z:[!y\Hx!y\97!y\+!6bL,!8N5A!y\5!2$&3!8N1-!y\~!y\%!8N1@!y\150!y\-o!y\9H!y\B;p!8NJ&@f0QKH!#4T2G!sA&!yC9!s+%s!yCZ50!#4T\!#4L6!'s7$!6OY$Y!#4L%X!#4L$!ye@z!ye9!:5P'KI!ye-!8M}@!ye5!1|[3!8My-!ye~!ye%!8My@!ye22!ye,51!ye9I!yeB=p!8N:&Bf0QKI!#4CF51!#4C&!8UJ:!8N;$@v!y~[!uO$SKJ!z%S!yK?{!yK9!//Z&SKK!yK-!8Nu@!yK5!//\3!8Nq-!yK~!yK%!8Nq@!yK23!yK-2!yK9K!yKB>p!8O2&Cf0QKK!#422J!sA&!y29x!s+$y!y2[3!#42T!#4&55!+X6%^!{f$!#4&%\!#4&$!yT7}!yT9!:2T'KL!yT-!8Ne@!yT5!1xe3!8Na-!yT~!yT%!8Na@!yT25!yT-4!yT9L!yTB@p!8Nz&Ef0QKL!#3yG4!#3y&!8Uy:!8N{$@|!ym[!uO$SKM!ypK!y:6~!y:9!/8C&SKN!y:-!8O]@!y:5!/8B3!8OY-J!8OY~!8OYD!y:26!y:-5!y:9N!y:B!z;%p+03Ff0QKN!#3h2M!sA&!xy9~Q1MQA0!xy[6!#3hL!#3`65!#3`$b!|N%!#3`$`O6f!8OM;!yF2!/;L'K!6}8,!8OMA!yF5!1ss3!8OI-J!8OI~!8OID!yF28!yF-7!yF9O!yFBCp!8Ob&Hf0QKO!#3ZG7!#3Z&!8VS:!8Oc$A3!y_[!uO$SKP!ybC!y+0!2hk89!/@U'KQ!y+-!8PE@!y+5!1rP3!8PA-J!8PA~!8PAD!y+29!y+-8!y+9Q!y+BDp!8PZ&If1QKQ!#3L2P!sA&!xk95!s+$6!xk3!&>pI!u6%!xhA!#3D69!#3D$f!v2%!#3D$d!#?~$E!8P51!y82!/E\&!y5-!8P5@!y55!1o+3!8P1-J!8P1C!t_2!/&-&SK!'Es,!8P1A!tb5!1iP3!8P,-J!8P,5KSQ!8P,C9!:#V'K!;wn,3M!8P,+!8Ob~!8Ob2!{`2!,0w,5!,0w7!u@0F!u@+U!{uBJp!8O{&Of7QKU!#5{G>!#4r$V!s]&!|99<!s+$!%,j3!&?B$!8Or/6!BQI&!&??0!8O[/!|gB?!|gCSKW!|j9?!|j%l!w<%!|j%jO6SKX!&MH$i4A3HC4pB114ApB113si4B3ms4pB014B!8O36KR!yV-LQ<gQKSO!8O3KF?QK!<$J,!8O3A!|'5C!|'3!8O/-J!8O/~!8O/K!{C2>!{C-=!{CD!:'A'KY!{CBIp!8OH&Nf6QKY!{CH=!#>@&N!8Oa9!8OI$AC!{@97!{@GD!{@7KV!#8hA!#4&+KWQKXf!8O0~!8O0-!wt2!,Pd,5A!wtD!AG?&SKZ!wtBMp!8OI&Rf:QKZ!wtHA!wt'R!8Ob9!8OJ$!8O=-!wt/;!wtGH!#46L!v:$SK[!x8?!wue!8OM@!wu2!&Q1,5B!wuD!&TG'K\!wuBNp!8Of&Sf;QK!9eX2K[!sA&!w\9J!s+$K!w\9<!w\GL!w\M!&Q&A!#8e6!/BC$!7QT$o!#8e%nO6!8Nb~21!x%3!&Kv,5D!x%D!AF0,!w~?Qp!8N{&V!8N{09!&GE&!}/HE!}/'V!8O<9!8N|$!8No-!xQ/?!xQGO!xQMF!}/%]!xT>!v%5Rp!8O#&W!8O#09N!v%9K]!sS&!uh9P!s+$Q!uh9@!uhGR!uhMG!{;?!{97G!{9%4p+023!E-h%2O6!8M{1+07T!sM'3Y!8M{09P!y8OI!y8'Z!8N<9!8M|$!8Mo-!vN/C!vNGU!vNMJ!y8%^!vQ<!xT,^p+03[!8N#9!8Mg$!8MZ-!u+/D!u+GX!u+MK!xT=!xR7K!xR%8p+027!xR&!'X$$!wp?L!wp']!8M<9!8L|$!8Ll-!uj/G!ujG[!ujMN!uj?!tj5\!s+$]!tj9H!tjG^!tjM!%t5;!wT7O!wT%!-rf$!wT&:!}$%!u4+_!s+$`!u49J!u4Ga!u4M!'bg5!tM$b!s+$c!s+$!8JZ&IX!8JZ>!t[;!8JCK6[O!6<K%!8J0,!u+9!%gH3!w27!E=%%@p!8Mf$!w2$!'O=$!8I;3!8I-A!'@~'7]O2QAi!tT&V!&tMA5!%RH,5!'NL9!#>{`!8In>!tZ2!%Kq,5W!#>xC_!#>x8Q!8Ig$!8IT96[O2SK_!8IT>!y;;m!y;G8!y;1n!y;B!%LK1SK`!y>9YO2SKaf3p+02!EC6&D!&{e&i4C5Henv!#UE$Ci4D3LK2!s3$Di4E4routpB014E!yM?\O2QAp!tf&UO!wc'!-'X-4!v:%!sI+!8Hf~!8Hf&!t@-V!y5$!xq/^!xq;q!s+$r!xq46!we'!8H:=!xn;!8G{=K_!x^&t!x^BW!~s4!zo%K!%aA'Ka!xg+f8!~|%!x_-f0Q!8Fh$!8FU9!uR6T!sF2!uR8w!{BG;!|N+b!ue&y!ueB!%D_1!u/$!8F1&Kb!8F1>!tw;!8ErK!};-|!ttB\!tt/!}47]O2!w[,<!w[%!$oP%2!$oP$!8Dy9!wU6X!sF2!u\8!8DbK!wU%c!u_%!8DO,!u_9_!u_0!wM&c!8Dh>!to:!8DQL!wM,!8D>,!tl9`!tl,!wK7a!wK/@!wK%!$eA%2!$eA%!8Ck2!wE6!8Ck/!uT;!8CTK!uT-5!uTBc!uT-!t\+]!ss2!t\8!8CCK!t\-7!t\B!$xq'!w07e!w0/D!w0%!$[9%2!$[9$!u4%!8B]/!u4;!8BFK!u4-9!u4B!$lC'!t?7!8B5K!t?-;!t?Bh!t?%!vK7i!vK/H!vK%!$Pn%2!$Pn$!to3!8A8:IVQ!8@yJ!u1->!u1Bl!u1=m!u1/L!u1%!$ES%2X!'<&,!tm,!8?|/B@Q6[O3Q!8?VB!t{-B!t{A60!t{<61!t{/P!t{%!$:L%2\!t{-!tj&C!tj&!8>JA!tj-E!tjB!$<\%Q6OQ1:Q!8>=M!#yB0:!$5[+!,oe0!8>=\!#p[39!$5y2p!84y4J!8>9\:!;A+'KeO2SKf!#s<&4G!7xh+F?QKe!uW1!8>9[!uW5=!uW6!8584J!8>59!yu67!yu/V!v$%c!yu&bO6SKg!#vD$!#vP$i4F!53Z%4F!xs/[!xsK<!$$p3p!8=I_!v@5;!v@6!$0d$!8=E'J!8=EQK!'S;,4F!xY1!{2CQ!8=2J!{3l!8=-?!z\GQ!8<sJ!z]pSK!15E%3DQ22QKhO!80Q&K!17W%KfO4O2QKg!8<o;!z'2@!z'8!8<o4!8<\J!uf5?!uf6Jp!8<X2J!8<XK!u72!;>N'Ki!u:1!8<X4!8<EJ!u:5@!u:6!8<A4J!8<A7Kj!wl,!B[v%!|A&i!8<A;!uZ2!0S@'Kk!uZ1!8<A4!8<-J!uZ5A!uZ6!-&O$p!8<&0J!8<&7Kl!u],l!u]0kO2O4!#6V6;!#6V-Z!#3e$g!#6V%fO6!8;>4!v52D!zz8:p!8;>2!8;'J!v25C!v26!8;#7J!8;#H!u72!$'~+m!u:1!8;#4!8:lJ!u:5D!u:6!#6P$p!8:h0J!8:hBKm!8:h>:!2li%KnO2SKoO!8:h6!uv2G!x/8!8:h4!8:UJ!us5F!us6Qp!8:Q3Kpp+01AQJ!8:QHKn!z=$!8:Q4F?QKo!uD1<p!8:Q2!8:>J!uD5E!uD6!8:::J!8::<Kn!8::'J!8::L!x&2H!x&8>p!8::2!8:#J!ud5G!ud6!89{UpB!89v%F?QB^!-5b1:!/e@%KqeSKrQKq!-v6%Ba!+,268!=>:$K!+?v,SKtO2Q1`QBbQ1QQ43QKsO1SKu!,%e,KvO2SKw!-vu8!8:9$BdQKtQKv!-xWJKsQK!@{S&K!?r,,!8:6/!-xa$OO4SKxQKw!-{_98!/eH$KyQ!-{\B6!/FD0KzO2SK!A`Z%43QKyO1SK|!-{\+KzO1SK}O2SK~O2SL!0@r9KyQK|!uB'|O2QK{QK~!-{YSKzQK!/8=&K}!-{Y'5<O4SL1QL!-~W:!3FP$SL!5a$/L2O1SL!5a$%L!5a$9L2QL!5a$&L!5a$381O4SL5QL!5a'2:OO4SL6!-|$4:_O4SL7!-|$4;CO4SL8!,A}U!5iC$NO2SL9O1SL!7$v,L!7$v$L;!-|PY65O2SL<O1SL!7%,,L!7%,$L>!-|P68Z!w1%?O1SL@!s[-!9$S$LA!-|P@6!/:<0LBO1SLC!sm-B!sm%DQ4eQCXO1SLE!sD,C!8YR$LF!-|n^:!/hi%1!-|k%:g!-|k3:i!,mQ/!s+%Q!-;rHi4G!6bi$4pB214G!s+$!6bo~!6boU!s2%2UQIoeQ!#62$!#3e$!|s%!{X%!{E%!{2%!zwUL:Q!zUQL=QL>QL@QLAQLCQLDQLEQ!xXP4yQIj!/>H$Im!8=}/!s=&SLGO2SLH!xD0!y65h!y62!/&{4:!/&{6!/ok1!tZ+!8=U'IjQ!8=U-!tc+IO2QLGO!,y@0jQ1YQ!8=N&LHQ1NQLG!8=N0!sg+JeQLJ!,vf$:!0/S$!,vf-:o!,vf1:o!u4&!uC&!s5%SL!00v3!s@$!/q-1LKO2SLL!t^$!00y3;!>yV%LMeQLM!/q-:C2Q:PQ!8=9,C4Q:SQ!8<y0G!8<y/C6fH!8<mC!8;y?!,Mn%b!,Mn:!,N?':[f7Q!8;O2!,:Y%!>;[4C:O!/o9~!/o9&!8;:>!7gR$!8;0O!8:?[!89QJIk!89Q<!+QF$!89IfI!,:p+!88P/!86m~!86m1C@QCAQ!86:'IjQ!86%,ImQ!85u'!85NoLH!~$%;!B>F$QLI!~%%!s6'!,^D+;>QLG!85N%Hp+0=Tp+0=\p+0=`p+0=h!,88/B!s+$!vN$!85NOLG!85N~!85N<!#<L~!#<Le!v;%1qQF>!85lT!#R-&F?!85lD!zL%!+`w18H!0;8%!85i7:C!85i'!sY-GO2!85u$CGO2Q!78A&4Rfz!#PA%!33[%L!6~\%94p!1Z8fSLOp+03RQ1:!#9`&!t<$!Bx5%LPQ!7840LPQ!7$1,95!tSh!6H}$SLQO2!w#$;!%+]&8Op!5V3%4Tf|!#SH/!-c5%LRO2SLSQ7if1fj!,eJ%LRQ!77l0:!-`C%LTeSLUQLT!#L<92k!#H1$V!#Qv7K!sC%W!#Qv,LX!#Lc+VO1SLY!#Q~%LWO1SLZ!#Q~,L[O2SL\!#L{9VQLY!#L{&YO2QLXQL[!#O+JLWQL!76k&LZ!#R-?SO4SL]QL\!#O6:!0SP$L^!#R-D!0SP0L_O2SL`!v,,^O1SLa!#R-+L_O1SLbO2SLcO2SL!6Ic9L^QL!>VO&LaO2SLeQL`QLc!#R1SL_QL!8i,&Lb!#R1+@O4SLfQLd!uy;!0SS$Lg!#R1/gO1SLh!#R1%i!u2:gQLh!t@'hO2SLj!#R415O4SLkQLi!#R42!w^$l!#R45cO4SLm!#R45GO4SLn!#R4U!}s+C!}sjSLoO!/cp,LoO!/dY+75fSO2SLpO1SLq!sK-p!{{%r!#SFZ:O2SLsO1SLt!s|-s!s|%u!#SF7_!xF%vO1SLw!s[-v!s[%x!#SFAY!{V1yO1SLz!sm-y!sm%{!tJ73A!tJ%|O1SL}!s[-|!s[%~!#S]_!0U8$SM!+sy$O!s9$!#MP4n!#MP5SM1!,|rADnQ!79r0YO2SM!0zv$Qp+0;!%gD$Q!#8d-!4m#i1O!+gh$M2!t6$fX!79lnH!#V%$5pB214Hp!#@a~!#@aieQ19QL!$QN$:I!79~%pB014!04P$9Q!79l-LP!1&g+!#<G%B0!79l$4Rfz!79i,fzQLNQLOO4QGIp+06B!1I4&!-XV%C`!$1/9B!$1/%Dt!sG:CO!$[O$!#=T$!1aOK6!3A7rSM3!1Km%ff0Q!#>@$!#;L$!#8W$!#79$!#6~$!#6k$!#6XW!#5F$RO2SM4O1SM5!~G,M4!~G$M6!#5FZ9O2SM7O1SM!6|m,M!6|m$M!6|m78!5kO$M:O1SM!6|m,M!6|m$M!6|mA6X!#5F/M=O1SM!6|m,M!0AU$M?!#5F7!FO~$M@O1SMA!s[-!9b`$MB!#5F_!0d#$SMC!#5F+k!#5F4m!#5F7DQ!7=2M!~p~!~pf!7=D$DwQDx!{:&;0QD{QD|QE0!{FtM5Q!z|QM8QM9QM;QM<QM>QM?QMAQ!xh\MCQMDQ!73XM!x&~!x&_!-2G'!73_%M3O1Q!73ZA!#5n{!-U5$L!6[@&!#7K$M3!6oA$!#7y8D!#7y&U!C4L&!#6X%gf!B^]/:!0w^%MEeSMFQME!#H<%!8Wk$L^!#M[,MG!#H5'CMO1SMHQ1QQLa!#MS,MIO2SMJ!#HE8CMQMH!#HE%MHO2QMGQMI!#MSK^QLaQLe!#MK=TO4SMKQM!1\\&Lg!#M4DF!#6<0LO2SMM!u^%Lh!#M++MLO1SMNO2SMOO2SMP!#Jx>LjQMMQMO!#LySMLQMN!v@'N!#Ly+AO4SMQQMP!#Ly:N!#7m$R!#Ly-MRO1SMS!#Ly$MT!u#9MRQM!0b]&MSO2SMU!#Ly16O4SMVQMT!#Ly2!w4$W!#Ly5dO4SMX!#Ly5HO4SMY!#p6SqQ!#KEPLtQLuQLwQLxQLzQL{QL}Q!#I1[M0QM1Q!76DM!#:'~!#:'j!6|l%QECQ!~S%;0QEIQEMQENQ!|Q%!z-%!xh%!xU%!xB%!x/~!x/[EOQ!71?N!#r`&!#?{'n!#?{3!#q]%!#tm1!7&qH!w;$:!s+$!s>$!#;$~!#;$hWeQEXQ!7%{&IO<Q9O!#9P<!%1x&4Vf~!7&%-fhf!83`/:M!#9P%ZeSM[QM!7%}&!8gx$Lg!#9P-\!#9P+OO1SM]Q1QQLh!#9P-^O2SM_!#9P9OQM!H-4&M]O2QM\QM!H/,K!#7['!#9P<UO4SM`QM!9HC&MR!#9PD!8HV,SMaO2SMbO2SMc!ua%MS!#9S,bO1SMdO2SMeO2SMf!#7R>MUQMcQMe!#9STbQMd!vC'd!#9S+BO4SMgQMf!#9S:O!#9S$h!#9S/hO1SMi!#9S%j!u#:hQMi!t@'iO2SMk!#9S17O4SMlQMj!#9S2!w7$m!#9S5eO4SMn!#9S5IO4SMo!#Ot[TO2SMpO1SM!#^<,M!#^<$M!#^<[;O2SMsO1SM!#^<,M!#^<$M!#^<8`!w4%vO1SM!#^<,M!#^<$M!#^<BZ!#@^0yO1SM!#^<,M!#^<$M!#^<8B!tJ%|O1SM!#^<,M!#^<$M!#^<`!13s%N!#^<,m!#6w$LL!#Ob/N1Q!7,=M!#<]~!#<]d!#5O$;0QEkQElQEmQ!#3M$!}#%!{a%!{N%!{;%!{$UMqQ!z^QMtQMuQMwQMxQMzQM{QM}Q!xJ\N0QN1Q!7&UM!#;T~!#;TgpeQ!7&I%8!#N/'~!1G`'Erp+04W!$J]$!#;g8F!#;g%38fi!|o$!8LU%3wO3!#`I%Hf1QEs!10Q$O3i4I3H!HU$$4IpB0122!7'/'@O1g06;W!t::GO1O3SN2p+04Xp!'G5$!#Q='!:6;$p+05jfj!8P/&!8]#6!sP$!$lF'!sa,O2O4SN3QN3!#bC'N3g04U_SN4Q2l!st$l!1dQ+2qQ1QQ2qQ2sO2!$Oq%0SN5Q2hO4O!8Q;$nQN3O2!sv-Q!sq+N5QMaO4O3e!sC-2O3!1dD/:O!#?=$N6eQN6!#:R92oO2O2SN7Q34QMh!#?Q,N8!#:b'N7O1SN9Q1QQMi!#?Q,N:O2SN;!#:r8N7QN9!#:r%N9O2QN8QN:!#<{J!#;X$Mk!#?Q=WO4QN;!#<z:P!uN%<!#?eDI!#8W/N=O2SN>!ur,<O1SN?!#?j+N=O1SN@O2SNAO2SN!0F>9N<QN!7lo&N?O2QN>QNA!#?rSN=QN!7W|&N@!#?r+DO4QNB!us;Q!us%C!#?o-NCO1SND!#?o$NE!u+:CQN!HVH&NDO2SNF!#?o19O4QNE!#?l2W!0]~6:g!0]~6;K!0]~W!#?c$VO2SNG!#wC-NGO!#wC%!#?]V!x[$H!sv0HO!0^H9!3uJ$SN!1M0/N!1M0E6\!yx1!1M0/NJ!t>;3D!t>%K!sU0KO!0^ta!$BB%!#?B+o!#O;41!$E&B!-tI:!1h@T!7,s,9n!1h@OF:QGo!$:V4f0Q2=Q!0{Y,6QO2O1p+06M!-|^q!#B0~!#B0c!#=-$:!0{++!#;71p+05jO4!7@'/B!%$?&gO1fJ!7@$-!s@/!v{+fJO2O1SNLO4fE!$3q%6[Q!7?}-!%Vc'h!7?z/QQNLfF!7?z0!tK3p+0;!%Y%&8!uE$5p+04Z!s}&!0|n1:!/C4%NMO2SNNQ!0|n,p!ti&NM!0|n1:Q!#;h%OeQNO!#S|&TQ34QNC!#;Q-P!#S|+TO1SNQQ1QQN!?cS-NRO2SN!2A/9CTQN!2@@&NQO2QNPQN!2A/K!#7:$NF!#;Q=YO4QN!2A-:8R!#3N$T!#;QDK!#4W0UO2SNV!#98+!ur$!1#F,NUO1SNXO2SNYO2SNZ!#9K9TQN!1G1&NWO2QNVQNY!#;QTUQN!6d<&NX!#;Q+FO4QNZ!us;SO2SN[O2SN\!#;T/\O1SN]!#;T%^!u/:\QN!#X|&N]!$_x3;O4QN^!#;Q2Y!#;Q7i!#;Q7M!#;Q]!w=$_!#8j/_!#;Q^?O2SN`!sv0`!#;Q;d!yi%!8IR/Na!#;QE^!yx1b!sg0b!#;Q;F!t>%c!sU0c!#;Qb!#;-%!#;Q';1!#;Q43!#;QT!1$D/;8fV!#9m~!#9m~!#9mV!$1M%NN!$1M$O!1$V8!#7v9!1$V,8rd_!sX,!7A+%8Vp+0:=p+06d!#8K/!+uy&Q7iQ7Zp+06Rp,4Hrokp,1gQ3}Q6}Q26O1Q2gO2p,5HmodeO3O:p,6rd_eof!t,$Q7ZO2!tK3+08Wp!-wA%4\p+01E!tK0S!tK0frf0!s}137!s}$g06=1p+033!/O~437!#@0$Lfkp+05ofNp!GD|%!$~U$!$tR'2!s'$Fp!700&!%$,,p!$uoDp!&xG$2s4p+09S!$9Z%+09?!tu%J5QFHp+05kfJ!7Du-3!$wmJT!$wm7!u&-!$wm%!sZ$!#>-&kO!70u%!uCB!$w}7S!$w}5!uh3!$w}$NQF?p!%9{$!2_I737f<O6f:fefCp+0;l!z80X!wW%!B`w%4]!sh$!zt%7i!sU98X!sU'6f!sZ%!sU9!sZ,!sU&:?!sZ%!sU,8^p+04kO;p+03<O;f2O;f0f!4ec'f3Q:5!%Dn<l!%Dn/!:\:/lO1O2!%D~A!+r4%Q1M!t1<!#H,$!8}i=6!9#f/!9$X$Ndg03:lg03<D!tF'!Gac3!I0X97O1SNeO2fHQ:5QNdQNep+05ip,5HdisjO4O4g06>VSNf!u%&1!0}F'!tn$NQ3mQ<A!tc,SNg!#[92!HKt/!%`|-kQ6[O4SNhO3O1SNiQ1QQNi!HL8/!sB$2O4Q6AQC!0E-$V!HOa+C[f0Q7iQ5!7?`06IQ1QQ6IQ6JO2O!-gB$1O3n1!9>'1|!9>'&Vi4J3mapp?100014JSNj!w}-1Q:5Q!6_h-!||%!%W#0k!%W#-f]fYO4Q!vT%!v0M!t?$Q2=O4SNk!v3%l!v3$l!v31k!v3&NjQ2h!tm5!u-'!tp1!s<&!yt%<A!}e$6>p+06:O4p,4HrngO6O6f{!/Ix&}!#D/-Q<iQ1EQ<if0Q2~!/to%Vp+08K!9M\-3!%'k&!/?Q&!-:5+!sl$1!7Wt'Q1t!sl&1p+08!-=I-!sl'c!sl%!?F{+!sl'77Q1EQ77f!?Y2$!tZ,?!sP-!sl'_O6!#Kw/!9,Z%NmeSNnQNm!#Kz&!$Z>8T!#Al$o!#L9-p!#L9+VO1SNqQ!$Z>$NoO1SNr!#LA-sO2SNt!#LA9VQNq!#GA&qO2SNuQNpQNs!#LDKoQNr!sg'r!$ZA?\O4SNvQNt!#IZ:!9,W$Nw!#LOD!8n@0NxO2SNy!#J3+wO1SNz!#LO,xO1SN{O2SN|O2SN}!#JF9wQN!2HH&NzO2QNyQN|!#LOTxQN!C+=&N{!#LO+IO4SN~QN}!uv;!8nS$O0!#LO-O0O1SO1!#LO$!1-q:O0Q!@4;'!}'$!#LO0>O4SO3QO2!#LR2\O4!2-q7:lO4SO5!#LX5PO4SO6!#L[[[O2SO7O1SO!$Ic,!%@c$SO9!#LaZBO2SO:O1SO!$J+,O!$J+$O<!#Lg7!8mf$O=O1SO!$Ir,O!$Ir$O?!#LmA!8mf0O@O1SO!$J+,O!$J+$OB!#Ls7!%2x$OCO1SOD!s[-!;&p$OE!#Ly_!A1`%O!22I%!s9$!#L|4!8;}6SOG!/Vuz!/Um$!/VQ'OH!/VQ9!/VK'!sA&T!A,O0!/7GdqQ1pQ:c!/I['!@YCh!6~U%r!s}+!@8qK!/5yr!ttIW!us2!/5ShQ!y55!/H[%df1!/Ho$6!/H['!@Y,%df5Q3T!@Y,j!/VI/9:O!$zT/;!sB-3ZO2Q=0fbp+06Cp+0=Yp+0=]p+0=e!/Y|q!#U<~!#U<d!#?d$!1Ao$!#?d%3!I2o$OI!#9z$!#?@%!:H_%OJ!#9z:!#?0$NuQOIQOJ!#;{K!:XP'[Q1!$s/&1Y!#;{$Q!#>l$!#;z$!#:_$!#:L$!#:9$!#9~TO8Q!#9\PO;QO<QO>QO?QOAQOBQODQ!#7H[OFQ!#6blJ=f2Q!#6HE!/FWgkQ1pQEDO2SOK!/D=+7x!/D=N!/E<KOK!/E<~!/E<B!ttK7xQ66!ARdk!#6A;1`f5QI!26+$f1!/D;$!#6A,f5Q!@Dv$Y!#=e2!#6A[!/B~59:O2O2O1!#6N04DQF3fSfU!#6?~!#6?~!#6?_!$5V&g06?7!#Yd02vQN!2pg-33O2!;[v+NkQ2hO!/:h&Nh!#Z;-p+06GffO:Ogi4K4Hrd!t4$4Ki4L4Hrd!9Cc$Li4M3F!I03$4Mi4N3Bo!s3%Ni4O3Bi!s3%Oi4P3PM!s3%Pi4Q3ZQ!s3%Qi4R3ZP!s3%Ri4S3G!Chb$4Si4T5HinA1!s5$Ti4U3FR!sB%Ui4V3CR!tR%V!s+$Ai4W4STK!sG%WpB014Wi4X3MI!&k}$X!2A+&1110!s#$!2}:/2Yi4Y4ART!sT%Y!sTA3s!sL$Ap+01ffIfgfhO8i4Z3D!HOb$4Zi4[3Hb!s3%[i4\3H!Ce&$4\!2~j11!tV5]3bs!sS%]!sS7!0Hi$!sS%!tu+0!uK;^3Hw!ss%^!ss+!ux<_4Hpo1!sT$_!sTE`4Hpo!%xX$`!sTEa3E!%y,%a!sSC!sL$C!s+$Dp+02B!%~L%f@O8!un1!sh?2c!sL7!v\%i4b5Hre!<B>$4bi4c3Hk!xi%c!uAEd4Hfr!sT%d!uBI!z;Ee4Hfc!sz%e!szHAp!zG%!+f{$f|f{!v;3!t;=f2m!t9%f!vA=!sR'g3!tf'g!sSEh2F!sR%h!sREi2!Cye$4i!sREj2!CzG$4j!sREk2!Hrn$4k!sREl2!IC7$4l!sREm2f7!sR$m!sREn2f!uR%n!sREo2f!uR%o!sREp2f!uR%p!sREq2f!uR%q!sREr2f!{q%r!sREs2f!#3%$s!sRC!sL$F!sxEt2!IGk$4t!sREu2!IHM$4u!sREv2x!s2$4v!sRA!|Z'i4w5Hpos!&OX$w!s['!#6[:!sFC!sl$B!tI?212W!%y053cO2fOfNQ2:fMO6e!so$Di4x3LV!vG%x!s|+!#8G;y3VS!sS%y!tQ7!sS1z3SP!sS%z!sSC!sL$V!syE{4FR!tO&{!sTE|2H!#8?$|!vt+!sR<}3Σ!t#%}!xrE~3c!|A&~i503s!HPD$5!xf%EO=i513MC2pB2151!s+%i523F!IIa$52i533Bi!s3%3i543PM!s3%4i553ZQ!s3%5i564ART!s4%6i574Hfr!}5$57i586Henv3a!s6$8!x&?212|i594MU3'!sr$9i5:3HA!sq%:i5;3MI!s3%;i5<3WM!s3%<!s{2!#?=45=3MU!sS%=!sSE>3ZP!sS%>!w&2!sS6?3GH!sS%?!x+2!sS6@4STK!sT%@!t%EA3FR!sS%A!sSCfs!1/t'Y!tUEB2w!sR$5B!s~7!yZ05C2w5!sR$C!sRED2w!z,$5D!sREE2w!uR%E!sREF2d7!sR$F!sREG2d!uR%G!sREH2d!uR%H!sREI2d!uR%I!sREJ2d!uR%J!sREK2d!~-$5K!sREL2d1!sR$L!sREM2w!s~%M!sREN2w!s~%N!sREO2w!s2$5O!sREP2m!u~%P!sRC!zr+!#9E><!sl2!#9E3i5Q4HA3x!tB$Qi5R2c!tN%ROCi5S3H!#5B%Si5T3F!IWh$5Ti5U3Bi!s3%Ui5V3PM!s3%Vi5W3ZQ!s3%Wi5X3ZP!s3%Xi5Y3GH!s3%Yi5Z3F!#NP$5Zi5[4Dpi!#4o$[i5\4IN!#O-$5\!u<$!uH$41!ILx,!IL8%!ILx=X!s0,!s@'f9f!:1{&!v<$34!t+,!$$\%!ILsMC[Q!:9i$0QC_!:HkO!<'6G{!1=KD3!3}D'!u8%QC^O!IN7%C[QC_O!IN7'pB2141i5]4Hb!|J&]i5^4Hc!#CN$5!#OS+!#>_:5_4Hcl!sT%!#OSC!vv$3!z`+!sL:i5`4Ht!CTI$5!#OyD5a6Henv!u}%5a!t+?2!sV$b3CR!y]%bpB213ri5c4STK!z5%c!sm$ci5d3MI!tR%d!u$Ee4ART!sT%e!sTA!#UK$3r!#UK/!v7$6i5f3Hbi!sl$fi5g3Hl!s3%g!wM2!#:#5h3bs!sS%h!sS7!#3$Ni5i3Hw!ss%i!wEEj4Hpi!#5K$j!sTEk4Hpi!s4$5k!sTEl3E!;en$5l!yrG3u!s+$v!#UD]!#R%=i5m5Hre!EW~$5mi5n3Hk!xb%n!uAEo4Hfr!sT%o!uBI!z4Ep4Hf!I+m$5p!szHrp!#UD[5q2m!t9%!#OoD5r3!tf'!#OpD5s2F!sR%!#OpCi5t2v!#?z$!#OJD5u2v!#?z$!#OJD5v2v!#?z$v!sREw2v!#;R$w!sREx2e!#BN$x!sREy2e!uR%y!sREz2e!uR%z!sRE{2e!uR%{!sRE|2e!uR%|!sRE}2e!w~%!#MVD5~2e!|E%~!sRCpB013!vLE602v!tL$60!sRE12v!tL$61!sRE22v!s2$62!sRA!|Z+B!#U;j3!{:@212W!1j[JN!#?0<fR!4Ua@MO:!3'r$vi633LV!vV%3!th7!u6/i643VS!sS%4!sSE53SP!sS%5!sSCpB015b!syE64FR!tO&6!szG!#UyE673Σ!sy%7!yOE83!#Al%68i693s!I#0$69pB013wO=i6:2MCpB216:!s+%i6;3PM1!s3$;i6<3ZQ!s3%<i6=3F!IxW$6=i6>6Henv1a!s6$>i6?4ART!sD%?i6@3HA!tt%@i6A3MI!s3%Ai6B3WM!s3%!#QU+!#?$:6C3MU!sS%C!sSED3Z!x/&D!sSEE3G!Int$6E!w:2!sS6F4STK!sT%!#QZ7!sT1G3FR!sS%G!sSCf{!#U/M6H2jf!s~$!#R/D6I2u!s~$6!#R/D6J2u5!sR$!#R/D6K2u4!sR$!#R/D6L2u3!sR$!#R/D6M2y7!sR$!#R/D6N2b!sR%!#R/D6O2b!u~%!#R/D6P2b!u~%!#R/Ci6Q2b!u~%Q!sRER2b!u~%R!sRES2b!}g%S!sRET2b!y~%T!sREU2u!s~%U!sREV2u!s~%V!sREW2u!s2$6W!sREX2m!s~%X!sRC!sF'1!}v:!s+$z!sl?212Wi6Y4HA!Iy&$6!sZ%dOCO7i6Z3HAppB216Z!s+%i6[3mo!s^$6[i6\3Mw2!s3$\i6]2Mw!s2$]i6^3INA!s3$^i6_4ESP!#5I$_i6`3ESP!s3$`i6a3!J,w%6ai6b5HAlo'!s5$bi6c4Hout!s4$ci6d4Hc!#6T%di6e4Hl!#>V%e!s+$d!v%2!#8`/2!vu$f3_H!wJ%!~|$34i6g4Hcr!s:%!#Nf2!#>E;0!t/:!sz'h4Hfk!ti%!#uY7!sZ/i6i3H!'m+$6ii6j3H!4k~$6j!t\Ci6k3H!#z[$6k!sSEl3H!#Lj$6l!tbEm2MI!w/$mi6n3_!J$P$6ni6o3_!#8[%o!tAC!w-%!t:?!sL'3!#?ZEp3ST!wm%p!u5Eq4HbdE!sT$qi6r4Hcf!s4%r!vFEs4Hcl!sT%s!sTEt!:dt$!sV%t!u=Eu4Htp!sT%u!sTEv6HenvE!un%v!unEw3Lcw!sS$wi6x5Lcsep!s5$!#s1D6y6Labov!|Z%y!sVEz5Lmono!sU$z!sUE{6Ltrans!sV${!sVE|5Lrefl!sU$|!sUE}4Lloc!sT$}!sTE~4Lpo!v8%~!sTD705LpushpB0170!w{D714Lown!sT$1!sTE25Lperm!sU$2!sUE35Ls!xC&7!#IMD744Lstk!sT$!|rE753Lmi!sS$5!z&D764Hgo!t%%6i774Hw32!s4$7!vpE83Ez!v@%8!sSE95Hwant!sU$9!u;E:4Ea!<ob$7:!u<E;3LRT!sS$;i7<3LOW!s3$<!teE=5USP16!sU$=!sUE>4USPH!sT$>!u;E?4LO9!t&%?!sTE@3LOS!sS$!#vK'!#M+;7A3HA!{2%A!t$EB3HA!s3$7B!vjEC2HA!sR$Ci7D3Hf!}E$7Di7E3H!IAv$7Ei7F3Hfd!s3$!0Qe$!D|a$I!s+$M!s+$N!s+$!Dxq$P!s+$Q!s+$R!s+$\!s+$]!s+$^!s+$_!s+$!0vn$a!s+$b!s+$!t4$!3Wb%fo").
Qed.

End Z.

(** No buffers yet: the handle's cells at the entry, then [glA_z0]. *)
Lemma glA_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc -> g_size g = 0 ->
  2 * 134217728 + mcost GIA_STATE_SIZE + crA <= crL /\ (3 + lvA <= lvL)%nat ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hz0' HbZ' HA.
  pose proof HgfE as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & Hz0 & _).
  rewrite Eain in Hzs. unfold GZ_OFF_STRM in Hzs. rewrite Hz0' in Hhead.
  unfold gz_zstate in Hz. rewrite (Hz0 Hz0') in Hz. destruct Hz as [jz Hz].
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in Hz by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
  exact (glA_z0 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 jz Hhead Hzs Hfields Hpath Hmsg
           Hz Hdisj Hrng Hz0' HbZ' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA).
Qed.

End Paths.

Hypothesis AVAILA :
  gz_avail_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.

Theorem gz_look_okA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof using AVAILA INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
  unfold gz_look_stmtA, gz_contract_A, call_contract_A. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  assert (HbN0 : 0 <= cr_of FGz_avail <= cr_of FGz_look /\ (lv_of FGz_avail <= lv_of FGz_look)%nat).
  { pose proof Hres as (_ & Hq0 & Hq1 & Hq2). rewrite glA_mc_state in Hq1. lia. }
  destruct (Z.eq_dec (g_size g) 0) as [Hz0|Hnz0].
  - exact (glA_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_avail) (cr_of FGz_look)
             (lv_of FGz_avail) (lv_of FGz_look) AVAILA HbN0 Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
             Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hz0
             (proj2 (proj2 Hres)) HA).
  - exact (glA_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_avail) (cr_of FGz_look)
             (lv_of FGz_avail) (lv_of FGz_look) AVAILA HbN0 Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
             Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hnz0 HA).
Qed.

Hypothesis AVAIL2A :
  gz_avail_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.

Theorem gz_look_ok2A :
  gz_look_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.
Proof using AVAIL2A INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres lv_of cr_of Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
  unfold gz_look_stmt2A, call_contract_A. intros g file Hhave Hnz0.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  exact (glA_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ 0 0 O O AVAIL2A
           (conj (conj (Z.le_refl 0) (Z.le_refl 0)) (le_n O)) Henv HART Hcall Hceil Hlo Hfk Hcr Hlvr Hf0
           Hmode Her Hrok Hhave HA8 HAlo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hnz0 HA).
Qed.

End Main.
