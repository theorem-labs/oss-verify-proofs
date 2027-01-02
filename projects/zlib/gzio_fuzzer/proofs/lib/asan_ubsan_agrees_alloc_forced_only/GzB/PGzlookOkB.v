(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadContractsB GzKeepB WalkB KitB RtCalleesB GzReadKitB GzLookKitB PGzlookB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzlookOkB () := KReplay.lz_vm "#&\sK47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3GzB8PGzlookB6GLK_M!t-p1B8RT_iface9ALLOC_RASI45stdpp9bitvector;definitions2bv!xj@N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!sR:?!s<25State5Model00!s\K3Run6config00!vW{fdfs!s;$!xhpLib5RzCPS:mat_stable!t/s2FP4frm0C!{373not!t?o2Gz6GzDefs6g_size!#3G?!{M{4ASTA!yUK>!zo$!sE+=machine_state!yg|8entry_stC!}?@7Z_to_bv!wj}elf!#4{{3GLKC;!t'q:!t'&OkB4Main5Paths9glA_facts!#;073and00C5!#96%6ZArith6BinInt1Z2lt!sB<3add!sC=pow!s|>e!s_=sub!xhA;bv_unsigned!zBz:USTACK_TOP!tw<6modulo!tPz6rt_sp!#7[{!uU%WIN!}{{RT_!t2$!|PrA6ImplMA6i!s,$!#8`r6ImageA5bsegsI!#:nrNodes4nod!#6;q3GzB<GzContractsB4obsFI!#Cc;prod00I!#67w4gzst!uUq!t'%Read7gz_look!t+o4Spec5Monad1M!#79~!#79+5glA_Q!vAr9GzEnvLaws8env_laws!t0|;law_mem_inv!t3|7law_stk!t/|=!t/%ack_sep!wU}law_perm!u?~aw_own_write!u?~aw_push!xa~aw_po!wR}?law_frame_local!t7|>!t7,refl!uG~!uG+trans!uG~!uG+mono!uG~!uG+above!uG~aw_client!~]~ws@!t6-!}Vt!#>835env_A!uCr;!t0-5owned!#\#;6option!#[Mt!#@n0TP_A!#@n+!#^3$7ListDef6Forall!#ZD-!#A771C!sF;3fst!sC=sn!#K<z7rt_live!#`\64incl!#CY;3nat!#[$|rt!}H%!#PP3Peano2le00!vM<6length!sF23Nat3ad!vg|call_!#DVp3Lib5Frame3!#?{q3Lib3Mem7!#B0%I!#eL:!#G|r5GzRel5fp_of!#^B76eq_sym!ucs6MStateC!#Z`%_!#T~y!t9-<!t-'_lit!#__?!#ji+9micromega;ZifyClasses7rew_iff!#Um<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8!}N$Na!|u,!t6=7inj_addK!#9%}gz_fn0P!~Kz:FRAMES_MAX!vLB9and_morph!vuCeq_iff!v2~!v2&V!#^E<mul!vOz5mcos!#iRo4GzIB8IA_Calls>GIA_STATE_SIZEK!#:S?2!sEA1!zy>9is_nonneg!vd<>pow_po!sN'!#6X74True!#d1=:pow!t6'!yM59SatDivModCZ_mod!sP&!t?9!uS,:comparison!tI>7!sL%eI!tF5:ZM!zx,!s\$!x2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!#]7<list!u@86VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A1!#KsC2!tZI5!w1F5!t~E7!y#<8B!sm&!sH6!|T-CZ!sT$Checker_sou!y\?boo!#Lz?!sF$1!t@A=!t@0!sR6!|L&4f!{7?!w5'!#gCuDefs5g_how!t&y4LOOK!t%zGZIP!t%y8g_direc!$$Vy5s_ain!t&y6g_st!#das!y@,eof!u/zx_ha!#]Ms!t'&3g_x!u,|nex!$-o|wan!t'z4g_fd!y>}rr!u,zZ_!#3Xz;Z_MEM_ERROR!t0y<Z_DATA!t1~s;Z_BUF!t0%!#zH{_z!#:'z3s_zK!u,~1!$EM9x00!tE~03!vLr!#Rq-6msg!#`Bq!#41,b_data!#3-{ou!#6:|jun!v4z7g_ag!#=Zt!xD/3gz!#<Xr!#c=$7gzf_rel!u2~5gz!zO|=GZ!#Xr,!v@x6gz_!#bC5!#\Q+opp!v\~7PO!#_{$!}&yx_pos!#4=~in_in!~4}mode!~4|star!u1}past!u1|lev!~3t!t+&:g_strategy!u5|rese!$O^}kip!t'}eek!#33<eqb!tHzs_n!#<,|s_a!t'|7GZ_READ!t+y4zle!#Sdy4g_!#>3s!#9j$8ou!$$R%!#4'|t!$97o3Lib4Step8rw_cells!v7x7gz_head!w<ymsg_addr!u1ypad0_14!t'x;GZ_OFF_STRM!u4yzs!w?}9gz_field!yKy6gz_mem!u1|zsta!$Cws!t,%<ivs_disjo!#A{t!$-6%gz_fp!$-6;!#hX4!sB%5False!#j03!#xZ-1!s{89!s_$_ind!sE87f_equ!$DAs!~?&gz_owne!tI98!ue%_rC!$lFM9cf!#E[$!u$p3GzB5WalkB8asta_p!#9^p!t,,3!t$|:!$[a$_evt!#9^r!$3T%2MS!t$s!$9P%mk!#_uo1A6Shadow3SHB!$4`<shiftr!wTs!$ib'7GLK_TST!t/o6Common8PropExec7seg_rom!u;|9glk!$A<$!xiy5munch!t&zw!$Nqr3Lib4Exec3!|ts!yO0glk_wnz!{yp!$5^+@af!$NW&consts!#~:D6!tYq6D_defs;ASTA_unpack!t/rZA_kit<ART_of_!yzt!t0,w!vh-!wvz=!$T\&tatic!t3z7in!#Lns!$Mb-in_f!#3Ms!{;/!t/+_shad!$&/p!x]+;!x]'ni!$@4z3ART!#Cj73a!$5M9!$1i51!#6Ox<!|W$_weak!#U9p!t1,7outsid!${n<7div_mo!$|p=div!sC<=mod_pos_boun!$Zm<!$@5-2!u_s9LiaTuning9zify_done!$6aE7!#7MD!$7PF3!w~y6sub_fp!#;ZqP6GzCall>disj_all_keeps!$[o6;!$^=$_impl!uYy=!#O}&_from!w1F!#;|o!#lU18!v0'!t2~5!w3%!xAqB7GzKeepB9gzf!x='!#RN6proj1!uT~6src!#u}t!t00wr_api!t0~6e!t0t3GzB:!%#]$KitB;pf_api_read!%F;9x01!$~~~!$~~+7glA_ts!#HGs!#SF$=pin_!%Bsx!t2+>pin_!%BwyGzR?!w~%!y5+=same_pos!$w3s!%6p1v!${cp!$kK1credi!$b8B;!$c#%_rev!x's!$q;/>live_keep!vt~e3rt!#6xs!%Oy12C<!}l~!}l+1Z6glA_O2!%8fsCells4cell!$8Lp!t'35!vG~!vG5p!$n6s3Arr5u8arr!|#~sB9!|#+C:!vN~ain9glA_zcont!w`~!w`0:!t@$parts!tA~!tA0=glA!#j[$_ou!$}-,!$~403ma!#mb83if!$u3,7!$ly&MorphismsDiff_impl_subrelation!#H#6=!#H#%f!s,$!ut~!ut0!xQ$in_O1!t@~!t@0>glA_self!#np%!#C<p5GzOps6gfresh!%$^<sum!${5vOps8gi_init2!t+r!$:6&set_z!#E_uLookKitB5gk_gb!z_7:!%&I$_map!tN~>gk_bytes_range!t8~:gk_split64!#:t~!%1~=a!$AWp!tH,:cells_siz!#a>q6Zh_kit<!$/2&_ap!#5m88!#DQ$fl!#D}A3inj!sI68ZifyInst7Inj_Z_Z!%$~D!vks!#CO3II!t-|8GLK_ZVER!t0|>INFLATEINIT2!%<pp3!#pb4z3!#dnC!$wx%5!sOK7!u%rR8GzRFrame:!#d9%_in!#<d~!#<d7!#c{s!#_%$B!}V+transpor!#O=B8or!%-9%!uy~!uy/<!#HR$!#s:t!#841;gk_u8_!#{E}3ivl!#L$~!#L$3z2!%2X}9gz_callee0;!w]t!uL,!xm$mc_!$8ps!t6;mall!#3r5!%+l:3!#Mr~Main;!tg$odel!#CUp!#E_'7gm!sC$!#>?p!%j`+e_!t-u!#9A61!v<u!$;8%byte!$B7r!#Hu&g_msg!#Qy~!#Qy9!$O:q!tD$RtC!~o$sB@call_c!#32%_Au!#6Pr3Mem5wr_at!t$w8!#Jw$!t'q!#ds-unwind_!$/'q!$;l'ac!~+{9rng_clas!$0'z7rt_ce!$'T{8LIVE!$g4u!$h?/gz_p!%Epq!%JF-rt_after_fC!&/#X6ms!$O5r!%zq,;!$F6%!$=Br!uy-<!|N&ok_!#DBu!#6;+9glA_site!%<j,!%`381!$-`@neg!$-`$!%R@+!#Qu$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#M$J4!$-#=3Pol!$3dt!$J~%6ret_pc!t+z;!t+%_ev!#:ip1B5D_kitA!#Wb+gree_nw!t4w8!t'%o!#<|s!$']&>!u=+!$+ls!$Y[+!$b3%!#\7$!$N^;to_na!$Y{x;ZSTREAM_PU!$P/<3max!#\2>@!%^1$_!tv%_eq!sp<8max_spec!vmy!$aa%!vm%!#Sn~!#Sn5!y<%!#Eg~!#Eg2gzo!#lQt3!$'j'?!$'f+_tru!#PSs!#KN2!#}]~!#}]5!%\H>8inj_succ!#;j~!#;j&2!x,y>!$1y'!x+x!t3%;!#EL%!$/_r!#7/-;u8arr!|n~!|n6!#[M$!#@LC!x%t!$#n/?!$0o+trans".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** malloc's two call sites in gz_look are allocation sites the unwinder knows. *)
Lemma glA_site1 : In GLK_M1 ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "##a#p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$-!t1/!s555!s5'7O1S1<O1S1=!sn'S1>O1S1?!t-3!sB%@O3g003OS1AQ12Q1@g003fS1B!s4$3!uU75Q1;O1S1C!sr3DQ!s]3!to/!sU4E!sU:!ug5:!sa1!si,F!si7!wT85Q19!s\'G!sq7HQ!uj<!s%+!s_8I!tR:!tL24!s54!sz%!y1$JO1S1K!sv%L!t#'M!s,%N!tC7O!vZ=!s2+!s_8P!vP@!sn8!zm&Q!su5!s{'R!uyC!s5+MO1S1S!s^'T!so3U!tl@!sU4VQ!zfB!s+%S!s^1!sd'W!sd7!sj/5!s84LO1S1X!se%Y!s|7O1S1Z!v+=!v{2YO1S1[O1S1\!so7]!|^@!s5%!s_8^!ve=!uG/!tH$_!sg7`!v9:!u3/!s_8a!s_@!y+2!sD/K!sl/b!s,%c!t07d!xb:!s+/!s_8e!x]=!tZ2!tM&fO1S1g!so5h!z4C!sZ6i!u+=!s2+f!s]3O1S1j!~G=!s/25!sG1<O1S1k!sk%l!t$5!t0,m!tiC!v<2!ss@n!~h@!|e8!s++J!so/o!t2=p!x7@!t82!sn-S1q!sq3r!zm=5Q!sU5s!vI@!u`2QO1S1t!si1!sq,u!#4'?!wH;=O1S1vO1S1wO1S1x!t+9O1S1y!|5@!yQ/!tq-S1z!sl1{!v>=!sP2|!zf=!tJ5!u-$S1}!si/!sq,~!w+C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{8:!te4!si=3!#4$B!yY5v!sr9!sx'4!sxC!su+!sx%X!sc/5!s,%6!sy17!vV<!sP38!wfB25O1S29O!u&2:!s]:!t2%!sU4;!sU'@!wG:!wM2?O1S2<!sl1O1O1!tD?!tJ&!s\M4!s%15Q1>!sX'S2=!siB!vA/=O1S2>!sUF5Q!sME5!s/1!tp24Q!#8U$!s$%S2!vG$@!sz/!t$:!w&42@O1S2A!s_D5!ub1!sWH!u-42!#Kw7g004FQ12O1O3!s$3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3O3Q10Q11!vB$DQ1@O3Q!#N\&Q2i!sE0E!sE3h!sE0F!sE3g!sE0H!sE3f!sE0I!sE3e!sE0O!sE3d!sE0P!sE3c!sE0R!sE3b!sE0U!sE3a!sE0V!sE3`!sE0W!sE3_!sE0Z!sE3^!sE0]!sE3]!sE0^!sE3\!sE0`!sE3[!sE0a!sE3Z!sE0d!sE3Y!sE0e!sE3X!sE0h!sE3W!sE0i!sE3V!sE0j!sE3U!sE0m!sE3T!sE0n!sE3S!sE0p!sE3R!sE0r!sE3Q!sE0s!sE3P!sE0u!sE3O!sE0y!sE3N!sE0{!sE3M!sE0|!sE3L!sE0~!sE3K!sE/20!sE3J!sE02!sE3I!sE03!sE3H!sE04!sE3G!sE07!sE3F!sE08!sE3E!sE0:!sE3D!sE0;!sE3CO3g004f!v7'@!sG3B!sG$5@!s6%O2!#7i4!s$c!t;%g005Zg007:O3eo").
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
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGz_look /\ 112 + stack_of FGz_avail <= stack_of FGz_look
                  /\ 112 + cstack_of CMalloc <= stack_of FGz_look /\ 112 + init2_stack <= stack_of FGz_look.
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

Lemma glA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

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
  ltac2:(KReplay.run1z_chk (kr_t_PGzlookOkB ()) [] "#33Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g008[S10g009>S11g001`S12Q!s%1g002jS13O1O1O1S14O1S15O1S16O1S17O1S18O1S19Q!s%Ig009\Q!t>$2ES1:!t5$!t,$S1;O1Q19O2Q10Q11Q16O1O1g00:HS1<p-0pB1000g00;>S1=g00<3f!sH%=Tf2!s/$?5f4!s/$@MS1>g000JS1?g000dS1@g00@fp,3ptrp,2DSp,2ISp,1gO4S1Ag00BCS1BO3S1CO1S1Dg00BaS1Ep,2RTp,2Σf5Q!su$D=S1Fg00EDS1Gp,2rap,2spp,2gpp,2tpfEfDfCp,2s0p,2s1g00FdS1HQ18p,4addrg00GJ!t[;IO1S1JO2S1KfBfAf@f?f>f=f<p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f;f:f9f8f7f6g00HgS1Lp,2mEOSO2f4O5g00JDg00L4S1Mg00LOS1NQ1BQ!tQ%OQ1MQ1Ng00LkS1PQ1Jg001BS1Q!yA-:!s%-!x>&RO1S1SO1S1T!yV%O1S1UO2g00MHS1VQ!sg&!sU&W!s6$!sk+;!sZ,XO2S1YO2S1ZQ!to$MeS1[Q!tN0!s%_:!s%:!sA>!s%%TO1S1\!tw'!s$oS1]p,2loO2S1^!wF$[!s6$g00NAS1_g00N^S1`!yf$2spO2S1a!v04!wH$bO1S1c!s{%dO1S1eO2S1fO2S1g!t$%Q1PQ!sd&!~:$h!wj$OHS1iO2S1j!sL$?Q!|O$PjS1k!sT$hO2Q!|<%l!sm'_g00QJ!|=,O2S1mg00RhO2!uE+n!t@%!uE'TIO2S1oQ!t`%!u?$qO2S1rO2S1sO2S1tO2S1uO2S1vO2!t9$OQ1vg00UiS1wg00WGS1xg00XdS1yp,5nstepg00ZAS1zp,2Stg00[cS1{g00\C!}'3O3S1|Q1@O2S1}g00]`g00_>!s_$O1!}Y54gopsp,5gfuel!}h$7S1~p,2sEg00`WS20f7O:S21f0!tz%!u'$ZQ1uQ1wQ1xQ!tt,Q!to&Q1}Q!sj&Q20f;O:S22f0!s\'MQ1^Q1t!seK?O:S23f0!s\'MQ1gQ1s!seKCO:S24f0!s\'MQ1jQ1r!seKGO:S25f0!s\'MQ1lQ1q!seKKO:S26f0!s\'MQ1nQ1p!seKOO:S27f0!s\%p,5Hlawsg00bCQ1x!sX$!xA+Cl!#73%p,3envp,5framep,6clientO8!#3v$ce!sa83envO5S2!sL&eJ!sL@9!sL%fk!tR@O5S2:!sP%hR!ss:4S2;!sI%j4!uJKO7S2<!s[%k[!s[CO6S2=!sS%m=!uK@>!sL%n^!sL<!tO+6S2?!sT$10G!sQ&!sK$!sE&3S2@!sE%1o!sE9A!sE%3X!sE9B!sE%5@!sE9C!sE%6i!vMB!xi'6S2Dg018Q!uPD!sZ,7S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2Q!{JKTO:f0Q28Q2QQ1MQ29Q2P!sbKX!sb%!sY%MQ2:Q2O!sbK\!sb%!sY%MQ2;Q2N!sbK`!sb%!sY%MQ2<Q2M!sbKd!sb%!sY%MQ2=Q2L!sbKh!sb%!sY%MQ2>Q2K!sbKl!sb%!sY%MQ2?Q2J!sbKp!sb%!sY%MQ2@Q2I!sbKt!sb%!sY%MQ2AQ2H!sbKx!sb%!sY%MQ2BQ2G!sbK|!sb%!sY%MQ2CQ2F!sbJp+01A!se%!s\%MQ2DQ2E!seNE!se%DQ2Ep,5HenvEg01:;S2R!}jB7cl_livep,9cl_!}K$s!#?l+p,1c!t6$p,2mEg01;^!#=k47dblocksp,7i!s0%g01=?S2SQ1|p,1gO2S2TO6S2Up!#Ia%tp!#@b$@Q1M!tX'!t8/Q!sQ57S2VQ!#B+%9!s>$Q1HQ18g01=aO2O3S2W!#4V$?CS2XQ1{!tx%!#@+$2YQ2Yg003OS2ZQ1{Q1@!s?&[g01?dS2\!s9%!#K%'1@DS2]!sj+f0O3O1g01@aS2^!s=14g01A>!#CB/2_O3i202pnpB0120S2`Q2UO3S2a!ts%B]S2bQ2[!wH/1cO1Q2_O3S2c!xt$b!tx%g01C6S2dO2S2!wo21c!tc$CU!tL1fO3S2gg01E6S2hg01EPS2iQ2[Q2_O2S2jg01F0S2kQ!s<$!tS3O2S2l!sA$YQ2UO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2s!ziNJ!zi%VQ2s!uZ$WQ2r!seNN!se%!s\%MQ2aQ2q!seNR!se%!s\%MQ2cQ2p!seNV!se%!s\%MQ2gQ2o!seNZ!se%gQ2op,6HcallEg01FG!}$/2mE!{b'loO5!yE%GfS2t!#<=$!sE$loQ1aO4S2!#F`$nQ!#Je%!s=$2S2!#G^$jQ1lO2S2wO2S2xO2S2y!t|N_!t|%uQ2y!t3&2x!seNc!se$!s\&MQ2vQ2w!seNg!tL%!s\%!uB&!seNk!tL%jQ1lp+01H!#3fBfRO8g01I@S2z!w-'O2p+01A!saDSO8Q2X!|l$[g01J\S2{Q1[Q2^!#3Z$f0O3S2|!#O,&2}!wq$aQ2]!sF/~O2O2i212ivpB0121g01K6!#6m&4addr!#3I$30O3Q1a!~w%LQQ19!#5`$f0O2S31!tl$g01Lm!s0$O1O4!#63'spQ31O3g01NXQ1Pf1g01P<S32Q1dO1S33O2S34g005@S35!tl$aO2S36!#Q{$f1Q1aO3S37eQ37g01PZS38!{j$[g01QAS39Q2jO1S3:Q1PQ39Q2lO1S3;!s1$mO1S3<O2S3=O2S3>g01QaS3?Q2dQ1@Q2hQ39!sp%RFS3@Q2jQ3:Q!tV%3:O2S3AQ2nQ3=g01RhS3BQ2d!s%&!vf$!v0%SNS3CQ39!s%&1Pg01SnS3DQ2lQ3;!sv';O2Q2mQ3<!s7'<O2OBO<S3EfFO4Q3>Q38Q2hQ!#5{%eQ2fO2S3Fp,5fk_ofg01TQS3GO1O2S3Hg01V4S3IO2!#Um%39Q3FO1S3JQ39!s['Q!sV$1S3KO2S3L!sK$I!sh%MQ!v$4Q3@Q3HQ3LQ!ub7Q!u]1Q3DQ3FQ3J!uG'JO2!tE0Q3K!sA'!tL$NOBQ3I!tQ'!sA'!t_'O<p,4HfkEO4S3OQ3MQ38!}?$!#3o$Bp,3crAO2S3PQ1[!s4%!s+$LO2S3QO2S3RQ2hp,3lvA!s+$!s?$SO2S3TQ1MQ3R!uX$9!sH%O1!s1'L!v,%UO2S3Vg01WVS3WQ3RQ3S!s+$Ug01X?S3X!s4$RQ35p-0Q3RO2Q1?!s1%Q3RO3eO3!vp8!t>%!tG0!up&!s7'O2S3Y!tZ%!tc-!sM1!tt&ZO<S3[O6p,3HbNO4S3\Q3V!vI&2h!yB-XeS3]O1!xw12S3^!vp-5cr!sA$]!sA%_!sA'P!{+%ZHS3`Q!#`|%2!s%a7!zE%a!#^|33bO!#_=83cO1O2g01Zeg01\BO1!yv$!u%/!s5,!uS&d!|O%g01]kS3eQ!s%$g01^JS3f!s|%gO1S3hp,5lv!ur/i!s8,!sr&jO2S3kO2S3l!#]b%[!|g0]!sv%m!{D&n!yz$!va$3d!vd'!#dT$!#dd$3o!se%!tF-1S3pO2S3q!s@0!}h&rO2S3sO2S3tO2S3uO2S3vQ3WQ3^Q3lQ3nQ3u!z/:!tq-Q3m!y_'m!}V7NO<!sz$_Q3k!s+$tQ3X!s/$_!{P'_!{P,_Q3_!{P&WQ3dQ3j!s+$s!sZ$d!s%$!sZ%d!sZ,dQ3d!|+=Q3iQ3q!#3vKhQ3o!uF'o!uF$!vm,Q3p!sA'pO2OB!vp0Q3r!sC'rO2O<O6O6O6p,4HresO4S3wQ3vg01^iS3x!}9+!|6$!}92yQ3x!#9R%z!sG'<O2S3{Q3x!x44|!sI'!x=$}!sI%!#7A0~!sI'KO2S40Q3x!#5w$!tK'!#7X&41!sA$FO1S42!sD'JO2S43!tH0!yp%44!sI'pO2S45!tH0!sI&6!sI'mO2S47!uO$jO1S48!s?':O2S49Q!v1&A!v13!#4k$4:!s`$lO1S4;!sG';O2S4<g01_NS4=Q1WQ1XO2S4>Q!#no%WO2S4?!sU&1XO2!s?'YO2!#sF$S4@!s/'A!sN'!s\$Bg01`6S4Cg01`RS4D!t,%f1O3pB0000i222HapB0122S4EQ4BQ4C!si'YO2S4F!t$%pB1!sI$Gg01a6S4HfC!#jM%[Q1BfC!s0'!s;$S4I!s4'kfE!s9$!ty'!s+%Q!u_&QQ17O1S4JO2Q!uY+!s4$!uY&VQ1W!s7$S4K!ud,L!sl'!t|$!uL%4J!uL,!uF%!uC0!se,!u@%Q4HQ1J!tP$4O1S4MO2S4N!u+'J!uE+4M!uP,kQ1J!s7$S4OO2S4P!uI/S4Qf2Q35g01agS4Rg01bM!wP'!uU$eS4SO1S4TQ4Lf6Q4SO1Q4!}y'1@g003fS4Ug01bnS4Vg01cZS4Wg01dFS4X!#A{$doS4Y!}T$eQ3hO1S4ZO2S4[Q!sG$Q!sB&gO2!s1'fO2S4\O3O3g01eXS4]O2g004FS4^Q4VO!#EL$fDS4_!s5$g01fdS4`!st$!s+3g01gBS4aQ1@O1f3g01g`S4bQ1@f3O2S4cO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S4dO4O4f1!sU,g01h>S4e!s5$g01h\S4fg01i@S4g!s;'ikS4hg01jJS4iQ4ig01jjS4jg01kJS4kQ!sQ&Q4hQ!sG$Q!sB%nS4l!u8%lYS4m!s1%m<S4n!wE$bO2S4og01m_S4p!s9$QQ3bO1S4qO2S4r!vE$nBS4sg01niS4t!uO$!sd%!us$uQ!s_&eO2S4vO3S4w!uK$oLS4xO7g01olS4yQ4iO1Q4f!tx7Q!u79Q!u2$Q!u,$Q!t7,!|y$zO3Q4s!s9'!#?g`3cO1!s$KS4{O2S4|O4Q4xO7Q!uO`!u3%]O2S4}!uD$o!s}nBO2S4~g020NS50!wz'!um+!#?_'5!s'$2O1O2!tL2g0215S53!tQV~!uE$!x#133O2S54O3S55!t8+!sl?55Q50g021YS56!uP-WO2S57Q18O3!sn&O7O8!s$%g022<!sz,jO2S5!s;$^f0!#4X%23PS59g0240S5:O2Q1?Q!s6%Pf0f2O2Q5:O3dg025<!vh%f1O3O4S5;i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8Q!#@d'1[Q1Pf1Q!}7$5<Q1_f0!|k$!#O0&f1!#9y$4{!s8&]f!vw$=!#94$f5!#Ee'1BQ1Pf4!w?&>!#9V$5>Q4K!#:82!s+2126!s+$7!s+$8f0Q1J!#VZ$Jp+01ip+022p+02:p+02BO7i297__arith!up$9i2:8__sat102!s8$:i2;7!s8$99!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=!sN'>!sq'0!s8$>i2?!s8'1!s8$?!t1'@5cstr!t/%@i2A!s5$!st%Ai2B!s5$!t<%Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$!uQ%Gi2H!s5$!t[%Hi2I!s5$!t|%Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L4HbN!s4%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O7heq_us!z+%O!xU,34!xK%34!xK&e!{=%1@Q1`Q18!#Z0$!sM$O2Q34O3p,3Herp,1g!{z%5[S5?Q1|O1S5@Q2TO2S5Ap,5HmodeO3Q1MQ2{!$+j&26=!#k>41gO4S5Bg027Y!sW%!tO%!s9$9!~U$C!s<+g02:O!sj;D!$,d$5EQ1DO2O2O2S5F!tP/Q5DQ3!$36%3Q2{Q5E!s?,1Q!s?&!s_%G!tB/;n!t<,g02=!$6u:5HO3S5I!tV&J!ut2>g!s];K!sX$!tZ'K!tZ,S5LO2S5!#WV$>!sp+@Cg02A`!su;NO1S5O!sz$O1!x>'Pg02C:Q!sC%PQ5OO2Q!#T6%AO2S5QO3!#Bz%5R!u/'C!sc'Ag02DW!t>;SO3O2S5TQ!#YO%NQ1BQ5S!#3?%S!#Eo%!#<\%SO1S5UO1S5VO2S5W!w5%X!zS+g02F4!t8;YO2S5Z!vv2G!y$<[g02Hk!xZ%!v{&[g02JF!s94Kh!wF,[g02MKO3S5\!y]']!tm$CQ1?g02Nm!$2Y,2S5^g02PJ!s:,Q!xu%_g02Qd!sQ/!w$,`!sv$Dg02SAS5a!u'&2ISQ1?Q5^Q!sc$S[!sc,f0O3O3i2P1ipB012P!#IV'5bQ1Mg02U8!u|;!#q<$X!#8w&!w-&f0O2S5dQ1Nf0Q1QQ3aO1O2S5eO2i2Q1c!t5$Qg02VZS5!$A'%g02X7!t59O2S5g!~O4YS!tc;h!}@-!w>&h!zp%2Q1MQ5\!s+$LQ5C!u`'!s{+[0!s{;i!sh&!w{%jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5u!tP&FQ5u!#kqL25O:f0!s\'MQ5GQ5t!seN9!se%!s\%MQ5JQ5!#t>M2=!se%!s\%MQ5MQ5!#t>M2!#}O$!s\&MQ5RQ5!#t>M2!#}O$!s\&MQ5TQ5!#t>M2I!se%!s\%MQ5XQ5!#t>M2M!se%!s\%MQ5ZQ5n!seNQ!se%!s\%MQ5]Q5m!seNU!se%!s\%MQ5`Q5!#r@M2Y!se%!s\%MQ5bQ5k!seN]!se%!s\%MQ5cQ5j!seNa!se%cQ5jp,4HgfEg02\NS5v!$4c3!|y+!$&W&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!$&<4p!#t:+1JQ2TOBS5w!tS&Q5w!#5'$]m!tV$!tQ}!tL+@S5xQ1|Q1?Q5@Q2TQ2SQ1|f0O2O3!tZ%_JS5y!tZ3f1O4Q1!$E$$NQ!$LJ%2`kS5zO2!#;?,\!#6[${!#4H$|!#5&&i2R1gpB112RS5}!x#N!#yN$5xQ!#Af'1JQ1JO3S5~g02bO!vV~!vV+p,1gO@S60Q!u2PkO:!ut%f0Q5~Q!se$f0p,1gQ5A!#6{%y!#81961Q5|!sJ%!s1$!tEM30!vQ$!s\$f1Q61Q1!#re+!#AE$1NQ5O!w{-TO1S62O2S6!#DC$64!sZ1P!#M`$5PQ5Q!sG%5!sG+g02ckS66g02dHS67O1g02ek!#B^$68!s`%68Q67!s`%!$Cc$2gGS6:g02hi!uw;;O1S6<!uw$:Q5YO1S6=!te01!vb$NQ1AQ63O2S6>O2S6?!sJ,4M!#B{%[Q5S!#XSB!$QS82!wI&:Q5DO1!s1'BO!vs0g02jF!u=;@!ts%6@Q!{{%!sj'K!su'g02kd!#?R9!sI,mA!t/;A!sL-n_!sL;B!sL,30@!t=?!uL,31^!su;C!uL&C!uL-!#@E%33;!s\;DQ59!sJ%4XS6EQ6CQ1BO2!x;$!#J$$n010!s#$20000!#BE$6:Q5[!tj1Q5I!{,&I!{,-6O1S6FO2S6G!tb+!uC,55!t_,!#F8$6H!z\&H!{>&!sX'!s[,6R!s[4!tH&6IQ!t5'!#Kv%Q6;g037oS6J!#KV$[Q6I!t$$!~d%!t-&D!vG+9MS6KQ1@Q!#EM+3:h!wb:2!#L5$!v_$Q6EQ6;Q6JO2S6L!vZ'Q1W!v]1!|0$!#HZ&!},$3<C!t,9!u8'!t]%g!t:0L!v~'!wf4!t/3!#HK0N!#HK%Q5eO!#Zs$QQ!$<:'4_!#f9%3=a!yE;MO3S6N!#S2%N!tk&6NO2Q6FO2!y-$i!}Z%!s$ES6OO2S6PO2S6QO2S6RO2S6SO2S6T!#6ZM!#F{$64Q6T!zY$5Q6S!seN!#F{$!s\&MQ69Q6R!seN!#F{$!s\&MQ6<Q6Q!seN!#F{$!s\&MQ6=Q6P!seN!#F{$!s\&MQ6?Q6O!seN!#F{$!s\%5a!y>&!s/~!s/@4_!$jZ&4O1O1S6UO1S6VQ6VQ5aQ!s/;!|Q$?>S6W!$9&&Q1Jg03@\S6XQ5OfAQ68Q6;Q5Y!$7i']!{W1Q6MO3O1S6YQ1AQ5Sf@f?Q5Df8f>f7f6Q6AQ6Bf5f=Q6DQ5[g03B9!#@n;1gO5S6Zg03CWS6[!|V7f3O5S6\f2OH!#CG$!u2/!#CL$3E4O2S6]g03FUS6^f<Q5If:f;f4f9f1f0O8O4S6_!uu%H2S6`!t`>f@f?fA!$kJ$f;!$jj$f5f4O!$W;$3IQS6a!#C;>!#Be9!t&+<O!$Z<$3JmS6b!sp8!#C~P2mEQ6]!t-$:f9O!$Yq$3LLg03Mn!tuP1gO7S6cO1S6d!$>a'!#5b'Q2~!#91$2|!#;|%!$>7$Q6cO3S6eO2S6fO2S6gO2S6h!#4f$i2S2p!sO%SO2i2T2p!#jM$TO2i2U4pad!s6%UO2i2V4pad!#{/$VO2i2W2ao!s4$WO2i2X3rst!s5$XO2i2Y4pa!s6&YO2i2Z3eof!s5$ZO2i2[3how!s5$[O2i2\2t!sq%\O2i2]2t!#Z>$]O2i2^2n!sB%^O2i2_2n!sB%_O2i2`4skip!s6$`O2i2a5star!tE%aO2i2b4out!sG%bO2i2c3in!s5%cO2S6ii2d3nx!sW%d!#3vMMO:fOQ1@Q6iQ!#3m~!#3m>!#3XE!}G0JQ!#3N$B!#3N'Q!#3/IQ6ZQ!~E0_!s+$!}`DB!}`8!z<'!w;$S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!xcN!#X2$!xW~!xWrD!xW~!xW1D!xW~!xWe!wv~!wvpE!wv6A!wvtAf?fE!#<19Q!#<+\A!#<+%6g!#G<&!xe~!xeF!~6NU!~6~!~66!y5[G!y56C!y5tCf?fG!y5uC!y5~!y5Q!xT~!xTgH!xT6Df@!xTrDf@fH!xTuDf@!xT~!xTM!~[NY!~[~!~[,!x|[J!x|6FfB!x|rFfBfJ!x|uFfB!x|~!x|G!xC~!xC^K!xC6GfC!xC%?!xCkGfCfKf?!xCsGfC!xC~!xCE!~9N]!~9~!xk\M!xk6IfE!xk%A!xkkIfEfMfA!xksIfE!xk~!xk?!x2~!x2UN!x26JfF!x2%B!x20>!x2]JfFfNfBf>!x2qJfF!x2~!x2=!}oNa!}ov!xZ[P!xZ6LfH!xZ%D!xZ0@!xZ]LfHfP!#Au$!xZoLfH!xZ~!xZ7!wy~!wyLQ!wy6MfI!wy%E!wy0A!wy:!s|,6]Q6^f=!#i+5!xDEMfIfQfEfAf=!xDoMfIf=!xD~!xD3!}pNe!}pm!xl[S!xl6OfK!xl%G!xl0C!xlJ?!xlXOfKfSfGfCf?!xloOfKf?!xl~!xl,!x3~!x3CT!x36PfL!x3%H!x30D!x3J@!x3%<!x3QPfLfTfH!#7A%!x3lPfLf@!x3~!x3'!}qNi!}qd!x[[V!x[6RfN!x[%J!x[0F!x[JB!x[%>!x[QRfNfVfJfFfBf>!x[mRfNfB!x[~!}`_!wz[W!wz6SfO!wz%K!wz0G!wzJCQ5If;f?!wzQSfOfWfK!#6f%!wzlSfOfCO!$=x$!#~Fq;f9O?Q6f!x{'!x}s!~RNm!~R[!yM[Y!yM6UfQ!yM%M!yM0I!yMJEQ5If=fA!yMQUfQfYfMfIfEfA!yMmUfQfE!yMy=!yM|!xl~!xl1Z!xl6VfR!xl%N!xl0J!xlJFQ5If>fBf4f:!xlMVfRfZfN!#89%!xllVfRfF!xly>f:!xlx!#33L41!#33Q!y<[\!y<6XfT!y<%P!y<0L!y<JHQ5If@fDf4f<!y<MXfTf\fPfLfHfD!y<mXfTfH!y<y@f<!y<r!x[~!x[$]!x[6YfUQ5Df9fQ!x[0M!x[JIQ5IfAfEf4f=!x[MYfUf]fQ!#8a%9!x[kYfUfI!x[yAf=!x[p!~iN5!~iI!y'[_!y'6[fWQ5Df;fS!y'0O!y'JKQ5IfCfGf4f?!y'M[fWf_fSfOfKfGf;!y'k[fWfK!y'yCf?!y'j!xJz`!xJ6\fXQ5Df<fTf8!xJ-P!xJJLQ5IfDfHf4f@!xJM\fXf`fT!#8-%<f8!xJi\fXfL!xJyDf@!xJh!~GN9!~G@!xr[b!xr6^fZQ5Df>fVf:!xr-R!xrJNQ5IfFfJf4fB!xrM^fZfbfVfRfNfJf>f:!xri^fZfN!xryFfB!xrb!x9qc!x96_f[Q5Df?fWf;f7!x9+S!x9JOQ5IfGfKf4fC!x9M_f[fcfW!#7S%?f;f7!x9g_f[fO!x9yGfC!x9`!}}N=!}}7!xa[e!xa6af]Q5DfAfYf=f9!xa+U!xaJQQ5IfIfMf4fE!xaMaf]fefYfUfQ!$${%9!xagaf]fQ!xayIfE!xaZ!x$hf!x$6bf^Q5DfBfZf>f:!x$&6fV!x$JRQ5IfJfNf4fF!x$Mbf^fffZ!#6x%B!#6x%!x$dbf^fR!x$yJfF!x$X!}[NA!}[-!xP[h!xP6df`Q5DfDf\f@f<!xP&8fX!xPJTQ5IfLfPf4fH!xPMdf`fhf\fXfT!$$g'8!xPedf`fT!xPyLfH!xPR!wo_i!wo6efaQ5DfEf]fAf=!wo&9fY!woJUQ5IfMfQf5fI!woMefafif]!#6E%E!#6E&!wocefafU!woyMfI!woP!}9N!$sL%!x?Wk!x?6gfcQ5DfGf_fCf?!x?&;f[!x?JWQ5IfOfSf7fK!x?Mgfcfkf_f[fW!$#e,7!x?cgfcfW!x?yOfK!x?J!w^Vl!w^6hfdQ5DfHf`fDf@!w^&<f\!w^-!$t^84O5!wv>XQ5IfPfTf8fL!wvMhfdflf`!#6&%!$#P'!wvchfdfX!wvyPfL!wvH!}/NI!}/=!xF:n!xF6jffQ5DfJfbfFfB!xF&>f^!xFD6!xF@ZQ5IfRfVf:fN!xFMjfffnfbf^fZ!$#;,:!xFcjfffZ!xFyRfN!xFB!weMo!we6kfgQ5DfKfcfGfC!we&?f_!weD7O5f3!we<[Q5IfSfWf;fO!weMkfgfofc!#6#%!#~~&;!weckfgf[!weySfO!we@!|}NM!|}4!x5:q!x56mfiQ5DfMfefIfE!x5&Afa!x5D9O5f5!x5<]Q5IfUfYf=fQ!x5Mmfifqfefaf]!#}f,=!x5cmfif]!x5yUfQ!x5:!wTDr!wT6nfjQ5DfNfffJfF!wT&Bfb!wTD:O5f6!wT<^Q5IfVfZf>fRf2!wTKnfjfrff!#5L%!#|N&>!wTcnfjf^!wTyVfR!wT8!|[NQ!|['!w|:t!w|6pflQ5DfPfhfLfH!w|&Dfd!w|D<O5f8!w|<`Q5IfXf\f@fTf4!w|Kpflftfhfdf`!#{6,@!w|cpflf`!w|yXfT!w|2!wC;u!wC6qfmQ5DfQfifMfI!wC&Efe!wCD=O5f9!wC<aQ5IfYf]fAfUf5f1!wCIqfmfufi!#4q%!#yv&A!wCcqfmfa!wCyYfU!wC0!|9N!${p$!wn7w!wn6sfoQ5DfSfkfOfK!wn&Gfg!wnD?O5f;!wn<dQ5If\f`fDfXf8f4!wnItfpfxfl!|5&!#s=&D!wnctfpfd!wny\fX!wn2!v'6eQ5If]fafEfYf9f5!v'Iufqfyfm!zu&U!zu'!v'cufqfe!v'y]fY!v'-!zqNY!zq3!vV%gQ5If_fcfGf[f;f7!vVIxftf|fp!y]&X!y]'!vVcxftfh!vVy`f\!vV0!uXCyfuf}fq!y2&!#kb&I!uXcyfufi!uXyaf]!uX+!y-N!$r{$!v'A{fwp+01@fsfo!#J8$!#tO&!v-c|fxfl!v-ydf`!v--!ts_}fyfm!tsyefa!ts&!wyN!$m,$!uF\!x9%{fo!uIyhfd!uI+!t+uife!t+$!vMN!$eb$!tWskfg!tW&MQ6dQ6e!t`N!$\Q$!s\$g03OIS6jQ1@Q5IQ1@!#7I4zf0frfvfZfnfNfJO8O4i2e1zpB012efAQ1Bp+02^O6!sb5yQ1BfqfufYfmfMfIO8O4Q2XQ2YQ2`Q1?Q4_Q2YO1S6kf1Q2UO3Q2ZQ2[Q!&vz&Q1JQ1UO4!&uZ$6l!&;e%+03JQ1?Q6kQ4^!sh&m!&j%$6nQ6nQ6jQ6kQ6m!sH$_Q2Yp-0f0Q4Cg03OeS6oi2f1ln10112f!%c1$2!%c;$0i2g1e!uS$gg03PBS6pQ2Uf0O6Q6og03P^Q6lf0O2i2h2H!&8f$hi2i1H!s[$if0O!%St$iQ2YQ6k!uH2!|1&Q!&y?-1O3O1Q!&y:-1O3!uk+q!vP+f1O3S6r!up'UQ2Yf3f2O3!vY%!s=/4f3!s=&g03Q=S6s!v/$k!v/+Q6kf0f5f0i2j1p!v$212j12!%U>$g!sw&5f4!sw$!v#$!t8$f4g03QZ!{;5!~[71gO6S6tO3Q!tX%!v9%!tX%2Yf0f7f1!tSE6f5!tS%1!tS%2Yf6Q2\!vV+Q1IQ5zO4S6u!v-%2Yf7Q6uO3f0!s5&8!s5$g03S8S6v!tV$uQ2Y!uI&9Q6tO3S6wQ!w=/;O3Q!z:$12h!s+$i!&C,&012j!sa&8!sa$f0Q6wQ6v!w1$t!xmH!t_$!xn1!s9%!xo'xQ6r!tN4012fQ6x!|\,!tL$1i2k2H!#T'$ki2l2H!zJ%lf:f0O!&BF$k!s8$hf9!s8+h!zx/2!s00!sd&0f2!&X3%12l!sf%!sZ%!tW%i2m1x!s1$mf3f2f1f0O4n2002!x>%0102014112m!s7&00Q6k!vX&0!z}%!~<+!uR%2UO1f0Q35!vc$UO2!ta'Q6lg03SVS6yp+04nO1Q1<g03TL!&{z,+05!&5;$FQ!'Oz8p+05@p+05?p+05>p!'P''Q1Kp+05=p+05<p+05;p+05:p+059p+058p+057p!'OaUp+056p+055p+054p+053p+052p+051Q!'On,S6zp+04op+04jO6Q!'RT-g03UkS6{p!uY$!uz%oO1O2Q!s[&O5Q6j!&x''19!sd0Q!s_%2f2O2!v>1f0!v;1Bp+05Ap!vE$!v;3!vR&!vE<!v;Z!vy&!vE6!v;/p+051O5i2n2s!%a;$nf0!&H+$p+030O2S6|p+02o!vX2!ur&1f1!ur3Q6|!us1!un&!ua$!us3!un>!u:$!usZ!un8p+052!us30O5g03W!uP+AF!#>2&p,5Hnobs!#>76!{}'2f!us3!vY+1O2!xr~!xroQ1FQ5aQ19Q5?Q6UO1!&CG%6}Q6}!s@&19!s/~!s/S!#h_'!wA$fBg03XfS6~g03Z@S70!wP-Q1Pp+03D!&V2$7!w[0!'\j$Q1K!sQ+Q!&gr%!&\C-4O1S72!&,w+S7!sp$4!%?-%!'\n'!sk=;!sc/5O2S76!x:2!';q&3[ZS77O2S78f5!sw+g03]3Q75Q3oO2Q7!&1N$79!x`4f4!#8~$OOp+05G!s{+]SO2S7!y`$FQ4yQ19O1S7;fAg03_4S7<Q1xO1O7!&++%WQ1xfAQ71g03`XS7=f0!zn,!zHX,2raO>S7>!#W6$2t!t0$!'5}$71!#^Q,fA!#_d'p+01!$=r5p+01bp+01^Q5Dp+01Bp+01Zf}fy!#_s%up+01V!#_vCmO5fi!#_v/fAQ73Q6^p+01R!#HW$1Jp+01Nfqp+01Ffefa!#YJ%g03b;S7?Q4U!#H00_!z+%1eO2!s0$O4Q4^Q2[O1S7@O3!}&$fA!&=P%3cWS7A!#I]&!s=$2z!tX$!xQ%B!#^e&O2O2i2o1jpB012oO2i2p3t6'!s5$pO2i2q3t5!s5%qO2i2r3t4!s5%rO2i2s3t3!s5%sO2i2t2x7!s4$tO2i2u3a7!sC%uO2i2v3a!t#&vO2i2w3a!t#&wO2i2x3a!t#&xO2i2y3a!t#&yO2i2z3a2!s5%zO2i2{3a1!s5%{O2i2|3a0!s5%|O2i2}3t!sS&}O2i2~3t!sS&~O2i303t!sS%30O2i312m!s4%1O2i323ms!s5%!#:_$p+04of0Q1F!#74:2!#742Cp!#79+!#742!#@Y-!#796!#74Y!#A$-!#790!#74+f0O3Q6j!u:83!u:3Dp!u?,!u:3!#<c-!u?7!u:Z!#CA3!u?+!u:,Q1Fg03e3Q1x!#9Q%!#9@~!#9@oQ6~Q!#966G!#96%C!#968!#8\5!#82478f5Q!#7]CJQ!#7P$IQ7;fAQ!#7C:CQ!#6L8C!#6L<i!#6L8ep+01a!#6L%Ep+01]p+01Af|!#6O%xp+01Y!#6OCpO5fl!#6O;U!#6O%Mp+01Qftp+01Ifhfd!#hs&!#6J:G!#6J'GO4Q!#6B0!#5w0p!#5r%p!#5k%p!#5d%p!#5]%p!#5V%p!#5P%p!#5I%p!#5B%p!#5;%p!#54%p!#5,%p!#4~%p!#4w%p!#4p%p!#4i%p!#4b%p!#4[%p!#4U%S7D!s1$2S7Ef0O3i332ms!s9$3g03f!#Mx'AFQ1J!wk&U!wk05SQ5Dfp!vK%lfh!wX&d!wq$!wXD\O5fXfxf|f`ftfTfPp+04jp,3HA8p+04f!#FE&33!'Ky%A!wd$!wn+A!#OR&!#3zBp!#3w~!#3w:!#d3%5HartEp+04Rf5p+03CQ!'G6&!uQ$!'G9$7FeS7GQ7FQ!'G7$3>Q3Ep+03HO4S7H!s6$!'A|$!'>_$wQ3vQ!'50,3yQ3zQ3{Q3|Q3}Q3~Q!'4$,41Q42Q43Q44Q45Q46Q47Q48Q!'2h04:Q4;Q4<Q4>Q4AQ4EQ4GQ4Hp+03!'0'$S7!'0>%!s9$O2Q!'0N,!{q&!'0Q3S7J!'0T%62O2S7K!'0O+62O!'0O&63!s\'S7!'0D%S7M!'0G/62!'0G2S7N!'0J/63O2S7O!tL+!sI$P!tL&5VO2S7Q!tL,5V!tL+5W!tL,R!s/'S!tL05V!tL5T!tL05WO2S7U!tL1VQ4NQ4QQ4TQ7Rf5Q4SO1S7WQ7Lf9!s3&X!'0k+!'/P%Q!'/I%!'-S&d!'-;-Q!'-6%!'$7XuQ4sQ!',%/!&gq%2S7YQ4v!&}v'S7Z!'%I'7ZO8Q58Q5;pB212!&w9$!&wN$5!v&$6!s+$7S7[!#5p&[f0Q1_f1!&|6+f1Q1_f2!'-4$7\O2S7]!vJ-!&{E%S7^f0p+03O!~O$!|n$O!t?%9i34!&y{&!tK$3!tQ%!&z%$!ti%<!s+$=!s8->!sJ-:i35!sh'!sz$35!sn-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Op+04Zp+04bp,4HAlog03gm!#U#-!'ZW+!#34$O5fLf6p+04oQ!~t%!~a~!~aC7IQ7JQ7KQ7MQ7NQ7PQ7QQ7SQ7TQ!{G1Q!{@$Q!{9+!{64b!#id$2!{'C!'/$]u!'-gG4uQ50Q!'-b$57Q11Q1TO1O3S7_!{g+`!'24,!t_Vg03iUQ1@Q7_O2!ti17`O7!|aC!|U$MQ!&sm&!&_-$Q!&VG$66Q63O!#]p%Nf1!sD&!|]/f0!#;s$25O!'%j$9p!|AXp!|5~!|5635p$1!$iJ$!#3[$i!#?u$Q1=!#`k63f3!#[d'!#I9~!#I9~!#I9'E!#I9%a!#I9~Op+05H!#I9%G!#I9@a!#I99a!#I9<g!#I98cp+01_!#I9%Cp+01[f~fz!#D\%vp+01W!#D\CnO5fj!#I6;S!#I6%Kp+01Ofrp+01Gfffb!#I6BE!#I6'E!#I6~!#I6u!s-$2f!#gG$j8!|+44f4!|+~!|+~!|+7F!|+&b!|+~!|+%I!|+&H!|+Ab!|+:b!|+=h!|+9dp+01`!|+&!s'$\p!$/]$!|/&wp+01X!|/DoO5fk!|/<T!|/&Lp+01Pfsp+01Hfgfc!|/CF!|/+F!|/~!|/~1f0O6!z3$F!s%$MQ7Ef0O1!#9H65!'Bl$!zJ$0O2S7cf2O5!sq&3!$~Q%!sm+D!si76f6O2Q7cf3!s_,!$0~If3!$z,$!t+$!}l~!}l~!}l1I!}l&d!}l~!}l%L!}l&K!}lAd!}l:d!}l=k!}l9gp+01c!}l&Gp+0!|<$1Cf~!}l&zp+01[!}lDrO5fn!}l<W!}l&!tX$S!#;q$Kfjff!}lCI!}l+I!}l~!}lw!|b78f8!|b%5O!'MD%!|+~!|+sC!|+;J!|+&e!|+~!|+%M!|+&L!|+Ae!|+:e!|+=l!|+9hp+01d!|+&Hp+01`p!#:|&!$xK&{p+01!$xNDsO5fo!|/<X!|/&Pp+01T!#;q$Lfkfg!|/CJ!|/+J!|/~!|/~!|/09f9!#:V'1O2S7ff6O5Q21f0Q!|9~!|9sE!|9;L!|9&g!|9~!|9%O!|9&N!|9Ag!|9:g!|9=n!|99jp+01f!|9&Jp!#~~&Fp+01!$|>&}p+01!$|ADuO5fq!|9<Z!|9&Rp+01Vfyp+01Nfmfi!|9CL!|9+L!|9~!|9x!{b~!{bsF!{b;M!{b&h!{b~!{b%P!{b&O!{bAh!{b:h!{b=o!{b9kp+01g!{b&Kp!#V%&Gp+01!%$;&~p+01!%$>DvO5fr!{b<!#nt%1!tD$W!#Bz$Ofnfj!{bCM!{b+M!{b~!{bu!#8s6=f=!#8s'5O2f:O5Q2!#am%f0!|4~!|4nH!|4;O!|4&i!|4~!|4%R!|4&Q!|4Ai!|4:i!|4<21!|49mp+01i!|4&Mp!$%J&Ip!#|T$AQ6!{B$Ap+01!%+@DxO5ft!|7<]!|7&Up+01Yf|p+01Qfpfl!|7CO!|7+O!|7~!|7oQ!{T~!{TjI!{T;P!{T&j!{T~!{T%S!{T&RQ7;fB!{T9BQ7j!{T2B!{T&j!y~/B!{T02!{T9np+01j!{T&Np+01fp!#AP&F!{T,!s'$!%0@DyO5fu!{T1B!{T,^!{T&Vp!$BC$p+01Rfqfm!{TCP!{T+P!{T0B!v5%!$A',B!$A''!{k0!{o~!{oR!#8x6AfA!#8x'9O2f>O5Q23!#8x'!|A~!|AdK!|A;R!|A&k!|A~!|A%U!|A&TQ7;fD!|A9DQ7k!|A2D!|A&k!zk/D!|A04!|A820p+01l!|A&Pp!#T-&Lp+01H!|A,!sE$!%4]D{O5fw!|A1D!|A,`!|A&Xp!#hw'p+01Tfsfo!|DCR!|D+R!|D0D!|D4D!|D+D!|D~!|DX!{a~!{abL!{a;S!{a&l!{a0A!{avV!{a&UQ7;fE!{a9EQ7l!{a2!+b1%7l!z3/E!{a05!{a91p+01m!{a&Qp!+-k%!#A\$I!{a,Ep+01!%8{D|O5fx!{a1E!{a,a!{a&Yp!$Ds'p+01Uftfp!{aCS!{a+S!{a0E!{a4E!{a+E!{a~!{aV!#8w6EfE!#8w'=O2fBO5Q24!#8w~!#8wS!|32N!|3;U!|3&m!|30C!|3vX!|3&WQ7;fG!|39GQ7m!|32G!|3&m!z]/G!|307!|393p+01o!|3&!#T#+Op+01K!|3,Gp!$'I$!|3B~O5fz!|31G!|3,c!|3&[p!#oy'p+01Wfvfr!|3CU!|3+U!|30G!|34G!|3+G!|3~!|3P!{P~!{PYO!{P;V!{P&n!{P0Df@!{PtY!{P&XQ7;fH!{P9HQ7n!{P2H!{P&n!yz/H!{P08!{P94p+020!{P&Tp+0!+q5$Pp+01L!{P,Hp!$&m$!{PAp+01@O5f{!{S1H!{S,d!{S&\p!#oH/Xfwfs!{SCV!{S+V!{S0H!{S4H!{S+H!{S~!{SN!#8X6IfI!#8X'AO2fFO5Q25!#8X~!#8XJ!{}2Q!{};X!{}&o!{}0FfB!{}t[!{}&ZQ7;fJ!{}9JQ7o!{}2!+Ha$Q7o!zL/J!{}0:!{}96!#Sv$!{}%Vp!#Sl&Rp+01N!{},Jp+01j!{}GBO5f}!{}1J!{},f!{}&!s3$!#o4+Zfyfu!{}CX!{}+X!{}0J!{}4J!{}+J!{}~!{}H!{B~!{BPR!{B;Y!{B&p!{B0GfCf?!{Br\!{B&[Q7;fK!{B9KQ7p!{B2K!{B&p!yi/K!{B0;!{B97p+023!{B&Wp+01op!#@u&O!{B,Kp!$1B$!{BECO5f~!{B1K!{B,g!{B&_p!#nl/[fzfv!{BCY!{B+Y!{B0K!{B4K!{B+K!{B~!{BF!#896MfM!#89'EO2fJO5Q26!#89~!#89A!{l2T!{l;[!{l&q!{l0IfEfA!{lr^!{l&]Q7;fM!{l9MQ7q!{l2M!{l&q!z;/M!{l0=!{l99!#S&$!{l%Y!#Rx'Up+01Q!{l,Mp+01m!{lGEO5p+01A!{o1M!{o,i!{o&ap!#nO/]f|fx!{oC[!{o+[!{o0M!{o4M!{o+M!{o~!{o@!{4~!{4GU!{4;\!{4&r!{40JfFfB!{4&>!{4j_!{4&^Q7;fN!{49NQ7r!{42N!{4&r!yX/N!{40>!{49:p+026!{4&Zp!+b\%!#@H$R!{4,Np!$/}$!{4EF!{4%B!{41N!{4,j!{4&bp!#n//^f}fy!{4C\!{4+\!{40N!{44N!{4+N!{4~!{4>!#7u6QfQ!#7u'IO2fNO5Q27!#7u~!#7u8!{^2W!{^;^!{^&s!{^0LfHfD!{^&@!{^ja!{^&`Q7;fP!{^9PQ7s!{^2!,iW$Q7s!z&/P!{^0@!{^9<p+028!{^&\p!#R/%!#k2$T!{^,Pp+020!{^GH!{^%D!{^1P!{^,l!{^&dp!#mL/`p!$V@$!{aC^!{a+^!{a0P!{a4P!{a+P!{a~!{a8!z~~!z~>X!z~;_!z~&t!z~0MfIfE!z~&!'Ir$!z~eb!z~&aQ7;fQ!z~9QQ7t!z~2Q!z~&t!yJ/Q!z~0A!z~9=p+029!z~&]p+02!z=$Yp!%+$$!z~'Qp!$-k$!z~EI!z~%E!z~1Q!z~,m!z~&ep!#li/ap!%1Y$!z~C_!z~+_!z~0Q!z~4Q!z~+Q!z~~!z~6!#7Y6UfU!#7Y'MO2fRO5!$[iJS!+Tr,!{x~!{x7Z!{x;a!{x&u!{x0OfKfG!{x&!&L?$!{xed!{x&cQ7;fS!{x9SQ7u!{x2S!{x&u!zD/S!{x0C!{x9?p+02;!{x&_p!#Qf%!#j<$W!{x,!#km$!{xGK!{x%G!{x1S!{x,o!{x&!sT$!#lV+cp!$\L$!{xCa!{x+a!{x0S!{x4S!{x+S!{x~!{x0!zm~!zm5[!zm;b!zm&v!zm0PfLfH!zm&!&O6$!zmee!zm&dQ7;fT!zm9TQ7v!zm2T!zm&v!y9/T!zm0D!zm9@p+02<!zm&`p+028p!#iV&X!zm,Tp!$,c$!zmEL!zm%H!zm1T!zm+20!zm&hp!#ks/dp!$[5'!zpCb!zp+b!zp0T!zp4T!zp+T!zp~!zp-!#7b6YfY!#7b'QO2fV!#7bLW!#7b~!#7b$!{j2]!{j;d!{j&w!{j0RfNfJ!{j&!&RZ%!{jdg!{j&fQ7;fV!{j9VQ7w!{j2V!{j&w!z6/V!{j0F!{j9Bp+02>!{j&bp!#QE%!#iC$Z!{j,Vp+026!{jGN!{j%J!{j1V!{j,2!{j&jp!#k`/fp!$Zf'!{jCd!{j+d!{j0V!{j4V!{j+V!{j~!{j$!z_~!z_+^!z_;e!z_&x!z_0!'fU$!z_%!&dU&!z_ch!z_&gQ7;fW!z_9WQ7x!z_2W!z_&x!y'/W!z_0G!z_9Cp+02?!z_&cp+02;p!#h`&[!z_,Wp!$+@$!z_EO!z_%K!z_1W!z_,3!z_&kp!#j}/!sc$!$Yc$!z_Ce!z_+e!z_0W!z_4W!z_+W!z_~12x!#7C6]f]!#7C'UO2fZ!#7CL[!#7C{!{Y2`!{Y;g!{Y&y!{Y0UfQfM!{Y&I!&rK'!{Yaj!{Y&iQ7;fY!{Y9YQ7y!{Y2Y!{Y&y!y}/Y!{Y0I!{Y9Ep+02A!{Y&ep!#Py%!#OM$]!{Y,Yp+029!{YGQ!{Y%M!{Y1Y!{Y,5!{Y&mp!#jj/ip!$Y0'!{YCg!{Y+g!{Y0Y!{Y4Y!{Y+Y!{Y{!zN~a!zN;h!zN&z!zN0VfRfN!zN&!&j@'!zNbk!zN&jQ7;fZ!zN9ZQ7z!zN2Z!zN&z!xr/Z!zN0J!zN9Fp+02B!zN&fp+02>p!%q0+!zN+Zp!$&r$!zNER!zN%N!zN1Z!zN,6!zN&np!#j+/jp!$X&'!zNCh!zN+h!zN0Z!zN4Z!zN+Z!zNy!#6y6afa!#6y'YO2f^!#6yL_!#6yr!{H2c!{H;j!{H&{!{H0XfTfP!{H&L!'xV0!{H\m!{H&lQ7;f\!{H9\Q7{!{H2\!{H&{!yl/\!{H0L!{H9Hp+02D!{H&hp!#P&%!%>k&!{H+\p+02<!{HGT!{H%P!{H1\!{H,8!{H%20p!#in/lp!$W1'!{HCj!{H+j!{H0\!{H4\!{H+\!{Hs!z=ud!z=;k!z=&|!z=0YfUfQ!z=&M!#>1,!z=_n!z=&mQ7;f]!z=9]Q7|!z=2!-\x$Q7|!xa/]!z=0M!z=9Ip+02E!z=&ip+02Ap!%qC+!z=+]p!$%I$!z=EU!z=%Q!z=1]!z=,9!z=&1p!#i,/mp!$Ue'!z=Ck!z=+k!z=0]!z=4]!z=+]!z=q!#6W6ef!,Z{&Ff]O2fb!#6WLc!#6Wi!{72f!{7;m!{7&}!{70[fWfS!{7&O!&}M+!{7_60!{7&oQ7;f_!{79_Q7}!{72_!{7&}!y[/_!{70O!{79Kp+02G!{7&kp!#O,%!zZ%c!{7,_p+02?!{7GW!{7%S!{71_!{7,;!{7&3p!#hD/op!$Ti'!{7Cm!{7+m!{70_!{74_!{7+_!{7k!z+lg!z+;n!z+&~!z+0\fXfT!z+&P!#=V/!z+]1!z+%60Q7;f`!z+9`Q7~!z+2`!z+&~!xP/`!z+0P!z+9Lp+02H!z+&lp+02!#=^'1d!z+,`p!$#r$!z+EX!z+%T!z+1`!z+,<!z+&4p!#g[-!$mq$Pp+01L!z+Cn!z++n!z+0`!z+4`!z++`!z+i!#656ifi!#65'aO2ff!#65Lg!#65`!z~2i!z~:40!z~%80!z~0^fZfV!z~&R!'&n+f:!z~^3!z~&2Q7;fb!z~9bQ80!z~2b!z~%80!yJ/b!z~0R!z~9Np+02J!z~&np!#N0%!%@:&!z~+bp+02B!z~GZ!z~%V!z~1b!z~,>!z~&6p!#fo-!#N$$!$RF$!z~B40!z~'40!z~0b!z~4b!z~+b!z~c!yscj!ys;1!ys&!&IH0_f[fW!ys&S!#<{0!ys\4!ys&3Q7;fc!ys9cQ81!ys2c!ys&!&F^/c!ys0S!ys9!sB$K!ys&op+02Gp!%>K+!ys+cp!#}m$!ysE[!ys%W!ys1c!ys,?!ys&7p!#f'-!$jv$Sp+01O!ysC1!ys+1!ys0c!ys4c!ys+c!ysa!#5k6mfm!#5k'eO2fj!#5kLk!#5kW!zm2l!zm;3!zm&2!zm0af]fY!zm&!'$@'!#L}$!zm\6!zm&5Q7;fe!zm9eQ82!zm2e!zm&2!y9/e!zm0U!zm9Qp+02M!zm%!#Kd$Ip!%=++!zm+ep+02E!zmG]!zm%Y!zm1e!zm,!&p5&9p!#e?-!#M'$!$Ox$!zmC3!zm+3!zm0e!zm4e!zm+e!zm[!ybZm!yb;!-/#%8!&J-/!'@-$!yb&V!#<H0!yb96!ybE7!yb&6Q7;ff!yb9fQ83!yb2f!yb&3!x-/f!yb0V!yb9Rp+02N!yb&2p+02Jp!%;:+!yb+fp!#{e$!ybE^!yb%Z!yb1f!yb,B!yb&:p!#dS-26p!$NN'!ybC4!yb+4!yb0f!yb4f!yb+f!ybY!#5I561fq!#5I'iO2fn!#5ILo!#5IN!z\2o!z\;6!z\&4!z\0df`f\!z\&!'3&'!#L$$!z\98!z\E9!z\&8Q7;fh!z\9hQ84!z\2h!z\&4!y$/h!z\0X!z\9Tp+02P!z\&4p!#L6&!%9U%!z\+hp+02H!z\G`!z\%\!z\1h!z\,D!z\&<p!#cg-!#L-$!$ML$!z\C6!z\+6!z\0h!z\4h!z\+h!z\S!yQQp!yQ;7!yQ&5!yQ0efaf]!yQ&Y!#;m0!yQ99!yQ85!yQ/:!yQ&9Q7;fi!yQ9iQ85!yQ2i!yQ&5!wu/i!yQ0Y!yQ9Up+02Q!yQ&5p+02Mp!%7E+!yQ+ip!#yZ$!yQEa!yQ%]!yQ1i!yQ,E!yQ&=p!#b{-29p!$Kw'!yQC7!yQ+7!yQ0i!yQ4i!yQ+i!yQQ!#5#65fu!#5#'mO2fr!#5#Ls!#5#E!zK2r!zK;9!zK&6!zK0gfcf_!zK&!';@'!$so%!zK8;!zK87!zK/<!zK&;Q7;fk!zK9kQ86!zK2k!zK&6!xo/k!zK0[!zK9Wp+02S!zK&7p!#K9&!%5]%!zK+kp+02K!zKGc!zK%_!zK1k!zK,G!zK&?p!#b7-!#K1$!$JJ$!zKC9!zK+9!zK0k!zK4k!zK+k!zKK!y@Hs!y@;:!y@&7!y@0hfdf`!y@&\!#;:0!y@9<!y@88f4!y@,=!y@&<Q7;fl!y@9lQ87!y@2l!y@&7!wd/l!y@0\!y@9Xp+02T!y@&8p+02Pp!%3M+!y@+lp!#wO$!y@Ed!y@%`!y@1l!y@,H!y@&@p!#aK-2<p!$Hu'!y@C:!y@+:!y@0l!y@4l!y@+l!y@I!#4]69fy!#4]'qO2fv!#4]Lw!#4]<!z:2u!z:;<!z:&8!z:0jfffb!z:&^!+3Z'!$pI$!z:8>!z:8:f6!z:,?!z:&>Q7;fn!z:9nQ88!z:2n!z:&8!x^/n!z:0^!z:9Zp+02V!z:&:p!#J<&!%1b%!z:+np+02N!z:Gf!z:%b!z:1n!z:,J!z:&!s'$!#`_'!#J4$^p+01Z!z:C<!z:+<!z:0n!z:4n!z:+n!z:C!y/?v!y/;=!y/&9!y/0kfgfc!y/&_!#:_0!y/9?!y/8;f7f3!y/'@!y/&?Q7;fo!y/9oQ89!y/2o!y/&9!wS/o!y/0_!y/9[p+02W!y/&;p+02!s=$!%/O%!y/+op!#uD$!y/Eg!y/%c!y/1o!y/,K!y/&Cp!#_s-2?p!$Em'!y/C=!y/+=!y/0o!y/4o!y/+o!y/A!#4;6=f}!#4;'uO2fz!#4;L{!#4;3!z%2x!z%;?!z%&:!z%0mfife!z%&a!+6K'!$lu$!z%8A!z%8!+F?$!z%&B!z%&AQ7;fq!z%9qQ8:!z%2q!z%&:!xM/q!z%0a!z%9]p+02Y!z%&=p!#I?&!%,d%!z%'!#^4$Q!z%Gi!z%%e!z%1q!z%,M!z%&Ep!#_/-!#I7$!$D=$!z%C?!z%+?!z%0q!z%4q!z%+q!z%;!xv6y!xv;!-iH%8;!xv0nfjff!xv&b!#:+0!xv9B!xv8!+G5$2!xv%C!xv&BQ7;fr!xv9rQ8;!xv2r!xv&;!wB/r!xv0b!xv9!wa$Z!xv&>p+02Vp!%'N+!xv+2p!#s9$!xvEj!xv%f!xv1r!xv,N!xv&Fp!#^C-2Bp!$Be'!xvC@!xv+@!xv0r!xv4r!xv+r!xv9!#3q6!zP$B!#3t'yO2f~!#3tKp+01@!#3w,!yv/{!yv;B!yv&<!yv0pflfh!yv&d!+9&'!$h|$!yv8D!yv8!+H[&!yv$E!yv&DQ7;ft!yv9tQ8<!yv2t!yv&<!xB/t!yv0d!yv9`p+02\!yv&@p!#HH&!%%f%!yv+4p+02T!yvGl!yv%h!yv1t!yv,P!yv&Hp!#]]-!#H@$!$A;$!yvCB!yv+B!yv0t!yv4t!yv+t!yv3!xe,|!xe;C!xe&=!xe0qfmfi!xe&e!#9W0!xe9E!xe8!+IQ&!xe$F!xe&EQ7;fu!xe9uQ8=Q7=f1p!'@bf!yT/u!yT&=!wx/u!yT0e!yT9ap+02]!yT&Ap+02Yp!%$<+!yT+5p!#q{$!yTEm!yT%!'@n1u!yT,Q!yT&Ip!#]`-2!%m]$p+01a!yTCC!yT+C!yT0u!yT4u!yT+u!yR3!#4D4!tP$F!#4D'}!t1$1C!#4GOD!#A@-!sm$~!zZ;!&mk$!zW0sfofk!zW&g!+<;'!$eo$!zW8G!zW8!+Ki&!zW$!&mh%6GQ7;fw!zW06vQ1!&@i:4!&fT%8>!tp0tfpfl!tp&h!#620!tp9H!tp8!+Hc&!tp$!&fT%6HQ7;fx!tp,!&_S%!yW%y!te&!';T%8?Q7=f!|9$!|WfS8@!|Z,y!|Z&?!z~/y!|Z0!':m82e!|_$!|Z&Ep!#D2&!|d$=!|Z,9p!#fj$!|ZD21!|Z%m!|Z1y!|Z,!':y%!|U%Qp!}_'Ip!$_u&e!|ZC!';&'4!';&0y!|Z4y!|Z+y!|X/S8A!|]9!tS$JO2S8BQ7fp+01G!|YPHO:S8C!|\%!s+%i363ms1pB0136!v-,xQ8>Q7=f4p!#6Urx!xy&>!wE/x!xy0!&mO82dp+02!&mO%2!s'$\p!%#&+!xy+8p!#s8$!xyE0!xy%!'@t1x!xy,!&m[%!#<~$!#_P+!%kU$p+01!'@}B4!&md'4!&md0x!xy4x!xy+x!#6U2MQ8@Q8A!y#18B!#5c$!#3r:H!#5a4vfrfn!#3o%j!+A9'!$dO$!#3o7J!#3o7!+P4&Op+06K!#3o%JQ7;fz!#5a,2!z\'!z-'!+-a&f{!tp&!&jL$Q7=f7!y|t!/a4$!t7&!&bW$!xR/|!z-0!&`c82h!z3$!z-&Hp!#DE&!#DB$!z-,<p!#f-$!z-E4!z-$20!z-1|!z-,!&`l%!z%%Tp!{3'Lp!$]-&h!z-C!&`u'4!&`u0|!z-4|!z-+|!z+3!va%}!va/K!va4}!va0m!va9ip+02e!va&Ip!#AR&!$pm%!va+=p+02]!vaG5!va%1!va1}!va,Y!va&Qp!#Us/!%\7$p+01!&[EB4K!va+K!va0}!va4}!va+}O!#A<?!tL$N!#A<&!}h;L!}h5zfvfr!}h&n!}j1!}h9N!}h8!+LR&!}h$!&a$%6NQ7;f~!}h3K!#9FOL!#By,!yL$p+01@!yO/M!yO3p+01!&Om/30!yR9lp+02h!yR&Lp!#8O&!$gO%!yR+@p+02`!yRG8!yR%4!yR0!t]%!yU+\!yU&!}3$!#OZ+!}G$!$,-$!yUCN!yU+N!yU/!t6$!yX3!s;'!y[$!s3%!}?0!tp+!&Jh/3!&S>82mp+02!&S>%!#@L$ep!$ca+!vO+Ap!#_F$!vOE9!vO%5!vO4!&Jq+2!&SG%!|y%!#LU+!%MI$!}'$!vOC!&SP'4O!vO3B!vO7B!vO/B!},?Qp+01R!},CP!},5~fzfv!},&r!}/1!},9R!},8!#rA%!},%!&Pg%6RQ7;p+01C!}03O!}0PP!#ZL-!w^'!&Gd/33!y=9op+02k!y=&Op+02!x[$!$ag%!y=+Cp+02c!y=G;!y=%7!y=4!&?2+2!&Gm%!|a%!#C=+!%Bw$p+020!y=C!&Gs'4R!y=3E!y=7E!y=/E!|d8F!tn,!&@z%!{$%!#K$+!{<$!#9h%!tnB!&A$'4S!tn3F!tn7F!tn/F!{'=Up+01V!{'CT!{'4!yz$f~fz!{-&v!{01!{-9V!{-8!#gE%!{-%W!{-&V!{-&G!{-3S!{-PT!{-7!&3y+2!&<N%!#sk$_p!zW'!%8{$p+023!w_C!&4#'4V!w_3I!w_7I!w_/I!yM,!t-;W!t-+W!t-3J!t-7J!t-/J!xe;Yp+01Z!xeCX!xe8!%;%$f~!xh&z!xj1!xh9Z!xh8!#m1%!xh%!&1}%6Z!xh&K!xh3W!xhPX!xh-!vz;!&#h'4Y!vz3L!vz7M!vz/M!x$+!sJ0N!sJ/N!wD9]p+01^!wDC\!wD8K!wI,!wG&~!wI1!wG9^!wG8!#N]%!wG%!%u-%6^!wG&O!wG3[!wGP\!wG/!vA0P!vA/Q!vA9`p+01a!vAC_!vA8Np!&ch+!vA$p+01Bf}fyfu!+TG&!vD9a!vD8!#h;%!vD%!%gl%6a!vD&R!vD3^O5g03kY!uI'!'\@/+01S!zJ9`!zJ$S8D!s3$!zM,lo!'i',6?f6f2g03m;Q!sP&Q7@Q2_Q2!$SL%1!/LH'!s|$!%]V$S8Ef0O2Q1Nf0!s<$O2!/l>$f!sS%!sa$f1O2S8F!'Wj$1iO2O2S8GQ2{g03n]f1O1!s2$40BQ2_f1O2!s5%1aQ2ff1O2g043B!s2&!#5,%!'jx,4b!'jx$8HeQ8H!'ju157!00q%!'jr~!'jr?54!/tG,!s6$!'jo356!/tB6!'_oU!s%+4UQ4VQ4W!/q=0eQ4ZO1S8IO2S8J!sB1hO2Q!/qN$Q4]O2!sh<8IO1S8KO2!s?'[!s]1!/q{&O3!'iU2!/q0/2!s624Q4c!/q6&!/rJ4!sK,bQ1@f4O2S8LO4f4!/r:,!s2-!'j\D!'bWW!'jm$oQ4vO3S8MQ4sQ7Y!'beG7YQ50!/m[+!/m]b!/l+'r!/pz$8M!/n\gm!uV'!/qy&!/pZh}!'f-1!sr_~Q!/p?+:Q52O1S8N!/p,3!xMYu!x?U|!/oL3!'pPH!s+$8i374__x4pB0137Q!}v/!#6g$7\!'fy'f!#CT%[Q!/n8$!$g^$!#3]%Pf4!/n8,!/n-'7!#?'$1[f5f6!sn%6!sI$O!/my>!'q`1!/n#$pB1137f0Q1Jp+05>!&;G%fLp+06\p+06ep+06mp+075O!/lU$!'hX~!'hXiQ8GeO3i382Hx!wL$8!w`$mg044j!#;B,O3O8O<g046K!#?5+p+01SO3g047fS8O!0V]2+01TQ2U!#?;/!%v~%8PO2S8Q!#?<$!t-$7Q2sp+05g!0Iz0!sk'p,2spQ!sX/p+05FQ6vQ1@Q8P!yI+!w\%0!y-$f0Q1aO!$0I&e!#;y/a!#;y%ReQ8R!#;y26!#;y~!#;yG3!#;y13!#;y45!#;yo!'}$>cO4S8S!'|~_7Yg048AS8T!#4k+!'|}%8U!#5oI!'}?,!#55\!#82$7YQ54O3S8V!#5CG8VQ4sQ!tw+!#5C$!#5=L!#5+,?Q1@f1f2O3Q7!/l_$[f2Q1Pf!$z4&W!xd%8Wf4!#4U5!/{D5ap+05=!{]%Kp+06hO!/xw$!#4+~!#4+j!/xP$8Q!#P7$_O6g048h!#I;28E!#H#$!#I-$S8X!sG2!#Hl%aO4Q30O3S8Y!#3B,1@g04:KS8ZQ8Yf!/Op&>Q1MQ!#H_'aO2O2O1Q8ZQ30!#9h$!sJ'!#Id'!%o^$S8[!+[i$Nf!u%$d!s`&4CO2f0!sZ+!wU%3!sO%3!t/34O2Q8O!t/3!%`S$S8\!'eo$Nf5!s<$!t/+!#4m/g!#4m%]eQ8]!#4m2<!#4m~!#4mG9!#4m19!#4m4;!#4mSg04;iS8^Q!0=K&8_!/UW+4M!/z&1JQ1PQ3`Q4Mg04<JS8`!s^'O2Q4O!/v$,8ag04<gS8b!sH%Q35Q4Rg04=NO2S8c!+5R%4MO2eO3S8dQ1MQ4PQ1NQ4O!sx&S8eQ6pg04>4S8f!tp,geS8hQ8gQ8^p+05!0B+$!u+,1!/t>$S8iO1S8j!xN+5C!u4&1hQ8`!s7&!vM$!v\&!s5%S8k!/U[,8b!s@'Q!u'+1hO2eS8!$_W%!wF%8k!yv$Q8k!sz'6pQ8fp+05D!s}&meQ8mf0Q4CQ4Bf9f!{{$i391apB0139S8nQ4BQ7UpB1!s5$of:!+7L$8pQ7Rf3!s`&>!s`%!s['q!s[$O!s['rf?!s[&sQ7Lf6!s[&D!s[1tQ4BQ4F!s['ufE!s[&vQ4@p-0Q!#De/!#:q-!#O#9!s%%8KO1O1S8wO1!#O1+!sI$8wO2S8x!#Os>8x!s/'J!s~-fO1O2!#Op5S8y!#Os:!s+/cf8!#O4,8!#Oa18!#Oa%5O2O4S8zO4!#PQ+!#P85!sU'7!sU%{f8Q8L!s}>6!sN%|!#Q9<!s+/!sY$8O2!u$3!s2CS8}!s5/!#Q]D!s=9g04?XS8~!#>CUzQ8TQ4~!#=`&6S90!#?^+!#>}A8T!#>}$g04@<S91!sw&!#@_+6!xo%!s8&5UO2S92!0=`+8!#Oa`!tO%!+?s&8NO1O2S93!#AtI!vL:!#B$W!tR%5O2S94!#PBS9!0@h,6!u+C!+:~]!ts%cO2S9!0Br&g04@_!s`7f:O6S96!#TKa92!ys0!sra!vw$4w!#W#l94!#W#s2Q1:Q51O1S97!0H35!zIR!v-A5!}o2!t3+!{?ow!#XPTu!{4-!#XR+!#XZT!#XR$i3:4__x!sF$3:i3;4__x!sN$3;i3<4__!+fn$3<i3=4__x!s^%=i3>4__!/]6$3>!#;\>8iQ6o!#A0%98!#KX&!#?U'f8O2S99f6!/mt-!#K|%!$T+%1[f4!#FZ'f8!#?$$!sy&!#?L'f7O2S9:f;O!#m}$@f9!#@y$9;Q1[f7Q1_f5!#Za-]!tH%<!#ZY%:O2S9=!sa&<!0?b$!u-,!#G`+f!%#t$f:!t^%:f9!t^0!s+\!#[E7!s+$:!s+$;!s+$<!s+$=!s+$>f0Q6>!#C5%O!#Co%a!#C6%!s6'A!0K5']!s=$f<fWfYp+045p+072p+07:p+07>p+07Fp+07KO!#N4$!#O6,35i3?2zh!s2$!#Nv$!s+%>!s8-!z4%=!s8%!#K315!+=b$f!0A6$fS!s9$!#K0$ei3@2H!t5%@i3A2H!+Oh$!#Og$k!s+$l!s+$!0L~$i!s+$!#Pc~!#PcR6pO4i3B2_H!{t$Bi3C3Hxq!s3$!-<a$2n20!/vL&12!s/&Q8Z!#sD8c!#zh'c!#Q9&9?f1O2e!sy%i3D2!t,&Dg04ACQ8XQ8YO2ef7O6f3f2O>Q8O!1/q$!#I|$8O!1/@$p+05!sB%cQ2pp+05:!s4$gQ2op!+^]'O4!s$'Q!18tk!#`'&!#_k/@g04B`Q1x!v#9!&L,'4!&L,&S9@Q30!#St'Uf8f4g04DF!sd$[Q2{Q2}Q1[!ve%!1&W$pB0121Q2[g04DfS9AQ9?Q2~Q1_Q2|!sJ%3!sJ+!18O'!sq0d!sq&Q9A!tx9!&=Z$S9B!s3$!t{&!1+4+1O3S9C!t@$^!s9,Q9C!#5K+f0!tF,!1,7,!t7+!,72$S9D!#y?%O2!tj&g!t5+Q9D!0Co$!xA${!#hw%2Q1_!#iD+!t|$!&/U$S9E!sk+h!sF&!#UL1h!#UL$9FeQ9!+d,25=!#UL~!#ULG:!#UL1:!#UL4<!#c;T8_Q8aQ8dQ8eQ!#SR-!0nm%!#S<-D!#S<2D!#S<0!#R=%9G!#S<3D!sZ$!#S,/9G!#S,$9G!#S,3!+fc%9HeQ9H!#S,$8nQ8oQ!#R\,8qQ8rQ!#R8,8tQ8uQ!#QlC8y!#y,A8}!#N`98L!#N518|!0kx,8zf8Q8{!#3N%!#N5WQ!#MBJ8U!#MB'Q!#M=2!,0Y$5!07I%!#MB&1TO2S9I!#MBLg04FJS9J!#CkT7Y!#J=+72O2S9K!#CvG8U!#wm/S9L!#FhD!#L,c:Q1b!#ON$!#{$'!#KmdI!#KmmKQ!+jF'8U!#~W$9N!#K{mK!#K{s:Q!#Ks~!#Ks$M!#Ks:!zoW!$$|+t!z~'u!#\T$sQ!w2,9L!#|r-!#KDX!#K<$!#K4$!#K+$!#J|$!#JtD!#Jh'3Q1PQ99f7!#6a,2{Q1[f2!+Y[$[f3f!0B{'9:f:O2Q!#J2,6!#J2&9<Q9=Q9>!#<$+8Q1_f9!#K7%1_f:!#J]+f:!s=%!#I_~!#I_8P!#;:%k!s3/!#I\'!s;$fYfZf<fXp+046p+073p+07;p+07?p+07Gp+07LO!#G3$!#I\/p!#IVL!vD+PQ1_fO!'$I$!#Ic%F!vG,!s5$!sC%e!s`$@p!#IS~!#ISx!#C}59Ep+04h!#Cp2!#C5+2f1O4S9OO3S9P!#D$-Q9OO3Q9PO2O3ei3E3Hxy!{V$Ei3F1!s1%F!|3$m!#JZ,12j01012112e1!#J#%9Q30!#JD$6g04FnQ9@Q30O2eO8g04HRQ1x!#GS/O4g04J3!#IG0!$Sg'!#IL&!,cPO!,[i64H!si$4H!sj$!$&7$!$&<,V!0S'%!0YR'4KUg04L0!$UJ6O4Q1Mg04MR!sD9g04O!0j79O2g04PV!$VH7!0qg%!0qH$p!0Sk%8O3f0OHQ!0[-~!0[-/!v'&Q2TOBp+05b!$,a4W!$,^$7@Q8[f:f6g04R=S9Q!,a8%!%Vz/!#5q$!1^s7f2!sn$!yf$7!$-#$8\O2O2i3G2lo!yd$GO2i3H2!06]$3HO2i3I1O!s3$IQ2UQ9Q!t:I!$/c&!t;/!#K=$f!~u&!#py%G!s-&Hp,2tp!t-$!s}F!$^t$!t$+9B!sv,!#},$8OQ2V!#{Y&Q8[O2p+05I!#LF/d!#LF%ReQ9!$0[39!#LF~!#LFG6!#LF16!#LF48!#LFT!$0[47[Q!,'\%5@!#95&6k!,'\&pB!$'U~!$'Uf!#WN':!1s<+!yJ,!|U7O7g04RW!$Pk-fp+01gO2!~w%!}N&Xp+06hp+06gp!'ie&Pp!&St'p!&|p'f{fw!,zn%!%1f%!$P[4fg!$PX6p,2rafSp+01dg04TE!t[,p+06dO3g04Ui!s<1cO3f5fKf3f4f0f1!#4q+!#5#$4Hrokp+06ag04WN!#5o8!$Qo$35Q4_Q2eO1Q2fO2!1H@%1m!s1%6Vg04Y<!#Zg+!z&$,3HbNQ!1TR'3S!#`n$g04ZZ!sQ/S9SQ1_!1UI$!1Uc&O2Q9SO2S9Tf0Q3R!si$PQ3QQ3SQ9T!#XR'!s:+!}e/n!}e&UeQ9U!}e3C!}e~!}eI@!}e2@!}e5B!}eg!#F{'!$;B2!$;2a!#Pw$!#nD,!#SyF!$Mr%!#JC,8U!#JC&!#nb+!$9kX[f2!$5'$[!,9a%_f2f3O2O!s=$!#Gp:f0!1\Y-Q9SfMO!t<%!,00~!,00jB!#g`$J4Hcr!#pd$Ji3K4Hcr0!s4$K!#go<!v^$i!sF?212i!}t6!1cI%j!{K&2S9V!s7-LO2S9WO2S9X!}i%!}L2j!}L&YeQ9Yg04\;Q9X!#J3$Q3:!1Q-09Z!s<1!1TO$9[O2!1Vi89VQ9Z!1ViJ!1g3%!1b%$!1`M0YOBQ9WQ9[!srX!1`r0ZOBO<Q38!u~$UQ3[f1O4!s0$!#4?0@!#4?~!#4?G=!#4?1=!#4?4?!#4?~!#4?b!#^p$!$H65!#W\G7Y!#44%!s7'8U!#`u-!#4?X1f!#y-&P!s2'Pf1f!,=43!#4?0!yV0!zU-:fK!#4I~!#4Iji3L4Hlv0!t6$L!u$&Oi3M4Hlv!#4S$M!#4g$!#4'Bg04\!2OK'!-%p%_Q2UO4Ofi3N3F!1C7$3Ni3O4Hgf!s4%Oi3P4KEEP!s4$Pi3Q5Henv!sC%Qi3R4ART!s4%Ri3S3HA!tc%Si3T3MI!s3%Ti3U3WM!s3%U!tw21!#6D2i3V3MU!sS%V!sSEW3ZP!sS%W!sSEX3G!-'M$3X!sS'11!sS;Y4STK!sT%Y!t%+!sT<Z3FR!sS%Z!sSC!#F5$!,Bd'!tX2!#9M3i3[2jf!t%$[!t%2!sR$12m!t%,B012p!sLHq!sLHr!sLHs!sLCi3\3x!,n#$3\!syHu!sLHv!sLHw!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!x=E]2m!{T%]!sRC!sF'1!#Al9!sl$6!sl?212gi3^4HA!-51$3^i3_2c!tN%_OCi3`3HAppB213`!s+%i3a3mo!#65$ai3b3INA!s3$bi3c3Hzs!s3$ci3d4Hrng!sp$di3e5Hdisj!s5$e!ta+!u/:i3f2Hz!sR$f!u57!sR1g4Hmem!sT$g!sTEh7Hfield!,gX$h!sWC!sL$c!s}Ei5Hhead!sU$!#3~C!s+$S!ymHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH!#7HH!#5YH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLA3Bi3j3Ok!$A+$j!sS7!s/%!sy%i3k3Ok!$Ag$k!sSEl3Ok!$sv$l!sSEm3Ok3!sS$m!sSEn3Ok!#dh$n!sSEo3Ok!#5I$o!sS?!-DY&3Bi3p4Hgok!s4$!#>R+!#DN739i3q3H!sS&qi3r4Hrel!s4$r!su%!sg2!#@d3!tcA3Oi3s4Hgf!s4%s!tq't4Hm!tD&t!uzEu3Hz!uz%u!sSEv3Hz!y5%v!sSEw4Her!u`%w!sTEx4Hfdn!sT$x!sTEy5Hwant!sU$y!sUEz5Hsiz!#sg$z!sUE{3Hhv!sS${!sSE|4H!0~u%3|!sTE}4Eai!u]%}!sTE~4Edi!va%~!sTD404E!1$@%40!yQB9i414ESP1pB2141i423ESP!s3$2i433!1g%%43i445Hsse!s5%4i452MI!s2$5i463_!-NM$46i473_!#J#$47!|#?!ty%83_H!s3$48!uNCp!|91!ut<93ST!sy%9!usA2ii4:4HbdE!sT$:i4;4Hcf!s4%;!u2E<4Hcl!sT%<!sTE=6Hlive!sV%=!u=E>4Htp!sT%>!sTE?6HenvE!un%?!unE@3Lc!y8%@i4A5Lc!xH$014A!u@EB6Labov!|T$4B!sVEC5Lmo!1/>$4C!sUED6Ltrans!sV$D!sVEE5Lrefl!sU$E!sUEF4Lloc!sT$F!sTEG4Lpo!v8%G!sTEH5Lpush!sU$H!w{EI4Low!~b$4I!sTEJ5Lperm!sU$J!sUEK5Ls!xC'K!sUEL4Lstk!sT$L!sTEM3Lm!}G$4M!z&EN3LRT!sS$Ni4O3LOW!s3$O!vnEP5USP16!sU$P!sUEQ4USPH!sT$Q!u:ER4LO9!t&%R!sTES3LOS!sS$!#I,'!#VS;4T3HA!xt%T!t$EU3HA!s3$4U!vjEV2HA!sR$Vi4W3Hnz!s3$Wi4X3Hf!{<%Xi4Y3H!-5#$4Yi4Z3Hfd!s3$Zi4[2cf!s2$[i4\3PM!sY%\i4]2!se&]i4^1F!s1$^i4_2t!vA%_i4`2t5!s2$`i4a2t4!s2$ai4b2t3!s2$bi4c2a7!s2$ci4d2a!sb%di4e2a!sb%ei4f2a!sb%fi4g2a!sb%gi4h2a!#9;$hi4i2a!#9:$ii4j2t!s>%ji4k2t!s>%ki4l2t!vV%lo").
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
  ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "#5@=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g04^Rp,2RTO1g00:HS10p-0pB1000Q10p,3ptr!s+%g01fDS11g008[S12g009>S13g001`S14Q!s%$g002jS15O1O1S16O1S17O1S18O1S19O1S1:Q1:p,2StQ12Q13Q!s`'Q!sO%;O1S1<O1S1=O1S1>O1S1?g025[Q19O1!ti%S1@g009\Q!tM$2ES1A!sh$!tE&BO1Q1?O2!t0'<O1!s8$!s%U:g00;>S1Cg00<3fL!vE$=TfM!s/$0JS1Dg000dS1Eg01QAS1Fg01EPS1GQ19fJO2O1S1Hg02DW!vk'2DSp,2ISp,1gO4S1IO3Q1DQ1EQ1Hg01ZHS1JQ1Ig001BS1K!uO/LO2S1MO3g00BaS1N!x%$fQg03UkS1OfPfOO2Q!tb$D=S1Pg03XfS1Qg03Z@S1Rg00FdS1SQ1>g04_mO2S1TQ!s6&0LkS1Ug00N^S1VQ1>p,2spO2S1Wg01P<!wp-4Q1A!s%$!tf&XO1S1YO1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_p,2gpp,2tpfFfEfD!tE%p,4addrg00GJ!v?;`O1S1aO2S1b!s[%Q1UQ1aQ!v:&!t^+7O1!s$+2S1cO2S1d!t50fMO1O2fCfBfAf@f?f>f=!sy=B!st/eO2S1f!sS=4!v-/gO1S1hO1S1i!sf'jO2S1kf8!sh:A!t=$S1l!t@,!wd$n!wd'3[ZS1oO2S1pf7!sk+g03]3S1qQ1e!ss$!tQ,rO2Q1oO2O2S1s!tC-qQ1jQ!sD0tf6!sF1m!sF1uf<f;f:f9OOfHQ1TfGg01olS1vQ1?O1S1wfIg03_4S1xg00WGS1yO1O7O2f4O5g03?>S1zQ1yfJQ1^g03`XS1{f6p,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s!sI$7p,2s8p,2s9p,3s10!s+$1p,2raO>O4g01:;S1|p,2St!yY+Cl!xa&p,3envp,7cl_livep,9cl_frames!|M%Sp,1cfLfKg04aMS1}!|U'_!zl$p,2loO@g046KS1~!sZ%TfLO3p,5!sn$p,1cp,2sEfNp,2mEfM!|H$g004FS20g00[cS21!~@$EO2S22O1S23O7p,6rd_eoffOg02F4!{g:24O2Q!v`%OQ1ag03@\S25g02@Cg02A`!s^;6O1S27p,3nxtg02ekQ!s9%8g02hi!s\;9Q24!}M+1@DS2:!sQ%Q11Q1EO1g03=a!sd9O3O1S2;g00BCS2<Q1I!}0'TO1p,4outpg02:O!tK;=p,3howp,5startp,3eofp,4pastg02mA!s_;>g02n_!sD;?p,3rstp,4skipg033;!sQ;@g02G!tn<Ag03B9!sD5!z&&1gO5S2Bg03C!#8>7!u@$d0O5S2C!s2%1OHO4!xL&PQ1cg03FUS2Dp,2niQ2<p,2tip,2nop,2aop,2top,2p1p,2p2O8!sc+Q!#5l9lO1S2E!#4y&S2FO2S2Gg003fS2Hg04c<S2Ig04dYS2Jg01]kS2KQ!s%~!s%~!s%%g01^JS2L!ug%MO1S2NO1S2OO1S2P!s<%Q!#8''!s$+S2R!s95S!sN5!s$ap,2jzO2Q20Q2IO1O3O4g04f6S2TfRO1g04geS2UQ1yf!yn'fXO1fVO4Q!s=%T!s=2g03LLS2Vg01K6S2!z7+!sK$Q1}fZfYO2O3O1g01?CS2XQ22Q22g00L4S2Yg00LOS2ZQ2<Q2:!#4U$f0O3S2[O2Q2Zg01@aS2\!s@/]g00MHS2^Q1L!#9p&!s%%XO1S2_O1S2`O1S2aO1S2bO2S2cO2O2i202ivpB0120S2dQ!t|6[fZ!t|$3g00?5fUO1Q1DQ11Q21Q1Eg01C6S2eO2S2f!uH$CUS2g!#7=$`O2Q!s2&p,2ΣO2S2h!#B=&g00QJS2i!sQ%aO2Q!s2&!sQ+j!sQ&:g04Y<S2k!sQ%bO2Q!s2&!sQ&!tj$MeS2lg00NAS2mg04ZZS2n!sL/Q1J!v<'4!s%a=!y_7S2o!s=7O1S2pO1O2S2qO2Q!ta&f!wD$g01E6S2rQ1G!xn$1A>S2!#;M%d!sG&F0S2t!sG%Q!sB&!v?+uO2S2vQ2MO2S2wO2g04i?!x/12u!s\'fe!sv$;^!#5_47dblocksp,7i!s0%g01=?S2xg00\C!sW3O3S2yp,1gO2O6S2zQ1}fbfaO2O6g00JDQ2YQ!z}%1aO2S2{!s7&!#5g42`!vC,|O2S2}Q!{%/2EO1S2~O1S30O2S31O2S32!st$l!x6g!s%%A!s%:!sA>AQ2a!x[9!s$aS33!#@n$2S34!u^%!s6$Q2mQ1W!ui$\O1S35O2S36O2S37!v+'U!sG';O1S38O2g00OHS39O2S3:Q2Y!}++PjS3;Q1WQ38O2Q2<O3S3<!sm&2mQ2jg00RhS3=O2!t[+>!t2%!s6$g00TIO2Q!tO%?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO!wu%{Q3Eg04jfS3Fp,1gQ2x!yl%feO2!s3,dO2fag00`WS3GfKO6f0!sb%Q2YQ32Q3DQ!sf3i!sf/hO2feQ3GfO!sa$!sX%2YQ34Q3C!sa4m!sa/lO2fiQ3GfS!sa%!sX$2YQ37Q3B!sa4q!sa/pO2fmQ3GfW!sa%!sX$2YQ3:Q3A!sa4u!sa/tO2fqQ3Gf[!sa%!sX$2YQ3<Q3@!sa4y!sa/xO2fuQ3Gf_!sa%!sX$2YQ3>Q3?!sa4}!sa/|O2fyQ3Gfc!sa%>Q3?g04lP!y=-2;n!~P,g02=!#Ov:3HO3!y\&I!xZ$!~[+IO2!~U$I!~3-4Q2_O1S3JO1S3KO2S3LO2O2S3M!tJ%g02Nm!#3q,2g02PJ!s7,Q3HO3g02Qd!sK/O3S3N!{p'I!~yB!}q:2S3Og02_!u^<PO2S3QO2S3RO2S3S!{A%3IQ3S!w53p+01C!w8-p+01BO2f~Q3Gfh!w;%!s^$2YQ3MQ3R!sg7G!sg2FO2!s~$Q3Gfl!sj%!sa$2YQ3NQ3Q!sj7K!sj2J!sj%GQ3Gfp!sj%!sa$2YQ3OQ3P!sj7O!sj2N!sj%KQ3Gft!sj%OQ3Pp,5Hlawsg00bCQ1y!#OgA!#Nj&6clientO8Q2Yg00ce!sa83envO5S3T!sL%eJ!sL@U!sL%fk!tR@O5S3V!sP%hR!ss:4S3W!sI%j4!uJKO7S3X!s[%k[!s[CO6S3Y!sS%m=!uK@Z!sL%n^!sL<!tO+6S3[!sT$10G!sQ&!sK$!sE&3S3\!sE%1o!sE9]!sE%3X!sE9^!sE%5@!sE9_!sE%6i!vMB!xi'6S3`g018Q!uPD!sZ,7S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3m!{O7T!{O2S!{O%PQ3Gfy!{O%TQ3m!|;$UQ3l!sj7X!sj2W!sj%TQ3Gf}!sj%!sa$2YQ3VQ3k!sj7\!sj2[!sj%XQ3Gp+01B!sm%!sd$2YQ3WQ3j!sm7`!sm2_!sm%\!sm&F!sm%!sd$2YQ3XQ3i!sm7d!sm2c!sm%`!sm&J!sm%!sd$2YQ3YQ3h!sm7h!sm2g!sm%d!sm&N!sm%!sd$2YQ3ZQ3g!sm7l!sm2k!sm%h!sm&R!sm%!sd$2YQ3[Q3f!sm620!sm2o!sm%l!sm&V!sm%!sd$2YQ3\Q3e!sm74!sm123!sm$20!sm&Z!sm%!sd$2YQ3]Q3d!sm78!sm27!sm%4!sm&^!sm%!sd$2YQ3^Q3c!sm7<!sm2;!sm%8!sm&b!sm%!sd$2YQ3_Q3b!sm7@!sm2?!sm%<!sm&f!sm%!sd$2YQ3`Q3a!sm7D!sm2C!sm%@!sm&j!sm%`Q3a!s|$Q!#ai\p+02Jp,1c!t5$p+02BQ1}p+02Gp+02F!#as3Q2Y!s{'!s[%D!s`$!s[&H!s`$O2S3n!s^17Q!#AU%?!s;$!#g1&1=a!#?h$oQ2YQ2XQ21!u;%!#b=$3pQ3pg003OS3q!#OM$?dS3r!#Tm$!#Nf'!#`c'Ef0O3O1S3sQ2\!s;0S3tO4S3!#O8'p+02LO2O3i212pnpB0121Q3nO3!#7#$B]S3vQ22!vY/1cO1!sf/KO2S3w!sX$Q3vQ2f!v|1!sU%g!sU/O3Q!#Qh&Q3wO2Q!#QU&!t53O2S3xQ1GQ3pQ3nO2!s$/!yG7I!yG2H!yG%E!yG&oO6f0!w}1F!sF%!w}%J!sj'!wz5!w`+!wR$Q!wM$Q!vf1OO2S3yO3!vc&!sy%K!s~$O2S3z!v@,!vm@NO2S3{!vmLN!vm2{!vm%!vU,z!vU2!uCIPO2!u@2L!xZ+|!u@?3y!u1LO!u12y!u13|!x^CM!x^2L!x^%I!x^%23!#3#$!udESO2S3}!ug2O!wT+~!x%JRO2S40!uvLR!uv140!uv3~!x#3!u;@T!wy4P!w+&S41!wy@}!u%LS!wy2}!u%241!wwAQ!ww2P!ww%M!ww&7!ww$!u\@VO2S4!u_3R!t&&!u\?42!u\LV!w_22!u\2!tC%S!x2'!|j1!y;CWO2S43!tZLW!tZ23!tZ8!wc+!wB>U!wB2T!wB%Q!wB&;!|;%!u5CYO!vfMZ!u21!sl-ZO!vr9W!wE'!vp2!t7B[!t7<[!t7:X!vz'!vM<Y!vM2X!vM%U!vM&?!vM+!tjB]!tj<^!tj:[!v@+!sG$1W!#jC$NXQ1Uf0Q1]O2S44g005@S45Q1EQ1!yk$6!#Yo$f0Q1WO3S47eQ47g01PZS48!tP8aO2O2S49!tS6^!u2&S4:O2S4;O2S4<O2Q2lQ1FQ49O1S4=Q1UQ1FQ3xO1S4>!s?$;O1S4?O2S4@O2S4Ag01QaS4BQ2eQ1E!tT$FQ2lg01RFS4CQ49Q4=Q!u=%4=O2Q4<Q4@g01RhS4DQ2e!s%&1E!s%%g01SNS4EQ1F!s%'Ug01SnS4FQ3xQ4>!ss'>O2S4GQ4;Q4?!s:'?O2OBO<f2O4Q4AQ!v5:b!v5%HQ2w!uh,HO1S4I!uh&2vO1S4JQ1LO2S4KO2S4LQ!u[4Q4CQ4HQ4I!tM'IO2Q2wQ4KQ!uQ7Q!uL1Q4FQ2vQ4J!sd'JO2Q2MQ1L!s7&1LO2OBS4MO<p+01mO4Q4L!uJ$!#fN'UQ2qg01Zeg01\BO1O2S4Np,3crAO2!s-$!u7$OQ2rQ2tQ2Np,3lvAO2S4P!s1$!sE$Q!}?%4O!s}'rQ1F!sP&!sy$R!s6'L!s6%SO2S4Tg01WVS4UQ4OQ4Q!s+$Sg01X?S4V!s4$OQ45p-0Q4!$4R$!s1%Q4OO3eO3!vm:PQ4R!v\LNQ1r!vK'rO2S4W!u+%!u5-!sE'!uF0XOB!uE%!uN-!sO1!u_&YO<O6p,3HbZO4S4ZQ4T!yk&!#FQ%fQ2hO2S4[p,5fk_ofg01TQS4\!sf%]g01V4S4^!y~&!ys$4[O1S4_!t9$!s[%Q!sV$1S4`O2S4a!sK$^!sh%b!vF:]Q4a!vFK4[Q4_!y|'_O2!tE0Q4`!sA'!tL$cOBQ4^!tQ'!v4+!t_&O<p,4HfkEO4S4dQ4b!zN'!#m2$<!z:'Q2l!s1%!zC'O2S4eQ2r!wM%!z:,f!z:&e!}>%!w}+!wN1gO2S4hQ4UQ4eQ4f!s+$gQ4V!s/$e!y}'e!y},eQ4e!y}=!y<6X!y#6!xl,NO4S4iQ4h!ue'r!x^-XeS4jO1!x;12S4k!v4-5cr!sA$j!sA%l!}z,4N!sD2!s5,!sn&m!}t-5lv!sn/n!s8,!sS&oO2S4pO2S4qO!#u^'!z#-j!z#%r!x\&s!wC$!t]$4m!~]1!t9/1S4tO2S4u!s@0!zs&vO2S4wO2S4xO2S4yO2S4z!wr$kQ4qQ4sQ4y!wM:!td-Q4!~%'4r!za7cO<!sz$lQ4p!s+$x!xn$l!s%$!xn%l!xn,lQ4l!xn&UQ4mQ4o!s+$w!sZ$m!s%$!sZ%m!sZ,mQ4m!#4I>nQ4u!#4IQW!ve0Q4t!uY'tO2OB!vh0Q4v!sC'vO2O<O6O6O6p,4HresO4S4{Q4zg01^iS4|!zb+!yu$!|;2}Q4|!wk4~!sQ&!wt$50!sI%!#4'/5!st'!y0$52Q4|!~a%!t2'!#4B&53!sA$[O1S54!sZ'_O2S55Q4|!#<]4l!~\$56!sq/56O1O2!tw0!y~%57!sx'tO2S58!tw0!sI&9!sI'rO2S5:Q4|!#=G$5;!s?'JO2S5<!t\&19p+02jO2S5=!tR0=!tR+!~d&!vl0!#8z$5>!sl0mO2S5?!sl0?!sl&!#A]$5@!tR'>O2S5A!sd&!#BV&31p+030!v0%B!sn0BO1O2g01_NS5CQ1LQ30O2S5D!#v&&LO2S5E!sW&30O2!s?&31O2!$M;%5F!s/'G!t#'!s\$Hg01`6S5Ig01`RS5J!t,%f1O3pB0000i222HapB0122S5KQ5HQ5I!t9'!u}$L!t$%pB1!sI$Mg01a6S5NfG!#~c%lQ2<fG!s0'!s;$S5O!s4';fI!s9$!ty'!$Q#%!u_%1KQ1=O1S5PO2Q!uY+!s4$!$4R%^Q1L!s7$S5Q!ud,R!sl'!t|$!uL%5P!uL,!uF%!uC0!se,!u@%!tP&3KO2S5S!tK,3K!v~,L!t@,T!s/'U!tC03K!tC3S5V!vc1!wN$W!vc1XQ5N!$-n&7O1S5YO2S5Z!x%'a!vk+5Y!vv,;Q1a!s7$S5[O2S5\!vo/S5]f2Q45g01agS5^g01bM!xv'!v{$eS5_O1S5`Q5Tf5Q5_O1Q5Rf9!s0$S5aQ5F!#5-+2Hg01bnS5bg01cZS5cg01dFS5d!#Hx$doS5!#5~$OO2S5fQ!s?$Q!s:&MO2S5g!s4'!uw$h!$84$1eXS5iO2Q20Q5bO1O3Q11!s0$g01fdS5j!sm$!s+3g01gBS5kQ1EO1f3g01g`S5lQ1Ef3O2S5mO4f3Q!sF&!s2%!sc%!sX'Q!sS%!}3$nO4O4f1!sU,g01h>S5o!$Fp%1h\S5pg01i@S5q!s;'ikS5rg01jJS5sQ5sg01jjS5tg01kJS5uQ!sQ&Q5rQ!sG$Q!sB%nS5v!u8%lYS5w!s1%m<S5x!w1$!x=$yg01m_S5z!s9$KQ2oO1S5{O2S5|!vT$nBS5}g01niS5~!uO$!sd%5O2S60Q!s_%3!s4$!$?L%1oLS62O7Q1vQ5sO1Q5p!tp7Q!u/9Q!u&$Q!t}$Q!t/,8O2S63O3Q5}Q!t{+!$&+=!s%D2p!$&K5!s$:S64O2S65O4Q!uOe!uF%3O2S66!uD$y!s}m2<O2S67g020NS68!wr'iO2!t22g0215S69!t7U67!u'$!we11]O2O3S6:!t5'!siA:Q68g021YS6;!u3,1LO2S6<Q1>O3!sn&O7O8!s$%g022<!sz,tO2S6=g022^f0!#4+%23PS6>g0240S6?O2Q1DQ!s6%Pf0f2O2Q6?O3dg025<!vK%f!zp$S6@i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#b&$8Q!#5,+lQ1Uf1Q5{O2Q2mf0!|C$!#Na&f1!#:p$64!s8%33f3!#8[&f5!#G{'2<Q1Uf4!#ZM$6A!sH%6AQ5Q!#;+2!s+2126!s+$7!s+$8f0Q1ap,2lofQp+01np+027p+02?p+02GO7i297__arith!uj$9i2:8__sat104!s8$:i2;!s8'1!s8$;i2<7!s8$99!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>!sN'?!sq'0!s8$?!sw'@!s>'2!s8$@i2A!s8'3!s8$A!t['B6cstr1!sN%Bi2C!s6%!ti%Ci2D!s6%!t-%Di2E5cstr!tw%Ei2F!s5$!td%Fi2G!s5$!u+%Gi2H!s5$6!s5$Hi2I!s5$5!s5$Ii2J!s5$!v5%Ji2K!s5$!tm%Ki2L!s5$!tf%Li2M!s5$!te%Mi2N!s5$!td%Ni2O4cstr!s4$Oi2P5Hres!sC%Pi2Q4HbN!s4%Qi2R5HfkE!s5%Ri2S4HbZ!s4%Si2T3LV!s3%Ti2U4Hbd!s4%Ui2V7heq_us!{B%V!yq,4!z;$ZQ44!yg&!#R:$!{#$VQ1>!$`N%44!zv$44O3ftp!#uJ%Zp+02YQ4:!$`s'f1!ze&BO2S6C!#uS+fCO8g01GfS6DQ1y!s_$!$D=$!t4%6CO2O4g03OIS6E!tL31Uf2!t#&F!#cQ$EQ!sn+[!t/%0O4i2W1z!}:$Wf0Q6Ff1O6!sN,Z!t>%6FO4fz!u9'\!sh$!#c1%`p+02_O2!tD,3!#5<$2!u?-E!u?$I@S6G!tO'O2g04nCQ!$R\&!v|']!$EJ&6Hg01J\S6I!~X%Q1ag02`kS6JO2S6KQ!$Rm$lQ2]Q1a!#f,$S6L!$R&%6M!$R&2g03QZ!$$+'!$Lj=p,1gO6S6NO3S6OO3p,4HAloQ2lQ6K!tl&p,5Hheap!v1'_p+02^!v1&!s8$bO2S6P!v4,6!v45HO8!uu,6H!u0'Q!$T436PO3O3!sR&6Q!$T-&2O1S6Rf1Q2HQ22Q!$#y=Q3r!s2+p+02eQ1MO4S6SO3O1S6TQ1UQ6T!$$>-Q!sB$2O4!t'UfQ1IO4S6U!t'%V!t'$V!t'1U!t'%g0509S6WQ3p!t3$p!t6+Q3sQ1UQ3sQ3tO2O4!#sx$S6XQ2zO4S6YO3O3S6ZO3!#mU6gO!#mU0fO2S6[!wb$!#mX%MO6S6!#Hl%f0Q1DQ6RQ23!udUc!vi&]!ud%^!ud$^!ud1]!vi[d!vi&_!t'%`!t'$`!t'1_!t'&!v1'a!$Y+$!uEZd!uE&b!t@%c!t@$c!t@1b!uE[e!uE&d!t'%e!t'$e!t'1d!uE2fO3Q6E!uE&6R!{_%p-0f0Q5Ig03OeS6gi2X1ln10112X0002!s%$!s#$i2Y1e!yS$YS6hg03PBS6iQ6Zf0O6Q6gg03P^S6jQ6\f0O2i2Z2H!#8O$Zi2[1!}K%[f0O!#@R$[!}8$RQ2lQ!$_g'1O3S6k!#4e'l!}^+!s@%m!wT'HQ22f3f2O3S6n!v[Uk!w`&o!v[%p!v[$p!v[1o!w`[l!w`&q!t'%r!t'$r!t'1q!w`0!y|,!uN$4f!wt$s!tIX!uN$t!tI%u!tI$u!tI1t!uN[m!uN&v!t'%w!t'$w!t'1v!uN2g03Q=S6xQ6R!s%&!z2$Q6Rf0f5f0i2\1p!z'212\12X!y~'y!v3&5f4O3S6z!u-X!v3${!u-%|!u-$|!u-1{!v3[n!v3&}!t'%~!t'$~!t'1}!v30!|;$!x]$f!t>:!s~$O1Q1U!s73I!ts6Q1aQ6KO4S70Q!#8L'6XQ6NO4O3S71!yv$!wI%!}#%!wI%22f0f7f1!wD?72!wD&6f5O3S73!v?XMO4S7!$v>$75Q1UQ75!v?0!sB$!wDXo!wD%76!t'%7!t'$7!t'16!wD11!wD%22f6!w>MMO2O4!}\%22f7!s_7o!s_3o!s_-!#;\$22f8!sa630!sa2!s7%!sa&g03S8S78!y>931!sb31!sb+Q2!#QD$Rf9!y~<33!sf33!y~,!yQ%S79Q!#7/-;!#>e736O2S7:!s905O2p+032!#>e%\O6i2]4HHB'pB112]i2^6Hpo_lo!s6$^!#PG&012\!u0&8!u0=2!u032!u03f0Q79Q78!#6X'!sm74!sm34!sm1!#:@1!siM!x-&!#:j%Q6!$S,637O2S7;Q7:!wA$!vG&]O!#S>$]!v5'012X!tSC!x79!tS2!#Ft'!v,<5!sm35!vt3!#Ga/!#GY<p+038!ss38!ss1S7<!yc99!#EJ038O2S7=!t]$!vB&_O6S7>!#EJIp!z^$!tZ26!tZ3?!#CsC!wx%!sn27!sn3@!#BD/hQ6iQ7<!#AY%Q6jQ7>f0O!#TH$Z!#AI96lQ!#@z'!#@n:p+03>!t[3>!wt4!sk&s!sk=?!sk3?!sk4!#=W+yQ!#<q:p+03@!sq3@!sq1!#;B/!vL%A!#:9+72Q7!w@>A!t'3A!t'+S7B!t-%!#8+-7B!#7X?3B!sv3B!sv+!#7XBC!sa3C!sa-Q!#7S;D!s]3D!v=,!#7S,!v7%C!}dFF!sw3F!x%3S7D!#H//2O3S7E!~n'!}16HO2S7F!s90G!#7n$D!}1&nO6i2_6Hpi!#7`&_!#4]'!#7f4!uC%Gf0Q7C!#72%71!x_$!uTDG!uT3G!x_-H!#4='!#5n@H!sk3H!wq-!u~>IO2Q7Fp+03!$S;%2o!#7=%!ud+012XQ!v~1Q7H!s|+p+02\!#W;&!%+=6!t\$!w#&!#6X,2d!#6X@!#AG=3J!#BL%I!#AG$JQ1UQ7J!#AG0I!#BLY3KQ!#BL$K!t'%L!t'$L!t'1K!#Q%07M!#8/8L!#8/1KO2S7N!v/$!w4%32O6S7O!#VSd3H!v1&P!u+%Q!u+$Q!u+1P!v1[I!v1&R!t'%S!t'$S!t'1R!v12T!#VS^3I!uE&!#[X$7V!t@$!#[X07U!uE[J!uE&W!t'%X!t'$X!t'1W!uE2Y!#;55M!#;5-O!#;5C2!${,&!%6a'1O3S7Z!#n%%kQ!%5w$S7[!|1+!sH%\!#;jA!ub?P!vg&!#\[$7^!ub$!#\[07!#\[Z3Q!vg&!#\[$7`!t'$!#\[07_!#UZ8!#UNU3Q!uB&a!t=%b!t=$b!t=1a!uB[R!uB&c!t'%d!t'$d!t'1c!uB3!#>pF!tCB!uH$e!tC%f!tC$f!tC1e!uH[S!uH&g!t'%h!t'$h!t'1g!#TcT3S!#9b2SO!#B$8!#@{@!u1B!v6$i!u1%j!u1$j!u11i!v6[T!v6&k!t'%l!t'$l!t'1k!#SUN!v0:!#SUD3T!s_3TO!#SUJU!sa3U!tB/!#B{;V!s]3VO!#SPOX!sf3X!#Bj4mQ!#4q-!#SP9[O2S7n!s90Z!#B`$W!#;b%AO6i2`4Hr'!#SP$`i2a5Hpo_r!s5$a!#SOPW!u/3W!u/3f0Q7m!#SOBY!sm3Y!sm1!#877!soM!wO$S7oO!$$1&!#BP'oO3!#8o%Q7\!vo7\O2S7pQ7n!w\$!vb&B!#CT%`!vQ'!#Sk$!toG!xX9!to&q!to5q!to,!#D<+!ve;Z!t'3Z!wT3!#DUIp+03]!ss3]!ss1S7r!zB9^!#B~1]O2S7s!t]$!v^&DO6S7t!#T/M[!tZ3[!tZ3u!#T/G\!sn3\!sn3v!#?x5r!#?x-t!#?xC7[Q!#?CCp+03c!t[3c!wt4!#T/Dd!sk3dO!#9,8!#T/De!sq3e!sq1!u|$!#SzMf!sv3f!sv+S7w!#Sz5w!#7}@g!sv3g!sv+!#7}Bh!sa3h!sa-!#7}<i!s]3i!v0,22Q!#Sm'!}J?k!sj3k!wg3S7x!#FD52!~j'7E!~_'!|z6mO2S7y!s90l!#8>$i!|z&SO6i2b5Hpi!#80%b!#4i'!#86+!#Sj<!uQ?l!uQ3l!xO-z!#3x'!#5mFm!sq3m!sq-{!#5m4{!#5m+!v46nO2Q7yp+03j!u|&T!#7X%!us+!#T-$!w?6Q7z!t=5z!t=+p+03BQ2V!#TA9m!wH&O3O1!t&$!$,,'!$/d%!uY-!#m4&S7|!$/j,!sG1O2O2i2c2j!%Zz$c!wS=!#n;23!#rS&S7}!#BQ'!taCo!sZ+~!ta9oO1O2S80O!$>;$c!s~$Q2VQ6YO1S81O!s}'7|!$Mq'6K!uJ3S82O2!$zB$!tY;4!#o-&!tV840!sm%3!tV+!v6;4!#p/2!s7%IO2S84!v6K4!#m5&S85!t^92!t^%6!v6181O2g050US87!t-EMO2S88!t-%!sp,S8!#Df<!s^$85!u=&S8:O3!sO$qQ2!v}$!s];!#l^24!#qo&S8;!ss+<!ss%!t|64!wa@4!v%%=!u7'f1!&#E&i2d1x!}7$dS8>!v9%nS8?!v9@3!t;@3!t;%@!w>+!u,'!uzD!#q/24!#qr&S8A!y--!tb85!tb@5!}m%!ut3!uo%f0O3i2e5lemm!#Dg$eg051_S8BQ22Q89Q8:O3f1O2Q8>f0Q70g052A!ub$!s3%43S8CO3!|x+88!#4j,0O3S8D!tc&\!s<0!yN2!$@a$!${4%p+01H!${7$8FeQ8F!$w{948O2O2S8G!${2445!vc%!sF$HO2S8I!tU%1FQ8GO1S8JQ1UQ!${#$8HO1S8KO2S8LO2S8M!$g388GQ8!$w_&8JO2Q8IQ8L!$gDJ!$zf%GQ8HQ8K!sm'K!$z[$p+01JO4Q8M!ua;9!uA%N!$z^-8NO1S8OQ4!u1$P!u+:NQ8O!t='OO!$zK'!$yX$3DO4Q8PQ!$u=%!$r<$!$o[${Q4zQ!$hE,4}Q4~Q50Q51Q!$gP,53Q54Q!$g,84C!u+%Q!$c{-8QO1O2Q57Q58Q59Q5:Q5;Q!$f804AO2S8R!s]0R!$f82!$e}04DO2S8S!sY0S!t8%@Q!$ej34Hp+04G!tm%T!s[0T!s[%CQ1LQ2bO2S8U!$aZ+2bO!$c#'c!$aZ'8V!s/'W!$aZ/2b!$aZ38X!$aZ/2cO2S8Y!}J-2S8ZQ5DQ5GQ5KQ5MQ5Np+01a!$eI,!s6$O2Q!$eA,p+01c!$eD7SQ5UQ5VQ5XQ5ZQ5]g04;iS8[!$b1'8\g00@MS8]!}4%Q5YQ2<O3O!%qH$EQ1aQ1UQ1JQ5Yg04<JS8^!sc'O2Q5[!%9Z$!uv%_g04<gS8`!sH%Q45Q5^g04=NO2S8a!vY&5YO2eO3S8bQ2YQ5\Q2ZQ5[!sx&S8cQ6ig04>4S8d!tu,eeS8fQ8eQ8[p!%NZ$8O2Q!u++38!%ae$8gO1S8h!#3P+i!u4&38Q8^!s7%!vF%!vU&!s5%S8i!u>,Q8`!s@'Q!u'+38O2eS8j!#=6%!w?$8i!x}%8!sz+6iQ8dp+01j!s}&keQ8kf0!y'$Hf9f0f1O2i2f1!#6n$fS8l!y$$W!xl$fS8mf:!$eo$8nQ5Tf3!s`&?!s`%!s['o!s[$L!s['pf@!s[&qQ5Ff6!s[&D!s[1rQ5HQ!z+$!s5$sfE!s[&tQ8V!#4k+1E!$e{&!$ey&!$en0lQ1Ef4O2S8uf2!$eR,1Q5mO4S8vQ!$e$%!$_19g04FJS8w!$bu\g04@<S8xQ!$d?+!&;F%2S8yQ6<O3!$c2%!sC%A!sC+zO!$^aF!t6%8z!sf'6O2!sv%60!sf&S8{O7S8|!$al'8|O8Q6=Q6@pB212!$V}$!$W:$5!wF$6!s+$7!s+$8i2g4__x!$KG$g!wA0!#=x&f0Q1Jf1!$l5%f!$]B+2f3O2f0O2S8}!#<f'!$UG$Jf2!sV'3!sV+3f4O2f!ut$~!~|-!$]&1!s+$gf0Q6J!~P$I!#=7,`O1f]O!$Yf$!$ZP$:!s+$Ai2h2z!$]8$!s+%!us%;!s8-<!s+$!$\W$h!#@M6!#b{&!#Hp74V!#>Z$ei2i2H!tP%ii2j2H!vy%ji2k2H!w3%ki2l2H!#X\$li2m2H!$[+$m!s+$Z!s+$=!t\-!th%?!u$-!u4%!$]i%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$[i2n3Hd!u=%ni2o2_!$JY$o!s+$nf1f0O2n2111!$K^$12!s/&i2p3Hd'!s_$p!#Mr6l!w<?3l!#Dc%+03C!#Pm<np!#UJ$!#PmFo!#E{/!#Nq,!#PQ;oO1Q7~!#M'>84!st&3!#LW4!sI,!ym80!uW%!#O\A1!#H$?1!#H$-!#IQ<!$?~2!s7%!#Yi$!uQ=;!uQ&@!uQ6!sU6A!sU&=!sU3!sG,!u~84!u~H!$8o&!u~96!u~0!tF'!#PrA!$;F&S90!s|98!s|/S91!#U2%!#Mb+6YO3S9!t-;:!u%@:!#M'>S93O2Q!#OoA9!t-@9!v1522Q!t{<;!ss@;O!#O$A!s@$eQ!#Nr$!vH&f1O2Q93f0Q70Q8C!{w+90Q!#NP&!#NB/!w5&!#NB/M!#NB$94eQ94!#K_:=O2O2S95!#NB5:p!#L#'96O2S97O!#L%&95O1S98!#NB+96O1S99O2S9:O2S9;!#L<895Q98!#L<%98O2Q97Q9:!#NBS96Q99!sm'9!#NB+OO4Q9;!ua;>!uA%<!#NB-9<O1S9=!#NB$9>!u+:<Q9!%L?&9=O!#NB2IO4Q9>!#NBzH!u+%!%4//9!%4/$!#NB@FO2S9@!s]0@O!#NB@!~/$!%5l-Q9AO!#NB;Mp+04!%Cn$9!%5-/9B!s[$8UQ8WQ8XQ!#M$7f!#M$1f!#M$4h!#M$GQ8\Q8_Q8bQ8cQ!#K%-m!#K%%!#Jk,n!#Jk2n!#Jk0!s5%S9C!#Jk3n!sZ$!#J\/9CO2Q2ZQ9C!#J\3o!sn&DeQ9D!#J\$8lQ8mQ!#J3,8oQ8pQ!#Ig,8rQ8sQ!#ICD!#HoCQ!#Hj^Q8yO3S9EQ5}Q!#H='S9FQ8{O7S9G!#GX'9G!#GXN!s+$!#GP:f1!#GH%!#G81f!#G0&!#FxZf!#Fx:!s+$!#Fr[!#x7&!#='8\!#Fr%!sf$i!s+$j!s+$k!s+$l!s+$!#FT~!#FT~12[i2q3Hd!#Hw$qi2r3_H!#Xm$r!s+$q!#FU'0!#FU2!sF$[!s+$o!#F{<!t#$!#Ft&7}!w'%8!y5$7Q!%gp>43O!%gm'S9H!#Fe%o!#m@$2S9IO3!s`&3pf0!#4t%0!#F'$2S9J!sE+!t#45!t#,!#?U4K!#?U'!th=4!sg,Q!t7-!tV-1!t[$O2!tS=6!tS=!#?,03pQ9HQ9IO3p+01MO2Q9Kf0!$5z-Q1`Q6JO4S9Lg0000S9MQ1D!$vi$!$6G/oQ1MO4Q9LO3!t~%Q9LQ2H!sP540Q1IO4S9NQ2zO3O3Q!sy+9N!sf3zO3g004fS9O!sJ'L!sJ26NO3Q45!s4%!$Jt$!sE/9JO3eO2i2s5Hliv!|z%s!vU'!#I<%Q1aQ2|O4S9P!vf/2!vf$,6FRESHA!u2'p+03l!&^<&p,2StQ1Cg00UiS9QQ1yg00XdS9Rp,5nstepg00ZAS9S!sQ&!&^t&55jS9Tg00_>S9U!sC$O!%~8%!&\9/gops!t[$Q1MO7f1!tH3Q!tC$Q!t>,Q!t9&g057FS9V!&@G$1EO2S9Wg057eQ!t>CO5S9Xf1Q9W!t4,!sn+p-0f2!tD<Q21Q2y!t=&Yg00]`S9Z!t@Dp,5gfuelg059CS9[!sM3g02S[!s5,f0O3S9\g05:_S9]!s{51gp!#Eo'f9f6O8O5O7f2Q3Gf1O:Q6gi2t2rii2u2isn200112t00021012u1012Wi2v2c!#:@$vi2w2s!s2%w!s+$tf0O:i2x2c!#Zz$xi2y2s!s2%yi2z4outb!s4$z!sP%{2c!}0%{i2|2s!s2%|i2}3in!sO%}p+03VQ6WQ19!zS$9Q1VQ18!$yP$~1!sL%~S9^!#4W$4S9_Q78Q2e!#Bw'3nO2!s6$!#fO$Ff!#ym%3i301npB0130p!$B2$GQ1EQ9_O2g05<@S9`!tD&!t++!$/J$1Eg039MS9a!sV'!sv$eg05<_S9b!sS%1!|4/!~j$!|48!yL=9WQ!z0\9YQ!yxNQ!ys5Q9\Q!y[=7p+046!w],!v?$45O4!yl7!y`01!y`'!yZ%!yT3!yN%!yH%!y@%S9c!xr2!wT%mO4S9d!xZ3m!xZ7M!#8-$!xU%R!xU'dO2Q!xP2m!xP,Q!xK&dO2!sg$eQ!xF%mO1g05>Ip+03kQ2Gp,2jzp!#L7$g02SAS9e!&{b%!s/K:!s%$z!%7,$41Q2GQ2HQ2Ig05?oS9ff5O!$=s$IQ9ff4!s3/3!s3/2!s3/1!s3+2JQ2Sf0O!&e#,S9gO3S9hO3S9iO3S9jO3S9kO3S9lO4i312zr!vP$1O2i322zo!s4$2O2i332zf!s4$3O2i342za!s4$4O2i353zst!s5$5O2i362zm!s4$6O2Q!v5b2Q2GQ9l!%3}$!%Za$!t`%!tZ'!tT'!tM'!tG%!|lB!}`$!|o~!|o\6!|^$!|o34O4!s933O4!}$]p+03XO:f0!w^]4!w^S!t6Z5!{}+Q9ff6O1Q9kO3!tEK!xuE42!xu~!xu\!#=C$!xb38!xu57!xuc\!xuJ!w\17!w\08!w\L!t4Q8!t409!#5=-5O1Q9jO3!tCE!xqF6!xq~!xq\>p+04=!x^3<!xq5;!xqc`!xqA!wZ1:!wZ0;!wZ/7!wZF!t2H;!t20<!t2/8!#;Y29i!#LT$!tA;!xmF:!xm~!xm\Bp+04A!xZ3@!xm5?!xmcd!xm8!wX1=!wX0>!wK/:!s3/6!wX@!t0?>!t00?!s{/!y{4!s3+3O1Q9h!t=&!t?4!xiF>!xi~!xi\Fp+04E!xV3D!xi5C!xich!xi/!wV1@!wV0A!w</=!s3/!#7<4!wV6!t-6A!t-0B!sl/!yuA!s3+2O1Q9g!t;+!t=+!xeFB!xe~!xe\Jp+04I!xR3H!xe5G!xecl!xe%!wT-C!wT0D!w,/@!s3/!#72A!wT0Q1@Q1EQ11Q2I!#kO$!s-$2Y!'6U%3f2g05ALS9mQ2If1f0!s\$!sF+4f3f2!'7''4!%]f%Fg05AiS9nf2O1O1O2f1O4O2S9o!$<=%9p!t10f1!si+3!%_o%FQ9nf!%p5$2f0O!'>B+4f3Q!t[%2!%k,%9q!s|'rQ9q!t#,5f4f3!t#+5!%iX%!t#$3!t#&2O4O!#kE%g05CJ!t[%f0O4S9sf1!wv$!#fB&!s-%0i373cs!#4l$7i383cs1!s3$8i391A!s1$9i3:1!#Mt$:S9t!w':9ppB1137!s+$8!s+$9!s+$:S9uf0!#3g$!xa/F!x:/!}D$!'6C'3S9v!v5%!}YL!sb,O!$b<$!#QD&2!#QD-O3S9wf1O5!vv+!tf+9v!v{'!s9%1UQ2G!w#%Q9v!w$%Q9w!x&$!sc/F!uK0G!tg/C!uK3x!t1/F!t11x!t1'!um1!#:5A!um<3!um1O!#EkFH!#4R~!#4RZPp+04O!#4?2N!#4R4M!#4Ra42!#4R$!wf'H!xG0I!wA/E!wA2!xD-I!xD0!sX+J!se/F!se2!xg8!#:>A!xg<6!xg5tQ!}8'K!tl9L!t,/H!tl7S9y!sH,!#7SA!ti/S9z!tl08!#[b0{!}B4KQ9yQ9z!vq/!u'$9y!|7'z!vN'{!}B4L!uU9M!tq/I!uU9|!xL2!s3'!#?m4!uU1}!tx/!tN$9|!tx'}!tx&!uw/9!we0!}LGN!}L~!}L\Vp+04U!}93T!}L5S!}Lc8!}L1N!xQ9O!wm/K!|n8!sE+!#7J4!s3'?!xN3!xK/OQ!&TE%!tK4P!sj/L!tK8!sX2H!sX/!|]5!tQ0!yZ5<!yZ2!$8[-i!$8[%~eQ9~g04\;S:0!#hs&!'Pb7hO1S:1!&1;':2O2S:3!u`,2RO1S:4O2S:5O3S:!#i+&!sJ+38O2S:7O3S:8Q4BQ!#wz%D!$-@$1Ef!$#6$d!s9-Q1Eg05DlS:9!s<%!#Bj%1i3;1ypB013;!s[%S::Q:3Q:3!$7>%:3O2S:;Q:5Q:7Q4DQ!$-$-!s%&U!tC0!s19U!sS&!s|$g05EJ!te+Em!$-S$0O2S:<O!#`h&:!s+$0S:!#QP$G!t_&2GO2Q:4Q38g05FQS:>!$:|/!$:v%!tS82e!&T2'f0O!$UW&dS:?Q2RQ3!$</&38O2O<OBS:@O<S:!&^::4!$Z5$:B!$=y5!}e%!sF%CO2S:!$?B%1FQ:BO1S:!vT$!$=y$:CO1S:FO2S:GO2S:H!$;s8:BQ:!v]&Q:EO2Q:DQ:G!$=yS:CQ:F!sm'F!$=y+kO4Q:H!ua;Z!uA%I!$=y-:IO1S:J!$=y$:K!u+:IQ:!$gC&:JO!$=y2eO4Q:K!$=yzd!u+%!&OC-Q:LO!$=yDbO2S:M!s]0MO!$=y@eO2S:N!sY0NO!$=y;ip+04h!tm%O!s[0OO!$=yC2B!$=y02B!$=y32D!$=yH!&F:$6!$^,$:PQ5FQ5a!$;n%!$^&3l!%HF$2S:Q!$;o+!&@|M!#5@$RO3S:Sg048AS:T!sJ&!sP22FO2O3S:UQ63O3S:V!$]4&!$;]?Q!#5\&!$[l$!t=%W!#9<$f0!s{$S:X!#6=%YO3!$;9$f0Q1aO1S:!$9&$!$:l-!t8%!$90$!$9B/S:[!s/$!$9E~!$9EWO!v/%VQ:6Q78!w;$!#5G$!#<C&R!$vl%!#=N'9x!#YM&2Wf2Q:!%FG%!sV'QQ:3!sW,JO1Q9v!#;J3k!#;J$:\eQ:\Q!#;E8!&Xg$:]O2S:^Q1U!tg$FQ2SO1S:_O2S:`O3S:a!#;3&!sJ%7!se$iO1S:!}J$c!&\@$1!#;8B::Q:^Q:^!#4$&^O2S:dQ:`Q:c!#:c_:=!#;P%:@Q:_Q:bQ!#9vM:?Q2SQ:b!td'bO2O<S:eOBO<!#6x:[!#3'$f!#9[5Xp+04W!sF%gO2S:h!#7B+fO1S:i!#9[,gO1S:jO2S:kO2S:l!#7U9fQ:i!tm'iO2Q:hQ:k!#9[TgQ:j!sm'j!#9[+mO4Q:l!ua;\!uA%m!#9[/mO1S:n!#9[%o!u+:mQ:n!t='n!#9[3gO4Q:o!#9[zf!u+%p!#7l/p!#9[EdO2S:q!s]0q!#9[A!xT$r!sY0r!#9[<kp+04j!tm%s!s[0s!#9[ED!#9[1D!#9[4F!#9[MQ!#9TA!#9JZ]O2S:tO3S:uQ!#9E':V!sE'bO2S:!#4`$!#97T!t&$w!~U$Y!}d%!#9&%Q!#8{N!s+$!#8x~!#8xaa!#8x&`!up$!#8H&T!#8x'!#Ls$A!#Ls0!#9$%3Q:^!#9$0SQ:^!s_0@!s_1g03WE!|L%,2AF!#SO&p,5Hnobs!#T;1U!#T;~!#T;Z]p+04\!#T$2[!#T;4Z!#T;b\!t#$!sq$!zX$PQ1QQ1RQ!+3?&Q1U!$Z0$!&F,'!+2E%p+04Qp!#`]+1bQ!+1E1p+04XO1O2p+04Np!$\f'p+04Kp!#nk'p+04HQ1fQ1kp+04CQ1nQ1!t,$BQ1sQ1!tu$AQ1up+04Gp!#u2'p+04DOOp!y$$1Tp+04RQ1wp+04TQ1xQ!+-e&Q1PQ9eQ1@Q1@!#~x9!s/p!'J3%Pf<!vi'!'J6$5G6O2S:x!vv/2:!&NQ$:y!vy/f:f9f8!vp'!vs&Q1K!'p-$2S:z!sz+HVO2S:{!sI&35O2S:|f7f6f5f4!vs%!+2\,!#Ab$[!sk%}O2S:~!w4,O!w4%!+33/:}!+33/;0Q1u!#nB'!wA$`!tY+J8O2S;1p+04_Q1wf;!wK-3!#o\+;Q:yQ1{p!x}$!+3&hQ2Y!&QY$f;!&QV$:y!#rb-;Q1aQ25Q!+0:&Q28Q29Q24Q2;Q1I!$\f3!s4-eO1Q!+-s?Q2>Q!+-=1Q2@Q2AQ2BQ!++s0!t^/cQ2DQ2<!++oES;2O4S;!v_1!#GW+!wt&2<O2O1S;!%eG$IQ!s/0!#ce/;5O4S;6Q2Yg03b;S;7!sP$!$T%0!#\E8AQ16O1S;8O!#\J+;9O2S;:!%fh3Q:3Q:^O4Q2!tC$;O3S;<p+04af;!x|$g03cWS;=!#7z%!s=%6G!uW$O2S;>O2!s$1i3<3t6'pB013<O2i3=3t5!s5%=O2i3>3t4!s5%>O2i3?3t3!s5%?O2i3@3a7!s5%@O2i3A3a!sq&AO2i3B3a!sq&BO2i3C3a!sq&CO2i3D3t2!s5%DO2i3E3t1!s5%EO2i3F3t0!s5%FO2i3G2m!s4%GO2i3H3ms!s5%Hp+04?p+04=p+04:Q1P!#6n>n!#6n7Rp!#6s'!#6n9Y!#6n&!}S$!#6s<!#6n+D!~`,C!#6n+B!#6n%!%<\$p!#6s'!~S%T!#6n%S!#6n%U!~I,f0!%^8$!uO;o!uO8Sp!uT+!uO:Z!uO'!#9e$p!uT;!uO,E!uO,D!uO,C!uO&!#9m$p!uT+!uO%U!uO&T!uO&V!uO,Q1Pg03e3Q1y!#9H~!#9HG!#9;1=!#9;$;?!#9;>:zQ:{Q!#8k3!#8P-R!#8P%!#855cQ!#8$$b!#8$?;?!#8$%P!#8$z;?!#8$[i!#8$/h!#8$p!#7G$;6!s+$7Q!#5B$!%pm$2YQ!#5='!s8%!#534!#5+&!#4}&!#4v&!#4o&!#4h&!#4a&!#4Z&!#4S&!#4L&!#4E&!#4>&!#48&S;@!#44$S;Af0O3i3I2ms!s9$Ig05K`!#GU+!vq$!vn:!vOf!#;6@p+03dp,3HA8p+03`p+04^p+01o!xm$!+E9%p,2ni!x:-[!xH0ZO!zh$BfOfKfG!ya$!zLd!#4Y8p!#4=Dp!#F$'p+04Cp!#4$5p+04Up+04Tp!#lF&9!#MG%2j!s+$l!&uN%!+0P+pB012WS;Bp+03L!+;0'+04^!%8K$lO6f[p+04;p+01l!#_3/o!#_3$;CeS;DQ;C!#X|:_O2O2S;E!#[_5!#JT$!sF%FO2S;G!#YF';EO1S;H!#[_+;FO1S;IO2S;JO2S;!#l69;EQ;H!#YY%;HO2Q;GQ;J!#[_S;FQ;!'Na&;I!#[_'21O4S;LQ;K!ud;`!uD%M!#[b-;MO1S;N!#[b$;O!u/:MQ;N!t@'N!#[b3kO4S;PQ;O!#[ez!#Yv$;QO1S;R!#Yy+;QO1O2S;S!#[kAhO2S;TO1S;U!sc-T!sc%V!#[q=kO2S;WO1S;X!s_-W!s_%Y!#[w8op+04n!u#%ZO1S;[!sa-Z!sa%\!#[}AH!#j~$;]!#\$+H!#\$4J!#\$5S;^!#\'J!%M`<n!'3M-S;_!%'XB!''X@0Q5}Q!'2>$8yQ!'2$$!%'>$;`!%'6';`!%'6H!u/'lf0Q2mf1!'%`+f1Q2mf2!s7&!%&n4f0p+02P!#6c$+049O!t3%!#\m~!#\m~!%%-++03Tp+03\!&w]%p!$cf'f4Q!#5U$!~u%!}Zl;RQ!}'8;UQ!|^4;XQ!|9+;[Q!{b>;]Q!z|M!#d%>!zd9!'4@Y68!%S_,;a!{SD68Q!'4$$6<Q13Q3JO!{X,O7S;b!{Z,b!{ZC!u_$!%vu%!$mx$Zf0Q!+>>$!s?,1O2S;cQ2Zf1!sB&!{d/f!$~~&dO!%/<$!{W~!{W~!{W-!{:~!{:~!{:Bp-0Q1!#vO32HQ5bQ5c!'E_0QO2S;d!s:%g05MAS;e!s1&j!s_$LO2S;f!sU'PO2S;gO3!sk&!sR$Q;fQ5f!s:6!sY%NO2S;h!sE+!s<&KQ2!'TA$;i!sX-!$W-+3O3Q!'G,8!%`20!'F=%6!s6ElQ1Ef6O2S;jO4!'F_&!'Gs4!sW+8uO4!sn42!sn&5O2S;k!sl$!t96m!t/%S;l!#;5`7!%`i+3JO2S;m!#3C'n!'BeB!#4Q9;ag04@_S;o!sE7f8O6O7S;p!'G;i!%bt'Y!xZ%q!%c4-2_O2S;rO!'E,f!t@$;rQ5|!t0&!'Iz-AQ1g!tN%s!#>r-!t@gsQ!'Id&!'HEh!#8s$!u-%:1!%Y2$!szc;mQ:TQ!%gk$;qQ6<O3S;t!t$3!yF<!#:DR2~!#:D/!'G@&S;u!s/%!%G1Ri3J4__x!sF$3Ji3K4__x!sN$3Ki3L4__p!$Yh$L!#5N9l!'Es%S;vQ2YQ;cf7O2S;wQ!%Gc$2f6O2f!'FO%1Uf5!'Fz'4!'Fz05!#|o$!'Fz$ZQ2<f8!'?_&f;Q1Jf:!%hb$!&6;+!t7%xQ2Zf7Q31!#H/2!#H;0y!sA8!%I:7pB113J!s+$K!s+$Lf0Q2Z!%HJ/5<!%Yc'c!$Gf$!#KQ&59!#it$zQ1I!'H-&!#FN%!sc/f@p+01!s'$ep+03lp!&#U&E!#S@$!#=u$!#>A~!#>A~!#>A+!wt'!#Xq0!xS$!s91!x1&e!#>s~!#>s~!#>sd!#>h&Q;g!#=e&!']o&;h!s/'i!#=^/!#=\:!#;bD!#;&D!#:Fj;t!#7j$!#:'4!#4cZ!#4[$!#4S$!#4K>;vQ!#47+Q1Jf6!#BP%{!#4B%!~ut;O!%lZ&cO2Q!~c@;!~c'Sp+028!~c~!~c~!~c]Z!~c5Z!~c,p+01kp$1Of1f0O!xq%[!xY$IQ1CQ!,9E%p+04]Q1Op!#a<,!#ov~!#ovV;!#ov%|!#ovaP!#ov<a!#ov%`!#ov@|!#ov%Np!#ovz|!#ov[g!#jT/f!#ov~!#ov%b!#ov3b!#ov~!#ov=!s-$Hf0O5g03j8!#j\+!{@&!$6>$!{@~!{@Z<!{@&}!{@bQ!{@=b!{@&a!{@A}!{@&O!{@|}!{@\h!{@0g!{@~!{@'c!{@4c!{@~!{@F1f0O6!yn$PQ1P!th$A!%P^$!#7m+_!{S&^!{X$!#Ip%Pf0O2S;~f2O!%KN&I!%/b%!sp+@!sl/`!sl&_!sq$O2Q;~f3!sb,!$o5EY!$Ax~!$AxZa!uR%!$Ae1_!$Ax4^!$Ax^f3!$o2$!vv$!#3o~!#3oR?!#3o$<0!#3oaT!#3o<e!#3o%d!#3o?<0!#3o%R!#3oz<0!#3o[k!#3o/j!#3o~!#3o%f!#3o3f!#3o~!#3o=!~b/b!~b&!|C%!~b%5O!'v=%!{=~!{===!{=9@!{=&1!{=bU!{==f!{=&e!{=A1!{=&S!{=|1!{=\l!{=0k!{=~!{='g!{=4g!{=~!{=Kc!{=&b!{B$!#;g'1O2S<2f6O!%Z8F]!#:{~!#:{Zep+04d!#:h2c!#:{4b!#:{_7O:f0!~^~!~^>?!~^9B!~^&3!~^bW!~^=h!~^&g!~^A3!~^&U!~^|3!~^\n!~^0m!~^~!~^'i!~^4i!~^~!~^@!zm~!zm=@!zm9C!zm&4!zmbX!zm=i!zm&h!zmA4!zm&V!zm|4!zm\o!zm0n!zm~!zm'j!zm4j!zm~!zm=!#:K-g!#:K%fp!%'r$!yp&5O2f:!#:HGa!#:H~!#:HZ!%,]$!#:52g!#:H4f!#:H_;O:!#hX$f0!~Y~!~Y8B!~Y9!+Bz$S<5!~YbZ!~Y=k!~Y&j!~YA5!~Y&X!~Y|5!~Y[51!~Y/50!~Y~!~Y'l!~Y4l!~Y~!~Y7!z\~!z\5C!z\9F!z\&6!z\b[!z\=l!z\&kQ1wf<!z\9<Q<6!z\&Y!z\t<!z\&6!z\/<!z\O2!z\01!$lzv<Q1cQ;2!s91:3Q;!|b&!zv+mf<!zv2!s8%!$jQ$<!z{3!z}{!#:P-k!#:P%jp+04i!#:P'9O2f>!#:PGe!#:P~!#:PZm!z{%!#:=1k!#:P4j!#:P_?!#:P-!~i~!~i,E!~i9H!~i&7!~ib]!~i=n!~i&mQ1wf>!~i9>Q<7!~i&[!~it>!~i&7!|v/>!~iO4!~i03!~iw>!~i5>!~i8of>!~i2!s8%!~i%>!~i~!~i&!zl~!zl+F!zl9I!zl&8!zl0;!zlT^!zl=o!zl&nQ1wf?!zl9?Q<8!zl&\!zlt?!zl&8!xy/?!zlO5!zl04!zlw?!zl5?!zl750f?!zl1!s8&!zl%?!zl~!zl$!#:O-o!#:O%np+0!+~J%Q1Pf=O2fB!#:OGi!#:O~!#:OY51!vr$!#:<2o!#:O4n!#:O_C!#:O~!~X/H!~X9K!~X&9!~X0=!~XT`!~X<51!~X%50Q1wfA!~X9AQ<9!~X&^!~XtA!~X&9!|e/A!~XO7!~X06!~XwA!~X5A!~X82fA!~X2!s8%!~X%A!~X}!z[~I!z[9L!z[&:!z[0>f:!z[Ra!z[=2!z[&1Q1wfB!z[9BQ<:!z[&_!z[tB!z[&:!xh/B!z[O8!z[07!z[wB!z[5B!z[83fB!z[2!s8%!z[%B!z[{!#:,,53!#:,$52!xE$!#:,'AO2fF!#:,Gm!#:,~!#:,Z5p+05!#9r253!#:,352!#:,_G!#:,x!~G+K!~G9N!~G&;!~G0@f<!~GRc!~G=4!~G&3Q1wfD!~G9DQ<;!~G&a!~GtD!~G&;!|T/D!~GO:!~G09!~GwD!~G5D!~G85fD!~G2!s8%!~G%D!~Gu!zJuL!zJ9O!zJ&<!zJ0Af=f9!zJPd!zJ=5!zJ&4Q1wfE!zJ9EQ<<!zJ&b!zJt!+Hu$Q<<!xW/E!zJO;!zJ0:!zJwE!zJ5E!zJ86fE!zJ2!s8%!zJ%E!zJs!#9c-7!#9c%6!xE$!#9c'EO2fJ!#9cF5!&r%~!&r%Z59p+058!#9P27!#9c46!#9c_K!#9co!~6+N!~69Q!~6&=!~60Cf?f;!~6Pf!~6=7!~6&6Q1wfG!~69GQ<=!~6&d!~6tG!~6&=!|C/G!~6O=!~60<!~6wG!~65G!~688fG!~62!s8%!~6%G!~6m!z9lO!z99R!z9&>!z90Df@f<!z968!z9<g!z9=8!z9&7Q1wfH!z99HQ<>!z9&e!z9tH!z9&>!xF/H!z9O>!z90=!z9wH!z95H!z989fH!z92!s8%!z9%H!z9k!#9A-;!#9A%:!t<$!#9A'IO2fN!#9AG5!#9A~!#9AZ=p+05<!#9-2;!#9A4:!#9A_O!#9Af!}}+Q!}}9T!}}&?!}}0FfBf>!}}6:!}}<i!}}=:!}}&9Q1wfJ!}}9JQ<!%Zo&g!}}tJ!}}&!%Zo/J!}}O@!}}0?!}}wJ!}}5J!}}8;fJ!}}2!s8%!}}%J!}}e!z$cR!z$9U!z$&@!z$0GfCf?!z$6;f7!z$:j!z$=;!z$&:Q1wfK!z$9KQ<@!z$&h!z$t!,BC$Q<@!x5/K!z$OA!z$0@!z$wK!z$5K!z$8<fK!z$2!s8%!z$%K!z$c!#8w-?!#8w%>p+05=!#8w'MO2fR!#8wG9!#8w~!#8wZA!x2$!#8d2?!#8w4>!#8w_S!#8w]!}l+T!}l9W!}l&A!}l0IfEfA!}l6=f9!}l:l!}l==!}l&<Q1wfM!}l9MQ<A!}l&j!}ltM!}l&A!{y/M!}lOC!}l0B!}lwM!}l5M!}l8>fM!}l2!s8%!}l%M!}l]!yoZU!yo9X!yo&B!yo0JfFfB!yo6>f:f6!yo8m!yo=>!yo&=Q1wfN!yo9NQ<B!yo&k!yotN!yo&B!w|/N!yoOD!yo0C!yowN!yo5N!yo8?fN!yo2!s8%!yo%N!yo[!#8U-C!#8U%Bp+05A!#8U'QO2fV!#8UG=!#8U~!#8UZE!x8$!#8B2C!#8U4B!#8U_W!#8UT!}[+W!}[9Z!}[&C!}[0LfHfD!}[6@f<f8!}[8o!}[=@!}[&?Q1wfP!}[9PQ<C!}[&m!}[t!%hY$Q<C!{h/P!}[OF!}[0E!}[wP!}[5P!}[8AfP!}[2!s8%!}[%P!}[U!y^QX!y^9[!y^&D!y^0MfIfE!y^6A!#?-$!y^550!y^=A!y^&@Q1wfQ!y^9QQ<D!y^&n!y^tQ!y^&D!wk/Q!y^OG!y^0F!y^wQ!y^5Q!y^8BfQ!y^2!s8%!y^%Q!y^S!#83-G!#83%F!|<%!#83&UO2fZ!#83GA!#83~!#83ZIp+05H!#7x2G!#834F!#83_[!#83K!}J+Z!}J9]!}J&E!}J0OfKfG!}J6Cf?f;f7!}J62!}J=C!}J&BQ1wfS!}J9SQ<E!}J%50!}JtS!}J&E!{W/S!}JOI!}J0H!}JwS!}J5S!}J8DfS!}J2!s8%!}J%S!}JM!yMH[!yM9^!yM&F!yM0PfLfH!yM6D!$-o&!yM43!yM04!yM/D!yM&CQ1wfT!yM9TQ<F!yM&1!yMtT!yM&F!wZ/T!yMOJ!yM0I!yMwT!yM5T!yM8EfT!yM2!s8%!yM%T!yMK!#7i-K!#7i%J!uT%!#7i&YO2f^!#7iGE!#7i~!#7iZMp+05L!#7V2K!#7i4J!#7i__!#7iB!}9+]!}99`!}9&G!}90RfNfJ!}96FfBf>f:!}965!}906!}9/F!}9&EQ1wfV!}99VQ<G!}9&3!}9tV!}9&G!{F/V!}9OL!}90K!}9wV!}95V!}98GfV!}92!s8%!}9%V!}9E!y<?^!y<9a!y<&H!y<0SfOfK!y<6G!$+d&!y<46!y<07f3!y<,G!y<&FQ1wfW!y<9WQ<H!y<&4!y<tW!y<&!w\0W!y<OM!y<0L!y<wW!y<5W!y<8HfW!y<2!s8%!y<%W!y<C!#7G-O!#7G%N!uZ%!#7G&]O2fb!#7GGI!#7G~!#7GZQp+05P!#742O!#7G4N!#7G_c!#7G9!}$+`!}$9c!}$&I!}$0UfQfM!}$6IfEfAf=!}$68!}$09f5!}$,I!}$&HQ1wfY!}$9YQ<I!}$&6!}$t!-<u%<I!{5/Y!}$OO!}$0N!}$wY!}$5Y!}$8JfY!}$2!s8%!}$%Y!}$=!y'6a!y'9d!y'&J!y'0VfRfN!y'6J!$&Y&!y'49!y'0:f6f2!y''J!y'&IQ1wfZ!y'9ZQ<J!y'&7!y't!-Ab%<J!w8/Z!y'OP!y'0O!y'wZ!y'5Z!y'8KfZ!y'2!s8%!y'%Z!y';!#6}-S!#6}%Rp+05Q!#6}'aO2ff!#6}GM!#6}~!#6}ZUp+05T!#6j2S!#6}4R!#6}_g!#6}0!|o+c!|o9f!|o&K!|o0XfTfP!|o6LfHfDf@!|o6;!|o0<f8f4!|o'L!|o&KQ1wf\!|o9\Q<K!|o&9!|ot\!|o&K!z|/\!|oOR!|o0Q!|ow\!|o5\!|o8Mf\!|o2!s8%!|o%\!|o5!xr,d!xr9g!xr&L!xr0YfUfQ!xr6M!$$N&!xr4<!xr0!$$\$1!xr%M!xr&LQ1wf]!xr9]Q<L!xr&:!xrt!-P,$Q<L!w#/]!xrOS!xr0R!xrw]!xr5]!xr8Nf]!xr2!s8%!xr%]!xp4!#6[,W!#6[%Vp+05U!#6['eO2fj!#6[GQ!#6[~!#6[ZYp+05X!#6H2W!#6[4V!#6[_k!#6[-!vV$f!|a9i!|a$!|^0[fWfS!|^6OfKfGfC!|^6>!|^0?f;f7f3!|^%O!|^&NQ1wf_!|^078!&}&+!td2j!~G&M!tg0\fXfT!tg6P!#zI&!tg4?!tg0!#zW%!tg%P!tg&OQ1wf`!tg,!%v9%!{;%a!t^&k!t^&N!~U&>!~UjS<O!~X,!&8p$Q<N!|e/a!~XOW!~X0V!~Xwa!~X5a!~X8Rfa!~X2!s8%!~X%a!~V1S<P!~[1[!~[&Zp+05YO2S<QQ<2fn!~WH!'A7~!'A7Z5]p+05!'A725!'A745!'A7_foO:S<R!&@Y-i3M3m!+\G$!/yz%!w|$`Q<M!{4&=p!#:cr`!{1&M!y>/`!{1OV!{10U!{1w`!{15`!{18Qf`!{12!s8%!{1%`!#:c32YQ<OQ<P!{71<!-c]$!#5H9l!#7-4^fZfV!#5E5RfNfJfF!#5E5A!#5E/B!$;U$!#5E$R!#5E%QQ1wfb!#7-,!|c%!yI'f!'tu%fc!tf&!'GM$!y?&@!y?td!y?%!t:%!'8q%!wV-d!yIOZ!yI0Y!yIwd!yI5d!yI8Ufd!yI2!s8%!yI%d!yG5!v,%e!v,/o!v,4e!v,O!',Z/5Z!v,we!v,5e!v,8Vfe!v,2!s8%!v,%e!v'0!|C-!&8^%5^p+05!&8^'!|O830!|O5bf^fZ!|O6V!#pS&!|O4E!|O0!#pa%!|O%V!|O&UQ1wff!|O0r!#:4G!&9K~!&9KZ5ap+05!&9K25!&9K45!&9K`s!#Ee,!{P%g!{P-31!{P4h!{PO^!{P0]!{Pwh!{P5h!{P8Yfh!{P2!s8%!{P%h!~U3!sq%i!udO_!ud0^!udwi!ud5i!ud8Zfi!ud2!s8%!ud%i!~49!&/'%5b!z?$!~4A4!~45ffbf^!~46Z!#eD&!~44I!~40!#eR%!~4%Z!~4&YQ1wfj!~40v!~4H!&0\~!&0\Z5ep+05!&0\25!&0\45!&0\`w!#Ps-!y<$k!{/Oa!{/0`!{/wl!{/5l!{/8]fl!{/2!s8%!{/%l!}k7m!t&5m!t&8^fm!t&2!s8%!t&%m!|17!%|i%5f!x<$!|1A8!|15jfffb!|16^!|3%!|16M!|10N!|3%!|1%^!|1&]Q1wfn!|10z!|1H!%~E~!%~EZ5ip+05!%~E25!%~E45!%~E`{!|14o!yM5p!yM8afp!yM2!s8%!yM%p!zO5q!sm8bfq!sm2!s8%!sm%q!z:5!%pS%5j!vE$!z:A<!z:5nfjff!z:6b!#L>&!z:4!&[A0!#LL%!z:%!&[A%5aQ1wfr!z:0~!z:H!%r/~!%r/Z5mp+05!%r/25!%r/45!%r/_p+01@!z=4s!y;8eft!y;2!s8%!y;%t!z$,!sX+ffu!sX2!s8%!sX%u!yk3!%co%5n!uv$!ykA@!yk5rfnfj!yk6f!#IZ&!yk4!&L~0!#Ih%!yk%!&L~%5eQ1wfv!yk/p+01C!ynH!%eN~!%eNZ61p+06!%eN25!%eN45n!yncD!yn-!y%+hfw!y%2ifx!y%+x!yY+!sD'jfy!sD+y!yE06!%W/%62!uM$!yEAD!yE5vfrfn!yE6j!#Dk&!yE4Y!yE0!#Dy%!yE%j!yE&iQ1wfz!yE3G!yEH!%Xf~!%XfZ65p+06!y236!%Xf462!yEcH!yE/!xm'lf{!xm+|!xm16!xm&!tp%!xmAG!xm5yfufq!xm6mfifefa!xm6\!xm0]!#yI$!xm%m!xm&lQ1wf}!xm3JO5g048hQ;<!'s61!#R>%!/K6/p!-ip$!#uM&4!,o3864!wN%2O3O3S<S!}{$f~Q1Eg04:KS<T!t9J!%z9$O2S<U!t<>!w''S<VO!-_;$!}]$8]Q2!0j}'!&V`$W!'K;$!t75J!t7+X!uQ&1Q<T!t>:6!tC$O2S<!,gB&<TQ;<f!,lj$!tE1!-D^$f3!tB6L!tB+Z!tBE9p+068O2O3f4O2g05NS!sP::!sU$O2S<[O3f5Q1aQ6Kf0g05P7!sF,!,i@%4O6!u#+Q1a!/YU$Zf5Q6!%-t$1g047fS<\!sL06!sL%6Q;:!u-&!w5-Q:3!sG,:^!sG%S<]Q5I!,j103O!'c{$<^eS<_Q<^!'a=96?!vD%`!'c{46<p+06;!sF%aO2S<bO!'a_&<`O1S<c!'c{+<aO1S<dO2S<eO2S<f!'ar8<`Q<c!'ar%<cO2Q<bQ<e!'c{S<aQ<d!sm'd!'c{'3QO4S<gQ<f!ud;@O2S<hO2S<i!'c~-<iO1S<j!'c~$<k!u2:iQ<!+Ay&<jO2S<l!'d%05KO4S<mQ<k!'d%y6J!wS%nO1S<o!'b$+!s7%pO2S<q!'d+@6HO2S<rO1S<s!sf-rO!}x$t!'d+<6!v8$uO1S<v!s_-u!s_%w!'d+76Op+06N!u&%xO1S<y!sa-x!sa%z!'d+@3!,j8$S<{Q!'d+&3h!'d+33j!'d+6<|!,jaL3!,i>%<}!,jd-40Q!,jd040!,iw&!tF$!s5&S<~!,jd+S=!,jg%!sC$Q8jO3S=!-#\$!u#$<~O2S=2Q2ZQ<~!st&S=3!,jp'4!/ex$S=4eS=5Q=4!,js\!'^U2!'f;Cg04?XS=6!'<a7!'^qW0Q5}Q8!/n8&S=!-4=A8yQ68!+Vz3|O2S=8!'^w-=9O6S=:!'=|'!u%Q!tTX;9O2S=;O3S=<!tW-=O6!'h{PYQ2l!,lv$S=>!#;y%Uf0!u\$!yp$6g!y_'?!sT&1f!y:$@Q2Zf2!-5W$;9!sT2!s++!'iZ,fcQ1af]O3S=!'=:$!,m/Z!#:>-Y!#9u$Y!#:>'!,bp$!,lf@!+Z;$!'?3~!'?3p<\Q<]Q5IQ!#<&$!#9J$!#8%k<oQ!#7O7<sQ!#7&3<vQ!#6]'<yQ!#6-=<{Q!#5HI<}Q=0Q=1Q=3Q!#3i~!#3i6Q!}l\!}i@:S!#3o/!~>G:u!}}-B!}}R!}R'!}D%:!-@F'!}W+:]!}WDQ!}Lk:3!}L,!#DC&!}L~!}L~!}LA6iO4O4!#J/%6O2ei3N2HnpB213Ni3O3HxqpB013O!wr$!,vw'!,7[%1!,wE03Oi3P2!sX&Pg04ACQ;<Q<SO2ef6O6Q;7Q!#Mu'O3p+04@!/nn%!#YB%p+01@Q<VQ<Up,!/nU&p+03[f0f3f2O<!0p82!s_$!sZ5O7p!1SC-!t/'!t40UQ23O7O2!sy42p+01AQ<YQ<X!sy?2!s'+1!sX&X!sy$!#WGD63!#WG~!#WGZ;p+06:!#W429!#WG48!#WGbNO:!0pI164p+01!0uH%68p+067O2Q<Z!wG?5!s'+!sd$D!#Qg/M!#Qg%!wY%<\!t=16p+01EQ<[!sZ0N!#RC&=!/{<,!0qiJ6>O2S=D!,}B'<[O3S=!1>$$!0d6A6=O2S=FO3S=GQ!0c'G6=O2O3S=H!#NT+=FO!0a60<[!#60$S=IO2S=JO2S=KO2S=LO2f1Q<\Q3oQ=Lp+03\Q<\Q=EQ=Kp+03X!s4$GQ=Jp+03T!s4$HQ=Ip+03Pp+03O!'r+$O4O4!0{m`6=!wW5!wB0@g03kY!sU%,2AF!w-$!sV+FQ;<!#3&&5Y!+:R+;B!%WC$!+:5+6>O2p+05LO6f=f9g03m;S=MQ1aQ;:Q;;Q=D!v|/!x9$!%ON%!#E:&Q1a!'~d+!#C2$Q9MQ2YQ!#ZH&3!-@@$=OQ6Ig03n]S=Pf1O1!s5$40BQ<h!#E}$Q!s8%1a!tB/@O2S=Rf1O2g043BQ!s2%O2S=SO2S=TO2S=UQ9MQ!s{&=TQ9OQ=QQ=Sg04R=S=!#?&&9e!#GB+!-$e0f1f0O4S=W!z;/BO2S=X!#gr$2lf1!#[M+:!&g=%pB013!-N7&\S=YQ1aQ!t=+!t44!vH%4!t2/AO2S=!$f?%!vi%!#=t,!vx&!t:/S=[Q2|!zb$!t%$9PQ<hO3S=\!sh,!'\z$f1Q2}!vF%]p+02>!#ZT/Q!#ZT$=^eS=_Q=!#ZT0=ZO2S=!#ZH6>!|q'2S=aO2S=!#ZH+=`O1S=!#ZH,=aO1S=dO2S=eO2S=!#ZH9=`Q=!#ZH&=cO2S=gQ=bQ=!#ZKT=aQ=!#ZK&=!#ZK,SO4S=hQ=!#ZK0=XO2S=!#Z</=iO1S=!#Z<%=!#Z<9=iQ=!#Z<&=jO!+?<15MO4S=lQ=!#Z9{!-Cd$=mO1S=n!#X5+=mO!|Q$o!#Z6AJO2S=pO1S=q!sc-!1W_$=r!#Z6=MO2S=sO1S=t!s_-s!s_%u!#Z68Qp+06P!u#%vO1S=w!sa-v!sa%x!#Z6A!-ft%=!#Zq%!s9$!#Z64l!#Z66=z!+?<]!#K#E=!#K#+9!#TJR!#TA/!#UI${O!#tI%!#T//!#T]&S=|!#T%7RQ1afQO3S=}!t>$!'k#~!'k#~!'k#'!#<0%3O3O3i3Q3Hy!#Gl$Qi3R2!s2&RQ=MQ:3Q:^Q23Q=DQ!#:33:3!#:3+!#Kq$Q9MQ=OQ!#8z:!#7^%!#7j-!#6j'=\Q!#6C&!#6+$!#3U$!~Fl=nQ!}o8=qQ!}J4=tQ!|}+=wQ!|N>=yQ!{h~!{h$B!{h^2lQ:W!#:K+:w!wk$!{L7Q!{A~!{A~!{AA!{:%!{4%g044j!{,-O3O8O8O<Q!1{>%!#<i&1FO3g05QiS=~Q1y!$%#$67p+01G!,XQ-p+02!,kA-p+025O!,]x0>0p+01_f>f:Q<\!-IQ%:5!1fI$>1Q2lQ;:Q2GO2S>2O2S>3Q2Y!sM,:3O2S>4!s4$^!sM&5O2S>6!#s%4P!#?S$>7eS>8Q>7Q:0Q>3!sr'7!tA&9Q>2O2g05SRS>:Q>1Q>2Q!s<$!,7^+2l!,Hc/l!s=&:9!#C#$0O2!/H:$!,KY'>;!,6s+1aQ1a!#=P%!tA%<O<Q:!tF$1O6!#>\%<i!#A-5=p+06<O!u~$=O2S>>!#>s$<j!#@~+>=O1S>?O2S>@O2S>A!#r<><lQ>>Q>@!#@sS>=Q>!1&G&>?!#@s+RO4S>BQ>!,K9&=`!#@h'=c!#@`$>C!#B`>=g!#@X1LO4S>DQ>C!#@XzK!vn%EO1S>F!#>W+>EO1O2S>G!#@XAIO2S>HO1S>I!sc-H!sc%J!#@X=LO2S>KO1S>L!s_-K!s_%M!#@X8Pp+06O!u#%NO1S>O!sa-N!sa%P!#@XA!/%M%>QQ!#@X'i!#@X4k!#@X6>R!+Ppe!-\qV:V!-}:/!sSA=<Q5}Q:U!#cu'!+P6D!~b&Y!#=C$lQ={Q:X!uu&!,6+~!,6+~!,6+9<\Q>6Q5IQ!#5Z+6!#5Z+!#6N$SQ>5O2Q>:Q>4Q>5Q!s7$!#5U=!#55-!,Yq$:;!#5&%5O1O6Q!~q%!}}l>FQ!}N8>IQ!}%4>LQ!|\+>OQ!|,>>QQ!{G~!{GG:S!{GH:u!{G\Q:W!{H%:w!{H~!{H~!{HF!#jU$g04DfS>TQ;<!,eW+>0O1O1O3eO!-#>+!#@B$>0O4Q!#@]-8p+01H!,>I1p!-nM%!,nO+>Up+01Uf?f;!#@N+1UQ:^Q:_O2S>V!#={%WQ!#@Y$:^O2S>XO2S>Y!#@Y+>V!}1&Z!wc$^!sM&[O2S>\!#@Y$!#Ii$:0Q>Y!t51bO2S>!0]'$S>^Q>X!}q&WQ>XQ!s7$!}qA>VQ>]!,Pbc^!s%$d!,Pb&eOBS>_!#@{%!#@p'X!~l$!#K}~!#K}~!#K}<!~lr!,Iz%uQ:vO3S>`!#;CTu!~zT1U!~r$!yc$a!#;N-w!#;N~!#;N~!#;ND\Q5I!|f-!}u'>]!}C&bQ>[!|[&ZQ>[Q!s7$!|[G>_!#;N2[!{`~!{`~!{`~!{`8!{R%!#;NP!{RU>a!#;N/w!#;N~!#;N~!#;NFQ!#;I$:^!#;I&U!#;I5HQ:^Q>U!-:n>9pQ9rQ9o!$^8%5f4!-9=%3f2!,SU$1000Q9sf0!$#h'!-8E,pB0137!s+$8!s+$9!s+$:S>c!tB:9rp!-8,:>df0p+01J!#Vl2<!#Vl18!#Vl2e!-/[%;5!#=m2hO!-7\0>fQ<\!v@,!t9$>e!,}u,1JQ!,}r->e!,|f%>fO4S>gf!#V{0S!#V{%heQ>hQ:0Q:6Q:8Q!,wB;6!/Xp$>!#U]6@p!$KO'>jO2S>k!#mR'>iO1S>l!#Ue,jO1S>mO2S>nO2S>!,b_9>iQ>l!#T~&lO2Q>kQ>n!#UmTjQ>m!sm'm!#Um+UO4Q>o!ua;D!uA%p!#ok->pO1S>q!#V1%r!u+:pQ>q!t='qO2S>s!#V<1OO4Q>r!#V9z!$Hz$>tO!,by,>tO!,dh8!#KO$!#Uf<OO2S>uO1S>!$JP,>!$JP$>!$JP9Sp+06R!tT%x!tT0xO!,dOC!#nl%Q!#U]'l!#U]4n!,dO6!,sB~!,sBj!1$/$:3!zr$!}h'Lf0!~^<j!#IM0y!,aY+Q>cQ!#3x&L!$l_$Q>y!~|0L!$lv'!s9-1U!tN$!~|$;5!~|'yO4S>zfG!~|0U!~|&{eS>|Q>{!,t1+!,sM%3!#Jl%}O3S>~!sB4bO2S?0!,saR:dQ>}Q?0!#Irc!#@y%!#Ir,!,rm;6E!zl$?1!#5-5Bp!$#q$O2S?!s'$!/WQ&FQ?1O1S?4!#5-+?2O1S?5O2S?6O2S?7!#3$8?1Q?4!#3$%?4O2S?8Q?3Q?6!#51S?2Q?5!sp'5!#51+WO4S?9Q?7!ug;F!uG%:!#54-?:O1S?;!#54$?<!u2::Q?;!t@';O2S?=!#541QO4S?>Q?<!#57z!#{{$??O1S?@!#3d+??O1O2S?A!#dJANO2S?BO1S?C!sc-!1h%$?D!#5b=QO2S?EO1S?!#eh,?!#eh$?G!#5b8Up+06T!u#%HO1S?!#ef,?!#ef$?J!#5hA!/C+%?K!#5k+n!#5k$=!#d80?L!,s,~Q!#Od%!,rl'SQ!,raU!,rW%W!,rW~!,rW~!,rWC>~!#85&^Q!#85-N!,rW0p!2<v&!,rZ34Q>}!+iB$212[Q>zeO4!/CZ%[Q:5!sA/g!sA/!t8+I!#EW2;!#EW1!-fH+!,dj8!tt1g!#EZ0!s$+4g05T:p!$jO%1J!$xq%WfAf=g04DFQ22Q6MQ22!#Id%2[Q2mQ2]Q2[!/=q'0!~:$!-AB%Q6L!sQ&7ZQ2mQ6kQ7Z!$_{+f!+qq&!$_m%!/}9&=WO3S?!&kA$!/Gv'6K!/}p+=W!03\$lQ?M!1;,'!#^W-f2Q2m!$Z@%?!~~$O!/Fj';:f!sV%!#^U'?OQ:!sv&:^!sC%S?P!#x%4Y!#<-$?QeS?RQ?Q!#72:I!sh%S!#9s5F!#:;,TO2S?U!#7T+SO1S?V!#9s,TO1S?WO2S?XO2S?Y!#7g9SQ?V!#7g&VO2Q?UQ?X!#9pTTQ?W!sm'W!#9p+[O4S?ZQ?Y!#y%&n!#9Y'<p!#9Q%[!#xL9n!sI$!$kb$pO!$8L2UO4S?\Q?[!#9Nz!#7M%]O1S?^!#7M,]!#7M$_!#9NARO2S?`O1S?a!sc-!,tk$?b!#9N=UO2S?cO1S?d!s_-!2>;$?e!#9N8Yp+06X!u#%fO1S?g!sa-f!sa%h!#9N@42!#9N%i!#9N'42!#H;344!#vr6?j!$k\L49!t6&k!$k\/:Q!$k\1:!$k\0!s5%S?l!$k\,?m!$k\%:!$k\'?n!~m'<Q?lO2Q2ZQ?!$:P&S?o!$kY+;!sw&peS?qQ?p!$^nU!+~|/!,S1>mO4S?r!,KFY!,=k95O6!#f6]8zQ=8!/xd2?s!$_JC!/Xe-O7O7S?t!$4F'!/Yn_!,UV+0O3O3S?u!t:0!uJK;!uJ4vO7!,+XR!,+F12Yf3!#8j/|!/z`$Q=@!yl%w!sD,!,Vb$!$ML%?x!/zg-Q;9!/zh$O!,V{5!s+$!#\/$Lf0Q2lf^!#:_&1af^f_f]O5S?y!u,$!/ZjbfUQ2mfTf!-RY$?z!#:{-!s:$!$lm~!$lm~!$lmA?PQ5IQ!#<k$!#:3$!#97k?^Q!#8`7?aQ!#8;3?dQ!#7n'?gQ!#7?=?iQ!#6YI?kQ?mQ?nQ?oQ!#4}w!#4mD!~hb!~O%!~$+:RO3S?{!~]Q:t!~]4|!~]d!~=+?x!}~%:!#D/%!~5&:]!~5IQ!}th?z!#ED-!}d~!}d~!}dF!#m--f2Q?NO3e!#JV&!0Wb2f2f1O4S?}O3S?~Q2m!#J&+?}O3Q?~O2O3ei3S3Hx!-du$Sp!$@H,!$mi,12\!$mi$12W!$ga&fQ6Op+03NO6O7Q2Tp+01JO1g05UoS@0!$&i%;p+01!/i~,6@O1p!$Dz%5WfBf>!#K$-!sN1Q1!,I>+6>O2O1S@1O2S@!/k%+;:!sY1O2O2S@!$DV,@2!y--!sR74Q5IO2S@5!#K[/T!#K[$@6eS@7Q@!$Bx&>p!#KD5A!sv%!st$8O2S@9!t>%>q!#K<+@8O1S@:O2S@;O2S@<!#j3>>sQ@9Q@;!#K4S@8Q@:!#J9%@:!#K4+VO4S@=Q@!#`g&?1!#K4'?4!#K4$@>!#_k>?8!#K+1PO4S@?Q@!/{#z!$@w%@@O1S@AQ!#I''@!w~$S@B!#|$6tQ=u!#J_=PO2S@CO1S@D!sw-C!sw%E!#J_8!tZ$S!tZ%FO1S@G!sa-F!sa%H!#]/A!/yh$S@!#]j%p!/Zl%!#kt1o!#J_6@J!#J_M!#KI$S@K!#J_/5!#J_25!#J_0!s5%S@L!#J_,@M!#J_%5!#J_'@N!#J_+@L!#J_$@L!#J_&@O!#J_+6!sw&PeS@QQ@P!/{/b!s%/!,N`:5gQ;i!,N?5S@RQ!,dx7!s+-8uf8!0F-,8!sI1lQ1Ef7O2!sJ3!s2'O4S@Sf2!s[0;k!sH/S@T!s{,!,de%8Q;jO4S@UO!,eqB!s`5!ta%8O2!sb$!t70V!2-t-O4S@W!,eiC!$YL96!#@7T63Q:TQ67!#Lt&6!,Qe+!#@3?!,c=$;O2S@X!#de+!,`P$63!,c],ZO1O2O3!0IR,4Q;8O1S@!,eG$@Z!%;=+8S@[!,S5B!#NV_;m!#B1$!#NH+?sO7S@\!,TS_@Z!vb0S@]!,UJ`!vH$@YO2S@^Q!,gP'@X!-#4/@_!,fD`6Q5}Q@^!su+`!sua7Q68!0,:,@a!su`8yQ:TQ!,mb+@b!#H\B9FQ?vO7S@c!,fL&!,Xddi3T4__x!$/j$Ti3U4__x!#G{$!/#A&!s%58g!%5g'!#7u$f4!#7r'f8O2f7!#7Y-d!#Ss,f6!0OR0!#TI$!|2$eO2S@f!sv&!0Xl%@gQ2lf7Q2mf6!,g+%S@hQ!2-q$8O2S@iQ;x!sZ&7f;O3S@j!t=,7!sJ%k!/3t$!s9$9!#U'$7!sq%l!#:r-!s+D!,[4HT!s+$Uf0!#:t%AQ38!#:r'!s3&1I!%#h&4AQ1a!#D}/k!#D}$m!#DA,mO1f<p+02op!&&2&jp!%k0%!%Yb$PO?S@n!xe$!#Vjb!tF-c!#Fh1aO!0qa$@o!#Fe8c!#F9&p!#W6~!#W6~!#W6A@4Q5IQ!#HF$!#F5$!#EAk@AQ!#DjK@DQ!#DE'@GQ!#Cn=@IQ!#C0I@KQ@MQ@NQ@OQ!#ATs!#@{,!#>8D!#;fD!#:jD!#:=D!#9RD!#8}D!#8PD!#7{D!#8r?!0?}$!#YK+?|O7S@q!#8Ml!#8E$!#8=A@dQ@fQ@gQ@hQ!#6o$!#6c'@k!#6S$!#YX/9!#YX$!#6b%r!#6b|Q!#5Ig@o!#T78!#4|'s!#ZN~!#ZN~!#ZNJ!#X'1@1O3S@teO9!3es$!#Xw:O4Q!#YD'<p+01L!#YD;Cf?Q<\Q@3Q@5Q!$9C$!$4M$!$3/k?@Q!$2X7?CQ!$233?FQ!$1f'?IQ!$17=?KQ!$0c7!#RH:!#Qj&u!#RH/6!#RH26!#RH0!#QO&v!#Am-w!#RH%6!#RH+x!#RH,v!#RH%v!#RH'y!#RH+7!sw&zeS@{Q@z!#7ry!#O}-!#Pz,!#Pe$!#OT+!#PU'!#Om$!#PD1!#Py$O4S@|!#8hd!0Op`!0qW,2`O2!-0r$@}!#Mf8~!#9z~!#9zn!#KLE@}!#KL&A0!su+!#K,n!#9^J!#w=,;{!#JI%@eO2SA1!#9w/!#Ih%Q1Jf;!-1e%SA2Q!#IG~!#IG'B!#IG-B!#IG3BQ1aQ!#I5731p+05cp+05kp+05op!%,w%6PO?SA!vs%!#:jZ!#HB~!#HB~!#HBI!#9&~!#9&~!#9&?@uQ@wQ@xQ@yQ!#7N~!#6Xf!#5F~!#5Fp!#4q-!#GQ~!#GQ9!#4X1A2Q!#G%~Q!#3=b!#F[~!#F[~!#F[F!#FB1!#Eu6O4p+045!%[X&>!s'+=p+01!4:S$!%`=/VQ1]O2SA4O2SA5Q23Q20g05WVSA6O1f8!%[W%A4Q1!-bs%1W!%Wk%W!#wo/V!#wo$A7eQA!$TU&?:!#wl5Cp!%X~$O2SA8O2SA!#]d%?;!#wl+A8O1SA:O2SA;O2SA!$Tk??=QA9QA!#wlTA8QA!#wl&A!#wl,XO4QA!$YR;!1?]$A=!$Vi-A=O1SA>!#x0$A?!t|9A=QA!3@Z&A>O!$D>2RO4QA?!#x5zQ!u+%!0sW/A!0sW$!$dt5vQ>w!#9#2aQ?b!#wb8Vp!$C|$O2SAA!t/0!0t,$!#w\@!#w6$Q!#wY'o!$C:41!#wY5!%Ks~!#jWA0Q:T!%w},!#7f'!s[@:Q!%xZ-!%LoO!#DL$0f1O3Q2lQ6Bf!$1b7!}R$p+047fP!-li~!-li~!-li2!&A<%A!2HQ%UO6Q1EQ<TQ20QA6O1f0O2!$dW%!0nW$dO<!%oI2!#5[8!sg&O7g05Y0p!$QS'p+06D!#4V+p!$,N'p+06?p+01N!sq'!#U|$Jp+01Fp+01Bf}!&HW$!&HE6p!&Gw$!&HB+p+02@p+0!0|-$l!#i|&1Zp+05hp+05gp!&d>'f?fYf8f7p+04:!uO$,2sE!ta'6?p,2mE!u^'1N!uY&3p+05`f0O;p+05_fQfM!04{$f1p+05Xp+05Wp!'>o'p+05Tp+05Sp!'N`'p+05POmi3V3F!2qj$3Vi3W3Bo!s3%Wi3X3Bi!s3%Xi3Y3PM!s3%Yi3Z3ZQ!s3%Zi3[4ZQc!s4%[i3\4ZQa!s4%\i3]4ART!s4%]i3^5Henv!s5%^i3_4Hfr!{~$3_i3`6!sC$!0[:$`!%|<>212fi3a4MU5'!sr$ai3b3HA!sq%bi3c3MI!s3%ci3d3WM!s3%d!%}9@2[i3e3MU!sS%e!sS'1!sS<f4ZQb!sT%f!sT+1!sT;g3ZS!sS%g!tV+!sS<h3GH!sS%h!t$Ei4STK!sT%i!t%Ej3FR!sS%j!sSCfg!-K2+!tUEk2u!-^f$k!s~712d!sR-l2u!tR%l!sREm2u!0BV$m!sREn2u!%YK$n!sREo2d!#yE$o!sREp2d!uR%p!sREq2d!uR%q!sREr2d!uR%r!sREs2u!%r_$s!sREt2u!%XR$t!sREu2u!s2$3u!sREv2m!uR%v!sRC!yF+!|M:!sl$M!sl?212Yi3w4HA5x!sT$!&%[$vOCi3x3ZQc!~Z$x!sO$[i3y3ZQb!s9$!$FL$!t0%!s`%y!z|=i3z4ZQb!ss%z!s`-zi3{3ZQ!#4>${!tw7!sg'|3ZQ!#47$|!sf-|!s+$1!vFC!sL$2!sLH3!sLH4!sLH5!sLH6!wfC!&1ED3l!&1E~!&1EY44p+043!&12142O!&1E241!&1Ea3VO:eO9!u_=!0wZ%Q9T!udE!1+#&7!vv&c!t/-!1{$44!4-v13!2OY$3!4-v%3VO6ei3}3INA!z{$}i3~3Dpi!s3$~i403DpopB214!y%%!0{W$`f:!$r8'm!s8$Zf9!s8+!2-m/212Z!s0,!s@'f9f!$pc&!139%!t+-!2lF$d!+;Z'4n2002!2ll$0102014112d!s7&00Q6RQ!23k$0Q7v!231+7sQ7pp+03Y!uc&CO6!#H#&!1}l$uO1f0Q45Q6RQ7v!%gZ$!}r'!1~:%a!uad2!1h7%!s~2!uaeY!ua-N!xS0!4C;$3G!un&1!un3T!un/Y!un,i413Hr'!x^$!23q$_!s+$]!x^z_!u{e@!u{-=Q7;p+03!45]%2^!un3?!un/@!x^2!2Xz$^!x^t!s~&!uad6f!ua,6[!x^/2e!2Zf$b!un&L!un26a!un-6f!x^/23HHB!x^$2i435HAlo!xm%3i444Hout!s4$4i452MI!s2$5i463STK!s3$!v5$46i474ESP!s}$47i483!3;K%48i493HbdpB0149i4:3Hcf!s3$:!#9N'!1?29i4;3Hcl!sS$;!sSC!s+$s!syE<3Htp!sy$<!#:v1!sS6=5Henv!s5$4=!sU?!vk%>3Lcw!sS$>i4?5Lcse!t9%?!tfE@6Labove!sV$@!sVEA5Lmon!|U$4A!sUEB6Ltrans!sV$B!sVEC5Lref!wB%C!sUED4Lloc!sT$D!sTEE4Lpo!v8%E!sTEF5Lpush!sU$F!wzEG4Lown!sT$G!sTEH5Lper!~G$4H!sUEI5Ls!xC'I!sUEJ4Lstk!sT$J!sTEK3Lmi!sS$K!z&EL4Hgo!t%%Li4M4Hw32!s4$M!vpEN3Ez!v@%N!sSEO5Hwant!sU$O!u;EP4Eai!t'%P!u<EQ3LRT!sS$Qi4R3LOW!s3$R!teES5USP16!sU$S!sUET4USPH!sT$T!u;EU4LO9!t&%U!sTEV3LOS!sS$V!sS'1!sS<W3HA!{2%W!t$EX3HA!s3$4X!vjEY3LK!xq%Yi4Z3LV!s3%Zi4[3CR!s3%[i4\3VS!s3%\i4]3SP!s3%]i4^4FR!sA&^i4_3Hf!~0%_i4`2Hr!s2$`i4a2H!#7t$ai4b2B!#41$bi4c2B!z|%ci4d2PM!s2$di4e2ZQ!s2$ei4f2Z!vH%fi4g2G!wW%gi4h3Hr!s{%hi4i3Hf!t<%ii4j4HA!y9&ji4k4Henv!s4$ki4l2FR!s2$li4m2HA!s2$mi4n3Hl!te%ni4o3Hl!tf%oi4p3H!/dC$4pi4q3Hf!tC%qi4r2!#:5%ri4s2j!s2%si4t3x1!wI%ti4u2!$PK$4ui4v2!1xq$4vi4w2t!yD%wi4x2t5!s2$xi4y2t!sJ%yi4z2t3!s2$zi4{2a!sn%{i4|2a!sb%|i4}2a!sb%}i4~2a!sb%~i502a!sb$50i512a!wj$51i522a1!s2$2i532t!s>%3i542t!s>%4i552t!u6$55i562!xA%56i571F!s1$!#XM$:i581!v8$58i593bs!v_$59i5:3bs!v_$5:i5;2p!s?%;i5<2p!s>%<i5=3mob!s3$=i5>3PM!s3%>i5?3Σ!tg%?o").
Qed.

(** size = 0, from the entry: the frame, malloc(want), in = it, malloc(want * 2), then [glA_z1]. *)
Lemma glA_z0 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_PGzlookOkB ()) [] "#Kncp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5p'6p'7g008[S10g009>S11g001`S12Q!s%1g002jS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig009\Q!tA$2ES1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g00:HS1?p-0pB1000g00;>S1@g00<3S1Af1O1g00=TS1Bf2!s2$?5S1Cf4!s2$BaS1Dp,2RTp,2Σf4g000JS1Eg00D=S1Fg00EDS1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00FdS1HQ19p,4addrg00GJp,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g00HgS1Lp,2mEOSO2f3O5g00JDg00L4S1Mg00LOS1Ng00BCS1OQ!tV%PQ1MQ!s<$LkS1QQ1Jg001BS1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg00MHS1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$MeS1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g00NAS1dg00N^S1e!yw$2spO2S1f!v04!wT$gO1S1h!s{%iO1S1jO2S1kO2S1l!t$%Q1QQ!sd&!}o$mO2g00OHS1nO2S1o!sL$Eg000dS1pg00PjS1q!sY$mO2Q1OO3S1r!sr'dg00QJS1s!|[,O2S1tg00RhS1uO2!uP+v!tK%!uP'TIS1wO2S1xQ!tn%yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2!tB$PQ20g00UiS21g00WGS22g00XdS23p,5nstepg00ZAS24p,2Stg00[cS25g00\C!}J3O3S26Q1pO2S27g00]`g00_>S28!sb$O1!}{54gopsp,5gfuel!~2$7S2!w^$Eg00`WS2:f6O:f0!tz%!u'$_Q1~Q21Q22Q!tt,Q!to&Q27Q!sg&Q2:f:!sb%!sY$1MQ1cQ1}!sbK>!sb%!sY$1MQ1lQ1|!sbKB!sb%!sY$1MQ1oQ1{!sbKF!sb%!sY$1MQ1rQ1z!sbKJ!sb%!sY$1MQ1vQ1y!sbKN!sb%vQ1yg04l!#4v$EQ1pg02;n!w|,g02=!#76:2;O3!{<%2<!sf$MQ1NQ1Og02DW!sZ;=O2Q1NQ2=Q1XQ!#5+%2Q1TO1S2>O1S2?O2S2@O2S2AO2S2B!|d'2Nm!z<-2g02PJ!s7,Q2;O3g02Qd!sK/O3S2C!}#&2=!#5`B!#4P5S2DO1S2EO2S2Fg02_!v&<GO2S2HO2S2IO2S2J!}'%2<Q2J!wZKS!wZ$!sY%1MQ2BQ2I!sbKW!sb%!sY$1MQ2CQ2H!sbK[!sb%!sY$1MQ2FQ2G!sbK_!sb%FQ2Gp,5Hlawsg00bCQ22!sU$!vM+Cl!#=x%p,3envp,5framep,6clientO8!#:R$ce!sa83envO5S2K!sL%eJ!sL@L!sL%fk!tR@O5S2M!sP%hR!ss:4S2N!sI%j4!uJKO7S2O!s[%k[!s[CO6S2P!sS%m=!uK@Q!sL%n^!sL<!tO+6S2R!sT$10G!sQ&!sK$!sE&3S2S!sE%1o!sE9T!sE%3X!sE9U!sE%5@!sE9V!sE%6i!vMB!xi'6S2Wg018Q!uPD!sZ,7S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2d!{GKd!{G%KQ2d!|'$LQ2c!sbKh!sb%!sY$1MQ2MQ2b!sbKl!sb%!sY$1MQ2NQ2a!sbKp!sb%!sY$1MQ2OQ2`!sbKt!sb%!sY$1MQ2PQ2_!sbKx!sb%!sY$1MQ2QQ2^!sbK|!sb%!sY$1MQ2RQ2]!sbJp+01A!se%!s\$1MQ2SQ2\!seNE!se%!s\$1MQ2TQ2[!seNI!se%!s\$1MQ2UQ2Z!seNM!se%!s\$1MQ2VQ2Y!seNQ!se%!s\$1MQ2WQ2X!seNU!se%WQ2Xp,5HenvEg01:;S2e!}vB7cl_livep,9cl_!}W$!#FL,p,1c!t6$p,2mEg01;^!#<'47dblocksp,7i!s0%g01=?S2fQ26p,1gO2S2gO6S2hp!#PZ%tp!#G?$@Q1M!tX'!t8/Q!sQ57S2iQ!#@p%:!s>$Q1HQ19g01=a!#>e$j!#4b$?CS2kQ25!tx%!#F^%lQ2lg003OS2mQ25Q1p!s?&ng01?dS2o!s9%!#Qz'1@DS2p!sj+f0O3O1S2qg01@aS2r!s@0S2sO4S2tg01A>S2u!#J-/2vO3i202pnpB0120S2wQ2hO3S2x!u#%B]S2yQ2n!wT/1cO1Q2vO3S2z!y$$y!u+%g01C6S2{O2S2|!w{11cO1g01CUS2}!tO1~O3S30g01E6S31g01EPS32Q2nQ2vO2S33g01F0S34Q!s<$!tV3O2S35!sA$lQ2hO2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<!zxNZ!zx%iQ3<!u]$jQ3;!seN^!se%!s\$1MQ2xQ3:!seNb!se%!s\$1MQ2zQ39!seNf!se%!s\$1MQ30Q38!seNj!se$!s\$p,6HcallEg01FGS3=!}:/2mE!{t'loO5!yK%GfS3>!#<[$!sE$loQ1fO4S3?Q!#Jg%!#QZ$xQ1fO2S3@Q!#LF%rO2S3AO2S3BO2S3C!u#No!u#%?Q3!#H`$vQ3B!seM23!se$!s\%1MQ3@Q3A!seN7!tL%!s\$!uB'!seN;!tL%oQ1rp+01H!#3xBfRO8g01I@S3D!w-'O2p,4Hstk!v|'QQ1jQ1wO2p,8stack_ofg01TQS3E!|G%F!sQ/!sL1XeS3GO1!sc0Q!s^'H!s^19c!s_,5Z_S3I!s_;J!s\-;init2_!sJ$!sT9KO2S3LO2S3M!#L]$3FQ3M!vuN!#=L$!s\%1MQ3HQ3L!seN!#=L$!s\%1MQ3JQ3K!seN!#=L$!s\$p,4Hres!sl$1p,5f!u^%GO!s3-!uk&N!vz'Op,5cr!sN'O2S3O!w=-Qg01ZHS3P!#RC,!s%_8O!#^=63Q!s=7O1S3RO1S3SO2S3Tg01ZeS3Ug01\BS3V!t{%W!u52!s5,!u_&XQ31Q34g01]kS3YQ!s%$g01^JS3Z!t3%[O1S3\p,5lv!u~/]!s8,!sr&^O2S3_O2S3`O2S3a!w/$NQ3`!wuN!#WY$!s\$p,3Hb!wO%!wR+3crAO2S3bQ1`!s4%!s+$!z]$cO2S3d!xI$3lvA!s+$!s?$eO2S3f!t\$dQ3e!t\N!#T[$3d!sb$bQ3c!seQWO:!#kE$f0!se+!uL$Z!yZ,3W!uL'!u@,g!w[%Q3\!uA%O2S3h!uF,iO2S3j!tb$gQ3i!t_N\!uF%gQ3ig03OIS3kQ1pQ3UQ3VO1Q1p!{?+Q3Tf0!tb&!tj-i211zpB0121f1Q3Sg05\FO6!s]/Q!zO%l!sa3g04nCQ2kQ2nQ2n!uw&2r!#B3$f0O3S3m!#d;&3ng01J\S3o!t$'Jg02`kS3pO2S3qQ2p!s^/rO2Q1`Q3mQ1JO2O2O2S3si222iv!tz$2S3tg01K6S3u!#Et&!#CK%3QZ!#F-Fp,1gO6S3vO3S3wO3p,4HAl!tl$3q!u+&Q1f!#B]$LQQ1:!#ER$f0O2S3xp,2s!s@$m!s0$O1O4!#E}'spQ3xO3g01NXS3yQ1Qf1g01P<S3zQ1iO1S3{O2S3|g005@S3}!up$fO2S3~!#`\$f1Q1fO3S40eQ40g01PZS41Q3i!v['!#mj$!#mz$42g01QAS43!yr&1O2S44Q!s6&L!s6%5g01QaS46Q2{!y8$1Q43Q1`g01RFS47Q3hQ44g01RhS48Q2{!s%&1!w^&g01SNS49Q43!s%&1Qg01SnS4:Q3\Q42Q!u?%42O2S4;!tZ%Q!tc,!sE'!tt0<OB!ts%!t|-!sO1!u5&=O<S4>f6O4Q45Q41Q3NQ1`!sK$!#8D,O1S4?!s;0E!s;%@O2S4AQ!ut4Q47!sg0Q4?!tM'?O2!sm0Q4@!sA'!st$BO<S4CfFO4Q4A!t`$8!t`%Q33O1S4DQ1Q!s4$5O1S4E!s1$6O1S4FO2S4GO2S4H!t_8Q33Q4D!t:'DO2S4IQ37Q4GQ!w_7Q!wZ1Q4:Q35Q4E!sg'EO2S4JQ36Q4F!s:'!tQ$KO!u9$LfjO4Q4H!u9$!#42&45O2S4Mg01WVS4N!#4E%!s?$g01X?S4O!s:$gQ3}p-0Q3gO2Q1E!s1%Q3gO3eO3Q4>O6!#5t$O4S4PQ4M!t3$!#5`$2Q2|Q2~O2S4Q!#=D24Rg01V4S4S!~f%!vh%4QO1S4T!wF&U!s9$S!sV%V!vh94RQ4U!vTK4QQ4T!v@'TO2S4W!xo44BOBQ4S!tI'!zi+!tW+XO<p,4HfkEO4S4YQ4V!ui$!#:J&!zq&!{x&!{I1ZO2S4[Q4N!#:s%3dQ4ZQ4O!s5$d!w/'d!w/,dQ3d!w/&!{>8!}734<!|z54=O<!wk&NO4S4\Q4[!u$$aQ1MQ4A!u-$O!s+$X!wP'2!|p%!#>{,1S4]O2S4^!s@0!}2&_O2S4`O2S4aO2S4bO2S4c!u]$NQ3`!|K$bQ4C!s8$OQ3_Q3OQ4a!uo$!s%%!uo%O!uo,OQ3O!uo&NQ3XQ3^Q3XQ4`!sZ$X!s%$!sZ%X!sZ,XQ3X!vK=Q3]Q4^!|nL\!u{$;!u{0Q4]!x}']O2OB!u~0Q4_!sC'_O2O<O6O6O6!#F=%O4S4dQ4cg01^iS4e!wc+1`Q1O!y<2fQ4e!#3O%g!sG'!~,$hQ4e!wB4i!sI'!wK$j!sI%!#5q0k!sI'!|d$lQ4e!{A%!tK'!{A+m!sA$!}:$n!sD'!|5$o!tH0!x~&p!sI'!y/$q!tH0!sI&r!sI'?O2S4s!uO$3O1S4t!s?'DO2S4uQ!v1&A!v13!#9;%v!s`$5O1S4w!sG'EO2S4xg01_NS4yQ1YQ1!tW$z!#uB$Q1YO2S4{!sU&1]!#u5$1OQ1^O2!#Ci$S4|!s/'}!sN'!s\$~g01`6S50g01`RS51!t,%f1O3pB0000i232HapB0123S52Q4~Q50!si'^O2S53!t$%pB1!sI$4g01a6S55fF!$#[%`Q1OfF!s0'!s;$S56!s4'qfH!s9$!ty'!s+%Q!u_&RQ18O1S57O2S58Q!u\+57!u\,XQ1Y!s7$S59!ug+5!#F[%S5;!u&&!uR%57!uR,!uL'<!uL0!sk,!uI'=!t\&2?O2S5>!tT,2?!tT+2@!tI,?!s/'@!tI02?!tI5A!tI02@O2S5B!tL1CQ55Q1J!v&$5O1S5DO2S5E!v^'JO2S5F!u2'D!w,,qQ1J!s7$S5GO2S5H!v~/S5If2Q3}g01agS5Jg01bMS5K!y0'O2Q4{eS5LO1S5MQ5?f5Q!s3%NQ5:f9!s3&OQ4|!#3d'g003fS5Pg01bnS5Qg01cZS5Rg01dFS5S!#BX$doS5TQ1pQ3YQ3\O1S5UO2S5VQ!sG$Q!sB&[O2S5W!s4'ZO2S5XO3S5YO3g01eXS5ZO2g004FS5[Q5QO1!s?$fDS5\!s5$g01fdS5]!sz$!s+3g01gBS5^Q1pO1f3g01g`S5_Q1pf3O2S5`O4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S5aO4O4f1!sU,g01h>S5b!s5$g01h\S5cg01i@S5d!s;'ikS5eg01jJS5fQ5fg01jjS5gg01kJS5hQ!sQ&Q5eQ!sG$Q!sB%nS5i!u8%lYS5j!s1%m<S5k!wK$gO2S5lg01m_S5m!s9$RQ3QO1S5nO2S5o!vE$nBS5pg01niS5q!uO$!sd%!us$rQ!s_&jO2S5sO3S5t!uK$oLS5uO7g01olS5vQ5fO1Q5c!tx7Q!u79Q!u2$Q!u,$Q!t7,!~o$wO3S5xQ5p!s<'!#WW`3RO1!s$KS5yO2S5zO4Q5uO7Q!uR`!u3%bO2S5{!uD$l!s}nOO2S5|g020NS5}!w}'!um+!#M^'5~O1S60O1S61O2!tO2g0215S62!tTV|!uH$!x,13{O2S63O3S64!t8+!sl?64Q5}g021YS65!uS-YO2S66Q19O3S67!sq&O7O8!s$%g022<!s},gO2S6!s;$^f0!#4z%23PS69g0240S6:O2Q1EQ!s6%Pf0f2O2Q6:O3dg025<!vn%f1O3O4S6;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9S6!t9%!s%%`Q1Qf1Q!}C$6=Q1df0!|w$!#J:&f1!#;{$5y!s8&bf3O2S6>!#9]$f5O2!#\_'Q1Qf4!wE&!#:#%6?Q59!#<:2!s+2127!s+$8!s+$9S6@f0Q1J!#g[$Pp+02bp+02kp+033p+03;O7i2:7__arith!uv$:i2;8__sat104!s8$;i2<!s8'1!s8$<i2=7!s8$99!s7$=i2>!s7&7!s7$>i2?!s7&8!s7$?!sN'@!sq'0!s8$@!sw'A!s>'2!s8$Ai2B!s8'3!s8$B!t['C5cstr!tG%Ci2D!s5$!t4%Di2E!s5$!tT%Ei2F!s5$6!s5$Fi2G!s5$5!s5$Gi2H!s5$!u]%Hi2I!s5$!t=%Ii2J!s5$!t^%Ji2K!s5$!ux%Ki2L!s5$!u<%Li2M4cstr!s4$Mi2N5Hres!sC%Ni2O4HbN!s4%Oi2P5HfkE!s5%Pi2Q4HbZ!s4%Qi2R5Hbd!sC&Ri2S4Hfk!s4%Si2T4Hlv!s4%Ti2U7heq_us!{-%U!yT,3|!yJ%3|!yJ&e!|?%1pQ1eQ19!#[j$!sM$O2Q3|O3Q2kQ2lQ2wQ1EQ5\Q2lO1S6Af1Q2hO3Q2mQ2nQ!#z$&Q1JQ1VO4S6B!#xW$6C!zA%fq!}M$AQ5[!sh&D!#yF$6EQ6EQ3kQ6AQ6D!sH$\Q2lp-0f0Q50g03OeS6Fi2V1ln10112V0002!s%$!s#$i2W1e!}+$Wg03PBS6GQ2hf0O6Q6Fg03P^S6HQ6Cf0O2i2X2H!vC%Xi2Y1H!s^$Yf0O!~2%YQ2lQ6A!uK2!#`$%Q!#|H-1O3O1S6IQ!#|C-1O3S6JO4!uq&K!vY+!s@%L!uy'PQ2lf3f2O3!vb%!s=/4f3!s=&g03Q=S6M!v8$A!v8+Q6Af0f5f0i2Z1p!v1212Z12V!v+%!sw&5f4!sw$!v0$!t8$f4Q3vO3Q!t%%!uh%!t%%2lf0f7f1!s|E6f5!s|%1!s|%2lf6Q2o!v&+Q1IQ3pO4S6N!uW%2lf7Q6NO3f0!s5&8!s5$g03S8S6O!tV$NQ2l!tr&9!tr$S6PQ!vf/;O3Q!yi$12X!s+$Y!#58&012Z!sa&8!sa$f0Q6PQ6OQ6AQ3v!xDH!t_$O1!xB/!s9%!x@'QQ6L!tN4012VQ6Q!|6,!tL$1i2[2H!#8k$[i2\2H!yy%\f:f0O!#3|$[!s8$Xf9!s8+X!zO/2!s00!sd&0f2!#Jo%12\!sf%!sZ%!tW%i2]1x!s1$]f3f2f1f0O4n2002!x>%0102014112]!s7&00Q6A!vX&0!zN%!}k'!uR&2hO1f0Q3}!vc$hO2!ta'Q6Cg05]nS6RQ2=Q!#f{'3!#f{$6SeQ6SQ!#fv$45Q4>f8!#d,-4AQ4CfH!#b^-4HQ4Lfl!#`^%!#_W$!#\r$!#Zv$dQ4cQ!#V_,4fQ4gQ4hQ4iQ4jQ4kQ!#UW,4mQ4nQ4oQ4pQ4qQ4rQ4sQ4tQ!#T?04vQ4wQ4xQ4zQ4}Q52Q54Q55!#QW%!#R#%HO2Q!#Qt-J!#Qt65>Q5@Q5AQ5CQ5EQ5IQ!#M[$6!#MN$6T!#MN%!#L&%Q!#K{%!#Ju%1O2S6UQ!#J`%!#D^Xr!#Gp+2E!#D1'S6V!#E]+!sfK!#HX$2DO1O1S6WO2S6X!#B|&8Q68Q6;!xs$!#;h$!#;}$6!yG$7!#A&$f0!tR$S6YQ1`f1Q6W!#Sh/7f0Q2=p+02QO!#<6$:!s+$A!s+$=!s+$>!s+$?!s8-!#>R%!sP-C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#;r'3UQ2=O1S6ZQ3SO3Q6RQ3PQ2=!#FN%[!{r,4!{r&\eQ6\!{r09!{r5I!{r5m!{r~!{rLI!{r/I!{r2K!{rNQ!{k+!s%+5PQ5Qg05_VS6]Q5XQ5R!#Ul&X!#Ua&YQ5UO1S6^O2S6_O3Q5ZO2O2!|X'O3!|Z,!#UR8Q5`f4!#U2,!s22!sO/!#UD%4!}M&4O2S6`O4S6af4Q!#UN4S6b!}jC!}5/!~4W!#OV$6O2S6c!}W$!#Tl$lQ5sO3S6d!~E+e!t6a{Q5pQ6c!su+f!sua|Q!#Qc/;Q!#QV$gO1S6h!#4K,i!#4KGg04@<S6!#Q<&66O3S6k!u$$!#4F+!s$%!#4L@!s+$8!s+$9i2^4__x4!s4$^Q!zU/!#4e$3Q1df2!#Xd$6lO2S6m!#N_%!y-$n!#N_%!wb$!#|i$Pf4!~c$!#5F0!#NOC!s+$^!#NR-!#5t%Rp+02o!#NU,!#L=$!#6'~!#6'u6[O1S6pQ3S!#Cx$VS6qp+02hO1Q1?g03TLS6r!$>>,+02j!se$FQ!$qI8p+03:p+039p+038p!$qR'Q1Kp+037p+036p+035p+034!v`+2p+031p!$q0Up+030!wU'2np+02mp+02lp+02kQ!$q=,S6sp+02ip+02eO6Q!$t$-g03UkS6t!uY%!u}%iO1O2Q!s[&O5Q3k!$&g'1:!sd0Q!s_%lf2!v}&!v>+f0!v;1<!yE$!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2_2sp!}0$_f0!$,r%7O2S6uf6!vR2!ul&kf1!ul3Q6u!um1!uh&!u[$!um3!uh>!u4$!umZ!y/=!um3jO5g05`Bp,1gp!$4s,kp,4Hsz0!#>u+8!#>u%veQ6v!#>u/=!#>u4M!#>u4q!#>u~!#>uJM!#>u-M!#>u1O!#>uSp-0Q!#Ge5!#G[D!#c|Z}Q5r!#:E'wg04@_S6x!s[7f3O6O7S6y!#:j'6w!#:#Bi2`4__p!#O}$`!uS&1!$nJ%f0O2S6z!{W%!s7$1O2S6{!#963`f0Q2A!#8{%^O!#]8$!#8l~!#8lig03WES6|!~C'AF!$>&&p,5Hnobsp,2Stg025[S6}!#T?$O1g05anS6~Q!$wVBQ2=O6S7!~^$EQ!sg,!$?,$1@!$?I<!sR,Q!t6G6[O6S71f1!t36g04jfS72p,1gf5f2f1Q2:f0O6i2a2c!#Us$ai2b2s!s2%bi2c2po!s2$cf0O:i2d2c!y8%di2e2s!s2%ei2f2pi!s2$fS73!#;z'lf!#5v2!#6V$8O2!#8l~!#8lmQ1Fg02SAS74Q1:Q6}!%2#&5O1O1S75O1!{j%S76Q76Q!sM%1:!s/~!s/J5\Q75O1S77Q77!~#$EQ1FfAg03XfS78g03Z@S7!#e9%g005ZS7:O2S7;!#eL%1QfJ!#lI$7<!ww/!%2O$Q1K!sN+!#~Y&!#rc-!tJ$=O1S7>!#u8%7?O2S7@O2S7A!sa&2=O2S7Bf<f;!%2g+!s}=<O1S7CO1S7D!sz$2S7EO2S7F!xn,!sc:Z!#vf%2S7GO2S7H!um'3[ZS7IO2S7Jf5!sc+g03]3S7KQ7EQ42O2Q7IO2O2S7L!yb-!t9,7KQ7G!sO1Mf4!#^0$OOp+03@!t>'5cKS7NO2S7!s>$?Q5vQ1:O1S7Pf@g03_4S7QQ22O1O7O3Q1Mg03?>S7RQ22f@Q7<g03`XS7Sf0!|8,!{jX,2raO>S7TO4Q1MQ3>!t0$!$]]$7<!s;%!tE'1Jg03@\S7Ug02@Cg02A`!#4041gO4S7VO1S7Wp,3nxtg02ekQ!s9%Xg02hi!s\;Yg02F4!sD;Z!#dM35\Q1pO1g03=a!s\;[O3O1S7\Q1OQ2=p,3inpp,4outpg02:O!s^;]p,3howp,5startp,3eofp,4pastg02mA!s_;^g02n_!sD;_p,3rstp,4skipg033;!sQ;`g02G!tn<ag03B9!#8P5!$ml$1gO5S7bg03C!%+n7!u@$d0O5S7c!s2%1OHS7dO4S7e!xd/7@g03FUp,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S7fO4S7g!zs%b;S7hQ5P!#qF0dfJQ1jO2fJO4Q5[Q2nO1S7iO3p,2mEf@!{Y'cWS7j!$a%&!s=$3D!tc$!|l%k!$Q;$!s$%i2g1jpB012gO2i2h3t6'!s5$hO2i2i3t5!s5%iO2i2j3t4!s5%jO2i2k3t3!s5%kO2i2l2x!#T@$lO2i2m3a7!sC%mO2i2n3a!t#&nO2i2o3a!t#&oO2i2p3a!t#&pO2i2q3a!t#&qO2i2r3a2!s5%rO2i2s3a1!s5%sO2i2t3t!sD&tO2i2u3t!sD&uO2i2v3t0!s5%vO2i2w2m!s4%wO2i2x3ms!s5%x!#I1$+02if0Q1F!#<h79!#<h2=!#<m,!#<h2:!#<mA!#<hY3!#<m;!#<h+f0O3Q3k!u75:!u73>!u<-!u73;!u<B!u7Z4!u<<!u7,Q1Fg03e3S7lQ22Q1FQ74Q!#>b~!#>bV!#>Z2Q78Q79Q!#>@-M!#>@%m!#>@87AQ!#=U3!#<}/7HQ7Jf5Q!#<$0!#;e2CQ!#;U$BQ7Pf@Q!#;H0!#4>+mQ!#:L8m!#:L%!#4l$g!s+$!#4&6M!#4&$MO4Q!#3z0!#3W0!|]$g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&wO2S7!$zM$xS7of0O3i2y2ms!s9$yg05dk!#Kt+Q1JQ!#<c&Q7XQ7YQ7ZQ7\Q2=Q!#:n?Q7^Q!#:81Q7`Q7aQ7bQ!#8n'!#8I@p+02ep,3HA8p+02a!%QI$:!wc$!#<d/p,2ni!#^}&!}zCp!}w~!}w<!$wq%5HartEp+02Mf7fl!#XW+:!#XW$7peS7qQ7p!#XZ/?O4S7r!#X]2OO4S7s!#X`2sO4S7t!#Xc~!#XcH!$L:%7u!#Xf%O!#Xf1Q!#Xf5S7v!#p`G!#yP3!#o9$a!#no/7w!#y[f!$D0-!%T\%2S7x!#nR$7y!#Y,&7z!#X`'7z!#kaHS7!$Vz'`f0Q1df1!$;4+f1Q6lO2S7|!#jh4S7}f0fV!{l%+035!#X\~!#X\pp+0!s'%]!$kM%g03gm!#Xj-!%%K+!|9%O5p,5Hheadp,3HzsQ!|+%!{t%!{d%!{T~!{TI7uQ!zwG!#`_k6w!zyE}Q!$Dm$66Q11Q2>O1O3!$Dd'S7~!zm,~!zmCS8!#`A&6zQ1Nf0Q2@!ze%MQ6{Q1Nf1!s8&!zj/S81!$%1'`O!$%1~!$%1of^p$1Df1!$3q$!$37'yQ1@!#kq6mf3O!#Bc~!#Bc~1QfK!#Bc$82!#Bc~3A!#Bc%@!#Bc?82!#Bc882!#BcIK!#Bc$K!#Bc~!#Bcm!s-$xf0O5g03j8S83!yt4nf4!yt~!yt~!yt%L!yt&4!yt~03B!yt&A!ytA4!yt:4!ytJL!yt%L!yt~!ytv1f0O!yL%F!s%$MQ7of0O1!#4z6o!$SG$!x=$0O2S85f2O5!sq&yO2!sm1n!si630f6O2Q85f3!s_,!#n@G!#o#&73f!%>H%!t4%!{^~!{^}O!{^&6!{^~03E!{^&D!{^A6!{^:6!{^JO!{^%O!{^~!{^o!zT72f8!zT%5O!$[i%!yn~!ynjB!yn6P!yn&7!yn~03F!yn&E!ynA7!yn:7!ynJP!yn%P!yn~!yn~!yn$3f9!#6/'1O2S88f6O5!#5FR!%L%$!zP~!zPjD!zP6R!zP&9!zP~03H!zP&G!zPA9!zP:9!zPJR!zP%R!zP~!zPp!yI~!yIjE!yI6S!yI&:!yI~03I!yI&H!yIA:!yI::!yIJS!yI%S!yI~!yIm!#4q67f=!#4q'5O2S8;f:!#4qT;!%L\,!zN~!zNdG!zN6U!zN&<!zN~03K!zN&J!zNA<!zN:<!zNJU!zN%U!zN~!zNg!y8~!y8bH!y86V!y8&=!y8~03L!y8&KQ7PfA!y89AQ8=!y82A!y8&=!y8&!sN&1JQ7d!s917@Q7fO4S8>!yU<V!yU%V!yU0A!tP&!$%l+A!$%l'AO2S8?!yq/!ys~!ysH!#5;6;fA!#5;'9O2S8@f>!#5;T?!#5;,!zx~!zx[J!zx6X!zx&A!zx~03N!zx&MQ7PfC!zx9CQ8A!zx2C!zx&A!ze/C!zx5C!zx'!zu<X!zu%X!zu0C!zu4C!zu+C!zp1!zr~!zrB!y\~!y\YK!y\6Y!y\&B!y\0@!y\rO!y\&NQ7PfD!y\9DQ8B!y\2D!y\&B!yI/D!y\5D!#5V+C!y_<Y!y_%Y!y_0D!y_4D!y_+DO2S8D!yb~!ybL!#5N6?fE!#5N'=O2S8EfB!#5NTC!#5N~!#5NL!zg2M!zg6[!zg&F!zg0B!zgrQ!zg&PQ7PfF!zg9FQ8F!zg2F!zg&F!zT/F!zg5F!#5EC[!zd%[!zd0F!zd4F!zd+F!#5E~!#5EF!yK~!yKPN!yK6\!yK&G!yK0Cf?!yKpR!yK&QQ7PfG!yK9GQ8G!yK2G!yK&G!y8/G!yK5G!#54+H!yN<\!yN%\!yN0G!yN4G!yN+GO2S8I!yQ~!yQD!#5+6CfI!#5+'AO2S8JfF!#5+TG!#5+~!#5+C!zV2P!zV6^!zV&K!zV0EfA!zVpT!zV&SQ7PfI!zV9IQ8K!zV2I!zV&K!zC/I!zV5I!#4{C^!zS%^!zS0I!zS4I!zS+I!#4{~!#4{>!y:~!y:GQ!y:6_!y:&L!y:0FfBf>!y:nU!y:&TQ7PfJ!y:9JQ8L!y:2!$}7$Q8L!y#/J!y:5J!#4j+M!y=<_!y=%_!y=0J!y=4J!y=+JO2S8N!y@~!y@<!#4b6GfM!#4b'EO2S8OfJ!#4bTK!#4b~!#4b:!zE2S!zE6a!zE&P!zE0HfDf@!zEnW!zE&VQ7PfL!zE9LQ8P!zE2L!zE&P!z2/L!zE5L!#4YCa!zB%a!zB0L!zB4L!zB+L!#4Y~!#4Y6!y%~!y%>T!y%6b!y%&Q!y%0IfEfA!y%,=!y%cX!y%&WQ7PfM!y%9MQ8Q!y%2M!y%&Q!xn/M!y%5M!#4H+R!y+<b!y+%b!y+0M!y+4M!y++MO2S8S!y/~!y/4!#4@6KfQ!#4@'IO2S8TfN!#4@TO!#4@~!#4@1!z42V!z46d!z4&U!z40KfGfC!z4,?!z4cZ!z4&YQ7PfO!z49OQ8U!z42O!z4&U!yy/O!z45O!#47Cd!z1%d!z10O!z14O!z1+O!#47~!#47-!xp~!xp5W!xp6e!xp&V!xp0LfHfD!xp,@f<!xpa[!xp&ZQ7PfP!xp9PQ8V!xp2P!xp&V!x]/P!xp5P!#3~+W!xs<e!xs%e!xs0P!xs4P!xs+PO2S8X!xv~!xv+!#3v6Of!%@7&F!#5X$YfR!#3vTS!#3v~!#3v$!y{2Y!y{6g!y{&Z!y{0NfJfF!y{,Bf>!y{a]!y{&\Q7PfR!y{9RQ8Z!y{2R!y{&Z!yh/R!y{5R!#3mCg!yx%g!yx0R!yx4R!yx+R!#3m~2p!#3ey!x_2Z!x_6h!x_&[!x_0OfKfG!x_,Cf?f;!x__^!x_&]Q7PfS!x_9SQ8[!x_2S!x_&[!xL/S!x_5S!#3\+\!xb<h!xb%h!xb0S!xb4S!xb+SO2S8]!xe~p!#3T6SfY!#3T'QO2S8^fV!#3TTW!#3T{!yj2\!yj6j!yj&_!yj0QfMfI!yj,EfAf=!yj_`!yj&_Q7PfU!yj9UQ8_!yj2U!yj&_!yW/U!yj5U!#3KCj!yg%j!yg0U!yg4U!yg+U!#3Kz!xN~]!xN6k!xN&`!xN0RfNfJ!xN,F!#8u%!xN\a!xN&`Q7PfV!xN9VQ8`!xN2!$lk$Q8`!x;/V!xN5V!#3:+a!xQ<k!xQ%k!xQ0V!xQ4V!xQ+VO2S8b!xTw!#326Wf]!#32'UO2S8cfZ!#32T[!#32r!yY2_!yY6m!yY&d!yY0TfPfL!yY,HfDf@f<!yY]c!yY&bQ7PfX!yY9XQ8d!yY2X!yY&!yF0X!yY5X!#3%Cm!yV%m!yV0X!yV4X!yV+X!#3%r!x=u`!x=6n!x=&e!x=0UfQfM!x=,I!#8B'!x=Zd!x=&cQ7PfY!x=9YQ8e!x=2Y!x=&e!x&/Y!x=5Y!~p,f!x@<n!x@%n!x@0Y!x@4Y!x@+YO2S8g!xCo!~h7[fa!~h+!t@$hf^!~hU_!~hj!yH2b!yH6!&=V%8i!yH0WfSfO!yH,KfG!#ER%!yHZf!yH&eQ7Pf[!yH9[Q8i!yH2[!yH&i!y5/[!yH5[!~_D!&FM$fp!yE0[!yE4[!yE+[!~_k!x+lc!x+6q!x+&j!x+0XfTfP!x+,L!#7g,!x+Xg!x+&fQ7Pf\!x+9\Q8j!x+2\!x+&j!wq/\!x+5\!~N,k!x/<q!x/%q!x/0\!x/4\!x/+\O2S8l!x2g!~F7_f!&;t&Ff]O2S8mfb!~FUc!~Fa!y72e!y76s!y7&n!y70ZfVfR!y7,NfJ!#DU'!y7Xi!y7&hQ7Pf^!y79^Q8n!y72^!y7&n!x|/^!y75^!~=Ds!y4%s!y40^!y44^!y4+^!~=c!wscf!ws6t!ws&o!ws0[fWfS!ws,O!#74-!wsWj!ws&iQ7Pf_!ws9_Q8o!ws2_!ws&o!w`/_!ws5_!~+,p!wv<t!wv%t!wv0_!wv4_!wv+_O2S8q!wy_!}|7cfi!}|+aO2S8rff!}|Ug!}|X!x~2h!x~6v!x~&s!x~0]fYfU!x~,QfM!#CX+!x~Wl!x~&kQ7Pfa!x~9aQ8s!x~2a!x~&s!xk/a!x~5a!}sDv!x{%v!x{0a!x{4a!x{+a!}s[!wbZi!wb6w!wb&t!wb0^fZfV!wb,R!#6Y-!wb76!wbBm!wb&lQ7Pfb!wb9bQ8t!wb2!'mh$Q8t!wO/b!wb5b!}b,u!we<w!we%w!we0b!we4b!we+bO2S8v!whW!}Z7gfm!}Z+eO2S8wfj!}ZUk!}ZO!xm2k!xm6y!xm&x!xm0`f\fX!xm,TfP!#B[+!xm78!xmBo!xm&nQ7Pfd!xm9dQ8x!xm2d!xm&x!xZ/d!xm5d!}QDy!xj%y!xj0d!xj4d!xj+d!}QS!wQQl!wQ6z!wQ&y!wQ0af]fY!wQ,U!#5~-!wQ79!wQ55!wQ-40!wQ&oQ7Pfe!wQ9eQ8y!wQ2e!wQ&y!w>/e!wQ5e!}@,z!wT<z!wT%z!wT0e!wT4e!wT+!|>${!wWO!}87kfq!}8+iO2S8|fn!}8Uo!}8F!x\2n!x\6|!x\&}!x\0cf_f[!x\,WfS!#A^+!x\7;!x\57!x\/2!x\%41Q7Pfg!x\9gQ8}!x\2g!x\&}!xI/g!x\5g!}/D|!xY%|!xY0g!xY4g!xY+g!}/K!w@Ho!w@6}!w@&~!w@0df`f\!w@,X!#5K-!w@7<!w@58f4!w@,3!w@&2Q7Pfh!w@9hQ8~!w@2h!w@&~!w,/h!w@5h!|v+90!wC<}!wC%}!wC0h!wC4h!wC+hO2S91!wFG!|n7ofu!|n+mO2S92fr!|nUs!|n=!xK2q!xK5p+01@!xN%93!xN0ffbf^!xN,ZfV!#@d+!xN7>!xN5:f6!xN,5!xN&4Q7Pfj!xN9jQ93!xN2j!xN%93!x;/j!xN5j!|hC!u`%1jO2!s0$!xQ0j!xQ4j!xQ+j!|nC!w8?r!w89A!w8&!%J[0gfcf_!w8,[!#4|-!w87?!w85;f7f3!w8'6!w8&5Q7Pfk!w89kQ9!%J[2k!w8&4!v}/k!w85k!w8GA!w8+A!w80k!w84k!w8+k!w8A!|X643fy!|X+qO2S95fv!|XUw!|X4!x=2t!x=9C!x=&!%G:0ifefa!x=,]fY!#?s+!x=7A!x=5=f9f5!x='8!x=&7Q7Pfm!x=9mQ9!%G:2!'Q4$Q96!x&/m!x=5m!#5w+7!x@?C!x@+C!x@0m!x@4m!x@+mO2S98!xC9!w,6u!w,9D!w,&!%=#0jfffb!w,,^!#4X-!w,7B!w,5>!#4X$!w,%9!w,&8Q7Pfn!w,9nQ9!%=#2n!w,&9!vr/n!w,5n!|DGD!w&+D!w&0n!w&4n!w&+n!|D9!|<77f}!|<+uO2fz!|9U{!%5l-!x%-w!x%9F!x%&!%;_0lfhfd!x%,`f\!#?,+!x%7D!x%5!#iS$4!x%%;!x%&:Q7Pfp!x%9pQ9!%;_2p!x%&:!wn/p!x%5p!|0,;!x+?F!x++F!x+0p!x+4p!x++pO2S9<!x/1!vt,x!vt9G!vt&!%1s0mfife!vt,a!#4$-!vt7E!vt5!#xs$5!vt%<!vt&;Q7Pfq!vt9qQ9=Q7Sf1p!&;ef!wc/!'\u$Q9!%2b/q!wc5q!wc,>!wc?G!wc+G!wc0q!wc4q!wc+qO2S9!%2h/!|d7;p+01B!|g+yO2f~!|gTp+01@!#9}-!sr$z!xn9I!xn$!xk0ofkfg!xk,cf_!#?-+!xk7G!xk5!#h0%!xk%>!xk&=Q7Pfs!xk06OQ1F!tg9!&F@%9@!tj0!~O$!tj,d!~O/!tj7H!tj5!#t|%!tj%?!tj&>Q7Pft!tj,!%_F&!y-$u!ta&!%l|%9AQ7Sf!zG$!zefS9B!zh,u!zh&!%2R/u!zh5u!zh,C!zh?K!zh+!%ld0u!zh4u!zh+uO2S9!%'z,S9E!zk9?!#4M$2S9FQ88p+01C!zjXDO:S9G!zm%!s+%i2z3m!&QZ%z!ul,tQ9@Q7Sf4p!#3$rt!w>&@!w'/t!w>5t!w>,H!w>?J!w>+J!w>0t!w>4t!w>+tO2S9I!#7c29BQ9E!wD19!&>`&!|F8L!~/5rfnfj!|C,ffb!#@q+!|C7J!|C5!#hU%!|C%!%t^%4@Q7Pfv!~/-!#CY%5Q!x='f0!vW&w!tl&!&:4$Q7Sf7!x3tx!x3%!t7%N!u}%!x&-x!x=5x!x=,J!x=?N!x=+N!x=0x!x=4x!x=+xO2S9K!x;1!tv%y!tv/O!tv4y!tv5y!tv,L!tv?O!tv+!%h]0y!tv4y!tv+yO2S9MO!#:3=C!{-%2!z4?P!z45vfrfn!z4,j!z6/!z47N!z45!#oe%!z4%!%l>%4DQ7Pfz!z43G!#4%WH!#;m,!wc%{!wc/Q!wc4|!wc5|!#H\FR!w`+!%^}0|!w`4|!w`+|O2S9N!yV/!t?%}!tR5}!y7,O!tU?S!tU+!%Z10}!tU4}!tU+}O2S9P!y5=G!{~%!y5@T!y55zfvfr!y5,n!y7/!y57R!y55!#\8%!y5%!%]h%4HQ7Pf~!y53K!y5XL!#Kh-RQ2!#[=$!wE4p+01A!xtGV!wE+!%PQ/!sf$!wH3!s;'!wK$!s3%2S9Q!x{2p+01B!tIGW!tI+W!tI3B!tI7B!tI/BO2S9R!xo;Kp!{=$!xo@X!xo5~fzfv!xo,r!xq/!xo7V!xo5!#TQ%!xo%M!xo&LQ7Pp+01C!xr3O!xrXP!xr7D!w9GZ!w9+Z!w93E!w97E!w9/EO2S9S!xZ+!t1:[!t1+[!t13F!t17F!t1/F!x?;Op!z`$!x?@\!x?4!w:$f~fz!xB,v!xD/!xB7Z!xB5!#Yo%!xB%!%Dz%4P!xB&G!xB3S!xBXT!xB/!vy:]!vy+]!vy3H!vy7I!vy/I!x#+!sJ0J!sJ/J!wC9Sp!yG$!wC@`!wC8G!wH&!wF,z!wH/!wF7^!wF5!#DF%!wF%!%51%4T!wF&K!wF3W!wFXX!wF/!v@0L!v@/M!v@9V!w[%!v@@c!v@8Jp+01Fp+01B!vC,}fyfufq!#XB%!vC6a!vC5!#X]%!vC%!%'+%4W!vC&N!vC3ZO5g03kYS9T!uC'!&HY/+01O!zC9!${P$S9U!s3$!zF,lo!&RI,46f6f2g03m;S9VQ!sS&Q7iQ2vQ2~!#@_%!&~R$`!t#&!$v\$S9Wf0O2Q1Nf0!s<$O2!'o?$fS9X!sV%!sd$f1O2S9Y!&Ea$1nO2O2S9ZQ3og03n]S9[f1O1!s5$40BS9\Q2vf1O2!s8%1aS9]Q2~f1O2g043BS9^!s5&!#:k%!&TS&p+01f!&TV$9_eS9`Q9_!&TV-p+01kO4S9a!&TY1p+02;O4S9b!&T\1p+02_O4S9c!&T_~!&T_G!tr$!&Tb$9d!&TU$!u,%!&Te/p+02=!&Th69e!'FJR!'F?+6_!'u60\O2S9fQ5XO3S9g!'FE%!s[3!'Fq'6^O1S9hO2S9i!sB'V!sc&j!sc+!'G$&!'G&:!'FM%2!'F]4`!'FI&!sU-!'Fc$!'GM6O4!'0tv6dQ5pQ7x!'mYG7xQ5}!'pi+!'pkb!'o7'oO3Q5pQ!'Go'!s}glQ5w!s}%!'shi!'s]$!'4='9k!'Hkl;Q60O1S9l!'Hc+9m!'4w+!'6;Vr!xE0S9n!xHH!vH'!'IA+!'ICN!s+$!'I;0!#6x$6l!'6E%f1f!#I<%`Q!'q>$3!#75%oO!'qA&4!'qA,!'q7'7O2S9!su&f5f6!st%6!sL$O!'I\>!'IbC+02B!%>6%fL!#?m&4\p+04dp+04lO!'o4$!&V`~!&V`iQ9ZeO3i2{2H!'b`${!s+$]g044jS9q!#;\,O3O8O<g046KS9!'Im01OO3p+03M!+]A0p+01P!+]F&!#?X/!%6X%9sO2S9t!#?Y$,!&ax$2lQ6OQ1pQ9s!x|+!w1%0!x^$f0!+K<$9!%wL&1!#;Y/e!#;Y%veQ9v!#;V2j!'Be3p+02:!'Bh3p+02^!'Bk~!'BkI!tl$!'Bn,!t|%!#;J3<!'Zk]!&i4>`O4S9!&i/`7xg048AS9x!#4g+!&i-%9y!#6bI!&iE,!#5-\!#81$7xQ63O3S9z!#:[G9zQ5pQ!tw+!#59$!#53L!#5&,!+R~$f2O3Q7!,6w$`f2Q1Qf3!{p&{!xR%9{f4!#4M5!#4;1!{j$p+02!&'7$fKp+04_O!tW%!#3|~!#3|j!'zU$9t!#Ii$cO6g048hS9|!#IP29W!#H9$!#IC$S9}!sG2!#H~%fO4Q!+YJ1!'zH$9~O3S:0!#4=,1pg04:KS:1Q:0!#3Z$Mg00@MS:!#mZ$!#I0&fO2O2O1Q:1Q9~!#:'$MQ:2!#J8/!%58$S:3!'U1$Nf!uF$h!s`&50O2f0!sZ+!wr%3O2S:4Q1N!'q$$!t2/4O2g047fS:5!t73!%&5$S:6!&Xe$Nf5!#IV$!t7'!#5Z/k!#5Z$:7eS:8Q:7!#5]120O4S:9!#5`5@O4S::!#5c5dO4S:;!#5f~!#5fK@!#J5$:<!#5i+@!#5i4B!#J56:=!#5l4g04;iS:>Q!+Ay&:?!wB$EQ1pQ5DQ1OO3O1!s6&1JQ1QQ3PQ5Dg04<JS:@!s^'O2Q5GO2O!+GJ%S:Ag04<gS:B!sH%Q3}Q5Jg04=NO2S:C!+D{%5DO2eO3S:DQ1MQ5HQ1NQ5G!sx&S:EQ6Gg04>4S:F!tp,GeS:HQ:GQ:!x=$G!#8p$!u++1m!,@w$:IO1S:J!y-+2H!u4&1mQ:@!s7&!vD$!vS&!s5%S:K!u>,Q:B!s@'Q!u'+!sL%LeS:!%WA%!w@%:K!zY$Q:!'ms&Q6GQ:Fp+02!'nJ$S:NeQ:Nf0Q50Q4~f9f0f1O2i2|1!+K>$|S:OQ4~Q5BpB1!s5$Pf:!'w/$:QQ5?f3!s`&?!s`%!s['R!s[$3!s['Sf@!s[&!#OS31!#O\9!#O#'9hO1S:UO2S:!+F#&9iQ5X!#Nk$!#Oa5!#ON/!+Fm'ZO1O2S:W!s]-!#O[B!'o_07!#O8,!s2-S:X!#O}+!#P'/7Q6`O4S:Yf7!s@4!'o|$5O2S:ZO4S:[!#PT5!sT-!s<9!sj$7O2S:\O4S:]!te/O4S:^!tG7!sq/!sg$6O2S:_!uU;!s$%!#?XC!s=8g04?XS:`!#>`UwQ9xQ5|!#=}&6S:a!'|kK9x!#?B%!'oM%w!#N`,hO1O2O3!s8&2>O2S:b!&{A+8!#Ou`!tJ%!#B4'!s%%4O1S:c!'O+%:!#R|J!vT:!#UtWc!#UtS!tu+O7O6!v2`:b!x80S:!'v\`!'wa%t!vdJ!'v{D!'v6,!w9n5t!#Z/Tr!w9-!#Tg+!#TkVi2}4__x5!s4$}i2~4__x!sT%~i304__!'JL$3!''?$!s%4:IQ6F!#;|&f!#GQ&!#:I'!#3y$g!#4l$h!#:6'!#Gx&6!#9x&f4!'%4$Nf3f7!#9t$F!sR07Q1OO3Q1`f6Q1df4!#B0%i!#Ms%b!t7%j!#V<%9O2S:!,/d'df7!sU&lf8!t4%8!t42!s+P!#V[7!s+$}!s+$~pB1130f0!#=?%!'9V$Q1f!#=@%!s6'!'yn%[!s:$f9fUfWp+04gp+04op+053p+05;O!#Ix$!#J8-<i312zhpB213!+8$$!#J8$?!s8%!#EV12!'QF%T!ur%T!s9$!#ES$ei322H!y@$32i332H3!s2$!'7m$[!s+$\!s+$X!s+$Y!s+$!#KY~!#KYX6GO4i342_H!zk$4i353Hxq!s3$5f1f0O2n2001!+<,$12!s/&Q:1!#nL8!%^/$S:m!s3$!#L/&:nf1O2e!s|%i362!t0&6g04ACS:oQ9}Q:0O2ef7O6f3f2O>!,Df2!#YL%Q!#Y/-O7p+03F!#Yv4Q!#Ys$7i!te&f!te&pf8f4g04R=S:q!+EA%!$h>/!uA%!,F37f2!s{$!v3$7!'>/&p+01i!t'&rO2O2i372lo!uT$7O2i382tp!s4$8O2i391O!s3$9Q2hQ:q!tGI!#\:&!tH/:3!#I^$!t5%!t/%!v6$!s|$!ssF!$&?$!sv,m!sv,!#Pl$:5Q2i!#N~&Q:pO2p+02mQ!#q%$!#pn$!#p[$!#pH~!#pHG9dQ!#obC7{Q7}f0p+02B!#_[&4`!'BU~!'BUp!#DT&O:!,Y_+!xF,!{a7O7g05QiS:sQ22Q:n!sH+R!'j]6[O1S:t!'kT%:uO2S:vQ5Pg04c<S:wg04d!,9V%!s%~!s%n:UO1S:x!uE%yO1!s$~!s$2S:zp,2jz!#Ll$:wO1O3S:{p,3Hzzf9f5Q:5Q!,5r':vQ43Q34Q:z!+lv$:|O1S:}O2S:~!}M$Q1`!#6X$:v!#Sw$!#XE0g!#XE$;0eQ;0g04\;S;1!t-&:~Q:3O2S;!sk'h!sk$S;3O2!tQ01QQ57!+eU$;4O2S;5!s_&6Q;3O2g05SRS;7Q;2Q;3Q!s<$Q46!#3o&`Q1pf!+MY$]!s4%Q1pg05DlS;8Q1`!#9>$O1i3:1ypB013:!sS%S;9Q:~Q;5Q48Q!#AZ41Q!t#0!s19Q!sS&3}!tC%EJ!tN+EmQ1Q!tK%S;:O4O2i3;1m!tP$;i3<1n!s1$<S;;Q:vQ:v!+~6%:vO2Q:}Q;4g05FQS;<!,#K0!,#E$!t]82{!,,>'f0O!#T[&]S;=Q:|Q;4!,$EJ:zQ57!sq&57O2Q3ZQ1O!s7&!wn%>OBO<OBS;?Q:3Q:3!u3'3O2O<Q;8Q;3O1O6!#l|2l!#l|7<!#l|7`!#l|~!#l|M<!#l|1<!#^94>!#l|S!+-E&!s%$!#Xg2VQ!$%+,!#Wj&S;@!#WkF!+vX1!s2+2!s2-!'X4-;A!'X4`!+st1VO2S;BO3S;C!+Fd0;D!#O}e!'X~+;E!#P$ew!sH'g04FJS;F!uv\!u|1:uO2O3S;G!s?'!s<$!|X$5|O3O3S;H!uE0Q!+5D95O6S;I!+H@V!s+$`!y|01`Q1Qf0!wj&Jf2O2S;KQ6mQ!+H-'3O2S;L!#7C+1Qf4!uD$Q;4O2Q1df5!#EE$;MO2f7O!+HGR`f0!#8Z$2CQ:vO2!#yw'C!#}z%Dp+04ap+04ep+04m!+HT~!+HTjO!wQ%!#L=$g04DfS;NQ:n!#<L$g05AiS;OQ:{O1O1S;PO3eO:!$H9+RQ:vQ:{O4g05T:S;Q!#Aa'S!#LT2:3p+01!%}r&Q:5g04geS;R!$?H&Q7\g05fLS;Sg05ALS;TQ1p!+e>+!+$&%Q7[O3Q5P!s}$OQ5[!~k%3S;UO3O1O4!sU21EQ6}!,ik+!s=&O2S;VO1g05gj!#re&!'~O0Q2fQ;V!+h}+!s_&!+d[$O2O3Q!u1,!#sI%f2O1Q;SQ!u/$f1Q!t`+!ym$i3=2bspB113=!yg$Zp,5Hpathp,4HmsgO4f:f6g04DFS;WQ2nQ3tQ2nQ;N!vj4rp+01i!vj'3rQ1dQ3mQ3rO2S;X!+fx%!,i>$!,l@%Q3s!so76p!$=M$!so%!,Pm'!vn$YQ1d!,Q`+!s9$ZQ;YO2S;[!#YN&f!}Z+!,R6/!t0+!vM%S;\O3S;]!#Q1$!#Aw&!,R-,Q;\O3!#:F$;]!,R++;^!#Cx-f!}{$1!~Z%_O2S;!#uD&!%la$S;a!#Cz'n!$1{%!#Cy1n!#Cy%beQ;b!#u=23!#=v7C!#=v7g!#=v~!#=vMC!#=v1C!#=v4E!#=vH:?Q:AQ:DQ:EQ!#s4-!+i<$Q!#rv-K!#rv2K!#rv0!s5%S;c!#rv3K!sZ$!#rd/;c!#rd$;c!#rd3L!sn&deQ;d!#rd$:OQ:PQ!#r;,:RQ:SQ:!#?}%!#9&0!s%-!#q;4!#@45!$ASA:^!#ok4!s+$6!#q5<;e!,81':[!#oW5:_O4S;f!#o-^Q!#n;J9y!#n;<2Q1;Q6gO1S;g!#nC/1UO2S;h!#nCM!#h`V7!,7E$!t@$7=O2S;i!#?DA9O6S;j!$Bfh!tE$;gO2S;kQ;B!$Bq$!tP,!t0_;h!#mw0;l!suai!'w>+9y!'w-$;m!twg!$Dj$!uk+S;n!sua|Q5}Q;k!su+o!su+!#F$]r!uq&7xQ5r!#Eb$p!u,$m!yDB:O6S;q!$Da-!#nxV!s+$}!s+$~pB013!#Qr$`i3>4__p!#a;$>!#45>!#nn'3Q1QQ:gf6!#5y,!$7L%f4O!'ZR$!#;;$6Q1VO2!'b|'pf8!$'4$;rQ1`f7Q1df6Q1j!#;v$s!s[$bf8O2S;t!#G?%:O2S;u!#<5+!sZ$!#nM&1df9!se&f?!$E}E!#nTU!#Gd$!s2$>!#Gj'TfX!#>G,!s3$1`fW!#>:%!#9N%T!#:|%q!s3/J!#HG'TfWfXf9fVp!'|H%4jp+052p+056p+05>O!#H#$!#o//p!#o%:!v?+QQ1dfPfQ!v?&p+02!+4R$!#?E&2M!sC%e!s`$2p!#n~~!#n~~!#D@5;ap+01!&/c&S;vf2Q;_O3eQ;NQ;v!#C8+!#Ch'2f1O4S;wO3S;x!#Da-Q;wO3Q;xO2S;yO3ei3?3Hx!#]]$?p!#]c,!#p<,12Z010121!s%%!sF$|Q3wp+01jO6O7g04f6S;zp+01SO1p,7MALLOCAQ2h!,,6-p!#mu$fO3S;{eQ;{!#Zl2n!#Ct7>!#Ct7b!#Ct~!#CtM>!#Ct1>!#Ct4@!#ZlZ!+'#U!+zQC!+cq-!+'T\pQ5o!$#d+!#7^H!#V<&6YQ1MQ6{!$Af$!+df&!~#%f2Q5nO!$F{<!+dd-4Fp+04N!#S5%!+di~!+dik5iFS;|Q31Q36!$b5$;}!|,0j!|,&~eQ;~Q;!,n2$6Q:!,J?%4FQ1RQ7CO1S<0O2!,g896Q4FQ4KQ:yQ<0!#dw%<0O2S<1O<Q41Q;}!ss&42O2S<!snC!,g\&O<f1O4S<3Q<2Q!$Dk$!$DX$!$DE~!$DEG:<Q!$C_6!+4_d!{oGmQ1!,y3%<!,Rq&S<5!#IvH!si/!wi%6!#IK+!,6kH!tH%7!+<R$<0O!+4c/f0Q4FfKO!+4]~!+4]nX!#^;&!s+$YO4g05k<S<!+l;$!#[\'!-Z;;!-IX=!$vj%!$vb+p,6cpc_ofQ3IO1!-9l-!s7$Q3ZQ6ZQ3!$CP$Q2hQ70Q7iQ9~!$wN-!s1'!,A|$5PQ2l!,G5-f0Q2=O4!$Q?$<9Q2hi3@1rn10113@00021012Z00S<:pB013@S<;!uW&2StQ76!$&4%!s%9EQ1:f7Q7B!,h8,!s+Di3A2a0!t<$A!sP<!tQ37i!sQ;S<<!vs0!sZ-!+c+'!v+%M!#a/$!sQ'f4Q2f!s3%f!{a$=O3S<>!sN&1:f1!$af$!#`X&0O1O2S<?O3S<@!#9/'!sD2A!s?'Q!s?-Q!-fD$!-f>'aO1S<BO2S<CO2S<DQ1Mg05lhS<EQ22f2!sa2!%-3$!%^01pQ43Q32Q75!#x]$S<FQ2!u8$Gg05nBS<HQ22f3!sr'1O!#_]$<I!$,p%=O2!-3I+!#Ff&!sT-!+la$<JQ!-2r+!sD-O2S<K!#w7%2Q9~O3S<!'+M'S<M!#<2$012ZO2i3B3a!+^W$3B!s;$w!,nV+3@S<NOHQ3kQ1p!{y1Q1p!z<@!s%e=Q1>Q76!z+-1pg04^RS<O!}m$O1Q!-~9,Q1@g05o_f6fWfPfVO4S<PQ!-UM\f3f6f5f7Q2hfWfUf4O@S<Q!z<&P!|e$S<R!wl,!#f7&!,WK$6z!yN$61@S<SQ22f=!#HF$g062YS<!%$I$f9!s;%!#7=&i3C1B!#G}%]00012013C13<i3D3pat!wY$D!#I_$<U!#P]&!$^k$fZO2!#4U3!x^%V!zR&1q!sQ&[O2!#Eo%OO3S<WQ1Cf=O1Q1Af8O1Q1Bf9O1Q!$l2%f;f!|d$XQ!-NJ%f<f@f`f=O5S<Y!zX$!s{$aO2g064:S<Z!sM%=!tL%[!-/A0!-T?$f>O2O2Q3ZO2Q4SO2S<\Q1`Q6Zg04ZZS<]!sL%?O2S<^O2S<_!{i%!|f&2nQ!-VY%f@O2S<`O2S<aO1!sE$!$Sd%1S<b!ta$5YS<cO2S<d!%-~&fAf@!v2$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!/&F$?O5S<e!%19IfD!#5p31@Q74Q!{D,!{N-M!u2+0Q1?Q5!#6^%!%Xh$g0679S<f!#oE$!{T0!{g_1O9S<g!#<-&!#7C-lfkfjfi!vW$!vG7JfIfKfH!#;X%<;Q<Nf4f3f0ORg068\S<h!t1&!yS&kO2fHfKg06:>S<if0O1O6S<j!#4V%xf1O5!#6[%5\Q2|O1S<k!yc+0O2S<l!s5+FO2O3S<m!$Ew'Q!yf'FO2S<nQ6ZO2!s:+!sc$oO!%es'pQ!/$T%!s@%!s5,!s}&q!sO&77g04Y<S<r!sT-sQ!s5'!sT&tQ1M!{g$!zs0!sR$uO2S<v!|%'!sC,!ts$wO2!{0+!|U$xg04i?S<y!x8'!$i;$<wQ<uQ2h!#?R/3Q<9Q2h!#?/6zO6!#8W&O2O2i3E3Σ!#8L$EO2i3F3cf!s5%Fi3G2!+o{$3G!#8[$f@O:S<{!#\bO!s+Vi3H2cfpB113Hi3I3PMc!s3$Ii3J2Σ!s2$J!s+$7i3K1!#wI$Ki3L1!sN%L!s+$;i3M2f!s8%Mi3N1F!s1$Ni3O2t6!s2$Oi3P2t5!s2$Pi3Q2t4!s2$Qi3R2t3!s2$Ri3S3s11!s3$Si3T3s10!s3$Ti3U2s9!s2$Ui3V2s8!s2$Vi3W2s7!s2$Wi3X2s!t<%Xi3Y2s!t<%Yi3Z2s!t<%Zi3[2s!t<%[pB112bi3\2a!sh%\i3]2a!sh%]i3^2a!sh%^i3_2a!sh%_i3`2a!sh%`i3a2a2!s2$ai3b2a!u1%b!s+$A!t-$ei3c2s!u<%ci3d2t!sV%di3e2t!sV%ei3f2t!sJ%!wR%8i3g2gp!s2$g!sn$_i3h2ra!s8$h!}_$1f0Q7Np,5HcpcmO6!#>4T!s%P!#>a6Q!#>\:Q<PQ<QQ<RQ<UQ<VQ!#;>:<XQ<YQ<[Q<\Q<_Q!#9,{Q7N!#9--|Q!|h~!|h&!wp$H!s+$I!s+$!|U&!s+$K!s+$!|K&!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!{H&!s2$\!s+$]!s+$^!s+$_!s+$!#hJ$!yn%!zv0!s2$!~1%d!s+$!s8%!z^&!s+$!zX&!s2$hg06;<S<}!%G9L!#=%jQ!#<|8!#<=7!%GU120!$~1$<~O2S=0!%G[+!%GL&!%G;4n!%G;3!$Ud/!&j[%!#<|5Q!#<w1Q=0!$5?+1[Q!#<y&!#<v5<kQ<lQ2~O3S=1!#<Y3p,!-q$$=2Q6ZO2S=3Q<oO2S=4!#<V+<pQ1tO3S=!sy'77Q!#<0+!sh+6O3S=7!#<6%!#;w%!#Cm+2S=8O2S=9Q!#;a22v!#;a%!#;;0S=:!#M{%E!s-&F!#;&-!%M'%bf0!%L42!'&B%=;O2S=<!%L:0Rp+01Np!%n'$!%L:%p!%LM'!%LD+!x'7i!%L@4e!%}{$p+04`p+04_p+01V!$Q}-lo!%NC-^p!%JN$!u0$g06<_S==!sZ$!u;$KQ=<Q:5Q2!$A,$!xW$7!u=$>g007:S=?O3Q3oQ1N!,~/&KO2S=@!y''<O2S=AO2S=BQ3o!$y@,qQ=@!->i%!${N%`Q<CQ=!,3#$=CO2!%6k%7:Q1p!tO%f0Q=?!$4a%1S=Dg06>CQ=>Q3yQ7:Q!%#x$!#ax~!#axZ8Q5;Q5<Q5!#b+<5NQ5:Q!-@[$!%5P3!$+s$!#b4'!-65]!-:u1;!s/-;!s57;Q!,D,&O1O1S=E!$T<7=FO2S=G!#c,&=H!tZA=GQ5}Q!-6],!#br:!~{'OQ!t0%IQ1NQ=F!-,B%f!-&Y$:S=!#aX$!sg%!#bB$!#bfLB!sb-!%3q~!%3q5!uS'7:O2Q1NQ7:!uP&S=KeO2O6Q9XQ=BQ=C!{r&1!$S~$Nf0!-0,/!#3l$l!#3l%!#ZN%!|4%!s_&=;!s_%Q1Jf0!sB'S=M!|B~!|Bc!%>cH!$P<,!$OID!$N[D!$N-p!#kkD}Q!%>-'!$-%TS=N!v#-!$LQ&;LQ1Nf4Q1Qf5!y$&OO!$L0MS=Pf0!$&W'G!$Kx%H!$Ks'ip+051O!-:V$!%=h~!%=hj=AQ3yQ=;!#8n~!#8n~!#8n46<Q!-Ag-p+02Jp+04[p!%ON'p+054!wk0!#5t~!#5t~Q=;!#5t$=;!->b+O6Q=@Q3yQ1J!xE~!xE~!xE7!#yAt;C!,-`21\O1O3S=Q!$>HI!#4{,!#?\]!%\V'=R!#5jF!-N71!,0EA=S!#:z%;JQ1^O2Q6{!yS+!%F{'!-KY8!se$T!%Y1&50!|D%!$t^-!|D~!|D{5F!#>#$!#?2'U!|?$O3O4O5Q:5!$~35VQ2hQ=<!$~3-Q3<!$pT$2jQ3;p+02n!s4$xQ3:p+02j!s4$zQ39p+02fQ:5!/<4%!-Nz&a!$vL'4Q3}Q1:Q7BO2g06?hS=V!#oa<Q<S!$[y%Z!#oJ$Q<!%p}'Σ!#o]0!#oX6pB013D!#J]'!#A0%!$|Q%1df0!#oR7!#AH&W!#AH~!#AH~!#AH'!s%%!%mQ::W!%la$=!s'$Y!$R5Aa!$Q{7!$QJ&5Q:ZO4f5!$kQ0!$RF&5!%Ar0!$kEfsQ9y!%i|%!$Q$$ZO2S=Z!#4yI!%ZK,!sH:!%i|D!%i?,!$1Q]!$K`&=Z!$S3'!$1NO!$O;$z!v+$!#Dl1!$KqZS=[Q!yY2!#v5$1jf2O2f3O2Q7|!s:$bf2O2Q9pQ1`f4Q1df5!$J?&`f5Q1d!$KQ$3{!$jY$O!$JGD!$J;=S=\!#@v%!/Am0!}z4p+02G!#AD'_!#F+1p,5HlenEO!#7{$!#F4~!#F4lp+01iO6!#4v0!#Y3%f0!#|u,=]!#4l&^Q:>!sP$!$_n-Q=L!$_l-!s5$!$_j&!s3,!$_e,!s;'Q:L!#Bd+1q!#Pu%!'ZL%=_!$_Y$=`!#B|%`!$D}/g06@IS=aQ!sN&Q1N!%UT%2S=b!s}$!s7%!s}'!'V4%=!$`j$S=d!$,t$=d!sZ$!s}-A0S=eQ!sN&Q:I!u[&:@!so&o!so&!/x},!sb,VS=gQ!sA'!sb+1qQ<~!s:%<~!v#,@!s<+!sJ%!#e:$1!t-&h!sA+!$d+$2!w<1p+023!$d+23!w@,!s5/!$d%13!wD7p+02!%sS$S=i!w9&i!w90Q=a!sK,Q!w'1p+025!sd&j!vx&j!vx0Q=e!sK,!vu/p+026!vj3Q=g!s>-!vg-p+027!s<$!s0$!vk-!s@,!sP,8!s6'f5!%\t$Q!-xL%!vD%:LeS=kO1S=!/~y'O!&-g'!sK&S=mf=Q!sL%n!sL,!%G1&!sL+o!$FO-2;!$FO$=peQ=!#5L1!#<&&6]!#;y$g06B<S=q!s1&eQ1pQ3z!%mA&=rQ!-Ix$!$gS$f!%$j&WQ!sX$Q=rQ!%Ya$O3O3!sz+!%Z9+!sL+9f!sl+5W!sZ+Q5RQ=XQ5ZO2S=s!v3$!$hR@6`!%%9-S=t!#=X':Z!%%_-O!$gi~!$giB<O2O3Q7x!$gQd!#JnH5w!#bH+!#=UB!ula!uf%9y!%r&$=u!uz=4O2S=vO3!$b}$!u}K!tK@7x!$gh/!#?9K!$hE/=w!#?/bxQ!|^2!$cQ0!%SA$5O2f2!$cX2!-9N%!%oL%!~b&!sc&Q=O!sd,6!#?x$!%Sy14!#;U%yQ=y!#?UZzf0f5f<p+02=f4f;f:f2fAp+04S!&%q/!$J$$Xi3i2H!v6$3ii3j2!-pt$3ji3k2q!s2%ki3l2H8!s2$li3m2H7!s2$mi3n2H6!s2$n!sh%p!$aZ+@i3o1q!s1$op!$ak?S={!#>k+p+04Zg04TES=|!#r>+p+04\O3g04UiS=}!s?1[O3f!#?L1!&]9%p+01W!%Tv$0!$EE$!/cZ,!%tO%!#DU$!#75%S=~Q1nO2Q=]O2O2S>0O!#hX+:5!s|,!'w?%=;!s}4Q=;O2S>!#xf'Q!#@^'1nO2S>!#sG-;!#:5+S>3O2S>4O2S>5O2fIQ:5Q1vQ>5p+04=Q:5Q>1Q>4!#OE~!#OE~!#OE'!#[h2!&%<a!$p='7xO3S>6!$p20!#3HG!s[%=uO!$UxH!#3?-S>7!#30,!y_%f1O2S>8Q6lO!$o?&!%'O$>9Q9{O2!}~;S>:!%PI$GQ1w!%PL'X!$_n~!$_np!zb$2Q>3!zb~!zb~!zb'!z_3!,r~bxQ!%gh0!#<uL64!&A+'!sf+!,s:I>;!zS,=!&&A%`Q1QQ3|Q1m!#:Z$!zG5S><f0Q1n!zD$p+04a!%Wb~!%WbpQ={!#`='!#Q2+!/u[/+01V!#a\$loO5e!#_G1f0Q!$N>%!$0N&>=!#8J+!{8~!{8~!{8[9n!zfI64!z[0S>>!z^K?!z^+!#60&@Q1`Q3|!#6%$A!z[7Bf0Q>=!z[%,6HceilE!z_~!z_t!zT+!yd%!$nE%4Q4Q!%Z4$>C!$U$$>D!}c&4T!#Vo$>E!/S>,>F!$mn8>CQ>E!/]2P4W!%UI%;>!/\u04XO<S>G!#gl~!#gl~!#gl'1!#go6!&UD5S>H!#gaH6`f6!#gU,!s2-S>If6!#h57!s<':_!#gz0f6!&V3%!#h'b|!#gx,!$4a$CO1S>J!yE%K!#h,I!#BEH>K!#:/1!s}`!%7K-!u7&TO2S>LQ5s!#Pd'S>M!t3C!%7%D!%6T,!u_I5|!#<h3O8O8S>N!%5fbQ!zc5!#PI$5O2S>O!#Db'6!#==$!#he$:iO2S>P!sC$bf6O2S>Q!$}y%8O2S>R!s]&5Q1OO2f6!#i,`!s+$~S>Sf0Q4@!$'--G!#3&+Tf@fF!$/}2!v2%!%Tw~!%TwmOQ1pQ3!#|m$`f0Q=2!#>/~!#>/~!#>/%!%<?;!%IK4=YO3S>T!#5_3UQ!%b\E!#5Z9!#5W2!#5M&!#5}/V!sX3!/+2'!#6l8:Z!t35!#a<L!%0[:2!#6f`7>O2S>W!#5Z&!%B&98O6O7Q!%HJj!#_m,66!/UN&SO2S>XO3S>YQ!s-%ZQ>W!%HfQ!/-hD!$>4D!#yPa!#8X%r!#ThPX!$0l0>[O!%F2m2`pB!%E|@MQ1MQ>Of6!#xy$!#My&l!s7$4!#7a$4Q9oO2S>\!#7a%5O2S>]Q>RQ1`f8!%F'$`Q3S!#7YG!#7_I!s+$!%Du+4ZQ3c!00;$Q1J!00<$!#7w,=2fEp!$<1&!#yk/4HcrE!&4P5!#H0~!#H0^6Zp+01g!#H0-!#Go%DQ<bO2S>^Q<c!wo+4DQ1R!#oo&>_!sA%!%yh<;9Q>^Q>_!%y>_;;Q4D!s%$IQ<b!tN'Q!%xLM;=!%/c'!sd'!%wX%!uB,`O<S>aOBQ<cQ<c!%9b&cO2S>bO<!#:u~!#:uz!w87pQ!#:L@!#HN%!%\9&:Z!&L>0!%v&2!#9u6!%\e$!%]J2!t,8!t3&\!%]k/>c!#tc0!#Ici!&J\K!#;-9;j!#9hF<4Q:d!$3v-7DO2S>!&J1+!tLC!#I/f!$3xb!#L#'d!#L#;!#J-H!$\$'!|r&eO3S>f!#XN1gO!%Y'u!{e<!#JU$6O2S>hQ1Mf8!#5/&2f7!%XW$O2Q>PQ>QQ:k!#J?&f9!#J>$!s6&6!uJ/i!%x;A!#9|S!%Wy&!0DB$!02Z,1J!0,^,!#:',<cQ4Df:fG!#:'5lv!#:'~!#:'k!#J~&f7Oh!$o|6!$p7~!$p7J!&oB$O2S>j!$p4Fq!$p4@^!$p4L>j!$p4,^!$p4'S>!+JB&!$p7$!$n$@f!/_/$3!vV~!vV4=hO2S>l!vLGo!vLA\!vL55f4!vL9l!vL-\!$sZ42!$sZ$!$sL$!$s#$!$rq$!$rT$!$r9>!%-t-4!%-t:!%-q0!wW%!%6cH1f3!{O8!/6z$7f!/6z+!uA$!&h3$b!s+$cf2O:f0!x>|!{Y{7f6!x3$!{1-4!wfi6!wfI!vF/1!vFL!%:E]2O9S>m!#3uE4!#3u'n!wBGr!wBA_!wB58f7!|O02!|O'n!|O-_!|O55!$}'-!%:d&1O2S>oQ2~!%|k'=3!%:S'!sC$pO!%:S5!s@$qQ1!'iS%!$}+%r!sC-rQ=!&^S%!%:63!sF$sO2S>tQ=8O2!y/7>s!y/37!y/G!}gK7!}g>;!}gA!1;u%!z:&3!z:~!z:+4O9S>u!z:F6!z:+v!z:Gt!z:Aa!z:5:f9!z:04!z:'!&:X,1a!z:57!z:74O2S>w!z::!sC$x!z:7!s@$y!z::!sC$z!z:=!sF${O2S>|!z:={!z:3:!z:H!uW45O2S>}!uW:!sC$~!uW75O2S?0!uW:!sC$1!uW=!sF$2O2S?3!uW<?2!uW3;!uWE!|iK;!|i>?!|iA!1D|%!vb07O2S?4!vb:8O2S?5!vb7!s@$6!vb:!sC$7!vb=!sF$!s'$9!vb=8!vb3>!vbF!u849O2S?:!u87!s@$;!u8:!sC$<!u8=!sF$=O2S?>!u8==!u83?!u8C!xrK?!xr>C!xrA!1J4%!vC0;O2S??!vC7<O2S?@!vC:!sC$A!vC=!sF$BO2S?C!vC=B!vC3B!vCD!tt4!wO$D!tt:!sC$E!tt=!sF$FO2S?G!tt=F!tt3C!ttA!x7KC!x7>G!x7A!1Na%!v#0?O2S?H!v#:@O2S?I!v#/<a!uh<<`!uh3F!uhB!t>4AO2S?J!w?=!sF$KO2S?L!w?=K!tU3G!tU?!w=KG!w=>K!w=A!1R<%!u`0CO2S?M!u`=DO2S?NO2S?O!u`=N!u`3J!u`@!t67EO2S?PO2S?Q!t6=P!t63K!t6=!vnKK!vn>O!vnA!1UH$!uA4GO2O2S?R!u><!sO'HO2S?S!uJ3N!uJ>!-zS%fI!#E1~!#E1&JO9S?T!#E1E!+3&&S?U!#E1Ep!'mO$!#E4=27!#E44PfO!#E4/J!#E4%?U!&Xf,7!#E44MfE!-w81!vLzKO9S?V!vLFM!vL+W!vLJL!vLA8!vL5QfP!vL0K!vL'W!vL-8!vL-S?!0<^$x!-zL-fJ!y}085fNO5S?Y!v{&!-zB2?X!s_+K!s_3OO5S?Z!s_'!}RKP!}R>T!}RAO!-zu,!x]wMO9S?[!x]FO!x]+\!x]JN!x]A:!x]5SfR!x]0M!x]'\!x]-:!x]-!wo+M!wo3QO5S?]!#;Z%!vVvNO9S?^!vVF!+8Q&S?_!vVJO!vVA;!vV5TfSf1!vV-!%Q3&?_!vV-;Q<if1!vV2N!vV18fRO5S?`!{?KT!{?>X!{?A!15@$!wawPO9S?a!waFR!wa+b!waJQ!waA=!wa5VfUf3!wa-P!wa'b!wa-=Q<if3!wa'!v1vQO9S?c!v1FS!v1+d!v1JR!v1A>!v15WfVf4!v1-Q!v1'd!v1->Q<if4O1!0-%+fR!zj1;fVO5S?!%xtI1fX!zj>\!zjA!,gX-!wbtSO9S?f!wbF!-n1$!++'-!w_@T!w_A@!w_5YfXf6!w_-T!%S\42!-iL$!tU&!wq%AQ<if7!wq0U!#C^0EQ1Ff8O2fYO5S?gQ!,,v@!s/~!s/5=Q1=!s/$>Q1>Q7!-{b&!#R>%!-]p7p+02j!|6+h!wU,!2+l$!w[%!2+r&!,x[&!wk:!%c956f5f4f3OOf2g06CFS?iQ7;O1S?jf1Q7Pf0!+a_21Cf1!#pe$!zE^hp,1cfmf0!#I;/n!#I;:Q!uo$!1^s0!'821fm!zt$f0Q?hQ7iO7Q1Mg04HRS?kQ22Q9~!sF&O4!&9{CoQ<=O3S?l!w`':f?Q<?O3S?mQ1MQ!&9H$<D!s+$EQ22f1!up&!&8m;<GQ!&8K$!&9?'!&8K&?!,h#%3=O2Q!&7V,?oO2S?!-$~&Z!s>'O!$JE&wO2i3p3fc!%~&$pO2i3q2F!s4%!-6U%3O!s-&P!s-&Q!s-&R!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&A!s-&d!s-&e!s-&f!#5vJ\!#5v=`!#5v@[O:f2Q!~-~!~-mM!~-9l!~-+q!~-`k!~-@Q!}y~RTfj!}y$o!}y2p!}y=q!}yDop+02Wf0Q?q!}y'Q!}t/W!}tHq!}t&rQ!|LA!zo$!sH&!|?~!|?<Q!z~~!z~jN!z~9m!z~+s!z~-B!z~Tl!z~~!z~Dk!z~$p!z~2q!z~=s!z~Dpp+02Xf0Q?s!z~8X!z~Hr!z~&t!z~~!z~e!#87J`!#87=d!#87@!20f$!|-~!|-dP!|-9o!|-+u!|--D!|-Tn!|-~!|-Dm!|-$r!|-2s!|-=u!|-Drp+02Zf0Q?u!|-8Z!|-Ht!|-&v!|-~!|-_!zm~!zmbQ!zm830!zm+w!zm-EfA!zmRo!zm~!zmDn!zm$s!zm2t!zm=w!zmDsp+02[f0Q?w!zm8[!zmHu!zm&x!zm~!zm]!#7mJd!#7m=h!#7m@c!#7m~!#7m>!{uCS!{u92!{u+y!{u-!,VH$!{uN21!{u~!{uDp!{u$u!{u2v!{u=y!{uDup+02]f0Q?y!{u8]!{uHw!{u&z!{u~!{uW!z\~!z\YT!z\9!$SC'?{!z\-!-o-,!z\J2!z\~!z\Dq!z\$v!z\2w!z\={!z\Dvp+02^f0Q?{!z\8^!z\Hx!z\&|!z\~!z\U!#7KJh!#7K=l!#7K@g!#7K~!#7K5!{dCV!{d95!{d+}!{d-!,\z$!{dO4!{d~!{dDs!{d$x!{d2y!{d=}!{dDxp+02`f0Q?}!{d8`!{dHz!{d&~!{d~!{dO!zK~!zKPW!zK9!$OC'@!&T\,!-r$-f?!zKH5!zK~!zKDt!zK$y!zK2z!zK<!ub$!zKAyp+02af0Q@0!zK8a!zKH{!zK%@1!wN':f@!#kK$@2Q?o!zN+!z`~!z`C!#7>Jl!#7>=p!#7>@k!#7>~!#7>+!{hCY!{h98!{h+3!{h-!,c`$!{h%A!{hH7!{h~!{hDv!{h${!{h2|!{h=3!{hD{p+02cf0Q@3!{h8c!{hH}!{h&!&^z':fB!{h&5!{h~!{hI!zO~!zOGZ!zO99!zO+6!zO-!-uL,fBf>!zOF8!zO~!zODw!zO$|!zO2}!zO=6!zOD|p+02df0Q@6!zO8d!zOH~!zO&!'4_':fC!zO&8!zO~!zOG!#71Jp!#71=t!#71@o!#71~!{WD\!{W9;!{W+9!{W-!,jX$!{W%!,^i$!{WC:!{W~!{WDy!{W$~!{W1p+01@!{Z=9!{ZD!{?$ff0Q@9!{Z8f!{ZGp+01A!{]&:!{],E!{]&;!{]~!{]A!zD~!zD>]!zD9<!zD+!&p/,!-xv-!-J}%!zDC;!zD~!zDDz!yQ$+01@!zG5A!zG=<!zGC!sy$p+02gf0Q@<!zJ8g!zJKB!zJ&=!zJ,F!zJ&>!zJ~!zJ?!#6yJt!#6y=x!#6y@s!#6yv!{RC_!{R9>!{R+?!{R-!,pg$!{R%!-YS&!{RA=!{R~!{RD|!{R'B!{R5!$hx;Q!uh$!{RDBp!1%<%@?!{R8i!{RKD!{R&@!{R,H!{R&A!{R~!{R9!z9~!z95`!z99?!z9+B!z9-!-|Z,!-kn'!z9A>!z9~!z9D}!z9'C!z95D!z9=B!z9GCp+02jf0Q@B!z98j!z9KE!z9&C!z9,I!z9&D!z9~!z97!#6]Jx!#6]=|!#6]@w!#6]m!{ACb!{A9A!{A+E!{A-!,u4$!{A%!-mx+!{A?@!{A~!{AC!#>#$!{D&E!{D5!$ug;Q!uk$!{DDEp+02lf0Q@E!{D8l!{DKG!{D&F!{D,K!{D&G!{D~!{D1!z'~!z'+c!z'9B!z'+H!z'-!/$A,!-p0,!z'?A!z'~!z'GA!z''F!z'5!${=;Q!uk$!z'DFp+02mf0Q@H!z'8m!z'KH!z'&I!z',L!z'&J!z'~!z'/!#6AJ|!#6A<!w5$!#6D@{!#6Dd!{6Ce!{69D!{6+K!{6-YfUfQ!{6&!-r@,!{6>C!{6~!{6GC!{6'H!{65I!{6=K!{6GHp+02of0Q@K!{68o!{6KJ!{6&L!{6,N!{6&M!{6~!{6%!yr~f!yr9E!yr+N!yr-!/+-,!/+'/!yr=D!yr~!yrGD!yr'I!yr5!%/_;Q!uk$!yrDIp+030f0Q@N!yr730!yrKK!yr&O!yr,O!yr&P!yr~013]!#5zIp+01A!#5}@E!#5}?p!-Eo$!#6$Y!{'Ch!{'9G!{'+Q!{'-\fXfT!{'&P!/:C/!{';F!{'~!{'GF!{''K!{'5L!{'=Q!{'GKp+032f0Q@Q!{'82!{'KM!{'&R!{',Q!{'&S!{'|!yaui!ya9H!ya+T!ya-!//y,!//v0!ya<G!ya~!yaGG!ya'L!ya5M!ya=T!yaGLp+033f0Q@T!ya83!yaKN!ya&U!ya,R!ya&V!yaz!#5^ME!#5^@I!#5^CD!#5^R!zrCk!zr9J!zr+!%:[,!-U$$!zr&S!/=lCp+02I!zr~!zrGI!zr'N!zr5O!zr=W!zrGNp+035f0Q@W!zr85!zrKP!zr&X!zr,T!zr&Y!zrt!yPll!yP9K!yP+Z!yP-!/3l,!/3i0f8!yP:J!yP~!yPGJ!yP'O!yP5P!yP=Z!yPGOp+036f0Q@Z!yP86!yPKQ!yP&[!yP,U!yP&\!yPr!#5<MI!#5<@M!#5<CH!#5<I!zaCn!za9!%Hh'@]!za-!-Dp$!za%V!/A=Cp+02L!za~!zaGL!za'Q!za5R!za=]!zaG!$<[$f0Q@]!za88!zaKS!za&^!za,W!za&_!zal!y?co!y?9N!y?+`!y?-!/7_,!/7\0f;!y?:M!y?57!y?~!y?4M!y?'R!y?5S!y?=`!y?GRp+039f0Q@`!y?89!y?KT!y?&a!y?,X!y?&b!y?j!#4rMM!#4r@Q!#4rCL!#4r@!zPC!/5G83!%MD'@c!zP-efaf]!zP&Y!/DfCp+02!%MZ4f9!zP~!zP4O!zP'T!zP5U!zP=c!zPGTp+03;f0Q@c!zP8;!zPKV!zP&d!zP,Z!zP&e!zPd!y-Z!/7=83Q!y-+f!y--!/;O,!/;L0f>!y-:P!y-5:f6!y-~!y-2P!y-'U!y-5V!y-=f!y-GUp+03<f0Q@f!y-8<!y-KW!y-&g!y-,[!y-&h!y-b!#4PMQ!#4P@U!#4PCP!#4P7!z?C!/9?83!%Rw'@i!z?-hfdf`!z?&\!/H7Cp+02!-f-5<f8!z?~!z?2R!z?'W!z?5X!z?=i!z?GWp+03>f0Q@i!z?8>!z?KY!z?&j!z?,]!z?&k!z?\!xuQ!/;/83!-kx&S@!&D%,!/?6-!/?30f!%TK92S!xu5!/?8$!xu~!xu/S!xu'X!xu5Y!xu=l!xuGXp+03?f0Q@l!xu8?!xuKZ!xu&m!xu,^!xu&n!xuZ!#4-MU!#4-@Y!#4-CT!#4--!z-C!/=483!%Ye&S@o!z--kfgfc!z-&_!/KTCp+02U!z-5!0+i$!z-~!z-/U!z-'Z!z-5[!z-=o!z-GZp+03Af0Q@o!z-8A!z-K\!z-&p!z-,`!z-&q!z-T!xdH!/>|83W!xd+r!xd-!/Br,!/Bo0fD!xd:!-rz5!/Bt'!xd~!xd+V!xd'[!xd5\!xd=r!xdG[p+03Bf0Q@r!xd8B!xdK]!xd&s!xd,a!xd&t!xdR!#3dMY!#3d@]!#3dCX!#3d$!yu@!/@'83Y!yu+!%G3-nfjff!yu&b!/NkCp+02X!yu5!0-/%!yu~!yu-X!yu']!yu5^!yu=u!yuG]p+03Df0Q@!%G?73D!yuK_!yu&v!yu,c!yu&w!yuL!xS?{!xS9Z!xS+x!xS-!/E[,!/EX0fG!xS:Y!xS5!/E]'f3!xS~!xS&Y!xS'^!xS5_!xS=x!xSG^p+03Ef0Q@x!xS8E!xSK`!xS&y!xS,d!xS&z!xSJ!#3BM]!#3B@a!#3BC!40d$!yd8}!yd9!/$f&S@!%;&-qfmfi!yd&e!/R,Cp+02[!yd5!#~U%OOf5!yd~!yd&[!yd'`!yd5a!yd={!ydG`p+03Gf0Q@!%;673G!ydKb!yd&|!yd,f!yd&}!ydD!xB6~!xB9]!xB+~!xB-!/FT,!/FQ0fJ!xB:\!xB5!/FV'f6Q?jf2!xB;2!xBg\!xB'a!xB5b!xB=~!xBGap+03Hf0Q@~!xB8H!xBKc!xB%A0!xB,g!xB%A1!xBB!~xNa!~xAe!~xD`!~x$!yS-p!/<s$!yV7_!yV'A!&#y,ftfpfl!yV&h!/VHCp+02!/0<5!#|'%OOf8Q?jf4!yV;4!yVg^!yV'c!yV5d!yV<!uk$!yVDcp+03Jf0QA2!yV8J!yVKe!yV&3!yV,i!yV&4!yV<!x40B!x49!/5K&SA5!x4-!+dR$!x4%i!#8&0!x4:_!x45!#ki%OOf9Q?jf5Q7Pf1!x465!x4g_!x4'df1!x43e!x4=5!x4Gdp+03Kf1QA5!x48Kf1!x4If!x4&!|n+:fj!x4&7Q!,7u0!x2+!~\Me!~\Ai!~\D!4ml$!yH+D!yH9!1<S$!&3N-fwfsfo!yE&k!/{t$!#E1&!yE:!/8L5!#y\%OOf;Q?jf7Q7Pf3!yE0!/c^<3!/:8&SA8!tf-xftf!&5<%!#SE$!#4=+!tf:b!tf5!#fO%OOf<Q?jf8Q7Pf4!tf,SA9Q1F!&5K&!~S$!&5N43d!tn+:!&5Q+3O!&Eb'!/=$'!/:=$!&B3/p+01hO5SA;!|?&;!|?ge!|?'j!&rI,!|?&k!|?<!uJ/f!uJ+!$}HGjp+03Qf7QA!$}H73Qf7!|TIl!|T&!$}H,p!|T&>Q!&2'78!v7&!&2'D!,E^'!&2'&A?!#Hp%!&2'0!}a5SA@!}dPk!}dAo!}dDjO:SA!'iP%i3r3HC'pB113ri3s4Haft!s4$si3t3m!39x$3t!ze/b!ze&A8!zP-NQ<iQA9!zQ3c!&=#4!}>,A:!}%-yfufq!}%&m!#920!}%:c!}%5!#92%OOf=Q?jf9Q7Pf5!~i-2p+01g!&v/%Cf:!{vgd!{v'if6!{v3j!{vHe!{v+!$vYGip+03Pf6QA!$vY73Pf6!{vIk!{v&!$vY,o!{v&D!{v97!{vL8!{v4E!{vJ!#?e%!#4\$A@QAAf0Q!,1^&!wsch!ws'mf:!ws3n!wsHi!ws+F!wsGmp+03Tf:QAF!ws8Tf:!wsI!&?p%AG!ws,s!ws&H!ws9;!wsL<!ws4I!wsJ!wXei!wX'n!&z},!wX&o!wXH!&G:'AJ!wXGnp+03Uf;QAJ!wX8Uf;!wXH20!wX&K!wX,t!wX&L!wX9<!wXL=!wX4M!wXH!#9>Mo!#9>?23!#9>CnO:f0!xlbk!xl&20f=!xl221!xlHl!#E++!xiC21p+03Xf>!sg0!&:a&!x{8Xf>!x{I3!x{&N!x{,w!x{&O!x{9?!x{L@!x{4P!x{I!u}:2p+03Yf?!u}0n!u}?Yf?!u}I4!u}&Q!u},x!u}&R!u}9@!u}LA!u}4S!u}F!{xM23!{xA7!{xC22O:f0!w984p+03[fA!w9/40!w9?\fB!w9I7!w9&T!w9,{!w9&U!w99C!w9LD!w94V!w9G!uA2]fC!uAI8!uA&W!uA,|!uA&X!uA9D!uALE!uA4Y!uAD!yRN7!yRA;!yRD!'@J$!vU/_fE!vUI;!vU&Z!vU+p!%Sx$!vX$[!vX9G!vXLH!vX4\!vXE!u,F<!u,&]!u,0A!u,&^!u,9H!u,LI!u,4_!u,B!x]N;!x]A?!x]D:!#31$!v;<>!v;&`!v;0!%`2%Aa!v;9J!v;LK!v;4b!v;<!tn8?!,qT+1O2O3SAc!tx0D!#5@$!t5-!sL%!$Ij$!,qQ-!,nm$Ae!s?&<JQ<C!&nM%E!ty3!uKAL!sP'2!uK'f!uK-!,p\;2!,ra&!,pY42!tj%!0Vg&2Q9~O3!v8-!yGM?!yGAC!yGD!'<k%!wN3A!wN,3!w$%hQ6O!tN/!sF+4O2SAi!sA/!'0&<p+02=O2SAjQ2hQ<:O6!#Co`2>!#Co&C!'#|,Q6Af!#ClG4?!#Cl8!z-,J!z-17!z-'k!z-4!sA$SAl!s?'Q!s?-!,vT$Am!zA2!sI3!zA=R!sP'8!zA'n!zAG8!zA=8!t}%o!zA8SAp!zDPE!zD=!0eo$!zA@D!&t=&i3u5Henv!,ak$ui3v3LK!,al$vi3w3ri!-s4$w!yxB<O2SAqQ2h!-%Q54Q!-%Q'!z;d=!z;'BfO!t965!t9,!z30>!z3CI!z316!z3'r!z34!sA$SAs!z346!xh'!z01P!sF2!z0=!zZ/!z0%t!z0=Am!yx6!{w&u!#5;:1MQAkQAp!y~i!#4>+;O2!z1G!#mp%!w7$L!w719!w7'v!w74:!uK%w!w74:!w79T!sF2!w7=U!sP';!w7'x!~AG;!#3d'y!wJ6;!t}%z!wJ8!uS4!sT&!,;f$NQAy!uC2U!tC2!uC=V!sP'<!uC'|!uCG<!#4^<<!tj%}!u@6!yWNI!yWG?!yWF!$uI%!v\/=!tp%~!y14>!y19X!sF2!vl=Y!sP'?!vl&B0!vlG?!y1'B1!vo6?!t}$B2!vo7!u8%B1!u$2Y!t$2!u$=!3r/&f@!u$'3!u$G@!xn=@!t}%4!t}4!xlNM!xlGC!xlFL!xl+!u1+A!xS9\!sF'B!vQC]!sP'C!vQ'5!vQGC!vQ=C!vQ%6!vQ5!tm+]!sm2!tm=^!sP'D!tm'7!tmGD!tm=D!tm%8!tm2!x>NQ!x>GG!x>F!$e1$!v1%_!tn'E!v1Ca!sP'G!v1'9!v1GG!v1=!5O@$B:!v13!tP;b!s_'H!tP';!tPGH!tP=H!tP%<!tP0!wYNU!wYGK!wYF!$\\$!ul8d!t{'J!ul'=!ul-!sY8e!sY'K!sY'>!sY'!vE=L!vE=!58+$B?!vE[Y!vEGO!vEFX!0ut3!uj+g!t{'M!uj'@!#8%%EQ!-D7-1O2O1SBAQ2=O3!sb&h!sb'NO1f1O4SBB!vF=P!vF=P!vF%C!vF[]!vFGS!vFF\!0oP1!uv-3!uv%D!uv/k!u7'QO1f4O4SBE!uv=S!uv=!+hb$BF!uv16OQ1:!#EI0!sO&G!s?$!$$v'2\!$$v>!#Jr-!$F{'B!%i#,p+023p+01op!/v[$KQ7A!0CJ$cp+01_p!$\g%1Wp+01Sp!%:J%1K!$%Q83!$GA4p!0Jp,fzOOfvQ?jfrQ!1$`12p+02`O5!$'v,2]!$3]44^!u=+IO2SB!+_?'4IQ<!%N,,BI!u[14p+02!uN$!$C1&1p!$;-%!/'L$\p!$l7%1Tp+01Pp!'Yu$!u[8]!u[8Hp+01Dp+01@f{OOfwQ?jfsQ7Pfo!u^-1!'c#Kp+02c!{DGY!{DFbO:SB!-05$s!$0B&x2e0pB013x!yg/[!ygK!0Th7!,1T$np!-a&$KQ7AQB!xl$bp!$V}%1Zp+01Vp!-$I1!w09[!w08!-$i+OOfuQ?jfqQ!13N1!ye$_!ye1\!ye&BH!$2]+4H!yM1!|&C!}J1T!}J%Lp!|>~!|>:1O6Q1M!-LX&!|<%!{gP!u@1U!u@%!tL$!{{~!{{;SBN!$GC$3DQ22QBNO2!,8:$QBN!wq$QBJO4O2QBKf0!uk/_!uk0!z]/!0X&726!zb,!u}7W!u}%!wy$fp!zu@!u}:_!u}8Jp!zu-OOfyQ?jfuQ!1-C11!uz/!uN;a!#5W'P!uQ17!zo,!uQ7X!uQ%Qp+0!$<^$!zo=!uQ:`!uQ8Kp!zo-OOfzQ?jfvQ7Pfr!xP1R!xB,!2Gb%!}E&PO2!xJ$!uqD!$HV&SBS!uq18!{H,!uq7Y!uq%!$6F%!{H@!uq:a!uq8!~V$!{H-OOf{Q?jfwQ!1,w11SBU!ut,U!ut0SO2O4!#8aMg!#8aF]!#8aE!6%/$!w8Ad!|S8:!|X,!w57[!w5%!|:$jp!|X@!w5:c!w58!#8x$p!|X+OOf}Q?jfyQ7Pfu!|V0!w2'!uN;!$@G'BW!uQ1;!|X,!uQ7\!uQ%!yG$kp!|X@!uQ:d!uQ8!#8r$p!|X+OOf~Q?jfzQ!1%P11!yR0W!yR$!5s$$!#Aa4!$Kt$SBYO2SBZO2Q1p!v5Bg!x]8=p+029p!,Z{$!v25^!v2%!uq$mp!$Cm%1ep!$b'%1]p+01Yp+01U!v2:f!v28Qp+01!s0$Ip+01EOOSB!}e$AQ?jf|Q7Pfx!v84f0O!4uT$1f0QBY!{&$O6!um6BZ!u[1<!#3N+!u[7]!u[%!uB$lp!#3N?!u[:e!u[8!#<A$p!#3N'O!xx$@Q?jf{Q7Pfw!xj5BY!xb&:Q?j!#J+1g!#CCJh!xX8>!~<,!u{7_!u{%!}{$!#Ci$p!~<;!u{:g!u{8!#D6,p+01!0w-$1Bf0f}Q7Pfy!#C^2kO5i3y1bpB013yf:Q7;g06DdSB_Q7:!,`6-4!/jW%B`eSBaQB`Q41!+'>3!vW$!~l%b!+'A$!5rU$BbO1SBcQ>_O2SBd!,8D8BbQB!+m7&BcO2SBeQ=8!+oL%!5hJG3!+o4%!+nS2>`OBSBfO!zX$OO4SBgQBd!/2z14mO4SBh!/2}45=O4SBi!/3$45aO4SBj!+nspe!vp435O2SBkO2SBlO1SB!5#N$O!vv$l!y^%n!+oSDe!#T0%UO2SBoO1SBp!sn-o!sn%q!+o{&yQ1YQ<BO2SBr!5b~+<BO!,mT$OQ<CO!+et%SBs!s/'t!5b~/<B!5b~3Bu!5b~/<CO2SBv!+fF,3SBw!/5Y45A!,V\%`!/5Y$5A!/5Y35!/Rr$O!+gY/!-1mRf<!0CX$BxQBsQ=Ji3z!5Ou&!,[c$zpB!-,_bi3{!sz'!,]C${!t$%i3|6cstr11!s6$|i3}!s6%!,]Q$}!sd$!+g]~!+g],i3~3LV!tG%~!s9$UQ=KeQ!~V%!|K%!|8%!{}%!{jrBmQ!{8FBpQ!zn+55Q=F!50'$=IQ4~!y0+!s='SByO2SBz!y40BrQBtQBuQ!z28B!z22B!z25D!z28!/Y[4>!tl+!-S;+Y!,^j$B{O1SB|!s<&=F!,e/&YQ:@!u3,}O2QBy!,xh1F!sL$CQ4{eSB!+N>%BzQ1NQBy!5k;&6GQ:F!sn+C0eQC0!/[;:5!,ya&!,v5+5M!,v515M!,g3&!ux%!s5%SC1!,v82!s@$!/[;1C!4zQ%C!,gx'!/[;&5N!sn&2eQC2!0Ny'<!0N?/C3Q:Pf=!}Y%C4!0Nh-B!sO15Q:SfC!sO&6Q4|f6!sO&G!sO/Q4~QBvpB1!s[$7fH!sX$QBs!/\?A!,sA'!,s8+iO3Q5X!,s]-!0Nd$:xO2Q:VO3Q!,s92SC8!+~o7:X!+~d+!0M|42Q:Z!+}Q$SC9!-20?7Q;fO4SC:!+~p8!sR2:]!0M94!,tD~1pQ5l!0LD>1;Q1gO1SC;O!/]/$!0LAO!,#RZ!-@A$!/;g'7SC<!+~1C!u|:!0P0U66!0P02C=!vjI=G!vj366!vj-!0P0'!,u6O!s=9=H!,%;`|Q5p!w%,!sr+=RO8SC>!teE!0N'D!,>Af!0MY,!,w++SC?!,&-~!,&-/!,wO'2Q!0KV+SC@!,&:%Nf1!#81%SCAQB{!0LK+CB!#9B4f8!,wK$SCC!-+d+IQ4~Q>O!s]'D!s>&;rQ;sQ;tQ;uQ;r!#:x-!s+/SCE!sA;!,&nUBz!#9T%Y!#9x$B}!#9U%!s6&!,Ns+5YQByf<fAfBfKp+07op+087p+08;p+08C!/[B/!wg%BpB!/[B'!#Bi$<!s8-!#C5$!/[T&!vY%ByQ1OO3!/[/$mp!,xe8!/[Ad!-Jy,!#D4%|p!#Cr~!#Cr7p!#Ck-!#@&%qQ7:!#@>$!u}$O3!$ww/2f!#Ry8!#VQ&7;!#VQ42p!5@2$!#YX%6Z!t6$`Q1dQ=2f0O!/0X'p+02hO2SC!#wm&1p+02[Q3S!#W#&!s\'Q3S!s]1gO2SCGO2fZ!$DYa!$s#&2mfz!$DY5`Q!$DY8i!$DY8!tA'!sy%nf{!sy6a!sy,SCH!s|0j!s|57Q1MQ2j!s+$!5g@$l!5hP&t!#T8-j!#Bs$0120QC!1F`%!6j89!s[,iO2SCI!sS,!6j45!+lk&!sU&O3!#U^+CIO2Q34Q!6iW'CHO!$VE,!$38Oo!#euFe!#euEn!$Y^%!wM,30f}!wM6c!xH:l!wJ]mO2SCJ!wM+!tB5d!xi/K!wkJlO2SCL!wkLl!wk2LO2SCM!wn1K!wn2!uUIn!yy-!uR5e!uR/N!uR?CJ!uCLm!uC2JO2SCO!uC1N!z1Y33!z1Gi!z1E3!,2U$!v_E31O2SCP!vb>h!vb/Q!y6I30O2SCR!vqK30!vq2R!}{3Q!y14!uJ?2!y'@i!uG/S!y'@P!u8L1!u82PO2SCT!u;1S!y%X7!y%Gm!y%F!$lK$!vW@4O2SCU!vZ>k!vZ,!vW@U!vWL4!vW2UO2SCV!vW0!tU5l!tU-!y,1!t]8Bk!t]L5!t]'Bl!tRBm!tR5!xDN;!xDGq!xDF!,%J$!}GD7!uN$!uzI8!wY1!sl-8O2O2SCW!v9Bp!v96!tII9!tI<9!sl$!tFAq!tF3!wWN?!wWGu!wWF>!wW+!ubB;!ub<<!w,%X!ueBt!ue3!4|e%pp!#?K%Bp+01P!s`6u!#5Y-Y!#?Q-5!$bN4fAO8!$@^,!53M$2SCZ!19B3CY!~u$!sR%CZQ!/RF%nO1SC[f1!sV4!tg5x!#3f-SC\!$D-N3F!x1G|!x1FEO:SC]!#P\$!$D1$C[Q7i!u6Fv!u61^O3!sdOw!sd1_O3Q3k!sd&C[!vj%!68L&Q6Fn1!68B5!u<$WQ6GQC\f!688$Q6HQC]!/0z$!60W2!68$$nQC[Q1`Q;Z!#E3$!$Ou&CZf1!u9+5PQ2nf!67B$!uBE~!uB/!sj24f3!sjG!#|,$!sm16MQC[!s%&!v-$QC[!68B$!v+2!67?3nf!68=$!tEHA!tE/f!68m%C[f4!sq%!0u\,JQ3qO4SC`Q3wO3SCa!ts+!vt%!ts%2n!694Hnf!694$!tsHB!ts0!69d&nf6!1C~,!#Q'$+01BO1!$KL+!s7'2=O2O4!wd%2nf7!s_7C!s_3C!s_-!|+%2nf8!sa7D!sa3D!tB/6O!vh/!sL-E!s]3E!s]+Q2n!wP&9QCaO3SCb!#3u+!vSHG!yg1SCcQ!6zx-2!1j&%!#92O!$WnFp+01L!#4&ETO:i406Hpi_lopB1140i414HHB2!s4$!5aY%!sW$Z!v&&8!v&$f0QCbQ6O!|+$a!z@$!v8PH!}h3!0Rw5!w[-I!wl3I!xK-!vbUV!vbJM!vbFUO:!vX%!vP'012VQ!xX1!uI7H!uI3H!uI5g050USCd!#Go@Q!#KH+SCe!w69I!#<s-fO3!sr'l!/|T6p+01J!sW$SCg!sZ&h!sZ,!tN3S!tN,f1!5g}&pB112]SCi!u<%nSCj!u<AR!#Z^-h!tpFK!yY/!s|;TO2SCk!tm;f0O3i425lemm!xG$42g051_SC!tu$CeQCfO3fLO2QCif0Q6Ng0000SCmQ1E!sH$gQ6N!6N<%!6G^$hO3Q9X!sE&6N!sE23vO3Q3}!s4%O2!{c$2i436Hlive2pB214!6O2&6B!u?/PO2O3Q!xy&!$[36!v1$!yY&SCn!$[94!sG&O!$pf'SCo!$^4%n!tA%f0!/{@$Cp!t-:MO!$\>:!sD&!t',!xx5qO2Q!xs&!u6;L!t-@L!t-/!u0+!t{<N!ss@N!t{?f0!yH%42QCl!t3$!vH%ffO2QCqf0QC`g0543SCrO!0Hq&Cn!0D$+C`!$j<$!~a-C`O3!wP5!$9'-5T!$9'$CseSCtQCs!$9'/CkO2SCu!#Hu@!wM$!{~-2SCvO2SCwO!$9S&CuO1SCxQ1QQ!7+z$CvO1SCyO2SCzO2SC{!$9f8CuQCx!$9f%CxO2QCwQCz!7+wP4JQCvQCy!sm'yO2OBO<fGO4SC|QC{!$;l93U!#Kj$}!$;l-C}O1SC~!$;l$D0!u+:}QC~!t='~O2SD1!$;l%!$;#%3=O4SD2QD0!$;#15[O4SD3!$;#5kO4SD!0G%56OO4SD5!$;#~!v'$c!v'$D6O1SD7Q!$:4'D!%0@$D8!$2j7!yG?`!yG0D9O1SD:!t#-9!t#%;!$;k9p!27T%D<O1SD=!s_-!%%P$D>!$3~%!$3H?6!-kO%D?Q!$3K&60!$3K362!$3K5SD@!0f'L67!$1n368!$1n168!$1n/!s5&SDAO!$1n1!s@$!$1n1DA!$1n$DA!$1n269!sn&BeQDB!0f'D!$1>'D!$1g/DCQC7fE!$1g$DDQBs!}0,1!1mT:!-|>$`!$-fD!0\iV!-jg$!1kZ'SDE!-&zF9yQ!-y>$!-=`,O7SDF!$#s'DF!$#bT!v&0!#7?$>8!-Me%Q1Qf2f3O2f0!#6z$!sE%9!1Kl$!sE$3f4O2f1!yy0!#}w7f0Q3pQ1JQ2=!#7|+2<O1f`!1lc/!#}+T!#:i42!%H?'!2;{$!7DH$!sD/O!0Y`'!#}KF!$B_N44!$B7$!#@&$!wI$!#}O~!#}O@i454Hbd0pB214!w+%!0Ep%i463Dp!us$46!#>L6J!va?1J!va%g06FGSDG!-x;$5>p!1z\$Qp+05!5,n%DHQ7Sp+04>p!6$TgDIp+04!/~4$!-y/%!#>I$!t<%!,PD%f0O2SD!1fK%DKQ1QQDJQ43Q;O!t]&?!t]hO!%Pj$DL!{g$+06!%_{/3Yp+05@p!1=o$!#`V,!5%Z%DMO2SDNQ7i!$u<$!-Sp&DM!}F$`f!/f<%!0yo$!}f$1SDO!#A:/U!#A:$DPeSDQQDP!#>Q%C}!#A/DN!#:f0RO2SD!7C>%C~!#A#+DRO1SDTO2SDUO2SDV!#>y>D1QDSQDU!#@wSDRQD!7CK&DT!#@w%HO4SDWQDV!#@w:V!#=r$X!#@w-DXO1SDY!#@w%Z!t|9DXQDY!t='YO2SD[!#@w1>O4SD\QDZ!#@w2\O4SD]!#@w5lO4SD^!#@w5PO4SD_!#@w~!v'$d!v'%`O1SDaQ!#?=+`!zb%b!#@w8!{x+T!{xjSDcO!7?l,DcO1O2!#B1Ab!zI1dO1SDe!sj-d!u9%f!#B1=GO2SDgO1SDh!s_-g!s_%i!#B1G!#Ac$SDjQ!#B1'2!#B144!#B17k!-k7A5O!$Iq/!-sqT!$EL9>>!-YK:4O6SDl!$A<,!-s{J!s+$`SDm!$>~,!/1u+3{!#>/$f2O2Q!-t-6!$<g$SDn!%AO%eQ19fVO2SDoQ1Q!#5X$6:!#5X%p!#7;/e!zAhSDq!#7>$O2QDo!t<$fU!/+M/!uw%!-AMR!#=y'7!#=y$3pB2147p!#>#~!#>#Ip!#=w,!$mx%DNO2p+05SO6Q6GO;i483HyqpB0148i492!s2&9g06GmSDr!xV,DJ!/Gc+!#:y%B012]!#=z+O3eO7!1<b+eQDHQDIO4g06IJSDs!%mw$5?p!1`=$JQ7d!#kT$p+01PQCrQ!#T_$!#Q|$!#P^$!#PK$!#P8$!#O}qD7Q!#ON7D:Q!#Ne3D=Q!#N@CD?Q!#MZ7!~O4!~I7!/kq-!$P>B!-`x-!0d}G!#sO$!0di%1JO1SD!77k$!{_HSDu!s/$!$D|?!{R~!{RU6OQ2{!1\+A!s%~!s%~Q3YQ:z!0/l6!s$~!s$DSDvQ2!$kx$Q!-QR$f0O1O2Q!'#p'<SDw!~<&!-b5'!sO$QDvO1SDxO2SDyQ1WO2SDzQ1`Q7@!s4&{!-b3@DyQ7@!-b3b1JQ1J!-a?&JO2SD|QDxQ7?!-b9QDvQ7!7hA&7?O2O<OBQ1WQ1W!t''!uI$}O<SD~!#5>~!#5>~!#5>~!#5>+!-\$07?O2SE0O3SE1Q5pQ;C!#5WM!#@1$!si%2Q;J!#5c&Q!#5\OE!#U_$!#5\~!#5\i!-}9'1`QDy!};$SE!#IK%dO1g06K1SE5!6>08!6RK4!6>@fOHO6p+03oO<!#>_+!#>B%O4Q!#>Z'!#Ru%7@Q7f!#>Z+QQCrQ!#R#$!#O_$!#NA$!#N-$!#Ms$!#M`qDaQ!#M1:!#Kw=a!#Kw/E6O1SE!#h',E!#h'$E8!#Kw=FO2SE9O1SE!#gc,E!#gc$E;!#KwG!7MV%!#Kt'1!#Kt43!#Kt5!#@H~!#@H+E1!#@HOQE2!}dZ!}X%!#@B~!#@Bug06LSSE=g06M3SE>O1!#<F+7@!#<F7E?!|$&!#<F'!sO$QE!8^h&61O1SE@O1SEAO1SEBO1SECO2SED!#:,$EE!s_+g06NTSEFQ1OQEAO2SEGO2SEH!sO&I!#<y@EDQEH!#<yb7@Q7!7}1&7@O2QECQEG!#<vQEB!sZ&1p!s],E=!sL/!se$Q!ua$!0Ej']g06O1QEAQEA!tQ&EAO2O<!#=^,D}O<SEJ!#47~!#47FE7Q!#3N3E:Q!#3%&g06O^!x4,KQ3!8o?$N!s:,L!#ae$QEGQEA!%gm&1`QEA!/Fu$EM!sG,1O!$EG$SEN!s5$p!#41A3!#4113!#4145!#41Y!/+~/!#Y#T!#qP9!#Y>9Dl!#5&@!/jR%m!y@'SEO!-x,+!/5<VEOQ5p!/kK,;I!-xx0!#AiDE1Q7x!/40%C!$vx+!#[$KpB!/1+3!yR$!6w2%pf1!yE-EMf!%s8%!#IH$Qf1!#BF%P!#s4$Qf1!1oq$EQ!#rj;!1N0,!t/$<!z,$QELf<Q1Jf=!#rh-!$ns$!#7k%!#8'$!#Z=/SE!#6f$!$oZ;i4:3z!7_c$4:i4;3H!s3&!#CF~!#CF]!#7v-E!#mp%!#CX%S!#CX$fO1SETg06P@!6k1KEU!#Bm$l!#Bm-!3}i+!#Bm'Ap!2,$%Q:{!#Bm+RQCr!#n,/V!#n,$EVeSEWQE!#k_&DX!#n,DO!#Ai0XO2SEY!yg%DY!#n,+EXO1SEZO2SE[O2SE\!#l/>D[QEYQE[!#n,SEXQEZ!#8G&Z!#n,%IO4SE]QE\!#n,:W!#5p$^!#n,-E^O1SE_!#n,$E`!t|9E^QE!8+w&E_O2!#n&1?O4SEaQE`!#n&2]O4SEb!#n&5mO4SEc!#n&5QO4SEd!#n&~!v$$e!v$%eO1SEfQ!#F=+e!#F=$g!#Q;6eQ!#l/3DhQ!#kbCDjQ!#j|HQ!#F1c;G!#F1P1Qf0Q:uO2SEh!#F;Yi!s/$!#F;~!#F;p!~T%!#EX$:~!#D\%jQ1`Q;5!s4&k!#Dj@!282$;?!#BD/lQ!}/%!{l%!{Y%!{F%!{3rEfQ!z\~!z\z!2-]$!#XXRQEhQ;4O2SEm!#XY\n!s/$!#XY~!#XYu:~!#<#%o!#y;$QQ:vQ;P!#<>'pep+03_!#;Y-h!2+e+6QbSEqp+05Bp+01i!&^+&p+01Sg06SWSErO6Q!1a$$iO1Q:5!%~l$p+01j!$/M,PO1frO4!&2n$!sC6Q!&#a'rO2O1SEsO4fm!$+4%2=Q1p!sa,k!sa-Q!&'N$!x^$1fyQEsfnO6O4!2+-%!tT9p+06m!$,u/]p+05D!t'&!3,v15!5sl%EtO2SEuQ7iQ5[g05WVSEv!&x?$Y!tw&EtQ1pQ9u!t]%SEw!#>p/Y!#>p%xeQEx!#<G:!%8{$Ey!#?+DR!#?+0zO2SE{!#<{+yO1SE|!#?4,zO1SE}O2SE~O2SF!$F69EyQE|!#=6&|O2QE{QE~!#?<TzQE}!sm'}!#?<%LO4QF0!up;Z!up$F1!#?9-F1O1SF2!#?9$F!8F79F1QF!8T%&F2!#?93BO4QF3!#?62`!1h0660!1h066T!1h0r!#?,5h!ut%4!$+_-F4!$+_$!#_xQe!y/0F5!sy05!$,Z%!#_r:JO2SF6!sY06!sY%!#_lE5!#Ra15!#Ra47!#_l]1!0%atrQ9x!/Gt,F!$+RTSF!#[B'EQ1pf0f1O3SF9!$+@7SF:f!30}%6=fSO!0c~4!$&iYp!$&Y~!$&Y\Eu!$&Y$WO6Q1pQ:1Q5[QEvO1f0!1#3$!6nE']SF;O<!&w76!#7C4!sj&O7Q!7ah&+03Y!%lwI5Z!%lw6!7$Z$lp+02h!%lw5p+01RO1!&6r%p+02\p+02Xp+02Tp+02Pp+02Lp+02H!%lw84Y!%lw62Dp+02@p!%qE'OOp!,i_$;p+020!3W~%l!%C%-SF<!v4$fb!%Cu/3YQ6t!uz06q!sN$!}t$!sZ&O5Q!7SwC!$i'4_!$i'IV!$i'EZ!tq6^O1!ww?[!ww81p!7_K&i!ww:S!ww'ap+02]p+02Yp!6}=&Qp+02!wI$!'bf94Z!ww8Ep+02Ap!%xs'!ww%5!ww&1!ww&!&6W/!uO$!'_X&7!+V9I!s/y!&F$%Ff?!w1&!vR$g04_mSF=O2SF!'0?/5!1;M%F?!wD/!,aS$!w;/Q6[O2SF@!,2E&!+O&$Q7F!ss+Q1J!#ac$F!s'$B!w22jQ7L!sR,7KQFA!7OB/FC!wK+!4ZN$f0!w?%!3z9%2AQ7Pf>!w<-3Q1!3wI&>QF?!$;]%Vp!4%1r!-b[%F?!&R3%!t@&1JQ7U!#yc?!ze+cO1!#ykp!tW0!3z<&FD!s<$!3k94JQ7!4Rm&SF!{D$=f>!v]&j!#Gj$!s8&!3z3$>O2SF!61-1!~=$!4w1B!68Wc!s-&!6ri3p+03^g06UMSFGf!7HV,!#3T7!&Bc73!u]$np!7s{$!#3T7T!#3T&bp+02^p+02Zp+02Vp!7wJ&Np!+_Z$!#3T7!&Bv72Fp+02Bp!&#o'!{;%6!#3T%2!#3T%!&@T,!7Hs,!uT8]!uT83p!7If&k!uT:U!uT'cp!0l;%2[p+02Wp+02Sp+02!th$!&Bs94!&Bs72Gp+02Cp+02?p+02;!uT%7!uT&3!uT&!&@e,!uM$!7I3~!7I3U!#613!#5y1!0jd%FH!#5y;!#5n6!#5X3mQ7LQ!#5=;!6gN%2D!#5=@!$[h&Yp!#5=zH!#5=[f!#5=w!#5,'!#4i$@!#4i3!s8%!#4_~!#4_NSFI!#4b$SFJ!$x9&2yg06W3!#Bt+!vt$!7Jw~!7JwA8G!7Jw'8Cp+03\p+05!2Z~$!7Jz6!#3K-p+04H!7K5&!zAa!#4n8p!#4RD!t9-+04\!t&/!#4C5p!&J#0f!3ah&1tQ!#au%df0Q!9nT,!wz$1SF!%iN$!/B3&!vF$O2p+03LO6f;f9ff!#[D/]!#[D$FLeSFMQFL!#XU:!0`U$FN!#[GDV!#U>0OO2SFP!#Y1+NO1SFQ!#[G+FOO1SFRO2SFSO2SFT!#YD9NQFQ!#YD&QO2QFPQFS!#[GSFOQFR!sm'R!#[G%PO4SFUQFT!us;^!us%V!#[J/VO1SFW!#[J%X!u+:VQF!$D^&FW!#[J3FO4SFYQFX!#[M2dO4SFZ!#[P54O4SF[!#[S5XO4SF\!#[V~!v$$l!v$%]O1SF^!#Z',!&B5$F_!#[\Si!yD1`O1SF!$cb,F!$cb$Fb!#[b=NO2SFcO1SFd!s_-!9RI$Fe!#[hG!$z#%Ff!#[k+9!#[k4;!$aO6Fg!#[nG!34@+6A!%t=&8_!#Y`~!#Y`~!#Y`D!%vW'?!7PG%f8f7Q!#3i$!|z%!{_%!{L%!{9%!z~rF^Q!zO8FaQ!yf4FdQ!yADFfQ!x[J80Q!7Mc+8JO!2@+-!#_6~!#_6~!#_68!x?~!x?~!x?S!&&F5!3^`>!1+0'Y!%H[%!1AR@!&5]%!1AW@6`!1AW$a!s,%!sD2!s613!&7M'O!1AdgrQ;h!$9}$>L!&0H2!$o3:w!&5{Y!&1uC}Q;h!#|U'!$p#87O6!0JGg>L!40R'!0YP-6gO2SFh!0YP-!t;fFh!40hT!4/4D!7\hH!1Ts'!2h|0!&3m]!&3a7!$Z\$f4!$sb%!1Sd$6o!0Ih+f5Q5nO2Q!3WW'Qf!#qr%5yO2Q>R!sW%!4-b$1^!#<z2!s+>!&2rB!2Yn'!&2L,6A!%2r,9O1f`p!&ad%8Jp+08Rp+08[p+08kO!#7R$!#p@~!#p@~!#p@?!'D$0!#Z4'Q1N!s91!wW&efhp$1L!7_w@+03[!#m-8_!t&%!#Y^~!#Y^o!1p:%Fi!#Y^`k!#Y^?!7IX%2B!#Y^@i!#Y^%Wp!#Y^zi!#Y^[d!#Y^~!#Y^&>!#Y^3>!#Y^~!#Y^S!s-$xf0O5!/fF&p+03\!{p9`!{p~!{pw!1O5%Fj!{pal!{p@G!{p&C!{pAj!{p&X!{p|j!{p\e!{p~!{p+?!{p4?!{p~!{p\1f!7ct2FJf!7ct-+03]!|,9a!|,$!7cy?FI!sn/^!sn9b!sn'!7d0S1p+03c!$#kIZ!$#kA!7dt~!7dtZ!~PB6!2={%Fk!~Pao!~P@J!~P&F!~PAk!~P&[!~P|k!~P\h!~P~!~P+B!~P4B!~P~!~PU!}A/`!}A9d!}A'!7fu~!7fuV!{o+@!{o9!1`X%Fl!{o`50!{o@!7QH%2G!{oAl!{o&\!{o|l!{o\i!{o~!{o+C!{o4C!{o~!{oaa!{o9e!{o%!7hlM1p+03g!#:&I^!#:&B!7iX~!7iXS!}3+B!}39!4P+%Fm!}3a2!}3@!4~J%2I!}3Am!}3&^!}3|m!}3\k!}3~!}3+E!}34E!}3~!}3V!{;~!{;XC!{;9!9Wp%Fn!{;a3!{;@!7U^%2J!{;An!{;&_!{;|n!{;\l!{;~!{;+F!{;4F!{;~!{;S!#9F-e!#9F8!90U$!7mAN1p+03k!#9FIb!#9FB!7n,~!7n,S!}1+E!}19!/5`$SFo!}1a5!}1@P!}1&L!}1Ao!}1&a!}1|o!}1\n!}1~!}1+H!}14H!}1~!}1M!{&~!{&PF!{&97!{&&p!{&a6!{&@!5;R%2MQ7Pf?!{&9?QFp!{&&b!{&t?!{&&p!{&/?!{&Oo!$Q[}?!5Bq1!{7%If?!{72!s8%!$Q<$!7qP1!{>~!{>8!#9A-i!#9A8m!#9A$!7qGM1p+03o!#9AIf!#9AB!7r3~!7r3J!}4+H!}49!/7_$SFq!}4a8!}4@S!}4&OQ!7yu>Fq!}4&d!}4t!7zg%Fq!{[/A!}4N21!}4x!7{u'!}#%K!7{V0!s8+!7{L7!|x~!|x'!zq~!zqGI!zq3D!#8r0>!zdS9!zd@!7]E%2PQ7PfB!zd9BQDpQDq!yr/!4N3$QD!#8$/B!yrO2!#8$}B!#8$7LfB!z#2!s8%!#8$$B!#8$~!#8$<!#7x-m!#7x74!%Dv$!7sqN1p+043!#7xIj!#7xB!7t]~!7t]A!{|+K!#7o8!/8Y$SFr!|10@!|1S;!|1@V!|1&RQ!7|6>Fr!#7o%g!#7osD!#7o%r!{J/D!|{O4!#7oxC!|n0N!7}o0!s8+!7}e7!|g~!z`~!z`>L!z`9=!z`&!6dC0Af=!z`Q<!z`@!7`W%2SQ7PfE!z`9EQFs!z`&h!z`t!:zq%F!6e4/E!z`O5!#8]}E!#8]7OfE!zm2!s8%!#8]$E!#8]~!#8]4!#8U,41!#8U8!%5X$!7wBN1p+047!#8UIn!#8UB!7x-~!7x-8!|j+N!|j9!+kx$SF!6iK0!-H\$!|jN>!|j@Y!|j&UQ!8#N>Ft!|j&j!|jt!8$@%F!6j</G!|jO7!#8LxH!|]0Q!8%/0!s8+!8$}7!|Vv!zO~!zO5O!zO9!6W:%Fu!zO0!6jn$!zON?!zO@!7d[%2VQ7PfH!zO9HQFu!zO&k!zOtH!zO&u!zO/H!zOO8!#8;}H!#8;7RfH!z\2!s8%!#8;$H!#8;~!#8;+!#83-5!#8389!#83$!7zkM1p+04;!#83H22!#83B!7{W~!7{W/!|Y+Q!|Y9!/;|$SFv!|Y0!8&g-!|YHA!|Y@\!|Y&XQ!8&f>Fv!|Y&m!|Yt!8'X%Fv!{$/J!|YO:!#8&xM!|L0T!8+G0!s8+!8+=7!|En!z>~!z>+R!z>9!6^\%Fw!z>0!0B6,QF@!7b{+!z><B!z>@!7h_%2YQ7PfK!z>9KQFw!z>&n!z>tK!z>&w!z>/K!z>O;!#7q}K!#7q7UfK!zK2!s8%!#7q$K!#7q~!7~7,+049!#7i8=!#7i$!7~<M1p+04?!#7iI6!#7iB!8#$~Q!|H/T!|H9!/=Z$SF!7,B0!8-#-F@!7eY+!|H<D!|H@_!|H&[Q!8,~>Fx!|H%50!|Ht!8-p%F!7-3/M!|HO=!#7`xR!|;0W!8/_0!s8+!8/U7!|4f!z,~U!z,9!6e{%F!7/v0!0BC,QF@!7g8+!z,<E!z,@!7lc%2\Q7PfN!z,9NQFy!z,&1!z,t!+^Z%F!70g/N!z,O>!#7O}N!#7O7XfN!z:2!s8%!#7O$N!#7Ox!#7G-=!#7G8A!#7G$!8%eM1p+04C!#7GI:!#7GB!8&Qy!|7+W!|79!/?2$SFz!|70!81?-F@!7in+!|7<G!|7@b!|7&^Q!81>>Fz!|7&3!|7t!820%Fz!z^/P!|7O@!#7>xW!|&0Z!82w0!s8+!82m7!{{^!ytuX!yt9!6lD$SF{!yt0!0B;,QF@!7kM+!yt<H!yt@!7pg%2_Q7PfQ!yt9QQF{!yt&4!ytt!<78$QF{!yt/Q!ytOA!#7,}Q!#7,7[fQ!z%2!s8%!#7,$Q!#7,p!#6}-A!#6}8E!#6}$!8,6M1p+04G!#6}I>!#6}B!8,zp!{~+Z!{~9!6qx%F|!{~0!84W-F@!7n'+!{~<J!{~@e!{~&aQ!84V>F|!{~&6!{~t!85H%F|!zM/S!{~OC!#6tx\!{q0]!8670!s8+!86,7!{jV!ycl[!yc9!9_e%F!7J+0!0Av,QF@!7ob+!yc<K!yc@!7tk%2bQ7PfT!yc9TQF}!yc&7!yctT!yc&!7Ju/T!ycOD!#6c}T!#6c7^fT!yp2!s8%!#6c$T!#6ch!#6[-E!#6[8I!#6[$!80_M1p+04K!#6[IB!#6[B!81Kg!{m+]!{m9!/B:$SF!7NY0!87o-F@!7r@+!{m<M!{m@h!{m&dQ!87n>F~!{m&9!{mt!3@G%F!7OJ/V!{mOF!#6Rxa!{`0`!89O0!s8+!89E7!{YN!yRc^!yR9!9fH%G0!yR0!0AG,QF@!8+,,!yR;N!yR@!7xo%2eQ7PfW!yR9WQG0!yR&:!yRt!3Gq$QG0!yR/W!yROG!#6A}W!#6A7afW!y_2!s8%!#6A$W!#6A`!#69-I!#698M!#69$!840M1p+04O!#69IF!#69B!84t^!{\+`!{\9!/Cj$SG1!{\0!8;/-F@!/m],!{\;P!{\@k!{\&gQ!8;->G1!{\&<!{\t!8;x%G1!z'/Y!{\OI!#60xf!{O0c!8<g0!s8+!8<]7!{HF!yAZa!yA9!9g#%G2!yA0!0@j,QF@!8/g-!yA:Q!yA@!7|s%2hQ7PfZ!yA9ZQG2!yA&=!yAt!+4x$QG!709/Z!yAOJ!#5w}Z!#5w7dfZ!yN2!s8%!#5w$Z!#5wX!#5o-M!#5o8Q!#5o$!87YM1p+04S!#5oIJ!#5oB!88EU!{K+c!{K9!'`{%G!7f{0!8>G-F@!0'&/!{K9S!{K@n!{K&jQ!8>F>G3!{K&?!{Kt!2d,%G!7gl/\!{KOL!#5fxk!{>0f!8@#0!s8+!8?u7!{7>!y0Qd!y09!'e/%G!7hs0!0@+,QF@!0&Q/5!y08T!y0@!8$w%2kQ7Pf]!y09]QG4!y0&@!y0t!&/;$QG!7id/]!y0OM!#5U}]!#5U7gf]!y=2!s8%!#5U$]!#5UP!#5M-Q!#5M8!%cK$!8;&N1p+04W!#5MIN!#5MB!8;nL!{:+f!{:9!/Fr$SG5!{:0!8A_-F@!0&q3!{:5V!{:?31!{:&mQ!8A^>G5!{:&B!{:t!2hz%G5!ya/_!{:OO!#5Dxp!{,0i!8C?0!s8+!8C57!z~6!xwHg!xw9!9gd%G!7qi0!0?@,QF@!0&@3!xw5W!xw34!xw/!8+{%2nQ7Pf`!xw9`QG6!xw&C!xwt!4Aw%G!7rZ/`!xwOP!#53}`!#537jf`!y+2!s8%!#53$`!#53H!#5'-U!#5'8Y!#5'$!8>SM1p+04[!#5'IR!#5'B!8??C!{%+i!{%9!&cL$SG7!{%0!8Dw-F@!0&`3!{%5Y!{%36!{%/4!{%%30Q!8Dv>G7!{%&E!{%t!8Eh%G7!yP/b!{%OR!#4zxu!zt0l!8FW0!s8+!8FM7!zm-!xf?j!xf9!9g0%G!;76/!0>T-QF@!0&/3!xf5Z!xf37f3!xf,!80|%31Q7Pfc!xf9cQG8!xf&F!xftc!xf&8!xf/c!xfOS!#4i}c!#4i7mfc!xs2!s8%!#4i$c!#4i@!#4a-!&l784!&l7$!8A|N1p+04!&l'I2!&l'B!8Bh;!zp+l!zp9!&]%$SG!8'?0!8H7-F@!0&O3!zp5\!zp39f5!zp,7!zp&3Q!8H6>G9!zp&H!zpte!zp&!8+0/e!zpOU!#4Xxz!zc0o!8Io0!s8+!8Ie7!8:=/!xU+m!xU9!9fT%G!8'k0!0=h,QF@!0%v3!xU5]!xU3!8>E$!xU&!84t%34Q7Pff!xU9fQG:!xU&I!xUtf!xU&!8+\/f!xUOV!#4G}f!#4G630ff!xb1!s8&!#4G$f!#4G8!#4?-!%yO84!%yO$!8EMN1p+04!%xWI2!%xWC!8F91!z_+o!z_9!-$m$SG;!z_0!8KO-F@!0&>3!z_5_!z_3!0&:$!z_&:!z_&6Q!8KN>G;!z_&K!z_th!z_&;!y-/h!z_OX!z_x!8MN'!zR%2!8M/0!s8+!8L}2!xD,p!xD9!9ex%G!:E{0!0<|,QF@!0%e3!xD5`!xD3!8As-3!88i%37Q7Pfi!xD9iQG<!xD&L!xDti!xD&!;IZ/i!xDOY!#3}}i!#3}73fi!xQ2!s8%!#3}$i!xV3!#3u+!%rJ84!%rJ$!8HjN1p+04!%rJI2!%rJC!8IV/!zQ$r!zQ9!7cH4!8N[/F@!0&,3!zN5b!zN3!0&%'p+03=!zN&9Q!8NZ3!/Qv-!tf2!9az%G!8>/0!08n,QF@!/~23!ti5c!ti3!8A|-3!88A%3:Q7Pf!'3~,!&1#&!yG$m!t`&!7N8%G>!|G&P!|GjSG?!|J,!8L1%G>!zq/m!|JO]!#5hx7!|=07!8Lr0!s8+!8Lh-SG@!|91!%i=84iO1O2SGAQ88!8HmL!|<$!%i@I2!%i@C{O:SG!<\A+000i4<3ms!+n\$<!wP,lQG=!xm&Op!#66rl!xj&=!xj/l!xjO\!#66}l!#6676fl!xw2!s8%!#66$!#rj1Q1MQG?QG@!y+1GA!#4Q$!~g9f!#4O4!8Rf-F@!0&y3!~d5e!~d3!0&u'p!;-N$!s-$<Q!-Q'2!zN$!y/'f!88s&!81,%6!-5e$!x}&R!x}tp!x}%!t:%!-1G%!wV-p!y/O`!~sy;!xz0:!8O]0!s8+!8OS-!uU,q!uU/i!uU4q!uUOa!uUy!%\a/3;!8MO0!s8+!8ME+!{=/!%e?84!%e?$!{U>j!{U5!03O,QF@!/yy3!{U5i!{U3!8AM-3D!{U&@Q!-HS1!8O'M1p+04!%f|I2!%f|Bp!8Oo1!y6%s!y6/k!y64t!y6O!&Vex9!%@Z/3>!8G]0!s8+!8GS+!u4,u!u4O!&P%x9!%T6/3?!8N'0!s8+!8My&!{B/!%\a851!{BCn!{B5!8Ij-F@!8Ij3!{B5!'913!8B[-!:yY'DQ!8Ii:!{EL5!%^II2j!{EFD!{E-!xp%w!xpOg!xpyJ!xp0B!8JF0!s8+!8J<&!sY$L!sY0C!8I%0!s8+!8Hw$!yI-5!%QU855!yIB72!yI5!8I#-F@!8I#3!yI461!yI3!8Bo-!:kw'HQ!8H~_!yI$!%S=I2n!yIFH!yI4{!#B`7F!8Hk0!s8+!8Ha$!sQ0G!8Gg0!s8+9P!ws1!%E=859!wsC6!ws5!8Ge-F@!8Ge3!ws5!&0/3!8As-3!&0/%3LQ!8Gd_!ws$!%F}I32!wsF!8HP/!w5'I!#:w$!w81Jp!8GW%9Q!wd&!s@'Kp!8FN%9R!wS/!%9#85=!wSC:!wS5!8FI-F@!8FI3!wS5!%rd3!8A+-!:Q''P!8FHc!wV$!%:jI36!wVF!8G4/!w#'M!#70$3Q9S!w#/<!w#9@!w#C=!w#4p!-n6&!w&,!8=H'faf]!w&8!%e{3!#a6%!w&%!:GT&S!w&&F!w&3RO5Q9|QFE!'X:1!#At%!-[<27!,`Z&!-[a$!=L{26XTSGC!w+%1O3O3SGD!xQ$p!8mf$p!7Ns4!t7;!1rh'GE!t:7Q!t5%7!t5%!4~'&!7sO1!s{4@!s{+!&88&1Q:1!t&:8O1O3f1O2Q:1QFEf2!7sZ,!7sN'!t14!1eP'GG!t1E;!t1$4O2g05NS!sK:<!sK$5Q1JQ3qf0g052ASGH!sA$QC`QCrO3O6!7V6,J!7tY'Q3q!tQ'!7u/-J!80b+7@!sG&!6~^07E!'HP$GIeSGJQGI!'E[95EO2SGKO2SGL!'HSC3>!'B5/GMO2SGNO!'F:&GLO1SGO!'HS+GMO1SGPO2SGQO2SGR!'FM8GLQG!7?}&GOO2QGNQGQ!'HSSGMQGP!sm'P!'HS$p+029O4SGSQGR!uy;FO2SGTO2SGU!'HY-GUO1SGV!'HY$GW!u2:UQGV!tC'VO2SGX!'H\04nO4SGYQGW!'H\17LO4SG!'H\57\O4SG!'H\58@O4SG!'H\~!v-%T!{e%]O1SG!'H\,G!'H\$G!'H\S3Q!yM1`O1SG!'H\,G!'H\$G!'H\=36O2SGcO1SG!'H\,G!'H\$G!'H\G7a!'H\$G!'H\+7a!'H\37c!'H\6Gg!,F8L7!5HG%!,F8,7iQ!,F807!5G@&!tC&!s5%SGh!,F82!s@$!,F81GhO2SGiQ1NQGh!sn'!,F;&7j!sq&jeQGj!,F;JDCQC7Q!,E{-!+#aT!7k\P!8@qH!+QV+7SGk!7oH,!t;w!+bW'O7SGlO6!':HH!#4I&MQ>@!#:T$;!6xF$!7jb+MQ1`!53&%Gm!5fl$EP!sJ0!s++!'9G'f0ffQ1Jf`!'O25!,E|N!#9&-\!#9&$\!#9&'!6xCp!+df~!+df_GO4!#>@%6O2ei4=2Hn!sH$=pB0135!s+$4f1f!7hw9!sL-6Q:oQFEQGDO2ef6O6Q7hQ!#AY-O3p+08!0++&5Cp+03Qp+01H!#A#+QG!2&&,p+02Cf0f3f2O<!-B82!sf$!sa<O7!++p/!sU&!tB1!2&e$O2!t$4Dp+01I!#A`+QGF!t$?D!s''3R!s_&!07]%!#IVLE!#IVI<!#IVEV!-A435Fp+01K!uG&:O1QGG!uG?G!s''3Up!/_g+!#D2%!%fF$O!0$O%!8^M/!w#'Vp+01MQFE!x4+T!'dz+FKp+09V!'d],5C!+2:$3O6f<f8Q9!%'Z$@Q7i!#<i-CO2SGn!-+@,!s8%o!#H3%!,;X'!,6$,!~'%QCmQ9ZQ3oQ!8]|'Q9\QGKf1O2SGp!s6$]!t#/EO2SGqf1O2Q9^Q!s0%O2SGrO2SGs!sx&!sr%GsQ9XQGpQGr!7m1+7!7n/+!,j$%;\!uA/GO2SG!4&S&`f1!7yZ'Q;:!#H#$!|`$!/OO&ZQ1J!7n6-!,m=&!'}Q+f0O4QGT!#;Q+J!5v<+1Q!v2&!t$/Q1V!6=r%!,km$GK!sb/1O!5O/&W!sY$+01e!#Gh/F!#Gh%ueQGu!#Dj%GU!#GKD?!#@|0vO2SG!,fW%GV!#GC,vO1SGxO2SGyO2SGz!#E7>GXQGwQGy!#G;TvQG!,g6&Gx!#G;+:O4QGz!#G8/GtO2SG{!#G%/{O1SG|!#G%%}!tp:{QG!+G'&G|O2SG~!#G%1oO4QG}!#F~2M!+E'67]!+E'68A!+E'~!+E'$5UO2SH0O2SH1!+CX-H!#iM$!#FrR!+K70H2!sy02!sy%!#Fl;7O2SH3!sY03!sY%!#FfEb!+E-07b!#Fc4d!+E-~!+E-6G!7Cs+Gk!#B7ZE!#hU'!#A}'Q!u<0!#At-UQ1JfT!'j$~!'j$~!'j$D!'_p%3O3O3i4>3Hy0pB014>i4?2!s2&?Q9qQGnQ!#96%!8\5$!/F],!#?E$MO3Q!7x-$!#c=$Wp+01N!+W~$p+01_f=f9!7V|+:~!,:_$H4Q!,<3$:vO2SH5O2SH6Q50Q!#Vm$;1QH!,`p&;5!sY&7QH5O2Q;7QH4QH5Q!s7$!+a,JJQ1JQD|!7nV$H5O1O6Q!#U-$!#Se$!#SR$!#S?$!#S+qG^Q!#RU7GaQ!#Ql3GdQ!#QGCGfQGg!+a4e!,ltV!+aK$!5'P,!+yd?1!+iV/!+azF!xa%Em!#@0$`QE2QEh!}]&!+a~R!s+$!+a{~!+a{r!7Dy&FE!+aq%!7gK0!|d&O4Q;Qp+03Xp+01O!}-%1_f>f:Q!7cu1FEQ3rQ!7cO?FEQ;YQ!7bg5!7aj-;`!,jp'7@!,fW$!#ah2L!#@~$H8eQH8!#^j:LO2O2SH9!#A=DE!#;G0:O2SH;!#?@'H9O1SH<!#AE+H:O1SH=O2SH>O2SH?!#?S8H9QH<!#?S%H<O2SH@QH;QH>!#APSH:QH=!sp'=!#AP+@O4QH?!uv;M!uv%A!#A\-HAO1SHB!#A\$HC!u/:AQHB!t='B!+':255O4QHC!#AY2S!#AY7c!#AY7G!#AY~!#AY%[!ut%D!#@$/D!#AVWX!y51E!sy0E!#AVA!y=$F!sY0F!#AVKh!#AV1h!#AV4j!#AVH!#a8:o!#a8380!#a8180!#a8/!s5&SHG!#a82!s@$!#a81HGO2Q1NQHG!#a528!,By$SHHeQHH!#a5U!'po/!#9p29!,gTZ;I!7^&]9y!7bh'!5>I+HI!#`aD!8mV0!'uM+!#;|Wp!sv0!u-JE0!u-4J!5n@P!s+$!'uM1Mf3!,|%'f2!7^S$0O2QG!xz%!sA+1Q1df!-%\%!-%r-Q7?!-%sG!7}}$!:E[%O2Q1Jfafb!-%okfXQ1dfW!:g,$!#:<-!s7$!#bz~!#bz~!#bzU;NQFE!7\K-FEQ;xQ;yO3!8Ku$!7[iU7H!5Kb$zp+01OO1g05Uo!#IW%Yp!1o_$!$8m&3?!0MI$b!#?l$?f;!7yb-!sN1Q!+yq&!$Rv%O1SHK!x,0!sV1!#?O6G!#?O%LeQH!+C`&G{!#?8D@!#9%0MO2SH!#yt%G!+wb,HMO1SHOO2SHPO2SHQ!#W]>G~QHNQHP!#>}TMQH!#zS&HO!#>}+;O4QHQ!#>}:H!#</$R!#>}/RO1SHS!#>}%!+E?9HRQHS!t='SO2SHU!#?$10O4QHT!#?$2N!#?$7^!#?$7B!#?$~!#?$%VO2SH!s'$W!#=U/W!#?'WS!y$1X!sy0X!#?'A8O2SHY!sY0Y!#?'Kc!#?'1c!#?'4e!#?'`j!#y=4k!#y=2k!#y=0!s5%SHZ!#y=3k!#?'5Z!#?'%Z!#y:3l!sn&[eQH[!#y:\!s%5!+:=1!8rF-!8qg7Q!5It=!s+$6`f8!5H],H\!s5/!8qe1:Zf8!+:118!8p%%!xy$]O4O4!sf/!5JU-!+:b'!tR5:!tC1!s22!t>2:_!+;IK!#|U9!/JhI6c!8$q>!/J`'!8$^O!7zN`!/HH&7!0K-$H^!#AR$!#B2+HI!+:Qa!,S3$H^!+:FI!8#ha!vk+:!$,]$H_!+=%+6c!+<vl{Q5pQH_!srh|Q5}Q!97e4!xG:DEQ!#F-$O!5Ldoi4@4__x!sL$4@Q!#33:!/Id'4!#5M'f8!5LJ$!#54'!#Fj+f7!#Fc11V!#Fc&!sm&3f8O3Q!7~k$8Q:!66}&bf9!+=[$!sr+7!t5$9!sr+9!#GW$!6[3H!$'T7!+=u9!/Ii,4@!8n0&8!-Qp%2=!#P%%!6P}%!#y]%87Q!,zu$!#:f'RO!':4$!#BT&oO1!6Cg$Up+03Np+0:Mp+0:Up+0:Yp+0:aO!#GT$!-L%l3e!#DI03HO!#oJ$!#DF7eO1!#IY~!#IY~!#IY^!#Gp1HKO3eO9!,As+!#Ha6O4p+08!1_8&5L!s''3Zp!8e>+!$$I-!&N/%H`O2SHa!,Av$!,2c$4!$$-%H`Q!,Ab07H!#H_%beQH!8CR$1QHR!#H_DA!#B]0cO2SH!6]n%HS!#H_,cO1SHeO2SHfO2SHg!#Fa>HUQHdQHf!#H_TcQHe!#GH&e!#H_+<O4QHg!#H_:!,%h$Hh!#H_/hO1SHi!#H_%j!t|:hQHi!t='iO2SHk!#H_11O4QHj!#H_2O!#H_7_!#H_7C!#H_~!#H_%!,\J$Hl!#G-/l!#H\WT!x}1m!sy0m!#H\A9O2SHn!sY0n!#H\Kd!#H\1d!#H\4f!#H\H!#q84F8Q!,?-+7l!,?-~!,?-~!,?-MHaO2p+07FO6Q!,>f3!#43;!,>f'!83O,!$6K$AO1Q!>0r,p+07I!#3x%oeQHo!#3x&h!#3xDB!yy1pO2SHq!#3x%i!#3x,pO1SHrO2SHsO2SHt!}z?HkQHqQHs!#3xTpQHr!~a'r!#3x+=O4QHt!#3x:JO2SHuO2SHv!#3{/vO1SHw!#3{%x!u#:vQHw!t@'w!#m[32O4QHx!#3x2P!#3x7`!#3x7D!#3x~!#3x%X!#3x$y!~J0y!#3xWU!x}1z!sy0z!#3xA:O2SH{!sY0{!#3xKe!#3x1e!#3x4g!#3xY!+]:2!/v^+!>6k0!/v^$!1>W$!#S_0g05MA!s-&j!sl$YO2Q5V!/w6&!9FT;!>5sf!+a%<!+dF96!+dFF!/n~q!+fe\6k!#lqG!>5B$!8<\1!#MW]!+c@3!8<}'5O2Q>\Q>]Q!9jQ%NQ1OQ3Pf5!0$n$H|!#5v%|!8=:8!#K}N!+bn%!+bk+7mQ2=p+09np+0:6p+0:Kp+0:Op+0:WO!#;j$!#;p~!#;p~!#;p>;|Q!8>B07J!#:q%}eQH}!6N{&Y!>|%$H~!8>J'1Q!8>M%!5w:%I0Q!8>R<H~QI0!-3`%!#:3'3Y!#:,&p!,rh$!ss+!#m7$g06ZC!8>E'O<!8?7%<1O<Q!8>C$!#:89KO2SI!tb$2!#<xDD!#6y/I!s'$4!#:l'I2O1SI5!#=$+I3O1SI6O2SI7O2SI8!ug9I2QI5!#;#%I5O2SI9QI4QI7!#=3SI3QI6!sp'6!#=3+?O4SI:QI!$-`&H9!#<t'H<!#<l$I;!$,R>H@!#<d14O4SI<QI;!#<g2RO4SI=!#<j5bO4SI>!#<m5FO4SI?!#<p~!xW$ZO2SI@O2SIAO1SIB!#;H+I!?$q$IC!#<ySW!x~1DO1SIE!t#-!0{s$IF!#=#=<O2SIGO1SIH!s_-!0yI$II!#=,G!#<b$SIJ!#=0+g!#=0$Gi!#5<-SIK!,v;f!#9^8!8DtJ!6,4$!8DiO<!-H{$Qf1!#3I-L!8Do9SO!,'i~!,'i~!,'iB!8EG1!~#$cQ:yO2e!#51&l!#KD+O2!sA%O4Q!8Ei~!8Ei?!9b;'!#M',71!/Yz6!u,,!%8P-!s1+Q!8F1;6[O4SIM!sg&C!sg$!s2%BO1!1I~4pB013@!uz&2!8F4KF@O!0KF+!s+G!8F-=Q!8E[M!8E9$!8Dq$!8D^96[!14,%SINQ!12A'2!sI24SI!:US$!1&F,1E!|l$FQ6[O3SIPQ!8Cv-SIQ!0|&<1!tF&SIR!/Dp$!8Cf+SI!$}h:F!#HF$O2!s$,!sY$!5PW%!8Cu6!8Cr~!8CrR!8+7?!0,=\!8C^'!vC%lO1!8Ce&!z;&P!z;$SIT!8,>M1`Q6pQ<^O2SIUQ<dQ!8>EJ1!8>Em!6-AN!8=YN!yt84@!#3AF!#3-&4B!#3-+4A!#3-<!}^^!}C%!}'%!|Y+!|&;4EO1O3SIVO3SIW!|0Of!69J'!&H?&!8&3'!8?X/nQ6pO2!8%k$I!1iu$q!s+$t!s+$x!1Sb3!8=`$!tl%?!vm23!vm3@!vm-?!vm7O!6625!s-&!6:c0!%QI'!s+~B!83|~!83|~!83|X!y+$!8;P~!8;Pf!#6?kk!#6?,!#62O!#6#%|!#6#~!#6#~!#6#J?!#6#OA!~8-@!#6#~!#6#ID!#6#$Y!#?-P!#5|C!#5iS>!#5iB?!vW->!#5i~!#5i~!#5i~!#5i~!#5iBQ!8BbG1p+05O!~E~!~E=!%Le2!=b\%IZO2SI[!%Lk+!%Lb%!%LQ6O!%LQ1!#tw&Tp!2nN$2!5^6$!#Hz8H!#3'N3J!#N4,I!#3'~!#3'H3M!#K0Tf!6TJ:I[!$3M+1Y!8EXE!%+[+N!07Q&1!8Ea/!s@%!#Bn+Q!#NI+p!%-{-!se,!8Ea2!sC/!8E[+!#^/2NO2SI\O!8ZW/!#5&3I\!#5&'3G!#5&A!y+&!sS+!#5&\!|b8!%4C4F!%4CE`f0!|;3!'I?%I]O2SI^!%V$0!1'b,!%V-'p!1@],!2[K$fk!|a8!'IQ3!2[j%p+03ep+03ap+01T!|x'O!yN'5J!%X<8NO!-%I$1`Q!8GF$T!uA$KQI^!8GF2F>O2SI_Q!8GA,!8G6'I^O2SI`O2SIaQ!8Fc,F=Q=Dg06ZgQI_Q3yQF!94N/7K!#l'$IbeSIcQIbQ!#gI$!#fU$!#fB$!#f/$!#etqIBQ!#eB7IEQ!#dY3IHQ!#d4CIJQIK!80#S!0}1$!#co2!$K;%!#ct'!7%J]!8G<7;!9w`,;Q!8Fx9IdO2SIe!$d,&If!t>AIe!8FxS!t0%gQ1NQId!8Fx1pB!1$-VSI!?SG$!#do3!1#}&pB!,X\~!,X\Y!v'$F=O2Q1NQF=!8/D&Ii!8GP'!|a$!%?K&!8GP=7!'OX%Ij!#9g,!8GP&I]Q=MQ!|s~!|s~!|s1!#mUE=NQ!8Ct-7o!85_$80!$G{'Qp+0:Y!8?/5!#{o~!#{o~!#{o2I`Q3yQI]Q!#6V~!#6V~!#6Vc!8D|482p+0:Cp+0:Lp+0:Tp+0:\!xs/!15'fp!#3x~!#3xkI!?zi%I]!8ET8!yM~!yM~!yMf=SQ!8Aq+:X!y9%!$Di,!y9~!y9~!y9N!8B6=+05O!#DS$!#HP$CO1QI^!%Su-Q1!0k1<I!?YG&!0>083C!$$Y+SIkO3SIlQ!0_n;HuO3SImQ!0[RG5JO2SInO3SIoQ31QHv!$07/I!;vM%SIpO2SIqO2SIrO2SIsO2f8!8D[%Isp+02KQ:5QIlQIrp+02G!s4$mQIqp!9{[$5QIoQIpp!-<#&>!$g\&!8D['F@O2Q!8DVHXf!8DV0+05Nf!8DVRI]Q=W!#>6~!#>6~!#>6S[Q!8<GM7o!#8g'G!#>W1!8<G7!#>_~!#>_~!#>_:p+07I!8<w'I]Q!8<V$I]!$tp0QIj!$tn-!s5$!$tl&!s3,!$tg,!s;'!8<V77!>qo%It!$2Q%u!#9~%u!$HE/Q=aQ!sI&Q!8<F67!'fU%Iv!sm&!%Y`%Iw!88L2Q!sI&!8<A47!'`m%Ix!$J3%!88U-Q!s<'!8<<-I!$vr$QIZ!ue,@!s<+1!8<<+7!'Y:%Iy!sA+!$xl$R!vz1p+07S!$xl2S!v~,!s5/!$xi1S!w&7p+07!9gL$SIz!vw&z!vw3!sK,!8<<47U!sd&!-{k%I{!8<<5!sK&!8<<17V!ve6!s>-!8<<07W!s<$!s0$!vk-!s@,!sP,X!s6+=lQ=mQ=nQ!8;=07[!#VE%|eQI|Q=xQ!8/V,7]!8/V/:3!8/V6!|-$!06Z$j!s+$k!s+$l!s+$!15K:!~J$!8/,CI}!|y,p+03SQ=|!#Z#8g06\LSI~O3Q=}!sI9QFG!8/<,I]!vC$!&Rx%p!3f]$!8/<-`Q1d!#`^-KO2!-Nc-Q!8/-;!'vT%I]!so:JO2SJ!-OW/SJ1!sP'xQI]O2SJ!%t1'Q!#3Z'1nO2SJ3!|`-]!yK,SJ4O2SJ5O2SJ6O2fOQ:5QJ1QJ6!%k$2]QJ0p+05:O6!sJ$2QJ5!#;&~!#;&~!#;&R>7Q!8,$%7o!8,$,:@!0#Ylp!#:J~!#:JV:5QJ3QJ4!xR~!xR~!xRV;Q!8'9+7!xM$I!$i5~!$i5~!$i5EI}!#GK'!#?|+!8'i&+05J!#K:$I!7=3$!8'i+!#5V%!8'i-!#5;$!#^:1>=!sN%QIj!/_x'1!yb~!yb~!ybV?Q!8&@+7o!8&@8!yf~!yf~!yf;!x{-JO2g06^1!s7%!82M%!yg$56O4O6!#G,0<kQ2~Q<kQ3!9YW+f0O!9YM,!yR$V!yR&;1Q>DQ>FQ>G!y^~!y^~!y^O1p!s%3!8&;4!%;;/2!%=T6!sB&6!7_f$!8&R:J7!%<r,!8&_=:ZO4SJ8f!8&Pv2Q9!1sW$J9!%7%g!%;V&J9O!7]G9!8#ie!7}p47oQ4!7}p+FfL!#iy2!t9%!~e~!~e~!~e:!%k]'Inp+05B!#RB'!7~R,!$%A,!#9#-!#8c~!#8c~!#8cP!:I^M:VQ>T!$t&3SJ:!~Z8!1kw,!s7&Z!7k2,!7~P0;e!sR2>cf!:I{:J;O!7~S~!7~S:!%E%+;jO7Q;q!~ccqQ1pQH_Q>X!%aW1!#3be>ZQ!%H&&!7~`~!7~`3!@,0-!u3V!7~`$!%Ff4!7~30!1h4mB!:E9B1!7~>$hf7!:Du,df5Q3S!%E1$SJ!;L9$QQ3lf8!:E1%!7kV$;uQ1`f9f:!s]%3S!7k@M!$@T%!%DkL!7~J;Q=2!7~M07o!#5G-nO2fKp!?K9%!#uk$!#d&/!7~^$!#87$!#DN~!#DN~!#DN>6pp!%5=%!#CN'!#WM%5!8#6$J=!8#6-I5!$k{,J>!8#6EJ=QJ>!0--bI5!s%$9!8#6-!7~;,>bO<!#:G~!#:G~!#:GN!}Z:pQ!#9y9!#DR08!#9~+!%[$0!;NQ88Q:\!%Z^7!s6%H]!sl1O!8:@4!%\y$!tB%_!tB2!s}6!#F5r:tO2SJ?!#8MJ!%w]9q!#9fF<4QJ?O!8#,,>JO2SJ@!$7j+!#:r_!;g&,>dQ>e!%YLK!8$+f!#:ra!u,+J@!#Ic;g!#:}v4@!#;'%!|F>1`!;vj%Q1Mf9!#5:%42!%YZ'2Q1`f2Q>!-o\$f6Q;MO2Q!;H5'!&1B%1Qf:f;!8;#-f7!#5}+f8!#;<|4@!#;B$!8#b@Q4D!#;C-cQ!:-f2!#;O%O2O1f>fMfQ!#;M5lv!#;M~!#;M~!#;M?!8$X'=!8$X~!8$XQ!$Lp1!4e~'JA!$V&GR!$V&9Wp!7}1/!$St8K!#LB$B!$V,KM!$PU,L!$V,<SJC!$V0~!$V0/P!$V0TSJD!$V3;JA!$V3,!8$1+SJ!$Rl%!$V6@QO2O3SJF!#sC+!#EU,Q!$V9-SJ!3q7'!$V<2!sk&!A\\$!$V?5!sF&IQ!$VB?QO2SJJ!$VB0SJK!$VE3JJ!$VE+J!$VEB!yG&L!sV,!$dL]!++z$3!|r~!|r4IyO2SJM!|hHP!|h:Up+01Z!|hBI!$_l@!v`ApB!$_Z~!$_Z3N!xC%N!$_]Q5!81[9JM!|P-Z!81[;!|M7O!$_];O!$_]FO!$_]>O!$_]DOO2SJO!$_]AJO!|>,H!xG24!|>3I!#6-,H!|;K!$_66HO2f4f3Q2:f2O6!82lzF>Q!#9mpJBQJCQJDf7!82k%!#6E,!82k%!#6'$!#5d$!#5J$!#50$!#4YQ6Q!#4DN!vS/!82yL!82:8!#=W1!4v`'JP!vhHS!vh:Xp+01]!#3mAL!$l[ON!zL-M!#4#~!#4#IQ!$l[U8!8509JP!#3|,]!850A>o!#3|-R!#3|;R!#3|&!8580>q!#3|-R!#3|0>r!#3|-R!#3|,>t!#3|7RO2SJQ!#3|BQQ>s!#<s+!xV07!xV3L!xV-K!{sC!#3t6LO2f8f7Q2:f6O6f!84yV!84:8!|:2!4xl'JR!|:HU!|::Zp!8;M/JN!{yLP!#;B$S!s5&O!{|~!{|KS!{|V:!86r9JR!{|-_!86rA>w!{|/U!{|<U!{|+!86z/>y!{|/U!{|2z!{|/U!{|/|Q34QH1!{e@H0Q>{!#4t+!xB0:!xB3O!{e-N!{eD!uu,}!uu/V!uu<V!uu+!87@/?0!uu/V!uu1?1!uu/V!uu-?3!uu$W!uuAVQ?2!uT,!uu0;Q!z|A!uc,!~H7PO2f<f;Q2:f:!~H%!v&$?4!v&/X!v&<Y!v&'!86`0?6!v&/Y!v&27!v&/Y!v&/9!#5w7YO2SJT!#5wBTQ?8!u~&R!vA2>!y83S!y8-R!vSB!um7Z!um+!87=/?;!um/Z!um2<!um/Z!um/>Q34QIA!$~+@@Q?=!u5,!uV0?!uV3T!uV-S!uV?!y%7TO2f@f?Q2:f>!y%%!uu3\!uu+!86o/?@!uu/]!uu2A!uu/]!uu/C!xd8]O2SJU!xdCUQ?B!u_&V!v42B!v43W!v4-V!v4@!uI,D!uI/^!uI2E!uI/^!uI/G!uI8^O2SJV!uICVQ?F!u$,!uI0C!uI3X!uI-W!uI=!xU7XO2fDfCQ2:fB!~X'1pQ?H!uh/`!uh2I!uh/a!uh-<a!uh8aO2SJW!uhCWQ<`!u;&Z!uh2F!uh3[!uh-Z!uh>!u&,J!u&/b!wl/L!u&8bO2SJX!u&CXQ?K!ta,!u&0G!u&3\!u&-[!u&;!wj7\O2fHfGQ2:fF!wj'77Q?M!uI/d!uI/O!uI8eO2SJY!uICYQ?N!tt&^!uI2J!uI3_!uI-^!uI<!tc&Q!tc8fO2SJZ!tcCZQ?P!tB,!tc0K!tc3`!tc-_!tc9!w+7`O2fLfKQ2:fJ!w+$31Q?R!u&8h!ts$!u#?!sS-iO2Q?!#=2&b!u32N!u33c!u3-b!u3:!88ET!87^8!#HU1!7f{'J!%?FHk!#HU860p+025!#QiAd!#QiOf!v4-e!#Hk~!#HkIi!#HkU!8:Q:J!%?F,25!8:Qb!89j8!xX2!7dU'J\!xXHl!xX:1p+026!xXBe!xXPg!xX-f!xX~!xXKjO1O3SJ]!x[R!8<`:J\!x[-6!8<`-J!#zr$!8<`$!8<C;J^Q!8;~,!#4t5eO2fQfPQ2:fO!#8z$!yI%!yF<[!yFF!7am'J_!yFHn!yF:3p!8@-/!w89g!yFPi!yF-h!yF~!yFKl!~xV!8=F:J!89n-!8B}-Q!8=%C!8<B8!xE18!7_E'J`!xEHo!xE:4p+029!xEBh!xEPj!xE-i!xE~!xEKm!~e%a!xHR!8?8:J`!xH-9!8?8-?`!~47iO2fUfTQ2:fS!~4%!xg<a!xgF!7\7'Jb!xgG71!xg:6p!8B#/J]!xNLl!xN-k!xN~!xNKo!}mV!8?z:J!8?z-;!8?zG!8?;8!w|2!7YW'Jc!w|H2!w|:7p+02<!}eBk!}ePm!x=-l!x=~!x=J40!x=V!8B-:Jc!x=-<!8B-+?e!}`7mO2fYfXQ2:fWO6!$7G$!8@};!8@>8!xe2!7VX&!xbH4!xb:9p!8Ds/Ja!xILo!xI-n!xI~!xIK2!xIV!8BpE8!+;L&!x[-?!8Bp+!8BL~!8BL|!y`2!6H|'J!8K\,!87DA!yy5I!%^B26f!6,$,iQF>O1SJe!5Qx}!8BC;!zy14!&7r,4!&7r7Q!v#$!4wN;+06N!8B\$Sf0QJd!4p#1!z^9BO1O3!sZ&!4jN7!8B[$!8BN-!&6u-!&tA&!&6u+J!,bp$!&6u,IPQ!8B:-SJg!|CCC!|C=!s82!6JIU!s-$!7gi[!s-&!8BN4!#6[441O2f]f\Q2:f[O6!8Ab~!8Abv!}D2!8jE'Jh!}D^K!}D?!}<~!8A^=!}<2E!}<-D!}<9h!}<BP!8Aw$Uf0QJh!}<2I!0{v$!|{;r!|{9!|c%JgQ!&6'8!{{~!{{ZQ!{N~!{Nj!-}P88!6M]'J!62Q-B!{NRL!{N~!{NB!8B-:!{N2F!{N-E!{N9i!{NBQ!8BG$Vf0QJ!62Z2IV!sA&!{N9t!{NB!#8oAF!#8o~!#8op!#8g65O2faf`Q2:f_!#R~$!|6~!|6cP!|69!8rx'J!9M`,!8B:A!|65N!|6~!|6B!8B6:!|62!&#&,4!&#&7Q!uw$!|6?S!8BO$Xf0QJj!#BtGG!#Bt&!8Kp:?v!|Oa!uL$SJk!|R~!|Rh!{}~!{}b!-~[88!6R%'J!6>i-!8CJ@!{}5O!{}~!{}B!8CF:!{}2!$OJ,4!$OJ7QJl!{}BT!8C_$Yf0QJ!6>r2Jk!sA&!{d9x!{daI!#95~!#95h!#9,69O2fefdQ2:fc!#9,~!#9,>!{}CS!{}9!8|c'Jm!{}-!8CR@!{}5Q!{}~!{}B!8CN:!{}2K!{}-!$T@7Q!uw$!{}?V!8Cg$[f0QJm!#8|GJ!#8|&!8Lw:?z!|>a!$d/%n!|A~!|A`!{l~!{lY!/#f88!$oM+!6IN-!8Db@!{l5R!{l~!{lB!8D^:!{l2!$T9,4!$T97QJo!{lBW!8Dw$\f0QJ!6IW2Jn!sA&!{S9|!{SaL!#8k~!#8k`!#8c6=O2fifhQ2:fg!#8c~!#8c5!{lCV!{l9!9-P&SJp!{l-!8Dj@!{l5T!{l~!{lB!8Df:!{l2!$bW,4!$bW7Q!uw$!{l?Y!8E#$^f0QJp!#8ZGM!#8Z&!8M~:?~!|,a!$pF%q!|0~!|0X!{[~!{[P!/$q88!$a'+r!{[-!8Ez@!{[5U!{[~!{[B!8Ev:!{[2!$\u,4!$\u7Q!uw$!{[?Z!8F7$_f0QJ!6U<2Jq!sA&!{B8!8Ez$@2!{B[O!#8I~!#8IX!#8A6AO2fmflQ2:fk!#8A~!#8A+!{[CY!{[9!>Q_&SJs!{[-!8Em@!{[5W!{[~!{[B!8Ei:!{[2Q!{[-P!{[9s!{[B\!8F&$af0QJs!#88GP!#88&!8O,:!8F-$@5!{t[!%ZZ%t!{w~!{wP!{J~!{JG!/%|88!6_='Ju!{J-!8Fh@!{J5X!{J~!{JB!8Fd:!{J2R!{J-Q!{J9u!{JB]!8F}$bf0QJ!6_F2Jt!sA&!{19!sP$@8!{1[R!#8#~!#8#P!#7w6EO2fqfpQ2:fo!#7w~!{JD\!{J9!1x=&SJ!:/d,!8F[A!{J5Z!{J~!{JB!8FW=!{M2!$m[,4!$m[7Q!uz$!{M?_!8Fp$df0QJv!#7qGS!#7q&!8Oe:!8Fq$@;!{f[!uL$SJw!{i~!{iH!{<~!{<>!/'288!6cd'J!6jJ-!8GS@!{<5[!{<~!{<B!8GO@!{?2U!{?-T!{?9x!{?B`p!8Gh&ef0QJ!6j\2Jw!sA&!{%9=!s+$>!{%[U!#7i~!#7iH!#7a6IO2fuftQ2:fs!#7av!{BC_!{B9!5DP'J!9/b-!8GC@!{B5]!{B~!{BB!8G?@!{B2!${&,4!${&7QJy!{BBbp!8GX&gf0QJy!#7^GV!#7^&!8PE:!8GY$@A!{[[!uO$SJz!{^~!{^@!{1~!{15!/+O88!6h?'J!6t3-!8H;@!{15^!{1~!{1B!8H7@!{12!%$j,4!%$j7QJ{!{1B!t:%p+02hf0QJ!6tE2Jz!sA&!zp9C!s+$D!zp[X!#7M~!#7M@!#7E6MO2fyfxQ2:fw!#7Em!{1Cb!{19!5F5'J|!{1-!8H'@!{15`!{1~!{1Ap!8H#C!{42Z!{4-Y!{49|!{4Bep!8H@&jf0QJ|!#7?GY!#7?&!8Pw:!8HA$@G!{M[!uO$SJ}!{P~!{P8!z{~!z{+!/,o88!5K?'J!6~w-!8H{@!z{5a!z{~!z{E!8Hw@!z{2!%63,4!%637QJ~!z{Bfp!8I8&kf0QJ!7#42J}!sA&!zb9I!s+$J!zb[[!#71~!#718!#7%6QO2f}f|Q2:f{!#7%d!z{Ce!z{9!6q?'K0!z{-!8Hh@!z{5c!z{~!z{E!8Hd@!z{2]!z{-\!z{8!v$$!z{?hp!8H}&mf0QK0!#6xG\!#6x&!8QN:!8H~$@M!{<[!uO$SK1!{?~!{?0!zj~!//:88!5TF'K!$ok,!8I`A!zj5d!zj~!zjE!8I\@!zj2^!zj-]!zj92!zjBip!5S%%2nf0QK!6Z32K1!sA&!zQ9O!s+$P!zQ[^!#6g~!#6g0!#6_6U!'M&$Bp!4Tm$!6V=$!#6h[!zsCh!zs9!5Y+&SK3!zs-!8IP@!zs5f!zs~!zsE!8IL@!zs2!%G],4!%G]7Q!v$$!zs?kp!8Ie&0f0QK3!#6_G_!#6_%!8R';!8If$@S!{4[!uO$SK4!{7~!{7$!zYu!/0f88!5[,&SK5!zY-!8JH@!zY5g!zY~!zYE!8JD@!zY2a!zY-`!zY95!zYBlp!8J]&1f0QK!7:_2K4!sA&!z@9U!s+$V!z@[a!#6N~!#6N$!#6F6Y!#6F$Fp+01!DlW&D!#6FR!zbCk!zb9!6{L'K6!zb-!8J8@!zb5i!zb~!zbE!8J4@!zb2!%Tg,4!%Tg7Q!v$$!zb?np!8JM&3f0QK6!#6=Gb!#6=&!8RZ:!8JN$@Y!z{[!uO$SK7!z~{!zHl!/2:88k!zH+8!zH-!8K0@!zH5j!zH~!zHE!8K+@!zH2d!zH-c!zH98!zHBop!8KE&4f0QK8!#6+27!sA&!z/9[!s+$\!z/[d!#6+|!#5|6]!#5|$J!~P$!#5|%H!#5|I!zQCn!zQ9!%Yv'K!9M2-!8Jx@!zQ5l!zQ~!zQE!8Jt@!zQ2!%`N,4!%`N7QK!9MM?+071p!8K5&6f0QK9!#5sGe!#5s&!8S1:!8K6$@_!zj[!uO$SK:!zms!z7c!/3f88!-`Y&SK;!z7-!8Kp@!z75!-`[37!z7~!z74!8Kl@!z72!%b,,4!%b,7Q!v$$!z7?!-Nn$p+037f0QK;!#5b2:!sA&!yv9a!s+$b!yv[g!#5bt!#5Z6!+zY$!5}D$M!#5Z%L!#5Z@!z@Cq!z@89!%\b'K!9T?-!8K`@!z@5!23+39!z@~!z@4!8K\@!z@2!%c#,4!%c#7QK<!z@B4p!8Ku&9f0QK<!#5QGh!#5Q&!8S`:!8Kv$@e!zY[!uO$SK=!z\k!y~Z!/57891!y~+>!y~-!8LX@!y~48!21;3!8LT-!y~~!y~%!8LT@!y~2!%d`,4!%d`7Q!v$$!y~?5p!8Lm&:f0QK>!#5@2=!sA&!ye9g!s+$h!ye[j!#5@l!#586!=P[%Rp+01Q!#58%P!#587!z/Ct!z/9!%`+'K!9Yt-!8LH@!z/5!2-73!8LD-!z/~!z/%!8LD@!z/2!%fA,4!%fA7QK?!z/B7p!8L]&<f0QK?!#5/Gk!#5/&!8T7:!8L^$@k!zH[!uO$SK@!zKc!ymQu!ym9!;`r'K!&YH,!8M@A!ym5!2+i3!8M<-!ym~!ym%!8M<@!ym2!%gq,4!%gq7Q!v$$!ym?8p!8MU&=f0QKA!#4v2@!sA&!yT9m!s+$n!yT[m!#4vd!#4n6i!#4n$Vp+01U!#4n%T!#4n-!yvCw!yv9!:89'KB!yv-!8M0@!yv5!-xM3!8M+-!yv~!yv%!8M+@!yv2!%iF,4!%iF7Q!v$$!yv?!wC$Zp!8TM%KB!#4eGn!#4e&!8Tf:!8MF$@q!z7[!uO$SKC!z:[!y\Hx!y\97!y\+D!y\-!8N$@!y\5!2$03!8M|-!y\~!y\%!8M|@!y\150!y\-o!y\9D!y\B;p!8N=&@f0QKD!#4T2C!sA&!yC9s!s+$t!yCZ50!#4T\!#4L6!'sQ$!6OL$Y!#4L%X!#4L$!ye@z!ye9!:5C'K!9eJ-!8Mp@!ye5!1|a3!8Ml-!ye~!ye%!8Ml@!ye22!ye,51!ye9E!yeB=p!8N,&Bf0QKE!#4CF51!#4C&!8U=:!8N-$@w!y~[!uO$SKF!z%S!yK?{!yK9!//`&SKG!yK-!8Nh@!yK5!//b3!8Nd-!yK~!yK%!8Nd@!yK23!yK-2!yK9G!yKB>p!8N}&Cf0QKG!#422F!sA&!y29y!s+$z!y2[3!#42T!#4&55!+XP%^!{f$!#4&%\!#4&$!yT7}!yT9!:2G'K!9k@-!8NX@!yT5!1xk3!8NT-!yT~!yT%!8NT@!yT25!yT-4!yT9H!yTB@p!8Nm&Ef0QKH!#3yG4!#3y&!8Ul:!8Nn$@}!ym[!uO$SKI!ypK!y:6~!y:9!/8I&SKJ!y:-!8OP@!y:5!/8H3!8OL-Je!8OL~!8OLC!y:26!y:-5!y:9J!y:B!z;%p+03Ff0QK!8$22KI!sA&!xy8!8OM$A1!xy[6!#3hL!#3`65!#3`$b!|N%!#3`$`O6f!8O@;!yF2!/;R'K!9od-!8O@@!yF5!1sy3!8O<-Jef!8O<~!8O<B!yF28!yF-7!yF9K!yFBCp!8OU&Hf0QKK!#3ZG7!#3Z&!8VF:!8OV$A4!y_[!uO$SKL!ybC!y+0!2hq89!/@['K!'>?,!8P8A!y+5!1rV3!8P4-Je!8P4~!8P4C!y+29!y+-8!y+9M!y+BDp!8PM&If1QKM!#3L2L!sA&!xk9!}c$A7!xk3!&>pI!u6%!xhA!#3D69!#3D$f!v2%!#3D$d!#?~$E!8P$1!y82!/Eb&!y5-!8P$@!y55!1o23!8O|-Jef!8O|A!t_2!/&7&SK!9vi-!8O|@!tb5!1iV3!8Ox-Je!8Ox4K!t`$!8Ox@9!:#I'KP!&BY+3M!8Ox+!8OU~!8OU2!{`2!,19,5!,197!u@0F!u@+Q!{uBJp!8On&Of7QKQ!#5{G>!#4r$R!s]&!|99=!s+$!%,j3!&?B$!8Oe/6!BQh&!&??0!8ON/!|gB?!|gCSKS!|j9?!|j%l!w<%!|j%jO6SKT!&MH$i4A3HC4pB114ApB113si4B3ms4pB014B!8N~6KN!yV-LQ<iQKOO!8N~KF>QK!'BH,!8N~A!|'5C!|'3!8Nz-Je!8Nz~!8NzJ!{C2>!{C-=!{CD!:'4'KU!{CBIp!8O;&Nf6QKU!{CH=!#>@&N!8OT9!8O<$AD!{@97!{@GE!{@7KR!#8hA!#4&+KSQKTf!8N{~!8N{-!wt2!,P~,5A!wtD!AG^&SKV!wtBMp!8O<&Rf:QKV!wtHA!wt'R!8OU9!8O=$!8O0-!wt/;!wtGI!#46L!v:$SKW!x8?!wue!8O@@!wu2!&Q1,5B!wuD!&TG'KX!wuBNp!8OY&Sf;QKX!#B#2W!sA&!w\9K!s+$L!w\9<!w\GM!w\M!&Q&A!#8e6!/BL$!7QG$o!#8e%nO6!8NU~21!x%3!&Kv,5D!x%D!AFO,!w~?Qp!8Nn&V!8Nn09!&GE&!}/HE!}/'V!8O/9!8No$!8Nb-!xQ/?!xQGP!xQMF!}/%Y!xT>!v%5Rp!8Nr&W!8Nr09N!v%9KY!sS&!uh9Q!s+$R!uh9@!uhGS!uhMG!{;?!{97G!{9%4p+023!E//%2O6!8Mn1+07T!sM'3Y!8Mn09P!y8OI!y8'Z!8N/9!8Mo$!8Mb-!vN/C!vNGV!vNMJ!y8%Z!vQ<!xT,Zp+03[!8Mr9!8MZ$!8MM-!u+/D!u+GY!u+MK!xT=!xR7K!xR%8p+027!xR&!'X?$!wp?L!wp']!8M/9!8Lo$!8L_-!uj/G!ujG\!ujMN!uj?!tj5]!s+$^!tj9H!tjG_!tjM!%t5;!wT7O!wT%!-ru$!wT&:!}$%!u4+`!s+$a!u49J!u4Gb!u4M!'b~5!tM$c!s+$d!s+$!8JM&IR!8JM>!t[;!8J6K6[O!6<`%!8I{,!u+9!%gH3!w27!E=H%@p!8MY$!w2$!'OT$!8I-3!8HyA!'@~'7]O2QAj!tT&V!&tMA5!%RH,5!'NL9!#>{`!8Ia>!tZ2!%Kq,5W!#>xC_!#>x8Q!8IZ$!8IG96[O2SK[!8IG>!y;;n!y;G8!y;1o!y;B!%LK1SK\!y>9YO2SK]f3p+02!ECU&D!&{e&i4C5Henv!#UE$Ci4D3LK2!s3$Di4E4routpB014E!yM?\O2QAq!tf&UO!wc'!-'r-4!v:%!sI+!8HY~!8HY&!t@-V!y5$!xq/^!xq;!#4T$!8H,8!-'5'!xn,P!sF2!xn8!8Gn=K[!x^&u!x^BW!~s4!zo%K!$yv'K]!xg+f8!~|%!x_-f0Q!8F[$!8FH9!uR6T!sF2!uR8!8F1K!|N%^!ue&z!ueB!%D_1!u/$!8E|&K^!8E|>!tw;!8EeK!};-}!ttB\!tt/!}47]O2!w[,<!w[%!$oP%2!$oP$!8Dl9!wU6X!sF2!u\7!8DUL!wU%_!u_%!8DB,!u_9_!u_0!wM&_!8D[>!to;!8DDK!wM,!8D1,!tl9`!tl,!wK7a!wK/@!wK%!$eA%2!$eA%!8C^2!wE6!8C^/!uT;!8CGK!uT-6!uTBc!uT-!t\+]!ss2!t\8!8C6K!t\-8!t\B!$xq'!w07e!w0/D!w0%!$[9%2!$[9$!u4%!8BP/!u4;!8B9K!u4-:!u4B!$lC'!t?7!8B$K!t?-<!t?Bh!t?%!vK7i!vK/H!vK%!$Pn%2!$Pn$!to3!8A':IPQ!8@lJ!u1-?!u1Bl!u1=m!u1/L!u1%!$ES%2X!'<&,!tm,!8?o/BAQ6[O3Q!8?IB!t{-C!t{A60!t{<61!t{/P!t{%!$:L%2\!t{-!tj&D!tj&!8>=A!tj-F!tjB!$<\%Q6OQ1:Q!8>0M!#yB0:!$5[+!'O[,p!8>0^!#p[39!$5y2p!84l4Je!8>+[:!;@w'KaO2SKb!#s<&4G!7x[+F>QK!E2m0!8>+\!uW5=!uW6!85'4Je!8>$8!yu67!yu/V!v$%c!yu&bO6SK!-$j$s!#vP$i4F!53`%4F!xs/[!xsK<!$$p3p!8=<_!v@5;!v@6!85A&!8=8%Je!8=8PK!'S;,4F!xY1!{2CQ!8<}J!{3l!8<y?!z\GQ!8<fJ!z]pSK!Biz%3DQ22QKdO!80D&K!BkB%KbO4O2QKc!8<b;!z'2@!z'8!8<b4!8<OJ!uf5?!uf6Jp!8<K2Je!8<KJ!u72!;>A'Ke!u:1!8<K4!8<8J!u:5@!u:6!8<44Je!8<46Kf!wl,!1D+%!|A&e!8<4;!uZ2!0SF'Kg!uZ1!8<44!8;yJ!uZ5A!uZ6!-&i$p!8;u0Je!8;u6Kh!u],h!u]0gO2O4!#6V6;!#6V-Z!#3e$g!#6V%fO6!8;14!v52D!zz8:p!8;12!8:vJ!v25C!v26!8:r7Je!8:rG!u72!$'~+i!u:1!8:r4!8:_J!u:5D!u:6!#6P$p!8:[0Je!8:[AKi!8:[>:!2lo%KjO2SKkO!8:[6!uv2G!x/8!8:[4!8:HJ!us5F!us6!~d$!s0$!8:D'Klp+01AQJe!8:DGKj!z=$!8:D4F>QKk!uD1<p!8:D2!8:1J!uD5E!uD6!8:,:Je!8:,;Kj!8:,'Je!#F%1g!#@4JH!x&8>p!8:,2!89rJ!ud5G!ud6!89nUpB!89i%F>QB_!-5|1:!/eO%KmeSKnQKm!-vA%Bb!+,268!=>,$Ko!+,5+SKpO2Q1`QBcQ1QQ43QKoO1SKq!,&6,KrO2SKs!-w$8!8:+$BeQKpQKr!-xbJKoQKq!-xY%Kq!+-n+!8:%/!-xl$OO4SKtQKs!-{j98!/eW$K!7&>D6!/F[0KvO2SK!7&>+KuO1SK!7&>,KvO1SKyO2SKzO2SK!7&>9KuQK!0B-&KxO2QKwQK!7&>TKvQK!7&>&Ky!-{d'5<O4SK|QK!7&A:!3FV$SK!7&A/K}O1SK!7&A%L!5c19K}QK!7&A&K~!/9q281O4SL1QL!7&>2:OO4SL2!-|34:_O4SL3!-|34;CO4SL!/9}~!v$%!/Fw$L5O1SL!/7_&43QL5!{,$L7Q4eQCWO1SL8!sD,C!8Yx$L9!-|NR6!/:I0L:O1SL;!tE-!90f$L<!-|@'fXO2SL=O1SL>!sN-!/^{$L?!,0|1!-|v,6;O2SL@O1SLA!s_-!9#f$LB!-|vF:!?,3&!-|s%:f!/:}3:h!,me/!s+%Q!-<$Bi4G!6bc$4pB214G!s+$!6bi~!6biU!s2%2UQIieQ!#5~$!#3Y$!|g%!{L%!{9%!z~%!zkrL6QL7QL8Q!y|8L;QL<QL>Q!xq4LAQ!xL855QId!/>A$Ig!8=^/!s=&SLCO2SLD!x80!y&5g!y&2g!y&5i!y&7!/oY5>!t`+!8=<'IdQ!8=<-!ti+EO2QLCO!,yN0dQ1YQ!8=5&LDQ1NQLC!8=50!sg+FeQLF!/pt:;!6KQ%!,w-,;2!,w-1;!73S&!u[%!s5&SL!00y3!s@$!/pt1LGO2SLH!tp$!00|3;!6?l$SLIeQLI!/pw$C3Q:PQ!8<x,C5Q:SQ!8<`0H!8<`/C7fI!8<TC!8;`3!8;13J;!>:fAC:O!8:b~!8:bI!9KH%!8:ZP!89i[!88{JIe!88{<!+Pf$!88vfI!,NC+!87}/!86B~!86B1C@QCAQ!85g'IdQ!85V,IgQ!85J'!84{oLD!}B&!@`F%LE!}C&!@`V&!,]~';>QLC!84{%Ip+0=Tp+0=\p+0=`p+0=h!,7o-!6C3%!#:A$!84{NLC!84{~!84{<!#;x~!#;xe!v;%1qQF=!85AT!#QN&F>!85AD!zL%!+`V18H!0:g%!85>7:C!85>'!sY-GO!85J%CGO2Q!77y&4Rfz!#Oa%!33%%LJ!1Y^$94p!1Y^fSLKp+03RQ1:!#8z&!t<$!Bwt%LLQ!77l0LLQ!7#W,95!tSh!6Hz$SL!:@5$+0;!%'}&8Op!5UY%4Tf|!#Rh/!-bo%LNO2SLOQ7if1fj!,e+%LNQ!77L0:!-_}%LPeSLQQLP!#K\92k!#HZ$!+WJ78K!sC%S!#Q>,LT!#L''LRO1SLU!#QF%LSO1SLV!#QF,LWO2SL!5R#9LRQLU!#LC%LUO2QLTQLW!#NLJLSQL!112&LV!#QN?SO4SLYQLX!#NV:!0Rv$LZ!#QND!0Rv0L[O2SL\!v,,ZO1SL]!#QN+L[O1SL^O2SL_O2SL!6I`9LZQL!GOv&L]O2SLaQL\QL_!#QQSL[QL^!sp'^!#QQ+@O4SLbQL!8iZ:8!0Ry$Lc!#QQ-LcO1SLd!#QQ%e!u2:cQLd!t@'dO2SLf!#QT15O4SLgQLe!#QT2!w^$!8hm5:cO4SL!8hm5;GO4SL!8hm~!v'%!0S0$LkO1SLl!#O+,k!{;%mQ4eQCXO1SL!GR:'3!s7$O2SL!>Y]8!#3E+!1|ai1SLpO!/dm,LpO!/eH$!z}?Z!z}1qO1SLr!sj-q!u9%s!#Rf+!zL$tO1SLu!sN-t!sN%v!#Rf=@O2SLwO1SLx!s_-w!s_%y!#RfG!0;X%LzQ!#Le'k!#Le4m!#Le5SL{!,|=GDmQ!79%0YO2SL|Q!79%&;!%fM$Q!#8M-!4l6i1O!+fq$L|!t6$fX!78{nH!#U>$5pB214Hp!#@J~!#@JieQ19QL!$Tc$:I!795%pB014!03p$9Q!78{-LL!1%y+L!:U?+]!#>|%!78x,fzQLJQLKO4QGHp+06B!1HC&!-Wy%C`!$089B!$08%Ds!sG:CO!$ZX$!#==$!1`^K6!3@FrSL}!1J|%ff0Q!#>%$!#;5$!#8@$!#6z$!#6g$!#6T$!#6AqLlQLmQLnQ!#5R:!#4@=Y!#4@0~O1SM0!#37,~O1O2SM1!#4@+\O2SM2O1SM3!sN,M2!sN%4!#4@=?O2SM5O1SM!#bP,M!#bP$M7!#4@G!1B>%M8!#4@+j!#4@4l!#4@6M9Q!7;/G!}^~!}^f!7;A$DvQDw!z$&;1QDzQD{QD~!z4~!z4TM0QM1QM3Q!y%4M6Q!x\DM8QM9Q!71IG!wv~!wv_!-0L'!71P%L}O1Q!71KA!#4P{!-S:$L!6Y1&!#6,$L}!6ma$!#6[8D!#6[&U!C2V&!#5:%gf!B\g/:!0uO%M:eSM;QM:!#F_%!8Uc$LZ!#K~,M<!#FX'CMO1SM=Q1QQL]!#Kv,M>O2SM!0tl9CMQM!0sz&M=O2QM<QM!0tiK!#IZ$La!#Kn=TO4SM@QM!0tn&Lc!#KWDF!#6>/MAO2SMB!u^%Ld!#KO+MAO1SMCO2SMDO2SME!#IC>LfQMBQMD!#KDSMAQMC!v@'C!#KD+AO4SMFQME!#KD:NO2O2SMG!#KD-MGO1SMH!#KD$MI!u#9MGQMH!t@'HO2SMJ!#KD16O4SMKQMI!#KD2!w4$L!#KD5dO4SMM!#KD5HO4SMN!#KD~!v'$\!v'%OO1SMP!#:H,O!za%Q!s[73!@yL$MRO1SMS!s[-R!s[%T!#o36rQLsQLuQ!#I>3LxQ!#HqCLzQL{Q!75^G!#:q~!#:qj!6|-%QE?Q!#3M$;1QEEQEIQEJQ!}K%!{$%!yb%!yO%!y<%!y%rMPQMQQMSQ!w{^EKQ!70YH!#MT%!#@]+m!#@]4o!#s^6!7&#B!w/$:!s+$!#;n~!#;nmSeQETQ!7%1&IO<Q9O!#:><!%0Q&4Vf~!7%7-fhf!82N/:M!#:>%UeSMVQMU!#:>&OQ34QLc!#:>-W!#:>+!~[$XQ1QQLd!#:>-YO2SM!7mu9COQMX!#5b&XO2QMWQMY!#:>K!#8I&!#:><UO4SM[QM!7n\$1QMG!#:>D!8GD,SM\O2SM]O2SM^!ua%MH!#:A,]O1SM_O2SM`O2SMa!#8@>MJQM^QM`!#:AT]QM!7&3&M_!#:A+BO4SMbQMa!#:A:O!#6_$!#^_/McO1SM!#^_%M!#^_9McQM!#^_&MdO2SM!#^_27O4SMgQM!#^_3!w7$!#^_6eO4SM!#^_6IO4SM!#^_~!#^_$!6<h$MkO1SM!#^_,M!#^_$Mm!#:A7>!s[%nO1SMo!s[-n!s[%p!#PJS[!#A20qO1SM!#]d,M!#]d$M!#]d,^O2SMtO1SM!#]d,M!#]d$M!#]d>AO2SMwO1SM!#]d,M!#]d$M!#]dH!0qN%M!#]d,l!#6k4n!#PJ7{Q!7'zG!#<W~!#<Wd!#5U$;1QEjQEkQElQ!#3S$!},%!{g%!{T%!{A%!{-rMlQMmQMoQ!z$8MrQMsQMuQ!xu4MxQ!xPDMzQM{Q!7%-G!#;N~!#;NgoeQ!7$z%8!#No'~!1F9'Eqp+04W!$I0$!#;a8F!#;a%38fi!~a$!8K=%3wO3!#_k%Hf1QEr!1/3$O3i4I3H!HSr$4!6O[$2!7%`'@O1g06_!%5k96GO1O3SM|p+04Xp!'E`$!#Q}'!:4Y$p+05jfj!8No&!8[g6!sP$!$jq'!sa,O2O4SM}QM}!#ae'M}g0509SM~Q2l!st$l!1c,+2qQ1QQ2qQ2sO2!$ND%0SN0Q2hO4O!8O{$nQM}O2!sv-Q!sq+N0QM\O4O3e!sC-|O3!1bx/:O!#?7$N1eQN1!#:L92oO2O2SN2Q34QM!#?K-N3!#:\'N2O1SN4Q1QQM!#?K-N5O2SN6!#:l8N2QN!/:d$pQN4O2QN3QN5!#<uJ!#;R$M!#?K>WO4QN6!#<t:P!uN%7!#?_DI!#8k/N8O2SN9!ur,7O1SN:!#?d+N8O1SN;O2SN<O2SN=!uu:7QN:!uu':O2QN9QN<!#?lSN8QN;!sm';!#?l+DO4QN=!us;Q!us%>!#?i-N>O1SN?!#?i$N@!u+:>QN!7mN&N?O2SNA!#?i19O4QN@!#?f2W!0\k6:g!0\k6;K!0\k~!0\k$8_!uw%B!#uN-NBO!#uN,!#?W/!A&L$NC!sU0CO!0]BU6]!yd1!1Lr/ND!tP-75f`O2SN!1LA/N!1LAA6CO2SN!1LA/N!1LAK!#>q%!#?<+n!#?<3;0!#O%6!-s6L!1fqT!7+L,9n!1fqOF9QGm!$9a4f0Q2=Q!0zC,6QO2O1p+06M!-{Kq!#A|~!#A|c!#=-$:!0yn+!#;71p+05jO4!7>\/B!$~j&gO1fJ!7>Y-!s@/!v{+fJO2O1SNGO4fE!$2|%6[Q!7>V-!%U6'h!7>S/QQNGfF!7>S0!tK3p+0;!%WT&8!uE$5p+04Z!s}&!0{X1:!/Ay%NHO2SNIQ!0{X,p!ti&NH!0{X1:Q!#;h%JeQNJ!#Sv&TQ34QN>!#;Q-K!#Sv+TO1SNLQ1QQN?!#;Q-MO2SNN!#Sv9TQNL!#6T&LO2QNKQNM!#8ZJ!#7:$NA!#;Q=YO4QNN!#8\:R!#54$O!#;QDK!#4k0PO2SNQ!#98+OO1SNR!#;Q,PO1SNSO2SNTO2SNU!#9K9OQN!6c=&NRO2QNQQNT!#;QTPQN!1FZ&NS!#;Q+FO4QNU!us;!tl$VO2SNW!#;T/WO1SNX!#;T%Y!u/:WQN!#Xv&NX!$^K3;O4QNY!#;Q2Y!#;Q7i!#;Q7M!#;Q~!#;Q%a!xl%Z!#9&/Z!#;Q;B!sU%[!sU0[!#;QW_!yd1\!sy0\!#;Q0bO2SN]!sH0]!#;QAEO2SN^!sY0^!#;QJ!#;-%!#;Q';!8b;%LH!#;?S!0~w/;8fV!#9[~!#9[~!#9[V!$0]%NI!$0]$O!1#18!#7d9!1#1,8rd_!sX,!7?K%8Vp+0:=p+06d!#89/!+t:&Q7iQ7Zp+06Rp,4Hrokp,1gQ3}Q6}Q26O1Q2gO2p,5HmodeO3O:p,6rd_eof!t,$Q7ZO2!tK3+08Wp!-v'%4\p+01E!tK0S!tK0frf0!s}137!s}$g06a7p+033!/NY437!#?v$Lfkp+05ofNp!GC\%!$|n$!$rk'2!s'$Fp!7-O&!$~F,p!$t0Dp!&v`$2s4p+09S!$8j%+09?!tu%I~QFGp+05kfJ!7C<-3!$v-JT!$v-7!u&-!$v-%!sZ$!#=t&kO!7/<%!uCB!$v>7S!$v>5!uh3!$v>$NQF>p!%8<$!2]h737f<O6f:fefCp+0;l!z80X!wW%!B_B%4]!sh$!zt%7i!sU98X!sU'6f!sZ%!sU9!sZ,!sU&:?!sZ%!sU,8^p+04kO;p+03<O;f2O;f0f!4d&'f3Q:5!%C/<l!%C//!:ZF/lO1O!%RTA6!+pM%Q1M!t1<!#Gs$!8|?=6!8~</!9#-$N_g03LLg03Mn!tF'!G`C3!I/897O1SN`O2fHQ:5QN_QN`p+05ip,5HdisjO4O4g06bfSNa!u%&1!0{j'!tn$NQ3!;,m$!tc'SNb!#[#2!HJT/!%_=-kQ6[O4SNcO3O1SNdQ1QQNd!HJp/!sB$2O4Q6AQC!0Ca$V!HNA+C[f0Q7iQ5!7>#06IQ1QQ6IQ6JO2O!-er$1O3n1!9<Y1|!9<Y&Vi4J3mapp?100014JSNe!w}-1Q:5Q!6^/-!||%!%U@0k!%U@-f]fYO4Q!vT%!v0M!t?$Q2=O4SNf!v3%g!v3$g!v31f!v3&NeQ2h!tm5!u-'!tp1!s<&!yt%<!&'&$6>p+06:O4p,4HrngO6O6f{!/HS&}!#Cu-Q<kQ1EQ<kf0Q2~!/sJ%Vp+08K!9L2-3!%&+&!/[u's!sl01!7V;'Q1t!sl&1p+08C!7,u-!sl&c!sl%7!-Cj-!sl$77Q1EQ77f0Q=6!tZ/?!sP-!sl'_O6!#Ke/!9+0%NheSNiQNh!#Kh&V!$Y77!2_6$Nj!#L#-k!#L#+VO1SNlQ!$Y7$NjO1SNm!#L/-nO2SNo!#L/9VQNl!#G/&lO2SNpQNkQNn!#L2KjQNm!sg'm!$Y:?\O4SNqQNo!#IH:!9+,$Nr!#L=D!8lq0NsO2SNt!#Iy+rO1SNu!#L=,sO1SNvO2SNwO2SN!1<L9NrQNu!uB'uO2QNtQNw!#L=TsQN!C'L&Nv!#L=+IO4SNyQN!7h\:8!8m+$Nz!#L=/zO1SN{!#L=%|!u/:zQN!C'z&N{!#L=3>O4SN}QN|!#L@2!wX$~!#LC5lO4SO0!#LF5PO!#K^$!#LI~+08!8m%$O2O1SO!$Hq,!1VR$SO4!#LO7E!s[%5O1SO!$Hm,O!$Hm$O7!#LUS!8lL0O8O1SO9!t#-!;?$$O:!#L[+eO2SO;O1SO<!sN-!;3\$O=!#La=HO2SO>O1SO?!s_->!s_%@!#LgG!$z&%OA!#Lj+!8:s4;!8:s6SOB!/UP~pQ!/TH$!/I;'OC!/U+9!/T~'!sA&V!@5srqQ1pQ:d!/HE'!@WLh!6|t%r!s}+!@6}K!/4Qr!ttIY!us2!/4'hQ!y55!/GE%df1!/GY$6!/GE'!@W6%df5Q3T!@W6j!/T|/9:O!$yM/;!sB-3ZO2Q=2fbp+06Cp+0=Yp+0=]p+0=e!/XWq!#U<~!#U<d!#?d$;!#?d-3!I1O$O!I3l%!#?@%D!%0\$OE!1@9:!#?0$NpQODQO!@h6K!:V\+[Q1!9$g&1Y!#;{$Q!#>l$!#;z$!#:_$!#:L$!#:9$!#9~qO3QO4QO6Q!#8x7O9QO:QO<Q!#7m3O?Q!#7HCOAQ!#6brJ7f2Q!#6HE!/E/gkQ1pQE@O2SOF!/Bm+7x!/BmN!/ClKOF!/Cl~!/ClB!ttK7xQ66!APmk!#6A;1`f5QIL!}B$f1!/Bk$!#6A,f5Q!@C&$Y!#=k2!#6A[!/AV59!2k7$1!#6N04DQF2fSfU!#6?~!#6?~!#6?_!$5D&g06cG!#Yd02vQNV!#Ep-3O2!;Z&+NfQ2hO!/9@&Nc!#Z;-p+06GffO:Ogi4K4Hrd!t4$4Ki4L4Hrd!9B<$Li4M3F!I-k$4Mi4N3Bo!s3%Ni4O3Bi!s3%Oi4P3PM!s3%Pi4Q3ZQ!s3%Qi4R3ZP!s3%Ri4S3G!Cg,$4Si4T5HinA1!s5$Ti4U3FR!sB%Ui4V3CR!tR%V!s+$Ai4W4STK!sG%WpB014Wi4X3MI!&j>$X!2?T&1110!s#$!2{\/2Yi4Y4ART!sT%Y!sTA3s!sL$Ap+01ffIfgfhO8i4Z3D!HNB$4Zi4[3Hb!s3%[i4\3H!CcM$4\!2}411!tV5]3bs!sS%]!sS7!0GD$!sS%!tu+0!uK;^3Hw!ss%^!ss+!ux<_4Hpo1!sT$_!sTE`4Hpo!%vq$`!sTEa3E!%wF%a!sSC!sL$C!s+$Dp+02B!%|e%f@O8!un1!sh?2c!sL7!v\%i4b5Hre!<@J$4bi4c3Hk!xi%c!uAEd4Hfr!sT%d!uBI!z;Ee4Hfc!sz%e!szHAp!zG%!+e<$f|f{!v;3!t;=f2m!t9%f!vA=!sR'g3!tf'g!sSEh2F!sR%h!sREi2!Cx0$4i!sREj2!Cxj$4j!sREk2!HqN$4k!sREl2!IAo$4l!sREm2f7!sR$m!sREn2f!uR%n!sREo2f!uR%o!sREp2f!uR%p!sREq2f!uR%q!sREr2f!{q%r!sREs2f!#3%$s!sRC!sL$F!sxEt2!IFK$4t!sREu2!IG,$4u!sREv2x!s2$4v!sRA!|Z'i4w5Hpos!&Mq$w!s['!#6[:!sFC!sl$B!tI?212W!%wI53cO2fOfNQ2:fMO6e!so$Di4x3LV!vG%x!s|+!#8G;y3VS!sS%y!tQ7!sS1z3SP!sS%z!sSC!sL$V!syE{4FR!tO&{!sTE|2H!#8?$|!vt+!sR<}3Σ!t#%}!xrE~3c!|A&~i503s!HN|$5!xf%EO=i513MC2pB2151!s+%i523F!IHA$52i533Bi!s3%3i543PM!s3%4i553ZQ!s3%5i564ART!s4%6i574Hfr!}5$57i586Henv3a!s6$8!x&?212|i594MU3'!sr$9i5:3HA!sq%:i5;3MI!s3%;i5<3WM!s3%<!s{2!#?=45=3MU!sS%=!sSE>3ZP!sS%>!w&2!sS6?3GH!sS%?!x+2!sS6@4STK!sT%@!t%EA3FR!sS%A!sSCfs!1-O'Y!tUEB2w!sR$5B!s~7!yZ05C2w5!sR$C!sRED2w!z,$5D!sREE2w!uR%E!sREF2d7!sR$F!sREG2d!uR%G!sREH2d!uR%H!sREI2d!uR%I!sREJ2d!uR%J!sREK2d!~-$5K!sREL2d1!sR$L!sREM2w!s~%M!sREN2w!s~%N!sREO2w!s2$5O!sREP2m!u~%P!sRC!zr+!#9E><!sl2!#9E3i5Q4HA3x!tB$Qi5R2c!tN%ROCi5S3H!#5B%Si5T3F!IVH$5Ti5U3Bi!s3%Ui5V3PM!s3%Vi5W3ZQ!s3%Wi5X3ZP!s3%Xi5Y3GH!s3%Yi5Z3F!#NP$5Zi5[4Dpi!#4o$[i5\4IN!#O-$5\!u<$!uH$41!IKX,!IJp%!IKX=X!s0,!s@'f9f!:0Q&!v<$34!t+,!$$\%!IKSMC[Q!:8?$0QC_!:GAO!<%BG{!1;~D3!3{c'!u8%QC^O!ILo%C[QC_O!ILo'pB2141i5]4Hb!|J&]i5^4Hc!#CN$5!#OS+!#>_:5_4Hcl!sT%!#OSC!vv$3!z`+!sL:i5`4Ht!CRR$5!#OyD5a6Henv!u}%5a!t+?2!sV$b3CR!y]%bpB213ri5c4STK!z5%c!sm$ci5d3MI!tR%d!u$Ee4ART!sT%e!sTA!#UK$3r!#UK/!v7$6i5f3Hbi!sl$fi5g3Hl!s3%g!wM2!#:#5h3bs!sS%h!sS7!#3$Ni5i3Hw!ss%i!wEEj4Hpi!#5K$j!sTEk4Hpi!s4$5k!sTEl3E!;cz$5l!yrG3u!s+$v!#UD]!#R%=i5m5Hre!EV^$5mi5n3Hk!xb%n!uAEo4Hfr!sT%o!uBI!z4Ep4Hf!I'M$5p!szHrp!#UD[5q2m!t9%!#OoD5r3!tf'!#OpD5s2F!sR%!#OpCi5t2v!#?z$!#OJD5u2v!#?z$!#OJD5v2v!#?z$v!sREw2v!#;R$w!sREx2e!#BN$x!sREy2e!uR%y!sREz2e!uR%z!sRE{2e!uR%{!sRE|2e!uR%|!sRE}2e!w~%!#MVD5~2e!|E%~!sRCpB013!vLE602v!tL$60!sRE12v!tL$61!sRE22v!s2$62!sRA!|Z+B!#U;j3!{:@212W!1i6JN!#?0<fR!4T$@MO:!3&B$vi633LV!vV%3!th7!u6/i643VS!sS%4!sSE53SP!sS%5!sSCpB015b!syE64FR!tO&6!szG!#UyE673Σ!sy%7!yOE83!#Al%68i693s!H}h$69pB013wO=i6:2MCpB216:!s+%i6;3PM1!s3$;i6<3ZQ!s3%<i6=3F!Iw7$6=i6>6Henv1a!s6$>i6?4ART!sD%?i6@3HA!tt%@i6A3MI!s3%Ai6B3WM!s3%!#QU+!#?$:6C3MU!sS%C!sSED3Z!x/&D!sSEE3G!ImT$6E!w:2!sS6F4STK!sT%!#QZ7!sT1G3FR!sS%G!sSCf{!#U/M6H2jf!s~$!#R/D6I2u!s~$6!#R/D6J2u5!sR$!#R/D6K2u4!sR$!#R/D6L2u3!sR$!#R/D6M2y7!sR$!#R/D6N2b!sR%!#R/D6O2b!u~%!#R/D6P2b!u~%!#R/Ci6Q2b!u~%Q!sRER2b!u~%R!sRES2b!}g%S!sRET2b!y~%T!sREU2u!s~%U!sREV2u!s~%V!sREW2u!s2$6W!sREX2m!s~%X!sRC!sF'1!}v:!s+$z!sl?212Wi6Y4HA!Iwb$6!sZ%dOCO7i6Z3HAppB216Z!s+%i6[3mo!s^$6[i6\3Mw2!s3$\i6]2Mw!s2$]i6^3INA!s3$^i6_4ESP!#5I$_i6`3ESP!s3$`i6a3!J+W%6ai6b5HAlo'!s5$bi6c4Hout!s4$ci6d4Hc!#6T%di6e4Hl!#>V%e!s+$d!v%2!#8`/2!vu$f3_H!wJ%!~|$34i6g4Hcr!s:%!#Nf2!#>E;0!t/:!sz'h4Hfk!ti%!#uY7!sZ/i6i3H!'kE$6ii6j3H!4jE$6j!t\Ci6k3H!#z[$6k!sSEl3H!#Lj$6l!tbEm2MI!w/$mi6n3_!J#0$6ni6o3_!#8[%o!tAC!w-%!t:?!sL'3!#?ZEp3ST!wm%p!u5Eq4HbdE!sT$qi6r4Hcf!s4%r!vFEs4Hcl!sT%s!sTEt!:cJ$!sV%t!u=Eu4Htp!sT%u!sTEv6HenvE!un%v!unEw3Lcw!sS$wi6x5Lcsep!s5$!#s1D6y6Labov!|Z%y!sVEz5Lmono!sU$z!sUE{6Ltrans!sV${!sVE|5Lrefl!sU$|!sUE}4Lloc!sT$}!sTE~4Lpo!v8%~!sTD705LpushpB0170!w{D714Lown!sT$1!sTE25Lperm!sU$2!sUE35Ls!xC&7!#IMD744Lstk!sT$!|rE753Lmi!sS$5!z&D764Hgo!t%%6i774Hw32!s4$7!vpE83Ez!v@%8!sSE95Hwant!sU$9!u;E:4Ea!<mn$7:!u<E;3LRT!sS$;i7<3LOW!s3$<!teE=5USP16!sU$=!sUE>4USPH!sT$>!u;E?4LO9!t&%?!sTE@3LOS!sS$!#vK'!#M+;7A3HA!{2%A!t$EB3HA!s3$7B!vjEC2HA!sR$Ci7D3Hf!}E$7Di7E3H!I@V$7Ei7F3Hfd!s3$!0P=$!D{+$I!s+$M!s+$N!s+$!Dw<$P!s+$Q!s+$R!s+$\!s+$]!s+$^!s+$_!s+$!0uX$a!s+$b!s+$!t4$!3V2%fo").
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
