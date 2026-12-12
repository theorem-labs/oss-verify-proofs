(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_readBK — gz_read's contract proofs on gzio's both image, zlib 1.4

    [GzReadContractsB.gz_read_stmtA] (with the caller's buffer), on the walks of [PGz_readBW], in the ASan proof's
    shape: ONE proof by the flag [hb] ("has a buffer"); [grI crs lvs] the world inside gz_read's 240-byte frame;
    [grK_exit] the return; [grK_fcall] gz_fetch by [PGzfetchB.gz_fetch_stmtAE]; [grK_head_move] stores inside the
    head.  What the both image changes:
    - gz_skip is a CALL (0x8c2bc), by [SKIPB] (GzBS/BSkipStmtB), not A's inlined skip loop;
    - each turn of the copy loop stores its request n at sp + 132 first ([grB_wl_head], [grB_wl_tocpy]) and gz_decomp's
      return stores n := x.have there ([grB_wd_more] / [grB_wd_brk]): frame writes, by [grK_frw] / [grK_head_move2];
    - UBSan's checks on buf, x.next and x.pos (the copy needs both pointers non-zero).
    Budget: gz_skip's (when a skip is pending), then gz_fetch or gz_decomp at most once and gz_error at most once.
    [gz_read0_stmtA] (x.have = 0, no buffer) by the same proof at [hb = false]: its room premise covers a pending
    skip, and gz_skip's post keeps x.have at 0 (BSkipStmtB's x.have conjunct). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import IcptSpec. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB WalkB KitB GzReadKitB GzSkipKitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import PGzungetcB PGzgetsOkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import BSkipStmtB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require PGzfetchB PGzlookB PGzavailB PGzdecompB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import PGz_readBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGz_readBK () := KReplay.lz_vm "#'2NI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K!u1=N02!sD=8positive!sKI3!u{<6option00I!u~n2Gz6GzDefs4gzst!wJ>4list00C;!tKm4GzBS:PGz_readBK4Main5Paths3grI!x^o3Lib5Frame5munchK!u]A2!u}=prod!x|/!sF81C!wjx6g_selfC56Stdlib6ZArith6BinInt1Z3add!zf>Z!zAI1!v;B1!v;25Logic2eq!yT?bool!vU?!sF$2!vUzx_have!t'y3g_x!w:@1!|A~!|A/4grBAC4!y1&4Bool!s'$8bool_dec!wCB!xE36Specif7sum!x'%C!xe73not!x~:x!x~4!sY&and!#7tp3Lib3Arr5u8arr!t$s6ImageA5bsegs!y[r5GzRel8gz_bytes!~8<6of_natC!x1;6length!~x=sub!{fy4zlen!{I~!{I/=grK_buf_apar!z5:or00!u}<2le!{+88eq_ind_r!sD86!sD%!|j+9micromega;ZifyClasses7rew_iff!te3Peano2le!|O43Nat3add!#@fy9rt_framesK!xgq;GzContracts5gz_fn0K!u:z:FRAMES_MAX!wDB5mkrel!xg34Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8!x2$Na!wy,!t6=7inj_!#<v/!#;k11!tQB9and_morph!tzCeq_iff!xL~!xL&R!t1~!t1&6!t1~!t1&U!~X9iff_ref!yQ?9is_nonneg!{Mz7rt_live!#4f;>pow_po!tU+!#56<t!#8Q<pow!#6174True!#63=:pow!tG'!zP59SatDivModCZ_mod!sP&!txC6modulo!#D_;:comparison!ti>7!sL%!#Cao3GzB@GzRead!yY+B9buf_homeA!xqpA6Shadow3acc!#8U{ng_clas!#@Ir!|q/7gz_used!t1~7POS_MAXI!zA5:ZM!#5v+!y7$!tI$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#MO<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!#QE<!#X`&2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!#Ct7!sX-=!sX0C!y`<4fin!#>I:x!uQ4!#M6,!#V@o!#Gy2?grA_u8arr!sY%C!#^=?;bv_unsign!~?q3GzB:PGzgetsOkB@ggA_len_!#L{C7div_mod!#;1<mul!sC=div!sC<=mod_pos_bou!x#4!#:<82K!#<C<1!#QBr9LiaTuning9zify_doneK!#5hL2!}lD5Psatz06!sOK!}t=3nat!sEC1!u2N1!#7t?3!sD@!#5vF5!#5$H5!#5$D3!t<F6!t<I!#70E4!t<F7!#D#75False!#Z%t!#e?$7outside!#]%5Anot_true_is_falseI4ELinuxProcessSemantics?!s<25State5Model00C!s\:5Riscv7Prelude5bvmap!t0K3Run6config!v8q4Spec5Monad1M!w9s4Step8rw_cells!#bn?3!#9P}W7grB_frN!yitRzCPS:mat_stable!#GTzfdfs!s;$!t/z4ASTA!#<4r5WalkB3pin!{LK>!|0$!sE+=machine_stat!~pv6M!}n$2MS!#3rx3mkR!#@S@7Z_to_bv!{c~W6GRB_RC!#RR<shift!#hno!#PP+SHB!zqz=e_!sW$memcp!{~p6Common8PropExec7seg_rom!y;s3Mem8bytes_at!#:-'5Lists4List2In!#jy;3app!sC,!s[%7ListDef5skipn!x_=to_nat!~MrA6ImplMA6i!s,$I!|`sNodes4nod!~gsGzB<!#U$,B4obsF!#mQ~!#mQ,9grK_facts!|4z:USTACK_TOP!t0z6rt_sp!$/,z9!u5%WIN!t/z8RT_!t2$!t-o2Gz9GzEnvLaws8env_laws!t0|;law_mem_inv!t3|7law_stk!t/|=!t/%ack_sep!wU}law_perm!u?~aw_own_write!u?~aw_push!xa~aw_po!wR}?law!#x\$_local!t7|>!t7,refl!uG~!uG+trans!uG~!uG+mono!uG~!uG+above!uG~aw_client!~]~ws@!t6-!}V~aws;!t4&!#8I~!uE0!wm$!xx~!t8,ke!wh~!wh/stac!#9ho!#Ct35env_A!uCr!#}~/owned!#mDC1!u\~sB4TP_AI!#JM96Foral!$;Q4!#K3,fs!$7K<3s!#nU,!#L+,4incl!uL~sB8ERRNO_IV!x,~3gzf!u;rR?!#}^15gz_er!u;r!$H'+mod!$DTy7GZ_READ!v?~!v?%rd_o!~fp!$S0-ART!t%z6rt_v!#C#p!$;Q1credit!|t~sB9live!#8As!#^d,stk!#Su~!#Su,7grK_sp'!u?s3Mem7!#N?u!vC,?stk_of_!#jj&!t4tCells:!t&$_siz!$?8B;!$DE%_rev!sQB3inj!sI68ZifyInst7Inj_Z_Z!$AADap!zAp4GzBW5KitBW7rng_top!zF~!zF4buf!~wz;af_acc!$<k$!{Qv5wr_!#avs!#mE%:asta_unpinC!#urM9cf!#;/$!#?Xs:!#:&$KitB?pr_!uq$_splitA!$#tJ4!#{u=3Pol!#D't!vj%9!#ea$_rt!#35s!#uO$cps_conseq!{0z8entry_s!z't!$1X,:ggA_ret_f!$@;z8rt_aft!#Cip!#fc-rt_pres_ex!y_y=pin_!#yzw!t2,>pin_!#|8+!$,8D7!$,8E3!#6`zchecked_src!zY~;ggA_acc_sub!$<]8or!#3Cp!uZ-7f!#>H%!{{zSEGTOP!#T&p!wi7d!#3Dp!v@/a!#WM$!xp~!xp$rng_sub!#tB~!#tB2bufcl!}:E5!$?Y@neg!$?Y$!$\h+!#D&$PreOmega1Z;div_0_r_ext!sL>mod!sL'!$<KM!~]{7call!#QHs6D_defs;ASTA_unp!#^9r!$-p+6ret_pc!t+z;!t+%_even!t1s!${4%wmono!{v~!{v/;grK_r!#c{t1B5D_kitA!#O:&!sP%_nw!ztz=!#e'+ti!#@zz7in!#K>s!#XB-in_f!#i_s!t/-@!t/+_shadow!xaw8!xX%o!|,z?!#Kk$transpor!#:>t!#M%0!$Sy$!#M%$!$1msCells4cell00K!t'~5!$5c:6firstn!$u<6sub!#io6<!$zT$_!$6D@3max!#;7+!sB$!$qG0sub!sc3!$l+,;inj_sub_max!#YT>@!$|Q$_!$7Z$_eq!t_<8max_spe!~xp!$~K'7gzf_re!#|ir!$ox2o!$,vr!#i`%=GZ_STATE_SIZE!v@x6gz_rel!#I^;2!$rH79False!$}_$!sE67f_equ!$&8s!%'g+ow!$^~~kB=gg!$`c'!#a5p3!$`75!$`3&!t:$!~96:!~9&!tYr!y~,Bmsg_unexpected_eo!#t+rB?GzLib!#lN+7ro_lit!#NFo!$Jb28GRB_EMSG!#=Ly!#cx+!$A@{8ACC_LITS!%8?8iff!s?,7!%%'&MorphismsDiff_impl_subrelation!yx7=!#|{$_f!s,$!#>^r3Mem;ro!{K'!#aNtImage@!t0+b!$n4%!t5x:!t5,K!$$iA2!sGC!%?u~!%?u1ML!#3Ax5b_pt!$#+y5g_out!t&y6x_next!wG~!wG/6grF!$T:u2FP4frm!$Phr!$Rs&2Mg!$0N<orb!#E<<eqb!s`<4negb!yG|er!zKz4Z_O!$N,o!$i:,4mre!#MF~6pr_upd!v7uRead<g!{W%_loop!#=e}K8pr_fin14!%XF~!%XF0Q!#}1~!#}12r!#y=uPGzungetcB7gunA_hd!}0zx_pos!}0zg_f!u,z6g_path!t'|!#o0r!t'0wan!#;cy8g_direc!#<jzg_jun!#S:y7g_again!t+|lev!#VOs!t+&:g_strategy!t/r!#SA%msg_addr!t+x;GZ_OFF_STRM!t/x7zs_hea!#4qzs_!yM|6!xG$m!v4x9gz_field!%^Nx6gz_me!u1}zsta!$Wvs!t,%<ivs_disjoi!#6$s!t0%5gz_f!#Z3y5g_h!#lwp!#GO0!#[&p!#<B1s!#91|ski!w8z4LOOK!t%zGZIP!t%y;Z_MEM_ERROR!t0y<Z_DATA!t1~s;Z_BUF!t0%!%|B{_z!$|sp!t',3s_zK!u,~1!t'~!$--p!#p+16msg!#p,{6b_data!#W,<o!#jOs!uR0in_i!#HQz7g_star!t+}rese!#7K}ee!xc{s_n!#aL|s_a!t'|4g_!#E6s!#IN%out!$-~s!{T2:!%b5%_ok!#7Gx6gz_src!#7Iz5s!$Fur!#FE+comp!wFw!u1&8GZ_WRITEK!w?~c!%a}E!$Up%5!sOK7!v-r7GzFrame<in!#~A$!#m6r!$9n-af!xA$_rang!#Kfx5fp_!#HTs!vB'5in_fp!&+;~!&+;2head_m!%&Mq!#i@1=!#i@$!#RO%!#47x5gzbuf!&Bzz6gzstrm!#5={g_msg!zmx7gz!$est!xM19!xM&ok!t3~!t3'!$z[z7set!#j+|8set!&A9}9set_xn!$R6-!%M`3eq_de!$\0s!$_7$;!$f|&etF!#y9<andb!v}~pastC3!%Wi$7tactics<!$:2%_hel!#6U~!#6U-8grK_exi!$/Xs4Exec3ev!t#p!%b^7!#zwq!t23<grB_wcpy_e!$1gqGzP6GzCall;!%j[%!#d5r3GzR8GzR!#@a'gzfp!&O{$!x]r!$Mw$6sub!#c4q1B6ZA_kit<ART_of_munch!t0yw!$U_%co!%E8p!t0+;!t0'ni!$w6vSkipKitB:sk_rd_same!#3M~!#3M,:grK_ba!#GSr!yp,=!#k'&_from!&HF;sym!&#-<eqb_n!$OO>eqb_spec!&0m;7reflect!%^ht!$}{%!#:9%!#65~dBW5grB_l!t0~W=!#63'mo!&<^p!uB4GRB_L!#9[~!%u;%M!wX~!wX%b!#:e~!#:e+brk!vM~W7GRB_BRK!$4F~!$4F0A!uI$!~q75proj!&5r~K9grm14_cpy!$]g=!#~2z4l!$^J5!$]N,in!$]N$!sH<le_min_l!sHDr!$`u6min!$`7?!sF/!$`747inj_mi!$OS8!$VM%!$bA%:!y`~Main=grA_i!$Q>$MA!}<~!}<&l_to!%vZq3GzB7GzKeepB9gzf_keep!&I:~6src!#q,t!t00wr_api!t0~6e!t0t!#U_1;pf_api!xl$!t5r!#JZ&>disj_all!xax!$/l+!sD$s!}d7;!$Z9%imp!$i=~8!u_'!$Fp~!$Fp2frw!$og:3ma!$d:8!#4d$_!sE:9skip!sD<<!sc&!sK$!&1UJ<MemImageType7Segment!&pBuMem<!$^`&_ap!%IL~!%IL3cpy!t=~!t=/<grA_cpy_tail!#<L@com!$Y$s!#L^$<munch_weaken!|c~5!#3;s!u:,3iv!%c-~sB>!%Y8'_refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzErrno14B.
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.


(** gz_read's result from its loop's (zlib 1.4): past := 1 when bytes are still wanted and eof is set. *)
Definition pr_fin14 {ptr DS IS : Type} (x : gzst ptr DS IS * list Z * Z) : gzst ptr DS IS * list Z :=
  (if negb (snd x =? 0) && negb (g_eof (fst (fst x)) =? 0) then set_past 1 (fst (fst x)) else fst (fst x), snd (fst x)).

(** An array where the memory is the same is still an array (PGzgetsOkB's [gA_u8arr_agree], at the top level). *)
Lemma grA_u8arr_agree : forall (m m' : mem) a bs, u8arr bsegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr bsegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

(** The empty array (a 1.3.1 lemma, here). *)
Lemma grA_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr bsegs m a [].
Proof.
  intros m a H. split; [apply bytes_at_nil; exact H|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** The handle after gz_read's direct GZIP arm stored avail_out (the caller's count; next_out is the caller's buffer),
    and after gz_decomp produced nothing (plain GzR/PRead's [pr_aout_ok] / [pr_aout_er] / [pr_aout_fields] /
    [pr_dec0], here: image-free). *)
Section Aout.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

Local Ltac ar_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [set_pos set_have set_xnext set_x set_aout set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma grA_aout_ok : forall (g : G) k, gz_ok g -> g_mode g = GZ_READ -> 0 <= k < 2 ^ 32 -> gz_ok (set_aout k g).
Proof.
  intros g k H Hm Hk. unfold gz_ok in *. ar_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj _
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  split; [exact Hk| intros N; exfalso; exact (N Hm)].
Qed.

Lemma grA_aout_er : forall (g : G) k, gz_er (Some g) -> gz_er (Some (set_aout k g)).
Proof. intros g k H g1 E Hm. injection E as <-. ar_rec g. exact (H _ eq_refl Hm). Qed.

Lemma grA_aout_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_aout k g) inp outp nxt start skip ni no' how eof past rst ao'.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9) Hm.
  unfold gz_fields, out_live, comp_live in *. ar_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ H9)))))))).
  intros (_ & Hc & _). exfalso. rewrite Hm in Hc. unfold GZ_READ, GZ_WRITE in Hc. lia.
Qed.

Lemma grA_dec0 : forall g : G, x_have (g_x g) = 0 -> set_pos (x_pos (g_x g) + x_have (g_x g)) (set_have 0 g) = g.
Proof. intros g H. ar_rec g. subst gh. rewrite Z.add_0_r. reflexivity. Qed.

End Aout.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Model.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA bsegs node nstep obsF).

Lemma grm_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q c,
  implMA x s (fun a s' c' => implMA (f a) s' Q c') c -> implMA (gbind gops x f) s Q c.
Proof. intros A B x f s Q c H. rewrite gbind_mbind. exact (implMA_bindK nstep Hnobs x f s Q c H). Qed.

Lemma grm14_unr : forall (g : G) len acc s (Q : G * list Z * Z -> St -> config -> Prop) c,
  implMA (gz_read_loop gops gfuel 0 g len acc) s Q c.
Proof. intros g len acc s Q c. cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. Qed.

(** Each arm leaves the model's [ret] of the arm's result as [implMA (mret _)]: the machine still has to return. *)

(** Bytes in out: k = min(len, x.have) of them copied; the loop ends when no more are wanted or an error is set
    (a deferred one), else it goes on. *)
Lemma grm14_cpy : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) <> 0 ->
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then implMA (mret (pr_upd g (Z.min len (x_have (g_x g))),
                      acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                      len - Z.min len (x_have (g_x g)))) s Q c
   else implMA (gz_read_loop gops gfuel n (pr_upd g (Z.min len (x_have (g_x g)))) (len - Z.min len (x_have (g_x g)))
                  (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))) s Q c) ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. unfold pr_upd in H.
  change (g_err (set_pos (x_pos (g_x g) + Z.min len (x_have (g_x g)))
                   (set_have (x_have (g_x g) - Z.min len (x_have (g_x g)))
                      (set_xnext (x_next (g_x g) + Z.min len (x_have (g_x g))) g)))) with (g_err g).
  destruct ((len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)); [rewrite gret_mret; exact H| exact H].
Qed.

(** None in out, at the end of the input: inside a gzip member with no error yet, "unexpected end of file"
    (Z_BUF_ERROR) first; the loop ends with all of [len] still wanted. *)
Lemma grm14_end : forall n (g : G) len acc s Q c, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implMA (if (g_how g =? GZIP) && (g_err g =? Z_OK)
          then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof) else gret gops g) s
    (fun g' s' c' => implMA (mret (g', acc, len)) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hh He Ha H. cbn [gz_read_loop]. cbv zeta.
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb].
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros g' s' c' H'. cbv beta.
  rewrite gret_mret. exact H'.
Qed.

(** None in out, eof clear, how = LOOK or fewer bytes wanted than out holds: gz_fetch; a failure that left
    nothing ends the loop, else it goes on. *)
Lemma grm14_fetch : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  (g_how g = LOOK \/ len < g_size g * 2) ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then implMA (mret (fst r, acc, len)) s' Q c'
                    else implMA (gz_read_loop gops gfuel n (fst r) len acc) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh He Hsel H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (symmetry; apply orb_true_iff; destruct Hsel as [E|E];
        [left; rewrite E; reflexivity| right; apply Z.ltb_lt; exact E]).
  cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [g1 r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** None in out, eof clear, a gzip member and at least a whole out wanted: gz_decomp straight into the caller's
    buffer; x.have (what it produced) is delivered and cleared; a failure, or nothing more wanted, ends the loop. *)
Lemma grm14_decomp : forall n (g : G) len acc s Q c, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  g_how g = GZIP -> g_size g * 2 <= len ->
  implMA (gz_decomp gops gfuel (set_aout len g) true) s
    (fun r s' c' =>
       if (len - x_have (g_x (fst (fst r))) =? 0) || (snd r =? -1)
       then implMA (mret (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))),
                          acc ++ snd (fst r), len - x_have (g_x (fst (fst r))))) s' Q c'
       else implMA (gz_read_loop gops gfuel n
                      (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))))
                      (len - x_have (g_x (fst (fst r)))) (acc ++ snd (fst r))) s' Q c') c ->
  implMA (gz_read_loop gops gfuel (S n) g len acc) s Q c.
Proof.
  intros n g len acc s Q c Hl Hh He Hw Hsz H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He, Hw. cbn [negb andb Z.eqb].
  replace ((GZIP =? LOOK) || (len <? g_size g * 2)) with false
    by (symmetry; apply orb_false_iff; split; [reflexivity| apply Z.ltb_ge; exact Hsz]).
  replace (GZIP =? COPY) with false by reflexivity.
  cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [[g1 got] r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota zeta. destruct ((len - x_have (g_x g1) =? 0) || (r1 =? -1)); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** gz_read with len <> 0: the pending skip, then the copy loop (its result [pr_fin14]). *)
Lemma grm14_read : forall (g : G) len s Q c, len <> 0 ->
  implMA (gz_skip_pending gops gfuel g) s
    (fun r s' c' => if snd r =? -1 then implMA (mret (fst r, [])) s' Q c'
                    else implMA (gz_read_loop gops gfuel gfuel (fst r) len []) s'
                           (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' Q c'') c') c ->
  implMA (gz_read gops gfuel g len) s Q c.
Proof.
  intros g len s Q c Hl H. unfold gz_read.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl). cbv iota.
  apply grm_gbind. eapply implMA_mono; [exact H|]. intros [g1 r1] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct (r1 =? -1); [rewrite gret_mret; exact H'|].
  apply grm_gbind. eapply implMA_mono; [exact H'|]. intros [[g2 got] lft] s'' c'' H''.
  cbv beta iota. rewrite gret_mret. unfold pr_fin14 in H''. cbn [fst snd] in H''. exact H''.
Qed.

(** gz_read with len = 0: nothing. *)
Lemma grm14_read0 : forall (g : G) s Q c, implMA (mret (g, [])) s Q c -> implMA (gz_read gops gfuel g 0) s Q c.
Proof. intros g s Q c H. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. rewrite gret_mret. exact H. Qed.

End Model.

(* ------------------------------------------------------------------------- *)
(* The world inside gz_read's frame                                          *)
(* ------------------------------------------------------------------------- *)

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGz_read = GRB.
Hypothesis Hpcf : pc_of FGz_fetch = GRB_FETCH.
Hypothesis Hpce : pc_of FGz_error = GRB_ERR.
Hypothesis Hpcd : pc_of FGz_decomp = GRB_DECOMP.
(* the both image: gz_read's frame is 240 (add sp,sp,-240 at 0x8aa58); its gz callees are gz_skip (a call here,
   0x8c2bc), gz_fetch (0x8abb4), gz_error (the copy loop's end of input, 0x8ae7c) and gz_decomp (the direct arm,
   0x8ad90). *)
Hypothesis Hstk : 240 + RT_STACK <= stack_of FGz_read /\ 240 + stack_of FGz_fetch <= stack_of FGz_read
                  /\ 240 + stack_of FGz_error <= stack_of FGz_read /\ 240 + stack_of FGz_decomp <= stack_of FGz_read.
Variable skip_stack : Z.
Hypothesis HstkS : 240 + skip_stack <= stack_of FGz_read.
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
Hypothesis Hclaws : client_laws env frame client.
Hypothesis Hcsp : law_client_sp client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variables (skip_fk : nat) (skip_cr : Z) (skip_lv : nat).
(** gz_read takes no fake frame of its own.  On the both image (zlib 1.4): gz_skip (when a skip is pending) at its
    own budget, then the copy loop calls gz_fetch or gz_decomp at most once (on the empty file their 0 comes with eof
    set) and then gz_error at most once (the end of the input).  A handle at GZIP has no zero-budget form of
    gz_fetch, so each call takes its callee's full budget.  (A's form with skip_cr in place of A's inlined skip loop's
    gz_fetch + gz_error; [HresS]: gz_skip's frames and credits.) *)
Hypothesis Hres : (fk_of FGz_fetch <= fk_of FGz_read)%nat /\ (fk_of FGz_error <= fk_of FGz_read)%nat
                  /\ (fk_of FGz_decomp <= fk_of FGz_read)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error /\ 0 <= cr_of FGz_decomp
                  /\ skip_cr + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read
                  /\ skip_cr + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read
                  /\ (skip_lv + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat
                  /\ (skip_lv + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat.
Hypothesis HresS : (skip_fk <= fk_of FGz_read)%nat /\ 0 <= skip_cr.
(** The instance laws, as in PGzgetsOkB, and the caller's own memory as client memory ([law_A_client]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
(** The callees. *)
Hypothesis FETCHAE :
  PGzfetchB.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis MEMCPYA : ggA_memcpy_fc RT e_asan_memcpy.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis DECOMPA :
  gz_decomp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.
(** gz_skip, a function of its own on this image (GzBS/BSkipStmtB; GzBS/PGzskipB's [gz_skip_okB] at 0x8c2bc). *)
Hypothesis SKIPB :
  gz_skip_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT
    nstep GRB_SKIP skip_stack skip_fk skip_cr skip_lv.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).

Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.

(** A model step chosen by a test, as one computation. *)
Lemma grA_if_implMA : forall {T : Type} (b : bool) (x1 x2 : @M St T) s Q c,
  implMA (if b then x1 else x2) s Q c -> if b then implMA x1 s Q c else implMA x2 s Q c.
Proof. intros T b x1 x2 s Q c H. destruct b; exact H. Qed.

(** An interceptor that writes [n] bytes of the caller's own memory at [d] and, elsewhere, only what is not client
    memory: [env] after it, and the write its client footprint (PGzgetsOkB's [gA_env_cpy], here). *)
Lemma grK_env_cpy : forall (Σ' : rts RT) c st (m m' : mem) O sp tp lo d n,
  envA Σ' c st m O sp tp lo -> ART RT Σ' m -> client c st sp d n -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  lo <= bv_unsigned sp ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) (bv_unsigned a) ->
     ~ (d <= bv_unsigned a < d + n) -> m' a = m a) ->
  wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo (bv_unsigned sp) ->
  env c st m' O sp tp lo /\ frame c st st m m' sp [(d, d + n)].
Proof.
  intros Σ' c st m m' O sp tp lo d n HE HART Hcl LOW Hlosp PRES WM MI' STK'.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HE as (Henv & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  set (m1 := fun a : word => if (d <=? bv_unsigned a) && (bv_unsigned a <? d + n) then m' a else m a).
  assert (MU1 : munch [(d, d + n)] m m1).
  { intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. unfold m1.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  assert (WM1 : wmono bsegs m m1).
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)); [| exact Hx].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  assert (MI1 : mem_inv bsegs m1).
  { intros x. unfold m1, mem_ok_at. destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)).
    - specialize (MI' x). unfold mem_ok_at in MI'. exact MI'.
    - specialize (MI x). unfold mem_ok_at in MI. exact MI. }
  destruct (Lcw c st m m1 O sp tp lo d n Henv Hcl MU1 WM1 MI1) as [Henv1 Hfr1].
  assert (HART1 : ART RT Σ' m1).
  { apply (ART_of_munch RT AF Σ' m m1 _ lo HART LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. pose proof (LAWC Σ' c st m O sp tp lo d n x HE Hcl Hx) as H.
    exact (ggA_aclient_lower (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) lo x H Hlosp). }
  assert (HE1 : envA Σ' c st m1 O sp tp lo).
  { split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]]. }
  assert (WM2 : wmono bsegs m1 m').
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)) eqn:E; [exact Hx|].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  destruct (HlawA Σ' Σ' c st m1 O sp tp lo st m1 m' O sp HE1 HART1 (Z.le_refl _) HE1 HART1) as [Henv2 Hfr2];
    [| exact WM2| exact MI'| exact STK'|].
  - intros a Ha _ _. unfold m1.
    destruct ((d <=? bv_unsigned a) && (bv_unsigned a <? d + n)) eqn:E; [reflexivity|].
    apply PRES; [exact Ha|]. intros Hin. apply andb_false_iff in E.
    destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - split; [exact Henv2|].
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c st st m1 m' sp sp [] [(d, d + n)] Hfr2 ltac:(lia) (fun x _ => I))).
Qed.

Lemma grK_X_errno_gen : forall (b : bool) (iv : Z * Z) x,
  outside (if b then iv :: ERRNO_IV else ERRNO_IV) x -> outside ERRNO_IV x.
Proof using. intros b [l h] x H. destruct b; [cbn [outside] in H; exact (proj2 H)| exact H]. Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (Bf len0 : Z) (Σ : rts RT) (hb : bool).
Variable R : G * list Z -> St -> mem -> word -> Prop.
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Local Notation X := (if hb then (Bf, Bf + len0) :: ERRNO_IV else ERRNO_IV).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - stack_of FGz_read.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_read <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGz_read <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGz_read) <= LIVE_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBf63 : 0 <= Bf < 2 ^ 63.
(** With a buffer: the caller's, [len0] bytes, addressable, and the position has room for them. *)
Hypothesis HbE : hb = true ->
  0 < Bf /\ Bf + len0 < 2 ^ 63 /\ client c sE sp Bf len0 /\ buf_homeA cl_live c sp Bf len0
  /\ acc bsegs mE Bf len0 /\ rng_class RT Σ Bf len0 /\ gz_used g0 + len0 <= POS_MAX.
(** Without one: out is empty. *)
Hypothesis Hh0E : hb = false -> x_have (g_x g0) = 0.
Hypothesis HuE0 : hb = false -> gz_used g0 <= POS_MAX.

(** gz_read's result at this call, both contracts' at once: [got] in a0, the handle, no more used than delivered;
    with a buffer its bytes there, without one nothing delivered. *)
Definition grR0 (r : G * list Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = wz (zlen (snd r))
  /\ gzh s' m' A (Some (fst r)) /\ gz_er (Some (fst r)) /\ rd_ok rd_eof (Some (fst r)) s'
  /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + zlen (snd r) /\ zlen (snd r) <= len0
  /\ g_fd (fst r) = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x (fst r))
  /\ (if hb then bytes_at bsegs m' Bf (gz_bytes (snd r)) /\ GzReadContracts.rd_arr bsegs m' Bf len0
      else snd r = [])
  /\ errno_cellA m'.

(** The contract's result relation is implied by it. *)
Hypothesis HR : forall r s' m' a0', grR0 r s' m' a0' -> R r s' m' a0'.

(** gz_read's contract's post at this call. *)
Definition grQ (r : G * list Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo X [] (fun r => owned (Some (fst r))) R r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_read <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_read)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst r))).

Lemma grK_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 240 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 240 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

Lemma grK_sp' : bv_unsigned (wz (usp + -240)) = usp + -240.
Proof. pose proof grK_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

Lemma grK_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

Lemma grK_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

Lemma grK_buf_errno : hb = true -> forall x, Bf <= x < Bf + len0 -> outside ERRNO_IV x.
Proof using HenvE HartE HbE HlenE Hstk AF law_errno_cellA.
  intros Hb x Hx. pose proof HenvE as (HenvE0 & HtpE & _ & HclL & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [| exact I].
  destruct (HbE Hb) as (_ & _ & _ & Hhome & _).
  destruct (Hhome ltac:(clear - Hx; lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (af_live_range RT AF Σ mE _ _ HartE (HclL _ Hin)) as (_ & _ & Hr).
    unfold TP_A, SEGTOP_A in *. clear - Hx H1 H2 Hr. lia.
  - pose proof Hstk as (Hs1 & _). unfold RT_STACK in Hs1. clear - Hx Hst Hlo HlenE Hs1. lia.
Qed.

Lemma grK_X_errno : forall x, outside X x -> outside ERRNO_IV x.
Proof using. intros x H. exact (grK_X_errno_gen hb (Bf, Bf + len0) x H). Qed.

(** In gz_read's body: what the gz layer owns at the frame's sp, the client framed since the entry, the handle,
    the caller's buffer its own (when there is one), the runtime at [Σ'], at most [crs] credits and [lvs] live
    chunks spent, and the live chunks kept. *)
Definition grI (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -240)) tp lo
  /\ frame c sE st mE m sp X
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ (hb = true -> client c st sp Bf len0)
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)).

(** The handle's fd is the entry's, its position no lower. *)
Definition grFrom (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** The caller's buffer with [acc] delivered: its first bytes are [acc]'s and the rest is still an array; without
    a buffer, out is empty and nothing is delivered. *)
Definition grBA (m : mem) (g : G) (acc : list Z) : Prop :=
  if hb then exists rest : list byte,
               u8arr bsegs m Bf (gz_bytes acc) /\ Z.of_nat (length rest) = len0 - zlen acc
               /\ u8arr bsegs m (Bf + zlen acc) rest
  else x_have (g_x g) = 0 /\ acc = [].

(** gz_read's return of [zlen got], after writes [W] inside its frame and what the handle owns (or none): the
    contract's post for the handle [g'] the memory then holds. *)
Lemma grK_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g g' : G) (got : list Z) (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32)
    (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (grB_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (zlen got) W P m)
                         ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono bsegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 + zlen got -> zlen got <= len0 -> grFrom g' ->
  (forall m', munch W m m' -> wmono bsegs m m' ->
     if hb then bytes_at bsegs m' Bf (gz_bytes got) /\ GzReadContracts.rd_arr bsegs m' Bf len0 else got = []) ->
  frm0 fc ->
  implMA (mret (g', got)) st grQ cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g g' got W P F fc Pm cf Hcrs Hlvs Hinv STKf HM' HA Hw Hsub AMW Hgz' Her' Hm' Hrok' Eo
         Hused Hzl [Hfd' Hxp'] Hbuf Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -240)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [lia| split; [exact SP0| split; [exact VS0|
    split; [lia| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  rewrite <- Eo in Henv1, Hlive, Hbd.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] X Hfr1 ltac:(lia) (fun x _ => I)))|].
    split; [apply keeps_nil|].
    apply HR. unfold grR0. cbn [fst snd].
    split; [reflexivity|]. split; [exact (Hgz' m' HP MU WM MI)|]. split; [exact Her'|]. split; [exact Hrok'|].
    split; [exact Hm'|]. split; [exact Hused|]. split; [exact Hzl|]. split; [exact Hfd'|]. split; [exact Hxp'|].
    split; [exact (Hbuf m' MU WM)| exact (grK_eca _ _ _ _ _ _ Henv1)].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** Writes inside gz_read's frame and what the handle owns (or none), with the runtime state kept: the invariant
    for the new handle. *)
Lemma grK_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z)),
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall m'', munch W m m'' -> wmono bsegs m m'' -> ART RT Σ' m'') ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) ->
  grI crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' W Hinv STKf MU Hsub WM MI AMW Hgf' Her' Hm' Hrok' Eo.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -240)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -240)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -240)) tp lo Henv1); [rewrite grK_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] X Hfr1 ltac:(lia) (fun x _ => I)))
            (conj Hgf' (conj Her' (conj Hm' (conj Hrok' (conj Hcl
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV LK))))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The caller's buffer does not meet the state block. *)
Lemma grK_buf_apart : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  hb = true -> grI crs lvs Σ' st m g -> Bf + len0 <= A \/ A + 248 <= Bf.
Proof.
  intros crs lvs Σ' st m g Hb Hinv.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & _ & Hgf & _ & _ & _ & Hcl & _).
  destruct Hgf as [[Hfile _] _].
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ (proj1 Henv) (Hcsp c st sp (wz (usp + -240)) Bf len0 (Hcl Hb)
                                                          ltac:(rewrite grK_sp'; lia))) as Hsep.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D.
  cbn [fst snd] in D. rewrite <- Hfile in D. unfold GZ_STATE_SIZE in D. exact D.
Qed.

(** The caller's buffer in gz_read's body: accessible and of its class at the current runtime state. *)
Lemma grK_buf : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  hb = true -> grI crs lvs Σ' st m g -> acc bsegs m Bf len0 /\ rng_class RT Σ' Bf len0.
Proof.
  intros crs lvs Σ' st m g Hb Hinv.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  destruct Hinv as ((_ & _ & _ & Hcl1 & _ & _) & _ & _ & _ & _ & _ & _ & ART' & _ & SP0 & VS0 & _).
  destruct (HbE Hb) as (_ & _ & _ & HhomeE & HaccE & HrngE & _).
  destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2) | Hst].
  - pose proof (Hcl1 _ Hin) as Hin'.
    destruct (af_acc_live RT AF Σ' m p k ART' Hin') as [_ Hacc].
    split; [exact (ggA_acc_sub m p k Bf len0 Hacc H1 H2)|].
    left. exists p, k. split; [exact Hin'| lia].
  - exact (bs_stack_sub RT AF Σ Σ' mE m usp Bf len0 len0 HartE ART' SP0 VS0 ltac:(lia) Hst ltac:(lia) ltac:(lia)
             HaccE HrngE).
Qed.

(** Each byte of the caller's buffer is client memory at the current runtime state, at gz_read's frame sp. *)
Lemma grK_bufcl : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) x,
  hb = true -> grI crs lvs Σ' st m g -> Bf <= x < Bf + len0 ->
  aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -240) x.
Proof.
  intros crs lvs Σ' st m g x Hb Hinv Hx.
  destruct Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
  pose proof (Hcsp c st sp (wz (usp + -240)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  pose proof (LAWC Σ' c st m _ (wz (usp + -240)) tp lo Bf len0 x Henv Hcl' Hx) as H.
  rewrite grK_sp' in H. exact H.
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma grK_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp -> munch [] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & _ & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps bsegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
    cbv beta. cbn [disjoint_from]. exact I. }
  eapply (grK_inv_write crs lvs Σ' st m m' g g [] Hinv STKf MU);
    [intros x _; exact I| exact WM| exact MI| | | exact Her| exact Hm| exact Hrok| reflexivity].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' [] lo ART' LOW' MU' WM'). apply wclient_nil.
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** After a callee that framed nothing of the caller's (its [frame] at gz_read's sp with no footprint): the
    caller's frame since the entry, its buffer still its own, and what [grBA] says, for a handle with the same
    x.have. *)
Lemma grK_ba_call : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st st2 : St) (m m2 : mem) (g g2 : G) (acc : list Z),
  grI crs lvs Σ' st m g -> frame c st st2 m m2 (wz (usp + -240)) ERRNO_IV -> x_have (g_x g2) = x_have (g_x g) ->
  grBA m g acc ->
  frame c sE st2 mE m2 sp X /\ (hb = true -> client c st2 sp Bf len0) /\ grBA m2 g2 acc.
Proof.
  intros crs lvs Σ' st st2 m m2 g g2 acc Hinv Hfr2 Eh HBA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hinv as (_ & Hfr & _ & _ & _ & _ & Hcl & _).
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -240)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => H)) as Fr0.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -240)) ERRNO_IV X Hfr2
                                                  ltac:(rewrite grK_sp'; lia) grK_X_errno))|].
  split; [intros Hb; exact (Lcf c st st2 m m2 sp ERRNO_IV Bf len0 Fr0 (Hcl Hb))|].
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m x)
      by (intros x Hx; exact (Lck c st st2 m m2 sp ERRNO_IV Bf len0 x Fr0 (Hcl Hb) Hx (grK_buf_errno Hb _ Hx))).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m2 _ _ Hba). intros x Hx. apply KB. rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m2 _ _ Hu). intros x Hx. apply KB. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. destruct HBA as [Hh Ha].
    split; [rewrite Eh; exact Hh| exact Ha].
Qed.

(** After writes inside the state block: what [grBA] says (the buffer is apart from the block). *)
Lemma grK_ba_head : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (acc : list Z),
  grI crs lvs Σ' st m g -> munch [(A, A + 248)] m m' -> (hb = false -> x_have (g_x g') = 0) ->
  grBA m g acc -> grBA m' g' acc.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#$[kp%1p%2p%3p%4p'2g0000S10g000NS11g000mp,2RTO1p,2Stg002HS12g002kS13g003IS14Q!s%1g003nS15O1O1S16O1S17O1!s$%S18O1S19g004SQ12Q13Q!sD%S1:O1pB1!tR$;Q1;g0055p,3ptrp,2DSp,2ISO3S1<Q1<g006RS1=Q10O1g0072f8f7f6f5f4f2O6g008]g00:9S1>g00:YS1?Q10Q10O2S1@g00;9!s6%p,4addrg00;Y!t=3p,2g0O4O1S1Ag00=6S1BQ!s1%SS1C!ui/>1S1DQ!s%,!uu&EO1S1FO1S1G!uz,HO2S1IO!s]$VS1JQ1@O1O3S1Kf5f4O3g00?6S1Lg00?PS1Mp,2hbg00@0S1NO3S1OQ1LQ!wp$@PS1Pg00AmS1Q!u53f4O4!v=$CGS1RO3!v}%g00CeS1Sf7f5f3!t<$EQ!t1'EmS1TO2g00FMS1U!t6$!tN%Q1TO3S1Vg00FmS1WQ1VO1S1XO2Q1UQ1VQ1XQ1Mp-0!sq'GFS1YQ1=Q1:O1S1ZQ1Zg00G`S1[g00H;S1\g00IUS1]f:p,2Bfg00K2S1^f7O1O4Q1[!u]+LPS1_g00M0S1`Q1:f0O2O1S1ag00MPS1bp,4len0g00MmS1cQ10f7O2S1dO2O3Q1\Q1]f:Q1B!t6$Q1dO2f0O4O2O2i204restpB0120O2!tE+Q1PQ!vr67O4O1Q1RO3!sM$!zA%f6Q1J!s0$O3O2i212hbn0112100020100f0Q!vZ$OHf?f>f=f<f;f9f0f6O8g00Q=S1eg00QWS1f!tv'!uK&O2S1gQ1AO2Q1fQ1I!sB$O2!wl$R3S1hQ1MQ1T!s+$Mp-!t9$YQ!w7$!uC$!us$=!up&^f:!v{0Q1aQ!v]+Q!vX%:O2S1iO2O3S1j!sf'!v[,iO2S1k!v^'!vVK:!vV+S1l!vY/9!vY,S1mO2!vV1!t,$1S1ng00RQS1o!zN,!ue?>!ue6!uA'>Q!u43S1p!u7E;!u7-qQ!tx=rf4Q1Tf1O6!wM@9!wMD9O2S1s!{#-!wJ-s!{#,!wG,!t<%p!v,@;!tED;O2S1t!tE->!tE,t!tE5f0!t80@!t8+<!t8D<O2S1u!t8-@!t8,u!t8,!t',A!t'+=!t'2_Q!~v%1O2O1!t74=O2S1v!t7-A!t7,vO2f1O4!v^,!uC-!sJ'^f?!uCD?O2S1w!t2-B!t2,w!vU9!sM$C!t2<!uJ'4!uJ8@O2S1x!t>-D!t>,xO2f4!uJ%!st45!st8AO2S1y!st-E!st,yO2f5O4!v>6F!u2+C!v>DCO2S1zO2S1{!t3+F!t3,z!vA9!u217!u2%!sg,H!sg,!t3$DO2O2f8O4g00RmS1|g00STS1}g00SnS1~!so$!#>H$1O2g00TEp,2RTp,2ΣO2O2S20p,5fk_ofg00UfS21O1O2S22g00WIS23!#7,%BQ1_Q20O1S24Q1_!s['Q!sV$1S25O2S26!sK$3!sh%7g00XkS28Q11!tP$}!uP$fg00YPS29Q22Q26g00Z2S2:!sK$1!sQ'0!#;N$ZXS2;!s\$!s%%Bg00[8S2<Q20Q24g00[[S2=Q10Q24O2!tc0Q25Q!sA&!tj$>OBQ23!to'!sA&!t}+O<p,4HfkEO4S2?Q27Q1|!xN$}p,7skip_fk!uj12S2@!v8$R!sH'crO2S2A!zE&f!vD$!sb'!t^$O2S2BQ2AO2S2Cg00\5S2DQ2@Q2AQ!s?$Q!vK4Q29!sk,!sx4!u:&!s;/!u|7>O<g00\^S2E!t3$AQ2=p-0!tX$Q1L!s1%Q2AO3eO3O6p,5HresSO4S2FQ2C!v%-!y@+]DS2GO1!v14H!sP4^gS2I!sP6J!sP4`JS2K!sP6L!vn'Rp,5cr!sA$G!sA%M!sA6I!sA%N!sA6K!sA%O!sA'!#4b$!x+'!t+2!sx2!s5,!te&P!slCK!slGQ!u}%Q1~Q1~!sl'lvp,5lv!u`/R!s8,!uW&S!s8,!sr&T!so@!us&U!so4V!so4WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_!{R0!w}'G!~p%`!{X&a!sI6I!sI%b!sI&c!sI6K!sI%d!sI&eQ1[Q!x^%!xI%!x4%!wL%!vd&!wR&!{x-lvO1!s|%!vl-1S2fO2S2g!s@0!ta&hO2S2i!s@0!#58%jO2S2k!t4H!u2&lO2S2mQ!sz%nQ!sh%oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xQ2DQ2HQ2_Q2aQ2w!#3#9!w@-Q2`!#5M&`!~j:!sz$JQ2^Q2cQ2v!szBIO1Q2b!sz'b!sz?LQ2]Q2eQ2u!szBKO1Q2d!sz'd!sz?MQ2\!s+$tQ2E!s/$M!#4l&M!#4l+MQ2MO3eO3!sZ$NQ2!y<$2s!sZ$N!s%$!sZ%N!sZ,NQ2N!sZ,OQ2Z!s+$r!sZ$O!s%$!sZ%O!sZ,OQ2O!sZ,PQ2Y!s+$qg00amS2yQ2PO1!sB$QQ2X!s+$pQ2yQ2Q!s=&TQ2WQ2kQ2o!vA8Q2SQ2iQ!#;U6Q!#;P0Q2<Q2RQ2g!sSJ!zj,!zw3!#9<2lv!~c%z!|D0Q2f!wv'fO2OB!|G0Q2h!sC'!{R${!sF/!x@$j!sF'!{j$|O<!uu:VQ2n!uuLUQ2m!uuez!}n0Q2l!ty'l!u^9!uS8|O<O6!s$3p,4HresO4S2}Q2xg00bKS2~!#=Z/1fQ1R!#=Z3S30Q2~!#4123!sU'!vd$32Q2!#Cg$0fJO2S33!su-Q33O1O2!sk%!#<=,1S34!sk'5O2S35Q2~!#AH$!sa+!#CG%36!sA$0O1S37!sZ'4O2S38!tj0!#6Q$39!sI'fO2S3:!tH0!sI&;!sI'`O2S3<!sl0!#61$3=!sI'lO2S3>!sI0!#7H$3?!sI'hO2S3@!t70!sl&A!sI'dO2S3BQ!w:,!#7Q$!w:2!{X&3C!sr0!t=&D!sr'bO2S3E!w:'@g00c0!#Gs13FO1S3G!wL-F!t$%H!s]':!wq%I!wq0IO!#Hk$dOS3JQ!#_O%!#_8$3K!s6$DQ!#_7$S3LO2S3Mg00e7S3NQ1RQ3KO2S3O!sv&3LO2Q!s?$g00eSS3PQ3K!s<$S3QO2!#bQ%3R!s/'S!s^'!sl$Tg00f0S3Ug00fLS3V!sc%f1O3pB0000i222HapB0122S3WQ3TQ3U!si'QO2S3X!t$%pB1!sI$Yg00g0Q1A!u>$7O1S3ZO2S3!#Bz%!#[-+RQ3Z!s1'g00gaQ1A!s9$S3\O2S3]!s~+!u-$^Q3JQ!v<&GO1S3_O2S3`Q!v#,_!v#'Q!uz&!sH$a!uz,b!s/'c!u=&!ue&_!ue,!u_'d!u_1aO2S3e!u_1fp,5HBf63!#EN,2B!{s$gQ3N!#Nu$!vA%!zw$iQ1[Q3gQ3h!xx,!~'%^O2O1O2f0!sE%f6Q2=g00hAS3jg00hg!wv'O2Q3OeS3kO1Q3bf:Q!s0%Rp,3HbEf\O1!t2$N!tZ,!s6'g!tX$Q1[p,6clientp,1cp,2sEp,2sp!sU$!#_v&5Q1[g00iHp,2Clp,7cl_live!sY'!sT16!sT%k3Q1]p,2mE!sD04!sD%lL!|H,!sF3f!#ON$mm!#hm9!#a]'g00oPO2!s$/S3lQ10Q1Jg0113S3mO1Q1=Q3mO1g011_S3nQ10f!|}$12=S3o!#jq%12[S3pg013?S3q!s;'3jS3rg014IS3sQ3sg014iS3tg015IS3uQ!sQ&Q3rQ!sG$Q!sB%mS3vQ10g016XS3w!ta$RO2S3xg017;S3yg017bS3z!sA$5O2S3{O4g018ES3|O7S3}g018eS3~Q3sO1Q3}O8g019G!tA,tO2S40g019if0f2Q2=!#dG$O2Q1LQ1Mg01:[f0f2O2Q1TO3dg01;G!tZ%f1O3O4S41i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!{~$6!sr$fQ1Rf0!}p'f1!|n'!{~$6f!#Wu'0feO2O1fJO2i277__arith!s}$7i283HbE!s3$8i297__sat68!s7$9i2:!s7&5!s7$:i2;2H!}R%;i2<1H!s1$<f1f0O2n20010!s#$!#c4$000i2=1a!sb$=i2>!ss&4!s7$>!sy'?!s=&6!s7$?i2@!s7&7!s7$@!tZ'A6cstr13!s6$Ai2B!s6%2!s6$Bi2C!s6%1!s6$Ci2D!s6%0!s6$Di2E5cstr9!s5$Ei2F!s5$!u`%Fi2G!s5$!tA%Gi2H!s5$!ta%Hi2I!s5$!u|%Ii2J!s5$!u>%Ji2K!s5$!tg%Ki2L!s5$!tf%Li2M!s5$!te%Mi2N!s5$!td%Ni2O4cstr!s4$Oi2P5Hres!sC%Pi2Q6HresS!s6%Qi2R5HfkE!s5%R!#4l&cQ10fE!};$42eQ42g01;f!#_%2J!#_%'G!#_%CGO2S43!#`3,J!#^='43O2S44!#_%0f:g01<@S45!sV&I!t;+F!#bJ9:!#aT7FO2S46O2O3S47!sr'!tJ,6O2S48f:O4S49O2g01<[S4:fJ!t?1f6Q19!#8[$!s=$g01>GS4;Q18f0O2S4<!#:?$4<!#`d+!tf&!v>'2!s&$2O2fFf1Q45Q1W!#9T&AQ!sp%1O2S4=!sp&=Q1I!sW$1S4>Q3UQ1o!ue/Q1^fH!s}%!s=$!ti+!sr&!x&$?!sr&?!td'f0!tR%i2S1z!w0$Sf!vH'HO2S4@g01?1!t$$6!s{0!te-!vZ'@!sr%Q!#_J$!#\M$2}Q2xQ!#G>130Q31Q32Q34Q!#E{,36Q37Q38Q39Q3:Q3;Q3<Q3=Q3>Q3?Q3@Q3AQ!#Cw43CQ3DQ3EQ3GQ!#Bj-MO2S4A!#Bj-4AO1O2Q3MQ3SQ3WQ3YQ3[Q3^Q3`Q3cQ3dQ3fg01@]!#@+'4B!w\$!yn$3ZQ1RO3O1!y~'AQ1Bg01A>Q3Zg01A[!s]'O2Q3\O2!#zC&S4Cg01B8!sE%Q2=Q3jg01B!#@R,ZO2eO3S4DQ1[Q3]Q3NQ3\!sr&S4Eg01CES4Fg01C!#Aq+4GeS4HQ4G!#@''!#?^/!yd4!v/$I!w}&I!yd+!#?q'5Q3UQ3Tf:f0!#88$012=S4JQ3TQ3epB1!s5$Kf;Q3kO1S4LQ3bf8!s[&@!s[1M!s[$X!s['NfA!s[&O!#@Q+fO1Q!#=i%!s%2>Q3mg01EES4Pg01F1S4Q!#<a$FZS4R!s1%GCS4SQ!s%1g01GbS4TO!#L}$4UO1S4VO1S4WO1S4XO2S4YQ!ss$Q!sn$Q4VO2S4Z!s4'T!~w%[O3g01HAS4\O2!t^%Q4P!s_1SQ4XO!}X$]!s?1WO2S4^!s:'Z!sC1UO2!sg-T!}g$3O3S4_O3O3Q!t>%JQ3mO1!s7$!#@o+HmS4`!s_$!s+,g01IKS4a!#}O&!sG/!#AD$6O2f6Q!sH&O4!s2/O4f2!sX'!sh3!s6+!sl%4O2O4!sX$1!t20!s^C3!s^%!th2!tn/5!tn=!tz1O4S4bQ!#CZ%Q3p!#B}6Q!#C<8Q3v!t?$xQ3yQ!#Bu%!$-X$!$1C$2S4cO4Q3|O7Q!#Br'p!#D-9IiS4d!tKV!tE%4Q1!#PD$4e!t[-!#Ox%2S4f!tV+!ss?4fg01JMS4gg01K4S4h!s<$e!sv-4!uV$6!{o%O2S4iO3S4j!t,&!u_GKW!u\U!tW3D!tW$E!tR'kO3!ul${!u\I!ss$3{Q!#H3%H!}R%lQ3yQ4e!u@K!t2Bcg01L;g01Lb!s6$kQ4iO3!x|I!z,D4g!ub/!sr%g01ME!s]8!ymX{!v+$!yMKQ4gQ4l!vY+O6O8O8O8S4mO8O8Q40Q4!#Ds$!#E?$!#ET$5!#J/$i2T4__x!#81$Ti2U4__x3!s4$Ui2V4__x4!s4$Vi2W4__x!s^%Wi2X4__x6!s4$XQ!#8=5fQ1Rf!#}x&ff4f2O2Q3Nf2Q1Bf4f6!#?=%1e!#PN$f5f4O2!#Li$!s6$2!y2$f5!sL%LQ10f7Q1bf5f8O2O3!#<S$!t/-5f6!t/%6!st$!yp%2O2g01Mi!#W0-!#W</4n!s;2126!s+$T!s+$U!s+$V!s+$W!s+$X!#B$'oO2!#Em+cO2O1!#Rv-!#=5%XO2Q1AfEfVfgf[p,3HA0O;!wH$!#JQ$!#MH%!s+$@i2Y2z!#Mx$Y!s+$:!s+$!#L`$Yi2Z2H!wb%Zi2[2H!w|%[!#M\11!#M\+!s^$=!#>t5KO2S4o!#>t%o!#>t'ei2\2H!yC%\!s+$!ty%<!tU-!ta%?!u#%!u3-B!s+$C!s+$D!s+$!#P+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri2]2Hx!s2$]Q4FO4g01NFQ1KQ4=O2S4pe!#@8%]i2^1x!s1$^O6Q45Q47Q49f2Q!#Ii$Q48f:f1!#Ib'Q44Q!#IQ/Q44!xH,;!#IJ4!#Hx$!#G7~!#G7LLO2S4q!#G7/q!#G7DQ4BQ4CQ4DQ4EQ!#EEN!t=$r!vJ&r!#EE94JQ4KQ!#Dy,4MQ4NQ!#DU-eO!#DU>!#Bu,!#Be'^Q4[!#B+,!sM2YQ4_!#BH=Q!#?LD!#7OV4j!#7OT!#<;$jQ4c!#:0'!#:2d3yQ4i!#:~2!#8NF!#8F$!#8>$!#86$!#8-$!#7~<!#}L%f3f5O2S4sf!z'$Nf1!|G$sf4!#8#&fQ1Rf6O2Q!#6b]n!#6b-b!#6b9W!#6b$VfXfffZ!#6bB!s+$!#6\5!#6V$!#6P[JO2S4t!|#&t!#6P+!sW$!#6J~!#6JWQ4FO4Q!#61,!#6+&!#Hc$i2_2Hz!sQ$_i2`2Hu!sF$`i2a3Hrl!s3$a!vC?012<i2b3Hb!#n8$b!sSC!s+$0!sL+1!sL,12^000i2c3HBA!ta$cp,2hbf1O6i2d2D!s;%di2e2Hb!sn$ef0O1Q1Xg01Od!sS%0O2Q1OQ!$Ji%NQ1nQ!$H8-rf4Q1Nf!#j&$Q!$I508!$Lh-!sE$qQ1m!s/'!sN,:!sN/!$=q+!$H97=!$Mz7<!sh,Q45!sg@>!sg8=!sg,f:f5O1f0O!#CE$2i2f2_!#eM$f!#eM50!{E-!v~&0O!#cL$e!vr,i2g1si2h1ei2i1n!sh$12g01021112h1112i!s[$gQ!$T-%4O3!sg%ci2j3Hh'!s3$ji2k2M!#3x$ki2l4Hinv!s4$li2m3acc!s3$mi2n2g!sY%ni2o1g!s1$oi2p2m!s=%pi2q1m!s1$qi2r2!$RF%ri2s3Σ!sJ%si2t3lvs!s3$ti2u3cr!s3%uo").
Qed.

(** gz_fetch(state) from gz_read's frame, out empty: by [PGzfetchB.gz_fetch_stmtAE] (its full budget, which must
    be left); its post with the budget counted from gz_read's entry. *)
Lemma grK_fcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * Z -> St -> config -> Prop),
  crs + cr_of FGz_fetch <= cr_of FGz_read -> (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> mat_stable PM' -> fdfs_only PM' -> x_have (g_x g) = 0 -> frm0 fc ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st ra' (wz (usp + -240)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                  t3 t4 t5 t6 F fc GRB_FETCH m)) cf ->
  (forall r st2 cf2 (Σ2 : rts RT),
     ASTA RT Σ2 (fun _ => True)
       (fun ms' => gz_post bsegs (envA Σ2) frame ra' (wz (usp + -240)) gp tp y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                     c st m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
                     (fun r0 s' m' a0' =>
                        GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A
                          r0 s' m' a0'
                        /\ (snd r0 = 0 -> g_eof (fst r0) = 1) /\ errno_cellA m')
                     r st2 ms'
                   /\ rt_after_f RT Σ2 (bv_unsigned (wz (usp + -240))) lo m (ms_mem ms')) cf2 ->
     rt_frames RT Σ2 = rt_frames RT Σ -> rt_credit RT Σ - (crs + cr_of FGz_fetch) <= rt_credit RT Σ2 ->
     rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
     (length (rt_live RT Σ2) <= length (rt_live RT Σ) + (lvs + lv_of FGz_fetch))%nat ->
     live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g0)) (owned (Some (fst r))) ->
     Q r st2 cf2) ->
  implMA (gz_fetch gops gfuel g) st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6
         F fc cf Q Hb1 Hb2 Hinv HM' HFD Hh Hfc HA HQ.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hstk as (_ & Hs3 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (CALL : call_ok RT Σ' m (wz (usp + -240)) lo).
  { unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
    clear - USP16. Z.div_mod_to_equations. lia. }
  assert (PRE : GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A st m
                  (wz A)).
  { split; [split; [exact Hgf| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok]. }
  pose proof (FETCHAE g A Hh) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - exact (conj PRE (grK_eca _ _ _ _ _ _ Henv0)).
    - constructor.
    - rewrite grK_sp'. lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - exact CALL.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros r st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  apply (HQ r st2 cf2 Σ2 HC); [rewrite FRS2; exact FRS| lia| rewrite SP2; exact SP0| rewrite VS2; exact VS0| lia|].
  exact (live_keep_trans _ _ _ _ _ _ _ LK LK2).
Qed.

(** The handle's head as the walks take it ([gunA_hd]: junk and again as word cells), and the rest of the relation
    (PGzgetsOkB's [gA_rel], here). *)
Lemma grK_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem bsegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ (16 <= length pad0)%nat
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split.
  { pose proof (PGzlookB.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** After stores inside the head ([(A, A + 136)]): the invariant for a handle [g'] that differs from [g] only in
    fields the head holds, given the new head cells (as the walks leave them) and [g']'s field facts
    (PGzgetsOkB's [gA_head_move], here). *)
Lemma grK_head_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' A
    (gunA_hd (x_have (g_x g')) nxt' (x_pos (g_x g')) GZ_READ (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
             inp outp (g_direct g') (g_junk g') how (g_again g') start eof past' (g_level g') (g_strategy g') rst skip'
             (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> g_fd g' = g_fd g -> owned (Some g') = owned (Some g) ->
  gz_ok g' -> gz_er (Some g') ->
  grI crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1
         p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU WM MI GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Efd Eo Hok' Her'.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hm' : g_mode g' = GZ_READ) by (rewrite Emode; exact Hm).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (_ & HA' & HA63).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (grK_inv_write crs lvs Σ' st m m' g g' [(A, A + 136)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [rewrite Eself; exact Hfile|]|].
    + assert (Kt : keeps bsegs (GzKeepB.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps bsegs _ _ m m' MU WM). unfold disj_all, GzKeepB.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
      assert (GH'' : rw_cells bsegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookB.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hzs, Hz |- *.
      exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
               skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
               (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
               (or_intror Emsg) Kt GH'' Hf').
    + intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
  - exact Her'.
  - exact Hm'.
  - exact (sk_rd_same rd_eof g g' st Hrok Efd Emode).
  - exact Eo.
Qed.

(** After the direct arm's two stores inside the stream's public part (avail_out := [k], next_out := [bp]), the
    head as it was: the invariant for [set_aout k g] (by [GzRFrame.gz_rel_hz], as PGzfetchB's GZIP arm). *)
Lemma grK_zs_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (k bp : Z)
    nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat -> 0 <= k < 2 ^ 32 ->
  munch [(A + 136, A + 184)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' A
    (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
             inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
             (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti bp k to p1 p2) ->
  grI crs lvs Σ' st m' (set_aout k g).
Proof.
  intros crs lvs Σ' st m m' g k bp nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hinv STKf Hfields Hmem Hz Hdisj Hrng Hfile L16 Hk MU WM MI GH' ZS'.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (Hgok & HA' & HA63).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  assert (Hm' : g_mode (set_aout k g) = GZ_READ) by exact Hm.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (grK_inv_write crs lvs Σ' st m m' g (set_aout k g) [(A + 136, A + 184)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - split; [split; [exact Hfile|]|].
    + assert (GH'' : rw_cells bsegs m' (addr (g_self g))
                       (head_cells addr (set_aout k g) nxt inp outp start skip how eof past rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookB.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hz, ZS' |- *.
      refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                (KitBW.zrd_frame_of_keep addr zrd dblocks Hzrd) (KitBW.zri_frame_of_keep addr zri iblocks Hzri)
                m m' g (set_aout k g) nxt inp outp start skip ni ni bp ti to how eof past rst k pad0 pad1 p1 p2
                nxt start skip no how eof past rst ao Hfields Hmem Hz Hdisj Hrng _ WM GH'' _ _ Eain
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      * eapply munch_weaken; [| exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
      * change (s_ain (g_strm (set_aout k g))) with (s_ain (g_strm g)). rewrite Eain. exact ZS'.
      * exact (grA_aout_fields addr g k inp outp nxt start skip ni no how eof past rst ao bp k Hfields Hm).
    + intros g1 E. injection E as <-. split; [exact (grA_aout_ok g k Hgok Hm Hk)|]. split; [exact HA'| exact HA63].
  - exact (grA_aout_er g k Her).
  - exact Hm'.
  - exact (sk_rd_same rd_eof g (set_aout k g) st Hrok eq_refl eq_refl).
  - reflexivity.
Qed.

(** After an interceptor that wrote [n] bytes of the caller's buffer at [d] ([rt_after], and its [rt_pres_ex] at
    gz_read's frame): the invariant. *)
Lemma grK_rt_keep : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (d n : Z),
  hb = true -> grI crs lvs Σ' st m g -> Bf <= d -> d + n <= Bf + len0 ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -240) (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) ->
     m' a = m a) ->
  rt_after RT Σ' (usp + -240) lo m m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g d n Hb Hinv Hd Hn PRES (ART2 & MI2 & WM2 & STK2).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hcsp c st sp (wz (usp + -240)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  destruct (grK_env_cpy Σ' c st m m' (owned (Some g)) (wz (usp + -240)) tp lo Bf len0 Henv ART' Hcl' LOW'
              ltac:(rewrite grK_sp'; lia)) as [Henv2 Hfr2].
  { intros a Ha Hout. rewrite grK_sp' in Ha. apply PRES; [exact Ha| lia]. }
  { exact WM2. }
  { exact MI2. }
  { rewrite grK_sp'. exact STK2. }
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henv0 Hcl') as Hsep.
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
  { intros x Hx. split; [| apply WM2].
    destruct (ggA_not_outside (fp_of addr (owned (Some g))) (bv_unsigned x) Hx) as (lo1 & hi1 & Hin & H1 & H2).
    apply PRES.
    - right; right; left. unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p k] & Ep & Hin).
      injection Ep as <- <-. rewrite Forall_forall in Hlive. exists (addr p), k. split; [exact (Hlive _ Hin)| lia].
    - rewrite Forall_forall in Hsep. pose proof (Hsep _ Hin) as D. cbn [fst snd] in D. lia. }
  assert (EX : X = (Bf, Bf + len0) :: ERRNO_IV) by (rewrite Hb; reflexivity).
  refine (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok (conj Hcl (conj ART2 (conj FRS (conj SP0 (conj VS0
            (conj CR (conj LV LK))))))))))))).
  - split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf| exact Hbd]]]]].
  - rewrite EX in Hfr |- *.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (usp + -240)) [(Bf, Bf + len0)] ((Bf, Bf + len0) :: ERRNO_IV)
                                           Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => conj (proj1 H) I))).
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The copy loop's register file (PGz_readBW's [grB_lr]): s0 the state, s1 [got], s2 x.have's shadow address,
    s3 [left], s4 = &err, s5 = &how, s6 = &x.next, s7 the shadow base, s8 = 0xffffffff, s9 = &x.pos, s11 [bp]. *)
Local Notation gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got :=
  (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 (wz (A ≫ 3 + SHB)) (wz left)
       (wz (A + 120)) (wz (A + 72)) (wz (A + 8)) (wz SHB) (wz 4294967295) (wz (A + 16)) x10 (wz bp) t3 t4 t5 t6).
Local Notation frM := (grB_frM A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
(** The copy loop's frame with the request [k] at 132. *)
Local Notation frN := (grB_frN A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** __asan_memcpy(buf + got, x.next, k) from the copy loop, by the runtime's contract: [k] more bytes of out in the
    caller's buffer, the state block and the frame as they were. *)
Lemma grK_cpy : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest : list byte) (w : list Z) (k nxt left op osz : Z) (j0 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 k) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRB_RC) u0 u1 u2 (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz ((A + 8) ≫ 3 + SHB))
                 u3 u4 u5 u6 (Bf + zlen acc) left (zlen acc))
             F (wz e_asan_memcpy) fc None m (seg_rom bsegs))) cf ->
  0 < k -> zlen acc + k <= len0 -> zlen w = k ->
  u8arr bsegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr bsegs m (Bf + zlen acc) rest ->
  bytes_at bsegs m nxt (gz_bytes w) ->
  In (op, osz) (rt_live RT Σ') -> op <= nxt -> nxt + k <= op + osz -> op + osz <= lo -> 0 < op ->
  (Bf + len0 <= op \/ op + osz <= Bf) ->
  (forall (m'' : mem) (u0' u1' u2' a1' a2' a3' a4' a5' a6' a7' u3' u4' u5' u6' : word) (F' : bvmap 5 word) (c'' : config),
     grI crs lvs Σ' st m'' g -> (forall x : word, A <= bv_unsigned x < A + 248 -> m'' x = m x) ->
     rw_cells bsegs m'' (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 k) ->
     u8arr bsegs m'' Bf (gz_bytes (acc ++ w)) -> u8arr bsegs m'' (Bf + zlen (acc ++ w)) (skipn (Z.to_nat k) rest) ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR (wz GRB_RC) u0' u1' u2' (wz (Bf + zlen acc)) a1' a2' a3' a4' a5' a6' a7' (wz ((A + 8) ≫ 3 + SHB))
                    u3' u4' u5' u6' (Bf + zlen acc) left (zlen acc))
                F' (wz GRB_RC) fc None m'' (seg_rom bsegs))) c'' ->
     implMA act st Q c'') ->
  implMA act st Q cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readBK ()) [] "#6V9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000S10g000NS11g000mS12p,2RTO1g01PIS13p-0pB1000Q13p,2Stg002HS14g002kS15g003IS16Q!s%1g003nS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g004SS1?Q14Q15Q19!s\%@O1S1A!tM%S1Bg0055p,3ptrp,2DSp,2ISO3S1Cg006RS1DQ10O1Q1DQ!sa%EQ!s9+0!s%1EQ1>!s%1!s85!s%6g01Q?Q!uj$>1S1F!ua$!uY&GO1Q1>O2S1H!u=';O1!vg$QkS1Ip201g01R`!vd$f0O2f1!s1$Q1I!w'+!s+/g00?6S1Jg00?PS1Kp,2hbg00EmS1LO3S1Mg0072S1NfYfXfWfTfSfRO6g01T9S1Og00IUS1PfTg00=6S1Qg01>GS1RQ1=p,2spO2S1Sg01UWS1T!x-1F!s%'!uT&UO1S1VO1S1W!s7%XO1S1YO1S1ZO2S1[g01V5S1\p,4addrg00;YS1]!wu3p,2g0O4O1S1^p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fJfIfHfGfFfEfDfOOFO4g01WYfX!w@$Y:fY!s/$Z[S1_!{A$f[g01\7S1`fZfYO2Q1Jg01]QS1ag01^XS1bg01`2S1cg01aLS1dQ1=g01b2S1eO2S1fQ!s9$Q1[O2S1gp,2gpp,2tp!tT%!sD'^O2S1h!s4%g00MmS1iQ10fUO2S1jO2!sN'Qp,2BfQ1jO2O2S1k!s>%fQ!sH'fRO2fCfBfAf@f?!s\+g01cUS1lQ1^g00=SS1m!ww/nO2g01d5S1o!s~%p!st&P!tH-Q1^Q1mQ1XO1!sK%q!sA4!y$/!}|$rO1S1sO1!s$$!s[$t!s[4!~H$uO2S1vO2S1w!sG'oO2S1x!s4'm!y}-!s%n!zd$yO1S1z!tt&!s$-S1{!s;5!s$62S1|!uM4:O1S1}!uk%~!sD-lQ1vQ1nO2Q!w3&20Q1kf>f=f<f;OOf:!xt'1eNS21O2S22f9g018eS23Q1>O1S24fWg01g3S25Q1PO1O7O2f8O5g00e7S26g00CGS27fSO2g00QWS28!tM$!yl$WO2fTO2p,4len0!{=$Q10!sC&VO2fUO3g00H;S29Q1Pf[!z4$g00K2S2!|4$O4!sZ%g00LPS2;g00M0S2<Q1@fYO2O1g00MPS2=!t2&!t&&ZO2O2O3Q!s}%]!{6,!sD$[O2O2fZ!}L$hWS2>Q1Pf^fXQ2:fZO1!s>$j4S2?g00:YS2@!#7H$O2S2Ag00;9S2B!s9%fWfVO4g00c0S2C!~%%c!tH%8fXfZO2Q!v-$f[f\O2Q1QfYfXO2!s=+!~K$p,2loO2Q26Q27f[!vg%=S2D!sK%!u0$!va+S2E!sq$!sf%\f[!sf$Bf!s{$1B!#9#F!s%'HQ1IQ1Nf|f{fzfwf@fuO6Q1>g00G`S2F!t2$^Q1RQ1=f!tI$G!tt&G!}B7y!zf'S2HO2S2I!z4%J!x/$AfCf1O1fyf1O1O3!#9C$i201xpB1120Q1OQ1PfBQ1[Q1\Q!#7-hnfmflfkfjfifhfsOFO4!y$&C!x}%2:g01jKS2KQ10fwfuO3!z1$!sK%D!yM1Q!sL%xfvO3O2O2g01jhS2LQ1@g01kFS2MfuO1fwO3O4Q!#8#%p+01@Q1`f~f}!{f&aQ1bQ1cQ1fQ!#7N/DfCfBQ!#7C&!zi&yO2S2N!#7>32N!v{%O!#6~$!~4'Q!#6O'tO2Q1qQ1tQ1wQ1xQ1|Q1~Q20Q2Of:f9f8f7OOf6Q1ff]Q24fEQ!~?/5O5g01kfS2PQ1Pg01mDS2Qp,5nstepg01naS2R!#>r$\f[f}fZf6O:!#>m4!s+5i213c''!xd$1i222F!s2%2i233u6!s3%3i243u5!s3%4i253u4!s3%5i263u3!s3%6i273a7!s3%7i283a!sg&8i293a!sg&9i2:3a!sg&:i2;3a!sg&;i2<3a2!s3%<i2=3a1!s3%=i2>3u!s@&>i2?3u!s@&?i2@3u0!s3%@i2A3m!uE&Ag020CQ!|G&mQ!#EU3!s%X!#9H:6Q!#9+I!s$@S2S!#4,%S2T!u1%!s6$Q2=Q1S!u<$YO1S2UO2S2VO2S2W!uW'Q!sG$}O2g0224S2XO2S2YQ2F!#7X'gaS2Z!sL'S2[Q27O3S2\!sh&2=g023VS2]!|9%,2ΣO2S2^g0254S2_!#5q'S2`!tD+!s9$g026!ta$aQ!td%bQ26Q2Ig00eSS2c!wE'!#?^$2d!#=n0G!ur'eO1S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2!tN$TQ2mQ!{z$Q!{u,Q!{p'HfGfifFfIO:f0!sS'FQ2WQ2l!s\=LfKfmfJfM!s\%!sS%FQ2YQ2k!s\=PfOfqfNfQ!s\%!sS%FQ2\Q2j!s\=TfSfufRfU!s\%!sS%FQ2`Q2i!s\=XfWfyfVfY!s\%!sS%FQ2bQ2h!s\=!~v']!s\%bQ2hp,5Hlawsg0285Q1P!sO$!#H['Cl!#Hu%p,3envp,5framep,6clientO8Q2Fg029W!sa83envO5S2n!sL%;<!sL@o!sL%<]!tR@O5S2p!sP%>D!ss:4S2q!sI%?f!uJKO7S2r!s[%AM!s[CO6S2s!sS%Bo!uK@t!sL%DP!sL<!tO+6S2u!sT%F9!sQ&!sK$!sE&3S2v!sE%Ga!sE9w!sE%IJ!sE9x!sE%K2!sE9y!sE%L[!vMB!xi'6S2zg02NC!uPD!sZ,7S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38!{A=af`p+01Cf_fb!{D%nQ38!{z$oQ37!s_=efdp+01Gfcff!s_%!sV%FQ2pQ36!s_=ifhp+01Kfgfj!s_%!sV%FQ2qQ35!s_=mflp+01Ofkfn!s_%!sV%FQ2rQ34!s_=qfpp+01Sfofr!s_%!sV%FQ2sQ33!s_=uftp+01Wfsfv!s_%!sV%FQ2tQ32!s_=yfxp+01[fwfz!s_%!sV%FQ2uQ31!s_=}f|p+01_f{f~!s_%!sV%FQ2vQ30!s_<p+01Bp+01Ap+01cp+01@!xF$!sk%!sb%FQ2wQ2~!sk@Fp+01Ep+01gp+01D!xR$!sk%!sb%FQ2xQ2}!sk@Jp+01Ip+01kp+01Hp+01K!sk%!sb%FQ2yQ2|!sk@Np+01Mp+01op+01Lp+01O!sk%!sb%FQ2zQ2{!sk@Rp+01Qp+023p+01Pp+01S!sk%zQ2{p,6Hc!#7m%Om!}DK6!~P%Q!t5&!~o/!sK,4S39!sN%S<!sNB:g02Te!tL;!sO'5S3;O2S3<!ug@Wp+01Vp+028p+01Up+01X!ug$39Q3<Q2FQ3:Q3;!sk@[p+01Zp+02<p+01Yp+01\!sk%:Q3;p,5HenvEg02VOS3=!u05!#5O/7cl_livep,9cl_!uu$s!#A\+p,1cp,2sEp,2mEg02X2S3>!#]m47dblocksp,7i!s0%g02YSS3?Q1C!#^4$2O6S3@p,2s!#KM$!#BP$@Q2F!tY'!t9/Q!sQ57S3AQ!#C{%>!s>$!#VV&2Z5O2O3S3B!xB%[WS3CQ2@!tv%!#SW$3DQ3DQ2?Q2AQ!#S[&!#`<'2\8S3E!sU+f0O3O1g02\US3F!s=14S3GQ!#T0%!#Dw&3HO3i2B2pnpB012BQ3@O3!tY%]2S3IQ2A!w//1cO1Q3H!sI$Q3IQ!#UM%1O2S3J!wN11cO1g00TES3K!tA1LO3g00STS3MQ2<Q2AQ3HO2S3Ng00SnS3O!s<%!tF3O2S3PQ2<Q3DQ3@O2!s$/S3Q!z7@`p+01_p+02Ap+01^p+01a!z7%AQ3Q!sD$Q!~x$2Ip+02Hp+02Gp+02Dp+02Cp+02B!}V$Q!zU^!t#$,1cp+02E!t'$Q!zPIQ!zK%+02CO2S3RO6S3S!#Rx$!zL1!~c'!zN'!t7$,2m!t<%!zU$Q1KQ1DQ2AO1!#hg&:9S3T!yt12BfQ2EO4g02]KS3UO3Q3Ui2C2hbn0112C00020000S3VO7!yG%_1S3!#EN4!uM+!vC'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v&5!v[-1^Q3RO!|H&`PS3X!tD3Q3RO4Q!#N,+2b6S3Y!tj4!vw$4g02cSS3Z!{g'e1S3[!uC:6rd_eofQ3R!t^$!uy$Q1M!#6T'!xU'F!~i'!#]5+5!#qM%!t2$fWS3\!y4-+02D!|l%1JQ1DQ3JO1S3]Q!|R'+02HO2Q3L!sK,0Q!#P'&!sC&2^!sC,Eg02h2S3^!se1^!}H1_!sW%!#P~&iPS3`!sH1ap+02JO2Q!s?'!sp%!#OZ$!}~+!#3c&!sC%S3bO2Q3OQ3!|g%!#[W$2k1S3c!vp'!y'$Q3HQ3bQ3@Q3SO6!~81!s$,!~?@ep+01d!w8%!#@7&!#Dm$!}faJ!x7'!~k$F!}fTEO2O6!}`JH!}`+G!}`%!|i&Q!|d~!|d/!#5K$!|d$!u5'FO2S3d!|q$Q!|l7d!|l-Q!|g9FO4Q!|b&Q!|]E!x1$H!|]<I!|]?Q!|X-K!uB$!{n+!|P1K!|P?K!|P3Q!|K-!s`$!|</Q!|$%M!|$1K!|$?KO2S3e!|$/L!sU$!{{7e!{{$!z2JdO6!|L?!z39I!z3+H!z3~!z3=!#<]$!z30GO2S3f!z3=f!z3EG!z3Pf!tW$!z3<J!z3KL!uB$!z3:L!z3?L!z3?L!z3:N!z31L!z3?LO2S3g!z3/M!z3<g!z3Of!z3=!#7W?ip+01h!v}%!#O{&jO:f0!zd8K!zd+J!zd~!zd=!xH$K!zd0JO2S3h!zd=h!zdEJ!zdP!vK$L!zd<M!zdKO!uB$!zd:O!zd?O!zd?O!zd:Q!zd1O!zd?OO2S3i!zd/P!zd<i!zdOh!zd?!y\~!y\1M!x0$!y\0KO2S3j!y\=j!y\EK!y\Pj!tW$!y\<N!y\KP!uB$!y\:P!y\?P!y\?P!y\:R!y\1P!y\?PO2S3k!y\/Q!y\<k!y\Oj!y\;!#5@?mp+01l!v{%!#]P&!#bF$!z5~!z5/!~O$N!z50MO2!z2=!sK'NO2S3l!z?EN!z?P!v$$P!z?<Q!z?K!tI$O!z?:S!z??S!z??S!z?:U!z?1S!z??SO2S3m!z?/T!z?<m!z?Ol!z?=!x9AOO2S3n!x9EO!x9Pn!ww$!x9<R!x9K!}l&!x99T!x9?T!x9?T!x9:V!x91T!x9?TO2S3o!x9/U!x9<o!x9On!x99!#3P>21p+020!vy%!#i5%22!#3P$!xj>QO2!xgER!xgP!t%'RO2S3p!vF%!xt;U!xtKWp!|I$!xt9W!xt?W!xt?W!xt:Y!xt1W!xt?WO2S3q!xt/X!xt<q!xtOp!xt;!wtAS!wtXSO2S3r!wZ$!wt<V!wtKX!xd%!wt9X!wt?X!wt?X!wt:Z!wt1X!wt?XO2S3s!wt/Y!wt<s!wtOr!wt7!}h@5p+024!vw%!#s2%26!}h$!xM?U!xMXVO2S3!tD$X!xM<Y!xMK[p!{]$!xM9[!xM?[!xM?[!xM:]!xM1[!xM?[O2S3u!xM/\!xM<u!xMOt!xM9!wJOWO2S3v!w0$!wJ<Z!wJK\!x:%!wJ9\!wJ?\!wJ?\!wJ:^!wJ1\!wJ?\O2S3w!wJ/]!wJ<w!wJOv!wJ5!|o@9p!#z0%2Zp+027p+02:!#;Y$!w{LYO2p!yn$!wx;]!wxK_!sn%!wx9_!wx?_!wx?_!wx:a!wx1_!wx?_O2S3x!wx/`!wx<x!wxO!vd'ZO2!x&7!vo8^!voK`p!z'$!vo9`!vo?`!vo?`!vo:b!vo1`!vo?`O2S3y!vo/a!vo<y!voW[!vo5!{q@=p!$&6%2^p+02;p+02>!#9b$!wH5`!wHK!sT$_!wH:c!wH?c!wH?c!wH:e!wH1c!wH?cO2S3z!wH/d!wH<z!wHW^!wH7!v<0d!vj$!v<:d!v<?d!v<?d!v<:f!v<1d!v<?dO2S3{!v</e!v<<{!v<W_!v<3!z\@Ap+02@p+02bp+02?p+02B!#7O$!vm,f!sF$!vm:g!vm?g!vm?g!vm:i!vm1g!vm?gO2S3|!vm/h!vm<|!vmWb!vm5!u{6h!u{?h!u{?h!u{:j!u{1h!u{?hO2S3}!u{/i!u{<}!u{Wc!u{1!yh@!$-R%!yM'!sf$F!#H&&!vT1j!vT?k!vT?k!vT:m!vT1k!vT?kO2S3~!vT/l!vT<~!vTWf!vT3!u\6l!u\?l!u\:n!u\1l!u\?lO2S40!u\/m!u\;40!u\Wg!u\/!y0@!$7%+jp!$'A&J!#N4,!v5-n!v5?o!v5931!v51o!v5?oO2S41!v5-30!v5<1!v5Wj!v51!u=530!u=:2!u=0!tf&!u=930O2S42!u=/1!u=<2!u=Wk!u=,!xJ@!#pR$!x%$p!$'n&N!xJ+!un02!un:5!un13!un?3O2S43!un/4!un<3!unWn!un/!tv16!tv14!tv?4O2S44!tv/5!tv<4!tvWo!tv'!wd@Qp!#ry%32p!#n8&R!$LE$!uO-8!uO16!uO?7O2S45!uO/8!uO<5!uOV32!uO,!tP98O2S46!tP/9!tP<6!tPW3!tP%!vw@Up!#jF%36p!#oc&V!#Au$!u%6:O!}a0;!t~;!sY-;O!}mW!x&$6O6fa!$;n`3<!#K_%39!w9$!tVT7!$;n:!$Mv'+03:!t/$!t&T8O2O6S47!t,1!$,U$!#vC$CQ!$Mz-!$M<,+03>O2O3!$M3%47!#4<$!$M-8!s[-=O2S48!sS+!$M26!#@n,3=O2O3!xx,48!xl&!$L]&47O2!s$/!z%@Zp+02Y!y&$p!#fg&[!$0h$!vk/<!sH$!vkT:!wo5!vhKAO2S49!vk+!tHS;!x5%:!wIJ@O2S4;!wIL@!wI2;!wI3:!wI3!ujHB!yT-!ugS<!ug%<!ug?49!uXLA!uX29!uX3<!yyL^p+02]p+03?p!#co&_!#4|$!v1EEO2S4=!v4\?!v4%>!xuJDO2S4?!vCLD!vC2?!vC3>!xs4!ub?F!xm^@!u_%@!xm@=!uPLE!uP2=!uP3@!xkJbp+02ap+03Cp!#`q&c!xk%!v%?HO2S4A!v+\BO2O6!v%@A!v%LH!v%2A!v%2!tjSC!tj$!y+1!zVCIO2S4B!u%LI!u%2B!u%bD!u%/!x]@fp+02ep+03Gp!#^p&g!x]%!uZCK!%7L$!uWHL!uW1!sl-!$M4%!uc^G!uc1!t^HM!t^<M!t^dH!t^,!wA@jp+02i!vh$p+02hp+02k!wA'!u7CO!u7<P!u7dK!u7,p+026p!#?:%N!v>$!suTL!#?:3fAO8g02lXS4CQ1P!s}$!%0B$1RQ1=Q1gO2S4DO4g00RQS4EQ10Q4D!s+$!sW'O!sp%0O4i2D1zpB012Df0Q1[g02n2S4FO6!sT,N!t,&[O4p+02!#FN'!sq%!uITN!uI5C!uI$oaS4G!tp'O2g00R3S4HQ10Q2^!s+$8Q2=f0Q!%1Q,!u1%p+02F!#XJ,3TO2S4IfUO6!#N\%4I!s\/g031=!t8&Q!%>2np!~j&3Fp+03Ep+03Dp!#8]%3Bp+03Ap!xD$FS4Jp+02lO5!w/,!tY%!s+$2;g032cS4KQ4JO1O1O2O4g034DS4L!#[2%1S!sS-1GCS4MQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%rg01GbS4NO1O1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1!s$~!s$~!s$~!s$~!s$wS4]O1S4^O2S4_O3S4`!#5a3UO2S4aO3S4bg00XkS4cQ!%cg%J!%c~&f0pB012!s9/!%D`$amS4d!s<%f1!$~n$i2E1y!sU$E!s[%S4e!t=$Sg00[[S4f!tN%O2Q4_Q4ag00Z2S4gQ10!s%4Q!tJ0!s19Q!sS&!s~$g034o!tl'35RQ1Q!tf$2S4hO4O2i2F1m!s`$Fi2G1!%$7$GS4iQ1[Q1[!sk%!%_z$4jQ4^Q2Ug0366S4kQ1!%g$,2;Q2;!t`;1!sm&2;f0O1!#<a%0S4lQ4]Q2U!sD'UO2O<S4mOBO<g00RmS4n!#BB7VO2O2S4o!#BE_Q!#BE$S4pO2S4qO2Q28Q2;Q4oO1S4rQ1QQ2;Q3PO1S4s!s?$pO1S4tO2S4uO2S4vQ4c!uz&3M!uw$8g00YPS4wQ4oQ4r!uN&4rO2Q4qQ4uQ4g!sW$1!vY/g00ZXS4x!va&2;Q1Qg00[8S4yQ3PQ4s!sn'sO2S4zQ4pQ4t!s:'tO2OBO<f5O4Q4vQ!vO:W!vO%{!#c|+XO2S4|!uk,{O1S4}!uk'NO1S4~Q2;!sQ%1O2S50O2S51!uj5Q4wQ4{Q4}!ta'}O2Q4|Q50!ue8Q!u`1Q4yQ3NQ4~!sd'~O2S52!tF$!tN,!yV+!t^+!uk$LO4Q51!uk&!%-X$3JQ3LO2S53p,5fk_ofg00UfS54!u<%5g00WIS56!uq%!uf%53O1S57Q2;!s['Q!sV$1S58O2S59!sK$6!sh%:!uy955Q59!uhK53Q57!uK&57O2!tE0Q58!sA'!tL$;OBQ56!tQ'!v%+!t_&O<p,4HfkEO4S5<Q5:Q4nQ2FQ3Mp,7skip_fk!uL12S5=!xe$7!sH'crO2S5>O!#ps';!sb,!t^$O2S5?Q5>O2S5@g00\5S5AQ5=Q5>Q!s?$!v28!sk,!sx3!x=+!s;-!u|65;!~g$\^S5B!t9$>Q4fp-0!tX$Q1J!s1%Q5>O3eO3O6p,5HresSO4S5CQ5@!v%-!xz+]DS5DO1!v14E!sP4^gS5F!sP6G!sP4`JS5H!sP6I!vn'7p,5cr!sA$D!sA%J!sA6F!sA%K!sA6H!sA%L!sA&1QQ1Q!x+,!t+2!sx2!s5,!te&M!slCH!slGN!u}%Q3OQ3O!sl'lvp,5lv!u`/O!s8,!uW&P!s8,!sr&Q!so@!us&R!so4S!so4TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\!{R0!w}'D!~R%]!{X&^!sI6F!sI%_!sI&`!sI6H!sI%a!sI&bQ2FQ!x^%!xI%!x4%!wL%!vd%!wR'!{x-lvO1!s|%!vl-1S5cO2S5d!s@0!ta&eO2S5f!s@0!#4r%gO2S5h!t4H!u2&iO2S5jQ!sz%kQ!sh%lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uQ5AQ5EQ5\Q5^Q5t!#3#9!w@-Q5]!#5M&]!~j:!sz$GQ5[Q5`Q5s!szBFO1Q5_!sz'_!sz?IQ5ZQ5bQ5r!szBHO1Q5a!sz'a!sz?JQ5Y!s+$qQ5B!s/$J!#4l&J!#4l+JQ5JO3eO3!sZ$KQ5X!s+$p!sZ$KQ5K!sZ'K!sZ,KQ5K!sZ,LQ5W!s+$o!sZ$LQ5L!sZ'L!sZ,LQ5L!sZ,MQ5V!s+$nQ4dQ5MO1!s=$NQ5U!s+$m!s=$N!s=&QQ5TQ5hQ5l!#;A9PQ5f!#;AKOQ5d!sSJ!ze,!zr3!#972lv!~^%!#4,0Q5c!wq'cO2OB!|B0Q5e!sC'!{M$w!sF/!x;$g!sF'!{e$xO<!uu:SQ5k!uuLRQ5j!uud5!#5t0Q5i!ty'i!u^8!uS85xO<O6!s$3p,4HresO4S5yQ5ug00bKS5z!#=U/28Q27!#=U3S5{Q5z!#4+3|!sU&!vd%}!sI%!#;n,1S5~!sI'8O2S60Q5z!#IJYY!#IJ%61!tt-Q61O1O2Q5z!#Aw$!s>+!#CX%6!sA%3O1S63!tX'7O2S64!uF0!#7$$65!sI'cO2S66Q5zp+03c!v5/!s6%!tA$!#9S267!se']O2S68!t00!#6|$69!sI'iO2S6:!sI0!#8;$6;!sI'eO2S6<!t70!sl&!#Cj%Q5aO2S6>!sI0!sl&?!sI'_O2S6@Q5z!#Iq$6A!s?&4~O2S6B!wW&1@p+03bO2S6C!v~0C!v~'3PO1S6D!sd'sO2S6EQ!yT,!#9f$!yT2!}r&6F!t5&!#L%0lO2O2S6G!t?0GO1O2g00g0S6H!%qV'6I!sI&1S!#LG%7!s?$!s_'[O2S6J!%wr-S6Kg00dOS6LQ!%pr%zO1S6MO2S6N!&$^$Q2dO2S6O!sl&6MO!&$w%Q2cQ2d!s7$S6PO2!sy'Q!s/'R!tG'!sg$Sg00f0S6Tg00fLS6U!sc%f1O3pB0000i2H2HapB012HS6VQ6SQ6T!tD'PO2S6W!u2+!sI$XQ!u,%2fO2S6YQ!tr+2f!tr,g!tg,Z!s/'[!t&&!tR%2f!tR,!tL'\!tL02gO2S6]!tL1^Q6HQ1^Q1uO2S6_!w6'^!wA,u!wA,Z!sP,`O2S6a!wL1bQ!wG,yO1S6!|j$d!uH,6c!w<3!sH$e!uS,f!s/'g!uS06c!uS5h!vy1!|Q$i!uS1jp,5HBf63!#HZ,2B!w-$kQ26!%T1$!w[%lO2S6mQ2FQ6kQ6lQ4bf0!s1%f6Q4fg00hAS6ng00hgS6o!y#'O2Q6OeS6pO1S6qQ6ff:Q!s3%rQ6Zf=!s3&sQ6Qp,3HbE!#XG$!%g<$6!t_/t!s9'E!t`&uQ2F!$]&0!%^=%!$]&2S6!%p2$0iH!$9J%!#ye-!sW56S6!%pD$0k3S6x!%0-$mE!sJ04S6!%p&$0lLS6z!}~%!%a%$!sL1{Q28!#X9$mm!#8442g0O4!sT'2g00o!uQ$|O2S6!~J$~O2S70O2S71O2S72O2S73!#YE$>VS74g0113S75!&EP$75O1g011_S76Q10f!sZ$7g012=S78Q10!sE$5IS79g013?S7:!s;'3jS7;g014IS7<Q7<g014iS7=g015mS7>!tB$17bS7?Q10Q17O2S7@g01L;S7Ag01K4S7BQ10Q!s+&@g016XS7C!sU$ZO2S7DO3S7EQ!s9%2UO2S7FO3S7GO4g018ES7HO7g019GQ!tg&Q7=O2S7Ig019if0f2Q4fQ1KQ1!#Cz$Q1Kg01:[f0f2O2Q1LO3dg01;G!t/$7f1O3O4S7Ji2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1!|X$L!u6$JQ10f!#bT$Qf!uF'K!u;&LO3!|`$Lf0Q1SO1S7Mi2M7__arith!sz$Mi2N!{E$B212Ni2O7__sat70!s7$Oi2P!s7%68!s7$Pi2Q!s7&5!s7$Qi2R2H!~:%Ri2S1H!s1$S!#cl$n200100001012!s/$00i2T1a!sb$Ti2U!ss&4!s7$U!sy'V!s=&6!s7$Vi2W!s7&7!s7$W!tZ'X!s=&9!s7$X!u&'Y!u;&1!s7$Yi2Z6cstr1!su%Zi2[!s6%!u9%[i2\!s6%!tT%\i2]!s6%3!s6$]i2^!s6%2!s6$^i2_!s6%!t-%_i2`!s6%!vS%`i2a5cstr!td%ai2b!s5$!v`%bi2c!s5$!uA%ci2d!s5$!tj%di2e!s5$!ti%ei2f!s5$!th%fi2g!s5$!tg%gi2h!s5$!tf%hi2i!s5$!te%ii2j!s5$!td%ji2k4cstr!s4$ki2l5Hres!sC%li2m6HresS!s6%mi2n5HfkE!s5%ni2o3LV!s3%oi2p4Hbd!s4%pO4Q4`Q!#}{$4_Q!$$3-TQ1[f0O4!y$$Df1Q1Sf0!$#~-SQ1[Q1SO4!%Lc$!$#|%U!sb%!#ESRSO2O6S7!%C'$!$$+/p!%n=-fHp+01C!u$&1[!}H$8!|/%!$#s%!#fE:XO2O2S7O!#in/7NO2S7PO2S7Q!#fN'7OO1S7RQ1QQ!#i3$7PO1S7SO2S7TO2S7U!#L:87OQ7R!#Jj%7RO2Q7QQ7T!#fGK!#h|$zQ7PQ7S!sm'S!#f+%7O4Q7U!uR;Y!uR%V!#hq+ZO2S7W!uI,VO1S7X!t9$!#hi&ZO1O2S7YO2S7Z!uH:VQ7X!tY'XO2Q7WQ7Y!#hiP!#h^$Z!tC,!#Q6+!tS'!uX$NO4Q7ZQ!#e]$!#b`$5yQ5uQ!#MV15{Q5|Q5}Q5~Q!#L]^!$ts$2S7[!#GD-7[!#L]/62Q63Q64Q65Q!#Ku'e!#Ku1e!sY$67Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6@Q6AQ!#J%1dO2S7\!tJ0\!so%DQ!#In4!#IW9n!xg%]!sm0]!sm%IQ6KQ6NQ6RQ6VQ6XQ6YQ6[Q6\Q6^Q6_Q6bQ6dQ6gQ6hQ!#C:,!#Bm-28!~B&2!#Bu&Q6qQ6fQ6rQ6ZQ!#B?1XO1Q73!yB$4Q!#>{-Q77Q!#>g%Q79!#<t+;Q7<!s%$=Q7>!s^$Eg017;S7^Q7@O4Q7HO7Q7IQ7JpB212I!s+$!s2%K!#<5+28Q7Kf0O2!#;u$Q7M!sH$!s+%N!s+$O!s+$P!s+$Q!#;5$!#;070!#;0+!sR$T!s+$!#:x%!s+$V!s+$W!sv-X!t0-Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#<9$b!s+$c!s+$d!s+$e!s+$!#?@$g!s+$!#>/$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pQ4DQ!$8W$!#6&,!#7c'U!#62$!#8+&0!sT'O?!$SR0!#7u%7!%SD'!$Ry'p+01!%xB&3V!sR$!}:TTO2O6!t$2!#Fi-f0ffp+032O1O;Q!&R1$2E!$8T%!z\$S!#I@%O2!zF,3!zF%2FQ6tQ7!$?o?38p+037p+03Yp!$]Y%39O:f0!sb'FQ6uQ71!sk@!$Vo$p+03]p!$Zk&=!sk%!sb%FQ6vQ7!&3R?3!~s$?p+0!$bh$>p+03A!sk%!sb%FQ6wQ6!&3R?!$:L,ep!$:Q&E!sk%!sb%FQ6yQ6!&3R?3Hp!$;M&ip!$;R&!&El$!sb&FQ6{Q6!&3R?3Lp!$Cc%3mp+03Jp+03!&E{$!sb$g036[!#LN&AF!#LS&!#L~0p,5HartEf1O8!x=&!xo$Q2XO2S7_!#nF$6tQ7_!tZ@Qp!$@}%42p+03Op+03R!xS+_!#<D948!#6[$`!$%`^43!#9]&aO2S7b!#=$+`O1S7c!#?K,aO1S7dO2S7eO2S7f!#=%9`Q7!#eo&7cO2Q7bQ7e!#?KTaQ7d!sm'd!#<q%WO4Q7f!v,;9!v,%g!#?K'4:O2S7h!uI,gO1S7i!#?K-4:!#?K$jO2S7k!uH:gQ7!#eY&7iO2Q7hQ7j!#?KU4:!tC,!#?K-!tS%!uX$nO4Q7k!#?K~!#?K/4;!xl'l!#=8/l!#?KC4E!#?K04E!#?KV4DO2S7m!tJ0m!tJ'2<Q10p+04FO2S7n!sK0n!#?pR4OO2S7oO2S7p!sp0p!#?sn!sz%!u/+TO2O1!#@&G49!#@&Eg012[S7q!#@/8!#@F?!#Vz$7O2S7rQ!#@L-S7sQ23Q7<O1Q7sO8!#@\G27f0O2S7!#5E$7!#Yg$u!#_K,Lf0!v#0\O2O1fEO!#PY$!#A/~!#A/;i2q!#SM$!#Rx$q!s+$!#A?~!#A?L!yO%1i!vK&2!#4v$veQ7vg038:!}_$p+04!s0$9p+046p+045p+044p+03Rp+03Q!#9{%x!#Ay$45!#_{0Q!#`>&!sj$!sA0!#:F%!s_'6!s_=:!sA2!#:t>Wp!#BW%48p!#C0&!&EN$!t8+8!t8==!sA1g039i!#<~,+04>!v1+2p+041!#Cw$+03J!&YB%3;LS7w!t9&!sO-O4!tP,!s=0!u~%!sY+!w:$3!sG$!sY/!s=1!ux?\p+03[p!uD$+03Zp+03!&[w$!t2+=p!x7+!t2/!uR$!xS%!ur$<f!v7+Cp+04Bp+04AQ1!&k7<p+03np!#@m&l!&k@1!tI$O2S7x!&kC37x!z>%y!s>%p!#<H$S7z!s6,:O2S7{p+03kp+03jp!#Bi&hp+03g!&kn'p!#@3$!&kq87yp+03fp!#D:&dp+03cOOp+03bQ22p+03aQ24p+04?!&l--S7|p+03`p+03W!%PH%_!v=2Q!sJ&O5Q2R!vJ$g03>GS7}!s=%!%0Q$!s`1D!se$!vrCop!vw+!vr6>O2S7~!vr5~!vr$80Q7{!v9,;O2S81p+03lp!vj6Q1pQ7z!v[980p+03gp!v`1!v[%c!v[&b!v[&@!v[/p+03a!v4+BQ!v/%aO1O!#KN@ap!w9&!z9$3_!t/$!{1$!v`-!}M$E!v`B!}_$4!u6$o!v`6@O2S82!v`48!#5l$83!v],<!sK'p!{3%p!{X1p!vq+Q1pQ81!vg:3p!z{1p+03f!vg%e!vg&d!vg&B!vg3c!vg+E!vg&d!vg$!#R0$82Q!#jb+!uQ%!$q9$Dp+03Y!#;g&@Q2:!sD%1O2O1S84g01?1S85!s<'6!$Q<%8!{r%!%6U%>!#31%E!&wn0p+04C!vJ%6!u'$O4!#3t+EQ86!tF+!sD%2O1!sH/F!st5DO2S87O2S88p+04AO4S89p+03W!tS,G!s]5EO2S8:O2S8;!sl%!t4-H!sU5FO2S8<O2S8=!tp0E!tp%g03?!xW$I!sa5GO2S8>O2S8?!sa0F!vn%!#E?$f0!#JV:MO2S8AO2S8B!#M`_!$mr%S8CO2S8D!#K='8BO1S8E!#M`+8CO1S8!ug$!u1$H!#K>88BQ8E!#JF%8!vl$IQ8DQ8G!#McS8CQ8F!sp'F!#K1%lO4Q8H!v3;NO2S8JO2S8K!#Mf+OO2S8L!uO,KO1S8M!#Mf/OO1O2S8!se$O!uN:KQ8M!t\'MO2Q8LQ8N!#MfVO!tC,!#Mf/O!#Mf&p+01DO4Q8O!#Mi~!#Mi0P!xu'P!#K--8P!#LE-!~R'N!vL%Q!sP0Q!#N;D[!#N;1[!#N;WZO2S8R!tJ0R!#MnSdO2S8SO2S8T!sp0T!#Mnl!$''&+04f!z;$!s0$!~I0h!#N$$!#N&HN!#N&'!s%53TQ75g01EES8Ug01F1S8V!$^^$@hS8W!s1%A!$_,$T!&|q$2S8Xg01FZS8Y!zs$QO2S8ZO3Q!sa$Q!s<&PO2S8[!s4'!|0$\O3S8]O3g01HAS8^O2!#Oe&O3!$$h,HmS8_!sp$_!$#w$IKS8`Q10O1f2!s;%Q!s6'7!s64!$%K$!zQ$aO4S8bO4O4f1Q!sy-!s+&!sP%3O2S8cf7!si'O4!s2/S8d!t2,!sb47O2S8ef4!sV/f!tR+5O2S8g!sv1O4O4!#kC+!#R:V!$&x$FQ1rO1S8hO2S8iQ7^g01LbS8j!sJ19O1S8kO2Q7FO3!#Rb&8l!#Rb+!#Sd\!{k$mQ7^Q8i!t$+n!t$a!u-%6!y~+oQ7AQ!uJ0WO2S8p!uX,8kO1S8qO2S8r!uX+!tSaB!xT$rQ7@O3!uU$p!s}hrg01JMS8s!#W4,8t!szbQ8s!x\-F!'3&&!'/P$8uO1S8vO1O2!t?+w!t?'g01IiS8x!t,9s!tGB@!v7$o!s}+yO7O8!s$,!#YM@i2r4__x!#~_$ri2s4__x!#DZ$si2t4__x!#oo$ti2u4__x5!s4$ui2v4__x6!s4$vi2w4__x7!s4$wS8zQ!#58728f3Q2=f2!$jr$2S8{Q28Q2Sf4O2S8|!#F0%!sJ$7f8!'C5%Q1Qf9f3O2f8!$<[&!sV%}!s3&9O2S8~!#7S'f!$dr$f6!~q$90!$<z&!s+D12L!s+$r!s+$s!s+$t!s+$u!s+$v!s+$wS91f0!#D1'51O2S9!'Gp&!%&J$loQ1S!#8s-50O2O1p+04np!#S{&9p!#K}&Ip+04Jp,3HA0O=!wd$!#wG~!#wG@!#]4~!#]4Q!&pI$!#I0'IQ8?p!#IE2IQ1Q!s>+2Q2=Q!#HC%O2!#YK3J!#I64HO2S93O2S94p+04E!t%/JQ1QQ!s>'!t%$!#>5-G!x@'E!~0%!s\'K!t35IO2S95O2S96p+04FO4!#Y}-L!sW5JO!%5z$4G!t$/M!$:k$!sR2KO2S9!{O$8!uG&!tx3J!tx'HO2O4f1i2x2_!$:+$xi2y3Hw!$;~$y!yf60!yf/i2z3Hwu!sS$!%5p$x!zA=!#O`0p+04@O4g03B!'ai$!#U?&p,5Hnobs!#UD'!#VR'4G!#R_$!#U;,JQ1`p!|?'!x%$9!#UHB!#c/'43!#UH+8!vN$!'Sm%Q88O2S9;!#U#+@O2S9<!s6,AO2S9!s0$!#`|'!#VC%p+03n!#\b/?O2S9>!#UG89;p!#Uy5!#UG$i!#UG%h!#UG%F!#UG-O4S9?!uo,p!#V'&^g03CRQ1P!vC1!v4'g03E3!v3F9:Q9;Q9<Q!u[B!uNQp!#\<+2!st$FOS!|9$9?!t}5ag00GFS9@Q1BQ1!&wC$3FSS9A!u63!x4-<O2!te$=!te9!sL&=O2S9BQ9B!td$f0f1OD!t-%H9S9!#Jl+LQ4D!$&D$+04Hf0!'0#%3IYS9D!#K=-LO2S9E!%Al,!s8%FQ4DQ!#V@,!#M~%D!#YR$!s{'7!#W_$f0!sQ$!sH+4O2O2O2i2{2m'!|i${O2i2|2ms!s4$|O4Q1IQ9@Q!'k9'!s0-9@Q1a!'kA,!s2-!#bF+f1!|L&Lp!#3=&Gf0f2O5!#_d?!#]6'4J!z6$f2O:S9HO2i2}3P!t{&}O2i2~3Σ!s5%~O2i302c!s4$30p,7MEMCPYA!x_,!zS~!zSIp!|s$!#\F$!wr'BO1!xp$g03K;p!|~0_O3g03L_!s<1`O3Q4fQ1>Q9;O2!s1'<!#_n&p!#jH$!#_p$>!#3'+BO2S9I!s6%f0!%UD'D!sg'=O2!y]3B!#`1%9Jf1O6!#Y1:JO2O2S9K!#\;_E!#VD%9!{=$M!#Yj'9KO1S9N!#\;+9LO1S9OO2S9PO2S9Q!#Yk89KQ9N!#Xs%9NO2Q9MQ9P!#\8S9LQ9O!sm'O!#\8%iO4S9RQ9Q!v0;!{N$SO2S9T!#\;+!uO$U!uO,TO1S9V!#\;/LO1O2S9WO2S9X!uN:TQ9V!t_'VO2S9YQ9UQ9W!#\>VL!tF,!#\>/L!#\>-AO4S9ZQ9X!#\A~!#\A0M!x{'[O1S9\!#Y\+9[!v@%]!#\G2K!s>%^O1S9_!sV-^!s>%`!#\M@X!#\M1!%1[$9a!#\PS!x$$bO1S9c!tS-b!su%d!#\VOa!|d%eO1S9f!ss-e!ss%g!#\Yo!#Ch4fO2S9hO2S9i!zq%9iQ!&3}$!#\`FKO!#\`AQ8U!#[s0UO2S9j!s:1!|P$kQ8\O3O3Q8^O2!sc:TO2S9l!s:'[!sC1OO2S9m!sl$S9nO3S9o!st'!#\j'!#\l+!#[00!#\b2!s+/e!#[x;9pf7Q!#\e2!#\42!#[h$4O2S9qf7Q!#[mtr!#TP09r!#Xce7@Q8p!#Xc$!$`@%!'c^j!s%Y<O!%El69s!s=7!s$OS9tO2S9u!#[>I!#ZdD!#_XD!#^xb!#]K$o!#_%+8kO1S9vO2S9w!#]^pQ8sQ9w!yo+x!uQD!#\b'Q!#\]:!{0E!z?,oO3S9y!uA'!sa@9yQ7^g03NDS9zQ!#cA+dO2S9{Q15Q2eO1O3S9|!sv&!#]]0!#]aD!s+$r!s+$!#G[$t!s+$!#Qf$v!s+$wQ!#5^77u!#\U%1f6O2Q9t!#\V'2!#\9%Q2=f5!#]L%!#]I%7!s0%1Qf6f;O2f:!s[+<!s0+;O2S9}!#8&-f8f9O2S9~!#7q%~!#7q%!#]9I!#]EU!#~?$k!#]75!#9X'nO2S:!'HN$fk!']-$Gp!#HC&!#WZ$p+04G!#]9%?!w<$!#]9~!#]9~!#]9o!xI,88!x@%88!x@&eQ!#Eo$!#C7X9\Q9]Q9_Q!#AgF!#AUI9cQ!#A0=9fQ!#@Yqp+04!$NT$!s0$!#@C~4VO2S:1!s:&!#@L2RO2S:2!s:'ZQ9nO3!s$%!#@Y79kQ8]!#@#K!#?/32O2S:3!#?y;:4!#ts78gf3!sL/5f7Q9qO!sS4a!t#=6!#@u0!#w<;9p!#@cf!#8S$!#;%$:O2S:7!#?o&}O2S:8!#;/$!#=OK!#t;FsO2S:9Q7^!#t6%:7!#vJ/::!t3`!#v?$:9!su+;!#rol6Q8hO1O2S:<O!#unk:<!#vz,!t,&=O3S:>!u?0!#ECh!#@H&:>!s}g:<!$O1/!srC!#@gD!wQP!#w,/:?!#AIC!#w$G!#@F=!#@H|!#@E%!%8]$9tO2S:@Q8{Q8|!#?h%8O2S:A!sN&9f:O2f!%[i'f5f9O2Q1Qf:f;O2S:B!#@|$;!#A<$}Q!#@I,!sP$28f9!#@>\!#@DUgp+04hp+04k!#@G,p+04jp!$Ai%!#@3,<p!$K\&>p+04?!#@B-@!w6$!#@B~!#@B~!#@Bxp!#oR$!#=6%@!#@F~!#@F~!#@FF!%<t'!#Qf'GO1S:CO1S:DO1S:EO1S:FO2!%=1+!s4$!%=1-:FO2S:G!%=1':H!s/%!%=-/:F!%=-2!%='/!se,!{M$H!#B0J6!#g62f!#g6$!sw$!#B04:HQ6sQ6Zf@!%<]$:I!$9<5p-0!#3[8!#AE2l!#AN+9oO3S:J!#AS3!#AQ7!#@x:a!#@x-!#@u,!#Yg+f!#[C8!#@Y48gO4S:K!#A],!#[8$!#AK+L!#@xd@Q7A!#Sl+!#:$b7^Q8r!#9s'M!suC!#@cD!#@6b!$5z&9wO3S:NQ7^!$45,6Q1UO1S:!$GC$:P!u{J!#<88g03NgS:Q!sB7f9O6S:R!#>uAPQ8sQ!#V>$!#V3$1yO1!#D0'!tfE!#>',!xbC!t72:E!t7/!#=sqi314__p1pB0131!}O<!$T?%f5!$5-$27!#W'%f4Q2=f3!%@'$:!%P3&Sf5!#>$':f9O2S:T!$5Y$Ff<Q26f9Q6!&x+$8~Q26f!#4L1!#=cmpB1131f0!%IW&!%F|%Q92p+04n!$5R=!#5D%o!#5D$f^f!$5V1Ip,5H!$zn$!#WA4i32!%@>%2pB213!$l1$!#>6~!#>6332i33!tS&3!s7$!%?H$!#>M~!#>MS6Q9J!xj$ep+03W!#zZ0g03O!$$x+Kp!$Y$$g!$%`'Af0O!$=N$Dg01<@S:U!xU&!$/`%:VQ!$kh-G!s>$p!$Z}$S:W!$jW-K!sB1X!zL'Q!+Y$'+04@!t#&!%-%%S:YQ28Q!$d1$@O2S:ZO2Q:VQ:UQ:WQ:Xg03PnS:[!tK+?p!#DP&!t9%f8p!%05'O8g03RUS:\Q9!+[c%!s/,2F!+/61!yH$4S:]Q8!&On%28f1p!$]]$S:^!u',Cp!$\|%:_Q4h!$'s%341k!~P$4O2i351p!s3$5S:`O2Q2D!tP11Q1!%S&$?Q3J!tP'1!tP%!$,b-MO2S:a!t\%!tP%:_Q2=Q1Qf1g03Ro!&-%$Q1u!tT%!%Bz$!tQ%61f!s3$6!tN%!%qx'2=!&D0,4KO2Q2_O2S:bQ1mQ1<O1S:c!$9g$A!#3x&!x8-2S:d!si$XQ1mQ:C!~&$!$i:%28Q1mQ9sO1S:e!sg-:dg03TN!tq'g01;fS:fQ10Q:`!x3$Q!s4%!w]7!xx$!v6$9E!w]'p!yP'B!tp/B!wr&!yq'f0!v31p+04>Q:U!t/6!y\%O4Q9S!t2/?!u;0!s~&!sR&!&L%&3W!$$<%!$#z%!$'/ZF!#}2%:gO2S:!%+[%!$$V%sQ2;Q:gO1S:iO2S:jO2S:k!$$W>9YQ:hQ:j!$&wS:gQ:!%,;&:i!$&w%jO4S:lQ:k!$&w/9EO2S:m!$&h+!zl$n!#:O%;Q:mO1S:o!$&h/M!#?`$pO2S:q!u79:mQ:o!tP'!~r$rQ:nQ:p!$&hVM!tF,!$&h/M!$&h-BO4S:sQ:q!$&h~!$&h0N!x\'tO1S:uQ!$#n':t!v@%v!$&h2!$-B$:wO1S:x!sV-!s7$yO2S:z!#Nb@Y!$&k1Y!sw%{!$&kSXO2S:|O1S:}!tV-|!su%~!$&kObO2O2S;0O1S;!$`C,;0!ss$;!$`Fmp+04ap+04c!#39-cp!$ap$!s5&!sG$`!~9%!#iPFLO!#iP3!%/\2!#Lh-9qf2!#L<,;3f1Q8cO4S;!#f<f!#zB+!$Vf%2S;5O3S;6!#x5/!sJ&8O2S;7O3S;8!#L,&;9!#J#Cy!#_DB8yQ;9!#Gy$!#GoR!ve0!#wh&!y5$:Q1Qf0f!''+%8!s=';!#=:%2f3!#GA'3f4O2S;<Q1Qf2f5!#8M&!#FfD!#]9$hp+04lp+04kp+04ip!#8>&@O!%\h$!$T9~!$T9~!$T9p4!s$$3!%LD%xQ:\Q:YQ:Z!#u{~!#u{~!#u{d!#3W&b!#3i%!#FN%!#uuk9o!#ZB1S;=!$5qM!$4y$!#ZD,!#se93!#[3&K!#s`j;5!#r@,9Q7FO3S;!#n4g!#r@$;5!#o$g>!srm9y!#phO!$1;,!s}F!tq+S;?!#nO~!#nO&f2Q!#W%,!#6f+7f8O2f4!s6%;<Q9~O2Q!#nY'5f6O2f7!#V~E!#mWUQ1^!%W5$!#Qi$kp!#mW%!#mR,!#mM%!#VD$<!v&$!#7_~!#7_~!#7_p3O4Q!$PC&!#Un1Un!#Un4Q8;f0O!$lE$DQ:UQ!#UU2Q!%/z$BO4S;@!#US/!s@/A!#UQ+F!ym$FQ7tQ26!xD%B!#D2$Bg03WQS;CQ9EQ!$Y6$1QQ8=f1O2S;DO4!si%i371ipB1137S;EQ89!#Uv';@Q;AQ!#Uq&!%BS,!tY'f>Q!#L3$!#IbX:uQ:vQ:xQ!#H7F!#G}I:}Q!#GX=;1Q!#G%j!%Ew$!$Jm4gO2S;FO2S;G!#FqU!#Fk8:3f1!#Fe-H!#97B!$G%-!#}1E!$?I&!#5NHS;I!t|'uQ28f1Q;:!#qm/!#4/%S;J!$r#,4oO2S;K!$;L$lO!#`v$!#3J~!#3J~!#3JoS;L!|U~!|U~!|UhQ1QQ;Gp!#PD%2E!#P6k!#Oia!#OK$;7!#?[3!#PFD9yQ!#P6$M!si$8!|lP!#?<-S;N!uY028Q;:f3O2S;O!vY'!s6$!#OA$4!#NY/!#>G7S;Pf0!%hr&+04lQ!}I&p+04GO!&++$!}L~!}L~!}LtQO8g03Y0!#=\,!#;J6=Q;LQ;QO9!#N{+UQ;EQ89!y]$B!%tt/;CQ8AQ:a!&5Q$8?f2O2!%ty&g03ZWS;Rp+04!#a4$p!$me&!$j1'4GQ;Dp!%O='!#at%!#ai%!#dWZ!'6I%S;SO2S;T!#et%o!#dW+;SO1S;UO2S;VO2S;W!#bF>:rQ;TQ;V!#dWS;SQ;!&r3&;U!#dW%kO4Q;!#g7&!%HU%!v;$NO2S;X!tz%!%Gi%!#dA&!%Ar$;YO2S;Z!%Gh>8IQ;XQ;!&+EV4N!t;,!#d6/N!#d6-CO4Q;!&+H~!&+H04O!x8'!&+H/;!&+H'!#d,-!#g_$;!&'N/;\O1S;]!%E;BZ!#d#1ZO!%E;V!wf$^!tM0^O!%E;Rc!#Fj$_!sm0_O!%E8o!#Cp&!#Cs4hO2O2f!|E$`O2Q26Q;`Q2E!#ctJMO!#WO<!$3/=:2!$fb$;aO3S;b!$M{:9n!$M{D!#d`$!#X<58!s6'af8Q8eO4O4!#Wr'!s+/!$NR$8O2S;cf5!#X`,8!s29!#XMF!$^y\!#Vn+!#Y9B8s!$3,+!$GGE!$gya!#gl&:CO1S;dO2S;e!#Zd+8i!$M~/;f!#Zdfe!su+g!$4nfoQ8r!$Kh$!#AI5!s}WrQ8sQ!$5G'S;h!#j#B!#L7E;M!xmIMQ8s!#Bv,7!$3tr84__x8pB0138Q!~<;!$Iq'2O2S;iQ26f2f7O2O2Q;iQ28f7Q2=f6!%Bj&;j!sU$S!|z%k!#[^';!#[^$!$Jk'f6!#4X$!%B>$!sT%l!#4J%l!s>%9!#l37!#\?apB1138!#W#$m!$Jl-!&4~%[!%Bq+0O2S;m!#Op$Zfmp!%,o&!%;h$!#\S%>!w=$!#\S~!#\S~!#\Sp:!&:B&i392Hi!yo$9!s+$7f0O4!#\q9!$25'!#\c$!$,W5f0O2Q8;!x{%012D!#n,e!#>w?W!#>w1W!#>wWVO2S;!&'|/;n!#@p6V!#@p$o!sP0o!#?I?!#o#Wg01@]S;p!&c3';qg00FmS;r!'=|&uQ27O3O1!s6'^!,rR$A>S;sQ1ug01A[S;t!sh'O2Q6`!%4#$1000S;ug01B8S;v!sH%Q4fQ6ng01B_O2S;w!$M_%1uO2eO3S;xQ2FQ6aQ26Q6`!sx&S;yg01CES;zg01CaS;{!u#,|eS;}Q;|Q;p!&j6';~Q!u7,}!,\r$<0O1S<!u=+SQ1QQ;sQ1}Q;t!s_+<2O2Q2[!u6-<3Q;v!sF%Q!t|,!sR$4eO3S<5!u#$J!s@$[Q!,qM%<6Q;zQ;{!t#,7eS<8Q<7!#C28!{U'!#C,3lO2S<9O2S<!y-$i!{r%h!{r/h!s?&Q<:!#CD-f5Q6TQ6Sf=f0f!'?%&TS<;Q6SQ6ipB1!s5$<f>!$Op$<=Q6ff8!s[&C!s[1>!s[$]!s['?fD!s[&@Q6Zf;!s[&H!s[1A!s[$W!s['BfI!s[&CQ6Qp!+&V%4WO1!+D=25;!&f95!#ER+!&Ky+!s%D!#E^:8Z!%,_,!$ly$MQ!#N<%<D!$lp=!sS&XO2Q;b!$lxV!#F;%cf<!#E<,!s2/!%bE,!%d63<!#F?5!y3$E!su;O!%dE:!sy3!ss%;O2S<F!sg1!tD2!sU/<O2S<G!tJ06!tV1!#HM7g!t|3!t#4:O2S<H!uK?!#HZD!s=9g01MES<I!#C/T:8Q7AQ7!#HI'6S<J!#_BH8i!s`$B!#pk$\HS<K!sw'!#H,&9vO1S<LO2S<MO3!#HE,!'8b$<N!$Pp,!#Ii~10Q<N!u^0!srC!#IjD!#I=Cg01KWS<O!#GcU!$481!z~$PO3S<QQ7^Q!$pb+!xHA>Q!$n2-!#~~he!#K2g!uV$;7!#el$<RQ!$pvq!#M$h!#h?$<!$[IJ!#MG,!xbW!#hj%7!xIH!vQ%!#s,+!$q85!#MQh!#MI$i3:4__x!#F`$:i3;5__x10!s5$;i3<!s5$!$Zk$<i3=!s5$!$Jp$=Q!#:nF<0g01MiS<S!#@,&T!$[B%5!#@^'f<O2f;!#@Q+Q;i!sJ&<Q27O3Q28f8Q2=f7!#N_&<U!#N_%9O2S<V!#?u'f5!sr$=!$'p'=f>O!$;P%!s8&>f?O2S<Wf;!#eR%TQ1Qf?f@!sJ&f@!s@+Bf@O!%4m&!s0$!#A'+f;!#9A$Xf=O2f>!t+-=O2Q<XO!$s^^!#Ox[!s+$:!s+$;!s+$<!s+$=f0Q<2Q2[p+054p+055!$]>4p+057p+058!#PK+;O2S<Y!#PK$Cfxp+047p!$>S&!&0<$p!%X\%!$&U$Lp+04S!#Pd%G!zP$!$]W'>3HclpB213!#P}$!#Og$Xi3?2zh!s>$!$^0$!#P3$W!s8-!#PW$U!s8%i3@2H6!z@$@i3A2H5!s2$A!#QOB!#F1=jO2S<ZO2S<[p!$#<$p!&$s'!#F1%f!s?&Q<[O2O2ei3B2H4!t`$Bi3C2H!$^P$Ci3D2H!$`1$Di3E2H1!s2$!&|%$R!s+$S!uD,!$vs~!$vs}!#R_$p+01Tff!&u{0F!&fz'4G!yp$f0!,%r$28Q:b!&e%'!#Z,$af0!s3+!'$$$}O2S<\Q2X!'%X%0Q2Z!s>&!#O;$!$Wy,!$1J$!t=+F!{/&[!t>+!$[10JO2!'x'-S<]!tU+!'d&$<!'Or&!'gJ$!tZ%_!&a;$<!'gi&2Z!sB,a!#Ne%bO2S<cO2S<dO2fgQ:UQ<]Q<dfe!s1$^Q<c!$DI~!$DI~!$DIi!w`$:eO2!w0$!$DES!$#T3H!%7Uf@!%7J%:eO2O3S<!#gK-o!#gK-!#GYH!sf%!$QC+D!#F~-!#=CE!ub&!{q'!vL$2=f1!%H8,1Qf1!ve&Qf2Q1ZO!$#j7f0!$>`,3b!$1u]1!%+^~!%+^~!%+^;<^!}K%`Q<b!}K~!}K~!}Ki<_Q9t!}AS!&|^>!}>_!%AW3S<f!}'I!si&E!si5!&d2I<\!%RA%!#C^&1!|e$!%9;+!|m/!|g%!'%F$!sr$!|b~!|b~!|bt`eQ;p!#;^&Q!#c8+[!#c80!#;~&gO2Q<a!#Ie-v!sc,!#=S'7!sJ$Q26Q<a!#c'%!sU%g03\kS<h!sZ+26!#da%2S<!-=K$!s7$!se%8Q!#=>$!se/]RS<j!tA,!+iL&<gQ27!tc'g03^8S<k!sM6aQ1[!u2+<g!s:'0Q;~Q!#eS,!uD%<6!sO'h!s=,!tt-!,7U$8Q!-Dg$!tt+Q<j!sU,!tH+2!to-Q<k!sH52[Q1S!sH,2!s:'0f5!#i=$Q!'Kd$!vn%Q<4eS<lO1Q!$KZ+!sA&f=Q!s?'!#v7$!&8~$f8!sa'!#OM1!&H?%3^^S<m!#bX&W!s+$XQ:2!&Gk+!%i}&9m!sF,!#cF&O3Q!sc+9k!sl38[!sl+9m!sZ+!#co+<DQ8\!#cg%S<n!tt$!%7;:;3f1Q:5!#_yZQ!#_-J;5!#_-'Q!#_%2GO!v5$o!#^fM!%Hc\8sQ:8!#[tL!ula!#[J%5Q7DO3!uw6;7O3Q7@!uoN!t=@!&Gu$!#a55!v2B!s[/S<o!#YP`Q!#XF2!#X5&3!#X5+5O2f2!#5N,2FQ7uQ26!%K{%O2!s\+Q1Qf5!'N#$<p!sg,6O2f3!sg-!t0%4!#KN%qQ<q!#VB7!#VHCf0f4f;Q1Sf3f:f9f1f@p+03QO!'J|$!#;,$RpB213Ai3F2!'Ie$3Fi3G2q!s2%Gi3H2H8!s2$Hi3I2H7!s2$!va$3@!sb%p!#S6%J1r!s1$Ji3K1q!s1$K!s+$C!s+$Dp!#S:3!#ja'!#}3%g03_J!#OB+p!&cz$!%1A$O5eOgQ1I!&5q-K!&1g%!sP$IO2S<!#vl$!&;5=!&wC,!&6#,:!&iJ'8;O2S<sQ9=Q9Ip!&sS'p!&j:2pQ9<!&0f8<sp!&ic5!&:c$j!&:c%i!&:c%G!-]R/0O5!+69%Ri3L2c!#`>$L!uk4<rQ1aQ!&8Y,Q!&8T?>!&8T%I!&8T??O2S<tQ<t!t}$!&8T'Q!&8O,M!&8O-I!&8O%Q9D!$Gw$Q4DQ!&fc,!$#$%EO!&8+'I!&8+0?!sH-4!#UW,{!s-&|f0O5Q:f!&7we!$I=$O2S<uf0f3!&7wA!&5Z'4Kp+03hf3O:S<v!te&}!s-&~!sz$!tn$!tWD!v[%!&9D'9H!sr'!x6O93!x6%!&5{'CO2!x@?94O2S<wQ<w!zD$!x@8N!x@/J!x@/J!%6q-NO2Q4DQ94!xL3F!xL,J!xL094!sH-!xL8S<xQ:U!v@/L!wt&K!su$O2S<yQ<xf1!wuB!&ry'4Ip+03ff1O:f0g03`i!t%-!sr&!uY$!yS$Q1a!wh$!wGN5!wG2D!wGB6O2S<zQ<z!~j$!wG8O!wG/K!wG-7o!wG/O!wG&!%S+3G!wG,K!wG16!sH-!wG2S<{!|p+1!zb3!#6?$f0O2S<|f2O5!ww'O2!vW0<{!s`/NQ<uQ<|f3!sV,Q<vf0!sS&!w%L7!w%2F!w%B8O2S<}Q<}p+03o!w%8Q!w%/M!w%-!$L2,QO2!w5/Q!w5&8!w53I!w5,M!w518!sH-!w52!vF/P!{J&Op!|e&<|f5O5!#d_$!vDK!#iY'LO2S<~!vQ2G!vQA!#jF&<~O2S=0O2S=1Q=!#:z$f0f2!v^4R!v^/N!v^9R!v^1R!v^%=0!v^3J!v^,N!v^0=0!sH-!v^>Q!v^&Pp!{|&!zl%1O2S=2f6!#31A!#=''!wF$3lf7O:f0!w>UNO2S=!#752I!w>I=3O2S=4O2S=5Q=5p+042f0f4!w>4T!w>/P!w>9T!w>1T!w>&4Q:y!s\'!w&-4!%;},!w&3!uzTOO2S=6!uz2J!uzJ6O2S=7O2S=8Q=8p+043f0f5!uz4U!uz/Q!uz9U!uz1U!uz&7Q;]!s\'!uz-7!$Yr,!uz0!y|/U!y|&!s3$S!y|+5O2f:!yyA!#DX,Sp!|a$;!-yS&f0!v}OQO2S=9!v}2L!v}J9O2S=:O2S=;Q=;p+045f0f7!v}4W!v}/S!v}9W!v}1W!v}&:!~93O!~9,S!w91:!sH-!w9&!u}LRO2S=<!u}2M!u}J<O2S==O2S=>Q=!'<d$f1f8!u}4X!u}/Tf1!u}7X!u}1X!u}&!&Wt3P!u},Tf1!u}+1!sQ$!sH+!,?[$!z0-Y!z0&X!w&'!z0%9O2f>!z0B!#L@+Wp+044f?!z0-!w'HTO2S=?!w'2O!w'J?O2O2S=@Q=@p+048f3f:O!%U1$>Q1>!s/~!s/BH!s%$!ve$J!/-69>f=f<!v/6dO2S=AO!':F2=A!ub%Bf;!/,`&f6f5!vU0_!vU;=Bf4f3f2f1OOf0g03bJQ1fO1S=!$&Q$Q24fC!#Ou,!&X@$2O2i3M2t!$%Q$MO2i3N2t!$%S$NO2i3O2t4!s4$OO2i3P2t!s^$3PO2i3Q2a7!s4$QO2i3R2a!sl%RO2i3S2a!sl%SO2i3T2a!sl%TO2i3U2a!sl%UO2i3V2a!$29$VO2i3W2a!$2V$WO2i3X2t!sB%XO2i3Y2t!sB%YO2i3Z2t!#Qw$Z!|}2\!|}/Xf5!|}7\!|}1\!|}%!$'j3!+aF$=D!}<3T!}<,Xf5!}<+5Q=D!sH-!}<4]!}<&\p+04[!}<+=O2fB!}<B!s{$9!s^$p!{m$C!/2s0f0Q!{s~!{sOL!{sI9h!{f+9iO2S=E!{\>a!{\<E!{\/Q!{R%J!/6u2!{R+!{L'!{F'!{@'!{:'!{4'!{-'!{$'!zz'!zt'!zn'!zh'!zb'!z\'!wO~!wOMM!wO:?!wO1;F!wO+;GO2S=F!wO>b!wO<F!wO6KQ24fF!wO~!wOB!~w2`!~w/\f9!~w7`!~w1`!~w:Z!~w%G!~w3X!~w,\f9!~w+9Q=G!sH-!~w4a!~w&!s'$_!~w+AO2fF!~wB>p!%B[&_p+04<fG!~w~!~wL!zE-O!zE:A!#;c9!~k$H!#;c4H!w9%I!z\>d!z\<I!z\6MQ24fH!z\~!z\<!wU~!wUDP!wU:Bf>!wU/<Z!wH+<[O2S=J!w>>e!w><J!w>6NQ24fI!w>~!w>:!~l2d!~l/`f=!#bz+S!~`/d!~`:^!zM%K!~`3\!~`,`f=!~`+=Q=K!sH-!~`4e!~`&dp!%d^%!wt%EO2fJ!~`B!'`^$p!%e1&@fK!~`~!~`C!z$-R!/NL;@!z$09!z$,:O2S=L!z$>g!z$<L!z$6PQ24fK!z$~!z$4!w,~!w,;S!w,:EfAf=!#6^5mO2S=M!#6^4M!{7%N!wD>h!wD<N!wD6QQ24fL!wD~!wD2!~>2h!~>/dfA!#>+6h!#>+0h!~J:!%pA$=O!~J3`!~J,dfA!~J+AQ=O!sH-!~J4i!~J&h!{8+!x7$IO2fN!~JB!'dT$p!%Z7&DfO!~J~!~J:!z:-U!z::GfCf?!#E9,K!z,4;K!vr%P!z,>j!z,<P!z,6SQ24fN!z,~!z,+!v~~!v~2V!v~:HfDf@!v~-m!v~5m!v~%Qf<!v~<k!v~<Q!v~6TQ24fO!v~~!v~&!}}2l!}}/hfE!}}7l!}}1l!#pm%i!}f3d!}f,hfE!}f+E!sQ$!sH+!}f4m!}f&l!vS+!#Mv$O2fR!}fB!$+h$p!%db&HfS!}f~!}f1!y]-X!y]:JfF!/dF3p+05!yP$R!#8q4RO2S=SO2S=Tf>!ym<m!ym<T!ym6VQ24fQ!ym~2!v}~!v}%Y!v}:KfGfC!v}63O2S=U!v}5!$h4$=Vf?f;!vz:n!vz<V!vz6WQ24fR!vz}!}a150!}a/lfI!}a650!}a0!s5$4DQ<[!}a3h!}a,lfI!}a+I!sQ$!sH+!}a35!$0`%50p!%b-$!wh&QO2fV!}aB!%SW+!u6$LfW!}a~!}a$!yY-[!yY:MfIfE!yY65O2S=W!yY5!,B-$=XfAf=!yY9!w9$!yY9X!yY6YQ24fT!yYw!vi{\!vi:NfJfF!vi66O2S=Y!vi5YO2S=ZO2S=[fBf>f:!vl81!vl<[!vl6ZQ24fU!vlu!}?24!}?-50fM!}?74!}?14!#Fy0:0O2S=\!}L3l!}L+!s}$!}L'MQ=\!sH-!}L45!}L&4p!#5T$!#Dl&O2fZ!}LBRp+04Q!s^$p+04Pf[!}Lz!yX-^!yX:PfLfH!yX68O2S=]!yX5]!}C%^!#RP$!yU83!yU<^!yU6\Q24fW!yUo!vXr_!vX:QfMfI!vX69O2S=_!vX5_!vX%`!#Q{$f9!vX64!vX<`!vX6]Q24fX!vXm!}#28!}#/4fQ!}#78!}#18!#}x%!&Ya250!|r,4fQ!|r+Q!sQ$!sH+!|r49!|r&8p+057!|r+YO2f^!|rBVp+04Up!$|y%4Tf_!|rq!y7-!0'$:SfOfK!#[Z,!#764<!+l6$=a!#Pk$f;!y&66!y&<a!y&6_Q24fZ!y&g!v:ib!v::TfPfL!|K6<O2S=b!|K5!#WT%c!#P4$f<f8!vG47!vG<c!vG6`Q24f[!vGe!|C2<!|C/8!,u#$!|C3<!|C1<!|C&Z!|C34!|C,8fU!|C+U!sQ$!sH+!|C4=!|C&<p!%,N$!wP&]O2fb!|CBZp+04Y!s^$p+04Xfc!|Ch!x~-d!x~:VfRfN!x~6>O2S=d!x~5dO2S=eO2S=f!#OX$f>f:!y%49!y%<f!y%6bQ24f]!y%_!v9`e!v9:WfSfO!v96?O2S=g!v95g!|9%h!#Ni$!#3\%!v61:!v6<h!v66cQ24f^!v6]!|12@!|1/<fY!|17@!|11@!#cJ85:!ua%!#Xb258!|H,<fY!|H+YQ=i!sH-!|H4A!|H&@!v}&!#8-&O2ff!|HB^p+04]!s^$p+04\fg!|H_!y+-g!y+:YfUfQ!y+6AO2S=!0Mp4=!0Mp$=k!#N<$!#?h%!y+1<!y+<k!y+6eQ24f`!y+W!u}Wh!u}:ZfVfR!u}6BO2S=l!u}5lO2S=mO2S=n!#MS$!#3@&!v$0=!v$<n!v$6fQ24fa!v$U!{~2D!{~/@f]!{~7D!{~1D!#91%e!{g3<!{g,@f]!{g+]!sQ$!sH+!{g4E!{g&Dp+05C!{g+eO2fj!{gBbp!&]N%5!#<M$fk!{gV!x_-j!x_:\fXfT!x_6DO2S=o!x_5!0QC$=!#LW%!#>{&!x\0?!x\<p!x\6hQ24fc!x\O!ulNk!ul:]fYfU!ul6EO2S=q!ul5q!ul%r!#Kk$!~N'!ul0@!ul<rf5!ul4iQ24fd!ulM!{B2H!{B/Dfa!{B7H!{B1H!{B&m!{B3@!{B,Dfa!{B+a!sQ$!sH+!{B4I!{B&Hp+05G!{B+iO2fn!{BBfp+04e!s^$p+04dfo!{BM!xK-m!xK:_f[fW!xK6GO2S=s!xK5s!xK%t!#K#$!#={&!xK0B!xK<tf7!xK4kQ24ff!xKG!u[En!u[:`f\fX!u[6HO2S=u!u[5!%l'$=v!#JH$!}p'!u[0!$kR;=vf8f4!u[2lQ24fg!u[E!zx2!+&_-5Hfe!zx7L!zx1L!#@<9F!uI%w!{73!+&k+!t/$!{7'eQ=w!sH-!{74M!{7&Lp+0!,i#%!y|$O2fr!{7Bjp!&g{%5Kp+04hfs!{7D!xQ-p!xQ:bf^fZ!xQ6JO2S=!+j64=xO2S=yO2S=z!#Iv$!#<~&!xT0E!xT<zf:f6!xT2nQ24fi!xT?!uM<q!uM:cf_f[!uM6KO2S={!uM5{!xU%|!#I/$!}W'!uJ0!$k$;=|f;!}W$!uJ/oQ24fj!uJ=!zp2P!zp/Lfi!zp7P!zp1P!#6j%y!zY3H!zY,Lfi!zY+i!sQ$!sH+!zY4!$gX%5Pp+05!$gX+qO2fv!zYBnp+04m!s^$!}l$fw!zY;!x%-s!x%:efaf]!x%6MO2S=}!x%5!%w#$=~!#H+$!#<%&!x%0H!x%<~!#Gy$!x%/51Q24fl!x%7!u93t!u9:ffbf^!u96NO2S>0!u94>0O2S>1O2S>2!#GC$!|e'!u<0!$jV;>2!#SO%2!u<-2Q24fm!u<5!z72!$j[-5Pfm!z77!$j[05!$j[%>1!z73L!z7,Pfm!z7+m!sQ$!sH+!z74!$gk%5!s3$!$gk+uO2fz!z7A52!wv$!s^$p+050f{!z75!ws'v!ws:hfdf`!ws6PO2S>3!ws53!z-$>4!#FT$!#;/&!wp0K!wp<4!#^F%4!wp-4Q24fo!wp/Q4H!0g&<ifefa!t~6QO2S>5!t~55O2S>6O2S>7!#Ei$!|3'!u%0!$jP;>7!#Q-&OOf1!u%&5Q24fp!u%,!$z\&!yJ,!$gQ-5TfqO6S>8!yq5!$gT05X!#<t9R!w:%9!z03P!z0,Tfq!z0+qQ>9!sH-4O2S>:!z31!$gn%5Xp+05WO2S>;Q=2f~!z/B6!ut$!sZ$p!#sN%1@O:S><!z5/i3[3ms!$a{$[!v72!$ma-5Sfp!}#7!$ma05!$ma%>!%$c25!$ma+!sp$!uu'p!sQ$!sH+!}#%2FQ>8Q>:!u{1>;!|+%!z&:kfgfc!z&6SO2S>=!z&5=!wn%>!#GE$!#<9&!z#0N!z#<>!#^7&OOf3!z#&7Q24fr!|&-!wi%!w5'f0!vy/Z!vy/Vfs!vy7[!vy1[!z/:!$/$$>!%6d25S!w8,Wft!w8+tQ>?!sH-!+UE%!tH1!$f$05!$f$95!$f$$>@!tH3!$f$+5Xfu!tH+uQ>!sH/!0s[-5!$e|%5\!u`'!xY?ofkfg!xY6!|&$!$lQ4>!$lQ$>B!#BI$!x['!xY0R!xY<B!#Lo&OOf7!xY&;Q24fv!xY/!&VU$!}GA!up$9!uW$p!#s{%1D!$r6-!wJ0^!wJ1^!wJ:!/eu%!wG1V!wG,Zfw!wG+x!se5!/f,$!s\%W!w[3`!w[&_!tO'!w[?rfnfj!w[6ZO2S>C!w[5!,%&$>D!#?h$!#?2&!w[0U!w[<D!#IA&OOf:!w[&>Q24fy!w[3FO5Q4EQ1>Q=CQ1>!uU/b!uU&a!ub$!uUBtfpf!,6S55\O2S>E!uU5E!uU%F!#=J$!#<o&!uU0W!uU<F!#QH&OOf<f!t6$@Q24f{!uT3HO5i3\1bpB013\f0Q1fg03chQ1e!+IR95!+Bv$>G!&bz^5\!&]h%>HO2S>I!%X#%;Q>GO1S>JQ!&c&'>HO1S>KO2S>LO2S>M!&a/8>GQ>J!&`?%>JO2Q>IQ>L!&c2S>HQ>K!sm'K!&a#'2AO4S>NQ>M!v3;!#xM$>O!&cO'5cO2S>P!uO,OO1S>QQ!&cW,5!0X7$>RO2S>S!uN:OQ>Q!t_'QO2Q>PQ>R!&c_U5c!tC,!&c_-!tS%!u^'XO4S>TQ>S!&cb~!&cb/5d!xx'UO1S>VQ!&II'>U!v=%W!&Iv15!+Jl$>XO1S>Y!sV-!+K{$>Z!%k'?5o!&Kr05o!s\%[!&KuR5nO2S>\O1S>]!tS-\!su%^!&ctN6!,Z6$>_O1S>`!ss-!s7$aO2S>b!%l<HLQ2dQ:c!'qG/!-/R2:!zX$cO!'qG&>d!s/%!'qG0c!'qG?!se,pB!'qG$!+M~K!'sT'F!+wW0!s526Q<L!+Ew?>eO2S>fQ26Q>e!t_$O2S>g!%ne0f9Q6pO1Q>d!'r8$Q!'r105eO1Q73!'&}4!&B'$!%a$'!+C;]C!}p$!tz$h!%\/&>i!saA>h!'je0=!'kq-!%\a9Q>gf!%m<$!%n$,!'f:/!%m<$!%n-~Y!tB,!'f/~!'f/Z!zA+e!%lx%!yM'eQ!#8&$!#5PX>VQ>WQ>YQ!#4$F!#3nI>]Q!#3I=>`Q!~o,HQ>eQ2dO2Q>fQ6S!#3D&Z!s='S>jO2S>k!#Nr-!%xcLQ;p!t-+!&V4'2d!%a}$>l!&XH'>e!%bY%2dQ;t!tJ,mO2Q>j!%qw0!sC$Q;wQ6Oe!'a;$>k!}}$j!-:i&!&Uu$!sk+neQ>nQ;qQ;uQ;xQ;yQ!&W{%~Q<3Q<5Q<6Q!&V><!to&j!u&&o!&UZ3@!&TH-Q<<fA!#3;$!&UH,F!sI1?fG!sI&!&U6+K!sI1BfL!sI&!#3u+62O!+#$E!%o{49kO3!%no$!%oZ+jQ9lO3Q!%n{A!s+%!+#84c!s7,g!&S[-!+#8Q:6!sU2!+#Q4!+#0$!%pL~!&I$$7!%pL<FQ8qO1O2!&PI+6Q;d!#=>$pO3S>q!%pdb!'|oB!'{^%{!%pdc!&THU9{!&TH1!voI>h!vo39{Q!&T,$!%qDO!s=9>i!%q}_!#<J$!vn+!sr,sO8!%s$a>p!%rK0>!&V-C!+,Af!+&?,!%sd+!&N>q!+%W<!%t/'2!%sF+!1K}$!%t/-f8!%t-$!#7J%>lQ!&N#&!#8R4f8!%t,1!#::,f5O!&Kv/!tJ&8!#7F%sQ;jQ;k!&Lz%:O2S>tQ>s!sX/!s+J!&L>N1f0Q>kQ<2Q>mQ2[!+&3->jfBfGfHfPp+05Qp+05Yp+05]!+@rAXpB!&K/L]2H!&Rv$]!s+$H!&K%C>oep!%v39p!%uu?!tF,!#CZR!#CT~!#CTS1!&GJ'!#@+%27!-w]%!#Z@-!%<Q%5!#\t$!#Z@Asfofk!#Z@5[O2S>!$+04>!$+0$>vfg!#aN-!#Z@/V!#Z@;v!#|f&OOf;Q1fp+05?Q24fz!#ZA2G!#\o%!/Fs&!#g',cf0!#g&'_f|!'V?&f7Q1[!-5A$!sS-bQ1[!sT+^f{O6!s}1!#as/dO2S>w!#av-!s8$xf0!#a94!%5k$>!#}23!%5k%S>z!wI$f}!+-p&f4!tn,!tD0c!#c90cO2!&8$$!t?2]!#c96[!#c9+_f|O7!uS&>z!uS5e!t51e!t5:_O2O2!#^{$af~!u3+!y&%p+01L!u7%>wQ>xQ1[Q>y!sA'!ud%f2!wF/e!wF/af~!#kx$!0/x+5f!#po$3Q2FQ!/JV&1@O2!,5#$eKS>{!s;%5b!sP'!&QI&1@!#4]%[!#oh&!#gm=Cp+05Bp+05dp+05Ap+01!-47$!t[-h!'}F$!t[1C!#pj%!tV'e!s;%!tV-C!tV3!sd-D!sd2!uf$D!sd/D!sd/!u:@Gp+05F!tw'5Ep+01!1Tj$!t=+F!t=2i!|[%!t=-G!t=1!sR-jp+01H!sR/H!sR,!tg@Kp+05Jp+05lp+05Ip+01!1Uu$!t'+lp+01J!t'/K!t',g03fgp+064p+063p+062p+05!yL$np!1E[%5m!zm5lO2O2!u_'!tV&!#c5962!}i%|!#fB_m!#`H&}O2S>~!#cq+|O1S?0!#fB,}O1S?1O2S?2O2S?3!#cr9|Q?!/>f%Q?0O2Q>~Q?2!#fBT}Q?!#ci&?!#cb,RO4S?4Q?3!v3;!$${$?5!#fB'64O2S?6!uO+?5O1S?7!#fB-6!/+X$?8O2S?9!uN9?5Q?!/6]&?7O2Q?6Q?8!#fBU64!tC,!#fB-!tS%!u^'iO4S?:Q?9!#fB~!#fB/65!xx&?;O1S?<!#cH+?;!v=%=!#fB163!s>%>O1S??!sV->!s>%@!#Y@?6@!#fB06@!s\%A!#fBR6?O2S?BO1S?C!tS-B!su%D!#fBOIO2S?EO2S?FO1S?G!sv-!s7$HO2S?I!'h3~06!1o+$?J!&StG6!-J4%;IQ!'eh/6VO2S?K!t%$p!0a/$pB!+`T~!+`T~!+`Ts!#3H$!|nY?<Q?=Q??Q!{FG!{4J?CQ!zg>?GQ!z2lQ1QQ?Jp+06KO!'ehK!y{+NQ!'bA06SQ!yz,5n!'bA~!'bA~!'bAvf=f?O?!1Pq$!#>E6!#>@%O6g03hZ!#?;%!s?$MQ1!/fyo5ep!#DT&cp!#EN%!$$|%p!$']&jOFS?!t`$JQ1>!#k+%1[Q!2$k1[Q2;Q4K!tlpf!tqEkOFO1!#7u$MO2O2f@f1Q:\!tu,!2&l$!sG$NO2S?OQ26Q?NQ!0n5$S?PQ2Dg03j@Q?NO1S?Q!s6%keS?R!#8M-5O2Q?NO2!sE%mDS?!%\?-65O2S?T!sH$g03neS?UQ!s6&!s$%Q!/J;$!tN+4_O2S?V!#En$!s<,!$&[$?WQ5AQ?OQ?V!sB,!&sR%!/X7+2UO1S?XO2S?YO2Q4dQ?OO!/S9$0Q10Q26!sT06!#?i&dQ26!|r%O!,bA$!/[o&?ZQ?N!tU$!#@Z$NO2Q4_Q?!'dW$!#\H4!/[eH!/Z{+jQ4^Q?XQ!/Yj$O6f0O4S?[Q?W!#C9:6!v,%\!#FF^61!#@L&]O2S?^!#Cu+\O1S?_!#FF+?]O1S?`O2S?aO2S?b!#Cv9\Q?!/Co&?_O2Q?^Q?a!#FFS?]Q?`!sm'`!#Cf+VO4S?cQ?b!v3;7!v3%d!#FF+8O2S?e!uO,dO1S?f!#FF/8!|3%gO2S?h!uN:dQ?f!t_'fO2S?iQ?eQ?g!#FIV8!tF,!#FI/8!#FI-mO4S?jQ?h!#FI~!#FI09O2S?k!x~%lO1S?m!#CO,l!vC%n!#FL2!+I;$?oO1S?p!sV-!s7$qO2S?r!#>/@D!#FO1!'@#$?s!#FOSCO2S?tO1S?!+Qa,?!+Qa$?v!#FOO!%aQ$?wO1S?!+Q~,?w!ss%y!,9km!#7-'TO2S?z!#9/$?zQ9tO!'jQH67O!'K}0!+BSO!s<'3Q8c!'Gw$!#uX0!s4'!'howEQ!,Pt/?{!&b`C8sQ7G!#sQK<f!#n;M!u8:!tcI!&ug+7!#nwR!x#,!y#%7Kf1!xt$f1Q7!023$:@Q8!,/?&1Qf3Q1Z!+@g&6f4!yA&!#lvFf0!2A|+\O2S?|Q1SfZp+05Z!#lA%!+PQ\!&vq~!&vq~!&vq;i3^4Hy!&eP%^Q?PeO3Q!#=&$!#9{$!#7FX?mQ!#6E$!#5j<C!#5j1!/IM$!#5gRBO2S?}!'`y-?}O!'aK46!#UJ%~!sP0~O!'aK>?xQ!#5\T!$-E[;r!{c+!#UL1!#F$$@0!{:&ZO2S@!|L%Q@1Q1QQ@!sM$U!#EA%1!$/#0<;Q<<Q!']7,<>Q<?Q!'\k,<AQ<BQ!'\G&48!wS&!'\G26gp!'\G=6DO!$-z?!s%5!'[c8\O2S@2!s:1YO2S@!-A21WO2S@4Q;a!'\^D[O!sv2!v`$5!s:&@3Q!']K/S@6!']&X=!'Yf,=!s=&<F!s=/!']70S@7!#:F9!sd+G!sd1S@8!sB+!s+/!'[=$=O2S@9f9!tU1!s27!$1p=!t,+af=!'\o%S@:!'\r4!st-S@;!td2<H!tH?!$2J~!#:L$i!$2J<6!$2J%S@<O3Q>p!&{xe!&z]D8iQ7DO3S@=Q!+$;R!sg%@=!'>C-O!+$Fe!'V:V!'[]$!'Z:+!wKD!'[]O!$0WD!'^ke!wtG!,N~':EO2O3S@!']%s:=!'$F%^Q@!'\~m:=!tqm8o!tq$S@?!']4O!$7<B8s!'^tL!$MkY8s!t}-!,:s9?O6S@@O!'_SOI!tsO;?!~;M9y!w1&A!#JB&@BO7O6!$852O8O8S@C!$8Dq!+-,$:!s+$;!s+$<!s+$=i3_5__x13!s5$_p!$8q@!s%5!'_C6=O2f<!'xn,@!,/4&<p!+cY$6!'-b$<p!'K1%!#Wy%7!sD%!'_@&3f:!-JU&8f!sB$S@E!$1s%0f?!'`7':Q2=f9!,m60!'_7%1Qf?fA!t]%!s6&A!sB$1Qf@fB!sW&fAf!,-W'f;!u5$AO!'_m&>O2S@F!u7$!s6$CO2S@GfIO2Q@G!uN'W!'`F%f@!uN$WfA!uM&!$;b&!s+_S@H!sG>!'`=g!s+$_p!,>h+!'`<&6eO2S@I!'`['6`p+06cp+06a!'``76d!#F>%iO2!#FZ+gO2S@Jp,!'`e$gp!0\N&D!#fo'kp!#it%66p+067p+068p+06?p+06@!,?P1L!{k$!$X1-!'`p/p!$<aK!{V$@!s+$!'`^D!#I23?KO2S@K!uh&XO2S@L!#I$%LQ1QQ@Kp+06S!#I$&!$=A$!$=/u!#Px~!#PxRpB213^O3i3`3Hyq!vy$`i3a2!s2&ag040MQ!#Uz'1[!'_z$6f0Q!#lK$pB0120!x~'1MO3eO7!2o0$!#p+'?LO4g01<[S@Mp+060p+01N!w\%!$8W$n!%Ga%!#o4'!sC&!#o6-!s9&!$980!,Fm%!}w&!$95$!sI160!sI%!u;+!#O0%!xt$2O2S@N!xt&N!t3'f0O2S@O!uU+D!#}@-!sB$PQ85!t&'6!s}/!#nM$!#m2%!s9%@PO2S@QO2O2fBf2Q;Rp+069!|B+!|L$!#sy,Q@Np!%:E'!#h>%!#h#%!#k4Z2!#k4%@RO2S@!+ta%!#h[%sQ2;Q@RO1S@TO2S@UO2S@V!#h\>?iQ@SQ@U!#j|S@RQ@T!#hH%@T!#hA+WO4S@WQ@V!ud&>_!#je+9O2S@!+Ur%>a!#j]/9!#JS$YO2S@!+Ur9>_Q>!00z&>aO2Q@XQ@!+UzV69!tC,!#jZ/9!#jZ-nO4S@[Q@!+U}~!+U}06:O2S@\!xL%]O1S@^!#YB+!s7%_O2S@`!#Yr2!#n:$@aO1S@b!sY-a!s>%c!#[n@!/C^16E!s\%d!#[qSDO2S@eO1S@!->,,@!->,$@g!#jZONO2S@hO2S@iO1S@j!sv-i!sv%k!+VFr!#jU,!+V$K68O!+V$H:J!,apF!#V%0!+UA'gf8Q8aO4!+62-!s+%f!+T}<!,-p;!s+/;c!sg;!+Uri8y!#kTG!'aT&8rO3S@l!#R2K!#Kr@!#Ps$!zT$!+T&$!#Or&S@!-:I`!+Ty$@m!su+o!#Pl`NQ!,0bN!,xdp!,ci$!tI3!x=i;5!#YJ,O8S@pO!$_;r!+TvA!$m&$S@q!'T%%Qf0!+Tz$!#KE$5Q2=f4!+,@&@r!#L2%6O2S@sQ28Q:Tf5O2Q>tQ>tQ2FQ90!,ai$1Qf6f8!so%!#JnI!+T^Q!#@3+[O2S@tp+06X!+Tn4Q?|!#@u$Zp!$2o&cp!#?e&4!+Tb~!+Tb~!+Tb~Q!#@+$!#=qX@^Q@`Q@bQ!#<CF!#<1I@fQ!#;d=@jQ!#;2i!#og<S!{e%u!#;J-1QQ@up+06PO!#o]1!#;VDp-0!#Wo/!,/d>c!#9R[!#\j95O6!#[bF!+;|,!#\r\!tQ:6O6S@v!#\R$!#5>P31i3b4__p!%_`$b!vh32Ff3Q26f2!#4y$1O2S@w!#4|$FQ;Of5!#XH6!#4$531!s+$b!,n[$?|Q!+5B,@tO2p!#um&!#AU+|O2Q?|Q@t!#3v%!,ON~!,ON~!,ONw3i3c2HxpB213c!x%$!s+$20O6!3As$!#S+6O4Q:U!%Hh$p+01O!$\A4!%yR$@x!sZ&mO!/I0-1OQ@x!#SJ2m!#S#$S@yO4fE!+bW'5l!}>$!s`'PQ@Q!0/p+g041j!s@%61!t#'p!$^g&\f4O7Q@yp+01]O6!3D<&!tO,!ti,g043!sl$2Q@Q!#VE&5m!#Ud$!$$|d?pQ!$7nF!$7\I?uQ!$77=!$$&W!%<$?p+06O!|_%+06!&o<+p+06QO!/@[L!$6i&8zQ!//x/6ZO!//uA6Y!$kg%6Wp+05^p!$H}&op!$LM%63p!//u~!//u~!//u~2F!#^C'!{A$Q3Tg045;S@zg046XS@{Q2M!{m&g0485S@|!}J$!s;'!~'%3!#Oh$@z!-&2%!|W'62Q1Q!|A&mO2Q2L!sc8!$jC%!tY+3!#=`4!y[$S@}Q3TQ@zQ!tf+nO1Q!ta/!#`2$60!ta=3!ta$}!sS%!ta1!sc-!$kR@Tp!%ic%65p+05Rp+01^!/\1$!u:'5!u:5!,cD$!u7160!u7160!tR%2!u7=6Q!+I6564O!$kk$61!uK161!sw%3!sk$!#ca$7p+01U!sm85!sm'!w5$~!sp0!|r&4O3SA!%sT%!#BV&!so56!so'3O2SA1!$Td1A!%nu-!t1-3!t1%5O3!#d_11!sS64!sS%6!vI$!,|<%!t[98!t['5O2SA2Q@NO2SA3!#e#'QA2!1';'O!#e#&Gf0g048TSA4!#3p+6O2!tL,O2SA5g048k!tc86!t`>7O2SA6!tc%4O2SA7!#el0QA7Q2;QA5!ta'fI!#el'!$h/$p+06>p+06;p+06:p+069!#el%Wp+05V!$UO%!u]4Q!uF/!tV$8!u2&!t;$SA9O1SA:O2SA;O2SA<!}T%!sn1g049LSA=Q27!/8n%A8O1SA>Q!s:$!w2&!s$,SA?Q5AQA3QA<!ta3!$To/Q10Q!s}'!$V&%!wU%F!w[%SA@QA>!sL+f0!#lL&SAA!u:&SABO2SACO1SADO2SAE!$WK$A3!$WK??ZQ@NQ@!$W'&@NO2QA;QAE!$W'bA2QA!/+;$0QA2O2QA:QADQ!12xM4lQA9QAC!#g:7g04!&z:%!s%$A@g04:IQA8QA>!tD'>!zu+5O1QAB!tK$0!sl,2M!v'0;QAAg04;!~q%!s'$!sp%!xF'<OB!s&&!$YB$AFQA?!$V5:!'Y&$A!%_~&@]O2SAHO!$V3&AGO1SAI!vK$sQ@_O2SAJO2SAK!#jM8AGQAI!uO'IO2QAHQAJ!#lVT]Q@!$YC&@_!#j=+_O4SALQAK!uE;@!uE%M!#lm+AO2SAN!uG,MO1SAOQ!#lu-A!|i%PO2SA!//>9AMQA!/-O&AOO2QANQAP!#luVA!tC,!#lu/A!#lu,36O4SARQAQ!#lu~!#lu0!1^}$2SASO1SA!0eL';QAS!v=%U!#lo2!$v~$AVO1SAW!sV-!,&H$AX!#G[@M!#lo1!,Dp$AY!#loSLO2SAZO1SA[!tS-!0NT$A\!#loO!%s`$A]O1SA!#ol,A]!ss%_g04;]SA`!#6C%NO2SAa!-6|&6!s<,!%9^%!#6l'!sO$b!s0%3!#7X$!#H_$NQ27!sU,b!+\1'SAc!sd,OO2SAd!sH$`!#7y+!uv+R!#Xu$O2SAeO2SAf!t_/QAe!t]1!s7$SAgQAe!tY,QAe!tW0g!tW-hQ!#9?-!tD+S!tD$!#D$$AiQ10!,GHsRQ1=fYO2SAj!#<j$Aj!#p2MD!#[Z,!$4NG!$JD1!$Jx':1Q9j!$I~+Ak!sP&!s/+!$Jw+[!sY,!%Sv%l!/0T%!$KQ9!$L,+!%Tc&@4!+Dr+!-p#'Z!sl+!,%U5!$KUB!#q?%;!#r6+;!#r69!s+%ef4Q<HO4f;!#qN,;!sP6<F!sI3!s27!$Jt=!s{1<E!si=!#sM:!tNJ!#`yB!$Fu9!#a8P=!#a8B!#oc'!%hw$8u!%hc%2SAl!/eE3FQ1s!sB%mQ@<O3SAn!#ap+!$A:VAnQ7^!+EZ,!sSAl!%UT0!$bOF!vbP9x!tOA@<!-Ze/!ujZ9w!uj1!x$:>O6!uXG!$OP\@l!-ZN$Ao!$ft/!#u+LAoQAl!$OPM!-]@D!#z&D!#yUaAm!{:,;5Q!/m;M!/5/E!$Iz[!#{5+!$I_/!#xq-!$Gp~!$Gp,!'tL$bi3d4__p!$Gu$d!#:MM2DQ2Ff!&9R$0f9Q2=f8f:O2SAp!#=n-p!#=n,f9!#=m'!#>a-f!sG,;f7!sc,f7!sb$f=!sW%!#S4+f2f9O2SAqf8O2SAr!$Hs/Arf;O!#{1&!%Z&%Q<UQ<V!t2&>!ty%!24?$!tO%=!t-%>tfEO2Q!$Gd%8!-u?$Q26f;Q1Qf:f!2,T%!#{@I!#{Xgp!$G#8!#o-%!s+$df0Q@I!uS&D!$K+%6!#Ah5fO2O1SAsfDO2O2fDfBQAsQ@Jp!$G+$!#|R3!#A7$aO2SA!#od%CfEf^!$G3&!$G%,<p!$Fr5H!zm$!%w}=!#d{Q!%wkMi3e3z!0{a$3ei3f3H!s3&fi3g3z!0{-$3gi3h3H!s3&!#dO$!$oh~!$ohSi3Hx!$og$iO:Q!#SK$!#Q2$!#NXXATQAUQAWQ!#M0F!#LvIA[Q!#LQ=A^QA_QAaQAcQ!#J_%fQAhQ!#H~l!#}t<!'7=$AuQ!#I4,1QQAup+06\O!#}tM!#I@-!#5Y/!,}:T!#9/V@A!$5>0@v!#}R[!#?f97O6Q!$Z{&!#9lV!#9B&!vA6!#7\'@wf3!+`k$!$|'$Ff6!#7Y';:!,~'$!#}\I!#6+$!#}b-!xm,@JO2SAvQA!/G|%At!#9%$QAvp+06dO2!$Y<$!#5J$AtQ!$U<&^O!0X>$!#4^~!#4^;!s+$!$St$f!s+$gp!#4B~!#4B[p!#4;$!t~%!#~/;UQ@~QA0O4p+03Z!3D1~!3D1,!$P\%!3D1-67O!3D1$g04<?SAw!tV$!tQ~9!tL08O2SAxO@Q1!0S2$?Q1CO1SAyQ?k!sL%!#Y&$zO3!tr%=\!tl3f1!,6i%!,\P$^!{:%1QQ1^g04?=SA{O2Q!$3r&SA|!|E%i3j1g!|+$jQ1>Q!4Gb&p+01Zf!#rP%<!4Gh-!|d$0f0Q!vB~!vB&;Q1^Q@\O@Q!2g%'1^!2UF&!4YJ5+06;O4O1O3g04@aSA}!tp~!tp$<Q1^!tE%!x%'Ay!xD,=O2Q!wy$!w3'!w-9^!w-'@!w-5!s2%f0!uuJ=!uu%Q!up~!up&?!up&>!up8@O2SA~!us7g00OHp+06Gp+06Fp+06Ep+06Bp+06Ap!#tC%!$&X$]O8!0~>'!1LV+Ip,!4Q3'>Q2JfSf1g04B=SB0Q?PQ2DQ?Q!s+$!%L+/HO2SB1Q?NO2SB2!sF$!%L,/!sF$3!#v:$?UQ!s1&O2SB4O2SB5O2QB0Q?QQB5Q:\QB2QB4!-s1+9!-wq3:]!tL/JO2SB6!-wq+!#GW%3O2SB7!}a%B7!-wg'pB012G!&rz%5Q1^!-tB=Q1^f0O4Q?!-t@'!|D$!$`4-!sI%2!t&/Q2H!-t+4Q1^Q2HO4SB8QB1!su/!#yH,!3tg$!2LK5?E!&mj%B!zk$DQ3DO1SB9f1!#lMSEO2O6SB:O3!t,&B8!vk/KO2O3SB;!yn&+031Q1JQB9Q74!tD&<!tBTC!tB%=O3!sr&!sjVD!sj%>O3Q4E!sj&B9!v&%p-0f0Q6TQ<Si3k1ln10113k!3~w$!04=&i3l1e!xd$lQ;zQB:f0O6Q<Sg04BWQB!,t{$B2!#?C+0!%Qv%SQ3DQB9!4/=8Q!4/8-1O3O1Q!4/3-!$+D$@hO3!2Qi?6PO!2Tl'f1!vE+3TQ3Df3f2O3!vNTK!vN%?!ss24f3!ssVLO2O6O3g04C6SB@!wE$9!wE+QB9f0f5f0!w>213513!/%c$l!tM&5f4!tMVMO2O6!wu$!uA$f4g04CSSBA!smG!sg%6O3Q!u/%!x;%!u/%3Df0f7f1!u/E6f5!u/VN!u/$!0d@%3Df6Q2B!y3+!#9^9NO4QA{O4!x#%3Df7!s[FO!s[+!#:n$3Df8!s]FP!t:,4H!zZ$!sYDQ!sY&Q3D!wT&9Q!wOMRO6O3SBB!#5U+!#7S$AO2SBC!#7S%C!#5_%SBD!}'F2!}'42!$6I$!|l,YO2SBE!#5H9ZO2SBFO3pB112SpB113c!#<D&!#8q$!u\$8!u\NQO6!wO$BBQ4H!|8$!saLSO6QB9!v=3BO2SB!$6Z%BG!#8v&!v:D!x=FUO4SBH!x@$SBI!vi3Q!s9$4QBF!v[:[O2SBJ!v[3013kQ!x'G!toFT!z-&SBK!tl5K!tl%E!&}^%!t1+BH!$vd%!/7`00!zx%!u#%!$vL&^fGO6!#=D5!sQ%FO3!&X#%S!#8[$!#N+$f:f!%ON&!s8%Ef9!s812R!#97$2!#9A'!s@/f9f!#8?&!#9e$x!t+-ki3m2x!z=%m!'?4$f0O4n2002!#4T$01020141120!s7&00QB9!zi&0QB>!wv/B6!#Fw+!wa%=O1f0Q4f!zZ$>!%f$$212S!$/t/B1O2SBL!$x=/B=O2SBMO2SB!$/q+BLO1SB!$/q$s!s7$MO1SBPO2SBQO2SBR!$/r8BLQB!$/r&BOO2QBNQBQ!$2BSBMQBP!sm'P!$2B+hO4SBSQBR!$zX&F!$2'+JO2SB!-Pb%?H!$1{/JO!un$UO2SB!$ys:FQ?H!%cQ&HO2QBTQBU!$1{VJ!tC,!$1{/J!$1{-?O4SBWQBV!$1{\B?O2SBXO1SB!&i&,B!&i&$BZ!$1H2I!s>%!-Nn/B!1T8D6V!$1B1VO!%S{V!wA$!-Oh/B!1T8S!#bV%B]O1SB!$19,B!$19$B_!%b^n!#7M&SO2SB!-N1%B`!#7M%!#caFIO!,a;_!$oVh!0&z%HO2SBa!#y[,SBb!#cn'Bb!,`rPFQ!$n{-!t'$O!$`~&;!$aA'1!s?+!#bN4f!#og&[O2Q1^fZO!,`t~!,`t~!,`tu!%RQ%!$1r$!#5B$!#3/XBYQB!&gf@6U!~:2U!~:XTO2SB!2,6-QB!2,4&!#40/T!}]%d!sP0d!~d@B^Q!~5U!%_7u!'g1$Be!#oX1Bep!%?x$O2!%_,eJ!wI&!%_,279!%_,?VO!%_,W@6!$9h3!%^3&@5!%^d%!-;vH!%]+,!%\]3<E!%\AG!%[w,!%[b3!s=&9f:!so9!%[t~!%[t=!&fbd!%&a@P!%[@Y:PQBaO3SBf!$2qK!%Zy\!/gn+!sS@Bf!%ZyQ!%\},!%Qv~!%Qv0!s+$!%QmT!%QI$@E!#vr&f7!#;Z,DQ28Q!$/t$!#3_$f8!sD$f!$/m-4O2Q!%NW~!%NW7!%NH,72p+075p+073!%NH776!#=G%h!%NH,79O2!$-:&gfip!1fc%!$Vu$=p!#hn&Hp+06Ip+06Jp+06Qp+06R!%NB~!%NB\!#8='h!#8=$g!ul&WO2SBh!#D2%hQ1QQBgp+0!/k;$!%NL~!%NL~!%NLS!#R:$!#z4&i3n2D!&gE$ni3o3_!2-a$3o!sE$xi3p5Hfil!#et$p!#C;>!#C[/1!sF3i3q4Hgf'!t8$q!#rj2X!#rj&:!#rj5!&]/%!4sC$Pp!4vl&Hp!4xP&@f{fw!&e{$!&eH+p+01cf:f0f9Q4HQ1EQ2K!#@R+7O!'YC%6!%A'%E!#}3+X!{t%!$zd%3kg04E1!tO%,!$|U'!sh1f8!-3H%A6Q10!sq-Q@!+fy%66O1!1sI'7Q?q!%OB%7O1!3O]$:!5@D$p!%Nj&5O3SBiO1g04FZ!s<-2!-`D%1Q!2go$!$iE+Bj!s6,5O2SBkO2SBlQ1!,ub'!$i~+!$:S%!$kc'1!$ke'!sI-!$kV%!#XZ$GQ!3&l+!sn0BjO1SBm!$ji+Bn!sE0lO1SBoO2SBp!#df$10Q!sI-1QQBm!sO$kO1SBqO2SBrO2SBsO3!$gS+!s]$O1!$eu/!s9&4eQBnQBn!#Ve&nO2QBpQBs!$g]a!#C-%2B!&:x%!#v~%QBoQBr!$gcQBl!sZ$!#W'HBjQBm!uD'mO2QBkQBq!s7'q!#V{$OBO<!$dO:!'V>$Bt!%T|VAxO6O2SBuO2SBv!#\6+tO1SBw!#\6,uO1SBxO2SByO2SBz!#\69tQBw!u1'wO2QBvQBy!#\6TuQBx!sm'x!#\6+]O4QBz!u~;>!u~%!2sT+6?O2SB!2sT+B{O1SB}!#\R/?!#LL$~O2SC0!uK:{QB!2sL&B}O2QB|QB~!#\RV?!tC,!#\R/?!#\R-4O4QC0!$gL~!xh%~!xh$C!2W9/C1!#Oh6!&_r$C2!sP02!#\rDK!#Q^1K!#Q^WJO2SC3!tJ03!#\rST!y2$C4!sm04!uc/0p!#u5$SC5!sK05!t:%!#]9e!#7<?ZO2O1SC!$zA%W!#7?,1QQC6!sR0X!$}C'3!#]iF?O1!0T<K!'8x'm!'8x&!%V,?!/+M;!'7f'af7!-b~;!0Rh9!#OrF!%~a~!#NZ$7Q7A!%RjL!%y7,!s}AM!&-1+7@Q@?!&,n,!#MEjQ!xX8@rQ@s!zB%!#~:%8~!zQ/f4f5!0J|%1Qf4Q1Qf5!%QY%3!#LRdf!%8Z6!{3$`!%8Z&_!s=0b!s=$,!&aM%!s'$jp+069!#KB%;!v4$!%8g~!%8g;i3r!1wv$!-#`$!2JW$!#bi~!#biS!ve%QBiO2g04HF!#E?1!1fU'A!0zM1!sX$O2O3SC7eQC!'%q&A!-7:$!#Fd&Yf0!%26/6!x-%8O!/mu&Df2!s~2!#Fj'8p!%2`&O2!#wL+fKOGi3s2K!#K`$si3t6Hrest!sF$3ti3u5!s6$pB013!{S%x!xECi3v3Hw!sh%vi3w3Hb!s3%wi3x3FR!s3%xi3y5Hinv!s5%yi3z4STK!'t5$zi3{3WM!s3%{!t??012Si3|3MI!sS%|!sSE}4ART!sT%}!uBBSi3~4PRES!tr$~!s+%i403RT!vP$40i413HA!u:$41pB0141i422BZ!s2$!$;i$~!t4'1!#O59!sR$0!sL+1!sL9fw!/b@'Si432F!s2$43!#Os6!1Dp$!sR'42v!sR%4!sRE52v5!sR$5!sRE62v!z7$46!sRE72v3!sR$7!sRE82e7!sR$8!sRE92e!uR%9!sRE:2e!uR%:!sRE;2e!uR%;!sRE<2e!uR%<!sRE=2e!y+$4=!sRE>2e!yj%>!sRE?2v!s~%?!sRE@2v!s~%@!sREA2v!s2$4A!sRC!z~2!}054B2m!wr%B!sr20!sr<!}|:pB013[!sl?213l!#@a$i4C5Hpo!#4s$4C!sa$0O8f2O?i4D3Hwr!}t$Di4E4Elen!s4$Ei4F2Ho!sY$!%<@$x!tb?212Ti4G5Hoacc!s[$G!s[10!s[<H5Hbrng!s[$Hi4I5Hb!sj'I!sdEJ2Hz!u#$Ji4K5HBtop!sa$K!tMHSi4L2HU!sX$Li4M5HrngE!s5$M!sa?!x=%N5Hacc!sU%N!sUEO6Hhome!sV%O!sVEP4Hcl!sT%P!sTEQ4HBfh!sT$Q!sTER4HB!#V7$4R!y\7!sT'!w'%S4Hbfs!w,$Si4T6Henvsp!s6$Ti4U4STKf!s4$!#@[$S!s2%i4V4LOW'!s4$Vi4W2MI!s2$Wi4X3STK!s3$X!s+%i4Y3Hbd!t`$Yi4Z3Hcf!s3$Z!uCE[4Hcl!~/%[!sTE\5Hlive!sU$\!ur?!sU%]3Ht!yi%]!sSE^5Hen!#36%^!|>+!vv9Si4_2L!zf$4_i4`2LV!s2$`!u9Ea2CR!sR$a!taEb3VS!t_%b!sSEc3SP!sS%c!sSEd3FR!#=Q$d!sSEe4ART'!sT$e!sTCpB013>!szEf4Hrok!sz$f!sTEg2Hm!sR$g!sREh3Her!sS$h!sSEi3Hg!zj%i!sSEj3Hf!t$%j!sSEk4Henv!sT$k!ydC!sZ$xi4l!}T$E!x4%l!t2?!zB%m3Lcs!sS$mi4n3Lc!vo%n!zDEo3L!}Z&o!sS?!t5%p3Lcw!sS$pi4q5Lcse!|d%q!t7Er6Labo!}i&r!sVEs5Lmon!#:Z$s!sUEt6Ltran!u{%t!sVEu5Lrefl!sU$u!sUEv4Llo!#:n$v!sTEw4Lp!#:a%w!sTEx5Lpus!#8D$x!yfEy4Lown!sT$y!sTEz5Lper!|B%z!sUE{5Ls!xC'{!sUE|4Lst!z&%|!sTE}3Lmi!sS$}!{9E~3HA!v2%~i503LRTpB0150!vnD513LOW!sS$1!tbD525USP16!sU$2!sUE33SPH!sS$3!sSE42LO!sR$4!sRE53LO!~]$5!#Ky'!#9i;562HK!sR$6i575Hsep!|6$57i584Hop!s|$58i594Ho!%2j$59i5:4Ho!%w9$5:i5;4Ho!0hC$5;i5<3Hi!yk$5<i5=3Hb!~F$5=i5>2Hu!s2$>i5?3Hr!|B$5?i5@3Hba!s3$@i5A2H!sX%Ai5B3Hk!sL%Bi5C2H!y7$5Ci5D2HA!s2$Di5E3HFD!s3$Ei5F3HM'!s3$Fi5G2FR!s2$Gi5H4Hi!#6;$5Hi5I2Hb!s2$Ii5J1Q!s1$Ji5K3act!s3$Ki5L1!y?%Li5M2!#51$5Mi5N2f!}u$5Ni5O1F!s1$Oi5P2u!xj%Pi5Q2u5!s2$Qi5R2u4!s2$Ri5S2u!va%Si5T2b7!s2$Ti5U2b!sb%Ui5V2b!sb%Vi5W2b!sb%Wi5X2b!sb%Xi5Y2u!wC%Yi5Z2u!wA%Zi5[2u!ww%[i5\3j5!s{%\i5]3w48!s3$]i5^3w4!sM%^i5_3w3!sr%_i5`3w2!t?%`i5a3w!{4&ai5b2j!sY%bi5c3osz!s3$ci5d2!#4M$5di5e4lef!v]%ei5f3nx!s3%!0aD$4i5g1!xH%gi5h4!#Y>&5hi5i3!#IZ%5!/[;$jpB012Fi5j2!sK&ji5k3mo!xI%ki5l3P!xV&!y6$2~i5m3lvs!s9$mi5n3cr!s3%no").
Qed.

(** "unexpected end of file" (0x22d00): a literal the runtime keeps addressable (its ACC_LITS row), with one 0 byte
    of rodata after its NUL up to the next 8-aligned address (as PGzgetsOkB's). *)
Lemma grK_elit : ro_litA RT GRB_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#$p9p%1p%2p%3p%4p%5p%6p'2g00[[S10g0000S11g00=SS12g00>1S13Q!s%$g003IS14g003nS15O1O1S16O1S17!s2%8O2g00?6S19Q!sl%6S1:g00Mm!s6$4HeO2Q12Q!sc$2S1;Q18O3g00R3Q11Q18!sM%JNS1<p,2RTg04L6S1=f0O3i201zpB0120g01<@S1>g00QWS1?!sz$4!s%R!u7&@O1S1AO1S1B!s7%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1!s$'S1J!tG@3!s+'!s/+!t5$KO1S1L!sg%MO1S1NO1S1O!s~,!t-,PO2S1Qg00G`S1RQ1?Q1:Q1PQ18O2S1Sg03TNO2S1Tg000mS1U!vS$O1g002HS1Vg002kS1WQ1CO1!s=$4SQ1VQ1W!tZ$O1O1pB1!xc$Xg02fW!sf$f1f0O3S1Yg00k3S1Zg00IUS1[f1!tK&4!s\%i211mpB1121i222Σ!s2$2S1\!xw$RmS1]g00STS1^g00SnS1_g00M0S1`g00:YS1a!y?%0NS1b!s[$TE!tR$p,2ΣO2O2S1cp,5fk_ofg00UfS1d!yR%eg00WIS1fO2!v7%g00LPS1gQ1cO1S1hQ1g!s`'Q!s[$1S1iO2S1jQ1gQ1f!sm%kg00XkS1lQ1b!zB$^!sD$?g00YPS1mQ1eQ1jg00Z2S1n!sK$b!sQ'1!u3%ZXS1o!s\$!s%%:g00[8S1pQ1cQ1hQ10!sQ$hO2!t^0Q1i!sA'!te$qOBQ1f!tj'!sA'!tx'O<p,4HfkEO4S1rQ1kQ1]Q1RQ1^p,7skip_fk!ue12S1s!u?%CGS1t!sM'crO2S1uO2Q!yh&g!sg,O!tZ'vQ1uO2S1wg00\5S1xQ1sQ1uQ!s?$Q!vK4Q1m!sk,!sx4!u?&!s;/!v%7qO<g00\^S1y!t3$uQ10p-0!tX$Q19!s1%Q1uO3eO3O6p,5HresSO4S1zQ1w!v--!yE+]DS1{O1!v64|!sP4^gS1}!sP6~!sP4`JS20!sP521!vn'tp,5cr!sA${!sA%2!sA6}!sA%3!sA520!sA%4Q!~Q,:!x+,!t+2!sx2!s5,!te&5!slB!t<%!slC6!u}%Q1_Q1_!sl'lvp,5lv!u`/7!s8,!uW&8!s8,!sr&9!so?!us':!so4;!so4<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2D!{R0!w}'{!~p$2E!{X%2F!sI6}!sI%G!sI&H!sI5!t}$1S2I!sI&JQ1RQ!x^%!xI%!x4%!wL%!vd&!wR&!{x-lvO!|/%!vl/1S2KO2S2L!s@0!ta&MO2S2N!s@0!#58$2OO2S2P!t4G!u2'QO2S2RQ!sz%SQ!sh%TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]Q1xQ1|Q2DQ2FQ2\!#3#9!w@-Q2E!~v&2E!~j:!sz$~Q2CQ2HQ2[!szB}O1Q2G!sz'G!sz>21Q2BQ2JQ2Z!szA20O1Q2I!sz'I!sz?2Q2A!s+$YQ1y!s/$2!#4l%22!#4l'!s=$O3eO3!sZ$3Q2@!s+$X!sZ$3!yH$!sZ%3!sZ,3Q23!sZ,4Q2?!s+$W!sZ$4!yv$!sZ%4!sZ,4Q24!sZ,5Q2>!s+$Vg00amS2^Q25O1!sB$6Q2=!s+$UQ2^Q26!s=&9Q2<Q2PQ2T!vA8Q28Q2NQ!#;U6Q!#;P0Q1pQ27Q2L!sSJ!zj,!zw4!#9<1lv!~c%_!|D0Q2K!wv'KO2OB!|G0Q2M!sC'!{R$`!sF/dO1Q2O!sF'!{j$aO<!uu:;Q2S!uuL:Q2R!uud!u^-!zV%Q!ty'Q!u^8!uS82aO<O6!s$3p,4HresO4S2bQ2]g00bKS2c!#=Z0?Q1t!#=Z3S2dQ2c!#413e!sU&!vd%f!sI%!#;s,1S2g!sx'iO2S2hQ2c!#A'%!t6&!#B}&2i!sA$cO1S2j!sD'hO2S2k!tH0!#6/%l!tH'KO2S2m!tH0!sI&n!sI'EO2S2o!sl/!#5g&p!sI'QO2S2q!t70!#6~%r!sI'!y_$s!t7/!sl't!sI'IO2S2u!tZ0!sl&v!sI'GO2S2w!ua$`Q1a!y5%O2S2xg00c0!#G812yO1S2z!vK,2y!vK%{Q!w},!|C%!w}2!|C'|g00dOS2}!#L-&!#Lz$2~!s6$3!s%1!sB%30O1S3!s0$2!s7%3O2S34g00e7S35!u>$~O2S36!tE&33O2Q!s?$g00eSS37Q2~!s<$S38O2!#K?%39!s/':!v+'!sl$;g00f0S3<g00fLS3=!sc%f1O3pB0000i232HapB0123S3>Q3;Q3<!tI'!t-+pB1!sF$?g00g0p,4addrg00;Yp,3ptrp,2DSp,2ISp,2g0O4O1S3@!u}$AO1S3AO2S3B!s}'@!#K2%tQ3A!s1'g00gaQ3@!s9$!tE-!uJ$CQ2}Q!vu%32O1S3DO2S3EQ!vC,D!vC'Q!v>&!sH$F!v>,G!s/'H!uY&!v%&D!v%,!u{'I!u{1F!u{3Jp,5HBf6!#EK-2BfO2S3KQ35!s3$!vZ$S3LO2S3MQ1RQ3KQ3LQ1Qf0!s1%f6Q10g00hAg00hg!wx'O2Q36eS3NO1S3OQ3Gf:Q!s3%PQ39g00>VS3Qg0113S3RO1g006RS3SQ!s3%1IKS3TQ11!s3$2=S3U!s3'5IS3Vg013?S3W!s;'3jS3Xg014IS3YQ3Yg014iS3Zg015mS3[Q11g016XS3\!|\$JO2g017;S3]Q!s9&PO2S3^O4g018ES3_O7g019GQ!t3&Q3ZO2S3`g019if0f2!um%?PS3ag00EmS3bO2Q19Q3ag01:[f0f!u|$bO3dg01;G!t4$tf1O3O4S3ci244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w9$i277__arith!s<$7i287__sat68!s7$8i29!s7&5!s7$9i2:2H!y%%:i2;1H!s1$;f1f0O2n200100001012!s/$00i2<1a!sb$<i2=!ss&4!s7$=!sy'>!s=&6!s7$>i2?!s7&7!s7$?!tZ'@6cstr11!s6$@i2A!s6%0!s6$Ai2B5cstr9!s5$Bi2C!s5$!u@%Ci2D!s5$!sy%Di2E!s5$!tA%Ei2F!s5$!u\%Fi2G!s5$!tv%Gi2H!s5$3!s5$Hi2I!s5$2!s5$Ii2J!s5$!te%Ji2K!s5$!td%Ki2L4cstr!s4$Li2M5Hres!sC%Mi2N6HresS!s6%Ni2O5HfkE!s5%OQ1>Q1TQ1\Q!#TB%zQ1wQ2bQ2]Q!#<112dQ2eQ2fQ2gQ!#;8,2iQ2jQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ2sQ2tQ2uQ2vQ2wQ2zQ!#8342|Q34Q3:Q3>Q3?Q3BQ3CQ3EQ3HQ3IQ!~S-!~-0?Q1S!#^uK3!#]],4!s/-4!#8o-dO1S3eO1!s$IS3fO2S3g!#3]&Q3OQ3GQ3PQ39Q3Q!~u$Q!~}&Q!~x&Q!~s&Q3V!}\,XQ!~_$Q3ZQ!~U'K4Q11Q3^!~H'8O2O3Q!~X+3fO2O4Q3_O7Q3`Q3c!x:$!y`%!yu%6Q3gf!xQ%!zL%!za%9!|d%!|_C!sR$<!s+$!|O&!s+$>!s+$?!sv-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OQ1TeQ!#aF'Q1XQ1Yg04M[!#?2&AFf2!u9$5g02[WS3hQ2xQ2xQ1ZQ1[f2g02\8!#?o$f0O3S3ig02\U!s8/jO4i2P1r!v-$Pg04O>S3kO3g04P^Q!sw23Q3iQ3jO4!sT%S3lQ3kO3Q2xg01j4S3mQ2xf0!s;$S3n!s_,5!s_1f!#c:'i2Q1xpB112QS3oO2g04Q7!tE34!sd1!tB'Q!t0/6!t0;!t'%!#hJ$R5lemm!#?V$Rg04Q!t6$!u<&f0O2Q3of0g00;9S3p!#IW&!#d\$S3qg04B=S3rQ19!s^$!sH+2!|{:4!}%1!sA+@O1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3y!||7z!t9'!#kr$3{O4Q3qO3Q!w?$Q3qg00:9S3|!tmC!tg'!t59}!#Dp&4Q16O1S3~!s>$40O4S41Q!t,E3!s+-!s/$!uT$42O1S43!t4&44!tE245Q12Q!v'$46O4S47!t83!sH%13Q1KO1S48O1O4S49!t_I3!te61BO1S4:O1S4;O1S4<!tW%=O1S4>O!v634?!v6-3Q3dO1S4@O1S4!#kM$4S4B!tZF4Q!uq3!sL$!so$CO4S4DQ!x/K!s2148O1S4EO1S4FO1S4GO1S4H!u1%I!t@6!us$JO4S4K!vaH!sk87O1S4LO4S4M!u,I!sq%HO1S4NO1S4O!s{65!vl%P!teI!sh3!t]%Q!vdK!tU%R!tU5!xJ%SO4S4T!tXIR!tX8U!v7L!sl%GO!wy$V!ss1!v9&4Q!}D'WO4S4X!u\LVO1S4Y!to3!uT$Z!uTI!sc4!~n$[!}\4!|5%G!x2%\!}TO!s%'4;!t91!tC-12Q1I!t%%]!t%L!u6%3!sw<F!sw%^!tzT42!sz7!s|&E!s|%_!s|I!s/4!#5`$`!t/9O!sm13wO1S4a!sB&4S4b!#3JK!#:E,!t;%S4c!t>E!sN$d!s@%S4eO4S4f!wUR!t4C!sO$30O1S4gO1S4h!t<'iO4S4j!|cO!tQ13tO1S4k!ss%lO1S4mO1S4n!t\6!uP%o!x0L3Q!sm8!uK/3sO1S4pO1S4q!sE$4S4r!y9Q4mO!u2$s!t77!t%%tO4S4u!wXK!sp6!w+%v!w+R3Q4l!sq3!sw'!vi$w!swT1MO1S4xO1S4!#@;5Q!#;y$z!}pN!sm812Q!wU$4S4{!|IL!ug%!ti$|!sz78O4S4}!uhL3Q4|O1S4~!tl713Q4@!s5$4S50!tqK!sr64WO4S51!|MW4EO1S52O1S53O1S54O1S55!t|:!#PT$S56O4S57!u#K!su6!u#%8!veN!tg%9!sp5tO4S5:!tZL!sh512Q4h!wJ%;!v`O3Q!vP%<O1S5=!tg5!vC$>!{'K!sh6!w,%?!#4WM!tZ%@!sp412Q4A!uY%A!t_L!sm9k!sm%B!|_O!tj%!yz$CO1S5D!t$3!#6M'4gO!yw$EO4S5F!y5ODO1S5G!s}43{O4S5H!y5L!sh5!tZ%I!y0R!u^$JO1S5K!tb:L!tbL!sh512Q4dO1S5MO4S5N!vFO!tb$!$:23!#C~$5P!tbL!sh518O4S5Q!tZN!#7a%FO1S5RO1S5S!s{3!y-&H!z2%T!t&Q!#Aq'!sw5D!sw%!#I;O4Q!ts%VO1S5W!s}84Q!#q9%5XO4S5Y!|yL!su5!sh%Z!|tL3Q5!#Jz3!td&!zI$[O4S5\!#3QK4Q!wS8!sm%!#HrO4Q3xO1S5^!su7!z}$_!#57N^O1S5!#Gf3!|a&a!w7L!sh5!~E%b!y$Q14Q!#V^$O1S5cO1S5d!s}212!#;{$4S5e!tlH!sh4!#;q$!#HWK5!#HQ3Q4JO4S5g!ybL4Q4=O!uI$hO!uD50!uD%i!uDI!sh61!#hh'5jO4S5k!w:K!#Z]4Q!sh%l!sh3!#_;$4:O1S5mO4S5n!sH4!#^N$L!uC%!#J'3!#]+'4p!t8$4S5p!|KN14Q1NO1S5qO1S5r!u,43DO4S5s!xBL!sh5!uM%t!~~Oq!sk3!tW+!#Jr'q!svN!$LG6!}>$Q3QQ2xO1O3S5vO3S5wO3S5xO3S5yO3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61O3S62O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6PO3S6QO3S6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6XO3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3S6`O3S6aO3S6bO3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3O3Q!#h{'41!#gP0Q6j!sE07!sE3i!sE09!sE3h!sE0B!sE3g!sE0D!sE3f!sE0K!sE3e!sE0M!sE3d!sE0P!sE3c!sE0Q!sE3b!sE0T!sE3a!sE0U!sE3`!sE0X!sE3_!sE0Z!sE3^!sE0[!sE3]!sE0\!sE3\!sE0]!sE3[!sE0^!sE3Z!sE0_!sE3Y!sE0b!sE3X!sE0f!sE3W!sE0j!sE3V!sE0o!sE3U!sE0r!sE3T!sE0u!sE3S!sE0v!sE3R!sE0w!sE3Q!sE0z!sE3P!sE0{!sE3O!sE0}!sE3N!sE/50!sE3M!sE0!}X4L!sE0!}X4K!sE08!sE3J!sE0:!sE3I!sE0;!sE3H!sE0>!sE3G!sE0?!sE3F!sE0A!sE3E!sE0!#3C3D!sE0F!sE3C!sE0H!sE3B!sE0I!sE3A!sE0L!sE3@!sE0N!sE3?!sE0!#4%3>!sE0!#4%3=!sE0!#4%3<!sE0!#4%3;!sE0Y!sE3:!sE0!#4%39!sE0!#3b38!sE0!#3b37!sE0!#3C36!sE0a!sE35!sE0!#3b34!sE0e!sE3!#:f/5!#4%32!sE0g!sE31!sE0i!sE30!sE0k!sE25~!sE0l!sE3}!sE0n!sE3|!sE0!#5M25{!sE0p!sE3z!sE0s!sE3y!sE0t!sE3x!sE0!#6325wO3g03RU!sG&3q!sG3vO3Q10!s4%O2O3!s$~!s$P!tq,3kO3eO!$8,$;!s+%i2S5Hart!$;A$Si2T2m!s2%Ti2U3Σ!s3%UO4O4Q!$mu%Q1=Q18O3eQ1;f0O6i2V1!$1,$Vo").
Qed.

Lemma grK_emsg_ro : ro_bytes bsegs GRB_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GRB_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_slack : ro_bytes bsegs (GRB_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GRB_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GRB_EMSG msg_unexpected_eof.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#$yFp%1p%2p%3p%4p'2g002HS10g002kS11g003IS12Q!s%1g003nS13O1O1O1S14!s,%5O1S16O1S17O1g004SQ10Q11Q!sG'8O1pB1000g02oag00IUS19f0O2g01<@g01hWQ19f1g04L6g00K2g01jKg0000S1:g04HeS1;g00:9S1<Q1:g00CGS1=g00>VS1>Q1:O1O3O3O1S1?O4S1@g02[WQ1:!sT%G`S1Ag00e7S1BQ1=f0O2Q1Bf0g00=SS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg04RJ!u$$Q!s_,!vL6>1S1G!s4$GQ!s/,!v4$!s$=S1HQ1?!tg$RmS1Ig00STS1Jg00SnS1Kg00M0S1Lg00:YS1M!uV%0NS1NO2g00TEp,2RTp,2ΣO2O2S1Op,5fk_ofg00UfS1PO1O2S1Qg00WIS1R!s]$QWS1Sg00=6S1Tg00LPS1UQ1OO1S1VQ1U!sj'Q!se$1S1WO2S1XQ1UQ1R!sw%Yg00XkS1ZQ1N!w?$J!sD$Sg00YPS1[Q1QQ1Xg00Z2S1\!sK$N!sQ'!wm&ZXS1]!s\$!s%%Tg00[8S1^Q1OQ1Vg00[[S1_!sV$VO2!tc0Q1WQ!sA&!tj$`OBQ1R!to'!sA'!t}'O<p,4HfkEO4S1aQ1YQ1IQ1AQ1Jp,7skip_fk!uj12S1bQ1SQ1=!sH'crO2S1cO2!s_$S!vD$!sb'!t^$O2S1dQ1cO2S1eg00\5S1fQ1bQ1cQ!s?$Q!vK4Q1[!sk,!sx4!u:&!s;/!u|7`O<g00\^S1g!t3$cQ1_p-0!tX$g00?6S1h!s6%Q1cO3eO3O6p,5HresSO4S1iQ1e!v--!yT+]DS1jO1!v64k!sP4^gS1l!sP6m!sP4`JS1n!sP6o!vs'=p,5cr!sA$j!sA%p!sA6l!sA%q!sA6n!sA%r!sA'TQ1T!x1,!t+2!sx2!s5,!te&s!slCn!slGt!u}%Q1KQ1K!sl'lvp,5lv!u`/u!s8,!uW&!sJ-!sr&w!so@!us&x!so4y!so4zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23!{W0!w}'j!~u$24!{]%25!sI6l!sI%6!sI&7!sI6n!sI%8!sI&9!sI$!x^%!xI%!x4%!wL%t!wR/!{}-lvO1!s|%!vl-1S2:O2S2;!s@0!ta&<O2S2=!s@0!#5=$2>O2S2?!t4H!u2&@O2S2AQ!sz%BQ!sh%CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LQ1fQ1kQ23Q25Q2K!#3+9!w@-Q24!~{&24!~o:!sz$mQ22Q27Q2J!szBlO1Q26!sz'6!sz?oQ21Q29Q2I!szBnO1Q28!sz'8!sz?pQ20!s+$HQ1g!xo$p!#4q&pO2Q!#4l%pQ1pO3eO3!sZ$qQ1~Q1qQ2G!sZ$q!s%$!sZ%q!sZ,qQ1q!sZ,rQ1}Q1rQ2F!sZ$r!s%$!sZ%r!sZ,rQ1r!sZ,sQ1|Q1sQ2Eg00amS2MQ1sO1!sB$tQ1{Q1tQ2DQ2MQ1t!s=&wQ1zQ2?Q2C!vA8Q1vQ2=Q!#;Z6Q!#;U0Q1^Q1uQ2;!sSJ!zj,!zw4!#9A1lv!~c$2N!|D0Q2:!wv':O2OB!|G0Q2<!sC'!{R$O!sF/PO1Q2>!sF'!{j$PO<!uu:yQ2B!uuLxQ2A!uud!u^/!zV$@!ty'@!u^8!uS82PO<O6!s$3p,4HresO4S2QQ2Lg00bKS2R!#=_0SQ1=!#=_3S2SQ2R!#413T!sU&!vd%U!sI%!#;s,1S2V!sx'WO2S2WQ2R!#A'%!t6&!#C&&2X!sA$OO1S2Y!sD'VO2S2Z!tH0!#6/%[!tH':O2S2\!tH0!sI&]!sI'4O2S2^!sl0!#5g%_!sI'@O2S2`!sI0!#6~%a!sI'!y_$b!t70!sl&c!sI'8O2S2d!sI0!sl&e!sI'6O2S2f!ua$LQ1M!y5%O2g00c0!#GD12gO1S2h!vH,2g!vH%iQ!wz,!|@%!wz2!|@'jg00dOS2k!#J'&3!t\%l!s6$G!s%1!sB&mO1S2nO1S2o!s7%pO2S2qQ1B!u6$lO2S2r!uD'pO2!s?%g00eSS2sQ2l!s<$S2tO2!#Mq$S2u!s/'v!s^'!sl$wg00f0S2xg00fLS2y!sc%f1O3pB0000i212HapB0121S2zQ2wQ2x!si'!t-+pB1!sF${g00g0p,4addrg00;Yp,3ptrp,2DSp,2ISp,2g0O4O1S2|!ux$!s1$}O2S2~!s}'|O2!s1'}!s1'g00gaQ2|!s9$!tE-000S30Q2kQ!vp%2oO1S31O2S32Q!vC+31!vC'Q!v>%!sH%3!v>+34!s/'5!uY&!v%%31!v%,!u{&36!u{0!sk,!u{&37p,5HBf63!#EC,2BfO2S38Q1B!s3$!vZ$S39O2S3:Q1AQ38Q39!y['HO2S3;f0!s<%f6Q1_g00hAg00hg!x''O2Q2reS3<O1S3=Q34f:Q!s3%>Q2uQ1>g0113S3?O1g006RS3@Q!s3%1IKS3AQ1:!s3$2=S3B!s3'5IS3Cg013?S3D!s;'3jS3Eg014IS3FQ3Fg014iS3Gg015mS3HQ1:g016XS3I!|Z$=O2S3Jg017;S3KQ!s<&!uK$LO4g018ES3MO7g019GQ!t6&Q3GO2S3Ng019if0f2!uk%?PS3Og00EmS3PO2S3QQ1hQ3Og01:[f0f2O2Q3PO3dg01;G!tM%f1O3O4S3Ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q3;f0i257__arith!s<$5i267__sat68!s7$6i27!s7&5!s7$7i282H!y5%8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:1a!sb$:i2;!ss&4!s7$;!sy'<!s=&6!s7$<i2=!s7&7!s7$=!tZ'>6cstr11!s6$>i2?!s6%0!s6$?i2@5cstr9!s5$@i2A!s5$!u@%Ai2B!s5$!sy%Bi2C!s5$!tA%Ci2D!s5$!u\%Di2E!s5$!tv%Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$!te%Hi2I!s5$!td%Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L6HresS!s6%Li2M5HfkE!s5%Mg034D!|7$TQ1HQ1Ug01GCS3SQ!s%dg01GbO1!s$OS3TO1S3UO2S3V!#3b%1CQ16O1S3WO2S3X!#4p%!t|%!#8A-!#8Z&!sp'YO2S3ZQ3XO2S3[Q1Z!#@F&SQ1:f0i2N1x!yp$N!s9%Q1:Q2MQ1S!z#%O1i2O1y!sH$O!sN&3VQ3ZQ1\!#A;,!s%+T!s|$!sw'!s19T!sS'_!~B$34o!s7%g035RQ1T!tH&4O2i2P1m!s]$Pi2Q1n!s1$Q!uj$H!#D|&HO2Q3UQ3Yg0366!#Bz0!#Bt$!tT9N!#Ee'f0O1O2!uS'TQ3Y!sA&3YO2O<OBQ3XQ3X!s;'XO2O<Q!#Z^%iQ1eQ2QQ2LQ!#BM12SQ2TQ2UQ2VQ!#AT,2XQ2YQ2ZQ2[Q2\Q2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2hQ!#>R42jQ2qQ2vQ2zQ2{Q2~Q!#:I'3WO!#:>-W!#:>'3X!#:3+\!s/%!#:00W!#:02!#:,0X!#:,0Q32Q35Q36Q!#:6,!#9i-3[!#9^&Q!#9<$9Q3<O1Q3\f=!s0%2uQ1>Q3?O1Q!#99%Q!#94%Q!#9/%Q3C!#7m+EQ3F!s%$GQ!#8i&K4!wU$L!#8Y%!ws$3Q3Kg03ND!s8$!s>$2lO2Q17O3O4Q3MO7Q3NQ3R!~U$!#3]$!#3r$4!u&$!s1$5i2R!#5m$7!s7%!sT%!#5s$7!#78$!#7371!#73+!sR$:!s+$!#6{%!s+$<!sp-6i2S!#6|%!#6G$S!t;->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$MO4!#5?-Q1LQ18Q1?O2O1O2!xY$eg04SjQ19Q1?Q1HQ!#;e+4UQ!s=$HQ1?O3!#;j$O4O8Q1@eg04W2S3]!|c$E!#4D&!#hN$2Q2mO1S3^!#4C$_!s,%`Q1<!sT$C!#i#,!sZ+!#F5$3aO1S3bO1S3cO1S3d!s<%e!sa-!t4-!sT%fO1S3gO1S3h!sT%i!t71!s%$2n!#5{+j!sF6!tz%!sF%k!sF&!so0!tz'3f!sO,l!so0!u^'m!se72Q!tl'n!s<-5O1S3o!sV3!ue+!sR+!sJ+!tX%!v5'p!vp33g!ti'q!s`3!s8+!vb,2Q3!#:I'S3r!v433c!sA's!tp-!#oo&S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3S3~O3S40O3S41O3S42O3S43O3S44O3S45O3S46O3S47O3S48O3!#6u~!#6uV!#5^B1A!#7#&`!#72$3`Q!#rD$S49!#5y0Q!#H0&!#5k?g01IiS4:!#5p8!#6/=Q3Jg01JMS4;!#6/&`O2S4<!#5m'!sc?4<Q!s^+1DO2S4=!s^&!#6O=49!#6O&!s+$!#D/$!#6>>0!#6>P!s+$!#6#}Q!#4z'3eQ48!z:~!z:~1=Q3e!z:&e!z:+>!z:WQ!z5Y!yP,3eO2S4?!z0I?Q4;Q!y}H>!y}~!y}~!y}'S4@!z$-iQ47!z$~!z$~1=Q3i!z$&i!z$+A!z$~!z$>iO2S4B!z$IB!z$LA!z$~!z$~!z$,C!z$-jQ46!z$~!z$~1=Q3j!z$&j!z$+D!z$~!z$>jO2S4E!z$IE!z$LD!#<%~!#<%~!#<%3kQ45!y}~!y}~1=Q3k!y}&k!y}+F!y}~!y}>kO2S4G!y}IG!y}LF!y}~!y}~!y}6iQ44Q!#56/lQ4!#JN~!#JN~=Q3l!z7&l!z7+H!z7~!z7>lO2S4I!z7II!z7LH!z7~!z7~!z76mQ42!y}~!y}~1=Q3m!y}&m!y}+J!y}~!y}>mO2S4K!y}IK!y}LJ!#56~!#56~!#5661!#560nQ40!z7~!z7~1=Q3n!z7&n!z7+L!z7~!z7>nO2S4M!z7IM!z7LL!#JH~!#JH~!#JH&N!z$-oQ3~!z$~!z$~1=Q3o!z$&o!z$+O!z$~!z$>oO2S4P!z$IP!z$LO!z$~!z$~!z$,Q!#5</3}!#5<0eQ3|Q!#Xp/nQ3{Q!z^3zQ!sn0pQ3y!zp~!zp~1=Q3!$6;%3p!zp+R!zp~!zp>pO2S4S!zpIS!zpLR!#='~!#='~!#='3qQ3x!y}~!y}~1=Q3q!y}&q!y}+T!y}~!y}>qO2S4U!y}IU!y}LT!#5o~!#5o~!#5o&V!#590w!#590qQ3vQ!sJ0rQ3u!zL~!zL~1=Q3r!zL&r!zL+W!zL~!zL>rO2S4X!zLIX!zLLW!#5K~!#5K~!#5K3sQ3t!y}~!y}~1=Q3s!y}&s!y}+Y!y}~!y}>sO2S4Z!y}IZ!y}LY!#RO~!#RO~!#RO5!$,0%Q4Cg04W!$?C$EO2!$Wd4!s$=Q1FeO4i2T3Hmi!uw$T!s+$Po").
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") from gz_read's frame ([ra'] its return address), out
    empty, by its contract: the handle after it ([PDecomp.pd_ge g 0 e' mg]: an error set, the rest as it was), the
    invariant with gz_error's budget spent, the memory above the frame's sp as it was. *)
Lemma grK_err : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (ra' : Z)
    (t0 t1 t2 y0 y1 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (K : G -> St -> config -> Prop),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> grBA m g acc -> mat_stable PM' -> fdfs_only PM' -> frm0 fc ->
  x_have (g_x g) = 0 -> g_eof g = 1 -> g_how g = GZIP ->
  0 <= ra' < 2 ^ 64 -> ra' mod 2 = 0 ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st (wz ra') (wz (usp + -240)) gp tp t0 t1 t2 y0 y1 (wz A) (wz (-5)) (wz GRB_EMSG) a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRB_ERR m)) cf ->
  (forall (e' : Z) (mg : option (ptr * list Z)) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word)
          (fc2 : bv 32) (cf2 : config) (v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     (e' = Z_BUF_ERROR \/ e' = Z_MEM_ERROR) ->
     grI (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g 0 e' mg) ->
     grBA m2 (PDecomp.pd_ge g 0 e' mg) acc ->
     (forall yq : word, usp + -240 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk bsegs m2 lo (usp + -240) -> mem_inv bsegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -240)) gp tp v0 v1 v2 y0 y1 e0 e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8 y9
                    y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom bsegs))) cf2 ->
     K (PDecomp.pd_ge g 0 e' mg) st2 cf2) ->
  implMA (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m acc ra' t0 t1 t2 y0 y1 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6
         F fc cf K Hbc Hbl Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg Hra Hra2 HA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA' & HA63).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0).
  { destruct Ehow as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehg in E. unfold GZIP, LOOK in E. clear - E. lia. }
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R1. rewrite Forall_forall in R1.
    pose proof (R1 _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R2.
    cbn [fst snd] in R2. unfold zlen in R2. clear - R2. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz) as Hib. clear - Hib. lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GRB_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  assert (Hhead : rw_cells bsegs m A
                    (head_cells addr g nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1)).
  { unfold head_cells. apply PGzlookB.glk_hd_toA; [exact Hm| exact L16|].
    rewrite Hm. unfold RLook.glk_hd. unfold gunA_hd in GH. exact GH. }
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl1 (conj Hcf LB1))))).
    - cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (grK_emsg_cstr m MI)|]. split; [exact grK_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GRB_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GRB_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact grK_elit|].
      intros _. exists (gz_bytes [0]). split; [exact grK_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite grK_sp'. pose proof Hstk as (_ & _ & Hs4 & _). lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite (ret_pc_even ra' Hra Hra2) in HC'.
  destruct Herr' as (h & e' & mg & -> & He' & Hh').
  change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
  assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
  (* what gz_error kept *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
    by (left; reflexivity).
  assert (KPe : keeps bsegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
    reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr bsegs m2 outp (gz_bytes (b_data (g_out g)))).
  { specialize (Hou (conj Hs (or_introl Hm))).
    apply (GzCall.u8arr_agree bsegs m m2 _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells bsegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply PGzavailB.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -240)) tp lo).
  { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                     + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
      by (rewrite <- (Permutation_length P2); exact Hbd2).
    exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
             (conj Hcl2 (conj Hcf2 LB2))))). }
  assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                    (PDecomp.pd_ge g h e' mg)).
  { refine (PGzdecompB.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
              inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj
              Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
    - rewrite <- Hfile. exact GH2.
    - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
  assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [| split; [exact HA'| exact HA63]].
    apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
    destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  subst h.
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g (PDecomp.pd_ge g 0 e' mg) acc Hinv
              (Lmono _ _ _ _ _ _ _ [] ERRNO_IV Hfr2 (Z.le_refl _) (fun _ _ => I))
              ltac:(change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0; symmetry; exact Eh0) HBA)
    as (Hfr02 & Hclb & HBA2).
  assert (Hinv2 : grI (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g 0 e' mg)).
  { refine (conj Henv3 (conj Hfr02 (conj Hgf2 (conj Her2 (conj Hm (conj Hrok2 (conj Hclb
              (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK
               (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2))). }
  assert (KAB : forall yq : word, usp + -240 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -240)) [] yq Hfr2); [rewrite grK_sp'; lia| exact I]. }
  exact (HK e' mg st2 m2 Σ2 FF2 fcc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2
           (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(** gz_decomp(state) from gz_read's frame ([ra'] its return address) on a gzip handle with out empty, next_out the
    caller's buffer at [bp]: by its contract ([GzReadContractsB.gz_decomp_stmtA], [user = true]); on the empty file
    nothing is produced; the invariant with gz_decomp's budget spent, the memory above the frame's sp as it was. *)
Lemma grK_dcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (ga : G) (st : St)
    (m : mem) (acc : list Z) (bp ra' : Z)
    (t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * list Z * Z -> St -> config -> Prop),
  crs + cr_of FGz_decomp <= cr_of FGz_read -> (lvs + lv_of FGz_decomp <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m ga -> grBA m ga acc -> mat_stable PM' -> fdfs_only PM' -> frm0 fc ->
  g_how ga = GZIP -> x_have (g_x ga) = 0 -> s_aout (g_strm ga) < 2 ^ 31 -> 0 <= bp < 2 ^ 63 ->
  rw_cells bsegs m (A + GZ_OFF_STRM + 24) [C8 (wz bp); C4 (wz (s_aout (g_strm ga)))] ->
  0 <= ra' < 2 ^ 64 -> ra' mod 2 = 0 ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st (wz ra') (wz (usp + -240)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRB_DECOMP m)) cf ->
  (forall (g1 : G) (r1 : Z) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word) (fc2 : bv 32) (cf2 : config)
          (v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m2 g1 -> grBA m2 g1 acc ->
     (r1 = 0 \/ r1 = -1) -> same_pos ga g1 -> (r1 = 0 -> g_eof g1 = 1) ->
     (forall yq : word, usp + -240 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk bsegs m2 lo (usp + -240) -> mem_inv bsegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -240)) gp tp v0 v1 v2 y0 y1 (wz r1) e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8
                    y9 y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom bsegs))) cf2 ->
     Q (g1, [], r1) st2 cf2) ->
  implMA (gz_decomp gops gfuel ga true) st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' ga st m acc bp ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
         t3 t4 t5 t6 F fc cf Q Hbc Hbl Hinv HBA HM' HFD Hfc Ehg Eh0 Hao Hbp Hcz Hra Hra2 HA HQ.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof Hstk as (_ & _ & _ & Hs5).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (DECOMPA ga A bp true Ehg Eh0 Hao Hbp) as DC.
  unfold gz_contract_A, call_contract_A in DC. rewrite Hpcd in DC.
  eapply implMA_mono.
  { eapply DC.
    - exact Henv.
    - cbv beta. split; [| split; [exact Hcz| exact (grK_eca _ _ _ _ _ _ Henv0)]].
      split; [split; [exact Hgf| reflexivity]|]. split; [exact Hm|].
      split; [exact Her| exact Hrok].
    - constructor.
    - rewrite grK_sp'. lia.
    - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite grK_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA. }
  intros [[gb accd] rb] st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (((Ee0 & Hr & Hmb & Hgfb & Herb & Hrokb) & Hposb & Hlrb) & Heofb & Hacc & _).
  cbn [fst snd] in Ee0, Hr, Hmb, Hgfb, Herb, Hrokb, Hposb, Hlrb, Heofb, Hacc, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite (ret_pc_even ra' Hra Hra2) in HC'.
  rewrite gzw_wz in Ee0. subst e0. subst accd.
  pose proof Hposb as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 ga gb acc Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hinv2 : grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m2 gb).
  { refine (conj Henv2 (conj Hfr02 (conj Hgfb (conj Herb (conj Hmb (conj Hrokb (conj Hclb
              (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2). }
  assert (KAB : forall yq : word, usp + -240 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -240)) ERRNO_IV yq Hfr2);
      [rewrite grK_sp'; lia| apply grK_out_errno; pose proof grK_facts as (_ & LO2 & _); lia]. }
  exact (HQ gb rb st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hposb Heofb KAB Hfc2
           STK2 MI2 (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the return says of the caller's buffer, after writes [W] apart from it. *)
Lemma grK_ba_out : forall (m m' : mem) (g : G) (acc : list Z) (W : list (Z * Z)),
  grBA m g acc -> zlen acc <= len0 -> munch W m m' -> wmono bsegs m m' -> (hb = true -> disjoint_from W Bf len0) ->
  if hb then bytes_at bsegs m' Bf (gz_bytes acc) /\ GzReadContracts.rd_arr bsegs m' Bf len0 else acc = [].
Proof.
  intros m m' g acc W HBA Hzl MU WM Hd. unfold grBA in HBA.
  destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    assert (Hall : u8arr bsegs m Bf (gz_bytes acc ++ rest))
      by (apply ggA_u8arr_app; [exact Hba| rewrite ggA_len_gz_bytes; exact Hu]).
    assert (Hlen : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
      by (rewrite length_app, Nat2Z.inj_add, ggA_len_gz_bytes; lia).
    assert (Hall' : u8arr bsegs m' Bf (gz_bytes acc ++ rest)).
    { eapply u8arr_transport; [exact Hall| exact MU| exact WM|]. rewrite Hlen. exact (Hd Hb). }
    split.
    + destruct Hall' as [Hb' _]. apply bytes_at_app in Hb'. exact (proj1 Hb').
    + exists (gz_bytes acc ++ rest). split; [exact Hlen| exact Hall'].
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. exact (proj2 HBA).
Qed.

(** After writes inside gz_read's frame: what [grBA] says (the caller's buffer is not in the frame). *)
Lemma grK_ba_frame : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (acc : list Z),
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp -> munch [(usp - 240, usp)] m m' -> grBA m g acc ->
  grBA m' g acc.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#'C<p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000NS11g000mp,2RTO1p,2Stg002HS12g002kS13g003IS14Q!s%1g003nS15O1O1S16O1S17O1S18O1!s9%9O1S1:g004SQ12Q13Q17!s@%;O1pB1!tU$<Q1<g0055p,3ptrp,2DSp,2ISO3S1=g006RS1>Q10O1g0072S1?f7f6f5f4f3f1O6g02lXS1@g00IUS1Af4g00=6S1Bg01>GS1CQ19p,2spO2S1Dg01UW!u=2>1S1EQ!s%&!uF&FO1S1GO1S1H!uF'IO1S1JO2S1KQ1DO4g008]g00:9S1Lg00:YS1MQ10Q10O2S1Ng00;9S1O!s9%g00MPS1PQ1Dg00=SS1QQ!sy%RO2S1S!sy'>VS1TQ1NO1O3S1Uf5f4O3g00CeS1Vf6f4f3!s6$EQp,2hbg00EmS1WO2g00FMS1Xg00?6S1Yg00?PS1Z!sM$Q1WO3S1[g00FmS1\Q1[O1S1]O2Q1XQ1[Q1]Q1Zp-0!s{'GFS1^Q1>Q1;O1S1_Q1_g00G`S1`g00H;S1aQ1Af9p,2Bfg00K2S1bf7O1O4Q1`Q1Y!ui%LPS1cg00M0S1dQ1;f0O2O1S1eQ1Pp,4len!v7$mS1fQ10f7O2S1gO2O3Q!t-&Q1B!t1$Q1gO2f0O4O2O2i204restpB0120O2!t@/@PS1hg00AmS1i!yk3f7O4!y_$CGS1jO3!s\$!yt%f6Q1T!s0$O3O2i212hbn0112100020100f0Q1[g020CQ!u{$QWS1kQ1QQ!|%4!s%XE!s%:!sA>!s%+!zg$lO1S1m!zl%!s$qS1np,2loO2S1o!w3$k!s6$Q1SO2S1p!s9%Q1BQ1D!v/$8O1S1qO2g0224O2S1r!wi/gaS1s!sQ$qO2S1tQ1jO3S1u!sm'Pg023VS1vp,2RTp,2ΣO2S1wg0254O2!tY+x!tF+!s9$g026UO2!tc&yg00e7S1z!sE$4addrg00;Y!y%3p,2g0O4O1S1{!x;1l!uw+2g00eSS1|!sG'!#3'%}!s6$!ws25!vX1~O2S20O2S21O2S22O2S23O2S!v6$25O2S26!{$&oQ26!}<-Q1^Q!}/$!sC$!{u$<!{r&bf:!|x0Q!|_/Q!|Z%:O2S27O2O3S28!sf'!|]+27O2S29!|`'!|X'S2:!s{-hQ!|Q6:O4O1Q!|L39!|L/S2;!|I5!uT%`Q1pQ25!u]A@!u]+>!u]D>O2S2<!#39,@!uZ,<!#39+!#313!uT:>!uT8=!uT/!uQ5!uH%`Q1rQ24!uQAD!uQ+B!uQDBO2S2=!uQ-D!uQ,=!uQUB!uQ8A!uQA!uH%`Q1uQ23!uQAH!uQ+F!uQDFO2S2>!uQ-H!uQ,>!uQUF!uQ8E!uQA!uH%`Q1xQ22!uQAL!uQ+J!uQDJO2S2?!uQ-L!uQ,?!uQUJ!uQ8I!uQA!uH%`Q1yQ21!uQAP!uQ+N!uQDNO2S2@!uQ-P!uQ,@!uQUN!uQ8M!uQAyQ21p,5Hlawsg0285Q1Ap,2St!t,+Cl!#8>%p,3envp,5framep,6clientO8Q1`g029W!sa83envO5S2A!sL%;<!sL@B!sL%<]!tR@O5S2!#>t$2>D!ss:4S2D!sI%?f!uJKO7S2E!s[%AM!s[CO6S2F!sS%Bo!uK@G!sL%DP!sL<!tO+6S2H!sT%F9!sQ&!sK$!sE&3S2I!sE%Ga!sE9J!sE%IJ!sE9K!sE%K2!sE9L!sE%L[!vMB!xi'6S2Mg02NC!uPD!sZ,7S2!{_$OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2Z!}6AU!}6+S!}6D!t<$[!}6-U!}6,[!}6US!}68R!}6@2AQ2ZQ1`Q2BQ2Y!uQAY!uQ+W!uQD!vS$\!uQ-Y!uQ,\!uQUW!uQ8V!uQA!uH%`Q2CQ2X!uQA]!uQ+[!uQD[O2S2]!uQ-]!uQ,]!uQU[!uQ8Z!uQA!uH%`Q2DQ2W!uQAa!uQ+_!uQD_O2S2^!uQ-a!uQ,^!uQU_!uQ8^!uQA!uH%`Q2EQ2V!uQAe!uQ+c!uQDcO2S2_!uQ-e!uQ,_!uQUc!uQ8b!uQA!uH%`Q2FQ2U!uQAi!uQ+g!uQDgO2S2`!uQ-i!uQ,`!uQUg!uQ8f!uQA!uH%`Q2GQ2T!uQAm!uQ+k!uQDkO2S2a!uQ-m!uQ,a!uQUk!uQ8j!uQA!uH%`Q2HQ2S!uQAq!uQ+o!uQDoO2S2b!uQ-q!uQ,b!uQUo!uQ8n!uQA!uH%`Q2IQ2R!uQAu!uQ+s!uQDsO2S2c!uQ-u!uQ,c!uQUs!uQ8r!uQA!uH%`Q2JQ2Q!uQAy!uQ+w!uQDwO2S2d!uQ-y!uQ,d!uQUw!uQ8v!uQA!uH%`Q2KQ2P!uQA}!uQ+{!uQD{O2S2e!uQ-}!uQ,e!uQU{!uQ8z!uQA!uH%`Q2LQ2O!uQ@p+0!tl'1bp+01@!uWC!sK%2S2f!uZ,!sl$!u],f!u]T!s{%!u`7~!u`A!uW%`Q2MQ2N!u`DF!u`/D!u`GDO2S2g!u`1F!u`,g!u`XD!u`7p+01C!ucAMQ2Np,6Hc!#OL%Om!#H{J6!#J/$QR!#JN4!sK,4S2h!sN%S<!sNBig02Te!tL;!sO'5S2jO2S2k!w_DK!w_/I!w_GIO2S2l!w_1K!w_,l!w_XI!w_;H!w_AhQ2k!zD$iQ2j!ucDO!uc/M!ucGMO2S2m!uc1O!uc,m!ucXM!uc;L!ucAiQ2jp,5HenvEg02VOS2n!#PvA7cl_livep,9cl_!ye$s!#i<+p,1cp,2sEp,2mEg02X2S2o!u%4,7dblocksp,7i!s0%g02YSS2pQ1=!#i#$2O6S2qp,2spp,2tp!#j3$@Q1`!tY'!t9/Q!sQ57S2!#k[':!s>$g01aLS2sQ19g02Z5O2O3S2t!|7%[WS2uQ1M!t{%Q10O2S2vQ2vg01j4S2wQ1NQ!#uB&!#k6'2\8!sW+f0O3O1g02\U!s:14S2xg00c0S2y!#l`/2zO3i222pn!x[$2Q2qO3!t]%]2S2{Q1N!w8/1cO1Q2z!sI$Q2{Q!#w3%1O2S2|!wW11cO1g00TES2}!tA1~O3g00STS30Q1dQ1NQ2zO2S31g00SnS32!s<%!tF3O2S33Q1dQ2vQ2qO2!s$/S34!|8DT!|8/R!|8GRO2S35!|81T!|8+35!|8XR!|8;Q!|8ArQ34p+01SQ1?p+01[p+01Zp+01Yp+01Xp+01Wp+01UO6!wd$!|V]!t#$,1c!t',Q!|QIQ!|L%+01VO2S36O6S37Q!{U$Q1KO2S38!|X4!#8_&!|Z'!tB$,2m!s0$X!|a$Q1Z!vG$NO1!xN&L!{q1!xF$!w]%!x3&O2S39O4g02]KS3:O3Q3:!vr-000S3;O7!{P%_1S3!#ba4!u^+!vT'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v;5!vl-1{Q36O!#c^%`PS3=!tD3Q36!z^-g02b6S3>!yf7V!u\$cSS3?!}p'e1S3@!uC:6rd_eofQ36!t^$!uy$Q1[!#<V'!xf'Z!#4{&!vq,5!$,#$!t2%fWS3A!yE-+01X!~u%!{<%2|O1S3BQ!~['+01ZO2Q2~!sK,0Q!#yu&!sC&1w!sC,_g02h2S3C!sH0!s5'!#3Q%3D!sW&!#zp%iPS3E!sH1Fp+01\O2Q!s?'!sp%!}a%!#4/+y!sC/S3GO2Q32Q3!}O$[O2O2g02k1S3H!vp'!y'$Q2zQ3GQ2qQ37O6!#4A0!s$,!#4HCY!#4H-W!#4HFWO2S3I!#4H0!#`\+3I!#4HWW!#4H:!#`bA!#3o_\!z/'!#4~$!#3oSXO2O6Q!#3^H\!#3^'[!#3^$!~a&Q!~\~!~\/\!tI$Q1{!u5,YO2S3J!~i$Q!~d7J!xz/!~_9YO4Q!~Z&Q!~UEJ!tW$!~U<]!~U?Q!~P-]!uB$!}f+!~H1]!~H?]!~H3Q!~C-]O2Q!~40Q!}x%_!}x1]!}x?]O2S3K!}x/^!sU$!}s7KQ2q!z2K3JO6!~D?!z39]!z3+\!z3~!z3=!wo$\!z30ZO2S3L!z3=L!z3EZ!z3PL!w]%!z3;^!z3K^!uB$!z3:^!z3?^!z3?^!z3:`!z31^!z3?^O2S3M!z3/_!z3<M!z3OL!z3=!#9OC]!#9O-[!#9OF[O2S3N!#9O0!#pZ+3N!#9OW[!#9O:!#p`?!|\8_!|\+^!|\~!|\=`!tS$!|\0]O2S3O!|\=O!|\E]!|\PO!zZ%!|\;a!|\Ka!zd%!|\9a!|\?a!|\?a!|\:c!|\1a!|\?aO2S3P!|\/b!|\<P!|\OO!|\?!y\~!y\1!w@$`!y\0^O2S3Q!y\=Q!y\E^!y\PQ!w-%!y\;b!y\Kb!uB$!y\:b!y\?b!y\?b!y\:d!y\1b!y\?bO2S3R!y\/c!y\<R!y\OQ!y\;!#78Ca!#78-_!#78F_O2S3S!#780!#~A+3S!#78W_!#78:!#~G@!|,~!|,/!z?%!|,0`O2!|&<!sK+aO2S3T!|7Ea!|7P!ya$d!|7<e!|7Ke!z?%!|79e!|7?e!|7?e!|7:g!|71e!|7?eO2S3U!|7/f!|7<U!|7OT!|7=!x9A!}q$V!x9Eb!x9PV!uc%!x9;f!x9Kf!y%%!x99f!x9?f!x9?f!x9:h!x91f!x9?fO2S3W!x9/g!x9<W!x9OV!x99!#5HCe!#5H-c!#5HFcO2S3X!#5H0!$28+3X!#5HWc!#5H:!$2>@!zb?dO2!z_Ee!z_O!t%+!}G$Y!xj%!zl;i!zlKi!xt%!zl9i!zl?i!zl?i!zl:k!zl1i!zl?iO2S3Z!zl/j!zl<Z!zlOY!zl;!wtAf!wtX!}&$[!uF%!wt;j!wtKj!xd%!wt9j!wt?j!wt?j!wt:l!wt1j!wt?jO2S3\!wt/k!wt<\!wtO[!wt7!#3`Ci!#3`-g!#3`FgO2S3]!#3`0!$<G+3]!#3`Wg!#3`:!$<M@!zE?h!zEX!|[$^!xC%!zE;m!zEKm!xM%!zE9m!zE?m!zE?m!zE:o!zE1m!zE?mO2S3_!zE/n!zE<_!zEO^!zE9!wJO!|1$`!tt%!wJ;n!wJKn!x:%!wJ9n!wJ?n!wJ?n!wJ9!{U$!wJ-n!wJ?nO2S3a!wJ/o!wJ<a!wJO`!wJ5!~gDm!~g/k!~gGkO2S3b!~g1!$E]+3b!~gXk!~g;!$Ec@!ysMlO2!w0%!yp:21!ypJ2!wx&!yp821!yp>!sC$!yp;!sC$!yp73!yp021!yp>21O2S3c!yp-22!yp<c!ypN!vd+mO2!yz7!vo82!voK2!|O%!vo92!vo?2!vo?2!vo:4!vo12!vo?2O2S3d!vo/3!vo<d!voWn!vo5!}iC!zh$!}i+o!}iGoO2S3e!}i021!}i,e!}iXo!}i;!$M{@!y@64!y@K5!wH%!y@95!y@?5!y@?5!y@:7!y@15!y@?5O2S3f!y@/6!y@<f!y@V!~W$!y@2fI!$##`26!wH'!vw$4!tbT2!$##:!$=9'!t3$+025!t&T3O2O6S3g!t,17Q1`Q2t!s+$uQ2v!s%$w!wR$x!wU/8O2O3!$<E%3!#N~%!$<@9!s[,7O2S3h!sS+!$<D6!z//7!|_$!x{+3h!xl&!$;o&3gO2!~7P6!~7-24!~7F24O2S3i!~716!~7,i!~7W24!~7:23!#sy@!xc/8!v?$!xcT5!yg5!x`K;!x`-!tES6!z&%j!y>J:O2S3k!y>L:!y>2k!y>3j!y>1fy!vd':p+029!uET7!uE%l!#x4%!vl-p!$GY-f1fSg00R3S3m!y#$K!s+$kf0Q1DO2i231z!vo$3g00RmS3nQ30Q!$DQ$2|Q2~O2S3op,5fk_ofg00UfS3p!$D[$qg00WIS3rO2!%41$Q1cQ3oO1S3sQ1c!s['Q!sV$1S3tO2S3u!sK$r!sh%vg00XkS3wQ11Q10!v^$cQ1kg00YPS3xQ3qQ3ug00Z2S3y!sK$!s%%0!s%%g00ZXS3z!s\$!s%%Bg00[8S3{Q3oQ3sg00[[S3|!t+$sO2!tc0Q3tQ!sA&!tj$}OBQ3r!to'!sA&!t}+O<p,4HfkEO4S3~Q3vQ3n!#8x$p,7skip_fk!uj12S40!v8$j!sH'crO2S41!}Y&k!vD$!sb'!t^$O2S42Q4!sb$3g00\5S44Q40Q41Q!s?$Q!vK4Q3x!sk,!sx4!u:&!s;/!u|7}O<g00\^S45!t9$1Q3|p-0!tX$Q1Y!s1%Q41O3eO3O6p,5HresSO4S46Q43!v%-!y@+]DS47O1!v148!sP4^gS49!sP6:!sP4`JS4;!sP6<!vn'jp,5cr_ofQ47!sA%=!sA69!sA%>!sA6;!sA%?!sA'!$^h$!x+'!t+2!sx2!s5+!te'@!slC;!slGA!u}%Q32Q32!sl'lvp,5lv!u`/B!s8,!uW&C!s8+!sr'D!so@!us&E!so4F!so4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4O!{R0!w}&!u$$1S4P!{X&Q!sI69!sI%R!sI&S!sI6;!sI%T!sI&UQ1`Q!x^%!xI%!x4%!wL%!vd%!wR'!{x-lvO1!s|%!vl-1S4VO2S4W!s@0!ta&XO2S4Y!s@/!#58%4ZO2S4[!t4H!u2&\O2S4]Q!sz%^Q!sh%_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hQ44Q48Q4OQ4QQ4g!#3#9!w@-Q4P!~v&4P!~j:!sz$:Q4NQ4SQ4f!szB9O1Q4R!sz'R!sz?<Q4MQ4UQ4e!szB;O1Q4T!sz'T!sz?=Q4L!s+$dQ45!s/$=!#4l&=!#4l+=Q4=O3eO3!sZ$>Q4K!s+$c!sZ$>Q4>!sZ'>!sZ,>Q4>!sZ,?Q4J!s+$b!sZ$?Q4?!sZ'?!sZ,?Q4?!sZ,@Q4I!s+$ag00amS4iQ4@O1!sB$AQ4H!s+$`Q4iQ4A!s=&DQ4GQ4[Q4_!vA8Q4CQ4YQ!#;U6Q!#;P0Q3{Q4BQ4W!sSJ!zj,!zw3!#9<2lv!~c%j!|D0Q4V!wv'VO2O!#4=0Q4X!sC'!{R$k!sF-!x@$4Z!sF'!{j$lO<!uu:FQ4^!uuLEQ4]!uud!u^/!zV$\!ty'\!u^8!uS84lO<O6!s$3p,4HresO4S4mQ4hg00bKS4n!#=Z/1kQ1j!#=Z3S4oQ4n!#413p!sU&!vd%q!sI%!#;s,1S4r!sI&!#64$sQ4n!#@~$!t6'!#B}&4t!sA$oO1S4u!sZ'sO2S4v!tH/!#6/&w!tH'VO2S4x!tH/!sI'y!sI'PO2S4z!sl0!#5g%{!sI'\O2S4|!sI0!#6~%}!sI'!y_$~!t70!sl%5!#BU%Q4TO2S51!sI0!sl%52!sI'RO2S53!ua$!s?$4!v#-1!v#$55Q!wY,!#7p$!wY2!{w&56g00g0S57!%U1'58!sS'D!#GM%j!s?$!s1'tO2S59!#XX$!%aG%5:g00dOS5;Q!%Se%mO1S5<O2S5=Q1z!s^$}O2S5>!sl&5<O2!s?'|Q1}!s7$S5?O2!sy'@!s/'A!tG'!sg$Bg00f0S5Cg00fLS5D!sc%f1O3pB0000i242HapB0124S5EQ5BQ5C!tD'?O2S5F!u2+!sI$GQ!u,&~O2S5HQ!tr+1~!tr+20!tg,I!s/'J!t&&!tR%1~!tR,!tL'K!tL020O2S5L!tL1MQ57Q!%Wk%7O1S5NO2S5O!tQ'{!w>+5N!wI,sQ1{!s7$S5PO2S5Q!wT1RQ!wO,lO1S5SO2S5T!uP,5S!wD3!sH$U!u[,V!s/'W!u[05S!u[5X!w%1UO2S5Y!u[1Zp,5HBf63!#F=,2BfO2S5[Q1z!#Un$!wc%\O2S5]Q1`Q5[Q5\!sT$K!zI$f0!s9%f6Q3|g00hAS5^g00hg!y4'O2Q5>eS5_O1S5`Q5Vf:Q!s3%aQ5If=!s3&bQ5@p,3HbEp+02OO1!td$z!td,!s6&39!tb$Q1`!#aR0!#Qd%!#aR2Q1`g00iH!#^-%!#TW-!sT5!${x$0k3!$<,$mE!sD04!sD%lL!#T\$!$tt$!sF1k!#PG$mm!#T342g0O4!sQ'2g00oP!#Ty0S5cQ10Q1Tg0113S5dO1Q1>Q5dO1g011_S5eQ10f!~~$fg012=S5gQ10!sE$5IS5hg013?S5i!s;'3jS5jg014IS5kQ5kg014iS5lg015mS5mQ10g01K4S5n!s1%7bS5o!tS$5O2S5pg016XS5q!s9$JO2O3g017;S5rQ5pO4g018ES5sO7g019GQ!tH&Q5lO2S5tg019if0f2Q3|Q1ZQ1WO2Q1YQ1Zg01:[f0f2O2Q1WO3dg01;G!t4$jf1O3O4S5ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!{g$8!sr$kQ1Bf!u0%f!#31$128!#WX$1i297__arith!sf$9i2:!z;$B212:i2;7__sat70!s7$;i2<!s7%68!s7$<i2=!s7&5!s7$=i2>2H!}5%>i2?1H!s1$?f1f0O2n20010!s#$!#^G$000i2@1a!sb$@i2A!ss&4!s7$A!sy'B!s=&6!s7$Bi2C!s7&7!s7$C!tZ'D!s=&9!s7$D!u&'E!u;&1!s7$Ei2F6cstr1!s6%Fi2G!s6%!u[%Gi2H5cstr!sl%Hi2I!s5$!uh%Ii2J!s5$!tI%Ji2K!s5$!ti%Ki2L!s5$!v+%Li2M!s5$!uF%Mi2N!s5$3!s5$Ni2O!s5$2!s5$Oi2P!s5$!te%Pi2Q!s5$!td%Qi2R4cstr!s4$Ri2S5Hres!sC%Si2T6HresS!s6%Ti2U5HfkE!s5%UQ1CQ19Q38O2S5vg02n2S5wO6Q!#]\/@!#d<%:!y2%4!#]_$p+024Q5vQ5wO6O?!#c:0!#_T%!#^v%!#ba-fX!sJ';!sO$!#_xS8O2O6!s}2!#3n-f0f7p+020O1O;g00Q=S5xQ1kQ39!%l=%!{`$!%dL$O2O2!uc$ZQ1W!s+$Zp-0f0!#g{8<!#g{-:!#g{F:O2S5yO2O3S5z!so-!#g~'5yO2S5{!#h%U:!#h%:!%j>05|!#h+0!t0$1g00RQS5}Q!%w['!uqB=!uq8!uJ/=Q!u=3S5~O2Q!tO9!yT%1Wp+021O6!w6F9!w6G9O2S60!#l30!w3,60!#l36!tH$5~!unF;!tQG;O2S61!tQ1=!tQ,1!tQ5f0!tD3?!tD/<!tDG<O2S62!tD1?!tD,2!tD,!t70@!t7/=!t72cQ1dQ1;f1O2O1!tC7=O2S63!tC1!%oz+63O2f1O4!w&+!u[2A!tJ/?!u[G?O2S64!t>1A!t>,4!vy9!sP'B!t>?!ub'4!ub;@O2S6!%/k02C!tJ,5O2f4!ub%!sz45!sz;AO2S66!sz1!%q/+66O2f5O4!v\9E!uD/C!v\GCO2S67O2S68!t?/E!t?,7!v_9!uD17!uD$!sj1G!sj+!t<+DO2O2f8O4Q!#l3$!#i6$4mQ4hQ!#T#14oQ4pQ4qQ4rQ!#S-,4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q4|Q4}Q4~Q50Q51Q52Q53Q54Q55Q4n!ts&HO2S69!#Ss-69O1O2!sH'!tq$UO2S6:!sK0:!sK&!#Q</56Q58Q5:Q5=Q5AQ5EQ5GQ5HQ5JQ5KQ5MQ5OQ5RQ5TQ5WQ5XQ!#JX,!#J32j!vf'!tO$aO2O1!#JB+Q5`Q5VQ5aQ5IQ!#Ig1`O1Q!#G#&Q!#Fz-Q5fQ!#Ff+2[S6;!#E?+jQ5k!s%$lQ5h!s=9mQ10Q!#FA%jO2S6<Q!#F=%Q5sO7S6=g018eS6>Q5kO1Q6=O8Q5tQ5upB212!#@^$!#@s$7!#E20jf0!#Oc&f1!#Nc&!#E;+!u~-iO2O1fCO!#@~$!#B=$:!s+$;!s+$<!s+$=!#Dk$!#DfB!sR$@!s+$!#DV%!s+$B!s+$C!sv-D!t0-Ei2V!#Cr$!#Ba$Vi2W!s6%!tb%W!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!y4'!|M'EO2O2S6?eQ6?g01;f!~a6I!~a/G!~aGGO2S6@!#3w0I!~^,@O2S6A!~a1f:g01<@S6B!sY,H!tG/F!#6H9:!#5L:FO2S6CO2O3S6D!s{-!tV,CO2S6Ef:O4S6FO2g01<[S6G!uj%!tN6f6Q1!&+{$k!s@&CQ19f0O2S6H!#V3$6!t,,!tp'!vW-!}=$!uj$+02Ef1Q6BQ1\!sx%Q1S!sv&1O2S6I!sv&IQ1D!sZ$1S6JQ5CQ5}!uu/!t'&H!t'%!s@$!tm3!xO$K!su&!%M}'f0!tX&B0123f!vV-HO2S6Lg01?1!t%'6!s|/!ti/!vh'L!ss%!#7&~!#7&;LO2S6M!#6]/M!#6]hg01@]S6N!#\?'6O!wu$!z?$5NQ1jO3O1!zO'{Q1Bg01A>S6PQ5Ng01A[S6Q!sc'O2Q5P!$-o$1000S6Rg01B8S6S!sH%Q3|Q5^g01B_O2S6T!#\q%5NO2eO3S6UQ1`Q5QQ1zQ5P!sx&S6Vg01CES6Wg01CaS6X!tz,YeS6ZQ6YQ6N!#cE'6[!u7,1q!u7$S6\!u:,DQ1BQ6PQ1qQ6Q!s\,]O2Q1t!u3/^Q6S!sF%Q!ty+1q!ty&_!ty$9!s=$t!s=$O2S6`Q6WQ6X!s|,aeS6bQ6a!#:d8!{}4SO2S6c!z:&c!{}+!#^8'5!|+$Bf=f0!#8V$012@S6dQ5BQ5YpB1!s5$ef>!#^$$6fQ5Vf8!s[&C!s[1g!s[$L!s['hfD!s[&iQ5If;!s[&H!s[1j!s[$F!s['kfI!s[&lQ5@fvp+02oO1!$AA23:!$AA6!#=#&30!#=#+!s%>LQ5dg01EES6mg01F1S6!#\:%FZS6o!s1%GCS6pQ!s%=g01GbS6qO!&=>$6r!s,%s!s,%tO1S6uO1S6!#j;$6wQ!t2$Q!t,$Q6uO2S6x!s:1tO2S6y!s:1sO2!s71rO2!s1'pQ!tL$2O3O3O3S6zO3O3g01HAS6{O2!u^%Q6m!sg1vO2S6|!s:'y!s='q!#8I$}O3Q!sc%!#@_$O3O3!#`_,HmS6~!sV$!s+3g01IKS70Q10O1f:!sA&!s6,!#a>$:O2O4O4f:!s@'O4f2!ss5!sT&7O2f3!sP-!sl'4O2!s4$!t296!t2%O4f1!sz0!tj3!t8/9O2!tb0!sr'5!t~+!tr;8!s`4!s28O4O4S71!#DC&Q!#D>9!s=9g01MES72!#Dq[qO2S73g01L;S74Q6<!#Dv%O6Q!#Dp&!smApQ74Q!#eG%3\H!vm$3Q!#eM%!&Fo'FO1S7!&F=$2O!sE+!&KI'6!|%$76!{w$77O3!tT'8S78!tW+!#GPV!#GE%!t]+E!#og$7!$17$7:!t7&!t2Bg01IiS7!#HxV!tH%HO2S7!tY25!tQ%=!tQ'!sn@7=g01JMS7>!w3%Q7<!vd,!uD'?O3S7@!vZ'!uKFKW!uHV!tM5!u@&AO3!uX,76O2S7B!uSH5pQ5rQ7<!u0K!vIB7Q!{0/!sraBQ5rg01LbS7C!ty'!|H%RO2O3S7D!t5g!sy&nO2!v#$B!u1h:Q74Q!u+%7AQ7?!|d+!|_c7>!|_1!s+%!&QS+2!t63!#4N9!|^W7D!v@$!|CK!tz$!#Rz&O7O6O8!s$,S7E!s/%!#R~@i2X4__x!#@,$Xi2Y4__x!$ME$Yi2Z4__x!#k%$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x!sz%]i2^4__x8!s4$^i2_4__x9!s4$_i2`5__x1!#eP$`Q10!s%?6\g01MiS7!$#W%!#EX$f1!#EW'f:O2f9!#EJ,7G!#U;%7!#^<%kf7f3O2Q1zf3Q1Bf7!sU$2O2Q!#kO$1Bf8f7O2f5O2Q1kf3f8!sD$!t8%<!#iJ%kf7Q1Pf5!|$%!#VG$nf8!sN+=Q1Pf;f!&NX%zQ1jf;!tO'Q1Pf9!s_$f:!tW%:!tR%Q7F!$#\-!s+AS7H!sA8128!s+$X!s+$!#F@$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0Q6]Q1t!#O:'39O2!#S8+mO2O1!#EF-Q1{!&]S%CQ19fbO2Q1DfCfPf`fqp+02bp+02jp+02nfep,3HA0O!#X1$!#Y;%i2a3Hcl!s3$!#vK$!#X>$Di2b2z!#x%$b!s+$!#Xb$C!s8-!#Y-$!#Y:$bi2c2H!z9%ci2d2H!zS%d!#Y~11!#Y~2!#JN5QO2S7!#Qb%7!#SM+ei2e2H!#ug$ei2f2H!#Z%$fi2g2H!#Y}$gi2h2H!#u^$!u3%>!s+$?!ty-!#[5G!s+$!#Zs~B212Ui2i2Hx!s2$iQ6WO4g01NFQ1UQ6IO2S7Je!#Kk%ii2j1x!s1$jO6Q6BQ6DQ6Ff2Q!#XD-Q6Ef:f1!#X:'Q6AQ!#X-/Q6A!yd,;!#W|7!#WR$!#Ue~!#Ue:KO2S7K!#Ue-7K!#UehQ6OQ6RQ6UQ6VQ!#Sa%[Q6^Q6_Q6`Q!#R&NRO2S7L!zZ&L!#R&96dQ6eQ!#Q^,6gQ6hQ!#Q:,6jQ6kQ!#Pn$u!}U$!#Pn59!#Pn>2oO!#PnJ!#N6,|Q6z!#Mm'!sB2!#O}'xQ6}O3!#N<=Q!#J\D!#GlD!#<{W@!#<{T!#Dl$@Q7:!#I\+7!#IYe7?!#?\3!#=tG!#=l$!#=d$!#=\$!#=T$!#=L$!#=D$!#=<$!#=4$!#='G7G!zg'Bf6f8O2S7M!$2<$zf2Q1BQ7Mf7!#<R%!#<z$9O2Q!#:]~!#:]$8!#:]-l!#:]Aa!#:]&`fbfpp+02ap+02ip+02mfd!#:]6!s+$!#:V/!s+$!#:PG!#:J$!#:D[PO2S7N!~h&N!#:D+!sW$!s+%!$69$g!s+$!#:+~!#:+iQ6WO4Q!#9k,!#9f&!#V2$i2k2Hz!sQ$ki2l2Hu!sF$li2m3Hrl!s3$m!vg?012?i2n3Hb!$E_$n!sSC!s+$0!sL+1!sL,12j000i2o3HB!vf%op,2hbp!$+\$i2p4Hbfs!s@$pi2q6Henvs!$:W$qi2r2_!$8m$ri2s5Henv!t@%s!t:'11!xv8?i2t3_H!#HL$!&}I$a!tm7!uh1u3_H!#I5$u!sSEv3_H!wE%v!sSEw3_H!$<_$w!sSEx3_!$;f%x!sSC!v:%!syEy4Henv!s4$y!vYC!w6'z!wR$E!sj%z!t2?!w7%{3Lcs!sS${i2|3Lck!s3$|!z$E}3Lcf!s3$}!~>B?i2~3Lcw!sS$~i305LcseppB0130!t7D316Labove!sV$1!sVE25Lmono!sU$2!sUE36Ltran!u{$33!sVE45Lref!}G$34!sUE54Lloc!sT$5!sTE64Lpo!v8%6!sTE75Lpush!sU$7!yfD384Lown!sT$8!sTE95Lperm!sU$9!sUE:5Ls!xC':!sUE;4Lst!z&$3;!sTE<3Lmi!sS$<!{9D3=3HA!v2%=i3>3LRT!s3$>!vnE?3LOW!sS$?!tbE@5USP16!sU$@!sUEA3SPH!sS$A!sSEB2LO!sR$B!sREC3LOS!sS$C!sS'!#6^;3D2Hb!sR$Df0O1Q1]g01Odp,2hbf0!#U2%!$?9$g00@0S7OO3!$B?%7O!$?L-2:Q!''A2!t_$1Q!$?|If!$=1'!',x+!',T'=Q!',G4!t>:f4Q7Of!$R;$!#wU&!&V479!&SR78!$BL-f0!#;3,f0O6pB213D!vO,i3E1si3F1ei3G1n!yb$13E01021113F1113G!s[$EQ1V!'>{$O3e!tx$oi3H2MU!ss$Hi3I4STKf!s4$Ii3J4Hi!#89$3Ji3K3ac!#39$Ki3L1g!s1$Li3M2m'!s2$Mi3N1!}Q%Ni3O2!':?$3Oi3P3Σ!sJ%Pi3Q3lv!#5-$Qi3R3cr!s3%Ro").
Qed.

Lemma grK_frw : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m1 : mem) (g : G) (acc : list Z),
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp ->
  munch [(usp - 240, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> grBA m g acc ->
  grI crs lvs Σ' st m1 g /\ grBA m1 g acc.
Proof.
  intros crs lvs Σ' st m m1 g acc Hinv STKf MU1 WM1 MI1 HBA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  assert (Hsub : sub_fp [(usp - 240, usp)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  assert (Hgf1 : gzh st m1 A (Some g)).
  { apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m1 _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl))).
    apply (disj_all_keeps bsegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hbelow).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  split.
  - exact (grK_inv_write crs lvs Σ' st m m1 g g [(usp - 240, usp)] Hinv STKf MU1 Hsub WM1 MI1
             (fun m'' MU' WM' => ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM'
                ltac:(apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia))
             Hgf1 Her Hm Hrok eq_refl).
  - exact (grK_ba_frame crs lvs Σ' st m m1 g acc Hinv STKf MU1 HBA).
Qed.

Lemma grK_head_move2 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136); (usp - 240, usp)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' A
    (gunA_hd (x_have (g_x g')) nxt' (x_pos (g_x g')) GZ_READ (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
             inp outp (g_direct g') (g_junk g') how (g_again g') start eof past' (g_level g') (g_strategy g') rst skip'
             (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> g_fd g' = g_fd g -> owned (Some g') = owned (Some g) ->
  gz_ok g' -> gz_er (Some g') ->
  grI crs lvs Σ' st m' g'.
Proof.
  intros crs lvs Σ' st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1
         p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU WM MI GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Efd Eo Hok' Her'.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (Hm' : g_mode g' = GZ_READ) by (rewrite Emode; exact Hm).
  pose proof Hgf as [_ Hokg]. destruct (Hokg g eq_refl) as (_ & HA' & HA63).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  eapply (grK_inv_write crs lvs Σ' st m m' g g' [(A, A + 136); (usp - 240, usp)] Hinv STKf MU).
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx0 Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| split; [lia| exact I]].
  - exact WM.
  - exact MI.
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx.
    + right. right. left. exists A, 248. split; [exact INA| lia].
    + left. unfold USTACK_TOP in *. lia.
  - split; [split; [rewrite Eself; exact Hfile|]|].
    + assert (Kt : keeps bsegs (GzKeepB.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps bsegs _ _ m m' MU WM). unfold disj_all, GzKeepB.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| split; [lia| exact I]].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          assert (Biv : snd iv <= lo).
          { rewrite Forall_forall in Hbelow. apply Hbelow.
            change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g).
            unfold gz_fp, gz_allocs. unfold fp_of at 1. cbn [map]. right. exact Hiv'. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| split; [lia| exact I]]. }
      assert (GH'' : rw_cells bsegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookB.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hzs, Hz |- *.
      exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
               skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
               (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
               (or_intror Emsg) Kt GH'' Hf').
    + intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
  - exact Her'.
  - exact Hm'.
  - exact (sk_rd_same rd_eof g g' st Hrok Efd Emode).
  - exact Eo.
Qed.

Lemma grK_ba_head2 : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (acc : list Z),
  grI crs lvs Σ' st m g -> stk bsegs m (usp + -240) usp -> munch [(A, A + 136); (usp - 240, usp)] m m' ->
  (hb = false -> x_have (g_x g') = 0) -> grBA m g acc -> grBA m' g' acc.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#'rTp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000NS11g000mp,2RTO1p,2Stg002HS12g002kS13g003IS14Q!s%1g003nS15O1O1S16O1S17O1S18O1!s9%9O1S1:g004SQ12Q13Q17!s@%;O1pB1!tU$<Q1<g0055p,3ptrp,2DSp,2ISO3S1=Q1=g006RS1>Q10O1g0072S1?f8f7f6f5f4f2O6g02lXS1@g00IUS1Af5g00=6S1Bg01>GS1CQ19p,2spO2S1Dg01UW!u@2>1S1EQ!s%&!uI&FO1S1GO1S1H!uI'IO1S1JO2S1KQ1DO4g008]g00:9S1Lg00:YS1MQ10Q10O2S1Ng00;9S1O!s9%p,4addrg00;Y!ue3p,2g0O4O1S1PQ1BQ1Pg00=SS1Q!tx-E!v`$S1R!t^%O1S1SO2S1TO4Q1LQ1NQ!t9'g00MPS1UQ1DQ1QQ!u/%VO2S1W!u/'>VS1XQ1NO1O3O3S1Yf6f5O3g00?6S1Zg00?PS1[p,2hbg00@0S1\O3S1]Q1Z!t0%@PS1^g00AmS1_!uG3f5O4!ww$CGS1`O3!x_%g00CeS1af8f6f4!t<$EQ!t1'EmS1bO2g00FMS1c!t6$!tN%Q1bO3S1dg00FmS1eQ1dO1S1fO2Q1cQ1dQ1fQ1[p-0!sq'GFS1gQ1>Q1;O1S1hQ1hg00G`S1ig00H;S1jQ1Af;p,2Bfg00K2S1kf8O1O4Q1i!uX+LPS1lg00M0S1mQ1;f0O2O1S1nQ1Up,4len!w0$mS1oQ10f8O2S1pO2O3Q!t-&Q1B!t1$Q1pO2f0O4O2O2i204restpB0120O2!t@+Q1^Q!vh68O4O1Q1`O3!sM$!{q%f7Q1X!s0$O3O2i212hbn0112100020100f0Q1dg020CQ!ul$QWS1qQ!yg0!s%_E!s%:!sA>!s%+!|d$rO1S1s!{1'!s$oS1tp,2loO2S1u!v|$q!s6$Q1WO2S1v!s9%!|u$!|,%8O1S1wO2g0224O2S1x!xt/gaS1y!sQ$wO2S1z!wQ$S1{!sm'Ug023VS1|p,2RTp,2ΣO2S1}g0254O2!tY+~!tF+!s9$g026UO2!tc%20g00e7S21!~\%!wn1r!uP+22O2S23g00eSS24!sM'!#4a$25!s6$!wT25!v9026O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=!zR&uQ2=!|f-Q1gQ!|Y$!sC$!{G$>!{D&kf;!|J0Q!|1/Q!|+%!t-$>O2O3S2?!sf'!|/+2>O2S2@!|2'!|&'S2A!|,C;!|,+S2B!|0/:!|0,S2CO2S2D!|05!uZ%iQ1vQ2<!ucA!~%'kf?!ucD?O2S2E!~i-B!u`,E!~i,!~aK?!uZ-F!uZ/>!uZ/GO2!uW5!uN%iQ1xQ2;!uWAF!uW+C!uWD!vn$H!uW-F!uW,H!uWUC!#5:7B!#5:-!uQ5!uH%iQ1{Q2:!uQAJ!uQ+G!uQDGO2S2I!uQ-J!uQ,I!uQUG!uQ8F!uQA!uH%iQ1~Q29!uQAN!uQ+K!uQDKO2S2J!uQ-N!uQ,J!uQUK!uQ8J!uQA!uH%iQ20Q28!uQAR!uQ+O!uQDOO2S2K!uQ-R!uQ,K!uQUO!uQ8N!uQ@!uH$p,5Hlawsg0285Q1Ap,2St!t,+Cl!#D4%p,3envp,5framep,6clientO8Q1ig029W!sa83envO5S2L!sL%;<!sL@M!sL%<]!tR@O5S2N!sP%>D!ss:4S2O!sI%?f!uJKO7S2P!s[%AM!s[CO6S2Q!sS%Bo!uK@R!sL%DP!sL<!tO+6S2S!sT%F9!sQ&!sK$!sE&3S2T!sE%Ga!sE9U!sE%IJ!sE9V!sE%K2!sE9W!sE%L[!vMB!xi'6S2Xg02NC!uPD!sZ,7S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2e!}6AW!}6+T!}6DTO2S2f!}6-W!}6,f!}6UT!}68S!}6ALQ2eQ1iQ2MQ2d!uQA[!uQ+X!uQDXO2S2g!uQ-[!uQ,g!uQUX!uQ8W!uQA!uH%iQ2NQ2c!uQA_!uQ+\!uQD!yD$h!uQ-_!uQ,h!uQU\!uQ8[!uQA!uH%iQ2OQ2b!uQAc!uQ+`!uQD!{[$i!uQ-c!uQ,i!uQU`!uQ8_!uQA!uH%iQ2PQ2a!uQAg!uQ+d!uQD!}r$j!uQ-g!uQ,j!uQUd!uQ8c!uQA!uH%iQ2QQ2`!uQAk!uQ+h!uQDhO2S2k!uQ-k!uQ,k!uQUh!uQ8g!uQA!uH%iQ2RQ2_!uQAo!uQ+l!uQDlO2S2l!uQ-o!uQ,l!uQUl!uQ8k!uQA!uH%iQ2SQ2^!uQAs!uQ+p!uQDpO2S2m!uQ-s!uQ,m!uQUp!uQ8o!uQA!uH%iQ2TQ2]!uQAw!uQ+t!uQDtO2S2n!uQ-w!uQ,n!uQUt!uQ8s!uQA!uH%iQ2UQ2\!uQA{!uQ+x!uQDxO2S2o!uQ-{!uQ,o!uQUx!uQ8w!uQA!uH%iQ2VQ2[!uQ@p+01@!uT+|!uTD|O2S2!#_t,!sf$!uW,p!uWU|!uW8{!uWA!uN%iQ2WQ2Z!uWDD!uW'p+01A!uZC!sK%2S2q!u]1D!u],q!u]T!s{%!u`6!v_&!uc?!uZ%iQ2XQ2Y!ucDH!uc/E!ucGEO2S2r!uc1H!uc,r!ucXE!uc;D!ucAXQ2Yp,6Hc!#OU%Om!#I+J6!#J8$QR!#JW4!sK,4S2s!sN%S<!sNBtg02Te!tL;!sO'5S2uO2S2v!w_DM!w_/J!w_GJO2S2w!w_1M!w_,w!w_XJ!w_;I!w_AsQ2v!zD$tQ2u!ucDQ!uc/N!ucGNO2S2x!uc1Q!uc,x!ucXN!uc;M!ucAtQ2up,5HenvEg02VOS2y!#Q#A7cl_livep,9cl_!ye$s!#i2+p,1cp,2sEp,2mEg02X2S2z!u%4,7dblocksp,7i!s0%g02YSS2{Q1=!#t~$2O6S2|p,2spp,2tp!#j%$@Q1i!tY'!t9/Q!sQ57S2}!vZ':!s>$g01aLS2~Q19g02Z5O2O3S30!|7%[WS31Q1M!t{%Q10O2S32Q32g01j4S33!#uz-!#w5'2\8!sW+f0O3O1g02\U!s:14S34g00c0S35!#lV/36O3i222pn!x[$2Q2|O3!t]%]2S37Q1N!w8/1cO1Q36!sI$Q37Q!#x~%1O2S38!wW11cO1g00TES39!tA1:O3g00STS3;Q1mQ1NQ36O2S3<g00SnS3=!s<%!tF3O2S3>Q1mQ3!tt$2!s$/S3?!|8DV!|8/S!|8GSO2S3@!|81V!|8+3@!|8XS!|8;R!|8A}Q3?p+01TQ1!s-$]p+01\p+01[p+01Zp+01Yp+01WO6Q1iQ!|V^!t#$,1c!t',Q!|QIQ!|L%+01XO2S3AO6S3BQ!{U$Q1KO2S3C!|X4!#8_&!|Z'!tB$,2m!s0$Z!|a$Q1[!vG$NO1!xN&!#~m/!xF&!w]%!x3&O2S3DO4g02]KS3EO3Q3E!vr-000S3FO7!{P%_1S3G!#]M3!u^+!vT'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v;5!vl-1PQ3AOB!tL%`PS3H!tD3Q3A!z^-g02b6S3I!yf7X!u\$cSS3J!}p'e1S3K!uC:6rd_eofQ3!{4$[!uy$Q1d!#<V'!xf'\!#4{&!vq,5!$%<$!t2%fWS3L!yE-+01Z!~u%!{<%38O1S3MQ!~['+01\O2Q3:!sK,0Q!#yk&!sC&1}!sC,hg02h2S3N!se1N!#3Q0O!sW&!#zf%iPS3P!sH1Qp+01^O2Q!s?'!sp%!}a%!#4/+5!sC/S3RO2Q3=Q3<p+01]O2O2g02k1S3S!vp'!y'$Q36Q3RQ2|Q3BO6!#4A0!s$,!#4HC[!#4H-X!#4HF!|m$T!#4H0!#`e+3T!#4HWX!#4H:!#`kA!#3o_^!z/'!#4~$!#3oSZO2O6Q!#3^H^!#3^']!#3^$!~a&Q!~\~!~\/^!tI$Q1P!u5,[O2S3U!~i$Q!~d7U!xz/!~_9[O4Q!~Z&Q!~UEU!tW$!~U<_!~U?Q!~P-_!uB$!}f+!~H1_!~H?_!~H3Q!~C-!s`$!~4/Q!}x%a!}x1_!}x?_O2S3V!}x/`!sU$!}s7VQ2|!z2K3UO6!~D?!z39_!z3+^!z3~!z3=!wo$^!z30\O2S3W!z3=W!z3E\!z3PW!w]%!z3;`!z3K`!uB$!z3:`!z3?`!z3?`!z3:b!z31`!z3?`O2S3X!z3/a!z3<X!z3OW!z3=!#9OC_!#9O-\!#9OF!y1$Y!#9O0!#pc+3Y!#9OW\!#9O:!#pi?!|\8a!|\+`!|\~!|\=b!tS$!|\0_O2S3Z!|\=Z!|\E_!|\PZ!zZ%!|\;c!|\K!sT$a!|\:c!|\?c!|\?c!|\:e!|\1c!|\?cO2S3[!|\/d!|\<[!|\OZ!|\?!y\~!y\1!w@$b!y\0`O2S3\!y\=\!y\E`!y\P\!w-%!y\;d!y\Kd!uB$!y\:d!y\?d!y\?d!y\:f!y\1d!y\?dO2S3]!y\/e!y\<]!y\O\!y\;!#78Cc!#78-`!#78F!y/$^!#780!#~J+3^!#78W`!#78:!#~P@!|,~!|,/e!x'$!|,0bO2!|&<!sK+cO2S3_!|7Ec!|7P_!z5%!|7;g!|7Kg!z?%!|79g!|7?g!|7?g!|7:i!|71g!|7?gO2S3`!|7/h!|7<`!|7O_!|7=!x9A!}q$a!x9Ed!x9Pa!uc%!x9;h!x9Kh!y%%!x99h!x9?h!x9?h!x9:j!x91h!x9?hO2S3b!x9/i!x9<b!x9Oa!x99!#5HCg!#5H-d!#5HF!xj$c!#5H0!$2A+3c!#5HWd!#5H:!$2G@!zb?fO2!z_Eg!z_O!t%+!}G$d!xj%!zl;k!zlK!w@$i!zl:k!zl?k!zl?k!zl:m!zl1k!zl?kO2S3e!zl/l!zl<e!zlOd!zl;!wtAh!wtX!}&$f!uF%!wt;l!wtKl!xd%!wt9l!wt?l!wt?l!wt:n!wt1l!wt?lO2S3g!wt/m!wt<g!wtOf!wt7!#3`Ck!#3`-h!#3`F!wo$h!#3`0!$<P+3h!#3`Wh!#3`:!$<V@!zE?j!zEX!|[$i!xC%!zE;o!zEKo!xM%!zE9o!zE?o!zE?o!zE921!zE1o!zE?oO2S3j!zE-20!zE<j!zEOi!zE9!wJO!|1$!zO$o!wJ;20!wJJ2!zr$n!wJ9!z[$!wJ;!zx%!wJ:!s`%!wJ62!wJ0!vs&!wJ920O2S3l!wJ/1!wJ<l!wJOk!wJ5!~gDo!~g/l!~gG!wm$m!~g1!$Ef+3m!~gXl!~g;!$El@!ysMnO2!w0%!yp;3!ypK3!sn%!yp93!yp?3!yp?3!yp:5!yp13!yp?3O2S3n!yp/4!yp<n!ypN!vd+oO2!yz7!vo84!voK4p!|O$!vo94!vo?4!vo?4!vo:6!vo14!vo?4O2S3o!vo/5!vo<o!voV20!vo5!}iC!zh$!}i'20!}iF!#3x$!$FO023!}i,p!}iW20!}i;!$N+@!y@66!y@K7!wH%!y@97!y@?7!y@?7!y@:9!y@17!y@?7O2S3q!y@/8!y@<q!y@W3!y@5fI!$##`28!wH'!vw$6!tbT4!$##:!$=9'!t3$+027!t&T5O2O6S3r!t,1!#nn$!y-%1Q32!s%$3!wR$4!wU/:O2O3!$<E%3r!xI%!$<@9!s[,9O2S3s!sS+!$<D6!z//9!|_$!x{,s!xl&!$;o&3rO2!~7P8!~7/5!~7G5O2S3t!~718!~7,t!~7X5!~7:24!#sy@!xc/:!v?$!xcT7!yg5!x`K=!x`-!tES8!z&%u!y>J<O2S3v!y>L<!y>2v!y>3u!y>1fy!vd'<p+02;!uET9!uE%w!#x4%!vl-p!$GY-f1fSg00R3S3x!y#$K!s+$qf0Q1DO2i231z!vo$3g00RmS3yQ3;Q!$DQ$38Q3:O2S3zp,5fk_ofg00UfS3{!$D[$|g00WIS3}O2!%4#$Q1lQ3zO1S3~Q1l!s['Q!sV$1S40O2S41!sK$}!sh$42g00XkS43Q11Q10!v^$lQ1qg00YPS44Q3|Q41g00Z2S45!sK$!s%%0!s%%g00ZXS46!s\$!s%%Bg00[8S47Q3zQ3~g00[[S48!t+$~O2!tc0Q40Q!sA%!tj%9OBQ3}!to'!sA&!t}+O<p,4HfkEO4S4:Q42Q3y!#8x$p,7skip_fk!uj12S4;!v8$`!sH'crO2S4<!}Y&q!vD$!sb'!t^$O2S4=Q4<O2S4>g00\5S4?Q4;Q4<Q!s?$Q!vK4Q44!sk,!sx4!u:&!s;/!u|79O<g00\^S4@!t3$<Q48p-0!tX$Q1Z!s1%Q4<O3eO3O6p,5HresSO4S4AQ4>!v%-!y@+]DS4BO1!v14C!sP4^gS4D!sP6E!sP4`JS4F!sP6G!vn'`p,5cr_ofQ4B!sA%H!sA6D!sA%I!sA6F!sA%J!sA'!%6X$!x+'!t+2!sx2!s5+!te'K!slCF!slGL!u}%Q3=Q3=!sl'lvp,5lv!u`/M!s8,!uW&N!s8+!sr'O!so@!us&P!so4Q!so4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4Z!{R0!w}&!u$$1S4[!{X&\!sI6D!sI%]!sI&^!sI6F!sI%_!sI&`Q1iQ!x^%!xI%!x4%!wL%!vd%!wR'!{x-lvO1!s|%!vl-1S4aO2S4b!s@0!ta&cO2S4d!s@/!#58&eO2S4f!t4H!u2&gO2S4hQ!sz%iQ!sh%jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sQ4?Q4CQ4ZQ4\Q4r!#3#9!w@-Q4[!#5M&[!~j:!sz$EQ4YQ4^Q4q!szBDO1Q4]!sz']!sz?GQ4XQ4`Q4p!szBFO1Q4_!sz'_!sz?HQ4W!s+$oQ4@!s/$H!#4l&H!#4l+HQ4HO3eO3!sZ$IQ4V!s+$n!sZ$I!s%$!sZ%I!sZ,IQ4I!sZ,JQ4U!s+$m!sZ$J!s%$!sZ%J!sZ,JQ4J!sZ,KQ4T!s+$lg00amS4tQ4KO1!sB$LQ4S!s+$kQ4tQ4L!s=&OQ4RQ4fQ4j!vA8Q4NQ4dQ!#;U6Q!#;P0Q47Q4MQ4b!sSJ!zj,!zw3!#9<2lv!~c%u!|D0Q4a!wv'aO2OB!|G0Q4c!sC'!{R$v!sF-!x@%e!sF'!{j$wO!#;18Q4QQ4i!uuLPQ4h!uueu!}n0Q4g!ty'g!u^9!uS8wO<O6!s$3p,4HresO4S4xQ4sg00bKS4y!#=Z/1qQ1`!#=Z3S4zQ4y!#413{!sU&!vd%|!sI%!#;s,1S4}!sI'0O2S4~Q4y!#@~$!t6'!#B}&50!sA$zO1S5!sD'3~O2S52!tH/!#6/%53!s}'aO2S54!tH/!sI'5!sI'[O2S56!sl0!#5g$57!sI'gO2S58!sI0!#6~$59!sI'cO2S5:!t70!sl&!#BU%Q4_O2S5<!sI0!sl&=!sI']O2S5>!ua$<O1S5?!v#-<!v#%@Q!wY,!#7p$!wY2!{w&5Ag00g0S5B!%U#'5C!sS'D!#GM%`!s?$!s1'zO2S5D!#XX$!s+%S5Eg00dOS5FQ!%Sz%sO1S5GO2S5HQ21Q1`Q25O2S5I!sl&5GO2!s?'4Q25!s7$S5JO2!sy'K!s/'L!sY&!sg%Mg00f0S5Ng00fLS5O!sc%f1O3pB0000i242HapB0124S5PQ5MQ5N!tD'JO2S5Q!u2+!sI$RQ!u,%26O2S5SQ!tr+26!tr,7!tg,T!s/'U!t&&!tR%26!tR,!tL'V!tL027O2S5W!tL1XQ5!%X-'7O1S5YO2S5Z!w3'P!w>+5Y!wI,yQ1P!s7$S5!zV$\!wT1]Q!wO,rO1S5^O2S5_!uP,5^!wD3!sH$`!u[,a!s/'b!u[05^!u[5c!w%1`O2S5d!u[1ep,5HBf63!#F=,2BfO2S5fQ21!#Un$!wc%!|S$hQ1iQ5fQ5g!sT$K!zI$f0!s9%f6Q48g00hAS5ig00hg!y4'O2Q5IeS5jO1S5kQ5af:Q!s3%lQ5Tf=!s3&mQ5Kp,3HbEp+02OO1Q1i!v+%!td&!s6&3D!tb$Q1i!#aR0!#Qd%!#aR2Q1ig00iH!#^-%!#TW-!sT5!${x$0k3!$<,$mE!sD04!sD%l!#bB%!$tt$!sF1q!#PG$mm!#T342g0O4!sQ'2g00oP!#Ty0S5nQ10Q1Xg0113S5oO1Q1>Q5oO1g011_S5pQ10f!~~$qg012=S5rQ10!sE$5IS5sg013?S5t!s;'3jS5ug014IS5vQ5vg014iS5wg015mS5xQ10g01K4S5y!s1%7bS5z!tS$!~4${g016XS5|!s9$JO2O3g017;S5}Q5{O4g018ES5~O7g019GQ!tH&Q5wO2S60g019if0f2Q48Q1[Q1bO2Q1ZQ1[g01:[f0f2O2Q1bO3dg01;G!t4$`f1O3O4S61i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!{g$!#?N$qQ1Bf!u0%f0!|T$128!#WX$1i297__arith!sf$9i2:!z;$B212:i2;7__sat70!s7$;i2<!s7%68!s7$<i2=!s7&5!s7$=i2>2H!}5%>i2?1H!s1$?f1f0O2n20010!s#$!#^G$000i2@1a!sb$@i2A!ss&4!s7$A!sy'B!s=&6!s7$Bi2C!s7&7!s7$C!tZ'D!s=&9!s7$D!u&'E!u;&1!s7$Ei2F6cstr1!s6%Fi2G!s6%!u[%Gi2H5cstr!sl%Hi2I!s5$!uh%Ii2J!s5$!tI%Ji2K!s5$!ti%Ki2L!s5$!v+%Li2M!s5$!uF%Mi2N!s5$3!s5$Ni2O!s5$2!s5$Oi2P!s5$!te%Pi2Q!s5$!td%Qi2R4cstr!s4$Ri2S5Hres!sC%Si2T6HresS!s6%Ti2U5HfkE!s5%UQ1CQ19Q3CO2S62g02n2S63O6Q!#]\/@!#d<%<!y2%4!#]_$p+025Q62Q63O6O?!#c:0!#_T%!#^v%!#ba-fX!sJ'=!sO$!#_xS:O2O6!s}2!#3n-f0f7p!#r+%;g00Q=S64Q1qQ3D!%l3%!{`$!%7J$O2O2g00OHp+02!u[$@p+02?p+02>!ts+;p+021p+028O8Q!st'!#;-'!#sL%O2O2!vW$[Q1b!s+$[p-0f0!#ho8?!#ho-<!#hoF<O2S6!%&I$66!so-!#hr'65O2S67!#huU<!#hu:;!#hu+S68!#hx2!t0$1g00RQS69Q!%x6'!uqB@!uq8!uJ/@Q!u=3S6:!u@H=!u@,!t~;p!zw$1bp+022O6!weF;!weG;O2S6;!#mV0!wb-;!#mV6!tH$6:!vEF=!tQG=O2S6<!tQ1!%Ac+6<!tQ5f0!tD3B!tD/>!tDG>O2S6=!tD1!%p7+6=!tD,!t70C!t7/!%qB2lQ1mQ1;f1O2O1!tC7?O2S6>!tC1C!tC,>O2f1O4!w&+!u[2!%C#-2!%C#F2AO2S6?!t>1!%C#+6?!vy9!sP'E!t>?!ub'4!ub;BO2S6!%1602!%q_+6@O2f4!ub%!sz45!sz;CO2S6A!sz1G!sz,AO2f5O4!v\9!%Cx-2!%CxF2EO2S6!u=$C!t?/!%C{+6B!v_9!uD17!uD$!sj1!%r5+!t<+FO2O2f8O4Q!#mV$!#jY$4xQ4sQ!#UJ14zQ4{Q4|Q4}Q!#TQ,50Q51Q52Q53Q54Q55Q56Q57Q58Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q4y!ts&HO2S6D!#U>-6DO1O2!sH'!tq$WO2S6E!sK0E!sK&!#R_/5AQ5CQ5EQ5HQ5LQ5PQ5RQ5SQ5UQ5VQ5XQ5ZQ5]Q5_Q5bQ5cQ!#K{,!#KV2`!vf'!tO$cO2O1!#Ke+Q5kQ5aQ5lQ5TQ!#K21aO1Q!#HJ&Q!#HE-Q5qQ!#H1+2[S6F!#Fb+uQ5v!s%$wQ5s!s=9xQ10Q!#Gd%`O2S6GQ!#G`%Q5~O7S6Hg018eS6IQ5vO1Q6HO8Q60Q6!#A?$!#B%$!#B>$7!#FU0`f0!#Q-&f1!#P-&!#F^+!u~-kO2O1fCO!#BI$!#C`$:!s+$;!s+$<!s+$=!#F6$!#F1B!sR$@!s+$!#Ey%!s+$B!s+$C!sv-D!t0-Ei2V!#E=$!#D+$Vi2W!s6%!tb%W!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!y4'!|M'GO2O2S6JeQ6Jg01;f!~a6L!~a/I!~aGIO2S6K!#3w0L!~^,KO2S6L!~a1f:g01<@S6M!sY,K!tG/H!#6H9:!#5L:!}R$N!#Ay$O!s{-!tV,NO2S6Pf:O4S6QO2g01<[S6R!uj%!tN6f6Q1!%}z$q!s@&CQ19f0O2S6S!#WV$6S!#4Q+!tp&!vW-!}=$!uj$+02Gf1Q69!uB/!sP&J!sP%!s@$!t:3!wt$T!t:&T!t:'f0!s}&B0123f!u{-JO2S6Ug01?1!t%'6!s|51O2S6V!s|&!%Ct+6U!s}%Q6MQ1e!s]%Q1PQ!tO/T!sI$1!sC$!sI+W!sI0D!sI%S6WQ5NO2!#7O~!#7O;LO2S6XO1S6Y!#7,,XO!up$Z!#70dg01@]S6[!#^5'6\!v-$!zj$5YQ1`O3O1!zz'PQ1Bg01A>S6]Q5Yg01A[S6^!sc'O2Q5[!$0e$1000S6_g01B8S6`!sH%Q48Q5ig01B_O2S6a!#^g%5YO2eO3S6bQ1iQ5\Q21Q5[!sx&S6cg01CES6dg01CaS6e!tz,feS6gQ6fQ6[!#e;'6h!u7,1w!u7$S6i!u:,DQ1BQ6]Q1wQ6^!s\,jO2Q1z!u3/kQ6`!sF%Q!ty+1w!ty&l!ty$D!s=$z!s=$O2S6mQ6dQ6e!s|,neS6oQ6n!#;78!zY-!{6%SO2S6p!z@&p!zc+!#`-'5Q5NQ5Mf=f0!#9%$012@S6qQ5MQ5dpB1!s5$rf>!#_v$6sQ5af8!s[&C!s[1t!s[$W!s['ufD!s[&vQ5Tf;!s[&H!s[1w!s[$Q!s['xfI!s[&yQ5Kfwp+030O1!$C723=!#`c5S6z!#=U'31!#=U+!s%>LQ5og01EES6{g01F1S6|!#^3$FZS6}!s1%GCS6~Q!s%=g01GbS70O!&?L$7!s,&2!s,%3O1S74O1S75!|r$76Q!t2$Q!t,$Q74O2S77!s:13O2S78!s:11O2!s1&6~Q!t;$2O3S79O3S7:O3O3g01HAS7;O2!uN%Q6{!sh15O2S7<!s:&78!s='0!so%=O3Q!sc%!#@}$O3S7>O3!#bK,HmS7?!sY$!s+,g01IKS7@Q10O1f:!sA/Q!#bx$8O2f:Q!sH&O4!s2/O4S7Af2!s['!sk>9!sk4!s>%6O2O4S7BO4O4f1Q!tm4!sM&!vn$C!t$,!t8+!sE%:!sl%D!tl%!sI85!sI%E!sI/!t547O2S7Ff4!ud9!up1O4S7G!#Dv&Q!#Dq9!s=9g01MES7H!#EL[wO2S7Ig01L;S7JQ6G!#EQ%O6S7KQ!#EN&!spA!#g7$RO2S7LQ7JQ!#gS%3\H!v4$I!sH'E!&I>&FO1S7M!|2$2O3!sE'!&MH'6O1S7NO1S7O!|5%PO3S7Q!th'8S7R!th+!#H?V!#H4%!tc+R!t4%S!#HD&7T!t,Bg01IiS7U!w<V!tC%HO2S7V!tT-!&Kf%2S7W!tT&!snA7Wg01JMS7X!w4%Q7V!sq-4Q!v]%Y!sy%ZO3S7[!v]'7S7\!uVEKWS7]!uVV!t[2EQ!xV$2S7^O3S7_!#LM/!sqG5{!zh&22!yB%}Q7V!uA+!xu`7PQ!{X/S7`!su`!uh%7OO2S7aQ5}g01LbS7b!s<$L!|~'VO2S7cO3!uy'!t@`!sy%tO2S7d!v8$a!s}g7SQ7JQ!u/&^Q7Z!t|+S7e!}/c7X!xn-!sr'!#4n9!|oX{!v#$!|TKQ!|O+!z#+1SO2!uh+O7O6O8!s$,S7f!s/%!#T4@i2X4__x!#@h$Xi2Y4__x!$Ov$Yi2Z4__x!#mZ$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x!sz%]i2^4__x8!s4$^i2_4__x9!s4$_i2`5__x1!#f^$`Q1!#@y?6ig01MiS7g!#Ed%7h!#F>$f3!#F='f:O2f9O2S7i!#F3'7j!#VO%7O2S7k!#E6$f7f3O2Q21!sc$f7f9!#M5$S7l!#m>%1Bf8!sY%m!sQ$!s9%3!~0$f!$]-$!tL%<!#Gv$7nQ1qf8Q1Uf7!|?$!sZ&tf9!sQ+=Q1Uf;f!&Y=$7o!#Gg$f8!#a8%qf9f:!tc%:Q1Bf9!xC%2O2Q!uj'!s+GS7p!sA8128!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0Q6jQ1z!#Q@'3;O2S7q!#Tf+mO2O1S7r!#FL-!&`B%D!#I=%bO2S7sQ1PfCfPf`fqp+02cp+02kp+02ofep,3HA0O!#Ye$!#Zo%i2a3Hcl!s3$!#yJ$!#Yr$Di2b2z!#{$$b!s+$!#Z>$C!s8-!#Zb$!#Zn$bi2c2H!z_%ci2d2H!zy%d!#[Z11!#[Z2!#KW5QO2S7t!#KW$7t!#KW'ei2e2H!#xf$ei2f2H!#[]$fi2g2H!#[Y$gi2h2H!}6%!u3%>!s+$?!ty-!#\iG!s+$!#\O~!#\O$6MQ6WQ5N!#U=~!#U=26YQ!#TsfQ6\Q6_Q6bQ6cQ!#Ro%hQ6kQ6lQ6mQ!#Q8FWQ!#Q--D!#Q-66qQ6rQ!#Pb,6tQ6uQ!#P>,6wQ6xQ!#Or0Q!#OMX!#L}+!#N@'!#N5'!#N&22O2Q79O3O3S7uO3!#M0&!#L~-!#I{0!#L4,!s+%C!#JX'4O2!#Ir$!#Kk<!#Lh,!#KJ%!#K-:7F!#Jp:!#J|4v!#J|XQ!#IyK{Q7JQ!#Hq/w!#>hB!#H4CQ!#E~CQ!#EyV!#E[%!#C4$YO2S7x!#EfH{!#ESQ!#D~a7x!t>$b!v~'cO3S7y!#Cgg!#D[$x!srJ!#C{h!#OJ-!s+%!&qG+2!#D?}7y!#D?T{!#D+;z!#D+F!#C|$!#Ct$!#Cl$!#Cd$!#C\$!#CT$!#CL$!#CD$!#C;G!#C&'1Q!#Bq-{Q7kQ!#BI'7mf5O2Q1qf3!#B8%!#B'$7Q1Uf5!#B'08O2Q!#Ap';!#Ap&Q1Uf9!sO$!#Ax'!#CX$!#ApQ|!#Apy7qQ!#AT0Q1P!#AW$7sQ1D!#AJ%r!#AJG!s+$!#AC/!s+$!#A=G!#A7$!#A1SWQ!#A#-!#;P%e!sM$!s+%!$?s$g!s+$!#@g~!#@gkdO4O4i2i2Hx!s9$ig01NFQ1YQ6VO2S7}e!#f_%ii2j1x!s1$jO6Q6MQ6OQ6Qf2Q!#sc-Q6Pf:f1!#sY'Q6LQ!#sM/Q6L!#GU+;!#sC5!#qL1!#qw,!#qL:!sI-!#qL&7~!#qL~!#qL@KO2S80O1S8!$%S,80O1O2S82!#CW~!#CWK!#I8&RO2S8!#Oe$Q83!#mi9!#CaPv!}g$!#lU5<!#lU684!#D-+0O!#D-U<Q7:!#id'!#DJ<7=!#D%+!#j3+85!#D3-!#fAC!#c=D!#;#W[!#X@Y7[Q7S!#X8,S86!#>#b5}Q7Z!#[s&8!#=f,f!#;~~!#;~@j!zs'Bf6f8O2S88f2!#:y$2Q1BQ88f7!#3I$S8!$`?%f9O2S8:Q!#UV~!#UV$:O2S8;!#5#+lO2O1S8<!#UV=aO2S8=!#UV$`fbfpp+02bp+02jp+02nfd!#;2~!#;2M!#3'&PO2S8>!#3'%>!#U=+!sW$!#;<~!#;<}MQ7~!#T}~!#T}581Q!#8L~!#8LMWQ!#8B-D!#8BlQ!#7ufu!#7N&!#7D0!#RaC!#QhD!#5vD!#5I-!#JI~!#JIA{Q89Q8:Q!#HT{8;Q!#4R0!#HT'8=!#HT$`fb!#bx$!#4H~!#4HZWQ!#4>-!#HT~!#HT~!#HT3Q!#H;,!s+$jO6!#[H$i2k2Hz!sS$ki2l2Hu!sF$li2m3Hrl!s3$m!v_?012?i2n3Hb!$pq$n!sSC!s+$0!sL+1!sL,12j000i2o3HB!vh%op,2h!$VK&i2p2D!s>%pi2q4Hbfs!s4$qi2r6Henvs!$eu$ri2s2_!$d3$si2t5Henv!tL%t!tF'11!xz8?i2u3_H!#q9$!v%%a!ty7!ut1v3_H!#qz$v!sSEw3_H!wQ%w!sSEx3_H!$g}$x!sSEy3_!$g+%y!sSC!v:%!syEz4Henv!s4$z!vYC!w6'{!wR$E!sj%{!t2?!w7%|3Lcs!sS$|i2}3Lck!s3$}!z4E~3Lcf!s3$~!~BB?i303LcwpB0130i315Lcsep!s5$1!t7D326Labove!sV$2!sVE35Lmono!sU$3!sUE46Ltran!u{$34!sVE55Lref!}S$35!sUE64Lloc!sT$6!sTE74Lpo!v8%7!sTE85Lpush!sU$8!yfD394Lown!sT$9!sTE:5Lperm!sU$:!sUE;5Ls!xC';!sUE<4Lst!z&$3<!sTE=3Lmi!sS$=!{9D3>3HA!v2%>i3?3LRT!s3$?!vnE@3LOW!sS$@!tbEA5USP16!sU$A!sUEB3SPH!sS$B!sSEC2LO!sR$C!sRED3LOS!sS$D!sS'!#6^;3E2Hb!sR$Ef0O1Q1fg01Odp,2hbf0O2Q1]!$lW&\!$id-2AQ!'V\2!tM$!$O;$!$j<Ef!$hE'!'YA+!'Xu'?Q!'Xh4!s`$!$HK$!'${7!$lG+S8?Q2C!$j08f4Q1\f!$}v$Q!'Y509!%Vf-Q1iQ!sm$!s/&!sN-!$m?,!$`H-!tc8>!$n+6f=!sh,Q6MQ2FQ2Gf:f5O1f0!$sz%!s+%s!z`200120!x--o!wn'6pB213E!x7,i3F1si3G1ei3H1n!sh$13F01021113G1113H!s[$FQ!'hm%5O3e!tD$oi3I3Hh'!st$Ii3J2MU!s2$Ji3K4STKf!s4$Ki3L4Hi!#:-$3Li3M3ac!#5-$Mi3N2g!sg%Ni3O1g!s1$Oi3P2m!s=%Pi3Q1!#3R$Qi3R2!'gE$3Ri3S3Σ!sJ%Si3T3lv!#7/$Ti3U3cr!s3%Uo").
Qed.

(** BRK: the loop left with [left <> 0] bytes still wanted and [acc] delivered: past := 1 when eof is set, and the
    return of [zlen acc] (the model's [pr_fin14]).  B: [got] in s1, the shadow base in s7. *)
Lemma grA_brk : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frM j0 j8 w16 w24 w32 w40 w48 j56) -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
                 (wz SHB) x8 x9 x10 x11 t3 t4 t5 t6) F (wz GRB_BRK) fc None m (seg_rom bsegs))) cf ->
  0 < left -> zlen acc <= len0 -> grBA m g acc -> gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (mret (pr_fin14 (g, acc, left))) st grQ cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3
         x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 F fc cf Hcrs Hlvs Hinv FR HM' HA Hl Hzl HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as STKf. unfold grB_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -240 + Z.of_nat 240) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (_ & _ & _ & Heof & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof; lia).
  unfold pr_fin14. cbn [fst snd].
  replace (negb (left =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; clear - Hl; lia).
  cbn [andb].
  destruct (Z.eq_dec (g_eof g) 0) as [E0|N0].
  - (* eof clear: the return *)
    replace (negb (g_eof g =? 0)) with false by (rewrite E0; reflexivity). cbv iota.
    rewrite E0 in GH.
    eapply (grK_exit crs lvs Σ' PM' mo' st m g g acc [] (fun m' => m' = m) F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-. first [eapply (grB_wbrk_ret RT AF) | eapply (grB_wbrk_ret RT) | eapply grB_wbrk_ret];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact STK | exact GH | reflexivity | exact MI | lia | exact 0].
    + intros x _. exact I.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' [] lo ART' LOW' MU' WM'). apply wclient_nil.
    + intros m' -> _ _ _. exact Hgf.
    + exact Her.
    + exact Hm.
    + exact Hrok.
    + reflexivity.
    + exact Hused.
    + exact Hzl.
    + exact Hfrom.
    + intros m' MU' WM'. exact (grK_ba_out m m' g acc [] HBA Hzl MU' WM' (fun _ => I)).
    + exact Hfc.
  - (* eof set: past := 1, the return *)
    replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N0).
    cbv iota.
    eapply (grK_exit crs lvs Σ' PM' mo' st m g (set_past 1 g) acc [(A, A + 136)] _ F fc _ cf Hcrs Hlvs Hinv STKf HM' HA).
    + intros ms <-. first [eapply (grB_wbrk_past RT AF) | eapply (grB_wbrk_past RT) | eapply grB_wbrk_past];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact N0 | exact Heofr | exact MI | lia
              | exact 0].
    + intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
      rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ' m m' _ lo ART' LOW' MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
      split; [exact INA| lia].
    + intros m' GH1 MU1 WM1 MI1. cbv beta in GH1.
      assert (Hinv1 : grI crs lvs Σ' st m' (set_past 1 g)).
      { eapply (grK_head_move crs lvs Σ' st m m' g (set_past 1 g) nxt nxt inp outp start (g_skip g) (g_skip g) ni no ti
                  to (g_how g) (g_eof g) (g_past g) 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng
                  Hfile L16 MU1 WM1 MI1); [ | | reflexivity ..| | ].
        - change (msg_addr addr (set_past 1 g)) with (msg_addr addr g).
          cbn [set_past g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level g_strategy g_err x_have x_pos].
          exact GH1.
        - exact (sk_past_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                   Hfields Hm).
        - exact (sk_past_ok g Hgok).
        - exact (sk_past_er g Her). }
      destruct Hinv1 as (_ & _ & Hgf1 & _). exact Hgf1.
    + exact (sk_past_er g Her).
    + exact Hm.
    + exact (sk_rd_same rd_eof g (set_past 1 g) st Hrok eq_refl eq_refl).
    + reflexivity.
    + exact Hused.
    + exact Hzl.
    + exact Hfrom.
    + intros m' MU' WM'. apply (grK_ba_out m m' g acc [(A, A + 136)] HBA Hzl MU' WM').
      intros Hb. pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
      cbn [disjoint_from]. split; [clear - DA; lia| exact I].
    + exact Hfc.
Qed.

(** LE (out empty, the request n = left at sp + 132) at the end of the input (x.have = 0, eof set; avail_in is 0 by
    [gz_er]), any fuel: inside a gzip member with no error yet, gz_error(state, Z_BUF_ERROR, "unexpected end of
    file") by its contract; then BRK. *)
Lemma grA_arm_end : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_LE) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> 0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hl Hzl HBA Hused Hfrom Hfc.
  destruct n as [|n].
  { cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  assert (Heofr : - 2 ^ 31 <= g_eof g < 2 ^ 31) by (clear - Heof1; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hcrs : crs <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hlvs : (lvs <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  assert (FRM : rw_cells bsegs m (usp + -240) (frM j0 (le4 (wz left)) w16 w24 w32 w40 w48 j56))
    by (eapply grB_frN_frM; exact FR).
  (* no gz_error to raise: BRK *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st
                 (fun g' s' c' => implMA (mret (g', acc, left)) s'
                                    (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' grQ c'') c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-.
      first [eapply (grB_wl_end_go RT AF) with (P := fun m' => m' = m) | eapply (grB_wl_end_go RT) with (P := fun m' => m' = m)
            | eapply grB_wl_end_go with (P := fun m' => m' = m)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | reflexivity | exact Hl | exact He
              | exact Heofr | exact Hhowr | exact Ok18i | exact Hne | exact MI | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HB & HA1). clear HA1x.
    destruct HB as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' & x5' &
                    x6' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 &
                    k56 & -> & FR1 & ST1 & -> & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta. apply (implMA_retF nstep). cbv beta.
    exact (grA_brk crs lvs Σ' PM' mo' st m g acc left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3'
             a4' a5' a6' a7' x2' x3' x4' x5' x6' x8' x9' x10' x11' t3' t4' t5' t6' F fc c1 Hcrs Hlvs Hinv FR1 HM' HA1 Hl0
             Hzl HBA Hused Hfrom Hfc). }
  eapply grm14_end; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                              | exact Eain].
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to BRK *)
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. first [eapply (grB_wl_end_err RT AF) | eapply (grB_wl_end_err RT) | eapply grB_wl_end_err];
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact FR | exact GH | exact Hzs0 | exact Hl | exact He | exact Heofr | exact MI | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  eapply (grK_err crs lvs Σ' PM' mo' g st m acc GRB_BRK t0 t1 t2 (wz A) (wz (zlen acc)) a3' a4' a5' a6' a7'
            (wz (A ≫ 3 + SHB)) (wz left) (wz (A + 120)) (wz (A + 72)) (wz (A + 8)) (wz SHB) (wz 4294967295)
            (wz (A + 16)) x10 (wz (Bf + zlen acc)) t3 t4 t5 t6 F fc c2 _ Hbc Hbl Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg
            ltac:(unfold GRB_BRK; lia) ltac:(unfold GRB_BRK; reflexivity) HA2).
  intros e' mg st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2 HA3.
  apply (implMA_retF nstep). cbv beta.
  assert (FR2 : rw_cells bsegs m2 (usp + -240) (frM j0 (le4 (wz left)) w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FRM). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  exact (grA_brk (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2
           (PDecomp.pd_ge g 0 e' mg) acc left j0 (le4 (wz left)) w16 w24 w32 w40 w48 j56 (wz GRB_BRK) v0 v1 v2
           e0 e1 e2 e3 e4 e5 e6 e7 (wz (A ≫ 3 + SHB)) (wz left) (wz (A + 120)) (wz (A + 72)) (wz (A + 8))
           (wz 4294967295) (wz (A + 16)) x10 (wz (Bf + zlen acc)) v3 v4 v5 v6 F2 fc2 cf2 Hbc Hbl Hinv2 FR2
           mat_stable_true HA3 Hl0 Hzl HBA2 Hused Hfrom Hfc2).
Qed.

Lemma grB_head : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frM j0 j8 w16 w24 w32 w40 w48 j56) -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> 0 < left < 2 ^ 31 -> grBA m g acc ->
  (forall (m1 : mem) (a1' : word) (c1 : config),
     grI crs lvs Σ' st m1 g -> rw_cells bsegs m1 (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left) -> grBA m1 g acc ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR xra t0 t1 t2 (wz left) a1' a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
                F (wz GRB_LE) fc None m1 (seg_rom bsegs))) c1 ->
     implMA act st Q c1) ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf T act Q Hinv FR HM' HA Eh0 Hl HBA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as STKf. unfold grB_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -240 + Z.of_nat 240) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. pose proof Hgf as [[Hfile _] _]. rewrite <- Hfile in H.
    exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  rewrite Eh0 in GH.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-.
    first [eapply (grB_wl_head RT AF) with (P := fun m' => gzh st m' A (Some g))
          | eapply (grB_wl_head RT) with (P := fun m' => gzh st m' A (Some g))
          | eapply grB_wl_head with (P := fun m' => gzh st m' A (Some g))];
      first [exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hgf | exact Hl | exact MI
            | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | (intros m' MU' WM' Hg';
               apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hg'
                        (proj1 (pf_api_read g Her Hm g eq_refl)));
               apply (disj_all_keeps bsegs _ _ m m' MU' WM'); unfold disj_all; refine (Forall_impl _ _ Hbelow);
               intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I])
            | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HMs & HA1). clear HA1x.
  destruct HMs as (a1' & m1 & -> & FR1 & ST1 & Hgf1 & MU1 & WM1 & MI1).
  destruct (grK_frw crs lvs Σ' st m m1 g acc Hinv STKf MU1 WM1 MI1 HBA) as [Hinv1 HBA1].
  exact (HK m1 a1' c1 Hinv1 FR1 HBA1 HA1).
Qed.

Lemma grB_l_end : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> 0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hl Hzl HBA Hused Hfrom Hfc.
  eapply (grB_head crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
            a7 x10 t3 t4 t5 t6 F fc cf _ _ Hinv FR HM' HA Eh0 Hl HBA).
  intros m1 a1' c1 Hinv1 FR1 HBA1 HA1.
  exact (grA_arm_end n crs lvs Σ' PM' mo' g st m1 acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1' a2 a3 a4 a5 a6
           a7 x10 t3 t4 t5 t6 F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Eh0 He Hl Hzl HBA1 Hused Hfrom Hfc).
Qed.

(** The copy loop from its head L, with [acc] delivered and [left] bytes still wanted, with [n] fuel: gz_read's
    post, by the model's [pr_fin14].  Budget: one gz_fetch or one gz_decomp, then one gz_error. *)
Definition grML (n : nat) : Prop :=
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_L) fc None m (seg_rom bsegs))) cf ->
  0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.

(** LE with eof clear, how = LOOK or fewer bytes wanted than twice the buffer: gz_fetch by its contract (on the empty
    file it leaves out empty); -1 is BRK, 0 comes with eof set: L again at the end of the input. *)
Lemma grA_arm_fetch : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_LE) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> (g_how g = LOOK \/ left < g_size g * 2) ->
  0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Hsel Hl Hzl HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & Hgok & _ & Ehw & Eef & _ & _).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  assert (Hhowr : - 2 ^ 31 <= g_how g < 2 ^ 31) by (clear - Ehow; unfold LOOK, GZIP in Ehow; lia).
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by (clear - Hsize Hwant; lia).
  rewrite Eh0, He0 in GH.
  eapply grm14_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Hl
                                | exact Eh0 | exact He0 | exact Hsel].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. destruct (Z.eq_dec (g_how g) LOOK) as [Ehl|Nhl].
    - rewrite Ehl in GH.
      first [eapply (grB_wl_tofetch_look RT AF) | eapply (grB_wl_tofetch_look RT) | eapply grB_wl_tofetch_look];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact MI | lia | exact 0].
    - assert (Hls : left < g_size g * 2) by (destruct Hsel as [E|E]; [exfalso; exact (Nhl E)| exact E]).
      first [eapply (grB_wl_tofetch_small RT AF) | eapply (grB_wl_tofetch_small RT) | eapply grB_wl_tofetch_small];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact Nhl | exact Hhowr | exact Hsz30 | exact Hls
              | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & ->) & HA1).
  clear HA1x.
  eapply (grK_fcall crs lvs Σ' PM' mo' st m g (wz GRB_RF) t0 t1 t2 (wz A) (wz (zlen acc))
            a1' a2' a3' a4' a5' a6' a7' (wz (A ≫ 3 + SHB)) (wz left) (wz (A + 120)) (wz (A + 72)) (wz (A + 8)) (wz SHB)
            (wz 4294967295) (wz (A + 16)) x10 (wz (Bf + zlen acc)) t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc
            HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GRB_RF; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells bsegs m2 (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -240)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g g1 acc Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hused1 : gz_used g1 <= gz_used g0 + zlen acc) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  assert (Hinv2 : grI (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hclb (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (grK_rel st2 m2 g1 Hgf2 Hm1) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 &
    past1 & rst1 & ao1 & pad01 & pad11 & p11 & p21 & GH1 & _ & _ & _ & _ & _ & _ & Hfile1 & _).
  rewrite Hh1 in GH1.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfile1 in H. exact H. }
  assert (Hbe : crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  assert (Hcx : crs + cr_of FGz_fetch <= cr_of FGz_read) by exact Hbcf.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-.
      first [eapply (grB_wf_more RT AF) with (P := fun m' => m' = m2) | eapply (grB_wf_more RT) with (P := fun m' => m' = m2)
            | eapply grB_wf_more with (P := fun m' => m' = m2)];
        first [exact FR2 | exact STK2 | reflexivity | exact Hl | exact MI2 | exact HA0 | exact HA8 | exact HAh
              | exact HAlo' | exact LOS | exact LO | exact SPH | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA3). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x103 & t33 & t43 & t53 &
                     t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (grB_l_end n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x103 t33 t43 t53
             t63 FF2 fc2 c3 Hbe Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Hh1 Heof1 Hl Hzl HBA2 Hused1 Hfrom1
             Hfc2).
  - (* -1 with nothing in out: BRK *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Hh1; reflexivity). cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-.
      first [eapply (grB_wf_fail RT AF) with (P := fun m' => m' = m2) | eapply (grB_wf_fail RT) with (P := fun m' => m' = m2)
            | eapply grB_wf_fail with (P := fun m' => m' = m2)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact INA2 | exact FR2 | exact STK2 | exact GH1 | reflexivity | exact Hl | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA3). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4' &
                    x5' & x6' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 &
                    v48 & k56 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4'
             x5' x6' x8' x9' x10' x11' t3' t4' t5' t6' FF2 fc2 c3 Hcx Hblf Hinv2 FR3 mat_stable_true HA3 Hl0 Hzl HBA2
             Hused1 Hfrom1 Hfc2).
Qed.

(** LE with eof clear on a gzip handle, at least twice the buffer wanted: avail_out := left, next_out := buf,
    gz_decomp by its contract (on the empty file it produces nothing); -1 is BRK, 0 comes with eof set: L again at the
    end of the input.  B: gz_decomp's return stores n := x.have at sp + 132 beside x.have := 0. *)
Lemma grA_arm_decomp : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_LE) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> g_how g = GZIP -> g_size g * 2 <= left ->
  0 < left < 2 ^ 31 -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Ehg Hsz Hl Hacc HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as STKf. unfold grB_frN in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -240 + Z.of_nat 240) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hzl : zlen acc <= len0) by (clear - Hacc Hl; lia).
  assert (Hl0 : 0 < left) by (clear - Hl; lia).
  assert (Hbcd : crs + cr_of FGz_decomp <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hbld : (lvs + lv_of FGz_decomp <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  assert (Hsz30 : 0 <= g_size g < 2 ^ 30) by (clear - Hsize Hwant; lia).
  assert (Hbp : 0 <= Bf + zlen acc < 2 ^ 63).
  { destruct (Bool.bool_dec hb true) as [Hb|Hb].
    - destruct (HbE Hb) as (HBf0 & HBfh & _). clear - HBf0 HBfh Hzacc Hacc Hl. lia.
    - apply Bool.not_true_is_false in Hb. unfold grBA in HBA. rewrite Hb in HBA. destruct HBA as [_ Ea].
      rewrite Ea. change (zlen (@nil Z)) with 0. clear - HBf63. lia. }
  rewrite Eh0, He0, Ehg in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  eapply grm14_decomp; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Hl
                                 | exact Eh0 | exact He0 | exact Ehg | exact Hsz].
  (* the two stores, to gz_decomp's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. first [eapply (grB_wl_todecomp RT AF) | eapply (grB_wl_todecomp RT) | eapply grB_wl_todecomp];
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact Hl | exact Hsz30
            | exact Hsz | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x)
    as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & m1 & -> & FR1 & ST1 & GH1 & ZS1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  (* the handle gz_decomp gets *)
  assert (Hinv1 : grI crs lvs Σ' st m1 (set_aout left g)).
  { eapply (grK_zs_move crs lvs Σ' st m m1 g left (Bf + zlen acc) nxt inp outp start skip ni no ti to (g_how g)
              (g_eof g) past rst ao pad0 pad1 p1 p2 Hinv STKf Hfields Hmem Hz Hdisj Hrng Hfile L16
              ltac:(clear - Hl; lia) MU1 WM1 MI1).
    - rewrite Eh0, He0, Ehg. exact GH1.
    - unfold GZ_OFF_STRM. exact ZS1. }
  assert (HBA1 : grBA m1 (set_aout left g) acc).
  { apply (grK_ba_head crs lvs Σ' st m m1 g (set_aout left g) acc Hinv); [| intros _; exact Eh0| exact HBA].
    eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [clear - Hx; lia| exact I]. }
  assert (Hcz : rw_cells bsegs m1 (A + GZ_OFF_STRM + 24) [C8 (wz (Bf + zlen acc)); C4 (wz (s_aout (g_strm (set_aout left g))))]).
  { change (s_aout (g_strm (set_aout left g))) with left. unfold GZ_OFF_STRM.
    exact (PGzfetchB.gfA_zs_out m1 _ _ _ _ _ _ _ _ _ ZS1). }
  eapply (grK_dcall crs lvs Σ' PM' mo' (set_aout left g) st m1 acc (Bf + zlen acc) GRB_RD t0 t1 t2 (wz A)
            (wz (zlen acc)) a1' a2' a3' a4' a5' a6' a7' (wz (A ≫ 3 + SHB)) (wz left) (wz (A + 120)) (wz (A + 72))
            (wz (A + 8)) (wz SHB) (wz 4294967295) (wz (A + 16)) x10 (wz (Bf + zlen acc)) t3 t4 t5 t6 F fc c1 _
            Hbcd Hbld Hinv1 HBA1 HM' HFD Hfc Ehg Eh0 ltac:(change (s_aout (g_strm (set_aout left g))) with left; clear - Hl; lia)
            Hbp Hcz ltac:(unfold GRB_RD; lia) ltac:(unfold GRB_RD; reflexivity) HA1).
  intros g1 r1 st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hpos1 Heofr KAB Hfc2 STK2 MI2
         HA3.
  cbv beta. cbn [fst snd].
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  rewrite (grA_dec0 g1 Hh1). rewrite Hh1, Z.sub_0_r, app_nil_r.
  assert (FR2 : rw_cells bsegs m2 (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 left)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as STKf2. unfold grB_frN in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -240 + Z.of_nat 240) with usp in STKf2 by lia.
  assert (Hused1 : gz_used g1 <= gz_used g0 + zlen acc).
  { rewrite (same_pos_used (set_aout left g) g1 Hpos1). exact Hused. }
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  pose proof Hinv2 as (Henv2 & _ & Hgf2 & Her2 & Hm2 & Hrok2 & _ & ART2 & _ & SP2 & _).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  destruct (grK_rel st2 m2 g1 Hgf2 Hm2) as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 &
    past1 & rst1 & ao1 & pad01 & pad11 & p11 & p21 & GHb & Hzsb & Hfieldsb & Hmemb & Hzb & Hdisjb & Hrngb & Hfileb &
    Hgokb & L16b & _).
  pose proof Hgokb as (_ & _ & Ok3b & _).
  rewrite Hh1 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  assert (Hpr : - 2 ^ 62 <= x_pos (g_x g1) <= 2 ^ 62) by (clear - Ok3b; unfold POS_MAX in Ok3b; lia).
  assert (Hgr : 0 <= zlen acc < 2 ^ 31) by (clear - Hzacc Hzl Hlen0; lia).
  assert (Hlh : 0 <= 0 < left) by (clear - Hl; lia).
  (* the head rewritten with the same values (x.have := 0, x.pos += 0) and n := 0 in the frame: the invariant and the
     buffer after it *)
  assert (Hpd : forall m3 : mem, munch [(A, A + 136); (usp - 240, usp)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
            rw_cells bsegs m3 A
              (gunA_hd 0 nxt1 (x_pos (g_x g1) + 0) GZ_READ (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                 inp1 outp1 (g_direct g1) (g_junk g1) how1 (g_again g1) start1 eof1 past1 (g_level g1) (g_strategy g1)
                 rst1 skip1 (g_err g1) (msg_addr addr g1) (firstn 4 pad01) (firstn 4 (skipn 12 pad01)) pad11) ->
            grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m3 g1 /\ grBA m3 g1 acc).
  { intros m3 MU3 WM3 MI3 GH3. rewrite Z.add_0_r in GH3. split.
    - eapply (grK_head_move2 (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 nxt1 nxt1 inp1 outp1
                start1 skip1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 past1 rst1 ao1 pad01 pad11 p11 p21 Hinv2 STKf2 Hzsb
                Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb L16b MU3 WM3 MI3);
        [rewrite Hh1; exact GH3| exact Hfieldsb| reflexivity ..| exact Hgokb| exact Her2].
    - exact (grK_ba_head2 (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 acc Hinv2 STKf2 MU3
               (fun _ => Hh1) HBA2). }
  assert (Hbe : crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  assert (Hbe' : crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, at the end of the input *)
    replace ((left =? 0) || (0 =? -1)) with false
      by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; clear - Hl; lia| reflexivity]).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-.
      first [eapply (grB_wd_more RT AF) with (h := 0) | eapply (grB_wd_more RT) with (h := 0)
            | eapply grB_wd_more with (h := 0)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact Hbp | reflexivity | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA4). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x103 & t33 & t43 & t53 &
                     t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.sub_0_r, !Z.add_0_r in HA4.
    assert (Hbe2 : crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
    exact (grB_l_end n (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2
             m3 acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x103 t33
             t43 t53 t63 F2 fc2 c3 Hbe2 Hbl Hinv3 FR3 mat_stable_true fdfs_only_true HA4 Hh1 Heof1 Hl Hzl HBA3 Hused1
             Hfrom1 Hfc2).
  - (* -1: BRK *)
    replace ((left =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
    cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-.
      first [eapply (grB_wd_brk RT AF) with (h := 0) | eapply (grB_wd_brk RT) with (h := 0)
            | eapply grB_wd_brk with (h := 0)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact Hbp | reflexivity | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA4). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4' &
                    x5' & x6' & x8' & x9' & x10' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 &
                    v48 & k56 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.add_0_r in HA4.
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m3 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4'
             x5' x6' x8' x9' x10' x11' t3' t4' t5' t6' F2 fc2 c3 Hbcd Hbld Hinv3 FR3 mat_stable_true HA4 Hl0 Hzl HBA3
             Hused1 Hfrom1 Hfc2).
Qed.

(** __asan_memcpy returned (RC) with [k] bytes of out copied behind [acc0] ([accN] now in the caller's buffer; the
    request [k] at sp + 132): x.next, x.have and x.pos stepped; no more wanted: the return; an error set (a deferred
    one): BRK; else L again. *)
Lemma grA_cpy_tail : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (acc0 accN : list Z) (rest : list byte) (k nxt left : Z) (op : ptr) (j0 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -240) (frN j0 w16 w24 w32 w40 w48 j56 k) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRB_RC) u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((A + 8) ≫ 3 + SHB)) u3 u4 u5 u6 (Bf + zlen acc0) left
                 (zlen acc0))
             F (wz GRB_RC) fc None m (seg_rom bsegs))) cf ->
  b_ptr (g_out g) = Some op -> nxt = addr op + x_next (g_x g) -> x_have (g_x g) <> 0 ->
  0 < k <= x_have (g_x g) -> k <= left -> zlen accN = zlen acc0 + k -> zlen acc0 + left = len0 ->
  u8arr bsegs m Bf (gz_bytes accN) -> Z.of_nat (length rest) = len0 - zlen accN -> u8arr bsegs m (Bf + zlen accN) rest ->
  gz_used g <= gz_used g0 + zlen acc0 -> grFrom g -> frm0 fc ->
  implMA (if (left - k =? 0) || negb (g_err g =? Z_OK)
          then mret (pr_upd g k, accN, left - k)
          else gz_read_loop gops gfuel n (pr_upd g k) (left - k) accN)
    st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#\9wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp'2p'3p'4p'5p'6p'7g000NS10g04X4f0O1g0000S11Q10g000mp,2RTO1g01PIS12p-0pB1000Q12p,2Stg002HS13g002kS14g003IS15Q!s%1g003nS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004SS1>Q13Q14Q18!s\%?O1!tJ%S1@g0055p,3ptrp,2DSp,2ISO3S1Ag006RS1BQ11O1Q!s-/?O1S1CQ11!s%%!sd%Q1CQ1=!s%1!s85!s%?g01Q?Q!up$>1S1D!ug$!u_&EO1Q1=O2!u@':O1!vj$QkS1Fg00QWS1Gg00=6S1HQ1HfWp,5cr_ofg00]DS1IO1O2!s:-^gS1J!s:2UfS1KO1O2Q1GQ!sm%X!sE-`JS1L!sY/Q!sh1Q!sc%g00STS1Mg00SnS1NQ1N!sm$lv!sJ$!tW'!s5&J!s51!tM&MQ!s^%Y!s@,L!s^Eg00?6S1Og00?PS1Pp,2hbg00EmS1QO3S1Rg0072S1Sf\f[fZfWfVfUO6g01T9S1Tg00IUS1UfWQ1Hg01>GS1VQ1<p,2spO2S1Wg01UWS1X!zS1D!s%'!ws&YO1S1ZO1S1[!s7%\O1S1]O1S1^O2S1_g01V5S1`p,4addrg00;YS1a!zE3p,2g0O4O1S1bp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fNfMfLfKfJfIfHfROFO4g01WYf[!yb$Y:f\!s/$Z[S1c!}f$f^g01\7S1df]f\O2Q1Og01]QS1eg01^XS1fg01`2S1gg01aLS1hQ1<g01b2O2S1iQ!s6$Q1_O2S1jp,2gpp,2tp!tQ%!sD'bO2S1k!s4%g00MmS1lQ11fXO2S1mO2fGfFfEfDfCfBfAf@!s^'Hg01cUS1nQ1bg00=SS1o!wN/pO2g01d5S1qO!t^$r!s`%fSO2!sj+Q1bQ1oQ1\O1!sK%s!sA4!xW/7O1S1tO1!s$&!sX$u!sX48O1S1vO2S1wO2S1x!sG'qO2S1y!s4'o!yQ-!s%n!z8$zO1S1{!tv+!s$+S1|!s;5!s$62S1}!uM49O1S1~!uk$20!sD-nQ1wQ1pO2Q!w0&21!sD+p,2BfQ1mO2O2f?f>f=f<OOf;Q1if:g018eS22Q1=O1S23fZg01g3S24Q1UO1O7O2f9O5Q1OQ1>!|,%O1g04Y`S2!#7\%g04[<S26!|K3fZO4O2g02YSS27!sD%fSO2O3!st$1fV!tk$!}7$fT!s|$\XS28g00AmS29!sv4[O4!x_$3g00FmS2:!sn%g00@PS2;Q!sY6\O4O1g00CGS2<O3!s2$G`S2=g00e7S2>Q2<fYO2Q1GfYQ!sj9]!tE&!sK$ZfX!};$Q11Q!|2%]O2!wI$!s3$^O2f[!uY,!s?,_O2fZO2p,4len0!u9$H;S2?Q1Ufb!wh$g00K2S2@f_O1O4!uQ+LPS2Ag00M0S2BQ1?f_O2!u=$MPS2C!sv&!t3&`O2!tJ$!s}%d!xj,!sD$a!xo$`O4Q1Gg00mmS2D!uc4dO4Q1HQ!s@5!#5a%S2E!su&c!t;$2g04^5S2Ffe!x0$_cfGO1g020CQ2=Q1G!}v1!s%_!||;5Q!|`J!s$@S2Gp,2loO2S2H!u1%!s6$Q2CQ1W!u<$]O1S2IO2S2JO2S2K!uW'H!sG$~!{R$24S2LO2S2M!sD$!x3&gaS2N!sL'S2OQ2<O3S2P!sh&2Cg023VS2Qp,2RTp,2ΣO2S2Rg0254S2SO2!tj+T!tD+!s9$g026UO2Q!ta%UQ2>!#656zO1S2V!u_'WO2S2Xg00eSS2Y!sP'!#7Y$2Z!#5l0E!v>,[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2Q2=Q2HQ2bg01kfS2cQ1Ug01mDS2dp,5nstepg01naS2e!#EM&:YS2fQ2fQ1A!#Cm&O2S2gQ1!s-$hQ1Pg04a;Q2d!sY$Q2hO3S2ig04bUS2jg04c2S2kQ2CfcfeO2S2lQ2<!z[$cOS2mQ2kg04cmS2n!{X4iO4g04eIS2oO2!#@S$4fdS2p!t9'g00;9S2qQ!t_$Q2q!tu-g04h@S2r!s|5feO5S2sfgO4Q2lO4O3g04ibS2tg01R`S2u!t-$O1!|w54gopsp,5gfuelfrQ2sQ2lfgO:n010!s#$20000fkQ2h!ts%1FQ!w/$Q!w&,Q!v}&Q2gQ!uB+gg04kES2v!t~42O4O3f1g04ljS2wf0O:i202c'pB0120i212s!s2%1i221x!s1$2S2xfIO:f0!xa%!xj$KQ2a!t\>hQ1PQ2iQ2jQ!ww%gfiO2S2y!ww$Q!wr$Q!wm6mO4Q!wh'!uG,hQ!w^9Q!wY6mfiO5S2zfkO4Q2yO4O3Q2tQ!wOLvQ2zQ2yfk!wO4oQ2xfM!u~%!uu%=Q2MQ2`!u~OkfmO2S2{!u~Bq!u~dqfmO5S2|foO4Q2{!u~TzQ2|Q2{fo!u~4sQ2xfQ!u~%!uu%=Q2PQ2_!u~OofqO2S2}!u~Bu!u~dufqO5S2~fsO4Q2}!u~T~Q2~Q2}fs!u~4wQ2xfU!u~%!uu%=Q2TQ2^!u~OsfuO2S30!u~By!u~dyfuO5S31fwO4Q30!u~Sp+01CQ31Q30fw!v%4{Q2xfY!v%%!ux%=Q2UQ2]!v%OwfyO2S32!v%B}!v%d}fyO5S33f{O4Q32!v%WGQ33Q32f{!v%3p+01@Q2xf]!v+%UQ2]p,5Hlawsg0285Q1U!t5$!t3+Cl!#GD%p,3envp,5framep,6clientO8Q2=g029W!sa83envO5S34!sL%;<!sL@5!sL%<]!tR@O!sM&>D!sp:!t;&?f!uDKO7!sX%AM!sXCO6!sP%Bo!u?>!sI%DP!sI<!tF+!st&F9!sN&!sH$!sB&3!sB%Ga!sB=IJ!sB=K2!sB=L[!v5B!xK'6g02NC!u>D!sW,7!#H_$!s$3S36O2S37!}#O|f~O2S38!}#A!~X$!}&c!sk$f~O5S39p+01AO4Q38!}0WLQ39Q38!sk%!}36EQ2xfb!}3$34Q37Q2=Q35Q36!v8N!t'$!un%2S3:!v>EG!v>gG!t@%5S3;!u?$O4Q3:!vAWPQ3;Q3:!sk%!vA6IQ2xff!vA%5Q36p,4HresQ2=Q1Mp,5fk!#ax&!s3,KO1O2S3<!sK3J!sK6=!sK3L!sK6>!#M+&<!#c^+I!sA%?!sA6J!sA%@!sA6L!sA%A!#MI'Q1Hp,7skip_cr!t+2!#e&@S3B!slC!#epES3!#Rt$!#e4%!sl'lv!#et1S3D!#e?1S3E!#eB1S3F!so@!us&G!so4H!so4IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3R!|F$<Q3Q!|FRFp+01HO2S3S!|FEL!|FgL!t@%5S3Tp+01JO4Q3S!|FWUQ3TQ3!sz$J!|F7NQ2xfk!|F%!v8%=Q3=Q3P!vARJ!uq%2S3U!vAEP!vAgP!t@%5S3V!u?$O4Q3U!vAWYQ3VQ3U!sk%!vA6RQ2xfo!vA%!v8%=Q3>Q3O!vARN!uq%2S3W!vAET!vAg!yR$PO5S3X!u?$O4Q3W!vAW]Q3XQ3W!sk%!vA6VQ2xfs!vA%!v8%=Q3?Q3N!vARR!uq%2S3Y!vAEX!vAg!v7$TO5S3Z!u?$O4Q3Y!vAWaQ3ZQ3Y!sk%!vA6ZQ2xfw!vA%!v8%=Q3@Q3M!vAR!{S$XO2S3[!vAE\!vAg\!t@%5S3!s0$ZO4Q3[!vAWeQ3\Q3[!sk%!vA6^Q2xf{!vA%!v8%=Q3AQ3L!vAR!x8$\O2S3]!vAE`!vAg`!t@%5S3^!u?$O4Q3]!vAWiQ3^Q3]!sk%!vA6bQ2xp+01@!vD%!v;%=Q3BQ3K!vDR!tx$`O2S3_!vDEd!vDgd!t@%5S3!vN$bO4Q3_!vDWmQ3`Q3_!sk%!vD6f!vD&D!vD%!v;%=Q3CQ3J!vDRb!ut%2S3a!vDEh!vDgh!t@%5S3!tJ$fO4Q3a!vDV21Q3bQ3a!sk%!vD6j!vD&H!vD%!v;%=Q3FQ3I!vDRf!ut%2S3c!vDEl!vDg!xv$hO5S3!yl$jO4Q3c!vDW5Q3dQ3c!sk%!vD6n!vD&L!vD%FQ3Ip+01IQ1Sp+026!sj$p+024!w:$p+02!s^$o!#TU&VOS3!vZ%!t\+!#S@37cl_livep,9cl_frames!#p_$!t+$,1cp+022!t0$g02X2S3f!uR57dblocksp,7i!s0%Q27Q1A!tb$O2S3gO6S3hQ1jp,2tp!#qO$@Q2=!#T@+1cp,2sE!t<%,2m!s0$1p,2spQ1PQ1BQ2fQ11Q11O2S3iO1!$/N&:9S3jQ3i!x'$!$4H$2Bf!#wn&!#y3&2S3kO4g02]KS3lO3Q3li232hbn01123!w>'S3m!#YS&_1S3n!#VI3!x=,!vd&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vF5!v|,Q1bQ3gOB!tL%`PS3o!tD3Q3gO4Q!#uz+2b6S3p!zc620!ub$cSS3q!#Y;&e1S3r!uC:6rd_eofQ3g!t^$!uy$Q1R!#Xv'!xv'3!wV$!vw05!$:o%!t2$fWS3!yU/+021!tN$!u$$!x1+!wU$tO1S3ug00TES3v!s[,O2Q!s5'!#wz%3w!sj,1Q!#x?&!sR&2R!sC,Cg02h2S3x!st1x!st1y!sW&!#y:%iPS3z!sH1{p+027O2Q!s?'!sp%O2!#Q?%2BQ3ig00c0S3|!sH/S3}O2Q1N!sH%Q!sC'!s~'~O2S40p+026!#~E$2k1S4!#32'!yi$Q3~Q3}Q!|tP,2g0O2O6S42Q3hO6!#]k8O2!#6ZQkp+01mO2S43!#6ZC21!#6Ze21!t@%5S44!#4x$4Q43!#6ZV:Q44Q43!sk%!#6Z423!#6Z%!#q/$!#5|`7!|+'4!t$%!#5wR2O2O6!#5qI5!#5q'4!#5q$!#4^%Q!#4Y~!#4Y,!#9f$Q1b!u5,3O2S45OB!tT$!#4a445!#4a,Q!#4\83O4Q!#4W%Q!#4RC4!tR$5!#4R;6!#4R>Q!#4M,8!uB$!#3D'3uQ!#45,8O2Q!#3~;8!#3~2Q!#3y,!s`$!#3j-Q!#3V$:!#3V08!#3V2Q!#3Q,8O2S46!#3Q$!#37$9!sU$!#32546Q42!z2K45O6!~}?!z396!z3+5!z3~!z3=!#@x$!z304O2S47!z3=7!z3E4!z3P7!tW$!z3<7!z3K9!uB$!z3:9!z3?9!z3?9!z3:;!z319!z3?9O2S48!z3/:!z3<8!z3O7!z3=!#:0Qop+021O2S49!#:0D5!#:0f!#@R%5S4:p!#4X%49!#:0V>Q4:Q4!xm$3!#:067!#:0%UO:f0!}=88!}=+7!}=~!}==!u2$8!}=07O2S4;!}==;!}=E7!}=P;!zg%!}=;:!}=K<!uB$!}=:<!}=?<!}=?<!}=:>!}=1<!}=?<O2S4<!}=/=!}=<<!}=O;!}=?!y\~!y\1!|U$9!y\08O2S4=!y\==!y\E8!y\P=!tW$!y\<;!y\K!sn$9!y\:=!y\?=!y\?=!y\:?!y\1=!y\?=O2S4>!y\/>!y\<>!y\O=!y\;!#7qP23p!#MI%4?!#7qD9!#7qf!#<i%5S4@p!#4#%4?!#7qVBQ4@Q4?!sk%!#7q5;!#7q%!$7%$!|f~!|f/<!tH%!|f/:O2!|c<!sK+;O2S4A!|pE;!|pP!t%$=!|p<>!|pK!wp$<!|p:@!|p?@!|p?@!|p:B!|p1@!|p?@O2S4B!|p/A!|p<B!|pOA!|p=!x9A<O2S4C!x9E<!x9P!}d$>!x9<?!x9K!y%&!x99A!x9?A!x9?A!x9:C!x91A!x9?AO2S4D!x9/B!x9<D!x9OC!x99!#6%Q7p!#Hl&E!#6%D=!#6%f!#:w%5S4Fp!~Z&4E!#6%VFQ4FQ4E!sk%!#6%5?!#6%%!$B~$!{C?>O2!{@E?!{@O!t%+?O2S4G!xw%!{M;B!{MKDp!~z$!{M9D!{M?D!{M?D!{M:F!{M1D!{M?DO2S4H!{M/E!{M<H!{MOG!{M;!wtA@!wtX@O2S4I!wZ$!wt<C!wtK!zX$A!wt:E!wt?E!wt?E!wt:G!wt1E!wt?EO2S4J!wt/F!wt<J!wtOI!wt7!#4AQ;p!#E:&K!#4ADA!#4Af!#95%5S4Lp!~H&4K!#4AVJQ4LQ4K!sk%!#4A5C!#4A%aO:f0!z~@B!z~XCO2S4M!xP%!z~;F!z~KHp!~6$!z~9H!z~?H!z~?H!z~:J!z~1H!z~?HO2S4N!z~/I!z~<N!z~OM!z~9!wJODO2S4O!w0$!wJ<G!wJKI!x:%!wJ9I!wJ?I!wJ?I!wJ:K!wJ1I!wJ?IO2S4P!wJ/J!wJ<P!wJOO!wJ5!#3HQ?p!#BW&Q!#3HDE!#3Hf!#8:%5S4Rp!}>$4Q4Q!#3HVNQ4RQ4Q!sk%!#3H5G!#3H%e!#@c$!zTLFO2p!|G$!zQ;J!zQKL!sn%!zQ9L!zQ?L!zQ?L!zQ:N!zQ1L!zQ?LO2S4S!zQ/M!zQ<S!zQN!vd+GO2!z[7!vo8K!voKMp!|\$!vo9M!vo?M!vo?M!vo:O!vo1M!vo?MO2S4T!vo/N!vo<T!voWH!vo5!~JR!s'$EO2S4!$MyD2I!~Jg!#7:%5S4Vp!y&$4Q4!$MyV2RQ4VQ4U!sk%!~J6K!~J&i!#>l$!yy5M!yyKPp!|+$!yy9P!yy?P!yy?P!yy:R!yy1P!yy?PO2S4W!yy/Q!yy<W!yyWK!yy7!v<0Q!vj$!v<:Q!v<?Q!v<?Q!v<:S!v<1Q!v<?QO2S4X!v</R!v<<X!v<WL!v<3!}5RGp!#>I&!$QRD2M!}5g!#6,%5S4Z!xM%4Q4!$QRV2VQ4ZQ4Y!sk%!}56O!}5&m!#<Y$!yF,!tU$O!yF:T!yF?T!yF?T!yF:V!yF1T!yF?TO2S4[!yF/U!yF<[!yFWO!yF5!u{6U!u{?U!u{?U!u{:W!u{1U!u{?UO2S4\!u{/V!u{<\!u{WP!u{1!|ARKp!#<H&!$T7D2Q!|Ag!#57%5S4^!x2%4Q4!$T7V2ZQ4^Q4]!sk%!|A6S!|A%21!#R>&!y,1W!y,?X!y,?X!y,:Z!y,1X!y,?XO2S4_!y,/Y!y,<_!y,WS!y,3!u\6Y!u\?Y!u\:[!u\1Y!u\?YO2S4`!u\/Z!u\<`!u\WT!u\/!{aROp!#:r&!$V6D2U!{agU!t@%5S4b!wi%4Q4!$V6W^Q4bQ4a!sk%!{a6W!{a&5!#Zy,!xf-[!xf?\!xf:^!xf1\!xf?\O2S4c!xf/]!xf<c!xfWW!xf1!u=6]!u=:_!u=1]!u=?]O2S4d!u=/^!u=<d!u=WX!u=,!z{R!zS&2S4e!z{EY!z{gY!t@%5S4f!wH%4Q4e!z{WbQ4fQ4e!sk%!z{6[!z{&9!z{+!xG0_!xG:b!xG1`!xG?`O2S4g!xG/a!xG<g!xGW[!xG/!tv1c!tv1a!tv?aO2S4h!tv/b!tv<h!tvW\!tv'!z=RWp!#8+&i!z=E]!z=g]!t@%5S4j!w#%4Q4i!z=WfQ4jQ4i!sk%!z=6_!z=&=!z=%!x$-e!x$1c!x$?dO2S4k!x$/e!x$<k!x$W_!x$,!tP9eO2S4l!tP/f!tP<l!tPW`!tP%!yPR[p!#6W&m!yPEa!yPga!t@%5S4n!vW%4Q4m!yPWjQ4nQ4m!sk%!yP6c!yP&A!yP%!wZ6g!wH$!wW+h!wW;!sY-hO2!wcWc!wc%fa!$ZRai!#Z}&fp+02e!tVTd!$ZR:!tJ%!t&%g!t/$!t&TeO2O6S4o!t,17!#>M&=!s;$!%mN&2Z5O2O3S4p!$eX$[WS4qQ2!tA&!$jL$4rQ4rg01j4S4sQ!$jH/!vP$g02\8S4t!sZ+f0!%f5$2\US4u!s=14S4v!x7/kO2O3i242pnpB0124Q4oO3!t[%]2S4wQ3i!wS/1cO1!sf/jO2S4x!#;>$4wQ3t!wv1!sU%v!sU/O3!zC,4x!z7%!s4$!t53O2S4yQ2BQ4rQ4oO!#]3,!#8gS`p!#:C$S4z!~=Ef!~=g!zW$bO5S4{!z/%4Q4z!~=WoQ4{Q4z!sk%!~=6h!~=&F!$Q/$!{#/i!sF%!{#Sg!|'5!z|$!zb$Q4q!wV$rQ!zJ%!yd1nO2S4|O3!ya&!tHSh!|I%}!ye,!z:@mO2S4~!z:Lm!z:2~!#5K%!yz+}!yz3!ujHoO2!ug\i!ug$50!ug?4|!uXLn!uX2|!uX250!|R^dp!#=C$S51!|REj!|Rgj!t@%5S52!y4%4Q51!|RV33Q52Q51!sk%!|R6l!|R&JO:f0!xbF32O2S53!xe\l!xe%4!{NI31O2S55!xtK31!xt155!xt34!{L4!ub?3!{F^m!u_%6!u_?53!uPL2!uP23!uP3!#kk\h!zt%2S57!{DEn!{Dgn!t@%5S58!y&%4Q57!{DW7Q58Q57!sk%!{D530!{D&N!{D%!xZ?5O2S59!x]\oO2O!xZA9!xZL5!xZ29!xZ2!tjR30!tj$!{]1!}/C6O2S5:!u%L6!u%2:!u%b1!u%/!{6Rl!zf%2S5;!{6D32!{6f32!t@%5S5<!w6%4Q5;!{6W;Q5<Q5;!sk%!{664!{6&R!{6%!x3C8!&'f$!x0H9!x01!sl-!$q1$!x<_4!x<1!t^H:!t^<:!t^d5!t^,!yrQ3!wL$2O2S5=!yrE6!yrg6!t@%5S5>!vi%4Q5=!yrW?Q5>Q5=!sk%!yr68!yr&V!yr+!whB<!wh<=!whd8!wh,p+01ap!#IN$3!|%$:!suT9!#IN3fAO8g02lXS5?Q1U!s}$!&18$1VQ1<Q1jO2S5@O4g00RQS5AQ11Q5@!s+$!sW'<!sp%0O4i251zpB0125f0Q1_g02n2O6!sQ,;!t&&_O4p+01g!uF'!wU$<!uFT;!uF5C!uF$oaS5B!tm'O2g00R3S5C!z'$RQ11!#^}$f0Q!&2D,!u-%p+02!#nR-3AO2S5DfUO6!#_Z%5D!s\/g031=!t8&>Q1_Q1`Q!&F5gp+035p+034p+033p!#6^%3!s?$0p+02o!xA%FS5E!zo%5!w/,!tY%HQ1_Q2Ag032cQ5!&3\$2O4g034DS5F!#q7%1W!sP-1GCS5GQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%rg01GbS5HO1O1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5O!&<h'5P!s1,QO1!s$~!s$~!s$~!s$~!s$uS5RO1S5SO2S5TO3S5U!#5R3IO2S5VO3S5Wg00XkS5X!#e:$!sP%O1Q11f0!&<p$!s9-!&EA$amS5Y!s<%f1f0O3S5ZO1i261y!sX$6!s^'WQ1Wg00[[S5[!tN%O2Q5TQ5Vg00Z2S5\!tC'!s%/H!tJ0!s19H!sS&!s~$g034o!tl'35RQ1H!tf$2S5]O4O2i271m!s`$7i281!#fw$8Q1_Q1_!sh%Q1_O2Q5SQ2Ig0366Q10!t_,2AQ2A!tW;0!sg&2Af0O1!#<F%2Q5RQ2I!sA'IO2O<OBO<g00RmS5^!#Av7CO2O2S5_!#Ay_>!#Ay$S5`O2S5aO2Q1GQ2AQ5_O1S5bQ1HQ2AQ4yO1S5c!s?$`O1S5dO2S5eO2S5fQ5X!ut'M!un$Gg00YPS5gQ5_Q5b!uK&5bO2Q5aQ5eQ5\!sW$0!vS/g00ZXS5h!v[&2AQ1Hg00[8S5iQ4yQ5c!sn'cO2S5jQ5`Q5d!s:'dO2OBO<f5O4Q5fQ!vO:D!vO%k!#r$'3EO2S5l!uk,kO1S5m!uk'0O1S5nQ2!vG$EO1O2S5oO2S5p!uj5Q5gQ5kQ5m!ta'mO2Q5lQ5o!ue8Q!u`1Q5iQ40Q5n!sd'nO2S5q!tF$!tN,!yP+!t^+!uk$LO4Q5pQ5^Q3IQ!&#3&Q2A!%}W+O!s[$!%}\/1S5rO2S5s!s@0J!s@%tO2S5u!s@0K!s@%vO2S5w!uu93HQ5u!udK3GQ5s!sSJ!u?,!uL3!v/+!s;-O2S5x!uc0Q5r!vv'!uj$yOB!ui0Q5t!sF'!up$z!sF/KO1Q5v!sF'!uv${O<S5|p+01BO4Q5w!wA$F!wAHI!ve%}O2S5~!t=%60!s}%61!vu:EQ60!vuLDQ5~!vuex!u$0Q5}!uv'}O2S62!v^7!vS8{O<S63p+01DO4Q61!vH$>!||%!&1#/O1S64!s;0!z/%65O2S66!v88!sg0Q64!tr&64O2!sm0Q65!sA'!st$7O<S68!$}+$4Q66!tc$=!tc3!{q%69!s[&:!tQBJO1Q69!t6'9!tQ6!tF%;p!%pn%6:!tF$<!tF3!y8%6<!tF&=!tFBIO1Q6<!tF'<!tF<>p+01gO4Q6=!#5u%!&1[$+03K!&1V26?!&1V26@!&1V1!{S0+03!x_$rO2S6A!{<&B!{<&C!{<96@Q6B!{<K6?Q6A!{<K+03K!td/!#62,!u1$!~y5y!{6Op!$-^%6C!vf3L!~E12S6!&6/36E!vfB!ta$!|s$F!vf&G!vf&H!vf:EQ6G!vfLDQ6F!vfNL!td/!vf-!&vt1!#3%%!~vQp+02cO4Q6H!vf,2BQ3tQ3wO2S6I!&<r26Jg00WIS6K!vU+2AQ6IO1S6L!|<&!v7$6!sV&N!vP:JQ6M!vPLIQ6L!|l'L!|l9BQ6K!tF'!vE+!tT&O<p,4HfkEO4S6OQ6NQ5^Q2=Q1M!#6o&fk!u_4P!~r$<!&=f+O2S6QO!$?9'!#7S'fkO!#5'&RQ6QO2S6Sg00\5S6TQ6PQ6QQ!s?$!#3J9!sk'!sx3!#<D2fk!x^&!#3_4g00\^S6U!t9$QQ5[p-0!tX$Q1O!s1%Q6QO3eO3O6p,5HresSO4S6VQ6SQ5^Q!&=P$6=!s+$:!s+$6Q2=Q!&B4$!&Aw$!&Ab$!&@z$!&@:$61Q5!y;$WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_Q6T!&;L%6=Q6^Q6>!s8$=Q3PQ6:Q6]Q6;!s8$>Q3OQ66Q6\Q68!s8$?Q3NQ3?Q6[Q6U!s5$?!u^&3?!u^+!s=$!u^$!sZ$@Q3MQ3@Q6Z!sZ$@Q3@!sZ'@!sZ,@Q3@!sZ,AQ3LQ3AQ6Y!sZ$AQ3A!sZ'A!sZ,AQ3A!sZ,BQ3KQ3BQ6XQ5YQ3BO1!s=$CQ3JQ3CQ6W!s=$C!s=&FQ3I!vZ%Q63Q5|O6!s$3!&H&%O4S6`Q6_g00bKS6a!y40!zZ$!y44S6bQ6a!#5401S6c!sU&!#4r$d!sI%!#=x0e!sI&!{-%fQ6a!#L9YM!#L9%6g!tt-Q6gO1O2Q6a!}V%!s>,!|{&h!sA$IO1S6i!tX'LO2S6j!uF0!#=,%k!uF'}O2S6lQ6ap+03W!v5/!s6%!tA$!#=l3m!t0'<O2S6n!t00!#A<%o!t0'!~T$p!sI0!#?z%q!sI'tO2S6r!t70!sl&s!t7'4O2S6t!sI0!sl&u!sI'9O2S6vQ6a!#L`$6w!t,'nO2S6x!wW&1?p+03UO2S6y!vf0y!v~'4yO1S6z!sd'cO2S6{Q!yT,lv!yT6!#I$%6|!t5&!#Np0`O2O2S6}!t?0}O!'1L$g0S6~!&to'7!$I'$<!#V2$!s1&~!s1+2OO2S7!'7H%!'7N%72g00dOS73Q!&si%{O1S74O2S75Q2>!s^$ZO2S7!#iS$<Q74O2!s?'YQ2Z!s7$S77O2!sy'8!s/'9!tG'!sg$:g00f0S7;g00fLS7<!sc%f1O3pB0000i292HapB0129S7=Q7:Q7;!tD'7O2S7>!u2+!sI$?Q!u,%2[O2S7@Q!tr+!$[,$!tr%\!tg,A!s/'B!t&&!tR%2[!tR,!tL'C!tL02\O2S7D!tL1EQ6~Q1bQ1vO2S7F!w6'b!wA,v!wA,N!sP,GO2S7H!wL1IQ!wG,zO1S7JO2S7K!uH,7J!w<3!sH$L!uS,M!s/'N!uS07J!uS5O!vy1LO2S7P!uS1Qp,5HBf6!$Vj'<p,2BfO2S7RQ2>!s3$!w[&SO2S7TQ2=Q7RQ7SQ5Wf0!s1%f6Q5[g00hAS7Ug00hg!x|'O2Q76eS7VO1S7WQ7Mf:Q7VO1Q7Af=!s0$S7XQ78p,3HbEp+03GO1Q2=!uy%!tY+Y!s9&3k!tZ&ZQ2=!$}50,2sE!$}55S7[Q2=g00iH!$J7%!#~[-!sW56S7\!sW%k3!%ZJ$mE!sG04S7]!sG%lL!}r%,2Σ!sI3^Q!#C<%E!s;'2g00oPS7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7f!#[j$>VS7gg0113S7h!'Ao$7hO1g011_S7iQ11f1O2S7jg012=S7kQ1!'@a$5IS7lg013?S7m!s;'3jS7ng014IS7oQ7og014iS7pg015mS7q!tB$17bS7rQ11Q16O2S7sg01L;S7tg01K4S7uQ11Q!s+&sg016XS7v!sU$^O2O3Q!s3%2IO2S7wO3O4g018ES7xO7g019GQ!t^&Q7pO2S7yg019if0f2Q5[Q1PQ1!#B+$Q1Pg01:[f0f2O2Q1QO3dg01;G!t+$<f1O3O4S7zi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!|,$=!u,$OQ11f0!#K]$f0!u=$!#bq$3!|/$=f0Q1WO1i2>7__arith!sq$>i2?!zo$B212?i2@7__sat70!s7$@i2A!s7%68!s7$Ai2B!s7&5!s7$Bi2C2H!}^%Ci2D1H!s1$D!#ep$n20!$#r$1012!$#{%i2E1a!sb$Ei2F!ss&4!s7$F!sy'G!s=&6!s7$Gi2H!s7&7!s7$H!tZ'I!s=&9!s7$I!u&'J!u;&1!s7$Ji2K6cstr1!su%Ki2L!s6%!u9%Li2M!s6%!tT%Mi2N!s6%3!s6$Ni2O!s6%2!s6$Oi2P!s6%!t-%Pi2Q!s6%!vS%Qi2R5cstr!td%Ri2S!s5$!v`%Si2T!s5$!uA%Ti2U!s5$!tj%Ui2V!s5$!ti%Vi2W!s5$!th%Wi2X!s5$!tg%Xi2Y!s5$!tf%Yi2Z!s5$!te%Zi2[!s5$!td%[i2\4cstr!s4$\i2]5Hres!sC%]i2^6HresS!s6%^i2_5HfkE!s5%_i2`3Hb!s3%`!s+%i2a3Hf!tW%a!s+/i2b3Hl!sR%b!s+%i2c3LV!s9%ci2d4Hbd!s4%dO4Q5UQ!$$T$5T!s+$!#~,&AQ1_f0O4!yg$5f1Q1Wf0!$&W-@Q1_Q1WO4!#6r'2[O1Q7fQ2=Q7YQ7e!$1xQ<p!#jz$S7{!$1xDB!$1xfB!t@%5S7|!uH$O4Q7{!$1xVKQ7|Q7{!sk%!$1x5D!$1x%!&nt$!v;&=Q7ZQ7d!vDR@!ut%2S7}!vDEF!vDgF!t@%5S7~!uB$O4Q7}!vDWOQ7~Q7}!sk%!vD6H!vD&!&nw$!v;&=Q7[Q7c!vDRD!ut%2S80!vDEJ!vDgJ!t@%5S81!uB$O4Q8!'&bV3SQ81Q8!v/%!vD7L!vD&j!vD%!v;%=Q7\Q7b!vDRH!ut%2S82!vDEN!vDgN!t@%5S83!uB$O4Q8!'&}V3WQ83Q82!sk%!vD6P!vD&n!vD%!v;%=Q7]Q7a!vDRL!ut%2S84!vDER!vDgR!t@%5S85!uB$O4Q84!vDW[Q85Q84!sk%!vD6T!vD%32!vD%!v;%=Q7^Q7`!vDRP!ut%2S86!vDEV!vDgV!t@%5S87!uB$O4Q86!vDW_Q87Q86!sk%!vD6X!vD&6!vD%^Q7`g04nU!w$$p+03Zp+0!&ic$Op+01GO5g00GFS88Q!#dS$!s/~!s/ACQ1C!s/?2=Q1T!#=g%lQ1bg050DS89!'Ra8p+03kO4S8:O1fAg051gS8;Q8:O1Q3qg053CS8<!s\:!$qj&!$m&+!xL%g054^S8=!s]:!$mL$56;S8>!sI:g057XS8?!sE:f@f?g0595S8@!sh=:TS8A!sh;8g05<1S8B!sG;>f7f6g05=OS8C!t3=>mS8D!sj;5f=!|=:!w:$Eg05@NS8F!{86addr!sO%5g0485S8GQ1?Q5Kf3O3S8HQ!s6'g01jhS8I!s4$Pf3O!sF$Jf2OJO4!x|3H!y#%AlO2S8Kg05CMS8Lf<g05DjS8M!tQ,g05FFS8N!x2<f:f;f4f9f1f0O8!t9$g05GcS8O!uE?f@f?fA!']A$f;f8f7f6f5f4OA!sg%IBS8!'81$!sj9!#d&5!uR$!t',<O<!sq%J^S8Q!sq8!&/pO!vX$8K!t/%:f9O?!t,%L=S8Rg05M_S8S!t}RkO7S8T!#Wv$4qQ3iQ3i!#X&'Q4t!~N%f0O3!#[:$4u!s8,S8UQ77O2O2i2e2ivpB012eS8VQ8T!$W$$!$9l%b!}V'!'it5!x4&!&^u$g04=\S8W!sL:!sy$MQ5Q!#d/$f3O2O2S8X!t9+!|[$O:S8Y!yD<!sR,7g05PVS8Z!sRF6g05R2S8[!sR=!sO%=g05SOS8\!sO<!$X`&!s$5i2f2p!$97$fO2i2g2p!#U^$gO2i2h4pad!s6%hO2i2i4pad!#TM$iO2i2j2ao!s4$jO2i2k3rst!s5$kO2i2l4pa!s6&lO2i2m3eof!s5$mO2i2n3how!s5$nO2i2o2t!sq%oO2i2p2ti!s4$pO2i2q2n!sB%qO2i2r2n!sB%rO2i2s4skip!s6$sO2i2t5star!tE%tO2i2u4out!sG%uO2i2v3in!s5%vO2i2w3nx!sT%wO2!#:n~!#:n7!#;$`mQ1bQ!#:{>lO4S8]O1fAQ8;Q8]O1Q3qQ!#:q8l!#:q<Q!#:l8l!#:l$Q!#:g8lO4Q!#:b8l!#:b$Q!#:]8!s^$A!s^;8Q!#:S8l!#:S&Q!#:N8!s|$D!s`;!#:I<!s^$!#:A>lO5Q8HQ!#9j7mQ8KQ8Lf<Q!#9S-Q!#9N8l!#9N9Q!#9I?l!#9I?Q!#9DVm!s~,!#9D$Q!#9?im!#9?%l!#9?'Q8RQ!#95SlO7S8^!#95-8VQ8^!#8LNl!#8L'Q!#8G8l!wA&!#85-Q!#808l!#801Q!#8'8!sM26Q!#7~8l!#7~-Q!#7y8l!#7y@pB!#7s$!s-$g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&!$`D&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!#N5Q!|F$WO2S8!'-6D3[!#N5f[!t@%5S8`p+03YO4Q8!'-6V3dQ8`Q8_!sk%!#N55]!#N5%;!%=z$!#9Z~!#9Zmo!#9ZBnO4S8a!#9Z'a!#9Z>n!#9ZSn!#9Z?n!#9Z;n!#9Z?n!#9Z;n!#9Z=n!#9ZAn!#9Z;n!#9Z?n!#9ZBn!#9Z=o!#9ZNn!#9ZWn!#9Zto!s~,!#9Zpo!#9Z%n!#9Z`nO7S8b!#9Z2b!#9ZNn!#9ZBn!#9ZLn!#9ZHn!#9ZHn!#9ZEn!#9Z~!#9Zl!#69~!#697!#6BV40!#6BBoO4S8cO1fBQ8;Q8c!#6B>o!#6BSo!#6B?o!#6B;o!#6B?o!#6B;o!#6B=o!#6BAo!#6B;o!#6B?!v`$d!#6E@o!#6E<40!#6ENo!#6EWof@f?fB!#6Em!$b_$o!#6Et!v,$!t&%!#6E_oO7S8e!#6E2e!#6ENo!#6EBo!#6ELo!#6EHo!#6EHo!#6EEo!#6E~!#6Ej!#HqQYp+03[O2S8f!#HqD_!#Hqf_!t@%5S8gp+03]O4Q8f!#HqVhQ8gQ8f!sk%!#Hq5a!#Hq%?!#Hq~!#Hq>!#9LN2!#9LA41O4S8hO1fDQ8;Q8h!#9L=41!#9LR41!#9L>41!#9L:41!#9L>!s^%A!s^;!#9L9!sB$!#9L=!s|%D!s`;!#9L;!s^%!#9I=41!#9I=2!#9IM!vl%!#9IR41f@f?fD!#9In2!s~,!#9Ip2!#9I$41!#9I_41O7S8i!#9I2i!#9IM!w2$!#9I>!xe$!#9IH!w~%!#9IC!sM3!#9I9!sM&!#9I?!}-&!#9I~!#9I_!#61~!#61c3!#61B2O4S8jO1fEQ8;Q8j!#61>2!#61S2!#61?2!#61;2O4fA!#61;2!#61;2!#61=2!#61A2!#61;2!#61?2!#61B2!#61=3!#61N2!#61W2fAf?fE!#61n3!s~,!#61p3!#61%2!#61`2O7S8k!#612k!#61N2!#61B2!#61L2!#61H2!#61H2!#61E2!#61~!#61b!#HLQ]!#G|$2S8l!#HLDc!#HLfc!t@%5S8mp+03aO4Q8l!#HLVlQ8mQ8!s1$a!#HL6e!#HL%C!#HL~!#HL5!#98N5!#98B4O4S8nO1fGQ8;Q8n!#98>4!#98S4!#98?4!#98;4O4fC!#98;4!#98;4!#98=4!#98A4!#98;4!#98?4!#98B4!#98=5!#98N4!#98W!vh$fG!#98n5!s~,!#98p5!#98%4!#98`4O7S8o!#982o!#98N4!#98B4!#98L4!#98H4!#98H4!#98E4!#98~!#98\!#5x~!#5xZ6!#5xB5O4S8pO1fHQ8;Q8p!#5x>5!#5xS5!#5x?5!#5x;5O4fDf@!#5x95!#5x;5!#5x=5!#5xA5!#5x;5!#5x?5!#5xB5!#5x=6!#5xN5!#5xW5fDf@fH!#5xn6!s~,!#5xp6!#5x%5!#5x`5O7S8q!#5x2q!#5xN5!#5xB5!#5xL5!#5xH5!#5xH5!#5xE5!#5x~!#5xZ!#H&Qa!#GZ$2S8r!#H&Dg!#H&fg!t@%5S8sp+03eO4Q8r!#H&U40Q8sQ8r!sk%!#H&5i!#H&%G!#H&~!#H&+!#9#N8!#9#B7O4S8tO1fJQ8;Q8t!#9#>7!#9#S7!#9#?7!#9#;7O4fFfB!#9#97!#9#;7!#9#=7!#9#A7!#9#;7!#9#?!v`$u!#9&@7!#9&=8!#9&N7!#9&W7fFfBfJ!#9&n8!s~,!#9&p8!#9&%7!#9&`7O7S8v!#9&2v!#9&N7!#9&B7!#9&L7!#9&H7!#9&H7!#9&E7!#9&~!#9&T!#5j~!#5jQ9!#5jB8O4S8wO1fKQ8;Q8w!#5j>8!#5jS8!#5j?8!#5j;8O4fGfC!#5j98!#5j;8!#5j=8O4f?!#5j=8!#5j;8!#5j?8!#GkB8!#5g=9!#5gN8!#5gW8fGfCfKf?!#5gl9!s~,!#5gp9!#5g%8!#5g`8O7S8x!#5g2x!#5gN8!#5gB8!#5gL8!#5gH8!#5gH8!#5gE8!#5g~!#5gR!#GcQe!#G;$2S8!,9i/8E!#GLdk!t%%5S8zp+03iO4Q8y!#GLV4Q8zQ8y!sk%!#GL5m!#GL%K!#GL~!#8WO;!#8WB:O4S8{O1fMQ8;Q8{!#8W>:!#8WS:!#8W?:!#8W;:O4fIfE!#8W9:!#8W;:!#8W=:O4fA!#8W=:!#8W;:!#8W?:!#8WB:!#8W=;!#8WN:!#8WW:fIfEfMfA!#8Wl;!s~,!#8Wp;!#8W%:!#8W`:O7S8|!#8W2|!#8WN:!#8WB:!#8WL:!#8WH:!#8WH:!#8WE:!#8W~!#8WL!#5V~!#5VH<!#5VB;O4S8}O1fNQ8;Q8}!#5V>;!#5VS;!#5V?;!#5V;;O4fJfF!#5V9;!#5V;;!#5V=;O4fB!#5V=;!#5V;;O4f5f>!#5V9!v`$~!#5Y@;!#5Y=<!#5YN;!#5YW;fJfFfNfBf>!#5Yj<!s~,!#5Yp<!#5Y%;!#5Y`;O7S90!#5Y190!#5YN;!#5YB;!#5YL;!#5YH;!#5YH;!#5Y,>!#5Y9;!#5Y~!#5YJ!#G&Qip+03kO2S9!&v=/8d!#G&do!t%%5S92p+03mO4Q9!&u~V48Q92Q91!sk%!#G&441!#G&%O!#G&v!#8IN>!#8IB=O4S93O1fPQ8;Q93!#8I>=!#8IS=!#8I?=!#8I;=O4fLfH!#8I9=!#8I;=!#8I==O4fD!#8I==!#8I;=O4f5f@!#8I9=!#FyB=!#8F=>!#8FN=!#8FW=fLfHfP!#xE$!#8Fh>!s~,!#8Fp>!#8F%=!#8F`=O7S94!#8F24!#8FN=!#8FB=!#8FL=!#8FH=!#8FH=!#8F,@!#8F9=!#8F~!#8FD!#5E~!#5E??!#5EB>O4S95O1fQQ8;Q95!#5E>>!#5ES>!#5E?>!#5E;>O4fMfI!#5E9>!#5E;>!#5E=>O4fE!#5E=>!#5E;>O4f5fA!#5E9>!#5EB>!#5E=?!#5E%=!#5EF>!#5EW>fMfIfQfEfAf=!#5Eh?!s~,=!#5Eo?!#5E%>!#5E`>O7S96!#5E26!#5EN>!#5EB>!#5EL>!#5EH>!#5EH>!#5E,A!#5E9>!#5E~!#5EB!#F]Qmp+03oO2S9!'5VD43O!$/Fd43!t@%5S98p!$e/%9!'5VV4<Q98Q97!sk%!#Ft55!#Ft%S!#Ftm!#8LNA!#8LB@O4S99O1fSQ8;Q99!#8L>@!#8LS@!#8L?@!#8L;@O4fOfK!#8L9@!#8L;@!#8L=@O4fG!#8L=@!#8L;@O4f5fC!zO:@!#8LB@!#8L=A!#8L%?!#8LF@!#8LW@fOfKfSfGfCf?!#8LhA!s~,?!#8LoA!#8L%@!#8L`@O7S9:!#8L2:!#8LN@!#8LB@!#8LL@!#8LH@!#8LH@!#8L,C!#8L9@!#8L~!#8L<!#54~!#546B!#54BAO4S9;O1fTQ8;Q9;!#54>A!#54SA!#54?A!#54;AO4fPfL!#549A!#54;A!#54=AO4fH!#54=A!#54;AO4f5fD!#549A!#54BA!#54=B!#54%@!#54FA!#54%<!#54OAfPfLfTfH!#T{%!#54eB!s~,@!#54oB!#54%A!#54`AO7S9<!#542<!#54NA!#54BA!#54LA!#54HA!#54HA!#54,D!#549A!#54~!#54:!#FRP41p+043O2S9!'E~/8u!#F;d7!t%%5S9>p!$T,%9!'EgV4@Q9>Q9=!sk%!#F;59!#F;%W!#F;d!#7|ND!#7|BCO4S9?O1fVQ8;Q9?!#7|>C!#7|SC!#7|?C!#7|;CO4fRfN!#7|9C!#7|;C!#7|=CO4fJ!#7|=C!#7|;CO4f5fF!#7|9!v`$@!#8#@C!#8#=D!#8#%B!#8#FC!#8#%>!#8#OCfRfNfVfJfFfBf>!#8#fD!s~,B!#8#oD!#8#%C!#8#`CO7S9A!#8#2A!#8#NC!#8#BC!#8#LC!#8#HC!#8#HC!#8#,F!#8#9C!#8#~!#8#4!#4~~!#4~,E!#4~BDO4S9BO1fWQ8;Q9B!#4~>D!#4~SD!#4~?D!#4~;DO4fSfO!#4~9D!#4~;D!#4~=DO4fK!#4~=D!#4~;DO4f5fG!#4~9D!#E|BD!#4{=E!#4{%C!#4{F!vl$f;f?!#4{ODfSfOfWfK!#T4%!#4{eE!s~,C!#4{oE!#4{%Df;!#4{^DO7S9C!#4{2C!#4{ND!#4{BD!#4{LD!#4{HD!#4{HD!#4{,G!#4{9D!#4{~!#4{2!#EtQ5p+047O2S9D!#Et/~!#Etd;!t%%5S9!z`$9O4Q9D!#EtVDQ9EQ9D!sk%!#Et5=!#Et%[!#Et[!#7kNG!#7kBFO4S9FO1fYQ8;Q9F!#7k>F!#7kSF!#7k?F!#7k;FO4fUfQ!#7k9F!#7k;F!#7k=FO4fM!#7k=F!#7k;FO4f5fI!#7k9F!#7kBF!#7k=G!#7k%E!#7kF!vl$f=fA!#7kOFfUfQfYfMfIfEfA!#7kfG!s~,E!#7koG!#7k%Ff=!#7k^FO7S9G!#7k2G!#7kNF!#7kBF!#7kLF!#7kHF!#7kHF!#7k,I!#7k9F!#7k~!#7k+!#4j~04H!#4jBGO4S9HO1fZQ8;Q9H!#4j>G!#4jSG!#4j?G!#4j;GO4fVfR!#4j9G!#4j;G!#4j=GO4fN!#4j=G!#4j;GO4f5fJ!#4j9!v`$I!#4m@G!#4m=H!#4m%F!#4mF!vo$f>fBf4f:!#4mKGfVfRfZfN!#SY%!#4meH!s~,F!#4moH!#4m%Gf>f:!#4m\GO7S9J!#4m2J!#4mNG!#4mBG!#4mLG!#4mHG!#4mHG!#4m,J!#4m9G!#4m~!#4m&!#ERQ9p+04;O2S9!,I6D4?O!$'te?!t@%5S9Lp!$?M%9!,I6V4HQ9LQ9!$B,$!#Ei6A!#Ei%_!#EiR!#7tNJ!#7tBIO4S9MO1f\Q8;Q9M!#7t>I!#7tSI!#7t?I!#7t;IO4fXfT!#7t9I!#7t;I!#7t=IO4fP!#7t=I!#7t;IO4f5fL!z4:I!#E`BI!#7q=J!#7q%H!#7qF!vl$f@fDf4f<!#7qKIfXfTf\fPfLfHfD!#7qfJ!s~,H!#7qoJ!#7q%If@f<!#7q\IO7S9N!#7q2N!#7qNI!#7qBI!#7qLI!#7qHI!#7qHI!#7q,L!#7q9I!#7q~!#EXM!#4YNK!#4YBJO4S9OO1f]Q8;Q9O!#4Y>J!#4YSJ!#4Y?J!#4Y;JO4fYfU!#4Y9J!#4Y;JO4f9!#4Y9JO4fQ!#4Y=J!#4Y;JO4f5fM!#4Y9J!#4YBJ!#4Y=K!#4Y%I!#4YF!vl$fAfEf4f=!#4YKJfYfUf]fQ!#S=%9!#4YdK!s~,I!#4YoK!#4Y%JfAf=!#4Y\JO7S9P!#4Y2P!#4YNJ!#4YBJ!#4Y49!#4Y9J!#4YHJ!#4YHJ!#4Y,M!#4Y9J!#4Y~!#EDQ=p+04?O2S9!,[2/9@!#E,d!t-$?O5S9Rp!$/Y%9!,ZsV4LQ9RQ9Q!sk%!#E,5E!#E,%c!#E,I!#7INM!#7IBLO4S9SO1f_Q8;Q9S!#7I>L!#7ISL!#7I?L!#7I;LO4f[fW!#7I9L!#7I;LO4f;!#7I9LO4fS!#7I=L!#7I;LO4f5fO!#7I9L!#7IBL!#7I=M!#7I%K!#7IF!vl$fCfGf4f?!#7IKLf[fWf_fSfOfKfGf;!#7IdM!s~,K!#7IoM!#7I%LfCf?!#7I\LO7S9T!#7I2!'%`N!w2$!#7I?L!#7I4;!#7I9L!#7IHL!#7IHL!#7I,O!#7I9L!#7Ix!#4HnN!#4HBMO4S9UO1f`Q8;Q9U!#4H>M!#4HSM!#4H?M!#4H;MO4f\fX!#4H9M!#4H;MO4f<!#4H9MO4fTf8!#4H;M!#4H;MO4f5fP!#4H9M!#4HBM!#4H=N!#4H%L!#4HF!vl$fDfHf4f@!#4HKMf\fXf`fT!#RH%<f8!#4HbN!s~,L!#4HoN!#4H%MfDf@!#4H\MO7S9V!#4H2V!#4HNM!#4HBM!#4H4<!#4H9M!#3y08!#4H9M!#4HHM!#4H,P!#4H9M!#4Hv!#DcQAp+04CO2S9!/9'/9I!#DcdG!t%%5S9Xp+04EO4Q9!/8lV4PQ9XQ9W!sk%!#Dc5I!#Dc%g!#Dc@!#78NP!#78BOO4S9YO1fbQ8;Q9Y!#78>O!#78SO!#78?O!#78;OO4f^fZ!#789O!#78;OO4f>!#789OO4fVf:!#78;O!#78;OO4f5fR!#789!v`$Z!#7;@O!#7;=P!#7;%N!#7;F!vo$fFfJf4fB!#7;KOf^fZfbfVfRfNfJf>f:!#7;bP!s~,N!#7;oP!#7;%OfFfB!#7;\OO7S9[!#7;2[!#7;NO!#7;BO!#7;4>!#7;9O!#6l0:!#7;9O!#7;HO!#7;,R!#7;9O!#7;p!#4:eQ!#4:BPO4S9\O1fcQ8;Q9\!#4:>P!#4:SP!#4:?P!#4:;PO4f_f[!#4:9P!#4:;PO4f?!#4:9PO4fWf;f7!#4:9P!#4:;PO4f5fS!#4:9P!#DLBP!#47=Q!#47%O!#47F!vl$fGfKf4fC!#47KPf_f[fcfW!#Qp%?f;f7!#47`Q!s~,O!#47oQ!#47%PfGfC!#47\PO7S9]!#472]!#47NP!#47BP!#474?!#479P!#3h0;!#479!sM27!#479P!#47,S!#479P!#47n!#DDQEp+04GO2S9^!$$GDKO!$$Ge!$/&$O5S9_p!#tN%9^!#D[VTQ9_Q9^!sk%!#D[5M!#D[%k!#D[7!#7>NS!#7>BRO4S9`O1feQ8;Q9`!#7>>R!#7>SR!#7>?R!#7>;RO4faf]!#7>9R!#7>;RO4fA!#7>9RO4fYf=f9!#7>9R!#7>;RO4f5fU!yq:R!#7>BR!#7>=S!#7>%Q!#7>F!vl$fIfMf4fE!#7>KRfaf]fefYfUfQ!%lO%9!#7>`S!s~,Q!#7>oS!#7>%RfIfE!#7>\RO7S9a!#7>2a!#7>NR!#7>BR!#7>4A!#7>9R!#6o0=!#7>9!sM29!#7>9R!#7>,U!#7>9R!#7>h!#3~\T!#3~BSO4S9bO1ffQ8;Q9b!#3~>S!#3~SS!#3~?S!#3~;SO4fbf^!#3~9S!#3~;SO4fB!#3~9SO4fZf>f:!#3~9S!#3~;SO4f6fV!#3~9!v`$c!#4%@S!#4%=T!#4%%R!#4%F!vo$fJfNf4fF!#4%KSfbf^fffZ!#QT%B!#QT%!#4%]T!s~,R!#4%oT!#4%%SfJfF!#4%\SO7S9d!#4%2d!#4%NS!#4%BS!#4%4B!#4%9S!#3Z0>!#4%9!sM2:!#4%9S!#4%,V!#4%9S!#4%f!#D9QIp+04KO2S9!-'r/9Z!#CzdO!t%%5S9fp!#f&%9!-'[V4XQ9fQ9e!sk%!#Cz5Q!#Cz%o!#Cz-!#6qNV!#6qBUO4S9gO1fhQ8;Q9g!#6q>U!#6qSU!#6q?U!#6q;UO4fdf`!#6q9U!#6q;UO4fD!#6q9UO4f\f@f<!#6q9U!#6q;UO4f8fX!#6q9U!#CqBU!#6n=V!#6n%T!#6nF!vl$fLfPf4fH!#6nKUfdf`fhf\fXfT!%iG'8!#6n^V!s~,T!#6noV!#6n%UfLfH!#6n\UO7S9h!#6n2h!#6nNU!#6nBU!#6n4D!#6n9U!#6G0@!#6n9!sM2<!#6n9U!#6n,X!#6n9U!#6n`!#3mSW!#3mBVO4S9iO1fiQ8;Q9i!#3m>V!#3mSV!#3m?V!#3m;VO4fefa!#3m9V!#3m;VO4fE!#3m9VO4f]fAf=!#3m9V!#3m;VO4f9fY!#3m9V!#3mBV!#3m=W!#3m%U!#3mF!vl$fMfQf5fI!#3mKVfefafif]!#Pb%E!#Pb&!#3m\W!s~,U!#3moW!#3m%VfMfI!#3m\VO7S9j!#3m2j!#3mNV!#3mBV!#3m4E!#3m9V!#3F0A!#3m9!sM2=!#3m9V!#3m,Y!#3m9V!#3m^!#CUQMp+04OO2S9k!#CU/c!#CUd!s'$OO5S9lp+04QO4Q9k!#CUV\Q9lQ9k!sk%!#CU5U!#CU$43!#CU$!#6]KY!#6]BXO4S9mO1fkQ8;Q9m!#6]>X!#6]SX!#6]?X!#6];XO4fgfc!#6]9X!#6];XO4fG!#6]9XO4f_!'7v$C!s|<D!s`;;f[!#6]9X!#6]BX!#6]=Y!#6]%W!#6]F!vl$fOfSf7fK!#6]KXfgfcfkf_f[fW!%f$,7!#6]\Y!s~,W!#6]oY!#6]%XfOfK!#6]\XO7S9n!#6]2n!#6]NX!#6]BX!#6]4G!#6]9X!#660C!#6]9!sM2?!#6]9X!#6],[!#6]9X!#6]X!#3\JZ!#3\BYO4S9oO1flQ8;Q9o!#3\>Y!#3\SY!#3\?Y!#3\;YO4fhfd!#3\9Y!#3\;YO4fH!#3\9YO4f`!'5Z$C!s|<D!s`;<f\!#3\9Y!#3\BYO5!+T?'f4O3!s3+Q!+TG'4O3O3!#3{5Z!#3{%X!#3{F!w3$fPfTf8fL!#3{KYfhfdflf`!#PK%!%do'!#3{\Z!s~,X!#3{oZ!#3{%YfPfL!#3{\YO7S9p!#3{2p!#3{NY!#3{BY!x8&!+Ry,4O!-&S%!~p%H!#429Y!#3c0D!#429!sM2@!#429Y!#42,\!#429Y!#42V!#CaQQp+04SO2S9q!#}KDWO!#}KeW!t@%5S9!#Z@%4Q9q!#CxV`Q9rQ9q!sk%!#Cx5Y!#Cx%7!#Cx<!~2/\!#79B[O4S9sO1fnQ8;Q9s!#79>[!#79S[!#79?[!#79;[O4fjff!#799[!#79;[O4fJ!#799[O4fb!'3l$C!s|<D!s`;>f^!yV:!v`$t!#7<@[!#7<-6!#7<76!#7<9\!#7<%Z!#7<F!w6$fRfVf:fN!#7<K[fjfffnfbf^fZ!%d+,:!#7<\\!s~,Z!#7<o\!#7<%[fRfN!#7<\[O7S9u!#7<2u!#7<N[!#7<B[!#7<46!#7<0J!#7<9[!#6m0F!#7<9!sM2B!#7<9[!#7<,^!#7<9[!#7<P!#3|A]!#3|B\O4S9vO1foQ8;Q9v!#3|>\!#3|S\!#3|?\!#3|;\O4fkfg!#3|9\!#3|;\O4fK!#3|9\O4fc!'1~$C!s|<D!s`;?f_!#3|9\!#D7B\!#3y-7!#3y77O3O3f3!#3y3]!#3y%[!#3yF!w3$fSfWf;fO!#3yK\fkfgfofc!#Q6%!%c&&;!#3y\]!s~,[!#3yo]!#3y%\fSfO!#3y\\O7S9w!#3y2w!#3yN\!#3yB\!#3y47!#3y0K!#3y9\!#3R0G!#3y9!sM2C!#3y9\!#3y,_!#3y9\!#3yN!#D/Q!#hr$O2S9x!#`j/t!#Cpd[!t%%5S9yp!#HI%9x!#CpVdQ9yQ9x!sk%!#Cp5!+]9%4;!#Cp3!}b/_!#6iB^O4S9zO1fqQ8;Q9z!#6i>^!#6iS^!#6i?^!#6i;^O4fmfi!#6i9^!#6i;^O4fM!#6i9^O4fe!'08$C!s|<D!s`;Afa!#6i9^!#6iB^!#6i-9!#6i79O3O3f5!#6i3_!#6i%]!#6iF!w3$fUfYf=fQ!#6iK^fmfifqfefaf]!%b$,=!#6i\_!s~,]!#6io_!#6i%^fUfQ!#6i\^O7S9{!#6i2{!#6iN^!#6iB^!#6i49!#6i0M!#6i9^!#6B0I!#6i9!sM2E!#6i9^!#6i,a!#6i9^!#6iH!#3h8`!#3hB_O4S9|O1frQ8;Q9|!#3h>_!#3hS_!#3h?_!#3h;_O4fnfj!#3h9_!#3h;_O4fN!#3h9_O4ff!'-J$C!s|<D!s`;Bfb!#3h9!v`$}!#3k@_!#3k-:!#3k7:O3O3f6!#3k3`!#3k%^!#3kF!w6$fVfZf>fRf2!#3kI_fnfjfrff!#PS%!%`~&>!#3k\`!s~,^!#3ko`!#3k%_fVfR!#3k\_O7S9~!#3k2~!#3kN_!#3kB_!#3k4:!#3k0N!#3k9_!#3D0J!#3k9!sM2F!#3k9_!#3k,b!#3k9_!#3kF!#CNQYp+04[O2S:!,S1/9}!#CNd_!t%%5S:1p+04]O4Q:!,RrV4hQ:1Q:!#C9$!#CN6!+Wn%4!+Wn%!#6[0b!#6[BaO4S:2O1ftQ8;Q:2!#6[>a!#6[Sa!#6[?a!#6[;aO4fpfl!#6[9a!#6[;aO4fP!#6[9aO4fh!'+\$C!s|<D!s`;Dfd!#6[9a!#CEBa!#6X-<!#6X7<O3O3f8!#6X3b!#6X%`!#6XF!w3$fXf\f@fTf4!#6XIafpflftfhfdf`!%_e,@!#6X\b!s~,`!#6Xob!#6X%afXfT!#6X\aO7S:3!#6X1:3!#6XNa!#6XBa!#6X4<!#6X0P!#6X9a!#610L!#6X9!sM2H!#6X9a!#6X,d!#6X9a!#6X@!zP0c!#3WBbO4S:4O1fuQ8;Q:4!#3W>b!#3WSb!#3W?b!#3W;bO4fqfm!#3W9b!#3W;bO4fQ!#3W9bO4fi!'&n$C!s|<D!s`;Efe!#3W9b!#3WBb!#3W-=!#3W7=O3O3f9!#3W3c!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WGbfqfmfufi!#Ox%!%^c&A!#3W\c!s~,a!#3Woc!#3W%bfYfU!#3W\bO7S:5!#3W25!#3WNb!#3WBb!#3W4=!#3W0Q!#3W9b!#300M!#3W9!sM2I!#3W9b!#3W,e!#3W9b!#3W>!#C%Q]p+04_O2S:!,e2D4!+Rbf!z+%_O5S:7p!#7p%:!,e2V4lQ:7Q:6!sk%!#C@5!+Rb%4!+Rb%!}Z'e!#6aBdO4S:8O1fwQ8;Q:8!#6a>d!#6aSd!#6a?d!#6a;dO4fsfo!#6a9d!#6a;dO4fS!#6a9dO4fk!'%'$C!s|<D!s`;Gfg!y>:d!#6aBd!#6a-?!#6a7?O3O3f;!#6a3f!#6a%d!#6aFeO4O3f\f`fDfXf8f4!#6aGeftfpfxfl!#C<%!%PY&D!#6a\f!s~,d!#6aof!#6a%ef\fX!#6a\eO7S:9!#6a29!#6aNe!#6aBe!#6a4@!#6a0T!#6a9e!#6:0P!#6a9e!#Ca3[!sM=!sJ%h!#6a9e!#6a@!zN-g!zN&e!zNGf!zN$]fafEfYf9f5!zNHffufqfyfm!#>3%U!#>3&!zN]g!s~,e!zNpg!zN&ff]fY!zN]fO7S:!'/t2:!'/tOf!zNCf!zN5A!zN1U!zN:f!z#1Q!zN:f!#>X3[!sM=!sJ%i!zN:f!zN=!#>/Qap+04cO2S:!/FgD4!+Hgf!z&%cO5S:<p!~e&:!/FgV50Q:<Q:;!sk%!#>/5!+Hg%4G!#>/0i!}X&g!}XGh!}X$_fcfGf[f;f7!}XHifxftf|fp!#9&%X!#9&&!}X]j!s~,h!}Xpj!}X&if`f\!}X]iO7S:=!}X3=!}XOi!}XCi!}X5D!}X1X!}X:i!}11T!}X:i!#9O3[!sM=!sJ%l!}X:i!}X?!yUBjfyfuf}fq!#81%!%;L&I!yU]k!s~,i!yUpk!yU&jfaf]!yU]jO7S:>!yU3>!yUOj!yUCj!yU5E!yU1Y!yU:j!y-1U!yU:j!#8V3[!sM=!sJ%m!yU:j!yU;!#8,Qep+04gO2S:!13-D4k!#8,f!z$$gO5S:@p!}j&:!13-V54Q:@Q:?!sk%!#8,5!+9H%4!+9H$!|_@lf{fwp+01@fsfo!$8c$!%UJ&!|b]n!tT$f|fxfl!|bpn!|b&mfdf`!|b]mO7S:!''R2:!''ROm!|bCm!|b5H!|b1\!|b:m!|;1X!|b:m!#7`3[!sM=!sJ%p!|b:m!|b=!xoYo!ws$f}fyfm!xop!,dY%4nfefa!xo]nO7S:B!xo3B!xoO!,dYB4n!xo5I!xo1]!xo:!,dA1Y!xo:n!#6z3[!sM=!sJ%q!xo:!,dh9!#6QQip+04kO2S:C!#6QDo!#6Qf!y~$kO5S:Dp!}&&:C!#6QV8Q:DQ:!u<$!+$o65!+$o%4!+$o$!{yV51p+050!#6i${fo!{|o5!,Km%51fhfd!{|\51O7S:E!{|3E!{|N5!,KmB51!{|5L!{|1`!{|95!,KU1\!{|9!sM3X!{|95!,K|-t!{|95!,K|9!x#n!,Ac%52fife!x#]2O7S:F!x#3F!x#O!,AcB52!x#5M!x#1a!x#:!,AK1]!x#:2!#5L3[!sM=!sJ%u!x#:!,Ar7!#4{Qm!#4S$2S:G!#4{C5!'nvf53!t@%5S:H!|8':G!#4{V<Q:HQ:G!sk%!#4{5!'nv%4!'nv$!{1j!,7\%54fkfg!{1]5O7S:I!{13I!{1O!,$bB55!{15P!{11d!{1:!,$J1`!{1:5!#4Y3[!sM=!sJ%x!{1:!,$q7!v{[6O7S:!&vq2:!&vqN56!v{C6!v{5Q!v{1e!v{:6!vT1a!v{:6!#3U3[!sM=!sJ%y!v{:6!v{5!#3+P!#=l$3O2S:!&v-D57!#3+f7!t@%5S:L!y6&Q:!&v-V5@Q:LQ:!}j$!'[g65!'[g%4!'[g$!z,W8O7!z&2!siT9O7!z\O9!z\C9!z\5T!z\1h!z\:9!z51d!z\:9!#3$3[!sM=!sJ%|!z\:9!z\7!vk_:!vkQ!+]dB5:!vk5U!vk1i!vk:!+]L1e!vk::!~p4[!sM=!sJ%}!vk:!+]s3!~GR5p!}w$2S:M!~GE;!~Gg;!t@%5S:N!x|&Q:M!~GWDQ:NQ:M!sk%!~G6!'H:%4!'H:$!yu]<!yuQ!+D`B5=!yu5X!yu1l!yu:!+DH1h!yu:=!~14[!sM=!sJ$p+01!+6S95!+Dr3!v%M!+9DB5>!v%5Y!v%1m!v%:!+9+1i!v%:>!}G4[!sM=!v%+B!v%:!+9V1!|yR9p!|Q$2S:O!|yE!'3Jf5?!t@%5S:P!z7':O!|yWHQ:PQ:O!sk%!|y6!'3J%4!'3J%!y3H!+-'B5A!y35\!y31p!y3:!'w]1l!y3:A!|]4[!sM=!y3+E!y3:!'x/1!uN=B!uN5]!uN1q!uN:B!u#1m!uN:B!|&4[!sM=!uN+!'iV9!sM%!{YZ=p!{1$2S:!1QkD5!2}=f5!tE$?O5S:R!yZ':!&uvV5LQ:RQ:Q!sk%!{Y6!&uv%4!&uv$!xX9D!xX5`!xX1t!xX:E!x11p!xX:E!{O4[!sM=!xX+!'PF9!sM%!z~/!u//a!u/1u!u/:!'Q}1q!u/:F!{04[!sM=!u/+!'D`95!'RO,!z_RA!yJ$O2S:!2x>D5!3%^f5G!t@%5S:T!w:&Q:!2x>V5PQ:TQ:!x#&!z_6!&_r%4!&_r%!x9-c!x91x!x9:!'8V1t!x9:I!zi4[!sM=!x9+!''M95!'9$,!sz,y!tp:!'+m1u!tp:J!zR4[!sM=!tp+N!tp:!',?'!z%RE!yY%2S:!1U'D5!&I@f5K!t@%5S:V!vy&Q:!1U'V5TQ:VQ:U!sk%!z%6!&I@%4k!#>=+f{!wz:!&yF1x!wz:M!z;4[!sM=!wz+Q!wz:!&lN'!yj0!tG8N!yj4[!sM=!tG+!&]Z9!sM%!yATI!xq%2S:!2~~D5O!yAgO!t@%5S:X!vN&Q:!&m8V5XQ:XQ:W!sk%!yA6!&2_%4o!yA1!wQ8P!yA4!wQ8Q!wQ1!&D\9!sM%!xp2!sv8R!sv1!&8Q9!sM&!xGQM!ww%2S:!1VXD5S!xGg!y9&5S:Z!u{&Q:!1VXV5\Q:ZQ:Y!sk%!xG6!%sQ%53!xG1!w$8T!w$1!%wt95UO4O3p!/IB%5VQ5[Q1>Q1AO1!/rC'5VO2O2p+03!1w{$g00Q=S:[!t'%!#419VO4S:\g05TlS:!&]^/!s<$VGS:!-yx/!$Y$7!sl%_Q2<O3S:`Q!3kp&!$Z68!sT%a!sT&bO1S:c!#;++!t~+:_Q1X!3c,$3Q:[Q:`!s?-o!s?&!#4v/!$EiE5!%|O%!+GS%!v;,Z!tw<d!sT%!tJ&d!tJ/Q2=!ub,!$^A:!tA$1!sk$O!/ax%Q1HQ28!sU:WO4S:eO!sw$:eO1S:fO2g01A>S:gQ2Z!vs:!s]$h!/bh%!1gH%:[Q:b!u0'a!$^J8!u[%i!uE+!/9e&:iO2Q2>Q:i!/mo%1oQ1[O1S:jO2S:k!w@+GQ2<!$`_8!up$!xC1!~<9!tQ$lQ2o!xX%!u#&lg05WbS:m!s<4YDS:n!wZ,lg05ZgS:oO3S:p!ya-bQ1Og05\I!t=,O2S:qg05]fS:r!yDD!vs$sO3g05_@!sk1t!w/0cQ88!s\%!st$1OQ:qQ!t/FXO4O3S:ug05`]!sA,f0O3S:vO3i2x1!/7{$xO2!t>+g05b:S:w!vj:Q!#gh$11!w8$!wi&f0O2S:xQ2>f0!3mC,;O1O1S:yO1O2S:zO2i2y1c!t@$yS:{g05c\S:|!t8%Q!3xC4!xU+!|_3A!xW<}!~6-!x0&}!|,%!w|%p!~/-Z!w\<~!}?,S;!#Y^&!#5:8WO4S;1Q:^O3S;2!vf+!sY&B!vd<<O!$+H5!s$/!uh0;1Q!#6?&;!#4B-@!ta<!#46$S;4!#3K+:h!s:&5O1S;6!t573!#5m0;4!s?-!#5mE:s!#5V6:~!s:%;0!#5+1:f!#4hLXO4S;7!#4h$;7O1O2Q!#4`>X!yM%!#4]/;5!v#,!#4]8!vX$8!#4]3;8!#4]$;8Q!#4JHW!#4JI!t>$9!#4J1;9Q!#4E0;9Q!#4@,;9Q:oO3S;:!x/,!uP%:qQ:uQ!#3C0;6!#3CY!#@J$:v!1%i%!#3$-Q!~{9W!~{/:{Q!~7BW!~7L!vD$;!~74;;!~7-;:Q!~7BXO4!{&,!sP'Y!sP;:^O3!~'HW!~'F!#F;QRp+05TO2S;<!#F;D!3HAf5X!t@%5S;=p!#4O%;<!#F;VaQ;=Q;<!sk%!#F;5Z!#F;%8O:f0Q!#DmAYO4S;>Q!#Dh0;>Q!#DcFY!w]&!#D]B!sN'O1O!#5e4!t%9ZO4S;?!#6#0!tj&?!#CU-;?!#Dy]Z!#DyN!t`$@!tJ0@!#DyTZ!#DyP[O4S;A!#77%AO1S;B!#7:A!sX$C!#7=3!we?!uP$D!#:U%E!uS'D!#7e9!sT$F!#7e4F!#7e%F!#7eIZ!#7eI!t>$G!#7e2G!#7e2G!#7e/G!#7e%H!z/,!uP%!#7>H!vc$IO3!#8612:Q;EO1!#8;Y\O4O3S;J!#8>OZ!#8>PZ!#8>K!vu$K!#8>4K!#8>-HQ!#8>A!vG$L!#CO-M!sV'Y!sV:!#8DLZ!#8DG!#3QC!tr$N!#3Q7N!~,0N!#3QG!y-$!#3:3;L!#B]%M!~h2;B!~LM\O4S;O!~L&O!#B]C\!#B]5!tC&C!~+&P!s7,!~+9!v;$Q!~+5Q!~+&Q!~+J[!~+J!t>$R!~+3R!~+3R!~+0R!~+&S!xb,!uP%:qQ;J!}[6P!}[\]!#BpS[!}XQ[!}XL!vI$T!}X5T!}X/S!}XC\!#BpK\!}RO[!}RD!#BnQVp+05XO2S;!#mgE!3`nf5\!t@%5S;!tJ$ZO4Q;!#mgWeQ;VQ;U!sk%!#Bn5^!#Bn%<!#Bn1@!z?:S;W!#4\7W!#4\/W!#A/]^!#A/N^O4S;X!tJ0X!#A/T^!#A/P_O4S;Y!#5a%YO1S;Z!#5dA!sX$[!#A/O!uP$\!#6%%]!uS'\!#6%9!sT$^!#6%4^!#6%%^!#6%I^!#6%I!t>$_!#6%2_!#6%2_!#6%/_!#6%%`!#6%,!uP$!#5UH!vc$a!#A/7]!#6R[`!#A/$b!#6UO^!#6UP^!#6UK!vu$c!#6U4c!#6U-`!#6UB!vG$!#gq,S;e!sV'Y!sV:!#6[L^!#6[E!#@&8a!#@&7!#iw%;e!}c2;Z!}GM`O4S;f!}G&f!#@&C`!#@&<[!}#&g!s7,!}#9!w&$h!}#5h!}#&h!}#J_!}#J!t>$i!}#3i!}#3i!}#0i!}#&j!}#-g!|&&;b!|V6g!|V\aO4S;k!#@,Q_!|VQ_!|VL!vL$l!|V5l!|V/j!|VC`!#@,K`!|PO_!|PB!#@'QZp+05\O2S;!2&~D5!3vXf5`!t@%5S;np!~p&;!2&~V5iQ;nQ;m!sk%!#@'5!3vX%5@!$F',!#3Z0k!#>iLbO4S;o!#>i/o!#>iTb!#>iPcO4S;p!#4H%pO1S;q!#4KA!sX$r!#>iO!uP$s!#4h%t!uS's!#4h9!sT$u!#4h4u!#4h%u!#4hIb!#4hI!t>$v!#4h2v!#4h2v!#4h/v!#4h%w!#4h,!uP$!#4<H!3s|$!#564t!#56[d!#>f$x!#56Ob!#56Pb!#56K!vr$y!#564y!#56-w!#56B!z%$z!#>f-{Q!#5<>c!#5<Nb!#5<C!#<f-z!#>D%{!}>2;q!|zMdO4S;|!|z&|!#>DCd!#>D<r!|Z&}!s7,!|Z9!v`$~!|Z5~!|Z&~!|ZJc!|ZJcO4S<0!|Z2<0!|Z2<0!|Z/<0!|Z%<!#iW,!uP%:qQ;x!|46}!|4\e!#WHSc!|1Qc!|1L!vI$2!|14<2!|1-<1!|1Cd!#>AKd!|'Oc!|'@!#>?Q^p+05`O2S<!3t;D5!42Sf5d!t@%5S<4p!~I&<!3t;V5mQ<4Q<3!sk%!#>?5!42S%5D!#WD1Z!z;:S<5!#=w-<5!#=wTf!#=wPgO4S<6!#3{$<6O1S<7!#3~A!sX$8!#=wOfO4S<9!#4C$<!u8'<9!#4C9!sT$;!#4C3<;!#4C$<;!#4CIf!#4CI!t>$<!#4C2<!#4C2<!#4C/<!#4C%=!#4C+!uP%!#3oHg!#=w8<:!#4i[hO4O3S<>!#4lOf!#4lPf!#4lK!vr$?!#4l4?!#4l-=!#4lBg!#4lKg!#4lNf!#4lA!|u-<7!|YMhO4S<@!|Y&@!#=VCh!#=V;<8!|9&A!s7,!|99!}B$B!|95B!|9&B!|9Jg!|9J!t>$C!|93C!|93C!|90C!|9&D!|9-A!{?&<>!{k6A!{k\i!#=VSg!{hQg!{hL!vI$E!{h5E!{h/D!{hCh!{hLh!{hOg!{h>!#=TQbp+05dO2S<F!#=TD!4Ecf5h!t@%5S<Gp!~+&<F!#=TU61Q<GQ<F!sk%!#=T5!4Ec%5!4Ec$!#<iDi!#<iPjO4S<H!#36%H!#36C!sU$I!#39:I!#39%J!s7,!#398!sm$K!#394K!#39%K!#39Ij!#39I!t>$L!#392L!#392L!#39/L!#39%M!#39,J!~eMk!#<L9J!#3_[l!#<L$N!#3bOj!#3bPj!#3bK!vr$O!#3b4O!#3b-M!#3bBk!#3bKk!#3bNj!#3b?!#DZCkO4S<P!{4&Q!uP'P!{4:!sT$R!{45R!{4&R!{4Jk!{4J!t>$S!{43S!{43S!{40S!{4&T!{4-Q!z:&<N!zf6Q!zf\m!#;GSk!zcQk!zcL!vI$U!zc5U!zc/T!zcCl!zcLl!zcOk!zc<!#;EQfp+05hO2S<V!#;ED!4Vdf5l!t@%5S<Wp!|}&<V!#;EV5Q<WQ<V!sk%!#;E5!4Vd%5L!#Qs1>!z7:S<!$$W/<X!}j:!%ib%!}g0!sP9nO4S<Y!~%&Y!~%Jn!~%J!t'$Z!~%3Z!~%3Z!~%0Z!~%&[!~%,!v4?n!y}&S<\!}zMo!#:\9\!~t[60!#:\$]!~wPn!~wQn!~wL!w?$^!~w5^!~w/[!~wCo!~wLo!~wOn!~w>!znDoO4S<_!zn&_!znJo!znJ!t'$`!zn3`!zn3`!zn0`!zn&a!znIo!zn+b!yt&<]!zH6b!zH\1!#:>So!zEQo!zEL!vn$!$-&4<!$-&-<a!zEB60!zEK!sP$!zELo!zE:!#:<Qjp+05lO2S<d!#:<C!to$!#:<b60!t@%5S<e!|]'<d!#:<V9Q<eQ<d!sk%!#:<462!#:<%P!#N[$!}O@61O4S<f!}O&f!}OI62!}OI62O4S<g!}O3g!}O3g!}O0g!}O&h!}OH62!}O+i!|{M3!#9?9i!}u\4!#9?$j!}xO!u2%!}xL!w=%!}xG!w?%k!}x5k!}x/h!}xC3!}xL3!}xN!wx+!}x5!z4A3!z4J3O4S<!$w|2<l!z43l!z40l!z4&m!z4I3!z4+n!y:&<j!yf6n!yf\5!#8]R!ta%!ycM3!ycL!vn$o!yc5o!yc/m!ycC4!ycL4!ycO3!yc8!#8[Qnp+060O2S<p!#8[D4!#8[f4!t@%5S<q!{y'<p!#8[V=Q<qQ<p!sk%!#8[56!#8[%T!$6#$!|m>5!|mJ6O4S<r!|m3r!|m3r!|m0r!|m&s!|mI6!|m+!$29L67!#7{9!$29[68!#7{$u!}>P6!}>Q6!}>L!w?$v!}>5v!}>/s!}>C7!}>L7!}>O6!}>:!yeD7O4S<w!ye3w!ye3w!ye0w!ye&x!yeI7!ye+y!xk&<u!y?6y!y?\9!#7TS7!y<Q7!y<L!vn$z!y<5z!y</x!y<C8!y<L8!y<O7!y<6!#7RP62p+064O2S<!1kLD!tk$!#7Rc8!t@%5S<|!{P'<!1kLV6AQ<|Q<{!sk%!#7R5:!#7R%X!#\E0!uQ99O4S<}!|F3}!|F3}!|F0}!|F$!|CI:!|C+~!{oM;!#7&9~!|i\<O4O3S=0!|lP:!|lQ:!|lL:O4S=1!|l4=1!|l-!w|?:O4!wI$!}6C;!}6L;!}6O:!}68!xvA;!xv'=2!w|&=0!xP5=2!xP\=!#6;S;!xMQ;!xML;O4S=3!xM53!xMJ;!xMJ<!xML<!xMO;!xM4!#6[Q6p+068O2S=4!#6[D<!#6[f<!t@%5S=5!z_'=!1maV6EQ=5Q=4!sk%!#6[5>!#6[%\!$V0->!zN:!vd$!{$M>!#5L8!t3?>!wq'!|D[@!|DT>!|DQ>!|DL>O4S=6!|D56!|DJ>!|DJ?!|DL?!|DO>!|D6!x-D?!x-cA!x-T?!x-Q?!x-L?O4S=7!x-57!x-J?!x-J@!x-L@!x-O?!x-2!#5JQ:p+06<O2S=!5y=D!tg$!#5Jc@!t@%5S=9!z>'=!5y@V6IQ=9Q=8!sk%!#5J5B!#5J%`!$6e0!{89A!{8cC!{8TB!{8QB!{8LBO4S=:!{85:!{8JB!{8JC!{8LC!{8OB!{84!v`;C!v`QC!v`LCO4S=!%M/4=;!v`JC!v`JD!v`LD!v`OC!v`0!~pR>p!~H$2S=!%M;D!te$!~pdD!t@%5S==!xn'=!%M;V6MQ==Q=<!sk%!~p6F!~p&d!#Pq$!yj8E!yjQF!yjLFO4S=>!yj5>!yjJF!yjJG!yjLG!yjOF!yj2!vAMG!vALGO4S=!$U44=?!vAJG!vAJH!vALH!vAOG!vA-!}'RBp!|[$2S=@!}'EH!}'gH!t@%5S=A!xM'=@!}'WQQ=AQ=@!sk%!}'6J!}'&h!}'$!yKKI!yKLJO4S=B!yK5B!yKJJ!yKJK!yKLK!yKOJ!yK-fv!&<58!sx$!$3,$!#o&$!$P9:6LO4S=CO1S=DO2Q2>Q=DQ7!&q='!sf,8Q!sL%E!2br$=E!$P1>!s|%FO2S=G!sq0g05e9S=HQ7_O1Q8;!s{&I!s{&IQ7_!sV&g05eVS=J!4un8!t/%KO1Q2=Q=J!#qY9L!$Re$!u=-=!%V~%=F!u[41v!$'y9!t9$L!tp&!%Q|$!6bl=!6lH5O1S=!&p-'=J!%CY8!t{,=!+Ki9!uE5g05g8S=N!u+<O!ud&O!22R%!t,'Z!tOD[!sHDC!sHDD!sHBg05hVS=P!x%I!&%f7!u]%!%Q=%=Q!u]-!|P$g05j4S=R!s`:Q1P!~D$kQ=!&H:&<!}h'!#4E0!~K%=!-g<9!t|7!%H,C!u1%SO3S=T!u6&T!%|q,:O1S=UO2S=V!}C3g05kQS=W!t0-!sn%X!zc&XQ!},0!s^-lnS=Y!s^4Z!tN&ZQ!t;'!#Li&=KQ3q!$\4$GQ!s`0!uJ9!&9R$!~x?MO4S=[O!%wE'!tt&!t?+F!#Mk&!s6%1lQ11!#8I'g05nKS=\!tI;2!$]P$!xE+!#3B8M!5&2$2S=]!x\'Q2Z!x_1Q=!%JC0g05ofS=^!y`<!t|6!#:G9!tw4=]!xc'!z64!tU3!#;T%1!z'%>!%~-%Q:zO!++[$yS=_Q!45e+!#=f%!'dC7!zs$3S=`!{B%2>!u4&=`O2Q=UO2!}z$B!{U<O2!s$Q!#@nQGp+06IO2S=!4UyD6!4gwf6M!t@%5S=bp!#<0%=!4UyV6VQ=bQ=a!sk%!#@n5!4gw%5m!$>o&!#=9ANO4O1S=c!}\&c!#=69!sc9OO4S=dO1S=e!~|&e!}V@!sV$fO2S=g!t31!#=K-!sv$h!sv&h!#=K+Q!#=F;!s}$i!#=FAO!#=F4!$Aa%=f!#=FL!t9$j!tk&jQ!#<iEO!#<iC!th6N!tJ<k!u&&k!#<dFO!#<dCO!#<dCO!#<dC!sH/!#<_8O!#<_I!uX$l!uX&l!#<_2Q!#<Z8O!#<Z/l!#<Z_O!#<ZV!u+$mO3S=n!u1&nQ!#<G4Q!#<B0!sV$o!y_&oQ!{w0!sY,Y!sY4p!t1&p!#<=4i!#<=PPO4S=qO3S=r!}k@!sN$sO2S=t!#<F:f!#<F>Q!#<A8P!#<AK!tO$u!#<D%v!#<D=s!#:m0!#<?8O!#<?P!tu4=v!#<?=s!#<?6!#;|LO!#;|$w!#;|2w!#;|CO!#;|X!#83F!wE$xO1S=y!zm&yQ=tO!#7f;!sQ$z!sQ&z!#7f0=u!#7LAP!#5b4s!{X&s!#7LL!u%${!tQ&{!#7LFP!#7LCP!#7LI!tJ$|!u&&|!#7LFP!#7LCP!#7LCP!#7LCP!#7LCP!#7LI!uX$}!uX&}!#7LIP!#7L/}!#7L_P!#7L@!#5'$!%Hk%=~!#72DqO3S>0!yE%>0!{C1!sY,r!sw&r!#6x4u!#6xPQ!#L7CQO4S>!~-$!#6o8s!#6oUQ!#6oKQ!#L2&>2!#6l<!tm$!#6lCP!#6lP!tr4>2!#6l<!tP3!#6lRPO4O3S>3!#6l1>3!#6lCP!#6lT!#KhQKp+06MO2S>!$1sE!5'Ff6Q!t@%5S>5p!#;m%>!$1sWZQ>5Q>4!sk%!#Kh5!5'F%61!#Kh1!#9v:RO4O1S>6!}V&6!|G@R!yW%O!#::8!t/9S!t/%7!t/&7!#K9FSO4S>8!#:kAS!#4V4>!ss<9!#3e$>9!#;,L!s^$:!u,&:!#;,FS!#;,CS!#;,I!tJ$!%K2%>;!#;,FS!#;,CS!#;,CS!#;,CS!#;,CS!#;,I!uX$<!uX&<!#;,IS!#;,-><!#;,_S!#;,@8!w^==O3S>>!u1&>!#;GC!sV%?!y_&?!|o&>9!|X0!sa,Y!sa4@!t9&@!#;a3>8!#;aPTO4S>AO3S>B!~F@!sN$CO2S>D!#;j9>9!#;jUT!#;jK!tO$E!#;m%F!#;m=C!#;mFS!#;mP!tu4>F!#;m=C!#;m`S!#;m$G!#;m2G!#;mCS!#;mV!#7]KT!#7]$H!zu&H!#7]0>E!#7CAT!|l4>C!{,&C!#7%L!xu$!#sh%>I!#7%FT!#7%CT!#7%I!tJ$!3Y1%>J!#7%FT!#7%CT!#7%CT!#7%CT!#7%CT!#7%I!uX$!%HA%>K!#7%IT!#7%/K!#7%_T!#7%@!#4X$L!to&L!#6gD!sV$M!yE&MQ>DO!#6_5>!%W>%>B!#6M4E!#6MPU!#K0CUO4S>NO!#K0:>C!#6DUU!#6DKU!#K0'O!#6A=N!#6AFT!#6AP!tr4>O!#6A=N!#6A`T!#6A$P!#6A2P!#6ACT!#6AR!#K-QOp+06QO2S>!'CWD6!5Fkf6U!t@%5S>Rp!#;@%>!'CWV6^Q>RQ>Q!sk%!#K-5!5Fk%65!#K-,!#9KCV!#9K$S!}Y&S!#J&FWO4S>T!#9eAW!#3P4>!ss<U!~_&U!#:#L!s^$V!u,&V!#:#FW!#:#CW!#:#I!tJ$W!u&&W!#:#FW!#:#CW!#:#CW!#:#CW!#:#CW!#:#I!uX$X!uX&X!#:#IW!#:#/X!#:#_W!#:#@8!w^=YO3S>!$&c%>Z!#:AD!sV$[!y_&[!#J&&U!#3d&!#:I0!#J&0!sa$\!t9&\!#:[4T!#:[PXO4S>]O3S>^!#:a?!sN$_O2S>`!#:d:U!#:dUX!#:dK!tO$a!#:g%b!#:g=_!#:gFW!#:gP!tu4>b!#:g=_!#:g`W!#:g$c!#:g2c!#:gCW!#:gT!{u$>a!#6WAX!|$4>!%Jz%>_!#6=L!x1$d!{\&d!#6=FX!#6=CX!#6=I!tJ$e!u&&e!#6=FX!#6=CX!#6=CX!#6=CX!#6=CX!#6=I!uX$!$&L%>f!#6=IX!#6=/f!#6=_X!#6=@!#3l$g!to&g!#5{D!sV$!$,z%>hQ>`O!#5s5>!&YM%>^!#5a4a!#5aPY!#I>CYO4S>iO!#I>;_!#5XUY!#5XKY!#I>'j!#5U=i!#5UFX!#5UP!tr4>j!#5U=i!#5U`!';0$>k!#5U2k!#5UCX!#5UP!#I<Q!t1$UO2S>!2Q-D6!5a+f6Y!t@%5S>mp!#:R%>!2Q-V6bQ>mQ>!s1$!5a+66!5a+%6!5a+$!#HR;Z!#4|-!#8v7[!~a5>!sN:S>!$1?%>n!#98L!s^$!$1G%>o!#98F[!#98C[!#98I!tJ$!$28%>p!#98F[!#98C[!#98C[!#98C[!#98C[!#98I!uX$q!uX&q!#98I[!#98/q!#98_[!#98@8!w^=rO3S>!$-C%>s!#9RD!sV$t!y_&t!#HO&n!~w'!#HO>!sa$!&TP%>u!#9l3!|I9[!6ND%!#:'K\O4S>vO3S>w!#:1?!sN$xO2S>y!#:4:n!#:4U\!#:4K!tO$z!#:7%{!#:7=x!#:7F[!#:7P!tu4>{!#:7=x!#:7`[!#:7$|!#:72|!#:7C[!#:7R!#6a=\!|24>x!zK&x!#6GL!w|$}!{f&}!#6GF\!#6GC\!#6GI!tJ$!$2X%>~!#6GF\!#6GC\!#6GC\!#6GC\!#6GC\!#6GI\O4S?!}>$>Q?0!#6GI\!#6G-?0!#6G_\!#6G@>vO3S?1!to&1!#6,D!sV$2!yE%?2Q>yO!#5}5>w!xB&w!#HY4z!#5TP]!#HYC]O4S?3O!#HY;x!#5KU]!#5KK]!#HY&?4!#5H<!tm$!#5HC\!#5HP!tr4?4!#5H<!tP3!#5HR!'?1$?5!#5H1?5!#5HC\!#5HN!#HWQWp+06YO2S?!,F{D6!5{Ff6]!t@%5S?7p!#:C%?!,F{V6fQ?7Q?6!sk%!#HW5!5{F%6=!#HW&!#8R8^!~=5!|38_O4S?!'X>%?8!#8lL!s^$9!~M&9!#8lF_!#8lC_!#8lI!tJ$:!u&&:!#8lF_!#8lC_!#8lC_!#8lC_!#8lC_!#8lI!uX$!$7<%?;!#8lI_!#8l/;!#8l__!#8l@8!w^=<O3S?=!u1&=!#9-C!sV%>!y_&>!#7w%?8!~U'!#H5=!sa%?!t9&?!#H5I_!#H5R`O4S?@O3S?A!#9e?!sN$BO2S?C!#9h9?8!#9hU`!#9hK!tO$D!#9k%E!#9k=B!#9kF_!#9kP!tu4?E!#9k=B!#9k`_!#9k$F!#9k2F!#9kC_!#9kP!z9-?!$+<%?B!#5{L!wX$G!{B&G!#5{F`!#5{C`!#5{I!tJ$H!u&&H!#5{F`!#5{C`!#5{C`!#5{C`!#5{C`!#5{I!uX$I!uX&I!#5{I`!#5{/I!#5{_`!#5{@!#3;$!$8#%?J!#5aD!sV$!5%l%?KQ?CO!#5Y5?A!sw&A!#5G3!~[%!#50La!#GiCaO4S?!{T$!#5#8B!#5#Ua!#5#Ka!#Gi'M!#4|=L!#4|F`!#4|P!tr4?M!#4|=L!#4|`!'Ek$?N!#4|2N!#4|C`!#4|L!#GgQ[p+06]O2S?!+XbD6!6=]f6a!t@%5S?Pp!#9u%?!+XbV6jQ?PQ?O!sk%!#Gg5!6=]%6A!$W^0!{g9bO4S?!%2Y%?Q!#8HLcO4S?R!~%&R!#8HFc!#8HCc!#8HI!tJ$S!u&&S!#8HFc!#8HCc!#8HCc!#8HCc!#8HCc!#8HI!uX$!%5#%?T!#8HIc!#8H/T!#8H_cO!#GEU!u+$UO3S?V!u1&V!#8bD!sV$!5%`%?W!#7S?!t-$X!~M'!#G_>!s{$!&Vh%?Y!#G_Ic!#G_RdO4S?ZO3S?[!u-@!sN$\O2S?]!#9^:X!#9^Ud!#9^K!tO$^!#9a%_!#9a=\!#9aFc!#9aP!tu4?_!#9a=\!#9a`c!#9a$!%752?!%75Dc!#9aN!#5uC!w8$!5\s%?a!#5uFd!#5uCd!#5uI!tJ$b!{c&b!#5uFd!#5uCd!#5uCd!#5uCd!#5uCd!#5uI!uX$!%7p%?c!#5uId!#5u/c!#5u_d!#5u@!~s%d!to&d!#5[D!sV$!%9Q%?eQ?]O!#595?!55f%?[!#G?4^!#4hPe!#G?CeO4S?fO!#G?;\!#4_Ue!#4_Ke!#G?'g!#4\=f!#4\Fd!#4\P!tr4?g!#4\=f!#4\`!'ND$?h!#4\2h!#4\Cd!#4\J!#G=Q_p+06aO2S?!6dFD!wl$!#G=ce!t@%5S?jp!#9S%?!6dFV6nQ?jQ?i!sk%!#G=5g!#G=%E!#G=,!#7f;fO4S?k!}G&k!#7fFg!#7fCg!#7fIgO4S?!%>[%?l!#7fFg!#7fCg!#7fCg!#7fCg!#7fCg!#7fI!uX$m!uX&m!#7fIg!#7f/m!#7f_gO!#F]U!u+$nO3S?o!u1&o!#8$D!sV$p!y_&p!#6q?!t-$q!}m'!#F]>!s{$!%1]%?r!#F]Ig!#F]RhO4S?sO3S?t!u-@!sN$uO2S?v!#8|:q!#8|Uh!#8|K!tO$w!#9#%x!#9#=u!#9#Fg!#9#P!tu4?x!#9#=u!#9#`g!#9#$y!#9#2y!#9#Cg!#9#L!#5;=h!#5;Ch!#5;I!wz$z!{%&z!#5;Fh!#5;Ch!#5;Ch!#5;Ch!#5;Ch!#5;I!uX${!uX&{!#5;Ih!#5;/{!#5;_h!#5;@!~9%!%CG%?|!#4yD!sV$!$5F%?}Q?vO!#4W5?t!sw&t!#E{4w!#4-Pi!#E{CiO4S?~O!#E{;u!#3}Ui!#3}Ki!#E{&@0!#3z=~!#3zFh!#3zP!tr4@0!#3z=~!#3z`!'VH$@1!#3z1@1!#3zCh!#3zH!#EyQcp+06eO2S@2!#EyDi!#Eyfi!t@%5S@3p!#8o%@!5;fV72Q@3Q@2!sk%!#Ey5k!#Ey%I!$-y'!#7+7j!#7+Ck!#7+IkO4S@4!}h%@4!#7+Fk!#7+Ck!#7+Ck!#7+Ck!#7+Ck!#7+I!uX$5!uX&5!#7+Ik!#7+-@5!#7+_kO!#EAU!u+$6O3S@7!u1&7!#7FC!sV%8!#7F$@8!#67?!t-$!%;=F!s{%!$3Q%@:!#EAIk!#EARlO4S@;O3S@<!u-@!sN$=O2S@>!#8B9@!%;TVl!#8BK!tO$?!#8E%@!#8E<@=!#8EFk!#8EP!tu4@@!#8E<!tP3!#8ERk!#8E$A!#8E2A!#8ECk!#8EJ!#4o=l!#4oI!wV$!$-7%@B!#4oFl!#4oCl!#4oCl!#4oCl!#4oCl!#4oI!uX$!%=G%@C!#4oIl!#4o/C!#4o_l!#4o@!}m%!&4e%@D!#4UD!sV$!&4o%@EQ@>O!#435@<!sw&<!#3y3!}5%!#3bLm!#DuCmO4S@FO!#Du:@=!#3YUm!#3YKm!#Du'G!#3V=F!#3VFl!#3VP!tr4@G!#3V=F!#3V`!'^q$@H!#3V2H!#3VCl!#3VF!#DsQgp+06iO2S@I!#DsDm!#Dsfm!t@%5S@Jp!#8I%@I!#DsV6Q@JQ@I!sk%!#Ds5o!#Ds%M!#Ds'!#6`7n!#6`IoO4S@!%Eq%@K!#6`Fo!#6`Co!#6`Co!#6`Co!#6`Co!#6`I!uX$!%FZ%@L!#6`Io!#6`/L!#6`_o!#DQV!u+$MO3S@N!u1&N!#6zD!sV$O!#6z%O!#5k?!t-$P!|k'!#DQ>!s{$!$2a%@Q!#DQIo!#DQQ70O4S@RO3S@S!u-?!sN%TO2S@U!#7v:P!#7vT70!#7vJ!tO%V!#7y%W!#7y=T!#7yFo!#7yO!tu5@W!#7y=T!#7y`o!#7y$X!#7y2X!#7yCo!#7yH!#4KB!w2%!$1^%@Y!#4KE!v?$!#4K?!sH1C!sHDD!sHC!#4K7!sH,!#4K@!uX%!%@d%@Z!#4KH70!#4K/Z!#4K^!tw7!#D,/!}I$!$$$%@[!#41D!sV$\!#41%\Q@UO!#D,6!$=4%@S!#D,4V!#3>P1!#D,B71O4S@]O!#D,;T!#35U1!#35K1!#D,'^!#32=]!#32E!xe%!#32L!tr4@^!#32=]!#32_!y]$3S@_!#322_!#32B!z?%O!#30A!#D'Okp+06mO2S@`!#D'C7!99ef71!t@%5S@a!#7{&@`!#D'V:Q@aQ@`!sk%!#D'47!99e%6Q!$I20!#6<82O4S@!$87%@!$87F73!#6<C3!#6<C3!#6<C3!#6<C3!#6<I3O4S@!$87%@!$87I73!#6</!$87_!tw7!#CaC!u+%dO3S@!%GS%@e!#6VD!sV$f!#6V%f!#5G?!t-$gO!#<S-!#Ca9!s{$!+l2%@h!#CaH73!#CaR4O4S@iO3S@j!u-@!sN$kO2S@l!#7R:g!#7RU4!#7RK!tO$m!#7U%n!#7U=k!#7UF3!#7UP!tu4@n!#7U=k!#7U`3!#7U$o!#7U2o!#7UC3!#7UF!#3i=4!#3iC4!#3iC4!#3iC4!#3iC4!#3iI!y&$!%?y%@p!#3iI4!#3i/p!#3i_4!#C#A!|g$!%?8%@q!#3OD!sV$r!#3O%rQ@lO!#C#6j!sw&j!#C#4m!~\Q5!#C#C5O4S@sO!#C#;k!~SV5!~SL5!#C#'t!~P>!&MiF!xe%!~PM!tr4@t!~P>!&Mi`!y]$3S@u!~P3u!~PD4!~PC!#B}Qop+071O2S@v!#B}D!9BZf75!t@%5S@wp!#7?%@v!#B}V>Q@wQ@v!sk%!#B}5!9BZ%6U!#`&'!#5Z76!#5ZC7!#5ZC7!#5ZC7!#5ZC7!#5ZI7O4S@!%A8%@x!#5ZI7!#5Z/x!#5Z_7!#BEV!u+$yO3S@!$9>%@z!#5tD!sV$!&S8%@{!#4e?!t-$|!{i'!#BE>!s{$!&P7%@}!#BEI7!#BER8O4S@~O3SA0!u-@8O4SA1O2SA!#6p;|!#6pU8!#6pK!tO$3!#6s$A!%=s=A1!#6sF7!#6sP!tu4A!%=s=!tP3!#6sR7O4O3SA!%=s2A!%=sC!{X%O!#6s?!#3E=8!#3EC8!#3EC8!#3EC8!#3EI!x^$6!{e%A6!#3EI8!#3E-A6!#3E_8!#AyA!|C$!$0X%A!$0XE!sV$!$0X%A8QA!~a8A!%Kc%A0!~O4!{c%!~8M9!#AyC9O4SA9O!~/;A1!~/V9!~/L9!#Ay&A:!~+>9!~+G8!~+Q!tr4A:!~+>9!~+a!'|$$A;!~+3;!~+D8!~+A!#AwP73p+075O2SA!'IAD7!9L`f79!t@%5SA=p!#6q%A!'IAV7BQA=QA<!sk%!#Aw5!9L`%6Y!#Aw'!#567:!#56C;!#56C;!#56C;!#56I;O4SA!&Pt%A>!#56I;!#56/>!#56_;!#AUV!u+$?O3SA!&Ql%A@!#5PC!sV%A!#5P%!%CU?!t-%BO!#5r7!#5J/!s{%!$4q%AC!#AUI;!#AUR<O4SADO3SA!'AL?!sN%FO2SAG!#6L:!%7\U7<!#6LK!tO$H!#6O%I!#6O=!$2RF!y~%!#6OL!tu4AI!#6O=!$2R`!zv$3SAJ!#6O2J!#6OC;!#6OB!~y><!~yD<!~yD<!~yJ!x:$!$0+%A!&NwI7<!~y0!&Nw_!tw7!~y/!{w%!$/C%A!&NwD!sV%!&Nw%AMQA!'@Q6QAE!sw&E!#A14H!}lQ=!#A1C=O4SA!&Nw<AF!}cV=!}cL=!#A1'!&Nw=A!&NwF!xe%!}`M!tr4A!&Nw=A!&Nw`!y]$3SA!&Nw2A!&NwC!z?%O!}^<!#A/O7p+079O2SA!&NcD7!9Wff7=!t@%5SARp!#6K%A!&NcV7FQARQAQ!sk%!#A/5!9Wf%6]!#A/'!#4j7>!#4jC?!#4jC?!#4jI?O4SA!$'/%AS!#4jI?!#4j/S!#4j_?!#@eV!u+$TO3SAU!u1&U!#5+D!sV$!&PC%AV!#3u?!t-$W!z}'!#@e>!s{$!&MB%AX!#@eI?!#@eR@O4SAYO3SAZ!u-@!sN$[O2SA\!#6$:W!#6$U@!#6$K!tO$]!#6'%!$/2=A[!#6'F?!#6'P!tu4A!$/2=A[!#6'`?!#6'$!$/22A!$/2D?!#6'@!~U>@!~UD@!~UJ!wn$`!zu&`!~UJ@!~U0`!~U`@!#@AA!{S$a!to&a!~;E!sV$!7H?%AbQA\O!#@A6!$<2%A!'YU4!zs%!}HMA!#@ACAO4SAcO!#@A;[!}?VA!}?LA!#@A'd!}<>c!}<G@!}<Q!tr4Ad!}<>c!}<a@!}<%e!}<3e!}<D@!}<=!#@?Q;p+07=O2SA!69<D7!9cdf7A!t@%5SAgp!#5}%A!69<V7JQAgQAf!sk%!#@?5!9cd%6a!#@?'!#4F7B!#4FCC!#4FICO4SA!$3r%Ah!#4FIC!#4F/h!#4F_C!#?uV!u+$iO3SA!$&0%Aj!#4`D!sV$!%>\%Ak!#3Q?!t-$l!z['!#?u>!s{$!%;[%Am!#?uIC!#?uRDO4SAnO3SAo!u-@!sN$pO2SAq!#5\:l!#5\UD!#5\K!tO$r!#5_%s!#5_=p!#5_FC!#5_P!tu4As!#5_=p!#5_`C!#5_$t!#5_2t!#5_CC!#5_>!~1>D!~1J!wJ$!&Hu%Au!~1JD!~10u!~1`D!#?QA!{/$v!to&v!}oE!sV$w!}o&wQAq!}M7A!%Ce%Ao!#?Q4r!||QE!#?QCEO4SAxO!#?Q;p!|sVE!|sLE!#?Q'y!|p>!&K<F!xe%!|pM!tr4Ay!|p>!&K<`!y]$3SAz!|p3z!|pDD!|p;!#?OQ?p+07AO2SA!+g#D7!9okf7E!t@%5SA|p!#5W%A!+g#V7NQA|QA{!sk%!#?O5!9ok%6e!#?O&!#3z8F!#3zIGO4SA!$0Z%A!'YkI7G!#3z/!'Yk_7G!#?,V!u+$~O3SB!$#<%B0!#4<D!sV$1!#4<$B1!#3,?GO4SB!#8%,!#?,<!s{$3!tS&3!#?,IG!#?,RHO4SB4O3SB5!u-@!sN$6O2SB7!#589B2!#58UH!#58K!tO$8!#5;$B9!#5;<B6!#5;FG!#5;P!tu4B9!#5;<!tP3!#5;RGO!wV$:!#5;1B:!#5;CG!#5;<!}eD!v~$!&Bg%B!&BgI7H!}e/B!&Bg_!w&$!}e>!zc%<!to&<!}KD!sV%=!}K&=QB7!}%7B!%?8%B5!|o4B!'OoP7I!#>aCIO4SB>O!#>a:B6!|OVI!|OLI!#>a&B?!|L>>!|LGH!|LQ!tr4B?!|L>>!|LaH!|L%@!|L3@!|LDH!|L9!#>_Q!s'$EO2SBA!#>_D!9|$f7I!t@%5SBBp!#51%BA!#>_VRQBBQBA!sk%!#>_5!9|$%6i!&3V1!zW8JO4SB!$,B%B!%;5I7K!#3V-!s~9KO4!#3m_K!#>TVKO4SBDO3SB!#|_%BE!#4/D!sV$F!#4/%F!~x@!t-$GO!#>TD!s{%!&Fk%BH!#>TIK!#>TRLO4SBIO3SBJ!u-@!sN$KO2SBL!#5':G!#5'UL!#5'K!tO$M!#5-%N!#5-=K!#5-FK!#5-P!tu4BN!#5-=K!#5-`K!#5-$O!#5-2O!#5-CK!#5-:!}BAL!}BEL!}Bb!+I_A!z@%P!{S&P!}$E!sV$Q!}$&QQBL!|^7B!&Kn%BJ!#>14M!|5Q!+HnC7MO4SBRO!#>1;K!|+V!+HiK7!+Hi'BS!|%>R!|%G!+HdP!tr5BS!|%>R!|%a!+HI$BT!|%3T!|%D!+HI7!#>/QGp+07IO2SB!-vCD7!+H%f7M!t@%5SBVp!#4d%B!-vCV7VQBVQBU!sk%!#>/5!+H%%6!+H%$!#33>N!#33DN!#33a!+@8V7OO4SBWO3SB!$+N%BX!#3MD!sV$!<EE$QBY!~>@!t-$ZO!#=OE!s{$!%6]%B[!#=OIO!#=ORPO4SB\O3SB]!u-@!sN$^O2SB_!#4I:Z!#4IU!+@qK!tO%`!#4L%a!#4L=^!#4LF!+@qP!tu5Ba!#4L=^!#4L`!+@q$Bb!#4L2b!#4LC!+@q7!|2@!+8vA!y0%!%0U%Bc!{pE!sV$!'Ps%BdQB_!{N7B]!sw&]!#<?4`!z}Q!+8vC7QO4SBeO!#<?;^!ztV!+8vK7!+8v'Bf!zq>e!zqG!+8vP!tr5Bf!zq>e!zqa!+8v$Bg!zq3g!zqD!+8v5!#<=QKp+07MO2SBh!#<=D!+8Vf7Q!t@%5SBi!}+&QBh!#<=VZQBiQBh!sk%!#<=5!+8V%71!#k#&!uK9R!#;/VSO4SBjO3SB!+X~%Bk!~=E!sV$!9+[%Bl!}-@!t-$!,mu,!#;/<!s{$!'KU%Bn!#;/IS!#;/RTO4SBoO3SB!&<:?!sN%!}h$r!#39:m!#39U!+0EK!tO%s!#3<%!%-7=Bq!#3<F!+0EP!tu5B!%-7=!tP3!#3<R!+0E$B!%-72B!%-7D!+0E5!{f=!xd%!#~j%B!#~jD!sV%!#~j%BwQBr!{&7B!%8H%B!+\U4!x+%!zYM!+$QC7UO4SB!#~j<B!&A\U7!+$QK7!+$Q'B!#~j=B!#~jG!+$QP!tr5B!#~j=B!#~ja!+$Q$B!#~j2B!#~jD!+$Q3!#:aQOp+07QO2SB!#~bE!+$1f7U!t@%5SB|!|^&QB!#~bW^QB|QB{!sk%!#:a5!+$1%75!#g%1!#:?DV!wU%!#~O%B}!}nD!sm9WO4SB~O3SC0!~0%C!%/j@WO4SC1O!#:VE!s{$!sL$>QC2!#:VIW!#:VRXO4SC3O3SC4!u-@!sN$5O2SC6!#3+9C!$~iV!'xqK!tO%7!#3/$C8!#3/<C5!#3/F!'xqP!tu5C8!#3/<!tP3!#3/R!'xq$C9!#3/1C9!#3/C!'xq3!{4=!xb%!+Qq%C:QC6!zP7C!&<q%C4!z>4!wR%!z#M!'q7C7YO4SC;O!#9|:C5!yvV!'q7K7!'q7'C<!ys>;!ysG!'q7P!tr5C<!ys>;!ysa!'q7$C=!ys3=!ysD!'q71!#9zQ!si$UO2SC>!#9zD!'pof7Y!t@%5SC?!|&&QC>!#9zVbQC?QC>!sk%!#9z5!'po%79!%dI1!#93DZ!wS%@!}<&@!|,@!/k]$!#9,B!t79!'cd$C!'9w%CA!#9DI!'iOR7!'VR$C!+V8?7\O4SCC!~F<!s[9!/ab'!~]P!'i`K!tc%!'HQ%C!'HQ=C!+VLF7!'i`P!tu5C!'HQ=C!+VL`!xz'!'HQ2C!'HQC7!'i`1!#8{3!&@}%C!+ML4C!'@nP7!'aYC7]O4SCG!y[<C!+MLU7!'aYK7!'aY'CH!yA>G!yAG!'aYP!tr5CH!yA>G!yAa!~,&I!yA3I!yAD!'aY/!#8yQWp+07YO2SCJ!#8yD!'a9f7]!t@%5SCK!{N&QCJ!#8yVfQCKQCJ!sk%!#8y5!'a9%7=!#8y&!#7kN^!wT%!%0B%CL!#7kI^!#7kR_!}3D_O4SCM!}3=M!}3V!'X|K7`!}3+!$0/=!u/9`O4SCO!}MG!'Y;P!u45C!$0I=!tP3!}MS!'Y;$C!%/z2C!%/zD!'Y;/!wz1O!wzV!'OwK7!'Ow'CQ!wzSaO4SC!$+BG!'P9P!u45CQ!wz>!$+Ba!'P9$CS!wz3S!wzD!'P9,!#6GQ[p+07]O2SCT!#6GD!'Oqf7a!t@%5SCU!|S'CT!#6GVjQCUQCT!sk%!#6G5!'Oq%7!'Oq%!#Dj@b!#DjWc!{CL!'H-%2!{@S!/S'%!{=C!'EmP7!'GdK7d!u-'!{\<!u-9!/Z03!{sS!'FK$CV!{s3V!{sD!'FK,!vO=!';`P7!'=TK7e!vOZe!vOc!'<>$CW!vO3W!vOD!'<>'!#3BQ_p!~r$2SCX!#3BD!';vf7e!t@%5SCY!xX&QCX!#3BVnQCYQCX!sk%!#3B5!';v%7!';v$!yY9f!yYQg!yYLg!yYZg!yYc!'0p$CZ!yY3Z!yYD!'0p'!tEW!&};$C[!tE3[!tED!&};%!zvRc!ya$O2SC\!zvE!&|sf7i!t@%5SC]!xO'C\!zvV82QC]QC\!sk%!zv6!&|s%7!&|s$!wOS!2$\$!wL1!saJ!8{'%!wvB!&pl%!t/Wl!t/H!&l^%!x}Pg!xU%2SC!4NkD7!&d}f7m!t@%5SC_!v4&QC!4NkV86QC_QC^!sk%!x}6!&d}%7!=Oh%!w9Rn!w9HoO4O1g061!%6a680p+02\!=e}%1!=`L6+080O4Q1H!+x>;8!&Tu$!$H17!sB$2O3p+04IQ7`fO!$3k;82O4O1p+037!2,]?8!ss$Cp!5T}&Gp!5sr'p!6Z/'p!8']'p!8o$'!6Y4$A!#MJ/!#7P784O!-C@/!sG%!wX$2!$WG$!s\&O1Q!=iB&!#EX886O4O2Q!=i;'0O2SC`!-+Z&p+04F!uO&f0O1O3SCaO2i2z1!9&^$z!#TL&!#A_;84O4SCb!tuM!#;C7!tu&!th1B!th0O2!t`5C!0yI&!#;n78!&:{%!0`e,!,og:86O4SCcO!#yu&!t1&!tY+JQ1H!ta$Q28QCcO1!#<6+!t\,!tY?!vD$d!t\$SCe!sT+p+04=!&Qw88!1k]0p+03!1hY9!sP6!1h\98!1l2,p+03!1h\9!sM%SCf!#GK$!uX,2:QC!8[r%!sj+Y!%%I8!t9&Cf!sf/!uj+8!}c:!8#6'!|-,!$&dC!s['!x#$g062jSCgp-0g064ISCh!sfD5O4SCi!z8/6!x]&Ff0O2O3Q7;i2{3offi2|5bytesn0112200021012{2012|12{!ua+g065eSCj!t~:!v'01!t<&A!#|L1iO3!tL$!w1+U!#_`0!sG$!-772Cdg067DSCk!vg3>!|1;2<O3SClO1Q!vV$Q!vQF!|=$mO3SCnQ:[!uD07!uD&G!vZ&2=Q:xQ1Gf0!#S9G8!-un$!#\M,!t$-2<!{N-f0!u0&o!yAM7!yA+SC!1&}&7;!x;ACl!tA&CgQCng068cSCqQ2<!-;z-!tI/Cm!zM'!#ca'!s-'!s$/!#?lQop+081O2SC!7v8D8!&Dgf85!t@%5SCsp+083O4QC!7v8V8>QCsQC!#<%$!#?l58!&Dg%7U!#Z#E86!#;ak8!#9j5H!#;T1t!#9m6!#;O87O4SCu!#;Ob9!tc6E!#;ODu!vR&!#9t88O4SCv!#9t%w!#;UE9O4SCx!#;U;M!~B&EQ28QCx!#;UT!vJ$y!t_&z!~D0@!#;U98!#;'3!1uR9!sP6!1uU988!#;U0!1uU9!sM%SC{!#;U6z!#;U1\!#;U9!t9%C{!#;U7;!#;U97!#;U,Cp!#7GN!x`$|!y[/9!wz&I!#:r'!#:bBQ!#:]87!#:]14!t#&D!#:]1|!#:]2X!#:]1|!#:]6yQ!#:XI8!#:X'}!v7O!{@$~O3SD0!#:X2:!u?&J!v@%SD!xH$!#:[O:!#:[;:!#:['!#:NN:O4SD2!#:Q&D3!#:QJ}Q!#:Q'D0Q!#:L@~!#:LI!#5N:8O4SD4!#5Nb:!#5N+Ca!#596D!#_3&!#3X89!#IbL!vs$5!#53;N!#D'&Q28QD5!#538Cw!xL0A!#4c99!#493!2#J9!sP6!2#M989!#4c0!2#M9!sM%SD6!#4c6w!#4c1]!#4c9!t9%D6!#4c7!%4S9!#6}+!#I:8C|!z-'!}l'D0QD1!#4>\8!#4>15!#:;'!#4>0~!#4>2Y!#4>1~!#4>6v!#4>J9!#4>&D7!#4>8D2O3SD8!#3|2;!t}&K!#GVY;!#3y;;!#3yW;!#GI+D9!#3vID!;YM&CgQD8!#3v,D!#3\?!#G$P83p+085O2SD!=n|D8!&Ipf89!t@%5SD;p!#;@%D:!#G$VBQD;QD:!sk%!#G$5!&Ip%7Y!#me<8:O!#6cc<!#6c,!#FXM!&A|+!#6z8<O4SD<!#CT$D=!#7$E=O4SD>!#7$;Q!#@9&Q28QD>!#E5T;O4SD!'Rh$SD@!{{0D!#7P9<!#6~3!20}9!sP6!21$9!sP&!sM+!21$9!sM%SDA!#7P5D@!#7P1`!#7P9!t9%DA!#7P7?!#7P9;!#7P,D9!#A|N!x`$B!#E5-=!wz&M!#E5b;!#7u18!t#&H!#7u0DB!#7u2\!#7u0!sG$!#7u2D?!#7uJ<!#7u'C!v7O!{@$DO3SDE!#872>!u?&N!#E5&FQ!#8:R>!#8:;>!#8:W>O4SDG!#8='H!#8=J!3]D$!#8=$E!#E5@DDO!#E5DQ!#4%;<!#4%A=!#C}L!uc$I!#3{;R!#It&Q28QDI!#3{8D=!w<0E!#3S9=!#3%3!2:O9!sP6!2:R98!2=-03!2:R9!sM%SDJ!#3S6=!#3S1a!#3S9!t9%DJ!#3S7!7\C9!#5m+!#C}8DBO!#C}2EQDF!#3-\<!#3-1!#R>'!#3-1D!#3-2]!#3-1D!#3-6<!#3-J!/DI&SDK!#C}9GO3SDL!~l3?!t}&O!#C}Y?!~i<?!~iX?!#C},M!~fK!>U^$!~f%L!#C}-H!~L=!#C{Q7p+089O2SDN!#C{D!&Ldf8=!t@%5SDOp!#:-%DN!#C{VFQDOQDN!sk%!#C{5!&Ld%7]!#C{=>!#5VA?O4SDP!#@x%Q!#5\E@O4SDR!#5\;T!zU&LQ28QDR!#5\9Q!z/0H!#5\9@!#52240!#5\9@!#B[6Z!sP=!sM+!2B{9!sM%SDS!#5\6Q!#5\1d!#5\9!t9%DS!#5\7!7K49!|U'!t8%M!#>xN!w_$T!#B1-A!wR&Q!#B1b?!#6%1<!xS+!#6%0T!#6%2`!#6%1T!#6%6P!#6%J@!#6%'U!v7OAO4SDVO3SDW!#6C2B!u?&R!#B1&X!#6FSB!#6F;B!#6FWBO4SDY!#6I'Z!#6IJU!#6I,W!#B1AVO!#B1B!u?+!#3=9!z'$[!#3=%\!um0I!~+:A!~+4!/2I9!sP53!2KY98!2MZ03!2KY9!sM%SD]!~+7\!~+2e!~+:!t9%D]!~+8!7H+9!#4F+!#@b9T!#@b3WQDX!}_]@!}_2!#Mk'!}_2V!}_3a!}_2V!}_7[!}_K!/O^&SD^!#@b9YO3SD_!}E3C!t}&S!#@bYC!}B<C!}BXC!#@b,`!}?K^!}?-_!#@b-Z!|};!#@`Q;p+08=O2SD!-~uD8!&M,f8A!t@%5SDbp!#8]%D!-~uV8JQDbQDa!sk%!#@`5!&M,%7!=1kC8!=1k-!xT+K!#4%9C!#4%33!#4%9!sP43o!#4%9C!#4%0k!#4%9!7Be,!#3~/!uR?CO4SDcQ!$if%!t[/h!#4K9D!t[1!2T_9!sM%!#4o7!76w9!v-,2:QD`!#<dNDO4SDd!#?u-E!~<&U!#?ubC!#5<1@!t#&P!#5<1d!#5<2d!#5<1d!#5<6c!#5<JD!#5<'e!v7OEO4SDfO3SDg!#5V2F!u?&V!#?u&h!#5YSF!#5Y;F!#5YWFO4SDi!#5\'j!#5\Je!#5\,g!#?uAfO!#?u@!|AF!z+$k!|A7i!|A:!2]S03!2[q9!sM%!|A8H!|A:D!#>2Ad!#>23gQDh!{t]D!{t2!#Il'!{t2f!{t3e!{t2f!{t7k!{tKE!{t+!$=_9DiO3SDm!{Z3G!t}&W!#>2YG!{W<G!{WXG!#>2,n!{TK!$=8,Dm!#>2-j!{:9!#>0Q?p+08AO2SDo!#>0D!&Kff8E!t@%5SDpp!#6p%Do!#>0VNQDpQDo!sk%!#>05!&Kf%7e!$<i0!~D9F!$~D+!~A/k!~A:G!~A1o!~A:G!~A<K!~A:G!#;\-n!#8KNHO4SDq!#;\-I!{f&Y!#;\bG!~f2D!t#&T!~f2q!~f3h!~f2q!~f6!wV9GO4!~}KH!~}+r!vNOIO4SDsO3SDt!#3?2!$Rq&Z!#;s&u!#3BSJ!#3B;J!#3BWJO4SDv!#3E'w!#3EJr!#3E,t!#;sAs!#;s?!u;0!6|,98H!#:@Aq!#:@3tQDu!zX]H!zX2!#D7'!zX2s!zX3i!zX2s!zXLH!zXMI!zX+x!#:W9vO3SDy!z>3K!u<&[!#:WYK!z;<K!z;XK!#:W,z!z8Kx!z8-y!#:W-w!yv7!#:UQ!s'$EO2SD!%_YD8!&G\f8I!t@%5SD|!#4N&D!%_YV8RQD|QD{!sk%!#:U5!&G\%7i!#Q_+p!6^7$!#3o;!#9#'z!#5WNLO4SD}!#9#-!$Lj&]!#9#bK!}M2H!t#&X!}M2}!}M3l!}M2}!}MLK!}MML!}M+~!vNOMO4SE0O3SE1!}g3!$B6&^!#9#%E2!}jTN!}j<N!}jXNO4SE3!}m'E4!}mK~!}m,E1!#9#@E0!#9#=Q!#8S<}!#8S2E1QE2!z+]L!z+2!#A-'!z+1E0!z+3m!z+1!sG$!z+IL!z+MM!z+'E5!z+9E3O3SE6!yj3O!u<&_!#8SYO!yg<O!ygXOO4SE7!x`+!ydHE5!yd-6!yd-E4!yJ5!#8QQGp+08IO2SE!0:hD8!&A~f8M!t@%5SE9!#3x&E8!#8QVVQE9QE8!sk%!#8Q5!&A~%7!/c%%:QE4!yQ:7!#7e-P!yH&`!#7ebO!|_2L!t#&\!%_[E8PO4SE:!|y240!|y2:!|yLO!|yMP!|y+;O1SE<!#8&LQO4SE=O3SE>!}>3!$6;&b!}>ZR!}><R!}>XR!#Bk'!};K;!};->!#7yA=!#7y;QE;p+02Xp+07d!%Cq+!1QO<!vs%?O1Q2;QE?!}1$!%RT=!sU%@!w&$!;{V$!37e&p+03nO2SE!'hn%1~Q2AQEAO1SEBO2SE!<&@95QQ1~!;wr%1~O2SEDQEAQEB!s:&EBO2O<p+03:O4QEC!<;<98XO2O2SEE!<>e^8!=Ju$2SEFO2SE!-%1%2AQEEO1SEHQ1HQ!<>]$EFO1SEIO2SEJO2SEK!uS9EEQEH!u?'HO2QEGQEJ!<;qK!<>N$jQEFQE!<Al&EI!<;V$p!375%EK!v0;Y!v0%L!<>F'8ZO2SEM!uL,LO1SEN!t<$!<>>%8ZO1O2SEOO2SEP!uK:LQEN!t\'NO2QEMQEO!<>>Qq!t;$!tC,!<'?-!tS%!u['bO4QEP!<>6%5wQ5|p!-`y%!<:1'61Q63!'tg$!<6},66Q68p!+SP$!<5V+6:Q6;p!'vE%!<4L'6=Q6>p!'a=%!<3B38`!<3B2EQ!</Z2ER!</Z@8`!<3B&ES!;ui$ET!;yf$EU!w-:RQET!vuKEQQES!</ZL8`!td/!wA-`O!<3Bg86O4QEU!vf3!;zH12SEV!vf4W!vfBa!<3B&EX!vf&Y!vf&Z!vf:WQEY!vfLVQEX!vfNa!td/!vf-aO!<3Bg88O4QEZQ!<0c$!<,f$6`Q6_Q!<$}16bQ6cQ6dQ6eQ!<$+]8b!#5X&[!%dY$2<Q2AQE[!wP$!<$+&6hQ6iQ6jQ6kQ!<#D&8l!sW-!s6&!sY%!#8m&4CO2SE\!s~0\!sK%mQ6nQ6oQ6pQ6qQ6rQ6sQ6tQ6uQ6vQ6wQ!;}u08kO2SE]!so0]!so%zQ!;}b4!;}K89!u\$^O2SE_!sp0_!sp$70Q72Q75Q79Q7=Q!;zf'1oQ2VO1SE`O2SEa!;xL+E!'ZS%!;xL'!sH%b!#=2&SEc!s/'d!;xL/E`!;xL3Ee!;xL/EbO2SEf!se%!;xL%Eg!t_&=UO2SEh!tW,=U!tW+=V!tL,i!s/'j!tL0=U!tL5k!tL0=VO2SEl!tL1mQ7@Q7BQ7CQ7EQ7FQ7IQ7KQ7NQ7OQ7Q!tj&:jO2SEn!tj,:j!tj+:k!tj,o!s/'p!tj0:j!tj5q!tj0:!xx$r!tj1s!;{^'!;{9,g01MiSEt!;{>&Q7WQEof9!;zg$EuQ7MQ7XQ7Af@!s9&vQEifC!s3&wQEcfF!s3&x!;{<-8fO1Q7fp-0p-!#33,!s%/3jQ7hg01EESEyg01F1SEzQ11g06:B!s-&kQ11Q2ZO2g01FZSE{Q11Q5NO2SE|O3Q!sV$Q!s<&MO2SE}!s:1LO2SE~!s:1IO2SF0!s4'GQ5HO1O2SF1O3SF2O3O3O3g01HASF3O2Q7gQ7h!#EJ$!;zM'HmSF4Q11Q!s+4g01IKSF5Q11O1f7!sA&!;zz$5O2SF6f7Q!sE&O4O4!s4/!s23!t04!sm%2O2SF7!t&26O2SF8f3!t&?!sv/!to2!s6,!su%7O2SF9!sk'!tQ44O2SF:!t-01!tH/O4O4Q!;}U+2[SF;!;{p+nQ7o!s%$pQ7l!s=9q!t:$!;}N$!@&2'Y!0FS%2SF<Q7t!;}2&<O2SF=O4Q7xO7Q22Q7oO1Q!t?9g01IiSF>!t[UF=g017;SF?!tf1t!ta'@!tP&g03NgSFA!sr7f9O6SFB!tuD!v6Bu!t_$@!tW-!0Ix$EO1O1SFC!t_%DO3Q7tg03\HSFE!s_$!vO%ZO2SFFQF<O3!vTI!wmK8O1SFGO2SFHQF?g01LbSFI!sJ-ZO2Q!<%}$!tEf!uC%GO2QF?QFH!szJ!xj\JMSFJ!u?'5Q!w+'K!tF'!shAK!ts$D!sS&!uqbF=Q!tY,!xl+!@@3'FL!zR%!v04!zR9:O6SFMO8!s$/Q7yQ7zpB212:!s+$;!s+$<pB012=i2}4__x!$tW$}i2~4__x!0mb$~i304__x4pB0130i314__x5!s4$1i324__x6!s4$2i334__x7!s4$3i344__!;Wi$34i354__!;X,$35!#9<>1OQ11f!'>M$SFNQ2!&%l%!#4R$Of8O!@:{'Hf5f!2=0'f8O2SFPO3Q1Gf4Q2Cf3!</N$!#Om$Gf5!#g-%>Q2<f!-cZ$f9!5NO&!s;$8O2f?!#<S'!s+G12=!s+$}!s+$~pB113!s>$31!s+$2!s+$3!s+$4!s+$5f0QEt!ta$!#WQ99MO4SFQO1SFR!#WJ>!sN%S!u6$FSQ2;QFQO1p+09IQFRQ1b!=,U%Wflp+02kfkp+08Np+08Rp+08_p,3HA0O@!xx$>!s+$?i36!<02%6pB2136i37!s7&4!s7$7i38!s7&2!s7$!<-|$!sk%!<16$B!yO$C!s+$!<2N20!<2N+!sR$!<3f$!<2>%!s+$G!sp-A!s+$I!t0-J!tB%i39!tS&3!s7$9!tj':!s=&5!s7$!{Q$36i3;!s=&7!s7$;i3<!<1O$!s6%<!t%$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+-a!s+4b!s+-c!s+$di3=2L!vc$3=i3>3Hhv!s3$>i3?1E!|v$?QE<eQE<g01<@SFT!#c9+E@!#o[&!0cg'!#cw8!&s;%3SF!<y;&!,fL7!sN$!}h%VO2f0g03RUSFWQFUQFVp+06?O3O4!$eS9QO4fGf0!%JHN!%&V8S!%Hc5_!%Hc9!t:cT!t:6`!t:8!#mbQ!}X$PO2SF!%w4D8!?hMf8T!t@%5SFY!~|$O4QF!%w4V8]QFYQFX!sk%!#mb5V!#mb$84O!=_c$!w>WV!w>6b!w>2!s{T!3NY%!%eT&1!#mF0c!t,'1O1O!3hCQ!#6j$TO2SFZ!x=E!3I-f8!wF$TO5SF[!vO&QFZ!x=WaQF[QFZ!sk%!x=6!3I-%88!$+L'!w7LY!w71!#qW1f!w7'4!w7$5A!t$N!38#$!sV-!tf0f0!tC,6O2SF\O3i3@1opB013@f1!sE+!w}+]p+080O6!uW2F]!sp,5O2O3g04C6SF^!sK-!tw&!t[/!#=`'!s_$0f!{~%n10113@!#pD&z00i3A1e!tc$A!ta0UO2QF\f!t^%!s=-f6!v_$!s8,Vf7!vY$!s8,!0r<%!w,,k!|E0!{>R!y,$\O2SF!;aUD8!2tQf8`!t@%5SF!s0$^O4QF_!{>WiQF`QF_!sk%!{>6!2tQ%8@O:i3B5EoutppB113Bi3C3o!#FD%C!vg,j!%s{,WO1O3fPf=!#<F?!-z>&p+08!#[A%!#FV&p+053!#x6%k!#u#<!&B}&!|,%!tU$l!#Gf'p+055!<OW$!sg<aO4O1SFaO2O!#Ia$uf0!u>-YO1f1!{\&!sv$4Q!@^J'!sF&!t&=`!tk,!@oj$!s`/ZO1QFaO2!t|06f0!tU&5!{z%\p+085!tO/5!s=$!sz'p+08]!si$!587%8d!5O@A8cO4SFb!~c$8;QF!7=f>8c!5O@R8cO4!%ct$>!sD:!-H48!t8$!4e>'!#B=9c!5OF:!sd&4!5OI9!sE'kp!73,'!+Nr8!t0%D!si>Gp+04!5OX9!sd%!5OX=8c!5OX,p+04!5O[7!s?&!%~C$!5Oa$!%}v?d!zU$p+050f!{g%p+04hp+04dp!5yz&Tp+!7gT%Lp!8\-&DOA!#Ea9e!%+6Af!%:fLgO4SF!%zI8f!%_r%53Q28QF!%zF7!#73O`p!#o:$SF!2/:D8!=}Gf8f!t@%5SFe!wQ$O4QFd!#73VoQFeQFd!sk%!#735!=}G%8FO:i3D2F!#SS$Di3E7Hfields!s7$Ei3F2GH!s2$Fi3G4nxt!#7N$G!#3$+!5j}B8bO4SFfO!#3c%8;QFf!#3'>!5k$S8!5k$?8!5k$;!t8$+052p!535$@!sd<A!sd=4R!#3'9!sE&jp!8${&!+Zw98!5k:;!si'Fp+04f!z6:!5k@B8b!#3'1>!#3':>!#3'&:!#3'Dc!#6[+p+08^p!5:R'p!5bl'p!6}L'p!7_%'p+04C!#3-;d!#3-Ae!#3-LfO4SFgO!%8898a!#31%2Q28QFg!#314p!=n}%88!$4wGeO4SFh!$4w$FhO!$4wB!&KU%g04B=SFiQ1OQ4rQ2q!sR%!t;$a!uL:g04?=SFjO4!sV/p+08_!$9d2!#IA8!2pi$2O4SFkO3Q4sQ4rQFkg04CSSFl!xc5!4a878fO6O3g06;T!sXL!ts$fEp+08;O9!tJ-!$#OSf!=x2$g04P^SFmQ!=yF>8m!#Bj'4SFn!t:TgO2O6SFoO3!t/&4rf0!slT!>2t$Fp!sl+!tu4o!tu,f1O!<|t+122SFqO2g04Q7SFr!ucAn!sl,Q!t<-!u&Xi!=|8%!t9990!u#=f0O3i3H5lemmapB013Hg04QhSF!x`%nQFoO3!1D2$2QFqf0!{33a!{3I!-Xq%SFtO4f1O2i3I5HlivepB213IQ!>?R7p!$4%%!t0H!&Pg%O4!w+/l!}t%6=8!<wq&AF!z%$!vU$!t5-aO1QFtp+06Jf0O8!#jI'!sI1!#YR%G!#IH0!sb%O2SFuQ2C!=m#,8mO2Q2!#hr$:[Q1GQFuQ1!1@E<:y!1@>3FvO1SF!'FA$g03TNSFx!tb3!$Ef+!u%3b!u%;b!vtK!-Pu%O2SFy!uS2n!uS4yQ!tx&Q!ts0b!ts'!#C]Qdp!#3H$SF!>A~D8!>8Rf8j!t@%5SF{p!zs%QF!>A~V93QF{QFz!sk%!#C]5!>8R%8J!&KX&!w}0d!w};e!w}Kl!w},|!w}191!w}4|!w}9e!w}'p,5Hheap!=w$%8o!xl$!#4TS!>7E$F}!=w'/p+066O8Q!4u8$3iQ1GQ8U!=ve-eSF~g06>]SG!#dc%!#EK&F}O3O3Q!#9M$3iQF~Q!sI3!trSn!#6H$SG1O3Q3i!#4E$f0!s~do!ur$G2O3SG!u&$~f1O1SG4!#94/G5O2Q!#9/$!uE&3!tUp90!uU%O3Q!tH1!#V|&3HQFs!tJ'1O3f0O2QG5f0!#7@2!#Ig,1!#8`2h!zaIo!#@m'G6O3O1SG7Q1HQG7!&TF,1Q!sB$!sK$8g06@8!uv1G2QG6f8O5!z}%!<YV&QG8O3!yZ&!#Yy%!&bMC90O4SG9Q!&bPU!sa%:!#Zq,f!'K`?91O4SG;O2SG<!#[<&!tu&3q!sj+!u%/f0!tfBG;O2Q!st/[!sh&2ZQG:O2SG=O2QG9p+06^O6!whH9!-3O%SG>fyfNO!#^M'QG>QG=O3!#@o?97!#@o,1OQ1BQ4rO1SG?f1!zvT3!|M%@!#Ea$!#>g,Q1bQ2WO4SGA!tJ/9O!|x$B!#JA'62Q1OQG?Q7g!tU&C!tST1!tS%D!#kq$G?Q!sjV2!sj%E!#c>$!sj%G?!v;%p-0f0Q7;QEti3J1l!#j4$J!xR%!xU$!}f$013Ag01CESGFQG@f0O6QEtg04BWQGBf0O!=-u$!$#g&0O!<^5$DQ4rQG?!#BG8!~,/f1O3O!&^[-!s8%!#B5-9!>46$!xm@>!#EK/!vQ'3jQ4rf3f2O!@:YS!xC$6!sp24f3!spV:!wL%GO3QF^!wL$?!wL+QG?f0f5f0!wE212z13J!wE%!tK&5f4!tKV;!tK%H!#o'%QG?f4Q!#O5K9;!uz$!u,%!x@%!u,%4rf0f7f1!u,E6f5!u,V<O2O6!#j1&4rf6!#RdD9<O4QF!5ln'4rf7!s[F=!s[+!#vT$4rf8!s]F>!t:,5CQ!#TSF9?!sY&Q4r!wO&9!wON@!#>g$I!#Vs&!#6PF!+|K,!#8k;!sJ%3SGJ!}bF2!}b42!}b3GO2SGK!#68'!#6#0HO2SGLO3pB112Di3K3ElopB113K!#>^&012z!v=&8!v=N?O6!x0$GIQ5CQG?!saNAO6!{>$!vvMB!vvFBO4SGM!#4g$!vvC!ySFCO4SGN!yV$SGO!wM3Q!s9$4QGL!w?:IO2SGP!w?'!w8'013JQ!xgG!toFB!{D&SGQ!tl5Q!tl%K!#sU'!#B/&NO1Q11!tO2f0!|6%!u#%!>BQ&bp+043O6!#=%5!sT%LO3f!$:F$D!#9y$!uW$Kf:f0O!=Bv$Di3L2H!$@s$Lf9!s>,!sV$C!#:[$2!#:e'!s@/f9f!#9W&Ci3M2_H!sl$M!t8-J!s2$2f3f2f1f0O4n2002!#5s$0102014112!s7'00!z3&G?f0QGE!x#:!3WM,!wv'DO1f0Q5[QG?QGEO2!ty'!sf,E^O3p,4HAlo!#O:$!vC&2SGR!>Cc+6[!#WK,!=PC%!=Pk0p,5HartEp+05L!#WL$7YQ1GQ3kQ2LO2SGS!#PG$7YQGS!#SuQop!#@s$SG!':bD9!&_af95!t@%5SGUp+09!zQ$!':bV9>QGUQG!wf$!&_a69!&_a%8!&_a$!v;$g00OHp+09?!sg$p+09=p+09:p+099!xX$p+08Sp+08RO8!#S2%3k!Adz$GVQ1GQ2X!=W#%O2!$u>44UO2SGW!$u>-GWO1SGXO2SGY!$u>>EDQGWQGX!#I=%GX!$u3&aO4QGY!$r%99?!#H|$Z!$u3/GGO2SG[O2SG\!$r2'GZO1SG]!$tX+G[O1SG^O2SG_O2SG`!tm9GZQG]!td']O2QG\QG_!$tXSG[QG^!sm'^!$q{'62O4QG`!uU;@!uU%a!$tX'9AO2SGb!uL,aO1SGc!$tX-9AO!{8$dO2SGe!uK:aQG!>5g&GcO2SGfQGbQGd!$t[U9A!tF,!$lX-!tV%!u^'IO4QGe!$t[17>!$t[67@!$t[7Y!$t[7^!$t[7c!$t[69G!$t[2Gg!$ps2Gh!$ps@9G!$t[&Gi!$ps$Gj!$ps$Gk!w1:hQGj!vuKGgQGi!$psL9G!td/!wA-GO!$t[h]O4QGk!vf3H!$t[2Gl!vf4m!vfBH!$t[&Gn!vf&o!vf&!>;c9GmQG!>;RKGlQGn!vfN!td0!vf-!$g>$Gq!$t^e_O4QGp!$t^~!$t^/9I!$t^%Gr!$q{-Gr!wS$!$t^4!$sK$1p+09KO2SGs!s\0s!s\%!$u'+9T!$u'09T!vH%t!$u-/kO2SGuO1SGv!ss-u!sQ%w!$u4R9SO2SGx!tg0x!tg%!$u4M^!#6Q$!=tr/G!=tr$!$u14EaQEdQEeQEgQEhQEjQEkQ!$rBCEnQEpQEqQ!$q$8!tF,!w9+i!#?<$SGz!$q=0Q!$q6,QEvQEiQEwQEcQ!$py09NO1Q7fQ11!$nj&!$nh&Q7j!$kL&!$bF[?Q7s!$b#%SG{!$b&'G{!$a[BSG|Q11!%8~$!=hq$2SG}!$^I-SG~f0!v$/:4O2O1SH0fX!#Zs%!$\U%pB213!$\P$!$Yy$!$\4~!$\4;p!$\%,p!$[v,p!$[k%!=fl%!sN%Np!$[q~!$[q~dpB21!>@a%<!#QE$p!#I~%2SH1eQH1!#D'5VO2SH2!#D'-H!x:$3O2SH4!#D'AH2QH3!#6z%H3!#D'&bO4QH4!t:&!#A=%!#Cl'HO2SH5O2SH!1[B%!#A>%c!tI$5O1SH7O2SH8O2SH9!#A?>GfQH6QH8!#C\SH5QH7!u+'7!#@|+3O4QH9!#C\:A!vf%:!#C\+BO2SH;!#C\'H:O1SH<!#C\/BO1O2SH=O2SH>!uC9H:QH!>CQ&H<O2QH;QH=!#CYVB!tC,!#;V/!tS&?!u^'JO4QH>!#C\2?!#C\7A!#C\7Z!#C\7_!#C\7d!#C\7H!#C\2H@!#?t2HA!#?tFrO2SHB!#?t$HC!#?t$HD!w1:AQHC!vxKH@QHB!#?tY!#?b-!#CM[^O4QHD!vW3I!#CM2HE!vW4F!vWBI!#CM&HG!vW&H!vW&I!vW:FQHH!vWLEQHG!vWNI!td/!zu-!B=t1!#CJ[`O4QHI!#CJ~!#CJ0J!#CJ%HJ!#@<-HJ!#CJ9!#B}1GtQGvQ!#BF+!#Ci,OO2SH!>:m/H!xM%!#BkLTO2SHL!si0L!#BkS_O2SHMO2SHN!sp0N!#Bn~!#Bn3!#BTZO!#BT$G|QG~f0QH0fT!#@C~!#@Cxp!#@9~!#@9~!#@90!#?|%1!s%-3jQ7hQEy!%7b0JO2SHO!s:&F0!s/'!sF+HO2SHPO3SHQO3SHRO3SHSQ!%7n0SHT!#H/'!%5j/:f2!%4s+SHUf!%5E&3O2SHVO4SHW!#H^f!#iz$7O2SHX!#Hi&HY!%,$c!%4G-6!#8O$Z!t,+[!%3xe!>5=&QHZO3SH\QHXO3SH]!tI-5!tI+^!%-<2!t/AsQF?Q!s[+SH_!%-FF!s+$}!s+$~pB0130SH`Q!y\/!#L%$!x-$aQHa!#;G'f2f4O2f5O2f3O2Q1Gf3f4O2SHb!%'x10!%'~<SHcf0!Aj|/!Al-/!Ak//p+09Cp!+X~&Sp+08[O!>1p$>Q1Gp+09B!Ak`1Q5FQ1M!s@'!#=]-SHd!#EA$p!#Ck&vO2!>U<8!#D<1H?!#;d7!#?B2B!#?B3e!#?B3f!#?BAB!#?B'g!#?B%h!#?B%i!#?B9fQHh!#?BKeQHg!#?BM!u{;!#?3[YO4QHi!#>g&!#=R,E!#YQ1E!#<E$qQ6rQH`QHcf0!t'$}Q5v!#DX+f1f3f5!y$'!s+$!#6t:`O4QHd!#<G:f1!%H\$HjQEcf4!>E1%8!%6=<!#6h4!%Gi%g03@hSHk!s1%AQ!sT$X!~>+lQE~!%HP2KO2SHmQHSO3SHn!$@:$!%Gi7!%FZ;8O2f4!%E+,2QF8!%E3$!sQ%6f3QF9O4SHo!%E8+!#5%^!#4e$YO2SHp!s4'EO2SHqO3QF?g03NDSH!s>$FFQ14Q2V!#9:$s!%AqlFLO2SHtQ7t!#6a+!tY&8O2SHu!%AgK!%@kXQF?QHu!t1'FM!uKbHtQF?!u@&HpQHX!%Cvi!sw%XQHZO3Q7tQHq!s}gH^!uu$Z!#:MP!#;P'^O3SHv!si$!y$'!%A~L!#:^4!s+$!$#E$!$iD$3i3O4__x8!s4$O!s+$4!~+?1GQ1Hf6f4O2QEbO!$y[%f6!?-d$!?Nl'!#;_$9O2f!+`6$f8Q1Hf9!89j%!$b5&f7f6O2f8!%A\$6f7O2SHw!t2+!s5$xQ!%Zl+!s+D!%A7NO!s+$4!$P=$!&2_79DO4SHyQ77O2QHyQ2E!'so89!:tA$l!BVV'p+09CO2SHzp!#|:&@!'t5;9DO4O1SH{p+01Cp+01Dp+01jp+08O!#|a'UO?!#7c$i3P!%>|$2!%<\$Pi3Q!s7%!#b8%Qi3R!s7&!#IH$R!s='S!s=&!#Ie$S!se%!#<G%!tl<=!'u4%99O2Q7_O2SH|eQH|Q1@g008]SH}Q!A`Q0Q1bQ1!BSY3FG!$Yz'H~O2SI0O4Q7gQ3iO1SI1O3SI2!vG$f0O3SI3g03eKSI4!$pz$9Af!sI$5Q5BQ1Uf2O2SI6!$qA$f!=1s'C!$j5;9BO4SI7!u@%>O2!$i|$!$$p$!s5%Q8;Q!sG/!$q\:9B!$q\R9!6;;$1QGM!$qE8!sy$!5YJ&!;/e99B!$qE:!sd'2!$qE8!sE'Jp!7#Z&j!$qE8!t0%D!si=4fp+05!;/w9!sd%!$qE=9B!$qE1^!$qE:^!$qE&ZOJO4SI8g06A!xs$Jp+09Ip+09!x+$Ep+09Df4p+09C!$/y9Cp+09?O5SI9p+09!'<<%!}J%?O2p!5{\'p!6/J'!s'+Cp!6Fu'p!6\C'p!6vP'p!$rY9!87;$p!$rc%8]p!3q]%4KfOp!'~A/!'~<1k!$6X&g06CJ!vi>!uK%!u20!uH$!u7-!u2,!u$2!t{%!tX$71!#3`$EQ5!&Si%QGNO2Q5[g06E3SI:!s<%O1!&'F89CO4!sU$Q!sP-!$?78!sP+!@%S+!|A%O2SI;!|F:!s['g06FQ!sA,O2!&+,8!t3,!&/+:!sH0!$W\8!sj0@!sHA>QI;O1g06H0!sOAPg06IL!t=D<!sH:SI<!sK%G?!#a\SC!#a\$g06Ji!t,8!ya'3op!/7\'!y,$f5O:g06LNSI=!s`@!s[/O8Oji3T3G!$?k%Ti3U3MI!s3%Ui3V3WM!s3%Vi3W3MU!s3%Wi3X2m!s2%XQ1@QI3QI5QI6QI8!Av0$!~Z4f4QI9O6!#>K>!sq%H}Q!#9P$A!#9P$>Q5CQ1PQ1Q!s+$P!$U}$!83t-!Bl|$3!>kQ$2@p!$3u%!&7_+Q2!#z3$?f0O2O1SI?Q!Bmp1!sZ%2SI!&1'$!sx&Q!Bmv&I@O2SIAf!$[X%i3Y4re!>5%$3YO!&4y+!#:n8!#5A9Bp+09>O5SI!-Do%!4I_&!|x%p+09@Q7g!},%3O2n0!Av;'10!$K_$3g01;fSIC!v'32!v'/@!v'1!ut9!uX$D!ut-2!ut,DO2SIE!ut'!ul%!u3$QFT!sT&1!t?/?!wD9!uf%2O1!tN7?O2SIFO2O3SIG!s{'!tQ,FO2SI!#8Y$O4SIIO2g01<[SI!y~$B!tN4p+08OQ1!+c}%!sC%1VQ1!6#=$I!-nm%IK!t0+!ts'!vR-2O!$qn&!?eb$!sI2!$:q$1!s@$!t332O2SI!+dm%IL!t3'f!&\-%!x&$5f0QI@g01?!z<&1O6!so51O2SIM!so&MQIAO2O2f3f2!wA$:!$p3&bQ!t<-I!t5%1Q7;!#lT/!{G$!#kb/I!#kb$1!#U[C!%v2&HOQHPO3SIO!#T{&!#V,9QHm!sY,F!xD$P!#UX5!#UZ::!#UA%SIQ!#UD1!#eg'IRO4SIS!#ULB!#cqD!#S+V!#R3$!#c\+!#PbCJ!#Qg&tQHqO3SITO!%ljIg01KWSIU!#S%[tQHXO3!$1q/!#R,I!%pb%WO2SIVO3SIW!ul$t!u1K!v5BZQ7tQ!%ro$HX!v5$!#S|1g01MESIX!w}OH_!wSM!uY+!#LP$Y!tO+O7SIZO6SI[O8O8SI\!#TkbQ!#TH72<f!&G/&Gf6!s2%>f2!#ST$5!#4&%!$N7$1Hf7f5O2f!$0b&Hf2!w`&]!8ZE%!#U0$5Q2C!#T:$!#U0&f4f5O2SI^Q2>f5Q1Hf4!ug$!s[$Et!#<z4SI_!#TVRf0!#4c%!#7u&DO2SI`!#84&!#8P-C!#63$VQ1<f4O2Q1bf1f2f=p+08SO!vx%!#cy$\QG!C8N$NFSIaQI2QILO2eO2i3Z2HxpB213Z!v~$!s+$22O6QFTQIGQIIp+08NQ!#8l'QI!#Je'8M!#8e'QIEQ!#8Y/QIE!tz0?!#8R+f2f1!#6r3!#7?,!#6r9@O2SIb!#6r/b!#6rI!#6H,IO!#6:+!#7A4IP!#6V>!#5yD!#5WVIT!#5WYITQHZ!|w-!#u>e!#a04!}gx!%,f&f5f4O2SIcf1!}g%1!yP$cf!%3O&!~8%!}&$dQ!|Z]Hz!|M7B!|M-3!|M%2f:f<p!%jT$!|M4Q!|H&M!|H$!|<1!&0h$p,2hbp+08\O6g00CeSIef!$]I:Ap+09=O5SIf!|/%3SIg!%bH$Wp!#J,+>QIg!#IO0!#5V4!{X4!#}W'Hk!s+$lQF1O3!#?W%h!#mTBIQf1QHoO4SIi!#ly_H\!#i#+!#h4+qO3SIjQHp!#i5h!#lN-HpQH^!s}5!#=rFv!#iu$!t~+IjQHt!|l,!#hAgQ!x&8!{q%!?3F%HQ1H!#{y%Ik!#g[-!#h7$7!|%$3Q!#|],3O2SIl!#8O$!s9$5f6O2!#:h$!#gKXf0QIDQIF!%-f+!,|^5!C=:$!$f]%!+-Y7!sH%!$dq0SIm!#eG9!CLm'In!tF@!$u-$!tF?!sH%!$f94=!#fi<A!tH%op+08Lp+08QO!?2:$>!#gK>g06N3SI!#YD3!#g|?@O4SIq!#QK$<O2g06OQSI!#3$3!#fQ%!sP1Q0SIs!t<728!sP/!t5%5O5O5SItO4O1!vp?QIt!vn@!sF$!vl1!z%'QInQImO2!#@;+>O2SIuO2SIvO2e!v[?!#5l9@!u:%5SIw!u/Ew!u/Bw!u/6!tg+!#o74!sw%1HQ2EQIuO2O2SIxeQI!4Hy-<!zO;!s@6!CFE%Iy!}g%InQIoO2Q2FQIB!#S^$K!#VG&<Q!sL-H{O2QFT!tA<!vY:E!tY%5SIzO4!sv/!wF9Iz!%m2$SI{f1!#uO/!#9C'HR!$7H2I|!#Pt27f1QHVO4SI}!#POC_!#|UzJ!#y^+SI~!&<>:5O6!$5MP!#8i%^!$6V$J0!#8[\!#yP1Gf0f1O2SJ!,va$>!$5b&J2!#7n$Gf2QIk!#7fG4f0!$4V&!#rb<FO4SJ3O1!~z%BQ8;QJ3O1QInf!zF$X!${t%>!yHA!#5@PEO4SJ!#vA%AO2Q!#5;;!sK0!#56:!sK-!t'%5!s$$!{%$eQI{eO4i3[4Hf2'!w8$[i3\4Hf1!s4%\!$D2<!}F$fO!#=,3!$?s3HUf1QIRO4SJ5!$/HeHq!#VL$7tQ!$=&4!s}Xs!#A?,q!#J:-SJ6!#V^bF?Q!$AJ'!sr+!$>KZ!#AP$!w73!$%R'4f3O2!%=A&11f!&DP%!|/$7O3SJ8QI^Q!$>PN!#@r$f!#dS,B!y]%=p+09?!#J<&I@p!&2G&Sp+08TO8!{}-D!?R~'!$Lu/HjQ7M!~=&!$gMT!#5H9!#4p93O6!#4fDJQ!$5m-1zO1O3SJ9!xz+:!x0-J:!x+G!#4m'2=f1!6g,$!1e1&>f1!s2$!wF3!#4F%Q2!3cK<9GO4O1SJ;O2QJ;p+02iO!?K5$>i3]6__sat!&DD$]i3^!s6%!&F%$^!s<%Q2>!t'=CO4O!ti%!$R=/HjQEc!z84!s%$!#MZ1!#MQ'!$<2%OO2!$<E+|Q!$<5-!#Vn:E~QIh!#f&@!#MxbpQ7tQ!&VC$FFQHtO3SJ<!#3Tg!#;B'p!#M,$!~]5!#VfZJ!#5GL!#by:[!#4_F!v#+!v%iq!#ci%1~!xx$F?!s6'!CbTj!s%:Fv!%eb2!s$SSJ=O2SJ>!#SugXQF?!#h:&q!&[{lsQ7tQ!#BA'SJ?!su,!#DC[!$v_+J@!#66G!$>h'!$>j/!#UQ}!#U0%!&XG$5!#U1+f2f7O!#D;$J2Q2=QIdQ1Gf5QFPO!#i-+8!?pY$J!-s#$f8Q2Cf9!&X{'!#V4-!$?E'!#EB$7O2SJAQ2>f7QEb!#V$5!s+A!#VFL!%GZG!-z7&!$-88HO4Q1W!&XR$!&Ya;HO4O!%qb,9A!$U0%fGfHfLp!A,o%!'`u$I!#`0$>!#9a&_!#9Q$!&Xe$_!#9Q$!s2%!vO+p!#i8$Q2!$5T$!vR&!#9O4!$D-5!#hZ=HP!#hZ>HS!#x2K!&m:%2QF6!$NR-:!#x4/JBO4!$^ce!#F&i!$Hv't!#6I$!#4KKJ@!#:uiq!#HJ%t!#5lgZ!#j]/SJC!#:xY!#Qt<7O6SJD!tv/!#S3\v!uj'!uKAv!#5k=!#5i]!$M=6G}!#5&%1f5!#5%&!#4Z$!$Le/4!#cb%3QHwQ2=QJAf:O!%yg+QH!0C~%!$Lk%!$Lmk!#Sl+E!#EI<!;a[$!C|g&p!$88&E!#K<+HO!$2m$f?fAp!4l[%!&U=$Zp+08[O!$mB$>!#Fd$i3`!#4I$1!s6$`!s<%!uc,!$1I'`O2SJ!-w{%JE!#4L&!#Kk6!w@3!#[1+n!$[XA7f1Q!#3IF!%49,!~waq!#RzQ!}%v6O6SJF!#E|[JD!|nB^QFJQ!#NX,G!~<EG{QJ:!}@/!}>X!&rc$!&qu6:x!|{,1f4O2f2O3QI!z4,f5!#ms$Q2=f9!$%>$7LO2SJHO!#@7&JH!}-F!}$=!&pn+!&#t&!#S|$SJI!}:&F!}:=!;^<$2p+09D!sQ$!$:}3IO2f@p+08Y!}%$p+08\p,5H!t3$;!}6/!}+3!%6v1EO2SJ!-w-%JJ!#Rp%g06RP!%Wm$9!$Du&SJ!0&4$g00FMSJL!w$&!s<%3SJMQ2:QJMO1O2Q!sD+!si%B!u?$O!/?<$SJN!sP$NO!,RpQ!#46%O2SJ!2=vD9!'hhf!$EF$EO5SJPp!#UA$QJ!2=vV9RQJPQJO!sk%!%YG5!'hh%8!'hh,Q!u\%3SJQ!%zk%2<!{9$O!$F<%!v9$!,?u$2SJR!v+@!7[I+SJS!%sP'!%zv$P!w''!0@h$SJT!sq@J!sq-!1#O%!w_$!zg%O2SJV!%qA&!tv-QJ!5kC$SJWQ!s]$!&[o$!$HU&!xwDf0!x3\Lp+09HO5SJX!u6+!u$$F!s?%2SJYO4O3SJZ!xESUQJXQJY!s}%:SJ[!xH5N!xH&lO:i3a1bpB013ag06S0SJ\!uf'!uPYK!yf%5SJ]p!{Y'!|3%!s?%2SJ^O4SJ_p+09!7_>%8k!yd0!w?=!D/+-!t\21PQ1Ag06TRSJ`Q2mQJRO1!yK&!+An4QJX!#u8%O1O2g06U0SJ!%k%3!,t0'JXO5QJX!vh5JO!7Tp$9NQ2w!vq&!{,%g06V!#8=$=!AYQ$O1SJbQJb!u}$!v/$!$Sj%1=!#7a$QJb!$62'!#>|'Ih!#s/2Jc!#?#6!#KT,d!#KR`!#V~$^Q7s!#>e$!'8v'SJe!#<2'!#VpE!#?E'!#<8H!uo&!#7I&!#ml$!#3s%f!#h}&f!&O?-!#;-'f0!|H,!sH%212>O8!s\$!wD&!z;&!s3,EO!&eR&!sH-FO2!s6$c!%7W'RQ1dp+09Qp+09P!#GW%eQ1fQ1gQ1iQ!DMe-p!%h3/<Q!DMc&!#:w+LO2SJgO2SJhp+09;p!%h[397p+096p!%jX&4Q1rf0Q1sQ1uQ1xQ1yQ1}Q20Q!DIR3JgO2O2SJip+09!zR$2p+09!tF$0OOp+08oQ1ip+08nQ2!zs'!DIX+p+08mO!'3}$ap+08b!v6,HO2SJj!#6A$!v:,Q!v:&Pp!%<P$!v:C!v5%p+09;!v:6KO2SJk!#?G$!v2Bp+093Q1rQJj!v8HkO2!s~%!v0-!v-$!v5%n!v5&m!v5&M!v53lO!~,$lp+09!up$Sp+09Rp!y-+p+09Op+09N!sf&!#5q7Mp+09IO5SJ!sp$KQI2Q1@!$mG%0!$mGENO4SJm!#Yw$JO!$mG&I!s5,Q8;Q!sG/!$mG;N!$mGSN!&_}>9N!&_}:!t8$!6St&!;UD9!sd%A!sd>!;UG9!sE'Vp+05:p+05!;UP9!t0%D!si>2p+05!;UV9!w>%n!$ma@N!$ma1j!$ma:j!$ma&fOJO4i3b2m!#|8$bp!&G^+!#3lP!#3TO!~4,IO2!|M9!#3J`fA!#I|$gp!5#U%8ef0!uE$!uKA!$^z$p+09=!~}6MO2SJo!}}%!#3J$p!ue@!u`0JO2SJp!#32Go!#32&!#3l$p!uz+!uu$90!uu&o!uu&O!uu,f0!#Do%!uZ>!$`I$p!$rT$!uZ4NO2SJq!#|-,!u_B!uZ0KO2SJr!uZHqO2SJs!t6%!#6P,p+092!u]%1!u]%90!u]&P!u],Q1eg06X\SJtQ1Ug06Z5SJu!'A@&!AE@f!vP0!wC%QJq!#6+SQO4SJvO1SJwp!yW%!#6/%L!s5,Q8;Q!sJ%x!s;'!#62;!sv$y!#65Q!7w;$1SJz!#689!s|${!#6;9!sC$|p+05ap+05!;G09!sM%}!#6A9!sC$~p+05!;G99!sH$K0p+05Yp!8:2&!;GE9!sR%1!#6J9!sC$2p!8ML&!;GQ99Q!$},BQO5SK3!#6M/mO3SK4!#6P8mO3O3SK5p+04iOJ!@K}$3bSK!~h$QOG!&cH$c2ms!s@$c!'&Q'QJqp!|I%Q11Q!{7$Q!{2~!{2%f0QI2Q!tk+!#33<Ap!#38'!#335OO2SK7O2SK!~p$!#8a,p!#3;:!#36/LO2SK9!#36F!t4%:O2SK!s}$!#Bh2!#39$2!#39%1!#39%Q!#8g,3!#M&'[Y!&4n+!'MW,!w1t!#:Q$!~$:OO4SK<!~$RO!~$&K=!~$:!s|$>!~$:!sC$?p+05_p+05!;bJ9!sM%@!~$:!sC$Ap+05W!}T:!sH$B!}T:!sC$Cp!8t+$!}5?OO5SKD!}50kO3SKE!}59k!}5%F!%'P$,3HA0!s+$8p+08?fLp+08Pp+09TQJs!}$'!#7]<!tu$GO1SKHp+09JQ8;Q!s6%Ip+05!;eF9!s]%Jp!%/?/!;dr9!sR%!#WO$p!#PH&!%1/$p!#`a&Bp!}71p!|qJp!|-6p!~Y'P!%#{&6CfMp+08hp+06Ef\p+08af;f:p+02if9f8p+01Mp+06Dp$1MQJop+08_O6f1!&A7$!&@O'cQ11QIaQ!Csy3!|f$O4SKL!&aIcN!&aI&f!-\J+!$wl&lof1O2SKM!$a\%!0Xa$!ta$!tEc!B\e$3!$ba$=!$hd-f2O2SKN!$m`$!$he,O2!+;G$!tk-3!$;R$3!thpR!th&4O2g06]B!8^rS9SO7!tK'!&Hi8!4SK$KOQ1HQKO!&D7$KPf5g06^e!t;Uf0O6!v`,KO!'`:$>f5QK!1qs$1!&I[0!tc9!4=U$11!sp+f0!#np$>f7Q1H!&Iz$!$gI$!&\@$!&I{+D!tN/1bf!11~$f6QGR!tN&!$n70!s~,!$n5-5^!%[#%[!%YB5!%Uq$[!%Z|%SKQ!%[#;[!sR/!%pF,[O!{2$R!%Wj7fHO4QKQ!%~G45!zL$!459%!%~G$KSO1SKTO2SKU!%~GAKSQKT!tT&KT!%~G%4>O4QKU!%|?:\O2SKVO2SKW!+9\^9!BU5$2SKXO2SK!/]&%2AQKWO1SKZQ!&#D'KXO1SK[O2SK!tJ$]!uK9KWQKZ!uB'ZO2QKYQK\!&#LSKXQK[!sm'[!&#L+OO4QK]!v3;]O!wN$^!&#L+^O2SK_!uL,^O1SK`Q!&#L-^!x`%aO2SKb!uK:^QK`!t\'`O2QK_QKa!&#LV^!tC,!z50!tS$!u['fO4QKb!&#I2[!&#I7]!&#I686!&#I68;!&#I68@!&#I7d!{g,!&#I$Kc!%cT2Kd!%cTAdO!&#I%Ke!%cT$Kf!}N&g!w-:dQKf!vuKKcQKe!%cTMd!td/!wA-dO!&D#g9:O4QKg!vf3e!%g<2Kh!vf4i!vfBe!%g<&Kj!vf&k!vf&l!vf:iQKk!vfLhQKj!vfNe!td/!vf-eO!&#Xg9<O4QKl!&#X~!&#X0f!#5X&m!%$N-KmO!&#XB:0!%i+0:0!sY'!#8e'GO2SKn!s~0n!sK%!&CNQoO2SKo!so0o!so%!&#aL::!#5u$p!sm0p!sm$!&#^ug01@]SKqQ!A48%!'C++1!6<A%!$\E'bQ1HQ:gQ1vg01A[SKr!s['O2Q7!/%j,g01B8SKs!sE%Q5[Q7Ug01B_O2SKt!$6y&vO2!0fj%7HQ2>Q7G!sr'GFg01CaSKu!t/'SKveQKvQKq!A:u&!tv-~!tv2W!tv'~QKr!sV'O2Q2!-y6-Ks!s@%Q!t_,~!t_,1!s:$O!s`'GFQKu!A<?'KweQKw!&'77!#AN-!/^:$fn!#AN'!A5W'5Q7;Q7:f=!$i:$pB012EQ7:QErpB112Ef>!%oC$Eof8!sR&B!sR37P!sR%QEwQ7Mf;!sN&H!sN4D!sz&I!A6J'>!sR&M!tN4l!sR&N!tN&ifA!sR&R!sR4f!sR&S!sR&cfD!sR&W!tR4>!sR&X!%qk'+01mp+02@!w~+!%Rr7:a!'J\K:bO4SKxO1SK!7ON%!'J_2:]!#b7$6nQ28QK!-=[0!+XR%2A!'vzc:cO4SKz!'qQ26o!#I&%!-@b3+02!v&$BO!-vh9Kz!zE$!'-vC:c!-jEX!u$%{!v+$+08Jp+0:?O1!C:12:fp!C:15!&3<&:@O!+@e?!$fX2!$N>9!s<66QHVO4f6!+=W/!sg2!sW2!$N~'!s[16!sU;6!t-46!sz;!s6=8!+=v&!$CjD!%D6vIW!$K,'SK|O!$noC!tR:!$+a@!%wb${O2SK}!$,L/!t>E!%wh\K}!$F@&!$E=98!$z6/!tNt!+:;'Q!+@/d!&46'5Q1DQ!+:-$SK~!#=v$t!sF&K~!+:A5!x4mFD!x%;!%JC$!$`Ck!$GL<!s%%2=QJ1!%?]&f0Q2!16g&!%IA&QFN!s2,!$Do&f7O2f8O2!s7,6!%x;&OQ11f8!'xP%!s2$Q2<O3!sj0Hw!#XV'6!%J[@!$HKW!$`O-!$HW0!#:W:gO4SL0O1SL!$p}%2>!#7N9!sP$2!sK%L2!#8S9gO4QL1Q3q!9#P$!D`^$Cp!CCV%!=at$Ip+08U!#EE$>!$I$+2?i3d3HclpB213di3e4Ok2!$sI$ei3f2F!$sE$f!s+$D!s+$!&BM$:i3g2zh!s2$g!s+$!%xO$9!s8-!$xY$J!s8,!&CU%I!s8-!&Cy$G!s8-!&D?$F!s8%i3h2H!+A[$hi3i2H!$4v$i!&E7B!#Bx/!3;R$fl!#Bx'ei3j2H!$cE$ji3k2H!ui%ki3l2H!ui%!v1%!&Dl$C!s+$D!tg,!&F4q!&F-~!&F-~13=i3m5Hlv!AFs$3mQGFO4i3n2X!$Yx$n!s+'!%I1&3M!%,-=IaQI2f1O2e!sW,22g06`KQI2!#ji%!#jVeMO2O6SL3O3O3O2e!%l$/Of0O3SL4Q!%~M'Pf1O3SL5g06ah!''l,+09!sF$Qf2QI2!'R0&72p+06D!%vY%cJQ1bQI0QI!BV$-9UO2SL6!BOD,!s8%7!#m5%!%Nn'b!#lG$>f0!zz&QFiQ2=Q!#lD&!C_$%:[g03j@SL8f1O1!s5%ke!t?/WO2SL9f1O2SL:!sG%mD!tN/!sG$;f1O2g03neQ!s2%O2SL<O2SL=!tI%!t/&L=QFWQL:QL<QI!Eq`&88!#83+!'3I11f0!':60YO2SL!:-q&Gf1!#l|+5!,pQ'0128!#G[&!vc$C!t-;!vF%!t/0XO2SL?!t/%!#nN&1H!vo&!t0/Q2WQFT!'1d+L!:I0&!wD$!%S''!CEc$fP!#i_+X!#i_;X!#i_&L@!#i_;X!sR/!#ZM,X!#ZM0!#i\-EO4QL@!#i\44oO2SL!+|B/LAO1SLBO2SLC!#i\ALAQL!+|7&L!+|7&4;O4QL!+|70L>O2SLD!#iM_!CED$2SLEO2SLF!#g#'LDO1SLG!#iM+LEO1SLHO2SLIO2SLJ!u<9LDQLG!u3'GO2QLFQLI!#iMSLEQL!+|r&LH!#fp+LO4QLJ!#iM:Z!|,%K!#iM+[O2SLL!uL,KO1SLM!#iM/!#o/$LNO2SLO!uK:KQLM!t\'MO2QLLQLN!#iMV!#p\-KR!uL'cO4QLO!#i>2X!#i>7Z!#i>73!#i>78!#i>7=!#i>7!ArL12SLP!#eV2LQ!#eVAa!#i>&LR!#eV$LS!},&T!vw:QQL!+{GJQLPQLR!#eVMa!td/!~/-!+x41!#i>[7O4QLT!vf3b!#i>2LU!vf4V!vfBb!#i>&LW!vf&X!vf&!':F9LVQL!+{GJQLUQLW!vfNb!td/!vf-bO!#i>h9O4QLY!#i>~!#i>0c!#5I&Z!#f^-LZO!#i>B9m!#i>09!#iq'!#i>'DO2SL!+|t/L!+|t%!#i>QlO2SL!+|e/L!+|e%!#i>M7!#5f$!+|c/L!+|c$!&iv~!&iv-!#=N'!2]k$fb!#=N&!&j4WgO!',b&!#]d5!$_tDIZ!#Sl'K|!$^jO!#S+2!#Qj'!#Ad&!s2$!%vk%1!#SK'!$_#6fm!#Lo$!$^z%!s+$!&l<~!&l<p!#M-~!#M-~13=!s+$m!#aU%3O!C18%!#LA,dlQL6Q!#Ii%O3O8O<i3o3WM!$V3$oi3p3MU!s3%p!s+$bQ1@!$M@7!$<?$K!$Lv'J!s5,QKI!s3'3qQK<QK=QK>Q!$@@/K@Q!$?d$?Q!$<W$W!$<\+QKBQ!$?B%!$<g$KKQKDQKEQ!$>V%!$He+f0O1!#M]+Pf1O3!#MZ+Qf2O3!&L~%3O2fCf4!&Dm$f3O5Q2=!CH4`9W!#i$%9Tf!C+zP!$``9Rp!$[@$SL^O2SL_O6SL`!D|$H9Tp,2mEf!D{}~!D{};!uv$1bQL_!DZ-;L_!&:=-!#\@4QL^!-4g,!D3ZCL_!tE$O!D3P99Up!D$dH9Wf!,cG%!Cn#$L;!Cms;9WO!CeU<!sC$!C]u59Y!CV{/9W!#6O'!#LO'!C1n&0p!#PO$!CPi8L9Q42QL`!C1Y-!s$3!{7eX!v^+f5!{7g!$GE%5SLaO2SLbO6SLc!{7J!B-f$f!D}%~!D}%;!uv$1bQLb!{7=b!{7Ca!{7Pb!tE$!{7<V!{7KXf!D|l99XO!Cv8<9!Cv8>9!Cv899!Cv809!Cv84L?!{C/!Cv%;L?!{C$c!{C=!xf~!xf0Vf6Q!Dh1&!{::!ua$PO5SLdO2OB!E5ub9Z!xQ'Wf7!}&g!#;?$O5SLeO!E67K9X!||%8!||~!||=Xf8!w<CVp+09RO5SLfO2SLg!}N=g!}NCf!}NP!#^v$!}N<Y!}NK[f!D|}99[!}N?!CxB>!s`%!}N6]!}N1[!}N4!#\>,[O2SL!Cnj-9\!}]<!CnjNLgO6!~->!zE:Y!zE%9!zE~!zE=Yf9!zECWp+09SO5SLiO2SLj!zE=j!zECi!zEPj!to$!zE<Z!zEK\f!D}f99\!zE?\!zE?!D#a99!D#a09!D#a-!$Pw%0!zl&!z-9KV!z-Oj!z-=!yW~!yW0Zf:!yWCXp+09TO5SLk!#94$!{m8[!{m%;!{m~!{m=\f<!u<CZp+09VO5SLlO2SLm!{m=m!{mCl!{mPm!y_%!{m;]!{mK_f<!{m:_!{m?_!{m?!D$p99a!{m1_!{m-HN!{m,`!{m;HM!{mOm!{m>!yZ~!yZ2]f=!yZC[p+09WO5SLnO2SLo!yZ=o!yZCn!yZPo!to$!yZ<^!yZK`f!D~+99`!yZ?`!yZ?`!yZ:!D/L09!D/L>9`O2SLp!#=h-!D/L;Lp!yqOo!yq;!yl~!yl0^f>!ylC\p+09XO5SLq!#Hl&!tj~!tj-_f?!tjC]p+09YO5SLr!E4$B!sh:^p+09ZO5SLsO2SLt!|#Cs!|#Pt!yT%!|#;a!|#Kcf!D~^99c!|#?c!|#?c!|#:!D1S09!D1S>9cO2SLu!|#/d!|#<u!|#Ot!|#;f1i3q3_!&x8%qi3r4Hgf!s4%r!#iV'1!#iV4012Di3s3_!BYG$3s!sSCp!$4S/1!sL4i3t2g!$53$!&vB$U!s+$V!s+$!&VE$T!#fm%!&zj8!%D\$p!1~S&;!$y7$8!s2$g06fM!ytA!si$Q!%E@$Op+07!'k}&!&F45Jl!'#j?!sF&O;Q!&~-$L3O2f<f:f;Q1@QL4QL5!&z^Hp+09S!%,j$!&se$P!&w\FPO2SLv!&w\+!sl$!%-['LvO2SLw!&w_0!zQ&!s{$JwQ!&yl5O!&ylBQ!&yg3p+09R!u4/O!u4>K7!u#1RQK:!&yS4M!&yS'p+09Q!t'/N!&yV<MO!&yV0JqO2O3SLx!sq-QJs!sQ%4SLy!%Bw$^QFTQLxQLyp!'1y%8\!&^\1kO6QIe!tZ%!%LF&NO3SLzeQLzg06h3!uC$f3!sJ+OQI2f0f>f2f1Q1RQFTQ:[Q!+;B$I!&`t$!~R$7;Q!#~P'!#vc2!&KgD!&ryV!'E:%!&KE'L{!%z_GZQIV!&sQ1!$N+,!tW:!t&MY!t&4!$MfN!vb,!&pA'0f1!&pA+I!-NJ$!&p`,!,oc$L|!'ZS%Q1Hf3QH~O2!$=N$!$L#:!$~6$!%vn%,2BffJO!Bd8$>!&np%6ie!$@]$!#:<+3!$Bn$MO:i3u4HBA!$Ct$u!s<$!,Iv$!#u9%p+08VOSi3v2HA!sK$v!t'$D!%a3]Q!%a-%T!%a-?]!%a-,Q!%a%>]O5QJ]!%a%4I!%a%&M!%a%%kO:eQJ^f1!DC&?!u4J2kQ4u!%eE%J_O3!tz&!uG=4t!sq/4t!sb-SL}O3SL~!uhJL~O5QL~!uh-100Q4u!t-/L}O3!uv8!uoK!Fn33QJ_!sw6SM0eQM0eO8!%kM?!%kE,!ug$M!%P9$!%g|&!tg$!%lX$!0EF$SM2QJSO2!+Pk-w2El!zS$wf0O1Q2:QJQO1g06kIQ1PQJWg00@0SM!&8w&!#79%PQ2k!%c'%M3O!$hV+f2!+dK$SM!+pL%Q2:Q5Z!$fA%!s\$!}1$!s\$!sH%SM5QM4!sF,3!~+$!sF,g06ke!t:%f0!$&}/!s-%!#:P$!CZr'!tt$M5!}~$6!s+$2f0!ux%!-%<$212!2A|&PQM3QJW!%o`'M3!%o`GQ2jf0!%qH?LO4SM6Q2oO2SM!:+e$JZQ!%nKA!wM$a!&O&;!s%+!&J-2!'0U,HQO!'_&=!'nKD!$^u9Je!$cND!'nNa!&q=+^!&&~%Z!$`yI!&`L[JF!#<0AZ!&%}/O!&58`!&CP%!&,L'JG!&&Le!y02Jf!$aY,O!#D0&7f4O3QHbQ2=f8!%9l$7LO2SM!$ac%2>!&qQ$QM8!&&>`f0QJIQJq!&3o,!$0f$f5!,;1$^p!-CJ%!&%K$!&zi,!&%K4!&@a$!%s1$O2!s5&E!&%D+lFQ!|p&g06lhSM9!uf&!s<%3QM7O2!}X=!-X2&!~U$!sa'Jn!sa%!~`Fmf1O1!%{G[P!#3'$5SM:p!%ev%!%xu$J!s?%2SM!324$M<!%{GRYQM:QM;!s}%:SM=!#3z4R!#3z$90O:f!$vZ&KK!uq$SM>!'@Y&!vU8PO4!z&$T!#IO'!$6^$!%\S$LQJxQ3qQJyQJzQJ{Q!%Z\/J}Q!%Z$&!%Yf4K1Q!%Y2-f0QK3QK4Q!%W~125f]!7D8$6!tS,!>66B9PO4SM!'Cy$9KQ8;QM!?dN>9!>69S9P!%m5?!>69;!t8$!9X&'!%Rs9!>6?;!sd'@!%Oz9!sE&Xp+05<p+058!%S>9!>6K;!si'!s'$TQ2<!%S@@P!%ls1l!%ls:l!%ls&hOJO4g06mKSM@!#Y/$!+fY$!&&b&5Hnobs!|s,!{rQZ!}5:Qp!~`$5!}'&K!s5%2SMAp+09OO!}K$!1gw%!#~I$!y~$!&uP$!%iV=!%S=,!%]I+Lv!%h9$!%SKFQ1rQ!%i<@Lw!st%!%Sq2!%\t$3!%\t%2!%\t%R!%\t+SMBO2g06nlSMC!%\j~!%UG$Q1HQL!%hH'MA!s6$v!s6&SMD!%iFSRO4SMEO1SMFp!%mC%MG!$CQ%M!s8+HQ!%iL$!sP%I!s>+J!~L=!t#$K!~OR!>1J%SML!~R:!s|$!'gD:!sC$Np!97/&!=|Y9!sM%O!~[:!sC$Pp+05!=|b9!sH%Qp!9f+&>p+05!=|n9!sR%R!~d:!sC$Sp+056p+05V!~gDRO5SMT!~j0nO3SMU!~m9nO3O3SMVp+04j!$GQ+!sp%Jp!%cV%8ip+08g!%vIE!%]Y,!%g`5QO2SMW!|T%!%]tFQ1rQ!%gPHMWO2SMX!t%%!%^O2!}W%4!}W&3!}W&S!}W/Y!%vBF!%`3,!uS6RO2SMZ!tP%!#47$p!uX@!%j2/MO2!u]HZO2SM[!t3%!%a32!u]%5!u]&4!u]&T!%v?/!%n%%!#45~!%{N+H!u-+!vC+SO2SM\!u6%PO2SM]!#8W%N!s8+^Q1HQM\!s6+_!#4^SUO4SM`O!z1,!,_N%!#D&$!s8$b!#4[&!sM/c!#4X<!sy$d!#4XQU!#4X&e!#4X9!s|$f!#4X9!sC$gp+05ep+05!=mQ9!sM%h!#4X9!sC$ip+05!=mZ9!sH%jp+05]p!;&T&!=mf9!sR%k!#4X9!sC$lp!;;T&Y!#4XCUO5SMm!#4X-51O3SMn!#4X751!#4X$op+04m!%vj,M!z1$UOJ!,I]'cg070N!#@a+!{Q~!&-[&!yK9SO4SMq!yKRS!yK'r!yK:!s|$!9rK9!sC%tp+05cp+05_!yK:!sM$u!yK:!sC$vp!%s3$C!sH<w!xw:!sC$xp+057!xoASO5SMy!#:I/oO3SMz!#:I8o!xo%{p!--\$!%rL0CfPp!-:L%9XQM[p+09MQMZp+09O!#30<!tz$|O1SM}p+09N!~q$!s6$~p+05C!|C:SO4SN0p!'zo/Wp!#FM&!'pk1!%rH|T!'s6&6GfQp+08lp+06If2p+08ef?f7f>p+02mf=f<p+06Hp$1M!%r#6F!&AT-W!&AT%!#HL$O2SN1!#9#~!&AN,HQMXp!#Df$!#8e%L!s5'1HQMW!s3&SN2!#8b:!x6%OO2SN!-06%!#9P$!s8$4!sl$~!s6+5Q3qQMqQMrQMsQ!|E0MuQ!{i%CQ!xW%[!x\,QMwQ!{G&!xg$Q2<QMyQMzQ!z[&!#A~0SOJf0O5g03`iSN6!w,+X!w,&!uL$VO2SN7!w,~p!&<8,H!|/&O!w,+M!s5'1H!|C'O2SN8!#<iSTO4SN9O!#|,'N!0_w%!&E;$!s8$;!#<i%!sM0<!#<i<!sy$=!#6DQT!#6D%N!%?_9!s|%?!#6D9!sC$@p!9o`'!#6D9!sM$A!#6D9!sC$Bp+05!>849!sH%Cp!:I4&!t>$!>8@9!sR%D!#6p9!sC$Ep+058p+05X!#<iCTO5SNF!#<i/0O3SNG!#<i80O3O3SNH!#V>$!{C0TOJ!#3V$Q88Q1eQ1eQ2=!#E5~!#E5+M]QM^Q!#DM$!#>C%f0OK!#4x-Y!|q&Xp!%8O%N!,L?$ef0O2SNJf2O5!$%L%c!=5;%!u9~!u9-!&A<&!#GH5TO2SNK!#GH$Q!}W+O!s5&SNLQ1HQNK!sE'!}WSVO4SNMO!#Kx&!}T&Q!s5,!}Q$!sG-!}N<!>5RS9!>5R?9!>5R;!t8$!9PI&b!}B:!>5X;!sd'F!}<:V!&OM,!}e$>!}9:!>5d;!si':p+05Z!}3DV!#`9052!#`9952!#`9&n!}&1V!{M3Z!{M&Yp!$eX%NJf3!{@,!#zg@!#`eP^QLeQNLp+09S!#`:$WQ2xf!;8i%!|H~!|H'!#`;&!|H6VO2SNN!|H%S!|H+Q!s5'1HQNN!s3&SNO!|HTXO4SNPO!}[,!0]y%!$ny$!s8$R!|N'!sM/S!|Q=!sy$T!|TRX!#:y&U!|W:!s|$V!|Z:!sC$Wp!9m,'!|]:!sM$X!|`:!sC$Yp+05!={'9!sH%Zp!#j~&Dp!#jJ$C!sR<[!|i:!sC$\p!#je&\!|lDXO5SN]!|o04O3SN^!|r94!#:y$_p+050!|u1X!|u3\!|u&[p!$o7$SN`QNJf5O!-mT%!{_~!#^P,!{_6WO2SNa!{_%T!{_+R!s5&SNb!{b$!+yd%!#9%TYO4SNc!{8%U!#9%'T!s5,!{Y$!sG-!{V<!>'@S9Y!#9%?!>'@;!t8$+05ip+05e!{J:!>'F;!sd'I!{D:!sE&ap!;UR&A!{A:!>'R;!si'=p+05]!{;DY!#9%15!#9%:5!#9%%51!{21Yf1!{21]!{2&\p!$m3%!#AM$1O2SNdf6O5!#9'nb!#rj9Yp!#[M$!zo&!s:$U!{,%W!#9S$[Q2xf!=zo$!|l~!&lK,!|l6YO2SNe!te%V!|l+T!s5'1HQNe!s3'!|iS[O4SN!-Jr$9W!|i+V!s5,!|i$!sG-!|i<!=|pS9[!|i@!=|p;!t8$+05kp+05!=ox99!=|v;!sd'!=o{9!sE'cp!+SA'!|i:!=}&;!si'!%8O$!|iD[!|i27!|i;7!|i'3!|i1[f3!|i1`!|i&_p!$o?%!|i%4O2SNgf9O5Q88!HN2%!s/~!s/\@Q1@!s/$!>=,4!snP!=[t'!ut$O!#pd$fI!#pc/fHfGfF!#pZ,H!},+:5O2SNhp+0:!$Xn$!HHN,f?f>!#pL'!}F%:0!sP+!#pV4f=!t--!~=&Nh!~0$!t'&<f!A\6$Op!#Z7$hQ1<g0728O2SNi!}3$Q23f8!&[`-!uS$!~H$8Q1_g073ZSNj!#4S$!HMAc!?cy%!,lL'FSNkO4SNlQ2=!D-K$f8!#5c%_O4SNm!t\0!#3~B:6O4SNnO1!ux&!#3~$:!s5-Q8;Q!sG/!#3~::6!#3~R!=77$!#3~::6!#3~:!t8$+06Fp+06!B=f9!sd%A!sd=5f!#3~8!t''>p!#~W,C!t0<D!t0>Zp!9C:$!#3~@:6!#3~1R!#3~:R!#3~&NO!=4^%!%EY&:7!%+W&!%E\&!s8&!%E\$!zz$o!$bB-i3x3j5!%ss$xO2i3y3w4!+ss$yO2i3z3w4!$@,$zO2i3{3w!%{<%{O2i3|3w2!#5N$|O2i3}3w1!sq%}O2i3~2j!sp%~O2i402j!so$40!#Q;%bO2i412t!sX$41O2i422t5!s4$2O2i432t!t'$43O2i442t3!s4$4O2i453x1!su%5O2i462a7!s4$6O2i472a!s{%7O2i482a!s{%8O2i492a!s{%9O2i4:2a!s{%:O2i4;2a!ti$4;O2i4<2a1!s4$<O2i4=2a!t>%=O2i4>2!-ad$4>O2i4?2t!sP%?O2i4@2t!sP%@O2i4A3xra!s5$A!#AvnfQLr!#?]%Wp!#?x$!#:Y$:p+09_Q2xf;!$>N$!#8k~!s/]!#9IxQ!#9IS7O2SNpp!,\j%!#9IC2!sP&SNq!#9LKpO2!t-,!#9L/ZQ!#9?$Y!#9?7!#8#$!#7mR8O4SNr!#7L$4!#7m'3!s5,Q8;Q!sG/!#7m;!B?cS:8!#7m?8!#7m;8!#6h$Hp+06D!#7m98!#7m;!sd%5h!#7m9!t'&!#l%/C!t0<D!t0>\p+06<!#7mC8!#7m1T!#7m:T!#7m&P!#7m39!#7m3!s8%!#7c0p!#7\%p!#7U%p!#7N%p!#7G%p!#7@%p!#79%p!#73%pB!#7,0!s6$!&Ec%4!s~&4!&B[%44!s-&!#ar%46!s-&7!s-&!%zN%49!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!#k+%!#3{~!#3{%!s/P!#4PxR!#4P%J!#4PK8O2SNsp!#F}$!#4PD3!sP&SNt!#4PK!'/d$!t-&!#4P/[!#4P%Z!#4Pm9O4SNuO!#IH&!#4P%4!s5,Q8;Q!sG/!#4P;9!#4PS9!#4P?9!#4P;9!#3K$Ip+06!B;b9!sd%A!sd=5i!#4P9!t'&Ap!$7>,C!t0<D!t0>]p+06=!#4PC9!#4P1U!#4P:U!#4P&Q!#4P3:!#4P3:!#4P~!#4P~!#4PC!#C?nj!#^79ap+09]!#^7'[!s5%2p+09_!#C[$cQ2xf!=xf%!#5S~!s/T!#6$xT!#6$%L!#6$K:O2SNvp!%w=&!#6$B5!sP+!#5}I!$UP$!t'&!#5}/]!#5}%\!#5}m;O4SNwO!#E|&!#5}%6!s5,Q8;Q!sG/!#5};!B<'S!=MF$!#5};;!#5};;!#4x$Kp+06G!#5}9;!#5};!sd%5k!#5}9!t'&Cp+05gp+05c!#5}9;!#5};!t0&_p+06?!#5}C;!#5}1W!#5}:W!#5}&S!#5}3<!#5}3<!#5}~!#5}~!#5}=!#3Lf!s/k!#4<xU!#4<%M!#4<0I!#4<<;O2SNxp!#CH$!#4<D6!sP&SNy!#4?Kx!#4?$8!#4?4^!#4?%]!#4?m<O4SNzO!#Ek&!#4?%7!s5,Q8;Q!sG/!#4?;<!#4?S<!#4??<!#4?;<!#3:$Lp+06!B8#9!sd%A!sd=5l!#4?9!t'&Dp!$%p,C!t0<D!t0>`p+06@!#4?C<!#4?1X!#4?:X!#4?&T!#4?3=!#4?3=!#4?~!#4?~!#4?;!#C6nn!#C69ep+09a!#C6'_!s5%2p+09c!#C6$gQ2xfC!#C6~!#C6P!#5oxW!#5o%O!#5o0K!#5o<=O2SN{p!&}\&!#5oB8!sP+!#5lI{!#5l$:!#5l4`!#5l%_!#5lm>O4SN|O!#EW&!#5l%9!s5,Q8;Q!sG/!#5l;!B8HS:>!#5l?>!#5l;>!#4g$Np+06!6X>9!sd%A!sd=5n!#5l9!t'&Fp!:XJ&f!#5l9>!#5l;!t0&bp!9nX$!#5lA>!#5l1Z!#5l:Z!#5l&V!#5l3?!#5l3?!#5l~!#5l~!#5l5!#3Df!s/b!#4'xX!#4'%P!#4'0LfH!#4':>O2SN}p!#B~$O2SN~!#4-B9!sS+!#4-I}!#4-$;!#4-4a!#4-%`!#4-m?O4SO0O!#EI'O!2O]%::!s8+!#44&!sM03!#47<!sy$!#4:R?!$Dq%O5!#4=9!s|$6!#4@9!sC$7p!8[z&!B4E9!sM%8!#4F9!sC$9p+05o!#4I9!sH$:p!9Mz%!$3u'C!sR<;!#4O9!sC$<p!$3\%6C!#4RC?O5SO=!#4U/[O3SO>!#4X8[O3O3SO?p+05W!#4[3@!#4[3@!#4[,SO@!#4^~!#4^~!#4^$!#CDm:2!#CD9!'CE$!#CD'c!s5%2p+09g!#CD$kQ2xfG!#CD~!#CDG!#66xZ!#66%R!#660NfJ!#66:@O2SOAp!#CE$!#C;D;!sP&SOB!#66JO!+{y$!t-&!#66/c!#66%b!#66mAO4SOCO!#Eh&!#63%<!s5,Q8;Q!sG/!#6,;!B5+S:A!#C>?!B5+;!t8$!95c'!#5y9!B52;!sd'!9pk9!sE'Ip+05mp!#nm$C!t0<D!si=5ep+06E!#5jCA!#C>1]!#C>:]!#C>&Y!#5a3B!#5a3B!#C>~!#C>~!#C>,!#3?f!s/Y!#3ux[!#3u%S!#3u0OfKfG!#3u8AO2SODp!#C7$O2SOE!#3xB<!sS+!#3uID!#3u$>!#3u4d!#3u%c!#3umBO4SOFO!#EZ'O!%@;%:=!s8+!%@;&!sM0I!#3~<!sy$J!#4%Q!-$9%SOK!#4+9!s|$L!#4/9!sC$Mp+06Rp+06!-$Y9!sM%N!#459!sC$Op+06!-$_9!sH%Pp+06Jp!:pB%5!-$b9!sR%Q!#4>9!sC$Rp!$lV%6F!#4ACBO5SOS!#4D/^O3SOT!#4G8^!#C,$Up+05Z!#4J3C!#4J3C!#C,/V!#4M~!#4M|!#B}n6!#B}9mp+09i!#B}'g!s5%2p+09k!#B}$oQ2xfK!#B}~!#B}>!#5}x]!#5}%U!#5}0QfMfI!#5}8CO2SOWp!#B~$!#BtD>!sP&SOX!#5}K!%GA$!t-&!#5}/f!#5}%e!#5}mDO4SOYO!#EI&!#5z%?!s5,Q8;Q!sG/!#5t;!B1|S:D!#Bt?!B1|;!t8$+06Tp+06P!#5h9!B2&;!sd'4!#5b9D!#o#,0p!#nK$C!t0<D!si=5hp+06H!#5YCD!#Bt1`!#Bt:`!#Bt&\!#5P3E!#5P3E!#Bt~!#Bt~<!#Bl~!#Bl9!#3dx^!#3d%V!#3d0RfNfJ!#3d8DO2SOZp!#Bm$O2SO[fF!#3g@?!sS&SO\!#3gK!%QU$!t1%!#3g0g!#3g%f!#3gmEO4SO]O!#E;+^!#3j%@!s8+_!#3m&!sM/`!#3p<!sy$a!#3sQE!#Bf&b!#3v9!s|$c!#3y9!sC$dp!9:O'!#3|9!sM$e!#4#9!sC$fp+065!#4&9!sH$gp!:+O&1p+05m!#4,9!sR$h!#409!sC$ip!$v;%6I!#43CEO5SOj!#46/aO3SOk!#498a!#Bf$lp+05]!#4<3F!#4<3F!#Bf/m!#4?~!#4?t!#B^n:!#B^8:1p+09m!#B^'k!s5%2p+09oO:p+0:3Q2xfO!#B^~!#B^5!#5ox`!#5o%X!#5o0TfPfL!#5o8FO2SOnp!#B_$O2fH!#5l@A!sP+!#5iIn!#5i$C!#5i4i!#5i%h!#5imGO4SOoO!#E#&!#5f%B!s5,Q8;Q!sG/!#5`;!B-wS!>6X$!#BR;G!#BR;G!#AM$Wp+06S!#5T9G!#BR;!sd&7!#5N9!sE&Op+063p!#mf$C!t0<D!si=5kp+06K!#5ECG!#BR1c!#BR:c!#BR&_!#5<3H!#5<3H!#BR~!#BRy!#3+f!#3P~!#3P@a!#3P%Y!#3P0UfQfM!#3P8GO2SOpp!#BK$O2SOqfIfE!#3S>B!sS&SOr!#3VK!$gh%D!#3V4j!#3V%i!#3VmHO4SOsO!#Dq+t!#3Y%C!s8+u!#3\&!sM/v!#3_<!sy$w!#3bQH!#BA&x!#3e9!s|$y!#3h9!sC$zp+06Xp+06!B&t9!sM%{!#3n9!sC$|p+06!B&}9!sH%}p+06Pp!;N''!#3t9!sR$~!#3w9HO4SP!#P/$p+06L!#3zCHO5SP1!#3}/dO3SP2!#4$8dO3O3SP3!#O`$!#4'2I!#4'3I!#BA-P4!#4-~!#4-l!#B9n>!#B995p+0:1!#B9'o!s5%!vd$3!#B9$7Q2xfS!#B9~!#B9+!#5^xc!#5^%[!#5^0WfSfO!#5^8IO2SP!v9$FO2O2!?|P%!#5[;D!sP+!#5XHP5!w$%F!#5X4l!#5X%k!#5XmJO4SP6O!#DZ&!#5U%E!s5,Q8;Q!sG/!#5O;!B'XS:!B'X?:J!#B0;J!#A'$Zp+06V!#5C9J!#B0;!sd&:!#5=9!sE&Rp!;=P&2!#5:9J!#B0;!si%!;^?$N!#54CJ!#B01f!#B0:f!#B0&b!#5'3K!#5'3K!#B0~!#B0q!~|g!#3?~!#3?7d!#3?%\!#3?0XfTfP!#3?8JO2SP7p!#B%$O2SP8!?\`%!#3B;E!sS+!#3BI!,&i$!sY%!#3B0m!#3B%l!#3BmKO4SP!%nE$:GO2SP!%nl%:F!s8+!%nl&!sM0!%nl<!sy%!%nlQ!>R+$O1SP!+/M:!s|$!%nl9!sC%@p!8eJ&!B#l9!sM%!%nl9!sC%Bp+06!B#u9!sH%Cp!9Pr&7p+063!#3`9!sR$!%nl9!sC%Ep+05op+06O!#3fCKO5SP!%nl0gO3SP!%nl9g!#At$H!#O&$!#3o2L!#3o3L!#At/I!#3r~!#3rd!#AlnB!#Al99p+0:5O5QNtp+0:7!#A`$;Q2xfW!#A`~!#5>yf!#5>%^!#5>0ZfVfR!#5>8LO2SPJp!#Aa$O2!?zQ'!#5;9G!sP&SPK!#5>KJ!#5>$I!#5>4o!#5>%n!#5>mMO4SPLO!#D+&!#5;%H!s5,Q8;Q!sG/!#55;!B$GS!>To$!#AZ;!B$G;!t8$!9:t'!#5%9!B$M;!sd'=!#4{9!sE&Up+069p!#k]$C!t0<D!si>1p+06Q!#4rCM!#AZ1i!#AZ:i!#AZ&e!#4i3N!#4i3N!#AZ~!#AZi!~wg!#31~!#31-g!#31%_!#310[fWfS!#318MO2SPMp!#AS$O2SPN!B9l%C!#34:H!sS+!#31IM!#31$J!#313:0!#31%o!#31mNO4SPOO!#Cv+!2;s%:I!s8+Q!#37&!sM/R!#3:<!sy$S!#3=Q!,N4%SPT!#3@9!s|$U!#3C9!sC$Vp+06^p+06!,N=9!sM%W!#3I9!sC$Xp+06!,NC9!sH%Yp+06!t9$:p+06!,NF9!sR%Z!#3R9!sC$[p!;tv&R!#3UCNO5SP\!#3X/jO3SP]!#3[8j!#AI$^!#NC$!#3^2O!#3^3O!#AI/_!#3a~!#3a\!#AAnF!#AA9=p!%<0%!}r%7!s5%!vT$;!#AM$?Q2xf[!#AMv!#59xi!#59%a!#590]fYfU!#598OO2SP`p!#AN$O2!?xd+!#568J!sP&SPa!#59K`!vq%L!#5942!#59$:1!#59mPO4SPbO!#Cq&!#56%K!s5,Q8;Q!sG/!#50;!&n+S:!&n+?:!&n+;!t8$+06`p+06!&n+9:!&n+;!sd'!&n+9!sE'Xp!;q0'!#4s9!&n+;!si'!s'$!&n+C:!&n+15!&n+:5!&n+&5h!#4d3Q!#4d3Q!#AD~!#ADa!~og!~x~Q1efj!~x&b!~x1^fZfV!~x9PO2SPcp!#A=$O2SPd!B6B%FfB!~{9K!sS&SPe!~{Lc!~{%M!~{53!~{&2!~{nQO4SP!%|_$!tw%g!~~&L!s8+h!#3%&!sM/i!#3+<!sy$j!#3/Q!,Y5&Pk!#329!s|$l!#359!sC$mp!9@c'!#389!sM$n!#3;9!sC$op+06!,Y59!sH%pp!:+3&=p+06!,Y59!sR%q!#3D9!sC$rp+065p+06U!#3GCQO5SPs!#3J/mO3SPt!#3M8!,Xv$Pu!#Mw$!#3P2R!#3P3R!#A6/v!#3S~!#3ST!#A-nJ!#A-9!$mS%5QOBp+0:?!#@z$CQ2xf_!#@zm!#4wxl!#4w%d!#4w0`f\fX!#4w8RO2SPwp!#@{$O2!@&t+!#4t8M!sP+!#4qI!&~7$!t'&!#4q/5!#4q%4!#4qmSO4SPxO!#CC&!#4n%N!s5,Q8;Q!sG/!#4h;!%#@TS!#@n?!Ayo;!t8$!8hI&!&hC9:!Ayu;!sd'!&eE9!sE'[p+06?p!#iZ$C!t0<D!si>7p+06W!#4MCS!#@n1o!#@n:o!#@n&k!#4D3T!#4D3T!#@n~!#@nY!~d~!~dbm!~d&e!~d1af]fY!~d9SO2SPyp!#@g$O2SPz!@/5+fA!~g7N!sS&SP{!~jLy!~j%P!~j56!~j&5!~jnTO4SP!%?w%!tw$}!~m&O!s8+~!~p'!sM-Q0!~s=TO4SQ1!~vR!&d~&Q!-_99!s|%3!~|:!sC$!}7$dp+06!&d~9!sM%5!#3&9!sC$6p!%yl$B!sH<!~@$\p!<0^'!#309!sR$8!#339!sC$9p!<OK&!&d~C:TO5SQ:!#39-60O3SQ;!#3<76!&d~$Q<!#M8$!#3?2U!#3?3U!#@]-Q=!#3B~!#3BL!#@UnN!#@U9Ep!%$I%O\p+0:C!#@U$GQ2xfc!#@Ud!#4fxo!#4f%g!#4f0cf_f[!#4f8UO2SQ>p!#@V$O2!BPO'!A4f$!#4c3P!sP+!#4`HQ>!#4`$R!#4`48!#4`%7!#4`mVO4SQ!'I#$:!&h/':Q!s5,Q8;Q!sG/!#4W;!&h/S:!&h/?:!&h/;!t8$+06fp+06!&h/9:!&h/;!sd'!&h/9!sE'^p!<%E&!&h/9:!&h/;!si':p+06!&h/C:!&h/16!&h/:6!&h/&5n!#433W!#433W!#@L~!#@LQ!~S~!~SYp!~S&h!~S1df`f\!~S9VO2SQ@p!#@E$O2SQA!@=p+fDf@!~V5Q!sS+!~VJ@!~V%S!~V59!~V&8!~VnWO4SQ!/Dr$:SO2SQ!3sP%:R!s8+D!~\'!sM/E!~_=!sy$F!~bRW!#@8&G!~e:!s|$H!~h:!sC$Ip!8og&!Aro9!sM%J!~n:!sC$!}0$!Arx9!sH%Lp!9Ue&Cp+06!As+9!sR%M!~w:!sC$Np+06;p+06[!~zDWO5SQO!~}03O3SQP!#3$83!#@8$Q!#LZ$!#3'2X!#3'3X!#@8/R!#3-~!#3-D!#@0nR!#@09Ip!$pP$!}Z&!$A'$!$@R&:p+0:KQ2xfg!#@<[!#4^xr!#4^%j!#4^0ffbf^!#4^8XO2SQ!ui$UO2O2!BLA'!A1C%!#4[2!sP'SQT!#4^KS!vV%U!#4^4;!#4^%:!#4^mYO4SQUO!#B`&!#4[%T!s5,Q8;Q!sG/!#4U;!&o<S:!&o<?:!&o<;!t8$!9Ae'!#4I9!&o<;!sd'!&o<9!sE'ap+06Ep!#g]$C!t0<D!si>=p+06!&o<C:!&o<16!&o<:6!&o<&61!#413Z!#413Z!#@6~!#@6I!~E~!~EPs!~E&k!~E1gfcf_!~E9YO2SQVp!#@/$O2SQW!@F\+!#KW$!~H3T!sS+!~EJV!~E%V!~E5<!~E&;!~EnZO4SQXO!#BR+Y!~H&U!s8+Z!~K'!sM/[!~N=!sy$\!~QRZ!#?}&]!~T:!s|$^!~W:!sC$_p+06jp+06!An}9!sM%`!~]:!sC$!~<$!5H49!sH%bp+06!s'$!&e@&C!sR<c!~f:!sC$dp!<Y'&^!~iDZO5SQe!~l06O3SQf!~o96!#?}$gp+062!~r4[!~r4[!#?}/h!~u~!~u>!#?unV!#?u9Mp+0:IO5QPKp+0:K!#?i$OQ!KTN'!#4A~!#4AGu!#4A%m!#4A0ifefa!#4A8[O2SQ!~v$!,:I$]!@]Z+fEfA!#4>2V!sP&SQj!#4AK!%Ku$!t-&!#4A/>!#4A%=!#4Am\O4SQkO!#B5&!#4>%W!s5,Q8;Q!sG/!#48;!Ao#S:\!#?`?!Ao#;!t8$+06lp+06h!#4+9!Ao,;!sd'L!#3~9!sE&dp!&aN,C!t0<D!si>@p+06`!#3uC\!#?`18!#?`:8!#?`&4!#3l3]!#3l3]!#?`~!#?`A!~4~!~4Gv!~4&n!~41jfffb!~49\O2SQlp!#?Y$O2SQm!A~a%!#Js'!~73W!sS&SQn!~78>!~76l!~7%Y!~75?!~7&>!~7n]O4SQ!%6z%!tw$p!~:&X!s8+q!~='!sM/r!~@=!sy$s!~CR]!#?R&t!~F:!s|$u!~I:!sC$vp!9Gx'!~L:!sM$w!~O:!sC$xp!%oa$B!sH<yp!:,v&!&_S&C!sR<z!~X:!sC${p!&_:%6a!~[D]O5SQ|!~^09O3SQ}!~a99!#?R$~p+065!~d4^!~d4^!#?R-R0!~g~!~g6!#?Jn!+0P9!#bf$MO5QPep+0:!+0A$:SQ!KiW'!#43~!#43>x!#43%p!#430lfhfd!#438^O2SR!#?K&O2!BD''!#e\%!#402Y!sP+!#4,5@!#4,4R!%,B%[!#4,4A!#4,%@!#4,m_O4SR2O!uF'!#4&%Z!s5,Q8;Q!sG/!#3|;!AjjS:_!#?>?_!#?>;!I>~$6op+06k!#3p9_!#?>;!sd&O!#3j9!sE&gp!&]=,C!t0<D!si>Cp+06c!#3aC_!#?>1;!#?>:;!#?>&7!#3X3`!#3X3`!#?>~!#?>9!}x~!}x>y!}x&q!}x1mfife!}x9_O2SR3p!#?7$O2SR4!Az&%!#J@'!}{3Z!sS&SR5!}~8A!}~63!}~%!t1$f=!}~/B!}~&A!}~n`O4SR!%3w%!tw$!5d=%:[!s8+8!~+'!sM/9!~/=!sy$:!~2R`!#?,%R;!~5:!s|$!=xQ9!sC%=p+070p+06!AfP9!sM%>!~>:!sC$?p!%kr$B!sH<@p+06hp!&[B,C!sR<A!~G:!sC$!=#T$p+06d!~JD`O5SRC!~M0<O3SRD!~P9<O3O3SREp+068!~S4a!~S4a!#?,/F!~V~!~V-!#>}n^!#>}9!$ZI$!#p@'!|T$Q!#zH&:p+0:WQ!K~G'!#4-~!#4-5{!#4-%s!#4-0ofkfg!#4-8aO2SRG!uf$!~{$!B>t&!#d_%!#4'2\!sP+!#4$5C!#4$5G!v8%!t'%?!#4$-D!#4$%C!#4$TKy!sz&!#3^%]!s5,Q8;QK!$J9%^!#>a>!2z=S:!2z=?:!2z=;!t8$!-2T&!2z=9:!2z=;!sd&6!2z=9!sE'jp!&Xq,C!t0<D!si>Fp+06f!#3=C!2y~16!2y~:6!2y~&6:!#343c!#343c!#>a~!#>a1!}H~!}H5|!}H&t!}H1pflfh!}H9bO2SR!{=$_!#6:$I!Au5%!#IO'!}K3]!sS+!}K6D!}K6H!}K%!sY$f@f<!}K,E!}K&D!#>MmcO4SRJO!#@}+!4Ql%:^!s8+L!#>M&!sM/M!}s=!sy$N!}vR!39:%SROQK!/<e9!t#%Pp!8|Q%6!39%9!sM%Q!}h:!sC$!<1H$!}k:!sH$Sp!9\W&Op!&VD$C!sR<T!}q:!sC$Up!<|v&g!}tDcO5SRV!}w0?O3SRW!}z9?!#>3$Xp+06;!}}4d!}}4d!#>3/Y!~$~142!#>'n!'kh9!#S8$UO5QQTp+0:!'k\$:[Q!L9}'!#3L~!#3L+~!#3L%v!#3L0rfnfj!#3L8dO2SRZp!#=x$O2!B94'!#b~%!#3I2_!sP&SR[!#3L7F!#3L5!&&&%!t-%!CU0$!#3L%G!#3L%F!#3LmeO4SR\O!#@C&!#3I%`!s5,Q8;Q!sG/!#3C;e!#>8Se!#>8?e!#>8;e!#>8$5p+07!1<o9!sd%A!sd=6U!#3K9!sE&mp!&Sk,C!t0<D!si>Ip+06i!#3BCe!#>81A!#>8:A!#>8&=!#393f!#393f!#>8~!#>8%!}Y~!}Y'p+01@!}\&w!}\1sfofk!}\9eO2SR]p!#>4$O2SR^!$-Z$!#HQ+!}_3`!sS+!}\6G!}\6!'B5$!sY%!C3N%!}\&H!}\&G!}\nfO4SR_O!#@W+`!}_&a!s8+a!}b'!sM/b!}e=!sy$c!}hRf!#>&&d!}k:!s|$e!}n:!sC$fp+076p+072!}q:!sM$g!}t:!sC$hp!%cg$B!sH<ip+06np!&Q[,C!sR<j!}}:!sC$kp!&Q9%6j!~$DfO5SRl!~'0BO3SRm!~-9B!#>D$!tt$>!~14g!~14g!#>D/o!~4y!#><nf!#><9!}P$YO5QQnp+0:!'h>$:_Q!LMx'!#3X~p+01B!#3X%y!#3X0ufqfm!#3X8gO2SRpp!#>@$O2!B49'!#b/%!#3U2b!sP&SR!'fa8I!#3X5!%}w%!t-%!COa%!#3X$J!#3X%I!#3XmhO4SR!'f@%d!#>6'c!s5,Q8;Q!sG/!#3O;h!#>6Sh!#>6?h!#>6;h!#>6$8p+074!#3C9h!#>6;!sd%6X!#3=9!t'&0p!&O,,C!t0<D!t0>Lp+06l!#34Ch!#>61D!#>6:D!#>6&@!#3'3i!#3'3i!#>6}!}K~+01C!}K&z!}K1vfrfn!}K9hO2SRsp!#>/$O2SRt!$,0$!#H`+!}N3c!sS&SRu!}N8J!}N6!'c_%!t1$!C,='!}N$K!}N&J!}NniO4SRvO!#@U+w!}Q&d!s8+x!}T'!sM/y!}W=!sy$z!}ZRi!#>$&{!}]:!s|$|!}`:!sC$}p!9QW'!}c:!sM$~!}f:iO4SS!}E$Y!}i:!sH$1p!/[I&Up!&Lu$C!sR<2!}o:!sC$!|q$Mp+06m!}rDiO5SS4!}u0EO3SS5!}x9EO3O3SS6p+06A!}{4j!}{4j!#>$-S7!}~q!#=xn!'bg9!#Em$!'bg'!#tO$!#GX%!'bg$:!7-_%!Lac%!#3YyE!#3Y%|!#3Y0xftfp!#3Y8jO2SS8p!#>0$O2!B;V'!#a]%!#3V2e!sP+!#3S5L!#3S4S8!u{%!t'%!CJ&%!#3S$M!#3S%L!#3SmkO4SS!%yW%g!#={'f!s5,Q8;Q!sG/!#3J;k!#={Sk!#={?k!#={;k!#<v$;!,k$$!#3>8k!#={;!sd%6[!#389!t'&!~I$!&JV&C!t0<D!t0>Op+06o!#3/Ck!#={1G!#={:G!#={&C!~~4l!~~4l!#={u!}7xF!}7&}!}71yfufq!}79kO2SS:p!#=t$O2SS;!B>B'!#H<%!}:3f!sS&SS<!}=8M!}=6:!}=%!t1$!C#C'!}=$N!}=&MQ23f9!}=3!}1%9Q1_QN!|k$=Q!+A-'9!+A-,S>!sT0!}_DlO4SS!%$J%!uA$!5]N%:g!s8+A!}e'!sM/B!}h=!sy$C!}kR!7$7$1SSD!}n:!s|$E!}q:!sC$Fp+07<p+078!}t:!sM$G!}w:!sC$Hp!%\}$B!sH<Ip+07!#IF$p!&Hh$C!sR<!95X9!sC%!}L$Pp+070!~'DlO5SSL!~-0HO3SSM!~19H!#>4$Np+06D!~44m!-?m&!~4+!s8%!+A[$9O2SSO!~>m!#>3n!']d9!#;S$aO5QR[p+0:!']X$:!79D%!LuF%!#3epH!#3e$!#a[%!#3h-{fwfs!#3h8mO2SSPp!#>'$O2!B0:%!#aT'!#3e2h!sP+!#3b5O!#3b5P!#3b$!t'%!$iS%!#3b$P!#3b%OQ23f;!#3b8;!#3b+Q!#3b+!JXe,SSR!sT0!#3bCnO4SSSO!#@m&!#3_%i!s5,Q8;Q!sG/!#3Y;!HpNS:!HpN?:!HpN;!t8$+07>p+07:!#3M9!HpT;!sd&6^!#3G9!t'&6p!&Fi,C!t0<D!t0>Rp+072!#3>Cn!#>C1J!#>C:J!#>C&F!#353of;!#351!s8%!#35$;O2SST!#35f!}UoI!}U,A!}U1|fxft!}U9nO2SS!uW$k!#>?$V!BK%'!#HU%!}X3i!sS+!}X6P!}X6!+fJ$!sY%!Bz:'!$9#$!}X&PQ23f<!}X9<!}X$!+YGj8!+YG2O4SSW!~X,<!~X/X!tT0!~XDoO4SS!'/N%kO2SSZ!~[&j!s8+[!~^'!sM/\!~a=!sy$]!~dRo!#?<&^!~g:!s|$_!~j:!sC$`p!-6u'!~m:!sM$a!~p:!sC$bp!%[K$B!sH<cp!9iB%!&F0'C!sR<d!~y:!sC$ep!&Ef%73!~|DoO5SSf!#3#/KO3SSg!#3&8K!#?<$hp+06G!#3,2;0!-O<&!#3,&!s8&!#3,$<O2SSi!#3,d!#?4m;!'YT9!~4%eO5QRup+0:!'YH$:!7IZ%!M26%!#4TgK!#4T+C!#4T0~fzfv!#4T7;0O2SS!|U$!N'G$rfn!#bZ-!#4Q2k!sP&SSk!#4T7R!#4T5j!#4T$!t-%!$i2%!#4T$S!#4T%RQ23f>!#4T8>!#4To:!#4T6l!#4T+>!#4T-m!tT0!#4TB;1O4SS!+fQ%m!#@-'l!s5,Q8;Q!sG/!#4K:;!HglS;1!#@->;!Hgl;!t8$!9Zr'!#4?8;!Hgr;!sd&6a!#498!t''9p!&E=,C!t0<D!t0>Up+075!#40B;1!#@-1M!#@-:M!#@-&I!#4#32f>!#4#1!s8%!#4#$>O2SS!#WU_!~GfL!~G,D!~G0p!BCQ%w!~J91O2SSpp!#@&$O2SSq!BSh'!#JT%!~M3l!sS+!~J6S!~J6!#xJ%!sY$!%5%&!~J%T!~J&SQ23f?!~J9?!~Jp!E+L%!~J1r!~J,?!~J/s!tT0!~JD2O4SStO!#Co+u!~M&m!s8+v!~P'!sM/w!~S=!sy$x!~VR!Hd9%SSy!~Y:!s|$z!~\:!sC${p+07Bp+07>!~_:!sM$|!~b:!sC$}p!%Zw$B!sH<~p+07:p!&D_,C!sR;T0!~k:!sC$1p!&D=%76!~nD2O5ST2!~q0NO3ST!~t:NO3O3ST4p+06J!~w43f?!~w2!s8%!~w%?O2ST5!~w]!#?pn!'VG9!zZ%!'VG'!#_y$!%1P%!'VG$:!7\Y%!MGn%!#4R^N!#4R+F!#4R3Bf}fy!#4R83O2ST6p!#@$$O2!$-I$!#df+!#4O2n!sP&ST7!#4R7U!#4R4T6!ui$!t-&!B||&Op+0:V!#4R%UQ23fA!#4R8A!#4Ro!E%`%!#4R/T8!#4R+A!#4R,T9!tT0!#4RC4O4ST:O!#Cm&!#4O%o!s5,Q8;Q!sG/!#4I;!H_GS;4!#?v?!H_G;!t8$+07Dp+07!HPS9;!H_M;!sd&6d!#479!t'&<p!&Co,C!t0<D!t0>Xp+078!#4-C4!#?v1P!#?v:P!#?v&L!#3}35fA!#3}1!s8%!#3}$AO2ST;!#3}V!~9]O!~9,G!~94Cf~fz!~994O2ST<p!#?o$O2ST=!$/:$!#K6+!~<3o!sS&ST>!~<8V!~<6!2/2$!t1%!%5B&!~<%W!~<&VQ23fB!~<9B!~<p!E#s%!~<1?!~<,B!~</@!tT0!~<D5O4ST!1^1$!vA%!6e~%;0!s8+C!~B'!sM/D!~E=!sy$E!~HR!BOt$1STF!~K:!s|$G!~N:!sC$Hp!9fl'!~Q:!sM$I!~T:!sC$Jp!%ZQ$B!sH<Kp!:Ad%!&C9'C!sR<L!~]:!sC$Mp!&Bo%79!~`D5O5STN!~c0QO3STO!~f9Q!#?h$!#Kj%!~i36fB!~i2!s8%!~i%BO2STQ!~iU!#?`n!'SI9;!#RQ%5QSk!~6$O:p+0;!MPh&P!#?TI!#483Q!#48+I!#483Ep+01Af|!#4;86O2STR!tT$O2O2!$/q$!#eu+!#481;!#@&&!#457X!#455R!#45$!t'%!C2o&Op+0:Y!#45%XQ23fD!#458D!#45o!D}:%!#450S!#45+D!#45-T!tT0!#45C7O4ST!%fC$;3!#?K&;2!s5,Q8;Q!sG/!#4+;!HVqS;7!#?K?7!#?K;7!#>F$Gp+07!HH39!sd%A!sd=6g!#3r9!t'&?p!&BL,C!t0<D!t0>[p+07;!#3iC7!#?K1S!#?K:S!#?K&O!#3`38fD!#3`1!s8%!#3`$DO2STV!#3`N!~$TR!~$,J!~$4F!#JR%!~$97O2STWp!#?G$O2STX!$0e$!#JU+!~'32!sS&STY!~-8Y!~-6!'xH$!t1%!C7H'!~-$!,9-%:YQ23fE!~-9E!~-p!EM7&!~-0Z!~-,E!~-/[!tT0!~-D8O4ST!$i\$!vA%!0Q8%;3!s8+^!~4'!sM/_!~7=!sy$`!~:R!,:\%STa!~=:!s|$b!~@:!sC$cp+07Hp+07!,:e9!sM%d!~F:!sC$ep!%Z-$B!sH<fp+07@p!&Aq,C!sR<g!~O:!sC$hp!&AO%7!,:tC;8O5STi!~U0TO3STj!~X9T!#?=$kp+06!,:}3;9fE!~[2!s8%!~[%EO2STl!~[M!#?5n!'PE9;5p!#fk%T>p+0;!'P9$;!MUm&T!#?5@!#4&3T!#4&+L!#4&3Hp!3>a&@!#4,89O2STmp!#?9$O2!$1#$!#e++!#4&24!sP+!#4#5[!#4#5!'n$$!t'&!C:e&Op+0:\!#4#%[Q23fG!#4#8G!#4#o!Dxu%!#4#0n!#4#+G!#4#-o!tT0!#4#C:O4STpO!#B{&!#3|%5!s5,Q8;Q!sG/!#3v;!HN]S;:!#?/?!HN];!t8$+07Jp+07!H@39;!HNc;!sd&6j!#3d9!t'&Bp!&A/,C!t0<D!t0>^p+07>!#3[C:!#?/1V!#?/:V!#?/&R!#3R3;fG!#3R1!s8%!#3R$GO2STq!#3RF!}rKU!}r,M!}r4I!#I}+!}r9:O2ST!#A{%2O2STs!$1G$!#J$+!}u35!sS+!}u6\!}u6r!}u%!,4U$!%5x%!}u%!,4U%:\Q23fH!}u9H!}up!EH<'!}u/t!}u,H!}u/u!tT0!}uD;O4ST!$_n$!#Bp$!$`=%;6!s8+!$`=&!sM0!$`=<!sy%!$`=Q;!,6'%ST!$`=9!s|%!$`=9!sC%}p!9T<&!,649!sM%!$`=9!sC$U0p!%Yf$B!sH<1p!:%j%!&@W'C!sR<!$`=9!sC%!}@$_p+07!,6CC;;O5SU!$`=0WO3SU!$`=9WO3O3SU6p+06!,6L3;<fH!~J2!s8%!~J%HO2SU7!~JE!#>nn!'MG9;9p!#Z%$!}{&3!s5%!}O&:!v7$!#>z%X!#>z7!#3}3W!#3}+O!#3}3Kp!N^R'!#3}8<O2SU8!tg$!~u$~fz!#d8-!#3z27!sP&SU9!#3}7^!#3}4U!$_E$!t-&!$lr%!#3}$_!#3}%^Q23fJ!#3}8J!#3}oF!Ee,'!#3}+U:!#3}+J!#3},U;!tT0!#3}C=O4SU<O!#Bh&!#3z%8!s5,Q8;Q!sG/!#3t;!HFXS;=!#>t?=!#>t;=!#=o$Mp+07!H8?9!sd%A!sd=6m!#3b9!t'&Ep!&?m,C!t0<D!t0>ap+07A!#3YC=!#>t1Y!#>t:Y!#>t&U!#3P3>fJ!#3P1!s8%!#3P$JO2SU=!#3P>!}dBX!}d,P!}d4Lp!#I\'!}d9=O2SU>p!#>m$O2SU?p!$05&!#I_+!}j38!sV+!}g6_!}g6!&a:$!sY%!%6\&!}g%!,06%:_Q23fK!}g9K!}gpG!#I_,!}g+@!}g,K!}g/A!tT0!}gD>O4SU!&V]$;:O2SU!&W+%!#7J$!s8$!&W+&!sM0!&W+<!sy%!&W+Q;!,1d%SU!&W+9!s|%!&W+9!sC%Ip+07Np+07!,1m9!sM%!&W+9!sC%!|A$!,1s9!sH%Lp+07Fp!&?@,C!sR<!&W+9!sC%Np!&>v%7!,1|C;>O5SU!&W+0ZO3SU!&W+9Z!#>f$Qp+06!,2,3;?fK!~<2!s8%!~<%KO2SUR!~<=!#>^n!'Jd9;=p+0;9O5QU!zD$!'JX$;!MeG&\!#>R-!#3c3Z!#3c+R!#3c3Np!NjT&!+xX8;?O2SU!tR$<!uq$!$/C&!#cG+!#3`2:!sS&SU!&Tg8a!#3c5!&Tg$!t1%!$mT&!#3c$b!#3c%aQ23fM!#3c8M!#3coI!E_t+!#3c+U!#3c+M!#3c-V!tT0!#3cC@O4SUWO!#BC&!#3`%;!s5,Q8;Q!sG/!#3Z;!H>9S;@!#>L?!H>9;!t8$+07Pp+07!H019;!H>?;!sd'0!#3H9!sE&Hp!&>Y,C!t0<D!si=6dp+07D!#3?C@!#>L1\!#>L:\!#>L&X!#363AfM!#361!s8%!#36$MO2SUX!#366!}V9[!}V,S!}V4Op!#H~'!}V9@O2SUYp!#>E$O2SUZp!$-c&!#I%+!}Y3;!sV&SU!%WS8b!}Y6!-+a$!t4%!%6u&!}Y%!,'6%:bQ23fN!}Y9N!}YpJ!#I%/!}Y&\!}Y,N!}Y/]!tT0!}YDAO4SU^O!#B8+_!}\&<!s8+`!}_'!sM/a!}b=!sy$b!}eR!,+d%SUc!}h:!s|$d!}k:!sC$ep!:%z'!}n:!sM$f!}q:!sC$gp!%Yq$B!sH<hp!:WP%!&>+'C!sR<i!}z:!sC$jp!&=b%7!,+|C;AO5SUk!~$0]O3SUl!~'9]!#>>$!to$!,,,3;BfN!~-2!s8%!~-%NO2SUn!~-5!#>6n!'Gl9;A!yu%5QU[p+0;!'Gl$;!Mo<&`!$_A&!#3U-]!#3U+U!#3U3Qp!1p&%1!+si8;BO2SUo!t:%!#>,%!$,}&!#bV+!#3U2=!sV+!#3R5d!#3R5!23R$!sY%!$mB&!#3R$e!#3R%dQ23fP!#3R8P!#3RoL!H@8,4!#3R&p!#3R+P!#3R-q!tT0!#3RCCO4SU!%Mp$;?!#>,'>!s5,Q8;Q!sG/!#3I;!H64S;C!#>,?!H64;!t8$!9ht&!H$:9;!H6:;!sd'3!#379!sE&!}f$!&=H&C!t0<D!si=6gp!:zv$!#3-AC!#>,1_!#>,:_!#>,&[!~}4DfP!~}2!s8%!~}%PO2SUs!~}/!}E0^!}E,V!}E4Rp!#HQ'!}E9CO2SUtp!#=~$O2SUup!$,E,!#HT+!}H3>!sY&SUv!}K8e!}K6t!}K%!+~9$!%7&%!}K%!+~9%:eQ23fQ!}K9Q!}KpM!#HT0!}K%w!}K,Q!}K/x!tT0!}KDDO4SUyO!#At+z!}N&?!s8+{!}Q'!sM/|!}T=!sy$}!}WR!,#g%SU~!}Z:DO4SV0!}]:!sC$1p+07Tp+07!,#p9!sM%2!}c:!sC$3p!%YZ$B!sH<!}i$Lp!&<v,C!sR<5!}l:!sC$6p!&<T%7!,$#C;DO5SV7!}r0`O3SV8!}u9`O3O3SV9p+06!,$03;EfQ!}x2!s8%!}x%QO2SV:!}v/!#=ol!'E-9;Ep!#@S$!}f&!z9$!,L@$;!'E:$;!Myo&!@G8$!#3V'`!#3V+X!#3V3Tp!O?8'!#3V8EO2SV;p!#>#$!#=u$!$+n,!#ah+!#3V2@!sY+!#3S5g!#3S4V;!uB%!sY$!$kB&!#3S$h!#3S%gQ23fS!#3S/5C!/Qs'p+01Y!uV4Up!#@R'!uV9FO2SV<!vd%2O2SV=p!#|U0!#@U+!uY3A!s\+!uY6h!uY6!$T6%!+qm$!%-q%!uY%!+qm%:hQ23f!/Qt,SV>!uW$!-f$';M!-f$$;Lp+0;KO2QNJp+01gO5!#5&+V!#6Xo!'0@,f:f6OFO4SV!$T`,V!#6X,V@!tT0!#6XCIO4SV!$T9%E!#@}'D!s5,Q8;Q!sG/!#6O;!GjdS;I!#@}?!Gjd;!t8$!:%Y'!#6C9!Gjj;!sd'!G]:9!sE'Qp!&$R,C!t0<D!si=6mp+07M!#64CI!#@}1e!#@}:e!#@}&a!#6'3JfV!#6'1!s8%!#6'$VO2SV!<,%%O2SVC!#6-p!3`U9;Jp!~<$!#6-&!yj$!N01$;H!#6-$!Keu%1iO:SV!L+0%i4B3HA1pB114Bi4C3ms!-^x$C!};/L!};&K!t7$O!2dz&V!#oX$1f!}C/U!}CpQ!#@w0!}C%E!}C,U!}C/F!tT0!}CDHO4SVG!|z%DO2SVH!}F&C!s8+I!}I'!sM/!/ic<!sy%!/icQ;!+qN&V!/ic9!s|%!/ic9!sC%Np+07Xp+07!+qN9!sM%!/ic9!sC%Pp!%Q^$B!sH<!}\$!sM$!#c8&C!sR<!/ic9!sC%Sp!#cS%7!+qNC;HO5SV!/ic/6dO3SV!/ic86!+qN$VV!#A%$!}p3IfU!}p2!s8%!}p%UO2SVW!#@u-=QV?QVCQVDf!Dgx%fX!{Fp!'P\-<f8!{F%X!{F,Y!{F/Y!{F,Y!{FFLO4SVZ!zw%H!#9c'G!s5,!{@$!sG-!{=<!G_KS;L!#9c?!G_K;!t8$+07\!{6$!{1:!G_Q;!sd'!GR29!sE'Tp!%|#,C!t0<D!si>0!{p$!zzDL!#9c1h!#9c:h!#9c&d!zq4MfY!zq2!s8%!zq%YO2SV[!zo/!yN%Z!yN/\!yN,Z!yNFMO4SV!,C2$;IO2SV!,CY%;H!s8+!,CY&!sM0!,CY<!sy%!,CYQ;!+W<%SV!,CY9!s|%!,CY9!sC%dp!:1$'!yc:!sM$!,CY9!sC%fp!%:w$B!sH<gp!:W,&!%x0&C!sR<!,CY9!sC%ip!%wf%7!+WTC;MO5SV!,CY/6iO3SV!,CY86i!#5n$l!#@i$!y{3NfZ!y{2!s8%!y{%ZO2SV!:iv'!#@YlW!#@Y9Np+0;J!#@Y'!z5$!+_s$;L!#@Y$!K|2%!N4w%!{Y%\!{Y/n!{Y,]!{YFPO4SV!'+]$;LO2SV!',+%!#A$$!s8$!',+&!sM0!',+<!sy%!',+Q;!+EQ%SV!',+9!s|%!',+9!sC%vp+07`p+07!+EZ9!sM%!',+9!sC%xp!%&Z$B!sH<yp!#?W&!%iU&C!sR<!',+9!sC%{p!#?5&!+EiC;PO5SV!',+0lO3SV!',+9l!{Y%~!#6_$!{Y3Qf]!{Y2!s8%!{Y%]O2SW0!#6T+!ya%^!yaFQO4SW!0`V$;MO2SW!#<g&L!s8+3!ya&!sM04!ya=!sy$5!yaR!+@'&W6!ya:!s|$7!ya:!sC$8p!:0u'!ya:!sM$9!ya:!sC$:p!$}j$B!sH<;p!#Pl&=p!#P8$C!sR<<!ya:!sC$!se$5p+07!+@'C;QO5SW>!ya0mO3SW?!ya9!+@'$W@!#6H$!ya3Rf^!ya2!s8%!ya%^O2SWA!#6:r[!#6:9Rp+0;N!#6:'!z3$!/X~$;P!#6:$!L0$%!N:p&!{?$`!{?FSO4SW!$<~%OO2SW!$=M&N!s8+!$=M&!sM0!$=M=!sy$!$=MR!/|'&W!$=M:!s|$!$=M:!sC$Ip!9~<&!+:f9!sM%!$=M:!sC$Kp!$y1$B!sH<Lp!:;^&!%`;&C!sR<!$=M:!sC$Np!<J5&!+:uC;SO5SW!$=M0oO3SW!$=M9!/|_$WQp+06!+:~3;Ufa!{?2!s8%!{?%aO2SWR!#5x&!s[+Vfb!s[2!s8%!s[%bO2SWS!{rq_!{r:Vp+0;R!{r+P!s5%!ts$T!{r%!L5V%!N;%%!u9+Xfd!u92Yfe!u9+eO2SWT!ul%!sG+Zff!sG+fO2SWU!uXoc!uX:Z!u]$!uX+T!s5%!u:%!uX%\!uX&!:ag$!t}+\fh!t}+iO2SWV!3RQ0!~t$k!~tF^O4SW!$<=%Z!#Ps'Y!s5,!~n$!sG-!~k<!F3ES;!F3E?;^!#Ps;^!#O'$np+07!E~a9!sd%A!sd>!E~d9!sE'fp!$m+,C!t0<D!si>Bp+07bf0!~OA^!#Pr07:!#Pr97:!#Pr%76O!0T\+9!0VG8;]O4SWXp+02>!0Ty&fj!x}F!s^$!%pN$;Y!x}+X!s5,!x}$!sG-!x}<]!x}T]!x}@]!x}<]!w5%!:0[$!x}:]!x}<!sd&!'MZ9!sE'ep!;h;'!x}:]!x}<!si&Ap+07aQWX!x~A]!x~29!x~;9!x~'5OJSWZ!t3$2Pfk!$`3'5!4~G$;ep+0;dp+0;cp+0;`fk!#4<9^p!~B$5O6!0c}0!3U&+!5X~aH^!4?Q,Z!5Dx7!0|cB7tQH]!3TjOp!0fV,!uN01O!4>d$IlO3SW!7Rf&L|!#uZ$!27v$f4O!3U+7!0et-f0p+0;\!#wJ+_O2SW!s6-^O2SW]p,2Bfp+0;0O!L`S$>!t@&!#vn&!sV+!1Lq$!#w0,W]O2SW!we$[!3Up'1!sH0!0H>$;\O!0qZ$!#lj+f!#lj%!xt%O!3Rf/p+023!#yz3op!Oo4&!'778;`O2SW_!tx&SW!+s`$1cp+01_p+01[p+01Wp+0!z>$!$Hp0!#z10[!ue-!#z12p!$kD$h!4~q&Wa!$I%&OOp+0;C!#yz$;BQ23fn!#|U,2!2`1$5!#5y%HQW^!3Us1;e!v3&!{|%!v352!v34np!5DQ%1f!v30W\!w=&O2SWbp!P,`&^p!P4N&Vp!$4u0p!$VH$!u~1Z!sk&SWc!v%;B!sW&W^O2!$5/&!v#%!'GF%;AQ23fm!v#3?O5!~%8!1/=D!46J,J?!|zOSWd!|t30QL|O3QW[!|Y;SWe!|V%^!y~,aO2SWfQ!z%%2!1+P'!|D%W\QW`!{q/W!|k$!|z$g!{j2h!x]&gp+0;f!x]55!x]3!OvY%p+01iQ1kQWap+0!$,u$!s0$]p+01Yp!$'70p!$Dc$!xH1]p!~o'h!xH;E!yd+!~&&!>n0$!$'S+!xU%!'5N%;DQ23fp!xU3B!{V+1QW_!{V3g!uw&!vA$e!uw54!uw4!th$lp+01!'8R,W_!tf%dp!P;R'p!PB:'p!$0h'p!&?u$!v#1\!wd&!u|;D!u|3_!u|'!$1+%!u|%!'Bq%;CQ23fo!u|3AO5p+0;kp+0;jp+0;!sR$hp!xj+!#;@9cp!wl$!sc$efpp+0;aQWh!&XA2p!OiY'p!y5+p!y/Jp!$0p1p!$5:&D!x,$p+0;!s'$Ap!$3T&?f4fGp!$W3&:f0!1$J>!229T!0|TV!4y>%s!2c`A4!4^pL!43`$!7yK%s!4q=-!#3xL34SWi!v%,!0|b$1f0!19p%!2v$$2C!19d$O!19L934SWjf0!0{P$;a!4QT$!y1'ap+02L!#40&i4D!5U/$33pB214Di4E!s7&2!s7$E!s=%Q!#?T/!4P8<F0O3Q!4v^+I|!1,',!4[zk!1'~&!4NMJ!4[B,!t0F7s!3qR+HZO3!t;2O!4[4v1O2f3O3QJ8!s<,2Q2C!4u^$O2f5O3!1&<K!4[+-;c!474-;`p!#:50bO2SWkp!%M#+!5lT&+02Tfpf!$=p$!Nes$Rp+0:lOe!y#$!29N$D!s2/i4F5Hinv1!s;$!2af$!1N8$!1NP%!{-%!M%f6p!0U4+W!sLHT!sL'!1Ov%!sL4i4G3ST!$2^$G!sy+!sS<H3FR!sS%H!t$C!sL$Bp+01af0p+01\O7!s@%!tbEI3k!/ov$4I!tb7!8V'$!sS'J3v!/p<$4J!sSEK3v!/pZ$4K!sSEL3v!/px$4L!sSEM3v!/q>$4M!sSEN3v!/q\$4N!sSEO2k!uV%O!sREP2k!uU%P!sRCpB013X!sxEQ3t6!xa%Q!sSER3t5!sS%R!sSES3t4!sS%S!sSET3t!2qh$4T!sSEU4x10!sT%U!sTEV3a7!sS%V!sSEW3a!v,&W!sSEX3a!v,&!w/FY3a!v,&Y!sSEZ3a!v,&Z!sSE[3a2!sS%[!sSE\3a1!sS%\!sSE]3a!w-&]!sSE^3t!tU&^!sSE_3t!tU&_!sSE`3t!tU&`!sSEa4xr!/yL%a!sTA4Bi4b3HMs!s3$b!sS'1!#6p=4C!sy?213Ai4c4HA!Q9b$4ci4d2c!t[%dOC!sH$!Q;<>hQM=p+!18~/!M4GGmQ1QO1QM<Q!19tAei4e3Ee!uu%e!1KG&M>O1Q!12mGM<!sw/Up!0<A&S!#KE-!3h&E!3gjP!3vI:!3gEZ2g075>SWl!$>1$l!3sO~1HQK7p!1?J$!3kN-Hp!4+D&hp+08fQ!1'+'MB!1$d,MYQ!0~='!t~~!0h5+!0gd9N:QN;Q!0fo$N=QN>QN?Q!0eC/NAQ!0dg&!0dM4NDQ!0cq0!1@z7TO4QNFQNGQ!0c<3SWm!sH%H!0y#/6`!0y#~!0y#+!yp%QMKQMLQMMQ!13R/MOQ!12v$ZQMRQ!11n%QMTQMUQ!10r%!0uO2BfOp!4yR%9W!0pM%L!0p9&Q!16o$MQMIp+05BQ!13Z$>p!0]D&!H0j99RO4SWnp!0t{~!0t{2!yL$Sp!&t]&F!0ww$kp+06Hf_p+08df>f6f=p+02lf<f;f2p!#VU%6Gp$1!#@W$!0u/>V!0Bx%!#3t$O2!{n~p!1<<+!1;w9MGQMHQ!1:|$!x|B!w~'!18Z-!y6,!x6%Wn!y>1O!1721Hf0O5Q!0t,,WQN1!uw~p!{R,!0wT9N3QN4Q!0w'l!{/8SO4!0wB@!#Ke$!0n}0!#5u~!#5u1!#4;%f0OI!zh/XQN7Q!0n^?!tr~!0pq,!16:8MaQMbQ!15E$MdQMeQMfQ!13q/MhQ!13=&!12{4MkQ!12G0!x$8UO4QMmQMnQ!11j3p!0rJ%!vQ0YQNI!0ioOp!s1,!1UV8Ld!|I%4QM^O!1fh%VQ!0id1!wN~!#@H,!#po+!0Xo&R!0VlUWO4SW!$Ey$!0j0%p!0a^&!/K?+!sG/!#}W:9W!#}WR!Hs[$!#}W:9W!#}W:!t8$!/sJ,@!sd<A!sd>!+}^9!sE'_p!6'&'!#}W8!t0%D!si>;p+05!Gqg9!sd%!#}n=9W!#}n053!#}n95!2k-$+04o!{t1W!{t3[!#;1%Zp!0D^$!0hw/!zr~!0qX+!0pp9NQQNRQ!0o{$NTQNUQNVQ!0nO/NXQ!0ms&!0mY4N[Q!0l}0!w78XO4QN]QN^Q!0lH91!vL1\QN`Q!0c~F!#3:Dkp!0xy%Nb!#3:&ZQ!0cK'!w@~!1J6,!#34,!1L@%U!#34UZO4SW!%|?$!0co%p!#Ar&V!#34+!sG-!#34;Z!#34SZ!#34?Z!#34;!$-h$!/cQ'@!sd<A!sd>!+pm9!sE'bp+05Fp!1Tl$C!t0<D!si>>p+05!Ga+9!sd%!#34>Z!#3416!#34:6!#34%52!{f1Zf3!{f1_!#34%^p!2Zq%!0c/~!0c/j!s/k!+%%x!/py&Q!#Wg/fPfOfN!$/`7:!%%H$:!%qJ$!R/O-!R,T/Q1y!,c[$!KPu%!+$C&9!%g\%g078IO2SW!3}N&!'RCk=O4SW!'hw%!%pZ'!/rP$!%pZ+!sG/!~n;:!%pZS:!%pZ?:!%pZ;:!%nj%Mp!,/^$@!sd<A!sd=5!%pZ9!t''Ep!0y_,C!t0<D!t0>ap+06!K&,9!sd%!~n>:!%pq15!%pq:5!%pq&5!%pq3:>!'RZ3>!+?y~!+?y1!s-$!+ot,i4f3x!#fT%!GZG%45O2i4g2x9!s4$gO2i4h2!6X9$4hO2i4i2!8s3$4iO2i4j2!8sO$4jO2i4k2!8sk$4kO2i4l2!8t/$4lO2i4m2!8tK$4!IxP%!/dCd!s-&!0RS,!s-$A!#?Bbq!#8m&2Cp!0xu&XO2!#?N&^Q!0a?~!0a?f!s/k!#7YxY!#7YAN~!#7=UaQ!#70$!/sMRO1QO2Q!/rX$O4QO5QO6Q!/q+/O8Q!/pP&O:p!/p61O;Q!/oZ0!#3a7?O4QO=QO>Q!/n}-!/nR~!/nR=!~G-!s-$!H'%%4!HGl%4!HdK%4!I%f%4!IG4%4!Idy%!}u~2!zrg!s/~!s/a!|[y!/nt9!#A6=!6Z_$:<!#A6Yb!|w&a!#A%m@O4SW!/%m%!%s7'!/p>$!%s7+!sG/!#A%;!%s7S:!%s7?:!%s7;:!%qG%Pp!,1#$@!sd<A!sd>!%s79!sE'Hp!Cun'!#A%9!%s7;!si&5dp+06!J|T9!sd%!#A%>!%sN15!%sN:5!%sN&5!%sN3:A!#A%3A!#A%~!#A%A!s-$!#5Y~!#5Y_!#@Ha!$G?79`p+09\O5p+09^!#@d'Z!s<%!#@d'bQ!0^H~!0^H]!s/k!#6~x\!#6~%T!#6~9OE!#6bUd!#6b%!/p{ROGQOHQ!/p-$OJQOKQOLQ!/nZ/ON!&,H$62Q!/md4OQQ!/m00!#3;7BO4QOSQOTQ!/lS-!/l$~!/l$=!~$~!~$[!zjg!s/~!s/X!|Jy!/lJ;!#@J;!5}Q$:?!#@JYe!|f&d!#@JmCO4SW!'IR%!%uT'!/ml$!%uT+!sG/!#@J;!%uTS:!%uT?:!%uT;:!%sd%Sp!,23$@!sd<A!sd>!%uT9!sE'Kp!/#`%5!%uT9:!%uT;!si&5gp+06!Jvz9!sd%!#@J>!%uk15!%uk:5!%uk&5!%uk3:D!#@J3D!#@J~!#@J~!#@J{!#@Bwdp+09`!#@B$b!#@B'^!s<%!#@B'fQ!0[T~!0[TT!s/k!#6mx_!#6m%W!#6m0S!#@9'[!#6QUg!#6Q%!/nNRO^QO_Q!/mY$OaQObQOcQ!/l,/OeQ!/kQ&!/k74OhQ!/j[0!#3&7EO4QOjQOkQ!/i~-!/iS~!/iS=!}o~!}oS!zbg!s/~!s/O!|9y!/iu=!#@$9!-#s%B!#@$Yh!|U&g!#@$mFO4SW!17Y%B!#@$'A!s5,Q8;Q!sG/!#@$;!J~wS:!J~w?:!J~w;!t8$!-}~&!Jq99:!J~};!sd'6!#@$9!sE&Np!-~?%5n!#@$9!K#1;!si&5jp!C>W$n!sd<!#@$>F!#@$1b!#@$:b!#@$&^!#@$3G!#@$3G!#@$~!#@$~!#@$s!#?xwhp+09d!#?x$f!#?x'b!s<%!#?x'jQ!0X0~!0X0K!s/k!#6\xb!#6\%Z!#6\0!+c$%kQOq!#6@Uj!#6@%!/k|ROtQOuQ!/k/$OwQOxQOyQ!/i[/O{Q!/i#&!/he4O~Q!/h10!~q8HO4QP1QP2Q!/gT-!/g%~!/g%=!}^~!}^K!zZg!s/~!s/F!|$y!/gKT!,AZ%E!#?^Yk!|D&j!#?^mIO4SW!+kR%!&57'!/hm$!&57+!sG/!#?^;!&57S:!&57?:!&57;:!&3G%Yp!,4x$@!sd<A!sd>!&579!sE'Qp!-|g&!&579:!&57;!si&5mp+06!JkZ9!sd%!#?^>!&5N15!&5N:5!&5N&5!&5N3:J!#?^3J!#?^~!#?^~!#?^k!#?Vwlp+09h!#?V$j!#?V'f!s<%!#?V'nQ!0Ta~!0TaB!s/k!#6Kx!$tK%f]!#6K0!+dc%kQP8!#6/Um!#6/%!/iURP:QP;Q!/h`$P=QP>QP?Q!/g4/PAQ!/fX&!/f>4PDQ!/eb0!~`8KO4QPFQPGQ!/e,-!/dZ~!/dZ=!}M~!}MC!zRg!s/~!s/=!{oy!/e0T!2W>$:HO2O2fN!|3Tn!|3&m!#?<mLO4SW!1YP%!&:h'!/fR$!&:h+!sG/!#?<;!&:hS:!&:h?:!&:h;!t8$!-{,&!&:h9:!&:h;!sd'!&:h9!sE'Tp!DKk'!#?<9!&:h;!si'0p+06!Jf'9!sd%!#?<>!&;#15!&;#:5!&;#&5!&;#3:M!#?<3M!#?<~!#?<~!#?<c!#?4v:0p+09l!#?4$n!#?4'j!s<%!#?4&:2Q!0Q7~!0Q79!s/k!#6:xh!#6:%`!#6:0!+eO%kQPNfP!#5vR:0!#5v%!/g7RPPQPQQ!/fB$PSQPTQPUQ!/dn/PWQ!/d:&!/cx4PZQ!/cD0!~O8NO4QP\QP]Q!/bg-!/b<~!/b<=!}<~!}<;!zJg!s/~!s/4!{^y!/b^T!&3h$:KO2!+G6%!{zQ1!{z%:0!#>rmOO4SW!,|T%!4b4'!/d$$K!#>r+!sG-!#>r;!JmMS!GH4$!#>r;!JmM;!t8$!-yg&!5|s9:!JmS;!sd'!5yz9!sE'Wp!-z$&!J`K9:!Jm_;!si'3p+06!5z]9!sd%!#>r>O!#>r1k!#>r:k!#>r&g!#>r3P!#>r3P!#>r~!#>r~!#>r[!#>jw4p+0:0O5p+0:2!#>j'n!s<%!#>j'6Q!0Mh~!0Mh0!s/k!#6%xk!#6%%c!#6%0!+d8%kQPd!-3m%!#5eN3!#5e%!/dbRPgQPhQ!/cm$PjQPkQPlQ!/bA/PnQ!/ae&!/aK4PqQ!/`o0!~>8QO4QPsQPtQ!/`:-!/_g~!/_g=!}'~!}'3!zBg!s/~!s/'!{My!/`=T!->m%NO2!+F;'!{iO4!{i&3!#>PmRO4SW!'3v$:N!#>P'M!s5,Q8;Q!sG/!#>P;!JgKS:!JgK?:!JgK;!t8$!-x:&!3\v9:!JgQ;!sd'!3\p9!sE'Zp!-xS&!3\m9:!Jg];!si'6p+06!%Pw9:!JgcB:R!#>P1n!#>P:n!#>P&j!#>P3S!#>P3S!#>P~!#>P~!#>PS!#>Hw8p+0:4!#>H$6O4QNq!#><&:Q!0JD~!s/p!#5dxn!#5d%f!#5d0!+b^%kQPz!-p2'!#5HL6!#5H%!/b8RP}QP~Q!/aC$Q1QQ2QQ3Q!/_o/Q5Q!/_;&!/^y4Q8Q!/^E0!}y8TO4QQ:QQ;Q!/]h-!/]=~!/]==!|f~!|f'!z:g!s/}!{<y!/]kTT!#=z$QO2!/]h,!{XM7!{X&6!#=zmUO4SW!2:Q%Q!#=z'P!s5,Q8;Q!sG/!#=z;!JaTS!G_C$!#=z;!JaT;!t8$!A}Z'!#=z9!JaZ;!sd'!3f:9!sE']p!-v{&!3f79:!Jaf;!si'9p+06!%Zh9:!JalB:U!'%A11!'%A:1!#=z&m!#=z3V!#=z3V!#=z~!#=z~!#=zK!#=rw<p!2iM$p+0::O4QNy!#=r&>Q!0Fiz!s/k!#5Sxq!#5S%!%z&0!+a2&kQQA!-nn,!#57J9!#57%!/_iRQCQQDQ!/^t$QFQQGQQHQ!/]H/QJQ!/\l&!/\R4QMQ!/[v0!}h8WO4QQOQQPQ!/[A-!/Zn~!/Zn=!|U~!z2g!s/t!{'y!/[8T!1b'%TO2!/[5/!{GK:!{G&9!#=XmXO4SW{O!#?G&!#=X%S!s5,Q8;Q!sG/!#=X;!J[`S:X!#=X?X!#=X;X!#;h$hp!,2X$@!sd<A!sd>!3S-9!sE'`p!D~l'!#=X9X!#=X;!si&<p+06!%d~9!sd%!#=X>X!#=X14!#=X:4!#=X%60!#=X3Y!#=X3Y!#=X~!#=X~!#=XC!#=Pw@p!2V5$p+!2H>$2Cp!2>Y&<!#kf+BQ!0CKq!s/k!#5Nxt!#5N%l!#5N0!+_d%kQQW!/8B/!#52H<!#52%!/]?RQYQQZQ!/\J$Q\QQ]QQ^Q!/Zv/Q`Q!/ZB&!/Z$4QcQ!/YL0!}c8ZO4QQeQQfQ!/Xo-!/XD~!/XD=!|Pv!z&g!s/k!zry!/XrT!-hZ%WO2!/Xo1!{6I=!{6&<!#=Bm[O4SW!0?9%!3WA'!/Z<$!3WA+!sG/!#=B;!3WAS:!3WA?:!3WA;!t8$!-tD&!3WA9:!3WA;!sd'!3WA9!sE'cp!-t]&!3WA9:!3WA;!si'?p+06!JHM9!sd%!#=B>!3WX167!#=B:!3WX&63!#=B3\!#=B3\!#=B~!#=B~!#=B;!#=:wDp!%Qt$p!%F/&X!#=-&FQ!0?|h!s/k!#51xw!#51%o!#510!+]{%kQQm!/6?0!#4mG?!#4m%!/ZjRQpQQqQ!/Yu$QsQQtQQuQ!/XI/QwQ!/Wm&!/WS4QzQ!/Vw0!}F8]O4QQ|QQ}Q!/VB-!/Uo~!/Uo6!s-&!|3n!yzg!s/b!zay!/VET!-S8%ZO2!/VB3!z}G@!z}&?!#<lm^O4SW}O!#>[&!#<l%Y!s5,Q8;Q!sG/!#<l;!'AqS:!'Aq?:!'Aq;!t8$!-rl&!'Aq9:!'Aq;!sd'!'Aq9!sE'fp!-s,&!'Aq9:!'Aq;!si'Bp+06!JAf9!sd%!#<l>!'B116!'B1:6!'B1&66!#<l3_!#<l3_!#<l~!#<l~!#<l3!#<dw!$xw$!#<d$FO4QOr!#<d&JQ!0<L_!s/k!#4xxz!#4x%r!#4x0!+\C%kQR4!/5+0!#4\GB!#4\%!/X@RR7QR8Q!/WK$R:QR;QR<Q!/Uw/R>Q!/UC&!/U%4RAQ!/TM0!}58`O4QRCQRDQ!/Sp-!/SE~!/SE-!s-&!{zn!yrg!s/Y!zPy!/SgT!18%%]O2!/Sd4!zlFC!zl&B!#<JmaO4SW~O!#>9&!#<J%\!s5,Q8;Q!sG/!#<J;!JG=S:!JG=?:!JG=;!t8$!A{m'!#<J9!JGC;!sd&6!J:m9!sE'ip!&;q,C!t0<D!si>!}k$!J:|9:!JGUB:a!#<J1=!#<J:=!#<J&9!#<J3b!#<J3b!#<J~!#<J~!#<J'!#<BwLp!2$#$p+!1rh$!#h<$F!s<%!#h<'!TfY,!#4a~!s/:!#4sx}!#4s%u!#4s0!+Zi%kQRI!/3;0fI!#4WEE!#4W%!/V8RRKQRLQ!/UC$RNQ!/TK$!/T1/RQQ!/SU&!/S;4RTQ!/R_0!}08cO4QRVQRWQ!/R&-!/QW~!{uy!yjg!s/P!z?y!/R,T!1A:%`O2!/R&4!2U>+!z[<F!z[&E!#<4mdO4SX!33k%`!#<4'_!s5,Q8;Q!sG/!#<4;!J@7S:d!#<4?!J@7;!t8$!+E8,@!sd<A!sd=6T!#<49!sE&lp!&6|,C!t0<D!si>Hp+06h!~&:!J@OB:d!#<41@!#<4:@!#<4&<!#<43e!#<43e!#<4~!#<4~l!#<+wPp!%-`$p!${_&a!#;x&!Tx8,!#4M~!s/1!#4Vwp!,]p$fQ1gfx!#4Y0!+`R%kQR^!'Wl0!+K7%!#4=@H!#4=%!/T$RR`QRaQ!/S3$RcQRdQReQ!/Q_/RgQ!/Q'&!/Pi4RjQ!/P50!|n8fO4QRlQRmQ!/OX-!/O,z!s-&!{[n!yeg!z1~!z1E!/O[Tf!#;d$cO2!/OX4!2Na+!zM<I!zM&H!#;dTL!#=4&!#;E%b!s5,Q8;QL!#;E%c!#;E>g!#;ESg!#;E%L2!#;-9g!#;-$7p!+~K$@!sJ:!#;-9!sd%6W!#;-9!sE&op!&1`,C!t0<D!si>Kp+06!5ZD9!sd%!#;->g!#;-1C!#;-:C!#;-&?!#;-3h!#;-3h!#;-~!#;-w!#:~wTp!1e}$p!$kj%P{!#:~&!U0u,!#3j~!#3j~01D!#3j%{!#3j0wfsfoQ1kQRt!/-'0!0oe'!#3N>K!#3N%!/PuRRwQRxQ!/P$$RzQR{QR|Q!/NT/R~Q!/Mx&!/M^4S2Q!/M&0!|]8iO4QS4QS5Q!/LM-!/Kzr!s6&!{Jn!y]g!yx~!yx<!/LATi!#:d$fO2!/L>4!2GN+!z<<L!z<&K!#OJmjO4SX!+PW$:f!#;''e!s5,Q8;Q!sG/!#;';j!#;'Sj!#OJ?j!#OJ;j!#;B$:p+076!#;B9j!#;B;!sd%6Z!#;B9!t'&2p!&+z,C!t0<D!t0>Np!7de$n!sd<!#;B>j!#;B1F!#;B:F!#;B&B!#;B3k!#;B3k!#;B~!#;Bo!#;:wXp!1T9$p+!1Gr$!#d@$R!s<%!#d@'!UAz,!#4C~!#4Cw!8GY%f~!#4C0zfvfrQ1kQS;!/&=0!,--,!#4#<N!#4#%M!#4#QS@QSAQ!/M1$SCQSDQSEQ!/K]/SGQ!/K%&!/Jg4SJQ!/J30!|X8lO4QSLQSMQ!/IV<!{m3m!{m~!{mk!y}g!z7~!z73!/IwWl!#;W$iO2!/It4!2A\+!zV<O!zV&N!#;WmmO4SX!0dp%i!#;W'h!s5,Q8;Q!sG/!#;W;m!#;WSm!#;W?m!#;W;m!#:R$!+d/&@!sd<A!sd=6]!#;W9!t'&5p!&$s,C!t0<D!t0>Qp+07!6#b9!sd%!#;W>m!#;W1I!#;W:I!#;W&E!~h4n!~h4n!~h~!~hi!#;Ow\p!$fQ$p!$\<&j!#;C&!UR|,!#4%~!#4%nJ!#4%+B!#4%0}fyfuQ1kQSV!-}\0!12}0!#3e9Q!#3e%P!#;=RZQS[Q!/I2$S]QS^QS_Q!/G^/SaQ!/G&&!/Fh4SdQ!/F40!|>8oO4QSfQSgQ!/EW<!{S2!s8&!{S~!{S^!yxg!z%~!z%&!/ExV:!,d|$:lO2!/Eu4!1/3-!zE:R!zE&Q!#;+l;0O4SX3O!#<s&!#;+%k!s5,Q8;Q!sG/!#;+:;0!#;+R;0!#;+>;0!#;+:!t8$!-^$%7<!#;+8!sd%A!sd=6`!#;+8!t''8p!%|c,C!t0<D!t0>Tp+074!}l9!sd%!#;+=;0!#;+1L!#;+:L!#;+&H!~W41!~W41!~W~!~Wa!#:|w`p!1=X$p!$Nm%R5!#:|&!Uc_0!#3s~!#3seM!#3s+E!#3s/p!+O-&Q1kQSq!-y/0!1-]0!#3Z9T!#3Z%S!#:yRuQSvQ!/D3$SxQSyQSzQ!/B_/S|Q!/B'&!/Ai4T0Q!/A50!|382O4QT2QT3Q!/@X<!{H33!{H~!{H[!ys~!yse!/@mZ2!#:k$!w/$!/@j2!1&q-y!25f$!z73U!z7&T!#:km3O4SX!:07$:o!#:k'n!s5,Q8;Q!sG/!#:k;3!#:kS3!#:k?3!#:k;3!#9f$Cp+07!Pw49!sd%A!sd=6c!#:k9!t'&;p!%x\,C!t0<D!t0>Wp+077!}^:3!#:kB3!#:k1O!#:k:O!#:k&K!~I44!~I44!~I~!~IY!#:cwdp!1,Y$p+!0z9$!#c2$^!s<%!#c2'!Ut20!#3q~!#3q\P!#3q+H!#3q3!,o@&Q1kQT=!-ti0!1&F0y!24[$!#3X2W!#3X%V!#3XQTBQTCQ!/?4$TEQTFQTGQ!/=`/TIQ!/=+&!/<j4TLQ!/<60!|185O4QTNQTOQ!/;Y<!{F36!{F~!{FS!ye~!ye\!/;z]5O!w:$!vq$!/;w2!0~|-y!20-$!z%3X!z%&W!#:[m6O4SX5O!#<J&!#:[$;!s5-Q8;Q!sG/!#:[;!5S-S;!5S-?;!5S-;!t8$!-Uj%7!5S-9;!5S-;!sd&6!5S-9!t''>p!%tg,C!t0<D!t0>Zp+07:!}P:6!#:[B!5SE16!5SE:6!5SE&6!5SE3;!5SE3!s8&!~;~!~;L!#:Swhp!$J}$p!$A]&!%rU'!V+50!#3W~!#3WSS!#3W+K!#3W3!-pU$f~Q1kQTX!-p60!0~n0y!,}L%!#3;1Z!#3;%!5NTRT]QT^Q!/:5$T`QTaQTbQ!/8a/TdQ!/8,&!/7k4TgQ!/770!{l88O4QTiQTjQ!/6Z<!{%39!{%~!{%K!yT~!yTS!/6{`8!#:0$!5GR${!#A5:Q1y!-j2%!ys2[!ys&!5Gwm;9O4SX!1PD$;!5Gw'!/8E$!5Gw+!sG/!#:0;!5GwS;!5Gw?;!5Gw;!t8$!,@q,@!sd<A!sd=6!5Gw9!t''Ap!%pu,C!t0<D!t0>]p+07!P\m9!sd%!#:0>!5H616!5H6:6!5H6&6!5H63;!5H63;!5H6~!5H6Gf!#:$wlp!0qO$p!$6'%S<!#:$&!V;q0!#3I~!#3IJV!#3I+N!#3I3!,<a$p!#u3$kQTs!-kd0!0zZ0y!--,'!#3,/]!#3,%!5E#RTwQTxQ!/59$TzQT{QT|Q!/3e/T~Q!/31&!/2o4U2Q!/2;0!{^8;O4QU4QU5Q!/1^<!zs3!5A+~!5A+B!yF~!yFJ!/1s`!-CA%!5=}$~!#@`:Q1y!-?-'!yb0^!yb&!5>Jm;<O4SX!;_3$;!5>J'!/3=$!5>J+!sG/!#9i;!5>JS;!5>J?;!5>J;!t8$!-MN&!5>J9;!5>J;!sd&6!5>J9!t''Dp!%m-,C!t0<D!t0>`p+07!PO]9!sd%!#9i>!5>a16!5>a:6!5>a&6!5>a3;!5>a3;!5>a~!5>a@!#9av;0p!0b0$p!0Vg%!#`8$j!s<%!#`8&;!Hcd%!/mBK!#3D{Y!#3D+Q!#3D3!,Ct,Q1kQ!/31$A!/Js2!0vC+y!-8N,!#3',`!#3'%!5;aRUCQUDQ!/0:$UFQUGQUHQ!/-f/UJQ!/-2&!/,p4UMQ!/,<0!{\8>O4QUOQUPQ!/+_<!zq3!57f~!57f:!y8~!y8A!/,$`!/8W%!AWE$!/+}4!0r]-y!-GF,!yT-!+@`%:!55/m;?O4SX8O!#;H&!#9Y%:!s5,Q8;Q!sG/!#9Y;?!#9YS?!#9Y??!#9Y;?!#8T$Op+07!54r9!sd%A!sd=6!54l9!t''Gp!%iE,C!t0<D!t0>cp+07!+D/9!sd%!#9Y>?!#9Y1[!#9Y:[!#9Y&!54q3;!54q3;@!}f~!}f9!#9Qw4p!,eH%!$%M&7!#9E&!HdN%!/gRB!#3&{\!#3&+T!#3&3Pp!,Y?,kQ!/-2$!-bb2!0qa0y!3#w,!~i-c!~i&!51bRU_QU`Q!/';$UbQUcQUdQ!/%g/UfQ!/%3&!/$q4UiQ!/$=0!{B8AO4QUkQUlQ!/#`<!zW3!5,g~!5,g2!y&~!y&8!/$%`!-j=%>!#9-&!/#~4!0mO-y!-Q1/!yF+!+96%:!5'3m;BO4SX!15q$;!<+:'!/%K$!<+:+!sG/!#91;!<+:S;B!#91?B!#91;!<&a$7Rp!,~j$@!sd<A!sd>!5&p9!sE'Jp!%eb,C!t0<D!si=6fp+07!+<]9;!<+QB;!<+Q16!<+Q:6!<+Q&6!5&u3;!5&u3;C!}X~!}X1!#9%w8p!0HF$p!#u;%TY!#9%&!He}%!/aY9!~t|_!~t,W!~t4Sp!,va'Q1kQ!/%6$!#q&&!#WB6Q1y!-oJ1!~X&f!~X&!5#fRUzQU{Q!-~<$U}QU~QV0Q!-|h/V2Q!-|4&!-{r4V5Q!-{>0!{18DO4QV7QV8Q!-za<!zF3!4{k~!4{k&!xq~!xq/!-zs`!5<I$;A!#8g&!#pc,!#?46Q1y!3@,/!1kU'!+1g%:!4y7m;EO4SX!0V@%A!#8j'@!s5,Q8;Q!sG/!#8j;E!#8jSE!#8j?E!#8j;E!#7e$Up+07!4xz9!sd%A!sd>!4xt9!sE'Mp!%b&,C!t0<D!si=6ip+07!+569!sd%!#8j>E!#8j1a!#8j:a!#8j&!4xy3;!4xy3;F!}J~!}J%!#8bw<p!061$p!0&K%!,zr$6!s<%!#]8'!Hh8%!/[u0!~r|b!~r,Z!~r4!-,M,Q1kQ!/'m$!#op,!#VQ6Q1y!3YD/!1jS'i!~V&!4u|m;GO4SX;!~5%!4u|'!,{I$!4u|+!sG/!~V<!4u|S;!4u|?;!4u|;!t8$!As;&!4u|9;!4u|;!sd'!4u|9!sE'Op!27@,C!t0<D!si=6kp+07K!~V:G!~VC!4v;16!4v;:6!4v;&6!4v;3;!4v;3;!4v;~!|u~+01c!|u,[!|u4!-:D,!#<i8!2J;$;D!#<i&!#sc,!#B}6Q1y!3<c0!1j>&!+-a%:!+-aRVHQVIQ!/$B$VKQVLQVMQ!-~n/VOQ!-~:&!-}x4VRQ!-}D0!yj8HO4QVTQVUQ!-|g<!y#3I!y#|!#8Ow@p!#r'$p!#iu&T!#8C&!Hk1%!/V&&!zCy!/=K,]!zC4!-36,!zC9I!zC%F!zC'!-3X8!0]S0y!%@d/!1e1'l!zF&!4lMm;JO4SX!0'#%!4lM'!-53$!4lM+!sG/!#8Y;!4lMS;!4lM?;J!#8Y;!4j]$7Zp+07!4lM9!sd%A!sd>!4lM9!sE'Rp!21U,C!t0<D!si=6np+07N!}m:J!#8YB!4ld16!4ld:6!4ld&6!4ld3;!4ld3;!4ldv!}'xf!}',^!}'4!-Hk,!}'9!-zP%G!}''!#rU,p!#B`8Q1y!%%O0!1dw&!+#_%:lQ!1dw6!1dg$!1dUQ;KO4SX=O!#:C&!}'&F!s5,!}'$!sG-!}'<K!}'TK!}'@K!}'<K!{~%[p+07!4iy9!sd%A!sd>!4is9!sE'Sp!%_|,C!t0<D!si=!Dl&$!+'-9!sd%!}'?K!}'2g!}';g!}''!4ix3;L!1d?2!s8&!1d5~!1d50!#<UYDp!/y8$p!#cD%Uv!#<U&!Htn%!/T\&!~Gph!~G,`!~G4!-Ki,!~G9!-Co%I!~G'!#qr,p!#Y^;Q1y!3N42!~J%o!~J&nQ!1c_6!1cO$!1c=6V^QV_Q!/6C$VaQVbQVcQ!/4o/VeQ!/4;&!/3y4VhQ!/3E0!z{8MO4QVjQVkQ!/2h<!1_B1!s8&!1_8~!1_8Xi!xc,a!xc4!-NF,!xc9!4`@$;J!xc'!-Nh=!0Ua-y!%[t1!1^j$;!'xc%:oQ!1^j6!1]Z$!1]HQ;NO4SX>O!#:&&!#8/%I!s5,Q8;Q!sG/!#8/;!;/vS;!;/v?;!;/v;!t8$+07^p+07!4`_9;!;/v;!sd'!4`Y9!sE'Vp!%\i,C!t0<D!si>2p+07!'|29!sd%!#8/>!;/s16!;/s:6!;/s&6!4`^3;O!1]23!s8%!1]$~!1]$$!#8#Y!z;$!&U5$;F!#_#'B!s<%!#_#'!H{v%1h!#83-!~Eak!~E,c!~E4!-h=,!~E9O!~E%L!~E'Sp!-h_0p!#Tw6Q1y!%>Z2!~E%2!~E%;1Q!1\[6!1[K$!1[96VpQVqQ!/>l$VsQVtQVuQ!/=@/VwQ!/<d&!/<J4VzQ!/;n0!zv8PO4QV|QV}Q!/;9<!1W>2!s8%!1W4~!1W4Gl!xR,d!xR4!-bF,!xR9!1y[$;M!xR'!-bh2p!#=[9Q1y!%X92!xU%!'qv%;2Q!1Vf6!1UV$!1UD6W2QW3Q!/=`$W5QW6QW7Q!/<4/W9Q!/;X&!/;>4W<Q!/:b0!xU8QO4QW>QW?Q!/:,<!1Pt2!s8%!1Pj|!#3ZYLp!/Z~$p!#R&%!#3Z$F!s<%!#3Z'!8eY%1l!$\\R!y}4n!y},f!y}4bp!-qm'!y}9!/3@%O!y}'!-r77p!0I46y!%7C2!y}%5!y}&4Q!1P96!1O%$!1No6WCQWDQ!/<F$WFQWGQWHQ!/:r/WJQ!/:>&!/9|4WMQ!/9H0!y}8SO4QWOQWPQ!/8k:T!1Jt3!s8%!1Jj~!1Jj6o!xD,g!xD4!-z3,!xD9!0M-%P!xD'!-zU7p!0Cw6y!%PP2!xD%!'g-%;5Q!1JA6!1I1$!1HwRTO4SX!2:J$;P!#D9'O!s5,Q8;Q!sG/!#D9;T!#D9ST!#D9?T!#D9;T!#BI$dp+07!4J'9!sd%A!sd>!4I}9!sE'\p!%QE,C!t0<D!si>8p+07!'jU9!sd%!#D9>T!#D9070!#D9970!#D9&!4J&3;U!1Ha3!s8%!1HWt!#7MYPp!/cQ$p!#GC%!#7M$J!s<%!#7M'!-U=%20!#7MI!}~321!}~,!-Uh3!~H%!-v`$!}~9!-;y$;R!}~'!-w&G!0BK&y!%4/2!~%%8!~%&7Q!1H56!1F}$!1FkRVO4SX@O!#9H&!~%&Q!s5,!~%$!sG-!~%<!4GaS;!4Ga?;!4Ga;!t8$!/@a&!4Ga9;!4Ga;!sd'!4Ga9!sE'^p!1mY,C!t0<D!si>:p+07Z!~%:V!~%C!4Gx17!4Gx:7!4Gx&6!4Gx3;W!1G&3!s8%!1Fx~!/3t$!|H'j!|H4fp!#@k'!|H9!/JN%S!|H'!/3|<p!0AK4y!%Q02!|H%!'dh%;8Q!1FO6!1E?$!1E,RWO4SX!0/A%!-FX'!/X>$!-FX+!sG/!|H<!-FXS;!-FX?;!-FX;!t8$!BP$&!-FX9;!-FX;!sd'!-FX9!sE'_p!%Q},C!t0<D!si>;p!C2y$n!sd<!|H?!-FX17!-FX:7!-FX&6!4E=3;X!1Do3!s8%!1Del!#;CYTp!/hG$p+0;R!#;C'N!s<%!#;C'!?hg%24!#;C@!}p44!}p,l!}p4hp!/6%'!}p9!-D#$;U!}p'!/6K<p!0?h7y!%5<2!}s%;!}s&:Q!1DC6!1C3$!1ByRYO4SX!/aL%!4Bh'!v{%!4Bh+!sG/!}s<!4BhS;!4Bh?;!4Bh;!t8$!B_Z'!}s:!4Bh;!sd'!4Bh9!sE'ap!1i-,C!t0<D!si>=p+07]!}s:Y!}sC!4C#17!4C#:7!4C#&7!4C#3;Z!1C83!s8%!1C-o25!|:,m!|:4!/<5,!|:9!0j{%V!|:'!/<WL!&du$y!%Q\2!|:%!'bD%;;Q!1B`6!1AP$!1A>RZO4SX!6oO$;!-NS';U!s5,!|:$!sG-!|:<!-NSS;!-NS?;!-NS;!t8$+07jp+07!-NS9;!-NS;!sd'!-NS9!sE'bp!%RQ,C!t0<D!si>>p+07!'ek9;!-NSB;!-NS17!-NS:7!-NS&7!4@G3;[!1A$3!s8%!1@vd!#;#YXp!#Q~$!yc%!#;#&R!s<%!#;#'!?wQ%28!#;#7!}b47!}b,o!}b4!/Uq$p!#l?$!}b7!8zZ$;X!}b'!/UkAp!#Z<0Q1y!%6I2!}b%>!}b&=Q!1@E6!1?5$!1>{R\O4SXDO!#<}&!}b&W!s5,!}b$!sG-!}b<!4=~S;!4=~?;!4=~;!t8$+07lp+07!4=~9;!4=~;!sd'!4=~9!sE'dp!1dg,C!t0<D!si>@p+07`!}b:!O-?B;!4>=178!}b;!4>=&7!4>=3;]!1?:3!s8%!1?0^28!|%+20!|%4!/S7$p!#on$!|%7!/`5%Y!|%'!/SKAp!#C~3Q1y!%R<2!|+%!'`/%;>Q!1>b6!1=R$!1=@3WZ!vQ2^!17O3!s8%!17E\!#5,Y\p!}#$5p!#8#%!#5,$V!s<%!#5,'!L3p%2<!#5,-!wy4:!wy,!/`gM]p!/eE%!wo$!#mu,p!#SfGQ1y!%1e2!wo%A!wo&@Q!16n6!15^$!15LR_O4SXEO!#6|&!#4u%Z!s5,Q8;Q!sG/!#4u;!43]S;!43]?;!43];!t8$!Bcv%7!43]9;!43];!sd'!43]9!sE'gp!1Zf,C!t0<D!si>Cp!C>A$n!sd<!#4u>!43t17!43t:7!43t&7!43t3;`!15c3!s8%!15YM2;!{i,!/l_C!/i=$!/l=Fp!#=P-Q1y!%Ls2!{W%!'Wt%!/hn$!14l3!13\$!13JR`O4SX!7'^$!/oZ$!{W$[!s5,!{W$!sG-!{W<`!{WT`!{W@`!{W<`!yg$80p+07!40y9!sd%A!sd=7!40s9!sE'hp!%Mh,C!t0<D!si>Dp+07!'[C9!sd%!{W?`!{W2<!{W;<!{W'!40x3;a!1343!s8%!13&T!#9sY`!yL%5p!0'm%Wc!#9g&!&@M%2!&@M%!|s1=!|s,!/mhC!#9^$Wg!#9T$!#p,,p!#R6JQ1y!%232!|~%D!|~&CQ!12@6!110$!10vRbO4SX!0d3%!4-S'!/oC$!4-S+!sG/!|~<!4-SS;!4-S?;!4-S;!t8$+082p+07!4-S9;!4-S;!sd&7!4-S9!sE'jp!1UW,C!t0<D!si>Fp+07!@%j9;!@%jB;!4-j17!4-j:7!4-j&7!4-j3;c!1153!s8%!11'<2>!{Q,6!{Q4!{9$!#B6$!#B10kp!/uc$!{[%!#o@,p!#B6JQ1y!%Lu2!{[%!'U2%!/ut$!10P3!1/@$!1/-RcO4SXH!{:%_!{[+^!s5,!{[$!sG-!{[<!@>LS;!@>L?;!@>L;!t8$!B_&%7!4+I9;!@>L;!sd&7!4+C9!sE'kp!%Mj,C!t0<D!si>Gp!CM3$n!sd<!{[?!@>L17!@>L:7!@>L&7!4+H3;d!1-p3!s8%!1-fL!#9SYdp!#;m$p!~=&!#LH$!yl$!&?=+;!&?=%2!&?=%!}-'@!}-,8!}-44p!/}O'!#Q48d!#Q4$a!}8'!#n`,p!#Q>MQ1y!%392!};%G!};&FQ!1-8A29!u345!#;k+!u39!7[U$;b!u3'!/|hYQ1y!%G42!u3%!'L`%;GQ!1,j1XIQ!1,j0l!0&+%!0#M$!1,j&2G!0{M$!1+Z$!1+HRhO4SX!48i$;!3mZ'!/ys$!3mZ+!sG/!#3r;!3mZS;!3mZ?;!3mZ;!t8$+088p+08!3mZ9;!3mZ;!sd&7!3mZ9!t''0p!1<o,C!t0<D!t0>Lp+07l!#3r9h!#3rB!3mq17!3mq:7!3mq&7!3mq3;i!1+_3!s8%!1+U,XK!#3uyip!|J$5p+0;g!#3u'!yo$e!#3u+!32j%2IO:SXL!/{v+4BpB!1+<2k!{e&!00/$O!02k&X!$zD$2F!{m&E!s+$!1&rQgO4SX!9?@$;!'Nq';b!s5,!{m$!sG-!{m<!'NqS;g!{m@g!{m<!'M@$!BWh$!'O09;!'O0;!sd&7!'O09!sE'op!1P@,C!t0<D!si>!z|$!'O09;!'O0B;!'O017!'O0:7!'O0&7!'O03;h!1&\3!s8%!1&R5XKQXLf0Q!1%B$!1%0RkO4SXN!y;%!3f&'!0:[$!3f&+!sG/!y\<!3f&S;!3f&?;!3f&;!t8$!BDd&!3f&9;!3f&;!sd&7!3f&9!t''!w^$!%:\&C!t0<D!t0>O!zL$!y\:k!y\C!3fA17!3fA:7!3fA&7!3fA3;l!1%G3!s8%!1%=0!1%'RlO4SX!6L[$;h!yI+g!s5,!yI$!sG-!yI<!UY4S;l!yI@!UY4;!t8$+08<p+08!3aW9;!UY:;!sd&7!3aQ9!t''!#=:$p!18h$C!t0<D!t0>Pp+08!'>;9;!UYLB;l!yI2H!yI;H!yI'!'>~3;m!1$m3!s8%!1$cH!#<gYmp+0;i!#<g$k!#<g'!yh$i!#<g+!3/U%2!Ce0$!1$FRoO4SX!9Jg$;k!zt+j!s5,!zt$!sG-!zt<!U?2S;o!zt@o!zt<o!yo%?p+08!3Q79!sd%A!sd=7!3Q19!t''7p!%,=,C!t0<D!t0>S!#=e$!zt9o!ztCo!zt2K!zt;K!zt'!'2]3<0!1$02!s8&!1#~W<0O4SX!A7G$;!',G'!#L1$!',G,!sG-!yA;<!',GS<!',G?<!',G;!t8$+08@p+08!',G9<!',G;!sd&7!',G9!t''8p!1>n,C!t0<D!t0>Tp+08!',G9<!',GB<!',G17!',G:7!',G&7!',G3<1!1#h2!s8&!1#^F!#55X<!y>$m!#55$o!#55'!yf$m!#55'<!2}6%2!G<9$!zl%!1#SE<2O4SXR!zK%n!zl+m!s5,!zl$!sG-!zl<!U'bS<2!zl@2!zl<2!yg%Bp+08!3FF9!sd%A!sd=7!3F@9!t'':p!%&=,C!t0<D!t0>Vp+08!'+$9!sd%!zl?2!zl2N!zl;N!zl'!'+k3<4!1#=2!s8&!1#34<5!1#32!s8&!1#%D!{=Z5p+0<1!{=$<3!{=+o!s<%!{=+!2m>%2!@&,$!t|+7!0~v2<8feO3Q!0~l2<9ffO3Q!0~bB!u9Z9!u>$!u9%7!u9'<!u-$5!u9,!2WU%2!CDy$!th+;fhO3QWVp+02nfj!2<P$!Zcf$!t'$!sr$Bp+0<Ap+0<>f!49m9<<!uu$O5O6QWdQ!0et%<:!#`^'<=O2SXS!s6,<O2SXTp!%0t%!0oG/!sI'!&8v%!sL$<9!0o00X!tD$!@PR&!#WT'<D!#WT$!u/&O!0cA3!&<N32Np+02Jp+02FQ!0f:&2Bp+0!0TQ$:p!YRC&2p!$2^0p!#o6:Q1yp!$2I=!#b^$!&<b%;`Q!0kM6_!0ev'GQXT!0ev1<C!u[&!w_%!u[5!&E=3!XV2%p+02E!#eE+X!,U$$2Ap!Y,l'p!0c9S!uc&!$Mc:!uc%!&Eu%;_Q23fl!uc3^O5Q!=Sqa<?!yG%5SX!{>$=!{o+9!y`&SXVO4SXW!vQ$!{s&_g079mp+0<Fp+0<E!yW$p!{]1fmQ!sy&QXV!&[G2p!0ZR%!y[/p!yUcp!yR>p!0b<%;`!u6$p!WW&'f2fDp+0;W!0fv6QWiQ!0c4+<=!0c4&!vT%!xh$h!};'!0bj$p!0bv,p!<T&%30fmf!&j^$2op!Wp2%;HO!'li>!:p?BXW!#4O&A!:p?$2_O:e!>:o$!0^?/FpB!0]|~!0]|<pB!0]uF!sL$!0]nL2Af0p+02<!0]nJ!s`$!0]gC!sL$J!sLHK!sLHL!sLHM!sLHN!sLHO!sLH!0]8kn3t6'!sy$n!sSEo3t5!sS%o!sSEp3t4!sS%p!sSEq3t3!sS%q!sSEr4x1!>JO$4r!sTEs4x10!sT%s!sTEt3x9!sS%t!sSEu3x8!sS%u!sSEv3x!w0&v!sSEw3x!w0&w!sSEx3x!w0&x!sSEy3x!w0&y!sSEz3x!>Nf$4z!sSE{3a7!sS%{!sSE|3a!v+&|!sSE}3a!v+&}!sSE~3a!v+&~!sSD503a!v+%50!sSE13a!v+%51!sSE23a!zb%52!sSE33a!za%53!sSE43t!tU&4!sSE53t!tU&5!sSE63t!tU&6!sSE74xra!sT%7!sTA4Bi582HB!sR$8!sR'!0a@`!sL$c!s+$dOC!#Jv?!0_=0!0a+LM3!0a+I593Nee!uT$9f0O1i5:1rn10213a15:01021113A1112!</$$apB215:i5;4Hl31!s4$;!tdGjQM3QJSO2QM1!1M'Q9TQJ]QJ^p+09!NQN6!;080M!;/}-5<2Nl!uV$<!uV%=1sn200115=!uT55=i5>4Hgot!s4$>i5?3Hbp!s3$?i5@3Hnx!s3$@i5A5Hhv!uw&Ai5B4HzlN!s4$Bi5C6Hfrom'!s6$Ci5D6Hused!s6%Di5E4HBA!sT%Ei5F3HMV!s3$Fi5G3Hpk!s3$Gi5H4Hlvs!s4$Hi5I4Hcr!s4%Ii5J3Hz!si%Ji5K5Hzacc!s5$Ki5L2DA!s2$Li5M5HBtop!u{$MpB!<W:5!{/0!vU%N5HAlo!t~%Ni5O3IN!sw%OpB213Ki5P2Bo!s8$Pi5Q6Hbelow!s6$Q!s+'013Mi5R3Op!|-$5!0rz7!tE1S3IN!t0$5Si5T4Hown!s4$T!tD$>!sz$!#>_$!Anv$Fp!AUg$p+03np+03ffSO9i5U5E!AIL$215U!s+1013Bf8f0f3!#CG'!@_W'i5V4Eop!s^%!;LQ$!~Y%!#F5HC!sL7!~Y/i5W3Hol!t,$Wi5X2H!x<%Xi5Y2F8!t9$Yi5Z2F!ti$5Z!vP?!#4z$[2F6!sR$[!sRE\2F5!sR$\!sRE]2F4!sR$]!sRC!uq$D!sLHf!tFE^2F1!tF$^!yDE_5Ok18i!va$_i5`3HU!zp%`i5a2Eu!s2$ai5b4Ok!;9N$5bi5c4Ok2!u~%c!xECi5d4Ok!0}w$5d!xsHe!uZEe4Ok22!sz$!sTFf4Ok!0v?$5!v^+!1%z;5g4Ok2!|~%g!t&Eh4Ok19!sT$h!sTEi4Ok1!zd%i!sTEj4Ok1!{-%j!sTEk4Ok!1%R$5k!sTEl4Ok1!x2%l!sTEm4Ok1!x2%m!sTEn4Ok13!sT$n!sTEo4Ok1!x:%o!sTEp4Ok!0;P$5p!sTEq4Ok!9v%$5q!sTEr3Ok!x9%r!sSEs3O!1,4$5s!sSEt3Ok!x7%t!sSEu3Ok!x6%u!sSEv3Ok!x5%v!sSEw3Ok!x4%w!sSEx3Ok!x3%x!sSEy3Ok!x2%y!sSEz3Ok!x1%z!sS?!@qw&3Mi5{3Hby!sY${!t-E|4Hmok!sT$|!sTE}3Hz!t\%}!sSE~3Hz!yf%~!sSD604HerrpB0160!sTE14Hfdn!sT$1!sTE25Hwant!sU$2!sUE35Hsize!sU$3!sUCpB013>!s{E44H!Vhj%64!sTE54Eai!uV%5!sTE64Edi!vZ%6!sTE74E!Vj5%67!yiBEi683Es!y5$6!:'%$!~y,!#:5>s!sLHM!sLCi693L!#7N$69!sSE:4Hg!{2%6:!u~E;5Hfil!xU%;!sUE<4Hrng!sT$<!sTE=5Hdisj!sU$=!sUE>2Hz!sR$!y`F?4Hmem!sT$?!z\HE!szE@3Hzs!sy$@!syHF!sL'!#be>2!#B_7!#R{-!s+$g!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLG3G!sL?213Ai6A2HUpB016Ai6B5HrngE!s5$B!sa+!#3z;C5Hacc!sU%C!sUED6Hhome!sV%D!sVEE4Hcl!sT%E!sTEF4HBfh!sT$F!sTEG4HB!X7X$6!#nu?!#8W$H4STKfpB216H!#?V&216Hi6I4LOW'!s4$Ii6J2MI!s2$Ji6K3STK!s3$!s+&i6L3Hbd!tB$Li6M3Hc!#;Z$!#8YEN4Hcl1!sT$N!sTCpB013I!uK?!sz%O3H!V}O$6O!sSEP5Henv!vO%!#mn'1!vO9Di6Q2LK!sR$Qi6R2LV!s2$R!u^ES2CR!sR$S!taET3VS!t_%T!sSEU3SP!sS%U!sSEV3FRS!sS$V!sSEW4ART'!sT$W!sTCpB013d!szEX4Hr!#=c%X!sTEY2H!#;Y$Y!sREZ3He!#Ad$!#X@D6[3Hg!za%!#XAD6\3Hf!t$%!#XBD6]4Henv!sT$]!ydE^3Hl4!sS$^i6_3Hl3!s3$_!yfE`3Hc!s`%`!sSEa3Hc!t$%a!sSEb3Hc2!sS$b!ueEc3H!1Jb$6c!sSEd3Hc!zi%!y@Fe3Hf!tU%!#X-D6f3H!<-X$6!#[eD6g3H!#5w%!#X+?!#N;,6h4Lst!zu%!#X2D6i3Lmi!sS$i!t/Ci6j3HA!#8'$ji6k3LRT!s3$k!woEl3LOW!sS$!#WfD6m5USP!#HC%!#WgD6n3SPH!sS$!#WfD6o2LO!sR$!#WdD6p3LO!#40$!#@Z'!|,=q3Hfc!sS$qi6r5Hfro!~n%ri6s5Huse!#9k$si6t2Hu!s2$ti6u3Hrl!s3$ui6v3Hba!s3$vi6w4Hac!sx%wi6x3HlN!s3$xi6y3Hk!s[%yi6z2H!x\%zi6{2H!wf%{i6|4E!W7\%6|i6}3E!#j2$6!1m/$vi6~3HF!yL$6~i703H!<tI$70i712FR!s2$1i724Hi!#3'$72i732Hb!s2$3i743Hb!~5$74i753Hb!}m$75i763Hb!{v$76i773Hb!{V$77i782!#<]$78i792!vO%79i7:1F!s1$:i7;2u!xi$7;i7<2u5!s2$<i7=2u!t<%=i7>2u!t;%>pB014!:Ra%!s+$!0pb$!0pv$:!s+$;!s+$<!s+$=i7?2u!tj%?i7@2u!ti%@i7A2u!xh$7ApB013x!s+$y!s+$z!s+${!s+$|!s+$!vc$40i7B2!vu%7Bi7C4lef!w8$7!<|I$wi7D1!wc$7!}U%Yi7E4acc!x8$7Ei7F4ac!#3n$7Fi7G1g!s1$G!sd$7i7H2!@0X$7Hi7I3mo!wh%Ii7J3P!wu&Ji7K3Σ!s3%Ki7L3lvs!s3$Li7M3cr!s3%Mi7N2I!|5$7!tL$28o").
Qed.

(** L with bytes in out (so there is a buffer): n = min(x.have, left) stored at sp + 132 (frame writes), k = n of them
    copied by __asan_memcpy, then [grA_cpy_tail]. *)
Lemma grA_arm_cpy : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells bsegs m (usp + -240) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRB_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) <> 0 -> 0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readBK ()) [] "#I>jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4p'5p'6p'7g000NS10g04X4f0O1g0000S11Q10g000mp,2RTO1g01PIS12p-0pB1000Q12g0055p,3ptrp,2DSp,2ISO3S13p,2Stg002HS14g002kS15g003IS16Q!s%1g003nS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g004SS1?Q14Q15Q!sP%@O1S1AO1S1B!tj%S1Cg006RS1DQ11O1Q11Q1DQ!sJ%EQ1EQ1>!s%1!s85!s%Eg01Q?Q!uN$>1S1F!uE$!u=&GO1Q1>O2S1H!ty';O1!ve$QkS1Ig00QWS1Jg00=6S1KQ1KfUp,5cr_ofg00]DS1LO1O2!s:-^gS1M!s:2UfS1NO1O2Q1JQ!sm%V!sE-`JS1O!sY/Q!sh1Q!sc%g00STS1Pg00SnS1QQ1Q!sm$lv!sJ$!tW'!s5&M!s51!tM&PQ!s^%W!s@,O!s^Eg0072S1RfYfXfWfSfRfTO6g01T9S1Sg00IUS1TfSQ1Kg01>GS1UQ1=p,2spO2S1Vg01UWS1W!yj1F!s%'!wT&XO1S1YO1S1Z!s7%[O1S1\O1S1]O2S1^g073ZS1_p,4addrg00;YS1`!{B3p,2g0O4O1S1ap,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fPfOfNfMfLfKfJfIOFO4g01WYfX!y@$Y:fY!s/$Z[S1b!}?$f[g01\7S1cfZfY!v^$?6S1dg01]QS1eg01^XS1fg01`2S1gfKg01aLS1hQ1=Q1^O2S1ip,2gpp,2tpfJfIfHQ!sD&aO2S1j!s4%g00MmS1kQ11fUO2S1lO2fGfFfEfDfCfBfAf@!s^'Kg01cUS1mQ1ag00=SS1n!wE/oO2g01d5S1pO2O2S1q!s`%fTO2!sj+Q1aQ1nQ1[O1!sK%r!sA4!xN/8O1S1sO1S1tO1!s$$!s[$u!s[49O1S1vO2S1wO2S1x!sG'!yV$y!s4'n!yK-!s%n!z2$zO1S1{!tt&!s$-S1|!s;5!s$62S1}!uM4:O1S1~!uk$20f?!sF+p,2BfQ1lO2O2f>f=f<f;OOf:!xD'728O2S21f9g018eS22Q1>O1S23fVg01g3S24Q1TO1O7O2f8O5g00FmS25Q1dQ11g00@PS26g00AmS27!|03fYO4O1g00CGS28O3!s2$e7S29Q28fVO2!sm%!u?$!yr$XO2fWO2p,4len0O3g00CeS2:fZf\fYO3Q1Jg00mmS2;!t:4]O4Q1KQ!s@5!}^&S2<!t4&ZO2O2O2g04^5f^O1g04_cf@!tl$EQp,2hbg00EmS2=!|b$FMS2>Q1dg00?PS2?!sH$Q2=O3S2@Q25Q2@O1S2AO2Q2>Q2@Q2AQ2@f0!s'$i201EpB0120f0O1Q2Ag04BWS2BQ2@g01Od!su$f0!v+%!t+&g00@0S2C!uy$RQS2D!s@'Q2?Q2?p-0f0g00GFS2!#:a$Eg00G`S2Fg00H;S2GQ1Tfd!xo$g00K2S2HfcO1O4Q2F!x++LPS2Ig00M0S2JQ1Af0O2O1S2Kg00MPS2L!wP&!vW&cO2S2MO2O3Q!t-&!yz+2MO2f0O4O2O2i214rest!ul$1O2!t@+Q26Q!y<6eO4O1Q28O3S2N!sP$!#=?$fbg00>VS2O!s5$O3S2PO2i222hbn0112200020100!t8$2f7Q2Cf0O6!t?Cd!t?+!t</aQ!t7+O2f;g07;\S2QQ2NQ2Pf0O3O1i233HBApB2123!s+$0O2!xK,i241si251ei261nn200112400021012511126!s]$4Q2@f4Q2:f_faf^O3p,3HbEf1O1Q2FQ!|/$!vw$O2S2R!s9&!w2&!|+'2S2Sg00eSS2T!#5h&!#6b$2U!s6${O1S2VO2S2WO2S2XQ2Fp,6clientp,1cp,2sEp,2sp!s~05S2YQ!y^$iHp,2Clp,7cl_live!s\'!sW16S2Z!sW%k3Q1Tp,2mE!sG04S2[!sG%lLp,2RTp,2Σ!sI3\!#@D%2<!uX+g00oPS2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2!zT$d!vB$RQ2cg01kfS2eQ1Tg01mDS2fp,5nstepg01naS2g!#Eg&:YS2hQ2hQ13!xt'O2S2iQ1!s-$jg04ibS2kg01R`S2l!s^$O1!#3g44gopsp,5gfuelg01GCS2mfkO1fdf`faO:fcQ2j!se$Q1IQ!tk$Q!tf,Q!ta&Q2ig04fdS2n!s6-kE!{#42O4O3f1g04ljf0O:i272c'!zG$7i282s!s2%8i291x!s1$9S2ofDO:f0!vD%!vM$XQ2b!t[>jQ2kQ!ulKQ2mfoO1fhfdfeO:fgQ2ofH!t?%!t6%FQ2YQ2a!t?osO1flfhfiO:fkQ2ofL!t?%!t6%FQ2ZQ2`!t?owO1fpflfmO:foQ2ofP!t?%!t6%FQ2[Q2_!t?o{O1ftfpfqO:fsQ2ofT!t?%!t6%FQ2\Q2^!t?np+01@O1fxftfuO:fwQ2ofX!tB%\Q2^g020CQ2F!}b$nQ!#N~3!s%X!#Ag:6Q!#AKI!s$@S2pp,2loO2S2q!u1%!s6$Q2LQ1V!u<$\O1S2rO2S2sO2S2t!uW'K!sG$~O2g0224O2S2u!#<,-gaS2v!sI'S2w!#:b%x!se&2Lg023VS2y!#5K+O2S2zg0254S2{O2!tg+|!tA+!s9$g026UO2Q!t^%}!#8L$!#Fx3zO1S2~!u\&30O2S31Q2TQ!#8N%!vf+GO1S32!sN'3O2S34O2S35O2S36O2S37O2S38O2S39O2S3:!#=K$2qQ3:!ysrEO1f}fyfzO:f|Q2of]!ys%!t9%FQ2tQ39!tBrIO1p+01Bf}f~O:p+01AQ2ofa!tH%!t?%FQ2uQ38!tHrM!tH%F!tM$p+01C!tN%EQ2ofe!tN%!tE%FQ2xQ37!tNrQ!tN%J!tS+G!tN%IQ2ofi!tN%!tE%FQ2|Q36!tNrU!tN%N!tS+K!tN%MQ2ofm!tN%!tE%FQ2}Q35!tNrY!tN%R!tS+O!tN%QQ2ofq!tN%}Q35p,5Hlawsg0285!#@R$St!t1+Cl!#Ua%p,3envp,5frame!#B''O8Q2Fg029W!sa83envO5S3;!sL%;<!sL@<!sL%<]!tR@O5S3=!sP%>D!ss:4S3>!sI%?f!uJKO7S3?!s[%AM!s[CO6S3@!sS%Bo!uK@A!sL%DP!sL<!tO+6S3B!sT%F9!sQ&!sK$!sE&3S3C!sE%Ga!sE9D!sE%IJ!sE9E!sE%K2!sE9F!sE%L[!vMB!xi'6S3Gg02NC!uPD!sZ,7S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3T!|3r^!|3%Wp+01Sp+01T!|3%VQ2ofv!|3$3;Q3TQ2FQ3<Q3S!tNrb!tN%[!tS+X!tN%ZQ2ofz!tN%!tE%FQ3=Q3R!tNrf!tN%_!tS+\!tN%^Q2of~!tN%!tE%FQ3>Q3Q!tNrj!tN%c!tS+`!tN%bQ2op!#9&$f0!tH'FQ3?Q3P!tQrn!tQ%g!tV+d!tQ%f!tQ&G!tQ%!tH%FQ3@Q3O!tQq22!tQ%k!tV+h!tQ%j!tQ&K!tQ%!tH%FQ3AQ3N!tQr6!tQ%o!tV+l!tQ%n!tQ&O!tQ%!tH%FQ3BQ3M!tQr:!tQ$23!tV'20!tQ$22!tQ&S!tQ%!tH%FQ3CQ3L!tQr>!tQ%7!tV'24!tQ%6!tQ&W!tQ%!tH%FQ3DQ3K!tQrB!tQ%;!tV+8!tQ%:!tQ&[!tQ%!tH%FQ3EQ3J!tQrF!tQ%?!tV+<!tQ%>!tQ&_!tQ%!tH%FQ3FQ3I!tQrJ!tQ%C!tV+@!tQ%B!tQ&c!tQ%!tH%FQ3GQ3H!tQrN!tQ%G!tV+D!tQ%F!tQ&g!tQ%GQ3Hp,5HenvEg02VOS3U!t6$!#<-<!#\A+9cl_frames!#[b-!#]5+mEg02X2S3V!u&57dblocksp,7i!s0%g02YSS3WQ13!#fw$2O6S3X!#]L&t!#Or%@Q2F!tY'!t9/Q!sQ57S3YQ!#O\%>!s>$!#j]&2Z5O2O3S3!#^=$2[WS3[Q2h!tv%!#\4$3\Q3\g01j4S3]Q2hQ11!s?&^g00;9S3_!s9%!#st'2\8S3`!sj+!#bX$g02\US3a!s=14S3bg00c0S3c!#Pr/3dO3i2:2pnpB012:Q3XO3!ts%]2S3eQ3^!#`d0O1Q3d!sI$Q3e!tu'0O2S3f!wh11cO1g00TES3g!tA1hO3Q1PQ2JQ3^Q3dO2S3iQ1Q!s7%!t<3O2S3j!sA$\Q3X!#kW$!s$'S3k!{,rS!{,%Lp+02Hp+02I!{,%K!{,&l!{,%YQ3k!#9i$1Rp+02T!sb$p+02!s5$Np+02Mp+02O!#h2$!{K^!t#$,1c!st$!t'$Q!{FIQ!{A%+02PO2S3lO6S3mQ1i!{B4!#EK&!{D'!t7$,2m!s0$N!{K$Q2?Q1DQ3^O1!#n4&:9S3n!x/$!zU+2BfQ2SO4g02]KS3oO3Q3o!#kF,000S3pO7!yu%_1S3q!#G23!wd,!v=&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!u|5!vU-1aQ3lO!#JQ%`PS3r!tD3Q3l!#o]/2b6S3s!tj4!vq$4g02cSS3t!|='e1S3u!uC:6rd_eofQ3l!y'%!#SM$@!#k'0+02P!#k'5!$/^%!t2$fWS3v!y--+02N!}B%!#n]$3fO1S3wQ!}$'!{8$2Q!}$$!#oQ+y!sC02z!sC,Eg02h2S3x!se1x!}v1y!sW&!#]O%iPS3z!sH1{p+02UO2Q!s?'!sp%!#r@%!~Y+c!sC/S3|O2Q1QQ3ip+02T!#vx$2k1S3}!vp'!y'$Q3dQ3|Q3XQ3mO6!~p1!s$,!~wrX!~w%Qp!~8'N!~w%P!~w%21!~w%!~F`U!xu'!t4$P!~FTRO2O6!~@JR!~@+Q!~@%!}O&Q!}J~!}J/R!tI$!}J$!u5'!xr$~!}W$Q!}R7~!}R-Q!}M9SO4Q!}H&Q!}CE~!vS%!}C;S!}C?Q!}>-V!uB$!|T+!}61V!}6?V!}63Q!}1-!s`$!|z/Q!|f%X!|f1V!|f?VO2S40!|f/W!sU$!|a640!|a$!z2J~O6!}2?!z39S!z3+R!z3~!z3=!#=8$!z30TO2S41!z3<41!z3ET!z3O41!tW$!z3<T!z3KW!uB$!z3:W!z3?W!z3?W!z3:Y!z31W!z3?WO2S42!z3/X!z3<2!z3N41!z3=!#8=q\!#8=$Up!#74&R!#8=$T!#8=%5O:f0!{J8U!{J+T!{J~!{J=V!tS$!{J0!wV$3!{J=3!{JEW!{JP!tD$V!{J<W!{JKZ!uB$!{J:Z!{J?Z!{J?Z!{J:\!{J1Z!{J?ZO2S44!{J/[!{J<4!{JO3!{J?!y\~!y\1W!x0$!y\0XO2S45!y\=5!y\EX!y\P5!z7%!y\;X!y\K[!uB$!y\:[!y\?[!y\?[!y\:]!y\1[!y\?[O2S46!y\/\!y\<6!y\O5!y\;!#5~q`!#5~$Yp!#6'&V!#5~$X!#5~%9!#G=$!zs~!zs-!tT$X!zs0ZO2!#E#<!sK'!wL$7!z}E[!z}P7!tN%!z};[!z}K^!uQ$!z}:^!z}?^!z}?^!z}:`!z}1^!z}?^O2S48!z}/_!z}<8!z}O7!z}=!x9A\O2S49!x9E\!x9P9!xl%!x9;\!x9K_!y%%!x99_!x9?_!x9?_!x9:a!x91_!x9?_O2S4:!x9/`!x9<:!x9O9!x99!#46qd!#46$]p!~e'Z!#46$\!#46%=!#46$!yP>^O2!yME_!#PnO!t%'!vz$;!t3%!yZ;_!yZKb!u^$!yZ:b!yZ?b!yZ?b!yZ:d!yZ1b!yZ?bO2S4<!yZ/c!yZ<<!yZO;!yZ;!wtA`!wtX`O2S4=!w~%!wt;`!wtK!sT$^!wt:c!wt?c!wt?c!wt:e!wt1c!wt?cO2S4>!wt/d!wt<>!wtO=!wt7!~Nrh!~N%ap!~S'^!~N%`!~N&A!~N$!y3?b!y3X!vS$?!sf%!y3;c!y3Kf!u9$!y3:f!y3?f!y3?f!y3:h!y31f!y3?fO2S4@!y3/g!y3<@!y3O?!y39!wJOdO2S4A!wT%!wJ;d!wJKg!x:%!wJ9g!wJ?g!wJ?g!wJ:i!wJ1g!wJ?gO2S4B!wJ/h!wJ<B!wJOA!wJ5!}Url!}U%ep!}Z'b!}U%d!}U&E!#<}$!xaLfO2!sv$!x^<g!x^Kj!sn%!x^9j!x^?j!x^?j!x^:l!x^1j!x^?jO2S4C!x^/k!x^<C!#f&N!vd'gO2!xh7!vo8h!voKk!wf%!vo9k!vo?k!vo?k!vo:m!vo1k!vo?kO2S4D!vo/l!vo<D!voWh!vo5!|Wq30!|W%!u3$!|\$f!|W%h!|W&I!|W$!x-6j!x-Kn!t-$!x-:n!x-?n!x-?n!x-930!x-1n!x-?nO2S4E!x-/o!x-<E!x-Wk!x-7!v<0!w'$j!v<:o!v<?o!v<?o!v<:1!v<1o!v<?oO2S4F!v<-30!v<<F!v<Wl!v<3!{Br4!{B%mp!{G'j!{B%l!{B&M!#8s$!wS+3!sU$l!wS932!wS>!sC$!wS;!s`%!wS64!wS032!wS>32O2S4G!wS/3!wS<G!wSWo!wS5!u{63!u{?3!u{?3!u{:5!u{13!u{?3O2S4H!u{/4!u{<H!u{V!{G$!u{-!zNr8!zN$3!zS,n!zN$30!zN&Q!#Jr&!w:15!w:?6!w:?6!w::8!w:16!w:?6O2S4I!w:/7!w:<I!w:W3!w:3!u\67!u\?7!u\:9!u\17!u\?7O2S4J!u\/8!u\<J!u\W4!u\/!ynr<!yn%5p!ys&32!yn%4!yn&U!#Qb,!vs-9!vs?:!vs:<!vs1:!vs?:O2S4K!vs/;!vs<K!vsW7!vs1!u=6;!u=:=!u=1;!u=?;O2S4L!u=/<!u=<L!u=W8!u=,!y0r@!y0%9p!y5'6!y0%8!y0&Y!y0+!vT0=!vT:@!vT1>!vT?>O2S4M!vT/?!vT<M!vTW;!vT/!tv1A!tv1?!tv??O2S4N!tv/@!tv<N!tvW<!tv'!xJrD!xJ%=p!xO':!xJ%<!xJ&!$t<$!v5/C!v51A!v5?BO2S4O!v5/C!v5<O!v5W?!v5,!tP9CO2S4P!tP/D!tP<P!tPW@!tP%!w]rH!w]%A!wb+>!w]%@!w]&!$wQ$!ug7E!uU$!ud+F!ud;!sY-FO2!upWC!up%fa!$D>`3G!#Os%3Cp+03B!tVTD!$D>:!$Wt'+03D!t/$!t&TEO2O6S4Q!t,1!$5?$Z!s+$[Q3\!s%$]!wO$b!vw/IO2O3!$Vo%4!$Ap%!$Vj9!s[,HO2S4R!sS,!$Vn5!#C^-HO2!$Vf-4R!xl&!$VK&4QO2!s$/!zgr!$}g$3F!x%$!y+%!zg$E!zg&f!$98$!wQ/!sR$E!wQTG!xU5!wNKLO2S4S!wQ+!tHSH!xs%T!x/JKO2S4U!x/LK!x/2U!x/3T!x/3!ujHM!z:-!ugSI!ug%V!ug?4S!uXLL!uX2S!uX3V!z_~!%'x$3J!z8+!%'x$3I!z_&j!#Tm$!voEPO2S4W!vr\L!vr%X!y[JOO2S4Y!w%LO!w%2Y!w%3X!yY4!ub?Q!yS^M!u_%Z!yS@W!uPLP!uP2W!uP3Z!yQ|!%0{$3N!yV+!%0{$3M!yQ&n!yQ%!vg?SO2S4[!vj\OO2O6!vg@[!vgLS!vg2[!vg2!tjSP!tj$!yj1!{<CTO2S4\!u%LT!u%2\!u%bQ!u%/!yCr!%5p$3R!yH+!%5p$3Q!yC%32!yC%!v@CV!%Ud$!v=HW!v=1!sl-!$Qn$!vI_T!vI1!t^HX!t^<X!t^dU!t^,!x#r]!x#%V!x++S!x#%U!x#&6!x#+!uuBZ!uu<[!uudX!uu,p+021p!#B&%X!x\$!suTY!#B&3fAO8g02oaS4]Q1!y['p+01n!t:'Y!t?$!t:TZ!t:5B!t:$lXS4^!t:&X!%J`$1UQ1=Q1iO2S4_O4Q2DQ11Q4_!s+$!sR'Z!sk%0O4i2;1zpB012;f0Q1^g02n2S4`O6!sT,Y!t$&^O4g00R3S4aQ11Q2zQ11!#R6$f0Q!%JY,!su%p+02=!#]}-_O2S4bfUO6!#Rk%4b!s\/g031=!t@&[Q1^Q1_Q!%o+g!xS,p!zc'Up+03!#7y$p!zr'QOFS4!wl$7O5!us,!tY%KQ1^Q2Ig032cQ4cO1O1O2O4g034DS4d!#`b%1V!sP+Q2m!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%sg01GbS4eO1O1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1!s$~!s$~!s$~!s$~!s$uS4uO1S4vO2S4wO3S4x!#5_3rO2S4yO3S4zg00XkS4{!sG$1!sP%O1Q11f!%p;$9!s9-!%]c$amS4|!s<%f!%3{%i2<1y!sU$<!%gk%4}!t=$Vg00[[S4~!tN%O2Q4wQ4yg00Z2S50!tC'!s%/K!tJ0!s19K!sS&!s~$g034o!tl'35RQ1K!tf$2O4O2i2=1m!s]$=!s+$6Q1^Q1^!s`%Q1^O2Q4vQ2rg0366S51Q1!tc-2IQ2I!tR;0!sj&2If0O1!#<N%9S52Q4uQ2r!sD'rO2O<OBO<g00RmS5!#B#8aO2O2S54!#B&_^!#B&$S55O2S56O2Q1JQ2IQ54O1S57Q1KQ2IQ3jO1S58!s?$5O1S59O2S5:O2S5;Q4{!uw'P!uq$Jg00YPS5<Q54Q57!uK&57O2Q56Q5:Q50!sW$0!vV/g00ZXS5=!v^&2IQ1Kg00[8S5>Q3jQ58!sn'8O2S5?Q55Q59!s:'9O2OBO<f5O4Q5;Q!vO:b!vO%@!#g7+cO2S5A!uk,@O1S5B!uk'iO1S5CQ2I!sQ%1O2S5DO2S5E!uj5Q5<Q5@Q5B!ta'BO2Q5AQ5D!ue8Q!u`1Q5>Q3iQ5C!sd'CO2S5F!tF$!tN,!yS+!t^+!uk$LO4Q5E!uk&1QQ1Qp+03d!&531S5G!&561S5H!&5q3!&7@%!t2&dO!t<$!so01S5IO2S5J!s@0M!s@%KO2S5L!s@0N!s@%MO2S5N!vV:HQ5L!vEK5GQ5J!sSJ!u:$!uB-!v^/d!&810OO1Q5I!wE'!uX$OOB!uW0Q5K!sF'!u^$P!sF/NO1Q5M!sF'!ud$QO<p+03<O4Q5N!we3e!&:R1S5R!we4S!weBe!we2L!w1%TO2S5U!ts&V!t[&W!wA:SQ5V!wALRQ5U!wANe!tv-!wA/e!uU%X!u00Q5T!v\'!u7$Y!wD6!w98!w-'>O4Q5W!w-,2JQ3fQ3hO2S5Zp,5fk!vh,S5[g00WIS5\!vu+2IQ5ZO1S5]!vs%!sV-1S5^O2S5_!sK$\!sh%`!vp:[Q5_!vpLZQ5]!um']!zN$!tE,Q5!#9i&!tL%aOBQ5\!tQ'!vp+!t_&O<p,4HfkEO4S5bQ5`Q5!$#S$Pp,7skip_fk!u|4cQ1JQ28!sH'crO2S5d!#~<+I!sb,O!tU'eQ5dO2S5fg00\5S5gQ5cQ5dQ!s?$!v28!sk,!sx3!y++!s;-!u|65aO<g00\^S5h!t9$dQ4~p-0!tX$Q1d!s1%Q5dO3eO3O6p,5HresSO4S5iQ5f!v%-!t$'LO1!v+4j!sK3M!sK6k!sK3O!sK6l!v_'8!&F=+!~E&m!sA6!~N&n!sA6!#7b%o!sA&!~]$!wu,!t+2!&Ga@S5p!slC!&HOES5!%{,$!#4z&!sl&lv!#5#3r!#5#3s!#5#1S5t!so@!us&u!so4v!so4wO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~O2S60!{C0!x|-O1S6!{I&6!sI7!#;$$63!sI&4!sI6!#;e$65!sI&6Q2FQ!x^%!xI%!x4%!wL%!vd&!#7w,!uv+O!#5Y%67!#7j$68!#7j$69!sV=IO2S6:!sV&;!sV&<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EQ5gQ5jQ60Q62Q6D!~$:!vP-Q6!}w'6!}k;!sz$kQ5~Q64Q6C!szBMO1Q63!sz'3!sz?lQ5}Q66Q6B!szBOO1Q65!sz'5!sz?mQ5|Q5mQ6AQ5h!s5$m!#3m&m!#3m+mQ5mO3eO3!sZ$nQ5{Q5nQ6@!sZ$nQ5n!sZ'n!sZ,nQ5n!sZ,oQ5zQ5oQ6?!sZ$oQ5o!sZ'o!sZ,oQ5o!sZ,pQ5yQ5pQ6>Q4|Q5pO1!s=$qQ5xQ5qQ6=!s=$q!s=&tQ5wQ69Q6<!#:B9sQ68!#:BKrQ67!#>4J!zS+!z`3!#882lv!}n$6F!#>C3!#>8P!uW:vQ6;!uWLuQ6:!uWd!u@/!#D{%!#Dp7!u@<O6!s$3p,4HresO4S6GQ6Eg00bKS6H!#<0/1JQ28!#<03S6IQ6!#IT11S6J!sU&!~}%K!sI%!#:X,1S6L!sI'^O2S6MQ6H!#PgY!$^f$2S6N!tt-Q6!#FG$6H!#@R$!s>+!#B3%6O!sA$ZO1S6P!tX']O2S6Q!uF0!#7V%R!sI'TO2S6SQ6Hp+040!v5/!s6%!tA$!#8=3T!sM&6!tI$U!t00!#7r%V!t0'IO2S6W!sI0!#8`%X!sI'KO2S6Y!t70!sl&Z!t7'5O2S6[!sI0!sl&\!sI'3O2S6]Q6H!#Q6$6^!t,'CO2S6_!s?$jO1S6`!s?'8O2S6aQ!y/,!zN$!y/3!}#'b!xA'!#Ry-48O2O2S6c!wr0cO!&^5$g0S6d!&9@'6e!sI&1V!#S?%8!s?$!s_'wO2S6f!$bV$!&cj%6gg00dOS6hQ2UQ2VO2S6i!&Jf$Q2UO2S6j!sd'VO2!s?'WO2!sf'k!s/'l!sN'!s\$mg00f0S6ng00fLS6o!t,%f1O3pB0000i2>2HapB012>S6pQ6mQ6n!si'WO2S6q!tw+!sI$rQ!tr%3!wM$sQ!tg+!$Y@$!tg$34!tg,t!s/'u!t&&!tR%33!tR,!tL'v!tL034O2S6w!tL1xQ6dQ1aQ1vO2S6y!v{'a!w-,v!w-,v!sP,zO2S6{!w91|!u@&1n!&<y$6}O2S6~!uH,6}!w1,TQ2U!s7$S70!uS+71!s/'2!uS06}!uS473!uS070O2S74!uS075p,5HBf63!#Fd,!&PR$76Q29!%g1%WO2S77O2S78Q2FQ76Q77Q4zf0!s1%f6Q4~g00hAS79g00hg!x|'O2Q6jeS7:O1S7;Q71f:Q!s3%<Q6tf=!s3&=Q6k!&R,$p!$-S$Q2!$T3$Og0113S7>O1Q1DQ7>O1g011_S7?Q11f1O2S7@g012=S7AQ1!&j?$5IS7Bg013?S7C!s;'3jS7Dg014IS7EQ7Eg014iS7Fg015mS7GQ11g017bS7HQ11Q1!ud$Ig01L;S7Jg01K4S7KQ11Q!s+&Ig016XS7L!sU$]O2O3S7MQ!s6%2rO2S7NO3O4g018ES7OO7g019GQ!ta&Q7FO2S7Pg019if0f2Q4~Q2?Q2=O!&Zt%g01:[f0f2O2Q2=O3dg01;G!t+$8f1O3O4S7Qi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!y8$B!u0$dQ11f0!#F@$f0!u@$S7R!#cu$3!y=$Bf0Q1VO1S7Si2C7__arith!sw$Ci2D!w}$B212Di2E7__sat70!s7$Ei2F!s7%68!s7$Fi2G!s7&5!s7$Gi2H2H!zo%Hi2I1H!s1$I!#fu$n200100001012!s/$00i2J1a!sb$Ji2K!ss&4!s7$K!sy'L!s=&!&Y/$Li2M!s7&7!s7$M!tZ'N!s=&9!s7$N!u&'O!u;&1!s7$Oi2P6cstr1!u%%Pi2Q!s6%!tD%Qi2R!s6%!&Z}$Ri2S!s6%2!s6$Si2T!s6%!sv%Ti2U!s6%!vC%Ui2V5cstr!tT%Vi2W!s5$!vP%Wi2X!s5$!u1%Xi2Y!s5$!uQ%Yi2Z!s5$!ti%Zi2[!s5$!th%[i2\!s5$!tg%\i2]!s5$!tf%]i2^!s5$!te%^i2_!s5$!td%_i2`4cstr!s4$`i2a5Hres!sC%ai2b6HresS!s6%bi2c5HfkE!s5%ci2d3Hb!s3%d!s+%i2e3LV!s9%ei2f4Hbd!s4%fO4Q4xQ!$%&$4wQ!$%~-^Q1^f0O4!y'$;f1Q1Vf0!$%q-]Q1^Q1VO4p+01`!$+5&_!sb%!#ASR`O2O6S7!%[4%!$+=-p!%~k-fHp+01C!u$&1^!s+$J!|2%!$&z%!#ib:cO2O2S7U!#m3/7TO2S7VO2S7W!#ik'7UO1S7XQ1KQ!#lP$7!}7$YO2S7ZO2S7[!#H287UQ7X!#IN%7XO2Q7WQ7Z!#idKjQ58Q5?Q7VQ7Y!sm'Y!#iI%7O4Q7[!uR;d!uR%\!#l6+eO2S7]!uI,\O1S7^!t9$C!#bS/7_O2S7!#`I97\Q7!#_Y&7^O2Q7]Q7_!#l-P!#k{$!#d$-5X!uI$NO4Q7`!#g,2f!#X;27a!#X;27b!#X;1Q!#g,1f!#UW&7c!#E[$7d!#IX$7e!u^:bQ7d!uMK7aQ7c!#fsMf!td-!#fs-fO!#k66!#M9Pp!#fe%7e!vf3g!#J:02S7f!vf4g!vfBgO!#Yo%7h!vf&i!vf&j!vf:gQ7i!vfLfQ7h!vfNg!td-!vf/g!vf1!#S;Wp+03@O4Q7jQ!#gQ%iQ5fQ6GQ6EQ!#Po16IQ6JQ6KQ6LQ!#Ov^j!#Ov%7!#Ql-Q7k!#Ov/6OQ6PQ6QQ6RQ!#O6'2!#O612!sY%TQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q!#M/4!#Lp9:!#3[$l!tl0l!t9%eQ6gQ6iQ6lQ6pQ6rQ6sQ6uQ6vQ6xQ6yQ6|Q6~Q72Q73Q!#Ff,!#FA-1J!#96%2!#FI&Q7;Q71Q7<Q6tQ!#En1W!#En,Q!#Ei-Q7@Q!#EU%Q7B!#Ch+DQ7E!s%$FQ7GQ11Q7Mg017;S7mQ7IO4Q7OO7Q7PQ7QpB212?!s+$@!s+$A!#C%,JQ7Rf!#Iy$12BQ7S!sH$C!s+$D!s+$!#B_$F!s+$G!#B+$!#B#70!#B#+!sR$J!s+$!#Ao%!s+$L!s+$M!sv-N!t0-O!s+$P!s+$!u&%R!s+$!t`%T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#Cl$b!s+$c!s+$d!s+-e!s+$fQ4_Q!$AD$!#<|,!#>]'_!#=+$!#>~&0!sT'O?!$`>0!#>o%7!%wZ'!$_e'g04nUp+03`!sN+afvfnO5Q2E!#30%!s/~!s/A!s%$!s/?FQ1S!v%%41Q1ag050DS7n!&{&8p+043O4S7oO1fAg051gS7pQ7oO1Q3tg053CS7q!s\:!$k='!&?l'!&us$g054^S7r!s]:!&@6$56;S7s!sI:g057XS7t!sE:f@f?g0595S7u!sh=:TS7v!sh;8g05<1S7w!sG;>f7f6g05=OS7x!t3=>mS7y!sj;5f=g04cmS7z!sh=@NS7{!#7h4!$n#$!sL$5g0485S7|Q1AQ4hf3O3S7}Q!s6'g01jhS7~!s4$pf3O3O3S80f2OJ!%^R%!x~-K!y%%AlO2S81g05CMS82f<g05DjS83!tQ,g05FFS84!x4<f:f;f4f9f1f0O8!t9$g05GcS85!uE?f@f?fA!'3,&f8f7f6f5f4O!&a3$5IBS86Q1T!sj;!#:z5!uR$!t',<O!&dK$5J^S87!sq8!%noO!vX$8!t/&:f9O!&d$$5L=S88g05M_S89!t}R3O7S8:!''M$3[Q3^Q3^Q2!''Y%Q3`!~P%f0O3S8;!#[e$3a!s;/<Q!&'M$i2g2ivpB012gS8=Q8:!%$%%!$>3$a!}['!'??5!x7&1!sW$g04=\S8>!sL:!sy$PQ4tQ!'1x$3O2S8?O2S8@!t<+!|c$O:S8A!yJ<!sR,7g05PVS8B!sRF6g05R2S8C!sR=!sO%=g05SOS8D!sO<O2!s$;i2h2p!#O2$hO2i2i2p!#Y%$iO2i2j4pad!s6%jO2i2k4pad!#Wj$kO2i2l2ao!s4$lO2i2m3r!'4F%mO2i2n4pa!s6&nO2i2o3eof!s5$oO2i2p3how!s5$pO2i2q2t!sq%qO2i2r2ti!s4$rO2i2s2n!sB%sO2i2t2n!sB%tO2i2u4skip!s6$uO2i2v5star!tE%vO2i2w4out!sG%wO2i2x3in!s5%xO2i2y3nx!sT%yO2!#:v~!#:v7!#;0`2Q1aQ!#;'>4O4S8EO1fAQ7pQ8EO1Q3tQ!#:y84!#:y<Q!#:t84!#:t$Q!#:o84O4Q!#:j84!#:j$Q!#:e8!s^$v!s^;8Q!#:[84!#:[&Q!#:V8!s|$y!s`;5f=Q!#:L8!s^$!#:G>4O5Q7}Q!#9p72Q81Q82f<Q!#9Y-Q!#9T84!#9T9Q!#9O?4!#9O?Q!#9JV2!s~,!#9J$Q!#9Ei2!#9E%4!#9E'Q88Q!#9;S4O7S8F!#9;-8=Q8F!#8ON4!#8O'Q!#8J84!wA&!#85-Q!#8084!#801Q!#8'8!sM26Q!#7~84!#7~-Q!#7y84!#7y@pB!#7s$!s-$i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&!$dc&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!s-&x!s-&y!$lOq!&rm$3!#L:+!&rm$3!&rm%3!&rm$!#7g~!#7gn4!#7gB6O4S8G!#7g'G!#7g>6!#7gS6!#7g?6!#7g;6!#7g?6!#7g;6!#7g=6!#7gA6!#7g;6!#7g?6!#7gB6!#7g=4!#7gN6!#7gW6!#7gt4!s~,!#7gp4!#7g%6!#7g`6O7S8H!#7g2H!#7gN6!#7gB6!#7gL6!#7gH6!#7gH6!#7gE6!#7g~!#7gl!#69~!#697!#6BW5!#6BB7O4S8IO1fBQ7pQ8I!#6B>7!#6BS7!#6B?7!#6B;7!#6B?7!#6B;7!#6B=7!#6BA7!#6B;7!#6B?7!#6BB7!#6B=5!#6BN7!#6BW7f@f?fB!#6Bn5!s~,!#6Bp5!#6B%7!#6B`7O7S8J!#6B2J!#6BN7!#6BB7!#6BL7!#6BH7!#6BH7!#6BE7!#6B~!#6Bj!#F{q!'9?$3g!#G$'!'9?$3!'9?%3G!#F{~!#F{>!#7VN7!#7VB9O4S8KO1fDQ7pQ8K!#7V>9!#7VS9!#7V?9!#7V;9!#7V?9!#7V;9!#7V=9!#7VA9!#7V;9!#7V?9!#7VB9!#7V=7!#7VN9!#7VW9f@f?fD!#7Vn7!s~,!#7Vp7!#7V%9!#7V`9O7S8L!#7V2L!#7VN9!#7VB9!#7VL9!#7VH9!#7VH9!#7VE9!#7V~!#7Vd!#61~!#61c8!#61B:O4S8MO1fEQ7pQ8M!#61>:!#61S:!#61?:!#61;:O4fA!#61;:!#61;:!#61=:!#61A:!#61;:!#61?:!#61B:!#61=8!#61N:!#61W:fAf?fE!#61n8!s~,!#61p8!#61%:!#61`:O7S8N!#612N!#61N:!#61B:!#61L:!#61H:!#61H:!#61E:!#61~!#61b!#FYp4!'WG$3k!#F^'!'WG$3!'WG%3K!#FY~!#FY5!#7EN:!#7EB<O4S8OO1fGQ7pQ8O!#7E><!#7ES<!#7E?<!#7E;<O4fC!#7E;<!#7E;<!#7E=<!#7EA<!#7E;<!#7E?<!#7EB<!#7E=:!#7EN<!#7EW<fCf?fG!#7En:!s~,!#7Ep:!#7E%<!#7E`<O7S8P!#7E2P!#7EN<!#7EB<!#7EL<!#7EH<!#7EH<!#7EE<!#7E~!#7E\!#5x~!#5xZ;!#5xB=O4S8QO1fHQ7pQ8Q!#5x>=!#5xS=!#5x?=!#5x;=O4fDf@!#5x9=!#5x;=!#5x==!#5xA=!#5x;=!#5x?=!#5xB=!#5x=;!#5xN=!#5xW=fDf@fH!#5xn;!s~,!#5xp;!#5x%=!#5x`=O7S8R!#5x2R!#5xN=!#5xB=!#5xL=!#5xH=!#5xH=!#5xE=!#5x~!#5xZ!#F7q!'u,$3o!#F<'!'u,$3!'u,%3O!#F7~!#F7+!#74N=!#74B?O4S8SO1fJQ7pQ8S!#74>?!#74S?!#74??!#74;?O4fFfB!#749?!#74;?!#74=?!#74A?!#74;?!#74??!#74B?!#74==!#74N?!#74W?fFfBfJ!#74n=!s~,!#74p=!#74%?!#74`?O7S8T!#742T!#74N?!#74B?!#74L?!#74H?!#74H?!#74E?!#74~!#74T!#5g~!#5gQ>!#5gB@O4S8UO1fKQ7pQ8U!#5g>@!#5gS@!#5g?@!#5g;@O4fGfC!#5g9@!#5g;@!#5g=@O4f?!#5g=@!#5g;@!#5g?@!#5gB@!#5g=>!#5gN@!#5gW@fGfCfKf?!#5gl>!s~,!#5gp>!#5g%@!#5g`@O7S8V!#5g2V!#5gN@!#5gB@!#5gL@!#5gH@!#5gH@!#5gE@!#5g~!#5gR!#Emq!+:I$43!#Er&4!+:I$4!+:I%3S!#Em~!#6{O@!#6{BBO4S8WO1fMQ7pQ8W!#6{>B!#6{SB!#6{?B!#6{;BO4fIfE!#6{9B!#6{;B!#6{=BO4fA!#6{=B!#6{;B!#6{?B!#6{BB!#6{=@!#6{NB!#6{WBfIfEfMfA!#6{l@!s~,!#6{p@!#6{%B!#6{`BO7S8X!#6{2X!#6{NB!#6{BB!#6{LB!#6{HB!#6{HB!#6{EB!#6{~!#6{L!#5V~!#5VHA!#5VBCO4S8YO1fNQ7pQ8Y!#5V>C!#5VSC!#5V?C!#5V;CO4fJfF!#5V9C!#5V;C!#5V=CO4fB!#5V=C!#5V;CO4f5f>!#5V9C!#5VBC!#5V=A!#5VNC!#5VWCfJfFfNfBf>!#5VjA!s~,!#5VpA!#5V%C!#5V`CO7S8Z!#5V2Z!#5VNC!#5VBC!#5VLC!#5VHC!#5VHC!#5V,>!#5V9C!#5V~!#5VJ!#EKq!+WC$!$B&$3p+04!+WC$4!+WC%3W!#EKv!#6jNC!#6jBEO4S8[O1fPQ7pQ8[!#6j>E!#6jSE!#6j?E!#6j;EO4fLfH!#6j9E!#6j;E!#6j=EO4fD!#6j=E!#6j;EO4f5f@!#6j9E!#6jBE!#6j=C!#6jNE!#6jWEfLfHfP!#s<$!#6jhC!s~,!#6jpC!#6j%E!#6j`EO7S8\!#6j2\!#6jNE!#6jBE!#6jLE!#6jHE!#6jHE!#6j,@!#6j9E!#6j~!#6jD!#5E~!#5E?D!#5EBFO4S8]O1fQQ7pQ8]!#5E>F!#5ESF!#5E?F!#5E;FO4fMfI!#5E9F!#5E;F!#5E=FO4fE!#5E=F!#5E;FO4f5fA!#5E9F!#5EBF!#5E=D!#5E%=!#5EFF!#5EWFfMfIfQfEfAf=!#5EhD!s~,=!#5EoD!#5E%F!#5E`FO7S8^!#5E2^!#5ENF!#5EBF!#5ELF!#5EHF!#5EHF!#5E,A!#5E9F!#5E~!#5EB!#E%q!+ss$!$1a$7p+04!+ss$4!+ss%3[!#E%m!#6YNF!#6YBHO4S8_O1fSQ7pQ8_!#6Y>H!#6YSH!#6Y?H!#6Y;HO4fOfK!#6Y9H!#6Y;H!#6Y=HO4fG!#6Y=H!#6Y;HO4f5fC!#6Y9H!#6YBH!#6Y=F!#6Y%?!#6YFH!#6YWHfOfKfSfGfCf?!#6YhF!s~,?!#6YoF!#6Y%H!#6Y`HO7S8`!#6Y2`!#6YNH!#6YBH!#6YLH!#6YHH!#6YHH!#6Y,C!#6Y9H!#6Y~!#6Y<!#54~!#546G!#54BIO4S8aO1fTQ7pQ8a!#54>I!#54SI!#54?I!#54;IO4fPfL!#549I!#54;I!#54=IO4fH!#54=I!#54;IO4f5fD!#549I!#54BI!#54=G!#54%@!#54FI!#54%<!#54OIfPfLfTfH!#S0%!#54eG!s~,@!#54oG!#54%I!#54`IO7S8b!#542b!#54NI!#54BI!#54LI!#54HI!#54HI!#54,D!#549I!#54~!#54:!#D_q!,8%$4?p!#Dd&!,8%$4!,8%%3_!#D_d!#6HNI!#6HBKO4S8cO1fVQ7pQ8c!#6H>K!#6HSK!#6H?K!#6H;KO4fRfN!#6H9K!#6H;K!#6H=KO4fJ!#6H=K!#6H;KO4f5fF!#6H9K!#6HBK!#6H=I!#6H%B!#6HFK!#6H%>!#6HOKfRfNfVfJfFfBf>!#6HfI!s~,B!#6HoI!#6H%K!#6H`KO7S8d!#6H2d!#6HNK!#6HBK!#6HLK!#6HHK!#6HHK!#6H,F!#6H9K!#6H~!#6H4!#4{~!#4{,J!#4{BLO4S8eO1fWQ7pQ8e!#4{>L!#4{SL!#4{?L!#4{;LO4fSfO!#4{9L!#4{;L!#4{=LO4fK!#4{=L!#4{;LO4f5fG!#4{9L!#4{BL!#4{=J!#4{%C!#4{F!vl$f;f?!#4{OLfSfOfWfK!#RU%!#4{eJ!s~,C!#4{oJ!#4{%Lf;!#4{^LO7S8f!#4{2f!#4{NL!#4{BL!#4{LL!#4{HL!#4{HL!#4{,G!#4{9L!#4{~!#4{2!#D=q!,Sm$!#wI$?p+04!,Sm$4!,Sm%3c!#D=[!#67NL!#67BNO4S8gO1fYQ7pQ8g!#67>N!#67SN!#67?N!#67;NO4fUfQ!#679N!#67;N!#67=NO4fM!#67=N!#67;NO4f5fI!#679N!#67BN!#67=L!#67%E!#67F!vl$f=fA!#67ONfUfQfYfMfIfEfA!#67fL!s~,E!#67oL!#67%Nf=!#67^NO7S8h!#672h!#67NN!#67BN!#67LN!#67HN!#67HN!#67,I!#679N!#67~!#67+!#4j~04M!#4jBOO4S8iO1fZQ7pQ8i!#4j>O!#4jSO!#4j?O!#4j;OO4fVfR!#4j9O!#4j;O!#4j=OO4fN!#4j=O!#4j;OO4f5fJ!#4j9O!#4jBO!#4j=M!#4j%F!#4jF!vl$f>fBf4f:!#4jKOfVfRfZfN!#Qz%!#4jeM!s~,F!#4joM!#4j%Of>f:!#4j\OO7S8j!#4j2j!#4jNO!#4jBO!#4jLO!#4jHO!#4jHO!#4j,J!#4j9O!#4j~!#4j&!#Csq!,o7$!#h6$Cp+04!,o7$4!,o7%3g!#CsR!#5~NO!#5~BQO4S8kO1f\Q7pQ8k!#5~>Q!#5~SQ!#5~?Q!#5~;QO4fXfT!#5~9Q!#5~;Q!#5~=QO4fP!#5~=Q!#5~;QO4f5fL!#5~9Q!#5~BQ!#5~=O!#5~%H!#5~F!vl$f@fDf4f<!#5~KQfXfTf\fPfLfHfD!#5~fO!s~,H!#5~oO!#5~%Qf@f<!#5~\QO7S8l!#5~2l!#5~NQ!#5~BQ!#5~LQ!#5~HQ!#5~HQ!#5~,L!#5~9Q!#5~~!#CbM!#4YNP!#4YBRO4S8mO1f]Q7pQ8m!#4Y>R!#4YSR!#4Y?R!#4Y;RO4fYfU!#4Y9R!#4Y;RO4f9!#4Y9RO4fQ!#4Y=R!#4Y;RO4f5fM!#4Y9R!#4YBR!#4Y=P!#4Y%I!#4YF!vl$fAfEf4f=!#4YKRfYfUf]fQ!#QG%9!#4YdP!s~,I!#4YoP!#4Y%RfAf=!#4Y\RO7S8n!#4Y2n!#4YNR!#4YBR!#4Y49!#4Y9R!#4YHR!#4YHR!#4Y,M!#4Y9R!#4Y~!#CQqR!#CQ$Kp!#CV&H!#CQ$J!#CQ%k!#CQI!#5mNR!#5mBTO4S8oO1f_Q7pQ8o!#5m>T!#5mST!#5m?T!#5m;TO4f[fW!#5m9T!#5m;TO4f;!#5m9TO4fS!#5m=T!#5m;TO4f5fO!#5m9T!#5mBT!#5m=R!#5m%K!#5mF!vl$fCfGf4f?!#5mKTf[fWf_fSfOfKfGf;!#5mdR!s~,K!#5moR!#5m%TfCf?!#5m\TO7S8p!#5m2p!#5mNT!#5mBT!#5m4;!#5m9T!#5mHT!#5mHT!#5m,O!#5m9T!#5mx!#4HnS!#4HBUO4S8qO1f`Q7pQ8q!#4H>U!#4HSU!#4H?U!#4H;UO4f\fX!#4H9U!#4H;UO4f<!#4H9UO4fTf8!#4H;U!#4H;UO4f5fP!#4H9U!#4HBU!#4H=S!#4H%L!#4HF!vl$fDfHf4f@!#4HKUf\fXf`fT!#Pl%<f8!#4HbS!s~,L!#4HoS!#4H%UfDf@!#4H\UO7S8r!#4H2r!#4HNU!#4HBU!#4H4<!#4H9U!#3y08!#4H9U!#4HHU!#4H,P!#4H9U!#4Hv!#C/qV!#C/$Op!#C4&L!#C/$N!#C/%o!#C/@!#5\NU!#5\BWO4S8sO1fbQ7pQ8s!#5\>W!#5\SW!#5\?W!#5\;WO4f^fZ!#5\9W!#5\;WO4f>!#5\9WO4fVf:!#5\;W!#5\;WO4f5fR!#5\9W!#5\BW!#5\=U!#5\%N!#5\F!vl$fFfJf4fB!#5\KWf^fZfbfVfRfNfJf>f:!#5\bU!s~,N!#5\oU!#5\%WfFfB!#5\\WO7S8t!#5\2t!#5\NW!#5\BW!#5\4>!#5\9W!#550:!#5\9W!#5\HW!#5\,R!#5\9W!#5\p!#47eV!#47BXO4S8uO1fcQ7pQ8u!#47>X!#47SX!#47?X!#47;XO4f_f[!#479X!#47;XO4f?!#479XO4fWf;f7!#479X!#47;XO4f5fS!#479X!#47BX!#47=V!#47%O!#47F!vl$fGfKf4fC!#47KXf_f[fcfW!#P9%?f;f7!#47`V!s~,O!#47oV!#47%XfGfC!#47\XO7S8v!#472v!#47NX!#47BX!#474?!#479X!#3h0;!#479!sM27!#479X!#47,S!#479X!#47n!#BeqZ!#Be$!tv$Op+04P!#Be$R!#Be$43!#Be7!#5KNX!#5KBZO4S8wO1feQ7pQ8w!#5K>Z!#5KSZ!#5K?Z!#5K;ZO4faf]!#5K9Z!#5K;ZO4fA!#5K9ZO4fYf=f9!#5K9Z!#5K;ZO4f5fU!#5K9Z!#5KBZ!#5K=X!#5K%Q!#5KF!vl$fIfMf4fE!#5KKZfaf]fefYfUfQ!%^n%9!#5K`X!s~,Q!#5KoX!#5K%ZfIfE!#5K\ZO7S8x!#5K2x!#5KNZ!#5KBZ!#5K4A!#5K9Z!#4|0=!#5K9!sM29!#5K9Z!#5K,U!#5K9Z!#5Kh!#3~\Y!#3~B[O4S8yO1ffQ7pQ8y!#3~>[!#3~S[!#3~?[!#3~;[O4fbf^!#3~9[!#3~;[O4fB!#3~9[O4fZf>f:!#3~9[!#3~;[O4f6fV!#3~9[!#3~B[!#3~=Y!#3~%R!#3~F!vl$fJfNf4fF!#3~K[fbf^fffZ!#O^%B!#O^%!#3~]Y!s~,R!#3~oY!#3~%[fJfF!#3~\[O7S8z!#3~2z!#3~N[!#3~B[!#3~4B!#3~9[!#3W0>!#3~9!sM2:!#3~9[!#3~,V!#3~9[!#3~f!#BCq!/@Z$4Wp!#BH&!/@Z$4V!#BC%7!#BC-!#5:N[!#5:B]O4S8{O1fhQ7pQ8{!#5:>]!#5:S]!#5:?]!#5:;]O4fdf`!#5:9]!#5:;]O4fD!#5:9]O4f\f@f<!#5:9]!#5:;]O4f8fX!#5:9]!#5:B]!#5:=[!#5:%T!#5:F!vl$fLfPf4fH!#5:K]fdf`fhf\fXfT!%[f'8!#5:^[!s~,T!#5:o[!#5:%]fLfH!#5:\]O7S8|!#5:2|!#5:N]!#5:B]!#5:4D!#5:9]!#4k0@!#5:9!sM2<!#5:9]!#5:,X!#5:9]!#5:`!#3mS\!#3mB^O4S8}O1fiQ7pQ8}!#3m>^!#3mS^!#3m?^!#3m;^O4fefa!#3m9^!#3m;^O4fE!#3m9^O4f]fAf=!#3m9^!#3m;^O4f9fY!#3m9^!#3mB^!#3m=\!#3m%U!#3mF!vl$fMfQf5fI!#3mK^fefafif]!#O'%E!#O'&!#3m\\!s~,U!#3mo\!#3m%^fMfI!#3m\^O7S8~!#3m2~!#3mN^!#3mB^!#3m4E!#3m9^!#3F0A!#3m9!sM2=!#3m9^!#3m,Y!#3m9^!#3m^!#Ayq!/Z,$!#:9$Wp+04!/Z,$4Z!#Ay%;!#Ay$!#5%K^!#5%B`O4S90O1fkQ7pQ90!#5%>`!#5%S`!#5%?`!#5%;`O4fgfc!#5%9`!#5%;`O4fG!#5%9`O4f_!&{X$x!s|<y!s`;;f[!#5%9`!#5%B`!#5%=^!#5%%W!#5%F!vl$fOfSf7fK!#5%K`fgfcfkf_f[fW!%X^,7!#5%\^!s~,W!#5%o^!#5%%`fOfK!#5%\`O7S91!#5%191!#5%N`!#5%B`!#5%4G!#5%9`!#4Z0C!#5%9!sM2?!#5%9`!#5%,[!#5%9`!#5%X!#3\J_!#3\BaO4S92O1flQ7pQ92!#3\>a!#3\Sa!#3\?a!#3\;aO4fhfd!#3\9a!#3\;aO4fH!#3\9aO4f`!&y<$x!s|<y!s`;<f\!#3\9a!#3\BaO5!+:K'f4O3!s3+Q!+:S'4O3O3!#3{5_!#3{%X!#3{F!w3$fPfTf8fL!#3{Kafhfdflf`!#No%!%WM'!#3{\_!s~,X!#3{o_!#3{%afPfL!#3{\aO7S93!#3{23!#3{Na!#3{Ba!x8&!+9&,4O2S94O!-?3'1fH!#459a!#3f0D!#459!sM2@!#459a!#45,\!#459a!#45V!#B0q!/sg$!yT%[p+04!/sg$4^!#B0%?!#B0=!|B-a!#5IBcO4S95O1fnQ7pQ95!#5I>c!#5ISc!#5I?c!#5I;cO4fjff!#5I9c!#5I;cO4fJ!#5I9cO4fb!&wQ$x!s|<y!s`;>f^!#5I9c!#5IBc!#5I-6!#5I76!#5I9a!#5I%Z!#5IF!w3$fRfVf:fN!#5IKcfjfffnfbf^fZ!%VN,:!#5I\a!s~,Z!#5Ioa!#5I%cfRfN!#5I\cO7S96!#5I26!#5INc!#5IBc!#5I4!-Gh+dQ!%&A$A!x5<!sM,F!#5F9!sM2B!#5F9c!#5F,^!#5F9c!#5FP!#3yAb!#3yBdO4S97O1foQ7pQ97!#3y>d!#3ySd!#3y?d!#3y;dO4fkfg!#3y9d!#3y;dO4fK!#3y9dO4fc!&uc$x!s|<y!s`;?f_!#3y9d!#3yBd!#3y-7!#3y77O3O3f3!#3y3b!#3y%[!#3yF!w3$fSfWf;fO!#3yKdfkfgfofc!#OC%!%UL&;!#3y\b!s~,[!#3yob!#3y%dfSfO!#3y\dO7S98!#3y28!#3yNd!#3yBd!#3y47O2S99!#3|-K!#3|9d!#3U0G!#3|9!sM2C!#3|9d!#3|,_!#3|9d!#3|N!#B<q!+Af$4cp!#BA&!+Af$4!+Af%4C!#B<4!|1-d!#58BfO4S9:O1fqQ7pQ9:!#58>f!#58Sf!#58?f!#58;fO4fmfi!#589f!#58;fO4fM!#589fO4fe!&sx$x!s|<y!s`;Afa!#589f!#58Bf!#58-9!#5879O3O3f5!#583d!#58%]!#58F!w3$fUfYf=fQ!#58Kffmfifqfefaf]!%TM,=!#58\d!s~,]!#58od!#58%ffUfQ!#58\fO7S9;!#582;!#58Nf!#58Bf!#5849O!#B3/M!#559f!#4f0I!#559!sM2E!#559f!#55,a!#559f!#55H!#3h8e!#3hBgO4S9<O1frQ7pQ9<!#3h>g!#3hSg!#3h?g!#3h;gO4fnfj!#3h9g!#3h;gO4fN!#3h9gO4ff!&r2$x!s|<y!s`;Bfb!#3h9g!#3hBg!#3h-:!#3h7:O3O3f6!#3h3e!#3h%^!#3hF!w3$fVfZf>fRf2!#3hIgfnfjfrff!#Nw%!%SK&>!#3h\e!s~,^!#3hoe!#3h%gfVfR!#3h\gO7S9=!#3h2=!#3hNg!#3hBg!#3h4:!#3h0N!#3h9g!#3A0J!#3h9!sM2F!#3h9g!#3h,b!#3h9g!#3hF!#Aoq!+<Z$4gp!#At&!+<Z$4!+<Z%4G!#Ao'!{u-g!#4|BiO4S9>O1ftQ7pQ9>!#4|>i!#4|Si!#4|?i!#4|;iO4fpfl!#4|9i!#4|;iO4fP!#4|9iO4fh!&pD$x!s|<y!s`;Dfd!#4|9i!#4|Bi!#4|-<!#4|7<O3O3f8!#4|3g!#4|%`!#4|F!w3$fXf\f@fTf4!#4|Iifpflftfhfdf`!%RI,@!#4|\g!s~,`!#4|og!#4|%ifXfT!#4|\iO7S9?!#4|2?!#4|Ni!#4|Bi!#4|4<!#4|0P!#4|9i!#4U0L!#4|9!sM2H!#4|9i!#4|,d!#4|9i!#4|@!zP0h!#3WBjO4S9@O1fuQ7pQ9@!#3W>j!#3WSj!#3W?j!#3W;jO4fqfm!#3W9j!#3W;jO4fQ!#3W9jO4fi!&nV$x!s|<y!s`;Efe!#3W9j!#3WBj!#3W-=!#3W7=O3O3f9!#3W3h!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WGjfqfmfufi!#NA%!%QG&A!#3W\h!s~,a!#3Woh!#3W%jfYfU!#3W\jO7S9A!#3W2A!#3WNj!#3WBj!#3W4=!#3W0Q!#3W9j!#300M!#3W9!sM2I!#3W9j!#3W,e!#3W9j!#3W>!#AMp5!+7N$4kp!#9o&!+7N$4!+7N%4!+7N%!{g'j!#4nBlO4S9BO1fwQ7pQ9B!#4n>l!#4nSl!#4n?l!#4n;lO4fsfo!#4n9l!#4n;lO4fS!#4n9lO4fk!&lk$x!s|<y!s`;Gfg!#4n9l!#4nBl!#4n-?!#4n7?O3O3f;!#4n3k!#4n%d!#4nFmO4O3f\f`fDfXf8f4!#4nGmftfpfxfl!#AI%!%B~&D!#4n\k!s~,d!#4nok!#4n%mf\fX!#4n\mO7S9C!#4n2C!#4nNm!#4nBm!#4n4@!#4n0T!#4n9m!#4G0P!#4n9m!#An3C!sM=!sJ%h!#4n9m!#4n@!zN-l!zN&e!zNGn!zN$]fafEfYf9f5!zNHnfufqfyfm!#<@%U!#<@&!zN]l!s~,e!zNpl!zN&nf]fY!zN]nO7S9D!zN3D!zNOn!zNCn!zN5A!zN1U!zN:n!z#1Q!zN:n!#<e3C!sM=!sJ%i!zN:n!zN=!#<<q!+,S$4op!#4d&!+,S$4!+,S%4O!#<<0n!{e&g!{eF50!{e$_fcfGf[f;f7!{eG5!1E3$|fp!#77%X!#77&!{e]o!s~,h!{epo!{e%51f`f\!{e\51O7S9E!{e3E!{eN51!{eB51!{e5D!{e1X!{e9!t%$!{>-T!{e9!sM3P!{e9!sM&!sJ%l!{e9!sJ%!{e;!yUB2fyfuf}fq!#6>%!%/P&I!yU\50!s~,i!yUo50!yU&2faf]!yU]2O7S9!,D}29!,D}N52!yUC2!yU5E!yU1Y!yU:2!y-1U!yU:2!#6c3C!sM=!sJ%m!yU:2!yU;!#6:q!'ux$53!#3i'!'ux$5!'ux%4!'ux$!zl@4f{fwp+01@fsfo!$/z$!%Eh&!zo]3p+055f|fxfl!zop3!zo&5fdf`!zo]5O7S9G!zo3G!zoO5!zoC5!zo5H!zo1\!zo:5!zH1X!zo:5!#5m3C!sM=!sJ%p!zo:5!zo=!xoY4p+056f}fyfm!xop!,Av%56fefa!xo]6O7S9!,Av29!,AvN5!,AvB56!xo5I!xo1]!xo:!,A^1Y!xo:6!#5/3C!sM=!sJ%q!xo:!,B,9!#4^q!'e3$57p!#3%&!'e3$5!'e3%4!'e3$!z-W6p+058!#4v${fo!z1p!,%5%59fhfd!z1]9O7S9I!z13I!z1O!,%5B59!z15L!z11`!z1:!,$u1\!z1:9!#4I3C!sM=!sJ%t!z1:!,%D9!x#n!+w'%5:fife!x#]:O7S9!,>f29!,>fN5!+w'B5:!x#5M!x#1a!x#:!+vk1]!x#::!#3Y3C!sM=!sJ%u!x#:!+w:7!#30q!'S:$5;p!#35&!'S:$5!'S:%4!'S:$!y>j!+l|%5<fkfg!y>]=O7S9K!y>3K!y>O!+^&B5=!y>5P!y>1d!y>:!+]j1`!y>:=!~f4C!sM=!sJ%x!y>:!+^97!v{[>O7S9!,8K29!,8KN5>!v{C>!v{5Q!v{1e!v{:>!vT1a!v{:>!}b4C!sM=!sJ%y!v{:>!v{5!}9r!'?l$5?p!}>'!'?l$5!'?l%4!'?l$!x:W@O7!x72!siTAO7!xiOA!xiCA!xi5T!xi1h!xi:A!xB1d!xi:A!}54C!sM=!sJ%|!xi:A!xi7!vk_B!vkQ!+<cB5B!vk5U!vk1i!vk:!+<K1e!vk:B!|}4C!sM=!sJ%}!vk:!+<r3!|Tr!'+'$5Cp!|Y'!'+'$5!'+'%4!1Xr%!x&\D!x&Q!'{KB5E!x&5X!x&1l!x&:!'{31h!x&:E!|>4C!sM=!sJ$p+01!'m>95!'{]3!v%M!'p/B5F!v%5Y!v%1m!v%:!'oo1i!v%:F!{T4C!sM=!v%+B!v%:!'pA1!{-r!&o>$5Gp!{3'!&o>$5!&o>%4!&o>%!w@H!'dnB5I!w@5\!w@1p!w@:!'VH1l!w@:I!zj4C!sM=!w@+E!w@:!'Vr1!uN=J!uN5]!uN1q!uN:J!u#1m!uN:J!z74C!sM=!uN+!'Ix9!sM%!yfz!&YS$5Kp!yk'!&YS$5!&YS%4!&YS$!ve9L!ve5`O2S9M!vh/t!vh:M!vA1p!vh:M!y_4C!sM=!vh+!'0T9!sM%!y6/!u2/a!xq1u!u/:!'231q!u/:N!y@4C!sM=!u/+!&|q95!'2],!xor!&C;$5O!xt+!&C;$5!&C;%4!&C;%!vF-cO2S9N!vI/x!vI:!&pj1t!vI:Q!xy4C!sM=!vI+!&ca95!&q<,p+02dp+05RQ4~Q1?Q13O1S9O!-^I'5R!sM'!'t#$g00Q=S9P!t4%!uL:RO4S9Qg05TlS9!,/i/!s<$VGS9S!s</!$6x7!sl%T!2=`$9UQ!2X9&!$8-8!sT%V!sT&WO1S9X!{',!t~+9TQ1W!2N[$3Q9PQ9U!s?-n!s?&!{L0!#}TF!&hE%!$uN%!v;,B!tw<Y!2RR+1Q9Y!tJ/Q2F!ub,!$<9:!tA$!2S?$O!-zK%Q1Kg04\XS9Z!sZ:SO4S9[O!s|$9[O1S9\O2g01A>S9]Q2U!vx:!s]$^!-{=%!0j~%9PQ9W!u5'V!$<G8!u`%_!uJ+!-Nx&9_O2Q29Q9_!2AX,ZO1S9`O2S9!#3k+!/&}$q!uu;!xH1!$;v7!tQ%bg04eIS9c!xb%!u+&bg05WbS9d!s<4YDS9e!wd,bg05ZgS9fO3S9g!yk-WQ1dg05\I!tB,O2S9hg05]fS9i!yND!vx$jO3g05_@!sk1k!w40XQ2E!s\%!st$1dQ9hQ!t/FTO4O3S9lg05`]!sA,f0O3S9mO3i2z1!-M5$zO2!t>+g05b:S9n!vo:Q!#O%$1!&$o$!wn&f0O2S9oQ29f0!2GA,<O1O1S9pO1O2S9qO2i2{1c!t@${S9rg05c\S9!z5&g04[<S9!yb;!0/F&!xa,v!xa<u!~E-!x5&u!|<%!x%%g!~>-B!wa<v!}N,S9w!sV'A!sV<xQ9SO3S9y!vk+!tw&w!vi<8O!#t|7!s$,!#4m0xQ!#6N&9yQ!#6>A!ta$z!#5h%{!#3Z+9^!s:&|O1S9}!t57z!#5|1{!s?-!#5|E9j!#5e69v!s:%9w!#5;19\!#4w2Q!#4r;TO4S9~!#4r%~O1O2Q!#4j>T!yM%!#4g0|!v#,!#4g8SO4S:0!#4g3:0!#4g$:0Q!#4THS!#4TI!t>$1Q!#4O0:1Q!#4J0:1Q!#4E,:1Q9fO3S:!y>/!uP$9hQ9lQ!#3H1}!#3HY!&_`$9m!0?o%!#3,-Q!#3$8S!#3$-9rQ!~<'Q9!w2;!~7J!vD$3!~74:3!~7-:!zQ/B!y$:!{&,!sP'A!sP;9SO3!~'HS!~'F!#Enq[!#En$Tp+05Pp+05Q!#En$S!#En$54O:f0Q!#C1AUO4S:4Q!#C+0:!uo%Q!#3gAU!uj&!#ByB!sN'O1O!#3r4!t%9VO4S:5!#440!tj&5!#Aq-:5!#C=]V!#C=N!t`$6!tJ06!#C=TV!#C=6!#5D<WO4S:7!#5D$:7O1S:8!#5GA!sX$9!#5J3!we?!uP$:!#8b$:;!uS':!#5r9!sT$<!#5r4<!#5r%<!#5rIV!#5rI!t>$=!#5r2=!#5r2=!#5r/=!#5r%>!z/,!uP%!#5KH!vc$?O3!#6C125Q:;O1!#6HYXO4O3S:@!#6KOV!#6KPV!#6KK!vu$A!#6K4A!#6K->Q!#6KA!vG$B!#A\,:C!sV'A!sV:!#6QLV!#6QG!#3QC!tr$D!#3Q7D!~,0D!#3QG!y-$!#3:3:B!s:%:C!~h2:8!~LMXO4S:E!~L&E!#@jCX!#@j5!tC&9!~+&!#7w'9!~+:!v;$G!~+5G!~+&G!~+JW!~+J!t>$H!~+3H!~+3H!~+0H!~+&I!xb,!uP%9hQ:@!}[6F!}[\Y!#@}SW!}XQW!}XL!vI$J!}X5J!}X/I!}XCX!#@}KX!}ROW!}RD!#@{q_!#@{$Xp!#A$&U!#@{$W!#@{%8!#@{0!~i9YO4S:K!~i8K!~i0K!#?<]Z!#?<NZO4S:L!tJ0L!#?<TZ!#?<P[O4S:M!#3n%MO1S:N!#3qA!sX$O!#?<O!uP$P!#46%Q!uS'P!#469!sT$R!#464R!#46%R!#46IZ!#46I!t>$S!#462S!#462S!#46/S!#46%T!#46,!uP$!#3bH!vc$U!#?<7Q!#4_[\!#?<$V!#4bOZ!#4bPZ!#4bK!vu$W!#4b4W!#4b-T!#4bB!vG$X!#?<-Y!sV'A!sV:!#4hLZ!#4hE!#>78U!#>77X!#>7%Y!}c2:N!}GM\O4S:Z!}G&Z!#>7C\!#>7<O!}#&[!s7,!}#9!w&$\!}#5\!}#&\!}#J[!}#J!t>$]!}#3]!}#3]!}#0]!}#&^!}#-[!|&&:V!|V6[!|V\]O4S:_!#>:Q[!|VQ[!|VL!vL$`!|V5`!|V/^!|VC\!#>:K\!|PO[!|PB!#>8qc!#>8$\p!#>=&Y!#>8$[!#>8%<!$'V,!}g1_!#<vL^O4S:a!#<v/a!#<vT^!#<vP_O4S:b!~U&bO1S:c!~XB!sX$d!#<vO!uP$e!~u&f!uS'e!~u:!sT$g!~u5g!~u&g!~uJ^!~uJ!t>$h!~u3h!~u3h!~u0h!~u&i!~u-!uP$!~II_!#IZ$!#3C3f!#3C[`!#<s$j!#3CO^!#3CP^!#3CK!vr$k!#3C4k!#3C-i!#3CB!z%$l!#<s-mQ!#3I>_!#3IN^!#3IC!#:s-l!#<Q%m!#<Q2c!|zM`O4S:n!|z&n!#<QC`!#<Q<d!|Z&o!s7,!|Z9!v`$p!|Z5p!|Z&p!|ZJ_!|ZJ!t>$q!|Z3q!|Z3q!|Z0q!|Z&r!|Z-o!{`&:j!|46o!|4\a!#SbS_!|1Q_!|1L!vI$s!|15s!|1/r!|1C`!#<NK`!|'O_!|'@!#<Lqg!#<L$`p!#<Q&]!#<L$_!#<L%@!#m[1B!xH:S:t!#<+/t!#<+Tb!#<+PcO4S:u!~0&uO1S:v!~3B!sX$w!#<+ObO4S:x!~P&y!uS'x!~P:!sT$z!~P5z!~P&z!~PJb!~PJ!t>${!~P3{!~P3{!~P0{!~P&|!~P-y!}|Mc!#<+9y!~v\d!#<+$}!~yPb!~yQb!~yL!vr$~!~y5~!~y/|!~yCc!~yLc!~yOb!~yB!#;c-v!|YMdO4S;0!|Y%;0!#;cCd!#;c<!3S?%;1!s7,!|99cO4S;2!|94;!u=$9Q;2!|9Jc!|9J!t>$3!|92;3!|92;3!|9/;3!|9%;4!v~,!uP%9hQ:}!{k5;1!{k\e!#;cSc!{hQc!{hL!vI$5!{h4;5!{h-;4!{hCd!{hLd!{hOc!{h>!#;aqk!#;a$dp!#;f&a!#;a$c!#;a%!3eZ%!#:vCe!#:vPfO4S;6!}C&6!}CD!sU$7!}F:;7!}F&8!s7,!}F9!sm$9!}F59!}F&9!}FJf!}FJ!t>$:!}F3:!}F3:!}F0:!}F&;!}F-8!|rMg!#:Y8;8!}l\hO4O3S;<!}oPf!}oQf!}oL!vr$=!}o5=!}o/;!}oCg!}oLg!}oOf!}o@!#BgCgO4S;>!{4&?!uP'>!{4:!sT$@!{45@!{4&@!{4Jg!{4J!t>$A!{43A!{43A!{40A!{4&B!{4-?!z:&;<!zf6?!zf\i!#9TSg!zcQg!zcL!vI$C!zc5C!zc/B!zcCh!zcLh!zcOg!zc<!#9Rqo!#9R$hp!#9W&e!#9R$g!#9R%H!#zm1s!xD:S;!$-B/;D!{w:!%y=%!{t0!sP9jO4S;E!|6&E!|6Jj!|6J!t'$F!|63F!|63F!|60F!|6&G!|6,!v4?j!x2&S;H!|/Mk!#8i9H!}%\l!#8i$I!}+Pj!}+Qj!}+L!w?$!$+{4;!$+{-;G!}+Ck!}+Lk!}+Oj!}+>!znDkO4S;K!zn&K!znJk!znJ!t'$L!zn3L!zn3L!zn0L!zn&M!znIk!zn+N!yt&;I!zH6N!zH\m!#8KSk!zEQk!zEL!vn$O!zE5O!zE/M!zECl!zELl!zEOk!zE:!#8Ip63!#8I$lp!#8N&i!#8I$k!#8I%!4-w%!{\AmO4S;P!{\&P!{\Jn!{\JnO4S;Q!{\3Q!{\3Q!{\0Q!{\&R!{\In!{\+!{0No!#7L9S!|&[60!#7L$T!|,Pn!|,Qn!|,L!w?$U!|,5U!|,/R!|,Co!|,Lo!|,On!|,<!z4Ao!z4JoO4S;V!z43V!z43V!z40V!z4&W!z4Io!z4+X!y:&;T!yf6X!yf\1!#6jSo!ycQo!ycL!vn$Y!yc5Y!yc/W!ycB60!ycK!sP$!ycLo!yc8!#6hq7O1!tg$p!#6m&m!#6h$o!#6h%!4=H$!zz>!x=$!zzF62O4S;Z!zz3Z!zz3Z!zz0Z!zz&[!zzH62!zz+\!zNM3!#609\!{H\4!#60$]!{KO!u2%!{KL62!{KK!w?%^!{K5^!{K/[!{KC3!{KL3!{KN!wx+!#6-4!yeB3O4S;_!ye3_!ye3_!ye0_!ye&`!yeI3!ye+a!xk&;]!y?6a!y?\5!#5aR!ta%!y<M3!y<L!vn$b!y<5b!y</`!y<C4!y<L4!y<O3!y<6!#5_q;!#5_$4p!#5d%61O:!tI$!#5_%T!#Vl1z!x>:S;c!zS3c!zS3c!zS0c!zS$!zPI6!zP+d!y|M7!#579d!zv\8!#57$e!zyP6!zyQ6!zyL6O4S;f!zy5f!zy-!w|?6O4!wI$!{CC7!{CL7!{CO6!{C8!xvA7!xv+g!w|&;e!xP6g!xP\9!#4HS7!xMQ7!xML7O4S;h!xM5h!xMJ7!xMJ8!xML8!xMO7!xM4!#4hq?!#4h$8p!#4m&5!#4h$7!#4h%X!$I3,!yd99!tq&!y5M:!#3Y8!t3?:!u~'!zQ[<!zQT:!zQQ:!zQL:O4S;i!zQ5i!zQJ:!zQJ;!zQL;!zQO:!zQ6!x-D;!x-c=!x-T;!x-Q;!x-L;O4S;j!x-5j!x-J;!x-J<!x-L<!x-O;!x-2!#3WqC!#3W$<p!#3\&9!#3W$;!#3W%\!$'[0!yE9=!yEc?!yET>!yEQ>!yEL>O4S;!$OT4;k!yEJ>!yEJ?!yEL?!yEO>!yE4!v`;?!v`Q?!v`L?O4S;l!v`5l!v`J?!v`J@!v`L@!v`O?!v`0!|}rG!|}%@p!}&'=!|}%?!|}&`!#K@$!ww8A!wwQB!wwLBO4S;m!ww5m!wwJB!wwJC!wwLC!wwOB!ww2!vAMC!vALCO4S;n!vA5n!vAJC!vAJD!vALD!vAOC!vA-!{8rK!{8%Dp!{='A!{8%C!{8&d!%tU&!wXHE!wXLFO4S;o!wX5o!wXJF!wXJG!wXLG!wXOF!wX-fj!%h}8!sx$!#~0$!#ek$!$AI:6HO4S;pO1S;qO!#uZ$qQ70!#Cs'!sf'9ZQ!sL%r!1EW$;r!$AA>!s|%sO2S;t!sq0g05e9S;uQ2]O1Q7p!s{&!1aU%;vQ2!%nZ&g05eVS;w!3]i8!t/%!+]6%;w!#hB9H!$Cu$!u=-;s!u[&s!u[41v!#xo8!t9%y!tp&y!x@$!4|e=!5?+5O1S;z!t;';w!%/88!t{,;w!y<:!uE4g05g8S;{!u+<|!ud&|Q!444+;w!zm:!tO0C!sHC!&uc7!sH1y!sHBg05hVS;}!x%I!%iw7!u]%~!u]&~!u]-!|P$g05j4S<0!s`:Q2?!sK$4c2S<1!sf$8O2Q28!}m'n!1DB&20000!~P%;w!~u:!u%6!%3iC!u6$<2O3S<3!u;%<3!%dy,;O1S<4O2S<5!}H3g05kQS<6!t0-!sn%7!zh%<7Q!}20!s^-lnS<8!s^4!$J}%<9Q!t;'!#I0&;xQ3t!$MI$JQ!s`0!uJ9!%z`$!~}?IO4S<:O2!#5F&!tt&!t?+!$f{%!$Nb'kQ11!#8N'g05nKS<;!tI;2!$Ne%?Q11Q<!3j296I!3j2$2S<<!x\'Q2U!x_1Q!tr$!#Wb+g05ofS<=!ye;!t|7!#:L9!tw5<!xc'!z64!tU3!#;Y%!%f1$29!%f1&<>Q9!-U4&{S<?Q!4]o+!'&K>!zv$3S<@!{E%29!u7&<@O2Q<4O2!{X$w!{X<O2!s$Q!#?'qP!#?'$Ip+06Ep+06F!#?'$H!#?'%!5&n%!#;NCJO4O1S<A!{l&A!#;K9!sc9KO4S<BO1S<C!}4&C!{f@!sV$DO2S<E!t31!#;`,!sv%F!sv&F!#;`+Q!#;[;!s}$G!#;[AK!#4U3<D!uk&D!#;[L!t9$H!tk&HQ!#:~EK!#:~C!th5!#:y8!tJ$I!u&&I!#:yFK!#:yCK!#:yCK!#:yC!sH/!#:t8K!#:tI!uX$J!uX&J!#:t2Q!#:o8K!#:o&Q<1!s\$!#:j]K!#:jV!u+$KO3S<L!u1&LQ!#:W4Q!#:R0!sV$M!y_&MQ!{w0!sY,8!sY4N!t1&N!#:M3<G!#:MPLO4S<OO3S<P!}k@!sN$QO2S<R!#:V9<D!#:V>Q!#:Q8L!#:QK!tO$S!#:T%T!#:T=Q!#8}0!#:O8K!#:OP!tu5T!#:O=Q!#:O6!#:1LK!#:1$U!#:12U!#:1CK!#:1X!#83F!wE$VO1S<!1t3%<WQ<RO!#7f;!sQ$X!sQ&X!#7f0<S!#7LAL!#7L4Q!{X&Q!#7LL!u%$Y!tQ&Y!#7LFL!#7LCL!#7LI!tJ$Z!u&&Z!#7LFL!#7LCL!#7LCL!#7LCL!#7LCL!#7LI!uX$[!uX&[!#7LIL!#7L/[!#7L_L!#7L@!#5'$!%I}%<\!#72D!sV$!1z,%<]!{C1!sY,!$LZ%<P!#6x4S!#6xPM!#JGCMO4S<^O!#JG:<Q!#6oUM!#6oKM!#JB'_!#6l=^!#6lFL!#6lP!tr5_!#6l=^!#6l`L!#6l$`!#6l2`!#6lCL!#6lT!#IuqT!#Iu$Mp!#Iz&J!#Iu$L!#Iu%m!#Iu0!#8';NO4O1S<!2?Y%<a!zT@N!wd%O!#8G8!t/9O!t/%b!t/&b!#IFFOO4S<c!#8xAO!~c47!ss=d!}r&d!#9:L!s^$e!u,&e!#9:FO!#9:CO!#9:I!tJ$f!u&&f!#9:FO!#9:CO!#9:CO!#9:CO!#9:CO!#9:I!uX$!%NQ%<g!#9:IO!#9:/g!#9:_O!#9:@!#7_8!u+$hO3S<i!u1&i!#9TD!sV$j!y_&j!|o&<d!|X0!sa,8!sa4k!t9&k!#9n4c!#9nPPO4S<lO3S<m!~F@!sN$nO2S<o!#9w:d!#9wUP!#9wK!tO$p!#9z%q!#9z=n!#9zFO!#9zP!tu5q!#9z=n!#9z`O!#9z$r!#9z2r!#9zCO!#9zV!#7]KP!#7]$s!zu&s!#I=1p!#7CAP!|l4<n!{,&n!#7%L!xu$t!tQ&t!#7%FP!#7%CP!#7%I!tJ$u!u&&u!#7%FP!#7%CP!#7%CP!#7%CP!#7%CP!#7%I!uX$v!uX&v!#7%IP!#7%/v!#7%_P!#7%@!#4X$w!to&w!#6gD!sV$x!yE&xQ<oO!#6_6m!sw&m!#6M4p!#6MPQ!#I=CQO4S<yO!#I=;n!#6DUQ!#6DKQ!#I='z!#6A=y!#6AFP!#6AP!tr5z!#6A=y!#6A`P!#6A${!#6A2{!#6ACP!#6AR!#I;q!5>/$6Qp!#I@&!5>/$6!5>/%61!#I;,!#7XCR!#7X$|!{f&|!#H7FSO4S<}!#7rAS!}]47!ss=!#z1%<~!#84LSO4S=0!u,%=0!#84FS!#84CS!#84I!tJ$1!u&%=1!#84FS!#84CS!#84CS!#84CS!#84CS!#84I!uX$2!uX&2!#84IS!#84-=2!#84_S!#84@!#6Y8!u+$3O3S=4!u1&4!#8NC!sV%5!y_&5!#H7&~!}q'!#8V18!sa46!t9&6!#8h4}!#8hPTO4S=7O3S=8!#8n?!sN$9O2S=:!#8q:~!#8qUT!#8qK!tO$;!#8t$=!#~O==9!#8tFS!#8tP!tu4=!#~J=!tP3!#8tRSO4O3S==!#8t1==!#8tCS!#8tT!{u$=;!#6WAT!|$4=!$,c%=9!#6=L!x1$>!{\&>!#6=FT!#6=CT!#6=I!tJ$?!u&&?!#6=FT!#6=CT!#6=CT!#6=CT!#6=CT!#6=I!uX$!%N2%=@!#6=IT!#6=/@!#6=_T!#6=@!#3l$!$'D%=A!#5{D!sV$B!yE&BQ=:O!#5s5=8!sw&8!#5a3!#34$!#5aLU!#GKCUO4S=CO!#GK:=9!#5XUU!#5XKU!#GK&=D!#5U=C!#5UFT!#5UP!tr4=D!#5U=C!#5U`!&u]$=E!#5U2E!#5UCT!#5UP!#GIq!5M;$6Up!#GN&!5M;$6!5M;%65O:f0Q!#F_;V!#31-!#7'7W!|n4!zd9WO4S=F!{}&F!#7EL!s^$G!|~&G!#7EFW!#7ECW!#7EI!tJ$H!u&&H!#7EFW!#7ECW!#7ECW!#7ECW!#7ECW!#7EI!uX$!$5%%=I!#7EIW!#7E/I!#7E_W!#7E@!#5j8!u+$JO3S=!%O\%=K!#7_D!sV$L!y_&L!#6P%=F!}+'!#F\>!sa$M!t9&M!#7y33!{W;!#88PXO4S=NO3S=O!#8>?!sN$PO2S=Q!#8A:F!#8AUX!#8AK!tO$R!#8D%S!#8D=P!#8DFW!#8DP!tu4=S!#8D=P!#8D`W!#8D$T!#8D2T!#8DCW!#8DR!#6a=X!|24=!$&&%=P!#6GL!w|$U!{f&U!#6GFX!#6GCX!#6GI!tJ$!3?Q%=V!#6GFX!#6GCX!#6GCX!#6GCX!#6GCX!#6GI!uX$W!uX&W!#6GIX!#6G/W!#6G_X!#6G@!#3_$X!to&X!#6,D!sV$!$7i%=YQ=QO!#5}5=O!sw&O!#Ff4R!#5TPY!#FfCYO4S=ZO!#Ff;P!#5KUY!#5KKY!#Ff'[!#5H=Z!#5HFX!#5HP!tr4=[!#5H=Z!#5H`!&yY$=\!#5H2\!#5HCX!#5HN!#Fdq!5]y$6Yp!#Fi&!5]y$6!5]y%69!#Fd&!#6_8Z!|J4!z@9[O4S=]!{Y&]!#6yL!s^$^!|Z&^!#6yF[!#6yC[!#6yI!tJ$!'Fm%=_!#6yF[!#6yC[!#6yC[!#6yC[!#6yC[!#6yI!uX$`!uX&`!#6yI[!#6y/`!#6y_[!#6y@!#5F8!u+$aO3S=b!u1&b!#7;D!sV$c!y_&c!#FB&]!|b'!#FB>!sa$!$7,%=d!#FBI[!#FBR\O4S=eO3S=f!#7r?!sN$gO2S=h!#7u:]!#7uU\!#7uK!tO$i!#7x%j!#7x=g!#7xF[!#7xP!tu4=j!#7x=g!#7x`[!#7x$k!#7x2k!#7xC[!#7xP!#>V-!$9P%=g!#5{L!wX$l!{B&l!#5{F\!#5{C\!#5{I!tJ$!$$g%=m!#5{F\!#5{C\!#5{C\!#5{C\!#5{C\!#5{I!uX$!$2a%=n!#5{I\!#5{/n!#5{_\!#5{@!#3;$o!to&o!#5aD!sV$p!yE&pQ=hO!#5Y5=!$CJ%=f!#Ev4i!#50P]!#EvC]O4S=qO!#Ev;g!#5#U]!#5#K]!#Ev'r!#4|=q!#4|F\!#4|P!tr4=r!#4|=q!#4|`!'$;$=s!#4|2s!#4|C\!#4|L!#Etq!5o_$6]p!#Ey&!5o_$6!5o_%6=!$P:0!yt9^O4S=t!{5&t!#6UL_O4S=u!|6&u!#6UF_!#6UC_!#6UI!tJ$!$;$%=v!#6UF_!#6UC_!#6UC_!#6UC_!#6UC_!#6UI!uX$!$;i%=w!#6UI_!#6U/w!#6U__O!#ERU!u+$xO3S=y!u1&y!#6oD!sV$z!y_&z!#5`?!t-${!|Z'!#El>!s{$!%2L%=|!#ElI_!#ElR`O4S=}O3S=~!u-@`O4S>0O2S>1!#7k:{!#7kU`!#7kK!tO$2!#7n$>3!#7n<>0!#7nF_!#7nP!tu4>3!#7n<!tP3!#7nR_O4O3S>4!#7n1>4!#7nC_!#7nN!#5uC!w8$!$4b%>5!#5uF`!#5uC`!#5uI!tJ$!$5K%>6!#5uF`!#5uC`!#5uC`!#5uC`!#5uC`!#5uI!uX$7!uX&7!#5uI`!#5u->7!#5u_`!#5u@!~s$>!$'3%>8!#5[D!sV$9!yE&9Q>1O!#595=!$Bc%=~!#5#3!~;%!#4hLa!#ELCaO4S>!%:1<>0!#4_Ua!#4_Ka!#EL&>;!#4\=:!#4\F`!#4\P!tr4>;!#4\=:!#4\`!'0l$><!#4\2<!#4\C`!#4\J!#EJq!6&[$6ap!#EO&!6&[$6!6&[%6A!#EJ,!#5s;bO4S>=!{T&=!#5sFc!#5sCc!#5sIcO4S>>!}P&>!#5sFc!#5sCc!#5sCc!#5sCc!#5sCc!#5sI!uX$!$=S%>?!#5sIc!#5s/?!#5s_cO!#DjU!u+$@O3S>!$;;%>!$;;D!sV%!$;;%>B!#4~?!t-$C!{z'!#Dj=!s{%!%>A%>D!#DjIc!#DjRdO4S>EO3S>F!u-@!sN$GO2S>H!#71:C!#71Ud!#71K!tO$I!#74%J!#74=G!#74Fc!#74P!tu4>J!#74=G!#74`c!#74$K!#742K!#74Cc!#74L!#5;=d!#5;Cd!#5;I!wz$!%?[%>L!#5;Fd!#5;Cd!#5;Cd!#5;Cd!#5;Cd!#5;I!uX$!$5Q%>M!#5;Id!#5;/M!#5;_d!#5;@!~9%!%Bs%>N!#4yD!sV$O!#4y%OQ>HO!#4W5>!$@7%>F!#D04I!#4-Pe!#D0CeO4S>PO!#D0;G!#3}Ue!#3}Ke!#D0'Q!#3z=!$7pGd!#3zP!tr4>Q!#3z=!$7pa!'8p$>R!#3z2R!#3zCd!#3zH!#D-q!6=4$6ep!#D3&!6=4$6!6=4%6E!$%H'!#597f!#59Cg!#59IgO4S>S!{u&S!#59Fg!#59Cg!#59Cg!#59Cg!#59Cg!#59I!uX$T!uX&T!#59Ig!#59/T!#59_gO!#CNU!u+$UO3S>!$<F%>V!#5SD!sV$!%Jd%>W!#4D?!t-$!+Qv,!#CN<!s{$Y!tS&Y!#CNIg!#CNRhO4S>ZO3S>[!u-@!sN$\O2S>]!#6O:X!#6OUh!#6OK!tO$^!#6R%!%CF=>\!#6RFg!#6RP!tu4>!%CF=!tP3!#6RRg!#6R$!%CF2>!%CFDg!#6RJ!#4o=h!#4oI!wV$a!z]&a!#4oFh!#4oCh!#4oCh!#4oCh!#4oCh!#4oI!uX$!$3L%>b!#4oIh!#4o/b!#4o_h!#4o@!}m%c!to&c!#4UD!sV$d!#4U%dQ>]O!#C&6!%R`%>[!#C&4^!#3bPi!#C&CiO4S>eO!#C&;\!#3YUi!#3YKi!#C&'f!#3V=e!#3VFh!#3VP!tr4>f!#3V=e!#3V`!'AA$>g!#3V2g!#3VCh!#3VF!#C$p7!6O]$6ip!#C,&!6O]$6!6O]%6I!#C$&!#4m8j!#4mIkO4S>h!{Q&h!#4mFk!#4mCk!#4mCk!#4mCk!#4mCk!#4mI!uX$!%IF%>i!#4mIk!#4m/i!#4m_k!#B^V!u+$jO3S>!%J>%>k!#5/D!sV$!$;&%>l!#3x?!t-$m!zx'!#B^>!s{$!$8%%>n!#B^Ik!#B^RlO4S>oO3S>p!u-@!sN$qO2S>r!#6':m!#6'Ul!#6'K!tO$s!#6-%t!#6-=!$5bGk!#6-P!tu4>t!#6-=!$5bak!#6-$u!#6-2u!#6-Ck!#6-H!#4KC!w2$!$2?%>!$2?Gl!#4KCl!#4KCl!#4KCl!#4KCl!#4KI!uX$!$2?%>!$2?Jl!#4K/!$2?`l!#B:A!}I$x!to&x!#41D!sV$!&>T%>yQ>rO!#B:6!'yW%>p!#B:4s!#3>Pm!#B:CmO4S>zO!#B:;q!#35Um!#35Km!#B:'{!#32=z!#32Fl!#32P!tr4>{!#32=z!#32`!'Jj$>|!#322|!#32Cl!#32D!#B8q!6bS$6mp!#B=&!6bS$6!6bS%6M!$Af0!#4I8nO4S>!5&Q%>}!#4IFo!#4ICo!#4ICo!#4ICo!#4ICo!#4IIoO4S>!$-%%>~!#4IIo!#4I/!&Dg`o!#AnVoO4S?0O3S?!%Im%?1!#4cC!sV%2!#4c$?2!#3T?!t-$!&Xg,!#An;!s{%!%F]%?4!#AnIo!#AnQ70O4S?5O3S?6!u-?!sN%7O2S?8!#5_9?3!#5_T70!#5_J!tO%9!#5b$?:!#5b<?7!#5bFo!#5bO!tu5?:!#5b<!tP3!#5bRoO4O3S?;!#5b1?;!#5bCo!#5bF!#3i<!u]$!#3i?!sH0!#3i7!sH1y!sHC!#3i7!sH,!#3i@!y&%!+pe%?<!#3iH70!#3i-?<!#3i^!tw7!#3i-!|g%=!to&=!#3OD!sV$!%H{%?>Q?8O!#3,5?!$Br%?!%Q?4!|/%!~\M1!#A4B71O4S??O!#A4:?7!~SV1!~SL1!#A4&?@!~P>?!~PF!xe$!~PN!tr4?@!~P>?!~P`!y]$3S?A!~P3A!~PC!z?%O!~N@!#A2o!6u7$7!#A7+!6u7$7!6u7%6Q!#\D'!#3g72!#3gC3!#3gC3!#3gC3!#3gC3!#3gI3O4S?B!|}&B!#3gI3!#3g/B!#3g_3!#@RU!u+%CO3S?!$9u%?D!#4%D!sV$E!#4%%E!~r@!t-$!%?@F!s{%!+v$%?G!#@RH!v^$!#4tO4O4S?HO3S?I!u-@!sN$JO2S?K!#4}:!%?@U74!#4}K!tO$L!#5$%M!#5$=J!#5$F3!#5$P!tu4?M!#5$=J!#5$`3!#5$$N!#5$2N!#5$C3!#5$D!#3E=4!#3EC4!#3EC4!#3EC4!#3EI!x^$!%9:%?O!#3EI4!#3E/O!#3E_4!#@-A!|C$!%BK%?P!#3'D!sV$Q!#3'%QQ?KO!#@-6!%N/%?I!#@-4L!~8Q5!#@-C5O4S?!,Y8$!~/8J!~/V5!~/L5!#@-'!%JF=!tm$!~+D4!~+Q!tr4?!%JF=!tP3!~+S!'^P$?!%JF2?!%JFC!z?%O!~&>!#@+o!7/M$75p!#@1%7!7/M$7!7/M%6U!#@+'!#3C76!#3CC7!#3CC7!#3CC7!#3CI7O4S?U!|Y&U!#3CI7!#3C/U!#3C_7!#?bV!u+$VO3S?!%JL%?W!#3]D!sV$!&Zq%?X!~N@!t-$Y!yT'!#?b>!s{$!&Xw%?Z!#?bI7!#?bR8O4S?[O3S?\!u-@!sN$]O2S?^!#4Y:Y!#4YU8!#4YK!tO$_!#4\%`!#4\=]!#4\F7!#4\P!tu4?`!#4\=]!#4\`7!#4\$a!#4\2a!#4\C7!#4\B!~y>8!~yD8!~yD8!~yJ!x:$!$5h%?!$5hI78!~y0!$5h_!tw7!#?>/!{w$!$5h%?!$5hD!sV%!$5h%?dQ?^O!#?>6!&_Y%?\!#?>4_!}lQ9!#?>C9O4S?!$5h<?!%CEU!tD$!}cI9!#?>'!$5h=?!$5hF!xe$!}`N!tr4?!$5h=?!$5h`!y]$3S?!$5h2?!$5hC!z?%O!}^<!#?<o!7AY$79p!#?A&!7AY$7!7AY%6Y!$Qb'!~w8:!~wD;!~wD;!~wJ;O4S?!$6L%?h!~wJ;!~w0h!~w`;!#>rV!u+$iO3S?j!u1&j!#39D!sV$k!#39%k!~&@!t-$l!y2'!#>r>!s{$!%GO%?m!#>rI;!#>rR<O4S?nO3S?o!u-@!sN$pO2S?q!#45:l!#45U<!#45K!tO$r!#48%s!#48=p!#48F;!#48P!tu4?s!#48=p!#48`;!#48$t!#482t!#48C;!#48@!~U><!~UD<!~UJ!wn$!&VK%?u!~UJ<!~U0u!~U`<!#>NA!{S$!$6G%?v!~;E!sV$w!~;&wQ?qO!#>N6!%Me%?o!#>N4r!}HQ=!#>NC=O4S?xO!#>N;p!}?V=!}?L=!#>N'y!}<>x!}<G<!}<Q!tr4?y!}<>x!}<a<!}<%z!}<3z!}<D<!}<=!#>Lq!7S[$7=p!#>Q&!7S[$7!7S[%6]!#>L'!~S8>!~SD?!~SJ?O4S?{!{i&{!~SJ?!~S0{!~S`?!#>&V!u+$|O3S?!$4k%?}!~mE!sV$!6=j%?!%Fb?!t-$@0!xh'!#>&>|O3S@!$1[%@1!#>&I?!#>&R@O4S@2O3S@!#3f@!sN$4O2S@5!#3i9@!%;1U7@!#3iK!tO$6!#3l$@7!#3l<@4!#3lF?!#3lP!tu4@7!#3l<!tP3!#3lR?O4O3S@8!#3l1@8!#3lC?!#3l>!~1>@!~1J!wJ$!&Nb%@9!~1J@!~1/@9!~1`@!~1A!{/%:!to&:!}oD!sV%;!}o%@;Q@5!}M7@!'YY%@3!};4!zO%!||MA!#=^CAO4S@<O!#=^:@4!|sVA!|sLA!#=^&@=!|p><!|pG@!|pQ!tr4@=!|p><!|pa@!|p%>!|p3>!|pD@!|p;!#=\q!7eZ$7Ap!#=a&!7eZ$7!7eZ%6a!#=\&!~/9B!~/JCO4S@!%A:%@!%A:I7C!~/0!%A:_7C!#=:V!u+$@O3S@!%A:%@!%A:D!sV%!%A:%@!%A:?!t-%!%A:F!s{%!$-C%@!%A:I!v^$!#3<ODO4S@EO3S@!%A:?!sN%GO2S@!%A::@!%A:U7D!#3EK!tO$!%A:%@!%A:=@!%A:F!vF$!#3HM!tu4@!%A:=@!%A:`!zv$3S@!%A:2@!%A:C!{X%!#3H8!}eD!v~$!%@>%@L!}eJD!}e0L!}e`D!#<nA!zc$!%?U%@M!}KE!sV$N!}K&NQ@!%=d7@!%=d%@!%=d4@!%=dP7E!#<nCEO4S@OO!#<n;!%=dU!tD$!|OIE!#<n'P!|L>O!|LGD!|LQ!tr4@P!|L>O!|LaD!|L%Q!|L3Q!|LDD!|L9!#<lqL!#<l$Ep!#<q&B!#<l$D!#<l%e!$^@0!}c9FO4S@!-$L%@R!}cJG!}c/!s~9!sI$!}z^G!#<aVGO4S@SO3S@!%<X%@T!~<E!sV$!&Qi%@U!},@!t-$!7qA%Q!#<a?!s{$!$'B%@W!#<aIG!#<aRHO4S@XO3S@Y!u-@!sN$ZO2S@[!#38:V!#38UH!#38K!tO$\!#3;%]!#3;=!&LIF!vF$!#3;M!tu4@]!#3;=!&LI`!zv$3S@^!#3;2^!#3;CG!#3;:!}BAH!}BEH!}Bb!++&A!z@%!&It%@_!}$E!sV$`!}$&`Q@[!|^7@!%Cs%@!%Cs4!y`%!|5M!+'9C7IO4S@aO!#<>;Z!|+V!+'4K7!+'4'@b!|%>a!|%G!+'/P!tr5@b!|%>a!|%a!+&i$@c!|%3c!|%D!+&i7!#<<q!+&I$7Ip!#<A&!+&I$7!+&I%6!+&I$!}@?J!}@EJ!}@b!'zXV7KO4S@dO3S@e!|a&e!}ZE!sV$f!}Z&!&M}?!t-%!-s6,!#;\<!s{$!$&7%@h!#;\IK!#;\RLO4S@iO3S@j!u-@!sN$kO2S@l!~V;!&B+U7!'{9K!tO%m!~Y&n!~Y>k!~YG!'{9P!tu5@n!~Y>k!~Ya!'{9$@o!~Y3o!~YD!'{97!|2@!'s>A!y0%!%-9%@p!{pE!sV$q!{p&qQ@l!{N7@!$0B%@j!#:L4m!z}Q!'s>C7MO4S@rO!#:L;k!ztV!'s>K7!'s>'@!$-J=@r!zqG!'s>P!tr5@!$-J=!tP3!zqS!'s>$@!$-J2@!$-JD!'s>5!#:Jq!'rv$7Mp!#:O&!'rv$7!'rv%6m!#|+'!|08N!#9<VOO4S@uO3S@!$,X%@!$,XD!sV%!$,X%@w!{;@!t-$xO!#9<E!s{$!&E&%@y!#9<IO!#9<RPO4S@zO3S@{!u-@!sN$|O2S@}!}F;x!}FV!'jeK!tO%~!}I%A0!}I>|!}IG!'jeP!tu5A0!}I>|!}Ia!'je$A1!}I2A1!}ID!'je5!{f=!xd$A!sI$9QA2!{LE!sV$3!{L%A3Q@}!{&7@!$,;%@{!#8p4~!zYQ!'bqC7QO4SA!w`$!zP9|!zPV!'bqK7!'bq'A5!zM=!tm$!zMD!'bqP!tr5A5!zM=!tP3!zMS!'bq$A6!zM36!zMD!'bq3!#8nq!'bQ$7Qp!#8s&!'bQ$7!'bQ%71!#aP1!#8LDR!ub%!&H4%A7!{{D!sm9SO4SA8O3SA!&F]%A9!{-@!sV$:O!#8cD!s{%!6iT%A;!#8cIS!#8cRTO4SA<O3SA=!u-@!sN$>O2SA?!}9:A:!}9V!'[9K!tO%@!}<&A!}<>>!}<G!'[9P!tu5AA!}<>>!}<a!'[9$AB!}<3B!}<D!'[93!{4=!xb%!+We%ACQA?!zP7A!%8r%A=!z>4!wR%!z#M!'SWC7UO4SADO!#81:A>!yvV!'SWK7!'SW'AE!ys>D!ysG!'SWP!tr5AE!ys>D!ysa!'SW$AF!ys3F!ysD!'SW1!#8/q!'S7$7Up!#84&!'S7$7!'S7%75!#8/0!#7@EV!u`%!'Qz%AG!z:@!/0M$!#7:B!t79!'F+$A!'Qg%AH!#7QI!'KoR7!'8r$A!%3R@XO4SAJ!|S<7!tY<!|jU!'L$K!tc%K!|m&L!|m>!%3fG!'L$P!tu5AL!|m>!%3fa!xz&M!|m3M!|mD!'L$1!#703!%-{%A!%-{4!vx%!y^M!'CyC7YO4SAN!y[<AJ!yDV!'CyK7!'Cy'AO!yA>N!yAG!'CyP!tr5AO!yA>N!yAa!~,&P!yA3P!yAD!'Cy/!#7-q!'CY$7Yp!#73&!'CY$7!'CY%79!#7-&!#5xNZ!ua%!+]h%AQ!#5xIZ!#5xR[!{@D[O4SA!%7=<AR!{@V!';DK7\!{@+!%7==7!sa;SAT!{ZG!';[P!u45A!%7W=!tP3!{ZS!';[$A!+fg2A!+fgC7!';[/!wz1T!wzV!'2?K7!'2?'AV!wzS]O4SAW!wzG!'2YP!u45AV!wz>W!wza!'2Y$AX!wz3X!wzD!'2Y,!#4Tq!'29$7]p!#4Y&!'29$7!'29%7!'29%!#A+@^!#A+W_!yPL!'&N%2!yMS!-os%!yJC!'$5P7!'&+K7!9xj%2!yi=7s!t0=!z$^!'$k$AY!z$3Y!z$D!'$k,!vO=!&v$P7!&wtK7a!vOZa!vOc!&v^$AZ!vO3Z!vOD!&v^'!}Or!&v>$7ap!}T'!&v>$7!&v>%7!&v>$!wf9b!wfQc!wfLc!wfZc!wfc!&k8$A[!wf3[!wfD!&k8'!tEW!&_[$A!'b'2A!'b'C7!&_[%!y'r!&_;$7e!y0+!&_;$7!&_;%7!9uI%!u\R!1gv$!uY1!saJ!1[o%!v'B!&S4%!t/Wh!t/H!&N~%!w2o8!&GE$7i!w7+!&GE$7!&GE%7!9o|%!uFRj!uFHkO!9i-%h!0w6?7lp!73D&0p!6\O%3lp+03hp+03dp!7aS&Tp+03Pp+03Lp+03Hp+03!1>-%!#=qAmO!,gM/!sG%!u^$2!$Dj$?!s5%O1g04Y`SA]!sE&!#>28!-A?$3W!sB%f0O2SA^!,TR&p+047!uT&f0O1O3SA_O2i2|1!7Of$|!#K3&!#:9<mO4SA`!tzCQ!tu+!#5h8!tu%!th13!th0O2!t`5A`!vi&!#6;8n!#NC%!w9,!,AJ:7oO4SAaO!-p@&!t1&!tY+;Q1K!ta$Q9ZQAaO1!#6[+!t\,!tY?!vD$b!t\$SAc!sT+p+03n!&4=87!18=0p+03V!&P#8!sP6R!%s39!18j,p+03N!%ZT9!sM$SA!+oW%!uX,25QA!+x3%!sj+J!$l~9!t9%Ad!sf/!s[+!1:697!1BQ'!wx+!#ueE!s[&!x#$g062jSAep-0g064ISAf!sfDnO4SAg!v6/g!x]&7f0O2O3Q6ni2}3offi2~5bytesn011290!;e0%}2012~12}!ua+g065eSAh!t~:!v'0b!t<&2!#oM1gO3!tL$!sO+F!#ve1gO3!,_/3Abg067DSAi!vg27!|1<28O3SAjO1Q!vV$Q!vQF!|=$kO3SAlQ9P!uD0h!uD&8!vZ&2FQ9o!8/:%!#KkE8!&26%!#G8+!t$-28!{N-f!%+'$SAm!yAL!t'$!yA%SAn!t1&6n!x;AA!8ak$dQAeQAlg068cSAoQ28!,cr-!tI/Ak!zM'!#ZH'!s-'!s$/!#<+q5!#<+$np+07jp+07k!#<+$m!#<+%N!#PfFo!#9sKQ!#9n@81!#7w59!#9a1p!#7z6!#9\780O4SAq!#9\a82!tc66!#9\Dq!vR&!#8%781O4SA!%AS$SAs!#9bD82O4SAt!#9b;>!|O&6Q9ZQAt!#9bS!vJ%u!t_&v!|Q/41!#9b881!#983!1<\9!sP6!1<_981!#9b0!1<_9!sM%SAw!#9b6v!#9b1M!#9b8!t9&Aw!#9b7!1D39!~j'!t8%n!#5TM!x`%x!uS/j!wz&:!#9#'!#8oBQ!#8j780!#8j1e!t#&5!#8j1x!#8j2I!#8j1x!#8j6uQ!#8eH81!#8e'y!v7O!{@$zO3SA{!#8e2k!u?&;!v@%SA|Q!#8hR3!#8h;k!#8h'!#8[N3O4SA}!#8^'~!#8^J!0EZ&AeQA{Q!#8Y@z!#8YI!#5N:1O4SB0!#5Nb3!#5N+A_!#596B!y9'!#3X82!#GoK!vs$B1!#53;?!#B8&Q9ZQB1!#538As!xL/42!#4c92!#493Z!#4c92!#Gq6B!sP=!sM+R!#4c9!sM$SB2!#4c6s!#4c1N!#4c9!t9%B2!#4c7!1KA9!#6}+!#GG8Ax!z-'!}l+{QA|!#4>\1!#4>1f!#:;'!#4>0z!#4>2!#uK1!sG$!#4>3r!#4>J!-be'B3!#4>8A}O3SB4!#3|2l!t}&<!#EcY4!#3y;l!#3yW4!#EV+B5!#3vIB!zx'AeQB4!#3v,A~!#3\>!#E5q9O1!wO$!#E:'oO:!y7$!#E5%R!#dL<83O4!#4pb5!#4p,!#DeM!&1x+!#5/85O4SB!%G7$SB7!#55E6O4SB8!#55;B!#>F&Q9ZQB8!#CBT4O4SB!&P@$SB:!z0/45!#5]95!#533!1K>9!sP6!1KA985!#5]0!1KA9!sM%SB;!#5]5B:!#5]1Q!#5]9!t9%B;!#5]640!#5]94!#5],B5!#@1N!x`$<!uS/n!wz&>!#CBb4!#6&1i!t#&9!#6&0B<!#6&2M!#6&0!sG$!#6&2B9!#6&J5!#6&'=!v7O!{@$>O3SB?!#6D2o!u?&?!#CB%B@Q!#6GR7!#6G;o!#6GW7O4SBA!#6J'B!#6JJ=Q!#6J+?!#CB@B>!#CBEQ!#4%;5!#4%A6!#B2L!uc$C!#3{;C!#H%&Q9ZQBC!#3{8B7!|g06!#3S96!#3%3^!#3S96!#B\6B!sP=!sM+V!#3S9!sM$SBD!#3S67!#3S1R!#3S9!t9%BD!#3S7!$}^9!#5m+!#B28B<!#B22B?QB@!#3-\5!#3-1!#PK'!#3-1>!#3-2N!#3-1>!#3-66!#3-J!-o`'BE!#3-8BAO3SBF!~l240!t}&@!#B2Y8!~i;40!~iX8!#B2,G!~fK!2QK$!~f%F!~f-BB!~L=!#B0q=!#B0$6p!#B5%83!#B0$5!#B0%V!#B0=7!#3cA8O4SBH!#?,%I!#3iE9O4SBJ!#3i;E!xb&=Q9ZQBJ!#3i9I!x<09!#3i99!#3?3!1XJ9!sP6!1XM989!#3i0!1XM9!sM%SBK!#3i6I!#3i1U!#3i9!t9%BK!#3i74!#3i98!#@>-G!#=,N!w_$L!#c7-2!wR&B!#@>b8!#461m!xS+!#460L!#462Q!#461L!#466H!#46J!-p:&SBM!v7O:O4SBNO3SBO!#4P23!u?&C!#@>&P!#4SS;!#4S;3!#4SW;O4SBQ!#4V'R!#4VJM!#4V,O!#@>AN!#@>C!u?+!#3=9!z'$!,zx$SBT!um0:!~+::!}Z4b!~+::!#?A6B!sP=!sM+Z!~+:!sM$SBU!~+7T!~+2V!~+:!t9%BU!~+85!~+:9!#>oAL!#>o3OQBP!}_]9!}_2!#Kx'!}_2N!}_3R!}_2N!}_7S!}_K!-u;&SBV!#>o9QO3SBW!}E34!t}&D!#>oY<!}B<4!}BX<!#>o,X!}?KV!}?-W!#>o-R!|};!#>mqA!#>m$:p!#>r&7!#>m$9!#>m%Z!%Ei,!~<9!&AK&!va0<!~6:<!}d4!1hH9!sP6!1hK98<!~61!1hK98!7V4,!~30!uR?<O4SBYQ!$Y%%!t[/Y!~X:=!t[1!1f'9!sM%!~|8!%_'9!v-,25QBX!#:qN=O4SBZ!#>&-6!|I&F!#>&b<!#3I041!t#&A!#3I1Z!#3I2U!#3I1Z!#3I6Y!#3IJ!-zb&SB[!v7O>O4SB\O3SB]!#3c27!u?&G!#>&&^!#3fS?!#3f;7!#3fW?O4SB!0T5&SB`!#3iJ[!#3i,]!#>&A\!#>&A!|AF!z+$a!|A7Z!|A:>!|A1^!|A:>!|A<9!|A:=!#<?AZ!#<?3]QB^!{t]=!{t2!#Gy'!{t2\!{t3V!{t2\!{t7a!{tK!/#,&SBb!#<?9_O3SBc!{Z38!t}&H!#<?Y@!{W<8!{WX@!#<?,d!{TKb!{T-c!#<?-`!{:9!#<=qE!#<=$>p!#<B&;!#<=$=!#<=%^!$5E0!|Q9!&?a,!|N/\!|N:@!|N1!1s'9!sM%!|N8<!|N:@!#9i-d!#6XNAO4SBe!#9i-:!ys&J!#9ib@!|s25!t#&E!|s2e!|s3Y!|s2e!|s6!wV9@O4!}2KA!}2+f!vNOBO4SBgO3SBh!}L3!$IZ&K!#:$&i!}OTC!}O<;!}OXCO4SB!1Ju&SBk!}RKf!}R-h!#:$Ag!#:$?!u;0!75?98A!#8MAe!#8M3hQBi!zX]A!zX2!#BD'!zX2!$Gg3Z!zX2g!zXLA!zXM!/08&SBl!#8d9jO3SBm!z>3<!u<&L!#8dYD!z;<<!z;XD!#8d,!$GRJBl!z8-m!#8d-k!yv7!#8bq!<vf$8Bp!#8g&?!#8b$A!#8b%b!#My+p+04?!{5:C!#74-!$>WOEO4SBo!#74-!$CS&N!#74bD!{Z29!t#&I!{Z2o!{Z3]!{Z2o!{ZLD!{ZME!{Z+p!vNOFO4SBqO3SBr!{t3!$8w&O!#74&s!{wTG!{w<?!{wXGO4SBt!{z+u!{zKp!{z-r!#74Aq!#74=Q!#6`<o!#6`3rQBs!z+]E!z+2!#?;'!z+2q!z+3^!z+2q!z+LE!z+M!/7}&SBv!#6`9tO3SBw!yj3@!u<&P!#6`YH!yg<@!ygXHO4SB!$=H'!ydJv!yd-w!#6`-u!yJ5!#6^q!;-;$8Fp!#6c&!;-;$8!;-;%7f!#HB&Bu!w^:!$MK-4A!wU&Q!#5rbH!zl2=!t#&M!%GRE8IO4SBy!{-3a!{-2y!{-LH!{-MI!{-+zO1SB{!#67LJO4SB|O3SB}!{K3!$+|&S!{KZK!{K<C!{KXK!#?,'!{HKz!{H-}!#6-A|!#6-;QBzp!<95%7`!%/N+!0]Z<!vs%!1k+%B!1k+C!sU$C!w&%!9c1$!2%@&p!:of%C1!%N>$1~Q2IQC1O1SC2O2SC3!9bK84tQ1~!9a@%1~O2SC4QC1QC2!s:&C2O2O<p+02kO4QC3!9j[98OO!t4$5!:[<^8L!9`[%C!s'$!/;p%2IQC5O1SC8Q!9mb'C6O1SC9O2SC:O2SC;!uS9C5QC!:Z?&C8O2QC7QC:!9mbSC6QC!:Zr&C!:Zr%p!3uF%C!9p9:8P!v0%<!9me'8QO2SC=!uL,<O1SC>Q!9me,8QO1O2SC?O2SC@!uK:<QC>!t\'>O2QC=QC?!9meU8Q!tC,!9g2-!tS%!u[&5;O4QC@!9j718R!9mw2CA!9j72CB!9j7@8R!9mw&CC!9j7$CD!9j7$C!:]_9CBQC!:]NKCAQCC!9j7L8R!td-!v'/RO!9mwg7jO4QC!:^M28S!9mw2CF!vf4G!vfBS!9mw&CH!vf&I!vf&J!vf:GQCI!vfLFQCH!vfNS!td-!vf/SO!9mwg7lO4QCJ!9mw~!9mw/8V!#4B&K!%M,$!9l1$CK!wP$!9mw>8^!sW-!s6&!sY%!#7W'oO2SCL!s~0!xt$!9nDr8gO2SC!y%$!:A,/C!:A,%!9nG4hQ2UQ<4O2SCO!:7B+<4O2Q!0N'$<!&z}'SCP!s/'Q!:77/<4!:773CR!:77/<5O2SCS!se%!:77%CT!9om@!tj&9`O2SCU!tj,9`!tj+9a!tj,V!s/'W!tj09`!tj5X!tj09aO2SCY!tj1Zg01@]SC[Q!:;'%!#BL+1!1#+2aQ1KQ9]Q1vg01A[SC\!s['O2Q6!+;-,g01B8SC]!sE%Q4~Q79g01B_O2SC^!uJ&1vO!<+Z&6{Q29Q6z!sr&g01CESC_g01CaSC`!t4'SCaeQCaQC[!:AZ&!t{-!-OU$SCb!t~,V!t~'~QC\!:B5'CcO2Q2!12%-C]!sC%Q!tj,~!tj,f!s:$w!s:$O2QC_QC`!ss,deQCd!9tw6g01MiSCe!:<?'5!wr$mf=f0f!:t@&JQ6mQ!wY$12Jf>Q7:O1QCVf8!sR&B!sR374!sR&C!:<U$CfQ71f;!sU&H!sU36w!sU&I!t%%6tf>!sR&M!tU4S!sR&N!tU&PfA!sR&R!s~4q!sR&S!s~&kp!-?M%8ZO1!<%f29J!<%f6!9wj&8[O1Q2dp-0!s%/!#7:+!s%;3nQ7>g01EESCgg01F1SCh!:>1$FZSCiQ11Q4pO2SCjQ!s?$Q!s:&oO2SCkg03@hSCl!:z7$AQ!s|$!/ew%2SCm!sT'kO2SCnO3SCoO3O3g01HASCpO2!tO%QCg!t+%g06:B!s-&kQ11Q2UO2QCnO3!tL1mO2SCq!s:1jO2SCr!s4&2mQ4!:0R$CsO3O3O3Q!t=$!9{#%!s7$!:An+HmSCt!sq$!s+3g01IKSCuQ11O1f;!sA'!s6&3Q!:BM$9O2SCvO4O4f;!sC'!s2%!sv/!sk2!sa%6O2SCw!s]/!sk1!sm5!sc-2O2SCx!te44!sE&:O2SCy!sj6!sE%5O2SCzf;!s5&8O2SC{!sR-!s=%7O2SC|!ta1!uRD!s<3!sq%;O2SC}!uV67@!s|%Q!:F&+2[SC~!:#X7!s=9g01MESD0!:$38!:$J?!:F#$~O2SD1Q7J!:F$&8O2SD2O!:$[$O6Q22Q7EO!:%?B!:GK$YO2SD3!ss$K!|&%\HSD4Q11QD!sK+!=eo'!s++7O1O1SD5O1SD6O1SD7O1SD!$f9%!s]'!sW+GO1SD9O1!{M$D:O3!tz'8!tz+!va:!u9FD!uu$;Q7JQ!u{+SD<!t$Bg01IiSD=!wL\vO2Q7m!v@-!/ke$X!v7%>!ua%?!t^&g03NgSD@!s}7f=O6SDAO7!v&C!t{WD!ts$D;!tV&Q!tQ:>O6SDB!tQ~!y%,!v9'C!taB?O6SDD!ta~!ta'FQ1t!ta%E!taB@O6SDF!taDg01KWSDG!t}9<!tiB!{/%!yO'!uvE!zjAK!sz$CQDEO!~C$!~8%!#3>%UO2SDHQD;!}G+!}Ef!{q%32O1SDIO1O2Q7J!~o-6Q!#3;$!$X\$!tDfD:!~X0!u8j9O1SDKO2SDLQ7mg01LbSDM!t>$3Q!:Ul$!t=f!wM%pO2SDN!}^$L!s}J!#94VDE!vG0!#8v,!w=X2g01JMSDO!vT,DJO1SDP!xF5!|^:AO6SDQO8!s$=!:<H@i304__x2pB0130i314__x3!s4$1i324__x4!s4$2i334__x5!s4$3i344__x6!s4$4i354__x7!s4$5i364__x8!s4$6i374__x9!s4$7i385__x10!s5$8i39!s5$1!s5$9i3:4__!:$4$3:i3;4__!:$P$3;i3<4__p!tj%<i3=4__p!tj%=i3>4__p!tj%>!#G>SCbQCe!#k$-f1!#Lv'f;O2f6!#Li,!sG%!$:N+1JQ1v!sL$=!#i,%JQ28f:O2SDRf?!s:/<O2fA!s7/9O2SDSfCO2!0/6'f!1>}$SDT!s6'f?O3O!>=H+f?f;!#gG&f>!#mS+f>f:!s2,!tm%1Jf;Q2Lf:!:]_$!#bS$pf<!su'f!#sE%!ut+!/tX$@O2fM!#RS'!s+q12BpB113!s2$31!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0QCe!u;$!$h=99NO4SDUO1SDVQ70!v0%9ZQ!s9%!,=|?!sa%!3$B%9QDX!sf+!,b/7!sU%!/`^$QCcQDYQDWQDX!#qs89NO4Q2wQD!=,z$t!;]b%VfIftp+02\p+02`p+030p+034p+03Ufsp+06\p+083p+08;p+08?p+08dp,3HA0O!:F3$!:GI%i3?3HclpB213?i3@!:`n%4!s7$@i3A!s7&3!s7$Ai3B2zh!s2$Bi3C!sC&2!s7$!sx%O!sC%!s2$!:G?$N!s8-!:Gc$L!s8-!:H%$K!sy'D2H!#3E$Di3E2H!}s%!5kw$!:Hy=QCeei3F2H!u-%Fi3G2H!u%%Gi3H2H!tp%Hi3I2H1!s2$I!s`$H!s+$I!tR,!:IaL!uf%3Ap!vH&J!v'&5!s7$Ji3K!:cQ$6!s6$!t'%!:J<~!:J<Qi3L2L!v]$3Li3M3Hhv!s3$MpB0120QB{eQB{g01<@SDZ!#[g+C!'\S'!0<['3!#t?:!$f9$D!2//&!,N$78!&yn%3SD\O2f0g03RUQD[QD!2#T$O3O4!$s}9JO4fG!>I=$!%75`L!%SO5P!%SO9!t:cM!t:6Q!t:8!$%eq!&k_$8Mp+08I!v]%:!us$!$%e%mO!<0z$!uKWO!uK6S!uK2!s{TPO!%lZ/1!$%I/4T!t,'1O1O3!vJr!&];$8Q!vO+!&];$8!&];%81!$<i'!uDLR!uD1!$'g04W!uD'4O1O3fLf9!|j@!=Md&p+07k!#hz$!#=T&p+04`!$&S%X!$#D<!&Oj&3!#9:&!:]}$!#?5%!s^=UO4SD]!$#|$D]O!$#|B!&Rp$!$,TF!2V$'1!>R+$!sd$p+04_Q2H!$+TB!2NP$1O!:}X%Q!%4u;!t4$!t,0[!t,0!x&9!t,6!$:X8!$,J8!2c&+!$?4NW!$C>&9oQ1J!:yx$!t;FX!$T]$!$0+HX!$0++Q2!5zN'!$03,R!tF$f1O2SD!'>6$g01hWSD_!vb&Xf0Q2Hf2!>Wr&!3DJ$3^Q9P!u+&!&+s%!{X$2Q8!'fj%8<!~/$!#5A$gSD`!3D{S8Z!3D{&<>!wX$9!:}<%k!#dF&DaO!/D^$SDb!#H,+!uB$c!tk+!vqFZO4SDdO3SDeO2QDa!vQ'!s$%i3N2uapB013NO2i3O2b!%p^3113O!$8H/!zB+!#4u&!4@oI8VO4SDf!|5%Hg01jKSDgQ1!%~~5DfO3Q3n!x@$8!>YC+SDhO3!{2$!sU11dQ1?!=vl,!s=%O2SDiO1SDjg06H0SDk!y]:Q3WQDiQ3_!sf1f1!>\u$SDlO3!ul,!#5E'2!u>$Q!u9$f1Q!tj%SDmO!;0Z,3OpB112!1{r'!#88o!5u8$8Wp+08!#5o%:!w-$!#88%!$u,$3N!#4mBX!#4m5Wp+04a!#4mEY!#4mJY!#4m-Xp!5A'$!#4mCZ!#4m`Y!#4mADd!#4VV[O4SDn!#4YL[!#4YBUQ!#4P%Q!#4K'[!#4K7!#3rV]!#3r0!#3V$!#3LP]O4O3SDo!#3I5!#3C&!#3=LW!#3=QYO4SDp!#3=%Q!#38:pO3Q!~}=DjQ!~]9[O4Q!~>1Z!~>/!~+A!{Q;Z!{Q/Y!#>G4!{Q9[!{Q>De!{'?n!{'W\!#<[N\!{$CV!{$5\!{$l^!{$e^O4SDq!ug$!{$eX!{$RZO4SDr!{$Cr!{$Y\!{$4[!{$I!#:+q!5mC$8[p!#:1&!5mC$8!5mC%8;!%Gk=\!|?/[!#9q4!|?9]!|??o!|??q!|?W_!|?O_!|?CY!|?5_!|?la!|?e!5X|%!|<f[!|<R]O4SDs!|<Cs!|<Y_!|<4^!|<If1fC!#AW-\p!5??$!zdD^!zd'!<CZ$p+04c!x{$!tO+!xe$!smC`!#Ea$t!{V%012wf0!u0'@O1f;O6!sy,]!s@-!t&F_!tq'g04B=Q1dQ3\!#G5,1!3b<88`!sW$?=SDuO4!sV/fA!|3&DtO2O4SDvO3Q3]Q3\QDvg04CSSD!&I24!{2:`O6O3g06;T!sXLfAfFf=O9!tD-!$F`S`!<W#$g04P^SDx!}C$!<X;:8!+`x%012:SDy!t:TaO2O6SDzO3!t/'\f0!slTb!sl%{!sl,!tu$CM!ti'f1!%VM&!{=$9SD|O2g04Q7SD}!uWAf!uW,Q!t0/!tvWc!tv%~!tv2!t<-h!t<,!u&3f0O3i3P5lemm!#Qo$Pg04QhSE0!xW$yQDzO3p+05BO2QD|f0!zW0C!#7d2!{w9!2H}$2O4f1O2i3Q5HlivepB213Q!u$'!>H;0fBO!&[xH8!&``%O4!uh/!2e&$,5Hheap!$A%%8a!zF$QD{!;K;0+05KO8!#WT+1JQ8<!<NL%SE!:z_$gSE2g06>]SE3!tS'!#7'$D{O3O3!3u`'E2Q!sH4~O3O3Q!{Z&!sI8!xaSd!|[%SE4O3!u+$]Q3^f0!s~de!ya$E5O3SE6O3QE2f1O1SE7!{M0E8O2Q!{H&!uE%6!tUqf!tU%9O3SE:O3Q!tN1f0!{3%3PQE0!tP'4O3f0O2QE8!z`$!yb0!#;o,1!z|0F!yxI!-AR%O4SE;O3O1SE<Q1KQE<!#<5,1Q!sB$!sK$=g06@8SE>!u|1E5QE;f4O!-j?%!;,r&QE=O3!<V1&+06N!zm'e!xX$QE9!;;t1!$I&-p!4D0&lp!&Fg$O;!#_]22S!#_O,!;bT%!#_R'E?Q!w$$!z[,?!x+dg!z['@!y+qh!y+%AO3SEBO3QE?!z[%C!z[1D!z[0?Q!sR$!tUni!uU%O3Q!tH1!zU5?QE@!zU'D!zUNI!zUIh!zU,E!zU%F!zU$F!zU1E!zU'GQ!zP4AQEEf7!zP$!yC+!;5_&QE!3>F$!zi0G!zi$!yY%g06=8!#6p$,2AFp+08!zD$g!#7i&J!#7iJ!-/?%SEHp+05kf7O!>|e$9Q28!ss-!$/?'1K!t1/EHO2SEIQ2L!<_M,8lO2Q2{O2!uQ+EIQ1!11+<9p!10}3EJO1SEK!uy$g03TNSEL!t\0!s$%!tx4K!tx8K!v'Kj!#LX&SEM!uJ2m!uJ4MQ!to&Q!tj,K!tj'!#QGp9!5++$8k!xR%!z?$:!u#$!#QG%K!&hS&!v%,M!v%8N!v%Km!v%,N!v%190!v%4N!v%6N!v%+!#Bl>92!#Bl,1!>U-$\O1SEOf1!~}S90!#4T$P!#GR%!#@g+Q1aQ30O4SEQ!tJ/4O2SERO3SE!$c$&+05OQ1dQEOQ2O!tX&T!#4USn!tV%U!#yP$EOQ!sjVo!sj%VO3Q2D!sj&EO!v>%p-0f0Q6nQCei3R1ln10113R0002!&v~%00!$c{$5QC_QEPf0O6QCeQ2BQESf0O!;j=$!;SF&0O!#BG$IQ3\QEO!#DC8!#60-f1O3O!#R#-!s8%!#D4-97O2O3!xiA9!#GA/!vJ'3nQ3\f3f!se$!xoR6!#8n$!sp04f3!spV7!#MI'C6SEW!wG$O!wG+QEOf0f5f0!w@212|13R!w@&!tM%5f4!tMV8O2O6!w|$!uA$f4Q!#PsK98!uy$!u&%!x?%!u&%3\f0f7f1!u&E6f5!u&V9!u&$1!u&%3\f6!#S}D99O4QDu!%Qw&3\f7!s[F:!s[+!$+'$3\f8!s]F;!t:,4aQ!#UlF9<!sY&Q3\!wO&9!wON=!#Bi$X!#7>0_O1O2SEY!|uF2!|u42!|u3BO2SEZ!#5G'!#560CO2SE[O3pB112Ii3S3Op!#[S$!$qH'012|!uQ&8!uQN<O6!wD$EXQ4aQEO!saN>O6QEO!v21`O1O2!v/E!wxF@O4SE\!w{$SE]!v^3Q!s9$4QE[!vP:DO2SE^!vP'!vI'013RQ!wxG!toF?!yi&SE_!tl5_!tl%Z!za%!t1,E\O1!t,$!tO0f0!z[%!u#%!<|-&ap+03hO6!#;I5!sT%[O3f!$BN$I!#8E$!uW$Sf:f0O6!s>,3If9!s812H!#8y$2!#9''!s@/f:f!#7u&Hi3T2_H!sl$T!t2-!#3l$9f3f2!$#w$n2002!#4:$01020141129!s7&00QE!#<{%f0QEV!wy:3!$N}+!wp'UO1f0Q4~QEOQEVO2!ty'!sf8!$6<$,4HAl!#ja%!vI&!<~T&!%6F44!y=$!+DL%!%6F$E`O1SEaO2SEb!%6F>C4QE`QEa!%%p%Ea!%6;%3PO4QEb!%31/ERO2SEc!%6/^!uT$6O2SEdO2SE!0sL%2IQEcO1SEfQ!%6/'EdO1SEgO2SEhO2SEi!u<9EcQEf!u3'fO2QEeQEh!%6/SEdQEg!sm'g!%3R+IO4QEi!%6/995!#Ef$j!%6/'9!uQ$k!uL,jO1SElQ!%6/,96!#6n$mO2SEn!uK:jQEl!t\'lO2QEkQEm!%6/U96!tC,!%/B-!tS%!u['`O4QEn!%2G197!%6/2Eo!%2G2Ep!%2G@97!%6/&Eq!%2G$Er!%2G$Es!up:pQEr!u_KEoQEq!%2GL97!td-!v'/7O!%6/g8OO4QEs!vf38!%6/2Et!vf4u!vfB8!%6/&Ev!vf&w!vf&x!vf:uQEw!vfLtQEv!vfN8!td-!vf/8O!%6/g8QO4QEx!%6/~!%6//9;!#4B&y!%3q-EyO!%6/B9C!%6/09CO!%6/14!w{$z!s~0zO!%6/K!so%1p!#>H&{!so0{!so%!%6TL9M!#4_$|!sm0|O!%6Q8COQCQQCRQ!%57CCUQCWQCXQCZ!;~2:!t:%!uD+VO2O1!;~A0CVf9!%/[$E}Q71Q7=Q6tf@!s9&~QCPQCf!;~[-90O!;~[E!$jJXQ!;~m-SF0!$j8'F0!$i[BQ11Q9oQDc!#aG,Bf0!uu0`O2O1fK!#RV%!<#<,3!sq$!$^1%!$[[$!$[s$!<#H~!$\e5p!$\Z%!<A,%7!s6$Up!$\`~!$\`[pB213!<Ye&1k!w%%8m!{Q$F1eQF1!<$8%!'OnC91O4SF!/[,$!'OqQ!sa%3O2Q1!$RM%f0!$f_?2O4SF4O2SF5!#GT&!tu&3t!sj+!u%/f0!tfBF4O2Q!st/~!sh'UQF3O2SF6O2QF2p+06?O6!#_]G9!-8\%SF7f~fVO!#ST%11QF7QF6O3!~f/f1!}c%F8Q71!$or%!}PU!$~^9F0!$tD:3O6SF9!$w&x7I!%,}0F:!%0}JD2QDO!#3J-;!$uvDpB013:!vX'FQ9of1O!$pL&!&Vs$SF<!$pO2!we$=!#3t'!#3z'pB113!#e]&!$na:6O4SF>O1SF?!$my$F?!$lq&8LO!<K[$Ci3V6__sat!$iq$Vi3W!s6%!$iu$!~@$3V!%B:%!t9<!5Kc$2!#90/!yAaF;!%,CYF9!xeDDOg03NDSF@!x<$HQ15Q1zO1O3SFA!xC+!%0Q-!t:;;QFBO7SFC!xoR<>Q2Ff2Q29f1!/s],F=Q29f2!s8&SFD!xh>!#<g%!wX;7O4SFEO1SFFO2QFFf4!=|K$!xe&!xE%!xQ1F!xTC3O4O1SF!-;A%FG!u0'!xd;!s%%!%BJ0!%An&hO2SFH!s:1gO2SFI!s:'s!s='eO2SFJO3SFK!%B15!yj+!%><%xf!%?&&3O2SFLO4SFM!#>qf!%,f'!%E=$FN!y@+O!%26eFNQ7I!%26$!%0o+!t8&P!%,`I!|B\!#6|95O6SFQ!u4AFPQDOQ!|E+!ts-!{{%!|#J!#YF$1!|30!s%&J!#5_%!#:;%1Kf3f1O2f2O3!|?$Ff6Q29f4!zL$SFR!#wQ,f4O2QF!&QV'!s+8!%#-6!#u7-len0!$ET&p!#Uo$!$&s+94f7p+08Lp+08Mp,5H!sU$8!|s-Wi3X!#6P$!$y;$X!s<%!#yE+!#u<&9!s0$!|b&g07<7p,!>}p8!#w[$9gret_mret!#wg&!#xN&p+09<!tz$p+09!u+$2!t{$!#wh%Uf0p+08K!#?{$g07=]SFS!~V=5!~V%!#]Y&SFUQ11!@?j$g04bUSFVQ<1Q2L!t8$f!wM$!0Rw$g04cOSFXQ<!256996O4Q9c!#JQ$!#zg@!@5h&jQ3_Q2!~y$3_!@7_,g04h@SFY!t48f0O5SFZ!$FU$p+093g07>:!#AYB6O4O2Q9ZQF>O1f0O3SF[O3SF\O4QFWO4O3!v>$!vv&VO!@&Jkp+09=QFZQFWQF!6zK$!t5/!#DM,10!#vP$;Q!w]%F[!$I^+~Q1Ag01kFSF]!u<$EO1!$EpF9!'$;$1O3Q1Eg07?USF^!y6=8!y6%_!yz$!#}@$!{D%!s9,!#E/%S!s9,SF`QF!4lT'1J!z_%F_!sS,`!sP%!$ls$!z^?9!'hI%95O2SFaQ11!#:17!#:4?l!s+$mQFHO3SFb!s=&FIQ!#9p$cO3SFdQ!%V;5Q!#:d2fO2SFe!s^&fO3SFg!s^8!sU&iO2SFhQFg!#:x&!t,3bQFK!%VG5!%VK-Q!#;$D!%FA:!%H@U!#8A%!#;F&!#H4F!#:a'SFiO7!#B,;Q!srH!tG'!%GxF!%JpY!uVMFN!#;F:!t`u!vc,j!#=I:6O6!#<q5!#<oSB013;!|A3!~5'f1!#<}+f0f!%'0&f!%>2&0f2!}k&!#<v'3O2SFkQ29f3!#F['lQ2FQFkf6O2QFl!#=2L!s+$;!#LjA>O4SFmO1SFn!%;e&p+09:QFnO2!s0'f4f5f9f:!#=F&i3Y!%6O$3!%7z$Yi3Z!s7&!#M4$Z!s='[3z3!#M7$[i3\3H!s3&\QFDeQFD!#TN%Fa!vE+3QFaO3SFoeQFoQ!#6K>:!#6K$pp!#n1$!#6K,!s9+!#6K+!s9'SFqQFp!#6K06QFp!sS,q!sP%!#6KD;!tN%rp!$,p$Q!#6K9Q!#UWo;Q!#U</F;!#SUR<>f1!#K]$!$}E$!#S39f:!x|$f:f7O3!#C',Y!xM/!xF%!x?%i3]5heq_k!s5$]QFkg07@7!wS/Jf4!w0$SFseQFsg07@YQ!v^-Jf5!s2&SFteQFtQ4aQ10g07A;SFuQF]f6O1!#aw$Q7!yO%]!%/t;9<O4SFvO1O1SFw!#=^B<O4O2SFxO3SFyO2SFzO2Q1!&6}&!#|I$!v%%0126!tg'48TSF{!t`&FxO2QFw!s^1Q!u-%7O1f0O2!sj1!u8%!yx$Fv!#=-$8O2SF|!{s+6QF|O3SF}eQF}Q!=x^'!s}/Q!tN+!uXB!,~I%SF~!vT@=!{<$G0O1SG1O2SG2O2SG3O1SG4f7!%5m&QFSg049LSG5Q28f7O2SG6Q!s3$Q2L!to$~O1SG7!s:&G0O2SG!=7~$G9O2SG!yo$Q4!=k|E4}QG4QG:Q!=iRM52QG3!sZ$!#r/5g07AR!#r1+FSg07B2!vn'G6!t7$!t:-F]!t%/!tB$!uM%!$<c$0129SG;g04;0SG<f7f!=h4%!v5%=O<QG2QG9!tZ:49iSG>!t],!s@%!vi'!#i\$!t5&!=lo%SG?g04:ISG@QF~QG!=iK&G7O2QG1QG8!u8DG;QG<QG0QG!=ls&G0!=lU%BO!u9%!u/$6H!x7$!#Y:%G7O2g04;]SGAQ!1xF$FmO1SGB!#6}-28Q!s7$!y?%!xn&BO2SGCQGB!#6y+QG!-p'%!sO&!3cg&O2!s[&!zb<?O4SGDO1SGE!#6v$!t]%!z7%!{sH@!~M$GF!}I$!zZ$G!u93G!u93GO2SGHQGG!u9/G!u90H!u93!taNA!ta%I!ta$1!sj$!uP'f<!tk1f<O2SGJ!tm/!s9%Kf!4s?'1Jf<!tj0K!tj2f=!t0%F^!=6j%!#@D'0!#VC,FS!s5%SGLf0!t&-2f!%@c'QGL!#@V'FSf1f!#lo%!#=R>F!#3l$Mp!$;4$!uS,!s9,!tN'!s9,SGNQGM!#=R0BQGM!tW,N!sP%!#=RDG!#Lw&C!tz$!%}-X!#Kh,!%|l'k!s/'qQFJO3O3SGO!#KZ%SGP!#LH9rO2SGQ!s:1qO2SGR!#N32CkO3SGS!s=4!sZ%lO2SGTO3SGU!sH'r!#M3&h!#N~3IO3SGV!sF'eQFKO3SGWO3SGX!#MN&O3SGY!#N-9!tl,j!t^:nO2SGZO3SG[!sH'o!tg<GV!tP$!tH/\!tH:!w++GZ!s/'T!#PU$G]O3SG^!w8+_!sa&!wA5!w6+!u=+!#QU'GT!ts?!&$?&!ts'`!t;+a!xM:sO2SGb!tF3!#Rl+q!t=@!s8%e!tF2O3SGc!tH+d!wbEGZ!zO&!s[+e!v:'d!s/4a!s/3CgQG^!s^&f!t;4!xL'GU!t2&!sP&g!sP4!zx5qO3SGh!s^1i!tD-O!s:&j!ta'!s/+!sL'!t5+!th5!ut+!xJ,hQCn!u}0k!sd'k!vc<!sd,[QGT!sd0l!sd'!s/+e!u3-c!z}2G`!s7/!zS+!ze+CgQG\!sZ3Y!sZ2!#X%1!s$[!#l}2!s+/{f4!&/N,2!s='yf6!&+H/!s\2vf5!s\-3!s='}f7!&,s0!#YxpDA!#XZA!#m;$XO2SGm!#mL,8O2SGn!#V#&Go!#Yd<!t,F32O2SGpQ7mQ!sz+!s^A!tZ%Gp!#ZAN!#]0l!&+s%9O2SGqQ!%t}+sO2SGr!#]FMGq!#Zn+!tWWGr!vR$q!tAOr!vR|Fj!t|Bq!#`2/!ujZFPQ7m!%}S,DB!u@uDD!w>EJQ!%}s$!x{&5O2SGs!xx'!y1$tO3SGu!xPbu!ud1!teG2!xP|D!t|Ct!#dh1!xPYN!ujOt!ujT!yuDJQGm!tK'!#{RBj!t<`GsQ!&00'DH!yT'GO2SGvO3SGw!tUJ!}H;OQDQ!v/b!#~v'GnO3SGx!v=$!tf4Fi!&&jTp!#g72!%>|$!$zU$!&$x$!%u{$!%v5$!&&L$!&&D$!&&<$!#gg&B013<!s+$=!s+$!&%HT9PQ2Ff!5DL%f6f3!#Nk,:!#NQ$!s@&:!#M6%!#OV':f9!sE+1!sE%!s_&9f:O2SGy!sC+9!sb0Fk!s?&;!t=03Q28O2f>!sP,f@!sO'Q2Lf!&&I$Gz!#SN-z!#Qb,f!'40$SG{!sh-B!t9+6!t9-6!s]%!sP&!uX';O3!#S/%7O2SG!>Hy&<!&&a%;!%il&DRf!#U<+1Kf;!#So$!sK$=O2SG}!&&}':f;O3!$%S=!s+G!&&#~>!$4W$!#Y%;IO4SG~O1SH!$B0@IO4SH!#V|$!#XV$H0!s1+!#WsM!,x-%O1SH2!7RJ%!vf%!4RB$SH!wg%6Q!tb%4p+09E!#n-$Ef5f7f9f1QH2QH1QH4QH0fCf3f2f4f6f8f:f<f?fGp+02kfcO!$Hx$Ci3^2z!$H2$^i3_2H!s2%_i3`2z!%}~$`!s+$Di3a2z!%~H$a!s+$Ei3b2z!#o1$b!s+$Fi3c2z!#o2$c!s+$!$Iz$`!$7}$3]QFzg048kSH5Q11QFwQFxO3O6!#hl&|!s<$!#i#$FyO3O2g07BU!s<3!$D7&!%j6$5O2f6O3SH6eQH6!=pA+2!vC$7O2SH8!&^9+H7!w`,TQ2U!s7$SH9!#lB&SH:!s/';!&^D/H7!&^D3H<!&^D/!sk,!zu$>SH=QF8QH:!#4,;!#MQ2T!#OO3rO3SH>!s=3FhO3SH?!#N#+FJO3SH@!#Kj%!#Vv7!#Wq'n!s/'!#S?3FIQGWO3SHA!#L]'C!&Uv9!#Ln6|!#Ln2z!#L\4{f8!#L\0w!#LJF!#A4F!#<:&GsO3SHB!#</I!t$@!#{^$Gt!srg!#<=$GtQGrO3Q7mQ!$;}K!#ISE!t'&mQGn!&D]h!#M~%t!#?m`!v{C!#O^MnQ7mQ!xD+!#@ijD1!wR%!&Sn%!A>mj!s%:EJ!%7C2!s$SSHC!&L8h!#Mc%M!u~&7NO3SHD!t$3!#E4:0!zRDDOQ!$L+-2~O1!&Z$+7!#D]zQ!#6f:!#<4$7!#@3%4O2O3QG|Q!%^6$!&E5$HE!#Cu,3!s>%6!&Dd,9f:O3SH!,DJ+f8O2SHGQ1Jf!2>O%!#=I$O!$ja%f!>/y%H!,\v$f8Q2Lf9!&E7&2FQHGQ29f!#9,$!$D1?!#APg!'2|'GIO2SHH!%#V&!%ev$5E!#@h9AO4!#AU<AO4SHIO1Q1V!%Q:'Mf?fDfKf\f]p!@//%!+h|$nO@!#?Y&d!$EG$!#>S$d!s+$!$OR$d!v|+!$uX$!$EM%5I!vC&!%^j'5!>#t+p+05!>#t%GE!%5]'wfY!%,<,fZ!#>r&p+05!%=[-_O1QGB!s]$!$<mGeO3!$;66!$;0M!#Q<E!>+b&QF!&UTL!#Op<F!#Op-!#9CC!#:7,SHJO!$M5c!#Lq$!&0B$2!#Ja&!|O%3O2f4!|'%2f3!{i4!$Lh:!#I#>@O4SHKO1SHL!#I#?!-v:&HLp+05!%BG'aO1f1p+02b!%'s%Ci3e4Enxt!z]$eQ1J!yO-!yb$O2!$,i/G!/$y$9;O2SH!#vb'f9QHMO3SHNeQHN!#x2%!tv%Op+09!#zH/!s9,!#Fd$FS!s9,SHPQHO!#ws0<QHO!sS+HP!sP%!#ws-H!'S=$9=!#w\&Q1!#E`<HA!#kj$HQ!{k3FHQHA!#DAJ!$X1$4O2SHRf2QCw!#D9-zf3!#D3+SHSO4!$DM~!$DM1GsQDO!#?^KvQ7JQGs!#?^+!#^`:!$@~88O6SHT!t2Hn!#;e+!#]`gv!#F4l7IQGn!$[C$!$EM+!#3XH!#4x'PO3SHUQ7m!si,SHV!#>>i:!{;9!#ZJ'5!#=r,4f5!|N&f6!s9+3!|?&!s6%2f5!$6q'1K!s5$2f4O3!#=o%3!{>%Wf5!#=M9!#=/H!#4z$p+09?!$&Q<CO4SHXO1SHYO2QHYf!~$$?!$[%%f=!$[?+@O2SHZf2f3p+08WO:!#4o&f2z!$Zy$!$t]$I!s+$]!uB%!se,<O2f9!$\&'O2!vg0!$B$2!~H/!~>%!~+,[f1QFL!~1\HV!|<Bx!${g/O7SH\!zJ+H\!ycU!yH31JQD^f!#CM+2f3O2!$8]$Q!&CH+f2O!s?$Q1JQHW!&C?&!xn?f0Q!#BT0!$`4%,2BffHO!><B$C!t1&2S!#:1,!tY'!s9-!#CR&F!tF$!%]a+7C7Q2jQ!$^/-=f;O2SH]!#a&$!$^&>A!$^&,SH^!$]iDQ!$]d8Af;O5SH_!$]d+>!#Gc$`O4QH!&8C$Ha!$\]RHQH_QH]QH`O:SHb!{Y$!$\`%ag06mK!%`R,!$bG&,5Hnobs!$]x+?g04a;Q2f!s9'O3SHcQH^QHaQHbi3g1bn0113g!$zz&!t6-9D!}H$p+09!#e-$eQ1fQ1gp+094Q!B-#-p+093p!$c^&1Q!B,}&!|},>O2SHd!#`J$0p+08!u?$np+08mp!%ba&kp+08jp+08iQ!B,\&p!#=_&rQ1uQ1xQ1yQ1}Q2!sk$h!B&71Hd!y6$!%^$&fp!%kV'OOp+08cQ21p+08bQ2!t}$?Q!B&,,Q1eQ2EQ1CQ1!Ajo$dQ1ef1!uj%!A?H&1b2O2SHe!uu45!v4$!v#$!uu,HZO2SHf!tt3!s<$gO2SHh!u[+5OO!B0<&FSQHY!tm$O2SHi!uG%!vN8!vD0!sT$j!vG5!B,s,mQ1wQ1oO2Q!B1b%HkQHh!w7$!vm$!vX,!vN%e!um+eNO2SH!tD$dQ23f0!vX-!#Fa$SQ1Tf!?Gk$1V5SHmQ1!?F>i9>p!$j`&;p+09:p+099p+098p+097QHiO!6ir%4^!tT$!?I%+SHnQ2!@rm~!@rm-9Bf0Q!@ju,9C!@ju%g008]SHoQ!A=a0Q2sQ1VO4Q2OQ3^O1O3SH!yc$Af!-^i$g03eKSH!u3$!s=+4]!uZ$O2SH!5UE%!s$%i3h2m'pB013hO2i3i3m!Aym$!'Uw$ap+08Zp+08X!~$$!~-15!{74!{2%p+092!~-6!z'$s!~-%!s7$!~3B!zh0>!~-;i!|83s!~-'!zY-!zW$!z^%d!~-&c!~-&@!zT,!v`%D!u[06!}lCHfp!#4s'!uKAQ1qQ!|{7!uc%!|bA!u&%d!u&&A!u&,Q1eg06X\Q1T!#4;@!#4-5!{q%!u\&!wu4CO2SHt!#3h'!v~+t!~d%u!#45+R!sK+GN!xM%!v,8!x>0B!x>7QHkQHup!#8&5!u~%hQ!#3U$g!#3UAQ!#3PnAp+09?p!#3Z&!u4$!#3_,QGN!#3P&!#3>~!#3>3E!#3>1FO2SHv!@w8$HoQ!~s%D!~s&Q!~n+!s8%!~d1!~^'SHw!~Z%SHx!&2L$j2ms!s9$jg07Df!#>}+!v}%lo!#]m$!w,d!zU/!&%D&!2Cz79!<:XS9!<:X?9!<:X;!t8$!6qt'!&t489!<:^;!sd'!8c/99!<:A;!s_&4_!7wS?9C!7wS,p+04W!7wV6!s?&O3p!&pg$3HA0!s+$8p+07_fCp+080p!,_x%9FQHgp+09?QHZ!#?4$5OQ7pQH!&o>$4k!,a,8!u$'!8@Q'5?!#Gc9CO4Q1C!|/~!|/0C!|/2DO2OBSHy!{T%p!~-;p!#>g0p+096p!#8E0p!#8?I!#4m+p!#:,39Ap!3yx%5WfDp+08]p!5{,%4Gp+06YQ1C!~#,Bf0O3SHz!~#,Cf1O3!#3s~!#3s/p+09DQ1aQHvOBg07FO!tC~!s0$4H!si$4Hzrip+09F!s'+Ef3!%hF$9Gf0Q2Qg07H1!z-7!4:3$g07IS!sE:g07K5!sB:O2g07LW!sD8p!2Ql-9GQ4~Q!6uP,9GO2SH{O2O8O3g07N>Q1TQHp!&3W2g07Od!va5!wI9GO6O3SH|!ux&f2f1g07QCQ!&:u$3^g06ieSH}QHpQ8;Q2LQ8<Q8;!#l]'gQ3^!AcB'QE1Q!sQ%!>@\'1O3SH~Q2L!>@Z+1O3QH~!%ih+f!#\0'!&2H,!%m6'!&k{$!&:?&QDZ!#Ub+2!$gW$!&-&%!3M4%1V!s7&6n!#gF/!#[+8M!$^W&IO2SI!$`r'fGQI0O3SI1eQI1!%j[5bO2SI!#WQ&~Q2IQI2O1SI3O2SI4!%j[AI2QI!?6$&I3!%j[&nO4QI4!%g]:RO2O2SI!'yp_9OO2SI6O6O2SI7O2SI8O!%hD&I5O1SI9!%jj+I7O1SI:O2SI;O2SI!?1c9I5QI!'y+&I9O2QI8QI;!%jjSI7QI:!sm':!%h5+gO4QI<!v3;S!v3%=!%jj+TO2SI>!uL,=O1SI?!%jj/TO1O2SI@O2SIA!uK:=QI?!t\'?O2QI>QI@!%jjVT!tC,!%c}/!tS$!u[&6>O4QIA!%g&2U!%jj2IB!%g&2IC!%g&AU!%jj&ID!%g&$IE!%g&$IF!up:CQIE!u_KIBQID!%g&MU!td-!v'/UO!%jjhmO4QIF!vf3!Bh/2SI!?YB3I!?YBA9V!%jj&II!vf&J!vf&K!vf:HQI!?X7JQIGQII!vfNV!td-!vf/VO!%jjhoO4QIK!%jj~!%jj0Y!%jj%I!'xs/I!'xs%!%jj>a!%jj1aO!%jj152O2SIM!s~0!&>S$!'ysq9j!#4:$!'yp/I!yc%!$rx>hO4O1SIOp+09d!#z'-!s9,!#z''!s9+SIPQI!#z'1dQI!#z'+IP!sP%!$rxDi!#;G&eO!%1I$!%lA3H8QH;QH<QH=!%lMm!#=['_Q2Lf^f_!#=[2!s7$!%lZ0Q!%lS,Q!%lL'H:fF!%az$IQ!%lY/R!'sJ&!|],!s%%!#|M4Fc!$,/<!#q%%x!#|4+!'lv%3!#qD25!$Ao$5!$f}P!$8=E!%Uy+sO1SIRO2SIS!#y\fISQ7mQ!$964!$BRWNQ7mQ!tf+SIT!$CIe!'[}+!&#d$!t&'U!$;1+G!#|K]!$<6%PQ7IO3!$?8$!v',!$#@97O6SIV!$;R+!#|2]!#|+7J!%#9&Jf4Q2Lf3!?8t$I!?+c&pf5O2QG|!|Q,!sM$5f!$0#$2Lf6!$:J%f9!%WGS!#{s-!$1i%1VfjO2!#Z9,fifjfhp!#Qe&6!'T9%!#{=%!s+$Di3k!'PQ%!$QM$!%;,$J!s+$!Bi[$!>si$!%s_$L!vJ$!?7zC!sR$!$R]$!%tQal!tk&!$S-$!'V0$ki3m!s=&8!s7$mi3n3z!?9'$3ni3o3H!s3&o!s+$!%u'~!%u']!s+$]QC_O4!#NK1!#Mk+2f1O4SIXO3SIY!#N[-QIXO3QIYO2O3ei3p3Hx!#X%$!-9'$!?~'%!wi-12|!wi%12;12;!sF$J!&]zZH{O6O3!C&x$7QcQHpQH|O2eO8OHi3q3Hg!#m]$qi3r3WM!s3%ri3s3MU!s3%!#b6$hf?f>f5p+05Zp$1P!t~$6!yu%!sG$jQ1IQ!C$y%p+09EQ!+,k$!#y^$O2!#ikS!#Zk,!#ik5AO2SIZO!#ik2IZ!#>r$[!#ik+PO!#vz,!#=K;D!#=K&@O2SI\!#zk=!#j</@O!#j<9I[!#\C6!#j<$f!#j<%e!#j<~!#j<2?p!#_&?QI\!#j<0Hy!s+$z!#hc/B!#hc=!s-$if0O5g03`i!xw+F!xw&!#]1$!xwV!#`i,!xw6BO2SI]!xw5]!xw%^!xw,Q!xwHE!xw'!yx$_!#u\=!xw0A!xw<^p!#bA5!xw%g!xw&f!xw~!xw4@p!#e$?QI_!#p5~!#p5;D!#g+1E!AhD&!#e1'C!#p23C!zME1!C#I$EQ1e!z7$FQHxf0O1!#4Y-G!z`&!#c;$!#Ih%ef0O2SI`f2O5!st&!9p?&!sp+w!sl/H!sl&G!sq$O2QI`f3!sb,!%h<@?QHc!$4X/Af?O2SIa!$4XDE!%k\/!$4UYEf?O5SIb!$4U+Bf>O3SIcO4QI!9gH%!$4RPLQIbQIaQIcO:!$3M4DQ2of!:_'%!vk$!~qP!#4g-!~q5EO2SId!~q5!?GN$Ie!~q,T!~qHH!~q'DO2SI!AM^$!#mx8!~q0D!~q<ep!#nC5!~q%j!~q&i!~q~!~q4Cp!#|,&!~{$!#|22QIf!~q~!~q=G!~q2H!~q4F!~q4F!~q>!}d/J!}d&I!t#&QI`f5O5!#UU$!zJ52!zJ=!#6:-!zJ5FO2SIg!zJ5g!zJ%!$82,U!zJ/!$t~'SI!$82$!#u,8!z-0E!z-<hp!#@V5!z-%k!z-&j!z-~!z-4Dp+09Bp!z3;QIi!z-~!z-=H!z-2I!z-4G!z-4G!z-JK!z-&J!t#&!#5:&O2SIjf6O5!#8nQEfCO2SIk!#8nDI!#8nfIfCO5SIl!#8n+FfBO3SImO4QIk!#8nVPQIlQIkQIm!#8n6HQ2of!:UV$!}D54!}D=!#@b,!}D6HO2SIn!}D5n!}D%o!}D,W!#8hGK!#8h&GO2SIp!}`%!$#q7!}`0G!}`<op!#ED5!}`%m!}`&l!}`~!}`4Fp!$Ia0p!}j1QIp!}`~!}`=J!}`2K!}`4I!}`4I!}`?!yz55!yz=!#;a-!yz5IO2SIq!yz5q!yz%r!yz,X!yzHL!yz'!z{$!$B5%!$-r7!yz0H!yz<rp!$/=5!yz%n!yz&m!yz~!yz4Gp!#P+'p!z#6QIs!yz~!yz=K!yz2L!yz4J!yz4J!yz<!#8Z-O!#8Z%Np!&Zj$!z0'O2f:!#8WSIfGO2SIt!#8WDM!#8WfMfGO5SIu!#8W+JfFO3SIvO4QIt!#8WVTQIuQItQIv!#8W6LQ2of;O:!$-W+!}[-7!}[=!#?;,!}[6KO2SIw!}[5w!}[%x!}[,Z!}[/DV!uh$O2SIy!&$&%p!$9=5!}?0J!}?<xp!#CY5!}?$90!}?&o!}?~!}?4Ip!#Qu'p!}I6QIy!}?~!}?=M!}?2N!}?4L!}?4L!}?6!yM,8!yM=!#:{-!yM5LO2SIz!yM5z!yM%{!yM,[!#8&GO!#8&&!zN$|!yi%!$Wn8!yi/K!yi<{p!#JI5!yi%1!yi%90Q23f1!yi91!yisJp+09Hp!yn;QI|!$Z<01!$Z<+!yx~!yx3Nf1Q1aQI6!yn2Mf1!yn2!s8%!$Y\$1!ys0!#8-,S!#8-%Rp+09Q!#8-'9O2f>!#8-SMf!y2$}!#8-DQ!#8-fQfKO5SI~!#8-+NfJO3SJ0O4QI}!#8-VXQI~QI}QJ0!#8-6PQ2of?!#8--!vK$:!}Y=!#>_,!}Y6NO2SJ1!}Y4J!wt$SJ2!}Y,]!}YHQ!}Y'MO!$\]$!#de9!}V/M!}V;J!#J?7!}V%3!}V&2Q23f3!}V04a!$]A'!v/7!$kQ/!v/4OO2SJ3!v/53!v/%4!v/,^!v/HR!v/'!w0$5!v2%!$Y$8!v2/N!v2<4p!#FO5!v2%4!v2&3Q23f4!$^K/!#4c+5!#4crNp+09!}3$Kp!#Ta'p!#4w'!v<@S!v<'OO2OFO4SJ6!#54+5!#54~!#54;Rf5!#<-/S!#<-3Qf5!#5>1!s8%!#5>$5!#5<+SJ7!#5A0W!#5A%Vp+09UO2SJ8QIjfB!#5=SQf!zf$9!#5=DU!#5=fUfOO5SJ:!#5=+RfNO3SJ;O4QJ9!#5=V\QJ:QJ9QJ;!#5=6TQ2ofCO:SJ<!$+b-i3t3ms!$-E$t!{9,4!{9sMp!{4;p+09FQJ5!#<v04!zh~!zh=Qf4!zh0R!zh4Pf4!zh2!s8%!zh%4O!#Cu1J6QJ7!zn1J!7%^$!#6M=!#@3,!#6M5QO2SJ=!#6M4=!|-%>!#6M+`!#6MGT!#37&P!#9V&!#kJ8!#6J-P!#6J;!sX$!#Dj2!#6J$6!#6J%5Q23f6!$z{-!}e$!zV'f!9J>%f7!zBsPp!#RR'p!#6_5!vD@U!vD'Q!#6U$!zh,8!zh~!zh=Uf8!zh0V!zh4Tf8!zh2!s8%!zh%8!zf1!uA%9!uA~!uA=Vf9!uA0W!uA4Uf9!uA2!s8%!uA%9O!#G%5[!#8f%Zp!$Jk$!}&C!#4D,!}&6UO2SJ?!}&5?!}&%@!}&,d!}&HX!yd'T!}&'!#\h8!}&/T!}&<!$&/7!}&%:!}&&9Q23f:!}&0F!#;iSUfSO2SJA!#;iDY!#;ifYfSO5SJB!#;i+VfRO3SJCO4QJA!#;iV`QJBQJAQJC!#;i6XQ2ofG!#J$,!{|%;!{|~!{|=Yf<!{|0Z!{|4Xf<!{|2!s8%!{|%<!~=/!u&~!u&/Zf=!u&0[!u&4Yf=!u&2!s8%!u&%=!}~5_!}~&^p+09]!}~E!#8,,!}~6YO2SJD!}~5D!}~%E!}~,h!}~H\!}~'X!}~'!#Vi7!}~0X!}~<!sS$!#oH2!}~%>!}~&=Q23f>!}~0J!}~TYfWO2SJF!}~E]!}~g]fWO5SJG!}~,ZfVO3SJHO4QJF!}~WdQJGQJFQJH!}~7\Q2ofK!}~-!{e~!{e/\f?!{e0]!{e4\f@!{e2!s8%!{e%@!}g,!sX+]fA!sX2!s8%!sX%A!|=3c!|=&bp+09a!|=E!#[h$p+09P!|=6]O2SJI!|=5I!|=%J!|=,l!|=H`!|='\!|='!#RC7!|=0\!|=<!sX$!#`_2!|=%B!|=&AQ23fB!|=0N!|=T]f[O2SJK!|=Ea!|=gaf[O5SJL!|=,^fZO3SJMO4QJK!|=WhQJLQJKQJM!|=7`Q2ofO!|=-!z;+_fC!z;2`fD!z;+!9fn'!sD+afE!sD+E!zW1g!zW&fp!$b6&!zWA!#T~$p+09T!zW6aO2SJN!zW5N!zW%O!yU+60!zWHd!zW'`!zW'Pp+09!yb$!#9H/!zW-`!zW<!s]$!#RE2!zW%F!zW&EQ23fF!zW0R!zWTaf_O2SJP!zWEe!zWgef_O5SJQ!zW,bf^O3SJRO4QJP!zWWlQJQQJPQJR!zW7dQ2ofS!zW/!z#'cfG!z#+H!z#1j!z#&ip+09h!z#EYp+09Xp!#\9$!z#4dO2SJS!z#5!$y\$JT!z#,3!z#Hg!z#'c!z#'!s=$!#7,,p!#}6$!z#-c!z#<!ug$!#R&2!z#%I!z#&HQ23fI!z#0UO5g07SGp+09mp+09!sO$kp+09gp+09ff!zz$hp+09ep!#K]%69f6f2!%]G$6O!8S;$R!sh7!sc&O6Q2:!so/!$nX'!s\$n!sa1hf!u2$i!s\%!s2%p+0!6Dz$!{zPff!wy$U!{zEj!{zgjfdO5SJV!{z,gfcO3SJWO4QJU!{zV:1QJVQJUQJW!{z7iQ!D@p'!vh$:!s<$o!vr+jf!x~$k!vh%N!w$+iO3Q!DTE7!:bd/2GQ1TfQ!{K%2H!sd$O!CQt/2KQ!DSn1!sK%2SJ!A{#$!si&!|9,X!DSq+pB0121SJY!#{R+!/$s<9nO4O!'P{$!sP$!wN%!uS$!+x<+!+\R%2!'9T%!&72$2f0Q2!#Ri$!$SA%!uV1P!uV/k!uVGkO2SJZ!uV-P!uV,Z!uV3O!:fX&JY!z{RkfiO2SJ[!z{Eo!z{gofiO5SJ\!z{,lfhO3SJ]O4QJ[!z{W6QJ\QJ[QJ]!z{7nQ!DAx'!wV/S!wV/n!wVGnO2SJ^!wV-S!wV,^!wV,!t1,T!t1/o!t12!&Bo$Af1O2O1SJ_!t@7oO2SJ`!t@-T!t@,`O2f!/iw$!x]QofmO2SJ!$XqD:3!x]f:3fmO5SJ!$Xq+:0flO3SJcO4QJ!$XqV::QJbQJaQJ!$Xq6:2Q!DF5+!vR$V!wL-:1!wL49!~N$!wB4:2O2SJd!wB-W!wB,dO2f4!wB%!x>45O2!sw93O2SJe!sw-X!sw,eO2f5O4!x9Q:3fqO2SJf!x9E7!x9g7fqO5SJg!x9,4fpO3SJhO4QJf!x9W>QJgQJfQJh!x976Q!DIx'!wu,9!v|9!#wU$!vy'[!vy+!sG+6O2O2f8O4g01<[p+0:8f\!#T8&+01\!'ImF:!6yd$1SJip+01KQ1!#?{$J!so-]O1!B/[$f0O2SJ!17N%Jj!ta$!sL0!yJ'!tFF;O4O2SJkO1SJl!tP%!3M\%fJf1Q!,J&$!tX$Q2s!tM&1O2SJ!3MX%JnQ1!1VF$1Q6n!B1;%!tNN!'5}$JoO1SJp!sl$11!up4_!up+!|K$!6]X%Jq!up1_!'5i%!#:Y&;f!&8f&JoO2SJrg01?1SJsQJoO1!Dhx%!t5/^O1Q!uN/K!sB3!$:^%!&Yx8!%0B$HQ!%0/;H[f1QHSO4SJt!'=DYIV!%/sCDO!&GY&nQGvO3SJ!&f,,!%-,^Ju!&%X/!&+6`N!&C&+7I!&C&$J!&+D3!'mq9!&0$VJv!&K^0HTO7O6!%-]eB!'H}6!s%%2Ff5!'h5$H!1bj$!%-J%f5!%}6'!%-W$2!&Ap,1JQIWf4!%-Y$!'nR'!%-\X!s+$!'H}%!|M%3O2SJw!ALI&!{E-`O1QJwO!+~%3!}k9>!}k%xO2!si1!#mq$!t/$f1p+01Ip+08k!&'v+u2HxpB213uQC_O4g01NFQHp!}+$e!$NZ%u!w>$9!+x'&!#6J3JiO4g043Pf]!#5M1Jl!&<+;:;O4SJyO1SJzf0!@{j&!~{%kO2SJ{Q!#3~&!'8w>:<O4O1SJ!5i+%J|!'<:,;!%SS/JyO1!#;g$2SJ}!#Tg%1fuQJ}O3SJ~eQJ~!%S<45PO2SK!,b2%!%S<$K0O1SK1O2SK2!%S<AK0QK!%Fn&K1!%S<%4\O4QK2!%P/9:@O2O2SK3!%S<^:=!%Eu%K4O2SK!+j\%2IQK3O1SK6!%S9+K4O1SK7O2SK8O2SK9!uH9K3QK!'FM&K6O2QK5QK8!%S9SK4QK!'@Y&K7!%P\+UO4QK9!v0;A!v0%:!%S9':BO2SK;!uL,:O1SK<!%S9-:BO!wh$=O2SK>!uK::QK<!t\'<O2QK;QK=!%S9U:B!tC,!%LL-!tS%!u['lO4QK>!%OQ1:C!%S92K?!%OQ2K@!%OQ@:C!%S9&KA!%OQ$KB!%OQ$K!Aix8QK@QKB!u_KK?QKA!%OQL:C!td-!v'/CO!%S9g9[O4QKC!vf3D!%S92KD!vf4E!vfBD!%S9&KF!vf&G!vf&H!vf:EQKG!vfLDQKF!vfND!td-!vf/DO!%S9g9]O4QKH!%S9~!%S9/:G!#4B&I!%P~-K!-&&$!%S9>:O!%S90:O!sY'!#7L'`O2SKJ!s~0!+oc$!+>}MAfRO2SK!-Ot/K!-Ot%!%S[L:Y!#4\$!%Un/KL!u$/!0V'J:WO4O3O2SK!%Uc/KM!ss1!#>YA!,\R%SK!%U=/KN!sk0p+01SO2SK!w1/QK!w/%!%Ub=:ZO4O1SKPp+0:V!%Ub-!s9,1!%Ub&!s9+SKQQKP!%Ub/:VQKP!sS+K!~1$V!%UbD:[!#ig%:WO!%Ub~!%Ub3!#@#Dl!v8%R!#3m$K!'W4$!wwGlO4O2SKS!#Tr$!%VOJQ!%VH0:DO!-Jl+!#3o+!s%8!&qs2!'H@&!'F4'!&s1+!&r,&H>QH@O3SK!'Aa%SKU!&ri3KU!&r/O!%WH%:!s<;{O4f:!'@&/2!sm7!s+%v!sQ/!s2G!&sC4!s+$FL!sW3!t:5y!t-J:!ul>4QC|!sI%z!sP5w!s{=!'BJu!%V@8<O6!%WFA!-;',DKO1!#<`$VQ!'Bl+FQDP!s<%WO!&X0B!t9IIR!sv%XQ7mQ!s|+!scA!ta%KXO!&XOi!+3g+F!EJX$KY!tc%Z!t6$V!%]=g2QDOQKZ!#U?gP!'7s66QD7O1O2O3SK[!t5J!&qg<!-I'F!%^'HKW!&[P$!tcL!%aqE!-@=%L!-@=-SK\!t$C!%aRD!%`p-!v:<HJ!&tA4!'9z}!#X^?!s%2!'7+$!,'U$1f9!'7+/5f!'vk'f9!&]k$O2QH!'c4&:!sC+4!&tM%:O2SK!C~A&J!+96%f?!#=y'1Kf5!-;:,<!&uT$Jf9Q2Lf8!-:y0:O2QGJQ2FQDSQGyO!&tnV!#Z@H!'7F@!#Z^+!&m,=;7O4SK^O1SK_!&m,>!sN%!D-?$!'6#$!s[%ap+0;3O2fKp+022QK`Q!s:&!%cV,!#?3J;!05@&1QK_fLfkp+01np+026p!<mk%2Rp+09dp+09h!%dE%!%bj$!+Ye-!%d:\0!%d:tp!%d/,!s+$m!s+$n!s+$oi3v6cstr2!-5s$vi3w!+Z;$9!s6$wi3x!s6%!%d`$!#^<$!+ZQ~!+ZQc!s+$]!#EI+J!59{%JzQJ{O2O2eQJmQJsQJkO1!CEe$!$dV&!#_w23ng045;SKbg046XSKcQF]QJzO1SKd!&A-%KdQJl!~Y%OQKb!'&'%!#a1$]!#oA4!t\$!&A_$!s`'!#v,&!tQ$^!#kz13nQKbQ!tG&|O1SKe!tG'eQJp!tG:^!#lk5|!tG,!s`&!#vUR9fwO2SK!#vUE=!#vUf=fwO5SK!#vU,:fvO3SKhO4QK!#vUWDQKgQKfQK!#vU7<Q2of!=mP%!wS$`!#h01!wS/!#L8;!:Wq$1SKi!wo'iQ2HQJx!$/H$!wt6a!wt1aO1!t+=?!#M>$j!x;+F]QKj!#wIG!/k1$!tG&D!vq%6DQ1!''3+6M!''3$!tL<A!tL%k!''R+p+01!#iX-!E6N%]!''[,6L!uV1b!uV?!2ig&!,+I%!s`1cO1QKk!#Qq$!vY%df0!u~,!s{<!:Rt$!vBGB!vB'SKl!B#T+!v9$!%`H$!tD$c!vJ%!wG,k!t'HA!wG/Q!,lt$fdp+06NQKlO4SKmg03;L!s=-!#z$'Kl!sa$4f0O3QKm!+0>$!+-i&!#zGFC!#S-$nO1SKoO2SKp!vQ@CO4SKq!{/%rO!+1p3!#Va<DO4SKsO1!+28/!#nj&Kn!x'%!&pX1p!E;O$!#bA&!s<1f0!&pU,!wX&rQ2IQKpO1SKtQJsQKnO1O6!s}7e!s}8eO1QKt!s~-!tt0!vhBD!vh%uO!+k\J:!7`B%!u3%p+01CQ!$#I-Ku!{Y$1SKv!uC$u!+j/,Kv!t$@!/[~$3!u5O!t[$SKw!wP<h!vQ8h!wP8p!EMf$!uC/w!uC'x!uC$w!w`;g!t58gO1QKx!w`ZF!uQ%yO2SK!C4b&!t+0i!u;+!C4m/1Q!u91y!u9'{!u9$y!wV%!v/5QK!C5++!tvOG!tv%|!wI%!,;v7p!EBz$f0!,@W/:K!y^1V!u-1|!u-'}!u-$|!u-$!t,<iO1QK}!t-1J!ydSH!uA%~O2SL0!uD'!,Dc/p+01k!u>%!#iyQI!,J|$!ue,X!ue1~!ue&L1!ue$~!ue+!tN4jQL1!tOVH!,M?%!v-NI!v-$L2!xI%!-%27:J!0Iw&f!+y4E:!2ML%!+y1R:KO4SL3O!,>5/!C=C$W!ve0L!#dg$!vb$!s2$6!u,:I!0K~'2!$56LJ!#;:%2SL4O!ueGJ!ueZJ!#6b&1000!&U-D:JO4SL5O1SL6!#3A$2SL7!#Sv&p+01EQL7O3SL8eQL8!+DY0!#<dLK!x}%9!ux%:!#<a?!ww$;O1SL<O1SL=O2SL>O1SL?Q26Q!s@%@!'4k'!+;U-L:O1SLA!s:&L<O2SLBO2O2SLCQ!sZ$!+DEIL?QLC!+DEQL>!sZ$!#wO6!+Bd-G?QG@QL:QLA!wd&LAO2QL=QLB!+B<IL!s%$!sc&<!C/k&QL@QL@!s='@O2O<!$,o5_O2SLDO!$,o,LDO1SLEO2SLF!$,oALDQLE!t0'E!$,o&kO4QLF!$&e:!/Tw$LG!$,o_!/Tw&LHO2SLI!#[%%IQLGO1SLJ!$,o+LHO1SLKO2SLLO2SLM!uH9LGQLJ!u?'JO2QLIQLL!$,oSLHQL!C%c&LK!$':+dO4QLM!v0;!/Tw$LN!$,o+QO2SLO!uL,NO1SLP!$,o/!/Tw$L!sP$R!uK:NQLP!t\'PO2QLOQLQ!$,oVQ!tC,!$#&/!/Tw-7;O4QLR!$&/2!/Tw3LS!$&/2LT!$&/A!/Tw'L!C'e%L!C'e%L!C'e9LTQL!C'eKLSQL!C'eM:R!td-!v'/!/Twi9jO4QLW!vf3!/Tw3LX!vf4Y!vfB!/Tw'LZ!vf&[!vf&\!vf:YQL[!vfLXQLZ!vfNS!td-!vf/!/Twi9lO4QL\!$,o~!$,o0!/Tw&L]!$%3-L!-dL$!$+K&!#;aEW!#>X+!/U8-QL!/U6'!$-a<_!$-a1_O!$-a160O2SL!sM/QL!sK&!$-aNbO2SL`!sl0!,_k$!$-aNi!#5N$!&\x-QL!&\v/!$-aK!1a7%SLb!ss0bO!$,t2!u/$!Bl]/Lc!sK$!+Vf'!#?j8iO4O1SLd!+Tj1L!&\T+!#?J%dO2SLeQLd!#o\+QLd!#aP$!sO%L!-Q7%2!+V}C:!<$=$!+Vw7!y`Gk!y`'!+Vy%Lf!u53f!u53fO2SLgQLf!u5/f!u50gQ!+Vy;!#KE$S!tA&1!#q2$!+TN?:m!vw%h!y#&!tm,!s9,!tF%FS!s9,SLiQLh!$1p0!s8$!ts+i!sP%!$1pDn!$1p&jO!$1p~!$1p3!#LV$B!tg<;!@hC%!$1,XWO!/TsW!$1<5!+P\3!+Kr'!$1W=!'}T'FhQFHO!+J+/SLj!+LB&L!+Lw&L!+M$3!+P\-!$2S4!sz,!so&l!u-4!t}4!+Y#-G]!sf0!tK4!+UL'!+VL'!'~v'b!+R;'O3SLm!tN&n!tN4S!u6,!$4L$!sP&o!'k-;C!v6$!uk1!vg/!+$y&!sq+p!vS6Lm!sE+q!v{'!s/+!sW'!tS+!u-5!vD,n!+&?$Lr!vC1!w1/Lj!v]9jQ!s\,!+PRI!$79>!$4Q/<!s6:!'eS$<O2f<!$4H0!sX,!s^3{!sC%!$7qJ!sQ-!s2?!sa5}!saG!$8J>!t<P!s+%y!sO0!$7~%<!$7~$!s]2w!ta?!$7~sB!$4vL!$7f'LsQ!+L{e!$7F$!$`y+!sS@!tA%!$7FO!+MMp!,R%%M!u0$Z!v6-6QDI!v6'tO3SL!+MLaL!+ML1F:O!+Lz~!+Lz7Lt!w4$!$=#aKWQ!+LzLL!+Lzq!$>L'!$<g%LvQ7JQLs!$<glLv!$;Xaj!+LOd!$?5%!$=2a!ucC!$A}/!$D89B!,5l/!$=t\KWQFP!$=tQ!$=<q!+Ov8!$<~~39i3y5__x1!sY%!&ng$!+P1l!$=\'<!#Ff%:!,9I'!$=\$1!#Hx&f:!$=\'!sX%>!#lp'2Lf9f<O2SLw!#KS-!5=]%F<!s[-!+O[&=f8!t5-8!sP%D!;W{$!sH%<f=O3SLx!$>o%!/S]%!s3%6O2fD!sP+>QG}!$>v-=O2!+O&0>f9!$>v'?!$>v&<Q2Lf;!$>v0!2jR%28f?O2QLx!$>u[!$?/r!+OO$y!$?;-!s+$!+OUM;JO4SLyO1SL!6KR?!sN%!+SC$!$?M$!s[%|!,=a$!#QE%zO!+Oh4!#RGE;!#p['O1SL}fO!t5'L|p+0;FO2fO!$@V$EQL}QL{QLz!s?$!$@Y-L|fMfLfNfPfop+02Ap+02Gfup!<Bh%2ep+0:7p+0:;!$@/%!$>q$!&}N'z!&{J%!$=x$zpB!$@@7!BsO'!$@:Q!$@-jzi3{!tw%8!$@%${i3|3z!C71$3|i3}3H!s3&}i3~3z!C8W$3~i403H!s3%4!s`%!$@y%!s+$!/O]$w!s+$!$@[~!$@[i!+Sd'!~,%!#tk$L4!#t6%L5!#B@$O1QL6O3ei414Ok!Fm4$41i424How!ut$42i433IN!wL$43i442B!v/$44i454Dout!s4$5i463El!sA%6i475Hsep!s5%7!{N&!$?'%rQKoO3O2QH5!s6/6!ty,!#_j${!tn$26QKqO1O3SL~eQL~Q4a!,U7$U6SM!#7Q$AQ1hQ1@O1SM!,?t0KsO1O1SM2QKuO3SM3O4SM4Q1E!t9$E!$<U%F]p!Fav%0O3Q!sz+M!+Vz+!sF&!,@xD:EO4SM!v{$QKwO3O!t@$!$$Y%3R!u2%!t18f~O1QM!sW&7!tq+f0Q!se/~!se$7O2!u1+!s^%4O3g07UR!s~,!sx,5O6!w@&M2!tI0KuO!s^%V1!s;,!vJ%5!wT&E!t60f|O3Q2Hf}!wU$M8eQM8!#|_/M!2,e$:AO2SM!+d8'!v\$QM9O3SM:eQM:!#e=+~O2SM;!#c4-M;O1!$j&AGO4O1SM<p+0:C!#_8-!s9,!#_8'!s9+SM=QM<!#_80CQM!+<@+M=!sP%!#_8DH!tN%!$sC$O2SM?Q!+<07!#V41!,%1'!,mE'Fe!#Xq3sO3!#Yv'SM@!#Z^3M@!$fk<!%5sE!#LCO!%62BGnQ!+r?eGv!%5t0!tAF!+:e'!#LCd!+{M$n!#L3f!$a$$!%854!+GW$!'=cs!#DG$!/42%!-Zn$!#DG'4!,X;,3f4O3SMA!#DR,1f4O3QMAQ1J!+:V$!#BYW!,n/%!$/l'!s,$f1QL6!#7i'p+01CO!FS&%E!+hD$O!CK'$Ci482z0pB214!,Wq$!/h2$`!#:U&J!#3=$!#8\'}!#A7$!$1WEF!#ih&BO2SMB!#45-AQMBO3SMCeQMC!#s=-1@O2SMD!#48/D!#48&!~I+!#3q,!s9+!#3D%?QM>!#3d0DQM>!sF-!sV%!#3dDI!u4'!,Gw$!#KUA!#bx2!+f=4HQ!,?&$SME!#3T4E!$sAH!+=e$!#a^&!,4$?{!,4$2|!$pJ~!$pJ/;!$pJB!+g;$!+I/E!slAqQ7m!sl,!tAHq!#4_j!+I>%r!#4_f!#6K$!+jB+mO3SMF!t$g!+hO-FNQGv!+hOh!%Hm%vQGs!#Ww$!t|5!sf@!+K1$Gx!wS'!#W,~:!}oB!#7e$!$<2%f7!+KF'Q1Jf8f5!#7R'7f!#z&&!s6%2f!%d7&1f!7{A%f8O!+bq+3!$l`$7!s9,QHEQK]!+Ko'5f6O2SMGQ1K!t'$2SMH!$lXE!#T7Z!#8t&@p!%3a$!s,$f1QL3QL@QL!G@+%QL9!%G9/m!#9%$Fp+06Wf2f4p+01Jf:p+01fO!wj%C!#92=Q1Kp+06Rp+01AO2!$N>5!6bA$4aQ1E!#9_$1E!$YN%jp+06Tf0O4i493bufpB0149f4QDgQ1A!#JS/!<?x$1@O3!$Zr'!s=1O3SMIg07VO!sD86!tB&ip+06SQMIO4Q1Dg07W0SMJO1Q1C!yF$!%i/&D_f4f3f2!tY%f1f0!$[Z$!s@$5!sB%O4!s3&Q1Kf3!#</+2!#</$!%c%$!xF%SMK!s|/f1!sb%4!y\%2QJ_!%ds&!t-+!tH&2!Cf}%ML!sp%QML!sp&6!sN%!sp%6f5!'VD%IQ8?!tM$2!tM,g07Wo!tI'f0O5f1!#Uz/!s-%0i4:3bs!}'$4:i4;3b!&Pw$4!'Oy%!s+$=i4<4segs!s@$<Q1DQ!v_4MKpB114:!s+$;!{;$J!s+$=!s8$<f0Q1Tfkp+06U!xU0!+`N$1BO3SMM!xX0!s@/Nf!%Xj%!xB%!sn&MM!v%$!s8$!zU&U!#[A+MM!#@e%MNO!$l=%!sR%lp+06V!tT0!1F;$1CO3SMO!s{+!2:K%6!$U$,MO!s{&!tx/!sd,!sa+m!|m$!%e^$1E!$a[$!sA&np+06X!tM0!9GF$1E!sg-!2+Q%6Y!tJ,!sX/!4OB$1FO3!t^6!sC-!$g|$!#T=0!G-|%GO3!}P,qp+06[!Ced&3Rf1!u2&HO1f9!|[+pp+06Z!sA,O4f0i4=3Hb'pB214!#fs$T!y?$=!#]1<i4>4H!~]$214>pB!0/#&4>!}k1!t6%AO1O4g07YPp+0:Mp+0:Lp+0:Kp+0:Jp+0:I!#5Q$jp+0:Hp+0:EfGp!G00'p+06Tp!%GG$!$Zf-QL0p+0:Cp+0:Ap+0:@p+0:?p+0:>p+0:=p+0:<p+0::p+0:9p+0:8p+0:4p+0:3p+0:2p+0:1p!%xs&!%|b1kp+09jp+09ifv!$qu8D!yO%2SM!&,:D:H!$qxf!vq$CO5SM!&,=+:Ep!|x'RO4QM!&,@V:OQMQQMPQM!&,@3!+T}%WfLf!&;<$p+09`fPf~fxf{fCf?f>f0p+01Wfy!%ZC$Sp+01LfwQ1C!GddNHQ1I!%}L%^p+0:]p+0:\p+0:Xf!xL$YO6!%i='Q1aQ!%i$,31!#>J'BfCf1O1f~!0'a$!#=@,9!$t4%B!&XHq:Vp+0:!zd$!wl$!u9$Qp+0:!{[$Op+01V!&W|$GQ1TfC!%rF&!x2,Y!sJ%3O1!sL+DQ!%m0/!sR,Z!w3$!#A4%!#3A-XO1f\O3O4!&1g,:a!&1g$:`p+0:!-6P&!&1g9!G`N$!&1^4:[O2SM!&1^4M!&1^$MTfAf@!xw$=f<f;!&0m-:ZO!&0m9MTf:f9f8f7OOf6QHep+0:?Q23fE!&0^/5O5!%lt%!t]'1YO2SMU!s9$d!s?+!v?,!v'$ZO3O2SM!Dd}$!u>']O2SMWf0O2O3i4?1kpB014?!$r[%!DQ{$!sP%\O2SMX!$D-+!tA$!s'$Z!sQ$!tF$!$qq%!DR'$!sa+]!#ev$!s8,1Z!$Hf%M[!$q{2!s`$MX!sV%M!$#$$M\!uP+f0Q!sZ+!%aE&M\O2!sT$ZO1Q5>QMXQM!D|A$!t>$!u},\!u-%3SM]O2g04HF!s?2!,=r0QM!v<$^!vO0!u}$_QMUO2O3e!uB$!~@$!sa+!sV%M_!u]'!$y]+QMWp+01[O!$r4+!#;U,!zu-\O1f`O3SM`O!%z//!wm%!ur'!$wE/f_O2!sd&[O1O!$vL5!%vv+!uD-^O2SMa!tB%!zw$b!wV,!#Y5C!&H+&!v2%c!#Y5-[QMcO3SMdeQMd!$c`29M!u^,O2SMeO1SMfQMb!$bX79MO1SMg!s:%!tx&SMh!t}%i!s\%!$bZIMfQMi!$bZQMe!sZ$!$T:6!$bZ49MQM!-|<&Mg!wX+\O1QMh!$baH!sV$!s'$!sn%!wb'!$bg$MbQMb!t/'bO2!,~,$9!%VM+!tD$GA!vI&]!$Kl0!s9'!w'-!s9&SMj!s0%!#]/-1]!$Kt-Mj!$Kt1p+01^O!$Mi39N!$M:%Mk!$M:1!s7$!xO/MkO2SMlQMk!$$e,Mk!tD0l!$M:=fd!$M4Lf!#kR$mp+0:b!#`//!s9+!t@%FS!s9,SMnQMm!#`<0bQMm!tm,n!sP%!#`<D!&Bg&:!|6$1!$+q>!#`9:!,HA-!s/%GV!#lr,o!$HR9FhQFf!sB>d!#`|4o!$EH7!%|[6!#`[%z!,GsK!#`OP!,%4B!$=r-Gv!#]0%p!#`E`Mp!$=]~!$=]%!#bw89O6Q!,o<[!,E|$!,hq,!t29:O6!#b;c!,,K$!+-7'F!0gMi!+}4$!,Kah!,MT%n!#a-O!ye/FPQGx!uN+!#a9m!$8k0!~f>!#a0$!,,=&0Q2L!&$h$SMq!#6--q!#6-$AmO2!$7m'!;$i%f6f4!#rL-!sP$!,Zz/6Q2L!#r9$!#a-$MGf4!+1P$!sF%5!+1B$MH!$}|-!#a2a!$5w/f0Q!,\G%8p+01!7wv%!#861hO2O1SMr!'0h$f5QMr!sS$!#@W+f!,,S'f3f4f6f`p!#By&`O>!#a=+!,[`&i4@2z2pB214!$2C$H!s+$!,-c,!,[~,!#C$4[O1f_!#Gv$s!$,t%!s?16QMV!/O]&!#?K$Ms!#Bd/MVO2O3g07[?p+0:hp+0:g!u@$p+0:ep+0:dp+0:cp+0:bp+0:`fHp+0:ap+0:^!#FS+^!tE%3QM`!#>z&6mp!#Ik%2Cp!#PA&Zp!#Ml%:Xp+0:Wp!#Ne&U!H-%$!#L82a!w1$!H->'!#L;+f:f9p+0:Bf8p!#Ve90f7f5p!#Vi'f2p+02?fPp+0:7QDZ!x^,!DuT$!s0$!#<&<!>`C$2p+01Xp+01W!DA:$!&/$$:5f4f0f3p!#Wl0Oqi4A4Hrl!#Zi$Ai4B3HlN!s3$Bi4C3HA6pB014Ci4D3Hu!s3%Di4E3Hb!s3%Ei4F3FR!s3%Fi4G3K!sZ&Gi4H5Hinv!s5%Hi4I2c!s2%Ii4J3Fq!s3%Ji4K2!t%&Ki4L2u5!s2$Li4M2u!~m$4Mi4N2u3!s2$Ni4O2e7!s2$Oi4P2e!sb%Pi4Q2e!sb%Qi4R2e!sb%Ri4S2e!sb%Si4T2e!#d'$Ti4U2e!#d&$Ui4V2u!s>%Vi4W2u!s>%Wi4X2u0!s2$Xi4Y2m!t:%YOmi4Z3Hbw!vJ$Zi4[5Hop2k!s5$[i4\3Hkb!s3$\i4]2E!sN%]i4^4L!#^D&^!s+$>i4_4U!s:'_!|\$e!t3$_pB013T!+;mBi4`5Uou!-m3$4`i4a2Hu!sg$ai4b3Hrl!s3$b!sn?012Ii4c3Hba!sS$c!sSC!s+$1!sL+1!sL,!02z$i4d4HBA!tb%d!sz$di4e!x~$!vy%e!uNEf3HA!sS%fi4g3MI!s3%gi4h3WM!s3%h!uMEi3MU!sS%i!sS'1!sS<j4Hgf!sT%j!uU7!sT1k3ST!sS%k!sSEl3FR!sS%l!tV+!sS:f;!+:f+!sRCi4m2m!s~%m!wW=!sr2!xE>3t!sl?2125i4n4HA!G~T$4ni4o2c!tN%oOC!-^H$47i4p3Ha!{v%pi4q4Hop!x|%qi4r3Hnx!s3$ri4s2L!|+%si4t3Hkl!s3$ti4u3Hkh!s3$ui4v3Hk!$-^$vi4w4Hk3!st%!sa%9i4x1!s1%!s~%?QFSp+091QFTO2g07]3!s5,O6OBi4y4Hl!sk&yi4z4Hh!s4&zi4{4Hhv!t=%{!s+$6i4|5Hzacc!s5$|i4}5HAlo!#67$}i4~3INA!s3$~p!#j/'3S!y+?!#iy'5i504HseppB2150!s+,44i516Hbelo!uS$5!to$51i527!s<%!sS%!#=:$!$D^$2i534U!$D7%5!s:$53i543_!DYM$54i555Hm!sH$0155!zwCp!#440!u?83M!s+$ei565Eo!D#o%56i573Eo!s3%7!}_D582!sR&8!sR7!z@0593Ho!y@$59i5:2Hs!s2$:i5;2F8!sk$;i5<2F7!s2$<!}TD5=2F!}#$5=!sRE>2F5!sR$>!sRE?2F4!sR$?!sRE@2F3!sR$@!sREA2F2!sR$A!sREB2F!}W$5B!zNCi5C4Ok2!v$%Ci5D4Ok2!ub%D!x/EE4Ok2!ud%E!sTCpB0141!u2EF4Ok2!u`%F!sTEG4Ok2!ub%G!sT'!#67;5H4Ok2!{|%H!t&EI4Ok19!sT$I!sTEJ4Ok1!zH%J!sTEK4Ok1!zj%K!sTEL4Ok1!wj%L!sTEM4Ok1!x2%M!sTEN4Ok1!x2%N!sTEO4Ok1!zr%O!sTEP4Ok!$a:$5P!sTEQ4Ok!15e$5Q!sTER4Ok!16J$5R!sTES3Ok!x9%S!sSET3Ok!x8%T!sSEU3Ok!x7%U!sSEV3Ok!x6%V!sSEW3Ok!x5%W!sSEX3Ok!x4%X!sSEY3Ok!x3%Y!sSEZ3Ok!x2%Z!sSE[3Ok!x1%[!sS?!/kM'Ti5\3Hby!sY$\!t-E]4Hmok!sT$]!sTE^3Hz!t\%^!sSE_3Hz!yf%_!sSE`4Herr!sT$`!sTEa4Hfdn!sT$a!sTEb5Hwan!#=D$b!sUEc5Hsize!sU$c!sUCpB013!~tFd4H!D?}%5d!sTEe4Eai!uV%e!sTEf4Edi!vZ%f!sTEg4E!DAH%5g!yiBJp!yi&h3L!#6,%!#JMD5i4Hg!yi&i!t]Ej5Hfil!w4%!#JOD5k4Hrng!sT$!#JPD5l5Hdisj!sU$l!sUEm2Hz!sR$m!sREn4Hmem!sT$n!sTEo7Hfields!sW$o!sWEp3Hz!sS%p!sSEq2GH!sR$q!sR'1!zm>2h!sx7!#LT-!s+$i!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sLHx!sLHy!sL?!#Kj$r6Henvs!#O=$ri5s4STKf!s4$s!#;:&215si5t4LOW'!s4$ti5u3STK!s3$u!s+%i5v2M!sS%vi5w3HbdpB015wi5x3Hc!#7>$!u,,!#51;y4Hcl!#;G$y!sTCpB013!#BVEz3H!#OU%z!sSE{5Henv!s5$5{!sU'!~K7!#KR$|2LK!sR$|i5}2LV!s2$}!u^E~2CR!sR$~!taD603VS!s3$60!sSE13SP!sS%!#L$D623FRS!sS$2!sSE34ART'!sT$3!sTCpB013!#P]D644Hr!#:h$64!sTE52Hm!sR$!#UhCi663Her!sS$6!sSE73Hg!za$67!sSE83Hf!t$%8!sSE94Henv!sT$9!ydC!vS$Ti6:!}K$E!x4%:!t2?!zB$6;3Lcw!sS$;i6<5Lcse!{U$6<!zFD6=6Labove!sV$=!sVE>5Lmo!DZc$6>!sUE?6Ltrans!sV$?!sVE@5Lrefl!sU$@!sUEA4Lloc!sT$A!sTEB4Lp!#Z]$6B!sTEC5Lpush!sU$C!xWED4Lown!sT$D!sTEE5Lper!{3%E!sUEF5Ls!xC'!#VaD6G4Lst!|d%G!sTEH3Lmi!sS$H!z&EI3HA!v2%Ii6J3LRT!s3$J!vnEK3LOW!sS$!#V=D6L5USP!#G7$6!#V>D6M3SPH!sS$!#JGD6N2LO!sR$!#V;D6O3LO!#5w$!#V:'!#8Z;6P2HU!sR$Pi6Q5HrngE!s5$Q!v;ER5Hacc!sU%R!sUES6Hhome!sV%S!sVET4Hcl!sT%T!sTEU4HBf!xS%U!sTEV4HB!$:]$6V!yVBJi6W4HBA!s4$6Wi6X2Hb!s2$Xi6Y3Hf!~%%Yi6Z5Hfro!|-%Zi6[5Hused!s5$[!tG$3i6\4Hac!sX%\i6]2H!#3=$]i6^2H!u5%^i6_2HA!s2$_i6`3HFD!s3$`i6a3H!,'<$6ai6b2FR!s2$bi6c4Hi!#7Y%ci6d3Hb4!s3$di6e3Hb3!s3$ei6f3Hb2!s3$fi6g3Hb1!s3$gi6h2!#A#$6hi6i2!uL&ii6j1F!s1$ji6k2t!{D%ki6l2t5!s2$li6m2t!t<%mi6n2t!t;%ni6o3!1kM%6oi6p2a7!s2$pi6q2a!so%qi6r2a!so%ri6s2a!so%si6t2a!so%ti6u2a!u'%ui6v2a!u&%vi6w2a!t-%wi6x2t!sJ%xi6y2t!sJ%yi6z2t!sJ%zi6{3xra!s3${i6|3j5!tT%|i6}3w48!s3$}i6~3w4!sZ%~i703w!$/o$70i713w!#e_$71i723w!~L%72i732j!sf$73i742j!se$74i754left!s4$5i763!xl&7!#t4$=i772!Dne$77i781g!s1$8i793mo!xX$79i7:3P!xe%7:i7;3Σ!s3%;i7<3lvs!s3$<i7=3cr!s3%=i7>2IH!s2$>!t8$6o").
Qed.

(** The copy loop, any fuel. *)
Theorem grA_loop : forall n, grML n.
Proof.
  induction n as [|n IH].
  { intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10
           t3 t4 t5 t6 F fc cf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
    cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. }
  intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10
         t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hl Hacc HBA Hused Hfrom Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  2: { exact (grA_arm_cpy n IH crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2
                a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Nh0 Hl Hacc HBA Hused
                Hfrom Hfc). }
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (_ & _ & _ & Her & Hm & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hl31 : 0 < left < 2 ^ 31) by (clear - Hl Hacc Hzacc Hlen0; lia).
  assert (Hzl : zlen acc <= len0) by (clear - Hacc Hl; lia).
  (* L's head: n stored at sp + 132, then LE *)
  eapply (grB_head crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
            a7 x10 t3 t4 t5 t6 F fc cf _ _ Hinv FR HM' HA Eh0 Hl31 HBA).
  intros m1 a1' c1 Hinv1 FR1 HBA1 HA1.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbe : crs + cr_of FGz_error <= cr_of FGz_read) by (clear - Hb1 Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
       exact (grA_arm_end (S n) crs lvs Σ' PM' mo' g st m1 acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1' a2
                a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 F fc c1 Hbe Hble Hinv1 FR1 HM' HFD HA1 Eh0 He Hl31 Hzl HBA1 Hused Hfrom
                Hfc). }
  destruct (Z.eq_dec (g_how g) LOOK) as [Ehl|Nhl].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m1 acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1' a2 a3 a4
             a5 a6 a7 x10 t3 t4 t5 t6 F fc c1 Hb1 Hb3 Hinv1 FR1 HM' HFD HA1 Eh0 He0 (or_introl Ehl) Hl31 Hzl HBA1 Hused
             Hfrom Hfc). }
  destruct (Z_lt_le_dec left (g_size g * 2)) as [Hsm|Hbg].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m1 acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1' a2 a3 a4
             a5 a6 a7 x10 t3 t4 t5 t6 F fc c1 Hb1 Hb3 Hinv1 FR1 HM' HFD HA1 Eh0 He0 (or_intror Hsm) Hl31 Hzl HBA1 Hused
             Hfrom Hfc). }
  assert (Ehg : g_how g = GZIP) by (destruct Ehow as [E|(E & _)]; [exfalso; exact (Nhl E)| exact E]).
  exact (grA_arm_decomp n crs lvs Σ' PM' mo' g st m1 acc left j0 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a1' a2 a3 a4
           a5 a6 a7 x10 t3 t4 t5 t6 F fc c1 Hb2 Hb4 Hinv1 FR1 HM' HFD HA1 Eh0 He0 Ehg Hbg Hl31 Hacc HBA1 Hused Hfrom
           Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* The set-up, the entry (gz_skip a call)                                    *)
(* ------------------------------------------------------------------------- *)

Local Notation frE := (grB_frE ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** S: the copy loop's set-up (writes inside the frame), to its head L with nothing delivered. *)
Lemma grA_setup : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config) {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  grI crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -240) (frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132) ->
  mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz len0) x4 x5 x6
                 (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_S) fc None m (seg_rom bsegs))) cf ->
  grBA m g [] ->
  (forall (m1 : mem) (k0 k8 : list byte) (v16 v24 v32 v40 v48 : word) (k56 : list byte)
          (xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x10' t3' t4' t5' t6' : word) (c1 : config),
     grI crs lvs Σ' st m1 g -> rw_cells bsegs m1 (usp + -240) (frM k0 k8 v16 v24 v32 v40 v48 k56) -> grBA m1 g [] ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x10' t3' t4' t5' t6' (Bf + zlen (@nil Z))
                    len0 (zlen (@nil Z)))
                F (wz GRB_L) fc None m1 (seg_rom bsegs))) c1 ->
     implMA act st Q c1) ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 F fc cf T act Q Hinv FR HM' HA HBA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as STKf. unfold grB_frE in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -240 + Z.of_nat 240) with usp in STKf by lia.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-.
    first [eapply (grB_ws RT AF) with (P := fun m' => gzh st m' A (Some g))
          | eapply (grB_ws RT) with (P := fun m' => gzh st m' A (Some g))
          | eapply grB_ws with (P := fun m' => gzh st m' A (Some g))];
      first [exact ART' | exact LOW' | exact FR | exact STK | exact MI | exact Hgf
            | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | (intros m' MU' WM' Hg';
               apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hg'
                        (proj1 (pf_api_read g Her Hm g eq_refl)));
               apply (disj_all_keeps bsegs _ _ m m' MU' WM'); unfold disj_all; refine (Forall_impl _ _ Hbelow);
               intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I])
            | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HMs & HA1). clear HA1x.
  destruct HMs as (xra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & x101 & t31 & t41 & t51 &
                   t61 & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR1 & ST1 & Hgf1 & MU1 & WM1 & MI1).
  destruct (grK_frw crs lvs Σ' st m m1 g [] Hinv STKf MU1 WM1 MI1 HBA) as [Hinv1 HBA1].
  replace (wz Bf) with (wz (Bf + zlen (@nil Z))) in HA1 by (f_equal; unfold zlen; cbn; lia).
  exact (HK m1 k0 k8 v16 v24 v32 v40 v48 k56 xra1 t01 t11 t21 a01 a11 a21 a31 a41 a51 a61 a71 x101 t31 t41 t51 t61 c1
           Hinv1 FR1 HBA1 HA1).
Qed.

(** From S, nothing delivered: the copy loop. *)
Lemma grA_s_loop : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells bsegs m (usp + -240) (frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz len0) x4 x5 x6
                 (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_S) fc None m (seg_rom bsegs))) cf ->
  grBA m g [] -> gz_used g <= gz_used g0 -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel g len0 []) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM'
         HFD HA HBA Hused Hfrom Hfc.
  eapply (grA_setup crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6
            j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 F fc cf _ _ Hinv FR HM' HA HBA).
  intros m1 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x10' t3' t4' t5' t6' c1
         Hinv1 FR1 HBA1 HA1.
  exact (grA_loop gfuel crs lvs Σ' PM' mo' g st m1 [] len0 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3'
           a4' a5' a6' a7' x10' t3' t4' t5' t6' F fc c1 Hb1 Hb2 Hb3 Hb4 Hinv1 FR1 HM' HFD HA1 (proj1 Hlen0)
           (Z.add_0_l len0) HBA1 ltac:(change (zlen (@nil Z)) with 0; rewrite Z.add_0_r; exact Hused) Hfrom Hfc).
Qed.

Lemma grA_entry_inv : forall m1, munch [(usp - 240, usp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  grI 0 0 Σ sE m1 g0.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readBK ()) [] "#%wlp%1p%2p%3p%4p%5p%6p'2p'3g002HS10g002kS11g003IS12Q!s%1g003nS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g004SS1:Q10Q11Q15!sH%;O1pB1000g008]g00:9S1<g00:YS1=g0000S1>Q1>O2S1?g00;9S1@Q!s9$g00MPS1Ag01>GS1BQ18p,2spO2S1Cg00=SS1D!t|2>1S1EQ!s%&!u,&FO1S1GO1!s$%S1HO1S1IO2S1JQ1CO4g00>VS1KQ1?O1S1LO3S1Mp,2mEf0O3g03eKg00IUS1N!s<%1O3g02oaQ1Nf2O2g02_1S1OQ!sF$Stp,3ptrp,2DSp,2ISp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'2sE!tQ$!sy&g00;Y!t=52g0O!wr$Pg02YSg0055!sL3O3S1Q!sQ%2S1ROBg02`P!sL3Q1RO4S1Sg02e1!uS:6rd_eofQ1R!tn$O7S1Tg020Cg00G`S1Ug00QWS1VQ!wt1!s%^E!s%:!sA>!s%+GO1S1WO1S1X!y%'!s$oS1Yp,2loO2S1ZQ1UQ1V!s6$Q1JO2S1[!s9%g00=6S1\Q1C!v4$6O1S1]!ya$24S1^O2S1_Q!vY$?6S1`!{t%gaS1a!sY$]O2S1bg00CGS1cO3S1d!t#%Q1Ag023Vp,2RTp,2ΣO2S1eg0254O2!th+f!sT'\!s9$g026UO2!tr&gg00e7S1hQ1\Q1P!w}1W!ua+2g00eSS1i!sG'!|}&j!s6$!w]23!vB1kO2S1lO2S1mO2S1nO2S1!tg$!~;$qO2S1rO2!ts$ZQ1rg0072S1sQ1cg01GbS1t!uR$!z/$f8!{,%6f0!sT%!s]$[Q1qQ!sX$Q!sS0<!sS-!sJ%UQ1_Q1p!sS7@!sS-!sJ%UQ1dQ1o!sS7D!sS-!sJ%UQ1fQ1n!sS7H!sS-!sJ%UQ1gQ1m!sS7L!sS-gQ1mp,5Hlawsg0285!#3|3Cl!#3w+envp,5framep,6clientO8!yo$29W!sa83envO5S1u!sL%;<!sL@v!sL%<]!tR@O5S1w!sP%>D!ss:4S1x!sI%?f!uJKO7S1y!s[%AM!s[CO6S1z!sS%Bo!uK@{!sL%DP!sL<!tO+6S1|!sT%F9!sQ&!sK$!sE&3S1}!sE%Ga!sE9~!sE%IJ!sE820!sE%K2!sE91!sE%L[!vMB!xi'6S22g02NC!uPD!sZ,7S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?!{87Q!{8-uQ2?!{e$vQ2>!sS7U!sS-!sJ%UQ1wQ2=!sS7Y!sS-!sJ%UQ1xQ2<!sS7]!sS-!sJ%UQ1yQ2;!sS7a!sS-!sJ%UQ1zQ2:!sS7e!sS-!sJ%UQ1{Q29!sS7i!sS-!sJ%UQ1|Q28!sS7m!sS-!sJ%UQ1}Q27!sS7q!sS-!sJ%UQ1~Q26!sS7u!sS-!sJ%UQ20Q25!sS7y!sS,!sJ&UQ21Q24!sS7}!sS-!sJ%UQ22Q23!sS6p+01B!sV-2Q23p,5HenvEg02VOS2@!{TB7cl_livep,9cl_!{5$s!#;W+p,1c!t8%,2mEg02X2!#@c4!#B[4Q1RO6S2Ap,2spp,2tp!#<<$@Q1U!tG'!t#/Q!sQ57S2B!wH$`Q19!s>$g01aLS2CQ18g02Z5O2O3S2D!~4%[WS2EQ1=!tl%!#GJ$2FQ2Fg01j4Q1?Q!#GP&!#D='2\8S2G!sW+f0O3O1g02\US2H!s=14g00c0!#>f/2IO3i202pnpB0120Q2AO3S2J!t]%]2S2KQ1?!v~/1cO1Q2IO3S2L!xC$KQ1=!#@;$0NS2MO2S2N!wM11cO1g00TE!tI1OO3S2Pg00STS2Qg00M0S2RQ1?Q2IO2S2Sg00SnS2TQ!s<$!tS3O2S2UQ2RQ2FQ2AO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\!z8:G!z8-BQ2\!uK$DQ2[!sV:K!sV-!sM%UQ2JQ2Z!sV:O!sV-!sM%UQ2LQ2Y!sV:S!sV-!sM%UQ2PQ2X!sV:W!sV-PQ2Xp,5Hheap!zZCfAO8Q2E!yk$?Q1VQ2H!yq%f0O3S2]!#Dh&2^i212iv!y7$1S2_g06>]!|N'!zD$!yL&`O3fc!tE1p+01[!tJ'Q!{\$Q1\Q1Cg01UWQ1HO1S2aO2S2bO2S2c!tm-Bg00R3Q1>Q2b!tg$!#H#'f0O2Q1Vf0Q1CO2O2i221z!tm$2g00RmS2d!vM$Vg00LPS2eQ2SO1S2fQ1\Q2eQ2UO1S2g!s1$VO1S2hO2S2iO2S2jg00XkS2kQ2M!tI$QQ2e!sp%YPS2lQ2SQ2fg00[[S2m!sH$fO2S2nQ2WQ2ig00Z2S2oQ2M!s%&!vp$!|,%ZXS2p!tC$!s%$1\g00[8S2qQ2UQ2gQ!sv&gO2Q2VQ2h!s7'hO2OBO<S2rf1O4Q2jQ2d!tg$!|#$2NQ2OO2S2sp,5fk_ofg00UfS2t!|1%ug00WIS2v!vR$!ux'sO1S2wQ2e!s['Q!sV$1S2xO2S2y!sK$v!sh%zQ!v,4Q2lQ2uQ2yQ!ub7Q!u]1Q2qQ2sQ2w!uG'wO2!tE0Q2x!sA'!tL${OBQ2v!tQ'!sA'!t_'O<p,4HfkEO4S2|Q2zQ2d!|2$Qp,7skip_fk!uL12S2}!ur$c!sH'crO2S2~!#K6%V!u~$!sb'!t^$O2S30Q2~O2S31g00\5S32Q2}Q2~Q!s?$!v28!sk,!sx4!u:&!s;/!u|7{O<g00\^S33!t3$~Q2mp-!tX%Q1`!s1%Q2~O3eO3O6p,5HresSO4S34Q31!v%-!xz+]DS35O1!v1336!sP4^gS37!sP68!sP4`JS39!sP6!#A'$!w0%5cr_ofQ35!sA%;!sA67!sA%<!sA69!sA%=!sA'\Q1\!x+,!t+2!sx2!s5+!te'>!slC9!slG?!u}%!}-$T!sl'lvp,5lv!u`/@!s8,!uW&A!s8+!sr'B!so@!us&C!so4D!so4EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!{R0!w}&!u$$1S3N!{X&O!sI67!sI%P!sI&Q!sI69!sI%R!sI&SQ1UQ!x^%!xI%!x4%!wL%!vd%!wR'!{x-l!~I$e!vl11S3TO2S3U!s@0!ta&VO2S3W!s@/!#4r%3XO2S3Y!t4H!u2&ZO2S3[Q!sz%\Q!sh%]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fQ32Q36Q3MQ3OQ3e!#3#9!w@-Q3N!~v&3N!~j:!sz$8Q3LQ3QQ3d!szB7O1Q3P!sz'P!sz?:Q3KQ3SQ3c!szB9O1Q3R!sz'R!sz?;Q3J!s+$bQ33!s/$;!#4l%3;!#4l'!s=$O3eO3!sZ$<Q3I!s+$a!sZ$<Q3<!sZ'<!sZ,<Q3<!sZ,=Q3H!s+$`!sZ$=Q3=!sZ'=!sZ,=Q3=!sZ,>Q3G!s+$_g00amS3gQ3>O1!sB$?Q3F!s+$^Q3gQ3?!s=&BQ3EQ3YQ3]!#;F83AQ3W!#;FJ3@Q3U!sSJ!zj,!zw4!#9<1l!#=8$3h!|D0Q3T!wv'TO2OB!|G0Q3V!sC'!{R$i!sF-!x@$3X!sF'!{j$jO<!uu:DQ3\!uuLCQ3[!uud!u^/!zV$Z!ty'Z!u^8!uS83jO<O6!s$3p,4HresO4S3kQ3fg00bKS3l!#=Z/1VQ1c!#=Z3S3mQ3l!#413n!sU&!vd%o!sI%!#;s,1S3p!sx'xO2S3qQ3l!#@~$!t6'!#B_&3r!sA$sO1S3s!sD'wO2S3t!tH/!#6/&u!tH'TO2S3v!tH/!sI'w!sI'NO2S3x!sl0!#5g%y!sI'ZO2S3z!sI0!#6~%{!sI'!y_$|!t70!sl&!#BU%Q3RO2S3~!sI0!sl%40!sI'PO2S41!ua$SO1S42!ua'fO2S43!s?$VO1S44!s?'hO2S45!s?$UO1S46!s?'gO2S47Q!x-,lv!x-6!|L&48g00g0S49!#k-'4:!sS&1C!#G\%c!s?$!s1'bO2S4;!#u<$!s+%S4<g00dOS4=Q!#j,%XO1S4>O2S4?Q1h!s^$jO2S4@!sl&4>O2!s?'iQ1j!s7$S4AO2!sy'B!s/'C!tG'!sg$Dg00f0S4Eg00fLS4F!sc%f1O3pB0000i232HapB0123S4GQ4DQ4E!tD'AO2S4H!u2+!sI$IQ!u,&kO2S4JQ!tr+1k!tr,l!tg,K!s/'L!t&&!tR%1k!tR,!tL'M!tL01lO2S4N!tL1OQ49!#n3&5O1S4!xx$Q!sY'P!w>+4!s1,1aQ1P!s7$S4RO2S4S!wT1TQ!wO,WO1S4UO2S4V!uP,4U!wD3!sH$W!u[,X!s/'Y!u[04U!u[5Z!w%1WO2S4[!u[1\p,5HBf63!#Fj,2B!{A$]Q1h!s3$!wc&^O2S4_Q1UQ4]Q4^Q!#RW+Q2b!ux%2b!#RY%f0!sK%f6Q2mg00hAS4`g00hg!yF'O2Q4@eS4aO1S4bQ4Xf:Q!s3%cQ4Kf=!s3&dQ4B!#7;&Kg0113S4eO1g006RS4fQ!s3%1HmS4gQ1>g011_S4hQ1>f2O2S4if1g01IKS4jQ1>O1O4S4kg012=S4l!s8$g012[S4mg013?S4n!s;'3jS4og014IS4pQ4pg014iS4qg015IS4rQ!sQ&Q4oQ!sG$Q!sB%mS4s!tX%7bS4t!u0$3O2S4ug017;S4vg01LbS4wQ1>Q!sG&!#tF%2S4xg016XS4y!s>$IO2S4z!#^b$18ES4{O7S4|g018eS4}Q4p!tz$IiS4~!t_7Q!tv9Q!tq$Q4uQ!t\$K4S50!s7$xQ!tG%2aO2O3S51O4Q4{O7!snA51Q4vQ4x!sS&O7O8g019G!sY,qO2S52g019if0f2!y'%?PS53g00EmS54O2Q1`Q53g01:[f0f2O2Q54O3dg01;G!v'$cf1O3O4S55i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{~$7i284__x2!s4$8!ys'Vf0Q1Af1!w:$O2S56!{G%f1Q1\f2!v0$S57!{N%57f2O2!}J'!|Z$7!s+$8f0Q1C!{{$p+021O3i297__arith!t[$9i2:7__sat70!s7$:i2;!s7%68!s7$;i2<!s7&5!s7$<i2=2H!~4%=i2>1H!s1$>f1f0O2n200100001012!s/$00i2?1a!sb$?i2@!ss&4!s7$@!sy'A!s=&6!s7$Ai2B!s7&7!s7$B!tZ'C!s=&9!s7$C!u&'D!u;&1!s7$Di2E6cstr13!s6$Ei2F!s6%2!s6$Fi2G!s6%!sV%Gi2H!s6%!u{%Hi2I5cstr!t4%Ii2J!s5$!v0%Ji2K!s5$!ti%Ki2L!s5$!u1%Li2M!s5$!vL%Mi2N!s5$!uf%Ni2O!s5$!tg%Oi2P!s5$!tf%Pi2Q!s5$!te%Qi2R!s5$!td%Ri2S4cstr!s4$Si2T5Hres!sC%Ti2U6HresS!s6%Ui2V5HfkE!s5%Vi2W4Hbd!s4%WQ1BQ18Q2cO2g02n2O6g07]UQ1MQ1<!#j_02loQ1CO4Q2`O3S58!#c7,1>g01NFS59Q58!#bM$Ug00FmS5:!#76,f1O2S5;Q1hf1!#77%O1Q59Q2`f1!#Sw$!sV'Q1J!|y$1hf2!sQ,4EO2f0Q!s{13!sM%3!sx34O2g01<@S5<!s}05!sV%5!s}/Q!#d1$2jQ2rf7O4S5=!s3$|Q2zQ!#[q$3kQ3fQ!#Fb13mQ3nQ3oQ3pQ!#Ei,3rQ3sQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q44Q45Q46Q!#Bg448Q4:Q4<Q4?Q4CQ4GQ4IQ4JQ4LQ4MQ4OQ4QQ4TQ4VQ4YQ4ZQ4\g01@]S5>!#>3&!uv$`Q1>Q4PQ1cO3O1!s6&1PQ1\g01A>S5?Q4Pg01A[S5@!s`'O2Q4RO2O3!$9Z&1B8S5A!sE%Q2mQ4`g01B_O2S5B!#>_%4PO2eO3Q1UQ4SQ1hQ4R!sr&g01CES5Cg01CaS5D!#?{'5EeQ5EQ5>!#E&&!u$,1]!u$$S5F!u',CQ1\Q5?Q1]Q5@!#E]'5GO2Q1b!t|,Q5A!sC%Q!tj+1]!tj,;!s:$b!s:$O2Q5CQ5D!ss,HeQ5H!#?l'!#?G-!yc/X!yc%X!yc+!#?H'5Q4EQ4Df=f0f1O!#7|$?Q4DQ4[pB112?f>Q4aO1Q4Xf8!sR&C!sR4N!sR&D!sR&Kf;!sR&H!sR4H!sR&I!sR&!#@/'!s%/<Q4eg01EES5Ig01F1S5J!}v%FZS5K!s1%GCS5LQ!s%21tO!$3b$5MO1S5NO1S5OO!~1$PQ!sk$Q!sf$Q5NO2S5Q!s4'!s`&2O3O3g01HAS5RO2Q1KQ4eO1O3Q!#Ae%Q4g!z`$!s+5!#AY$f6!s65hQ1>f6O2O4O4f6!s@'O4f2!sh1!sN$3O2S5S!s]+4O2S5T!s^1O4f1!tD;!sv45O2S5U!tE0!s2:O4O4Q!#C^%Q4m!#@A8m!#C@9MES5V!#A{U!#C0$!{2$Wg01L;S5X!s<'cO2S5Y!#AN&6Q!#C9%!#BuC5XQ50!y:$3\H!xL$W!#DY,!s%%F!y=%O2O3!sB'!$:C$5O1S5Z!yH%[O3!tL'8!tL,!v89!ut;!#E0V!tz+EQ14O1S5\!t^%]!#DX/!skBxg01JMS5^Q4u!sX&S5_!vg1m!tkU5[!v~$!w]'!sra!uG%!#IB$uQ4zO3S5`!t$g!yX&YO2S5aQ4vQ5]!u#hYQ5^!wf1!s+%!$@f%S5b!yj$!w5'c!t<+!y5n5`!xu1!xC%O8!s$,Q52Q5!#CW$!#CN$!s2%6!#I9$!#I1$i2X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x!sd%[Q!#7U45Fg01MiS5d!#:p%1`Q1>f1!#;F'f6O2f5!#;9,!#J;$3!#As'f1!#:{$!sg16Q1cO3Q1Vf5Q1Af3!#O8$5e!#V/%Yf6!#UE&f8O!#op&1Af6!sO&ff7!t-%7f6!t-0!s+J!#K^'!s+$X!s+$Y!s+$Z!s+$[f0Q5GQ1bQ1P!#Cl$eQ1CfAfap+02;p+02Cp+02Gp,3HA0O<!wL$!#Hs$:!s+$Ci2\2z!#LJ$\!s+$;!s+$B!s8-!s\%!#K@$\i2]2H!wP%]i2^2H!wj%^!#L<<!s^$?!#>M/V!v4%V!#>M'ei2_2H!yA%_i2`2H!#If$`i2a2H!#Ic$ai2b2H!#I`$b!s+$=!s+$>!tm-!ty%A!u9-!uE%!#Lf%!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$WQ5CO4i2c2_!#Ob$ci2d3Hxq!s3$d!vY=Q59Q1Mf1O2e!sQ%i2e2!s]&eg06`KQ1MQ58O2ep+01ZO6p+01Yp+01XO>!$8[2!$/[%Q!$/6-O7f\!$0&4\!$0#$1LQ1J!s]$!t+$g01;fS5gQ4fQ2FO1S5hQ5hg00GFS5iQ19Q19Q5i!}M'!$:'7f2!t%$!ui$7!#Te%JO2S5jO2i2f2lo!uS$fO2i2g2tp!s4$gO2i2h1O!s3$hQ2AQ5g!t=I!$2B&!t>&5j!#D8%f!s-&g!v$$!su$!slF!sS$!so2!#OW$5<Q2BQ1[fC!#M9/2!$0#%!#M6~!#M6}!#IM71[!#I2&Q4bQ4XQ4cQ4KQ!#`y0!#F$%!#F0&k!#C\C|!#;\+|!#95H!#8I&6!#[+%Af2!#6t%k!#ZxD2O!#3f$!#5a-!#30$<!t+$=!s+$!#ZA20!#5'2!s+$!#4$~!#4$c!#G{$O4O:p!$Mf'!{A,!~Q7O7g07N>Q1NQ1MQ2`!sH+]!sM%+01[g07QCQ1?Q2_Q1?g06ieS5l!sV$!#`z$!$=D$5mQ1AQ2]Q5m!#<i$0121Q1?!$By$Q1>Q2^Q!s^21O3S5n!s^$H!s9,Q5n!#=S+f0!y~'!$>\+!#Yw'!wy$4O3!$>f%Q5<g00Q=S5oQ1V!#aB$1Af1!#a7$Q1J!#=a%C!s7&!#X219!}w~!}w~!}w@!v$+OQ1AfNfO!v$3!s7$!~C=p-!wF+!s%+<Q4eQ5I!#R>&Q!#RG0MO2!s1&1tO2S5pO3S5qO3Q!#R@@i!#Ps33!#Pm/5Tf5Q5UO4f5!#PRQ!#K}@Q4v!#NP+!#Lh&r!#I4gr!#K5,!#OZ'3O1O2!#KB%s!t5h!#K7$r!#K7sEQ!#J}/Q!#o%+KW!t%V!#ns$u!v/'xQ4uO3O3!u3$!v#'g03Ng!sk7f7O6O7!#K7N!s+$X!s+$Y!s+$Zi2i4__p!#mp$i!{?7Vf1!#dh$Vf4Q!#Io,5!#Io'7O2S5t!|d,4Q1Af5f4!#If$fO2f9!#:-,!#IZTif!$$Z$C!#G\$P!#h0&fUfVfTp+029p+02=!#IY%!#9`$!#:vP1!#:v~!#:vxQ5CO4!#921!#8R+2f1O4S5uO3S5v!#9B-Q5uO3Q5vO2O3ei2j3Hxy!v1$ji2k1!s1%ki2l1x!s1$l!vG%i2m1p!vL$12m!vL%12212!#b4&2`f!#m$$Qc!#;z$O2eO8g07_8Q1N!#<2/O4g07FO!$[~0!$wEt4H!si$4H!sj$!#>'3^!y^%g0!#IN%7;\g07H1!t`52g0O4Q1Ug07IS!sE:g07K5!sB:O2g07LW!sD8!#Kr$,3Hm0!s6$Q2mQ1:Q1QO1Q1RO2O8O3f0OHQ!$zp~!$zp/!v9&Q!$y}$6ah!$[a&AF!$X+&!v_%_Q1M!#D{$,5Hart!s;$!sf%!xU$g06cJQ1JQ1CQ1LQ2IQ2O!}o&!$Il'J!#r`$h!$V/'g03RUQ1UQ!#rZ'^O2O2S5wQ5og03j@f1O1!s2%keQ2If1O2!s5%mDQ2Of1!sj$ne!s2&!s$%Q!#qZ~!#qZ~!#qZ$!#KJ8!#u,+N!vb%N!$}jl!s%Y7O1!s$uS5x!#Bj@!#:K0!#Bd1!#B[$OO2!#Bu,pO3!#BV'!sU2PQ!#Br5!#n6:!#Bo%2!s<84Q5TO4f4!#mG8!#CH-S!sK/!s2;!#CWE!#iZV!#Bd,5ZO2S5y!#Bb%z!#i[OQ5^Q5y!#kl&!#BKa0!s+$yQ5W!#A=$!#gl$5xO2S5{!#heguQ4vQ5z!#E=l!#lJ'!#n^C!#hZ+!$4\[!w]R!vQ'!#DV+!#DXTQ!|q0UQ1VQ5k!$&f$h!#PV+VQ1\f3!#}&%x!#D_$2Q1Af4!$3X%!#Df%3O2Q5t!#hM%5!#gf%f6!sZ$!#DU?!#D[=f0Q1PQ1CfU!#5i$Tp+023p+027!#g,$!#DH$!#DB$!#DH~!#DH~!#DHMweO3i2n2H!#CK$!$sJ$lg06dl!#<x,O3O8O<g02fWS5|!$w<,+01_O3!$:,$p,2hbQ54O3S5}p,3HbEf0O1!x-$h!$Ad,5~!s9'\!s9$p,4len0O2S60!$Av$61Q1U!%$Z'!#Y{/p!sY05S6!$26%iH!$yJ%!$sh-!sW56!sT%k3!#A[$mE!sD0!#CC$0lL!$yn-!sF1V!$lc$mm!#CJ9!uC+g00oP!#?>&S63O2S64O2S65O!$3\$~Q65Q62f0!s1&1UQ61Q64!s:%!s1%1UQ62Q63!s:&2Q63f1i2o3_H!#NF$oi2p1C!s1$p!#_g50!zM'012>i2q3_!$;b%q!#`<>012>!s+$c!sL+1!sL5!$;x$r2Hb!sR$rQ5}Q6!$HI&66Q5<Q!$~2k+01a!#kT3!$}Z$!#`7?a!#`7$53Q4fg07`YO1!zd%!$9?3BfQ60O4g02]KS67O3Q67i2s2hbn0112s000!vl$S68O7S6!%'t$!#H9~!#H91a!#H9&S6!#rz$S!s+$!%>b$2b6!#K5;2cSO3S6!$l&$T!yh$6!z>$!}}2aO3S6!$l5$`Q4fQ2NO1S6=Q2OQ2OO3S6>!t?+Q1eQ1eO3S6?!sV,1;O1S6@g02h2!$~c/6AQ6AO3S6!%%|$!%@;%iP!sK1CQ1cO2Q6CO2S6DQ!$km%SQ2TQ2S!#^I$6EO2S6Fg02k1!$zZ1I!s%$AQ2AO6S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2Q5<!#rg5!z957Q2\f5!{I$DQ2[fD!s1$JQ2Zf@!s1$LQ2Yf<!s1$PQ2Xf8f7!#h+'4Q5<Q69Q6RfU!zv@!#h4&Q68f4!#Ka~!#Ka~!#Ka?VQ1CQ1C!#I+C!#p22h!#ia$2S6S!#Fm+!#AGE!#B]'!#@f?!tA$Vf0f0O2!#?-$!#Q,$!#|=$!#om~!#om~!#omKQ1>Q59Q6!$G\$5C!$Xw,lO!{:$6:Q6Qf2Q5<Q1SQ6Pp+01\!s?$;Q6O!#WL$!sC$TQ6Np+01[!sC$6Q6Mf!s?$6<Q6Lf1!s1$>Q6KQ2mQ6=Q2O!}9$Q6?Q6J!$g?%1e!s:&BQ6I!sN$@Q6A!s:&DQ6H!|#~!|#~!|#A6D!{wQ!{mL!$6{&5Y!#MJ%!{xOQ1Af0Q1cO2!|$06!|$~!|$~!|$W5<Q6FQ6Gg034DQ6FQ1VQ!%3Z%f!$@P$6TO2S6U!%0>9SQ2fQ2nQ6EQ6T!%0GK!s\'1tQ1c!{}'c!%2q$!{d~!{d~!{dBU!{dz!#T~$0!{j-!#8^OQ1\!{f&!{d-2f!{d~!{d~!{dUO4g07b3!#BY4A!#@i+!s$5i2t4Hclc!sj$ti2u4ART!vP%ui2v4Hgf!s4%vi2w4KEE!t`%wi2x3F!$\Z%xi2y5Henv!s5%yi2z6Hbelow!s6$zi2{3Hbd!w/${i2|3Hcf!s3$|!#LUBi2}3Hcl!s3$}!sSE~5Hliv!$8n$~!#M3>!sU$303H!$6T$30!sSE16HenvE!s6$31!#N8A>i323Lcw!sS$2i335Lcse!t:%3!u>D346Labo!u?%34!sVE55Lmono!sU$5!sUE66Ltrans!sV$6!sVE75Lref!wL$37!sUE84Lloc!sT$8!sTE94Lpo!v8%9!sTE:5Lpush!sU$:!w{E;4Lown!sT$;!sTE<5Lperm!sU$<!sUE=5Ls!xC'=!sUE>4Lstk!sT$>!sTE?3Lmi!sS$?!z&E@3HA!v2%@i3A3LRT!s3$A!vnEB3LOW!sS$B!tbEC5USP16!sU$C!sUED3SPH!sS$D!sSEE2LO!sR$E!sREF3LOS!sS$F!sS'1!v:<G4Hro!w=%Gi3H3Her!s3$Hi3I3Hgf!s3$Ii3J3MI1!s3$Ji3K2WM!s2$Ki3L2MU!s2$Li3M2m!sJ%Mo").
Qed.

(** From gz_read's entry with [len0 > 0]: no skip pending, the set-up and the copy loop; a skip pending,
    gz_skip(state) by [SKIPB] (B: a call): its -1 returns 0, its 0 goes to the set-up with the handle it leaves. *)
Lemma grA_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  (hb = true -> exists bs : list byte, Z.of_nat (length bs) = len0 /\ u8arr bsegs mE Bf bs) ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6 F fc GRB mE)) cf ->
  implMA (gz_read gops gfuel g0 len0) sE grQ cf.
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hgf Her Hrok Hbuf HA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof HresS as (HsF & HsC).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  destruct (grK_rel sE mE g0 Hgf Hm0) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst &
    ao & pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hgok & _ & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ)).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (af_client_consts RT AF Σ mE HartE) as CC.
  assert (BFD : hb = true -> Bf + len0 <= usp - 240 \/ usp <= Bf).
  { intros Hb. destruct (HbE Hb) as (_ & _ & _ & HhomeE & _).
    destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2)|Hs].
    - pose proof (af_live_range RT AF Σ mE p k HartE (Hcl _ Hin)) as (_ & H3 & _). left. first [lia | ul].
    - right. lia. }
  assert (Hb1 : 0 + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by (clear - HsC Hc3; lia).
  assert (Hb2 : 0 + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by (clear - HsC Hc4; lia).
  assert (Hb3 : (0 + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl3; lia).
  assert (Hb4 : (0 + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl4; lia).
  (* the caller's buffer after the frame's stores, nothing delivered *)
  assert (HBAE : forall m1 : mem, munch [(usp - 240, usp)] mE m1 -> wmono bsegs mE m1 -> grBA m1 g0 []).
  { intros m1 MU1 WM1. unfold grBA. destruct (Bool.bool_dec hb true) as [Hb|Hb].
    - rewrite Hb. destruct (Hbuf Hb) as (bs & Hbl & Hbu). destruct (HbE Hb) as (HBf0 & HBfh & _).
      exists bs. split; [| split].
      + cbn [gz_bytes map]. unfold u8arr, bytes_at, wr_at. cbn [length Z.of_nat].
        repeat split; try lia; intros; cbn in *; lia.
      + change (zlen (@nil Z)) with 0. lia.
      + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
        eapply u8arr_transport; [exact Hbu| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I].
        rewrite Hbl. exact (BFD Hb).
    - apply Bool.not_true_is_false in Hb. rewrite Hb. split; [exact (Hh0E Hb)| reflexivity]. }
  eapply grm14_read; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs
                               | (clear - Hlen0; lia)].
  destruct (Z.eq_dec (g_skip g0) 0) as [Es0|Es].
  - (* no skip pending: the set-up and the copy loop *)
    eapply skA_pending0; try first [exact gret_mret | exact Es0]. cbv beta. cbn [fst snd].
    replace (0 =? -1) with false by reflexivity. cbv iota.
    rewrite Es0 in GH.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grB_wnoskip RT AF) with (Bf := Bf) | eapply (grB_wnoskip RT) with (Bf := Bf)
            | eapply grB_wnoskip with (Bf := Bf)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
    destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x5' &
                    x6' & x8' & x9' & x10' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 &
                    k64 & k72 & k80 & k88 & k96 & k104 & k112 & k120 & k128 & k132 & -> & FR1 & ST1 & _ & MU1 & WM1 &
                    MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    exact (grA_s_loop 0 0%nat Σ PMc mo0 g0 sE m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x5' x6'
             x8' x9' x10' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 k112 k120 k128 k132
             F fc c1 Hb1 Hb2 Hb3 Hb4 Hinv1 FR1 Hms Hfd HA1 (HBAE m1 MU1 WM1) (Z.le_refl _) (conj eq_refl (Z.le_refl _))
             Hfc).
  - (* a skip pending: gz_skip(state) by [SKIPB] *)
    unfold gz_skip_pending. rewrite (proj2 (Z.eqb_neq _ _) Es). cbn [negb].
    pose proof (gz_used_ok g0 Hgok) as U0.
    assert (Hsk63 : 0 < g_skip g0 < 2 ^ 63) by (clear - Ok16 Es; lia).
    (* the room for the skip: the buffer's (gz_used g0 + len0), or gz_read0's ([HuE0]) *)
    assert (HU0 : gz_used g0 <= POS_MAX).
    { destruct (Bool.bool_dec hb true) as [Hb|Hb].
      - destruct (HbE Hb) as (_ & _ & _ & _ & _ & _ & HU). clear - HU Hlen0. lia.
      - apply Bool.not_true_is_false in Hb. exact (HuE0 Hb). }
    assert (Hroom0 : x_pos (g_x g0) + g_skip g0 <= POS_MAX) by (clear - HU0 U0; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grB_wskip RT AF) with (Bf := Bf) | eapply (grB_wskip RT) with (Bf := Bf)
            | eapply grB_wskip with (Bf := Bf)];
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | exact Hsk63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (a1' & a2' & x2' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & k96 &
                    k104 & k112 & k120 & k128 & k132 & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    pose proof Hinv1 as (Henv1 & Hfr1 & Hgf1 & Her1' & Hm1' & Hrok1' & Hcl1 & ART1 & _).
    pose proof (SKIPB g0 A Hsk63 Hroom0) as SKC. unfold call_contract_A in SKC.
    eapply implMA_mono.
    { eapply SKC.
      - exact Henv1.
      - cbv beta. split; [split; [split; [exact Hgf1| reflexivity]|]; split; [exact Hm0|]; split; [exact Her| exact Hrok]|].
        exact (grK_eca _ _ _ _ _ _ (proj1 Henv1)).
      - constructor.
      - rewrite grK_sp'. lia.
      - rewrite grK_sp'. clear - USP16. Z.div_mod_to_equations. lia.
      - exact Hfc.
      - exact (pin_fdfs_only PMc mo0 Hfd).
      - exact (pin_mat_stable PMc mo0 Hms).
      - exact ART1.
      - unfold call_ok. rewrite grK_sp'. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - USP16. Z.div_mod_to_equations. lia.
      - rewrite grK_sp'. lia.
      - lia.
      - lia.
      - lia.
      - exact HA1. }
    intros [g1 r1] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
    destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as ((Ee0 & Hr & Hmg1 & Hgf2 & Her2 & Hrok2) & (Hxp1 & Hxp2) & Hfd1 & Hsk1 & Hsz1 & Hu1 & Hxh1 & _).
    cbn [fst snd] in Ee0, Hr, Hmg1, Hgf2, Her2, Hrok2, Hxp1, Hxp2, Hfd1, Hsk1, Hsz1, Hu1, Hxh1, Henv2.
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
    rewrite ret_pc_even in HC' by (unfold GRB_SKR; lia).
    subst e0.
    assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
    pose proof (Lmono c sE s' m1 m2 sp (wz (usp + -240)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => H))
      as Fr0.
    assert (FR2 : rw_cells bsegs m2 (usp + -240)
                    (frE k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 k112 k120 k128 k132)).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq.
      apply (Labove c sE s' m1 m2 (wz (usp + -240)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as STKf2. unfold grB_frE in STKf2.
    cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -240 + Z.of_nat 240) with usp in STKf2 by lia.
    assert (Hcl2 : hb = true -> client c s' sp Bf len0)
      by (intros Hb'; exact (Lcf c sE s' m1 m2 sp ERRNO_IV Bf len0 Fr0 (Hcl1 Hb'))).
    assert (Hfr02 : frame c sE s' mE m2 sp X)
      by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c sE s' m1 m2 sp (wz (usp + -240)) ERRNO_IV X Hfr2
                                                ltac:(rewrite grK_sp'; lia) grK_X_errno)).
    assert (Hinv2 : grI skip_cr skip_lv Σ2 s' m2 g1).
    { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her2 (conj Hmg1 (conj Hrok2 (conj Hcl2 (conj ART2
               (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
    assert (HBA2 : grBA m2 g1 []).
    { pose proof (HBAE m1 MU1 WM1) as HB1. unfold grBA in HB1 |- *.
      destruct (Bool.bool_dec hb true) as [Hb|Hb].
      - rewrite Hb in HB1 |- *.
        destruct HB1 as (rest & Hba & Hrl & Hu). exists rest.
        assert (KB : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m2 x = m1 x)
          by (intros x Hx; exact (Lck c sE s' m1 m2 sp ERRNO_IV Bf len0 x Fr0 (Hcl1 Hb) Hx (grK_buf_errno Hb _ Hx))).
        change (zlen (@nil Z)) with 0 in *.
        split; [| split; [exact Hrl|]].
        + apply (grA_u8arr_agree m1 m2 _ _ Hba). intros x Hx. apply KB. rewrite ggA_len_gz_bytes in Hx.
          change (zlen (@nil Z)) with 0 in Hx. lia.
        + apply (grA_u8arr_agree m1 m2 _ _ Hu). intros x Hx. apply KB. lia.
      - (* no buffer: x.have stays 0 (gz_skip's post: no higher than the entry's, which is 0) *)
        apply Bool.not_true_is_false in Hb. rewrite Hb in HB1 |- *. destruct HB1 as [Hh0 _].
        pose proof Hgf2 as [_ Hok2]. destruct (Hok2 g1 eq_refl) as (Hgk2 & _).
        destruct Hgk2 as ((Hhv0 & _) & _).
        split; [clear - Hh0 Hxh1 Hhv0; lia| reflexivity]. }
    pose proof Hgf2 as [_ Hok1]. destruct (Hok1 g1 eq_refl) as (Hgok1 & _).
    pose proof (gz_used_ok g1 Hgok1) as U1.
    assert (Hused1 : gz_used g1 <= gz_used g0) by (clear - U0 U1 Hu1; lia).
    assert (Hfrom1 : grFrom g1) by (split; [exact Hfd1| clear - Hxp1; lia]).
    assert (HbS1 : skip_cr + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by exact Hc3.
    assert (HbS2 : skip_cr + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hc4.
    assert (HbS3 : (skip_lv + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by exact Hl3.
    assert (HbS4 : (skip_lv + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat) by exact Hl4.
    destruct Hr as [Er|Er]; subst r1; rewrite gzw_wz in HC'.
    + (* gz_skip returned 0: S, the set-up and the copy loop *)
      replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                (asta_pin RT Σ2 _ _ cf' HC')).
      { intros ms <-. first [eapply (grB_wskr_ok RT AF) | eapply (grB_wskr_ok RT) | eapply grB_wskr_ok];
          first [exact MI2 | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
                | lia | exact 0]. }
      intros c3 HA3x.
      destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & (a1'' & ->) & HA3). clear HA3x.
      exact (grA_s_loop skip_cr skip_lv Σ2 (fun _ => True) (cfg_model cf') g1 s' m2 (wz GRB_SKR) v0 v1 v2 s1 (wz 0)
               a1'' e2 e3 e4 e5 e6 e7 x2' s4 s5 s6 s8 s9 s10 v3 v4 v5 v6 k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88
               k96 k104 k112 k120 k128 k132 FF2 fc2 c3 HbS1 HbS2 HbS3 HbS4 Hinv2 FR2 mat_stable_true fdfs_only_true HA3
               HBA2 Hused1 Hfrom1 Hfc2).
    + (* gz_skip returned -1: 0 *)
      replace (-1 =? -1) with true by reflexivity. cbv iota.
      eapply (grK_exit skip_cr skip_lv Σ2 (fun _ => True) (cfg_model cf') s' m2 g1 g1 [] [] (fun _ => True) FF2 fc2 _ cf'
                ltac:(clear - HbS1 Hc0 Hc1; lia) ltac:(clear - HbS3; lia) Hinv2 STKf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf' HC')).
      * intros ms <-. first [eapply (grB_wskr_fail RT AF) | eapply (grB_wskr_fail RT) | eapply grB_wskr_fail];
          first [exact FR2 | exact STK2 | exact MI2 | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS
                | exact LO | exact SPH | lia | exact 0].
      * intros x _. exact I.
      * intros m' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m' [] lo ART2 LOW2 MU' WM'). apply wclient_nil.
      * intros m' _ MU' WM' MI'.
        apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m2 m' _ g1 Hgf2
                 (proj1 (pf_api_read g1 Her2 Hmg1 g1 eq_refl))).
        apply (disj_all_keeps bsegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
        cbv beta. cbn [disjoint_from]. exact I.
      * exact Her2.
      * exact Hmg1.
      * exact Hrok2.
      * reflexivity.
      * change (zlen (@nil Z)) with 0. rewrite Z.add_0_r. exact Hused1.
      * change (zlen (@nil Z)) with 0. lia.
      * exact Hfrom1.
      * intros m' MU' WM'.
        exact (grK_ba_out m2 m' g1 [] [] HBA2 ltac:(change (zlen (@nil Z)) with 0; lia) MU' WM' (fun _ => I)).
      * exact Hfc2.
Qed.

End Paths.

(** gz_read(state, buf, len) on gzio's both image (zlib 1.4), with the caller's buffer. *)
Theorem gz_read_okA :
  gz_read_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_read_stmtA, gz_contract_A, call_contract_A. intros g file Bf len Hlen Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([[Hf Ha0] [Hmode [Her Hrok]]] & Ha1 & Ha2 & Hbuf & Hhome & _).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok].
  subst file a0 a1 a2.
  destruct (Hok g eq_refl) as (Hgok & HA0 & HA63).
  rewrite Hpc in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  destruct Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbu).
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: the frame pushed and popped; 0 *)
    revert Hbl. subst len. intros Hbl.
    pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
    pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
    pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
    pose proof Hstk as (Hstk1 & _).
    pose proof Hres as (_ & _ & _ & Hc0 & Hc1 & Hc2 & Hc3 & _).
    set (usp := bv_unsigned sp) in *.
    assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOS : 0x7fff7f800000 <= lo) by ul.
    assert (LO240 : lo <= usp - 240) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grB_wlen0 RT AF) with (A := 8) | eapply (grB_wlen0 RT) with (A := 8)
            | eapply grB_wlen0 with (A := 8) | eapply (grB_wlen0 RT AF) | eapply (grB_wlen0 RT) | eapply grB_wlen0];
        first [exact ST0 | exact MI | exact LO240 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    assert (MUo : munch ((lo, usp) :: fp_of addr (owned (Some g))) m m').
    { eapply munch_weaken; [| exact MU']. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
      split; [| exact I]. lia. }
    destruct (Lown c s m m' (owned (Some g)) sp tp lo Henv0 MUo WM' MI') as [Henv' Hfr'].
    assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps bsegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
      intros [xq yq] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
    split.
    + unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf|
        exact Hbd]]]]]|].
      split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|]. split; [apply keeps_nil|].
      cbn [fst snd].
      split; [reflexivity|].
      split; [split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                               (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP)| split; [exact Her| exact Hrok]]|].
      split; [apply bytes_at_nil; lia|].
      split; [exact Hmode|].
      split; [lia|].
      split; [unfold zlen; cbn [length]; lia|].
      split; [| split; [reflexivity| split; [lia| exact (ECA _ _ _ _ _ _ Henv')]]].
      exists []. split; [cbn [length]; lia|]. apply grA_u8arr_nil. lia.
    + cbn [ms_mem]. split; [| split; [exact MI'| exact ST']].
      apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul.
  - (* len > 0 *)
    assert (Hl31 : 0 < len < 2 ^ 31) by (clear - Hlen Hl0; lia).
    assert (HU : gz_used g + len <= POS_MAX) by (pose proof (Hroom g eq_refl) as R0; unfold gz_used; lia).
    assert (HBsE : acc bsegs m Bf len /\ rng_class RT Σ Bf len) by (inversion HBs as [|? ? HBs1 _]; apply HBs1; lia).
    eapply (grA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bf len Σ true);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hmode | exact HA0 | exact HA8 | exact HAlo | exact Hl31 | exact Hfd | exact Hms | exact Hfc
            | exact Hf | exact Her | exact Hrok | exact HA
            | (intros _; exact (conj HBf0 (conj HBf63 (conj Hcl (conj Hhome (conj (proj1 HBsE) (conj (proj2 HBsE) HU)))))))
            | (intros D; discriminate D)
            | (intros _; exists bs; exact (conj Hbl Hbu))
            | (clear - HBf0 HBf63 Hl31; lia)
            | (intros r s' m' a0' HR0; unfold grR0 in HR0;
               destruct HR0 as (E0 & Hg & He & Hrk & Hmd & Hu & Hz & Hfd' & Hp & Hbf & Hec);
               cbv beta; split; [exact E0|]; split; [exact (conj Hg (conj He Hrk))|]; split; [exact (proj1 Hbf)|];
               split; [exact Hmd|]; split; [lia|]; split; [exact Hz|]; split; [exact (proj2 Hbf)|];
               split; [exact Hfd'| split; [exact Hp| exact Hec]]) ].
Qed.

Theorem gz_read0_okA :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_read0_stmtA, gz_contract_A, call_contract_A. intros g file Bf len Hlen Hh HBf Hroom0.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([[Hf Ha0] [Hmode [Her Hrok]]] & Ha1 & Ha2 & _).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok].
  subst file a0 a1 a2.
  destruct (Hok g eq_refl) as (Hgok & HA0 & HA63).
  rewrite Hpc in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: the frame pushed and popped; 0 *)
    subst len.
    pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
    pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
    pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
    pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
    pose proof Hstk as (Hstk1 & _).
    pose proof Hres as (_ & _ & _ & Hc0 & Hc1 & Hc2 & Hc3 & _).
    set (usp := bv_unsigned sp) in *.
    assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOS : 0x7fff7f800000 <= lo) by ul.
    assert (LO240 : lo <= usp - 240) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grB_wlen0 RT AF) with (A := 8) | eapply (grB_wlen0 RT) with (A := 8)
            | eapply grB_wlen0 with (A := 8) | eapply (grB_wlen0 RT AF) | eapply (grB_wlen0 RT) | eapply grB_wlen0];
        first [exact ST0 | exact MI | exact LO240 | exact USPH | exact LOS | reflexivity | lia | ul]. }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & ST' & _).
    assert (MUo : munch ((lo, usp) :: fp_of addr (owned (Some g))) m m').
    { eapply munch_weaken; [| exact MU']. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
      split; [| exact I]. lia. }
    destruct (Lown c s m m' (owned (Some g)) sp tp lo Henv0 MUo WM' MI') as [Henv' Hfr'].
    assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps bsegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
      intros [xq yq] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
    split.
    + unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl1| split; [exact Hcf|
        exact Hbd]]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|].
      split; [split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                               (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP)| split; [exact Her| exact Hrok]]|].
      split; [exact Hmode|].
      split; [lia|]. split; [reflexivity| split; [lia| exact (ECA _ _ _ _ _ _ Henv')]].
    + cbn [ms_mem]. split; [| split; [exact MI'| exact ST']].
      apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul.
  - (* len > 0 *)
    assert (Hl31 : 0 < len < 2 ^ 31) by (clear - Hlen Hl0; lia).
    eapply (grA_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bf len Σ false);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hmode | exact HA0 | exact HA8 | exact HAlo | exact Hl31 | exact HBf | exact Hfd | exact Hms
            | exact Hfc | exact Hf | exact Her | exact Hrok | exact HA
            | (intros _; exact Hh)
            | (intros D; discriminate D)
            | (intros _; pose proof (Hroom0 g eq_refl) as R0; unfold gz_used; lia)
            | (intros r s' m' a0' HR0; unfold grR0 in HR0;
               destruct HR0 as (E0 & Hg & He & Hrk & Hmd & Hu & Hz & Hfd' & Hp & Hbf & Hec);
               cbv beta; cbv iota in Hbf; rewrite Hbf in E0, Hu; change (zlen (@nil Z)) with 0 in E0, Hu;
               split; [exact E0|]; split; [exact Hbf|]; split; [exact (conj Hg (conj He Hrk))|];
               split; [exact Hmd|]; split; [lia|]; split; [exact Hfd'| split; [exact Hp| exact Hec]]) ].
Qed.

End Main.
