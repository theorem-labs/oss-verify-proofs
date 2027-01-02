(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface IcptSpec D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzLibContractsA GzKeepA WalkA
  KitA GzReadKitA GzSkipKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import KitAW GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import PGzungetcA PGzgetsOkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require PGzfetchA PGzlookA PGzavailA PGzdecompA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import PGz_readAW1 PGz_readAW2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGz_readAK () := KReplay.lz_vm "#&u@I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsI4ELinuxProcessSemantics?!s<25State5Model00I45stdpp9bitvector;definitions2bv00K!ua=N02!sD=8positive!sKI3!vS<6option00I!vVh2Gz6GzDefs4gzst!wt>4list00C!vx:5Riscv7Prelude5bvmap!u`G1!wqK3Run6config!yKk4Spec5Monad1M!uo25Logic2eq!v1?bool!y&/!sF81C;!t{hGzAS:PGz_readAK4Main5Paths3grI!v0i3Lib4Step8rw_cells!s~m6ImageA5asegsC56Stdlib6ZArith6BinInt1Z3addC!}>@;bv_unsigned!}E>Z03!y<jGzAS;!w?+W27grA_frMC!}8r6g_self!w8m5RzCPS:mat_stable!#6js9fdfs!s;$!t%t4ASTA!v&jGzA5WalkA3pin!#3wJ>Riscv!sE+=machine_state!#41j!|#$MState2MS!xinFrame3mkR!|[A7Z_to_bv!|9y17GRDA_RC!}^@2!|Ws4zlen!#3h;6shiftr!zok6Shadow3SHB!{jt=e_!sQ$memcpyK!#>RB!vgj6Common8PropExec7seg_rom!vp<2lt!xO@1!s`>e!{Zm3Arr5u8arr!ygl5GzRel8gz_byte!#:T<6of_natC!wh<length!#;<<sub!v#nMem8!u#$_atC4!tB&5Lists4List2In!#@c<prod!#@c>!sF$1!{Rt7rt_live!#Bf8or!#Bf3!s@%3and00!w?<3app!sC,!uy%7ListDef5skip!#3-=to!xB$!#9yk6ImplMA6i!s,$I!#8:lNodes4nod!#:5lGzA<GzContractsA4obsF!#FG~Paths9grK_facts!yut:USTACK_TOP!x`=modulo!tJt6rt_sp!#RHt9!uI%WIN!t%t8RT_!t+$!#4a<pow!#6fk9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_sep!w=wlaw_perm!u3{own_write!u3|ush!xC{po!w:w?law_frame_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|x{;!t-&!#7Gy!u9/!wU$!xZ{!t2&ke!wP~!wP%stac!#8`i!#Bs35env_A!u7l;!t&-5ow!#_E/!#Q$91!uPz4TP_AI!#I-96Forall!#Il>fs!#NJ<3snd!#M'64inc!#5xi!#C&-r!{1&s!#L,2Peano2le!u>43Nat3ad!wD=!#kQ$2!wBz8ERRNO_IV!yox3gz!#chjGzR?GzRead!zu,gz_e!#UUl!#eo+mode!s}s7GZ_READ!v,~rd_ok!{:t3ART!s{t6rt_v!#CIj!}72credit!|>z9live!#9Am!#f=,stkC!#XC66eq_ind!#T>~Paths7grK_sp'!uOm3Mem7!#NA&!uQ78!uQ%_r!vks?stk_of_!#u/t5Cells:!s|$_size!#9T'9micromega;ZifyClasses;rew_iff_rev!#82;3nat!#~j-!sE71!t7B5mkrel!w,9!tN%flK!#_U7eq!t'D6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!sKB7!vv&!#WY24Znat5Nat2Z6inj_le!sH+5!sG$8PeanoNa!#<h'!sh>7inj_addK!#;cv5gz_fn0K!#5[s:FRAMES_MAX!u/~0R!t'~06!t'~0U!yrB9and_morph!{}Ceq!zBB9is_nonneg!sq69SatDivModCZ_mod!sP&!sW'!#_s:>pow_po!t#'!#jH74True00!sj<:pow!sf9!#3}+:comparison!sp>7!sL%e!#<_l@!#@g1A9buf_home!#Lmi!#wn+acc!#?jung_clas!#S;l!{&/7gz_used!t'yPO!#3>$!#KT@1I!{35:ZM!|1,!y9$!tc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#u}<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!#TF,!sX8=!sX0C!y=<4find!vJI!$82mW5KitAW7rng_top!zfF8!#I7~!#I7+buf!#5$s;af_acc_live!#J<p5wr_!#|dn!$7_$:asta_unpinC!$D_M9cf!#UR$l!t_m:PGzgetsOkA@ggA_len_!$,7'!t4m!#;x$KitA?pr_!vs$_splitAK!|s@!#7P/!#3xD5Psatz06!sOK4!#4$=3Pol!#61E!sp&2!u>N1!#9h?3!sD@!#6ME4!#3sH5!~rF5!{`s9!$,E$_rt!#RPm!$DG$cps_conseq!#3fs8entry_st!$Mm9x!$-hn!}H-:ggA_ret_f!#D4t8rt_aft!#b~j!#OE-rt_pres_ex!yUs=pin_!$Htq!t+,>pin_!$J~+!|xE7!|QF3!#;4tchecked_src!#Y#73and!#osn!zP-;ggA_acc_sub!#ZK8or!$<=vf!#]b%!{ltSEGTOP_A!#\h9x!uCv!x-+dst!vHua!#x9$!xl}rng_sub!$<,~!$<,+bufcl!#U1<div_mod!#b373not!$8><mu!s}=3div!sC<=mod_pos_boun!#ul<!#WB-2K!#XP<1!#;Nl9LiaTuning9zify_done!#4OE7!#5>D!#>iF6!#;b75Fals!#[->!vm$neg!vm%!#d9+!t2$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#BoM!#7Jt7call!#uDm6D_defs;ASTA_unp!$'Ml!$ZQ+6ret_pc!s~t;!s~%_even!t'm!#pV$5wmono!#4:~Paths;grK_r!$0qn1A5D_kitA!#r`&!sP%_nw!zJt=!$1s+ti!#Dwt7in!#T#m!#c--in_f!$67m!t%-@!t%+_shad!$Irj!xC'8!x:%o!{Uj!zW3?grA_u8arr!sY%!|cs?!#TN$transpor!#?2n!#U^0!u:%!#U^$!$V@mCells4cell00K!s}x5!$Y|:6firstn!$5Z6sub!$7O6<!$_3$_!$Z]@3max!#xv?sub!#rD=;inj_sub_max!#{G>@!$a0$_!$[s$_eq!t_<8max_spe!#3Vi!$b|'7gzf_re!$ISl!#v]2o!$R0l!$5P%=GZ_STATE_SIZE!v-r6gz!v,$!#;$~aths=!#H<%_apart!#OA;2!#H979False_in!#HX87f_equ!$Oym!$i?+own!#spj!#LZ1=gg!#6c'pp!t1x@ggA!#eC'_!$,%-!~~-:!~~&!tSl!zw,Bmsg_unexpected_eo!$@[lA?GzLib!#{j+7ro_litA!#;Ym!$wB-9GRDA_EMSG!#>ks!#mt+!$fHu8ACC_LITS!#Qz8iff!s?,7!$+,&MorphismsDiff_impl_subrelation!y\7=!$K+$_f!s,$!#>ol3Mem;ro!{%'!#fTnImage@!t&+b!#w:%!t/r:!t/,K!#=j:!$N`%2!sGC!%52~!%52$4grML!~es5b_pt!$K,s5g_out!s|s6x_nex!s}t3g_x!tyvhave!y&~!y&%6grFrom!|#m2FP4frm!#o9m!$xz%2Mg!$Wn<orb!#F|<eqb!s`<4negb!z|ver!{zt4Z_O!$AEi!%C4,4mre!#Nbx6pr_upd!u}oRead<g!{,%_lo!$nIj!|-38pr_fin14!%EE~!%EE&Q!$/`~!$/`+r!$'~rungetcA7gunA_hd!|Rtx_pos!|Rtg_f!tyt6g_path!s}v!#tdl!s}0wan!#;Ks8g_direc!#=Ktg_jun!#S~s7g_again!s~vlev!#W%m!s~&:g_strategy!t%l!#Rh%msg_add!%>%r;GZ_OFF_STRM!t%r7zs_hea!#3{ts_!y%v6!x%$m!uzr9gz_fields!t#r6gz_me!t}wzsta!$|zm!t#%<ivs_disjoi!#5+m!t&%5gz_f!#Y0s5g_h!%8?m!#EK,!#Yyj!#:z1s!#7{vski!vxt4LO!#GIj!s{-GZIP!s{s;Z_MEM_ERROR!t&s<Z_DATA!t'y;Z_BUF!t&%!%jVu_z!$@\j!s},3s_zK!tyx1!s}y3!uxl!#n~-6msg!#o#u6b_data!#T,<o!#hJm!uF0in_i!#FGt7g_star!s~wrese!#6Iwee!xEus_n!#_ivs_a!s}v4g_!#C>m!#G>%out!$,rm!z|2:!$hw%_ok!#6Er6gz_src!#6Gt5s_sr!#}Jr9comp!w-q!t}&8GZ_WRITEK!w#z!$Z>K5!sOK7!uzl7GzFrame<in!#{-$!#jol!$8+-af!x%$_rang!#IPr5fp_!#FPm!v0'5in!#IKk!$>J,munch!$&H~!$&H+head_m!%Msk!#f61=!#f6$!#Pk%!#4Kr5gzbuf!&0Bt6gzstrm!#5Kug_msg!{Ar7gz!$mFn!x/19!x/&ok!t,~d!%DKk!|R,7outside!#{P~!#{P&BA!y?s7set!#i&v8set!#x[$!t#r9set_xn!$R2-!#I326eq_dec!$Sd16Specif7sum!&6u$!y~m!$d:$;!$ko&etF!#wa<andb!w3xpastC3!&'r$7tactics<!$9=%_help!z_~!z_%8grK_exi!$/9m4Exec3ev!syj!$5Z37gr!ww$!t,y2<grA_wcpy_e!$1>kGzP6GzCall;!#4$%!#d#l3GzR8GzR!#Bc'gzfp!&9Kr!t'$6sub!#@_k1A6ZA_kit<ART_of_!#@e$!t&rw!$Uk%co!%i\j!t&+;!t&'ni!#{7nGzSkipKitA:sk_rd_sam!#:F~!#:F$:grK_ba!#I1l!yL,=!#jQ&_from!%Ry;sym!%4k<bool02!$j?<eqb_n!$O,>eqb_sp!#9V3!t1,7reflect!#9Yt:!#9Y%!#5g{25grA_m!t'z=!#5e'mo!%DLj!#7y36GRDA_M!v>~_b!#8}~!v>$brk!v=z8!v=$BRK!$18~!$18&A!u?$!#VE&4Bool!s'$8bool_dec!sB6Anot_true_is_false!~F85proj1!vCn!u;-9grm14_cpy!$\L=!#|at4l!$]%5!$\,,in!$\,$!$Gz93ma!$Rm8!$_G$_!sE:9skip!sD%!tI<le_min_l!sHDr!$`U6min!$_o?!sF/!$_o47inj_mi!$Nb8!$U@%!$ay&!sH5<!us&!u[$!&NxJ<MemImageType7Segment!&Npn3Mem<!$Og&_appC:!}C|=grA_i!$RR$MA!#4h~wm_tocpy!$=r~!$=r+!t7~!t7+!uM$cpy_tail!}PAcomm!#@}r<munch_weak!$xVk!#J]+>disj_all_keeps!|L7;!$XR%imp!$h,x8!tR'!t+x5!uO%!#Bck7GzKeepA9gzf_!t&n!#xr2src!#{:n!t&0wr_api!t&ye!t&n!#`N1;pf_api!}Y$!|us3iv!#N4m!%xj/>!%xj'_refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.


(** gz_read's result from its loop's (zlib 1.4): past := 1 when bytes are still wanted and eof is set. *)
Definition pr_fin14 {ptr DS IS : Type} (x : gzst ptr DS IS * list Z * Z) : gzst ptr DS IS * list Z :=
  (if negb (snd x =? 0) && negb (g_eof (fst (fst x)) =? 0) then set_past 1 (fst (fst x)) else fst (fst x), snd (fst x)).

(** An array where the memory is the same is still an array (PGzgetsOkA's [gA_u8arr_agree], at the top level). *)
Lemma grA_u8arr_agree : forall (m m' : mem) a bs, u8arr asegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr asegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

(** The empty array. *)
Lemma grA_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr asegs m a [].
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

Local Notation implMA := (implMA asegs node nstep obsF).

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
Hypothesis Hpc : pc_of FGz_read = GRDA.
Hypothesis Hpcf : pc_of FGz_fetch = GRDA_FETCH.
Hypothesis Hpce : pc_of FGz_error = GRDA_ERR.
Hypothesis Hpcd : pc_of FGz_decomp = GRDA_DECOMP.
(* 1.4: gz_read's frame is 272 (add sp,sp,-272 at 0xa281c); its gz callees are gz_fetch, gz_error (the end of the
   input in the inlined gz_skip, 0xa2a8c, and in the copy loop, 0xa2f6c) and gz_decomp (the direct arm, 0xa2da4). *)
Hypothesis Hstk : 272 + RT_STACK <= stack_of FGz_read /\ 272 + stack_of FGz_fetch <= stack_of FGz_read
                  /\ 272 + stack_of FGz_error <= stack_of FGz_read /\ 272 + stack_of FGz_decomp <= stack_of FGz_read.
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
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hclaws : client_laws env frame client.
Hypothesis Hcsp : law_client_sp client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hres : (fk_of FGz_fetch <= fk_of FGz_read)%nat /\ (fk_of FGz_error <= fk_of FGz_read)%nat
                  /\ (fk_of FGz_decomp <= fk_of FGz_read)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error /\ 0 <= cr_of FGz_decomp
                  /\ cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read
                  /\ cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read
                  /\ (lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat
                  /\ (lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat.
(** The instance laws, as in PGzgetsOkA, and the caller's own memory as client memory ([law_A_client]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
(** The callees. *)
Hypothesis FETCHAE :
  PGzfetchA.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis MEMCPYA : ggA_memcpy_fc RT e_asan_memcpy.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis DECOMPA :
  gz_decomp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.

(** A model step chosen by a test, as one computation. *)
Lemma grA_if_implMA : forall {T : Type} (b : bool) (x1 x2 : @M St T) s Q c,
  implMA (if b then x1 else x2) s Q c -> if b then implMA x1 s Q c else implMA x2 s Q c.
Proof. intros T b x1 x2 s Q c H. destruct b; exact H. Qed.

(** An interceptor that writes [n] bytes of the caller's own memory at [d] and, elsewhere, only what is not client
    memory: [env] after it, and the write its client footprint (PGzgetsOkA's [gA_env_cpy], here). *)
Lemma grK_env_cpy : forall (Σ' : rts RT) c st (m m' : mem) O sp tp lo d n,
  envA Σ' c st m O sp tp lo -> ART RT Σ' m -> client c st sp d n -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  lo <= bv_unsigned sp ->
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (bv_unsigned sp) (bv_unsigned a) ->
     ~ (d <= bv_unsigned a < d + n) -> m' a = m a) ->
  wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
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
  assert (WM1 : wmono asegs m m1).
  { intros x Hx. unfold m1, wview in *.
    destruct ((d <=? bv_unsigned x) && (bv_unsigned x <? d + n)); [| exact Hx].
    specialize (WM x). unfold wview in WM. exact (WM Hx). }
  assert (MI1 : mem_inv asegs m1).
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
  assert (WM2 : wmono asegs m1 m').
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

(** 1.4: a footprint with or without the buffer, with errno's cell, includes errno's cell. *)
Lemma grK_X_errno_gen : forall (b : bool) (iv : Z * Z) x,
  outside (if b then iv :: ERRNO_IV else ERRNO_IV) x -> outside ERRNO_IV x.
Proof using. intros b [l h] x H. destruct b; [cbn [outside] in H; exact (proj2 H)| exact H]. Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (Bf len0 : Z) (Σ : rts RT) (hb : bool).
Variable R : G * list Z -> St -> mem -> word -> Prop.
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
(** The caller's footprint: its buffer, when it has one, and errno's cell. *)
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
  /\ acc asegs mE Bf len0 /\ rng_class RT Σ Bf len0 /\ gz_used g0 + len0 <= POS_MAX.
(** Without one: out is empty. *)
Hypothesis Hh0E : hb = false -> x_have (g_x g0) = 0.

(** gz_read's result at this call, both contracts' at once: [got] in a0, the handle, no more used than delivered;
    with a buffer its bytes there, without one nothing delivered. *)
Definition grR0 (r : G * list Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = wz (zlen (snd r))
  /\ gzh s' m' A (Some (fst r)) /\ gz_er (Some (fst r)) /\ rd_ok rd_eof (Some (fst r)) s'
  /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + zlen (snd r) /\ zlen (snd r) <= len0
  /\ g_fd (fst r) = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x (fst r))
  /\ (if hb then bytes_at asegs m' Bf (gz_bytes (snd r)) /\ GzReadContracts.rd_arr asegs m' Bf len0
      else snd r = [])
  /\ errno_cellA m'.

(** The contract's result relation is implied by it. *)
Hypothesis HR : forall r s' m' a0', grR0 r s' m' a0' -> R r s' m' a0'.

(** gz_read's contract's post at this call. *)
Definition grQ (r : G * list Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo X [] (fun r => owned (Some (fst r))) R r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_read <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_read)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst r))).

Lemma grK_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 272 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 272 /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _). unfold GZ_STATE_SIZE in HAlo.
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; ul.
Qed.

Lemma grK_sp' : bv_unsigned (wz (usp + -272)) = usp + -272.
Proof. pose proof grK_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma grK_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gz_read's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma grK_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** 1.4: the caller's buffer is outside errno's cell (a live client chunk is above SEGTOP_A or below
    0x10000, af_live_range; a stack buffer is at or above sp, so above lo). *)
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

(** 1.4: the caller's footprint includes errno's cell. *)
Lemma grK_X_errno : forall x, outside X x -> outside ERRNO_IV x.
Proof using. intros x H. exact (grK_X_errno_gen hb (Bf, Bf + len0) x H). Qed.

(** In gz_read's body: what the gz layer owns at the frame's sp, the client framed since the entry, the handle,
    the caller's buffer its own (when there is one), the runtime at [Σ'], at most [crs] credits and [lvs] live
    chunks spent, and the live chunks kept. *)
Definition grI (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -272)) tp lo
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
               u8arr asegs m Bf (gz_bytes acc) /\ Z.of_nat (length rest) = len0 - zlen acc
               /\ u8arr asegs m (Bf + zlen acc) rest
  else x_have (g_x g) = 0 /\ acc = [].

(** gz_read's return of [zlen got], after writes [W] inside its frame and what the handle owns (or none): the
    contract's post for the handle [g'] the memory then holds. *)
Lemma grK_exit : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g g' : G) (got : list Z) (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32)
    (Pm : machine_state -> Prop) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt asegs (grA_ret lo usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp F fc (zlen got) W P m)
                         ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono asegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  gz_used g' <= gz_used g0 + zlen got -> zlen got <= len0 -> grFrom g' ->
  (forall m', munch W m m' -> wmono asegs m m' ->
     if hb then bytes_at asegs m' Bf (gz_bytes got) /\ GzReadContracts.rd_arr asegs m' Bf len0 else got = []) ->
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
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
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
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall m'', munch W m m'' -> wmono asegs m m'' -> ART RT Σ' m'') ->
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
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -272)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -272)) tp lo Henv1); [rewrite grK_sp'; lia| | | exact MI].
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
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ (proj1 Henv) (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb)
                                                          ltac:(rewrite grK_sp'; lia))) as Hsep.
  change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hsep.
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D.
  cbn [fst snd] in D. rewrite <- Hfile in D. unfold GZ_STATE_SIZE in D. exact D.
Qed.

(** The caller's buffer in gz_read's body: accessible and of its class at the current runtime state. *)
Lemma grK_buf : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G),
  hb = true -> grI crs lvs Σ' st m g -> acc asegs m Bf len0 /\ rng_class RT Σ' Bf len0.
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
  aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -272) x.
Proof.
  intros crs lvs Σ' st m g x Hb Hinv Hx.
  destruct Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
  pose proof (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  pose proof (LAWC Σ' c st m _ (wz (usp + -272)) tp lo Bf len0 x Henv Hcl' Hx) as H.
  rewrite grK_sp' in H. exact H.
Qed.

(** A stretch that writes nothing: the invariant at the new memory. *)
Lemma grK_inv_same : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G),
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> munch [] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g Hinv STKf MU WM MI.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & Hrok & _ & ART' & _ & SP0 & _).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
  { apply (disj_all_keeps asegs [] _ m m' MU WM). unfold disj_all. apply Forall_forall. intros iv _.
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
  grI crs lvs Σ' st m g -> frame c st st2 m m2 (wz (usp + -272)) ERRNO_IV -> x_have (g_x g2) = x_have (g_x g) ->
  grBA m g acc ->
  frame c sE st2 mE m2 sp X /\ (hb = true -> client c st2 sp Bf len0) /\ grBA m2 g2 acc.
Proof.
  intros crs lvs Σ' st st2 m m2 g g2 acc Hinv Hfr2 Eh HBA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hclaws as (Lcf & Lck & Lcs).
  pose proof Hinv as (_ & Hfr & _ & _ & _ & _ & Hcl & _).
  pose proof (Lmono c st st2 m m2 sp (wz (usp + -272)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => H)) as Fr0.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -272)) ERRNO_IV X Hfr2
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
  intros crs lvs Σ' st m m' g g' acc Hinv MU Hh' HBA.
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - pose proof (grK_buf_apart crs lvs Σ' st m g Hb Hinv) as DA.
    rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m' _ _ Hba). intros x Hx. apply MU. cbn [outside]. split; [| exact I].
      rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m' _ _ Hu). intros x Hx. apply MU. cbn [outside]. split; [| exact I]. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. destruct HBA as [_ Ha].
    split; [exact (Hh' Hb)| exact Ha].
Qed.

(** gz_fetch(state) from gz_read's frame, out empty: by [PGzfetchA.gz_fetch_stmtAE] (its full budget, which must
    be left); its post with the budget counted from gz_read's entry. *)
Lemma grK_fcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (ra' t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * Z -> St -> config -> Prop),
  crs + cr_of FGz_fetch <= cr_of FGz_read -> (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> mat_stable PM' -> fdfs_only PM' -> x_have (g_x g) = 0 -> frm0 fc ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st ra' (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                  t3 t4 t5 t6 F fc GRDA_FETCH m)) cf ->
  (forall r st2 cf2 (Σ2 : rts RT),
     ASTA RT Σ2 (fun _ => True)
       (fun ms' => gz_post asegs (envA Σ2) frame ra' (wz (usp + -272)) gp tp y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11
                     c st m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
                     (fun r0 s' m' a0' =>
                        GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A
                          r0 s' m' a0'
                        /\ (snd r0 = 0 -> g_eof (fst r0) = 1) /\ errno_cellA m')
                     r st2 ms'
                   /\ rt_after_f RT Σ2 (bv_unsigned (wz (usp + -272))) lo m (ms_mem ms')) cf2 ->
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
  assert (CALL : call_ok RT Σ' m (wz (usp + -272)) lo).
  { unfold call_ok. rewrite grK_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
    clear - USP16. Z.div_mod_to_equations. lia. }
  assert (PRE : GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g A st m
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
    (PGzgetsOkA's [gA_rel], here). *)
Lemma grK_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells asegs m A
      (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
               inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
               (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem asegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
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
  { pose proof (PGzlookA.glk_hd_ofA g m A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
    rewrite Hm in GH. unfold gunA_hd. unfold RLook.glk_hd in GH. exact GH. }
  split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [eapply GzHead14.head_cells_pad0_len; exact Hhead|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** After stores inside the head ([(A, A + 136)]): the invariant for a handle [g'] that differs from [g] only in
    fields the head holds, given the new head cells (as the walks leave them) and [g']'s field facts
    (PGzgetsOkA's [gA_head_move], here). *)
Lemma grK_head_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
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
    + assert (Kt : keeps asegs (GzKeepA.tail_K addr dblocks iblocks g') m m').
      { apply (disj_all_keeps asegs _ _ m m' MU WM). unfold disj_all, GzKeepA.tail_K. constructor.
        - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
        - apply Forall_forall. intros iv Hiv.
          assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
          { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
            rewrite <- Eo'. exact Hiv. }
          pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
          destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
          rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
      assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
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
    head as it was: the invariant for [set_aout k g] (by [GzRFrame.gz_rel_hz], as PGzfetchA's GZIP arm). *)
Lemma grK_zs_move : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (k bp : Z)
    nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat -> 0 <= k < 2 ^ 32 ->
  munch [(A + 136, A + 184)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' A
    (gunA_hd (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
             inp outp (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip
             (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head ni 0 ti bp k to p1 p2) ->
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
    + assert (GH'' : rw_cells asegs m' (addr (g_self g))
                       (head_cells addr (set_aout k g) nxt inp outp start skip how eof past rst pad0 pad1)).
      { unfold head_cells. rewrite <- Hfile. apply PGzlookA.glk_hd_toA; [exact Hm'| exact L16|].
        rewrite Hm'. unfold gunA_hd in GH'. unfold RLook.glk_hd. exact GH'. }
      rewrite Hfile in Hz, ZS' |- *.
      refine (gz_rel_hz asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                (KitAW.zrd_frame_of_keep addr zrd dblocks Hzrd) (KitAW.zri_frame_of_keep addr zri iblocks Hzri)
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
  (forall a : word, aclient (rt_live RT Σ') (rt_frames RT Σ') (usp + -272) (bv_unsigned a) -> ~ (d <= bv_unsigned a < d + n) ->
     m' a = m a) ->
  rt_after RT Σ' (usp + -272) lo m m' ->
  grI crs lvs Σ' st m' g.
Proof.
  intros crs lvs Σ' st m m' g d n Hb Hinv Hd Hn PRES (ART2 & MI2 & WM2 & STK2).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (Hcsp c st sp (wz (usp + -272)) Bf len0 (Hcl Hb) ltac:(rewrite grK_sp'; lia)) as Hcl'.
  destruct (grK_env_cpy Σ' c st m m' (owned (Some g)) (wz (usp + -272)) tp lo Bf len0 Henv ART' Hcl' LOW'
              ltac:(rewrite grK_sp'; lia)) as [Henv2 Hfr2].
  { intros a Ha Hout. rewrite grK_sp' in Ha. apply PRES; [exact Ha| lia]. }
  { exact WM2. }
  { exact MI2. }
  { rewrite grK_sp'. exact STK2. }
  pose proof (Lcsep _ _ _ _ _ _ _ _ _ Henv0 Hcl') as Hsep.
  assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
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
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (usp + -272)) [(Bf, Bf + len0)] ((Bf, Bf + len0) :: ERRNO_IV)
                                           Hfr2 ltac:(rewrite grK_sp'; lia) (fun x H => conj (proj1 H) I))).
  - exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hgf
             (proj1 (pf_api_read g Her Hm g eq_refl)) KEEP).
Qed.

(** The copy loop's register file (PGz_readAW2's [grA_mr]). *)
Local Notation gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (wz 4294967295) a0 a1 a2 a3 a4 a5 a6 a7
       x2 (wz bp) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz got) x9 (wz SHB) (wz (A + 28)) t3 t4 t5 t6).
Local Notation frM := (grA_frM A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** __asan_memcpy(buf + got, x.next, k) from the copy loop, by the runtime's contract: [k] more bytes of out in the
    caller's buffer, the state block and the frame as they were. *)
Lemma grK_cpy : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G)
    (acc : list Z) (rest : list byte) (w : list Z) (k nxt left op osz : Z) (j0 j8 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config)
    {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRDA_RC) u0 u1 u2 (wz (Bf + zlen acc)) (wz nxt) (wz k) b3 b4 b5 b6 b7 (wz left) (wz k) (wz k)
                 u3 u4 u5 u6 (Bf + zlen acc) left (zlen acc))
             F (wz e_asan_memcpy) fc None m (seg_rom asegs))) cf ->
  0 < k -> zlen acc + k <= len0 -> zlen w = k ->
  u8arr asegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr asegs m (Bf + zlen acc) rest ->
  bytes_at asegs m nxt (gz_bytes w) ->
  In (op, osz) (rt_live RT Σ') -> op <= nxt -> nxt + k <= op + osz -> op + osz <= lo -> 0 < op ->
  (Bf + len0 <= op \/ op + osz <= Bf) ->
  (forall (m'' : mem) (u0' u1' u2' a1' a2' a3' a4' a5' a6' a7' u3' u4' u5' u6' : word) (F' : bvmap 5 word) (c'' : config),
     grI crs lvs Σ' st m'' g -> (forall x : word, A <= bv_unsigned x < A + 248 -> m'' x = m x) ->
     rw_cells asegs m'' (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
     u8arr asegs m'' Bf (gz_bytes (acc ++ w)) -> u8arr asegs m'' (Bf + zlen (acc ++ w)) (skipn (Z.to_nat k) rest) ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR (wz GRDA_RC) u0' u1' u2' (wz (Bf + zlen acc)) a1' a2' a3' a4' a5' a6' a7' (wz left) (wz k) (wz k)
                    u3' u4' u5' u6' (Bf + zlen acc) left (zlen acc))
                F' (wz GRDA_RC) fc None m'' (seg_rom asegs))) c'' ->
     implMA act st Q c'') ->
  implMA act st Q cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readAK ()) [] "#6@:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000S10g000NS11g000mS12p,2RTO1g002BS13p-0pB1000Q13p,2Stg0038S14g003[S15g0049S16Q!s%1g004^S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g005CS1?Q14Q15Q19!s\%@O1S1A!tM%S1Bg005ep,3ptrp,2DSp,2ISO3S1Cg007<S1DQ10O1Q1DQ!sa%EQ!s9+0!s%1E!s%$>!s%1!s85!s%6g007\Q!um$8HS1F!ud$!u\&GO1Q1>O2S1H!u@';O1!vj$8mS1Ip201g009b!vg$f0O2f1!s1$Q1I!w-+!s+/g00;5S1Jg00;OS1Kp,2hbg00;oS1LO3S1Mg00<OS1NfZfYfXfUfTfSO6g00>4S1Og00?LS1PfUg00@cS1Qg00A@S1RQ1=p,2spO2S1Sg00AjS1T!x11F!wN$S1UO1S1VO1!uZ%WO1S1XO2S1Yg00BHS1Zp,4addrg00CgS1[!wh3p,2g0O4O1S1\p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fKfJfIfHfGfFfEfDOFO4g00E>fY!w0$FYfZ!s/$H4S1]!{4$f\g00IJS1^f[fZO2Q!vp$J^S1_g00KeS1`g00M9S1ag00NMS1bQ1=g00O3S1cO2S1dQ!s9$Q1YO2S1ep,2gpp,2tp!tR%!sD'\O2S1fQ!se'PRS1g!vg$!s%}!z9&hO1S1iO1S1jO1S1k!wu%!s$/S1l!s;5!s$62S1m!uF'Qp,2Bfg00Q0S1nQ10fVO2S1oO2O2S1p!sM%fRO2!s0&SO2S1qfCfBfAf@f?!s=&QO2S1rQ1pQ1qQ1r!t++g00REQ1\Q!vD&!uB$O2g00ReS1s!t4%t!sU+!sP':O1S1u!sD%v!sD'oO2!t+$!s4%sO2S1w!s`4!{?%!vJ$xO1S1yO1!sm%zf>f=f<f;OOf:!x-+T8S1{O2S1|f9g00UWS1}Q1>O1S1~fXg00V9S20Q1PO1O7O2f8O5g00WWS21g00X3S22fT!uF$XQS23!tW$!vd$XO2fUO2p,4len0!zO$Q10!sC&WO2fVO3g00XmS24Q1Pf\!wN'ZAS25fZO1O4!sZ%g00[YS26g00\9S27Q1@fZO2!{g$\YS28!t2&!t&&[O2O2O3Q!s}%^!xP'!sD&\O2O2f[!|^$]6S29Q1Pf_fYQ25f[O1!s>$^MS2:g00^dS2;!#6M$O2S2<g00_DS2=!s9%fXfW!sU$_dS2>!};%d!tH%3fYf[O2Q!v-$f\f]O2Q1QfZfYO2!s=+!}]$p,2loO2Q21Q22f\!vg$a=S2?!sK%!u0$!va+S2@!sq$!sf%]f\!sf$Bf!s{$1B!#8%F!s%'HQ1IQ1Nf}f|f{fxf@fvO6!#8I$aWS2A!t2$\Q1RQ1=f!tI$B!tt&B!z&46Q1j!|i'S2CO2S2D!z1$2E!x/$AfCf1O1fzf1O1O3!#8E$i201xpB1120Q1OQ1PfBQ1YQ1ZQ!#6@hofnfmflfkfjfifhOFO4!y$&C!x}%25g00b2S2FQ10fxfvO3!z1$!sK%D!yM1Q!sL%yfwO3O2!wl$bOS2GQ1@g00bmS2HfvO1fxO3O4Q!#79%p+01AQ1^p+01@f~!{i&_Q1`Q1aQ1dQ!#6c/DfCfBQ1fQ!#4I2!zw&zO2S2I!vv%J!#4%$!~/'!#41%uO2S2KQ2J!s6&wO2S2LQ2KQ1tQ!#3L'2IO2Q2LQ1wQ1zf:f9f8f7OOf6Q1df]Q1~fEQ!~O/5!~O$cMS2MQ1Pg00deS2Np,5nstepg00f<S2O!#>+$\f[f~fZf6O:!#>#4!s+5i213c''!xt$1i222F!s2%2i233u6!s3%3i243u5!s3%4i253u4!s3%5i263u3!s3%6i273a7!s3%7i283a!sg&8i293a!sg&9i2:3a!sg&:i2;3a!sg&;i2<3a2!s3%<i2=3a1!s3%=i2>3u!s@&>i2?3u!s@&?i2@3u0!s3%@i2A3m!uE&Ag00gXQ!|W&gQ!#Dj3!s%X!#;g:6Q!#;?I!s$@S2P!#4=%S2Q!u1%!s6$Q28Q1S!u<$WO1S2RO2S2SO2S2T!uW'Q!sG$u!|#$iCS2UO2S2VQ2A!#7h'j_S2W!sL'S2XQ22O3S2Y!sh&28g00k?S2Z!|I%,2ΣO2S2[g00lWS2\!#6%'S2]!tD+!s9$g00n!{|$^Q!td%_Q21Q2Dg00oLS2`!wE'!#?+$2aQ!#@>/G!ur'bO1S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2!tN$QQ2jQ!{z$Q!{u,Q!{p'HfGfjfFfIO:f0!sS'AQ2TQ2i!s\=LfKfnfJfM!s\%!sS%AQ2VQ2h!s\=PfOfrfNfQ!s\%!sS%AQ2YQ2g!s\=TfSfvfRfU!s\%!sS%AQ2]Q2f!s\=XfWfzfVfY!s\%!sS%AQ2_Q2e!s\=!~v']!s\%_Q2ep,5Hlawsg00oiQ1P!sO$!#G}'Cl!#H?%p,3envp,5framep,6clientO8Q2Ag011E!sa83envO5S2k!sL%2d!sL@l!sL%4?!tR@O5S2m!sP%5`!ss:4S2n!sI%7<!uJKO7S2o!s[%8]!s[CO6S2p!sS%:9!uK@q!sL%;T!sL<!tO+6S2r!sT%=7!sQ&!sK$!sE&3S2s!sE%>Y!sE9t!sE%@<!sE9u!sE%A^!sE9v!sE%CA!vMB!xi'6S2wg01Dc!uPD!sZ,7S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35!{A=af`p+01Df_fb!{D%kQ35!{z$lQ34!s_=efdp+01Hfcff!s_%!sV%AQ2mQ33!s_=ifhp+01Lfgfj!s_%!sV%AQ2nQ32!s_=mflp+01Pfkfn!s_%!sV%AQ2oQ31!s_=qfpp+01Tfofr!s_%!sV%AQ2pQ30!s_=uftp+01Xfsfv!s_%!sV%AQ2qQ2~!s_=yfxp+01\fwfz!s_%!sV%AQ2rQ2}!s_=}f|p+01`f{f~!s_%!sV%AQ2sQ2|!s_<p+01Bp+01Ap+01!w`$@p+01C!sk%!sb%AQ2tQ2{!sk@Fp+01Ep+01!wl$Dp+01G!sk%!sb%AQ2uQ2z!sk@Jp+01Ip+01!wx$Hp+01K!sk%!sb%AQ2vQ2y!sk@Np+01Mp+020p+01Lp+01O!sk%!sb%AQ2wQ2x!sk@Rp+01Qp+024p+01Pp+01S!sk%wQ2xp,6Hc!#7m$1FG!}DK6!~P%Gf!sW&!~o-!sK,4S3!sN&IJ!sNB7g01Jm!tL;!sO'5S38O2S39!ug@Wp+01Vp+029p+01Up+01X!ug$36Q39Q2AQ37Q38!sk@[p+01Zp+02=p+01Yp+01\!sk%7Q38p,5HenvEg01LQS3:!u05!#5O/7cl_livep,9cl_!uu$s!#A\+p,1cp,2sEp,2mEg01MnS3;!#]747dblocksp,7i!s0%g01OIS3<Q1C!#]V$2O6S3!#^r$p,2tp!#BP$@Q2A!tY'!t9/Q!sQ57S3>Q!#C{%>!s>$!#Vf&1OkO2O3S3?!xB%QGS3@Q2!tv&!#Sg$3AQ3AQ2:Q2<Q!#Sk&!#_^'1QhS3B!sU+f0O3O1g01RES3C!s=14S3DQ!#T@%!#Dw&3EO3i2B2pnpB012BQ3=O3!tY%RbS3FQ2<!w//1cO1Q3E!sI$Q3FQ!#U]%1O2S3G!wN11c!tV$S;S3H!tA1IO3g01TVS3JQ27Q2<Q3EO2S3Kg01U0S3L!s<%!tF3O2S3MQ27Q3AQ3=O2!s$/S3N!z7@`p+01_p+02Bp+0!#Q1$a!z7%>Q3!~p$_Q!~x$2Jp+02Ip+02Hp+02Ep+02Dp+02C!}V$Q!zU^!t#$,1cp+02F!t'$Q!zPIQ!zK%+02DO2S3OO6S3P!#S,$!zL1!~c'!zN'!t7$,2m!s0$E!zU$Q1KQ1DQ2<O1!#gy%1UGS3Q!yt12BfQ2@O4g01UgS3RO3Q3Ri2C2hbn0112C00020000S3SO7!yG%WGS3!#B54!uM+!vC'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v&5!v[-1\Q3OOB!tL%X`S3U!tD3Q3OO4Q!#N,+1Z@S3V!tj4!vw$4g01[WS3W!{g'\oS3X!uC:6rd_eofQ3O!t^$!uy$Q1M!#6T'!xU'G!~i'!#]E+5!#pb%!t2$^OS3Y!y4-+02!|l&1JQ1DQ3GO1S3ZQ!|R'+02IO2Q3I!sK,0Q!#P'&!sC&2[!sC,Eg01_dS3[!se1[!}H1\!sW%!#P~%1a<S3]!sH1^p+02KO2Q!s?'!sp%!#OZ$!}~+!#3c&!sC%S3_O2Q3LQ3Kp+02J!#[g$1bWS3`!vp'!y'$Q3EQ3_Q3=Q3PO6!~81!s$,!~?@ep!#@,%2Gp+0!wB$1!#Dm$!}faK!x7'!~k$G!}fTFO2O6!}`JI!}`+H!}`%!|i&Q!|d~!|d/!#5K$!|d$!u5'GO2S3a!|q$Q!|l7a!|l-Q!|g9GO4Q!|b&Q!|]Ea!yR%!|];J!|]?Q!|X-L!uB$!{n+!|P1L!|P?L!|P3Q!|K-!s`$!|</Q!|$%N!|$1L!|$?LO2S3b!|$/M!sU$!{{7b!{{$!z2JaO6!|L?!z39J!z3+I!z3~!z3=!#<]$!z30HO2S3c!z3=c!z3EH!z3P!yq%!z3<K!z3KM!uB$!z3:M!z3?M!z3?M!z3:O!z31M!z3?MO2S3d!z3/N!z3<d!z3Oc!z3=!#7W?ip!#Oq%2Kp+01gp+01jO:f0!zd8L!zd+K!zd~!zd=!xH$L!zd0KO2S3e!zd=e!zdEK!zdPe!x6%!zd;N!zdKP!uB$!zd:P!zd?P!zd?P!zd:R!zd1P!zd?PO2S3f!zd/Q!zd<f!zdOe!zd?!y\~!y\1N!x0$!y\0LO2S3g!y\=g!y\EL!y\Pg!tW$!y\<O!y\KQ!uB$!y\:Q!y\?Q!y\?Q!y\:S!y\1Q!y\?QO2S3h!y\/R!y\<h!y\Og!y\;!#5@?mp!#]F%2Op+01kp+01!#bF$!z5~!z5/!~O$O!z50NO2!z2=!sK'OO2S3i!z?EO!z?Pi!wi%!z?;R!z?K!#37%!z?9T!z??T!z??T!z?:V!z?1T!z??TO2S3j!z?/U!z?<j!z?Oi!z?=!x9APO2S3k!x9EP!x9Pk!ww$!x9<S!x9KU!y%%!x99U!x9?U!x9?U!x9:W!x91U!x9?UO2S3l!x9/V!x9<l!x9Ok!x99!#3P>21p!#i'%2Sp+01op+022!#3P$!xj>RO2!xgES!xgP!t%'SO2S3m!vF%!xt;V!xtKXp!|I$!xt9X!xt?X!xt?X!xt:Z!xt1X!xt?XO2S3n!xt/Y!xt<n!xtOm!xt;!wtAT!wtXTO2S3!yK$V!wt<W!wtKY!xd%!wt9Y!wt?Y!wt?Y!wt:[!wt1Y!wt?YO2S3p!wt/Z!wt<p!wtOo!wt7!}h@5p!#s$%2Wp+023p+026!}h$!xM?V!xMXWO2S3q!uw%!xM;Z!xMK\p!{]$!xM9\!xM?\!xM?\!xM:^!xM1\!xM?\O2S3r!xM/]!xM<r!xMOq!xM9!wJOXO2S3s!w0$!wJ<[!wJK]!x:%!wJ9]!wJ?]!wJ?]!wJ:_!wJ1]!wJ?]O2S3t!wJ/^!wJ<t!wJOs!wJ5!|o@9p+028!vu%+027p+02:!#;Y$!w{LZO2p!yn$!wx;^!wxK`!sn%!wx9`!wx?`!wx?`!wx:b!wx1`!wx?`O2S3u!wx/a!wx<u!wxO!vd'[O2!x&7!vo8_!voKap!z'$!vo9a!vo?a!vo?a!vo:c!vo1a!vo?aO2S3v!vo/b!vo<v!voW\!vo5!{q@=p+02<!v}%+02;p+02>!#9b$!wH5a!wHKdp!yS$!wH9d!wH?d!wH?d!wH:f!wH1d!wH?dO2S3w!wH/e!wH<w!wHW_!wH7!v<0e!vj$!v<:e!v<?e!v<?e!v<:g!v<1e!v<?eO2S3x!v</f!v<<x!v<W`!v<3!z\@Ap+02@p+02!z>$?p+02B!#7O$!vm,g!sF$!vm:h!vm?h!vm?h!vm:j!vm1h!vm?hO2S3y!vm/i!vm<y!vmWc!vm5!u{6i!u{?i!u{?i!u{:k!u{1i!u{?iO2S3z!u{/j!u{<z!u{Wd!u{1!yh@!$0h+!yM$!sf$F!#H&&!vT1k!vT?l!vT?l!vT:n!vT1l!vT?lO2S3{!vT/m!vT<{!vTWg!vT3!u\6m!u\?m!u\:o!u\1m!u\?mO2S3|!u\/n!u\<|!u\Wh!u\/!y0@!$6|+kp!$+@%2J!#N4,!v5-o!v5>30!v5932!v5030!v5>!$Lj$}!v5-31!v5<}!v5Wk!v51!u=61!u=:3!u=11!u=?1O2S3~!u=/2!u=<~!u=Wl!u=,!xJ@!#w0$!x%$p!#y3%2N!xJ+!un03!un:6!un14!un?4O2S40!un/5!un;40!unWo!un/!tv17!tv15!tv?5O2S41!tv/6!tv<1!tvV!{K$!tv$!wd@Qp!#n-%33p!#oW%2R!$LE$!uO-9!uO17!uO?8O2S42!uO/9!uO<2!uOW3!uO,!tP99O2S43!tP/:!tP<3!tPW4!tP%!vw@Up!#oY%37p!#f~%2V!#Au$!u%6;O!vP0<!t~;!sY-<O!v\X7!u2%fa!$;n`3=!#K_%3:!w9$!tVT8!$;n:!$Mv'+03;!t/$!t&T9O2O6S44!t,1!$,U$?!s+$@Q!$Mz-!$M<,+03?O2O3!$M3%44!#4<$!$M-8!s[->O2S45!sS+!$M26!#@n,3>O2O3!xx,45!xl&!$L]&44O2!s$/!z%@Zp!#f]%3<p!#k]&[!$0h$!vk/=!sH$!vkT;!wo5!vhKBO2S46!vk+!tHS<!x5%7!wIJAO2S48!wILA!wI28!wI37!wI3!ujHC!yT-!ugS=!ug%9!ug?46!uXLB!uX26!uX39!yyL^p!#ce%3@p!#h;&_!#4|$!v1EFO2S4:!v4\@!v4%;!xuJEO2S4<!vCLE!vC2<!vC3;!xs4!ub?G!xm^A!u_%=!xm@:!uPLF!uP2:!uP3=!xkJbp!#`g%3Dp!#db&c!xk%!v%?IO2S4>!v+\CO2O6!v%@>!v%LI!v%2>!v%2!tjSD!tj$!y+1!zVCJO2S4?!u%LJ!u%2?!u%bE!u%/!x]@fp!#^f%3Hp!#b-&g!x]%!uZCL!%7\$!uWHM!uW1!sl-!$M4%!uc^H!uc1!t^HN!t^<N!t^dI!t^,!wA@jp+02i!vh$p+02hp+02k!wA'!u7CP!u7<Q!u7dL!u7,p+026p!#?:%O!v>$!suTM!#?:3fAO8g01d8S4@Q1P!s}$!%0B$1RQ1=Q1eO2S4AO4g01eLS4BQ10Q4A!s+$!sW'!%1'$f0O4i2D1zpB012Df0Q1Yg01ehS4CO6!sT,O!t,&YO4p+02<!uI'Q!sq$!uITO!uI5C!uI$gQS4D!tp'O2g01hgS4EQ10Q2[!s+$3Q28f0Q!%1Q,!u1%p+02F!#XJ,3UO2S4FfUO6!#N\%4F!s\/g01iE!t8&R!%>Bnp!~j&3Gp+03Fp+03Ep!#8]%3!ut$Bp+03AOFS4Gp+02lO5!w/,!tY%QQ1YQ26g01jeS4HQ4!%36$2!x@$l@S4I!#[2%1S!sS/lkS4JQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%wg01mJS4KO1O1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1!s$~!s$~!s$~!s$~!s$~!s$\S4ZO1S4[O2S4\O3S4]!#7Q3RO2S4^O3S4_g01miS4`Q!%dl%J!%e'&f0pB012!s9/!$wI$nNS4a!s<%f1!%$^$i2E1y!sU$E!s[%S4b!t=$Sg01nlS4c!tN%O2Q4\Q4^g01oFS4dQ10!s%4Q!tJ0!s19Q!sS&!s~$g01ol!tl'20OQ1Q!tf$2S4eO4O2i2F1m!s`$Fi2G1!%&#$GS4fQ1YQ1Y!sk%!%a4$4gQ4[Q2Rg0213S4hQ1!%h,,26Q26!t`;1!sm&26f0O1!#>Q%0S4iQ4ZQ2R!sD'RO2O<S4jOBO<g021XS4k!#D27WO2O2S4l!#D5_R!#D5$S4mO2S4nO2Q23Q26Q4lO1S4oQ1QQ26Q3MO1S4p!s?$mO1S4qO2S4rO2S4sQ4`!uz&3J!uw$3g022?S4tQ4lQ4o!uN&4oO2Q4nQ4rQ4d!sW$1!vY/g022aS4u!va&26Q1Qg023AS4vQ3MQ4p!sn'pO2S4wQ4mQ4q!s:'qO2OBO<f5O4Q4sQ!vO:X!vO%x!#el+!x?$y!uk,xO1S4z!uk'KO1S4{Q26!sQ%1O2S4|O2S4}!uj5Q4tQ4xQ4z!ta'zO2Q4yQ4|!ue8Q!u`1Q4vQ3KQ4{!sd'{O2S4~!tF$!tN,!yV+!t^+!uk$LO4Q4}!uk&!%0H$3GQ3IO2S50p,5fk_ofg023dS51!u<$52g025AS53!uq%!uf%50O1S54Q26!s['Q!sV$1S55O2S5!tz$53!sh%7!uy952Q56!uhK50Q54!uK&54O2!tE0Q55!sA'!tL$8OBQ53!tQ'!v%+!t_&O<p,4HfkEO4S59Q57Q4kQ2AQ3J!uw-6]S5:O1!uT12S5;!sP48:S5<!sP6=!sP49WS5>!sP6?Q!#sP%2p,5cr!sA$:!sA%@!sA6<!sA%A!sA6>!sA%B!sA&1QQ1Q!sz0!sl2!s5<!th&C!so+!t20!s]CD!uq%!|J$Lp,5lv!tN-!s3&!u<&E!s84F!s8,!su&G!sr%!s>,>!so6H!s]4!{;$JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO!#wq'!{4-:!{4%R!yi&S!sI6<!sI%T!sI&U!sI6>!sI%V!sI&WQ2AQ!xC%!x-%!wq%!w-%!vU%!w}'!sm%!vX,O1S5X!s;0!tM&YO2S5ZQ!s-%[!sH0!}H&\O2S5]!}s+!vf0O1S5^!sc&_Q!sQ%`O2S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2S5ig02;4S5jQ5;Q5QQ5SQ5h!~O8!vz0Q5!#:c&5R!~+658O<Q5jQ5=Q5PQ5UQ5g!szB<O1Q5T!sz'T!sz??Q5OQ5WQ5f!szB>O1Q5V!sz'V!sz?@Q5N!s+$eg02;]S5k!s4$@Q4cp-0Q5@O2Q1J!s1%Q5@O3eO3!s_$AQ5M!s+$dQ5k!s/$A!sZ'A!sZ,AQ5A!sZ,BQ5L!s+$c!sZ$BQ5B!sZ'B!sZ,BQ5B!sZ,CQ5K!s+$bQ4aQ5CO1!s=$DQ5J!s+$a!s=$D!s=&GQ5IQ5]Q5`!#7b9FQ5[!#7bKEQ5Z!sSJ!{Z0Q5X!wC'X!wC$!{`,Q5!#BH&!zz%lOB!sF4!s;1!wx$\!s['!{O$mO<!uU:HQ5_!u$T!yE$^!t0'^!u$6!t`85mO<O6!s$3p,4HresO4S5nQ!|t$<CS5o!#<h%p!#8H$Q54O2S5qQ5o!#333r!sI'XO2S5s!sI%!#530t!sI'RO2S5u!sl0!~z&v!sI'^O2S5w!sI0!#4/%x!sI'!wO$y!t70!sl&z!sI'VO2S5{Q5o!#Ah$5|!s?&4{O2S5}Q5op+03cO1!s>&!#@N$cO1O2!s~0!tI&~!s~'TO2S60Q5o!#>0$!sc'!#?i&61Q5oQ27Q1@p+03^O2S62!sN/62!t1&!#D84fO2O2S6!s}063!sU-!#GpUb!#Gp%64!s|04!s|'3MO1S65!v;'pO2S66!wB0!#8%$67!uw'\O2S68!vB0!sI&9!sI'5O2S6:g02<hS6;!%mZ'6<!sG&1S!#F[%2!s?$!tf'XO2S6=!%sv-S6>g02=YS6?Q!%lv%kO1S6@O2S6A!%|r$Q2aO2S6B!sl&6@O!%}3%Q2`Q2a!s7$S6CO2!sy'D!s/'E!tG'!sg$Fg02>AS6Gg02>]S6H!sc%f1O3pB0000i2H2HapB012HS6IQ6FQ6G!tD'CO2S6J!u2+!sI$KQ!u,%2cO2S6LQ!tr+2c!tr,d!tg,M!s/'N!t&&!tR%2c!tR,!tL'O!tL02dO2S6P!tL1QQ6;!%~5&9O1S6RO2S6S!w>'\!w>+6R!wI,WQ1\!s7$S6!{O$U!wT1VQ!wO,jO1S6WO2S6X!uP,6W!wD3!sH$Y!u[,Z!s/'[!u[06W!u[5\!w%1YO2S6]!u[1^p,5HBf63!#Ey,2BfO2S6_Q21!%P=$!wc%`O2S6aQ2AQ6_Q6`Q4_f0!s1%f6Q4cg02?AS6bg02?gS6c!y/'O2Q6BeS6dO1S6eQ6Zf:Q!s3%fQ6Mf=!s3&gQ6Dp,3HbEp+03SO!%eC$1!t_/h!s9'@!t`&iQ2A!$Y60!%ZI%!$Y62S6jQ2Ag02@H!$5V%!#uq-!sW56S6!%pW$2AmS6l!%+:$mE!sJ04S6!%p'$2C@S6n!#43$!%]5$!sL1oQ23!#RU$D!&;L:!sT'2g02F8O2S6pO2S6qO2S6rO2S6sO2S6tO2S6!~f$v!#Sa$GUS6wg02H5S6x!&@q$6xO1g02HaS6yQ10f1O2S6zg02I?S6{Q10!sE$I]S6|g02JAS6}!s;'JlS6~g02KKS70Q70g02KkS71g02LKS72!tB%M6S73Q10Q17O2S74g02MYS75g02N@S76Q10Q!s+&4g02NcS77!sU$XO2S78O3S79Q!s9%2RO2S7:O3S7;O4g02OFS7<O7g02OfQ!tg&Q71O2S7=g02PHf0f2Q4cQ1KQ1L!&,4%Kg02Q:f0f2O2Q1LO3dg02Qf!t/$2f1O3O4S7>i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1!|X$L!u6$JQ10f!#\p$Qf!uF'?!u;&@O3!|`$Lf0Q1SO1S7Ai2M7__arith!sz$Mi2N!{E$B212Ni2O7__sat70!s7$Oi2P!s7%68!s7$Pi2Q!s7&5!s7$Qi2R2H!~:%Ri2S1H!s1$S!#^0$n200100001012!s/$00i2T1a!sb$Ti2U!ss&4!s7$U!sy'V!s=&6!s7$Vi2W!s7&7!s7$W!tZ'X!s=&9!s7$X!u&'Y!u;&1!s7$Yi2Z6cstr1!t4%Zi2[!s6%3!s6$[i2\!s6%2!s6$\i2]!s6%!sf%]i2^!s6%!v3%^i2_5cstr!tD%_i2`!s5$!v@%`i2a!s5$!ty%ai2b!s5$!uA%bi2c!s5$!v\%ci2d!s5$!th%di2e!s5$!tg%ei2f!s5$!tf%fi2g!s5$!te%gi2h!s5$!td%hi2i4cstr!s4$ii2j5Hres!sC%ji2k5HfkE!s5%ki2l3LV!s3%li2m4Hbd!s4%mO4Q4]Q!#yW$4\Q!#{g-UQ1Yf0O4!xP$Df1Q1Sf0!#{Z-TQ1YQ1SO4!%H?$!#{X%V!sb%!#@qRTO2O6S7Bp,2sp!#{`/p!%iq-fHp+01C!u$&1Y!|p$3!{W%!#{O%!#`1:YO2O2S7C!#cZ/7BO2S7DO2S7E!#`:'7CO1S7FQ1QQ!#bw$7DO1S7GO2S7HO2S7I!#I}87CQ7F!#IF%7FO2Q7EQ7H!#`3K!#bh$wQ7DQ7G!sm'G!#_p%7O4Q7I!uR;Z!uR%J!#b]+[O2S7K!uI,JO1S7L!t9$!#bU&[O1O2S7MO2S7N!uH:JQ7L!tY'LO2Q7KQ7M!#bUQ~!t;$!tC,!#bJ/!tS$!uX$NO4Q7NQ!#_I$5nQ5iQ5pQ5qQ5rQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q!#J#'e!#J#1e!#GG$~Q!#Ib,!#IR1`O2S7O!#G}-7O!#IR;h!w,%P!sU0P!#IR`!$cZ$2S7Q!s|0Q!s|$65Q66Q67Q68Q69Q6:Q6<Q6>Q6AQ6EQ6IQ6KQ6LQ6NQ6OQ6QQ6SQ6VQ6XQ6[Q6\Q!#B8,!#Ak-23!}p&2!#As&Q6eQ6ZQ6fQ6MQ!#A=1UO1Q6vQ10Q6wQ!#=y-Q6zQ!#=e%Q6|!#;r'6~Q70!s%$1Q72!yP$9g02RES7RQ74O4Q7<O7Q7=Q7>pB212I!s+$J!s+$K!#;3+23Q7?f0O2!#:s$Q7A!sH$M!s+$N!s+$O!s+$P!s+$Q!#:3$!#:-70!#:-+!sR$T!s+$!#9v%!s+$V!s+$W!sv-X!t0-Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#;7$b!s+$c!s+$d!s+$e!s+$!#>>$g!s+$!#=,$i!s+$j!s+$k!s+$l!s+$mQ4AQ!$3O$!#5F,!#7#'V!#5N$!#7H&0!sT'O?!$NJ0!#79%!#6[%!$Mq-p+01H!sM'W!sR$!{#TUO2O6!t$2!#EU-f0ffp+032O1O;Q!&M9$2@!$3L%!zJ$S!#H+%O2!z4,!}a$v!zr$hQ6u!$:g>38p!$XG%3Zp+03!~Y$9O:f0!sb'AQ6iQ6t!sk@<p!$UY&^p!$Vg&=!sk%!sb%AQ6jQ6s!sk@@p+03?p+03bp+03>p+03A!sk%!sb%AQ6kQ6r!sk@!$5?+!vV$Bp+03E!sk%!sb%AQ6mQ6q!sk@!$6@+jp!$6E&!&@d$!sb&AQ6oQ6p!sk@Lp+0!#9E$np+03Jp+03!&@s$!sb$g02Rl!#K:&AF!#K?&!#Kj0p,5HartEf1O8!x=&!xo$Q2UO2S7S!#jl$6hQ7S!tZ@!$;p$p+043p!$>J&R!xS'7S!#;`9!$Q+$S7T!#zh^44!#7J&!u%$V!#<D+TO1S7W!#>g,UO1S7XO2S7YO2S7Z!#<E9TQ7W!#<E&WO2Q7VQ7Y!#>gTUQ7!#cx&7X!#<5%WO4Q7Z!v,;:!v,%[!#>g'4;O2S7\!uI,[O1S7]!#>g-4;!#>g$^O2S7_!uH:[Q7]!tY']O2Q7\Q7^!#>gU4;!tC,!#>g-!tS%!uX$nO4Q7_!#>g^4E!#>g04E!#>gC4@O2S7`!#=:/`!#>8,10p+04BO2S7a!sK0a!#?4:4!&Ul$7b!sU0b!#?4_4!$N7%S7!#dB-Q7c!#?4~!t4'!u|+RO2O1!#?CG46!#?CEg02TES7d!#?H7!#?_@!#U9$!w,$eQ!#?e-S7fQ1}Q70O1Q7fO8!#?uG22f0O2S7g!s3&!{|$h!#]b,Lf0!v#0ZO2O1fGO!#O8$!#@H~!#@H;i2n!#R+$!#Q9$n!s+$!#@X~!#@X:!y=%1n!v9&3!{c%ieQ7ig02Tip+04<!~G$p+04:p+047!y8$p+045p+03Rp+03Q!#9<%l!#A:$46!#^$0Q!#^C&!sj$!sA0!#9_%!s_'7!s_=;!sA2!#:5>!#Ak$p+049p+03Up+03!&?_$!t8+9!t8=>!sA1g02VR!#<?,+04?!v1+3p+042!#C8$+03J!&SS%2WoS7j!t9&!sO-O4!tP,!s=0!u~%!sY+!w:$4!sG$!sY/!s=1!ux?\p+03[p!uD$!#Ba&!&V0$!t2+>p!x7+!t2/!uR$!xS%!ur$YC!v7+Dp+04Cp+04BQ1!&eU<p!#@%&mp+03l!&e^<!tT$O2S7k!z6%l!sK%p!#;Y$S7m!s6,;O2S7!s{$kp!#Au&ip+03hp+03g!sO,9O2S7oQ7lQ7nQ7o!&f,/7kO2Q7n!&f,$p!#CQ&ep+03dp+03cOOp+03bQ1|p+03aQ1~p+04@!&fB-S7!uV$`p+03W!%J\%]!v@2Q!sJ&O5Q2O!vM$g02Z^S7q!s=%!%'<'!s`-E!se$!vuCop!vz+!vuA?O2S7r!vu%s!uj$!v?'<O2S7!y:$lp!vm6Q7mQ7sQ7tQ7m!v[1rO2Q7t!v[,gp!v`1!v[%c!v[&b!v[&A!v[/p+03a!v4+CQ!v/%!#<{$!{4?ap!w9&!z<$3_!t/$!{4$!v`-Gp+04F!v`B41p+040p+03o!v`AAO2S7!&y+$7v!v],=!&z[&p!z{'wp!{V1p!vt+!vd$vQ7w!vV$!vj/uO2Q7w!vj,!{1-p+03f!vj%e!vj&d!vj&C!vj3c!vj+F!vj&d!vj$!#QO$7uQ!#hm+!uI%!$kP$Dp!$>f%!#B#$Q25!sD%1O2O1S7xg02[TS7y!s<'6!$Ic%7xp+04@!%0l%9!#37%F!vZ5!&ta$7z!u'$O4!#3z+FQ7z!tF+!sD%2O1!sH/G!st5EO2S7{O2S7|p+04BO4S7}p+03W!tS,H!s]5FO2S7~O2S8!sl&!t4-I!sU5GO2S81O2S82!tp0F!tp%g02]:p+04J!sa5HO2S83O2S84!sa0G!vn$8!v|$Ef0!#Iu:NO2S86O2S87!#M#_!$h1%S88O2S89!#J\'87O1S8:!#M#+88O1S8;O2S8<O2S8=!#J]887Q8:!#Ie%8:O2S8>Q89Q8<!#M&S88Q8;!sp';!#JP%lO4Q8=!v3;OO2S8?O2S8@!#M,+PO2S8A!uO,@O1S8B!#M,/PO!x2$CO2S8D!uN:@Q8B!t\'BO2Q8AQ8C!#M,VP!tC,!#M,/P!#M,&p+01DO4Q8D!#M00o!}00J!u&%!#Ln-Q8EO1S8FO2!#M]S[!#M]1[!#M]DVO2S8G!tM0G!#M8;^!~;$8H!sU0H!#M8`Z!zy'I!s|0I!#M8~!$$d&+04d!yi$!s0$!}w0f!#MJ$!#MLHK!#ML'!s%53QQ6xg02^_S8Jg02_KS8K!#{}$`4S8L!s1&]!sU$T!&v^$2S8Mg02a>S8N!zI$NO2S8OO3Q!sa$Q!s<&MO2S8P!s4'KO2S8QO3S8RO3g02agS8SO2!#O/&O3!#~I,bSS8T!sp$!s+4!#~a$3O2S8Uf7g02c1S8VQ10O1O4f7Q!s2+S8Wf2!sg<7O2S8Xf4!sV/Yf7!sD&5O2S8Z!sv1O4f1!su1!s@%f7!s64!sk%!yL$[O4S8\!sp3!#i~'!#Q\W!$$Y$!&~g$8O1S8]O1S8^O2S8_Q7Rg02cOS8`!sR-:O2Q7:O3!#R+&8a!#R++!#S-\PO2S8bQ7RQ8_!t$+c!t$a!uR+!y~&dQ75Q!uB0FQ1x!sB%e!s9'VO2S8f!uU+!tPa6!x:$fQ74O3!uR$e!s}heg02d2S8g!#VS,8h!szbQ8g!x}16!'A@,8iO1S8jO1O2!t?+k!t?'g02dYS8l!t,9f!tGB4!v7$d!s}+mO7O8!s$,!#Xl@i2o4__x!#|m$oi2p4__x!#D,$pi2q4__x!#na$qi2r4__x5!s4$ri2s4__x6!s4$si2t4__x7!s4$tS8nQ!#55723f3Q28f2!$bl$2S8oQ23Q2Pf4O2S8p!#E[%!sJ$7f8!'=/%Q1Qf9f3O2f8!$:9&!sV%q!s3&9O2S8r!#7P'f6O2Q23f6!#3^$s!$:X&!s+D12L!s+$o!s+$p!s+$q!s+$r!s+$s!s+$tS8tf0!#C\+oO2S8u!#U]%!$|4$loQ1S!#8p/nO2O1p+04lp!#U_%!#SY$Cp+04Fp+04Gp,3HA0O=!wd$!#v#~!#v#@!#\S~!#\S?!&iy$!#HI'JQ84p!#H^2JQ1Q!s>+2Q28Q!#G\%O!#Xj4K!#HO4IO2S8vO2S8w!w>$!t%/K!t%$!s>&!t%$!x-/H!x-'F!}v%!s\'L!t35JO2S8xO2S8y!xF$O4!#YD-M!sW5KO!%/R$4H!t$/N!$87$!sR2LO2S8zO2S8{!uG&!tx3K!tx'IO2O4f1i2u2_!$7P$ui2v3Hw!$9J$v!yT60!yT/i2w3Hwu!sS$w!sf%!z/=!#Ny0p+0!%0O$2e=!#^P%!#T[$p,5Hnobs!#T`'!#Un'4H!#Qx%!#TW+K!'Bf$4J!uD&S8|!#TdB!x{$!#^7$!#Td/7|O2S8}!#T@+AO2S8~!s6,BO2S9!w$$!wP$!#UT,p+03!#Xe,@O2S91Q8}Q90Q91!#T]0{O2S92Q90!#T`+!#UB2!#T`$i!#T`%h!#T`%G!#T`-O4S93!uo,p!#UD&^g02fWQ1P!vC1!v4'g02h2!v3I8}Q8~Q!uf?!uY5!uNBp!#[`+1!zY$GOS!|9$93!t}5_g02iLS94Q1BQ1!&ps$2ifS95!u63!u#&90!w%&82O2S96!wV,DO2S97!sG$!wP-81O2Q97!t}%Q96!tq$f0f1OD!t;%kFS98!td+MQ4A!$%1$+04If0!'%d%2l`S99!#LB-MO2S9:!%;Q,!s8%;Q4AQ!#Uf,!#Nn%E!#Xx$!s{'7!#W,$f0!sQ$!sH+!%T-%i2x2m'!|v$xO2i2y2ms!s4$yO4Q1IQ94Q!'d3'!s0-94Q1_!'d;,!s2-!#ao+f1!|Y&Mp!#3J%9<f0f2O5!#_5?!#\\'4K!zC$f2O:S9=O2i2z3P!t{&zO2i2{3Σ!s5%{O2i2|2c!s4%|p,7MEMCPYA!xl,!z`~!z`Ip!}$$!#[l$A!wP&CO1!xp$g02n<p!}30_O3g02oZ!s<1`O3Q4cQ1>Q8}O2!s1'~!#_<&p!#it$!#_>$>!zn,CO2S9!s6&f0!%O%'D!sg&90O!y]4C!#_W%9?f1O6!#XW:KO!|%$@!#[a_F!#Sf%9AO2S9B!#Y8'9@O1S9C!#[a+9AO1S9!}3$EO2S9F!#Y989@Q9C!#XA%9CO2Q9BQ9E!#[^S9AQ9D!sm'D!#[^%iO4S9GQ9F!v0;!{N$HO2S9I!#[a+!}f$J!uO,IO1S9K!#[a/MO1O2S9!se$M!uN:IQ9K!t_'KO2S9NQ9JQ9L!#[dVM!tF,!#[d/M!#[d-AO4S9OQ9M!#[g>G!u0%PO1S9Q!#Xn+!s7%RO2S9S!#[mSX!#[m1X!t2%T!#[p@SO2S9UO1S9V!tV-U!sb%W!#[v7[!{#%XO1S9Y!s[-!t?&Z!#[|\W!{<'[O1S9\!t&-!$G+$9]!#\&~Q22!#CN4d!uc%^!zG%9^Q!&4=$!#\-FH!#\-BQ8J!#[A0!xh$_!s:1PO2S9`Q8QO3O3Q8SO2!sc:QO2S9a!s:'P!sC1!|2$b!sl$S9cO3S9d!st'!#\8'!#\:+!#ZO0!#[W2!#ZF$4O2S9ef7Q!#[8D!s+/X!sQ/!#\g/9ff7Q!#[;re!#Sy09g!#X4e74Q8e!#X4$!$]G%!'\qj!s%Y<O1!s$5S9h!s=7!s$OS9iO2S9j!#ZgI!#Z5D!#^~D!#^Fb!#\t$d!#^3,:O1S9kO2S9l!#]/pQ8gQ9l!yo+m!uQD!#\3'Q!#\-9!{0F!z?,dO3S9n!uA'!sa@9nQ7Rg0319S9oQ!#bg+aO2S9pQ15Q2bO1O3S9q!sv&!#]-0!#]2D!s+$o!s+$p!s+$q!s+$r!s+$!#GC$tQ!#5^77h!#[~%1f6O2Q9i!#\#'2!#[b%Q28f5!#\u%!#\r%7!s0%1Qf6f;O2f:!s[+<!s0+;O2S9r!#8#-f8f9O2S9s!#7q%s!#7q%!#\bI!#\nU!#};$i!#\`5!#9U'l!'sl%fhfip!'R1%3op!$2g&Cp+04D!#\_%?!w9$!#\_~!#\_~!#\_]!x4,7|!x'%7|!x'&eQ!#E0$!#BP49QQ!#A{Y!#Ai69VQ9WQ9YQ9ZQ9\Q!#?o~!#ts'`O!#ts&`!#?\~!#D1$t!s:&!#?e2OO2S9u!s:'OQ9cO3!s$%!#?r79`Q8R!#?@K!#ri;9f!#?-BZf3!#>z-vf7Q9e!#>z$!sM/[!#?I0w!s51x!sW/!#t612O2S9yO4S9z!#?md!#7]$!#:3$iO2S9{!#>y&uO2S9|!#:9$!#<YK!#rkFUO2S9}Q7R!#rf%9{!#tz/9~!t3`!#to$9}!su':0!#qJlFQ8^O1O2S:1O!#tIk:1!#rQ/8]O1S:2!t5%3O3S:4!uG0!#DUh!#?Z&:4!s}g:1!$M3/!srC!#?yD!wYO16Q8iO1S:5!#up-:6!#@cB!#ukH!#?`=!#?b|!#?_%!%5-$9iO2S:7Q8oQ8p!#?&%8O2S:8!sN&9f:O!#t`&Q1Qf5f9!+3?$:f;O2S:!$6]$f;!#@V$rQ!#?c,f!sB&9!#?X\!#?^Uep+04fp+04i!#?a,p+04h!#_R'!#?P+9p!$O6&;p!$Jw&!#?_&@!w6$!#?_~!#?_~!#?_fp!#nH$!#<}%A!#?c~!#?cx!%8Y'!#PD'GO1S::O1S:;O1S:<O1S:=O2!%8n+!s4$!%8n-:=O2S:>!%8n':?!s/%!%8k/:=!%8k2!%8h/!se,!zi$H!#AMJ1!#eB2d!#eB$!sw$!#AM4:?Q6gQ6Mf@!%8B$:@!$7@5p-0!~w9!#@b2a!#@k+9dO3S:A!#@p3!#@n8!#@tA8ZO4S:B!#?k,!#XR$!#@/':C!#A;@[!#A;-!#A8,!s9/!#@Le4Q75!#RJ+!#9Lb7RQ8f!#97'D!#:eC!#@7C!#?bb!$4%&9lO3S:EQ7R!#;=&yO2S:F!#XNJ!#;G7g031\S:G!sB7f9O6S:H!#>4AFQ8gQ!#Tg$!#T\$1jO1!#CO'!tfE!#=:,!xUC!t72:<!t7/!#=&qi2}4__p!$$r$}!}B<!$Qd%f5!$3$$22!#UT%f4Q28f3!%;[$:I!#Ur'5!#=7':f9O2S:J!$3S$Af<Q21f9Q6!'2U$8rQ21f7!#4?0!#<rm!s+$}f0!%E/&!%BT%Q8up+04l!$3L=!#57%m!#sS%:Kf[fkp!$3S/Fp,5H!$w]$!#Up4i2~!%;q%!$iG$~!s+$!#=H~!#=H4~i30!tS&3pB213!ss%!#=_~!#=_A1Q9?!x[$ep+03W!#xJ0g032@!#t=+p!$V>$e!$#P'Bf0O!$;9$Dg033]S:L!xF&!$,h%:MQ!$i+-H!s>$p!$X;$S:N!$gs-L!sB1O!z='Q!+Pe'+04A!t#&!%&^%S:PQ23Q!s=%AO2S:QO2Q:MQ:LQ:NQ:Og0348S:R!tK+@p!$f8&!t9%f8p!%,9'O8g035YS:SQ94!|u&!s/+2!'~c2!y6$4S:TQ8!&Ga%23f1p!$'X%:U!u',Dp!$Z:%:VQ4e!$%c%311kpB0131O2i321!~n$32S:WO2Q2?!tP11Q1!%NK$:Q3G!tP'1!tP%!$'R-NO2S:!'9O%!tP%:VQ28Q1Qf1g0363!%{f$Q6R!tT%!%>s$!tQ%31f!s3$3!tN%!%j{'28!&;],4LO2Q2\O2S:YQ1gQ1<O1S:!'2B$4!#|\%!uk%!x8&2S:[!si$UQ1gQ::!}s$!$fS%23Q1gQ9hO1S:\!sg-:[g037L!tq'g038fS:]Q10Q:W!x3$Q!s4%!w]7!xx$!v6$9!&N}%!#Er%!t^&!tp,!#az$O2!yq'f0!v31p+04?Q:L!t/6!y\%O4Q9H!t2/@!u;0!s~&!sR&!&CV&3W!#~+%!#}j%!$$wZG!#xa%:^O2S:_!tC%!#~F%pQ26Q:^O1S:`O2S:aO2S:b!#~G>9NQ:_Q:a!$$gS:^Q:`!#~3%:`!$$g%jO4S:cQ:b!$$g/9:O2S:d!$$X+!zl$e!#:@%6Q:dO1S:f!$$X/N!#W/$gO2S:!%p68Q:dQ:f!tP'fO2S:iQ:eQ:g!$$XVN!tF,!$$X/N!$$X-BO4S:jQ:h!$$X>H!u0%kO1S:lQ!#}G'!s7%mO2S:n!#LvSY!$$X1!&%p$:o!$$X@TO2S:pO1S:q!tV-p!sb%r!$$X7\O2O2S:sO1S:t!s[-s!s[%u!$$X\X!zu'vO1S:w!t&-v!t&%x!#gg~p+04_p+04a!~g/ap+04b!~g+!sG$^!}g%!#h#FIO!#h#3!%+<2!#Kc-9ef2!#L9-yf1Q8UO4S:z!#dze!#x2/!$W[$:{O3S:|!#u}/!sJ&8O2S:}O3S:~!#K?&;!#JSC8m!#]rB8mQ;0!#G@$!#G6R!ve0!#uX&2O2S;1Q1Qf0f3!#94$3!s='!#9@%f2f!&0A'f3f4O2S;!s2$2f5!#7{&!#F,D!#[g$fp+04jp+04ip+04gp!#[>&=O!%X#$!$QR~!$QR~!$QR^4!s$$3!%H=%uQ:SQ:PQ:Q!#sn~!#sn~!#sn:!~s'`!#3,%!#E@%!#shk9d!#Xp1S;4!#rc?!$3&&:B!#r^@!$3:$!#X0-xO4!#XV-!#X<a:{!#pB,}Q7:O3S;5!#XJf!#pB$:{!#lzg4!srm9n!#nbO!$-G,!s}G!tq'S;6!#lA~!#lA&f2Q!#Ud,!#6&+7f8O2f4!s6%;3Q9sO2Q!#lK'5f6O2f7!#UaE!#kIUQ1\!%R\$!#P[$ip!#kI&!#kD+!#k?%!#T|$<!v&$!#6{~!#6{~!#6{^3O4Q!$Lk&!#TN19!#TN5Q80f0O!$hh$DQ:LQ!#T52Q!%'p$CO4S;7!#T3/!s@/8!#T1+A!y[$AQ7gQ21!x2%CO2O2S;9g03:]S;:Q9:Q!$U^$1QQ8!%DM$;;O4!si%i341ipB1134S;<Q7}!#TV';7Q;8Q!#TQ&!%>O,!tY'f>Q!#Jk$!#HB4:lQ!#GmY!#G[6:qQ:rQ:tQ:uQ:wQ!#Ea|3!$G2%!$G:2eO2S;=O2S;>!#EQU!#EK89yf1!#EE,;?!#8SB!$CQ,!#z?F!$;q&!#4jHS;@!t|&7hQ23f1Q;1!#o_/!#3K%S;A!$mx-mO2S;B!$7w$iO!%s7$!~f~!~f~!~f`S;C!{q~!{q~!{q>Q1QQ;>p!#N@%2@!#N2k!#Mea!#MG$:!$-v3!#NBE9nQ:{O3S;D!si$~!|0P!#=t-S;E!uY023Q;1f3O2S;F!vY'!s6$!#M=$4!#LU/!#=#7S;Gf0!%by&+04jQ!|e&p+04DO!%S+$!|h~!|h~!|hbHO8g03<6!#<<,!#:&6=Q;CQ;HO9!#Lw+LQ;<Q7}Q10Q;9!%ni/;:Q86Q:X!&-2$84f2O2!%nn&g03=WS;Ip+04Op+04Np!$hm&!$e9'4HQ;;p!%In'!#_4%!#_%%!#aoZ!''6%S;JO2S;!%{j%!#_]%pQ26Q;JO1S;LO2S;MO2S;N!#_^>:iQ;KQ;M!#aoS;JQ;!%|J&;L!#ao%kO4Q;N!u^&!%C'%Kp!%@3%;O!tz%!%B?%!#aY&OO1O2S;PO2S;Q!%B>>8>Q;OQ;P!#aNVO!t;,!#aN/O!#aN-CO4Q;Q!#aK>I!tz%R!%<j-;RO1!%?cUZ!#aB1ZO!%?cCUO2S;S!tJ0SO!%?c:]O2S;TO2S;U!sX0UO!%?f_Y!z<'V!s|0VO!%?f~!#BP,!#BS4fO2O2f!yU$!&C?%;WQ2@!#a4JJO!#UK<!$/Y>u!$aj$;XO3S;Y!$Ij:9c!$IjK!#V3/4!$/0+8Q8XO4O4!%>|=8O2S;Zf5!#V=,8!s29!#Vz$U!#VID!$Z%\!#Tj+!#W5B8g!$/W+!$C=E!$c%a3!tD$;O2S;[!#XX+8_!$It/;\!#XXe;[!su+]!$18fdQ8f!$GV%!$HUheQ8gQ!$1v'S;^!#g7B!#JgE;D!xeH;D!tJ$!#B2'7!$0Kq354__x8pB0135Q!~4;!$EW'2O2S;_Q21f2f!'_P$;_Q23f7Q28f6!%=;&;!%s,$P!|w%a!#YR';!#YR$!$FQ'f6!#4P$!%<g$!sT%b!#4B%b!s>%9!#iC7!#Z3apB1135!#U,$k!$FR-!&-A%X!#6++nO2S;c!#NH$Wfjp!%$#&!%'S$!#ZG%!wI%!#ZG~!#ZG~!#ZG^:!&3K&i362Hi!y]$6!s+$4f0O4!#Ze9!$-a'!#ZW$!$&'5f0O2Q80!xi%012D!#k=;!#?-;!#?p0K!#?p$d!#<t/dO1S;eO2!#kd~!#kdJg03?BS;f!&Z'';gg03?cS;h!%dS%6RQ22O3O1!s6&1\Q1Qg03@<S;iQ6Rg03@YS;j!sh'O2Q6T!%,F$1000S;kg03A6S;l!sH%Q4cQ6bg03A]O2S;m!$Hr%6RO2eO3S;nQ2AQ6UQ21Q6T!sx&S;og03BCS;pg03B_S;q!u#,reS;sQ;rQ;f!&a6';tQ!u7+1u!,Ov$;uO1S;v!s<'SQ1QQ;iQ1uQ;j!s_,wO!&aU$!u6,xQ;l!sF%Q!t|+!sR%y!u#$z!u#$=!s@$XQ!,e/%;{Q;pQ;q!t#,|eS;}Q;|!#As8!zX'!#An3jO2S;~O2S<!s5$g!zu%f!zu/f!s?&Q<0!#B,-f5Q6GQ6Ff=f0f!'0=&TS<1Q6FQ6]pB1!s5$2f>!$K'$<3Q6Zf8!s[&C!s[14!s[$P!s['5fD!s[&6Q6Mf;!s[&H!s[17!s[$J!s['8fI!s[&9Q6Dp!'{'%4TO1!+7A259!&]15!#D;+!&Cs+!s%D!#DG:8O!%#P,!$gQ$JQ!}e&<:!$gH=!sS&UO2Q;Y!#DdQ!#Dj/<!#DJ/;O2S<;f<!#D2/!#E5,<!#E59Z!sY/!sz+!t$/:O2S<<!sM3!t4,!$Na@!so-<O2S<=!so;!tVD9O2S<>!tV=f3!v?:!s6,;Z!#{f%!#G>C!s=9g03D=S<?!#AsT9|Q75Q7!$|j&O6S<@!#]BH8_!s`$6!#m]$DaS<A!sw'!$+o'!&:Y$<BO3!#F~&!w2$C!$L',!#HE~10Q<C!uV0!srC!#HND!#GyCg03EDS<D!#FGU!$0+1jO2S<EO3S<FQ7RQ!$k<+!#LG@4Q!$h\-!#{Vg!#Jp'!#Jme:}!#cd$<GQ!$kHq!#Kdh!#f7$<E!yHK!#L'+!xbW!#fb%}!xIH!vQ%!#pA+!$kZ5!#L5h!#L,$i374__x9!s4$7i385__x10!s5$8i39!s5$1!s5$9i3:!s5$!$F:$:Q!#:aF;ug03EhS<H!#?x%<!'[^%f5!#@Q'f<O2f;!#@D+Q;_!sJ&<Q2!,y,%8Q28f7!#MC&<J!#MC%9O2S<K!#?h'f5!sr$=!$$H'=f>O!$7D%!s8&>f?O2S<Lf;!#c\%JQ1Qf?f@!sJ&f@!s@+9f!&{j'!s0%!#@v+f;!#9H$Mf=O2f>!t+-=O2Q<MO!$n$^!#N\[!s+$7!s+$8!s+$9!s+$:f0Q;wQ2Xp+052p+053!$XQ4p+055p+056!#CE'5!v|$N!#O/$Cfup!%PN&<p!$K:&Ep!&1b&Hp!#h_&P!#OH%G!zP$!$Xg&3;3HclpB213;!s9$!#NK$Xi3<2zh!s>$!$'B$!#No$W!s8-!#O;$U!s8%i3=2H!#ME$=i3>2H5!s2$>!#P3B!#E|=hO2S<OO2S<Pp!#|P$p!%y}'!#E|%d!s?&Q<PO2O2ei3?2H4!t`$?i3@2H!$Y`$@i3A2H2!s2$Ai3B2H1!s2$B!tR$R!s+$S!uD,!$q=~!$q=k!#QC$p+01Tff!&m+0A!&^g'4H!y^$f0!+tW$23Q:Y!&\n'!#XW$^f0!s3+!&vY$uO2S<QQ2U!-/&'2W!s>&!#Nt$!$S1,!$,z$!t=+G!zu&Y!t>+!$VA0KO2!'jh-S<R!tU+!'Tw$<!'D,&!'X?$!tZ%T!&Y$$<U!t]+!sB,V!#NF$<WO2S<XO2S<YO2fgQ:LQ<RQ<Yfe!s1$SQ<X!$@=~!$@=~!$@=?!w6$:\O2!v^$!$@9S!#|h2!$,:D!#A}I7Q10!tf$O3S<Z!#eK,d!#eK-!#FmH!sf%!$LS+8!#FB-!#<_E!ub&!{G'!vL$28f1!%A8,1Qf1!ve&Qf2Q1XO!#|~7f0!$:T,3_!$-M]1!$~D~!$~D~!$~D%<S!|g%UQ<W!|g~!|g~!|g?<TQ9i!|]S!&s'=!|Z`!%:i3S<[!|GI!si&9!si5!&[>I<Q!%J]%!#B>&1!|%$!%2=+!|1/!|'%+03kO!&[=\!{~~!{~~!{~-UeQ;f!#:>&Q!#aQ+Y!#aQ0!#:^&\O2Q<V!#H3-l!sc,y!#nl'!sJ$Q21Q<V!#aD%!sU%g03FES<]!sZ+21!#bz%2S<^!se$!s7$!se%3Q!#;v$!se0lS<_!tA,u!t~&<\Q2!tc+g03GRS<`!sM6VQ1Y!u2+<\!s:'0Q;tQ!#cl,!uD%;{!sO']!s=+!tt/!,37$3Q!-6+$!tt+Q<_!sl,!tH';w!to-Q<`!sH52XQ1S!vv,w!s:'0f5!#gV$Q!'@u$!vn%Q;yeS<aO1Q!$Fj+!sA&f=Q!s?'!#sA$!&0Y$f8!sa'!#Ms1!&?o%3H8S<b!#`q&!|a$8MQ9u!&?C+!%b/&9b!sF,!#a_&O3Q!sc+9`!sl38P!sl+9b!sZ+!#b0+<:Q8Q!#b$%S<c!tt$!%0g::yf1Q9v!#^?ZQ!#]LJ:{!#]L'Q!#]G2GO2O3Q8d!#]4M!%AS\8gQ9|!#ZBK!ulb!#Yp%{Q78O3!uw6:}O3Q74!uoN!t=@!&?M$!#_[4!v2C!s[/S<d!#Wv`Q!{w2!#V['3!#V[+5O2f2!#5N,2AQ7hQ21!%Dk%O2!s\+Q1Qf5!'C8$<e!sg,6O2f3!sg-!t0%4!#J-%fQ<f!#Th7!#TnCf0f4f;Q1Sf3f:f9f1f@p+03QO!'@U$!#:s$RpB213>i3C2!'?>$3Ci3D2q!s2%Di3E2H8!s2$Ei3F2H7!s2$F!s+$=!sb%p!#Q\%G1r!s1$Gi3H1q!s1$H!s+$@!s+$Ap!#Q`3!#i#'!#zO%g03Hd!#Mz+p!&[$$!%'1$O5eOgQ1I!&,^-L!&%G%!sP$JO2S<g!v\$!&2z=6p!&$8'!&2z/80O2S<hQ90Q9>p!&kr-!&a;/8~Q<hQ9>Q8~!&2S0~O2Q9>!&$F+!&`q2!&2P$j!&2P%i!&2P%H!-No/0O5!'}f%Ri3I2c!#^d$I!uk4<gQ1_Q!&0F,Q!&0A<!&$3%Q84O2S<i!&$Q+EO2S<j!sG$!&0A-3O2Q<j!&0A%<i!u2$!&0A'Q!&0<,N!&0<-J!&0<%Q99!$D\$Q4AQ!&]v,!#~/%FO!&/q'J!&/q04!sH-4!#TD,x!s-&yf0O5Q:]!&/de!$Ez$O2S<kf0f3!&/dA!&,G'4Lp+03hf3O:S<l!te&z!s-&{!sz$!tn$!tWD!v[%!&11'9=!sr'!xCM7!wt'wO2S<!&o_,FO2S<n!sG$!xC/vO2Q<!&o0%Q<!zT%!xC8O!xC/K!xC/?!%0q-OO2!xO$wQ9R!sP'!x;-w!&$W,!x;8S<oQ:L!v//M!wc&L!su$O2S<pQ<of1!wdB!&i{'4Jp+03ff1O:f0g03J=!t%-!sr&!uE$!yB$Q1_!wW$!w6J<j!vg'yO2S<q!w6,GO2S<r!sG$!w6/xO2Q<r!w6'q!~i$!w68P!w6/L!w6-!$FC,PO2!wB/P!wB&yQ:m!s\'!wB-y!%'A,!wB2S<s!|Z+1!zL3!#66$f0O2S<tf2O5!wr'O2!vR0<s!s`/OQ<kQ<tf3!sV,Q<lf0!sS&!v|I!-k9&8{O2S<u!v|,IO2S<v!sG$!v|/zO2Q<v!v|'up+03o!v|8R!v|/N!v|9R!v|1R!v|&{Q8F!s\'!v|-{!&eZ,!v|2!v5/Q!{4&Pp!|;&<tf5O5!#b}$!v3H!uz+HO2S<!-mB+!#h$1MO2S<!xI$!zX$z!s^,JO2S<{Q<w!vZ0<!zX${!vZ'zp+040f0f2!vZ4S!vZ/O!vZ9S!vZ1S!vZ%<yQ;e!s\'!vZ,<y!$7\,!vZ>R!vZ&Qp!{S&!zW%1O2S<|f6!~oB!#<e'!wB$3lf7O:f0!zGJ{!w,;OO2S<}O2S<~O2S=0!w,,LO2S=1!sa$!w,/}O2Q=1!w,&=!sj$2f0f4!w,4U!w,/Q!w,9U!w,1U!w,&~!#<L2M!#<L+Q!wA1~!sH-!wA3!zMQKO2S=2!vF;PO2S=3O2S=4O2S=5!s^,MO2S=6Q=2!vF0=3O2Q=6!vF'!tr$3f0f5!vF4V!vF/R!vF9V!vF1V!vF%=!#?l3N!vF,R!vF0=4!sH-!vF0!z_/V!z_&Up!%9N$!z_&5O2f:!z\A!#D},!sp$0f;!-k5&f0!wIC=6!w<;RO2S=7O2S=8O2S=9!w<,OO2S=:!sa$!w</7O2Q=:!w<'9p+045f0f7!w<4X!w</T!w<9X!w<1X!w<&8!w<3P!w<,T!w<18!sH-!w<&!zKINO2S=;!v5;SO2S=<O2S==O2S=!&HL,!ze$?Q=;!v51<O2Q=?!v5'!'4_$f1f8!v54Y!v5/Uf1!v57Y!v51Y!v5&=!v53Q!v5,Uf1!v5+1!sQ$!sH+!,3H$!zC-Z!zC&Yp!w:&!zC%9O2f>!zCB!#Lp+Xp+044f?!zC-!z==?!w-;UO2S=@O2O2S=A!w',!zT$B!s^$!w'/@O2Q=B!w''Ap+048f3f:ODQ94!-{&%!s/~!s/AH!s%$!vh$J!-x;9>f=f<!#PH/;>O2S=Cf;!-w9&f6f!#5P,`O2S=DQ=C!s9,bO2S=EQ=D!v90;=O2Q=E!v9%f4f3f2f1OOf0g03KXQ1dO1S=Fp!%%U$~f!'1U-!&PL$2O2i3J2t!$$K$JO2i3K2t!$$M$KO2i3L2t4!s4$LO2i3M2t!s^$3MO2i3N2a7!s4$NO2i3O2a!sl%OO2i3P2a!sl%PO2i3Q2a!sl%QO2i3R2a!sl%RO2i3S2a!$13$SO2i3T2a!$1P$TO2i3U2t!sB%UO2i3V2t!sB%VO2i3W2t!#RK$W!|y2]!|y/Yf5!|y+;T!|m/]!|m%!zZ4!+Q;$=G!}+3U!}+,Yf5!}++5Q=G!sH-!}+4^!}+&]p!%J>$!yB&=O2fB!}+B:p!%vF&\p!{Z$C!-|X0f0Q!{`~!{`OL!{`L!w54gO2S=HO2S=IO2S=J!{z2=EQ=J!{m,dO2S=K!{Y$!#3$-HO2Q=K!{m5Q!{c%J!/$w2!{c+!{]'!{W'!{Q'!{K'!{E'!{?'!{9'!{3'!{,'!{#'!zy'!zs'!zm'!wl~!wlMM!wl:?!wl4<PO2S=L!#4N:cO2S=MQ=L!s9,eO2S=NQ=M!#FS0OO2Q=N!w_<KQ1~fF!w_~!w_B!#3@1a!#3@-]f9!#=;6a!#=;0a!#3L9!&W:$=O!#3L2Y!#3L+]f9!#3L'9Q=O!sH-!#3L3b!#3L%ap!&<v%!x@%AO2fF!#3LA>p+04!#9M$p+04<fG!#3L~!#3LJ!zU-O!zU:A!zU50O2S=P!#3%2NQ=P!zH,gO2S=Q!z4$!#;p-~O2Q=Q!zH<MQ1~fH!zH~!zH<!wA~!wADP!wA:Bf>!#7^BkO2S=RO2S=SO2S=T!#32:fO2S=UQ=T!s9,hO2S=VQ=U!#7k0RO2Q=V!wh<NQ1~fI!wh~!wh:!#3&1e!#3&-af=!#3&6e!#3&0e!#3&9_!#3&$W!#3&2]!#3&+af=!#3&'=Q=W!sH-!#3&3f!#3&%ep!$Cp%!xR%EO2fJ!#3&ABp!%lX&dp+04@fK!#3&~!#3&A!z^-R!/A5;@!z^:;B!vs%X!#3'2VQ=X!zA,jO2S=Y!z,$!#3'-BO2Q=Y!zA<PQ1~fK!zA~!zA4!w:~!w:;S!w::EfAf=!w:9c!w:%Z!~b;iO2S=[Q=Z!s9,kO2S=\Q=[!wG1cO2Q=\!wG<QQ1~fL!wG~!wG2!~Z2i!~Z/efA!~Z7i!~Z1i!~Z:!vQ&]!~Z3a!~Z,efA!~Z+AQ=]!sH-!~Z4j!~Z&!%Ub$!~Z+IO2fN!~ZB!vw$Ep!%VB%4DfO!~Z~!~Z:!z=-U!z=:GfCf?!#:1?50O2S=!'Oc$=_!~^3\Q=_!z=,mO2S=`!z%$!#9y-^O2Q=`!z=<SQ1~fN!z=~!z=+!w6~!w62V!w6:HfDf@!w6A1O2S=a!w6%bf<!~Z9lO2S=cQ=b!s9,nO2S=dQ=c!wC1aO2Q=d!wC<TQ1~fO!wC~!wC&!~R2m!~R/ifE!~R7m!~R1m!#`G%I!~;3e!~;,ifE!~;+E!sQ$!sH+!~;4n!~;&m!vn&!#O5&O2fR!~;B!%G9+lp+04HfS!~;~!~;1!yz-X!yz:JfF!/Wl>p+053O2S=eO2S=fO2S=gf>!~51dQ=!'pj+!~`%h!y\$!yp/eO2Q=h!yp<VQ1~fQ!yp~2!w$~!w$%Y!w$:KfGfC!w$A4O2S=i!}|%jf?f;!}|7oO2S=kQ=j!w2,!~\$lQ=k!w21iO2Q=l!w2<WQ1~fR!w2}!}t151!}t/mfI!}t651!}t0!s5$4AQ=!&A73i!}t,mfI!}t+I!sQ$!sH+!}t352!}t%51!z_&!wx&QO2fV!}tB!%R9'50p+04LfW!}t~!}t$!yi-[!yi:MfIfE!yiA6O2S=m!yi%nfAf=!}h/lQ=!'FT+!~>%o!yH$!y\/mO2Q=o!y\<YQ1~fT!y\w!vl{\!vl:NfJfF!vlA7O2S=pO2S=qO2S=rfBf>f:!}Z45!w5$sQ=r!s9,!~:$tQ=s!v|1pO2Q=t!v|<ZQ1~fU!v|u!}R25!}R-51fM!}R75!}R15!#Gt08uO2S=uQ:K!si'!}K'MQ=u!}K&m!}K76!}K&5!vD&!#ES&O2fZ!}KBRp!$,@%54p+04Pf[!}Kz!yT-^!yT:PfLfH!yT8<N!}5%v!#S2$!}5,tQ=v!y7,!}`$w!x{$!#f5-NO2Q=w!y7<\Q1~fW!y7o!vNr!/pE:QfMfI!||A:O2S=x!v[%y!#RS$f9!|y35O2S=zQ=y!s9,!}\${Q=z!|y1xO2Q={!vh<]Q1~fX!vhm!|q29!|q/5fQ!|q79!|q19!#;E%f!#;E1!,9f$O1!sp'!|x'Q!sQ$!sH+!|x4:!|x&9p+058!|x+YO2f^!|xBVp!$/Y%58p+04Tf_!|xq!yG-a!yG:SfOfK!yGA<O2S=|!yG%}!#Q]$f;!||'{Q=!'[B+59O2S=~!x~$!y:/|O2Q=~!y:<_Q1~fZ!y:g!vJib!vJ:TfPfL!vJA=O2S>0!vJ$>1!#Pq$f<f8!|k18O2S>2Q>1!s9,:O2S>3Q>!$7q0>0O2Q>3!vW<`Q1~f[!vWe!|c2=!|c/9!,hx$!|c3=!|c1=!|c&q!|c35!|c,9fU!|c+U!sQ$!sH+!|c4>!|c&=!z?&!w`&]O2fb!|cBZp!$1y%5<p+04Xfc!|ch!y6-d!y6:VfRfN!y6A?O2S>4O2S>5O2S>6!#P0$f>f:!y9$>3Q>!'_h+!}0$>7!xp$!y+/4O2Q>7!y+<bQ1~f]!y+_!v<`e!v<:WfSfO!v<A@O2S>8!|L%9!#OA$!#3r%!|L-;O2S>:Q>!$=%+!}+%;Q>:!vF18O2Q>;!vF<cQ1~f^!vF]!|D2A!|D/=fY!|D7A!|D1A!#dj85;!uy%<!|[39!|[,=fY!|[+YQ><!sH-!|[4B!|[&A!w&&!#8a&O2ff!|[B!$1P'5@p+04\fg!|[_!y<-g!y<:YfUfQ!y<ABO2S>=!vA%>!#Nl$!#@S%5Q>;Q>!$?{+!|}%?!xs$!y//=O2Q>?!y/<eQ1~f`!y/W!v$Wh!v$:ZfVfR!v$ACO2S>!|C$AO2S>B!#N'$!#3V&!u},>O2S>CQ>B!s9,!s\$DQ>C!v81@O2Q>D!v8<fQ1~fa!v8U!|92E!|9/Af]!|97E!|91E!|9%>5!{z3=!{z,Af]!{z+]!sQ$!sH+!{z4F!{z&Ep+05D!{z+eO2fj!{zBbp!$,~%5Dp+04`fk!{zV!xo-j!xo:\fXfT!xoAEO2S>E!{q%F!#MC$!#?Y&Q>DQ>F!x_,!|D$G!xK$!x_/EO2Q>G!x_<hQ1~fc!x_O!uoNk!uo:]fYfU!uoAFO2S>H!uo%I!#Ld$!~d'!ui,!{{$JQ>I!s9,!|@$KQ>J!u|1HO2Q>!$;e&5!u|4iQ1~fd!u|M!{U2I!{U/Efa!{U7I!{U1I!{U&A!{U3A!{U,Efa!{U+a!sQ$!sH+!{U4J!{U&Ip+05H!{U+iO2fn!{UBfp!$&Q%5Hp+04dfo!{UM!x[-m!x[:_f[fW!x[AHO2S>L!x[%M!#Kx$!#>Y&Q>KQ>M!xN,!{w$N!x:$!xN/LO2Q>!$<T&7!xN4kQ1~ff!xNG!u^En!u^:`f\fX!u^AIO2S>O!u^%P!#K4$!~-'!uX,DO2S>QQ>!$7w+!{s%RQ>Q!uk1OO2Q>R!uk&8f4!uk2lQ1~fg!ukE!{32!'}g-5Ife!{37M!{31M!#@u9G!ua%!#hV25!'}s+!t/$!{J'eQ>S!sH-!{J4N!{J&Mp+05!,D0&_fmO2fr!{JB!&ej'5Lp+04hfs!{JD!xa-p!xa:bf^fZ!xaAKO2S>TO2S>UO2S>V!#Jb$!#=\&Q>RQ>V!xW,!{o$W!xC$!xW/TO2Q>W!xW&:f6!xW2nQ1~fi!xW?!uP<q!uP:cf_f[!uPALO2S>!,v}$>Y!#Is$!}m'!uG,GO2S>ZQ>Y!s9,!{k$[Q>Z!uZ1XO2Q>[!uZ&;!}z$!uZ/oQ1~fj!uZ=!{'2Q!{'/Mfi!{'7Q!{'1Q!#78%U!zl3I!zl,Mfi!zl+i!sQ$!sH+!zl4!$kY%5Qp+05!$kY+qO2fv!zlBnp!#{r%5P!~#$fw!zl;!x9-s!x9:efaf]!x9ANO2S>!&w`$>]!#Hp$!#<_&Q>[Q>]!x+,!{6$^!wp$!x+/\O2Q>^!x+&=f9f5!x+/51Q1~fl!x+7!u<3t!u<:ffbf^!u<AOO2S>_O2S>`O2S>a!#H/$!|{'!u9,JO2S>bQ>a!s9,!{2$cQ>b!uL1_O2Q>c!uL&!#Tq$2!uL-2Q1~fm!uL5!zJ2!$nl-5Qfm!zJ7!$nl05!$nl%>`!zJ3!$nl+!sp$!zJ'm!sQ$!sH+!zJ4!$kD%5Up+05!$kD+uO2fz!zJA!%b8$!t?$!sp$0f{!zJ5!x''v!x':hfdf`!x'AQO2S>!'}p$>e!#G@$!#;e&Q>cQ>e!ws,!zl$f!w_$!ws/dO2Q>f!ws&!#_{$4!ws-4Q1~fo!ws/Q4E!0\M<ifefa!u%ARO2S>gO2S>hO2S>if!|I0!t~,MO2S>jQ>!%2e+!zi%kQ>!%%80>gO2Q>k!u9&!#RP%OOf1!u9&5Q1~fp!u9,!$~n&!z%,!$k&-5UfqO6S>l!z+5!$k,05Y!#=U9S!wU%m!zC3!$kD+!t2$!zC'qQ>m!sH-4O2S>n!zF1!$kG%5Yp+05XO2S>oQ<|f~!zBB6p!#u?&Xp!#td%1@O:S>p!zH/i3X3ms!$eX$X!v72!$qJ-5Tfp!}:7!$qJ05!$qJ%>h!uu3P!uu,Tfp!uu+p!sQ$!sH+!}:%2AQ>lQ>n!u{1>o!|?%!z::kfgfc!z:ATO2S>q!wf%r!#H1$!#<o&Q>kQ>!#|0,!|h$s!yn$!z&/qO2Q>s!z&&!#_l%OOf3!z&&7Q1~fr!|=-2!wl$!w8'f0!v|/[!v|/Wfs!v|7\!v|1\!z2:V!uJ%t!w;3T!w;,Xft!w;+tQ>t!sH-!+Q>%!tH1]!tH1!$il95!$il$>u!tH3!$il+5Yfu!tH+uQ>u!sH-!0i<-5!$ih%5]!u`'!x\?ofkfg!x\A!|8$v!tn%w!#Bz$!x^'!xV,SO2S>xQ>w!s9,UO2S>yQ>x!xi1vO2Q>y!xi&!#M~%OOf7!xi&;Q1~fv!xi/!&WI$!}ZA:p!#uy&\p!#uF%1D!$uz-!wZ0_!wZ1_!wZ:!/[V%!wW1W!wW,[fw!wW+x!se5!/[f$!s\%X!wk3a!wk&`!tO'!wk?rfnfj!wkA[O2S>z!wk%{!#@>$!#?h&!wX,VO2S>|Q>{!s9,!xK$}Q>|!wk1zO2Q>}!wk&!#JM%OOf:!wk&>Q1~fy!wk3FO5Q4BQ1>Q=FQ1>!ue/c!ue&b!ur$!ueBtfpf!,23@5]O2S>~!ue$?0!#=x$!#=M&Q>}Q?!%1e+5ZO2S?1!uD$!uX/~O2Q?!%1e%!#Rg&OOf<f!t-$@Q1~f{!uW3HO5i3Y1bpB013Yf0Q1dg03M0Q1c!+Ea95b!tr%!-dH_5]!&\k%?3O2S?!'%&%26Q?2O1S?5Q!&d1'?3O1S?!sQ$7O2S?8!&b68?2Q?!-@Z&?5O2Q?4Q?7!&d9S?3Q?6!sm'6!&b-'2AO4S?9Q?8!v3;!$T'$?:!&dV'5dO2S?;!uO,:O1S?<Q!&d^,5dO1O2S?=O2S?>!uN::Q?<!t_'<O2Q?;Q?=!&dfU5d!tC,!&df-!tS%!u^'XO4S??Q?>!&di=5!'zX$?@O1S?!%d>&26Q?@!s>%B!%mxR5o!&do05o!so%C!&dr?5jO2S?DO1S?E!tS-D!sb%F!&dx662!wl%GO1S?H!s[-!+K2$?I!&d{[5n!{6'JO1S?K!t&-!s7$LO2S?M!%p/Z?Q2aQ:Z!'nx/ZO!'nx1!~s$NO!'nx&?O!s/%!'nx0Z!'nx?!se,pB!'nx$!+J2K!'q,'F!s/-F!s/4!s+$:<!+B3A?PO2S?QQ21Q?P!td$O2S?R!%r]0f9Q6dO1Q?O!'on$Q!'og05bO1Q6v!'&i4!&DX$!%e2'!+?O]7!}K$!tz$S!%`9&?T!saA?S!'hP0=!'i\-!%`k9Q?Rf!%q4$!%qx-!'cz-!%q4$!%q~~!%q~$!tB$!'co~!'coH!z4+!-4#%1c!y;&eQ!#7K$!#4q4?AQ!#4GY!#456?EQ?FQ?HQ?IQ?KQ!~8?;Q?PQ2aO2Q?QQ6F!~w'W!s='S?UO2S?V!#N7-!%{wLQ;f!t-+!&Ws'2a!%eK$?W!&Z/'?P!%f#%2aQ;j!tJ,XO2Q?U!%uE0!sC$Q;mQ6Be!'^Q$?V!}A$U!-3H&!&W\$!sk+YeQ?YQ;gQ;kQ;nQ;oQ!&Yb%!%sy$zQ;{Q!&W}<!to&U!u&&Z!&WA3@!&V/-Q<2fA!~W%!&W/,F!sI15fG!sI&!&Vu+K!sI18fL!sI&!#39,oO!'{zE!%sI5`O3!%r=$!%s$+_Q9aO3Q!%rIA!&Qm&!&Sc<9w!'{F1!sC&Z!,3#-!'{X3!%sO%Cf7Q9y!&Rl^!%peK9!%sS=FQ9kO1O2!&Qq'1FQ:!&R-$?[O3S?\!%skb!'yWB!%sk%p!%skc!&UmVp!&Um1!voI?S!vo4pQ!&UU$!%tKN!s=:?T!%u+_!#;G$!vn+!sr,fO8!%v/a?[!%uR0?!&vvC!+%tf!+##,!%vk+!&Okp!'~?=!%w6'2!%vM+!1@I$!%w6-f8!%w5$!#7'%?WQ!&OT&!#834f8!%w41!#9s,f5O!&MK/!tJ&8!#7#%^Q;`Q;a!&NO%:O2S?_Q?^!sX/!s+J!&MkM2}f0Q?VQ;wQ?XQ2X!'~s-?UfBfGfHfPp+05Np+05Vp+05Z!+<iAXpB!&L\LZ2H!&TK$Z!s+$E!&LVC?Zep!%y:9p!%x|?!tF,!#BWR!#BQ~!#BQA1!&Hw'c!#?S$22O3eO3O6!#Xa-!%>Q%5ap+05`!#XaAsfofk!#Xa@\O2S?`!#It$afg!#`7-!#X[+WO2S?bQ?!#t+,YO2S?cQ?!#t+0?`O2Q?!#t+&!#|H%OOf;Q1dp+05?Q1~fz!#Xo2G!#[H%!/;=&!#e|,df0!#e{'`f|!'TT&f7Q1Y!--k$!sS-cQ1Y!sT+_f{O6!s}1!#`\/eO2S?d!#`_-!s8$ef0!vC5!%7Y$?!$YS3!%7Y%S?g!wY$f}!+'e&f4!tn,!tD0d!#az0dO2!&;,$!t?2^!#az6\!#az+`f|O7!uS&?g!uS5f!t51f!t5:!xf$!#]Q$bf~!u3+!y/%p+01L!u7%?dQ?eQ1YQ?f!sA'!ud%f2!wF/f!wF/bf~!#jq$!/|B+5g!#ok$3Q2AQ!/>x&1@O2Q2Ag03NMS?h!s;%5c!sP'!&S-&1!-1{$Q1Y!#nd&!#fV=Cp+05Bp+05ep!$JA%1!-,a$!t[-i!'z;$!t[1C!#kS$!tV+f!s;%!tV-C!tV3!sd-D!sd2!uf$D!sd/D!sd/!u:@Gp+05F!tw'5Ep+01!1I4$!t=+F!t=2j!|[%!t=-G!t=1!sR-kp+01H!sR/H!sR,!tg@Kp+05Jp+05mp!$<k%1!1J?$!t'+mp+01J!t'/K!t',g03Ocp+065p+064p+063p+06!z4$op!19}%5n!zm5mO2O2!u_'!tV&!#ac96!,y%$?i!#dp%?JO2S?j!#aa+iO1S?k!#d2%!#\&$lO2S?m!#aZ9iQ?k!#aZ&kO2Q?jQ?l!#d&TJQ?!'I=&?L!#aJ+RO4S?nQ?m!uE;!z&$S?o!#d&'65O2S?p!uG,oO1S?q!#d&-65!#Iv$rO2S?s!uN:oQ?!/,T&?qO2Q?pQ?r!#d&U65!tC,!#d&-!tS%!u^'iO4S?tQ?s!#d&>!#by%uO1S?v!#`t,u!s>%w!#VaR6@!#d&06!#ds%x!#d&?6;O2S?yO1S?z!tS-y!sb%{!#d&7!'fc$?|O1S?}!s[-|!s[%~!#d&[6?!#d&%@0O1S@!'44,@0!t&$@2!'eT~!'eT56!$F9$@3!&UIG60O1Q6vQ;@Q!'c1/6TO2S@4!t%$p!0^w$pB!+['~!+['~!+['a!~^%!|+5?vQ!{ZZ!{H7?zQ?{Q?}Q?~Q@1Q!yN~Q1QQ@3p+06IO!'c1K!y?+EQ!'_b06QQ!y>,5k!'_b~!'_b~!'_bdf=f?O?!1C#$!#<16!#<+%O6g03QP!#<m$!s?%MQ1!/Y/o5!wQ$ep+05dp!#C:%!#}A%p!$$2+FS@5!#=@$1>!#g}%1YQ!1s11YQ26Q4H!tlpg!tqFOFO1!#6>$6O2O2f@f1Q:!&p^'Y!1u2%!sG$7O2S@8Q21Q@7Q!0k/$S@9Q2?g03S0Q@7O1S@:!s6%TOS@;!#8g-6O2Q@7O2!sE%UhS@<!#Hn,66O2S@=!sH$g03WCS@>Q!s6&!s$%Q!/=\$!tN+4\O2S@?!#CZ$!s<,!%Lt$@@Q5jQ@8Q@?!sB,!&r{%!/HU+2RO1S@AO2S@BO2Q4aQ@8O1Q4!/LL&21!sT0!#>F&4aQ2!+Ly$2O!+Y'$!/L5&@CQ@7!tU$cQ1!v/$2Q4\Q@BQ4!/L']!/KA+gQ4[Q@AQ!/J0$O6f0O4S@DQ@@!#Ak:!v]$S@E!$%|^62!#<h&FO2S@G!#BO'@EO1S@H!$%|+@FO1S@IO2S@JO2S@K!#BP8@EQ@H!vB'HO2Q@GQ@J!#DxS@FQ@I!sm'I!#B@+VO4S@LQ@K!v3;!$t8$@M!#Dx+9O2S@N!uO,MO1S@O!#Dx/9!|3%PO2S@!'g\9@MQ@O!t_'OO2S@RQ@NQ@!'ggV69!tF,!#D{/9!#D{-mO4S@SQ@!'gj>!//3$S@TO1S@U!#Am,T!s>%V!#<GSD!#D{1!$%C$@W!#D{@?O2S@XO1S@!,K1,@!,K1$@Z!#D{7!$\7$@[O1S@!,Jb,@!,Jb$@]!#D{\C!{9'^O1S@_!t&-!$,M$@`!,2u~!#6V+QO2S@a!#8W$@aQ9iO!'glH64O!'JW0!+=j3!+'M$!#rN4!#rj%3Q8U!+=D0!+=PP!$$_W9Q!,I:/@b!&btC8gQ7;!#p^K!&u8,!#kHD!u8:!tcI!&ui+7!#l+R!wz,!xz%7?f1!xo$f1Q7!'9o$:7Q8q!yA'Qf3Q1X!+;y&1f4!y<&!#j'Ff0!23e+YO2S@cQ1SfWp+05W!#iN%!+K#\!&vs~!&vs~!&vs%i3[4Hy!&eR%[Q@9eO3Q!#<;$!#94$!#6W5!'^iG6!+Rd$@!'^i/@!-CE$!#6Q>!#6?6@YQ@ZQ@\Q@]Q@_Q!#4Ef!$%y[;h!zQ+!#Rg1!$N|$@e!z$&WO2S@f!#5'%fQ1QQ@ep+06S!#CR%1!$&[0<1Q<2Q!'ZR,<4Q<5Q!'Z-,<7Q<8Q!'Yb&4!w'$@!'Yb46ep!'Yb=6AO!$&V?!s%5!'X~8!|V$g!s:1VO2S@h!s:1TO2S@iQ;X!'YyDXO2!s71!v`$j!s:&@hQ!'Zf/S@k!'x'\=!'Yt%S@l!'x-7!s+%!'X6$=O2f=!#8c+S@m!'x@/=!s21!se-<<!sC3!sj,n!'ZF<!t|&!sr'<=!s`/!t35>!t3;O4S@o!'Y{3!sd2;!sd2;ZO4S@p!$-E~!$-E'!'Y@,!$-E36!$-E%S@qO3Q?[!&zzd!&y_E8_Q78O3S@rQ!'|?R!sg%@r!'<O-!'|Jf!'SbV!'Y,$!'Wb+!wKD!'Y,O!$+RD!'\;e!wtG!,G$+FQ!,Fx$O3S@s!'ZVs3!'#M%RQ@s!s}g!'ZS%!-?Mnd!tq$S@t!'ZaO!$3<B8g!'\IL!$HhY8g!t}-!,3[9?O6S@u!']$P?!tsO;6!~@M9n!w1&v!#I5'wO7O6!$452O8O8S@x!$4Dp3!&Rq$!&S;$!+&J$!$/n$:i3\5__x13!s5$\!sY$}!#=zM!'\p6=O2f<!'v6,@!';X&<e!+]^$1!',i$<e!'IB%!#V7%!+m$%!'\m&3f:!-A7&3f7f3O2S@z!$-,%0f?!']d':Q28f9!,dG0!$Z0%1Qf?fA!t]%!s6&A!sB$1Qf@fB!sW&fAf!'~;'f;!u5$AO!']B&>O2S@!25g$!s6$CO2S@|fIO2Q@|!uN'L!']s%f@!uN$LfA!uM&!$7b&!s+_S@}!sG>!']jg!s+$\p!$7I&21!']i&6YO2S@~!'^0'6^p+06ap+06_!'^576b!#FC%fO!-v<+6eO2SA!2%>$fCfdp!0RV%3A!#fd'hp+05lp!#hU&4p!#hi&<p+06=!,851L!{k$!#N3,!'^E0p!$8aK!{\$=!s+$!'^3D!#I73@4O2SA1!uh&UO2SA!yh$1QA2Q1QQA1p+06Q!#I,&!$9A$!$9/v!#Ok~!#Ok?pB213[O3i3]3Hyq!vg$]i3^2!s2&^g03XeQ!#T['1Y!']O$1f0Q!#jO$pB012!y;$!#mx$O3eO7!2_R$!#n0'@5O4g03Z<SA!y4$1p+01!'dy$!#~/+p+05D!#m8'!sC&!#m:-!s9&!$5$/60O1O!-]`%O2!$4}%!sI2!%i6%!u;+!#N{%!xb$2O2SA!#VW$QA4!t3'f0O2SA5!uU+D!#zN-1O2SA6Q7y!t&'6!s}/!#lQ$!#k6%!s9%A6O2SA7O2O2fBf2Q;Ip+06:p+069p+068p!#q}0QA4p!%4r%5O!#fB%!#f'%!#i8Z!0rt$2SA8O2SA!-j^%!#f_%pQ26QA8O1SA:O2SA;O2SA<!#f`>@RQA9QA;!#i$SA8QA!-k=&A:!#fE+WO4SA=QA<!#i$:!/;\$A>!#i$+!ty$?!#8~%6QA>O1SA@!#i$/!0,:$AAO2SAB!uF9A>QA@!t_'@O2QA?QAA!#h}V:!tC,!#h}/:!#h}-nO4SACQAB!#h}>4!u,%DO1SA!$jQ,A!#h4$AF!#h}S!/9316E!so%G!#h}@@O2SAHO1SAI!tS-!,5{$AJ!#h}7!%Q-$AKO1SAL!s[-!+0Z$AM!#h}\DO2O6SANO2SAOO1SAP!t,-!s7$QO2SAR!+R/~!+R/$!#h{,!+QiK65O!+QiH:A!,Z'G!#U#%!#We6;Z!+PW:!+Pc4!#W#4Y!sc<3!sO1!t4$[!s{3!#jT[8m!#j#G!'`%&8fO3SAS!#QoK!#KR@!+0u$!zx$TQ7RQ!,&A'SAU!t$`!+Pj$AT!su+V!#PL`EQ!,&GN!,pCp!-g,/!t#+!x=i:{!#Y/,O8SAWO!$Zsq!+PgB!$hC$SAX!'Rh%Qf0!+Pk$!#J}$5Q28f4!+&M&A!#we$Pf6O2SAZQ23Q:Jf5O2Q?_Q?_Q2AQ8s!,Z1$1Qf6f8!so%!#JNI!+POQ!#?}+YO2SA[p+06V!+P_4Q@!+PP&p!$N;&`p!#C9%61!+PS~!+PS~!+PSm!#?d$!#=24AEQ!#<`Y!#<N6AIQAJQALQAMQAPQ!#:N{!#nh<Q!{%%\!#:f-1QQA\p+06NO!#n^1!#:rDp-0!#Vk/!,%I>!+cK\!#[f95O!#Z^G!+8M,!#[n\!tQ:6O6SA]!#[N$!#4ZQ}i3_4__p!%Z$$_!vh32Af3Q21f2!#4=$1O2SA!$Zr%AQ;Ff5!#WD6!#3D6}pB113_!,f?$@cQ!+1k,A[O2p!#tn&!#@q+cO2Q@cQA[!#3:%!,Gk~!,Gk~!,Gke3i3`2HxpB213`!wo$!s+$20O6!319$!#R$6O4Q:L!%B=$p+01O!}=5!&4x$A_!sZ&nO!/>#-1OQA_!#Q{1!sI$2O1SA`O4fE!+]d'5mQ1!-o0+1PQA7!/{J+g03[b!$CE%2!t#'p!$YS&\f4O7QA`p+01]O6!33Z&!tO,!ti,g03]Bp!#QR$7!#9-&5n!#T`$!#~k:@UQ!$5rY!#~G~!#~G,!%5B?p+06M!{{%+06M!wU+p+06OO!/5RL!$3o&8nQ!-|r/6XO2!-|o@6W!$f%%6Up+05[p+05!x+$lp!$]|%6!#_5&!-|o~!-|o~!-|oi!#\[&!z]$Q3Qg03^gSAag03`>SAbQ2H!{1&g03aUSAc!|f$!s;'!}G%3!#N6$Aa!,xx%!{s'63Q1Q!{]%5nO2Q2G!sc8!$dK%!tY+4!~S5!%?}$AdQ3QQAaQ!tf+oO1Q!ta/!#^J$61!ta=4!ta$d!sS%!ta1!sc-!$eZ@Tp+05Sp+066p+05Rp+01^!/PG$!u:'6!u:5!$i#$!u7161!u7161!tR%3!u7=7Q!+Di56!#_W$!vH%!uK/6!{n&!%&0$!#ay$8p+01U!sm86!sm'3O2SAe!sp03!sp%5O3SAf!%l~$!#A`&!so57!so'4O2SAg!$Q$1Ag!#7J,!t1-4!t1%6O3!#bw11!sS65!sS%7!vI$!,s9%!t[99!t['6O2SAhQA!tc$i!#c?'QAh!0ou'O!#c?&Gf0g03b4SAj!#3^+7O2!tL,O2SAkg03bK!tc86!t`>8O2SAl!tc%5O2SAm!#d+0QAmQ26QAk!ta'fI!#d+'Ap+06!$FU$p!#m;&;p+06:!#d+%Wp+05V!$Qk%!u]4Q!uF/!tV$n!u2&6!uI%oO1SApO2SAqO2SAr!}T%!sn1g03blSAsQ2!/,h&AnO1SAtQ!s:$!w2&!s$,SAuQ5jQAiQAr!ta3!$Q3/Q10Q!s}'!$RF%!wU%F!w[%SAvQAt!sL+f0!#jd&SAw!u:&SAxO2SAyO1SAzO2SA{!$Sg$Ai!$Sg?@CQA4QA!0lx&A4O2QAqQA{!$SGbAhQAh!s|'hO2QApQAzQ!0wZM4iQAoQAy!#e37g03cI!#e5+Avg03ciQAnQAt!tD't!zu+6O1QAx!tK$0!sl,2H!v'06QAwg03d!#4x$!s'$!sp%!xF'<OB!s&&!$U^$A|QAu!#hO:!'V1$A}!#kL_;O2SA~O6O2SB0O2SB1!#i6+}O1SB2Q!#kW'B0O1SB3O2SB4O2SB5!#i79}QB!-}`$0QB2O2QB1QB4!#k_SB0QB3!sm'3!#i#+_O4SB6QB5!v6;A!v6$B!,>7+6BO2SB8!uO+B7O1SB9Q!#k_-B!}Z$B:O2SB;!uN9B7QB9!t_'9O2QB8QB:!#k_VB!tC,!#k_/B!#k_,36O4SB<QB;!#k_>!0pX$B=O1SB>!#hN+B=!s>%?!#FjSM!#k_1!-}\$B@!#k_@HO2SBAO1SBB!tS-A!sb%C!#k_7P!wl%DO1SB!#mi,B!#mi$BF!#k_\LO2O6SBGO2SBHO1SB!#mC,B!#mC$BJ!#Hy4g03e=SBK!#6e%LO2SBL!--C&1!s<,!%4@%!#76'!sO$M!s0%3!#7z$!#Ho$LQ22!sU+BM!+X@'SBN!sd,MO2SBO!sH$K!#8C+!vw+P!#XI$O2SBPO2SBQ!t_/QBP!t]1!s7$SBRQBP!tY,QBP!tW0R!tW-SQ!#9a-!tD+QO2SBTO1SBUf1!sP%VQ10!,B#sRQ1=fVO2SB!,Ak%B!,AkM!$Ir+!#WM2!s%;!$Hw1!$IS'9tQ9_!$HY+BX!sP&!s/+!$IR+!+BF'!-eh'a!-~;%!$J+9!$J`+!%Nr&@i!+BO+!-fM'O!sl+!+}K5!$J0I;!$G30>f;!#p;,;!#px/!$JD<<;!#pr/;!s2E!/#8B4Q<<!sp>!#q|3;!#q|$;!#q|P!$E19!#`KP=!#`KB!-_W-:5!$ps%BY!/Z-36!-dS&BZQ@qO3SB[!#`~+!$?DVB[Q7R!+Bk,!sSAY!%O^0!$_LF!v]P9!#p[A@q!-QJ/!ujZ9l!uj1!w{:>O6!uXG!$M_\AS!-Q3$B\!$cq/!#sVLB\QBY!$M_M!-S}D!#xTD!#x#aBZ!{:,:{Q!/b#M!/&JE!$H+[!#y_+!$Gi/!#wC-!$Ez~!$Ez+2}!s2$_i3a4__p!$F#$a!#:%M2?Q2Af;!$Df%9Q28f8f:O2SB]!#=P-]!#=P,f9!#=O'!#>C-f7!sG+;f7!sc,f7!sb$f=!sW%!#S8+f!/`8$B^f8O2SB_!$F}/B_f!1oe%!#Aj$f:O2Q<JQ<K!t2&>!ty%=!/aK$!tO$=!t-%?_fEO2Q!$En%3!-k@$Q21f;Q1Qf:f<O!#yjN!#z&gp!$E17!#n<&!s+$af0Q@~!uS&D!$I6%1!#AJ5dO2O1SB`fDO2O2fDfBQB`QA0p!$E6$!#z|3!#@k$^O2SBa!#nr$CfEf[!$E=&!$E3,9p!$D|5H!zm$!%q+=!#dmQ!%prMi3b3z!0n'$3bi3c3H!s3&ci3d3z!0mP$3di3e3H!s3&!#dS$!$le~!$leAf3Hx!$ld$fO:Q!#S=$!#P3$!#MY4B>Q!#M/Y!#Lu6BBQBCQBEQBFQBIQ!#Jx6QBLQBNQ!#I]%QQBSQ!#Gvl!#|F<]!#I0$bQ!#H+,1QQBbp+06ZO!#|FM!#H8-!#4u/!,v,T!#8KV@v!$3+0A]!#{|[!#?&97O6Q!$XI&!#90W!#8^%!vA6!#6x'A^f3!+]@$!$xD$Af6!#6u';!,vv%!#|-Jqp!#|41!xm,A0O2SBcQB!$&'%Ba!#8E$QBcp+06bO2!$Vb$!#4f$BaQ!$Rb&[O!0v>$!#3z~!#3z;!s+$!~h$3!~h$3!~h$!#3^~!#3^Fp!#3W$!,1q$!#|Y;UQAeQAfO4p+03Z!31i~!31i,!$N&%!31i-68O!31i$g03e_SB!3wa$!tQ~:!tL09O2SBeO@Q1CQ1JQ1?Q1CO1SB!2kM+6:O2!s3%!#Wx$gO3!t|%g6!tv3f1!,1n%!,W6$\!{2%1QQ1\g03hQSBhO!18;$!#5;$i!|=%i3g1g!{|$gQ1>Q!45\&p+01Zf!#ra%=!45b-!|V$0f0Q!vL~!vL&<Q1\QA~O@Q!2Tk'1\!2C0&!4FV5+06<O4O1O3g03ioSBj!tp~!tp$=Q1\!tE%!x3'!x'/>O2Q!wy$!w3'!w-9^!w-'A!w-5!s2%f0!uuJ>!uu%Q!up~!up&@!up&?!up8A!up9g03kEp+06Hp+06Gp+06Fp+06!sZ$Bp!#sX%5!&Oe$O8!0q,'!1>1+Dp,!4?&'>Q2EfSf1g03m4SBkQ@9Q2?Q@:!s+$!%G]/IO2SBlQ@7O2SBm!sF$!%G^/!sF$n!#uO$@>Q!s1&O2SBoO2SBpO2QBkQ@:QBpQ:SQBmQBo!-iC+9!-n'3:T!tL/KO2SBq!-n'+!#Fh%3O2SBr!#9j%r!-my'pB012G!&ka%2Q1\!-jT=Q1\!,>^$!t;,JO2SBs!t;'!|P$!$]p-!sX%2!t9/Q2C!-jM4Q1\Q2CO4SBtQBl!su/!#xl,!4Aq$!2:A5Bs!&fM%!0XV$DQ3AO1SBuf1!#hjSF!#hj$vO3!t,&Bt!ue/LO2O3SBw!y}&+031!zK$uQ6w!tD&xQANO3!s<&Bx!tPTE!tP%yO3Q4B!sj&Bu!uL%p-0f0Q6GQ<Hi3h1ln10113h!3l7$!0#}&i3i1e!x=$iQ;pQBvf0O6Q<Hg03mNQBw!#y1$2!#>i+0!%M$%SQ3AQBu!3tU8Q!3tP-1O3O1Q!3tK-!$'2%!vH,OO2O3!2?5?6QO!2B8'f1!vQ+3QQ3Af3f2O3QBG!s=24f3O3!vqTMO2O6O3g03mmSBz!vs$u!vs+QBuf0f5f0!vl213213h!vg&!tM%5f4!tMVNO2O6!wK$!uA$f4g03nJSB{!smG!sg%6O3Q!u/%!wi%!u/%3Af0f7f1!u/E6f5!u/VO!u/$!0Vo%3Af6Q2=!xa+!#8b9OO4QBhO4!x#%3Af7!s[FP!s[+!#9r$3Af8!s]FQ!t:,4E!y|$!sYDR!sY&Q3A!wT&9Q!wOMSO6O3SB|!#4M+!#6Z$AO2SB}!#6Z%}!#4W%SB~!|YF2!|Y42!|Y3ZO2SC0!#4@9[O2SC!#=]$12SpB113`!#;K&!#7x$!u\$8!u\NRO6!wO$B|Q4E!|8$!saLTO6QBu!v=3BO2SC2!v=%C2!#7n&!v:D!x=FVO4SC3!x@$SC4!vi3Q!s9$4QC1!v[:\O2SC5!v[3013hQ!x'G!toFU!z-&SC6!tl56!tl%0!&u6%!t1+C3!$s@%!/+y00!zx%!u#%!$s$&\fGO6!#<<5!sQ%1O3!&OF%S!#81$!#M:$f:f!%Jc&!s8%Bf9!s812R!#8e$2!#8o'!s@/f9f!#7a&!#9;$u!t+-hi3j2x!z=%j!'7E$f0O4n2002!#4T$01020141120!s7&00QBu!zi&0QBy!wv/Bq!#E{+!wa$ANO1f0Q4c!zZ$y!%``$212!1-^0BlO2SC!0`Q&AOO2SC!$,9+C7O1SC!$,9$pQAQO2SC:O2SC!$,29C7QC!$,2&C9O2QC8QC:!$t;TOQAQ!$3c&Q!$/Z+!y8$<QC;!u91sO2SC=!$/N+KO2SC>!u;,=O1SC?!$/N/!$o^$C@O2SCA!uB:=QC?!uB'?O2QC>QC@!$/NVK!tC,!$/N/K!$/N-?O4SCBQCA!$/N>!$r~$CC!%N=-CCO!-FrU6V!$/H1V!t%%D!$/H7BTO1SC!$-^&BUO2SC!&`o8!1LI$CGO1SC!&`o,C!&`o$C!&`o\6U!${o%CJO1SC!&`o,C!0bh$CL!%]n~!#7M+PO2SCM!#7M%M!#7M%!#b]FFO!,[n_!$l@h!/vU%CO2SCN!#ws,SCO!#bj'CO!,[MPAQ!$ke-!t'$!#:Y$AQ;2!$^g'1!s?+!#aJ4f!#n#&XO2Q1\fWO!,[O~!,[O~!,[OcO!-~[&3O3Q!#5C$!~u6!%ZLH!-S%$C!1P3/CPO!%ZL>VO1Q!~c7CEQCFQCHQCIQCKQ!|{g!%ZLu!1Rt$CQ!#mB1CQp!%;0$O2!%ZBeGp+06R!%ZB477!%ZB?SO!%ZBW@k!$6J3!%Z@&@j!%Yy%!-4NH!%Xe4Z!%V#1!%Wh1!%Vh-!sn/m!%WD:f=Q!%Ve~!%Ve3!&]Nd!$nb@F!%V1Y:FQCNO3SCR!$/SK!%Uj\!/[B+!sS@CR!%UjQ!%Wn,!%Lb~!%Lb0!s+$!%LYT!%L5$@z!#t8&f7!#9|,?Q23Q!$+V$!#3;$f8!sD$f!$+O-4O2Q!%IC~!%IC7!%I4,70p+073p+071!%I4774!#;i%e!%I4,77!00i&Cfd!1X&$4p!$mi%!#pi$>p+06!#?e$p!#f]&Np+06O!%I-~!%I-\!#7q'!2-;$CS!ul&TO2SCT!#BT%TQ1QQCSp+06c!#7{&!%I8~!%I8~!%I8=!#PJ$!#wR&i3k2D!uJ%ki3l3_!1uS$3l!sE$ui3m5Hfil!#cZ$m!#AK>!#Ak/1!sF3i3n4Hgf'!t8$n!#o~2X!#o~&;!#o~5!&Sc%!4^A$Pp!4aj&Hp!4cN&@f{fw!&\g$!&\<+p+01cf:f0f!-rP$EQ2F!#@R+8O1!s0&6!%;}$E!#zQ+X!{b%!$vT%3hg03ob!tO%,!$xE'!sh1f8!-'a%AlQ10!sq-QA5!%u:,!1cO&7!$5S'!ss,O2O1!%JB%8O1!3:o$5!5'f$p!%Ij&6O3SCUO1g041E!s<-2!-WU%1Q!2Q9$!$f,+CV!s6,6O2SCWO2SCXQ1!-TA'!$ff+!tb&!$hK'1!$hM'!sI-!$h>%!#V~$GQ!2m~+!sn0CVO1SCY!$gQ+CZ!sE0XO1SC[O2SC\!#c2$10Q!sI-1QQCY!sO$WO1SC]O2SC^O2SC_O3!$d;+!s]$O!$d@/!s9'4bQCZQCZ!#So&ZO2QC\QC_!$dEa!#Bd%2B!/W5%!#tQ%QC[QC^!$dKQCX!sZ$!#UOHCVQC!2C#&CYO2QCWQC!1\~&C]!#UG$OBO!%M#;>!#5O$`!$cVVBe!#S%$aO2SCb!#XP+`O1SCcQ!$cI'CaO1SCdO2SCeO2SC!2J,8QC`QCc!u1'cO2QCbQCe!#ZmSCaQCd!sm'd!#Zm+]O4QCf!u~;?!u~%g!#Zv+@O2SCh!uL,gO1SCi!#Zv/!&Tk$CjO2SCk!uK:gQCi!t\'iO2QChQCj!#ZvV@!tC,!#Zv/@!#Zv-4O4QCk!#Zs>!%R'$Cl!#Nd/l!#ZsWK!#Zs1KO!-zgB6FO2SCm!tJ0mO!-zg9!%9=$SCn!sU0nO!-zd^6J!#Zv&!'?'-QCoO!-zd8!u2&0p!#`w&p!s]0p!s]%!#[=e!#6t?XO2O1SCq!#66$U!#6w,1QQCq!sR0V!$yc'3!#[mF<O1!0FZK!'/#'b!'/#&!0'xS!&%w,7!-\m;!0]e9!-z`K!%y4~!#N<$}Q75!%MXL!%s],!s}@;D!&$\+74Q@t!&$A,!#M#jQ!xX8AYQAZ!zB%!#|>%8r!zQ/f4f5!0=A%1Qf4Q1Qf5!%LG%3!#L4df!%4h6!{3$^!%4h&]!s=0`!s=$,!&Yw%cp!&Sh%66!#J|%!#Jj$!%4u~!%4u;i3o!1hE$6pB213o!s<$!#`m~!#`mA!vS%QCUO2g042k!#De1!1Vv'Am!#M'0!sX$O2O3SCreQCr!%j0%AhQ!#FF-Yf0!%-D/7!wt%9O!/ad&Df!0lo1!#F8+9p!%-n&O2!#u>+fKOGi3p2K!#KB$pi3q6Hrest!vn%qi3r5!s6$pB013!{A%u!x3Ci3s3Hw!sh%si3t3Hb!s3%ti3u3FR!s3%ui3v5Hinv!s5%vi3w4STK!'iG$wi3x3WM!s3%x!t??012Si3y3MI!sS%y!sSEz4ART!sT%z!uBBSi3{4PRES!tr${!s+%i3|3RT!vP%|i3}3HA!u:%!$M8$}i3~2B!'-h$~!s+${!t4'1!#No9!sL$|!sL+1!sL9fw!/Vk'Si402F!s2$40!#OU6!15x$!sR'12v!sR%1!sRE22v5!sR$2!sRE32v!z7$43!sRE42v3!sR$4!sRE52e7!sR$5!sRE62e!uR%6!sRE72e!uR%7!sRE82e!uR%8!sRE92e!uR%9!sRE:2e2!sR$:!sRE;2e1!sR$;!sRE<2v!s~%<!sRE=2v!s~%=!sRE>2v!s2$4>!sRC!z~2!}054?2m!wr%?!sr20!sr<!}|:pB013X!sl?213i!#h}$i4@5Hpo!#4s$4@!sg$|O8f2O?i4A3HwrpB214Ai4B4Elen!s4$Bi4C2Ho!sY$C!sY$u!tb?212Ti4D5Hoacc!s[$D!s[10!s[<E5Hbrng!s[$Ei4F5Hb!sj'F!sdEG2Hz!u#$Gi4H5HBtop!sa$H!tMHSi4I2HU!sX$Ii4J5HrngE!s5$J!sa?!x=%K5Hacc!sU%K!sUEL6Hhome!sV%L!sVEM4Hcl!sT%M!sTEN4HBfh!sT$N!sTEO4HB!#U]$4O!y\7!sT'!w'%P4Hbfs!w,$Pi4Q6Henvsp!s6$Qi4R4STKf!s4$!#bi,4Ri4S4LOW'!s4$Si4T2MI!s2$Ti4U3STK!s3$U!s+%i4V3Hbd!t`$Vi4W3Hcf!s3$W!uCEX4Hcl!~/%X!sTEY5Hlive!sU$Y!ur?!sU%Z3Ht!yi%Z!sSE[5Hen!#36%[!|>+!vv9Si4\2LK!sR$\i4]2LV!s2$]!u9E^2CR!sR$^!taE_3VS!t_%_!sSE`3SP!sS%`!sSEa3FRS!sS$a!sSEb4ART'!sT$b!sTCpB013;!szEc4Hrok!sz$c!sTEd2Hm!sR$d!sREe3Her!sS$e!sSEf3Hg!zj%f!sSEg3Hf!t$%g!sSEh4Henv!sT$h!ydC!sZ$ui4i!}T$E!x4%i!t2?!zB%j3Lcs!sS$ji4k3Lc!vo%k!zDEl3L!}Z&l!sS?!t5%m3Lcw!sS$mi4n5Lcse!|d%n!t7Eo6Labo!}i&o!sVEp5Lmon!#:Z$p!sUEq6Ltran!u{%q!sVEr5Lrefl!sU$r!sUEs4Llo!#:n$s!sTEt4Lp!#:a%t!sTEu5Lpus!#8D$u!yfEv4Lown!sT$v!sTEw5Lper!|B%w!sUEx5Ls!xC'x!sUEy4Lst!z&%y!sTEz3Lmi!sS$z!{9E{3HA!v2%{i4|3LRT!s3$|!vnE}3LOW!sS$}!tbE~5USP1!#CW$~!sUD503SPHpB0150!sSE12LO!sR$1!sRE23LO!~]$5!#Ky'!#9i;532HK!sR$3i545Hsep!|6$54i554Hop!s|$55i564Ho!%-t$56i574Ho!%rQ$57i584Ho!0[?$58i593Hi!yk$59i5:3Hb!~F$5:i5;2Hu!s2$;i5<3Hr!|B$5<i5=3Hba!s3$=i5>2H!sX%>i5?3Hk!sL%?i5@2H!y7$5@i5A2HA!s2$Ai5B3HFD!s3$Bi5C3HM'!s3$Ci5D2FR!s2$Di5E4Hi!#6;$5Ei5F2Hb!s2$Fi5G1Q!s1$Gi5H3act!s3$Hi5I1!y?$5Ii5J2!#51$5Ji5K2f!}u$5Ki5L1F!s1$Li5M2u!xj$5Mi5N2u5!s2$Ni5O2u4!s2$Oi5P2u!va%Pi5Q2b7!s2$Qi5R2b!sb%Ri5S2b!sb%Si5T2b!sb%Ti5U2b!sb%Ui5V2u!wC%Vi5W2u!wA%Wi5X2u!ww%Xi5Y3j5!s{%Yi5Z3w48!s3$Zi5[3w4!sM%[i5\3w3!sr%\i5]3w2!t?%]i5^3w!{4%5^i5_2j!sf%_i5`2j!se%`i5a3osz!s3$ai5b2!#4Y$5bi5c4lef!vi%ci5d3nx!s3%dpB0131i5e1!xT%ei5f4!#YJ&5fi5g3!#If%5g!sR$!s+$2Fi5h2!sK&hi5i3mo!xU%ii5j3P!xb&j!sR${i5k3lvs!s9$ki5l3cr!s3%lo").
Qed.

(** "unexpected end of file" (0x23e60): a literal the runtime keeps addressable (its ACC_LITS row), with one 0 byte
    of rodata after its NUL up to the next 8-aligned address (as PGzgetsOkA's). *)
Lemma grK_elit : ro_litA RT GRDA_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#$i6p%1p%2p%3p%4p%5p%6p'2g01nlS10g0000S11g00PRS12g008HS13Q!s%$g0049S14g004^S15O1O1S16O1S17!s2%8O2g00;5S19Q!sl$@cS1:g00Q0!s6$43JO2Q12Q!sc$2S1;Q18O3g01hgQ11Q18!sM%4mS1<p,2RTg046OS1=f0O3i201zpB0120g033]S1>g00XQS1?!sz$4!s%R!u7&@O1S1AO1S1B!s7%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1!s$'S1J!tG:3!s/-!s%/!t5$KO1S1LO1S1MO1S1NO1S1O!sv%P!t',!t1'QO2S1Rg00aWS1SQ1?Q1:Q1QQ18O2S1Tg037LO2S1Ug000mS1V!vV$O1g0038S1Wg003[S1XQ1CO1!s=$5CQ1WQ1X!t]$O1O1pB1!xf$Yg01^O!sf$f1f0O3S1Zg02AmS1[g00?LS1\f1!tK&4!s\%i211mpB1121i222Σ!s2$2S1]O2g021XS1^g01TVS1_g01U0S1`g00\9S1ag00^dS1b!yB%0NS1cO2g01S;!tR$p,2ΣO2O2S1dp,5fk_ofg023dS1e!yU%fg025AS1gO2!v7%g00[YS1hQ1dO1S1iQ1h!s`'Q!s[$1S1jO2S1kQ1hQ1g!sm%lg01miS1mQ1c!zE$_!sD$?g022?S1nQ1fQ1kg01oFS1o!sK$c!sQ'1!u3$22aS1p!s\$!s%%:g023AS1qQ1dQ1iQ10!sQ$iO2!t^0Q1j!sA'!te$rOBQ1g!tj'!sA'!tx'O<p,4HfkEO4S1sQ1lQ1^Q1SQ1_!v=-6]S1tO1!um12S1u!sP48:S1v!sP6w!sP49WS1x!sP6y!sP$?g00X3S1zp,5cr!sF$t!sF%{!sF%Q!sA/v!sA%|!sA6x!sA%}Q!{N,:!sz0!sl2!s5<!tm&~!so+!t20!s]B20!uv%Q1`Q1`p,5lv!tN-!s3&!u<%2!s852!s8,!su&3!sr%!s>,x!so64!s]45O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2!u]'!{R-t!{R$2>!yn%2?!sI6v!sI%@!sI&A!sI6x!sI%B!sI&C!sI$!xC%!x-%!wq%!w-$!vU&!w}&!sm%!vX,O1S2D!s;0!tM&EO2S2FQ!s-%G!sH0!}f%2HO2S2I!t$'h!vf0O1S2J!sc&KQ!sQ%LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2Ug02;4S2VQ1uQ2=Q2?Q2TQ!~h4Q1n!vz0Q2>!}S&2>!~17rO<Q2VQ1wQ2<Q2AQ2S!szBvO1Q2@!sz'@!sz?yQ2;Q2CQ2R!szBxO1Q2B!sz'B!sz?{Q2:!s+$Qg02;]S2W!xV${Q10p-0Q1{O2Q19!s1%Q1{O3eO3!s_$|Q29!s+$PQ2W!y+$|!sZ'|!sZ,|Q1|!sZ,}Q28!s+$O!sZ$}!s%$!sZ%}!sZ,}Q1}!sZ,~Q27!s+$Ng01nNS2XQ1~O1Q2VQ20Q26!s+$MQ2XQ20!s=&3Q25Q2IQ2L!vF8Q22Q2GQ!#7v6Q!#7q0Q1qQ21Q2F!sSJ!{_0Q2D!wH'DO2!{e0Q2E!sA'!{#$YOB!sF4!s;1eO1Q2H!s['!{T$ZO<!uU:4Q2K!u$T!yJ$J!t0'J!u$6!t`82ZO<O6!s$3p,4HresO4S2[Q!|y$<CS2\!#=3$2]!#8M$Q1iO2S2^Q2\!#383_!sI&2DO2S2`!sI%!#580a!sI'>O2S2b!sl0!#3#%c!sI'JO2S2d!sI0!#44%e!sI'!wO$f!t70!sl&g!sI'BO2S2hQ2\Q1aQ1b!vr%O2S2ig00_d!#@I12jO1S2k!ub'hQ2j!#8-$l!t30!tV&m!t3'@O2S2n!t3$gO1!sd,!#@A%2o!u<0!#6$%p!sd'!y0$q!t/0!sI&r!sq'jO2S2sg02=YS2t!#FE&!#G9$2u!s6$!#F:1!sB&vO1S2wO1S2!v7&yO2S2zg00WWS2{!tN$uO2S2|!t\'yO2Q!s?$g00oLS2}Q2u!s<$S2~O2!#ES%30!s/'!ud'!sl$32g02>AS33g02>]S34!sc%f1O3pB0000i232HapB0123S35Q32Q33!si'!t-+pB1!sF$6g02<hp,4addrg00Cgp,3ptrp,2DSp,2ISp,2g0O4O1S37!u}$AO1S38O2S39!s}&37!#EF%zQ38!s1'g00j_Q37!s9$!tE-!uJ$:Q2tQ!vu%2xO1S3;O2S3<Q!vC+3;!vC'Q!v>%!sH%=!v>,>!s/'?!uY&!v%%3;!v%,!u{'@!u{0!sk,!u{'Ap,5HBf63!#Bb,2BfO2S3BQ2{!s3$!vZ$S3CO2S3DQ1SQ3BQ3CQ1Rf0!s1%f6Q10g02?Ag02?g!wx'O2Q2|eS3EO1S3FQ3>f:Q!s3%GQ30g02GUS3Hg02H5S3IO1g007<S3JQ!s3%2c1S3KQ11!s3$I?S3L!s3+]S3Mg02JAS3N!s;'JlS3Og02KKS3PQ3Pg02KkS3Qg02LKS3R!#Hl$NcS3S!}_$JO2g02RES3TQ!s9&QO2S3UO4g02OFS3VO7g02OfQ!t3&Q3!sG$Wg02PHf0f2!um$0;OS3Xg00;oS3YO2Q19Q3Xg02Q:f0f2O2Q3YO3dg02Qf!t4$zf1O3O4S3Zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!w9$i277__arith!s<$7i287__sat68!s7$8i29!s7&5!s7$9i2:2H!y%%:i2;1H!s1$;f1f0O2n200100001012!s/$00i2<1a!sb$<i2=!ss&4!s7$=!sy'>!s=&6!s7$>i2?!s7&7!s7$?!tZ'@5cstr9!s5$@i2A!s5$!tx%Ai2B!s5$!sY%Bi2C!s5$!sy%Ci2D!s5$!u<%Di2E!s5$!tV%Ei2F!s5$3!s5$Fi2G!s5$2!s5$Gi2H!s5$1!s5$Hi2I!s5$0!s5$Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L5HfkE!s5%LQ1>Q1UQ1]Q!#M~$2[Q2UQ2]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2kQ2lQ2mQ!#7d,2oQ2pQ2qQ2rQ2sQ2zQ31Q35Q36Q39Q3:Q3<Q3?Q3@Q!}Q-!}+0?Q1T!#X2Q3!s/44!#7m,3[O1S3\O1!s$IS3]O2S3^!~['Q!~9$Q!~2$Q3H!}s$Q!}{&Q!}v&Q!}q&Q3M!|Z,OQ!}]$Q3QQ!}S+@Q11Q3U!}F'8O2O3Q!}V+3]O2O4Q3VO7Q3WQ3Z!wh$!x~%!y;%6Q3^f!x#%!yj%!z#%9!{b%!{]C!sR$<!s+$!{M&!s+$>!s+$?!sv-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$LQ1UeQ!#ZF'Q1YQ1Zg0480!#>y&AFf2!u#$5g01QGS3_Q2iQ2iQ1[Q1\f2g01Qh!#?^$f0O3S3`g01RE!s8/aO4i2M1r!ut$Mg049MS3bO3g04:gQ!sw23Q3`Q3aO4!sT%S3cQ3bO3Q2ig00^MS3dQ2if0!s;$S3e!s_,5!s_1f!#\:'i2N1xpB112NS3fO2g04;@!tE34!sd1!tB'Q!t0/6!t0;!t'%!#aM$O5lemm!#>B$Og04<1!sm$!u<%f0O2Q3ff0g00_DS3g!#G'&!#]\$S3hg03m4S3iQ19!s^$!sH+2!|c73!|`'!|o/BO1S3jO1S3kO1S3lO1S3mO1S3nO1S3o!|]5p!t+'!#dh$3qO4Q3hO3Q!w2$Q3hg01UGS3r!t`C!tW+3Q3mO!}q8s!#CT&4Q16O1S3!#Ga$3uO4S3vQ!t2E3!s53!u\%wO1S3xO1S3y!sw%z!tH3{!st-3Q1@O1S3|O1S3}O1S3~O1S40O4S41!tS3!s`&LO1O4S42!trL!v%+w!tO$43O!v-544!v--3Q3[O1S45O1S46!sH$4S47!t?F4Q!uf3!sL$@O1S48O4S49!u+I!s%$!v`%!su6BO1S4:O4S4;!tbH!s~+!w_$4<O1S4=O1S4>!t'67O1S4?O4S4@!tzH!sk85!vQ%A!tmI3Q!t]%B!sp2!tU%C!tUIB!tU5!x/%DO4S4E!vGL3Q!v?%FO1S4G!t`8H!t`IG!t`514Q!|w&4IO4S4J!x}K4F!ss1O1Q!uO%K!xpN!{`7Q!~P$4L!sm3!{w&G!x7%M!|{O!#5c,3j!t@5!tH+12Q1I!t-%N!{}N!s%04Q1KO1S4O!t6BF!t6%P!t6L!uJ/4!#3{$!w}$Q!t1<E!t1%R!vIQ!sw>!s[1!#5p$SO1S4TO1S4UO1S4VO1S4W!tG%X!|{K1!uO/MO1S4YO!uR$Z!tWB2wO1S4[!s@%S4\O4S4]!x$N!t/B!tb$2vO1S4^O1S4_!t7'`O4S4a!}xN!s+%4YO1S4b!tB5O1Q!u3%c!wrL!sw%bO1S4dO!u;A3|O1S4eO1S4f!sE$4S4g!y'N4dO1S4h!t27!s|%iO4S4j!#3@K!sp5!vo%k!voR4Q1NO1S4l!sv3O!vo,m!zBR!#{$$4n!su58O4S4o!vUK!{j$!sh112Q!wF$4S4p!u`N!|a%q!su5!t_$r!uVK!sh72!s?$5!s5$4S4s!tdL!sx%!~O$tO1S4u!t&4!#9D$v!tlLu!tl:!#Oc$S4wO4S4x!vUO!tg$y!tg:z!tgL!sh6!{U${!vKO!sq%TO1S4!}B$}O1S4~!t$412Q4_!wR$50!toL!sm540O4S51!~@O}O1S52!sp5wO4S53!~8K!sh612Q46!uI%4!#52Q|O1S55!sx3!y0,!u&$!t&&7!y0N55O1S58!s}84Q4^O1O1S59O4S5:!wLK!su63qO4S5;!y=R!uq%SO1S5<O1S5=O1S5>O1S5?!t04!tr%@!trL?!tr:A!v[O!tZ$B!sp412Q4[O1S5CO4S5D!tbL!sp53uO4S5E!#4:P!vF%!#Ei3!#5}&5G!suQ13Q!wE%H!sx5!y@&H!z7%I!t#R!s2'!zw$1S5J!s,%K!t4:D!t4%L!whOFO1S5M!su84Q!#ou%5NO4S5O!~7L!su5!sh%P!xWK!s/%5HO1S5!#E75!s^$CO1S5RO4S5S!#4jM!su8!sm%T!uVK13Q!wI8!{4%U!#4gN!tb%!xE$O1S5V!sz4!}&%W!wAL!sh5!~V%X!#3`S3!#A_%S5YO1S5!#Fz1Q12!#<\$4S5[!tlH!sh44IO4S5\!uQLY!sf1O1Q4:O4S5]!ylN3nO!uI$^O!uD42v!uD%_!uDI!sh61!#hX'5`O4S5!#IiK!#_34Q!sh%b!sh3!#_J$3jO1S5cO4S5d!sH4sQ12Q4O!uC%e!sE4!#\s$3Q4e!t8$4S5f!{^L!s/$4lO1S5g!u$3O1Q3;O4S5h!}DO!sm7!uO%i!zoLP!tW:!#K%'h!sqK!#I?5!#cK$HQ2iO1O3S5kO3S5lO3S5mO3S5nO3S5oO3S5pO3S5qO3S5rO3S5sO3S5tO3S5uO3S5vO3S5wO3S5xO3S5yO3S5zO3S5{O3S5|O3S5}O3S5~O3S60O3S61O3S62O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6MO3S6NO3S6OO3S6PO3S6QO3S6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6XO3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3O3Q!#hu+v!#gW0Q6_!sE/41!sE3^!sE02!sE3]!sE07!sE3\!sE09!sE3[!sE0;!sE3Z!sE0@!sE3Y!sE0A!sE3X!sE0C!sE3W!sE0E!sE3V!sE0H!sE3U!sE0J!sE3T!sE0K!sE3S!sE0L!sE3R!sE0M!sE3Q!sE0N!sE3P!sE0P!sE3O!sE0R!sE3N!sE0X!sE3M!sE0]!sE3L!sE0a!sE3K!sE0c!sE3J!sE0g!sE3I!sE0j!sE3H!sE0k!sE3G!sE0m!sE3F!sE0o!sE3E!sE0p!sE3D!sE0r!sE3C!sE0s!sE3B!sE0!}X4A!sE0x!sE3@!sE0z!sE3?!sE0{!sE3>!sE/50!sE3=!sE0!~|4<!sE03!sE3;!sE0!#tZ1Q6:!sE0!#3C39!sE0:!sE38!sE0!#3C37!sE0!#3C36!sE0!#3C35!sE0D!sE34!sE0!#3C3!#6q/5G!sE32!sE0I!sE31!sE0!~|40!sE0O!sE25~!sE0!~]35}!sE0S!sE3|!sE0T!sE3{!sE0U!sE3z!sE0W!sE3y!sE0!#3b25x!sE0[!sE3w!sE0\!sE3v!sE0!#4H25u!sE0_!sE3t!sE0!#4g25s!sE0b!sE3r!sE0d!sE3q!sE0e!sE3p!sE0f!sE3o!sE0h!sE3n!sE0i!sE3m!sE0!#6325lO3g035Y!sG&3!t,4kO3Q10!s4%O2O3!s$~!s$P!tq,3bO3eO!$73$;!s+%i2P5Hart!$:#$Pi2Q2m!s2%Qi2R3Σ!s3%RO4O4Q!$fr%Q1=Q18O3eQ1;f0O6i2S1!$0m$So").
Qed.

Lemma grK_emsg_ro : ro_bytes asegs GRDA_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_slack : ro_bytes asegs (GRDA_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GRDA_EMSG msg_unexpected_eof.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#$iRp%1p%2p%3p%4p'2g0038S10g003[S11g0049S12Q!s%1g004^S13O1O1O1S14!s,%5O1S16O1S17O1g005CQ10Q11Q!sG'8O1pB1000g01gQg00?LS19f0O2g033]g00]6Q19f1g046Og00ZAg00b2g0000S1:g043JS1;g01UGS1<Q1:g00X3S1=g02GUS1>Q1:O1O3O3O1S1?O4S1@g01QGQ1:!sT%aWS1Ag00WWS1BQ1=f0O2Q1Bf0g00PRS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg04<S!u$$Q!s_,!vF08HS1G!s7'G!s%1!v4$!s$=S1HQ1?f0g021XS1Ig01TVS1Jg01U0S1Kg00\9S1Lg00^dS1M!uV%0NS1NO2g01S;p,2RTp,2ΣO2O2S1Op,5fk_ofg023dS1PO1O2S1Qg025AS1RO2g00XQS1Sg00@cS1Tg00[YS1UQ1OO1S1VQ1U!sj'Q!se$1S1WO2S1XQ1UQ1R!sw%Yg01miS1ZQ1N!w?$J!sD$Sg022?S1[Q1QQ1Xg01oFS1\!sK$N!sQ'!wm%22aS1]!s\$!s%%Tg023AS1^Q1OQ1Vg01nlS1_!sV$VO2!tc0Q1WQ!sA&!tj$`OBQ1R!to'!sA'!t}'O<p,4HfkEO4S1aQ1YQ1IQ1AQ1J!vL-6]S1bO1!ur12S1c!sP48:S1d!sP6e!sP49WS1f!sP6g!sP$SQ1=p,5cr!sA$b!sA%h!sA6d!sA%i!sA6f!sA%j!sA'TQ1T!sz0!sl2!s5<!th&k!so+!t20!s]Cl!uq%Q1KQ1Kp,5lv!tN-!s3&!u<&m!s84n!s8,!su&o!sr%!s>,f!so6p!s]4qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!u]'!{R-b!{R%z!yi&{!sI6d!sI%|!sI&}!sI6f!sI%~!sI%20!sI$!xC%!x-%!wq%!w-%l!w}/!sm%!vX,O1S21!s;0!tM%22O2S23Q!s-%4!sH0!}f%25O2S26!t$'U!vf0O1S27!sc&8Q!sQ%9O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2Bg02;4S2CQ1cQ1yQ1{Q2AQ!~h4Q1[!vz0Q1z!}N'z!~+7`O<Q2CQ1eQ1xQ1}Q2@!szBdO1Q1|!sz'|!sz?gQ1wQ20Q2?!szBfO1Q1~!sz'~!sz?hQ1vQ1hQ2>g02;]S2D!s:$hQ1_p-0Q1hO2g00;5S2E!s6%Q1hO3eO3!sd$iQ1uQ1iQ2=Q2D!s5$i!s_'iO2Q!sZ&iQ1i!sZ,jQ1tQ1jQ2<!sZ$j!s%$!sZ%j!sZ,jQ1j!sZ,kQ1sQ1kQ2;g01nNS2FQ1kO1!sB$lQ1rQ1lQ2:Q2FQ1l!s=&oQ1qQ26Q29!vK8Q1nQ24Q!#7{6Q!#7v0Q1^Q1mQ23!sSJ!{d0Q2!#7m&2!#3w$!{j,Q22!sA'!{+$GOB!sF4!s;1PO1Q25!s['!{Y$HO<!uU:pQ28!u$TfO1Q27!t0'7!u$6!t`82HO<O6!s$3p,4HresO4S2IQ!|~$<CS2J!#=8$2K!#8R$Q1VO2S2LQ2J!#3=3M!sI&21O2S2N!sI%!#5=/2O!sl'zO2S2P!sl0!#3+%Q!sl'7O2S2R!sI0!#49%S!sI'!wO$T!t70!sl&U!t7'~O2S2VQ2JQ1LQ1M!vr%!|3$_d!#@U12WO1S2X!s`'UQ2WO!uA$Y!t00!tS&Z!sN'|O2S2[!t0$RO1!sd,!#@C%2\!u90!#6&%]!u9'!y,$^!t/0!sI&_!sq'WO2S2`g02=YS2a!#D?&3!sL%b!s6$!#D/1!sB&cO1S2dO1S2e!s7%fO2S2gQ1B!tI$bO2S2h!tW'fO2!s?%g00oLS2iQ2b!s<$S2jO2!#H,$S2k!s/'l!s^'!sl$mg02>AS2ng02>]S2o!sc%f1O3pB0000i212HapB0121S2pQ2mQ2n!si'!t-+pB1!sF$qg02<hp,4addrg00Cgp,3ptrp,2DSp,2ISp,2g0O4O1S2r!ux$!s1$sO2S2t!s}'rO2!s1's!s1'g00j_Q2r!s9$!tE-!uJ$uQ2aQ!vp%2eO1S2vO2S2wQ!vC,v!vC'Q!v>&!sH$x!v>,y!s/'z!uY&!v%&v!v%,!u{'{!u{1x!u{3|p,5HBf63!#B_,2B!wW$}Q1B!s3$!vZ$S2~O2S30Q1AQ2}Q2~!yO'HO2S31f0!s<%f6Q1_g02?Ag02?g!x''O2Q2heS32O1S33Q2yf:Q!s3%4Q2kQ1>g02H5S35O1g007<S36Q!s3%2c1S37Q1:!s3$I?S38!s3+]S39g02JAS3:!s;'JlS3;g02KKS3<Q3<g02KkS3=g02LKS3>!#Ho$NcS3?!}]$=O2S3@g02RES3AQ!s<&!uK$BO4g02OFS3CO7g02OfQ!t6&Q3!s]$Dg02PHf0f2!uk$0;OS3Eg00;oS3FO2S3GQ2EQ3Eg02Q:f0f2O2Q3FO3dg02Qf!tM%f1O3O4S3Hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q31f0i257__arith!s<$5i267__sat68!s7$6i27!s7&5!s7$7i282H!y5%8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:1a!sb$:i2;!ss&4!s7$;!sy'<!s=&6!s7$<i2=!s7&7!s7$=!tZ'>5cstr9!s5$>i2?!s5$!tx%?i2@!s5$!sY%@i2A!s5$!sy%Ai2B!s5$!u<%Bi2C!s5$!tV%Ci2D!s5$3!s5$Di2E!s5$2!s5$Ei2F!s5$1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I5Hres!sC%Ii2J5HfkE!s5%Jg01l@!{_$TQ1HQ1Ug01lkS3IQ!s%dg01mJO1!s$OS3JO1S3KO2S3L!#32%1CQ16O1S3MO2S3N!#4@%!t|%!#7i-!#8&&!sp'OO2S3PQ3NO2S3QQ1Z!#>V&SQ1:f0i2K1x!y@$!#=9$!sB$2FQ1S!yO%O1i2L1y!sH$L!sN&3LQ3PQ1\!#?K,!s%+T!s|$!sw'!s19T!sS'_!}j$1ol!s7%g020OQ1T!tH&4O2i2M1m!s]$Mi2N1n!s1$N!uj$H!#Fo&HO2Q3KQ3Og0213!#A20!#A+$!tT9N!#Sx'f0O1O2!uS'JQ3O!sA&3OO2O<OBQ3NQ3!sV'3NO2O<Q!#TB$2IQ2BQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2TQ2UQ2VQ2XQ2YQ2ZQ!#>',2\Q2]Q2^Q2_Q2`Q2gQ2lQ2pQ2qQ2tQ!#9G'3MO2!#9<+!s4$!#9<$3N!#91'3R!s/%!#9-/3M!#9-2!#9'/!se,!#9'$Q2wQ2zQ2{Q!#94,!#8g-3Q!#8\&Q!#8:$9Q32O1Q3Rf=!s0%2kQ1>Q35O1Q!#87%Q!#82%Q!#8,%Q39!#6k+;Q3<!s%$=Q!#7g'@!w'$B!#7W%!wI$3Q3Ag0319!s8$!s>$2bO2Q17O3O4Q3CO7Q3DQ3H!~'$!~{%!#38$4!u&$!s1$5i2O!#4k$7!s7%O!s+$!#4q$7!#66$!#6171!#61+!sR$:!s+$!#5y%!s+$<!sp-6i2P!#5z%!#5e$P!t;->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!uS%I!s+$JO4!#4[-Q1LQ18Q1?O2O1O2!xG$eg04=mQ19Q1?Q1HQ!#:Q+4?N!s=$HQ1?O3!#:V$O4O8Q1@eg04@iS3!~g%E!#3`&!#aZ$2Q2cO1S3T!#3_$U!s,%VQ1<!sT$C!#b&02!#Dy,3WO1S3XO1S3YO1S3Z!s<%[!sa-!t4-!sT%\O1S3]O1S3^!sT%_!t71!s%$2d!#5?+`!sF6!tz%!sF%a!sF&!so0!tz'3\!sO,b!so0!u^'c!se72Q!tl'd!s<-5O1S3e!sV3!ue+!sR+!sJ+!tX%!v5'f!vp33]!ti'g!s`3!s8+!vb,2Q3X!uC,h!v433Y!sA'i!tp-!#ho&S3jO3S3kO3S3lO3S3mO3S3nO3S3oO3S3pO3S3qO3S3rO3S3sO3S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3!#69~!#69,!#4zA1A!#6C&V!#6N$3VQ!#jr$S3~!#5=0Q!#FJ&!#5/?g02dYS40!#548!#5K=Q3@g02d2S41!#5K&VO2S42!#51'!sc?42Q!s^+1DO2S4!#5i&!#5k>~!#5k&!s+$!#Bi$!#5Z>0!#5ZP!s+$!#5CkQ!#4>'3[Q3}!yV~!yVX[!yV&[!yV'44!yVWQ!yQY!xl,3[O2S45!yLI5Q41Q!yAG44!yA~!yAtS46!yD-_Q3|!yD~!yDX_!yD&_!yD+7!yD~!yD>_O2S48!yDI8!yDL7!yD~!yDv9!yD-`Q3{!yD~!yDX`!yD&`!yD+:!yD~!yD>`O2S4;!yDI;!yDL:!#9}~!#9}}aQ3z!yA~!yAXa!yA&a!yA+<!yA~!yA>aO2S4=!yAI=!yAL<!yA~!yA~3_Q3yQ!#3n/bQ3x!yS~!ySXb!yS&b!yS+>!yS~!yS>bO2S4?!ySI?!ySL>!yS~!yS~3cQ3w!yA~!yAXc!yA&c!yA+@!yA~!yA>cO2S4A!yAIA!yAL@!#3n~!#3n~Q3v!#3n0dQ3u!yS~!ySXd!yS&d!yS+B!yS~!yS>dO2S4C!ySIC!ySLB!#F|~!#F|tD!yD-eQ3t!yD~!yDXe!yD&e!yD+E!yD~!yD>eO2S4F!yDIF!yDLE!yD~!yDvG!#3t0s!#3t0[Q3rQ!#T+/dQ3qQ!yz3pQ!sn0fQ3o!z4~!z4X!$-I%3f!z4+H!z4~!z4>fO2S4I!z4II!z4LH!#;#~!#;#}gQ3n!yA~!yAXg!yA&g!yA+J!yA~!yA>gO2S4K!yAIK!yALJ!#4O~!#4OtL!#3q0m!#3q0gQ3lQ!sJ0hQ3k!yh~!yhXh!yh&h!yh+M!yh~!yh>hO2S4N!yhIN!yhLM!#4'~!#4'}iQ3j!yA~!yAXi!yA&i!yA+O!yA~!yA>iO2S4P!yAIP!yALO!#NG~!#NG~!#|<&Q49g04AJ!s?%O2!$Lb4!s$=Q1FeO4i2Q3Hmi!ue$Q!s+$Mo").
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
    (eq (entry_st (wz ra') (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) (wz (-5)) (wz GRDA_EMSG) a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRDA_ERR m)) cf ->
  (forall (e' : Z) (mg : option (ptr * list Z)) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word)
          (fc2 : bv 32) (cf2 : config) (v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     (e' = Z_BUF_ERROR \/ e' = Z_MEM_ERROR) ->
     grI (crs + cr_of FGz_error) (lvs + lv_of FGz_error) Σ2 st2 m2 (PDecomp.pd_ge g 0 e' mg) ->
     grBA m2 (PDecomp.pd_ge g 0 e' mg) acc ->
     (forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk asegs m2 lo (usp + -272) -> mem_inv asegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -272)) gp tp v0 v1 v2 y0 y1 e0 e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8 y9
                    y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom asegs))) cf2 ->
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
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GRDA_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  assert (Hhead : rw_cells asegs m A
                    (head_cells addr g nxt inp outp start skip (g_how g) (g_eof g) past rst pad0 pad1)).
  { unfold head_cells. apply PGzlookA.glk_hd_toA; [exact Hm| exact L16|].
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
      split; [unfold GRDA_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GRDA_EMSG, SEGTOP_A; lia|].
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
  assert (KPe : keeps asegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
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
  assert (U2 : u8arr asegs m2 outp (gz_bytes (b_data (g_out g)))).
  { specialize (Hou (conj Hs (or_introl Hm))).
    apply (GzCall.u8arr_agree asegs m m2 _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells asegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply PGzavailA.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -272)) tp lo).
  { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                     + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
      by (rewrite <- (Permutation_length P2); exact Hbd2).
    exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
             (conj Hcl2 (conj Hcf2 LB2))))). }
  assert (Hrel2 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                    (PDecomp.pd_ge g h e' mg)).
  { refine (PGzdecompA.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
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
  assert (KAB : forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -272)) [] yq Hfr2); [rewrite grK_sp'; lia| exact I]. }
  exact (HK e' mg st2 m2 Σ2 FF2 fcc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2
           (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(** gz_decomp(state) from gz_read's frame ([ra'] its return address) on a gzip handle with out empty, next_out the
    caller's buffer at [bp]: by its contract ([GzReadContractsA.gz_decomp_stmtA], [user = true]); on the empty file
    nothing is produced; the invariant with gz_decomp's budget spent, the memory above the frame's sp as it was. *)
Lemma grK_dcall : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (ga : G) (st : St)
    (m : mem) (acc : list Z) (bp ra' : Z)
    (t0 t1 t2 y0 y1 a1 a2 a3 a4 a5 a6 a7 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config) (Q : G * list Z * Z -> St -> config -> Prop),
  crs + cr_of FGz_decomp <= cr_of FGz_read -> (lvs + lv_of FGz_decomp <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m ga -> grBA m ga acc -> mat_stable PM' -> fdfs_only PM' -> frm0 fc ->
  g_how ga = GZIP -> x_have (g_x ga) = 0 -> s_aout (g_strm ga) < 2 ^ 31 -> 0 <= bp < 2 ^ 63 ->
  rw_cells asegs m (A + GZ_OFF_STRM + 24) [C8 (wz bp); C4 (wz (s_aout (g_strm ga)))] ->
  0 <= ra' < 2 ^ 64 -> ra' mod 2 = 0 ->
  ASTA RT Σ' (pin PM' mo')
    (eq (entry_st (wz ra') (wz (usp + -272)) gp tp t0 t1 t2 y0 y1 (wz A) a1 a2 a3 a4 a5 a6 a7
                  y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 t3 t4 t5 t6 F fc GRDA_DECOMP m)) cf ->
  (forall (g1 : G) (r1 : Z) (st2 : St) (m2 : mem) (Σ2 : rts RT) (F2 : bvmap 5 word) (fc2 : bv 32) (cf2 : config)
          (v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
     grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m2 g1 -> grBA m2 g1 acc ->
     (r1 = 0 \/ r1 = -1) -> same_pos ga g1 -> (r1 = 0 -> g_eof g1 = 1) ->
     (forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq) ->
     frm0 fc2 -> stk asegs m2 lo (usp + -272) -> mem_inv asegs m2 ->
     ASTA RT Σ2 (pin (fun _ => True) (cfg_model cf2))
       (eq (MS (mkR (wz ra') (wz (usp + -272)) gp tp v0 v1 v2 y0 y1 (wz r1) e1 e2 e3 e4 e5 e6 e7 y2 y3 y4 y5 y6 y7 y8
                    y9 y10 y11 v3 v4 v5 v6) F2 (wz ra') fc2 None m2 (seg_rom asegs))) cf2 ->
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
  assert (KAB : forall yq : word, usp + -272 <= bv_unsigned yq -> m2 yq = m yq).
  { intros yq Hyq. apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2);
      [rewrite grK_sp'; lia| apply grK_out_errno; pose proof grK_facts as (_ & LO2 & _); lia]. }
  exact (HQ gb rb st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hposb Heofb KAB Hfc2
           STK2 MI2 (asta_pin RT Σ2 _ _ cf2 HC')).
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the return says of the caller's buffer, after writes [W] apart from it. *)
Lemma grK_ba_out : forall (m m' : mem) (g : G) (acc : list Z) (W : list (Z * Z)),
  grBA m g acc -> zlen acc <= len0 -> munch W m m' -> wmono asegs m m' -> (hb = true -> disjoint_from W Bf len0) ->
  if hb then bytes_at asegs m' Bf (gz_bytes acc) /\ GzReadContracts.rd_arr asegs m' Bf len0 else acc = [].
Proof.
  intros m m' g acc W HBA Hzl MU WM Hd. unfold grBA in HBA.
  destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    assert (Hall : u8arr asegs m Bf (gz_bytes acc ++ rest))
      by (apply ggA_u8arr_app; [exact Hba| rewrite ggA_len_gz_bytes; exact Hu]).
    assert (Hlen : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
      by (rewrite length_app, Nat2Z.inj_add, ggA_len_gz_bytes; lia).
    assert (Hall' : u8arr asegs m' Bf (gz_bytes acc ++ rest)).
    { eapply u8arr_transport; [exact Hall| exact MU| exact WM|]. rewrite Hlen. exact (Hd Hb). }
    split.
    + destruct Hall' as [Hb' _]. apply bytes_at_app in Hb'. exact (proj1 Hb').
    + exists (gz_bytes acc ++ rest). split; [exact Hlen| exact Hall'].
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. exact (proj2 HBA).
Qed.

(** BRK: the loop left with [left <> 0] bytes still wanted and [acc] delivered: past := 1 when eof is set, and the
    return of [zlen acc] (the model's [pr_fin14]). *)
Lemma grA_brk : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem)
    (g : G) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (cf : config),
  crs <= cr_of FGz_read -> (lvs <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
                 (wz (zlen acc)) x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_BRK) fc None m (seg_rom asegs))) cf ->
  0 < left -> zlen acc <= len0 -> grBA m g acc -> gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (mret (pr_fin14 (g, acc, left))) st grQ cf.
Proof.
  intros crs lvs Σ' PM' mo' st m g acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3
         x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 F fc cf Hcrs Hlvs Hinv FR HM' HA Hl Hzl HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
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
    + intros ms <-. eapply (grA_wbrk_ret RT AF);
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
    + intros ms <-. eapply (grA_wbrk_past RT AF);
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

(** M with out empty at the end of the input (x.have = 0, eof set; avail_in is 0 by [gz_er]), any fuel: inside a
    gzip member with no error yet, gz_error(state, Z_BUF_ERROR, "unexpected end of file") by its contract; then
    BRK. *)
Lemma grA_arm_end : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> 0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hl Hzl HBA Hused Hfrom Hfc.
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
  (* no gz_error to raise: BRK *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st
                 (fun g' s' c' => implMA (mret (g', acc, left)) s'
                                    (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' grQ c'') c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wm_end_go RT AF) with (P := fun m' => m' = m);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | reflexivity | exact Hl | exact He
              | exact Heofr | exact Hhowr | exact Ok18i | exact Hne | exact MI | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HB & HA1). clear HA1x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x3' & x4' & x5' &
                    x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> &
                    FR1 & ST1 & -> & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta. apply (implMA_retF nstep). cbv beta.
    exact (grA_brk crs lvs Σ' PM' mo' st m g acc left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1' a2' a3'
             a4' a5' a6' a7' x2' x3' x4' x5' x6' x7' x9' x11' t3' t4' t5' t6' F fc c1 Hcrs Hlvs Hinv FR1 HM' HA1 Hl0 Hzl
             HBA Hused Hfrom Hfc). }
  eapply grm14_end; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                              | exact Eain].
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to BRK *)
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wm_end_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact INA | exact FR | exact GH | exact Hzs0 | exact Hl | exact He | exact Heofr | exact MI | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  eapply (grK_err crs lvs Σ' PM' mo' g st m acc GRDA_BRK t0 t1 t2 (wz A) (wz 4294967295) a3' a4' a5' a6' a7'
            (wz left) (wz (Bf + zlen acc)) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz (zlen acc)) (wz 0)
            (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c2 _ Hbc Hbl Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg
            ltac:(unfold GRDA_BRK; lia) ltac:(unfold GRDA_BRK; reflexivity) HA2).
  intros e' mg st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2 HA3.
  apply (implMA_retF nstep). cbv beta.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  exact (grA_brk (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2
           (PDecomp.pd_ge g 0 e' mg) acc left j0 j8 w16 w24 w32 w40 w48 j56 (wz GRDA_BRK) v0 v1 v2 (wz 4294967295)
           e0 e1 e2 e3 e4 e5 e6 e7 (wz left) (wz (Bf + zlen acc)) x4 (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz 0)
           (wz (A + 28)) v3 v4 v5 v6 F2 fc2 cf2 Hbc Hbl Hinv2 FR2 mat_stable_true HA3 Hl0 Hzl HBA2 Hused Hfrom Hfc2).
Qed.

(** The copy loop from its head M, with [acc] delivered and [left] bytes still wanted, with [n] fuel: gz_read's
    post, by the model's [pr_fin14].  Budget: one gz_fetch or one gz_decomp, then one gz_error. *)
Definition grML (n : nat) : Prop :=
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel n g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.

(** M with out empty and eof clear, how = LOOK or fewer bytes wanted than out holds: gz_fetch by its contract (on
    the empty file it leaves out empty); -1 is BRK, 0 comes with eof set: M again at the end of the input. *)
Lemma grA_arm_fetch : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> (g_how g = LOOK \/ left < g_size g * 2) ->
  0 < left < 2 ^ 31 -> zlen acc <= len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Hsel Hl Hzl HBA Hused Hfrom Hfc.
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
    - rewrite Ehl in GH. eapply (grA_wm_tofetch_look RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact MI | lia | exact 0].
    - assert (Hls : left < g_size g * 2) by (destruct Hsel as [E|E]; [exfalso; exact (Nhl E)| exact E]).
      eapply (grA_wm_tofetch_small RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
              | exact INA | exact FR | exact GH | exact Hl | exact Nhl | exact Hhowr | exact Hsz30 | exact Hls
              | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & x4' & ->) & HA1).
  clear HA1x.
  eapply (grK_fcall crs lvs Σ' PM' mo' st m g (wz GRDA_RF2) t0 t1 t2 (wz A) (wz 4294967295)
            a1' a2' a3' a4' a5' a6' a7' (wz left) (wz (Bf + zlen acc)) x4' (wz left) (wz (A ≫ 3 + SHB)) (wz (A + 16))
            (wz (zlen acc)) (wz 0) (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GRDA_RF2; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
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
  - (* 0: M again, at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-.
      first [eapply (grA_wmf_more RT AF) with (P := fun m' => m' = m2) | eapply grA_wmf_more with (P := fun m' => m' = m2)];
        first [exact FR2 | exact STK2 | reflexivity | exact Hl | exact MI2 | exact HA0 | exact HA8 | exact HAh
              | exact HAlo' | exact LOS | exact LO | exact SPH | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA3). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x23 & x43 & x93 & t33 & t43 &
                     t53 & t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (grA_arm_end n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x23 x43 x93 t33 t43
             t53 t63 FF2 fc2 c3 Hbe Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Hh1 Heof1 Hl Hzl HBA2 Hused1 Hfrom1
             Hfc2).
  - (* -1 with nothing in out: BRK *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Hh1; reflexivity). cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (grA_wmf_fail RT AF) with (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact INA2 | exact FR2 | exact STK2 | exact GH1 | reflexivity | exact Hl | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA3). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4'' &
                    x5' & x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 &
                    -> & FR3 & ST3 & -> & MU3 & WM3 & MI3).
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4''
             x5' x6' x7' x9' x11' t3' t4' t5' t6' FF2 fc2 c3 Hcx Hblf Hinv2 FR3 mat_stable_true HA3 Hl0 Hzl HBA2 Hused1
             Hfrom1 Hfc2).
Qed.

(** M with out empty and eof clear on a gzip handle, at least a whole out wanted: avail_out := left, next_out :=
    buf, gz_decomp by its contract (on the empty file it produces nothing); -1 is BRK, 0 comes with eof set: M again
    at the end of the input. *)
Lemma grA_arm_decomp : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g = 0 -> g_how g = GZIP -> g_size g * 2 <= left ->
  0 < left < 2 ^ 31 -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He0 Ehg Hsz Hl Hacc HBA Hused Hfrom Hfc.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frM in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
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
  { intros ms <-. eapply (grA_wm_todecomp RT AF);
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
  assert (Hcz : rw_cells asegs m1 (A + GZ_OFF_STRM + 24) [C8 (wz (Bf + zlen acc)); C4 (wz (s_aout (g_strm (set_aout left g))))]).
  { change (s_aout (g_strm (set_aout left g))) with left. unfold GZ_OFF_STRM.
    exact (PGzfetchA.gfA_zs_out m1 _ _ _ _ _ _ _ _ _ ZS1). }
  eapply (grK_dcall crs lvs Σ' PM' mo' (set_aout left g) st m1 acc (Bf + zlen acc) GRDA_RD t0 t1 t2 (wz A)
            (wz 4294967295) a1' a2' a3' a4' a5' a6' a7' (wz left) (wz (Bf + zlen acc)) (wz left) (wz left)
            (wz (A ≫ 3 + SHB)) (wz (A + 16)) (wz (zlen acc)) (wz 0) (wz SHB) (wz (A + 28)) t3 t4 t5 t6 F fc c1 _
            Hbcd Hbld Hinv1 HBA1 HM' HFD Hfc Ehg Eh0 ltac:(change (s_aout (g_strm (set_aout left g))) with left; clear - Hl; lia)
            Hbp Hcz ltac:(unfold GRDA_RD; lia) ltac:(unfold GRDA_RD; reflexivity) HA1).
  intros g1 r1 st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 HBA2 Hr Hpos1 Heofr KAB Hfc2 STK2 MI2
         HA3.
  cbv beta. cbn [fst snd].
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  rewrite (grA_dec0 g1 Hh1). rewrite Hh1, Z.sub_0_r, app_nil_r.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frM in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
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
  (* the head rewritten with the same values (x.have := 0, x.pos += 0): the invariant and the buffer after it *)
  assert (Hpd : forall m3 : mem, munch [(A, A + 136)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 ->
            rw_cells asegs m3 A
              (gunA_hd 0 nxt1 (x_pos (g_x g1) + 0) GZ_READ (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                 inp1 outp1 (g_direct g1) (g_junk g1) how1 (g_again g1) start1 eof1 past1 (g_level g1) (g_strategy g1)
                 rst1 skip1 (g_err g1) (msg_addr addr g1) (firstn 4 pad01) (firstn 4 (skipn 12 pad01)) pad11) ->
            grI (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp) Σ2 st2 m3 g1 /\ grBA m3 g1 acc).
  { intros m3 MU3 WM3 MI3 GH3. rewrite Z.add_0_r in GH3. split.
    - eapply (grK_head_move (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 nxt1 nxt1 inp1 outp1
                start1 skip1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 past1 rst1 ao1 pad01 pad11 p11 p21 Hinv2 STKf2 Hzsb
                Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb L16b MU3 WM3 MI3);
        [rewrite Hh1; exact GH3| exact Hfieldsb| reflexivity ..| exact Hgokb| exact Her2].
    - apply (grK_ba_head (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 st2 m2 m3 g1 g1 acc Hinv2);
        [| intros _; exact Hh1| exact HBA2].
      eapply munch_weaken; [| exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [clear - Hx; lia| exact I]. }
  assert (Hbe : crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: M again, at the end of the input *)
    replace ((left =? 0) || (0 =? -1)) with false
      by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; clear - Hl; lia| reflexivity]).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-. eapply (grA_wmd_more RT AF) with (h := 0);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HMs & HA4). clear HA3x.
    destruct HMs as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & x23 & x43 & x93 & t33 & t43 &
                     t53 & t63 & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.sub_0_r, !Z.add_0_r in HA4.
    exact (grA_arm_end n (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2
             m3 acc left k0 k8 v16 v24 v32 v40 v48 k56 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 x23 x43 x93 t33
             t43 t53 t63 F2 fc2 c3 Hbe Hbl Hinv3 FR3 mat_stable_true fdfs_only_true HA4 Hh1 Heof1 Hl Hzl HBA3 Hused1
             Hfrom1 Hfc2).
  - (* -1: BRK *)
    replace ((left =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
    cbv iota.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
    { intros ms <-. eapply (grA_wmd_brk RT AF) with (h := 0);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART2
              | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact Hlh | exact (proj2 Hl) | exact Hpr
              | exact Hgr | exact MI2 | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HB & HA4). clear HA3x.
    destruct HB as (xra' & t0' & t1' & t2' & x1' & a0' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x3' & x4' &
                    x5' & x6' & x7' & x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 &
                    -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
    destruct (Hpd m3 MU3 WM3 MI3 GH3) as [Hinv3 HBA3].
    rewrite Z.add_0_r in HA4.
    apply (implMA_retF nstep). cbv beta.
    exact (grA_brk (crs + cr_of FGz_decomp) (lvs + lv_of FGz_decomp)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m3 g1 acc
             left k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' x1' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' x2' x3' x4'
             x5' x6' x7' x9' x11' t3' t4' t5' t6' F2 fc2 c3 Hbcd Hbld Hinv3 FR3 mat_stable_true HA4 Hl0 Hzl HBA3 Hused1
             Hfrom1 Hfc2).
Qed.

(** __asan_memcpy returned (RC) with [k] bytes of out copied behind [acc0] ([accN] now in the caller's buffer):
    x.next, x.have and x.pos stepped; no more wanted: the return; an error set (a deferred one): BRK; else M
    again. *)
Lemma grA_cpy_tail : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g : G)
    (acc0 accN : list Z) (rest : list byte) (k nxt left : Z) (op : ptr) (j0 j8 : list byte)
    (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 x2 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  hb = true -> grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR (wz GRDA_RC) u0 u1 u2 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz k) (wz k) u3 u4 u5 u6 (Bf + zlen acc0) left
                 (zlen acc0))
             F (wz GRDA_RC) fc None m (seg_rom asegs))) cf ->
  b_ptr (g_out g) = Some op -> nxt = addr op + x_next (g_x g) -> x_have (g_x g) <> 0 ->
  0 < k <= x_have (g_x g) -> k <= left -> zlen accN = zlen acc0 + k -> zlen acc0 + left = len0 ->
  u8arr asegs m Bf (gz_bytes accN) -> Z.of_nat (length rest) = len0 - zlen accN -> u8arr asegs m (Bf + zlen accN) rest ->
  gz_used g <= gz_used g0 + zlen acc0 -> grFrom g -> frm0 fc ->
  implMA (if (left - k =? 0) || negb (g_err g =? Z_OK)
          then mret (pr_upd g k, accN, left - k)
          else gz_read_loop gops gfuel n (pr_upd g k) (left - k) accN)
    st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#\iDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp'2p'3p'4p'5p'6p'7g000NS10g04Akf0O1g0000S11Q10g000mp,2RT!s=$2BS12p-0pB1000Q12p,2Stg0038S13g003[S14g0049S15Q!s%1g004^S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005CS1>Q13Q14Q18!s\%?O1!tJ%S1@g005ep,3ptrp,2DSp,2ISO3S1Ag007<S1BQ11O1Q!s-/?O1S1CQ11!s%%!sd%Q1C!s%$=!s%1!s85!s%Bg007\Q!uv$8HS1D!um$!ue&EO1Q1=O2!uF':O1!vp$8mS1Fg00XQS1Gg00@cS1HQ1HfYp,5cr_ofg026]S1IO1O2!s:-8:S1J!s:23dS1KO1O2Q1GQ!sm%Z!sE-9WS1L!sY/Q!sh1Q!sc%g01TVS1Mg01U0S1NQ1N!sm$lv!sJ$!tW'!s5&J!s51!tM&MQ!s^%[!s@,L!s^Eg00;5S1Og00;OS1Pp,2hbg00;oS1QO3S1Rg00<OS1Sf^f]f\fYfXfWO6g00>4S1Tg00?LS1UfYQ1Hg00A@S1VQ1<p,2spO2S1Wg00AjS1X!zY1D!yv&!wq%YO1S1ZO1S1[O2S1\g00BHS1]p,4addrg00CgS1^!z83p,2g0O4O1S1_p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fPfOfNfMfLfKfJfIOFO4g00E>f]!yO$FYf^!s/$H4S1`!}Y$f`g00IJS1af_f^O2Q!vh$J^S1bg00KeS1cg00M9S1dg00NMS1eQ1<g00O3O2S1fQ!s6$Q1\O2S1gp,2gpp,2tp!tO%!sD'_O2S1hQ!sb'PRS1i!va$!s%}!|R&jO1S1kO1S1lO1S1m!wy'!s$,S1n!s;5!s$62S1ofHfGfFfEfDfCfBfAf@!uX'Hp,2Bfg00Q0S1pQ11fZO2S1qO2O2!sJ%fWO2S1r!s3&U!s='!z4%REQ1_Q!v3&!u1$!{@$ReS1sO2O2S1t!sU+!sP'9O1S1u!sD%v!sD'qO2Q!t3'Q1sO2S1w!s`4!{$%!v9$xO1S1yO1!sm%zf?f>f=f<OOf;Q1ff:g00UWS1{Q1=O1S1|f\g00V9S1}Q1UO1O7O2f9O5Q1OQ1>!{E%O1g04CQS1~!s6%g04DgS20!{c3f\O4O2g01OIS2!#6U%fUO2O3!st$1fX!vu$!|O$fV!s|$F=S22g04GTS23!sv4]O4!u?$3g03?cS24!sn%g04HhS25Q!sY6^O4!{w$X3S26O3!s2$aWS27g00WWS28Q26f[O2Q1Gf[Q!sj9_!tE&!sK$\fZ!|S$Q11Q!xv%_O2!wA$!s3$`O2f]!uY,!s?,aO2f\O2p,4len0O3g00XmS29Q1Ufd!yr'ZAS2:faO1O!uQ+0[YS2;g00\9S2<Q1?faO2S2=!u@$\YS2>!sy&!t6&bO2!tM$!t$%f!zw'!sD&cO2O2fbO4Q1Gg02D[S2?!uf4fO4Q1HQ!s@5!#4|%S2@!su&e!t;$2g04J?S2Afg!x3$KgfG!tm$gXQ27Q1G!zR-!s%b!~k;5Q!~CJ!s$@S2Bp,2loO2S2C!u1%!s6$Q2>Q1W!u<$ZO1S2DO2S2EO2S2F!uW'H!sG$u!~3$iCS2GO2S2H!sD$!x6&j_S2I!sL'S2JQ26O3S2K!sh&2>g00k?S2Lp,2RTp,2ΣO2S2Mg00lWS2NO2!tj+O!tD+!s9$g00n2O2Q!ta%PQ28!~i45Q1lO1S2Q!u_'RO2S2Sg00oLS2T!sP'!#6R$2UQ!#7d/E!v>,VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2Q27Q2CQ2]g00cMS2^Q1Ug00deS2_p,5nstepg00f<S2`!#D[&^dS2aQ2aQ1A!#B{&O2S2bQ1!s-$cQ1Pg04M9Q2_!sY$Q2cO3S2dg04NMS2eg04NjS2fQ2>fefgO2S2gQ26!z[$OGS2hQ2fg04OeS2i!{X4kO4g04Q;S2jO2!#7A$4RPS2k!t9'g00_DS2lQ!t_$Q2l!tu-g04SfS2m!s|5fgO5S2nfiO4Q2gO4O3g04UBS2og009bS2p!t-$O1!|w54gopsp,5gfuelftQ2nQ2gfiO:n010!s#$20000fmQ2c!ts%1FQ!w/$Q!w&,Q!v}&Q2bQ!uB+bg04V_S2q!t~42O4O3f1g04X>S2rf0O:i202c'pB0120i212s!s2%1i221x!s1$2S2sfIO:f0!xa%!xj$FQ2\!t\>cQ1PQ2dQ2eQ!ww%ifkO2S2t!ww$Q!wr$Q!wm6oO4Q!wh'!uG,cQ!w^9Q!wY6ofkO5S2ufmO4Q2tO4O3Q2oQ!wOLxQ2uQ2tfm!wO4qQ2sfM!u~%!uu%7Q2HQ2[!u~Omf!~>$v!u~Bs!u~dsfoO5S2wfqO4Q2v!u~T|Q2wQ2vfq!u~4uQ2sfQ!u~%!uu%7Q2KQ2Z!u~OqfsO2S2x!u~Bw!u~dwfsO5S2yfuO4Q2x!u~Sp+01AQ2yQ2xfu!v%4yQ2sfU!v%%!ux%7Q2OQ2Y!v%OufwO2S2z!v%B{!v%d{fwO5S2{fyO4Q2z!v%WEQ2{Q2zfy!v%4}Q2sfY!v%%!ux%7Q2PQ2X!v%Oyf{O2S2|!v%Ap+01@!v+c!sk$f{O5S2}f}O4Q2|!v/WIQ2}Q2|f}!v/3p+01BQ2sf]!v2%PQ2Xp,5Hlawsg00oiQ1U!t5$!t3+Cl!#GP%p,3envp,5framep,6clientO8Q27g011E!sa83envO5S2~!sL%2d!sL?30!sL%4?!tR@O5!sM%5`!sp:4!sF%7<!uDKO7!sX%8]!sXCO6!sP%:9!u?>!sI%;T!sI<!tF+!st&=7!sN&!sH$!sB&3!sB%>Y!sB=@<!sB=A^!sB=CA!v5B!xK'6g01Dc!u>D!sW,7!#Hh$!s$3S31O2S32!},O~p+01AO2S33!}0EE!}0gE!t@%5S34p+01CO4Q33!}6WNQ34Q33!sk%!}96GQ2sfb!}9%~Q32Q27Q30Q31!v>N!t'$!uq%2S35!vAEI!vAgI!t@%5S36!u?$O4Q35!vAWRQ36Q35!sk%!vA6KQ2sff!vA$!v8$p,4HresQ27Q1Mp,5fk!#a7&!s3,KO!y|$7!sK3J!sK68!sK3L!sK69!#M;&6!#bu+I!sA%:!sA6J!sA%;!sA6L!sA%<!#MX'Q1H!sz0!#d5;!#dD6S3=!#NI,!t2-!s]C>!ul%!#d?$!#du/!#d;1S3?!s84@!#dP1S3A!sr%!#e-/!s]4B!s]4CO2S3DO2S3!zz$FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3L!|'$7Q3K!|'RHp+01!sn$M!|'EN!|'gN!t@%5S3!s0$LO4Q3M!|'WWQ3NQ3M!sk%!|'6PQ2sfk!|'%!v8%7Q38Q3J!vARL!uq%2S3O!vAER!vAgR!t@%5S3P!u?$O4Q3O!vAW[Q3PQ3O!sk%!vA6TQ2sfo!vA%!v8%7Q39Q3I!vAR!tu$RO2S3Q!vAEV!vAgV!t@%5S3!vK$TO4Q3Q!vAW_Q3RQ3Q!sk%!vA6XQ2sfs!vA%!v8%7Q3:Q3H!vART!uq%2S3S!vAEZ!vAgZ!t@%5S3!tJ$XO4Q3S!vAWcQ3TQ3!sz$X!vA7\Q2sfw!vA%!v8%7Q3;Q3G!vARX!uq%2S3U!vAE^!vAg^!t@%5S3!yf$\O4Q3U!vAWgQ3VQ3U!sk%!vA6`Q2sf{!vA%!v8%7Q3<Q3F!vAR\!uq%2S3W!vAEb!vAgb!t@%5S3!we$`O4Q3W!vAWkQ3XQ3W!sk%!vA6dQ2sp+01@!vD%!v;%7Q3=Q3E!vDR`!ut%2S3Y!vDEf!vDgf!t@%5S3!}+$dO4Q3Y!vDWoQ3ZQ3Y!sk%!vD6h!vD&D!vD%!v;%7Q3>Q3D!vDRd!ut%2S3[!vDEj!vDgj!t@%5S3!{-$hO4Q3[!vDV23Q3\Q3[!sk%!vD6l!vD&H!vD%!v;%7Q3AQ3C!vDRh!ut%2S3]!vDEn!vDgn!t@%5S3^!uB$O4Q3]!vDW7Q3^Q3]!sk%!vD520!vD&L!vD%AQ3Cp+01IQ1Sp+028!sj$p+026!w:$p+022p+021!#T@&LQS3!#l_$!t\+!#S'37cl_livep,9cl_frames!#pS$!t+$,1cp+024!t0$g01MnS3`!uR57dblocksp,7i!s0%Q21Q1A!tb$O2S3aO6S3bQ1gp,2tp!#qC$@Q27!#T'+1cp,2sE!t<%,2m!s0$3p,2spQ1PQ1BQ2aQ11Q11O2S3cO1!$-J%1UGS3dQ3!x4$!$3J%2B!#wb'!#y&&2S3eO4g01UgS3fO3Q3fi232hbn01123!w>'S3g!#Y>&WGS3h!#V43!x=,!vd&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vF5!v|,Q1_Q3aOB!tL%X`S3!{&4Q3aO4Q!#un+1Z@S3j!zc622!ub$[WS3k!#X~&\oS3l!uC:6rd_eofQ3a!t^$!uy$Q1R!#Xa'!xv'5!wV$!vw05!$9q%!t2$^OS3m!yU-+023!tN$!u$$!x1+!wU$nO1S3og01S;S3p!s[,O2Q!s5'!#wn%3q!sj,1Q!#x3&!sR&2M!sC,Cg01_dS3r!st1r!st1s!sW&!#y-$1a<S3t!sH1up+029O2Q!s?'!sp%O2!#Q0%2<Q3cg00_dS3v!sH/S3wO2Q1N!sH%Q!sC'!s~'xO2S3yp+028!#~9$1bWS3z!wV'!yi$Q3xQ3wQ!|tP,2g0O2O6S3{Q3bO6!#]V8O2!#6ZQmp+01oO2S3!#g]D23!#6Ze23!t@%5S3}p+021O4Q3!#gcV2<Q3}Q3|!sk%!#6Z55!#6Z%!#p{$!#5|`9!|+'6!t$%!#5wR4O2O6!#5qI7!#5q'6!#5q$!#4^%Q!#4Y~!#4Y,!#9f$Q1_!u5,5O2S3~OB!tT$!#4a5~!#4a,Q!#4\85O4Q!#4W%Q!#4RD~!tW$!#4R;8!#4R>Q!#4M,:!uB$!#3D'3oQ!#45,:O2Q!#3~;:!#3~2Q!#3y,!s`$!#3j-Q!#3V$<!#3V0:!#3V2Q!#3Q,:O2S40!#3Q$!#37$;!sU$!#32540Q3{!z2K3~O6!~}?!z398!z3+7!z3~!z3=!#@x$!z306O2S41!z3<41!z3E6!z3O41!tW$!z3<9!z3K;!uB$!z3:;!z3?;!z3?;!z3:=!z31;!z3?;O2S42!z3/<!z3<2!z3N41!z3=!#:0P2!wL$3O2S4!#p]D27!#:0f!#@R%5S44p!#4X%4!#p]V2@Q44Q43!sk%!#:059!#:0%UO:f0!}=8:!}=+9!}=~!}==!zy$:!}=09O2S45!}==5!}=E9!}=P5!tW$!}=<<!}=K!yd$:!}=:>!}=?>!}=?>!}=:@!}=1>!}=?>O2S46!}=/?!}=<6!}=O5!}=?!y\~!y\1<!x0$!y\0:O2S47!y\=7!y\E:!y\P!~3$<!y\<=!y\K?!uB$!y\:?!y\??!y\??!y\:A!y\1?!y\??O2S48!y\/@!y\<8!y\O7!y\;!#7qQ!~$$7O2S49!#7qD;!#7qf!#<i%5S4:p!#4#%49!#7qVDQ4:Q49!sk%!#7q5=!#7q%!$6r$!|f~!|f/!vs$=!|f0<O2!|c<!sK+=O2S4;!|pE=!|pP!w2$?!|p<@!|pKB!uQ$!|p:B!|p?B!|p?B!|p:D!|p1B!|p?BO2S4<!|p/C!|p<<!|pO;!|p=!x9A>O2S4=!x9E>!x9P=!ww$!x9<A!x9KC!y%%!x99C!x9?C!x9?C!x9:E!x91C!x9?CO2S4>!x9/D!x9<>!x9O=!x99!#6%Q9p!#Hl&?!#6%D?!#6%f!#:w%5S4@p!~Z&4?!#6%VHQ4@Q4!su$=!#6%6A!#6%%!$Bi$!{C?@O2!{@EA!{@O!t%+AO2S4!s0$C!{M<D!{MKFp!~z$!{M9F!{M?F!{M?F!{M:H!{M1F!{M?FO2S4B!{M/G!{M<B!{MOA!{M;!wtAB!wtXBO2S4C!wZ$!wt<E!wtKG!xd%!wt9G!wt?G!wt?G!wt:I!wt1G!wt?GO2S4D!wt/H!wt<D!wtOC!wt7!#4AQ=p!#E:&E!#4ADC!#4Af!#95%5S4!|p$AO4Q4E!#4AVLQ4FQ4E!sk%!#4A5E!#4A%aO:f0!z~@D!z~XEO2S4!z6$G!z~<H!z~KJp!~6$!z~9J!z~?J!z~?J!z~:L!z~1J!z~?JO2S4H!z~/K!z~<H!z~OG!z~9!wJOFO2S4I!w0$!wJ<I!wJKK!x:%!wJ9K!wJ?K!wJ?K!wJ:M!wJ1K!wJ?KO2S4J!wJ/L!wJ<J!wJOI!wJ5!#3HQ!#<^%2S4K!#3HDG!#3Hf!#8:%5S4Lp!}>$4Q4K!#3HVPQ4LQ4!xe$E!#3H6I!#3H%e!#@c$!zTLHO2p!|G$!zQ;L!zQKN!sn%!zQ9N!zQ?N!zQ?N!zQ:P!zQ1N!zQ?NO2S4M!zQ/O!zQ<M!zQN!vd+IO2!z[7!vo8M!voKOp!|\$!vo9O!vo?O!vo?O!vo:Q!vo1O!vo?OO2S4N!vo/P!vo<N!voWJ!vo5!~JREp!#@^&!$MyD2K!~Jg!#7:%5S4Pp!y&$4Q4!$MyV2TQ4PQ4!xm$I!~J7M!~J&i!#>l$!yy5O!yyKRp!|+$!yy9R!yy?R!yy?R!yy:T!yy1R!yy?RO2S4Q!yy/S!yy<Q!yyWM!yy7!v<0!xD$O!v<:S!v<?S!v<?S!v<:U!v<1S!v<?SO2S4R!v</T!v<<R!v<WN!v<3!}5RIp!#>I&!$QRD2O!}5g!#6,%5S4!v@$MO4Q4!$QRV2XQ4TQ4!sz$M!}57Q!}5&m!#<Y$!yF,U!sD$!yF:V!yF?V!yF?V!yF:X!yF1V!yF?VO2S4U!yF/W!yF<U!yFWQ!yF5!u{6W!u{?W!u{?W!u{:Y!u{1W!u{?WO2S4V!u{/X!u{<V!u{WR!u{1!|ARMp!#<H&!$T7D2S!|Ag!}3&5S4X!x2%4Q4!$T7V2\Q4XQ4W!sk%!|A6U!|A%21!#R>&!y,1Y!y,?Z!y,?Z!y,:\!y,1Z!y,?ZO2S4Y!y,/[!y,<Y!y,WU!y,3!u\6[!u\?[!u\:]!u\1[!u\?[O2S4Z!u\/\!u\<Z!u\WV!u\/!{aRQp!#:r&!$V6D2W!{ag!zj$SO5S4\!wi%4Q4!$V6W`Q4\Q4[!sk%!{a6Y!{a&5!#Zy,!xf-]!xf?^!xf:`!xf1^!xf?^O2S4]!xf/_!xf<]!xfWY!xf1!u=6_!u=:a!u=1_!u=?_O2S4^!u=/`!u=<^!u=WZ!u=,!z{RUp!#9R&_!z{E[!z{g!z+$WO5S4`!wH%4Q4_!z{WdQ4`Q4_!sk%!z{6]!z{&9!z{+!xG0a!xG:d!xG1b!xG?bO2S4a!xG/c!xG<a!xGW]!xG/!tv1e!tv1c!tv?cO2S4b!tv/d!tv<b!tvW^!tv'!z=RYp!#8+&c!z=E_!z=g!yF$[O5S4d!w#%4Q4c!z=WhQ4dQ4c!sk%!z=6a!z=&=!z=%!x$-g!x$1e!x$?fO2S4e!x$/g!x$<e!x$Wa!x$,!tP9gO2S4f!tP/h!tP<f!tPWb!tP%!yPR]p!#6W&g!yPEc!yPg!xY$_O5S4h!vW%4Q4g!yPWlQ4hQ4g!sk%!yP6e!yP&A!yP%!wZ6i!wH$!wW+j!wW;!sY-jO2!wcWe!wc%fa!$ZRak!#Z}&!vZ$g!tVTf!$ZR:!tJ%!t&%i!t/$!t&TgO2O6S4i!t,17!#>M&=!s;$!%l]&1OkO2O3S4j!$eX$QGS4kQ2a!tA%!$jL$4lQ4lg00^MS4mQ!$jH/!vP$g01QhS4n!sZ+f0!%f+$1RES4o!s=14S4p!x7/mO2O3i242pnpB0124Q4iO3!t[%RbS4qQ3c!wS/1cO1!sf/lO2S4r!#;>$4qQ3n!wv1!sU%p!sU/O3!zC,4r!z7%!s4$!t53O2S4sQ2<Q4lQ4!zb$O!#YyZbp!#:C$S4t!~=Eh!~=g!zW$dO5S4u!z/%4Q4t!~=V31Q4uQ4t!sk%!~=6j!~=&F!$Q/$!{#/k!sF%!{#Si!|'5!z|$!zb$Q4k!wV$lQ!zJ%!yd030O2S4vO3!ya&!tHSj!|I%w!ye,!z:@oO2S4x!z:Lo!z:2x!z:%!yz,w!yz3!ujH1O2!ug\k!ug%y!ug?4v!uXK30!uX2v!uX3y!|R^f!|&%2S4z!|REl!|Rg!#AO$O5S4{!y4%4Q4!%YSV35Q4{Q4z!sk%!|R6n!|R&JO:f0!xbG4O2S4|!xe\n!xe%}!{NI33O2S4~!xtL3!xt2~!xt3}!{L4!ub?5!{F^o!u_$50!{F@|!uPL4!uP2|!uP250!{D\j!zt%2S51!{DD30!{Df3!z8$lO5S52!y&%4Q51!{DW9Q52Q51!sk%!{D532!{D&N!{D%!xZ?7O2S53!x][31O2O6!xZ?53!xZL7!xZ153!xZ2!tjS2!tj$!{]1!}/C8O2S54!u%L8!u%24!u%b3!u%/!{6Rn!zf%2S5!%YMD34!{6g4!t@%5S56!w6%4Q5!%YMV3=Q56Q55!sk%!{666!{6&R!{6%!x3C:!&'Z$!x0H;!x01!sl-!$q1$!x<_6!x<1!t^H<!t^<<!t^d7!t^,!yrQ32!yJ%2S57!yrE8!yrg8!t@%5S5!s0$6O4Q57!yrWAQ58Q57!sk%!yr6:!yr&V!yr+!whB>!wh<?!whd:!wh,p+01ap!#IN$3=!xo$!suT;!#IN3fAO8g01d8S59Q1U!s}$!&1+$1VQ1<Q1gO2S5:O4g01eLS5;Q11Q5:!s+$!sW'>!sp%0O4i251zpB0125f0Q1\g01ehO6!sQ,=!t&&\O4p+01g!uF'?!sn$!uFT=!uF5C!uF$gQS5<!tm'O2g01hgS5=!z'$MQ11!#^}$f0Q!&28,!u-%p+02!#nR-3CO2S5>fUO6!#_Z%5>!s\/g01iE!t8&@Q1\Q1]Q!&EDgp+03!zd%p+035p!#6^&3p!}6'!sI$0OFS5?!zo%5!w/,!tY%HQ1\Q2;g01jeQ5?O1O1O!%>W$l@S5@!#q7%1W!sP/lkS5AQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%wg01mJS5BO1O1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5I!&=d'5J!s1,KO1!s$~!s$~!s$~!s$~!s$~!s$ZS5LO1S5MO2S5NO3S5O!#7B3DO2S5PO3S5Qg01miS5R!#g&$!sP%O1Q11f0!&>T$!s9-!%P5$nNS5S!s<%f1f0O3S5TO1i261y!sX$6!s^'WQ1Wg01nlS5U!tN%O2Q5NQ5Pg01oFS5V!tC'!s%/H!tJ0!s19H!sS&!s~$g01o!#i9%g020OQ1H!tf$2S5WO4O2i271m!s`$7i281!#hg$8Q1\Q1\!sh%Q1\O2Q5MQ2Dg0213Q10!t_,2;Q2;!tW;0!sg&2;f0O1!#>6%2Q5LQ2D!sA'DO2O<OBO<g021XS5X!#Cf7EO2O2S5Y!#Ci_@!#Ci$S5ZO2S5!&Rk$Q2;Q5YO1S5\Q1HQ2;Q4sO1S5]!s?$ZO1S5^O2S5_O2S5`Q5R!ut'M!un$Gg022?S5aQ5YQ5!vO'5!vO$[Q5_Q5V!sW$0!vS/g022aS5b!v[&2;Q1Hg023AS5cQ4sQ5]!sn']O2S5dQ5ZQ5^!s:'^O2OBO<f5O4Q5`Q!vO:F!vO%e!#sp'3GO2S5f!uk,eO1S5g!uk&3yO1S5hQ2;!sQ%1O2S5iO2S5j!uj5Q5aQ5eQ5g!ta'gO2Q5fQ5i!ue8Q!u`1Q5cQ3yQ5h!sd'hO2S5k!tF$!tN,!yP+!t^+!uk$LO4Q5jQ5XQ3CQ!&%N$2;!&e=01S5l!s;0J!s;%mO2S5n!s@0K!s@%oO2S5p!u^93BQ5n!uMJ!tV0Q5l!uW'lO2S5q!t_0Q5m!sD'!tf$rO!&%+0Q5o!sF'!tl$sO<S5tp+01BO4Q5p!ux$A!ux&!u{2I!uL%u!t%&v!s-&w!sq&x!u_:@Q5w!x-L?Q5v!v4TIO1Q5u!uN'uO2S5y!v45!v%0!s;8!v>'!v3$zp+01DO4Q5x!v3$9!{F%!&0v/O1S5{!s;0!xh&|O2S5}!v/8!sg0Q5{!u,'{O2!sm0Q5|!sA'!st$~O<S60!$}>$4Q5}!tc$8!tc3!zR%6!s[&62!tQBJO1Q6!{z'61!tQ7!tF$3p!%uB%62!tF$7!tF3!y2%64!tF&5!tFBIO1Q64!tF'4!tF<6p+01gO4Q65!#4?%!&2O$+03M!}T12S67!&1h268!&1h1!{>0+03MO!|T&69!{3%6:!{3%6;!{3968Q6:!{3K67Q69!{3K+03M!td/!#4T,MO!&r3/!~b'q!{6Op!$,t%6;!vf3!&6<0O2S6<!vf4=!vfBNO!}-&6>!vf&?!vf&@!vf:=Q6?!vfL<Q6>!vfNN!td/!vf-N!vf1!#3<&y!vfScO4Q6@!vf,2<Q3nQ3qO2S6A!&<i26Bg025AS6C!vU+2;Q6AO1S6D!|<&E!s9$C!sV%F!vP:BQ6E!vPLAQ6!#A?&6D!|l9BQ6C!tF'!vE+!tT&O<p,4HfkEO4S6GQ6F!~S$LQ27Q65!s+$2Q27Q5}Q27Q!&?$$!&>k$!&>V$!&=k$!&=:$5xQ5pO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6Pg02;4S6Q!&8`%65Q6OQ66Q6Q!&5W%62Q6NQ63!s8$9Q3IQ5}Q6MQ60!s8$:Q3HQ3:Q6Lg02;]S6R!s:$:Q5Up-0Q3:O2Q1O!s1%Q3:O3eO!sq%;Q3GQ3;Q6KQ6R!s5$;!sZ';!sZ,;Q3;!sZ,<Q3FQ3<Q6J!sZ$<Q3<!sZ'<!sZ,<Q3<!sZ,=Q3EQ3=Q6IQ5SQ3=O1!s=$>Q3DQ3>Q6H!s=$>!s=&AQ3C!vd%Q5zQ5tO6!s$3!&E$%O4S6SQ!v^$<CS6T!y{&UQ1GQ26!xv$S6VQ6T!~O11S6W!sI&!}y%X!sI%!#8#0Y!sl'4O2S6Z!sl0!#;O$6[!sl'lO2S6\!sI0!#:5%]!sI'mO2S6^!t70!sl&_!sI'{O2S6`Q6T!#Dr$6a!s?'hO2S6bQ6Tp+03XO!#a?$6!~B&XO1O2!s~0!tI&c!u7'!|s$dQ6T!{`%!sc'!}6+eQ6TQ2<Q1?p+03RO2S6f!sN0f!t1&!#GB4[O2O2S6g!sU0g!sU-!#JzUW!#Jz%6h!s|0h!s|'4sO1S6i!v;']O2S6j!wB0!#?y$6k!sI'oO2S6l!vB0!sI&m!sI'|O2S6ng02<hS6o!&q&'6p!sG&1W!#Ie%6!s?$!tf'!~7$q!$pg$!'2o%6rg02=YS6sQ!&o|%mO1S6tO2S6uQ28!s^$UO2S6v!wg'tO2!s?'TQ2U!s7$S6wO2!sy'x!s/'y!tG'!sg$zg02>AS6{g02>]S6|!sc%f1O3pB0000i292HapB0129S6}Q6zQ6{!tD'wO2S6~!u2+129S70Q!u,%2VO2S71Q!tr+!$hn$!tr%W!tg+7!s/+3!t&&!tR%2V!tR,!tL&74!tL02WO2S75!tL16Q6o!&t3&8O1S77O2S78!w>'_!w>+77!wI,IQ1_!s7$S79O2S7:!wT07;Q!wO,lO1S7<O2S7=!uP,7<!wD2!sH%>!u[,?!s/'@!u[07<!u[5A!u[07>O2S7B!u[1Cp,5HBf6!$S9'6p,2BfO2S7DQ28!s3$!wc%7EO2S7FQ27Q7DQ7EQ5Qf0!s1%f6Q5Ug02?AS7Gg02?g!y+'O2Q6veS7HO1S7IQ7?f:Q7HO1Q72f=!s0$S7JQ6xp,3HbEp+03DO1Q27!uy%!tY+K!s9&3e!tZ&LQ27!$y\0,2s!%@?6S7MQ27g02@H!$F^%!#{&-!sW56S7N!sW%Am!%Vq$mE!sG04S7O!sG%C@!#4#$,2Σ!sI3PQ!#?Q%@!s;'2g02F8S7QO2S7RO2S7SO2S7TO2S7UO2S7!{J$!zF$X!#VI$GUS7Yg02H5S7Z!'=@$7ZO1g02HaS7[Q11f1O2S7\g02I?S7]Q11!sE$I]S7^g02JAS7_!s;'JlS7`g02KKS7aQ7ag02KkS7bg02LKS7c!tB%M6S7dQ11Q16O2S7eg02MYS7fg02N@S7gQ11Q!s+&eg02NcS7h!sU$[O2O3Q!s3%2DO2S7iO3O4g02OFS7jO7g02OfQ!t^&Q7bO2S7kg02PHf0f2Q5UQ1PQ1QO!#__$Pg02Q:f0f2O2Q1QO3dg02Qf!t+$6f1O3O4S7li2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!|,$=!u,$OQ11f0!#Gr$f0!u=$!#]P$3!|/$=f0Q1WO1i2>7__arith!sq$>i2?!zo$B212?i2@7__sat70!s7$@i2A!s7%68!s7$Ai2B!s7&5!s7$Bi2C2H!}^%Ci2D1H!s1$D!#`O$n20!#|A$1012!#|J%i2E1a!sb$Ei2F!ss&4!s7$F!sy'G!s=&6!s7$Gi2H!s7&7!s7$H!tZ'I!s=&9!s7$I!u&'J!u;&1!s7$Ji2K6cstr1!t4%Ki2L!s6%3!s6$Li2M!s6%2!s6$Mi2N!s6%!sf%Ni2O!s6%!v3%Oi2P5cstr!tD%Pi2Q!s5$!v@%Qi2R!s5$!ty%Ri2S!s5$!uA%Si2T!s5$!v\%Ti2U!s5$!th%Ui2V!s5$!tg%Vi2W!s5$!tf%Wi2X!s5$!te%Xi2Y!s5$!td%Yi2Z4cstr!s4$Zi2[5Hres!sC%[i2\5HfkE!s5%\i2]3Hb!s3%]!s+%i2^3Hf!tG%^!s+/i2_3Hl!sR%_!s+%i2`3LV!s9%`i2a4Hbd!s4%aO4Q5OQ!#|K$5N!s+$!#y|&CQ1\f0O4!y7$5f1Q1Wf0!#~N-BQ1\Q1WO4!#6B'2[O1Q7XQ27Q7KQ7W!$,oQ!s'$@O2S7m!$,oDD!$,ofD!t@%5S7n!uH$O4Q7m!$,oVMQ7nQ7m!sk%!$,o5F!$,o%!&jP$!v;&7Q7LQ7V!vDRB!ut%2S7o!vDEH!vDgH!t@%5S7p!uB$O4Q7o!vDWQQ7pQ7o!sk%!vD6J!vD&!&jS$!v;&7Q7MQ7U!vDRF!ut%2S7q!vDEL!vDgL!t@%5S7r!uB$O4Q7q!vDWUQ7rQ7q!sk%!vD6N!vD&j!vD%!v;%7Q7NQ7T!vDRJ!ut%2S7s!vDEP!vDgP!t@%5S7t!uB$O4Q7s!vDWYQ7tQ7s!sk%!vD6R!vD&n!vD%!v;%7Q7OQ7S!vDRN!ut%2S7u!vDET!vDgT!t@%5S7v!uB$O4Q7u!vDW]Q7vQ7u!sk%!vD6V!vD%32!vD%!v;%7Q7PQ7R!vDRR!ut%2S7w!vDEX!vDgX!t@%5S7x!uB$O4Q7w!vDWaQ7xQ7w!sk%!vD6Z!vD&6!vD%PQ7Rg04Yc!w$$p+03\p+0!&X@$Op+01GO5g02iLS7yQ!#`8$!s/~!s/ACQ1C!s/?27Q1T!#=g%nQ1_g04[LS7z!'NO8p+03mO4S7{O1fAg04\iS7|Q7{O1Q3kg04^?S7}!s\:!$ma&!$hy+!xL%g04_TS7~!s]:!$iC$4`kS80!sI:g04bBS81!sE:f@f?g04cYS82!sh=e2S8!ug;f8g04fIS84!sG;>f7f6g04gaS85!t3=i9S86!sj;5f=!|=:mO4S87g04jTS88!{86addr!sO%5g03aUS89Q1?Q5Ef3O3S8:Q!s6'g00bOS8;!s4$Jf3O!sF$<f2OJO4!x|3H!y#%klO2S8=g04mGS8>f<g04n^S8?!tQ,g0504S8@!x2<f:f;f4f9f1f0O8!t9$g051KS8A!uE?f@f?fA!'Y/$f;f8f7f6f5f4OA!sg%2dS8BQ1U!sj;!#_H5!uR$!t',<O<!sq%4:S8C!sq8!&'gO!vX$8=!t/%:f9O?!t,%5SS8Dg056oS8E!t}RmO7S8F!#WF$4kQ3cQ3c!#WR'Q4n!~N%f0O3!#Zb$4o!s8,S8GQ6wO2O2i2b2ivpB012bS8HQ8!%hH+11Q1_!}V'!'dz5!x4&1!sW$g03g6S8I!sL:!sy$MQ5K!#dz$f3O2O2S8J!t9+f8g058DS8K!yD<!sR,7g059ZS8L!sRF6g05;0S8M!sR=!sO%=g05<GS8N!sO<!$TW&!s$5i2c2p!$3>$cO2i2d2p!#U-$dO2i2e4pad!s6%eO2i2f4pad!#Su$fO2i2g2ao!s4$gO2i2h3rst!s5$hO2i2i4pa!s6&iO2i2j3eof!s5$jO2i2k3how!s5$kO2i2l2t!sq%lO2i2m2ti!s4$mO2i2n2n!sB%nO2i2o2n!sB%oO2i2p4skip!s6$pO2i2q5star!tE%qO2i2r4out!sG%rO2i2s3in!s5%sO2i2t3nx!sT%tO2!#:n~!#:n7!#;$`oQ1_Q!#:{>nO4S8OO1fAQ7|Q8OO1Q3kQ!#:q8n!#:q<Q!#:l8n!#:l$Q!#:g8nO4Q!#:b8n!#:b$Q!#:]8!s^$!uD;f8Q!#:S8n!#:S&Q!#:N8!s|$6!s`;!#:I<!s^$!#:A>nO5Q8:Q!#9j7oQ8=Q8>f<Q!#9S-Q!#9N8n!#9N9Q!#9I?n!#9I?Q!#9DVo!s~,!#9D$Q!#9?io!#9?%n!#9?'Q8DQ!#95SnO7S8P!#95-8HQ8P!#8LNn!#8L'Q!#8G8n!wA&!#85-Q!#808n!#801Q!#8'8!sM26Q!#7~8n!#7~-Q!#7y8n!#7y@pB!#7s$!s-$d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&!$\S&p!s-&q!s-&r!s-&s!s-&t!#N5QWp+03YO2S8!'7DD3]!#N5f]!t@%5S8Rp+03[O4Q8!'7DV3fQ8RQ8Q!sk%!#N55_!#N5%;!%9q$!#9Z~!#9Zl41!#9ZA40O4S8S!#9Z'S!#9Z=40!#9ZR40!#9Z>40!#9Z:40!#9Z>!s^%!uD;!#9Z:!sB$!#9Z=!s|%6!s`;!#9Z;!s^%!#9Z=40!#9Z<41!#9ZM!vl%!#9ZR40!#9Zs41!s~,!#9Zo!v,$!t&%!#9Z^40O7S8T!#9Z2T!#9ZM!w2$!#9Z>!xe$!#9ZH!w~%!#9ZC!sM3!#9Z9!sM&!#9Z?!}-&!#9Z~!#9Zg!#69~!#697!#6BW2!#6BB1O4S8UO1fBQ7|Q8U!#6B>1!#6BS1!#6B?1!#6B;1!#6B?1!#6B;1!#6B=1!#6BA1!#6B;1!#6B?!v`$V!#6E@1!#6E=2!#6EN1!#6EW1f@f?fB!#6En2!s~,!#6Ep2!#6E%1!#6E`1O7S8W!#6E2W!#6EN1!#6EB1!#6EL1!#6EH1!#6EH1!#6EE1!#6E~!#6Ej!#HqQ[!#HI$2S8X!#HqDa!#Hqfa!t@%5S8Yp+03_O4Q8X!#HqVjQ8YQ8X!sk%!#Hq5c!#Hq%?!#Hq~!#Hq>!#9LN4!#9LB3O4S8ZO1fDQ7|Q8Z!#9L>3!#9LS3!#9L?3!#9L;3!#9L?3!#9L;3!#9L=3!#9LA3!#9L;3!#9L?3!#HhB3!#9I=4!#9IN3!#9IW3f@f?fD!#9In4!s~,!#9Ip4!#9I%3!#9I`3O7S8[!#9I2[!#9IN3!#9IB3!#9IL3!#9IH3!#9IH3!#9IE3!#9I~!#9Id!#61~!#61c5!#61B4O4S8\O1fEQ7|Q8\!#61>4!#61S4!#61?4!#61;4O4fA!#61;4!#61;4!#61=4!#61A4!#61;4!#61?4!#61B4!#61=5!#61N4!#61W!vh$fE!#61n5!s~,!#61p5!#61%4!#61`4O7S8]!#612]!#61N4!#61B4!#61L4!#61H4!#61H4!#61E4!#61~!#61b!#HLQ_!#G|$2S8^!#HLDe!#HLfe!t@%5S8!tJ$cO4Q8^!#HLVnQ8_Q8^!sk%!#HL5g!#HL%C!#HL~!#HL5!#98N7!#98B6O4S8`O1fGQ7|Q8`!#98>6!#98S6!#98?6!#98;6O4fC!#98;6!#98;6!#98=6!#98A6!#98;6!#98?6!#98B6!#98=7!#98N6!#98W6fCf?fG!#98n7!s~,!#98p7!#98%6!#98`6O7S8a!#982a!#98N6!#98B6!#98L6!#98H6!#98H6!#98E6!#98~!#98\!#5x~!#5xZ8!#5xB7O4S8bO1fHQ7|Q8b!#5x>7!#5xS7!#5x?7!#5x;7O4fDf@!#5x97!#5x;7!#5x=7!#5xA7!#5x;7!#5x?7!#5xB7!#5x=8!#5xN7!#5xW7fDf@fH!#5xn8!s~,!#5xp8!#5x%7!#5x`7O7S8c!#5x2c!#5xN7!#5xB7!#5xL7!#5xH7!#5xH7!#5xE7!#5x~!#5xZ!#H&Qc!#GZ$2S8d!#H&Di!#H&fi!t@%5S8ep+03gO4Q8d!#H&U42Q8eQ8d!sk%!#H&5k!#H&%G!#H&~!#H&+!#9#N:!#9#B9O4S8fO1fJQ7|Q8f!#9#>9!#9#S9!#9#?9!#9#;9O4fFfB!#9#99!#9#;9!#9#=9!#9#A9!#9#;9!#9#?!v`$g!#9&@9!#9&=:!#9&N9!#9&W9fFfBfJ!#9&n:!s~,!#9&p:!#9&%9!#9&`9O7S8h!#9&2h!#9&N9!#9&B9!#9&L9!#9&H9!#9&H9!#9&E9!#9&~!#9&T!#5j~!#5jQ;!#5jB:O4S8iO1fKQ7|Q8i!#5j>:!#5jS:!#5j?:!#5j;:O4fGfC!#5j9:!#5j;:!#5j=:O4f?!#5j=:!#5j;:!#5j?:!#GkB:!#5g=;!#5gN:!#5gW:fGfCfKf?!#5gl;!s~,!#5gp;!#5g%:!#5g`:O7S8j!#5g2j!#5gN:!#5gB:!#5gL:!#5gH:!#5gH:!#5gE:!#5g~!#5gR!#GcQg!#G;$2S8k!#Gc-87!#GLdm!t%%5S8lp+03kO4Q8k!#GLV6Q8lQ8k!sk%!#GL5o!#GL%K!#GL~!#8WO=!#8WB<O4S8mO1fMQ7|Q8m!#8W><!#8WS<!#8W?<!#8W;<O4fIfE!#8W9<!#8W;<!#8W=<O4fA!#8W=<!#8W;<!#8W?<!#8WB<!#8W==!#8WN<!#8WW<fIfEfMfA!#8Wl=!s~,!#8Wp=!#8W%<!#8W`<O7S8n!#8W2n!#8WN<!#8WB<!#8WL<!#8WH<!#8WH<!#8WE<!#8W~!#8WL!#5V~!#5VH>!#5VB=O4S8oO1fNQ7|Q8o!#5V>=!#5VS=!#5V?=!#5V;=O4fJfF!#5V9=!#5V;=!#5V==O4fB!#5V==!#5V;=O4f5f>!#5V9!v`$p!#5Y@=!#5Y=>!#5YN=!#5YW=fJfFfNfBf>!#5Yj>!s~,!#5Yp>!#5Y%=!#5Y`=O7S8q!#5Y2q!#5YN=!#5YB=!#5YL=!#5YH=!#5YH=!#5Y,>!#5Y9=!#5Y~!#5YJ!#G&Qkp+03mO2S8r!#G&/V!#G&c41!t%%5S8sp+03oO4Q8r!#G&V:Q8sQ8r!sk%!#G&443!#G&%O!#G&v!#8IN@!#8IB?O4S8tO1fPQ7|Q8t!#8I>?!#8IS?!#8I??!#8I;?O4fLfH!#8I9?!#8I;?!#8I=?O4fD!#8I=?!#8I;?O4f5f@!#8I9?!#FyB?!#8F=@!#8FN?!#8FW?fLfHfP!#xE$!#8Fh@!s~,!#8Fp@!#8F%?!#8F`?O7S8u!#8F2u!#8FN?!#8FB?!#8FL?!#8FH?!#8FH?!#8F,@!#8F9?!#8F~!#8FD!#5E~!#5E?A!#5EB@O4S8vO1fQQ7|Q8v!#5E>@!#5ES@!#5E?@!#5E;@O4fMfI!#5E9@!#5E;@!#5E=@O4fE!#5E=@!#5E;@O4f5fA!#5E9@!#5EB@!#5E=A!#5E%=!#5EF@!#5EW@fMfIfQfEfAf=!#5EhA!s~,=!#5EoA!#5E%@!#5E`@O7S8w!#5E2w!#5EN@!#5EB@!#5EL@!#5EH@!#5EH@!#5E,A!#5E9@!#5E~!#5EB!#F]Qop+041O2S8x!$/FC!+h}$!#Ftb5!t@%5S8yp!$jn&!,oCV4>Q8yQ8x!sk%!#Ft57!#Ft%S!#Ftm!#8LNC!#8LBBO4S8zO1fSQ7|Q8z!#8L>B!#8LSB!#8L?B!#8L;BO4fOfK!#8L9B!#8L;B!#8L=BO4fG!#8L=B!#8L;BO4f5fC!zO:B!#8LBB!#8L=C!#8L%?!#8LFB!#8LWBfOfKfSfGfCf?!#8LhC!s~,?!#8LoC!#8L%B!#8L`BO7S8{!#8L2{!#8LNB!#8LBB!#8LLB!#8LHB!#8LHB!#8L,C!#8L9B!#8L~!#8L<!#54~!#546D!#54BCO4S8|O1fTQ7|Q8|!#54>C!#54SC!#54?C!#54;CO4fPfL!#549C!#54;C!#54=CO4fH!#54=C!#54;CO4f5fD!#549C!#54BC!#54=D!#54%@!#54FC!#54%<!#54OCfPfLfTfH!#T{%!#54eD!s~,@!#54oD!#54%C!#54`CO7S8}!#542}!#54NC!#54BC!#54LC!#54HC!#54HC!#54,D!#549C!#54~!#54:!#FRP43p+045O2S8~!#f1/g!#F;d9!t%%5S9!#E9$O4Q8~!#F;VBQ90Q8~!sk%!#F;5;!#F;%W!#F;d!#7|NF!#7|BEO4S91O1fVQ7|Q91!#7|>E!#7|SE!#7|?E!#7|;EO4fRfN!#7|9E!#7|;E!#7|=EO4fJ!#7|=E!#7|;EO4f5fF!#7|9!v`$2!#8#@E!#8#=F!#8#%B!#8#FE!#8#%>!#8#OEfRfNfVfJfFfBf>!#8#fF!s~,B!#8#oF!#8#%E!#8#`EO7S93!#8#193!#8#NE!#8#BE!#8#LE!#8#HE!#8#HE!#8#,F!#8#9E!#8#~!#8#4!#4~~!#4~,G!#4~BFO4S94O1fWQ7|Q94!#4~>F!#4~SF!#4~?F!#4~;FO4fSfO!#4~9F!#4~;F!#4~=FO4fK!#4~=F!#4~;FO4f5fG!#4~9F!#E|BF!#4{=G!#4{%C!#4{F!vl$f;f?!#4{OFfSfOfWfK!#T4%!#4{eG!s~,C!#4{oG!#4{%Ff;!#4{^FO7S95!#4{25!#4{NF!#4{BF!#4{LF!#4{HF!#4{HF!#4{,G!#4{9F!#4{~!#4{2!#EtQ7p+049O2S96!#Et/p!#Etd!$b`$O5S9!t3$;O4Q96!#EtVFQ97Q96!sk%!#Et5?!#Et%[!#Et[!#7kNI!#7kBHO4S98O1fYQ7|Q98!#7k>H!#7kSH!#7k?H!#7k;HO4fUfQ!#7k9H!#7k;H!#7k=HO4fM!#7k=H!#7k;HO4f5fI!#7k9H!#7kBH!#7k=I!#7k%E!#7kF!vl$f=fA!#7kOHfUfQfYfMfIfEfA!#7kfI!s~,E!#7koI!#7k%Hf=!#7k^HO7S99!#7k29!#7kNH!#7kBH!#7kLH!#7kHH!#7kHH!#7k,I!#7k9H!#7k~!#7k+!#4j~04J!#4jBIO4S9:O1fZQ7|Q9:!#4j>I!#4jSI!#4j?I!#4j;IO4fVfR!#4j9I!#4j;I!#4j=IO4fN!#4j=I!#4j;IO4f5fJ!#4j9!v`$;!#4m@I!#4m=J!#4m%F!#4mF!vo$f>fBf4f:!#4mKIfVfRfZfN!#SY%!#4meJ!s~,F!#4moJ!#4m%If>f:!#4m\IO7S9<!#4m2<!#4mNI!#4mBI!#4mLI!#4mHI!#4mHI!#4m,J!#4m9I!#4m~!#4m&!#ERQ;p+04=O2S9=!$'tDAO!$'teA!t@%5S9!tO$?O4Q9=!#EiVJQ9>Q9!$B,$!#Ei6C!#Ei%_!#EiR!#7tNL!#7tBKO4S9?O1f\Q7|Q9?!#7t>K!#7tSK!#7t?K!#7t;KO4fXfT!#7t9K!#7t;K!#7t=KO4fP!#7t=K!#7t;KO4f5fL!z4:K!#E`BK!#7q=L!#7q%H!#7qF!vl$f@fDf4f<!#7qKKfXfTf\fPfLfHfD!#7qfL!s~,H!#7qoL!#7q%Kf@f<!#7q\KO7S9@!#7q2@!#7qNK!#7qBK!#7qLK!#7qHK!#7qHK!#7q,L!#7q9K!#7q~!#EXM!#4YNM!#4YBLO4S9AO1f]Q7|Q9A!#4Y>L!#4YSL!#4Y?L!#4Y;LO4fYfU!#4Y9L!#4Y;LO4f9!#4Y9LO4fQ!#4Y=L!#4Y;LO4f5fM!#4Y9L!#4YBL!#4Y=M!#4Y%I!#4YF!vl$fAfEf4f=!#4YKLfYfUf]fQ!#S=%9!#4YdM!s~,I!#4YoM!#4Y%LfAf=!#4Y\LO7S9B!#4Y2B!#4YNL!#4YBL!#4Y49!#4Y9L!#4YHL!#4YHL!#4Y,M!#4Y9L!#4Y~!#EDQ?p+04AO2S9C!#ED-92!#E,dE!t%%5S9!$2P$O4Q9C!#E,VNQ9DQ9C!sk%!#E,5G!#E,%c!#E,I!#7INO!#7IBNO4S9EO1f_Q7|Q9E!#7I>N!#7ISN!#7I?N!#7I;NO4f[fW!#7I9N!#7I;NO4f;!#7I9NO4fS!#7I=N!#7I;NO4f5fO!#7I9N!#7IBN!#7I=O!#7I%K!#7IF!vl$fCfGf4f?!#7IKNf[fWf_fSfOfKfGf;!#7IdO!s~,K!#7IoO!#7I%NfCf?!#7I\NO7S9F!#7I2!'%`N!w2$!#7I?N!#7I4;!#7I9N!#7IHN!#7IHN!#7I,O!#7I9N!#7Ix!#4HnP!#4HBOO4S9GO1f`Q7|Q9G!#4H>O!#4HSO!#4H?O!#4H;OO4f\fX!#4H9O!#4H;OO4f<!#4H9OO4fTf8!#4H;O!#4H;OO4f5fP!#4H9O!#4HBO!#4H=P!#4H%L!#4HF!vl$fDfHf4f@!#4HKOf\fXf`fT!#RH%<f8!#4HbP!s~,L!#4HoP!#4H%OfDf@!#4H\OO7S9H!#4H2H!#4HNO!#4HBO!#4H4<!#4H9O!#3y08!#4H9O!#4HHO!#4H,P!#4H9O!#4Hv!#DcQCp+04EO2S9I!#Dc/;!#DcdI!t%%5S9Jp+04GO4Q9I!#DcVRQ9JQ9!su$!/DF64K!#Dc%g!#Dc@!#78NR!#78BQO4S9KO1fbQ7|Q9K!#78>Q!#78SQ!#78?Q!#78;QO4f^fZ!#789Q!#78;QO4f>!#789QO4fVf:!#78;Q!#78;QO4f5fR!#789!v`$L!#7;@Q!#7;=R!#7;%N!#7;F!vo$fFfJf4fB!#7;KQf^fZfbfVfRfNfJf>f:!#7;bR!s~,N!#7;oR!#7;%QfFfB!#7;\QO7S9M!#7;2M!#7;NQ!#7;BQ!#7;4>!#7;9Q!#6l0:!#7;9Q!#7;HQ!#7;,R!#7;9Q!#7;p!#4:eS!#4:BRO4S9NO1fcQ7|Q9N!#4:>R!#4:SR!#4:?R!#4:;RO4f_f[!#4:9R!#4:;RO4f?!#4:9RO4fWf;f7!#4:9R!#4:;RO4f5fS!#4:9R!#DLBR!#47=S!#47%O!#47F!vl$fGfKf4fC!#47KRf_f[fcfW!#Qp%?f;f7!#47`S!s~,O!#47oS!#47%RfGfC!#47\RO7S9O!#472O!#47NR!#47BR!#474?!#479R!#3h0;!#479!sM27!#479R!#47,S!#479R!#47n!#DDQGp+04IO2S9P!$$GDMO!$$GeM!t@%5S9Qp!#tN%9P!#D[VVQ9QQ9P!sk%!#D[5O!#D[%k!#D[7!#7>NU!#7>BTO4S9RO1feQ7|Q9R!#7>>T!#7>ST!#7>?T!#7>;TO4faf]!#7>9T!#7>;TO4fA!#7>9TO4fYf=f9!#7>9T!#7>;TO4f5fU!yq:T!#7>BT!#7>=U!#7>%Q!#7>F!vl$fIfMf4fE!#7>KTfaf]fefYfUfQ!%lO%9!#7>`U!s~,Q!#7>oU!#7>%TfIfE!#7>\TO7S9S!#7>2S!#7>NT!#7>BT!#7>4A!#7>9T!#6o0=!#7>9!sM29!#7>9T!#7>,U!#7>9T!#7>h!#3~\V!#3~BUO4S9TO1ffQ7|Q9T!#3~>U!#3~SU!#3~?U!#3~;UO4fbf^!#3~9U!#3~;UO4fB!#3~9UO4fZf>f:!#3~9U!#3~;UO4f6fV!#3~9!v`$U!#4%@U!#4%=V!#4%%R!#4%F!vo$fJfNf4fF!#4%KUfbf^fffZ!#QT%B!#QT%!#4%]V!s~,R!#4%oV!#4%%UfJfF!#4%\UO7S9V!#4%2V!#4%NU!#4%BU!#4%4B!#4%9U!#3Z0>!#4%9!sM2:!#4%9U!#4%,V!#4%9U!#4%f!#D9QKp+04MO2S9!-8I/9L!#CzdQ!t%%5S9Xp!#f&%9!-82V4ZQ9XQ9W!sk%!#Cz5S!#Cz%o!#Cz-!#6qNX!#6qBWO4S9YO1fhQ7|Q9Y!#6q>W!#6qSW!#6q?W!#6q;WO4fdf`!#6q9W!#6q;WO4fD!#6q9WO4f\f@f<!#6q9W!#6q;WO4f8fX!#6q9W!#CqBW!#6n=X!#6n%T!#6nF!vl$fLfPf4fH!#6nKWfdf`fhf\fXfT!%iG'8!#6n^X!s~,T!#6noX!#6n%WfLfH!#6n\WO7S9Z!#6n2Z!#6nNW!#6nBW!#6n4D!#6n9W!#6G0@!#6n9!sM2<!#6n9W!#6n,X!#6n9W!#6n`!#3mSY!#3mBXO4S9[O1fiQ7|Q9[!#3m>X!#3mSX!#3m?X!#3m;XO4fefa!#3m9X!#3m;XO4fE!#3m9XO4f]fAf=!#3m9X!#3m;XO4f9fY!#3m9X!#3mBX!#3m=Y!#3m%U!#3mF!vl$fMfQf5fI!#3mKXfefafif]!#Pb%E!#Pb&!#3m\Y!s~,U!#3moY!#3m%XfMfI!#3m\XO7S9\!#3m2\!#3mNX!#3mBX!#3m4E!#3m9X!#3F0A!#3m9!sM2=!#3m9X!#3m,Y!#3m9X!#3m^!#CUQOp+04QO2S9!/x//9U!#CUd!|1$QO5S9^p+04SO4Q9!/wpV4^Q9^Q9]!sk%!#CU5W!#CU$43!#CU$!#6]K[!#6]BZO4S9_O1fkQ7|Q9_!#6]>Z!#6]SZ!#6]?Z!#6];ZO4fgfc!#6]9Z!#6];ZO4fG!#6]9ZO4f_!'7v$5!s|<6!s`;;f[!#6]9Z!#6]BZ!#6]=[!#6]%W!#6]F!vl$fOfSf7fK!#6]KZfgfcfkf_f[fW!%f$,7!#6]\[!s~,W!#6]o[!#6]%ZfOfK!#6]\ZO7S9`!#6]2`!#6]NZ!#6]BZ!#6]4G!#6]9Z!#660C!#6]9!sM2?!#6]9Z!#6],[!#6]9Z!#6]X!#3\J\!#3\B[O4S9aO1flQ7|Q9a!#3\>[!#3\S[!#3\?[!#3\;[O4fhfd!#3\9[!#3\;[O4fH!#3\9[O4f`!'5Z$5!s|<6!s`;<f\!#3\9[!#3\B[O5!+T?'f4O3!s3+Q!+TG'4O3O3!#3{5\!#3{%X!#3{F!w3$fPfTf8fL!#3{K[fhfdflf`!#PK%!%do'!#3{\\!s~,X!#3{o\!#3{%[fPfL!#3{\[O7S9b!#3{2b!#3{N[!#3{B[!x8&!+Ry,4O!,~J%!~p%H!#429[!#3c0D!#429!sM2@!#429[!#42,\!#429[!#42V!#CaQ!t7$UO2S9!-YdD4YO!#}KeY!t@%5S9dp!#Tz%9!-YdV4bQ9dQ9c!sk%!#Cx5[!#Cx%7!#Cx<!~2/^!#79B]O4S9eO1fnQ7|Q9e!#79>]!#79S]!#79?]!#79;]O4fjff!#799]!#79;]O4fJ!#799]O4fb!'3l$5!s|<6!s`;>f^!yV:!v`$f!#7<@]!#7<-6!#7<76!#7<9^!#7<%Z!#7<F!w6$fRfVf:fN!#7<K]fjfffnfbf^fZ!%d+,:!#7<\^!s~,Z!#7<o^!#7<%]fRfN!#7<\]O7S9g!#7<2g!#7<N]!#7<B]!#7<46!#7<0J!#7<9]!#6m0F!#7<9!sM2B!#7<9]!#7<,^!#7<9]!#7<P!#3|A_!#3|B^O4S9hO1foQ7|Q9h!#3|>^!#3|S^!#3|?^!#3|;^O4fkfg!#3|9^!#3|;^O4fK!#3|9^O4fc!'1~$5!s|<6!s`;?f_!#3|9^!#D7B^!#3y-7!#3y77O3O3f3!#3y3_!#3y%[!#3yF!w3$fSfWf;fO!#3yK^fkfgfofc!#Q6%!%c&&;!#3y\_!s~,[!#3yo_!#3y%^fSfO!#3y\^O7S9i!#3y2i!#3yN^!#3yB^!#3y47!#3y0K!#3y9^!#3R0G!#3y9!sM2C!#3y9^!#3y,_!#3y9^!#3yN!#D/QWp+04YO2S9j!#`j/f!#Cpd]!t%%5S9kp!#HI%9j!#CpVfQ9kQ9j!sk%!#Cp5!+]9%4;!#Cp3!}b/a!#6iB`O4S9lO1fqQ7|Q9l!#6i>`!#6iS`!#6i?`!#6i;`O4fmfi!#6i9`!#6i;`O4fM!#6i9`O4fe!'08$5!s|<6!s`;Afa!#6i9`!#6iB`!#6i-9!#6i79O3O3f5!#6i3a!#6i%]!#6iF!w3$fUfYf=fQ!#6iK`fmfifqfefaf]!%b$,=!#6i\a!s~,]!#6ioa!#6i%`fUfQ!#6i\`O7S9m!#6i2m!#6iN`!#6iB`!#6i49!#6i0M!#6i9`!#6B0I!#6i9!sM2E!#6i9`!#6i,a!#6i9`!#6iH!#3h8b!#3hBaO4S9nO1frQ7|Q9n!#3h>a!#3hSa!#3h?a!#3h;aO4fnfj!#3h9a!#3h;aO4fN!#3h9aO4ff!'-J$5!s|<6!s`;Bfb!#3h9!v`$o!#3k@a!#3k-:!#3k7:O3O3f6!#3k3b!#3k%^!#3kF!w6$fVfZf>fRf2!#3kIafnfjfrff!#PS%!%`~&>!#3k\b!s~,^!#3kob!#3k%afVfR!#3k\aO7S9p!#3k2p!#3kNa!#3kBa!#3k4:!#3k0N!#3k9a!#3D0J!#3k9!sM2F!#3k9a!#3k,b!#3k9a!#3kF!#CNQ[p+04]O2S9!,S1/9o!#CNda!t%%5S9!{#$_O4Q9!,RrV4jQ9rQ9q!sk%!#CN5!+Wn%4!+Wn%!#6[0d!#6[BcO4S9sO1ftQ7|Q9s!#6[>c!#6[Sc!#6[?c!#6[;cO4fpfl!#6[9c!#6[;cO4fP!#6[9cO4fh!'+\$5!s|<6!s`;Dfd!#6[9c!#CEBc!#6X-<!#6X7<O3O3f8!#6X3d!#6X%`!#6XF!w3$fXf\f@fTf4!#6XIcfpflftfhfdf`!%_e,@!#6X\d!s~,`!#6Xod!#6X%cfXfT!#6X\cO7S9t!#6X2t!#6XNc!#6XBc!#6X4<!#6X0P!#6X9c!#610L!#6X9!sM2H!#6X9c!#6X,d!#6X9c!#6X@!zP0e!#3WBdO4S9uO1fuQ7|Q9u!#3W>d!#3WSd!#3W?d!#3W;dO4fqfm!#3W9d!#3W;dO4fQ!#3W9dO4fi!'&n$5!s|<6!s`;Efe!#3W9d!#3WBd!#3W-=!#3W7=O3O3f9!#3W3e!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WGdfqfmfufi!#Ox%!%^c&A!#3W\e!s~,a!#3Woe!#3W%dfYfU!#3W\dO7S9v!#3W2v!#3WNd!#3WBd!#3W4=!#3W0Q!#3W9d!#300M!#3W9!sM2I!#3W9d!#3W,e!#3W9d!#3W>!#C%Q_p+04aO2S9!,e2D4!+Rbf!z+%aO5S9xp!#7p%9!,e2V4nQ9xQ9w!sk%!#C@5!+Rb%4!+Rb%!}Z'g!#6aBfO4S9yO1fwQ7|Q9y!#6a>f!#6aSf!#6a?f!#6a;fO4fsfo!#6a9f!#6a;fO4fS!#6a9fO4fk!'%'$5!s|<6!s`;Gfg!y>:f!#6aBf!#6a-?!#6a7?O3O3f;!#6a3h!#6a%d!#6aFgO4O3f\f`fDfXf8f4!#6aGgftfpfxfl!#C<%!%PY&D!#6a\h!s~,d!#6aoh!#6a%gf\fX!#6a\gO7S9z!#6a2z!#6aNg!#6aBg!#6a4@!#6a0T!#6a9g!#6:0P!#6a9g!#Ca3M!sM=!sJ%h!#6a9g!#6a@!zN-i!zN&e!zNGh!zN$]fafEfYf9f5!zNHhfufqfyfm!#>3%U!#>3&!zN]i!s~,e!zNpi!zN&hf]fY!zN]hO7S9!'/t29!'/tOh!zNCh!zN5A!zN1U!zN:h!z#1Q!zN:h!#>X3M!sM=!sJ%i!zN:h!zN=!#>/Qcp+04eO2S9!1AsD4!+Hgf!z&%eO5S9}p!~e&9!1AsV52Q9}Q9|!sk%!#>/5!+Hg%4G!#>/0k!}X&g!}XGj!}X$_fcfGf[f;f7!}XHkfxftf|fp!#9&%X!#9&&!}X]l!s~,h!}Xpl!}X&kf`f\!}X]kO7S9~!}X3~!}XOk!}XCk!}X5D!}X1X!}X:k!}11T!}X:k!#9O3M!sM=!sJ%l!}X:k!}X?!yUBlfyfuf}fq!#81%!%;L&I!yU]m!s~,i!yUpm!yU&lfaf]!yU]lO7S:0!yU2:0!yUOl!yUCl!yU5E!yU1Y!yU:l!y-1U!yU:l!#8V3M!sM=!sJ%m!yU:l!yU;!#8,Qgp+04iO2S:!/[uD4m!#8,f!z$$iO5S:2p!}j&:!/[uV56Q:2Q:1!sk%!#8,5!+9H%4!+9H$!|_@nf{fwp+01@fsfo!$8c$!%UJ&!|b\5!tT%f|fxfl!|bo50!|b&ofdf`!|b]oO7S:3!|b3!''ROo!|bCo!|b5H!|b1\!|b:o!|;1X!|b:o!#7`3M!sM=!sJ%p!|b:o!|b=!xoY1!ws$f}fyfm!xop!,dY%50fefa!xo\50O7S:4!xo34!xoN5!,dYB50!xo5I!xo1]!xo95!,dA1Y!xo9!sM3U!xo95!,dh-q!xo95!,dh9!#6QQkp+04mO2S:!/c8D51!#6Qe!y~$4mO5S:6!}&':!/c8V5:Q:6Q:5!sk%!#6Q45!+$o%4!+$o$!{yW3p+052!#6i${fo!{|p!,Km%53fhfd!{|]3O7S:7!{|37!{|O!,KmB53!{|5L!{|1`!{|:!,KU1\!{|:3!#6<3M!sM=!sJ%t!{|:!,K|9!x#n!,Ac%54fife!x#]4O7S:8!x#38!x#O!,AcB54!x#5M!x#1a!x#:!,AK1]!x#:4!#5L3M!sM=!sJ%u!x#:!,Ar7!#4{Qop+051O2S:!1LMD5!'nvf55!t@%5S::!z<&Q:!1LMV5>Q::Q:9!sk%!#4{5!'nv%4!'nv$!{1j!,7\%56fkfg!{1]7O7S:;!{13;!{1O!,$bB57!{15P!{11d!{1:!,$J1`!{1:7!#4Y3M!sM=!sJ%x!{1:!,$q7!v{[8O7S:!&vq2:!&vqN58!v{C8!v{5Q!v{1e!v{:8!vT1a!v{:8!#3U3M!sM=!sJ%y!v{:8!v{5!#3+P!#=l$5O2S:!&v-D59!#3+f!~5$5O5S:>!y6&Q:!&v-V5BQ:>Q:!}j$!'[g65!'[g%4!'[g$!z,W:O!#?32!siT;O!#?eO;!z\C;!z\5T!z\1h!z\:;!z51d!z\:;!#3$3M!sM=!sJ%|!z\:;!z\7!vk_<!vkQ!+]dB5<!vk5U!vk1i!vk:!+]L1e!vk:<!~p4M!sM=!sJ%}!vk:!+]s3!~GR7p!}w$2S:!1TqD5=!~Gg!}P$9O5S:@!x|&Q:!1TqV5FQ:@Q:?!sk%!~G6!'H:%4!'H:$!yu]>!yuQ!+D`B5?!yu5X!yu1l!yu:!+DH1h!yu:?!~14M!sM=!sJ$p+01!+6S95!+Dr3!v%M!+9DB5@!v%5Y!v%1m!v%:!+9+1i!v%:@!}G4M!sM=!v%+B!v%:!+9V1!|yR;p!|Q$2S:A!|yE!'3Jf5A!t@%5S:B!z7':A!|yWJQ:BQ:!su$!'3J65!'3J%4!'3J%!y3H!+-'B5C!y35\!y31p!y3:!'w]1l!y3:C!|]4M!sM=!y3+E!y3:!'x/1!uN=D!uN5]!uN1q!uN:D!u#1m!uN:D!|&4M!sM=!uN+!'iV9!sM%!{YZ?p!{1$2S:C!{YE!2xtf5E!t@%5S:D!yZ':!&uvV5NQ:DQ:C!sk%!{Y6!&uv%4!&uv$!xX9F!xX5`!xX1t!xX:G!x11p!xX:G!{O4M!sM=!xX+!'PF9!sM%!z~/!u/&=!u$/u!u$:!'Qv1q!u$:H!{%4M!sM=!u$+!'DY95!'RH,!zXR!xG$EO2S:!1a^D5!2}3f5I!t@%5S:F!w3&Q:!1a^V5RQ:FQ:!{O$!&_k65!&_k%4!&_k%!z;-c!z;1x!x9:!'8O1t!x9:K!zb4M!sM=!x9+!''F95!'8y,!sz,y!tp:!'+f1u!tp:L!zR4M!sM=!tp+N!tp:!',8'!z%RG!yY%2S:G!z%E!&I9f5M!t@%5S:H!vy&Q:G!z%WVQ:HQ:!u7$!&I965!&I9%4k!#>6+f{!wz:!&y?1x!wz:O!z;4M!sM=!wz+Q!wz:!&lG'!yj0!tG8P!yj4M!sM=!tG+!&]S9!sM%!yATK!xq%2S:I!yAEQ!yAgQ!t@%5S:J!vN&Q:!&m1V5ZQ:JQ:I!sk%!yA6!&2X%4o!yA1!wQ8R!yA4!wQ8S!wQ1!&DU9!sM%!xp2!sv8T!sv1!&8J9!sM&!xGQO!ww%2S:!1g{D5U!xGgU!t@%5S:L!u{&Q:!1g{V5^Q:LQ:!zX$!%sJ65!%sJ%53!xG1!w$8V!w$1!%wm95WO4O3p!/N]%5XQ5UQ1>Q1AO1!/mZ'5XO2O2p+03D!yA$g00a=S:M!t'%!#419XO4S:Ng05=^S:!&]W/!s<$?3S:!-yq/!$Xy7!sl%QQ26O3S:RQ!3gW&!$Z/8!sT%S!sT&TO1S:U!#;++!t~+:QQ1X!3^i$3Q:MQ:R!s?-i!s?&!#4v/!$EbE5!%|H%!0i/%!v;,L!tw<V!sT%!tJ&V!tJ/Q27!ub,!$^::!tA$1!sk$O!/aA%Q1HQ22!sU:YO4S:WO!sw$:WO1S:XO2g03@<S:YQ2U!vs:!s]$Z!/b1%!1c8%:MQ:T!u0'S!$^C8!u[%[!uE+!/9^&:[O2Q28Q:[!/m8%!3cA%kO1S:\O1S:]O2S:!1Gj+!/lk$}!ux;!xK1!~D9!tY$_Q2j!x`%!u/&_g05@HS:`!s<4AdS:a!wb,_g05CAS:bO3S:c!yi-TQ1Og05D]!t=,O2S:dg05F4S:e!yLD!v{$fO3g05GH!sk1g!w70UQ7y!s\%!st$1OQ:dQ!t/FZO4O3S:hg05H_!sA,f0O3S:iO3i2u1!/7|$uO2!t>+g05J6S:j!vj:Q!#gi$11!w8$!wi&f0O2S:kQ28f0!3i/,;O1O1S:lO1O2S:mO2i2v1c!t@$vS:ng05KRS:!12~&2!~6;!0kE&!|g,!{y;S:p!~>-!x0&p!|5%!w|%c!~7-L!w\<q!}G,S:r!sV'K!sV<sQ:PO3S:t!vf+!sY&4!vd<6O!$+I5!s$/!#4f0sQ!#6G&:tQ!#67A!ta$u!#5a%v!#3S+:Z!s:&wO1S:x!t57u!#5u1v!s?-!#5uE:f!#5^6:q!s:%:r!#541:X!#4pLZO4S:y!#4p%yO1O2Q!#4h>Z!yM%!#4e0w!v#,!#4e8!vX$z!#4e4z!#4e%zQ!#4JHY!#4JI!t>${!#4J2{Q!#4E1{Q!#4@-{Q!#4;$|!x/-!uP$:dQ:hQ!#3C1x!#3CY!%s&$:i!0}a%!#3$-Q!~{9Y!~{/:nQ!~7BY!~7L!vD$}!~75}!~7/|Q!~7BZO4!{&,!sP'K!sP;:PO3!~'HY!~'F!#FCQTp+05VO2S:~!#FCD!3D9f5Z!t@%5S;0p!#4O%:!+[<V5cQ;0Q:~!sk%!#FC5\!#FC%8O:f0Q!#DuA[O4S;1Q!#Dp0;1Q!#DkF[!w]&!#DeB!sN'O1O!#5e4!t%9\O4S;2!#6#0!tj&2!#C]-;2!#E%]\!#E%N!t`$3!tJ03!#E%T\!#E%P]O4S;!sX$5Q;4O1S;5!#7:A!sX$6!#7=3!we?!uP$7!#:U$;8!uS'7!#7e9!sT$9!#7e3;9!#7e$;9!#7eI\!#7eI!t>$:!#7e1;:!#7e1;:!#7e-;:!#7e$;;!z/,!uP%!#7>H!vc$<O3!#86124Q;8O1!#8;Y^O4O3S;=!#8>O\!#8>P\!#8>K!vu$>!#8>3;>!#8>,;;Q!#8>A!vG$?!#CO,;!0zO&!#3t8]!#8DN\!#8DG!#3QC!tr$A!#3Q7A!~,0A!#3QG!y-$!#3:3;?!s:%;@!~h2;5!~LM^O4S;B!~L&B!#B]C^!#B]5!tC&6!~+&C!s7,!~+9!v;$D!~+5D!~+&D!~+J]!~+J!t>$E!~+3E!~+3E!~+0E!~+&F!xb,!uP%:dQ;=!}[6C!}[\_!#BpS]!}XQ]!}XL!vI$G!}X5G!}X/F!}XC^!#BpK^!}RO]!}RD!#BnQXp+05ZO2S;HQ!#BnC!3\ff5^!t@%5S;Ip!#3t%;H!#BnVgQ;IQ;H!sk%!#Bn5`!#Bn%<!#Bn12!z?:S;J!#4\7J!#4\/J!#A/]`!#A/N`O4S;K!tJ0K!#A/T`!#A/PaO4S;L!#5a%LO1S;M!#5dA!sX$N!#A/O!uP$O!#6%%P!uS'O!#6%9!sT$Q!#6%4Q!#6%%Q!#6%I`!#6%I!t>$R!#6%2R!#6%2R!#6%/R!#6%%S!#6%,!uP$!#5UH!vc$T!#A/7P!#6R[b!#A/$U!#6UO`!#6UP`!#6UK!vu$V!#6U4V!#6U-S!#6UB!vG$W!#A/-X!sV'K!sV:!#6[L`!#6[E!#@&8T!#@&7W!#@&%X!}c2;M!}GMbO4S;Y!}G&Y!#@&Cb!#@&<N!}#&Z!s7,!}#9!w&$!#iV4;!#iV%;[!}#Ja!}#J!t>$\!}#3\!}#3\!}#0\!}#&]!}#-Z!|&&;U!|V6Z!|V\cO4S;^!#@,Qa!|VQa!|VL!vL$_!|V5_!|V/]!|VCb!#@,Kb!|POa!|PB!#@'Q\p+05^O2S;`!#@'D!3rPf5b!t@%5S;ap!~p&;`!#@'VkQ;aQ;`!sk%!#@'5!3rP%5@!$F+,!#3Z0^!#>iLdO4S;b!#>i/b!#>iTd!#>iPeO4S;c!#4H%cO1S;d!#4KA!sX$e!#>iO!uP$f!#4h%g!uS'f!#4h9!sT$h!#4h4h!#4h%h!#4hId!#4hI!t>$i!#4h2i!#4h2i!#4h/i!#4h%j!#4h,!uP$!#4<He!#M@$!#563g!#56[f!#>f$k!#56Od!#56Pd!#56K!vr$l!#564l!#56-j!#56B!z%$m!#>f-nQ!#5<>e!#5<Nd!#5<C!#<f-m!#>D%n!}>2;d!|zMfO4S;o!|z&o!#>DCf!#>D<e!|Z&p!s7,!|Z9!v`$q!|Z5q!|Z&q!|ZJe!|ZJ!t>$r!|Z3r!|Z3r!|Z0r!|Z&s!|Z-p!{`&;k!|46p!|4\g!#WHSe!|1Qe!|1L!vI$t!|15t!|1/s!|1Cf!#>AKf!|'Oe!|'@!#>?Q`p+05bO2S;!0UqD5!4-Kf5f!t@%5S;vp!~I&;!0UqV5oQ;vQ;u!sk%!#>?5!4-K%5D!#WD1L!z;:S;w!#=w/w!#=wTh!#=wPiO4S;x!#3{%xO1S;y!#3~A!sX$z!#=wOhO4S;{!#4C%|!uS'{!#4C9!sT$}!#4C4}!#4C%}!#4CIh!#4CI!t>$~!#4C2~!#4C2~!#4C/~!#4C$<0!#4C,|!#3oLi!#=w9|!#4i[jO4O3S<1!#4lOh!#4lPh!#4lKhO4S<2!#4l3<2!#4l,<0!#4lBi!#4lKi!#4lNh!#4lA!#=V-y!|YMjO4S<3!|Y%<3!#=VCj!#=V<z!|9%<!tT+z!|9:iO4S<5!|94<5!|9%<5!|9Ji!|9J!t>$6!|92<6!|92<6!|9/<6!|9&7!v~,!uP%:dQ<1!{k5<4!{k\k!#=VSi!{hQi!{hL!vI$8!{h58!{h/7!{hCj!{hLj!{hOi!{h>!#=TQdp+05fO2S<!%==E!4A[f5j!t@%5S<:p!~+&<!%==V63Q<:Q<9!sk%!#=T5!4A[%5!4A[$!#<iDk!#<iPlO4S<;!#36%;!#36C!sU$<!#399<<!#39%=!s7,!#398!sm$>!#394>!#39%>!#39Il!#39I!t>$?!#392?!#392?!#39/?!#39%@!#39,=!~eMm!#<L8<=!#3_[n!#<L$A!#3bOl!#3bPl!#3bK!vr$B!#3b4B!#3b-@!#3bBm!#3bKm!#3bNl!#3b?!#DZCmO4S<C!{4&D!uP'C!{4:!sT$E!{45E!{4&E!{4Jm!{4J!t>$F!{43F!{43F!{40F!{4&G!{4-D!z:&<A!zf6D!zf\o!#;GSm!zcQm!zcL!vI$H!zc5H!zc/G!zcCn!zcLn!zcOm!zc<!#;EQhp+05jO2S<!$jgE!4R\f5n!t@%5S<Jp!|}&<!$jgV67Q<JQ<I!sk%!#;E46!4R\%5L!#Qs10!z7:S<!$$W/<K!}j:!%ic%!}g0!sP860O4S<L!~%&L!~%I60!~%I!t'%M!~%3M!~%3M!~%0M!~%&N!~%,!v4>60!y}&S<O!}zL61!#:\9O!~t[62!#:\$P!~wO!u2%!~wL!w=%!~wG!w?%Q!~w5Q!~w/N!~wB61!~wK!sP$!~wK!wx+!~w7!znD1O4S<R!zn&R!znJ1!znJ!t'$S!zn3S!zn3S!zn0S!zn&T!znI1!zn+U!yt&<P!zH6U!zH\3!#:>R!ta%!zEM1!zEL!vn$!$-&4<!$-&-<T!zEC2!zEL2!zEO1!zE:!#:<Ql!#9l$2S<!3BcD!to$!#:<b62!t@%5S<X!|]'<!+1WV6;Q<XQ<W!sk%!#:<54!#:<%P!#N[$!}OA3O4S<Y!}O&Y!}OJ4!}OJ4O4S<Z!}O3Z!}O3Z!}O0Z!}O&[!}OI4!}O+\!|{M5!#9?9\!}u\6!#9?$]!}xP4!}xQ4!}xL!w?$^!}x5^!}x/[!}xC5!}xL5!}xO4!}x<!z4A5!z4J5O4S<!$w|2<_!z43_!z40_!z4&`!z4I5!z4+a!y:&<]!yf6a!yf\7!#8]S5!ycQ5!ycL!vn$b!yc5b!yc/`!ycC6!ycL6!ycO5!yc8!#8[P60p+062O2S<!'acD!tm$!#8[c6!t@%5S<d!{y'<!'acV6?Q<dQ<c!sk%!#8[58!#8[%T!$6#$!|m>7!|mJ8O4S<e!|m3e!|m3e!|m0e!|m&f!|mI8!|m+!$29L69!#7{9!$29[6:!#7{$h!}>P8!}>Q8!}>L!w?$i!}>5i!}>/f!}>C9!}>L9!}>O8!}>:!yeD9O4S<j!ye3j!ye3j!ye0j!ye&k!yeI9!ye+l!xk&<h!y?6l!y?\;!#7TS9!y<Q9!y<L!vn$m!y<5m!y</k!y<C:!y<L:!y<O9!y<6!#7RQ4p+066O2S<n!#7RD:!#7Rf:!t@%5S<o!{P'<n!#7RVCQ<oQ<n!sk%!#7R5<!#7R%X!#\E0!uQ9;O4S<p!|F3p!|F3p!|F0p!|F$!|CI<!|C+q!{oM=!#7&9q!|i\>!#7&$r!|lP<!|lQ<!|lL<O4S<s!|l5s!|l-!w|?<O4!wI$!}6C=!}6L=!}6O<!}68!xvA=!xv+t!w|&<r!xP6t!xP\?!#6;S=!xMQ=!xML=O4S<u!xM5u!xMJ=!xMJ>!xML>!xMO=!xM4!#6[Q8p+06:O2S<v!#6[D>!#6[f!tE$:O5S<w!z_'<v!#6[VGQ<wQ<v!sk%!#6[5@!#6[%\!$V0-0!zN:!vd$!{$M@!#5L8!t3?@!wq'!|D[B!|DT@!|DQ@!|DL@O4S<x!|D5x!|DJ@!|DJA!|DLA!|DO@!|D6!x-DA!x-cC!x-TA!x-QA!x-LAO4S<y!x-5y!x-JA!x-JB!x-LB!x-OA!x-2!#5JQ<p+06>O2S<!3OaD!tg$!#5JcB!t@%5S<{!z>'<!3OaV6KQ<{Q<z!sk%!#5J5D!#5J%`!$6e0!{89C!{8cE!{8TD!{8QD!{8LDO4S<|!{85|!{8JD!{8JE!{8LE!{8OD!{84!v`;E!v`QE!v`LEO4S<!%M/4<}!v`JE!v`JF!v`LF!v`OE!v`0!~pR@p!~H$2S<!%M;D!te$!~pdF!t@%5S=0!xn'<!%M;V6OQ=0Q<~!sk%!~p6H!~p&d!#Pq$!yj8G!yjQH!yjLHO4S=1!yj4=1!yjJH!yjJI!yjLI!yjOH!yj2!vAMI!vALIO4S=!$U44=2!vAJI!vAJJ!vALJ!vAOI!vA-!}'RDp!|[$2S=!5A5D!tc$!}'dJ!t@%5S=4!xM'=!5A5V6SQ=4Q=3!sk%!}'6L!}'&h!}'$!yKKK!yKLLO4S=5!yK55!yKJL!yKJM!yKLM!yKOL!yK-fv!&<68!sx$!$3,$!#o&$!$P9:6NO4S=6O1S=7O2Q28Q=7Q7!5?{'!sf,2Q!sL%8!2bC$=8!$P1>!s|%9O2S=:!sq0g05LiS=;Q7QO1Q7|!s{&<!s{&<Q7!&aX&g05MFS==!4qf8!t/%>O1Q27Q==!#qY9N!$Re$!u=-=!%V~%=9!u[47!%Wq9!t9%?!tp&!%Q|$!6^X=!6io5O1S=!'N4'==!%CY8!t{,==!y<:!uE4g05NbS=A!u+<B!ud&B!22S%!t,'L!tODM!sHD5!sHD6!sHBg05P:S=C!x%I!&%n7!u]%!%Q=%=D!u]-!|P$g05QRS=E!s`:Q1P!~D$fQ=D!#6C%6!}h'!#4E0!~K%=!0Bb9!t|7!%H,C!u1%FO3S=G!u6&G!%|y,:O1S=HO2S=I!}C3g05RiS=J!t0-!sn%K!zc&KQ!},0!s^-T@S=L!s^4M!tN&MQ!t;'!#Li&=>Q3k!$\4$GQ!s`0!uJ9!&9Z$!~x?OO4S=NO2!#5A&!tt&!t?+9!#Mk&!s6%1pQ11!#8I'g05UWS=O!tI;2!$]P$!xE+!#3B8O!4~&$2S=P!x\'Q2U!x_1Q=!%JC0g05VlS=Q!y`<!t|6!#:G9!tw4=P!xc'!z64!tU3!#;T%1!z'%8!%~-%Q:!/jq&vS=RQ!41]+!#=f%!'dD7!zs$3S=!,XL%28!u4&=SO2Q=HO2!}z$4!{U<O2!s$Q!#@nQIp+06KO2S=T!#@nD!4cof6O!t@%5S=Up!#<0%=T!#@nVXQ=UQ=T!sk%!#@n5!4co%5m!$>o&!#=9APO4O1S=!2yc%=V!#=69!sc9QO4S=WO1S=X!~|&X!}V@!sV$YO2S=Z!t31!#=K-!sv$!3Kg%=[!#=K+Q!#=F;!s}$\!#=FAQ!#=F4!$Aa%=Y!#=FL!t9$]!tk&]Q!#<iEQ!#<iC!th6A!tJ<^!u&&^!#<dFQ!#<dCQ!#<dCQ!#<dC!sH/!#<_8Q!#<_I!uX$_!uX&_!#<_2Q!#<Z8Q!#<Z/_!#<Z_Q!#<ZV!u+$`O3S=a!u1&aQ!#<G4Q!#<B0!sV$b!y_&bQ!{w0!sY,L!sY4c!t1&c!#<=4\!#<=PRO4S=dO3S=e!}k@!sN$fO2S=g!#<F:Y!#<F>Q!#<A8R!#<AK!tO$h!#<D%i!#<D=f!#:m0!#<?8Q!#<?P!tu4=i!#<?=f!#<?6!#;|LQ!#;|$j!#;|2j!#;|CQ!#;|X!#83F!wE$kO1S=l!zm&lQ=gO!#7f;!sQ$m!sQ&m!#7f0=h!#7LAR!#5b4f!{X&f!#7LL!u%$n!tQ&n!#7LFR!#7LCR!#7LI!tJ$o!u&&o!#7LFR!#7LCR!#7LCR!#7LCR!#7LCR!#7LI!uX$p!uX&p!#7LIR!#7L/p!#7L_R!#7L@!#5'$!%Hk%=q!#72D!sV$r!yE&r!{C1!sY,e!sw&e!#6x4h!#6xPS!#L7CSO4S=sO!#L7;f!#6oUS!#6oKS!#L2't!#6l=s!#6lFR!#6lP!tr4=t!#6l=s!#6l`R!#6l$u!#6l2u!#6lCR!#6lT!#KhQMp+06OO2S=!$1sE!5#>f6!s'$OO5S=wp!#;m%=!$1sW\Q=wQ=v!sk%!#Kh5!5#>%61!#Kh1!#9v:TO4O1S=x!}V&x!|G@T!yW%O!#::8!t/9U!t/%y!t/&y!#K9FUO4S=z!#:kAU!#4V40!ss<{!#3e%{!#;,L!s^$|!u,&|!#;,FU!#;,CU!#;,I!tJ$!%K2%=}!#;,FU!#;,CU!#;,CU!#;,CU!#;,CU!#;,I!uX$~!uX&~!#;,IU!#;,/~!#;,_U!#;,@!#9R8UO4S>0O3S>!~k$8Q>1!#;GC!sV%2!y_%>!%<N&={!|X0!sa,L!sa43!t9&3!#;a4z!#;aPVO4S>4O3S>5!~F@!sN$6O2S>7!#;j:{!#;jUV!#;jK!tO$8!#;m$>9!#;m<>6!#;mFU!#;mP!tu4>9!#;m<!tP3!#;mRUO!wV$:!#;m1>:!#;mCU!#;mV!#7]KVO4O1S>;!zu&;!#7]0>8!#7CAV!|l4>6!{,&6!#7%L!xu$!#sh%><!#7%FV!#7%CV!#7%I!tJ$=!u&&=!#7%FV!#7%CV!#7%CV!#7%CV!#7%CV!#7%I!uX$!%HA%>>!#7%IV!#7%->>!#7%_V!#7%@!#4X$?!to&?!#6gD!sV$@!yE&@Q>7O!#6_5>!%W>%>5!#6M3!#3x$!#6MLW!#K0CWO4S>AO!#K0:>6!#6DUW!#6DKW!#K0&>B!#6A=A!#6AFV!#6AP!tr4>B!#6A=A!#6A`V!#6A$C!#6A2C!#6ACV!#6AR!#K-QQp+06SO2S>D!#K-D!5Bcf6W!t@%5S>Ep!#;@%>D!#K-V`Q>EQ>D!sk%!#K-5!5Bc%65!#K-,!#9KCX!#9K$F!}Y&F!#J&FYO4S>G!#9eAY!#3P40!ss<H!~_&H!#:#L!s^$I!u,&I!#:#FY!#:#CY!#:#I!tJ$J!u&&J!#:#FY!#:#CY!#:#CY!#:#CY!#:#CY!#:#I!uX$K!uX&K!#:#IY!#:#/K!#:#_Y!#:#@!#8L8!u+$LO3S>!$&c%>M!#:AD!sV$N!y_&N!#92%>H!#3d&!#:I0!#J&0!sa$O!t9&O!#:[4G!#:[PZO4S>PO3S>Q!#:a?!sN$RO2S>S!#:d:H!#:dUZ!#:dK!tO$T!#:g%U!#:g=R!#:gFY!#:gP!tu4>U!#:g=R!#:g`Y!#:g$V!#:g2V!#:gCY!#:gT!{u$>T!#6WAZ!|$4>!%Jz%>R!#6=L!x1$!3~p%>W!#6=FZ!#6=CZ!#6=I!tJ$X!u&&X!#6=FZ!#6=CZ!#6=CZ!#6=CZ!#6=CZ!#6=I!uX$!$&L%>Y!#6=IZ!#6=/Y!#6=_Z!#6=@!#3l$Z!to&Z!#5{D!sV$!$,z%>[Q>SO!#5s5>!&YM%>Q!#5a4T!#5aP[!#I>C[O4S>\O!#I>;R!#5XU[!#5XK[!#I>']!#5U=\!#5UFZ!#5UP!tr4>]!#5U=\!#5U`!';0$>^!#5U2^!#5UCZ!#5UP!#I<QUp+06WO2S>!5\|D6!5\|f6[!t@%5S>`p!#:R%>!5\|V6dQ>`Q>_!sk%!#I<5!5\|%6!5\|$!#HR;\!#4Z,!#8v8]!~a50!sN:S>!$1?%>a!#98L!s^$!$1G%>b!#98F]!#98C]!#98I!tJ$!$28%>c!#98F]!#98C]!#98C]!#98C]!#98C]!#98I!uX$d!uX&d!#98I]!#98/d!#98_]!#98@!#7]8!u+$eO3S>!$-C%>f!#9RD!sV$g!y_&g!#HO&a!~w'!#HO>!sa$!&TP%>h!#9l3!|I9]!6J<%!#:'K^O4S>iO3S>j!#:1?!sN$kO2S>l!#:4:a!#:4U^!#:4K!tO$m!#:7%n!#:7=k!#:7F]!#:7P!tu4>n!#:7=k!#:7`]!#:7$o!#:72o!#:7C]!#:7R!#6a=^!|24>k!zK&k!#6GL!w|$p!{f&p!#6GF^!#6GC^!#6GI!tJ$!$2X%>q!#6GF^!#6GC^!#6GC^!#6GC^!#6GC^!#6GI!uX$r!uX&r!#6GI^!#6G/r!#6G_^!#6G@!#3_$s!to&s!#6,D!sV$t!yE&tQ>lO!#5}5>j!sw&j!#HY4m!#5TP_!#HYC_O4S>uO!#HY;k!#5KU_!#5KK_!#HY'v!#5H=u!#5HF^!#5HP!tr4>v!#5H=u!#5H`!'?1$>w!#5H2w!#5HC^!#5HN!#HWQYp+06[O2S>!1I<D6!5w>f6_!t@%5S>yp!#:C%>!1I<V6hQ>yQ>x!sk%!#HW5!5w>%6=!#HW&!#8R8`!~=5!yC8aO4S>!'X>%>z!#8lL!s^${!~M&{!#8lFa!#8lCa!#8lI!tJ$|!u&&|!#8lFa!#8lCa!#8lCa!#8lCa!#8lCa!#8lI!uX$!$7<%>}!#8lIa!#8l/}!#8l_a!#8l@!#798!u+$~O3S?0!u1%?0!#9-D!sV$1!y_%?1!#H5&z!~U'!#H5>!sa$2!t9&2!#H5Ia!#H5RbO4S?3O3S?4!#9e?!sN$5O2S?6!#9h:z!#9hUb!#9hK!tO$7!#9k$?8!#9k<?5!#9kFa!#9kP!tu4?8!#9k<!tP3!#9kRaO4O3S?9!#9k1?9!#9kCa!#9kP!z9-?!$+<%?5!#5{L!wX$:!{B&:!#5{Fb!#5{Cb!#5{I!tJ$;!u&&;!#5{Fb!#5{Cb!#5{Cb!#5{Cb!#5{Cb!#5{I!uX$!4gj%?<!#5{Ib!#5{-?<!#5{_b!#5{@!#3;$!$8#%?=!#5aC!sV%>!yE&>Q?6O!#5Y5?4!sw&4!#5G3!~[%!#50Lc!#GiCcO4S??O!#Gi:?5!#5#Uc!#5#Kc!#Gi&?@!#4|=?!#4|Fb!#4|P!tr4?@!#4|=?!#4|`!'Ek$?A!#4|2A!#4|Cb!#4|L!#GgQ]p+06_O2S?B!#GgD!69Uf6c!t@%5S?Cp!#9u%?B!#GgVlQ?CQ?B!sk%!#Gg5!69U%6A!$W^0!{g9dO4S?!%2Y%?D!#8HLeO4S?E!~%&E!#8HFe!#8HCe!#8HI!tJ$F!u&&F!#8HFe!#8HCe!#8HCe!#8HCe!#8HCe!#8HI!uX$!%5#%?G!#8HIe!#8H/G!#8H_eO!#GEU!u+$HO3S?I!u1&I!#8bD!sV$J!y_&J!#7S?!t-$K!~M'!#G_=!s{%!&Vh%?L!#G_Ie!#G_RfO4S?MO3S?N!u-@!sN$OO2S?P!#9^:K!#9^Uf!#9^K!tO$Q!#9a%R!#9a=O!#9aFe!#9aP!tu4?R!#9a=O!#9a`e!#9a$!%752?!%75De!#9aN!#5uC!w8$T!{<&T!#5uFf!#5uCf!#5uI!tJ$U!{c&U!#5uFf!#5uCf!#5uCf!#5uCf!#5uCf!#5uI!uX$!%7p%?V!#5uIf!#5u/V!#5u_f!#5u@!~s%W!to&W!#5[D!sV$!%9Q%?XQ?PO!#595?N!sw&N!#G?4Q!#4hPg!#G?CgO4S?YO!#G?;O!#4_Ug!#4_Kg!#G?'Z!#4\=Y!#4\Ff!#4\P!tr4?Z!#4\=Y!#4\`!'ND$?[!#4\2[!#4\Cf!#4\J!#G=Qap+06cO2S?\!#G=Dg!#G=fg!t@%5S?]p!#9S%?\!#G=U70Q?]Q?\!sk%!#G=5i!#G=%E!#G=,!#7f;hO4S?^!}G&^!#7fFi!#7fCi!#7fIiO4S?!%>[%?_!#7fFi!#7fCi!#7fCi!#7fCi!#7fCi!#7fI!uX$`!uX&`!#7fIi!#7f/`!#7f_iO!#F]U!u+$aO3S?b!u1&b!#8$D!sV$c!y_&c!#6q?!t-$d!}m'!#F]>!s{$!%1]%?e!#F]Ii!#F]RjO4S?fO3S?g!u-@!sN$hO2S?i!#8|:d!#8|Uj!#8|K!tO$j!#9#%k!#9#=h!#9#Fi!#9#P!tu4?k!#9#=h!#9#`i!#9#$l!#9#2l!#9#Ci!#9#L!#5;=j!#5;Cj!#5;I!wz$m!{%&m!#5;Fj!#5;Cj!#5;Cj!#5;Cj!#5;Cj!#5;I!uX$n!uX&n!#5;Ij!#5;/n!#5;_j!#5;@!~9%!%CG%?o!#4yD!sV$!$5F%?pQ?iO!#4W5?g!sw&g!#E{4j!#4-Pk!#E{CkO4S?qO!#E{;h!#3}Uk!#3}Kk!#E{'r!#3z=q!#3zFj!#3zP!tr4?r!#3z=q!#3z`!'VH$?s!#3z2s!#3zCj!#3zH!#EyQep+06gO2S?!6mPD!wj$!#Eyck!t@%5S?up!#8o%?!6mPV74Q?uQ?t!sk%!#Ey5m!#Ey%I!$-y&!#7+8l!#7+Cm!#7+ImO4S?v!}h&v!#7+Fm!#7+Cm!#7+Cm!#7+Cm!#7+Cm!#7+I!uX$w!uX&w!#7+Im!#7+/w!#7+_mO!#EAU!u+$xO3S?y!u1&y!#7FD!sV$z!#7F%z!#67?!t-$!%;=F!s{%!$3Q%?|!#EAIm!#EARnO4S?}O3S?~!u-@nO4S@0O2S@1!#8B:!%;TVn!#8BK!tO$2!#8E$@3!#8E<@0!#8EFm!#8EP!tu4@3!#8E<!tP3!#8ERmO4O3S@4!#8E1@4!#8ECm!#8EJ!#4o=n!#4oI!wV$!$-7%@5!#4oFn!#4oCn!#4oCn!#4oCn!#4oCn!#4oI!uX$6!uX&6!#4oIn!#4o-@6!#4o_n!#4o@!}m$@!&4e%@7!#4UD!sV$!&4o%@8Q@1O!#Du6!%KV%?~!#3y3!}5%!#3bLo!#DuCoO4S@9O!#Du:@0!#3YUo!#3YKo!#Du&@:!#3V=9!#3VFn!#3VP!tr4@:!#3V=9!#3V`!'^q$@;!#3V2;!#3VCn!#3VF!#DsQip+06!w;$<!#DsDo!#Dsfo!t@%5S@=p!#8I%@<!#DsV8Q@=Q@<!sk%!#Ds471!#Ds%M!#Ds'!#6`670!#6`H71O4S@!%Eq%@>!#6`E71!#6`B!sH15!sHD6!sHC!#6`7!sH,!#6`@!uX%!%FZ%@?!#6`H71!#6`/?!#6`^!tw7!#DQC!u+%@O3S@A!u1&A!#6zC!sV%B!#6z%B!#5k>!t-%C!|k'!#DQ=!s{%!$2a%@D!#DQH!v^$!#7mN72O4S@EO3S@F!u-@!sN$GO2S@H!#7v:C!#7vT72!#7vJ!tO%I!#7y%J!#7y=G!#7yE71!#7yO!tu5@J!#7y=G!#7y_!zv$3S@K!#7y2K!#7yB!{X%O!#7yC!#4KC!w2$!$1^%@L!#4KF2!#4KC2!#4KC2!#4KC2!#4KC2!#4KI!uX$!%@d%@M!#4KI2!#4K/M!#4K_2!#4K@!}I%!$$$%@N!#41D!sV$O!#41%OQ@HO!#3g5@!$=4%@F!#D,4I!#3>P3!#D,B73O4S@PO!#D,;G!#35U3!#35K3!#D,'Q!#32=P!#32F2!#32P!tr4@Q!#32=P!#32`!'hB$@R!#322R!#32C2!#32D!#D'Qm!#C[$2S@!8'ED7!95]f73!t@%5S@Tp!#7{%@!8'EV7<Q@TQ@!sz$!95]67!95]%6Q!$I20!#6<84O4S@!$87%@!$87F75!#6<C5!#6<C5!#6<C5!#6<C5!#6<I5O4S@!$87%@!$87I75!#6</!$87_!tw7!#CaD!u+$WO3S@!%GS%@X!#6VD!sV$Y!#6V%Y!#5G?!t-$ZO!#<S-!#Ca9!s{$!+l2%@[!#CaI5!#CaR6O4S@\O3S@]!u-@!sN$^O2S@_!#7R:Z!#7RU6!#7RK!tO$`!#7U%a!#7U=^!#7UF5!#7UP!tu4@a!#7U=^!#7U`5!#7U$b!#7U2b!#7UC5!#7UF!#3i=6!#3iC6!#3iC6!#3iC6!#3iC6!#3iI!y&$!%?y%@c!#3iI6!#3i/c!#3i_6!#C#A!|g$!%?8%@d!#3OD!sV$e!#3O%eQ@_O!#C#6]!sw&]!#C#4`!~\Q7!#C#C7O4S@fO!#C#;^!~SV7!~SL7!#C#'g!~P>!&MiF!xe%!~PM!tr4@g!~P>!&Mi`!y]$3S@h!~P3h!~PD6!~PC!#B}P71p+073O2S@i!#B}D!9>Rf77!t@%5S@jp!#7?%@i!#B}V@Q@jQ@i!sk%!#B}5!9>R%6U!#`&'!#5Z78!#5ZC9!#5ZC9!#5ZC9!#5ZC9!#5ZI9O4S@!%A8%@k!#5ZI9!#5Z/k!#5Z_9!#BEV!u+$lO3S@!$9>%@m!#5tD!sV$!&S8%@n!#4e?!t-$o!{i'!#BE>!s{$!&P7%@p!#BEI9!#BER:O4S@qO3S@r!u-@!sN$sO2S@t!#6p:o!#6pU:!#6pK!tO$u!#6s%!%=s=@!&MpF!y~%!#6sL!tu4@!%=s=@!&Mp`!zv$3S@!%=s2@!%=sC!{X%O!#6s?!#3E=:!#3EC:!#3EC:!#3EC:!#3EI!x^$x!{e&x!#3EI:!#3E/x!#3E_:!#AyA!|C$!$0X%@!$0XD!sV%!$0X%@zQ@tO!#Ay6!%Kc%@r!#Ay4u!~8Q;!#AyC;O4S@{O!#Ay;s!~/V;!~/L;!#Ay'|!~+>{!~+G:!~+Q!tr4@|!~+>{!~+a!'|$$@}!~+3}!~+D:!~+A!#AwQ5p+077O2S@!'IAD7!9HXf7;!t@%5SA!#@u$O4Q@!'IAV7DQA0Q@~!sk%!#Aw5!9HX%6Y!#Aw'!#567<!#56C=!#56C=!#56C=!#56I=O4SA!&Pt%A1!#56I=!#56-A1!#56_=!#AUV!u+$2O3SA!&Ql%A3!#5PC!sV%4!#5P$A!%CU?!t-%5!{G'!#AU=!s{%!$4q%A6!#AUI=!#AUR>O4SA7O3SA!'AL?!sN%9O2SA:!#6L9A!%7\U7>!#6LK!tO$;!#6O$A<!#6O<A!$2RF!y~%!#6OL!tu4A<!#6O<A!$2R`!zv$3SA=!#6O1A=!#6OC=!#6OB!~y>>!~yD>!~yD>!~yJ!x:$!$0+%A!&NwI7>!~y0!&Nw_!tw7!~y/!{w%!$/C%A!&NwD!sV%!&Nw%A@QA!'@Q6QA8!sw&8!~'4!{?%!}lM?!#A1C?O4SA!&Nw<A9!}cV?!}cL?!#A1&A!&Nw=A!&NwF!xe%!}`M!tr4A!&Nw=A!&Nw`!y]$3SA!&Nw2A!&NwC!z?%O!}^<!#A/O9p+07;O2SA!&NcD7!9S^f7?!t@%5SAEp!#6K%A!&NcV7HQAEQAD!sk%!#A/5!9S^%6]!#A/'!#4j7@!#4jCA!#4jCA!#4jIAO4SA!$'/%AF!#4jIA!#4j/F!#4j_A!#@eV!u+$GO3SAH!u1&H!#5+D!sV$!&PC%AI!#3u?!t-$J!z}'!#@e>!s{$!&MB%AK!#@eIA!#@eRBO4SALO3SAM!u-@!sN$NO2SAO!#6$:J!#6$UB!#6$K!tO$P!#6'%!$/2=AN!#6'FA!#6'P!tu4A!$/2=AN!#6'`A!#6'$!$/22A!$/2DA!#6'@!~U>B!~UDB!~UJ!wn$S!zu&S!~UJB!~U0S!~U`B!#@AA!{S$T!to&T!~;E!sV$U!~;&UQAOO!#@A6!$<2%A!'YU4!zs%!}HMC!#@ACCO4SAVO!#@A;N!}?VC!}?LC!#@A'W!}<>V!}<GB!}<Q!tr4AW!}<>V!}<aB!}<%X!}<3X!}<DB!}<=!#@?Q=p+07?O2SA!:^7D7!9_\f7C!t@%5SAZp!#5}%A!:^7V7LQAZQAY!sk%!#@?5!9_\%6a!#@?'!#4F7D!#4FCE!#4FIEO4SA!$3r%A[!#4FIE!#4F/[!#4F_E!#?uV!u+$\O3SA!$&0%A]!#4`D!sV$!%>\%A^!#3Q?!t-$_!z['!#?u>!s{$!%;[%A`!#?uIE!#?uRFO4SAaO3SAb!u-@!sN$cO2SAd!#5\:_!#5\UF!#5\K!tO$e!#5_%f!#5_=c!#5_FE!#5_P!tu4Af!#5_=c!#5_`E!#5_$g!#5_2g!#5_CE!#5_>!~1>F!~1J!wJ$!&Hu%Ah!~1JF!~10h!~1`F!#?QA!{/$i!to&i!}oE!sV$j!}o&jQAd!}M7A!%Ce%Ab!#?Q4e!||QG!#?QCGO4SAkO!#?Q;c!|sVG!|sLG!#?Q'l!|p>!&K<F!xe%!|pM!tr4Al!|p>!&K<`!y]$3SAm!|p3m!|pDF!|p;!#?OQAp+07CO2SA!+g#D7!9kcf7G!t@%5SAop!#5W%A!+g#V7PQAoQAn!sk%!#?O5!9kc%6e!#?O&!#3z8H!#3zIIO4SA!$0Z%A!'YkI7I!#3z/!'Yk_7I!#?,V!u+$qO3SA!$#<%Ar!#4<D!sV$s!#4<%s!#3,?!t-$t!z9'!#?,>!s{$u!tS&u!#?,II!#?,RJO4SAvO3SAw!u-@!sN$xO2SAy!#58:t!#58UJ!#58K!tO$z!#5;%{!#5;=x!#5;FI!#5;P!tu4A{!#5;=x!#5;`I!#5;$|!#5;2|!#5;CI!#5;<!}eD!v~$!&Bg%A!&BgI7J!}e0!&Bg_!w&$!#>a>!zc$!%,d%A~!}KEvO3SB0!}K%B0QAy!}%7A!%?8%Aw!#>a4!'OoP7K!#>aCKO4SB!wf$!|O9x!|OVK!|OLK!#>a&B2!|L=!tm$!|LDJ!|LQ!tr4B2!|L=!tP3!|LSJ!|L$B3!|L2B3!|LDJ!|L9!#>_QEp+07GO2SB4!#>_D!9wxf7K!t@%5SB5p!#51%B4!#>_VTQB5QB4!sk%!#>_5!9wx%6i!&3V1!#3V7LO4SB!$,B%B!%;5I7M!#3V-!s~9MO4!#3m_M!#>TVMO4SB7O3SB!#|_%B8!#4/C!sV%9!#4/%9!~x@!t-$:O!#>TD!s{%!&Fk%B;!#>TIM!#>TRNO4SB<O3SB=!u-@!sN$>O2SB?!#5'9B:!#5'UN!#5'K!tO$@!#5-%A!#5-=>!#5-FM!#5-P!tu4BA!#5-=>!#5-`M!#5-$B!#5-2B!#5-CM!#5-:!}BAN!}BEN!}Bb!+I_A!z@%C!{S&C!}$E!sV$D!}$&DQB?!|^7B!&Kn%B=!|L4!y`%!|5M!+HnC7OO4SBEO!#>1:B>!|+V!+HiK7!+Hi'BF!|%>E!|%G!+HdP!tr5BF!|%>E!|%a!+HI$BG!|%3G!|%D!+HI7!#>/QIp+07KO2SB!-vCD7!+H%f7O!t@%5SB!tJ$MO4QB!-vCV7XQBIQBH!sk%!#>/5!+H%%6!+H%$!#33>P!#33DP!#33a!+@8V7QO4SBJO3SB!$+N%BK!#3MD!sV$L!#3M%L!~>@!t-$MO!#=OE!s{$!%6]%BN!#=OIQ!#=ORRO4SBOO3SBP!u-@!sN$QO2SBR!#4I:M!#4IU!+@qK!tO%S!#4L%T!#4L=Q!#4LF!+@qP!tu5BT!#4L=Q!#4L`!+@q$BU!#4L2U!#4LC!+@q7!|2@!+8vA!y0%!%0U%BV!{pE!sV$!'Ps%BWQBR!{N7BP!sw&P!#<?4S!z}Q!+8vC7SO4SB!/eQ$!zt8Q!ztV!+8vK7!+8v'BY!zq>X!zqG!+8vP!tr5BY!zq>X!zqa!+8v$BZ!zq3Z!zqD!+8v5!#<=QMp+07OO2SB!:03D7!+8Vf7!s'$OO5SB\!}+&QB!:03V7\QB\QB[!sk%!#<=5!+8V%71!#k#&!uK9T!#;/VUO4SB]O3SB!+X~%B^!~=E!sV$!8WY%B_!}-@!t-$!,mu,!#;/<!s{$!'KU%Ba!#;/IU!#;/RVO4SBbO3SB!&<:?!sN%dO2SBe!#39:`!#39U!+0EK!tO%f!#3<%!%-7=Bd!#3<F!+0EP!tu5B!%-7=!tP3!#3<R!+0E$B!%-72B!%-7D!+0E5!{f=!xd%!#~j%B!#~jD!sV%!#~j%BjQBe!{&7B!%8H%B!+\U4!x+%!zYM!+$QC7WO4SB!#~j<B!&A\U7!+$QK7!+$Q'B!#~j=B!#~jG!+$QP!tr5B!#~j=B!#~ja!+$Q$B!#~j2B!#~jD!+$Q3!#:aQQp+07SO2SB!#~bE!+$1f7W!t@%5SBo!|^&QB!#~bW`QBoQBn!sk%!#:a5!+$1%75!#g%1!#:?DX!wU%!#~O%Bp!}nD!sm9YO4SBqO3SB!+We%B!%/j@!sV$sO!#:VE!s{$!8oM%Bt!#:VIY!#:VRZO4SBuO3SBv!u-@!sN$wO2SBx!#3+:!$~iV!'xqK!tO%y!#3/%z!#3/=w!#3/F!'xqP!tu5Bz!#3/=w!#3/`!'xq$B{!#3/2{!#3/C!'xq3!{4=!xb%!+Qq%B|QBx!zP7B!&<q%Bv!#9|4y!z#Q!'q7C7[O4SB}O!#9|;w!yvV!'q7K7!'q7'B~!ys>}!ysG!'q7P!tr5B~!ys>}!ysa!'q7$C0!ys2C0!ysD!'q71!#9zQUp+07WO2SC!1G+D7!'pof7[!t@%5SC2!|&&QC!1G+V7dQC2QC1!sk%!#9z5!'po%79!%dI1!#93D\!wS%3!}<%C!|,A!/k]$!#9,B!t79!'cd$C!'9w%C4!#9DI!'iOR7!'VR$C!+V8?7^O4SC6!~F<!s[9!/ab'!~]P!'i`K!tc%!'HQ%C!'HQ=C!+VLF7!'i`P!tu5C!'HQ=C!+VL`!xz'!'HQ2C!'HQC7!'i`1!zF3C!&@}%C!+ML4C!'@nP7!'aYC7_O4SC:!y[<C!+MLU7!'aYK7!'aY'C;!yA>:!yAG!'aYP!tr5C;!yA>:!yAa!~,&<!yA3<!yAD!'aY/!#8yQYp+07[O2SC!1/QD7!'a9f7_!t@%5SC>!{N&QC!1/QV7hQC>QC=!sk%!#8y5!'a9%7=!#8y&!#7kN`!wT%!%0B%C?!#7kI`!#7kRa!}3DaO4SC@!}3=@!}3V!'X|K7b!}3+!$0/=!u/9bO4SCB!}MG!'Y;P!u45C!$0I=!tP3!}MS!'Y;$C!%/z2C!%/zD!'Y;/!wz1B!wzV!'OwK7!'Ow'CD!wzScO4SC!$+BG!'P9P!u45CD!wz>!$+Ba!'P9$CF!wz3F!wzD!'P9,!#6GQ]p+07_O2SCG!#6GD!'Oqf7c!t@%5SCH!|S'C!0jFV7lQCHQCG!sk%!#6G5!'Oq%7!'Oq%!#Dj@d!#DjWe!{CL!'H-%2!{@S!/S'%!{=C!'EmP7!'GdK7f!u-'!{\<8!t0>!{s^!'FK$CI!{s3I!{sD!'FK,!vO=!';`P7!'=TK7g!vOZg!vOc!'<>$CJ!vO3J!vOD!'<>'!#3BQap!~r$2SC!0j~D7!';vf7g!t@%5SCL!xX&QC!0j~V80QCLQCK!sk%!#3B5!';v%7!';v$!yY9h!yYQi!yYLi!yYZi!yYc!'0p$CM!yY3M!yYD!'0p'!tEW!&};$CN!tE3N!tED!&};%!zvRe!zN%2SC!;POD7!&|sf7k!t@%5SCP!xO'CO!zvW4QCPQCO!sk%!zv6!&|s%7!&|s$!wOS!2$]$!wL1!saJ!8{+%!wvB!&pl%!t/Wn!t/H!&l^%!x}Pi!xU%2SC!8ihD7!&d}f7o!t@%5SCR!v4&QCQ!x}W8QCRQCQ!sk%!x}58!&d}%7!=KT%!w9Q80!w9G81O4O1g05XD!sD72p+02\!=al%1!=\86+082O4Q1H!+x>;8!&Tu$!$H17!sB$2O3p+04IQ7RfO!$3k;84O4O1p+03!27?@85p!4r8&?p!4T|&;p!5t{&3!6[O&!7ct$_p!8NP&W!6Y5$A!#MJ/!#7P786O!-C@/!sG%!wX$2!$WG$!=e6'Q!=e1&!#EX888O4O2Q!=e&'0O2SCS!-+Z&p+04F!uO&f0O1O3SCTO2i2w1!9&_$!9iB'!#A_;86O4SCU!tuM!#;C7!tu&!th1B!th0O2!t`5CU!vd&!#;n78!&:{%!0`e,!,og:88O4SCVO!/W8&!t1&!tY+JQ1H!ta$Q22QCVO1!#<6+!t\,!tY?!vD$W!t\$SCX!sT+p+04=!&Qw88!1k^0p+03!1hZ9!sP6!1h]98!1l3,p+03!1h]9!sM%SCY!#GK$!uX,24QCXO1!t90Y!%%I8!t9&CY!sf/!uj+8!}c:!8#7'!|-,!$&dC!s['!x#$g05YdSCZp-0g05[=SC[!sfD7O4SC\!z8/6!x]&Ff!:zA$6{i2x3offi2y5bytesn0112200021012x2012y12x!ua+g05\SSC]!t~:!v'01!t<&A!#rM0C\O3!tL$!w1+U!#_`0!sG$!-772CWg05]lSC^!vg30!|1;26O3SC_O1Q!vV$Q!vQF!|=$`O3SCaQ:M!uD07!uD&G!vZ&27Q:kQ1Gf0!#S9G8!-un$!#\M,!t$-26!{N-f!'$H$SCb!yAM9!yA+SC!1&}&6{!x;AC_!tA&CZQCag05_ESCdQ2!-;z/!tI/C`!zM'!#ca'!s-'!s$/!#?lP81p+083O2SCe!#?lC8!&Dgf87!t@%5SCfp+085O4QCe!#?lV@QCfQCe!sk%!#?l5!&Dg%7U!#Z#E88!#;ak:!#9j5H!#;T1g!#9m6!#;O89O4SCh!#;Ob;!tc6E!#;ODh!vR&!#9t8:O4SCi!#9t%j!#;UE;O4SCk!#;U;M!~B&EQ22QCk!#;UT!vJ$l!t_&m!~D0@!#;U9:!#;'3!1uS9!sP6!1uV98:!#;U0!1uV9!sM%SCn!#;U6m!#;U1\!#;U9!t9%Cn!#;U7;!#;U99!#;U,Cc!#7GN!x`$o!y[/9!wz&I!#:r'!#:bBQ!#:]89!#:]14!t#&D!#:]1o!#:]2X!#:]1o!#:]6lQ!#:XI:!#:X'p!v7O!{@$qO3SCr!#:X2:!u?&J!v@%SCsQ!#:[R<!#:[;:!#:['!#:NN<O4SCt!#:Q'u!#:QJpQ!#:Q+rQ!#:L@q!#:LI!#5N:!z%$v!#5Nb<!#5N+CT!#597!18l&!#3X8;!#IbL!vs$w!#53;N!#D'&Q22QCw!#538Cj!xL0A!#4c9;!#493!2#K9!sP6!2#N98;!#4c0!2#N9!sM%SCx!#4c6j!#4c1]!#4c9!t9%Cx!#4c7<!#4c9:!#I:@Co!z-'!}l+rQCs!#4>\:!#4>15!#:;'!#4>0q!#4>2Y!#4>1q!#4>6i!#4>J;!#4>'y!#4>8CtO3SCz!#3|2;!t}&K!#GVY=!#3y;;!#3yW=!#GI,{!#3vJyQ!#3v+z!#3v,Cu!#3\>!#G$Q5p+087O2SC!2tRD8!&Ipf8;!t@%5SC}p!#;@%C!2tRV8DQC}QC|!sk%!#G$5!&Ip%7Y!#me<8<O4!#6cb>!#6c,!#FXM!&A|+!#6z8>O4SC~!#CT$D!01sE8?O4SD1!#7$;Q!#@9&Q22QD1!#E5T=O4SD!'Rh$SD!#6T/4D!#7P9>!#6~3!20~9!sP6!21%9!sP&!sM+!21%9!sM%SD4!#7P5D3!#7P1`!#7P9!t9%D4!#7P7?!#7P9=!#E5-{!#A|N>O4SD5!#E5-=!wz&M!#E5b=!#7u18!t#&H!#7u0D5!#7u2\!#7u0!sG$!#7u2D2!#7uJ>!#7u&D6!v7O!{@$7O3SD8!#872>!u?&N!#E5%D9Q!#8:R@!#8:;>!#8:W@O4SD:!#8=&D;!#8=ID6Q!#8='D8!#E5@D7O!#E5DQ!#4%;>!#4%A?!#C}L!uc$<!#3{;R!#It&Q22QD<!#3{8D!|g1E!#3S9?!#3%3!2:P9!sP6!2:S98!2=/03!2:S9!sM%SD=!#3S60!#3S1a!#3S9!t9%D=!#3S7!7\D9!#5m+!#C}8D5O!#C}1D8QD9!#3-\>!#3-1!#R>'!#3-17!#3-2]!#3-17!#C}6~!#3-J!/DI&SD>!#3-8D:O3SD?!~l3?!t}&O!#C}YA!~i<?!~iXA!#C}+D@!~fK!>$&$!~f%?!~f-D;!~L=!#C{Q9p+08;O2SD!2AVD8!&Ldf8?!t@%5SDBp!#:-%D!2AVV8HQDBQDA!sk%!#C{5!&Ld%7]!#C{=@!#5VAAO4SDC!#@x%D!#5\EBO4SDE!#5\;T!zU&LQ22QDE!#5\9D!z/0H!#5\9B!#52240!#5\9B!#B[6L!sP=!sM+!2B|9!sM%SDF!#5\6D!#5\1d!#5\9!t9%DF!#5\7!7K59!|U'!t8%@!#>xN!w_$G!#B1-A!wR&Q!#B1bA!#6%1<!xS+!#6%0G!#6%2`!#6%1G!#B16C!#6%JB!#6%'H!v7OCO4SDIO3SDJ!#6C2B!u?&R!#B1&K!#6FSD!#6F;B!#6FWDO4SDL!#6I'M!#6IJH!#6I,J!#B1AIO!#B1B!u?+!#3=9!z'$N!#3=%O!um0I!~+:C!~+4!/2I9!sP53!2KZ98!2M[03!2KZ9!sM%SDP!~+7O!~+2e!~+:!t9%DP!~+8!7H,9!#4F+!#@b9G!#@b3JQDK!}_]B!}_2!#Mk'!}_2I!}_3a!}_2I!}_7N!}_K!/O^&SDQ!#@b9LO3SDR!}E3C!t}&S!#@bYE!}B<C!}BXE!#@b,S!}?KQ!}?-R!#@b-M!|};!#@`Q=p+08?O2SD!-~uD8!&M,f8C!t@%5SDUp!#8]%D!-~uV8LQDUQDT!sk%!#@`5!&M,%7!=,cC8!=,c-!xT+K!#4%9E!#4%33!#4%9!sP43o!#4%9E!#4%0k!#4%9!7Bf,!#3~/!uR?EO4SDVQ!$if%!t[/h!#4K9F!t[1!2T`9!sM%!#4o7!76x9!v-,24QDS!#<dNFO4SDW!#?u-E!~<&U!#?ubE!#5<1@!t#&P!#5<1W!#5<2d!#5<1W!#5<6V!#5<JF!#5<'X!v7OGO4SDYO3SDZ!#5V2F!u?&V!#?u&[!#5YSH!#5Y;F!#5YWHO4SD\!#5\']!#5\JX!#5\,Z!#?uAYO!#?u@!|AF!z+$^!|A7i!|A:!2]T03!2[y9!sM%!|A8H!|A:F!#>2AW!#>23ZQD[!{t]F!{t2!#Il'!{t2Y!{t3e!{t2Y!{t7^!{tKG!{t+!$=_9D\O3SD`!{Z3G!t}&W!#>2YI!{W<G!{WXI!#>2,a!{TK!$=8,D`!#>2-]!{:9!#>0QAp+08CO2SDb!#>0D!&Kff8G!t@%5SDcp!#6p%Db!#>0VPQDcQDb!sk%!#>05!&Kf%7e!$<i0!~D9H!$~D+!~A/k!~A:I!~A1o!~A:I!~A<K!~A:I!#;\-a!#8KNJO4SDd!#;\-I!{f&Y!#;\bI!~f2D!t#&T!~f2d!~f3h!~f2d!~f6!wV9IO4!~}KJ!~}+e!vNOKO4SDfO3SDg!#3?2!$Rq&Z!#;s&h!#3BSL!#3B;J!#3BWLO4SDi!#3E'j!#3EJe!#3E,g!#;sAf!#;s?!u;0!6|-98J!#:@Ad!#:@3gQDh!zX]J!zX2!#D7'!zX2f!zX3i!zX2f!zXLJ!zXMK!zX+k!#:W9iO3SDl!z>3K!u<&[!#:WYM!z;<K!z;XM!#:W,m!z8Kk!z8-l!#:W-j!yv7!#:UQEp+08GO2SD!%_YD8!&G\f8K!t@%5SDo!#4N&D!%_YV8TQDoQDn!sk%!#:U5!&G\%7i!#Q_+p+04!2rC98L!#9#-m!#5WNNO4SDp!#9#-!$Lj&]!#9#bM!}M2H!t#&X!}M2p!}M3l!}M2p!}MLM!}MMN!}M+q!vNOOO4SDrO3SDs!}g3!$B6&^!#9#&t!}jTP!}j<N!}jXPO4SDu!}m+v!}mKq!}m-s!#9#Ar!#9#=Q!#8S<p!#8S3sQDt!z+]N!z+2!#A-'!z+2r!z+3m!z+2r!z+LN!z+MO!z++w!#8S9uO3SDx!yj3O!u<&_!#8SYQ!yg<O!ygXQO4SDy!x`+!ydIw!yd-x!#8S-v!yJ5!#8QQIp+08KO2SD!0:hD8!&A~f8O!t@%5SD{!#3x&D!0:hV8XQD{QDz!sk%!#8Q5!&A~%7!/c%%4QDv!yQ:y!#7e-P!yH&`!#7ebQ!|_2L!t#&\!%_[E8RO4SD|!|y240!|y2|!|yLQ!|yMR!|y+}O1SD~!#8&LSO4SE0O3SE1!}>3!$6;&b!}>ZT!}><R!}>XT!#Bk'!};K}!};,E1!#7y@E0!#7y;QD}p+02Xp+07d!%Cq+!1QO<!vs%2O1Q25QE!}1%!%RT=!sU%!yM%!;w<$!37m&p+03nO2SE!'hn%1uQ2;QE4O1SE5O2SE6!<3L9KQ1!<,#&1uO2SE7QE4QE5!s:&E5O2O<p+03:O4QE6!<5D98ZO2O2SE8!<8m^8!=Fm$2SE9O2SE!-%1%2;QE8O1SE!;xB$]!s7$9O1SE<O2SE=O2SE>!uS9E8QE;!u?';O2QE:QE=!;yRJ!<8V%dQE9QE<!sm'<!<5^$p!36A%E>!v0;!;p2$E?!<8N'8\O2SE@!uL,?O1SEA!t<$!<8F%8\O1O2SEBO2SEC!uK:?QEA!t\'AO2QE@QEB!<8FQk!t;$!tC,!;~}-!tS%!u['bO4QEC!<8>%5pQ5tp!/+3%!<5Z'5xQ5z!'tg$!<2c,5}Q60p!+Yp%!<1<'62Q63p!+::%!<02'65Q66p!'u2$!</$48b!</$2ED!<'@2EE!<'@@8b!</$&EF!;w<$EG!;s$$EH!w-:EQEG!vuKEDQEF!<'@L8b!td/!wA-bO!</$g86O4QEH!vf3c!</$2EI!vf4J!vfBc!</$&EK!vf&L!vf&M!vf:JQEL!vfLIQEK!vfNc!td/!vf-cO!</$g88O4QEMQ!<+I$6SQ6PQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6aQ!;}O&8m!%c{$2!;}O%8m!vt$!;|i,4!~L$N!sM-QEN!sK%cQ!;}W,!;}G08hO2SEO!s\0O!t%-!#4;/9!xI$PO2SEQ!sX0Q!sX-!#7WUm!#7W&R!s|0R!s|%iQ6jQ6kQ6lQ6mQ6nQ6pQ6rQ6uQ6yQ6}Q!;ym'1iQ2QO1SESO2SET!;wK+E!'Z%%!;wK'!sH%U!#<`&SEV!s/'W!;wK/ES!;wK3EX!;wK/EUO2SEY!se%!;wK%EZ!t_&=HO2SE[!tW,=H!tW+=I!tL,\!s/']!tL0=H!tL5^!tL0=IO2SE_!tL1`Q71Q73Q74Q76Q78Q7;Q7=Q7@Q7AQ7C!tj&:]O2SEa!tj,:]!tj+:^!tj,b!s/'c!tj0:]!tj5d!tj0:^O2SEe!tj1f!;z]'!;z8,g03EhSEg!;z=&Q7IQEbf9!;yf$EhQ7?Q7JQ72f@!s9&iQE\fC!s3&jQEVfF!s3&k!;z;-!~-$7Xp-0p-!~a-!s%/3dQ7Zg02^_SElg02_KSEm!0;W$`^!s-%aG!~o$UO2g02a>SEnQ11Q5!xJ$oO3Q!sV$Q!s<&GO2SEp!s:1FO2SEq!s:1CO2SEr!s4'AQ5B!#66$sO3SEtO3O3O3g02agSEuO2Q7YQ7Z!#Dx$!;yL'bSSEv!sy$!s+4!;yd$2O2SEwf7!s;0!|v$xf3g02c1SEyQ11O1O4O4f7Q!s4+!sZ+!s8&!s6,!sp-4O2SEz!s]0!sW+O4!sy'!tp5!sy3!s6+!s}%7O2SE{!t`X5O2SE|!s]3!t`/O4Q!;|f+TESE}!;{%+`Q7a!s%$bQ7^!s=9c!t:$!;|_$DQ!@,|$SE~Q7f!;|9&6O2SF0O4Q7jO7Q1{Q7aO1Q!t59g02dYSF1!tQUF0g02RESF2!t\'!@#Q'7O1O1SF3!ti$F4!tX&g031\SF5!sz7f9O6SF6!t}D!v4Bg!tg$4!t_-!s%%!?|{&2SF7O3Q7fg03DaSF8!s\$!vT%UO2SF9QE~O3!vYI!whH9O2SF:QF2g02cOSF;!sB-xO2Q!<%%$!t=f!u;%BO2QF2QF:!szJ!xg\d2SF<!zE,!xZ'=!tF'!shA=!ts$7!sS&!uqbF0Q!tY,!@-s-6!zE%>O1SF?O1O2!v33!zJ::O6SF@O8!s$/Q7kQ7lpB212:!s+$;!s+$<pB012=i2z4__x!$t5$zi2{4__x!0m@${i2|4__x!;|{$|i2}4__x5!s4$}i2~4__x!<fE$~i304__x7pB0130i314__!;WH$31i324__!;Wd$32!#9D>1OQ11f!2x|%FAQ2!&%J%f4O2SFBf8O!@6H'Hf5f7!#TU&f8O2SFCO3Q1Gf4Q2>f3!<-U$!#OK$Bf5!#fd%8Q26f!'4#$f9!5N-&!s;$8O2f?!#<['!s+G12=!s+$z!s+${!s+$|!s+$}!s+$~pB113!sP$31!s+$2f0QEg!ta$!#W/99LO4SFDO1SFE!#W$>!sN%!>T#$FFQ25Q!s[%Gp+09HQFEQ1_!=%-%Wf!=Ui$fhp!#rz&Op+08\p,3HA0O@!x{$>!s+$?i33!</<%6pB2133i34!s7&4!s7$4i35!s7&2!s7$!<,y$!sk%!<0@$B!y$$C!s+$!<1X20!<1X+!sR$!<2p$!<1H%!s+$G!sp-A!s+$I!t0-J!tB%i36!tS&3!s7$6!tj'7!s=&!td$37p!u:&8!s=&!s7%8i39!<0y$!sM%!<0p$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+-^!s+4_!s+-`!s+$ai3:2L!vQ$3:i3;3Hhv!s3$;i3<1E!|g$<QD~eQD~g033]SFH!#b`+E!#o&'!0c6'!#cF8!&rb%3SFI!#_X&2!sN;!}Y%JO2f0g035YSFKQFIQFJp+06?O3O4!$dz9SO4fGf0O1!%%}bU!%H25_!%H29!t:cV!t:6`!t:8!#m1QPp+08RO2SFL!#m1D!?clf8V!t@%5SFMp!#ez$QFL!#m1V_QFMQFL!sk%!#m15X!#m1$84O!=[&$!w>WX!w>6b!w>2!s{T!3N$%!%d{&1!#lm0c!t,'1O1O!3grQ8T!wm%2SFN!x=E!3HUf8Z!t@%5SFO!vO&QFN!x=WcQFOQFN!sk%!x=6!3HU%88!$'s'!w7L[!w71!#p~1f!w7'4!w7$5;!t$N!37N$!sV/!tf/f0!tC,6O2SFPO3i3=1opB013=f1!sE+!w}+Qp+080O6!uW2FQ!sp,5O!@P_$mmSFR!sK-!tw&!t[/!s1&!s_&0f!{~%n10113=!#ok&w00i3>1e!tc$>!ta0WO2QFPf!t^%!s=-f!1@T$!s8,Xf7!vY$!s8,Y!t]'!w,'k!|E0!{>R\p+08^O2SF!,?5D8!2sxf8b!t@%5SF!|b$`O4QF!,?5V8kQFTQF!sz$!2sx68!2sx%8@O:i3?5EoutppB113?i3@3o!#F5%@!vg,j!%sJ,YO1O3fPf=!#<F?!-ye&p+08!#[:%!#FG&p+053!#w]%k!#tN<!&BL&!|,%!tU$l!#GW'p+055!<NO$!sg<cO4O1SFUO2O!#IR$rf0!u>-[O1f1!{\&!sv$4Q!@Y`'!sF&!t&=b!tk,!<P4$!s`/\O1QFUO2!t|06f0!tU&5!{z%^p+085!tO/5!s=$!sz'p+08_!si$!57_%8f!5NhA8eO4SFV!~c$7|QFV!5Nh=8e!5NhR8eO4O3!5Nh:8e!5Nh:!t8$!4Yz%4!5Nn9!sd%3!sd=4!5Nq9!sE'kp!6o%&!5Nz9!t0%6!si>Gp+04!5O$9!sd%!5O$=8e!5O$,p+04!5O'7!s?&!%}j$!5O1$!%}E?f!zU$p+050f!{g%p!5MR&dp+04`p+04Tp!7w9&Lp+04!|e$DOA!#Ea9g!%']Ah!%:5LiO4SFW!%'W7f!%_A%53Q22QFWO!%'T5!#73Obp+08dO2SF!;O?D8!=xff8h!t@%5SFY!wQ$O4QF!;O?V91QFYQFX!sk%!#735!=xf%8FO:i3A2F3pB113Ai3B7Hfields!s7$Bi3C2GH!s2$Ci3D4nxt!#7N$D!#3$+!5jMB8dO4SFZO!#3c%7|QF!;N9>8!5jPS8!5jP?8!5jP;!t8$!4|h%4n!#3'9!5jV;!sd&4R!#3'9!sE&jp+04Np!8cb$5!t0<6!si>Fp+04!z6;!5jhB8d!#3'1>!#3':>!#3'&:!#3'De!#6[+p+08!~r$kp!5;A&cp!5c[&Sp!#5y'p!#5E&C!#3-;f!#3-Ag!#3-LhO4SF[O!%7_98c!#31%2Q22QF[!#314p!=yX%88!$4FGgO4SF\!$4F$F\O!$4FB!&J|%g03m4SF]Q1OQ4lQ2l!sR%!t;$^!uL:g03hQSF^O4!sV/p+08a!$932!#IA8!2p8$2O4SF_O3Q4mQ4lQF_g03nJSF!#{XG!sm%6O3g05b0!sXL!ts$fEp+08;O9!tJ-!#|wSh!=sQ$g04:gSFaQ!=te>8o!#Bj'4SFb!t:TiO2O6SFcO3!t/&4lf0!slTj!sl%d!sl+!tu%EP!ti'f1!zd'pB1122SFeO2g04;@SFf!uW@90!uW,Q!t0-!tvXk!=wK%!t9:2!t9,!u#3f0O3i3E5lemmapB013Eg04<1SFg!xT$bQFcO3!1CM$2QFef0!{#3c!{#I!-X4%SFhO4f1O2i3F5HlivepB213FQ!>:e7p!$3D%!t0H!&P&%O4!y]/n!}h%5cN!<v]&AF!yu$!vU$!t5-cO1QFhp+06Jf0O8!#j-'!sI1!#YF%G!#I<0!sb%O2SFiQ2>!=h:,8oO2Q!>|k%:MQ1GQF!0w<$!1?]9:l!1?Y3FjO1SFkO2Q1Gg037LSFl!tb3!$E%+!u%3d!u%;d!vtK!-P8%O2SFm!uS190!uS4mQ!tx&Q!ts0d!ts'!#CQQfp!$2a%F!$`kE!>3ef8l!t@%5SF!y7$jO4QF!$`kV95QFoQFn!sk%!#CQ5!>3e%8J!&Js&!w}0f!w};g!w}Kn!w},p!w}23!w}4p!w}9g!w}'p,5Hheap!=r;%91!xl$!#4TS!>2X$Fq!=r>/p+066O8Q!4tT$3cQ1GQ8G!=qx-bSFrg05dmSFs!t?'!#E?$FqO3O3Q!#9A$3cQFrQ!sI3!trR90!#6H$SFtO3Q3c!#4E$f0!s~d1!ur%uO3SFvO3QFrf!~<$w!#940xO2Q!#9/$!uE&v!tUq2!uU%O3Q!tH1!#Vp&3EQFg!tJ'tO3f0O2QFxf0!#7@2!#I[,1!#8`2j!zaH91!#@a+yO3O1SFzQ1HQFz!&Sa,1Q!sB$!sK${g05fB!xp2uQFyf8O5!z}%!<Xr&QF{O3!yZ&!#Ym%!&ahC9!t3$|Q!&akU!sa%}!#Ze,f0!#z>?3O4SF~O2SG!#[0'!tu&3k!sj+!u%/f0!tfBF~O2Q!st/U!sh&2UQF}O2SG1O2QF|p+06^O6!whI!-2j%SG2fyfNO!#^A'QG2QG1O3!#@o@9!#@o,1OQ1BQ4lO1SG3f1!zvT5!|M$G4!#EU$!#>g,Q1_Q2RO4SG5!tJ/;O2O3SG6!#J5'62Q1OQG3Q7Y!tU&7!tST3!tS%8!#ke$G3Q!sjV4!sj%9!#c2$!sj%G3!v;%p-0f0Q6{QEgi3G1l!#j$$G!xR%!xU$!}f$013>g03BCSG:QG4f0O6QEgg03mNQG6f0O!=-%$!$#I&0O!<]Q$DQ4lQG3!#BG8!~,/f1O3O!&]v-!s8%!#B5-9>O2!xmC@!#EK/!vQ'3dQ4lf3f2O3!vZT;!#Fd%!sp/4f3!spV<!wL%;O3QFR!wL$3!wL+QG3f0f5f0!wE212w13G!wE%!tK&5f4!tKV=!tK%<!#nw%QG3f4Q!#O%K9=!uz$!u,%!x@%!u,%4lf0f7f1!u,E6f5!u,V>O2O6!#i}&4lf6!#RXD9>O4QF^!%59&4lf7!s[F?!s[+!#vH$4lf8!s]F@!t:,5=Q!#TGF9A!sY&Q4l!wO&9!wONBO6O3SG!#oC&!#6PG!+{f,!#8k;!sJ%3SG>!}bF2!}b42!}b3IO2SG?!#68'!#6#0JO2SG@O3pB112Di3H3ElopB113H!#>^&012w!v=&8!v=NAO6!x0$G=Q5=QG3!saNCO6!{>$!vvMD!vvFDO4SGA!#4g$!vvC!ySFEO4SGB!yV$SGC!wM3Q!s9$4QG@!w?:KO2SGD!w?'!w8'013GQ!xgG!toFD!{D&SGE!tl5E!tl%?!#sI'!t1&GBO1Q11!tO2f0!|6%!u#%!>=d&_p+043O6!#=%5!sT%@O3f!$:$$D!#9y$!uW$Hf:f0O!=B&$Di3I2H!$@X$If9!s>,!sV$C!#:[$2!#:e'!s@/f9f!#9W&Ci3J2_!v]%J!t8-G!s2$2f3f2f1f0O4n2002!#5s$0102014112!s7'00!z3&G!zu$9!x#:!'Hy,!wv'8O1f0Q5UQG3QG9O2!ty'!sf88!sf$,4HAlo!#OF$!vO&2SGF!>?&'2Rl!#WW,!=O;%!=Oc0p,5HartEp+05L!#WX$7KQ1GQ3eQ2GO2SGG!#PS$7KQG!@lHQ!#OI$3O2SG!+?CD9!&_0f97!t@%5SGIp+095O4QG!+?CV9@QGIQGH!sk%!#T%49!&_0%8!&_0$!v;$g03kEp+09A!sg$p+09?p+09<p+09;!xd$p+08Sp+08RO8!#S>%3e!A_P$GJQ1GQ2S!=Uw%O2!$te44UO2SGK!$te-GKO1SGLO2SGM!$te>E7QGKQGL!#II%GL!$tZ&aO4QGM!$qP99A!#I0$N!$tZ/G;O2SGOO2SGP!$qY'GNO1SGQ!$t#+GOO1SGRO2SGSO2SGT!tm9GNQGQ!td'QO2QGPQGS!$t#SGOQGR!sm'R!$qJ'62O4QGT!uU;B!uU%U!$t#'9CO2SGV!uL,UO1SGW!$t#-9!=fR$GXO2SGY!uK:UQGW!t\'WO2SGZQGVQGX!$t&U9C!tF,!$l#-!tV%!u^'IO4QGY!$t&17>!$t&67@!$t&7Y!$t&7^!$t&7c!$t&69I!$t&2G[!$pB2G\!$pB@9I!$t&&G]!$pB$G^!$pB$G_!w1:\QG^!vuKG[QG]!$pBL9I!td/!wA-!Ap$1!$t&[]O4QG_!vf3J!$t&2G`!vf4a!vfBJ!$t&&Gb!vf&c!vf&d!vf:aQGc!vfL`QGb!vfNJ!td/!vf-!uC&e!$t,e_O4QGd!$t,H!$ry$1p!#F8&!=qB/G!=qB%!$tR89UO!$tR/9U!u9%g!$tU/jO2SGhO1SGi!t#-h!sQ%j!$t[?9PO2SGk!t`0kO1!$t[9YO2SG!|=$!$v:-QG!$v8-!$t[T9!%,4&Gn!s|0n!s|%!$t[EETQEWQEXQEZQE[QE]QE^Q!$qlCEaQEcQEdQ!$pR8!tX,!x,+h!#>m$SGo!$pg0Q!$p`,QEiQE\QEjQEVQ!$pK09KO1Q7XQ11!$n<&!$n:&Q7\!$jd&!$ak[2Q7e!$aI%SGp!$aL'Gp!$`}BSGqQ11!%7~$!=gB$2SGr!$]k-SGsf0!v$/:3O2O1SGtfX!#ZX%!$[t%pB213!$Yx$!$[d$!$[S~!$[S;p!$[H,p!$[=,p!$[2%!=em%!sH%Kp!$[8~!$[8mpB213:!zU&1p!zR&:!#?;$ueQGu!#CJ5VO2SGv!#CJ/vO1SGwO2SGx!#CJBvQGw!#??&w!#CJ&bO4QGx!t:&!#@\$!#C3+<O2SGyO2SG!-2h%!#@]%!#C'$yO1SG{O2SG|O2SG}!#@^>GZQGzQG|!#B{TyQG!>?:&G{!#@C+3O4QG}!#B{:C!vf%~!#B{+DO2SH0!#B{+~O1SH1!#B{/D!~m$H2O2SH3!uC:~QH!#9}&H1O2QH0QH2!#BxVD!tC,!#:u/!tS&4!u^'JO4QH3!#B{2?!#B{7A!#B{7Z!#B{7_!#B{7d!#B{7J!#B{2H5!#?;2H6!#?;FlO2SH7!#?;$H8!#?;$H9!w19H6QH8!vxKH5QH7!#?;Y!#?%-!#Bl[^O4QH9!vW3K!#Bl2H:!vW4;!vWBK!#Bl&H<!vW&=!vW&!%B,9H;QH!%AtKH:QH<!vWNK!td/!zu-!u1$!#Bie`O4QH>!%7p^9UO1QGgQGiQ!#Ae-!#>5'PO2SH?!#@&-H?!#A$&!#B26QO2SH@!sV0@!#B2;ZO2SHAO2SHB!sX0B!#B2`!?eQ$2SH!>80/HCO1SHD!#B5~!#B5C!#AsZL!#As$GqQGsf0QGtfR!#?b~!#?bxp!#?X~!#?Xz!#?C%!~E+!%7K&QEl!%6A0DO2SHE!s:'r!s/'s!sF'BO2SHFO3SHGO3SHHO3SHIQ!%6M0SHJ!#G<'!%4S/zf2!%3@+SHKf!%3j&3O2SHLO4SHM!#Gkf!%&X$7O2SHN!#Gv&HO!%'Zc2!%4T,6!#7n$P!t,+Q!%2Ge!>2s&QHPO3SHRQHNO3SHSQ!%4A/!tI&T!%+k2!t/AeQF2Q!s[+SHU!%+uF!s+$!?&#${!s+$|SH!>k?1GQ26!x-%WQHW!#:f'f2f4O2f5O2f!+?e$f3f4O2SHX!%&O10!%&U<SHYf0!Adr/!Aez9KO1p+09Ep!+~k&Sp+08[O!>/n$>Q1Gp+09D!AeV1Q5@Q1M!s@'!#<|-SHZ!#D`$p!#C2&oO!>\s9!#C[1H4!#;'7!#>a2D!#>a3!#^73H!#^7BD!#>a'!#^7%H!#^7%H!#^79H\QH!#^7KH[QH!#^7N!u{;!#>R[YO4QH_!#>@&!#>4$Tp+09G!#YF1G!#<T$kQ6lQHVQHYf0!t'$uQ5o!#Cw+f3f4f5!y$'!s+$!#6n:]O4QHZ!#<5:f1!%G;$H`QEVf4!>Bg$6x!%4l<!#6h4!%FH%g02`4SHa!s1&]!sT$X!~>+bQEq!%G/2EO2SHcQHIO3SHdO3O3Q!%FH8!%F=;8O2f4!%CQ,2QEx!%E:$!sQ%|f3QE{O4SHe!%C]+!#5%^!#4e$jO2SHf!s4'!u=$gO3QF2g0319SHhQ11QF9Q14Q2Q!#9:$i!%@ClF>O2SHjQ7f!#6a+!tY&8O2SHk!%@AK!%?EXQF2QHk!t1'F@!uKbHjQF2!u@&HfQHN!%BPi!sw%NQHPO3Q7fQHg!s}gHT!uu$P!#:MP!#;P'TO3SHl!si$!y$'!%@UL!#:^4!s+$}!s+$~pB!%?}$L4__x8!s4$L!s+$1!~+?1GQ1Hf6f4O2QEUO!$xA%f6!>~y$!?MO$!%@1'9O2f!%jJ$f8Q1Hf9!87x%!$`s&f7f6O2f8!%@3$6f7O2SHm!t2+!s5$nQ!%YK+!s+D!%?fNL!s+$1!$O/$!&0l79FO4SH!2Ez$QHoQ2@!'q|89!:rO$l!BPO'p+09!~D$pp!#zx&B!'rB;9FO4O1SHqp!B%{&Dp!A`S%!%?|$S!#{~$?!#7c$i3M!%=P$2!%;B$Mi3N!s7%1!#Hk$Ni3O!s7&!#I0$O!s='P!s=&9!s7$P!se%!#<G%!tl<?!'sA%9;O2Q7QO2SHreQHrQ1@g05gYSHsQ!AZV0Q1_Q1!BMR'YO1SHtO2SHuO4Q7YQ3cO1SHvO3SHw!v8$f0O3SHxg03NMSHy!$oQ$9Cf1O3SHzQ5<Q1Uf2O2SH{!$op$f3!$om&>!$hd;9DO4SH|!u1%@O2!$hS$!$#G$!s5%Q7|Q!sG/!$p3:9D!$p3R9!69:$1QGA!$ot8!sy$+05Rp+05!;,d99D!$ot:!sd'2!$ot8!sE'Jp+04np+04j!$ot8!t0%6!si=4fp+05!;,v9!sd%!$ot=9D!$ot1^!$ot:^!$ot&ZOJO4SH}g05hop+09Lp+09Kp+09Jp+09Gp+09Ff4p+09E!$-P9!$,$$O5SH~p+09!&`Q%!};%AO2p+05Sp!5{%&Kp!6-o&!s'$Cp!6=[&;p!6P;&!$q0'!$q'$!$q06[p!86B&!}a$]p!3`I%4KfOp!'|?/;p!'|:/k!$5;&g05j^!vi>!$/M'!u2,!uH$!u7-!u2,!u$2!t{%!tX$71!#3Q$EQ5!6gQ%QGBO2Q5Ug05lASI!$<q%O1!&%D89EO4!sU$Q!sP-!$=r8!sP+!?{I+!|A%O2SI!|F;!s['g05mY!sA,O2!&&'8!t3,!&,&:!sH0!$V?8!sj02!sHA>QI1O1g05o!sOBPg060H!t=C!#3u8EO4SI2!sK%G!$IhTE!#^v$g061_!t,8!ya'3op!-s{&!y,%f5O:g063>SI3!s`@!s[/O8Oji3Q3G!$>N%Qi3R3MI!s3%Ri3S3WM!s3%Si3T3MU!s3%Ti3U2m!s2%UQ1@QHxQHzQH{QH}!Ao~$!~Z4f4QH~O6!#><>!sq&sQ!#9P$Cf0O3SI4Q5=Q1PQ1Q!s+$P!$T`$!81s-!Bff$3!>hx$2:p!$2L%!&5]+Q2!#y1$?f0O2O1SI5Q!BgZ1!sZ%2SI6!#A9$!sx%Q!Bg`&I6O2SI7f!4@n$2i3V4re!>3$$3VO!&2w+!#:n8!#5A9Dp+09@O5SI!/90%!$Sn%!|x&p!#?]$Y!},%3O2n0!Ap1'10!$JB$3g038fSI9!v'32!v'/B!v'1!ut9BO2SI:!ut-2!ut,:O2SI;!ut'!ul%!u3$QFH!sT&1!t?/A!wD9!uf%2O1!tN7AO2SI<O2O3SI=!s{'!tQ,<O2SI>!sh%4SI?O2g03Z<SI@!vi$!tN4p+08OQ1!B@&%!sC%1VQ1<f0O2SI!/q4%IA!t0+!ts'!vR-2O!$pQ&!?_X$!sI2!$9H$1!s@$!t332O2SI!32a%IB!t3'f!&Z+%!x&$5f0QI6g02[!#xN%!Ay#$!so21O2SI!,dD%ICQI7O2O2f3f2!wA$4!$nn&_Q!t<-H!'kU$1Q6{!#m-/!{G$D!#kV-ID!#Z;$!#ULC!%tZ&HEQHFO3SIE!#Tl&!#Uv9QHc!sY,EtO3SIF!#UI5!#UK:z!#U2%SIG!#U51!#eX'IHO4SII!#U=B!#cbD!#RuV!#Q|$!#cM+!#PSC<!#QX&jQHgO3SIJO!%k5Ig03EDSIK!#Rr[jQHNO3!$0o/!#QvI!%o,%RO2SILO3SIM!ul$j!u1K!v5BPQ7fQ!%q:$HN!v5$!#Sm1g03D=SIN!w}OHU!wSM!uY+HtO2SIO!tO+O7SIPO6SIQO8O8SIR!#T\bQ!#T9726f!&E,&Gf!s2&8f2!#SE$!/''&!$Lf$1Hf7f5O2!>ue$!s6$2!w`&S!8XD%!#Ty$5Q2>!#T'$!#Ty&f4f5O2SITQ28f5Q1Hf4!ug$!s[$Eg!#<z4SIU!#TGRf0!#4c%!#7u&FO2SIV!#84&!#8P-E!#63$VQ1<f4O2Q1_f1f2f=p+08SO!vx%!#cj$ZQG:O4g064]SIWQHwQIBO2eO2i3W2HxpB213WpB0!s+&22O6QFHQI=QI?p+08NQ!#8l'Q!#92%p+08M!#8e'QI;Q!#8Y/QI;!tz0A!#8R+f2f1!#6r3!#7?+!#6r:BO2SI!?59-QIX!#6rI!#6H,IE!#6:+!#7A4IF!#6V>!#5yD!#5WVIJ!#5WYIJQHP!|w-!#u/e!#`y4!}gx!%+I&f5f4O2SIYf1!}g%1!yP$Yf!%22&!~8%!}&$ZQ!|Z]Hp!|M7D!|M-3!|M%2f:f<p+08R!|M6Q!|H&CO!9D&&!|<,!&-~$p,2hbp+08\O6g0665SI[f!$[x:Cp+09?O5SI\!|/%3SI]!%`w$Tp!#J,'I4QI]!#IO0!#5V4!{X5!#}H&Ha!s+$bQEsO3!#?W%^!#mEBIGf1QHeO4SI_!#lj_HR!#hp+!#g}+gO3SI`QHf!#h~h!#l?-HfQHT!s}5!#=rFl!#if$!t~+I`QHj!|l,!#h2gQ!x&8!{q%!?0m%HQ1H!#{j%Ia!#gL-!#h$$7!|%$3Q!#|N,3O2SIb!#8O$!s9$5f6O2!#:h$!#g<Xf0QI:QI<!%,I+!,z\5!C6|$!$e4%!-:+7!sH%!$cH0SIc!#e89!CEr'Id!tF@!$si$!tF?!sH%!$dh4?!#fZ<C!tH%ep+08Lp+08QO!$1K$>!#g<>g067[SIf!#Q\3!#gm>BO4SIg!#QK$>O2g0693SIh!#RH4>Q25Q!sP1:LSIi!t<722!sP/!t5%5O5O5SI!0o+$!vp>QIj!vn@!sF$!vl1!z%'QIdQIcO2!#@;+@O2SIkO2SIlO2e!v[?!#5l9B!u:%5SIm!u/Em!u/Bm!u/6!tg+!#o$4!sw%1HQ2@QIkO2O2SIneQIn!#T/+!#]@8CO4!s@7!C@/%Io!}g%IdQIeO2Q2AQI8!#S^$K!#VG&2Q!sL-HqO2QFH!tA<!vY:G!tY%5SIpO4!sv/!wF9Ip!%ka$SIqf!#u@0!#9C'HH!$792Ir!#Pt2wf1QHLO4SIs!#POCU!#|Fz<!#yO+SIt!&:^:5O6!$5>P!#8i%T!$6G$Iu!#8[[!#yA2Gf0!#W6$vQ!&90'3O2SIw!#7n$Gf2QIa!#7fF31f0!$4G&!#rb<HO4SIxO1!~z%DQ7|QIxO1QIdf!zF$X!$zW%>!yHA!#5@PGO4SIyO!#aH&Q!#5;<!sK/!#56;!sK,!t'%5!s$$!{%$eQIqeO4i3X4Hf2'!w8$Xi3Y4Hf1!s4%Y!$Ci<!}F$\O!#=,3!$?d3HKf1Q!#Xz$z!$/9eHg!#VL$7fQ!$<s4!s}Xe!#A?,g!#J:-SI{!#V^bF2Q!$A;'!sr+!$><Z!#AP$!w73!$%C'4f3O2!%;|&11f!&Bp%!|/$|O3SI}QITQ!$>AN!#@r$f!#dS,D!y]%!#QR$!#J<&I6p+08Rp!$#R&TO8!{}-:!?PM'!$LT/H`Q7?!~=&!$fKT!#5H9!#4p93O6!#4fD<Q!$5^-1l!#7_$~!xz'J0!x0-J0!x+G!#4m'27f1!6e'$!1c/&8f1!s2$!wF3!#4F%Q2!3aI<9IO4O1SJ1O2QJ1p+02iO!?I4$>i3Z6__sat!$MC$Zi3[!s6%!&DF$[!s<%Q28!t'=EO4O!ti%!$Qt/H`QE!@1j7!#MZ3!#MQ+!$;{$IO2!$<6+oQ!$;~-!#Vn:EqQI^!#f&@!#MxbfQ7fQ!&T^$F9QHjO3SJ2!#3Tg!#;B'f!#M,$!~]5!#VfZ<!#5GL!#by:Q!#4_F!v#+!v%ig!#ci%1u!xx$F2!s6'!C\>j!s%:Fj!%dE2!s$SSJ3O2SJ4!#SugNQF2!#h:&g!&ZFleQ7fQ!#BA'SJ5!su+!xr:Gp!#5aG!$>+'!$>-/!#T|}!#T[%!&V:$5!#T\+f2f7O2f4O2QIwQ27QIZQ1Gf5QFCO!#hY+8!?m[$J!$RL%8Q2>f9!&Vn'!#U_-!$>a17O2SJ6Q28f7QEU!#US5!s+A!#UqL!%EhG!-w`&8!sD;Q1W!&VB$!&WT;JO4O!%op,9C!$TL%fGfHfLp!@v~%!'L1$I!#_[$>!#94&\!#8|$!$_]$\!#8|$!s2%!vO+p!#hc$Q28!s0$!vR&!#8z4!$CJ5!#h,=HF!#h,>HI!#w]K!&jh%2QE|!$Mn-z!#w_/J7O4!$^#e!#EUi!$H:'j!#5t$!#3vh!&cL%e!#:rpg!#HG%j!#5igP!#jZ/SJ8!#:uY!#Qq<7O6SJ9!tv-!$PP]l!uj'!uKAl!#6==!#6;\!$M'7Gr!#5T%1f5!#5S&!#Rs$!#5L'!#J6$!#c_$3QHm!#S>+7!$M2%!~7'QH!1O[%!$L`%!$Lbj!#Sp,G!#EM<!;_^$!CvX&p!$8<&G!#K@+JO!$2q$f?fAp!51L%8Xp!&Su&[O<!#4t$!#Fh$i3]!#4z$1!s6$]!s<%!uc,!$1M'VO2SJ!u~$8QJ:!#4}&!#Ko6!wG3!#[5+d!$[MAwf1Q!#3zF!%3;,!#3P`g!#R~Q!}0v6O6SJ;!#F$[J9!|uBTQF<Q!#N\,<!~CEGpQJ0!}G/!}EW3!$>r$!&pA6:k!}&,1f4O2f2O3QIT!}&,5!#mw$Q27f9!$%B$7>O2SJ!7[8%IZQJ=!}-F!}$<!&o:,!%~[&!#T$$SJ!$kM&HQFG!#Tr$F!s5$!$:e3KO2f@p+08Y!|e$p!&nU$5H!so$;!|r/!|h:!so'GO2SJ!,t}%J?!#RX%g06;!%V+&C!~E$O2SJ@Q2!$Da$<FSJA!vd&!s<%3SJBQ24QJ!$}e$!sD+!si%D!u?$O2!sP&C!sP$CO!,PVQ!#3r%O2SJ!/xOD9!'fNf!$E-$GO5SJ!tJ$IO4QJ!/xOV9TQJEQJ!u~$!'fN69!'fN%8!'fN,Q!u\%3SJF!%y6%26!zu$O!$E|%!v9$!,=[$2SJG!v+@!7Y7+SJH!%qs'!%yA$P!w''!1CP$SJI!sq@!?pJ+SJ!B>P%!wd$!zg%O2SJK!%od&!tv-QJ!,cI$SJLQ!s]$!&Z-$!$H=&!xwDf0!x3\!%6g$O5SJM!u6+!u$$H!s?%2SJ!-x;$JO!xESWQJMQJ!t/$LO:SJP!xH5P!xH&lO:i3^1bpB013^g06<fSJQ!uf'!uPY!uF$IO5SJRp!{Y'!uP$G!s?%2SJSO4SJTp+09!7]+%8k!yd0!w?=!D$V-!t\21PQ1Ag06>BSJUQ2hQJGO1!yK&!+?T4QJ!/5u&O1O2g06>`SJV!sL4!,qn&JMO5QJM!vh5LO!7R^$9PQ2r!vq&!{,%g06@9!|&$=!AS/$O1SJWQJW!u}$!v/$!$SR%1=!#7E$QJW!$5r'!#>`'I^!#ro2JX!#>c6!#Ki,Y!#Kg`!#Vf$TQ7e!#>I$!'6~'SJZ!#;n'!#VXE!#?%'!#;tH!uo&!#7I&!#mT$!#3s%[!#he&f!&MV-!#:j'f0!|H,!sH%212>O!72K$!wD&!z;&!s3,GO!&ci&!sH-HO2!s6$`!%81'TQ1ap+09!{B$R!#GB%bQ1cQ1dQ1fQ!DFR-p!#iU&!{V$=Q1hQ1op!%fU399p+098p!%hR&6p+095p+094!DD\0!#;W+NO2SJ\O2O2SJ]!t},KO2SJ^f0Q1tQ!DCi'J\O2SJ_QJ^Q1wQ1zp+09!za$2p!&;Q'OOp+08oQ1fp+08nQ1|p!{&$!DC<,p+08mO5!~y%p+08b!tF,JO2SJ`!#6P$!vI,S!vI&!~V$Q!vIE!vD%p+09<!vI,!vDGp+093!vI;MO2SJaO2O2QJ`QJ`!v:1a!s=%!v7+!v2-!v0$!v7%n!v7&m!v7&O!v73lO!~>$Vp+09!s'$Up+09!u|%p!uy+p+09P!sf%!#6&8Op!x3$5SJb!u1$QHwQ1@!$m@%0!$m@EPO4SJc!#ZE$LO!$m@&K!s5,Q7|Q!sG/!$m@;P!$m@SP!&^M>9P!&^M:!t8$!7$o'!$c>9P!$mW;!sd&!;S?9!sE'Vp+05:p+05!;SH9!t0%6!si>2p+05!;SN9!w>%d!$mZ@P!$mZ1j!$mZ:j!$mZ&fOJO4i3_2m!#|1$_p!&O_&n!#3}~94QJ]QJ^QJ^!|;&!#3DifA!#J,$gp!5>@%8ef0!u=$!uCA!%uf+>!uC,!#3/$p!uHE!~w;OO2SJ!-oy$!#4w'LO2SJfQJf!#3+0eO2!s:$!uw'!#3x$p!u|+!uw$90!uw&o!uw&Q!uw,f0!#Dz%!u\>!%xI,!u\,!#5j,p!ua@!u\;PO2SJgO2SJh!u_/MO2SJiQJi!u_1gO2!s:$!u_'!#6^,p+092!u_%1!u_%90!u_&R!u_,Q1bg06B@SJjQ1Ug06CSSJk!'?R&!A?'f!vR0!wE%QJg!#6$SSO4SJlO1SJmp!x{%!#6'%N!s5,Q7|Q!sJ%n!s;'!#6-;!sv$o!#61Q!7u6$1SJp!#649!s|$q!#679!sC$rp+05ap+05!;D|9!sM%s!#6=9!sC$tp+05!;E,9!sH%up+05Yp!8I:'!#6C9!sR$v!#6F9!sC$wp!8aM&!;EE99S!$|zBSO5SJx!#6I/mO3SJy!#6L8mO3O3SJzp+04iOJ!@Iq$3_SJ{!ss%G!&ax$`2ms!s@$`!'$u'QJgp!|9%Q11Q!{7$Q!{2~!{2%f0QHwQ!tk+!#35<Bp!#3:'!#35+!#8E,p!#3:?!#35:QO2SJ|O2SJ}O2SJ~!#38+NO2SK0QK!#E31|O2SK1!s=$!#3;&!#Bx2!#3;$2!#3;%1!#3;%S!#8m,3!#M9'E2!&3<+!'Kk,!w3t!#:W$!~&:QO4SK2!~&RQ!~&&K3!~&:!s|$!#A;:!sC$!{~$_p+05!;`@9!sM%6!~&:!sC$7p+05W!}V:!sH$8!}V:!sC$!8k%$!}7AQO5SK:!}70kO3SK;!}79k!}7$K<!%'G$,3HA0!s+$8p+08?fLp!'Ff%9VQJh!}&'!#7_<!tu$=O1SK!{N$LQ7|Q!s6%?p+05!;c<9!s]%!8Vu$p!%/6&!;bh9!sR%!|i$Ip!#PW&!%0~$p!#`p&Dp!#bT&!}>-p!}8Op!|86p!~e'R!%#|&6CfMp!&tt%6Ef\p+08af;f:p+02if9f8p+01Mp+06Dp$1OQJep+08_O6f1!&?s$!&?3'`Q11QIWQ!Cmp3!|p$O4SKB!&`,cP!&`,&f!-ZI+!$wm&lof1O2SKC!$a]%WO!$gK$IW!tEd!BV\$3!$bb$7!$he-f2O2SKD!$ma$!$hf,O2!+9F$!tk-!#uI$f3!thpT!th&4O2g06FV!8\rS9UO7!tK'!&GM8!4QJ$KEQ1HQKE!&Bg$KFf5g06H3!t;Uf0O6!v`,KE!'^[$8f5QK!,6h$1!&H?0!tc9!4;T$11!sp+f0!#nm$8f7Q1H!&H^$!$gJ$!&Z|$!&H_+D!tN/1_f6!s]%6QG!tN'!$n80!s~,!$n6-5X!%Zq%]!%Y45!%Uc$]!%Zn%SKG!%Zq;]!sR/!%oW,]O!{2$H!%W\7fHO4QKG!%}X45!zL$!0_l%!%}X$KIO1SKJO2SKK!%}XAKIQKJ!tT&KJ!%}X%4>O4QKK!%{P:!x{$LO2SKM!+7[^9!BO+$2SKNO2SK!1i3%2;QKMO1SKPQ!%~U'KNO1SKQO2SKRO2SKS!uK9KMQKP!uB'PO2QKOQKR!%~]SKNQK!&CI&KQ!%~]+OO4QKS!v3;_O!wN$T!%~]+`O2SKU!uL,TO1SKVQ!%~]-`!x`%WO2SKX!uK:TQKV!t\'VO2QKUQKW!%~]V`!tC,!z50!tS$!u['fO4QKX!%~Z2[!%~Z7]!%~Z686!%~Z68;!%~Z68@!%~Z7f!{g,!%~Z$KY!%cF2KZ!%cFAfO!%~Z%K[!%cF$K\!}N&]!w-:ZQK\!vuKKYQK[!%cFMf!td/!wA-fO!&BWg9:O4QK]!vf3g!%g-2K^!vf4_!vfBg!%g-&K`!vf&a!vf&b!vf:_QKa!vfL^QK`!vfNg!td/!vf-gO!%~ig9<O4QKb!%~i^:1!%gg0:1O1!+7[05FO2SKc!%$@-K!'/k$!&A~?!{2$d!s\0d!t%-!#4;/:5!#4;$e!sU0e!sU-!#7TT:1!#7T&!&E5/K!&E5%!%~l~!%~l&g03?BSK!9{w$7O!-y2,7!-=8$O!$[t'_Q1HQ:YQ77g03@YSKh!s['O2Q7!10N,g03A6SKi!sE%Q5UQ7Gg03A]O2SKj!$,}$!s^$!Dd>$Q7:Q28Q79!sr'G:g03B_SKk!t/'SKleQKlQKg!A7{&!tv,1u!tv2W!tv&1uQKh!sV'O2Q2J!tq,QKi!s@%Q!t_+1u!t_+6q!s:$J!s`'G:QKk!A9E'KmeQKm!&&E7!#@|-!1Vc$fk!#@|'!A2U'5Q6{Q6zf=!$hi$pB012EQ6zQEepB112Ef>!%nc$Ebf8!sR&B!sR37B!sR%QEjQ7?f;!sN&H!sN45!sz&I!A3H'>!sR&M!tN4_!sR&N!tN&\fA!sR&R!sR4Y!sR&S!sR&VfD!sR&W!sR36~!sR&X!%q3'!%ad%2=!w~+!%RI7:`!'HbK:aO4SKnO1SK!1UJ&!xZ&!s^$p+0:\!#aq$6kQ22QKnO!'He-!Bg#&>O!'u$b:bO4SKp!'oW26!'4`&!->73!B=X&?O!-t=9Kp!zE$!',0C:b!-grX!u$%!2dk$!,-n%:<O1!C3V2:ep!C3V5!&2J&:=O!+>d?!$f/2!%uF4!$NN06!$NG+6!+9t-!s4/!&,t-f!ssAHL!sa%!t29!s6,x!+<b%6!tiA|!tW2!tq0!$C=D!%CevIM!$J_'SKrO6!$A}B!tR:!$+P@!&/u&:!+Xj$Ks!$,@/!tCE!$Mc\Ks!$Ep&!$Dm98O6!$Dj[!tNF!+8:'Q!+={d!&3['DQF?O1SKtO1O2Q7!%|^&KtO!$h$J!x4WF7!w|;!%Ir$!$`Gk!$Fw<!s%%27QIv!%?4&f0Q!C>I$!%Hp,QFA!s2,27QJ6f8O!$Q7+f6!%wT&OQ11f8!'vO%!s2$Q26O3!sc0Hm!#W}'6!%J'@!$GoV!$`L/!$G{0!#:P:fO4SKuO1SKv!$pM$28!#7G9!sP$w!sK%Kw!#8L9fO4QKvQ3kp+01G!#ZD$1@p+02Dp!@?d&Fp!$vu%:7!$`R&!s+$?i3a3Hc!x[$3ai3b4Ok2!$rq$bi3c2F!$rm$c!s+$A!s+$!sD%7i3d2zh!s2$d!s+$!$aA$6!s8-!&CZ$J!s8,!&B\%I!s8-!&C$$G!s8-!&CF$F!s8%i3e2H6!ye$ei3f2H!$4O$f!&D>B!#Bq/!/pa$fi!#Bq'ei3g2H!u#%gi3h2H!uK%hi3i2H!ui%i!s+$!&Dc$C!s+$D!tg,!&E;q!&E5~!&E5oi3j5Hlv!ACx$3jQG:O4i3k2X!$Y2$k!s+'!%HG&3J!%+D=IWQHwf1O2e!sW,22g06ISQHw!#i~%!#ikeOO2O6SKxO3O3O2e!%k>/Qf0O3SKyQ!%}c'Rf1O3SKzg06Jj!'%Y,+09Wp+09Sf2QHw!'P%&72p+06D!%uo$6LFQ1_QHuQHv!#]f-WO2SK{!BHP,!s8%|!#lJ%!%N+'_!#k\$8f0!zh&QF]Q27Q!#kY&!Cl'%:Mg03S0SK}f1O1!s5%TOQGl!#l-$~!s8%Uh!t?/YO2SL0f1O2g03WCQ!s2%O2SL1O2SL!t:&!sx&L2QFKQK~QL1QI!$FR$1Q7y!#7c+!'1311f0!'7x0[O2SL!9z;&Gf1!#l&+5!#l&$!#G'$8!#G3&Q1_!t7,!t-4!v7%4QH!3j=%!#mE&1H!vQ&!sy/Q2RQFH!'/?+Gl!$qy'1_!%Q{+!CMu$fP!#hV+Z!#hV;Z!#hV&L4!#hV;Z!sR/!#YD,Z!#YD0!#hS-EO4QL4!#hS44!t9$5!#hS-L5O1SL6O2SL7!#hSAL5QL6!tQ&L6!#hS&;O4QL7!#eF/L3O2SL!+xy&HCO2SL9!#e8'L8O1SL:!#g^%HDO2SL;O2SL<!tN9L8QL:!tE':O2QL9QL;!#gVSHCQH!Arh&HD!#dy+LO4QL<!#gV:!$GO$L=!#gV+]O2SL>!uD,=O1SL?!#gV/!#m8$L@O2SLA!uK:=QL?!uK'?O2QL>QL@!#gVV!#ne-KH!uL'cO4QLA!#gG2X!#gG7Z!#gG73!#gG78!#gG7=!#gG7c!#gG2LB!#c_2LC!#c_Ac!#gG&LD!#c_$LE!|?&!Axl9LCQL!AxlKLBQLD!#c_Mc!td/!}A-!+t<1!#gG[7O4QLF!vf3d!#gG2LG!vf4H!vfBd!#gG&LI!vf&J!vf&!#t%9LHQLJ!vfLGQLI!vfNd!td/!vf-dO!#gGh9O4QLK!&g2_n!#gG09nO!#gG2CO2SLL!#e<-L!{M$!#gG@iO2SLM!s\0MO!#gG:2!#4+$!+y1/LNO!#gG^9n!#gG%L!+yQ/L!+yQ%!&g5~!&g5?!#<6'!3Yr$f_!#<6&!&gKWdO!'&@&!#[m5!$]lDIP!#Qu'Kr!$\bO!#Q52H!1,M,1Gf1!%tK/1!#QT'!$\w6fj!#K#$!$\r%!s+$!&iS~!&iSp!#K>~!#K>o!s+$j!+t3%3O!Bx<%!#JQ,MbQK{Q!#Gy%O3O8O<i3l3WM!$S`$li3m3MU!s3%m!s+$_Q1@!$Jq7!$9n$M!$JO'L!s5,QK?!s3'3kQK2QK3QK4Q!$=o/K6Q!$=;$?Q!$:-$W!$:3+QK8Q!$<q%!$:>$KAQK:QK;Q!$<,%!$F>+f0O1!#Km+Rf1O3!#Kj+Sf2O3!&JL%3O2fCf4!&B;$f3O5Q27!C?P`9Y!'vF&Vf!B|>P!$^59!s{$PO5SLPO2SLQO6SLR!DsDH9Vp,2mEf4p!Dau~!Dau9!uv$1_QLQ!DQJ;L!,J`-!#Z>5QLP!-03,!D&vCLQ!tE$!D&l:9Wp!Cx$H9Yf!,^k%!CeC$L0!Ce7;9YO!C\q<!sC$!CU959[!CN?/9!9lI+MQGm!#HV+!6$Y$!CG}5GlQ3{QLR!C$m-!s$3!{/eZ!vV+f5!{/g!}3$QO5SLSO2SLTO6SLU!{/JW!{/%5!{/~!{/=Wf5!{/$T!{/=T!{/CS!{/P!#X5%!{/;X!{/KZf5!{//!#Wy,ZO!CmL<9!CmL>9!CmL99!CmL09!CmL-HB!{;,!Cm5;HA!{;$U!{;=!x^~!x^0Xf!E%#+!{2:Vp+09RO5SLVO2OB!E,%b9\!xI'Yf7!|zg!#_S$O5SLWO!E,CK9Z!|t%8!|t~!|t=Zf8!w<CXp+09TO5SLXO2SLY!}F=Y!}FCX!}FPY!{8%!}F;[!}FK]f8!}F:]!}F?!CoN>!s`%!}F6_!}F1!9vI+!#[J5]O2SL!Cu6-9^!}];L!Cu6NLYO6!~->!zE:[!zE%!D{;~!D{;;9[f9!zEC!x|$UO5SL[O2SL\!zE=\!zEC[!zEP\!to$!zE<\!zEK^f9!zE:^!zE?^!zE?!Cvm99!Cvm09!7d9+MQ!$N4$!z-%!CvV;KL!z-O\!z-=!yW~!yW0\f:!yWCZp+09VO5SL]!#94$!{m8]!{m%;!{m~!{m=^f<!u<C!zL$XO5SL^O2SL_!{m=_!{mC^!{mP_!y_%!{m;_!{mKaf<!{m:a!{m?a!{m?!Cw|99c!{m1aO!#74=aO2SL`!#74-b!|+;L`!|+O_!|+>!yq~!yq2_f=!yqC]p+09YO5SL!v&$b!yq=b!yqCa!yqPb!to$!yq<`!yqKbf=!yq:b!yq?b!yq?b!yq:!C~o09!C~o>9bO2SLc!yq/!C~o;Lc!yqOb!yq;!yl~!yl0`f>!ylC^p+09ZO5SLd!#I'&!tj~!tj-af?!tjC_p+09[O5SLe!E'KB!sh:`p+09\O5SLfO2SLg!|#Cf!|#Pg!yT%!|#;c!|#Kef@!|#:e!|#?e!|#?e!|#:!D$v09!D$v>9eO2SLh!|#/f!|#<h!|#Og!|#;f1i3n3_!&ue%ni3o4Hgf!s4%o!#iK'1!#iK4012Di3p3_!BTC$3p!sSCp!$2j/1!sL4i3q2g!$3J$q!sR$R!s+$S!s+$!&Sr$Q!#ft%!&x?8!%B8$p!2RN'!$vc$8!s2$g06O=!ytA!si$Q!%Bt$Qp+0!$We$1!&Ca7Jb!&}??!sF&O;Q!&{[$KxO2f<f:f;Q1@QKyQKz!&x3Hp+09U!%+,$!&q:$R!&u1FRO2SLi!&u1+!sl$!%+v'LiO2SLj!&u40!zQ&!s{$J!8w>%1!&wA/Q!&wABQ!&w<3p+09T!u4/Q!u4>J|!u#1TQJ}!&w$4O!&w$'p+09S!t'/P!&w'<OO!&w'0JgO2O3SLk!sq-QJh!sQ%4SLl!%@[$^QFHQLkQLlp!'/N%8\!&\11kO6QI[!tZ%!%Iz&PO3SLmeQLmg06P]!uC$f3!sJ+QQHwf0f>f2f1Q1RQFHQ:MQ!+7F$Hu!uH$!~R$6{Q!#}s'!#vX2!&I<D!&pNV!'BX%!&Hr'Ln!%x7GPQIL!&p~1!$L&,!tW:!t&MO!t&4!$KdN!vb,!&mn'0f1!&mn+I!-{j$!&n5,!,ld$L!%#S$!s9%3QHtO2!$;t$!$J+:!${b$!%t?%,2BffJO!B_T$>!&lE&RI!$>t$!#:<+3!$A,$JO:i3r4HBA!$B3$r!s<$lp!#u@,p+08VOSi3s2H!$HR$s!t'$D!%^x]Q!%^s%I!%^s?R!%^s,Q!%^n>RO5QJR!%^n4K!%^n&O!%^n%kO:eQJSf1!D:M?!u4J2fQ4o!%c2%J!9D\%2!uG?4n!sq/4n!sb-SLpO3SLq!uhJLqO5QLq!uh-100Q4o!t-/LpO3!uv8!uoK!FeJ3QJT!sw6SLreQLreO8!%i:?!%i2,!ug%s!sn&s!tg,!%jE$!,I\$SLtQJHO2!+L{-t2E!zY%tf0O1Q24QJFO1g06SgQ1PQJLg06TCSL!'hP&!#79%PQ2!$Nq%QLuO!$fT+f2!+`[$SLv!#C2&4Q5T!$d?%!s\$!}1$!s\$!sH%SLwQLv!sF,3!~+$!sF,g06Tc!t:%f0!$&r/!s-%!#:P$!CPM'!tt$Lw!}~$6!s+$2f0!ux%!,}9$212D!,2_%PQLuQJL!%mM'Lu!%mMGQ2ef0!%o5?NO4SLxQ2jO2SL!:$8$JOQ!%l8A!wM$^!&LW;!s%+!&G[2!'-&,HGO!'\H=!'kiD!$\s9JZ!$aGD!'kla!&nj+T!&$O%P!$^wI!&]y[J;!#<0AP!&#N/!&2ha!&AR%!&&u'J<!&#ue!y02J[!$_W,B!#Bw&|f4O3QHXQ27f8!%7@$7>O2SLz!#DW$28!&n~$QLz!&#g`f0QJ>QJg!&1@,Kp+09Mf5!,75$^p+08`!&#8'!&x>,!&#84!&>c$!%pv$O2!s5&G!&#1+UDQ!|p&g06UfSL{!uf&!s<%3QLyO2!}X=!-S]&!~U$!sa'Jd!sa%!~`Fhf1O1!%y4[R!#3'$5SL!%_`$!%vb'L!s?%2SL}O4O3SL~!%y4R[QL|QL}!s}%:SM0!#3z4T!#3z$90O:f!$tX&KA!uq$SM1!'>-&!vU8RO4!z&$T!#IO'!$6e$!%Z3$NQJnQ3kQJoQJpQJqQ!%X</JsQ!%W`&!%WF4JvQ!%Vj-f0QJxQJyQ!%U^125f]!7?c$6!tS,!>1bB9RO4SM2!#Li$MQ7|QM2!,J8=9!>1eS9R!%ji?!>1e;!t8$!9=V&\!%PQ9!>1k;!sd'@!%MX9!sE&Xp+05<p+058!%Pt9!>1w;!si'!s'$TQ26!%Pv@R!%jO1l!%jO:l!%jO&hOJO4g06VISM3!#Y/$!+b]$!&$O&5Hnobs!|s,!{rQ\!}5:!~`&5!}'&M!s5%2SM4p+09QO:p+09!1cJ%!#~`$Wp+09V!|:$!%g8=!%Pn,!%[%+!%PtK!%Z@%LjO!%fv,!te$5!%fv2LiO2QM5!%Za+!%QT2!%Za$3!%Za%2!%Za%T!%Za+SM!&64$WdSM7!%ZW~!%S&$Q1HQLj!uG&QM4!s6$i!uW+8!%g5STO4SM9O1SM!#V-%2SM;!$Cg%O!s8+<Q!%g;$!sP%=!s>+>!~[=!t#$?!~^R!=z}$1SM@!~a:!s|$!'e$:!sC$Bp!9_>'!~g:!sM$C!~j:!sC$Dp+05!=xE9!sH%Ep!:=A&>p+05!=xQ9!sR%F!~s:!sC$Gp+056p+05V!~vDTO5SMH!~y0nO3SMI!~|9nO3O3SM!%vY%!$Gg'!sp%Jp!%aC%8ip+08g!%t<E!%[A,!}L,!%[GK!%eO:SO2SMKO2SML!}f/!yu$M!%eL2MKO2QMM!}f,!%\A2!}f%4!}f&3!}f&U!}f/N!%tBF!%^&,!ub,!%^0K!ub;TO2SM!}_$P!ub/QO2SMQQM5!ub1!~@$Q!ub,!%_&2!ub%5!ub&4!ub&V!%tB/!%l+%!#4I~!%ye+H!uh5UO2SMR!&Fk$RO2SMS!#8z%P!s8+TQ1HQMR!s6+U!#4rSWO4SMVO!ye,W!#4o%R!s8+X!#4o&!sM/Y!#4l<!sy$Z!#4lQ!=v$%SM[!#4l9!s|$\!#4l9!sC$]p+05ep+05!=iH9!sM%^!#4l9!sC$_p+05!=iQ9!sH%`p+05!t9$Ap+05!3?89!sR%a!#4l9!sC$bp!;KM&Y!#4lCWO5SMc!#4l-51O3SMd!#4l751!#4l$ep+04m!%tm,M!{T$WOJ!,F8'`g06YA!#A++!{Q~!&+U&!yK9UO4SMg!yKRU!yK'h!yK:!s|$i!yK:!sC$jp+05cp+05_!yK:!sM$k!yK:!sC$lp!%q4$5!sH<m!xw:!sC$np!;[>$!xo?UO5SMo!#:]/oO3SMp!#:]8o!xo%qp!-''$!%pM0CfPp!-2v%9ZQM!&8k%MOp+09Q!#30<!tz$rO1SMsp+09P!~q$!s6$tp+05C!|C:!s]$up!'xg/Wp!#Fp&!'nc1!%pI~!%pI&V!'q8&6GfQp!,We%6If2p+08ef?f7f>p+02mf=f<p+06Hp$1O!%p$6F!&?_-Y!&?_%!#Hy$O2SMv!#91~!&?i,HQM!ve$PO!&Q$&N!s5'1HQMK!s3&SMw!#8l:!x@%QO2SMx!#8M%P!s8+y!sl$t!s6+zQ3kQMgQMhQMiQ!|O0MkQ!{s%CQ!xa%[!xf,QMmQ!{Q&!xq$Q26QMoQMpQ!ze&!#BD0UOJf0O5g03J=SM{!w,+Z!w,&Y!w2$O2SM|!w,~p!&G;,H!|9&Q!w,+O!s5'1H!|M'O2SM}!#<sSVO4SM~O!#|Z'N0!wL&Q!s8+1!#<s&!sM/!&2y=VO4SN3!#6NQV!#6N%N4!#6N9!s|$5!#6N9!sC$6p!9VL&!>4+9!sM%7!#6N9!sC$8p+05!>459!sH%9p!:,I&@p+05!>4A9!sR%:!#6z9!sC$;p+05!t>$X!#<sCVO5SN<!#<s/0O3SN=!#<s80O3O3SN>!#Vk$!{C0VO!$-5$6Q7yQ1bQ1bQ27!#E?~!#E?+MSQMTQ!#DW$!#>M%f0OK!#4x-[!|q&Zp!%7J%N?!#LM$f0O2SN@f2O5!$%y%`O2!u9~!u93!&?[&!#GR5VO2SN!+3e$9S!}W+Q!s5&SNBQ1HQNA!sE'!}WSXO4SN!'#p%T!$q{'S!s5,Q7|Q!sG/!}N<!>1SS9!>1S?9!>1S;!t8$!9u|'!}B:!>1Y;!sd'F!}<:X!&MV,Bp!&Lz$5!t0<6!si>:p+05Z!}3DX!#`f052!#`f952!#`f&n!}&1X!{M3\!{M&[p!$f<%N@f3!{@,!#{<@!#a:P`QLWQNBp+09U!#`g$YQ2sf!;4q%!|H~!|H'!#`k&!|H6XO2SN!'FU%U!|H+S!s5'1HQND!s3&SNE!|HTZO4SNFO!}[,G!|K&U!s8+H!|N'!sM/I!|Q=!sy$J!|TRZ!#:y&K!|W:!s|$L!|Z:!sC$Mp!9V$&!=v{9!sM%N!|`:!sC$Op+05!=w+9!sH%Pp!#kS&Dp!#jw$5!sR<Q!|i:!sC$Rp!#k:&\!|lDZO5SNS!|o04O3SNT!|r94!#:y$Up+050!|u1Z!|u3^!|u&]p!$os$SNVQN@f5O!-iv%!{_~!#^~,!{_6YO2SNW!{_%V!{_+T!s5&SNX!{b$W!sE'!{_S[O4SNY!{8%W!#9%'V!s5,!{Y$!sG-!{V<!>#AS9!>#A?9!>#A;!t8$+05ip+05e!{J:!>#G;!sd'I!{D:!sE&ap!;^u'!{A:!>#S;!si'=p+05]!{;D[!#9%15!#9%:5!#9%%51!{21[f1!{21_!{2&^p!$mw%!#AM$1O2SNZf6O5!#9'nd!#s?9[p!#[W$!zo&U!s5%!{,$Y!#9S$]Q2sf!=vp$!|l~!#St'!|l8[O2SN[!te%X!|l+V!s5'1HQN[!s3'!|iS]O4SN\O!}|'!|i&X!s5,!|i$!sG-!|i<!=xqS!>@f$!|i<]!|i<]!zy%kp+05!=ky9!sd%3!sd>!=k|9!sE'cp!+QC'!|i:]!|i<!si&?p+05_!|iD]!|i27!|i;7!|i'3!|i1]f3!|i1b!|i&!s'$`!|i+4O2SN]f9O5Q7y!HD~%!s/~!s/n@Q1@!s/$!>9@4!snP!=X/'!v-$Q!#q,$fK!#q+/fJfIfH!#p{$!H=R2f?!#p`'!}\4:9O2SN^!}\$:6O2O2f>!sT&!}f$:4!s?&SN_O2!#pp/1HQN^!s],=!#py$f<f;f:f9!#pm$Z!sR%g06ZfO2SN`!}F$Q1|f8!&Y~-!uT$!~[$8!D~8n!?`0&!,i?'FSNaO4SNbQ27!D&Z$f8!#5q%\O4SNc!tW0!#44B::O4SNdO1!u{&!#44$:5!s5,Q7|Q!sG/!#44::!B''S::!#44>:!B'';!t8$+06Hp+06D!#448:!B'1;!sd&5h!#448!t''@p!#[H,5!t0<6!t0>\p!9?H$!#44@::!#441T!#44:T!#44&PO!0$A%!%FC&:;!%,Q&!%FF&!s8&!%FF$8O2SNe!$b}-i3u3j5!%r[$uO2i3v3w4!+qt$vO2i3w3w4!$b^$wO2i3x3w3!#P_$xO2i3y3w2!#5\$yO2i3z3w1!sq%zO2i3{2j!sp%{O2i3|2j!so%|!#QI%_O2i3}2t!sX%}O2i3~2t!%t&$~O2i402t!t'$40O2i412t3!s4$1O2i422x9!s4$2O2i432!/5W$43O2i442!/6%$44O2i452a7!s4$5O2i462a!t>$46O2i472a!t>$47O2i482a!sl%8O2i492a!t>%9O2i4:2a!sz%:O2i4;2a1!s4$;O2i4<2a!uP$4<O2i4=2!-^f$4=O2i4>2t!sP%>O2i4?2t!sP%?O2i4@3xra!s5$@!#BGnhQLe!#@-%Yp!#@I$!#;&$:p+09aQ2sf;!$?L$!#9&~!s/o!#9rxS!#9rp;O2SNf!#9r$8!#9r56!s?+!#9o3f!sZ,!#9o7\Q!#9b$[!#9b7!#8O$!#8=R<O4SN!+5C$:8!#8='7!s5,Q7|Q!sG/!#8=;!B&iS:<!#8=?!B&i;!t8$!8t''!#8=9!B&o;!sd&5j!#8=9!t'&Bp!#bC,5!t0<6!t0>^p+06>!#8=C<!#8=1V!#8=:V!#8=&R!#8=3=!#8=3!s8%!#830p!#8+%p!#7}%p!#7v%p!#7o%p!#7h%p!#7a%p!#7[%p!#7U1p!#7O%p!#7I%pB!#7C$!s-$!&E+%4!t>&4!&A|%44!s-&!#bh%46!s-&7!s-&!%z?%49!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!#kr%!#4-~!#4-%!s/b!#4mxT!#4m%L!#4mh<O2SNh!#4m$9!#4m57!s?+!#4m3h!sZ,!#4m7]!#4m%\!#4mm=O4SNiO!#Il&!#4m%8!s5,Q7|Q!sG/!#4m;!B&$S!<Xf$!#4m;=!#4m;=!#3h$Kp+06G!#4m9=!#4m;!sd%5k!#4m9!t'&Cp+05gp+05c!#4m9=!#4m;!t0&_p+06?!#4mC=!#4m1W!#4m:W!#4m&S!#4m3>!#4m3>!#4m~!#4m~!#4mS!#Cynl!#_B9!%@w$!#_B']!s5%2p+09a!#D=$eQ2sf!=ur%!#5^~!s/f!#6ExV!#6E%N!#6Eh>O2SNj!#6E$;!#6E59!s?&SNk!#6H5j!s]+SNl!#6K8_!#6K%^!#6Km?O4SNmO!#FE+n!#6N%:!s8+o!#6Q&!sM/p!#6T<!sy$q!#6WQ?!#u'&r!#6Z9!s|$s!#6]9!sC$tp!8T<&!Aq~9!sM%u!#6c9!sC$vp+05m!#6f9!sH$wp+06Ep!#mr,5!sR<x!#6l9!sC$yp!#mY%6A!#6oC?O5SNz!#6r/YO3SN{!#6u8Y!#u'$|p+05U!#6x3@!#6x3@!#6x,SN}!#6{~!#6{~!#6{B!#48f!s/}!#5:xW!#5:%O!#5:0K!#5:Y?O2SN~!#5:$<!#5:5:!s?+!#573~!sZ,!#547`!#54%_!#54m@O4SO0O!#Fd&!#51%;!s5,Q7|Q!sG/!#5';!B#qS:!B#q?:!B#q;!t8$+06Np+06J!#4w9!B#w;!sd&5n!#4q9!t'&Fp!:n5'!#4n9!B$';!t0'bp+06B!#4hC@!#DY1Z!#DY:Z!#DY&V!#4_3A!#4_3A!#DY~!#DY~!#DYK!#DQm:0!#DQ9gp+09c!#DQ'a!s5%2p+09e!#DQ$iQ2sfC!#DQ~!#DQb!#64xY!#64%Q!#640M!#64YAO2SO1!#64$>!#645<!s?&S!#676O!#E3&O2SO3!#6:8b!#6:%a!#6:mBO4S!,Yg%!tj%!1xB%:=!s8+6!#6@&!sM/7!#6C<!sy$8!#6FQB!#DH%O9!#6I9!s|$:!#6L9!sC$;p+06Pp+06!Aol9!sM%<!#6R9!sC$=p+060!#6U9!sH$>p!#t>%!:WL$h!#6X9!sR$?!#6[9!sC$!#s}'6D!#6^CBO5SOA!#6a/\O3SOB!#6d8\O3O3SOCp+05X!#6g3C!#6g3C!#DH-OD!#6j~!#6j~!#6j:!#40f!s/t!#5%xZ!#5%%R!#5%0NfJ!#5%WBO2SOE!#5%$?!#5%5=!s?&SOF!#5%5E!s],!#4~7c!#4~%b!#4~mCO4SOGO!#FE&!#4{%>!s5,Q7|Q!sG/!#4u;!A}QS!<u^$!#D:;!A}Q;!t8$!8[A&M!#4i9!A}W;!sd'!9a79!sE'Ip+05mp+05i!#4`9!A}c;!si&5ep+06E!#4ZCC!#D:1]!#D::]!#D:&Y!#4Q3D!#4Q3D!#D:~!#D:~!#D:C!#D2n4!#D29kp+09g!#D2'e!s5%2p+09i!#D2$mQ2sfG!#D2~!#D2Y!#5~x\!#5~%T!#5~0PfL!#5~WDO2SO!GND$:A!#5~5?!s?+!#5{3H!sA+SOI!#5~8e!#5~%d!#5~mEO4SOJO!#F7+!11{%:@!s8+L!#6+&!sM/M!#6/<!sy$N!#62QE!#C~&O!#659!s|$P!#689!sC$!8jQ$p+06!Amn9!sM%R!#6>9!sC$!se$3!#6A9!sH$Tp!#r8%5op!#q\$5!sR<U!#6G9!sC$Vp!#qw%6G!#6JCEO5SOW!#6M/_O3SOX!#6P8_!#C~$Yp+05[!#6S3F!#6S3F!#C~/Z!#6V~!#6V~!#6V2!#3}f!s/k!#4mx]!#4m%U!#4m0QfMfI!#4mUEO2SO!$8T$:B!#4m5@!s?&SO\!#4p5[!s],!#4m7f!#4m%e!#4mmFO4SO]O!#E{&!#4j%A!s5,Q7|Q!sG/!#4d;!A{BS:F!#Cm?!A{B;!t8$+06Tp+06P!#4X9!A{H;!sd'4!#4R9!sE&Lp!:p@%5l!#4O9!A{T;!si&5hp!:49$!#4IAF!#Cm1`!#Cm:`!#Cm&\!#4@3G!#4@3G!#Cm~!#Cm~!#Cm;!#Cen8!#Ce9op+09k!#Ce'i!s5%2p+09mO:p+0:1Q2sfK!#Ce~!#CeP!#5mx_!#5m%W!#5m0SfOfK!#5mUGO2SO!$V'%D!#5m5B!s?+!#5j3^!sA+SO_!#5m8h!#5m%g!#5mmHO4SO`O!#Ej+a!#5p%C!s8+b!#5s&!sM/c!#5v<!sy$d!#5yQH!#C\&e!#5|9!s|$!<-i9!sC%gp+06Vp+06!Aks9!sM%h!#6,9!sC$ip+066!#609!sH$jp!#q;&2p!#p_$5!sR<k!#669!sC$lp!#pz%6J!#69CHO5SOm!#6</bO3SOn!#6?8b!#C\$op+05^!#6B3I!#6B3I!#C\/p!#6E~!#6E~!#6E&!#3uf!s/b!#4\x`!#4\%X!#4\0TfPfL!#4\%H!#4\MHO2SOq!#4\$E!#4\5C!s?+!#4\3q!sZ,!#4Y7i!#4Y%h!#4YmIO4SOrO!#EV&!#4V%D!s5,Q7|Q!sG/!#4P;!Ay3S!=Aw$!#CH;I!#CH;I!#BC$!9;8$!#4D9I!#CH;!sd&7!#4>9!sE&Op+063p+05o!#4;9I!#CH;!si%5kp+06K!#45CI!#CH1c!#CH:c!#CH&_!#4+3J!#4+3J!#CH~!#CH~!#CH3!#C@n<!#C@8:3p+09o!#C@'m!s5%!}z$1!#C@$5Q2sfO!#C@~!#C@G!#5Yx!%dC%fZ!#5Y0VfRfN!#5Y%J!#5YMJO2SOs!v]%G!#5Y5E!s?&SOt!#5\5s!s]+SOu!#5_8k!#5_%j!#5_mKO4SOvO!#EH+w!#5b%F!s8+x!#5e&!sM/y!#5h<!sy$z!#5kQK!#C:&{!#5n9!s|$|!#5q9!sC$}p!8_Y&!Ai^9!sM%~!#5w9KO4SP0p+06!Aig9!sH%1p!#p;&5p!#o_$5!sR<2!#6$9!sC$3p!#oz%6M!#6'CKO5SP4!#6-/eO3SP5!#618eO3O3SP6p+05a!#643L!#643L!#C:-P7!#67~!#67~!#3pf!s/Y!#4Nxc!#4N%[!#4N0WfSfO!#4N%KfG!#4NKKO2SP8!#4N$H!#4N5F!s?+!#4K2P8!sZ,!#4H7l!#4H%k!#4HmLO4SP9O!#E4&!#4E%G!s5,Q7|Q!sG/!#4?;!AveS:!Ave?:!Ave;!t8$+06Zp+06V!#439!Avk;!sd':!#4,9!sE&Rp!;OK'!#4&9!Avw;!si&5np+06N!#3|CL!#C%1f!#C%:f!#C%&b!#3s3M!#3s3M!#C%~!#C%~!#C%'!#Byn@!#By97p+0:3!#By&:!{K$3!}r%5!#By$9Q2sfS!#By~!#By>!#5Hxe!#5H%]!#5H0YfUfQ!#5H%!?D}$!#5HHMO2SP:!vT%J!#5H5H!s?&SP;!#5K5:!s]+SP<!#5N8n!#5N%m!#5NmNO4SP=O!#E%'P!2~n%:I!s8+?!#5T&!sM/@!#5W<!sy$A!#5ZQN!#Bp%PB!#5]9!s|$!<2B9!sC%Dp+06\p+06!Agc9!sM%E!#5f9!sC$Fp+06!Agl9!sH%Gp!#o>&8p!#nb$5!sR<H!#5o9!sC$Ip!;`?&P!#5rCNO5SPJ!#5u/hO3SPK!#5x8h!#Bp$Lp+05d!#5{3O!#5{3O!#Bp/M!#5~~!#5~v!#3hf!s/P!#4=xf!#4=%^!#4=0ZfVfR!#4=%!?nI$!#4=HNO2SPN!#4=$K!#4=5I!s?&SPO!#4=5N!s],!#4:7o!#4:%n!#4:mOO4SPPO!#Dm&!#47%J!s5,Q7|Q!sG/!#41;!At\S:O!#Bb?!At\;!t8$!8ga&Y!#3}9!Atb;!sd'!3yz9!sE'Up+069p+065!#3t9!Atn;!si'!#PV$!#3nCO!#Bb1i!#Bb:i!#Bb&e!#3e3P!#3e3P!#Bb~!#Bb~9!#BZnD!#BZ9;p+0:7!#BZ'5!s5%!}m$9!#BZ$=Q2sfW!#BZ~!#BZ5!#5:xh!#5:%`!#5:0\fXfT!#5:%!?m'&!#5:FPO2SPQ!vK%M!#5:5K!s?+!#573Q!sA+SPR!#5:7:1!#5:$:0!#5:mQO4SPSO!#D_+!3-y%:L!s8+U!#5@&!sM/V!#5C<!sy$W!#5FQ!,+K&PX!#5I9!s|$Y!#5L9!sC$Zp!9=Y'!#5O9!sM$[!#5R9!sC$\p+06!,%X9!sH%]p!#nD&;p!#mh$5!sR<^!#5[9!sC$!tx$3p+06S!#5^CQO5SP`!#5a/kO3SPa!#5d8!,,#$Pbp+05g!#5g3R!#5g3R!#BN/c!#5j~!#5jn!#3]f!#4%~!#4%@i!#4%%a!#4%0]fYfU!#4%%!?mU&!#4%FQO2SPd!#4%$N!#4%5L!s?&SPe!#4+5d!s],!#4%72!#4%%1!#4%mRO4SPfO!#DK&!#3~%M!s5,Q7|Q!sG/!#3x;!&gfS:!&gf?:!&gf;!t8$+06`p+06!&gf9:!&gf;!sd'!&gf9!sE'Xp!;Y3&!&gf9:!&gf;!si'!s'$!&gfC:!&gf15!&gf:5!&gf&5h!#3T3S!#3T3S!#B=~!#B=w!#B5nH!#B59?p+0:;O5QNkp+0:=!#B%$AQ2sf[!#B%~!#B%+!#4uxk!#4u%c!#4u0_f[fW!#4u%!BJf&!#4uFSO2SP!$]u$:P!#4u5N!s?+!#4r3g!sA+SPh!#4u84!#4u%3!#4umTO4SP!%KR%PO2SPj!#4x%O!s8+k!#4{&!sM/l!#4~<!sy$m!#5%Q!&j1&Pn!#5+9!s|$o!#5/9!sC$pp+06bp+06!&j19!sM%q!#559!sC$rp+06!&j19!sH%sp!#m;&>p!#l_$5!sR<t!#5>9!sC$up!#lz&!&j1C:TO5SPv!#5D/nO3SPw!#5G8!&j1$Pxp+05j!#5J3U!#5J3U!#Ax/y!#5M~!#5Mf!#3Uf!#3p~!#3p7l!#3p%d!#3p0`f\fX!#3p%!?x['!#3pETO2SPz!#3p$Q!#3p5O!s?+!#3p3z!sZ,!#3m75!#3m%4!#3mmUO4SP{O!#Cr&!#3j%P!s5,Q7|Q!sG/!#3d;!AosS:U!#Ad?!Aos;!t8$!9DD'!#3X9!Aoy;!sd'!&_R9!sE'[p+06?p+06;!#3O9!Ap,;!si'7p+06W!#3ICU!#Ad1o!#Ad:o!#Ad&k!#3@3V!#3@3V!#Ad~!#Ado!#A\nL!#A\9Cp!%Lz$QOFp+0:A!#A\$EQ2sf_!#A\~!#4ayn!#4a%!&y-0!@Y~$!#4a%!BG\&F!#4aEVO2SP|!#4a$S!#4a5Q!s?&SP}!#4d5|!s]+SP~!#4g87!#4g%6!#4gmWO4SQ!%HO%SO2SQ1!#4j%R!s8+!#4m&!sM03!#4p<!sy$!#4sR!&vs&Q5!#4v9!s|$!<ee9!sC%7p!8lJ&!&vs9!sM%8!#5#9!sC$9p+06!&vs9!sH%:p!#l/&Ap!#kS$5!sR<;!#509!sC$<p!#kn&!&vsC:WO5SQ=!#56-61O3SQ>!#5976!&vs$Q?p+05m!#5<3X!#5<3X!#AV-Q@!#5?~!#5?^!#3Pf!#3b~!#3b-o!#3b%g!#3b0cf_f[!#3b%W!#N9,!#3bBWO2SQ!&b3$:T!#3b5R!s?+!#3_2QA!sZ,!#3\78!#3\%7!#3\mXO4SQBO!#CP&!#3Y%S!s5,Q7|Q!sG/!#3S;!&c'S:!&c'?:!&c';!t8$+06fp+06!&c'9:!&c';!sd'!&c'9!sE'^p!<4v'!#3>9!&c';!si':p+06!&c'C:!&c'16!&c':6!&c'&5n!#3/3Y!#3/3Y!#AE~!#AEg!#A=nP!#A=9Gp!%<;%!}2%!|o$C!$aU&:p+0:IQ2sfc!#AIv!#4\xq!#4\%i!#4\0efaf]!#4\%!@0#'fE!#4\CYO2SQ!v0&V!#4\5T!s?&SQD!#4_5C!s]+SQE!#4b8:!#4b%9!#4bmZO4SQ!&fv$!tj%!&gE%:U!s8+H!#4h&!sM/!&gE<!sy%!&gEQ:!&gE&Q!&gE9!s|%!&gE9!sC%Mp+06hp+06!&gE9!sM%!&gE9!sC%Op+06!&gE9!sH%Pp!#k2&Dp!#jV$5!sR<!&gE9!sC%Rp!#jq&!&gEC:ZO5SQ!&gE/64O3SQ!&gE864!#A@$Up+060!#573[!#573[!#A@/V!#5:~!#5:V!#3Hf!#3Q~1bfr!#3Q%j!#3Q0ffbf^!#3Q%Z!#Mm/!#3Q@ZO2SQ!&b2$:W!#3Q5U!s?&SQX!#3Q5W!s],!#3N7;!#3N%:!#3Nm[O4SQ!&jk$:!&k4':V!s5,Q7|Q!sG/!#3E;!&k4S:!&k4?:!&k4;!t8$!8u&&!&k49:!&k4;!sd'!&k49!sE'ap!%}O%6!&k49:!&k4;!si'=p+06!&k4C:!&k416!&k4:6!&k4&61!~y4\!~y4\!#A2~!#A2_!#A&nT!#A&9Kp+0:GO5QOtp+0:I!#@v$MQ2sfg!#@vm!#4Bxt!#4B%l!#4B0hfdf`!#4B%\!@PG+fD!#4BA\O2SQZ!#4B$Y!#4B5W!s?+!#4?3Z!sA+SQ[!#4B8=!#4B%<!#4Bm]O4SQ!&nD$!#B{$]!#4E%X!s8+^!#4H&!sM/_!#4K<!sy$`!#4NQ!&nq%SQa!#4Q9!s|$b!#4T9!sC$cp!9G6'!#4W9!sM$d!#4Z9!sC$ep+06!&o$9!sH%fp!#j8&Gp!#i\$5!sR<g!#4c9!sC$hp!#iw&!&o1C:]O5SQi!#4i/7O3SQj!#4l87!#@j$!v&$3!#4o3^!#4o3^!#@j/l!#4r~!#4rN!#3=~!#3=`u!#3=%m!#3=0ifefa!#3=%]!#M-1!#3=>]O2SQm!#3=$Z!#3=5X!s?&SQn!#3@5m!s],!#3=7>!#3=%=!#3=m^O4SQoO!#Bg&!#3:%Y!s5,Q7|Q!sG/!#34;!AgqS:^!#@Y?^!#@Y;^!#>i$lp+06h!#3$9^!#@Y;!sd&L!~z:!sE&dp!&nx,5!t0<6!si>@p+06`!~qD^!#@Y18!#@Y:8!#@Y&4!~h4_!~h4_!#@Y~!#@YW!#@QnX!#@Q9!|5$KO5QP!s0$M!#@Q$QQ!KV2'!#41~!#41Yw!#41%o!#410kfgfc!#41%_!@YV+!Al9$!#41=_O2SQp!#41$\!#415Z!s?+!#4-3p!sA+SQq!#418@!#41%?!#41m`O4SQ!%?R%\O2SQs!#44%[!s8+t!#47&!sM/u!#4:<!sy$v!#4=Q!AeE%SQw!#4@9!s|$x!#4C9!sC$yp+06np+06!AXj9!sM%z!#4I9!sC${p+06!AXs9!sH%|p!#i;&!~v$!AY#9!sR%}!#4R9!sC$~p!#hz&b!#4UC`O5SR0!#4X/:O3SR1!#4[8:O3O3SR2p+066!#4^3a!#4^3a!#@H-R3!#4a~!#4aF!#3+~!#3+Wx!#3+%p!#3+0lfhfd!#3+%`!#LP2!#3+=`O2SR4!#3+$]!#3+5[!s?+!#3+2R4!sZ,!#3%7A!#3%%@!#3%TKo!t&&!~_&\!s5,Q7|QKnO!#BD&!~Y=!Ad3S:a!#?m?!Ad3;!t8$!9N2'!~M:!Ad9;!sd'O!~G:!sE&gp!&ha,5!t0<6!si>Cp+06c!~>Da!#?m1;!#?m:;!#?m&7!~54b!~54b!#?m~!#?mO!#?en!+;+9!#{D$!+;+'!$XX$O!$@/&:p+0:UQ!Kkb'!#3b~!#3bPz!#3b%r!#3b0nfjff!#3b%!B9t&!#fR'!#3b=bO2SR5!um%_!#3b5]!s?&SR6!#3e55!s]+SR7!#3h8C!#3h%B!#?kmcO4SR!03w$!tj%!4|6%:^!s8+:!#45%!sM0;!#48<!sy$<!#4;Q!Aak%SR=!#4>9!s|$>!#4A9!sC$?!-j8'!AUI9!sM%@!#4G9!sC$Ap+06!AUR9!sH%Bp!#gt&!&fN&5!sR<C!#4P9!sC$Dp!#g[&e!#4SCcO5SRE!#4V/=O3SRF!#4Y8=!#?k$Gp+069!#4\3d!#4\3d!#?k/H!#4_~!#4_>!~v~!~vP{!~v&s!~v1ofkfg!~v&c!#Kb2!~v>cO2SRI!~v%`!~v$?!~v0^!s?+!~s4I!sZ,!~p8D!~p&C!~pndO4SR!&6<%`!#?y'_!s5,!~j$!sG-!~g<!2uNS:!2uN?:!2uN;!t8$!-/x&!2uN9:!2uN;!sd&6!2uN9!sE'!%ql+!2uN9:!2uN;!si'Fp+06f!~LD!2u716!2u7:6!2u7&6:!~C4e!~C4e!#?y~!#?yG!#?qn`!#?q9Wp+0:SO5QP}p+0:!'r#$:YQ!L%-'!#3d~!#3dG}!#3d%u!#3d0qfmfi!#3d%!B5l&!#eU'!#3d=eO2SRK!#3d$bO2O2fA!#3d/`!s?&SRL!#3g5K!s]+SRM!#3j8F!#3j%E!#LFUv!tK+!4CD%:a!s8+O!#LL&uO!#Au+P!#3T<fO4SRQ!#3WQf!#?=&RQKw!#3C9!t#$Sp+074p+070!#3F9!sM$T!#3I9!sC$Up+06T!#3L9!sH$Vp!#f>&!&a%&5!sR<W!#3R9!sC$Xp!#e}&h!#3UCfO5SRY!#3X/@O3SRZ!#3[8@!#>{$[p+06<!#3^3g!#3^3g!#>{/\!#3a~!#3a6!~+~!~+G~!~+&v!~+1rfnfj!~+&f!#Jd2!~+>fO2SR]!~+%!Loh$B!~+0a!s?&SR^!~+6]!s],>!~%7G!~%&F!#>mmgO4SR_O!#@x&!~E&b!s5,Q7|Q!sG/!~?<g!#>mSg!#>m?g!#>m;g!#>m$5p+07!1:-9!sd%3!sd=6U!~G:!sE&mp!&^\,5!t0<6!si>Ip+06i!~>Dg!#>m1A!#>m:A!#>m&=!~54h!~54h!#>m~!#>m?!#>en!'wE9!#`v$WO5QQ!$+U%:p+0:]Q!L=R'!#3V~!#3V=p+01A!#3Y%x!#3Y0tfpfl!#3Y%!B1-&!#c}'!#3Y=hO2SR`!#3Y$!x<$fD!#3Y/c!s?+!#3V3`!sA+SRaf@!#3Y6I!#3Y%H!#3YmiO4SRbO!#@m+!3:;%:d!s8+d!#3_&!sM/e!#3b<!sy$f!#3eQi!#>{&g!#3h9!s|$h!#3k9!sC$ip!9R`'!#3n9!sM$j!#3q9!sC$kp+06W!#3t9!sH$lp!#ef&Sp!#e2$5!sR<!+WK9!sC%np!#eM&k!#3}CiO5SR!+WS/6CO3SR!+WS86C!#?=$qp+06?!#4-3j!#4-3j!#?=/r!#41~!#41-!~T~!~TAB!~T&y!~T1ufqfm!~T&i!#J72!~T>iO2SR!&,l%f!~T$E!~T0d!s?&SR!&,l5Rs!s],A!~T&=!~T/J!~T&I!~TnjO4SR!#J&%f!#?/'e!s5,!~N$!sG-!~K<j!#?/Sj!#?/?j!#?/;j!#?/$8p+074!~?:j!#?/;!sd%6X!~9:!t'&0p!&Yv,5!t0<6!t0>Lp+06l!~0Dj!#?/1D!#?/:D!#?/&@!~#4k!~#4k!#?/~!#?/7!#?#nh!#?#9_p!$Md%!|]%Y!s5%!#yN%:p+0:aQ!LRD'!#3T~!#3T8D!#3T%{!#3T0wfsfo!#3T%kfg!#cM0!#3T=kO2SRv!uU%h!~u$G!#3T/f!s?+!#3Q3v!sA+SRwfC!#3T%?!#3T-L!#3T%K!#3TmlO4SRxO!#A8+y!#3W%g!s8+z!#3Z&!sM/{!#3]<!sy$|!#3`Ql!#?&&}!#3c9!s|$~!#3f9lO4SS0p+07:p+076!#3i9!sM$!=fJ9!sC%2p+06Z!#3o9!sH$3!#do'!&Wf&5!sR<!#3u:!sC$5p!#dV&n!#3xClO5SS6!#3{/FO3SS7!#3~8FO3O3SS8p+06B!#4%3m!#4%3m!#?&-S9!#4+~3~!#>z;!~C|E!~C&|!~C1xftfp!~C&l!#JI2!~C>lO2SS!&%m%i!~C$H!~C0g!s?+!~C3S:!sZ,D!~@&@f<!~@,M!~@&L!~@nmO4SS;O!#@|&!~=&h!s5,Q7|Q!sG/!~7<m!#>nSm!#>n?m!#>n;m!#=i$;p+077!~':m!#>n;!sd%6[!}}:!t'&3p!&UD,5!t0<6!t0>Op+06o!}tDm!#>n1G!#>n:G!#>n&C!}k4n!}k4n!#>n~!#>n/!#>fn!'nj9!#Sd$_O5QR6p+0:!'n^$:!77a%!Lf]%!#37~!#37/!/xB%f~!#370zfvfr!#37%nfj!#c70!#37=nO2SS<!#37$k!~[$J!#37/i!s?&SS=!#3:5<!s]+SS>fF!#3=%!D4V$!#3=%O!#3=%N!#3=moO4SS?O!#@e'S!1zZ%:j!s8+A!#3C&!sM/B!#3F<!sy$C!#3IQ!?5p$1SSD!#3L9!s|$E!#3O9!sC$Fp!95<&9!#3R9!sM$G!#3U9!sC$Hp+06]!#3X9!sH$I!#dY&!&S''5!sR<J!#3^9!sC$Kp!#d@%71!#3aCoO5SSL!#3d/IO3SSM!#3g8I!#>W$Np+06E!#3j2;0!#3j2!s8&!#>W&O!#3mz!~5~!~5/H!~5%p+01@!~81{fwfs!~8&!#Ih3!~8>oO2SSP!~8%l!~8$K!~80j!s?+!~54P!sZ,G!~2&!CkJ$!~2&P!~2&O!~2m;0O4SS!'\<%l!#>I'k!s5,!~+$!sG-!~%;;!HmVS;0!#>I>;0!#>I:!t8$+07>p+07:!}u9!sd%3!sd=6^!}o9!t''6p!&Pd,5!t0<6!t0>Rp+072!}fC;0!#>I1J!#>I:J!#>I&F!}]41!}]41!#>I~!}Z$!#>Am;!'hZ9!#G^$cO5QR^p+0:!'hN$:!7B`%!LzZ%!#3%~p+01J!#3%+B!#3%0}fyfu!#3%%!BC0&!#bC'!#3%<;1O2SS!,K>$:n!~M$M!#3%/l!s?&SSS!#3+5R!s]+SSTfI!#3/%!D/4%!#3/$R!#3/%Q!#3/m2O4SSUO!#@L+V!#32%m!s8+W!#35&!sM/X!#38<!sy$Y!#3;Q2!#>;&Z!#3>9!s|$[!#3A9!sC$\p+07@p+07<!#3D9!sM$]!#3G9!sC$^p+06`!#3J9!sH$_p!#ce%!&NN'5!sR<`!#3P9!sC$ap!#cL%74!#3SC2O5SSb!#3V/LO3SSc!#3Y8L!#>;$!$n8$!#3\33!#3\33!#>;/e!#3_r!~#~+01K!~#,C!~#1~fzfv!~#&r!#I>2!~#>!u|$!+TP%o!~#$N!~#0m!s?&SSg!~#6f!s],J!}|&!Ce>&!}|$S!}|&R!}|n3O4SShO!#@8&!}y&n!s5,!}v$!sG-!}s<!HbsS;3!#>,?3!#>,;3!#=$$Ap+07!;Iq9!sd%3!sd=6a!}a:!t'&9p!&L/,5!t0<6!t0>Up+075!}XD3!#>,1M!#>,:M!#>,&I!}O44!}O44!#>,{!#=}n!'bM9!#EE$!'bM'!#tg$!&'V%!'bM$:!7Qs%!M6G%!#3#yM!#3#+E!#3#/p+01Af|fx!#3&%t!B`f'!#aU%!#3&=4O2SSi!uC$;1!~K$P!#3&/o!s?+!#3#3i!sA+SSjfL!#3&%!D%Z%!#3&$U!#3&%T!#3&m5O4SSkO!#@9+l!#3,$;0!s8+m!#30&!sM/n!#33<!sy$!0Y>Q;5!#>$&!0Y>9!s|%!0Y>9!sC%rp!9b9'!#3?9!sM$!0Y>9!sC%tp+06c!#3E9!sH$up!#bw%!&J$'5!sR<!0Y>9!sC%wp!#b^%77!#3NC5O5SS!0Y#/6OO3SS!0Y#86O!#>$$zp+06K!#3W36!#3W36!#>$/{!#3Zj!}nxN!}n,F!}n4Bf}fy!}n&u!#Hu2!}n>5O2SS|!}n%!uq$!#II'!}n$!{s%!v;$!%v65S|!s],!,ro%!C_L'!}n$V!}n&UQ1|f9!}n3!}b%9Q1\QNaO4SS~Q!+}$'9!+}$,T0!sT0!~8D6O4ST!-U4$;2!#><&;!s5-Q7|Q!sG/!~/<!HXlS;6!#><?!HXl;!t8$+07Dp+07!HIx9;!HXr;!sd&6d!}u:!t'&<p!&H-,5!t0<6!t0>Xp+078!}lD6!#><1P!#><:P!#><&L!}c47!-|4&!}c+!s8%!+}$$9O2ST2!#>Fl!#>>n!'\~9:op+0:kO5QS=p+0:!'\r$;!7c$%!MJ5%!#39pP!#39+H!#393Dp!BWd$!#3<%w!BgY'!#a8%!#3<=7O2ST!&~t$;4!~]$S!#3</!s?,!#392T3!sA+ST4fO!#3<%!%6<%!#3<$X!#3<%WQ1|f;!#3<8;!#3<'T5!#3<+;!#3<-6!sT0!#3<C8O4ST7O!#@\'T!6}n%;!u$'ST9!#3B&!sM/:!#3E<!sy$;!#3HQ!BFD$1ST<!#3K9!s|$=!#3N9!sC$>p+07Fp+07!HDJ9!sM%?!#3T9!sC$@p+06f!#3W9!sH$Ap!#b|%!&FV'5!sR<B!#3]9!sC$Cp!#bc%7:!#3`C8O5STD!#3c/RO3STE!#3f8RO3O3STFp+06N!#3i39f;!#3i1!s8%!#3i$;O2STG!#3if!~1oQ!~1,I!~14E!#I9%!~1&x!#I92!~1>8O2ST!+'2$;5!~1$T!~103!s?+!~14H!sZ,P!~-&!CZK&!~-$Y!~-&XQ1|f<!~-9<!,=Io8!,=I2O4STI!#3-+<!#3--J!tT0!#3-C9O4ST!3<Z$;5!#?D'4!s5,Q7|Q!sG/!~}<!HP7S;9!#?D?9!#?D;9!#>?$Gp+07!HAQ9!sd%3!sd=6g!~k:!t'&?p!&Ef,5!t0<6!t0>[p+07;!~bD9!#?D1S!#?D:S!#?D&O!~Y4:!/3c&!~Y+!s8%!~Y%<O2STL!~Ye!#?<n!'Xz9!}O$:oO5QSgp+0;!'Xn$;!MRo&P!#?<-!#4$`S!#4$+K!#4$3Gp+01Cf~!#4$%zfv!#bA0!#4$=:O2STM!#4$$!2iL$V!#4$/5!s?&STN!#4'5M!s]+STOfR!#4-%!%5b%!#4-$[!#4-%ZQ1|f>!#4-8>!#4-o:!#4-6P!#4-+>!#4--Q!tT0!#4-C;O4STRO!#Bf+S!#41%6!s8+T!#44&!sM/U!#47<!sy$V!#4:Q;!#@6&W!#4=9!s|$X!#4@9!sC$Yp!9Lx&!H==9!sM%Z!#4F9!sC$[p+06i!#4I9!sH$\p!#e,%!&E6'5!sR<]!#4O9!sC$^p!#dl%7=!#4RC;O5ST_!#4U/UO3ST`!#4X8U!#@6$ap+06Q!#4[3<f>!#4[1!s8%!#4[$>O2STb!#4[^!~{fT!~{,L!~{4H!#K5+!~~&{!#K52!~~>;O2ST!+e1$;!,C3$W!~~06!s?+!~{4c!sZ,S!~x&!%5d%!~x%!,Cg%:[Q1|f?!~x9?!~xp!Ede%!~x1d!~x,?!~x/e!tT0!~xD<O4ST!&w{$;!,E1';7!s5,!~r$!sG-!~o<!,E1S;!,E1?;!,E1;!t8$+07Jp+07!,E19;!,E1;!sd&6!,E19!t''Bp!&DI,5!t0<6!t0>^p+07!,E1C;!,E116!,E1:6!,E1&6!,E13;=f?!~K2!s8%!~K%?O2STg!~K]!#?xn!'Uy9!z0%!'Uy'!#__$!#V'%!'Uy$;!MXk&T!%5GR!#3~3V!#3~+N!#3~3Jp+01Fp!$-Q$hQ1o!$-J$!#dM-!#3~==O2ST!,Bx$;:O2O2fY!#3~/8!s?&STi!#4%5h!s]+STjfU!#4+%!C\o&Op+0:^!#4+%]Q1|fA!#4+8A!#4+o!EaS%!#4+0k!#4++A!#4+-l!tT0!#4+C>O4ST!,4T$!v4%!,4{%;9!s8+!,4{&!sM0!,4{<!sy%!,4{Q;>!#?~&!,4{9!s|%!,4{9!sC%tp+07Lp+07!H6B9!sM%!,4{9!sC%vp+06l!#4G9!sH$wp!#fo%!&Ct'5!sR<!,4{9!sC%yp!#fV%7@!#4PC>O5ST!,4{/6XO3ST!,4{86X!#?~$|p+06T!#4Y3?fA!#4Y1!s8%!#4Y$AO2ST}!#4YV!~m]W!~m,O!~m4K!#Ko+!~m&~!#Ko2!~m>>O2ST~!~m%!,?H$Z!~m09!s?&SU0!~m6~!s],V!~j&!%6j%!~j%!,?E%:^Q1|fB!~j9B!~jp!E`<%!~j0U1!~j,B!~j-U2!tT0!~jD?O4SU3O!#CE&!~g&:!s5,Q7|Q!sG/!~a<!HAkS;?!#?p?!HAk;!t8$!9\8&!,@R9;!HAq;!sd&6!,@L9!t''!|~$!&C/&5!t0<6!t0>ap+07!,@CC;?!#?p1Y!#?p:Y!#?p&!,@:3;@fB!~=2!s8%!~=%BO2SU4!~=U!#?hn!'S/9;;p+0;7O5QTNp+0;!'R{$;!M`V&X!#?\I!#3d3Y!#3d+Q!#3d3Mp!Nb%'!#3d$p!$/u&!#e\-!#3g=@O2SU!%et$;=O2O2f\!#3g/;!s?+!#3d2U5!sA+SU6fX!#3g%!Cjj&Op+0:a!#3g%`Q1|fD!#3g8D!#3go!E]5%!#3g07!#3g+D!#3g-8!tT0!#3gCAO4SU!'|Q$;=O2SU!84I%;<!s8+;!#3m&!sM/<!#3p<!sy$=!#3sQA!#?S%U>!#3v9!s|$?!#3y9!sC$@p!9}3'!#3|9!sM$A!#4#9!sC$Bp+06o!#4&9!sH$Cp!#f~%!&B]'5!sR<D!#409!sC$Ep!#fe%7C!#43CAO5SUF!#46/[O3SUG!#498[O3O3SUHp+06W!#4<3BfD!#4<1!s8%!#4<$DO2SUI!#4<N!~\TZ!~\,R!~\4Np!#K6'!~\,B!#K62!~\>AO2SUJ!~\%!,:E$]!~\0<!s?&SUK!~_6J!s],Y!~\&!Coq&!~\$!,:B%:aQ1|fE!~\9E!~\p!F,`&!~\0L!~\,E!~\/M!tT0!~\DBO4SUNO!#Bu&!~Y&=!s5,!~V$!sG-!~S<!H:ES;B!#?E?!H:E;!t8$+07Pp+07!,;O9;!H:K;!sd'!,;I9!sE'!|H$!&As&5!t0<6!si=6dp+07!,;@C;B!#?E1\!#?E:\!#?E&!,;73;CfE!~/2!s8%!~/%EO2SUO!~/M!#?=n!'P79;?p!#fX$QU0p+0;!'P7$;!Mij&\!#?=@!#3V3\!#3V+T!#3V3Pp!No1&H!#3V+!$1$&!#dk-!#3Y=CO2SU!$k&$;@!~z$_!#3Y/>!s?+!#3V3P!sA+SUQf[!#3Y%!Crh&Op+0:d!#3Y%cQ1|fG!#3Y8G!#3Yo!EXx%!#3Y0R!#3Y+G!#3Y-S!tT0!#3YCDO4SUTO!#Bg+U!#3\%?!s8+V!#3_&!sM/W!#3b<!sy$X!#3eQ!3y%%SUY!#3h9!s|$!BY#9!sC%[p+07Rp+07!3yI9!sM%\!#3q9!sC$]p+07!3yO9!sH%^p!#f5%!&AL'5!sR<_!#3z9!sC$`p!#et%7F!#3}CDO5SUa!#4$/^O3SUb!#4'8^!#?7$cp+06Z!#4-3EfG!#4-1!s8%!#4-$GO2SUd!#4-F!~NK]!~N,U!~N4Qp!#Ja'!~N,!$1E&!#Ja-!~N>DO2SUe!~N%!,5E$`!~N0?!s?+!~N4e!sZ,\!~K&!%75%!~K%!,5B%:dQ1|fH!~K9H!~Kp!F$m'!~K/f!~K,H!~K/g!tT0!~KDEO4SU!$`L$;A!#>~'@!s5,!~E$!sG-!~B<!H39S;E!#>~?E!#>~;E!#=y$Sp+07!,6O9!sd%3!sd>!,6I9!sE'Kp!&A+,5!t0<6!si=6gp+07!,6@C;E!#>~1_!#>~:_!#>~&!,673;FfH!}v2!s8%!}v%HO2SUi!}vE!#>vn!'MQ9;Cp!#Z0%!}>%=!s5%!}^&:!v-$!#?&%`!#?&7!#3Q3_!#3Q+W!#3Q3Sp!K?\&K!#3Q+!$0n&!#cw-!#3Q=FO2SU!,|=$;C!~u$b!#3Q/A!s?&SU!,|=5Uj!s]+SUlf!2A3%!%7U&!#3W$g!#3W%fQ1|fJ!#3W8J!#3WoF!FE8'!#3W,m!#3W+J!#3W-n!tT0!#3WCGO4SU!&dy$!v4%p!#3Z%B!s8+q!#3]&!sM/r!#3`<!sy$s!#3cQG!#>|&t!#3f9!s|$u!#3i9!sC$vp!9rf&!Gy@9!sM%w!#3o9!sC$xp+075!#3r9!sH$yp!#eA&1p!#de$5!sR<z!#3x9!sC${p!#e$%7I!#3{CGO5SU|!#3~/aO3SU}!#4%8a!#>|$~p+06]!#4+3HfJ!#4+1!s8%!#4+$JO2SV0!#4+>!~@B`!~@,X!~@4Tp!#J@'!~@,!$03,!#J@-!~C>GO2SV1!~C%!,0W$c!~C0B!s?+!~@3V1!sZ,_!~=&!%7Z%!~=%!,0T%:gQ1|fK!~=9K!~=pG!#J=,!~='V2!~=,K!~=-V!tT1!~=DHO4SV!,k,$;D!#>n'C!s5,Q7|Q!sG/!~4<!H+<S!BVf$!#>n;!H+<;!t8$+07Vp+07!,1a9;!H+B;!sd'!,1[9!sE'Np!&?y,5!t0<6!si=6jp+07!,1RC;H!#>n1b!#>n:b!#>n&!,1I3;IfK!}h2!s8%!}h%KO2SV5!}h=!#>fn!'Jz9;Gp+0;CO5QUkp+0;!'Jn$;!N#e&d!#>Z-!#373b!#37+Z!#373Vp!OE='!#37+!$/D,!#c--!#37=IO2SV6!#37$F!~[$e!#37/D!s?&SV7!#3:56!s]+SV8fa!#3=%!%7n%!#3=$j!#3=%iQ1|fM!#3=8M!#3=oI!F@/+!#3=+9!#3=+M!#3=-:!tT0!#3=CJO4SV!%Z}$!v4%<!#3@%E!s8+=!#3C&!sM/!/jp<!sy%!/jpQ;J!#>T%V!/jp9!s|%!/jp9!sC%Bp+07Xp+07!Gr49!sM%!/jp9!sC%Dp+07!Gr=9!sH%Ep!#dP&!#ct&5!sR<!/jp9!sC%Gp!#d7%7L!#3aCJO5SV!/jp/6dO3SV!/jp86dO3O3SV!s2$`!#3j3KfM!#3j1!s8%!#3j$MO2SVK!#3j6!~29c!~2,[!~24Wp!#Ib'!~2,!$-a,!#Ib-!~2>JO2SVL!~2%!,'c$f!~20E!s?&SVM!~26L!s],b!~/&!%7v%!~/%!,'`%:jQ1|fN!~/9N!~/pJ!#I_/!~/&N!~/,N!~//O!tT0!~/DKO4SV!+[[$;G!#>F'F!s5,!~%$!sG-!}~<!G|zS;K!#>F?!G|z;!t8$!:'5&!,+m9;!G}$;!sd'!,+g9!sE'Qp!&?R,5!t0<6!si=6mp!;7Q$!}cBK!#>F1e!#>F:e!#>F&!,+U3;LfN!}Z2!s8%!}Z%NO2SVQ!}Z5!#>>n!'H69;K!yN%5QVMp+0;!'H6$;!N3Y&h!$_q&!#3%-e!#3%+]!#3%3Yp+0!uX$1Q!#3%+!$,~,p!#b=0!#3+=LO2SV!%Mb$;I!~M$h!#3+/G!s?+!#3%3R!sA+SVSfd!#3+%!%7x%!#3+$m!#3+%lQ1|fP!#3+8P!#3+oL!HxS,4!#3+&T!#3++P!#3+-U!tT0!#3+CMO4SV!/sj$!#Ah$!/t9%;H!s8+!/t9&!sM0!/t9<!sy%!/t9Q;M!#>5&!/t99!s|%!/t99!sC%]p!:H1'!#3A9!sM$!/t99!sC%_p+07!GkN9!sH%`p!#c_&!&?-&5!sR<!/t99!sC%bp!#cF%7O!#3PCMO5SV!/t9/6gO3SV!/t986g!#>5$ep+06c!#3Y3NfP!#3Y1!s8%!#3Y$PO2SVf!#3Y-!}y0f!}y,^!}y4!O`d$p!$,J$!}y'!$,C,p!#I50!}y>MO2SV!%Cu$;!+~r$i!}y0H!s?&SVh!}|6g!s],e!}y&!%8'%!}y%!+~o%:mQ1|fQ!}y9Q!}ypM!#I20!}y%i!}y,Q!}y/j!tT0!}yDNO4SV!%BS%J!#>#'I!s5,!}s$!sG-!}p<!Gu}S;N!#>#?!Gu};!t8$+07\p+07!,#|9;!Gv';!sd'!,#v9!sE'Tp!&>J,5!t0<6!si>0p+07!,#mC;N!#>#1h!#>#:h!#>#&!,#d3;OfQ!}L2!s8%!}L%QO2SVl!}J/!#=wl!'E\9;Op!#@R%!}%%!yg$!&iP$;!'Eh$;!N@O&l!#>'$!#3&&h!#3&+`!#3&3\p!Ojl&T!#3&+!$+o,p!#aO3!#3,=OO2SV!'Q_$;L!~N$k!#3,/J!s?+!#3&3m!sA+SVnfg!#3,%!%7t%O!ur$0!#3,%oQ1|f!2tt/Q5=Q!#Wk-a!u]4]p!#@a'!u],!#{~,p!#@a3!u]>PO2SVo!wA'2O2!#A5'!u]%K!s?+!u]4o!sZ,h!uZ&!%/E%!uZ%!+r&%;0Q1|f!0Cm-Vp!uX$`!/JK&;W!/JK$;Vp+0;UO2QN@p!OQg$!#4]+V!#63o!'q0+>f:f6!#63$q!#63+V!#63-r!tT0!#63CSO4SVsO!y\,t!#66%N!s8+u!#69&!sM/v!#6<<!sy$w!#6?Q!3+G&Vx!#6B9!s|$y!#6E9!sC$zp!:5s&!3+G9!sM%{!#6K9!sC$|p+07!3+G9!sH%}p!#NW&!&%Y&5!sR<~!#6T9SO4SW0p!#N>&U!#6WCSO5SW1!#6Z/mO3SW2!#6]8!3+0$W3p+06i!#6`3TfV!#6`1!s8%!#6`$VO2SW!$U8'SW5!#6cp]!#6c9!|i$P!#6c'!z<$!$:d%R!#6c$!L@2%21O:SW!4xX%i4A3HA1pB114Ai4B3ms!/CG$B!}h/V!}h&!ub%O!3G}&V!'S]$1n!}p/U!}ppQ!#A#0!}p$W!$Rl,U!}p-W8!tT0!}pDRO4SW!$RE%NO2SW!$Rl&M!s8+!$Rl&!sM0!$Rl=!sy$!$RlR!+qq%SW!$Rl:!s|$!$Rl:!sC$@p+07`p+07!+qz9!sM%!$Rl:!sC$Bp!%Rc$4!sH<Cp!#d=&<p!#c[$5!sR<!$Rl:!sC$Ep!#cs&!+r1C;RO5SW!$Rl0lO3SW!$Rl9l!}p%H!#A[$!}p3SfU!}p2!s8%!}p%UO2SW!$Rl,Q27QVqQW5QW6f!EHq%fX!{Fp!'v~-<f8!{F%J!{F,Y!{F/K!{F,Y!{FFVO4SWL!zw%RO2SW!8K%%;Q!s8+N!{F'!sM/O!{F=!sy$P!{FR!03^&WQ!{F:!s|$R!{F:!sC$Sp+07d!{K$!{F:!sM$!''L9!sC%Up+07!03^9!sH%Vp!#Jh&!%}V&5!sR<!''L9!sC%!%ZN$!|<$!{FDVO5SW!''L/70O3SW!''L87!03^$W[!{R%!{F3WfY!{F2!s8%!{F%YO2SW\!{D/!y{%Z!y{/]!y{,Z!y{FWO4SW^!yT%S!#PB'R!s5,!yu$!sG-!yr<!GGFS;W!#PB?!GGF;!t8$!:Gu&!+XF9;!GGL;!sd'!+X@9!sE']p!%yL,5!t0<6!si>9p!;7k$!yWBW!#PB071!#PB971!#PB&!+X-3;XfZ!yN2!s8%!yN%ZO2SW!<L}'!#@Yla!#@Y9Xp+0;T!#@Y'!yc$T!#@Y$V!#@Y$!LVG%!NWi%!{+%\!{+/`!{+,]!{+FZO4SWa!zc%V!{++U!s5,!{+$!sG-!{+<!G2~S;Z!{+@!G2~;!t8$+07hp+07!+F29;!G3+;!sd'!+F+9!sE'`p!%j<,5!t0<6!si><p+07!+E{C;Z!{+24!{+;4!{+&7!+Er3;[f]!{+2!s8%!{+%]O2SWb!#5R+!y4%^!y4F[O4SW!3cH$;WO2SWd!y7&V!s8+e!y:'!sM/f!y==!sy$!0X?Q;!+@9%SW!0X?9!s|%!0X?9!sC%jp!:PG&!+@B9!sM%!0X?9!sC%lp!$~&$4!sH<mp!#PW&!x:$!+@K9!sR%n!yU:!sC$op!#P5&!+@QC;[O5SWp!y[05O3SWq!y^95!#<7$rp+07!+@Z3;\f^!ya2!s8%!ya%^O2SWs!#5ere!#5e9\p+0;X!#5e'!z3$X!#5e$Z!#5e$^!#5e%!N^S%!{?$`!{?F]O4SWt!zp%!0&i'!#6}$!0&i+!sG/!{6<!0&iS;!0&i?;!0&i;!t8$!:]0'!{&:!0&i;!sd'!+:g9!sE'cp!%`E,5!t0<6!si>?p+07!+:^C;!0&i177!#5M:!0&i&7!+:U3;_fa!zj2!s8%!zj%aO2SW!3,M%!s[-`fb!s[2!s8%!s[%bO2SWv!{Eqi!{E:`p+0;\!{E+Z!s5%!{E$^!{E%b!{E&!;,0$!u9+bfd!u92cfe!u9+eO2SWw!ul&!sG'dff!sG+fO2SW!$ogom!uX:d!u]$!uX+^!s5%!uX$b!uX%f!uX&!:xA$!t}+ffh!t}+iO2SWy!44a0!~G$k!~GFhO4SWz!}~%d!~G+c!s5,!~G$!sG-!~G<h!~GTh!~G@h!~G<h!|W$86p+082!~G:h!~G<!sd%7V!~G:!sE&np!$lc,5!t0<6!si>!}T$jf0!~FAh!~F2B!~F;B!~F'>O!19#+9!1:j8;gO4SW{p+02F!19D&fj!x}F!s^$!5kC$;!'NZ';b!s5,!x}$!sG-!x}<!'NZS;!'NZ?;!'NZ;!t8$!:0{&!'NZ9;!'NZ;!sd&7!'NZ9!sE'mp!$7=&!'NZ9;!'NZ;!si'Ip+07iQW{!x~A!'NZ17!'NZ:7!'NZ&7=!x~$+02Xfk!$_t'5!5`<$;op+0;np+0;mp+0;jfk!#499hp!~?$5O6!1HE0!477+!6:daHT!4yF,P!5~^7!1a'B7fQHS!46wOp!1Jv,!uN01O!4xY$IbO3SW}!s6%QLo!#us$!2rd$f4O!4797!1J<-f0p+0;!#vG,iO2SW~!s6,hO2SX0p,2Bfp!&%f$!1_R%!t@%!#w/3gO2SX1!|z%!sC'X0O2SX2p+0!CjZ$!3rt+!sH'W!%Lw%fO!1U}$!#kh'<0!#kh%!xw%O!44g/p!P+Y$!#yN0!P6Q%p+01o!#yN+kp+01gp+01cp+0!3'=$[p!$G]0p!$jA$e!5_s&X!sk$!'8F/;e!uZ+4!#yA4!u{+jO2SX5!sQ+!$S%$1!'8Y&!$HW%!#yT$K!#yT%JQ1|fn!#|0,2p+02H!483$25fHQX2!47{1;o!v:&!|-%!v:5:!v:46p!PZd%1n!v:,jp!PcI'p!Pj4'p!$U}0p!&ei$!u`$X2!uF%F!v80d!x-&!v55W~!sA+p!%^z$!u}$!$4S%!u}%!'H-%;IQ1|fm!u}3GO5!~18!1keD!4pG,J5!}&OSX7!||30QLoO3QW}!|a;SX8!|^%h!xy,kO2SX9Q!x|%:!1hx'!|L%W~QX6!{v/X9!se$!{l42!xX%<1!{y$!xX5=!xX49p!P/k&1!xX,mp+01ip+01ep+0!sy$!$&e-p!$&_'!x'+!}w&9!x''I!xb0gp!#38%X:!xe+!|D%E!xS%p!$'E+!xV%!'5n%;LQ1|fp!xV3J!{U+1QX5!{U2<1!u{&!w%$o!u{5<!u{48p!P^=&0!u{,lp!PfV&!$0N$p!$0A0p!$jj,!u{15!u{'!'8t/;f!wy&!{_2X!%N9$1D!v$,!$0~%!v$%!'D2%;KQ1|fo!v$3IO5p+0<!s'$4p+0<3!xu$!xr,!#;M9m!wX%!z+$ofp!z@$QX:!';]2p!OqZ&!y=-p!y7Op!$0p6p!#yY&Lp!On:%!$2}$Ip!$?6&Gf4f!$c\$p+0;Bf0!1e%>!2neT!1a3V!5[J%e!3F8A4!5@|L!4qZ$!8Yz%e!5SI-!#4/L31SX;!v%,!1aA$1f0!1vO%!3X]$2>!1vC$O!1v'931SX<f0!1`/$;!@J&$!y;+kp+02T!#4?&i4C!67+$!2nr$4Ci4D!s7&2!s7$D!s=%Q!#?k/!52D=rO3Q!5Xj+Ir!51[-!5>-j!1h]&!50YJ!5=N,!t0F7e!4Sv+HPO3!t;2O!5=@v1O2f3O3QI}!s<,2Q2>!5Wj$O2f5O3!1fsJ!5=8/;m!4q<-;jp!#:D0!2&g$!%[Y$<!6NN'+02\fpf;!#4A$[p+02Zp+0;4Og!x|$!2ue$D!s2/i4E5Hinv1!s;$EpB2!22l&!23+%!{'%!Ma>6!v;$!19;$T!sLHQ!sL'!24R%!sL4i4F3ST!$1m$F!sy+!sS<G3FR!sS%G!t$C!sL$Ap+01if0p+01dO7!s@%!tbEH3k!0So$4H!tb7!962$!sS'I3v!0T5$4I!sSEJ3v!0TS$4J!sSEK3v!0Tq$4K!sSEL3v!0U7$4L!sSEM3v!0UU$4M!sSEN2k!uV%N!sREO2k!uU%O!sRCpB013U!sxEP3t6!xa%P!sSEQ3t5!sS%Q!sSER3t4!sS%R!sSES3t!3T6$4S!sSET3x9!sS%T!sSEU3x!tU&!v+FV3x2!sS%V!sSEW3a7!sS%W!sSEX3a!w-&X!sSEY3a!w-&Y!sSEZ3a!uW&Z!sSE[3a!w-&[!sSE\3a!v+&\!sSE]3a1!sS%]!sSE^3a0!sS%^!sSE_3t!tU&_!sSE`3t!tU&`!sSEa3t!tU&a!sSEb4xr!0^'%b!sTA4Ai4c3HMs!s3$!2+M%n21!#7q=4B!sy?213>i4d4HA!QnV$4di4e2c!t[%eOC!sH$!Q1O@M!1v[2!Gt:GhQ1QO1QL~Q!1wQAei4f3Ee!uu%f!20|&M1O1Q!1pJGL~!sw/!1&z$p+09U!#LQ-!4K?uJ~QK0!4YX+!4JZc2g06\DSX=!$>C$l!4Vf~1HQJ!tO$N!0|Y$!4Ne&Hp!4gW&hp!8Q3$!1hT&M6!1e},MNQ!1cQ'!t~~!1M?+!1Ln9N0QN1Q!1Ky$N3QN4QN5Q!1JM/N7Q!1Iq&!1IW4N:Q!1H{0!1~Y7VO4QN<QN=Q!1HF3SX!y@$VOH!1^;/]a!1^;~!1^;+!yp%QM?QM@QMAQ!1pz/MCQ!1pF$ZQMFQ!1o>%QMHQMIQ!1nB%!1Zc2BfOp!5\^%9Y!1UW%N!1UC&Q!1t?$OQM=p+05BQ!1q&$>p!1BN&!Hiu99TO4SX!|e$!1Z7~!1Z79!yV$Up!$J7%6F!1]=$kp+06Hf_p+08df>f6f=p+02lf<f;f2p!#Wk%6Gp$1!#?g$!1ZC>X!1$4%!17|'!{x~!1yn+!1yQ9M;QM<Q!1xV$!y-B!x0'!1v4-!y@,!x@%X?!yH1O!1td1Hf0O5Q!1YA,YQMv!uw~p!{\-!1\h8MxQMyQ!1\?l!{98UO4!1\V@!#Kc$!1T90!#6#~!#6#1!#4E%f0OI!zh/ZQM|Q!1Sr?!tr~!1V,,!1sX8MWQMXQ!1rc$MZQM[QM\Q!1q7/M^Q!1p[&!1pA4MaQ!1oe0!x$8WO4QMcQMdQ!1o03p!1W^%!vQ0[QN?!1O'O!2;?CLV!|I%4QM!2LQ'XQ!1Nx1!wN~!4dh,!#q'+!1>'&T!1<$UYO4SX@O!sm$U!#~u&!1Fr$U!#~u'!sG/!#~u:9Y!#~uR9Y!#~u>9Y!#~u:!t8$!0fb,2!sd<3!sd>!HRm9!sE'!zh$Cp!4`Y$5!t0<6!si>;p+05!HR|9!sd%!$#4=9Y!$#4053!$#495!3Pv$+04o!{t1Y!{t3]!#;1%!3/C%2!1N3/!zr~!1Vl+!1V+9NGQNHQ!1U7$NJQNKQNLQ!1Sc/NNQ!1S/&!1Rm4NQQ!1R90!w78ZO4QNSQNTQ!1Q\91!vL1^QNVQ!1I:F!#3:D]p!1^5%NX!#3:&\Q!1H_'!w@~!2/i,!#34,!,Yi$9W!#34U\O4SX!6_q$!1I'%p!#Ar&X!#34+!sG-!#34;\!#34S\!#34?\!#34;!O@a$!0U='2!sd<3!sd>!HB29!sE'bp+05Fp!2:F$5!t0<6!si>>p+05!HBA9!sd%!#34>\!#3416!#34:6!#34%52!{f1\f3!{f1a!#34%`p!3@q%!1HC~!1HC|!s/Y!+f~x!0bc&!0SU1PfOfNQ1h!RcG+!R_V4f?QNlf>Q1w!L1n%!+%n&9!&3O%g06_EO2SXBp!0p%UNnQNoQ!0o4$NqQNrQNsQ!0m`/NuQ!0m+&!0lj4NxQ!0l60!{'7:?O4QNzQN{Q!0kY-!0k-~!0k-8i4g3x!#ab%!;E0%42O2i4h2!9OA$4hO2i4i2!9O]$4iO2i4j2!9Oy$4!JT/%43O2i4k2!9PS$4!Jrq%!/|<dO2i4l2!NW5$4!K:e%!11o6!s-$@!#:8bd!#3c&2>p!1Y#&ZO2!#:D&`Q!1@x~!1@xx!s/Y!~OyY!~O`!$;c3:@O2p+0:!&W9$!~k7aQ!~^%`Q!+5[lAO4SX!1zg$:=!#>2&!0`:$=!#>2+!sG-!#>2::A!#>2R!FOR$!#>2::A!#>2:!t8$!Bt2'!#>28!sd%3!sd=5!&Tt9!t''Gp!1`L,5!t0<6!t0>cp+06!K]89!sd%!#>2=:A!#>21[!#>2:[!#>2&!&Ty3:B!+B13B!+Yy~!+Yy7!s-&!,1q&!#79,!s-$!J#u%4!JEb%!#7#-!s-$!#6ym!s-$!#6s=!#3pf!s/~!s/a!#5Yx!0_V9!#5YIO3!#5=7b!#5=%!0lVRO5QO6Q!0ka$O8QO9QO:Q!0j5/O<Q!0iY&!0i?4O?Q!0hc0!}n8BO4QOAQOBQ!0h--!0g[~!0g[=!|[~!|[a!#@Ha!$CI79bp+09^O5p+09`!#@d'\!s<%!#@d'dQ!1=G~!1=Go!s/Y!~$y!0[X;!#@[Y!-K_%@!#@[;d!~D&c!#@[mDO4SXDO!#B+&!#@[%?!s5,Q7|Q!sG/!#@[;!7PRS:D!#@[?D!#@[;!7Ny$!/k[$!&VF9:!7Pi;!sd'!&V@9!sE'Jp!Dax'!#@[9!7Pi;!si&5fp+06!7Pi9:!7PiB:!7Pi15!7Pi:5!7Pi&5!&VE3:E!#@[3E!#@[~!#@[~!#@[}!#3hf!s/~!s/X!#5Hx!0\3;!#@JHI!#5+7e!#5+%!0hzROKQOLQ!0h,$ONQOOQOPQ!0fY/ORQ!0e}&!0ec4OUQ!0e/0!}]8EO4QOWQOXQ!0dR-!0d#~!0d#=!|J~!|JY!#@Bwfp+09b!#@B$d!#@B'`!s<%!#@B'hQ!198~!198f!s/Y!}oy!0X5=!#@9WF!#@9$C!#@9;g!~3&f!#@9mGO4SXEO!#Ab&!#@9%B!s5,Q7|Q!sG/!#@9;G!#@9SG!#@9?G!#@9;G!#?4$Up!,o@$2!sd<3!sd>!&WU9!sE'Mp!/iQ%5!&WR9!t0%6!si=5ip+06!KR/9!sd%!#@9>G!#@91a!#@9:a!#@9&!&WZ3:H!#@93H!#@9~!#@9~!#@9u!#3`f!s/~!s/O!#57x!0Xh=!#@$F_!#4s7h!#4s%!0eFROaQObQ!0dQ$OdQOeQOfQ!0b}/OhQ!0bI&!0b/4OkQ!0aS0!}L8HO4QOmQOnQ!0`v-!0`K~!0`K=!|9~!|9Q!#?xwjp+09f!#?x$h!#?x'd!s<%!#?x'lQ!14~~!14~]!s/Y!}^y!0TmA!#?oS!,}p%F!#?o;j!}z&i!#?omJO4SX!-|Y%F!#?o'E!s5,Q7|Q!sG/!#?o;J!#?oSJ!#?o?J!#?o;!%:v$!/fd$!&Xv9!sd%3!sd>!&Xp9!sE'Pp!/g'&!&Xm9!t0%6!si=5lp!D&?$i!sd<!#?o>J!#?o1d!#?o:d!#?o&!&Xu3:K!#?o3K!#?o~!#?o~!#?om!#3Xf!s/~!s/F!#4~x!0UEA!#?^Bu!#4b7k!#4b%!0ajROwQOxQ!0`u$OzQO{QO|Q!0_I/O~Q!0^m&!0^S4P2Q!0]w0!};8KO4QP4QP5Q!0]B-!0\o~!0\o=!|$~!|$I!#?Vwn!xk$!#?V$l!#?V'h!s<%!#?V&:0Q!10o~!10oT!s/Y!}My!0QJA!#?MS!&hS$:I!#?M;m!}i&l!#?MmMO4SX!1[~%I!#?M'H!s5,Q7|Q!sG/!#?M;M!#?MSM!#?M?M!#?M;M!#>H$[p!,pD$2!sd<3!sd>!&Z09!sE'Sp!/dl&!&Z,9!t0%6!si=5op+06!KFg9!sd%!#?M>M!#?M1g!#?M:g!#?M&!&Z53:N!#?M3N!#?M~!#?M~!#?Me!#3Pf!s/~!s/=!#4mx!0QzAfN!#4m?P<!#4Q7n!#4Q%!0^6RP>QP?Q!0]A$PAQPBQPCQ!0[m/PEQ!0[9&!0Zw4PHQ!0ZC0!}&8NO4QPJQPKQ!0Yf-!0Y;~!0Y;=!{o~!{oA!#?4v:2!xk$O5p+0:0!#?4'l!s<%!#?4'4Q!1+c~!1+cK!s/Y!}<y!0M|AfP!#?'Q!-e'%L!#?'::0!}X&o!#?'mPO4SXHO!#@T&!#?'%K!s5,Q7|Q!sG/!#?';!6lhS:!6lh?:!6lh;!t8$!/b3&!6lh9:!6lh;!sd'!6lh9!sE'Vp!E71'!#?'9!6lh;!si'2p+06!6lh9!sd%!#?'>!6le15!6le:5!6le&5f!#?'3Q!#?'3Q!#?'~!#?'~!#?']!#3Hf!s/~!s/4!#4\x!0NWAfQfM!#>r>R!#4@71!#4@$!0ZZSPTQPUQ!0Ye$PWQPXQPYQ!0X9/P[Q!0W]&!0WC4P^Q!0Vg0!|q8QO4QP`QPaQ!0V2-!0U_~!0U_=!{^~!{^9!#>jw6p+0:2!#>j$4!#>j&:0!s<%!#>j'8Q!1$T~!1$TB!s/Y!}'y!0JeA!-mx%!#>aL!,Zq%O!#>a;3!}G&2!#>amSO4SXIO!#@2&!#>a%N!s5,Q7|Q!sG/!#>a;S!#>aSS!#>a?S!#>a;S!#<q$ap!,pO$2!sd<3!sd>!&oh9!sE'Yp!/`%&!&oe9!t0%6!si>5p+06!6u$9:!6u$B:S!#>a1m!#>a:m!#>a&!&om3:T!#>a3T!#>a~!#>a~!#>aU!#3@f!s/~!s/'!#4Kx!0K@A!&iM%!#>P;h!#4/74!#4/%!0W2RPjQPkQ!0V=$PmQPnQPoQ!0Ti/PqQ!0T5&!0Ss4PtQ!0S?0!|`8TO4QPvQPwQ!0Rb-!0R7~!0R7=!{M~!{M1!#>Hw:p+0:6!#>H$8O4QN_!#><&<Q!0|6~!0|69!s/Y!|fy!0GEA!-mA'!#>3JU!#>3$R!#>3;6!}&&5!#>3mVO4SX!/+6%R!#>3'Q!s5,Q7|Q!sG/!#>3;V!#>3SV!#>3?V!#>3;V!#<C$dp!,pG$2!sd<3!sd>!&sc9!sE'\p!/][&!&s`9!t0%6!si>8p+06!%^=9!sd%!#>3>V!'>\10!'>\:0!#>3&!&sh3:W!#>33W!#>3~!#>3~!#>3M!#38f!s/}!#4:x!0GuA!/:C'!#=z9~!#3v77!#3v%!0SVRQ1QQ2Q!0Ra$Q4QQ5QQ6Q!0Q5/Q8Q!0PY&!0P?4Q;Q!0Oc0!|O8WO4QQ=QQ>Q!0O--!0N[~!0N[=!{<~!{<%!#=rw>p!3Z8$p!3Ip%!#U<$8!s<%!#U<'@Q!0x3~!0x30!s/Y!|ay!0CzA!/7@,!#=uH!&lt$!H7J$!|}89!|}&8!#=umYO4SX!,M?$:!%\4'!0E6$!%\4,!sG-!#=u;!%\4S:!%\4?:!%\4;!t8$!BhE'!#=u9!%\4;!sd'!%\49!sE'_p!/[c&!%\49:!%\4;!si';p+06!%\49:!%\4B:!%\416!%\4:6!%\4&5o!#=u3Z!#=u3Z!#=u~!#=u~!#=uE!#30f!s/t!#4%x!0DRA!/9=,!#4%6QE!#3e7:!#3e%!0OzRQGQQHQ!0O,$QJQQKQQLQ!0MY/QNQ!0L}&!0Lc4QQQ!0L/0!|>8ZO4QQSQQTQ!0KR-!0K#~!0K#=!{'|!#=\w!xC$>!#=\$@O4Q!#=P+DQ!0t#~!s/^!|Dy!0@TA!/s#/!#=GF!-xX%X!#=G;<!|`&;!#=Gm\O4SX!'Ho$:!%fG'!/R/$!%fG,!sG-!#=G;!%fGS:!%fG?:!%fG;!t8$!/Xj&!%fG9:!%fG;!sd'!%fG9!sE'bp!EiF'!#=G9!%fG;!si'>p+06!%fG9:!%fGB:!%fG16!%fG:6!%fG&62!#=G3]!#=G3]!#=G~!#=G~!#=G=!#3$f!s/k!#3px!0A/A!/ZU/!#=65[!#3T7=!#3T%!0LFRQ]QQ^Q!0KQ$Q`QQaQQbQ!0I}/QdQ!0II&!0I/4QgQ!0HS0!|,8]O4QQiQQjQ!0Gv-!0GK~!0GK=!zrt!#=-wFp!3:]$p!%BD%O\!#=-&HQ!0odz!s/Y!|3y!0=1A!/pJ1!#<}D!2cU%[!#<};?!|O&>!#<}m_O4SXMO!#>N&!#<}%Z!s5,Q7|Q!sG/!#<};_!#<}S_!#<}?_!#<};_!#;5$mp!,k|$2!sd<3!sd>!Jzi9!sE'ep!/WA&!Jzr9!t0%6!si>Ap+06!Jzx9!sd%!#<}>_!#<}19!#<}:9!#<}&5!#<}3`!#<}3`!#<}~!#<}~!#<}5!~xg!s/b!#3_x!0=dA!0=a1!#<l3q!#3C7@!#3C%!0HjRQsQQtQ!0Gu$QvQQwQQxQ!0FI/QzQ!0Em&!0ES4Q}Q!0Dw0!{t8`O4QR0QR1Q!0DB-!0Co~!0Co=!zal!#<dwJp!2}x$p!%4I%!#iJ$D!s<%!#Rx'LQ!0k^q!s/Y!|-y!0:0A!0:,3!#<gBa!#<g$^!#<g;B!|J&A!#<gmbO4SX!,E5$:^!#<g']!s5,Q7|Q!sG/!#<g;b!#<gSb!#<g%K!-Zp9!sy$!/TC&!Jsq9:b!#<P;!sd%6!Jst9!sE'hp!/Tb&!Js}9!t0%6!si>Dp+06!Jt'9!sd%!#<P>b!#<P1<!#<P:<!#<P&8!#<P3c!#<P3c!#<P~!#<P~!#<P,!~Yg!s/Y!#37x!0:IA!0:F3!#370R7!~s8C!~s&!0E>RR9QR:Q!0DI$R<QR=QR>Q!0Bu/R@Q!0BA&!0B#4RCQ!0AK0!{c8cO4QREQRFQ!0@n-!0@C~!0@C=!zPd!#<7wNp!%:g$p!2[[%P;!#<'&!U>D,!{W~!{W%!s/5!{iy!06NA!06K4!#;zA!2,a%a!#;z;E!|,&D!#;zmeO4SXOO!#=K&!#;z%`!s5,Q7|Q!sG/!#;z;!<E$S:!<E$?:!<E$;!t8$!BeU'!#<99!<E$;!sd&6!<E$9!sE'kp!&9%,5!t0<6!si>Gp+06!<E$9:!<E$B:!<E$16!<E$:6!<E$&6;!#<93f!#<93f!#<9~!#<9~4!#<1~!#<19!#3=x!07_A!07\4!#<$0M!~y8F!~y&!0AbRRNQROQ!0A4$RQQ!0@<$!0?z/RTQ!0?F&!0?+4RWQ!0>P0!{R8fO4QRYQRZQ!0=s-!0=H~!0=H8p!z?`!#;xwRp!2`j$p!$w]%Pe!#;x&!UO{,!{O~!{O%!{X~!+_O%!03aA!03^4!#;rAg!#;r$d!#;r;H!{w&G!#;rmhO4SX!2\k%!'u{'!/`7$!'u{+!sG/!#;r;!'u{S:!'u{?:!'u{;:!'t3%6p!,ao$2!sd<3!sd=6!'u{9!sE'np!&4@,5!t0<6!si>Jp+06j!#3F9h!#;rB!'v;16!'v;:6!'v;&6>!#;r3i!#;r3i!#;r~!#;ry!~cg!#3/~!#3/C!04<A!0494!2Nk/Ra!~k8I!~k&!0>jRRcQRdQ!0=u$RfQRgQRhQ!0<I/RjQ!0;m&!0;S4RmQ!0:w0!{D8iO4QRoQRpQ!0:B-!09o~!09o0p!z1`!#;\wVp!2MA$p!$jv%!#eg$P!s<%!#eg'!UaJ,!{V~!{V~p!00>D!00;4!2IL9!#;_&j!#;_$g!#;_;K!{r&J!#;_mkO4SX!/dT%g!#;_'f!s5,Q7|Q!sG/!#;_;k!#;_Sk!#;_?k!#;_;k!#;_$9p!,^R$2!sd<3!sd=6Y!#;_9!t'&1p!&/f,5!t0<6!t0>Mp+06m!#3A9k!#;_Bk!#;_1E!#;_:E!#;_&A!#;_3l!#;_3l!#;_~!#;_q!~[g!~v~!~v<!00qA!00n4!2HR/Rw!~Z8L!~Z&!0;6RRyQRzQ!0:A$R|QR}QR~Q!08m/S1Q!089&!07w4S4Q!07C0!{38lO4QS6QS7Q!06f-!06;~!06;$p!yx`!#;FwZp!$qC$p!2,S%QD!#;:&!UrC,!{9~!{9y!0+sA!0+p4!2C&9!#;1&!1ZU%j!#;1;N!{U&M!#;1mnO4SX!-|n$:j!#;1'i!s5,Q7|Q!sG/!#;1;!Qz4S:n!#;1?!Qz4;!t8$!+vR,2!sd<3!sd=6\!#;19!t'&!sJ$!&'$&5!t0<6!t0>P!#\_$!~|9!QzLB:n!#;11H!#;1:H!#;1&D!#;13o!#;13o!#;1~!#;1i!~Sg!~e~!~e3!0,KD!0,H4!2B0/S>!~L8O!~L&!07ZRS@QSAQ!06e$SCQSDQSEQ!059/SGQ!04]&!04C4SJQ!03g0!z}8oO4QSLQSMQ!032-!02_|p!yj`!#:sw^p!22I$p!$XH%Qn!#:s&!V&u,!{'~!{'p!0%MD!0%J4!2<W9!#:m%;0!#:m$m!#:m;Q!{G&P!#:ml;1O4SX!33+%m!#:m'l!s5,Q7|Q!sG/!#:m:;!Ql'S;1!#:m>;1!#:m:!t8$!7:S'!#:m8!sd%3!sd=6_!#:m8!t''7p!%~H,5!t0<6!t0>Sp+073!~n9!sd%!#:m=;1!#:m1K!#:m:K!#:m&G!#:m2;2!#:m2!s8&!#:m~!#:m\!~Ng!~W~!~W&!0%}D!0%z4!2;]/ST!~;8R!~;&!03{RSVQSWQ!03-$SYQSZQS[Q!01Z/S]Q!00~&!00d4S`Q!0000!zl82O4QSbQScQ!0/S-!0/$tp!yY`!#:Twbp!1x@$p!$M%%!#bi$\!s<%!#bi'!V;<0!{%~!{%g!/~#G!/}|4!26G9!#:]&3O2p!#:d$!#:]9T!{H&S!#:]m4O4SX!-ZV%0!#:]'o!s5,Q7|Q!sG/!#:];!Q^1S;4!#:]?!Q^1;!t8$!/?d%7>!#:]9!Q^7;!sd&6b!#:]9!t'&:p!%yz,5!t0<6!t0>Vp+076!~o:!Q^IB;4!#:]1N!#:]:N!#:]&J!#:]35!#:]35!#:]~!#:]Y!~I~!~Ie!/~ZG!/~W4!25S/Sj!~,8U!~,&!00JRSlQSmQ!0/U$SoQSpQSqQ!0-%/SsQ!0,M&!0,34SvQ!0+W0!z^85O4QSxQSyQ!0'z-!0'Ol!yKa!#:Gwfp!$SF$p!1Zn%R!:&U&:!VK30!zg~!zg^!/z0J!/z,4!2049!#:5&6!#:5$3!#:5;W!{-&V!#:5m7O4SX!0O,$;3!#:5&;2!s5,Q7|Q!sG/!#:5;!QP4S;7!#:5?7!#:5;7!#90$Ep!,;V$2!sd<3!sd=6e!#:59!t'&=p!%uN,5!t0<6!t0>Yp+07!,$=:7!#:5B7!#:51Q!#:5:Q!#:5&M!#:538!#:538!#:5~!#:5Q!~;~!~;\!/z:J!/z74!2/C/T4!}w8X!}w&W!}wRT8QT9Q!0'-$T;QT<QT=Q!0%Z/T?Q!0$~&!0$d4TBQ!0$00!zP88O4QTDQTEQ!0#S<!ye39!ye~!yeQ!#:Gwjp!1`i$p!$=0%Rt!#:G&!V[60!{%~!{%U!/u;J!/u84!2&b9!#:>&9!#:>$6!#:>;Z!{E&Y!#:>m:O4SX!-:B%!6>Z'!/vO$!6>Z+!sG/!#:>;!6>ZS;!6>Z?;!6>Z;!t8$!/4z%7!6>Z9;!6>Z;!sd&6!6>Z9!t''!~K$!%qY&5!t0<6!t0>\p+07<!~l::!#:>B!6>q16!6>q:6!6>q&6!6>q3;!6>q3!s8&!#3W~!#3WD!~&~!~&S!/tBM!/t?4!2%q/TOf?!}i6[!}i&Z!#:0RSQTTQ!/}$$TVQTWQTXQ!/{T/TZQ!/zx&!/z^4T]Q!/z&0!zB8;O4QT_QT`Q!/yM<!yW3<!yW~!yWI!#:$wnp!1PJ$p!$3D%!#`j$h!s<%!#`j&;!Vj~0!{#~!{#L!/oCM!/o@4!1}49!#:-&!15l$;!62]$A!{C6]!{C&!62\m;=O4SXWO!#;W&!#:-%8!s5,Q7|Q!sG/!#:-;!62\S;!62\?;!62\;!t8$!Bif'!#:-9!62\;!sd&6!62\9!t''Cp!%mj,5!t0<6!t0>_p+07?!~j:=!#:-B!62s16!62s:6!62s&6!62s3;!62s3;!62s~!62sB!}t~!}tJ!/nJM!/nG4!1||/TjfBQ1w!Q90%!}X+^!}X&]!#9uRnQToQ!/vw$TqQTrQTsQ!/uK/TuQ!/to&!/tU4TxQ!/sy0!z18>O4QTzQT{Q!/sD<!yF3?!yF~!yFA!#9mv;2p!$9e$p!14u%SS!#9a&!I>m%!0B<&!zb~!zbB!/iHMp!/iE6!1x09!#9[&!/;'%!6#_$DQ1w!Q/k%!{%+`!{%&!6#^m;@O4SXXO!#;+&!#9[%;!s5,Q7|Q!sG/!#9[;!6#^S;!6#^?;!6#^;!t8$!/&o&!6#^9;!6#^;!sd&6!6#^9!t''Fp!%i~,5!t0<6!t0>bp+07B!~P:@!#9[B!6#u16!6#u:6!6#u&6!6#u3;!6#u3;!6#u~!6#u:!}f~!}fA!/hRMp!/hO6!1wB/U6fEQ1w!Q'p%!}J+!+CU%:!+CURU:QU;Q!/pq$U=QU>QU?Q!/oE/UAQ!/ni&!/nO4UDQ!/ms0!y{8AO4QUFQUGQ!/m><!y83!+?C~!+?C8!#9Ew6p!19p$p!#}-%S}!#9E&!I?W%!0;UB!zT|!/cPMp!/cM9!1rE9!#9?&B!#9?$!5td$GQ1w!/>+%!zs+c!zs&!5tcm;CO4SX!3Hz$;!5tc'!/dd$!5tc+!sG/!#9?;!5tcS;!5tc?;!5tc;!t8$!,mQ,2!sd<3!sd>!5tc9!sE'Ip!%f@,5!t0<6!si=6ep+07E!~B:C!#9?B!5tz16!5tz:6!5tz&6!5tz3;!5tz3;!5tz~!5tz2!}X~!}X8!/bZMp!/bW9!1qZ/UQfHQ1w!-OT%!}<+!+<'%:!+<'RUUQUVQ!/jk$UXQUYQUZQ!/i?/U\Q!/hc&!/hI4U_Q!/gm0!ym8DO4QUaQUbQ!/g8<!y&3!+7q~!+7q0!#9%w:p!1&'$p!#tP%!,d/$4!s<%!#^7'!IA:%!05-9!zR|!/][Mp!/]X9!1lu9!#9+&!6/I$;!5i{$JQ1w!-jX'!zn&f!zn&!5izm;FO4SX!>^9$;!5iz'!/^o$!5iz+!sG/!#9+;!5izS;!5iz?;!5iz;!t8$!-xm&!5iz9;!5iz;!sd'!5iz9!sE'Lp!%bt,5!t0<6!si=6hp+07H!~=:!PfVB;!5j916!5j9:6!5j9&6!5j93;!5j93;!5j9~!5j9&!}G~!}G/!/\bMp!/\_<!1l//UlfKQ1w!/Z<'!}-&!+4h%:!+4hRUpQUqQ!/de$UsQUtQUuQ!/c9/UwQ!/b]&!/bC4UzQ!/ag0!y_8GO4QU|QU}Q!/a2<!xt3!+0V~!+0V$!#8nw>p!#z&$p!0cJ%Ti!#8b&!ICA%!0-S0!z8|!/WcMp!/W`<!1g>9!#8\&!1,s%!5_7$MQ1w!-qF+!zT%i!zT&!5_6m;IO4SX[O!#:,&!#8\%D!s5,Q7|Q!sG/!#8\;!5_6S;!5_6?;!5_6;!t8$!Br='!#8\9!5_6;!sd'!5_69!sE'Op!%_?,5!t0<6!si=6kp+07K!}{:I!#8\B!5_M16!5_M:6!5_M&6!5_M3;!5_M3;!5_M~!}9~!/VjPp!/Vg<!1fP/V8fNQ1w!/-/+!|u%!+,D%:!+,DRV<QV=Q!/^\$V?QV@QVAQ!/]0/VCQ!/\T&!/\:4VFQ!/[^0!yN8JO4QVHQVIQ!/[%<!xc3!+%2|!#8CwBp!0fF$p!#f2%U!8sN&;!IF:%!0#l&!z#y!/QhMp!/Qe?!1aP9!#8=&!/<F%!5TK$PQ1w!-z=+!zF%l!zF&!5TJm;LO4SX!3pS$;!5TJ'!/R|$!5TJ+!sG/!#8=;!5TJS;!5TJ?;!5TJ;!t8$+07Zp!-Pt$2!sd<3!sd>!5TJ9!sE'Rp!%[b,5!t0<6!si=6np+07N!}m:!PLIB;!5Ta16!5Ta:6!5Ta&6!5Ta3;!5Ta3;!5Tav!}'x!/PrMp!/Po?!1`e/VSfQQ1w!/4H+!|g%!'}~%!/Zm$!1_\3!1_L$!1_:6VWQVXQ!/XV$VZQV[QV\Q!/W&/V^Q!/VN&!/V44VaQ!/UX0!y@8MO4QVcQVdQ!/T{<!1[?2!s8%!1[5~!1[50!#8#YFp!0S`$p!#^'%!#[4$@!s<%!#[4'!IKU%!/yE&!y}p!/KmMp!/KjB!1[Q9!#8,&!5JM$;!5In$SQ1w!$`l+!zD%o!zD&nQ!1Zd6!1ZT$!1ZBROO4SX!6EU$;!5Im'!-A&$!5Im+!sG/!#8,;!5ImS;!5Im?;!5Im;!t8$!/'M&!5Im9;!5Im;!sd'!5Im9!sE'Up!%X0,5!t0<6!si>1p!Cf9$i!sd<!#8,>!5J+16!5J+:6!5J+&6!5J+3;P!1Z+3!s8%!1Yz~!1YzXi!|u,!/S,Bp!/S&B!1Z=/VnfTQ1w!$_2+!|Y$;!'vr%!/Td$!1Y73!1X#$!1WmRPO4SX!/5d%!'vr'!/S}$!'vr,!sG-!|Y<!'vrS;!'vr?;!'vr;!t8$+07^p+07!'vr9;!'vr;!sd'!'vr9!sE'Vp!2j&,5!t0<6!si>2p+07!'vr9;!'vrB;!'vr16!'vr:6!'vr&6!'vr3;Q!1X+3!s8%!1Wz~!1Wz$!#<%YJp!#gG$p!09j%V7!#;u&!IVG%!/v|+!}uek!}u,c!}u4_p!-c0'!}u&Sp!#oq'p!#S{?!#;l5!5Q#$;!5CE$VQ1w!$bB+!~9%2!~9%;1Q!1WB6!1V2$!1Ux6W:QW;Q!/Oh$W=QW>QW?Q!/N</WAQ!/M`&!/MF4WDQ!/Lj0!zj8RO4QWFQWGQ!/L5<!1QP2!s8%!1QF~!1QFGl!xR,d!xR4!-\q,!xR&!#j|,p!#AEB!xU6!/}0%!'oy$WQ1w!$\j+!xU%!'oy%;2Q!1Pw6!1Og$!1OU6VtQVuQ!/`1$VwQVxQVyQ!/^]/V{Q!/^%&!/]g4V~Q!/]30!xU8SO4QW1QW2Q!/\V<!1KZ2!s8%!1KP|!#3NYNp+0;!&Jw$;LO4QVh!#3N&!9DK%!/lG&!yq^n!yq,!->_3!sH%!-l@$!yq&!-lC2p!#O<=!yq6!/EE%!55%$YQ1w!$[\+!yq%5!yq&4Q!1Jd6!1IT$!1IBRUO4SX!3M$$;!55$';P!s5,Q7|Q!sG/!#>[;!55$S;!55$?;!55$;!t8$!C%S'!#>[9!55$;!sd'!55$9!sE'[p!%QF,5!t0<6!si>7p+07!-3'9!sd%!#>[>!55?16!55?:6!55?&6!55?3;V!1I+3!s8%!1Hz~!1Hz6o!|V,g!|V4!-y+,!|V&!-y/2p!#<z=!|V6!'i7$;!'i7$ZQ1w!$Z>+!|V%!'i7%;5Q!1HP6!1G@$!1G-6WMQWNQ!/]B$WPQWQQWRQ!/[n/WTQ!/[:&!/Zx4WWQ!/ZD0!y/8VO4QWYQWZQ!/Yg<!1C32!s8%!1C%t!#7AYRp!0#=$p!#G'%!#Xl$L!s<%!#Xl'!-NR%20!#7MI!yl321!yl,i!yl4!-ps,!yl&!-pvG!1CE7!yo'!-5]$;!5''$\Q1w!$YH+!yo%8!yo&7Q!1BX6!1AH$!1A6RXO4SX!6h9$;!5'&';S!s5,Q7|Q!sG/!#7G;!5'&S;!5'&?;!5'&;!t8$+07fp+07!5'&9;!5'&;!sd'!5'&9!sE'^p!%N0,5!t0<6!si>:p+07Z!}>:X!#7GB!5'A17!5'A:7!5'A&6!5'A3;Y!1@x3!s8%!1@n~+022!|H,j!|H4!/-,,!|H&!/-07p!#@k;!|H6!/PI%!'bS$]Q1w!$X&+!|H%!'bS%;8Q!1@D6!1?4$!1>zRYO4SX!/^~%!'bS'!/zR$!'bS,!sG-!|H<!'bSS;!'bS?;!'bS;!t8$!C6z'!|H:!'bS;!sd'!'bS9!sE'_p!2UZ,5!t0<6!si>;p+07!'bS9;!'bSB;!'bS17!'bS:7!'bS&6!'bS3;Z!1?93!s8%!1?/l!#;CYVp!/y7$p+0;!&F#'!#Gw$!&F#+;!@C]%24!#;C@!}p44!}p,l!}p4!}c$!#m%&!s3$!/0K7p!#RU>!}s6!-=f$;!4}6$_Q1w!$[F+!}s%;!}s&:Q!1>^6!1=N$!1=<6WdQWeQ!/c9$WgQWhQWiQ!/ae/WkQ!/a1&!/`o4WnQ!/`;0!zL8[O4QWpQWqQ!/_^<!18l2!s8%!18bo25!x$,m!x$4!/26,!x$&!/29L!18}5!x$'!'\%$;!'\%$`Q1w!$Un+!x$%!'\%%;;Q!18;6!17'$!16qR\O4SX!3j%$;!'\%';W!s5,Q7|Q!sG/!#6u;!'\%S;!'\%?;!'\%;!t8$+07!z9$!'\%9;!'\%;!sd'!'\%9!sE'bp!2N%,5!t0<6!si>>p+07!'\%9;!'\%B;!'\%17!'\%:7!'\%&7!'\%3;]!1703!s8%!16~d!#6mYZp!0$^$!yc%!#6m&T!s<%!#6m'!@N5%28!#6m7!}b47!}b,o!}b4!/Kv,!}b&!#go,p!#QpH!}b6!4&G$;!4sA$bQ1w!$X~+!}b%>!}b&=Q!16F6!156$!14|R^O4SX!/sE%!4s@';Y!s5,!}b$!sG-!}b<!4s@S;!4s@?;!4s@;!t8$+07lp+07!4s@9;!4s@;!sd'!4s@9!sE'dp!%K^,5!t0<6!si>!#kg$!}b:^!}bC!4sW178!}b;!4sW&7!4sW3;_!14f3!s8%!14\^28!|%+20!|%4!/I6,!|%&!/I9<p!14wG!|+'!'Yl$;!'Yl$cQ1w!$W`+!|+%!'Yl%;>Q!1456!12}$!12kR_O4SX!8jm$;!'Yl'!#3x$!'Yl,!sG-!|+<!'YlS;!'Yl?;!'Yl;!t8$!/b4&!'Yl9;!'Yl;!sd'!'Yl9!sE'ep!2H[,5!t0<6!si>Ap!Cv|$i!sd<!|+?!'Yl17!'Yl:7!'Yl&7!'Yl3;`!13&3!s8%!12x\!#:`Y^p!0,a$p!#=Z%!#:`$X!s<%!#:`'!LgV%2<!#:`-!}T4:!}T,2!}T4np!/\@'!}T&!#o%,p!#U9K!}T6!/s_%!4mg$eQ1w!$Z|+!}T%A!}T&@Q!12L6!11<$!11&RaO4SXeO!#<'&!}T&\!s5,!}T$!sG-!}T<!4n,S;!4n,?;!4n,;!t8$!CW:'!}T:!4n,;!sd'!4n,9!sE'gp!%L2,5!t0<6!si>Cp+07c!}T:a!}TC!4nD17!4nD:7!4nD&7!4nD3;b!10l3!s8%!10bM2;!{s,3!{s4!/hI,!{s&!/hLAp!10}B!{s'!'WN$;!'WN$fQ1w!$Y^+!{s%!'WN%;AQ!1086!1/$$!1-nRbO4SX!2Nn%!'WN';]!s5,!{s$!sG-!{s<!'WNS;b!{s@b!{s<!'Uu$80p+07!'We9;!'We;!sd&7!'We9!sE'hp!2B~,5!t0<6!si>Dp+07!'We9;!'WeB;!'We17!'We:7!'We&7!'We3;c!1/,3!s8%!1-{T!#:AYb!yL%5p+0;!&A$'!#6i$!&A$+;!&A$%2!&A$%!}C1=!}C,5!}C3!/cg-!}C&!/cjV!1/?1!}F'!2[V%!4hH$hQ1w!$\z+!}F%D!}F&CQ!1-R6!1,B$!1,0RdO4SX!8wA$;!4hG';_!s5,!}F$!sG-!}F<!4hGS;!4hG?;!4hG;!t8$!Cgl%7!4hG9;!4hG;!sd&7!4hG9!sE'jp!%Lj,5!t0<6!si>Fp+07!:E79;!@^oB;!4h^17!4h^:7!4h^&7!4h^3;e!1+r3!s8%!1+h<2>!{e,6!{e42p!#B|'!{e&!/xAFp!1,'@!{e'!'UY$;!'UY$iQ1w!$[\+!{e%!'UY%;DQ!1+>6!1'-$!1&tReO4SX!1pd%!'UY'!0;|$!'UY,!sG-!{e<!'UYS;!'UY?;!'UY;!t8$+08!xb$!'UY9;!'UY;!sd&7!'UY9!sE'kp!2=X,5!t0<6!si>Gp+07!'UY9;!'UYB;!'UY17!'UY:7!'UY&7!'UY3;f!1'33!s8%!1'%L!#9}Yfp!#<?$p!~G&!#9}$!yl$!-@Y+;!&@j%2!&@j%!}8'@!}8,8!}844p+020p!#pd$!}8$!#pZ,p!#WiQ!};6!3]i$;!4cU$kQ1w!$^o+!};%G!};&FQ!1&LA29!u345!#<1+!u3&!/xu[!1&g-X!#3E&!1&P$w!$V{+!u%%!'L}%;GQ!1%s1XiQ!1%s0n!0/3%mp!/o6$!1%s$2G!0w%$!1$c$!1$QRjO4SXjO!v|'!#3h%e!s5,Q7|Q!sG/!#3h;!4MxS;!4Mx?;!4Mx;!t8$+088p+08!4Mx9;!4Mx;!sd&7!4Mx9!t''0p!%=t,5!t0<6!t0>Lp+07l!#3h9j!#3hB!4N717!4N7:7!4N7&7!4N73;k!1$;3!s8%!1$1,Xk!#3kykp!0@y$p+0;iO4QX4!#3_&!3^q%2IO:SXl!/x4+4ApB!1#d2m!{Y&l!sy$O!0/7&Xi!~g$2F!{a%!0~T$!0~BRiO4SX!2j6%e!{a+d!s5,!{a$!sG-!{a<i!{aTi!{a@i!{a<i!z\%7p+08!4at9!sd%3!sd=7!4an9!sE'op!2/\,5!t0<6!si>Kp+07!'Ml9!sd%!{a?i!{a2C!{a;C!{a'!4as3;j!0~+3!s8%!0}z5XkQXlf0Q!0|j$!0|XRmO4SX!5Mc$;!4EI'!0H:$!4EI+!sG/!y\<!4EIS;!4EI?;!4EI;!t8$!CVI'!y\:!4EI;!sd&7!4EI9!t''!w^$!%;W&5!t0<6!t0>O!zL$!y\:m!y\C!4E`17!4E`:7!4E`&7!4E`3;n!0|B3!s8%!0|80!0{~RnO4SX!2-S%!':G';i!s5,!yI$!sG-!yI<!':GS;!':G?;!':G;!t8$+08<p+08!':G9;!':G;!sd&7!':G9!t''!#=-$p!1pA$5!t0<6!t0>Pp+08!':G9;!':GB;!':G17!':G:7!':G&7!':G3;o!0|=3!s8%!0|3H!#<[Yop+0;k!#<[$m!#IH'!yh$k!#IH'<!3]N%2!DAP$!0{nQ<1O4SXp!zS%!'-N'!#=/$!'-N,!sG-!zt;<!'-NS<!'-N?<!'-N;!t8$!CGe'!zt9<!'-N;!sd&7!'-N9!t''7p!1a$,5!t0<6!t0>S!#=e$!zt8<!'-NB<!'-N17!'-N:7!'-N&7!'-N3<2!0|,2!s8&!0{{W<2O4SXq!xx%n!yA+m!s5,!yA$!sG-!yA<2!yAT2!yA@2!yA<2!x<%@p+08!46<9!sd%3!sd=7!4669!t''8p!1\],5!t0<6!t0>Tp+08!'+{9!sd%!yA?2!yA2L!yA;L!yA'!46;3<3!0{e2!s8&!0{[F!#55X<3p+0;oO5p!{u&!#55$!yf$o!#55+!3SG%2!GpY$!zl%!0{PE<4O4SX!5uc$<!'$x';o!s5,!zl$!sG-!zl<!'$xS<!'$x?<!'$x;!t8$+08Bp+08!'$x9<!'$x;!sd&7!'$x9!t'':p!%+$,5!t0<6!t0>Vp+08!'$x9<!'$xB<!'$x17!'$x:7!'$x&7!'$x3<6!0{g2!s8&!0{]4<7!0{]2!s8&!0{SD!{=Z7p+0<3!{=%5!{='!0Wc$3!{=,!3BX%2!@^~$!t|+9!0{H2<:feO3Q!0{>2<;ffO3QW!$Slw<;!u>$!u9%9!u9+!s5$7!u9,!3+5%2!CyA$!th+=fhO3QWyp+02nfj!28^$![;u$!t'$Ep+0<Dp+0<Cp+0<@fj!tT:!tC$:O5O6QX7Q!0bA%<<!#an'<?O2SXs!s6,>O2SXtp!1k&%!0kt/!sI'!/RR%!sL$<;!0kZ0Xs!t-$O!0bb2F!0_e%!u/%O!0_e3!&973!Y>e%p+02!&97%!YeF%p!Z/D'p!#o?0p!0hWJ!0bC$FQ1wp!#oB-!#bR$!&9g%;`Q!0gr6_!0bB'GQXt!0bB2E!u[&!w_%!u[5!&FT3!X~I$Ip+02!&FT%!YEQ$!0_Dd!#e;%Xt!u-$1E!uc&!#e['!uc%!&Fp%;_Q1|fl!uc3^O5Q!>2Sa<A!yG%5SXu!z+%!{o';!y`&SXvO4SX!}o$!O#i%2_g06`ep+0<Hp+0<G!yW$p!{]1fmQ!sy&QXv!&?62p!Y:Q'p!y[+p!yXmp!#un3!yP$p!#mA%2_p!X/8'f2fDp+0;W!0c46QX;Q!0_J+<?!0_J&!vT%?p!XZM$!0YF%B214Cp!0_4,p+02mp+030fmf8!wy%op!XAT%;HO!'X_>!;Q4BXw!#4O&C!;Q4$2_O:e!>q9$!0ZX/!B,j$!0Z=~!0Z=9pB!0Z6F!sL$!0Z/L2Af0p!Y|m$!s@%!s`H!0Z$C!sL$I!sLHJ!sLHK!sLHL!sLHM!sLHN!sLH!0YQkm3t6'!sy$m!sSEn3t5!sS%n!sSEo3t4!sS%o!sSEp3t3!sS%p!sSEq4x1!?$q$4q!sTEr3x9!sS%r!sSEs3x7!sS%s!sSEt3x!vZ&t!sSEu3x!vZ&u!sSEv3x!vZ&v!sSEw3x!vZ&w!sSEx3x!?+Z$4x!sSEy3a!v+&y!sSEz3a!v+&z!sSE{3a!v+&{!sSE|3a!v+&|!sSE}3a!v+&}!sSE~3a!v+&~!sSD503a!z4%50!sSE13a0!sS%1!sSE23x!t$&2!sSE33t!u&%53!sSE43t!t$&4!sSE53t!u&&5!sSE64xra!sT%6!sTA4Ai572HB!sR$7!sR'!0\W`!sL$d!s+$eO!0\C@!0ZT0!0\CLLu!0\CI583Nee!uT$8f0O1i591rn10213^15901021113>1112!<gK$^pB2159i5:4Hl31!s4$:!tdGeQLuQJHO2QLs!1ITQ9VQJRQJSp+09!O,u6!;i+0Lt!;hq,5;2Nl!uV$;!uV%<1sn200115<!uT55<i5=4Hgot!s4$=i5>3Hbp!s3$>i5?3Hnx!s3$?i5@5Hhv!uw&@i5A4HzlN!s4$Ai5B6Hfrom'!s6$Bi5C6Hused!s6%Ci5D4HBA!sT%Di5E3HMV!s3$Ei5F3Hpk!s3$Fi5G4Hlvs!s4$Gi5H4Hcr!s4%Hi5I3Hz!si%Ii5J5Hzacc!s5$Ji5K2DA!s2$Ki5L5HBtop!u{$!@:F$!=6E2!{/0!vU%M5HAlo!t~%Mi5N3IN!sw%!t@$3Hi5O2Bo!s8$Oi5P6Hbelow!s6$P!s+'013Ji5Q3Op!|-$5!0o:7!tE1R3INO!sf$Ri5S4Hown!s4$S!tD$;!sz$A!s+$!}I$3Cp!B2_$p+!W5#%ffSO9i5T5E!A~D$215T!s+1013?f8f0f3!#CF'!A<['i5U4Eop!s^%U!sR%!u1$U!vP?!~Y'3@!sL7!~Y/i5V3Hol!t,$Vi5W2H!x<%Wi5X2F8!t9$Xi5Y2F!ti$5Y!vP?!#4z$Z2F6!sR$Z!sRE[2F5!sR$[!sRE\2F4!sR$\!sRC!uq$A!sLHc!tFE]2F1!tF$]!yDE^5Ok18i!va$^i5_3HU!zp%_i5`2Eu!s2$`i5a4Ok!;rB$5ai5b4Ok2!u~%b!xECi5c4Ok!0z7$5c!xsHb!uZEd4Ok22!sz$d!sTEe4Ok!0qV$5e!sT'!0~:;5f4Ok2!|~%f!t&Eg4Ok19!sT$g!sTEh4Ok1!zd%h!sTEi4Ok1!{-%i!sTEj4Ok!0}j$5j!sTEk4Ok1!x2%k!sTEl4Ok1!x2%l!sTEm4Ok13!sT$m!sTEn4Ok1!x:%n!sTEo4Ok!0;Y$5o!sTEp4Ok1!x:%p!sTEq3Ok!x9%q!sSEr3O!1%L$5r!sSEs3Ok!x7%s!sSEt3Ok!x6%t!sSEu3Ok!x5%u!sSEv3Ok!x4%v!sSEw3Ok!x3%w!sSEx3Ok!x2%x!sSEy3Ok!x1%y!sS?!AN{&3Ji5z3Hby!sY$z!t-E{4Hmok!sT${!sTE|3Hz!t\%|!sSE}3Hz!yf%}!sSE~4Herr!sT$~!sTD604HfdnpB0160!sTE15Hwant!sU$1!sUE25Hsize!sU$2!sUCpB013;!s{E34H!WE2%63!sTE44Eai!uV%4!sTE54Edi!vZ$65!sTE64E!WFU%66!yiBEi673Es!y5$6!Bp/$!#3}+!#:5>p!sLHJ!sLCi683L!#7N$68!sSE94Hg!{2%69!u~E:5Hfil!xU%:!sUE;4Hrng!sT$!x]F<5Hdisj!sU$<!sUE=2Hz!sR$=!sRE>4Hmem!sT$>!z\HB!szE?3Hzs!sy$?!syHC!sL'!#bd>2!#B_7!#R{-!s+$d!sLHe!sLHf!sLHg!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLG3D!sL?213>i6@2HUpB016@i6A5HrngE!s5$!#K-+!#3z;B5Hacc!sU%B!sUEC6Hhome!sV%C!sVED4Hcl!sT%D!sTEE4HBfh!sT$E!sTEF4HB!Xf#$6!#nt?!#8W$G4STKfpB216G!#?V&216Gi6H4LOW'!s4$Hi6I2MI!s2$Ii6J3STK!s3$J!s+%i6K3Hbd!tB$Ki6L3Hc!#;Z$L!t}EM4Hcl1!sT$M!sTCpB013!1LQD6N3H!WYo$6N!sSEO5Henv!vO%!#mm'1!vO9Di6P2LK!sR$Pi6Q2LV!s2$Q!u^ER2CR!sR$R!taES3VS!t_%S!sSET3SP!sS%T!sSEU3FRS!sS$U!sSEV4ART'!sT$V!sTCpB013a!szEW4Hr!#=c%W!sTEX2H!#;Y$X!sREY3He!#Ad$!#X@D6Z3Hg!za%!#XAD6[3Hf!t$%!#XBD6\4Henv!sT$\!ydE]3Hl4!sS$]i6^3Hl3!s3$^!yfE_3Hc!s`%_!sSE`3Hc!t$%`!sSEa3Hc2!sS$!x>Fb3H!1Ey$6!#WZD6c3Hc!zi%!#ZcD6d3Hf!tU%!#X-D6e3H!<gL$6e!sSEf3H!#5w%!#X+?!#N;,6g4Lst!zu%!#X2D6h3Lmi!sS$h!t/Ci6i3HA!#8'$ii6j3LRT!s3$j!woEk3LOW!sS$!#WfD6l5USP!#HC%!#WgD6m3SPH!sS$!#WfD6n2LO!sR$!#WdD6o3LO!#40$!#?f'!|,=p3Hfc!sS$pi6q5Hfro!~n%qi6r5Huse!#9k$ri6s2Hu!s2$si6t3Hrl!s3$ti6u3Hba!s3$ui6v4Hac!sx%vi6w3HlN!s3$wi6x3Hk!s[%xi6y2H!x\%yi6z2H!wf%zi6{4E!Wk|%6{i6|3E!#j2$6!<L=$si6}3HF!yL$6}i6~3H!=UD$6~i702FRpB0170i714Hi!#3'$71i722Hb!s2$2i733Hb!~5$73i743Hb!}m$74i753Hb!{v$75i763Hb!{V$76i772!#<]$77i782!vO%78i791F!s1$9i7:2u!xi$7:i7;2u5!s2$;i7<2u!t<%<i7=2u!t;%=pB014!1^G$!0pW$!0pk$!0q#$!1]^$!;3U$:!s+$;!s+$<i7>2u!tp%>i7?2u!to%?i7@2u!xn$7@pB013!wn$3!uu$3w!s+$x!s+$y!s+$!1m/$!@/$$|i7A2!w%%7Ai7B4lef!wD$7!=]D$ti7C1!wo$7C!sW$Vi7D4acc!xD$7Di7E4ac!#3z$7Ei7F1g!s1$!v6$27i7G2!@g,$7Gi7H3mo!wt$7Hi7I3P!x%%7Ii7J3Σ!s3%Ji7K3lvs!s3$Ki7L3cr!s3%Li7M2I!|A$7M!t,$8o").
Qed.

(** M with bytes in out (so there is a buffer): k = min(x.have, left) of them copied by __asan_memcpy, then
    [grA_cpy_tail]. *)
Lemma grA_arm_cpy : forall n, grML n ->
  forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St) (m : mem)
    (acc : list Z) (left : Z) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> rw_cells asegs m (usp + -272) (frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gMR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 (Bf + zlen acc) left (zlen acc))
             F (wz GRDA_M) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) <> 0 -> 0 < left -> zlen acc + left = len0 -> grBA m g acc ->
  gz_used g <= gz_used g0 + zlen acc -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel (S n) g left acc) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readAK ()) [] "#GDSp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g000NS10g04Akf0O1g0000S11Q10g000mp,2RT!s=$2BS12p-0pB1000Q12g005ep,3ptrp,2DSp,2ISO3S13p,2Stg0038S14g003[S15g0049S16Q!s%1g004^S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g005CS1?Q14Q15Q!sP%@O1S1AO1S1B!tj%S1Cg007<S1DQ11O1Q11Q1DQ!sJ%EQ1EQ1>!s%1!s85!s%Kg007\Q!uT$8HS1F!uK$!uC&GO1Q1>O2S1H!u#';O1!vk$8mS1Ig00XQS1Jg00@cS1KQ1KfWp,5cr_ofg026]S1LO1O2!s:-8:S1M!s:23dS1NO1O2Q1JQ!sm%X!sE-9WS1O!sY/Q!sh1Q!sc%g01TVS1Pg01U0S1QQ1Q!sm$lv!sJ$!tW'!s5&M!s51!tM&PQ!s^%Y!s@,O!s^Eg00<OS1Rf[fZfYfUfTfVO6g00>4S1Sg00?LS1TfUQ1Kg00A@S1UQ1=p,2spO2S1Vg00AjS1W!yp1F!y5$!s$'S1XO1S1YO2S1Zg00BHS1[p,4addrg00CgS1\!{23p,2g0O4O1S1]p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fRfQfPfOfNfMfLfKOFO4g00E>fZ!y&$FYf[!s/$H4S1^!}/$f]g00IJS1_f\f[!vH$;5S1`g00J^S1ag00KeS1bg00M9S1cfMg00NMS1dQ1=Q1ZO2S1ep,2gpp,2tpfLfKfJQ!sD&]O2S1f!s4%g00PRS1g!vU$!s%}!|#&hO1S1iO1S1jO1S1k!wm,!wu,l!s;5!s$62S1mfIfHfGfFfEfDfCfBfA!uX'Kp,2Bfg00Q0S1nQ11fWO2S1oO2O2f@!sL%fVO2!sV+g00REQ1]Q!v$&!t~$!w=$ReS1pO2O2S1q!sU+!sP':O1S1r!sD%s!sD'oO2f?!s3'!zg$t!s_4!zh%!v,$uO1S1vO1!sl%wf>f=f<f;OOf:!wi'6ZfO2S1xf9g00UWS1yQ1>O1S1zfXg00V9S1{Q1TO1O7O2f8O5g03?cS1|Q1`Q11g04HhS1}g04GTS1~!{U3f[O4!z>$X3S20O3!s2$WWS21Q20fXO2!sm%!u5$!vk$ZO2fYO2p,4len0O3g0665f\f^f[O3Q1Jg02D[S22!t74_O4Q1KQ!s@5!}$&S23!t1&\O2O2O2g04J?f`O1g04Kgf@O1g06bNp,2hbg00;oS24O2g06<FS25Q!|/$;OS26!sH$Q24O3S27Q1|Q27O1S28O2Q25Q27Q28Q27f0!s'$i201EpB0120f0O1Q28g03mNS29Q27g06bj!su$f0!v%%!t+&g06TCS2:O3g01eLS2;!s@'Q26Q26p-0f0g02iLS2<Q1EQ1Eg00aWS2=g00XmS2>Q1Tff!zj'ZAS2?feO1O4S2@Q2=!x+'0[YS2Ag00\9S2BQ1Af0O2O1S2Cg00\YS2D!wP&!vZ&eO2S2EO2S2FO3Q!t4&!{{'Q!s@%Gf0O4O2O2i214rest!uu$1O2!tF+Q1}Q!yB6gO4O1Q20O3S2H!sP$!#<Z$fdg02GUS2I!s5$O3S2JO2i222hbn0112200020100!t8$2f7Q2:f0O6!t?Cf!t?+!t</cQ!t7+O2f;g06cOS2KQ2HQ2Jf!{'$i233HBApB2123!s+$0O2!xT,i241si251ei261nn200112400021012511126!s]$4!yF$!xL7Q!xG'Q2=!w/&c!w+&?fbO1O4!uT,2CQ!wo3bO2S2LO2!wl+c!wl,LO2!wi'!wa%S2M!wdEd!vK8a!vK/!wS84Q24!wS%!uG4b!uG+a!uGDaO2S2N!uG-b!uG,N!uG3O2!t<&2Mg00cMS2OQ1Tg00deS2Pp,5nstepg00f<S2Q!#E1&^dS2RQ2RQ13!uV'O2S2SQ1!s-$Tg04UBS2Ug009bS2V!s^$O1!#3w44gopsp,5gfuelg01lkS2WflO1fefafbO:fdQ2T!se$Q1IQ!tk$Q!tf,Q!ta&Q2Sg04RPS2X!s6-V_!wa42O4O3f1g04X>f0O:i272c'!v%$7i282s!s2%8i291x!s1$9S2YfCO:f0!wW0e!wW+d!wWDdO2S2Z!wW-e!wW,Z!wW,!t'$!#3y+Q2AQ!#3o$1!#3o$[Q!#3Q/2Gf1O4O2!v3>TQ2UQ!wDKQ2WfpO1fifeffO:fhQ2YfG!uo$!tA%h!ui+g!ui2!tw'4O2S2\O1!ux4hO2S2]!ux-i!ux,]O2f4!u?%!sw45O2!st6iO2S2^!st-j!st,^O2f5O4!v3otO1fmfifjO:flQ2YfK!x|%!ty17O2S2_!t|6kO2!ty-m!ty+!sD%lO2O2f8O4p,3HbEf=O1!xv$1Q20!sN$O2S2`!s9&!sa&!#>1&2S2ag00oLS2b!#@_&!#Cj$2c!s6$kO1S2!z<$eO2S2fQ2=p,6clientp,1cp,2sEp,2sp!s~05S2gQ2=g02@Hp,2Clp,7cl_live!s\'!sW16S2h!sW%AmQ1Tp,2mE!sG04S2i!sG%C@p,2RTp,2Σ!sI3j!#MX%23!uX+g02F8S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2r!vB$`Q2q!xjoyO1frfnfoO:fqQ2YfP!{w%!t6%=Q2fQ2p!t?o}O1fvfrfsO:fuQ2YfT!t?%!t6%=Q2gQ2o!t?np+01BO1fzfvfwO:fyQ2YfX!tB%!t9%=Q2hQ2n!tBrFO1f~fzf{O:f}Q2Yf\!tB%!t9%=Q2iQ2m!tBrJO1p+01Cf~p+01@O:!us$Q2Yf`!tK%!tB%=Q2jQ2l!tKrN!tK%G!tP$p+01D!tN%FQ2Yfd!tN%jQ2lg00gXQ2=!{r$gQ!#ZP3!s%X!#Ox:6Q!#OPI!s$@S2sp,2l!}G$t!u1%!s6$Q2DQ1V!u<$XO1S2uO2S2vO2S2w!uW'K!sG$rO2g00iCO2S2xQ!#HB,j_S2y!sI'S2z!#Fq%{!se&2Dg00k?S2|!#3[+O2S2}g00lWS2~O2!tg'30!tA+!s9$g00n2O2Q!t^$31!#6\$!#P#06Q1jO1S32!u\&33O2S34Q2bQ!#6^%!vf+GO1S35O1S36!sQ%7O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!#>0%tQ3>!z&rS!z&%Lp+01Hp+01I!z&%KQ2Yfi!z&%!tE%=Q2wQ3=!tNrW!tN%P!tS+M!tN%OQ2Yfm!tN%!tE%=Q2xQ3<!tNr[!tN%T!tS+Q!tN%SQ2Yfq!tN%!tE%=Q2{Q3;!tNr_!tN%X!tS+U!tN%WQ2Yfu!tN%!tE%=Q30Q3:!tNrc!tN%\!tS+Y!tN%[Q2Yfy!tN$!tE&=Q31Q39!tNrg!tN%`!tS+]!tN%_Q2Yf}!tN%1Q39p,5Hlawsg00oi!#>w$St!t1+Cl!#aX%p,3envp,5frame!#@P'O8Q2=g011E!sa83envO5S3?!sL%2d!sL@@!sL%4?!tR@O5S3A!sP%5`!ss:4S3B!sI%7<!uJKO7S3C!s[%8]!s[CO6S3D!sS%:9!uK@E!sL%;T!sL<!tO+6S3F!sT%=7!sQ&!sK$!sE&3S3G!sE%>Y!sE9H!sE%@<!sE9I!sE%A^!sE9J!sE%CA!vMB!xi'6S3Kg01Dc!uPD!sZ,7S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3X!|3rl!|3%ep+01ap+01b!|3%dQ2Yp+01!#Q&$3?Q3X!}^$@Q3W!tQq20!tQ%i!tV+f!tQ%h!tQ&!#Od$!tH&=Q3AQ3V!tQr4!tQ%m!tV+j!tQ%l!tQ&!#N&$!tH&=Q3BQ3U!tQr8!tQ$2!tV,n!tQ$20!tQ&O!tQ%!tH%=Q3CQ3T!tQr<!tQ%5!tV'22!tQ%4!tQ&S!tQ%!tH%=Q3DQ3S!tQr@!tQ%9!tV+6!tQ%8!tQ&W!tQ%!tH%=Q3EQ3R!tQrD!tQ%=!tV+:!tQ%<!tQ&[!tQ%!tH%=Q3FQ3Q!tQrH!tQ%A!tV+>!tQ%@!tQ&_!tQ%!tH%=Q3GQ3P!tQrL!tQ%E!tV+B!tQ%D!tQ&c!tQ%!tH%=Q3HQ3O!tQrP!tQ%I!tV+F!tQ%H!tQ&g!tQ%!tH%=Q3IQ3N!tQrT!tQ%M!tV+J!tQ%L!tQ&k!tQ%!tH%=Q3JQ3M!tQrX!tQ%Q!tV+N!tQ%P!tQ&o!tQ%!tH%=Q3KQ3L!tQr\!tQ%U!tV+R!tQ%T!tQ%23!tQ%KQ3Lp,5HenvEg01LQS3!#=<&!#<7:!#Zo+9cl_frames!#Z8-!#[c+mEg01MnS3Z!u&57dblocksp,7i!s0%g01OIS3[Q13!#sU$2O6S3\!#[z&tp!#NO$@Q2=!tY'!t9/Q!sQ57S3]Q!#Oz%>!s>$!#w8&1OkO2O3S3^!#>|$QGS3_Q2R!tv%!#hZ$3`Q3`g00^MS3aQ2RQ11!s?&bg00_DS3c!s9%!$#t'1QhS3d!sj+!#o,$g01RES3e!s=14S3fg00_dS3g!#Q8/3hO3i2:2pnpB012:Q3\O3!ts%RbS3iQ3b!#_:0O1Q3h!sI$Q3i!tu'0O2S3j!wh11c!t[$S;S3k!tA1lO3Q1PQ2BQ3bQ3hO2S3mQ1Q!s7%!t<3O2S3n!sA$`Q3!#x5%!s$'S3!#\Oq2a!{,%Zp+02Vp+02W!{,%Y!{,&8!{,%]Q3op+026Q1Rp+02b!sb$p+02`!{s$p+02[p+02]!#t_$!{K^!t#$,1c!st$!t'$Q!{FIQ!{A%+02^O2S3pO6S3qQ1e!{B4!#ET&!{D'!t7$,2m!s0$!{K%Q26Q1DQ3bO1!#zj%1UGS3r!x/$!zU+2BfQ2aO4g01UgS3sO3Q3s!#sF,000S3tO7!yu%WGS3u!#G;3!wd,!v=&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!u|5!vU-1]Q3pO!#L`%X`S3v!tD3Q3p!#mD,g01Z@S3w!tj4!vq$4g01[WS3x!|='\oS3y!uC:6rd_eofQ3p!y'%7Q2=Q27!#iY0+02^!#iY5!$;N%!t2$^OS3z!y--+02!}e%!#we%3jO1S3{Q!}$'!{8$2Q!}$$!#nr+|!sC02}!sC,Eg01_dS3!sH13!#]K03!sW'!#]m$1a<S3~!sH040p+02cO2Q!s?'!sp%!#pH%!~Y+g!sC/S41O2Q1QQ3mp+02b!$'V$1bWS4!$+-'!y'$Q3hQ41Q3\Q3qO6!~p1!s$,!~wrf!~w%_p!~8'\!~w%^!~w&=!~w%!~F`c!xu'!t4$^!~FT`O2O6!~@J`!~@+_!~@%!}O&Q!}J~!}J/`!tI$!}J$!u5'!xr$3!}W$Q!}R643!#wp-!}M9aO4Q!}H&Q!}CD4!vS&!}C;a!}C?Q!}>-d!uB$!|T+!}61d!}6?d!}63Q3!sC1!|z0Q!|f%f!|f1d!|f?dO2S44!|f/e!sU$!|a74!|a$!z2I43O6!}2?!z39a!z3+`!z3~!z3=!#=8$!z30bO2S45!z3=5!z3Eb!z3P5!tW$!z3<b!z3Ke!uB$!z3:e!z3?e!z3?e!z3:g!z31e!z3?eO2S46!z3/f!z3<6!z3O5!z3=!#8=qj!#8=$!#74+`!#8=$b!#8=%AO:f0!{J8c!{J+b!{J~!{J=d!tS$!{J0!wV$7!{J=7!{JEe!{JP7!tW$!{J<e!{JKh!uB$!{J:h!{J?h!{J?h!{J:j!{J1h!{J?hO2S48!{J/i!{J<8!{JO7!{J?!y\~!y\1e!x0$!y\0fO2S49!y\=9!y\Ef!y\P9!z7%!y\;f!y\Ki!uB$!y\:i!y\?i!y\?i!y\:k!y\1i!y\?iO2S4:!y\/j!y\<:!y\O9!y\;!#5~qn!#5~$gp!#6'&d!#5~$f!#5~%E!#G=$!zs~!zs-!tT$f!zs0hO2!zp<!sK+!wL$;!z}Ei!z}P;!tN%!z};i!z}Kl!uQ$!z}:l!z}?l!z}?l!z}:n!z}1l!z}?lO2S4<!z}/m!z}<<!z}O;!z}=!x9AjO2S4=!x9Ej!x9P=!xl%!x9;j!x9K!vA$h!x9:m!x9?m!x9?m!x9:o!x91m!x9?mO2S4>!x9/n!x9<>!x9O=!x99!#46p32!#46$kp!~e'h!#46$j!#46%I!#46$!yP>lO2!yMEm!yMO!t%+!vz$?!t3%!yZ;m!yZJ3!#9Z%!yZ830!yZ>!sC$!yZ;!s`%!yZ532!yZ030!yZ>30O2S4@!yZ-31!yZ<@!yZO?!yZ;!wtAn!wtXnO2S4A!w~%!wt;n!wtK!zT$l!wt:1!wt?1!wt?1!wt:3!wt11!wt?1O2S4B!wt/2!wt<B!wtOA!wt7!~Nr6!~N%op!~S'l!~N%n!~N&M!~N$!y3>30!y3W!vS%C!sf%!y3:31!y3K4!u9$!y3:4!y3?4!y3?4!y3:6!y314!y3?4O2S4D!y3/5!y3<D!y3OC!y39!wJO2O2S4E!wT%!wJ;2!wJK5!x:%!wJ95!wJ?5!wJ?5!wJ:7!wJ15!wJ?5O2S4F!wJ/6!wJ<F!wJOE!wJ5!}Ur:!}U$33!}Z'30!}U$32!}U&Q!#<}$!xaL4O2!sv$!x^<5!x^K8!sn%!x^98!x^?8!x^?8!x^::!x^18!x^?8O2S4G!x^/9!x^<G!x^N!vd+5O2!xh7!vo86!voK9!wf%!vo99!vo?9!vo?9!vo:;!vo19!vo?9O2S4H!vo/:!vo<H!voW6!vo5!|Wr>!|W%7p!|\&34!|W%6!|W&U!|W$!x-68!x-K<!t-$!x-:<!x-?<!x-?<!x-:>!x-1<!x-?<O2S4I!x-/=!x-<I!x-W9!x-7!v<0=!vj$!v<:=!v<?=!v<?=!v<:?!v<1=!v<?=O2S4J!v</>!v<<J!v<W:!v<3!{BrB!{B%;p!{G'8!{B%:!{B&Y!#8s$!wS,?!td%!wS9@!wS?@!wS?@!wS:B!wS1@!wS?@O2S4K!wS/A!wS<K!wSW=!wS5!u{6A!u{?A!u{?A!u{:C!u{1A!u{?AO2S4L!u{/B!u{<L!u{W>!u{1!zNrF!zN%!y|$!zS$<!zN%>!zN&]!#Jr&!w:1C!w:?D!w:?D!w::F!w:1D!w:?DO2S4M!w:/E!w:<M!w:WA!w:3!u\6E!u\?E!u\:G!u\1E!u\?EO2S4N!u\/F!u\<N!u\WB!u\/!ynr!$qC$3Cp!ys'!$qF$3B!yn&a!#Qb,!vs-G!vs?H!vs:J!vs1H!vs?HO2S4O!vs/I!vs<O!vsWE!vs1!u=6I!u=:K!u=1I!u=?IO2S4P!u=/J!u=<P!u=WF!u=,!y0r!$v$$3Gp!y5'!$v$$3F!y0&e!y0+!vT0K!vT:N!vT1L!vT?LO2S4Q!vT/M!vT<Q!vTWI!vT/!tv1O!tv1M!tv?MO2S4R!tv/N!tv<R!tvWJ!tv'!xJrR!xJ%Kp!xO'H!xJ%J!xJ&!$tK$!v5/Q!v51O!v5?PO2S4S!v5/Q!v5<S!v5WM!v5,!tP9QO2S4T!tP/R!tP<T!tPWN!tP%!w]rV!w]%O!wb+L!w]%N!w]&!$wZ$!ug7S!uU$!ud+T!ud;!sY-TO2!upWQ!up%fa!$D>`3U!#Os&Qp+03P!tVTR!$D>:!$Wt'+03R!t/$!t&TSO2O6S4U!t,1!$5?$^!s+$_Q3`!s%$a!wO$f!vw/WO2O3!$Vo%4U!#5`$!$Vj9!s[,VO2S4V!sS,!$Vn5!#C^-VO2!$Vf-4V!xl&!$VK&4UO!#PF,!#3Fs!$}p$3!~L%!y+%!zg$S!zg%32!$98$!wQ/!ze%!wQTU!xU5!wNKZO2S4W!wQ+!tHSV!xs%X!x/JYO2S4Y!x/LY!x/2Y!x/3X!x/3!ujH[!z:-!ugSW!ug%Z!ug?4W!uXLZ!uX2W!uX3Z!z_~!%+%$3X!z8+!%+%$3W!z_&6!#Tm$!voE^O2S4[!vr\Z!vr%\!y[J]O2S4]!w%L]!w%2]!w%3\!yY4!ub?_!yS^[!u_%^!yS@[!uPL^!uP2[!uP3^!yQ|!%1+$3\!yV+!%1+$3[!yQ&:!yQ%!vg?aO2S4_!vj\]O2O6!vg@_!vgLa!vg2_!vg2!tjS^!tj$!yj1!{<CbO2S4`!u%Lb!u%2`!u%b_!u%/!yCr!%5y$3`!yH+!%5y$3_!yC&>!yC%!v@Cd!%Pi$!v=He!v=1!sl-!$Qn$!vI_b!vI1!t^Hf!t^<f!t^dc!t^,!x#rk!x#%d!x++a!x#%c!x#&B!x#+!uuBh!uu<i!uudf!uu,p+021p!#B&%f!x\$!suTg!#B&3fAO8g01gQQ1!yX'g01iE!s5&fQ1ZQ1[Q!%w`g!v|$p+03b!w5$!w?+_p+03^p+03]p+03\OFS4!sD$@O5g01d8S4b!t^0KQ1ZQ2Ag01jeQ4aO1O1O2O4g01l@S4c!#]C%1V!sP+Q2W!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%xg01mJS4dO1O1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1!s$~!s$~!s$~!s$~!s$~!s$ZS4tO1S4uO2S4vO3S4w!#7O3!sB$xO3S4yg01miS4z!sG$1!sP%O1Q11f!%vd$9!s9-!%$\$nNS4{!s<%f!%2L%i2;1y!sU$;!%rb%4|!t=$Vg01nlS4}!tN%O2Q4vQ4xg01oFS4~!tC'!s%/K!tJ0!s19K!sS&!s~$g01ol!tl'20OQ1K!tf$2O4O2i2<1m!s]$<!s+$6Q1ZQ1Z!s`%Q1ZO2Q4uQ2ug0213S50Q10!tZ,2AQ2A!tR;0!sj&2Af0O1!%xm%9S51Q4tQ2u!sD'uO2O<OBO<g021XS52!#@P7lO2O2S53!#@S_i!#@S$S54O2S55O2Q1JQ2AQ53O1S56Q1KQ2AQ3nO1S57!s?$4O1S58O2S59O2S5:Q4z!uw'P!uq$Jg022?S5;Q53Q56!uK&56O2Q55Q59Q4~!sW$!vV0g022aS5<!v^&2AQ1Kg023AS5=Q3nQ57!sn'7O2S5>Q54Q58!s:'8O2OBO<f2O4Q5:Q!vO:m!vO%?!#e`+nO2S5@!uk,?O1S5A!uk'mO1S5BQ2A!sQ%1O2S5CO2S5D!uj5Q5;Q5?Q5A!ta'AO2Q5@Q5C!ue8Q!u`1Q5=Q3mQ5B!sd'BO2S5E!tF$!tN,!yS+!t^+!uk$IO4Q5D!uk&1QQ1Qp+03o!&?F1S5F!&?I1S5G!&@+3!&AS%!t2&oO!t<$!so01S5HO2S5I!s@0M!s@%JO2S5K!s@0N!s@%LO2S5M!vV:GQ5K!vEK5FQ5I!sSJ!u:$!uB-!v^/o!&BD0OO1Q5H!wE'!uX$NOB!uW0Q5J!sF'!u^$O!sF/NO1Q5L!sF'!ud$PO<p+03EO4Q5M!we240!&De1S5Q!we4R!weA40!we2L!w1%SO2S5T!ts&U!t[&V!wA:RQ5U!wALQQ5T!wAM40!tv-!wA-40!uU%W!u00Q5S!v\'!u7$X!wD6!w98!w-'GO4Q5V!w-,2BQ3jQ3lO2S5Yp,5fk!vh,S5Zg025AS5[!vu+2AQ5YO1S5\!vs%!sV-1S5]O2S5^!sK$[!sh%_!vp:ZQ5^!vpLYQ5\!um'\!zN$!tE,Q5]!sA'!tL$`OBQ5[!tQ'!vp+!t_&O<p,4HfkEO4S5aQ5_Q5!#w#%!s{,LO1!v#4b!sK3M!sK6c!sK3O!sK6dQ!#}C%0!&MM+!{B&e!sA6!{K&f!sA6!#4_%g!sA&!{Z$!sz0!&Ne;!&Nt6S5h!so+!t20!s]Ci!ul%!}k&!zk/!}a4j!s84k!}s2S5l!sr%!#3z/!s]4m!s]4nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5v!$%d+A!xa0O1S5w!yZ&x!sI6!#7b%y!sI&z!sI6!#8G%{!sI&|Q2=Q!xC%!x-%!wq%!w-%!vU&!#4Y&5S!#48%}!s-&~!#4@$60!sJ&5H!s?%6!#66%62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;g02;4S6<Q5bQ5vQ5xQ6:!}P8!v20Q5w!|j'w!},65`O<Q6<Q5cQ5uQ5zQ69!szBMO1Q5y!sz'y!sz?dQ5tQ5|Q68!szBOO1Q5{!sz'{!sz?eQ5sQ5eQ67g02;]S6!wf$5eQ4}p-0Q5eO2Q1`!s1%Q5eO3eO3!s_$fQ5rQ5fQ66Q6!x<$5f!sZ'f!sZ,fQ5f!sZ,gQ5qQ5gQ65!sZ$gQ5g!sZ'g!sZ,gQ5g!sZ,hQ5pQ5hQ64Q4{Q5hO1!s=$iQ5oQ5iQ63!s=$i!s=&lQ5nQ60Q62!#6c9kQ5~!#6cKjQ5}!#:UJ!#:125X!#9|A!#:9B!u7:mQ61!tbT!#@3%5N!tMMO6!s$3p,4HresO4S6>Q!|N$<CS6?!#;C$6@!#72$Q5\O2S6AQ6?!v10O1S6B!sI'SO2S6C!sI%!#3u/6D!sI'wO2S6E!sl0!#3R$6F!sI'HO2S6G!sI0!#4@$6H!sI'!~}$I!t70!sl&J!sI'{O2S6KQ6?!#I,$6L!s?'BO2S6MQ6?p+04:O1!s>&!#?p$:O1O2!s~0!tI&N!se'yO2S6OQ6?!#<c$!sc'!#>D&6PQ6?Q2BQ1Ap!$CR$S6Q!sN/6Q!t1&!#KU34=O2O2S6R!sU0R!sU/!#O5S4;!#O5%6S!s|0S!s|'3nO1S6T!uT'7O2S6U!wB0!#@~$6V!sI'LO2S6W!vB0!sI&X!sI']O2S6Yg02<hS6Z!&2h'6[!sG&1V!#Mx%0!s?$!tf'zO2S6\!$[`$!&hd%6]g02=YS6^Q2cQ2dO2S6_!&BF$Q2cO2S6`!sd'dO2!s?'eO2!sf'a!s/'b!sN'!s\$cg02>AS6dg02>]S6e!t,%f1O3pB0000i2=2HapB012=S6fQ6cQ6d!si'eO2S6g!tw+!sI$hQ!tr%3!va$iQ!tg+37!tg+38!tg,j!s/'k!t&&!tR%37!tR,!tL'l!tL038O2S6m!tL1nQ6Z!&5^&9O1S6oO2S6p!w'']!w'+6o!w6,yQ1]!s7$S6qO2S6r!wA1s!uH&1g!&6Q$6tO2S6u!uP,6t!w9,bQ2c!s7$S6v!u[,w!s/'x!u[06t!u[5y!u[06vO2S6z!u[1{p,5HBf63!#DP,!&H:$6|Q2!%`C&!wc$}O2S6~Q2=Q6|Q6}Q4yf0!s1%f6Q4}g02?AS70g02?g!y+'O2Q6`eS71O1S72Q6wf:Q!s3%3Q6jf=!s3&4Q6a!&Im$p+03\O1Q2rQ11Q2Ig02H5S75O1Q1DQ75O1g02HaS76Q11f1O2S77g02I?S78Q11!sE$I]S79g02JAS7:!s;'JlS7;g02KKS7<Q7<g02KkS7=g02LKS7>!#Xm$M6S7?Q11Q17O2S7@g02MYS7Ag02N@S7BQ11Q!s+&@g02NcS7C!sU$YO2O3S7DQ!s6%2uO2S7EO3O4g02OFS7FO7g02OfQ!ta&Q7=O2S7Gg02PHf0f2Q4}Q26Q24O!&`d%g02Q:f0f2O2Q24O3dg02Qf!t+$0f1O3O4S7Hi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!y8$A!u0$`Q11f0!#Dw$f0!u@$S7I!#^^$3!y=$Af0Q1VO1S7Ji2B7__arith!sw$Bi2C!w}$B212Ci2D7__sat70!s7$Di2E!s7%68!s7$Ei2F!s7&5!s7$Fi2G2H!zo%Gi2H1H!s1$H!#a^$n200100001012!s/$00i2I1a!sb$Ii2J!ss&4!s7$J!sy'K!s=&!&^n$Ki2L!s7&7!s7$L!tZ'M!s=&9!s7$M!u&'N!u;&1!s7$Ni2O6cstr1!t4%Oi2P!s6%!&`T$Pi2Q!s6%2!s6$Qi2R!s6%!sf%Ri2S!s6%!v3%Si2T5cstr!tD%Ti2U!s5$!v@%Ui2V!s5$!ty%Vi2W!s5$!uA%Wi2X!s5$!v\%Xi2Y!s5$!th%Yi2Z!s5$!tg%Zi2[!s5$!tf%[i2\!s5$!te%\i2]!s5$!td%]i2^4cstr!s4$^i2_5Hres!sC%_i2`5HfkE!s5%`i2a3Hb!s3%!wR%ai2b3LV!s9%bi2c4Hbd!s4%cO4Q4wg01hgS7KQ11Q4v!s+$!#zq&iQ1Zf0O4i2d1z!xm$df1Q1Vf0O6!sL,hQ1ZQ1VO4p+01]!#~E&j!sg%!#egRkO2O6S7Lp,2sp!#~M/p!%wg-fEp+01@Q!u,%1Z!s+$J!{t%!#g}$d!#d5:nO2O2S7M!#g^/7LO2S7NO2S7O!#d>'7MO1S7PQ1KQ!#f{$7NO1S7QO2S7RO2S7S!#F\87MQ7P!#K~%7PO2Q7OQ7R!#d7KnQ57Q5>Q7NQ7Q!sm'Q!#ct%4O4Q7S!uR;o!uR%T!#fa'40O2S7U!uI,TO1S7V!t9$B!#\~/7WO2S7X!uH:TQ7V!tY'VO2Q7UQ7W!#fYP5E!#^S25W!uI$KO4Q7X!#aX21!#GY02S7Y!#V+27Z!#V+1Q!#aX11O!#cS%7[!#Gl$7\!#CX$7]!u^:ZQ7\!uMK7YQ7[!#aFM1!td-!#aF-1O!#ea6!#eV7!#a8C7]!vf32!#L/02S7^!vf4_!vfB2O!#bu%7`!vf&a!vf&b!vf:_Q7a!vfL^Q7`!vfN2!td-!vf/2!vf1!#Qx'!vfSIO4Q7bQ!#a|$6>Q6;Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ!#N#'<!#N#1<!#KG$NQ!#Mb,!#MR1DO2S7c!#K}-7c!#MR;?!~F%d!sU0d!#MR`!$u>$2S7e!s|0e!s|%TQ6UQ6VQ6WQ6XQ6YQ6[Q6]Q6_Q6bQ6fQ6hQ6iQ6kQ6lQ6nQ6pQ6sQ6uQ6xQ6yQ!#FK,!#E~-1J!#91%2!#F-&Q72Q6wQ73Q6jQ!#ES1^!#ES,Q!#EN-Q77Q!#E:%Q79!#CM+;Q7<!s%$=Q7>Q11Q7Dg02RES7fQ7@O4Q7FO7Q7GQ7HpB212>!s+$?!s+$@!#Bf,JQ7If0O2!#BQ$Q7!#@\$B!s+$C!s+$D!s+$!#BJ$F!#Ai$!#Ad70!#Ad+!sR$I!s+$!#AT%!s+$K!s+$L!sv-M!t0-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+-b!s+$cQ1UQ1=Q1eO2S7gg01ehS7hO6!#<{/!#>\'j!#='$4!#>}%0Q7gQ7hO6O?!$Y90!#>n%!#>8%!$X`-g04Y!sI$k!sN+lfsfkO5Q2<!#3/%!s/~!s/A!&{I$!s/>=Q1S!v%%4<Q1]g04[LS7i!&},8p+04>O4S7jO1fAg04\iS7kQ7jO1Q3xg04^?S7l!s\:!$d8'!&8g'!&{<$g04_TS7m!s]:!&91$4`kS7n!sI:g04bBS7o!sE:f@f?g04cYS7p!sh=e2S7q!sh;8g04fIS7r!sG;>f7f6g04gaS7s!t3=i9S7t!sj;5f=g04OeS7u!sh=jTS7!%Vk3!$fz&!sL$5g03aUS7wQ1AQ4gf3O3S7xQ!s6'g00bOS7y!s4$of3O!sF$zf2OJ!%WM%!x~-K!y%%klO2S7{g04mGS7|f<g04n^S7}!tQ,g0504S7!yI;O3f:f;f4f9f1f0O8!t9$g051KS80!uE?f@f?fA!'8[&f8f7f6f5f4O!&\2$52dS81Q1T!sj;!#9J5!uR$!t',<O<!sq%4:S82!sq8!%gjO!vX$7{!t/%:f9O!&^|$55SS83g056oS84!t}R>O7S85!&zv$3_Q3bQ3bQ2!&{&%Q3d!~P%f0O3S86!#[N$3e!s;/7Q!%|H$i2e2ivpB012eS88Q85!$x|%!$8]$]!}['!'D:5!x7&1!sW$g03g6S89!sL:!sy$PQ4s!#?#$f3O2S8:O2S8;!t<+f8g058DS8<!yJ<!sR,7g059ZS8=!sRF6g05;0S8>!sR=!sO%=g05<GS8?!sO<O2!s$;i2f2p!#O1$fO2i2g2p!#Xj$gO2i2h4pad!s6%hO2i2i4pad!#WS$iO2i2j2ao!s4$jO2i2k3r!'9n%kO2i2l4pa!s6&lO2i2m3eof!s5$mO2i2n3how!s5$nO2i2o2t!sq%oO2i2p2ti!s4$pO2i2q2n!sB%qO2i2r2n!sB%rO2i2s4skip!s6$sO2i2t5star!tE%tO2i2u4out!sG%uO2i2v3in!s5%vO2i2w3nx!sT%wO2!#:v~!#:v7!#;0`=Q1]Q!#;'>?O4S8@O1fAQ7kQ8@O1Q3xQ!#:y8?!#:y<Q!#:t8?!#:t$Q!#:o8?O4Q!#:j8?!#:j$Q!#:e8!s^$q!s^;8Q!#:[8?!#:[&Q!#:V8!s|$t!s`;5f=Q!#:L8!s^$!#:G>?O5Q7xQ!#9p7=Q7{Q7|f<Q!#9Y-Q7!wr;!#9T7Q!#9O??!#9O?Q!#9JV=!s~,!#9J$Q!#9Ei=!#9E%?!#9E'Q83Q!#9;S?O7S8A!#9;-88Q8A!#8ON?!#8O'Q!#8J8?!wA&!#85-Q!#808?!#801Q!#8'8!sM26Q!#7~8?!#7~-Q!#7y8?!#7y@pB!#7s$!s-$g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!$eJp45!$eJ$n!#Kj'k!$eJ$m!$eJ%L!%-]$!#7g~!#7gm?!#7gBAO4S8B!#7g'B!#7g>A!#7gSA!#7g?A!#7g;A!#7g?A!#7g;A!#7g=A!#7gAA!#7g;A!#7g?A!#7gBA!#7g=?!#7gNA!#7gWA!#7gt?!s~,!#7gp?!#7g%A!#7g`AO7S8C!#7g2C!#7gNA!#7gBA!#7gLA!#7gHA!#7gHA!#7gEA!#7g~!#7gl!#69~!#697!#6BW@!#6BBBO4S8DO1fBQ7kQ8D!#6B>B!#6BSB!#6B?B!#6B;B!#6B?B!#6B;B!#6B=B!#6BAB!#6B;B!#6B?B!#6BBB!#6B=@!#6BNB!#6BWBf@f?fB!#6Bn@!s~,!#6Bp@!#6B%B!#6B`BO7S8E!#6B2E!#6BNB!#6BBB!#6BLB!#6BHB!#6BHB!#6BEB!#6B~!#6Bj!#F{q9O1p+042!#G$'oO:p!#{9$Yp+03P!#F{~!#F{>!#7VNB!#7VBDO4S8FO1fDQ7kQ8F!#7V>D!#7VSD!#7V?D!#7V;D!#7V?D!#7V;D!#7V=D!#7VAD!#7V;D!#7V?D!#7VBD!#7V=B!#7VND!#7VWDf@f?fD!#7VnB!s~,!#7VpB!#7V%D!#7V`DO7S8G!#7V2G!#7VND!#7VBD!#7VLD!#7VHD!#7VHD!#7VED!#7V~!#7Vd!#61~!#61cC!#61BEO4S8HO1fEQ7kQ8H!#61>E!#61SE!#61?E!#61;EO4fA!#61;E!#61;E!#61=E!#61AE!#61;E!#61?E!#61BE!#61=C!#61NE!#61WEfAf?fE!#61nC!s~,!#61pC!#61%E!#61`EO7S8I!#612I!#61NE!#61BE!#61LE!#61HE!#61HE!#61EE!#61~!#61b!#FYq=!#FY$6p!#F^%43!#FY$5!#FY%T!#FY~!#FY5!#7ENE!#7EBGO4S8JO1fGQ7kQ8J!#7E>G!#7ESG!#7E?G!#7E;GO4fC!#7E;G!#7E;G!#7E=G!#7EAG!#7E;G!#7E?G!#7EBG!#7E=E!#7ENG!#7EWGfCf?fG!#7EnE!s~,!#7EpE!#7E%G!#7E`GO7S8K!#7E2K!#7ENG!#7EBG!#7ELG!#7EHG!#7EHG!#7EEG!#7E~!#7E\!#5x~!#5xZF!#5xBHO4S8LO1fHQ7kQ8L!#5x>H!#5xSH!#5x?H!#5x;HO4fDf@!#5x9H!#5x;H!#5x=H!#5xAH!#5x;H!#5x?H!#5xBH!#5x=F!#5xNH!#5xWHfDf@fH!#5xnF!s~,!#5xpF!#5x%H!#5x`HO7S8M!#5x2M!#5xNH!#5xBH!#5xLH!#5xHH!#5xHH!#5xEH!#5x~!#5xZ!#F7qA!#F7$:p!#F<&7!#F7$9!#F7%X!#F7~!#F7+!#74NH!#74BJO4S8NO1fJQ7kQ8N!#74>J!#74SJ!#74?J!#74;JO4fFfB!#749J!#74;J!#74=J!#74AJ!#74;J!#74?J!#74BJ!#74=H!#74NJ!#74WJfFfBfJ!#74nH!s~,!#74pH!#74%J!#74`JO7S8O!#742O!#74NJ!#74BJ!#74LJ!#74HJ!#74HJ!#74EJ!#74~!#74T!#5g~!#5gQI!#5gBKO4S8PO1fKQ7kQ8P!#5g>K!#5gSK!#5g?K!#5g;KO4fGfC!#5g9K!#5g;K!#5g=KO4f?!#5g=K!#5g;K!#5g?K!#5gBK!#5g=I!#5gNK!#5gWKfGfCfKf?!#5glI!s~,!#5gpI!#5g%K!#5g`KO7S8Q!#5g2Q!#5gNK!#5gBK!#5gLK!#5gHK!#5gHK!#5gEK!#5g~!#5gR!#EmqE!#Em$>p!#Er&;!#Em$=!#Em%\!#Em~!#6{OK!#6{BMO4S8RO1fMQ7kQ8R!#6{>M!#6{SM!#6{?M!#6{;MO4fIfE!#6{9M!#6{;M!#6{=MO4fA!#6{=M!#6{;M!#6{?M!#6{BM!#6{=K!#6{NM!#6{WMfIfEfMfA!#6{lK!s~,!#6{pK!#6{%M!#6{`MO7S8S!#6{2S!#6{NM!#6{BM!#6{LM!#6{HM!#6{HM!#6{EM!#6{~!#6{L!#5V~!#5VHL!#5VBNO4S8TO1fNQ7kQ8T!#5V>N!#5VSN!#5V?N!#5V;NO4fJfF!#5V9N!#5V;N!#5V=NO4fB!#5V=N!#5V;NO4f5f>!#5V9N!#5VBN!#5V=L!#5VNN!#5VWNfJfFfNfBf>!#5VjL!s~,!#5VpL!#5V%N!#5V`NO7S8U!#5V2U!#5VNN!#5VBN!#5VLN!#5VHN!#5VHN!#5V,>!#5V9N!#5V~!#5VJ!#EKqI!#EK$Bp!#EP&?!#EK$A!#EK%`!#EKv!#6jNN!#6jBPO4S8VO1fPQ7kQ8V!#6j>P!#6jSP!#6j?P!#6j;PO4fLfH!#6j9P!#6j;P!#6j=PO4fD!#6j=P!#6j;PO4f5f@!#6j9P!#6jBP!#6j=N!#6jNP!#6jWPfLfHfP!#s<$!#6jhN!s~,!#6jpN!#6j%P!#6j`PO7S8W!#6j2W!#6jNP!#6jBP!#6jLP!#6jHP!#6jHP!#6j,@!#6j9P!#6j~!#6jD!#5E~!#5E?O!#5EBQO4S8XO1fQQ7kQ8X!#5E>Q!#5ESQ!#5E?Q!#5E;QO4fMfI!#5E9Q!#5E;Q!#5E=QO4fE!#5E=Q!#5E;QO4f5fA!#5E9Q!#5EBQ!#5E=O!#5E%=!#5EFQ!#5EWQfMfIfQfEfAf=!#5EhO!s~,=!#5EoO!#5E%Q!#5E`QO7S8Y!#5E2Y!#5ENQ!#5EBQ!#5ELQ!#5EHQ!#5EHQ!#5E,A!#5E9Q!#5E~!#5EB!#E%qM!#E%$Fp!#E-&C!#E%$E!#E%%d!#E%m!#6YNQ!#6YBSO4S8ZO1fSQ7kQ8Z!#6Y>S!#6YSS!#6Y?S!#6Y;SO4fOfK!#6Y9S!#6Y;S!#6Y=SO4fG!#6Y=S!#6Y;SO4f5fC!#6Y9S!#6YBS!#6Y=Q!#6Y%?!#6YFS!#6YWSfOfKfSf!$H2$!#6YgQ!s~,?!#6YoQ!#6Y%S!#6Y`SO7S8[!#6Y2[!#6YNS!#6YBS!#6YLS!#6YHS!#6YHS!#6Y,C!#6Y9S!#6Y~!#6Y<!#54~!#546R!#54BTO4S8\O1fTQ7kQ8\!#54>T!#54ST!#54?T!#54;TO4fPfL!#549T!#54;T!#54=TO4fH!#54=T!#54;TO4f5fD!#549T!#54BT!#54=R!#54%@!#54FT!#54%<!#54OTfPfLfTf!$GF%!#54fR!s~,@!#54oR!#54%T!#54`TO7S8]!#542]!#54NT!#54BT!#54LT!#54HT!#54HT!#54,D!#549T!#54~!#54:!#D_qQ!#D_$Jp!#Dd&G!#D_$I!#D_%h!#D_d!#6HNT!#6HBVO4S8^O1fVQ7kQ8^!#6H>V!#6HSV!#6H?V!#6H;VO4fRfN!#6H9V!#6H;V!#6H=VO4fJ!#6H=V!#6H;VO4f5fF!#6H9V!#6HBV!#6H=T!#6H%B!#6HFV!#6H%>!#6HOVfRfNfVf!$FZ$>!#6HfT!s~,B!#6HoT!#6H%V!#6H`VO7S8_!#6H2_!#6HNV!#6HBV!#6HLV!#6HHV!#6HHV!#6H,F!#6H9V!#6H~!#6H4!#4{~!#4{,U!#4{BWO4S8`O1fWQ7kQ8`!#4{>W!#4{SW!#4{?W!#4{;WO4fSfO!#4{9W!#4{;W!#4{=WO4fK!#4{=W!#4{;WO4f5fG!#4{9W!#4{BW!#4{=U!#4{%C!#4{F!vl$f;f?!#4{OWfSfOfWf!$En$?!#4{fU!s~,C!#4{oU!#4{%Wf;!#4{^WO7S8a!#4{2a!#4{NW!#4{BW!#4{LW!#4{HW!#4{HW!#4{,G!#4{9W!#4{~!#4{2!#D=qU!#D=$Np!#DB&K!#D=$M!#D=%l!#D=[!#67NW!#67BYO4S8bO1fYQ7kQ8b!#67>Y!#67SY!#67?Y!#67;YO4fUfQ!#679Y!#67;Y!#67=YO4fM!#67=Y!#67;YO4f5fI!#679Y!#67BY!#67=W!#67%E!#67F!vl$f=fA!#67OYfUfQfYf!$E&$A!#67fW!s~,E!#67oW!#67%Yf=!#67^YO7S8c!#672c!#67NY!#67BY!#67LY!#67HY!#67HY!#67,I!#679Y!#67~!#67+!#4j~04X!#4jBZO4S8dO1fZQ7kQ8d!#4j>Z!#4jSZ!#4j?Z!#4j;ZO4fVfR!#4j9Z!#4j;Z!#4j=ZO4fN!#4j=Z!#4j;ZO4f5fJ!#4j9Z!#4jBZ!#4j=X!#4j%F!#4jF!vl$f>fBf4f:!#4jKZfVfRfZf!$D>$B!#4jfX!s~,F!#4joX!#4j%Zf>f:!#4j\ZO7S8e!#4j2e!#4jNZ!#4jBZ!#4jLZ!#4jHZ!#4jHZ!#4j,J!#4j9Z!#4j~!#4j&!#CsqY!#Cs$Rp!#Cx&O!#Cs$Q!#Cs$40!#CsR!#5~NZ!#5~B\O4S8fO1f\Q7kQ8f!#5~>\!#5~S\!#5~?\!#5~;\O4fXfT!#5~9\!#5~;\!#5~=\O4fP!#5~=\!#5~;\O4f5fL!#5~9\!#5~B\!#5~=Z!#5~%H!#5~F!vl$f@fDf4f<!#5~K\fXfTf\f!$CR$D!#5~fZ!s~,H!#5~oZ!#5~%\f@f<!#5~\\O7S8g!#5~2g!#5~N\!#5~B\!#5~L\!#5~H\!#5~H\!#5~,L!#5~9\!#5~~!#CbM!#4YN[!#4YB]O4S8hO1f]Q7kQ8h!#4Y>]!#4YS]!#4Y?]!#4Y;]O4fYfU!#4Y9]!#4Y;]O4f9!#4Y9]O4fQ!#4Y=]!#4Y;]O4f5fM!#4Y9]!#4YB]!#4Y=[!#4Y%I!#4YF!vl$fAfEf4f=!#4YK]fYfUf]f!$Bf$Ef9!#4Yd[!s~,I!#4Yo[!#4Y%]fAf=!#4Y\]O7S8i!#4Y2i!#4YN]!#4YB]!#4Y49!#4Y9]!#4YH]!#4YH]!#4Y,M!#4Y9]!#4Y~!#CQq]!#CQ$Vp!#CV&S!#CQ$U!#CQ%4!#CQI!#5mN]!#5mB_O4S8jO1f_Q7kQ8j!#5m>_!#5mS_!#5m?_!#5m;_O4f[fW!#5m9_!#5m;_O4f;!#5m9_O4fS!#5m=_!#5m;_O4f5fO!#5m9_!#5mB_!#5m=]!#5m%K!#5mF!vl$fCfGf4f?!#5mK_f[fWf_f!$Az$Gf;!#5md]!s~,K!#5mo]!#5m%_fCf?!#5m\_O7S8k!#5m2k!#5mN_!#5mB_!#5m4;!#5m9_!#5mH_!#5mH_!#5m,O!#5m9_!#5mx!#4Hn^!#4HB`O4S8lO1f`Q7kQ8l!#4H>`!#4HS`!#4H?`!#4H;`O4f\fX!#4H9`!#4H;`O4f<!#4H9`O4fTf8!#4H;`!#4H;`O4f5fP!#4H9`!#4HB`!#4H=^!#4H%L!#4HF!vl$fDfHf4f@!#4HK`f\fXf`f!$A6$Hf<f8!#4Hb^!s~,L!#4Ho^!#4H%`fDf@!#4H\`O7S8m!#4H2m!#4HN`!#4HB`!#4H4<!#4H9`!#3y08!#4H9`!#4HH`!#4H,P!#4H9`!#4Hv!#C/q!-@_$!#WN$Vp+04!-@_$4!-@_%48!#C/@!#5\N`!#5\BbO4S8nO1fbQ7kQ8n!#5\>b!#5\Sb!#5\?b!#5\;bO4f^fZ!#5\9b!#5\;bO4f>!#5\9bO4fVf:!#5\;b!#5\;bO4f5fR!#5\9b!#5\Bb!#5\=`!#5\%N!#5\F!vl$fFfJf4fB!#5\Kbf^fZfbf!$@J$Jf>f:!#5\b`!s~,N!#5\o`!#5\%bfFfB!#5\\bO7S8o!#5\2o!#5\Nb!#5\Bb!#5\4>!#5\9b!#550:!#5\9b!#5\Hb!#5\,R!#5\9b!#5\p!#47ea!#47BcO4S8pO1fcQ7kQ8p!#47>c!#47Sc!#47?c!#47;cO4f_f[!#479c!#47;cO4f?!#479cO4fWf;f7!#479c!#47;cO4f5fS!#479c!#47Bc!#47=a!#47%O!#47F!vl$fGfKf4fC!#47Kcf_f[fcf!$?^$Kf?f;f7!#47`a!s~,O!#47oa!#47%cfGfC!#47\cO7S8q!#472q!#47Nc!#47Bc!#474?!#479c!#3h0;!#479!sM27!#479c!#47,S!#479c!#47n!#Beqe!#Be$^p!#Bj&[!#Be$]!#Be%<!#Be7!#5KNc!#5KBeO4S8rO1feQ7kQ8r!#5K>e!#5KSe!#5K?e!#5K;eO4faf]!#5K9e!#5K;eO4fA!#5K9eO4fYf=f9!#5K9e!#5K;eO4f5fU!#5K9e!#5KBe!#5K=c!#5K%Q!#5KF!vl$fIfMf4fE!#5KKefaf]fef!$>r$!%^n$9!#5K`c!s~,Q!#5Koc!#5K%efIfE!#5K\eO7S8s!#5K2s!#5KNe!#5KBe!#5K4A!#5K9e!#4|0=!#5K9!sM29!#5K9e!#5K,U!#5K9e!#5Kh!#3~\d!#3~BfO4S8tO1ffQ7kQ8t!#3~>f!#3~Sf!#3~?f!#3~;fO4fbf^!#3~9f!#3~;fO4fB!#3~9fO4fZf>f:!#3~9f!#3~;fO4f6fV!#3~9f!#3~Bf!#3~=d!#3~%R!#3~F!vl$fJfNf4fF!#3~Kffbf^fff!$>-$!%]>$:f6!#3~^d!s~,R!#3~od!#3~%ffJfF!#3~\fO7S8u!#3~2u!#3~Nf!#3~Bf!#3~4B!#3~9f!#3W0>!#3~9!sM2:!#3~9f!#3~,V!#3~9f!#3~f!#BCqi!#BC$bp!#BH&_!#BC$a!#BC%@!#BC-!#5:Nf!#5:BhO4S8vO1fhQ7kQ8v!#5:>h!#5:Sh!#5:?h!#5:;hO4fdf`!#5:9h!#5:;hO4fD!#5:9hO4f\f@f<!#5:9h!#5:;hO4f8fX!#5:9h!#5:Bh!#5:=f!#5:%T!#5:F!vl$fLfPf4fH!#5:Khfdf`fhf!$=B$!%[f&8!#5:^f!s~,T!#5:of!#5:%hfLfH!#5:\hO7S8w!#5:2w!#5:Nh!#5:Bh!#5:4D!#5:9h!#4k0@!#5:9!sM2<!#5:9h!#5:,X!#5:9h!#5:`!#3mSg!#3mBiO4S8xO1fiQ7kQ8x!#3m>i!#3mSi!#3m?i!#3m;iO4fefa!#3m9i!#3m;iO4fE!#3m9iO4f]fAf=!#3m9i!#3m;iO4f9fY!#3m9i!#3mBi!#3m=g!#3m%U!#3mF!vl$fMfQf5fI!#3mKifefafif!$<V$!%Z6&9f5!#3m\g!s~,U!#3mog!#3m%ifMfI!#3m\iO7S8y!#3m2y!#3mNi!#3mBi!#3m4E!#3m9i!#3F0A!#3m9!sM2=!#3m9i!#3m,Y!#3m9i!#3m^!#Ayqm!#Ay$fp!#A~&c!#Ay$e!#Ay%D!#Ay$!#5%Ki!#5%BkO4S8zO1fkQ7kQ8z!#5%>k!#5%Sk!#5%?k!#5%;kO4fgfc!#5%9k!#5%;kO4fG!#5%9kO4f_!&{X$s!s|<t!s`;;f[!#5%9k!#5%Bk!#5%=i!#5%%W!#5%F!vl$fOfSf7fK!#5%Kkfgfcfkf!$;j$!%X^+7!#5%\i!s~,W!#5%oi!#5%%kfOfK!#5%\kO7S8{!#5%2{!#5%Nk!#5%Bk!#5%4G!#5%9k!#4Z0C!#5%9!sM2?!#5%9k!#5%,[!#5%9k!#5%X!#3\Jj!#3\BlO4S8|O1flQ7kQ8|!#3\>l!#3\Sl!#3\?l!#3\;lO4fhfd!#3\9l!#3\;lO4fH!#3\9lO4f`!&y<$s!s|<t!s`;<f\!#3\9l!#3\BlO5!+:K'f4O3!s3+Q!+:S'4O3O3!#3{5j!#3{%X!#3{F!w3$fPfTf8fL!#3{Klfhfdflf!$;E$!%WM,!#3{\j!s~,X!#3{oj!#3{%lfPfL!#3{\lO7S8}!#3{2}!#3{Nl!#3{Bl!x8&!+9&$\O!->M+fH!#4'9l!#3\0D!#4'9!sM2@!#4'9l!#4',\!#4'9l!#4'V!#A~p51!#A~$!yJ$fp+04g!#A~$i!#A~%H!#A~=!|8-l!#5?BnO4S8~O1fnQ7kQ8~!#5?>n!#5?Sn!#5??n!#5?;nO4fjff!#5?9n!#5?;nO4fJ!#5?9nO4fb!&wG$s!s|<t!s`;>f^!#5?9n!#5?Bn!#5?-6!#5?76!#5?9l!#5?%Z!#5?F!w3$fRfVf:fN!#5?Knfjfffnf!$;$$!%VD+:!#5?\l!s~,Z!#5?ol!#5?%nfRfN!#5?\nO7S90!#5?190!#5?Nn!#5?Bn!#5?/BQ1Af!-@Y+`Q!%&7$<!x5<!sM,F!#5F9!sM2B!#5F9n!#5F,^!#5F9n!#5FP!#3yAm!#3yBoO4S91O1foQ7kQ91!#3y>o!#3ySo!#3y?o!#3y;oO4fkfg!#3y9o!#3y;oO4fK!#3y9oO4fc!&uY$s!s|<t!s`;?f_!#3y9o!#3yBo!#3y-7!#3y77O3O3f3!#3y3m!#3y%[!#3yF!w3$fSfWf;fO!#3yKofkfgfof!$:j$!%UB+;!#3y\m!s~,[!#3yom!#3y%ofSfO!#3y\oO7S92!#3y22!#3yNo!#3yBo!#3y/_!#3r-K!#3r9o!#3K0G!#3r9!sM2C!#3r9o!#3r,_!#3r9o!#3rN!#B2q!+AR$4np!#B7&!+AR$4!+AR%4L!#B24!|#-o!#5-A51O4S93O1fqQ7kQ93!#5-=51!#5-R51!#5->51!#5-:51O4fmfi!#5-8!s^%q!s^;M!#5-8!sB$e!&sd$s!s|<t!s`;Afa!#5-8!s^%!#5-=51!#5--9!#5-79O3O3f5!#5-3o!#5-%]!#5-E!w3%fUfYf=fQ!#5-J5!0]R$qf!$:M$!%T9+=!#5-\o!s~,]!#5-oo!#5-$51fUfQ!#5-[51O7S94!#5-24!#5-M!w2$!#5->51!#B%4!-}L+`Q!%$_$<!x5<!sM,I!#558!sM3E!#558!sM&!sJ%a!#558!}\&!#55C!#3h750!#3hB2O4S95O1frQ7kQ95!#3h>2!#3hS2!#3h?2!#3h;2O4fnfj!#3h92!#3h;2O4fN!#3h92O4ff!&qv$s!s|<t!s`;Bfb!#3h92!#3hB2!#3h-:!#3h7:O3O3f6!#3h250!#3h%^!#3hF!0p+$VfZf>fRf2!#3hI2fnfjfrf!$:7$!%S7+>!#3h[50!s~,^!#3hn!v,$!t&%VfR!#3h\2O7S96!#3h26!#3hN2!#3hB2!#3h4:!#3h0N!#3h92!#3A0J!#3h9!sM2F!#3h92!#3h,b!#3h92!#3hF!#Aoq!+<F$52!#At'!+<F$5!+<F%4P!#Ao'!{u-2!#4|B4O4S97O1ftQ7kQ97!#4|>4!#4|S4!#4|?4!#4|;4O4fpfl!#4|94!#4|;4O4fP!#4|94O4fh!&p0$s!s|<t!s`;Dfd!#4|94!#4|B4!#4|-<!#4|7<O3O3f8!#4|32!#4|%`!#4|F!w3$fXf\f@fTf4!#4|I!w/$ftf!$9y$!%R5+@!#4|\2!s~,`!#4|o2!#4|%4fXfT!#4|\4O7S98!#4|28!#4|N4!#4|B4!#4|4<!#4|0P!#4|94!#4U0L!#4|9!sM2H!#4|94!#4|,d!#4|94!#4|@!zP03!#3WB5O4S99O1fuQ7kQ99!#3W>5!#3WS5!#3W?5!#3W;5O4fqfm!#3W95!#3W;5O4fQ!#3W95O4fi!&nB$s!s|<t!s`;Efe!#3W95!#3WB5!#3W-=!#3W7=O3O3f9!#3W33!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WG5fqfmfuf!$9c$!%Q3+A!#3W\3!s~,a!#3Wo3!#3W%5fYfU!#3W\5O7S9:!#3W2:!#3WN5!#3WB5!#3W4=!#3W0Q!#3W95!#300M!#3W9!sM2I!#3W95!#3W,e!#3W95!#3W>!#AMq!+7:$56p!#9o&!+7:$5!+7:%4!+7:%!{g'5!#4nB7O4S9;O1fwQ7kQ9;!#4n>7!#4nS7!#4n?7!#4n;7O4fsfo!#4n97!#4n;7O4fS!#4n97O4fk!&lW$s!s|<t!s`;Gfg!#4n97!#4nB7!#4n-?!#4n7?O3O3f;!#4n36!#4n%d!#4nF8O4O3f\f`fDfXf8f4!#4nG8ftfpfxf!$+S$!%Bj+D!#4n\6!s~,d!#4no6!#4n%8f\fX!#4n\8O7S9<!#4n2<!#4nN8!#4nB8!#4n4@O2S9=!#4q-T!#4q98!#4J0P!#4q98!#Aq3>!sM=!sJ%h!#4q98!#4q@!zQ-7!zQ&e!zQG9!zQ$]fafEfYf9f5!zQH9fufqfyfm!#<C%U!#<C&!zQ]7!s~,e!zQp7!zQ&9f]fY!zQ]9O7S9>!zQ3>!zQO9!zQC9!zQ5AO2S9?!zQ/U!zQ:9!z&1Q!zQ:9!#<k3>!sM=!sJ%i!zQ:9!zQ=!#<Bq!+,E$5:p!#4j&!+,E$5!+,E%4X!#<B09!{h&g!{hG;!{h$_fcfGf[f;f7!{hH<fxftf|fp!#7=%X!#7=&!{h]:!s~,h!{hp:!{h&<f`f\!{h]<O7S9@!{h3@!{hO<!{hC<!{h5!/Vf+!zK$X!{e:<!{>1T!{e:<!#7_3>!sM=!sJ%l!{e:<!{e?!yUB=fyfuf}fq!#6A%!%/B&I!yU];!s~,i!yUp;!yU&=faf]!yU]=O7S9!,Do29!,DoN5=!yUC=!yU5EO2S9B!yX/Y!yX:=!y11U!yX:=!#6f3>!sM=!sJ%m!yX:=!yX;!#6=q!'um$5>p!#3l&!'um$5!'um%4!'um$!zo@?f{fwp+01@fsf!$/y%!%E]&!zr]!t`$@f|fxfl!zrp>!zr&@fdf`!zr]@O7S9!,;z29!,;zN5@!zrC@!zr5!/^^+!yU$\!zo:@!zH1X!zo:@!#5p3>!sM=!sJ%p!zo:@!zo=!xoY?p+05Af}fyfm!xop!,Ak%5Afefa!xo]AO7S9D!xo3D!xoO!,AkB5A!xo5I!xo1]!xo:!,AS1Y!xo:A!#5/3>!sM=!sJ%q!xo:!,Az9!#4^q!'e$$5Bp!#3%&!'e$$5!'e$%4!'e$$!z-WAp+05C!#4v${fo!z1p!,%&%5Dfhfd!z1]DO7S9!,9Z29!,9ZN5!,%&B5D!z15L!z11`!z1:!,$j1\!z1:D!#4I3>!sM=!sJ%t!z1:!,%99!x#n!+vx%5Efife!x#]EO7S9F!x#3F!x#O!+vxB5E!x#5M!x#1a!x#:!+v`1]!x#:E!#3Y3>!sM=!sJ%u!x#:!+w/7!#30q!'S/$5Fp!#35&!'S/$5!'S/%4!'S/$!y>j!+lq%5Gfkfg!y>]HO7S9!,4C29!,4CN5!+]wB5H!y>5P!y>1d!y>:!+]_1`!y>:H!~f4>!sM=!sJ%x!y>:!+^-7!v{[IO7S9H!v{3H!v{OI!v{CI!v{5Q!v{1e!v{:I!vT1a!v{:I!}b4>!sM=!sJ%y!v{:I!v{5!}9r!'?a$5Jp!}>'!'?a$5!'?a%4!'?a$!x:WKO7!x72!siTLO7!xiOL!xiCL!xi5T!xi1h!xi:L!xB1d!xi:L!}54>!sM=!sJ%|!xi:L!xi7!vk_M!vkQ!+<XB5M!vk5U!vk1i!vk:!+<@1e!vk:M!|}4>!sM=!sJ%}!vk:!+<g3!|Tr!''x$5Np!|Y'!''x$5!''x%4!''x$!x&]O!x&Q!'{@B5P!x&5X!x&1l!x&:!'{$1h!x&:P!|>4>!sM=!sJ$p+01!'m395!'{R3!v%M!'o|B5Q!v%5Y!v%1m!v%:!'od1i!v%:Q!{T4>!sM=!v%+B!v%:!'p61!{-r!&o3$5Rp!{3'!&o3$5!&o3%5!&o3%!w@H!'dcB5T!w@5\!w@1p!w@:!'V=1l!w@:T!zj4>!sM=!w@+E!w@:!'Vg1!uN=U!uN5]!uN1q!uN:U!u#1m!uN:U!z74>!sM=!uN+!'Im9!sM%!yfz!&YH$5Vp!yk'!&YH$5!&YH%5!&YH$!ve9W!ve5`!ve1t!ve:X!v>1p!ve:X!y\4>!sM=!ve+!'0F9!sM%!y3/!u//a!u/1u!u/:!'1}1q!u/:Y!y=4>!sM=!u/+!&|c95!'2O,!xlr!&C,$5Z!xq+!&C,$5!&C,%5!&C,%!vF-c!vF1x!vF:!&pY1t!vF:\!xv4>!sM=!vF+!&cP95!&q',p!1HE%!/Be%?Q13O1!-\]'5]!sJ'!'e]$g00a=S9I!t1%!uI:]O4S9Jg05=^S9!,>O/!s<$?3S9L!s</!$6x8!sl$M!26e$9NQ!2]S&!$8-9!sT$O!sT&PO1S9Q!z},!t~+9MQ1W!2Ep$3Q9IQ9N!s?-g!s?&!w~0!#}NF!&h1%!%&?%!v;,=!tw<R!2TA+1Q9R!tJ/!tH$!ub'!$<9;]O!2U-&O!-yx%Q1Kg04F=S9S!sZ:^O4S9TO!s|$9TO1S9UO2g03@<S9VQ2c!vx:!s]$!08^%1!0ce%9IQ9P!u5'O!$<G9!u`$X!uJ'!-Nd'9XO2Q21Q9X!2:],6Q1iO1O1S9YO2S9Z!wJ+JQ20!$>a9]!2Nh&!w8+!$;{8!tV$[g04Q;S9\!xg%!u1&[g05@HS9]!s<4AdS9^!wi,[g05CAS9_O3S9`!yp-PQ1`g05D]!tB,O2S9ag05F4S9b!ySD!v}$cO3g05GH!sk1d!w90QQ2<!s\%!st$1`Q9aQ!t/F_O4O3S9eg05H_!sA,f!|8$fO3i2x1!-L~$xO2!t>+g05J6S9g!vo:Q!#N}$1!&$`$!wn&f0O2S9hQ21f0!2@K,<!xG%iO1O2S9jO2i2y1c!t@$yS9kg05KRS9!xQ&g04DgS9m!x_<!|s2!$Bz8!xa$n!~J-!x5&n!|A%!x%%`!~C,!}a9!wa$o!}S,S9p!sV'<!sV<qQ9LO3S9r!vk+!tw&r!vi<0O!#tx7!s$,!#4r0qQ!#6S&9rQ!#6CA!ta$s!#5m%t!#3_+9W!s:&uO1S9v!t57s!#6%1t!s?-!#6%E9c!#5j69o!s:%9p!#5@19U!#4|2Q!#4w;_O4S9w!#4w%wO1O2Q!#4o>_!yM%!#4l0u!v#,!#4l8!vX$x!#4l4x!#4l%xQ!#4TH^!#4TI!t>$yQ!#4O1yQ!#4J1yQ!#4E-yQ!#4@$z!x/-!uP$9aQ9eQ!#3H1v!#3HY!&_Q$9f!08[%!#3,-Q!#3$8^!#3$-9kQ!~<'Q!~79^!~7L!vD${!~75{!~7/zQ!~7B_O4!{&,!sP'<!sP;9LO3!~'H^!~'F!#Emq!1o\$5_p+05[p+05!1o\$5!1o\%5!1o\$!#C6A`O4S9|Q!#C11|Q!#C+F`!uj&!#B~B!sN'O1O!#3r4!t%9aO4S9}!#440!tj&}!#Av/}!#CB]a!#CBN!t`$~!tJ0~!#CBTa!#CB6!#5D<bO4S:0!#5D$:0O1S:!#5GB!sX$2!#5J3!we?aO4S:!u~%S:4!sQ&:3!#5r9!sT$5!#5r3:5!#5r$:5!#5rIa!#5rI!t>$6!#5r1:6!#5r1:6!#5r-:6!#5r$:7!z/,!uP%!#5KH!vc$8O3!#6C11|Q:!x,$!#6HWcO4O3S:9!#6KOa!#6KPa!#6KK!vu$:!#6K3::!#6K,:7Q!#6KA!vG$;!#A\,:<!sV'<!sV:!#6QLa!#6QG!#3QC!tr$=!#3Q6:=!~,/:=!#3QG!y-$!#3:3:;!s:%:<!~h2:!~LNcO4S:>!~L&>!#@jCc!#@j5!tC&2!~+&?!s7,!~+9!v;$@!~+5@!~+&@!~+Jb!~+J!t>$A!~+3A!~+3A!~+0A!~+&B!xb,!uP%9aQ:9!}[6?!}[\d!#@}Sb!}XQb!}XL!vI$C!}X5C!}X/B!}XCc!#@}Kc!}ROb!}RD!#@{q!1xB$5cp!#A$&!1xB$5!1xB%5A!#@{0!~i9dO4S:D!~i8D!~i0D!#?<]e!#?<NeO4S:E!tJ0E!#?<Te!#?<PfO4S:F!#3n%FO1S:G!#3qA!sX$H!#?<O!uP$I!#46%J!uS'I!#469!sT$K!#464K!#46%K!#46Ie!#46I!t>$L!#462L!#462L!#46/L!#46%M!#46,!uP$!#3bH!vc$N!#?<7J!#4_[g!#?<$O!#4bOe!#4bPe!#4bK!vu$P!#4b4P!#4b-M!#4bB!vG$Q!#?<-R!sV'<!sV:!#4hLe!#4hE!#>78N!#>77Q!#>7%R!}c2:G!}GMgO4S:S!}G&S!#>7Cg!#>7<H!}#&T!s7,!}#9!w&$U!}#5U!}#&U!}#Jf!}#J!t>$V!}#3V!}#3V!}#0V!}#&W!}#-T!|&&:O!|V6T!|V\hO4S:X!#>:Qf!|VQf!|VL!vL$Y!|V5Y!|V/W!|VCg!#>:Kg!|POf!|PB!#>8q!2$T$5gp!#>=&!2$T$5!2$T%5E!$'R,!}g1X!#<vLiO4S:Z!#<v/Z!#<vTi!#<vPjO4S:[!~U&[O1S:\!~XB!sX$]!#<vO!uP$^!~u&_!uS'^!~u:!sT$`!~u5`!~u&`!~uJi!~uJ!t>$a!~u3a!~u3a!~u0a!~u&b!~u-!uP$!~IIj!#IZ$!#3C3_!#3C[k!#<s$c!#3COi!#3CPi!#3CK!vr$d!#3C4d!#3C-b!#3CB!z%$e!#<s-fQ!#3I>j!#3INi!#3IC!#:s-e!#<Q%f!#<Q2\!|zMkO4S:g!|z&g!#<QCk!#<Q<]!|Z&h!s7,!|Z9!v`$i!|Z5i!|Z&i!|ZJj!|ZJ!t>$j!|Z3j!|Z3j!|Z0j!|Z&k!|Z-h!{`&:c!|46h!|4\l!#SbSj!|1Qj!|1L!vI$l!|15l!|1/k!|1Ck!#<NKk!|'Oj!|'@!#<Lp6!20j$5kp!#<Q&!20j$5!20j%5I!#m[1=!xH:S:m!#<+/m!#<+Tm!#<+PnO4S:n!~0&nO1S:o!~3B!sX$p!#<+OmO4S:q!~P&r!uS'q!~P:!sT$s!~P5s!~P&s!~PJm!~PJ!t>$t!~P3t!~P3t!~P0t!~P&u!~P-r!}|Mn!#<+9r!~v\o!#<+$v!~yPm!~yQm!~yL!vr$w!~y5w!~y/u!~yCn!~yLn!~yOm!~yB!#;c-o!|YMoO4S:x!|Y&x!#;cCo!#;c<p!|9&y!s7,!|99!}B$z!|95z!|9&z!|9Jn!|9J!t>${!|93{!|93{!|90{!|9&|!|9-y!{?&:v!{k6y!{k[60!#;cSn!{hQn!{hL!vI$}!{h5}!{h/|!{hCo!{hLo!{hOn!{h>!#;aq!29}$5op!#;f&!29}$5!29}%5!29}%!#:vB!xI$!#:vL61O4S:~!}C&~!}CC!sU$;0!}F:;0!}F%;1!s7,!}F8!sm%2!}F4;!vu$1Q;2!}FI61!}FI!t>%3!}F2;3!}F2;3!}F/;3!}F%;4!}F,!uP%!|rI2!#:Y8;1!}l\3O4O3S;5!}oO61!}oP!vp%!}oG!vr%6!}o4;6!}o-;4!}oB62!}oK!sP$!}oK!ul%!}o<!#BgB62O4S;7!{4&8!uP'7!{4:!sT$9!{459!{4&9!{4J2!{4J!t>$:!{43:!{43:!{40:!{4&;!{4-8!z:&;5!zf68!zf\4!#9TR62!zcQ2!zcL!vI$<!zc5<!zc/;!zcC3!zcL3!zcO2!zc<!#9Rq!2Az$63!#9W&6!2Az$6!2Az%5Q!#zm1n!xD:S;!$-B/;=!{w:!%yB%!{t0!sP95O4S;>!|6&>!|6J5!|6J!t'$?!|63?!|63?!|60?!|6&@!|6,!v4?5!x2&S;A!|/M6!#8i9A!}%\7!#8i$B!}+P5!}+Q5!}+L!w?$!$+{4;!$+{-;@!}+C6!}+L6!}+O5!}+>!znD6O4S;D!zn&D!znJ6!znJ!t'$E!zn3E!zn3E!zn0E!zn&F!znI6!zn+G!yt&;B!zH6G!zH\8!#8KS6!zEQ6!zEL!vn$H!zE5H!zE/F!zEC7!zEL7!zEO6!zE:!#8Iq!2Il$67p!#8N%6!2Il$6!2Il%5!2Il%!{\A8O4S;I!{\&I!{\J9!{\J9O4S;J!{\3J!{\3J!{\0J!{\&K!{\I9!{\+L!{0M:!#7L9L!|&\;!#7L$M!|,P9!|,Q9!|,L!w?$N!|,5N!|,/K!|,C:!|,L:!|,O9!|,<!z4A:!z4J:O4S;O!z43O!z43O!z40O!z4&P!z4I:!z4+Q!y:&;M!yf6Q!yf\<!#6jS:!ycQ:!ycL!vn$R!yc5R!yc/P!ycC;!ycL;!ycO:!yc8!#6hq!2Q:$6;p!#6m&!2Q:$6!2Q:%5!2Q:$!zz?<!zzJ=O4S;S!zz3S!zz3S!zz0S!zz&T!zzI=!zz+U!zNM>!#609U!{H\?!#60$V!{KP=!{KQ=!{KL!w?$W!{K5W!{K/T!{KC>!{KL>!{KO=!{K:!yeD>O4S;X!ye3X!ye3X!ye0X!ye&Y!yeI>!ye+Z!xk&;V!y?6Z!y?\@!#5aS>!y<Q>!y<L!vn$[!y<5[!y</Y!y<C?!y<L?!y<O>!y<6!#5_q!2XK$6?p!#5d&!2XK$6!2XK%5]!#Vl1u!x>:S;\!zS3\!zS3\!zS0\!zS$!zPIA!zP+]!y|MB!#579]!zv\C!#57$^!zyPA!zyQA!zyLAO4S;_!zy5_!zy-!w|?AO4!wI$!{CCB!{CLB!{COA!{C8!xvAB!xv+`!w|&;^!xP6`!xP\D!#4HSB!xMQB!xMLBO4S;a!xM5a!xMJB!xMJC!xMLC!xMOB!xM4!#4hq!2_E$6Cp!#4m&!2_E$6!2_E%5!2_E-!yd9D!tq&!y5ME!#3Y8!t3?E!u~'!zQ[G!zQTE!zQQE!zQLEO4S;b!zQ5b!zQJE!zQJF!zQLF!zQOE!zQ6!x-DF!x-cH!x-TF!x-QF!x-LFO4S;c!x-5c!x-JF!x-JG!x-LG!x-OF!x-2!#3Wq!2el$6Gp!#3\&!2el$6!2el%5e!$'[0!yE9H!yEcJ!yETI!yEQI!yELIO4S;!$OT4;d!yEJI!yEJJ!yELJ!yEOI!yE4!v`;J!v`QJ!v`LJO4S;e!v`5e!v`JJ!v`JK!v`LK!v`OJ!v`0!|}r!2jG$6Kp!}&'!2jG$6!2jG%5!2jG$!ww9L!wwQM!wwLMO4S;f!ww5f!wwJM!wwJN!wwLN!wwOM!ww2!vAMN!vALNO4S;g!vA5g!vAJN!vAJO!vALO!vAON!vA-!{8r!2mz$6Op!{='!2mz$6!2mz%5m!%tQ&!wXHP!wXLQO4S;h!wX5h!wXJQ!wXJR!wXLR!wXOQ!wX-fj!%hy8!sx$!#~0$!#ek$!$AI;SO4S;iO1S;jO!#uZ$jQ6v!{u'!sf+9SQ!sL%k!1EG$;k!$AA?!s|$lO2S;m!sq0g05LiS;nQ2kO1Q7k!s{&!1a/%;oQ2k!sV&g05MFS;p!3VU8!t/%!+kL%;p!#hB9S!$Cu$!u=-;l!u[&l!u[46o!#xo9!t9$!1g1%;r!x@$!4uo=!5F;5O1S;s!t;';p!%/88!t{,;!%sj9!uE5g05NbS;t!u+<u!ud&uQ!4+x+;!%n;9!tO1>!sHC!&uh7!sH1t!sHBg05P:S;v!x%I!%iy7!u]%w!u]&w!u]-!|P$g05QRS;x!s`:Q26!5G-$NjS;y!sf$0O2!|=$!}m%n!1D7&2000!$tm%;p!~u:!u%5!%3iD!u6%zO3S;{!u;&{!%d~,;O1S;|O2S;}!}H3g05RiS;~!t0-!sn$<0!zh%<0Q!}20!s^-T@S<1!s^4!sQ$1Q<2Q!t;&!#I0';qQ3x!$MI$JQ!s`0!uJ9!%z\$!~}?TO4S<3O2!#5F&!wy&!t?+!$f{%!$Nb'nQ11!#8N'g05UWS<4!tI;2!$Ne%6!sq$y!#3G9T!3bv$2S<5!x\'Q2c!x_1Q!tr$!#Wb+g05VlS<6!ye;!t|7!#:L9!tw4<5!xc'!z64!tU3!#;Y%!%f1$21!%f1&<7Q9!+vV&yS<8Q!4V[+!'&P>!zv$3S<9!{E%2!u7'<9O2Q;|O2!{X$r!{X<O2!s$Q!#?'q!2~>$6Tp+06Pp+06!2~>$6!2~>%62!$1z&!#;NAUO4O1S<:!{l&:!#;K9!sc9VO4S<;O1S<<!}4&<!{f@!sV$=O2S<>!t31!#;`,!sv%?!sv&?!#;`+Q!#;[;!s}$@!#;[AV!#4U3<=!uk&=!#;[L!t9$A!tk&AQ!#:~EV!#:~C!th5!#:y8!tJ$B!u&&B!#:yFV!#:yCV!#:yCV!#:yC!sH/!#:t8V!#:tI!uX$C!uX&C!#:t2Q!#:o8V!#:o&Q;y!s\$!#:j]V!#:jV!u+$DO3S<E!u1&EQ!#:W4Q!#:R/!sV%F!y_&FQ!{w0!z`,1!sY4G!t1&G!#:M3<@!#:MPWO4S<HO3S<I!}k@!sN$JO2S<K!#:V9<=!#:V>Q!#:Q8W!#:QK!tO$L!#:T%M!#:T=J!#8}0!#:O8V!#:OP!tu4<M!#:O=J!#:O6!#:1LV!#:1$N!#:12N!#:1CV!#:1X!#83F!wE$OO1S<P!zm&PQ<KO!#7f;!sQ$Q!sQ&Q!#7f0<L!#7LAW!#7L4J!{X&J!#7LL!u%$R!tQ&R!#7LFW!#7LCW!#7LI!tJ$S!u&&S!#7LFW!#7LCW!#7LCW!#7LCW!#7LCW!#7LI!uX$T!uX&T!#7LIW!#7L/T!#7L_W!#7L@!#5'$!%I}%<U!#72D!sV$!2:^%<V!{C1!zF,!$LZ%<I!#6x4L!#6xPX!#JGCXO4S<WO!#JG:<J!#6oUX!#6oKX!#JB'X!#6l=W!#6lFW!#6lP!tr4<X!#6l=W!#6l`W!#6l$Y!#6l2Y!#6lCW!#6lT!#Iuq!3AT$6Xp!#Iz&!3AT$6!3AT%66!#Iu0!#8';YO4O1S<Z!{c&Z!zT@Y!wd%!#8G9!t/9Z!t/%!2_i%<[!#IFFZO4S<\!#8xAZ!~c5n!ss<]!}r&]!#9:L!s^$^!u,&^!#9:FZ!#9:CZ!#9:I!tJ$_!u&&_!#9:FZ!#9:CZ!#9:CZ!#9:CZ!#9:CZ!#9:I!uX$!%NQ%<`!#9:IZ!#9:/`!#9:_Z!#9:@7!{3;S<aO3S<b!u1&b!#9TD!sV$c!y_&c!|o&<]!|X0!#9\+1!sa4!2Ls%<d!#9n4\!#9nP[O4S<eO3S<f!~F@!sN$gO2S<h!#9w:]!#9wU[!#9wK!tO$i!#9z%j!#9z=g!#9zFZ!#9zP!tu4<j!#9z=g!#9z`Z!#9z$k!#9z2k!#9zCZ!#9zV!#7]K[!#7]$l!zu&l!#I=1i!#7CA[!|l4<g!{,&g!#7%L!xu$m!tQ&m!#7%F[!#7%C[!#7%I!tJ$n!u&&n!#7%F[!#7%C[!#7%C[!#7%C[!#7%C[!#7%I!uX$o!uX&o!#7%I[!#7%/o!#7%_[!#7%@!#4X$p!to&p!#6gD!sV$q!yE&qQ<hO!#6_6f!sw&f!#6M4i!#6MP\!#I=C\O4S<rO!#I=;g!#6DU\!#6DK\!#I='s!#6A=r!#6AF[!#6AP!tr4<s!#6A=r!#6A`[!#6A$t!#6A2t!#6AC[!#6AR!#I;q!3]>$6\p!#I@&!3]>$6!3]>%6:!#I;,!#7XC]!#7X$u!{f&u!#H7F^O4S<v!#7rA^!}]5n!ss<!#z1%<w!#84L!s^$x!u,&x!#84F^!#84C^!#84I!tJ$y!u&&y!#84F^!#84C^!#84C^!#84C^!#84C^!#84I!uX$!%QI%<z!#84I^!#84/z!#84_^!#84@!#6Y8!u+${O3S<|!u1&|!#8ND!sV$}!y_&}!#H7&w!}q'!#8V11!sa4~!t9&~!#8h4v!#8hP_O4S=0O3S=1!#8n?!sN$2O2S=3!#8q:w!#8qU_!#8qK!tO$!#8t%=!#~O==2!#8tF^!#8tP!tu4=!#~J=!tP3!#8tR^O4O3S=6!#8t1=6!#8tC^!#8tT!{u$=4!#6WA_!|$4=!sd$1Q=2!#6=L!x1$7!{\%=7!#6=F_!#6=C_!#6=I!tJ$8!u&&8!#6=F_!#6=C_!#6=C_!#6=C_!#6=C_!#6=I!uX$!%N2%=9!#6=I_!#6=-=9!#6=__!#6=@!#3l$!$'D%=:!#5{C!sV%;!yE&;Q=3O!#5s5=1!sw&1!#5a3!#34$!#5aL`!#GKC`O4S=<O!#GK:=2!#5XU`!#5XK`!#GK&==!#5U=<!#5UF_!#5UP!tr4==!#5U=<!#5U`!&u]$=>!#5U2>!#5UC_!#5UP!#GIq!3wD$6`p!#GN&!3wD$6!3wD%6!3wD$!#F_;aO!#7'Bb!|n5n!sN:S=?!{}&?!#7EL!s^$!3V<%=@!#7EFb!#7ECb!#7EI!tJ$A!u&&A!#7EFb!#7ECb!#7ECb!#7ECb!#7ECb!#7EI!uX$!$5%%=B!#7EIb!#7E/B!#7E_b!#7E@!#5j8!u+$CO3S=!%O\%=D!#7_D!sV$E!y_&E!#6P%=?!}+'!#F\=!sa%F!t9&F!#7y3!|I9!5UM&!#88KcO4S=GO3S=H!#8>?!sN$IO2S=J!#8A:?!#8AUc!#8AK!tO$K!#8D%L!#8D=I!#8DFb!#8DP!tu4=L!#8D=I!#8D`b!#8D$M!#8D2M!#8DCb!#8DR!#6a=c!|24=!$&&%=I!#6GL!w|$N!{f&N!#6GFc!#6GCc!#6GI!tJ$O!u&&O!#6GFc!#6GCc!#6GCc!#6GCc!#6GCc!#6GI!uX$P!uX&P!#6GIc!#6G/P!#6G_c!#6G@!#3_$Q!to&Q!#6,D!sV$!$7i%=RQ=JO!#5}5=H!sw&H!#Ff4K!#5TPd!#FfCdO4S=SO!#Ff;I!#5KUd!#5KKd!#Ff'T!#5H=S!#5HFc!#5HP!tr4=T!#5H=S!#5H`!&yY$=U!#5H2U!#5HCc!#5HN!#Fdq!4:%$6dp!#Fi&!4:%$6!4:%%6B!#Fd&!#6_8e!|J5!z@8fO4S=V!{Y&V!#6yL!s^$W!|Z&W!#6yFf!#6yCf!#6yI!tJ$!'Fr%=X!#6yFf!#6yCf!#6yCf!#6yCf!#6yCf!#6yI!uX$Y!uX&Y!#6yIf!#6y/Y!#6y_f!#6y@!#5F8!u+$ZO3S=[!u1&[!#7;D!sV$\!y_&\!#FB&V!|b'!#FB>!sa$!$7,%=]!#FBIf!#FBRgO4S=^O3S=_!#7r?!sN$`O2S=a!#7u:V!#7uUg!#7uK!tO$b!#7x%c!#7x=`!#7xFf!#7xP!tu4=c!#7x=`!#7x`f!#7x$d!#7x2d!#7xCf!#7xP!#>V-!$9P%=`!#5{L!wX$e!{B&e!#5{Fg!#5{Cg!#5{I!tJ$!$$g%=f!#5{Fg!#5{Cg!#5{Cg!#5{Cg!#5{Cg!#5{I!uX$!$2a%=g!#5{Ig!#5{/g!#5{_g!#5{@!#3;$h!to&h!#5aD!sV$i!yE&iQ=aO!#5Y5=!$CJ%=_!#Ev4b!#50Ph!#EvChO4S=jO!#Ev;`!#5#Uh!#5#Kh!#Ev'k!#4|=j!#4|Fg!#4|P!tr4=k!#4|=j!#4|`!'$;$=l!#4|2l!#4|Cg!#4|L!#Etqo!#Et$hp!#Ey&e!#Et$g!#Et%F!$P:0!yt9iO4S=m!{5&m!#6ULjO4S=n!|6&n!#6UFj!#6UCj!#6UI!tJ$!$;$%=o!#6UFj!#6UCj!#6UCj!#6UCj!#6UCj!#6UI!uX$!$;i%=p!#6UIj!#6U/p!#6U_jO!#ERU!u+$qO3S=r!u1&r!#6oD!sV$s!y_&s!#5`?!t-$t!|Z'!#El>!s{$!%2L%=u!#ElIj!#ElRkO4S=vO3S=w!u-@!sN$xO2S=y!#7k:t!#7kUk!#7kK!tO$z!#7n%{!#7n=x!#7nFj!#7nP!tu4={!#7n=x!#7n`j!#7n$|!#7n2|!#7nCj!#7nN!#5uC!w8$!$4b%=}!#5uFk!#5uCk!#5uI!tJ$!$5K%=~!#5uFk!#5uCk!#5uCk!#5uCk!#5uCk!#5uIkO4S>!|R$1Q>0!#5uIk!#5u->0!#5u_k!#5u@!~s$>!$'3%>1!#5[D!sV$2!yE%>2Q=yO!#595=!$Bc%=w!#EL4z!#4hPl!#ELClO4S>!%:1<=x!#4_Ul!#4_Kl!#EL&>4!#4\<>3!#4\Fk!#4\P!tr4>4!#4\<>3!#4\`!'0l$>5!#4\1>5!#4\Ck!#4\J!#EJp73!#EJ$lp!#EO&i!#EJ$k!#EJ%J!#EJ,!#5s;mO4S>6!{T&6!#5sFn!#5sCn!#5sInO4S>!41]%>7!#5sFn!#5sCn!#5sCn!#5sCn!#5sCn!#5sI!uX$!$=S%>8!#5sIn!#5s/8!#5s_nO!#DjU!u+$9O3S>!$;;%>!$;;D!sV%!$;;%>;!#4~?!t-$<!{z'!#Dj=!s{%!%>A%>=!#DjIn!#DjRoO4S>>O3S>?!u-@!sN$@O2S>A!#719><!#71Uo!#71K!tO$B!#74%C!#74=@!#74Fn!#74P!tu4>C!#74=@!#74`n!#74$D!#742D!#74Cn!#74L!#5;=o!#5;Co!#5;I!wz$!%?[%>E!#5;Fo!#5;Co!#5;Co!#5;Co!#5;Co!#5;I!uX$!$5Q%>F!#5;Io!#5;/F!#5;_o!#5;@!~9%!%Bs%>G!#4yD!sV$H!#4y%HQ>AO!#4W5>!$@7%>?!#4E3!}Y%!#4-K70!#D0B70O4S>IO!#D0:>@!#3}T70!#3}J70!#D0'J!#3z=!$7pGo!#3zO!tr5>J!#3z=!$7pa!'8p$>K!#3z2K!#3zCo!#3zH!#D-q7O1!vB$p!#D3&m!#D-$o!#D-%N!$%H'!#59671!#59B72!#59H72O4S>L!{u&L!#59E!t$,!#59:!sH0!#597!sH1t!sHC!#597!uX6!#597!uX%M!uX&M!#59H72!#59/M!#59^!tw6!#CND!u+%NO3S>!$<F%>O!#5SD!sV$!%Jd%>P!#4D?!t-$!+Q{,!#CN<!s{$R!tS&R!#CNH!v^$!#6FO3O4S>SO3S>T!u-@!sN$UO2S>V!#6O:Q!#6OU3!#6OK!tO$W!#6R%!%CF=>U!#6RE!vF$!#6RM!tu4>!%CF=!tP3!#6RQ!zv$3S>!%CF2>!%CFC!{X%O!#6RE!#4o=3!#4oI!wV$Z!z]&Z!#4oF3!#4oC3!#4oC3!#4oC3!#4oC3!#4oI!uX$!$3L%>[!#4oI3!#4o/[!#4o_3!#4o@!}m%\!to&\!#4UD!sV$!4_F%>]Q>VO!#C&6!%R`%>T!#C&4W!#3bP4!#C&C4O4S>^O!#C&;U!#3YU4!#3YK4!#C&'_!#3V=^!#3VF3!#3VP!tr4>_!#3V=^!#3V`!'AA$>`!#3V2`!#3VC3!#3VF!#C$q;!#C$$4p!#C,%71O:!tZ$!#C$%R!#C$&!#4m85!#4mI6O4S>a!{Q&a!#4mF6!#4mC6!#4mC6!#4mC6!#4mC6!#4mI!uX$!%IF%>b!#4mI6!#4m/b!#4m_6!#B^V!u+$cO3S>!%J>%>d!#5/D!sV$!$;&%>e!#3x?!t-$f!zx'!#B^>!s{$!$8%%>g!#B^I6!#B^R7O4S>hO3S>i!u-@!sN$jO2S>k!#6':f!#6'U7!#6'K!tO$l!#6-%m!#6-=!$5bF!vF$!#6-M!tu4>m!#6-=!$5b`!zv$3S>n!#6-2n!#6-C6!#6-H!#4KC!w2$!$2?%>!$2?F!v?$!#4K@7!#4KC7!#4KC7!#4KC7!#4KI!uX$!$2?%>!$2?I77!#4K/!$2?_!tw6!#B:0!}I$q!to&q!#41D!sV$!&>T%>rQ>kO!#B:6!'yW%>i!#B:4l!#3>P8!#B:C8O4S>sO!#B:;j!#35U8!#35K8!#B:'t!#32=s!#32F7!#32P!tr4>t!#32=s!#32`!'Jj$>u!#322u!#32C7!#32D!#B8q?!#B8$8p!#B=&5!#B8$7!#B8%V!$Af0!#4I89O4S>v!{,&v!#4IF:!#4IC:!#4IC:!#4IC:!#4IC:!#4II:O4S>!$-%%>w!#4II:!#4I/!&Dg_!tw6!#AnE!u+$xO3S>!%Im%>y!#4cD!sV$z!#4c%z!#3T?!t-${O!#:`-!#An9!s{$!%F]%>|!#AnI:!#AnR;O4S>}O3S>~!u-@;O4S?0O2S?1!#5_:{!#5_U;!#5_K!tO$2!#5b$?3!#5b<?0!#5bF:!#5bP!tu4?3!#5b<!tP3!#5bR:O4O3S?4!#5b1?4!#5bC:!#5bF!#3i=;!#3iC;!#3iC;!#3iC;!#3iC;!#3iI!y&$!+pe%?5!#3iI;!#3i-?5!#3i_;!#A4A}O3S?!4^i%?6!#3OD!sV$!%H{%?7Q?1O!#A46!$Br%>!%Q?4!|/%!~\M<!#A4C<O4S?8O!#A4:?0!~SV<!~SL<!#A4&?9!~P>8!~PG;!~PQ!tr4?9!~P>8!~Pa!'TR$?:!~P3:!~PD;!~PC!#A2qC!#A2$<p!#A7&9!#A2$;!#A2%Z!#\D'!#3g7=!#3gC>!#3gC>!#3gC>!#3gC>!#3gI>O4S?;!}v&;!#3gI>!#3g/;!#3g_>!#@RV!u+$<O3S?!$9u%?=!#4%C!sV%>!#4%%>!~r@!t-$!%?@F!s{%!+v$%?@!#@RI>!#@RR?O4S?AO3S?B!u-@!sN$CO2S?D!#4}:!%?@U7?!#4}K!tO$E!#5$%F!#5$=C!#5$F>!#5$P!tu4?F!#5$=C!#5$`>!#5$$G!#5$2G!#5$C>!#5$D!#3E=?!#3EC?!#3EC?!#3EC?!#3EI!x^$!%9:%?H!#3EI?!#3E/H!#3E_?!#3E@!|C%!%BK%?I!#3'D!sV$J!#3'%JQ?DO!~a6?!%N/%?B!#@-4E!~8Q@!#@-C@O4S?KO!#@-;C!~/V@!~/L@!#@-'!%JF=!tm$!~+D?!~+Q!tr4?!%JF=!tP3!~+S!'^P$?!%JF2?!%JFC!z?%O!~&>!#@+oG!#@+$@p!#@1&=!#@+$?!#@+%^!#@+'!#3C7A!#3CCB!#3CCB!#3CCB!#3CIBO4S?N!|Y&N!#3CIB!#3C/N!#3C_B!#?bV!u+$OO3S?!%JL%?P!#3]D!sV$!&Zq%?Q!~N@!t-$R!yT'!#?b>!s{$!&Xw%?S!#?bIB!#?bRCO4S?TO3S?U!u-@!sN$VO2S?W!#4Y:R!#4YUC!#4YK!tO$X!#4\%Y!#4\=V!#4\FB!#4\P!tu4?Y!#4\=V!#4\`B!#4\$Z!#4\2Z!#4\CB!#4\B!~y>C!~yDC!~yDC!~yJ!x:$!$5h%?!$5hJC!~y0!$5h`C!#?>A!{w$!$5h%?!$5hD!sV%!$5h%?]Q?WO!#?>6!&_Y%?U!#?>4X!}lQD!#?>CDO4S?!$5h<?!%CEU!tD$!}cID!#?>'!$5h=?!$5hGC!}`Q!tr4?!$5h=?!$5ha!'hW$?!$5h2?!$5hDC!}`?!#?<qK!#?<$Dp!#?A&A!#?<$C!#?<%b!$Qb'!~w8E!~wDF!~wDF!~wJFO4S?!$6L%?a!~wJF!~w0a!~w`F!#>rV!u+$bO3S?c!u1&c!#39D!sV$d!#39%d!~&@!t-$e!y2'!#>r>!s{$!%GO%?f!#>rIF!#>rRGO4S?gO3S?h!u-@!sN$iO2S?j!#45:e!#45UG!#45K!tO$k!#48%l!#48=i!#48FF!#48P!tu4?l!#48=i!#48`F!#48$m!#482m!#48CF!#48@!~U>G!~UDG!~UJ!wn$!&VK%?n!~UJG!~U0n!~U`G!#>NA!{S$!$6G%?o!~;E!sV$p!~;&pQ?jO!#>N6!%Me%?h!#>N4k!}HQH!#>NCHO4S?qO!#>N;i!}?VH!}?LH!#>N'r!}<>q!}<GG!}<Q!tr4?r!}<>q!}<aG!}<%s!}<3s!}<DG!}<=!#>LqO!#>L$Hp!#>Q&E!#>L$G!#>L%f!#>L'!~S8I!~SDJ!~SJJO4S?!65e%?t!~SJJ!~S0t!~S`J!#>&V!u+$uO3S?!$4k%?v!~mE!sV$w!~m&!%Fb?!t-%x!xh'!#>&>!s{$!$1[%?y!#>&IJ!#>&RKO4S?zO3S?{!u-@!sN$|O2S?}!#3i:!%;1U7K!#3iK!tO$~!#3l$@0!#3l=|!#3lFJ!#3lP!tu4@0!#3l=|!#3l`JO4O3S@1!#3l1@1!#3lCJ!#3l>!~1>K!~1JKO4S@!ss$1Q@2!~1JK!~1/@2!~1`K!#=^AzO3S@3!to&3!}oE!sV$4!}o%@4Q?}!}M7?!'YY%?{!#=^4~!||QL!#=^CLO4S@5O!#=^;|!|sVL!|sLL!#=^&@6!|p=!tm$!|pDK!|pQ!tr4@6!|p=!tP3!|pSK!|p%7!|p37!|pDK!|p;!#=\q!9XG$7Lp!#=a&!9XG$7K!#=\%j!#=\&!~/9M!~/JNO4S@!%A:%@!%A:I7N!~/0!%A:_7N!#=:V!u+$9O3S@!%A:%@!%A:D!sV%!%A:%@!%A:?!t-%!%A:F!s{%!$-C%@!%A:I!v^$!#3<OOO4S@>O3S@!%A:?!sN%@O2S@!%A::@!%A:U7O!#3EK!tO$!%A:%@!%A:=@!%A:F!vF$!#3HM!tu4@!%A:=@!%A:`!zv$3S@!%A:2@!%A:C!{X%!#3H8!}eD!v~$!%@>%@E!}eJO!}e0E!}e`O!}eA!zc%!%?U%@F!}KE!sV$G!}K&GQ@!%=d7@!%=d%@!%=d4@!%=dQP!#<nCPO4S@HO!#<n:@!%=dVP!|OLP!#<n'I!|L>H!|LGO!|LQ!tr4@I!|L>H!|LaO!|L%J!|L3J!|LDO!|L9!#<lq!9le$7Pp!#<q&!9le$7O!#<l%n!$^@0!}c9QO4S@!-$L%@K!}cJR!}c/!s~9!sI$!}z^R!#<aVRO4S@LO3S@!%<X%@M!~<E!sV$!&Qi%@N!},@!t-$OO!#<aE!s{$!$'B%@P!#<aIR!#<aRSO4S@QO3S@R!u-@!sN$SO2S@T!#38:O!#38US!#38K!tO$U!#3;%V!#3;=!&LIF!vF$!#3;M!tu4@V!#3;=!&LI`!zv$3S@W!#3;2W!#3;CR!#3;:!}BAS!}BES!}Bb!++&A!z@%!&It%@X!}$E!sV$Y!}$&YQ@T!|^7@!%Cs%@!%Cs4!y`%!|5M!+'9C7TO4S@ZO!#<>;S!|+V!+'4K7!+'4'@[!|%>Z!|%G!+'/P!tr5@[!|%>Z!|%a!+&i$@\!|%3\!|%D!+&i7!#<<q!+&I$7Tp!#<A&!+&I$7!+&I%7!+&I$!}@?U!}@EU!}@b!'zXV7VO4S@]O3S@^!|a&^!}ZE!sV$_!}Z&!&M}?!t-%!-s6,!#;\<!s{$!$&7%@a!#;\IV!#;\RWO4S@bO3S@c!u-@!sN$dO2S@e!~V;!&B+U7!'{9K!tO%f!~Y&g!~Y>d!~YG!'{9P!tu5@g!~Y>d!~Ya!'{9$@h!~Y3h!~YD!'{97!|2@!'s>A!y0%!%-9%@i!{pE!sV$j!{p&jQ@e!{N7@!$0B%@c!#:L4f!z}Q!'s>C7XO4S@kO!#:L;d!ztV!'s>K7!'s>'@!$-J=!tm$!zqD!'s>P!tr5@!$-J=!tP3!zqS!'s>$@!$-J2@!$-JD!'s>5!#:Jq!'rv$7Xp!#:O&!'rv$7!'rv%76!#|+'!|08Y!#9<VZO4S@nO3S@!$,X%@!$,XD!sV%!$,X%@p!{;@!t-$qO!#9<E!s{$!&E&%@r!#9<IZ!#9<R[O4S@sO3S@t!u-@!sN$uO2S@v!}F;q!}FV!'jeK!tO%w!}I&x!}I>u!}IG!'jeP!tu5@x!}I>u!}Ia!'je$@y!}I3y!}ID!'je5!{f=!xd%!'ST%@z!{LE!sV${!{L&{Q@v!{&7@!$,;%@t!#8p4w!zYQ!'bqC7\O4S@|O!#8p;u!zPV!'bqK7!'bq'@}!zM>!$%8G!'bqP!tr5@}!zM>!$%8a!'bq$@~!zM3~!zMD!'bq3!#8nq!'bQ$7\p!#8s&!'bQ$7!'bQ%7:!&[R1!#8LD]!ub$A!y_$1QA0!{{D!sm9^O4SA1O3SA!{g$JQA2!{-@!sV$3O!#8cD!s{%4!tm&4!#8cI^!#8cR_O4SA5O3SA6!u-@!sN$7O2SA8!}9:A3!}9V!'[9K!tO%9!}<%A:!}<=A7!}<G!'[9P!tu5A:!}<=!tP3!}<S!'[9$A;!}<2A;!}<D!'[93!{4=!xb%!+We%A<QA8!zP7A!%8r%A6!z>4!wR%!z#M!'SWC7`O4SA=O!#81:A7!yvV!'SWK7!'SW'A>!ys>=!ysG!'SWP!tr5A>!ys>=!ysa!'SW$A?!ys3?!ysD!'SW1!#8/q!'S7$7`p!#84&!'S7$7!'S7%7>!%Qs1!#7@Da!u`%!'Qz%A@!z:@!/0M$!#7:B!t79!'F+$A!'Qg%AA!#7QI!'KoR7!'8r$A!%3R@cO4SAC!|S<!s[9!-~R'!|jP!'L$K!tc%D!|m&E!|m>!%3fG!'L$P!tu5AE!|m>!%3fa!xz&F!|m3F!|mD!'L$1!#703!%-{%A!%-{4!vx%!y^M!'CyC7dO4SAG!y[<A!%-{V!'CyK7!'Cy'AH!yA>G!yAG!'CyP!tr5AH!yA>G!yAa!~,&I!yA3I!yAD!'Cy/!#7-q!'CY$7dp!#73&!'CY$7!'CY%7B!#7-&!#5xNe!ua%!+]h%AJ!#5xIe!#5xRf!{@DfO4SA!%7=<AK!{@V!';DK7g!{@+!%7==!u/9gO4SAM!{ZG!';[P!u45A!%7W=!tP3!{ZS!';[$A!+fg2A!+fgC7!';[/!wz1M!wzV!'2?K7!'2?'AO!wzShO4SAP!wzG!'2YP!u45AO!wz>P!wza!'2Y$AQ!wz3Q!wzD!'2Y,!#4Tq!'29$7hp!#4Y&!'29$7!'29%7!'29$!#A+Ai!#A+Wj!yPL!'&N%2!yMS!-os%!yJC!'$5P7!'&+K7k!u-'!yi<!u-9!-vx3!z$S!'$k$AR!z$3R!z$D!'$k,!vO=!&v$P7!&wtK7l!vOZl!vOc!&v^$AS!vO3S!vOD!&v^'!}Oq8!&v>$7lp!}T'!&v>$7!&v>%7!&v>$!wf9m!wfQn!wfLn!wfZn!wfc!&k8$AT!wf3T!wfD!&k8'!tEW!&_[$A!'b'2A!'b'C7!&_[%!y'r!&_;$80!y0+!&_;$7!&_;%7!&_;$!u\R8!1g{$!uY1!saJ!1[t%!v'A8!&S4%!t/W3!t/H!&N~%!w2p!&GE$84!w7'8!&GE$8!&GE%7!&GE$!uFS5!uFH6O!;&'$2h!0w2?87p+044p+040p+048p+03lp+03hp!8zw/Tp!9<S&Lp+03Hp+03!1>3%!#=q@88O!,gM/!sG%!u^$2!$Dj$!$:&%O1g04CQSAV!sE&!#>278!-A?$3[!sB%f0O2SAW!,TR&p+047!uT&f0O1O3SAXO2i2z1!7OW$z!#K3&!#:9;88O4SAY!tzCQ!tu+!#5h7!tu&!th13!th0O2!t`5AY!vi&!#6;789!#NC%!w9,!,AJ:8:O4SAZO!-p@&!t1&!tY+;Q1K!ta$Q9SQAZO1!#6[+!t\,!tY?!vD$[!t\$SA\!sT+p+03n!&4=88!18<0p+03V!&P#8!sP6R!%s388!18i,p+03N!%ZT8!sM%SA!+oW%!uX-|QA!+x3%!sj+J!$l~8!t9&A]!sf0!s['!1:598!1BS+!|3+!#ueC!s['!x#$g05YdSA^p-0g05[=SA_!sfD9O4SA`!v6/g!x]&7f0O2O3Q6di2{3offi2|5byte!:sJ$90!;jI%{2012|12{!ua+g05\SSAa!t~:!v'0b!t<&2!#oM1`O3!tL$!sO+F!#ve1`O3!,_/3A[g05]lSAb!vg3n!|1;20O3SAcO1Q!vV$Q!vQF!|=$dO3SAeQ9I!uD0h!uD&8!vZ&2=Q9h!8/&%!#KkE8!&26%!#G8+!t$-20!{N-f!-y]%Af!yAM;!yA+SAg!t1&6d!x;AA!8^d$`QA^QAeg05_ESA!tZ$!,cr+!tI0Ad!zM'!#ZH'!s-'!s$/!#<+q!;9:$89p+085p+08!;9:$8!;9:%7W!#PfE8:!#9sKQ!#9nA<!#7w59!#9a1i!#7z6!#9\8;O4SAj!#9\b=!tc66!#9\Dj!vR&!#8%8<O4SA!%AS$SAl!#9bE=O4SAm!#9b;>!|O&6Q9SQAm!#9bT!vJ$n!t_&o!|Q/41!#9b9<!#983!1<X9!sP6!1<[98<!#9b0!1<[9!sM%SAp!#9b6o!#9b1M!#9b9!t9%Ap!#9b7!1D29!~j'!t8%g!#5TN!x`$q!uS/j!wz&:!#9#'!#8oBQ!#8j8;!#8j1e!t#&5!#8j1q!#8j2I!#8j1q!#8j6nQ!#8eI<!#8e'r!v7O!{@$sO3SAt!#8e2k!u?&;!v@%SAuQ!#8hR>!#8h;k!#8h'!#8[N>O4SAv!#8^'w!#8^J!#3~&A^QAtQ!#8Y@s!#8YI!#5N:!z%$x!#5Nb>!#5N+AX!#597x!u4&!#3X8=!#GoL!vs$y!#53;?!#B8&Q9SQAy!#538Al!xL/42!#4c9=!#493Z!#4c9=!#Gq6=!sP=!sM+R!#4c9!sM$SAz!#4c6l!#4c1N!#4c9!t9%Az!#4c7!1K=9!#6},!#GG7Aq!#G0'!}l'tQAu!#4>\<!#4>1f!#:;'!#4>0s!#4>2!#uK1!sG$!#4>3k!#4>J!-be'A{!#4>8AvO3SA|!#3|2l!t}&<!#EcY?!#3y;l!#3yW?!#EV,}!#3vJ!;q$$!#3v$|!#3v,Aw!#3\>!#E5q!;Uv$8=p!#E:&!;Uv$8!;Uv%7[!#dL<8>O4!#4pb@!#4p,!#DeM!&1x+!#5/8@O4SA!%G7$SB!/G=E8AO4SB1!#55;B!#>F&Q9SQB1!#CBT?O4SB!&P@$SB!#4a/45!#5]9@!#533!1K:9!sP6!1K=98@!#5]0!1K=9!sM%SB4!#5]5B3!#5]1Q!#5]9!t9%B4!#5]64!%-g98?!#CB-}!#@1N@O4SB5!uS/n!wz&>!#CBb?!#6&1i!t#&9!#6&0B5!#6&2M!#6&0!sG$!#6&2B2!#6&J@!#6&&B6!v7O!{@$7O3SB8!#6D2o!u?&?!#CB%B9Q!#6GRB!#6G;o!#6GWBO4SB:!#6J&B;!#6JIB!<GS&A^QB8!#CB@B7!#CBEQ!#4%;@!#4%AA!#B2L!uc$<!#3{;C!#H%&Q9SQB<!#3{8B!|g16!#3S9A!#3%3^!#3S9A!#B\6=!sP=!sM+V!#3S9!sM$SB=!#3S60!#3S1R!#3S9!t9%B=!#3S71!#3S9@!#B2@B5!#B22B8QB9!#3-\@!#3-1!#PK'!#3-17!#3-2N!#3-17!#B26~!#3-J!-o`'B>!#3-8B:O3SB?!~l240!t}&@!#B2YC!~i;40!~iXC!#B2+B@!~fK>Q!~f,?!~f-B;!~L=!#B0q!;oU$8Ap!#B5&!;oU$8!;oU%7_!#B0=B!#3cACO4SBA!#?,%B!#3iEDO4SBC!#3i;E!xb&=Q9SQBC!#3i9B!x<09!#3i9D!#3?3!1XF9!sP6!1XI98D!#3i0!1XI9!sM%SBD!#3i6B!#3i1U!#3i9!t9%BD!#3i74!#3i9C!#3i,B@!#=,N!w_$E!#c7-2!wR&B!#@>bC!#461m!xS+!#460E!#462Q!#461E!#@>6A!#46J!-p:&SBF!v7OEO4SBGO3SBH!#4P23!u?&C!#@>&I!#4SSF!#4S;3!#4SWFO4SBJ!#4V'K!#4VJF!#4V,H!#@>AG!#@>C!u?+!#3=9!z'$!,zx$SBM!um0:!~+:E!}Z4b!~+:E!#?A6=!sP=!sM+Z!~+:!sM$SBN!~+7M!~+2V!~+:!t9%BN!~+85!~+:D!#>oAE!#>o3HQBI!}_]D!}_2!#Kx'!}_2G!}_3R!}_2G!}_7L!}_K!-u;&SBO!#>o9JO3SBP!}E34!t}&D!#>oYG!}B<4!}BXG!#>o,Q!}?KO!}?-P!#>o-K!|};!#>mq!<,q$8Ep!#>r&!<,q$8!<,q%7c!%Ei,!~<9!&AK&!va0<!~6:G!}d4!1hD9!sP6!1hG98G!~61!1hG98!7U},!~30!uR?GO4SBRQ!$Y%%!t[/Y!~X:H!t[1!1f#9!sM%!~|88!~|:G!#>&-Q!#:qNHO4SBS!#>&-6!|I&F!#>&bG!#3I041!t#&A!#3I1S!#3I2U!#3I1S!#3I6R!#3IJ!-zb&SBT!v7OIO4SBUO3SBV!#3c27!u?&G!#>&&W!#3fSJ!#3f;7!#3fWJO4SB!0T5&SBY!#3iJT!#3i,V!#>&AU!#>&A!|AF!z+$Z!|A7Z!|A:I!|A1^!|A:I!|A<9!|A:H!#<?AS!#<?3VQBW!{t]H!{t2!#Gy'!{t2U!{t3V!{t2U!{t7Z!{tK!/#,&SB[!#<?9XO3SB\!{Z38!t}&H!#<?YK!{W<8!{WXK!#<?,]!{TK[!{T-\!#<?-Y!{:9!#<=q!<A]$8Ip!#<B&!<A]$8!<A]%7g!$5E0!|Q9!&?a,!|N/\!|N:K!|N1!1s#9!sM%!|N8<!|N:K!#9i-]!#6XNLO4SB^!#9i-:!ys&J!#9ibK!|s25!t#&E!|s2^!|s3Y!|s2^!|s6!wV9KO4!}2KL!}2+_!vNOMO4SB`O3SBa!}L3!$IZ&K!#:$&b!}OTN!}O<;!}OXNO4SB!1Ju&SBd!}RK_!}R-a!#:$A`!#:$?!u;0!75098L!#8MA^!#8M3aQBb!zX]L!zX2!#BD'!zX2!$Gg3Z!zX2`!zXLL!zXM!/08&SBe!#8d9cO3SBf!z>3<!u<&L!#8dYO!z;<<!z;XO!#8d,!$GRJBe!z8-f!#8d-d!yv7!#8bq!<Qn$8Mp!#8g&!<Qn$8!<Qn%7k!#My+p+04?!{5:N!#74-!$>WOPO4SBh!#74-!$CS&N!#74bO!{Z29!t#&I!{Z2h!{Z3]!{Z2h!{ZLO!{ZMP!{Z+i!vNOQO4SBjO3SBk!{t3!$8w&O!#74&l!{wTR!{w<?!{wXRO4SBm!{z+n!{zKi!{z-k!#74Aj!#74=Q!#6`<h!#6`3kQBl!z+]P!z+2!#?;'!z+2j!z+3^!z+2j!z+LP!z+M!/7}&SBo!#6`9mO3SBp!yj3@!u<&P!#6`YS!yg<@!ygXSO4SB!$=H'!ydJo!yd-p!#6`-n!yJ5!#6^q!<_{$8Qp!#6c&!<_{$8!<_{%7o!#HB&Bn!w^:!$MK-4A!wU&Q!#5rbS!zl2=!t#&M!%GRE8TO4SBr!{-3a!{-2r!{-LS!{-MT!{-+sO1SBt!#67LUO4SBuO3SBv!{K3!$+|&S!{KZV!{K<C!{KXV!#?,'!{HKs!{H-v!#6-Au!#6-;QBsp!<f=%7i!%/N+!0]Z<!vs%!1k+%B!1k+C!sU%x!w&$!9by$!2%?&p!:tm$SBy!%N>$1rQ2AQByO1SBzO2SB{!9b;84sQ1r!9a0%1rO2SB|QByQBz!s:&BzO2O<p+02kO4QB{!9jK98ZO2O2SB}!:UW^8W!9^t%B~O2SC0!u@%2AQB}O1SC!vg$!9mR$B~O1SC2O2SC3O2SC4!uS9B}QC!9c]&C1O2QC0QC3!9mRSB~QC2!sm'2!9mR$p+04aO4QC4!v0;[!v0$C5!9mU'8\O2SC6!uL+C5O1SC7Q!9mU,8\O1O2SC8O2SC!:=}8QC5QC!:W#&C7O2QC6QC8!9mUU8\!tC,!9fz-!tS%!u[&58O4QC9!9j#18]!9mg2C:!9j#2C;!9j#@8]!9mg&C<!9j#$C=!9j#$C>!up:;QC=!u_KC:QC<!9j#L8]!td-!v'/]O!9mgg83O4QC>!vf3^!9mg2C?!vf4@!vfB^!9mg&CA!vf&B!vf&C!vf:@QCB!vfL?QCA!vfN^!td-!vf/^O!9mgg85O4QCC!9mg^8h!%LO$!9mg&8h!vt$!9mV-nO2SCD!sM-QCD!sK%!9n4=8!wt$E!s\0E!t%-!~}1!:d`$CF!sU0F!sU/!#6>Tj!#6>%CG!s|0G!s|%!9n4F^Q2cQ;|O2SCH!:6l+;|O2Q!0g?%!&zu'SCI!s/'J!:6a/;|!:6a3CK!:6a/;}O2SCL!se%!:6a%CM!9oZ@!tj&9YO2SCN!tj,9Y!tj+9Z!tj,O!s/'P!tj09Y!tj5Q!tj09ZO2SCR!tj1Sg03?BSCTQ!::U%!#BD+6!0~|2]Q1KQ9VQ6og03@YSCU!s['O2Q6!'0$,g03A6SCV!sE%Q4}Q7!s:$]O2SCW!uJ&6oO2!6B-%6rQ21Q6q!sr&g03BCSCXg03B_SCY!t4'SCZeQCZQCT!:A4&!t{,1r!#D&$C[!t~,V!t~&1rQCU!:Ag'C\O2Q2z!t|,QCV!sC%Q!tj+1r!tj,\!s:$z!s:$O2QCXQCY!ss,]eQC]!9td6g03EhSC^!:;i'5!wr$cf=f0f!:nS&IQ6cQ!wY$12If>Q71O1QCOf8!sR&B!sR36z!sR&C!:<#$C_Q6wf;!sU&H!sU4m!sU&I!t%%6jf>!sR&M!tU4L!sR&N!tU&IfA!sR&R!s~4g!sR&S!s~&ap+06Lp+08aO1!;zJ29S!;zJ6!9wW&8bO1Q2rp-0!s%/!#72+!s%;3rQ75g02^_SC`g02_KSCa!:=[$a>SCbQ11Q4!yL$cQ!s?$Q!s:&nO2SCdg02`4SCe!sX%`]!s|$!/eo%2SCf!sT'jO2SCgO3SChO3O3g02agSCiO2!tO%QC`!t+%g05`^!s-%aGQ11Q2cO2QCgO3!tL1lO2SCj!s:1iO2SCk!s4&2WQ4d!tS%lO3O3O3Q!t=$!9zl%!s7$!:A@+bSSCm!sq$!s+4!:AX$2O2SCnf;!sA/g02c1SCoQ11O1f;!sP&;O2SCpO4f4!s7&9O2SCqO4O4!se1!sE&5O2SCrf;Q!so&!sM%!s2'!s[4!t=,!sk/6O2SCs!s_477!sh7!sn8!u=3:O2SCt!tO@!sO%8O2SCu!sM-!s=%7O2SCv!t`1!sr/!u=83O2SCw!s[3O4Q!:Ek+TESCx!:#\7!s=9g03D=SCy!:$78!:$N?!:Eh$rO2SCzQ7A!:Ei&0O2SC{O!:$_$O6Q1yQ7<O!:%CB!:G4$uO2SC|!ss$B!yX$3DaSC!#Hy$z!sK'!=_K-6!>06,C~!s,$D0O1SD!$fE%!sZ-!sT%GO1SD!=\O$2SD3O3!tw'8!tw+!v^:!u6GFQD0!t$%4Q7AQ!u}+SD5!t,Bg02dYSD6!wN[6oO2Q7f!tW,!>0'$SD7!tQ&g031\SD8!sp7f=O6SD9O7!uzC!tnWC{Q7fQD4!tV&Q!tQ:>O6SD:!tQ~!xy-!v9&;!taB?O6SD<!ta~!ta-!z_%8O1SD=O1SD>!tq%?!tqB@O6SD@!tqDg03EDSDA!u595!tyA!{2%!y_+!v-E!zmAB!sz$;QD?O3!|3$}!{+,2cO2SDBQD4!}O+!}Mi16Q35!~T%Q7A!s>&36O2!t4gD3!~K0!u$g:O2SDCQ7fg02cOSDD!yJ$|Q!:UB$!t5f!w5%sO2SDE!}V$C!s}J!#8yVD?!v?0!#8c,!u2WC{g02d2SDF!|N0C~O1SDGO1!xC5!|K:AO6SDHO8!s$=!:<>@i2}4__x!#F0$}i2~4__x!0<V$~i304__x4pB0130i314__x5!s4$1i324__x6!s4$2i334__x7!s4$3i344__x8!s4$4i354__x9!s4$5i365__x10!s5$6i37!s5$1!s5$7i384__!:#~$38i394__!:$B$39i3:4__p!tj$3:i3;4__p!tj%;i3<4__p!tj%<!#GGSC[QC^!#k%-f1!#M#'f;O2f6!#Lr,!sG%!$:O+1JQ6o!sL$!3l4&JQ20f!{d$If?!s:/<O2fA!s7/9O2fCO2!0/4'f!13f-f=f?O3O!>Bb+f?f;!#gB&f>!#mN+f>f:!s2,!sh&Jf;Q2Df:!:]4$!#bN$sf<!su'f!#s@%!un+!/tS$@O2fM!#RV'!s+q12A!s+$}!s+$~pB113!s>$31!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0QC^Q2!$h8<9WO4SDJO1SDKQ6v!v0%9SQ!s9%L!#k8>!sa%!3A&%1QDM!sf+!,b&7!sU%!-V5$QC\QDNQDLQDM!#qn89WO4Q2zQDKQ1]Q3x!={K$1VfIfrp!=Ln&^p+02np+032p+03Sfqp+06Wp+07np+086p+08:p+08kp,3HA0O!:Eo$!:G9%i3=3HclpB213=i3>!:`C%4!s7$>i3?!s7&3!s7$?i3@2zh!s2$@i3A!sC&2!s7$!>B3$!t+$3@!s2$!:G/$M!s8-!:GS$K!s8-!:Gq$J!sy'B2H!#3?$Bi3C2H!}m%!5z0$!:Hi=QC^ei3D2H!u-%Di3E2H!u%%Ei3F2H!tp%Fi3G2H1!s2$G!s`$!s+%H!tR,!:IQL!uf%3?p!vH&H!v'&5!s7$Hi3I!:c6$!s6%!:J\$!:J+~!:J+Ei3J2L!vQ$3Ji3K3Hhv!s3$KpB0120QBteQBtg033]SDO!#[^+B!'\B'!0<J'!#y_8U!$ES%SD!2mo&!,Mo78!&y]%3SDQO2f0g035YQDPQDQ!11/$3O4!$sl9UO4fG!>NN$!%6|`W!%S>5P!%S>9!t:cX!t:6Q!t:8!$%Tq!&kN$8Xp+08T!v]%!~i$!&kN%86O!<%U$!uKWZ!uK6S!uK2!s{T[O!%lI/1!$%8/4T!t,'1O1O3!vJr!&]&$8\!vO+!&]&$8!&]&%8:!$<X'!uDL]!uD1!$'V04W!uD'4O1O3fLf9!|j@_!|j&p+084!#hq$!#=H&p!6C^$Kp+04X!$#3<!&OY&3p!=OA%84!$#kG`O4SDR!$#k$D!;'|$!$#k>!&R_$!$,CF!2Uo'1!>Ed$!sd$p+04_Q2?!$+CB!2N?$1O4!#@4&!%4d:!t4$!t,0[!t,0!x&9!t,6!$:G8!$,98!2bq+!$>{Nb!$C,&9hQ1J!:yA$!t;Fc!$TL$!$/sHc!$/s+Q2!5z-'!$/z,R!tF$f1O2SD!&-J$g00]6SDT!vb&cf0Q2?f2O!1_#+!:NC$9I!u+&!%zn%!{X$2Q8!$$c%87!~/$!#5A$eSDU!3DfS8e!3Df&<!<nb$1!:|]%!t<$2O2SDVO!'j0$SDW!#Gs+!uB$X!tk+!vqFeO4SDYO3SDZO2QD!-[c%!s$'i3L2uapB013LO2i3M2b!%pM3113M!$87/!zB+_!3?N&!4@cH8aO4SD[!|5%?g00b2SD\Q1!%~m5D[O3Q3!:eN$0!>Z~+SD]O3!{2$!sU11`Q1?!=oG,!s=%O2SD^O1SD_g05o2SD`!y]:Q3[QD^Q3c!sf1f1!>V@$SDaO3!ul,b!#5E&2!u>$Q!u9$f1Q!tj%SDb!|y'pB113MpB112!2ui'!#88o!5tp$8bp+08^!wW$!#88$!5tp%8!<V8%!33uB!uy$!#4m2bp!5ua$!#4mCd!#4mJd!#4m-cp+04^!#4mEe!#4m`d!#4mADY!#4VVfO4SDc!#4YLf!#4YBUQ!#4P%Q!#4K'f!#4K7!#3rVh!#3r0!#3V$!#3LPhO4O3SDd!#3I5!#3C&!#3=Lb!#3=QdO4SDe!#3=%Q!#38:eO3Q!~}=D_Q!~]9fO4Q!~>1e!~>/!~+A!{Q;e!{Q/d!#>G4!{Q9f!{Q>DZ!{'?c!{'Wg!#<[Ng!{$CV!{$5g!{$li!{$eiO4SDf!ug$!{$ec!{$ReO4SDg!{$Cg!{$Yg!{$4f!{$I!#:+q!5l{$8fp!#:1&!5l{$8!5l{%8D!%GZ=g!|?/f!#9q4!|?9h!|??d!|??f!|?Wj!|?Oj!|?CY!|?5j!|?ll!|?e!5Xf%!|<ff!|<RhO4SDh!|<Ch!|<Yj!|<4i!|<If1fC!#AW-gp+04b!zdFi!zd'Q2;!xj&c!x{$!tO+!xe$!smCk!#Ea$i!{V%012uf0!u0'@O1f;O6!sy,h!s@-!t&Fj!tq'g03m4Q1!<M^$!#G5'1!3b#88k!sW$hQSDjO4!sV/fA!|3&DiO2O4SDkO3Q3aQ3`QDkg03nJSDl!{95!{29kO6O3g05b0!sXLfAfFf=O9!tD-!$DSSk!<OZ$g04:gSDm!}C$!<Pn:90!#pK$012:SDn!t:TlO2O6SDoO3!t/'`f0!slTm!sl%p!sl,!tu32!tu,f1!%VH&!{I$9SDqO2g04;@SDr!ucA1!sl,Q!t</!u&Wn!u&%s!u&=3!u&=f0O3i3N5lemm!#Q{$Ng04<1SDt!xc$nQDoO3p+05?O2QDqf0!zc0C!#7p2!|'9!2Hx$2O4f1O2i3O5HlivepB213O!u$'!>@z0fBO!&[sH8!&`[%O4!$La-o!uh$,5Hheap!$A+%8l!zR$QD!;J~1+05HO8!#W`+1JQ87!>kb%!#WE&ug05dmSD!%/^'!#74$DpO3O3Q!{A&bQDuQ!sI4sO3SDwO3!t+$aQ3bf0!sK4!xaSo!xa%xO3SDyO3QDuf1O1SDz!zM1{O2Q!zH&!tj%y!tUp!}i$6SD|O3SD}O3Q!tN1f0!z3%3NQDt!tP'wO3f0O2QD{!y`$!xb0!#:{,1!y|0E!xxI!-MI%O4SD~O3O1SE0Q1KQE0!#;A,1Q!sB$2O4SE1g05fBSE!<sX1DxQD~f3O!<7|%!;+^&QE1O3!y,'+06J!ym'o!};$QD|!;:`1!$H,-p+055p+05hp+08=O1O;!#^i22a!#^[,!;a%%!z?+E3Q!w$%!z$'E3!x+d1!#7D$SE4!y+q2!y+$E5O3SE6O3QE3!z[$E7!z[0E8!z[/E3Q!sR$!tUn3!uU%O3Q!tH1!zU4E3QE4!zU&E8!zUNH!zUH92!zU+E9!zU%:!zU$:!zU0!sB$!sK$;Q!zP3E5QE9f6!zP$!yC+!;4K&QE;!#Gy$!zi/;!zi$!yY%g05cN!#5p$,2AFp+096!xn$!#6i&I!#6iI9!-:j%SE<p+05gf6O8Q!#eP$20!ss-!$-9'1K!t1/E<O2SE=Q2D!=63,96O2Q2~O2!uQ+E!/nt$!1/|99i!1/x3E>O1SE!0uu$g037LSE@!t\0!s$%!tx4J!tx8J!v'K!-1?%O2SEA!uJ27!uJ4AQ!to&Q!tj,J!tj'!#PSp9!>f/$95!xR%!z?$:!u#$!#PS%S!&gN&!v%,L!v%8M!v%K7!v%,B!v%2:!v%4B!v%6M!v%+!#Al?<!#Al,1!>Lm$`O1SECf1!~}T:!#4T$D!#F^%!#?g+Q1]Q33O4SEE!tJ/>O2SEFO3SEG!#3T%+05KQ1`QECQ2I!tX&H!tVT8!tV%I!#x\$ECQ!sjV9!sj%JO3Q2;!sj&EC!v>%!?Je$6dQC^i3P1ln10113P0002!&uy%00!$b~$5QCXQEDf0O6QC^Q29QEGf0O!;hz$!;R6&0O!;<l$HQ3!t|$!#CC7!#60-f1O3O!#Q3-!s8%!#C4-9AO2O3!xiAC!#FA/!vJ'3rQ3`f3f!se$!vSR@!#8n$!sp04f3!spVA!#LU&3mmSEK!wG$C!wG+QECf0f5f0!w@212z13P!w@&!tM%5f4!tMVBO2O6!w|$!uA$f4Q!#P#K9B!uy$!u&%!x?%!u&%3`f0f7f1!u&E6f5!u&VC!u&$1!u&%3`f6!#S1D9CO4QDj!%Pr&3`f7!s[FD!s[+!$'7$3`f8!s]FE!t:,7KQ!#TxF9F!sY&Q3`!wO&9!wONG!#Bi$L!#7>0^O1O2SEM!|uF2!|u42!|u3LO2SEN!#5G'!#560MO2SEOO3pB112Hi3Q3Op!#Z_$Q!#At&012z!uQ&8!uQNFO6!wD$ELQ7!z#$!saMHO6QEC!v21_O1O2!v/E!wxFJO4SEP!w{$SEQ!v^3Q!s9$4QEO!vP:NO2SER!vP'!vI'013PQ!wxG!toFI!yi&SES!tl5S!tl%N!za%!t1,EPO1!t,$!tO0f0!z[%!u#%!;_y%1]p+03gO6!#;I5!sT%OO3f!$AN$!;~E%!uW$Qf:f0O6!s>,3Gf9!s812G!#8y$2!#9''!s@/f:f!#7u&Gi3R2_!sl%R!t2-!#3l$9f3f2!$#'$n2002!#4:$01020141129!s7&00QEC!zZ&0QEJ!wy:!'^`,!wp'IO1f0Q4}QECQEJO2!ty'!sf8;!#VU$4HAlo!#Ab$!vI&!?Bj&!%5A44CO2SETO!%5A,ETO1SEUO2SEV!%5A>B|QETQEU!%$k%EU!%56%3OO4QEV!%2+/EFO2SEW!%5&^9!<;L&EXO2SE!+EJ%2AQEWO1SEZQ!%5&'EXO1SE[O2SE\O2SE!;vT9EWQE!<f}&EZO2QEYQE\!%5&SEXQE[!sm'[!%2M+EO4QE]!%5&99!;p9$E^!%5&'9@O2SE_!uL,^O1SE`Q!%5&,9@!#6n$aO2SE!;u99E^QE`!t\'`O2QE_QEa!%5&U9@!tC,!%-=-!tS%!u['\O4QEb!%1B19!<b;12SEc!%1B2Ed!%1B@9A!%5&&Ee!%1B$Ef!%1B$Eg!up:dQEf!u_KEcQEe!%1BL9A!td-!v'/AO!%5&hWO4QEg!vf3B!%5&2Eh!vf4i!vfBB!%5&&Ej!vf&k!vf&l!vf:iQEk!vfLhQEj!vfNB!td-!vf/BO!%5&hYO4QEl!%5&^9LO!%5&/9!#Q3$!%4L,4RO2SEm!%2w-EmO!%5&CUO2SEn!s\0n!t%/1p+09!wg$o!sK0oO!%5O99QO2SEpO2SEq!sX0qO!%5R^9O!#Nm$rO2SEs!t#0sO!%5UJCHQCJQCKQ!%4;CCNQCPQCQQCS!;|{:!tL%!vB+^O2O1!;}20COf9!%-_$EtQ6wQ74Q6jf@!s9&uQCIQC_!;}L-!5yx$r!z?$!;}L<!$iJXQ!;}^-SEv!$i3'Ev!$hVBQ11Q9hQDX!#aH,Af!uu1hO2O1fM!#RW%!;~,,3!sw$!$]2%!$Z\$!$Zt$!;~9~!$[f5p!$[[%!<?k%6!s6$Sp!$[a~!$[aOpB213!<Va&1n!vu&7!#=#$weQEw!;~q%!'N^C9;O4SExQ!'NaU!sa%yO2Q1!$QN%f0!$eT?<O4SEzO2SE{!#GI&!tu&3x!sj+!u%/f0!tfBEzO2Q!st-!#76$!tR%EyO2SE|O2QExp+06;O6!#_RH!'7f%SE}f}fUO!#SI%11QE}QE|O3!~Z/f1!}W&~Q6w!$na%!}DU!$}J9Ev!$s3:3O6SF0!$uvx7@!%+\0F1!%/^JC{QDF!#3>,F2!$teDpB0138!vX'=Q9hf1O!$oA&1!$oA72O2SF!&UR/p!$nR'38!'Mw%!$mS:@O4SF4O1SF5!$lk$F5p!?,U%8TO!<J2$Bi3T6__sat!$hc$Ti3U!s6%!$hg$!~7$3T!%A/&!t9;<!'Qy%!#8y-!y>aF2!%++YF0!xbDDFg0319SF!}2$DBQ15Q1jO1O3SF!%&L&SF8!$zg-!t::2QF8O7SF9!xlR<7Q2=f2Q21f1!/rJ,F3Q21f!0hk&!xe>!#5d%!wU;AO4SF:O1SF;O2QF;f4p+02\!xb'!xB%!xN1=!xQC=O!ya$<O2Q21QF<!u,'!xa;!s%%!%A<0!%@`&gO2SF=!s:1fO2SF>!s:'l!s='dO2SF?O3SF@!%@{5!yg+!%<l%nf1QCwO4SFA!#>Uf!%-D'!%C}$FB!y3+C!%0ZeFBQ7@!%0Z$!%&-+!t8&D!%+DI!|5\!#6l95O6SFE!u4AFDQDFQF!%3^5!{n%!{rI2}!s+$~!{~0!s%&J!#5R%!#:'%1Kf3f1O2f2O3!|2$=f6Q21f4!zB$SFF!#w6,f4O2SFGQFF!|O4!|[6!$}n/8!#tw,len0!$DH&p!#UW$!$&[+9>f7p!$nw'p,5H!sU$8!|l-Ui3V!#6F$!$w{$V!s<%!#y,+!#t|&!t+$!1r4&g06cjp,!>u?8!#wC$9gret_mret!#wO&!#x6&p+09F!tz$p+09;p+09<!t{$!#wP%]f0p+08S!#?n$g06eJSFH!~O=?!~O%I!#>f$2SFJQ11!@>I$g04NMSFKQ;yQ2D!t8$f0O2SFLQ20O2g04OGSFMQ;y!+^F89@O4Q9\!#J8$!#zO@!@9]&TQ3cQ2SQ11Q3c!@;T,g04SfSFN!t48f0O5SFO!$EI$p+09=g06eg!#ALB!'-~$9SQF4O1f0O3SFPO3SFQO4QFLO4O3!v>$!vv&^O!?tDkp+09GQFOQFLQF!+u\$!t5/!#D@,10!#v8$dQ!w]%FP!$HR+yQ1Ag00bmSFR!u<$:O1!$DdF9!2bR$1O3Q1Eg03]B!v'$!#jI&X!sjHBO!}7$SO1SFT!$qp;9BO4SFUO1SFVfG!<I&&n!u@$SO2SFWQ!$Mt%!%]2$!sm;C!zb%X!#Y?$FXf0O!$4U&!#GH&!{I%F!52V$9>O2SFY!#BT'2QFYO3SFZeQFZ!#eE5LO2SF[!#eE-F[O1SF\O2SF]!#eEAF[QF!=8g&F\!#eE&XO4QF!#bG;GO2O2SF^!#eQ_D!#eQ%F_O2SF`!#c''F^O1SFa!#eQ+F_O1SFbO2SFcO2SFd!uH9F^QFa!u?'aO2QF`QFc!#eQSF_QFb!sm'b!#bt+NO4QF!<dX:9H!v0%e!#eQ+IO2SFf!uL,eO1SFg!#eQ/I!#<4$hO2SFi!uK:eQFg!t\'gO2QFfQFh!#eQVI!tC,!#^d/!$2M$!u[&eO4QFi!#ai2J!#eQ2F!=9{3Fk!#aiAJ!#eQ&Fl!#ai$Fm!#ai$Fn!up:kQFm!u_KFjQFl!#aiMJ!td-!v'/JO!#eQh`O4QFn!vf3K!#eQ2Fo!vf4p!vfBK!#eQ&Fq!vf&r!vf&s!vf:pQFr!vfLoQFq!vfN!td/!vf/KO!#eQhbO4QFs!#eQ6!#cf%!'wYI9!&SG%SFt!#b[-Ft!#Ov$!#fFKV!#fF1VO!#fF2\O2SFu!t30uO!#fFC_O2SFv!s\0vO!#ey:!&'S$Fw!sU0wO!#ev_X!#73&x!s|0!3oj$!#es5!wE'!#<VA!+k6%SFy!s}0yO1O2g06g<SFz!#Cb<]O4SF{O1SF|p+09Y!$;W$!#Es$!s9+SF}!#HO%FH!s</~QF|!%5Z'J!s=$QF|!#H|'F~!sP%!%&A$!#E8>^!'}^%9ZO2SG!{x$!#hj~!#?5DmO4SG1O1SG2!~~%G2Q!#fK&!wWCmO4O2SG3!#FS$!#ig2Q!#i`,Q!#iY7B!%oN0!~},!s%2!#SX2g!s/'e!s+$fQCkO3SG4!s=&F=QF?O3SG5O3SG6!#SHC!s+5wf8!%l2,8!%jS78QCu!sC%!%kn,2!sQ0!%j$$!vB$7f8QCr!ss5s!t83!%k%/!tB6!t{5!sB,v!si1!su3!#c-Y!#aKF!%i0,D=!%]R$!#V6&G8!#T#::O6SG!%fH|!tf,F!tf$G!%jh%G:!#Vg&!tf:;O6SG;!%]LaFD!%ag+DB!tX&D1O2O3SG<!#X9I!#g`S<O6SG=!%c}g7@QG:!#ZI$!t~L!%aeED>O2SG>Q7fQ!%a`$DC!%a`-SG?!t3`!%aX$G>!su+@!su`!y]/D0!{;-A!#dVBEv!#kNDfQ!#^3'SGBO7!%`aP!#\@3!$6Q$!%_;$!$u9$!$Y^$!%^{$!%`5$!%`,$:!#6rD!#\K'5O2f8!#\\-7O2SGCf:!#P`'!+Zu%f9!%DX'JQ20f3O2SGDf=!#]j-4!s]$!sU%;O2SGE!%]Z$8Q2Df7!%]Z0!1LQ%20f;O!%_2,8!sG$f8!7&1$!#^-=!#^FN!s>$!%]6;!%\|/!#hY$!#<>::7O4SGFO1SGG!#v+>!sN%!60[%1Q1}Q!s[%!14+$!#^b$:3!s3%GHQGI!s6%1]!%[~&!#=;J:7!#=;$JO2O1QGGfhfifkp+03Np!@[y%8Vp+08Z!%\@%C!#`a+!#}L%!z@$!#|&$!<{O%!#|T$!%Vh$!#}LN!#}FaW!%Z4%!#}G$Wi3X3z!=@7$3Xi3Y3H!s3&Yi3Z!#}q$7!s6$Z!s+$!#}w~!#}wWi3[5heq_k!s5$[!#C3+F!2=O%FVQFWO2O2e!x\'AQFTO2O1g02[TSGKQFSO1!>a&$!6Sl+!#]V03rg03^gSGLg03`>SGMQFRQFVO1SGN!6\<%GNQFT!#F^$IQGLO!$Uw$!$|x&9@!$]&,XO1!tn%!6\m$!s`'!3U$%!tQ+A!sV'Y!tQ$QGLQ!tG&XO1SGO!tG'O!#_FE!'T?$1SGP!tq=A!tq-YO1QFX!tq,OQ!s`$4!#fG$Q!#fB-@!#B|$QQ20O2Q!#f=>D!#f=kQ!#f88Df4O5SGR!#f8+Af3O3SGSO4QGQ!#eY&!-\0%8b!#eYpKQGRQGQQG!5^B$!t5/!#eY0f!6R&+9C!w8'[!xS2!#K4;!6,[$1SGT!xo'T!xoFE!#e{&!xl;D!xl-\O1!tN=FO4O1SGU!y3+FRQGU!#fdGF!tS+!%/'+5@Q1!$-W%p+05I!%6E$!tL<H!tL%V!$_1'uf!%[~']O1fX!$,b&p+05H!uJ-]!uJ?!-L6&!$Q=%!s]-^O1QGVO2Q!%0x,9Gf0!ur,!s{<!6$7$!v6GI!v6'SGW!=34'!v,%!A,F$!tG'F!vA%!w>,V!t-HH!w>/K!%8w'9Gp+05JQGWO4SGXg02Wo!s@1!#61'GW!%27$f0O3QGX!vE$0g03b4SGY!sJ&!tVEJ!#<6$ZO1SG[O2SG\!v_@JO4SG]!{S%^O2Q1!&el&!>5Z$!#Ux<KO4SG_O!&KA$126!#m@/GZO!$6NK!'6D$!$Vk&>Q2AQG\O1SG`QGKQGZ!$4i,G`!sp@!37\&!tX/!vLB!tK$SGa!t}%!$v2&!zW'b!#bk+!s9-f0O2!$|f0dfH!x5,2?QGa!{P$1SGb!u:$a!u:$!t+3a!t+5aO1QGb!t,-!uBOL!uB%c!wA&!s~/c!u++!%-''dfL!u&1c!u&'d!u&$c!w>%!ur2QGd!$Wj+!tjNM!tj%e!tj%!$^27fd!ts$4QEp!x|+P!tq1e!tq'f!tq$e!tq$!ss9cO1QGf!$c^0P!y4SN!u+%g!u+,!$f_/fe!t~%r!t~+R!t~1g!t~'h!t~$g!t~+!sm1dQGhO4!#cES!>|5$!uGPO!uG%i!uG%!%IV79P!'j2&f!$BWFQ!+j7X9Q!~T'!#L\$012dp+01!v_2i!v_%!v\$i!v\$!u&9!-4`+!se/!v'BP!v'%j!#Yd$kO!ueGP!ueZP!ue/!#{E/!#6\8PO4SGlO1SGm!~9%2SGn!#R$'@QGnO3SGoeSGpQGoQ!>ZW'2AQ!#8zM!wK$SGq!ux%r!#8w?QO4SGsO1SGtO1SGuO2SGvO1SGwQ1}Q!s@%x!%sq&g03blSGyQ20Q2D!td$rO1SGzQ!s:%GtO2SG{O2O2SG|Q!s_$4!>KvE4|QGwQG|Q!>ILM51QGvQG|!#r@7g03cISG}Q!#rE+!s@$!u1'!#P=$!#61%!>K5%SG~g03ciSH0QGrQG!&s^&GzO2QGuQG{!tm$1!t6,FR!t_/!t3%!t0$!${}$0129SH1g03dPSH2QGtQGt!s{'tO2O<SH3OBO<QGxQGx!s@'xO2O<!$%P5ZO2SH!-W@%!$%P$H4O1SH5O2SH6!$%PAH4QH5!t0&H5!$%P&fO4QH6!#~F:U!x6$H7!$%P_R!#qC%H8O2SH9!#YU%AQH7O1SH:!$%P+H8O1SH;O2SH<O2SH=!uH9H7QH:!u?':O2QH9QH<!$%PSH8QH;!sm';!$eF0H=!v0;V!v0%>!$%P+WO2SH?!uL,>O1SH@!$%P/W!}=$HAO2SHB!uK:>QH@!t\'@O2QH?QHA!$%PVW!tC,!#zc/!tS$!u[&63O4QHB!#}h2X!$%P2HC!#}h2HD!#}hAX!$%P&HE!#}h$HF!#}h$HG!up:DQHF!u_KHCQHE!#}hMX!td-!v'/XO!$%PhnO4QHG!vf3Y!$%P2HH!vf4I!vfBY!$%P&HJ!vf&K!vf&L!vf:IQH!>O3KHHQHJ!vfNY!td-!vf/YO!$%Pg90O4QHL!$%P0?!#;4K!,{0$!vu$M!#}0-H!w2$!$&BYZO4SHNO3O2SHO!s|0!|&$!$&EMe!$&E1!=dG%!$&E,kO2SHP!t30PO!$&ECnO2SH!>5K/H!>5K;9i!#4g$!>5K/H!>5K`9g!#8$&!>5K/H!>5K%!$&E2g03e=SHT!#~L?kO4O1SHU!$%S-20Q!s7$!#P9%y!s7'SHVQH!5EC'1JQHU!#_,$!sO%H!/@=%2O2!s[&!tD<lO4SHW!}=%1Q!tq%!#@l$!#F0+!5m~$1f0O2SHX!tn3X!tn3XO2SHYQHX!tn/X!tn0Y!tn3!tA2!{\Bn!{\'O1!&/0$Q11Q!$,W>o!vz%Z!w-%!u7-!s9,!th%FH!s9,SH[QHZ!$,Q0kQHZ!u=,[!sP%!$,QC:0!$,Q&lO2SH\Q!$,Q~6}!#Gx'!t^<!/ZF$3!$+cRTO!&u3T!$+o2!&tn'j!$,%2!$+s'!$YB%hO2SH]QF=!&s?$!$YF+!sy3d!sp,F?O3SH^!sP;!t#%mO2SH_Q!sM=d!tr?!t^,!sc9!$/?&H_O3SH!s=+jQG6!s[<H_!sd3CjO3SHa!s='k!sF3F=O3SHb!ug$!s$%SHc!uD;Hc!t{CCdO3SH!un4!wY+H]QG5!un1!&wi,!s$/!$1XF:!$/O,:!$/x7:!$1X$:!$1X=!s+0q!sz04!t-1r!t55s!tR3!$1r?:!$1r=!sB+tf7!t|0!t/>!$2+CA!$,iNG!$mMG!$'x$!&tV/:!$0d%He!$0|/16Q!&ti%!sC$fO3SHg!$^|+!$21VHgQ7f!&i1,F1!&lOF!u}QD9!tRBfQ7AQ!$3H'!u@ZG:!u@1!tAF!&h_+7!$3=[G8Q!&td}DF!$/4,HhQ!&t<F!uoAe!$4&O!&u0\!$8_,@!$69gG:QFD!$69Q!$5ND!$4yD!$4D,!~'F!wt-iO!&mgS!s+$!$4+L!&a2$!&aD$!$480B013;!s+$!&l?Q9IQ2=f:!#pZ'2D!$2s$SHj!#Dc-j!#Dc$A!#mM$!s[%!6%F%f:f7!sQ,f7!#E5,f:!#E4+2=QGCf!A_9%FGf@!sK+<QGEO3SHk!$4M+;!&lY%!#Cd$1Kf<f7!$5I'=O2SHl!$5I$:Q2Df9!$5I0!02U%20!sP%m!tu+;O3SHn!$5CU!$5O`!&k_-!&kY>!$5g>IO4SHoO1SH!-Gy?!sN%q!$5g,!s[%r!$5g-E!s3'Q20QHp!s1+!#IpO:I!#Ip+SHs!73d$fLQHsQHqQHp!t7%!$6h,HrfJfKfMfzf{fnp!,Lq%1Yp+08hp+08l!$69%!$3b$!&kS'\!$4]%!$43$\p!$6J2!>4''!$6DQ!$68S!s+$W!tT%i3]!te&8!s7$]i3^3z!>O>$3^i3_3H!s3&_i3`3z!>Pd$3`i3a3H!s3&a!s+$X!s+$Y!s+$!$6`~!$6`]!$~<$3[!}D&!#ls$Gk!#l>%GlO1O1SHt!#pY$mO3ei3b4Ok!B2k$3bi3c4Hown!s4$ci3d3IN!uN$3di3e2Bo!s2$ei3f4Dout!s4$fi3g3El!sA%g!zR&!$47%^QG[O3O2g03bKSHu!s;/6!tr,!sZ$f8!td$1}QG]O1O3SHveQHvQ7KQ1Eg06g^SHwQ11Q1!B@b$@O1SHx!t8$1!uV'_!uV%yQGaO3SHzO4SH{Q1E!t9$E!$18%FRf<!$rQ$Q!sw+H!>/|$1!sC&!s|0!#R{8LO4SH|O1O1QGcO3O3O4SH}!#xN$3P!u+%!t-9;O1QHz!sW%~!tk+f0Q!se-4}!se$~O2!u',!s^${O3g06h:!s~,!sx,5O6!w?&Hy!tI0GaO4!s^%Y!s;,!vD%5!wN&E!t60f9O3Q2?f:!wO$I0eQI0!#V%%H|O1SI1p!$k|$!#Uj+!s9,!#Uj'!s9+SI2QI1!#Uj0HQI1!sS+I2!sP%!$\=DM!#Uj&IO2SI3Q11!%,s7!%,v>Hb!s/&F>!#RX$I4!#OO9!%-=2eO2SI5!#PL%SI6!#QL8]QI6!#Qh:bQF@O3SI7!#Ot7!#Ol'!%-XD!#I\P!$TgBDFQ!%-v'QHi!#I\<!%+eB!#BG%B!#I2d!#HLFB!#JnGFB!%-I:!t`QHh!$W':6O6!%/G5!%/ES!#DS$!z{2!|o'f1!%/S+f!>f:$2Q2=f!'/E&0f2!#CD+!#B1$3O2SI8Q21f!$Mn$O2SI9Q2=QI8f6O2QI9!#AlK!#AB%!%?3ARO4SI:O1SI;!'+x&p+09NQI;O2!s0'f4f5fCfD!%/q&i3h!#=6$3!#:Z$hi3i!s7&!#:4$i!s='j3z3!%?X$ji3k3H!s3&k!uh,!%9o$f!%9n&SI<eQI<!#n@%I3!v^+=QI!}x$=eQI=!#d2?NO4O1SI>p!%Tx$!#5F,!s9+!#5F+!s9'SI?QI>!#5F0JQI>!#5F+?!sP%!#5FDO!tN%@p+09K!#f1$!%Avl!~C;2Q!%Gs/F2!%F4R<7f1!#IP'1!$W[,!%Em0fD!wo$fDf7O!>h>$!%5o$h!xf/!x_%!xX%!s+$[QHmg06i7!wJ/Jf>!w#$SIAeQIAg06iYQ!vU-Jf?!s2&SIBeQIB!$AK&6j;SICQFR!&ML$!$a@$yQ11QHtQGjO3SIDO2SIEO!$@a3fA!$@A/0!$0?&1QGjO2QHt!sY1Q!t5%A!#m&$!se0!$124!sR+!s{-qO2SIFQGuO2SIGO2SIHO1SIIfA!$0<&QFH!$+}%AO2SIJ!#m>/IFO1SIKQ!$0<%ILO2SIM!sc$!$0@IIIQIM!$0@QIHQIM!$0@96j!$7L$!s%$FHg06k2!um'IJ!$/bCH1QH2fAf!?NI%!uj%NO<QIGQIL!#zL8!$1W-G~QH0QIFQIK!#3%&K!$1/'H3OBOBO<!t-$!s|$6?!va$!#tg%!sQ$!#tK'!#5L$O!#rD1!s7$!w_%!wO%IOO2SIPQIO!#T_,IO!#rD-IP!#t4K!/0F%Q!#t15!$=VCTO4O2SIQ!#tQ'IR!u33R!u33RO2SISQIR!u3/R!u30S!#tQ<!taDU!ta%T!#tO0!uP$fF!tk1!s6$!tj-fFO2SIUfF!#X',F!tg0U!tg2fG!t,%Fz!>{d%!#<V'!%E'-FH!s5%SIVf0!t&-2f!t%-V!#<h'FHf1f3O!#vWCZO4SIWO1SIXp!$2B$!#9N,!s9+!#9N+!s9'SIYQIX!#9N0VQI!#yB+IY!sP%!#9ND[!#Gn&W!t}$!#\wP!#tO>!#ot,!#GN&Z!#G4%SI[!#sb9qO2SI\!s:1pO2SI]!#G_&d!#q23!sL%kO2SI^O3SI!#rk'k!#HW+!sZ2F>O3SI!tJ'I5!#H[%aO3SIb!#qC+SI!#rX:!t^+!uf+!#tY+h!tN<I`!t7$!t//d!#vCB!#u2'I^!vf+e!vf+f!s^&!vo5!vd+!ty+!#L3'I^!tp?!'m@&!tp'g!t;+h!w{:rO2!tC3!#MG+j!t:@!s/%5!tC2O3SIi!tE+j!wCF_!#wp'!s[&k!v7'j!s/4h!s/3C`QIe!s^&l!#Nh3!tD+!t2'!sP&m!sP4!wy+a!sP1n!t6-Z!s:&o!tS'!s/+!sL'!t#+!tZ5!uf+!v}+HaQCg!uo0p!sd'p!vU<!sd,`QI^!sd0q!sd'!s/+k!u3-i!zi2Ig!s7/!zB+!zT+C`QId!sZ3c!sZ2!#{O9!s$S!#|#>u!#zq/!#{N'tf6!#yi/!#{[35!s\-3!s='p!#zG0!#z,r!#w-B!#ya%hO2SIr!%[T,8O2SIs!#o>&It!#wGY!'db%5O2SIuQ7fQ!sz+!s^A!tZ%Iu!#UFN!#W`l!%$5%2O2SIv!%$F,=O2SIw!u7H!#WW$IvO!#z~_Iw!vR$v!tAOw!vR|Hh!t|Bv!#ud/!ujZFD!#}j0D:!$$+u<!w>E!$''0C~O2SIx!|,'9O2SIyO3SIz!xPbz!$$PM!te%!$$PP!v6Q@!tOBy!#_m1!xPYB!ujOy!ujT!yuDAQIr!tK'!srBHh!t<`IxQ!%9s41GO2SI{O3SI|!tUJ!#YH:CQDH!$&HgFBQIsO3SI}!v=$!tf4!$$h~!$$h5!'o?$!$$ni!$$q';!#L=$f6f3!#N3,:f!#`O+6f:!#LS%!#Nv':f9!sE+1!sE%!s_&9!%6y,1f9!s_0I!6'K%f;!t:03Q20O2f>!sP,f@!sO'!$&V$:O2SI~!#Rh-~!$&+-!+xm$SJ0!sh-B!t9+6!t9-6!s]%!sP&!uU';O3QGCQ!$&G$DI!#Qe$`!vD$Kf;f<O2QHlO3Q!$%Z~!$%ZE!'n;D!$%`$F{O1SJ!3jg?9]O4SJ!&h,%1Q20QJ!#az'!#VEN!7M9$2O1SJ3!9>D%!vs%5!wY&4QF}p+09Yf5f7f9f1QJ3QJ2QF|QJ1fMf3f2f4f6f8f:f<f?fQp+034flO!?5d%i3l2z!$$q$li3m2H!s2%mi3n2z!$#0$!#|/$Bi3o2z!$#$$!#{e$Ci3p2z!#i^$p!s+$Di3q2z!#i_$q!s+$!$$u$^!#}`'IEQHuQ!#bn+O6!#c+&!#yG&@O1QIDO3O2g06kU!s<3!#|W&1nQ11f?O2f@O3SJ5eQJ5!?[Q+3!vP$6O2!+It+J6!wF,bQ2c!s7$SJ7!#fN&SJ8!s/%!+I|/J6!+I|2!+Iy/!se,!z/$=QE~QJ8!~l9!#L82!#U9<F>QIaO3SJ9!#J5%!#Sc7!%Re3H]O3SJ:!$H4%!s[%!+@s5!#J?/G7f2QCsO4SJ;!#JZ+rf3QCv!#J6F!#GvF!#9eJ!sr@!#u{$Ix!srg!#9s$IxQIrO3!%HV/!s}a@Q!+=e&!t'$s!+/#K!#y+Y!#LHMs!sS$|!#Ay+!#=SgCz!v^%!+AW%!ByIj!s%:E>!&yl+!s$YSJ<!+5^h!#JM$!#Hy$FB!+4Z7!xB:!%P#EDFQ!&6f-3!%5U&!#E`%!#ABqQ!#@L8!#=P$!$@G%!%2^$!#h{$6O2SJ=Q1JQ1Kf7f8O2SJ>!#@[,3Q1Kf8!+/r$Q!$AN'7O2SJ?!$BE$!sz%!s_$!ACi$!sr&!+W$$J!/F8$f7Q2Df8!$AW&2=QJ?Q21f7QJ7O!%O`R!#>UI!+t2'ITO2!%/X&kO!'aj99UO4!#o5<UO4SJAO1Q1V!':E'VfIfNfUf=p!Ay\%!-g-$4O>!#<z&r!&/h$!#;t$r!s+$!&9l$r!vi+p+05!0#U$!s0$!v,&!%%r+I;p!&j;%JB!w[+BQJBO3SJCeQJCQ6?Q9?!$hC-9?O1O2!#lT?TO4SJDO1SJEp!%2R$!#lT+!s9,!#=2$FH!s9,SJFQJE!#lT0PQJE!sS+JF!sP%!#lT-J!8pd$9QO2SJG!#l@$Q!#<=@!#aF'!&;X'I5!#;g2ClO3!$5;$JHO3O3SJI!#<K3JI!#<#N!#_%&SJJ!#<+1!s@,KO!#_Dr!$1-87O6!#8SD!#SNdI{Q7f!$3tJ!tA%I!#SNk!#\\%s!#7jj!v,-!sr+GB!#6Yc8!zn6!#ML$5!#5|&f2!#ML,4!$4|,3f4O3SJL!#Ib,1f4O3QJLQ1J!sE$2!#5;W!&=C%DKp+09S!$41$Sf1QDK!~a$BO1fGf2f4f<O9!#4>&s2z!+3&$s!s8$!+5y$^!#IB%1JfB!sa$=O1O2!&FC?!}8'I5O3QF@!#Et3!$>&M!xBF!%i8'FB!#BabFCQFE!y34!&C2`!xB%Q1K!#|}$!#;m$GDf!%3b$f2f3!&L8:!&B[3!#QF$!#7>$M!#QF?!05T&JMp+05U!#:|&jO1f<!,':$!&y4$BQ1J!sC'!'v[$5T!#9U'J!$$8'fDQJFO3SJNeQJN!$|G'fCO2SJ!$~//JO!#9RCVO4O1SJPp!%4^$SJQ!#9R,!s<'!#9R,!sO,RQJP!#9R0!s8$!#9R'R!sP%3O2O2SJSQFH!{f,SJT!#9P81!#9\<!#Nj5=Q!#|\$SJU!#9C4U!#9CN!#qh&!#r/?u!#r/2v!$l|u;!#7|AwQ7A!#NJ+!#9?ZvQ7f!#O8,!tAGv!#9?j!#eg%w!#9?f!#;'$!#eE'IrO3SJV!t$g!#P`-FBQI{!#4}K!#N~EI{QIx!$hu$!t|5!sfF7@QFDO3SJW!x6$}!wa'!#e~~8!}eB!#<S$!$==%f7f5!#<S,8f5!#4l'7f8!#EG%!s6%2f8!$>t&f5QJ@!s3+3Q1Kf5f7O!+=E'!#LM$9!$fS':!sA%J!sO%6O2QJ>!#KeE!#c0Z!&cIBYO4SJXO1SJYp!%Dr$!s,$f!#L3:YO4QJYQ9SQJXO!%RMI!4{|%!#8u&oO1fIp+05Zf2f4fMfAfhO!xZ%B!#>{=!+@3$5UfDO2!%X\,j!tT+I!-%4&!#9s%!#g\'fEQJGO3SJZeQJZQJQQJSQ!#7t=!#76+9!#_17F=QJ9!#^pDJ;f1Q!#IEt!#3b@xQDF!#[+K{!#7>I!#J`98O6SJ[!t2Hs!#7/q{!#5-l7@QIs!#5-$!#IS4!sf@!#4x$!&c:+J\!#4wi!#4e9!#rL'5!#Y6,4!#4c'f6!s9+3!#4\15!#4<-2f5O2f4!#44'3f4O2SJ]f5!#JHY2!#3p'!#B2$UQJYO2QJYf1!s5$!&`f%fI!&`|+VO2SJ^f2f3p+08kO:!~]%i3t2z!&`^$!$j>$G!~]/!se,RO2fE!&ag'O2!vE0!$Ty2!}D&J!&i0%!}DZJ\!{OB}Q!'$v-O7SJ_!y]+J_!y+U!xi31JQDSf!#^>+2f3O2f!#va'!s;%1f2O!s?$Q1JQJ]!+G[&!x7?!,Rh4!#7l8W!#7l0mO1!&f-&,2BffTO!@@a$BQ!%k#2lO!%MH'!s9-!tCI!,T,'!%kQ0EfEQ1E!%r<+Vp+05Yf0O4i3u3buf!va$uf=QD\Q1A!$ke+GO1fEO3!%s]'!s7'O3SJ`g06l7!s>26!t3,Up+05XQJ`O4Q1Dg06lXSJaO1Q1!#iE$!:3v&DTf4f3f2!tJ%f1!C6^$!s@&5!sB%O4!s3&!}7$!#x,&Af2!$ya$!Cue$!w~%SJb!s|/f1!sb%4!#?R$2Q2[!Cvv&!t-+!tH&2!@K'%Jc!sp%QJc!sp&6!sN%!sp%6f5Q1Kf4Q2AQ8:!tM$2!tM,g06mW!tI'f0O5f1!$yg/!s-%0i3v3bs!#4m$vi3w3bs!#5$$!?pq$I!s+$<i3x4segs!s@$xQ1DQ!v_4Jb!zU$v!s+$w!zg$I!s+$<!s8$xf0!wU&Wp+05Z!xI,IO1fGO3SJd!xL,!s:+ef1!&-t$!x<+!se&Jd!u{$!s;'!#?K%Z!wX+QJd!wY%QJ!7s^'!sU+Xp+05[!tQ,JO1fHO3SJf!s{/X!s{&[!s{-f!s{&!tx+!sa&!s^/Yp+05\Q2?fJO1O4f0!sA,Zp+05]!tG,LO1fJ!sd1[!tD&^!tD,!sU+MO1fKO3!tR3!s='!&$@$!$u',NO1fLO3!}%0]p+05`f0!%}[$3Pf1Q2?!si$B!|C/\p+05_!sA&O4f0i3y3Hb'pB213y!sa$R!s+$y!%$[<i3z4H!~3$213zpB!+k=&3z!}S42?fFO1O4g06o2Q2T!&15/TfHO2SJ!3|5%!&15>X!&15,SJh!&0t[XfHO5SJi!&0t+U!zN%jO4QJ!/jn$Jk!&0LR_QJiQJgQJjO:SJ!s9$!+el%96g06VI!%VF$,2AF!&ti',5Hnobs!&1g+6g04M9Q2P!s9'O3SJmQJhQJkQJli3{1bn0113{!%pb&!t6/[!zD'9!/PB$aQ1bQ!,D[$KQ!DCp-p+09Jp+09Ip+09HQ1fQ1mp!&&U%!&vL$Ep+09!wg$Cp+09Bp+09Ap+09@p+09?!DAz0!#>B+UO2SJnO2!#Kx$>!sM%p+09TO2Q1qQ!DA7'Jn!sI%=Q1tQ1wp!&w]&;p+09:p+099OOp+098Q1xp+097Q1zp+09VQ!D@U,Q1aQ2<!DN,%!s/G!v5$f5!v7%!DF['O3O2SJo!vB4Pp+09!tT$N!vB%!um;[O2SJ!DD/$Jq!uk+5_O!DDk&G0O2SJr!#7Y+!v8,ZO2SJsQJqQJrQJs!vD1pO2QJr!vB,!wN3!vB%>!u@+T8O2SJtp!vx%!vO$\!vO-3i3|3a7'!~;$|O2i3}3a6!s5%}O2i3~3a5!s5%~O2i403a4!s5$40O2i413a3!s5%1O2i423m!D4>$4!x9$6p!+&g&m!z:$!z@1L!v|4Kp!zE+!z@,Hp!zEJ!wQ2J^!z3'?!vy,U!z33^!zV+!vo'!sN$!z8-!vo%9!z3&8!vb&W!vb,f0!'r@$!uR/M!uR4Lp!uW+!uR,!||%p!uWE!y};WO2SJuO2SJv!u?%@!ub,V!ub3u!v,+!ub'>p!ug1!ub%:!ub&9!ub&X!ub,Q1ag06B@Q1T!|xb!|k6Sp+09Rp+09Q!|kA^O2SJw!|k%x!|k,b!|k+!$g<>a!$g<&]!sg%y!}97]O2SJzQJxQJyQJz!vf1wO2QJy!vd,!wx3!vd%AQ!}+%@!vd&_!}+/!|}'!|v'!|o'!|h'!|a'SJ{!|]%SJ|f0O3i432ms!s9$3g070[!#9:+Q1]!$#|$!A^<c!w[0!#6x$!4O789!=#N>HNO3O!#]6:!=#7;!sy$+05Wp+05S!,#C89!=#=;!sd'O!1|189!<~x;!s_&4k!:&V?9Z!:&V,p+04cO!:&Y5!s?&O3p+04_!%D4$!s+$8p!/vc%9]QJvp+09VQJu!$oa$5[Q7kQI!1:o$57!/kw8!uU'!t$$op+05K!#AP9!sO%9Up+09Tp!|j1p!#:f0p+09Mp!#4P0p!#4JNp!#9r'p!#3Y5p!#HO%6Nf!tH$2p+04SfLfKf8p+05cp$1!;NV$6pB!'m~&43Q1IQ!D]k%p!#:Q$_p!#@_'!#=}c!#4'5!v5-!#4'@\O2SJ}!#3B$~!#4'+`!#4'G_!#4'&!,x'$K0!#4'6[O2SK1QJ~QK0QK1!#4'0}O2QK0!#4'+!wO3!#4'$?!#4'%>!#4'%]!#4'V!#4$$f0O5g03J=!wS+]!wS&\!t{&!wSu!zg-!wSA]O2SK!+4S$K3!wS,a!wSH`!wS'\!sg%4!wS7\O2SK5QK3QK4QK5!wS0K2O2QK4!wS,!|%3!wS%@!wS&?!wS&^!wS^1!DSu'a!w=$=QJ|!&JY$!|;,^!wf&]!u6&!w6&0O2SK6f2O5!st&3O2!sp1{!sl/_!sl&^!w-&QK6!+Ge$!}W&!&Vf?6QJm!#O;/XfLO2SK7!#O;D\!&YJ/!#O8Y\fLO5SK8!#O8+YfKO3SK9O4QK7!+uR$!#O5PcQK8QK7QK9O:!#N04[Q2Yf!Cp'$!vk%!{wq!#7o,!{wA`O2SK:!{6%;!{w,d!{wHc!{w'_!sg%<!{w7_O2SK=QK;QK<QK=!{w1:O2QK<!{w,!#912!{w%C!{w&B!{w&a!{wW!zj/a!zj&`!to&QK6f5O5!#[N$!wPV6!wP=Vp!wU+!wPAaO2SK>!vg%!#KH+!AES$!wPDd!wP'`!sg%@!wP7!xZ$AQK?QK@QKA!wP1>O2QK@!wP,!#=`2!wP%D!wP&C!wP&b!wPcb!wP&a!to&!vo&1O2f6O5!#3;Q\fPO2SKB!#3;D`!#3;f`fPO5SKC!#3;+]fOO3SKDO4QKB!#3;VgQKCQKBQKD!#3;6_Q2Yf7!+I/$!zcU8!zc=Xp!#di%9V!zcAcO2SKE!yz%F!zc,g!zcHf!zc'b!sg%G!zc7bO2SKHQKFQKGQKH!zc1EO2QKG!zc,!#EO2!zc%F!zc&E!zc&d!zcX!w$V9!w$=Y!w,,!w$AdO2SKI!v?%J!w$,h!w$Hg!w$'c!sg%K!w$7!x2$LQKJQKKQKL!w$1IO2QKK!w$,!#IV2!w$%G!w$&F!w$&e!w$U!~c/f!~c&e!uw&!#:~&O2f:!~cT`fTO2SKM!~cEd!~cgdfTO5SKN!~c,afSO3SKOO4QKM!~cWkQKNQKMQKO!~c7cQ2Yf;O:!#q~$f0!zaQ;!za=!#f{/!za?fO2SKP!yx%Q!za,j!zaHi!za'e!sg%R!za7eO2SKSQKQQKRQKS!za1PO2QKR!za,!#QC2!za%I!za&H!za&g!zaO!voN<!vo=\!vt,!voAgO2SKT!v-%U!vo,k!voHj!vo'f!sg%Vf5!vo5!wy$WQKUQKVQKW!vo1TO2QKV!vo,!#U92!vo%J!vo&I!vo&h!voM!~J/j!~J&i!sj$!~J+9O2f>!~JTdfXO2SKX!~JEh!~JghfXO5SKY!~J,efWO3SKZO4QKX!~JWoQKYQKXQKZ!~J7gQ2Yf?!~JL!vi%>!zP=!#NZ$p!#Xo$!zP?iO2SK!#Vr%\!zP,m!zP2H!#\n$9h!sP%]f7!z95hO2SK^QK\QK]QK^!z91[O2QK]!z9,!#\V2!z9%L!z9&K!z9&j!z9G!vGE?!vG=!#R$,!vGAjO2SK!#Lm%`!vG,n!vG2G!;b7$!&O$%Kaf8f4!vG3!w:$bQK`QKaQKb!vG1_O2QKa!vG,!#_|2!vG%M!vG&L!vG&k!vGE!}R/n!}R&mp!&IW$!vF&=O2fB!}RThf\O2SKc!}REl!}Rglf\O5SKd!}R,if[O3SKeO4QKc!}RV:3QKdQKcQKe!}R7kQ!E%m$!}RA!v`%A!z$=!#Lg$p!#Y7$!z$?lO2SK!#82%g!yL+60!z$+H[O2SKhf:f6!yq3kO2SKiQKgQKhQKi!yq1fO2QKh!yq,!vm$!#_8,!yq%O!yq&N!yq&m!yq?!v#<B!v#=b!v+,!v#AmO2SKj!v#%k!v#,1!v#,!z7$lf;f7f3!v#1!vc$mQKkQKlQKm!v#1jO2QKl!v#,!#j#2!v#%P!v#&O!v#&n!v#=!|j-:2!|j%:1!&SL$!|j'AO2fF!|jTlf`O2SKn!|jD:0!|jf:0f`O5SKo!|j,mf_O3SKpO4QKn!|jW7QKoQKnQKp!|j7oQ!E0h$!|j8!vW%D!y`=dp+09cp!#V\$!y`?oO2SKq!y`%r!y`,3!#BVF:2!#BV&!AUi$Ks!<eL%!z-0nO2SKtQKrQKsQKt!z-1qO2QKs!z-,!#[q,p+09S!z-%R!z-&Q!z-%:0!z-7!v<3E!v<=e!vA,!v<@:0O2SKu!uS%v!v<,4!v<H3!v<'!AVS$Kw!<[b%2!v</!wF$xQKvQKwQKx!v<1uO2QKw!v<,W!vA2!v<%S!v<&R!v<&1!v<5!}</6!}<&5p+0:4!}<+EO2fJ!}<S:0fdO2SKy!}<E4!}<g4fdO5SKz!}<+:1fcO3SK{O4QKy!}<W;QKzQKyQK{!}<6:3Q!E7q$!}</!vN%G!yu=gp+09f!z#$!yuA!y,$|!y4%}!yu,6!yuH5!yu&:1!sg%~!<TE&!yu-:1O2SL0QK}QK~QL0!yu1|O2QK~!yu,!#Z?,!z#$!yu%U!yu&T!yu&3!yu/Q7K!$1;'!v%7h!v-,!v%A3O2SL!u@%L2!v%,7!v%H!0js&:!#u,$L3!<r^'1!v%,!s@$4QL2QL3QL4!v%0L1O!s=$!v%+Z!v-2!v%%V!v%&U!v%&4!v%,SL5!v#$!|v,:!|v&9p+0:8!#k#$N!|oT4fhO2SL6!|oE8!|og8fhO5SL7!|o,5fgO3SL8O4QL6!|oW?QL7QL6QL8!|o77Q2YfO!|o'i443m!$M5$44!vk/9!vk&8!sZ$!#4c&QL5O2fMO5g072?p+0:<p+0:;!wE$!wB,p+0:6p!#5I&7p+0:4p+09@fffgp+06!sH$3!$-3+1N!$T4'GJO2p+0:!s'$!#8b$p+09op+09np!#JG'p+09kp!#U&'!{\$!<l{'2p!#\I0p!|u1fN!xi93fgO2SL9!xiE7!xig7fgO5SL:!xi,4ffO3SL;O4QL9!xiW>QL:QL9QL;!xi3!$GS%Dp!#RO5f0fYfQfVp!$/7&8p+097fOfzfSfRfwfpfPQ1C!#>+&!s%GHQ1I!DbO$:Mp+0:Lp+0:Kp+0:Gf@p+0:HO6Q1!0's$JQ1]!AZA$f0O2SL!+JU%L<Q!Cs?%1`Q1BfCf!#R/$:I!-/`$!$\:,9!'TI$fB!Bp0q:Ep+0:!y3$Cp+0:Bp+0:Ap+0:!u:$!{h$>OF!'T@&fC!#6c$!,]O&!u^$fz!,]=$!sI&D!#710!sO,If{!$dY%!$Rd'|!#@]$!-8X$!}S-P!}S&Op+0:N!}S+!#8c7!Ef~$!#8Z@JO2SL!B4L$L>f!A/U$!@&,%!#7u+IO2SL?QL!$HE%f}O2SL@QL?!#8#0=O2QL!#wz%f:f9f8f7OOf6QJ!}y$lQ1zfE!#:p,2f5O5!'VV$!t_%!t#%!B#6+!vF3Lf~O3O2SLB!$e^-:LO2SL!0#>%i451kpB0145!&78%!BP,$!sP%KO2SLD!s6%!t;%EO2SLF!&7}2!'/z$!s^,LO2O!&Q]'1f~!$TB%LG!#C{$!'Qg+!s]$LD!sS%LE!sL%H!uG+f0Q!sZ+!+?_&LHO2!sT$FO1Q5=QLDQLEO2!%Uz'!ut+Kf}O3SLIO2g042k!s</!%Uw0QL!ww$!$h{/!uq%KQLAO2O3ef~fm!s[+!sP%LK!uN$!'YH+QL!:k_$O!'T++!$Zd,!zg&p+01!%@F%YO3SL!vH&!ESy&f!,^_+d!&;h0!'5j%2!sj&@O1O!'V/4!ETi,!uA-MO2SLM!tH%!zw$N!wM+!%D?'!#@N;O!#@N&!v/$!&7D'!tR$QLOO3SLPeQLP!'G,7!u]%2SLQ!uq,O2SLRO1SLSQLN!$oH'!&5Q-LQO1SLT!s:%!u,&SL!'@w$LV!s\%!&<mILSQLV!&<mQLRQLV!&;QJLQQLT!zX'T!we+AO1QLU!&<}H!sV$!s'$!sn%!wo'<OBO<QLNQLN!t/'NO2!&<D$L!'3Z+!tD$HT!vI&B!&8D0!s9'!w'-!s9&SLW!s0%!%5o-1B!%fO,QL!8<z&!&8P&p+01CO!'178p!$<#%!&;a$L!'142L!'142LXO2SLYQL!'14-L!'14/L!'14>p!$Nq%!'0gH:!7H~$LZp+0:Q!tj/!s9,!tC%FH!s9,SL[QL!'0g0:QQL!'0g+L[!sP%!&93C:V!|U'RO!&93/!yr,!s%+!%9D:J:!%$X,!%Ka$L\!%a-9H]Q!&ZA;H]QI7!sB4L\!%%P3!%%T6!%L02s!%9Ot!%$'B!'#M-I{!%6H$L]O!%9]_L]Q!&~v~!&~v$!%&n89O6Q!&-C[!%`A$!u-,G9!%'2c!${Y$!%csh!%ef%!%NHg!%,j$!%_4%D!%I+7!yMLFDQI}!%^m+!%:'l!+/gK!%9z$!%+&&0Q2Df4f5O2SL^!#5f-^!#5f$!&z7/!%we&6f4!%:W,4!sP$!%r\&JQ1K!sw%f3O2QJ!-&-%!+/j$5!%_^%!s9%5Q2Df6QJ>!'aI-!s+<!%,+I!s+$!+/3+J4!#:,+!3w}%!#7t4aO2O1SL_f5O2O2f5QL_!sV$!#@W+U!%+k'f3f4f6frfz!#?I$!%^Z%p!%sZ,i462z2pB214!%tP$Fp!%,x1!%sx,!#C'4!12i$!:KP$SL`Q!&q@$!sB46QLB!,TE&!#?A$L`!#Bg/LBO2O3g073hp+0:Wp+0:V!uC$p+0:Tp+0:Sp+0:Rp+0:Qp+0:OfHp+0:Pp+0:M!#FM+M!tH%3QLL!#>p&6!sV$!s5$gp!#PC&Jp+0:Ip+0:!sm$Gp+0:Fp!#N_'!F4Y$!#LM1LM!w9$!F4n%!#LC$!#L=+LO2!@0q%:f9p+09of8p!#V]4jp+09]f7f5p!#_?'f2p+01cfxp+09dQDO!xv,!7[T$!s0$!#;}<!:l6$2frfqO4fp!%3a$bf4f0f3p!#w@'p+09^Osi474Hrl'!xb$7i483HlN!s3$8i493HA6pB0149i4:3Hu!s3%:i4;3Hb!s3%;i4<3FR!s3%<i4=3K!sZ&=i4>5Hinv!s5%>i4?2c!s2%?i4@3Fq!s3%@i4A2!t%&Ai4B2u5!s2$Bi4C2u4!s2$Ci4D2u3!s2$Di4E2e7!s2$Ei4F2e!sb%Fi4G2e!sb%Gi4H2e!sb%Hi4I2e!sb%Ii4J2e!$1:$Ji4K2e!#]3$Ki4L2u!s>%Li4M2u!s>%Mi4N2u0!s2$Ni4O2m!t:%OOni4P3HA!sM%PfH!$_d03|f!$}{&110!BO=&!-4B$!sL-}!sLH~!sLG40!sLH1!sLC!sF'10!sF,0!s#$!sl-4!sl?2125i4Q4HA!F&+$4Qi4R2c!vH%ROCO8i4S3Hbw!y}$Si4T5Hsepo!s5$Ti4U3Hak!s3$Ui4V5Hop2!s5%Vi4W4Hop1!s4$Wi4X3Hkb!s3$Xi4Y3Hnx!s3$Yi4Z2L!t,%Zi4[3Hkl!s3$[i4\3Hkh!s3$\i4]3Hk!u#$4]i4^4Hk3!t%%^i4_2E!sg%_i4`4L!%&r%4`pB213zi4a4U!s:'ai4b4Enxt!s4$b!u]$!-+`$Rf!%'p01!',M63ui4c1!t;%c!s+$5QFHp+09;QFIO2g075V!s5,O6OBi4d4Hl!t{&di4e4Hh!s4&ei4f4Hhv!uM%!%+w$gi4g5Hzac!t,%gi4h5HAlo!~S%hi4i3INA!s3$i!u-%!s+$Q!xS7!u4-!%,p$fi4j4Hsep!sf$j!s+,3ei4k6Hbelo!uS%k!s+,3d!s+$ci4l4U!''h%4!wj%li4m3_!BXv$4mi4n5Hm!sH$014n!t`?!|=+R!u-A3K!t6$bi4o5Eo!B#W%4oi4p3Eo!s3%p!w~?012Hi4q2!sR&q!sR7!{q1r3Ho!uS%ri4s2Hs!s2$si4t2F8!sk$ti4u2F!#5%$u!u[Ci4v2F!#45$v!sREw2F!#5i$w!sREx2F!#61$x!sREy2F!#6Q$y!sREz2F!#6Y$z!sRE{2F!#30${!z=Ci4|4Ok2!v$%|i4}4Ok2!ub%}!x/E~4Ok2!ud%~!sTCpB013b!u2D504Ok2!u`$50!sTE14Ok2!ub$5!#7<'1!sT<24Ok2!s4$52!t&E34Ok19!sT$3!sTE44Ok1!zH$54!sTE54Ok1!zj$55!sTE64Ok1!wj$56!sTE74Ok1!x2$57!sTE84Ok1!x2$58!sTE94Ok1!zr$59!sTE:4Ok1!x:%:!sTE;4Ok!/5[$5;!sTE<4Ok!/6@$5<!sTE=3Ok!x9%=!sSE>3Ok!x8%>!sSE?3Ok!x7%?!sSE@3Ok!x6%@!sSEA3Ok!x5%A!sSEB3Ok!x4%B!sSEC3Ok!x3%C!sSED3Ok!x2%D!sSEE3Ok!x1%E!sS?!,lI'Ri5F3Hby!sY$F!t-EG4Hmok!sT$G!sTEH3Hz!t\%H!sSEI3Hz!yf%I!sSEJ4Herr!sT$J!sTEK4Hfdn!sT$K!sTEL5Hwant!sU$L!sUEM5Hsize!sU$M!sUCpB013!tRFN4H!B?e%5N!sTEO4Eai!uV%O!sTEP4Edi!vZ%P!sTEQ4E!BA0%5!#B'BIp!yi&R3L!#6,%!#Dl?!t/%S4Hg!yi&S!t]ET5Hfil!w4%T!sUEU4Hrng!sT$U!sTEV5Hdisj!sU$V!sUEW2Hz!sR$W!sREX4Hmem!sT$X!sTEY7Hfields!sW$Y!sWEZ3Hz!sS%Z!sSE[2G!zG$5[!sR'1!zm>2f!sx7!#NS22g!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sL?2125i5\6HenvsppB215\i5]4STKf!s4$]!#;:&215]i5^2MI!s2$^i5_3HbdpB015_i5`3Hc!#6u$`!t>+!#4h;a4Hcl!#:~$a!sTCpB013!#7CEb3H!#O4$5!#HzEc5Henv!s5$5c!sU'!~&72!sU$d2LK!sR$di5e2LV!s2$e!u^Ef2CR!sR$f!taEg3VS!t_%g!sSEh3SP!sS%h!sSEi3FRS!sS$i!sSEj4ART'!sT$j!sTCpB013!#EmEk4Hr!#:G%k!sTEl2H!#8=$l!sREm3He!#=#$m!sSEn3Hg!za%!#VICi5o3Hf!t$%o!sSEp4Henv!sT$p!ydCp!#>%%q!}&$E!x4%q!t2?!zB%r3Lc!#?4$ri5s5Lcse!{U%s!zFEt6Labov!#>;$t!sVEu5Lmo!BZ&$5u!sUEv6Ltran!#<5$v!sVEw5Lrefl!sU$w!sUEx4Lloc!sT$x!sTEy4Lp!#Z<$5y!sTEz5Lpush!sU$!#WFD5{4Low!#D^${!sTE|5Lper!{3%|!sUE}5Ls!xC'}!sUE~4Lst!|d%~!sTD603LmipB0160!z&D613HA!v2$61i623LRT!s3$2!vnD633LOW!sS$!#VxD645USP!#Fn$6!#VyD653SP!|M$6!#VxD662LO!sR$!#VvD673LOS!sS$!#Vu'!#8Z;682HU!sR$8i695HrngE!s5$9!v;E:5Hacc!sU%:!sUE;6Hhome!sV%;!sVE<4Hcl!sT%<!sTE=4HBf!xS%=!sTE>4HB!$6F$6>!yVBIi6?2Hu!sR$?i6@3Hr!~I$6@!t5EA3Hba!sS$A!sSC!s+$!#o7?2123i6B2HbpB216Bi6C3Hfc!t,$Ci6D5Hfro!}T$6Di6E5Hused!s5$!'r\$3i6F4Hac!sX%Fi6G2H!u@%Gi6H2H!v[%Hi6I2HA!s2$Ii6J3HFD!s3$Ji6K3HM'!s3$Ki6L2FR!s2$Li6M4Hi!#9#$6Mi6N3Hb4!s3$Ni6O3Hb3!s3$Oi6P3Hb2!s3$Pi6Q3Hb1!s3$Qi6R2!#BM$6Ri6S2!uL&Si6T1F!s1$Ti6U2t!|j%Ui6V2t5!s2$Vi6W2t!t<%Wi6X2t!t;%Xi6Y2!/lV$6Yi6Z2!/mP$6Zi6[2!/mx$6[i6\2a7!s2$\i6]2a!t-%]i6^2a!t-%^i6_2a!sb%_i6`2a!t-%`i6a2a!sn%ai6b2a!uA%bi6c2a!yp%ci6d2t!sJ%di6e2t!sJ%ei6f2t!sJ%fi6g3xr!y;%gi6h3j5!tT%hi6i3w48!s3$ii6j3w4!sZ%ji6k3w!$,G$6ki6l3w!#f{$6li6m3w!#41%mi6n2j!sf%ni6o2j!se%oi6p4left!s4$pi6q3!y''qpB012<i6r2!Boi$6ri6s1g!s1$si6t3mo!xo%ti6u3P!x|&ui6v3Σ!s3%vi6w3lvs!s3$wi6x3cr!s3%xi6y2I!#5I$!D,s$6o").
Qed.

(** The copy loop, any fuel. *)
Theorem grA_loop : forall n, grML n.
Proof.
  induction n as [|n IH].
  { intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
           x9 t3 t4 t5 t6 F fc cf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
    cbn [gz_read_loop]. rewrite gunr_munr. apply implMA_unr. }
  intros crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
         x9 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hl Hacc HBA Hused Hfrom Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  2: { exact (grA_arm_cpy n IH crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2
                a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Nh0 Hl Hacc HBA Hused
                Hfrom Hfc). }
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (_ & _ & _ & Her & Hm & _).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & _).
  assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hl31 : 0 < left < 2 ^ 31) by (clear - Hl Hacc Hzacc Hlen0; lia).
  assert (Hzl : zlen acc <= len0) by (clear - Hacc Hl; lia).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbe : crs + cr_of FGz_error <= cr_of FGz_read) by (clear - Hb1 Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
       exact (grA_arm_end (S n) crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2
                a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hbe Hble Hinv FR HM' HFD HA Eh0 He Hl31 Hzl HBA Hused Hfrom
                Hfc). }
  destruct (Z.eq_dec (g_how g) LOOK) as [Ehl|Nhl].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
             a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 He0 (or_introl Ehl) Hl31 Hzl HBA Hused
             Hfrom Hfc). }
  destruct (Z_lt_le_dec left (g_size g * 2)) as [Hsm|Hbg].
  { exact (grA_arm_fetch n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
             a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 He0 (or_intror Hsm) Hl31 Hzl HBA Hused
             Hfrom Hfc). }
  assert (Ehg : g_how g = GZIP) by (destruct Ehow as [E|(E & _)]; [exfalso; exact (Nhl E)| exact E]).
  exact (grA_arm_decomp n crs lvs Σ' PM' mo' g st m acc left j0 j8 w16 w24 w32 w40 w48 j56 xra t0 t1 t2 a0 a1 a2 a3 a4
           a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 F fc cf Hb2 Hb4 Hinv FR HM' HFD HA Eh0 He0 Ehg Hbg Hl31 Hacc HBA Hused Hfrom
           Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* The set-up, the skip loop, the entry                                      *)
(* ------------------------------------------------------------------------- *)

Local Notation frS := (grA_frS A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation frL := (grA_frL A ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

(** After writes inside gz_read's frame: what [grBA] says (the caller's buffer is not in the frame). *)
Lemma grK_ba_frame : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g : G) (acc : list Z),
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp -> munch [(usp - 272, usp)] m m' -> grBA m g acc ->
  grBA m' g acc.
Proof.
  intros crs lvs Σ' st m m' g acc Hinv STKf MU HBA.
  unfold grBA in *. destruct (Bool.bool_dec hb true) as [Hb|Hb].
  - pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
    pose proof Hclaws as (Lcf & Lck & Lcs).
    pose proof HenvE as (HenvE0 & _).
    pose proof Hinv as (Henv & _ & _ & _ & _ & _ & Hcl & _).
    pose proof Henv as (Henv0 & _).
    pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -272)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                  ltac:(rewrite grK_sp'; lia) ltac:(rewrite grK_sp'; exact STKf)) as Henvsp.
    pose proof (Lcs _ _ _ _ _ _ _ _ _ Henvsp (Hcl Hb)) as Hbfs.
    rewrite Hb in HBA |- *. destruct HBA as (rest & Hba & Hrl & Hu).
    assert (Hz : 0 <= zlen acc) by (unfold zlen; lia).
    exists rest. split; [| split; [exact Hrl|]].
    + apply (grA_u8arr_agree m m' _ _ Hba). intros x Hx. apply MU. cbn [outside]. split; [| exact I].
      rewrite ggA_len_gz_bytes in Hx. lia.
    + apply (grA_u8arr_agree m m' _ _ Hu). intros x Hx. apply MU. cbn [outside]. split; [| exact I]. lia.
  - apply Bool.not_true_is_false in Hb. rewrite Hb in HBA |- *. exact HBA.
Qed.

(** S: the copy loop's set-up (writes inside the frame), to its head M with nothing delivered. *)
Lemma grA_setup : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config) {T : Type} (act : @M St T) (Q : T -> St -> config -> Prop),
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  grBA m g [] ->
  (forall (m1 : mem) (k0 k8 : list byte) (v16 v24 v32 v40 v48 : word) (k56 : list byte)
          (xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' : word) (c1 : config),
     grI crs lvs Σ' st m1 g -> rw_cells asegs m1 (usp + -272) (frM k0 k8 v16 v24 v32 v40 v48 k56) -> grBA m1 g [] ->
     ASTA RT Σ' (pin PM' mo')
       (eq (MS (gMR xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' (Bf + zlen (@nil Z))
                    len0 (zlen (@nil Z)))
                F (wz GRDA_M) fc None m1 (seg_rom asegs))) c1 ->
     implMA act st Q c1) ->
  implMA act st Q cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf T act Q Hinv FR HM' HA HBA HK.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frS in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as Hbelow.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-.
    eapply (grA_wms RT AF) with (P := fun m' => gzh st m' A (Some g));
      first [exact ART' | exact LOW' | exact FR | exact STK | exact MI | exact Hgf
            | exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | (intros m' MU' WM' Hg';
               apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st m m' _ g Hg'
                        (proj1 (pf_api_read g Her Hm g eq_refl)));
               apply (disj_all_keeps asegs _ _ m m' MU' WM'); unfold disj_all; refine (Forall_impl _ _ Hbelow);
               intros [x y] Hxy; cbn [fst snd disjoint_from] in Hxy |- *; split; [lia| exact I])
            | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HMs & HA1). clear HA1x.
  destruct HMs as (xra1 & t01 & t11 & t21 & a01 & a11 & a21 & a31 & a41 & a51 & a61 & a71 & x21 & x41 & x91 & t31 & t41 &
                   t51 & t61 & m1 & k0 & k8 & v16 & v24 & v32 & v40 & v48 & k56 & -> & FR1 & ST1 & Hgf1 & MU1 & WM1 & MI1).
  assert (Hsub : sub_fp [(usp - 272, usp)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  pose proof (grK_inv_write crs lvs Σ' st m m1 g g [(usp - 272, usp)] Hinv STKf MU1 Hsub WM1 MI1
                (fun m'' MU' WM' => ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM'
                   ltac:(apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia))
                Hgf1 Her Hm Hrok eq_refl) as Hinv1.
  pose proof (grK_ba_frame crs lvs Σ' st m m1 g [] Hinv STKf MU1 HBA) as HBA1.
  replace (wz Bf) with (wz (Bf + zlen (@nil Z))) in HA1 by (f_equal; unfold zlen; cbn; lia).
  exact (HK m1 k0 k8 v16 v24 v32 v40 v48 k56 xra1 t01 t11 t21 a01 a11 a21 a31 a41 a51 a61 a71 x21 x41 x91 t31 t41 t51
           t61 c1 Hinv1 FR1 HBA1 HA1).
Qed.

(** From S, nothing delivered: the copy loop. *)
Lemma grA_s_loop : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  grBA m g [] -> gz_used g <= gz_used g0 -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel g len0 []) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA HBA
         Hused Hfrom Hfc.
  eapply (grA_setup crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
            j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf _ _ Hinv FR HM' HA HBA).
  intros m1 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' c1
         Hinv1 FR1 HBA1 HA1.
  exact (grA_loop gfuel crs lvs Σ' PM' mo' g st m1 [] len0 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3'
           a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' F fc c1 Hb1 Hb2 Hb3 Hb4 Hinv1 FR1 HM' HFD HA1 (proj1 Hlen0)
           (Z.add_0_l len0) HBA1 ltac:(change (zlen (@nil Z)) with 0; rewrite Z.add_0_r; exact Hused) Hfrom Hfc).
Qed.

(** From S at the end of the input (x.have = 0, eof set), nothing delivered: the copy loop's end arm. *)
Lemma grA_s_end : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> grBA m g [] -> gz_used g <= gz_used g0 -> grFrom g -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel g len0 []) st (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He HBA
         Hused Hfrom Hfc.
  eapply (grA_setup crs lvs Σ' PM' mo' g st m xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
            j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc cf _ _ Hinv FR HM' HA HBA).
  intros m1 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' c1
         Hinv1 FR1 HBA1 HA1.
  exact (grA_arm_end gfuel crs lvs Σ' PM' mo' g st m1 [] len0 k0 k8 v16 v24 v32 v40 v48 k56 xra' t0' t1' t2' a0' a1' a2'
           a3' a4' a5' a6' a7' x2' x4' x9' t3' t4' t5' t6' F fc c1 Hbc Hbl Hinv1 FR1 HM' HFD HA1 Eh0 He Hlen0
           ltac:(change (zlen (@nil Z)) with 0; clear - Hlen0; lia) HBA1
           ltac:(change (zlen (@nil Z)) with 0; rewrite Z.add_0_r; exact Hused) Hfrom Hfc).
Qed.

(** From S with the handle [set_past 1 (set_skip14 0 g)] in the head (written from [g]'s at [m]), out empty at the
    end of the input: the copy loop (PGzgetsOkA's [gA_past_m0], here). *)
Lemma grA_past_s : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m m1 : mem) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (c1 : config),
  crs + cr_of FGz_error <= cr_of FGz_read -> (lvs + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g -> stk asegs m (usp + -272) usp ->
  rw_cells asegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> (16 <= length pad0)%nat ->
  munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 A
    (gunA_hd 0 nxt (x_pos (g_x g)) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g)
             (g_junk g) how (g_again g) start eof 1 (g_level g) (g_strategy g) rst 0 (g_err g) (msg_addr addr g)
             (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells asegs m1 (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len0) x6
                 (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m1 (seg_rom asegs))) c1 ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_read_loop gops gfuel gfuel (set_past 1 (set_skip14 0 g)) len0 []) st
    (fun x s' c' => implMA (mret (pr_fin14 x)) s' grQ c') c1.
Proof.
  intros crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6
         j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc c1
         Hbc Hbl Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 He Hused Hfrom HBA
         Hfc.
  pose proof Hinv as (_ & _ & Hgf & Her & Hm & _).
  pose proof Hgf as [_ Hok]. destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (Hok1 : gz_ok (set_past 1 (set_skip14 0 g))) by (apply sk_past_ok; apply sk_skip14_ok; [exact Hgok| lia]).
  assert (Hinv1 : grI crs lvs Σ' st m1 (set_past 1 (set_skip14 0 g))).
  { eapply (grK_head_move crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) nxt nxt inp outp start skip 0 ni no ti to
              how eof past 1 rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
      [ | | reflexivity ..| exact Hok1| ].
    - change (msg_addr addr (set_past 1 (set_skip14 0 g))) with (msg_addr addr g).
      cbn [set_past set_skip14 set_skip set_seek g_x g_fd g_path g_size g_want g_direct g_junk g_again g_level
           g_strategy g_err x_have x_pos].
      rewrite Eh0. exact GH1.
    - apply (sk_past_fields addr (set_skip14 0 g) inp outp nxt start 0 ni no how eof past rst ao); [| exact Hm].
      exact (sk_skip14_fields addr g 0 inp outp nxt start skip ni no how eof past rst ao Hfields).
    - apply sk_past_er. apply sk_skip14_er. exact Her. }
  assert (HBA1 : grBA m1 (set_past 1 (set_skip14 0 g)) []).
  { apply (grK_ba_head crs lvs Σ' st m m1 g (set_past 1 (set_skip14 0 g)) [] Hinv); [| intros _; exact Eh0| exact HBA].
    eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [clear - Hx; lia| exact I]. }
  assert (Hused1 : gz_used (set_past 1 (set_skip14 0 g)) <= gz_used g0).
  { rewrite (gz_used_ok _ Hok1). rewrite (gz_used_ok g Hgok) in Hused.
    cbn [set_past set_skip14 set_skip set_seek g_x x_pos g_skip]. clear - Hused Ok16. lia. }
  exact (grA_s_end crs lvs Σ' PM' mo' (set_past 1 (set_skip14 0 g)) st m1 xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4
           x6 x8 x9 x11 t3 t4 t5 t6 j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136 F fc c1 Hbc Hbl
           Hinv1 FR1 HM' HFD HA1 Eh0 He HBA1 Hused1 Hfrom Hfc).
Qed.

(** The skip loop's register file (PGz_readAW1's [grA_lr], at [len0]). *)
Local Notation gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0) (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16))
       (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB) (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6).

(** What gz_read does after its pending skip: 0 on its failure, else the copy loop. *)
Local Notation KS :=
  (fun (r : G * Z) (s' : St) (c' : config) =>
     if snd r =? -1 then implMA (mret (fst r, @nil Z)) s' grQ c'
     else implMA (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
            (fun x s'' c'' => implMA (mret (pr_fin14 x)) s'' grQ c'') c').

(** The skip loop's head (L) with nothing pending at the end of the input (x.have = 0, eof set), any fuel: skip :=
    0, past := 1 and S; inside a gzip member with no error yet, gz_error first, by its contract (PGzgetsOkA's
    [gA_loop_eof], here). *)
Lemma grA_sk_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 He Hused Hfrom HBA Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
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
  assert (Hbe : crs + cr_of FGz_error <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hble : (lvs + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  (* no gz_error to raise: skip := 0, past := 1, S *)
  assert (GO : (g_how g <> GZIP \/ g_err g <> 0) ->
               implMA (gret gops g) st (fun g' s' c' => KS (set_past 1 (set_skip14 0 g'), 0) s' c') cf).
  { intros Hne. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wl_eof_go RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He
              | exact Hne | exact MI | exact Heofr | exact Hhowr | exact Ok18i | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
    destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                    x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                    k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & (GH1 & _) & MU1 & WM1 & MI1).
    apply (implMA_retF nstep). cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    exact (grA_past_s crs lvs Σ' PM' mo' g st m m1 nxt inp outp start skip ni no ti to (g_how g) (g_eof g) past rst ao
             pad0 pad1 p1 p2 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x6' x8' x9' x11' t3' t4' t5' t6'
             k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F fc c1 Hbe Hble Hinv STKf Hzs Hfields
             Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1 GH1 FR1 HM' HFD HA1 Eh0 He Hused Hfrom HBA Hfc). }
  eapply skA_eof; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0 | exact He
                            | exact Eain].
  cbv beta.
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb]; [| exact (GO (or_introl Nhg))].
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee]; [| exact (GO (or_intror Nee))].
  clear GO.
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to PAST *)
  rewrite Ehg in GH. rewrite Ee0 in GH.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wl_eof_err RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART' | exact INA | exact FR | exact GH | exact Hzs0 | exact He | exact MI | exact Heofr | lia
            | exact 0]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & (a3' & a4' & a5' & a6' & a7' & ->) & HA2).
  clear HA2x.
  eapply (grK_err crs lvs Σ' PM' mo' g st m [] GRDA_PAST t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a3' a4' a5' a6' a7'
            (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0) (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16))
            (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB) (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6 F fc c2 _ Hbe Hble
            Hinv HBA HM' HFD Hfc Eh0 Heof1 Ehg ltac:(unfold GRDA_PAST; lia) ltac:(unfold GRDA_PAST; reflexivity) HA2).
  intros e' mg st2 m2 Σ2 F2 fc2 cf2 v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 He' Hinv2 HBA2 KAB Hfc2 STK2 MI2 HA3.
  cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq. apply KAB. clear - Hyq. lia. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
  pose proof Hinv2 as (Henv2 & _ & Hgf2 & _ & Hm2 & _ & _ & ART2 & _ & SP2 & _).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  destruct (grK_rel st2 m2 (PDecomp.pd_ge g 0 e' mg) Hgf2 Hm2) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 &
    ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & Hzsb & Hfieldsb & Hmemb &
    Hzb & Hdisjb & Hrngb & Hfileb & Hgokb & L16b & _ & _ & _ & _).
  change (x_have (g_x (PDecomp.pd_ge g 0 e' mg))) with 0 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  (* PAST: skip := 0, past := 1, S *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true HA3).
  { intros ms <-. eapply (grA_wpast RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART2 | exact LOW2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HS & HA4). clear HA3x.
  destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3'' & a4'' & a5'' & a6'' & a7'' & x2' & x4' & x6' & x8' &
                  x9' & x11' & t3' & t4' & t5' & t6' & m3 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                  k88 & k96 & k104 & v112 & k136 & -> & FR3 & ST3 & GH3 & MU3 & WM3 & MI3).
  exact (grA_past_s (crs + cr_of FGz_error) (lvs + lv_of FGz_error)%nat Σ2 (fun _ => True) (cfg_model cf2)
           (PDecomp.pd_ge g 0 e' mg) st2 m2 m3 nxt2 inp2 outp2 start2 skip2 ni2 no2 ti2 to2 how2 eof2 past2 rst2 ao2
           pad02 pad12 p12 p22 xra' t0' t1' t2' x1' a0' a1' a2' a3'' a4'' a5'' a6'' a7'' x2' x4' x6' x8' x9' x11' t3' t4'
           t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F2 fc2 c3 Hbc Hbl Hinv2 STKf2 Hzsb
           Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb L16b MU3 WM3 MI3 GH3 FR3 mat_stable_true fdfs_only_true HA4 eq_refl He
           Hused Hfrom HBA2 Hfc2).
Qed.

(** The skip loop's head (L) with nothing in out and a skip pending, any fuel: at the end of the input
    [grA_sk_eof]; else gz_fetch by its contract, which (on the empty file) leaves out empty: -1 returns 0, 0 is L
    again at the end of the input (PGzgetsOkA's [gA_loop0], here). *)
Lemma grA_sk0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbc Hbl Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom HBA Hfc.
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { assert (Hbce : crs + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by (clear - Hbc Hc0; lia).
       assert (Hble : (lvs + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
       exact (grA_sk_eof n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra
                t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hbce Hble Hinv FR HM' HFD HA Eh0 He Hused Hfrom HBA
                Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & Ehw & Eef & _ & _).
  subst how eof.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hbcf : crs + cr_of FGz_fetch <= cr_of FGz_read) by (clear - Hbc Hc1; lia).
  assert (Hblf : (lvs + lv_of FGz_fetch <= lv_of FGz_read)%nat) by (clear - Hbl; lia).
  rewrite Eh0, He0 in GH.
  eapply skA_fetch; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Eh0
                              | (left; exact He0)].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (grA_wl_tofetch RT AF);
      first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
            | exact ART' | exact INA | exact FR | exact GH | exact MI | lia | exact 0]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & a2' & a3' & a4' & a5' & a6' & a7' & ->) & HA1).
  clear HA1x.
  eapply (grK_fcall crs lvs Σ' PM' mo' st m g (wz GRDA_RF1) t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB))
            a1' a2' a3' a4' a5' a6' a7' (wz (A ≫ 3 + SHB)) (wz Bf) (wz ((A + 112) ≫ 3 + SHB)) (wz len0)
            (wz ((A + 8) ≫ 3 + SHB)) (wz (A + 16)) (wz (A + 112)) (wz ((A + 88) ≫ 3 + SHB)) (wz SHB)
            (wz ((A + 16) ≫ 3 + SHB)) t3 t4 t5 t6 F fc c1 _ Hbcf Hblf Hinv HM' HFD Eh0 Hfc HA1).
  intros [g1 r1] st2 cf2 Σ2 HC FRS2 CR2 SP2 VS2 LV2 LK2. cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite grK_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GRDA_RF1; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells asegs m2 (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -272)) ERRNO_IV yq Hfr2); [rewrite grK_sp'; lia| apply grK_out_errno; lia]. }
  pose proof (stk_of_rw_cells asegs _ _ _ FR2) as STKf2. unfold grA_frL in STKf2.
  cbn [app cells_size csize Nat.add] in STKf2. replace (usp + -272 + Z.of_nat 272) with usp in STKf2 by lia.
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  destruct (grK_ba_call crs lvs Σ' st st2 m m2 g g1 [] Hinv Hfr2 P4 HBA) as (Hfr02 & Hclb & HBA2).
  assert (Hused1 : gz_used g1 <= gz_used g0) by (rewrite (same_pos_used g g1 Hpos1); exact Hused).
  assert (Hfrom1 : grFrom g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
  assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
  assert (Hinv2 : grI (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1).
  { exact (conj Henv2 (conj Hfr02 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj Hclb (conj ART2
             (conj FRS2 (conj SP2 (conj VS2 (conj CR2 (conj LV2 LK2))))))))))))). }
  destruct (grK_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _ & Eskb).
  subst skip2.
  rewrite Eh1 in GHb.
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { pose proof Henv2 as (_ & _ & Hlive2 & _). inversion Hlive2 as [|? ? H _]. cbn [fst snd] in H.
    rewrite <- Hfileb in H. exact H. }
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  assert (Hskr1 : 0 < g_skip g1 < 2 ^ 63) by (clear - Hskr P3 Hsk; lia).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: L again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    assert (Hbc2 : crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by exact Hbc.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply (grA_wf1_more RT AF) with (P := fun m' => m' = m2);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | reflexivity | exact MI2 | exact Hskr1
              | (intros [N _]; discriminate N) | lia | exact 0]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & HL & HA3). clear HA3x.
    destruct HL as (xra3 & t03 & t13 & t23 & a03 & a13 & a23 & a33 & a43 & a53 & a63 & a73 & t33 & t43 & t53 & t63 & m3 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR3 & ST3 & -> & MU3 & WM3 & MI3).
    exact (grA_sk_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2 m2
             k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104 v112 v136 xra3 t03 t13 t23 a03 a13 a23 a33 a43 a53
             a63 a73 t33 t43 t53 t63 FF2 fc2 c3 Hbc2 Hbl Hinv2 FR3 mat_stable_true fdfs_only_true HA3 Eh1 Heof1 Hused1
             Hfrom1 HBA2 Hfc2).
  - (* -1 with nothing pending: 0 *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite Eh1; reflexivity).
    cbv iota. cbn [fst snd]. replace (-1 =? -1) with true by reflexivity. cbv iota.
    assert (Hcx : crs + cr_of FGz_fetch <= cr_of FGz_read) by exact Hbcf.
    eapply (grK_exit (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 g1
              [] [] (fun _ => True) FF2 fc2 _ cf2 Hcx Hblf Hinv2 STKf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply (grA_wf1_fail RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART2 | exact INA2 | exact FR2 | exact STK2 | exact GHb | exact MI2 | lia | exact 0].
    + intros x _. exact I.
    + intros m' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m' [] lo ART2 LOW2 MU' WM'). apply wclient_nil.
    + intros m' _ MU' WM' MI'.
      assert (KEEP : keeps asegs (fp_of addr (owned (Some g1))) m2 m').
      { apply (disj_all_keeps asegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
        cbv beta. cbn [disjoint_from]. exact I. }
      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ g1 Hgf2
               (proj1 (pf_api_read g1 Her1 Hm1 g1 eq_refl)) KEEP).
    + exact Her1.
    + exact Hm1.
    + exact Hrok1.
    + reflexivity.
    + change (zlen (@nil Z)) with 0. rewrite Z.add_0_r. exact Hused1.
    + change (zlen (@nil Z)) with 0. clear - Hlen0. lia.
    + exact Hfrom1.
    + intros m' MU' WM'.
      exact (grK_ba_out m2 m' g1 [] [] HBA2 ltac:(change (zlen (@nil Z)) with 0; clear - Hlen0; lia) MU' WM'
               (fun _ => I)).
    + exact Hfc2.
Qed.

(** gz_skip's loop from L with a skip pending, any fuel: bytes in out are skipped (then S and the copy loop, or L
    again with nothing in out: [grA_sk0]); nothing in out: [grA_sk0] (PGzgetsOkA's [gA_loop], here). *)
Lemma grA_sk : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read ->
  crs + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read ->
  (lvs + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat ->
  (lvs + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat ->
  grI crs lvs Σ' st m g ->
  rw_cells asegs m (usp + -272) (frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (gLR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs))) cf ->
  g_skip g <> 0 -> gz_used g <= gz_used g0 -> grFrom g -> grBA m g [] -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st KS cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1 t2 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hb1 Hb2 Hb3 Hb4 Hinv FR HM' HFD HA Hsk Hused Hfrom HBA Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (grA_sk0 n crs lvs Σ' PM' mo' g st m j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136 xra t0 t1
             t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf Hb1 Hb3 Hinv FR HM' HFD HA Eh0 Hsk Hused Hfrom HBA Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  assert (Hb : hb = true).
  { destruct (Bool.bool_dec hb true) as [E|E]; [exact E|]. exfalso. apply Bool.not_true_is_false in E.
    unfold grBA in HBA. rewrite E in HBA. exact (Nh0 (proj1 HBA)). }
  destruct (HbE Hb) as (_ & _ & _ & _ & _ & _ & HU).
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof Hinv as (Henv & Hfr & Hgf & Her & Hm & Hrok & Hcl & ART' & FRS & SP0 & VS0 & CR & LV & LK).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite grK_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as STKf. unfold grA_frL in STKf. cbn [app cells_size csize Nat.add] in STKf.
  replace (usp + -272 + Z.of_nat 272) with usp in STKf by lia.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (grK_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & L16 & Ehw & Eef & Eps & Esk).
  subst how eof skip.
  pose proof Hgok as (Ok1 & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Hh0 : 0 <= x_have (g_x g)) by (clear - Ok1; lia).
  assert (Hs0 : 0 <= g_skip g) by (clear - Ok16; lia).
  assert (Hh31 : x_have (g_x g) < 2 ^ 31) by (clear - Ok1; lia).
  assert (Hs63 : g_skip g < 2 ^ 63) by (clear - Ok16; lia).
  assert (Hbl1 : crs + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by (clear - Hb1 Hc1; lia).
  assert (Hbl3 : (lvs + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hb3; lia).
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  pose proof (gz_used_ok g Hgok) as Eu.
  assert (Hpk : x_pos (g_x g) + sk_k g <= POS_MAX) by (clear - Hk2 Eu Hused HU Hlen0; lia).
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| exact Hpk]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) past rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) past rst ao Hfields Hm Nh0
                Hsk Hh0 Hs0).
  assert (Hfrom' : grFrom (gz_skip_have g)).
  { split; [exact (proj1 Hfrom)|]. change (x_pos (g_x g0) <= x_pos (g_x g) + sk_k g). pose proof (proj2 Hfrom) as Hp.
    clear - Hp Hk1. lia. }
  assert (Hused' : gz_used (gz_skip_have g) <= gz_used g0)
    by (rewrite (sk_have_used g Hgok Nh0 Hsk); exact Hused).
  (* the invariant for gz_skip_have's handle, from the head the walks leave after a step over [k] bytes *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
            rw_cells asegs m1 A
              (gunA_hd hv' (nxt + k) (x_pos (g_x g) + k) GZ_READ (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
                 inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g) past (g_level g) (g_strategy g)
                 rst sk' (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            grI crs lvs Σ' st m1 (gz_skip_have g) /\ grBA m1 (gz_skip_have g) []).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'. split.
    - eapply (grK_head_move crs lvs Σ' st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g)
                (g_skip g - sk_k g) ni no ti to (g_how g) (g_eof g) past past rst ao pad0 pad1 p1 p2 Hinv STKf Hzs Hfields
                Hmem Hz Hdisj Hrng Hfile L16 MU1 WM1 MI1);
        [exact GH1| exact Hf'| reflexivity ..| exact Hok'| exact Her'].
    - apply (grK_ba_head crs lvs Σ' st m m1 g (gz_skip_have g) [] Hinv); [| | exact HBA].
      + eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [clear - Hx; lia| exact I].
      + intros Hbf. rewrite Hb in Hbf. discriminate Hbf. }
  eapply skA_have; try first [exact gret_mret | exact gbind_mbind | exact gunr_munr | exact Hnobs | exact Nh0].
  - (* nothing left to skip: S, then the copy loop *)
    intros E0. change (g_skip g - sk_k g = 0) in E0. cbv beta. cbn [fst snd].
    replace (0 =? -1) with false by reflexivity. cbv iota.
    destruct (Z_lt_le_dec (g_skip g) (x_have (g_x g))) as [Hlt|Hge].
    + assert (Hr1 : 0 < g_skip g < x_have (g_x g)) by (clear - Hlt Hs0 Hsk; lia).
      assert (Ek : sk_k g = g_skip g) by (clear - E0; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wl_part RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | exact Hh31 | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
      destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                      x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                      k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      destruct (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 Ek eq_refl (Z.sub_diag _) MU1 WM1 MI1 GH1)
        as [Hinv1 HBA1].
      exact (grA_s_loop crs lvs Σ' PM' mo' (gz_skip_have g) st m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x2' x4' x6' x8' x9' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F
               fc c1 Hbl1 Hb2 Hbl3 Hb4 Hinv1 FR1 HM' HFD HA1 HBA1 Hused' Hfrom' Hfc).
    + assert (Eeq : g_skip g = x_have (g_x g)) by (clear - E0 Hge Hk1; lia).
      assert (Hr1 : 0 < x_have (g_x g) < 2 ^ 31) by (clear - Hh0 Nh0 Hh31; lia).
      assert (Ek : sk_k g = x_have (g_x g)) by (clear - E0 Eeq; lia).
      rewrite Eeq in GH.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
      { intros ms <-. eapply (grA_wl_done RT AF);
          first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
                | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
                | lia | exact 0]. }
      intros c1 HA1x.
      destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
      destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                      x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                      k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
      assert (Esk0 : g_skip g - x_have (g_x g) = 0) by (clear - Eeq; lia).
      destruct (HMV m1 (x_have (g_x g)) 0 0 Ek (Z.sub_diag _) Esk0 MU1 WM1 MI1 GH1) as [Hinv1 HBA1].
      exact (grA_s_loop crs lvs Σ' PM' mo' (gz_skip_have g) st m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7'
               x2' x4' x6' x8' x9' x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F
               fc c1 Hbl1 Hb2 Hbl3 Hb4 Hinv1 FR1 HM' HFD HA1 HBA1 Hused' Hfrom' Hfc).
  - (* some left: all of out skipped, L again with nothing in out *)
    intros N0. change (g_skip g - sk_k g <> 0) in N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { unfold sk_k in *. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hr1 : 0 < x_have (g_x g) < g_skip g) by (clear - N0 Ek Hk1 Hk2; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (grA_wl_more RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact ART' | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact MI | exact Hr1
              | exact Hh31 | exact Hs63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    destruct (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek (Z.sub_diag _) eq_refl MU1 WM1 MI1 GH1)
      as [Hinv1 HBA1].
    assert (Eh1 : x_have (g_x (gz_skip_have g)) = 0)
      by (change (x_have (g_x g) - sk_k g = 0); clear - Ek; lia).
    exact (grA_sk0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104
             v112 v136 xra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc c1 Hb1 Hb3 Hinv1 FR1 HM' HFD
             HA1 Eh1 N0 Hused' Hfrom' HBA1 Hfc).
Qed.

(** At the entry, after writes inside gz_read's own frame only: the invariant, nothing spent. *)
Lemma grA_entry_inv : forall m1, munch [(usp - 272, usp)] mE m1 -> wmono asegs mE m1 -> mem_inv asegs m1 ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  grI 0 0 Σ sE m1 g0.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#%lOp%1p%2p%3p%4p%5p%6p'2p'3g0038S10g003[S11g0049S12Q!s%1g004^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g005CS1:Q10Q11Q15!sH%;O1pB1000g05gYg01UGS1<g00^dS1=g0000S1>Q1>O2S1?g00_DS1@Q!s9$g00\YS1Ag00A@S1BQ18p,2spO2S1Cg00PRS1D!t|28HS1E!tL$S1FO1S1GO1!tX%HO1S1IO2S1JQ1CO4g02GUS1KQ1?O1S1LO3S1Mp,2mEf0O3g03NMg00?LS1N!s<%1O3g01gQQ1Nf2O2g01WGS1OQ!sF$Stp,3ptrp,2DSp,2ISp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'2sE!tQ$!sy&g00Cg!t=52g0O!wh$Pg01OIg005e!sL3O3S1Q!sQ%2S1ROBg01X`!sL3Q1RO4S1Sg01\o!uS:6rd_eofQ1R!tn$O7S1Tg00gXg00aWS1Ug00XQS1VQ!wj1!s%^E!s%:!sA>!s%5!{1$!y$%WO1S1X!s6'!s$oS1Yp,2loO2S1ZQ1UQ1V!s6$Q1JO2S1[!s9%g00@cS1\Q1C!vC$6O1S1]O2g00iCS1^O2S1_Q!vh$;5S1`!{y%j_S1a!sY$]O2S1bg00X3S1cO3S1d!t#%Q!|B$k?p,2RTp,2ΣO2S1eg00lWO2!th+f!sT'\!s9$g00n2O2!tr&gg00WWS1hQ1\Q1P!x41W!ua+2g00oLS1i!sG'!#31%j!s6$!wl23!vB1kO2S1lO2S1mO2S1nO2S1!tg$!~@$qO2S1rO2!ts$ZQ1rg00<OS1sQ1cg01mJS1t!uR$!z>$f8!{<%6f0!sT%!s]$[Q1qQ!sX$Q!sS0<!sS-!sJ%UQ1_Q1p!sS7@!sS-!sJ%UQ1dQ1o!sS7D!sS-!sJ%UQ1fQ1n!sS7H!sS-!sJ%UQ1gQ1m!sS7L!sS-gQ1mp,5Hlawsg00oi!#433Cl!#4-+envp,5framep,6clientO8!yo$11E!sa83envO5S1u!sL%2d!sL@v!sL%4?!tR@O5S1w!sP%5`!ss:4S1x!sI%7<!uJKO7S1y!s[%8]!s[CO6S1z!sS%:9!uK@{!sL%;T!sL<!tO+6S1|!sT%=7!sQ&!sK$!sE&3S1}!sE%>Y!sE9~!sE%@<!sE820!sE%A^!sE91!sE%CA!vMB!xi'6S22g01Dc!uPD!sZ,7S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?!{87Q!{8-uQ2?!{e$vQ2>!sS7U!sS-!sJ%UQ1wQ2=!sS7Y!sS-!sJ%UQ1xQ2<!sS7]!sS-!sJ%UQ1yQ2;!sS7a!sS-!sJ%UQ1zQ2:!sS7e!sS-!sJ%UQ1{Q29!sS7i!sS-!sJ%UQ1|Q28!sS7m!sS-!sJ%UQ1}Q27!sS7q!sS-!sJ%UQ1~Q26!sS7u!sS-!sJ%UQ20Q25!sS7y!sS,!sJ&UQ21Q24!sS7}!sS-!sJ%UQ22Q23!sS6p+01B!sV-2Q23p,5HenvEg01LQS2@!{TB7cl_livep,9cl_!{5$s!#;W+p,1c!t8%,2mEg01Mn!#@r4!#Bj4Q1RO6S2Ap,2spp,2tp!#<<$@Q1U!tG'!t#/Q!sQ57S2B!wH$`Q19!s>$g00NMS2CQ18g01OkO2O3S2D!~4%QGS2EQ1=!tl%!#GO$2FQ2Fg00^MQ1?Q!#GU&!#DL'1QhS2G!sW+f0O3O1g01RES2H!s=14g00_d!#>f/2IO3i202pnpB0120Q2AO3S2J!t]%RbS2KQ1?!v~/1cO1Q2IO3S2L!xC$KQ1=!#@;$0NS2MO2S2N!wM11c!t`$S;!tI1OO3S2Pg01TVS2Qg00\9S2RQ1?Q2IO2S2Sg01U0S2TQ!s<$!tS3O2S2UQ2RQ2FQ2AO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\!z8:G!z8-BQ2\!uK$DQ2[!sV:K!sV-!sM%UQ2JQ2Z!sV:O!sV-!sM%UQ2LQ2Y!sV:S!sV-!sM%UQ2PQ2X!sV:W!sV-PQ2Xp,5Hheap!zZCfAO8Q2E!yk$?Q1VQ2H!yq%f0O3S2]!#Dh&2^i212iv!y7$1S2_g05dm!|N'!zD$!yL&`O3fc!tE1p+01[!tJ'Q!{\$Q1\Q1Cg00AjQ1HO1S2aO2S2bO2S2c!tm-Bg01hgQ1>Q2b!tg$!#H#'f0O2Q1Vf0Q1CO2O2i221z!tm$2g021XS2d!vM$Vg00[YS2eQ2SO1S2fQ1\Q2eQ2UO1S2g!s1$VO1S2hO2S2iO2S2jg01miS2kQ2M!tI$QQ2e!sp$22?S2lQ2SQ2fg01nlS2m!sH$fO2S2nQ2WQ2ig01oFS2oQ2M!s%&!vp$!|,$22aS2p!tC$!s%$1\g023AS2qQ2UQ2gQ!sv&gO2Q2VQ2h!s7'hO2OBO<S2rf1O4Q2jQ2d!tg$!|#$2NQ2OO2S2sp,5fk_ofg023dS2t!|1%ug025AS2v!vR$!ux'sO1S2wQ2e!s['Q!sV$1S2xO2S2y!sK$v!sh%zQ!v,4Q2lQ2uQ2yQ!ub7Q!u]1Q2qQ2sQ2w!uG'wO2!tE0Q2x!sA'!tL${OBQ2v!tQ'!sA'!t_'O<p,4HfkEO4S2|Q2zQ2d!|2$Q!uw-6]S2}O1!uT12S2~!sP48:S30!sP531!sP49WS32!sP63!zY%Q1cp,5cr!sA$}!sA%4!sA530!sA%5!sA62!sA%6!sA'\Q1\!sz0!sl2!s5;!th'7!so+!t20!s]C8!uq%!yw$Tp,5lv!tN-!s3%!u<'9!s84:!sW,!su&;!sr%!sP,2!so6<!s]4=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3E!#PD%V!{40}!{4$3F!yi%3G!sI5!tH$1S3H!sI&I!sI62!sI%J!sI&KQ1UQ!xC%!x-%!wq%!w-%!vU%!w}'!sm%!vX,O1S3L!s;/!tM'MO2S3NQ!s-%O!s]0!}H%3PO2S3Q!}s+!vf0O1S3R!sc&SQ!sQ%TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]g02;4S3^Q2~Q3EQ3GQ3\!~O8!vz0Q3F!}N&3F!~+7{O<Q3^Q31Q3DQ3IQ3[!szA30O1Q3H!sz'H!sz?3Q3CQ3KQ3Z!szB2O1Q3J!sz'J!sz?4Q3B!s+$Yg02;]S3_!s4$4Q2mp-0Q34O2Q1`!s1%Q34O3eO3!s_$5Q3A!s+$XQ3_!s/$5!sZ'5!sZ,5Q35!sZ,6Q3@!s+$W!sZ$6Q36!sZ'6!sZ,6Q36!sZ,7Q3?!s+$Vg01nNS3`Q37O1!sB$8Q3>!s+$UQ3`Q38!s=&;Q3=Q3QQ3T!#7g83:Q3O!#7gJ39Q3N!sSJ!{_0Q3L!wH'L!wH$!{e,Q3M!sA'!{#$aOB!sF4!s;0!w}$3P!s['!{T$bO<!uU:<Q3S!u$S!yJ%R!t0'R!u$6!t`83bO<O6!s$3p,4HresO4S3cQ!|y$<CS3d!#<m$3!tw$1cQ2wO2S3fQ3d!#383g!sI&3LO2S3h!sI%!#580i!sI'FO2S3j!sl/!#3#&k!sI'RO2S3l!sI0!#44%m!sI'!wO$n!t7/!sl'o!sI'JO2S3pQ3d!#B5$3q!u>'fO2S3r!sb0!t,&s!sb'HO2S3t!sb$vO1!s_'!#?R'3u!sA$VO1S3v!sD'hO2S3w!s?$UO1S3x!s?'gO2S3y!vV0!#61%z!t>'!y9${!vV0!sI&|!sl'xO2S3}g02<hS3~!#eB'40!sG&1C!#Ap%c!s?$!s1'bO2S4!#oU%!s+%S42g02=YS43Q!#dA%XO1S44O2S45Q1h!s^$jO2S46!sl&44O2!s?'iQ1j!s7$S47O2!sy'8!s/'9!tG'!sg$:g02>AS4;g02>]S4<!sc%f1O3pB0000i232HapB0123S4=Q4:Q4;!tD'7O2S4>!u2+!sI$?Q!u,&kO2S4@Q!tr+1k!tr,l!tg,A!s/'B!t&&!tR%1k!tR,!tL'C!tL01lO2S4D!tL1EQ3~!#hG&5O1S4FO2S4G!sY'P!w>+4F!wI,aQ1P!s7$S4HO2S4I!wT1JQ!wO,WO1S4KO2S4L!uP,4K!wD3!sH$M!u[,N!s/'O!u[04K!u[5P!w%1MO2S4Q!u[1Rp,5HBf6!#D_-2BfO2S4SQ1h!s3$!wc&TO2S4UQ1UQ4SQ4TQ!#Lk+Q2b!ux%2b!#Lm%f0!sK%f6Q2mg02?AS4Vg02?g!yF'O2Q46eS4!u|$XQ4Nf:Q!s3%YQ4Af=!s3&ZQ48!#5{&Kg02H5S4[O1g007<S4\Q!s3%2bSS4]!#LA$HaS4^Q1>f2O2f1g02c1S4_Q1>O1O4S4`g02I?S4a!s8$g02TES4bg02JAS4c!s;'JlS4dg02KKS4eQ4eg02KkS4fg02I]S4gQ!sQ&Q4dQ!sG$Q!sB$LKS4h!tU%M6S4i!u,$3O2S4jg02RES4kg02cOS4lQ1>Q!sG&!#nW%2S4mg02NcS4n!s>$IO2S4o!#Xs$2OFS4pO7S4qg00UWS4rQ4e!tz$dYS4s!t_7Q!tv9Q!tq$Q4jQ!t\$N@S4t!s7$mQ!tG%2aO2O3S4uO4Q4pO7!snBuQ4kQ4m!sS&O7O8g02Of!sY,!yd$vg02PHf0f2!y$$0;OS4wg00;oS4xO2Q1`Q4wg02Q:f0f!y4$xO3dg02Qf!v'$cf1O3O4S4yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{{$7i284__x2!s4$!yp+Vf0Q1Af1!w:$O2S4z!{D%f1Q1\f2!v0$S4{!{K%4{f2O2!}G'!|W$7!s+$8f0Q1C!{x$p+01nO3i297__arith!t[$9i2:7__sat70!s7$:i2;!s7%68!s7$;i2<!s7&5!s7$<i2=2H!~1%=i2>1H!s1$>f1f0O2n200100001012!s/$00i2?1a!sb$?i2@!ss&4!s7$@!sy'A!s=&6!s7$Ai2B!s7&7!s7$B!tZ'C!s=&9!s7$C!u&'D!u;&1!s7$Di2E6cstr1!s6%Ei2F!s6%!u[%Fi2G5cstr!sl%Gi2H!s5$!uh%Hi2I!s5$!tI%Ii2J!s5$!ti%Ji2K!s5$!v+%Ki2L!s5$!uF%Li2M!s5$3!s5$Mi2N!s5$2!s5$Ni2O!s5$!te%Oi2P!s5$!td%Pi2Q4cstr!s4$Qi2R5Hres!sC%Ri2S5HfkE!s5%Si2T4Hbd!s4%TQ1BQ18Q2cO2g01ehO6g0768Q1MQ1<!#d@02loQ1CO4Q2`O3S4|!#\p,1>g064]S4}Q4|!#\-$Ug03?cS4~!#6[,f1O2S50Q1hf1!#6\%O1Q4}Q2`f1!#Pv$!sV'Q1J!|I$1hf2!sQ-;!#76$!s{03!sM%3!sx34O2g033]S51!s}05!sV%5!s}/Q!#]j$2jQ2rf7O4S52!s3$|Q2zQ3cQ3]Q3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ!#Bc,3uQ3vQ3wQ3xQ3yQ3zQ3{Q3|Q3}Q40Q42Q45Q49Q4=Q4?Q4@Q4BQ4CQ4EQ4GQ4JQ4LQ4OQ4PQ4Rg03?BS53!#=-&!uL$`Q1>Q4FQ1cO3O1!s6&1PQ1\g03@<S54Q4Fg03@YS55!s`'O2Q4HO2O3!$2n&3A6S56!sE%Q2mQ4Vg03A]O2S57!#=Z%4FO2eO3!wk$IQ1hQ4H!sr&g03BCS58g03B_S59!#>v'5:eQ5:Q53!#C}&!u$,1]!u$$S5;!u',CQ1\Q54Q1]Q55!#DX'5<O2Q1b!t|,Q56!sC%Q!tj+1]!tj,1!s:$b!s:$O2Q58Q59!ss,=eQ5=!#>g'!#>B-!y9/U!y9%U!y9+!#>C'5Q4;Q4:f=f0f1O!#6z$?Q4:Q4QpB112?f>Q4WO1Q4Nf8!sR&C!sR4D!sR&D!sR&Af;!sR&H!sR4>!sR&I!sR&!#88'!s%/<Q4[g02^_S5>g02_KS5?!#=S$a>S5@!s1$1lkS5AQ!s%21tO!$+q$5BO1S5CO1S5DO!}_$EQ!sk$Q!sf$Q5CO2S5F!s4'!s`&2O3O3g02agS5GO2Q1KQ4[O1O3Q!#@`%Q4]!z`$!s+/!#@Q$f6!s<;^Q1>f6O2O4f6!s>'O4O4f2!st7!sT$5O2S5H!sU/!s2;O4f1!sm<3O2S5I!tR+4O2S5J!sr?Q!#B\%Q4b!#??8!s=8g03D=S5K!#@yU!#B-$!{2$Lg02MYS5M!s<'cO2S5N!#@L&6Q!#B7%!#AsC5MQ4t!y:$3Da!xL$L!#CW,2!$39&!$7X&S5O!s,%P!xo%!sR'GO2S5QO3!tO'8!tO,!v;9!uw;!#D1V!tQ%FO2S5R!#CL/!s^Bmg02d2S5SQ4j!sX&S5T!v]1b!t^U5QQ5MQ!wS+!sra!uG%!#H6$jQ4oO3S5U!t$g!yN&YO2S5VQ4kQ5R!u#hNQ5S!wY'!yR$!yH%O2!w$+W!t/+!xsn5U!xh1!x6%O8!s$,Q4vQ4ypB212!#BU$!#Bj$6!#Gx$!#Gp$i2U4__x3!s4$Ui2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x!sd%XQ!#7>45;g03EhS5X!#:Y%1`Q1>f1!#;/'f6O2f5!#:z,!#Hz$3!#A2'f1!#:d$!sg16Q1cO3Q1Vf5Q1Af3!#Mw$5Y!#Tk%Yf6!#T%&f8O!#l-&1Af6!sO&Zf7!t-%7f6!t-0!s+J!#JE'!s+$U!s+$V!s+$W!s+$Xf0Q5<Q1bQ1P!#C'$bQ1CfAf^p+028p+02@p+02Dp,3HA0O<!wL$!#Gz$:!s+$Ci2Y2z!#K1$Y!s+$;!s+$B!s8-!s\%!#J#$Yi2Z2H!wP%Zi2[2H!wj%[!#J{<!s^$?!#>6/S!v4%S!#>6'ei2\2H!yA%\i2]2H!#Hm$]i2^2H!#Hj$^i2_2H!#Hg$_!s+$=!s+$>!tm-!ty%A!u9-!uE%!#KM%!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$TQ58O4i2`2_!#N7$`i2a3Hxq!s3$a!vG=Q4}Q1Mf1O2e!sQ%i2b2!s]&bg06ISQ1MQ4|O2ep+01ZO6p+01Yp+01XO>!$1A2!$$A%Q!$#t-O7f\!$$h4\!$$e$1LQ1J!s]$!t+$g038fS5[Q4\Q2FO1S5\Q5\g02iLS5]Q19Q19Q5]!};'!$2i7f2!t%$!ui$7!#S:%JO2S5^O2i2c2lo!uS$cO2i2d2tp!s4$dO2i2e1O!s3$eQ2AQ5[!t=I!$'$&!t>&5^!#Cg%c!s-&d!v$$!su$!slF!sS$!so2!#N\$51Q2BQ1[fC!#L>/2!$$e%!#L;~!#L;S!#HR71[!#H7&Q4XQ4NQ4YQ4AQ!#^y0!#E,%!#E5&`!#BaCq!#:k+q!#8QH!t:&4z!#Y/%Af2!#68%_!#X{DoO!#3&$!#4}-!~L%<!t+$=!s+$!#XD20!#4G2!s+$!#3D~!#3DQO4!s$&:p!$Eh'!z],!}m7O7g077UQ1NQ1MQ2`!sH+]!sM%+01[g0795Q1?Q2_Q1?g06RIS5`!sV$G!wL%f0O3S5aQ1AQ2]Q5a!#;s$0121Q1?!$:{$Q1>Q2^Q!s^21O3S5b!s^$H!s9,Q5!#PY,f0!yl'!$6^+!#X@'!wg$4O3!$6h%Q51g00a=S5cQ1V!#_3$1Af1!#_$$Q1J!#<k%C!s7&!#VS19!};~!};q!uV+LQ1AfKfL!uV3!s7$!}_=p-!vt+!s%+<Q4[Q5>!#P_&F!#Ph0BO2!s1&1tO2S5dO3S5eO3Q!#PaF!#PE%!#P%05Jf5Q5HO4f5!#O`15I!#NsE!#JP@Q4k!#M5,EQ14!#F[$S5f!#Gdgf!#Ie,!#Gj'3O1O2!#Ir%g!t5h!#Ig$f!#Igr5P!#I]'!sz'g03ED!w0V!#l:$j!v&'mQ4jO3O3!u-$!uz'g031\!sk7f7O6O7!#IoN!s+$U!s+$V!s+$Wi2f4__p!#k7$f!{?7Vf1!#b_$Vf4Q!#HO,5!#HO'7O2S5h!|d,4Q1Af5f4!#HF$ZO2f9!#9J,!#H:Tff!#|9$C!#F<$P!#f#&fRfSfQp+026p+02:!#H9%!#8|$!#::P1!#::~!#::fQ58O4!#8N1!#7n+2f1O4S5iO3S5j!#8^-Q5iO3Q5jO2O3ei2g3Hxy!uw$gi2h1!s1%hi2i1x!s1$i!v5%i2j1p!v:$12j!v:%12212!#`C&2`f2O6g079U!#;>$O2eO8g07;3Q1N!#;N/O4g07<!$nr~!s0$4H!si$4H!sj$!#=G3^!yL%g0!#H-%6cOg07=j!t`52g0O4Q1Ug07?F!sE:g07@b!sB:O2g07B>!sD8!#JR$,3Hm0!s6$Q2mQ1:Q1QO1Q1RO2O8O3f0OHQ!$rE~!$rE/!v9&Q!$qR$6Jj!$S#&AF!$OJ&!v_%_Q1M!#D,$,5Hart!s;$!sf%!xU$g06LFQ1JQ1CQ1LQ2IQ2O!}]&>!#Q3+0!#Q3$!$MM&g035YQ1UQ!#p?'^O2O2S5kQ5cg03S0f1O1!s2%TOQ2If1O2!s5%UhQ2Of1!sj$WC!s2&!s$%Q!#o?~!#o?Z!#J&8!#r@+!$+w$fK!$tml!s%Y7O1!s$uS5l!#B-@!#9g0!#B$1!#Aw$DO2!#B9,dO3!#Ar'!sU2EQ!#B65!#ks@!#B-$If4!#iy,!s2/2!s2-!#l\>4Q5J!sa24!#jhO!#g<V!#A{-6O2S5m!#Ay%n!#gJOQ5SQ5!$+E+!#eJ`t!vo$mQ5L!#@Y$!#e[$5lO2S5o!#fTgjQ4kQ5n!#DTl!#j9'!#l@C!#fV+!$1?[!w]R!vQ'!#Cr+!#CtTQ!|q0UQ1VQ5_!$#y$h!#OH+VQ1\f3!#zg$5l!#C{$2Q1Af4!$0;%!#D&%3O2Q5h!#fI%5!#eb%f6!sZ$!#Cq?!#Cw=f0Q1PQ1CfR!#5i$Qp+020p+024!#e%$!#Cd$!#C^$!#Cd~!#Cd~!#Cd;keO3i2k2H!#Bg$k!#Bm$g06Mb!#<<,O3O8O<g01^OS5p!$mv,+01_O3!$6V$p,2hbQ4xO3S5qp,3HbEf0O1!wt$h!$>2,5r!s9'\!s9$p,4len0O2S5s!$>D$5tQ1U!$w<'!#X[/p!sY05S5!$}R$2@H!$p+%!$jJ-!sW56!sT%Am!#@w$mE!sD0!#B_$2C@!$pP-!sF1V!$cE$D[!#Bf9!uC+g02F8!#>Z&S5vO2S5wO2S5xO2Q1UQ5rQ5xQ5uf0!s1&1UQ5tQ5w!s:&!s1$1UQ5uQ5v!s:&uQ5vf1i2l3_H!#MP$li2m1C!s1$m!#^550!z;'012>i2n3_!$83%n!#^b>012>!s+$`!sL+1!sL5!$8I$o2Hb!sR$oQ5qQ5u!|z%S5yQ51Q!$tlk+01a!#iP3!$t<$!#^o?a!#^o$4wQ4\g07C_O1!zd%!$6@3BfQ5sO4g01UgS5zO3Q5zi2p2hbn0112p000!vl$S5{O7S5|!{%$!#GU~!#GU1a!#GU&S5}!tJ$S!s+$!%5D$1Z@!#JQ;1[WO3S5!#qA$T!yh$y!s+$!}}2aO3S6!#u|$`Q4\Q2NO1S61Q2OQ2OO3S62!t?+Q1eQ1eO3S!$IG%!sV$1;O1S64g01!$vh165Q65O3S6!$f\'Ag01a<!sK17Q1cO2Q67O2S6!$e^'SQ2TQ2S!#]S$69O2S6:g01bW!$q<1I!s%$AQ2AO6S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2Q51!#pc5!z957Q2\f5!{I$DQ2[fD!s1$JQ2Zf@!s1$LQ2Yf<!s1$PQ2Xf8f7!#fd'4Q51Q5|Q6FfU!zv@!#fl&Q5{f4!#J}~!#J}qVQ1CQ1C!#HHC!#n-2^!#go$2S6G!#F1+!#@cE!#Ay+!#@&>!tA$Vf0f0O2!#>J$!#Ow$!#yU$!#mi~!#mi~!#mi9!v<$}Q5{f0O2Q58!$Ta,iO!zV$5}Q6Ef2Q51Q1SQ6Dp+01\!s?$~Q6C!#V+$!sC$TQ6Bp+01[!sC$yQ6Af!s?$60Q6@f1!s1$2Q6?Q2mQ61Q2O!|U$Q63Q6>!$b,%1e!s:&6Q6=!sN$4Q65!s:&8Q6<!{C~!{Cr68!{;Q!{1L!$3J&5N!#L&%!{<OQ1Af0Q1cO2!{D067!{D~!{D~!{DD51Q6:Q6;g01l@Q6:Q1VQ!%$t%f!$<[$6HO2S6I!$}X9SQ2fQ2nQ69Q6H!$}aK!s\'1tQ1c!{A'c!%$3$!{$~!{$sI!{$z!#73$t!{--!#7>OQ1\!{&&!{$-2f!{$~!{$~!{$CO4g07E3!#@U4A!#>e+!s$5i2q4Hclc!sj$qi2r4ART!v>%ri2s4Hgf!s4%si2t4KEE!tN%ti2u3F!$WG%ui2v5Henv!s5%vi2w6Hbelow!s6$wi2x3Hbd!vu$xi2y3Hcf!s3$y!#JQBi2z3Hcl!s3$z!sSE{5Hliv!$4f${!#K/>!sU%|3H!$2L%|!sSE}6HenvE!s6%}!#L4A>i2~3Lcw!sS$~i305Lcse!t:$30!u>D316Labo!u?%31!sVE25Lmono!sU$2!sUE36Ltrans!sV$3!sVE45Lref!wL$34!sUE54Lloc!sT$5!sTE64Lpo!v8%6!sTE75Lpush!sU$7!w{D384Lown!sT$8!sTE95Lperm!sU$9!sUE:5Ls!xC':!sUE;4Lstk!sT$;!sTE<3Lmi!sS$<!z&D3=3HA!v2%=i3>3LRT!s3$>!vnE?3LOW!sS$?!tbE@5USP16!sU$@!sUEA3SPH!sS$A!sSEB2LO!sR$B!sREC3LOS!sS$C!sS'1!v:<D4Hro!w=%Di3E3Her!s3$Ei3F3Hgf!s3$Fi3G3MI1!s3$Gi3H2WM!s2$Hi3I2MU!s2$Ii3J2m!sJ%Jo").
Qed.

(** From gz_read's entry with [len0 > 0]: no skip pending, the set-up and the copy loop; a skip pending, gz_skip's
    loop. *)
Lemma grA_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  (hb = true -> exists bs : list byte, Z.of_nat (length bs) = len0 /\ u8arr asegs mE Bf bs) ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6 F fc GRDA mE)) cf ->
  implMA (gz_read gops gfuel g0 len0) sE grQ cf.
Proof.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc Hgf Her Hrok Hbuf HA.
  pose proof grK_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HAh).
  pose proof Hres as (Hf0 & Hf1 & Hf2 & Hc0 & Hc1 & Hc2 & Hc3 & Hc4 & Hl3 & Hl4).
  pose proof HenvE as (HenvE0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HcallE as (ST0 & _).
  pose proof Hlaws as (Lmi & _).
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
  assert (BFD : hb = true -> Bf + len0 <= usp - 272 \/ usp <= Bf).
  { intros Hb. destruct (HbE Hb) as (_ & _ & _ & HhomeE & _).
    destruct (HhomeE ltac:(lia)) as [(p & k & Hin & H1 & H2)|Hs].
    - pose proof (af_live_range RT AF Σ mE p k HartE (Hcl _ Hin)) as (_ & H3 & _). left. first [lia | ul].
    - right. lia. }
  assert (Hb1 : 0 + cr_of FGz_fetch + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc1 Hc3; lia).
  assert (Hb2 : 0 + cr_of FGz_decomp + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc4; lia).
  assert (Hb3 : (0 + lv_of FGz_fetch + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl3; lia).
  assert (Hb4 : (0 + lv_of FGz_decomp + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl4; lia).
  assert (HbS : 0 + cr_of FGz_fetch + cr_of FGz_error + cr_of FGz_error <= cr_of FGz_read) by (clear - Hc3; lia).
  assert (HbSl : (0 + lv_of FGz_fetch + lv_of FGz_error + lv_of FGz_error <= lv_of FGz_read)%nat) by (clear - Hl3; lia).
  (* the caller's buffer after the frame's stores, nothing delivered *)
  assert (HBAE : forall m1 : mem, munch [(usp - 272, usp)] mE m1 -> wmono asegs mE m1 -> grBA m1 g0 []).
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
    { intros ms <-. eapply (grA_wnoskip RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HS & HA1). clear HA1x.
    destruct HS as (xra' & t0' & t1' & t2' & x1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x2' & x4' & x6' & x8' &
                    x9' & x11' & t3' & t4' & t5' & t6' & m1 & k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 &
                    k88 & k96 & k104 & v112 & k136 & -> & FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    exact (grA_s_loop 0 0%nat Σ PMc mo0 g0 sE m1 xra' t0' t1' t2' x1' a0' a1' a2' a3' a4' a5' a6' a7' x2' x4' x6' x8' x9'
             x11' t3' t4' t5' t6' k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 k96 k104 v112 k136 F fc c1 Hb1 Hb2 Hb3 Hb4
             Hinv1 FR1 Hms Hfd HA1 (HBAE m1 MU1 WM1) (Z.le_refl _) (conj eq_refl (Z.le_refl _)) Hfc).
  - (* a skip pending: gz_skip's loop *)
    eapply skA_pending; try first [exact gret_mret | exact gbind_mbind | exact Es].
    assert (Hsk63 : 0 < g_skip g0 < 2 ^ 63) by (clear - Ok16 Es; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply (grA_wskip RT AF);
        first [exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH
              | exact HartE | exact LOW | exact INA | exact ST0 | exact CC | exact GH | exact MI | exact Hlen0
              | exact Hsk63 | lia | exact 0]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (xra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
                    k0 & k8 & k16 & k24 & k32 & k40 & k48 & k56 & k64 & k72 & k80 & k88 & v96 & v104 & v112 & v136 & -> &
                    FR1 & ST1 & _ & MU1 & WM1 & MI1).
    pose proof (grA_entry_inv m1 MU1 WM1 MI1 Hgf Her Hrok) as Hinv1.
    exact (grA_sk gfuel 0 0%nat Σ PMc mo0 g0 sE m1 k0 k8 k16 k24 k32 k40 k48 k56 k64 k72 k80 k88 v96 v104 v112 v136 xra'
             t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc c1 HbS Hb2 HbSl Hb4 Hinv1 FR1 Hms Hfd HA1 Es
             (Z.le_refl _) (conj eq_refl (Z.le_refl _)) (HBAE m1 MU1 WM1) Hfc).
Qed.

End Paths.

(** gz_read(state, buf, len) on gzio's ASan image (zlib 1.4), with the caller's buffer. *)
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
  (* 1.4: errno's cell at any env at tp (law_errno_cellA) *)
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
    assert (LO272 : lo <= usp - 272) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grA_wlen0 RT AF) with (A := 8) | eapply (grA_wlen0 RT AF) | eapply grA_wlen0 with (A := 8)
            | eapply grA_wlen0];
        first [exact ST0 | exact MI | exact LO272 | exact USPH | exact LOS | reflexivity | lia | ul]. }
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
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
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
    assert (HBsE : acc asegs m Bf len /\ rng_class RT Σ Bf len) by (inversion HBs as [|? ? HBs1 _]; apply HBs1; lia).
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

(** gz_read(state, buf, len) with nothing in out, on gzio's ASan image (zlib 1.4): no caller buffer facts. *)
Theorem gz_read0_okA :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_read0_stmtA, gz_contract_A, call_contract_A. intros g file Bf len Hlen Hh HBf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([[Hf Ha0] [Hmode [Her Hrok]]] & Ha1 & Ha2 & _).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok].
  subst file a0 a1 a2.
  destruct (Hok g eq_refl) as (Hgok & HA0 & HA63).
  rewrite Hpc in HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl1 & Hcf & Hbd).
  (* 1.4: errno's cell at any env at tp (law_errno_cellA) *)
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
    assert (LO272 : lo <= usp - 272) by ul.
    set (mo0 := cfg_model cf).
    pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
    eapply grm14_read0; try first [exact gret_mret].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      first [eapply (grA_wlen0 RT AF) with (A := 8) | eapply (grA_wlen0 RT AF) | eapply grA_wlen0 with (A := 8)
            | eapply grA_wlen0];
        first [exact ST0 | exact MI | exact LO272 | exact USPH | exact LOS | reflexivity | lia | ul]. }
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
    assert (KEEP : keeps asegs (fp_of addr (owned (Some g))) m m').
    { apply (disj_all_keeps asegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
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
            | (intros r s' m' a0' HR0; unfold grR0 in HR0;
               destruct HR0 as (E0 & Hg & He & Hrk & Hmd & Hu & Hz & Hfd' & Hp & Hbf & Hec);
               cbv beta; cbv iota in Hbf; rewrite Hbf in E0, Hu; change (zlen (@nil Z)) with 0 in E0, Hu;
               split; [exact E0|]; split; [exact Hbf|]; split; [exact (conj Hg (conj He Hrk))|];
               split; [exact Hmd|]; split; [lia|]; split; [exact Hfd'| split; [exact Hp| exact Hec]]) ].
Qed.

End Main.
