(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface IcptSpec D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA GzReadContractsA GzLibContractsA GzKeepA WalkA
  KitA GzReadKitA GzSkipKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import KitAW GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import PGzungetcA PGzgetsOkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require PGzfetchA PGzlookA PGzavailA PGzdecompA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import PGz_readAW1 PGz_readAW2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGz_readAK () := KReplay.lz_vm "#&c~I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K!ty=N02!sD=8positive!sKI3!uk<6option00I!un^2Gz6GzDefs4gzst!w&>4list00C;!t;]4GzAS:PGz_readAK4Main5Paths3grI!x-_3Lib5Frame5munchK!u=A2!u]=prod!xL/!sF81C!w:h6g_selfC56Stdlib6ZArith6BinInt1Z3add!y~>Z!yYI1!v'B1!v'25Logic2eq!x|?bool!vE?!sF$2!vEjx_have!ssi3g_x!vr@1!{Iz4grBAC4!xY&4Bool!s'$8bool_dec!vkB!wm36Specif7sum!wS%C!x573not!xN:x!xN4!sY&and!#6L`3Lib3Arr5u8arr!spc6ImageA5asegs!xsb5GzRel8gz_bytes!}0<6of_natC!wY;6length!}p=sub!zni4zlen!zQz=grK_buf_apar!y=:or00!u]<2le!z488eq_ind_r!sD86!sD%!{r+9micromega;ZifyClasses7rew_iff!te3Peano2le!{W43Nat3add!#>Fi9rt_framesK!x7a;GzContracts5gz_fn0K!trj:FRAMES_MAX!vlB5mkrel!x734Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8!wZ$Na!wI,!t6=7inj_!#:v/!#9k11!w5uR!syu6!syuU!wBB9and_morph!wkCeq_iff!}P9iff_ref!xy?9is_nonneg!zej7rt_live!#3N;>pow_po!tE+!#3v<t!#6q<pow!#4q74True!#4s=:pow!tG'!vw59SatDivModCZ_mod!sP&!txC6modulo!#Aw;:comparison!ti>7!sL%!#A1_3GzA@GzRead!z0+A9buf_homeA!xQa6Shadow3acc!#6ukng_clas!#>%b!|p/7gz_used!syoPOS_MAXI!yI5:ZM!}M,!x?$!t9$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Io<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!#Me<!#T@&2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!#Ad7!sX-=!sX0C!y`<4fin!#<i:x!uQ4!#J-,!#RP_!#EY2?grA_u8arr_agreeC!#Ye?;bv_unsign!}wa3GzA:PGzgetsOkA@ggA_len_!#J'C7div_mod!#9q<mul!sC=div!sC<=mod_pos_bou!w_4!#8|82K!#;'<1!#N&b9LiaTuning9zify_doneK!#58L2!}<D5Psatz06!sOK!}D=3nat!sEC1!u2N1!#7D?3!sD@!#5FF5!#4PH5!#4PD3!t<F6!t<I!#6XE4!t<F7!#BW75False!#VId!#`g$7outside!#Y95Anot_true_is_falseI4ELinuxProcessSemantics?!s<25State5Model00C!s\:5Riscv7Prelude5bvmap!t0K3Run6config!v$fRzCPS:mat_stable!#BSjfdfs_only!tpc2FP4frm!#kSj4ASTA!#8Cb5WalkA3pin!w{K>!x_$!sE+=machine_state!#n$k8entry_st!#;F@7Z_to_bv!#c<?3!#=6c;!#=6'W1:GRDA_FETCH!#HTqpost!x>c<!sz-A5env_A!syp8ERRNO_IV!urn5owned!#DiC1!#bP;3f!vWdR?!#Om16rd_pos!tB=sn!#MIb!#cL%5g_eof!wlc?GzLib!wo,;errno_cellA!}Jj:rt_after_fC!#33X6ms_mem!#7@jrt_credit!swj6rt_sp0!stnvsh!}5p9live_keep!#imy9grK_facts!yKkUSTACK_TOP!xek!sw%WIN!#9bjRT_!sz$!wqc6ImplMA6i!s,$!$#b^3Lib5Nodes4nod!#DVb!y\34obsF!#4kdRead8gz_fetc!{M`4Spec5Monad1M!tfb9GzEnvLaws8env_laws!sxl;law_mem_inv!s{l7law_stk!swl=!sw%ack_sep!vmmlaw_perm!twqown_write!twru!#6x`!wi5po!vjm?law!#v?$_local!t#l>!t#,refl!u#wtrans!u#wmono!u#wabove!u#qclient!|mp@!s~-!{vg!#H/-3gz!#E6b!#GF35gz_er!tsb!$7R+mod!$43i7GZ_READ!ugtrd_o!#7L_!$A?-ART!tob!#=i1TP_A!#\X+5Lists7ListDef6Forall!#o@,!sF%4List2In!s=74inc!#3F_!#]4+3stk!#F,y7grK_sp'!#gk@neg!#gk$!$&z+omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#dmM3!#fPJ4!#bQ=3Pol!#brF5!zaj7call!{Xb!#X32at_file!}Qs7rd!$%z$!|`o?!uv$c!s6&_!#SKj7rt_ceil!suj8LIVE_MAX!urc!#L&%;!#L&$!#<{$!}j~ecaK!#4\A1!uIc!#cb$=pin_!#fBh!sz+>pin_!#h8h!s{,;!y0&_vs!$44B;!$=V%_rev!#nAE3!|#q!#W&'!#D:d3Lib4Step8rw_cell!st`!#f&227grA_frM!tqc6MState2MS!#;XimkR!u_o17GRDA_RC!$62<shift!#C6_!$4@+SHB!#4mi=e_!sG$memcp!}S`6Common8PropExec7seg_rom!wwc3Mem8bytes_!$Kz=3appC!#4~95skipn!w`=to_na!#cI_!#WK0!#Jc%!#XHo!#Kd-fram!#Mfl?!t$-ke!#Mgystack!xxg7!#[De!~e,?stk_of_!#5Rf!s|$Cells:!sr$_siz!$K8B3inj!sI68ZifyInst7Inj_Z_Z!$LnDapp!#4~bW5KitAW7rng_top!#?c~buf!#4ni;af_acc!#ETd!yv&5wr_a!#xSc!#?6$:asta_unpinC!$&oM9cf!#T=$l!tUc:!#Hu$KitA?pr_!uQ$_split!$$Ei9!#F'%rt!|Hd!$+k$cps_conseq!urd!$;S+:ggA_ret_f!$I>j8!#w/&!svj:rt_pres_ex!#PnD7!|Ikchecked_src!w4n;ggA!}I$sub!$Bk8or!#Jy`!#O3-f!#6f%!xFjSEGTOP!#Pzk!w%+ds!#{ij7a!#<A$!wxsrng_sub!#zt~buf!#]h`1A6D_defs;ASTA_unp!#?<e!#Jy%6ret_pc!stj;!st%_even!#5qc!$xI$w!#Uh};grK_r!#D-d1A5D_kitA!#B/&!$Lq$_nw!{dj=!#D~+ti!#7tj7in!#>~c!su-9in_f!#Hrc!sw-@!sw+_shadow!wig8!w`%o!z]j?!#?C$transpor!#4Md!#@I0!$SV$!#@I$!$']cCells4cell00K!ssn5!#Q7:6firstn!$r16sub!#lk6<!$w%$_!#Qp@3max!#jJ+!sB$!$nl0sub!sc3!$j%,;inj_sub_max!#KL>@!$x~$_!#S-$_eq!t_<8max_spe!}P`!$zh'7gzf_re!#|3b!$nL2!#jpc!#u>%=GZ_STATE_SIZE!uhh6gz_rel!#Am;2!$o]79False!$yl$!sE67f_equ!$$rc!%#D+ow!$]Cp=gg!$^p'!#Q}`3!$^D5!$^@&!t&$!|y6:!|y&!#SHe!#aH/9GRDA_EMSG!z,iBmsg_unexpected!$EIc!#RO%;ro!v>'!#O'dImage@!sx+b!$f\%!s}h:!s},!#nwB2!%4T|ML!x<i5b_pt!$'Di5g_out!sri6x_next!v_z6grF!#g9b!#v%+2Mg!#g6<orb!#;~<eqb!s`<4negb!w_ler!xSj4Z_O!$F^_!$C&,4mre!#C$n6pr_up!$STeRead<g!yO%_loo!#78d!zF-8pr_fin14!%Hu|Q!#dc~r!#aGePGzungetcA7gunA_h!$XQjx_pos!{Pjg_f!tej6g_path!ssl!#\Yb!ss0wan!#7[i8g_direc!#8Rjg_jun!#GLi7g_again!stllev!#J1c!st&:g_strategy!swb!#GC%msg_addr!sth;GZ_OFF_STRM!swh7zs_hea!~Qks_!xEl6!wO$m!u\h9gz_field!%L}h6gz!$cxb!ti0zsta!$J:c!su%<ivs_disjoi!#3Pc!sx%5gz_fp!y6jg_h!#]A`!#7n1s!#55lski!u\j4LO!#Bu`!sq-GZIP!sqi;Z_MEM_ERROR!sxi<Z_DATA!syo;Z_BUF!sx%!%e}k_z!$eA`!ss,3s_zK!ten1!sso3!uZb!#^R-6msg!#^Sk6b_data!#N9<opp!u2oin_i!#A}j7g_star!stmrese!#4cmee!wkks_n!#V0ls_a!ssl4g_!#?:c!#Bj%out!#r4c!z+2:!%M@%_ok!#4_h6gz_src!#4aj5s!$'Rb!#@9+comp!v^g!ti&8GZ_WRITEK!vWp1!$Z7J5!sOK7!ufb7GzFrame<in!#jG$_out!%n<8!%\u/7!%]_&MorphismsDiff_impl_subrelatio!$`x7=!#c}$_f!s,$!u6_!#|X-af!xm$_rang!#F-h5fp_!#i'`!v~-5in_fp!%lj~head_mo!$]+d!#^h,=!#^h$!#Kg%!#3Kh5gzbuf!&$yj6gzstrm!#4Akg_msg!yUh7gz!$a[g!wU-9!wU&!#A4`!s{:!$pkj7set!#_Dl8set!%~pm9set_xn!$k;-!$R~3eq_de!$>ac!$_J%!$D`&etF!#l1<andb!vMnpastC3!%E]$7tactics<!#|D%_hel!#45z8grK!sJ$!vZ`Lib4Exec3ev!so`!$]J4gr!wO$!s{o2<grA_wcpy_e!#y0aGzP6GzCall;!%R|%!#Zgb3GzR8GzR!#=w'gzfp!&3l$!wgb!$5[$6sub!#Yva1A6ZA_kit<ART_of_mun!%7B`!sx,w!$<'%co!$gZ`!sx+;!sx'ni!$QbfSkipKitA:sk_rd_same!}Oz:grK_ba!#|eb!xh,=!#`U&_from!&+G;sym!%e_<eqb_n!$6[>eqb_spec!%n~;7reflect!%?Td!$Wg%!#7S%!#4#q25grA_m!syp=!#3}'mo!%yI`!#5}36GRDA_M!uxub!#6wybrk!uwp8!uw$BRK!#{d|A!u'$!|E75proj!%qWo9grm14_cpy!$B7=!#p$j4l!$Bb5!$Af,in!$Af$!$5$93ma!$:S8!$E$$_!sE:9skip!sD%!tI<le_min_l!sHDr!$F66min!$EP?!sF/!$EP47inj_mi!#Rl8!$<~%!$GZ&!sH5<!us&!u[$!%c|J<MemImageType7Segment!&CPeMem<!$<-&_appC:!|2r=grA_i!#VH$MA!#39um_tocpy!$-y~!t,}!u9$cpy_tail!|vAcomm!#>+h<munch_weak!$Z}a!#Fb+>disj_all_keeps!{^7;!#[n%imp!$M&n8!tH'!szn5!u;%!#?la7GzKeepA9gzf_!sxd!#n92src!%;dp6wr_api!sxoe!sxd!#X'1;pf_api!|W$!{si3iv!#Isc!%4M/>!%4M+refl".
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
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#$S}p%1p%2p%3p%4p'2g0000S10g000NS11g000mp,2RTO1p,2Stg0028S12g002[S13g0039S14Q!s%1g003^S15O1O1O1S16!s/%O1S17O1S18g004CQ12Q13Q!sD%S19O1pB1!tO$:Q1:g004ep,3ptrp,2DSp,2ISO3S1;Q1;g0062S1<Q10O1g006Rf8f7f6f5f4f2O6g007mg0099S1=g009YS1>Q10Q10O2S1?g00:9!s6%p,4addrg00:Y!t=3p,2g0O4O1S1@g00;fS1AQ!s1$<CS1B!uf/<aS1CQ!s%,!ur$S1D!s,%E!uw,FO2S1GO4g00=FS1HQ1?O1O3S1If5f4O3g00=fS1Jg00>@S1Kp,2hbg00>`S1LO3S1MQ1JQ!wj$?@S1Ng00@MS1O!u23f4O4!v:$AWS1PO3!vz%g00B5S1Qf7f5f3!t<$CQ!t1'CmS1RO2g00DMS1S!t6$!tN%Q1RO3S1Tg00DmS1UQ1TO1S1VO2Q1SQ1TQ1VQ1Kp-0!sq'EFS1WQ1<Q19O1S1XQ1Xg00E`S1Yg00F;S1Zg00GES1[f:p,2Bfg00HRS1\f7O1O4Q1Y!u]+I`S1]g00J@S1^Q19f0O2O1S1_g00J`S1`p,4len0g00K=S1aQ10f7O2S1bO2O3Q1ZQ1[f:Q1A!t6$Q1bO2f0O4O2O2i204restpB0120O2!tE+Q1NQ!vr67O4O1Q1PO3!sM$!z>%f6Q1H!s0$O3O2i212hbn0112100020100f0Q!vZ$LHf?f>f=f<f;f9f0f6O8g00MmS1cg00NGS1d!tv'!uK&O2S1eQ1@O2Q1dQ1G!sB$O2!wl$NcS1fQ1KQ1R!s+$Kp-!t9$WQ!w7$!uC$!us$=!up&\f:!v{0Q1_Q!v]+Q!vX%:O2S1gO2O3S1h!sf'!v[,gO2S1i!v^'!vVK:!vV+S1j!vY/9!vY,S1kO2!vV1!t,$1S1lg00OAS1m!zN,!ue?>!ue6!uA'>Q!u43S1n!u7E;!u7-oQ!tx=pf4Q1Rf1O6!wM@9!wMD9O2S1q!{#-!wJ-q!{#,!wG,!t<%n!v,@;!tED;O2S1r!tE->!tE,r!tE5f0!t80@!t8+<!t8D<O2S1s!t8-@!t8,s!t8,!t',!sC'\f=!t'2]Q!~v%1O2O1!t74=O2S1t!t7-A!t7,tO2f1O4!v^,!uC-B!t>+?!uCD?O2S1u!t2-B!t2,u!vU9!sM$C!t2<!uJ'4!uJ8@O2S1v!t>-D!t>,vO2f4!uJ%!st45!st8AO2S1w!st-E!st,wO2f5O4!v>6F!u2+C!v>DCO2S1xO2S1y!t3+F!t3,x!vA9!u217!u2%!sg,H!sg,!t3$DO2O2f8O4g00O]S1zg00PDS1{g00P^S1|!so$!#>E$1O2g00Q5p,2RTp,2ΣO2O2S1}p,5fk_ofg00RFS1~O1O2S20g00SYS21!#7,%A!te$}O1S22Q1]!s['Q!sV$1S23O2S24Q1]Q21!sh%5g00TkS26Q11!tP${!si$dg00UPS27Q20Q24g00V2S28!sK$1!sQ'0!#;N$VXS29!s\$!s%%Ag00W8S2:Q1}Q22g00W[S2;Q10Q22O2!tc0Q23Q!sA&!tj$<OBQ21!to'!sA&!t}+O<p,4HfkEO4S2=Q25Q1z!xN${!v=-X5S2>O1!ur12S2?!sP4YHS2@!sP6A!sP4Z[S2B!sP6C!sP$dQ1Pp,5cr_ofQ2>!sA%D!sA6@!sA%E!sA6B!sA%F!sA'!~k%!sz-!sl2!s5;!th'G!so+!t20!s]CH!uq%Q1|Q1|p,5lv!tN-!s3&!u<&I!s84J!s8+!su'K!sr%!sP,B!so6L!s]4MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2U!#3S%d!{R/!wG$1S2V!yi&W!sI6@!sI%X!sI&Y!sI6B!sI%Z!sI&[Q1YQ!xC%!x-%!wq%!w-%!vU&!w}&!sm%!vX,O1S2\!s;0!tM&]O2S2^Q!s-%_!sH/!}f'`O2S2a!~9+!vf0O1S2b!sc&cQ!sQ%dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mg00[nS2nQ2?Q2UQ2WQ2lQ!~h4Q27!vz0Q2V!}i'V!~+7<O<Q2nQ2AQ2TQ2YQ2k!szB@O1Q2X!sz'X!sz?CQ2SQ2[Q2j!szBBO1Q2Z!sz'Z!sz?DQ2R!s+$ig00\WS2o!s4$DQ2;p-0Q2DO2Q1J!s1%Q2DO3eO3!s_$EQ2Q!s+$hQ2o!s/$E!sZ'E!sZ,EQ2E!sZ,FQ2P!s+$g!sZ$F!s%$!sZ%F!sZ,FQ2F!sZ,GQ2O!s+$fg00]=S2pQ2GO1!sB$HQ2N!s+$eQ2pQ2H!s=&KQ2MQ2aQ2d!vF8Q2JQ2_Q!#7v6Q!#7q0Q2:Q2IQ2^!sSJ!{_0Q2\!wH'\!wH$!{e,Q2]!sA'!{#$qOB!sF5!s;/!w}%`!s['!{T$rO<!uU:LQ2c!u$T!yJ$b!t0'b!u$7!t`8rO<O6!s$3p,4HresO4S2sQ!|y$][S2t!#9801S2u!#8W$!#3l%vQ2tQ1^Q10fHO2S2wO1!sF&1]Q2wO1O2!sH$}O1S2x!sa'2O2S2yQ!t+$!#3}0z!sI'\O2S2{Q!tO-!sI'|!sI'VO2S2}!sl0!#3l%~!sI'bO2S30!sI0!#4y$3!tu'!x<$32!t70!sl%33!sI'ZO2S34Q2t!#=z$!uV,!#?y$35!u{'?g00^@!#AA136O1S37!s],36!s]%8!tC0!tf&9!tC'XO2S3:!t$'9fFO2S3;!tM/3;!v}&!#7+23<!sk'`O2S3=g00_OS3>Q!#Y`%!#YI$3?!s6$CQ!#YK$S3@O2S3Ag00`7S3BQ1PQ3?O2S3C!st&3@O2Q!s?$g00`SS3DQ3?!s<$S3EO2!#\b%3F!s/'G!s^'!sl$Hg00a0S3Ig00aLS3J!sc%f1O3pB0000i222HapB0122S3KQ3HQ3I!si'EO2S3L!t$%pB1!sI$MQ3>Q!u<&EO1S3NO2S3OQ!u#,N!u#'Q!tz&!sH$P!tz,Q!s/'R!t=&!te&N!te,!t_'S!t_1PO2S3T!t_1Ug00b0Q1@!ta$!xe$VO2S3W!wz'!#V{&PQ3V!s1'g00baQ1@!s9$S3!xe$Y!s~+!tk$Zp,5HBf63!#Be,2BfO2S3[Q3!#Mu%!vA%\O2S3]Q1YQ3[Q3\!yC,!}Z%[O2O1O2f0!sE%f7Q2;g00cAS3^g00cg!wv'O2Q3CeS3_O1Q3Qf:Q!s0%Fp,3HbEfYO1!t2$B!tZ,!s6'e!tX$Q1Yp,6clientp,1cp,2sEp,2sp!sU$!#Z2&5Q1Yg00dHp,2Clp,7cl_live!sY'!sT16!sT%ecQ1[p,2mE!sD04!sD%fl!}6,!sF3d!#Ib$h=!#b~9!#[q'g00iPO2!s$/S3`Q10Q1Hg00jcS3aO1Q1<Q3aO1g00kOS3bQ10f!#L~$kmS3c!#e&&lKS3dg00loS3e!s;'mZS3fg00n9S3gQ3gg00nYS3hg00o9S3iQ!sQ&Q3fQ!sG$Q!sB%]S3jQ10g010HS3k!ta$!zJ$lg010kS3mg011RS3n!sA$5O2S3oO4g0125S3pO7S3qg012US3rQ3gO1Q3qO8g0137!tA,hO2S3sg013Yf0f2Q2;!#^[$O2Q1JQ1Kg014Kf0f2O2Q1RO3dg0157!tZ%f1O3O4S3ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|~$6!sr$dQ1Pf0!|7'f1!}n'!|~$6f!#R1'0fbO2O1fIO2i277__arith!s}$7i283HbE!s3$8i297__sat68!s7$9i2:!s7&6!s7$:i2;2H!~R%;i2<1H!s1$<f1f0O2n20010!s#$!#]H$000i2=1a!sb$=i2>!ss&4!s7$>i2?!s7&5!s7$?!t2'@!s=&7!s7$@!tZ'A6cstr11!s6$Ai2B!s6%0!s6$Bi2C5cstr9!s5$Ci2D!s5$!u@%Di2E!s5$!sy%Ei2F!s5$!uM%Fi2G!s5$!tV%Gi2H!s5$!tv%Hi2I!s5$3!s5$Ii2J!s5$2!s5$Ji2K!s5$!te%Ki2L!s5$!td%Li2M4cstr!s4$Mi2N5Hres!sC%Ni2O5HfkE!s5%O!#4<&aQ10fE!|c%ueQ3ug015V!#Xe2J!#Xe'G!#XeCGO2S3!#Ze-J!#Wy'3vO2S3w!#Xe0f:g0160S3x!sV&I!t;+F!#\-9:!#[87FO2S3yO2O3S3z!sr'!tJ,yO2S3{f:O4S3|O2g016KS3}fJ!t?1f6Q18!#8'$!s=$g017gS3~Q17f0O2S40!#:g$40!#ZH+!tf&!v>'2!s&$2O2fFf1Q3xQ1U!#8|&@Q!sp%1O2S41!sp&1Q1G!sW$1S42Q3IQ1m!ue/Q1\fH!s}%!s=$!ti+!sr&2O2S43!sr&3!td'f0!tR%i2P1z!w0$Pf!vH'HO2S44g018Q!t$$6!s{/!te/!uW&4!wu$O2Q!#Y-$2sQ2mQ2uQ2vQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q30Q31Q32Q33Q!#C3,35Q37Q38Q39Q!#B,-IO2S45!#B,-45O!tT$<Q3=Q3AQ3GQ3KQ3MQ3OQ3RQ3SQ3UQ3WQ3Zg019m!#=I'46!w2$!yD$3VQ1PO3O1!yT'@Q1Ag01:NQ3Vg01:k!s]'O2Q3XO2!#sU&S47g01;H!sE%Q2;Q3^g01;o!#@P+VO2eO3S4!y?$3YQ3BQ3X!sr&S49g01<US4:g01=1!tk,;eS4<Q4;!#?%'!#>\/!y:4JO2S4=!wS&=!y:+!#>o'5Q3IQ3Hf;f0!#76$012=S4>Q3HQ3TpB1!s5$?f<Q3_O1S4@Q3Qf8!s[&@!s[1A!s[$L!s['BfA!s[&C!#?O+cO1Q!#<g%!s%2=Q3ag01>ES4Dg01?1S4E!#;_$?ZS4F!s1%@CS4GQ!s%1g01@bS4HO!#y>$4IO1S4JO1S4KO1S4LO2S4MQ!ss$Q!sn$Q4!v4$N!s4'H!~M$4OO3g01AAS4PO2!t^%Q4D!s_1GQ4LO!}-$Q!s?1KO2S4R!s:'N!sC1IO2!sg-!}=%3O3S4SO3O3Q!t>%HQ3aO1!s7$!#?m'1AmS4T!s_$!s+,g01BKS4U!#va&!sA&!s6+!#@F$3O2O4O4f2Q!sg4!sH&5O2f6!s^'O4!s2;O4f1!sj1!tHB4!tH&6!tH<6!tHKO4S4VQ!#BX%Q3d!#A{6Q!#B:8Q3j!t?$lQ3mQ!#As%4Q1C!#I>$4W!x4%XO4Q3pO7Q!#As'!t28g01BiS4Y!tNV!tH%C!tK$DO1S4Z!tH%[!tf15!s<%\!t^+!s{?4\g01CMS4]g01D4S4^!s<$[!t<,!uV'_O3S4`!s{&!u]GDW!uZU!tM34Q!u['aO3!u]$o!uMI!sn$3oQ!#G,%F!}N%bQ3mQ4[!u;K!t2BXg01E;g01Eb!s6$aQ4_O3!xuI!z%D4]!ub/!sr%g01FE!s]8!yfXo!v+$!y>KQ4]Q4b!vY+O6O8O8O8S4cO8O8Q3sQ3!#H}$!#DY$!#Dn$5!#I%$i2Q4__x!#8,$Qi2R4__x3!s4$Ri2S4__x4!s4$Si2T4__x!s^%Ti2U4__x6!s4$UQ!#895dQ1Pf!#w-&df4f2O2Q3Bf2Q1Af4f6!#>g%1c!#OH$f5f4O2!#Kc$!s6$2!y2$f5!sL%JQ10f7Q1`f5f8O2O3!#<O$!t/-5f6!t/%6!st$!yp%2O2g01Fi!#TI-!#TU/4d!s;2126!s+$Q!s+$R!s+$S!s+$!#;o$U!#AR'lO2!#E?+`O2O1!#Qp-!#=1%UO2Q1@fFfSfdfXp,3HA0O;!wH$!#Ik$!#LB%!s+$@i2V2z!#Lr$V!s+$:!s+$!#KI$Vi2W2H!wb%Wi2X2H!w|%X!#LV11!#LV+!s^$=!#>p5HO2S4e!#>p%e!#>p'ei2Y2H!#JR$Y!s+$!ty%<!s+$>!t[-!tg%@!u3-B!s+$C!s+$D!s+$!#N~$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Oi2Z2Hx!s2$ZQ4:O4g01GFQ1IQ41O2S4fe!#?z%Zi2[1x!s1$[O6Q3xQ3zQ3|f2Q!#I%$Q3{f:f1!#Hz'Q3wQ!#Hi/Q3w!x6,;!#Hb4!#H8$!#FOx!wN$g!#FO/g!#FOJQ46Q47Q48Q49Q!#D]NIO2S4h!ux&h!#D]94>Q4?Q!#D9,4AQ4BQ!#Cm-bO!#Cm>!#B5,!#A}'RQ4O!#AD,!sM2MQ4S!#A`=Q!#>dD!#6kV4`!#6kT!#;R$`Q4X!#9L'!#9Nd3mQ4_!#:B2!#7jF!#7b$!#7Z$!#7R$!#7J$!#7B<!#y<%f3f5O2S4if!#O0$f1Q1AQ4if!#O+&!#7k$6O2Q!#5~]k!#5~-_!#5~9T!#5~$SfUfcfW!#5~B!s+$!#5x5!#5r$!#5l[GO2S4j!|#&j!#5l+!sW$!#5f~!#5fEQ4:O4Q!#5M,!#5H&!#Gi$i2\2Hz!sQ$\i2]2Hu!sF$]i2^3Hrl!s3$^!v1?012<i2_3Hb!#l<$_!sSC!s+$0!sL+1!sL,12[000i2`3HBA!ta$`p,2hbf1O6i2a2D!s;%ai2b2Hb!sn$bf0O1Q1Vg01HT!sS%0O2Q1MQ!$C%%LQ1lQ!$@P-pf4Q1Lf!#h-$Q!$AM08!$E$-!sE$oQ1k!s/'!sN,:!sN/!$61+!$@Q7=!$F:7<!sh,Q3x!sg@>!sg8=!sg,f:f5O1f0O!#BO$2i2c2_!#cQ$c!#cQ50!{3-!v~&0O!#ap$!vr-i2d1si2e1ei2f1n!sh$12d01021112e1112!#fk$dQ!$LF%4O3e!sg$`i2g3Hh'!s3$gi2h2MU!s2$hi2i4Hinv!s4$ii2j3acc!s3$ji2k2g!sY%ki2l1g!s1$li2m2m!s=%mi2n1m!s1$ni2o2!$J^%oi2p3Σ!sJ%pi2q3lvs!s3$qi2r3cr!s3%ro").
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
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#-uzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10g000NS11g000mS12p,2RTO1g01I9S13p-0pB1000Q13p,2Stg0028S14g002[S15g0039S16Q!s%1g003^S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g004CQ14Q15Q19!sY%?O1!tG%S1@g004ep,3ptrp,2DSp,2ISO3S1AQ1>!s%qg01IoQ!uM$<aS1B!uD$!u<&CO1Q1>O2S1D!t{';!s@%Eg01J[S1Fg009YS1GQ1AQ10O2S1H!vT$Q1F!vh+!s+/g00NGS1Ig00;fS1JfVp,5cr_ofg00X5S1KO1O2!s:-RFS1LO1O2g00PDS1Mg00P^S1N!s`$lv_ofQ!s[+!s5&!sV'6RS1OfXfWfVfSfRfQO6g01KPS1PfV!xa$LaS1QfWO1g00=fS1RQ!y7$?@g00@M!wH3fTO4!sQ$AWS1SO3g01N2S1Tf8!ss$O:S1U!ye$f[g01PFS1VfZfYO2Q1Rg01QPS1Wg01RWS1XfUg01SgS1YQ1=Q1Jg017gS1ZQ1=p,2spO2S1[g01TMS1\!z&1B!yJ$S1]O1S1^O1!wY%_O1S1`O2S1aO2S1bp,2gpp,2tpfT!ut%fPQ!t<$p,4addrg00:Y!uY3p,2g0O4O1S1cO2S1dfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9g01TkS1efWOSO2f8O5Q!y#,Q!|{+Q!vF'0Q13g00a0S1fpB0!},$Wg00E`S1gg01VCS1hg00GES1i!sn$!u#+Clg01WVS1j!s>3!uV&p,3envp,7cl_livep,9cl_frames!tL%1O9S1kp,5!s;$Q1Hf[Q!vW0WfV!ut7p,1cf^f]p,2log01XiS1lg00=FS1mQ1GQ10!{s&nO1S1oQ1Hg01Z?S1p!w657dblocksp,7i!s0%g01[PS1qQ1Ag01\2S1r!|m%f0O3O2O6S1si202r0pB0120!w%,@!~2$gg01\OS1tQ!vR3!tC+!v?'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tx5p,6rd_eoff`Q1cf3f2f1f0OEQ1gQ!|Z&1]fS1u!u6&3O3Q1SO3!sC+^C!tj3Q!uc+4O3S1vO4g00<CS1w!#4E$3!#3N&1_OS1xf1O1O2S1yO2i213a0'!v2$1i222m!s2%2i232s!s2%3!vP%f4f3f0ORg01`kS1z!x}&Q!}5$Q1bO2S1{!xL$f]g01b=S1|f0O1O6O2i243m!su&4f1O5!~;$062S1}!xj'!ta$~O1S20g00Q5S21!z0'2S22Q!s5&p,2ΣO2S2!v6$Ig00J`S24g01c;S25!sJ16Q1Jfd!#5p&!#5J%O2Q!sN&f2!s4$!vw'dLS27!s?%3O2Q!s2&!ss+8!wJ&}Q1?O1S29g01eZS2:!sY%4O2S2;Q!s5&!s\+<O3Q1Mg00J@S2=Q1ng00^@S2>!s\%5O2S2?O2S2@Q1NQ!sH$Q!sC&!sj+AO2S2BQ1Nff!#7f1O2O2g01fhS2!y++!zf$Q2A!sm'f6O2Q!|TIQ!|O$!#4~$2O6S2D!s_P!zF,9!}'%O6fCf:f9f8!zB'!s+Gi253Σ2pB1125i263cf!s3%6i273st!s3%7i281r!s1$8g01h?!|O$IQ1wQ!#?O3!s%XB!s%:!sA>!s%57!#9a$O1S2EO1S2F!s6'!s$oS2G!}/$O2S2H!u}%!s6$Q24Q1[!v0$_O1S2IO2S2JO2S2K!vK'J!sG':O1S2L!yd$i`S2MO2S2N!#4B,0baS2OQ1[Q2LO2S2PQ1SO3S2Q!sp&24Q!wN$k2S2RO2!t^+S!t8+!#8H&lCS2TO2S2UQ!t[%Vg00`7S2W!t]$c!x002E!u]+2g00`SS2X!sG'!#BP$2Y!s6$!w8+CO1S2ZO1S2[!sF%\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2Q1gQ2HQ2cg01mSS2dQ1ig01naS2ep,5nstepg01onS2f!#90%Hg021@S2gg022OS2h!s>$O1!#915gopsp,5gfuelfZO7f\f;f<O:f0!tC%!tL$KQ2bQ!tG$Q!tB,Q!t=,Q2gQ!t3L^O7f`f?f@!t3%!t&$1gQ2NQ2a!t3lbO7fdfCfD!t3%!t&$1gQ2QQ2`!t3lfO7fhfGfH!t3%!t&$1gQ2SQ2_!t3ljO7flfKfL!t3%!t&$1gQ2VQ2^!t3lnO7fpfOfP!t3%VQ2^p,5Hlawsg023X!#?b3!#Bv3!#BT$p,6clientO8Q1gg024j!sa83envO5S2i!sL%6?!sL@j!sL%7P!tR@O5S2k!sP%8g!ss:4S2l!sI%:9!uJKO7S2m!s[%;P!s[CO6S2n!sS%<b!uK@o!sL%>3!sL<!tO+6S2p!sT%?L!sQ&!sK$!sE&3S2q!sE%@d!sE9r!sE%B=!sE9s!sE%CU!sE9t!sE%Dn!vMB!xi'6S2ug02FF!uPD!sZ,7S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33!{plsO7fufTfU!{p%iQ33!|}$jQ32!t3lwO7fyfXfY!t3%!t&$1gQ2kQ31!t3l{O7f}f\f]!t3%!t&$1gQ2lQ30!t3kp+01@O7p+01Bf`fa!t9%!t0$1gQ2mQ2~!t9oD!t9%Ffdfe!t9%!t0$1gQ2nQ2}!t9oH!t9%Jfhfi!t9%!t0$1gQ2oQ2|!t9oL!t9%Nflfm!t9%!t0$1gQ2pQ2{!t9oP!t9%Rfpfq!t9%!t0$1gQ2qQ2z!t9oT!t9%Vftfu!t9%!t0$1gQ2rQ2y!t9oX!t9%Zfxfy!t9%!t0$1gQ2sQ2x!t9o\!t9%^f|f}!t9%!t0$1gQ2tQ2w!t9o`!t9%bp+01Ap+01B!t?%!t6$1gQ2uQ2v!t?od!t?%fp+01Ep+01F!t?%uQ2v!s:$Q1Op+01np+01mp+01!s]$ip+01hp+01gO6Q1gQ!#Zb\!t#%,1cp+01j!t'$!#P-P+01hO2S34O6S35!#[E$tp!#Ii$@Q1g!#9o+1cp,2s!u]$jp,2m!s0$ip,2spg00>@S36Q1}Q1nO1p,2hbg0099S37!#S-$:9S38!#[_$p,2Bf!#Jc$Bfp,4len0O2O4Q1lO3Q1li292hbn0112900020000S39O7!#<D$G`S3:!#Zy~!#Zy$!vn-cQ34OB!tL%HoS3;!tD3Q34O4Q!#Mw+2JES3<!tj4!w2$4g02KRS3=O3!sx%L`S3>!uC:!#\M%Q34!t^$!uy$Q1RQ36!w%'CmS3?O3S3@!#>Y'!x}'k!wb$!w+05!#lJ&gg02N6S3A!y\-+01i!tc$Q1RQ20!#ZD'+01mO2Q!#ZD$!uZ&!#YH'!sC'8!s`,9!#Y/'!sC'<!sC&!#Pi$6p+01o!#ZY+!sM&!#Nv$1M!#Y/1!sC%S3BO2Q1NQ2Bp+01n!#[A$!#Xv43BQ2DQ35O6!#YG$!s$5!~^oi!~^%kp+01Jp+01K!~^$!~,ao!x-'!t1$k!~,TjO2O6!~#Jm!~#+l!yC$Q!|u&Q!|p~!|p/!#5j$Q1c!u5,kO2S3C!|}$Q!|x7C!|x-Q!|s9kO4Q!|n&Q!|iEC!yy%!um%!|T5n!|T?Q!|O,20!uB$!|O920!|O>!sC%!|O:!sC%!|O522!|O020!|O>20O2S3D!|O-21!|O<DQ!#a`L3CO6!|x>!z3:n!z3+m!z3~!z3=!#<|$!z30lO2S3E!z3=E!z3El!z3P!v#%!z3<o!z3K1!z{%!z391!z3?1!z3?1!z3:3!z311!z3?1O2S3F!z3/2!z3<F!z3OE!z3=!#8'nm!#8'$op+01Np+01OO:f0!{8720!{8+o!{8~!{8<!xt$20!{80oO2S3G!{8=G!{8Eo!{8PG!xb%!{8:22!{8K4!#4_$!{894!{8?4!{8?4!{8:6!{814!{8?4O2S3H!{8/5!{8<H!{8OG!{8>!y\~!y\22!x0$!y\/!#9/$I!y\=I!y\D20!y\PI!tW$!y\<3!y\K5!uB$!y\:5!y\?5!y\?5!y\:7!y\15!y\?5O2S3J!y\/6!y\<J!y\OI!y\;!#5lm21O7!wO%+01Rp+01SO:f0!za~!za0!~{$3!za02O2!z^<!sK+3O2S3K!zkE3!zkPK!x=%!zk;6!zkK8!uQ$!zk:8!zk?8!zk?8!zk::!zk18!zk?8O2S3L!zk/9!zk<L!zkOK!zk<!x9B4O2S3M!x9E4!x9PM!ww$!x9<7!x9K9!y%%!x999!x9?9!x9?9!x9:;!x919!x9?9O2S3N!x9/:!x9<N!x9OM!x99!#3|n5!#3|$!#dN$p+01W!#3|$!y>>6!#\A$!y;A7!y;O!t%+7O2S3O!vr%!yH;:!yHK<p!|u$!yH9<!yH?<!yH?<!yH:>!yH1<!yH?<O2S3P!yH/=!yH<P!yHOO!yH:!wtB8!wtX8O2S3Q!wZ$!wt<;!wtK=!xd%!wt9=!wt?=!wt?=!wt:?!wt1=!wt?=O2S3R!wt/>!wt<R!wtOQ!wt7!~<o9!~<%;p+01Zp+01[!#_,$!xy>:!xyX;O2S3!sf$=!xy<>!xyK@p!|1$!xy9@!xy?@!xy?@!xy:B!xy1@!xy?@O2S3T!xy/A!xy<T!xyOS!xy8!wJP<O2S3U!w0$!wJ<?!wJK!sx$=!wJ:A!wJ?A!wJ?A!wJ:C!wJ1A!wJ?AO2S3V!wJ/B!wJ<V!wJOU!wJ5!}Co=!}C%?p+01^p+01_!#<Y$!xOL>O2p!zB$!xL;B!xLKD!sn%!xL9D!xL?D!xL?D!xL:F!xL1D!xL?DO2S3W!xL/E!xL<WQ!$GbQ!wF$!$GZ$!|x6!vo5C!voKEp!zW$!vo9E!vo?E!vo?E!vo:G!vo1E!vo?EO2S3X!vo/F!vo<X!voW@!vo5!|EoA!|E%Cp!$#g&c!|E%!wt5E!wtKHp!z#$!wt9H!wt?H!wt?H!wt:J!wt1H!wt?HO2S3Y!wt/I!wt<Y!wtWC!wt6!v<1I!vj$!v<:I!v<?I!v<?I!v<:K!v<1I!v<?IO2S3Z!v</J!v<<Z!v<WD!v<3!{0oE!{0%Gp!$-X&g!{0%!wA,K!sF$!wA:L!wA?L!wA?L!wA:N!wA1L!wA?LO2S3[!wA/M!wA<[!wAWG!wA4!u{7M!u{?M!u{?M!u{:O!u{1M!u{?MO2S3\!u{/N!u{<\!u{WH!u{1!z<oI!z<%Kp!$0N&k!#J&&!w$1O!w$?P!w$?P!w$:R!w$1P!w$?PO2S3]!w$/Q!w$<]!w$WK!w$2!u\7Q!u\?Q!u\:S!u\1Q!u\?QO2S3^!u\/R!u\<^!u\WL!u\/!y\oM!y\%!$<'+o!#P`,!va-S!va?T!va:V!va1T!va?TO2S3_!va/U!va<_!vaWO!va0!u=7U!u=:W!u=1U!u=?UO2S3`!u=/V!u=<`!u=WP!u=,!xvoQ!xv%Sp!#u5&3!#3T'!vB0W!vB:Z!vB1X!vB?XO2S3a!vB/Y!vB<a!vBWS!vB-!tv2[!tv1Y!tv?YO2S3b!tv/Z!tv<b!tvWT!tv'!x8oU!x8%Wp+0!ui%7!x8%!u{-]!u{1[!u{?\O2S3c!u{/]!u{<c!u{WW!u{+!tP:]O2S3d!tP/^!tP<d!tPWX!tP%!wKoY!wK%[p+02:p+02;!wK%!uU6_!wD%!uR'`!uR;!sY-`O2!u^W[!$sd%a!$An`2a!#N_&^!we$!tVT\!$An:!tJ%!t&%_!t/$!t&T]O2O6S3e!t,1!$ID&1>!s;$!%,t$g02OAO2O3S3f!$Hv$PSS3gQ1G!tA%!%&8$3hQ3hg02Q4S3iQ1nQ!$Ms+!wa%1r!sU+f0O3O1Q1u!s814S3j!x,/cO2O3i2:2pnpB012:Q3eO3!tQ%QKS3kQ1n!wI/1cO1!sf/bO2S3!$A6%3kQ1~!wl1!sU%1!sU/O3!z9,3l!z,&=!t56O2S3mQ2=Q3hQ3eO!#Pc,!#4Sp^!|-%`p!#_#%2@!$8A$!xp/a!sH$!xpT_!yt5!#_F$f!s+$g!uQ$hQ!x;&!w_0fO2S3nO!%'B$:!tHT`!z:%o!w`,!x5@eO2S3p!x5Le!x52p!x5%!wu,o!wu2!ujIgO2!ug\a!ug%q!ug?3n!uXLf!uX2n!uX3q!zM{b!zM%dp!#]/%2!$wB$!v]FjO2S3r!v`\d!v`%s!yIJiO2S3t!voLi!vo2t!vo3s!yG4!ub?k!yA^e!u_%u!yA@r!uPLj!uP2r!uP3u!y?yf!y?%hp!#[>%2!$|N$!vU@mO2S3v!vX\gO2O6!vU@v!vULm!vU2v!vU2!tjSh!tj$!yX1!{&CnO2S3w!u%Ln!u%2w!u%bi!u%/!y1oj!y1%!s2$Kp+02!%%L$!v-C30!uW%!v'G31!v'1!sl-!$P/%!v7^l!v70!t^I2!t^<2!t^dm!t^,!wmon!wm$30p!#XD%2P!wm+!ucB4!uc<5!ucc!xs$!uc&p+01hp!#A:$33!vj$!suT1!#A:3fAO8g02QdS3xQ1i!s}$!%:M$1{O4g00OAS3yQ10Q1{Q10Q!sL+4!se%0O4i2;1zpB012;f0Q1ag02RnS3zO6!sT,3!sz&aO4p,4HresQ1gQ1Mp,5fk!%Ax&!s3,L!#EH${!sK1g00YHS3|!sP6}!sP4Z[S3~!sP540!sP$IQ1S!%E`1S41!sA53|!sA%2!sA6~!sA%!#XA&1JQ1J!sz0!sl2!s5;!th'4!so+!t20!s]C5!uq%Q1NQ1N!%Eh/!s3+!u<'6!s847!%Vr1S48!sr%!sP,~!so69!s]4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CQ1gQ3{Q4B!}xn3!$@1$37p+02Vp+02!$@1%!t6$1gQ3}Q4A!t?o!$64$3;p+02Zp+02!$64$!t6%1gQ40Q4@!t?o!$,0$3?p!#Sj&!$,0$!t6%1gQ41Q4?!t?o!#}&$3Cp+02bp+02!#}&$!t6%1gQ42Q4>!t?o!#v9$!$]a$fp+02!#v9$!t6%1gQ43Q4=!t?o!#p<$!$PW$jp+02!#p<$!t6%1gQ44Q4<!t?o!#jw$!$F;$np+02!#jw$!t6%1gQ45Q4;!t?o!#f@$3Sp+032p+03!#f@$!t6%1gQ48Q4:!t?o!#bG$3Wp+036p+03!#bG$!t6$p,4Hstk!#61+2IQ2TO2p,8stac!#7P/D!sL/!sG0!%d\%!sY5E!sY;!#6:&!sY3!sS9~!sS9O2S4FO2S4G!#A?$4DQ4G!vXoZ!vX%\p!#3\%3!%K[$!t6%1gQ4EQ4F!t?o!#Ye$3`p!#3\%3!%Kg$!t6$g00NcS4HQ10Q2!#]r$IQ24f0Q!%Pa,!#>5$p+02e!#rt,3fO2S4Ip+01CO6!#h1%4I!s_/Q!t#%1a!s+$g!#>h+d!#?>'!x:&24!t$/hO2!sm0!sJ&Uf0!s3+1Jf0!%Rv$4JQ2MO!%\B%Q2O!s>&!%S3$4K!#FS&!u;%g0160S4L!tY,c!#@C+!tZ8g!tZ1S4M!t]+Q1aO2S4N!zN,1a!tb&O!tb$S4P!te+!sB,Q!ti&RO2S4SO2S4TO2f_Q4LQ4MQ4Tf0!s1$NQ4Sg00O]S4UQ4:!t0%g00I`S4V!#=P/O1S4WQ!s;/|!s;%XO2S4Y!s@/!{J$1S4ZO2S4[g00TkS4\Q11!wh$MQ4V!%`p$UPS4]Q49Q4Yg00V2S4^!sK$1!sQ'0!%WI$VXS4_Q4V!s%&!to$W8S4`!to0Q4Wg00W[S4!xx$4W!%om,3|O1Q4XQ!sA&!u%$bOB!u$0Q4Z!sF'!u/$cO<S4df:O4S4eQ4[Q4UQ48!#B~'!ug0K!ug%f!t%&g!s-&h!sq&iQ!uu4Q4]Q47Q4hQ!uk7Q!uf1Q4`Q46Q4g!sSJ!tg0Q4f!uN'!|[$j!v45!v%/!s;8!v>+!v3$kf<O4S4lQ4i!v3$!~-$!v,$fk!yE/m!s;/!y''nO2S4o!v/8!sg0Q4m!u,'m!x8$!sm,Q4n!sA'!st$pO<S4qfUO4S4rQ4oQ4UQ3}!tc3!zm&s!s[&t!tQB!u}$s!t6's!tQ7!tF$ufZO4S4vQ4t!tF${!tF2!y2'w!tF&x!tFA!wx%w!tF'wO2S4y!tI:zf_O4S4{Q4xQ4U!#PF7l!#9b$|!#PI_!#[f$2S4}O2S4~!#;2$4VQ4|O1S50!{s%Q3mO1S51!s?$}O1S52O2S53O2S54!{f:|Q50!u`&50O2Q4~Q53!{wK3mQ51!sd'1O2S55Q4}Q52!s:'2O2OBO<ffO4S56Q54!vC;m!vC$57!#uy'3nO2S58!u_+57O1S59!u_&2BO1S5:Q4V!sQ%!tJ$;O2S5<!u^957Q59!td'9O2Q58Q5;!u^K2BQ5:!sd':O2S5=!tF$!tN,!yC'!t^,!un$}O4S5>Q5<!un&1Np+03o!#4d02S5?!#NA1!#59%!su%oO1!#3>$5@!#4{$5A!u[:?Q5@!#4NJ+03o!t//!u6-oO!&$N/!#4o&j!#4<9p+03HO4S5BQ5A!u_+!xR$~Q2!z<$C!#Th25Dg00SYS5E!uc-Q5CO1S5F!}]%5G!s9$E!sV%H!ui:DQ5G!x5K5CQ5F!x5'FO2S5I!~57BQ5E!tI'!v6+!tW+JO<p,4HfkEO4S5KQ5HQ4UQ!#Rd$4x!s+$t!s+$o!s+$1!s+$!#E8$3!s+$4!s+$5!s+$iQ4[O2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5Tg00[nS5U!#Rg%4xQ5SQ4zQ5U!#Q`%4tQ5RQ4uQ5U!#PY%4oQ5QQ4q!s8$1Q4?Q41Q5Pg00\WS5V!s:$1Q4ap-0Q4!z:$R!s1%Q41O3eO3!s_$2Q4>Q42Q5OQ5V!s5$2!sZ'2!sZ,2Q42!sZ,3Q4=Q43Q5N!sZ$3!s%$!sZ%3!sZ,3Q43!sZ,4Q4<Q44Q5Mg00]=S5WQ44O1!sB$5Q4;Q45Q5LQ5WQ45!s=&8Q4:!vi%Q4kQ4dO6!s$3!#]<%O4S5XQ!vc$][S5Y!#72Y!#dr%S5ZO1S5[!z}$S!y9$Z!y9%\Q5Yp+043O1!sC+!s6&O2S5]Q!tI%!#5X/4!|6$^O2S5_O1S5`!s}-_!s^%aQ5Y!#Cg25b!sN'!~w$c!sI%!#>,/5d!sI'!|d$eQ5Y!|w&f!s?&!{r%g!t,0!#;y$5h!sb'fO2S5i!t,0!sI&j!sI'wO2S5k!sl/!#?l%5l!sI'WO2S5m!sI0!#>R$5n!sI'XO2S5o!t7/!sl'p!sI'mO2S5q!u>$E!w%-!}Y+r!w#$BO1S5s!uY':O2S5t!s}0!tH&u!sg'sO2S5vQ5Y!#<6%w!sb'!s{$xg00b0S5y!%wO'5z!sG&1[!#4s%S!#KX%!s1%!}w${!%|m-S5|g00_OS5}Q!%v[$2FO1S5~O2S60Q2W!s^$YO2S6!uM'5~O2!s?'XQ2Y!s7$S62O2!sy&6!%~=%S64!tG'!sg$5Q1fg00aLS66!s^%f1O3!&4D$i2<2HapB012<S67Q!sS$!sd&!t%,pB1!sF$8Q!t}%2\O2S69Q!tj+2\!tj,]!t_,:!s/';!t#&!tO%2\!tO,!tI'<!tI0!sk,!tI'=Q!vH,EO1S6>O2S6?!tQ,6>!v=2!sH%@!t\,A!s/'B!t\06>!t\5C!v#1@!t\3DQ5y!%|4&9O1S6EO2S6F!xt'c!xi+6E!xt,OQ1c!s7$!st-!t^$Gp,5HBf6!#hA'Sp,2BfO2S6HQ2W!s3$!wT$S6IO2S6JQ1gQ6HQ6I!sT$!%~3$!&&rE<O!&$f66KO1S6!zl$aO2f0!t$%f7Q4ag00cAS6Mg00cgS6N!yj'O2Q61eS6OO1S6PQ6Af:Q!s3%QQ6:f=!s3&RQ63!#<t&mg00jcS6SO1Q1}Q6SO1g01AmS6T!#Pf$kOS6UQ10f!u^$Vf1g01BKS6WQ10O1O4S6Xg00kmS6Y!s8$g00lKS6Zg00loS6[!s;'mZS6\g00n9S6]Q6]g00nYS6^g00o9S6_Q!sQ&Q6\Q!sG$Q!sB%]S6`!&3i$D4S6a!s1%1RS6b!u6$7O2S6cg010HS6dQ10Q6LO2O3S6eg010kS6fg01EbS6g!sC$!s\%!&%w%2S6hQ!s\%2!x0$iO3S6jO4g0125S6kO7g012US6lQ6]O1Q!tu9Q!tp$Q6eQ6fQ!tq$Q!s~+1`O2S6mO3S6nO4Q6kO7O8g0137!sp,^O2S6og013Yf0f2Q4aQ36Q3?!#YA$36g014Kf!wH$Q3?O3dg0157!t+$Sf1O3O4S6pi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!|h$@i2A4__x!#Z9$A!y2'!#Zz%!zB$24f1Q!$a<&!s?$1!s?%1Jf2!u\$!}B0@!s+$Af0Q1[!{m$p+03LO3i2B7__arith!tV$Bi2C7__sat70!s7$Ci2D!s7%68!s7$Di2E!s7&6!s7$Ei2F2H!~q%Fi2G1H!s1$Gf1f0O2n200100001012!s/$00i2H1a!sb$Hi2I!ss&4!s7$Ii2J!s7&5!s7$J!t2'K!s=&7!s7$K!tZ'L!s=&9!s7$L!u&'M!u;&1!s7$Mi2N6cstr13!s6$Ni2O!s6%2!s6$Oi2P!s6%!sV%Pi2Q!s6%!u{%Qi2R5cstr!t4%Ri2S!s5$!v0%Si2T!s5$!ti%Ti2U!s5$!v=%Ui2V!s5$!uF%Vi2W!s5$!uf%Wi2X!s5$!tg%Xi2Y!s5$!tf%Yi2Z!s5$!te%Zi2[!s5$!td%[i2\4cstr!s4$\i2]5Hres!sC%]i2^5HfkE!s5%^i2_3Hb!s3%_i2`3LV!s3%`i2a4Hbd!s4%ai2b3Hf!t\%b!s+/i2c3Hl!sL%c!s+%Q4NeQ4LQ4PQ4RQ!#\^%!#YW$!#Wx$!#V^${Q4xQ!#R&$!#O@$!#Le$!#J$$5XQ5TQ5[Q!#D2/5]Q5`Q5aQ5bQ5cQ5dQ5eQ5fQ5gQ5hQ5iQ5jQ5kQ5lQ5mQ5nQ5oQ5pQ!#@p,5rQ5sQ5tQ5uQ5vQ5wQ5xQ5zQ5|Q60Q64Q67Q68Q69Q6;Q6<Q6=Q6?Q6BQ6CQ6DQ6FQ!#9d,!#9?14O!&=-l!s%:6K!#9y6!s$OS6q!#:C+Q6PQ6AQ6QQ6:Q!#9e+mQ!#9]-Q!#9M$1O2Q!#91%Q6Z!#6]8!#6t?!#6n$c!#7n&LO2S6rO3Q6f!s9&6qO2S6s!#6|%Q!#7rHa!t&1mO3S6tQ!t#+!st'O8Q6oQ6!#6b$=!s+$>!s+$?!#6W$!#6F%4J!tT$!#68$!#6;$!#8g$u!#Ef$6q!#6<0!#66$+03XO!}P%B!s+$C!s+$D!s+$E!#5W$!#5RB!sR$H!s+$I!s+$!#57%!s+$K!sv-L!t0-M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#7K$b!s+4!~^+Peg019mS6v!#l3'6wg00Dm!#lL&L!#lA$6xO1S6y!s<&1a!&X?$:NS6zQ2Lg01:kS6{!sk,|O2Q4Q!$AO$!#D'$}g01;HS6~!sK+7!#Iv'!s4$!$-=+!s`$Q2WQ4Q!sB$!#FY'72g02TMS73!sk,4Q2W!tu&2S75Q1g!s7&!sk$1IQ!#nT$!sk-6g02U4S77!sk,8Q6x!uR&6|!uh$!sS'9g02UZS7:!sS,;!sS,4QQ1a!sS,<!sd$!s=%0Q6v!#MO'7=Q!v[,[Q1JQ!vV$Q6{!sI,>O2Q2P!vQ-7?Q6~!sF,@Q!vA%5{!uW$P!v92AQ73!sS,BQ!v%/2P!v%%!&GO$!s[-CQ77!s[,D!uO,7>!u|0EQ7:!sN,F!sN,2PQ1[!sN,G!s_$!s=%0f5Q4aQ6MQ!#Gw%!$vv$71eS7HO1S7I!x_+f0!x^$!#u6%O2S7Jf=Q!sL%!&J<'Sf8!sL%8!sL+LQ!#^:'!s%%37Q6Sg02V@S7Mg01?1S7N!%{X$VlS7O!s1%WU!sU$\!#F3&7Pg01?ZS7Q!#G4$@CS7RQ!s%-g01@bS7SO1O1S7TO1S7UO1S7VO1S7WO2S7XO3Q!t8$Q!sk$Q7UO2S7Y!s:1TO2S7ZQ!tU$Q7P!s='RQ!t$$2S7[O3!s$%Q7M!sa1RQ7W!sJ%\!s?'!sl+Y!tJ,ZQ!sj'g01>ES7]!s@'[!sp'!|5$^O3S7_g01AAS7`!#y=$!#9F&O3!#9H+TQ10!s+'U!&Zr$2S7af2Q!#Kv'f1!sG05O2S7bf3!sG,O4!#:-C!s=8g01FE!#:^Urg01E;S7!#:`&!~w%d!#9W&6S7e!#:RI!#LJ$B!y=+fQ7c!#:b$g02X6S7!#Lq$r!sP'CO2O3Q6hO3!#:l,!t8'!uZ;BiS7h!u]U7dQ6fQ6c!#<t'!u@@cg01CMS7iQ6r!tj'7!tjB!s=;!v]La!tv$fQ6mO3!vX+Q!vS38O2S7jO3Q6c!vVM!tHBhQ7cQ!xa+!t}Jc!s[0O8!s$%!#?u@!#OF$i2d4__x!$R$$di2e4__x4!s4$ei2f4__x5!s4$fS7kQ!#4a16xg01Fi!#6@&l!#6W$f3!#8s'f5O2f2!#8f+!#5f+1!#5f$1!#6Y'!sc&Q1Jf5Q1`O2!sk,6O2f3!sk/!t4$4!#=t$7mQ7m!#Af'!s+5!#Q6'!s+$d!s+$e!s+$fS7nf0f4f;Q1[f3f:f9f1f@p+03;O!#N+$!#BI$Fi2g2H!#MZ$g!s+$0i2h2q!#B/$hi2i2H!#NM$ii2j2H!#NJ$ji2k2H!#NG$k!sb%i2l2H!#N;$l!s+$8i2m1q!s1$mi2n2H!#Lk$ni2o2H!#Ct$oi2p2H!#NC$!x:%F!s+$GO4!s$%Q1{Q3zO6g02XYS7o!$/J+p+03c!$JQ$loO5S7peQ7pQ4Lg02Yh!%hB~!#kJ1cO2S7qQ!$Ln$ep+03dQ1dOC!x}$!xd$!%Q_73c!%Q_%S7rQ1!%c`77qO4S7s!%H0D7q!tJ$O7S7tO2S7uO2Q4L!%kA~!%kA,!uj+cQ7qOB!$nu$Q1!u{$3p+01aQ4a!s9%O2O4Q4LQ7rQ7up+01Y!s4$sQ7tp+01]p+01U!xg%g02[;S7v!u8~!u8&!vd'!yg&!x52Dp,7FETCHAE!u]'p+03?O3g02\S!tj1!&W\9!$tM>!$;r&1Hp,5pc!#o4&!$?=2!#oQ/!$O32!#{c,!#sGRdO2O6!$=4RdO7Q1lQ1oQ1HQ1spB0128S7w!ux&2S!&v/'!s%;gQ!xH~!xH740Q1cf:f9f7ODQ1xf9O1O2!#k:'!s+Di2q2a!#_q$q!s8'r1m!s7$ri2s!u|&s!sZ&!v#4o!t#;!&yY3Q!&yT~!&yT2p+03h!&yW1y!$?_%!#d`$!s2%!#<0$8OHQ3yQ10!zi0Q10!xZ@!s%eDQ1EQ1@!vt/0!'%%-!'2y-F!$~j]f2f5f4f6!|TS4NO2O6fVfTf3O@!{D~!{D<OQ1cf5f7fO!{D%7O1O2Q3gQ1n!s%$!'%o%p-0f!#U2%f0O2S7xQ1gg00ecS7yQ1if<f2f1O4g00flS7!&}T%8!s;%!#QS&i2t1xi2u1Bi2v1nn200112t00012012u12vi2w3pat!yK$wQ1oO3S7{Q1If6Q24!&~J$fY!$L81!&zH%S7|!$EV,!sP$ZO2Q2!$GE'7}Q1Tf<O1Q1Qf7O1Q1Pf8O1!%KL&f:f>O3S7~Q!#>k%f;f?f_f<O5S8!#lY$!s{$`O2g02^0S8!$d_$f<!tL$82!$2Q0!sC&=O2!$=I-!tz$Q5EO2S83Q1I!#77/!%3p&f>!sx%!#{R$!$8:$!$&H-f?O2O2!$5g%g02_?S85O2S86!'1;'@f?!v'$WQ1Xfefdfcfbfaf`f_f^f]f\f[fZfY!'6F%U!'3T+!'2y9ffDOSO2f>O5!$Nkm4]O7fC!'3T,g00EFS87!}Y/!s0,g!'3i/Q!'3d,!sB$!#C@4ClQ!'2i0kfjfifh!v,$!uu7IfHfJfG!#:A%7w!#6a~!#6aG4f!#6aL!'/g&Q!'/b1fjO2fGfJQ!'/V&S88!sl&!'/R%!%P{1!~?$89!s5+EO2O3S8:Q!$P@+5!s@+!$hA1!sA+!sj$;O2S8<!#FM+!$Px%!sC%=!s5+!t/&>!tX'!%A}'!sO%?!s5+!sO&@!sO$!$Aw1!sR%AO2S8B!%1k'!sC+!}#$CO2S8D!$?^1O2S8E!%9<38CQ8A!#7tSa!$nK$!s\N!'-Q+3!'8V%8F!$y^-O2i2x3Σ!'4J$xO2i2y3cf!s5%y!xm0?O:!#OV=!s+bi2z2cfpB112zi2{3PMc!s3${i2|2Σ!s2$|i2}2lo!s2$}!s+$si2~1!sO%~!s+$ri302f!s8$30i311F!s1$1i322t6!s2$2i332t5!s2$3i342t4!s2$4i352t3!s2$5i363s11!s3$6i373s10!s3$7i382s9!s2$8i392s8!s2$9i3:2s7!s2$:i3;2s!t<%;i3<2s!t<%<i3=2s!t<%=i3>2s!t<%>i3?2s2!s2$?i3@2a!sn%@i3A2a!sn%Ai3B2a!sn%Bi3C2a!sn%Ci3D2a!sn%Di3E2a!sn%Ei3F2a!u7%!uz$2qi3G2s!s8%Gi3H2s!uH%Hi3I2!'3Z$3Ii3J2t!sJ%Ji3K2t!sJ%Ki3L2tp!s2$Li3M2g!s2%Mi3N2s!s2%Ni3O2ra!s2$O!yI$;f0Q1ep,4HpcfO6!#B9Q!s%S!#Bi~!#BigM!#Bi~!#BiFN!#Bi77{Q7|Q!#@J:7~Q80Q82Q83Q84Q!#>@{Q1e!#>Ax\!#>A1Q!#><~!#><~!#><ve!#><U!#=s4!#=P$!#<v$!#<S$!#<0$!#;=k`O2O6Q!#:W2!#:P&!#:I~!#:I6pB112z!s+${!s+$|p!#:0,p!#:',pB113!sV$3!#6R$!#6d$!#7T$!#7f$!#7x$!#82$!#8D$!#9F%!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!#8P%!s2$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Og02`O!$pNk!%=M$3h!}I~!}I,p+03j!'TM/!tQ$!#_-']p!$sB&[p+03Zp+03Yp+03Xp!$w5&Vp+03Up+03T!%2h&mp+03l!$DH%!~&~!~&P3o!#I@`{!$=y'l!#I?'!#I<8!#I0+!tE$!%;z&!#I0/!s@&!#I328;O!%fn&10Q!#Hp+!so1RQ29Q!#Hd+!sC1MQ!#HM5!sI&S8G!$_91O2O!%Z`48G!#43U3j!#43Qp!%&s%3Hf0p+0!%XV&!zF-dp+03!yh$bp+03ap+03`Q1!s=$_p+03^p!zbU!%$F&Rp+03Qp+03Pp!%%s%3Np+03Mp+03Lp!%'H%3Jp+03Ip+03g!{F'h!xy+kQ1!t&$jp+03iO2p+03Hp+01lQ4L!#@N~!#@N63f!#iX%h!t|$Q1dODQ1x!s3$O1f2g02ab!u:,!sJ%!xSRf!%=D+lofvO7O4g02cA!#]D77xQ1gQ7y!${B%k!#\{$Q!#]3%p+03o!#]60!#]#6!yC$w!$}t2!'Qv'f0!#\y6!s[$;Q!$zi$4[Q4df>O4S8H!$we+4iQ4kf@O4S8I!$tn+4oQ4qfYO4S8J!$sG+4tQ4uf^O4S8K!$r=+4xQ4zfcO4S8L!$q0<40O2S8MO2S8N!$q3_k!#QT$OO2S8PO2S8!$6J&VQ8NO1S8RQ1JQ!$q-$8PO1S8SO2S8TO2S8U!$i-88NQ8R!$h'%8RO2Q8QQ8T!$q-P55Q8PQ8S!sm'S!$n3%jO4S8VQ8U!v6;!#UQ%W!$p{'4!s6$X!uL,WO1S8Y!uL$!$ps%42O1O2S8ZO2S8[!uK:WQ8Y!t\'YO2Q8XQ8Z!$psP5=!t;$!tC,!$nX-!tS%OBO<p+01BO4S8\Q8[!$pk-43!$pk28]!$pk=43!$pk&8^!$dr$8_!uS:]Q8^!$pkL43!t//!u9-3O!$pkSLO4S8`Q8_!$K+0!$i6Y4!%Je%S8aO1S8!$gg'VQ8a!vO%c!$L&%7O!$i60!$2W$8d!$i677O2S8eO2S8fO1S8g!s}-f!s^%h!$Ln~!$LnZ!#4|&Q1a!#4}6!$K:A!$<[2Q!$9Y+XQ7_O3S8iQ7`!$9ED!s+/!$8y$f5Q7bO4f5!$9S,!$9_7!s[3aO4!$9gQ!$KqEiQ7f!$Kc%!$8V'6!'du+S8jO1S8kO2S8l!$3o3!tEWc!t:$j!srh!$Ny$GO2S8m!$8v1!s}^7dQ7i!$a%,6Q!u{%nO1S8oO2!u}n!$8s$hQ8l!$8c'!$7mK!sf,n!x2$!$7x1!$7zH!s+$d!s+$e!s+$fQ!{e2!#6R$2If2!$6Y$Q1If1Q24f2!$`f,2Gf2!$kv&f7!sK%4Q24f5f7O2S8p!s9%5!}F$Jf6Q1`O2f7O!$jZ1!#RW9!$7<;f0Q1c!%CH2!~L3!$b%&f`p!%A;&dp,3HA0p,5HlenEO:!v7$!$S3P0!$S3~!$S3~!$S3A!$8q%!#DJ/4K!#D+%6wQ6}Q70Q72Q74Q76Q78Q79Q7;Q!$O|17=Q7?Q7@Q7AQ7BQ7CQ7DQ7EQ7FQ!$MU0Q7IQ7JQ7KQ7LQ7kQ!$<W;?!$<W0!s+$!$<Q%!s+$!$g@$i!s+$j!s+$k!sJ-!$<3%!s+$m!s+$n!s+$o!s+$!$;t/!uy'p+03@g02cbp!#KV'p+03BO3g02e6!s<1C!$7E$Pf3!#G}1f0Q8!#Qr+l!#Gr-!sN$!sC'!'yp%8q!}+'af0!sQ+!#H5$!#G}$!#Gm$!#G]$!#GM$!#DC$!#Ai$!#?648bQ!#>8/8dQ8gQ!#=L~!#=L\Q1aQ8q!#=5F!$aL2X!#;T`!#6N$h!#6C%S8r!#7-It!s^0!#6sH!#6X'f!$cN$1IQ6uf!$op:8qQ1[p,6HceilEO!$C}$!#4Z~!#4Z~!#4Zp!|f-kO2g02fK!|Z,!s<$p+01DO4O6!#5--20Q23Q20!$-[-!|z$!$-Q5i3P1lpB013Pg02g]S8s!s]&!%:Z-!#KW%tQ!%:U,5F!%/`$8uQ!%-A+8v!#KK9tQ8u!%:MP!%:B-!%Eo&y!%:B05JO<!#3A~!#3A~!#3AQ8v!#39<p-!#@a1!#IQ=!$\|-VO2Q7^!$]?$!#Ia/S8w!#Id2Vf!#Io67af7!#IQ,!s2/3!#J@?!$\T$7O2S8x!s_%!s7$6O2S8y!sp1!#J$F!$YqV6h!#J40BQ8nO1!{+%z!#5F%g02hH!sj7f9O6!#GIb!$pT&8z!#Kg$7f!#HHg!uG-18O1S8{!uJ%|!#Gx,!sJ%]O2Q6i!#H$'S8}!tH`!#Kj$8|!su+~!#KmlBQ8kO1S90!#Ke'S91!$]WN6cQ6h!w-2S92!#Jlbi3Q4__x6pB013Qi3R4__x7!s4$Ri3S4__p1!s4$S!}[<1gQ1If1f6!#JP$!#6\$f1f7!#KV+6Q24f5!#KV%S93!#KY%7O2S94!#K\%9!sa+5!sq'!#KA^pB113Q!s+$R!s+$Sf0Q5SQ4nQ1!%b0&[!#7/'4wQ5FfPfQ!#KI2O!vj%!#=e~!#=e~!#=eoO4!#rC-k!&%B$LO6!#F{~!#F{~!#F{S!$Fw7p!$M$%!#]HM1!#:~:!$pc'YQ7_!#:v5!#]YDU!$=,$2f8!#:i,8!sD&8y!s=/S95!#]p$!sl:8O2S96f4!so08x!sv%!#:{+!#<F+!#;c%8!#<P0b!tY3!tN,7!#^cd!%=T16!+@:$98O1O2S99!sA'^O2S9:!#_-%h!#:Em6Q!#:=%9;!#:=3:!#:=0!#::e9;!u1haQ10Q9:Q6c!v0%!#;9'!#_}n8kO1!#;3,<!uua|!uu$9!tv38r!#;G+!#;IZ!#;A$!#;9&T4__x8!s4$!z~$!s%9IQ8p!#P%%!#_-$3!#_S05!#:k':!}D$7!#_c':O2S9=Q1If9f:!#;d%!#;2G!#;8TTf0p+04WQ1cQ26!&3x/!#;G'!#4s,U!$&z1!&t$&!#;V&+040!#_~&4HcrEO!v}%!#RI~!#RI~!#RIq!#[G~!#[G~!#[GS!$Zz4!#;I'!#wy%Q85!#;UW!#;X78i!#;MI!#9u%2!s<89Q96O4f9!sC86!#;8%9O2!sJ%!#Ny-!#PF:!sM-!s203!#;E2!sO2!s=$8x!t53O!#s4g!#6{&90!#:3$>!#JS'!sA%2[O2S9?!#9<g!#_x$!tF12!%dw$9@Q9>!#;?K!#NuD!#NHD!#9Va!#;Y%@Q9?!#R&:!#N&-!#9af!#9Y$i3U4__x9!s4$!%7v$!#9j<1Jf8f1O2!+b\$If1Q1Jf6!zu$2Q93Q!#Mb';!#9u,;!#NU/6!#N3$Af8!#9ix!s+$Uf!$&R&VO1Q1cQ4ZQ5:!#9j'85Q4f!#3K7U!#3K$fRfS!#NG2p,4HlvEO?!w-$!#9j~!#9j~!#9jop+03?Og!+u0/!$G#~!$G#,m!$?_3ip!$;h&!w|$!$?RL!$<K$40p!%|N$!$G#~!$G#S42!$G#LS9B!$G&@o!$iC+9C!$G,E42O2O3S9D!$G0642!$G08S9E!$G39!su'F!$G69!sF'G!$G9?42O2S9H!$G95S9I!$G<39H!$G<VmO2O6S9J!$TLN!wh%3!{\~!$F9$!{\2gp!$Ob&!$G~Q!$E%%n!uf$!{\~!{\X0!$O]M5f4!{Y=m!$O]42!{V=0!$O]:40!$O]O!so-!{M60!$O]38N!$OFEMQ8AQ8O!$p7QvO!'9L,!{'/p+03Lf4f3f2O3f0!#7G~!#7G~9Bf7f6!xo$!#5&,4!xR%!#4h$!#4?$!#3}$!#3c$!#3/;9J!$t6Y6!+{a&!w//!vh/1!vhM!$l3]O9!wL2n!wL4!$,f+a!wQQ!wL&1!wQ%!#37~!#37U3!#37M8f7!#37/2!#37,40!#3745!$~+/2!#37-3!#37;3!$}{<!+Ab+!$}u/!sI$7!t%6!$}r/!sL$:!sL6!$}o21O2S9KO2Q1NQ5_!#3fD5^Q9K!#;pSn!$}R]7!|B5p+03P!wg$6!#4C$!|L&3!|L~!|L+4!|L340!|L4lp!$+b%!$]y3!|VB!|L&3p+042!|L~!|LX5!|LN:f9!|L04!|L/2!|L57!%/R64O!|U06!|U<6!|U=4!|U94!|U16!|U2;!|L/6!|L<4O2S9!+5D&!#EX26O2S9M!$ekF9MQ9L!$SlS1!|c^:!|c5!wE55!wE17!wE<7!wE=5!wE95!wE17!#4t85!#4t07!wN/@Q1NQ8f!#AHEeQ2?!v{T2!v{^;!v{3p+03T!,I%$!#4^$!w,07!w,19!w,<:!w,=8!w,98!w,1:!w,98!w,1:!{U<8O2S9N!{U::O2S9O!{UHOQ9N!wXT5!wX^>!wX3!v~8;!v~=9!v~99!v~1;!v~99!v~1;!v~<9O2S9P!v~:;O2S9Q!v~HQQ9P!v~T6!v~^?!v~1p+03X!,Qa$!{V%!w03=!w0=;!w09<!w01>!w09<!w01>!w0<<O2S9R!w0:>O2S9S!w0HSQ9R!w0T9!w0^B!w01!vG5=!vG1?!vG9=!vG1?!vG<=O2S9T!vG:?O2S9U!vGHUQ9T!vGT:!vG^C!vG/p+03\!,Y:$!#7#&!vQ-?!vQ1A!vQ9@!vQ1B!vQ<@O2S9V!vQ:BO2S9W!vQHWQ9V!vQT=!vQ^F!vQ/!uw5A!uw1C!uw<AO2S9X!uw:CO2S9Y!uwHYQ9X!uwT>!uw^G!uw,p+03`!%<O$!#=I'!v%,C!v%1E!v%<DO2S9Z!v%:FO2S9[!v%H[Q9Z!v%TA!v%^J!v%,!uO&8D!u;8GO2S9\!u;H\Q8C!u;TB!u;^K!u;'p+03d!%Am$!x<%!wn3G!{Y%!uV6IO2!uSG!sX-JO2!s~+HO!'A+S!yd$!uh[N!uh/^!%D]%IfE!$Vl&!#E=+KO2Q2!#Ea%f0Q23!'O@$3P!%-a$!#Es&IO2fAO6!$~#6fIO2S9]O2S9^!vY8KO2S9_O2S9!&yc0O2S9aO2Q!$~I$9^O1S9b!$'6%9`O1S9c!${x$9dO2S9e!$WP89^Q9b!${?%9bO2S9fQ9aQ9d!$WdJ9`Q9c!sg'c!xS2!${y&O<f1O4S9gQ9e!%,J/_O4S9h!%,J2aO4S9i!%,J2zO4S9j!%,J1p+01@O4S9k!%,M1p+01EO4S9l!%,P=QO2O2S9mQ!%,M]4!'|}$2S9nO2S9o!wY,mO1S9p!%,J+9nO1S9qO2S9rO2S9s!wY:mQ9p!vp'pO2Q9oQ9r!%,JS9nQ9q!sm'q!%&m+LO4S9tQ9s!v3;R!v3%uQ!%,M'SO2S9v!uO,uO1S9w!%,M/!&7r$9xO2S9y!uN:uQ9!&|\&9wO2Q9vQ9x!%,MVS!tC,!%':/!tS$!u^'cO4S9zQ9y!%,M/T!|R4{!s8,!%,M4T!%,M&9|!%,M$9}!uS:{Q9|!%,MMT!t//!u9-TO!%,MSmO4S9~Q9}!%,MhQ!{5&:0O1S:!&k=,:!$3+$:2!$9r%X!%,M1X!sE%3!%,M7X!yk$:4O1S:5!sz-4!s[%6!$:[<!ss2f[!sp%7O1S:8!sp-!%-t$:9!$;5~!$;5C24Q26Q1Jp+05!#N[2O!#N]+nO!$OhX!$c/4!$:>54Q95O4S::!$:{1!$Mr$!s1$96!$NT1!$Nb@3!t68!$OE4S:;!$NbsBQ98!$c-%:<!%-\'7!%,Hh!t:%!$^j+:<!s}g99!$OC+9;!$bR/:=!$O>f!$LG&S:>!$;0C!$amJ!v%+!$=9$h!w1$S:?!w62!$:rtQ!{S;!|]$f7!%-$,Q24f1!s6$!'2O$f7Q24f6!$a`&:@!sJ$Gf8O2S:AQ9=!sZ&5Q9A!s[%!$MHr!#Z,,57O2!$ac-!~J'u!#ZD1p+059Q26fip+02Lp+04Bp+04F!$ay~!$ayBi3V!&ga$4pB213!$:'$!$:a~!$:aX!sP$!%&G%!#Vj,KO2!yG$RQ10f0Q28!'pn%;p+01h!#WH'IO2f9!$y&%!+9~-!#I<$9!#QT$f0Q2<!#I<-d!#Qf'IO2f5O6Q!$y&$!#H}%B!#??%L!#??2:BO2S:C!zw%!#Hh$5:!#?@+L!#?@&:DO2S:EO2!#Ho>9fQ:CQ:E!#AdRQ:BQ:D!#?~ML!tm/!#?~,L!#?~;OBO<Q!#IP$!#I@$!#I0$!#Hx$!#He$!#HR$!#EK$!#Bq$!#@>4:1Q!#?@/:3Q:5Q!#>W=:8Q!#>'~!#>'E!&-33nO2O2O1!xY251!xY&!#>3p::f2Q97!$Q%9!#=A296!#=A0!s203Q!#=Of!$ti'o!{f%FQ6fQ:!$PLs:FQ7j!$P<K!#<_D!#<2m!$RB-h!&Ua+!t}$3!#</~!#</:f7!$v[$!#i\%!$Oj%8!#}e%:@Q!#;l&f5!%Bg%Jf7!#u]$!#;ru!$O&557!|A'!$vd,f!|F&8O1!#Po$!|u2!+'U$1fTf[!#<+~!#<+Lp!#;z~!#;zgO4g02hl!#_T1AQ9_Q9!+XxV4F!#_E]O!#_E$p+01[f0O:O;i3W3LK2!{6$Wi3X3LV!s3%X!wq?012Gi3Y3VS!sS%Y!sS+1!sS;Z3SP!sS%Z!sSE[3CR!sS%[!sSE\4FR!tV&\!sTE]2HC!sR$]!sR'1!sR:!s+$5!sx7!%fE$!sL-6!s+$7!s+$8O=i3^2F!z`$3!yL$3^i3_3PR!{3$3_i3`4CAL!{/$3`i3a4LOW'!s4$ai3b3_!'/D$3bi3c3Hs!#AH$c!wVEd2_H!sR$d!u}?2!sR$e3Hl4!sS$ei3f3Hl!t4%f!t4Eg3Hc!s`%g!sSEh3Hc!t$%h!sSEi3Hc!x6%i!x6Ej3Hc!%-p$j!sSEk3Hc!vr%k!sSEl3Hf!tU%l!sSEm3Hf!tU%m!sSEn3Hf!tU%n!whEo3STK!y'$o!s+%i3p3Hbd!sf$pi3q3Hc!#:2$q!vyEr4Hcl!tv%r!sTEs5Hlive!sU$s!uMEt3Htp!sS$t!sSEu5Henv!u|%u!sU'1!u|<v2LK!sR$vi3w2LV!s2$w!u9Ex2C!#=;$x!taEy3VS!t_%y!sSEz3SP!sS%z!sSE{3FRS!sS${!sSE|4ART'!sT$|!sTE}3Hc!%G6$}!sSE~4Hrok!sT$~!sTD402HmpB0140!sRE13Her!sS$1!sSE23Hg!zq$42!sSE33Hf!t$%3!sSE44Henv!sT$4!ykD453Lcw!sS$5i465Lcse!z~$46!yoD476Labo!|'%47!sVE85Lmono!sU$8!sUE96Ltrans!sV$9!sVE:5Lref!xw$4:!sUE;4Lloc!sT$;!sTE<4Lpo!v8%<!sTE=5Lpush!sU$=!wyE>4Lown!sT$>!sTE?5Lper!zU%?!sUE@5Ls!xC'@!sUEA4Lst!|-$4A!sTEB3Lmi!sS$B!sS?!z&%C3HA!v2%Ci4D3LRT!s3$D!vnEE3LOW!sS$E!tbEF5USP16!sU$F!sUEG3SPH!sS$G!sSEH2LO!sR$H!sREI3LOS!sS$I!sS'!}>=J2HQ!sR$Ji4K2HA!s2$Ki4L3Hf!zc%Li4M2H!v^%Mi4N3HFD!s3$Ni4O3HM'!s3$Oi4P4Hi!~_&Pi4Q3Hb2!s3$Qi4R3Hb1!s3$Ri4S1!t@%!tr$2zpB013!u3$3!#;d$!#>7$!#@A$!#@t$5i4T3y1!sh%Ti4U3y1!sX$4Ui4V2y9!s2$Vi4W2y8!s2$Wi4X2y7!s2$Xi4Y2y!w^%Yi4Z2y5!s2$Zi4[2y!t0$4[i4\2y!tB$4\i4]2y!u2%]!tN$@!s+$!v:$3B!s+$!#F>$!u~$3E!s+$Fi4^2y!tq%^i4_2y!tp%_!sD$I!s+$J!s+$Ki4`3ra!vV%`i4a1g!s1$!'\Z$ri4b2st!s8$bi4c3mo!sP%ci4d3P!w5&!#Rt$xi4e3lv!#4X$ei4f3cr!s3%fo").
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
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readAK ()) [] "#6A3p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000S10g000NS11g000mS12p,2RTO1g01I9S13p-0pB1000Q13p,2Stg0028S14g002[S15g0039S16Q!s%1g003^S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g004CS1?Q14Q15Q19!s\%@O1S1A!tM%S1Bg004ep,3ptrp,2DSp,2ISO3S1Cg0062S1DQ10O1Q1DQ!sa%EQ!s9+0!s%1E!s%$>!s%1!s85!s%6g01IoQ!um$<aS1F!ud$!u\&GO1Q1>O2S1H!u@';O1!vj$J[S1Ip201g022O!vg$f0O2f1!s1$Q1I!w-+!s+/g00=fS1Jg00>@S1Kp,2hbg00CmS1LO3S1Mg006RS1NfZfYfXfUfTfSO6g02jIS1Og00GES1PfUg00;fS1Qg017gS1RQ1=p,2spO2S1Sg01TMS1T!x11F!wN$S1UO1S1VO1!uZ%WO1S1XO2S1Yg02kWS1Zp,4addrg00:YS1[!wh3p,2g0O4O1S1\p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fKfJfIfHfGfFfEfDOFO4g01KPfY!w0$LafZ!s/$O:S1]!{4$f\g01PFS1^f[fZO2Q1Jg01QPS1_g02llS1`g02n6S1ag01SgS1bQ1=g02o@S1cO2S1dQ!s9$Q1YO2S1ep,2gpp,2tp!tR%!sD'\O2S1f!s4%g00<CS1g!vg$!s%}!z9&hO1S1iO1S1jO1S1k!wu%!s$/S1l!s;5!s$62S1m!uF'Qp,2Bfg00K=S1nQ10fVO2S1oO2O2S1p!sM%fRO2!s0&SO2S1qfCfBfAf@f?!s=&QO2S1rQ1pQ1qQ1r!t++g030UQ1\Q!vD&!uB$O2g0315S1s!t4%t!sU+!sP':O1S1u!sD%v!sD'oO2!t+$!s4%sO2S1w!s`4!{?%!vJ$xO1S1yO1!sm%zf>f=f<f;OOf:!x-'32>S1{O2S1|f9g012US1}Q1>O1S1~fXg033SS20Q1PO1O7O2f8O5g00`7S21g00AWS22fTO2g00NGS23!tW$!vd$XO2fUO2p,4len0!zO$Q10!sC&WO2fVO3g00F;S24Q1Pf\!wN'HRS25fZO1O4!sZ%g00I`S26g00J@S27Q1@fZO2O1g00J`S28!t2&!t&&[O2O2O3Q!s}%^!xP'!sD&\O2O2f[O4g034gS29Q1Pf_fYQ25f[O1O4g02Q4S2:g009YS2;!#6M$O2S2<g00:9S2=!s9%fXfWO4g00^@S2>!};%d!tH%3fYf[O2Q!v-$f\f]O2Q1QfZfYO2!s=+!}]$p,2loO2Q21Q22f\!vg$MmS2?!sK%!u0$!va+S2@!sq$!sf%]f\!sf$Bf!s{$1B!#8%F!s%'HQ1IQ1Nf}f|f{fxf@fvO6Q1>g00E`S2A!t2$\Q1RQ1=f!tI$B!tt&B!z&46Q1j!|i'S2CO2S2D!z1$2E!x/$AfCf1O1fzf1O1O3!#8E$i201xpB1120Q1OQ1PfBQ1YQ1ZQ!#6@hofnfmflfkfjfifhOFO4!y$&C!x}%25g0364S2FQ10fxfvO3!z1$!sK%D!yM1Q!sL%yfwO3O2!}u$6QS2GQ1@g036oS2HfvO1fxO3O4Q!#79%p+01AQ1^p+01@f~!{i&_Q1`Q1aQ1dQ!#6c/DfCfBQ1fQ!#4I2!zw&zO2S2I!vv%J!#4%$!~/'!#41%uO2S2KQ2J!s6&wO2S2LQ2KQ1tQ!#3L'2IO2Q2LQ1wQ1zf:f9f8f7OOf6Q1df]Q1~fEQ!~O/5O5g01mSS2MQ1Pg01naS2Np,5nstepg01onS!#>+&\f[f~fZf6O:!#>#4!s+5i213c''!xt$1i222F!s2%2i233u6!s3%3i243u5!s3%4i253u4!s3%5i263u3!s3%6i273a7!s3%7i283a!sg&8i293a!sg&9i2:3a!sg&:i2;3a!sg&;i2<3a2!s3%<i2=3a1!s3%=i2>3u!s@&>i2?3u!s@&?i2@3u0!s3%@i2A3m!uE&Ag01h?Q!|W&gQ!#Dj3!s%X!#;g:6Q!#;?I!s$@S2P!#4=%S2Q!u1%!s6$Q28Q1S!u<$WO1S2RO2S2SO2S2T!uW'Q!sG$uO2g01i`S2UO2S2VQ2A!#7h'baS2W!sL'S2XQ22O3S2Y!sh&28g01dLS2Z!|I%,2ΣO2S2[g01k2S2\!#6%'S2]!tD+!s9$g01lCO2S2^Q!td%_Q21Q2Dg00`SS2`!wE'!#?+$2aQ!#@>/G!ur'bO1S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2!tN$QQ2jQ!{z$Q!{u,Q!{p'HfGfjfFfIO:f0!sS'AQ2TQ2i!s\=LfKfnfJfM!s\%!sS%AQ2VQ2h!s\=PfOfrfNfQ!s\%!sS%AQ2YQ2g!s\=TfSfvfRfU!s\%!sS%AQ2]Q2f!s\=XfWfzfVfY!s\%!sS%AQ2_Q2e!s\=!~v']!s\%_Q2ep,5Hlawsg023XQ1P!sO$!#G}'Cl!#H?%p,3envp,5framep,6clientO8Q2Ag024j!sa83envO5S2k!sL%6?!sL@l!sL%7!tRAO5S2m!sP%8g!ss:4S2n!sI%:9!uJKO7S2o!s[%;P!s[CO6S2p!sS%<b!uK@q!sL%>3!sL<!tO+6S2r!sT%?L!sQ&!sK$!sE&3S2s!sE%@d!sE9t!sE%B=!sE9u!sE%CU!sE9v!sE%Dn!vMB!xi'6S2wg02FF!uPD!sZ,7S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35!{A=af`p+01Df_fb!{D%kQ35!{z$lQ34!s_=efdp+01Hfcff!s_%!sV%AQ2mQ33!s_=ifhp+01Lfgfj!s_%!sV%AQ2nQ32!s_=mflp+01Pfkfn!s_%!sV%AQ2oQ31!s_=qfpp+01Tfofr!s_%!sV%AQ2pQ30!s_=uftp+01Xfsfv!s_%!sV%AQ2qQ2~!s_=yfxp+01\fwfz!s_%!sV%AQ2rQ2}!s_=}f|p+01`f{f~!s_%!sV%AQ2sQ2|!s_<p+01Bp+01Ap+01!w`$@p+01C!sk%!sb%AQ2tQ2{!sk@Fp+01Ep+01!wl$Dp+01G!sk%!sb%AQ2uQ2z!sk@Jp+01Ip+01!wx$Hp+01K!sk%!sb%AQ2vQ2y!sk@Np+01Mp+020p+01Lp+01O!sk%!sb%AQ2wQ2x!sk@Rp+01Qp+024p+01Pp+01S!sk%wQ2xp,6Hc!#7m$37O!}DK6!~P$38!#3U5!sK,4S3!sN&:>!sNB7g03;W!tL;!sO'5S38O2S39!ug@Wp+01Vp+029p+01Up+01X!ug$36Q39Q2AQ37Q38!sk@[p+01Zp+02=p+01Yp+01\!sk%7Q38p,5HenvEg01WVS3:!u05!#5O/7cl_livep,9cl_!uu$s!#A\+p,1cp,2sEp,2mEg01Z?S3;!#]747dblocksp,7i!s0%g01[PS3<Q1C!#]V$2O6S3!#^r$p,2tp!#BP$@Q2A!tY'!t9/Q!sQ57S3>Q!#C{%>!s>$!#Vf&2OAO2O3S3?!#8<$PSS3@Q2!tv&!#Sg$3AQ3AQ2:Q2<Q!#Sk&!#_^'1\2S3B!sU+f0O3O1g01]fS3C!s=14S3DQ!#T@%!#Dw&3EO3i2B2pnpB012BQ3=O3!tY%QKS3FQ2<!w//1cO1Q3E!sI$Q3FQ!#U]%1O2S3G!wN11cO1g00Q5S3H!tA1IO3g00PDS3JQ27Q2<Q3EO2S3Kg00P^S3L!s<%!tF3O2S3MQ27Q3AQ3=O2!s$/S3N!z7@`p+01_p+02Bp+0!#Q1$a!z7%>Q3!~p$_Q!~x$2Jp+02Ip+02Hp+02Ep+02Dp+02C!}V$Q!zU^!t#$,1cp+02F!t'$Q!zPIQ!zK%+02DO2S3OO6S3P!#S,$!zL1!~c'!zN'!t7$,2m!s0$E!zU$Q1KQ1DQ2<O1!#gy&99S3Q!yt12BfQ2@O4g01XiS3RO3Q3Ri2C2hbn0112C00020000S3SO7!yG%G`S3T!#?c3!uM+!vC'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v&5!v[-1\Q3OOB!tL%HoS3U!tD3Q3OO4Q!#N,+2JES3V!tj4!vw$4g02KRS3W!{g'L`S3X!uC:6rd_eofQ3O!t^$!uy$Q1M!#6T'!xU'G!~i'!#]E+5!#pb%!t2$N6S3Y!y4-+02!|l&1JQ1DQ3GO1S3ZQ!|R'+02IO2Q3I!sK,0Q!#P'&!sC&2[!sC,Eg01eZS3[!se1[!}H1\!sW%!#P~&c;S3]!sH1^p+02KO2Q!s?'!sp%!#OZ$!}~+!#3c&!sC%S3_O2Q3LQ3Kp+02J!#[g$1fhS3`!vp'!y'$Q3EQ3_Q3=Q3PO6!~81!s$,!~?@ep!#@,%2Gp+0!wB$1!#Dm$!}faK!x7'!~k$G!}fTFO2O6!}`JI!}`+H!}`%!|i&Q!|d~!|d/!#5K$!|d$!u5'GO2S3a!|q$Q!|l7a!|l-Q!|g9GO4Q!|b&Q!|]Ea!yR%!|];J!|]?Q!|X-L!uB$!{n+!|P1L!|P?L!|P3Q!|K-!s`$!|</Q!|$%N!|$1L!|$?LO2S3b!|$/M!sU$!{{7b!{{$!z2JaO6!|L?!z39J!z3+I!z3~!z3=!#<]$!z30HO2S3c!z3=c!z3EH!z3P!yq%!z3<K!z3KM!uB$!z3:M!z3?M!z3?M!z3:O!z31M!z3?MO2S3d!z3/N!z3<d!z3Oc!z3=!#7W?ip!#Oq%2Kp+01gp+01jO:f0!zd8L!zd+K!zd~!zd=!xH$L!zd0KO2S3e!zd=e!zdEK!zdPe!x6%!zd;N!zdKP!uB$!zd:P!zd?P!zd?P!zd:R!zd1P!zd?PO2S3f!zd/Q!zd<f!zdOe!zd?!y\~!y\1N!x0$!y\0LO2S3g!y\=g!y\EL!y\Pg!tW$!y\<O!y\KQ!uB$!y\:Q!y\?Q!y\?Q!y\:S!y\1Q!y\?QO2S3h!y\/R!y\<h!y\Og!y\;!#5@?mp!#]F%2Op+01kp+01!#bF$!z5~!z5/!~O$O!z50NO2!z2=!sK'OO2S3i!z?EO!z?Pi!wi%!z?;R!z?K!#37%!z?9T!z??T!z??T!z?:V!z?1T!z??TO2S3j!z?/U!z?<j!z?Oi!z?=!x9APO2S3k!x9EP!x9Pk!ww$!x9<S!x9KU!y%%!x99U!x9?U!x9?U!x9:W!x91U!x9?UO2S3l!x9/V!x9<l!x9Ok!x99!#3P>21p!#i'%2Sp+01op+022!#3P$!xj>RO2!xgES!xgP!t%'SO2S3m!vF%!xt;V!xtKXp!|I$!xt9X!xt?X!xt?X!xt:Z!xt1X!xt?XO2S3n!xt/Y!xt<n!xtOm!xt;!wtAT!wtXTO2S3!yK$V!wt<W!wtKY!xd%!wt9Y!wt?Y!wt?Y!wt:[!wt1Y!wt?YO2S3p!wt/Z!wt<p!wtOo!wt7!}h@5p!#s$%2Wp+023p+026!}h$!xM?V!xMXWO2S3q!uw%!xM;Z!xMK\p!{]$!xM9\!xM?\!xM?\!xM:^!xM1\!xM?\O2S3r!xM/]!xM<r!xMOq!xM9!wJOXO2S3s!w0$!wJ<[!wJK]!x:%!wJ9]!wJ?]!wJ?]!wJ:_!wJ1]!wJ?]O2S3t!wJ/^!wJ<t!wJOs!wJ5!|o@9p+028!vu%+027p+02:!#;Y$!w{LZO2p!yn$!wx;^!wxK`!sn%!wx9`!wx?`!wx?`!wx:b!wx1`!wx?`O2S3u!wx/a!wx<u!wxO!vd'[O2!x&7!vo8_!voKap!z'$!vo9a!vo?a!vo?a!vo:c!vo1a!vo?aO2S3v!vo/b!vo<v!voW\!vo5!{q@=p+02<!v}%+02;p+02>!#9b$!wH5a!wHKdp!yS$!wH9d!wH?d!wH?d!wH:f!wH1d!wH?dO2S3w!wH/e!wH<w!wHW_!wH7!v<0e!vj$!v<:e!v<?e!v<?e!v<:g!v<1e!v<?eO2S3x!v</f!v<<x!v<W`!v<3!z\@Ap+02@p+02!z>$?p+02B!#7O$!vm,g!sF$!vm:h!vm?h!vm?h!vm:j!vm1h!vm?hO2S3y!vm/i!vm<y!vmWc!vm5!u{6i!u{?i!u{?i!u{:k!u{1i!u{?iO2S3z!u{/j!u{<z!u{Wd!u{1!yh@!$0h+!yM$!sf$F!#H&&!vT1k!vT?l!vT?l!vT:n!vT1l!vT?lO2S3{!vT/m!vT<{!vTWg!vT3!u\6m!u\?m!u\:o!u\1m!u\?mO2S3|!u\/n!u\<|!u\Wh!u\/!y0@!$6|+kp!$+@%2J!#N4,!v5-o!v5>30!v5932!v5030!v5>!$Lj$}!v5-31!v5<}!v5Wk!v51!u=61!u=:3!u=11!u=?1O2S3~!u=/2!u=<~!u=Wl!u=,!xJ@!#w0$!x%$p!#y3%2N!xJ+!un03!un:6!un14!un?4O2S40!un/5!un;40!unWo!un/!tv17!tv15!tv?5O2S41!tv/6!tv<1!tvV!{K$!tv$!wd@Qp!#n-%33p!#oW%2R!$LE$!uO-9!uO17!uO?8O2S42!uO/9!uO<2!uOW3!uO,!tP99O2S43!tP/:!tP<3!tPW4!tP%!vw@Up!#oY%37p!#f~%2V!#Au$!u%6;O!vP0<!t~;!sY-<O!v\X7!u2%fa!$;n`3=!#K_%3:!w9$!tVT8!$;n:!$Mv'+03;!t/$!t&T9O2O6S44!t,1!$,U$?!s+$@Q!$Mz-!$M<,+03?O2O3!$M3%44!#4<$!$M-8!s[->O2S45!sS+!$M26!#@n,3>O2O3!xx,45!xl&!$L]&44O2!s$/!z%@Zp!#f]%3<p!#k]&[!$0h$!vk/=!sH$!vkT;!wo5!vhKBO2S46!vk+!tHS<!x5%7!wIJAO2S48!wILA!wI28!wI37!wI3!ujHC!yT-!ugS=!ug%9!ug?46!uXLB!uX26!uX39!yyL^p!#ce%3@p!#h;&_!#4|$!v1EFO2S4:!v4\@!v4%;!xuJEO2S4<!vCLE!vC2<!vC3;!xs4!ub?G!xm^A!u_%=!xm@:!uPLF!uP2:!uP3=!xkJbp!#`g%3Dp!#db&c!xk%!v%?IO2S4>!v+\CO2O6!v%@>!v%LI!v%2>!v%2!tjSD!tj$!y+1!zVCJO2S4?!u%LJ!u%2?!u%bE!u%/!x]@fp!#^f%3Hp!#b-&g!x]%!uZCL!%7\$!uWHM!uW1!sl-!$M4%!uc^H!uc1!t^HN!t^<N!t^dI!t^,!wA@jp+02i!vh$p+02hp+02k!wA'!u7CP!u7<Q!u7dL!u7,p+026p!#?:%O!v>$!suTM!#?:3fAO8g02QdS4@Q1P!s}$!%0B$1RQ1=Q1eO2S4AO4g00OAS4BQ10Q4A!s+$!sW'!%1'$f0O4i2D1zpB012Df0Q1Yg02RnS4CO6!sT,O!t,&YO4p+02<!uI'Q!sq$!uITO!uI5CO8g03=1S4D!tp'!%Cf$cS4EQ10Q2[!s+$3Q28f0Q!%1Q,!u1%p+02F!#XJ,3UO2S4FfUO6!#N\%4F!s\/g03>=!t8&R!%>Bnp!~j&3Gp+03Fp+03Ep!#8]%3!ut$Bp+03AOFS4Gp+02lO5!w/,!tY%QQ1YQ26g03?SS4HQ4!%36$2O4g02g]S4I!#[2%1S!sS-1@CS4JQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%wg01@bS4KO1O1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1!s$~!s$~!s$~!s$~!s$~!s$\S4ZO1S4[O2S4\O3S4]!#7Q3RO2S4^O3S4_g00TkS4`Q!%dl%J!%e'&f0pB012!s9/!%FP$]=S4a!s<%f1!%$^$i2E1y!sU$E!s[%S4b!t=$Sg00W[S4c!tN%O2Q4\Q4^g00V2S4dQ10!s%4Q!tJ0!s19Q!sS&!s~$g03@!sp&g03AGQ1Q!tf$2S4eO4O2i2F1m!s`$Fi2G1!%&#$GS4fQ1YQ1Y!sk%!%a4$4gQ4[Q2Rg03AkS4hQ1!%h,,26Q26!t`;1!sm&26f0O1!#>Q%0S4iQ4ZQ2R!sD'RO2O<S4jOBO<g00O]S4k!#D27WO2O2S4l!#D5_R!#D5$S4mO2S4nO2Q23Q26Q4lO1S4oQ1QQ26Q3MO1S4p!s?$mO1S4qO2S4rO2S4sQ4`!uz&3J!uw$3g00UPS4tQ4lQ4o!uN&4oO2Q4nQ4rQ4d!sW$1!vY/g00VXS4u!va&26Q1Qg00W8S4vQ3MQ4p!sn'pO2S4wQ4mQ4q!s:'qO2OBO<f5O4Q4sQ!vO:X!vO%x!#el+!x?$y!uk,xO1S4z!uk'KO1S4{Q26!sQ%1O2S4|O2S4}!uj5Q4tQ4xQ4z!ta'zO2Q4yQ4|!ue8Q!u`1Q4vQ3KQ4{!sd'{O2S4~!tF$!tN,!yV+!t^+!uk$LO4Q4}!uk&!%0H$3GQ3IO2S50p,5fk_ofg00RFS51!u<$52g00SYS53!uq%!uf%50O1S54Q26!s['Q!sV$1S55O2S5!tz$53!sh%7!uy952Q56!uhK50Q54!uK&54O2!tE0Q55!sA'!tL$8OBQ53!tQ'!v%+!t_&O<p,4HfkEO4S59Q57Q4kQ2AQ3J!uw-X5S5:O1!uT12S5;!sP4YHS5<!sP6=!sP4Z[S5>!sP6!%X-&22p,5cr!sA$:!sA%@!sA6<!sA%A!sA6>!sA%B!sA&1QQ1Q!sz0!sl2!s5<!th&C!so+!t20!s]CD!uq%!|J$Lp,5lv!tN-!s3&!u<&E!s84F!s8,!su&G!sr%!s>,>!so6H!s]4!{;$JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO!#wq'!{4-:!{4%R!yi&S!sI6<!sI%T!sI&U!sI6>!sI%V!sI&WQ2AQ!xC%!x-%!wq%!w-%!vU%!w}'!sm%!vX,O1S5X!s;0!tM&YO2S5ZQ!s-%[!sH0!}H&\O2S5]!}s+!vf0O1S5^!sc&_Q!sQ%`O2S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2S5ig00[nS5jQ5;Q5QQ5SQ5h!~O8!vz0Q5!#:c&5R!~+658O<Q5jQ5=Q5PQ5UQ5g!szB<O1Q5T!sz'T!sz??Q5OQ5WQ5f!szB>O1Q5V!sz'V!sz?@Q5N!s+$eg00\WS5k!s4$@Q4cp-0Q5@O2Q1J!s1%Q5@O3eO3!s_$AQ5M!s+$dQ5k!s/$A!sZ'A!sZ,AQ5A!sZ,BQ5L!s+$c!sZ$BQ5B!sZ'B!sZ,BQ5B!sZ,CQ5K!s+$bQ4aQ5CO1!s=$DQ5J!s+$a!s=$D!s=&GQ5IQ5]Q5`!#7b9FQ5[!#7bKEQ5Z!sSJ!{Z0Q5X!wC'X!wC$!{`,Q5!#BH&!zz%lOB!sF4!s;1!wx$\!s['!{O$mO<!uU:HQ5_!u$T!yE$^!t0'^!u$6!t`85mO<O6!s$3p,4HresO4S5nQ!|t$][S5o!#CAYV!#CA%5pO1!#9'$Q26Q5pO1O2Q5op+03]!s@-!s6&!sB$!#AR4]O2O2S5q!sq0q!sU-1@!#EJ%S5r!sK0r!t>'!#4Q2s!sK&!w^%t!sI%!#;l,1S5u!sI'5O2S5vQ5o!#?l%w!s?'4O2S5x!t,0!#67%y!sI'XO2S5z!t,0!sI&{!sI'RO2S5|!sl0!#5~%}!sI'^O2S5~!sI0!#73$60!sI'YO2S61!t70!sl%62!sI'VO2S63!u>$3!vD0!#Am$64Q5o!#E/$65!sD&4{O2S66!s}0!tH&7!s}'TO2S68!sb$MO1S69!sb'pO2S6:g00b0S6;!%mZ'6<!sG&1S!#F[%2!s?$!t_'XO2S6=!%sv-S6>g00_OS6?Q!%lv%kO1S6@O2S6A!%|r$Q2aO2S6B!sl&6@O!%}3%Q2`Q2a!s7$S6CO2!sy'D!s/'E!tG'!sg$Fg00a0S6Gg00aLS6H!sc%f1O3pB0000i2H2HapB012HS6IQ6FQ6G!tD'CO2S6J!u2+!sI$KQ!u,%2cO2S6LQ!tr+2c!tr,d!tg,M!s/'N!t&&!tR%2c!tR,!tL'O!tL02dO2S6P!tL1QQ!vS,jO1S6RO2S6S!tT,6R!vH3!sH$T!t_,U!s/'V!t_06R!t_5W!v,1!y1$X!t_1YQ6;!&#n&9O1S6ZO2S6[!xw'\!xw+6Z!y&,WQ1\!s7$S6\O2S6]!y51^p,5HBf63!#Ey,2BfO2S6_Q21!%P=$!wc%`O2S6aQ2AQ6_Q6`Q4_f0!s1%f7Q4cg00cAS6bg00cgS6c!y/'O2Q6BeS6dO1S6eQ6Uf:Q!s3%fQ6Mf=!s3&gQ6Dp,3HbEp+03SO!%eC$1!t_/h!s9'@!t`&iQ2A!$Y60!%ZI%!$Y62S6jQ2Ag00dH!$5V%!#uq-!sW56S6!%pW$0ecS6l!%+:$mE!sJ04S6!%p'$0flS6n!#6q$!%]5$!sL1oQ23!#RU$h=!#8Y42g0O4!sT'2g00iPO2S6!~`$qO2S6rO2S6sO2S6tO2S6!~f$v!#Sa$=FS6wg00jcS6x!&@q$6xO1g00kOS6yQ10f1O2S6zg00kmS6{Q10!sE$o9S6|g00loS6}!s;'mZS6~g00n9S70Q70g00nYS7!sV$]S72!tB$11RS73Q10Q17O2S74g01E;S75g01D4S76Q10Q!s+&4g010HS77!sU$XO2S78O3S79Q!s9%2RO2S7:O3S7;O4g0125S7<O7g0137Q!tg&Q71O2S7=g013Yf0f2Q4cQ1KQ1L!&,4%Kg014Kf0f2O2Q1LO3dg015!t/%2f1O3O4S7>i2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1!}T$L!u6$JQ10f!#\p$Qf!uF'?!u;&@O3!}\$Lf0Q1SO1S7Ai2M7__arith!sz$Mi2N!{E$B212Ni2O7__sat70!s7$Oi2P!s7%68!s7$Pi2Q!s7&6!s7$Qi2R2H!#36$Ri2S1H!s1$S!#^0$n200100001012!s/$00i2T1a!sb$Ti2U!ss&4!s7$Ui2V!s7&5!s7$V!t2'W!s=&7!s7$W!tZ'X!s=&9!s7$X!u&'Y!u;&1!s7$Yi2Z6cstr1!t4%Zi2[!s6%3!s6$[i2\!s6%2!s6$\i2]!s6%!sf%]i2^!s6%!v3%^i2_5cstr!tD%_i2`!s5$!v@%`i2a!s5$!ty%ai2b!s5$!vM%bi2c!s5$!uV%ci2d!s5$!th%di2e!s5$!tg%ei2f!s5$!tf%fi2g!s5$!te%gi2h!s5$!td%hi2i4cstr!s4$ii2j5Hres!sC%ji2k5HfkE!s5%ki2l3LV!s3%li2m4Hbd!s4%mO4Q4]Q!#yW$4\Q!#{g-UQ1Yf0O4!xP$Df1Q1Sf0!#{Z-TQ1YQ1SO4!%H?$!#{X%V!sb%!#EHRTO2O6S7Bp,2sp!#{`/p!%iq-fHp+01C!u$&1Y!|p$3!{W%!#{O%!#`1:YO2O2S7C!#cZ/7BO2S7DO2S7E!#`:'7CO1S7FQ1QQ!#bw$7DO1S7GO2S7HO2S7I!#I}87CQ7F!#IF%7FO2Q7EQ7H!#`3K!#bh$wQ7DQ7G!sm'G!#_p%7O4Q7I!uR;Z!uR%J!#b]+[O2S7K!uI,JO1S7L!t9$!#bU&[O1O2S7MO2S7N!uH:JQ7L!tY'LO2Q7KQ7M!#bUQ~!t;$!tC,!#bJ/!tS$!uX$NO4Q7NQ!#_I$5nQ5iQ!#L-[X!#L-%7O!#GP-7O!#L-,_!#L-1_!#L-;_!v{%P!sq0P!#L-3YO2S7Q!sK0Q!sK%sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q62Q!#IX,64Q65Q66Q67Q68Q69Q6:Q6<Q6>Q6AQ6EQ6IQ6KQ6LQ6NQ6OQ6QQ6SQ6VQ6WQ6YQ6[Q!#B8,!#Ak-23!}p&2!#As&Q6eQ6UQ6fQ6MQ!#A=1UO1Q6vQ10Q6wQ!#=y-Q6zQ!#=e%Q6|!#;r'6~Q70!s%$1Q72!yP$9g010kS7RQ74O4Q7<O7Q7=Q7>pB212I!s+$J!s+$K!#;3+23Q7?f0O2!#:s$Q7A!sH$M!s+$N!s+$O!s+$P!s+$Q!#:3$!#:-70!#:-+!sR$T!s+$U!s+$!#9k%!s+$W!sv-X!t0-Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#;7$b!s+$c!s+$d!s+$e!s+$!#>>$g!s+$!#=,$i!s+$j!s+$k!s+$l!s+$mQ4AQ!$3O$!#5F,!#7#'V!#5N$!#7H&0!sT'O?!$NJ0!#79%!#6[%!$Mq-p+01H!sM'W!sR$!|zTUO2O6!t$2!#EU-f0ffp+032O1O;Q!&M9$2@!$3L%!zJ$S!#H+%O2!z4,!{g$v!zr$hQ6u!$:g>38p!$XG%3Zp+03!~,$9O:f0!sb'AQ6iQ6t!sk@<p!$UY&^p!$Vg&=!sk%!sb%AQ6jQ6s!sk@!~g$?p+03bp+03>p+03A!sk%!sb%AQ6kQ6r!sk@!$5?+!vV$Bp+03E!sk%!sb%AQ6mQ6q!sk@!$6@+jp!$6E&!&@d$!sb&AQ6oQ6p!sk@Lp+0!#9E$np+03Jp+03!&@s$!sb$g03BP!#K:&AF!#K?&!#Kj0p,5HartEf1O8!x=&!xo$Q2UO2S7S!#jl$6hQ7S!tZ@!$;p$p+043p!$>J&R!xS'7S!#;`9!$Q+$S7T!#zh^44!#9E&!u%$V!#<D+TO1S7W!#>g,UO1S7XO2S7YO2S7Z!#<E9TQ7W!#<E&WO2Q7VQ7Y!#>gTUQ7!#cx&7X!#<5%WO4Q7Z!v,;:!v,%[!#>g'4;O2S7\!uI,[O1S7]!#>g-4;!#>g$^O2S7_!uH:[Q7]!tY']O2Q7\Q7^!#>gU4;!tC,!#>g-!tS%!uX$nO4Q7_!#>gg48!xH'`!#=O/`!#>g+4?!#>g04?!#>g:4?!v{%a!sq0a!#>g249O2S7b!sK0b!#>g4!sW%0p+04=O2S7c!sW0c!sW%!#?4~!#?4M!tc%!t~+RO2O1!#?CG46!#?CEg00lKS7d!#?H7!#?_@!#T0%O2S7eQ!#?e-S7fQ1}Q70O1Q7fO8!#?uG22f0O2S7g!s3&!{|$h!#^^,Lf0!v#0ZO2O1fLO!#O8$!#@H~!#@H;i2n!#R+$!#Q9$n!s+$!#@X~!#@X:!y=%1n!v9&3!|:%ieQ7ig03C_p+04<!~G$p+04:p+047!y8$p+045p+03Rp+03Q!#9<%l!#A:$46!#^$0Q!#^C&!sj$!sA0!#9_%!s_'7!s_=;!sA2!#:5>!#Ak$!~5$p+03Up+03!&?_$!t8+9!t8=>!sA1g03E>!#<?,+04?!v1+3p+042!#C8$+03J!&SS%3FQS7j!t9&!sO-O4!tP,!s=0!u~%!sY+!w:$4!sG$!sY/!s=1!ux?\p+03[p!uD$!#Ba&!&V0$!t2+>p!x7+!t2/!uR$!xS%!ur$G!$}3'4Dp+04Cp+04BQ1!&eU<p!#@%&mp+03l!&e^<!tT$O2S7k!z6%l!sK%p!#;Y$S7m!s6,;O2S7!s{$kp!#Au&ip+03hp+03g!sO,9O2S7oQ7lQ7nQ7o!&f,/7kO2Q7n!&f,$p!#CQ&ep+03dp+03cOOp+03bQ1|p+03aQ1~p+04@!&fB-S7!uV$`p+03W!%J\%]!v@2Q!sJ&O5Q2O!vM$g03HlS7q!s=%!%'<'!s`-E!se$!vuCop!vz+!vuA?O2S7r!vu%s!uj$!v?'<O2S7!y:$lp!vm6Q7mQ7sQ7tQ7m!v[1rO2Q7t!v[,gp!v`1!v[%c!v[&b!v[&A!v[/p+03a!v4+CQ!v/%!#<{$!{4?ap!w9&!z<$3_!t/$!{4$!v`-Gp+04F!v`B41p+040p+03o!v`AAO2S7!&y+$7v!v],=!&z[&p!z{'wp!{V1p!vt+!vd$vQ7w!vV$!vj/uO2Q7w!vj,!{1-p+03f!vj%e!vj&d!vj&C!vj3c!vj+F!vj&d!vj$!#QO$7uQ!#hm+!uI%!$kP$Dp!$>f%!#A5$Q25!sD%1O2O1S7xg018QS7y!s<'6!$Ic%7xp+04@!%0l%9!#37%F!vZ5!&ta$7z!u'$O4!#3z+FQ7z!tF+!sD%2O1!sH/G!st5EO2S7{O2S7|p+04BO4S7}p+03W!tS,H!s]5FO2S7~O2S8!sl&!t4-I!sU5GO2S81O2S82!tp0F!tp%g03Ibp+04J!sa5HO2S83O2S84!sa0G!vn$8!v|$Ef0!#Iu:NO2S86O2S87!#M#_!$h1%S88O2S89!#J\'87O1S8:!#M#+88O1S8;O2S8<O2S8=!#J]887Q8:!#Ie%8:O2S8>Q89Q8<!#M&S88Q8;!sp';!#JP%lO4Q8=!v3;OO2S8?O2S8@!#M,+PO2S8A!uO,@O1S8B!#M,/PO!x2$CO2S8D!uN:@Q8B!t\'BO2Q8AQ8C!#M,VP!tC,!#M,/P!#M,&p+01DO4Q8D!#M0hM!xQ'E!#K?-8E!#M0,T!#M01T!#M0;T!}\$8F!sq0F!#M03!z]$G!sK0G!#M0:!#3R&!wL&H!s\0HO1S8I!#M8~!#M8O!$$d&+04d!yi$!s0$!}w0f!#MJ$!#MLHK!#ML'!s%53QQ6xg01>ES8Jg01?1S8K!&Pl$VlS8L!s1%WU!sU$T!&v^$2S8Mg01?ZS8N!zI$!wO$OO3Q!sa$Q!s<&MO2S8P!s4'KO2S8QO3S8RO3g01AAS8SO2!#O/&O3!#~I+1AmS8T!sp$!s+4!#~a$3O2S8Uf7g01BKS8VQ10O1O4f7Q!s2+S8Wf2!sg<7O2S8Xf4!sV/Yf7!sD&5O2S8Z!sv1O4f1!su1!s@%f7!s64!sk%!{t$[O4S8\!sp3!#i~'!#Q\W!$$Y$!&~g$8O1S8]O1S8^O2S8_Q7Rg01EbS8`!sR-:O2Q7:O3!#R+&8a!#R++!#S-\PO2S8bQ7RQ8_!t$+c!t$a!uR+!y~&dQ75Q!uB0FQ1x!sB%e!s9'VO2S8f!uU+!tPa6!x:$fQ74O3!uR$e!s}heg01CMS8g!#VS,8h!szbQ8g!x}16!'A@,8iO1S8jO1O2!t?+k!t?'g01BiS8l!t,9f!tGB4!v7$d!s}+mO7O8!s$,!#Xl@i2o4__x!#|m$oi2p4__x!#D,$pi2q4__x!#na$qi2r4__x5!s4$ri2s4__x6!s4$si2t4__x7!s4$tS8nQ!#55723f3Q28f2!$bl$2S8oQ23Q2Pf4O2S8p!#E[%!sJ$7f8!'=/%Q1Qf9f3O2f8!$;5&!sV%q!s3&9O2S8r!#7P'f6O2Q23f6!#3^$s!$;T&!s+D12L!s+$o!s+$p!s+$q!s+$r!s+$s!s+$tS8tf0!#C\+oO2S8u!#U]%!$|4$loQ1S!#8p/nO2O1p+04lp!#U_%!#SY$Cp+04Fp+04Gp,3HA0O=!wd$!#v#~!#v#@!#\S~!#\S?!&iy$!#HI'JQ84p!#H^2JQ1Q!s>+2Q28Q!#G\%O!#Xj4K!#HO4IO2S8vO2S8w!w>$!t%/K!t%$!s>&!t%$!x-/H!x-'F!}v%!s\'L!t35JO2S8xO2S8y!xF$O4!#YD-M!sW5KO!%/R$4H!t$/N!$87$!sR2LO2S8zO2S8{!uG&!tx3KO2S8|O1S8}!sH&O4f1i2u2_!$7V$ui2v3Hw!$9P$v!yZ60!yZ/i2w3Hwu!sS$w!sf%!z5=!#O#0p+0!%0U$3K=!#^V%!#Ta$p,5Hnobs!#Tf'!#Ut'4H!#Q~%!#T]+K!'Bl$4J!uD&S8~!#TjB!y%$!#^=$!#Tj/7|O2S90!#TF+AO2S91!s6,BO2S9!wQ$!s'$!#UZ,p+03!#Xk,@O2S93Q90Q92Q93!#Tc0{O2S94Q92!#Tf+!#UH2!#Tf$i!#Tf%h!#Tf%G!#Tf-O4S95!uo,p!#UJ&^g03LMQ1P!vC1!v4'g01RW!v3I90Q91Q!uf?!uY5!uNBp!#[f+1!z_$GOS!|?$95!t}5_g00EFS96Q1BQ1!&py$3M^S97!u63!u#'!#YI%Q82O2S98!wV,DO2S99!sG$!wP-81O2Q99!t}%Q98!tq$f0f1OD!t;%O4S9:!td+MQ4A!$%7$+04If0!'%j&PDS9;!#M#-MO2S9<!%;W,!s8%=Q4AQ!#Ul,!#LR%E!#X~$!s{'7!#W3$f0!sQ$!sH+!%T4%i2x2m'!|v$xO2i2y2ms!s4$yO4Q1IQ96Q!'d9'!s0-96Q1_!'dA,!s2-!#au+f1!|Y&Mp!#3P%9>f0f2O5!#_;?!#\b'4K!zC$f2O:S9?O2i2z3P!t{&zO2i2{3Σ!s5%{O2i2|2c!s4%|p,7MEMCPYA!xl,!z`~!z`Ip!}$$!#[r$A!wP&CO1!xp$g02c!#Zd$p!}3'_O3g02e6!s<1`O3Q4cQ1>Q90O2!s1'!#_B'p!#iz$!#_D$>!zn,CO2S9@!s6%f0!%O/'D!sg'2O!y]4C!#_]%9Af1O6!#X]:KO!|%$B!#[g_F!#V<%9!tu$D!#Y>'9BO1S9E!#[g+9CO1S9FO2S9GO2S9H!#Y?89BQ9E!#XG%9EO2Q9DQ9G!#[dS9CQ9!$B@&9F!#[d%iO4S9IQ9H!v0;!{N$JO2S9K!#[g+!}f$L!uO,KO1S9M!#[g/MO1O2S9NO2S9O!uN:KQ9M!t_'!sy$PQ9LQ9N!#[jVM!tF,!#[j/M!#[j-AO4S9QQ9O!#[mhJ!xW'RO1S9S!#Yz+9R!ut%T!#[s%Q!#[s1Q!sE%U!#[v7Q!zB%VO1S9W!sz-V!s[%XQ5oQ8|O1S9Y!sD&8}O2S9Z!#[p>!wU&[O1S9\!s{-!s7$]O2S9^!#[v~!#[vT!#CB4d!v6%_!z5%9_Q!&41$!#[zFH!#[zBQ8J!#[50RO2S9`!s:1PO2S9aQ8QO3O3Q8SO2!sc:QO2S9b!s:'P!sC1!|_$c!sl$S9dO3S9e!st'!#\+'!#\-+!#ZC0!#[K2!#Z:$4O2S9ff7Q!#[+D!s+/X!sQ/!#\[/9gf7Q!#[/re!#Sm09h!#X$e74Q8e!#X$$!$];%!'\ej!s%Y<O1!s$5S9i!s=7!s$OS9jO2S9k!#Z[I!#Z%D!#^rD!#^:b!#\h$d!#^#,:O1S9lO2S9m!#\{pQ8gQ9m!yo+n!uQD!#\#'Q!#[z9!{0F!z?,!}z$o!uA'!sa@9oQ7Rg03QVS9pQ!#b[+aO2S9qQ15Q2bO1O3S9r!sv&!#\z0!#\~D!s+$o!s+$p!s+$q!s+$r!s+$!#G1$tQ!#5^77h!#[r%1f6O2Q9j!#[s'2!#[V%Q28f5!#\i%!#\f%7!s0%1Qf6f;O2f:!s[+<!s0+;O2S9s!#8#-f8f9O2S9t!#7q%t!#7q%!#\VI!#\bU!#}/$i!#\T5!#9U'l!'s`%fhfip!'Q}%3op!$2[&Cp+04D!#\S%?!w9$!#\S~!#\S~!#\S]!x4,7|!x'%7|!x'&eQ!#Dv$!#B>49SQ!#A@/9UQ9WQ9XQ9YQ!#@D19\Q!#?o~!#?oVp+04`O!#tg&`!#?\~4SO2S9u!s:&!#?e2OO2S9v!s:'OQ9dO3!s$%!#?r79aQ8R!#?@K!#r];9g!#?-BZf3!#>z-wf7Q9f!#>z$!sM/[!#?I0x!s51y!sW/!#t&12O2S9zO4S9{!#?md!#7]$!#:3$iO2S9|!#>y&uO2S9}!#:9$!#<YK!#r_FUO2S9~Q7R!#rZ%9|!#tn/:0!t3`!#tc$9~!su+1!#q>lFQ8^O1O2S:2O!#t=k:2!#rE/8]O1S:!%0V$:4O3S:5!uG0!#DUh!#?Z&:5!s}g:2!$M#/!srC!#?yD!wYO16Q8iO1S:6!#ud-:7!#@cB!#u_H!#?`=!#?b|!#?_%!%4z$9jO2S:8Q8oQ8p!#?&%8O2S:9!sN&9f:O!#tT&Q1Qf5f9!+33$:f;O2S::!#@>$;!#@V$sQ!#?c,!sP$23f9!#?X\!#?^Uep+04fp+04i!#?a,p+04h!#_@'!#?P+9p!$O&&;p!$Jk&!#?_&@!w6$!#?_~!#?_~!#?_fp!#n6$!#<}%A!#?c~!#?cx!%9I'!#PD'GO1S:;O1S:<O1S:=O1S:>O2!%9^+!s4$!%9^-:>O2S:?!%9^':@!s/%!%9[/:>!%9[2!%9X/!se,!zi$H!#AMJ1!#e02d!#e0$!sw$!#AM4:@Q6gQ6Mf@!%86$:A!$745p-0!~w9!#@b2b!#@k+9eO3S:B!#@p3!#@n8!#@tA8ZO4S:C!#?k,!#XR$!#@/':D!#A;@[!#A;-!#A8,!s9/!#@Le4Q75!#RJ+!#9Lb7RQ8f!#97'E!suC!#@7D!#?bb!$3u&9mO3S:FQ7R!#;=&yO2S:G!#XNJ!#;G7g02hHS:H!sB7f9O6S:I!#>4AGQ8gQ!#Tg$!#T\$1jO1!#CO'!tfE!#=:,!xUC!t72:=!t7/!#=&qi2}4__p!$$`$}!}B<!$QX%f5!$2t$22!#UT%f4Q28f3!%;O$:J!#Ur'5!#=7':f9O2S:K!$3G$Af<Q21f9Q6!'BH$8rQ21f7!#4?0!#<rm!s+$}f0!%D{&!%BH%Q8up+04l!$3@=!#57%m!#sA%:Lf[fkp!$3G/Fp,5H!$wQ$!#Up4i2~!%;e%!$i;$~!s+$!#=H~!#=H4~i30!tS&3pB213!ss%!#=_~!#=_A1Q9A!x[$ep+03W!#x80g03R9!#t'+p!$V2$e!$#>'Bf0O!$;,$Dg0160S:M!xF&!$,V%:NQ!$hx-H!s>$p!$X/$S:O!$gg-L!sB1P!z='Q!+PY'+04A!t#&!%&R%S:QQ23Q!s=%AO2S:RO2Q:NQ:MQ:OQ:Pg03SLS:S!tK+@p!$f+&!t9%f8p!%,,'O8g03TcS:TQ96!|u&!s/+2!'~W2!y6$4S:UQ8!&GU%23f1p!$'F%:V!u',Dp!$Z-%:WQ4e!$%Q%311kpB0131O2i321!~n$32S:XO2Q2?!tP11Q1!%N?$:Q3G!tP'1!tP%!$'@-NO2S:!'4w%!tP%:WQ28Q1Qf1g03U=!%{Z$Q6Z!tT%!%>g$!tQ%31f!s3$3!tN%!%jo'28!&;Q,4LO2Q2\O2S:ZQ1gQ1<O1S:[O!x_'!uk,!x8&2S:\!si$UQ1gQ:!${A$!$fG%23Q1gQ9iO1S:]!sg-:\g03VL!tq'g015VS:^Q10Q:X!x3$Q!s4%!w]7!xx$!v6$9!&QC%!#Er%!t^&!tp,!#az$O2!yq'f0!v31p+04?Q:M!t/6!y\%O4Q9J!t2/@!u;0!s~&!sR&!&CJ&3W!#}r%!#}X%!$$eZG!#{4%:_O2S:!#^Q$Q!#~4%pQ26Q:_O1S:aO2S:bO2S:c!#~5>9PQ:`Q:b!$$US:_Q:a!#}y%:a!$$U%jO4S:dQ:c!$$U/9<O2S:e!$$F+!zl$f!#:@%6Q:eO1S:g!$$F/N!#W/$hO2S:i!u79:eQ:g!tP'gO2S:jQ:fQ:h!$$FVN!tF,!$$F/N!$$F-BO4S:kQ:i!$$FhK!x8'lO1S:!$yU&26Q:l!ut%n!#MG%R!$$F1!$$e$:o!$$F7RO2S:pO2S:qO1S:r!s}-q!s^%s!$]G/LO2S:tO1S:u!sQ-t!sQ%v!$$[>!wj&wO1S:x!sb-!s7$yO2S:z!#gj~!#gjQp+04_p+04a!~j/ap+04b!~j+!sG$^!}j%!#h&FIO!#h&3!%+32!#Kf-9ff2!#L<-{f1Q8UO4S:|!#d}e!#x5/!$WR$:}O3S:~!#v$/!sJ&8O2S;0O3S;1!#KB&;2!#IICm!#]uB8mQ;2!#GC$!#G9R!ve0!#u[&2O2S;!s2$0f3!#97$3!s='!+K:$3f2f!&08'f3f4O2S;5Q1Qf2f5!#7~&!#F0D!#[j$fp+04jp+04ip+04gp!#[A&=O!%Wv$!$QI~!$QI~!$QI^4!s$$3!%H4%uQ:TQ:QQ:R!#sq~!#sq~!#sq:!~s'`!#3,%!#EC%!#skk9e!#Xs1S;6!#rf?!$3,&:C!#ra@!$3=$!#X3-yO4!#XY-!#X?a:}!#pE,~Q7:O3S;7!#XMf!#pE$:}!#l}g5!srm9o!#neO!$-J,!s}G!tq'S;!#lD~!#lD'f2Q!#Ug,!#6&+7f8O2f4!s6%;5Q9tO2Q!#lN'5f6O2f7!#UdE!#kLUQ1\!%RS$!#P^$ip!#kL&!#kG+!#kB%!#U#$<!v&$!#6{~!#6{~!#6{^3O4Q!$L\&!#TQ1W\!#TQ4Q80f0O!$h_$DQ:MQ!#T82Q!%'g$CO4S;9!#T6/!s@/:!#T4+A!y[$AQ7gQ21!x2%CO2O2S;;g03XoS;<Q9<Q!$UO$1QQ8!%DD$;=O4!si%i341ipB1134S;>Q7}!#TY';9Q;:Q!#TT&!%>F,!tY'f>Q!#Jn$!#HE4:mQ!#GG/:oQ:rQ:sQ:uQ!#F61:xQ!#Ea~!#EaO3!$G5%!$G=2eO2S;?O2S;@!#EQU!#EK89zf1!#EE,;A!#8SB!$CT,!#zBF!$;t&!#4jHS;!$UZ$!$:B%f1Q;3!#ob/!#3K%S;C!$mo-mO2S;D!$7z$iO!%s-$!~f~!~f~!~f`S;E!{q~!{q~!{q>Q1QQ;@p!#N@%2@!#N2k!#Mea!#MG$;0!#>;2!#NBE9oQ:}O3S;F!si$1!|0P!#=t-S;G!uY023Q;3f3O2S;H!vY'!s6$!#M=$4!#LU/!#=#7S;If0!%bp&+04jQ!|e&p+04DO!%R{$!|h~!|h~!|hbJO8g03Z!$^l,!#:&7=Q;EQ;JO9!#Lw+MQ;>Q7}Q10Q;;!%n`/;<Q86Q:Y!&-%$84f2O2!%ne&g03[US;Kp+04Op+04Np!$h^&!$e&'4HQ;=p!%Ie'!#_7%!#_+%!#arZ!'',%S;LO2S;M!#c7%g!#ar+;LO1S;NO2S;OO2S;P!#_a>:jQ;MQ;O!#arS;LQ;N!#_M%;N!#ar%kO4Q;P!u^&!%Bz%!v@%O2S;Q!tz%!%B6%!#a\&OO1O2S;RO2S;S!%B5>8>Q;QQ;R!#aQVO!t;,!#aQ/O!#aQ-CO4Q;S!#aNh!'+&%S;!%?C-Q;!%?A&p+04S!#aH1SO!%?]:SO2S;UO2S;V!st0VO!%?`2MO2S;W!sK0WO!%?`A!wG&X!s\0XO1!%?]~!%?]S!#BP&!#BS4fO2O2fPO2S;YO2Q21Q;YQ2@!#a4JJO!#UK<!$/\>v!$am$;ZO3S;[!$Im:9d!$ImK!#V3/4!$/3+8Q8XO4O4!%>s=8O2S;\f5!#V=,8!s29!#Vz$U!#VID!$Z+\!#Tj+!#W5B8g!$/Z+!$C@E!$c+a3!tD$<O2S;]!#XX+8_!$Iw/;^!#XXe;]!su+_!$1;fdQ8f!$GY$!#@]4!s}XeQ8gQ!$1y'S;`!#g7B!#JgE;F!xeH;FQ8g!#B2,7!$0Nq354__x8pB0135Q!~4;!$EZ'2O2S;aQ21f2f!'_G$;aQ23f7Q28f6!%=2&;b!sU$P!|w%c!#YR';!#YR$!$FT'f6!#4P$!%<^$!sT%d!#4B%d!s>%9!#iC7!#Z3apB1135!#U,$k!$FU-!&-8%X!#6++nO2S;e!#NH$Wfjp!%#p&!%'D$!#ZG%!wI%!#ZG~!#ZG~!#ZG^:!&3B&i362Hi!y]$6!s+$4f0O4!#Ze9!$-d'!#ZW$!$&-5f0O2Q80!$$-&2D!#k=C!#=9/H!#=9$f!#=9/fO1S;g!#?5'!#PCA!#=a~!#=a6g019mS;h!&XA';ig00DmS;j!%dJ%6ZQ22O3O1!s6&1\Q1Qg01:NS;kQ6Zg01:kS;l!sh'O2Q6\!%,7$1000S;mg01;HS;n!sH%Q4cQ6bg01;oO2S;o!$Hu%6ZO2eO3S;pQ2AQ6]Q21Q6!sx'S;qg01<US;rg01=1S;s!u#,teS;uQ;tQ;h!&a,';vQ!u7+1u!,Om$;wO1S;x!s<'SQ1QQ;kQ1uQ;l!s_,yO!&aL$!u6,zQ;n!sF%Q!t|+!sR%{!u#$|!u#$=!s@$XQ!,d~%;}Q;rQ;s!t#,~eS<0Q;~!#As8!zX'!#An3jO2S<1O2S<!zn$g!zu%f!zu/f!s?&Q<!#|;/f5Q6GQ6Ff>f0f!'04&TS<3Q6FQ6XpB1!s5$4f?!$K-$<5Q6Uf8!s[&C!s[16!s[$P!s['7fD!s[&8Q6Mf;!s[&H!s[19!s[$J!s[':fI!s[&;Q6Dp!'zz%4TO1!+78259!&]$5!#D;+!&Cj+!s%D!#DG:8O!%#S,!$gT$JQ4K!}w$<<!$gK=!sS&UO2Q;[!#DdQ!#Dj/<!#DJ/;O2S<=f<!#D2/!#E5,<!#E59Z!sY/!sz+!t$/:O2S<>!sM3!t4,!$Nd@!so-<O2S<?!so;!tVD9O2S<@!tV=f3!v?:!s6,;\!#{f%!#G>C!s=9g01FES<A!#AsT9}Q75Q7!$|m&O6S<B!#]BH8_!s`$6!%d7$X6S<C!sw'!$+o'!&:P$<DO3!#F~&=O2S<E!$L-,!#HE~10Q<E!uV0!srC!#HND!#GyCg01DWS<F!#FGU!$0+1jO2S<GO3S<HQ7RQ!$k?+!#LG@5Q!$h_-!#{Vg!#Jp'!#Jme;0!#cd$<IQ!$kKq!#Kdh!#f7$<!$V_J!#L',!xbW!#fb%0!xIH!vQ%!#pA+!$k]5!#L5h!#L,$i374__x9!s4$7i385__x10!s5$8i39!s5$1!s5$9i3:!s5$!$F=$:Q!#:aF;wg01FiS<!&x9%S<K!$VX%5!#@Q'f<O2f;!#@D+Q;!'JS&<Q2!,x|%8Q28f7!#MC&<L!#MC%9O2S<M!#?h'f5!sr$=!$$H'=f>O!$7D%!s8&>f?O2S<Nf;!#c\%KQ1Qf?f@!sJ&f@!s@+:f!&{a'!s0%!#@v+f;!#9H$Of=O2f>!t+-=O2Q<OO!$n'^!#N\[!s+$7!s+$8!s+$9!s+$:f0Q;yQ2Xp+052p+053!$XT4p+055p+056!#CE'5!v|$P!#O/$Cfup!%P?&<p!$K=&Ep!&1Y&Hp!#h_&P!#OH%G!zP$!$Xj&3;3HclpB213;!s9$!#NK$Xi3<2zh!s>$!$'B$!#No$W!s8-!#O5$V!s8%i3=2H!#ME$=i3>2H5!s2$>!#P3B!#E|=hO2S<QO2S<Rp!#|P$p!%yt'!#E|%d!s?&Q<!z?$ei3?2H4!t`$?i3@2H!$Yc$@i3A2H2!s2$Ai3B2H1!s2$B!tR$R!s+$S!s+$!$q@~!$q@p!#QC$p+01Tff!&l{0A!&^^'4H!y^$f0!+tN$23Q:Z!&\e'!#XW$^f0!s3+!&vP$uO2S<SQ2U!--y'2W!s>&!#Nt$!$S4,!$,z$!t=+G!zu&Y!t>+!$VD0KO2!'j_-S<!,w-&2^!'Tn$<!'CY&!'X6$!tZ%V!&Xw$<W!t]+!sB,!,w5%<!sc$ZO2S<[O2fgQ:MQ<TQ<[fe!s1$UQ<Z!$@=~!$@=~!$@=?!w6$:]O2!v^$!$@9S!#|h2!$,:D!#A}I7Q10!tf$O3S<\!#eK,d!#eK-!#FmH!sf%!$LS+8!#FB-!#<_E!ub&!{G'!vL$28f1!%A;,1Qf1!ve&Qf2Q1XO!#|~7f0!$:T,3_!$-M]1!$~G~!$~G~!$~G%<U!|g%WQ<Y!|g~!|g~!|g?<VQ9j!|]S!&rz=!|Z`!%:l3S<]!|GI!si&9!si5!&[5I<S!%J`%!#B>&1!|%$!%2@+!|1/!|'%+03kO!&[4\!{~~!{~~!{~-WeQ;h!#:>&Q!#aQ+Y!#aQ0!#:^&^O2Q<!#aQ,Q;n!sc,{!#nl'!sJ$Q21Q<!#aD&!sU%g02TMS<_!sZ+21!#bz%2S<!#|-$!s7$!se%3Q!#;v$!se/U4S<a!tA,w!t~&<^Q2!tc+g02UZS<b!sM6XQ1Y!u2+<^!s:'0Q;vQ!#cl,!uD%;}!sO'_!s=+!tt/!,3-$3Q2!tt1Q<a!sl,!tH';y!to-Q<b!sH52XQ1S!vv,y!s:'0f5!#gV$Q!'@l$!vn%Q;{eS<cO1Q!$Fj+!sA&f=Q!s?'!#sA$!&0P$f8!sa'!#Ms1!&?f%2V@S<d!#`q&!|a$8MQ9v!&?:+!%b2&9c!sF,!#a_&O3Q!sc+9a!sl38P!sl+9c!sZ+!#b0+<<Q8Q!#b$%S<!+o,$!%0j::{f1Q9w!#^?ZQ!#]LJ:}!#]L'Q!#]G2GO2O3Q8d!#]4M!%AV\8gQ9}!#ZBK!ulb!%GT%}Q78O3!uw6;0O3Q74!uoN!t=@!&?D$!#_[4!v2C!s[/S<f!#Wv`Q!{w2!#V['3!#V[+5O2f2!#5N,2AQ7hQ21!%Dn%O2!s\+Q1Qf5!'C/$<g!sg,6O2f3!sg-!t0%4!#J-%hQ<h!#Th7!#TnCf0f4f;Q1Sf3f:f9f1f@p+03QO!'@L$!#:s$RpB213>i3C2!'?5$3Ci3D2q!s2%Di3E2H8!s2$Ei3F2H7!s2$F!s+$=!sb%p!#Q\%G1r!s1$Gi3H1q!s1$H!s+$@!s+$Ap!#Q`3!#i#'!#zO%g02X!+x1'4Kp!&Zw$!%'4$O5eOgQ1I!&,O-L!&%8%!sP$JO2S<i!v\$!&2k=6p!&$%'!&2k/80O2S<jQ92Q9@p!&ki-!&a2/91Q<jQ9@Q91!&2D0~O2Q9@!&$7+!&`h2!&2A$j!&2A%i!&2A%H!-Nf/0O5!'}]%Ri3I2c!#^d$I!uk4<iQ1_Q!&07,Q!&02<!&#|%Q84O2S<k!&$B+EO2S<l!sG$!&02-3O2Q<l!&02%<k!u2$!&02'Q!&0,,N!&0,-J!&0,%Q9;!$D\$Q4AQ!&]m,!#~A%FO!&/b'J!&/b04!sH-4!#TD,x!s-&yf0O5Q:^!&/Ue!$Ez$O2S<mf0f3!&/UA!&,8'4Lp+03hf3O:S<n!te&z!s-&{!sz$!tn$!tWD!v[%!&0z'9?!sr'!xCM9!wt'wO2S<o!xC,FO2S<p!sG$!xC/vO2Q<p!xC'o!zT$!xC8O!xC/K!xC/?!%0t-OO2!xO$w!xO3G!xO,K!xO1w!sH-!xO8S<qQ:M!vC/M!ww&Lp!&@V%<rQ<qf1!wxB!&j-'4Jp+03ff1O:f0g03]6!t%-!sr&!uY$!yV$Q1_!wk$!wJJ<!&s|%Q8yO2S<s!wJ,GO2S<t!sG$!wJ/xO2Q<!&on%Q<s!~}$!wJ8P!wJ/L!wJ-!$G3,PO2!wV/P!wV&yQ;g!s\'!wB-y!$0P,!wB2S<u!|n+1!z`3!#6J$f0O2S<vf2O5!wr'O2!vR0<u!s`/OQ<mQ<vf3!sV,Q<nf0!sS&!v|I!-jm&8{O2S<w!v|,IO2S<x!sG$!v|/zO2Q<x!v|'wp+03o!v|8R!v|/N!v|-:p!vp/R!vp&{!{H3J!{H,N!w+1{!sH-!w+2!v=/Q!{<&Pp!|W&<vf5O5!#cA$!v;H!v&+HO2S<y!uy&!#hD3MO2S<zO2S<!vb$|!s^,JO2S<}Q<y!vb0<!vb$}!vb'|p+040f0f2!vb4S!vb/O!vb-;U!vb/S!vb%<!vb4K!vb,O!vb0<{!sH-!vb>R!vb&Qp!{c&!zg%1O2S<~f6!#3#A!#=1'!wJ$3lf7O:f0!zWJ}!w5;OO2S=0O2S=1O2S=!&x=,LO2S=3!sa$!w5-=0O2Q=3!w5&=!&@c$f0f4!w54U!w5/Q!~o9U!~o1U!wA%=1Q9]!s\'!w,,=1!&6D,!w,3!zAQKO2S=4!v2;PO2S=5O2S=6O2S=7!s^,MO2S=8Q=4!v215O2Q=8!v2'7p+043f0f5!v24V!v2/R!v29V!v21V!v2&6Q:y!s\'!v2-6!%7s,!v20!z7/V!z7&Up!&oo$!z7&5O2f:!z4A!#Dy,!sp$0f;!-k$&f0!w5C=8!w$;RO2S=9O2S=:O2S=;!w$,!zN$<!sa$!w$/9O2Q=<!w$';p+045f0f7!w$4X!w$/T!w$9X!w$1X!w$&:Q8I!s\'!w$-:!w$&P!w$,!y{INO2S==!uy;SO2S=>O2S=?O2S=@!s^,!z=$AQ==!uy1>O2Q=A!uy'@p+046f1f8!uy4Y!uy/Uf1!uy7Y!uy1Y!uy&?!#5J2Q!#5J+Uf1!v5+1!sQ$!sH+!,3#$!z/-Z!z/&Y!v~'!z/%9O2f>!z/B!#LX+Xp+044f?!z/-!z%=A!w-;UO2S=BO2O2S=C!w',!z@$D!s^$!w'/BO2Q=D!w''!'H-$f3f:ODQ96!-za%!s/~!s/AH!s%$!vh$J!-wr9>f=f<!#P0/;@O2S=Ef;!-vp&f6f5!u~,`O2S=FQ=E!s9,bO2S=GQ=F!v90;?O2Q=G!v9%f4f3f2f1OOf0g03^GQ1dO1S=Hp!%%=$~f!'14-!&O}$2O2i3J2t!$$3$JO2i3K2t!$$5$KO2i3L2t4!s4$LO2i3M2t!s^$3MO2i3N2a7!s4$NO2i3O2a!sl%OO2i3P2a!sl%PO2i3Q2a!sl%QO2i3R2a!sl%RO2i3S2a!$0s$SO2i3T2a!$18$TO2i3U2t!sB%UO2i3V2t!sB%VO2i3W2t!#R3$W!|y2]!|y/Yf5!|y7]!|y1]!|y%!zf4!+P~$=I!}83U!}8,Yf5!}8+5Q=I!sH-!}84^!}8&]p+04\!}8+=O2fB!}8B:p!%v=&\p!{f$C!-|C0f0Q!{l~!{lOL!{lL!w54gO2S=JO2S=KO2S=L!|-2=GQ=L!{y,dO2S=M!{e$!#34-JO2Q=M!{y5Q!{o%J!/$b2!{o+!{i'!{c'!{]'!{W'!{Q'!{K'!{E'!{?'!{9'!{3'!{,'!{#'!zy'!wl~!wlMM!wl:?!wl4<RO2S=N!#4Z:cO2S=OQ=N!s9,eO2S=PQ=O!#J20QO2Q=P!w_<KQ1~fF!w_~!w_B!#3L1a!#3L-]f9!#3L6a!#3L0a!#3L9[!#3L$Q!#3L2Y!#3L+]f9!#3L'9Q=Q!sH-!#3L3b!#3L%ap!&<m%!x@%AO2fF!#3LA>p+04!#9Y$p+04<fG!#3L~!#3LJ!zU-O!zU:A!zU5!vr$R!#3%2PQ=R!zH,gO2S=S!z4$!zH/1O2Q=S!zH<MQ1~fH!zH~!zH<!wA~!wADP!wA:Bf>!#7^BkO2S=TO2S=UO2S=V!#32:fO2S=WQ=V!s9,hO2S=XQ=W!#7k0TO2Q=X!wh<NQ1~fI!wh~!wh:!#3&1e!#3&-af=!#3&6e!#3&0e!#3&9!'~K$=!'LA3]!#3&+af=!#3&'=Q=Y!sH-!#3&3f!#3&%ep!$Cd%!xR%EO2fJ!#3&ABp!%lO&dp+04@fK!#3&~!#3&A!z^-R!/@x;@!z^:;!'O'$=Z!#3'2XQ=Z!zA,jO2S=[!z,$!#H%-DO2Q=[!zA<PQ1~fK!zA~!zA4!w:~!w:;S!w::EfAf=!w:9e!w:%\!~b;iO2S=]Q=\!s9,kO2S=^Q=]!wG1eO2Q=^!wG<QQ1~fL!wG~!wG2!~Z2i!~Z/efA!~Z7i!~Z1i!~Z:c!vQ%_!~Z3a!~Z,efA!~Z+AQ=_!sH-!~Z4j!~Z&!%UV$!~Z+IO2fN!~ZBFp!$RF&hp+04DfO!~Z~!~Z:!z=-U!z=:GfCf?!#:1?50O2S=`!vw%a!~^3^Q=a!z=,mO2S=b!z%$!#9y-`O2Q=b!z=<SQ1~fN!z=~!z=+!w6~!w62V!w6:HfDf@!w6A1O2S=!{/&df<!~Z9lO2S=eQ=d!s9,nO2S=fQ=e!wC1cO2Q=f!wC<TQ1~fO!wC~!wC&!~R2m!~R/ifE!~R7m!~R1m!#`S%K!~;3e!~;,ifE!~;+E!sQ$!sH+!~;4n!~;&m!vn&!#O5&O2fR!~;B!%G,+lp+04HfS!~;~!~;1!yz-X!yz:JfF!/WW>p+053O2S=gO2S=hO2S=if>!~51fQ=i!yp+!~`%j!y\$!yp/gO2Q=j!yp<VQ1~fQ!yp~2!w$~!w$%Y!w$:KfGfC!w$A4O2S=!'ty$=lf?f;!}|7oO2S=mQ=!'uB+!~\%nQ=!'p~0=kO2Q=n!w2<WQ1~fR!w2}!}t151!}t/mfI!}t651!}t0!s5$4AQ=U!}t3i!}t,mfI!}t+I!sQ$!sH+!}t352!}t%51!z_&!wx&QO2fV!}tB!%R,'50p+04LfW!}t~!}t$!yi-[!yi:MfIfE!yiA6O2S=!/oe$=!#Tv$!}h-nQ=p!y\,!~>$q!yH$!y\/oO2Q=q!y\<YQ1~fT!y\w!vl{\!vl:NfJfF!vlA7O2S=rO2S=sO2S=tfBf>f:!}Z45!w5$uQ=t!s9,!~:$vQ=u!v|1rO2Q=v!v|<ZQ1~fU!v|u!}R25!}R-51fM!}R75!}R15!#Gt08uO2S=wQ:L!si'!}K'MQ=!$8@&m!}K76!}K&5!vD&!#ES&O2fZ!}KBRp!$+h%54p+04Pf[!}Kz!yT-^!yT:PfLfH!yT8<P!}5%x!#S2$!}5,vQ=x!y7,!}`$y!x{$!#^k-PO2Q=y!y7<\Q1~fW!y7o!vNr!/p0:QfMfI!||A:O2S=z!v[%{!#RS$f9!|y35O2S=|Q={!s9,!}\$}Q=|!|y1zO2Q=}!vh<]Q1~fX!vhm!|q29!|q/5fQ!|q79!|q19!#;E%h!#;E1!,9Q$O1!sp'!|x'Q!sQ$!sH+!|x4:!|x&9p+058!|x+YO2f^!|xBVp!$/Q%58p+04Tf_!|xq!yG-a!yG:SfOfK!yGA<O2S=~!yG$>0!#Q]$f;!||'}Q>!'[#+59O2S>1!x~$!y:/~O2Q>1!y:<_Q1~fZ!y:g!vJib!vJ:TfPfL!vJA=O2S>2!vJ%3!#Pq$f<f8!|k18O2S>4Q>3!s9,:O2S>5Q>!$7U0>2O2Q>5!vW<`Q1~f[!vWe!|c2=!|c/9!,hc$!|c3=!|c1=!|c&s!|c35!|c,9fU!|c+U!sQ$!sH+!|c4>!|c&=!z?&!w`&]O2fb!|cBZp!$2,%5<p+04Xfc!|ch!y6-d!y6:VfRfN!y6A?O2S>6O2S>7O2S>8!#P0$f>f:!y9$>5Q>!'_M+!}0$>9!xp$!y+/6O2Q>9!y+<bQ1~f]!y+_!v<`e!v<:WfSfO!v<A@O2S>!+Y+$>;!#OA$!#3r%!|L-;O2S><Q>!$<y+!}+%=Q><!vF1:O2Q>=!vF<cQ1~f^!vF]!|D2A!|D/=fY!|D7A!|D1A!#dj85;!uy%>!|[39!|[,=fY!|[+YQ>>!sH-!|[4B!|[&A!w&&!#8a&O2ff!|[B!$1P'5@p+04\fg!|[_!y<-g!y<:YfUfQ!y<ABO2S>!+[E$>@!#Nl$!#@S%5Q>=Q>!$@/+!|}%A!xs$!y//?O2Q>A!y/<eQ1~f`!y/W!v$Wh!v$:ZfVfR!v$ACO2S>!v,$!s0$D!#N'$!#3V&!u},>O2S>EQ>D!s9,!|y$FQ>E!v81BO2Q>F!v8<fQ1~fa!v8U!|92E!|9/Af]!|97E!|91E!|9%>7!{z3=!{z,Af]!{z+]!sQ$!sH+!{z4F!{z&Ep+05D!{z+eO2fj!{zBbp!$,~%5Dp+04`fk!{zV!xo-j!xo:\fXfT!xoAEO2S>G!{q%H!#MC$!#?Y&Q>FQ>H!x_,!y=$I!xK$!x_/GO2Q>I!x_<hQ1~fc!x_O!uoNk!uo:]fYfU!uoAFO2S>J!uo%K!#Ld$!~d'!ui,AO2S>LQ>K!s9,!|6$MQ>L!u|1JO2Q>!$;e&5!u|4iQ1~fd!u|M!{U2I!{U/Efa!{U7I!{U1I!{U&C!{U3A!{U,Efa!{U+a!sQ$!sH+!{U4J!{U&Ip+05H!{U+iO2fn!{UBfp!$&Q%5!v&$dfo!{UM!x[-m!x[:_f[fW!x[AHO2S>N!x[%O!#Kx$!#>Y&Q>MQ>O!xN,!{w$P!x:$!xN/NO2Q>!$<T&7!xN4kQ1~ff!xNG!u^En!u^:`f\fX!u^AIO2S>!'l<$>R!#K4$!~-'!uX,DO2S>SQ>!$7w+!{s%TQ>S!uk1QO2Q>T!uk&8f4!uk2lQ1~fg!ukE!{32!'}L-5Ife!{37M!{31M!#@u9!#4g%!#hV25!'}X+!t/$!{J'eQ>U!sH-!{J4N!{J&Mp+05!,Cs&_fmO2fr!{JB!&e^'5Lp+04hfs!{JD!xa-p!xa:bf^fZ!xaAKO2S>VO2S>WO2S>X!#Jb$!#=\&Q>TQ>X!xW,!{o$Y!xC$!xW/VO2Q>Y!xW&:f6!xW2nQ1~fi!xW?!uP<q!uP:cf_f[!uPALO2S>!%uU$>[!#Is$!}m'!uG,GO2S>\Q>[!s9,!{k$]Q>\!uZ1ZO2Q>]!uZ&;!}z$!uZ/oQ1~fj!uZ=!{'2Q!{'/Mfi!{'7Q!{'1Q!#78%W!zl3I!zl,Mfi!zl+i!sQ$!sH+!zl4!$k%%5Qp+05!$k%+qO2fv!zlBnp!#{r%5P!~#$fw!zl;!x9-s!x9:efaf]!x9ANO2S>^!x9%_!#Hp$!#<_&Q>]Q>_!x+,!{6$`!wp$!x+/^O2Q>`!x+&=f9f5!x+/51Q1~fl!x+7!u<3t!u<:ffbf^!u<AOO2S>aO2S>bO2S>c!#H/$!|{'!u9,JO2S>dQ>c!s9,!{2$eQ>d!uL1aO2Q>e!uL&!#Tq$2!uL-2Q1~fm!uL5!zJ2!$n<-5Qfm!zJ7!$n<05!$n<%>b!zJ3M!zJ,Qfm!zJ+m!sQ$!sH+!zJ4!$k<%5Up+05!$k<+uO2fz!zJA!%b+$!t?$!sp$0f{!zJ5!x''v!x':hfdf`!x'AQO2S>f!zA%g!#G@$!#;e&Q>eQ>!+s0+!zl%h!w_$!ws/fO2Q>h!ws&!#_{$4!ws-4Q1~fo!ws/Q4E!0\8<ifefa!u%ARO2S>iO2S>jO2S>k!#FU$!|I'!t~,MO2S>lQ>!%2Y+!zi%mQ>!%$p0>iO2Q>m!u9&!#RP%OOf1!u9&5Q1~fp!u9,!$~N&!z%,!$k6-5UfqO6S>n!z+5!$k905Y!#=U9S!wU%o!zC3!$kP+!t2$!zC'qQ>o!sH-4O2S>p!zF1!$kS%5Yp+05XO2S>qQ<~f~!zBB6p!#u?&Xp!#td%1@O:S>r!zH/i3X3ms!$ed$X!v72!$qB-5Tfp!}:7!$qB05!$qB%>j!uu3P!uu,Tfp!uu+p!sQ$!sH+!}:%2AQ>nQ>p!u{1>q!|?%!z::kfgfc!z:ATO2S>!0o_$>t!#H1$!#<o&Q>mQ>!#|0,!|h$u!yn$!z&/sO2Q>u!z&&!#_l%OOf3!z&&7Q1~fr!|=-2!wl$!w8'f0!v|/[!v|/Wfs!v|7\!v|1\!z2:V!uJ%v!w;3T!w;,Xft!w;+tQ>v!sH-!+Q%%!tH1!$il05!$il95!$il$>!%6P25!$il+5Yfu!tH+uQ>w!sH-!0i#-5!$ih%5]!u`'!x\?ofkfg!x\A!|8$x!tn%y!#Bz$!x^'!xV,SO2S>zQ>y!s9,UO2S>{Q>z!xi1xO2Q>{!xi&!#M~%OOf7!xi&;Q1~fv!xi/!&W=$!}ZA:p!#uy&\p!#uF%1D!$v--!wZ0_!wZ1_!wZ:!/[A%!wW1W!wW,[fw!wW+x!se5!&=E$!s\%X!wk3a!wk&`!tO'!wk?rfnfj!wkA[O2S>|!wk%}!#@>$!#?h&!wX,VO2S>~Q>}!s9,XO2S?0Q>~!wk1|O2Q?0!wk&!#JM%OOf:!wk&>Q1~fy!wk3FO5Q4BQ1>Q=HQ1>!ue/c!ue&b!ur$!ueBtfpf!,1v@5]O2S?1!ue$?2!#=x$!#=M&Q?0Q?!%15+5ZO2S?3!uD$!uX-?1O2Q?!%15%!#Rg&OOf<f!t-$@Q1~f{!uW3HO5i3Y1bpB!,lk$Q1dg03_UQ1c!+EF95b!tr%4!&cu^5]!&_/%?5O2S?!'n$%26Q?4O1S?7Q!&c}'?5O1S?8O2S?9O2S?:!&b&8?4Q?7!&a:%?7O2Q?6Q?9!&d,S?5Q?8!sm'8!&az'2AO4S?;Q?:!v3;!$Kz$?<!&dJ'5dO2S?=!uO,<O1S?>Q!&dR,5dO1O2S??O2S?@!uN:<Q?>!t_'>O2Q?=Q??!&dZU5d!tC,!&dZ-!tS%!u^'XO4S?AQ?@!&d]g5a!xT'BO1S?CQ!&LT'?B!uq%D!%n@$5h!&dc05h!sE%E!&df65h!w2%FO1S?G!sz-F!s[%H!&di-5bO2S?IO1S?J!sQ-I!sQ%K!&do=!wd'LO1S?M!sb-L!s>%N!'o-~!'o-+:[!'nf/[O!'nf1[O2S?OO!'nf&?!-&@%!'nf0[!'nf?!se,pB!'nfN!%iv&!'py+F!s/-F!s/4!s+$:=!+B#A?QO2S?RQ21Q?Q!tj$O2S?S!%rN4?P!'o^$Q!'oW05bO1Q6v!'&V4!&DE$!%dw'!+??]7!}D$!tv$T!%_~&?U!saA?T!'h@0=!'iL-!%`X9Q?Sf!%py$!%qe-!'cjP!%qkh!tB$!'c_~!'c_H!z0+!-3c%1c!y7&eQ!#7D$!#4j4?CQ!#3l/?EQ?GQ?HQ?JQ!~^2?MQ!~4n;Q?QQ2aO2Q?RQ6F!#3G&W!s='S?VO2S?W!#N0-!%{dLQ;h!t-+!&W`'2a!%e8$?X!&Yt'?Q!%el%2aQ;l!tJ,YO2Q?V!%u20!sC$Q;oQ6Be!'^A$?W!}=$V!-3+&!&WI$!sk+ZeQ?ZQ;iQ;mQ;pQ;qQ!&YO%!%sf$|Q;}Q!&Wj<!to&V!u&&[!&W-3A!&Ut-Q<4fBQ6dO1!&Vt-F!sI17fG!sI&!&Vb+K!sI1:fL!sI&!#39,oO!'{jE!%s65aO3!%r&$!%rm+`Q9bO3Q!%r6A!&QZ&!&SP<9x!'{61!sC&Z!,2c-!'{H3!%s<%Df7Q9z!&RY^!%pRK9|!%s@<FQ9lO1O2!&Q^'1FQ:!-V`$?\O3S?]!%sXb!'yGB!%sX%q!%sXc!&UZVq!&UZ1!voI?T!vo4qQ!&UB$!%t8N!s=:?U!%tq_!#;G$!vn+!sr,fO8!%uta?\!%u?0?!&V2C!+%df!'~o,!%vX+!&OXp!'~/=!%v{'2!%v:+!1@,$!%v{-f8!%vz$!#7'%?XQ!&OA&!#834f8!%vy1!#9s,f5O!&M8/!tJ&8!#7#%_Q;bQ;c!&N<%:O2S?`Q?_!sX/!s+J!&MXM2}f0Q?WQ;yQ?YQ2X!'~c-?VfBfGfHfPp+05Np+05Vp+05Z!+<YAXpB!&LILZ2H!&T8$Z!s+$E!&LCC?[ep!%y#9p!%xi?!s+$!#BWW!#BQ~!#BQA1!&Hd'c!#?S$22O3eO3O6!#XZ-!%>J%5ap+05`!#XZAsfofk!#XZ@\O2S?!{T$S?bfg!#`0-!#XT+WO2S?cQ?b!s9,YO2S?dQ?c!#Xg0aO2Q?d!#Xg%!#|A%OOf;Q1dp+05?Q1~fz!#Xh2G!#[A%!/:y&!#eu,df0!#et'`f|!'TA&f7Q1Y!--O$!sS-cQ1Y!sT+_f{O6!s}1!#`U/eO2S?e!#`X-!s8$ff0!vC5!%7R$?g!#`]2!%7R%S?h!wY$f}!+'U&f4!tn,!tD0d!#as0dO2!&:r$!t?2^!#as6\!#as+`f|O7!uS&?h!uS5f!t51f!t5:`O2O2!#]J$bf~!u3+!y/%p+01L!u7%?eQ?fQ1YQ?g!sA'!ud%f2!wF/f!wF/bf~!#jj$!/{~+5g!#od$3Q2AQ!/>\&1@O2!,/B$`hS?i!s;%5c!sP'!&Rs&1!-1_$Q1Y!#n]&!#fO=Cp+05Bp+05ep!$J:%1!-,E$!t[-i!'z'$!t[1C!#kL$!tV+f!s;%!tV-C!tV3!sd-D!sd2!uf$D!sd/D!sd/!u:@Gp+05F!tw'5Ep+01!1Hp$!t=+F!t=2j!|[%!t=-G!t=1!sR-kp+01H!sR/H!sR,!tg@Kp+05Jp+05mp!$<d%1!1I{$!t'+mp+01J!t'/K!t',g03b4p+065p+06!s0$3p+06!z4$op!19a%5n!zm5mO2O2!u_'!tV&!#a\96!,xe$?j!#di_n!#_;&kO2S?l!#b@+jO1S?m!#di,kO1S?nO2S?oO2S?p!#bA9jQ?m!#bA&mO2Q?lQ?o!#diTkQ?n!sm'n!#b1+RO4S?qQ?p!v3;!zp$S?r!#di'65O2S?s!uO,rO1S?t!#di-65!#Jd$uO2S?v!uN:rQ?t!t_'tO2Q?sQ?u!#diU65!tC,!#di-!tS%!u^'iO4S?wQ?v!#dig62!xT'xO1S?y!#b^,!s7$zO2S?{!#W~$69!#dl069!v;%|!#dl66!-8A$?}O1S?~!s}-}O1S@0O2S@1!#do-63O2S@2O1S@3!sT,@2!t1$@4!#do=!wj&@5O1S@6!sb-!s>&7!'f5~!'f5d6L!vG$@8!&V&G60O1Q6vQ;BQ!'cj/6TO2S@!-%Z%!0_O$pB!+[g~!+[g~!+[ga!~d%!|25?yQ!{10?|Q?~Q@1Q@3Q!yx2@6Q!yN~!yNRQ1QQ@8p+06IO!'cjK!y?+GQ!'`C06QQ!y>,5k!'`C~!'`C~!'`Cdf=f?O?!1CW$!#<}6!#<x%O6g03cW!#=a$!s?%MQ1!/Y_o5!wQ$ep+05dp!#D-%!#~-%p!$$w+FS@:!#>4$1>!#hq%1YQ!1sa1YQ26Q4H!tlpg!tqFOFO1!#6m$;O2O2f@f1Q:!1iX'Y!1ub%!sG$<O2S@=Q21Q@<Q!0k_$S@>Q2?g03dmQ@<O1S@?!s6%fBS@@!#9L-6O2Q@<O2!sE%gQS@A!#Ib,66O2S@B!sH$g03hbS@CQ!s6&!s$%Q!/>4$!tN+4\O2S@!#F9%!s<,!$G:$@EQ5jQ@=Q@D!sB,!&s\%!/I,+2RO1S@FO2S@GO2Q4aQ@=O1Q4!/L|&21!sT0!#>L&4aQ2!+M]$2O!+Yg$!/Le&@HQ@<!tU$cQ10!ue%4\Q@!,Hw$!#Z~4!/L[H!/Kq+gQ4[Q@FQ!/J`$O6f0O4S@IQ@E!#Aq:7!v,%!-c_$MQ?xO2S@!-c]+@JO1S@!-c]$pQ?zO2S@MO2S@!-cV9@JQ@!-cV&@LO2Q@KQ@M!#D8TxQ?!/Gt&?z!#AX+VO4S@OQ@N!uE;8!uE%P!#D8+9O2S@Q!uG,PO1S@R!#D8/!#@{$@SO2S@T!uN:PQ@!/;#&@RO2S@UQ@QQ@S!#D;V9!tF,!#D;/9!#D;-mO4S@VQ@T!#D;h6!#D;%@WO1S@X!#B&,W!ut%Y!#<,%=!#D81=!sE%Z!#D87=!w5%[O1S@!,JP,@!-ip$@]!#D5/7O2S@^O1S@_!sQ-!,#b$@`!#D5>!wg&aO1S@b!sb-a!s>%c!,2k~!,2kR!#5h'QO2S@!'ZC%@dQ9jO!'g_H64O!'JJ0!+=]3!+'@$!#rT4!#rp%3Q8U!+=70!+=CP!$$eW9Q!,I0/@e!&bgC8gQ7;!#pdK!&u',!#kND!u8:!tcI!&u\+7!#l2R!wz,!xz%7?f1!xo$f1Q7!'9b$:8Q8q!yA'Qf3Q1X!+;l&1f4!y<&!#j1Ff0!23O+YO2S@fQ1SfWp+05W!#iT%!+Jr\!&vf~!&vf~!&vf%i3[4Hy!&eE%[Q@>eO3Q!#;M$!#94$!#6W4@XQ@Y!#3~24!#3f$g!'^\-@gO!'vh'6>!#6'1!/T^$@h!#6'7>!#6'$iO1S@j!sw-!s7$kO2S@l!#6-/8O2S@mO1S@n!sT-!s7$oO2S@p!'_m~!'_mC!$';[;j!{e+!#S51!$P7$@q!{<&WO2S@r!#6?%rQ1QQ@qp+06S!#Cx%1!$'u0<3Q<4Q!'[Y,<6Q<7Q!'[5,<9Q<:Q!'Zi&4!xQ$@!'Zi46ep!'Zi=6AO!$'p?!s%5!'Z,8!}j$s!s:1VO2S@t!s:1TO2S@uQ;Z!'[$DXO2!s71!v`$!,D<&@tQ!'[m/S@w!'y2\=!'Z{%S@x!'y57!s+%!'Y=$=O2f=!#9w+S@y!'yG/=!s21!se-<>!sC3!sj,z!'[M<!t|&!sr'<?!s`/!t35@!t3;O4S@{!'[&3!sd2=!sd2;\O4S@|!$/_~!$/_'!'ZG,!$/_36!$/_%S@}O3Q?\!&|%d!&zfE8_Q78O3S@~Q!'}FR!sg%@~!'=V-!'}Qf!'TiV!'Z4$!'Xi+!wKD!'Z4O!$,lD!']Be!wtG!,H2+FQ!,H&$O3SA0!'[]r:4!'$T%RQA!'Zfh2!yt$4!tqm8d!tq$SA1!'[hO!$4VB8g!']PL!$J&Y8g!t}-!,4e9?O6SA2!'^/PA!tsO;8!~@M9o!w1&!+/@'A4O7O6!$5O2O8O8SA5!$5^p3!&T8$!&TZ$!+'Q$!$10$:i3\5__x13!s5$\!sY$}!#=zM!']w6=O2f<!'w=,A6!#A/%<g!+^e$1!'-p$<g!'JI%!#WK%!+n/%!']t&3f:!-B5&3f7f3O2SA7!$/G%0f?!'^k':Q28f9!,eQ0!']k%1Qf?fA!t]%!s6&A!sB$1Qf@fB!sW&fAf!+#B'f;!u5$AO!'^I&>O2SA8!u7$!s6$CO2SA9fIO2QA9!uN'N!'^z%f@!uN$NfA!uM&<J!$7jU!s+2SA:!sG>!'^qg!s+$\p!$8c&21!'^p&6TO2SA;!'_7'6^p+06ap+06_!'_<76b!#FC%fO!-w:+6eO2SA<p,!'_A$dp!0ST%3A!#g2'hp+05lp!#h{&!$#6+<p+06=!,9?1L!{k$!#OG,!'_L0p!$9{K!{\$=!s+$!'_:D!#I73@9O2SA=!uh&UO2SA!,KS%A>Q1QQA=p+06Q!#I,&!$:[$!$:Iv!#Q#~!#Q#?pB213[O3i3]3Hyq!vg$]i3^2!s2&^g03j:Q!#Uo'1Y!'^V$1f0Q!#ju$pB012!y;$!#nF$O3eO7!2`P$!#nV'@:O4g016KSA?p+061p+01N!wJ%!$5a$o!$5]$D!#m^'!sC&!#m`-!s9&!$6B/60O1O!-^^%O2!$6?%!sI2!%jI%!u;+!#N{%!xb$2O2SA!'jV%A@!t3'f0O2SAA!uU+D!#zt-1O2SABQ7y!t&'6!s}/!#lw$!#k\%!s9%ABO2SACO2O2fBf2Q;Kp+06:p+069p+068p!#rK0QA@p!%6,%5O!#gV%!#g?%!$/^Y6!0sr$2SADO2SA!/QF%!#gs%pQ26QADO1SAFO2SAGO2SAH!#gt>@UQAEQA!-6cTADQA!-6c&AF!#gY+WO4SAIQA!-6f&?}!#i}+:O2SA!+q]%@0!#iu/!0,q$AKO2SAL!$//9}Q@!0;U%Q@0O2QAJQAK!#irV:!tC,!#ir/:!#ir-nO4SAMQAL!#irh7!w}'NO1SAO!#YC+A!,3'$AP!#Zm,@hQ@jQ@lQ@nQ!#YY2!#[d0!vV&QO1SAR!s{-!-6w$AS!+Q[~!+Q[W!#h\,!+Q=K65O!+Q=H:B!,YZG!#SL%!#V26;\!+P':!+P74!#UL4Y!sc<3!sO1Zf8Q8[!s{3!#j5[8m!#i`G!'_U&8fO3SAT!#P<K!#Iw@!+0I$3O2SAUQ7RQ!,%m'SAV!t$`!+P>$AU!su+W!#Nq`FQ!,%sN!,orp!-fP/!t#+!x=i:}!#WT,O8SAXO!$ZZq!+P;B!$h&$SAY!'R<%Qf0!+P?$!#IJ$5Q28f4!+%y&AZ!#J7%6O2SA[Q23Q:Kf5O2Q?`Q?`Q2AQ8s!,Y`$1Qf6f8!so%!#HsI!+O{Q!#>J+YO2SA\p+06V!+P34Q@f!#?4$Wp!$Mz&`p!#A^%61!+P#~!+P#~!+P#m!#>1$!#;v4AOQ!#:xJARQ!#:N~!#:NN!#m5<!%^d$A]!#:f-1QQA]p+06NO!#m'1!#:rDp-0!#U8/!,$u>!+bw\!#Z395O6!#Y'F!+7y,!#Z;\!tQ:6O6SA^!#Ys$!#4ZQ}i3_4__p!%Y`$_!vh32Af3Q21f2!#4=$1O2SA_!#4@$AQ;Hf5!#Ui6!#3D6}pB113_!,en$@!+k,/A\O2p!#s;&!#@q+fO2Q@fQA!34e$fW!,G?~!,G?~!,G?e3i3`2HxpB213`!wo$!s+$20O6!30\$!#PM6O4Q:M!%Au$p+01O!}=50!}=%`!sZ&nO!/=J-1OQA`!#PH1!sI$2O1SAaO4fE!+]8'5mQ1!-nM+1PQAC!/zm+g03kG!$B8%2!t#'p!$Y:&\f4O7QAap+01]O6!32}&!tO,!ti,g03l]p!#Ow$C!#9-&5n!#S,$!#~LBp!$5#%@ZQ@\Q@]Q@_Q!$3q1@bQ!$3G~!$3GT2!{}$!+|m$!s0$!wU+p+06OO!/4uL!$3P&8nQ!-|=/6XO2!-|:@6W!$eh%6Up+05[p+05_p!#]q%!vu%!#]Z&!-|:~!-|:~!-|:i!#[$&!z]$Q3Qg03n8SAbg03oESAcQ2H!{1&g040RSAd!|f$!s;'!}G%3!#N6$Ab!,xO%!{s'63Q1Q!{]%5nO2Q2G!sc8!$d2%!tY+4!~S5!&@,$AeQ3QQAbQ!tf+oO1Q!ta/!#\o$61!ta=4!ta$e!sS%!ta1!sc-!$eA@Tp+05Sp+066p+05Rp+01^!/Oj$!u:'6!u:5!$hf$!u7161!u7161!tR%3!u7=7Q!+D=565O!$eZ$62!uK16!{n&!%%o$!#`F$8p+01U!sm86!sm'3O2SAf!sp03!sp%5O3SAg!%l^$!#A`&!so57!so'4O2SAh!$Os1A!&L7-!t1-4!t1%6O3!#aD11!sS65!sS%7!vI$!,rh%!t[99!t['6O2SAiQA@O2SAj!#ad'QAi!0o@'O!#ad&Gf0g0411SAkQ@^!tB,O2SAlg041H!tY86!tV>8O2SAm!tY%5O2SAn!#bG0QAnQ26QAl!tW'fI!#bG'Ap+06@p+06!x2$<p+06;p+06:!#bG%Wp+05V!$PT%!uS4QAkQ@m!t}&6!u<%oO1SApO2SAqO2SAr!}=%!sa1g041iSAsQ22Q28Q@oQ!s2$!vk&!s$,SAtQ5jQAjQAr!tL3!$O_/Q10Q!su'!$Pr%!w6%F!w<%SAuQ@o!sL+f0!#hj&SAv!u2&SAwO2SAxO1SAyO2SAz!$R;$Aj!$R;?@HQA@QA@!#c@&@O2QAqQAz!$QsbAiQAi!s|'iO2QApQAyQ!0v^M4iQAoQAx!#cX7g042F!#cZ+Aug042fQ@mQ@!0tO&@oO2!xJ,QAw!tK$0!sl,2H!v'06QAvg043Mp!#4r%66!sp%!xF'<OB!s&&!$T2$A{QAt!$Qk:@!xo%|!#iR_;O2SA}!#dV$~O2SB0O!$RR&A|O1SB1Q!#i]+~O1SB2O2SB3O2SB4!#g\8A|QB!#fd&B1O2QB0QB3!#ieT~QB2!sm'2!#gL+_O4SB5QB4!v6;A!v6$B6!#i|+BO2SB7!uO+B6O1SB8Q!#j+-!%U,$B9O2SB!%ZH9B6QB!%YY&B8O2QB7QB9!#j+VB!tC,!#j+/B!#j+,36O4SB;QB:!#j+h?!#j+%B<O1SB=!#i/+B!%@f$B>!#Fw%F!$Es1!%WC$B?!$Es7F!w2%@O1SBA!sz-@!s[%B!$Ep/@O2SBCO1SBD!sQ-C!sQ%E!#k:>!wd&FO1SB!%Y/,B!tj&H!#HWcg044:SBI!#6b%LO2SBJ!-,P&1!s<,!%3]%!#73'!sO$!yz$LO3!#7o$!#HM$LQ22!sU+BK!+WJ'SBL!sd,MO2SBM!sH$I!#88%!#Gt-P!#X#$O2SBNO2SBO!t_/QBN!t]1!s7$SBPQBN!tY,QBN!tW0P!tW-Q!#8_'!tD0Q!tD$1!sJ%RQ10!,A'sRQ1=fVO2SBS!#<t$BS!#nXMA!#Zd,!$0yG!$Ft1!$GP'9uQ9`!$FV+BT!sP&!s/+!$GO+!+AJ'!-do'b!-}B%!$H%9!$H]+!%N1&@u!+AS+!-eT'O!sl+!+|O5!$H,I;!$E00@f;!#ok,;!#pP/!$HA<<=!#pJ/;!s2E!-~?B4Q<>!sp>!#qT3;!#qT$;!#qTP!$C-9!#_{P=!#_{B!-^^-:6!$o>%BU!/Y%36!-cZ&BVQ@}O3SBW!#`V+!$=AVBWQ7R!+Ao,!sSAU!%Nu0!$^]F!v]P9n!tOA@}!-PQ/!ujZ9m!uj1!w{:>O6!uXG!$K\\AT!-P:$BX!$c&/!#s-LBXQBU!$K\M!-S+D!#x+D!#wWaBV!{:,:}Q!/`zM!/%QE!$F%[!#y7+!$Ef/!#vs-!$Cw~!$Cw+2}!s2$_i3a4__p!$C|$a!#:%M2?Q2Af;!$Bc%9Q28f8f:O2SBY!#=J-Y!#=J,f9!#=I'!#>=-f!$CR+;f7!sc,f7!sb$f=!sW%!#Rr+f!/_3$BZf8O2SB[!$Dz/B[f!1n`%!#B;$f:O2Q<LQ<M!t2&>!ty%=!/`F$!tO$=!t-%?`fEO2Q!$Ck%3!-jG$Q21f;Q1Qf:f!$|W%!#yBI!#yZgp!$C-7!#ml&!s+$af0QA!wN'D!$G3%1!#AD5dO2O1SB\fDO2O2fDfBQB\QA<p!$C3$!#zT3!#@k$^O2SB]!#nJ$CfEf[!$C:&!$C0,9p!$By5H!zm$!%pC=!#dEQ!%p1Mi3b3z!0kx$3bi3c3H!s3&ci3d3z!0lK$3di3e3H!s3&!#d'$!$kv~!$kvAf3Hx!$ku$fO:Q!#S4$!#P&$!#MP4B=Q!#LR/B?QBAQBBQBDQ!#KD1BGQ!#JreQBJQBLQ!#IW%OQBQQ!#Gvl!#{v<!10e$B^Q!#H+,1QQB^p+0!-S1'1!#H8R!#4u/!,u1T!#8KVA3!$2\0A^!#{T[!#?&97O6Q!$VF&!#90W!#8^%!vA6!#6x'A_f3!+\D$!$wU$Af6!#6u';3!,uz$!#{^Jqp!#{d1!xm,A<O2SB_QB]!xc&]!#8E$QB_p+06bO2!$T_$!#4f$B]Q!$P_&[O!0u9$!#3z~!#3z;!s+$!~h$3!~h$3!~h$!#3^~!#3^Fp!#3W$!,0u$!#|1;UQAfQAgO4p+03Z!30d~!30d,!$L#%!30d-68O!30d$g044\SB`!tV$!tQ~:!tL09O2SBaO@Q1CQ1JQ1?Q1CO1SBb!sI,:O2!s3%!#Wr$!2ZH$g045i!tv3f1!,0r%!,V:$\!{2%1QQ1\g047:SBdO!176$!#5;$e!|=%i3g1g!{|$gQ1>Q!44W&p+01Zf!#r9%=!44]-!|V$0f0Q!vL~!vL&<Q1\QA}O@Q!2Sf'1\!2B'&!4EQ5+06<O4O1O3g048NSBf!tp~!tp$=Q1\!tE%!x3'!x'/>O2Q!wy$!w3'!w-9^!w-'A!w-5!s2%f0!uuJ>!uu%Q!up~!up&@!up&?!up8A!up9g00LHp+06!s'$Gp+06Fp+06!sZ$Bp!#s:%5!&Nu$O8!0p$'!1;K+!--`$O2O2!vd%fSf1g049ZSBgQ@>Q2?Q@?!s+$!%F$/IO2SBhQ@<O2SBi!sF$!%F%/!sF$j!#u1$@CQ!s1&O2SBkO2SBlO2QBgQ@?QBlQ:TQBiQBk!-hJ+96!#:X,:Q2<Q:U!tL/KO2SBm!-m2+!#Fh%3O2SBn!#9j%n!-m$'pB012G!&jq%2Q1\!-i[=Q1\!,=b$!t;,JO2SBo!t;'!|P$!$[m-!sX%2!t9/Q2C!-iT4Q1\Q2CO4SBpQBh!su/!#xN,!4@l$!29<5Bo!&e]%!0WQ$DQ3AO1SBqf1!#kCSFO2O6SBrO3!t,&Bp!ue/LO2O3SBs!y}&+031!zK$qQ6w!tD&t!tBTD!tB%uO3!sr&!sjVE!sj%vO3Q4B!sj&Bq!v&%p-0f0Q6GQ<Ji3h1ln10113h!3kh$!0#P&i3i1e!xs$iQ;rQBrf0O6Q<Jg04:4QBs!#y^$2!#?G+0!%L%%SQ3AQBq!3t-8Q!3t%-1O3O1Q!3s|-!$'@%!v~,OO2SBwO3!2>i?6QO!2Al'f1!vT+3QQ3Af3f2O3!v]T!-/[$!sp14f3!spV!0I+$3g04:SSBx!wQ$q!wQ+QBqf0f5f0!wJ213213h!wE&!tM%5f4!tMVNO2O6!x%$!uA$f4g04;0SBy!smG!sg%6O3Q!u/%!xG%!u/%3Af0f7f1!u/E6f5!u/VO!u/$!0V~%3Af6Q2=!y?+!#9v9OO4QBdO4!x#%3Af7!s[FP!s[+!#;-$3Af8!s]FQ!t:,4E!zW$!sYDR!sY&Q3A!wT&9Q!wOMSO6O3SBz!#5a+!#7n$AO2SB{!#7n%{!#5k%SB|!}7F2!}742!}73ZO2SB}!#5T9[O2SB~O3pB112SpB113`!#<_&!#94$!u\$8!u\NRO6!wO$BzQ4E!|8$!saLTO6QBq!v=3BO2SC!$q2$QC0!#9&&!v:D!x=FVO4SC1!x@$SC!vi4Q!s9$4QB~!v[:\O2SC3!v[3013hQ!x'G!toFU!z-&SC4!tl5!$:>$!xI$!$Hn$!t1&C1!$rQ%!/,<00!zx%!u#%!$r9&\fGO6!#=P5!sQ$B~O3!&Oq%S!#8g$!#NN$f:f!%K0&!s8%Bf9!s812R!#9C$2!#9M'!s@/f9f!#8<&!#9q$u!t+-hi3j2x!z=%j!'7i$f0O4n2002!#4T$01020141120!s7&00QBq!zi&0QBv!wv/Bm!#G7+!wa%uO1f0Q4c!zZ$v!%`?$212!1-m0BhO2SC5!$1V/BuO2SC6O2SC!$-O+C5O1SC8!$0x+C6O1SC9O2SC:O2SC;!$-P8C5QC!$-P&C8O2QC7QC:!$0xSC6QC9!sm'9!$0x+hO4SC<QC;!uL1oO2SC=!$0l+KO2SC>!uC,=O1SC?!$0l/!,ye$C@O2SCA!uB:=QC?!tS'?O2QC>QC@!$0lVK!tC,!$0l/K!$0l-?O4SCBQCA!$0lh!-L3&CCO1SC!$/E,C!$/E$CE!#c@%O!$0l1!1F9&!v{'wO2SC!0_v/C!0_v36IO2SC!0_v/C!0_vB!wI'!0_v/CHO!-G<~!-G<T!#7W+PO2SCI!#7W%I!#7W%!#c{FFO!,\8_!$m6h!/vz%CO2SCJ!#y9,SCK!#d0'CK!,[oPAQ!$l[-!t'$O!$_B&4!$_]'1!s?+!#bh4f!#oE&XO2Q1\fWO!,[q~!,[q~!,[qcO!-~}&3O3Q!#5:$!~l5CDQCE!|V3!$9i$CL!|V0LO!%Z{+P!~@2PO!-Re96!'z5$CM!sq0M!~L4JO2SCN!sK0N!~L5!%Zf~!%Zf~!%Zf+!&p+$CO!#o_1COp!%;J$O2!%Z\eGp+06R!%Z\477!%Z\?SO!%Z\W@w!$8g3!%ZZ&@v!%Z;%!-5oH!%Y#4Z!%VA1!%X&1!%W&-!sn/y!%W^:f=Q!%W#~!%W#3!&_&d!$pW@G!%VKY:GQCJO3SCP!$1pK!%V+\!/\f+!sS@CP!%V+Q!%X0,!%L|~!%L|0!s+$!%LsT!%LO$A7!#vU&f7!#:{,?Q23Q!$-s$!#3;$f8!sD$f!$-l-4O2Q!%I]~!%I]7!%IN,70p+073p+071!%IN774!#<h%e!%IN,77!025&Cfd!1YB$4p!$o^%!#s-$>p+06!#@d$p!#hz&Np+06O!%IH~!%IH\!#7q'!'HM$CQ!ul&TO2SC!2$_%CRQ1QQCQp+06c!#7{&!%IR~!%IR~!%IR=!#QS$!#yo&i3k2D!uJ%ki3l3_!1vk$3l!sE$ui3m5Hfil!#eA$m!#BJ>!#Bj/1!sF3i3n4Hgf'!t8$n!#rC2X!#rC&;!#rC5!&U?%!4_Y$Pp!4c&&Hp!4df&@f{fw!&^C$!&]p+p+01cf:f0f9Q4EQ1EQ2F!#Ac+8O!,@,%66!%=r$E!#|n+X!{b%!$xI%3hg04<>!tO%,!$z:'!sh1f8!-,&%AmQ10!sq-QA!0[,%67O1!1dg'!'r_268O!%KR$!%J\$8O1!3</$5!5+~$p!%J+&6O3SCSO1g04=W!s<-2!-Xv%1Q!2RQ$!$h++CT!s6,6O2SCUO2SCVQ1!-Ub'!$he+!tb&!$j@'1!$jB'!sI-!$j3%!#X/$GQ!2o>+!sn0CTO1SCW!$iP+CX!sE0VO1SCYO2SCZ!#d;$10Q!sI-1QQCW!sO$UO1SC[O2SC\O2SC]O3!$fO+!s]$O!$fT/!s9'4bQCXQC!1]B&CXO2QCZQC]!$fYa!#Bd%2Bf!$dM%!#vn$QCYQC\!$f_QCV!sZ$!#VEHCTQC!1`O&CWO2QCUQC[!s7'[!#V=$OBO<!%P#&i!$eSVBa!#V&$^O2SC!0V2%@k!#[D,^O1SC`O2SCaO2SCb!%Ou9iQ@k!$hX&kO2QC_QCa!#[DT^QC`!uY'`!#[D+]O4QCb!$e;:!+&3$Cc!#[M+@O2SCd!#[M+cO1SCe!#[M/!$aL$CfO2SC!2NG8QCcQCe!t\'eO2QCdQCf!#[MV@!tC,!#[M/@!#[M-4O4QCg!#[Jh=!#[J&!'=j-QCh!#P&,D!#P&1D!#P&;!#l-$Ci!sq0i!#P&3>O2SCj!sK0j!#[PB!wL&k!s\0k!#[Ph!t9&0p!#aN&l!t40l!t4$!#[uf!#6U?XO2O1SC!$xA%U!#6X,1QQCm!sR0V!${9'3!#\MF<O1!0G_K!'0<'c!'0<&!0+}S!&%r,7!-]o;!0^j9!-{bK!%y/~2Q!-TQ$75!%O-L!%sX,!s}AF!&$W+74QA!0$U4!#L`dQ!xX8AZQA[!zB%!#}$%8r!zQ/f4f5!0>F%1Qf4Q1Qf5!%Mu%3!#Kmdf!%6>6!{3$^!%6>&]!s=0`!s=$,!&Z@%cp!&T1%66!#J]%!#JK$!%6K~!%6K;i3o!1i>$6pB213o!s<$!#aM~!#aMA!vS%QCSO2g04?3!#DF1!1Wo'A!&p_1!sX$O2O3SCneQCn!%j'%AiQ!#F#-Yf0!%/r/7!wt%9O!/bf&Df!0mt1!#Eq+9p!%0D&O2!#v$+fKOGi3p2K!#J{$pi3q6Hrest!vn%qi3r5!s6$pB013!{A%u!x3Ci3s3Hw!sh%si3t3Hb!s3%ti3u3FR!s3%ui3v5Hinv!s5%vi3w4STK!'jU$wi3x3WM!s3%x!t??012Si3y3MI!sS%y!sSEz4ART!sT%z!uBBSi3{4PRES!tr${!s+%i3|3RT!vP%|i3}3HA!u:%!$O6$}i3~2B!'/}$~!s+${!t4'1!#NP9!sL$|!sL+1!sL9fw!/Wm'Si402F!s2$40!#O66!16k$!sR'12v!sR%1!sRE22v5!sR$2!sRE32v!z7$43!sRE42v3!sR$4!sRE52e7!sR$5!sRE62e!uR%6!sRE72e!uR%7!sRE82e!uR%8!sRE92e!uR%9!sRE:2e2!sR$:!sRE;2e1!sR$;!sRE<2v!s~%<!sRE=2v!s~%=!sRE>2v!s2$4>!sRC!z~2!}054?2m!wr%?!sr20!sr<!}|:pB013X!sl?213i!#h^$i4@5Hpo!#4s$4@!sg$|O8f2O?i4A3HwrpB214Ai4B4Elen!s4$Bi4C2Ho!sY$C!sY$u!tb?212Ti4D5Hoacc!s[$D!s[10!s[<E5Hbrng!s[$Ei4F5Hb!sj'F!sdEG2Hz!u#$Gi4H5HBtop!sa$H!tMHSi4I2HU!sX$Ii4J5HrngE!s5$J!sa?!x=%K5Hacc!sU%K!sUEL6Hhome!sV%L!sVEM4Hcl!sT%M!sTEN4HBfh!sT$N!sTEO4HB!#U>$4O!y\7!sT'!w'%P4Hbfs!w,$Pi4Q6Henvsp!s6$Qi4R4STKf!s4$!#bJ,4Ri4S4LOW'!s4$Si4T2MI!s2$Ti4U3STK!s3$U!s+%i4V3Hbd!t`$Vi4W3Hcf!s3$W!uCEX4Hcl!~/%X!sTEY5Hlive!sU$Y!ur?!sU%Z3Ht!yi%Z!sSE[5Hen!#36%[!|>+!vv9Si4\2LK!sR$\i4]2LV!s2$]!u9E^2CR!sR$^!taE_3VS!t_%_!sSE`3SP!sS%`!sSEa3FRS!sS$a!sSEb4ART'!sT$b!sTCpB013;!szEc4Hrok!sz$c!sTEd2Hm!sR$d!sREe3Her!sS$e!sSEf3Hg!zj%f!sSEg3Hf!t$%g!sSEh4Henv!sT$h!ydC!sZ$ui4i!}T$E!x4%i!t2?!zB%j3Lcs!sS$ji4k3Lc!vo%k!zDEl3L!}Z&l!sS?!t5%m3Lcw!sS$mi4n5Lcse!|d%n!t7Eo6Labo!}i&o!sVEp5Lmon!#:Z$p!sUEq6Ltran!u{%q!sVEr5Lrefl!sU$r!sUEs4Llo!#:n$s!sTEt4Lp!#:a%t!sTEu5Lpus!#8D$u!yfEv4Lown!sT$v!sTEw5Lper!|B%w!sUEx5Ls!xC'x!sUEy4Lst!z&%y!sTEz3Lmi!sS$z!{9E{3HA!v2%{i4|3LRT!s3$|!vnE}3LOW!sS$}!tbE~5USP1!#CW$~!sUD503SPHpB0150!sSE12LO!sR$1!sRE23LO!~]$5!#Ky'!#9i;532HK!sR$3i545Hsep!|6$54i554Hop!s|$55i564Ho!%0r$56i574Ho!%t#$57i584Ho!0\D$58i593Hi!yk$59i5:3Hb!~F$5:i5;2Hu!s2$;i5<3Hr!|B$5<i5=3Hba!s3$=i5>2H!sX%>i5?3Hk!sL%?i5@2H!y7$5@i5A2HA!s2$Ai5B3HFD!s3$Bi5C3HM'!s3$Ci5D2FR!s2$Di5E4Hi!#6;$5Ei5F2Hb!s2$Fi5G1Q!s1$Gi5H3act!s3$Hi5I1!y?$5Ii5J2!#51$5Ji5K2f!}u$5Ki5L1F!s1$Li5M2u!xj$5Mi5N2u5!s2$Ni5O2u4!s2$Oi5P2u!va%Pi5Q2b7!s2$Qi5R2b!sb%Ri5S2b!sb%Si5T2b!sb%Ti5U2b!sb%Ui5V2u!wC%Vi5W2u!wA%Wi5X2u!ww%Xi5Y3j5!s{%Yi5Z3w48!s3$Zi5[3w4!sM%[i5\3w3!sr%\i5]3w2!t?%]i5^3w!{4%5^i5_2j!sf%_i5`2j!se%`i5a3osz!s3$ai5b2!#4Y$5bi5c4lef!vi%ci5d3nx!s3%dpB0131i5e1!xT%ei5f4!#YJ&5fi5g3!#If%5g!sR$!s+$2Fi5h2!sK&hi5i3mo!xU%ii5j3P!xb&j!sR${i5k3lvs!s9$ki5l3cr!s3%lo").
Qed.

(** "unexpected end of file" (0x23e60): a literal the runtime keeps addressable (its ACC_LITS row), with one 0 byte
    of rodata after its NUL up to the next 8-aligned address (as PGzgetsOkA's). *)
Lemma grK_elit : ro_litA RT GRDA_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GRDA_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 Hart0. pose proof (af_acc_lits RT AF Σ0 m0 Hart0) as H. rewrite Forall_forall in H.
  apply (H (0x23e40, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma grK_emsg_ro : ro_bytes asegs GRDA_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_slack : ro_bytes asegs (GRDA_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GRDA_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma grK_emsg_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GRDA_EMSG msg_unexpected_eof.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#$iNp%1p%2p%3p%4p'2g0028S10g002[S11g0039S12Q!s%1g003^S13O1O1O1S14!s,%5O1S16O1S17O1g004CQ10Q11Q!sG'8O1pB1000g03=1g00GES19f0O2g0160g034gQ19f1g04?Rg00HRg0364g0000S1:g04@iS1;g0099S1<Q1:g00AWS1=g00=FS1>Q1:O1O3O3O1S1?O4S1@g02PSQ1:!sT%E`S1Ag00`7S1BQ1=f0O2Q1Bf0g00<CS1C!u\'6!uT'DO2O2i201cpB0120S1EQ1;O3S1Fg04BB!u$$Q!s_,!vF0<aS1G!s7'G!s%1!v4$!s$=S1HQ1?!tg$O]S1Ig00PDS1Jg00P^S1Kg00J@S1Lg009YS1M!uV%0NS1NO2g00Q5p,2RTp,2ΣO2O2S1Op,5fk_ofg00RFS1PO1O2S1Qg00SYS1R!s]$NGS1Sg00;fS1Tg00I`S1UQ1OO1S1VQ1U!sj'Q!se$1S1WO2S1XQ1UQ1R!sw%Yg00TkS1ZQ1N!w?$J!sD$Sg00UPS1[Q1QQ1Xg00V2S1\!sK$N!sQ'!wm&VXS1]!s\$!s%%Tg00W8S1^Q1OQ1Vg00W[S1_!sV$VO2!tc0Q1WQ!sA&!tj$`OBQ1R!to'!sA'!t}'O<p,4HfkEO4S1aQ1YQ1IQ1AQ1J!vL-X5S1bO1!ur12S1c!sP4YHS1d!sP6e!sP4Z[S1f!sP6g!sP$SQ1=p,5cr!sA$b!sA%h!sA6d!sA%i!sA6f!sA%j!sA'TQ1T!sz0!sl2!s5<!th&k!so+!t20!s]Cl!uq%Q1KQ1Kp,5lv!tN-!s3&!u<&m!s84n!s8,!su&o!sr%!s>,f!so6p!s]4qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2!u]'!{R-b!{R%z!yi&{!sI6d!sI%|!sI&}!sI6f!sI%~!sI%20!sI$!xC%!x-%!wq%!w-%l!w}/!sm%!vX,O1S21!s;0!tM%22O2S23Q!s-%4!sH0!}f%25O2S26!t$'U!vf0O1S27!sc&8Q!sQ%9O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2Bg00[nS2CQ1cQ1yQ1{Q2AQ!~h4Q1[!vz0Q1z!}N'z!~+7`O<Q2CQ1eQ1xQ1}Q2@!szBdO1Q1|!sz'|!sz?gQ1wQ20Q2?!szBfO1Q1~!sz'~!sz?hQ1vQ1hQ2>g00\WS2D!s:$hQ1_p-0Q1hO2g00=fS2E!s6%Q1hO3eO3!sd$iQ1uQ1iQ2=Q2D!s5$i!s_'iO2Q!sZ&iQ1i!sZ,jQ1tQ1jQ2<!sZ$j!s%$!sZ%j!sZ,jQ1j!sZ,kQ1sQ1kQ2;g00]=S2FQ1kO1!sB$lQ1rQ1lQ2:Q2FQ1l!s=&oQ1qQ26Q29!vK8Q1nQ24Q!#7{6Q!#7v0Q1^Q1mQ23!sSJ!{d0Q2!#7m&2!#3w$!{j,Q22!sA'!{+$GOB!sF4!s;1PO1Q25!s['!{Y$HO<!uU:pQ28!u$TfO1Q27!t0'7!u$6!t`82HO<O6!s$3p,4HresO4S2IQ!|~$][S2J!~E4K!#8\$!uH&LQ2J!#9`01S2M!sI&!#4<$NQ2J!#=~$2O!s?'VO2S2PQ!t,/!#4'%Q!t,'1O2S2R!t,0!sI&S!sl'zO2S2T!sl0!#3r%U!sl'7O2S2V!sI0!#5#%W!sI'!x=$X!t70!sl&Y!t7'~O2S2Z!u>$RO1!s<'!#@#'2[!sA$LQ1M!w{%!}<$^@!#A^12\O1S2]!se,2\!se%^!tK0!tn&_!sN'|O2S2`g00_OS2a!#D?&3!sL%b!s6$!#D/1!sB&cO1S2dO1S2e!s7%fO2S2gQ1B!un$bO2S2h!u|'fO2!s?%g00`SS2iQ2b!s<$S2jO2!#H,$S2k!s/'l!s^'!sl$mg00a0S2ng00aLS2o!sc%f1O3pB0000i212HapB0121S2pQ2mQ2n!si'!t-+pB1!sF$qQ2aQ!uQ%2eO1S2rO2S2sQ!t|,r!t|'Q!tw&!sH$t!tw,u!s/'v!t:&!tb&r!tb,!t\'w!t\1t!t\3xg00b0p,4addrg00:Yp,3ptrp,2DSp,2ISp,2g0O4O1S2y!wV$!s1$!z\${!s}'yO2!s1'z!s1'g00baQ2y!s9$!tE-!u/$|p,5HBf63!#B_,2B!wW$}Q1B!s3$!vZ$S2~O2S30Q1AQ2}Q2~!yO'HO2S31f0!s<%f7Q1_g00cAg00cg!x''O2Q2heS32O1S33Q2uf:Q!s3%4Q2kQ1>g00jcS35O1g0062S36Q!s3%1BKS37Q1:!s@$kmS38!s3'o9S39g00loS3:!s;'mZS3;g00n9S3<Q3<g00nYS3=g00o]S3>Q1:g010HS3?!|T$=O2S3@g010kS3AQ!s<&!uK$BO4g0125S3CO7g0137Q!t6&Q3!s]$Dg013Yf0f2!uk%>@S3Eg00CmS3FO2S3GQ2EQ3Eg014Kf0f2O2Q3FO3dg0157!tM%f1O3O4S3Hi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q31f0i257__arith!s<$5i267__sat68!s7$6i27!s7&6!s7$7i282H!zT%8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:1a!sb$:i2;!ss&4!s7$;i2<!s7&5!s7$<!t2'=!s=&7!s7$=!tZ'>5cstr9!s5$>i2?!s5$!tx%?i2@!s5$!sY%@i2A!s5$!u,%Ai2B!s5$!t6%Bi2C!s5$!tV%Ci2D!s5$3!s5$Di2E!s5$2!s5$Ei2F!s5$1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I5Hres!sC%Ii2J5HfkE!s5%Jg02g!#6X$TQ1HQ1Ug01@CS3IQ!s%dg01@bO1!s$OS3JO1S3KO2S3L!#4Q%1CQ16O1S3MO2S3N!~b&!t|%!#7i-!#8&&!sp'OO2S3PQ3NO2S3QQ1Z!#>V&SQ1:f0i2K1x!y@$!#=/$!sB$2FQ1S!yO%O1i2L1y!sH$L!sN&3LQ3PQ1\!#?K,!s%+T!s|$!sw'!s19T!sS'_!}j$3@d!s7%g03AGQ1T!tH&4O2i2M1m!s]$Mi2N1n!s1$N!uj$H!#Fo&HO2Q3KQ3Og03Ak!#A20!#A+$!tT9N!#Sx'f0O1O2!uS'JQ3O!sA&3OO2O<OBQ3NQ3!sV'3NO2O<Q!#TB$2IQ2BQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ2TQ2UQ2VQ2WQ2XQ2YQ!#>G,2[Q2]Q2^Q2_Q2`Q2gQ2lQ2pQ!#:`'3MO2!#:U+!s4$!#:U$3N!#:J'3R!s/%!#:G/3M!#:G2!#:D/!se,!#:D$Q2sQ2vQ2wQ2xQ2{Q!#94,!#8g-3Q!#8\&Q33Q2uQ34Q3Rf=Q32O1!#8=$Q35O1Q!#83%Q!#8-%Q!#8%%Q39!#6g+;Q3<!s%$=Q!#7c&D4!w#$B!#7S%!wE$3Q3Ag03QV!s8$!s>$2bO2Q17O3O4Q3CO7Q3DQ3H!~#$!~w%!#34$4!t~$!s1$5i2O!#4g$7!s7%O!s+$!#68%!#62$!#6,71!#6,+!sR$:!s+$;!s+$!#5j%!s+$!#5_'P!#5v%!#5a$P!t;->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!uS%I!s+$JO4!#4W-Q1LQ18Q1?O2O1O2!xI$eg04CRQ19Q1?Q1HQ!#:M+4Di!s=$HQ1?O3!#:R$O4O8Q1@eg04F:S3!~c%E!#3\&!#aV$2Q2cO1S3T!#3[$U!s,%VQ1<!sT$C!#a~02!#Du,3WO1S3XO1S3YO1S3Z!s<%[!sa-!t4-!sT%\O1S3]O1S3^!sT%_!t71!s%$2d!#5;+`!sF6!tz%!sF%a!sF&!so0!tz'3\!sO,b!so0!u^'c!se72Q!tl'd!s<-5O1S3e!sV3!ue+!sR+!sJ+!tX%!v5'f!vp33]!ti'g!s`3!s8+!vb,2Q3X!uC,h!v433Y!sA'i!tp-!#hk&S3jO3S3kO3S3lO3S3mO3S3nO3S3oO3S3pO3S3qO3S3rO3S3sO3S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3!#65~Q2q!#4vI1A!#6E&V!#6P$3VQ!#jn$S3~!#594!#5/Dg01BiS40!#548!#5K=Q3@g01CMS41!#5K&VO2S42!#51'!sc?42Q!s^+1DO2S4!#5i&!#5k>~!#5k&!s+$!#5ZD0!#5ZP!s+$!#5CkQ!#4>'3[Q3}!yV~!yVX[!yV&[!yV'44!yVWQ!yQY!xl,3[O2S45!yLI5Q41Q!yAG44!yA~!yAtS46!yD-_Q3|!yD~!yDX_!yD&_!yD+7!yD~!yD>_O2S48!yDI8!yDL7!yD~!yDv9!yD-`Q3{!yD~!yDX`!yD&`!yD+:!yD~!yD>`O2S4;!yDI;!yDL:!#9}~!#9}}aQ3z!yA~!yAXa!yA&a!yA+<!yA~!yA>aO2S4=!yAI=!yAL<!yA~!yA~3_Q3yQ!#3n/bQ3x!yS~!ySXb!yS&b!yS+>!yS~!yS>bO2S4?!ySI?!ySL>!yS~!yS~3cQ3w!yA~!yAXc!yA&c!yA+@!yA~!yA>cO2S4A!yAIA!yAL@!#3n~!#3n~Q3v!#3n0dQ3u!yS~!ySXd!yS&d!yS+B!yS~!yS>dO2S4C!ySIC!ySLB!#F|~!#F|tD!yD-eQ3t!yD~!yDXe!yD&e!yD+E!yD~!yD>eO2S4F!yDIF!yDLE!yD~!yDvG!#3t0s!#3t0[Q3rQ!#T+/dQ3qQ!yz3pQ!sn0fQ3o!z4~!z4X!$-E%3f!z4+H!z4~!z4>fO2S4I!z4II!z4LH!#;#~!#;#}gQ3n!yA~!yAXg!yA&g!yA+J!yA~!yA>gO2S4K!yAIK!yALJ!#4O~!#4OtL!#3q0m!#3q0gQ3lQ!sJ0hQ3k!yh~!yhXh!yh&h!yh+M!yh~!yh>hO2S4N!yhIN!yhLM!#4'~!#4'}iQ3j!yA~!yAXi!yA&i!yA+O!yA~!yA>iO2S4P!yAIP!yALO!#NG~!#NG~!#|<&Q49g02cA!s?%O2!$L^4!s$=Q1FeO4i2Q3Hmi!ue$Q!s+$Mo").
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
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#\j`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp'2p'3p'4p'5p'6p'7g000NS10g04F[f0O1g0000S11Q10g000mp,2RTO1g01I9S12p-0pB1000Q12p,2Stg0028S13g002[S14g0039S15Q!s%1g003^S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004CS1>Q13Q14Q18!s\%?O1!tJ%S1@g004ep,3ptrp,2DSp,2ISO3S1Ag0062S1BQ11O1Q!s-/?O1S1CQ11!s%%!sd%Q1C!s%$=!s%1!s85!s%Bg01IoQ!uv$<aS1D!um$!ue&EO1Q1=O2!uF':O1!vp$J[S1Fg00NGS1Gg00;fS1HQ1HfYp,5cr_ofg00X5S1IO1O2!s:-YHS1J!s:2RFS1KO1O2Q1GQ!sm%Z!sE-Z[S1L!sY/Q!sh1Q!sc%g00PDS1Mg00P^S1NQ1N!sm$lv!sJ$!tW'!s5&J!s51!tM&MQ!s^%[!s@,L!s^Eg00=fS1Og00>@S1Pp,2hbg00CmS1QO3S1Rg006RS1Sf^f]f\fYfXfWO6g02jIS1Tg00GES1UfYQ1Hg017gS1VQ1<p,2spO2S1Wg01TMS1X!zY1D!yv&!wq%YO1S1ZO1S1[O2S1\g02kWS1]p,4addrg00:YS1^!z83p,2g0O4O1S1_p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fPfOfNfMfLfKfJfIOFO4g01KPf]!yO$Laf^!s/$O:S1`!}Y$f`g01PFS1af_f^O2Q1Og01QPS1bg02llS1cg02n6S1dg01SgS1eQ1<g02o@O2S1fQ!s6$Q1\O2S1gp,2gpp,2tp!tO%!sD'_O2S1h!s4%g00<CS1i!va$!s%}!|R&jO1S1kO1S1lO1S1m!wy'!s$,S1n!s;5!s$62S1ofHfGfFfEfDfCfBfAf@!uX'Hp,2Bfg00K=S1pQ11fZO2S1qO2O2!sJ%fWO2S1r!s3&U!s='!z4$30UQ1_Q!v3&!u1$O2g0315S1sO2O2S1t!sU+!sP'9O1S1u!sD%v!sD'qO2Q!t3'Q1sO2S1w!s`4!{$%!v9$xO1S1yO1!sm%zf?f>f=f<OOf;Q1ff:g012US1{Q1=O1S1|f\g033SS1}Q1UO1O7O2f9O5Q1OQ1>!{E%O1g04H7S1~!s6%g04ICS20!{c3f\O4O2g01[PS2!#6U%fUO2O3!st$1fX!vu$!|O$fV!s|$JOS22g00@MS23!sv4]O4!u?$3g00DmS24!sn%g00?@S25Q!sY6^O4O1g00AWS26O3!s2$E`S27g00`7S28Q26f[O2Q1Gf[Q!sj9_!tE&!sK$\fZ!|S$Q11Q!xv%_O2!wA$!s3$`O2f]!uY,!s?,aO2f\O2p,4len0!u9$F;S29Q1Ufd!yr'HRS2:faO1O!uQ,I`S2;g00J@S2<Q1?faO2S2=!u@$J`S2>!sy&!t6&bO2!tM$!t$%f!zw'!sD&cO2O2fbO4Q1Gg00h=S2?!uf4fO4Q1HQ!s@5!#4|%S2@!su&e!t;$2g04K\S2AfgO1g01N2fG!s/$h?Q27Q1G!zR-!s%b!~k;5Q!~CJ!s$@S2Bp,2loO2S2C!u1%!s6$Q2>Q1W!u<$ZO1S2DO2S2EO2S2F!uW'H!sG$u!{U$i`S2GO2S2H!sD$!x6&baS2I!sL'S2JQ26O3S2K!sh&2>g01dLS2Lp,2RTp,2ΣO2S2Mg01k2S2NO2!tj+O!tD+!s9$g01lCO2Q!ta%PQ28!~i45Q1lO1S2Q!u_'RO2S2Sg00`SS2T!sP'!#6R$2UQ!#7d/E!v>,VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2Q27Q2CQ2]g01mSS2^Q1Ug01naS2_p,5nstepg01onS2`!#D[&9YS2aQ2aQ1A!#B{&O2S2bQ1!s-$cQ1Pg04M:Q2_!sY$Q2cO3S2dg04NDS2eg04NaS2fQ2>fefgO2S2gQ26!z[$O>S2hQ2fg04O\S2i!{X4kO4g04PhS2jO2!#7A$4R3S2k!t9'g00:9S2lQ!t_$Q2l!tu-g04S?S2m!s|5fgO5S2nfiO4Q2gO4O3g04TQS2og022OS2p!t-$O1!|w54gopsp,5gfuelftQ2nQ2gfiO:n010!s#$20000fmQ2c!ts%1FQ!w/$Q!w&,Q!v}&Q2bQ!uB+bg04UdS2q!t~42O4O3f1g04W9S2rf0O:i202c'pB0120i212s!s2%1i221x!s1$2S2sfIO:f0!xa%!xj$FQ2\!t\>cQ1PQ2dQ2eQ!ww%ifkO2S2t!ww$Q!wr$Q!wm6oO4Q!wh'!uG,cQ!w^9Q!wY6ofkO5S2ufmO4Q2tO4O3Q2oQ!wOLxQ2uQ2tfm!wO4qQ2sfM!u~%!uu%7Q2HQ2[!u~Omf!~>$v!u~Bs!u~dsfoO5S2wfqO4Q2v!u~T|Q2wQ2vfq!u~4uQ2sfQ!u~%!uu%7Q2KQ2Z!u~OqfsO2S2x!u~Bw!u~dwfsO5S2yfuO4Q2x!u~Sp+01AQ2yQ2xfu!v%4yQ2sfU!v%%!ux%7Q2OQ2Y!v%OufwO2S2z!v%B{!v%d{fwO5S2{fyO4Q2z!v%WEQ2{Q2zfy!v%4}Q2sfY!v%%!ux%7Q2PQ2X!v%Oyf{O2S2|!v%Ap+01@!v+c!sk$f{O5S2}f}O4Q2|!v/WIQ2}Q2|f}!v/3p+01BQ2sf]!v2%PQ2Xp,5Hlawsg023XQ1U!t5$!t3+Cl!#GP%p,3envp,5framep,6clientO8Q27g024j!sa83envO5S2~!sL%6?!sL?30!sL%7P!tR@O5!sM%8g!sp:4!sF%:9!uDKO7!sX%;P!sXCO6!sP%<b!u?>!sI%>3!sI<!tF+!st&?L!sN&!sH$!sB&3!sB%@d!sB=B=!sB=CU!sB=Dn!v5B!xK'6g02FF!u>D!sW,7!#Hh$!s$3S31O2S32!},O~p+01AO2S33!}0EE!}0gE!t@%5S34p+01CO4Q33!}6WNQ34Q33!sk%!}96GQ2sfb!}9%~Q32Q27Q30Q31!v>N!t'$!uq%2S35!vAEI!vAgI!t@%5S36!u?$O4Q35!vAWRQ36Q35!sk%!vA6KQ2sff!vA$!v8$p,4HresQ27Q1Mp,5fk!#a7&!s3,KO!y|$7!sK3J!sK68!sK3L!sK69!#M;&6!#bu+I!sA%:!sA6J!sA%;!sA6L!sA%<!#MX'Q1H!sz0!#d5;!#dD6S3=!#NI,!t2-!s]C>!ul%!#d?$!#du/!#d;1S3?!s84@!#dP1S3A!sr%!#e-/!s]4B!s]4CO2S3DO2S3!zz$FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3L!|'$7Q3K!|'RHp+01!sn$M!|'EN!|'gN!t@%5S3!s0$LO4Q3M!|'WWQ3NQ3M!sk%!|'6PQ2sfk!|'%!v8%7Q38Q3J!vARL!uq%2S3O!vAER!vAgR!t@%5S3P!u?$O4Q3O!vAW[Q3PQ3O!sk%!vA6TQ2sfo!vA%!v8%7Q39Q3I!vAR!tu$RO2S3Q!vAEV!vAgV!t@%5S3!vK$TO4Q3Q!vAW_Q3RQ3Q!sk%!vA6XQ2sfs!vA%!v8%7Q3:Q3H!vART!uq%2S3S!vAEZ!vAgZ!t@%5S3!tJ$XO4Q3S!vAWcQ3TQ3!sz$X!vA7\Q2sfw!vA%!v8%7Q3;Q3G!vARX!uq%2S3U!vAE^!vAg^!t@%5S3!yf$\O4Q3U!vAWgQ3VQ3U!sk%!vA6`Q2sf{!vA%!v8%7Q3<Q3F!vAR\!uq%2S3W!vAEb!vAgb!t@%5S3!we$`O4Q3W!vAWkQ3XQ3W!sk%!vA6dQ2sp+01@!vD%!v;%7Q3=Q3E!vDR`!ut%2S3Y!vDEf!vDgf!t@%5S3!}+$dO4Q3Y!vDWoQ3ZQ3Y!sk%!vD6h!vD&D!vD%!v;%7Q3>Q3D!vDRd!ut%2S3[!vDEj!vDgj!t@%5S3!{-$hO4Q3[!vDV23Q3\Q3[!sk%!vD6l!vD&H!vD%!v;%7Q3AQ3C!vDRh!ut%2S3]!vDEn!vDgn!t@%5S3^!uB$O4Q3]!vDW7Q3^Q3]!sk%!vD520!vD&L!vD%AQ3Cp+01IQ1Sp+028!sj$p+026!w:$p+022p+021!#T@%1WVS3!#l_$!t\+!#S'37cl_livep,9cl_frames!#pS$!t+$,1cp+024!t0$g01Z?S3`!uR57dblocksp,7i!s0%Q21Q1A!tb$O2S3aO6S3bQ1gp,2tp!#qC$@Q27!#T'+1cp,2sE!t<%,2m!s0$3p,2spQ1PQ1BQ2aQ11Q11O2S3cO1!$-J&99S3dQ3!x4$!$3J%2B!#wb'!#y&&2S3eO4g01XiS3fO3Q3fi232hbn01123!w>'S3g!#Y>&G`S3h!#V43!x=,!vd&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vF5!v|,Q1_Q3aOB!tL%HoS3!{&4Q3aO4Q!#un+2JES3j!zc622O4g02KRS3k!#X~&L`S3l!uC:6rd_eofQ3a!t^$!uy$Q1R!#Xa'!xv'5!wV$!vw05!$9q%!t2$N6S3m!yU-+023!tN$!u$$!x1+!wU$nO1S3og00Q5S3p!s[,O2Q!s5'!#wn%3q!sj,1Q!#x3&!sR&2M!sC,Cg01eZS3r!st1r!st1s!sW&!#y-%c;S3t!sH1up+029O2Q!s?'!sp%O2!#Q0%2<Q3cg00^@S3v!sH/S3wO2Q1N!sH%Q!sC'!s~'xO2S3yp+028!#~9$1fhS3z!wV'!yi$Q3xQ3wQ!|tP,2g0O2O6S3{Q3bO6!#]V8O2!#6ZQmp+01oO2S3!#g]D23!#6Ze23!t@%5S3}p+021O4Q3!#gcV2<Q3}Q3|!sk%!#6Z55!#6Z%!#p{$!#5|`9!|+'6!t$%!#5wR4O2O6!#5qI7!#5q'6!#5q$!#4^%Q!#4Y~!#4Y,!#9f$Q1_!u5,5O2S3~OB!tT$!#4a5~!#4a,Q!#4\85O4Q!#4W%Q!#4RD~!tW$!#4R;8!#4R>Q!#4M,:!uB$!#3D'3oQ!#45,:O2Q!#3~;:!#3~2Q!#3y,!s`$!#3j-Q!#3V$<!#3V0:!#3V2Q!#3Q,:O2S40!#3Q$!#37$;!sU$!#32540Q3{!z2K3~O6!~}?!z398!z3+7!z3~!z3=!#@x$!z306O2S41!z3<41!z3E6!z3O41!tW$!z3<9!z3K;!uB$!z3:;!z3?;!z3?;!z3:=!z31;!z3?;O2S42!z3/<!z3<2!z3N41!z3=!#:0P2!wL$3O2S4!#p]D27!#:0f!#@R%5S44p!#4X%4!#p]V2@Q44Q43!sk%!#:059!#:0%UO:f0!}=8:!}=+9!}=~!}==!zy$:!}=09O2S45!}==5!}=E9!}=P5!tW$!}=<<!}=K!yd$:!}=:>!}=?>!}=?>!}=:@!}=1>!}=?>O2S46!}=/?!}=<6!}=O5!}=?!y\~!y\1<!x0$!y\0:O2S47!y\=7!y\E:!y\P!~3$<!y\<=!y\K?!uB$!y\:?!y\??!y\??!y\:A!y\1?!y\??O2S48!y\/@!y\<8!y\O7!y\;!#7qQ!~$$7O2S49!#7qD;!#7qf!#<i%5S4:p!#4#%49!#7qVDQ4:Q49!sk%!#7q5=!#7q%!$6r$!|f~!|f/!vs$=!|f0<O2!|c<!sK+=O2S4;!|pE=!|pP!w2$?!|p<@!|pKB!uQ$!|p:B!|p?B!|p?B!|p:D!|p1B!|p?BO2S4<!|p/C!|p<<!|pO;!|p=!x9A>O2S4=!x9E>!x9P=!ww$!x9<A!x9KC!y%%!x99C!x9?C!x9?C!x9:E!x91C!x9?CO2S4>!x9/D!x9<>!x9O=!x99!#6%Q9p!#Hl&?!#6%D?!#6%f!#:w%5S4@p!~Z&4?!#6%VHQ4@Q4!su$=!#6%6A!#6%%!$Bi$!{C?@O2!{@EA!{@O!t%+AO2S4!s0$C!{M<D!{MKFp!~z$!{M9F!{M?F!{M?F!{M:H!{M1F!{M?FO2S4B!{M/G!{M<B!{MOA!{M;!wtAB!wtXBO2S4C!wZ$!wt<E!wtKG!xd%!wt9G!wt?G!wt?G!wt:I!wt1G!wt?GO2S4D!wt/H!wt<D!wtOC!wt7!#4AQ=p!#E:&E!#4ADC!#4Af!#95%5S4!|p$AO4Q4E!#4AVLQ4FQ4E!sk%!#4A5E!#4A%aO:f0!z~@D!z~XEO2S4!z6$G!z~<H!z~KJp!~6$!z~9J!z~?J!z~?J!z~:L!z~1J!z~?JO2S4H!z~/K!z~<H!z~OG!z~9!wJOFO2S4I!w0$!wJ<I!wJKK!x:%!wJ9K!wJ?K!wJ?K!wJ:M!wJ1K!wJ?KO2S4J!wJ/L!wJ<J!wJOI!wJ5!#3HQ!#<^%2S4K!#3HDG!#3Hf!#8:%5S4Lp!}>$4Q4K!#3HVPQ4LQ4!xe$E!#3H6I!#3H%e!#@c$!zTLHO2p!|G$!zQ;L!zQKN!sn%!zQ9N!zQ?N!zQ?N!zQ:P!zQ1N!zQ?NO2S4M!zQ/O!zQ<M!zQN!vd+IO2!z[7!vo8M!voKOp!|\$!vo9O!vo?O!vo?O!vo:Q!vo1O!vo?OO2S4N!vo/P!vo<N!voWJ!vo5!~JREp!#@^&!$MyD2K!~Jg!#7:%5S4Pp!y&$4Q4!$MyV2TQ4PQ4!xm$I!~J7M!~J&i!#>l$!yy5O!yyKRp!|+$!yy9R!yy?R!yy?R!yy:T!yy1R!yy?RO2S4Q!yy/S!yy<Q!yyWM!yy7!v<0!xD$O!v<:S!v<?S!v<?S!v<:U!v<1S!v<?SO2S4R!v</T!v<<R!v<WN!v<3!}5RIp!#>I&!$QRD2O!}5g!#6,%5S4!v@$MO4Q4!$QRV2XQ4TQ4!sz$M!}57Q!}5&m!#<Y$!yF,U!sD$!yF:V!yF?V!yF?V!yF:X!yF1V!yF?VO2S4U!yF/W!yF<U!yFWQ!yF5!u{6W!u{?W!u{?W!u{:Y!u{1W!u{?WO2S4V!u{/X!u{<V!u{WR!u{1!|ARMp!#<H&!$T7D2S!|Ag!}3&5S4X!x2%4Q4!$T7V2\Q4XQ4W!sk%!|A6U!|A%21!#R>&!y,1Y!y,?Z!y,?Z!y,:\!y,1Z!y,?ZO2S4Y!y,/[!y,<Y!y,WU!y,3!u\6[!u\?[!u\:]!u\1[!u\?[O2S4Z!u\/\!u\<Z!u\WV!u\/!{aRQp!#:r&!$V6D2W!{ag!zj$SO5S4\!wi%4Q4!$V6W`Q4\Q4[!sk%!{a6Y!{a&5!#Zy,!xf-]!xf?^!xf:`!xf1^!xf?^O2S4]!xf/_!xf<]!xfWY!xf1!u=6_!u=:a!u=1_!u=?_O2S4^!u=/`!u=<^!u=WZ!u=,!z{RUp!#9R&_!z{E[!z{g!z+$WO5S4`!wH%4Q4_!z{WdQ4`Q4_!sk%!z{6]!z{&9!z{+!xG0a!xG:d!xG1b!xG?bO2S4a!xG/c!xG<a!xGW]!xG/!tv1e!tv1c!tv?cO2S4b!tv/d!tv<b!tvW^!tv'!z=RYp!#8+&c!z=E_!z=g!yF$[O5S4d!w#%4Q4c!z=WhQ4dQ4c!sk%!z=6a!z=&=!z=%!x$-g!x$1e!x$?fO2S4e!x$/g!x$<e!x$Wa!x$,!tP9gO2S4f!tP/h!tP<f!tPWb!tP%!yPR]p!#6W&g!yPEc!yPg!xY$_O5S4h!vW%4Q4g!yPWlQ4hQ4g!sk%!yP6e!yP&A!yP%!wZ6i!wH$!wW+j!wW;!sY-jO2!wcWe!wc%fa!$ZRak!#Z}&!vZ$g!tVTf!$ZR:!tJ%!t&%i!t/$!t&TgO2O6S4i!t,17!#>M&=!s;$!%l]&2OAO2O3S4j!$eX$PSS4kQ2a!tA%!$jL$4lQ4lg02Q4S4mQ!$jH/!vP$g01\2S4n!sZ+f0!%f+$1]fS4o!s=14S4p!x7/mO2O3i242pnpB0124Q4iO3!t[%QKS4qQ3c!wS/1cO1!sf/lO2S4r!#;>$4qQ3n!wv1!sU%p!sU/O3!zC,4r!z7%!s4$!t53O2S4sQ2<Q4lQ4!zb$O!#YyZbp!#:C$S4t!~=Eh!~=g!zW$dO5S4u!z/%4Q4t!~=V31Q4uQ4t!sk%!~=6j!~=&F!$Q/$!{#/k!sF%!{#Si!|'5!z|$!zb$Q4k!wV$lQ!zJ%!yd030O2S4vO3!ya&!tHSj!|I%w!ye,!z:@oO2S4x!z:Lo!z:2x!z:%!yz,w!yz3!ujH1O2!ug\k!ug%y!ug?4v!uXK30!uX2v!uX3y!|R^f!|&%2S4z!|REl!|Rg!#AO$O5S4{!y4%4Q4!%YSV35Q4{Q4z!sk%!|R6n!|R&JO:f0!xbG4O2S4|!xe\n!xe%}!{NI33O2S4~!xtL3!xt2~!xt3}!{L4!ub?5!{F^o!u_$50!{F@|!uPL4!uP2|!uP250!{D\j!zt%2S51!{DD30!{Df3!z8$lO5S52!y&%4Q51!{DW9Q52Q51!sk%!{D532!{D&N!{D%!xZ?7O2S53!x][31O2O6!xZ?53!xZL7!xZ153!xZ2!tjS2!tj$!{]1!}/C8O2S54!u%L8!u%24!u%b3!u%/!{6Rn!zf%2S5!%YMD34!{6g4!t@%5S56!w6%4Q5!%YMV3=Q56Q55!sk%!{666!{6&R!{6%!x3C:!&'Z$!x0H;!x01!sl-!$q1$!x<_6!x<1!t^H<!t^<<!t^d7!t^,!yrQ32!yJ%2S57!yrE8!yrg8!t@%5S5!s0$6O4Q57!yrWAQ58Q57!sk%!yr6:!yr&V!yr+!whB>!wh<?!whd:!wh,p+01ap!#IN$3=!xo$!suT;!#IN3fAO8g02QdS59Q1U!s}$!&1+$1VQ1<Q1gO2S5:O4g00OAS5;Q11Q5:!s+$!sW'>!sp%0O4i251zpB0125f0Q1\g02RnO6!sQ,=!t&&\O4p+01g!uF'?!sn$!uFT=!uF5CO8g03=1S5<!tm'O2g00NcS5=!z'$MQ11!#^}$f0Q!&28,!u-%p+02!#nR-3CO2S5>fUO6!#_Z%5>!s\/g03>=!t8&@Q1\Q1]Q!&EDgp+03!zd%p+035p!#6^&3p!}6'!sI$0OFS5?!zo%5!w/,!tY%HQ1\Q2;g03?SQ5?O1O1O!%>W$g]S5@!#q7%1W!sP-1@CS5AQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%wg01@bS5BO1O1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5I!&=d'5J!s1,KO1!s$~!s$~!s$~!s$~!s$~!s$ZS5LO1S5MO2S5NO3S5O!#7B3DO2S5PO3S5Qg00TkS5R!#g&$!sP%O1Q11f0!&>T$!s9-!&F}$]=S5S!s<%f1f0O3S5TO1i261y!sX$6!s^'WQ1Wg00W[S5U!tN%O2Q5NQ5Pg00V2S5V!tC'!s%/H!tJ0!s19H!sS&!s~$g03@d!tl'3AGQ1H!tf$2S5WO4O2i271m!s`$7i281!#hg$8Q1\Q1\!sh%Q1\O2Q5MQ2Dg03AkQ10!t_,2;Q2;!tW;0!sg&2;f0O1!#>6%2Q5LQ2D!sA'DO2O<OBO<g00O]S5X!#Cf7EO2O2S5Y!#Ci_@!#Ci$S5ZO2S5!&Rk$Q2;Q5YO1S5\Q1HQ2;Q4sO1S5]!s?$ZO1S5^O2S5_O2S5`Q5R!ut'M!un$Gg00UPS5aQ5YQ5!vO'5!vO$[Q5_Q5V!sW$0!vS/g00VXS5b!v[&2;Q1Hg00W8S5cQ4sQ5]!sn']O2S5dQ5ZQ5^!s:'^O2OBO<f5O4Q5`Q!vO:F!vO%e!#sp'3GO2S5f!uk,eO1S5g!uk&3yO1S5hQ2;!sQ%1O2S5iO2S5j!uj5Q5aQ5eQ5g!ta'gO2Q5fQ5i!ue8Q!u`1Q5cQ3yQ5h!sd'hO2S5k!tF$!tN,!yP+!t^+!uk$LO4Q5jQ5XQ3CQ!&%N$2;!&e=01S5l!s;0J!s;%mO2S5n!s@0K!s@%oO2S5p!u^93BQ5n!uMJ!tV0Q5l!uW'lO2S5q!t_0Q5m!sD'!tf$rO!&%+0Q5o!sF'!tl$sO<S5tp+01BO4Q5p!ux$A!ux&!u{2I!uL%u!t%&v!s-&w!sq&x!u_:@Q5w!x-L?Q5v!v4TIO1Q5u!uN'uO2S5y!v45!v%0!s;8!v>'!v3$zp+01DO4Q5x!v3$9!{F%!&0v/O1S5{!s;0!xh&|O2S5}!v/8!sg0Q5{!u,'{O2!sm0Q5|!sA'!st$~O<S60!$}>$4Q5}!tc$8!tc3!zR%6!s[&62!tQBJO1Q6!{z'61!tQ7!tF$3p!%uB%62!tF$7!tF3!y2%64!tF&5!tFBIO1Q64!tF'4!tF<6p+01gO4Q65!#4?%!&2O$+03M!}T12S67!&1h268!&1h1!{>0+03MO!|T&69!{3%6:!{3%6;!{3968Q6:!{3K67Q69!{3K+03M!td/!#4T,MO!&r3/!~b'q!{6Op!$,t%6;!vf3!&6<0O2S6<!vf4=!vfBNO!}-&6>!vf&?!vf&@!vf:=Q6?!vfL<Q6>!vfNN!td/!vf-N!vf1!#3<&y!vfScO4Q6@!vf,2<Q3nQ3qO2S6A!&<i26Bg00SYS6C!vU+2;Q6AO1S6D!|<&E!s9$C!sV%F!vP:BQ6E!vPLAQ6!#A?&6D!|l9BQ6C!tF'!vE+!tT&O<p,4HfkEO4S6GQ6F!~S$LQ27Q65!s+$2Q27Q5}Q27Q!&?$$!&>k$!&>V$!&=k$!&=:$5xQ5pO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6Pg00[nS6Q!&8`%65Q6OQ66Q6Q!&5W%62Q6NQ63!s8$9Q3IQ5}Q6MQ60!s8$:Q3HQ3:Q6Lg00\WS6R!s:$:Q5Up-0Q3:O2Q1O!s1%Q3:O3eO!sq%;Q3GQ3;Q6KQ6R!s5$;!sZ';!sZ,;Q3;!sZ,<Q3FQ3<Q6J!sZ$<Q3<!sZ'<!sZ,<Q3<!sZ,=Q3EQ3=Q6IQ5SQ3=O1!s=$>Q3DQ3>Q6H!s=$>!s=&AQ3C!vd%Q5zQ5tO6!s$3!&E$%O4S6SQ!v^$][S6T!#FKYK!#FK%6UO!#_J$6!y-$U!~V$6Tp+03R!s@-!s6&!sB$!#D\4RO2O2S6V!sq0V!sU-1?!tB&S6W!sK0W!t>'!#4$/1S6X!sK&!#3f$Y!sI%!#<l/6Z!sI'!|l$[Q6T!}#&\!s?&6DO2S6]!t,0!#:`%^!sb'uO2S6_!t,0!sI&`!sl'4O2S6a!sl0!#>S$6b!sl'lO2S6c!sI0!#=9%d!sI'mO2S6e!t70!sl&f!sI'{O2S6g!u>$C!vD0!#3:%hQ6T!#H9$6i!sZ'hO2S6j!s}0!tH&k!u6'!sb$lQ6T!#Kb$6m!sb']O2S6ng00b0S6o!&q&'6p!sG&1W!#Ie%6!s?$!t_'!~7$q!$pg$!'2o%6rg00_OS6sQ!&o|%mO1S6tO2S6uQ28!s^$UO2S6v!td'tO2!s?'TQ2U!s7$S6wO2!sy'x!s/'y!tG'!sg$zg00a0S6{g00aLS6|!sc%f1O3pB0000i292HapB0129S6}Q6zQ6{!tD'wO2S6~!u2+129S70Q!u,%2VO2S71Q!tr+!$hn$!tr%W!tg+7!s/+3!t&&!tR%2V!tR,!tL&74!tL02WO2S75!tL16Q!vS,lO1S77O2S78!tT,77!vH2!sH%9!t_,:!s/';!t_077!t_5<!t_079O2S7=!t_1>Q6o!&ul&8O1S7?O2S7@!xw'_!xw+7?!y&,IQ1_!s7$S7AO2S7B!y507Cp,5HBf6!$S9'6p,2BfO2S7DQ28!s3$!wc%7EO2S7FQ27Q7DQ7EQ5Qf0!s1%f7Q5Ug00cAS7Gg00cg!y+'O2Q6veS7HO1S7IQ7:f:Q!s3%JQ72f=!s3&KQ6xp,3HbEp+03DO1Q27!vx%!t\+L!s9&3e!t]&MQ27!$y_0,2s!%@B6S7NQ27g00dH!$Fa%!#{,-!sW56S7O!sW%ec!%Vt$mE!sG04S7P!sG%fl!#6h$,2Σ!sI3QQ!#?T%@!s;'2g00iPS7RO2S7SO2S7TO2S7UO2S7!{H$!zD$XO2S7Y!#VL$=FS7Zg00jcS7[!'=C$7[O1g00kOS7\Q11f1O2S7]g00kmS7^Q11!sE$o9S7_g00loS7`!s;'mZS7ag00n9S7bQ7bg00nYS7cg00o]S7d!tB$11RS7eQ11Q16O2S7fg01E;S7gg01D4S7hQ11Q!s+&fg010HS7i!sU$[O2O3Q!s3%2DO2S7jO3O4g0125S7kO7g0137Q!t^&Q7cO2S7lg013Yf0f2Q5UQ1PQ1QO!#_b$Pg014Kf0f2O2Q1QO3dg0157!t+$6f1O3O4S7mi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!}+$=!u,$OQ11f0!#Gu$f0!u=$!#]S$3!}-$=f0Q1WO1i2>7__arith!sq$>i2?!zo$B212?i2@7__sat70!s7$@i2A!s7%68!s7$Ai2B!s7&6!s7$Bi2C2H!~]%Ci2D1H!s1$D!#`R$n20!#|D$1012!#|M%i2E1a!sb$Ei2F!ss&4!s7$Fi2G!s7&5!s7$G!t2'H!s=&7!s7$H!tZ'I!s=&9!s7$I!u&'J!u;&1!s7$Ji2K6cstr1!t4%Ki2L!s6%3!s6$Li2M!s6%2!s6$Mi2N!s6%!sf%Ni2O!s6%!v3%Oi2P5cstr!tD%Pi2Q!s5$!v@%Qi2R!s5$!ty%Ri2S!s5$!vM%Si2T!s5$!uV%Ti2U!s5$!th%Ui2V!s5$!tg%Vi2W!s5$!tf%Wi2X!s5$!te%Xi2Y!s5$!td%Yi2Z4cstr!s4$Zi2[5Hres!sC%[i2\5HfkE!s5%\i2]3Hb!s3%]!s+%i2^3Hf!tG%^!s+/i2_3Hl!sR%_!s+%i2`3LV!s9%`i2a4Hbd!s4%aO4Q5OQ!#|N$5N!s+$!#z#&CQ1\f0O4!y7$5f1Q1Wf0!#~Q-BQ1\Q1WO4!#6B'2[O1Q7YQ27Q7LQ7X!$,rQ!s'$@O2S7n!$,rDD!$,rfD!t@%5S7o!uH$O4Q7n!$,rVMQ7oQ7n!sk%!$,r5F!$,r%!&jS$!v;&7Q7MQ7W!vDRB!ut%2S7p!vDEH!vDgH!t@%5S7q!uB$O4Q7p!vDWQQ7qQ7p!sk%!vD6J!vD&!&jV$!v;&7Q7NQ7V!vDRF!ut%2S7r!vDEL!vDgL!t@%5S7s!uB$O4Q7r!vDWUQ7sQ7r!sk%!vD6N!vD&j!vD%!v;%7Q7OQ7U!vDRJ!ut%2S7!$XjD3P!vDgP!t@%5S7u!uB$O4Q7!$XjWYQ7uQ7t!sk%!vD6R!vD&n!vD%!v;%7Q7PQ7T!vDRN!ut%2S7v!vDET!vDgT!t@%5S7w!uB$O4Q7v!vDW]Q7wQ7v!sk%!vD6V!vD%32!vD%!v;%7Q7QQ7S!vDRR!ut%2S7x!vDEX!vDgX!t@%5S7y!uB$O4Q7!'3RV3aQ7yQ7x!sk%!vD6Z!vD&6!vD%QQ7Sg04X!wl$]p+03\p+0!&XC$Op+01GO5g00EFS7zQ!#`;$!s/~!s/ACQ1C!s/?27Q1T!#=g%nQ1_g04Z3S7{!'NR8p+03mO4S7|O1fAg04[FS7}Q7|O1Q3kg04\RS7~!s\:!$md&!$h|+!xL%g04]]S80!s]:!$iF$4^jS81!sI:g04`7S82!sE:f@f?g04aDS83!sh=bSS84!sh;8g04c`S85!sG;>f7f6g04dnS86!t3=f<S87!sj;5f=!|=:mO4S88g04gMS89!{86addr!sO%5g040RS8:Q1?Q5Ef3O3S8;Q!s6'g036QS8<!s4$Jf3O!sF$=f2OJO4!x|3H!y#%h[O2S8>g04ilS8?f<g04k9S8@!tQ,g04lES8A!x2<f:f;f4f9f1f0O8!t9$g04mRS8B!uE?f@f?fA!'Y2$f;f8f7f6f5f4OA!sg%naS8CQ1U!sj;!#cz5!uR$!t',<O<!sq%omS8D!sq8!&'jO!vX$8>!t/%:f9O?!t,$51<S8Eg052NS8F!t}RmO7S8G!#WF$4kQ3cQ3c!#WR'Q4n!~N%f0O3!#[a$4o!s8,S8HQ6wO2O2i2b2ivpB012bS8IQ8!%d#+11Q1_!}V'!'d}5!x4&1!sW$g045iS8J!sL:!sy$MQ5K!#fg$f3O2O2S8K!t9+f8g053YS8L!yD<!sR,7g01^CS8M!sRF6g054eS8N!sR=!sO%=g0562S8O!sO<!$TZ&!s$5i2c2p!$3A$cO2i2d2p!#U-$dO2i2e4pad!s6%eO2i2f4pad!#Su$fO2i2g2ao!s4$gO2i2h3rst!s5$hO2i2i4pa!s6&iO2i2j3eof!s5$jO2i2k3how!s5$kO2i2l2t!sq%lO2i2m2ti!s4$mO2i2n2n!sB%nO2i2o2n!sB%oO2i2p4skip!s6$pO2i2q5star!tE%qO2i2r4out!sG%rO2i2s3in!s5%sO2i2t3nx!sT%tO2!#:n~!#:n7!#;$`oQ1_Q!#:{>nO4S8PO1fAQ7}Q8PO1Q3kQ!#:q8n!#:q<Q!#:l8n!#:l$Q!#:g8nO4Q!#:b8n!#:b$Q8!u&;Q!#:X8nO4f8Q!#:S8n!#:S&Q!#:N8!s|$7!s`;!#:I<!s^$!#:A>nO5Q8;Q!#9j7oQ8>Q8?f<Q!#9S-Q!#9N8n!#9N9Q!#9I?n!#9I?Q!#9DVo!s~,!#9D$Q!#9?io!#9?%n!#9?'Q8EQ!#95SnO7S8Q!#95-8IQ8Q!#8LNn!#8L'Q!#8G8n!wA&!#85-Q!#808n!#801Q!#8'8!sM26Q!#7~8n!#7~-Q!#7y8n!#7y@pB!#7s$!s-$d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&!$\V&p!s-&q!s-&r!s-&s!s-&t!#N5QWp+03YO2S8R!#N5D]!#N5f]!t@%5S8!s5$[O4Q8R!#N5VfQ8SQ8R!sk%!#N55_!#N5%;!%9t$!#9Z~!#9Zl41!#9ZA40O4S8T!#9Z'T!#9Z=40!#9ZR40!#9Z>40!#9Z:40!#9Z>!s^%4!s^;!#9Z9!sB$!#9Z=!s|%7!s`;!#9Z;!s^%!#9Z=40!#9Z<41!#9ZM!vl%!#9ZR40!#9Zs41!s~,!#9Zo!v,$!t&%!#9Z^40O7S8U!#9Z2U!#9ZM!w2$!#9Z>!xe$!#9ZH!w~%!#9ZC!sM3!#9Z9!sM&!#9Z?!}-&!#9Z~!#9Zg!#69~!#697!#6BW2!#6BB1O4S8VO1fBQ7}Q8V!#6B>1!#6BS1!#6B?1!#6B;1!#6B?1!#6B;1!#6B=1!#6BA1!#6B;1!#6B?!v`$W!#6E@1!#6E=2!#6EN1!#6EW1f@f?fB!#6En2!s~,!#6Ep2!#6E%1!#6E`1O7S8X!#6E2X!#6EN1!#6EB1!#6EL1!#6EH1!#6EH1!#6EE1!#6E~!#6Ej!#HqQ[!#HI$2S8!'K{D!'==$!#Hqba!t@%5S8Zp+03_O4Q8!'K{V3jQ8ZQ8Y!sk%!#Hq5c!#Hq%?!#Hq~!#Hq>!#9LN4!#9LB3O4S8[O1fDQ7}Q8[!#9L>3!#9LS3!#9L?3!#9L;3!#9L?3!#9L;3!#9L=3!#9LA3!#9L;3!#9L?3!#HhB3!#9I=4!#9IN3!#9IW3f@f?fD!#9In4!s~,!#9Ip4!#9I%3!#9I`3O7S8\!#9I2\!#9IN3!#9IB3!#9IL3!#9IH3!#9IH3!#9IE3!#9I~!#9Id!#61~!#61c5!#61B4O4S8]O1fEQ7}Q8]!#61>4!#61S4!#61?4!#61;4O4fA!#61;4!#61;4!#61=4!#61A4!#61;4!#61?4!#61B4!#61=5!#61N4!#61W!vh$fE!#61n5!s~,!#61p5!#61%4!#61`4O7S8^!#612^!#61N4!#61B4!#61L4!#61H4!#61H4!#61E4!#61~!#61b!#HLQ_!#G|$2S8!&2vD3e!#HLfe!t@%5S8`p+03cO4Q8!&2vV3nQ8`Q8!u7$c!#HL6g!#HL%C!#HL~!#HL5!#98N7!#98B6O4S8aO1fGQ7}Q8a!#98>6!#98S6!#98?6!#98;6O4fC!#98;6!#98;6!#98=6!#98A6!#98;6!#98?6!#98B6!#98=7!#98N6!#98W6fCf?fG!#98n7!s~,!#98p7!#98%6!#98`6O7S8b!#982b!#98N6!#98B6!#98L6!#98H6!#98H6!#98E6!#98~!#98\!#5x~!#5xZ8!#5xB7O4S8cO1fHQ7}Q8c!#5x>7!#5xS7!#5x?7!#5x;7O4fDf@!#5x97!#5x;7!#5x=7!#5xA7!#5x;7!#5x?7!#5xB7!#5x=8!#5xN7!#5xW7fDf@fH!#5xn8!s~,!#5xp8!#5x%7!#5x`7O7S8d!#5x2d!#5xN7!#5xB7!#5xL7!#5xH7!#5xH7!#5xE7!#5x~!#5xZ!#H&Qc!#GZ$2S8e!#H&Di!#H&fi!t@%5S8fp+03gO4Q8e!#H&U42Q8fQ8e!sk%!#H&5k!#H&%G!#H&~!#H&+!#9#N:!#9#B9O4S8gO1fJQ7}Q8g!#9#>9!#9#S9!#9#?9!#9#;9O4fFfB!#9#99!#9#;9!#9#=9!#9#A9!#9#;9!#9#?!v`$h!#9&@9!#9&=:!#9&N9!#9&W9fFfBfJ!#9&n:!s~,!#9&p:!#9&%9!#9&`9O7S8i!#9&2i!#9&N9!#9&B9!#9&L9!#9&H9!#9&H9!#9&E9!#9&~!#9&T!#5j~!#5jQ;!#5jB:O4S8jO1fKQ7}Q8j!#5j>:!#5jS:!#5j?:!#5j;:O4fGfC!#5j9:!#5j;:!#5j=:O4f?!#5j=:!#5j;:!#5j?:!#GkB:!#5g=;!#5gN:!#5gW:fGfCfKf?!#5gl;!s~,!#5gp;!#5g%:!#5g`:O7S8k!#5g2k!#5gN:!#5gB:!#5gL:!#5gH:!#5gH:!#5gE:!#5g~!#5gR!#GcQg!#G;$2S8l!#Gc-88!#GLdm!t%%5S8!s0$kO4Q8l!#GLV6Q8mQ8l!sk%!#GL5o!#GL%K!#GL~!#8WO=!#8WB<O4S8nO1fMQ7}Q8n!#8W><!#8WS<!#8W?<!#8W;<O4fIfE!#8W9<!#8W;<!#8W=<O4fA!#8W=<!#8W;<!#8W?<!#8WB<!#8W==!#8WN<!#8WW<fIfEfMfA!#8Wl=!s~,!#8Wp=!#8W%<!#8W`<O7S8o!#8W2o!#8WN<!#8WB<!#8WL<!#8WH<!#8WH<!#8WE<!#8W~!#8WL!#5V~!#5VH>!#5VB=O4S8pO1fNQ7}Q8p!#5V>=!#5VS=!#5V?=!#5V;=O4fJfF!#5V9=!#5V;=!#5V==O4fB!#5V==!#5V;=O4f5f>!#5V9!v`$q!#5Y@=!#5Y=>!#5YN=!#5YW=fJfFfNfBf>!#5Yj>!s~,!#5Yp>!#5Y%=!#5Y`=O7S8r!#5Y2r!#5YN=!#5YB=!#5YL=!#5YH=!#5YH=!#5Y,>!#5Y9=!#5Y~!#5YJ!#G&Qkp+03mO2S8s!#G&/W!#G&c41!t%%5S8!${R$O4Q8s!#G&V:Q8tQ8s!sk%!#G&443!#G&%O!#G&v!#8IN@!#8IB?O4S8uO1fPQ7}Q8u!#8I>?!#8IS?!#8I??!#8I;?O4fLfH!#8I9?!#8I;?!#8I=?O4fD!#8I=?!#8I;?O4f5f@!#8I9?!#FyB?!#8F=@!#8FN?!#8FW?fLfHfP!#xE$!#8Fh@!s~,!#8Fp@!#8F%?!#8F`?O7S8v!#8F2v!#8FN?!#8FB?!#8FL?!#8FH?!#8FH?!#8F,@!#8F9?!#8F~!#8FD!#5E~!#5E?A!#5EB@O4S8wO1fQQ7}Q8w!#5E>@!#5ES@!#5E?@!#5E;@O4fMfI!#5E9@!#5E;@!#5E=@O4fE!#5E=@!#5E;@O4f5fA!#5E9@!#5EB@!#5E=A!#5E%=!#5EF@!#5EW@fMfIfQfEfAf=!#5EhA!s~,=!#5EoA!#5E%@!#5E`@O7S8x!#5E2x!#5EN@!#5EB@!#5EL@!#5EH@!#5EH@!#5E,A!#5E9@!#5E~!#5EB!#F]Qop+041O2S8y!$/FC!+i$$!#Ftb5!t@%5S8zp!$jn&y!#FtV>Q8zQ8y!sk%!#Ft57!#Ft%S!#Ftm!#8LNC!#8LBBO4S8{O1fSQ7}Q8{!#8L>B!#8LSB!#8L?B!#8L;BO4fOfK!#8L9B!#8L;B!#8L=BO4fG!#8L=B!#8L;BO4f5fC!zO:B!#8LBB!#8L=C!#8L%?!#8LFB!#8LWBfOfKfSfGfCf?!#8LhC!s~,?!#8LoC!#8L%B!#8L`BO7S8|!#8L2|!#8LNB!#8LBB!#8LLB!#8LHB!#8LHB!#8L,C!#8L9B!#8L~!#8L<!#54~!#546D!#54BCO4S8}O1fTQ7}Q8}!#54>C!#54SC!#54?C!#54;CO4fPfL!#549C!#54;C!#54=CO4fH!#54=C!#54;CO4f5fD!#549C!#54BC!#54=D!#54%@!#54FC!#54%<!#54OCfPfLfTfH!#T{%!#54eD!s~,@!#54oD!#54%C!#54`CO7S8~!#542~!#54NC!#54BC!#54LC!#54HC!#54HC!#54,D!#549C!#54~!#54:!#FRP43p+045O2S90!#f1/h!#F;d9!t%%5S91p!$T,%90!#F;VBQ91Q9!#E~$!#F;6;!#F;%W!#F;d!#7|NF!#7|BEO4S92O1fVQ7}Q92!#7|>E!#7|SE!#7|?E!#7|;EO4fRfN!#7|9E!#7|;E!#7|=EO4fJ!#7|=E!#7|;EO4f5fF!#7|9!v`$3!#8#@E!#8#=F!#8#%B!#8#FE!#8#%>!#8#OEfRfNfVfJfFfBf>!#8#fF!s~,B!#8#oF!#8#%E!#8#`EO7S94!#8#194!#8#NE!#8#BE!#8#LE!#8#HE!#8#HE!#8#,F!#8#9E!#8#~!#8#4!#4~~!#4~,G!#4~BFO4S95O1fWQ7}Q95!#4~>F!#4~SF!#4~?F!#4~;FO4fSfO!#4~9F!#4~;F!#4~=FO4fK!#4~=F!#4~;FO4f5fG!#4~9F!#E|BF!#4{=G!#4{%C!#4{F!vl$f;f?!#4{OFfSfOfWfK!#T4%!#4{eG!s~,C!#4{oG!#4{%Ff;!#4{^FO7S96!#4{26!#4{NF!#4{BF!#4{LF!#4{HF!#4{HF!#4{,G!#4{9F!#4{~!#4{2!#EtQ7p+049O2S9!'`n/8q!#Etd=!t%%5S98p+04;O4Q9!'`WV4FQ98Q9!tx$;!#Et6?!#Et%[!#Et[!#7kNI!#7kBHO4S99O1fYQ7}Q99!#7k>H!#7kSH!#7k?H!#7k;HO4fUfQ!#7k9H!#7k;H!#7k=HO4fM!#7k=H!#7k;HO4f5fI!#7k9H!#7kBH!#7k=I!#7k%E!#7kF!vl$f=fA!#7kOHfUfQfYfMfIfEfA!#7kfI!s~,E!#7koI!#7k%Hf=!#7k^HO7S9:!#7k2:!#7kNH!#7kBH!#7kLH!#7kHH!#7kHH!#7k,I!#7k9H!#7k~!#7k+!#4j~04J!#4jBIO4S9;O1fZQ7}Q9;!#4j>I!#4jSI!#4j?I!#4j;IO4fVfR!#4j9I!#4j;I!#4j=IO4fN!#4j=I!#4j;IO4f5fJ!#4j9!v`$<!#4m@I!#4m=J!#4m%F!#4mF!vo$f>fBf4f:!#4mKIfVfRfZfN!#SY%!#4meJ!s~,F!#4moJ!#4m%If>f:!#4m\IO7S9=!#4m2=!#4mNI!#4mBI!#4mLI!#4mHI!#4mHI!#4m,J!#4m9I!#4m~!#4m&!#ERQ;p+04=O2S9>!$'tDAO!$'teA!t@%5S9?p!$?M%9>!#EiVJQ9?Q9!$B,$!#Ei6C!#Ei%_!#EiR!#7tNL!#7tBKO4S9@O1f\Q7}Q9@!#7t>K!#7tSK!#7t?K!#7t;KO4fXfT!#7t9K!#7t;K!#7t=KO4fP!#7t=K!#7t;KO4f5fL!z4:K!#E`BK!#7q=L!#7q%H!#7qF!vl$f@fDf4f<!#7qKKfXfTf\fPfLfHfD!#7qfL!s~,H!#7qoL!#7q%Kf@f<!#7q\KO7S9A!#7q2A!#7qNK!#7qBK!#7qLK!#7qHK!#7qHK!#7q,L!#7q9K!#7q~!#EXM!#4YNM!#4YBLO4S9BO1f]Q7}Q9B!#4Y>L!#4YSL!#4Y?L!#4Y;LO4fYfU!#4Y9L!#4Y;LO4f9!#4Y9LO4fQ!#4Y=L!#4Y;LO4f5fM!#4Y9L!#4YBL!#4Y=M!#4Y%I!#4YF!vl$fAfEf4f=!#4YKLfYfUf]fQ!#S=%9!#4YdM!s~,I!#4YoM!#4Y%LfAf=!#4Y\LO7S9C!#4Y2C!#4YNL!#4YBL!#4Y49!#4Y9L!#4YHL!#4YHL!#4Y,M!#4Y9L!#4Y~!#EDQ?p+04AO2S9D!#ED-93!#E,dE!t%%5S9!s0$CO4Q9D!#E,VNQ9EQ9!$3=$!#E,6G!#E,%c!#E,I!#7INO!#7IBNO4S9FO1f_Q7}Q9F!#7I>N!#7ISN!#7I?N!#7I;NO4f[fW!#7I9N!#7I;NO4f;!#7I9NO4fS!#7I=N!#7I;NO4f5fO!#7I9N!#7IBN!#7I=O!#7I%K!#7IF!vl$fCfGf4f?!#7IKNf[fWf_fSfOfKfGf;!#7IdO!s~,K!#7IoO!#7I%NfCf?!#7I\NO7S9G!#7I2!'%`N!w2$!#7I?N!#7I4;!#7I9N!#7IHN!#7IHN!#7I,O!#7I9N!#7Ix!#4HnP!#4HBOO4S9HO1f`Q7}Q9H!#4H>O!#4HSO!#4H?O!#4H;OO4f\fX!#4H9O!#4H;OO4f<!#4H9OO4fTf8!#4H;O!#4H;OO4f5fP!#4H9O!#4HBO!#4H=P!#4H%L!#4HF!vl$fDfHf4f@!#4HKOf\fXf`fT!#RH%<f8!#4HbP!s~,L!#4HoP!#4H%OfDf@!#4H\OO7S9I!#4H2I!#4HNO!#4HBO!#4H4<!#4H9O!#3y08!#4H9O!#4HHO!#4H,P!#4H9O!#4Hv!#DcQCp+04EO2S9J!#Dc/<!#DcdI!t%%5S9Kp+04GO4Q9J!#DcVRQ9KQ9J!sk%!#Dc5K!#Dc%g!#Dc@!#78NR!#78BQO4S9LO1fbQ7}Q9L!#78>Q!#78SQ!#78?Q!#78;QO4f^fZ!#789Q!#78;QO4f>!#789QO4fVf:!#78;Q!#78;QO4f5fR!#789!v`$M!#7;@Q!#7;=R!#7;%N!#7;F!vo$fFfJf4fB!#7;KQf^fZfbfVfRfNfJf>f:!#7;bR!s~,N!#7;oR!#7;%QfFfB!#7;\QO7S9N!#7;2N!#7;NQ!#7;BQ!#7;4>!#7;9Q!#6l0:!#7;9Q!#7;HQ!#7;,R!#7;9Q!#7;p!#4:eS!#4:BRO4S9OO1fcQ7}Q9O!#4:>R!#4:SR!#4:?R!#4:;RO4f_f[!#4:9R!#4:;RO4f?!#4:9RO4fWf;f7!#4:9R!#4:;RO4f5fS!#4:9R!#DLBR!#47=S!#47%O!#47F!vl$fGfKf4fC!#47KRf_f[fcfW!#Qp%?f;f7!#47`S!s~,O!#47oS!#47%RfGfC!#47\RO7S9P!#472P!#47NR!#47BR!#474?!#479R!#3h0;!#479!sM27!#479R!#47,S!#479R!#47n!#DDQGp+04IO2S9!/RCD4MO!$$GeM!t@%5S9Rp!#tN%9!/RCV4VQ9RQ9Q!sk%!#D[5O!#D[%k!#D[7!#7>NU!#7>BTO4S9SO1feQ7}Q9S!#7>>T!#7>ST!#7>?T!#7>;TO4faf]!#7>9T!#7>;TO4fA!#7>9TO4fYf=f9!#7>9T!#7>;TO4f5fU!yq:T!#7>BT!#7>=U!#7>%Q!#7>F!vl$fIfMf4fE!#7>KTfaf]fefYfUfQ!%lO%9!#7>`U!s~,Q!#7>oU!#7>%TfIfE!#7>\TO7S9T!#7>2T!#7>NT!#7>BT!#7>4A!#7>9T!#6o0=!#7>9!sM29!#7>9T!#7>,U!#7>9T!#7>h!#3~\V!#3~BUO4S9UO1ffQ7}Q9U!#3~>U!#3~SU!#3~?U!#3~;UO4fbf^!#3~9U!#3~;UO4fB!#3~9UO4fZf>f:!#3~9U!#3~;UO4f6fV!#3~9!v`$V!#4%@U!#4%=V!#4%%R!#4%F!vo$fJfNf4fF!#4%KUfbf^fffZ!#QT%B!#QT%!#4%]V!s~,R!#4%oV!#4%%UfJfF!#4%\UO7S9W!#4%2W!#4%NU!#4%BU!#4%4B!#4%9U!#3Z0>!#4%9!sM2:!#4%9U!#4%,V!#4%9U!#4%f!#D9QKp+04MO2S9X!#aW/M!#CzdQ!t%%5S9Yp!#f&%9X!#CzVZQ9YQ9X!sk%!#Cz5S!#Cz%o!#Cz-!#6qNX!#6qBWO4S9ZO1fhQ7}Q9Z!#6q>W!#6qSW!#6q?W!#6q;WO4fdf`!#6q9W!#6q;WO4fD!#6q9WO4f\f@f<!#6q9W!#6q;WO4f8fX!#6q9W!#CqBW!#6n=X!#6n%T!#6nF!vl$fLfPf4fH!#6nKWfdf`fhf\fXfT!%iG'8!#6n^X!s~,T!#6noX!#6n%WfLfH!#6n\WO7S9[!#6n2[!#6nNW!#6nBW!#6n4D!#6n9W!#6G0@!#6n9!sM2<!#6n9W!#6n,X!#6n9W!#6n`!#3mSY!#3mBXO4S9\O1fiQ7}Q9\!#3m>X!#3mSX!#3m?X!#3m;XO4fefa!#3m9X!#3m;XO4fE!#3m9XO4f]fAf=!#3m9X!#3m;XO4f9fY!#3m9X!#3mBX!#3m=Y!#3m%U!#3mF!vl$fMfQf5fI!#3mKXfefafif]!#Pb%E!#Pb&!#3m\Y!s~,U!#3moY!#3m%XfMfI!#3m\XO7S9]!#3m2]!#3mNX!#3mBX!#3m4E!#3m9X!#3F0A!#3m9!sM2=!#3m9X!#3m,Y!#3m9X!#3m^!#CUQOp+04QO2S9^!#CU/V!#CUd!|1$QO5S9_p+04SO4Q9^!#CUV^Q9_Q9^!sk%!#CU5W!#CU$43!#CU$!#6]K[!#6]BZO4S9`O1fkQ7}Q9`!#6]>Z!#6]SZ!#6]?Z!#6];ZO4fgfc!#6]9Z!#6];ZO4fG!#6]9ZO4f_!'7v$6!s|<7!s`;;f[!#6]9Z!#6]BZ!#6]=[!#6]%W!#6]F!vl$fOfSf7fK!#6]KZfgfcfkf_f[fW!%f$,7!#6]\[!s~,W!#6]o[!#6]%ZfOfK!#6]\ZO7S9a!#6]2a!#6]NZ!#6]BZ!#6]4G!#6]9Z!#660C!#6]9!sM2?!#6]9Z!#6],[!#6]9Z!#6]X!#3\J\!#3\B[O4S9bO1flQ7}Q9b!#3\>[!#3\S[!#3\?[!#3\;[O4fhfd!#3\9[!#3\;[O4fH!#3\9[O4f`!'5Z$6!s|<7!s`;<f\!#3\9[!#3\B[O5!+T?'f4O3!s3+Q!+TG'4O3O3!#3{5\!#3{%X!#3{F!w3$fPfTf8fL!#3{K[fhfdflf`!#PK%!%do'!#3{\\!s~,X!#3{o\!#3{%[fPfL!#3{\[O7S9c!#3{2c!#3{N[!#3{B[!x8&!+Ry,4O!,~M%!~p%H!#429[!#3c0D!#429!sM2@!#429[!#42,\!#429[!#42V!#CaQ!t7$UO2S9d!#}KDYO!#}KeY!t@%5S9ep!#Tz%9d!#CxVbQ9eQ9d!sk%!#Cx5[!#Cx%7!#Cx<!~2/^!#79B]O4S9fO1fnQ7}Q9f!#79>]!#79S]!#79?]!#79;]O4fjff!#799]!#79;]O4fJ!#799]O4fb!'3l$6!s|<7!s`;>f^!yV:!v`$g!#7<@]!#7<-6!#7<76!#7<9^!#7<%Z!#7<F!w6$fRfVf:fN!#7<K]fjfffnfbf^fZ!%d+,:!#7<\^!s~,Z!#7<o^!#7<%]fRfN!#7<\]O7S9h!#7<2h!#7<N]!#7<B]!#7<46!#7<0J!#7<9]!#6m0F!#7<9!sM2B!#7<9]!#7<,^!#7<9]!#7<P!#3|A_!#3|B^O4S9iO1foQ7}Q9i!#3|>^!#3|S^!#3|?^!#3|;^O4fkfg!#3|9^!#3|;^O4fK!#3|9^O4fc!'1~$6!s|<7!s`;?f_!#3|9^!#D7B^!#3y-7!#3y77O3O3f3!#3y3_!#3y%[!#3yF!w3$fSfWf;fO!#3yK^fkfgfofc!#Q6%!%c&&;!#3y\_!s~,[!#3yo_!#3y%^fSfO!#3y\^O7S9j!#3y2j!#3yN^!#3yB^!#3y47!#3y0K!#3y9^!#3R0G!#3y9!sM2C!#3y9^!#3y,_!#3y9^!#3yN!#D/QWp+04YO2S9k!#`j/g!#Cpd]!t%%5S9lp!#HI%9k!#CpVfQ9lQ9k!sk%!#Cp5!+]9%4;!#Cp3!}b/a!#6iB`O4S9mO1fqQ7}Q9m!#6i>`!#6iS`!#6i?`!#6i;`O4fmfi!#6i9`!#6i;`O4fM!#6i9`O4fe!'08$6!s|<7!s`;Afa!#6i9`!#6iB`!#6i-9!#6i79O3O3f5!#6i3a!#6i%]!#6iF!w3$fUfYf=fQ!#6iK`fmfifqfefaf]!%b$,=!#6i\a!s~,]!#6ioa!#6i%`fUfQ!#6i\`O7S9n!#6i2n!#6iN`!#6iB`!#6i49!#6i0M!#6i9`!#6B0I!#6i9!sM2E!#6i9`!#6i,a!#6i9`!#6iH!#3h8b!#3hBaO4S9oO1frQ7}Q9o!#3h>a!#3hSa!#3h?a!#3h;aO4fnfj!#3h9a!#3h;aO4fN!#3h9aO4ff!'-J$6!s|<7!s`;Bfb!#3h9!v`$p!#3k@a!#3k-:!#3k7:O3O3f6!#3k3b!#3k%^!#3kF!w6$fVfZf>fRf2!#3kIafnfjfrff!#PS%!%`~&>!#3k\b!s~,^!#3kob!#3k%afVfR!#3k\aO7S9q!#3k2q!#3kNa!#3kBa!#3k4:!#3k0N!#3k9a!#3D0J!#3k9!sM2F!#3k9a!#3k,b!#3k9a!#3kF!#CNQ[p+04]O2S9!,S1/9p!#CNda!t%%5S9!#J\$O4Q9!,RrV4jQ9sQ9!{l$!+Wn64!+Wn%4!+Wn%!#6[0d!#6[BcO4S9tO1ftQ7}Q9t!#6[>c!#6[Sc!#6[?c!#6[;cO4fpfl!#6[9c!#6[;cO4fP!#6[9cO4fh!'+\$6!s|<7!s`;Dfd!#6[9c!#CEBc!#6X-<!#6X7<O3O3f8!#6X3d!#6X%`!#6XF!w3$fXf\f@fTf4!#6XIcfpflftfhfdf`!%_e,@!#6X\d!s~,`!#6Xod!#6X%cfXfT!#6X\cO7S9u!#6X2u!#6XNc!#6XBc!#6X4<!#6X0P!#6X9c!#610L!#6X9!sM2H!#6X9c!#6X,d!#6X9c!#6X@!zP0e!#3WBdO4S9vO1fuQ7}Q9v!#3W>d!#3WSd!#3W?d!#3W;dO4fqfm!#3W9d!#3W;dO4fQ!#3W9dO4fi!'&n$6!s|<7!s`;Efe!#3W9d!#3WBd!#3W-=!#3W7=O3O3f9!#3W3e!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WGdfqfmfufi!#Ox%!%^c&A!#3W\e!s~,a!#3Woe!#3W%dfYfU!#3W\dO7S9w!#3W2w!#3WNd!#3WBd!#3W4=!#3W0Q!#3W9d!#300M!#3W9!sM2I!#3W9d!#3W,e!#3W9d!#3W>!#C%Q_p+04aO2S9!,e2D4!+Rbf!z+%aO5S9yp!#7p%9!,e2V4nQ9yQ9x!sk%!#C@5!+Rb%4!+Rb%!}Z'g!#6aBfO4S9zO1fwQ7}Q9z!#6a>f!#6aSf!#6a?f!#6a;fO4fsfo!#6a9f!#6a;fO4fS!#6a9fO4fk!'%'$6!s|<7!s`;Gfg!y>:f!#6aBf!#6a-?!#6a7?O3O3f;!#6a3h!#6a%d!#6aFgO4O3f\f`fDfXf8f4!#6aGgftfpfxfl!#C<%!%PY&D!#6a\h!s~,d!#6aoh!#6a%gf\fX!#6a\gO7S9{!#6a2{!#6aNg!#6aBg!#6a4@!#6a0T!#6a9g!#6:0P!#6a9g!#Ca3N!sM=!sJ%h!#6a9g!#6a@!zN-i!zN&e!zNGh!zN$]fafEfYf9f5!zNHhfufqfyfm!#>3%U!#>3&!zN]i!s~,e!zNpi!zN&hf]fY!zN]hO7S9!'/t29!'/tOh!zNCh!zN5A!zN1U!zN:h!z#1Q!zN:h!#>X3N!sM=!sJ%i!zN:h!zN=!#>/Qcp+04eO2S9}!#>/D!+Hgf!z&%eO5S9~p!~e&9}!#>/U52Q9~Q9}!sk%!#>/5!+Hg%4G!#>/0k!}X&g!}XGj!}X$_fcfGf[f;f7!}XHkfxftf|fp!#9&%X!#9&&!}X]l!s~,h!}Xpl!}X&kf`f\!}X]kO7S:0!}X2:0!}XOk!}XCk!}X5D!}X1X!}X:k!}11T!}X:k!#9O3N!sM=!sJ%l!}X:k!}X?!yUBlfyfuf}fq!#81%!%;L&I!yU]m!s~,i!yUpm!yU&lfaf]!yU]lO7S:1!yU31!yUOl!yUCl!yU5E!yU1Y!yU:l!y-1U!yU:l!#8V3N!sM=!sJ%m!yU:l!yU;!#8,Qgp+04iO2S:2!#8,Dm!#8,f!z$$iO5S:3p!}j&:2!#8,V6Q:3Q:2!sk%!#8,5!+9H%4!+9H$!|_@nf{fwp+01@fsfo!$8c$!%UJ&!|b\5!tT%f|fxfl!|bo50!|b&ofdf`!|b]oO7S:!''R2:4!|bOo!|bCo!|b5H!|b1\!|b:o!|;1X!|b:o!#7`3N!sM=!sJ%p!|b:o!|b=!xoY1!ws$f}fyfm!xop!,dY%50fefa!xo\50O7S:5!xo35!xoN5!,dYB50!xo5I!xo1]!xo95!,dA1Y!xo9!sM3U!xo95!,dh-q!xo95!,dh9!#6QQkp+04mO2S:6!#6QC51!#6Qe!y~$4mO5S:7!}&':6!#6QV:Q:7Q:6!sk%!#6Q45!+$o%4!+$o$!{yW3p+052!#6i${fo!{|p!,Km%53fhfd!{|]3O7S:8!{|38!{|O!,KmB53!{|5L!{|1`!{|:!,KU1\!{|:3!#6<3N!sM=!sJ%t!{|:!,K|9!x#n!,Ac%54fife!x#]4O7S:9!x#39!x#O!,AcB54!x#5M!x#1a!x#:!,AK1]!x#:4!#5L3N!sM=!sJ%u!x#:!,Ar7!#4{Qop+051O2S::!#4{D!'nvf55!t@%5S:;!z<&Q::!#4{V>Q:;Q::!sk%!#4{5!'nv%4!'nv$!{1j!,7\%56fkfg!{1]7O7S:<!{13<!{1O!,$bB57!{15P!{11d!{1:!,$J1`!{1:7!#4Y3N!sM=!sJ%x!{1:!,$q7!v{[8O7S:!&vq2:!&vqN58!v{C8!v{5Q!v{1e!v{:8!vT1a!v{:8!#3U3N!sM=!sJ%y!v{:8!v{5!#3+P!#=l$5O2S:!&v-D59!#3+f9!t@%5S:?!y6&Q:!&v-V5BQ:?Q:!u<$!'[g65!'[g%4!'[g$!z,W:O7!z&2!siT;O7!z\O;!z\C;!z\5T!z\1h!z\:;!z51d!z\:;!#3$3N!sM=!sJ%|!z\:;!z\7!vk_<!vkQ!+]dB5<!vk5U!vk1i!vk:!+]L1e!vk:<!~p4N!sM=!sJ%}!vk:!+]s3!~GR7p!}w$2S:@!~GE=!~Gg=!t@%5S:A!x|&Q:@!~GWFQ:AQ:@!sk%!~G6!'H:%4!'H:$!yu]>!yuQ!+D`B5?!yu5X!yu1l!yu:!+DH1h!yu:?!~14N!sM=!sJ$p+01!+6S95!+Dr3!v%M!+9DB5@!v%5Y!v%1m!v%:!+9+1i!v%:@!}G4N!sM=!v%+B!v%:!+9V1!|yR;p!|Q$2S:B!|yE!'3Jf5!|o$=O5S:C!z7':B!|yWJQ:CQ:B!sk%!|y6!'3J%4!'3J%!y3H!+-'B5C!y35\!y31p!y3:!'w]1l!y3:C!|]4N!sM=!y3+E!y3:!'x/1!uN=D!uN5]!uN1q!uN:D!u#1m!uN:D!|&4N!sM=!uN+!'iV9!sM%!{YZ?p!{1$2S:D!{YE!2xwf5E!t@%5S:E!yZ':!&uvV5NQ:EQ:D!sk%!{Y6!&uv%4!&uv$!xX9F!xX5`!xX1t!xX:G!x11p!xX:G!{O4N!sM=!xX+!'PF9!sM%!z~/!u/&=!u$/u!u$:!'Qv1q!u$:H!{%4N!sM=!u$+!'DY95!'RH,!zXRC!yC$O2S:F!zXE!2}6f5I!t@%5S:G!w3&Q:F!zXWRQ:GQ:F!sk%!zX6!&_k%4!&_k%!z;-c!z;1x!x9:!'8O1t!x9:K!zb4N!sM=!x9+!''F95!'8y,!sz,y!tp:!'+f1u!tp:L!zR4N!sM=!tp+N!tp:!',8'!z%R!x]$IO2S:H!z%E!&I9f5M!t@%5S:I!vy&Q:H!z%WVQ:IQ:H!sk%!z%6!&I9%4k!#>6+f{!wz:!&y?1x!wz:O!z;4N!sM=!wz+Q!wz:!&lG'!yj0!tG8P!yj4N!sM=!tG+!&]S9!sM%!yATK!xq%2S:J!yAEQ!yAgQ!t@%5S:K!vN&Q:!&m1V5ZQ:KQ:J!sk%!yA6!&2X%4o!yA1!wQ8R!yA4!wQ8S!wQ1!&DU9!sM%!xp2!sv8T!sv1!&8J9!sM&!xGQO!ww%2S:L!xGEU!xGgU!t@%5S:M!u{&Q:L!xGW^Q:MQ:L!sk%!xG6!%sJ%53!xG1!w$8V!w$1!%wm95WO4O3p!/N]%5XQ5UQ1>Q1AO1!/r4'5XO2O2p+03D!yA$g00MmS:N!t'%!#419XO4S:Og057?S:!&]W/!s<$8JS:!-yq/!$Xy7!sl%RQ26O3S:SQ!3gZ&!$Z/8!sT%T!sT&UO1S:V!#;++!t~+:RQ1X!3^l$3Q:NQ:S!s?-i!s?&!#4v/!$EbE5!%|H%!+$N%!v;,M!tw<W!sT%!tJ&W!tJ/Q27!ub,!$^::!tA$1!sk$O!/aA%Q1HQ22!sU:YO4S:XO!sw$:XO1S:YO2g01:NS:ZQ2U!vs:!s]$[!/b1%!1c;%:NQ:U!u0'T!$^C8!u[%\!uE+!/9^&:\O2Q28Q:\!/n7%!3cD%kO1S:]O1S:^O2S:!1EV+!/m+$~!ux;!xK1!~D9!tY$`Q2j!x`%!u/&`g059US:a!s<4:gS:b!wb,`g05<:S:cO3S:d!yi-UQ1Og05=L!t=,O2S:eg05>YS:f!yLD!v{$gO3g05?c!sk1h!w70VQ7z!s\%!st$1OQ:eQ!t/FZO4O3S:ig05A0!sA,f0O3S:jO3i2u1!/7|$uO2!t>+g05B=S:k!vj:Q!#gi$11!w8$!wi&f0O2S:lQ28f0!3i2,;O1O1S:mO1O2S:nO2i2v1c!t@$vS:og05COS:p!t8%Q20!xU<!|g34!xW<q!~>-!x0&q!|5%!w|%d!~7-M!w\<r!}G,S:s!sV'L!sV<tQ:QO3S:!vf,!sY&5!vd<6O!$+I5!s$/!#4f0tQ!#6G&:uQ!#67A!ta$v!#5a%w!#3S+:[!s:&xO1S:y!t57v!#5u1w!s?-!#5uE:g!#5^6:r!s:%:s!#541:Y!#4pLZO4S:z!#4p%zO1O2Q!#4h>Z!yM%!#4e0x!v#,!#4e8!vX${!#4e4{!#4e%{Q!#4JHY!#4JI!t>$|!#4J2|Q!#4E1|Q!#4@-|Q!#4;$}!x/-!uP$:eQ:iQ!#3C1y!#3CY!%s&$:j!0}d%!#3$-Q!~{9Y!~{/:oQ!~7BY!~7L!vD$~!~75~!~7/}Q!~7BZO4!{&,!sP'L!sP;:QO3!~'HY!~'F!#FCQTp+05VO2S;0!#FCD!3D<f5Z!t@%5S;1p!#4O%;!+[<V5cQ;1Q;0!sk%!#FC5\!#FC%8O:f0Q!#DuA[O4S;2Q!#Dp0;2Q!#DkF[!w]&!#DeB!sN'O1O!#5e4!t%9\O4S;3!#6#0!tj&3!#C]-;3!#E%]\!#E%N!t`$4!tJ04!#E%T\!#E%P]O4S;5!#77$;5O1S;6!#7:A!sX$7!#7=3!we?!uP$8!#:U$;9!uS'8!#7e9!sT$:!#7e3;:!#7e$;:!#7eI\!#7eI!t>$;!#7e1;;!#7e1;;!#7e-;;!#7e$;<!z/,!uP%!#7>H!vc$=O3!#86124Q;9O1!#8;Y^O4O3S;>!#8>O\!#8>P\!#8>K!vu$?!#8>3;?!#8>,;<Q!#8>A!vG$@!#CO,;A!sV'L!sV:!#8DL\!#8DG!#3QC!tr$B!#3Q7B!~,0B!#3QG!y-$!#3:3;@!s:%;A!~h2;6!~LM^O4S;C!~L&C!#B]C^!#B]5!tC&7!~+&D!s7,!~+9!v;$E!~+5E!~+&E!~+J]!~+J!t>$F!~+3F!~+3F!~+0F!~+&G!xb,!uP%:eQ;>!}[6D!}[\_!#BpS]!}XQ]!}XL!vI$H!}X5H!}X/G!}XC^!#BpK^!}RO]!}RD!#BnQXp+05ZO2S;IQ!#BnC!3\if5^!t@%5S;Jp!#3t%;I!#BnVgQ;JQ;I!sk%!#Bn5`!#Bn%<!#Bn13!z?:S;K!#4\7K!#4\/K!#A/]`!#A/N`O4S;L!tJ0L!#A/T`!#A/PaO4S;M!#5a%MO1S;N!#5dA!sX$O!#A/O!uP$P!#6%%Q!uS'P!#6%9!sT$R!#6%4R!#6%%R!#6%I`!#6%I!t>$S!#6%2S!#6%2S!#6%/S!#6%%T!#6%,!uP$!#5UH!vc$U!#A/7Q!#6R[b!#A/$V!#6UO`!#6UP`!#6UK!vu$W!#6U4W!#6U-T!#6UB!vG$X!#A/-Y!sV'L!sV:!#6[L`!#6[E!#@&8U!#@&7X!#@&%Y!}c2;N!}GMbO4S;Z!}G&Z!#@&Cb!#@&<O!}#&[!s7,!}#9!w&$!#iV4;!#iV%;\!}#Ja!}#J!t>$]!}#3]!}#3]!}#0]!}#&^!}#-[!|&&;V!|V6[!|V\cO4S;_!#@,Qa!|VQa!|VL!vL$`!|V5`!|V/^!|VCb!#@,Kb!|POa!|PB!#@'Q\p+05^O2S;a!#@'D!3rSf5b!t@%5S;!s0$`O4Q;a!#@'VkQ;bQ;a!sk%!#@'5!3rS%5@!$F+,!#3Z0_!#>iLdO4S;c!#>i/c!#>iTd!#>iPeO4S;d!#4H%dO1S;e!#4KA!sX$f!#>iO!uP$g!#4h%h!uS'g!#4h9!sT$i!#4h4i!#4h%i!#4hId!#4hI!t>$j!#4h2j!#4h2j!#4h/j!#4h%k!#4h,!uP$!#4<H!-g4$!#564h!#56[f!#>f$l!#56Od!#56Pd!#56K!vr$m!#564m!#56-k!#56B!z%$n!#>f-oQ!#5<>e!#5<Nd!#5<C!#<f-n!#>D%o!}>2;e!|zMfO4S;p!|z&p!#>DCf!#>D<f!|Z&q!s7,!|Z9!v`$r!|Z5r!|Z&r!|ZJe!|ZJ!t>$s!|Z3s!|Z3s!|Z0s!|Z&t!|Z-q!{`&;l!|46q!|4\g!#WHSe!|1Qe!|1L!vI$u!|15u!|1/t!|1Cf!#>AKf!|'Oe!|'@!#>?Q`p+05bO2S;!0UqD5!4-Nf5f!t@%5S;wp!~I&;!0UqV5oQ;wQ;v!sk%!#>?5!4-N%5D!#WD1M!z;:S;x!#=w/x!#=wTh!#=wPiO4S;y!#3{%yO1S;z!#3~A!sX${!#=wOhO4S;|!#4C%}!uS'|!#4C9!sT$~!#4C4~!#4C%~!#4CIh!#4CIhO4S<0!#4C1<0!#4C1<0!#4C-<0!#4C$<!#vt,!uP%!#3oHi!#=w9}!#4i[jO4O3S<2!#4lOh!#4lPh!#4lK!vr$3!#4l3<3!#4l,<1!#4lBi!#4lKi!#4lNh!#4lA!#=V-z!|YMjO4S<!}3$5Q<4!#=VCj!#=V<{!|9%<5!s7,!|99iO4S<6!|94<6!|9%<6!|9Ji!|9J!t>$7!|937!|937!|907!|9&8!v~,!uP%:eQ<2!{k5<5!{k\k!#=VSi!{hQi!{hL!vI$9!{h59!{h/8!{hCj!{hLj!{hOi!{h>!#=TQdp+05fO2S<!%==E!4A^f5j!t@%5S<;p!~+&<!%==V63Q<;Q<:!sk%!#=T5!4A^%5!4A^$!#<iDk!#<iPlO4S<<!#36%<!#36C!sU$=!#399<=!#39%>!s7,!#398!sm$?!#394?!#39%?!#39Il!#39I!t>$@!#392@!#392@!#39/@!#39%A!#39,>!~eMm!#<L8<>!#3_[n!#<L$B!#3bOl!#3bPl!#3bK!vr$C!#3b4C!#3b-A!#3bBm!#3bKm!#3bNl!#3b?!#DZCmO4S<D!{4&E!uP'D!{4:!sT$F!{45F!{4&F!{4Jm!{4J!t>$G!{43G!{43G!{40G!{4&H!{4-E!z:&<B!zf6E!zf\o!#;GSm!zcQm!zcL!vI$I!zc5I!zc/H!zcCn!zcLn!zcOm!zc<!#;EQhp+05jO2S<!$jgE!4R_f5n!t@%5S<Kp!|}&<!$jgV67Q<KQ<J!sk%!#;E46!4R_%5L!#Qs11!z7:S<!$$W/<L!}j:!%ic%!}g0!sP860O4S<M!~%&M!~%I60!~%I!t'%N!~%3N!~%3N!~%0N!~%&O!~%,!v4>60!y}&S<P!}zL61!#:\9P!~t[62!#:\$Q!~wO!u2%!~wL!w=%!~wG!w?%R!~w5R!~w/O!~wB61!~wK!sP$!~wK!wx+!~w7!znD1O4S<S!zn&S!znJ1!znJ!t'$T!zn3T!zn3T!zn0T!zn&U!znI1!zn+V!yt&<Q!zH6V!zH\3!#:>R!ta%!zEM1!zEL!vn$!$-&4<!$-&-<U!zEC2!zEL2!zEO1!zE:!#:<Ql!#9l$2S<X!#:<C!to$!#:<b62!t@%5S<Y!|]'<!+1WV6;Q<YQ<X!sk%!#:<54!#:<%P!#N[$!}OA3O4S<Z!}O&Z!}OJ4!}OJ4O4S<[!}O3[!}O3[!}O0[!}O&\!}OI4!}O+]!|{M5!#9?9]!}u\6!#9?$^!}xP4!}xQ4!}xL!w?$_!}x5_!}x/\!}xC5!}xL5!}xO4!}x<!z4A5!z4J5O4S<!$w|2<`!z43`!z40`!z4&a!z4I5!z4+b!y:&<^!yf6b!yf\7!#8]S5!ycQ5!ycL!vn$c!yc5c!yc/a!ycC6!ycL6!ycO5!yc8!#8[P60p+062O2S<!'acD!tm$!#8[c6!t@%5S<e!{y'<!'acV6?Q<eQ<d!sk%!#8[58!#8[%T!$6#$!|m>7!|mJ8O4S<f!|m3f!|m3f!|m0f!|m&g!|mI8!|m+!$29L69!#7{9!$29[6:!#7{$i!}>P8!}>Q8!}>L!w?$j!}>5j!}>/g!}>C9!}>L9!}>O8!}>:!yeD9O4S<k!ye3k!ye3k!ye0k!ye&l!yeI9!ye+m!xk&<i!y?6m!y?\;!#7TS9!y<Q9!y<L!vn$n!y<5n!y</l!y<C:!y<L:!y<O9!y<6!#7RQ4p+066O2S<o!#7RD:!#7Rf:!t@%5S<p!{P'<o!#7RVCQ<pQ<o!sk%!#7R5<!#7R%X!#\E0!uQ9;O4S<q!|F3q!|F3q!|F0q!|F$!|CI<!|C+r!{oM=!#7&9r!|i\>!#7&$s!|lP<!|lQ<!|lL<O4S<t!|l5t!|l-!w|?<O4!wI$!}6C=!}6L=!}6O<!}68!xvA=!xv+u!w|&<s!xP6u!xP\?!#6;S=!xMQ=!xML=O4S<v!xM5v!xMJ=!xMJ>!xML>!xMO=!xM4!#6[Q8p+06:O2S<w!#6[D>!#6[f!tE$:O5S<x!z_'<w!#6[VGQ<xQ<w!sk%!#6[5@!#6[%\!$V0-1!zN:!vd$!{$M@!#5L8!t3?@!wq'!|D[B!|DT@!|DQ@!|DL@O4S<y!|D5y!|DJ@!|DJA!|DLA!|DO@!|D6!x-DA!x-cC!x-TA!x-QA!x-LAO4S<z!x-5z!x-JA!x-JB!x-LB!x-OA!x-2!#5JQ<p+06>O2S<{!#5JDB!#5JfB!t@%5S<|!z>'<{!#5JVKQ<|Q<{!sk%!#5J5D!#5J%`!$6e0!{89C!{8cE!{8TD!{8QD!{8LDO4S<}!{85}!{8JD!{8JE!{8LE!{8OD!{84!v`;E!v`QE!v`LEO4S<!%M/4<~!v`JE!v`JF!v`LF!v`OE!v`0!~pR@p!~H$2S=!%M;D!te$!~pdF!t@%5S=1!xn'=!%M;V6OQ=1Q=!~[%!~p7H!~p&d!#Pq$!yj8G!yjQH!yjLHO4S=2!yj4=2!yjJH!yjJI!yjLI!yjOH!yj2!vAMI!vALIO4S=!$U44=3!vAJI!vAJJ!vALJ!vAOI!vA-!}'RDp!|[$2S=4!}'EJ!}'gJ!t@%5S=5!xM'=4!}'WSQ=5Q=4!sk%!}'6L!}'&h!}'$!yKKK!yKLLO4S=6!yK56!yKJL!yKJM!yKLM!yKOL!yK-fv!&<68!sx$!$3,$!#o&$!$P9:6NO4S=7O1S=8O2Q28Q=8Q7!+&u'!sf,2Q!sL%9!2`e$=9!$P1>!s|%:O2S=;!sq0g05D\S=<Q7RO1Q7}!s{&=!s{&=Q7!4Wf&g05E9S=>!4qi8!t/%?O1Q27Q=>!#qY9N!$Re$!u=-=!%V~%=:!u[47?!$'y9!t9$@!tp&!%Q|$!6^[=!6ir5O1S=!'Fd'=>!%CY8!t{,=!,gv9!uE5g05FKS=B!u+<C!ud&C!22S%!t,'M!tODN!sHD6!sHD7!sHBg05GYS=D!x%I!&%n7!u]%!%Q=%=E!u]-!|P$g05HgS=F!s`:Q1P!~D$fQ=!4{D&6!}h'!#4E0!~K%=!0429!t|7!%H,C!u1%GO3S=H!u6&H!%|y,:O1S=IO2S=J!}C3g05J4S=K!t0-!sn%L!zc&LQ!},0!s^-KAS=M!s^4N!tN&NQ!t;'!#Li&=?Q3k!$\4$GQ!s`0!uJ9!&9Z$!~x?OO4S=OO2!#5A&!tt&!t?+:!#Mk&!s6%1pQ11!#8I'g05LNS=P!tI;2!$]P$!xE+!#3B8O!4~,$2S=Q!x\'Q2U!x_1Q=!%JC0g05MYS=R!y`<!t|6!#:G9!tw4=Q!xc'!z64!tU3!#;T%1!z'%8!%~-%Q:!02P&vS=SQ!41`+!#=f%!'dD7!zs$3S=!,XL%28!u4&=TO2Q=IO2!}z$5!{U<O2!s$Q!#@nQIp+06KO2S=!63'D6!4crf6O!t@%5S=Vp!#<0%=!63'V6XQ=VQ=U!sk%!#@n5!4cr%5m!$>o&!#=9APO4O1S=W!}\&W!#=69!sc9QO4S=XO1S=Y!~|&Y!}V@!sV$ZO2S=[!t31!#=K-!sv$\!sv&\!#=K+Q!#=F;!s}$]!#=FAQ!#=F4!$Aa%=Z!#=FL!t9$^!tk&^Q!#<iEQ!#<iC!th6B!tJ<_!u&&_!#<dFQ!#<dCQ!#<dCQ!#<dC!sH/!#<_8Q!#<_I!uX$`!uX&`!#<_2Q!#<Z8Q!#<Z/`!#<Z_Q!#<ZV!u+$aO3S=b!u1&bQ!#<G4Q!#<B0!sV$c!y_&cQ!{w0!sY,M!sY4d!t1&d!#<=4]!#<=PRO4S=eO3S=f!}k@!sN$gO2S=h!#<F:Z!#<F>Q!#<A8R!#<AK!tO$i!#<D%j!#<D=g!#:m0!#<?8Q!#<?P!tu4=j!#<?=g!#<?6!#;|LQ!#;|$k!#;|2k!#;|CQ!#;|X!#83F!wE$lO1S=m!zm&mQ=hO!#7f;!sQ$n!sQ&n!#7f0=i!#7LAR!#5b4g!{X&g!#7LL!u%$o!tQ&o!#7LFR!#7LCR!#7LI!tJ$p!u&&p!#7LFR!#7LCR!#7LCR!#7LCR!#7LCR!#7LI!uX$q!uX&q!#7LIR!#7L/q!#7L_R!#7L@!#5'$!%Hk%=r!#72D!sV$s!yE&s!{C1!sY,f!sw&f!#6x4i!#6xPS!#L7CSO4S=tO!#L7;g!#6oUS!#6oKS!#L2'u!#6l=t!#6lFR!#6lP!tr4=u!#6l=t!#6l`R!#6l$v!#6l2v!#6lCR!#6lT!#KhQMp+06OO2S=!$1sE!5#Af6!s'$OO5S=xp!#;m%=!$1sW\Q=xQ=w!sk%!#Kh5!5#A%61!#Kh1!#9v:TO4O1S=y!}V&y!|G@T!yW%O!#::8!t/9U!t/%z!t/&z!#K9FUO4S={!#:kAU!#4V41!ss<|!#3e%|!#;,L!s^$}!u,&}!#;,FU!#;,CU!#;,I!tJ$!%K2%=~!#;,FU!#;,CU!#;,CU!#;,CU!#;,CU!#;,IUO4S>0!uX%>0!#;,IU!#;,->0!#;,_U!#;,@!#9R8!u+$1O3S>2!u1&2!#;GC!sV%3!y_%>!#:8&=|!|X0!sa,M!sa44!t9&4!#;a4{!#;aPVO4S>5O3S>6!~F@!sN$7O2S>8!#;j:|!#;jUV!#;jK!tO$9!#;m$>:!#;m<>7!#;mFU!#;mP!tu4>:!#;m<!tP3!#;mRUO4O3S>;!#;m1>;!#;mCU!#;mV!#7]KVO4O1S><!zu&<!#7]0>9!#7CAV!|l4>!3WU%>7!#7%L!xu$!#sh%>=!#7%FV!#7%CV!#7%I!tJ$>!u&&>!#7%FV!#7%CV!#7%CV!#7%CV!#7%CV!#7%I!uX$!%HA%>?!#7%IV!#7%/?!#7%_V!#7%@!#4X$@!to&@!#6gD!sV$A!yE&AQ>8O!#6_5>6!sw&6!#6M3!#3x$!#6MLW!#K0CWO4S>BO!#K0:>7!#6DUW!#6DKW!#K0&>C!#6A=B!#6AFV!#6AP!tr4>C!#6A=B!#6A`V!#6A$D!#6A2D!#6ACV!#6AR!#K-QQp+06SO2S>!5vaD6!5Bff6W!t@%5S>Fp!#;@%>!5vaV6`Q>FQ>E!sk%!#K-5!5Bf%65!#K-,!#9KCX!#9K$G!}Y&G!#J&FYO4S>H!#9eAY!#3P41!ss<I!~_&I!#:#L!s^$J!u,&J!#:#FY!#:#CY!#:#I!tJ$K!u&&K!#:#FY!#:#CY!#:#CY!#:#CY!#:#CY!#:#I!uX$L!uX&L!#:#IY!#:#/L!#:#_Y!#:#@!#8L8!u+$MO3S>!$&c%>N!#:AD!sV$O!y_&O!#92%>I!#3d&!#:I0!#J&0!sa$P!t9&P!#:[4H!#:[PZO4S>QO3S>R!#:a?!sN$SO2S>T!#:d:I!#:dUZ!#:dK!tO$U!#:g%V!#:g=S!#:gFY!#:gP!tu4>V!#:g=S!#:g`Y!#:g$W!#:g2W!#:gCY!#:gT!{u$>U!#6WAZ!|$4>!%Jz%>S!#6=L!x1$X!{\&X!#6=FZ!#6=CZ!#6=I!tJ$Y!u&&Y!#6=FZ!#6=CZ!#6=CZ!#6=CZ!#6=CZ!#6=I!uX$!$&L%>Z!#6=IZ!#6=/Z!#6=_Z!#6=@!#3l$[!to&[!#5{D!sV$!$,z%>\Q>TO!#5s5>!&YM%>R!#5a4U!#5aP[!#I>C[O4S>]O!#I>;S!#5XU[!#5XK[!#I>'^!#5U=]!#5UFZ!#5UP!tr4>^!#5U=]!#5U`!';0$>_!#5U2_!#5UCZ!#5UP!#I<QUp+06WO2S>`!#I<D!5]#f6[!t@%5S>ap!#:R%>`!#I<VdQ>aQ>`!sk%!#I<5!5]#%6!5]#$!#HR;\!#4Z,!#8v8]!~a51!sN:S>!$1?%>b!#98L!s^$!$1G%>c!#98F]!#98C]!#98I!tJ$!$28%>d!#98F]!#98C]!#98C]!#98C]!#98C]!#98I!uX$e!uX&e!#98I]!#98/e!#98_]!#98@!#7]8!u+$fO3S>!$-C%>g!#9RD!sV$h!y_&h!#HO&b!~w'!#HO>!sa$!&TP%>i!#9l3!|I9]!6J?%!#:'K^O4S>jO3S>k!#:1?!sN$lO2S>m!#:4:b!#:4U^!#:4K!tO$n!#:7%o!#:7=l!#:7F]!#:7P!tu4>o!#:7=l!#:7`]!#:7$p!#:72p!#:7C]!#:7R!#6a=^!|24>l!zK&l!#6GL!w|$q!{f&q!#6GF^!#6GC^!#6GI!tJ$!$2X%>r!#6GF^!#6GC^!#6GC^!#6GC^!#6GC^!#6GI!uX$s!uX&s!#6GI^!#6G/s!#6G_^!#6G@!#3_$!4M9%>t!#6,D!sV$!4Nb%>uQ>mO!#5}5>k!sw&k!#HY4n!#5TP_!#HYC_O4S>vO!#HY;l!#5KU_!#5KK_!#HY'w!#5H=v!#5HF^!#5HP!tr4>w!#5H=v!#5H`!'?1$>x!#5H2x!#5HC^!#5HN!#HWQYp+06[O2S>!1I<D6!5wAf6_!t@%5S>zp!#:C%>!1I<V6hQ>zQ>y!sk%!#HW5!5wA%6=!#HW&!#8R8`!~=5!|38aO4S>!'X>%>{!#8lL!s^$|!~M&|!#8lFa!#8lCa!#8lI!tJ$}!u&&}!#8lFa!#8lCa!#8lCa!#8lCa!#8lCa!#8lI!uX$!$7<%>~!#8lIa!#8l/~!#8l_a!#8l@!#798aO4S?0O3S?!|X$8Q?1!#9-C!sV%2!y_%?2!#H5&{!~U'!#H5=!sa%3!t9&3!#H5Ia!#H5RbO4S?4O3S?5!#9e?!sN$6O2S?7!#9h:{!#9hUb!#9hK!tO$8!#9k$?9!#9k<?6!#9kFa!#9kP!tu4?9!#9k<!tP3!#9kRaO!wV$:!#9k1?:!#9kCa!#9kP!z9-?!$+<%?6!#5{L!wX$;!{B&;!#5{Fb!#5{Cb!#5{I!tJ$<!u&&<!#5{Fb!#5{Cb!#5{Cb!#5{Cb!#5{Cb!#5{I!uX$=!uX&=!#5{Ib!#5{-?=!#5{_b!#5{@!#3;$!$8#%?>!#5aD!sV$!4iI%??Q?7O!#5Y5?5!sw&5!#5G3!~[%!#50Lc!#GiCcO4S?@O!#Gi:?6!#5#Uc!#5#Kc!#Gi&?A!#4|=@!#4|Fb!#4|P!tr4?A!#4|=@!#4|`!'Ek$?B!#4|2B!#4|Cb!#4|L!#GgQ]p+06_O2S?C!#GgD!69Xf6c!t@%5S?Dp!#9u%?C!#GgVlQ?DQ?C!sk%!#Gg5!69X%6A!$W^0!{g9dO4S?!%2Y%?E!#8HLeO4S?F!~%&F!#8HFe!#8HCe!#8HI!tJ$G!u&&G!#8HFe!#8HCe!#8HCe!#8HCe!#8HCe!#8HI!uX$!%5#%?H!#8HIe!#8H/H!#8H_eO!#GEU!u+$IO3S?J!u1&J!#8bD!sV$K!y_&K!#7S?!t-$L!~M'!#G_>!s{$!&Vh%?M!#G_Ie!#G_RfO4S?NO3S?O!u-@!sN$PO2S?Q!#9^:L!#9^Uf!#9^K!tO$R!#9a%S!#9a=P!#9aFe!#9aP!tu4?S!#9a=P!#9a`e!#9a$!%752?!%75De!#9aN!#5uC!w8$U!{<&U!#5uFf!#5uCf!#5uI!tJ$!5/~%?V!#5uFf!#5uCf!#5uCf!#5uCf!#5uCf!#5uI!uX$!%7p%?W!#5uIf!#5u/W!#5u_f!#5u@!~s%X!to&X!#5[D!sV$!%9Q%?YQ?QO!#595?O!sw&O!#G?4R!#4hPg!#G?CgO4S?ZO!#G?;P!#4_Ug!#4_Kg!#G?'[!#4\=Z!#4\Ff!#4\P!tr4?[!#4\=Z!#4\`!'ND$?\!#4\2\!#4\Cf!#4\J!#G=Qap+06cO2S?!8CGD!wl$!#G=cg!t@%5S?^p!#9S%?]!#G=U70Q?^Q?]!sk%!#G=5i!#G=%E!#G=,!#7f;hO4S?!5<6%?_!#7fFi!#7fCi!#7fIiO4S?!%>[%?`!#7fFi!#7fCi!#7fCi!#7fCi!#7fCi!#7fI!uX$a!uX&a!#7fIi!#7f/a!#7f_iO!#F]U!u+$bO3S?c!u1&c!#8$D!sV$d!y_&d!#6q?!t-$!9?-%Q2!#F]>!s{$!%1]%?f!#F]Ii!#F]RjO4S?gO3S?h!u-@!sN$iO2S?j!#8|:e!#8|Uj!#8|K!tO$k!#9#%l!#9#=i!#9#Fi!#9#P!tu4?l!#9#=i!#9#`i!#9#$m!#9#2m!#9#Ci!#9#L!#5;=j!#5;Cj!#5;I!wz$n!{%&n!#5;Fj!#5;Cj!#5;Cj!#5;Cj!#5;Cj!#5;I!uX$o!uX&o!#5;Ij!#5;/o!#5;_j!#5;@!~9%!%CG%?p!#4yD!sV$!$5F%?qQ?jO!#4W5?h!sw&h!#E{4k!#4-Pk!#E{CkO4S?rO!#E{;i!#3}Uk!#3}Kk!#E{'s!#3z=r!#3zFj!#3zP!tr4?s!#3z=r!#3z`!'VH$?t!#3z2t!#3zCj!#3zH!#EyQep+06gO2S?u!#EyDk!#Eyfk!t@%5S?vp!#8o%?u!#EyV4Q?vQ?u!sk%!#Ey5m!#Ey%I!$-y&!#7+8l!#7+Cm!#7+ImO4S?w!}h&w!#7+Fm!#7+Cm!#7+Cm!#7+Cm!#7+Cm!#7+I!uX$x!uX&x!#7+Im!#7+/x!#7+_mO!#EAU!u+$yO3S?z!u1&z!#7FD!sV${!#7F%{!#67?!t-$!%;=F!s{%!$3Q%?}!#EAIm!#EARnO4S?~O3S@0!u-@nO4S@1O2S@!#8B;!%;TVn!#8BK!tO$3!#8E$@4!#8E<@1!#8EFm!#8EP!tu4@4!#8E<!tP3!#8ERmO4O3S@5!#8E1@5!#8ECm!#8EJ!#4o=n!#4oI!wV$!$-7%@6!#4oFn!#4oCn!#4oCn!#4oCn!#4oCn!#4oI!uX$!%=G%@7!#4oIn!#4o-@7!#4o_n!#4o@!}m%!&4e%@8!#4UD!sV$!&4o%@9Q@!#437@!%KV%@0!#3y3!}5%!#3bLo!#DuCoO4S@:O!#3Y:@1!#3YUo!#3YKo!#Du&@;!#3V=:!#3VFn!#3VP!tr4@;!#3V=:!#3V`!'^q$@<!#3V2<!#3VCn!#3VF!#DsQip+06!w;$=!#DsDo!#Dsfo!t@%5S@!tO$mO4Q@=!#DsV8Q@>Q@=!sk%!#Ds471!#Ds%M!#Ds'!#6`670!#6`H71O4S@!%Eq%@?!#6`E71!#6`B!sH16!sHD7!sHC!#6`7!sH,!#6`@!uX%!%FZ%@@!#6`H71!#6`/@!#6`^!tw7!#DQC!u+%AO3S@B!u1&B!#6zC!sV%!6:^%@C!#5k>!t-%DO!#7D7!#6t/!s{%!$2a%@E!#DQH!v^$!#7mN72O4S@FO3S@G!u-@!sN$HO2S@I!#7v:D!#7vT72!#7vJ!tO%J!#7y%K!#7y=H!#7yE71!#7yO!tu5@K!#7y=H!#7y_!zv$3S@L!#7y2L!#7yB!{X%O!#7yC!#4KC!w2$!$1^%@M!#4KF2!#4KC2!#4KC2!#4KC2!#4KC2!#4KI!uX$!%@d%@N!#4KI2!#4K/N!#4K_2!#4K@!}I%!$$$%@O!#41D!sV$P!#41%PQ@IO!#D,6!$=4%@G!#D,4J!#3>P3!#D,B73O4S@QO!#D,;H!#35U3!#35K3!#D,'R!#32=Q!#32F2!#32P!tr4@R!#32=Q!#32`!'hB$@S!#322S!#32C2!#32D!#D'Qm!#C[$2S@T!#D'C7!95`f73!t@%5S@Up!#7{%@T!#D'V<Q@UQ@T!sk%!#D'5!95`%6Q!$I20!#6<84O4S@!$87%@!$87F75!#6<C5!#6<C5!#6<C5!#6<C5!#6<I5O4S@!$87%@!$87I75!#6</!$87_!tw7!#CaD!u+$XO3S@!%GS%@Y!#6VD!sV$Z!#6V%Z!#5G?!t-$[O!#<S-!#Ca9!s{$!+l2%@\!#CaI5!#CaR6O4S@]O3S@^!u-@!sN$_O2S@`!#7R:[!#7RU6!#7RK!tO$a!#7U%b!#7U=_!#7UF5!#7UP!tu4@b!#7U=_!#7U`5!#7U$c!#7U2c!#7UC5!#7UF!#3i=6!#3iC6!#3iC6!#3iC6!#3iC6!#3iI!y&$!%?y%@d!#3iI6!#3i/d!#3i_6!#C#A!|g$!%?8%@e!#3OD!sV$!6xT%@fQ@`O!#C#6^!sw&^!#C#4a!~\Q7!#C#C7O4S@gO!#C#;_!~SV7!~SL7!#C#'h!~P>!&MiF!xe%!~PM!tr4@h!~P>!&Mi`!y]$3S@i!~P3i!~PD6!~PC!#B}P71p+073O2S@j!#B}D!9>Uf77!t@%5S@kp!#7?%@j!#B}V@Q@kQ@j!sk%!#B}5!9>U%6U!#`&'!#5Z78!#5ZC9!#5ZC9!#5ZC9!#5ZC9!#5ZI9O4S@!%A8%@l!#5ZI9!#5Z/l!#5Z_9!#BEV!u+$mO3S@!$9>%@n!#5tD!sV$!&S8%@o!#4e?!t-$p!{i'!#BE>!s{$!&P7%@q!#BEI9!#BER:O4S@rO3S@s!u-@!sN$tO2S@u!#6p:p!#6pU:!#6pK!tO$v!#6s%!%=s=@!&MpF!y~%!#6sL!tu4@!%=s=@!&Mp`!zv$3S@!%=s2@!%=sC!{X%O!#6s?!#3E=:!#3EC:!#3EC:!#3EC:!#3EI!x^$y!{e&y!#3EI:!#3E/y!#3E_:!#AyA!|C$!$0X%@!$0XD!sV%!$0X%@{Q@uO!#Ay6!%Kc%@s!#Ay4v!~8Q;!#AyC;O4S@|O!#Ay;t!~/V;!~/L;!#Ay'}!~+>|!~+G:!~+Q!tr4@}!~+>|!~+a!'|$$@~!~+3~!~+D:!~+A!#AwQ5p+077O2SA!'IAD7!9H[f7;!t@%5SA1p!#6q%A!'IAV7DQA1QA!#Ab$!#Aw6!9H[%6Y!#Aw'!#567<!#56C=!#56C=!#56C=!#56I=O4SA!x5$8QA2!#56I=!#56-A2!#56_=!#AUV!u+$3O3SA!&Ql%A4!#5PC!sV%5!#5P$A!%CU?!t-%!8R{,!#AU;!s{%!$4q%A7!#AUI=!#AUR>O4SA8O3SA!'AL?!sN%:O2SA;!#6L9A!%7\U7>!#6LK!tO$<!#6O$A=!#6O<A!$2RF!y~%!#6OL!tu4A=!#6O<A!$2R`!zv$3SA>!#6O1A>!#6OC=!#6OB!~y>>!~yD>!~yD>!~yJ!x:$!$0+%A!&NwI7>!~y0!&Nw_!tw7!~y/!{w%!$/C%A!&NwD!sV%!&Nw%AAQA!'@Q6QA9!sw&9!~'4!{?%!}lM?!#A1C?O4SA!&Nw<A:!}cV?!}cL?!#A1&A!&Nw=A!&NwF!xe%!}`M!tr4A!&Nw=A!&Nw`!y]$3SA!&Nw2A!&NwC!z?%O!}^<!#A/O9p+07;O2SA!&NcD7!9Saf7?!t@%5SAFp!#6K%A!&NcV7HQAFQAE!sk%!#A/5!9Sa%6]!#A/'!#4j7@!#4jCA!#4jCA!#4jIAO4SA!$'/%AG!#4jIA!#4j/G!#4j_A!#@eV!u+$HO3SAI!u1&I!#5+D!sV$!&PC%AJ!#3u?!t-$K!z}'!#@e>!s{$!&MB%AL!#@eIA!#@eRBO4SAMO3SAN!u-@!sN$OO2SAP!#6$:K!#6$UB!#6$K!tO$Q!#6'%!$/2=AO!#6'FA!#6'P!tu4A!$/2=AO!#6'`A!#6'$!$/22A!$/2DA!#6'@!~U>B!~UDB!~UJ!wn$T!zu&T!~UJB!~U0T!~U`B!#@AA!{S$U!to&U!~;E!sV$V!~;&VQAPO!#@A6!$<2%A!'YU4!zs%!}HMC!#@ACCO4SAWO!#@A;O!}?VC!}?LC!#@A'X!}<>W!}<GB!}<Q!tr4AX!}<>W!}<aB!}<%Y!}<3Y!}<DB!}<=!#@?Q=p+07?O2SAZ!#@?D!9__f7C!t@%5SA[p!#5}%AZ!#@?VLQA[QAZ!sk%!#@?5!9__%6a!#@?'!#4F7D!#4FCE!#4FIEO4SA!$3r%A\!#4FIE!#4F/\!#4F_E!#?uV!u+$]O3SA!$&0%A^!#4`D!sV$!%>\%A_!#3Q?!t-$`!z['!#?u>!s{$!%;[%Aa!#?uIE!#?uRFO4SAbO3SAc!u-@!sN$dO2SAe!#5\:`!#5\UF!#5\K!tO$f!#5_%g!#5_=d!#5_FE!#5_P!tu4Ag!#5_=d!#5_`E!#5_$h!#5_2h!#5_CE!#5_>!~1>F!~1J!wJ$!&Hu%Ai!~1JF!~10i!~1`F!#?QA!{/$j!to&j!}oE!sV$k!}o&kQAe!}M7A!%Ce%Ac!#?Q4f!||QG!#?QCGO4SAlO!#?Q;d!|sVG!|sLG!#?Q'm!|p>!&K<F!xe%!|pM!tr4Am!|p>!&K<`!y]$3SAn!|p3n!|pDF!|p;!#?OQAp+07CO2SA!+g#D7!9kff7G!t@%5SApp!#5W%A!+g#V7PQApQAo!sk%!#?O5!9kf%6e!#?O&!#3z8H!#3zIIO4SA!$0Z%A!'YkI7I!#3z/!'Yk_7I!#?,V!u+$rO3SA!$#<%As!#4<D!sV$t!#4<%t!#3,?!t-$u!z9'!#?,>!s{$v!tS&v!#?,II!#?,RJO4SAwO3SAx!u-@!sN$yO2SAz!#58:u!#58UJ!#58K!tO${!#5;%|!#5;=y!#5;FI!#5;P!tu4A|!#5;=y!#5;`I!#5;$}!#5;2}!#5;CI!#5;<!}eD!v~$!&Bg%A!&BgI7J!}e0!&Bg_!w&$!#>a>wO3SB!%,d%B0!}KE!sV$1!}K%B1QAz!}%7A!%?8%Ax!#>a4!'OoP7K!#>aCKO4SB!wV$!|O9y!|OVK!|OLK!#>a&B3!|L=!tm$!|LDJ!|LQ!tr4B3!|L=!tP3!|LSJ!|L$B4!|L2B4!|LDJ!|L9!#>_QEp+07GO2SB!8xoD7!9w{f7K!t@%5SB6p!#51%B!8xoV7TQB6QB5!sk%!#>_5!9w{%6i!&3V1!#3V7LO4SB!$,B%B!%;5I7M!#3V-!s~9MO4!#3m_M!#>TVMO4SB8O3SB!#|_%B9!#4/C!sV%:!#4/%:!~x@!t-$;O2O!#>TB!s{%!&Fk%B<!#>TIM!#>TRNO4SB=O3SB>!u-@!sN$?O2SB@!#5'9B;!#5'UN!#5'K!tO$A!#5-%B!#5-=?!#5-FM!#5-P!tu4BB!#5-=?!#5-`M!#5-$C!#5-2C!#5-CM!#5-:!}BAN!}BEN!}Bb!+I_A!z@%D!{S&D!}$E!sV$E!}$&EQB@!|^7B!&Kn%B>!|L4!y`%!|5M!+HnC7OO4SBFO!#>1:B?!|+V!+HiK7!+Hi'BG!|%>F!|%G!+HdP!tr5BG!|%>F!|%a!+HI$BH!|%3H!|%D!+HI7!#>/QIp+07KO2SB!-vCD7!+H%f7O!t@%5SBJp!#4d%B!-vCV7XQBJQB!u7$!+H%67!+H%%6!+H%$!#33>P!#33DP!#33a!+@8V7QO4SBKO3SB!$+N%BL!#3MD!sV$M!#3M%M!~>@!t-$NO!#=OE!s{$!%6]%BO!#=OIQ!#=ORRO4SBPO3SBQ!u-@!sN$RO2SBS!#4I:N!#4IU!+@qK!tO%T!#4L%U!#4L=R!#4LF!+@qP!tu5BU!#4L=R!#4L`!+@q$BV!#4L2V!#4LC!+@q7!|2@!+8vA!y0%!%0U%BW!{pE!sV$!'Ps%BXQBS!{N7BQ!sw&Q!#<?4T!z}Q!+8vC7SO4SBYO!#<?;R!ztV!+8vK7!+8v'BZ!zq>Y!zqG!+8vP!tr5BZ!zq>Y!zqa!+8v$B[!zq3[!zqD!+8v5!#<=QMp+07OO2SB\!#<=D!+8Vf7!s'$OO5SB]!}+&QB\!#<=V\QB]QB\!sk%!#<=5!+8V%71!#k#&!uK9T!#;/VUO4SB^O3SB!+X~%B_!~=E!sV$`!~=&`!}-@!t-$!,mu,!#;/<!s{$!'KU%Bb!#;/IU!#;/RVO4SBcO3SB!&<:?!sN%eO2SBf!#39:a!#39U!+0EK!tO%g!#3<%!%-7=Be!#3<F!+0EP!tu5B!%-7=!tP3!#3<R!+0E$B!%-72B!%-7D!+0E5!{f=!xd%!#~j%B!#~jD!sV%!#~j%BkQBf!{&7B!%8H%B!+\U4!x+%!zYM!+$QC7WO4SB!#~j<B!&A\U7!+$QK7!+$Q'B!#~j=B!#~jG!+$QP!tr5B!#~j=B!#~ja!+$Q$B!#~j2B!#~jD!+$Q3!#:aQQp+07SO2SB!#~bE!+$1f7W!t@%5SBp!|^&QB!#~bW`QBpQBo!sk%!#:a5!+$1%75!#g%1!#:?DX!wU%!#~O%Bq!}nD!sm9YO4SBrO3SB!+We%B!%/j@!sV$tO!#:VE!s{$u!tm&u!#:VIY!#:VRZO4SBvO3SBw!u-@!sN$xO2SBy!#3+:!$~iV!'xqK!tO%z!#3/%{!#3/=x!#3/F!'xqP!tu5B{!#3/=x!#3/`!'xq$B|!#3/2|!#3/C!'xq3!{4=!xb%!+Qq%B}QBy!zP7B!&<q%Bw!#9|4z!z#Q!'q7C7[O4SB~O!#9|;x!yvV!'q7K7!'q7'C0!ys>~!ysG!'q7P!tr5C0!ys>~!ysa!'q7$C1!ys2C1!ysD!'q71!#9zQUp+07WO2SC2!#9zD!'pof7[!t@%5SC3!|&&QC!1G+V7dQC3QC2!sk%!#9z5!'po%79!%dI1!#93D\!wS%4!}<%C4!|,@!/k]$!#9,B!t79!'cd$C!'9w%C5!#9DI!'iOR7!'VR$C!+V8?7^O4SC7!~F<!s[9!/ab'!~]P!'i`K!tc%!'HQ%C!'HQ=C!+VLF7!'i`P!tu5C!'HQ=C!+VL`!xz'!'HQ2C!'HQC7!'i`1!zF3C6!yu&!+ML4C!'@nP7!'aYC7_O4SC;!y[<C!+MLU7!'aYK7!'aY'C<!yA>;!yAG!'aYP!tr5C<!yA>;!yAa!~,&=!yA3=!yAD!'aY/!#8yQYp+07[O2SC!1/QD7!'a9f7_!t@%5SC?!{N&QC!1/QV7hQC?QC!u<$!'a967!'a9%7=!#8y&!#7kN`!wT%!%0B%C@!#7kI`!#7kRa!}3DaO4SCA!}3=A!}3V!'X|K7b!}3+!$0/=!u/9bO4SCC!}MG!'Y;P!u45C!$0I=!tP3!}MS!'Y;$C!%/z2C!%/zD!'Y;/!wz1C!wzV!'OwK7!'Ow'CE!wzScO4SC!$+BG!'P9P!u45CE!wz>!$+Ba!'P9$CG!wz3G!wzD!'P9,!#6GQ]p+07_O2SC!0jFD7!'Oqf7c!t@%5SCI!|S'C!0jFV7lQCIQCH!sk%!#6G5!'Oq%7!'Oq%!#Dj@d!#DjWe!{CL!'H-%2!{@S!/S'%!{=C!'EmP7!'GdK7f!u-'!{\<!u-9!/Z03!{sS!'FK$CJ!{s3J!{sD!'FK,!vO=!';`P7!'=TK7g!vOZg!vOc!'<>$CK!vO3K!vOD!'<>'!#3BQap!~r$2SC!0j~D7!';vf7g!t@%5SCM!xX&QC!0j~V80QCMQCL!sk%!#3B5!';v%7!';v$!yY9h!yYQi!yYLi!yYZi!yYc!'0p$CN!yY3N!yYD!'0p'!tEW!&};$CO!tE3O!tED!&};%!zvRe!zN%2SCP!zvE!&|sf7k!t@%5SCQ!xO'CP!zvW4QCQQCP!sk%!zv6!&|s%7!&|s$!wOS!2$]$!wL1!saJ!8{+%!wvB!&pl%!t/Wn!t/H!&l^%!x}Pi!xU%2SC!8ihD7!&d}f7o!t@%5SC!v4'QCR!x}W8QCSQCR!sk%!x}58!&d}%7!=KW%!w9Q80!w9G81O4O1g05Ng!sD72p+02\!=ao%1!=\;6+082O4Q1H!+x>;8!&Tu$!$H17!sB$2O3p+04IQ7SfO!$3k;84O4O1p+03!27?@85p!4r8&?p!4T|&;p!5t{&3!6[O&!7ct$_p!8NP&W!6Y5$A!#MJ/!#7P786O!-C@/!sG%!wX$2!$WG$!=e9'Q!=e4&!#EX888O4O2Q!=e,'0O2SCT!-+Z&p+04F!uO&f0O1O3SCUO2i2w1!9&_$!9iE'!#A_;86O4SCV!tuM!#;C7!tu&!th1B!th0O2!t`5CV!vd&!#;n78!&:{%!0`e,!,og:88O4SCWO!&uc&!t1&!tY+JQ1H!ta$Q22QCWO1!#<6+!t\,!tY?!vD$X!t\$SCY!sT+p+04=!&Qw88!1k^0p+03!1hZ9!sP6!1h]98!1l3,p+03!1h]9!sM%SCZ!#GK$!uX,24QCYO1!t90Y!%%I8!t9&CZ!sf/!uj+8!}c:!8#7'!|-,!$&dC!s['!x#$g05P=SC[p-0g05QLSC\!sfD7O4SC]!z8/6!x]&Ff!:zD$6{i2x3offi2y5bytesn0112200021012x2012y12x!ua+g05RXSC^!t~:!v'01!t<&A!#rM0C]O3!tL$!w1+U!#_`0!sG$!-772CXg05SgSC_!vg31!|1;26O3SC`O1Q!vV$Q!vQF!|=$aO3SCbQ:N!uD07!uD&G!vZ&27Q:lQ1Gf0!#S9G8!-un$!#\M,!t$-26!{N-f0!u0&c!yAM9!yA+SC!1&}&6{!x;AC`!tA&C[QCbg05U6SCeQ2!-;z/!tI/Ca!zM'!#ca'!s-'!s$/!#?lP81p+083O2SCf!#?lC8!&Dgf87!t@%5SCgp+085O4QCf!#?lV@QCgQCf!sk%!#?l5!&Dg%7U!#Z#E88!#;ak:!#9j5H!#;T1h!#9m6!#;O89O4SCi!#;Ob;!tc6E!#;ODi!vR&!#9t8:O4SCj!#9t%k!#;UE;O4SCl!#;U;M!~B&EQ22QCl!#;UT!vJ$m!t_&n!~D0@!#;U9:!#;'3!1uS9!sP6!1uV9!sP&!sM+!1uV9!sM%SCo!#;U6n!#;U1\!#;U9!t9%Co!#;U7;!#;U99!#;U,Cd!#7GN!x`$p!y[/9!wz&I!#:r'!#:bBQ!#:]89!#:]14!t#&D!#:]1p!#:]2X!#:]1p!#:]6mQ!#:XI:!#:X'q!v7O!{@$rO3SCs!#:X2:!u?&J!v@%SCtQ!#:[R<!#:[;:!#:['!#:NN<O4SCu!#:Q'v!#:QJqQ!#:Q+sQ!#:L@r!#:LI!#5N:!z%$w!#5Nb<!#5N+CU!#597!18l&!#3X8;!#IbL!vs$x!#53;N!#D'&Q22QCx!#538Ck!xL0A!#4c9;!#493!2#K9!sP6!2#N98;!#4c0!2#N9!sM%SCy!#4c6k!#4c1]!#4c9!t9%Cy!#4c7<!#4c9:!#I:@Cp!z-'!}l+sQCt!#4>\:!#4>15!#:;'!#4>0r!#4>2Y!#4>1r!#4>6j!#4>J;!#4>'z!#4>8CuO3SC{!#3|2;!t}&K!#GVY=!#3y;;!#3yW=!#GI,|!#3vJzQ!#3v+{!#3v,Cv!#3\>!#G$Q5p+087O2SC!2tRD8!&Ipf8;!t@%5SC~p!#;@%C!2tRV8DQC~QC}!sk%!#G$5!&Ip%7Y!#me<8<O4!#6cb>!#6c,!#FXM!&A|+!#6z8>O4SD0!#CT$D1!#7$E?O4SD2!#7$;Q!#@9&Q22QD2!#E5T=O4SD!'Rh$SD!~|1D!#7P9>!#6~3!20~9!sP6!21%9!sP&!sM+!21%9!sM%SD5!#7P5D4!#7P1`!#7P9!t9%D5!#7P7?!#7P9=!#E5-|!#A|N!x`$6!#E5-=!wz&M!#E5b=!#7u18!t#&H!#7u0D6!#7u2\!#7u0!sG$!#7u2D3!#7uJ>!#7u&D7!v7O!{@$8O3SD9!#872>!u?&N!#E5%D:Q!#8:R@!#8:;>!#8:W@O4SD;!#8=&D<!#8=ID!$>r$OQC[QD9!#E5@D8O!#E5DQ!#4%;>!#4%A?!#C}L!uc$=!#3{;R!#It&Q22QD=!#3{8D!}D04E!#3S9?!#3%3!2:P9!sP6!2:S98!2=/03!2:S9!sM%SD>!#3S61!#3S1a!#3S9!t9%D>!#3S7!7\D9!#5m+!#C}8D6O!#C}1D9QD:!#3-\>!#3-1!#R>'!#3-18!#3-2]!#3-18!#3-60!#3-J!/DI&SD?!#3-8D;O3SD@!~l3?!t}&O!#C}YA!~i<?!~iXA!#C}+DA!~fK?Q!~f,@!~f-D<!~L=!#C{Q9p+08;O2SD!2AVD8!&Ldf8?!t@%5SDCp!#:-%D!2AVV8HQDCQDB!sk%!#C{5!&Ld%7]!#C{=@!#5VAAO4SDD!#@x%E!#5\EBO4SDF!#5\;T!zU&LQ22QDF!#5\9E!z/0H!#5\9B!#52240!#5\9B!#B[6M!sP=!sM+!2B|9!sM%SDG!#5\6E!#5\1d!#5\9!t9%DG!#5\7!7K59!|U'!t8%A!#>xN!w_$H!#B1-A!wR&Q!#B1bA!#6%1<!xS+!#6%0H!#6%2`!#6%1H!#6%6D!#6%JB!#6%'I!v7OCO4SDJO3SDK!#6C2B!u?&R!#B1&L!#6FSD!#6F;B!#6FWDO4SDM!#6I'N!#6IJI!#6I,K!#B1AJO!#B1B!u?+!#3=9!z'$O!#3=%P!um0I!~+:C!~+4!/2I9!sP53!2KZ98!2M[03!2KZ9!sM%SDQ!~+7P!~+2e!~+:!t9%DQ!~+8!7H,9!#4F+!#@b9H!#@b3KQDL!}_]B!}_2!#Mk'!}_2J!}_3a!}_2J!}_7O!}_K!/O^&SDR!#@b9MO3SDS!}E3C!t}&S!#@bYE!}B<C!}BXE!#@b,T!}?KR!}?-S!#@b-N!|};!#@`Q=p+08?O2SD!-~uD8!&M,f8C!t@%5SDVp!#8]%D!-~uV8LQDVQDU!sk%!#@`5!&M,%7!=,fC8!=,f-!xT+K!#4%9E!#4%33!#4%9!sP43o!#4%9E!#4%0k!#4%9!7Bf,!#3~/!uR?EO4SDWQ!$if%!t[/h!#4K9F!t[1!2T`9!sM%!#4o7!76x9!v-,24QDT!#<dNFO4SDX!#?u-E!~<&U!#?ubE!#5<1@!t#&P!#5<1X!#5<2d!#5<1X!#5<6W!#5<JF!#5<'Y!v7OGO4SDZO3SD[!#5V2F!u?&V!#?u&\!#5YSH!#5Y;F!#5YWHO4SD]!#5\'^!#5\JY!#5\,[!#?uAZO!#?u@!|AF!z+$_!|A7i!|A:!2]T03!2[y9!sM%!|A8H!|A:F!#>2AX!#>23[QD\!{t]F!{t2!#Il'!{t2Z!{t3e!{t2Z!{t7_!{tKG!{t+!$=_9D]O3SDa!{Z3G!t}&W!#>2YI!{W<G!{WXI!#>2,b!{TK!$=8,Da!#>2-^!{:9!#>0QAp+08CO2SD!<YaD8!&Kff8G!t@%5SDdp!#6p%D!<YaV8PQDdQDc!sk%!#>05!&Kf%7e!$<i0!~D9H!$~D+!~A/k!~A:I!~A1o!~A:I!~A<K!~A:I!#;\-b!#8KNJO4SDe!#;\-I!{f&Y!#;\bI!~f2D!t#&T!~f2e!~f3h!~f2e!~f6!wV9IO4!~}KJ!~}+f!vNOKO4SDgO3SDh!#3?2!$Rq&Z!#;s&i!#3BSL!#3B;J!#3BWLO4SDj!#3E'k!#3EJf!#3E,h!#;sAg!#;s?!u;0!6|-98J!#:@Ae!#:@3hQDi!zX]J!zX2!#D7'!zX2g!zX3i!zX2g!zXLJ!zXMK!zX+l!#:W9jO3SDm!z>3K!u<&[!#:WYM!z;<K!z;XM!#:W,n!z8Kl!z8-m!#:W-k!yv7!#:UQEp+08GO2SD!%_YD8!&G\f8K!t@%5SDp!#4N&D!%_YV8TQDpQDo!sk%!#:U5!&G\%7i!#Q_+p+04!2rC98L!#9#-n!#5WNNO4SDq!#9#-!$Lj&]!#9#bM!}M2H!t#&X!}M2q!}M3l!}M2q!}MLM!}MMN!}M+r!vNOOO4SDsO3SDt!}g3!$B6&^!#9#&u!}jTP!}j<N!}jXPO4SDv!}m+w!}mKr!}m-t!#9#As!#9#=Q!#8S<q!#8S3tQDu!z+]N!z+2!#A-'!z+2s!z+3m!z+2s!z+LN!z+MO!z++x!#8S9vO3SDy!yj3O!u<&_!#8SYQ!yg<O!ygXQO4SDz!x`+!ydIx!yd-y!#8S-w!yJ5!#8QQIp+08KO2SD!0:hD8!&A~f8O!t@%5SD|!#3x&D!0:hV8XQD|QD{!sk%!#8Q5!&A~%7!/c%%4QDw!yQ:z!#7e-P!yH&`!#7ebQ!|_2L!t#&\!%_[E8RO4SD}!|y240!|y2}!|yLQ!|yMR!|y+~O1SE0!#8&LSO4SE1O3SE2!}>3!$6;&b!}>ZT!}><R!}>XT!#Bk'!};K~!};,E2!#7y@E1!#7y;QD~p+02Xp+07d!%Cq+!1QO<!vs%3O1Q25QE3!}1$!%RT=!sU%4!w&$!;w?$!37m&p+03nO2SE!'hn%1uQ2;QE5O1SE6O2SE7!<3O9KQ1!<,&&1uO2SE8QE5QE6!s:&E6O2O<p+03:O4QE7!<5G98ZO2O2SE9!<8p^8!=Fp$2SE:O2SE!-%1%2;QE9O1SE<Q1HQ!<8h$E:O1SE=O2SE>O2SE?!uS9E9QE<!u?'<O2QE;QE!;|RJ!<8Y&dQE:QE=!sm'=!<5a$p!36A%E?!v0;[!v0%@!<8Q'8\O2SEA!uL,@O1SEB!t<$!<8I%8\O1O2SECO2SED!uK:@QEB!t\'BO2QEAQEC!<8IQk!t;$!tC,!<#$-!tS%!u['bO4QED!<8A%5pQ5tp!/+3%!<5]'5xQ5z!'tg$!<2f,5}Q60p!+Yp%!<1?'62Q63p!+::%!<05'65Q66p!'u2$!</'48b!</'2EE!<'C2EF!<'C@8b!</'&EG!;t;$EH!;v[$EI!w-:FQEH!vuKEEQEG!<'CL8b!td/!wA-bO!</'g86O4QEI!vf3c!</'2EJ!vf4K!vfBc!</'&EL!vf&M!vf&N!vf:KQEM!vfLJQEL!vfNc!td/!vf-cO!</'g88O4QENQ!<+L$6SQ6PQ!<#YZ8`!#54&O!%d5$26Q2;QEO!w+$6Tp+08g!s@-!s6&O!<#&/4<O2SEP!sg0P!sK-!#410h!#41$Q!sU0Q!sz38aO2SE!<$|-QE!<$z%XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ!;}P,6hQ6iQ6jQ6kQ6lQ6mQ6nQ6pQ6rQ6uQ6yQ6}Q!;ym'1iQ2QO1SESO2SET!;xG+E!-}X%!;xG'!sH%U!#<]&SEV!s/'W!;xG/ES!;xG3EX!;xG/EUO2SEY!se%!;xG%EZ!t_&=IO2SE[!tW,=I!tW+=J!tL,\!s/']!tL0=I!tL5^!tL0=JO2SE_!tL1`Q71Q73Q74Q76Q78Q7;Q7<Q7>!td&:^O2SEa!td,:^!td+:_!td,b!s/'c!td0:^!td5d!td0:_O2SEe!td1fQ7@Q!;z],!;z8,g01FiSEg!;z=&Q7IQEbQ7JQ7:Q7KQ72f@!;yo$EhQE\fC!s3&iQEVfF!s3&j!;z1-!}|$7Yp-0p-!~W-!s%/3dQ7[g01>ESEkg01?1SEl!0;M$VE!s-&n!~e$UO2g01?ZSEmQ11Q5HO2SEnO3Q!sV$Q!s<&GO2SEo!s:1FO2SEp!s:1CO2SEq!s4'AQ5B!#6+$rO3SE!#Rq$3g01AASEtO2Q7ZQ7[!#Dn$!;yB&1AmSEu!sy$!s+4!;yZ$!}b$vf7!s;06O2SEwf3g01BKSExQ11O1O4O4f7Q!s4+!sZ+!s8&!s6,!sp-4O2SEy!s]0!sW+O4!sy'!tp5!sy3!s6+!s}%7O2SEz!t`X5O2SE{!s]3!t`/O4Q!;|\+lKSE|!;zw+aQ7b!s%$cQ7_!s=9d!t:$!;|U$DQ!@,u$SE}Q7g!;|/&!v}$~O4Q7kO7Q1{Q7bO1Q!t59g01BiSF0!tQUE~g010kSF!t\+!@#J'7O1O1SF2!ti$F3!tX&g02hHSF4!sz7f9O6SF5!t}D!v4BhQ11QF3!t_-!s%%!?|t&2SF6O3Q7gg02X6SF7!s\$!vT%UO2SF8QE}O3!vYI!whH9O2SF9QF1g01EbSF:!sB-xO2Q!<$w$!t=f!u;%BO2QF1QF9!szJ!xg\CMSF;!zE,!xZ'<!tF'!sh@F<!ts$6!sS&!uqbE~Q!tY,!@-l-6!zE%=O1SF>O1O2!v33!zJ::O6SF?O8!s$/Q7lQ7mpB212:!s+$;!s+$<pB012=i2z4__x!$t'$zi2{4__x!0m6${i2|4__x!;|q$|i2}4__x5!s4$}i2~4__x!<f>$~i304__x7pB0130i314__!;W>$31i324__!;WZ$32!#9D>1OQ11f!+:/$SF@Q2!&%@%f4O2SFAf8O!@6A'Hf5f7!#TK&f8O2SFBO3Q1Gf4Q2>f3!<-K$!#OA$Bf5!#fZ%8Q26f!,H]$f9!5M|&!s;$8O2f?!#<Z'!s+G12=!s+$z!s+${!s+$|!s+$}!s+$~pB113!sP$31!s+$2f0QEg!ta$!#V}99LO4SFCO1SFD!#Vv>!sN%!4cm$FEQ25Q!s[%Fp+09HQFDQ1_!=%#%Wf!=Ub$fhp!#rp&Op+08\p,3HA0O@!x{$>!s+$?i33!</2%6pB2133i34!s7&4!s7$4i35!s7&2!s7$!<,o$!sk%A!s+$B!y$$C!s+$!<1N20!<1N+!sR$!<2f$F!s+$!<13%!s+$H!sv-I!t0-J!tB%i36!tS&3!s7$6!tj'7!s=&!td$37p!u:&8!s=&!s7%8i39!<0o$!sM%!<0f$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+-^!s+4_!s+-`!s+$ai3:2L!vQ$3:i3;3Hhv!s3$;i3<1E!|g$<QE0eQE0g0160SFG!#bV+E!%H/'!0c+'!#c<8!&rX%3SFH!#_N&!#^b:!}Y&IO2f0g03TcSFJQFHQFIp+06?O3O4!$dp9SO4fGf0O1!%%sbU!%H$5_!%H$9!t:cV!t:6`!t:8!#m#QPp+08RO2SF!>KQD8!?cef8V!t@%5SFLp!#ep$QF!>KQV8_QFLQFK!sk%!#m#5X!#m#$84O!=Z{$!w>WX!w>6b!w>2!s{T!3Mv%!uZ&f1!#lc0c!t,'1O1O!3ghQ8T!wm%2SF!?oZD8!3HKf8Z!t@%5SFN!vO&QF!?oZV8cQFNQFM!sk%!x=6!3HK%88!$'i'!w7L[!w71!#pt1f!w7'4!w7$5;!t$N]!t$$!sV/!tf/f0!tC,6O2SFOO3i3=1opB013=f1!sE+!w}+!}F$0O6!uW2FP!sp,5O2O3g04:SSFQ!sK-!tw&!t[/!s1&!s_&0f!{~%n10113=!#oa&w00i3>1e!tc$>!ta0WO2QFOf!t^%!s=-f!%1a$!s8,Xf7!vY$!s8,Y!t]'!w,'k!|E0!{>R\p+08^O2SF!%v1D8!2snf8b!t@%5SF!s5$`O4QF!%v1WkQFSQFR!sk%!{>6!2sn%8@O:i3?5EoutppB113?i3@3o!#F5%@!vg,j!%s@,YO1O3fPf=!#<F?!-y[&p+08!#[9%!#FG&p+053!#wS%k!#tD<!&BB&!|,%!tU$l!#GW'p+055!<NE$!sg<cO4O1SFTO2O!#IR$rf0!u>-[O1f1!{\&!sv$4Q!@YY'!sF&!t&=b!tk,!<P&$!s`/\O1QFTO2!t|06f0!tU&5!{z%^p+085!tO/5!s=$!sz'p+08_!si$!57U%8f!5N^A8eO4SFU!~c$7}QF!7=+>8e!5N^R!:[y$O!#}j:e!5N^:!t8$!4Yp%4!5Nd9!sd%4!sd=4!5Ng9!sE'kp!6nw&!5Np9!t0%7!si>Gp+04!5Nv9!sd%!5Nv=8e!5Nv,p+04!5Ny7!s?&!%}`$!5O#$!%};?f!zU$p+050f!{g%p!5MH&dp+04`p+04Tp!7w/&Lp+04!|e$DOA!#Ea9g!%'SAh!%:'LiO4SFV!%'M7f!%_7%53Q22QFVO!%'J5!#73Obp+08dO2SF!>J?D8!=x_f8h!t@%5SFX!wQ$O4QF!>J?V91QFXQFW!sk%!#735!=x_%8FO:i3A2F3pB113Ai3B7Hfields!s7$Bi3C2GH!s2$Ci3D4nxt!#7N$D!#3$+!5jCB8dO4SFYO!#3c%7}QFY!#3'>!5jFS8!5jF?8!5jF;!t8$!4|^%4n!#3'9!5jL;!sd&4R!#3'9!sE&jp+04Np!8cX$6!t0<7!si>Fp+04!z6;!5j^B8d!#3'1>!#3':>!#3'&:!#3'De!#6[+p+08!~r$kp!5;7&cp!5cQ&Sp!#5y'p!#5E&C!#3-;f!#3-Ag!#3-LhO4SFZO!%7U98c!#31%2Q22QFZ!#314p!=yQ%88!$4<GgO4SF[!$4<$F[O!$4<B!&Jr%g049ZSF\Q1OQ4lQ2l!sR%!t;$^!uL:g047:SF]O4!sV/p+08a!$9%2!#IA8!2p-$2O4SF^O3Q4mQ4lQF^g04;0SF_!xc5!4`V78hO6O3g05WW!sXL!ts$fEp+08;O9!tJ-!$#8Sh!=sJ$g05XkSF`Q!=t^>8o!#Bj'4SFa!t:TiO2O6SFbO3!t/&4lf0!slTj!sl%c!sl+!tu391!tu,f1!zp'pB1122SFdO2g05YDSFe!uc@90!sl,Q!t<-!u&Xk!=wP%!t9:2!u#=f0O3i3E5lemmapB013Eg05Z5SFf!x`$aQFbO3!1CO$2QFdf0!{33c!{3I!-X6%SFgO4f1O2i3F5HlivepB213FQ!>:j7p!$3F%!t0H!&P+%O4!yi/n!}t%5ZW!<v_&AF!z%$!vU$!t5-cO1QFgp+06Jf0O8!#j:'!sI1!#YR%G!#IH0!sb%O2SFhQ2>!=h?,8oO2Q!>|p%:NQ1GQF!'IB$!1?_9:!1?_3SFiO1SFjO2Q1Gg03VLSF!u,2!$E'-!u%3d!u%;d!vtK!-P:%O2SFl!uS190!uS4lQ!tx&Q!ts0d!ts'!#C]Qfp!#3H$SFm!#C]D!>3jf8l!t@%5SFnp!zs%QFm!#C]V5QFnQFm!sk%!#C]5!>3j%8J!&Ju&!w}0f!w};g!w}Kn!w},o!w}23!w}4o!w}9g!w}'p,5Hheap!=r@%91!xl$!#4TS!>2]$Fp!=rC/p+066O8Q!4tV$3cQ1GQ8H!=q}-bSFqg05[lSF!#[~%!#EK&FpO3O3Q!#9M$3cQFqQ!sI3!trR90!#6H$SFsO3Q3c!#4E$f0!s~d1!ur%tO3SFuO3QFqf!~<$v!#940wO2Q!#9/$!uE&u!tUq2!uU%O3Q!tH1!#V|&3EQFf!tJ'sO3f0O2QFwf0!#7@2!#Ig,1!#8`2j!zaH91!#@m+xO3O1SFyQ1HQFy!&Sc,1Q!sB$!sK$zg05]7!xp2tQFxf8O!$Oy%!<Xt&QFzO3!yZ&!#Yy%!&ajC9!t3$!+Cq$!&amQ!sa%|!#Zq,f!-Q>?93O4SF}O2SF~!#[<&!tu&3k!sj+!u%/f0!tfBF}O2Q!st/U!sh&2UQF|O2SG!x8${p+06^O6!whI!-2l%SG1fyfNO!#^M'QG1QG0O3!#@o@9!#@o,1OQ1BQ4lO1SG2f1!zvT5!|M$G3!#Ea$!#>g,Q1_Q2RO4SG!#>5-9;O2O3SG!=<7&+062Q1OQG2Q7Z!tU&6!tST3!tS%7!#kq$G2Q!sjV4!sj%8!#c>$!sj%G2!v;%p-0f0Q6{QEgi3G1l!#j4$G!xR%!xU$!}f$013>g01<USG9QG3f0O6QEgg04:4QG5f0O!=-'$!$#U&0O!<]S$DQ4lQG2!#BG8!~,/f1O3O!&]x-!s8%!v~0!>/N$!xm@@!#EK/!vQ'3dQ4lf3f2O3!vZT;!#Fd%!sp/4f3!spV<!wL%:O3QFQ!wL$2!wL+QG2f0f5f0!wE212w13G!wE%!tK&5f4!tKV=!tK%;!#o'%QG2f4Q!#O5K9=!uz$!u,%!x@%!u,%4lf0f7f1!u,E6f5!u,V>O2O6!#j1&4lf6!#RdD9>O4QF]!%5;&4lf7!s[F?!s[+!#vT$4lf8!s]F@!t:,5=Q!#TSF9A!sY&Q4l!wO&9!wONBO6O3SG<!#Vs&!#6PF!+{h,!#8k;!sJ%3SG=!}bF2!}b42!}b3IO2SG>!#68'!#6#0JO2SG?O3pB112Di3H3ElopB113H!#>^&012w!v=&8!v=NAO6!x0$G<Q5=QG2!saNCO!#5k$!vvMD!vvFDO4SG@!#4g$!vvC!ySFEO4SGA!yV$SGB!wM3Q!s9$4QG?!w?:KO2SGC!w?'!w8'013GQ!xgG!toFD!{D&SGD!tl5D!tl%>!#sU'!t1&GAO1Q11!tO2f0!|6%!u#%!>=i&_p+043O6!#=%5!sT%?O3f!$:4$D!#9y$!uW$Hf:f0O!=B+$Di3I2H!$@d$If9!s>,!sV$C!#:[$2!#:e'!s@/f9f!#9W&Ci3J2_!v]%J!t8-G!s2$2f3f2f1f0O4n2002!#5s$0102014112!s7'00!z3&G2f0QG8!x#:!,R2,!wv'7O1f0Q5UQG2QG8O2!ty'!sf88!sf$,4HAlo!#OF$!vO&2SGE!>?/+BP!#WW,!=O=%!=Oe0p,5HartEp+05L!#WX$7LQ1GQ3eQ2GO2SGF!#PS$7LQG!@i2Q!#OI$3O2SGG!#T%C9!&_2f97!t@%5SGHp+095O4QGG!#T%V@QGHQGG!sk%!#T%49!&_2%8!&_2$!v;$g00L!tD$A!sg$p+09?p+09<p+09;!xd$p+08Sp+08RO8!#S>%3e!A_U$GIQ1GQ2S!=Uy%O2!$tg44UO2SGJ!$tg-GJO1SG!~e$L!$tg>E8QGJQGK!#II%GK!$t\&aO4QGL!$qR99A!#I0$M!$t\/G:O2SGNO2SGO!$q['GMO1SGP!$t%+GNO1SGQO2SGRO2SGS!tm9GMQGP!td'PO2QGOQGR!$t%SGNQGQ!sm'Q!$qL'62O4QGS!uU;B!uU%T!$t%'9CO2SGU!uL,TO1SGV!$t%-9!=dS$GWO2SGX!uK:TQGV!t\'VO2SGYQGUQGW!$t+U9C!tF,!$l%-!tV%!u^'IO4QGX!$t+17>!$t+67@!$t+7Y!$t+7^!$t+7c!$t+69I!$t+2GZ!$pD2G[!$pD@9I!$t+&G\!$pD$G]!$pD$G^!w1:[QG]!vuKGZQG\!$pDL9I!td/!wA-!Ap,1!$t+[]O4QG^!vf3J!$t+2G_!vf4`!vfBJ!$t+&Ga!vf&b!vf&c!vf:`QGb!vfL_QGa!vfNJ!td/!vf-!uC&d!$t/e_O4QGc!$t/g9G!$t/%Ge!$rJ-GeO!$ro,1!sO&SGf!sK0!#eK$6Tp+09!$tn-!s6&O2SGg!$tW/dO2SGhO1SGi!sm-h!sQ%j!$t]69P!#4e$k!tG0kO!$t]1!#I%$l!sK0lO!$t]~!$t]%ETQEWQEXQEZQE[QE]QE^Q!$qn=EaQEcQEdQ!$pT>!u;,!wD+h!#>j$SGm!$pi<QEhQE\QEiQEVQ!$pT09KO1Q7YQ11!$nE&!$nC&Q7]!$jm&!$at[1Q7f!$aR%SGn!$aU'Gn!$a-BSGoQ11!%7}$!=gA$2SGp!$]t-SGqf0!v$/:3O2O1SGrf[!#ZU%!$[}%pB213!$Z%$!$[m$!$[\~!$[\;p!$[Q,p!$[F,p!$[;%!=el%!sH%Kp!$[A~!$[AmpB213:!zU&1p!zR&:!}Q%seQGs!#CG5VO2SGt!#CG/tO1SGuO2SGv!#CGBtQG!%99&Gu!#CG&bO4QGv!t:&!#@Y$!#C0+;O2SGwO2SGx!tC%!#@Z%!#C$$wO1SGyO2SGzO2SG{!#@[>GYQGxQGz!#BxTwQGy!u+'y!#@@+3O4QG{!#Bx:C!vf%|!#Bx+DO2SG}!#Bx+|O1SG~!#Bx/D!~m$H0O2SH1!uC:|QG~!t\'~O2QG}QH0!#BuVD!tC,!#:r/!tS&!u^+JO4QH1!#Bx2?!#Bx7A!#Bx7Z!#Bx7_!#Bx7d!#Bx7J!#Bx2H3!#?82H4!#?8FlO2SH5!#?8$H!>/[%H!%A$9H4QH6!vxKH3QH5!#?8Y!#>~-!#Bi[^O4QH7!vW3K!#Bi2H8!vW49!vWBK!#Bi&H:!vW&;!vW&<!vW:9QH;!vWL8QH:!vWNK!td/!zu-!u1$!#Bfe`O4QH<!#BfhH!#Bf%H=!#@S-H=!#BA1GgQGiQ!#Ab'!#7/$IO2SH>!s^0>!#AX,!#3t0QO2O2SH?!sU0?!#B/3JO2SH@!sK0@!#B/~!#B/~EQ!#AmZL!#Am$GoQGqf0QGrfY!#?\~!#?\xp!#?R~!#?Rz!#?=%!~?+!%7N&QEk!%6D0DO2SHA!s:'q!s/'r!sF'BO2SHBO3SHCO3SHDO3SHEQ!%6P0SHF!#G6'!%4V/yf2!%3C+SHGf!%3m&3O2SHHO4SHI!#Gef!%&[$7O2SHJ!#Gp&HK!%']c!%4W-6!#7h$L!t,+M!%2Je!>2l&QHLO3SHNQHJO3SHOQ!%4D/!tI&P!%+n2!t/AfQF1Q!s[+SHQ!%+xF!s+$!?%{${!s+$|SH!>lX'!s%%GQ26!x-%SQHS!#:`'f2f4O2f5O2f!1n-$f3f4O2SHT!%&R10!%&X<SHUf0!Adn/!Aev9KO1p+09Ep!+~d&Sp+08[O!>/g$>Q1Gp+09D!AeR1Q5@Q1M!s@'!#<v-SHV!#DZ$p!#C+&oO!>\o9!#CU1H2!#:}7!#>[2D!#>[3W!#>[3X!#>[AD!#>['Y!#>[%Z!#>[%[!#>[9XQHZ!#>[KWQHY!#>[M!u{;!#>L[YO4QH[!#=B%E!#X]1E!#<&-!#;v$dQ6eQHRQHUf0!t'$uQ5o!#Cq+f1f2f5!y$'!s+$!#6n:]O4QHV!#<5:f1!%G>$H\QEVf4!s3$Q6x!%4o<!#6h4!%FK%g02VlSH]!s1%WU!sT$X!~>+^QEp!%G22EO2SH_QHEO3SH`O3O3Q!%FK8!%F@;8O2f4!%CT,2QEw!%E=$!sQ%{f3QEzO4SHa!%C`+!#5%^!#4e$jO2SHb!s4'!u=$cO3QF1g03QVSH!%<7$8Q14Q2Q!#9:$e!%@FlF=O2SHfQ7g!#6a+!tY&8O2SHg!%@DK!%?HXQF1QHg!t1'F?!uKbHfQF!v~'HbQHJ!%BSi!sw%JQHLO3Q7gQHc!s}gHP!uu$L!#:MP!#;P'PO3SHh!si$!y$'!%@XL!#:^4!s+$}!s+$~pB!%@$$L4__x8!s4$L!s+$1!~+?1GQ1Hf6f4O2QEUO!$+U%f6!>~u$!?MK$!%@4'9O2f!,L:$f8Q1Hf9!87q%!$`v&f7f6O2f8!%@6$6f7O2SHi!t2+!s5$jQ!%YG+!s+D!%?iNL!s+$1!$N~$!&0e79FO4SHkQ6wO2QHkQ2@!'qu89!:rH$l!BPK'!#7K$2SH!#{X$p+09B!'r;;9FO4O1SHmp!B%w&Dp!A`O%!%@#$S!#{u$?!#7c$i3M!%=S$2!%;E$Mi3N!s7%1!#Hk$Ni3O!s7&!#I0$O!s='P!s=&9!s7$P!se%!#<G%!tl<?!'s:%9;O2Q7RO2SHneQHnQ1@g007mSHoQ!AZR0Q1_Q1!BMN'YO1SHpO2SHqO4Q7ZQ3cO1SHrO3SH!$7/$f0O3SHtg03`hSHu!$oT$9Cf1O3SHvQ5<Q1Uf2O2SHw!$os$f3!$op&>!$hg;9DO4SHx!u1%@O2!$hV$!$#>$!s5%Q7}Q!sG/!$p6:9D!$p6R!:,q$O1QG@!$ow8!sy$+05Rp+05!;,]99D!$ow:!sd'2!$ow8!sE'Jp+04np+04j!$ow8!t0%7!si=4fp+05!;,o9!sd%!$ow=9D!$ow1^!$ow:^!$ow&ZOJO4SHyg05^Dp+09Lp+09Kp+09Jp+09Gp+09Ff4p+09E!$-G9Ep+09AO5SHzp+09!&`J%!};%AO2p+05Sp!5zz&Kp!6-h&!s'$!6D^$p!6F4&7p!$q3-!$q-$!$q36[p!86;&!}a$]p!3`B%4KfOp!'|8/;p!'|3/k!$52&g05_i!vi>!uK%!u20!uH$!u7-!u2,!u$2!t{%!tX$71!#3Q$EQ5!6gJ%QGAO2Q5Ug05aBSH{!s<%O1!&%=89EO4!sU$Q!sP-!$=i8!sP+!?{E+!|A%O2SH|!|F:!s['g05bP!sA,O2!&%|8!t3,!&+{:!sH0!$V68!sj03!sHA>QH|O1g05c_!sOAPg05dk!t=C!#3u8EO4SH}!sK%G2!#a2SE!#a2$g05f8!t,8!ya'3op!-st&!y,%f5O:g05gMSH~!s`@!s[/O8Oji3Q3G!$>E%Qi3R3MI!s3%Ri3S3WM!s3%Si3T3MU!s3%Ti3U2m!s2%UQ1@QHtQHvQHwQHy!Aoz$!~Z4f4QHzO6!#><>!sq&oQ!#9P$Cf0O3SI0Q5=Q1PQ1Q!s+$P!$TW$!81l-!Bfb$3!>ht$2:p!$2C%!&5V+Q2!#y'$?f0O2O1SI1Q!BgV1!sZ%2SI2!#A9$!sx%Q!Bg\&I2O2SI3f!4@g$2i3V4re!>2y$3VO!&2p+!#:n8!#5A9Dp+09@O5SI4!+7\$!$Se%!|x&p!#?]$Z!},%3O2n0!Ap,'10!$J9$3g015VSI5!v'32!v'/B!v'1!ut9BO2SI6!ut-2!ut,6O2SI7!ut'!ul%!u3$QFG!sT&1!t?/A!wD9!uf%2O!tN8AO2SI8O2O3SI9!s{'!tQ,8O2SI!t'$@O4SI;O2g016KSI<!vi$!tN4p+08OQ1!B?~%!sC%1VQ1<f0O2SI!10#%I=!t0+!ts'!vR-!'U0$2O2!%@4$!sI3!$9?$1!s@$!t33!yF$!,bS%I>!t3'f!&Y}%!x&$5f0QI2g018Q!st'6!so51O2SI!-nb%I?QI3O2O2f3f2!wA$4!$ne&_Q!t<-Hq!t5$1Q6{!#l6/!{G$!#l6/I!#l6$1!#ULC!%t]&HAQHBO3SIA!#Tl&!#Uv9QH_!sY,EsO3SIB!#UI5!#UK:y!#U2%SIC!#U51!#eX'IDO4SIE!#U=B!#cbD!#RuVH!#bp0!#PSD;!#QX&fQHcO3SIFO!%k8Ig01DWSIG!#Rr[fQHJO3!$0i/!#QvI!%o0%RO2SIHO3SII!ul$f!u1K!v5BLQ7gQ!%q=$HJ!v5$!#Sm1g01FESIJ!w}OHQ!wSM!uY+HpO2SIK!tO+O7SILO6SIMO8O8SIN!#T\bQ!#T9726f!&D~&Gf!s2&8f2!#SE$!'_V%!$L]%1Hf7f5O2!>u^$!s6$2!w`&O!8X=%!#Ty$5Q2>!#T'$!#Ty&f4f5O2SIPQ28f5Q1Hf4!ug$!s[$Eg!#<z4SIQ!#TGRf0!#4c%!#7u&FO2SIR!#84&!#8P-E!#63$VQ1<f4O2Q1_f1f2f=p+08SO!vx%!#cj$ZQG9O4g01GFSISQHsQI>O2eO2i3W2HxpB213WpB0!s+&22O6QFGQI9QI;p+08NQ!#8l'Q!#92%p+08M!#8e'QI7Q!#8Y/QI7!tz0A!#8R+f2f1!#6r3!#7?+!#6r:BO2SIT!#6r/T!#6rI!#6H,IA!#6:+!#7A4IB!#6V>!#5yD!#5WVIF!#5WYIFQHL!|w-!#u/e!#`y4!}gx!%+@&f5f4O2SIUf1!}g%1!yP$Uf!%2%&!~8%!}&$VQ!|Z]Hl!|M7D!|M-3!|M%2f:f<p+08R!|M6Q!|H&?O!9C{&!|<,!&/%$p,2hbp+08\O6g00B5SIWf!$[o:Cp+09?O5SIX!|/%3SIY!%`z$Tp!#J,'I0QIY!#IO0!#5V4!{X5!#}H&H]!s+$^QErO3!#?W%Z!#mEBICf1QHaO4SI[!#lj_HN!#hp+!#g}+cO3SI\QHb!#h~h!#l?-HbQHP!s}5!#=rFh!#if$!t~+I\QHf!|l,!#h2gQ!x&8!{q%!?0f%HQ1H!#{j%I]!#gL-!#h$$7!|%$3Q!#|N,3O2SI^!#8O$!s9$5f6O2f!,:Q,!#g<Rf0QI6QI8!%,@+!,zU5!C6x$!$e'%!-9}7!sH%!$c?0SI_!#e89!CEn'I`!tF@!$s`$!tF?!sH%!$d_4?!#fZ<C!tH%ap+08Lp+08QO!$1K$>!#g<>g05hbSIb!#Q\3!#gm>BO4SIc!#QK$>O2g05j0SId!#RH4>Q25Q!sP1k?SIe!t<722!sP/!t5%5O5O5SI!15z$!vp>QIf!vn@!sF$!vl1!z%'QI`QI_O2!#@;+@O2SIgO2SIhO2e!v[?!#5l9B!u:%5SIi!u/Ei!u/Bi!u/6!tg+!#o$4!sw%1HQ2@QIgO2O2SIjeQIj!#T/+!#]@8CO4!s@7!C@'%Ik!}g%I`QIaO2Q2AQI!#ma$8K!s}&H}Q!sL-HmO2QFG!tA<!vY:G!tY%5SIlO4!sv/!wF9I!7of$2SImf!#u@0!#9C'HD!$792In!#Pt2vf1QHHO4SIo!#POCQ!#|Fz;!#yO+SIp!&:a:5O6!$5>P!#8i%P!$6G$Iq!#8[[!#yA2Gf0!#W6$rQ!&93'3O2SIs!#7n$Gf2QI]!#7fF31f0!$4G&!#rb<!wf$tO1!~z%DQ7}QItO1QI`f!zF$X!$zN%>!yHA!#5@PGO4SIuO!#aH&Q!#5;<!sK/!#56;!sK,!t'%5!s$$!{%$eQImeO4i3X4Hf2'!w8$Xi3Y4Hf1!s4%Y!$Ci<!}F$XO!#=,3!$?d3HGf1Q!#Xz$v!$/9eHc!#VL$7gQ!$<s4!s}X!#A?-c!#J:-SIw!#V^bF1Q!$A;'!sr+!$><Z!#AP$!w73!$%C'4f3O2!%;s&11f!&Bs%!|/$xO3SIyQIPQ!$>AN!#@r$f!#dS,D!y]%!#QR$!#J<&I2p+08Rp!$#R&TO8!{}-6!?PF'!$LZ/H\Q7:!~=&!$fET!#5H9!#4p93O6!#4fD;Q!$5^-1l!#7_$z!xz+{!#OE-{!x+G!#4m'27f1!6d|$!1c$&8f1!s2$!wF3!#4F%Q2!3aB<9I!#BT$|O2QI|p+02iO!?I,$>i3Z6__sat!$MC$Zi3[!s6%!&DI$[!s<%Q28!t'=EO4O!ti%!$Qt/H\QE!@1f7!#MZ3!#MQ+!$;{$IO2!$<6+nQ!$;~-!#Vn:EpQIZ!#f&@!#MxbbQ7gQ!&Ta$F8QHfO3SI}!#3Tg!#;B'b!#M,$!~]5!#VfZ;!#5GL!#by:M!#4_F!v#+!v%ic!#ci%1u!xx$F!&V^&1!C\:j!s%:Fi!%d<2!s$SSI~O2SJ0!#SugJQF1!#h:&c!&ZIlfQ7gQ!#BA'SJ1!su+!xr:Gn!#5aG!$>+'!$>-/!#T|}!#T[%!&V=$5!#T\+f2f7O2f4O2QIsQ27QIVQ1Gf5QFBO!#hY+8!?mW$I~!#D5$8Q2>f9!&Vq'!#U_-!$>a17O2SJ2Q28f7QEU!#US5!s+A!#UqL!%E_G!-wY&!$,c8JO4Q1W!&VE$!&WW;JO4O!%og,9C!$TL%fGfHfLp!@vz%!'L&$I!#_[$>!#94&\!#8|$!$_]$\!#8|$!s2%!vO+p!#hc$Q28!s0$!vR&!#8z4!$CJ5!#h,=HB!#h,>HE!#w]K!&jk%2QE{!$Mn-y!#w_/J!}1$!$^#c!#EUi!$H:'f!#5t$!#3vh!&cO%f!#:rpc!#HG%!s}h!#GE%!#jZ&SJ4!#:uY!#Qq<7O6SJ!&lx-!$PP]h!uj'!uKAh!#6==!#6;\!$M'7Gp!#5T%1f5!#5S&!#Rs$!$LS/4!#c_%3QHi!#S>+7!$M2%!~7'QH!-@+%!$L`%!$Lbj!#Sp,G!#EM<!;_W$!CvT&p!$8<&G!#K@+JO!$2q$f?fAp!51E%8Xp!&Sx&[O<!#4t$!#Fh$i3]!#4z$1!s6$]!s<%!uc,!$1M'RO2SJ6!up%J6!#4}&!#Ko6!wG3!#[5+`!$[MAvf1Q!#3zF!%35,!#3P`c!#R~Q!}0v6O6SJ7!#F$[J5!|uBPQF;Q!#N\+J8!~CEGnQI{!}G/!}EW3!$>r$!&pD6:l!}&,1f4O2f2O3QIP!}&,5!#mw$Q27f9!$%B$79O2SJ9!}>%IVQJ9!}-F!}$<!&o=,!%~R&!#T$$SJ:!}:&HQFF!#Tr$!&nY$!$:e3KO2f@p+08Y!|e$p!&nX$5H!so$;!|r/!|h:p!%AZ,J;!|h&;!#RX%g05lO!%U{%C!~E$O2SJ<Q26O2g00DMSJ!&Ti&!s<%3SJ>Q24QJ!$~C$!sD+!si%D!u?$O2!sP&?!sP$?O!,POQ!#3r%O2SJ!7w5D9!'fGf!$E-$GO5SJAp!#U%$QJ!7w5V9TQJAQJ@!sk%!%WU5!'fG%8!'fG,Q!u\%3SJB!%y,%26!zu$O!$E|%!v9$!,=T$2SJC!v+@!7Y0+SJD!%qj'!%y8$P!w''!8HO$SJE!sq@!?pC+SJ!BKB%!wd$!zg%O2SJG!%o[&!tv-QJG!t+&HQ!s]$!&Z1$!$H=&!xwDf0!x3\!%6a$O5SJI!u6+!u$$H!s?%2SJ!/7?$JK!xESWQJIQJJ!s}%:SJL!xH5P!xH&lO:i3^1bpB013^g05loSJM!uf'!uPYM!yf%5SJ!%5d$!uP+G!s?%2SJOO4SJPp+09!7\}%8k!yd0!w?=!D$R-!t\21PQ1Ag05nASJQQ2hQJCO1!yK&!+?M4QJ!4^;%!}B$g05n_SJ!&JO3!,qg'JIO5QJI!vh5LO!7RW$9PQ2r!vq&!{,%g05o!?^K$=!AS'$O1SJSQJ!#_n$!v/$!$SR%1!@:C%QJS!$5r'!#>`'IZ!#ro2JT!#>c6!#Ki,U!#Kg_!#Vf%PQ7f!#>I$!'7%'SJV!#;n'!#VXE!#?%'!#;tH!uo&!#7I&!#mT$!#3s%W!#he&f!&MY-!#:j'f0!|H,!sH%212>O8!s\$!wD&!z;&!s3,GO!&cl&!sH-HO2!s6$`!%85'TQ1ap+09!w}$R!#GB%bQ1cQ1dQ1fQ!DFN-p!#iU&!{V$=Q1hQ1op!%fL399p+098p!%hI&6p+095p+094!DDX0!#;W+NO2SJXO2O2SJY!t},KO2SJZf0Q1tQ!DCe'JXO2SJ[QJZQ1wQ1zp+09!za$2p!&;H'OOp+08oQ1fp+08nQ1|p!{&$!DC8,p+08mO5!~y%p+08b!tF,JO2SJ\!#6P$!vI,S!vI&Rp!%;e$!vIC!vD%p+09<!vI,!vDGp+093!vI;MO2SJ!7}5$J\QJ\!v:1]!s=%!v7+!v2-!v0$!v7%n!v7&m!v7&O!v73lO5g060Kp+09Vp+09Up+09!u|%p!uy+p+09!#5=&!#6&7Op!x3$5SJ^!u1$QHsQ1@!$m@%0!$m@EPO4SJ_!#ZE$LO!$m@&K!s5,Q7}Q!sG/!$m@;P!$m@SP!&^P>9P!&^P:!t8$!7$h'!$c>9P!$mW;!sd&!,h_9!sE'Vp+05:p+05!;SA9!t0%7!si>2p+05!;SG9!w>%`!$mZ@P!$mZ1j!$mZ:j!$mZ&fOJO4i3_2m!#|1$_p!&OV&n!#3}~94QJYQJZQJZ!|;&!#3DifA!#J,$gp!5>9%8ef0!u=$!uCA!%u]+>!uC,!#3/$p!uHE!~w;OO2SJa!#fT$!#4w&LO2SJbQJb!#3+0aO2!s:$!uw'!#3x$p!u|+!uw$90!uw&o!uw&Q!uw,f0!#Dz%!u\>!%x@,!u\,!#5j,p!ua@!u\;PO2SJcO2SJd!u_/MO2SJeQJe!u_1cO2!s:$!u_'!#6^,p+092!u_%1!u_%90!u_&R!u_,Q1bg061kSJfQ1Ug0634SJg!'?U&!A?#f!vR0!wE%QJc!#6$SSO4SJhO1SJip!x{%!#6'%N!s5,Q7}Q!sJ%j!s;'!#6-;!sv$k!#61Q!7u/$1SJl!#649!s|$m!#679!sC$np+05ap+05!;Du9!sM%o!#6=9!sC$pp+05!;D~9!sH%qp+05Yp!8I3'!#6C9!sR$r!#6F9!sC$sp!8aF&!;E>99S!$|zBSO5SJt!#6I/mO3SJu!#6L8mO3O3SJvp+04iOJ!@Ij$3_SJw!ss%G!&ao$`2ms!s@$`!'$x'QJcp!|9%Q11Q!{7$Q!{2~!{2%f0QHsQ!tk+!#35<Bp!#3:'!#35+!#8E,p!#3:?!#35:QO2SJxO2SJyO2SJz!#38+NO2SJ{QJ{!#380!sR$|!s=$!#3;&!#Bx2!#3;$2!#3;%1!#3;%S!#8m,!#U@%g064I!&33+!'Kn,!w3t!#:W$!~&:QO4SJ}!~&RQ!~&'~!~&:QO4SK0!~&:!sC$1p+05_p+05!;`99!sM%2!~&:!sC$3p+05W!}V:!sH$!#@v:!sC$!}Q$!=5y@9QO5SK6!}70kO3SK7!}79k!}7$K8!%'G$,3HA0!s+$8p+08?fLp!'Fi%9VQJd!}&'!#7_<!tu$9O1SK!{:$LQ7}Q!s6%;p+05!;c59!s]%<p!%/6/!;ba9!sR%!|O$Ip!#PW&!%0~$p!#`p&Dp!#bT&!}>-p!}8Op!|86p!~e'R!%#|&6CfMp!&tw%6Ef\p+08af;f:p+02if9f8p+01Mp+06Dp$1OQJap+08_O6f1!&?j$!&?&'`Q11QISQ!Cml3!|p$O4SK>!&_|cP!&_|&f!-ZB+!$wm&lof1O2SK?!$a]%WO!$gK$IS!tEd!BVX$3!$bb$7!$he-f2O2SK@!$ma$!$hf,O2!+9?$!tk-!38,$f3!thpT!th&4O2g065c!8\kS9UO7!tK'!&GD8!4QC$KAQ1HQKA!&B^$KBf5g0676!t;Uf0O6!v`,KA!'^^$8f5QKB!v6&!&H6/!tc9!4;M$11!sp+f0!#nm$8f7Q1H!&HU$!$gJ$!&Zs$!&HV+D!tN/1_f!#vP$f6QGE!tN&!$n80!s~,!$n6-5X!%Zq%]!%Y45!%Uc$]!%Zn%SKC!%Zq;]!sR/!%oQ,]O!{2$D!%W\7fHO4QKC!%}R45!zL$!/e7%!%}R$KEO1SKFO2SKG!%}RAKEQKF!tT&KF!%}R%4>O4QKG!%{J:^O2SKHO2SKI!+7T^9!BO$$2SKJO2SK!2y\%2;QKIO1SKLQ!%~O'KJO1SKMO2SKNO2SKO!uK9KIQKL!uB'LO2QKKQKN!%~WSKJQKM!sm'M!%~W+OO4QKO!v3;_O!wN$P!%~W+`O2SKQ!uL,PO1SKRQ!%~W-`!x`%SO2SKT!uK:PQKR!t\'RO2QKQQKS!%~WV`!tC,!z50!tS$!u['fO4QKT!%~T2[!%~T7]!%~T686!%~T68;!%~T68@!%~T7f!{g,!%~T$KU!%cF2KV!%cFAfO!%~T%KW!%cF$KX!}N&Y!w-:VQKX!vuKKUQKW!%cFMf!td/!wA-fO!&BNg9:O4QKY!vf3g!%g-2K!&F63K!&F6Bg!%g-&K!&F6%K!&F6%K!&F69K[QK!&F6KKZQK!&F6Ng!td/!vf-gO!%~cg9<O4QK^!%~chd!#54&_!%$'-K_O!%~c+k!%hG1!&@y35@O2SK`!sg0`!sK-!#410l!#41$a!sU0a!sz39eO2SKb!sK0bO1!%~l~!%~lig019mSKcQ1!A/Q$!'A5+7!/wY2_Q1HQ:ZQ7?g01:kSKd!s['O2Q7A!&];+g01;HSK!'I2$?Q5UQ7Gg01;!{I$f!$,}$!s^$!Dd:$Q7BQ28Q7A!sr'G9g01=1SKg!t/'SKheQKhQKc!A7w&!tv,1!0B,2W!tv&1uQKd!sV'O2Q2J!tq,QKe!s@%Q!t_+1u!t_+6q!s:$J!s`'G9QKg!A9A'KieQKi!&&E7!#@|-!3iN$fk!#@|'!A2Q'5Q6{Q6zf>!$hi$pB012EQ6zQEepB112Ef?!%nc$Ebf8!sR&C!sR37!#vB$EfD!sR%7:f;!sR&H!sR45!sR&I!sR&2f>!sR&M!tR4_!sR&N!tR&\fA!sR&R!sR4Y!sR&S!sR&VfD!sR&W!sR36~!sR&X!%q7'!%ah%2=!x&+!%RM7:`!'HiK:aO4SKjO1SKkQ!'Hl7:\!#au$6kQ22QKjO!'Hl-!Bg#&!6{m&!t-%3p!'o[T:bO4SKl!'o^26!BU{&!->43!B=X&?O!-t:9Kl!zI$!','C:b!-goX!u$%m!v+$!,-k%:<O1!C3V2:ep!C3V5!&2N&:=O!+>k?!$f32!%uJ4!$NR06!$NK+6!+9{-!s4/!&,x-f!ssAHH!sa%!t29!s6,w!+<i%6!tiA{!tW2!tq0!$CAD!%CivII!$Jc'SKnO6!$B%B!tR:!$+T@!&/y&:!#Ms%o!$,D/!tCE!$Mg\Ko!$Et&!$Dq98!$yn/!tNt!+8A'Q!+>&d!&3_'DQF>O1SK!7WX$7g!sA&Kp!+8?4!x4nF6!w|;!%Iv$!$`Kk!$F{<!s%%27QIr!%?8&f0Q!C>I$!%Ht,QF@!s2,27QJ2f8O!$Q;+f6!%wX&OQ11f8!'vV%!s2$Q26O3!sc0Hi!#X%'6!%J/@!$GsV!$`P/!$H#0!#:P:fO4SKqO1SKr!$pQ$28!#7G9!sP$s!sK%Ks!#8L9fO4QKrQ3kp+01G!#ZH$1@p+02Dp!@?a&Fp!$vy%:7!$`V&!s+$?i3a3HclpB213ai3b4Ok2!$ru$bi3c2F!$rq$c!s+$A!s+$!sD%7i3d2zh!s2$d!s+$!$aE$6!s8-!&C^$J!s8,!&B`%I!s8-!&B~$H!s8-!&CD$G!s8%i3e2H6!ye$ei3f2H!$4S$f!&DBB!#Bu/!0r;$fi!#Bu'ei3g2H!u#%gi3h2H!uK%hi3i2H!ui%i!s+$!&Dg$C!s+$D!s+$!&E?v!&E9~!&E9oi3j5Hlv!ACu$3jQG9O4i3k2X!$Y6$k!s+'!%HK&3J!%+H=ISQHsf1O2e!sW,22g068LQHs!#j&%!#ioeOO2O6SKtO3O3O2e!%kB/Qf0O3SKuQ!%}g'Rf1O3SKvg069Y!'%T,+09Wp+09Sf2QHs!'O|&72p+06D!%us$6:kQ1_QHqQHr!#P_-WO2SKw!BHP,!s8%x!#lN%!%N0'_!#k`$8f0!zh&QF\Q27Q!#k]&!Cl'%:Ng03dmSKyf1O1!s5%fB!t?/YO2SKz!#lA${!sG%gQ!tN/!sG$|f!E\C$hbQ!s2%O2SK}O2SK~!tI%!t/&K~QFJQK{QK}QI5!#7i%7z!#7r+!'1=11f0!'8&0[O2SL0!%ZE'1!#l=+5!#l=$!#G:$8!#GB&Q1_!t7,!t-4!vF%!t/0ZO2SL1!t/%!#mg&1H!vo&!t0/Q2RQFG!'/X+Kz!$rC'1_!%RE+!CN;$fP!#hx+Z!#hx;Z!#hx&L!&Dk<Z!sR/!#Yf,Z!#Yf0!#hu-EO4QL!''j6!t9$3!#hu-L3O1SL4O2SL5!#huAL3QL!Azf&L4!#hu&;O4QL5!#eh/L0O2SL6!#hf_!C>P$2SL7O2SL8!#f@'L6O1SL9!#hf+L7O1SL:O2SL;O2SL!&^69L6QL9!u3'9O2QL8QL;!#hfSL7QL:!sm':!#f1+LO4QL<!#hf:\!|,$L=!#hf+]O2SL>!uL,=O1SL?!#hf/!#GS$L@O2SLA!uK:=QL?!t\'?O2QL>QL@!#hfV!#ou-KD!uL'cO4QLA!#hW2X!#hW7Z!#hW73!#hW78!#hW7=!#hW7c!#hW2LB!#do2LC!#doAc!#hW&LD!#do$LE!},&!Ayx9LCQL!AyxKLBQLD!#doMc!td/!~/-!+uE1!#hW[7O4QLF!vf3d!#hW2LG!vf4H!vfBd!#hW&LI!vf&J!vf&K!vf:HQLJ!vfLGQLI!vfNd!td/!vf-dO!#hWh9O4QLK!#hWha!#4}&L!#fr-LLO!#hW+h!#hW1hO!#hW2=O2SLM!sg0MO!#hW:i!#3z$N!sU0N!sz39bO2SL!+zj/L!+zj%!&hE~!&hEz!#<|'!0C2$f_!#<|&!&h[WdO!''J&!#\y5!$^|DIL!#S%'Kn!$]rO!#RA2H!2;j,1Gf1!%u[/1!#R`'!$^/6fj!#L3$!$^&%!s+$!&jc~!&jcp!#LJ~!#LJo!s+$j!+uF%3O!ByH%!#K],<=QKwQ!#I,%O3O8O<i3l3WM!$Tp$li3m3MU!s3%m!s+$_Q1@!$L%7!$:~$M!$K_'L!s5,QK;!s3'3kQJ}QJ~QK0Q!$?#/K2Q!$>K$?Q!$;>$W!$;C+QK4Q!$>%%!$;N$K=QK6QK7Q!$==%!$GN+f0O1!#Ly+Rf1O3!#Lv+Sf2O3!&K\%3O2fCf4!&CK$f3O5Q27!C@\`9Y!'wM&Vf!B}JP!$_E9!s{$PO5SLPO2SLQO6SLR!DtPH9Vp,2mEf4p!Dc%~!Dc%9!uv$1_QLQ!DRV;L!,Ki-!#[J5QLP!-1<,!D+&CLQ!tE$!D'x:9Wp!Cy4H9Yf!,_t%!CfO$K|!CfC;9YO!C]}<!sC$!CVE59[!COK/9!9mR+!#Hm&KzO!CI9+9!Cfc$!CI95KzQ3{QLR!C&%-!s$3!{7eZ!v^+f5!{7g!};$QO5SLSO2SLTO6SLU!{7JW!{7%5!{7~!{7=Wf5!{7$T!{7=T!{7CS!{7P!#YI%!{7;X!{7KZf5!{7/!#X~,ZO!Cn`<9!Cn`>9!Cn`99!Cn`09!Cn`4L1!{C/!CnQ;L1!{C$U!{C=!xf~!xf0Xf!E&C+!{::Vp+09RO5SLVO2OB!E-Eb9\!xQ'Yf7!}&g!#`o$O5SLWO!E-_K9Z!||%8!||~!||=Zf8!w<CXp+09TO5SLXO2SLY!}N=Y!}NCX!}NPY!{@%!}N;[!}NK]f8!}N:]!}N?!Cpj>!s`%!}N6_!}N1]!}N4!#N^,]O2SL!CvR-9^!}]<!CvRNLYO6!~->!zE:[!zE%!D|W~!D|W;9[f9!zEC!x|$UO5SL[O2SL\!zE=\!zEC[!zEP\!to$!zE<\!zEK^f9!zE:^!zE?^!zE?!Cx199!Cx109!Cx1-!$OT$!z-%_!z-;K!DQUNL\!z-=!yW~!yW0\f:!yWCZp+09VO5SL]!#94$!{m8]!{m%;!{m~!{m=^f<!u<C!zL$XO5SL^O2SL_!{m=_!{mC^!{mP_!y_%!{m;_!{mKaf<!{m:a!{m?a!{m?!Cy@99c!{m1aO!#74=aO2SL`!#74-b!|+;L`!|+O_!|+>!yq~!yq2_f=!yqC]p+09YO5SL!v&$b!yq=b!yqCa!yqPb!to$!yq<`!yqKbf=!yq:b!yq?b!yq?b!yq:!D$309!D$3>!#e8$c!yq/!D$3;Lc!yqOb!yq;!yl~!yl0`f>!ylC^p+09ZO5SLd!#I'&!tj~!tj-af?!tjC_p+09[O5SLe!E+gB!sh:`p+09\O5SLfO2SLg!|#Cf!|#Pg!yT%!|#;c!|#Kef@!|#:e!|#?e!|#?e!|#:!D&:09!D&:>9eO2SLh!|#/f!|#<h!|#Og!|#;f1i3n3_!&w,%ni3o4Hgf!s4%o!#i['1!#i[4012Di3p3_!BU\$3p!sSCp!$4-/1!sL4i3q2g!$4f$q!sR$R!s+$S!s+$!&U:$Q!#g+%!&y_8!%CX$p!2Sg'!$x'$8!s2$g06=N!ytA!si$Q!%D<$Qp+077!#vA%!&E%5J^!&~_?!sF&O;Q!&|{$KtO2f<f:f;Q1@QKuQKv!&ySHp+09U!%,M$!&rZ$R!&vQFRO2SLi!&vQ+!sl$!%->'LiO2SLj!&vT0!zQ&!s{$J!49x$!s4$!&xa+Q!&xaBQ!&x\3p+09T!u4/Q!u4>Jx!u#1TQJy!&xH4O!&xH'p+09S!t'/P!&xK<OO!&xK0JcO2O3SLk!sq-QJd!sQ%4SLl!%A{$^QFGQLkQLlp!'0n%8\!&]Q1kO6QI!#X5$p!%KB&PO3SLmeQLmg06>!s|$Tf3!sJ+QQHsf0f>f2f1Q1RQFGQ:NQ!+8]$Hq!uH$!~R$6{Q!#~''!#vh2!&J\D!&qnV!'Cx%!&J:'Ln!%yWGLQIH!&rF1!$MF,!tW:!t&MK!t&4!$M$N!vb,!&o6'0f1!&o6+I!/>g$!&oU,!,n/$L!%$s$!s9%3QHpO2!$=%$!$KH:!$}&$!%u_%,2BffJO!B`m$>!&me%6@F!$@8$!#:<+3!$BI$JO:i3r4HBA!$CO$r!s<$lp!#uP,p+08VOSi3s2H!$In$s!t'$D!%`@]Q!%`;%E!%`;?N!%`;,Q!%`6>NO5QJN!%`64K!%`6&O!%`6%kO:eQJOf1!D;i?!u4J2fQ4o!%dR%JPO3!tz&!uG=4n!sq/4n!sb-SLpO3SLq!uhJLqO5QLq!uh-100Q4o!t-/LpO3!uv8!uoK!Fff3QJP!sw6SLreQLreO8!%jZ?!%jR,!ug%s!sn&s!tg,!%ke$!Dq]$SLtQJDO2!+N:-t2E!zY%tf0O1Q24QJBO1g06AZQ1PQJHg00>`SLuQ!$'A'1OQ1PQ2!$P5%QLuO!$gp+f2!+ar$SL!+ms%Q24Q5T!$e[%!s\$!}1$!s\$!sH%SLwQLv!sF,3!~+$!sF,g06B!%7;$2f0!$'&/!s-%!#:P$!CQi'!tt$Lw!}~$6!s+$2f0!ux%!,~[$212D!,4&%PQLuQJH!%nm'Lu!%nmGQ2ef0!%pU?NO4SLxQ2jO2SLy!z9%KQ!%mXA!wM$^!&Mw;!s%+!&H{2!'/J,HCO!']h=!'m1D!$^79JV!$bcD!'m4a!&p2+P!&%o%L!$`;I!&_A[J!&2eBL!&$n/!&40a!&Br%!&+='J8!&%=e!y02JW!$`s,!9pj&Ixf4O3QHTQ27f8!%8`$79O2SLz!#DW$28!&pF$QLz!&%/`f0QJ:QJc!&2`,Kp+09Mf5!,8X$^p+08`!&$X'!&y^,!&$X4!&@'$!%r>$O2!s5&G!&$Q'6BWQ!|p&g06C9SL{!uf&!s<%3QLyO2!}X=!-Tv&!~U$!sa'J!8F=%!~`Fhf1O1!%zT[R!#3'$5SL!%a$$!%x&'L!s?%2SL}O4O3SL~!%zTR[QL|QL}!s}%:SM0!#3z4T!#3z$90O:f!$ut&K=!uq$SM1!'?N&!vU8RO4!z&$T!#IO'!$6u$!%[S$NQJjQ3kQJkQJlQJmQ!%Y\/JoQ!%Y$&!%Xf4JrQ!%X2-f0QJtQJuQ!%V~125f]!7@|$6!tS,!>2{B9RO4SM2!#Li$MQ7}QM!?a;>9!>2~S9R!%l1?!>2~;!t8$!9>o&\!%Qq9!>3+;!sd'@!%Nx9!sE&Xp+05<p+058!%R<9!>38;!si'!s'$TQ26!%R>@R!%ko1l!%ko:l!%ko&hOJO4g06C\SM3!#Y/$!+ct$!&%o&5Hnobs!|s,!{rQ\!}5:!~`&5!}'&M!s5%2SM4p+09QO:p+09!1dc%!#~`$Wp+09!0Rg$!%hX=!%R6,!%\I+!%R<K!%[`%LjO!%h>,!te$5!%h>2LiO2QM5!%\%+!%Rt2!%\%$3!%\%%2!%\%%T!%\%+SM6O2g06DmSM7!%[w~!%TJ$Q1HQL!%g3'M4!s6$!%gg&SM8!%hUSTO4SM9O1SM!#V-%2SM;!$Cw%O!s8+<Q!%h[$!sP%=!s>+>!~[=!t#$?!~^R!>-F%SM@!~a:!s|$A!~d:!sC$Bp!9`W'!~g:!sM$C!~j:!sC$Dp+05!=y^9!sH%Ep!:>Z&>p+05!=yj9!sR%F!~s:!sC$Gp+056p+05V!~vDTO5SMH!~y0nO3SMI!~|9nO3O3SM!%wy%!$Gw'!sp%Jp!%bc%8ip+08g!%u\E!%\a,!}L,!%\gK!%fo:SO2SMKO2SML!}f/!yu$M!%fl2MKO2QMM!}f,!%]a2!}f%4!}f&3!}f&U!}f/N!%ubF!%_J,!ub,!%_PK!ub;TO2SM!}_$P!ub/QO2SMQQM5!ub1!~@$Q!ub,!%`J2!ub%5!ub&4!ub&V!%ub/!%mL%!#4I~!%{,+H!uh5UO2SMR!&H3$RO2SMS!#8z%P!s8+TQ1HQMR!s6+U!#4rSWO4SMVO!ye,W!#4o%R!s8+X!#4o&!sM/Y!#4l<!sy$Z!#4lQ!=wA%SM[!#4l9!s|$\!#4l9!sC$]p+05ep+05!=ja9!sM%^!#4l9!sC$_p+05!=jj9!sH%`p+05!t9$Ap+05!=jv9!sR%a!#4l9!sC$bp!;Lf&Y!#4lCWO5SMc!#4l-51O3SMd!#4l751!#4l$ep+04m!%v5,M!{T$WOJ!,GO'`g06F@!#A++!{Q~!&,u&!yK9UO4SMg!yKRU!yK'h!yK:!s|$i!yK:!sC$jp+05cp+05_!yK:!sM$k!yK:!sC$lp!%rT$6!sH<m!xw:!sC$np!;\W$!xo?UO5SMo!#:]/oO3SMp!#:]8o!xo%qp!-+N$!%qm0CfPp!-4A%9ZQM!&:3%MOp+09Q!#30<!tz$rO1SMsp+09P!~q$!s6$tp+05C!|C:!s]$up!'z//Wp!#Fp&!'p'1!%qi~!%qi&V!'rX&6GfQp!,X|%6If2p+08ef?f7f>p+02mf=f<p+06Hp$1O!%qH6F!&A#-Y!&A#%!#Hy$O2SMv!#91~!&A1,HQM!ve$PO!&RH&N!s5'1HQMK!s3&SMw!#8l:!x@%QO2SMx!#8M%P!s8+y!sl$t!s6+zQ3kQMgQMhQMiQ!|O0MkQ!{s%CQ!xa%[!xf,QMmQ!{Q&!xq$Q26QMoQMpQ!ze&!#BD0UOJf0O5g03]6SM{!w,+Z!w,&Y!w2$O2SM|!w,~p!&H[,H!|9&Q!w,+O!s5'1H!|M'O2SM}!#<sSVO4SM~O!#|Z'N0!wL&Q!s8+1!#<s&!sM/!&4A=VO4SN3!#6NQV!#6N%N4!#6N9!s|$5!#6N9!sC$6p!9We&!>5E9!sM%7!#6N9!sC$8p+05!>5N9!sH%9p!:-b&@p+05!>5Z9!sR%:!#6z9!sC$;p+05!t>$X!#<sCVO5SN<!#<s/0O3SN=!#<s80O3O3SN>!#Vk$!{C0VO!$-5$6Q7zQ1bQ1bQ27!#E?~!#E?+MSQMTQ!#DW$!#>M%f0OK!#4x-[!|q&Zp!%8W%N?!#LM$f0O2SN@f2O5!$%y%`O2!u9~!u93!&@{&!#GR5VO2SN!+5,$9S!}W+Q!s5&SNBQ1HQNA!sE'!}WSXO4SN!'%8%T!$r3'S!s5,Q7}Q!sG/!}N<!>2lS9!>2l?9!>2l;!t8$!9w='!}B:!>2r;!sd'F!}<:X!&Nv,Bp!&NB$6!t0<7!si>:p+05Z!}3DX!#`f052!#`f952!#`f&n!}&1X!{M3\!{M&[p!$fD%N@f3!{@,!#{<@!#a:P`QLWQNBp+09U!#`g$YQ2sf!;62%!|H~!|H'!#`k&!|H6XO2SN!'Gu%U!|H+S!s5'1HQND!s3&SNE!|HTZO4SNFO!}[,G!|K&U!s8+H!|N'!sM/I!|Q=!sy$J!|TRZ!#:y&K!|W:!s|$!9Sd9!sC%Mp!9WA&!=x<9!sM%N!|`:!sC$Op+05!=xE9!sH%Pp!#kS&Dp!#jw$6!sR<Q!|i:!sC$Rp!#k:&\!|lDZO5SNS!|o04O3SNT!|r94!#:y$Up+050!|u1Z!|u3^!|u&]p!$o{$SNVQN@f5O!-kA%!{_~!#^~,!{_6YO2SNW!{_%V!{_+T!s5&SNX!{b$W!sE'!{_S[O4SN!-?'$9W!#9%'V!s5,!{Y$!sG-!{V<!>$ZS9!>$Z?9!>$Z;!t8$+05ip+05e!{J:!>$`;!sd'I!{D:!sE&ap!;`6'!{A:!>$l;!si'=p+05]!{;D[!#9%15!#9%:5!#9%%51!{21[f1!{21_!{2&^p!$mw%!#AM$1O2SNZf6O5!#9'nd!#s?9[p!#[W$!zo&U!s5%!{,$Y!#9S$]Q2sf!=x1$!|l~!#St'!|l8[O2SN[!te%X!|l+V!s5'1HQN[!s3'!|iS]O4SN\O!}|'!|i&X!s5,!|i$!sG-!|i<!=z2S9]!|i@]!|i<]!zy%kp+05!=m:9!sd%4!sd>!=m=9!sE'cp!+Rc'!|i:]!|i<!si&?p+05_!|iD]!|i27!|i;7!|i'3!|i1]f3!|i1b!|i&!s'$`!|i+4O2SN]f9O5Q7z!HFB%!s/~!s/n@Q1@!s/$!>:Y4!snP!=YH'!v-$Q!#q,$fK!#q+/fJfIfH!#p{$!H>n2f?!#p`'!}\4:9O2SN^!}\$:6O2O2f>!sT&!}f$:4!s?&SN_O2!#pp/1HQN^!s],=!#py$f<f;f:f9!#pm$Z!sR%g06G!~m$`!}F$Q1|f8!&[F-!uT$!~[$8!E#Tn!?aI&!,jV'FSNaO4SNbQ27!D's$f8!#5q%\O4SNc!tW0!#44B::O4SNdO1!u{&!#44$:5!s5,Q7}Q!sG/!#44::!B+DS!<G#$!#44::!B+D;!t8$+06Hp+06D!#448:!B+J;!sd&5h!#448!t''@p!#[H,6!t0<7!t0>\p!9@a$!#44@::!#441T!#44:T!#44&PO!0%Z%!%FS&:;!%,Q&!%FV&!s8&!%FV$8O2SNe!$b}-i3u3j5!%sw$uO2i3v3w4!+s<$vO2i3w3w4!$b^$wO2i3x3w3!#P_$xO2i3y3w2!#5\$yO2i3z3w1!sq%zO2i3{2j!sp%{O2i3|2j!so%|!#QI%_O2i3}2t!sX%}O2i3~2t!%uF$~O2i402t!t'$40O2i412t3!s4$1O2i422x9!s4$2O2i432!/6z$43O2i442!/7L$44O2i452a7!s4$5O2i462a!t>$46O2i472a!t>$47O2i482a!sl%8O2i492a!t>%9O2i4:2a!sz%:O2i4;2a1!s4$;O2i4<2a!uP$4<O2i4=2!-`1$4=O2i4>2t!sP%>O2i4?2t!sP%?O2i4@3xra!s5$@!#BGnhQLe!#@-%Yp!#@I$!#;&$:p+09aQ2sf;!$?L$!#9&~!s/o!#9rxS!#9rp;O2SNf!#9r$8!#9r56!s?+!#9o3f!sZ,!#9o7\Q!#9b$[!#9b7!#8O$!#8=R<O4SNg!#7t$8!#8='7!s5,Q7}Q!sG/!#8=;!B+&S:!B+&?:!B+&;!t8$!8uD'!#8=9!B+0;!sd&5j!#8=9!t'&Bp!#bC,6!t0<7!t0>^p+06>!#8=C<!#8=1V!#8=:V!#8=&R!#8=3=!#8=3!s8%!#830p!#8+%p!#7}%p!#7v%p!#7o%p!#7h%p!#7a%p!#7[%p!#7U1p!#7O%p!#7I%pB!#7C$!s-$!&FH%4!t>&4!&C@%44!s-&!#bh%46!s-&7!s-&!%{L%49!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!#kr%!#4-~!#4-%!s/b!#4mxT!#4m%L!#4mh<O2SNh!#4m$9!#4m57!s?+!#4m3h!sZ,!#4m7]!#4m%\!#4mm=O4SNiO!#Il&!#4m%8!s5,Q7}Q!sG/!#4m;!B'AS:=!#4m?=!#4m;=!#3h$Kp+06G!#4m9=!#4m;!sd%5k!#4m9!t'&Cp+05gp+05c!#4m9=!#4m;!t0&_p+06?!#4mC=!#4m1W!#4m:W!#4m&S!#4m3>!#4m3>!#4m~!#4m~!#4mS!#Cynl!#_B9!%@w$!#_B']!s5%2p+09a!#D=$eQ2sf!=w3%!#5^~!s/f!#6ExV!#6E%N!#6Eh>O2SNj!#6E$;!#6E59!s?&SNk!#6H5j!s]+SNl!#6K8_!#6K%^!#6Km?O4SNmO!#FE+n!#6N%:!s8+o!#6Q&!sM/p!#6T<!sy$q!#6WQ?!#u'&r!#6Z9!s|$s!#6]9!sC$tp!8UU&!As?9!sM%u!#6c9!sC$vp+05m!#6f9!sH$wp+06Ep!#mr,6!sR<x!#6l9!sC$yp!#mY%6A!#6oC?O5SNz!#6r/YO3SN{!#6u8Y!#u'$|p+05U!#6x3@!#6x3@!#6x,SN}!#6{~!#6{~!#6{B!#48f!s/}!#5:xW!#5:%O!#5:0K!#5:Y?O2SN~!#5:$<!#5:5:!s?+!#573~!sZ,!#547`!#54%_!#54m@O4SO0O!#Fd&!#51%;!s5,Q7}Q!sG/!#5';!B%2S!<l9$!#DY;!B%2;!t8$+06Np+06J!#4w9!B%8;!sd&5n!#4q9!t'&Fp!:oN'!#4n9!B%D;!t0'bp+06B!#4hC@!#DY1Z!#DY:Z!#DY&V!#4_3A!#4_3A!#DY~!#DY~!#DYK!#DQm:0!#DQ9gp+09c!#DQ'a!s5%2p+09e!#DQ$iQ2sfC!#DQ~!#DQb!#64xY!#64%Q!#640M!#64YAO2SO1!#64$>!#645<!s?&S!#676O!#E3&O2SO3!#6:8b!#6:%a!#6:mBO4S!,[/%!tj%!1y[%:=!s8+6!#6@&!sM/7!#6C<!sy$8!#6FQB!#DH%O9!#6I9!s|$:!#6L9!sC$;p+06Pp+06!Aq,9!sM%<!#6R9!sC$=p+060!#6U9!sH$>p!#t>%!:Xe$h!#6X9!sR$?!#6[9!sC$!#s}'6D!#6^CBO5SOA!#6a/\O3SOB!#6d8\O3O3SOCp+05X!#6g3C!#6g3C!#DH-OD!#6j~!#6j~!#6j:!#40f!s/t!#5%xZ!#5%%R!#5%0NfJ!#5%WBO2SOE!#5%$?!#5%5=!s?&SOF!#5%5E!s],!#4~7c!#4~%b!#4~mCO4SOGO!#FE&!#4{%>!s5,Q7}Q!sG/!#4u;!A~jS:C!#D:?!A~j;!t8$!8\Z&M!#4i9!A~p;!sd'!9bP9!sE'Ip+05mp+05i!#4`9!A~|;!si&5ep+06E!#4ZCC!#D:1]!#D::]!#D:&Y!#4Q3D!#4Q3D!#D:~!#D:~!#D:C!#D2n4!#D29kp+09g!#D2'e!s5%2p+09i!#D2$mQ2sfG!#D2~!#D2Y!#5~x\!#5~%T!#5~0PfL!#5~WDO2SO!GO`$:A!#5~5?!s?+!#5{3H!sA+SOI!#5~8e!#5~%d!#5~mEO4SOJO!#F7+!13<%:@!s8+L!#6+&!sM/M!#6/<!sy$N!#62QE!#C~&O!#659!s|$!<'79!sC%!8kj$p+06!Ao/9!sM%R!#6>9!sC$!se$3!#6A9!sH$Tp!#r8%5op!#q\$6!sR<U!#6G9!sC$Vp!#qw%6G!#6JCEO5SOW!#6M/_O3SOX!#6P8_!#C~$Yp+05[!#6S3F!#6S3F!#C~/Z!#6V~!#6V~!#6V2!#3}f!s/k!#4mx]!#4m%U!#4m0QfMfI!#4mUEO2SO!$8T$:B!#4m5@!s?&SO\!#4p5[!s],!#4m7f!#4m%e!#4mmFO4SO]O!#E{&!#4j%A!s5,Q7}Q!sG/!#4d;!A|[S!=44$!#Cm;!A|[;!t8$+06Tp+06P!#4X9!A|a;!sd'4!#4R9!sE&Lp!:qY%5l!#4O9!A|m;!si&5hp!:5R$!#4IAF!#Cm1`!#Cm:`!#Cm&\!#4@3G!#4@3G!#Cm~!#Cm~!#Cm;!#Cen8!#Ce9op+09k!#Ce'i!s5%2p+09mO:p+0:1Q2sfK!#Ce~!#CeP!#5mx_!#5m%W!#5m0SfOfK!#5mUGO2SO!$V'%D!#5m5B!s?+!#5j3^!sA+SO_!#5m8h!#5m%g!#5mmHO4SO`O!#Ej+a!#5p%C!s8+b!#5s&!sM/c!#5v<!sy$d!#5yQ!Azi%SOe!#5|9!s|$!;~N9!sC%gp+06Vp+06!Am49!sM%h!#6,9!sC$ip+066!#609!sH$jp!#q;&2p!#p_$6!sR<k!#669!sC$lp!#pz%6J!#69CHO5SOm!#6</bO3SOn!#6?8b!#C\$op+05^!#6B3I!#6B3I!#C\/p!#6E~!#6E~!#6E&!#3uf!s/b!#4\x`!#4\%X!#4\0TfPfL!#4\%H!#4\MHO2SOq!#4\$E!#4\5C!s?+!#4\3q!sZ,!#4Y7i!#4Y%h!#4YmIO4SOrO!#EV&!#4V%D!s5,Q7}Q!sG/!#4P;!AzLS:I!#CH?I!#CH;I!#BC$!9<Q$!#4D9I!#CH;!sd&7!#4>9!sE&Op+063p+05o!#4;9I!#CH;!si%5kp+06K!#45CI!#CH1c!#CH:c!#CH&_!#4+3J!#4+3J!#CH~!#CH~!#CH3!#C@n<!#C@8:3p+09o!#C@'m!s5%!}z$1!#C@$5Q2sfO!#C@~!#C@G!#5Yx!%dC%fZ!#5Y0VfRfN!#5Y%J!#5YMJO2SOs!v]%G!#5Y5E!s?&SOt!#5\5s!s]+SOu!#5_8k!#5_%j!#5_mKO4SOvO!#EH+w!#5b%F!s8+x!#5e&!sM/y!#5h<!sy$z!#5kQK!#C:&{!#5n9!s|$!<5E9!sC%}p!8`r&!Ajw9!sM%~!#5w9KO4SP0p+06!Ak$9!sH%1p!#p;&5p!#o_$6!sR<2!#6$9!sC$3p!#oz%6M!#6'CKO5SP4!#6-/eO3SP5!#618eO3O3SP6p+05a!#643L!#643L!#C:-P7!#67~!#67~!#3pf!s/Y!#4Nxc!#4N%[!#4N0WfSfO!#4N%KfG!#4NKKO2SP8!#4N$H!#4N5F!s?+!#4K2P8!sZ,!#4H7l!#4H%k!#4HmLO4SP9O!#E4&!#4E%G!s5,Q7}Q!sG/!#4?;!Aw~S:!Aw~?:!Aw~;!t8$+06Zp+06V!#439!Ax+;!sd':!#4,9!sE&Rp!;Pd'!#4&9!Ax8;!si&5np+06N!#3|CL!#C%1f!#C%:f!#C%&b!#3s3M!#3s3M!#C%~!#C%~!#C%'!#Byn@!#By97p+0:3!#By&:!{K$3!}r%5!#By$9Q2sfS!#By~!#By>!#5Hxe!#5H%]!#5H0YfUfQ!#5H%!?F>$!#5HHMO2SP:!vT%J!#5H5H!s?&SP;!#5K5:!s]+SP<!#5N8n!#5N%m!#5NmNO4SP=O!#E%'P!3$/%:I!s8+?!#5T&!sM/@!#5W<!sy$A!#5ZQN!#Bp%PB!#5]9!s|$C!#5`9!sC$Dp+06\p+06!Ah|9!sM%E!#5f9!sC$Fp+06!Ai,9!sH%Gp!#o>&8p!#nb$6!sR<H!#5o9!sC$Ip!;aX&P!#5rCNO5SPJ!#5u/hO3SPK!#5x8h!#Bp$Lp+05d!#5{3O!#5{3O!#Bp/M!#5~~!#5~v!#3hf!s/P!#4=xf!#4=%^!#4=0ZfVfR!#4=%!?ob$!#4=HNO2SPN!#4=$K!#4=5I!s?&SPO!#4=5N!s],!#4:7o!#4:%n!#4:mOO4SPPO!#Dm&!#47%J!s5,Q7}Q!sG/!#41;!AuuS:!Auu?:!Auu;!t8$!8hz&Y!#3}9!Au{;!sd'=!#3w9!sE&Up+069p+065!#3t9!Av/;!si'!#PV$!#3nCO!#Bb1i!#Bb:i!#Bb&e!#3e3P!#3e3P!#Bb~!#Bb~9!#BZnD!#BZ9;p+0:7!#BZ'5!s5%!}m$9!#BZ$=Q2sfW!#BZ~!#BZ5!#5:xh!#5:%`!#5:0\fXfT!#5:%!?nD&!#5:FPO2SPQ!vK%M!#5:5K!s?+!#573Q!sA+SPR!#5:7:1!#5:$:0!#5:mQO4SPSO!#D_+!30:%:L!s8+U!#5@&!sM/V!#5C<!sy$W!#5FQ!,,k&PX!#5I9!s|$Y!#5L9!sC$Zp!9>r'!#5O9!sM$[!#5R9!sC$\p+06!,&x9!sH%]p!#nD&;p!#mh$6!sR<^!#5[9!sC$!tx$3p+06S!#5^CQO5SP`!#5a/kO3SPa!#5d8!,-G$Pbp+05g!#5g3R!#5g3R!#BN/c!#5j~!#5jn!#3]f!#4%~!#4%@i!#4%%a!#4%0]fYfU!#4%%!?nn&!#4%FQO2SPd!#4%$N!#4%5L!s?&SPe!#4+5d!s],!#4%72!#4%%1!#4%mRO4SPfO!#DK&!#3~%M!s5,Q7}Q!sG/!#3x;!&gfS:!&gf?:!&gf;!t8$+06`p+06!&gf9:!&gf;!sd'!&gf9!sE'Xp!;ZL&!&gf9:!&gf;!si'!s'$!&gfC:!&gf15!&gf:5!&gf&5h!#3T3S!#3T3S!#B=~!#B=w!#B5nH!#B59?p+0:;O5QNkp+0:=!#B%$AQ2sf[!#B%~!#B%+!#4uxk!#4u%c!#4u0_f[fW!#4u%!BL#&!#4uFSO2SP!$]u$:P!#4u5N!s?+!#4r3g!sA+SPh!#4u84!#4u%3!#4umTO4SP!%KR%PO2SPj!#4x%O!s8+k!#4{&!sM/l!#4~<!sy$m!#5%Q!&j1&Pn!#5+9!s|$o!#5/9!sC$pp+06bp+06!&j19!sM%q!#559!sC$rp+06!&j19!sH%sp!#m;&>p!#l_$6!sR<t!#5>9!sC$up!#lz&!&j1C:TO5SPv!#5D/nO3SPw!#5G8!&j1$Pxp+05j!#5J3U!#5J3U!#Ax/y!#5M~!#5Mf!#3Uf!#3p~!#3p7l!#3p%d!#3p0`f\fX!#3p%!?yt'!#3pETO2SPz!#3p$Q!#3p5O!s?+!#3p3z!sZ,!#3m75!#3m%4!#3mmUO4SP{O!#Cr&!#3j%P!s5,Q7}Q!sG/!#3d;!Aq4S:U!#Ad?!Aq4;!t8$!9E]'!#3X9!Aq:;!sd'!&_R9!sE'[p+06?p+06;!#3O9!AqF;!si'7p+06W!#3ICU!#Ad1o!#Ad:o!#Ad&k!#3@3V!#3@3V!#Ad~!#Ado!#A\nL!#A\9Cp!%Lz$QOFp+0:A!#A\$EQ2sf_!#A\~!#4ayn!#4a%!&y-0!@[?$!#4a%!BHu&F!#4aEVO2SP|!#4a$S!#4a5Q!s?&SP}!#4d5|!s]+SP~!#4g87!#4g%6!#4gmWO4SQ!%HO%SO2SQ!4U0%:R!s8+!#4m&!sM03!#4p<!sy$!#4sR!&vs&Q5!#4v9!s|$!<f~9!sC%7p!8mc&!&vs9!sM%8!#5#9!sC$9p+06!&vs9!sH%:p!#l/&Ap!#kS$6!sR<;!#509!sC$<p!#kn&!&vsC:WO5SQ=!#56-61O3SQ>!#5976!&vs$Q?p+05m!#5<3X!#5<3X!#AV-Q@!#5?~!#5?^!#3Pf!#3b~!#3b-o!#3b%g!#3b0cf_f[!#3b%W!#N9,!#3bBWO2SQ!&b3$:T!#3b5R!s?+!#3_2QA!sZ,!#3\78!#3\%7!#3\mXO4SQBO!#CP&!#3Y%S!s5,Q7}Q!sG/!#3S;!&c'S:!&c'?:!&c';!t8$+06fp+06!&c'9:!&c';!sd'!&c'9!sE'^p!<67'!#3>9!&c';!si':p+06!&c'C:!&c'16!&c':6!&c'&5n!#3/3Y!#3/3Y!#AE~!#AEg!#A=nP!#A=9Gp!%<;%!}2%!|o$C!$aU&:p+0:IQ2sfc!#AIv!#4\xq!#4\%i!#4\0efaf]!#4\%!@1@'fE!#4\CYO2SQ!v0&V!#4\5T!s?&SQD!#4_5C!s]+SQE!#4b8:!#4b%9!#4bmZO4SQ!&fv$!tj%!&gE%:U!s8+H!#4h&!sM/!&gE<!sy%!&gEQ:!&gE&Q!&gE9!s|%!&gE9!sC%Mp+06hp+06!&gE9!sM%!&gE9!sC%Op+06!&gE9!sH%Pp!#k2&Dp!#jV$6!sR<!&gE9!sC%Rp!#jq&!&gEC:ZO5SQ!&gE/64O3SQ!&gE864!#A@$Up+060!#573[!#573[!#A@/V!#5:~!#5:V!#3Hf!#3Q~1bfr!#3Q%j!#3Q0ffbf^!#3Q%Z!#Mm/!#3Q@ZO2SQ!&b2$:W!#3Q5U!s?&SQX!#3Q5W!s],!#3N7;!#3N%:!#3Nm[O4SQ!&jk$:!&k4':V!s5,Q7}Q!sG/!#3E;!&k4S:!&k4?:!&k4;!t8$!8vC&!&k49:!&k4;!sd'!&k49!sE'ap!%}O%6!&k49:!&k4;!si'=p+06!&k4C:!&k416!&k4:6!&k4&61!~y4\!~y4\!#A2~!#A2_!#A&nT!#A&9Kp+0:GO5QOtp+0:I!#@v$MQ2sfg!#@vm!#4Bxt!#4B%l!#4B0hfdf`!#4B%\!@Q`+fD!#4BA\O2SQZ!#4B$Y!#4B5W!s?+!#4?3Z!sA+SQ[!#4B8=!#4B%<!#4Bm]O4SQ!&nD$!#B{$]!#4E%X!s8+^!#4H&!sM/_!#4K<!sy$`!#4NQ!&nq%SQa!#4Q9!s|$b!#4T9!sC$cp!9HO'!#4W9!sM$d!#4Z9!sC$ep+06!&o$9!sH%fp!#j8&Gp!#i\$6!sR<g!#4c9!sC$hp!#iw&!&o1C:]O5SQi!#4i/7O3SQj!#4l87!#@j$!v&$3!#4o3^!#4o3^!#@j/l!#4r~!#4rN!#3=~!#3=`u!#3=%m!#3=0ifefa!#3=%]!#M-1!#3=>]O2SQm!#3=$Z!#3=5X!s?&SQn!#3@5m!s],!#3=7>!#3=%=!#3=m^O4SQoO!#Bg&!#3:%Y!s5,Q7}Q!sG/!#34;!Ai2S:^!#@Y?!Ai2;!t8$+06lp+06h!#3$9!Ai8;!sd'L!~z:!sE&dp!&nx,6!t0<7!si>@p+06`!~qD^!#@Y18!#@Y:8!#@Y&4!~h4_!~h4_!#@Y~!#@YW!#@QnX!#@Q9!|5$KO5QP!s0$M!#@Q$QQ!KWN'!#41~!#41Yw!#41%o!#410kfgfc!#41%_!@Zo+!AmR$!#41=_O2SQp!#41$\!#415Z!s?+!#4-3p!sA+SQq!#418@!#41%?!#41m`O4SQ!%?R%\O2SQs!#44%[!s8+t!#47&!sM/u!#4:<!sy$v!#4=Q!Af^%SQw!#4@9!s|$x!#4C9!sC$yp+06np+06!AZ'9!sM%z!#4I9!sC${p+06!AZ49!sH%|p!#i;&!~v$!AZ@9!sR%}!#4R9!sC$~p!#hz&b!#4UC`O5SR0!#4X/:O3SR1!#4[8:O3O3SR2p+066!#4^3a!#4^3a!#@H-R3!#4a~!#4aF!#3+~!#3+Wx!#3+%p!#3+0lfhfd!#3+%`!#LP2!#3+=`O2SR4!#3+$]!#3+5[!s?+!#3+2R4!sZ,!#3%7A!#3%%@!#3%TKk!t&&!~_&\!s5,Q7}QKjO!#BD&!~Y=!AeLS:a!#?m?a!#?m;a!#=}$op+06k!~M:a!#?m;!sd&O!~G:!sE&gp!&ha,6!t0<7!si>Cp+06c!~>Da!#?m1;!#?m:;!#?m&7!~54b!~54b!#?m~!#?mO!#?en!+;+9!#{D$!+;+'!$XX$O!$@/&:p+0:UQ!Kl~'!#3b~!#3bPz!#3b%r!#3b0nfjff!#3b%!B;5&!#fR'!#3b=bO2SR5!um%_!#3b5]!s?&SR6!#3e55!s]+SR7!#3h8C!#3h%B!#?kmcO4SR8O!#Ay'R!4}O%:^!s8+:!#45%!sM0;!#48<!sy$<!#4;Q!Ac+%SR=!#4>9!s|$>!#4A9!sC$?!-kX'!AVb9!sM%@!#4G9!sC$Ap+06!AVk9!sH%Bp!#gt&!&fN&6!sR<C!#4P9!sC$Dp!#g[&e!#4SCcO5SRE!#4V/=O3SRF!#4Y8=!#?k$Gp+069!#4\3d!#4\3d!#?k/H!#4_~!#4_>!~v~!~vP{!~v&s!~v1ofkfg!~v&c!#Kb2!~v>cO2SRI!~v%`!~v$?!~v0^!s?+!~s4I!sZ,!~p8D!~p&C!~pndO4SR!&6<%`!#?y'_!s5,!~j$!sG-!~g<!2vqS:!2vq?:!2vq;!t8$!-1<&!2vq9:!2vq;!sd&6!2vq9!sE'!%ql+!2vq9:!2vq;!si'Fp+06f!~LD!2vZ16!2vZ:6!2vZ&6:!~C4e!~C4e!#?y~!#?yG!#?qn`!#?q9Wp+0:SO5QP}p+0:!'r#$:YQ!L&J'!#3d~!#3dG}!#3d%u!#3d0qfmfi!#3d%!B7,&!#eU'!#3d=eO2SRK!#3d$bO2O2fA!#3d/`!s?&SRL!#3g5K!s]+SRM!#3j8F!#3j%E!#LFUr!tK+!4D]%:a!s8+O!#LL&qO!#Au+P!#3T<fO4SRQ!#3WQf!#?=&RQK!&}8:!t#$Sp+074p+070!#3F9!sM$T!#3I9!sC$Up+06T!#3L9!sH$Vp!#f>&!&a%&6!sR<W!#3R9!sC$Xp!#e}&h!#3UCfO5SRY!#3X/@O3SRZ!#3[8@!#>{$[p+06<!#3^3g!#3^3g!#>{/\!#3a~!#3a6!~+~!~+G~!~+&v!~+1rfnfj!~+&f!#Jd2!~+>fO2SR]!~+%!Lq+$B!~+0a!s?&SR^!~+6]!s],>!~%7G!~%&F!#>mmgO4SR!/Vm$:c!#>m'b!s5,Q7}Q!sG/!~?<g!#>mSg!#>m?g!#>m;g!#>m$5p+07!1;N9!sd%4!sd=6U!~G:!sE&mp!&^\,6!t0<7!si>Ip+06i!~>Dg!#>m1A!#>m:A!#>m&=!~54h!~54h!#>m~!#>m?!#>en!'wE9!#`v$WO5QQ!$+U%:p+0:]Q!L>n'!#3V~!#3V=p+01A!#3Y%x!#3Y0tfpfl!#3Y%!B2G&!#c}'!#3Y=hO2SR`!#3Y$!x<$fD!#3Y/c!s?+!#3V3`!sA+SRaf@!#3Y6I!#3Y%H!#3YmiO4SRbO!#@m+!3;^%:d!s8+d!#3_&!sM/e!#3b<!sy$f!#3eQi!#>{&g!#3h9!s|$h!#3k9!sC$ip!9Sy'!#3n9!sM$j!#3q9!sC$kp+06W!#3t9!sH$lp!#ef&Sp!#e2$6!sR<!+WK9!sC%np!#eM&k!#3}CiO5SR!+WS/6CO3SR!+WS86C!#?=$qp+06?!#4-3j!#4-3j!#?=/r!#41~!#41-!~T~!~TAB!~T&y!~T1ufqfm!~T&i!#J72!~T>iO2SR!&,l%f!~T$E!~T0d!s?&SR!&,l5Rs!s],A!~T&=!~T/J!~T&I!~TnjO4SR!0gf$:f!#?/'e!s5,!~N$!sG-!~K<j!#?/Sj!#?/?j!#?/;j!#?/$8p+074!~?:j!#?/;!sd%6X!~9:!t'&0p!&Yv,6!t0<7!t0>Lp+06l!~0Dj!#?/1D!#?/:D!#?/&@!~#4k!~#4k!#?/~!#?/7!#?#nh!#?#9_p!$Md%!|]%Y!s5%!#yN%:p+0:aQ!LS`'!#3T~!#3T8D!#3T%{!#3T0wfsfo!#3T%kfg!#cM0!#3T=kO2SRv!uU%h!~u$G!#3T/f!s?+!#3Q3v!sA+SRwfC!#3T%?!#3T-L!#3T%K!#3TmlO4SR!1if$!#A8$y!#3W%g!s8+z!#3Z&!sM/{!#3]<!sy$|!#3`Ql!#?&&}!#3c9!s|$~!#3f9lO4SS0p+07:p+076!#3i9!sM$!=gc9!sC%2p+06Z!#3o9!sH$3!#do'!&Wf&6!sR<!#3u:!sC$5p!#dV&n!#3xClO5SS!/bF/6FO3SS!/bF86FO3O3SS8p+06B!#4%3m!#4%3m!#?&-S9!#4+~3~!#>z;!~C|E!~C&|!~C1xftfp!~C&l!#JI2!~C>lO2SS!&%m%i!~C$H!~C0g!s?+!~C3S:!sZ,D!~@&@f<!~@,M!~@&L!~@nmO4SS;O!#@|&!~=&h!s5,Q7}Q!sG/!~7<m!#>nSm!#>n?m!#>n;m!#=i$;p+077!~':m!#>n;!sd%6[!}}:!t'&3p!&UD,6!t0<7!t0>Op+06o!}tDm!#>n1G!#>n:G!#>n&C!}k4n!}k4n!#>n~!#>n/!#>fn!'nj9!#Sd$_O5QR6p+0:!'n^$:!78z%!Lgy%!#37~!#37/!/yb%f~!#370zfvfr!#37%nfj!#c70!#37=nO2SS<!#37$k!~[$J!#37/i!s?&SS=!#3:5<!s]+SS>fF!#3=%!D5o$!#3=%O!#3=%N!#3=moO4SS?O!#@e'S!1{z%:j!s8+A!#3C&!sM/B!#3F<!sy$C!#3IQ!?71$1SSD!#3L9!s|$E!#3O9!sC$!9NE$p+079!#3R9!sM$G!#3U9!sC$Hp+06]!#3X9!sH$I!#dY&!&S''6!sR<J!#3^9!sC$Kp!#d@%71!#3aCoO5SSL!#3d/IO3SSM!#3g8I!#>W$Np+06E!#3j2;0!#3j2!s8&!#>W&O!#3mz!~5~!~5/H!~5%p+01@!~81{fwfs!~8&!#Ih3!~8>oO2SSP!~8%l!~8$K!~80j!s?+!~54P!sZ,G!~2&!Clc$!~2&P!~2&O!~2m;0O4SS!'\<%l!#>I'k!s5,!~+$!sG-!~%;;!HnoS!@c1$!#>I:;!Hno;!t8$+07>p+07:!}u9;!Hnu;!sd&6^!}o9!t''6p!&Pd,6!t0<7!t0>Rp+072!}fC;0!#>I1J!#>I:J!#>I&F!}]41!}]41!#>I~!}Z$!#>Am;!'hZ9!#G^$cO5QR^p+0:!'hN$:!7Cy%!L{v%!#3%~p+01J!#3%+B!#3%0}fyfu!#3%%!BDI&!#bC'!#3%<;1O2SS!,K>$:n!~M$M!#3%/l!s?&SSS!#3+5R!s]+SSTfI!#3/%!D0M%!#3/$R!#3/%Q!#3/m2O4SSUO!#@L+V!#32%m!s8+W!#35&!sM/X!#38<!sy$Y!#3;Q2!#>;&Z!#3>9!s|$!@xx9!sC%\p+07@p+07<!#3D9!sM$]!#3G9!sC$^p+06`!#3J9!sH$_p!#ce%!&NN'6!sR<`!#3P9!sC$ap!#cL%74!#3SC2O5SSb!#3V/LO3SSc!#3Y8L!#>;$!$n8$!#3\33!#3\33!#>;/e!#3_r!~#~+01K!~#,C!~#1~fzfv!~#&r!#I>2!~#>!u|$!+TP%o!~#$N!~#0m!s?&SSg!~#6f!s],J!}|&!CfW&!}|$S!}|&R!}|n3O4SShO!#@8&!}y&n!s5,!}v$!sG-!}s<!Hd4S;3!#>,?3!#>,;3!#=$$Ap+07=!}g:3!#>,;!sd%6a!}a:!t'&9p!&L/,6!t0<7!t0>Up+075!}XD3!#>,1M!#>,:M!#>,&I!}O44!}O44!#>,{!#=}n!'bM9!#EE$!'bM'!#tg$!&'V%!'bM$:!7S4%!M7c%!#3#yM!#3#+E!#3#/p+01Af|fx!#3&%t!Bb#'!#aU%!#3&=4O2SSi!uC$;1!~K$P!#3&/o!s?+!#3#3i!sA+SSjfL!#3&%!D&s%!#3&$U!#3&%T!#3&m5O4SSkO!#@9+l!#3,$;0!s8+m!#30&!sM/n!#33<!sy$o!#36Q5!#>$&p!#399!s|$q!#3<9!sC$rp!9cR'!#3?9!sM$s!#3B9!sC$tp+06c!#3E9!sH$up!#bw%!&J$'6!sR<v!#3K9!sC$wp!#b^%77!#3NC5O5SSx!#3Q/OO3SSy!#3T8O!#>$$zp+06K!#3W36!#3W36!#>$/{!#3Zj!}nxN!}n,F!}n4Bf}fy!}n&u!#Hu2!}n>5O2SS|!}n%!uq$!#II'!}n$!{s%!v;$!%v65S|!s],!,ro%!C`e'!}n$V!}n&UQ1|f9!}n3!}b%9Q1\QNaO4SS~Q!+}$'9!+}$,T0!sT0!~8D6O4ST!-U4$;2!#><&;!s5-Q7}Q!sG/!~/<!HZ,S;6!#><?!HZ,;!t8$+07Dp+07!HK99;!HZ3;!sd&6d!}u:!t'&<p!&H-,6!t0<7!t0>Xp+078!}lD6!#><1P!#><:P!#><&L!}c47!-|4&!}c+!s8%!+}$$9O2ST2!#>Fl!#>>n!'\~9:op+0:kO5QS=p+0:!'\r$;!7dA%!MKQ%!#39pP!#39+H!#393Dp!BX}$!#3<%w!Bhr'!#a8%!#3<=7O2ST!&~t$;4!~]$S!#3</!s?,!#392T3!sA+ST4fO!#3<%!%6<%!#3<$X!#3<%WQ1|f;!#3<8;!#3<'T5!#3<+;!#3<-6!sT0!#3<C8O4ST7O!#@\'T!7#/%;!u$'ST9!#3B&!sM/:!#3E<!sy$;!#3HQ!BG]$1ST<!#3K9!s|$!@8P9!sC%>p+07Fp+07!HEc9!sM%?!#3T9!sC$@p+06f!#3W9!sH$Ap!#b|%!&FV'6!sR<B!#3]9!sC$Cp!#bc%7:!#3`C8O5STD!#3c/RO3STE!#3f8RO3O3STFp+06N!#3i39f;!#3i1!s8%!#3i$;O2STG!#3if!~1oQ!~1,I!~14E!#I9%!~1&x!#I92!~1>8O2ST!+'2$;5!~1$T!~103!s?+!~14H!sZ,P!~-&!C[d&!~-$Y!~-&XQ1|f<!~-9<!,=Io8!,=I2O4STI!#3-+<!#3--J!tT0!#3-C9O4ST!3=z$;5!#?D'4!s5,Q7}Q!sG/!~}<!HQPS;9!#?D?9!#?D;9!#>?$Gp+07!HBj9!sd%4!sd=6g!~k:!t'&?p!&Ef,6!t0<7!t0>[p+07;!~bD9!#?D1S!#?D:S!#?D&O!~Y4:!/3c&!~Y+!s8%!~Y%<O2STL!~Ye!#?<n!'Xz9!}O$:oO5QSgp+0;!'Xn$;!MT3&P!#?<-!#4$`S!#4$+K!#4$3Gp+01Cf~!#4$%zfv!#bA0!#4$=:O2STM!#4$$7O2O2fV!#4$/5!s?&STN!#4'5M!s]+STOfR!#4-%!%5b%!#4-$[!#4-%ZQ1|f>!#4-8>!#4-o:!#4-6P!#4-+>!#4--Q!tT0!#4-C;O4STRO!#Bf+S!#41%6!s8+T!#44&!sM/U!#47<!sy$V!#4:Q;!#@6&W!#4=9!s|$X!#4@9!sC$Yp!9N9&!H>V9!sM%Z!#4F9!sC$[p+06i!#4I9!sH$\p!#e,%!&E6'6!sR<]!#4O9!sC$^p!#dl%7=!#4RC;O5ST_!#4U/UO3ST`!#4X8U!#@6$ap+06Q!#4[3<f>!#4[1!s8%!#4[$>O2STb!#4[^!~{fT!~{,L!~{4H!#K5+!~~&{!#K52!~~>;O2ST!+e1$;!,C3$W!~~06!s?+!~{4c!sZ,S!~x&!%5d%!~x%!,Cg%:[Q1|f?!~x9?!~xp!Ee~%!~x1d!~x,?!~x/e!tT0!~xD<O4ST!&w{$;!,E1';7!s5,!~r$!sG-!~o<!,E1S;!,E1?;!,E1;!t8$+07Jp+07!,E19;!,E1;!sd&6!,E19!t''Bp!&DI,6!t0<7!t0>^p+07!,E1C;!,E116!,E1:6!,E1&6!,E13;=f?!~K2!s8%!~K%?O2STg!~K]!#?xn!'Uy9!z0%!'Uy'!#__$!#V'%!'Uy$;!MZ/&T!%5GR!#3~3V!#3~+N!#3~3Jp+01Fp!$-Q$hQ1o!$-J$!#dM-!#3~==O2ST!,Bx$;:O2O2fY!#3~/8!s?&STi!#4%5h!s]+STjfU!#4+%!C^0&Op+0:^!#4+%]Q1|fA!#4+8A!#4+o!Ebl%!#4+0k!#4++A!#4+-l!tT0!#4+C>O4ST!,4T$!v4%!,4{%;9!s8+!,4{&!sM0!,4{<!sy%!,4{Q;>!#?~&!,4{9!s|%!%6i9!sC%tp+07Lp+07!H7[9!sM%!,4{9!sC%vp+06l!#4G9!sH$wp!#fo%!&Ct'6!sR<!,4{9!sC%yp!#fV%7@!#4PC>O5ST!,4{/6XO3ST!,4{86X!#?~$|p+06T!#4Y3?fA!#4Y1!s8%!#4Y$AO2ST}!#4YV!~m]W!~m,O!~m4K!#Ko+!~m&~!#Ko2!~m>>O2ST~!~m%!,?H$Z!~m09!s?&SU0!~m6~!s],V!~j&!%6j%!~j%!,?E%:^Q1|fB!~j9B!~jp!EaU%!~j0U1!~j,B!~j-U2!tT0!~jD?O4SU3O!#CE&!~g&:!s5,Q7}Q!sG/!~a<!HC+S;?!#?p?!HC+;!t8$!9]Q&!,@R9;!HC2;!sd&6!,@L9!t''!|~$!&C/&6!t0<7!t0>ap+07!,@CC;?!#?p1Y!#?p:Y!#?p&!,@:3;@fB!~=2!s8%!~=%BO2SU4!~=U!#?hn!'S/9;;p+0;7O5QTNp+0;!'R{$;!Mar&X!#?\I!#3d3Y!#3d+Q!#3d3Mp!NcE'!#3d$p!$/u&!#e\-!#3g=@O2SU!%et$;=O2O2f\!#3g/;!s?+!#3d2U5!sA+SU6fX!#3g%!Cl'&Op+0:a!#3g%`Q1|fD!#3g8D!#3go!E^N%!#3g07!#3g+D!#3g-8!tT0!#3gCAO4SU!'|Q$;=O2SU!85b%;<!s8+;!#3m&!sM/<!#3p<!sy$=!#3sQA!#?S%U>!#3v9!s|$!=#~9!sC%@p!9~L'!#3|9!sM$A!#4#9!sC$Bp+06o!#4&9!sH$Cp!#f~%!&B]'6!sR<D!#409!sC$Ep!#fe%7C!#43CAO5SUF!#46/[O3SUG!#498[O3O3SUHp+06W!#4<3BfD!#4<1!s8%!#4<$DO2SUI!#4<N!~\TZ!~\,R!~\4Np!#K6'!~\,B!#K62!~\>AO2SUJ!~\%!,:E$]!~\0<!s?&SUK!~_6J!s],Y!~\&!Cq2&!~\$!,:B%:aQ1|fE!~\9E!~\p!F-y&!~\0L!~\,E!~\/M!tT0!~\DBO4SUNO!#Bu&!~Y&=!s5,!~V$!sG-!~S<!H;^S;B!#?E?!H;^;!t8$+07Pp+07!,;O9;!H;d;!sd'!,;I9!sE'!|H$!&As&6!t0<7!si=6dp+07!,;@C;B!#?E1\!#?E:\!#?E&!,;73;CfE!~/2!s8%!~/%EO2SUO!~/M!#?=n!'P79;?p!#fX$QU0p+0;!'P7$;!Mk-&\!#?=@!#3V3\!#3V+T!#3V3Pp!NpM&H!#3V+!$1$&!#dk-!#3Y=CO2SU!$k&$;@!~z$_!#3Y/>!s?+!#3V3P!sA+SUQf[!#3Y%!Ct%&Op+0:d!#3Y%cQ1|fG!#3Y8G!#3Yo!EZ9%!#3Y0R!#3Y+G!#3Y-S!tT0!#3YCDO4SUTO!#Bg+U!#3\%?!s8+V!#3_&!sM/W!#3b<!sy$X!#3eQ!3zI%SUY!#3h9!s|$Z!#3k9!sC$[p+07Rp+07!3zi9!sM%\!#3q9!sC$]p+07!3zo9!sH%^p!#f5%!&AL'6!sR<_!#3z9!sC$`p!#et%7F!#3}CDO5SUa!#4$/^O3SUb!#4'8^!#?7$cp+06Z!#4-3EfG!#4-1!s8%!#4-$GO2SUd!#4-F!~NK]!~N,U!~N4Qp!#Ja'!~N,!$1E&!#Ja-!~N>DO2SUe!~N%!,5E$`!~N0?!s?+!~N4e!sZ,!2?/%!%75&!~K%!,5B%:dQ1|fH!~K9H!~Kp!F&-'!~K/f!~K,H!~K/g!tT0!~KDEO4SU!$`L$;A!#>~'@!s5,!~E$!sG-!~B<!H4RS;E!#>~?E!#>~;E!#=y$Sp+07!,6O9!sd%4!sd>!,6I9!sE'Kp!&A+,6!t0<7!si=6gp+07!,6@C;E!#>~1_!#>~:_!#>~&!,673;FfH!}v2!s8%!}v%HO2SUi!}vE!#>vn!'MQ9;Cp!#Z0%!}>%=!s5%!}^&:!v-$!#?&%`!#?&7!#3Q3_!#3Q+W!#3Q3Sp!K@u&K!#3Q+!$0n&!#cw-!#3Q=FO2SU!,|=$;C!~u$b!#3Q/A!s?&SU!,|=5Uj!s]+SUlf^!#3W%!%7U%!#3W$g!#3W%fQ1|fJ!#3W8J!#3WoF!FFQ'!#3W,m!#3W+J!#3W-n!tT0!#3WCGO4SU!&dy$!v4%p!#3Z%B!s8+q!#3]&!sM/r!#3`<!sy$s!#3cQG!#>|&t!#3f9!s|$u!#3i9!sC$vp!9t#&!GzY9!sM%w!#3o9!sC$xp+075!#3r9!sH$yp!#eA&1p!#de$6!sR<z!#3x9!sC${p!#e$%7I!#3{CGO5SU|!#3~/aO3SU}!#4%8a!#>|$~p+06]!#4+3HfJ!#4+1!s8%!#4+$JO2SV0!#4+>!~@B`!~@,X!~@4Tp!#J@'!~@,!$03,!#J@-!~C>GO2SV1!~C%!,0W$c!~C0B!s?+!~@3V1!sZ,_!~=&!%7Z%!~=%!,0T%:gQ1|fK!~=9K!~=pG!#J=,!~='V2!~=,K!~=-V!tT1!~=DHO4SV!,k,$;D!#>n'C!s5,Q7}Q!sG/!~4<!H,US;H!#>n?!H,U;!t8$+07Vp+07!,1a9;!H,[;!sd'!,1[9!sE'Np!&?y,6!t0<7!si=6jp+07!,1RC;H!#>n1b!#>n:b!#>n&!,1I3;IfK!}h2!s8%!}h%KO2SV5!}h=!#>fn!'Jz9;Gp+0;CO5QUkp+0;!'Jn$;!N%%&d!#>Z-!#373b!#37+Z!#373Vp!OFY'!#37+!$/D,!#c--!#37=IO2SV6!#37$F!~[$e!#37/D!s?&SV7!#3:56!s]+SV8fa!#3=%!%7n%!#3=$j!#3=%iQ1|fM!#3=8M!#3=oI!FAH+!#3=+9!#3=+M!#3=-:!tT0!#3=CJO4SV!%Z}$!v4%<!#3@%E!s8+=!#3C&!sM/!/jp<!sy%!/jpQ;J!#>T%V!/jp9!s|%!/jp9!sC%Bp+07Xp+07!GsM9!sM%!/jp9!sC%Dp+07!GsV9!sH%Ep!#dP&!#ct&6!sR<!/jp9!sC%Gp!#d7%7L!#3aCJO5SV!/jp/6dO3SV!/jp86dO3O3SV!s2$`!#3j3KfM!#3j1!s8%!#3j$MO2SVK!#3j6!~29c!~2,[!~24Wp!#Ib'!~2,!$-a,!#Ib-!~2>JO2SVL!~2%!,'c$f!~20E!s?&SVM!~26L!s],!2b9%!%7v&!~/%!,'`%:jQ1|fN!~/9N!~/pJ!#I_/!~/&N!~/,N!~//O!tT0!~/DKO4SV!+[[$;G!#>F'F!s5,!~%$!sG-!}~<!G~;S;K!#>F?!G~;;!t8$!:+N&!,+m9;!G~A;!sd'!,+g9!sE'Qp!&?R,6!t0<7!si=6mp!;8j$!}cBK!#>F1e!#>F:e!#>F&!,+U3;LfN!}Z2!s8%!}Z%NO2SVQ!}Z5!#>>n!'H69;K!yN%5QVMp+0;!'H6$;!N4u&h!$_q&!#3%-e!#3%+]!#3%3Yp+0!uX$1Q!#3%+!$,~,p!#b=0!#3+=LO2SV!%Mb$;I!~M$h!#3+/G!s?+!#3%3R!sA+SVSfd!#3+%!%7x%!#3+$m!#3+%lQ1|fP!#3+8P!#3+oL!Hyl,4!#3+&T!#3++P!#3+-U!tT0!#3+CMO4SV!/sj$!#Ah$!/t9%;H!s8+!/t9&!sM0!/t9<!sy%!/t9Q;M!#>5&!/t99!s|%!/t99!sC%]p!:IJ'!#3A9!sM$!/t99!sC%_p+07!Glg9!sH%`p!#c_&!&?-&6!sR<!/t99!sC%bp!#cF%7O!#3PCMO5SV!/t9/6gO3SV!/t986g!#>5$ep+06c!#3Y3NfP!#3Y1!s8%!#3Y$PO2SVf!#3Y-!}y0f!}y,^!}y4Zp!#I5'!}y,!$,C,p!#I50!}y>MO2SV!%Cu$;!+~r$i!}y0H!s?&SVh!}|6g!s],!2vY%!%8'&!}y%!+~o%:mQ1|fQ!}y9Q!}ypM!#I20!}y%i!}y,Q!}y/j!tT0!}yDNO4SV!%BS%J!#>#'I!s5,!}s$!sG-!}p<!Gw>S;N!#>#?!Gw>;!t8$+07\p+07!,#|9;!GwD;!sd'!,#v9!sE'Tp!&>J,6!t0<7!si>0p+07!,#mC;N!#>#1h!#>#:h!#>#&!,#d3;OfQ!}L2!s8%!}L%QO2SVl!}J/!#=wl!'E\9;Op!#@R%!}%%!yg$!&iP$;!'Eh$;!NAk&l!#>'$!#3&&h!#3&+`!#3&3\p!Ol0&T!#3&+!$+o,p!#aO3!#3,=OO2SV!'Q_$;L!~N$k!#3,/J!s?+!#3&3m!sA+SVnfg!#3,%!%7t%O!ur$0!#3,%oQ1|f!2v</Q5=Q!#Wk-a!u]4]p!#@a'!u],!#{~,p!#@a3!u]>PO2SVo!wA'2O2!#A5'!u]%K!s?+!u]4o!sZ,h!uZ&!%/E%!uZ%!+r&%;0Q1|f!0Cm-Vp!uX$`!/JK&;W!/JK$;Vp+0;UO2QN@p!OS'$!#4]+V!#63o!'q0+>f:f6!#63$q!#63+V!#63-r!tT0!#63CSO4SVsO!y\,t!#66%N!s8+u!#69&!sM/v!#6<<!sy$w!#6?Q!3,g&Vx!#6B9!s|$y!#6E9!sC$zp!:74&!3,g9!sM%{!#6K9!sC$|p+07!3,g9!sH%}p!#NW&!&%Y&6!sR<~!#6T9SO4SW0p!#N>&U!#6WCSO5SW1!#6Z/mO3SW2!#6]8!3,P$W3p+06i!#6`3TfV!#6`1!s8%!#6`$VO2SW!$U8'SW5!#6cp]!#6c9!|i$P!#6c'!z<$!$:d%R!#6c$!LAK%21O:SW!4yx%i4A3HA1pB114Ai4B3ms!/CG$B!}h/V!}h&!ub%O!3IE&V!'S]$1n!}p/U!}ppQ!#A#0!}p$W!$Rl,U!}p-W8!tT0!}pDRO4SW!$RE%NO2SW!$Rl&M!s8+!$Rl&!sM0!$Rl=!sy$!$RlR!+qq%SW!$Rl:!s|$!$Rl:!sC$@p+07`p+07!+qz9!sM%!$Rl:!sC$Bp!%Rc$5!sH<Cp!#d=&<p!#c[$6!sR<!$Rl:!sC$Ep!#cs&!+r1C;RO5SW!$Rl0lO3SW!$Rl9l!}p%H!#A[$!}p3SfU!}p2!s8%!}p%UO2SW!$Rl,Q27QVqQW5QW6f!EJ2%fX!{Fp!'v~-<f8!{F%J!{F,Y!{F/K!{F,Y!{FFVO4SWL!zw%RO2SW!8LB%;Q!s8+N!{F'!sM/O!{F=!sy$P!{FR!03^&WQ!{F:!s|$R!{F:!sC$Sp+07d!{K$!{F:!sM$!''L9!sC%Up+07!03^9!sH%Vp!#Jh&!%}V&6!sR<!''L9!sC%!%ZN$!|<$!{FDVO5SW!''L/70O3SW!''L87!03^$W[!{R%!{F3WfY!{F2!s8%!{F%YO2SW\!{D/!y{%Z!y{/]!y{,Z!y{FWO4SW^!yT%S!#PB'R!s5,!yu$!sG-!yr<!GH_S;W!#PB?!GH_;!t8$!:I6&!+XF9;!GHe;!sd'!+X@9!sE']p!%yL,6!t0<7!si>9p!;9+$!yWBW!#PB071!#PB971!#PB&!+X-3;XfZ!yN2!s8%!yN%ZO2SW_O!#P>sa!#@Y9Xp+0;T!#@Y'!yc$T!#@Y$V!#@Y$!LW`%!NY,%!{+%\!{+/`!{+,]!{+FZO4SWa!zc%V!{++U!s5,!{+$!sG-!{+<!G4?S;Z!{+@!G4?;!t8$+07hp+07!+F29;!G4E;!sd'!+F+9!sE'`p!%j<,6!t0<7!si><p+07!+E{C;Z!{+24!{+;4!{+&7!+Er3;[f]!{+2!s8%!{+%]O2SW!?ph,!y4%^!y4F[O4SW!4kh$;WO2SWd!y7&V!s8+e!y:'!sM/f!y==!sy$!0X?Q;!+@9%SW!0X?9!s|%!0X?9!sC%jp!:Q`&!+@B9!sM%!0X?9!sC%lp!$~&$5!sH<mp!#PW&!x:$!+@K9!sR%n!yU:!sC$op!#P5&!+@QC;[O5SWp!y[05O3SWq!y^95!#<7$rp+07!+@Z3;\f^!ya2!s8%!ya%^O2SWs!#5ere!#5e9\p+0;X!#5e'!z3$X!#5e$Z!#5e$^!#5e%!N_o%!{?$`!{?F]O4SWt!zp%!0&i'!#6}$!0&i+!sG/!{6<!0&iS;!0&i?;!0&i;!t8$!:^I'!{&:!0&i;!sd'!+:g9!sE'cp!%`E,6!t0<7!si>?p+07!+:^C;!0&i177!#5M:!0&i&7!+:U3;_fa!zj2!s8%!zj%aO2SW!=N;'!s[+`fb!s[2!s8%!s[%bO2SWv!{Eqi!{E:`p+0;\!{E+Z!s5%!{E$^!{E%b!{E&!;-I$!u9+bfd!u92cfe!u9+eO2SWw!ul&!sG'dff!sG+fO2SW!$ogom!uX:d!u]$!uX+^!s5%!uX$b!uX%f!uX&!:yZ$!t}+ffh!t}+iO2SWy!46%0!~G$k!~GFhO4SWz!}~%d!~G+c!s5,!~G$!sG-!~G<h!~GTh!~G@h!~G<h!|W$86p+082!~G:h!~G<!sd%7V!~G:!sE&np!$lc,6!t0<7!si>!}T$jf0!~FAh!~F2B!~F;B!~F'>O!19#+9!1:j8;gO4SW{p+02F!19D&fj!x}F!s^$|!x\%!'NZ';b!s5,!x}$!sG-!x}<!'NZS;!'NZ?;!'NZ;!t8$!:2<&!'NZ9;!'NZ;!sd&7!'NZ9!sE'mp!$7=&!'NZ9;!'NZ;!si'Ip+07iQW{!x~A!'NZ17!'NZ:7!'NZ&7=!x~$+02Xfk!$_t'5!5a\$;op+0;np+0;mp+0;jfk!#499hp!~?$5O6!1HE0!48W+!6<+aHP!4zf,L!6#~7!1a'B7gQHO!48?Op!1Jv,!uN01O!4yy$I^O3SW!CRE&Lo!#us$!2sq$f4O!48Y7!1J<-f0p+0;!#vG,iO2SW~!s6,hO2SX0p,2Bfp!&%f$!1_R%!t@%!#w/3gO2SX1!|z%!sC'X0O2SX2p+0;e!49H'1!sH/W!%Lw%fO!1U}$!#kh'<0!#kh%!xw%O!46//p!P,u$!#yN0!P7m%p+01o!#yN+kp+01gp+01cp+0!3+Y$[p!$G]0p!$jA$e!5a;&X!sk$!'8F/;e!uZ+4!#yA4!u{+jO2SX5!sQ+!$S%$1!'8Y&!$HW%!#yT$K!#yT%JQ1|fn!#|0,2p+02H!49S$25fHQX2!49C1;o!v:&!|-%!v:5:!v:46p!P\$%1n!v:,jp!Pde'p!PkP'p!$U}0p!&ei$!u`$X2!uF%F!v80d!x-&!v55W~!sA+p!%^z$!u}$!$4S%!u}%!'H-%;IQ1|fm!u}3GO5!~18!1keD!4qg,J1!}&OSX7!||30QLoO3QW}!|a;SX8!|^%h!xy,kO2SX9Q!x|%:!1hx'!|L%W~QX6!{v/X9!se$!{l42!xX%<1!{y$!xX5=!xX49p!P1/&1!xX,mp+01ip+01ep+0!sy$!$&e-p!$&_'!x'+!}w&9!x''I!xb0gp!#38%X:!xe+!|D%E!xS%p!$'E+!xV%!'5n%;LQ1|fp!xV3J!{U+1QX5!{U2<1!u{&!w%$o!u{5<!u{48p!P_Y&0!u{,lp!Pgr&!$0N$p!$0A0p!$jj,!u{15!u{'!'8t/;f!wy&!{_2X!%N9$1D!v$,!$0~%!v$%!'D2%;KQ1|fo!v$3IO5p+0<!s'$4p+0<3!xu$!xr,!#;M9m!wX%!z+$ofp!z@$QX:!';]2p!Orv&!y=-p!y7Op!$0p6p!#yY&Lp!OoV%!$2}$Ip!$?6&Gf4f!$c\$p+0;Bf0!1e%>!2nuT!1a3V!5\j%f!3GTA4!5BDL!4rz$!8[E%f!5Ti-!#4/L31SX;!v%,!1aA$1f0!1vO%!3Y}$2>!1vC$O!1v'931SX<f0!1`/$;k!55$$!y;'kp+02T!#4?&i4C!68L$!2o&$4Ci4D!s7&2!s7$D!s=%Q!#?k/!53d=qO3Q!5Z2+In!52{-!5?Nj!1h]&J!3IrJw!x/I!4lX'!4U>'HLO3!t;2O!5>`v1O2f3O3QIy!s<,2Q2>!5Y2$O2f5O3!1fsJ!5>X/;m!4r\-;jp!#:D0!2&g$!%[Y$<!6On'+02\fpf;!#4A$[p+02Zp+0;4Og!x|$!2uu$D!s2/i4E5Hinv1!s;$EpB2!22l&!23+%!{'%!MbW6!v;$!19;$T!sLHQ!sL'!24R%!sL4i4F3ST!$1m$F!sy+!sS<G3FR!sS%G!t$C!sL$Ap+01if0p+01dO7!s@%!tbEH3k!0So$4H!tb7!97K$!sS'I3v!0T5$4I!sSEJ3v!0TS$4J!sSEK3v!0Tq$4K!sSEL3v!0U7$4L!sSEM3v!0UU$4M!sSEN2k!uV%N!sREO2k!uU%O!sRCpB013U!sxEP3t6!xa%P!sSEQ3t5!sS%Q!sSER3t4!sS%R!sSES3t!3UR$4S!sSET3x9!sS%T!sSEU3x!tU&!v+FV3x2!sS%V!sSEW3a7!sS%W!sSEX3a!w-&X!sSEY3a!w-&Y!sSEZ3a!uW&Z!sSE[3a!w-&[!sSE\3a!v+&\!sSE]3a1!sS%]!sSE^3a0!sS%^!sSE_3t!tU&_!sSE`3t!tU&`!sSEa3t!tU&a!sSEb4xr!0^'%b!sTA4Ai4c3HMs!s3$c!sS'1!#7q=4B!sy?213>i4d4HA!Qor$4di4e2c!t[%eOC!sH$!Q2k@M!1v[2!GuSGhQ1QO1QL~Q!1wQAei4f3Ee!uu%f!20|&M1O1Q!1pJGL~!sw/!1&z$p+09U!#LQ-!4L_uJzQJ{!4Zx+!4Kzc2g06HoSX=!$>C$l!4X-~1HQJxp!1}%$!4P,-Hp!4hw&hp!8RV$!1hT&M6!1e},MNQ!1cQ'!t~~!1M?+!1Ln9N0QN1Q!1Ky$N3QN4QN5Q!1JM/N7Q!1Iq&!1IW4N:Q!1H{0!1~Y7VO4QN<QN=Q!1HF3SX!y@$VOH!1^;/JB!1^;~!1^;+!yp%QM?QM@QMAQ!1pz/MCQ!1pF$ZQMFQ!1o>%QMHQMIQ!1nB%!1Zc2BfOp!5]~%9Y!1UW%N!1UC&Q!1t?$OQM=p+05BQ!1q&$>p!1BN&!Hk699TO4SX!|e$!1Z7~!1Z79!yV$Up!$J7%6F!1]=$kp+06Hf_p+08df>f6f=p+02lf<f;f2p!#Wk%6Gp$1!#?g$!1ZC>X!1$4%!17|'!{x~!1yn+!1yQ9M;QM<Q!1xV$!y-B!x0'!1v4-!y@,!x@%X?!yH1O!1td1Hf0O5Q!1YA,YQMv!uw~p!{\-!1\h8MxQMyQ!1\?l!{98UO4!1\V@!#Kc$!1T90!#6#~!#6#1!#4E%f0OI!zh/ZQM|Q!1Sr?!tr~!1V,,!1sX8MWQMXQ!1rc$MZQM[QM\Q!1q7/M^Q!1p[&!1pA4MaQ!1oe0!x$8WO4QMcQMdQ!1o03p!1W^%!vQ0[QN?!1O'O!2;?CLV!|I%4QMTO!2LQ%XQ!1Nx1!wN~!4f0,!#q'+!1>'&T!1<$UYO4SX@O!sm$U!#~u&!1Fr$U!#~u'!sG/!#~u:9Y!#~uR9Y!#~u>9Y!#~u:!t8$!0fb,!uN;!#~u8!sd'!HT-9!sE'!zh$Cp!4ay$6!t0<7!si>;p+05!HT=9!sd%!$#4=9Y!$#4053!$#495!3Q-$+04o!{t1Y!{t3]!#;1%!3/C%2!1N3/!zr~!1Vl+!1V+9NGQNHQ!1U7$NJQNKQNLQ!1Sc/NNQ!1S/&!1Rm4NQQ!1R90!w78ZO4QNSQNTQ!1Q\91!vL1^QNVQ!1I:F!#3:D]p!1^5%NX!#3:&\Q!1H_'!w@~!2/i,!#34,!,Yi$9W!#34U\O4SX!6a9$!1I'%p!#Ar&X!#34+!sG-!#34;\!#34S\!#34?\!#34;!OA}$!0U='!uN;!#349!sd&!HCK9!sE'bp+05Fp!2:F$6!t0<7!si>>p+05!HCZ9!sd%!#34>\!#3416!#34:6!#34%52!{f1\f3!{f1a!#34%`p!3@q%!1HC~!1HC|!s/Y!+f~x!0bc&!0SU1PfOfNQ1h!Rdc+!R`r4f?QNlf>Q1w!L3/%!+%n&9!&3O%g06K\O2SXBp!0p%UNnQNoQ!0o4$NqQNrQNsQ!0m`/NuQ!0m+&!0lj4NxQ!0l60!{'7:?O4QNzQN{Q!0kY-!0k-~!0k-8i4g3x!#ab%!ISM%42O2i4h2!9Pd$4hO2i4i2!9Q$$4iO2i4j2!9QD$4!JUH%43O2i4k2!9Qv$4!Jt2%!/|<dO2i4l2!NXN$4!K;~%!11o6!s-$@!#:8bd!#3c&2>p!1Y#&ZO2!#:D&`Q!1@x~!1@xx!s/Y!~OyY!~O`!$;c3:@O2p+0:!&W9$!~k7aQ!~^%`Q!+5[lAO4SX!1zg$:=!#>2&!0`:$=!#>2+!sG-!#>2::A!#>2R:A!#>2>:A!#>2:!t8$!BuK'!#>28!sd%4!sd=5!&Tt9!t''Gp!1`L,6!t0<7!t0>cp+06!K^Q9!sd%!#>2=:A!#>21[!#>2:[!#>2&!&Ty3:B!+B13B!+Yy~!+Yy7!s-&!,1q&!#79,!s-$!;Vl%4!JF{%!#7#-!s-$!#6ym!s-$!#6s=!#3pf!s/~!s/a!#5Yx!0_V9!#5YIO3!#5=7b!#5=%!0lVRO5QO6Q!0ka$O8QO9QO:Q!0j5/O<Q!0iY&!0i?4O?Q!0hc0!}n8BO4QOAQOBQ!0h--!0g[~!0g[=!|[~!|[a!#@Ha!$CI79bp+09^O5p+09`!#@d'\!s<%!#@d'dQ!1=G~!1=Go!s/Y!~$y!0[X;!#@[Y!-K_%@!#@[;d!~D&c!#@[mDO4SXDO!#B+&!#@[%?!s5,Q7}Q!sG/!#@[;!7QrS:D!#@[?D!#@[;!7PA$!/k[$!&VF9:!7R1;!sd'!&V@9!sE'Jp!Dc9'!#@[9!7R1;!si&5fp+06!7R19:!7R1B:!7R115!7R1:5!7R1&5!&VE3:E!#@[3E!#@[~!#@[~!#@[}!#3hf!s/~!s/X!#5Hx!0\3;!#@JHI!#5+7e!#5+%!0hzROKQOLQ!0h,$ONQOOQOPQ!0fY/ORQ!0e}&!0ec4OUQ!0e/0!}]8EO4QOWQOXQ!0dR-!0d#~!0d#=!|J~!|JY!#@Bwfp+09b!#@B$d!#@B'`!s<%!#@B'hQ!198~!198f!s/Y!}oy!0X5=!#@9W!6?>$:C!#@9;g!~3&f!#@9mGO4SXEO!#Ab&!#@9%B!s5,Q7}Q!sG/!#@9;G!#@9SG!#@9?G!#@9;G!#?4$Up!,o@$!uN;!#@99!sd&!&WU9!sE'Mp!/iQ%5!&WR9!t0%7!si=5ip+06!KSH9!sd%!#@9>G!#@91a!#@9:a!#@9&!&WZ3:H!#@93H!#@9~!#@9~!#@9u!#3`f!s/~!s/O!#57x!0Xh=!#@$F_!#4s7h!#4s%!0eFROaQObQ!0dQ$OdQOeQOfQ!0b}/OhQ!0bI&!0b/4OkQ!0aS0!}L8HO4QOmQOnQ!0`v-!0`K~!0`K=!|9~!|9Q!#?xwjp+09f!#?x$h!#?x'd!s<%!#?x'lQ!14~~!14~]!s/Y!}^y!0TmA!#?oS!,}p%F!#?o;j!}z&i!#?omJO4SX!-|Y%F!#?o'E!s5,Q7}Q!sG/!#?o;J!#?oSJ!#?o?J!#?o;!%:v$!/fd$!&Xv9!sd%4!sd>!&Xp9!sE'Pp!/g'&!&Xm9!t0%7!si=5lp!D'X$i!sd<!#?o>J!#?o1d!#?o:d!#?o&!&Xu3:K!#?o3K!#?o~!#?o~!#?om!#3Xf!s/~!s/F!#4~x!0UEA!#?^Bu!#4b7k!#4b%!0ajROwQOxQ!0`u$OzQO{QO|Q!0_I/O~Q!0^m&!0^S4P2Q!0]w0!};8KO4QP4QP5Q!0]B-!0\o~!0\o=!|$~!|$I!#?Vwn!xk$!#?V$l!#?V'h!s<%!#?V&:0Q!10o~!10oT!s/Y!}My!0QJA!#?MS!&hS$:I!#?M;m!}i&l!#?MmMO4SX!1[~%I!#?M'H!s5,Q7}Q!sG/!#?M;M!#?MSM!#?M?M!#?M;M!#>H$[p!,pD$!uN;!#?M9!sd&!&Z09!sE'Sp!/dl&!&Z,9!t0%7!si=5op+06!KH$9!sd%!#?M>M!#?M1g!#?M:g!#?M&!&Z53:N!#?M3N!#?M~!#?M~!#?Me!#3Pf!s/~!s/=!#4mx!0QzAfN!#4m?P<!#4Q7n!#4Q%!0^6RP>QP?Q!0]A$PAQPBQPCQ!0[m/PEQ!0[9&!0Zw4PHQ!0ZC0!}&8NO4QPJQPKQ!0Yf-!0Y;~!0Y;=!{o~!{oA!#?4v:2!xk$O5p+0:0!#?4'l!s<%!#?4'4Q!1+c~!1+cK!s/Y!}<y!0M|AfP!#?'Q!-e'%L!#?'::0!}X&o!#?'mPO4SXHO!#@T&!#?'%K!s5,Q7}Q!sG/!#?';!6n0S:!6n0?:!6n0;!t8$!/b3&!6n09:!6n0;!sd'!6n09!sE'Vp!E8J'!#?'9!6n0;!si'2p+06!6n09!sd%!#?'>!6n,15!6n,:5!6n,&5f!#?'3Q!#?'3Q!#?'~!#?'~!#?']!#3Hf!s/~!s/4!#4\x!0NWAfQfM!#>r>R!#4@71!#4@$!0ZZSPTQPUQ!0Ye$PWQPXQPYQ!0X9/P[Q!0W]&!0WC4P^Q!0Vg0!|q8QO4QP`QPaQ!0V2-!0U_~!0U_=!{^~!{^9!#>jw6p+0:2!#>j$4!#>j&:0!s<%!#>j'8Q!1$T~!1$TB!s/Y!}'y!0JeA!-mx%!#>aL!,Zq%O!#>a;3!}G&2!#>amSO4SXIO!#@2&!#>a%N!s5,Q7}Q!sG/!#>a;S!#>aSS!#>a?S!#>a;S!#<q$ap!,pO$!uN;!#>a9!sd&!&oh9!sE'Yp!/`%&!&oe9!t0%7!si>5p+06!6vH9:!6vHB:S!#>a1m!#>a:m!#>a&!&om3:T!#>a3T!#>a~!#>a~!#>aU!#3@f!s/~!s/'!#4Kx!0K@A!&iM%!#>P;h!#4/74!#4/%!0W2RPjQPkQ!0V=$PmQPnQPoQ!0Ti/PqQ!0T5&!0Ss4PtQ!0S?0!|`8TO4QPvQPwQ!0Rb-!0R7~!0R7=!{M~!{M1!#>Hw:p+0:6!#>H$8O4QN_!#><&<Q!0|6~!0|69!s/Y!|fy!0GEA!-mA'!#>3JU!#>3$R!#>3;6!}&&5!#>3mVO4SX!/+6%R!#>3'Q!s5,Q7}Q!sG/!#>3;V!#>3SV!#>3?V!#>3;V!#<C$dp!,pG$!uN;!#>39!sd&!&sc9!sE'\p!/][&!&s`9!t0%7!si>8p+06!%^=9!sd%!#>3>V!'>\10!'>\:0!#>3&!&sh3:W!#>33W!#>3~!#>3~!#>3M!#38f!s/}!#4:x!0GuA!/:C'!#=z9~!#3v77!#3v%!0SVRQ1QQ2Q!0Ra$Q4QQ5QQ6Q!0Q5/Q8Q!0PY&!0P?4Q;Q!0Oc0!|O8WO4QQ=QQ>Q!0O--!0N[~!0N[=!{<~!{<%!#=rw>p!3Z8$p!3Ip%!#U<$8!s<%!#U<'@Q!0x3~!0x30!s/Y!|ay!0CzA!/7@,!#=uH!&lt$:U!#=u;9!|}&8!#=umYO4SX!,M?$:!%\4'!0E6$!%\4,!sG-!#=u;!%\4S:!%\4?:!%\4;!t8$!Bi^'!#=u9!%\4;!sd'!%\49!sE'_p!/[c&!%\49:!%\4;!si';p+06!%\49:!%\4B:!%\416!%\4:6!%\4&5o!#=u3Z!#=u3Z!#=u~!#=u~!#=uE!#30f!s/t!#4%x!0DRA!/9=,!#4%6QE!#3e7:!#3e%!0OzRQGQQHQ!0O,$QJQQKQQLQ!0MY/QNQ!0L}&!0Lc4QQQ!0L/0!|>8ZO4QQSQQTQ!0KR-!0K#~!0K#=!{'|!#=\w!xC$>!#=\$@O4Q!#=P+DQ!0t#~!s/^!|Dy!0@TA!/s#/!#=GF!-xX%X!#=G;<!|`&;!#=Gm\O4SX!'Ho$:!%fG'!/R/$!%fG,!sG-!#=G;!%fGS:!%fG?:!%fG;!t8$!/Xj&!%fG9:!%fG;!sd'!%fG9!sE'bp!Ej_'!#=G9!%fG;!si'>p+06!%fG9:!%fGB:!%fG16!%fG:6!%fG&62!#=G3]!#=G3]!#=G~!#=G~!#=G=!#3$f!s/k!#3px!0A/A!/ZU/!#=65[!#3T7=!#3T%!0LFRQ]QQ^Q!0KQ$Q`QQaQQbQ!0I}/QdQ!0II&!0I/4QgQ!0HS0!|,8]O4QQiQQjQ!0Gv-!0GK~!0GK=!zrt!#=-wFp!3:]$p!%BD%O\!#=-&HQ!0odz!s/Y!|3y!0=1A!/pJ1!#<}D!2cU%[!#<};?!|O&>!#<}m_O4SXMO!#>N&!#<}%Z!s5,Q7}Q!sG/!#<};_!#<}S_!#<}?_!#<};_!#;5$mp!,k|$!uN;!#<}9!sd&!J|&9!sE'ep!/WA&!J|39!t0%7!si>Ap+06!J|99!sd%!#<}>_!#<}19!#<}:9!#<}&5!#<}3`!#<}3`!#<}~!#<}~!#<}5!~xg!s/b!#3_x!0=dA!0=a1!#<l3q!#3C7@!#3C%!0HjRQsQQtQ!0Gu$QvQQwQQxQ!0FI/QzQ!0Em&!0ES4Q}Q!0Dw0!{t8`O4QR0QR1Q!0DB-!0Co~!0Co=!zal!#<dwJp!2}x$p!%4I%!#iJ$D!s<%!#Rx'LQ!0k^q!s/Y!|-y!0:0A!0:,3!#<gBa!#<g$^!#<g;B!|J&A!#<gmbO4SX!,E5$:^!#<g']!s5,Q7}Q!sG/!#<g;b!#<gSb!#<g%K!86P9!sy$!/TC&!Ju29:b!#<P;!sd%6!Ju59!sE'hp!/Tb&!Ju>9!t0%7!si>Dp+06!JuD9!sd%!#<P>b!#<P1<!#<P:<!#<P&8!#<P3c!#<P3c!#<P~!#<P~!#<P,!~Yg!s/Y!#37x!0:IA!0:F3!#370R7!~s8C!~s&!0E>RR9QR:Q!0DI$R<QR=QR>Q!0Bu/R@Q!0BA&!0B#4RCQ!0AK0!{c8cO4QREQRFQ!0@n-!0@C~!0@C=!zPd!#<7wNp!%:g$p!2[[%P;!#<'&!U?`,!{W~!{W%!s/5!{iy!06NA!06K4!#;zA!2,a%a!#;z;E!|,&D!#;zmeO4SXOO!#=K&!#;z%`!s5,Q7}Q!sG/!#;z;!<FKS:!<FK?:!<FK;!t8$!Bfn'!#<99!<FK;!sd&6!<FK9!sE'kp!&9%,6!t0<7!si>Gp+06!<FK9:!<FKB:!<FK16!<FK:6!<FK&6;!#<93f!#<93f!#<9~!#<9~4!#<1~!#<19!#3=x!07_A!07\4!#<$0M!~y8F!~y&!0AbRRNQROQ!0A4$RQQ!0@<$!0?z/RTQ!0?F&!0?+4RWQ!0>P0!{R8fO4QRYQRZQ!0=s-!0=H~!0=H8p!z?`!#;xwRp!2`j$p!$w]%Pe!#;x&!UQ?,!{O~!{O%!{X~!+_O%!03aA!03^4!#;rAg!#;r$d!#;r;H!{w&G!#;rmhO4SX!2\k%!'u{'!/`7$!'u{+!sG/!#;r;!'u{S:!'u{?:!'u{;:!'t3%6p!,ao$!uN;!#;r9!sd%6!'u{9!sE'np!&4@,6!t0<7!si>Jp+06j!#3F9h!#;rB!'v;16!'v;:6!'v;&6>!#;r3i!#;r3i!#;r~!#;ry!~cg!#3/~!#3/C!04<A!0494!2Nk/Ra!~k8I!~k&!0>jRRcQRdQ!0=u$RfQRgQRhQ!0<I/RjQ!0;m&!0;S4RmQ!0:w0!{D8iO4QRoQRpQ!0:B-!09o~!09o0p!z1`!#;\wVp!2MA$p!$jv%!#eg$P!s<%!#eg'!Ubf,!{V~!{V~p!00>D!00;4!2IL9!#;_&j!#;_$g!#;_;K!{r&J!#;_mkO4SX!/dT%g!#;_'f!s5,Q7}Q!sG/!#;_;k!#;_Sk!#;_?k!#;_;k!#;_$9p!,^R$!uN;!#;_9!sd%6Y!#;_9!t'&1p!&/f,6!t0<7!t0>Mp+06m!#3A9k!#;_Bk!#;_1E!#;_:E!#;_&A!#;_3l!#;_3l!#;_~!#;_q!~[g!~v~!~v<!00qA!00n4!2HR/Rw!~Z8L!~Z&!0;6RRyQRzQ!0:A$R|QR}QR~Q!08m/S1Q!089&!07w4S4Q!07C0!{38lO4QS6QS7Q!06f-!06;~!06;$p!yx`!#;FwZp!$qC$p!2,S%QD!#;:&!Us_,!{9~!{9y!0+sA!0+p4!2C&9!#;1&!1ZU%j!#;1;N!{U&M!#;1mnO4SX!-|n$:j!#;1'i!s5,Q7}Q!sG/!#;1;!Q{MS:n!#;1?!Q{M;!t8$!+vR,!uN;!#;19!sd%6\!#;19!t'&!sJ$!&'$&6!t0<7!t0>P!#\_$!~|9!Q{eB:n!#;11H!#;1:H!#;1&D!#;13o!#;13o!#;1~!#;1i!~Sg!~e~!~e3!0,KD!0,H4!2B0/S>!~L8O!~L&!07ZRS@QSAQ!06e$SCQSDQSEQ!059/SGQ!04]&!04C4SJQ!03g0!z}8oO4QSLQSMQ!032-!02_|p!yj`!#:sw^p!22I$p!$XH%Qn!#:s&!V+9,!{'~!{'p!0%MD!0%J4!2<W9!#:m%;0!#:m$m!#:m;Q!{G&P!#:ml;1O4SX!33+%m!#:m'l!s5,Q7}Q!sG/!#:m:;!QmDS;1!#:m>;1!#:m:!t8$!7:S'!#:m8!sd%4!sd=6_!#:m8!t''7p!%~H,6!t0<7!t0>Sp+073!~n9!sd%!#:m=;1!#:m1K!#:m:K!#:m&G!#:m2;2!#:m2!s8&!#:m~!#:m\!~Ng!~W~!~W&!0%}D!0%z4!2;]/ST!~;8R!~;&!03{RSVQSWQ!03-$SYQSZQS[Q!01Z/S]Q!00~&!00d4S`Q!0000!zl82O4QSbQScQ!0/S-!0/$tp!yY`!#:Twbp!1x@$p!$M%%!#bi$\!s<%!#bi'!V<X0!{%~!{%g!/~#G!/}|4!26G9!#:]&3O2p!#:d$!#:]9T!{H&S!#:]m4O4SX!-ZV%0!#:]'o!s5,Q7}Q!sG/!#:];!Q_JS;4!#:]?!Q_J;!t8$!/?d%7!DUS9;!Q_P;!sd&6b!#:]9!t'&:p!%yz,6!t0<7!t0>Vp+076!~o:!Q_bB;4!#:]1N!#:]:N!#:]&J!#:]35!#:]35!#:]~!#:]Y!~I~!~Ie!/~ZG!/~W4!25S/Sj!~,8U!~,&!00JRSlQSmQ!0/U$SoQSpQSqQ!0-%/SsQ!0,M&!0,34SvQ!0+W0!z^85O4QSxQSyQ!0'z-!0'Ol!yKa!#:Gwfp!$SF$p!1Zn%R!:'u&:!VLO0!zg~!zg^!/z0J!/z,4!2049!#:5&6!#:5$3!#:5;W!{-&V!#:5m7O4SX!0O,$;3!#:5&;2!s5,Q7}Q!sG/!#:5;!QQMS;7!#:5?!QQM;!t8$!,;V,!uN;!#:59!sd%6e!#:59!t'&=p!%uN,6!t0<7!t0>Yp+07!,$=:!QQeB;7!#:51Q!#:5:Q!#:5&M!#:538!#:538!#:5~!#:5Q!~;~!~;\!/z:J!/z74!2/C/T4!}w8X!}w&W!}wRT8QT9Q!0'-$T;QT<QT=Q!0%Z/T?Q!0$~&!0$d4TBQ!0$00!zP88O4QTDQTEQ!0#S<!ye39!ye~!yeQ!#:Gwjp!1`i$p!$=0%Rt!#:G&!V\R0!{%~!{%U!/u;J!/u84!2&b9!#:>&!+ly%6!#:>;Z!{E&Y!#:>m:O4SX!-:B%!6>Z'!/vO$!6>Z+!sG/!#:>;!6>ZS;!6>Z?;!6>Z;!t8$!/4z%7!6>Z9;!6>Z;!sd&6!6>Z9!t''!~K$!%qY&6!t0<7!t0>\p+07<!~l::!#:>B!6>q16!6>q:6!6>q&6!6>q3;!6>q3!s8&!#3W~!#3WD!~&~!~&S!/tBM!/t?4!2%q/TOf?!}i6[!}i&Z!#:0RSQTTQ!/}$$TVQTWQTXQ!/{T/TZQ!/zx&!/z^4T]Q!/z&0!zB8;O4QT_QT`Q!/yM<!yW3<!yW~!yWI!#:$wnp!1PJ$p!$3D%!#`j$h!s<%!#`j&;!VlB0!{#~!{#L!/oCM!/o@4!1}49!#:-&!15l$;!62]$A!{C6]!{C&!62\m;=O4SXWO!#;W&!#:-%8!s5,Q7}Q!sG/!#:-;!62\S;!62\?;!62\;!t8$!Bk#'!#:-9!62\;!sd&6!62\9!t''Cp!%mj,6!t0<7!t0>_p+07?!~j:=!#:-B!62s16!62s:6!62s&6!62s3;!62s3;!62s~!62sB!}t~!}tJ!/nJM!/nG4!1||/TjfBQ1w!Q:I%!}X+^!}X&]!#9uRnQToQ!/vw$TqQTrQTsQ!/uK/TuQ!/to&!/tU4TxQ!/sy0!z18>O4QTzQT{Q!/sD<!yF3?!yF~!yFA!#9mv;2p!$9e$p!14u%SS!#9a&!I@-%!0B<&!zb~!zbB!/iHMp!/iE6!1x09!#9[&!/;'%!6#_$DQ1w!Q1+%!{%+`!{%&!6#^m;@O4SXXO!#;+&!#9[%;!s5,Q7}Q!sG/!#9[;!6#^S;!6#^?;!6#^;!t8$!/&o&!6#^9;!6#^;!sd&6!6#^9!t''Fp!%i~,6!t0<7!t0>bp+07B!~P:@!#9[B!6#u16!6#u:6!6#u&6!6#u3;!6#u3;!6#u~!6#u:!}f~!}fA!/hRMp!/hO6!1wB/U6fEQ1w!Q,1%!}J+!+CU%:!+CURU:QU;Q!/pq$U=QU>QU?Q!/oE/UAQ!/ni&!/nO4UDQ!/ms0!y{8AO4QUFQUGQ!/m><!y83!+?C~!+?C8!#9Ew6p!19p$p!#}-%S}!#9E&!I@p%!0;UB!zT|!/cPMp!/cM9!1rE9!#9?&B!#9?$!5td$GQ1w!/>+%!zs+c!zs&!5tcm;CO4SX!3Hz$;!5tc'!/dd$!5tc+!sG/!#9?;!5tcS;!5tc?;!5tc;!t8$!,mQ,!uN;!#9?9!sd&!5tc9!sE'Ip!%f@,6!t0<7!si=6ep+07E!~B:C!#9?B!5tz16!5tz:6!5tz&6!5tz3;!5tz3;!5tz~!5tz2!}X~!}X8!/bZMp!/bW9!1qZ/UQfHQ1w!-OT%!}<+!+<'%:!+<'RUUQUVQ!/jk$UXQUYQUZQ!/i?/U\Q!/hc&!/hI4U_Q!/gm0!ym8DO4QUaQUbQ!/g8<!y&3!+7q~!+7q0!#9%w:p!1&'$p!#tP%!,d/$4!s<%!#^7'!IBS%!05-9!zR|!/][Mp!/]X9!1lu9!#9+&!6/I$;!5i{$JQ1w!-jX'!zn&f!zn&!5izm;FO4SXZO!#:U&!#9+%A!s5,Q7}Q!sG/!#9+;!5izS;!5iz?;!5iz;!t8$!-xm&!5iz9;!5iz;!sd'!5iz9!sE'Lp!%bt,6!t0<7!si=6hp+07H!~=:F!#9+B!5j916!5j9:6!5j9&6!5j93;!5j93;!5j9~!5j9&!}G~!}G/!/\bMp!/\_<!1l//UlfKQ1w!/Z<'!}-&!+4h%:!+4hRUpQUqQ!/de$UsQUtQUuQ!/c9/UwQ!/b]&!/bC4UzQ!/ag0!y_8GO4QU|QU}Q!/a2<!xt3!+0V~!+0V$!#8nw>p!#z&$p!0cJ%Ti!#8b&!IDZ%!0-S0!z8|!/WcMp!/W`<!1g>9!#8\&!1,s%!5_7$MQ1w!-qF+!zT%i!zT&!5_6m;IO4SX[O!#:,&!#8\%D!s5,Q7}Q!sG/!#8\;!5_6S;!5_6?;!5_6;!t8$!BsV'!#8\9!5_6;!sd'!5_69!sE'Op!%_?,6!t0<7!si=6kp+07K!}{:I!#8\B!5_M16!5_M:6!5_M&6!5_M3;!5_M3;!5_M~!}9~!/VjPp!/Vg<!1fP/V8fNQ1w!/-/+!|u%!+,D%:!+,DRV<QV=Q!/^\$V?QV@QVAQ!/]0/VCQ!/\T&!/\:4VFQ!/[^0!yN8JO4QVHQVIQ!/[%<!xc3!+%2|!#8CwBp!0fF$p!#f2%U!8sN&;!IGS%!0#l&!z#y!/QhMp!/Qe?!1aP9!#8=&!/<F%!5TK$PQ1w!-z=+!zF%l!zF&!5TJm;LO4SX!3pS$;!5TJ'!/R|$!5TJ+!sG/!#8=;!5TJS;!5TJ?;!5TJ;!t8$+07Zp!-Pt$!uN;!#8=9!sd&!5TJ9!sE'Rp!%[b,6!t0<7!si=6np+07N!}m:L!#8=B!5Ta16!5Ta:6!5Ta&6!5Ta3;!5Ta3;!5Tav!}'x!/PrMp!/Po?!1`e/VSfQQ1w!/4H+!|g%!'}~%!/Zm$!1_\3!1_L$!1_:6VWQVXQ!/XV$VZQV[QV\Q!/W&/V^Q!/VN&!/V44VaQ!/UX0!y@8MO4QVcQVdQ!/T{<!1[?2!s8%!1[5~!1[50!#8#YFp!0S`$p!#^'%!#[4$@!s<%!#[4'!ILn%!/yE&!y}p!/KmMp!/KjB!1[Q9!#8,&!5JM$;!5In$SQ1w!$`l+!zD%o!zD&nQ!1Zd6!1ZT$!1ZBROO4SX!6EU$;!5Im'!-A&$!5Im+!sG/!#8,;!5ImS;!5Im?;!5Im;!t8$!/'M&!5Im9;!5Im;!sd'!5Im9!sE'Up!%X0,6!t0<7!si>1p!CgR$i!sd<!#8,>!5J+16!5J+:6!5J+&6!5J+3;P!1Z+3!s8%!1Yz~!1YzXi!|u,!/S,Bp!/S&B!1Z=/VnfTQ1w!$_2+!|Y$;!'vr%!/Td$!1Y73!1X#$!1WmRPO4SX!/5d%!'vr'!/S}$!'vr,!sG-!|Y<!'vrS;!'vr?;!'vr;!t8$+07^p+07!'vr9;!'vr;!sd'!'vr9!sE'Vp!2j&,6!t0<7!si>2p+07!'vr9;!'vrB;!'vr16!'vr:6!'vr&6!'vr3;Q!1X+3!s8%!1Wz~!1Wz$!#<%YJp!#gG$p!09j%V7!#;u&!IW`%!/v|+!}uek!}u,c!}u4_p!-c0'!}u&Sp!#oq'p!#S{?!#;l5!5Q#$;!5CE$VQ1w!$bB+!~9%2!~9%;1Q!1WB6!1V2$!1Ux6W:QW;Q!/Oh$W=QW>QW?Q!/N</WAQ!/M`&!/MF4WDQ!/Lj0!zj8RO4QWFQWGQ!/L5<!1QP2!s8%!1QF~!1QFGl!xR,d!xR4!-\q,!xR&!#j|,p!#AEB!xU6!/}0%!'oy$WQ1w!$\j+!xU%!'oy%;2Q!1Pw6!1Og$!1OU6VtQVuQ!/`1$VwQVxQVyQ!/^]/V{Q!/^%&!/]g4V~Q!/]30!xU8SO4QW1QW2Q!/\V<!1KZ2!s8%!1KP|!#3NYNp+0;!&Jw$;LO4QVh!#3N&!9DK%!/lG&!yq^n!yq,!->_3!sH%!-l@$!yq&!-lC2p!#O<=!yq6!/EE%!55%$YQ1w!$[\+!yq%5!yq&4Q!1Jd6!1IT$!1IBRUO4SX!3M$$;!55$';P!s5,Q7}Q!sG/!#>[;!55$S;!55$?;!55$;!t8$!C&l'!#>[9!55$;!sd'!55$9!sE'[p!%QF,6!t0<7!si>7p+07!-3'9!sd%!#>[>!55?16!55?:6!55?&6!55?3;V!1I+3!s8%!1Hz~!1Hz6o!|V,g!|V4!-y+,!|V&!-y/2p!#<z=!|V6!'i7$;!'i7$ZQ1w!$Z>+!|V%!'i7%;5Q!1HP6!1G@$!1G-6WMQWNQ!/]B$WPQWQQWRQ!/[n/WTQ!/[:&!/Zx4WWQ!/ZD0!y/8VO4QWYQWZQ!/Yg<!1C32!s8%!1C%t!#7AYRp!0#=$p!#G'%!#Xl$L!s<%!#Xl'!-NR%20!#7MI!yl321!yl,i!yl4!-ps,!yl&!-pvG!1CE7!yo'!-5]$!L'~$f\Q1w!$YH+!yo%8!yo&7Q!1BX6!1AH$!1A6RXO4SX!6h9$;!5'&';S!s5,Q7}Q!sG/!#7G;!5'&S;!5'&?;!5'&;!t8$+07fp+07!5'&9;!5'&;!sd'!5'&9!sE'^p!%N0,6!t0<7!si>:p+07Z!}>:X!#7GB!5'A17!5'A:7!5'A&6!5'A3;Y!1@x3!s8%!1@n~+022!|H,j!|H4!/-,,!|H&!/-07p!#@k;!|H6!/PI%!'bS$]Q1w!$X&+!|H%!'bS%;8Q!1@D6!1?4$!1>zRYO4SX!/^~%!'bS'!/zR$!'bS,!sG-!|H<!'bSS;!'bS?;!'bS;!t8$!C8;'!|H:!'bS;!sd'!'bS9!sE'_p!2UZ,6!t0<7!si>;p+07!'bS9;!'bSB;!'bS17!'bS:7!'bS&6!'bS3;Z!1?93!s8%!1?/l!#;CYVp!/y7$p+0;!&F#'!#Gw$!&F#+;!@E$%24!#;C@!}p44!}p,l!}p4!}c$!#m%&!s3$!/0K7p!#RU>!}s6!-=f$;!4}6$_Q1w!$[F+!}s%;!}s&:Q!1>^6!1=N$!1=<6WdQWeQ!/c9$WgQWhQWiQ!/ae/WkQ!/a1&!/`o4WnQ!/`;0!zL8[O4QWpQWqQ!/_^<!18l2!s8%!18bo25!x$,m!x$4!/26,!x$&!/29L!18}5!x$'!'\%$;!'\%$`Q1w!$Un+!x$%!'\%%;;Q!18;6!17'$!16qR\O4SX!3j%$;!'\%';W!s5,Q7}Q!sG/!#6u;!'\%S;!'\%?;!'\%;!t8$+07!z9$!'\%9;!'\%;!sd'!'\%9!sE'bp!2N%,6!t0<7!si>>p+07!'\%9;!'\%B;!'\%17!'\%:7!'\%&7!'\%3;]!1703!s8%!16~d!#6mYZp!0$^$!yc%!#6m&T!s<%!#6m'!@OX%28!#6m7!}b47!}b,o!}b4!/Kv,!}b&!#go,p!#QpH!}b6!4&G$;!4sA$bQ1w!$X~+!}b%>!}b&=Q!16F6!156$!14|R^O4SX!/sE%!4s@';Y!s5,!}b$!sG-!}b<!4s@S;!4s@?;!4s@;!t8$+07lp+07!4s@9;!4s@;!sd'!4s@9!sE'dp!%K^,6!t0<7!si>!#kg$!}b:^!}bC!4sW178!}b;!4sW&7!4sW3;_!14f3!s8%!14\^28!|%+20!|%4!/I6,!|%&!/I9<p!14wG!|+'!'Yl$;!'Yl$cQ1w!$W`+!|+%!'Yl%;>Q!1456!12}$!12kR_O4SX!8jm$;!'Yl'!#3x$!'Yl,!sG-!|+<!'YlS;!'Yl?;!'Yl;!t8$!/b4&!'Yl9;!'Yl;!sd'!'Yl9!sE'ep!2H[,6!t0<7!si>Ap!Cx=$i!sd<!|+?!'Yl17!'Yl:7!'Yl&7!'Yl3;`!13&3!s8%!12x\!#:`Y^p!0,a$p!#=Z%!#:`$X!s<%!#:`'!Lho%2<!#:`-!}T4:!}T,2!}T4np!/\@'!}T&!#o%,p!#U9K!}T6!/s_%!4mg$eQ1w!$Z|+!}T%A!}T&@Q!12L6!11<$!11&RaO4SXeO!#<'&!}T&\!s5,!}T$!sG-!}T<!4n,S;!4n,?;!4n,;!t8$!CXS'!}T:!4n,;!sd'!4n,9!sE'gp!%L2,6!t0<7!si>Cp+07c!}T:a!}TC!4nD17!4nD:7!4nD&7!4nD3;b!10l3!s8%!10bM2;!{s,3!{s4!/hI,!{s&!/hLAp!10}B!{s'!'WN$!LbK$ffQ1w!$Y^+!{s%!'WN%;AQ!1086!1/$$!1-nRbO4SX!2Nn%!'WN';]!s5,!{s$!sG-!{s<!'WNS;b!{s@b!{s<!'Uu$80p+07!'We9;!'We;!sd&7!'We9!sE'hp!2B~,6!t0<7!si>Dp+07!'We9;!'WeB;!'We17!'We:7!'We&7!'We3;c!1/,3!s8%!1-{T!#:AYb!yL%5p+0;!&A$'!#6i$!&A$+;!&A$%2!&A$%!}C1=!}C,5!}C3!/cg-!}C&!/cjV!1/?1!}F'!2[V%!4hH$hQ1w!$\z+!}F%D!}F&CQ!1-R6!1,B$!1,0RdO4SX!8wA$;!4hG';_!s5,!}F$!sG-!}F<!4hGS;!4hG?;!4hG;!t8$!Ci,%7!4hG9;!4hG;!sd&7!4hG9!sE'jp!%Lj,6!t0<7!si>Fp+07!:E79;!@`:B;!4h^17!4h^:7!4h^&7!4h^3;e!1+r3!s8%!1+h<2>!{e,6!{e42p!#B|'!{e&!/xAFp!1,'@!{e'!'UY$;!'UY$iQ1w!$[\+!{e%!'UY%;DQ!1+>6!1'-$!1&tReO4SX!1pd%!'UY'!0;|$!'UY,!sG-!{e<!'UYS;!'UY?;!'UY;!t8$+08!xb$!'UY9;!'UY;!sd&7!'UY9!sE'kp!2=X,6!t0<7!si>Gp+07!'UY9;!'UYB;!'UY17!'UY:7!'UY&7!'UY3;f!1'33!s8%!1'%L!#9}Yfp!#<?$p!~G&!#9}$!yl$!-@Y+;!&@j%2!&@j%!}8'@!}8,8!}844p+020p!#pd$!}8$!#pZ,p!#WiQ!};6!3]i$;!4cU$kQ1w!$^o+!};%G!};&FQ!1&LA29!u345!#<1+!u3&!/xu[!1&g-X!#3E&!1&P$w!$V{+!u%%!'L}%;GQ!1%s1XiQ!1%s0n!0/3%mp!/o6$!1%s$2G!0w%$!1$c$!1$QRjO4SX!5>J$;!4Mx'!01z$!4Mx+!sG/!#3h;!4MxS;!4Mx?;!4Mx;!t8$+088p+08!4Mx9;!4Mx;!sd&7!4Mx9!t''0p!%=t,6!t0<7!t0>Lp+07l!#3h9j!#3hB!4N717!4N7:7!4N7&7!4N73;k!1$;3!s8%!1$1,Xk!#3kykp!0@y$p+0;iO4QX4!#3_&!3^q%2IO:SXl!/x4+4ApB!1#d2m!{Y&l!sy$O!0/7&Xi!~g$2F!{a%!0~T$!0~BRiO4SX!2j6%e!{a+d!s5,!{a$!sG-!{a<i!{aTi!{a@i!{a<i!z\%7p+08!4at9!sd%4!sd=7!4an9!sE'op!2/\,6!t0<7!si>Kp+07!'Ml9!sd%!{a?i!{a2C!{a;C!{a'!4as3;j!0~+3!s8%!0}z5XkQXlf0Q!0|j$!0|XRmO4SXn!y;%!4EI'!0H:$!4EI+!sG/!y\<!4EIS;!4EI?;!4EI;!t8$!CWb'!y\:!4EI;!sd&7!4EI9!t''!w^$!%;W&6!t0<7!t0>O!zL$!y\:m!y\C!4E`17!4E`:7!4E`&7!4E`3;n!0|B3!s8%!0|80!0{~RnO4SX!2-S%!':G';i!s5,!yI$!sG-!yI<!':GS;!':G?;!':G;!t8$+08<p+08!':G9;!':G;!sd&7!':G9!t''!#=-$p!1pA$6!t0<7!t0>Pp+08!':G9;!':GB;!':G17!':G:7!':G&7!':G3;o!0|=3!s8%!0|3H!#<[Yop+0;k!#<[$m!#IH'!yh$k!#IH'<!3]N%2!DBi$!0{nQ<1O4SXp!zS%!'-N'!#=/$!'-N,!sG-!zt;<!'-NS<!'-N?<!'-N;!t8$!CH~'!zt9<!'-N;!sd&7!'-N9!t''7p!1a$,6!t0<7!t0>S!#=e$!zt8<!'-NB<!'-N17!'-N:7!'-N&7!'-N3<2!0|,2!s8&!0{{W<2O4SX!5<q$!0W7$!yA$m!s5,!yA$!sG-!yA<2!yAT2!yA@2!yA<2!x<%@p+08!46<9!sd%4!sd=7!4669!t''8p!1\],6!t0<7!t0>Tp+08!'+{9!sd%!yA?2!yA2L!yA;L!yA'!46;3<3!0{e2!s8&!0{[F!#55X<3p+0;oO5p!{u&!#55$!yf$o!#55+!3SG%2!Gqr$!zl%!0{PE<4O4SX!5uc$<!'$x';o!s5,!zl$!sG-!zl<!'$xS<!'$x?<!'$x;!t8$+08Bp+08!'$x9<!'$x;!sd&7!'$x9!t'':p!%+$,6!t0<7!t0>Vp+08!'$x9<!'$xB<!'$x17!'$x:7!'$x&7!'$x3<6!0{g2!s8&!0{]4<7!0{]2!s8&!0{SD!{=Z7p+0<3!{=%5!{='!0Wc$3!{=,!3BX%2!@`=$!t|+9!0{H2<:feO3Q!0{>2<;ffO3QW!$Slw<;!u>$!u9%9!u9+!s5$7!u9,!3+5%2!CzZ$!th+=fhO3QWyp+02nfj!28^$![=9$!t'$Ep+0<Dp+0<Cp+0<@fj!tT:!tC$:O5O6QX7Q!0bA%<<!#an'<?O2SXs!s6,>O2SXtp!1k&%!0kt/!sI'!/RR%!sL$<;!0kZ0X!wH$<O!0bb2F!0_e%!u/%O!0_e3!&973!Y@%%p+02!&97%!Yfb%p!Z0`'p!#o?0p!0hWJ!0bC$FQ1wp!#oB-!#bR$!&9g%;`Q!0gr6_!0bB'GQXt!0bB2E!u[&!w_%!u[5!&FT3!Y#e$Ip+02!&FT%!YFm$!0_Dd!#e;%Xt!u-$1E!uc&!#e['!uc%!&Fp%;_Q1|fl!uc3^O5Q!>3sa<A!yG%5SXu!z+%!{o';!y`&SXvO4SXw!vQ$!{s&_g06M2p+0<Hp+0<G!yW$p!{]1fmQ!sy&QXv!&?62p!Y;m'p!y[+p!yXmp!#un3!yP$p!#mA%2_p!X0T'f2fDp+0;W!0c46QX;Q!0_J+<?!0_J&!vT%?p!X[i$!0YF%B214Cp!0_4,p+02mp+030fmf8!wy%op!XBp%;HO!'X_>!;Q4BXw!#4O&C!;Q4$2_O:e!>rY$!0ZX/!B/5$!0Z=~!0Z=9pB!0Z6F!sL$!0Z/L2Af0p!Y~1$!s@%!s`H!0Z$C!sL$I!sLHJ!sLHK!sLHL!sLHM!sLHN!sLH!0YQkm3t6'!sy$m!sSEn3t5!sS%n!sSEo3t4!sS%o!sSEp3t3!sS%p!sSEq4x1!?&9$4q!sTEr3x9!sS%r!sSEs3x7!sS%s!sSEt3x!vZ&t!sSEu3x!vZ&u!sSEv3x!vZ&v!sSEw3x!vZ&w!sSEx3x!?,z$4x!sSEy3a!v+&y!sSEz3a!v+&z!sSE{3a!v+&{!sSE|3a!v+&|!sSE}3a!v+&}!sSE~3a!v+&~!sSD503a!z4%50!sSE13a0!sS%1!sSE23x!t$&2!sSE33t!u&%53!sSE43t!t$&4!sSE53t!u&&5!sSE64xra!sT%6!sTA4Ai572HB!sR$7!sR'!0\W`!sL$d!s+$eO!0\C@!0ZT0!0\CLLu!0\CI583Nee!uT$8f0O1i591rn10213^15901021113>1112!<g[$^pB2159i5:4Hl31!s4$:!tdGeQLuQJDO2QLs!1ITQ9VQJNQJOp+09!O/66!;i+0Lt!;hq,5;2Nl!uV$;!uV%<1sn200115<!uT55<i5=4Hgot!s4$=i5>3Hbp!s3$>i5?3Hnx!s3$?i5@5Hhv!uw&@i5A4HzlN!s4$Ai5B6Hfrom'!s6$Bi5C6Hused!s6%Ci5D4HBA!sT%Di5E3HMV!s3$Ei5F3Hpk!s3$Fi5G4Hlvs!s4$Gi5H4Hcr!s4%Hi5I3Hz!si%Ii5J5Hzacc!s5$Ji5K2DA!s2$Ki5L5HBtop!u{$!@;f$!=7a2!{/0!vU%M5HAlo!t~%Mi5N3IN!sw%!t@$3Hi5O2Bo!s8$Oi5P6Hbelow!s6$P!s+'013Ji5Q3Op!|-$5!0o:7!tE1R3INO!sf$Ri5S4Hown!s4$S!tD$;!sz$A!s+$!}I$3Cp!B4&$p+!W6@%ffSO9i5T5E!B#g$215T!s+1013?f8f0f3!#CF'!A=r'i5U4Eop!s^%U!sR%!u1$U!vP?!~Y'3@!sL7!~Y/i5V3Hol!t,$Vi5W2H!x<%Wi5X2F8!t9$Xi5Y2F!ti$5Y!vP?!#4z$Z2F6!sR$Z!sRE[2F5!sR$[!sRE\2F4!sR$\!sRC!uq$A!sLHc!tFE]2F1!tF$]!yDE^5Ok18i!va$^i5_3HU!zp%_i5`2Eu!s2$`i5a4Ok!;rB$5ai5b4Ok2!u~%b!xECi5c4Ok!0z7$5c!xsHb!uZEd4Ok22!sz$d!sTEe4Ok!0qV$5e!sT'!0~:;5f4Ok2!|~%f!t&Eg4Ok19!sT$g!sTEh4Ok1!zd%h!sTEi4Ok1!{-%i!sTEj4Ok!0}j$5j!sTEk4Ok1!x2%k!sTEl4Ok1!x2%l!sTEm4Ok13!sT$m!sTEn4Ok1!x:%n!sTEo4Ok!0;Y$5o!sTEp4Ok1!x:%p!sTEq3Ok!x9%q!sSEr3O!1%L$5r!sSEs3Ok!x7%s!sSEt3Ok!x6%t!sSEu3Ok!x5%u!sSEv3Ok!x4%v!sSEw3Ok!x3%w!sSEx3Ok!x2%x!sSEy3Ok!x1%y!sS?!AP:&3Ji5z3Hby!sY$z!t-E{4Hmok!sT${!sTE|3Hz!t\%|!sSE}3Hz!yf%}!sSE~4Herr!sT$~!sTD604HfdnpB0160!sTE15Hwant!sU$1!sUE25Hsize!sU$2!sUCpB013;!s{E34H!WFK%63!sTE44Eai!uV%4!sTE54Edi!vZ$65!sTE64E!WGn%66!yiBEi673Es!y5$6!BqR$!#3}+!#:5>p!sLHJ!sLCi683L!#7N$68!sSE94Hg!{2%69!u~E:5Hfil!xU%:!sUE;4Hrng!sT$!x]F<5Hdisj!sU$<!sUE=2Hz!sR$=!sRE>4Hmem!sT$>!z\HB!szE?3Hzs!sy$?!syHC!sL'!#bd>2!#B_7!#R{-!s+$d!sLHe!sLHf!sLHg!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLG3D!sL?213>i6@2HUpB016@i6A5HrngE!s5$!#K-+!#3z;B5Hacc!sU%B!sUEC6Hhome!sV%C!sVED4Hcl!sT%D!sTEE4HBfh!sT$E!sTEF4HB!XgC$6!#nt?!#8W$G4STKfpB216G!#?V&216Gi6H4LOW'!s4$Hi6I2MI!s2$Ii6J3STK!s3$J!s+%i6K3Hbd!tB$Ki6L3Hc!#;Z$L!t}EM4Hcl1!sT$M!sTCpB013!1LQD6N3H!W[0$6N!sSEO5Henv!vO%!#mm'1!vO9Di6P2LK!sR$Pi6Q2LV!s2$Q!u^ER2CR!sR$R!taES3VS!t_%S!sSET3SP!sS%T!sSEU3FRS!sS$U!sSEV4ART'!sT$V!sTCpB013a!szEW4Hr!#=c%W!sTEX2H!#;Y$X!sREY3He!#Ad$!#X@D6Z3Hg!za%!#XAD6[3Hf!t$%!#XBD6\4Henv!sT$\!ydE]3Hl4!sS$]i6^3Hl3!s3$^!yfE_3Hc!s`%_!sSE`3Hc!t$%`!sSEa3Hc2!sS$!x>Fb3H!1Ey$6!#WZD6c3Hc!zi%!#ZcD6d3Hf!tU%!#X-D6e3H!<gL$6e!sSEf3H!#5w%!#X+?!#N;,6g4Lst!zu%!#X2D6h3Lmi!sS$h!t/Ci6i3HA!#8'$ii6j3LRT!s3$j!woEk3LOW!sS$!#WfD6l5USP!#HC%!#WgD6m3SPH!sS$!#WfD6n2LO!sR$!#WdD6o3LO!#40$!#?f'!|,=p3Hfc!sS$pi6q5Hfro!~n%qi6r5Huse!#9k$ri6s2Hu!s2$si6t3Hrl!s3$ti6u3Hba!s3$ui6v4Hac!sx%vi6w3HlN!s3$wi6x3Hk!s[%xi6y2H!x\%yi6z2H!wf%zi6{4E!Wm=%6{i6|3E!#j2$6!<L=$si6}3HF!yL$6}i6~3H!=UT$6~i702FRpB0170i714Hi!#3'$71i722Hb!s2$2i733Hb!~5$73i743Hb!}m$74i753Hb!{v$75i763Hb!{V$76i772!#<]$77i782!vO%78i791F!s1$9i7:2u!xi$7:i7;2u5!s2$;i7<2u!t<%<i7=2u!t;%=pB014!1^G$!0pW$!0pk$!0q#$!1]^$!;3U$:!s+$;!s+$<i7>2u!tp%>i7?2u!to%?i7@2u!xn$7@pB013!wn$3!uu$3w!s+$x!s+$y!s+$!1m/$!@0H$|i7A2!w%%7Ai7B4lef!wD$7!=]T$ti7C1!wo$7C!sW$Vi7D4acc!xD$7Di7E4ac!#3z$7Ei7F1g!s1$!v6$27i7G2!@hM$7Gi7H3mo!wt$7Hi7I3P!x%%7Ii7J3Σ!s3%Ji7K3lvs!s3$Ki7L3cr!s3%Li7M2I!|A$7M!t,$8o").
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
  ltac2:(KReplay.run1z_chk (kr_t_PGz_readAK ()) [] "#GD6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3p'4p'5p'6g000NS10g04F[f0O1g0000S11Q10g000mp,2RTO1g01I9S12p-0pB1000Q12g004ep,3ptrp,2DSp,2ISO3S13p,2Stg0028S14g002[S15g0039S16Q!s%1g003^S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g004CS1?Q14Q15Q!sP%@O1S1AO1S1B!tj%S1Cg0062S1DQ11O1Q11Q1DQ!sJ%EQ1EQ1>!s%1!s85!s%Kg01IoQ!uT$<aS1F!uK$!uC&GO1Q1>O2S1H!u#';O1!vk$J[S1Ig00NGS1Jg00;fS1KQ1KfWp,5cr_ofg00X5S1LO1O2!s:-YHS1M!s:2RFS1NO1O2Q1JQ!sm%X!sE-Z[S1O!sY/Q!sh1Q!sc%g00PDS1Pg00P^S1QQ1Q!sm$lv!sJ$!tW'!s5&M!s51!tM&PQ!s^%Y!s@,O!s^Eg006RS1Rf[fZfYfUfTfVO6g02jIS1Sg00GES1TfUQ1Kg017gS1UQ1=p,2spO2S1Vg01TMS1W!yp1F!y5$!s$'S1XO1S1YO2S1Zg02kWS1[p,4addrg00:YS1\!{23p,2g0O4O1S1]p,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1fRfQfPfOfNfMfLfKOFO4g01KPfZ!y&$Laf[!s/$O:S1^!}/$f]g01PFS1_f\f[!vH$=fS1`g01QPS1ag02llS1bg02n6S1cfMg01SgS1dQ1=Q1ZO2S1ep,2gpp,2tpfLfKfJQ!sD&]O2S1f!s4%g00<CS1g!vU$!s%}!|#&hO1S1iO1S1jO1S1k!wm,!wu,l!s;5!s$62S1mfIfHfGfFfEfDfCfBfA!uX'Kp,2Bfg00K=S1nQ11fWO2S1oO2O2f@!sL%fVO2!sV+g030UQ1]Q!v$&!t~$O2g0315S1pO2O2S1q!sU+!sP':O1S1r!sD%s!sD'oO2f?!s3'!zg$t!s_4!zh%!v,$uO1S1vO1!sl%wf>f=f<f;OOf:!wi'6G[O2S1xf9g012US1yQ1>O1S1zfXg033SS1{Q1TO1O7O2f8O5g00DmS1|Q1`Q11g00?@S1}g00@MS1~!{U3f[O4O1g00AWS20O3!s2$`7S21Q20fXO2!sm%!u5$!vk$ZO2fYO2p,4len0O3g00B5f\f^f[O3Q1Jg00h=S22!t74_O4Q1KQ!s@5!}$&S23!t1&\O2O2O2g04K\f`!|+$N2f@!ti$CQp,2hbg00CmS24!|+$DMS25Q1`g00>@S26!sH$Q24O3S27Q1|Q27O1S28O2Q25Q27Q28Q27f0!s'$i201EpB0120f0O1Q28g04:4S29Q27g01HT!su$f0!v%%!t+&g00>`S2:!uv$OAS2;!s@'Q26Q26p-0f0g00EFS2<Q1EQ1Eg00E`S2=g00F;S2>Q1Tff!zj'HRS2?feO1O4S2@Q2=!x++I`S2Ag00J@S2BQ1Af0O2O1S2Cg00J`S2D!wP&!vZ&eO2S2EO2S2FO3Q!t4&!{{'Q!s@%Gf0O4O2O2i214rest!uu$1O2!tF+Q1}Q!yB6gO4O1Q20O3S2H!sP$!#<Z$fdg00=FS2I!s5$O3S2JO2i222hbn0112200020100!t8$2f7Q2:f0O6!t?Cf!t?+!t</cQ!t7+O2f;g06NQS2KQ2HQ2Jf!{'$i233HBApB2123!s+$0O2!xT,i241si251ei261nn200112400021012511126!s]$4!yF$!xL7Q!xG'Q2=!w/&c!w+&?fbO1O4!uT,2CQ!wo3bO2S2LO2!wl+c!wl,LO2!wi'!wa%S2M!wdEd!vK8a!vK/!wS84Q24!wS%!uG4b!uG+a!uGDaO2S2N!uG-b!uG,N!uG3O2!t<&2Mg01mSS2OQ1Tg01naS2Pp,5nstepg01onS2Q!#E1&9YS2RQ2RQ13!uV'O2S2SQ1!s-$Tg04TQS2Ug022OS2V!s^$O1!#3w44gopsp,5gfuelg01@CS2WflO1fefafbO:fdQ2T!se$Q1IQ!tk$Q!tf,Q!ta&Q2Sg04R3S2X!s6-Ud!wa42O4O3f1g04W9f0O:i272c'!v%$7i282s!s2%8i291x!s1$9S2YfCO:f0!wW0e!wW+d!wWDdO2S2Z!wW-e!wW,Z!wW,!t'$!#3y+Q2AQ!#3o$1!#3o$[Q!#3Q/2Gf1O4O2!v3>TQ2UQ!wDKQ2WfpO1fifeffO:fhQ2YfG!uo$!tA%h!ui+g!ui2!tw'4O2S2\O1!ux4hO2S2]!ux-i!ux,]O2f4!u?%!sw45O2!st6iO2S2^!st-j!st,^O2f5O4!v3otO1fmfifjO:flQ2YfK!x|%!ty17O2S2_!t|6kO2!ty-m!ty+!sD%lO2O2f8O4p,3HbEf=O1!xv$1Q20!sN$O2S2`!s9&!sa&!#>1&2S2ag00`SS2b!#@_&!#Cj$2c!s6$kO1S2!z<$eO2S2fQ2=p,6clientp,1cp,2sEp,2sp!s~05S2gQ2=g00dHp,2Clp,7cl_live!s\'!sW16S2h!sW%ecQ1Tp,2mE!sG04S2i!sG%flp,2RTp,2Σ!sI3j!#MX%23!uX+g00iPS2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2r!vB$`Q2q!xjoyO1frfnfoO:fqQ2YfP!{w%!t6%=Q2fQ2p!t?o}O1fvfrfsO:fuQ2YfT!t?%!t6%=Q2gQ2o!t?np+01BO1fzfvfwO:fyQ2YfX!tB%!t9%=Q2hQ2n!tBrFO1f~fzf{O:f}Q2Yf\!tB%!t9%=Q2iQ2m!tBrJO1p+01Cf~p+01@O:!us$Q2Yf`!tK%!tB%=Q2jQ2l!tKrN!tK%G!tP$p+01D!tN%FQ2Yfd!tN%jQ2lg01h?Q2=!{r$gQ!#ZP3!s%X!#Ox:6Q!#OPI!s$@S2sp,2l!}G$t!u1%!s6$Q2DQ1V!u<$XO1S2uO2S2vO2S2w!uW'K!sG$rO2g01i`O2S2xQ!#HB,baS2y!sI'S2z!#Fq%{!se&2Dg01dLS2|!#3[+O2S2}g01k2S2~O2!tg'30!tA+!s9$g01lCO2Q!t^$31!#6\$!#P#06Q1jO1S32!u\&33O2S34Q2bQ!#6^%!vf+GO1S35O1S36!sQ%7O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!#>0%tQ3>!z&rS!z&%Lp+01Hp+01I!z&%KQ2Yfi!z&%!tE%=Q2wQ3=!tNrW!tN%P!tS+M!tN%OQ2Yfm!tN%!tE%=Q2xQ3<!tNr[!tN%T!tS+Q!tN%SQ2Yfq!tN%!tE%=Q2{Q3;!tNr_!tN%X!tS+U!tN%WQ2Yfu!tN%!tE%=Q30Q3:!tNrc!tN%\!tS+Y!tN%[Q2Yfy!tN$!tE&=Q31Q39!tNrg!tN%`!tS+]!tN%_Q2Yf}!tN%1Q39p,5Hlawsg023X!#>w$St!t1+Cl!#aX%p,3envp,5frame!#@P'O8Q2=g024j!sa83envO5S3?!sL%6?!sL@@!sL%7P!tR@O5S3A!sP%8g!ss:4S3B!sI%:9!uJKO7S3C!s[%;P!s[CO6S3D!sS%<b!uK@E!sL%>3!sL<!tO+6S3F!sT%?L!sQ&!sK$!sE&3S3G!sE%@d!sE9H!sE%B=!sE9I!sE%CU!sE9J!sE%Dn!vMB!xi'6S3Kg02FF!uPD!sZ,7S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3X!|3rl!|3%ep+01ap+01b!|3%dQ2Yp+01!#Q&$3?Q3X!}^$@Q3W!tQq20!tQ%i!tV+f!tQ%h!tQ&!#Od$!tH&=Q3AQ3V!tQr4!tQ%m!tV+j!tQ%l!tQ&!#N&$!tH&=Q3BQ3U!tQr8!tQ$2!tV,n!tQ$20!tQ&O!tQ%!tH%=Q3CQ3T!tQr<!tQ%5!tV'22!tQ%4!tQ&S!tQ%!tH%=Q3DQ3S!tQr@!tQ%9!tV+6!tQ%8!tQ&W!tQ%!tH%=Q3EQ3R!tQrD!tQ%=!tV+:!tQ%<!tQ&[!tQ%!tH%=Q3FQ3Q!tQrH!tQ%A!tV+>!tQ%@!tQ&_!tQ%!tH%=Q3GQ3P!tQrL!tQ%E!tV+B!tQ%D!tQ&c!tQ%!tH%=Q3HQ3O!tQrP!tQ%I!tV+F!tQ%H!tQ&g!tQ%!tH%=Q3IQ3N!tQrT!tQ%M!tV+J!tQ%L!tQ&k!tQ%!tH%=Q3JQ3M!tQrX!tQ%Q!tV+N!tQ%P!tQ&o!tQ%!tH%=Q3KQ3L!tQr\!tQ%U!tV+R!tQ%T!tQ%23!tQ%KQ3Lp,5HenvEg01WVS3Y!t6$!#<7<!#Zo+9cl_frames!#Z8-!#[c+mEg01Z?S3Z!u&57dblocksp,7i!s0%g01[PS3[Q13!#sU$2O6S3\!#[z&tp!#NO$@Q2=!tY'!t9/Q!sQ57S3]Q!#Oz%>!s>$!#w8&2OAO2O3S3^!#>|$PSS3_Q2R!tv%!#hZ$3`Q3`g02Q4S3aQ2RQ11!s?&bg00:9S3c!s9%!$#t'1\2S3d!sj+!#o,$g01]fS3e!s=14S3fg00^@S3g!#Q8/3hO3i2:2pnpB012:Q3\O3!ts%QKS3iQ3b!#_:0O1Q3h!sI$Q3i!tu'0O2S3j!wh11cO1g00Q5S3k!tA1lO3Q1PQ2BQ3bQ3hO2S3mQ1Q!s7%!t<3O2S3n!sA$`Q3!#x5%!s$'S3!#\Oq2a!{,%Zp+02Vp+02W!{,%Y!{,&8!{,%]Q3op+026Q1Rp+02b!sb$p+02`!{s$p+02[p+02]!#t_$!{K^!t#$,1c!st$!t'$Q!{FIQ!{A%+02^O2S3pO6S3qQ1e!{B4!#ET&!{D'!t7$,2m!s0$!{K%Q26Q1DQ3bO1!#zj&99S3r!x/$!zU+2BfQ2aO4g01XiS3sO3Q3s!#sF,000S3tO7!yu%G`S3u!#G;3!wd,!v=&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!u|5!vU-1]Q3pO!#L`%HoS3v!tD3Q3p!#mD,g02JES3w!tj4!vq$4g02KRS3x!|='L`S3y!uC:6rd_eofQ3p!y'%7Q2=Q27!#iY0+02^!#iY5!$;N%!t2$N6S3z!y--+02!}e%!#we%3jO1S3{Q!}$'!{8$2Q!}$$!#nr+|!sC02}!sC,Eg01eZS3!sH13!#]K03!sW'!#]m%c;S3~!sH040p+02cO2Q!s?'!sp%!#pH%!~Y+g!sC/S41O2Q1QQ3mp+02b!$'V$1fhS4!$+-'!y'$Q3hQ41Q3\Q3qO6!~p1!s$,!~wrf!~w%_p!~8'\!~w%^!~w&=!~w%!~F`c!xu'!t4$^!~FT`O2O6!~@J`!~@+_!~@%!}O&Q!}J~!}J/`!tI$!}J$!u5'!xr$3!}W$Q!}R643!#wp-!}M9aO4Q!}H&Q!}CD4!vS&!}C;a!}C?Q!}>-d!uB$!|T+!}61d!}6?d!}63Q3!sC1!|z0Q!|f%f!|f1d!|f?dO2S44!|f/e!sU$!|a74!|a$!z2I43O6!}2?!z39a!z3+`!z3~!z3=!#=8$!z30bO2S45!z3=5!z3Eb!z3P5!tW$!z3<b!z3Ke!uB$!z3:e!z3?e!z3?e!z3:g!z31e!z3?eO2S46!z3/f!z3<6!z3O5!z3=!#8=qj!#8=$!#74+`!#8=$b!#8=%AO:f0!{J8c!{J+b!{J~!{J=d!tS$!{J0!wV$7!{J=7!{JEe!{JP7!tW$!{J<e!{JKh!uB$!{J:h!{J?h!{J?h!{J:j!{J1h!{J?hO2S48!{J/i!{J<8!{JO7!{J?!y\~!y\1e!x0$!y\0fO2S49!y\=9!y\Ef!y\P9!z7%!y\;f!y\Ki!uB$!y\:i!y\?i!y\?i!y\:k!y\1i!y\?iO2S4:!y\/j!y\<:!y\O9!y\;!#5~qn!#5~$gp!#6'&d!#5~$f!#5~%E!#G=$!zs~!zs-!tT$f!zs0hO2!zp<!sK+!wL$;!z}Ei!z}P;!tN%!z};i!z}Kl!uQ$!z}:l!z}?l!z}?l!z}:n!z}1l!z}?lO2S4<!z}/m!z}<<!z}O;!z}=!x9AjO2S4=!x9Ej!x9P=!xl%!x9;j!x9K!vA$h!x9:m!x9?m!x9?m!x9:o!x91m!x9?mO2S4>!x9/n!x9<>!x9O=!x99!#46p32!#46$kp!~e'h!#46$j!#46%I!#46$!yP>lO2!yMEm!yMO!t%+!vz$?!t3%!yZ;m!yZJ3!#9Z%!yZ830!yZ>!sC$!yZ;!s`%!yZ532!yZ030!yZ>30O2S4@!yZ-31!yZ<@!yZO?!yZ;!wtAn!wtXnO2S4A!w~%!wt;n!wtK!zT$l!wt:1!wt?1!wt?1!wt:3!wt11!wt?1O2S4B!wt/2!wt<B!wtOA!wt7!~Nr6!~N%op!~S'l!~N%n!~N&M!~N$!y3>30!y3W!vS%C!sf%!y3:31!y3K4!u9$!y3:4!y3?4!y3?4!y3:6!y314!y3?4O2S4D!y3/5!y3<D!y3OC!y39!wJO2O2S4E!wT%!wJ;2!wJK5!x:%!wJ95!wJ?5!wJ?5!wJ:7!wJ15!wJ?5O2S4F!wJ/6!wJ<F!wJOE!wJ5!}Ur:!}U$33!}Z'30!}U$32!}U&Q!#<}$!xaL4O2!sv$!x^<5!x^K8!sn%!x^98!x^?8!x^?8!x^::!x^18!x^?8O2S4G!x^/9!x^<G!x^N!vd+5O2!xh7!vo86!voK9!wf%!vo99!vo?9!vo?9!vo:;!vo19!vo?9O2S4H!vo/:!vo<H!voW6!vo5!|Wr>!|W%7p!|\&34!|W%6!|W&U!|W$!x-68!x-K<!t-$!x-:<!x-?<!x-?<!x-:>!x-1<!x-?<O2S4I!x-/=!x-<I!x-W9!x-7!v<0=!vj$!v<:=!v<?=!v<?=!v<:?!v<1=!v<?=O2S4J!v</>!v<<J!v<W:!v<3!{BrB!{B%;p!{G'8!{B%:!{B&Y!#8s$!wS,?!td%!wS9@!wS?@!wS?@!wS:B!wS1@!wS?@O2S4K!wS/A!wS<K!wSW=!wS5!u{6A!u{?A!u{?A!u{:C!u{1A!u{?AO2S4L!u{/B!u{<L!u{W>!u{1!zNrF!zN%!y|$!zS$<!zN%>!zN&]!#Jr&!w:1C!w:?D!w:?D!w::F!w:1D!w:?DO2S4M!w:/E!w:<M!w:WA!w:3!u\6E!u\?E!u\:G!u\1E!u\?EO2S4N!u\/F!u\<N!u\WB!u\/!ynr!$qC$3Cp!ys'!$qF$3B!yn&a!#Qb,!vs-G!vs?H!vs:J!vs1H!vs?HO2S4O!vs/I!vs<O!vsWE!vs1!u=6I!u=:K!u=1I!u=?IO2S4P!u=/J!u=<P!u=WF!u=,!y0r!$v$$3Gp!y5'!$v$$3F!y0&e!y0+!vT0K!vT:N!vT1L!vT?LO2S4Q!vT/M!vT<Q!vTWI!vT/!tv1O!tv1M!tv?MO2S4R!tv/N!tv<R!tvWJ!tv'!xJrR!xJ%Kp!xO'H!xJ%J!xJ&!$tK$!v5/Q!v51O!v5?PO2S4S!v5/Q!v5<S!v5WM!v5,!tP9QO2S4T!tP/R!tP<T!tPWN!tP%!w]rV!w]%O!wb+L!w]%N!w]&!$wZ$!ug7S!uU$!ud+T!ud;!sY-TO2!upWQ!up%fa!$D>`3U!#Os&Qp+03P!tVTR!$D>:!$Wt'+03R!t/$!t&TSO2O6S4U!t,1!$5?$^!s+$_Q3`!s%$a!wO$f!vw/WO2O3!$Vo%4U!#5`$!$Vj9!s[,VO2S4V!sS,!$Vn5!#C^-VO2!$Vf-4V!xl&!$VK&4UO!#PF,!#3Fs!$}p$3!~L%!y+%!zg$S!zg%32!$98$!wQ/!ze%!wQTU!xU5!wNKZO2S4W!wQ+!tHSV!xs%X!x/JYO2S4Y!x/LY!x/2Y!x/3X!x/3!ujH[!z:-!ugSW!ug%Z!ug?4W!uXLZ!uX2W!uX3Z!z_~!%+%$3X!z8+!%+%$3W!z_&6!#Tm$!voE^O2S4[!vr\Z!vr%\!y[J]O2S4]!w%L]!w%2]!w%3\!yY4!ub?_!yS^[!u_%^!yS@[!uPL^!uP2[!uP3^!yQ|!%1+$3\!yV+!%1+$3[!yQ&:!yQ%!vg?aO2S4_!vj\]O2O6!vg@_!vgLa!vg2_!vg2!tjS^!tj$!yj1!{<CbO2S4`!u%Lb!u%2`!u%b_!u%/!yCr!%5y$3`!yH+!%5y$3_!yC&>!yC%!v@Cd!%Pi$!v=He!v=1!sl-!$Qn$!vI_b!vI1!t^Hf!t^<f!t^dc!t^,!x#rk!x#%d!x++a!x#%c!x#&B!x#+!uuBh!uu<i!uudf!uu,p+021p!#B&%f!x\$!suTg!#B&3fAO8g03=1Q1!yX'g03>=!s5&fQ1ZQ1[Q!%w`g!v|$p+03b!w5$!w?+_p+03^p+03]p+03\OFS4!sD$@O5g02QdS4b!t^0KQ1ZQ2Ag03?SQ4aO1O1O2O4g02g]S4c!#]C%1V!sP+Q2W!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%xg01@bS4dO1O1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1!s$~!s$~!s$~!s$~!s$~!s$ZS4tO1S4uO2S4vO3S4w!#7O3!sB$xO3S4yg00TkS4z!sG$1!sP%O1Q11f!%vd$9!s9-!%\R$]=S4{!s<%f!%2L%i2;1y!sU$;!%rb%4|!t=$Vg00W[S4}!tN%O2Q4vQ4xg00V2S4~!tC'!s%/K!tJ0!s19K!sS&!s~$g03@d!tl'3AGQ1K!tf$2O4O2i2<1m!s]$<!s+$6Q1ZQ1Z!s`%Q1ZO2Q4uQ2ug03AkS50Q10!tZ,2AQ2A!tR;0!sj&2Af0O1!%xm%9S51Q4tQ2u!sD'uO2O<OBO<g00O]S52!#@P7lO2O2S53!#@S_i!#@S$S54O2S55O2Q1JQ2AQ53O1S56Q1KQ2AQ3nO1S57!s?$4O1S58O2S59O2S5:Q4z!uw'P!uq$Jg00UPS5;Q53Q56!uK&56O2Q55Q59Q4~!sW$!vV0g00VXS5<!v^&2AQ1Kg00W8S5=Q3nQ57!sn'7O2S5>Q54Q58!s:'8O2OBO<f2O4Q5:Q!vO:m!vO%?!#e`+nO2S5@!uk,?O1S5A!uk'mO1S5BQ2A!sQ%1O2S5CO2S5D!uj5Q5;Q5?Q5A!ta'AO2Q5@Q5C!ue8Q!u`1Q5=Q3mQ5B!sd'BO2S5E!tF$!tN,!yS+!t^+!uk$IO4Q5D!uk&1QQ1Qp+03o!&?F1S5F!&?I1S5G!&@+3!&AS%!t2&oO!t<$!so01S5HO2S5I!s@0M!s@%JO2S5K!s@0N!s@%LO2S5M!vV:GQ5K!vEK5FQ5I!sSJ!u:$!uB-!v^/o!&BD0OO1Q5H!wE'!uX$NOB!uW0Q5J!sF'!u^$O!sF/NO1Q5L!sF'!ud$PO<p+03EO4Q5M!we240!&De1S5Q!we4R!weA40!we2L!w1%SO2S5T!ts&U!t[&V!wA:RQ5U!wALQQ5T!wAM40!tv-!wA-40!uU%W!u00Q5S!v\'!u7$X!wD6!w98!w-'GO4Q5V!w-,2BQ3jQ3lO2S5Yp,5fk!vh,S5Zg00SYS5[!vu+2AQ5YO1S5\!vs%!sV-1S5]O2S5^!sK$[!sh%_!vp:ZQ5^!vpLYQ5\!um'\!zN$!tE,Q5]!sA'!tL$`OBQ5[!tQ'!vp+!t_&O<p,4HfkEO4S5aQ5_Q5!#w#%!s{,LO1!v#4b!sK3M!sK6c!sK3O!sK6dQ!#}C%0!&MM+!{B&e!sA6!{K&f!sA6!#4_%g!sA&!{Z$!sz0!&Ne;!&Nt6S5h!so+!t20!s]Ci!ul%!}k&!zk/!}a4j!s84k!}s2S5l!sr%!#3z/!s]4m!s]4nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5v!$%d+A!xa0O1S5w!yZ&x!sI6!#7b%y!sI&z!sI6!#8G%{!sI&|Q2=Q!xC%!x-%!wq%!w-%!vU&!#4Y&5S!#48%}!s-&~!#4@$60!sJ&5H!s?%6!#66%62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;g00[nS6<Q5bQ5vQ5xQ6:!}P8!v20Q5w!|j'w!},65`O<Q6<Q5cQ5uQ5zQ69!szBMO1Q5y!sz'y!sz?dQ5tQ5|Q68!szBOO1Q5{!sz'{!sz?eQ5sQ5eQ67g00\WS6!wf$5eQ4}p-0Q5eO2Q1`!s1%Q5eO3eO3!s_$fQ5rQ5fQ66Q6!x<$5f!sZ'f!sZ,fQ5f!sZ,gQ5qQ5gQ65!sZ$gQ5g!sZ'g!sZ,gQ5g!sZ,hQ5pQ5hQ64Q4{Q5hO1!s=$iQ5oQ5iQ63!s=$i!s=&lQ5nQ60Q62!#6c9kQ5~!#6cKjQ5}!#:UJ!#:125X!#9|A!#:9B!u7:mQ61!tbT!#@3%5N!tMMO6!s$3p,4HresO4S6>Q!|N$][S6?!#J^Yo!#J^%6@O1!#7m$Q2AQ6@O1O2Q6?p+044!s@-!s6&!sB$!#Ho344O!~Z$A!sq0A!sU-1Ap!$Z#$S6B!sK0B!t>'!#6</1S6C!sK&!#3a$D!sI%!#:V,1S6E!sI']O2S6FQ6?!#>G$6G!s?'\O2S6H!t,0!#6V$6I!sI'SO2S6J!t,0!sI&K!sI'wO2S6L!sl0!#6V$6M!sI'HO2S6N!sI0!#7D$6O!sI'JO2S6P!t70!sl&Q!sI'{O2S6R!u>$[!vD/!#@H%6SQ6?!#LL$6T!sZ'BO2S6U!s}0!tH&V!sI'yO2S6W!sb$nO1S6X!s?'7O2S6Yg00b0S6Z!&2h'6[!sG&1V!#Mx%0!s?$!t_'zO2S6\!$[`$!&hd%6]g00_OS6^Q2cQ2dO2S6_!&BF$Q2cO2S6`!sd'dO2!s?'eO2!sf'a!s/'b!sN'!s\$cg00a0S6dg00aLS6e!t,%f1O3pB0000i2=2HapB012=S6fQ6cQ6d!si'eO2S6g!tw+!sI$hQ!tr%3!us$iQ!tg+37!tg+38!tg,j!s/'k!t&&!tR%37!tR,!tL'l!tL038O2S6m!tL1n!tL&1g!&5U$6oO2S6p!tT,6o!v=,bQ2c!s7$S6q!t_,r!s/'s!t_06o!t_5t!t_06qO2S6u!t_1vQ6Z!&7?&9O1S6!{S$x!xd']!xd+6w!xo,yQ1]!s7$S6!yr$z!xz1{p,5HBf63!#DP,!&H:$6|Q2!%`C&!wc$}O2S6~Q2=Q6|Q6}Q4yf0!s1%f7Q4}g00cAS70g00cg!y+'O2Q6`eS71O1S72Q6rf:Q!s3%3Q6jf=!s3&4Q6a!&Im$p+03\O1Q2rQ11Q2Ig00jcS75O1Q1DQ75O1g00kOS76Q11f1O2S77g00kmS78Q11!sE$o9S79g00loS7:!s;'mZS7;g00n9S7<Q7<g00nYS7=g00o]S7>Q11g011RS7?Q11Q17O2S7@g01E;S7Ag01D4S7BQ11Q!s+&@g010HS7C!sU$YO2O3S7DQ!s6%2uO2S7EO3O4g0125S7FO7g0137Q!ta&Q7=O2S7Gg013Yf0f2Q4}Q26Q24O!&`d%g014Kf0f2O2Q24O3dg0157!t+$0f1O3O4S7Hi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!z4$A!u0$`Q11f0!#Dw$f0!u@$S7I!#^^$3!z9$Af0Q1VO1S7Ji2B7__arith!sw$Bi2C!w}$B212Ci2D7__sat70!s7$Di2E!s7%68!s7$Ei2F!s7&!&]b$Fi2G2H!{k%Gi2H1H!s1$H!#a^$n200100001012!s/$00i2I1a!sb$Ii2J!ss&4!s7$Ji2K!s7&5!s7$K!t2'L!s=&7!s7$L!tZ'M!s=&9!s7$M!u&'N!u;&1!s7$Ni2O6cstr1!t4%Oi2P!s6%!&`T$Pi2Q!s6%2!s6$Qi2R!s6%!sf%Ri2S!s6%!v3%Si2T5cstr!tD%Ti2U!s5$!v@%Ui2V!s5$!ty%Vi2W!s5$!vM%Wi2X!s5$!uV%Xi2Y!s5$!th%Yi2Z!s5$!tg%Zi2[!s5$!tf%[i2\!s5$!te%\i2]!s5$!td%]i2^4cstr!s4$^i2_5Hres!sC%_i2`5HfkE!s5%`i2a3Hb!s3%!wR%ai2b3LV!s9%bi2c4Hbd!s4%cO4Q4wg00NcS7KQ11Q4v!s+$!#zq&iQ1Zf0O4i2d1z!xm$df1Q1Vf0O6!sL,hQ1ZQ1VO4p+01]!#~E&j!sg%!#B/RkO2O6S7Lp,2sp!#~M/p!%wg-fEp+01@Q!u,%1Z!s+$J!{t%!#g}$d!#d5:nO2O2S7M!#g^/7LO2S7NO2S7O!#d>'7MO1S7PQ1KQ!#f{$7NO1S7QO2S7RO2S7S!#F\87MQ7P!#K~%7PO2Q7OQ7R!#d7KnQ57Q5>Q7NQ7Q!sm'Q!#ct%4O4Q7S!uR;o!uR%T!#fa'40O2S7U!uI,TO1S7V!t9$B!#\~/7WO2S7X!uH:TQ7V!tY'VO2Q7UQ7W!#fYP5E!#^S25W!uI$KO4Q7X!#aX21!#DU02S7Y!#V+27Z!#V+1Q!#aX11O!#cS%7[!#Dh$7\!#G0$7]!u^:ZQ7\!uMK7YQ7[!#aFM1!td-!#aF-1O!#ea6!#eV7!#a8C7]!vf32!#I'02S7^!vf4_!vfB2O!#bu%7`!vf&a!vf&b!vf:_Q7a!vfL^Q7`!vfN2!td-!vf/2!vf1!#Qx'!vfSIO4Q7bQ!#a|$6>Q6;Q!#P-Z41!#P-%7c!#KP-7c!#P-,6!#P-16!#P-;6!~<%d!sq0d!#P-3=O2S7e!sK0e!sK%CQ6DQ6EQ6FQ6GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ!#MX,6SQ6TQ6UQ6VQ6WQ6XQ6YQ6[Q6]Q6_Q6bQ6fQ6hQ6iQ6kQ6lQ6nQ6pQ6sQ6tQ6vQ6xQ!#FK,!#E~-1J!#91%2!#F-&Q72Q6rQ73Q6jQ!#ES1^!#ES,Q!#EN-Q77Q!#E:%Q79!#CM+;Q7<!s%$=Q7>Q11Q7Dg010kS7fQ7@O4Q7FO7Q7GQ7HpB212>!s+$?!s+$@!#Bf,JQ7If0O2!#BQ$Q7J!sH$B!s+$C!s+$D!s+$!#BJ$F!#Ai$!#Ad70!#Ad+!sR$I!s+$!sv%!#AI%!s+$L!sv-M!t0-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+-b!s+$cQ1UQ1=Q1eO2S7gg02RnS7hO6!#<{/!#>\'j!#='$4!#>}%0Q7gQ7hO6O?!$Y90!#>n%!#>8%!$X`-g04X!sq$k!sN+lfsfkO5Q2<!#3/%!s/~!s/A!&{I$!s/>=Q1S!v%%4<Q1]g04Z3S7i!&},8p+04>O4S7jO1fAg04[FS7kQ7jO1Q3xg04\RS7l!s\:!$d8'!&8g'!&{<$g04]]S7m!s]:!&91$4^jS7n!sI:g04`7S7o!sE:f@f?g04aDS7p!sh=bSS7q!sh;8g04c`S7r!sG;>f7f6g04dnS7s!t3=f<S7t!sj;5f=g04O\S7u!sh=gMS7!%Vk3!$fz&!sL$5g040RS7wQ1AQ4gf3O3S7xQ!s6'g036QS7y!s4$of3O!sF$zf2OJ!%WM%!x~-K!y%%h[O2S7{g04ilS7|f<g04k9S7}!tQ,g04lES7!yI;O3f:f;f4f9f1f0O8!t9$g04mRS80!uE?f@f?fA!'8[&f8f7f6f5f4O!&\2$4naS81Q1T!sj;!#;E5!uR$!t',<O<!sq%omS82!sq8!%gjO!vX$7{!t/%:f9O!&^|$51<S83g052NS84!t}R>O7S85!&zv$3_Q3bQ3bQ2!&{&%Q3!$5B%f0O3S86!#\J$3e!s;/7Q!%|H$i2e2ivpB012eS88Q85!$x|%!$8]$]!}['!'D:5!x7&1!sW$g045iS89!sL:!sy$PQ4s!#>5$f3O2S8:O2S8;!t<+f8g053YS8<!yJ<!sR,7g01^CS8=!sRF6g054eS8>!sR=!sO%=g0562S8?!sO<O2!s$;i2f2p!#O1$fO2i2g2p!#Xj$gO2i2h4pad!s6%hO2i2i4pad!#WS$iO2i2j2ao!s4$jO2i2k3r!'9n%kO2i2l4pa!s6&lO2i2m3eof!s5$mO2i2n3how!s5$nO2i2o2t!sq%oO2i2p2ti!s4$pO2i2q2n!sB%qO2i2r2n!sB%rO2i2s4skip!s6$sO2i2t5star!tE%tO2i2u4out!sG%uO2i2v3in!s5%vO2i2w3nx!sT%wO2!#:v~!#:v7!#;0`=Q1]Q!#;'>?O4S8@O1fAQ7kQ8@O1Q3xQ!#:y8?!#:y<Q!#:t8?!#:t$Q!#:o8?O4Q!#:j8?!#:j$Q!#:e8!s^$q!s^;8Q!#:[8?!#:[&Q!#:V8!s|$t!s`;5f=Q!#:L8!s^$!#:G>?O5Q7xQ!#9p7=Q7{Q7|f<Q!#9Y-Q7!wr;!#9T7Q!#9O??!#9O?Q!#9JV=!s~,!#9J$Q!#9Ei=!#9E%?!#9E'Q83Q!#9;S?O7S8A!#9;-88Q8A!#8ON?!#8O'Q!#8J8?!wA&!#85-Q!#808?!#801Q!#8'8!sM26Q!#7~8?!#7~-Q!#7y8?!#7y@pB!#7s$!s-$g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&w!$eJp45!$eJ$n!#Kj'k!$eJ$m!$eJ%L!%-]$!#7g~!#7gm?!#7gBAO4S8B!#7g'B!#7g>A!#7gSA!#7g?A!#7g;A!#7g?A!#7g;A!#7g=A!#7gAA!#7g;A!#7g?A!#7gBA!#7g=?!#7gNA!#7gWA!#7gt?!s~,!#7gp?!#7g%A!#7g`AO7S8C!#7g2C!#7gNA!#7gBA!#7gLA!#7gHA!#7gHA!#7gEA!#7g~!#7gl!#69~!#697!#6BW@!#6BBBO4S8DO1fBQ7kQ8D!#6B>B!#6BSB!#6B?B!#6B;B!#6B?B!#6B;B!#6B=B!#6BAB!#6B;B!#6B?B!#6BBB!#6B=@!#6BNB!#6BWBf@f?fB!#6Bn@!s~,!#6Bp@!#6B%B!#6B`BO7S8E!#6B2E!#6BNB!#6BBB!#6BLB!#6BHB!#6BHB!#6BEB!#6B~!#6Bj!#F{q9O1p+042!#G$'oO:p!#{9$Yp+03P!#F{~!#F{>!#7VNB!#7VBDO4S8FO1fDQ7kQ8F!#7V>D!#7VSD!#7V?D!#7V;D!#7V?D!#7V;D!#7V=D!#7VAD!#7V;D!#7V?D!#7VBD!#7V=B!#7VND!#7VWDf@f?fD!#7VnB!s~,!#7VpB!#7V%D!#7V`DO7S8G!#7V2G!#7VND!#7VBD!#7VLD!#7VHD!#7VHD!#7VED!#7V~!#7Vd!#61~!#61cC!#61BEO4S8HO1fEQ7kQ8H!#61>E!#61SE!#61?E!#61;EO4fA!#61;E!#61;E!#61=E!#61AE!#61;E!#61?E!#61BE!#61=C!#61NE!#61WEfAf?fE!#61nC!s~,!#61pC!#61%E!#61`EO7S8I!#612I!#61NE!#61BE!#61LE!#61HE!#61HE!#61EE!#61~!#61b!#FYq=!#FY$6p!#F^%43!#FY$5!#FY%T!#FY~!#FY5!#7ENE!#7EBGO4S8JO1fGQ7kQ8J!#7E>G!#7ESG!#7E?G!#7E;GO4fC!#7E;G!#7E;G!#7E=G!#7EAG!#7E;G!#7E?G!#7EBG!#7E=E!#7ENG!#7EWGfCf?fG!#7EnE!s~,!#7EpE!#7E%G!#7E`GO7S8K!#7E2K!#7ENG!#7EBG!#7ELG!#7EHG!#7EHG!#7EEG!#7E~!#7E\!#5x~!#5xZF!#5xBHO4S8LO1fHQ7kQ8L!#5x>H!#5xSH!#5x?H!#5x;HO4fDf@!#5x9H!#5x;H!#5x=H!#5xAH!#5x;H!#5x?H!#5xBH!#5x=F!#5xNH!#5xWHfDf@fH!#5xnF!s~,!#5xpF!#5x%H!#5x`HO7S8M!#5x2M!#5xNH!#5xBH!#5xLH!#5xHH!#5xHH!#5xEH!#5x~!#5xZ!#F7qA!#F7$:p!#F<&7!#F7$9!#F7%X!#F7~!#F7+!#74NH!#74BJO4S8NO1fJQ7kQ8N!#74>J!#74SJ!#74?J!#74;JO4fFfB!#749J!#74;J!#74=J!#74AJ!#74;J!#74?J!#74BJ!#74=H!#74NJ!#74WJfFfBfJ!#74nH!s~,!#74pH!#74%J!#74`JO7S8O!#742O!#74NJ!#74BJ!#74LJ!#74HJ!#74HJ!#74EJ!#74~!#74T!#5g~!#5gQI!#5gBKO4S8PO1fKQ7kQ8P!#5g>K!#5gSK!#5g?K!#5g;KO4fGfC!#5g9K!#5g;K!#5g=KO4f?!#5g=K!#5g;K!#5g?K!#5gBK!#5g=I!#5gNK!#5gWKfGfCfKf?!#5glI!s~,!#5gpI!#5g%K!#5g`KO7S8Q!#5g2Q!#5gNK!#5gBK!#5gLK!#5gHK!#5gHK!#5gEK!#5g~!#5gR!#EmqE!#Em$>p!#Er&;!#Em$=!#Em%\!#Em~!#6{OK!#6{BMO4S8RO1fMQ7kQ8R!#6{>M!#6{SM!#6{?M!#6{;MO4fIfE!#6{9M!#6{;M!#6{=MO4fA!#6{=M!#6{;M!#6{?M!#6{BM!#6{=K!#6{NM!#6{WMfIfEfMfA!#6{lK!s~,!#6{pK!#6{%M!#6{`MO7S8S!#6{2S!#6{NM!#6{BM!#6{LM!#6{HM!#6{HM!#6{EM!#6{~!#6{L!#5V~!#5VHL!#5VBNO4S8TO1fNQ7kQ8T!#5V>N!#5VSN!#5V?N!#5V;NO4fJfF!#5V9N!#5V;N!#5V=NO4fB!#5V=N!#5V;NO4f5f>!#5V9N!#5VBN!#5V=L!#5VNN!#5VWNfJfFfNfBf>!#5VjL!s~,!#5VpL!#5V%N!#5V`NO7S8U!#5V2U!#5VNN!#5VBN!#5VLN!#5VHN!#5VHN!#5V,>!#5V9N!#5V~!#5VJ!#EKqI!#EK$Bp!#EP&?!#EK$A!#EK%`!#EKv!#6jNN!#6jBPO4S8VO1fPQ7kQ8V!#6j>P!#6jSP!#6j?P!#6j;PO4fLfH!#6j9P!#6j;P!#6j=PO4fD!#6j=P!#6j;PO4f5f@!#6j9P!#6jBP!#6j=N!#6jNP!#6jWPfLfHfP!#s<$!#6jhN!s~,!#6jpN!#6j%P!#6j`PO7S8W!#6j2W!#6jNP!#6jBP!#6jLP!#6jHP!#6jHP!#6j,@!#6j9P!#6j~!#6jD!#5E~!#5E?O!#5EBQO4S8XO1fQQ7kQ8X!#5E>Q!#5ESQ!#5E?Q!#5E;QO4fMfI!#5E9Q!#5E;Q!#5E=QO4fE!#5E=Q!#5E;QO4f5fA!#5E9Q!#5EBQ!#5E=O!#5E%=!#5EFQ!#5EWQfMfIfQfEfAf=!#5EhO!s~,=!#5EoO!#5E%Q!#5E`QO7S8Y!#5E2Y!#5ENQ!#5EBQ!#5ELQ!#5EHQ!#5EHQ!#5E,A!#5E9Q!#5E~!#5EB!#E%qM!#E%$Fp!#E-&C!#E%$E!#E%%d!#E%m!#6YNQ!#6YBSO4S8ZO1fSQ7kQ8Z!#6Y>S!#6YSS!#6Y?S!#6Y;SO4fOfK!#6Y9S!#6Y;S!#6Y=SO4fG!#6Y=S!#6Y;SO4f5fC!#6Y9S!#6YBS!#6Y=Q!#6Y%?!#6YFS!#6YWSfOfKfSf!$H2$!#6YgQ!s~,?!#6YoQ!#6Y%S!#6Y`SO7S8[!#6Y2[!#6YNS!#6YBS!#6YLS!#6YHS!#6YHS!#6Y,C!#6Y9S!#6Y~!#6Y<!#54~!#546R!#54BTO4S8\O1fTQ7kQ8\!#54>T!#54ST!#54?T!#54;TO4fPfL!#549T!#54;T!#54=TO4fH!#54=T!#54;TO4f5fD!#549T!#54BT!#54=R!#54%@!#54FT!#54%<!#54OTfPfLfTf!$GF%!#54fR!s~,@!#54oR!#54%T!#54`TO7S8]!#542]!#54NT!#54BT!#54LT!#54HT!#54HT!#54,D!#549T!#54~!#54:!#D_qQ!#D_$Jp!#Dd&G!#D_$I!#D_%h!#D_d!#6HNT!#6HBVO4S8^O1fVQ7kQ8^!#6H>V!#6HSV!#6H?V!#6H;VO4fRfN!#6H9V!#6H;V!#6H=VO4fJ!#6H=V!#6H;VO4f5fF!#6H9V!#6HBV!#6H=T!#6H%B!#6HFV!#6H%>!#6HOVfRfNfVf!$FZ$>!#6HfT!s~,B!#6HoT!#6H%V!#6H`VO7S8_!#6H2_!#6HNV!#6HBV!#6HLV!#6HHV!#6HHV!#6H,F!#6H9V!#6H~!#6H4!#4{~!#4{,U!#4{BWO4S8`O1fWQ7kQ8`!#4{>W!#4{SW!#4{?W!#4{;WO4fSfO!#4{9W!#4{;W!#4{=WO4fK!#4{=W!#4{;WO4f5fG!#4{9W!#4{BW!#4{=U!#4{%C!#4{F!vl$f;f?!#4{OWfSfOfWf!$En$?!#4{fU!s~,C!#4{oU!#4{%Wf;!#4{^WO7S8a!#4{2a!#4{NW!#4{BW!#4{LW!#4{HW!#4{HW!#4{,G!#4{9W!#4{~!#4{2!#D=qU!#D=$Np!#DB&K!#D=$M!#D=%l!#D=[!#67NW!#67BYO4S8bO1fYQ7kQ8b!#67>Y!#67SY!#67?Y!#67;YO4fUfQ!#679Y!#67;Y!#67=YO4fM!#67=Y!#67;YO4f5fI!#679Y!#67BY!#67=W!#67%E!#67F!vl$f=fA!#67OYfUfQfYf!$E&$A!#67fW!s~,E!#67oW!#67%Yf=!#67^YO7S8c!#672c!#67NY!#67BY!#67LY!#67HY!#67HY!#67,I!#679Y!#67~!#67+!#4j~04X!#4jBZO4S8dO1fZQ7kQ8d!#4j>Z!#4jSZ!#4j?Z!#4j;ZO4fVfR!#4j9Z!#4j;Z!#4j=ZO4fN!#4j=Z!#4j;ZO4f5fJ!#4j9Z!#4jBZ!#4j=X!#4j%F!#4jF!vl$f>fBf4f:!#4jKZfVfRfZf!$D>$B!#4jfX!s~,F!#4joX!#4j%Zf>f:!#4j\ZO7S8e!#4j2e!#4jNZ!#4jBZ!#4jLZ!#4jHZ!#4jHZ!#4j,J!#4j9Z!#4j~!#4j&!#CsqY!#Cs$Rp!#Cx&O!#Cs$Q!#Cs$40!#CsR!#5~NZ!#5~B\O4S8fO1f\Q7kQ8f!#5~>\!#5~S\!#5~?\!#5~;\O4fXfT!#5~9\!#5~;\!#5~=\O4fP!#5~=\!#5~;\O4f5fL!#5~9\!#5~B\!#5~=Z!#5~%H!#5~F!vl$f@fDf4f<!#5~K\fXfTf\f!$CR$D!#5~fZ!s~,H!#5~oZ!#5~%\f@f<!#5~\\O7S8g!#5~2g!#5~N\!#5~B\!#5~L\!#5~H\!#5~H\!#5~,L!#5~9\!#5~~!#CbM!#4YN[!#4YB]O4S8hO1f]Q7kQ8h!#4Y>]!#4YS]!#4Y?]!#4Y;]O4fYfU!#4Y9]!#4Y;]O4f9!#4Y9]O4fQ!#4Y=]!#4Y;]O4f5fM!#4Y9]!#4YB]!#4Y=[!#4Y%I!#4YF!vl$fAfEf4f=!#4YK]fYfUf]f!$Bf$Ef9!#4Yd[!s~,I!#4Yo[!#4Y%]fAf=!#4Y\]O7S8i!#4Y2i!#4YN]!#4YB]!#4Y49!#4Y9]!#4YH]!#4YH]!#4Y,M!#4Y9]!#4Y~!#CQq]!#CQ$Vp!#CV&S!#CQ$U!#CQ%4!#CQI!#5mN]!#5mB_O4S8jO1f_Q7kQ8j!#5m>_!#5mS_!#5m?_!#5m;_O4f[fW!#5m9_!#5m;_O4f;!#5m9_O4fS!#5m=_!#5m;_O4f5fO!#5m9_!#5mB_!#5m=]!#5m%K!#5mF!vl$fCfGf4f?!#5mK_f[fWf_f!$Az$Gf;!#5md]!s~,K!#5mo]!#5m%_fCf?!#5m\_O7S8k!#5m2k!#5mN_!#5mB_!#5m4;!#5m9_!#5mH_!#5mH_!#5m,O!#5m9_!#5mx!#4Hn^!#4HB`O4S8lO1f`Q7kQ8l!#4H>`!#4HS`!#4H?`!#4H;`O4f\fX!#4H9`!#4H;`O4f<!#4H9`O4fTf8!#4H;`!#4H;`O4f5fP!#4H9`!#4HB`!#4H=^!#4H%L!#4HF!vl$fDfHf4f@!#4HK`f\fXf`f!$A6$Hf<f8!#4Hb^!s~,L!#4Ho^!#4H%`fDf@!#4H\`O7S8m!#4H2m!#4HN`!#4HB`!#4H4<!#4H9`!#3y08!#4H9`!#4HH`!#4H,P!#4H9`!#4Hv!#C/q!-@_$!#WN$Vp+04!-@_$4!-@_%48!#C/@!#5\N`!#5\BbO4S8nO1fbQ7kQ8n!#5\>b!#5\Sb!#5\?b!#5\;bO4f^fZ!#5\9b!#5\;bO4f>!#5\9bO4fVf:!#5\;b!#5\;bO4f5fR!#5\9b!#5\Bb!#5\=`!#5\%N!#5\F!vl$fFfJf4fB!#5\Kbf^fZfbf!$@J$Jf>f:!#5\b`!s~,N!#5\o`!#5\%bfFfB!#5\\bO7S8o!#5\2o!#5\Nb!#5\Bb!#5\4>!#5\9b!#550:!#5\9b!#5\Hb!#5\,R!#5\9b!#5\p!#47ea!#47BcO4S8pO1fcQ7kQ8p!#47>c!#47Sc!#47?c!#47;cO4f_f[!#479c!#47;cO4f?!#479cO4fWf;f7!#479c!#47;cO4f5fS!#479c!#47Bc!#47=a!#47%O!#47F!vl$fGfKf4fC!#47Kcf_f[fcf!$?^$Kf?f;f7!#47`a!s~,O!#47oa!#47%cfGfC!#47\cO7S8q!#472q!#47Nc!#47Bc!#474?!#479c!#3h0;!#479!sM27!#479c!#47,S!#479c!#47n!#Beqe!#Be$^p!#Bj&[!#Be$]!#Be%<!#Be7!#5KNc!#5KBeO4S8rO1feQ7kQ8r!#5K>e!#5KSe!#5K?e!#5K;eO4faf]!#5K9e!#5K;eO4fA!#5K9eO4fYf=f9!#5K9e!#5K;eO4f5fU!#5K9e!#5KBe!#5K=c!#5K%Q!#5KF!vl$fIfMf4fE!#5KKefaf]fef!$>r$!%^n$9!#5K`c!s~,Q!#5Koc!#5K%efIfE!#5K\eO7S8s!#5K2s!#5KNe!#5KBe!#5K4A!#5K9e!#4|0=!#5K9!sM29!#5K9e!#5K,U!#5K9e!#5Kh!#3~\d!#3~BfO4S8tO1ffQ7kQ8t!#3~>f!#3~Sf!#3~?f!#3~;fO4fbf^!#3~9f!#3~;fO4fB!#3~9fO4fZf>f:!#3~9f!#3~;fO4f6fV!#3~9f!#3~Bf!#3~=d!#3~%R!#3~F!vl$fJfNf4fF!#3~Kffbf^fff!$>-$!%]>$:f6!#3~^d!s~,R!#3~od!#3~%ffJfF!#3~\fO7S8u!#3~2u!#3~Nf!#3~Bf!#3~4B!#3~9f!#3W0>!#3~9!sM2:!#3~9f!#3~,V!#3~9f!#3~f!#BCqi!#BC$bp!#BH&_!#BC$a!#BC%@!#BC-!#5:Nf!#5:BhO4S8vO1fhQ7kQ8v!#5:>h!#5:Sh!#5:?h!#5:;hO4fdf`!#5:9h!#5:;hO4fD!#5:9hO4f\f@f<!#5:9h!#5:;hO4f8fX!#5:9h!#5:Bh!#5:=f!#5:%T!#5:F!vl$fLfPf4fH!#5:Khfdf`fhf!$=B$!%[f&8!#5:^f!s~,T!#5:of!#5:%hfLfH!#5:\hO7S8w!#5:2w!#5:Nh!#5:Bh!#5:4D!#5:9h!#4k0@!#5:9!sM2<!#5:9h!#5:,X!#5:9h!#5:`!#3mSg!#3mBiO4S8xO1fiQ7kQ8x!#3m>i!#3mSi!#3m?i!#3m;iO4fefa!#3m9i!#3m;iO4fE!#3m9iO4f]fAf=!#3m9i!#3m;iO4f9fY!#3m9i!#3mBi!#3m=g!#3m%U!#3mF!vl$fMfQf5fI!#3mKifefafif!$<V$!%Z6&9f5!#3m\g!s~,U!#3mog!#3m%ifMfI!#3m\iO7S8y!#3m2y!#3mNi!#3mBi!#3m4E!#3m9i!#3F0A!#3m9!sM2=!#3m9i!#3m,Y!#3m9i!#3m^!#Ayqm!#Ay$fp!#A~&c!#Ay$e!#Ay%D!#Ay$!#5%Ki!#5%BkO4S8zO1fkQ7kQ8z!#5%>k!#5%Sk!#5%?k!#5%;kO4fgfc!#5%9k!#5%;kO4fG!#5%9kO4f_!&{X$s!s|<t!s`;;f[!#5%9k!#5%Bk!#5%=i!#5%%W!#5%F!vl$fOfSf7fK!#5%Kkfgfcfkf!$;j$!%X^+7!#5%\i!s~,W!#5%oi!#5%%kfOfK!#5%\kO7S8{!#5%2{!#5%Nk!#5%Bk!#5%4G!#5%9k!#4Z0C!#5%9!sM2?!#5%9k!#5%,[!#5%9k!#5%X!#3\Jj!#3\BlO4S8|O1flQ7kQ8|!#3\>l!#3\Sl!#3\?l!#3\;lO4fhfd!#3\9l!#3\;lO4fH!#3\9lO4f`!&y<$s!s|<t!s`;<f\!#3\9l!#3\BlO5!+:K'f4O3!s3+Q!+:S'4O3O3!#3{5j!#3{%X!#3{F!w3$fPfTf8fL!#3{Klfhfdflf!$;E$!%WM,!#3{\j!s~,X!#3{oj!#3{%lfPfL!#3{\lO7S8}!#3{2}!#3{Nl!#3{Bl!x8&!+9&$\O!->M+fH!#4'9l!#3\0D!#4'9!sM2@!#4'9l!#4',\!#4'9l!#4'V!#A~p51!#A~$!yJ$fp+04g!#A~$i!#A~%H!#A~=!|8-l!#5?BnO4S8~O1fnQ7kQ8~!#5?>n!#5?Sn!#5??n!#5?;nO4fjff!#5?9n!#5?;nO4fJ!#5?9nO4fb!&wG$s!s|<t!s`;>f^!#5?9n!#5?Bn!#5?-6!#5?76!#5?9l!#5?%Z!#5?F!w3$fRfVf:fN!#5?Knfjfffnf!$;$$!%VD+:!#5?\l!s~,Z!#5?ol!#5?%nfRfN!#5?\nO7S90!#5?190!#5?Nn!#5?Bn!#5?/BQ1Af!-@Y+`Q!%&7$<!x5<!sM,F!#5F9!sM2B!#5F9n!#5F,^!#5F9n!#5FP!#3yAm!#3yBoO4S91O1foQ7kQ91!#3y>o!#3ySo!#3y?o!#3y;oO4fkfg!#3y9o!#3y;oO4fK!#3y9oO4fc!&uY$s!s|<t!s`;?f_!#3y9o!#3yBo!#3y-7!#3y77O3O3f3!#3y3m!#3y%[!#3yF!w3$fSfWf;fO!#3yKofkfgfof!$:j$!%UB+;!#3y\m!s~,[!#3yom!#3y%ofSfO!#3y\oO7S92!#3y22!#3yNo!#3yBo!#3y/_!#3r-K!#3r9o!#3K0G!#3r9!sM2C!#3r9o!#3r,_!#3r9o!#3rN!#B2q!+AR$4np!#B7&!+AR$4!+AR%4L!#B24!|#-o!#5-A51O4S93O1fqQ7kQ93!#5-=51!#5-R51!#5->51!#5-:51O4fmfi!#5-8!s^%q!s^;M!#5-8!sB$e!&sd$s!s|<t!s`;Afa!#5-8!s^%!#5-=51!#5--9!#5-79O3O3f5!#5-3o!#5-%]!#5-E!w3%fUfYf=fQ!#5-J5!0]R$qf!$:M$!%T9+=!#5-\o!s~,]!#5-oo!#5-$51fUfQ!#5-[51O7S94!#5-24!#5-M!w2$!#5->51!#B%4!-}L+`Q!%$_$<!x5<!sM,I!#558!sM3E!#558!sM&!sJ%a!#558!}\&!#55C!#3h750!#3hB2O4S95O1frQ7kQ95!#3h>2!#3hS2!#3h?2!#3h;2O4fnfj!#3h92!#3h;2O4fN!#3h92O4ff!&qv$s!s|<t!s`;Bfb!#3h92!#3hB2!#3h-:!#3h7:O3O3f6!#3h250!#3h%^!#3hF!0p+$VfZf>fRf2!#3hI2fnfjfrf!$:7$!%S7+>!#3h[50!s~,^!#3hn!v,$!t&%VfR!#3h\2O7S96!#3h26!#3hN2!#3hB2!#3h4:!#3h0N!#3h92!#3A0J!#3h9!sM2F!#3h92!#3h,b!#3h92!#3hF!#Aoq!+<F$52!#At'!+<F$5!+<F%4P!#Ao'!{u-2!#4|B4O4S97O1ftQ7kQ97!#4|>4!#4|S4!#4|?4!#4|;4O4fpfl!#4|94!#4|;4O4fP!#4|94O4fh!&p0$s!s|<t!s`;Dfd!#4|94!#4|B4!#4|-<!#4|7<O3O3f8!#4|32!#4|%`!#4|F!w3$fXf\f@fTf4!#4|I!w/$ftf!$9y$!%R5+@!#4|\2!s~,`!#4|o2!#4|%4fXfT!#4|\4O7S98!#4|28!#4|N4!#4|B4!#4|4<!#4|0P!#4|94!#4U0L!#4|9!sM2H!#4|94!#4|,d!#4|94!#4|@!zP03!#3WB5O4S99O1fuQ7kQ99!#3W>5!#3WS5!#3W?5!#3W;5O4fqfm!#3W95!#3W;5O4fQ!#3W95O4fi!&nB$s!s|<t!s`;Efe!#3W95!#3WB5!#3W-=!#3W7=O3O3f9!#3W33!#3W%a!#3WF!w3$fYf]fAfUf5f1!#3WG5fqfmfuf!$9c$!%Q3+A!#3W\3!s~,a!#3Wo3!#3W%5fYfU!#3W\5O7S9:!#3W2:!#3WN5!#3WB5!#3W4=!#3W0Q!#3W95!#300M!#3W9!sM2I!#3W95!#3W,e!#3W95!#3W>!#AMq!+7:$56p!#9o&!+7:$5!+7:%4!+7:%!{g'5!#4nB7O4S9;O1fwQ7kQ9;!#4n>7!#4nS7!#4n?7!#4n;7O4fsfo!#4n97!#4n;7O4fS!#4n97O4fk!&lW$s!s|<t!s`;Gfg!#4n97!#4nB7!#4n-?!#4n7?O3O3f;!#4n36!#4n%d!#4nF8O4O3f\f`fDfXf8f4!#4nG8ftfpfxf!$+S$!%Bj+D!#4n\6!s~,d!#4no6!#4n%8f\fX!#4n\8O7S9<!#4n2<!#4nN8!#4nB8!#4n4@O2S9=!#4q-T!#4q98!#4J0P!#4q98!#Aq3>!sM=!sJ%h!#4q98!#4q@!zQ-7!zQ&e!zQG9!zQ$]fafEfYf9f5!zQH9fufqfyfm!#<C%U!#<C&!zQ]7!s~,e!zQp7!zQ&9f]fY!zQ]9O7S9>!zQ3>!zQO9!zQC9!zQ5AO2S9?!zQ/U!zQ:9!z&1Q!zQ:9!#<k3>!sM=!sJ%i!zQ:9!zQ=!#<Bq!+,E$5:p!#4j&!+,E$5!+,E%4X!#<B09!{h&g!{hG;!{h$_fcfGf[f;f7!{hH<fxftf|fp!#7=%X!#7=&!{h]:!s~,h!{hp:!{h&<f`f\!{h]<O7S9@!{h3@!{hO<!{hC<!{h5!/Vf+!zK$X!{e:<!{>1T!{e:<!#7_3>!sM=!sJ%l!{e:<!{e?!yUB=fyfuf}fq!#6A%!%/B&I!yU];!s~,i!yUp;!yU&=faf]!yU]=O7S9!,Do29!,DoN5=!yUC=!yU5EO2S9B!yX/Y!yX:=!y11U!yX:=!#6f3>!sM=!sJ%m!yX:=!yX;!#6=q!'um$5>p!#3l&!'um$5!'um%4!'um$!zo@?f{fwp+01@fsf!$/y%!%E]&!zr]!t`$@f|fxfl!zrp>!zr&@fdf`!zr]@O7S9!,;z29!,;zN5@!zrC@!zr5!/^^+!yU$\!zo:@!zH1X!zo:@!#5p3>!sM=!sJ%p!zo:@!zo=!xoY?p+05Af}fyfm!xop!,Ak%5Afefa!xo]AO7S9D!xo3D!xoO!,AkB5A!xo5I!xo1]!xo:!,AS1Y!xo:A!#5/3>!sM=!sJ%q!xo:!,Az9!#4^q!'e$$5Bp!#3%&!'e$$5!'e$%4!'e$$!z-WAp+05C!#4v${fo!z1p!,%&%5Dfhfd!z1]DO7S9!,9Z29!,9ZN5!,%&B5D!z15L!z11`!z1:!,$j1\!z1:D!#4I3>!sM=!sJ%t!z1:!,%99!x#n!+vx%5Efife!x#]EO7S9F!x#3F!x#O!+vxB5E!x#5M!x#1a!x#:!+v`1]!x#:E!#3Y3>!sM=!sJ%u!x#:!+w/7!#30q!'S/$5Fp!#35&!'S/$5!'S/%4!'S/$!y>j!+lq%5Gfkfg!y>]HO7S9!,4C29!,4CN5!+]wB5H!y>5P!y>1d!y>:!+]_1`!y>:H!~f4>!sM=!sJ%x!y>:!+^-7!v{[IO7S9H!v{3H!v{OI!v{CI!v{5Q!v{1e!v{:I!vT1a!v{:I!}b4>!sM=!sJ%y!v{:I!v{5!}9r!'?a$5Jp!}>'!'?a$5!'?a%4!'?a$!x:WKO7!x72!siTLO7!xiOL!xiCL!xi5T!xi1h!xi:L!xB1d!xi:L!}54>!sM=!sJ%|!xi:L!xi7!vk_M!vkQ!+<XB5M!vk5U!vk1i!vk:!+<@1e!vk:M!|}4>!sM=!sJ%}!vk:!+<g3!|Tr!''x$5Np!|Y'!''x$5!''x%4!''x$!x&]O!x&Q!'{@B5P!x&5X!x&1l!x&:!'{$1h!x&:P!|>4>!sM=!sJ$p+01!'m395!'{R3!v%M!'o|B5Q!v%5Y!v%1m!v%:!'od1i!v%:Q!{T4>!sM=!v%+B!v%:!'p61!{-r!&o3$5Rp!{3'!&o3$5!&o3%5!&o3%!w@H!'dcB5T!w@5\!w@1p!w@:!'V=1l!w@:T!zj4>!sM=!w@+E!w@:!'Vg1!uN=U!uN5]!uN1q!uN:U!u#1m!uN:U!z74>!sM=!uN+!'Im9!sM%!yfz!&YH$5Vp!yk'!&YH$5!&YH%5!&YH$!ve9W!ve5`!ve1t!ve:X!v>1p!ve:X!y\4>!sM=!ve+!'0F9!sM%!y3/!u//a!u/1u!u/:!'1}1q!u/:Y!y=4>!sM=!u/+!&|c95!'2O,!xlr!&C,$5Z!xq+!&C,$5!&C,%5!&C,%!vF-c!vF1x!vF:!&pY1t!vF:\!xv4>!sM=!vF+!&cP95!&q',p!1HE%!/Be%?Q13O1!-^X'5]!sJ'!'e]$g00MmS9I!t1%!uI:]O4S9Jg057?S9!,>O/!s<$8JS9L!s</!$6x8!sl$M!26e$9NQ!2]S&!$8-9!sT$O!sT&PO1S9Q!z},!t~+9MQ1W!2Ep$3Q9IQ9N!s?-g!s?&!w~0!#}NF!&h1%!%&?%!v;,=!tw<R!2TA+1Q9R!tJ/!tH$!ub'!$<9;]O!2U-&O!-yx%Q1Kg04JOS9S!sZ:^O4S9TO!s|$9TO1S9UO2g01:NS9VQ2c!vx:!s]$!08^%1!0ce%9IQ9P!u5'O!$<G9!u`$X!uJ'!-Nd'9XO2Q21Q9X!2:],6Q1iO1O1S9YO2S9Z!wJ+JQ20!$>a9]!2Nh&!w8+!$;{8!tV$[g04PhS9\!xg%!u1&[g059US9]!s<4:gS9^!wi,[g05<:S9_O3S9`!yp-PQ1`g05=L!tB,O2S9ag05>YS9b!ySD!v}$cO3g05?c!sk1d!w90QQ2<!s\%!st$1`Q9aQ!t/F_O4O3S9eg05A0!sA,f!|8$fO3i2x1!-L~$xO2!t>+g05B=S9g!vo:Q!#N}$1!&$`$!wn&f0O2S9hQ21f0!2@K,<!xG%iO1O2S9jO2i2y1c!t@$yS9kg05COS9!xQ&g04ICS9m!x_<!|s2!$Bz8!xa$n!~J-!x5&n!|A%!x%%`!~C,!}a9!wa$o!}S,S9p!sV'<!sV<qQ9LO3S9r!vk+!tw&r!vi<0O!#tx7!s$,!#4r0qQ!#6S&9rQ!#6CA!ta$s!#5m%t!#3_+9W!s:&uO1S9v!t57s!#6%1t!s?-!#6%E9c!#5j69o!s:%9p!#5@19U!#4|2Q!#4w;_O4S9w!#4w%wO1O2Q!#4o>_!yM%!#4l0u!v#,!#4l8!vX$x!#4l4x!#4l%xQ!#4TH^!#4TI!t>$yQ!#4O1yQ!#4J1yQ!#4E-yQ!#4@$z!x/-!uP$9aQ9eQ!#3H1v!#3HY!&_Q$9f!08[%!#3,-Q!#3$8^!#3$-9kQ!~<'Q!~79^!~7L!vD${!~75{!~7/zQ!~7B_O4!{&,!sP'<!sP;9LO3!~'H^!~'F!#Emq!1o\$5_p+05[p+05!1o\$5!1o\%5!1o\$!#C6A`O4S9|Q!#C11|Q!#C+F`!uj&!#B~B!sN'O1O!#3r4!t%9aO4S9}!#440!tj&}!#Av/}!#CB]a!#CBN!t`$~!tJ0~!#CBTa!#CB6!#5D<bO4S:0!#5D$:0O1S:!#5GB!sX$2!#5J3!we?aO4S:!u~%S:4!sQ&:3!#5r9!sT$5!#5r3:5!#5r$:5!#5rIa!#5rI!t>$6!#5r1:6!#5r1:6!#5r-:6!#5r$:7!z/,!uP%!#5KH!vc$8O3!#6C11|Q:!x,$!#6HWcO4O3S:9!#6KOa!#6KPa!#6KK!vu$:!#6K3::!#6K,:7Q!#6KA!vG$;!#A\,:<!sV'<!sV:!#6QLa!#6QG!#3QC!tr$=!#3Q6:=!~,/:=!#3QG!y-$!#3:3:;!s:%:<!~h2:!~LNcO4S:>!~L&>!#@jCc!#@j5!tC&2!~+&?!s7,!~+9!v;$@!~+5@!~+&@!~+Jb!~+J!t>$A!~+3A!~+3A!~+0A!~+&B!xb,!uP%9aQ:9!}[6?!}[\d!#@}Sb!}XQb!}XL!vI$C!}X5C!}X/B!}XCc!#@}Kc!}ROb!}RD!#@{q!1xB$5cp!#A$&!1xB$5!1xB%5A!#@{0!~i9dO4S:D!~i8D!~i0D!#?<]e!#?<NeO4S:E!tJ0E!#?<Te!#?<PfO4S:F!#3n%FO1S:G!#3qA!sX$H!#?<O!uP$I!#46%J!uS'I!#469!sT$K!#464K!#46%K!#46Ie!#46I!t>$L!#462L!#462L!#46/L!#46%M!#46,!uP$!#3bH!vc$N!#?<7J!#4_[g!#?<$O!#4bOe!#4bPe!#4bK!vu$P!#4b4P!#4b-M!#4bB!vG$Q!#?<-R!sV'<!sV:!#4hLe!#4hE!#>78N!#>77Q!#>7%R!}c2:G!}GMgO4S:S!}G&S!#>7Cg!#>7<H!}#&T!s7,!}#9!w&$U!}#5U!}#&U!}#Jf!}#J!t>$V!}#3V!}#3V!}#0V!}#&W!}#-T!|&&:O!|V6T!|V\hO4S:X!#>:Qf!|VQf!|VL!vL$Y!|V5Y!|V/W!|VCg!#>:Kg!|POf!|PB!#>8q!2$T$5gp!#>=&!2$T$5!2$T%5E!$'R,!}g1X!#<vLiO4S:Z!#<v/Z!#<vTi!#<vPjO4S:[!~U&[O1S:\!~XB!sX$]!#<vO!uP$^!~u&_!uS'^!~u:!sT$`!~u5`!~u&`!~uJi!~uJ!t>$a!~u3a!~u3a!~u0a!~u&b!~u-!uP$!~IIj!#IZ$!#3C3_!#3C[k!#<s$c!#3COi!#3CPi!#3CK!vr$d!#3C4d!#3C-b!#3CB!z%$e!#<s-fQ!#3I>j!#3INi!#3IC!#:s-e!#<Q%f!#<Q2\!|zMkO4S:g!|z&g!#<QCk!#<Q<]!|Z&h!s7,!|Z9!v`$i!|Z5i!|Z&i!|ZJj!|ZJ!t>$j!|Z3j!|Z3j!|Z0j!|Z&k!|Z-h!{`&:c!|46h!|4\l!#SbSj!|1Qj!|1L!vI$l!|15l!|1/k!|1Ck!#<NKk!|'Oj!|'@!#<Lp6!20j$5kp!#<Q&!20j$5!20j%5I!#m[1=!xH:S:m!#<+/m!#<+Tm!#<+PnO4S:n!~0&nO1S:o!~3B!sX$p!#<+OmO4S:q!~P&r!uS'q!~P:!sT$s!~P5s!~P&s!~PJm!~PJ!t>$t!~P3t!~P3t!~P0t!~P&u!~P-r!}|Mn!#<+9r!~v\o!#<+$v!~yPm!~yQm!~yL!vr$w!~y5w!~y/u!~yCn!~yLn!~yOm!~yB!#;c-o!|YMoO4S:x!|Y&x!#;cCo!#;c<p!|9&y!s7,!|99!}B$z!|95z!|9&z!|9Jn!|9J!t>${!|93{!|93{!|90{!|9&|!|9-y!{?&:v!{k6y!{k[60!#;cSn!{hQn!{hL!vI$}!{h5}!{h/|!{hCo!{hLo!{hOn!{h>!#;aq!29}$5op!#;f&!29}$5!29}%5!29}%!#:vB!xI$!#:vL61O4S:~!}C&~!}CC!sU$;0!}F:;0!}F%;1!s7,!}F8!sm%2!}F4;!vu$1Q;2!}FI61!}FI!t>%3!}F2;3!}F2;3!}F/;3!}F%;4!}F,!uP%!|rI2!#:Y8;1!}l\3O4O3S;5!}oO61!}oP!vp%!}oG!vr%6!}o4;6!}o-;4!}oB62!}oK!sP$!}oK!ul%!}o<!#BgB62O4S;7!{4&8!uP'7!{4:!sT$9!{459!{4&9!{4J2!{4J!t>$:!{43:!{43:!{40:!{4&;!{4-8!z:&;5!zf68!zf\4!#9TR62!zcQ2!zcL!vI$<!zc5<!zc/;!zcC3!zcL3!zcO2!zc<!#9Rq!2Az$63!#9W&6!2Az$6!2Az%5Q!#zm1n!xD:S;!$-B/;=!{w:!%yB%!{t0!sP95O4S;>!|6&>!|6J5!|6J!t'$?!|63?!|63?!|60?!|6&@!|6,!v4?5!x2&S;A!|/M6!#8i9A!}%\7!#8i$B!}+P5!}+Q5!}+L!w?$!$+{4;!$+{-;@!}+C6!}+L6!}+O5!}+>!znD6O4S;D!zn&D!znJ6!znJ!t'$E!zn3E!zn3E!zn0E!zn&F!znI6!zn+G!yt&;B!zH6G!zH\8!#8KS6!zEQ6!zEL!vn$H!zE5H!zE/F!zEC7!zEL7!zEO6!zE:!#8Iq!2Il$67p!#8N%6!2Il$6!2Il%5!2Il%!{\A8O4S;I!{\&I!{\J9!{\J9O4S;J!{\3J!{\3J!{\0J!{\&K!{\I9!{\+L!{0M:!#7L9L!|&\;!#7L$M!|,P9!|,Q9!|,L!w?$N!|,5N!|,/K!|,C:!|,L:!|,O9!|,<!z4A:!z4J:O4S;O!z43O!z43O!z40O!z4&P!z4I:!z4+Q!y:&;M!yf6Q!yf\<!#6jS:!ycQ:!ycL!vn$R!yc5R!yc/P!ycC;!ycL;!ycO:!yc8!#6hq!2Q:$6;p!#6m&!2Q:$6!2Q:%5!2Q:$!zz?<!zzJ=O4S;S!zz3S!zz3S!zz0S!zz&T!zzI=!zz+U!zNM>!#609U!{H\?!#60$V!{KP=!{KQ=!{KL!w?$W!{K5W!{K/T!{KC>!{KL>!{KO=!{K:!yeD>O4S;X!ye3X!ye3X!ye0X!ye&Y!yeI>!ye+Z!xk&;V!y?6Z!y?\@!#5aS>!y<Q>!y<L!vn$[!y<5[!y</Y!y<C?!y<L?!y<O>!y<6!#5_q!2XK$6?p!#5d&!2XK$6!2XK%5]!#Vl1u!x>:S;\!zS3\!zS3\!zS0\!zS$!zPIA!zP+]!y|MB!#579]!zv\C!#57$^!zyPA!zyQA!zyLAO4S;_!zy5_!zy-!w|?AO4!wI$!{CCB!{CLB!{COA!{C8!xvAB!xv+`!w|&;^!xP6`!xP\D!#4HSB!xMQB!xMLBO4S;a!xM5a!xMJB!xMJC!xMLC!xMOB!xM4!#4hq!2_E$6Cp!#4m&!2_E$6!2_E%5!2_E-!yd9D!tq&!y5ME!#3Y8!t3?E!u~'!zQ[G!zQTE!zQQE!zQLEO4S;b!zQ5b!zQJE!zQJF!zQLF!zQOE!zQ6!x-DF!x-cH!x-TF!x-QF!x-LFO4S;c!x-5c!x-JF!x-JG!x-LG!x-OF!x-2!#3Wq!2el$6Gp!#3\&!2el$6!2el%5e!$'[0!yE9H!yEcJ!yETI!yEQI!yELIO4S;!$OT4;d!yEJI!yEJJ!yELJ!yEOI!yE4!v`;J!v`QJ!v`LJO4S;e!v`5e!v`JJ!v`JK!v`LK!v`OJ!v`0!|}r!2jG$6Kp!}&'!2jG$6!2jG%5!2jG$!ww9L!wwQM!wwLMO4S;f!ww5f!wwJM!wwJN!wwLN!wwOM!ww2!vAMN!vALNO4S;g!vA5g!vAJN!vAJO!vALO!vAON!vA-!{8r!2mz$6Op!{='!2mz$6!2mz%5m!%tQ&!wXHP!wXLQO4S;h!wX5h!wXJQ!wXJR!wXLR!wXOQ!wX-fj!%hy8!sx$!#~0$!#ek$!$AI;SO4S;iO1S;jO!#uZ$jQ6q!{u'!sf+9SQ!sL%k!1EG$;k!$AA?!s|$lO2S;m!sq0g05D\S;nQ2kO1Q7k!s{&o!s{&oQ2k!sV&g05E9S;p!3VU8!t/%!+kL%;p!#hB9S!$Cu$!u=-;l!u[&l!u[46w!#xo9!t9$!1g1%;r!x@$!4uo=!5F;5O1S;s!t;';p!%/88!t{,;!%sj9!uE5g05FKS;t!u+<u!ud&uQ!4+x+;!%n;9!tO1>!sHC!&uh7!sH1t!sHBg05GYS;v!x%I!%iy7!u]%w!u]&w!u]-!|P$g05HgS;x!s`:Q26!sK$4NaS;y!sf$0O2!|=$!}m%n!1D7&2000!$tm%;p!~u:!u%5!%3iD!u6%zO3S;{!u;&{!%d~,;O1S;|O2S;}!}H3g05J4S;~!t0-!sn$<0!zh%<0Q!}20!s^-KAS<1!s^4!sQ$1Q<2Q!t;&!#I0';qQ3x!$MI$JQ!s`0!uJ9!%z\$!~}?TO4S<3O2!#5F&!wy&!t?+!$f{%!$Nb'nQ11!#8N'g05LNS<4!tI;2!$Ne%6!sq$y!#3G9T!3bv$2S<5!x\'Q2c!x_1Q!tr$!#Wb+g05MYS<6!ye;!t|7!#:L9!tw4<5!xc'!z64!tU3!#;Y%!%f1$21!%f1&<7Q9!+vV&yS<8Q!4V[+!'&P>!zv$3S<9!{E%2!u7'<9O2Q;|O2!{X$r!{X<O2!s$Q!#?'q!2~>$6Tp+06Pp+06!2~>$6!2~>%62!$1z&!#;NAUO4O1S<:!{l&:!#;K9!sc9VO4S<;O1S<<!}4&<!{f@!sV$=O2S<>!t31!#;`,!sv%?!sv&?!#;`+Q!#;[;!s}$@!#;[AV!#4U3<=!uk&=!#;[L!t9$A!tk&AQ!#:~EV!#:~C!th5!#:y8!tJ$B!u&&B!#:yFV!#:yCV!#:yCV!#:yC!sH/!#:t8V!#:tI!uX$C!uX&C!#:t2Q!#:o8V!#:o&Q;y!s\$!#:j]V!#:jV!u+$DO3S<E!u1&EQ!#:W4Q!#:R/!sV%F!y_&FQ!{w0!z`,1!sY4G!t1&G!#:M3<@!#:MPWO4S<HO3S<I!}k@!sN$JO2S<K!#:V9<=!#:V>Q!#:Q8W!#:QK!tO$L!#:T%M!#:T=J!#8}0!#:O8V!#:OP!tu4<M!#:O=J!#:O6!#:1LV!#:1$N!#:12N!#:1CV!#:1X!#83F!wE$OO1S<P!zm&PQ<KO!#7f;!sQ$Q!sQ&Q!#7f0<L!#7LAW!#7L4J!{X&J!#7LL!u%$R!tQ&R!#7LFW!#7LCW!#7LI!tJ$S!u&&S!#7LFW!#7LCW!#7LCW!#7LCW!#7LCW!#7LI!uX$T!uX&T!#7LIW!#7L/T!#7L_W!#7L@!#5'$!%I}%<U!#72D!sV$!2:^%<V!{C1!zF,!$LZ%<I!#6x4L!#6xPX!#JGCXO4S<WO!#JG:<J!#6oUX!#6oKX!#JB'X!#6l=W!#6lFW!#6lP!tr4<X!#6l=W!#6l`W!#6l$Y!#6l2Y!#6lCW!#6lT!#Iuq!3AT$6Xp!#Iz&!3AT$6!3AT%66!#Iu0!#8';YO4O1S<Z!{c&Z!zT@Y!wd%!#8G9!t/9Z!t/%!2_i%<[!#IFFZO4S<\!#8xAZ!~c5n!ss<]!}r&]!#9:L!s^$^!u,&^!#9:FZ!#9:CZ!#9:I!tJ$_!u&&_!#9:FZ!#9:CZ!#9:CZ!#9:CZ!#9:CZ!#9:I!uX$!%NQ%<`!#9:IZ!#9:/`!#9:_Z!#9:@7!{3;S<aO3S<b!u1&b!#9TD!sV$c!y_&c!|o&<]!|X0!#9\+1!sa4!2Ls%<d!#9n4\!#9nP[O4S<eO3S<f!~F@!sN$gO2S<h!#9w:]!#9wU[!#9wK!tO$i!#9z%j!#9z=g!#9zFZ!#9zP!tu4<j!#9z=g!#9z`Z!#9z$k!#9z2k!#9zCZ!#9zV!#7]K[!#7]$l!zu&l!#I=1i!#7CA[!|l4<g!{,&g!#7%L!xu$m!tQ&m!#7%F[!#7%C[!#7%I!tJ$n!u&&n!#7%F[!#7%C[!#7%C[!#7%C[!#7%C[!#7%I!uX$!2VA%<o!#7%I[!#7%/o!#7%_[!#7%@!#4X$p!to&p!#6gD!sV$q!yE&qQ<hO!#6_6f!sw&f!#6M4i!#6MP\!#I=C\O4S<rO!#I=;g!#6DU\!#6DK\!#I='s!#6A=r!#6AF[!#6AP!tr4<s!#6A=r!#6A`[!#6A$t!#6A2t!#6AC[!#6AR!#I;q!3]>$6\p!#I@&!3]>$6!3]>%6:!#I;,!#7XC]!#7X$u!{f&u!#H7F^O4S<v!#7rA^!}]5n!ss<!#z1%<w!#84L!s^$x!u,&x!#84F^!#84C^!#84I!tJ$y!u&&y!#84F^!#84C^!#84C^!#84C^!#84C^!#84I!uX$!%QI%<z!#84I^!#84/z!#84_^!#84@!#6Y8!u+${O3S<|!u1&|!#8ND!sV$}!y_&}!#H7&w!}q'!#8V11!sa4~!t9&~!#8h4v!#8hP_O4S=0O3S=1!#8n?!sN$2O2S=3!#8q:w!#8qU_!#8qK!tO$!#8t%=!#~O==2!#8tF^!#8tP!tu4=!#~J=!tP3!#8tR^O4O3S=6!#8t1=6!#8tC^!#8tT!{u$=4!#6WA_!|$4=!sd$1Q=2!#6=L!x1$7!{\%=7!#6=F_!#6=C_!#6=I!tJ$8!u&&8!#6=F_!#6=C_!#6=C_!#6=C_!#6=C_!#6=I!uX$!%N2%=9!#6=I_!#6=-=9!#6=__!#6=@!#3l$!$'D%=:!#5{C!sV%;!yE&;Q=3O!#5s5=1!sw&1!#5a3!#34$!#5aL`!#GKC`O4S=<O!#GK:=2!#5XU`!#5XK`!#GK&==!#5U=<!#5UF_!#5UP!tr4==!#5U=<!#5U`!&u]$=>!#5U2>!#5UC_!#5UP!#GIq!3wD$6`p!#GN&!3wD$6!3wD%6!3wD$!#F_;aO!#7'Bb!|n5n!sN:S=?!{}&?!#7EL!s^$!3V<%=@!#7EFb!#7ECb!#7EI!tJ$A!u&&A!#7EFb!#7ECb!#7ECb!#7ECb!#7ECb!#7EI!uX$!$5%%=B!#7EIb!#7E/B!#7E_b!#7E@!#5j8!u+$CO3S=!%O\%=D!#7_D!sV$E!y_&E!#6P%=?!}+'!#F\=!sa%F!t9&F!#7y3!|I9!5UM&!#88KcO4S=GO3S=H!#8>?!sN$IO2S=J!#8A:?!#8AUc!#8AK!tO$K!#8D%L!#8D=I!#8DFb!#8DP!tu4=L!#8D=I!#8D`b!#8D$M!#8D2M!#8DCb!#8DR!#6a=c!|24=!$&&%=I!#6GL!w|$N!{f&N!#6GFc!#6GCc!#6GI!tJ$O!u&&O!#6GFc!#6GCc!#6GCc!#6GCc!#6GCc!#6GI!uX$P!uX&P!#6GIc!#6G/P!#6G_c!#6G@!#3_$Q!to&Q!#6,D!sV$!$7i%=RQ=JO!#5}5=H!sw&H!#Ff4K!#5TPd!#FfCdO4S=SO!#Ff;I!#5KUd!#5KKd!#Ff'T!#5H=S!#5HFc!#5HP!tr4=T!#5H=S!#5H`!&yY$=U!#5H2U!#5HCc!#5HN!#Fdq!4:%$6dp!#Fi&!4:%$6!4:%%6B!#Fd&!#6_8e!|J5!z@8fO4S=V!{Y&V!#6yL!s^$W!|Z&W!#6yFf!#6yCf!#6yI!tJ$!'Fr%=X!#6yFf!#6yCf!#6yCf!#6yCf!#6yCf!#6yI!uX$Y!uX&Y!#6yIf!#6y/Y!#6y_f!#6y@!#5F8!u+$ZO3S=[!u1&[!#7;D!sV$\!y_&\!#FB&V!|b'!#FB>!sa$!$7,%=]!#FBIf!#FBRgO4S=^O3S=_!#7r?!sN$`O2S=a!#7u:V!#7uUg!#7uK!tO$b!#7x%c!#7x=`!#7xFf!#7xP!tu4=c!#7x=`!#7x`f!#7x$d!#7x2d!#7xCf!#7xP!#>V-!$9P%=`!#5{L!wX$e!{B&e!#5{Fg!#5{Cg!#5{I!tJ$!$$g%=f!#5{Fg!#5{Cg!#5{Cg!#5{Cg!#5{Cg!#5{I!uX$!$2a%=g!#5{Ig!#5{/g!#5{_g!#5{@!#3;$h!to&h!#5aD!sV$i!yE&iQ=aO!#5Y5=!$CJ%=_!#Ev4b!#50Ph!#EvChO4S=jO!#Ev;`!#5#Uh!#5#Kh!#Ev'k!#4|=j!#4|Fg!#4|P!tr4=k!#4|=j!#4|`!'$;$=l!#4|2l!#4|Cg!#4|L!#Etqo!#Et$hp!#Ey&e!#Et$g!#Et%F!$P:0!yt9iO4S=m!{5&m!#6ULjO4S=n!|6&n!#6UFj!#6UCj!#6UI!tJ$!$;$%=o!#6UFj!#6UCj!#6UCj!#6UCj!#6UCj!#6UI!uX$!$;i%=p!#6UIj!#6U/p!#6U_jO!#ERU!u+$qO3S=r!u1&r!#6oD!sV$s!y_&s!#5`?!t-$t!|Z'!#El>!s{$!%2L%=u!#ElIj!#ElRkO4S=vO3S=w!u-@!sN$xO2S=y!#7k:t!#7kUk!#7kK!tO$z!#7n%{!#7n=x!#7nFj!#7nP!tu4={!#7n=x!#7n`j!#7n$|!#7n2|!#7nCj!#7nN!#5uC!w8$!$4b%=}!#5uFk!#5uCk!#5uI!tJ$!$5K%=~!#5uFk!#5uCk!#5uCk!#5uCk!#5uCk!#5uIkO4S>!|R$1Q>0!#5uIk!#5u->0!#5u_k!#5u@!~s$>!$'3%>1!#5[D!sV$2!yE%>2Q=yO!#595=!$Bc%=w!#EL4z!#4hPl!#ELClO4S>!%:1<=x!#4_Ul!#4_Kl!#EL&>4!#4\<>3!#4\Fk!#4\P!tr4>4!#4\<>3!#4\`!'0l$>5!#4\1>5!#4\Ck!#4\J!#EJp73!#EJ$lp!#EO&i!#EJ$k!#EJ%J!#EJ,!#5s;mO4S>6!{T&6!#5sFn!#5sCn!#5sInO4S>!41]%>7!#5sFn!#5sCn!#5sCn!#5sCn!#5sCn!#5sI!uX$!$=S%>8!#5sIn!#5s/8!#5s_nO!#DjU!u+$9O3S>!$;;%>!$;;D!sV%!$;;%>;!#4~?!t-$<!{z'!#Dj=!s{%!%>A%>=!#DjIn!#DjRoO4S>>O3S>?!u-@!sN$@O2S>A!#719><!#71Uo!#71K!tO$B!#74%C!#74=@!#74Fn!#74P!tu4>C!#74=@!#74`n!#74$D!#742D!#74Cn!#74L!#5;=o!#5;Co!#5;I!wz$!%?[%>E!#5;Fo!#5;Co!#5;Co!#5;Co!#5;Co!#5;I!uX$!$5Q%>F!#5;Io!#5;/F!#5;_o!#5;@!~9%!%Bs%>G!#4yD!sV$H!#4y%HQ>AO!#4W5>!$@7%>?!#4E3!}Y%!#4-K70!#D0B70O4S>IO!#D0:>@!#3}T70!#3}J70!#D0'J!#3z=!$7pGo!#3zO!tr5>J!#3z=!$7pa!'8p$>K!#3z2K!#3zCo!#3zH!#D-q7O1!vB$p!#D3&m!#D-$o!#D-%N!$%H'!#59671!#59B72!#59H72O4S>L!{u&L!#59E!t$,!#59:!sH0!#597!sH1t!sHC!#597!uX6!#597!uX%M!uX&M!#59H72!#59/M!#59^!tw6!#CND!u+%NO3S>!$<F%>O!#5SD!sV$!%Jd%>P!#4D?!t-$!+Q{,!#CN<!s{$R!tS&R!#CNH!v^$!#6FO3O4S>SO3S>T!u-@!sN$UO2S>V!#6O:Q!#6OU3!#6OK!tO$W!#6R%!%CF=>U!#6RE!vF$!#6RM!tu4>!%CF=!tP3!#6RQ!zv$3S>!%CF2>!%CFC!{X%O!#6RE!#4o=3!#4oI!wV$Z!z]&Z!#4oF3!#4oC3!#4oC3!#4oC3!#4oC3!#4oI!uX$!$3L%>[!#4oI3!#4o/[!#4o_3!#4o@!}m%\!to&\!#4UD!sV$!4]e%>]Q>VO!#C&6!%R`%>T!#C&4W!#3bP4!#C&C4O4S>^O!#C&;U!#3YU4!#3YK4!#C&'_!#3V=^!#3VF3!#3VP!tr4>_!#3V=^!#3V`!'AA$>`!#3V2`!#3VC3!#3VF!#C$q;!#C$$4p!#C,%71O:!tZ$!#C$%R!#C$&!#4m85!#4mI6O4S>a!{Q&a!#4mF6!#4mC6!#4mC6!#4mC6!#4mC6!#4mI!uX$!%IF%>b!#4mI6!#4m/b!#4m_6!#B^V!u+$cO3S>!%J>%>d!#5/D!sV$!$;&%>e!#3x?!t-$f!zx'!#B^>!s{$!$8%%>g!#B^I6!#B^R7O4S>hO3S>i!u-@!sN$jO2S>k!#6':f!#6'U7!#6'K!tO$l!#6-%m!#6-=!$5bF!vF$!#6-M!tu4>m!#6-=!$5b`!zv$3S>n!#6-2n!#6-C6!#6-H!#4KC!w2$!$2?%>!$2?F!v?$!#4K@7!#4KC7!#4KC7!#4KC7!#4KI!uX$!$2?%>!$2?I77!#4K/!$2?_!tw6!#B:0!}I$q!to&q!#41D!sV$!&>T%>rQ>kO!#B:6!'yW%>i!#B:4l!#3>P8!#B:C8O4S>sO!#B:;j!#35U8!#35K8!#B:'t!#32=s!#32F7!#32P!tr4>t!#32=s!#32`!'Jj$>u!#322u!#32C7!#32D!#B8q?!#B8$8p!#B=&5!#B8$7!#B8%V!$Af0!#4I89O4S>v!{,&v!#4IF:!#4IC:!#4IC:!#4IC:!#4IC:!#4II:O4S>!$-%%>w!#4II:!#4I/!&Dg_!tw6!#AnE!u+$xO3S>!%Im%>y!#4cD!sV$z!#4c%z!#3T?!t-${O!#:`-!#An9!s{$!%F]%>|!#AnI:!#AnR;O4S>}O3S>~!u-@;O4S?0O2S?1!#5_:{!#5_U;!#5_K!tO$2!#5b$?3!#5b<?0!#5bF:!#5bP!tu4?3!#5b<!tP3!#5bR:O4O3S?4!#5b1?4!#5bC:!#5bF!#3i=;!#3iC;!#3iC;!#3iC;!#3iC;!#3iI!y&$!+pe%?5!#3iI;!#3i-?5!#3i_;!#A4A}O3S?!4^i%?6!#3OD!sV$!%H{%?7Q?1O!#A46!$Br%>!%Q?4!|/%!~\M<!#A4C<O4S?8O!#A4:?0!~SV<!~SL<!#A4&?9!~P>8!~PG;!~PQ!tr4?9!~P>8!~Pa!'TR$?:!~P3:!~PD;!~PC!#A2qC!#A2$<p!#A7&9!#A2$;!#A2%Z!#\D'!#3g7=!#3gC>!#3gC>!#3gC>!#3gC>!#3gI>O4S?;!}v&;!#3gI>!#3g/;!#3g_>!#@RV!u+$<O3S?!$9u%?=!#4%C!sV%>!#4%%>!~r@!t-$!%?@F!s{%!+v$%?@!#@RI>!#@RR?O4S?AO3S?B!u-@!sN$CO2S?D!#4}:!%?@U7?!#4}K!tO$E!#5$%F!#5$=C!#5$F>!#5$P!tu4?F!#5$=C!#5$`>!#5$$G!#5$2G!#5$C>!#5$D!#3E=?!#3EC?!#3EC?!#3EC?!#3EI!x^$!%9:%?H!#3EI?!#3E/H!#3E_?!#3E@!|C%!%BK%?I!#3'D!sV$J!#3'%JQ?DO!~a6?!%N/%?B!#@-4E!~8Q@!#@-C@O4S?KO!#@-;C!~/V@!~/L@!#@-'!%JF=!tm$!~+D?!~+Q!tr4?!%JF=!tP3!~+S!'^P$?!%JF2?!%JFC!z?%O!~&>!#@+oG!#@+$@p!#@1&=!#@+$?!#@+%^!#@+'!#3C7A!#3CCB!#3CCB!#3CCB!#3CIBO4S?N!|Y&N!#3CIB!#3C/N!#3C_B!#?bV!u+$OO3S?!%JL%?P!#3]D!sV$!&Zq%?Q!~N@!t-$R!yT'!#?b>!s{$!&Xw%?S!#?bIB!#?bRCO4S?TO3S?U!u-@!sN$VO2S?W!#4Y:R!#4YUC!#4YK!tO$X!#4\%Y!#4\=V!#4\FB!#4\P!tu4?Y!#4\=V!#4\`B!#4\$Z!#4\2Z!#4\CB!#4\B!~y>C!~yDC!~yDC!~yJ!x:$!$5h%?!$5hJC!~y0!$5h`C!#?>A!{w$!$5h%?!$5hD!sV%!$5h%?]Q?WO!#?>6!&_Y%?U!#?>4X!}lQD!#?>CDO4S?!$5h<?!%CEU!tD$!}cID!#?>'!$5h=?!$5hGC!}`Q!tr4?!$5h=?!$5ha!'hW$?!$5h2?!$5hDC!}`?!#?<qK!#?<$Dp!#?A&A!#?<$C!#?<%b!$Qb'!~w8E!~wDF!~wDF!~wJFO4S?!$6L%?a!~wJF!~w0a!~w`F!#>rV!u+$bO3S?c!u1&c!#39D!sV$d!#39%d!~&@!t-$e!y2'!#>r>!s{$!%GO%?f!#>rIF!#>rRGO4S?gO3S?h!u-@!sN$iO2S?j!#45:e!#45UG!#45K!tO$k!#48%l!#48=i!#48FF!#48P!tu4?l!#48=i!#48`F!#48$m!#482m!#48CF!#48@!~U>G!~UDG!~UJ!wn$!&VK%?n!~UJG!~U0n!~U`G!#>NA!{S$!$6G%?o!~;E!sV$p!~;&pQ?jO!#>N6!%Me%?h!#>N4k!}HQH!#>NCHO4S?qO!#>N;i!}?VH!}?LH!#>N'r!}<>q!}<GG!}<Q!tr4?r!}<>q!}<aG!}<%s!}<3s!}<DG!}<=!#>LqO!#>L$Hp!#>Q&E!#>L$G!#>L%f!#>L'!~S8I!~SDJ!~SJJO4S?t!{i&t!~SJJ!~S0t!~S`J!#>&V!u+$uO3S?!$4k%?v!~mE!sV$!67[%?!%Fb?!t-%x!xh'!#>&>!s{$!$1[%?y!#>&IJ!#>&RKO4S?zO3S?{!u-@!sN$|O2S?}!#3i:!%;1U7K!#3iK!tO$~!#3l$@0!#3l=|!#3lFJ!#3lP!tu4@0!#3l=|!#3l`JO4O3S@1!#3l1@1!#3lCJ!#3l>!~1>K!~1JKO4S@!ss$1Q@2!~1JK!~1/@2!~1`K!#=^AzO3S@3!to&3!}oE!sV$4!}o%@4Q?}!}M7?!'YY%?{!#=^4~!||QL!#=^CLO4S@5O!#=^;|!|sVL!|sLL!#=^&@6!|p=!tm$!|pDK!|pQ!tr4@6!|p=!tP3!|pSK!|p%7!|p37!|pDK!|p;!#=\q!9XG$7Lp!#=a&!9XG$7K!#=\%j!#=\&!~/9M!~/JNO4S@!%A:%@!%A:I7N!~/0!%A:_7N!#=:V!u+$9O3S@!%A:%@!%A:D!sV%!%A:%@!%A:?!t-%!%A:F!s{%!$-C%@!%A:I!v^$!#3<OOO4S@>O3S@!%A:?!sN%@O2S@!%A::@!%A:U7O!#3EK!tO$!%A:%@!%A:=@!%A:F!vF$!#3HM!tu4@!%A:=@!%A:`!zv$3S@!%A:2@!%A:C!{X%!#3H8!}eD!v~$!%@>%@E!}eJO!}e0E!}e`O!}eA!zc%!%?U%@F!}KE!sV$G!}K&GQ@!%=d7@!%=d%@!%=d4@!%=dQP!#<nCPO4S@HO!#<n:@!%=dVP!|OLP!#<n'I!|L>H!|LGO!|LQ!tr4@I!|L>H!|LaO!|L%J!|L3J!|LDO!|L9!#<lq!9le$7Pp!#<q&!9le$7O!#<l%n!$^@0!}c9QO4S@!-$L%@K!}cJR!}c/!s~9!sI$!}z^R!#<aVRO4S@LO3S@!%<X%@M!~<E!sV$!&Qi%@N!},@!t-$OO!#<aE!s{$!$'B%@P!#<aIR!#<aRSO4S@QO3S@R!u-@!sN$SO2S@T!#38:O!#38US!#38K!tO$U!#3;%V!#3;=!&LIF!vF$!#3;M!tu4@V!#3;=!&LI`!zv$3S@W!#3;2W!#3;CR!#3;:!}BAS!}BES!}Bb!++&A!z@%!&It%@X!}$E!sV$Y!}$&YQ@T!|^7@!%Cs%@!%Cs4!y`%!|5M!+'9C7TO4S@ZO!#<>;S!|+V!+'4K7!+'4'@[!|%>Z!|%G!+'/P!tr5@[!|%>Z!|%a!+&i$@\!|%3\!|%D!+&i7!#<<q!+&I$7Tp!#<A&!+&I$7!+&I%7!+&I$!}@?U!}@EU!}@b!'zXV7VO4S@]O3S@^!|a&^!}ZE!sV$_!}Z&!&M}?!t-%!-s6,!#;\<!s{$!$&7%@a!#;\IV!#;\RWO4S@bO3S@c!u-@!sN$dO2S@e!~V;!&B+U7!'{9K!tO%f!~Y&g!~Y>d!~YG!'{9P!tu5@g!~Y>d!~Ya!'{9$@h!~Y3h!~YD!'{97!|2@!'s>A!y0%!%-9%@i!{pE!sV$j!{p&jQ@e!{N7@!$0B%@c!#:L4f!z}Q!'s>C7XO4S@kO!#:L;d!ztV!'s>K7!'s>'@!$-J=!tm$!zqD!'s>P!tr5@!$-J=!tP3!zqS!'s>$@!$-J2@!$-JD!'s>5!#:Jq!'rv$7Xp!#:O&!'rv$7!'rv%76!#|+'!|08Y!#9<VZO4S@nO3S@!$,X%@!$,XD!sV%!$,X%@p!{;@!t-$qO!#9<E!s{$!&E&%@r!#9<IZ!#9<R[O4S@sO3S@t!u-@!sN$uO2S@v!}F;q!}FV!'jeK!tO%w!}I&x!}I>u!}IG!'jeP!tu5@x!}I>u!}Ia!'je$@y!}I3y!}ID!'je5!{f=!xd%!'ST%@z!{LE!sV${!{L&{Q@v!{&7@!$,;%@t!#8p4w!zYQ!'bqC7\O4S@|O!#8p;u!zPV!'bqK7!'bq'@}!zM>!$%8G!'bqP!tr5@}!zM>!$%8a!'bq$@~!zM3~!zMD!'bq3!#8nq!'bQ$7\p!#8s&!'bQ$7!'bQ%7:!&[R1!#8LD]!ub$A!y_$1QA0!{{D!sm9^O4SA1O3SA!{g$JQA2!{-@!sV$3O!#8cD!s{%4!tm&4!#8cI^!#8cR_O4SA5O3SA6!u-@!sN$7O2SA8!}9:A3!}9V!'[9K!tO%9!}<%A:!}<=A7!}<G!'[9P!tu5A:!}<=!tP3!}<S!'[9$A;!}<2A;!}<D!'[93!{4=!xb%!+We%A<QA8!zP7A!%8r%A6!z>4!wR%!z#M!'SWC7`O4SA=O!#81:A7!yvV!'SWK7!'SW'A>!ys>=!ysG!'SWP!tr5A>!ys>=!ysa!'SW$A?!ys3?!ysD!'SW1!#8/q!'S7$7`p!#84&!'S7$7!'S7%7>!%Qs1!#7@Da!u`%!'Qz%A@!z:@!/0M$!#7:B!t79!'F+$A!'Qg%AA!#7QI!'KoR7!'8r$A!%3R@cO4SAC!|S<!s[9!-~R'!|jP!'L$K!tc%D!|m&E!|m>!%3fG!'L$P!tu5AE!|m>!%3fa!xz&F!|m3F!|mD!'L$1!#703!%-{%A!%-{4!vx%!y^M!'CyC7dO4SAG!y[<A!%-{V!'CyK7!'Cy'AH!yA>G!yAG!'CyP!tr5AH!yA>G!yAa!~,&I!yA3I!yAD!'Cy/!#7-q!'CY$7dp!#73&!'CY$7!'CY%7B!#7-&!#5xNe!ua%!+]h%AJ!#5xIe!#5xRf!{@DfO4SA!%7=<AK!{@V!';DK7g!{@+!%7==!u/9gO4SAM!{ZG!';[P!u45A!%7W=!tP3!{ZS!';[$A!+fg2A!+fgC7!';[/!wz1M!wzV!'2?K7!'2?'AO!wzShO4SAP!wzG!'2YP!u45AO!wz>P!wza!'2Y$AQ!wz3Q!wzD!'2Y,!#4Tq!'29$7hp!#4Y&!'29$7!'29%7!'29$!#A+Ai!#A+Wj!yPL!'&N%2!yMS!-os%!yJC!'$5P7!'&+K7k!u-'!yi<!u-9!-vx3!z$S!'$k$AR!z$3R!z$D!'$k,!vO=!&v$P7!&wtK7l!vOZl!vOc!&v^$AS!vO3S!vOD!&v^'!}Oq8!&v>$7lp!}T'!&v>$7!&v>%7!&v>$!wf9m!wfQn!wfLn!wfZn!wfc!&k8$AT!wf3T!wfD!&k8'!tEW!&_[$A!'b'2A!'b'C7!&_[%!y'r!&_;$80!y0+!&_;$7!&_;%7!&_;$!u\R8!1g{$!uY1!saJ!1[t%!v'A8!&S4%!t/W3!t/H!&N~%!w2p!&GE$84!w7'8!&GE$8!&GE%7!&GE$!uFS5!uFH6O!;&'$2h!0w2?87p+044p+040p+048p+03lp+03hp!8zw/Tp!9<S&Lp+03Hp+03!1>3%!#=q@88O!,gM/!sG%!u^$2!$Dj$!$:&%O1g04H7SAV!sE&!#>278!-A?$3[!sB%f0O2SAW!,TR&p+047!uT&f0O1O3SAXO2i2z1!7OW$z!#K3&!#:9;88O4SAY!tzCQ!tu+!#5h7!tu&!th13!th0O2!t`5AY!vi&!#6;789!#NC%!w9,!,AJ:8:O4SAZO!-p@&!t1&!tY+;Q1K!ta$Q9SQAZO1!#6[+!t\,!tY?!vD$[!t\$SA\!sT+p+03n!&4=88!18<0p+03V!&P#8!sP6R!%s388!18i,p+03N!%ZT8!sM%SA!+oW%!uX-|QA!+x3%!sj+J!$l~8!t9&A]!sf0!s['!1:598!1BS+!|3+!#ueC!s['!x#$g05P=SA^p-0g05QLSA_!sfD9O4SA`!v6/g!x]&7f0O2O3Q6di2{3offi2|5byte!:sJ$90!;jI%{2012|12{!ua+g05RXSAa!t~:!v'0b!t<&2!#oM1`O3!tL$!sO+F!#ve1`O3!,_/3A[g05SgSAb!vg3n!|1;20O3SAcO1Q!vV$Q!vQF!|=$dO3SAeQ9I!uD0h!uD&8!vZ&2=Q9h!8/&%!#KkE8!&26%!#G8+!t$-20!{N-f!-y]%Af!yAM;!yA+SAg!t1&6d!x;AA!8^d$`QA^QAeg05U6SA!tZ$!,cr+!tI0Ad!zM'!#ZH'!s-'!s$/!#<+q!;9:$89p+085p+08!;9:$8!;9:%7W!#PfE8:!#9sKQ!#9nA<!#7w59!#9a1i!#7z6!#9\8;O4SAj!#9\b=!tc66!#9\Dj!vR&!#8%8<O4SA!%AS$SAl!#9bE=O4SAm!#9b;>!|O&6Q9SQAm!#9bT!vJ$n!t_&o!|Q/41!#9b9<!#983!1<X9!sP6!1<[98<!#9b0!1<[9!sM%SAp!#9b6o!#9b1M!#9b9!t9%Ap!#9b7!1D29!~j'!t8%g!#5TN!x`$q!uS/j!wz&:!#9#'!#8oBQ!#8j8;!#8j1e!t#&5!#8j1q!#8j2I!#8j1q!#8j6nQ!#8eI<!#8e'r!v7O!{@$sO3SAt!#8e2k!u?&;!v@%SAuQ!#8hR>!#8h;k!#8h'!#8[N>O4SAv!#8^'w!#8^J!#3~&A^QAtQ!#8Y@s!#8YI!#5N:!z%$x!#5Nb>!#5N+AX!#597x!u4&!#3X8=!#GoL!vs$y!#53;?!#B8&Q9SQAy!#538Al!xL/42!#4c9=!#493Z!#4c9=!#Gq6=!sP=!sM+R!#4c9!sM$SAz!#4c6l!#4c1N!#4c9!t9%Az!#4c7!1K=9!#6},!#GG7Aq!#G0'!}l'tQAu!#4>\<!#4>1f!#:;'!#4>0s!#4>2!#uK1!sG$!#4>3k!#4>J!-be'A{!#4>8AvO3SA|!#3|2l!t}&<!#EcY?!#3y;l!#3yW?!#EV,}!#3vJ!;q$$!#3v$|!#3v,Aw!#3\>!#E5q!;Uv$8=p!#E:&!;Uv$8!;Uv%7[!#dL<8>O4!#4pb@!#4p,!#DeM!&1x+!#5/8@O4SA!%G7$SB!/G=E8AO4SB1!#55;B!#>F&Q9SQB1!#CBT?O4SB!&P@$SB!#4a/45!#5]9@!#533!1K:9!sP6!1K=98@!#5]0!1K=9!sM%SB4!#5]5B3!#5]1Q!#5]9!t9%B4!#5]64!%-g98?!#CB-}!#@1N@O4SB5!uS/n!wz&>!#CBb?!#6&1i!t#&9!#6&0B5!#6&2M!#6&0!sG$!#6&2B2!#6&J@!#6&&B6!v7O!{@$7O3SB8!#6D2o!u?&?!#CB%B9Q!#6GRB!#6G;o!#6GWBO4SB:!#6J&B;!#6JIB!<GS&A^QB8!#CB@B7!#CBEQ!#4%;@!#4%AA!#B2L!uc$<!#3{;C!#H%&Q9SQB<!#3{8B!|g16!#3S9A!#3%3^!#3S9A!#B\6=!sP=!sM+V!#3S9!sM$SB=!#3S60!#3S1R!#3S9!t9%B=!#3S71!#3S9@!#B2@B5!#B22B8QB9!#3-\@!#3-1!#PK'!#3-17!#3-2N!#3-17!#B26~!#3-J!-o`'B>!#3-8B:O3SB?!~l240!t}&@!#B2YC!~i;40!~iXC!#B2+B@!~fK>Q!~f,?!~f-B;!~L=!#B0q!;oU$8Ap!#B5&!;oU$8!;oU%7_!#B0=B!#3cACO4SBA!#?,%B!#3iEDO4SBC!#3i;E!xb&=Q9SQBC!#3i9B!x<09!#3i9D!#3?3!1XF9!sP6!1XI98D!#3i0!1XI9!sM%SBD!#3i6B!#3i1U!#3i9!t9%BD!#3i74!#3i9C!#3i,B@!#=,N!w_$E!#c7-2!wR&B!#@>bC!#461m!xS+!#460E!#462Q!#461E!#@>6A!#46J!-p:&SBF!v7OEO4SBGO3SBH!#4P23!u?&C!#@>&I!#4SSF!#4S;3!#4SWFO4SBJ!#4V'K!#4VJF!#4V,H!#@>AG!#@>C!u?+!#3=9!z'$!,zx$SBM!um0:!~+:E!}Z4b!~+:E!#?A6=!sP=!sM+Z!~+:!sM$SBN!~+7M!~+2V!~+:!t9%BN!~+85!~+:D!#>oAE!#>o3HQBI!}_]D!}_2!#Kx'!}_2G!}_3R!}_2G!}_7L!}_K!-u;&SBO!#>o9JO3SBP!}E34!t}&D!#>oYG!}B<4!}BXG!#>o,Q!}?KO!}?-P!#>o-K!|};!#>mq!<,q$8Ep!#>r&!<,q$8!<,q%7c!%Ei,!~<9!&AK&!va0<!~6:G!}d4!1hD9!sP6!1hG98G!~61!1hG98!7U},!~30!uR?GO4SBRQ!$Y%%!t[/Y!~X:H!t[1!1f#9!sM%!~|88!~|:G!#>&-Q!#:qNHO4SBS!#>&-6!|I&F!#>&bG!#3I041!t#&A!#3I1S!#3I2U!#3I1S!#3I6R!#3IJ!-zb&SBT!v7OIO4SBUO3SBV!#3c27!u?&G!#>&&W!#3fSJ!#3f;7!#3fWJO4SB!0T5&SBY!#3iJT!#3i,V!#>&AU!#>&A!|AF!z+$Z!|A7Z!|A:I!|A1^!|A:I!|A<9!|A:H!#<?AS!#<?3VQBW!{t]H!{t2!#Gy'!{t2U!{t3V!{t2U!{t7Z!{tK!/#,&SB[!#<?9XO3SB\!{Z38!t}&H!#<?YK!{W<8!{WXK!#<?,]!{TK[!{T-\!#<?-Y!{:9!#<=q!<A]$8Ip!#<B&!<A]$8!<A]%7g!$5E0!|Q9!&?a,!|N/\!|N:K!|N1!1s#9!sM%!|N8<!|N:K!#9i-]!#6XNLO4SB^!#9i-:!ys&J!#9ibK!|s25!t#&E!|s2^!|s3Y!|s2^!|s6!wV9KO4!}2KL!}2+_!vNOMO4SB`O3SBa!}L3!$IZ&K!#:$&b!}OTN!}O<;!}OXNO4SB!1Ju&SBd!}RK_!}R-a!#:$A`!#:$?!u;0!75098L!#8MA^!#8M3aQBb!zX]L!zX2!#BD'!zX2!$Gg3Z!zX2`!zXLL!zXM!/08&SBe!#8d9cO3SBf!z>3<!u<&L!#8dYO!z;<<!z;XO!#8d,!$GRJBe!z8-f!#8d-d!yv7!#8bq!<Qn$8Mp!#8g&!<Qn$8!<Qn%7k!#My+p+04?!{5:N!#74-!$>WOPO4SBh!#74-!$CS&N!#74bO!{Z29!t#&I!{Z2h!{Z3]!{Z2h!{ZLO!{ZMP!{Z+i!vNOQO4SBjO3SBk!{t3!$8w&O!#74&l!{wTR!{w<?!{wXRO4SBm!{z+n!{zKi!{z-k!#74Aj!#74=Q!#6`<h!#6`3kQBl!z+]P!z+2!#?;'!z+2j!z+3^!z+2j!z+LP!z+M!/7}&SBo!#6`9mO3SBp!yj3@!u<&P!#6`YS!yg<@!ygXSO4SB!$=H'!ydJo!yd-p!#6`-n!yJ5!#6^q!<_{$8Qp!#6c&!<_{$8!<_{%7o!#HB&Bn!w^:!$MK-4A!wU&Q!#5rbS!zl2=!t#&M!%GRE8TO4SBr!{-3a!{-2r!{-LS!{-MT!{-+sO1SBt!#67LUO4SBuO3SBv!{K3!$+|&S!{KZV!{K<C!{KXV!#?,'!{HKs!{H-v!#6-Au!#6-;QBsp!<f=%7i!%/N+!0]Z<!vs%!1k+%B!1k+C!sU%x!w&$!9by$!2%?&p!:tm$SBy!%N>$1rQ2AQByO1SBzO2SB{!9b;84sQ1r!9a0%1rO2SB|QByQBz!s:&BzO2O<p+02kO4QB{!9jK98ZO2O2SB}!:UW^8W!9`o%B~O2SC0!u@%2AQB}O1SC!vg$!9mR$B~O1SC2O2SC3O2SC4!uS9B}QC!9c]&C1O2QC0QC3!9mRSB~QC2!sm'2!9mR$p+04aO4QC4!v0;[!v0$C5!9mU'8\O2SC6!uL+C5O1SC7Q!9mU,8\O1O2SC8O2SC!:=}8QC5QC!:W#&C7O2QC6QC8!9mUU8\!tC,!9fz-!tS%!u[&58O4QC9!9j#18]!9mg2C:!9j#2C;!9j#@8]!9mg&C<!9j#$C=!9j#$C>!up:;QC=!u_KC:QC<!9j#L8]!td-!v'/]O!9mgg83O4QC>!vf3^!9mg2C?!vf4@!vfB^!9mg&CA!vf&B!vf&C!vf:@QCB!vfL?QCA!vfN^!td-!vf/^O!9mgg85O4QCC!9mgg8!;/e$2SCD!%La$!9lO$CD!w+$6?p+08b!s@-!s6&O!9m80hO2SCE!sg0E!sK-!~s1c!~s%F!sU0F!sz37jO2SCG!sK0G!sK%!9n4~!:9>&;|O2SCH!:7h+;|O2Q!0g?%!&zu'SCI!s/'J!:7]/;|!:7]3CK!:7]/;}O2SCL!se%!:7]%CM!9oZ<!td$9YO2SCN!td,9Y!td+9Z!td,O!s/'P!td09Y!td5Q!td09ZO2SCR!td1S!9q$$g019mSCTQ!:8t%!#BD+6!-MP2]Q1KQ9VQ6wg01:kSCU!s['O2Q6yO!$:c'g01;HSCV!sE%Q4}Q7!s:$oO2SCW!uP&6wO2!6B-%6zQ21Q6y!sr&g01<USCXg01=1SCY!t4'SCZeQCZQCT!:A4&!t{,1r!#D&$C[!t~,V!t~&1rQCU!:Ag'C\O2Q2z!t|,QCV!sC%Q!tj+1r!tj,\!s:$z!s:$O2QCXQCY!ss,]eQC]!9td6g01FiSC^!:;i'5!wx$cf>f0f!:nS&IQ6cQ!w_$12If?Q71O1QCOf8!sR&C!sR36u!sR&D!sR%6rf;!sR&H!sR4m!sR&I!sR&jf>!sR&M!tR4L!sR&N!tR&IfA!sR&R!s~4g!sR&S!s~&ap+06Lp+08aO1!;zG29S!;zG6!9wT&8bO1Q2rp-0!s%/!#7/+!s%;3rQ75g01>ESC_g01?1SC`!:=X$?ZSCaQ11Q4!z,$bQ!s?$Q!s:&nO2SCcg02VlSCd!<wk$WU!s|$!/el%2SCe!sT'jO2SCfO3SCgO3O3g01AASChO2!tO%QC_!t+%g05VE!s-&nQ11Q2cO2QCfO3!tL1lO2SCi!s:1iO2SCj!s4&2WQ4d!tS%kO3O3O3Q!t=$!9zi%!s7$!:A='1AmSCl!sq$!s+4!:AU$2O2SCmf;!sA/g01BKSCnQ11O1f;!sP&;O2SCoO4f4!s7&9O2SCpO4O4!se1!sE&5O2SCqf;Q!so&!sM%!s2'!s[4!t=,!sk/6O2SCr!s_477!sh7!sn8!u=3:O2SCs!tO@!sO%8O2SCt!sM-!s=%7O2SCu!t`1!sr/!u=83O2SCv!s[3O4Q!:Eh+lKSCw!:#Y7!s=9g01FESCx!:$48!:$K?!:Ee$rO2SCyQ7A!:Ef&0O2SCzO!:$\$O6Q1yQ7<O!:%@B!:G1$uO2SC{!ss$B!|A%X6SC|!v0$y!sK'!=_H-6!>03,C}!s,%~O1SD0O1O2O3!sZ-!sT%GO1SD!/i&$2SD2O3!tw'8!tw+!v^:!u6GFQC~!t$%3Q7AQ!u}+SD4!t,Bg01BiSD5!wN[6wO2Q7f!tW,!>0$$SD6!tQ&g02hHSD7!sp7f=O6SD8O7!uzC!tnWCzQ7fQD!w/'Q!tQ:>O6SD9!tQ~!xy-!v9&:!taB?O6SD;!ta~!ta-!z_%8O1SD<O1SD=!tq%>!tqB@O6SD?!tqDg01DWSD@!u594!tyA!{2%!y_+!v-E!zmAB!sz$:QD>O!|3%|!{+,2cO2SDAQD3!}O+!}Mi16Q35!~T%Q7A!s>&36O2!t4gD2!~K0!u$g:O2SDBQ7fg01EbSD!v<$C{Q!:U?$!t5f!w5%sO2SDD!}V$B!s}J!#8yVD>!v?0!#8c,!u2WCzg01CMSDE!|N0C}O1SDFO1!xC5!|K:AO6SDGO8!s$=!:<;@i2}4__x!#F0$}i2~4__x!0<S$~i304__x4pB0130i314__x5!s4$1i324__x6!s4$2i334__x7!s4$3i344__x8!s4$4i354__x9!s4$5i365__x10!s5$6i37!s5$1!s5$7i384__!:#{$38i394__!:$?$39i3:4__p!tj$3:i3;4__p!tj%;i3<4__p!tj%<!#GGSC[QC^!#j~-f1!#L|'f;O2f6!#Lo,!sG%!$:L+1JQ6w!sL$!3l1&JQ20f!{d$Hf?!s:/<O2fA!s7/9O2fCO2!0/1'f!13c-f=f?O3O!>B_+f?f;!#g?&f>!#mK+f>f:!s2,!sh&Jf;Q2Df:!:]1$!#bK$sf<!su'f!#s=%!un+!/tP$@O2fM!#RY'!s+q12A!s+$}!s+$~pB113!s>$31!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0QC^Q2!$h5<9WO4SDIO1SD!/`%$Q1JQ9SQ!s9%K!#k5>!sa%!3F$%1QDL!sf+!,b#7!sU%MQ;sO2QC\QDMQDKQDL!#qk89WO4Q2zQDJQ1]Q3x!={H$1VfIfrp!=Lk&^p+02np+032p+03Sfqp+06Wp+07np+086p+08:p+08kp,3HA0O!:El$!:G6%i3=3HclpB213=i3>!:`@%4!s7$>i3?!s7&3!s7$?i3@2zh!s2$@i3A!sC&2!s7$!>B0$!t+$3@!s2$!:G+$M!s8-!:GJ$L!s8-!:Gh$K!sy'B2H!#3?$Bi3C2H!}m%!5z,$!:Hf=QC^ei3D2H!u-%Di3E2H!u%%Ei3F2H!tp%Fi3G2H1!s2$G!s`$!s+%!#5Y$!:INQ!uf%3?p!vH&H!v'&5!s7$Hi3I!:c3$!s6%!:JY$!:J%~!:J%Ei3J2L!vQ$3Ji3K3Hhv!s3$KpB0120QBteQBtg0160SD!2qa,B!'\?'!0<G'!#y\8U!$EP%SDO!#un&p!sN;20O3SDPO2f0g03TcQDOQDP!11+$3O4!$si9UO4fG!>NK$!%6y`W!%S;5P!%S;9!t:cX!t:6Q!t:8!$%Qq!&kK$8Xp+08T!v]%!~i$!&kK%86O!<%R$!uKWZ!uK6S!uK2!s{T[O!%lF/1!$%5/4T!t,'1O1O3!vJr!&]#$8\!vO+!&]#$8!&]#%8:!$<U'!uDL]!uD1!$'S04W!uD'4O1O3fLf9!|j@_!|j&p+084!#ht$!#=H&p!6C[$Kp+04X!$#0<!&OV&3p!=O>%84!$#hG`O4SDQ!$#h$DQO!$#hB!&R\$!$,@F!2Ul'1!>Ea$!sd$p+04_Q2?!$+@B!2N<$1O4!#@4&!%4a:!t4$!t,0[!t,0!x&9!t,6!$:D8!$,68!2bn+!$>xNb!$C&&9hQ1J!:y>$!t;Fc!$TI$!$/pHc!$/p+Q2!5z''!$/w,R!tF$f1O2SD!&1p$g034gSD!4$[%8cf0Q2?f2O!1^|+!:N@$9I!u+&!%zk%!{X$2Q8!$$`%87!~/$!#5A$eSDT!3DcS8e!3Dc&<!<n_$1!:|Z%!t<$2O2SDUO!'j,$SDV!#Gs+!uB$W!tk+!vqFeO4SDXO3SDYO2QD!<9y1i3L2uapB013LO2i3M2b!%pJ3113M!$84/!zB+_!3?K&!4@`H8aO4SDZ!|5%?g0364SD[Q1!%~j5DZO3Q3!:eK$0!>Z{+SD\O3!{2$!sU11`Q1?!=oD,!s=%O2SD]O1SD^g05c_SD_!y]:Q3[QD]Q3c!sf1f1!>V=$SD`O3!ul,b!#5E&2!u>$Q!u9$f1Q!tj%SDa!|y'pB113MpB112!2uf'!#88o!5tm$8bp+08^!wW$!#88$!5tm%8!<V5%!33rB!uy$!#4m2bp!5u^$!#4mCd!#4mJd!#4m-cp+04^!#4mEe!#4m`d!#4mADX!#4VVfO4SDb!#4YLf!#4YBUQ!#4P%Q!#4K'f!#4K7!#3rVh!#3r0!#3V$!#3LPhO4O3SDc!#3I5!#3C&!#3=Lb!#3=QdO4SDd!#3=%Q!#38:dO3Q!~}=D^Q!~]9fO4Q!~>1e!~>/!~+A!{Q;e!{Q/d!#>G4!{Q9f!{Q>DY!{'?b!{'Wg!#<[Ng!{$CV!{$5g!{$li!{$eiO4SDe!ug$!{$ec!{$ReO4SDf!{$Cf!{$Yg!{$4f!{$I!#:+q!5lx$8fp!#:1&!5lx$8!5lx%8D!%GW=g!|?/f!#9q4!|?9h!|??c!|??e!|?Wj!|?Oj!|?CY!|?5j!|?ll!|?e!5Xc%!|<ff!|<RhO4SDg!|<Cg!|<Yj!|<4i!|<If1fC!#AW-gp+04b!zdFi!zd'Q2;!xj&c!x{$!tO+!xe$!smCk!#Ea$h!{V%012uf0!u0'@O1f;O6!sy,h!s@-!t&Fj!tq'g049ZQ1!<M[$!#G5'1!3a|88k!sW$7:SDiO4!sV/fA!|3&DhO2O4SDjO3Q3aQ3`QDjg04;0SDk!{95!{29kO6O3g05WW!sXLfAfFf=O9!tD-!$FpSk!<OW$g05XkSDl!}C$!<Pk:90!#pK$012:SDm!t:TlO2O6SDnO3!t/'`f0!slTm!sl%o!sl,!tu32!tu,f1!%VE&!{I$9SDpO2g05YDSDq!ucA1!sl,Q!t</!u&Wn!u&%r!u&=3!u&=f0O3i3N5lemm!#Q{$Ng05Z5SDs!xc$mQDnO3p+05?O2QDpf0!zc0C!#7p2!|'9!2Hu$2O4f1O2i3O5HlivepB213O!u$'!>@w0fBO!&[pH8!&`X%O4!$Lh-o!uh$,5Hheap!$A+%8l!zR$QDo!;J{0+05HO8!#W`+1JQ87!>k_%!#WE&tg05[lSD!'Pn'!#74$DoO3O3Q!{A&bQDtQ!sI4rO3SDvO3!t+$aQ3bf0!sK4!xaSo!xa%wO3SDxO3QDtf1O1SDy!zM1zO2Q!zH&!tj%x!tUp!}i$6SD{O3SD|O3Q!tN1f0!z3%3NQDs!tP'vO3f0O2QDz!y`$!xb0!#:{,1!y|0E!xxI!-MF%O4SD}!#VF$~Q1KQD~!#;A,1Q!sB$2O4SE0g05]7SE1!wx2wQD}f3O!<7y%!;+[&QE0O3!y,'+06J!ym'o!};$QD{!;:]1!$H,-p+055p+05hp+08=O1O;!#^i22a!#^[,!;`~%!z?+E2Q!w$%!z$'E2!x+d1!#7D$SE3!y+q2!y+$E4O3SE5O3QE2!z[$E6!z[0E7!z[/E2Q!sR$!tUn3!uU%O3Q!tH1!zU4E2QE3!zU&E7!zUNH!zUH92!zU+E8!zU$E9Q1KQE9!zU0!sB$!sK$:Q!zP3E4QE8f6!zP$!yC+!;4H&QE:!#Gy$!zi/:!zi$!yY%g05ZW!#5p$,2AFp+096!xn$!#6i&I!#6iI9!-:g%SE;p+05gf6O8Q!#eP$20!ss-!$-9'1K!t1/E;O2SE<Q2D!=60,96O2Q2~O2!uQ+E<Q1!1/|<9i!1/u3E=O1SE!,I{$g03VLSE?!t\0!s$%!tx4J!tx8J!v'K!-1<%O2SE@!uJ27!uJ4@Q!to&Q!tj,J!tj'!#PSp9!>f+$95!xR%!z?$:!u#$!#PS%S!&gK&!v%,L!v%8M!v%K7!v%,A!v%2:!v%4A!v%6M!v%+!#Al?<!#Al,1!>Lj$`O1SEBf1!~}T:!#4T$C!#F^%!#?g+Q1]Q33O4SED!tJ/>O2SEEO3SEF!#3T%+05KQ1`QEBQ2I!tX&G!tVT8!tV%H!#x\$EBQ!sjV9!sj%IO3Q2;!sj&EB!v>%!?Jb$6dQC^i3P1ln10113P0002!&uv%00!$c%$5QCXQECf0O6QC^Q29QEFf0O!;hw$!;R3&0O!;<i$HQ3!t|$!#CC7!#60-f1O3O!#Q3-!s8%!#C4-9AO2O3!xiAC!#FA/!vJ'3rQ3`f3f!se$!vSR@!#8n$!sp04f3!spVA!wE%JO3g04:SSEK!wJ$B!wJ+QEBf0f5f0!wC212z13P!wC&!tP%5f4!tPVBO2O6!x#$!uD$f4Q!#P&K9B!u|$!u&%!xB%!u&%3`f0f7f1!u&E6f5!u&VC!u&$1!u&%3`f6!#S4D9CO4QD!6N]'3`f7!s[FD!s[+!$':$3`f8!s]FE!t:,7KQ!#T{F9F!sY&Q3`!wO&9!wONG!#Bl$L!#7A0^O1O2SEM!|xF2!|x42!|x3LO2SEN!#5J'!#590MO2SEOO3pB112Hi3Q3Op!#Zb$Q!#Aw&012z!uQ&8!uQNFO6!wD$ELQ7!z#$!saMHO6QEB!v21_O1O2!v/E!wxFJO4SEP!w{$SEQ!v^3Q!s9$4QEO!vP:NO2SER!vP'!vI'013PQ!wxG!toFI!yi&SES!tl5S!tl%N!za%!t1,EPO1!t,$!tO0f0!z[%!u#%!;_y%1]p+03gO6!#;L5!sT%OO3f!$AQ$!;~E%!uW$Qf:f0O6!s>,3Gf9!s812G!#8|$2!#9-'!s@/f:f!#7x&Gi3R2_!sl%R!t2-!#3l$9f3f2!$#-$n2002!#4:$01020141129!s7&00QEB!zZ&0QEI!wy:!'^`,!wp'HO1f0Q4}QEBQEIO2!ty'!sf8;!#VX$4HAlo!#Ae$!vI&!?Bj&!%5A44CO2SETO!%5A,ETO1SEUO2SEV!%5A>B|QETQEU!%$k%EU!%56%3OO4QEV!%2+/EEO2SEW!%5&^!uT$6O2SEXO2SE!+EJ%2AQEWO1SEZQ!%5&'EXO1SE[O2SE\O2SE!;vT9EWQE!<f}&EZO2QEYQE\!%5&SEXQE[!sm'[!%2M+EO4QE]!%5&99?!#Ei$^!%5&'9@O2SE_!uL,^O1SE`Q!%5&,9@!#6n$aO2SE!;u99E^QE`!t\'`O2QE_QEa!%5&U9@!tC,!%-=-!tS%!u['\O4QEb!%1B19!<b;12SEc!%1B2Ed!%1B@9A!%5&&Ee!%1B$Ef!%1B$Eg!up:dQEf!u_KEcQEe!%1BL9A!td-!v'/AO!%5&hWO4QEg!vf3B!%5&2Eh!vf4i!vfBB!%5&&Ej!vf&k!vf&l!vf:iQEk!vfLhQEj!vfNB!td-!vf/BO!%5&hYO4QEl!%5&8E!ut$m!%2j-EmO!%4O'9!%3Q-!s6&!%3S04!vU$n!sg0nO1SEo!%4R89G!~C%p!sX0pO1SEq!t$18NO2SEr!sN0rO!%4U3!sW%1p+09EO2SEs!sW0s!sW%!%4ztCHQCJQCKQ!%3`=CNQCPQCQQ!%2F&!;|H:!t{%!u>+^O2O1!;|W0COQ73Q6rQ74Q6jf@!<C9$EtQCIfC!s3&u!;|q-!5yE$r!yd$!;|q<!$hrXQ!;}'-SEv!$h['Ev!$g~BQ11Q9hQDW!#`p,Af!uu1hO2O1fR!#R#%!;}R,3!sw$!$\Z%!;}^~!;}^3!$[60p!$['%!<?8%6!s6$Sp!$[1~!$[1OpB213J!yo&1n!vu&7!}/%weQEw!;~>%!'N'C9;O4SExQ!'N-U!sa%yO2Q1!$Pv%f0!$d|?<O4SEzO2SE{!#Fn&!tu&3x!sj+!u%/f0!tfBEzO2Q!st-!#6[$!tR%EyO2SE|O2QExp+06;O6!#^zH!'73%SE}f}fUO!#Rn%11QE}QE|O3!~`/f1!}Q&~Q6r!$n1%!}DU!$|r9Ev!$r[:3O6SF0!$uFx7@!%++0F1!%/-JCzQDE!#3>,F2!$t5DpB0138!vX'=Q9hf1O!$ni&1!$ni72O2SF!&Tw/p!$mz'38!'MD%!$l{:@O4SF4O1SF5!$l;$F5p!?+z%8TO!<IW$Bi3T6__sat!$h3$Ti3U!s6%!$h7$!~7$3T!%@T&!t9;<!'QF%!#9#-!y>aF2!%'TYF0!xbDDEg03QVSF!}2$DAQ15Q1jO1O3SF7!x@+!%05-!t:;2QF8O7SF9!xlR<7Q2=f2Q21f1!/qo,F3Q21f!0h8&!xe>!#5d%!wU;AO4SF:O1SF;O2QF;f4p+02\!xb'!xB%!xN1=!xQC=O!ya$<O2Q21QF<!u,'!xa;!s%%!%@d0!%@0&gO2SF=!s:1fO2SF>!s:'k!s='dO2SF?O3SF@!%@K5!yg+!%<<%mf1QCvO4SFA!#>Uf!%,l'!%CM$F!%&Z&SFC!%0&eFBQ7@!%0&$!%%V+!t8&D!%'lI!|5\!#6l95O6SFE!u4AFDQDEQ!|8+!ts-!{n%!{rI2}!s+$~!{~0!s%&J!#5R%!#:'%1Kf3f1O2f2O3!|2$=f6Q21f4!zB$SFF!#v^,f4O2SFGQFF!|O4!|[6!$}>/8!#tG,len0!$Cp&p!#T|$!$&'+9>f7p!$nG'p,5H!sU$8!|l-Ui3V!#6F$!$wK$V!s<%!#xU+!#tL&!t+$!1qY&g06Nlp,!>td8!#vk$9gret_mret!#vw&!#w^&p+09F!tz$p+09;p+09<!t{$!#vx%]f0p+08S!#?n$g06PBSFH!~O=?!~O%I!#>f$2SFJQ11!@=n$g04NDSFKQ;yQ2D!t8$f0O2SFLQ20O2g04O>SFMQ;y!+]k89@O4Q9\!#J8$!#yw@!@9&&TQ3cQ2SQ11Q3c!@:y,g04S?SFN!t48f0O5SFO!$Dq$p+09=g06P_!#ALB!'-K$9SQF4O1f0O3SFPO3SFQO4QFLO4O3!v>$!vv&^O!?sikp+09GQFOQFLQF!+u%$!t5/!#D@,10!#u`$dQ!w]%FP!$Gz+yQ1Ag036oSFR!u<$:O1!$D4F9!2aw$1O3Q1Eg03l]!v'$!#in&X!sjHBO!}7$SO1SFT!$q@;9BO4SFUO1SFVfG!<HO&n!u@$SO2SFWQ!$MD%!%\]$!sm;C!zb%X!#Xd$FXf0O!$3}&!#GH&!{I%F!51{$9>O2SFY!#BT'2QFYO3SFZeQFZ!#dj+En!#d]'EoO2SF[!#dUBnQEo!#_{&o!#dU&XO4QF[!s}&Ep!#dJ_D!#dJ%F\O2SF!-'~%Eq!#dB+F\O1SF^O2SF_O2SF`!#[C9pQEq!tx'qO2QF]QF_!#dBSF\QF^!w$'^!#ae+NO4QF`!#dB:HO2O2SFa!#dB+IO2SFb!#dB'FaO1SFc!#dB/I!#;X$dO2SFe!uK9FaQFc!t\'cO2QFbQFd!#dBVI!tC,!#]U/!$1A$!u[&eO4QFe!#`Z2J!#dB2Ff!#`Z2Fg!#`ZAJ!#dB&Fh!#`Z$Fi!#`Z$Fj!up:gQFi!u_KFfQFh!#`ZMJ!td-!v'/JO!#dBh`O4QFj!vf3K!#dB2Fk!vf4l!vfBK!#dB&Fm!vf&n!vf&o!vf:lQFn!vfLkQFm!vfN!td/!vf/KO!#dBhbO4QFo!%rFg9J!#3n&!#cZ/FpO!#du+O!#du1OO!#du2UO2SFq!sg0q!sK-!~s1PO2SFrO2SF!#ct/Fs!s}38WO2SFt!sK0tO!#dr:!'y6I9!5<b%SFu!t#0uO!#eBh!t\'!#;}A!+j&%SFv!tT0vO1O2g06QjSFw!#C1<]O4SFxO1SFyp+09Y!$:N$!#EB$!s9+SFz!#Gv%FH!s</{QFy!%4Q'J!s=$QFy!#HK'F{!sP%!%%8$!#D_>^!'|R%9ZO2SF|Q11!#h9~!#>\EmO4SF}O1SF~!#>_%~Q!#er&!wWCmO4O2SG0!#Ez$!#i6>QEtQCIQ!#i$1B!%nE0!#3$+!s%2!#S#2f!s/'d!s+$eQCjO3SG1!s=&F=QF?O3SG2O3SG!#RoD!s+5vf8!%k%,8!%iJ78QCt!sC%!sO'O4f2!sQ0!%hw$!vB$!sO$q!ss5r!t83!ss,O4f!tB6!t{5!sB,u!si1!su3!#bUY!#`rF!%h#,D<!%\I$!#U]&G5!#SN::O6SG6!%b1{!tf,F!tf$F!%i_%G!#TC&!tf;;O6SG8!%\CaFD!%`^+D!#Wc&D!&O-$G9!#W`I!#g/S<O6SG:!%btg7@QG7!#Yp$!t~L!%`\ED=O2SG;Q7fQ!%`W$DB!%`W-SG<!t3`!%`O$G;!su+=!su`!y]/C~!{;->!#c}BEv!#juDfQ!#]Z'SG?O7!%_XP!#[g3!$5E$!%^2$!$t0$!$XU$!%]r$!%_+$!%^|$:!#6rD!#[r'5O2f8!#\'-7O2SG@f:!#P/'!+Yi%f9!%CO'JQ20f3O2SGAf=!#]9-4!s]$!sU%;O2SGB!%\Q$8Q2Df7!%\Q0!1KE%20f;O!%^%,8!sG$f8!7$}$!#]U=!#]mN!s>$!%\,;!%[s/!#h$$!#<>::7O4SGCO1SGD!#uS>!sN%!>j|%1Q1}Q!s[%F!#nD$21p+0:3!s3%GEQGF!s6%1]!%Zu&!#=;J:7!#=;$GO2O1QGDfhfifkp+03Np!@Zm%8Vp+08Z!%[7%C!#`0+!#|s%!z@$!#{Q$!<zC%!#{u$Lp!#|sR!#|maW!%Y'%!#|n$Wi3X3z!=?'$3Xi3Y3H!s3&Yi3Z!#}@$7!s6$Z!s+$!#}F~!#}FWi3[5heq_k!s5$[!#C3+F!2<C%FVQFWO2O2e!x\'AQFTO2O1g018QSGHQFSO1!>_v$!6R`+!#\}03rg03n8SGIg03oESGJQFRQFVO1SGK!6[0%GKQFT!#F^$IQGIO!$Tn$!${o&9@!$[y,XO1!tn%!6[a$!s`'!3St%!tQ+A!sV'Y!tQ$QGIQ!tG&XO1SGL!tG'L!#^mE!'S3$1SGM!tq=A!tq-YO1QFX!tq,LQ!s`$4!#en$Q!#ei-@!#B|$!-nO%!#ed>D!#edkQ!#e_8Df4O5SG!#e_,Af3O3SGPO4QGN!#e$&!-Z|%8b!#e$pKQGOQGNQGP!#e$$!t5-!#e$0f!6Pv+9C!w8'[!xS2!#K4;!6+O$1SGQ!xo'Q!xoFE!#eJ&!xl;D!xl-\O1!tN=FO4O1SGR!y3+FRQGR!#f3GF!tS+!%,z+5@Q1!$,~%p+05I!%5<$!tL<H!tL%S!$^$'uf!%Zu']O1fX!$,1&p+05H!uJ-]!uJ?!-K&&!$P1%!s]-^O1QGSO2Q!%/o,9Gf0!ur,!s{<!6#'$!v6GI!v6'SGT!=2$'!v,%!A+:$!tG'F!vA%!w>,S!t-HH!w>/K!%7n'9Gp+05JQGTO4SGUg03FQ!s@1!#61'GT!%1-$f0O3QGU!vE$0g0411SGV!sJ&!tVEJ!#<6$WO1SGXO2SGY!v_@JO4SGZ!{S%[O2Q1!&d`&!>4N$!#Ux<KO4SG\O!&J;$126!#lg/GWO!$5uK!'58$!$U_&>Q2AQGYO1SG]QGHQGW!$48,G]!sp@!36P&!tX/!vLB!tK$SG^!t}%!$u%&!zW'b!#bn+!s9-f0O2!${]0dfH!x5,2?QG^!{P$1SG_!u:$^!u:$!t+3a!t+5aO1QG_!t,-!uBOL!uB%`!wA&!s~/c!u++!%+z'dfL!u&1`!u&'a!u&$`!w>%!ur2QGa!$V^+!tjNM!tj%b!tj%!$\~7fd!ts$!$a\/Q!y0-P!t}1b!t}'c!t}$b!t}$!t#9cO1QGcO4QFr!y4QN!u+%d!u+,!$eS/fe!t~%!#emQO!$l^$!uM&R!uM1d!uM'e!uM$d!uM+!tH1dQGe!tIV!>{\$!uzPO!uz%f!uz%!%I$79P!'iY&f!$BYFQO!+i^W9Q!#3/&!#M7$012dp+01!v_2f!v_%!v\$f!v\$!u&9!-4/+!se/!v'BP!v'%g!#Z?$hO!ueGP!ueZP!ue/!#{G/!#778PO4SGiO1SGj!~l%2SGk!#R['@QGkO3SGleSGmQGlQ!>Y~'2AQ!#9UM!wK$SG!>AA$Go!#9R?QO4SGpO1SGqO1SGrO2SGsO1SGtQ1}Q!s@%u!%sC&g041iSGvQ20Q2D!td$oO1SGwQ!s:%GqO2SGxO2O2SGyQ!s_$4!>KEE4|QGtQGyQ!>HsM51QGsQGy!#rv7g042FSGzQ!#r{+!s@$!u1'!#Pp$!#6d%!>J\%SG{g042fSG|QGoQG!>-8&GwO2QGrQGx!tm$1!t6,FR!t_/!t3%!t0$!${O$0129SG}g043MSG~QGqQG!#~I&GqO2O<SH0OBO<QGuQG!>Jt&GuO2O<!$g>5ZO2SH!#:+&rQ2AQH1O1SH2O2SH3!$%gAH1QH!&rF&H2!$%g&fO4QH3!#~|:U!x6$H4!$%~_R!#u6%H5O2SH!&s$+H4O1SH7!$&-+H5O1SH8O2SH9O2SH!>2|8QH4QH!&s%&H7O2QH6QH9!$&-SH5QH!>K]&H8!$dm0H!>K`:9V!v0%;!$&-+WO2SH<!uL,;O1SH=!$&-/W!}=$H>O2SH?!uK:;QH=!t\'=O2QH<QH>!$&-VW!tC,!#{A/!tS$!u[&63O4QH?!#~F2X!$&-2H@!#~F2HA!#~FAX!$&-&HB!#~F$HC!#~F$H!>NJ9HAQH!>N9KH@QHB!#~FMX!td-!v'/XO!$&-hnO4QH!>O829Y!$&-2HE!vf4F!vfBY!$&-&HG!vf&H!vf&I!vf:FQHH!vfLEQHG!vfNY!td-!vf/YO!$&-g90O4QHI!$&-hX!#3v&J!#}o-H!%<m$!$&-$]!$&-1]O!$&-2cO2SHK!sg0KO!$&-:^!~s%L!sU0L!sz38eO2SHM!sK0!x{$!$&'__!$&'%HN!t#0N!tL0!#>pE!&/`$!zY$!$,D-QH!$,B%!$&uag044:SHP!#~|?kO4O1SHQ!$&'-20Q!s7$!#Pi%v!s7'SHRQHQ!$%|+QHQ!#_]$!sO%H!4:=&O2!s[&!tD<lO4SH!5Fl$11Q!tq%!#@i$!#F,+!&c:$1f0O2SHT!tn3T!tn3TO2SHUQHT!tn/T!tn0U!tn3!tA2!wuBn!wu'O1!&-W$Q11Q!$-/>o!vz%V!w-%!u7-!s9,!th%FH!s9,SHWQHV!$-%0kQHV!u=,W!sP%!$-%C:0!$-%&lO2SHXQ!$-%~6}!#Gu'!t^<!/Yj$3!$,;RTO!&tZT!$,G2!&t='i!$,Y2!$,K'!$YA%hO2SHYQF=!&rf$!$YE+!sy3c!sp,F?O3SHZ!sP;!t#%mO2SH[Q!sM=c!tr?!t^,!sc9!$/o&H[O3SH\!sq,G!s[=H[!sd3CiO3SH]!s='j!sF3F=O3SH^!ug$!s$%SH_!uD;H_!t{CCcO3SH`!un3!wY+HYQG2!un1!&w8,!s$/!$20F:!$0#,:!$0P7:!$20$:!$20=!s+0p!sz04!t-1q!t55r!tR3!$1S-f!t\6!$2J;!sB+sf7!t|0!t/>!$2\C@!$-ANG:!$mLF!$+P$!&s}/:!$1<%Ha!$1T/16Q!&t8%!sC$bO3SHc!$^{+!$2aVHcQ7f!&hX,F1!&kvF!u}QD8!tRBbQ7AQG7!u@aG7!u@1!tAF!&h-+7!$3m[G5Q!&t3}DE!$/d,HdQ!&scF!uoAa!$4ZO!&tW\!$97,?!$6igG7QFD!$6iQ!$5~D!$5QD!$4t,!~'F!wt-eO!&m6S!s+$!$4\L!&`Y$!&`k$!$4h0B013;!s+$!&kfQ9IQ2=f:!#q2'2D!$3K$SHf!#Dc-f!#Dc$A!#m}$!s[%!6$j%f:f7!sQ,f7!#E5,f:!#E4+2=QG@f!A^]%FGf@!sK+<QGBO3SHg!$4}+;!&l$%!#Cd$1Kf<f7!$5y'=O2SHh!$5y$:Q2Df9!$5y0!01y%20!sP%i!tu+;O3SHj!$5sU!$6#`!&k--!&k$>!$6?>IO4SHkO1SHl!$6??!sN$m!$6?,!s[%n!$6?-E!s3'Q20QHl!s1+!#IpO:I!#Ip+SHo!730$fLQHoQHmQHl!t7%!$7@,HnfJfKfMfzf{fnp!,L=%1Yp+08hp+08l!$6i%!$4:$!&jz'\!$55%!$4c$\p!$6z;!$6tQ!$6hS!s+$W!tT%i3]!te&8!s7$]i3^3z!>On$3^i3_3H!s3&_i3`3z!>O&$3`i3a3H!s3&a!s+$X!s+$Y!s+$!$78~!$78]!$~;$3[!}D&!#lp$Gh!#l;%G!6Vk$Hp!#pV$jO3ei3b4Ok!B27$3bi3c4Hown!s4$ci3d3IN!uN$3di3e2Bo!s2$ei3f4Dout!s4$fi3g3El!sA%g!zR&!$4g%[QGXO3O2g041HSHq!s;/6!tr,!sZ$f8!td$1}QGZO1O3SHreQHrQ7KQ1Eg06RLSHsQ11Q1!B@-$@O1SHt!t8$1!uV'\!uV%uQG^O3SHvO4SHwQ1E!t9$E!$1h%FRf<!$rP$Q!sw+Ht!sC$1!sC&!s|0!#R{8LO4SHxO1O1QG!+#h$4SHy!#xK$3P!u+%!t-9;O1QHv!sW%z!tk+f0Q!se-4}!se$zO2!u',!s^$wO3g06Rh!s~,!sx,5O6!w?&Hu!tI0G^O4!s^$SG!s;,!vD%5!wN&E!t60f9O3Q2?f:!wO%{eQH{!#V%%HxO1SH|p!$lW$!#Uj,!s9+!#Uj+!s9'SH}QH|!#Uj0HQH|!#Uj+}!sP%!$\mDM!#Uj&IO2SH~Q11!%,r7!%,u>H^!s/&F>!#RX$I0!#OO9!%-<2eO2SI1!#PL%SI2!#QL8YQI2!#Qh:^QF@O3SI!#Ot8!#Ol'!%-WD!#I\P!$U?BDEQ!%-u'QHe!#I\<!%+dB!#BG%B!#I2d!#HLFB!#JnGFB!%-H:!t`QHd!$W[:6O6!%/F5!%/DS!#DS$!z{2!|o'f1!%/R+f!>e^$2Q2=f!'-l&0f2!#CD+!#B1$3O2SI4Q21f!$NF$O2SI5Q2=QI4f6O2QI5!#AlK!#AB%!%?2ARO4SI6O1SI7!'+G&p+09NQI7O2!s0'f4f5fCfD!%/p&i3h!#=6$3!#:Z$hi3i!s7&!#:4$i!s='j3z3!%?W$ji3k3H!s3&k!uh,!%9n$f!%9m&SI8eQI!#wX'~!v^+=QH~O3SI9eQI9!#d2?NO4O1SI:p!$pD$!#5F+!s9,!#5F'!s9+SI;QI:!#5F0JQI!$Vo'QI;!sP%!#5FDO!tN%<p+09K!#f1$!%Aul!~C;2Q!%Gr/F2!%F3R<7f1!#IP'1!$X3,!%El0fD!wo$fDf7O!>gb$!%5n$h!xf/!x_%!xX%!s+$[QHig06Se!wJ/Jf>!w#$SI=eQI=g06TGQ!vU-Jf?!s2&SI>eQI>!$A{&6TiSI?QFR!&Ls$!$ap$y!yF$pQGgO3SI@O2SIAO!$A93fA!$@q/0!$0<&1QGgO2QHp!sY1Q!t5%A!#m&$!se0!$1/4!sR+!s{-nO2SIBQGrO2SICO2SIDO1SIEfA!$09&QFH!$+z%AO2SIF!#m>/IBO1SIGQ!$09%IHO2SII!sc$!$0=IIEQII!$0=QIDQI!?Ha8g06U@Q!#y/'FHg06U`!um'IF!$/_CG}QG~fAf!?Mm%!uj%JO<QICQI!#zv9!$1T-G{QG|QIBQIG!#3%%IG!$1+'H0OBOBO<!t-$!s|$6?!va$!#u>%!sQ$!#tK'!#5L$K!#rD1!s7$!w_%!wO%I!z>$LQIK!#T_,IK!#rD-IL!#t4K!//j%Q!#t15!$=SCTO4O2SIM!#tQ'IN!u33N!u33NO2SIOQIN!u3/N!u30O!#tQ<!taDU!ta%P!#tO0!uP$fF!tk1!s6$!tj-fFO2SIQfF!#X',F!tg0Q!tg2fG!t,%Fw!>{0%!#<V'!%E&-FH!s5%SIRf0!t&-2f!t%-R!#<h'FHf1f3O!#vWCZO4SISO1SI!$2?&!#9N,!s9+!#9N+!s9'SIUQIT!#9N0VQI!#yB+IU!sP%!#9ND[!#Gn&!$NN$!#\wP!#tO>!#rd,!#GN&V!#G4%SIW!#sb9qO2SIX!s:1pO2SIY!#G_&`!#q23!sL%kO2SIZO3SI!#rk'j!#HW+!sZ2F>O3SI!#sc&I1!#H[%]O3SI^!#qC+SI!#rX:!t^+!uf+!#tY+g!tN<I\!t7$!t//`!#vCB!#u2'IZ!vf+a!vf+b!s^&!vo5!vd+!ty+!#L3'IZ!tp?!'lg&!tp'c!t;+d!w{:rO2!tC3!#MG+i!t:@!s/%1!tC2O3SIe!tE+f!wCF[!#wp'!s[&g!v7'f!s/4d!s/3C_QIa!s^&h!#Nh3!tt+!t2'!sP&i!sP4!zY'H]!sP1j!t6-V!s:&k!tS'!s/+!sL'!t#+!tZ5!uf+!v}+H]QCf!uo0l!sd'l!vU<!sd,\QIZ!sd0m!sd'!s/+g!u3-e!zi2Ic!s7/!zB+!zT+C_QI`!sZ3_!sZ2!#{O9!s$S!#|#>t!#zq/!#{N'sf6!#yi/!#{[35!s\-3!s='o!#zG0!#z,r!#w-B!#ya%!wt$n!%[S,8O2SIo!#o>&Ip!#wGY!'d1%5O2SIqQ7fQ!sz+!s^A!tZ%Iq!#UFN!#W`l!%&o%1O2SIr!%$v+D<O2SIs!u7H!#WW$IrO!#z~_Is!vR$r!tAOs!vR|Hd!t|Br!#ud/!ujZFD!#}j0D9!$$+u;!w>E!$''0C}O2SIt!|,'9O2SIuO3SIv!xPbv!$$PM!te%!$$PP!v6Q?!tOBu!#_m1!xPYB!ujOu!ujT!yuDAQIn!tK'!srBHd!t<`ItQ!%:K41GO2SIwO3SIx!tUJ!#YH:CQDG!$&HgFBQIoO3SIy!v=$!tf4!$$h~!$$h5!'nf$!$$ni!$$q';!#L=$f6f3!#N3,:!#Mq$!s@&:!#LS%!#Nv':f9!sE+1f!#_d,f9!%7Q,1f9!s_0I!$hn&;!t:03Q20O2f>!sP,f@!sO'!$&V$:O2SIz!#Rh-z!$&+-!+x9$SI{!sh-B!t9+6!t9-6!s]%!sP&!uU';O3QG@Q!$&G$DH!#Qe$`!vD$Kf;f<O2QHhO3Q!$%Z~!$%ZE!'mbD!$%`$FxO1SI|!$wK?]O4SI!/9:%!#W$$!+Fd+!#VEM!7L]$2O1SI~!9=h%!vs%5!wY%J0QFzp+09Yf5f7f9f1QI~QI}QFyQI|fMf3f2f4f6f8f:f<f?fQp+034flO!?50%i3l2z!$$q$li3m2H!s2%mi3n2z!$#0$!#|/$Bi3o2z!$#$$!#{e$Ci3p2z!#i^$p!s+$Di3q2z!#i_$q!s+$!$$u$^!#}`'IAQHqQ!#bn+O6!#c+&!#yG&@O1QI@O3O2g06VC!s<3!#|W&1nQ11f?O2f@O3SJ1eQJ1!?[q+32O1SJ2O2!+IF+J!wQ,!4pq$J2O2SJ!+_M'SJ!';Y&!+IN-J2!+IN2!+IK/!se,!z/$=QE~QJ4!~l9!#L82!#U9<F>QI]O3SJ!,pD$!#Sc9!%S=3HYO3SJ6!$H4%!s[%!+@B5!#J?/G4f2QCrO4SJ7!#JZ+qf3QCu!#J6F!#GvF!#9eJ!sr@!#u{$It!srg!#9s$ItQInO3!%I-/!s}a@Q!+=4&!t'$o!+-NK!#y+Y!#LHMo!sS$x!#Ay+!#=SgCy!v^%!+@~%!Bxmj!s%:E=!&y;+!s$YSJ8!+5,h!#JM$!#Hy$FB!+4%7!xB:!%PWEDEQ!&6e-3!%6,&!#E`%!#ABqQ!#@L8!#=P$!$@G%!%36$!#h{$6O2SJ9Q1JQ1Kf7f8O2SJ!#@[-3Q1Kf8!+/A$Q!$AN'7O2SJ;!$BE$!sz%!s_$!96r$!sr&!+VL$J!%Ox%7Q2Df8!$AW&2=QJ;Q21f7QJ3O!%P8R!#>UI!+sV'IPO2!%/|&kO!'a999UO4!#o5<UO4SJ=O1Q1V!'9l'VfIfNfUf=p!Ay$%!-fR$4O>!#<z&r!&/g$!#;t$r!s+$!&9k$r!vi+p+05!/~y$!s0$!v,&!%%o+I7p!&i_%J>!w[+BQJ>O3SJ?eQJ?Q6?Q9?!$hr-9?O1O2!#lT?TO4SJ@O1SJAp!%o$$!#lT+!s9,!#=2$FH!s9,SJBQJA!#lT0PQJA!sS+JB!sP%!#lT-J!9,L$9QO2SJC!#l@$Q!#<=@!#aF'!&;W'I1!#;g2CkO3!$5;$JDO3O3SJE!#<K3JE!#<#N!#_%&SJF!#<+1!s@,GO!#_Dr!$1-87O6!#8SD!#SNdIwQ7f!$3tJ!tA%IwO!#SNi!#\\%o!#7jj!v,-!sr+G?!#6Yc8!zn6!#ML$5!#5|&f2!#ML,4!$4|,3f4O3SJH!#Ib,1f4O3QJHQ1J!sE$2!#5;W!&=B%D!}9$S!$41$Sf1QDJ!~a$BO1fGf2f4f<O9!#4>&s2z!+2Q$s!s8$!+5H$^!#IB%1JfB!sa$=O1O2!&FB?!}8'I1O3QF@!#Et3!$>&M!xBF!%ih'FB!#BabFCQFE!y34!&C1`!xB%Q1!?yM%!#;m$GAf!0cH$f2f3!&L7:!&BZ3!#QF$!#7>$!5$N?9!04x&JIp+05U!#:|&jO1f<!,&^$!&xX$BQ1J!sC'!'v&$5T!#9U'JB!zR+DQJBO3SJJeQJJ!${n'fCO2SJ!$~5/JK!#9RCVO4O1SJLp!%4[$SJM!#9R,!s<'!#9R,!sO,NQJL!#9R0RQJL!#9R+N!sP%3O2O2SJOQFH!{f,SJP!#9P81!#9\<!#Nj5=Q!#|\$SJQ!#9C4Q!#9CN!#qh&!#r/?t!#r/2u!$l|u!#quA!#g8$!#NJ'!#9?ZrQ7f!#O8,!tAGr!#9?j!#eg%s!#9?f!#;'$!#eE'InO3SJR!t$g!#P`-FBQIw!#4}K!#N~EIwQIt!$hu$!t|5!sfF7@QFDO3SJS!x6$y!wa'!#e~~8!}eB!#<S$!$==%f7f5!#<S,8f5!#4l'7f!'N<$!s6'2f8!$>t&f5QJ<!s3+3Q1Kf5f7O!+<l'!#LM$9!$fS':!sA%J!sO%6O2QJ:!#KeE!#c0Z!&cHBYO4SJTO1SJUp!%Do$!s,$f!#L3:YO4QJUQ9SQJTO!%RJI!4{H%!#8u&oO1fIp+05Zf2f4fMfAfhO!xZ%B!#>{=!+?Z$5UfDO2!%Y4,j!tT+I!7YV&!#9s%!$jv'fEQJCO3SJVeQJVQJMQJOQ!#7t=!#76+5!#_17F=QJ5!#^pDJ7f1Q!#IEt!#3b@tQDE!#[+Kw!#7>I!#J`98O6SJW!t2Ho!#7/qw!#5-l7@QIo!#5-$!#IS4!sf@!#4x$!&c9+JX!#4wi!#4e9!#rL'5!#Y6,4!#4c'f6!s9+3!#4\15!#4<-2f5O2f4!#44'3f4O2SJYf5!#JHY2!#3p'!#B2$UQJUO2QJUf1!s5$!&`e%fI!&`{+VO2SJZf2f3p+08kO:!~]%i3t2z!&`]$!$j>$G!~]/!se,RO2fE!&af'O2!vE0!$Ty2!}D&F!&i/%!}DZJX!{OByQ!'$u-O7SJ[!y]+J[!y+U!xi31JQDRf!#^>+2f3O2!%Xb$Q!+G3+f2O!s?$Q1JQJY!+G&&!x7?!,R44!#7l8W!#7l0mO1!&f,&,2BffTO!@@,$BQ!%kW2lO!%kW3l!#91J!,SQ'!%l%0EfEQ1E!%rl+Vp+05Yf0O4i3u3buf!va$uf=QD[Q1A!$ke+GO1fEO3!%t5'!s7'O3SJ\g06Ve!s>26!t3,Up+05XQJ\O4Q1Dg06WFSJ]O1Q1!#iE$!:3B&DSf4f3f2!tJ%f1!C6&$!s@&5!sB%O4!s3&!}7$!#x,&Af2!$ya$!Cu1$!w~%SJ^!s|/f1!sb%4!#?R$2Q2[!CvB&!t-+!tH&2!@JO%J_!sp%QJ_!sp&6!sN%!sp%6f5Q1Kf4Q2AQ8:!tM$2!tM,g06XE!tI'f0O5f1!$yg/!s-%0i3v3bs!#4m$vi3w3bs!#5$$!?p=$I!s+$<i3x4segs!s@$xQ1DQ!v_4J^!zU$v!s+$w!zg$I!s+$<!s8$xf0!wU&Wp+05Z!xI,IO1fGO3SJ`!xL,!s:+af1!&/L$!x<+!se&J`!u{$!s;'!#?K%Z!wX+QJ`!wY%QJ!83@'!sU+Xp+05[!tQ,JO1fHO3SJb!s{/X!s{&[!s{-b!s{&!tx+!sa&!s^/Yp+05\Q2?fJO1O4f0!sA,Zp+05]!tG,LO1fJ!sd1[!tD&^!tD,!sU+MO1fKO3!tR3!s='!&$p$!$u',NO1fLO3!}%0]p+05`f0!%~3$3Pf1Q2?!si$B!|C/\p+05_!sA&O4f0i3y3Hb'pB213y!sa$R!s+$y!%$[<i3z4H!~3$213zpB!+jd&3z!}S42?fFO1O4g06YVQ2T!&1e/TfHO2SJcQ!&1eCX!&1e,SJd!&1L[XfHO5SJe!&1L+U!zN%fO4QJ!/wj$Jg!&0|R_QJeQJcQJfO:SJh!zw%2Yp+096g06C\!%X7$,2AF!&th',5Hnobs!&2?+6g04M:Q2P!s9'O3SJiQJdQJgQJhi3{1bn0113{!%p_&!t6/[!zD'9!/Of$aQ1bQ!,D&$KQ!DC<-p+09Jp+09Ip+09HQ1fQ1mp!&',%!&vK$Ep+09!wg$Cp+09Bp+09Ap+09@p+09?!DAF0!#>B+UO2SJ!3}P$+09>!sM%p+09TO2Q1qQ!D@['Jj!sI%=Q1tQ1wp!&w\&;p+09:p+099OOp+098Q1xp+097Q1zp+09VQ!D?y,Q1aQ2<!DMQ%!s/G!v5$f5!v7%!CI&'o@O2SJk!vB4Pp+09!tT$N!vB%!um;[O2SJ!A9W$Jm!uk+5_O!DD7&F|O2SJn!#7Y+!v8,ZO2SJoQJmQJnQJo!vD1lO2QJn!vB,!wN3!vB%!w-&g032>O2SJ!u3$=!vO&\!vO-3i3|3a7'!~;$|O2i3}3a6!s5%}O2i3~3a5!s5%~O2i403a4!s5$40O2i413a3!s5%1O2i423m!D3b$4!x9$6p!+&6&m!z:$!z@1L!v|4Kp!zE+!z@,Hp!zEJ!wQ2JZ!z3'?!vy,U!z33Z!zV+!vo'!sN$!z8-!vo%9!z3&8!vb&W!vb,f0!'qg$!uR/M!uR4Lp!uW+!uR,!||%p!uWE!y};WO2SJqO2SJr!u?%@!ub,V!ub3q!v,+!ub'>p!ug1!ub%:!ub&9!ub&X!ub,Q1ag061kQ1T!|xb!|k6Sp+09Rp+09Q!|kA^O2SJs!|k%t!|k,b!|k,!$g<=a!$g<&]!sg%u!}97]O2SJvQJtQJuQJv!vf1sO2QJu!vd,!wx3!vd%AQ!}+%@!vd&_!}+/!|}'!|v'!|o'!|h'!|a'SJw!|]%SJxf0O3i432ms!s9$3g06[5!#9:+Q1]!$#|$!A]`c!w[0!#6x$!4N[89!<~rS9!<tj$!#]M:!<~r;!t8$+05Wp+05S!,#%89!<~x;!sd'O!1{l89!<~[;!s_&4k!:&9?9Z!:&9,!%oL$!:&<5!s?&O3p+04_!%DK$!s+$8p!/vF%9]QJ!sv$VQJq!$ox$5[Q7kQI!1P@$57!/kZ8!uU'!t$$op+05K!#Ag9!sO%9Up+09Tp!}%1p!#:}0p+09Mp!#4g0p!#4aNp!#:1'p!#3p5p!#Hf%6Nf!tH$2p+04SfLfKf8p+05cp$1!;N9$6pB!'ma&43Q1IQ!D]N%p!#:h$_p!#@v'!#><c!#4B5!v5-!#4B@\O2SJy!#3Y$z!#4B+`!#4BG_!#4B&!,wf$J{!#4B6[O2SJ|QJzQJ{QJ|!#4B0yO2QJ{!#4B+!wO3!#4B$?!#4B%>!#4B%]!#4BV!#4?$f0O5g03]6!wS+]!wS&\!t{&!wSu!zg-!wSA]O2SJ}!vj%~!wS,a!wSH`!wS'\!sg$K0!wS7\O2SK1QJ~QK0QK1!wS1}O2QK0!wS,!|%3!wS%@!wS&?!wS&^!wS^1!DSX'a!w=$=QJx!&KH$!|;,^!wf&]!u6&!w6&0O2SK2f2O5!st&3O2!sp1w!sl/_!sl&^!w-&QK2!+GK$!}W&!&WU?6QJi!#OR/XfLO2SK3!#ORD\!&Z9/!#OOY\fLO5SK4!#OO+YfKO3SK5O4QK3!+u8$!#OLPcQK4QK3QK5O:!#NG4[Q2Yf!Cof$!vk%!{wq!#7o,!{wA`O2SK!@gd$K7!{w,d!{wHc!{w'_!sg%8!{w7_O2SK9QK7QK8QK9!{w0K6O2QK8!{w,!#912!{w%C!{w&B!{w&a!{wW!zj/a!zj&`!to&QK2f5O5!#[e$!wPV6!wP=Vp!wU+!wPAaO2SK:!vg%;!wP,e!wPHd!wP'`!sg%<!wP7!xZ$=QK;QK<QK=!wP1:O2QK<!wP,!#=`2!wP%D!wP&C!wP&b!wPcb!wP&a!to&!vo&1O2f6O5!#3;Q\fPO2SK>!#3;D`!#3;f`fPO5SK?!#3;+]fOO3SK@O4QK>!#3;VgQK?QK>QK@!#3;6_Q2Yf7!+Hm$!zcU8!zc=Xp!#e$%9V!zcAcO2SKA!yz%B!zc,g!zcHf!zc'b!sg%C!zc7bO2SKDQKBQKCQKD!zc1AO2QKC!zc,!#EO2!zc%F!zc&E!zc&d!zcX!w$V9!w$=Y!w,,!w$AdO2SKE!v?%F!w$,h!w$Hg!w$'!-1P$KG!w$7!x2$HQKFQKGQKH!w$1EO2QKG!w$,!#IV2!w$%G!w$&F!w$&e!w$U!~c/f!~c&e!uw&!#:~&O2f:!~cT`fTO2SKI!~cEd!~cgdfTO5SKJ!~c,afSO3SKKO4QKI!~cWkQKJQKIQKK!~c7cQ2Yf;O:!#r=$f0!zaQ;!za=!#g:/!za?fO2SKL!yx%M!za,j!zaHi!za'e!sg%N!za7eO2SKOQKMQKNQKO!za1LO2QKN!za,!#QC2!za%I!za&H!za&g!zaO!voN<!vo=\!vt,!voAgO2SKP!v-%Q!vo,k!voHj!vo'f!sg%Rf5!vo5!wy$SQKQQKRQKS!vo1PO2QKR!vo,!#U92!vo%J!vo&I!vo&h!voM!~J/j!~J&i!sj$!~J+9O2f>!~JTdfXO2SKT!~JEh!~JghfXO5SKU!~J,efWO3SKVO4QKT!~JWoQKUQKTQKV!~J7gQ2Yf?!~JL!vi%>!zP=!#NZ$p!#Xo$!zP?iO2SKW!yg%X!zP,m!zP2H!#\n$9h!sP%Yf7!z95hO2SKZQKXQKYQKZ!z91WO2QKY!z9,!#\V2!z9%L!z9&K!z9&j!z9G!vGE?!vG=!#R$,!vGAjO2SK!#Z;$K\!vG,n!vG2F}O!vv'O2SK]f8f4!vG3!w:$^QK\QK]QK^!vG1[O2QK]!vG,!#_|2!vG%M!vG&L!vG&k!vGE!}R/n!}R&mp!&In$!vF&=O2fB!}RThf\O2SK_!}REl!}Rglf\O5SK`!}R,if[O3SKaO4QK_!}RV:3QK`QK_QKa!}R7kQ!E%P$!}RA!v`%A!z$=!#Lg$p!#Y7$!z$?lO2SK!#G`%c!yL+60!z$+HWO2SKdf:f6!yq3kO2SKeQKcQKdQKe!yq1bO2QKd!yq,!vm$!#_8,!yq%O!yq&N!yq&m!yq?!v#<B!v#=b!v+,!v#AmO2SK!#;3%g!v#,1!v#,XO2SKhf;f7f3!v#1!vc$iQKgQKhQKi!v#1fO2QKh!v#,!#j#2!v#%P!v#&O!v#&n!v#=!|j-:2!|j%:1!&Sc$!|j'AO2fF!|jTlf`O2SKj!|jD:0!|jf:0f`O5SKk!|j,mf_O3SKlO4QKj!|jW7QKkQKjQKl!|j7oQ!E0K$!|j8!vW%D!y`=dp+09cp!#V\$!y`?oO2SK!B9r$Kn!y`,3!#BVF:2!#BV&!AUL$Ko!<e/%!z-0nO2SKpQKnQKoQKp!z-1mO2QKo!z-,!#[q,p+09S!z-%R!z-&Q!z-%:0!z-7!v<3E!v<=e!vA,!v<@:0O2SK!%xY$Kr!v<,4!v<H3!v<'!AV6$Ks!<[E%2!v</!wF$tQKrQKsQKt!v<1qO2QKs!v<,W!vA2!v<%S!v<&R!v<&1!v<5!}</6!}<&5p+0:4!}<+EO2fJ!}<S:0fdO2SKu!}<E4!}<g4fdO5SKv!}<+:1fcO3SKwO4QKu!}<W;QKvQKuQKw!}<6:3Q!E7T$!}</!vN%G!yu=gp+09f!z#$!yuA!y,$!%vL$Ky!yu,6!yuH5!yu&:1!sg%z!<T$&!yu-:1O2SK{QKyQKzQK{!yu1xO2QKz!yu,!#Z?,!z#$!yu%U!yu&T!yu&3!yu/Q7K!$1R'!v%7h!v-,!v%A3O2SK|!u@%}!v%,7!v%H!0jV&:!,&@$K~!<rA'1!v%,2O2SL0QK}QK~QL0!v%1|O2QK~!v%,Z!v-2!v%%V!v%&U!v%&4!v%,SL1!v#$!|v,:!|v&9p+0:8!#k#$N!|oT4fhO2SL2!|oE8!|og8fhO5SL3!|o,5fgO3SL4O4QL2!|oW?QL3QL2QL4!|o77Q2YfO!|o'i443m!$ML$44!vk/9!vk&8!sZ$!#4c&QL1O2fMO5g06\Op+0:<p+0:;!wE$!wB,p+0:6p!#5I&7p+0:4p+09@fffgp+06!sH$3!$-3+1N!$TK'GGO2p+0:!s'$!#8b$p+09op+09np!#JG'p+09kp!#U&'!{\$!<l^'2p!#\I0p!|u1fN!xi93fgO2SL5!xiE7!xig7fgO5SL6!xi,4ffO3SL7O4QL5!xiW>QL6QL5QL7!xi3!$Gj%Dp!#RO5f0fYfQfVp!$/7&8p+097fOfzfSfRfwfpfPQ1C!#>+&!s%GHQ1I!Db2$:Mp+0:Lp+0:Kp+0:Gf@p+0:HO6Q1!0'V$JQ1]!AY|$f0O2SL!2[,%L8Q!Crz%1`Q1BfCf!<4{$:I!-/F$!$\Q,9!'U8$fB!Bokq:Ep+0:!y3$Cp+0:Bp+0:Ap+0:!u:$?!w:$OF!'U/&fC!#6c$2!#qU+:Hfz!,\{$!sI&D!#710!sO,If{!$dp%!$R{'|!#@]$!-8>$!}S-P!}S&!}8$!&'|&!#8c9!Efa$!#8Z@JO2SL9O2O2SL:f!A/8$!@%h%!#7u+IO2SL;QL!Ee4%f}O2SL<QL;!#8#/L9O2QL!#wz%f:f9f8f7OOf6QJ!}e$lQ1zfE!#:p,2f5O5!'WE$!t_%!t#%=!s6$`!s<+!vF,Lf~O3O2SL>!$eu-:LO2SL!0@9%i451kpB0145!&7O%!BOh$!sP%KO2SL@!s6%!t;%AO2SLB!&8<2!'06$!s^,LO2O!&Qt'1f~!$TY%LC!#C{$!'RV+!s]$L@!sS%LA!sL%D!uG+f0Q!sZ+!+?u&LDO2!sT$BO1Q5=QL@QLAO2!%V9'!ut+Kf}O3SLEO2g04?3!s</!%V60QLEO2SLF!vC0!uq$GQL=O2O3ef~fm!s[+!sP%LG!uN$!'Z7+QL?p+01@O!'Ts+!$Z{,!zg&p+01!;1g$9YO3SLHO!EUZ/f!,^E+d!&<#0!'5~%2!sj&!B>f$!wM3!ETL,!uA-MO2SLI!tH%!zw$J!wM+!%DV'!#@N;O!#@N&!v/$!&7['!tR$QLKO3SLLeQLL!'GA7!u]%2SLM!uq,O2SLNO1SLOQLJ!$o_'!&5h-LMO1SLP!s:%!u,&SLQ!u2%R!s\%!&=+ILOQLR!&=+QLNQLR!&;hJLMQL!A~0&LP!we+AO1QLQ!&=<H!sV$!s'$!sn%!wo'<OBO<QLJQL!B^}&LJO2!&<[$L!'4f+!tD$HP!vI&B!&8[0!s9'!w'-!s9&SLS!s0%!%6--1B!%ff,QL!2I>%2!&8g&p+01CO!'1N8p!$<#%!&;x$L!'1K2L!'1K2LTO2SLUQL!'1K-L!'1K/L!'1K>p!$O0%!'0~H:!7Ha$LVp+0:!'5#/!s9,!tC%FH!s9,SLWQL!'0~0:QQL!&9w+LW!sP%!&9JC:V!|U'RO!&9J/!yr,!s%+!%9[:J6!%$o,!%Kx$LX!%aE9HYQ!&ZX;HYQI!%a}4LX!%%g3!%%k6!%LG2r!%9ft!%$BB!'#d-Iw!%6_$LYO!%9t_LYQ!'#5~!'#5$!%',89O6Q!&-Z[!%`X$!u-,G6!%'Ic!${p$!%d2h!%e}%!%N_g!%-%$!%_K%D!%IC7!yMLFDQIy!%_++!%:Bl!+0VK!%:9$!%+A&0Q2Df4f5O2SLZ!#5f-Z!#5f$!&zN/!8{m%f6f4!%:n,4!sP$!%rs&JQ1K!sw%f3O2QJ!%;J&8Q2D!%:6$!%;#,2Df6QJ:!'a]-!s+<!%,CI!s+$!+/z+J0!#:,+!3w`%!#7t4aO2O1SL[f5O2O2f5QL[!sV$!#@W+U!%,&'f3f4f6frfz!#?I$!%^q%p!%sq,i462z2pB214!%tg$Fp!%-71!%t7,!#C'4!12L$!:K3$SL\Q!&qW$!sB46QL>!,T$&!#?A$L!Es%0L>O2O3g06]np+0:Wp+0:V!uC$p+0:Tp+0:Sp+0:Rp+0:Qp+0:OfHp+0:Pp+0:M!#FM+M!tH%3QLH!#>p&6!sV$Lp+01gp!#PC&Jp+0:Ip+0:!sm$Gp+0:Fp!#N_'!F4<$!#LM1LI!w9$!F4Q%!#LC$!#L=+LO2!@0T%:f9p+09of8p!#V]4jp+09]f7f5p!#_?'f2p+01cfxp+09dQDN!xv,!7[7$!s0$!#;}<!:kq$2frfqO4fp!%3x$bf4f0f3p!#w@'p+09^Osi474Hrl'!xb$7i483HlN!s3$8i493HA6pB0149i4:3Hu!s3%:i4;3Hb!s3%;i4<3FR!s3%<i4=3K!sZ&=i4>5Hinv!s5%>i4?2c!s2%?i4@3Fq!s3%@i4A2!t%&Ai4B2u5!s2$Bi4C2u4!s2$Ci4D2u3!s2$Di4E2e7!s2$Ei4F2e!sb%Fi4G2e!sb%Gi4H2e!sb%Hi4I2e!sb%Ii4J2e!$1:$Ji4K2e!#]3$Ki4L2u!s>%Li4M2u!s>%Mi4N2u0!s2$Ni4O2m!t:%OOni4P3HA!sM%PfH!$_d03|f!$~:&110!BNx&!-4$$!sL-}!sLH~!sLG40!sLH1!sLC!sF'10!sF,0!s#$!sl-4!sl?2125i4Q4HA!F%g$4Qi4R2c!vH%ROCO8i4S3Hbw!y}$Si4T5Hsepo!s5$Ti4U3Hak!s3$Ui4V5Hop2!s5%Vi4W4Hop1!s4$Wi4X3Hkb!s3$Xi4Y3Hnx!s3$Yi4Z2L!t,%Zi4[3Hkl!s3$[i4\3Hkh!s3$\i4]3Hk!u#$4]i4^4Hk3!t%%^i4_2E!sg%_i4`4L!%'1%4`pB213zi4a4U!s:'ai4b4Enxt!s4$b!u]$!-+F$Rf!%+/01!',d63ui4c1!t;%c!s+$5QFHp+09;QFIO2g06_R!s5,O6OBi4d4Hl!t{&di4e4Hh!s4&ei4f4Hhv!uM%!%,6$gi4g5Hzac!t,%gi4h5HAlo!~S%hi4i3INA!s3$i!u-%!s+$Q!xS7!u4-!%-/$fi4j4Hsep!sf$j!s+,3ei4k6Hbelo!uS%k!s+,3d!s+$ci4l4U!'+#%4!wj%li4m3_!BXY$4mi4n5Hm!sH$014n!t`?!|=+R!u-A3K!t6$bi4o5Eo!B#:%4oi4p3Eo!s3%p!w~?012Hi4q2!sR&q!sR7!{q1r3Ho!uS%ri4s2Hs!s2$si4t2F8!sk$ti4u2F!#5%$u!u[Ci4v2F!#45$v!sREw2F!#5i$w!sREx2F!#61$x!sREy2F!#6Q$y!sREz2F!#6Y$z!sRE{2F!#30${!z=Ci4|4Ok2!v$%|i4}4Ok2!ub%}!x/E~4Ok2!ud%~!sTCpB013b!u2D504Ok2!u`$50!sTE14Ok2!ub$5!#7<'1!sT<24Ok2!s4$52!t&E34Ok19!sT$3!sTE44Ok1!zH$54!sTE54Ok1!zj$55!sTE64Ok1!wj$56!sTE74Ok1!x2$57!sTE84Ok1!x2$58!sTE94Ok1!zr$59!sTE:4Ok1!x:%:!sTE;4Ok!/5A$5;!sTE<4Ok!/5~$5<!sTE=3Ok!x9%=!sSE>3Ok!x8%>!sSE?3Ok!x7%?!sSE@3Ok!x6%@!sSEA3Ok!x5%A!sSEB3Ok!x4%B!sSEC3Ok!x3%C!sSED3Ok!x2%D!sSEE3Ok!x1%E!sS?!,l+'Ri5F3Hby!sY$F!t-EG4Hmok!sT$G!sTEH3Hz!t\%H!sSEI3Hz!yf%I!sSEJ4Herr!sT$J!sTEK4Hfdn!sT$K!sTEL5Hwant!sU$L!sUEM5Hsize!sU$M!sUCpB013!tRFN4H!B?H%5N!sTEO4Eai!uV%O!sTEP4Edi!vZ%P!sTEQ4E!B@k%5!#B'BIp!yi&R3L!#6,%!#Dl?!t/%S4Hg!yi&S!t]ET5Hfil!w4%T!sUEU4Hrng!sT$U!sTEV5Hdisj!sU$V!sUEW2Hz!sR$W!sREX4Hmem!sT$X!sTEY7Hfields!sW$Y!sWEZ3Hz!sS%Z!sSE[2G!zG$5[!sR'1!zm>2f!sx7!#NS22g!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLHp!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sL?2125i5\6HenvsppB215\i5]4STKf!s4$]!#;:&215]i5^2MI!s2$^i5_3HbdpB015_i5`3Hc!#6u$`!t>+!#4h;a4Hcl!#:~$a!sTCpB013!#7CEb3H!#O4$5!#HzEc5Henv!s5$5c!sU'!~&72!sU$d2LK!sR$di5e2LV!s2$e!u^Ef2CR!sR$f!taEg3VS!t_%g!sSEh3SP!sS%h!sSEi3FRS!sS$i!sSEj4ART'!sT$j!sTCpB013!#EmEk4Hr!#:G%k!sTEl2H!#8=$l!sREm3He!#=#$m!sSEn3Hg!za%!#VICi5o3Hf!t$%o!sSEp4Henv!sT$p!ydCp!#>%%q!}&$E!x4%q!t2?!zB%r3Lc!#?4$ri5s5Lcse!{U%s!zFEt6Labov!#>;$t!sVEu5Lmo!BYe$5u!sUEv6Ltran!#<5$v!sVEw5Lrefl!sU$w!sUEx4Lloc!sT$x!sTEy4Lp!#Z<$5y!sTEz5Lpush!sU$!#WFD5{4Low!#D^${!sTE|5Lper!{3%|!sUE}5Ls!xC'}!sUE~4Lst!|d%~!sTD603LmipB0160!z&D613HA!v2$61i623LRT!s3$2!vnD633LOW!sS$!#VxD645USP!#Fn$6!#VyD653SP!|M$6!#VxD662LO!sR$!#VvD673LOS!sS$!#Vu'!#8Z;682HU!sR$8i695HrngE!s5$9!v;E:5Hacc!sU%:!sUE;6Hhome!sV%;!sVE<4Hcl!sT%<!sTE=4HBf!xS%=!sTE>4HB!$6F$6>!yVBIi6?2Hu!sR$?i6@3Hr!~I$6@!t5EA3Hba!sS$A!sSC!s+$!#o7?2123i6B2HbpB216Bi6C3Hfc!t,$Ci6D5Hfro!}T$6Di6E5Hused!s5$!F~v$3i6F4Hac!sX%Fi6G2H!u@%Gi6H2H!v[%Hi6I2HA!s2$Ii6J3HFD!s3$Ji6K3HM'!s3$Ki6L2FR!s2$Li6M4Hi!#9#$6Mi6N3Hb4!s3$Ni6O3Hb3!s3$Oi6P3Hb2!s3$Pi6Q3Hb1!s3$Qi6R2!#BM$6Ri6S2!uL&Si6T1F!s1$Ti6U2t!|j%Ui6V2t5!s2$Vi6W2t!t<%Wi6X2t!t;%Xi6Y2!/l<$6Yi6Z2!/m6$6Zi6[2!/m^$6[i6\2a7!s2$\i6]2a!t-%]i6^2a!t-%^i6_2a!sb%_i6`2a!t-%`i6a2a!sn%ai6b2a!uA%bi6c2a!yp%ci6d2t!sJ%di6e2t!sJ%ei6f2t!sJ%fi6g3xr!y;%gi6h3j5!tT%hi6i3w48!s3$ii6j3w4!sZ%ji6k3w!$,G$6ki6l3w!#f{$6li6m3w!#41%mi6n2j!sf%ni6o2j!se%oi6p4left!s4$pi6q3!y''qpB012<i6r2!BoL$6ri6s1g!s1$si6t3mo!xo%ti6u3P!x|&ui6v3Σ!s3%vi6w3lvs!s3$wi6x3cr!s3%xi6y2I!#5I$!D,V$6o").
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
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#':7p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000NS11g000mp,2RTO1p,2Stg0028S12g002[S13g0039S14Q!s%1g003^S15O1O1S16O1S17O1S18O1!s9%9O1S1:g004CQ12Q13Q17!s@%;O1pB1!tU$<Q1<g004ep,3ptrp,2DSp,2ISO3S1=g0062S1>Q10O1g006RS1?f7f6f5f4f3f1O6g02QdS1@g00GES1Af4g00;fS1Bg017gS1CQ19p,2spO2S1Dg01TM!u=2<aS1E!tk$S1FO1S1G!u9'HO1S1IO2S1JQ1DO4g007mg0099S1Kg009YS1LQ10Q10O2S1Mg00:9S1N!s9%g00J`S1OQ1Dg00<CS1PQ!sy%QO2S1R!sy'=FS1SQ1MO1O3S1Tf5f4O3g00B5S1Uf6f4f3!s6$CQp,2hbg00CmS1VO2g00DMS1Wg00=fS1Xg00>@S1Y!sM$Q1VO3S1Zg00DmS1[Q1ZO1S1\O2Q1WQ1ZQ1\Q1Yp-0!s{'EFS1]Q1>Q1;O1S1^Q1^g00E`S1_g00F;S1`Q1Af9p,2Bfg00HRS1af7O1O4Q1_Q1X!ui%I`S1bg00J@S1cQ1;f0O2O1S1dQ1Op,4len0g00K=S1eQ10f7O2S1fO2O3Q!t-&Q1B!t1$Q1fO2f0O4O2O2i204restpB0120O2!t@/?@S1gg00@MS1h!y^3f7O4!yR$AWS1iO3!s\$!yg%f6Q1S!s0$O3O2i212hbn0112100020100f0Q1Zg01h?Q!u{$NGS1jQ1PQ!{t4!s%XE!s%:!sA>!s%5!}7&k!s,%lO1S1m!z~%!s$qS1np,2loO2S1o!wE$j!s6$Q1RO2S1p!s9%Q1BQ1D!vA$8O1S1qO2g01i`O2S1r!w{/baS1s!sQ$qO2S1tQ1iO3S1u!sm'Og01dLS1vp,2RTp,2ΣO2S1wg01k2O2!tY+x!tF+!s9$g01lCO2!tc&yg00`7S1z!sE$4addrg00:Y!y;3p,2g0O4O1S1{!xM1l!uw+2g00`SS1|!sG'!w?&}!s6$!x,25!vX1~O2S20O2S21O2S22O2S23O2S24O2S25O2S26!{:&oQ26!}N-Q1]Q!}A$!sC$!|/$<!|+&af:!}20Q!|q/Q!|l%:O2S27O2O3S28!sf'!|o+27O2S29!|r'!|j'S2:!s{-gQ!|c6:O4O1Q!|^39!|^/S2;!|[5!uT%_Q1pQ25!u]A@!u]+>!u]D>O2S2<!#3K,@!uZ,<!#3K+!#3C3!uT:>!uT8=!uT/!uQ5!uH%_Q1rQ24!uQAD!uQ+B!uQDBO2S2=!uQ-D!uQ,=!uQUB!uQ8A!uQA!uH%_Q1uQ23!uQAH!uQ+F!uQDFO2S2>!uQ-H!uQ,>!uQUF!uQ8E!uQA!uH%_Q1xQ22!uQAL!uQ+J!uQDJO2S2?!uQ-L!uQ,?!uQUJ!uQ8I!uQA!uH%_Q1yQ21!uQAP!uQ+N!uQDNO2S2@!uQ-P!uQ,@!uQUN!uQ8M!uQAyQ21p,5Hlawsg023XQ1Ap,2St!t,+Cl!#8>%p,3envp,5framep,6clientO8Q1_g024j!sa83envO5S2A!sL%6?!sL@B!sL%7P!tR@O5S2C!sP%8g!ss:4S2D!sI%:9!uJKO7S2E!s[%;P!s[CO6S2F!sS%<b!uK@G!sL%>3!sL<!tO+6S2H!sT%?L!sQ&!sK$!sE&3S2I!sE%@d!sE9J!sE%B=!sE9K!sE%CU!sE9L!sE%Dn!vMB!xi'6S2Mg02FF!uPD!sZ,7S2!{_$OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2Z!}6AU!}6+S!}6D!t<$[!}6-U!}6,[!}6US!}68R!}6@2AQ2ZQ1_Q2BQ2Y!uQAY!uQ+W!uQD!vS$\!uQ-Y!uQ,\!uQUW!uQ8V!uQA!uH%_Q2CQ2X!uQA]!uQ+[!uQD[O2S2]!uQ-]!uQ,]!uQU[!uQ8Z!uQA!uH%_Q2DQ2W!uQAa!uQ+_!uQD_O2S2^!uQ-a!uQ,^!uQU_!uQ8^!uQA!uH%_Q2EQ2V!uQAe!uQ+c!uQDcO2S2_!uQ-e!uQ,_!uQUc!uQ8b!uQA!uH%_Q2FQ2U!uQAi!uQ+g!uQDgO2S2`!uQ-i!uQ,`!uQUg!uQ8f!uQA!uH%_Q2GQ2T!uQAm!uQ+k!uQDkO2S2a!uQ-m!uQ,a!uQUk!uQ8j!uQA!uH%_Q2HQ2S!uQAq!uQ+o!uQDoO2S2b!uQ-q!uQ,b!uQUo!uQ8n!uQA!uH%_Q2IQ2R!uQAu!uQ+s!uQDsO2S2c!uQ-u!uQ,c!uQUs!uQ8r!uQA!uH%_Q2JQ2Q!uQAy!uQ+w!uQDwO2S2d!uQ-y!uQ,d!uQUw!uQ8v!uQA!uH%_Q2KQ2P!uQA}!uQ+{!uQD{O2S2e!uQ-}!uQ,e!uQU{!uQ8z!uQA!uH%_Q2LQ2O!uQ@p+0!tl'1ap+01@!uWC!sK%2S2!#c%,!sl$!u],f!u]T!s{%!u`7~!u`A!uW%_Q2MQ2N!u`DF!u`/D!u`GDO2S2g!u`1F!u`,g!u`XD!u`7p+01C!ucAMQ2Np,6Hc!#OL$37O!#H{J6Q1_g038!#K45!sK,4S2h!sN%:>!sNBig03;W!tL;!sO'5S2jO2S2k!w_DK!w_/I!w_GIO2S2l!w_1K!w_,l!w_XI!w_;H!w_AhQ2k!zD$iQ2j!ucDO!uc/M!ucGMO2S2m!uc1O!uc,m!ucXM!uc;L!ucAiQ2jp,5HenvEg01WVS2!#PvB7cl_livep,9cl_!ye$s!#i<+p,1cp,2sEp,2mEg01Z?S2o!u%4,7dblocksp,7i!s0%g01[PS2pQ1=!#i#$2O6S2qp,2spp,2tp!#j3$@Q1_!tY'!t9/Q!sQ57S2!#k[':!s>$g01SgS2sQ19g02OAO2O3S2t!#Sh$PSS2uQ1L!t{%Q10O2S2vQ2vg02Q4S2wQ1MQ!#uT&!#k6'1\2!sW+f0O3O1g01]f!s:14S2xg00^@S2y!#l`/2zO3i222pn!x[$2Q2qO3!t]%QKS2{Q1M!w8/1cO1Q2z!sI$Q2{Q!#wE%1O2S2|!wW11cO1g00Q5S2}!tA1~O3g00PDS30Q1cQ1MQ2zO2S31g00P^S32!s<%!tF3O2S33Q1cQ2vQ2qO2!s$/S34!|8DT!|8/R!|8GRO2S35!|81T!|8+35!|8XR!|8;Q!|8ArQ34p+01SQ1?p+01[p+01Zp+01Yp+01Xp+01Wp+01UO6!wd$!|V]!t#$,1c!t',Q!|QIQ!|L%+01VO2S36O6S37Q!{U$Q1JO2S38!|X4!#8_&!|Z'!tB$,2m!s0$X!|a$Q1Y!vG$MO1!xN&K!{q1!xF$!w]%!x3&O2S39O4g01XiS3:O3Q3:!vr-000S3;O7!{P%G`S3<!#]D3!u^+!vT'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!v;5!vl-1{Q36O!#c^%HoS3=!tD3Q36!z^-g02JES3>!yf7VO4g02KRS3?!}p'L`S3@!uC:6rd_eofQ36!t^$!uy$Q1Z!#<V'!xf'Z!#4{&!vq,5!$,+$!t2%N6S3A!yE-+01X!~u%!{<%2|O1S3BQ!~['+01ZO2Q2~!sK,0Q!#yu&!sC&1w!sC,^g01eZS3C!sH0!s5'!#3Q%3D!sW&!#zp%c;S3E!sH1Fp+01\O2Q!s?'!sp%!}a%!#4/+y!sC/S3GO2Q32Q3!}O$[O2O2g01fhS3H!vp'!y'$Q2zQ3GQ2qQ37O6!#4A0!s$,!#4HCY!#4H-W!#4HFWO2S3I!#4H0!#`\+3I!#4HWW!#4H:!#`bA!#3o_\!z/'!#4~$!#3oSXO2O6Q!#3^H\!#3^'[!#3^$!~a&Q!~\~!~\/\!tI$Q1{!u5,YO2S3J!~i$Q!~d7J!xz/!~_9YO4Q!~Z&Q!~UEJ!tW$!~U<]!~U?Q!~P-]!uB$!}f+!~H1]!~H?]!~H3Q!~C-]O2Q!~40Q!}x%_!}x1]!}x?]O2S3K!}x/^!sU$!}s7KQ2q!z2K3JO6!~D?!z39]!z3+\!z3~!z3=!wo$\!z30ZO2S3L!z3=L!z3EZ!z3PL!w]%!z3;^!z3K^!uB$!z3:^!z3?^!z3?^!z3:`!z31^!z3?^O2S3M!z3/_!z3<M!z3OL!z3=!#9OC]!#9O-[!#9OF[O2S3N!#9O0!#pZ+3N!#9OW[!#9O:!#p`?!|\8_!|\+^!|\~!|\=`!tS$!|\0]O2S3O!|\=O!|\E]!|\PO!zZ%!|\;a!|\K!y+$_!|\:a!|\?a!|\?a!|\:c!|\1a!|\?aO2S3P!|\/b!|\<P!|\OO!|\?!y\~!y\1!w@$`!y\0^O2S3Q!y\=Q!y\E^!y\PQ!w-%!y\;b!y\Kb!uB$!y\:b!y\?b!y\?b!y\:d!y\1b!y\?bO2S3R!y\/c!y\<R!y\OQ!y\;!#78Ca!#78-_!#78F_O2S3S!#780!#~A+3S!#78W_!#78:!#~G@!|,~!|,/!z?%!|,0`O2!|&<!sK+aO2S3T!|7Ea!|7P!ya$d!|7<e!|7Ke!z?%!|79e!|7?e!|7?e!|7:g!|71e!|7?eO2S3U!|7/f!|7<U!|7OT!|7=!x9A!}q$V!x9Eb!x9PV!uc%!x9;f!x9Kf!y%%!x99f!x9?f!x9?f!x9:h!x91f!x9?fO2S3W!x9/g!x9<W!x9OV!x99!#5HCe!#5H-c!#5HFcO2S3X!#5H0!$28+3X!#5HWc!#5H:!$2>@!zb?dO2!z_Ee!z_O!t%+!}G$Y!xj%!zl;i!zlKi!xt%!zl9i!zl?i!zl?i!zl:k!zl1i!zl?iO2S3Z!zl/j!zl<Z!zlOY!zl;!wtAf!wtX!}&$[!uF%!wt;j!wtKj!xd%!wt9j!wt?j!wt?j!wt:l!wt1j!wt?jO2S3\!wt/k!wt<\!wtO[!wt7!#3`Ci!#3`-g!#3`FgO2S3]!#3`0!$<G+3]!#3`Wg!#3`:!$<M@!zE?h!zEX!|[$^!xC%!zE;m!zEKm!xM%!zE9m!zE?m!zE?m!zE:o!zE1m!zE?mO2S3_!zE/n!zE<_!zEO^!zE9!wJO!|1$`!tt%!wJ;n!wJKn!x:%!wJ9n!wJ?n!wJ?n!wJ9!{U$!wJ-n!wJ?nO2S3a!wJ/o!wJ<a!wJO`!wJ5!~gDm!~g/k!~gGkO2S3b!~g1!$E]+3b!~gXk!~g;!$Ec@!ysMlO2!w0%!yp:21!ypJ2!wx&!yp821!yp>!sC$!yp;!sC$!yp73!yp021!yp>21O2S3c!yp-22!yp<c!ypN!vd+mO2!yz7!vo82!voK2!|O%!vo92!vo?2!vo?2!vo:4!vo12!vo?2O2S3d!vo/3!vo<d!voWn!vo5!}iC!zh$!}i+o!}iGoO2S3e!}i021!}i,e!}iXo!}i;!$M{@!y@64!y@K5!wH%!y@95!y@?5!y@?5!y@:7!y@15!y@?5O2S3f!y@/6!y@<f!y@V!~W$!y@2fI!$##`26!wH'!vw$4!tbT2!$##:!$=9'!t3$+025!t&T3O2O6S3g!t,17Q1_Q2t!s+$uQ2v!s%$w!wR$x!wU/8O2O3!$<E%3!#N~%!$<@9!s[,7O2S3h!sS+!$<D6!z//7!|_$!x{+3h!xl&!$;o&3gO2!~7P6!~7-24!~7F24O2S3i!~716!~7,i!~7W24!~7:23!#sy@!xc/8!v?$!xcT5!yg5!x`K;!x`-!tES6!z&%j!y>J:O2S3k!y>L:!y>2k!y>3j!y>1fy!vd':p+029!uET7!uE%l!#x4%!vl-p!$GY-f1fSg00NcS3m!y#$J!s+$jf0Q1DO2i231z!vo$3g00O]S3nQ30Q!$DQ$2|Q2~O2S3op,5fk_ofg00RFS3p!$D[$qg00SYS3rO2!%41$Q1bQ3oO1S3sQ1b!s['Q!sV$1S3tO2S3u!sK$r!sh%vg00TkS3wQ11Q10!v^$bQ1jg00UPS3xQ3qQ3ug00V2S3y!sK$!s%%0!s%%g00VXS3z!s\$!s%%Bg00W8S3{Q3oQ3sg00W[S3|!t+$sO2!tc0Q3tQ!sA&!tj$}OBQ3r!to'!sA&!t}+O<p,4HfkEO4S3~Q3vQ3n!#8x$!v=-X5S40O1!ur12S41!sP4YHS42!sP63!sP4Z[S44!sP65!#:j&ip,5cr_ofQ40!sA%6!sA62!sA%7!sA64!sA%8!sA'!$[e$!sz-!sl2!s5;!th'9!so+!t20!s]C:!uq%!|G$2p,5lv!tN-!s3&!u<&;!s84<!s8+!su'=!sr%!sP,4!so6>!s]4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4G!#6g%j!{R/!wG$1S4H!yi%4I!sI62!sI%J!sI&K!sI64!sI%L!sI&MQ1_Q!xC%!x-%!wq%!w-%!vU%!w}'!sm%!vX,O1S4N!s;0!tM&OO2S4PQ!s-%Q!sH/!}f&4RO2S4S!~9+!vf0O1S4T!sc&UQ!sQ%VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_g00[nS4`Q41Q4GQ4IQ4^Q!~h4Q3x!vz0Q4H!}N&4H!~+7}O<Q4`Q43Q4FQ4KQ4]!szB2O1Q4J!sz'J!sz?5Q4EQ4MQ4\!szB4O1Q4L!sz'L!sz?6Q4D!s+$[g00\WS4a!s4$6Q3|p-0Q46O2Q1X!s1%Q46O3eO3!s_$7Q4C!s+$ZQ4a!s/$7!sZ'7!sZ,7Q47!sZ,8Q4B!s+$Y!sZ$8Q48!sZ'8!sZ,8Q48!sZ,9Q4A!s+$Xg00]=S4bQ49O1!sB$:Q4@!s+$WQ4bQ4:!s=&=Q4?Q4SQ4V!vF8Q4<Q4QQ!#7v6Q!#7q0Q3{Q4;Q4P!sSJ!{_0Q4N!wH'NO2!{e0Q4O!sA'!{#$cOB!sF4!s;0!w}$4R!s['!{T$dO<!uU:>Q4U!u$T!yJ$T!t0'T!u$6!t`84dO<O6!s$3p,4HresO4S4eQ!|y$][S4f!~@4g!#8W$!uH&hQ!sI$!#9[,1S4i!sI&!#47$jQ4f!#=y$4k!s?'sO2S4lQ!t,-!#3~&m!t,'NO2S4n!t,/!sI'o!sI'HO2S4p!sl0!#3m%q!sI'TO2S4r!sI0!#4z%s!sI'!x=$t!t70!sl&u!sI'LO2S4v!u>$rO1!s<&!#?z+4w!sA$!sZ$x!sD-1!sD%y!t&0!tM&z!t&'JO2S4{g00b0S4|!%OE'4}!so'D!#Aa%i!s?$!s1'!vy$~!#Rl$!%[`%50g00_OS51Q!%My%mO1S52O2S53Q1z!s^$}O2S54!sl&52O2!s?'|Q1}!s7$S55O2!sy'6!s/'7!tG'!sg$8g00a0S59g00aLS5:!sc%f1O3pB0000i242HapB0124S5;Q58Q59!tD'5O2S5<!u2+!sI$=Q!u,&~O2S5>Q!tr+1~!tr+20!tg,?!s/'@!t&&!tR%1~!tR,!tL'A!tL020O2S5B!tL1CQ!vS,lO1S5DO2S5E!tT,5D!vH3!sH$F!t_,G!s/'H!t_05D!t_5I!v,1FO2S5J!t_1KQ4|Q!%S`%7O1S5LO2S5M!v2'{!xw+5L!y&,sQ1{!s7$S5NO2S5O!y51Pp,5HBf63!#CT,2BfO2S5QQ1z!#P&$!wc%RO2S5SQ1_Q5QQ5R!sT$J!zI$f0!s9%f7Q3|g00cAS5Tg00cg!y4'O2Q54eS5UO1S5VQ5Gf:Q!s3%WQ5?f=!s3&XQ56p,3HbEp+02LO1!td$z!td,!s6&39!tb$Q1_!#[f0!#Kx%!#[f2Q1_g00dH!#XB%!#Nk-!sT5!$v4$0ec!$6A$mE!sD04!sD%fl!#Np$!$o0$!sF1j!#J[$h!$$`3!%Xm%!sQ'2g00iP!#O50S5YQ10Q1Sg00jcS5ZO1Q1>Q5ZO1g00kOS5[Q10f1O2S5\g00kmS5]Q1!%fU$o9S5^g00loS5_!s;'mZS5`g00n9S5aQ5ag00nYS5bg00o]S5cQ10g01D4S5d!s1%1RS5e!tS$!xd$fg010HS5g!s9$IO2O3g010kS5hQ5fO4g0125S5iO7g0137Q!tH&Q5bO2S5jg013Yf0f2Q3|Q1YQ1VO2Q1XQ1Yg014Kf0f2O2Q1VO3dg0157!t4$if1O3O4S5ki254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!|c$8!sr$jQ1Bf!u0%f!#31$128!#Ql$1i297__arith!sf$9i2:!z;$B212:i2;7__sat70!s7$;i2<!s7%68!s7$<i2=!s7&6!s7$=i2>2H!~1%>i2?1H!s1$?f1f0O2n20010!s#$!#X[$000i2@1a!sb$@i2A!ss&4!s7$Ai2B!s7&5!s7$B!t2'C!s=&7!s7$C!tZ'D!s=&9!s7$D!u&'E!u;&1!s7$Ei2F5cstr!sL%Fi2G!s5$!uH%Gi2H!s5$!t%%Hi2I!s5$!uU%Ii2J!s5$!t^%Ji2K!s5$!t~%Ki2L!s5$3!s5$Li2M!s5$2!s5$Mi2N!s5$!tU%Ni2O!s5$!vy%Oi2P4cstr!s4$Pi2Q5Hres!sC%Qi2R5HfkE!s5%RQ1CQ19Q38O2S5lg02RnS5mO6Q!#W@/@!#]x%:!xZ%4!#WC$p+024Q5lQ5mO6O?!#\v0!#Y8%!#XZ%!#\E-fX!sJ';!sO$!#Y\S8O2O6!s}2!#3>-f0f7p+020O1O;g00MmS5nQ1jQ39!%ey%!{0$!%^0$O2O2!uc$YQ1V!s+$Yp-0f0!#a_8<!#a_-:!#a_F:O2S5oO2O3S5p!so-!#ab'5oO2S5q!#aeU:!#ae:!%cz05r!#ah0!t0$1g00OAS5sQ!%qQ'!uqB=!uq8!uJ/=Q!u=3S5tO2Q!tO9!yT%1Vp+021O6!w6F9!w6G9O2S5u!#eo0!w3-u!#eo6!tH$5t!unF;!tQG;O2S5v!tQ1=!tQ,v!tQ5f0!tD3?!tD/<!tDG<O2S5w!tD1?!tD,w!tD,!t70@!t7/=!t72bQ1cQ1;f1O2O1!tC7=O2S5x!tC1!%i^+5xO2f1O4!w&+!u[2A!tJ/?!u[G?O2S5y!t>1A!t>,y!vy9!sP'B!t>?!ub'4!ub;@O2S5z!tJ1C!tJ,zO2f4!ub%!sz45!sz;AO2S5{!sz1!%jk+5{O2f5O4!v\9E!uD/C!v\GCO2S5|O2S5}!t?/E!t?,|!v_9!uD17!uD$!sj1G!sj+!t<+DO2O2f8O4Q!#eo$4eQ4_Q4f!sl&!|4$~!#OS-5~O1S60O2Q4gQ4hQ4iQ!#R:$1c!sy&JO2S61!sZ/61O1O2Q4kQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4tQ4uQ!#Pk,4wQ4xQ4yQ4zQ4{Q4}Q50Q53Q57Q5;Q5=Q5>Q5@Q5AQ5CQ5EQ5HQ5IQ5KQ5MQ!#IY,!#I42i!v?'!tx$^O2O1!#IC+Q5VQ5GQ5WQ5?Q!#Hh1]O1Q!#F$&Q!#E{-Q5\Q!#Eg+lKS62!#D@+`Q5a!s%$bQ5^!s=9cQ10Q!#EB%iO2S63Q!#E>%Q5iO7S64g012US65Q5aO1Q64O8Q5jQ5kpB212!#@#$!#@<$7!#D30if0!#M'&f1!#N`&!#D<+!u~-fO2O1fKO!#@G$!#A^$:!s+$;!s+$<!s+$=!#Cl$!#CgB!sR$@!s+$A!s+$!#CL%!s+$C!sv-D!t0-Ei2S6cstr1!#Ad$Si2T!s6%!sv%T!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!xz+!{l'EO2O2S66eQ66g015V!~$6I!~$/G!~$GGO2S67!#3>0I!}9+67O2S68!~$1f:g0160S69!sY,H!tG/F!#5g9:!#4k:FO2S6:O2O3S6;!s{-!tV,:O2S6<f:O4S6=O2g016KS6>!uj%!tN6f6Q1!#jW%!s@&CQ19f0O2S6?!#Uv$6!#:r+!tp'!vW-!}'$!uj$+02Ef1Q69Q1[!sx%Q1!#Fl%f1O2S6@!sv&@Q1D!sZ$1S6AQ59Q5s!uu/!t'&H!t'%!s@$!tm3!xO$B!su&!%NC'f0!tX&B0123f!vV-HO2S6Cg018Q!t%'6!s|/!ti/!vh'C!ss%!#6I8?O2S6D!#5m/D!#5m$!#6F-!#5y~!#5y/g019mS6E!#X{'6F!wK$!ym$5LQ1iO3O1!y}'{Q1Bg01:NS6GQ5Lg01:kS6H!sc'O2Q5N!$#H$1000S6Ig01;HS6J!sH%Q3|Q5Tg01;oO2S6K!#\2%5LO2eO3S6LQ1_Q5OQ1zQ5N!sx&S6Mg01<US6Ng01=1S6O!tz,PeS6QQ6PQ6E!#ab'6R!u7,1q!u7$S6S!u:,DQ1BQ6GQ1qQ6H!s\,TO2Q1t!u3/UQ6J!sF%Q!ty+1q!ty&VQ1_Q4~!s=$t!s=$O2S6WQ6NQ6O!s|,XeS6YQ6X!#:$8!{S4PO2S6Z!yh&Z!{S+!#\U'5!{Z$8f>f0!#7r$012@S6[Q58Q5JpB1!s5$\f?!#\E$6]Q5Gf!#_f$8fC!s[1^!s[$B!s['_fD!s[&`Q5?f;!s[&H!s[1a!s[$<!s['bfI!s[&cQ56fsp+02lO1!$9r237!$9r6!#<C'm!#<C+!s%>KQ5Zg01>ES6dg01?1S6e!#ZW$?ZS6f!s1%@CS6gQ!s%=g01@bS6hO!&5o$6i!s,%j!s,%kO1S6lO1S6mO1O2S6nQ!t2$Q!t,$Q6lO2S6o!s:1kO2S6p!s:1jO2!s71iO2!s1'gQ!tL$2O3O3O3S6qO3O3g01AAS6rO2!u^%Q6d!sg1mO2S6s!s:'p!s='h!#7w$tO3Q!sc%!#?{$O3O3!#^|+1AmS6u!sV$!s+,g01BKS6vQ10O1f:!sA/Q!#_Q$9O2f:!s2&:O2O4!s4+5O2O4O4f2Q!s}4!sH&8!sb$!t+&!s`$!s28O4f1!sj6!sp/7O2f3!sd0!s>%4!t`&!sX&!u>+!sD%6!tp&!t:0S6w!#C%&Q!#B|9!s=9g01FES6x!#CW[!~i$yg01E;S6zQ63!#C\%O6Q!#CV&!smAfQ6zQ!#c-%2X6!ui$yQ!#c4%!&CR'4!&Bn,6{!{I%O2O3!sO46!sB'S6|O!t[+8S6}!t^+!#F=V!#F2%!t;%EQ18!t1%~!t/&!t&Bg01BiS70!w+V!t@+4Q1kO1S7!uS%72!t^-!&AK%2S7!ug'!s{A73g01CMS74!w?%Q72!sq'GO2S75O3S76!vZ'!uSFDW!uPV!tH24Q!uQ'7O!w3/FO2S78!uNH5fQ5hQ72!u0K!xaB|Q!{7/!sr`78Q5hg01EbS79!ty'!|O%QO2O3S7:!t5g!sy&nO!y4$!vT,!u}`~Q6zQ!u+%77Q75O!v0h63Q74!{E0!~5&2!t+4!#4K8!|\W7:!v6$!|4K!tp$!#Q]&O7O6O8!s$,S7;!s/%!#Qa@i2U4__x!#?L$Ui2V4__x!$E=$Vi2W4__x!#i=$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x!sz%Zi2[4__x8!s4$[i2\4__x9!s4$\i2]5__x1!#cd$]Q1!#?`?6Sg01FiS7!#};%!#Dw$f1!#Dv'f:O2f9!#Di,7=!#Sv%7!#\P%jf7f3O2Q1zf3Q1Bf7!sU$2O2Q!#ic$1Bf8f7O2f5O2Q1jf3f8!sD$!t8%<!#g^%jf7Q1Of5!{v%!#U&$nf8!sN+=Q1Of;f!&FP%zQ1if;!tO'Q1Of9!s_$f:!tW%:!tR%Q7<!#{_-!s+AS7>!sA8128!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0Q6TQ1t!#N/'36O2!#R,+jO2O1!#De-Q1{!&UK%CQ19f_O2Q1DfCfZf]fnp+02_p+02gp+02kfbp,3HA0O!#Vl$!#Wv%i2^3Hcl!s3$^!s+$!#Vy$Di2_2z!#ue$_!s+$!#WE$C!s8-!#Wc$!#Wo$_i2`2H!z9%`i2a2H!zS%a!#Xa11!#Xa2!#Im5NO2S7!#S:%7?!#Im'ei2b2H!#sk$bi2c2H!#sh$ci2d2H!#ZD$di2e2H!#X|$e!s+$>!s+$?!s+$!#YpM!s+$!#YVqi2f2Hx!s2$fQ6NO4g01GFQ1TQ6@O2S7@e!#Jx%fi2g1x!s1$gO6Q69Q6;Q6=f2Q!#W#-Q6<f:f1!#Vu'Q68Q!#Vi/!s7$!#Ty&!#VS+!#V%$!#T<7>O2S7A!#T<-7A!#T<~!#T<AQ6FQ6IQ6LQ6MQ!#R8%RQ6UQ6VQ6WQ!#PYNOO2S7!#X7%7B!#PY96[Q6\Q!#P5,6^Q6_Q!#Oi,6aQ6bQ!#OE$r!|e$!#OE56!#OE?lO!#OEJ!#Le,sQ6q!#LD'!sB2!#NT'oQ6tO3!#Lk=Q!#IiE!#FrC!#<3W6!#<3T!#Cr$6Q6~!#Hb+7!#H_e75!#>l2!#=+H!#<|$!#<t$!#<l$!#<d$!#<\$!#<T$!#<L$!#<D$!#<;G7=!zg'Bf6f8O2S7C!$/0$zf2Q1BQ7Cf7!#;b%!#<2$9O2Q!#9m~!#9m$5!#9m-i!#9mA^!#9m&]f_fmp+02^p+02fp+02jfa!#9m6!s+$!#9f/!s+$!#9`G!#9Z$!#9T[MO2S7!$<`%7D!#9T+!sW$b!s+$c!s+$d!s+$!#9<~!#9<WQ6NO4Q!#8{,!#8v&O4O4O4i2h2Hz!sQ$hi2i2Hu!sF$ii2j3Hrl!s3$j!vU?012?i2k3Hb!$BA$k!sSC!s+$0!sL+1!sL,12g000i2l3HB!vT%lp,2hbp!$%n$i2m4Hbfs!s@$mi2n6Henvs!$79$ni2o2_!$5O$oi2p5Henv!t@%p!t:'11!xd8?i2q3_H!#GJ$q!s+$^!tm7!uh1r3_H!#H3$r!sSEs3_H!wE%s!sSEt3_H!$9A$t!sSEu3_!$8H%u!sSC!v:%!syEv4Henv!s4$v!vYC!w6'w!wR$E!sj%w!t2?!w7%x3Lcs!sS$xi2y3Lck!s3$y!z$Ez3Lc!{&%z!~+B?i2{3Lcw!sS${i2|5Lcsep!s5$|!t7E}6Labove!s6$}!sVE~5Lmono!s5$~!sUD306Ltran!u{$30!sVE15Lref!}G$31!sUE24Lloc!sT$2!sTE34Lpo!v8$33!sTE45Lpush!sU$4!yfD354Lown!sT$5!sTE65Lperm!sU$6!sUE75Ls!xC&37!sUE84Lst!z&$38!sTE93Lmi!sS$9!{9D3:3HA!v2%:i3;3LRT!s3$;!vnE<3LOW!sS$<!tbE=5USP16!sU$=!sUE>3SPH!sS$>!sSE?2LO!sR$?!sRE@3LOS!sS$@!sS'!#6^;3A2Hb!sR$Af0O1Q1\g01HTp,2hbf0!#T0%!$<K$g00>`S7EO3!$?Q%7E!$<^-2:Q!&z72!t_$1Q!$=6If!$:C'!&|n+!&|J'=Q!&|=4!t>:f4Q7Ef!$Nu$!#ur&!&M&79!&JH78!$?^-f0!#;3,f0O6pB213A!vO,i3B1si3C1ei3D1n!yb$13B01021113C1113D!s[$BQ1U!'5v$O3!#4h$li3E2MU!ss$Ei3F4STKf!s4$Fi3G4Hi!#89$3Gi3H3ac!#39$Hi3I1g!s1$Ii3J2m'!s2$Ji3K1!}Q%Ki3L2!'1G$3Li3M3Σ!sJ%Mi3N3lv!#5-$Ni3O3cr!s3%Oo").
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
  ltac2:(KReplay.run1z (kr_t_PGz_readAK ()) [] "#%lOp%1p%2p%3p%4p%5p%6p'2p'3g0028S10g002[S11g0039S12Q!s%1g003^S13O1O1S14O1S15O1S16!s7%7O1S18O1S19g004CS1:Q10Q11Q15!sH%;O1pB1000g007mg0099S1<g009YS1=g0000S1>Q1>O2S1?g00:9S1@Q!s9$g00J`S1Ag017gS1BQ18p,2spO2S1Cg00<CS1D!t|2<aS1E!tL$S1FO1S1GO1!tX%HO1S1IO2S1JQ1CO4g00=FS1KQ1?O1S1LO3S1Mp,2mEf0O3g03`hg00GES1N!s<%1!s<$=1Q1Nf2O2g02G`S1OQ!sF$Stp,3ptrp,2DSp,2ISp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'2sE!tQ$!sy&g00:Y!t=52g0O!wh$Pg01[Pg004e!sL3O3S1Q!sQ%2S1ROBg02Ho!sL3Q1RO4S1Sg02L`!uS:6rd_eofQ1R!tn$O7S1Tg01h?g00E`S1Ug00NGS1VQ!wj1!s%^E!s%:!sA>!s%5!{1$!y$%WO1S1X!s6'!s$oS1Yp,2loO2S1ZQ1UQ1V!s6$Q1JO2S1[!s9%g00;fS1\Q1C!vC$6O1S1]O2g01i`S1^O2S1_Q!vh$=fS1`!{y%baS1a!sY$]O2S1bg00AWS1cO3S1d!t#%Q!|B$dLp,2RTp,2ΣO2S1eg01k2O2!th+f!sT'\!s9$g01lCO2!tr&gg00`7S1hQ1\Q1P!x41W!ua+2g00`SS1i!sG'!#31%j!s6$!wl23!vB1kO2S1lO2S1mO2S1nO2S1!tg$!~@$qO2S1rO2!ts$ZQ1rg006RS1sQ1cg01@bS1t!uR$!z>$f8!{<%6f0!sT%!s]$[Q1qQ!sX$Q!sS0<!sS-!sJ%UQ1_Q1p!sS7@!sS-!sJ%UQ1dQ1o!sS7D!sS-!sJ%UQ1fQ1n!sS7H!sS-!sJ%UQ1gQ1m!sS7L!sS-gQ1mp,5Hlawsg023X!#433Cl!#4-+envp,5framep,6clientO8!yo$24j!sa83envO5S1u!sL%6?!sL@v!sL%7P!tR@O5S1w!sP%8g!ss:4S1x!sI%:9!uJKO7S1y!s[%;P!s[CO6S1z!sS%<b!uK@{!sL%>3!sL<!tO+6S1|!sT%?L!sQ&!sK$!sE&3S1}!sE%@d!sE9~!sE%B=!sE820!sE%CU!sE91!sE%Dn!vMB!xi'6S22g02FF!uPD!sZ,7S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?!{87Q!{8-uQ2?!{e$vQ2>!sS7U!sS-!sJ%UQ1wQ2=!sS7Y!sS-!sJ%UQ1xQ2<!sS7]!sS-!sJ%UQ1yQ2;!sS7a!sS-!sJ%UQ1zQ2:!sS7e!sS-!sJ%UQ1{Q29!sS7i!sS-!sJ%UQ1|Q28!sS7m!sS-!sJ%UQ1}Q27!sS7q!sS-!sJ%UQ1~Q26!sS7u!sS-!sJ%UQ20Q25!sS7y!sS,!sJ&UQ21Q24!sS7}!sS-!sJ%UQ22Q23!sS6p+01B!sV-2Q23p,5HenvEg01WVS2@!{TB7cl_livep,9cl_!{5$s!#;W+p,1c!t8%,2mEg01Z?!#@r4!#Bj4Q1RO6S2Ap,2spp,2tp!#<<$@Q1U!tG'!t#/Q!sQ57S2B!wH$`Q19!s>$g01SgS2CQ18g02OAO2O3S2D!~4%PSS2EQ1=!tl%!#GO$2FQ2Fg02Q4Q1?Q!#GU&!#DL'1\2S2G!sW+f0O3O1g01]fS2H!s=14g00^@!#>f/2IO3i202pnpB0120Q2AO3S2J!t]%QKS2KQ1?!v~/1cO1Q2IO3S2L!xC$KQ1=!#@;$0NS2MO2S2N!wM11cO1g00Q5!tI1OO3S2Pg00PDS2Qg00J@S2RQ1?Q2IO2S2Sg00P^S2TQ!s<$!tS3O2S2UQ2RQ2FQ2AO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\!z8:G!z8-BQ2\!uK$DQ2[!sV:K!sV-!sM%UQ2JQ2Z!sV:O!sV-!sM%UQ2LQ2Y!sV:S!sV-!sM%UQ2PQ2X!sV:W!sV-PQ2Xp,5Hheap!zZCfAO8Q2E!yk$?Q1VQ2H!yq%f0O3S2]!#Dh&2^i212iv!y7$1S2_g05[l!|N'!zD$!yL&`O3fc!tE1p+01[!tJ'Q!{\$Q1\Q1Cg01TMQ1HO1S2aO2S2bO2S2c!tm-Bg00NcQ1>Q2b!tg$!#H#'f0O2Q1Vf0Q1CO2O2i221z!tm$2g00O]S2d!vM$Vg00I`S2eQ2SO1S2fQ1\Q2eQ2UO1S2g!s1$VO1S2hO2S2iO2S2jg00TkS2kQ2M!tI$QQ2e!sp%UPS2lQ2SQ2fg00W[S2m!sH$fO2S2nQ2WQ2ig00V2S2oQ2M!s%&!vp$!|,%VXS2p!tC$!s%$1\g00W8S2qQ2UQ2gQ!sv&gO2Q2VQ2h!s7'hO2OBO<S2rf1O4Q2jQ2d!tg$!|#$2NQ2OO2S2sp,5fk_ofg00RFS2t!|1%ug00SYS2v!vR$!ux'sO1S2wQ2e!s['Q!sV$1S2xO2S2y!sK$v!sh%zQ!v,4Q2lQ2uQ2yQ!ub7Q!u]1Q2qQ2sQ2w!uG'wO2!tE0Q2x!sA'!tL${OBQ2v!tQ'!sA'!t_'O<p,4HfkEO4S2|Q2zQ2d!|2$Q!uw-X5S2}O1!uT12S2~!sP4YHS30!sP531!sP4Z[S32!sP63!zY%Q1cp,5cr!sA$}!sA%4!sA530!sA%5!sA62!sA%6!sA'\Q1\!sz0!sl2!s5;!th'7!so+!t20!s]C8!uq%!yw$Tp,5lv!tN-!s3%!u<'9!s84:!sW,!su&;!sr%!sP,2!so6<!s]4=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3E!#PD%V!{40}!{4$3F!yi%3G!sI5!tH$1S3H!sI&I!sI62!sI%J!sI&KQ1UQ!xC%!x-%!wq%!w-%!vU%!w}'!sm%!vX,O1S3L!s;/!tM'MO2S3NQ!s-%O!s]0!}H%3PO2S3Q!}s+!vf0O1S3R!sc&SQ!sQ%TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]g00[nS3^Q2~Q3EQ3GQ3\!~O8!vz0Q3F!}N&3F!~+7{O<Q3^Q31Q3DQ3IQ3[!szA30O1Q3H!sz'H!sz?3Q3CQ3KQ3Z!szB2O1Q3J!sz'J!sz?4Q3B!s+$Yg00\WS3_!s4$4Q2mp-0Q34O2Q1`!s1%Q34O3eO3!s_$5Q3A!s+$XQ3_!s/$5!sZ'5!sZ,5Q35!sZ,6Q3@!s+$W!sZ$6Q36!sZ'6!sZ,6Q36!sZ,7Q3?!s+$Vg00]=S3`Q37O1!sB$8Q3>!s+$UQ3`Q38!s=&;Q3=Q3QQ3T!#7g83:Q3O!#7gJ39Q3N!sSJ!{_0Q3L!wH'L!wH$!{e,Q3M!sA'!{#$aOB!sF4!s;0!w}$3P!s['!{T$bO<!uU:<Q3S!u$S!yJ%R!t0'R!u$6!t`83bO<O6!s$3p,4HresO4S3cQ!|y$][S3d!~@4!u%$1c!uH&fQ!sI$!#9[,1S3g!sI&!#47$hQ3d!#@J$3i!s?'hO2S3j!s?$sO1S3k!s?'wO2S3lQ!tF/!#4?%m!tF'LO2S3n!tF0!sI&o!sI'FO2S3p!sl/!#4-&q!sI'RO2S3r!sI0!#5;%s!sI'!xV$t!t7/!sl'u!sI'JO2S3v!u>$vO1!u;'!#?u'3w!sA$SO1S3x!sD'fO2S3y!s}0!tH&z!s}'HO2S3{!sb$UO1S3|!sb'gO2S3}g00b0S3~!#eB'40!sG&1C!#Ap%c!s?$!s1'bO2S4!#oU%!s+%S42g00_OS43Q!#dA%XO1S44O2S45Q1h!s^$jO2S46!sl&44O2!s?'iQ1j!s7$S47O2!sy'8!s/'9!tG'!sg$:g00a0S4;g00aLS4<!sc%f1O3pB0000i232HapB0123S4=Q4:Q4;!tD'7O2S4>!u2+!sI$?Q!u,&kO2S4@Q!tr+1k!tr,l!tg,A!s/'B!t&&!tR%1k!tR,!tL'C!tL01lO2S4D!tL1EQ!vS,WO1S4FO2S4G!tT,4F!vH3!sH$H!t_,I!s/'J!t_04F!t_5K!v,1HO2S4L!t_1MQ3~!#j$&5O1S4NO2S4O!u:'P!xw+4N!y&,aQ1P!s7$S4PO2S4Q!y51Rp,5HBf6!#D_-2BfO2S4SQ1h!s3$!wc&TO2S4UQ1UQ4SQ4TQ!#Lk+Q2b!t?%2b!#Lm%f0!sK%f7Q2mg00cAS4Vg00cg!yF'O2Q46eS4!vx$XQ4If:Q!s3%YQ4Af=!s3&ZQ48!#5{&Kg00jcS4[O1g0062S4\Q!s3%1AmS4]!#LA$kOS4^Q1>f2O2f1g01BKS4_Q1>O1O4S4`g00kmS4a!s8$g00lKS4bg00loS4c!s;'mZS4dg00n9S4eQ4eg00nYS4fg00o9S4gQ!sQ&Q4dQ!sG$Q!sB%]S4h!tU$11RS4i!u,$3O2S4jg010kS4kg01EbS4lQ1>Q!sG&!#nW%2S4mg010HS4n!s>$IO2S4o!#Xs$125S4pO7S4qg012US4rQ4e!ur$BiS4s!t_7Q!tv9Q!tq$Q4jQ!t\$D4S4t!s7$mQ!tG%2aO2O3S4uO4Q4pO7!snBuQ4kQ4m!sS&O7O8g0137!sY,!yd$vg013Yf0f2!y$%>@S4wg00CmS4xO2Q1`Q4wg014Kf0f!y4$xO3dg0157!v'$cf1O3O4S4yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|w$7i284__x2!s4$!yp+Vf0Q1Af1!w:$O2S4z!{D%f1Q1\f2!v0$S4{!{K%4{f2O2!~C'!}S$7!s+$8f0Q1C!{x$p+01nO3i297__arith!t[$9i2:7__sat70!s7$:i2;!s7%68!s7$;i2<!s7&6!s7$<i2=2H!#3,$=i2>1H!s1$>f1f0O2n200100001012!s/$00i2?1a!sb$?i2@!ss&4!s7$@i2A!s7&5!s7$A!t2'B!s=&7!s7$B!tZ'C!s=&9!s7$C!u&'D!u;&1!s7$Di2E6cstr1!s6%Ei2F!s6%!u[%Fi2G5cstr!sl%Gi2H!s5$!uh%Hi2I!s5$!tI%Ii2J!s5$!uu%Ji2K!s5$!t~%Ki2L!s5$!uF%Li2M!s5$3!s5$Mi2N!s5$2!s5$Ni2O!s5$!te%Oi2P!s5$!td%Pi2Q4cstr!s4$Qi2R5Hres!sC%Ri2S5HfkE!s5%Si2T4Hbd!s4%TQ1BQ18Q2cO2g02RnO6g06`4Q1MQ1<!#d@02loQ1CO4Q2`O3S4|!#\p,1>g01GFS4}Q4|!#\-$Ug00DmS4~!#6[,f1O2S50Q1hf1!#6\%O1Q4}Q2`f1!#Pv$!sV'Q1J!|I$1hf2!sQ-;!#76$!s{03!sM%3!sx34O2g0160S51!s}05!sV%5!s}/Q!#]j$2jQ2rf7O4S52!s3$|Q2zQ3cQ3]Q3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3qQ3rQ3sQ3tQ3uQ!#BF,3wQ3xQ3yQ3zQ3{Q3|Q3}Q40Q42Q45Q49Q4=Q4?Q4@Q4BQ4CQ4EQ4GQ4JQ4KQ4MQ4OQ4Rg019mS53!#;M&!uL$`Q1>Q4NQ1cO3O1!s6&1PQ1\g01:NS54Q4Ng01:kS55!s`'O2Q4PO2O3!$2n&1;HS56!sE%Q2mQ4Vg01;oO2S57!#>V%4NO2eO3!wk$QQ1hQ4!sr'g01<US58g01=1S59!#=='5:eQ5:Q53!#C}&!u$,1]!u$$S5;!u',CQ1\Q54Q1]Q55!#DX'5<O2Q1b!t|,Q56!sC%Q!tj+1]!tj,1!s:$b!s:$O2Q58Q59!ss,=eQ5=!#>g'!#>B-!y9/U!y9%U!y9+!#>C'5Q4;Q4:f>f0f1O!#6z$?Q4:Q4LpB112?f?Q4WO1Q4If8!sR&C!sR4D!sR&D!sR&Af;!sR&H!sR4>!sR&I!sR&!#88'!s%/<Q4[g01>ES5>g01?1S5?!}L%?ZS5@!s1%@CS5AQ!s%21tO!$+q$5BO1S5CO1S5DO!}_$EQ!sk$Q!sf$Q5CO2S5F!s4'!s`&2O3O3g01AAS5GO2Q1KQ4[O1O3Q!#@`%Q4]!z`$!s+/!#@Q$f6!s<;^Q1>f6O2O4f6!s>'O4O4f2!st7!sT$5O2S5H!sU/!s2;O4f1!sm<3O2S5I!tR+4O2S5J!sr?Q!#B\%Q4b!#??8!s=8g01FES5K!#@yU!#B-$!{2$Lg01E;S5M!s<'cO2S5N!#@L&6Q!#B7%!#AsC5MQ4t!y:$2X6!xL$L!#CW,2!$39&!$7X&S5O!s,%P!xo%!sR'GO2S5QO3!tO'8!tO,!v;9!uw;!#D1V!tQ%FO2S5R!#CL/!s^Bmg01CMS5SQ4j!sX&S5T!v]1b!t^U5QQ5MQ!wS+!sra!uG%!#H6$jQ4oO3S5U!t$g!yN&YO2S5VQ4kQ5R!u#hNQ5S!wY'!yR$!yH%O2!w$+W!t/+!xsn5U!xh1!x6%O8!s$,Q4vQ4ypB212!#BU$!#Bj$6!#Gx$!#Gp$i2U4__x3!s4$Ui2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x!sd%XQ!#7>45;g01FiS5X!#:Y%1`Q1>f1!#;/'f6O2f5!#:z,!#Hz$3!#A2'f1!#:d$!sg16Q1cO3Q1Vf5Q1Af3!#Mw$5Y!#S2%Yf6!#T}&f8O!#l-&1Af6!sO&Zf7!t-%7f6!t-0!s+J!#JE'!s+$U!s+$V!s+$W!s+$Xf0Q5<Q1bQ1P!#C'$bQ1CfAf^p+028p+02@p+02Dp,3HA0O<!wL$!#Gz$:!s+$Ci2Y2z!#K1$Y!s+$;!s+$B!s8-!s\%!#In$Yi2Z2H!wP%Zi2[2H!wj%[!#J{<!s^$?!#>6/S!v4%S!#>6'ei2\2H!yA%\i2]2H!#Hm$]i2^2H!#Hj$^i2_2H!#Hg$_!s+$=!s+$>!s+$@!ts-<!u9-!uE%!#KM%!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$TQ58O4i2`2_!#N7$`i2a3Hxq!s3$a!vG=Q4}Q1Mf1O2e!sQ%i2b2!s]&bg068LQ1MQ4|O2ep+01ZO6p+01Yp+01XO>!$1A2!$$A%Q!$#t-O7f\!$$h4\!$$e$1LQ1J!s]$!t+$g015VS5[Q4\Q2FO1S5\Q5\g00EFS5]Q19Q19Q5]!};'!$2i7f2!t%$!ui$7!#S:%JO2S5^O2i2c2lo!uS$cO2i2d2tp!s4$dO2i2e1O!s3$eQ2AQ5[!t=I!$'$&!t>&5^!#Cg%c!s-&d!v$$!su$!slF!sS$!so2!#N\$51Q2BQ1[fC!#L>/2!$$e%!#L;~!#L;S!#HR71[!#H7&Q4XQ4IQ4YQ4AQ!#^y0!#E,%!#E5&`!#BaCq!#:k+q!#8QH!t:&4z!#Y/%Af2!#68%_!#X{DoO!#3&$!#4}-!~L%<!t+$=!s+$!#XD20!#4G2!s+$!#3D~!#3DQO4!s$&:p!$Eh'!z],!}m7O7g06aGQ1NQ1MQ2`!sH+]!sM%+01[g06b]Q1?Q2_Q1?g06@FS5`!sV$G!wL%f0O3S5aQ1AQ2]Q5a!#;s$0121Q1?!$:{$Q1>Q2^Q!s^21O3S5b!s^$H!s9,Q5!#PY,f0!yl'!$6^+!#X@'!wg$4O3!$6h%Q51g00MmS5cQ1V!#_3$1Af1!#_$$Q1J!#<k%C!s7&!#VS19!};~!};q!uV+LQ1AfKfL!uV3!s7$!}_=p-!vt+!s%+<Q4[Q5>!#P_&F!#Ph0BO2!s1&1tO2S5dO3S5eO3Q!#PaF!#PE%!#P%05Jf5Q5HO4f5!#O`15I!#NsE!#JP@Q4k!#M5,EQ14!#F[$S5f!#Gdgf!#Ie,!#Gj'3O1O2!#Ir%g!t5h!#Ig$f!#Igr5P!#I]'Q!#lH+DW!w0V!#l:$j!v&'mQ4jO3O3!u-$!uz'g02hH!sk7f7O6O7!#IoN!s+$U!s+$V!s+$Wi2f4__p!#k7$f!{?7Vf1!#b_$Vf4Q!#HO,5!#HO'7O2S5h!|d,4Q1Af5f4!#HF$ZO2f9!#9J,!#H:Tff!#|9$C!#F<$P!#f#&fRfSfQp+026p+02:!#H9%!#8|$!#::P1!#::~!#::fQ58O4!#8N1!#7n+2f1O4S5iO3S5j!#8^-Q5iO3Q5jO2O3ei2g3Hxy!uw$gi2h1!s1%hi2i1x!s1$i!v5%i2j1p!v:$12j!v:%12212!#`C&2`f2O6g06c=!#;>$O2eO8g06dQQ1N!#;N/O4g06eb!$SD0!$nrt4H!si$4H!sj$!#=G3^!yL%g0!#H-%6NQg06g4!t`52g0O4Q1Ug06hF!sE:g06iX!sB:O2g06jj!sD8!#JR$,3Hm0!s6$Q2mQ1:Q1QO1Q1RO2O8O3f0OHQ!$rE~!$rE/!v9&Q!$qR$69Y!$S#&AF!$OJ&!v_%_Q1M!#D,$,5Hart!s;$!sf%!xU$g06:kQ1JQ1CQ1LQ2IQ2O!}]&>!#Q3+0!#Q3$!$MM&g03TcQ1UQ!#p?'^O2O2S5kQ5cg03dmf1O1!s2%fBQ2If1O2!s5%gQQ2Of1!sj$hb!s2&!s$%Q!#o?~!#o?Z!#J&8!#r@+K!v8%K!$tml!s%Y7O1!s$uS5l!#B-@!#9g0!#B$1!#Aw$DO2!#B9,dO3!#Ar'!sU2EQ!#B65!#ks@!#B-$If4!#iy,!s2/2!s2-!#l\>4Q5J!sa24!#jhO!#g<V!#A{-6O2S5m!#Ay%n!#gJOQ5SQ5!$+E+!#eJ`t!vo$mQ5L!#@Y$!#e[$5lO2S5o!#fTgjQ4kQ5n!#DTl!#j9'!#l@C!#fV+!$1?[!w]R!vQ'!#Cr+!#CtTQ!|q0UQ1VQ5_!$#y$h!#OH+VQ1\f3!#zg$5l!#C{$2Q1Af4!$0;%!#D&%3O2Q5h!#fI%5!#eb%f6!sZ$!#Cq?!#Cw=f0Q1PQ1CfR!#5i$Qp+020p+024!#e%$!#Cd$!#C^$!#Cd~!#Cd~!#Cd;keO3i2k2H!#Bg$k!#Bm$g06<=!#<<,O3O8O<g02N6S5p!$mv,+01_O3!$6V$p,2hbQ4xO3S5qp,3HbEf0O1!wt$h!$>2,5r!s9'\!s9$p,4len0O2S5s!$>D$5tQ1U!$w<'!#X[/p!sY05S5!$}R$0dH!$p+%!$jJ-!sW56!sT%ec!#@w$mE!sD0!#B_$0fl!$pP-!sF1V!$cE$h=!#Bf9!uC+g00iP!#>Z&S5vO2S5wO2S5xO2Q1UQ5rQ5xQ5uf0!s1&1UQ5tQ5w!s:&!s1$1UQ5uQ5v!s:&uQ5vf1i2l3_H!#MP$li2m1C!s1$m!#^550!z;'012>i2n3_!$83%n!#^b>012>!s+$`!sL+1!sL5!$8I$o2Hb!sR$oQ5qQ5u!|z%S5yQ51Q!$tlk+01a!#iP3!$t<$!#^o?a!#^o$4wQ4\g06lAO1!zd%!$6@3BfQ5sO4g01XiS5zO3Q5zi2p2hbn0112p000!vl$S5{O7S5|!{%$!#GU~!#GU1a!#GU&S5}!tJ$S!s+$!%5D$2JE!#JQ;2KRO3S5!#qA$T!yh$y!s+$!}}2aO3S6!#u|$`Q4\Q2NO1S61Q2OQ2OO3S62!t?+Q1eQ1eO3S!$IG%!sV$1;O1S64g01eZ!$uE/65Q65O3S6!$f\'Ag01c;!sK17Q1cO2Q67O2S6!$e^'SQ2TQ2S!#]S$69O2S6:g01fh!$q<1I!s%$AQ2AO6S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2Q51!#pc5!z957Q2\f5!{I$DQ2[fD!s1$JQ2Zf@!s1$LQ2Yf<!s1$PQ2Xf8f7!#fd'4Q51Q5|Q6FfU!zv@!#fl&Q5{f4!#J}~!#J}qVQ1CQ1C!#HHC!#n-2^!#go$2S6G!#F1+!#@cE!#Ay+!#@&>!tA$Vf0f0O2!#>J$!#Ow$!#yU$!#mi~!#mi~!#mi9!v<$}Q5{f0O2Q58!$U],iO!zV$5}Q6Ef2Q51Q1SQ6Dp+01\!s?$~Q6C!#V+$!sC$TQ6Bp+01[!sC$yQ6Af!s?$60Q6@f1!s1$2Q6?Q2mQ61Q2O!|U$Q63Q6>!$b,%1e!s:&6Q6=!sN$4Q65!s:&8Q6<!{C~!{Cr68!{;Q!{1L!$3J&5N!#L&%!{<OQ1Af0Q1cO2!{D067!{D~!{D~!{DD51Q6:Q6;g02g]Q6:Q1VQ!%$t%f!$<[$6HO2S6I!$}X9SQ2fQ2nQ69Q6H!$}aK!s\'1tQ1c!{A'c!%$3$!{$~!{$sI!{$z!#73$t!{--!#7>OQ1\!{&&!{$-2f!{$~!{$~!{$CO4g06mK!#@U4A!#>e+!s$5i2q4Hclc!sj$qi2r4ART!v>%ri2s4Hgf!s4%si2t4KEE!tN%ti2u3F!$WG%ui2v5Henv!s5%vi2w6Hbelow!s6$wi2x3Hbd!vu$xi2y3Hcf!s3$y!#JQBi2z3Hcl!s3$z!sSE{5Hliv!$4f${!#K/>!sU%|3H!$2L%|!sSE}6HenvE!s6%}!#L4A>i2~3Lcw!sS$~i305Lcse!t:$30!u>D316Labo!u?%31!sVE25Lmono!sU$2!sUE36Ltrans!sV$3!sVE45Lref!wL$34!sUE54Lloc!sT$5!sTE64Lpo!v8%6!sTE75Lpush!sU$7!w{D384Lown!sT$8!sTE95Lperm!sU$9!sUE:5Ls!xC':!sUE;4Lstk!sT$;!sTE<3Lmi!sS$<!z&D3=3HA!v2%=i3>3LRT!s3$>!vnE?3LOW!sS$?!tbE@5USP16!sU$@!sUEA3SPH!sS$A!sSEB2LO!sR$B!sREC3LOS!sS$C!sS'1!v:<D4Hro!w=%Di3E3Her!s3$Ei3F3Hgf!s3$Fi3G3MI1!s3$Gi3H2WM!s2$Hi3I2MU!s2$Ii3J2m!sJ%Jo").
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
