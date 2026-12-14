(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzKeepA WalkA KitA
  RtCalleesA GzReadKitA GzLookKitA PGzlookA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzlookOkA () := KReplay.lz_vm "#&<8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sw:?!s<25State5Model00!s\K3Run6config00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9fdfs!s;$!t%i3Lib5RzCPS:mat_stable!t%m2FP4frm0C!w^+4Init5Logic3notI!s?72eq00I!yu=Z!vwk2Gz6GzDefs6g_size!{:>Z01!x<t4ASTA!yoK>!{V$!sE+=machine_state!z%v8entry_stC!~j@7Z_to_bv!wXwelf!zJjGzA8PGzlookA3GLKC;!s}k:!s}&OkA4Main5Paths9glA_facts!{H83and00C56Stdlib6ZArith6BinInt1Z2lt!sB<3add!ze@2!sa=pow!tB>e!s_=sub!xtA;bv_unsigned!zHt:USTACK_TOP!tq<6modulo!tJt6rt_sp!#7ou!uI%WIN!}ouRT_!t+$!|Jm6ImplMA6i!s,$!#8nl6ImageA5asegsI!#:plNodes4nod!#5ok3GzA<GzContractsA4obsF!~;29Datatypes4prod00I!#5kq4gzst!#;DpRead7gz_look!s~i4Spec5Monad1M!#6g~aths5glA_Q!v/l9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_sep!w=wlaw_perm!u3{own_write!u3|ush!xC{po!w:w?law_frame_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|xn!#<p35env_A!u7l;!t&-5owne!#H5,!#=t16option!#Oxj!#?B4TP_A!#?B+5Lists7ListDef6Forall00C4!#G2%!sF%4List2InK!#?z@1C!sF;3fst!sC=sn!#IOt7rt_live!u@74incl!#B>;3nat!#YUvrt!}5%!#Nu3Peano2le00!vA<6length!sF23Nat3ad!v[vcall_!#C;j3Lib5Frame3!#>xk3Lib3Mem7!#@y%!#[38or!#FOm5GzRel5fp_of!#\c76eq_sym!uWm6MStateC!#XU%_!#Rgs!t3-<!t$'_lit!#U[?3K!w28eq01!|{+9micromega;ZifyClasses7rew_iff!#Sp<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp!#Wy+5!sm$8!}D$Na!|k,!t6=7inj_addK!#8vwgz_fn0P!~;t:FRAMES_MAX!v@B9and_morph!viCeq_iff!u~~0V!#\0<mul!vCt5mcost!s}i4GzIA8IA_Calls>GIA_STATE_SIZEK!#9}?2!sEA1!z[>9is_nonneg!vX<>pow_po!sN'!#6B74True!#b-=:pow!t6'!y;59SatDivModCZ_mod!sP&!t?9!uS,:comparison!tI>7!sL%e!#?|<list02I!tf5:ZM!{-,!s|$!xL$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1I!sFA!u`76VarMap1t03!sD@1!sD@!w67!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A1!#L8C2!tZI5!w1F5!t~E7!y#<8B!sm&!sH6!|t-CZ!sT$Checker_sou!y\?bool!$$>-!sF81!t@A=!t@0!sR6!|L&4f!{7?!w5'!#z^s5g_how!s|s4LOOK!s{tGZIP!s{s8g_direct!vwts_ain!s|s6g_st!#cjm!xt,eof!t{tx_ha!#\zm!s}&3g_x!tyvnext!wuvwan!s}t4g_fd!xrwrr!tytZ_!~hu;Z_MEM_ERROR!t&s<Z_DATA!t'y;Z_BUF!t&%!#x1u_z!#8ot3s_zK!tyx1!$7&9x00!t?y3!v:l!#Qy-6msg!#_4k!#3A,b_data!~Dvou!#5>vjun!uzt7g_ag!#<4n!w~/3gz!#;8l!#au$7gzf_rel!t~x5gz!y}v=GZ!#WV,!v-r6gz_!#`[5!#Z{+opp!vJx7PO!#^A$!|Lsx_pos!#3Mxin_in!}Pwmode!}Pvstar!t}wpast!t}vlev!}On!s~&:g_strategy!u%vrese!w$wskip!s}week!~I=eqb!tBts_n!#:kvs_a!s}v7GZ_READ!s~s4zle!#Pvs4g_!#<em!#8\$8ou!#}L%!#3;vt!$5Ri3Lib4Step8rw_cells!u}r7gz_head!v|smsg_addr!t}spad0_14!s}r;GZ_OFF_STRM!u$szs!w#w9gz_field!y#s6gz_mem!t}vzsta!$?Vm!t#%<ivs_disjo!#@=n!$&^%gz_fp!$&^;!#dP4!sB%5False!#f$3!#u:-1!s{89!s_$_ind!sE87f_equ!$?~m!}a&gz_owne!tC98!u_%_rC!$fwM9cf!#Co$!tzj3GzA5WalkA8asta_p!#8\j!t#,3!szv:!$U~$_evt!#8\l!$/j%2MS!szm!$5H%mk!#\Qi1A6Shadow3SHB!$0P<shiftr!w<m!$ca'7GLK_TST!t%i6Common8PropExec7seg_rom!u/v9glk!$<h$!xKs5munch!s|tw!$Ixl3Lib4Exec3!|>m!y'0glk_wnz!{Ik!$16'@af!$I^&consts!#y0D6!|vlD_defs;ASTA_unpack!t%lZA_kit<ART_of_!yVn!t&,w!vV-!$=A8or!$swu=!$O_&tatic!t,t7in!#Jxm!$Hf-in_f!~}n!{'/!t%+_shad!#|sj!xY+;!xY'ni!$;Ht3ART!yU83a!$0#9!$+C51!#5sr<!|A$_weak!#Rqj!t',7outsid!$t[<7div_mod!#XR<div!sC<=mod_pos_boun!$UX<!$;C-2!uYm9LiaTuning9zify_done!$1%E7!#6wD!$1pF3!wrs6sub_fp!#:rkP6GzCall>disj_all_keeps!$V=6;!$Xt$_impl!uMs=!#N5&_from!vwF!#;<i!#hy18!u|'!t+x5!vy%!x%kA7GzKeepA9gzf!w}'!#PR6proj1!uHx6src!#qqn!t&0wr_api!t&ye!t&n3GzA:!$xD$KitA;pf_api_read!$V19x01!$wk~aths7glA_ts!#F{m!#Q>$=pin_!%;8r!t++>pin_!%;<sGzR?!wf%!xo+=same_pos!$pJm!%-a1v!$tbj!$d{1credi!$[rB;!$\a%_rev!wkm!$jp/>live_keep!vb%<!{7~ths1Z:glA_zparts!$Yhw9gz_callee0;!~xn!uD,<glA_mc!%>]$!vN~!vN&=glA!#_t$!$/?l!uH;mallK!$Id?!$Tt/3C:!ut{;!ta$odel_z!#92k5GzOps7gm!sC$!u3}9!{I$con!#W[v6GLK_M!#R`t8e_!v6&!u&u!#Y_$z!#MfsB!#uY&!%$h$port!%;2mCells4cell!$=Gj!s}35!#8NA8or!$i8&!#kO6!#8h$fl!slB3inj!sI68ZifyInst7Inj_Z_Z!$nwDa!$4}j!v#,:!x-%siz!#6J~!#6J%<glA_pm_!#d$q3Arr5u8ar!#zzr8gz_bytes!%#d<ap!$/Qs5g_msg!wT~!wT&6!wT%!#<1~!#<13!$,ak!t>$RtCalleesA@call_c!#?k%_Au!ytnMem5wr_at!szq8!yp$!s}l!#_c-rts!s{t9unwind_!#hAm!#t@%ac!#fot9rng_clas!v#u7rt_ce!#dbu8LIVE!$E+o!$F1/gz_p!$z4k!$~P-rt_after_fC!%a$X6ms!$-_l!#Mx39!#Mx'!t/m!%V5%;!$#5%!#vql!vv-<!}#&ok!}&n!|/,ALLOC_RAS!#76m!#8N+9glA_site!$r@,!%>+81!#ih@neg!#ih$!%08+!#At$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#n=C!$|A%4!#i5=3Pol!#n`n!$+t%6ret_pc!s~t;!s~%_even!%ns8if!%9O,7!%1;&MorphismsDiff_impl_subrelation!#iW6=!#iW%f!s,$!#y:;2!#?^~!#?^$>!zC$elf!$5d%!|Rj5D_kitA!#Lj'!sP$_nw!t-q8!s}%o!#Afm!#i`&>!u1+!#jim!$=V+!$EV%!#Jr$!$31;to_na!$=vr;ZSTREAM_PU!$4T<3max!#NN>@!%>F$_!tp%_eq!sp<8max_spec!vas!$E8%!#NU~!#NU5!x|%!#J,~!#J,+gzo!}Lo!#W:+3iv!$@2m!#[=12!t$m!#kq$?!#km+_true!u0v!#[C%2!#P_~!#P_,O!%V:lR8GzR!xC$:!$&:%_in!u=~!u=&9glA_in!u@oA:GzLookKitA;gk_u8!#XR$!#?oJ5!sOK7!%Br=8inj_succ!#Cx~te!|2t>!#v#'!|1r!t,%;!#O6%!#sql!#<Z-;u8arr!$#>2!#G103map!}T~!}T/z!#H^C!x,n!#NE/?!#u?+trans".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** malloc's two call sites in gz_look are allocation sites the unwinder knows. *)
Lemma glA_site1 : In GLK_M1 ALLOC_RAS.
Proof. unfold GLK_M1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma glA_site2 : In GLK_M2 ALLOC_RAS.
Proof. unfold GLK_M2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

(** A small malloc's charge (RT_iface's flat 2^27 up to 64512 bytes), the inflate state's among them. *)
Lemma glA_mc_small : forall n, n <= 64512 -> mcost n = 134217728.
Proof. intros n Hn. unfold mcost. destruct (Z.leb_spec n 64512); [reflexivity| lia]. Qed.
Lemma glA_mc_state : mcost GIA_STATE_SIZE = 134217728.
Proof. apply glA_mc_small. unfold GIA_STATE_SIZE. lia. Qed.

Definition glA_ret_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

Definition glA_memset_fc (RT : rt_sig) (entry : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d n : Z) (c : byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (bv_unsigned c) -> a2 = Z_to_bv 64 n ->
  0 <= d <= 2^47 -> 0 <= n < 2^40 -> checked_dst RT Σ m sp d n ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc entry m)))
    (ASTA RT Σ PMc (fun ms => exists m', glA_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc m' ms
                      /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                      /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d n m m'
                      /\ bytes_at asegs m' d (repeat c (Z.to_nat n)))).

(* ---- GzR.LookKit14's reset kit, at asegs ---- *)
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
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  g_size g <> 0 -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps asegs K m m' -> (forall iv, In iv (fp_of addr (noz g)) -> In iv K) ->
  gz_mem asegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp ni nxt start skip no how eof past rst ao K Hf (Hin & Hout & Huser & Hpath & Hmsg) Hs Hsrc HK HKi.
  destruct Hf as (Fi & Fo & _).
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (noz g)) -> n = Z.of_nat (length bs) ->
                u8arr asegs m (addr p) (gz_bytes bs) -> u8arr asegs m' (addr p) (gz_bytes bs)).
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
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [GzRFrame.gz_rel_hz] for a read handle whose pending input may stay ([s_ain] and [s_src] as [g]'s) and whose
    direct flag and stream may change (the stream's state at [g'] given before the writes, its blocks [g]'s). *)
Lemma rel_hd : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                      nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate asegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch (hz_iv addr g) m m' -> wmono asegs m m' ->
  rw_cells asegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells asegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  (s_ain (g_strm g') = 0 \/ (s_ain (g_strm g') = s_ain (g_strm g) /\ s_src (g_strm g') = s_src (g_strm g))) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> z_allocs dblocks iblocks g' = z_allocs dblocks iblocks g ->
  g_size g' = g_size g -> g_mode g' = GZ_READ -> g_mode g = GZ_READ ->
  gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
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
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
        apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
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
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)).
        apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz asegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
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
Hypothesis Hstk : 96 + RT_STACK <= stack_of FGz_look /\ 96 + stack_of FGz_avail <= stack_of FGz_look
                  /\ 96 + cstack_of CMalloc <= stack_of FGz_look /\ 96 + init2_stack <= stack_of FGz_look.
(** zlib 1.4: gz_look calls inflateReset (0xa438c) on a handle whose buffers exist.  Its stack budget, inside gz_look's 96-byte frame (1.4's frame is still 96), as plain PLook's [Hsr]; an
    instance takes [xs XAInflateReset], under GzStackA's [leafA]. *)
Variable reset_stack : Z.
Hypothesis Hsr : 96 + reset_stack <= stack_of FGz_look.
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
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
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
(** The instance laws, as in PGzgetcOkA: [law_A_keep], 8-aligned owned blocks, the owned blocks below the stack, the
    stream relations framed at [asegs], and the file behind the handle kept by a call that frames the client (plain
    PLook's [rd_frame]). *)
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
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
Hypothesis MEMSETA : glA_memset_fc RT e_asan_memset.
(** zlib 1.4: inflateReset(strm) by GzIA.IA_CallsReset's [ireset_specA] (plain PLook's [IRESET], ASan's call). *)
Hypothesis IRESETA : ireset_specA gops reset_stack addr zri i_tin i_tout iblocks env frame cl_live cl_frames RT nstep.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rpos := (GzReadContracts.rd_pos asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rlive := (GzReadContracts.rd_live asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

(** [GzLookKitA.gk_zcont] / [gk_model_z] with the continuation as gz_look on the new handle (1.4: it goes to the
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
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r)))
                    (fun r s' m' a0' => rpos g A r s' m' a0' /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - crL <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvL)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma glA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 96
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 96.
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
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) x4 (wz ((A + 64) ≫ 3 + SHB)) (wz SHB)
                            (wz ((A + 68) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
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
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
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
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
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
  destruct (stk_split asegs m2 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_AV2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz A)
                            a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) (wz (A + 144)) (wz ((A + 64) ≫ 3 + SHB)) (wz SHB)
                            (wz ((A + 68) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) x9 x10 s11 t3 t4 t5 t6)
                         F (wz GZ_AVAIL_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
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
  intros Σa PMa g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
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
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply glA_out_errno; lia]. }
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
  destruct (stk_split asegs m2 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv2a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
    (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR (wz GLK_IR) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                            (wz (A + 136)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 68)) x4
                            (wz ((A + 64) ≫ 3 + SHB)) (wz SHB) (wz ((A + 68) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz INFLATERESET_A) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gret gops (gi_reset gops i)) s (fun i' s' c' => implMA (mret (reset_of g1 i', 0)) s' glA_Q c') cf.
Proof using All.
  intros Σa PMa g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x8 x9 x10 cf Hfd Hms HA FR Henv HART Hfr
         Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hd1 Hj1 Hz1 Hfc FRSa SPa VSa CRa LVa LKa.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 Hcr1] & Hlv1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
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
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (usp + -96)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  (* ireset_specA's new premise (the stream apart from the inflate blocks), from Hzs_self: every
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
  assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact Hhead]. }
  pose proof (glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  assert (Hzs2' : rw_cells asegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')).
  { unfold GZ_OFF_STRM in Hzs2. exact Hzs2. }
  assert (Hzs2'' : rw_cells asegs m2 (A + 136) (zs_head ni 0 (i_tin i') no ao (i_tout i') p1' p2')) by exact Hzs2'.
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
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (owned (Some g1))) m2 m3).
  { eapply munch_weaken; [| exact MU3]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s' m2 m3 (owned (Some g1)) (wz (usp + -96)) tp lo Henv2a MUo WM3 MI3) as [Henv3 Hfr3].
  destruct (stk_split asegs m3 lo (usp + -96) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s' m3 (owned (Some g1)) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv3 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  pose proof (Lmono c s' s' m2 m3 sp (wz (usp + -96)) [] ERRNO_IV Hfr3 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr3.
  assert (Hmem2 : gz_mem asegs addr dblocks iblocks m2 g1 inp outp ni).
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
    (fc : bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 ra' : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                            x2 x3 x4 x5 (wz SHB) x7 x8 x9 x10 s11 t3 t4 t5 t6)
                         F (wz GLK_TST) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σa m ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 ->
  same_pos g g1 -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - (crL - crA) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvA <= length (rt_live RT Σ) + lvL)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  implMA (gz_look gops gfuel g1) s glA_Q cf.
Proof using All.
  intros Σa PMa g1 s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x7 x8 x9 x10 ra' cf Hfd Hms HA FR Henv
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
  ltac2:(KReplay.run1z_chk (kr_t_PGzlookOkA ()) [] "#2^$p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15O1S16O1S17O1S18O1S19Q!s%Ig002;Q!t>$2gS1:!t5$!t,$S1;O1Q19O2Q10Q11Q16O1O1g003LS1<p-0pB1000g004BS1=g0057f!sH%6Rf2!s/$7mf4!s/$9?S1>g009XS1?g00:2S1@g00:Pp,3ptrp,2DSp,2ISp,1gO4S1Ag00;gS1BO3S1CO1S1Dg00<ES1Ep,2RTp,2Σf5Q!su$=[S1Fg00>bS1Gp,2rap,2spp,2gpp,2tpfEfDfCp,2s0p,2s1g00@<S1HQ18p,4addrg00@b!t[;IO1S1JO2S1KfBfAf@f?f>f=f<p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f;f:f9f8f7f6g00B9S1Lp,2mEOSO2f4O5g00CPg00E:S1Mg00EUS1NQ1BQ!tQ%OQ1MQ1Ng00F1S1PQ1Jg00FNS1Q!yA-:!s%-!x>&RO1S1SO1S1T!yV%O1S1UO2g00FlS1VQ!sg&!sU&W!s6$!sk+;!sZ,XO2S1YO2S1ZQ!to$GIS1[Q!tN0!s%_:!s%:!sA>!s%%TO1S1\!tw'!s$oS1]p,2loO2S1^!wF$[!s6$g00GeS1_g00HBS1`!yf$2spO2S1a!v07!wU,bO1S1cO1S1d!s7%eO1S1fO2S1gO2S1h!t5%Q1PQ!sq&!~G$i!ww$HlS1jO2S1k!sL$?Q!|\$JHS1l!sT$iO2Q!|I%m!sm'_g00Jh!|J,O2S1ng00L@O2!uR+o!t@%!uR'M[O2S1pQ!t`%qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2!t9$OQ1wg00O5S1xg00PMS1yg00QdS1zp,5nstepg00S;S1{p,2Stg00TWS1|g00U7!}83O3S1}Q1@O2S1~g00VNg00Wf!s_$O1!}f54gopsp,5gfuel!}u$7S2!~R$Eg00Y9S21f7O:S22f0!tz%!u'$ZQ1vQ1xQ1yQ!tt,Q!to&Q1~Q!sj&Q21f;O:S23f0!s\'MQ1^Q1u!seK?O:S24f0!s\'MQ1hQ1t!seKCO:S25f0!s\'MQ1kQ1s!seKGO:S26f0!s\'MQ1mQ1r!seKKO:S27f0!s\'MQ1oQ1q!seKOO:S28f0!s\%p,5Hlawsg00Z_Q1y!sX$!xA+Cl!#7@%p,3envp,5framep,6clientO8!#4'$\;!sa83envO5S29!sL%]Z!sL@:!sL%_5!tR@O5S2;!sP%`V!ss:4S2<!sI%b2!uJKO7S2=!s[%cS!s[CO6S2>!sS%do!uK@?!sL%fJ!sL<!tO+6S2@!sT%gm!sQ&!sK$!sE&3S2A!sE%iO!sE9B!sE%k2!sE9C!sE%lT!sE9D!sE%n7!vMB!xi'6S2Eg00oY!uPD!sZ,7S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2R!{JKTO:f0Q29Q2RQ1MQ2:Q2Q!sbKX!sb%!sY%MQ2;Q2P!sbK\!sb%!sY%MQ2<Q2O!sbK`!sb%!sY%MQ2=Q2N!sbKd!sb%!sY%MQ2>Q2M!sbKh!sb%!sY%MQ2?Q2L!sbKl!sb%!sY%MQ2@Q2K!sbKp!sb%!sY%MQ2AQ2J!sbKt!sb%!sY%MQ2BQ2I!sbKx!sb%!sY%MQ2CQ2H!sbK|!sb%!sY%MQ2DQ2G!sbJp+01A!se%!s\%MQ2EQ2F!seNE!se%EQ2Fp,5HenvEg011=S2S!}jB7cl_livep,9cl_!}K$s!#?l+p,1c!t6$p,2mEg012Z!#=k47dblocksp,7i!s0%g0145S2TQ1}p,1gO2S2UO6S2Vp!#In%tp!#@b$@Q1M!tX'!t8/Q!sQ57S2WQ!#B+%9!s>$Q1HQ18g014WO2O3S2XQ1Mg0163S2YQ1|!tx%!#@+$2ZQ2Zg016TS2[Q1|Q1@!s?&\g016kS2]!s9%!#K6'17KS2^!sj+f0O3O1g017hS2_!s=14g018E!#CB/2`O3i202pnpB0120S2aQ2VO3S2b!ts%9^S2cQ2\!wH/1cO1Q2`O3S2d!xt$c!tx%g01:7S2eO2S2f!wo11c!tc$:V!tL1gO3S2hg01<1S2ig01<KS2jQ2\Q2`O2S2kg01<kS2lQ!s<$!tS3O2S2m!sA$ZQ2VO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2t!ziNJ!zi%WQ2t!uZ$XQ2s!seNN!se%!s\%MQ2bQ2r!seNR!se%!s\%MQ2dQ2q!seNV!se%!s\%MQ2hQ2p!seNZ!se%hQ2pp,6HcallEg01=B!}$/2mE!{b'loO5!yE%>[S2u!#<=$!sE$loQ1aO4S2!#F`$oQ!#Je%pQ1aO2S2!#G^$kQ1mO2S2xO2S2yO2S2z!t|N_!t|%vQ2z!t3&2y!seNc!se$!s\&MQ2wQ2x!seNg!tL%!s\%!uB&!seNk!tL%kQ1mp+01H!#3fBfRO8g01?oS2{!w-'O2p+01A!saDSO8Q2Y!|l$\g01AES2|Q1[Q2_!#3Z$f0O3S2}!#O,&2~!wq$aQ2^!sF-30O2O2i212ivpB0121g01A!#3p%!#4D%!#3I$31O3Q1a!~w%C4Q19!#5`$f0O2S32!tl$g01CP!s0$O1O4!#63'spQ32O3g01E5Q1Pf1g01FSS33Q1eO1S34O2S35g01G1S36!tl$aO2S37!#Q{$f1Q1aO3S38eQ38g01GKS39!{j$[g01H2S3:Q2kO1S3;Q1PQ3:Q2mO1S3<!s1$nO1S3=O2S3>O2S3?g01HRS3@Q2eQ1@Q2iQ3:!sp%I7S3AQ2kQ3;Q!tV%3;O2S3BQ2oQ3>g01IYS3CQ2e!s%&!vf$!v0%J?S3DQ3:!s%&1Pg01J_S3EQ2mQ3<!sv'<O2Q2nQ3=!s7'=O2OBO<S3FfFO4Q3?Q39Q2iQ!#5{%fQ2gO2S3Gp,5fk_ofg01KBS3HO1O2S3Ig01L_S3JO2!#Um%3:Q3GO1S3KQ3:!s['Q!sV$1S3LO2S3M!sK$J!sh%NQ!v$4Q3AQ3IQ3MQ!ub7Q!u]1Q3EQ3GQ3K!uG'KO2!tE0Q3L!sA'!tL$OOBQ3J!tQ'!sA'!t_'O<p,4HfkEO4S3PQ3NQ39!}?$!#3o$Bp,3crAO2S3QQ1[!s4%!s+$!t&$RO2S3SQ2ip,3lvA!s+$!s?$TO2S3UQ1MQ3S!uX$:!sH%O1!s1'L!v,%VO2S3Wg01N;S3XQ3SQ3T!s+$Vg01NdS3Y!s4$SQ36p-0Q3SO2Q1?!s1%Q3SO3eO3!vp8!t>%!tG0!up&!s7'O2S3Z!tZ%!tc-!sM1!tt&[O<S3\O6p,3HbNO4S3]Q3W!vI&2i!yB-OJS3^O1!xw12S3_!vp-5cr!sA$^!sA%`!sA'P!{+%PgS3aQ!#a1%2!s%a7!zE%b!#_133cO!#_J83dO1O2g01QDg01R[O1!yv$!u%/!s5,!uS&e!|O%g01T>S3fQ!s%$g01T]S3g!s|%hO1S3ip,5lv!ur/j!s8,!sr&kO2S3lO2S3m!#]b%[!|g0^!sv%n!{D&o!yz$!va$3e!vd'Q!#`q,3p!se%!tF-1S3qO2S3r!s@0!}h&sO2S3tO2S3uO2S3vO2S3wQ3XQ3_Q3mQ3oQ3v!z/:!tq-Q3n!y_'n!}V7OO<!sz$`Q3l!s+$uQ3Y!s/$`!{P'`!{P,`Q3`!{P&XQ3eQ3k!s+$t!sZ$e!s%$!sZ%e!sZ,eQ3e!|+=Q3jQ3r!#3vKiQ3p!uF'p!uF$!vm,Q3q!sA'qO2OB!vp0Q3s!sC'sO2O<O6O6O6p,4HresO4S3xQ3wg01U<S3y!}9+!|6$!}92zQ3y!ws4{!sQ'!w|$|Q3y!#73%}!s?'KO2S3~!sb%!#7A/40!sI'LO2S41!t,0!y<%42!sI'qO2S43Q3y!#;=$44!s?';O2S45!t,0!sb&6!sI'nO2S47!ti$J!uR-!#8_&48Q!up&A!up3!#4R$49!tF$nO1S4:!sG'=O2S4;!s?$mO1S4<!s?'<O2S4=g01UaS4>Q1WQ1XO2S4?Q!#n|%WO2S4@!sU&1XO2!s?'YO2!#sS$S4A!s/'B!sN'!s\$Cg01VIS4Dg01VeS4E!t,%f1O3pB0000i222HapB0122S4FQ4CQ4D!si'YO2S4G!t$%pB1!sI$Hg01WIS4IfC!#jM%[Q1BfC!s0'!s;$S4J!s4'lfE!s9$!ty'!s+%Q!u_&QQ17O1S4KO2Q!uY+!s4$!uY&VQ1W!s7$S4L!ud,M!sl'!t|$!uL%4K!uL,!uF%!uC0!se,!u@%Q4IQ1J!tP$4O1S4NO2S4O!u+'!#>k&BQ4N!uP,lQ1J!s7$S4PO2S4Q!uI/S4Rf2Q36g01X:S4Sg01X`!wP'!uU$eS4TO1S4UQ4Mf6Q4TO1Q4AQ!#AX,YAS4Vg01YaS4Wg01ZMS4Xg01[9S4Y!sI%[bS4Z!}T$fQ3iO1S4[O2S4\Q!sG$Q!sB&hO2!s1'gO2S4]O3O3g01\KS4^O2g01]7S4_Q4WO1!s?$]WS4`!s5$g01^7S4a!st$!s+3g01^US4bQ1@O1f3g01_3S4cQ1@f3O2S4dO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S4eO4O4f1!sU,g01_QS4f!s5$g01_oS4gg01`SS4h!s;'a>S4ig01a]S4jQ4jg01b=S4kg01b]S4lQ!sQ&Q4iQ!sG$Q!sB$cAS4m!u8%clS4n!s1%dOS4o!wE$2Q1RO1S4pO2S4qg01e2S4r!sA$QQ3cO1S4sO2S4t!vM$eUS4ug01f<S4v!uW$!sl%!u{$wQ!s_&fO2S4xO3S4y!uS$f_S4zO7g01g?S4{Q4jO1Q4g!u$7Q!u?9Q!u:$Q!u5$Q!t7,!}%$|O3Q4u!s9'!#?o`3dO1!s$KS4}O2S4~O4Q4zO7Q!uO`!u3%]O2S50!uD$q!s}nBO2S51g01gaS52!wz'dO2!t22g01hHS53!t7U51!u'$!we134O2S54O3S55!t8+!sl@5Q52g01hlS56!u6-WO2S57Q18O3!sn&O7O8!s$%g01iO!sz,kO2S58g01j1f0!#4F&jcS59g01kCS5:O2Q1?Q!s6%cf0f2O2Q5:O3dg01lO!vN%f1O3O4S5;i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8Q!#@R'1[Q1Pf1Q!|u$5<Q1_f0!|Q$!#Nv&f1!#9g$4}!s8&]f3O2S5=!#8z$f5!#ES'1BQ1Pf4!w?&>!#9D$5>Q4L!#9~2!s+2126!s+$7!s+$8f0Q1J!#VH$Jp+01ip+022p+02:p+02BO7i297__arith!up$9i2:8__sat102!s8$:i2;7!s8$99!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=!sN'>!sq'0!s8$>i2?!s8'1!s8$?!t1'@5cstr!t/%@i2A!s5$!st%Ai2B!s5$!t<%Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$!uQ%Gi2H!s5$!t[%Hi2I!s5$!t|%Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L4HbN!s4%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O7heq_us!z+%O!xU,3!xc$NQ35!xK&!#Gu$!yf$`Q18!#Yv$!sM$O2Q35O3p,3Herp,1g!{z%lnS5?Q1}O1S5@Q2UO2S5Ap,5HmodeO3Q1MQ2|!$+X&1m!$66:5Bg01nf!sW%!tO%5Bg020;O3S5C!s<+g021!sj<D!$,R$5EQ1DO2O2O2S5F!tP/Q5DQ33!#M>$3Q2|Q5E!s?,1Q!s?&!s_%G!tB/2i!t<,g024?!tQ;HO3S5I!tV&J!ut125V!s];K!sX$!tZ'K!tZ,S5LO2S5!#WD$>!sp+6lg028C!su;NO1S5O!sz$O1!x>'Pg029WQ!sC%PQ5OO2Q!#S|%AO2S5QO3!#Bh%5R!u/'C!sc'Ag02:n!t>;SO3O2S5TQ!#Y=%NQ1BQ5S!#3?%S!#E]%!#<B%SO1S5UO1S5VO2S5W!w5%X!zS+g02<E!t8;YO2S5Z!vv2=Z!sU;[g02?0!xZ%!v{&[g02@E!s94Aa!wF,[g02C>O3S5\!y]']!tm$CQ1?g02DZ!$2G,2S5^g02F1!s:,Q!xu%_g02GE!sQ/!w$,!#XP$Dg02H\S5a!u'&2ISQ1?Q5^Q!sc$I6!sc,f0O3O3i2P1ipB012P!#ID'5!#q/$2JM!u|;c!vN$Y!#8w&!w-&f0O2S5dQ1Nf0Q1QQ3bO1O2S5eO2i2Q1c!t5$Qg02KiS5f!t&%g02M@!t59O2S5g!~O32N!{Y<h!}@-!w>&h!zp%2Q1MQ5\!s+$LQ5C!u`'!s{+Om!s{;i!sh&!w{%jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5u!tP&FQ5u!#k_L25O:f0!s\'MQ5GQ5!#sEM29!se%!s\%MQ5JQ5!#sEM2=!se%!s\%MQ5MQ5!#sEM2!#}=$!s\&MQ5RQ5!#sEM2!#}=$!s\&MQ5TQ5!#sEM2I!se%!s\%MQ5XQ5o!seNM!se%!s\%MQ5ZQ5n!seNQ!se%!s\%MQ5]Q5!#qGM2U!se%!s\%MQ5`Q5l!seNY!se%!s\%MQ5bQ5k!seN]!se%!s\%MQ5cQ5j!seNa!se%cQ5jp,4HgfEg02QES5v!$4Q3!|y+!$&E&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!$&&4p!#t$+1JQ2UOBS5w!tS&Q5w!#5'$R^!tV$!tQ}!tL+@S5xQ1}Q1?Q5@Q2UQ2TQ1}f0O2O3!tZ%T5S5!tZ4f1O4Q1!$Dn$NQ!$LE%2UPS5zO2!#;?,\!#6[${!#4H$|!#5&&i2R1gpB112RS5}!x#N!#y<$5!#y9$!#=:$JQ1JO3S5~g02Vn!vV~!vV+p,1gO@S60Q!u2PkO:!ut%f0Q5~Q!se$f0p,1gQ5A!#6{%y!#81961Q5|!sJ%!s1$!tEM30!vQ$!s\$f1Q61Q1!#rS+!#AE$1NQ5O!w{-TO1S62O2S6!#DC$64!sZ1P!#M`$5PQ5Q!sG%5!sG+g02XDS66g02XaS67O1g02Z>!#B^$68!s`%68Q67!s`%!$Cw$2[TS6:g02]0!uw;;O1S6<!uw$:Q5YO1S6=!te01!vb$NQ1AQ63O2S6>O2S6?!sJ,4N!#B{%[Q5S!#X9B!$QN82!wI&:Q5DO1!s1'BO!vs0g02^G!u=;@!ts%6@Q!{{%!sj'K!su'g02__!#?R9!sI,a6!t/;A!sL-bN!sL;B!sL-ci!t=?!uL-eA!su;C!uL&C!uL-!#@E&fX!s\;DQ59!sJ%goS6EQ6CQ1BO2!x;$!#J$$n010!s#$20000!#BE$6:Q5[!tj1Q5I!{,&I!{,-6O1S6FO2S6G!tb+!uC,hL!t_,!#F8$6H!z\&H!{>&!sX'!s[,ic!s[4!tH&6IQ!t5'!#Kv%Q6;g02k:S6J!#KV$[Q6I!t$$!~d%!t-&D!vG+lRS6KQ1@Q!#EM,mg!wb:2!#L5$!v_$Q6EQ6;Q6JO2S6L!vZ'Q1W!v]1!|0$!#HZ&!},%o<!t,9!u8'!t]%g!t:0L!v~'!wf4!t/3!#HK0N!#HK%Q5eO!#Zs$QQ!$<$'4`!#f#%30T!yE;MO3S6N!#S2%N!tk&6NO2Q6FO2!y-$i!}Z%!s$ES6OO2S6PO2S6QO2S6RO2S6SO2S6T!#6ZM!#F{$64Q6T!zY$5Q6S!seN!#F{$!s\&MQ69Q6R!seN!#F{$!s\&MQ6<Q6Q!seN!#F{$!s\&MQ6=Q6P!seN!#F{$!s\&MQ6?Q6O!seN!#F{$!s\%5a!y>&!s/~!s/@4`!$jU&4O1O1S6UO1S6VQ6VQ5aQ!s/;1Mg031kS6W!$8p&Q1Jg033CS6XQ5OfAQ68Q6;Q5Y!$7W'^!{W1Q6MO3O1S6YQ1AQ5Sf@f?Q5Df8f>f7f6Q6AQ6Bf5f=Q6DQ5[g034Z!#@n;1gO5S6Zg0362S6[!|V7f3O5S6\f2OH!#CG$!u2/!#CL$37IO2S6]g038dS6^f<Q5If:f;f4f9f1f0O8O4S6_!uu%:;S6`!t`>f@f?fA!$kE$f;!$je$f5f4O!$WH$3;TS6a!#C;>!#Be9!t&+<O!$Z_$3<jS6b!sp8!#C~P2mEQ6]!t-$:f9O!$Z5$3>Cg03?_!tuP1gO7S6cO1S6d!$>O'!#5b'Q30!#91$2}!#;|%!$=}$Q6cO3S6eO2S6fO2S6gO2S6h!#4f$i2S2p!sO%SO2i2T2p!#jM$TO2i2U4pad!s6%UO2i2V4pad!#zu$VO2i2W2ao!s4$WO2i2X3rst!s5$XO2i2Y4pa!s6&YO2i2Z3eof!s5$ZO2i2[3how!s5$[O2i2\2t!sq%\O2i2]2t!#Z>$]O2i2^2n!sB%^O2i2_2n!sB%_O2i2`4skip!s6$`O2i2a5star!tE%aO2i2b4out!sG%bO2i2c3in!s5%cO2S6ii2d3nx!sW%d!#3vMMO:fOQ1@Q6iQ!#3m~!#3m>!#3XE!}G0JQ!#3N$B!#3N'Q!#3/IQ6ZQ!~E0_!s+$!}`DB!}`8!z<'!w;$S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!xcN!#X2$!xW~!xWrD!xW~!xW1D!xW~!xWe!wv~!wvpE!wv6A!wvtAf?fE!#<19Q!#<+\A!#<+%6g!#G<&!xe~!xeF!~6NU!~6~!~66!y5[G!y56C!y5tCf?fG!y5uC!y5~!y5Q!xT~!xTgH!xT6Df@!xTrDf@fH!xTuDf@!xT~!xTM!~[NY!~[~!~[,!x|[J!x|6FfB!x|rFfBfJ!x|uFfB!x|~!x|G!xC~!xC^K!xC6GfC!xC%?!xCkGfCfKf?!xCsGfC!xC~!xCE!~9N]!~9~!xk\M!xk6IfE!xk%A!xkkIfEfMfA!xksIfE!xk~!xk?!x2~!x2UN!x26JfF!x2%B!x20>!x2]JfFfNfBf>!x2qJfF!x2~!x2=!}oNa!}ov!xZ[P!xZ6LfH!xZ%D!xZ0@!xZ]LfHfP!#Au$!xZoLfH!xZ~!xZ7!wy~!wyLQ!wy6MfI!wy%E!wy0A!wy:!s|,6]Q6^f=!#i+5!xDEMfIfQfEfAf=!xDoMfIf=!xD~!xD3!}pNe!}pm!xl[S!xl6OfK!xl%G!xl0C!xlJ?!xlXOfKfSfGfCf?!xloOfKf?!xl~!xl,!x3~!x3CT!x36PfL!x3%H!x30D!x3J@!x3%<!x3QPfLfTfH!#7A%!x3lPfLf@!x3~!x3'!}qNi!}qd!x[[V!x[6RfN!x[%J!x[0F!x[JB!x[%>!x[QRfNfVfJfFfBf>!x[mRfNfB!x[~!}`_!wz[W!wz6SfO!wz%K!wz0G!wzJCQ5If;f?!wzQSfOfWfK!#6f%!wzlSfOfCO!$=x$!#~Fq;f9O?Q6f!x{'!x}s!~RNm!~R[!yM[Y!yM6UfQ!yM%M!yM0I!yMJEQ5If=fA!yMQUfQfYfMfIfEfA!yMmUfQfE!yMy=!yM|!xl~!xl1Z!xl6VfR!xl%N!xl0J!xlJFQ5If>fBf4f:!xlMVfRfZfN!#89%!xllVfRfF!xly>f:!xlx!#33L41!#33Q!y<[\!y<6XfT!y<%P!y<0L!y<JHQ5If@fDf4f<!y<MXfTf\fPfLfHfD!y<mXfTfH!y<y@f<!y<r!x[~!x[$]!x[6YfUQ5Df9fQ!x[0M!x[JIQ5IfAfEf4f=!x[MYfUf]fQ!#8a%9!x[kYfUfI!x[yAf=!x[p!~iN5!~iI!y'[_!y'6[fWQ5Df;fS!y'0O!y'JKQ5IfCfGf4f?!y'M[fWf_fSfOfKfGf;!y'k[fWfK!y'yCf?!y'j!xJz`!xJ6\fXQ5Df<fTf8!xJ-P!xJJLQ5IfDfHf4f@!xJM\fXf`fT!#8-%<f8!xJi\fXfL!xJyDf@!xJh!~GN9!~G@!xr[b!xr6^fZQ5Df>fVf:!xr-R!xrJNQ5IfFfJf4fB!xrM^fZfbfVfRfNfJf>f:!xri^fZfN!xryFfB!xrb!x9qc!x96_f[Q5Df?fWf;f7!x9+S!x9JOQ5IfGfKf4fC!x9M_f[fcfW!#7S%?f;f7!x9g_f[fO!x9yGfC!x9`!}}N=!}}7!xa[e!xa6af]Q5DfAfYf=f9!xa+U!xaJQQ5IfIfMf4fE!xaMaf]fefYfUfQ!$${%9!xagaf]fQ!xayIfE!xaZ!x$hf!x$6bf^Q5DfBfZf>f:!x$&6fV!x$JRQ5IfJfNf4fF!x$Mbf^fffZ!#6x%B!#6x%!x$dbf^fR!x$yJfF!x$X!}[NA!}[-!xP[h!xP6df`Q5DfDf\f@f<!xP&8fX!xPJTQ5IfLfPf4fH!xPMdf`fhf\fXfT!$$g'8!xPedf`fT!xPyLfH!xPR!wo_i!wo6efaQ5DfEf]fAf=!wo&9fY!woJUQ5IfMfQf5fI!woMefafif]!#6E%E!#6E&!wocefafU!woyMfI!woP!}9N!$sL%!x?Wk!x?6gfcQ5DfGf_fCf?!x?&;f[!x?JWQ5IfOfSf7fK!x?Mgfcfkf_f[fW!$#e,7!x?cgfcfW!x?yOfK!x?J!w^Vl!w^6hfdQ5DfHf`fDf@!w^&<f\!w^-!$t^84O5!wv>XQ5IfPfTf8fL!wvMhfdflf`!#6&%!$#P'!wvchfdfX!wvyPfL!wvH!}/NI!}/=!xF:n!xF6jffQ5DfJfbfFfB!xF&>f^!xFD6!xF@ZQ5IfRfVf:fN!xFMjfffnfbf^fZ!$#;,:!xFcjfffZ!xFyRfN!xFB!weMo!we6kfgQ5DfKfcfGfC!we&?f_!weD7O5f3!we<[Q5IfSfWf;fO!weMkfgfofc!#6#%!#~~&;!weckfgf[!weySfO!we@!|}NM!|}4!x5:q!x56mfiQ5DfMfefIfE!x5&Afa!x5D9O5f5!x5<]Q5IfUfYf=fQ!x5Mmfifqfefaf]!#}f,=!x5cmfif]!x5yUfQ!x5:!wTDr!wT6nfjQ5DfNfffJfF!wT&Bfb!wTD:O5f6!wT<^Q5IfVfZf>fRf2!wTKnfjfrff!#5L%!#|N&>!wTcnfjf^!wTyVfR!wT8!|[NQ!|['!w|:t!w|6pflQ5DfPfhfLfH!w|&Dfd!w|D<O5f8!w|<`Q5IfXf\f@fTf4!w|Kpflftfhfdf`!#{6,@!w|cpflf`!w|yXfT!w|2!wC;u!wC6qfmQ5DfQfifMfI!wC&Efe!wCD=O5f9!wC<aQ5IfYf]fAfUf5f1!wCIqfmfufi!#4q%!#yv&A!wCcqfmfa!wCyYfU!wC0!|9N!${p$!wn7w!wn6sfoQ5DfSfkfOfK!wn&Gfg!wnD?O5f;!wn<dQ5If\f`fDfXf8f4!wnItfpfxfl!|5&!#s=&D!wnctfpfd!wny\fX!wn2!v'6eQ5If]fafEfYf9f5!v'Iufqfyfm!zu&U!zu'!v'cufqfe!v'y]fY!v'-!zqNY!zq3!vV%gQ5If_fcfGf[f;f7!vVIxftf|fp!y]&X!y]'!vVcxftfh!vVy`f\!vV0!uXCyfuf}fq!y2&!#kb&I!uXcyfufi!uXyaf]!uX+!y-N!$r{$!v'A{fwp+01@fsfo!#J8$!#tO&!v-c|fxfl!v-ydf`!v--!ts_}fyfm!tsyefa!ts&!wyN!$m,$!uF\!x9%{fo!uIyhfd!uI+!t+uife!t+$!vMN!$eb$!tWskfg!tW&MQ6dQ6e!t`N!$\Q$!s\$g03A4S6jQ1@Q5IQ1@!#7I4zf0frfvfZfnfNfJO8O4i2e1zpB012efAQ1Bp+02^O6!sb5yQ1BfqfufYfmfMfIO8O4Q2YQ2ZQ2aQ1?Q4`Q2ZO1S6kf1Q2VO3Q2[Q2\Q!&vh&Q1JQ1UO4!&uH$6l!&;e%+03JQ1?Q6kQ4_!sh&m!&io$6nQ6nQ6jQ6kQ6m!sH$`Q2Zp-0f0Q4Dg03APS6oi2f1ln10112f!%c1$2!%c;$0i2g1e!uS$gg03AmS6pQ2Vf0O6Q6og03BIQ6lf0O2i2h2H!&8f$hi2i1H!s[$if0O!%St$iQ2ZQ6k!uH2!|1&Q!&y,-1O3O1Q!&y$-1O3!uk+q!vP+f1O3S6r!up'VQ2Zf3f2O3!vY%!s=/4f3!s=&g03BhS6s!v/$k!v/+Q6kf0f5f0i2j1p!v$212j12!%U>$g!sw&5f4!sw$!v#$!t8$f4g03C!&3e5!~[71gO6S6tO3Q!tX%!v9%!tX%2Zf0f7f1!tSE6f5!tS%1!tS%2Zf6Q2]!vV+Q1IQ5zO4S6u!v-%2Zf7Q6uO3f0!s5&8!s5$g03D]S6v!tV$uQ2Z!uI&9Q6tO3S6wQ!w=/;O3Q!z:$12h!s+$i!&C,&012j!sa&8!sa$f0Q6wQ6v!w1$t!xmH!t_$!xn1!s9%!xo'xQ6r!tN4012fQ6x!|\,!tL$1i2k2H!#T'$ki2l2H!zJ%lf:f0O!&BF$k!s8$hf9!s8+h!zx/2!s00!sd&0f2!&Wy%12l!sf%!sZ%!tW%i2m1x!s1$mf3f2f1f0O4n2002!x>%0102014112m!s7&00Q6k!vX&0!z}%!~<+!uR%2VO1f0Q36!vc$VO2!ta'Q6lg03E;S6yp+04nO1Q1<g03F1!&{h,+05!&5;$FQ!'Ou8p+05@p+05?p+05>p!'O~'Q1Kp+05=p+05<p+05;p+05:p+059p+058p+057p!'O\Up+056p+055p+054p+053p+052p+051Q!'Oi,S6zp+04op+04jO6Q!'RO-g03GJS6{p!uY$!uz%oO1O2Q!s[&O5Q6j!&wq'19!sd0Q!s_%2f2O2!v>1f0!v;1Bp+05Ap!vE$!v;3!vR&!vE<!v;Z!vy&!vE6!v;/p+051O5i2n2s!%a;$nf0!&H+$p+030O2S6|p+02o!vX2!ur&1f1!ur3Q6|!us1!un&!ua$!us3!un>!u:$!usZ!un8p+052!us30O5g03H^!uP'AF!#>2&p,5Hnobs!#>76!{}'2f!us3!vY+1O2!xr~!xroQ1FQ5aQ19Q5?Q6UO1!&CG%6}Q6}!s@&19!s/~!s/G!&$~%Ff@g03J9S6~g03KMS70!w>-Q1Pp+03B!&Ux$7!wI0!%IB$Q1K!sQ+Q!&gN%!&,i':!&gZ$72!&,e+S73O2S74!'\S-f5f4!sk=;!sc/5O2S76!x$2!';M&3LaS77O2S7!&R-&1Pg03N4Q75Q3pO2Q7!&1:$79!xQ9!#8m'Op+05E!s~+NTO2S7!yQ$DQ4{Q19O1S7;f?g03OoS7<Q1yO1O7!&'u%WQ1yf?Q71g03QM!zZ,!z4S2raO<S7=!#Vt$2u!s}$!'5Q$71!#^7,f?!#_J'p+01d!#_M4p+01`p+01\Q5Dp+01@p+01Xf{fw!#_Y%sp+01T!#_\CkO5fg!#_\/f?Q73Q6^p+01P!#H=$1Hp+01Lfop+01Dfcf_!#Y0%g03RjS7>Q4V!#Gn0_!y|%1fO2!s0$O4Q4_Q2\O1S7?O3!|h$f?!&=6%3T@S7@!#IC&!s=$2{!tX$!xK%A!#^K&O2O2i2o3t6'pB012oO2i2p3t5!s5%pO2i2q3t4!s5%qO2i2r3t3!s5%rO2i2s3a7!s5%sO2i2t3a!sq&tO2i2u3a!sq&uO2i2v3a!sq&vO2i2w3a!sq&wO2i2x3a2!s5%xO2i2y3a1!s5%yO2i2z3a0!s5%zO2i2{3t!sS&{O2i2|3t!sS&|O2i2}3t!sS&}O2i2~2m!s4%~O2i303ms!s5$30p+051p+04of0Q1F!#6W:2!#6W2Cp!#6\+!#6W2!#?|-!#6\6!#6WY!#@K-!#6\0!#6W+f0O3Q6j!u:83!u:3Dp!u?,!u:3!#<--!u?7!u:Z!#Bd3!u?+!u:,Q1Fg03UVQ1y!#8t%!#8c~!#8c]Q6~Q!#8Y6E!#8Y%B!#8Y8!#8#5!#7U478Q!#7$HHQ!#6s$GQ7;f?Q!#6f:BQ!#5z8B!#5z<g!#5z8cp+01_!#5z%Cp+01[f~fz!#5z%vp+01W!#5zCnO5fj!#5z;S!#5z%Kp+01Ofrp+01Gfffb!#h+&!#5u:E!#5u'EO4Q!#5m0!#5J0p!#5C%p!#5<%p!#55%p!#5-%p!#5#%p!#4x%p!#4q%p!#4j%p!#4c%p!#4\%p!#4U%p!#4N%p!#4G%p!#4@%p!#49%p!#43%S7CpB0130S7Df0O3i312ms!s9$1g03Vi!#DJ+Q1J!wX&U!wX05SQ5Dfpp+01Iflfh!wH&dp+01E!wHD\O5fXfxf|f`ftfTfPp+04jp,3HA8p+04f!#EF&33!'Jh%Ap+01Qp+01Mp!'Fp$!#NS$!#3XBp!#3U~!#3U:!#c4%5HartEp+04Rf5p+03CQ!'E}&!uQ$!'F$$7EeS7FQ7EQ!'E~$3?Q3Fp+03HO4S7G!s6$!'@k$!'=N$xQ3wQ!'3w,3zQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q44Q45Q46Q!'1z,!'1j049Q4:Q4;Q4<Q4=Q4?Q4BQ4FQ4HQ4I!{;&iO2S7H!&EG$!{D%2Q!'/=,p+03G!'/@5S7I!'/C%62O2S7J!'/>+62O!'/>&63!s\'S7K!s/'L!'/6/62!'/62S7M!'/9/63O2S7N!tL+!sI$O!tL&5VO2S7P!tL,5V!tL+5W!tL,!'/&%S7R!tL05V!tL5S!tL05WO2S7T!tL1UQ4OQ4RQ4UQ7Qf5Q4TO1S7VQ7Kf9!s3&W!'/Z+!'-?%Q!'-8%!',B&e!',&-Q!'+}%!&~vXwQ4uQ!''h/!'}?%2S7XQ4x!&|w'S7Y!'$0'7YO8Q58Q5;pB212!&v:$!&vO$5!v&$6!s+$7S7Z!#5`&[f0Q1_f1!&{7+f1Q1_f2!'+s$7[O2S7\!vJ-!&zF%S7]f0p+03O!~O$!|n$O!t?%9i32!&x|&!tK$3!&w\$!&y&$!ti%<!s+$=!s8->!sJ-:i33!sh'!sz$33!sn-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Op+04Zp+04bp,4HAlog03XD!#T$-!'YF+!#34$O5fLf6p+04oQ!~t%!~a~!~aC7HQ7IQ7JQ7LQ7MQ7OQ7PQ7RQ7SQ!{G1Q!{@$Q!{9+!{64c!#he$2!{'C!'-%]w!',hG4wQ52Q!',c$57Q11Q1TO1O3S7^!{g+_!'0s,!t_Vg03YfQ1@Q7^O2!ti17_O7!|aC!|U$MQ!&rn&!&^/$Q!&UH$66Q63O!#\q%Nf1!sD&!|]/f0!#;s$25O!{E%9p!|AXp!|5~!|5635p$1!$hK$!#3[$i!#?u$Q1=!#_l63f3!#Ze'!#Ho~!#HouC!#Ho%`!#Ho~!#Ho&F!#Ho%E!#Ho@`!#Ho9`!#Ho<e!#Ho8ap+01]!#Ho%Ap+01Yf|fx!#DM%t!#Dw%!#DMAlO5fh!#Ho;Q!#Ho%Ip+01M!#EZ$Efdf`!#HoBC!#Ho'C!#Ho~!#HoepB0130f!#f%$ZI!{e44f4!{e~!{e~03D!{e&a!{e~!{e+G!{e&F!{eAa!{e:a!{e=f!{e9bp+01^!{e&!zd$Zf}fy!{e&up+01V!{eDmO5fi!{e<R!{e&Jp+01Nfqp+01Ffefa!{eCD!{e+D!{e~!{en1f0O6!yr$F!s%$MQ7Df0O1!#8_65!'A+$!z:$0O2S7bf2O5!sq&1!$|i%!sm+C!si76f6O2Q7bf3!s_,!$/>If3!$xE$!t+$!}J~!}JzG!}J&c!}J~!}J+J!}J&I!}JAc!}J:c!}J=i!}J9ep+01a!}J&Ep+01]p+01Af|!}M&xp+01Y!}MDpO5fl!}M<U!}M&Mp+01Q!#;0$Ifhfd!}MCG!}M+G!}M~!}Mg!|C78f8!|C%5O!'K=%!{e~!{eaA!{e;H!{e&d!{e~!{e+K!{e&J!{eAd!{e:d!{e=j!{e9fp+01b!{e&Fp+01!zn$Bf}!{e&yp+01Z!{eDqO5fm!{e<V!{e&Np+01R!#;0$Jfife!{eCH!{e+H!{e~!{e{9f9!#9m'1O2S7ef6O5Q22f0!{o~!{obC!{o;J!{o&f!{o~!{o+M!{o&L!{oAf!{o:f!{o=l!{o9hp+01d!{o&Hp!#|`&!#|]$!{r&{p+01!%#%DsO5fo!{r<X!{r&Pp+01T!$PM$Lfkfg!{rCJ!{r+J!{r~!{rh!{C~!{CaD!{C;K!{C&g!{C~!{C+N!{C&M!{CAg!{C:g!{C=m!{C9ip+01e!{C&Ip!#T8&Ep+01A!{C&|p+01]!{CDtO5fp!{C<Y!{C&Qp+01U!#Ar$Mflfh!{CCK!{C+K!{C~!{Ce!#856=f=!#85'5O2f:O5Q2!'2t%f0!{m~!{m\F!{m;M!{m&h!{m~!{m+P!{m&O!{mAh!{m:h!{m=o!{m9kp+01g!{m&Kp!#~p&Gp+01!%-'&~p+01!%--DvO5fr!{m<!#uc%1!tD$Wfzp+01Ofnfj!{mCM!{m+M!{m~!{m_!{2~!{2YG!{2;N!{2&i!{2~!{2+Q!{2&PQ7;f@!{29@Q7i!{22@!{2&i!y_/@!{2/20!{29lp+01h!{2&Lp+01dp!#@H&D!{2%p!$>$&`!{5DwO5fs!{51@!{5,\!{5&Tp!$>u$p+01Pfofk!{5CN!{5+N!{50@!v5%!$=],@!$=]'@!{L/!{P~!{PB!#876AfA!#87'9O2f>O5Q24!#87'!{z~!{zRI!{z;P!{z&j!{z~!{z+S!{z&RQ7;fB!{z9BQ7j!{z2B!{z&j!zL/B!{z02!{z9np+01j!{z&Np!#R=&Jp+01F!{z,!s'$!%5TDyO5fu!{z1B!{z,^!{z&Vp!#fE$p+01Rfqfm!{zCP!{z+P!{z0B!{z4B!{z+B!{z~!{zH!{?~!{?PJ!{?;Q!{?&k!{?0?!{?yT!{?&SQ7;fC!{?9CQ7k!{?2C!{?&k!yi/C!{?03!{?9op+01k!{?&Op+0!$tY$Kp+01G!{?,Cp+01c!{?DzO5fv!{?1C!{?,_!{?&Wp!$A6$p+01Sfrfn!{?CQ!{?+Q!{?0C!{?4C!{?+C!{?~!{?F!#836EfE!#83'=O2fBO5Q25!#83~!#83G!{i+L!{i;S!{i&l!{i0A!{iyV!{i&UQ7;fE!{i9EQ7l!{i2!+f9%7l!z;/E!{i05!{i821p+01m!{i&Qp!#R3&Mp+01I!{i,Ep!$#d$!{iB|O5fx!{i1E!{i,a!{i&Yp!#l}'p+01Uftfp!{lCS!{l+S!{l0E!{l4E!{l+E!{l~!{l@!{1~!{1GM!{1;T!{1&m!{10Bf>!{1wW!{1&VQ7;fF!{19FQ7m!{12F!{1&m!y[/F!{106!{192p+01n!{1&Rp+01jp!#@?&J!{1,Fp!$#0$!{1B}O5fy!{11F!{1,b!{1&Zp!#lI'p+01Vfufq!{1CT!{1+T!{10F!{14F!{1+F!{1~!{1>!#7o6IfI!#7o'AO2fFO5Q26!#7o~!#7o>!{[+O!{[;V!{[&n!{[0Df@!{[wY!{[&XQ7;fH!{[9HQ7n!{[2H!{[&n!z,/H!{[08!{[94!#R&$!{[%Tp!#Qx&Pp+01L!{[,Hp+01h!{[Cp+01@O5f{!{^1H!{^,d!{^&\p!#l8/Xfwfs!{^CV!{^+V!{^0H!{^4H!{^+H!{^~!{^8!z{~!z{>P!z{;W!z{&o!z{0EfAf=!z{uZ!z{&YQ7;fI!z{9IQ7o!z{2I!z{&o!yJ/I!z{09!z{95p+021!z{&Up+0!+|C$!$[x$!z{,Ip!$,>$!z{EAO5f|!z{1I!z{,e!z{&]p!#kp/Yfxft!z{CW!z{+W!z{0I!z{4I!z{+I!z{~!z{6!#7S6MfM!#7S'EO2fJO5Q27!#7S~!#7S5!{M+R!{M;Y!{M&p!{M0GfCf?!{Mu\!{M&[Q7;fK!{M9KQ7p!{M2K!{M&p!yt/K!{M0;!{M97!#Q9$!{M%Wp!#Q/&Sp+01O!{M,Kp+01k!{MGCO5f~!{M1K!{M,g!{M&_p!#kP/[fzfv!{MCY!{M+Y!{M0K!{M4K!{M+K!{M~!{M0!zj~!zj5S!zj;Z!zj&q!zj0HfDf@!zj&<!zjm]!zj&\Q7;fL!zj9LQ7q!zj2L!zj&q!y9/L!zj0<!zj98p+024!zj&Xp+020p!#?@&P!zj,Lp!$'y$!zjEDO5p+01@!zm1L!zm,h!zm&`p!#k3/\f{fw!zmCZ!zm+Z!zm0L!zm4L!zm+L!zm~!zm-!#746QfQ!#74'IO2fNO5Q28!#74~!#74+!{?+U!{?;\!{?&r!{?0JfFfB!{?&>!{?m_!{?&^Q7;fN!{?9NQ7r!{?2N!{?&r!yc/N!{?0>!{?9:p+026!{?&Zp!#P>&Vp+01R!{?,Np+01n!{?GF!{?%B!{?1N!{?,j!{?&bp!#jP/^f}fy!{?C\!{?+\!{?0N!{?4N!{?+N!{?~!{?$!z\~!z\+V!z\;]!z\&s!z\0KfGfC!z\&?f;!z\k`!z\&_Q7;fO!z\9OQ7s!z\2!$om$Q7s!y$/O!z\0?!z\9;p+027!z\&[p+023p!#>k&S!z\,Op!$&d$!z\EG!z\%C!z\1O!z\,k!z\&cp!#im/_f~fz!z\C]!z\+]!z\0O!z\4O!z\+O!z\~12x!#6m6UfU!#6m'MO2fRO5!$UqJS!+M:,!{V~FfX!{V;_!{V&t!{V0MfIfE!{V&!&If$!{Vhb!{V&aQ7;fQ!{V9QQ7t!{V2Q!{V&t!yz/Q!{V0A!{V9=p+029!{V&]p!#Or%!#g@$U!{V,Qp+021!{VGI!{V%E!{V1Q!{V,m!{V&ep!#iZ/ap!$VT$!{YC_!{Y+_!{Y0Q!{Y4Q!{Y+Q!{Y{!zN~Y!zN;`!zN&u!zN0NfJfF!zN&!&[S$!zNhc!zN&bQ7;fR!zN9RQ7u!zN2R!zN&u!xr/R!zN0B!zN9>p+02:!zN&^p+026p!#f]&V!zN,Rp!$%\$!zNEJ!zN%F!zN1R!zN,n!zN&fp!#hw/bp!$U=$!zNC`!zN+`!zN0R!zN4R!zN+R!zNy!#6y6YfY!#6y'QO2fV!#6yLW!#6yx!{H+[!{H;b!{H&v!{H0PfLfH!{H&!'Oq1!{H_e!{H&dQ7;fT!{H9TQ7v!{H2T!{H&v!yl/T!{H0D!{H9@p+02<!{H&`p!#OQ%!#fG$X!{H,Tp+024!{HGL!{H%H!{H1T!{H+20!{H&hp!#hd/dp!$Tn'!{KCb!{K+b!{K0T!{K4T!{K+T!{Ks!z@u\!z@;c!z@&w!z@0QfMfI!z@&!&`t&!z@ff!z@&eQ7;fU!z@9UQ7w!z@2U!z@&w!xd/U!z@0E!z@9Ap+02=!z@&ap+029p!#ed&Y!z@,Up!$$<$!z@EM!z@%I!z@1U!z@,1!z@&ip!#h%/ep!$Sk'!z@Cc!z@+c!z@0U!z@4U!z@+U!z@q!#6]6]f]!#6]'UO2fZ!#6]L[!#6]o!{:+^!{:;e!{:&x!{:0!'eo$!{:%!&co'!{:eh!{:&gQ7;fW!{:9WQ7x!{:2W!{:&x!y^/W!{:0G!{:9Cp+02?!{:&cp!#O0%!#eQ$[!{:,Wp+027!{:GO!{:%K!{:1W!{:,3!{:&kp!#gn/!#O[$p+01C!{:Ce!{:+e!{:0W!{:4W!{:+W!{:k!z/l_!z/;f!z/&y!z/0TfPfL!z/&!'fR+!z/di!z/&hQ7;fX!z/9XQ7y!z/2X!z/&y!xS/X!z/0H!z/9Dp+02@!z/&dp+02<p!%gm+!z/+Xp!#~q$!z/EP!z/%L!z/1X!z/,4!z/&lp!#g3/hp!$R5'!z/Cf!z/+f!z/0X!z/4X!z/+X!z/i!#6;6afa!#6;'YO2f^!#6;L_!#6;f!{%+a!{%;h!{%&z!{%0VfRfN!{%&!&hc'!{%ek!{%&jQ7;fZ!{%9ZQ7z!{%2Z!{%&z!yM/Z!{%0J!{%9Fp+02B!{%&fp!#N<%!%6D&!{%+Zp+02:!{%GR!{%%N!{%1Z!{%,6!{%&np!#fu/jp!$Q<'!{%Ch!{%+h!{%0Z!{%4Z!{%+Z!{%c!yvcb!yv;i!yv&{!yv0WfSfO!yv&K!#=+,!yvbl!yv&kQ7;f[!yv9[Q7{!yv2!-RH$Q7{!xB/[!yv0K!yv9Gp+02C!yv&gp+02?p!%gl+!yv+[p!#}H$!yvES!yv%O!yv1[!yv,7!yv&op!#f7/kp!$Os'!yvCi!yv+i!yv0[!yv4[!yv+[!yva!#5q6ef!,PP&Ff]O2fb!#5qLc!#5q]!zp+d!zp;k!zp&|!zp0YfUfQ!zp&!&mW'!'>I$!zp_n!zp&mQ7;f]!zp9]Q7|!zp2!-ZJ$Q7|!y</]!zp0M!zp9Ip+02E!zp&ip!#MB%!%:b&!zp+]p+02=!zpGU!zp%Q!zp1]!zp,9!zp%21p!#eQ/mp!$Nz'!zpCk!zp+k!zp0]!zp4]!zp+]!zp[!yeZe!ye;l!ye&}!ye0ZfVfR!ye&N!#<Q/!ye`o!ye&nQ7;f^!ye9^Q7}!ye2^!ye&}!x1/^!ye0N!ye9Jp+02F!ye&jp+02!#bH+b!ye,!xw$>!yeGV!ye%R!ye1^!ye,:!ye&2p!#dh/np!$MV'!yeCl!ye+l!ye0^!ye4^!ye+^!yeY!#5O6ifi!#5O'aO2ff!#5OLg!#5OT!z_+g!z_;n!z_&~!z_0\fXfT!z_&!&rK'!'B=$!z_^61!z_%60Q7;f`!z_9`Q7~!z_2`!z_&~!y'/`!z_0P!z_9Lp+02H!z_&lp!#LE%!%7R&!z_+`p+02@!z_GX!z_%T!z_1`!z_,<!z_&4p!#d#-!#L=$Pp+01L!z_Cn!z_+n!z_0`!z_4`!z_+`!z_S!yTQh!yT;o!yT%80!yT0]fYfU!yT&Q!#;v0!yT_2!yT&1Q7;fa!yT9aQ80!yT2a!yT%80!wx/a!yT0Q!yT9Mp+02I!yT&mp+02Ep!%5c+!yT+ap!#yu$!yTEY!yT%U!yT1a!yT,=!yT&5p!#c;-!$d&$!$K3$!yTCo!yT+o!yT0a!yT4a!yT+a!yTQ!#5,6mfm!#5,'eO2fj!#5,Lk!#5,K!zN+j!zN:41!zN&!&E@0_f[fW!zN&!'pw&!#K:%!zN_4!zN&3Q7;fc!zN9cQ81!zN2c!zN&!&Ba/c!zN0S!zN9!#KR%!zN%op!#KH%!%4D&!zN+cp+02C!zNG[!zN%W!zN1c!zN,?!zN&7p!#bO-!#K@$Sp+01O!zNB41!zN'41!zN0c!zN4c!zN+c!zNK!yCHk!yC;2!yC&2!yC0`f\fX!yC&T!#;C0!yCR4!yC/5!yC&4Q7;fd!yC9dQ82!yC2d!yC&2!wg/d!yC0T!yC9Pp+02L!yC%20p+02Hp!%2U+!yC+dp!#wp$!yCE\!yC%X!yC1d!yC,@!yC&8p!#ac-24p!$He'!yCC2!yC+2!yC0d!yC4d!yC+d!yCI!#4c561fq!#4c'iO2fn!#4cLo!#4cB!z=+m!z=;!-%n%8!&ER/!':u$!z=&!'s;&!#J=%!z=R6!z=/7!z=&6Q7;ff!z=9fQ83!z=2f!z=&3!xa/f!z=0V!z=9Rp+02N!z=&2p!#JK%!%0p&!z=+fp+02F!z=G^!z=%Z!z=1f!z=,B!z=&:p!#`w-!#JC$!$Gc$!z=C4!z=+4!z=0f!z=4f!z=+f!z=C!y2?n!y2;5!y2&4!y20cf_f[!y2&W!#:h0!y2R7f3!y2,8!y2&7Q7;fg!y29gQ84!y22g!y2&4!wV/g!y20W!y29!#:k$!y2&3p+02Kp!%-c+!y2+gp!#ue$!y2E_!y2%[!y21g!y2,C!y2&;p!#`3-27p!$F9'!y2C5!y2+5!y20g!y24g!y2+g!y2A!#4A65fu!#4A'mO2fr!#4ALs!#4A9!z++p!z+;7!z+&5!z+0efaf]!z+&!'0s'!$l@%!z+Q9f5!z+,:!z+&9Q7;fi!z+9iQ85!z+2i!z+&5!xP/i!z+0Y!z+9Up+02Q!z+&5p!#IN&!%+~%!z++ip+02I!z+Ga!z+%]!z+1i!z+,E!z+&=p!#_G-!#IF$!$Dg$!z+C7!z++7!z+0i!z+4i!z++i!z+;!xy6q!xy;8!xy&6!xy0ffbf^!xy&Z!#:50!xyR:f6f2!xy';!xy&:Q7;fj!xy9jQ86!xy2j!xy&6!wE/j!xy0Z!xy9Vp+02R!xy&6p+02Np!%&n+!xy+jp!#sZ$!xyEb!xy%^!xy1j!xy,F!xy&>p!#^[-2:p!$C:'!xyC8!xy+8!xy0j!xy4j!xy+j!xy9!#3w69fy!#3w'qO2fv!#3wLw!#3w0!ys+s!ys;:!ys&7!ys0hfdf`!ys&\!'@?+fDf@!ysR<f8f4!ys'=!ys&<Q7;fl!ys9lQ87!ys2l!ys&7!x?/l!ys0\!ys9Xp+02T!ys&8p!#HQ&!%%-%!ys+lp+02L!ysGd!ys%`!ys1l!ys,H!ys&@p!#]o-!#HI$!$Ae$!ysC:!ys+:!ys0l!ys4l!ys+l!ys3!xh,t!xh;;!xh&8!xh0ifefa!xh&]!#9Z0!xhR!#qB$1!xh%>!xh&=Q7;fm!xh9mQ88!xh2m!xh&8!w4/m!xh0]!xh9Yp+02U!xh&9p+02Qp!$~s+!xh+mp!#qO$!xhEe!xh%a!xh1m!xh,I!xh&Ap!#]'-2=p!$@5'!xhC;!xh+;!xh0m!xh4m!xh+m!xf3!#3U4=f}!#3U'uO2fz!#3UL{!#3U-!sg$v!ye;=!ye$!yb0kfgfc!yb&_!'G'+fGfC!ybR!$#r$3!yb%@!yb&?Q7;fo!yb06vQ1!%i~:4>!{W&9!ts0lfhfd!ts&`!#5C0!tsR!+-j&!ts$A!ts&@Q7;fp!ts,!&8@%!yT%q!th&?!th&:!{e$S8;!{h,q!{h&:!z4/q!{h0a!{h9]!{m$!{h&=p!#BT&!{r$5!{h+!#xS$Q!{hGi!{h%e!{h1q!{h,M!{h&Ep!#zu%!|m%Ap!&I\'!{hC?!{h+?!{h0q!{h4q!{h+q!{f/S8<!{k9!tS$BO2S8=Q7ef~!{jLp+01@O:S8>!{p%!s+%i343ms1pB013!v'-pQ89!#4q1p!x/&9!vS/p!x/0`!x/9\p+02X!x/&<p+02Tp!$|S+!x/+0p!#pz$!x/Eh!x/%d!x/1p!x/,L!x/&!t@$!#]1'2!%h>$p+01\!x/C>!x/+>!x/0p!x/4p!x/+p!#4q2MQ8;Q8<!x518=!#40$!~<;@!#4-4nfjff!~9&!'}#&!#GM%!~9R!#~I%!~9%C!~9&BQ7;fr!#4-,2!ym$!y?'!'\,&fs!tp&A!tp$!y52t!y5%!sH%!'0c$!wc/t!y?0!'+582`!yD$!y?&@p!#A-&!yI$8!y?,4p!#bx$!y?El!y?%!&SW1t!y?,!'+D%!y:$!#ww$0!yN'!$ZA$!&S`B4!'+H'4B!y?0t!y?4t!y?+t!y=3!va%u!va/C!va4u!va0!&W'82ap+02!&W'%!#=X$Yp!$n$+!va+5p+02U!vaGm!va%!&NS1u!va,!&W:%!$1u$!#R\'!#>w$!$1r$!vaC!&WC'4!&WC0u!va4u!va+uO!#>i?!tL$F!#>l&!|y;D!|y5rfnfj!|y&f!|{1!|yR!+/V&!|y$!&T<%6FQ7;fv!|y/p!%:$$!#7kMD!#@Z,!yO%w!yO/E!yO4x!yO0h!yO9dp+02`!yO&!s'$\p!$d_+!yO+8p+02X!yOF20!yO%!&JU1x!yO,T!yO&!},$!#L=+!%M{$!}7$!yOCF!yO+F!yO0x!yO4x!yO+x!}01!td%y!v@0!&Mc82ep+02!&Mc%!#>Y$]p!$`_+!v@+9p!#[u$!v@E1!v@%!&E01y!v@,!&Mo%!|d%!#Im+!%I@$!|n$!v@C!&Mx'4!&Mx0y!v@4y!v@+y!|g?!tJ$J!|gCH!|g5vfrfn!|g&j!|i1!|gR!+&s&!|g$!&Jr%6JQ7;fz!|g3G!|gPH!|g-!wR%{!y-0k!y-9!x:$c!y-&Gp+02_p!$^S+!y-+;p+02[!y-G3!y-%!&BD1|!y-,!&BD%!|C%!#B&+!%?5$!|M$!y-C!&BM'4!&BM0|!y-4|!y-+|!|F5}!tb,!&;c%!ze%!#Ho+Mp!$B/&i!tbC!&;l'4!&;l0}!tb4}!tb+}!zh=!tH$N!zhCL!zh5zfvfr!zh&n!zj1!zhR!#cO%!zh%O!zh&NQ7;f~!zh3K!zhPL!zh3p+01!&/:+2!&7I%!#os$W!z<+Op!#op'!wSC!&/C'4!&/C/p+01A!wV3!s;'!wY$!s3%!y>+!t-;O!t-+O!t-3B!t-7B!t-/B!xb;Qp+01R!xbCP!xb5~fzfv!xb&r!xd1!xbR!#Hf%!xb%!&,;%6RQ7;p+01C!xe3O!xePP!xe-!vw;!%{/'4Q!vw3D!vw7E!vw/E!w}+!sJ0F!sJ/F!wA9Up+01V!wACT!wA4!v5$f~fz!wD&v!wF1!wDR!#C1%!wD%!%pJ%6V!wD&G!wD3S!wDPT!wD/!v>0H!v>/I!v>9Xp+01Y!v>CW!v>8Fp!&]L%!vA%yfu!+$0'af]!vAR!#d9%!vA%!%c3%6Y!vA&J!vA3VO5g03[d!uF'!'1//+01K!zD9X!zD$S8?!s3$!zG,lo!'=r,67f6f2g03]@Q!sP&Q7?Q2`Q2!#~>%1!-x8'!s|$!%YN$S8@f!-H;$f0!s<$O2O2g03^!-H\$!$^q$f1O2S8A!'+Y$1jO2O2S8BQ2|g03_6f1O1!s2%`UQ2`f1O2!s5%anQ2gf1!sv$cI!s2&!#4|%!'?g,4Z!'?g$8CeQ8C!'?d14o!/\O%!'?a~!'?a?4l!/G},!s6$!'?^34n!/Gx6!'4^U!s%+4VQ4WQ4X!/Ds0fQ4[O1S8DO2S8E!sB1iO2Q!/E+$Q4^O2!sh<8DO1S8FO2!s?'\!s]1!/EY&O3!'>D2!s+%!/Df%2!s624Q4d!/Dl&!sU/!sK3cQ1@f4O2S8GO4f4!/Ep,!s2-!'?KD!'7FV!'?\%qQ4xO3S8HQ4uQ7X!'7TG7XQ52!/A1+!/A3b!/?t't!/DP$8H!/B2gn!uV'!/EO&!/D0g!/C}%w!srh1Q!/Cm+:Q1cO1S8I!/Cu3!xMYw!x?U~!/C<3!'E?H!s+$8i354__x4pB0135Q!}v/!#6g$7[!';h'f!#CK%[Q!/B$$3Q1!'Eo&!/AQ$!/B$+!/Av'7!#>}$1[f5f6!sn%6!sI$O!/Ai>!'FO1!/Ao$pB1135f0Q1Jp+056fM!#8#$Lp+06Tp+06]p+06ep+06mO!/@E$!'=G~!'=GiQ8BeO3i362Hx!wL$!wf%mg03dk!#;B,O3O8O<g03fF!#?2+p+01KO3g03g[S8J!0&;2+01LQ2V!#?8/!%rs%8KO2S8L!#?9$!t-$7Q2tp+05_!/uX0!sk'p,2spQ!sX/p+05>Q6vQ1@Q8K!yI+!w\%0!y-$f0Q1aO!$+B&e!#;y/Y!#;y%MeQ8M!#;y2n!#;y~!#;yGk!#;y1k!#;y4m!#;yo!'Qo>dO4S8N!'Qm_7Xg03h6S8O!#4k,!'Ql$8P!#5oI!'R-,!#55\!#82$7XQ54O3S8Q!#5CG8QQ4uQ!tw+!#5C$!#5=L!#5+,?Q1@f1f2O3Q7!#DO%f2Q1Pf3!|#&R!xd%8Rf4!#4U5!/O45ap!']?%lofKp+06`O!/Lg$!#4+~!#4+j!/L@$8L!#P1$WO6g03h]!#I;28!}h%!#I-%S8S!sG2!#Hl%aO4Q31O3S8T!#3B,1@g03j:S8UQ8Tf!-{`&>Q1MQ!#H_'!$`d$1Q8UQ3!'NR%!sJ'!#Id'!%l+$S8V!+/Y$Nf!u%$!/Ed$1Q4DO2f0!sZ+!wU%3!sO%3!t/34O2Q8J!t/3!%\|$S8W!';G$Nf5!s<$!t/+!#4m/_!#4m%XeQ8X!#4m154!#4m~!#4mF51!#4m051!#4m353!#4mSg03kRS8YQ!/i%&8Z!/%G+4N!/Mr1JQ1PQ3aQ4Ng03l3S8[!s^'O2Q4P!/Ip,8\g03lPS8]!sH%Q36Q4Sg03m7O2S8^!'bA%4NO2eO3S8_Q1MQ4QQ1NQ4P!sx&S8`Q6pg03m]S8a!tp,beS8cQ8bQ8Yp+05:!v6&!u+'1!/GD$S8dO1S8e!xN+5!0-Q$aQ1iQ8[!s7&!vM$!v\&!s5%S8f!/%K,8]!s@'Q!u'+1iO2eS8!$N9%!wF%8f!yv$Q8f!sz'6pQ8ap+05<!s}&heQ8hf0Q4DQ4Cf9f0f1O2i371apB0137S8iQ4CQ7TpB1!s5$jf:!'d;$8kQ7Qf3!s`&>!s`%!s['l!s[$N!s['mf?!s[&nQ7Kf6!s[&D!s[1oQ4CQ4G!s['pfE!s[&qQ4Ap-0Q!#De/!#OiE!s%%8FO1O1S8rO1!#O1+!sI$8rO2S8s!#Os>8s!s/'E!s~-gO1O2!#Op5S8t!#Os:!s+/df8!#O4,8!#Oa18!#Oa%5O2O4S8uO4!#PQ+!#P85!sU'7!sU%vf8Q8G!s}>6!sN%w!#Q9<!s+/!sY$8O2!u$3!s2CS8x!s5/!#Q]D!s=9g03o;S8y!#>CU|Q8OQ51!#=`&6S8z!#?^+!#>}A8O!#>}$g03o_S8{!sw&!#@_+6!xo%!s8&5UO2S8|!/iP+8!#QT`!tO%!'lb&8I!#At$}!#AtI!vL:!#B$W!tR%5O2S8~!#PBS!u$+O7O6!u+C!'gm]!vG'4p!vG$90!tE&g040B!se7f:O6S91!#TPa8!yx1!sra!v|$4y!#W+l8~!#W+s!+>|$bO1S92!{f$!zN`!tF@90!}t2!t3+!{Doy!#XUTw!{9-!#XW+!#X_T!#XW$i384__x!sF$38i394__x!sN$39i3:4__x!sV$3:i3;4__x!s^%;i3<4__!/1'$3<!#;a>8dQ6o!#A5%9!/`{%f1!#?Z'f8O2S94f6!/Ai-!#L%%!$P&%1[f4!#F_'f8!#?,$!sy&!#?Q'f7O2S95f;O!#n#$@f9!#@~$96Q1[f7Q1_f5!#Zf-]!tH%7!#Z^%:O2S98!sa&<!/kW$!u-,9!#Ge'f9!sk$f:!t^%:f9!t^0!s+\!#[J7!s+$!s2%9!s+$:!s+$;!s+$<f0Q6>!#C:%!+&'$Q1a!#C;%!s6'A!/w&']!s=$f<fWfYp+03mp+06jp+072p+076p+07>p+07CO!#N9$!#O;,33i3=2zh!s2$!#O5$!#O%$>!s8-!z4%!s2$3=!#K815=!vT%!/m'$fS!s9$!#K5$ei3>2H!'}:$>i3?2H!#Ox$!t/%k!s+$l!s+$!/xs$i!s+$!#Ph~!#PhR6pO4i3@2_H!{t$@i3A3Hxq!s3$Af1f0O2n20!/JA&12!s/&Q8U!#sI8[!#zg'[!#Q>&9:f1O2e!sy%i3B2!t,&Bg040fQ8SQ8TO2ef7O6f3f2O>Q8J!0[T$!#J%$8J!0Z{$p+056!s4$dQ2qp+052!s4$hQ2pp+04np+04mO4!s$'Q!0dWk!#`0&!#_p/@g042=Q1y!v#9!&H,'4!&H,&S9;Q31!#Sy'Mf8f4g043]!sd$\Q2|Q2~Q1[!ve%!0V:$pB0121Q2\g044=S9<Q9:Q30Q1_Q2}!sJ%3!sJ+!0d2'!sq0\!sq&Q9<!tx9!&:0$S9=!s3$!t{&!0Wo+1O3S9>!t@$_!s9,Q9>!#5K+f0!tF,!0Xr,!t7+!y^$4S9!#yD&O2!tj&_!t5+Q9?!/od$!xA$|!#h|%2Q1_!#iI+!t|$!&+'$S9@!sk+`!sF&!#UQ1`!#UQ$9AeQ9A!#UQ25!#UQ~!#UQG2!#UQ12!#UQ44!#c@T8ZQ8\Q8_Q8`Q!#SW-!#Rf$Q!#SA-<!#SA2<!#SA0!#RB%9B!#SA3<!sZ$!#S2/9B!#S2$9B!#S23=!sn&CeQ9C!#S2$8iQ8jQ!#Ra,8lQ8mQ!#R=,8oQ8pQ!#QqC8t!#y2A8x!#Ne98G!#N:18w!0?[,8uf8Q8v!#3N%!#N:WQ!#MGJ8P!#MG'Q!#MB2!#Db$5!/c>%!#MG&1TO2S9D!#MGLg045[S9E!#CkT7X!#JB+72O2S9F!#CvG8P!#wr/S9G!#FhD!#L2c:!#L2'!#{,'!#Kmc9D!#Kml9FQ!+?:'8P!#~\$9I!#K{l!wb-!#K{j:Q!#Ks~!#Ks$H!#Ks:!zoW!$%%+v!z~'w!#\Y$uQ!w2,9G!#|w-!#KDX!#K<$!#K4$!#K+$!#J|$!#JtD!#Jh'3Q1PQ94f7!#6a,2|Q1[f2!+-n$[f3f!/np'95f:O2Q!#J2,6!#J2&97Q98Q99!#<$+8Q1_f9!#K7%1_f:!#J]+f:!s=%!#I_~!#I_8H!#;:%l!s3/!#I\'!s;$fYfZf<fXp+03np+06kp+073p+077p+07?p+07DO!#G3$!#I\/p!#IVL!vD+PQ1_fOfP!#?F+5>!vG,!s5$!sC%e!s`$!sx%!#IS~!#ISt!#C}59!#AV$!#Cp2!#C5+2f1O4S9JO3S9K!#D$-Q9JO3Q9KO2O3ei3C3Hxy!{V$Ci3D1!s1%D!|3$m!#JZ,12j01012112e1!#J#%7Q31!#JD$6g046?Q9;Q31O2eO8g047]Q1y!#GS/O4g0498!#IG0!$SH'!#IL&!,7EO!,/^64H!si$4H!sj$!$&<$!$&A,N!/~x%!0,G'4:Tg04:o!$U'6O4Q1Mg04<K!sD9g04=!/ry;g04?!0@s7!0E\&!0E=$p!0#`%8O3f0OHQ!0-{~!0-{/!v'&Q2UOBp+05Z!$,f4O!$,c$7?Q8Vf:f6g04@dS9L!,5,%!%E[/!#5q$!12V7f2!sn$!yf$7!$-+$8WO2O2i3E2lo!yd$EO2i3F2!/bR$3FO2i3G1O!s3$GQ2VQ9L!t:I!$/h&!t;/!#K=$^!~u&!#p~%E!s-&Fp,2tp!t-$!s}F!$Q+$!t$+9=!sv,!#}2$8JQ2W!#{^&Q8VO2p+05A!#LF/\!#LF%MeQ9!$0`251!$0`~!$0`Gn!#LF04n!#LF40!#LFT!$0`47ZQ!+XP%58!#95&6c!+XP&pB!$'Z~!$'Zf!#WN':!1Fw+!yJ,!|U7O7g04A>!$Pm-^p+01_O2!~w%!}N&Pp+06`p+06_p!&ye&!&9c$p!,IB%w!,NY'!,rh&S!$P]6!$PZ52rap+01\g04Bf!tP,p+06\O3g04DD!s<1[O3f5fKf3f4f0f1!#4f+!#4t$4Hrokp+06Yg04Ec!#5d8p+06ZQ36Q4`Q2fO1Q2gO2!0sp%1n!s1%6Vg04GK!#Z\+!yw$,3HbNQ!1$&'3T!#`c$g04Hc!sQ/S9NQ1_!1$y$!1%;&O2Q9NO2S9Of0Q3S!si$QQ3RQ3TQ9O!#XG'!s:+!}Z/f!}Z&PeQ9P!}Z3;!#Vz~!#VzG8!#Vz18!}Z5:!}Zg!#Fp'!$;<2!$;+a!#Pl$!#n9,!#SnF!$Ml%!#J8,8P!#J8&!#nW+!$9eX[f2!$4}$[!+fJ%_f2f3O2O!s=$!#Ge:f0!101-Q9NfMO!t<%!+\q~!+\qjB!#gU$H4Hcr!#pY$Hi3I4Hcr0!s4$I!#gd<!v^$i!sF?212i!}t6!16y%k!{Q&2S9Q!s7-LO2S9RO2S9S!}i%!}L2b!}L&TeQ9Tg04J>Q9S!#J$$Q3;!0|w09U!s<1!1$#$9VO2!1&A89QQ9U!1&AJ!1:c%B!t>%!13}/ZOBQ9RQ9V!srX!14J0[OBO<Q39!u~$VQ3\f1O4!s0$!#4?08!#4?~!#4?G5!#4?15!#4?47!#4?~!#4?b!#^e$!$H05!#WQG7X!#44%!s7'8P!#`j-!#4?X1f!#x{&P!s2'Pf1f!+iu3!#4?0!yV0!zU-;fK!#4I~!#4Iji3J4Hlv0!t6$J!u$&Oi3K4Hlv!#4S$K!#4g$!#4'Bg04J!0G:'!,UZ%`Q2VO4Odi3L3F!0ny$3Li3M4Hgf!s4%Mi3N4KEEP!s4$Ni3O5Henv!sC%Oi3P4ART!s4%Pi3Q3HA!tc%Qi3R3MI!s3%Ri3S3WM!s3%S!tw21!#6D2i3T3MU!sS%T!sSEU3ZP!sS%U!sSEV3G!,W7$3V!sS'11!sS;W4STK!sT%W!t%+!sT<X3FR!sS%X!sSCfw!+oJ+!tU2!#9J3!s+$o!sx2!sL$12m!sL1p!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLCi3Y2m!zP%Y!sRC!sF'1!#@h9!sl$4!sl?212gi3Z4HA!,_o$3Zi3[2c!tN%[OCi3\3HAppB213\!s+%i3]3mo!#51$]i3^3INA!s3$^i3_3Hzs!s3$_i3`4Hrng!sp$`i3a5Hdisj!s5$a!ta+!u/:i3b2Hz!sR$b!u57!sR1c4Hmem!sT$c!sTEd7Hfield!,;=$d!sWC!sL$_!s}Ee5Hhead!sU$e!w_+!s{>2S!yGHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLA3@i3f3Ok!$?u$f!sS7!s/%!sy%i3g3Ok!#tB$g!sSEh3Ok!$rl$h!sSEi3Ok3!sS$i!sSEj3Ok!#cY$j!sSEk3Ok!#5I$k!sS?!,o?&3@i3l4Hgok!s4$l!sZ+!#CJ737i3m3H!sS&mi3n4Hrel!s4$n!su%!sg2!#?`4!tc@3Mi3o4Hgf!s4%o!tq'p4Hm!tD&p!uzEq3Hz!uz%q!sSEr3Hz!y5%r!sSEs4Herr!sT$s!sTEt4Hfd!v6%t!sTEu5Hwant!sU$u!sUEv5Hsiz!#rX$v!sUEw3Hhv!sS$w!sSEx4H!0Q[%3x!sTEy4Eai!u]%y!sTEz4Edi!va%z!sTE{4E!0R~%3{!yQB7i3|4ESP!#J&$|i3}3ES!#JT$}i3~3!19g%3~i405Hsse!s5$40i412MI!s2$1i423_!,y3$42i433_!#H{$43!|#?!ty$443_H!s3$44!uNCp!|91!ut;453ST!sy%5!usA2ii464HbdE!sT$6i474Hcf!s4%7!u2E84Hcl!sT%8!sTE96Hlive!sV%9!u=E:4Htp!sT%:!sTE;6HenvE!un%;!unE<3Lc!y8$4<i4=5Lc!xH$014=!u@E>6Labov!|T$4>!sVE?5Lmo!0Y|$4?!sUE@6Ltrans!sV$@!sVEA5Lrefl!sU$A!sUEB4Lloc!sT$B!sTEC4Lpo!v8%C!sTED5Lpush!sU$D!w{EE4Low!~b$4E!sTEF5Lperm!sU$F!sUEG5Ls!xC'G!sUEH4Lstk!sT$H!sTEI3Lm!}G$4I!z&EJ3LRT!sS$Ji4K3LOW!s3$K!vnEL5USP16!sU$L!sUEM4USPH!sT$M!u:EN4LO9!t&%N!sTEO3LOS!sS$O!sS'!#IS:i4P3HA!xt%P!t$EQ3HA!s3$4Q!vjER2HA!sR$Ri4S3Hnz!s3$Si4T3Hf!{<%Ti4U3H!,`d$4Ui4V3Hfd!s3$Vi4W2cf!s2$Wi4X3PM!sY%Xi4Y2!se&Yi4Z1F!s1$Zi4[2t!vA%[i4\2t5!s2$\i4]2t4!s2$]i4^2t3!s2$^i4_2a7!s2$_i4`2a!sb%`i4a2a!sb%ai4b2a!sb%bi4c2a!sb%ci4d2a!#9;$di4e2a!#9:$ei4f2t!s>%fi4g2t!s>%gi4h2t!vV%ho").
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
Hypothesis Hhead : rw_cells asegs mE A (hd 0 inp outp).
Hypothesis Hzs : rw_cells asegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr asegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr asegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells asegs mE (A + 184) [CB 64 jz].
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
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr asegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma glA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr asegs m (addr p) bs -> u8arr asegs m' (addr p) bs) ->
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

Lemma glA_pm_munch : forall m m' W, glA_pm m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> glA_pm m'.
Proof using HbZ HfkE HbN lvL lvA crL crA Σ Hres lv_of cr_of fk_of RT.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (glA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma glA_pm_keeps : forall m m' K, glA_pm m -> keeps asegs K m m' ->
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
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 : word) (p1' p2' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GLK_II) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
                                      x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GLK_II) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ3 c s m (glA_O2 pi po ++ iblocks i) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + 136) i -> i_tin i = 0 -> i_tout i = 0 ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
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
  intros Σ3 PMb mob pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 p1' p2' cf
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
  assert (Henv1 : envA Σ3 c s m (owned (Some g1)) (wz (usp + -96)) tp lo).
  { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv0)|]. split; [exact Htp|].
    split; [exact (gk_forall_perm _ _ _ P1 Hlive)| split; [exact Hcl| split; [exact Hcf| rewrite <- (Permutation_length P1); exact Hbd]]]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (gk_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (gk_forall_perm _ _ _ P2 Hr).
  assert (Hrel1 : gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g1).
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
  { intros ms <-. exact (glk_wz5 A (usp + -96) (wz GLK_II) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6 F fc m (Lmi _ _ _ _ _ _ _ Henv0)). }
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
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 : word) (zm zst : word) (zr : list byte)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_MS) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
                                      x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GLK_MS) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr] ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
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
  intros Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x3 x4 x5 x8 x9 x10 zm zst zr
         cf Hfd Hms Hli Hlo HA FR Henv HART Hfr Hrd GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (Hs1 & Hs2 & Hs3 & Hs4). pose proof Hres as (Hfk1 & _). pose proof HbN as ([Hcr0 _] & _).
  pose proof HbZ as (Hcr1 & Hlv1).
  rewrite glA_mc_state in Hcr1.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof glA_owned_out as Hout.
  (* to inflateInit2_(strm, 31, "1.3.1", 112) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. exact (glk_wz4 A (usp + -96) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) x8 x9 x10 s11 t3 t4 t5 t6 F fc m MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ2 _ _ c1 HA1x) as (ms1 & (u4 & u5 & u6 & u7 & ->) & HA1). clear HA1x.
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
  assert (ZP1 : rw_cells asegs m (A + 136)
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
    assert (FR2 : rw_cells asegs m2 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
    { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
    assert (GH2 : rw_cells asegs m2 A (hd (g_want g) (addr pi) (addr po))).
    { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
    assert (PM2 : glA_pm m2).
    { apply (glA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
      unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
    assert (Bi2 : u8arr asegs m2 (addr pi) bsi).
    { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g) bsi Hk2); [| lia| exact Bi].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
    assert (Bo2 : u8arr asegs m2 (addr po) bso).
    { apply (u8arr_keeps Kx m m2 (addr po) (g_want g * 2) bso Hk2); [| lia| exact Bo].
      unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
    pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
    eapply (glA_z3 Σ3 (fun _ => True) (cfg_model cf') pi po bsi bso i s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ3 _ _ cf' HC')
      | exact FR2 | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)
      | exact (rd_frame c s s' m m2 _ [] (g_fd g) Hfr2 Hrd) | exact GH2 | exact ZS2 | exact Hz2 | exact Hti
      | exact Hto | exact PM2 | exact Bi2 | exact Bo2 | | | exact Hfc2 | rewrite FRS3; exact FRS2
      | rewrite SP3; exact SP2 | rewrite VS3; exact VS2 | rewrite glA_mc_state in CR3 |- *; lia | lia | exact (live_keep_trans _ _ _ _ _ _ _ LK2 LK3) ].
    + unfold fp_of. rewrite map_app. apply gk_disj_app; [exact Hd| exact Hdi| exact Hxi].
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [exact Hr| exact Hri].
Qed.

(** Both blocks allocated: the model learns their bytes, gz_look sets up the stream, __asan_memset clears zalloc /
    zfree / opaque, then [glA_z2]. *)
Lemma glA_z1 : forall (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x9 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GLK_M2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 40)) (wz (A + 48)) x4 (wz (A + 44))
                                      (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) x9
                                      (wz ((A + 44) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                                   F (wz GLK_M2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra) ->
  envA Σ2 c s m (glA_O2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells asegs m A (hd 0 (addr pi) outp) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  glA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (glA_O2 pi po)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (glA_O2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (glA_O2 pi po) ->
  glA_zcont g (Some pi) (Some po) s glA_Q cf.
Proof using All.
  intros Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x4 x9 cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr Hrd GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2.
  pose proof glA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof glA_zparts as (Eain & Hwant & Ezn & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof glA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB.
  unfold glA_O2, glA_O1 in HHB. unfold fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpo_lo HHB']; subst. inversion HHB' as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpo_lo, Hpi_lo.
  pose proof Hr as Hr'. unfold glA_O2, glA_O1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r Hr'']; subst. inversion Hr'' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpo_r, Hpi_r.
  assert (Dpo : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { pose proof Hd as Hd'. unfold glA_O2, glA_O1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ (glA_in_O1 pi _ glA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold glA_O2, glA_O1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [_ [Hd2 _]]. rewrite Forall_forall in Hd2. pose proof (Hd2 _ glA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ2)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    unfold glA_O2, glA_O1. right. right. left. reflexivity. }
  (* the model learns the bytes of both buffers *)
  unfold glA_zcont.
  apply (FRESHA pi (g_want g) s _ cf (map (fun b => bv_unsigned b) bsi));
    [unfold zlen; rewrite length_map; exact Hli| apply gk_bytes_range|]. cbv beta.
  apply (FRESHA po (g_want g * 2) s _ cf (map (fun b => bv_unsigned b) bso));
    [unfold zlen; rewrite length_map; exact Hlo| apply gk_bytes_range|]. cbv beta.
  (* out, size, avail_in, next_in; to __asan_memset(strm + 64, 0, 24) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (glk_wz3 RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HART | rewrite SP2; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo | exact GH | exact ZS | exact MI | lia | ul ]. }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ2 _ _ c5 HA5x) as (ms5 & (m5 & u0 & u1 & u2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 &
                                                    -> & FR5 & STK5 & GH5 & ZS5 & MU5 & WM5 & MI5) & HA5).
  clear HA5x.
  (* what the head writes keep *)
  assert (MU5' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (glA_O2 pi po)) m m5).
  { eapply munch_weaken; [|exact MU5]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (glA_in_O2 pi po _ glA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m5 _ _ tp lo Henv0 MU5' WM5 MI5) as [Henv5a Hfr5].
  assert (Henv5 : envA Σ2 c s m5 (glA_O2 pi po) (wz (usp + -96)) tp lo)
    by exact (conj Henv5a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m m5 _ lo HART ltac:(rewrite SP2; exact LOW) MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ5 : rw_cells asegs m5 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM5 : glA_pm m5).
  { apply (glA_pm_munch m m5 _ PM MU5 WM5). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi5 : u8arr asegs m5 (addr pi) bsi).
  { apply (gk_u8_munch _ m m5 _ bsi Bi MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  assert (Bo5 : u8arr asegs m5 (addr po) bso).
  { apply (gk_u8_munch _ m m5 _ bso Bo MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m5 sp (wz (usp + -96)) [] [] Hfr5 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr5.
  (* __asan_memset(strm + 64, 0, 24): zalloc, zfree, opaque *)
  destruct (asta_unpin RT Σ2 PMb mob _ c5 HA5) as [_ Ho5].
  destruct (gk_split64 m5 (A + 184) jz ZQ5) as (zm & zst & za & zf & zo & zr & ZQ5').
  change [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] with ([C8 zm; C8 zst] ++ [C8 za; C8 zf; C8 zo] ++ [CB 24 zr])
    in ZQ5'.
  apply rw_cells_app in ZQ5' as (ZQa & ZQbc). apply rw_cells_app in ZQbc as (ZQb & ZQc).
  cbn [cells_size csize Nat.add] in ZQb, ZQc.
  replace (A + 184 + Z.of_nat 16) with (A + 200) in ZQb by lia.
  replace (A + 184 + Z.of_nat 16 + Z.of_nat 24) with (A + 224) in ZQc by lia.
  pose proof (proj2 ZQb) as WZb. cbn [cells_size csize Nat.add] in WZb. change (Z.of_nat 24) with 24 in WZb.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMb mob c5 HA5); [| exact Ho5].
  eapply cps_conseq.
  { exact (MEMSETA Σ2 (pin PMb mob) (wz GLK_MS) (wz (usp + -96)) gp tp u0 u1 u2 (wz A) (wz (A + 136)) (wz (A + 200))
             (wz 0) (wz 24) d3 d4 d5 d6 d7 (wz (A + 40)) (wz (A + 48)) (wz (A + 56)) (wz (A + 44)) (wz SHB)
             (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) (wz ((A + 44) ≫ 3 + SHB))
             s11 u3 u4 u5 u6 F fc m5 (A + 200) 24 (Z_to_bv 8 0) lo
             (pin_fdfs_only PMb mob Hfd) (pin_mat_stable PMb mob Hms) eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia)
             ltac:(split; [intros _; split; [exact (acc_sub asegs m5 A 248 (A + 200) 24
                                                          (proj2 (af_acc_live RT AF Σ2 m5 A 248 ART5 INA)) ltac:(lia)
                                                          ltac:(lia))
                                             | left; exists A, 248; split; [exact INA| lia]]|];
                   split; [intros k Hk; right; right; left; exists A, 248; split; [exact INA| lia]| exact WZb])
             ART5 MI5
             ltac:(unfold call_ok; rewrite ESP1; split; [exact STK5|]; split; [rewrite SP2; exact LOW|];
                   split; [lia|]; split; [lia|]; clear - USP16; Z.div_mod_to_equations; lia)). }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ2. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ2 _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & (ART6 & MI6 & WM6 & STK6) & PRES & BZ)
                                              & HA6).
  rewrite ret_pc_even in HA6 by (unfold GLK_MS; lia).
  rewrite ESP1 in STK6.
  (* the env back by law_A_keep: the memset writes inside the state block *)
  assert (AGR : forall a : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -96))) (bv_unsigned a) ->
                  aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -96))) (bv_unsigned a) ->
                  outside (fp_of addr (glA_O2 pi po)) (bv_unsigned a) -> m6 a = m5 a).
  { intros a Hc _ Ho. apply PRES; [exact Hc|]. intros Hin.
    pose proof (outside_in _ _ _ _ Ho (glA_in_O2 pi po _ glA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (HlawA Σ2 Σ2 c s m5 (glA_O2 pi po) (wz (usp + -96)) tp lo s m5 m6 (glA_O2 pi po) (wz (usp + -96)) Henv5
              ART5 (Z.le_refl _) Henv5 ART5 AGR WM6 MI6 ltac:(rewrite ESP1; exact STK6)) as [Henv6a Hfr6].
  pose proof (Lmono c s s m5 m6 sp (wz (usp + -96)) [] [] Hfr6 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr6.
  rewrite ESP1 in PRES.
  assert (CL : forall x, A <= x < A + 200 -> aclient (rt_live RT Σ2) (rt_frames RT Σ2) (usp + -96) x
                                              /\ ~ (A + 200 <= x < A + 200 + 24)).
  { intros x Hx. split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (GH6 : rw_cells asegs m6 A (hd (g_want g) (addr pi) (addr po))).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 A _ PRES); [| exact GH5]. intros x Hx. rewrite gz_head_size in Hx. apply CL. lia. }
  assert (ZS6 : rw_cells asegs m6 (A + 136) (zs_head 0 0 ti no ao to p1 p2)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZS5]. intros x Hx. rewrite zs_head_size in Hx.
    unfold ZSTREAM_PUB in Hx. apply CL. lia. }
  assert (ZQa6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQa]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply CL. lia. }
  assert (ZQc6 : rw_cells asegs m6 (A + 224) [CB 24 zr]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQc]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (ZQb6 : rw_cells asegs m6 (A + 200) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
  { apply gk_rw_zero3; [exact BZ| exact (wr_at_transport asegs m5 m6 _ _ WZb WM6)]. }
  assert (ZQ6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]).
  { change [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]
      with ([C8 zm; C8 zst] ++ [C8 (wz 0); C8 (wz 0); C8 (wz 0)] ++ [CB 24 zr]).
    apply rw_cells_app. split; [exact ZQa6|]. cbn [cells_size csize Nat.add].
    replace (A + 184 + Z.of_nat 16) with (A + 200) by lia. apply rw_cells_app. split; [exact ZQb6|].
    cbn [cells_size csize Nat.add]. replace (A + 200 + Z.of_nat 24) with (A + 224) by lia. exact ZQc6. }
  assert (FR6 : rw_cells asegs m6 (usp + -96) (glk_frame s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ra)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact FR5]. intros x Hx. unfold glk_frame in Hx.
    cbn [cells_size csize Nat.add] in Hx. split; [left; ul| lia]. }
  (* the blocks and the path / message are live chunks outside the state block *)
  assert (LIVEO : forall p n, In (p, n) (glA_O2 pi po) -> In (addr p, n) (rt_live RT Σ2)).
  { intros p n Hin. rewrite Forall_forall in Hlive. exact (Hlive (p, n) Hin). }
  assert (PM6 : glA_pm m6).
  { apply (glA_pm_pres _ _ _ _ _ m5 m6 PM5 PRES). intros [x y] Hiv z Hz. cbn [fst snd] in Hz.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p n] & Epn & Hpn). cbn [fst snd] in Epn. injection Epn as <- <-.
    pose proof (LIVEO p n ltac:(unfold glA_O2, glA_O1; right; right; right; exact Hpn))
      as Hl.
    rewrite Forall_forall in Hout. pose proof (Hout _ (in_fp addr _ (p, n) Hpn)) as Ho. cbn [fst snd] in Ho.
    split; [right; right; left; exists (addr p), n; split; [exact Hl| lia]| unfold GZ_STATE_SIZE in Ho; lia]. }
  assert (Bi6 : u8arr asegs m6 (addr pi) bsi).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bsi PRES); [| exact Bi5]. intros x Hx. rewrite Hli in Hx.
    pose proof (LIVEO pi (g_want g) ltac:(right; left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpi.
    split; [right; right; left; exists (addr pi), (g_want g); split; [exact Hl| lia]| lia]. }
  assert (Bo6 : u8arr asegs m6 (addr po) bso).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bso PRES); [| exact Bo5]. intros x Hx. rewrite Hlo in Hx.
    pose proof (LIVEO po (g_want g * 2) ltac:(left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpo.
    split; [right; right; left; exists (addr po), (g_want g * 2); split; [exact Hl| lia]| lia]. }
  eapply (glA_z2 Σ2 PMb mob pi po bsi bso s m6 F6 fc);
    [ exact Hfd | exact Hms | exact Hli | exact Hlo | exact HA6 | exact FR6
    | exact (conj Henv6a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))) | exact ART6
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr5) Fr6) | exact Hrd | exact GH6 | exact ZS6
    | exact ZQ6 | exact PM6 | exact Bi6 | exact Bo6 | exact Hd | exact Hr | exact Hfc | exact FRS2 | exact SP2
    | exact VS2 | exact CR2 | exact LV2 | exact LK2 ].
Qed.

(** size = 0, from the entry: the frame, malloc(want), in = it, malloc(want * 2), then [glA_z1]. *)
Lemma glA_z0 : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GLK mE)) cf ->
  implMA (gz_look gops gfuel g) sE glA_Q cf.
Proof using All.
  ltac2:(KReplay.run1z (kr_t_PGzlookOkA ()) [] "#JuTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5p'6p'7g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig002;Q!tA$2gS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g003LS1?p-0pB1000g004BS1@g0057S1Af1O1g006RS1Bf2!s2$7mS1Cf4!s2$<ES1Dp,2RTp,2Σf4g009XS1Eg00=[S1Fg00>bS1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00@<S1HQ19p,4addrg00@bp,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g00B9S1Lp,2mEOSO2f3O5g00CPg00E:S1Mg00EUS1Ng00;gS1OQ!tV%PQ1MQ!s<$F1S1QQ1Jg00FNS1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg00FlS1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$GIS1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g00GeS1dg00HBS1e!yw$2spO2S1f!v07!wa,gO1S1hO1S1iO1S1jO1S1kO1S1lO2S1mO2S1n!t8%Q1QQ!st&!~#$oO2g00HlS1!t6$q!sL$Eg00:2S1rg00JHS1s!sY$oO2Q1OO3S1t!sr'dg00JhS1u!|k,O2S1vg00L@S1wO2!u`+x!tK%!u`'M[S1yO2S1zQ!tn%{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2!tB$PQ22g00O5S23g00PMS24g00QdS25p,5nstepg00S;S26p,2Stg00TWS27g00U7!}Z3O3S28Q1rO2S29g00VNg00WfS2:!sb$O1!~354gopsp,5gfuel!~B$7S2!~&$Eg00Y9S2<f6O:f0!tz%!u'$_Q21Q23Q24Q!tt,Q!to&Q29Q!sg&Q2<f:!sb%!sY$1MQ1cQ20!sbK>!sb%!sY$1MQ1nQ1~!sbKB!sb%!sY$1MQ1qQ1}!sbKF!sb%!sY$1MQ1tQ1|!sbKJ!sb%!sY$1MQ1xQ1{!sbKN!sb%xQ1{g04LO!zz%Q1rg022i!w|,g024?!#7F92=O3!{<%2>!sf$MQ1NQ1Og02:n!sZ;?O2Q1NQ2?Q1XQ!#5<%2Q1TO1S2@O1S2AO2S2BO2S2CO2S2D!|d'2DZ!z<-2g02F1!s7,Q2=O3g02GE!sK/O3S2E!}#&2?!#5pB!#4`5S2FO1S2GO2S2Hg02T5!uN;IO2S2JO2S2KO2S2L!}'%2>Q2L!wZKS!wZ$!sY%1MQ2DQ2K!sbKW!sb%!sY$1MQ2EQ2J!sbK[!sb%!sY$1MQ2HQ2I!sbK_!sb%HQ2Ip,5Hlawsg00Z_Q24!sU$!vM+Cl!#>0%p,3envp,5framep,6clientO8!#:b$\;!sa83envO5S2M!sL%]Z!sL@N!sL%_5!tR@O5S2O!sP%`V!ss:4S2P!sI%b2!uJKO7S2Q!s[%cS!s[CO6S2R!sS%do!uK@S!sL%fJ!sL<!tO+6S2T!sT%gm!sQ&!sK$!sE&3S2U!sE%iO!sE9V!sE%k2!sE9W!sE%lT!sE9X!sE%n7!vMB!xi'6S2Yg00oY!uPD!sZ,7S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2f!{GKd!{G%MQ2f!|'$NQ2e!sbKh!sb%!sY$1MQ2OQ2d!sbKl!sb%!sY$1MQ2PQ2c!sbKp!sb%!sY$1MQ2QQ2b!sbKt!sb%!sY$1MQ2RQ2a!sbKx!sb%!sY$1MQ2SQ2`!sbK|!sb%!sY$1MQ2TQ2_!sbJp+01A!se%!s\$1MQ2UQ2^!seNE!se%!s\$1MQ2VQ2]!seNI!se%!s\$1MQ2WQ2\!seNM!se%!s\$1MQ2XQ2[!seNQ!se%!s\$1MQ2YQ2Z!seNU!se%YQ2Zp,5HenvEg011=S2g!}vB7cl_livep,9cl_!}W$s!#FL+p,1c!t6$p,2mEg012Z!#<'47dblocksp,7i!s0%g0145S2hQ28p,1gO2S2iO6S2jp!#Pj%tp!#G?$@Q1M!tX'!t8/Q!sQ57S2kQ!#@p%:!s>$Q1HQ19g014W!#>e$lQ1Mg0163S2mQ2!#Fm%!#F^%nQ2ng016TS2oQ27Q1!s?'pg016kS2q!s9%!#R2'17KS2r!sj+f0O3O1S2sg017hS2t!s@0S2uO4S2vg018ES2w!#J-/2xO3i202pnpB0120S2yQ2jO3S2z!u#%9^S2{Q2p!wT/1cO1Q2xO3S2|!y$${!u+%g01:7S2}O2S2~!w{11cO1g01:VS30!tO031O3S32g01<1S33g01<KS34Q2pQ2xO2S35g01<kS36Q!s<$!tV3O2S37!sA$nQ2jO2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!zxNZ!zx%kQ3>!u]$lQ3=!seN^!se%!s\$1MQ2zQ3<!seNb!se%!s\$1MQ2|Q3;!seNf!se%!s\$1MQ32Q3:!seNj!se$!s\$p,6HcallEg01=BS3?!}:/2mE!{t'loO5!yK%>[S3@!#<[$!sE$loQ1fO4S3AQ!#Jg%!#QZ$zQ1fO2S3BQ!#LF%tO2S3CO2S3DO2S3E!u#No!u#%AQ3!#H`$xQ3D!seM23!se$!s\%1MQ3BQ3C!seN7!tL%!s\$!uB'!seN;!tL%qQ1tp+01H!#3xBfRO8g01?oS3F!w-'O2p,4Hstk!v|'QQ1lQ1yO2p,8stack_ofg01KBS3G!|G%H!sQ/!sL1OJS3IO1!sc0Q!s^'J!s^19c!s_,4N<S3K!s_;L!s\-;init2_!sJ$!sT9MO2S3NO2S3O!#L]$3HQ3O!vuN!#=L$!s\%1MQ3JQ3N!seN!#=L$!s\%1MQ3LQ3M!seN!#=L$!s\$p,4Hres!sl$3p,5f!u^%IO1!s3,!uk&P!vz'Op,5cr!sN'O2S3Q!w=-Qg01PgS3R!#RC,!s%_8O!#^M63S!s=7O1S3TO1S3UO2S3Vg01QDS3Wg01R[S3X!t{%Y!u52!s5,!u_&ZQ33Q36g01T>S3[Q!s%$g01T]S3\!t3%]O1S3^p,5lv!u~/_!s8,!sr&`O2S3aO2S3bO2S3c!w/$PQ3b!wuN!#WY$!s\$p,3Hb!xb$!wR,3crAO2S3dQ1`!s4%!s+$LO2S3eO2S3f!xI$3lvA!s+$!s?$gO2S3h!t\$fQ3g!t\N!#T[$3f!sb$dQ3e!seQWO:!#kU$f0!se+!uL$Z!yZ,3Y!uL'!u@,i!w[%Q3^!uA%O2S3j!uF,kO2S3l!tb$iQ3k!t_N\!uF%iQ3kg03A4S3mQ1rQ3WQ3XO1Q1r!{?+Q3Vf0!tb&!tj-i211zpB0121f1Q3Ug04O]O6!s]/Q!zO%n!sa3g04Q?Q2mQ2pQ2p!uw&2t!#B3$f0O3S3o!#d;&3pg01AES3q!t$'Jg02UPS3rO2S3sQ2r!s^/tO2Q1`Q3oQ1JO2O2O2S3ui222iv!tz$2S3vg01A_S3w!#Et&!#CK%3CE!#F-Fp,1gO6S3xO3S3yO3p,4HAlo!tD$s!u+&Q1f!#B]$C4Q1:!#ER$f0O2S3zp,2spg01CP!s0$O1O4!#E}'spQ3zO3g01E5S3{Q1Qf1g01FSS3|Q1kO1S3}O2S3~g01G1S40!up$fO2S41!#`\$f1Q1fO3S42eQ42g01GKS43Q3k!v['R!#j%,44g01H2S45!yr&1O2S46Q!s6&L!s6%7g01HRS48Q2}!y8$3Q45Q1`g01I7S49Q3jQ46g01IYS4:Q2}!s%&1!w^&g01J?S4;Q45!s%&1Qg01J_S4<Q3^Q44Q!u?%44O2S4=!tZ%Q!tc,!sE'!tt0>OB!ts%!t|-!sO1!u5&?O<S4@f6O4Q47Q43Q3PQ1`!sK$!#8D,O1S4A!s;0G!s;%BO2S4CQ!ut4Q49!sg0Q4A!tM'!{O$!sm-Q4B!sA'!st$DO<S4EfFO4Q4C!t`$:!t`%Q35O1S4FQ1Q!s4$7O1S4G!s1$8O1S4HO2S4IO2S4J!t_8Q35Q4F!t:'FO2S4KQ39Q4IQ!w_7Q!wZ1Q4<Q37Q4G!sg'GO2S4LQ38Q4H!s:'!tQ$MOBO<S4NfjO4Q4J!u9$!#42&47O2S4Og01N;S4P!#4E%!s?$g01NdS4Q!s:$iQ40p-0Q3iO2Q1E!s1%Q3iO3eO3Q4@O6!#5t$O4S4RQ4O!t3$!#5`$4Q2~Q3!xK$S!#=D24Tg01L_S4U!~f%!vh%4SO1S4V!wF&W!s9$U!sV%X!vh94TQ4W!vTK4SQ4V!v@'VO2S4Y!xo5DOBQ4U!tI'!zi+!tW+ZO<p,4HfkEO4S4[Q4X!ui$!#:J&!zq&!{x'!{I0\O2S4]Q4P!#:s%3fQ4\Q4Q!s5$f!w/'f!w/,fQ3f!w/&!{>8!}74>!|z6?O<!wk&NO4S4^Q4]!u$$cQ1MQ4C!u-$Q!s+$Z!wP'4!|p%!#>{,1S4_O2S4`!s@0!}2&aO2S4bO2S4cO2S4dO2S4e!u]$PQ3b!|K$dQ4E!s8$QQ3aQ3QQ4c!uo$!s%$!uo&Q!uo,QQ3Q!uo&PQ3ZQ3`Q3ZQ4b!sZ$Z!s2$!sZ%Z!sZ,ZQ3Z!vK=Q3_Q4`!|nL!#5E$=!u{0Q4_!x}'_O2OB!u~0Q4a!sC'aO2O<O6O6O6!#F=%O4S4fQ4eg01U<S4g!wc+1`Q1O!y<2hQ4g!w%4i!sQ'!w2$jQ4g!|;&k!s?'!{6$l!sb%!#5q0m!sI'!|d$n!t,0!xJ&o!sI'!xS$pQ4g!#5:%q!s?'FO2S4r!t,0!sb&s!sI'AO2S4t!ti$U!uR-!|H+uQ!up&A!up3!#8z%v!tF$8O1S4w!sG'HO2S4x!s?$7O1S4y!s?'GO2S4zg01UaS4{Q1YQ1]O2S4|!#uB$Q1YO2S4}!sU&1]!#u5$1OQ1^O2!#Ci$S4~!s/&50!sN'YO2S51g01VIS52g01VeS53!t,%f1O3pB0000i232HapB0123S54Q51Q52!si'^O2S55!t$%pB1!sI$6g01WIS57fF!$#[%`Q1OfF!s0'!s;$S58!s4'sfH!s9$!ty'!s+%Q!u_&RQ18O1S59O2S5:Q!u\+59!u\,XQ1Y!s7$S5;!ug+5<!s/'=!u&&!uR%59!uR,!uL'>!uL0!sk,!uI'?!t\&2AO2S5@!tT,2A!tT+2B!tI,A!s/'B!tI02A!tI5C!tI02BO2S5D!tL1EQ57Q1J!v&$5O1S5FO2S5G!v^'JO2S5H!u2'!w,-sQ1J!s7$S5IO2S5J!v~/S5Kf2Q40g01X:S5Lg01X`S5M!y0'O2Q4}eS5NO1S5OQ5Af5Q!s3%PQ5<f9!s3&QQ4~Q!#B5,YAS5Rg01YaS5Sg01ZMS5Tg01[9S5U!sI%[bS5VQ1rQ3[Q3^O1S5WO2S5XQ!sG$Q!sB&]O2S5Y!s4'\O2S5ZO3S5[O3g01\KS5\O2g01]7S5]Q5SO1!s?$]WS5^!s5$g01^7S5_!sz$!s+3g01^US5`Q1rO1f3g01_3S5aQ1rf3O2S5bO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S5cO4O4f1!sU,g01_QS5d!s5$g01_oS5eg01`SS5f!s;'a>S5gg01a]S5hQ5hg01b=S5ig01b]S5jQ!sQ&Q5gQ!sG$Q!sB$cAS5k!u8%clS5l!s1%dOS5m!wK$2Q1SO1S5nO2S5og01e2S5p!sA$RQ3!sA$qO2S5r!vM$eUS5sg01f<S5t!uW$!sl%!u{$uQ!s_&lO2S5vO3S5w!uS$f_S5xO7g01g?S5yQ5hO1Q5e!u$7Q!u?9Q!u:$Q!u5$Q!t7,!~w$zO3S5{Q5s!s<'!#W_`3TO1!s$KS5|O2S5}O4Q5xO7Q!uR`!u3%bO2S5~!uD$o!s}nOO2S60g01gaS61!w}'iO2!t22g01hHS62!t7U60!u'$!wh13}O2S63O3S64!t8+!sl@4Q6!tS$lS65!u6-YO2S66Q19O3S67!sq&O7O8!s$%g01iO!s},iO2S68g01j1f0!#4e&jcS69g01kCS6:O2Q1EQ!s6%cf0f2O2Q6:O3dg01lO!vQ%f1O3O4S6;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9S6<Q!#BI'1`Q1Qf1Q!|~$6=Q1df0!|Z$!#I}&f1!#;f$5|!s8&bf3O2S6>!#9H$f5O2!#\J'Q1Qf4!wE&!$4,%6?Q5;!#;}2!s+2127!s+$8!s+$9S6@f0Q1J!#gF$Pp+02bp+02kp+033p+03;O7i2:7__arith!uv$:i2;8__sat104!s8$;i2<!s8'1!s8$<i2=7!s8$99!s7$=i2>!s7&7!s7$>i2?!s7&8!s7$?!sN'@!sq'0!s8$@!sw'A!s>'2!s8$Ai2B!s8'3!s8$B!t['C5cstr!tG%Ci2D!s5$!t4%Di2E!s5$!tT%Ei2F!s5$6!s5$Fi2G!s5$5!s5$Gi2H!s5$!u]%Hi2I!s5$!t=%Ii2J!s5$!t^%Ji2K!s5$!ux%Ki2L!s5$!u<%Li2M4cstr!s4$Mi2N5Hres!sC%Ni2O4HbN!s4%Oi2P5HfkE!s5%Pi2Q4HbZ!s4%Qi2R5Hbd!sC&Ri2S4Hfk!s4%Si2T4Hlv!s4%Ti2U7heq_us!{-%U!yT,3~!yJ%3~!yJ&e!|?%1rQ1eQ19!#[U$!sM$O2Q3~O3Q2mQ2nQ2yQ1EQ5^Q2nO1S6Af1Q2jO3Q2oQ2pQ!#yk&Q1JQ1VO4S6B!#xB$6C!zA%fq!}M$AQ5]!sh&D!#y1$6EQ6EQ3mQ6AQ6D!sH$^Q2np-0f0Q52g03APS6Fi2V1ln10112V0002!s%$!s#$i2W1e!}+$Wg03AmS6GQ2jf0O6Q6Fg03BIS6HQ6Cf0O2i2X2H!vC%Xi2Y1H!s^$Yf0O!~2%YQ2nQ6A!uK2!#_k%Q!#|3-1O3O1S6IQ!#|--1O3S6JO4!uq&K!vY+!s@%L!uy'RQ2nf3f2O3!vb%!s=/4f3!s=&g03BhS6M!v8$A!v8+Q6Af0f5f0i2Z1p!v1212Z12V!v+%!sw&5f4!sw$!v0$!t8$f4Q3xO3Q!t%%!uh%!t%%2nf0f7f1!s|E6f5!s|%1!s|%2nf6Q2q!v&+Q1IQ3rO4S6N!uW%2nf7Q6NO3f0!s5&8!s5$g03D]S6O!tV$NQ2n!tr&9!tr$S6PQ!vf/;O3Q!yi$12X!s+$Y!#58&012Z!sa&8!sa$f0Q6PQ6OQ6AQ3x!xDH!t_$O1!xB/!s9%!x@'QQ6L!tN4012VQ6Q!|6,!tL$1i2[2H!#8k$[i2\2H!yy%\f:f0O!#3|$[!s8$Xf9!s8+X!zO/2!s00!sd&0f2!#JZ%12\!sf%!sZ%!tW%i2]1x!s1$]f3f2f1f0O4n2002!x>%0102014112]!s7&00Q6A!vX&0!zN%!}k'!uR&2jO1f0Q4!sO$2jO2!ta'Q6Cg04RoS6RQ2?Q!#ff'3!#ff$6SeQ6SQ!#fa$47Q4@f8!#cp-4CQ4EfH!#bI-4JQ4Nfl!#`I%!#_B$!#\]$!#Za$fQ4eQ!#VJ,4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ!#TM,!#T=04vQ4wQ4xQ4yQ4zQ4|Q50Q54Q56Q57!#QB%!#Qj%HO2Q!#Q_-J!#Q_65@Q5BQ5CQ5EQ5GQ5KQ!#MF$6!#M9$6T!#M9%!#Km%Q!#Kf%!#J`%1O2S6UQ!#JK%!#DAXu!#GS+2G!#D1'S6V!#E@+!sfK!#H;$2FO1O1S6WO2S6X!#B|&8Q68Q6;!xs$!#;h$!#;}$6!yG$!$3Y$`f0!tR$S6YQ1`f1Q6W!#SS/7f0Q2?p+02QO!#<6$:!s+$A!s+$=!s+$>!s+$?!s8-!#>R%!sP-C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#;r'3WQ2?O1S6ZQ3UO3Q6RQ3!{j$!#FN$[!{r,4!{r&\eQ6\!{r09!{r5I!{r5m!{r~!{rLI!{r/I!{r2K!{rNQ!{k+!s%+5RQ5Sg04TQS6]Q5ZQ5T!#UW&Z!#UL&[Q5WO1S6^O2S6_O3Q5\O2O2!|X'O3!|Z,!#U=8Q5bf4!#Tu,!s22!sO/!#U/%4!}M&4O2S6`O4S6af4Q!#U94S6b!}jC!}5/!~4W!#O9$6O2S6c!}W$!#TO$oQ5vO3S6d!~E+e!t6a~Q5sQ6c!su+f!su`60Q!#QF+!$c'$gO1S6!s'$h!#4K,i!#4KGg03o_S6j!tx$uQ66O3S6k!u$$!#4F+!s$%!#4L@!s+$8!s+$9i2^4__x4!s4$^Q!zU/!#4e$3Q1df2!#XG$6!s'$!#h#$b!y-%n!#N_%!wb$!#|T$Rf4!~c$!#5F0!#NOC!s+$^!#NR-!#5t%Rp+02o!#NU,!#L=$!#6'~!#6'u6[O1S6pQ3UO3g03E;S6qp+02hO1Q1?g03F1S6r!$>%,+02j!se$FQ!$qD8p+03:p+039p+038p!$qM'Q1Kp+037p+036p+035p+034!v`+2p+031p!$q'Up+030!wU'2np+02mp+02lp+02kQ!$q8,S6sp+02ip+02eO6Q!$s{-g03GJS6t!uY%!u}%iO1O2Q!s[&O5Q3m!$&R'1:!sd0Q!s_%lf2!v}&!v>+f0!v;1<!yE$!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2_2sp!}0$_f0!$,]%7O2S6uf6!vR2!ul&kf1!ul3Q6u!um1!uh&!u[$!um3!uh>!u4$!umZ!y/=!um3jO5g04U=p,1gp!$4^,kp,4Hsz0!#>u+8!#>u%veQ6v!#>u/=!#>u4M!#>u4q!#>u~!#>uJM!#>u-M!#>u1O!#>uSp-0Q!#Ge5!#G[D!#c|Y61Q5u!#:E'wg040BS6x!s[7f3O6O7S6y!#:j'6w!#:#Bi2`4__p!#O}$`!uS&1!$n5%f0O2S6z!{W%!s7$1O2S6{!#963`f0Q2C!#8{%^O!#]8$!#8l~!#8lig03H^S6|!~C'AF!$=m&p,5Hnobsp,2Stg01lnS6}!#T?$O1g04VcS6~Q!$wABQ2?O6S7!~^$EQ!sg,!$>p$1@!$?4<!sR,Q!t6G6[O6S71f1!t36g04X:S72p,1gf5f2f1Q2<f0O6i2a2c!#Us$ai2b2s!s2%bi2c2po!s2$cf0O:i2d2c!y8%di2e2s!s2%ei2f2pi!s2$fS73!#;z'lf!#5v2!#6V$8O2!#8l~!#8lmQ1Fg02H\S74Q1:Q6}!%1z&5O1O1S75O1!{j%S76Q76Q!sM%1:!s/~!s/>1!$_m$Ff?g03J9S77g03KMS78!$_z&4Y^S79O2S7!$Aa%Q1QfH!#l/$7;!w]/!%2+$Q1K!sN+!#~&&!#ts';!#~6$7<O1S7=!#tY%7>O2S7?O2S7@!sa&2!s4$A!%2D-f4!s}=!su$BO1S7C!sz$2S7DO2S7E!xT,!sc:Z!#v/%2S7FO2S7G!um'3LaS7HO2S7I!sa+g03N4S7JQ7DQ44O2Q7HO2O2S7K!yK,!t6,7JQ7F!sN1L!%4k%!#]o&Op+03>!w0+[8S7MO2S7Np+03=Q5yQ1:O1S7Of>g03OoS7PQ24O1O7O3Q1Mg031kS7QQ24f>Q7;g03QM!{t,!{NS2raO<S7RO4Q1MQ3@!s}$!$\~$7;!s;%!t:'1Jg033CS7Sg026lg028C!#3f41gO4S7TO1S7Up,3nxtg02Z>Q!s9%Vg02]0!s\;Wg02<E!sD;X!#d'35^Q1rO1g030T!s\;YO3O1S7ZQ1OQ2?p,3inpp,4outpg021P!s^;[p,3howp,5startp,3eofp,4pastg02a6!s_;\g02bN!sD;]p,3rstp,4skipg02fX!sQ;^g02=Z!sD;_g034!sD6!$m5%1gO5S7`g0362!si7!u@$d0O5S7a!s2%1OHS7bO4S7c!xd/7?g038dp,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S7dO4S7e!zh%RjS7fQ5R!#p|0dfHQ1lO2fHO4Q5]Q2pO1S7gO3p,2mEf>!{N'T@S7h!$`J&!s=$3F!tc$O2S7iO2S7j!$P_$!s$%i2g3t6'pB012gO2i2h3t5!s5%hO2i2i3t4!s5%iO2i2j3t3!s5%jO2i2k3a7!s5%kO2i2l3a!sq&lO2i2m3a!sq&mO2i2n3a!sq&nO2i2o3a!sq&oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!sD&rO2i2s3t!sD&sO2i2t3t0!s5%tO2i2u2m!s4%uO2i2v3ms!s5%v!#HO$+02if0Q1F!#<-79!#<-2=!#<3,!#<-2:!#<3A!#<-Y3!#<3;!#<-+f0O3Q3m!u75:!u73>!u<-!u73;!u<B!u7Z4!u<<!u7,Q1Fg03UVS7kQ24Q1FQ74Q!#>$~!#>$TQ77Q78Q!#=f-K!#=f%l!#=f87@Q!#<{3!#<K/7GQ7IQ!#;N/!#;38AQ!#:{$@Q7Of>Q!#:n0!#3o+lQ!#9}8l!#9}%!#4E$e!s+$!#3[6K!#3[$KO4Q!#3S0!#3,0!~~'!~w'!~p'!~i'!~b'!~['!~T'!~M'!~F'!~?'!~8'!~1'!~&'!}{'!}u'S7m!}q%S7nf0O3i2w2ms!s9$wg04\R!#Js+Q1JQ!#<+&Q7VQ7WQ7XQ7ZQ2?Q!#:7?Q7\Q!#9Y1Q7^Q7_Q7`Q!#87'!#7j@p+02ep,3HA8p+02a!%PC$:!wS$!#<,/p,2ni!#]|&!}[Cp!}X~!}X<!$v[%5HartEp+02Mf7fl!#WV+:!#WV$7oeS7pQ7o!#WY/?O4S7q!#W\2OO4S7r!#W_2sO4S7s!#Wb~!#WbH!$J|%7t!#We%O!#We1Q!#We5S7u!#o_G!#xO3!#n8$c!#mn/7v!#xZf!$Bj-!%SV%2S7w!#mQ$7x!#X+&7!#W_+7y!#j`HS7z!#37&`f0Q1df1!$:3+f1Q6lO2S7!#WW48S7|f0fV!{l%+035!#W[~!#W[pp+0!s'%]!$j7%g03XD!#Wi-!%$5+!|9%O5p,5Hheadp,3HzsQ!|+%!{t%!{d%!{T~!{TI7tQ!zwG!#_^k6w!zyD61Q!$Cl$66Q11Q2@O1O3!$Cc'S7}!zm,}!zmCS7!}-%MQ6zQ1Nf0Q2B!ze%MQ6{Q1Nf1!s8&!zj/S80!$$0'`O!$$0~!$$0of^p$1Df1!$2p$!$26'wQ1@!#jp6mf3O2!#BD~!#BDnI!#BD$81!#BD~p+03?!#BD%>!#BD?81!#BD881!#BDII!#BD$I!#BD~!#BD]!s-$vf0O5g03ZIS82!yU4nf4!yU~!yUrJ!yU&3!yU~!yU$@!yU&?!yUA3!yU:3!yUJJ!yU%J!yU~!yUf1f0O!y,%F!s%$MQ7nf0O1!#4<6o!$Q`$!x0$0O2S84f2O5!sq&wO2!sm1m!si630f6O2Q84f3!s_,!#lYG!#m@&73f!%<L%!t4%!{?~!{?kM!{?&5!{?~!{?$C!{?&B!{?A5!{?:5!{?JM!{?%M!{?~!{?_!z572f8!z5%5O!$Yc%!yO~!yOX@!yO6N!yO&6!yO~!yO$D!yO&C!yOA6!yO:6!yOJN!yO%N!yO~!yOs3f9!#5I'1O2S87f6O5!#4`R!%IG$!z1~!z1XB!z16P!z1&8!z1~!z1$F!z1&E!z1A8!z1:8!z1JP!z1%P!z1~!z1`!y&~!y&XC!y&6Q!y&&9!y&~!y&$G!y&&F!y&A9!y&:9!y&JQ!y&%Q!y&~!y&]!#4367f=!#43'5O2S8:f:!#43T;!%I<,!z/~!z/RE!z/6S!z/&;!z/~!z/$I!z/&H!z/A;!z/:;!z/JS!z/%S!z/~!z/W!xq~!xqPF!xq6T!xq&<!xq~!xq$J!xq&IQ7Of?!xq9?Q8<!xq2?!xq&<!xq&!sN&1JQ7b!s917?Q7dO4S8=!y6<T!y6%T!y60?!tP&!#~U+?!#~U'?O2S8>!yR/!yT~!yT8!#4U6;fA!#4U'9O2S8?f>!#4UT?!#4U,!zY~!zYIH!zY6V!zY&@!zY~!zY$L!zY&KQ7OfA!zY9AQ8@!zY2A!zY&@!zF/A!zY5A!zY,A!zY<V!zY%V!zY0A!zY4A!zY+AO2S8B!zY~!zY>!yC~!yCGI!yC6W!yC&C!yC0>!yCuM!yC&LQ7OfB!yC9BQ8C!yC2B!yC&C!y0/B!yC5B!yC,D!yC<W!yC%W!yC0B!yC4B!yC+BO2S8E!yC~!yC<!#4n6?fE!#4n'=O2S8FfB!#4nTC!#4n~!#4n@!zH+K!zH6Y!zH&G!zH0@!zHuO!zH&NQ7OfD!zH9DQ8G!zH2D!zH&G!z5/D!zH5D!zH,H!zH<Y!zH%Y!zH0D!zH4D!zH+DO2S8I!zH~!zH6!y2~!y2>L!y26Z!y2&J!y20Af=!y2sP!y2&OQ7OfE!y29EQ8J!y22!%~5%8J!xw/E!y25E!y2,K!y2<Z!y2%Z!y20E!y24E!y2+EO2S8L!y2~!y24!#4L6CfI!#4L'AO2S8MfF!#4LTG!#4L~!#4L7!z7+N!z76\!z7&N!z70Cf?!z7sR!z7&QQ7OfG!z79GQ8N!z72G!z7&N!y|/G!z75G!z7,O!z7<\!z7%\!z70G!z74G!z7+GO2S8P!z7~!z7-!xy~!xy5O!xy6]!xy&Q!xy0Df@f<!xyqS!xy&RQ7OfH!xy9HQ8Q!xy2H!xy&Q!xf/H!xy5H!xy,R!xy<]!xy%]!xy0H!xy4H!xy+HO2S8S!xy~!xy+!#4&6GfM!#4&'EO2S8TfJ!#4&TK!#4&~!#4&-!y~+Q!y~6_!y~&U!y~0FfBf>!y~qU!y~&TQ7OfJ!y~9JQ8U!y~2!$~^$Q8U!yk/J!y~5J!y~,V!y~<_!y~%_!y~0J!y~4J!y~+JO2S8W!y~~p!#3q~!xh,R!xh6`!xh&X!xh0GfCf?!xh,;!xhfV!xh&UQ7OfK!xh9KQ8X!xh2K!xh&X!xU/K!xh5K!xh,Y!xh<`!xh%`!xh0K!xh4K!xh+KO2S8Z!xh~p!#3`6KfQ!#3`'IO2S8[fN!#3`TO!#3`~!ym/T!ym6b!ym&\!ym0IfEfA!ym,=!ymfX!ym&WQ7OfM!ym9MQ8\!ym2M!ym&\!yZ/M!ym5M!ym,]!ym<b!ym%b!ym0M!ym4M!ym+MO2S8^!ymy!xW~U!xW6c!xW&_!xW0JfFfB!xW,>f:!xWdY!xW&XQ7OfN!xW9NQ8_!xW2N!xW&_!xD/N!xW5N!xW,`!xW<c!xW%c!xW0N!xW4N!xW+NO2S8a!xWw!#3>6Of!%96&F!yy%bfR!#3>TS!#3>x!y\+W!y\6e!y\&c!y\0LfHfD!y\,@f<!y\d[!y\&ZQ7OfP!y\9PQ8c!y\2P!y\&c!yI/P!y\5P!y\,d!y\<e!y\%e!y\0P!y\4P!y\+PO2S8e!y\q!xFuX!xF6f!xF&f!xF0MfIfE!xF,!#8W$!xFa\!xF&[Q7OfQ!xF9QQ8f!xF2!'&0$Q8f!x3/Q!xF5Q!xF,g!xF<f!xF%f!xF0Q!xF4Q!xF+QO2S8h!xFo!~t7SfY!~t+!t@$ifV!~tUW!~tp!yK+Z!yK6h!yK&j!yK0OfKfG!yK,Cf?f;!yKb^!yK&]Q7OfS!yK9SQ8j!yK2S!yK&j!y8/S!yK5S!yK,k!yK<h!yK%h!yK0S!yK4S!yK+SO2S8l!yKi!x5l[!x56i!x5&m!x50PfLfH!x5,D!#7|%!x5__!x5&^Q7OfT!x59TQ8m!x52T!x5&m!wz/T!x55T!x5,n!x5<i!x5%i!x50T!x54T!x5+TO2S8o!x5g!~R7Wf]!~R+UO2S8pfZ!~RU[!~Rg!y:+]!y:6k!y:&q!y:0RfNfJ!y:,FfBf>f:!y:`a!y:&`Q7OfV!y:9VQ8q!y:2!$kw$Q8q!y#/V!y:5V!y:,r!y:<k!y:%k!y:0V!y:4V!y:+VO2S8s!y:a!w|c^!w|6l!w|&t!w|0SfOfK!w|,G!#7I'!w|]b!w|&aQ7OfW!w|9WQ8t!w|2W!w|&t!wi/W!w|5W!w|,u!w|<l!w|%l!w|0W!w|4W!w|+WO2S8v!w|_!~07[fa!~0+YO2S8wf^!~0U_!~0^!y%+`!y%6n!y%&x!y%0UfQfM!y%,IfE!#Cs%!y%]d!y%&cQ7OfY!y%9YQ8x!y%2Y!y%&x!xn/Y!y%5Y!y%,y!y%<n!y%%n!y%0Y!y%4Y!y%+!ww$z!y%Y!wkZa!wk6o!wk&{!wk0VfRfN!wk,J!#6n,!wk[e!wk&dQ7OfZ!wk9ZQ8{!wk2Z!wk&{!wX/Z!wk5Z!wk,|!wk<o!wk%o!wk0Z!wk4Z!wk+ZO2S8}!wkW!}f7_f!&2C&Ff]O2S8~fb!}fUc!}fU!xp+c!xp6q!xp%90!xp0XfTfP!xp,LfH!#Bv'!xp[g!xp&fQ7Of\!xp9\Q90!xp2\!xp%90!x]/\!xp5\!xp+91!xp<q!xp%q!xp0\!xp4\!xp+\O2S92!xpQ!wZQd!wZ6!&C^%9!$qY0YfUfQ!wZ,M!#6;-!wZZh!wZ&gQ7Of]!wZ9]Q9!$qY2]!wZ&3!wG/]!wZ5]!wZ,4!wZ<!&L>$fr!wZ0]!wZ4]!wZ+]O2S95!wZO!}D7cfi!}D+aO2S96ff!}DUg!}DL!x_+f!x_6t!x_&7!x_0[fWfS!x_,OfK!#Ay+!x_Zj!x_&iQ7Of_!x_9_Q97!x_2_!x_&7!xL/_!x_5_!x_,8!x_<t!x_%t!x_0_!x_4_!x_+_O2S99!x_I!wIHg!wI6u!wI&!%IX/f\fXfT!wI,P!#5`-!wIM4!wI/k!wI&jQ7Of`!wI9`Q9:!wI2!'br$Q9:!w6/`!wI5`!wI,;!wI<u!wI%u!wI0`!wI4`!wI+`O2S9<!wIG!|z7gfm!|z+eO2S9=fj!|zUk!|zC!xN+i!xN6w!xN&>!xN0^fZfV!xN,RfN!#@|+!xNM6!xN/m!xN&lQ7Ofb!xN9bQ9>!xN2!'hR$Q9>!x;/b!xN5b!xN,?!xN<w!xN%w!xN0b!xN4b!xN+bO2S9@!xNA!w8?j!w86x!w8&A!w80_f[fW!w8,S!#5,-!w8M7f3!w8,n!w8&mQ7Ofc!w89cQ9A!w82c!w8&A!v}/c!w85c!w8,B!w8<x!w8%x!w80c!w84c!w8+cO2S9C!w8?!|X7kfq!|X+iO2S9Dfn!|XUo!|X:!x=+l!x=6z!x=&E!x=0af]fY!x=,UfQ!#@#+!x=M9f5!x=+40!x=&oQ7Ofe!x=9eQ9E!x=2e!x=&E!x&/e!x=5e!x=,F!x=<z!x=%z!x=0e!x=4e!x=+eO2S9G!x=9!w#6m!w#6{!w#&H!w#0bf^fZ!w#,V!#4R-!w#M:f6f2!w#'1!w#%40Q7Off!w#9fQ9H!w#2f!w#&H!vl/f!w#5f!w#,I!w#<{!w#%{!w#0f!w#4f!w#+fO2S9J!w#7!|67ofu!|6+mO2S9Kfr!|6Us!|61!x++o!x+6}!x+&L!x+0df`f\!x+,XfT!#?&+!x+M<f8f4!x+'3!x+&2Q7Ofh!x+9hQ9L!x+2h!x+&L!wq/h!x+5h!x+,M!x+<}!x+%}!x+0h!x+4h!x++hO2S9N!x+1!vn,p!vn6~!vn&O!vn0efaf]!vn,Y!#3w-!vnM!#\^$1!vn%4!vn&3Q7Ofi!vn9iQ9O!vn2i!vn&O!v[/i!vn5i!vn,P!vn<~!vn%~!vn0i!vn4i!vn+iO2S9Q!vl1!{l443fy!{l+qO2S9Rfv!{lUw!{l/!sr$r!wv5p+01A!wy$!wv0gfcf_!wv,[fW!#>0+!wvM!#g[$3!wv%6!wv&5Q7Ofk!wv06OQ1F!tj9B!ye&S!tm0hfdf`!tm,\!}W/!tmM!#Xf%!tm%7!tm&6Q7Ofl!tm,!%A?&!y'$m!td&C!td&T!ys$S9U!yv,m!yv&T!yc/m!yv5m!yv,!$Ev;!t9%1lO2!s0$!y|0m!y|4m!y|+mO2S9!$E|,S9X!z#97f!u=$YQ87fz!yxU{O:S9Z!y{%!s+%i2x3m!&0t%x!uc,lQ9S!}>2l!vF&S!v3/l!vF5l!vF,[!vF?B!vF+B!vF0l!vF4l!vF+lO2S9\!#5229UQ9X!vL19Y!|P%!zb9D!|N5jfffb!z_,^fZ!#>@+!z_M!#f;%!z_%9!z_&8Q7Ofn!|N-2!x%$!wN'f0!vW&o!tl&E!tl$!wD2p!wD%!sH%F!u6%!w;-p!wN5p!wN,]!wN?F!wN+F!wN0p!wN4p!wN+pO2S9^!wL1!tv%q!tv/G!tv4q!tv5q!tv,_!tv?G!tv+G!tv0q!tv4q!tv+qO2S9`O!#7`=;!z?%2!yE?H!yE5nfjff!yE,b!yG/!yEM!#R^%!yE%=!yE&<Q7Ofr!yE0~!~HTp+01@!#9E,!wc%s!wc/I!wc4t!wc5t!wc,a!wc?J!wc+!%U50t!wc4t!wc+tO2S9b!yY/!tB%u!tU5u!tU,c!tU?K!tU+!%xY0u!tU4u!tU+uO2S9d!y8=?!|%%!y8@L!y85rfnfj!y8,f!y:/!y8M!#KF%!y8%!%|;%4@Q7Ofv!y8/p+01C!y;XD!y;-!w2%w!wE5x!wE,e!wE?N!wE+!%LA0x!wE4x!wE+xO2S9f!xr3y!t@,g!t@?O!t@+O!t@0y!t@4y!t@+yO2S9h!x];C!{'%!x]@P!x]5vfrfn!x],j!x_/!x]M!#Q#%!x]%E!x]&DQ7Ofz!x]3G!x]XH!x]4{!w0,i!w0?R!w0+R!w00|!w04|!w0+|O2S9j!xH+!t$:S!t$+!%>O0}!t$4}!t$+}O2S9k!x09G!z?%!x0@T!x05zfvfr!x0,n!x2/!x0M!#>q%!x0%!%B,%4HQ7Of~!x03K!x0XL!x0/!vp:U!vp+U!vp/p+01@!vs3p+01!%4\'!s3%2S9l!wy&!sM0B!sM/BO2S9!$:_64K!y;%!wF@X!wF5~fzfv!wF,r!wH/!wFM!#<r%!wF%!%2b%4LQ7Op+01C!wI3O!wIXP!wI/!v@0D!v@/EO2S9!$IM64N!wa%!v@@[!v@4!w<$f}fy!vC,ufqfmfi!#T\%!vCL!#T|%!vC%!%$Q%4O!vC&F!vC3RO5g03[dS9o!u@'!%~x/+01G!zF9!$xo$S9!u1$!$xu,lo!&0h,3nf6f2g03]@S9qQ!sS&Q7gQ2xQ31!#@A%!&[p$`!t#&!$su$S9rf0O2Q1Nf0!s<$O2O2g03^\S9s!sV%!sd$f1O2S9t!%|$$1pO2O2S9uQ3qg03_6S9vf1O1!s5%`US9wQ2xf1O2!s8%anS9xQ31f1!t&$cIS9y!s5&!#:S%!&2r&p+01^!&2u$9zeS9{Q9z!&2u-p+01cO4S9|!&2x1p+023O4S9}!&2{1p+02WO4S9~!&2~~!&2~G!tr$!&3%$:!'XV%!u,%!&3+/p+025!&3/6:1!&{hR!&{]+6_!'R?0^O2S:2Q5ZO3S:3!&{c%!s[3!&|7'6^O1S:4O2S:5!sB'X!sc&6!sc+!&|F&!&|H:!&{k%2!&{{4b!&{g&!sU-!&|%$!&|k6O4!&f:wdQ5sQ7w!'JwG7wQ61!'Mj+!'Mlb!'LU'rO3Q5sQ!&}5'!s}goQ5z!s}%!'Pii!'P^$!&i[':7!&~1l;Q1hO1S:8!&~%+:9!&j=+!xEV!&:q$!xE+S::!xHH!vH'!&~_+!&~aN!s+$!&~Y0!#6x$6l!&kc%f1f!#H|%`Q!'N\$3!#75$:;O!'N_&4!'N_,!'NU'7O2S:<!su%f5f6!st%6!sL$O!&~z>!'#$C+02:!$rv%fL!#?j&4Tp+04\p+04dO!'LR$!&5#~!&5#iQ9ueO3i2y2H!'?~$y!s+$]g03dkS:=!#;\,O3O8O<g03fFS:>!#?L+p+01GO3p+03E!+:J0p+01H!+:O&!#?U/!%3t%:?O2S:@!#?V$,!&@?$2dQ6OQ1rQ:?!x|+!w1%0!x^$f0!+$E$:A!#s/%1!#;Y/]!#;Y$:BeQ:B!#;V2b!&x'3p+022!&x-3p+02V!&x1~!&x1I!tl$!&x4,!t|%!#;J34!'81]!&GS>bO4S:C!&GN_7wg03h6S:D!#4g,!&GM$:E!#6bI!&Gd,!#5-\!#81$7wQ63O3S:F!#:[G:FQ5sQ!tw+!#59$!#53L!#5&,!+0/$f2O3Q7{!#4B%2Q1Qf3!{p&G!xR%:Gf4!#4M5!#4;1!{j$p+029!|$%Kp+04WO!tW%!#3|~!#3|j!'Ws$:@!#Ii$[O6g03h]S:H!#IP29!~3%!#IC%S:I!sG2!#H~%fO4Q!+6S1!'Wf$:JO3S:K!#4=,1rg03j:S:LQ:K!#3Z$Mg009?S:MQ1MQ!#I0'!#[l$1Q:LQ:J!#:'$MQ:M!#J8/!%2E$S:N!'2O$Nf!uF$!#g%$1Q52O2f0!sZ+!wr%3O2S:OQ1N!'NF$!t2/4O2g03g[S:P!t73!%#6$S:Q!&7j$Nf5!#IV$!t7'!#5Z/c!#5Z%ReS:SQ:R!#5]2hO4S:T!#5`58O4S:U!#5c5\O4S:V!#5f~!#5fK8!#J5%W!#5i+8!#5i4:!#J57X!#5l4g03kRS:YQ!'w&&:Z!wB$EQ1rQ5FQ1OO3O!vz&Q1JQ1QQ3RQ5Fg03l3S:[!s^'O2Q5IO2O3!t:'\g03lPS:]!sH%Q40Q5Lg03m7O2S:^!'z+%5FO2eO3S:_Q1MQ5JQ1NQ5I!sx&S:`Q6Gg03m]S:a!tp,beS:cQ:bQ:Yp+02?!#8p$!u++1o!+v$$:dO1S:e!y-+2@!u4&1oQ:[!s7&!vD$!vS&!s5%S:f!u>,Q:]!s@'Q!u'+!sL%geS:!$+J%!w@%:f!zY$Q:f!s}'6GQ:ap+02A!sZ&ieQ:if0Q52Q51f9f0f1O2i2z1!+$G$zS:jQ51Q5DpB1!s5$kf:!'TM$:lQ5Af3!s`&?!s`%!s['m!s[$5!s['nf@!s[&o!#OS21!#O\9!#O#':4O1S:pO2S:q!sB&:5Q5ZO!#Oa:!#ON/!'{v'\!#;%$r!s]-!#O[B!'L}07!#O8,!s2-S:s!#O}+!#P'/7Q6`O4S:tf7!s@4!'MB$5O2S:uO4S:v!#PT5!sT-!s<9!sj$!z{$wO4S:x!te/O4S:y!tG7!sq/!sg$6O2S:z!uU;!s$%!#?XC!s=8g03o;S:{!#>`UzQ:DQ60!#=}&6S:|!'Z1K:D!#?B%!'Lk%z!#@w+6hO1O2O3!s8&2@O2S:}!&Y`+8!#Pl`!tJ%!#B4'!s%%!z}$~!'+d%;0!#BAI!vT:!#UtWc!#UtS!tu+O7O6!v2`:}!x80S;1!#Sx`!'U#$w!vdJ!'TAD!'ST,!w9n5w!#Z/Tu!w9-!#Tg+!#TkVi2{4__x5!s4${i2|4__x!sT%|i2}4__x!s\%!+@,,!s%/:dQ6F!#;|%;2!#GQ&!#:I'f7O2S;3f5O2S;4!#:6'!#Gx&6!#9x&f4!&_S$Nf3f7!#9t$F!sR07Q1OO3Q1`f6Q1df4!#B0$;5!#Ms%b!t7%6!#V<%9O2S;7!#Bb'f7!sU&8f8!t4%8!t42!s+P!#V[7!s+${!s+$|!s+$}f0!#=?%!'`p&f!#=@%!s6'!'W4%!sJ%f9fUfWp+04_p+04gp+04kp+053O!#Ix$!#J8-<i2~2z!'~x$~!s+$!#J8$!#JD$~!#EV12!$5U$fT!ur%T!s9$!#ES$ei302H!y@$30i312H3!s2$!'nC$[!s+$\!s+$X!s+$Y!s+$!#KY~!#KYX6GO4i322_HpB0132i333Hxq!s3$!$VS$2n2001!'qK$12!s/&Q:L!#nL8!%[B$S;9!s3$!#L/&;:f1O2e!s|%i342!t0&4g040fS;;Q:IQ:KO2ef7O6f3f2O>!+yo2!#YL%Q!#Y/-O7p+03>!#Yv4I!#Ys$7g!te&^!te&<f8f4g04@dS;=!'z_%!$Zg/!uA%!+{<7f2!s{$!v3$7!&tN&p+01a!t'&>O2O2i352lo!uT$5O2i362tp!s4$6O2i371O!s3$7Q2jQ;=!tGI!#\:&!tH/:N!#I^$!t5%!t/%!v6$!s|$!ssF!#x^$!sv+;9!sv,!#Pl$:PQ2k!#N~&Q;<O2p+02eQ!#q%$!#pn$!#p[$!#pH~!#pHG:0Q!#obC7zQ7|f0p+02!'%b%+04X!&xt~!&xtp!#DT&O:!,6h+!xF,!{a7O7g04]mS;?Q24Q;:!sH+J!'H=6[O1S;@!'I4%;AO2S;BQ5Rg04_PS;Cg04`gQ!+nb&!s%~!s%k:pO1S;D!uE%EO1!s$~!s$2S;Fp,2jz!#Ll$;CO1O3S;Gp,3Hzzf9f5Q:PQ!+j{';BQ45Q36Q;F!+J#$;HO1S;IO2S;J!}M$Q1`!#6X$;!&yX$!#XE1_!#XE$;KeQ;Kg04J>S;L!t-&;JQ:NO2S;M!sk&`!sk$S;NO2!tQ01QQ59!+BV$;!s'$P!s_&QQ;NO2g04b>S;RQ;MQ;NQ!s<$Q48!#3o&`Q1rf!+&w$]!s4%Q1rg04bfS;SQ1`!#9>$O1i381ypB013!#B%$]S;TQ;JQ;PQ4:Q!#AZ41Q!t#0!s19Q!sS&40!tC%cD!tN+cgQ1Q!tK%S;UO4O2i391m!tP$9i3:1n!s1$:S;VQ;B!wQ$0Q1r!vB$Q;IQ;Og04dKS;W!+\T0!+\N$!t]82}!+bG'f0O!#T[&]S;XQ;HQ;O!+]NJ;FQ59!sq&59O2Q3\Q1O!s7&!wn%YOBO<OBS;ZQ:NQ:N!sC&:NO2O<Q;SQ;NO1O6!#^E2d!#l|74!#l|7X!#l|~!#l|M4!#l|14!#^946!#l|S!'cc&!s%$!#Xg2XQ:!#Wj4S;[!#WkF!+Sa1!s2+2!s2-!'6S-;\!'6S`!+Pu1VO2S;]O3S;^!'|&0;_!#O}e!'7E+;`!#P$ew!sH'g045[S;a!uv\!u|1;AO2O3S;b!s?'!s<$!|X$60O3O3S;!uE1Q!'jb95O6S;d!'}^V!s+$`!y|01`Q1Qf0!wj&ef2O2S;fQ6mQ!'}L'3O2S;g!#7C+1Qf4!uD$Q;OO2Q1df5!#EE%hO2f7O!'}eR`f0!#8Z$2;Q;BO2!#yw';!#}z%<p+04Yp+04]p+04e!'}r~!'}rjO!wQ%!#L=$g044=S;iQ;:!#<L$g04e0S;jQ;!+jf$;kO3eO:!$H&$!#AG$;BQ;!sa%fKS;l!#Aa'K!#LT2:Np+01!%{#&Q:Pg04h:S;m!$?H&Q7Zg04iNS;ng04jfS;oQ1r!+B\+!']j%Q7YO3Q5R!s}$OQ5]!~k%3S;pO3O1O4!sU21EQ6}!,Ft+!s=&O2S;q!|J$k!'`99Q2hQ;q!+FC+!s_&f1f0O4O2O3Q!u1,!#sI%f2O1Q;nQ!u/$f1Q!t`+!ym$i3;2bspB113;!yg$Zp,5Hpathp,4HmsgO4f:f6g043]S;rQ2pQ3vQ2pQ;i!vj3;>p+01a!vj'3tQ1dQ3oQ3tO2S;s!+D>%2!sZ$!,II%Q3u!so6:Qp!$=M$!so%!,,v'!vn$!s|$!,-i'!s9$uQ;!t1$v!#YN&f!}Z+MQ!,/?,!t0+!vM%S;wO3S;x!#Q1$!#Aw&!,/7,Q;wO3!#:F$;x!,/5+;y!#Cx-f!}{$1!~Z%zO2S;{!#PV%!%iV$S;|!#Cz'f!$1{%!#Cy1f!#Cy%}eQ;}!#=v2k!#=v7;!#=v7_!#=v~!#=vM;!#=v1;!#=v4=!#=vH:ZQ:\Q:_Q:`Q!#s4-B!#s4%!#rv,C!#rv2C!#rv0!s5%S;~!#rv3C!sZ$!#rd/;!+W%%;~!#rd3D!sn%<0eQ<0!#rd$:jQ:kQ!#r;,:mQ:nQ:o!#?}$!#9&0!s%-!#q;4!#@45!$ASA:y!#ok4!s+$6`!#q5;<1!+m:':v!#oW5:zO4S<2!#o-^Q!#n;J:E!#n;<2Q1;Q6gO1S<3!#nC/1UO2S<4!#nCM!#h`V7wQ5s!t@&7<O2S<5!#?DA9O6S<6!$Bfh!tE$<3O2S<7Q;]!$Bq$!tP,!t0_<4!#mw0<!#qz`<5!'U]+:E!'UM$<9!twg!$Dj$!uk+S<:!#Fq`0Q61Q<!+l0&S<;!su+!#F$]u!uq&7wQ5uO3O3S<<!u,$9!yDB:O6S<=!$Da-!#nxV!s+${!s+$|!s+$}!#F$$i3<4__p!#a;$<!#45>!#nn'3Q1QQ;3f6!#5y,!$7L%f4O!'9v$!#;;$6Q1VO2!'B%'rf8!$'4$<>Q1`f7Q1df6Q1lO2O2S<?!s[$bf8O2S<@!#G?%:O2S<A!#<5+!sZ$!#nM&1df9!se&f?!$E}E!#nTU!#Gd$pB113<!#Gj'LfX!#>G,!s3$1`fW!#>:%!#9N%L!#:|%s!s3/J!#HG'LfWfXf9fVp+02Mp+04bp+04jp+04np+056O!#H#$!#o//!s+$!#o%6!v?+QQ1dfPfQ!v?&p+02E!vB&!u4&E!sC%epB2130p!#n~~!#n~~!#E16|p+01!&+X&S<Bf2Q;zO3eQ;iQ<B!#C8+!#Ch'2f1O4S<CO3S<D!#Da-Q<CO3Q<DO2S<EO3ei3=3Hx!#]]$=p!#]c,!#p<,12Z010121!s%%!sF$zQ3yp+01bO6O7g04lYS<Fp+01KO1p,7MALLOCAQ2j!+bT-p!#mu$fO3S<GeQ<G!#Ct2f!#Ct76!#Ct7Z!#Ct~!#CtM6!#Ct16!#Ct48!#ZlZ!'aFU!+WoC6!$GpC!'asE5sQ5r!$#d+!#7^H!#V<&6YQ1MQ6{!$Af$!+B+&!~#%f2Q5qO!$F{<!+B&-4>p+04F!#S5%!+B/~!+B/k4nBS<HQ33Q38!$b5$<I!|,0b!|,&JeQ<JQ;L!sQ&;E!yy%4HQ1RQ7BO1S<KO2!,DA9!,MH$MQ;EQ<K!#dw%<KO2S<LO<Q43Q<I!ss&44O2S<M!snB!,De&O<!#3]$NQ<MQ!$Dk$!$DX$!$DE~!$DEG:WQ!$C_6!'j~d!{oGpQ1!,V<%<O!#B:'P!#IvH!si/!wi%Q!#IK+!+l1H!tH%R!'rq$<KO!'k&/f0Q4Hf!s;$!|2~!|2mX!#^;&!s+$YO4g0502S<Sp,!-7DG!,~a=!$vj%!$vb+p,6cpc_ofQ3KO1!,nu-!s7$Q3\Q6ZQ3!$CP$Q2jQ70Q7gQ:J!$wN-!s1'!+wB$5RQ2n!+|S-f0Q2?O4!$Q?$<TQ2ji3>1rn10113>00021012Z00S<UpB013>S<V!uW&2StQ76!%Uu&!s%8EQ1:f7Q7A!,EA,!s+Di3?2a0!t<$?!sP<!tQ37g!sQ;S<W!vs0!sZ-!#a-%!v+'M!#a/$!sQ'f4Q2h!s3%f0O2S<XO3S<Y!sN&1:f1!$af$!#`X&0O1O2S<ZO3S<[!#9/'!sD2\!s?'Q!s?-Q!-CM$!-CG'aO1S<]O2S<^O2S<!-QE$51XS<`Q24f2!sa2!%3^$4Q5^Q75O1S<aQ<a!tu'rQ45Q34Q75!#xe$S<bQ2?O3S<cg052lS<dQ24f3!sz'1O!#_e$<e!$,x%;O2!,hZ+!#Fn&!sT-!+JI$<fQ!,h'+!sD-O2S<!%aM&2Q:JO3S<!&I['S<i!#<:$012ZO2i3@3a!+<_$3@!s;$u!,Kg+3>S<jOHQ3mQ1r!|%1Q1r!zD@!s%e=Q1>Q76!z4-1rg054CS<k!}u$O1Q!-[Z,Q1@g055Xf6fWfPfVO4S<lQ!-2^\f3f6f5f7Q2jfWfUf4O@S<m!zD&P!|m$S<n!wl,!#f?&!,4q$6!-/A$573S<oQ24f=!#HN$g058FS<p!t1%9!s;%!#7E&i3A1B!#H,%]00012013A13:i3B3pat!wY$B!#Ig%q!#Pe&!$^s$fZO2!#4]3!x^%!$bE%Q1s!sQ&[O!$gc&OO3S<sQ1Cf=O1Q1Af8O1Q1Bf9O1Q!$l:%f;f!zx$tQ!-'[%f<f@f`f=O5S<u!zX$!s{$aO2g059aS<v!sM%=!tL%w!,dR00!sC%>O2O2Q3\O2Q4UO2S<xQ1`Q6Zg04HcS<y!sL%!{K$zO2S<{!{i%!|f&2pQ!-3j%f@O2S<|O2S<}O1!sE$!$Sl%1S<~!ta$;:S=0O2S=!'oc'fAf@!v2$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!-_g$?O5S=2!%1AIfD!#5x31@Q74Q!{D,!{N-M!u2+0Q1?Q52!}[%!%U|$g05<TS=3!#oM$!{T0!{g_1O9S=4!#<6&!#7K-lfkfjfi!vW$!vG7JfIfKfH!#;`%<VQ<jf4f3f0ORg05>1S=5!t1&!yS&kO2fHfKg05?MS=6f0O1O6S=7!#4V%vf1O5!#6[%5^Q2~O1S=8!yc+!xL$9!s5+FO2O3S=:!$F#'Q!yf'FO2S=;Q6ZO2!s:+!sc$<O!%b='rQ!-]e%!s@%=!s5+!s}&!-U}$EQ<ag04GKS=?!sT-@Q!s5'!sT&AQ1M!{g$!zs0!sR$BO2S=C!|%'!sC,!ts$DO2!{0+2O2S=Eg05@KS=F!x8'!$iC$=DQ=BQ2j!#?Z/3Q<TQ2j!#?75=GO6!#8W&O2O2i3C3Σ!#8L$CO2i3D3cf!s5%Di3E2!+N'$3E!#8[$f@O:S=H!#\jO!s+Vi3F2cfpB113Fi3G3PMc!s3$Gi3H2Σ!s2$H!s+$5i3I1!#wQ$Ii3J1!sN%J!s+$9i3K2f!s8%Ki3L1F!s1$Li3M2t6!s2$Mi3N2t5!s2$Ni3O2t4!s2$Oi3P2t3!s2$Pi3Q3s11!s3$Qi3R3s10!s3$Ri3S2s9!s2$Si3T2s8!s2$Ti3U2s7!s2$Ui3V2s!t<%Vi3W2s!t<%Wi3X2s!t<%Xi3Y2s!t<%YpB112bi3Z2a!sh%Zi3[2a!sh%[i3\2a!sh%\i3]2a!sh%]i3^2a!sh%^i3_2a2!s2$_i3`2a!u1%!#`f$?!t-$ei3a2s!u<%ai3b2t!sV%bi3c2t!sV%ci3d2t!sJ%d!s+$6i3e2gp!s2$e!sn$_i3f2ra!s8$f!}_$1f0Q7Mp,5HcpcmO6!#>4T!s%P!#>a6Q!#>\:Q<lQ<mQ<nQ<qQ<rQ!#;>:<tQ<uQ<wQ<xQ<{Q!#9,{Q7M!#9--IQ!|h~!|h&!wp$!{n%G!s+$!|U&!s+$I!s+$!|K&!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!{H&!s2$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!zv0!s2$!z-%!sh%!~=%!z^&!s+$!zX&!s2$fg05AlS=J!%GAL!#=%jQ!#<|8!#<=7!%GZ2!&hL%=KO2S=L!%G`+!%GW&!%GFI!$Uo/!&gX%!#=#5Q!#<z1Q=L!$5J+1SQ!#<|&!#<y5=8Q=9Q31O3S=M!#<\3p,!-N<$=NQ6ZO2S=OQ=<O2S=P!#<Y+==Q1vO3S=Q!#<D'Q!#<3+!sh+RO3S=S!#<9%!#;z%!#Cp+2S=TO2S=UQ!#;d22x!#;d%!#;>0S=V!#M~%C!s-&D!#;,-!%M6%Zf0!w`3!'#Q%=WO2S=X!%LB0Jp+01Fp!%m%$!%LH&}fy!%LL+!%LHLaf]fYfUp+04Xp+04Wp+01N!$R,-lo!%NH-Vp!%JV$!u,$g05CIS=Y!sZ$!u8$KQ=XQ:PQ2!%KH$!xT$7:O2S=Zg05DgS=[O3Q3qQ1N!,[U&!z:$\!y$'XO2S=]O2S=^Q3q!$yH,sQ=\!,sz%!${V%`Q<^Q=\!w,%_O2!%6s%79Q1r!tO%f0Q=[!$4i%1S=`g05FBQ=ZQ3{Q79Q!%$$$!#b$~!#b$Z:Q5=Q5>Q5?!#b4;5PQ5<Q!,ul$!%5X3!$+{$!#b<'!,k[]!,o~7;!s/-;!s5-!s;'!+xt%!$T6-=!-s53S=bO2S=!$G8'=d!t_A=cQ61Q!,l0,!#c#:!~}'OQ!t0%eQ1NQ=b!,bm%f!,`+$:S=!,k[$!sg%!#bO$!#bsLB!sb-!%3~~!%3~5!uS'7!-#}%79!uP&S=geO2O6Q9sQ=^Q=_!{w&1J!s+$Nf0!,eX/!#3n$d!#3n%!#ZS%!|9%!s_&=W!s_%Q1Jf0!sB'S=i!|G~!|Gc!%>pH!$PI,!$OVD!$NhD!$N;p!#kxC61Q!%>;'!$-6TS=j!v#-!$L^&;gQ1Nf4Q1Qf5!y$&kO!$L=MS=lf0!$&d'?!$L,%@!$L$'ap+04iO!,p%$!%=u~!%=uj=]Q3{Q=W!#8s~!#8s~!#8s46<Q!,w:-p+02Bp+04Sp!%O['p+04l!wk0!#5t~!#5t~Q=W!#5t$=W!,t5+O6Q=\Q3{Q1J!xE~!xE~!xE7!#yNt;^!+e421\O1O3S=m!$>UI!#4{,!#?a]!%\c'=n!#5jF!-'b1!+fqA=!#Ew$NQ;eQ1^O2Q6{!yS+!%G0'!-%+8!se$p!%Y>&4h!|D%!$tk-!|D~!|D{5H!#>#$!#?2'q!|?$O3O4O5Q:P!$~@5NQ2jQ=X!$~@-Q3>!$pa$2lQ3=p+02f!s4$zQ3<p+02b!s4$|Q3;p+02^Q:P!-qJ%+02Zp+02Y!$vY'!-W~$:Q7AO2g05GaS=r!#of<Q<o!$\-%R!#oO$Q!#o_%p,2Σ!#ob0!#o]6pB013B!#Jb'!#A0%!$|^%1df0!#oW7!#AH&s!#AH~!#AH~!#AH'!s%%!%m^::r!%ln$=tO3S=u!$RBAc!$R07!$QW&5Q:uO4f5!$k^0!$RS&5!%B#0!$kRfvQ:E!%j1%!$Q5$ZO2S=v!#4yI!%ZX,!sH:!%j1D!%iL,!$1^]!$Km&=v!$S@'!$1[O!$OH$F!v+$!#Dl1!$K~ZS=wQ!yY2!#v:$1lf2O2f3O2Q7!#vN$bf2O2Q:<Q1`f4Q1df5!$JL&`f5Q1d!$K^$3}!$jf$O!$JTD!$JH=S=x!#@v%!-w'0!}z4p+02?!#AD'W!#F+1p,5HlenEO!#7{$!#F4~!#F4lp+01aO6!#4v0!#Y8%f0!#|z,=y!#4l&zQ:Y!sP$!$_{-Q=h!$_y-!s5$!$_w&!s3,!$_r,!s;'Q:g!#Bd+1s!#Pu%!'WZ%={!$_f$=|!#B|%|!$E2/g05HBS=}Q!sN&Q1N!%Ua%2S=!/OT$!s7%!s}'!'S9%>!uO%S>1!$,y$>1!sZ$!s}/iS>2Q!sN&Q:d!u[&:[!so&g!so&3!v@,!sb+IOS>4Q!sA'!sb+1sQ=!,z8$Q=K!v#,[!s<+!sJ%!t-%!'IV%>5!sA+:Yp+01j!w<1p+01k!$d911k!w@,!s5/!$d60!s=&!wD2p+01l!v:&!%sD$Q>!$}30Q=}!sK,Q!w'1p+01m!sd&7!vx&7!vx0Q>2!sK,!vu/p+01n!vj3Q>4!s>-!vg-p+01o!s<$!s0$!vk-!s@,!sP+2!{+'rf5!%]%$Q!-Ub%!vD%:geS>8O1S>9!#CX+!&-t&!sK&S>:f=Q!sL%;!sL,!%G>&!sL+<!$F\-2!-3<%>=eQ>=Q!#<&76]!#;y$g05J5S>>!s1&^Q1rQ3|!%mN&>?Q!-#K$!#<L$2!%$w&YQ!sX$Q>?Q!%Yn$O3O3!sz+!%ZF+!sL,2!sl+5Y!sZ+Q5TQ=tQ5\O2S>@!v3$!$h_@6`!%%F-S>A!#=X':u!%%l-O!$gv~!$gvB<O2O3Q7w!$g^d!#JnH5z!#bH+!#=UB!ula!uf%:E!%r7$>B!uz=4O2S>CO3!$c2$!u}K!tK@7w!$gu/!#?9K!$hR/>D!#?/a>!~h%!s%-!$c^0!%SN$5O2f2!$ce2!,ny%!%oY%!~b%!sc'Q=!#6L+f6!#?x$!%T-14!#;U$>FQ>F!#?UY>Gf0f5f<p+025f4f;f:f2fAp+04K!&%~/!$J5$Xi3g2H!v6$3gi3h2!-NG$3hi3i2q!s2%ii3j2H8!s2$ji3k2H7!s2$ki3l2H6!s2$l!sh%p!$ag+>i3m1q!s1$mp!$ax?S>H!#>k+p+04Rg04BfS>I!#rC+p+04TO3g04DDS>J!s?1SO3f!#?L1!&]$%p+01O!%U'$!'@$%!/@p,!%t\%!#DU$!#75%S>KQ1pO2Q=y!#6t$LO!#hX+:P!s|,!'tM%=W!s}4Q=WO2S>!#xh'Q!#@^'1pO2S>N!#=J,W!#:5+S>OO2S>PO2S>QO2fIQ:PQ1xQ>Qp+045Q:PQ>MQ>P!#OE~!#OE~!#OE'!#[h2!&%Ia!$pJ'7wO3S>R!$p?0!#3HG!s[%>BO!$V,H!#3?-S>S!#30,!y_%f1O2S>TQ6lO!$oL&!%'\$>UQ:GO2!}~;S>V!%PV$?Q1y!%PY'P!$_{~!$_{p!zb$NQ>O!zb~!zb~!zb'!z_3!,QRb{Q!%gu0!#<uL64!&A9'!sf+!,QfI>W!zS,>K!#:3$`Q1QQ3!%,_$f2!zG7S>Xf0Q1p!#QC$+04Y!%Wo~!%WopQ>H!#`='!#Q2+!/Rq/+01N!#a\$loO5e!#_G1f0Q!$NC%!$0P&>Y!#8J+!{8~!{8~!{8[::!zfI64!z[0S>Z!z^K[!z^+!#60&\Q1`Q3~!#6%$]!z[7^f0Q>!&''$p,6HceilE!z_~!z_s!zT,!yd%!$nR%6Q4S!%ZA$>_!$U,$>`!}c&4V!#Vo$>a!//M,>b!$m{8>_Q>a!/:HQY!%UV%;Y!/:31ZO<S>c!#gl~!#gl~!#gl'1!#go6!&UQ5S>d!#gaH6`f6!#gU,!s2-S>ef6!#h57!s<':z!#gz0f6!&V@%!#h'a!#tR%!&$I,7BO1S>f!yE%g!#h,I!#BEH>g!#:/1!s}`!%7X-!u7&TO2S>hQ5!#h%+S>i!t3C!%76D!%6a,!u_I60!#<h3O8O8S>j!%5sbQ!zc5!#PI$5O2S>k!#Db'6!#==$!#he$;!sC$l!sC$bf6O2S>m!$~-%8O2S>n!s]&5Q1OO2f6!#i,`!s+$|S>of0Q4B!$'--?!#3&+Vf@fF!#hw1O!v2%!%U+~!%U+mOQ1rQ3!~v$1`f0Q=N!#>/~!#>/~!#>/%!%<L;!%IX4=uO3S>p!#5_3qQ!%biE!#5Z9!#5W2!#5M&!#5}/r!sX3!-a]'!#6l8:u!t35!#a<L!%0h:2!#6f`7=O2S>s!#5Z&!%B798O6O7Q!%HWj!#_m,66!/2y&UO2S>tO3S>uQ!s-%vQ>s!%HsQ!-d;D!$>4D!#yPa!#8X%u!#ThPt!$0l0>wO!%F?n`pB!%F1@MQ1MQ>kf6!#xy$!#My&n!s7$4!#7a$4Q:;O2S>!0HY$b!#83$yQ>nQ1`f8!%F8$`Q3U!#7YG!#7_I!s+$!%E&+4\Q3e!/eQ$Q1J!/eR$!#7w,=NfE!$<1'!#yk/4HcrE!&4]5!#H0~!#H0^6Zp+01_!#H0-!#Go%FQ<~O2S>zQ=0!wo+4FQ1R!#oo'{!sA%!%yu<;TQ>zQ>{!%yK_;VQ4F!s%$KQ<~!tN'Q!%xYM;X!%/p'!sd'!%we%!uB,|O<S>}OBQ=0Q=0!sF&=0O2S>~O<!#:u~!#:uz!w87rQ!#:L@!#HN%!%\F&:u!&LK0!%v72!#9u6!%\r$!%]W2!t,8!t3&w!%]x/?0!#tc0!#Ici!&JiK!#;-9<6!#9hF<OQ;0!$3v-7CO2S?1!#G7&!tLD!#I/f!$3xb!#IF&?1!#L#;!sfH!$\,+!|r%?2O3S?!sy1S?4O!%Y8u!{e<!#JU$6O2S?5Q1Mf8!#5/&4f7!%Xd$O2Q>lQ>mQ;7!#J?&f9!#J>$!s6&6!uJ/6!%xHA!#9|T!%X-%!/yX$!/gp,1J!/bt,!#:'-0Q4Ff;fG!#:'5lv!#:'~!#:'k!#J~&f7Oh!$p%6!$p<~!$p<J!+N?$O2S?7!$p9hV!$p9L?7!$p9,V!$p9'S?8O!$p<-!$n,@!'}c%3!vY~!vY4>5O2S?9!vOiT!vO55f4!vO99!vO-T!$sb42!$sb$!$sT$!$s/$!$ry$!$r\$!$rA>!%/#-4!%/#:!%-|0!wZ%!%6nH1f3!{U8!-lS$7f!-lS+!uA$!&hF$b!s+$cf2O:f0!xA|!{_~7f6!x6$!{7-4!wii6!wiI!vI/1!vIL!%:S]2O9S?:!#3~El!#3~';!wEiW!wE58f7!|U02!|U';!|U-W!|U55!$}9-!%:u&1O2S?<Q31!%}+'=O!%:d'!sC$=O!%:d5!s@$>Q1v!s]&!$}:$?!sC-?Q=R!sC%!%:G3!sF$@O2S?AQ=TO2!y27?@!y237!y2G!}mK7!}m>;!}mA!0q?%!z=&3!z=~!z=+4O9S?B!z=Fn!z=+C!z=iY!z=5:f9!z=04!z='C!z=-Y!z=57!z=74O2S?D!z=:!sC$E!z=7!s@$F!z=:!sC$G!z==!sF$HO2S?I!z==H!z=3:!z=H!uW45O2S?J!uW:!sC$K!uW7!s@$L!uW:!sC$M!uW=!sF$NO2S?O!uW=N!uW3;!uWE!|lK;!|l>?!|lA!0zI%!vb07O2S?P!vb:8O2S?Q!vb7!s@$R!vb:!sC$S!vb=!sF$TO2S?U!vb=T!vb3>!vbF!u849O2S?V!u87!s@$W!u8:!sC$X!u8=!sF$YO2S?Z!u8=Y!u83?!u8C!xrK?!xr>C!xrA!1#Y%!vC0;O2S?[!vC7<O2S?\!vC:!sC$]!vC=!sF$^O2S?_!vC=^!vC3B!vCD!tt4=O2S?`!tt:!sC$a!tt=!sF$bO2S?c!tt=b!tt3C!ttA!x7KC!x7>G!x7A!1+-%!v#0?O2S?d!v#:@O2S?e!v#/<}!uh<<|!uh3F!uhB!t>4AO2S?f!w?=!sF$gO2S?h!w?=g!tU3G!tU?!w=KG!w=>K!w=A!1/a%!u`0CO2S?i!u`=DO2S?jO2S?k!u`=j!u`3J!u`@!t67EO2S?lO2S?m!t6=l!t63K!t6=!vnKK!vn>O!vnA!12m$!uA4GO2O2S?n!u><!sO'HO2S?o!uJ3N!uJ>!-YU%fI!#E4~!#E4&JO9S?p!#E4D2!+29&S?q!#E4ho!#E44PfO!#E4/J!#E4&q!#E4,o!#E44MfE!-VY1!vLzKO9S?r!vLFE!vL+s!vLh20!vL5QfP!vL0K!vL's!&\P,0!vL-S?t!vO&!-Ym,fJ!y}084fNO5S?!-ZV&!-Yc2?!-1G'fK!s_3OO5S?v!s_'!}RKP!}R>T!}RAO!-Z>,!x]wMO9S?w!x]FG!x]+x!x]i2!x]5SfR!x]0M!x]'x!x]-2!x]-!wo+M!wo3QO5S?y!#;Z%!vVvNO9S?z!vVF!+8O&S?{!vVi3!vV5TfSf1!vV-!%QG&?{!vV-3Q=6f1!vV2N!vV17fRO5S?|!{?KT!{?>X!{?A!0je$!wawPO9S?}!waFJ!wa+~!wai5!wa5VfUf3!wa-P!wa'~!wa-5Q=6f3!wa'!v1vQO9S@0!v1FK!v1'@1!v1i6!v15WfVf4!v1-Q!v1&@1!v1-6Q=6f4O1!/cc+fR!zj1:fVO5S@!#EGKX!zj>\!zjA!,Ls-!wbtSO9S@3!wbF!-iq$!++D-!w__8!w_5YfXf6!w_-T!%Sk42!-du$!tU&!wq%9Q=6f7!wq0U!#C^0EQ1Ff8O2fYO5S@4Q!+xM=!s/~!s/8=Q1=!s/$>Q1>Q!-\0'!#R>%!-8L7p+02b!|6+5!+45,Af@!,pM&!1bO&!,v<&!%cML6f5f4f3OOf2g05K?S@6Q7:O1S@7f1Q7Of0!+^=21Cf1!#pn$!zE^hp,1cfmf0!#I;/n!#I;:Q!uo$!1<@0!'8N1fm!zt$f0Q@5Q7gO7Q1Mg047]S@8Q24Q:J!sF&O4!&:?CoQ<XO3S@9!w`':f?Q<ZO3S@:Q1MQ!&9d$<_!s+$`Q24f1!up&!&912!&9%'<cQ!&8_$!&9['!&8_&@;!#u|%;O2Q!&7j,@<O2S@=!#D+%!,r}/!s8$uO2i3n3fc!%~>$nO2i3o2F!s4%!,rX%3M!s-&!$K1%3O!s-&P!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&?!s-&b!s-&c!s-&d!#5vJ\!#5v=`!#5v@[O:f2Q!~-~!~-mM!~-9d!~-+>!~-~Q!}y~RTfj!}y$o!}y2p!}y=>!}yDop+02Of0Q@>!}y'Q!}t/O!}tHq!}t&?Q!|LA!zo$!,oQ%!|?~!|?<Q!z~~!z~jN!z~9e!z~+@!z~-B!z~~!z~vk!z~$p!z~2q!z~=@!z~Dpp+02Pf0Q@@!z~8P!z~Hr!z~&A!z~~!z~e!#87J`!#87=d!#87@!1f3$!|-~!|-dP!|-9g!|-+B!|--D!|-~!|-vm!|-$r!|-2s!|-=B!|-Drp+02Rf0Q@B!|-8R!|-Ht!|-&C!|-~!|-_!zm~!zmbQ!zm9h!zm+D!zm-EfA!zm~!zmtn!zm$s!zm2t!zm=D!zmDsp+02Sf0Q@D!zm8S!zmHu!zm&E!zm~!zm]!#7mJd!#7m=h!#7m@c!#7m~!#7m>!{uCS!{u9j!{u+F!{u-!-EC,!{u~!{ulp!{u$u!{u2v!{u=F!{uDup+02Uf0Q@F!{u8U!{uHw!{u&G!{u~!{uW!z\~!z\YT!z\9!$SR'@H!z\-!,><$!z\~!z\qq!z\$v!z\2w!z\=H!z\Dvp+02Vf0Q@H!z\8V!z\Hx!z\&I!z\~!z\U!#7KJh!#7K=l!#7K@g!#7K~!#7K5!{dCV!{d9m!{d+J!{d-!-I?,!{d~!{dls!{d$x!{d2y!{d=J!{dDxp+02Xf0Q@J!{d8X!{dHz!{d&K!{d~!{dO!zK~!zKPW!zK9!$OF'@!&Tp,!,E_%!zK%?!zK~!zKjt!zK$y!zK2z!zK=L!zKDyp+02Yf0Q@L!zK8Y!zKH{!zK&M!wN':f@!#kK%NQ@<!zN+!z`~!z`C!#7>Jl!#7>=p!#7>@k!#7>~!#7>+!{hCY!{h830!{h+O!{h-!-MP,fA!{h~!{hjv!{h${!{h2|!{h=O!{hD{p+02[f0Q@O!{h8[!{hH}!{h&!&_3':fB!{h&Q!{h~!{hI!zO~!zOGZ!zO91!zO+R!zO-!,LJ$!zO%B!/<q$!zO~!zOdw!zO$|!zO2}!zO=R!zOD|p+02\f0Q@R!zO8\!zOH~!zO&S!zO,C!zO&T!zO~!zOG!#71Jp!#71=t!#71@o!#71~!{WD\!{W93!{W+U!{W-!-Qv,!-#A%!{W~!{Wey!{W$~!{W1p+01@!{Z=U!{ZD~p+02^f0Q@U!{Z8^!{ZGp+01A!{]&V!{],E!{]&W!{]~!{]A!zD~!zD>]!zD94!zD+!&p@,!,je$!zD&!-8e$!zD~!zDez!yQ$+01@!zG5A!zG=X!zGC!sy$p+02_f0Q@X!zJ8_!zJKB!zJ&!'Fm,F!zJ&Z!zJ~!zJ?!#6yJt!#6y=x!#6y@s!#6yv!{RC_!{R96!{R+[!{R-!-VV,!-;X'!{R~!{Rc|!{R'B!{R5!$hx;Q!uh$!{RDBp+02af0Q@[!{R8a!{RKD!{R&\!{R,H!{R&]!{R~!{R9!z9~!z95`!z997!z9+^!z9-TfPfL!z9&!->H&!z9~!z9c}!z9'C!z95D!z9=^!z9GCp+02bf0Q@^!z98b!z9KE!z9&_!z9,I!z9&`!z9~!z97!#6]Jx!#6]=|!#6]@w!#6]m!{ACb!{A99!{A+!0^g,!-[<-!-[9,!{A~!{A`!#>#$!{D&E!{D5!$ug;Q!uk$!{DDEp+02df0Q@a!{D8d!{DKG!{D&b!{D,K!{D&c!{D~!{D1!z'~!z'+c!z'9:!z'+d!z'-WfSfO!z'&!-R5+!z'~!z'dA!z''F!z'5!${=;Q!uk$!z'DFp+02ef0Q@d!z'8e!z'KH!z'&e!z',L!z'&f!z'~!z'/!#6AJ|!#6A<!w5$!#6D@{!#6Dd!{6Ce!{69<!{6+g!{6-!-`',!-`$/!{6~!{6bC!{6'H!{65I!{6=g!{6GHp+02gf0Q@g!{68g!{6KJ!{6&h!{6,N!{6&i!{6~!{6%!yr~f!yr9=!yr+j!yr-!,x<$!yr%!-WF,!yr~!yrcD!yr'I!yr5!%/_;Q!uk$!yrDIp+02hf0Q@j!yr8h!yrKK!yr&!2wl+fO!yr&l!yr~013[!#5zIp+01A!#5}@E!#5}?p!-0~$!#6$Y!{'Ch!{'9?!{'+m!{'-!-dx,!-du0!{'~!{'aF!{''K!{'5L!{'=m!{'GKp+02jf0Q@m!{'8j!{'KM!{'&n!{',Q!{'&o!{'|!yaui!ya9@!ya+p!ya-]fYfU!ya&Q!#<\/!ya~!ya`G!ya'L!ya5M!ya=p!yaGLp+02kf0Q@p!ya8k!yaKN!ya&q!ya,R!ya&r!yaz!#5^ME!#5^@I!#5^CD!#5^R!zrCk!zr9B!zr+s!zr-!-im,!-ij0!zr~!zraI!zr'N!zr5O!zr=s!zrGNp+02mf0Q@s!zr8m!zrKP!zr&t!zr,T!zr&u!zrt!yPll!yP9C!yP+v!yP-`f\fX!yP&T!-yxZ!yP~!yP5J!yP'O!yP5P!yP=v!yPGOp+02nf0Q@v!yP8n!yPKQ!yP&w!yP,U!yP&x!yPr!#5<MI!#5<@M!#5<CH!#5<I!zaCn!za9!%Hh'@y!za-!-nb,!-n_0!-|3P!za~!za3L!za'Q!za5R!za=y!zaG!$<[$f0Q@y!za730!zaKS!za&z!za,W!za&{!zal!y?co!y?9F!y?+|!y?-cf_f[!y?&W!-~:\!y?~!y?3M!y?'R!y?5S!y?=|!y?GRp+031f0Q@|!y?81!y?KT!y?&}!y?,X!y?&~!y?j!#4rMM!#4r@Q!#4rCL!#4r@!zPCq!zP9!%MD'A0!zP-!-sW,!-sT0!/$MR!zP~!zP1O!zP'T!zP5U!zP<!uk$!zPDTp+033f0QA0!zP83!zPKV!zP%A1!zP,Z!zP%A2!zPd!y-Z!-td83I!y-+3!y--ffbf^!y-&Z!/&T^!y-~!y-1P!y-'U!y-5V!y-=3!y-GUp+034f0QA3!y-84!y-KW!y-&4!y-,[!y-&5!y-b!#4PMQ!#4P@U!#4PCP!#4P7!z?Ct!z?9!%Rw'A6!z?-!-z9,!-z60!/+gT!z?~!z?/R!z?'W!z?5X!z?=6!z?GWp+036f0QA6!z?86!z?KY!z?&7!z?,]!z?&8!z?\!xuQu!xu9!-ks&SA!&D5,!-Y;$!xu&]!/-n`!xu~!xu/S!xu'X!xu5Y!xu=9!xuGXp+037f0QA9!xu87!xuKZ!xu&!/7;':f^!xu&;!xuZ!#4-MU!#4-@Y!#4-CT!#4--!z-Cw!z-9!%Ye&SA<!z--kfgfc!z-&_!/0~c!z-~!z-+U!z-'Z!z-5[!z-=<!z-GZp+039f0QA<!z-89!z-K\!z-&=!z-,`!z-&>!z-T!xdHx!xd9O!xd+?!xd-lfhfd!xd&`!/4uc!xd~!xd+V!xd'[!xd5\!xd=?!xdG[p+03:f0QA?!xd8:!xdK]!xd&@!xd,a!xd&A!xdR!#3dMY!#3d@]!#3dCX!#3d$!yu@z!yu9Q!yu+!%G3-!/,m,!/,j0!/43W!yu~!yu+X!yu']!yu5^!yu=B!yuG]p+03<f0QA!%G?73<!yuK_!yu&C!yu,c!yu&D!yuL!xS?{!xS9R!xS+E!xS-ofkfg!xS&c!#920!xSM!#oy%OOf3!xS~!xS&Y!xS'^!xS5_!xS=E!xSG^p+03=f0QAE!xS8=!xSK`!xS&F!xS,d!xS&G!xSJ!#3BM]!#3B@a!#3BC!3f1$!yd8}!yd9!/%&&SA!%;&-qfmfi!yd&e!+SF&!$c'%!ydL!#~U%OOf5!yd~!yd&[!yd'`!yd5a!yd=H!ydG`p+03?f0QA!%;673?!ydKb!yd&I!yd,f!yd&J!ydD!xB6~!xB9U!xB+K!xB-!/92,!/9/0!/?CWf6Q@7f2!xB;2!xBg\!xB'a!xB5b!xB=K!xBGap+03@f0QAK!xB8@!xBKc!xB&L!xB,g!xB&M!xBB!~xNa!~xAe!~xD`!~x$!yS-p+01A!yV9W!yV+N!yV-tfpfl!yV&h!/^Y$!#F$&!yVM!#|'%OOf8Q@7f4!yV;4!yVg^!yV'c!yV5d!yV=N!yVGcp+03Bf0QAN!yV8B!yVKe!yV&!4S6':fi!yV&P!yV<!x40B!x49!/5d&SAQ!x4-ufqfm!x4&i!#8&0!x4M!#ki%OOf9Q@7f5Q7Of1!x465!x4g_!x4'df1!x43e!x4=Q!x4Gdp+03Cf1QAQ!x48Cf1!x4If!x4&R!x4,j!x4&SQ!,810!x2+!~\Me!~\Ai!~\D!4K9$!yH+D!yH9!1:?$!&3N-fwfsfo!yE&k!/aF$!#E1&!yEM!#y\%OOf;Q@7f7Q7Of3!yE0!/a1<3!/:Q&SAT!tf-xftf!&5<%!#SE$!#4=+!tfM!#fO%OOf<Q@7f8Q7Of4!tf,SAUQ1F!&5K&!~S$!&5N43\!tn+V!&5Q+3G!&Eb'!/=A'+01d!&B31p+01hO5SAW!|?&;!|?ge!|?'j!&rL,!|?&k!|?<!uJ/^!uJ+!$}HGjp+03If7QA!$}H73If7!|TIl!|T&!$}H,p!|T&ZQ!&2'78!v7&!&2'D!,Ez'!&2'&A!$^2&!&2'0!}a5SA\!}dPk!}dAo!}dDjO:SA!'i_%i3p3HC'pB113pi3q4Haft!s4$qi3r3m!2oZ$3r!ze/b!ze&AT!zP-FQ=6QAU!zQ3c!&=#4!}>,AV!}%-yfufq!}%&m!#920!}%M!#j[%OOf=Q@7f9Q7Of5!~i-2p+01g!&v/%Cf:!{vgd!{v'if6!{v3j!{vH]!{v+!$vYGip+03Hf6QA!$vY73Hf6!{vIk!{v&!$vY,o!{v&`!{v97!{vL8!{v4a!{vJ!#?e%!#4\$A\QA]f0Q!,1r&!wsch!ws'mf:!ws3n!wsHa!ws+b!wsGmp+03Lf:QAb!ws8Lf:!wsI!&?p%Ac!ws,s!ws&d!ws9;!wsL<!ws4e!wsJ!wXei!wX'n!&z},!wX&o!wXH!&G:'Af!wXGnp+03Mf;QAf!wX8Mf;!wXH20!wX&g!wX,t!wX&h!wX9<!wXL=!wX4i!wXH!#9>Mo!#9>?23!#9>CnO:f0!xlbk!xl&20f=!xl221!xlHd!#E++!xiC21p+03Pf>!sg0!&:a&!x{8Pf>!x{I3!x{&j!x{,w!x{&k!x{9?!x{L@!x{4l!x{I!u}:2p+03Qf?!u}0f!u}?Qf?!u}I4!u}&m!u},x!u}&n!u}9@!u}LA!u}4o!u}F!{xM23!{xA7!{xC22O:f0!w984p+03SfA!w90h!w9?TfB!w9I7!w9&p!w9,{!w9&q!w99C!w9LD!w94r!w9G!uA2UfC!uAI8!uA&s!uA,|!uA&t!uA9D!uALE!uA4u!uAD!yRN7!yRA;!yRD!'@M$!vU/WfE!vUI;!vU&v!vU+p!%Sx$!vX$w!vX9G!vXLH!vX4x!vXE!u,F<!u,&y!u,0A!u,&z!u,9H!u,LI!u,4{!u,B!x]N;!x]A?!x]D:!#31$!v;<>!v;&|!v;0!%`2%A}!v;9J!v;LK!v;4~!v;<!tn8?!,qp+1O2O3SB0!tx0D!#5@$!t5-!sL%!$Ij$!,qm-!,o%$B!t5%NQ<fQ<^!tC%!uK%!ty/!uKAL!sP'2!uK&B3!uK-!,pp;2!,r}&!,pm42!tj%4!y8&!,pm$!v8-!yGM?!yGAC!yGD!'<k%!wN3A!wN,3!w$%5Q6O!tN/!sF+4O2SB6!sA/!'0&<p+02=O2SB7Q2jQ<UO6!#Co`2>!#Co&C!'#|,Q6Af!#ClG47!#Cl8!z-,J!z-17!z-'8!z-4!sA$SB9!s?'Q!s?-!,vh$B:!zA2!sI3!zA=R!sP'8!zA';!zAG8!zA=8!t}%<!zA8SB=!zDPE!zD=!0bF$!zA@!00F'i3s5Henv!,b#$si3t3LK!,b$$ti3u3ri!-sP$u!yxB<O2SB>Q2j!-%m54Q!-%m'!z;d=!z;'BfO!t965!t9,!z306!z3CI!z316!z3'?!z34!sA$SB@!z346!xh'!z01P!sF2!z0=!zZ/!z0%A!z0=B:!yx6!{w&B!#5;:1MQB8QB=!y~i!#4>+;O2!z1G!#mp%!w7$L!w719!w7'C!w74:!uK%D!w74:!w79T!sF2!w7=U!sP';!w7'E!~AG;!#3d'F!wJ6;!t}%G!wJ8!uS4!sT&!4|[$NQBF!uC2U!tC2!uC=V!sP'<!uC'I!uCG<!#4^<<!tj%J!u@6!yWNI!yWG?!yWF!$uI%!v\/=!tp%K!y14>!y19X!sF2!vl=Y!sP'?!vl'L!vlG?!y1+M!vo6?!t}%N!vo7!xn&M!u$2Y!t$2!u$=Z!sP'@!u$'O!u$G@!xn=@!t}%P!t}4!xlNM!xlGC!xlFL!xl+!u1+A!xS9\!sF'B!vQC]!sP'C!vQ'Q!vQGC!vQ=C!vQ%R!vQ5!tm+]!sm2!tm=^!sP'D!tm'S!tmGD!tm=D!tm%T!tm2!x>NQ!x>GG!x>F!$e1$!v1%_!tn'E!v1Ca!sP'G!v1'U!v1GG!v1=!4qb$BV!v13!tP;b!s_'H!tP'W!tPGH!tP=H!tP%X!tP0!wYNU!wYGK!wYF!$\\$!ul8d!t{'J!ul'Y!ul-!sY8e!sY'K!sY'!%LE&;!vE=L!vE=!4mQ$B[!vE[Y!vEGO!vEFX!'<y,!uj2g!t{'M!uj'\!#8%%EQ!-DK-1O2O1SB]Q2?O3!sb&h!sb'NO1f1O4SB^!vF=P!vF=P!vF%_!vF[]!vFGS!vFF\!0l~1!uv-3!uv%`!uv/k!u7'QO1f4O4SBa!uv=S!uv=S!uv%b!uv16OQ1:!#EI0!sO&c!s?$!$$v'2\!$$v>!#Jr-!$F{'B!%i#,p+023p+01op!,?,$KQ7@!0Cf$cp+01_p!$\g%1Wp+01Sp!%:J%1K!$%QKp+01Gp+01Cf~fzOOfvQ@7frQ!0e}2p+02`O5!$'v,2]!$3]44V!u=+eO2SBf!$+6&4AQ=6!up,Be!u[14p+02!uN$!$C1&!tg$!/{L$p+01\p!$l7%1Tp+01Pp+01L!u[PHp+01Dp+01@f{OOfwQ@7fsQ7Ofo!u^-1!'c#Kp+02c!{DGY!{DFbO:SBg!$0-$!$0B&v2e!-MU$v!yg/[!ygK!0U+4p!#rA%1np!,F]$KQ7@QB!y`$bp!$V}%1Zp+01Vp!%30%1Np+01J!w0P!$Cd$f}fyOOfuQ@7fqQ7Ofm!ye3_!ye1!-#N&Bd!$2]+4@!yM1!|&C!}J1T!}J%hp!|>~!|>:1O6Q1M!-Ll&!|<%!{gP!u@1!+v$$Bip!{{~!{{>SBj!$GC$3FQ24QBjO2!,8I$QBj!wq$QBfO4O2QBgf0!uk/_!uk0!z]/X!z]86!zb,!u}7W!u}%kp+01fp!zu@!u}PJp!zu-OOfyQ@7fuQ7Ofq!xB0!uz-!uN;Y!#5W'l!uQ17!zo,!uQ7!5KR$Bmp+0!$<^$!zo=!uQPKp!zo-OOfzQ@7fvQ!0pe11SBn!xB,n!xB%!}E&lO2!xJ$!uqD!$HV&SBo!uq18!{H,!uq7Y!uq%pp+01!}b$!{H=!uqPLp!{H1OOf{Q@7fwQ7Ofs!ut1q!ut,q!ut0oO2O4!#8aMg!#8aF]!#8aE!5^T$!w8A\!|S8:!|X,!w57[!w5%rp!$G%%!|X>!w5P!#8x$p!|X+OOf}Q@7fyQ7Ofu!|V0!w2'!uN;!$@G'Bs!uQ1;!|X,!uQ7!-=^$Btp+01kp!|X@!uQP!#8r$p!|X+OOf~Q@7fzQ!0t'11!yR0s!yR$!5PM$!#Aa4!$Kt$SBuO2SBvO2Q1r!v5B_!x]8=p+029p!0\\$!v25^!v2%wp!$>s%1ip+01ep!$b'%1]p+01Yp+01U!v2PQp+01Mp!%ur%1EOOSBxp+01AQ@7f|Q7Ofx!v84f0O!4S6$1f0QBu!{&$O6!um6Bv!u[1<!#3N+!u[7]!u[%yp+01lp!#3N?!u[P!#<A$p!#3N'O!xx$@Q@7f{Q7Ofw!xj5Bu!xb&:Q@7!#J+1g!#CCJ`!xX8>!~<,!u{7_!u{%zp!#Ci'p!~<;!u{P!#D6,p+01!0r-$1Bf0f}Q7Ofy!#C^2kO5i3w1bpB013wf:Q7:g05LWSB{Q79!,`E-4!/js%B|eSB}QB|Q43!+'>3!vW$!~l%~!+'A$!5Oz$B~O1SC0Q>{O2SC1!,8S8B~QC!+mF&C0O2SC2Q=T!+o[%!5EoG!5PH$K!+nb3>|OBSC3O!zX$OO4SC4QC1!/3>14eO4SC5!/3A455O4SC6!/3D45YO4SC7!+o&_g!v_433O2SC8O2SC9O1SC:Q1`Q!5D[$C9!yM$C;!+obOg!#T&%TO2SC<O1SC=!sy-!#lZ$C>!+p20{Q1YQ<]O2SC?!5@K+<!5DW+<!5DW+C@!s/'A!5@K/<]!5@K3CB!5@K/<^O2SCC!+fU,3SCD!/5u459!,Vk%`!/5u$59!/5u35!/S6$O!+gh/!-1|Rf<!0Ct$CEQC@Q=fi3x!5,W&!,[r$xpB!-,nbi3y!sz'!,]R$y!t$%i3z6cstr11!s6$zi3{!s6%!,]&${!sd$!+gl~!+gl,i3|3LV!tG%|!s9$UQ=geQ!~V%!|K%!|8%!{}%!{jaC:Q!{8QC=Q!zn257Q=b!4ee$=eQ5!5MX&1s!s='SCFO2SCG!y40C?QCAQCBQ!z28:!z22:!z25<!z28!/Yw4Y!tl+!-SO+Y!,^y$CHO1SCI!s<&=b!,e>&YQ:[!u3,JO2QCF!,xw1b!sL$^Q4}eSC!2aH%CGQ1NQCF!5H`&6GQ:a!sn,LeQCL!/[W:5!/Z4$!,vD-5E!,vD15E!,gB&!ux%!s5%SCM!,vG2!s@$!/[W1CM!#3E$CM!sk'!/[W&5!5O_$SCNeQCN!0O='<!0N[/COQ:kf=!}Y&P!0O+-B!sO1QQ:nfC!sO&RQ4~f6!sO&G!sO1SQ51QC!5'n$zSCTfH!s[&UQC@!/\aA!,sV'!,sM+5O3Q5Z!,sr-!0O-$;DO2Q:qO3Q!,sN2SCV!,#+7:s!+~y+!0NF42Q:u!+}f$SCW!-2E?7Q<2O4SCX!,#,8!sR2:x!0M[4!,tY~1rQ5o!0Lf>1;Q5nO1SCYO!/]Q$!0LcO!,#gZ!-@V$6!,#Q'SCZ!+~FC!u|:!0PRU66!0PR2C[!vjI=c!vj366!vj-2!vj$!vg&!,uPP!s=9=d!,%U_!,+}$!w-+!sr+=nO8SC\!teE!0NRD!,>[f!0N$,!,wF+SC]!,&H~!,&H/!,wi'2Q!0K}+SC^!,&T%Nf1!#8<%SC_QCH!0Lr+C`!#9M4f8!,we$SCa!#7W'!#;y$>k!s]'b!s>&<>Q<?Q<@Q<AQ<>!#;'-!s+/SCc!sA;!,'0UCG!#9_%!4<f$QCJ!#9`%!s6&!,O5+5QQCFf<fAfBfKp+07gp+07op+083p+08;!/[i/!wg%!#Bb$!/[i$!#Bt$<!s8-!#C@$!/[{&!vY%C!0f7$!/[V$kp!,y#8!/[hd!-K;,!#D?%zp!#C}~!#C}7p!#Cv-!#@5%sQ79!#@I$!u}$O3!$x&/2f!#S+8!#V\&7:!#V\42p!4uw$!#Yc%6Z!t6$`Q1dQ=Nf0O!/0w'p+02hO2SCd!#=G%1p+02[Q3U!#W2&!s\'Q3U!s]1gO2SCeO2fZ!$Dda!$s2&2mfz!$Dd5`Q!$Dd8a!$Dd8!tA'!sy%nf{!sy6a!sy,SCf!s|0b!s|57Q1MQ2l!s+$!5E,$n!5F=&v!#TC-j!#B~$0120QC!1u\%!6Gh9!s[,iO2SCg!sS,!6Gd5!+lv&!sU&O!#Ui,CgO2Q36Q!6G/'C!1RL%O!$S@To!#f$Fe!#f$En!$Yi%!wM,30f}!wM6c!xH:d!wJ]mO2SCh!wM+!tB5d!xi/i!wkJlO2SCj!wkLl!wk2jO2SCk!wn1i!wn2!uUIn!yy-!uR5e!uR/l!uR?Ch!uCLm!uC2hO2SCm!uC1l!z1Y33!z1Gi!z1E3!,2i$!v_E31O2SCn!vb>h!vb/o!y6I30O2SCp!vqK30!vq2p!}{3o!y14!uJ?2!y'@i!uG/q!y'@n!u8L1!u82nO2SCr!u;1q!y%X7!y%Gm!y%F!$lV$!vW@4O2SCs!vZ>k!vZ,!vW@s!vWL4!vW2sO2SCt!vW0!tU5l!tU-!y,1!zWC5O2SCu!tlL5!tl2u!zW2!ti5m!ti5!x[N;!x[Gq!x[F!,%l$!v,D7!uV$!v&I8!v&1!sl-8!u\$!v6Ap!v66!tFI9!tF<9!tFFq!tF3!wTN?!wTGu!wTF>!wT+!ubB;!ub<<O2O2SCv!ueBt!ue3!4[g%pp!#?_%Bp+01P!s`6u!#5m-w!#?e-5!$bm4fAO8!$@},!5A_$2SCx!19}3CwO3!5km%pQCxQ!/Ry%pO1SCyf1!sV4!tg5x!#3z-SCz!$DMN3F!x1G|!x1FEO:SC!4bN%!$DP$CyQ7g!u6Fv!u61|O3!sdOw!sd1}O3Q3m!sd&Cy!vj%!5nM&Q6Fn1!5nC5!u<$WQ6GQCzf!5n9$Q6HQC{!/1P$!5fX2!5n%$pQCyQ1`Q;u!#EG$!$P<&Cxf1!u9+5RQ2pf!5mC$!uBE~!uB/!sj24f3!sjG!#|L$!sm16MQCy!s%&!v-$QCy!5nC$!v+2!5m@3pf!5n>$!tEHA!tE/f!5nn%Cyf4!sq%!0v?,JQ3sO4SC~Q3yO3SD0!ts+!vt%!ts%2p!5o5Hpf!5o5$!tsHB!ts0!5oe&pf6!1Da,!#Q?$+01BO1!$Kk+!s7'2?O2O4!wd%2pf7!s_7C!s_3C!s_-!|+%2pf8!sa7D!sa3D!tB/6O!vh/!sL-E!s]3E!s]+Q2p!wP&9QD0O3SD1!#3u+!vSHG!yg1SD2Q!6Xd-2!1je%!#92O!$X5Fp+01L!#4&ETO:i3}6Hpi_lopB113}i3~4HHB!$u^$!6A&%!sW$Z!v&&8!v&$f0QD1Q6OQCyQD0!z@$!v8PH!}h3!0SZ5!w[-I!wl3I!xK-!vbUV!vbJM!vbFUO:!vX%!vP'012VQ!xX1!uI7H!uI3H!uI5g05N4SD3!#H'@Q!#K\+SD4!w69I!#<s,D5O3!sr'n!/}76p+01J!sW$SD6!sZ&7!sZ,!tN3S!tN,f1!5E~&pB112]SD8!u<%MSD9!u<AR!#Mr,!t</!tp<K!yY/!s|;TO2SD:!tm;f0O3i405lemm!xG$40g05O>SD;Q2nQD4QD5O3fLO2QD8f0Q6Ng05O`SD<Q1E!sH$6Q6N!6+=%!5}_$jO3Q9s!sE&6N!sE23xO3Q40!s4%O2!{c$2i416Hlive2pB2141!u?&6B!u?/PO2O3Q!xy&!$[R6!v1$!yY&SD=!$[X4!sG&O!%8'&2SD>!$^S%p!tA%f0!/{s$D?!t-:M!$\];!sD&!t',!xx5@O2Q!xs&!u6;L!t-@L!t-/!u0+!t{<N!ss@N!t{?f0!yH%40QD;!t3$!vH%ffO2QD@f0QC~g05P:SDAO!0IT&D=!0Dc+C~!$j[$!~a-C~O3!wP5!$9J-5L!$9J$DBeSDCQDB!$9J/D:O2SDD!#Hu@!wM$!{~-2SDEO2SD!6LD%45QDDO1SDGQ1QQ!6bf$DEO1SDHO2SDIO2SD!6bf9DDQD!6a}&DGO2QDFQD!6bcRLQDEQD!6bX&DHO2OBO<fGO4SDKQDJ!$<393UO2O2SDL!$<3-DLO1SDM!$<3$DN!u+:LQDM!t='MO2SDO!$<3%!$;F%3=O4SDPQDN!$;F15SO4SDQ!$;F5cO4SDR!$;F46!u=$S!$;Fra!ur%TO1SDUQ!$:H'D!$[i$DV!$;CVp+01CO2SDWO1SDX!s|-!$WN$DY!$;F0g!z-?c!z-1ZO1SD[!sy-Z!sy%\!$3gA!/'o$SD!1+N$O!s9$!$3j4j!$3j5SD^!0ffL5o!$25360!$25160!$25/!s5&SD_O!$251!s@$!$251D_!$25$D_!$2526!-sP$SD`eQD`!0ffD!$1]'D!$1]/DaQCTfE!$1Q$DbQC@!}0,1!1n7:!-|l$b!$/#D!0]LV!-k=$!1l='SDc!-'PF:EQ!-yl$!->6,O7SD!$&e+Dd!$#vT!v&0!#7?$>T!-N;%Q1Qf2f3O2f0!w_$!sE&U!1LO$!sE$3f4O2f1!yy0!#~37f0Q3rQ1JQ2?!#7|+2<O1f`!1mF/!#}@T!#:i42!%H^'!2Ei$!6z4$!sD/O!0ZC'!#}_F!$B~N42!$BV$!#@&$!s+$!#}c~!#}c@i434Hbd!uT$4!-ae$!0FS%i443Dpi!s?$4!#>L6J!va?1J!va%g05QkSDe!-xi$56p+01e!#]B%!5L[%DfQ7Rp+04!/}r$!-xh%!#=T$!sG%g!$Y$$f0O2SDh!~k&hQ1QQDgQ45Q;jQ7RO1SDiO1SDjO2SDk!z-$+06]p!%^a,3Yp+058p+01g!#^u/!4|$%DlO2SDmQ7g!$sz$!-Re&D!|m$!1J]$!tX$2!#@x'1SDn!#?Y/M!#?Y%oeSDpQD!5F?$3QDL!#?NDN!#8F0qO2SDr!vz%DM!#?F,qO1SDsO2SDtO2SDu!#=@>DOQDrQDt!#?>TqQDs!#>#&s!#?>%HO4SDvQDu!#?>:V!#<J$w!#?>/wO1SDx!#?>%y!t|:wQDx!t='xO2SDz!#?>1>O4SD{QDy!#?>2TO4SD!2>:55dO4SD!2>:56!u=$~!#?>rb!ur$E0O1SE!6q8,E!0Ij$E2!#?>ZDO2SE3O1SE4!s|-!-:4$E5!#?>Md!yv0E6O1SE7!sy-!%J_$E8Q4gQ!|Z$E9!sD&!|c$E:!#?WA!#?1$SE;Q!#?W'j!#?W4l!#?W6E<!-i3A5Q!$GX/!-qmT!$C39>Z!-WG:4O6SE=!$>v,!-qwJ!s+$`SE>!$<`,!//q+3}!#;U$f2O2Q!-r&6!$:I$SE?!%?<%eQ19fVO2SE@Q1Q!#4_$62!#4_$EA!wa$O2QE@!s=$fU!/%J/!tx%!->JR!#:H'5!#:H$3pB214!u`$!#:N~!#:NFp!#:F,!$jf%DmO2p+05KO6Q6GO;i463HyqpB0146i472!s2&7g05SKSEB!wW,Dg!/D`+!#9%%B012]!#:I+O3eO7!19l+eQD!3v,$g05TbSEC!%je$!{e$1!3+x%!#g{$p+01PQDAQ!#Q-$!#NK$!#M,$!#Lr$!#L_$!#LL`DUQ!#KuPDXQ!#KP1D[Q!#Jg=D]Q!#J%7!}P4!}J7!/hn-!$L~A!-]u/!0b/G!#ov$!0as%1JO1SE!zA%!{_HSE!zh%!$A_?!{R~!{RU6OQ2}!1Y6A!s%~!s%~Q3[Q;F!0+e2!s$~!s$HSEFQ2!$hf$Q!-NO$f0O1O2Q3!4tI%3:SEG!~<&!-_2'!sO$QEFO1SEHO2SEIQ1WO2SEJQ1`Q7?!s4&K!-_0@EIQ7?!-_0b1J!t\$!#9x$JO2SELQEHQ7>!-_6QEFQ7>!sn&7>O2O<OBQ1WQ1W!t''!uI$MO<SEN!#5>~!#5>~!#5>~!#5>+!-X}07>O2SEOO3SEPQ5sQ;^!#5WM!#?2$!si%QQ;e!#5c&Q!#5\P!#3|$!#5\~!#5\i!-z6'1`QEI!};$SESeQ;jQ7bO1g05VCSET!5qY8!6,=4!5qifOHO6p+03oO<!#>_+!3D<+!#>Z'!#P}%7?Q7d!#>Z+QQDAQ!#P/$!#Mg$!#LI$!#L6$!#K{$!#Kh`E1Q!#K9PE4Q!#Jl1E7QE8!#IjAi!$Y,%!#Ig&i!#Ig4k!#Ig5!#?:~!#?:+EP!#?:OQEQ!|VZ!#Y&$!#?4~!#?4ug05W_SEVg05X?SEWO1!#;8+7?!#;88X!zr&!#;8'!sO$QEVQ1RQ1jO1SEYO1SEZO1SE[O2SE\!#8o%]!sW+g05YZSE^Q1OQEYO2SE_O2SE`!sO&a!#;cA\QE`!#;cb7?!u/$!#:s$?O2QE[QE_!#;`RZ!sZ&1r!s],EV!sL/!se$Q!ua$!0AQ']g05Z7QEYQEY!tQ&EYO2O<!#<H,!#<=$b!~y~!~ygg05Zd!x4,cQ3!'vx$N!s:,!/lk&E_QEY!%cE&1`QEY!/B\$Ee!sG,1O!$@X$SEf!s5$r!#4%Ak!#4%1k!#4%4m!#4%Y!/$e/!#VjT!#la9!#W%9E=!#4z@!/f9$!#>s$!vt%g!-sl+!/0{VEgQ5s!/g2,;d!-t_0!#@SDEPQ7w!#n$$!#@E'!#XkNpB!/+k3!yR$f!2;\+!yE,Eef!%nh%!#H2$Qf1!#A0%h!#nE$Qf1!1ke$Ei!#m{;!1I|,!t/$<!z,$QEdf<Q1Jf=!#my-!$j@$!#7c%!#7{$!#Y#/SEj!s/$!$k#;i483z!78u$48i493H!s3&9p!#B0~!#B0[!#7n-EWO1!#8E'SEk!#BB$dO1SElg05[F!6DeKEm!#AW$l!#AW-!#A?%!#AW-9p+01h!1l>$!#AW+RQDA!#jw/N!#jw$EneSEoQEn!#jw&w!#jwDO!#d#0pO2SEq!#jw%x!#jw+EpO1SErO2SE!ur$t!#hy>DzQEqQEs!#jwSEpQE!2%1%QEr!#jw%IO4SEuQEt!#jw:W!#5p$v!#jw-EvO1SEw!#jw$Ex!t|9EvQEw!t='wO2!#jt1?O4SEyQEx!#jt2UO4SEz!#jt5eO4SE{!#jt5!u:$|!#jtrc!uo%}O1SE~!#8'%45QE}O1O2SF0!#jtZEO2SF1O1SF2!s|,F!{a$SF3!#jtMe!ys0F4O1SF5!sy-4!sy%6!#:l;E;Q!#iuHQ!#G7c;b!#G7P1Qf0Q;AO2SF7!#GAXF!1z%$!#GA~!#GAp!#3b$!#F^$;J!#Ej$F9!s4$P!s4&:!#Ex@!254$;Z!#CR-F;Q!~=%!|z%!|g%!|T%!|AaE~Q!{jQF2Q!{E2F5Q!z\~!z\H!2'_$!#XPRQF7Q;OO2SF<!#XQ[F!%%hE!#=G~!#=GX;J!#=5$F>e!v%&;BQ;k!#=L&F?ep+03_!#<g-h!2%g+5\bSF@p+05:p+01i!&Zj%_p+01Sg05^QSFAO6Q!1^&$iO1Q:P!%{R$p+01j!$'l,PO1frO4!&/T$!sC6Q!%|G'rO2O1SFBO4fm!$&4%2?Q1r!sa,k!sa-Q!&$4$!x^$1fyQFBfnO6O4!2%0%!tT9p+06!&cX/3]p+05<!t'&!3&x15!5mD%FCO2SFDQ7gQ5]g05`ASFE!&t}$Y!tw&FCQ1rQ:A!t]%SFF!#?~/Q!#?~$FGeQFG!#=U:!%5V$FH!#@:DR!#9E0IO2SFJ!#>1'FHO1SFK!#@B+FIO1SFLO2SFMO2SF!$BU9FHQF!1Xs&FKO2QFJQFM!#@JSFIQFL!sm'L!#@J%LO4QFN!up;Z!up%O!#@G-FOO1SFP!#@G$FQ!u%:OQFP!t:'P!#@G3BO4QFQ!#@D2X!1e265h!1e266L!1e2a!#@;5f!uc%RO!$+-,FRO1O!$+'[HO2SFS!sv0S!sv%!#@/Kh!yh1T!ss0T!ss$!#So@m!#So1m!#So4o!#`r]1!/~VtuQ:D!/Di,FU!$'KSSFV!{x'EQ1rf0f1O3SFW!$'97SFXf!3-#%65fSO!0`s4!$&aYp!$&Q~!$&Q\FD!$&Q$OO6Q1rQ:LQ5]QFEO1f0!0|$$!6If']SFYO<!&su6!#7C4!sj&O7Q!7<0&+03Y!%i]I5R!%i]6!6[{$lp+02h!%i]5p+01!}T$p+02`p+02\p+02Xp+02Tp+02Pp+02Lp+02H!%i]N2Dp!0u,%!%n'%O!2L1$Q7:p+020!3U$%!3{c,O2SFZ!v4$fb!%@P/3YQ6t!uz06q!sN$!}n$!sZ&O5Q!7-?C!$eJ4_!$eJIV!$eJEZ!tq6^O1!ww?S!ww8!v]$mp+02i!ww:S!ww'ap+02]p+02Yp!6X^&Qp!1}#%2I!wwPEp+02Ap!%uY'!ww%5!ww&1!ww&!&3=/!uO$!'\>&7!+RwI!s/y!&Bf%!6Bt+!vR$g05aUSF[O2SF\!wA0!18D%F]!wD/!5rx/!sT%6!sb$^!,/'&!+Kh$Q7E!ss+Q1J!#bq$F_O2SF`!w21!sM,7JQF_!7%z/Fa!wK1!4Sl/2!3k%%2AQ!6$~>F]!3|{1!6$~%F]!&N#%!sN&1JQ7S!#xi?!ys+cO1!#xqp!tW%!3qT:JQ7?O!2%#%Fb!z=$!6{r%!3cG%!s8+7!%A'1!}1$!5:Pc!s-&!6MdS!~=$g05boSFcf!6zL,!~H8!&>=73!}z$np!7M7$!~H8T!~H'!v8$^p!0r\&Vp!7P^&!y;$!&>PO2Fp!/kU%!%{I%!z/%6!~H&2!~H&!&<-,!6zi,!uT8U!uT83p!6{\&k!uT:U!uT'cp+02_p+02[p!0h-%2Sp+02!th$!&>MO2Gp+02Cp!0>b%2;!uT%7!uT&3!uT&!&<?,!uM$!6{%~!6{%f!#4m1!0fM%Fd!#4m;!#4b6!#4L3!#41@H!#41%D!#41@d!#419d!#41[f!#41~fQ!#3m$@!#3m3@!#3m~!#3mSSF!7{Q$vSFf!$rZ&2wg05dO!#@v+!vt$!6|B~!6|BA8?!6|B'8;p+03\!~n$!%a7$!6|E5!~Y/!7[Q'0p!7=:W!#3q8p!#3UD!t31!s|-!#3F7p!&D\0fl!#Xa%1vQ!#_l%df0Q!9FV,!wo$1SFgp+07g!/<h&!v;$O2p+03LO6f;f9ff!#Y;/U!#Y;%heSFiQFh!#VL:]!#>{$j!#Y>DV!#RT0kO2SFl!#W$+jO1SFm!#Y>,kO1SFnO2SFoO2SFp!#W;9jQFm!#W;&mO2QFlQFo!#Y>TkQFn!sm'n!#Y>%PO4SFqQFp!us;^!us%r!#YA/rO1SFs!#YA%!#t`9FrQF!$_r&Fs!#YA3FO4SFuQFt!#YD2\O4SFv!#YG5lO4SFw!#YJ5!u:$x!#YMrj!uo%yO1SFz!#Wc,y!#pi${!#YSZLO2SF|O1SF}!s|-|!s|%~!#YYM!%Pt/SG0O1SG!#Y\,G!$`Q$G!#Y_A!$t=&G3!#Yb'61!#Yb363!$^?6G4!#YeG!3/9+69!%ng&8W!#WW~!#WW~!#WWD!%q%'7!7%_%f8f7Q!#3i$!|z%!{_%!{L%!{9%!z~aFzQ!zOQF}Q!z&2G1Q!yA>G3Q!x[K~Q!6~{+8BO!2:}-!#],~!#],~!#],8!x?~!x?~!x?S!%|p5!3YY>!0~t'[!%Bq%!1<>@!&04%!1<C@6`!1<C$c!s,%!sD2!s613!&1|'O!1<PguQ<4!$9&$>h!&&r2!$k{:w!&0RY!&+GB61Q<!8OV'!$lo97O!0E3h>h!4'K'!0T<-6gO2SG5!0T<-!t;fG5!4'aT!4&,D!76$H!1O_'!2cu0!&-?]!&-37!$XK$f4!$pR%!1NP$6o!0DT+f5Q5qO2Q!3RP'Qf!16O%5|O2Q>n!sW%!4%[$1^!#<z2!s+>!&,DB!2Tg'!&+v,6!#V3,29O1f`p!&\A%8Bp+08Jp+08Sp+08cO!#7R$!#n7~!#n7~!#n7?!'>]0!#Y7'Q1N!s91!wW&efhp$1Jf1!#i&'!7975+03[!#j}8_!t&%!#Xa~!#Xao!1j~%G6!#Xa~!6ty%2!7&U@G!6|+9G6!#Xa[d!#Xa~!#Xa&>!#Xa3>!#eP~!#ePYf0O5!/`1&p+03\!z~9`!z~~!z~w!1I/%G7!z~~2!6vu%2!7++@G7!z~:7!z~\e!z~~!z~+?!z~4?!z~~!z~\1f!7<62Fff!7<6-+03]!{;9a!{;$!7<;?Fe!sn/^!sn9b!sn'!7<JS1p+03c!#{~IZ!#{~A!7=6~!7=6k!}^2!270%G8!}^~2!6tY%2!7%U@G!7/Y9G8!}^\h!}^~!}^+B!}^4B!}^~!}^U!|O/`!|O9d!|O'!7>d~!7>dg!z}2!1Xn%G9!z}~2K!z}&G!z}A!71T9G9!z}\i!z}~!z}+C!z}4C!z}~!z}aa!z}9e!z}%!7@0M1p+03g!#8FI^!#8FB!7@t~!7@td!|A2!5~M%G:!|A~2!4l?%2I!|AA:!|A::!|A\k!|A~!|A+E!|A4E!|A~!|AV!zI~!zIXC!zI9!6$r%G;!zI~2N!zI&J!zIA!7;19G;!zI\l!zI~!zI+F!zI4F!zI~!zIS!#7b-e!#7b8!8[h$!7C_N1p+03k!#7bIb!#7bB!7DK~!7DKd!|?2!6+0%G<!|?~2!4y^%2L!|?A<!|?:<!|?\n!|?~!|?+H!|?4H!|?~!|?M!z8~!z8PF!z89!6-U%G=!z8~2Q!z8&MQ!7Ei>G=!z82!2&i$QG=!z8/?!z8Oo!z8x!7Fw'!z8%I!7FX0!s8+!7FN~!7FNM+03i!#7I8m!#7I$!7FSM1p+03o!#7IIf!#7IB!7G?~!7G?[!|-16!/'@$SG>!|-~2!6~?%2OQ!7G>>G!5u_2!7G>%G!5u_/A!|-N21!|-yA!|-0K!7H,0!s8+!7G{~!7G{~!7G{i!z#+E!5xE0>!yrqT!yr&PQ!7Gm>E!5xA2!7Gm%E!5xA/B!yrO2!yryD!yr0L!7H\0!s8+!7HR~!7HRE+03m!#6r74!%;y$!7HWN1p+043!#6rIj!#6rB!7IC~!7ICR!#6i1!9U;%G?!{u0@!{uq!7%@%2RQ!7IB>G?!{u2D!#6i%?!{u/D!{uO4!{uyH!{u0N!7J10!s8+!7J#~!7J#~!7J#X!yn2!2hO%G!7]u0!7J&-!ynfW!yn&SQ!7I~>G!7]q2E!yn&!7]q/E!ynO5!ynyK!yn0O!7Jm0!s8+!7Jc~!7Jc=+041!#6]85!#6]$!7JhM1p+047!#6]In!#6]B!7KT~!7KTI!{d2!+\[$SG!#?K0!7KW-!{df!7+N%2UQ!7KS>G!#?K2!7KS%G!#?K/G!{dO7!{dyO!{d0Q!7LB0!s8+!7L8~!7L8~!7L8G!y]28!y]&B!y]0!7L;-!y]fZ!y]&VQ!7L7>GB!y]2!7L7%GB!y]/H!y]O8!y]yR!y]0R!7L~0!s8+!7Lt~!7Lt5+045!#6;89!#6;$!7LyM1p+04;!#6;H22!#6;B!7Me~!7Me@!{S2!/&g$SG!7oJ0!7Mh-!{Sf!7/\%2XQ!7Md>G!7oF2!7Md%G!7oF/J!{SO:!{SyV!{S0T!7NS0!s8+!7NI~!7NI~!7NI6!yL2;!yL&D!yL0!7NL-F^!7NL3!yLS]!yL&YQ!7NH>GD!yL2K!yL&D!yL/K!yLO;!yLyY!yL0U!7O70!s8+!7O,~!7O,,+049!#5q8=!#5q$!7O2M1p+04?!#5qI6!#5qB!7Ov~!7Ov7!{B2!/&M$SG!6QI0!7Oy-F^!7Oy3!{BS!72j%2[Q!7Ou>G!6QE2!7Ou%G!6QE/M!{BO=!{By]!{B0W!7Pd0!s8+!7PZ~!7PZ~!y;5>!y;&F!y;0!7P]-F^!7P]3!y;S`!y;&\Q!7PY>GF!y;2!2[2%GF!y;/N!y;O>!y;y`!y;0X!7QH0!s8+!7Q>~!#5O$=!#5O8A!#5O$!7QCM1p+04C!#5OI:!#5OB!7R/~!7R/-!{12!/&,$SG!8,20!7R2-F^!7R23!{1S!75x%2^Q!7R->G!8,-2!7R-%G!8,-/P!{1O@!{1yd!{10Z!7Ru0!s8+!7Rk~!7Rkp!y&2!6S{$SG!6al0!7Rn-F^!7Rn3!y&Sc!y&&_Q!7Rj>G!6ah2!7Rj%GH!y&/Q!y&OA!y&yg!y&0[!7SY0!s8+!7SOy+04A!#5,8E!#5,$!7STM1p+04G!#5,I>!#5,B!7T@~!zx5!6XK%GI!zx0!7TC-F^!7TC3!zxS!79-%2aQ!7T?>GI!zx2!3ke%GI!zx/S!zxOC!zxyk!zx0]!7U-0!s8+!7T|~!7T|_!xq2!1M,$SG!8:o0!7U#-F^!7U#3!xqSf!xq&bQ!7T{>G!8:k2!1|t%G!8:k/T!xqOD!xqyn!xq0^!7Uj0!s8+!7U`q+04E!#4c8I!#4c$!7UeM1p+04K!#4cIB!#4cB!7VQx!zg2!/%E$SGK!zg0!7VT-F^!7VT3!zgS!7<<%2dQ!7VP>GK!zg2!2#M%GK!zg/V!zgOF!zgyr!zg0`!7W?0!s8+!7W5~!7W5N!x`2!1QK$SG!6wv0!7W8-F^!7W83!x`Si!x`&eQ!7W4>G!6wr2!2$h%G!6wr/W!x`OG!x`yu!x`0a!7W{0!s8+!7Wqi+04I!#4A8M!#4A$!7WvM1p+04O!#4AIF!#4AB!7Xbo!zV2!9B\%GM!zV0!7Xe-F^!7Xe3!zVS!7?J%2gQ!7Xa>GM!zV2!2%%%GM!zV/Y!zVOI!zVyy!zV0c!7YP0!s8+!7YF~!7YF=!xO2!9AV%GN!xO0!7YI-F^!7YI3!xOSl!xO&hQ!7YE>G!8M~2!7YE%G!8M~/Z!xOOJ!xOy|!xO0d!7Z40!s8+!7Z&a+04M!#3w8Q!#3w$!7Z/M1p+04S!#3wIJ!#3wB!7Zsf!zE2!'Dl%GO!zE0!7Zv-F^!7Zv3!zES!7BX%2jQ!7Zr>G!70J2!7Zr%G!70J/\!zEOL!zEx!7\$'!zE%f!7[a0!s8+!7[W~!7[W+!x>2!'Hr%GP!x>0!7[Z-F^!7[Z3!x>So!x>&kQ!7[V>GP!x>2!7[V%GP!x>/]!x>OM!x>y4!x>0g!7\E0!s8+!7\;Y+04Q!#3U8!%J9$!7\@N1p+04W!#3UIN!#3UB!7]+]!z42!/$=$SG!8[t0!7]/-F^!/d<3!z4R3!7Ef%2mQ!7]'>G!8[p2!7]'%G!8[p/_!z4OO!z4y8!z40i!7]r0!s8+!7]hw!x,2!9DU%GR!x,0!7]k-F^!/bq3!x,F!7]g/2!x,&nQ!7]g>GR!x,2`!x,&R!x,/`!x,OP!x,y;!x,0j!7^V0!s8+!7^LQ+04U!#338Y!#33$!7^QM1p+04[!#33IR!#33B!7_=T!y{2!&F9$SG!7B90!7_@-F^!/b33!y{F!7_</!7Ht%30Q!7_<>G!7>\2!7_<%G!7>\/b!y{OR!y{y?!y{0l!7`'0!s8+!7_yf!wt2!9C;%GT!wt0!7_|-F^!/`h3!wtF!7_x/5!wt&1Q!7_x>GT!wt2c!wt&!7Fr/c!wtOS!wtyB!wt0m!7`g0!s8+!7`]I+04!&M+84!&M+$!7`bN!~i$!&LxI2!&LxB!7aNL!yj2!&?&$SG!8lZ0!7aQ-F^!/`&3!yjF!7aM-3!7Mo%33Q!7aM>G!8lV2!7aM%G!8lV/e!yjOU!yjyF!yj0o!7b<0!s8+!7b2U!wc2!9A>%GV!wc0!7b5-F^!/^_3!wcF!7b1-38!wc&4Q!7b1>GV!wc2!7b1%GV!wc/f!wcOV!wcyI!wc/30!7bx0!s8+!7bnA+04!%\984!%\9$!7bsN!~G$!%[AI2!%[AC!7c_B!yY2!,\P$SGW!yY0!7cb-F^!/]y3!yYF!7c^-3:!yY&6Q!7c^>GW!yY2!7c^%GW!yY/h!yYOX!yYyM!yY02!7dM0!s8+!7dCD!wR2!9>^%G!8v\0!7dF-F^!/\V3!wRF!7dB-3;!wR&7Q!7dB>G!8vX2!7dB%G!8vX/i!wROY!wRyP!wR03!7e10!s8+!7e#9+04!%Tx84!%Tx$!7e+N!}}$!%TxI2!%TxC!7ep<!yK2!7=L4!7ep/F^!/[p3!yHF!7el-3!7U}%39Q!7el?!tf2!99N%GY!ti0!7el-F^!/Wu3!tiF!7eh-3>!ti&:Q!7ehD6!7$?%GZ!{A$SG[!{D,!7eh%GZ!{D/m!{DO]!{Dy!$]z/37!7fQ0!s8+!7fG/G\!{G1!%L]84iO1O2SG]!7fVO!{J$!%L`I2!%L`C{O:SG^!{M%!s+%i4:3ms!+G6$:!wP,lQGY!#4>1!7gB%GY!wx/l!wxO\!wxy[!wx06!7h'0!s8+!7gy4G[QG\!w~1G]!~Y%!|o9^!~W5!7gy-F^!/Zl3!|lF!7gu-!:6d'<Q!7gu7!x%'f!7gu16!,eX$!ww2p!ww%!sH%!,`H%!x%-p!x%O`!x%y!$Y5/3:!7h^0!s8+!7hTD6a!uU4q!uUOa!uUy_!uU0;!7i=0!s8+!7i35+04!%H_84!%H_$!zc>b!zc5!7i?-F^!/Pz3!zcF!7i;-!:/_'@Q!7i;\1p+04!%JDI2!%JDBp!7j#C6c!y64t!y6O!&3{x!7k5'!y6%>!7jh0!s8+!7j^<!u4J!&-1x!7kl'!u4%?!7kG0!s8+!7k=3+04!%A/851!{BCf!{B5!7kI-F^!7kI3!{BF!7kE-3!&lX%3DQ!7kE_1p+05!%BoI2j!{EF!7l1:!xpJg!xpy!%_E/3B!7lr0!s8+!7lh-9!$V'/3C!7l30!s8+!7l%1+05!%7s855!yICj!yI5!7l5-F^!7l53!yIF!7l1-!9t`'HQ!7l1_!yI$!%9[I2n!yIF!7lu-!7le'!w=%F!7l@0!s8+!7l6/!sQ%G!7ki0!s8+!7k_/+05!%,F859!wfCn!wf5!7kk-F^!7kk3!wfF!7kg-!9eU'LQ!7kg_!wf$!%/-I32!wfF!7lS1!w5%Ip!7l-2+03Jp!7l-%!7ky0+03Kp!7ky%!7kl,+05!${$85=!wSB72!wS5!7kx-F^!7kx3!wSF!7kt-3!%Vi%3P!7ktc!wV$!$|kI36!wVF!7l`4+03M!#6{$3Q!7lS,+05<!w#9@!w#C5!w#4p!7l_1F^!7l_3!w&F!7l[-3!%K-%3S!7l[=Q:HQFb!'3J1!#Ag%!-2027!,7/&!-2U$!<Y<25ejSG_!w+%1O3O3SG`!xQ$p!81G$r!6~'4!t7;!1I\'Ga!t:7Q!t5%7!t5%!4U-&!7J_1!s{48!s{+!#A~&1Q:L!t&:8O1O3f1O2Q:LQFbf!7Jj-!7J^'!t14!1<D'Gc!t1E;!t1$4O2g05gS!sK:<!sK$5Q1JQ3sf0g05i1SGd!sA$QC~QDAO3O6!7,F,J!7Ki'Q3s!tQ'!7L?-J!7_r+7?!sG&!6Un07=!&|g$GeeSGfQGe!&yr95EO2SGgO2SGh!&|jC3>!&ue0iO2SGjO!&zQ&GhO1SGk!&|j+GiO1SGlO2SGmO2SGn!&zd8GhQGk!&zd%GkO2QGjQGm!&|jSGiQGl!sm'l!&|j$p+029O4SGoQGn!uy;FO2SGpO2SGq!&|p-GqO1SGr!&|p$Gs!u2:qQG!'qk&GrO2SGt!&|s04nO4SGuQGs!&|s17DO4SG!&|s57TO4SG!&|s588O4SG!&|sr5RO2SGyO2SGzO1SG{!&z},z!#]|$|!&|vY34O2SG}O1SG!'qX,G!'qX$H0!&|vL3T!z70H1O1SH!'qU,H!'qU$H3!&|v@7Y!&|v$H4!&|v'7Y!&|v37[!&|v6H5!+thL7`!&g|$!+th,7aQ!+th07a!+s{&!tC%!s5%SH6!+th2!s@$!+th1H6O2SH7Q1NQH!4w6&!+tk'7b!sq&8eQH8!+tkJDaQCTQ!+tS-!4Q8U!7BoO!7p+H!++u+7SH9!7F[,!t;w!+=n'O7SH:O6!&nbH!#4L&MQ>\!#:W$;e!wX%!7Au'MQ1`!4b0%H;!5=r$Eh!sJ0!s++!&ma'f0ffQ1Jf`!''L5!+tTN!#9,-\!#9,$\!#9,'!6OVp!+?}~!+?}_GO4!#>C%6O2ei4;2Hn!sH$;pB0133!s+$!$;[$!7@27!sL-4Q;;QFbQG`O2ef6O6Q7fQ!#A\-O3p+08c!,S4%5Cp+03Qp+01H!#A&+QGa!#D`$,!3'V%Cf0f3f2O<!,p|2!sf$!sa<O7!'_%/!sU&!tB1!1Y\$O2!t$4Dp+01I!#Ac+QGb!t$?D!s''3R!s_&!/fT%!#IYLE!#IYI<!#IYEV!,ox35!6SI$!uG&:O1QGc!uG?G!s''3Up!/6^+!#D5%!%OD$O!/WF%!85`/!w#'Vp+01MQFb!x4+T!'A<+Fgp+09N!'@w,5C!'dK$3O6f<f8Q9!#iL$?Q7g!#<}-CO2SH<!,Zp,!s8%=!#H6%!+lb'J!+h1+!~'%QD<Q9uQ3qQ!857'Q9wQGgf1O2SH>!s6$x!t#/EO2SH?f1O2Q9yQ!s0%O2SH@O2SHA!sx&!sr%HAQ9sQH>QH@!7DD+7!7EB+!,@X%;w!uA/GO2SH!%}G%1`f1!7Pm'Q;U!#H&$!|`$:!$2>%ZQ1J!7EI-!,Cm&!'Xd+f0O4QGp!#;Q+J!5MB+1Q!v2&!t$/Q1V!5l}%!,BE$Gg!sb/1O!4~5&W!sY$+01e!#Gk/>!#Gk$HCeQH!#Bl$3QGq!#GND?!#@=0DO2SH!6Q:%Gr!#GF+HDO1SHFO2SH!vI$H!#E:>GtQHEQHG!#G>SHDQH!<yN&HF!#G>+:O4QHH!#G;/HBO2SHI!#G+-HIO1SHJ!#G+$HK!tp9HIQH!+aJ&HJO2SHL!#G+1oO4QHK!#G%2E!'w<67U!'w<689!'w<s5S!{U%M!'uO-H!$uy$!#FoY5O2SHN!sv0N!sv%!#FiKU!yR1O!ss0O!ss$!#Fc@Z!'w<07Z!#F`4\!'w<~!'w<6H!4>q+H9!#B4ZE!6i5%MQ!#Az'i!u<0!#Aq-UQ1JfT!'F?~!'F?~!'F?D!'</%3O3O3i4<3Hy0pB014<i4=2!s2&=Q:=QH<Q!#93%!83E$!-uQ,!#?B$MO3Q!7O>$!#c=$!5|q$!+24$p+01_f=f9!7-4+;J!+le$HPQ!+n9$;BO2SHQO2SHRQ52Q!#Vm$;LQHR!sY'P!sY&SQHQO2Q;RQHPQHQQ!s7$!+;;JJQ1JQEL!7Ef$HQO1O6Q!#U-$!#Se$!#SR$!#S?$!#S+`G{Q!#RRPG~Q!#R,1H2Q!#QD=H4Q!#P^7!+;BR!,CIV!+;Y$!4ZS,!+U$?P!+Cd/!+<0F!xa%F<!#@,$`QEQQF!5SY&!+<4R!s+$!+<1~!+<1r!6t1&Fb!+<#%!7>[0!|d&O4Q;lp+03Xp+01O!}-%1_f>f:Q!7;,1FbQ3tQ!7:_?FbQ;tQ!79w5!78z-;{!,AE'7?!,>e$!#ah2D!#@{%TeQHT!#^j:L!#;y$U!#A:DE!#:f0VO2SHW!#?=+UO1SHX!#AB,VO1SHYO2SHZO2SH[!#?P9UQHX!#?P&XO2SH\QHWQHZ!#AMTVQH!+dV&HY!#AM+@O4QH[!uv;M!uv%]!#AY/]O1SH^!#AY%_!u/:]QH^!t='^!'_Q255O4QH_!#AV2K!#AV7[!#AV7?!#AVt!wT$`O2SHa!#?l/a!#AY^;O2SHb!sv0b!#AYQ[!yq1c!ss0c!#AYE`!#AY1`!#AY4b!#AYH!#a8:g!#a84h!#a82h!#a80!,Xe%Hd!#a83h!#a85dO2Q1NQHd!#a53!+v8$SHeeQHe!#a5U!'M1/!#9s2!5C@D!#_g9;d!75=]:E!79{'!4mO+Hf!#`aC!8Di1!'Qg+!tYW!76W$!8GZ,!u-HEO!u-4g!5EFP!s+$!'Qg1Mf3!,RY'f2!75f$0O2QH;!xz$!sA+1Q1df!,X4%!,XJ-Q7>!,XKG!7U8$fa!#Dn$2Q1Jfafb!,XGkfXQ1dfWfX!{m%!#:?+!s7$!#bz~!#bz~!#bzU;iQFb!73^-FbQ<DQ<EO3!7{0$!72|U7@!4zh$Fp+01OO1g05j]!#IZ%Yp!1FV$!$8c&3?!/|@$!#?o%?f;!7Pu-!sN1Q!+T&&!$Pt%O1SHh!x,0!sV1!#?R6?!#?R%ieQHi!#<Z%HI!#?;D@!#8H0jO2SHk!tE%HJ!#?3,jO1SHlO2SHmO2SHn!#W]>HLQHkQH!#ygTHjQH!#yg&H!#yg,;O4QH!#yd;!+:E$Ho!#?$/oO1SHp!#?$%q!t|:oQHp!t='pO2SHr!#?'10O4QHq!#?'2F!#?'7V!#?'7:!#?'tT!uf%s!#=;/s!#?$^6O2SHt!sv0t!#?$Q!'~C0Hu!ss0u!#?$E[!#?$1[!#?$4]!#?$`b!#?$4c!#?$2c!#?$0!s5%SHv!#?$3c!#?$5v!#?$%v!#?$3!#?:$SHweQHw!#y7\!s%5!'nT2!8IV,!8Hw7Q!4xw=!s+$6`f8!4w`,Hx!s5/!8Hu1:uf8!'nH18!8G9%8O2SHyO4O4!sf/!4yX-!'ny'!tR5:w!tC0!s22!t>2:z!'o`K!#|R9!-yVI6c!7X%>!-yN'!7WnO!7Q^`!-w6&7!/68$H!'md%!#B/+Hf!'nha!,-O$Hz!'n]I!7Vxa!vk+:~!uG%{!'q@+6c!'q5l~Q5sQH{!srg!'tO$!8fu4!xG:DcQ!#F'$O!4{goi4>4__x!sL$4>Q!#33:!-xM'4!#5M'f8!4{M$!#54'!#Fg+f7!#F`11V!#F`&!sm&3f8O3Q!7U{$8Q;!7VN&bf9!'qr$!sr+7!t5$9!sr+9!#GT$!626H!$'Q7!'r49!-xR,4>!8E@&7!-$E%2?!#7|%!6$$%!#yZ%7oQ!,T{$!#;U'RO!&v9$!#BQ&oO1!5rj$Up+03Np+0:Ep+0:Mp+0:Qp+0:YO!#GQ$!,zVl3e!#DF03HO2O1!#DC:eO1!#IV~!#IV~!#IV^!#Gm1HhO3eO9!+t%+!#H^6O4p+08T!$$A&L!s''3Zp+01Qp!+t+27!&:$%H|O2SH}!+t+$!+dq$4!$$'%H|Q!+sp07@!#H\%~eQH~!#H\&o!#H\D!-QE-2SI0O2SI1!#H\%p!#H\+I0O1SI2O2SI!sN$4!#F^>HrQI1QI3!#H\SI0QI2!#GE%I2!#H\+<O4QI4!#H\:IO!tf$5!#H\-I5O1SI6!#H\$I7!t|9I5QI6!t='6O2SI8!#H\11O4QI7!#H\2G!#H\7W!#H\7;!#H\tUO2SI9O2SI:!#Fr-I:!#H_^7O2SI;!sv0;!#H_QW!ya1<!ss0<!#H_E\!#H_1\!#H_4^!#H_H!#q;4FVQ!+q?+7d!+q?~!+q?~!+q?MH}O2p+07>O6Q!+pw3!#46;!+pw'!7bb,!$6K$AO1Q!==K,p+07A!#3{$I=eQI=!}U&I5!#3{DB!y@1>O2SI?!xh%I6!#3{,>O1SI@O2SIAO2SIB!}}?I8QI?QIA!#3{T>QI@!~d'@!#3{+=O4QIB!#3{:JO2SICO2SID!#3~/DO1SIE!#3~%F!u#:DQIE!t@'E!#m^32O4QIF!#3{2H!#3{7X!#3{7<!#3{tVO2SIGO2SIH!~60H!#3{^8O2SII!sv0I!#3{QX!ya1J!ss0J!#3{E]!#3{1]!#3{4_!#3{Y!+9W2!/MR+!=CG0!/MR$!=C4%!#Se/g05l!6CG%lg!sl$YO2Q5X!/N&&!8uj;!=BOf!+=F<!+@c96!+@cF!/Emq!+C&\6k!#ltG!=Av$!7kr1!#M]]!+?]3!7l;'5O2Q>xQ>yQ!9Ag%NQ1OQ3Rf5!/Wh$IK!#5y%K!7lP8!#L'N!+?3%!+?0+7eQ2?p+09fp+09np+0:Cp+0:Gp+0:OO!#;m$!#;s~!#;s~!#;s><HQ!7mX07B!#:t%LeQIL!5~+&[!>,V$IM!7m`'1Q!7mc%!5NC%INQ!7mh<IMQIN!,g&%!#:6'3[!#:0&r!,L|$!ss+!#m:$g05mP!7m['O<!7nM%<LO<Q!7mY$!#:;9KO2SIOO2SIP!#<{DD!#6@0QO2SIR!#:o+PO1SIS!#=',QO1SITO2SIUO2SIV!ug:PQIS!#;&&SO2SIWQIRQIU!#=6TQQIT!sp'T!#=6+?O4SIXQIV!#L\&U!#<w'HX!#<o%Y!$,X>H\!#<g14O4SIZQIY!#<j2JO4SI[!#<m5ZO4SI\!#<p5>O4SI]!#<srX!#LX$^O1SI_!#;-,!/|&$I`!#<vZ:O2SIaO1SIb!s|-a!s|%c!#<|MZ!yb1dO1SIe!sy-d!sy%f!#=&A!#<_$SIg!#=,+_!#=,$H7!#59-SIh!,PLf!#b99!7t/I!5\:$!7s|O<R!#3G$f1!#3F-i!7t&9SO!+`'~!+`'~!+`'B!7tZ1Q33QI0Q;EO2e!#5-&n!#KD+O2!sA%O4Q!7t|~!7t|?pQ3!/|N%!#M'+71!/0R6!u,,!%8F-!s1+Q!7uD;6[O4SIj!sg&C!sg$!s2%BO1!0xu4pB013>!uz&2!7uGKF^O3!%$z$!s+J!7uA=Q!7tnM!7tL$!7t+$!7sq96[!0b|%SI!1>9$`Q!7sY2!vB%lQ1!0\^01E!|l$bQ6[O3SImQ!7s%-SIn!0Ry<1!tF&SI!8V-$Q!7rq+SIp!xK:F!#HC$O2!s$,!sY$!0ZQ&!7s$5!7r}~!7r}R!7[B?!/\%\!7ri'!vC%lO1!7rp&!z;&P!z;$SIq!7\IM1`Q6pQ<zO2SIrQ=1Q!7mPJ1!7mPm!5]AN!7ldN!yt84@!#3AF!#3-&4B!#3-+4A!#3-<!}^^!}C%!}'%!|Y+!|&;4EO1O3SIsO3SIt!|0Of!5hM'!7o63!7nc-=;Q6pO2!7Xs$Iu!sE$>!s+$A!s+$E!1&Y3!7lk$!tl%?!vm23!vm3@!vm-?!vm7O!5e25!s-&!5if0!%Q?'!s+~B!7c/~!7c/~!7c/X!y+$!7j[~!7j[f!#6?kk!#6?,!#62O!#6#%I!#6#~!#6#~!#6#J?!#6#OA!~8-@!#6#~!#6#ID!#6#$v!#?-P!#5|C!#5iS>!#5iB?!vW->!#5i~!#5i~!#5i~!#5i~!#5iBQ!7qmG1p+05O!~E~!~E=!%Lh2!=`l%IwO2SI!5E06!%LTD!#tw&Tp!5l?/!#Hz8H!#3'N3J!#N4,I!#3'~!#3'H3M!#K0Tf!6'M:I!5G{,!5o66!7t`3!%+[+N!/e~&1!7ti/!s@%!#Bn+Q!#NI'!82/+!se1!7ti2!sC/!7tc+!#^=2NO2SIyO!81b/!#5&3Iy!#5&'3G!#5&A!y+&!sS+!#5&\!|b8!%4C4F!%4CE`f0!|;3!'73%IzO2SI{!%V'0!0ZY,!%V1'p!0oT,!22B$fk!%V7H!22a%p+03ep+03ap!6-q$!|x%O!yN'5J!%X?8NO!,\f$1`Q!7vQ$T!uA$KQI{!7vQ2F\O2SI|Q!7vL,!7vA'I{O2SI!ui$~Q!7un,F[Q=`g05n4QI|Q3{QF!$#v0C!#l$$J0eSJ1QJ0Q!#gF$!#fR$!#f?$!#f+$!#eq`I_Q!#eBPIbQ!#du1IeQ!#d4=IgQIh!7_,S!0T$$!#co2!$K>%!#ct'!6XP]!7vG7!7v/&!7ut5J2O2SJ!6fM'J4!t4AJ3!7utS!t0%5Q1NQJ2!7ut1pB!0VsVSJ!>P3$!#de3!0Vj&pB!,4l~!,4lY!v'$F[O2Q1NQF[!7^@&J7!7vL'!|W$!%?A&!7vL=7!'>4%J8!#9],!7vL&IzQ=iQ!|i~!|i~!|i1!#mKE=jQ!7rp-7g!7d[$7h!$Gt'Ip+0:Q!7n'5!#{b~!#{b~!#{b2I}Q3{QIzQ!#6L~!#6L~!#6Lc!7sx47jp+0:;p+0:Dp+0:Lp+0:T!xs/!0cpfp!#3x~!#3xkIz!#3x$Iz!7tP8!yM~!yM~!yMf=oQ!7pm+:P!y9%!$D_,!y9~!y9~!y9N!7q2=+05O!#DI$!#HF$CO1QI{!%Sk-Q1!0Ak<IOO!07~;!st$!$#h+SJ9O3SJ:Q!06P;ICO3SJ;Q!01xG5JO2SJ<O3SJ=Q33QI!/e40J!&y$%SJ>O2SJ?O2SJ@O2SJAO2f8!7sW%JAp+02KQ:PQJ:QJ@p+02G!s4$;QJ?p+02C!s4$=QJ>p!,p7&>!$gU&O!7sW&F^O2Q!7sRHXf!7sR0+05Nf!7sRRIzQ=s!#>6~!#>6~!#>6SwQ!7kCM7g!#8g&8?!#>W1!7kC7!#>_~!#>_~!#>_:p+07A!7ks'IzQ!7kR$Iz!$ti0QJ8!$tg-!s5$!$te&!s3,!$t`,!s;'!7kR77!3^$$SJ!9M]$SJC!#9~$JC!$H8/Q=}Q!sI&Q!7kB67!'V7%J!9M%%J!$=0%JE!7gH2Q!sI&!7k=47!'QA%J!?Au&!7gQ-Q!s<'!7k8-Iw!s:%Iw!ue,[!s<+1!7k8+7!'Jl%JG!sA+!$xe$J!vz1p+07K!$xe2K!v~,!s5/!$xb1K!w&7p+07!9>U$SJH!vw&H!vw3!sK,!7k847!0tR$SJI!vn&I!7k85!sK&!7k817N!ve6!s>-!7k807!7jP$!s0$!vk-!s@,!sP,P!s6+>9Q>:Q>;Q!7j907S!#V;%JeQJJQ>EQ!7^R,7U!7^R/9k!7^R6!|-$!/e$$h!s+$i!s+$j!s+$!0d,:!~\$!7^%CJK!|y,p+03SQ>I!#Yu8g05oSSJLO3Q>J!sI9QFc!7^8,I!=z@$!&Rd%p!3=J$!7^8-`Q1d!#`T-KO2!-&s-Q!7^&;!'ez%Iz!so:JO2SJM!sr/SJN!sP'zQIzO2SJO!s7'Q!#3Z'1pO2SJP!|`-z!yK,SJQO2SJRO2SJSO2fOQ:PQJNQJS!%jv2UQJMp+05:O6!sJ$OQJR!#;&~!#;&~!#;&R>SQ!7[|%7g!7[|,:8!/YXlp!#:J~!#:JV:PQJPQJQ!xR~!xR~!xRVWQ!7Z5+7gp+0:A!$i'~!$i'~!$i'EJK!#GK'!#?|+3!#mv+J!#K:$I{!#3r$!7Ze'!#5V%!7Ze-!#5;$!#^:1>Y!sN%QJ8!/;5'1!yb~!yb~!ybV[Q!7Y<+7g!7Y<8!yf~!yf~!yf;!x{-JO2g0612!s7%!7aI%!yg$56O4O6!#G,0=8Q31!s+$!90X+f0O!90N,!yR$V!yR&;LQ>`Q>bQ>c!y^~!y^~!y^O1r!s%3!7Y74!%;4/2!%=M6!sB&6!76b$!7YN:JT!%<k,!7Y[=:uO4SJUf!7YLv2Q:!2Dn$JV!%7ng!%;O&JVO!74C9!7Vee!7Tl47gQ4!7Tl+FfL!#iy2!t9%!~e~!~e~!~e:!%kV'J<p+05B!#RB'!7UN,!$%7,!#9#-!#8c~!#8c~!#8cP!9xgNqQ>p!$su3SJW!~Z8!1B^,!s7&u!7B-,!7UL0<!7A~2?0f!9y+:JXO!7UO~!7UO:!%Dz+<6O7Q<=!~cctQ1rQH{Q>t!%aM1!#3be>vQ!%G{&!7U\~!7U\36i!u3`!7U\$!%F_4!7U/0!1>nmB!9tBB1MQ1MQ?5f7!9s~,df5Q3U!%E&$SJY!#R6%3nf8!9t:%!7BR$<AQ1`f9f:!s]%3U!7B<M!$@J%!%DdL!7UF;Q=N!7UI07g!#5G-nO2f!?7k'!#uk$!#d&/!7UZ$!#87$!#DN~!#DN~!#DN>6pp!%53%!#CN'!#WM%S!7V2$JZ!7V2-IS!$kq,J[!7V2EJZQJ[!/aCbIS!s%$W!7V2-!7U7,>~O<!#:G~!#:G~!#:GN!}Z:rQ!#9y9!#DR08!#9~+!%Zy0!:}Z88Q:w!%ZW7!s6%Hy!sl1O!7i<4!%\r$!tB%z!tB2!s}6!#F5r;@O2SJ\!#8MJ!1U@9=!#9fF<OQJ\O!7V%,>fO2SJ]!$7j+!#:r_!;>3,?1Q?2!%YEK!7W$f!#:ra!u,+J]!#Ic:!7V50!#:}j4>!#;'%!|F>1`!;Ms%Q1Mf!0A@$QQ44!%YS'2Q1`f2Q?!7V-$f6Q;hO2Q!:w>';!#5n&f:f;!7i{-f7!#5}+f8!#;<|4>!#;B$!7V^@Q4F!#;C,=0Q!9]g2!#;O%O2O1f@fMfQ!#;M5lv!#;M~!#;M~!#;M?!7WT'=!7WT~!7WTQ!$Lf1!4<k'J^!$Ux_Wp!3h=$!$Ux?K!#LB$_!$U{KM!$PK,L!$U{<SJ`!$U~~!$U~/P!$U~TSJa!$V%;J^!$V%,\!7ZP+J!2ON&!$V+?QO2O3SJc!#sC+!#EU,Q!$V/-SJd!sk&!$V23!sk&!55I&!$V53!sF&!@_<$!$V8;QO2SJg!$V80SJh!$V;3Jg!$V;+J!$V;B!yG&i!sV,!$dB]!&g_$3!|r~!|r4JGO2SJj!|h`Up+01Z!|hBI!$_b@!v`Ap!$_P~!$_P4N!xC%k!$_SQ5!7`Q9Jj!|P-Z!7`Q;!|M7O!$_S;O!$_SFO!$_S>O!$_SDOO2SJl!$_SAJl!|>,H!xG24!|>3I!#6-,H!|;K!$_+6HO2f4f3Q2<f2O6!7abzF\Q!#9mpJ_QJ`QJaf7!7a^%!#6E,!7a^%!#6'$!#5d$!#5J$!#50$!#4YQ6Q!#4DN!vS/!7alL!7a,8!#=W1!4MM'Jm!vh`Xp+01]!#3mAL!$lQON!zL-M!#4#~!#4#IQ!$lQU8!7cx9Jm!#3|,]!7cxA?!&s//R!#3|;R!#3|&!7d$0?>!#3|-R!#3|0??!#3|-R!#3|,?AQ36QGz!#3e?GyQ?@!#<\+!x?07!x?3L!x?-K!{\C!#3]6LO2f8f7Q2<f6O6f!7cRV!7bk8!{{2!4OB'Jn!{{`!84c$!#3e+k!{bLP!#;'$o!s5&O!{e~!{eKS!{eV:!7eH9Jn!{e-_!7eHA?D!{e/U!{e<U!{e+!7eP/?F!{e/U!{e2G!{e/U!{e/IQ36QI:!$ty@9Q?H!#4]+!xB0:!xB3O!{e-N!{eD!uu,J!uu/V!uu<V!uu+!7en/?L!uu/V!uu2M!uu/V!uu/O!uu$H!uuAGQ?N!uT,!uu0;Q!z|A!uc,!~H7PO2f<f;Q2<f:!~H%!v&%P!v&/X!v&<Y!v&+!7e6/?R!v&/Y!v&2S!v&/Y!v&/UQ36QHa!v&@H`Q?!$Y#&R!v&2>!xy3S!xy-R!v<B!uV7Z!uV+!7eT/?W!uV/Z!uV2X!uV/Z!uV/Z!#E67ZO2SJp!#E6BpQ?Y!uL,!um0?!um3T!um-S!um?!y%7TO2f@f?Q2<f>!y%%!v43\!v4+!7eE/?\!v4/]!v42]!v4/]!v4/_!v48]O2SJq!v4CqQ?^!u_&V!v42B!v43W!v4-V!v4@!uI,`!uI/^!uI2a!uI/^!uI/c!uI8^O2SJr!uICrQ?b!u$,!uI0C!uI3X!uI-W!uI=!xU7XO2fDfCQ2<fB!~X'1rQ?!$K_/`!uh2e!uh/a!uh-<}!uh8aO2SJs!uhCsQ<|!u;&Z!uh2F!uh3[!uh-Z!uh>!u&,f!u&/b!wl/h!u&8bO2SJt!u&CtQ?g!ta,!u&0G!u&3\!u&-[!u&;!wj7\O2fHfGQ2<fF!wj'<aQ?i!uI/d!uI/k!uI8eO2SJu!uICuQ?!u$'^!uI2J!uI3_!uI-^!uI<!tc&m!tc8fO2SJv!tcCvQ?l!tB,!tc0K!tc3`!tc-_!tc9!w+7`O2fLfKQ2<fJ!w+$33Q?n!u&8!'JD$!u#?!sS-iO2Q?!#=2&b!u32N!u33c!u3-b!u3:!7fsT!7f48!#HU1!7=Q'Jw!#HU^60p!7Tp/!#F]8d!#QROf!v4-e!#Hk~!#HkIi!#HkU!7i#:Jw!#Hk+!7Wg$!7i#^!7h@8!xX2!7;''J!%DW_61p!7W?/!vJ9e!xXPg!xX-f!xX~!xXKjO1O3SJy!x[R!7k6:J!7eW-6!7k6-J!AI0$!7k6$!7jq;JzQ!7jT,!#4t5eO2fQfPQ2<fO!#8z$!yI%!yF<w!yFF!78C'J{!yF`3p!7X~/!w89g!yFPi!yF-h!yF~!yFKl!~xV!7kt:J!7hD-8!7kt-!7kWC!7jp8!xE2!75s'J|!xE`4p!<BR'!xE=h!xEPj!xE-i!xE~!xEKm!~e%}!xHR!7mf:J|!xH-9!7mf-?|!~47iO2fUfTQ2<fS!~4%!xg<}!xgF!72e'J~!xg`6p+02;!#_W+y!xNLl!xN-k!xN~!xNKo!}mV!7nP:J!7nP-;!7nPG!7mi8!w|2!70,'K0!w|`7p+02<!}eBk!}ePm!x=-l!x=~!x=J40!x=V!7p\:K0!x=-<!7p\+@!#Nj7mO2fYfXQ2<fWO6!$70$!7oS;!7nl8!xe2!7,-&!xb`9p!4%%$!}`'}!xILo!xI-n!xI~!xIK2!xIV!7qFE7!+;-&!x[-?!7qF+!7pz~!7pz|!y`18!5wR'K1!+97,!7er@!%]yE6f!5[V,6QF\O1SK2!5$N}!7pq;!zy14!&7Q,4!&7Q7Q!v#$!4M|;+06N!7q2$Sf0QK1!4FU1!z^9BO1O3p!7MY=!7q1$!7p|-!&6T-!&s{&!&6T+K!vV$!&6T-ImQ!7ph-SK4!|CCC!|C=!s82!5rMS!s-&!}5'!7V[]!s-$!7p|+!#6[441O2f]f\Q2<f[O6!7p8~!7p8v!}D2!8@s'K5!}D{!}<~!7p4=!}<2E!}<-D!}<95!}<BP!7pM$Uf0QK5!}<2Ivp!7N_=@?!|{9!|c%K4Q!&5b8!{{~!{{ZQ!{N~!{Nj!-cC88!5|3'K6!{N-B!{N~!{Nr!7p\:!{N2F!{N-E!{N96!{NBQ!7pu$Vf0QK!5a02Isp!7OQ=@A!{NB!#8oAF!#8o~!#8op!#8g65O2faf`Q2<f_!#R~$!|6~!|6cP!|69!8IN'K!8|?,!7phA!|6~!|6U!7pd:!|62!%~a,4!%~a7Q!uw$!|6?S!7p}$Xf0QK7!#BtGG!#Bt&!7P<:@C!|Oa!uL$SK8!|R~!|Rh!{}~!{}b!-fF88!6$W'K!5m?-!7qx@!{}~!{}U!7qt:!{}2!$O3,4!$O37QK9!{}BT!7r5$Yf0QK!5mH2K8p!7QU=@E!{daI!#95~!#95h!#9,69O2fefdQ2<fc!#9,~!#9,>!{}CS!{}9!8S9'K:!{}-!7r$@!{}~!{}U!7q|:!{}2K!{}-!$T%7Q!uw$!{}?V!7r=$[f0QK:!#8|GJ!#8|&!7R':@G!|>a!$cp$K;!|A~!|A`!{l~!{lY!-iI88!$o6'K!5w|-!7s8@!{l~!{lU!7s4:!{l2!$T9,4!$T97QK<!{lBW!7sM$\f0QK!5x,2K;p!7S/=@I!{SaL!#8k~!#8k`!#8c6=O2fifhQ2<fg!#8c~!#8c5!{lCV!{l9!8\~&SK=!{l-!7s@@!{l~!{lU!7s<:!{l2!$b@,4!$b@7Q!uw$!{l?Y!7sU$^f0QK=!#8ZGM!#8Z&!7SZ:@K!|,a!$p/$K>!|0~!|0X!{[~!{[P!-lL88!$a''K?!{[-!7tP@!{[~!{[U!7tL:!{[2!$\u,4!$\u7Q!uw$!{[?Z!7te$_f0QK!6'j2K>p!7TR=!7tP$@N!{B[O!#8I~!#8IX!#8A6AO2fmflQ2<fk!#8A~!#8A+!{[CY!{[9!>$B&SK!8V\-!7tC@!{[~!{[U!7t?:!{[2Q!{[-P!{[9@!{[B\!7tX$af0QK@!#88GP!#88&!7Tt:!7t\$@Q!{t[!uL$SKA!{w~!{wP!{J~!{JG!-oO88!65k'K!65k-!7u>@!{J~!{JU!7u::!{J2R!{J-Q!{J9B!{JB]!7uS$bf0QK!65t2KAp!7Ul=!7u>$@T!{1[R!#8#~!#8#P!#7w6EO2fqfpQ2<fo!#7w~!{JD\!{J9!1R,&SK!9^=,!7u1A!{J~!{JU!7u,=!{M2!$m[,4!$m[7Q!uz$!{M?_!7uF$df0QKC!#7qGS!#7q&!7V6:!7uG$@W!{f[!uL$SKD!{i~!{iH!{<~!{<>!-rU88!6::'KE!{<-!7v%@!{<~!{<U!7u}@!{?2U!{?-T!{?9E!{?B`p!7v>&ef0QK!6A22KDp!7W4=!7u~$@Z!{%[U!#7i~!#7iH!#7a6IO2fuftQ2<fs!#7av!{BC_!{B9!4r~'K!8^8-!7uq@!{B~!{BU!7um@!{B2!${&,4!${&7QKF!{BBbp!7v-&gf0QKF!#7^GV!#7^&!7WY:!7v/$@]!{[[!uO$SKG!{^~!{^@!{1~!{15!-uj88!6>m'K!6Ja-!7vi@!{1~!{1U!7ve@!{12!%$j,4!%$j7QKH!{1B!t:%p!7XW%K!6Js2KGp!7XW=!7vf$@`!zp[X!#7M~!#7M@!#7E6MO2fyfxQ2<fw!#7Em!{1Cb!{19!4tc'KI!{1-!7vY@!{1~!{1Tp!7vUC!{42Z!{4-Y!{49I!{4Bep!7vn&jf0QKI!#7?GY!#7?&!7Xy:!7vo$@c!{M[!uO$SKJ!{P~!{P8!z{~!z{+!-y&88!4ym'KK!z{-!7wQ@!z{~!z{X!7wM@!z{2!%63,4!%637Q!v$$!z{?fp!7wf&kf0QK!6Ub2KJp!7Yz=!7wN$@f!zb[[!#71~!#718!#7%6QO2f}f|Q2<f{!#7%d!z{Ce!z{9!6Gm'K!8f_-!7w>@!z{~!z{X!7w:@!z{2]!z{-\!z{9L!z{Bhp!7wS&mf0QKL!#6xG\!#6x&!7ZD:!7wT$@i!{<[!uO$SKM!{?~!{?0!zj~!-|E88!5&t'K!6^^-!7x6@!zj~!zjX!7x2@!zj2^!zj-]!zj9N!zjBip!7xK&nf0QK!6^s2KMp!7[E=!7x3$@l!zQ[^!#6g~!#6g0!#6_6U!'La$Bp!4&|$<p+01@!#6h[!zsCh!zs9!5/Z&SK!8mV-!7w~@!zs~!zsX!7wz@!zs2!%G],4!%G]7QKO!zsBkp!54]%30f0QKO!#6_G_!#6_%!7[p;!7x<$@o!{4[!uO$SKP!{7~!{7$!zYu!/#i88!51[&SK!6hx-!7xv@!zY~!zYX!7xr@!zY2a!zY-`!zY9Q!zYBlp!'Zt%31f0QK!6i52KPp!7\q=!7xs$@r!z@[a!#6N~!#6N$!#6F6Y!#6F$Fp+01!CxR&D!#6FR!zbCk!zb9!6Qz'K!8uD-!7xf@!zb~!zbX!7xb@!zb2!%Tg,4!%Tg7QKR!zbBnp!5;6%33f0QKR!#6=Gb!#6=&!7]D:!7x|$@u!z{[!uO$SKS!z~{!zHl!/'588c!zH+!6ow-!7y^@!zH~!zHX!7yZ@!zH2d!zH-c!zH9T!zHBop!5KC%34f0QKT!#6+2Sp!7^E=!7y[$@x!z/[d!#6+|!#5|6]!#5|$J!~P$!#5|%H!#5|I!zQCn!zQ9!%Yv'K!8{`-!7yN@!zQ~!zQX!7yJ@!zQ2!%`N,4!%`N7QK!8{{?+071p!7yc&6f0QKU!#5sGe!#5s&!7^p:!7yd$@{!zj[!uO$SKV!zms!z7c!/-Y88!-`-&SKW!z7-!7zF@!z7F7!z7~!z74!7zB@!z72!%b,,4!%b,7Q!v$$!z7?!-NP$p!7_q%KW!#5b2Vp!7_q=!7zC$@~!yv[g!#5bt!#5Z6a!#5Z$N!v~$!#5Z%L!#5Z@!z@Cq!z@9!%\b'K!9&m-!7z6@!z@F9!z@~!z@4!7z2@!z@2!%c#,4!%c#7QKX!z@B!'Is%!7`'%KX!#5QGh!#5Q&!7`D:!7zL$A2!zY[!uO$SKY!z\k!y~Z!/1z88i!y~+Z!y~-!7{-@!y~F!7{&-!y~~!y~%!7{&@!y~2!%d`,4!%d`7Q!v$$!y~?5p!7{C&:f0QKZ!#5@2Yp!7aE=!7{'$A5!ye[j!#5@l!#586eO!#7n'1Q!#58%P!#587!z/Ct!z/9!%`++!90J-!7zv@!z/F!7zr-!z/~!z/%!7zr@!z/2!%fA,4!%fA7QK[!z/B7p!7{3&<f0QK[!#5/Gk!#5/&<!zH;!si$A8!zH[!uO$SK\!zKc!ymQu!ym9!;7N'K]!ym-!7{n@!ymF!7{j-!ym~!ym%!7{j@!ym2!%gq,4!%gq7Q!v$$!ym?8p!7|'&=f0QK]!#4v2\p!7bq=!7{k$A;!yT[m!#4vd!#4n6i!#4n$Vp+01U!#4n%T!#4n-!yvCw!yv9!9fg'K!96v-!7{^@!yvF!7{Z-!yv~!yv%!7{Z@!yv2!%iF,4!%iF7QK^!yvB:p!7{s&?f0QK^!#4eGn!#4e&!7cD:!7{t$A>!z7[!uO$SK_!z:[!y\Hx!y\9o!y\+`!y\-!7|V@!y\F!7|R-!y\~!y\%!7|R@!y\150!y\-o!y\9`!y\B;p!7|k&@f0QK`!#4T2_p!7dE=!7|S$AA!yCZ50!#4T\!#4L6m!#4L$Z!#7x$!#4L$X!#4L$!ye@z!ye89!9cq'Ka!ye-!7|F@!yeF!7|B-!ye~!ye%!7|B@!ye22!ye,51!ye9a!yeB=p!7|[&Bf0QKa!#4CF51!#4C&!7dm:!7|\$AD!y~[!uO$SKb!z%S!yK?{!yK9!//B&SKc!yK-!7}>@!yKF!7}:-!yK~!yK%!7}:@!yK23!yK-2!yK9c!yKB>p!7}S&Cf0QKc!#422!/=Z%!y2:F!s+$G!y2[3!#42T!#4&55!+X/%^!{f$!#4&%\!#4&$!yT7}!yT9!9`u'K!9An-!7}-@!yTF!7}&-!yT~!yT%!7}&@!yT25!yT-4!yT9d!yTB@p!7}C&Ef0QKd!#3yG4!#3y&E!ym;I!s+$J!ym[!uO$SKe!ypK!y:6~!y:9!/8'&SKf!y:-!7}~@!y:F!7}z-K2!7}z~!7}zC!y:26!y:-5!y:9f!y:B!z;%p+03Ff0QK!7V`2Ke!sA&!xy9L!s+$M!xy[6!#3hL!#3`65!#3`$b!|N%!#3`$`O6f!7}n;!yF2!/;4'Kg!yF-!7}n@!yFF!7}j-K2f!7}j~!7}jB!yF28!yF-7!yF9g!yFBCp!7~'&Hf0QKg!#3ZG7!#3Z&H!y_;O!s+$P!y_[!uO$SKh!ybC!y+0!2H289!/@='Ki!y+-!7~f@!y+F!7~b-K2!7~b~!7~bC!y+29!y+-8!y+9i!y+BDp!7~{&If1QKi!#3L2h!sA&!xk9R!s+$S!xk3!&>pI!u6%!xhA!#3D69!#3D$f!v2%!#3D$d!#?~$E!7~V1!y82!/ED&!y5-!7~V@!y5F!7~R-K2f!7~RA!t_2!/%n&SK!9M?-!7~R@!tbF!7~N-K2!7~N4KkQ!7~NC9!9Uw'Kl!&BY+3M!7~N+!7~'~!7~'2!{`2!,0p,5!,0p7!u@0>!u@+m!{uBJp!7~D&Of7QKm!#5{G>!#4r$n!s]&!|99Y!s+$!%,j3!&?B$!7~;/6[!/k3%!&??0!7}|/!|gB?!|gCSKo!|j9?!|j%l!w<%!|j%jO6SKp!&MH$i4?3HC4pB114?pB113qi4@3ms4pB014@!7}T6K!'J8,3LQ=6QKkO!7}TKF\QK!6jW,!7}TA!|'F!7}P-K2!7}P~!7}PJ!{C2>!{C-=!{CD!9Yb'Kq!{CBIp!7}i&Nf6QKq!{CH=!#>@&N!7~&9!7}j$A`!{@97!{@Ga!{@7Kn!#8hA!#4&+KoQKpf!7}Q~!7}Q-!wt2!,P],5A!wtD!@sb&SKr!wtBMp!7}j&Rf:QKr!wtHA!wt'R!7~'9!7}k$!7}^-!wt/;!wtGe!#46L!v:$SKs!x8?!wue!7}n@!wu2!&Q1,5B!wuD!&TG+t!wuBNp!7~/&Sf;QKt!#B#2s!sA&!w\9g!s+$h!w\9<!w\Gi!w\M!&Q&A!#8e6!/B'$!7#u$o!#8e%nO6!7}'~21!x%3!&Kv,5D!x%D!@t4,!w~?Qp!7}D&V!7}D09!&GE&!}/HE!}/'V!7}]9!7}E$!7}8-!xQ/?!xQGl!xQMF!}/%u!xT>!v%5Rp!7}H&W!7}H09F!v%9Ku!sS&!uh9m!s+$n!uh9@!uhGo!uhMG!{;?!{97G!{9%4p+023!D;?%2O6!7|D1+07T!sM'3Y!7|D09H!y8OI!y8'Z!7|]9!7|E$!7|8-!vN/C!vNGr!vNMJ!y8%v!vQ<!xT,vp+03[!7|H9!7|0$!7{{-!u+/D!u+Gu!u+MK!xT=!xR7K!xR%8p+027!xR&!'X?$!wp?L!wp']!7{]9!7{E$!7{5-!uj/G!ujGx!ujMN!uj?!tj5y!s+$z!tj9H!tjG{!tjM!%t5;!wT7O!wT%!wL$;!wT&:!}$%!u4+|!s+$}!u49J!u4G~!u4M!'bg5Q1MQ!7yV$!7y6$!7x{'Io!7x{>!t[:!7xdL6[O!5jo%!7xQ,!u+9!%gH3!w27!DIX%@p!7|/$!w2$!'OT$!7w\3!7wOA!'@~'7]O2QB!,eB%5V!&tMA5!%RH,5!'NL9!#>{`!7x7>!tZ2!%Kq,5W!#>xCW!#>x8Q!7x0$!7wu96[O2SKw!7wu>!y;;!7w^K!y;-<!y;B!%LK1SKx!y>9YO2SKyf3p+02!DOe&D!&{e&i4A5Henv!#UE$Ai4B3LK2!s3$Bi4C4routpB014C!yM?\O2QB>!tf&UO!wc'!-'Q-4!v:%!sI+!7w/~!7w/&!t@-V!y5$!xq/V!xq;?!s+$@!xq46!we'!7v[=!xn;!7vD=Kw!x^&B!x^BW!~s4!zo%Kx!xd'Ky!xg+f8!~|%!x_-f0Q!7u1$!7tv9!uR6T!sF2!uR8!7t_K!|N%z!ue&G!ueB!%D_1!u/$!7tR&Kz!7tR>!tw;!7t;K!};-J!ttB\!tt/!}47]O2!w[,!@'-%!$oP%2!$oP$!7sB9!wU6X!sF2!u\8!7s'K!wU%{!u_&N!u_B_!u_0!wM&{!7s1>!to;O!toG@!wM1P!tlB`!tl,!wK7a!wK/!@Z@$2!$eA%2!$eA%!7r42!wE6!7r4/!uT;!7quK!uT-R!uTBc!uT-!t\+]!ss2!t\8!7qdK!t\-T!t\B!$xq'!w07e!w0/!4V{$2!$[9%2!$[9$!u4%!7p~/!u4;!7pgK!u4-V!u4B!$lC'!t?7!7pVK!t?-X!t?Bh!t?%!vK7i!vK/H!vK%!$Pn%2!$Pn$!to3!7oY:ImQ!7oBJ!u1-[!u1Bl!u1=m!u1/L!u1%!$ES%2X!'<&,!tm,!7nE/B]Q6[O3Q!7mwB!t{-_!t{A60!t{<61!t{/P!t{%!$:L%2\!t{-!tj&`!tj&!7lkA!tj-b!tjB!$<\%Q6OQ1:Q!7l^M!#yB0:!$5[+!'O[,p!7l^^!#p[Dp!7cB4K2!7lZ[:!:oM'K}O2SK~!#s<&4G!7O1+F\QK}!uW14p!7lZY!uWI!7cY4K2!7lV8!yu67!yu/V!v$%c!yu&bO6SL!-&_$q!#vP$i4D!4eP%4D!xs/[!xsK4!$$p3p!7kj_!v@I!7kf1K2!7kfPK!'S;,4F!xY1!{2CQ!7kSJ!{3l!7kO?!z\GQ!7k<J!z]pSL1!$3q$!7a7$L1O!7^r&L1!wC$QK~O4O2QL0!7k8;!z'28!z'8!7k84!7j}J!ufI!7jy4K2!7jyJ!u72!:lo'L!u:2!4MC,!u:'!7jfI!u:I!7jb4K2!7jb6L3!wl,!6Q3$!|A&L2!7jb;!uZ2!0S$'L4!uZ1!7jb4!7jOJ!uZI!7jK7K2!7jK6L5!u],5!u]04O2O4!#6V6;!#6V-Z!#3e$g!#6V%fO6!7i_4!v52<!zz8!7i_4!7iLJ!v2I!#6V$p!7iH0K2!7iHG!u72!$'~'L6!u:1!7iH4!7i5J!u:I!#6P$p!7i10K2!7i1AL6!7i1>:!2WD%L7O2SL8O!7i16!uv2?!x/8!7i14!7hvJ!usIQp!7hr3L9p+01AQK2!7hrGL7!z=$!7hr4F\QL8!uD1<p!7hr2!7h_J!uDI!7h[:K2!7h[;L7!7h['K2!#F%1g!#@4J@!x&8!7h[4!7hHJ!udI!7hDUpB!7h?%F\QB!-5[2:!/e-%L:eSL;QL:!-uu%B~!+,268!<l[$L<!+,5+SL=O2Q1`QC0Q1QQ45QL<O1SL>!,%w,L?O2SL@!-v\8!7hZ$C2QL=QL?!-x>JL<QL!5wr&L>!+-n+!7hW/!-xH$OO4SLAQL@!-{F98!/e6$LBQ!-{CB6!/F=0LCO2SLDO!-{C&LBO1SLE!-{C+LCO1SLFO2SLGO2SL!0BL9LBQL!/7G&LEO2QLDQL!0BTTLCQL!0BT&L!0BT+5<O4SLIQLH!uv;!/FP$LJ!/9P-LJO1SLK!-{_$LL!u/:JQL!5<y&LKO!/9P181O4SLMQLL!-{g1:GO4SLN!-{g4:WO4SLO!-{g4;;O4SLP!-{gq8!6[A$LQO1SL!-vb$O!ur$!s7$SO2SLT!s^736!s^%UO1SLV!s^-!83V$LW!,/nBQ!5Dw$VO2SLXO1SLY!sk-!8-q$LZ!,0>1!-|o,69O2SL[O1SL\!s_-!8$P$L]!-|oL6Y!{61^O1SL!-~h,L!-~h$L`!-|o@:!/GM$!s^%!s6$!/:s3:`!,mh/!s+%Q!-<'Bi4E!6<e$4pB214E!s+$5p!,8j~!,8jS!s2%2UQJ7eQ!#6@$!#3s$!}%%!{f%!{S%!{@%!{,aLRQLTQLVQ!y|CLYQ!yZ4L\Q!y52L_QL`Q57QJ2!/>'$J5!7lB/!s=&SLaO2SLb!x+0!y&A_!y&2_!y&5a!y&7!/oU5Y!tl+!7l+'J2Q!7l+-!tu+cO2QLaO!,yQ02Q1YQ!7k}&LbQ1NQLa!7k}0!sg+deQLd!/pp::!5~a%!,w1,:j!,w11:!6a|&!u[&!6J$%LeO!,w41!s@$!/pp1LeO2SLf!tp$e!sn'!/ps&:!5s+$SLgeQLg!/ps$COQ:kQ!7kh,CQQ:nQ!7kP,CSQCTQ!7k+@!7j83!7ia3JX!=iSACXO!7i:~!7i:I!8y~%!7i2P!7hA[!7gSJJ3!7gS<!+Pn$!7gIfJ4!s_+!7fP/!7dm~!7dm1C^QC_Q!7d:'J2Q!7d%,J5Q!7cu'!7cNoLb!}0%;!@7@%Lc!}1%!s6'!,]o+;6QLa!7cN,=Lp+0=Tp+0=Xp+0=`!7cNgLa!7cN~!7cN<!#;f~!#;fe!v;%1sQF[!7clT!#QV&F\!7clD!-Vv$!+`^18H!0:N%!7ci7:;!7ci'!sY-GO2!7cu$CeO2Q!6f8&4Rfz!#Oi%!2wV%Lh!6f5$3RQ1!/#Z'!sG$!BK0%LiQ!6f'0Li!6\6$LjO2!u6$;!%KL&8Op!5/i%4Tf|!#Q#/!-`e%LkO2SLlQ7gf1fj!,c+%LkQ!6eS0:!-]s%LmeSLnQLm!#Is92k!#FJ$o!#OU7K!sC%p!#OU-q!#JB+oO1SLr!#O]&pO1SLs!#O]-tO2SL!6ej9LoQL!1-E&LrO2QLqQL!6erKLpQL!5+u&Ls!#Oe?SO4SLvQL!6f#:!3[h$SL!5|kD6!0Po0LxO2SLy!v,,wO1SLz!#Oe,xO1SL{O2SL|O2SL}!v$:wQLz!uB'zO2SL~QLyQL|!#OhTxQL{!sp'{!#Oh+@O4SM0QL}!uy;!0Pr$M1!#Oh-M1O1SM2!#Oh$M!F\|9M1QM!/pQ&M!sj$4!#Ok15O4SM5QM3!#Ok2KO4SM6!#Ok5[O4SM7!#Ok5?O4SM8!#Okr!5iF$M9O1SM!8=W,M!8=W$M;!#Oh7:!s[%<O1SM!8=9,M!0-#$M>!#OhIZO2SM?O1SM@!sk-!9#i$MA!#Oh==O2SMBO1SMC!s_-B!s_%D!#OhM]!{90MEO1SMF!sy-E!sy%GQE9Q!6ilB:!08\%M!FWW%!s9$!#Im4e!#Im5SMI!,yHGE>Q!6g40YO2SM!A7y$Q!#GJ$3}O2!6g1&MJ!s:$fX!6g1nF!#QJ$!#<V$Fp!#<h~!#<hi!#i3$lO2p+0:A!6gC%pB0146!s+$7Q!6g1-Li!0}~+!#:?%B0!6g1$4Rfz!6g-,fzQLh!1le$Gdp+06B!1DK&!-T0%C~!$+^9B!$+^%EC!sG:CO!$V~$!#;L$!1\YK6!3'1rSMK!1G+%ff0Q!#<8$!#9D$!#6O$!#51$!#4v$!#4c$!#4P`M:QM;QM=Q!#3JBM@Q!#3$3MCQ!~[2MFQMG!}lB!1<k%ML!}l,b!}l5d!}l8MQ!6geG!|-~!|-f!6gw$EFQEG!xP&;LQEJQEKQEN!x\~!x\~!x\7MLQMMQ!6^#G!wv~!wv_!-'''!6^-%MKO1Q!6^%A!~x|!-Mq$L!6,o&!#4U$MK!6CU$!#5'8D!#5'&Uf}!6^D-fgf!B-O/:!0p#%MNeSMOQM!6#x&!7~|$Lw!#H],MP!#C7'CkO1SMQQ1QQLz!#HU,MRO2SMS!#CG8CkQMQ!#CG&QO2QMPQMR!#HUKwQLzQL~!#HM=TO4SMTQM!FJS$3QM1!#H6DF!#?{0UO2SMV!u^%M2!#H-+MUO1SMWO2SMXO2SMY!#Ez>M4QMVQMX!#G{SMUQM!6lO&MW!#G{+AO4SMZQMY!#G{:N!#DR$[!#G{/[O1SM\!#G{%]!u#:[QM\!t@'\O2SM^!#G{16O4SM_QM]!#G{2LO4SM`!#G{5\O4SMa!#G{5@O4SMb!#G{rZ!ur%cO1SMd!#D},!GSw$Me!#G{7!/#l$MfO1SMg!s[-!>mx$Mh!#G{I[O2SMiO1SMj!sk-!24m$Mk!#G{=>O2SMlO1SMm!s_-l!s_%n!#G{M^!z~1oO1SMp!sy-o!sy%q!#7Q<HQMIQ!6dzG!#<I~!#<Ik!6SR$QEXQ!#4}$;LQE]QEaQEbQ!~{%!|X%!{:%!{#%!zl%!zYaMdQMeQMgQ!ySCMjQ!y14MmQ!xd2MpQMqQEcQ!6_}H!#LX%!#B5+e!#B54g!#oj6!6YKB!w/$8!s+$!6Y=$!#=F~!#=FgkeQElQ!6XU&I!#;{'}!6XR-!#;{8!%,+&4Vf~!6Xh-fhf!0lP/:E!#;{%reSMsQMr!#;{&mQ36QM1!#;{-t!#;{+mO1SMuQ1QQM2!#;{-vO2SMw!#;{9mQMu!#7G&uO2QMtQMv!#9PJ!#:-'!#;{<UO4SMxQMw!#;{&[!#;{D!7r-,SMyO2SMzO2SM{!#;~%\!#;~,zO1SM|O2SM}O2SM~!#9}>M^QM{QM}!#;~TzQM|!vC'|!#;~+BO4SN0QM~!#;~:OO2O2SN!#\{/N1O1SN!#\{%N!#\{9N1QN!#\{&N!sj$!#\{27O4SN5QN!#\{3MO4SN!#\{6]O4SN!#\{6AO4SN!#\{s[!ur%9O1SN!#\{,N!#\{$N;Q4gQCvO1SN<!sD,Cv!sD%=!#;gI\O2SN>O1SN?!t1->!sk%@!#;g=?O2SNAO1SNB!s_-!G:T$NC!#;gM_!#;g/NDO1SNE!sy-!9Wj$NF!#6^A!0mL%NG!#6a+d!#6a4f!#Qp6NHQ!6Z-G!#<M~!#<Md!#5>$;LQF9QF:QF;Q!#3<$!|n%!{P%!{=%!{&%!zoaN:QN;QN<Q!z$CN?Q!y^4NBQ!y92NEQ!xP>NGQNHQ!6W:G!#;D~!#;DfF>eQ!6W-%8!#;@'~!1B7'F@p!@I}&@!#;J9F!#;J%38fiQ2!7uh+3yO3!#_a%Hf1QFA!1'-$O3i4G3H!G\1$4GpB0122!6Wl'@O1g062N!t::GO1O3SNIp!@Kg%1A!#SK,!9_K$p+05jfj!7yB&!8-:6!sP$!$g5'!sa,O2O4SNJQNJ!#a['NJg063lSNKQ2n!st$n!1_$+2sQ1QQ2sQ2uO2!$J`%0SNLQ2jO4!7zN%pQNJO2!sv-Q!sq+NLQMyO4O3e!sC-IO3!1^s/:G!#>x$NMeQN!0@4:2o!#7A$NQ36QN!#?4-NO!#:E+NO1SNPQ1QQN!#?4-NQO2SNR!#:U9NQN!6U4&NPO2QNOQNQ!#<^J!#;;$N!#?4>WO4QNR!#<]:P!uN%S!#?HDI!#7\0TO2SNU!ur,SO1SNV!#?M+NTO1SNWO2SNXO2SN!#TM9NSQN!GW4&NVO2QNUQN!#TUTNTQN!#TU&N!#TU,DO4QN!#TR;Q!us%Z!#?R/ZO1SN[!#?R%\!u+:ZQN[!t='[O2SN]!#?R19O4QN\!#?O2O!0Xf6:_!0Xf6;C!0Xfs8!6,K$N^O!0Vv,N^O1O2!#T@7>!sU%_!sU0!5b/$!#?QH^O2SN`!se0!5Zn$!#?K<AO2SN!1I4/N!1I4%!#?EKa!zg1!1I1/N!1I1$!#??@f!#Nw1f!#?<4h!#Nw6!-o;L!1boT!6ZX,::!1boOFWQH;!$5u4f0Q!?A^$!wA+QO2O1p+06M!-wPq!#A|~!#A|c!#=-$:!0ul+!#;71p+05jO4!6lh/B!${-&gO1fJ!6le-!s@/!v{+fJO2O1SNcO4fE!$1%%6[Q!6lb-!%QR'h!6l_/QQNcfF!6l_0!tK3p+0;]!$2^&!uE$5p+04Z!s}&!0wV1:!/=~%NdO2SNeQ!0wV,p!ti&Nd!0wV1:I!#;h%feQNf!#S_&rQ36QNZ!#;Q-g!#S_+rO1SNhQ1QQN[!#;Q-iO2SNj!#S_9rQNh!#6T&hO2QNgQNi!#;QKZQN[QN]!#;Q=YO4QNj!#8\:R!#5E$k!#;QDK!#3h0lO2SNm!#98+kO1SNn!#;Q,lO1SNoO2SNpO2SN!1Af9NkQN!6;R&NnO2QNmQNp!#;QTlQNo!sm'o!#;Q+FO4QNq!us;SO2SNrO2SNs!#;T/sO1SNt!#;T%!$739NsQNt!t@'t!$Zg3;O4QNu!#;Q2Q!#;Q7a!#;Q7E!#;Qt_!x[%v!#8k/v!#;Q;@!sU%w!sU0w!#;QM`O2SNx!se0x!#;QACO2SNy!sY0y!#;QQ!84o0Nz!ss0z!#;QEh!#;Q1!84f%Lf!#;?S!0zr/;0fV!#9[~!#9[~!#9[V!$0S%N!&q`$:G!0{+8!#7d9!0{+,8rd_!sX,!6mW%8Vp+0:!yI$d!#89/!+pV&Q7gQ7Xp+06Rp,4Hrokp,1gQ40Q6}Q28O1Q2iO2p,5HmodeO3O:p,6rd_eof!t,$Q7XO2!tK3+08Wp!-r0%4\p+01E!tK0K!tK0frf0!s}137!s}$g064Hp+033!/J^437!#?v$Lfkp+05ofNp!FM1%!$y2$!$o/'2!s'$!6]g+!$zb,p!$pLDp!&r|$!6Oo%9!tj%JLQFcp+05kfJ!6q=-3!$r?JL!$r?7!tw-!$r?%!sZ$!#=i&kO!6^I%!u8B!$rOK!u]3!$rO$NQF!wx$J!2Y[937f<O6f:fefCp+0;d!z,0X!wL%!B2E%4]!sh$!zi%7g!sU98X!sU'6f!sZ%!sU9!sZ,!sU&:7!sZ%!sU,8^p+04kO;p+03<O;f2O;f0f!4Kn'f3Q:P!%?@<l!%?@/!:,,/lO1O2!%?PA!+l^%Q1M!t1<!#Gh$!8N_=6!8P\/!8QN$N{g03>Cg03?_!tF'!Fi-3!H7D97O1SN|O2fHQ:PQN{QN|p+05ip,5HdisjO4O4g0661SN}!u%&1!0wW'!tn$NQ3!%er$!tc'SN~!#Zt2!GRu/!%[N-kQ6[O4SO!HU\$O1Q1QQO!GS90!sB$2O4Q6AQCypB112V!GVb+Cyf0Q7gQ5!6m&06IQ1QQ6IQ6JO2O!-al$1O3n1!8fy1z!8fy&Vi4H3mapp?100014HSO2!w}-1Q:PQ!669-!||%!%QQ0k!%QQ-f]fYO4Q!vT%!v0M!t?$Q2?O4SO3!v3%4!v3$4!v31!%Q%$4QO2Q2j!tm5!u-'!tp1!s<&!yt%<^!}e$6>p+06:O4p,4HrngO6O6f{!/DM&0!#Cj-Q=8Q1EQ=8f0Q31!/oD%Vp!+ye$!8vR+3!$~=&!/9~&!-4_+!sl$1!7+<'Q1v!sl&1p+08C!6^#-!sl&c!sl%<!-7r-!sl$<aQ1EQ<af0Q=R!tZ/!-O/-!sl'_O6!#KZ/!8VP%O5eSO6QO5!#K]&t!$W17!1`c$O7!#Kt,O8!#Kt+tO1SO9Q!$W1$!|_$O:!#K|,O;O2SO<!#K|9tQO!BP|&O9O2SO=QO8QO;!#I0JO7QO:!sg':!$W4?\O4SO>Q!Ak]$33QLQ!#KsD!8@[0O?O2SO@!uq%L!0{q,O?O1SOAO2SOBO2SO!H>D8QLQQL!0{q&LSO2QO@QOB!#KkSO?QO!H?%&OA!#Kk+IO4SODQOC!#Kn:!8@f$OE!#Kk-OEO1SOF!#Kk$OG!u/9OEQO!%$n&OF!#Kk3>O4SOHQO!Ay[2:TO4SOI!#Kq5dO4SOJ!#Kt5HO4SOK!#Kwr!8@c$OLO1SOM!#I<+O!:Fs$ON!#K}7C!s[%OO1SOP!s[-O!s[%Q!#L'IcO2SORO1SOS!sk-R!sk%T!#L1=FO2SOUO1SO!%$w,O!%$w$OW!#L7Mf!{'1XO1SO!%%,,O!%%,$OZ!#L=A!$uZ%O[!#L@+!7ic4:!7ic6SO\!/Q'~rQ!/O{$!/Dn'O]!/P_9!/PY'!sA&r!?`Jq!/Cx$;0!/Cx'!@%{h!6T_%u!s}+!?aTK!/0+r!ttIu!us2!//^hQ!y55!/Bx%df1!/C4$6!/Bx'!@%e%df5Q3V!@%ej!/PW/9:O!$u7/3!sB-3ZO2Q=Nfbp+06Cp+0=Qp+0=Up+0=]!/T2q!#Tj~!#Tjd!#?E$!1;a$!#?E%5!H9<$O^!#9z$!#>y%!9qC$SO_!1;_:!#>i$O=QO^QO_!#;{K!:$|']Q1!2=X&1!2=X%Q!#>M$!#;z$!#:_$!#:L$!#:9$!#9~`OMQONQOPQ!#8xBOSQ!#8V3OVQ!#811OYQ!#7H=O[Q!#6brJTf2Q!#6HE!/@bf!%&p%jO2SO`!/>H+7w!/>HN!/?GKO`!/?G~!/?GB!ttK7wQ66!@{Dk!#6A;1`f5QIi!}B$f1!/>F$!#6A,f5Q!?mY$Y!#=k2!#6A[!/=159:O2O2O1!#6N04FQFPfSfU!#6?~!#6?~!#6?_!$4r&g066R!#YE02xQNrQC8!;+>+O!H-z%!s4&0!#Yh-p+06GffO:Oei4I4Hrd!%Br$Ii4J4Hrd!uj$4Ji4K3F!H6a$4Ki4L3Bo!s3%Li4M3Bi!s3%Mi4N3PM!s3%Ni4O3ZQ!s3%Oi4P3ZP!s3%Pi4Q3G!C9]$4Qi4R5HinA1!s5$Ri4S3FR!sB%Si4T3CR!tR%!u|$4?i4U4STK!sG%UpB014Ui4V3MI!&e|$V!2:q&1110!s#$!2vy/2Yi4W4ART!sT%W!sTA3!8YN$?p+01ffIfgfhO8i4X3D!GV8$4Xi4Y3Hb!s3%Yi4Z3H!C5}$4Z!2xQ11!tV5[3bs!sS%[!sS7!0Bk$!sS%!tu+0!uK;\3Hw!ss%\!ss+!ux<]4Hpo1!sT$]!sTE^4Hpo!%rW$^!sTE_3E!%s+%_!sSC!sL$A!s+$Bp+02B!%xK%f@O8!un1!sh?2c!sL7!v\%i4`5Hre!;j^$4`i4a3Hk!xi%a!uAEb4Hfr!sT%b!uBI!z;Ec4Hfc!sz%c!szH?p!zG%!+`z$f|f{!v;3!t;=d2m!t9%d!vA=!sR'e3!tf'e!sSEf2F!sR%f!sREg2!CJ`$4g!sREh2!CKB$4h!sREi2!GyD$4i!sREj2!HIe$4j!sREk2f7!sR$k!sREl2f!uR%l!sREm2f!uR%m!sREn2f!uR%n!sREo2f!uR%o!sREp2f!{q%p!sREq2f!#3%$q!sRC!sL$D!sxEr2!HNA$4r!sREs2!HN{$4s!sREt2x!s2$4t!sRA!|Z'i4u5Hpos!&IW$u!s['!#6[:!sFC!sl$@!tI?212W!%s/53cO2fOfNQ2<fMO6e!so$Bi4v3LV!vG%v!s|+!#8G;w3VS!sS%w!tQ7!sS1x3SP!sS%x!sSC!sL$T!syEy4FR!tO&y!sTEz2HC!sR$z!vt+!sR<{3Σ!t#%{!xrE|3c!|A&|i4}3s!GWT$4!/^I$CO=i4~3MC!#?1$~!s+%i503F!HP7$50i513Bi!s3%1i523PM!s3%2i533ZQ!s3%3i544ART!s4%4i554Hfr!}5$55i566Henv3a!s6$6!x&?212zi574MU3'!sr$7i583HA!sq%8i593MI!s3%9i5:3WM!s3%:!s{2!#?=45;3MU!sS%;!sSE<3ZP!sS%<!w&2!sS6=3GH!sS%=!x+2!sS6>4STK!sT%>!t%E?3FR!sS%?!sSCfs!1%l'Y!tUE@2w!sR$5@!s~7!yZ05A2w5!sR$A!sREB2w!z,$5B!sREC2w!uR%C!sRED2d7!sR$D!sREE2d!uR%E!sREF2d!uR%F!sREG2d!uR%G!sREH2d!uR%H!sREI2d!~-$5I!sREJ2d1!sR$J!sREK2w!s~%K!sREL2w!s~%L!sREM2w!s2$5M!sREN2m!u~%N!sRC!zr+!#9E>:!sl2!#9E3i5O4HA3x!tB$Oi5P2c!tN%POCi5Q3H!#5B$5Qi5R3F!H^>$5Ri5S3Bi!s3%Si5T3PM!s3%Ti5U3ZQ!s3%Ui5V3ZP!s3%Vi5W3GH!s3%Wi5X3F!#NP$5Xi5Y4Dpi!#4o$Yi5Z4IN!#O-$5ZpB013}!s+$~!HSN,!HRf%!HSN=X!s0,!s@'f9f!9ZF&!v<$32!t+,!$$1%!HSIMCyQ!9b4$0QC}!9q6O!;SVG{!17CD3!3vv'!u8%QC|O!HTe%CyQC}O!HTe'pB213~i5[4Hb!|J&[i5\4Hc!#CN$5!#OS+!#>_:5]4Hcl!sT%!#OSCpB0141!z`+!sL:i5^4Ht!B}&$5!#OyD5_6Henv!u}%5_!t+?2!sV$`3CR!y]%`!uw$pi5a4STK!z5%!sm%ai5b3MI!tR%b!u$Ec4ART!sT%c!sTA!#UK$3p!#UK/!v7$4i5d3Hbi!sl$di5e3Hl!s3%e!wM2!#:#5f3bs!sS%f!sS7!#3$Ni5g3Hw!ss%g!wEEh4Hpi!#5K$h!sTEi4Hpi!#5M$i!sTEj3E!;66$5j!yrG3s!s+$t!#UD]!#Q$=i5k5Hre!E#:$5ki5l3Hk!xb%l!uAEm4Hfr!sT%m!uBI!z4En4Hf!H3C$5n!szH!Cjt$!#UDW5o2m!t9%!#OoD5p3!tf'!#OpD5q2F!sR%!#OpCi5r2v!#?z$!#OJD5s2v!#?z$!#OJD5t2v!#?z$t!sREu2v!#;R$u!sREv2e!#BN$v!sREw2e!uR%w!sREx2e!uR%x!sREy2e!uR%y!sREz2e!uR%z!sRE{2e!w~%!#MVD5|2e!|E%|!sRCpB013!vLF}2v!tL%}!sRE~2v!tL%~!sRD602v!s2$60!sRA!|Z+!#U;k3!{:@212W!1dSJN!#?0<fR!4MC@MO:!2}_$ti613LV!vV$61!th7!u6/i623VS!sS%2!sSE33SP!sS%3!sSCpB015`!syE44FR!tO&4!szG!#UyE653Σ!sy%5!yOE63!#Al%66i673s!H-@$6!~]$3uO=i682MCpB2168!s+%i693PM1!s3$9i6:3ZQ!s3%:i6;3F!I#,$6;i6<6Henv1a!s6$<i6=4ART!sD%=i6>3HA!tt%>i6?3MI!s3%?i6@3WM!s3%!#QU+!#?$:6A3MU!sS%A!sSEB3Z!x/&B!sSEC3G!HuJ$6C!w:2!sS6D4STK!sT%!#QZ7!sT1E3FR!sS%E!sSC!#U/O6F2u!sR$6!#R/D6G2u5!sR$!#R/D6H2u4!sR$!#R/D6I2u3!sR$!#R/D6J2b!z$$6!#R/D6K2b!uR%!#R/D6L2b!uR%!#R/D6M2b!uR%!#R/D6N2b!uR%!#R/Ci6O2b!|g%O!sREP2b!x~%P!sREQ2u!s~%Q!sRER2u!s~%R!sRES2u!s2$6S!sRET2m!s~%T!sRC!zr+!|v:!s+$x!sl?212Wi6U4HA!H~X$6U!sZ$dOCO7i6V3HAppB216V!s+%i6W3mo!s^$6Wi6X3Mw2!s3$Xi6Y2Mw!s2$Yi6Z3INA!s3$Zi6[4ESP!#4I$[i6\3ESP!s3$\i6]3!I3M%6]i6^5HAlo'!s5$^i6_4Hout!s4$_i6`4Hc!#5T%`i6a4Hl!#=V$6a!s+$`!v%2!#7`/2!vu$b3_H!wJ%bpB0132i6c4Hcr!s:%!#uq+!#=EA0!t/:!sz'd4Hfk!ti%!#uZ7!sZ/i6e3H!'f'$6ei6f3H!4b`$6f!t\Ci6g3H!#y[$6g!sSEh3H!#Kj$6h!tbEi2MI!w/$ii6j3_!I,~$6ji6k3_!#7[%k!tAC!w-%!t:?!sL'3!#>ZEl3ST!wm%l!u5Em4HbdE!sT$mi6n4Hcf!s4%n!vFEo4Hcl!sT%o!sTEp!:4?$!sV%p!u=Eq4Htp!sT%q!sTEr6HenvE!un%r!unEs3Lcw!sS$si6t5Lcsep!s5$t!u@Eu6Labove!sV$u!sVEv5Lmono!sU$!#s8D6w6Ltrans!sV$w!sVEx5Lrefl!sU$x!sUEy4Lloc!sT$y!sTEz4Lpo!v8%z!sTE{5Lpush!sU${!w{E|4Lown!sT$|!sTE}5Lperm!sU$}!sUE~5Ls!xC'~!sUD704LstkpB0170!sTE13Lmi!sS$1!z&D724Hgo!t%%2i734Hw!#dP$73!vpD743Ez!v@$74!sSE55Hwant!sU$5!u;E64Ea!<?&$76!u<E73LRT!sS$7i783LOW!s3$8!teE95USP16!sU$9!sUE:4USPH!sT$:!u;E;4LO9!t&%;!sTE<3LOS!sS$!#vN'!#L+;7=3HA!{2$7=!t$E>3HA!s3$7>!vjE?2HA!sR$?i7@3Hf!}E$7@i7A3H!HHM$7Ai7B3Hfd!s3$BpB013F!s+$G!s+$K!s+$L!s+$M!s+$N!s+$!DHx$P!s+$!#lS$[!s+$\!s+$]!s+$^!s+$_!s+$!0p3$!#=z$!tT$3do").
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
Proof using AVAILA MEMSETA INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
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
Proof using AVAIL2A MEMSETA INIT2A FRESHA MALLOCA rd_frame zri_frame zrd_frame Hheap Halign HlawA Hres lv_of cr_of Hnobs AF Hzri Hzrd Hlaws client Hstk Hcpcm Hpca Hpc init2_stack cstack_of cpc_of gbind_mbind gret_mret IRESETA Hsr reset_stack law_errno_cellA.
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
