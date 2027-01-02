(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA GzReadContractsA GzKeepA WalkA KitA
  RtCalleesA GzReadKitA GzLookKitA PGzlookA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzLibContractsA GzErrno14A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzIA Require Import IA_Calls IA_CallsReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzlookOkA () := KReplay.lz_vm "#%{LI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sw:?!s<25State5Model00!s\K3Run6config00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface9fdfs_only!sw_3Lib5RzCPS:mat_stable!swc2FP4frm0C!w@+4Init5Logic3notI!s?72eq00I!yW=Z!vYa2Gz6GzDefs6g_size!zj>Z01!wlj4ASTA!y=K>!z|$!sE+=machine_state!yOl8entry_stC!~-@7Z_to_bv!w:melf!yp`GzA8PGzlookA3GLKC;!ssa:!ss&OkA4Main5Paths9glA_facts!zd83and00C56Stdlib6ZArith6BinInt1Z2lt!sB<3add!z3@2!sa=pow!tB>e!s_=sub!xVA;bv_unsigned!yxj:USTACK_TOP!tg<6modulo!t@j6rt_sp!#6Yk!u5%WIN!}%kRT_!sz$!{fc6ImplMA6i!s,$!#7Nb6ImageA5asegsI!#9<bNodes4nod!#4Ya3GzA<GzContractsA4obsF!}C29Datatypes4prod00I!#4Ug4gzst!#9^fRead7gz_look!st_4Spec5Monad1M!#5Gx5glA_Q!uib9GzEnvLaws8env_laws!sxl;law_mem_inv!s{l7law_stk!swl=!sw%ack_sep!vmmlaw_perm!twqown_write!twrush!wiqpo!vjm?law_frame_local!t#l>!t#,refl!u#wtrans!u#wmono!u#wabove!u#qclient!|mp@!s~-!{vd!#:X35env_A!t{b;!sx-5owne!#Ds,!#;R16option!#L+`!#<n4TP_A!#<n+5Lists7ListDef6Forall00C4!#Cp%!sF%4List2InK!#=N@1C!sF;3fst!sC=sn!#F'j7rt_live!u674incl!#?`;3nat!#T}lrt!|G%!#K=3Peano2le00!v,<6length!sF23Nat3ad!vGlcall_!#@]`3Lib5Frame3!#<ja3Lib3Mem7!#>W%!#VQ8or!#CSc5GzRel5fp_of!#Ww76eq_sym!uCc6MStateC!#S}%_!#NUi!t%-<!sv'_lit!#Q??3K!vl8eq01!|5+9micromega;ZifyClasses7rew_iff!#O^<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp!#S]+5!sm$8!|`$Na!|/,!t6=7inj_addK!#7jmgz_fn0P!}Mj:FRAMES_MAX!v+B9and_morph!vUCeq_iff!ujuV!#WN<mul!v/j5mcost!ss_4GzIA8IA_Calls>GIA_STATE_SIZEK!#8]?2!sEA1!z%>9is_nonneg!vD<>pow_po!sN'!#5J74True!#]8=:pow!t6'!xu59SatDivModCZ_mod!sP&!t?9!uS,:comparison!tI>7!sL%e!#>R<list02I!tf5:ZM!zh,!s|$!xB$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1I!sFA!u`76VarMap1t03!sD@1!sD@!w67!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A1!#J\C2!tZI5!w1F5!t~E7!y#<8B!sm&!sH6!|t-CZ!sT$Checker_sou!y\?bool!#zF-!sF81!t@A=!t@0!sR6!|L&4f!{7?!w5'!#u+i5g_how!sri4LOOK!sqjGZIP!sqi8g_direct!vOjs_ain!sri6g_st!#`2c!x8,eof!tgjx_ha!#Y~c!ss&3g_x!telnext!wClwan!ssj4g_fd!x6mrr!tejZ_!}Hk;Z_MEM_ERROR!sxi<Z_DATA!syo;Z_BUF!sx%!#r9k_z!#6kj3s_zK!ten1!$/89x00!t5o3!utb!#O9-6msg!#[Ta!}y-b_data!}-lou!#3bljun!u\j7g_ag!#9jd!wL/3gz!#8xb!#]w$7gzf_rel!tjn5gz!y7l=GZ!#T2,!uhh6gz_!#\S5!#W9+opp!v+n7PO!#ZC$!{Jix_pos!~,oin_in!|Dmmode!|Dlstar!timpast!tillev!|Cd!st&:g_strategy!tmlrese!vXmskip!ssmeek!}3=eqb!t8js_n!#8]ls_a!ssl7GZ_READ!sti4zle!#L<i4g_!#:Cc!#6b$8ou!#v\%!}smt!$,8_3Lib4Step8rw_cells!u_h7gz_head!vTimsg_addr!tiipad0_14!ssh;GZ_OFF_STRM!tlizs!vWm9gz_field!xCi6gz_mem!tilzsta!$60c!su%<ivs_disjo!#=Kd!#{$%gz_fp!#{$;!#]`4!sB%5False!#_83!#nJ-1!s{89!s_$_ind!sE87f_equ!$6bc!|_&gz_owne!t998!uU%_rC!$Z,M9cf!#@s$!tp`3GzA5WalkA8asta_p!#6v`!su,3!spl:!$JJ$_evt!#6vb!$#n%2MS!spc!$+r%mk!#Vm_1A6Shadow3SHB!$$@<shiftr!vlc!$Vy'7GLK_TST!sw_6Common8PropExec7seg_rom!tsl9glk!$3V$!wqi5munch!srjw!$?Zb3Lib4Exec3!{<c!xG0glk_wnz!zQa!$$V'@af!$?@&consts!#pZD6!{tbD_defs;ASTA_unpack!swbZA_kit<ART_of_!xrd!sx,w!v8-!$3s8or!$e[k=!$Dg&tatic!s{j7in!#G@c!$>>-in_f!}gd!z=/!sw+_shad!#sa`!x#+;!x#'ni!$1fj3ART!xq83a!#~O9!#zk51!#4Ih<!{I$_weak!#NK`!sy,7outsid!$ey<7div_mod!#SR<div!sC<=mod_pos_boun!$J8<!$1W-2!uOc9LiaTuning9zify_done!$#3E7!#5WD!$#zF3!w^i6sub_fp!#94aP6GzCall>disj_all_keeps!$Jk6;!$M@$_impl!u9i=!#J_&_from!vYF!#9V_!#bO18!uh'!szn5!v[%!wYaA7GzKeepA9gzf!wU'!#Lh6proj1!u4n6src!#jOd!sx0wr_api!sxoe!sxd3GzA:!$iX$KitA;pf_api_read!$JU9x01!$i1x7glA_ts!#D1c!#M@$=pin_!%&4h!sz+>pin_!%&8iGzR?!w>%!x=+=same_pos!$bVc!$vK1v!$fF`!$X#1credi!$OZB;!$PI%_rev!wCc!$]V/>live!~g$!vD%<!zIw1Z:glA_zparts!$MPm9gz_callee0;!}ld!u0,<glA_mc!%,1$!v0{=glA!#ZV$!#}gb!u4;mallK!$=B?!$HR/3C:!u`q;!tW$odel_z!#7La5GzOps7gmalloc!tws9!z[$con!#S5l6GLK_M!#Nbj8e_!up&!tnk!#T}$z!#J8iB!#n,&!$q@$port!%%hcCells4cell!$2E`!ss35!#6hA8or!$[N&!#d}6!#7&$fl!slB3inj!sI68ZifyInst7Inj_Z_Z!$`yDa!$'/`!uu,:!wh%siz!#5&{<glA_pm_!#^Ng3Arr5u8ar!#s0h8gz_bytes!$pF<ap!#~?i5g_msg!w+{6!w+%!#:7~!#:7%!#|ca!t4$RtCalleesA@call_c!#=S%_Au!y8dMem5wr_at!spg8!y4$!ssb!#ZY-rts!sqj9unwind_!#b?c!#m$%ac!#`wj9rng_clas!uak7rt_ce!#^~k8LIVE!$9Pe!$:K/gz_p!$jda!$nb-rt_after_fC!%L:X6ms!#}ab!#J639!#J6'!s}c!%B5%;!#vi%!#oEb!vX-<!{}&ok!|$d!{7,ALLOC_RAS!#5Pc!#6^+9glA_site!$b>,!%+X81!#cR@neg!#cR$!$w\+!#?>$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#gkC!$l?%4!#c%=3Pol!#h6d!#|2%6ret_pc!stj;!st%_even!%Y'8if!%$K,7!$x_&MorphismsDiff_impl_subrelation!#cK6=!#cK%f!s,$!#qp;2!#=Pz>!y}$elf!$+>%!{x`5D_kitA!#IP'agree_nw!s|g8!ss%o!#?Dc!#cT&>!tu+!#dSc!$3L+!$:T%!#GX$!$%w;to_na!$3lh;ZSTREAM_PU!$'8<3max!#Jx>@!%+r$_!tf%_eq!sp<8max_spec!vMi!$:J%!#K#~!#K#'!xT%!#G#~gzo!|Te!#S$+3iv!$5bc!#V[12!svc!#e[$?!#eW+_true!ttl!#Va%2!#Lu~_O!%BlbR8GzR!wi$:!#z&%_in!u%{9glA_in!u+eA:GzLookKitA;gk_u8!#Sz$!#=aJ5!sOK7!%0b=8inj_succ!#A`v!{Dj>!#nq'!{Ch!s{%;!#Kj%!#lwb!#:`-;u8arr!#w82!#DS03map!|\~A_z!#EvC!w]d!#K'/?!#n;+trans".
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
  ltac2:(KReplay.run1z_chk (kr_t_PGzlookOkA ()) [] "#2]/p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15O1S16O1S17O1S18O1S19Q!s%Ig002;Q!t>$2gS1:!t5$!t,$S1;O1Q19O2Q10Q11Q16O1O1g003LS1<p-0pB1000g004BS1=g0057f!sH%6Hf2!s/$7Yf4!s/$8aS1>g009:S1?g009TS1@g00:2p,3ptrp,2DSp,2ISp,1gO4S1Ag00;?S1BO3S1CO1S1Dg00;]S1Ep,2RTp,2Σf5Q!su$<iS1Fg00>0S1Gp,2rap,2spp,2gpp,2tpfEfDfCp,2s0p,2s1g00?@S1HQ18p,4addrg00?f!t[;IO1S1JO2S1KfBfAf@f?f>f=f<p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f;f:f9f8f7f6g00A3S1Lp,2mEOSO2f4O5g00B@g00C`S1Mg00D;S1NQ1BQ!tQ%OQ1MQ1Ng00DWS1PQ1Jg00E4S1Q!yA-:!s%-!x>&RO1S1SO1S1T!yV%O1S1UO2g00ERS1VQ!sg&!sU&W!s6$!sk+;!sZ,XO2S1YO2S1ZQ!to$EoS1[Q!tN0!s%_:!s%:!sA>!s%%TO1S1\!tw'!s$oS1]p,2loO2S1^!wF$[!s6$g00FKS1_g00FhS1`!yf$2spO2S1a!v07!wU,bO1S1cO1S1d!s7%eO1S1fO2S1gO2S1h!t5%Q1PQ!sq&!~G$i!ww$GRS1jO2S1k!sL$?Q!|\$HdS1l!sT$iO2Q!|I%m!sm'_g00ID!|J,O2S1ng00JRO2!uR+o!t@%!uR'KcO2S1pQ!t`%qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2!t9$OQ1wg00M3S1xg00NAS1yg00ONS1zp,5nstepg00P[S1{p,2Stg00QmS1|g00RM!}83O3S1}Q1@O2S1~g00SZg00Th!s_$O1!}f54gopsp,5gfuel!}u$7S2!~R$Eg00V1S21f7O:S22f0!tz%!u'$ZQ1vQ1xQ1yQ!tt,Q!to&Q1~Q!sj&Q21f;O:S23f0!s\'MQ1^Q1u!seK?O:S24f0!s\'MQ1hQ1t!seKCO:S25f0!s\'MQ1kQ1s!seKGO:S26f0!s\'MQ1mQ1r!seKKO:S27f0!s\'MQ1oQ1q!seKOO:S28f0!s\%p,5Hlawsg00WMQ1y!sX$!xA+Cl!#7@%p,3envp,5framep,6clientO8!#4'$X_!sa83envO5S29!sL%Z4!sL@:!sL%[E!tR@O5S2;!sP%\\!ss:4S2<!sI%]n!uJKO7S2=!s[%_E!s[CO6S2>!sS%`W!uK@?!sL%ah!sL<!tO+6S2@!sT%cA!sQ&!sK$!sE&3S2A!sE%dY!sE9B!sE%f2!sE9C!sE%gJ!sE9D!sE%hc!vMB!xi'6S2Eg00j;!uPD!sZ,7S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2R!{JKTO:f0Q29Q2RQ1MQ2:Q2Q!sbKX!sb%!sY%MQ2;Q2P!sbK\!sb%!sY%MQ2<Q2O!sbK`!sb%!sY%MQ2=Q2N!sbKd!sb%!sY%MQ2>Q2M!sbKh!sb%!sY%MQ2?Q2L!sbKl!sb%!sY%MQ2@Q2K!sbKp!sb%!sY%MQ2AQ2J!sbKt!sb%!sY%MQ2BQ2I!sbKx!sb%!sY%MQ2CQ2H!sbK|!sb%!sY%MQ2DQ2G!sbJp+01A!se%!s\%MQ2EQ2F!seNE!se%EQ2Fp,5HenvEg00kUS2S!}jB7cl_livep,9cl_!}K$s!#?l+p,1c!t6$p,2mEg00lh!#=k47dblocksp,7i!s0%g00n9S2TQ1}p,1gO2S2UO6S2Vp!#In%tp!#@b$@Q1M!tX'!t8/Q!sQ57S2WQ!#B+%9!s>$Q1HQ18g00n[O2O3S2X!#4V$omS2YQ1|!tx%!#@+$2ZQ2Zg010NS2[Q1|Q1@!s?&\g010eS2]!s9%!#K6'11ES2^!sj+f0O3O1g011bS2_!s=14g012?!#CB/2`O3i202pnpB0120S2aQ2VO3S2b!ts$13NS2cQ2\!wH/1cO1Q2`O3S2d!xt$c!tx%g013gS2eO2S2f!wo11c!tc$4F!tL1gO3S2hg015WS2ig0161S2jQ2\Q2`O2S2kg016QS2lQ!s<$!tS3O2S2m!sA$ZQ2VO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2t!ziNJ!zi%WQ2t!uZ$XQ2s!seNN!se%!s\%MQ2bQ2r!seNR!se%!s\%MQ2dQ2q!seNV!se%!s\%MQ2hQ2p!seNZ!se%hQ2pp,6HcallEg016h!}$/2mE!{b'loO5!yE%87S2u!#<=$!sE$loQ1aO4S2!#F`$oQ!#Je%pQ1aO2S2!#G^$kQ1mO2S2xO2S2yO2S2z!t|N_!t|%vQ2z!t3&2y!seNc!se$!s\&MQ2wQ2x!seNg!tL%!s\%!uB&!seNk!tL%kQ1mp+01H!#3fBfRO8g019AS2{!w-'O2p+01A!saDSO8Q2Y!|l$\g01:MS2|Q1[Q2_!#3Z$f0O3S2}!#O,&2~!wq$aQ2^!sF-30O2O2i212ivpB0121g01:g!#6m&4addr!#3I$31O3Q1a!~w%<2Q19!#5`$f0O2S32!tl$g01<N!s0$O1O4!#63'spQ32O3g01=iQ1Pf1g01?=S33Q1eO1S34O2S35g01?[S36!tl$aO2S37!#Q{$f1Q1aO3S38eQ38g01@5S39!{j$[g01@\S3:Q2kO1S3;Q1PQ3:Q2mO1S3<!s1$nO1S3=O2S3>O2S3?g01A<S3@Q2eQ1@Q2iQ3:!sp%AaS3AQ2kQ3;Q!tV%3;O2S3BQ2oQ3>g01BCS3CQ2e!s%&!vf$!v0%BiS3DQ3:!s%&1Pg01CIS3EQ2mQ3<!sv'<O2Q2nQ3=!s7'=O2OBO<S3FfFO4Q3?Q39Q2iQ!#5{%fQ2gO2S3Gp,5fk_ofg01ClS3HO1O2S3Ig01E?S3JO2!#Um%3:Q3GO1S3KQ3:!s['Q!sV$1S3LO2S3M!sK$J!sh%NQ!v$4Q3AQ3IQ3MQ!ub7Q!u]1Q3EQ3GQ3K!uG'KO2!tE0Q3L!sA'!tL$OOBQ3J!tQ'!sA'!t_'O<p,4HfkEO4S3PQ3NQ39!}?$!#3o$Bp,3crAO2S3QQ1[!s4%!s+$!t&$RO2S3SQ2ip,3lvA!s+$!s?$TO2S3UQ1MQ3S!uX$:!sH%O1!s1'L!v,%VO2S3Wg01FQS3XQ3SQ3T!s+$Vg01G:S3Y!s4$SQ36p-0Q3SO2Q1?!s1%Q3SO3eO3!vp8!t>%!tG0!up&!s7'O2S3Z!tZ%!tc-!sM1!tt&[O<S3\O6p,3HbNO4S3]Q3W!vI&2i!yB-G`S3^O1!xw12S3_!vp-5cr!sA$^!sA%`!sA'P!{+%I3S3aQ!#a1%2!s%a7!zE%b!#_133cO!#_J83dO1O2g01IPg01J]O1!yv$!u%/!s5,!uS&e!|O%g01L6S3fQ!s%$g01LUS3g!s|%hO1S3ip,5lv!ur/j!s8,!sr&kO2S3lO2S3m!#]b%[!|g0^!sv%n!{D&o!yz$!va$3e!vd'Q!#`q,3p!se%!tF-1S3qO2S3r!s@0!}h&sO2S3tO2S3uO2S3vO2S3wQ3XQ3_Q3mQ3oQ3v!z/:!tq-Q3n!y_'n!}V7OO<!sz$`Q3l!s+$uQ3Y!s/$`!{P'`!{P,`Q3`!{P&XQ3eQ3k!s+$t!sZ$e!s%$!sZ%e!sZ,eQ3e!|+=Q3jQ3r!#3vKiQ3p!uF'p!uF$!vm,Q3q!sA'qO2OB!vp0Q3s!sC'sO2O<O6O6O6p,4HresO4S3xQ3wg01M4S3y!#91%z!|6%Q!#9:${Q3y!}R+!s?&!}R0|!sG$!x42}!sQ'!x=$~Q3y!#7L$40!s?'KO2S41!sb%!#7Z/42!sI'LO2S43!tN'A!tN3!#3I$44!tN0!yv%45!sQ'qO2S46!tN$J!sg-!#8]&47Q3y!#<:$48!sD';O2S49!ti0!s}&:!sI'nO2S4;!sb$mO1S4<!s?'<O2S4=g01MYS4>Q1WQ1XO2S4?Q!#n|%WO2S4@!sU&1XO2!s?'YO2!#sS$S4A!s/'B!sN'!s\$Cg01NAS4Dg01N]S4E!t,%f1O3pB0000i222HapB0122S4FQ4CQ4D!si'YO2S4G!t$%pB1!sI$Hg01OAS4IQ1J!}m$4O1S4JO2S4K!s^'!#<Y&BQ4!s1,1lQ1J!s7$S4!wm$M!t#+!u/$NQ4IfD!#kI%[Q1BfD!sb,iO2S4O!sp+fF!s9$!uu'!s+%Q!v[&QQ17O1S4PO2Q!vU+!s4$!vU&VQ1W!s7$S4Q!v`,R!sl'!ux$!vH%4P!vH,!vB%!v?0!se,!v<%f1Q36g01P2S4Sg01PX!wP'!tY$eS4TO1S4UQ4Rf6Q4TO1Q4AQ!#AX,Q9S4Vg01QYS4Wg01RES4Xg01S1S4Y!sI%SZS4Z!}T$fQ3iO1S4[O2S4\Q!sG$Q!sB&hO2!s1'gO2S4]O3O3g01TCS4^O2g01ToS4_Q4WO1!s?$UOS4`!s5$g01UoS4a!st$!s+3g01VMS4bQ1@O1f3g01VkS4cQ1@f3O2S4dO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S4eO4O4f1!sU,g01WIS4f!s5$g01WgS4gg01XKS4h!s;'Y6S4ig01YUS4jQ4jg01Z5S4kg01ZUS4lQ!sQ&Q4iQ!sG$Q!sB$[9S4m!u8%[dS4n!s1%\GS4o!wE$2Q1RO1S4pO2S4qg01\jS4r!sA$QQ3cO1S4sO2S4t!vM$]MS4ug01^4S4v!uW$!sl%!u{$wQ!s_&fO2S4xO3S4y!uS$^WS4zO7g01_7S4{Q4jO1Q4g!u$7Q!u?9Q!u:$Q!u5$Q!t7,!|,$|O3Q4u!s9'!#?o`3dO1!s$KS4}O2S4~O4Q4zO7Q!uO`!u3%]O2S50!uD$q!s}nBO2S51g01_YS52!wz'dO2!t22g01`@S53!t7U51!u'$!we134O2S54O3S55!t8+!sl@5Q52g01`dS56!u6-WO2S57Q18O3!sn&O7O8!s$%g01aG!sz,kO2S5!s;$if0f2!#4F$b[S59g01c;S5:O2Q1?Q!s6%[f0f2O2Q5:O3dg01dG!vN%f1O3O4S5;i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8Q!#@R'1[Q1Pf1Q!|u$5<Q1_f0!|Q$!#Nv&f1!#8k$4}!s8&]f3O2S5=!#7~$f5!#ES'1BQ1Pf4!w?&>!#8H$5>Q4Q!#9&2!s+2126!s+$7!s+$8f0Q1J!#VH$Jp+01ip+022p+02:p+02BO7i297__arith!up$9i2:8__sat102!s8$:i2;7!s8$98!s7$;i2<!s7&7!s7$<!s='=!s=&9!s7$=i2>!sq'0!s8$>i2?!s8'1!s8$?!t1'@5cstr!s_%@i2A!s5$!t>%Ai2B!s5$!t<%Bi2C!s5$6!s5$Ci2D!s5$5!s5$Di2E!s5$4!s5$Ei2F!s5$3!s5$Fi2G!s5$!uQ%Gi2H!s5$!t[%Hi2I!s5$!t|%Ii2J4cstr!s4$Ji2K5Hres!sC%Ki2L4HbN!s4%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O7heq_us!z+%O!xU,3!xc$NQ35!xK&!#Gu$!yf$`Q18!#Yv$!sM$O2Q35O3p,3Herp,1g!{z%dfS5?Q1}O1S5@Q2UO2S5Ap,5HmodeO3Q1MQ2|!$+X&1eH!#k+41gO4S5Bg01fT!sW%!tO%!s9$g_O3S5C!s<+g01hj!sj;D!$,R$5EQ1DO2O2O2S5F!tP/Q5DQ33!#M>$3Q2|Q5E!s?,1Q!s?&!s_%G!tB/j9!t<,g01kE!tQ;HO3S5I!tV&J!ut2lR!s];K!sX$!tZ'K!tZ,S5LO2S5!#WD$>!sp+m^g01nk!su;NO1S5O!sz$O1!x>'Pg0205Q!sC%PQ5OO2Q!#S|%AO2S5QO3!#CR%5R!u/'C!sc'Ag021B!t>;SO3O2S5TQ!#Y=%NQ1BQ5S!#3?%S!#Da%!#<B%SO1S5UO1S5VO2S5W!w5%X!zS+g022O!t8;YO2S5Z!vv123Z!sU;[g024f!xZ%!v{&[g0261!s947C!wF,[g028VO3S5\!y]']!tm$CQ1?g029h!$2G,2S5^g02;5!s:,Q!xu%_g02<?!sQ/!w$,!#XP$Dg02=LS5a!u'&2ISQ1?Q5^Q!sc$=f!sc,f0O3O3i2P1ipB012P!#HH'5!#q/$2?3!u|;c!vN$Y!#8w&!w-&f0O2S5dQ1Nf0Q1QQ3bO1O2S5eO2i2Q1c!t5$Qg02@ES5!$?I%g02A!{':O2S5g!~O32B^!tc;h!}@-!w>&h!zp%2Q1MQ5\!s+$LQ5C!u`'!s{+C!{_<i!sh&!w{%jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5u!tP&FQ5u!#k_L25O:f0!s\'MQ5GQ5!#sEM29!se%!s\%MQ5JQ5!#sEM2=!se%!s\%MQ5MQ5!#sEM2!#}=$!s\&MQ5RQ5!#sEM2!#}=$!s\&MQ5TQ5!#sEM2I!se%!s\%MQ5XQ5o!seNM!se%!s\%MQ5ZQ5n!seNQ!se%!s\%MQ5]Q5!#qGM2U!se%!s\%MQ5`Q5l!seNY!se%!s\%MQ5bQ5k!seN]!se%!s\%MQ5cQ5j!seNa!se%cQ5jp,4HgfEg02E9S5v!$4Q3!|y+!$&E&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!$&&4p!#t$+1JQ2UOBS5w!tS&Q5w!#5'$FH!tV$!tQ}!tL+@S5xQ1}Q1?Q5@Q2UQ2TQ1}f0O2O3!tZ%GUS5!tZ4f1O4Q1!$Dn$NQ!$LE%2HfS5zO2!#;?,\!#6[${!#4H$|!#5&&i2R1gpB112RS5}!x#N!#y<$5!#y9$!#=:$JQ1JO3S5~g02J:!vV~!vV+p,1gO@S60Q!u2PkO:!ut%f0Q5~Q!se$f0p,1gQ5A!#6{%y!#81961Q5|!sJ%!s1$!tEM30!vQ$!s\$f1Q61Q1!#rS+!#AE$1NQ5O!w{-TO1S62O2S6!#DC$64!sZ1P!#M`$5PQ5Q!sG%5!sG+g02KFS66g02KcS67O1g02M6!#B^$68!s`%68Q67!s`%!$Cw$2NBS6:g02OT!uw;;O1S6<!uw$:Q5YO1S6=!te01!vb$NQ1AQ63O2S6>O2S6?!sJ,4J!#B{%[Q5S!#X9B!$QN82!wI&:Q5DO1!s1'BO!vs0g02Pa!u=;@!ts%6@Q!{{%!sj'K!su'g02Qo!#?R9!sI,S<!t/;A!sL-TJ!sL;B!sL-U[!t=?!uL-Vi!su;C!uL&C!uL-!#@E&X6!s\;DQ59!sJ%YCS6EQ6CQ1BO2!x;$!#J$$n010!s#$20000!#BE$6:Q5[!tj1Q5I!{,&I!{,-6O1S6FO2S6G!tb+!uC,Y`!t_,!#F8$6H!z\&H!{>&!sX'!s[,Zm!s[4!tH&6IQ!t5'!#Kv%Q6;g02\:S6J!#KV$[Q6I!t$$!~d%!t-&D!vG+]HS6KQ1@Q!#EM,^S!wb:2!#L5$!v_$Q6EQ6;Q6JO2S6L!vZ'Q1W!v]1!|0$!#HZ&!},%_!#E~9!u8'!t]%g!t:0L!v~'!wf4!t/3!#HK0N!#HK%Q5eO!#Zs$QQ!$<$'4`!#f#%2`l!yE;MO3S6N!#S2%N!tk&6NO2Q6FO2!y-$i!}Z%!s$ES6OO2S6PO2S6QO2S6RO2S6SO2S6T!#6ZM!#F{$64Q6T!zY$5Q6S!seN!#F{$!s\&MQ69Q6R!seN!#F{$!s\&MQ6<Q6Q!seN!#F{$!s\&MQ6=Q6P!seN!#F{$!s\&MQ6?Q6O!seN!#F{$!s\%5a!y>&!s/~!s/@4`!$jU&4O1O1S6UO1S6VQ6VQ5aQ!s/;!|Q$b9S6!$U/%mE!#A=$cGS6XQ5OfAQ68Q6;Q5Y!$7W'^!{W1Q6MO3O1S6YQ1AQ5Sf@f?Q5Df8f>f7f6Q6AQ6Bf5f=Q6D!#TP$dT!#@n;1gO5S6Zg02ebS6!#7|7f3O5S6\f2OH!#CG$!u2/!#CL%foO2S6]g02h@S6^f<Q5If:f;f4f9f1f0O8O4S6_!uu%iMS6`!t`>f@f?fA!$kE$f;!$je$f5f4O!$WH$2j\S6a!#C;>!#Be9!t&+<O!$Z_$2khS6b!sp8!#C~P2mEQ6]!t-$:f9O!$Z5$2m7g02nI!tuP1gO7S6cO1S6d!$>O'!#5b'Q30!#91$2}!#;|%!$=}$Q6cO3S6eO2S6fO2S6gO2S6h!#4f$i2S2p!sO%SO2i2T2p!#jM$TO2i2U4pad!s6%UO2i2V4pad!#yy$VO2i2W2ao!s4$WO2i2X3rst!s5$XO2i2Y4pa!s6&YO2i2Z3eof!s5$ZO2i2[3how!s5$[O2i2\2t!sq%\O2i2]2t!#Z>$]O2i2^2n!sB%^O2i2_2n!sB%_O2i2`4skip!s6$`O2i2a5star!tE%aO2i2b4out!sG%bO2i2c3in!s5%cO2S6ii2d3nx!sW%d!#3vMMO:fOQ1@Q6iQ!#3m~!#3m>!#3XE!}G0JQ!#3N$B!#3N'Q!#3/IQ6ZQ!~E0_!s+$!}`DB!}`8!z<'!w;$S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!xcN!#X2$!xW~!xWrD!xW~!xW1D!xW~!xWe!wv~!wvpE!wv6A!wvtAf?fE!#<19Q!#<+\A!#<+%6g!#G<&!xe~!xeF!~6NU!~6~!~66!y5[G!y56C!y5tCf?fG!y5uC!y5~!y5Q!xT~!xTgH!xT6Df@!xTrDf@fH!xTuDf@!xT~!xTM!~[NY!~[~!~[,!x|[J!x|6FfB!x|rFfBfJ!x|uFfB!x|~!x|G!xC~!xC^K!xC6GfC!xC%?!xCkGfCfKf?!xCsGfC!xC~!xCE!~9N]!~9~!xk\M!xk6IfE!xk%A!xkkIfEfMfA!xksIfE!xk~!xk?!x2~!x2UN!x26JfF!x2%B!x20>!x2]JfFfNfBf>!x2qJfF!x2~!x2=!}oNa!}ov!xZ[P!xZ6LfH!xZ%D!xZ0@!xZ]LfHfP!#Au$!xZoLfH!xZ~!xZ7!wy~!wyLQ!wy6MfI!wy%E!wy0A!wy:!s|,6]Q6^f=!#i+5!xDEMfIfQfEfAf=!xDoMfIf=!xD~!xD3!}pNe!}pm!xl[S!xl6OfK!xl%G!xl0C!xlJ?!xlXOfKfSfGfCf?!xloOfKf?!xl~!xl,!x3~!x3CT!x36PfL!x3%H!x30D!x3J@!x3%<!x3QPfLfTfH!#7A%!x3lPfLf@!x3~!x3'!}qNi!}qd!x[[V!x[6RfN!x[%J!x[0F!x[JB!x[%>!x[QRfNfVfJfFfBf>!x[mRfNfB!x[~!}`_!wz[W!wz6SfO!wz%K!wz0G!wzJCQ5If;f?!wzQSfOfWfK!#6f%!wzlSfOfCO!$=x$!#~Fq;f9O?Q6f!x{'!x}s!~RNm!~R[!yM[Y!yM6UfQ!yM%M!yM0I!yMJEQ5If=fA!yMQUfQfYfMfIfEfA!yMmUfQfE!yMy=!yM|!xl~!xl1Z!xl6VfR!xl%N!xl0J!xlJFQ5If>fBf4f:!xlMVfRfZfN!#89%!xllVfRfF!xly>f:!xlx!#33L41!#33Q!y<[\!y<6XfT!y<%P!y<0L!y<JHQ5If@fDf4f<!y<MXfTf\fPfLfHfD!y<mXfTfH!y<y@f<!y<r!x[~!x[$]!x[6YfUQ5Df9fQ!x[0M!x[JIQ5IfAfEf4f=!x[MYfUf]fQ!#8a%9!x[kYfUfI!x[yAf=!x[p!~iN5!~iI!y'[_!y'6[fWQ5Df;fS!y'0O!y'JKQ5IfCfGf4f?!y'M[fWf_fSfOfKfGf;!y'k[fWfK!y'yCf?!y'j!xJz`!xJ6\fXQ5Df<fTf8!xJ-P!xJJLQ5IfDfHf4f@!xJM\fXf`fT!#8-%<f8!xJi\fXfL!xJyDf@!xJh!~GN9!~G@!xr[b!xr6^fZQ5Df>fVf:!xr-R!xrJNQ5IfFfJf4fB!xrM^fZfbfVfRfNfJf>f:!xri^fZfN!xryFfB!xrb!x9qc!x96_f[Q5Df?fWf;f7!x9+S!x9JOQ5IfGfKf4fC!x9M_f[fcfW!#7S%?f;f7!x9g_f[fO!x9yGfC!x9`!}}N=!}}7!xa[e!xa6af]Q5DfAfYf=f9!xa+U!xaJQQ5IfIfMf4fE!xaMaf]fefYfUfQ!$${%9!xagaf]fQ!xayIfE!xaZ!x$hf!x$6bf^Q5DfBfZf>f:!x$&6fV!x$JRQ5IfJfNf4fF!x$Mbf^fffZ!#6x%B!#6x%!x$dbf^fR!x$yJfF!x$X!}[NA!}[-!xP[h!xP6df`Q5DfDf\f@f<!xP&8fX!xPJTQ5IfLfPf4fH!xPMdf`fhf\fXfT!$$g'8!xPedf`fT!xPyLfH!xPR!wo_i!wo6efaQ5DfEf]fAf=!wo&9fY!woJUQ5IfMfQf5fI!woMefafif]!#6E%E!#6E&!wocefafU!woyMfI!woP!}9N!$sL%!x?Wk!x?6gfcQ5DfGf_fCf?!x?&;f[!x?JWQ5IfOfSf7fK!x?Mgfcfkf_f[fW!$#e,7!x?cgfcfW!x?yOfK!x?J!w^Vl!w^6hfdQ5DfHf`fDf@!w^&<f\!w^-!$t^84O5!wv>XQ5IfPfTf8fL!wvMhfdflf`!#6&%!$#P'!wvchfdfX!wvyPfL!wvH!}/NI!}/=!xF:n!xF6jffQ5DfJfbfFfB!xF&>f^!xFD6!xF@ZQ5IfRfVf:fN!xFMjfffnfbf^fZ!$#;,:!xFcjfffZ!xFyRfN!xFB!weMo!we6kfgQ5DfKfcfGfC!we&?f_!weD7O5f3!we<[Q5IfSfWf;fO!weMkfgfofc!#6#%!#~~&;!weckfgf[!weySfO!we@!|}NM!|}4!x5:q!x56mfiQ5DfMfefIfE!x5&Afa!x5D9O5f5!x5<]Q5IfUfYf=fQ!x5Mmfifqfefaf]!#}f,=!x5cmfif]!x5yUfQ!x5:!wTDr!wT6nfjQ5DfNfffJfF!wT&Bfb!wTD:O5f6!wT<^Q5IfVfZf>fRf2!wTKnfjfrff!#5L%!#|N&>!wTcnfjf^!wTyVfR!wT8!|[NQ!|['!w|:t!w|6pflQ5DfPfhfLfH!w|&Dfd!w|D<O5f8!w|<`Q5IfXf\f@fTf4!w|Kpflftfhfdf`!#{6,@!w|cpflf`!w|yXfT!w|2!wC;u!wC6qfmQ5DfQfifMfI!wC&Efe!wCD=O5f9!wC<aQ5IfYf]fAfUf5f1!wCIqfmfufi!#4q%!#yv&A!wCcqfmfa!wCyYfU!wC0!|9N!${p$!wn7w!wn6sfoQ5DfSfkfOfK!wn&Gfg!wnD?O5f;!wn<dQ5If\f`fDfXf8f4!wnItfpfxfl!|5&!#s=&D!wnctfpfd!wny\fX!wn2!v'6eQ5If]fafEfYf9f5!v'Iufqfyfm!zu&U!zu'!v'cufqfe!v'y]fY!v'-!zqNY!zq3!vV%gQ5If_fcfGf[f;f7!vVIxftf|fp!y]&X!y]'!vVcxftfh!vVy`f\!vV0!uXCyfuf}fq!y2&!#kb&I!uXcyfufi!uXyaf]!uX+!y-N!$r{$!v'A{fwp+01@fsfo!#J8$!#tO&!v-c|fxfl!v-ydf`!v--!ts_}fyfm!tsyefa!ts&!wyN!$m,$!uF\!x9%{fo!uIyhfd!uI+!t+uife!t+$!vMN!$eb$!tWskfg!tW&MQ6dQ6e!t`N!$\Q$!s\$g02oTS6jQ1@Q5IQ1@!#7I4zf0frfvfZfnfNfJO8O4i2e1zpB012efAQ1Bp+02^O6!sb5yQ1BfqfufYfmfMfIO8O4Q2YQ2ZQ2aQ1?Q4`Q2ZO1S6kf1Q2VO3Q2[Q2\Q!&vh&Q1JQ1UO4!&uH$6l!&;e%+03JQ1?Q6kQ4_!sh&m!&io$6nQ6nQ6jQ6kQ6m!sH$`Q2Zp-0f0Q4Dg0300S6oi2f1ln10112f!%c1$2!%c;$0i2g1e!uS$gg030MS6pQ2Vf0O6Q6og030iQ6lf0O2i2h2H!&8f$hi2i1H!s[$if0O!%St$iQ2ZQ6k!uH2!|1&Q!&y,-1O3O1Q!&y$-1O3!uk+q!vP+f1O3S6r!up'VQ2Zf3f2O3!vY%!s=/4f3!s=&g031HS6s!v/$k!v/+Q6kf0f5f0i2j1p!v$212j12!%U>$g!sw&5f4!sw$!v#$!t8$f4g031e!{;5!~[71gO6S6tO3Q!tX%!v9%!tX%2Zf0f7f1!tSE6f5!tS%1!tS%2Zf6Q2]!vV+Q1IQ5zO4S6u!v-%2Zf7Q6uO3f0!s5&8!s5$g0333S6v!tV$uQ2Z!uI&9Q6tO3S6wQ!w=/;O3Q!z:$12h!s+$i!&C,&012j!sa&8!sa$f0Q6wQ6v!w1$t!xmH!t_$!xn1!s9%!xo'xQ6r!tN4012fQ6x!|\,!tL$1i2k2H!#T'$ki2l2H!zJ%lf:f0O!&BF$k!s8$hf9!s8+h!zx/2!s00!sd&0f2!&V}%12l!sf%!sZ%!tW%i2m1x!s1$mf3f2f1f0O4n2002!x>%0102014112m!s7&00Q6k!vX&0!z}%!~<+!uR%2VO1f0Q36!vc$VO2!ta'Q6lg033QS6yp+04nO1Q1<g034G!&{h,+05!&5;$FQ!'Ou8p+05@p+05?p+05>p!'O~'Q1Kp+05=p+05<p+05;p+05:p+059p+058p+057p!'O\Up+056p+055p+054p+053p+052p+051Q!'Oi,S6zp+04op+04jO6Q!'RO-g035VS6{p!uY$!uz%oO1O2Q!s[&O5Q6j!&wq'19!sd0Q!s_%2f2O2!v>1f0!v;1Bp+05Ap!vE$!v;3!vR&!vE<!v;Z!vy&!vE6!v;/p+051O5i2n2s!%a;$nf0!&H+$p+030O2S6|p+02o!vX2!ur&1f1!ur3Q6|!us1!un&!ua$!us3!un>!u:$!usZ!un8p+052!us30O5g036`!uP'AF!#>2&p,5Hnobs!#>76!{}'2f!us3!vY+1O2!xr~!xroQ1FQ5aQ19Q5?Q6UO1!&CG%6}Q6}!s@&19!s/~!s/G!&$~%Ff@g0381S6~g039;S70!w>-Q1Pp+03B!&Ux$7!wI0!%IB$Q1K!sQ+Q!&i`%!&,i':!&il$72!&,e+S73O2S74!'\S-f5f4!sk=;!sc/5O2S76!x$2!';M&3:ES77O2S7!&R-&1Pg03;NQ75Q3pO2Q7!&1:$79!xQ9!#8m'Op+05E!s~+;nO2S7!yQ$DQ4{Q19O1S7;f?g03=?S7<Q1yO1O7!&'u%WQ1yf?Q71g03>S!zZ,!z4S2raO<S7=!#Vt$2u!s}$!'5Q$71!#^7,f?!#_J'p+01d!#_M4p+01`p+01\Q5Dp+01@p+01Xf{fw!#_Y%sp+01T!#_\CkO5fg!#_\/f?Q73Q6^p+01P!#H=$1Hp+01Lfop+01Dfcf_!#Y0%g03?fS7>Q4V!#Gn0_!y|%1fO2!s0$O4Q4_Q2\O1S7?O3!|h$f?!&=6%3A2S7@!#IC&!s=$2{!tX$!xK%A!#^K&O2O2i2o3t6'pB012oO2i2p3t5!s5%pO2i2q3t4!s5%qO2i2r3t3!s5%rO2i2s3a7!s5%sO2i2t3a!sq&tO2i2u3a!sq&uO2i2v3a!sq&vO2i2w3a!sq&wO2i2x3a2!s5%xO2i2y3a1!s5%yO2i2z3a0!s5%zO2i2{3t!sS&{O2i2|3t!sS&|O2i2}3t!sS&}O2i2~2m!s4%~O2i303ms!s5$30p+051p+04of0Q1F!#6W:2!#6W2Cp!#6\+!#6W2!#?|-!#6\6!#6WY!#@K-!#6\0!#6W+f0O3Q6j!u:83!u:3Dp!u?,!u:3!#<--!u?7!u:Z!#Bd3!u?+!u:,Q1Fg03B>Q1y!#8t%!#8c~!#8c]Q6~Q!#8Y6E!#8Y%B!#8Y8!#8#5!#7U478Q!#7$HHQ!#6s$GQ7;f?Q!#6f:BQ!#5z8B!#5z<g!#5z8cp+01_!#5z%Cp+01[f~fz!#5z%vp+01W!#5zCnO5fj!#5z;S!#5z%Kp+01Ofrp+01Gfffb!#h+&!#5u:E!#5u'EO4Q!#5m0!#5J0p!#5C%p!#5<%p!#55%p!#5-%p!#5#%p!#4x%p!#4q%p!#4j%p!#4c%p!#4\%p!#4U%p!#4N%p!#4G%p!#4@%p!#49%p!#43%S7CpB0130S7Df0O3i312ms!s9$1g03C!#Ly'AFQ1J!wX&U!wX05SQ5Dfpp+01Iflfh!wH&dp+01E!wHD\O5fXfxf|f`ftfTfPp+04jp,3HA8p+04f!#EF&33!'Jh%Ap+01Qp+01Mp!'Fp$!#NS$!#3XBp!#3U~!#3U:!#c4%5HartEp+04Rf5p+03CQ!'E}&!uQ$!'F$$7EeS7FQ7EQ!'E~$3?Q3Fp+03HO4S7G!s6$!'@k$!'=N$xQ3wQ3zQ!'3d03|Q3}Q3~Q40Q41Q42Q!'2\044Q45Q!'2+,47Q48Q49Q4:Q4;Q4<Q4=Q4?Q4BQ4FQ4HQ4KQ4NQ4Ip+03!',|$S7H!&EM$!s9$O2Q!'-G,!u#$!'-J5S7I!'-M%62O2S7J!'-H+62O!'-H&63!s\'S7K!s/'L!'-@/62!'-@2S7M!'-C/63O2S7N!tL+!sI$O!tL&5VO2S7P!tL,5V!tL+5W!tL,Q!s/'R!tL05V!tL5S!tL05WO2S7T!tL1UQ4UQ7Qf4Q4TO1S7VQ7Kf9!s3&W!'/Z+!'-?%Q!'-8%!',B&e!',&-Q!'+}%!&~vXwQ4uQ!''h/!'}?%2S7XQ4x!&|w'S7Y!'$0'7YO8Q58Q5;pB212!&v:$!&vO$5!u|$6!s+$7S7Z!#5`&[f0Q1_f1!&{7+f1Q1_f2!'+s$7[O2S7\!vD-!&zF%S7]f0p+03O!~O$!|n$O!t?%9i32!&x|&!tK$3!&w\$>!s+$!ti%<!s2-=!sD-!&yN&33!sh'!sz$33!sn-@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Op+04Zp+04bp,4HAlog03DX!#T$-!'YF+!#34$O5fLf6p+04oQ!~t%!~a~!~aI7HQ7IQ7JQ7LQ7MQ7OQ7PQ7RQ7SQ!{G'Q!{@$Q!{9+!{64c!#he$2!{'C!'-%]w!',hG4wQ52Q!',c$57Q11Q1TO1O3S7^!{g+_!'0s,!t_Vg03F0Q1@Q7^O2!ti17_O7!|aC!|U$MQ!&rn&!&^/$Q!&UH$66Q63O!#\q%Nf1!sD&!|]/f0!#;s$25O!{E%9p!|AXp!|5~!|5635p$1!$hK$!#3[$i!#?u$Q1=!#_l63f3!#Ze'!#Ho~!#HouC!#Ho%`!#Ho~!#Ho&F!#Ho%E!#Ho@`!#Ho9`!#Ho<e!#Ho8ap+01]!#Ho%Ap+01Yf|fx!#DM%t!#Dw%!#DMAlO5fh!#Ho;Q!#Ho%Ip+01M!#EZ$Efdf`!#HoBC!#Ho'C!#Ho~!#HoepB0130f!#f%$FS!{e44f4!{e~!{e~03D!{e&a!{e~!{e+G!{e&F!{eAa!{e:a!{e=f!{e9bp+01^!{e&!zd$Zf}fy!{e&up+01V!{eDmO5fi!{e<R!{e&Jp+01Nfqp+01Ffefa!{eCD!{e+D!{e~!{en1f0O6!yr$F!s%$MQ7Df0O1!#8_65!'A+$!z:$0O2S7bf2O5!sq&1!$|i%!sm+C!si76f6O2Q7bf3!s_,!$/>If3!$xE$!t+$!}J~!}JzG!}J&c!}J~!}J+J!}J&I!}JAc!}J:c!}J=i!}J9ep+01a!}J&Ep+01]p+01Af|!}M&xp+01Y!}MDpO5fl!}M<U!}M&Mp+01Q!#;0$Ifhfd!}MCG!}M+G!}M~!}Mg!|C78f8!|C%5O!'K=%!{e~!{eaA!{e;H!{e&d!{e~!{e+K!{e&J!{eAd!{e:d!{e=j!{e9fp+01b!{e&Fp+01!zn$Bf}!{e&yp+01Z!{eDqO5fm!{e<V!{e&Np+01R!#;0$Jfife!{eCH!{e+H!{e~!{e{9f9!#9m'1O2S7ef6O5Q22f0!{o~!{obC!{o;J!{o&f!{o~!{o+M!{o&L!{oAf!{o:f!{o=l!{o9hp+01d!{o&Hp!#|`&!#|]$!{r&{p+01!%#%DsO5fo!{r<X!{r&Pp+01T!$PM$Lfkfg!{rCJ!{r+J!{r~!{rh!{C~!{CaD!{C;K!{C&g!{C~!{C+N!{C&M!{CAg!{C:g!{C=m!{C9ip+01e!{C&Ip!#T8&Ep+01A!{C&|p+01]!{CDtO5fp!{C<Y!{C&Qp+01U!#Ar$Mflfh!{CCK!{C+K!{C~!{Ce!#856=f=!#85'5O2f:O5Q2!'2t%f0!{m~!{m\F!{m;M!{m&h!{m~!{m+P!{m&O!{mAh!{m:h!{m=o!{m9kp+01g!{m&Kp!#~p&Gp+01!%-'&~p+01!%--DvO5fr!{m<!#u]%1!tD$Wfzp+01Ofnfj!{mCM!{m+M!{m~!{m_!{2~!{2YG!{2;N!{2&i!{2~!{2+Q!{2&PQ7;f@!{29@Q7i!{22@!{2&i!y_/@!{2/20!{29lp+01h!{2&Lp+01dp!#@H&D!{2%p!$>$&`!{5DwO5fs!{51@!{5,\!{5&Tp!$>u$p+01Pfofk!{5CN!{5+N!{50@!v5%!$=],@!$=]'@!{L/!{P~!{PB!#876AfA!#87'9O2f>O5Q24!#87'!{z~!{zRI!{z;P!{z&j!{z~!{z+S!{z&RQ7;fB!{z9BQ7j!{z2B!{z&j!zL/B!{z02!{z9np+01j!{z&Np!#R=&Jp+01F!{z,!s'$!%5TDyO5fu!{z1B!{z,^!{z&Vp!#fE$p+01Rfqfm!{zCP!{z+P!{z0B!{z4B!{z+B!{z~!{zH!{?~!{?PJ!{?;Q!{?&k!{?0?!{?yT!{?&SQ7;fC!{?9CQ7k!{?2C!{?&k!yi/C!{?03!{?9op+01k!{?&Op+0!$tY$Kp+01G!{?,Cp+01c!{?DzO5fv!{?1C!{?,_!{?&Wp!$A6$p+01Sfrfn!{?CQ!{?+Q!{?0C!{?4C!{?+C!{?~!{?F!#836EfE!#83'=O2fBO5Q25!#83~!#83G!{i+L!{i;S!{i&l!{i0A!{iyV!{i&UQ7;fE!{i9EQ7l!{i2!+f9%7l!z;/E!{i05!{i821p+01m!{i&Qp!#R3&Mp+01I!{i,Ep!$#d$!{iB|O5fx!{i1E!{i,a!{i&Yp!#l}'p+01Uftfp!{lCS!{l+S!{l0E!{l4E!{l+E!{l~!{l@!{1~!{1GM!{1;T!{1&m!{10Bf>!{1wW!{1&VQ7;fF!{19FQ7m!{12F!{1&m!y[/F!{106!{192p+01n!{1&Rp+01jp!#@?&J!{1,Fp!$#0$!{1B}O5fy!{11F!{1,b!{1&Zp!#lI'p+01Vfufq!{1CT!{1+T!{10F!{14F!{1+F!{1~!{1>!#7o6IfI!#7o'AO2fFO5Q26!#7o~!#7o>!{[+O!{[;V!{[&n!{[0Df@!{[wY!{[&XQ7;fH!{[9HQ7n!{[2H!{[&n!z,/H!{[08!{[94!#R&$!{[%Tp!#Qx&Pp+01L!{[,Hp+01h!{[Cp+01@O5f{!{^1H!{^,d!{^&\p!#l8/Xfwfs!{^CV!{^+V!{^0H!{^4H!{^+H!{^~!{^8!z{~!z{>P!z{;W!z{&o!z{0EfAf=!z{uZ!z{&YQ7;fI!z{9IQ7o!z{2I!z{&o!yJ/I!z{09!z{95p+021!z{&Up+0!+|C$!$[x$!z{,Ip!$,>$!z{EAO5f|!z{1I!z{,e!z{&]p!#kp/Yfxft!z{CW!z{+W!z{0I!z{4I!z{+I!z{~!z{6!#7S6MfM!#7S'EO2fJO5Q27!#7S~!#7S5!{M+R!{M;Y!{M&p!{M0GfCf?!{Mu\!{M&[Q7;fK!{M9KQ7p!{M2K!{M&p!yt/K!{M0;!{M97!#Q9$!{M%Wp!#Q/&Sp+01O!{M,Kp+01k!{MGCO5f~!{M1K!{M,g!{M&_p!#kP/[fzfv!{MCY!{M+Y!{M0K!{M4K!{M+K!{M~!{M0!zj~!zj5S!zj;Z!zj&q!zj0HfDf@!zj&<!zjm]!zj&\Q7;fL!zj9LQ7q!zj2L!zj&q!y9/L!zj0<!zj98p+024!zj&Xp+020p!#?@&P!zj,Lp!$'y$!zjEDO5p+01@!zm1L!zm,h!zm&`p!#k3/\f{fw!zmCZ!zm+Z!zm0L!zm4L!zm+L!zm~!zm-!#746QfQ!#74'IO2fNO5Q28!#74~!#74+!{?+U!{?;\!{?&r!{?0JfFfB!{?&>!{?m_!{?&^Q7;fN!{?9NQ7r!{?2N!{?&r!yc/N!{?0>!{?9:p+026!{?&Zp!#P>&Vp+01R!{?,Np+01n!{?GF!{?%B!{?1N!{?,j!{?&bp!#jP/^f}fy!{?C\!{?+\!{?0N!{?4N!{?+N!{?~!{?$!z\~!z\+V!z\;]!z\&s!z\0KfGfC!z\&?f;!z\k`!z\&_Q7;fO!z\9OQ7s!z\2!$om$Q7s!y$/O!z\0?!z\9;p+027!z\&[p+023p!#>k&S!z\,Op!$&d$!z\EG!z\%C!z\1O!z\,k!z\&cp!#im/_f~fz!z\C]!z\+]!z\0O!z\4O!z\+O!z\~12x!#6m6UfU!#6m'MO2fRO5!$UqJS!+M:,!{V~FfX!{V;_!{V&t!{V0MfIfE!{V&!&If$!{Vhb!{V&aQ7;fQ!{V9QQ7t!{V2Q!{V&t!yz/Q!{V0A!{V9=p+029!{V&]p!#Or%!#g@$U!{V,Qp+021!{VGI!{V%E!{V1Q!{V,m!{V&ep!#iZ/ap!$VT$!{YC_!{Y+_!{Y0Q!{Y4Q!{Y+Q!{Y{!zN~Y!zN;`!zN&u!zN0NfJfF!zN&!&[S$!zNhc!zN&bQ7;fR!zN9RQ7u!zN2R!zN&u!xr/R!zN0B!zN9>p+02:!zN&^p+026p!#f]&V!zN,Rp!$%\$!zNEJ!zN%F!zN1R!zN,n!zN&fp!#hw/bp!$U=$!zNC`!zN+`!zN0R!zN4R!zN+R!zNy!#6y6YfY!#6y'QO2fV!#6yLW!#6yx!{H+[!{H;b!{H&v!{H0PfLfH!{H&!'Oq1!{H_e!{H&dQ7;fT!{H9TQ7v!{H2T!{H&v!yl/T!{H0D!{H9@p+02<!{H&`p!#OQ%!#fG$X!{H,Tp+024!{HGL!{H%H!{H1T!{H+20!{H&hp!#hd/dp!$Tn'!{KCb!{K+b!{K0T!{K4T!{K+T!{Ks!z@u\!z@;c!z@&w!z@0QfMfI!z@&!&`t&!z@ff!z@&eQ7;fU!z@9UQ7w!z@2U!z@&w!xd/U!z@0E!z@9Ap+02=!z@&ap+029p!#ed&Y!z@,Up!$$<$!z@EM!z@%I!z@1U!z@,1!z@&ip!#h%/ep!$Sk'!z@Cc!z@+c!z@0U!z@4U!z@+U!z@q!#6]6]f]!#6]'UO2fZ!#6]L[!#6]o!{:+^!{:;e!{:&x!{:0!'eo$!{:%!&co'!{:eh!{:&gQ7;fW!{:9WQ7x!{:2W!{:&x!y^/W!{:0G!{:9Cp+02?!{:&cp!#O0%!#eQ$[!{:,Wp+027!{:GO!{:%K!{:1W!{:,3!{:&kp!#gn/!#O[$p+01C!{:Ce!{:+e!{:0W!{:4W!{:+W!{:k!z/l_!z/;f!z/&y!z/0TfPfL!z/&!'fR+!z/di!z/&hQ7;fX!z/9XQ7y!z/2X!z/&y!xS/X!z/0H!z/9Dp+02@!z/&dp+02<p!%gm+!z/+Xp!#~q$!z/EP!z/%L!z/1X!z/,4!z/&lp!#g3/hp!$R5'!z/Cf!z/+f!z/0X!z/4X!z/+X!z/i!#6;6afa!#6;'YO2f^!#6;L_!#6;f!{%+a!{%;h!{%&z!{%0VfRfN!{%&!&hc'!{%ek!{%&jQ7;fZ!{%9ZQ7z!{%2Z!{%&z!yM/Z!{%0J!{%9Fp+02B!{%&fp!#N<%!%6D&!{%+Zp+02:!{%GR!{%%N!{%1Z!{%,6!{%&np!#fu/jp!$Q<'!{%Ch!{%+h!{%0Z!{%4Z!{%+Z!{%c!yvcb!yv;i!yv&{!yv0WfSfO!yv&K!#=+,!yvbl!yv&kQ7;f[!yv9[Q7{!yv2!-RH$Q7{!xB/[!yv0K!yv9Gp+02C!yv&gp+02?p!%gl+!yv+[p!#}H$!yvES!yv%O!yv1[!yv,7!yv&op!#f7/kp!$Os'!yvCi!yv+i!yv0[!yv4[!yv+[!yva!#5q6ef!,PP&Ff]O2fb!#5qLc!#5q]!zp+d!zp;k!zp&|!zp0YfUfQ!zp&!&mW'!'>I$!zp_n!zp&mQ7;f]!zp9]Q7|!zp2!-ZJ$Q7|!y</]!zp0M!zp9Ip+02E!zp&ip!#MB%!%:b&!zp+]p+02=!zpGU!zp%Q!zp1]!zp,9!zp%21p!#eQ/mp!$Nz'!zpCk!zp+k!zp0]!zp4]!zp+]!zp[!yeZe!ye;l!ye&}!ye0ZfVfR!ye&N!#<Q/!ye`o!ye&nQ7;f^!ye9^Q7}!ye2^!ye&}!x1/^!ye0N!ye9Jp+02F!ye&jp+02!#bH+b!ye,!xw$>!yeGV!ye%R!ye1^!ye,:!ye&2p!#dh/np!$MV'!yeCl!ye+l!ye0^!ye4^!ye+^!yeY!#5O6ifi!#5O'aO2ff!#5OLg!#5OT!z_+g!z_;n!z_&~!z_0\fXfT!z_&!&rK'!'B=$!z_^61!z_%60Q7;f`!z_9`Q7~!z_2`!z_&~!y'/`!z_0P!z_9Lp+02H!z_&lp!#LE%!%7R&!z_+`p+02@!z_GX!z_%T!z_1`!z_,<!z_&4p!#d#-!#L=$Pp+01L!z_Cn!z_+n!z_0`!z_4`!z_+`!z_S!yTQh!yT;o!yT%80!yT0]fYfU!yT&Q!#;v0!yT_2!yT&1Q7;fa!yT9aQ80!yT2a!yT%80!wx/a!yT0Q!yT9Mp+02I!yT&mp+02Ep!%5c+!yT+ap!#yu$!yTEY!yT%U!yT1a!yT,=!yT&5p!#c;-!$d&$!$K3$!yTCo!yT+o!yT0a!yT4a!yT+a!yTQ!#5,6mfm!#5,'eO2fj!#5,Lk!#5,K!zN+j!zN:41!zN&!&E@0_f[fW!zN&!'pw&!#K:%!zN_4!zN&3Q7;fc!zN9cQ81!zN2c!zN&!&Ba/c!zN0S!zN9!#KR%!zN%op!#KH%!%4D&!zN+cp+02C!zNG[!zN%W!zN1c!zN,?!zN&7p!#bO-!#K@$Sp+01O!zNB41!zN'41!zN0c!zN4c!zN+c!zNK!yCHk!yC;2!yC&2!yC0`f\fX!yC&T!#;C0!yCR4!yC/5!yC&4Q7;fd!yC9dQ82!yC2d!yC&2!wg/d!yC0T!yC9Pp+02L!yC%20p+02Hp!%2U+!yC+dp!#wp$!yCE\!yC%X!yC1d!yC,@!yC&8p!#ac-24p!$He'!yCC2!yC+2!yC0d!yC4d!yC+d!yCI!#4c561fq!#4c'iO2fn!#4cLo!#4cB!z=+m!z=;!-%n%8!&ER/!':u$!z=&!'s;&!#J=%!z=R6!z=/7!z=&6Q7;ff!z=9fQ83!z=2f!z=&3!xa/f!z=0V!z=9Rp+02N!z=&2p!#JK%!%0p&!z=+fp+02F!z=G^!z=%Z!z=1f!z=,B!z=&:p!#`w-!#JC$!$Gc$!z=C4!z=+4!z=0f!z=4f!z=+f!z=C!y2?n!y2;5!y2&4!y20cf_f[!y2&W!#:h0!y2R7f3!y2,8!y2&7Q7;fg!y29gQ84!y22g!y2&4!wV/g!y20W!y29!#:k$!y2&3p+02Kp!%-c+!y2+gp!#ue$!y2E_!y2%[!y21g!y2,C!y2&;p!#`3-27p!$F9'!y2C5!y2+5!y20g!y24g!y2+g!y2A!#4A65fu!#4A'mO2fr!#4ALs!#4A9!z++p!z+;7!z+&5!z+0efaf]!z+&!'0s'!$l@%!z+Q9f5!z+,:!z+&9Q7;fi!z+9iQ85!z+2i!z+&5!xP/i!z+0Y!z+9Up+02Q!z+&5p!#IN&!%+~%!z++ip+02I!z+Ga!z+%]!z+1i!z+,E!z+&=p!#_G-!#IF$!$Dg$!z+C7!z++7!z+0i!z+4i!z++i!z+;!xy6q!xy;8!xy&6!xy0ffbf^!xy&Z!#:50!xyR:f6f2!xy';!xy&:Q7;fj!xy9jQ86!xy2j!xy&6!wE/j!xy0Z!xy9Vp+02R!xy&6p+02Np!%&n+!xy+jp!#sZ$!xyEb!xy%^!xy1j!xy,F!xy&>p!#^[-2:p!$C:'!xyC8!xy+8!xy0j!xy4j!xy+j!xy9!#3w69fy!#3w'qO2fv!#3wLw!#3w0!ys+s!ys;:!ys&7!ys0hfdf`!ys&\!'@?+fDf@!ysR<f8f4!ys'=!ys&<Q7;fl!ys9lQ87!ys2l!ys&7!x?/l!ys0\!ys9Xp+02T!ys&8p!#HQ&!%%-%!ys+lp+02L!ysGd!ys%`!ys1l!ys,H!ys&@p!#]o-!#HI$!$Ae$!ysC:!ys+:!ys0l!ys4l!ys+l!ys3!xh,t!xh;;!xh&8!xh0ifefa!xh&]!#9Z0!xhR!#qB$1!xh%>!xh&=Q7;fm!xh9mQ88!xh2m!xh&8!w4/m!xh0]!xh9Yp+02U!xh&9p+02Qp!$~s+!xh+mp!#qO$!xhEe!xh%a!xh1m!xh,I!xh&Ap!#]'-2=p!$@5'!xhC;!xh+;!xh0m!xh4m!xh+m!xf3!#3U4=f}!#3U'uO2fz!#3UL{!#3U-!sg$v!ye;=!ye$!yb0kfgfc!yb&_!'G'+fGfC!ybR!$#r$3!yb%@!yb&?Q7;fo!yb06vQ1!%i~:4>!{W&9!ts0lfhfd!ts&`!#5C0!tsR!+-j&!ts$A!ts&@Q7;fp!ts,!&8@%!yT%q!th&?!th&:!{e$S8;!{h,q!{h&:!z4/q!{h0a!{h9]!{m$!{h&=p!#BT&!{r$5!{h+!#xS$Q!{hGi!{h%e!{h1q!{h,M!{h&Ep!#zu%!|m%Ap!&I\'!{hC?!{h+?!{h0q!{h4q!{h+q!{f/S8<!{k9!tS$BO2S8=Q7ef~!{jLp+01@O:S8>!{p%!s+%i343ms1pB013!v'-pQ89!#4q1p!x/&9!vS/p!x/0`!x/9\p+02X!x/&<p+02Tp!$|S+!x/+0p!#pz$!x/Eh!x/%d!x/1p!x/,L!x/&!t@$!#]1'2!%h>$p+01\!x/C>!x/+>!x/0p!x/4p!x/+p!#4q2MQ8;Q8<!x518=!#40$!~<;@!#4-4nfjff!~9&!'}#&!#GM%!~9R!#~I%!~9%C!~9&BQ7;fr!#4-,2!ym$!y?'!'\,&fs!tp&A!tp$!y52t!y5%!sH%!'0c$!wc/t!y?0!'+582`!yD$!y?&@p!#A-&!yI$8!y?,4p!#bx$!y?El!y?%!&SW1t!y?,!'+D%!y:$!#ww$0!yN'!$ZA$!&S`B4!'+H'4B!y?0t!y?4t!y?+t!y=3!va%u!va/C!va4u!va0!&W'82ap+02!&W'%!#=X$Yp!$n$+!va+5p+02U!vaGm!va%!&NS1u!va,!&W:%!$1u$!#R\'!#>w$!$1r$!vaC!&WC'4!&WC0u!va4u!va+uO!#>i?!tL$F!#>l&!|y;D!|y5rfnfj!|y&f!|{1!|yR!+/V&!|y$!&T<%6FQ7;fv!|y/p!%:$$!#7kMD!#@Z,!yO%w!yO/E!yO4x!yO0h!yO9dp+02`!yO&!s'$\p!$d_+!yO+8p+02X!yOF20!yO%!&JU1x!yO,T!yO&!},$!#L=+!%M{$!}7$!yOCF!yO+F!yO0x!yO4x!yO+x!}01!td%y!v@0!&Mc82ep+02!&Mc%!#>Y$]p!$`_+!v@+9p!#[u$!v@E1!v@%!&E01y!v@,!&Mo%!|d%!#Im+!%I@$!|n$!v@C!&Mx'4!&Mx0y!v@4y!v@+y!|g?!tJ$J!|gCH!|g5vfrfn!|g&j!|i1!|gR!+&s&!|g$!&Jr%6JQ7;fz!|g3G!|gPH!|g-!wR%{!y-0k!y-9!x:$c!y-&Gp+02_p!$^S+!y-+;p+02[!y-G3!y-%!&BD1|!y-,!&BD%!|C%!#B&+!%?5$!|M$!y-C!&BM'4!&BM0|!y-4|!y-+|!|F5}!tb,!&;c%!ze%!#Ho+Mp!$B/&i!tbC!&;l'4!&;l0}!tb4}!tb+}!zh=!tH$N!zhCL!zh5zfvfr!zh&n!zj1!zhR!#cO%!zh%O!zh&NQ7;f~!zh3K!zhPL!zh3p+01!&/:+2!&7I%!#os$W!z<+Op!#op'!wSC!&/C'4!&/C/p+01A!wV3!s;'!wY$!s3%!y>+!t-;O!t-+O!t-3B!t-7B!t-/B!xb;Qp+01R!xbCP!xb5~fzfv!xb&r!xd1!xbR!#Hf%!xb%!&,;%6RQ7;p+01C!xe3O!xePP!xe-!vw;!%{/'4Q!vw3D!vw7E!vw/E!w}+!sJ0F!sJ/F!wA9Up+01V!wACT!wA4!v5$f~fz!wD&v!wF1!wDR!#C1%!wD%!%pJ%6V!wD&G!wD3S!wDPT!wD/!v>0H!v>/I!v>9Xp+01Y!v>CW!v>8Fp!&]L%!vA%yfu!+$0'af]!vAR!#d9%!vA%!%c3%6Y!vA&J!vA3VO5g03Gd!uF'!'1//+01K!zD9X!zD$S8?!s3$!zG,lo!'=r,67f6f2g03I6Q!sP&Q7?Q2`Q2!#~>%1!-x8'!s|$!%YN$S8@f!-H;$f0!s<$O2O2g03JH!sS%!sa$f1O2S8A!'+Y$1jO2O2S8BQ2|g03Jbf1O1!s2%L7Q2`f1O2!s5%MFQ2gf1!sv$NW!s2&!#4|%!'?g,4Z!'?g$8CeQ8C!'?d14o!/\O%!'?a~!'?aE4m!/G/,!s6$!'?^34o!/G&6!'4^O!s%+4VQ4WQ4X!/Ds0fQ4[O1S8DO2S8E!sB1iO2Q!/E+$Q4^O2!sh<8DO1S8FO2!s?'\!s]1!/EY&O3!'>D2!s+%!/Df%2!s624Q4d!/Dl&!sU/!sK3cQ1@f4O2S8GO4f4!/Ep,!s2-!'?KD!'7FV!'?\%qQ4xO3S8HQ4uQ7X!'7TG7XQ52!/A1+!/A3b!/?t't!/DP$8H!/B2gn!uV'!/EO&!/D0g!/C}%w!srh1Q!/Cm+:Q1cO1S8I!/Cu3!xMYw!x?U~!/C<3!'E?H!s+$8i354__x4pB0135Q!}v/!#6g$7[!';h'f!#CK%[Q!/B$$3Q1!'Eo&!/AQ$!/B$+!/Av'7!#>}$1[f5f6!sn%6!sI$O!/Ai>!'FO1!/Ao$pB1135f0Q1Jp+056fM!#8#$Lp+06Tp+06]p+06ep+06mO!/@E$!'=G~!'=GiQ8BeO3i362Hx!wL$!wf%mg03Oo!#;B,O3O8O<g03Q@!#?2+p+01KO3g03RKS8J!0&;2+01LQ2V!#?8/!%rs%8KO2S8L!#?9$!t-$7Q2tp+05_!/uX0!sk'p,2spQ!sX/p+05>Q6vQ1@Q8K!yI+!w\%0!y-$f0Q1aO!$+B&e!#;y/Y!#;y%MeQ8M!#;y2n!#;y~!#;yMl!#;y1l!#;y4n!#;yi!'Qo>dO4S8N!'Qm_7Xg03RfS8O!#4k,!'Ql$8P!#5oI!'R-,!#55\!#82$7XQ54O3S8Q!#5CG8QQ4uQ!tw+!#5C$!#5=L!#5+,?Q1@f1f2O3Q7!-f,$[f2Q1Pf3!|#&R!x^%8Rf4!#4U5!/O45ap!']?%lofKp+06`O!/Lg$!#4+~!#4+j!/L@$8L!#P1$WO6g03SM!#I;28!}h%!#I-%S8S!sG2!#Hl%aO4Q31O3S8T!#3B,1@g03T`S8UQ8Tf!-{`&>Q1MQ!#H_'!$`d$1Q8UQ3!'NR%!sJ'!#Id'!%l+$S8V!+/Y$Nf!u%$!/Ed$1Q4DO2f0!sZ+!wU%3!sO%3!t/34O2Q8J!t/3!%\|$S8W!';G$Nf5!s<$!t/+!#4m/_!#4m%XeQ8X!#4m154!#4m~!#4mL52!#4m052!#4m354!#4mMg03UnS8Yp+057!t%&!/%F&1!/E=$S8ZO1S8[!vG+58Q1PQ3aQ1ig03VOS8\!s<&!tE$!tT&!s5%S8]!/#I+g03VlS8^!sE'Q36Q4Sg03WSO2S8_!'bP%1iO2eS8!$n/%!uP%8]O2S8aQ1NQ8]!t7'6pg03X9S8bp+059!t?&ceQ8cQ8YQ!/m^&8d!uJ,4J!/P=1J!uB&4JQ8\!sY'O2Q4L!/L6,8eQ8^!sC%Q!tu+4JO2eO3S8fQ1MQ4MQ1NQ4L!sf&S8gQ6pQ8b!tT,heS8iQ8hf0Q4DQ4Cf8f0f1O2i371apB0137S8jQ4CQ7TpB1!s5$kQ7WQ7Qf3!sY&=!sY%!sT'l!sT$N!sT'mf>!'dl$8nQ7Kf6!s[&D!s[1oQ4CQ4G!s['pfE!s[&qQ4Ap-0Q!#Da/!#OeE!s%%8FO1O1S8rO1!#O,+!sI$8rO2S8s!#Oo>8s!s/'E!s~-gO1O2!#Ol5S8t!#Oo:!s+;cQ1@f8O2f8!#O7+S8u!/nD/8!s21!#P3/8!si&5O2O4S8vO4!#P{+!#Pb5!sU'7!sU%wf8Q8G!s}>6!sN%x!/oQ2!#>^C!s=8g03YMS8y!#=fU|Q8OQ51!#='&6S8z!#?%+!#>HA8O!#>H$g03Z1S8{!sw&!#@&%7O2O3!s3&5UO2S8|!/hn+8!#Pr`!tJ%!'l$&8I!#A:$}!#A:I!vG:!#AFW!tR%5O2S8~!#O`S!u$+O7O6!u+C!'g3]!vG'4p!vG$90!tE&g03ZT!se7f:O6S91!#Sna8!ys1!sra!v|$4y!#VJl8~!#VJs!+>B$bO1S92O1!#VO4!zNQ!tF@90!}o2!t3+!{Doy!#WsTw!{9-!#Wu+!#W}T!#Wu$i384__x!sF$38i394__x!sN$39i3:4__x!sV$3:i3;4__x!s^%;i3<4__!/0I$3<!#;'>8ZQ6o!#>5%9!/`A%f1!#A#'f8O2S94f6!/A/-!#KG%!$OH%1[f4!#E}'f8!#@8$!sy&!#@_'f7O2S95f;O!#mE$@f9!#BK$96Q1[f7Q1_f5!#Z+-]!tH%7!#Y|%:O2S98!sa&<!/ju$!u-,9!#G''f9!sk$f:!t^%:f9!t^0!s+\!#Zh7!s+$!s2%9!s+$:!s+$;!s+$<f0Q6>Q!#DZ$G!#EA%a!#D[%!s6'A!/vH']!s=$f?fWfYp+03mp+06jp+072p+076p+07>p+07CO!#MW$!#NY,33i3=2zh!s2$!#NM-=!s8-!#Nw,3=!#JV15=!vT%!/lI$fS!s9$!#JS$ei3>2H!'|X$>i3?2H!#O>$!#OP$k!s+$l!s+$!/x9$i!t5,!#P-~!#P-M6pO4i3@2_H!{t$@i3A3Hxq!s3$Af1f0O2n20!/I_&12!s/&Q8U!#rg8[!#z,'[!#P\&9:f1O2e!sy%i3B2!t,&Bg03[8Q8SQ8TO2ef7O6f3f2O>Q8J!0Zr$p+05:!s4$bQ2rp+056!s4$dQ2q!#Lm$8J!0Y7%+04np+04mO4!s$'Q!0cuk!#_N&!#_6/@g03\EQ1y!v#9!&GK'4!&GK&S9;Q31!#S?'Mf8f4g03]!+bU$\Q2|Q2~Q1[!ve%!0UX$pB0121Q2\g03^;S9<Q9:Q30Q1_Q2}!sJ%3!sJ+!0cP'!sq0\!sq&Q9<!tx9!&9N$S9=!s3$!t{&!0W5+1O3S9>!t@$_!s9,Q9>!#5K+f0!tF,!0X8,!t7+!y^$4S9!#xb&O2!tj&_!t5+Q9?!/o&$!xA$|!#hB%2Q1_!#hg+!t|$!&'I$S9@!sk+`!sF&!#To1`!#To$9AeQ9A!#To25!#To~!#ToM3!#To13!#To45!#b^N!#Tj$!#St$Q!#TT-9!#:S'!#6s%9!#TO0!#S6%9B!#:i,!#TJ$9!sZ$!#T-/9BO2Q1NQ9B!#T'+Q!#S~$:!sn&CeQ9CQ8dQ8eQ8fQ8gQ!#RM,8jQ!#R'08lQ8mQ!#Q_,8oQ8pQ!#Q;C8t!#d}7!#O^98u!#wt/!#OH08x!0>y,8vf8Q8w!#3N%!#N5WQ!#MBJ8P!#MB'Q!#M=2:!1<x$!#MB+1TO2S9D!#MBLg03_OS9E!#CfT7X!#J=+72O2S9F!#CqG8P!#w3/S9G!#FcD!#L,c:!#L,'!#zF'!#Khc9D!#Khl9FQ!+>S'8P!#}u$9I!#Kvl!wb-!#Kvj:Q!#Kn~!#Kn$H!#Kn:!zoW!$$B+v!z~'w!#[v$uQ!w2,9G!#|8-!#K?X!#K7$!#K/$!#K#$!#Jw$!#JoD!#Jc'3Q1PQ94f7!#6n,2|Q1[f2!+-/$[f3f!/n1'95f:O2Q!#J,,6!#J,&97Q98Q99!#;{+8Q1_f9!#K2%1_f:!#JX+f:!s=%!#IZ~!#IZ8!+Kw$!#9c%H!#IW2!s;$fYfZf?fXp+03np+06kp+073p+077p+07?p+07DO!#G-$!#IW/p!#IQL!vD+PQ1_fOfP!#?A+5>!vG,!s5$!sC%e!s`$!s~$!#IN~!#INu!#Cx59!#AQ$!#Ck2!#C0+2f1O4S9JO3S9K!#C{-Q9JO3Q9KO2O3ei3C3Hxy!{V$Ci3D1!s1%D!|3$m!#JU,12j01012112e1!#Iz%7Q31!#J?$6g03`3Q9;Q31O2eO8g03aGQ1y!#GN/O4g03bX!#IB0!$Ra'!#IG&!,6^O!,-w64H!si$4H!sj$!$%U$!$%Z,N!/~9%!0+`'3cjg03d!0@d9!+kd$eW!sD9g03f!/vM9O2g03h;!$UB7!0Du%!0DV$p!/~y%8O3f0OHQ!0-<~!0-</!v'&Q2UOBp+05Z!$,#4O!$+|$7?Q8Vf:f6g03iRS9L!,4F%!%Dt/!#5q$!11o7f2!sn$!yf$7!$,E$8WO2O2i3E2lo!yd$EO2i3F2!/ak$3FO2i3G1O!s3$GQ2VQ9L!t:I!$/%&!t;/!#K8$^!~u&!#pC%E!s-&Fp,2tp!t-$!s}F!$PE$!t$+9=!sv,!#|K$8JQ2W!#zw&Q8VO2p+05A!#LA/\!#LA%MeQ9!$/y251!$/y~!$/yMo!#LA04o!#LA41!#LAN!$/y47ZQ!+Wi%58!#95&6c!+Wi&pB!$&s~!$&sf!#WI':!1F8+!yJ,!|U7O7g03il!$P--^p+01_O2!~w%!}N&Pp+06`p+06_p!&x~&!&8|$p!,H[%w!,Mr'!,r%&S!$Ov6!$Os52rap+01\g03kJ!tP,p+06\O3g03l^!s<1[O3f5fKf3f4f0f1!#4f+!#4t$4Hrokp+06Yg03n!0HV9p+06ZQ36Q4`Q2fO1Q2gO2!0s1%1n!s1%6Vg03oQ!#ZW+!yq$,3HbNQ!1#C'3T!#`^$g040_!sQ/S9NQ1_!1$:$!1$T&O2Q9NO2S9Of0Q3S!si$QQ3RQ3TQ9O!#XB'!s:+!}Z/f!}Z&PeQ9P!}Z3;!#Vu~!#VuM9!#Vu19!}Z5;!}Za!#Fp'!$:U2!$:Ea!#Pl$!#n4,!#SiF!$M,%!#J8,8P!#J8&!#nR+!$8~X[f2!$4>$[!+ec%_f2f3O2O!s=$!#Ge:f0!1/J-Q9NfMO!t<%!+\2~!+\2jB!#gP$H4Hcr!#pT$Hi3I4Hcr0!s4$I!#g_<!v^$i!sF?212i!}t6!16:%k!{h&2S9Q!s7-LO2S9RO2S9S!}i%!}L2b!}L&TeQ9Tg0420Q9S!#J$$Q3;!0}A09U!s<1!1##$9VO2!1%Z89QQ9U!1%ZJ!19|%B!t>%!13>/ZOBQ9RQ9V!srX!13c0[OBO<Q39!u~$VQ3\f1O4!s0$!#4?08!#4?~!#4?M6!#4?16!#4?$8a!#4,~!#4,U!#^S$!$G75!#W?G7X!#3z%!s7'8P!#`X-!#4,X1f!#xd&P!s2'Pf1f!+h|3!#4,0!yD0!zC-;fK!#47~!#47ji3J4Hlv0!t6$J!u$&Oi3K4Hlv!#4A$K!#4U$!#3qBg042!$|H'!,Ta%`Q2VO4Odi3L3F!0n$$3Li3M4Hgf!s4%Mi3N4KEEP!s4$Ni3O5Henv!sC%Oi3P4ART!s4%Pi3Q3HA!tc%Qi3R3MI!s3%Ri3S3WM!s3%S!tw21!#622i3T3MU!sS%T!sSEU3ZP!sS%U!sSEV3G!,V>$3V!sS'11!sS;W4STK!sT%W!t%+!sT<X3FR!sS%X!sSCfw!+nQ+!tU2!#983!s+$o!sx2!sL$12m!sL1p!sLHq!sLHr!sLHs!sLHt!sLHu!sLHv!sLHw!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLCi3Y2m!zP%Y!sRC!sF'1!#@V9!sl$4!sl?212gi3Z4HA!,^v$3Zi3[2c!tN%[OCi3\3HAppB213\!s+%i3]3mo!#51$]i3^3INA!s3$^i3_3Hzs!s3$_i3`4Hrng!sp$`i3a5Hdisj!s5$a!ta+!u/:i3b2Hz!sR$b!u57!sR1c4Hmem!sT$c!sTEd7Hfield!,:D$d!sWC!sL$_!s}Ee5Hhead!sU$e!w_+!s{>2S!yGHT!sLHU!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLA3@i3f3Ok!$?^$f!sS7!s/%!sy%i3g3Ok!#t0$g!sSEh3Ok!$qs$h!sSEi3Ok3!sS$i!sSEj3Ok!#cG$j!sSEk3Ok!#5I$k!sS?!,nF&3@i3l4Hgok!s4$l!sZ+!#CJ737i3m3H!sS&mi3n4Hrel!s4$n!su%!sg2!#?`4!tc@3Mi3o4Hgf!s4%o!tq'p4Hm!tD&p!uzEq3Hz!uz%q!sSEr3Hz!y5%r!sSEs4Herr!sT$s!sTEt4Hfd!v6%t!sTEu5Hwant!sU$u!sUEv5Hsiz!#rF$v!sUEw3Hhv!sS$w!sSEx4H!0Pb%3x!sTEy4Eai!u]%y!sTEz4Edi!va%z!sTE{4E!0R,%3{!yQB7i3|4ESP!#J&$|i3}3ES!#JT$}i3~3!18n%3~i405Hsse!s5$40i412MI!s2$1i423_!,x:$42i433_!#H{$43!|#?!ty$443_H!s3$44!uNCp!|91!ut;453ST!sy%5!usA2ii464HbdE!sT$6i474Hcf!s4%7!u2E84Hcl!sT%8!sTE96Hlive!sV%9!u=E:4Htp!sT%:!sTE;6HenvE!un%;!unE<3Lc!y8$4<i4=5Lc!xH$014=!u@E>6Labov!|T$4>!sVE?5Lmo!0Y'$4?!sUE@6Ltrans!sV$@!sVEA5Lrefl!sU$A!sUEB4Lloc!sT$B!sTEC4Lpo!v8%C!sTED5Lpush!sU$D!w{EE4Low!~b$4E!sTEF5Lperm!sU$F!sUEG5Ls!xC'G!sUEH4Lstk!sT$H!sTEI3Lm!}G$4I!z&EJ3LRT!sS$Ji4K3LOW!s3$K!vnEL5USP16!sU$L!sUEM4USPH!sT$M!u:EN4LO9!t&%N!sTEO3LOS!sS$O!sS'!#IS:i4P3HA!xt%P!t$EQ3HA!s3$4Q!vjER2HA!sR$Ri4S3Hnz!s3$Si4T3Hf!{<%Ti4U3H!,_k$4Ui4V3Hfd!s3$Vi4W2cf!s2$Wi4X3PM!sY%Xi4Y2!se&Yi4Z1F!s1$Zi4[2t!vA%[i4\2t5!s2$\i4]2t4!s2$]i4^2t3!s2$^i4_2a7!s2$_i4`2a!sb%`i4a2a!sb%ai4b2a!sb%bi4c2a!sb%ci4d2a!#9;$di4e2a!#9:$ei4f2t!s>%fi4g2t!s>%gi4h2t!vV%ho").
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
  ltac2:(KReplay.run1z (kr_t_PGzlookOkA ()) [] "#Jvkp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4p'5p'6p'7g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig002;Q!tA$2gS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g003LS1?p-0pB1000g004BS1@g0057S1Af1O1g006HS1Bf2!s2$7YS1Cf4!s2$;]S1Dp,2RTp,2Σf4g009:S1Eg00<iS1Fg00>0S1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00?@S1HQ19p,4addrg00?fp,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g00A3S1Lp,2mEOSO2f3O5g00B@g00C`S1Mg00D;S1Ng00;?S1OQ!tV%PQ1MQ!s<$DWS1QQ1Jg00E4S1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg00ERS1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$EoS1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g00FKS1dg00FhS1e!yw$2spO2S1f!v07!wa,gO1S1hO1S1iO1S1jO1S1kO1S1lO2S1mO2S1n!t8%Q1QQ!st&!~#$oO2g00GRS1!t6$q!sL$Eg009TS1rg00HdS1s!sY$oO2Q1OO3S1t!sr'dg00IDS1u!|k,O2S1vg00JRS1wO2!u`+x!tK%!u`'KcS1yO2S1zQ!tn%{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2!tB$PQ22g00M3S23g00NAS24g00ONS25p,5nstepg00P[S26p,2Stg00QmS27g00RM!}Z3O3S28Q1rO2S29g00SZg00ThS2:!sb$O1!~354gopsp,5gfuel!~B$7S2!~&$Eg00V1S2<f6O:f0!tz%!u'$_Q21Q23Q24Q!tt,Q!to&Q29Q!sg&Q2<f:!sb%!sY$1MQ1cQ20!sbK>!sb%!sY$1MQ1nQ1~!sbKB!sb%!sY$1MQ1qQ1}!sbKF!sb%!sY$1MQ1tQ1|!sbKJ!sb%!sY$1MQ1xQ1{!sbKN!sb%xQ1{g0447!zz%Q1rg01j9!w|,g01kE!#7F92=O3!{<%2>!sf$MQ1NQ1Og021B!sZ;?O2Q1NQ2?Q1XQ!#5<%2Q1TO1S2@O1S2AO2S2BO2S2CO2S2D!|d'29h!z<-2g02;5!s7,Q2=O3g02<?!sK/O3S2E!}#&2?!#5pB!#4`5S2FO1S2GO2S2Hg02GU!uN;IO2S2JO2S2KO2S2L!}'%2>Q2L!wZKS!wZ$!sY%1MQ2DQ2K!sbKW!sb%!sY$1MQ2EQ2J!sbK[!sb%!sY$1MQ2HQ2I!sbK_!sb%HQ2Ip,5Hlawsg00WMQ24!sU$!vM+Cl!#>0%p,3envp,5framep,6clientO8!#:b$X_!sa83envO5S2M!sL%Z4!sL@N!sL%[E!tR@O5S2O!sP%\\!ss:4S2P!sI%]n!uJKO7S2Q!s[%_E!s[CO6S2R!sS%`W!uK@S!sL%ah!sL<!tO+6S2T!sT%cA!sQ&!sK$!sE&3S2U!sE%dY!sE9V!sE%f2!sE9W!sE%gJ!sE9X!sE%hc!vMB!xi'6S2Yg00j;!uPD!sZ,7S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2f!{GKd!{G%MQ2f!|'$NQ2e!sbKh!sb%!sY$1MQ2OQ2d!sbKl!sb%!sY$1MQ2PQ2c!sbKp!sb%!sY$1MQ2QQ2b!sbKt!sb%!sY$1MQ2RQ2a!sbKx!sb%!sY$1MQ2SQ2`!sbK|!sb%!sY$1MQ2TQ2_!sbJp+01A!se%!s\$1MQ2UQ2^!seNE!se%!s\$1MQ2VQ2]!seNI!se%!s\$1MQ2WQ2\!seNM!se%!s\$1MQ2XQ2[!seNQ!se%!s\$1MQ2YQ2Z!seNU!se%YQ2Zp,5HenvEg00kUS2g!}vB7cl_livep,9cl_!}W$s!#FL+p,1c!t6$p,2mEg00lh!#<'47dblocksp,7i!s0%g00n9S2hQ28p,1gO2S2iO6S2jp!#Pj%tp!#G?$@Q1M!tX'!t8/Q!sQ57S2kQ!#@p%:!s>$Q1HQ19g00n[!#>e$l!#4b$omS2mQ27!tx%!#F^%nQ2ng010NS2oQ27Q1!s?'pg010eS2q!s9%!#R2'11ES2r!sj+f0O3O1S2sg011bS2t!s@0S2uO4S2vg012?S2w!#J-/2xO3i202pnpB0120S2yQ2jO3S2z!u#$13NS2{Q2p!wT/1cO1Q2xO3S2|!y$${!u+%g013gS2}O2S2~!w{11cO1g014FS30!tO031O3S32g015WS33g0161S34Q2pQ2xO2S35g016QS36Q!s<$!tV3O2S37!sA$nQ2jO2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>!zxNZ!zx%kQ3>!u]$lQ3=!seN^!se%!s\$1MQ2zQ3<!seNb!se%!s\$1MQ2|Q3;!seNf!se%!s\$1MQ32Q3:!seNj!se$!s\$p,6HcallEg016hS3?!}:/2mE!{t'loO5!yK%87S3@!#<[$!sE$loQ1fO4S3AQ!#Jg%!#QZ$zQ1fO2S3BQ!#LF%tO2S3CO2S3DO2S3E!u#No!u#%AQ3!#H`$xQ3D!seM23!se$!s\%1MQ3BQ3C!seN7!tL%!s\$!uB'!seN;!tL%qQ1tp+01H!#3xBfRO8g019AS3F!w-'O2p,4Hstk!v|'QQ1lQ1yO2p,8stack_ofg01ClS3G!|G%H!sQ/!sL1G`S3IO1!sc0Q!s^'J!s^19c!s_,45ZS3K!s_;L!s\-;init2_!sJ$!sT9MO2S3NO2S3O!#L]$3HQ3O!vuN!#=L$!s\%1MQ3JQ3N!seN!#=L$!s\%1MQ3LQ3M!seN!#=L$!s\$p,4Hres!sl$3p,5f!u^%IO1!s3,!uk&P!vz'Op,5cr!sN'O2S3Q!w=-Qg01I3S3R!#RC,!s%_8O!#^M63S!s=7O1S3TO1S3UO2S3Vg01IPS3Wg01J]S3X!t{%Y!u52!s5,!u_&ZQ33Q36g01L6S3[Q!s%$g01LUS3\!t3%]O1S3^p,5lv!u~/_!s8,!sr&`O2S3aO2S3bO2S3c!w/$PQ3b!wuN!#WY$!s\$p,3Hb!xb$!wR,3crAO2S3dQ1`!s4%!s+$LO2S3eO2S3f!xI$3lvA!s+$!s?$gO2S3h!t\$fQ3g!t\N!#T[$3f!sb$dQ3e!seQWO:!#kU$f0!se+!uL$Z!yZ,3Y!uL'!u@,i!w[%Q3^!uA%O2S3j!uF,kO2S3l!tb$iQ3k!t_N\!uF%iQ3kg02oTS3mQ1rQ3WQ3XO1Q1r!{?+Q3Vf0!tb&!tj-i211zpB0121f1Q3Ug0471O6!s]/Q!zO%n!sa3g048IQ2mQ2pQ2p!uw&2t!#B3$f0O3S3o!#d;&3pg01:MS3q!t$'Jg02HfS3rO2S3sQ2r!s^/tO2Q1`Q3oQ1JO2O2O2S3ui222iv!tz$2S3vg01:gS3w!#Et&!#CK%31e!#F-Fp,1gO6S3xO3S3yO3p,4HAlo!tD$s!u+&Q1f!#B]$<2Q1:!#ER$f0O2S3zp,2spg01<N!s0$O1O4!#E}'spQ3zO3g01=iS3{Q1Qf1g01?=S3|Q1kO1S3}O2S3~g01?[S40!up$fO2S41!#`\$f1Q1fO3S42eQ42g01@5S43Q3k!v['R!#j%,44g01@\S45!yr&1O2S46Q!s6&L!s6%7g01A<S48Q2}!y8$3Q45Q1`g01AaS49Q3jQ46g01BCS4:Q2}!s%&1!w^&g01BiS4;Q45!s%&1Qg01CIS4<Q3^Q44Q!u?%44O2S4=!tZ%Q!tc,!sE'!tt0>OB!ts%!t|-!sO1!u5&?O<S4@f6O4Q47Q43Q3PQ1`!sK$!#8D,O1S4A!s;0G!s;%BO2S4CQ!ut4Q49!sg0Q4A!tM'!{O$!sm-Q4B!sA'!st$DO<S4EfFO4Q4C!t`$:!t`%Q35O1S4FQ1Q!s4$7O1S4G!s1$8O1S4HO2S4IO2S4J!t_8Q35Q4F!t:'FO2S4KQ39Q4IQ!w_7Q!wZ1Q4<Q37Q4G!sg'GO2S4LQ38Q4H!s:'!tQ$MOBO<S4NfjO4Q4J!u9$!#42&47O2S4Og01FQS4P!#4E%!s?$g01G:S4Q!s:$iQ40p-0Q3iO2Q1E!s1%Q3iO3eO3Q4@O6!#5t$O4S4RQ4O!t3$!#5`$4Q2~Q3!xK$S!#=D24Tg01E?S4U!~f%!vh%4SO1S4V!wF&W!s9$U!sV%X!vh94TQ4W!vTK4SQ4V!v@'VO2S4Y!xo5DOBQ4U!tI'!zi+!tW+ZO<p,4HfkEO4S4[Q4X!ui$!#:J&!zq&!{x'!{I0\O2S4]Q4P!#:s%3fQ4\Q4Q!s5$f!w/'f!w/,fQ3f!w/&!{>8!}74>!|z6?O<!wk&NO4S4^Q4]!u$$cQ1MQ4C!u-$Q!s+$Z!wP'4!|p%!#>{,1S4_O2S4`!s@0!}2&aO2S4bO2S4cO2S4dO2S4e!u]$PQ3b!|K$dQ4E!s8$QQ3aQ3QQ4c!uo$!s%$!uo&Q!uo,QQ3Q!uo&PQ3ZQ3`Q3ZQ4b!sZ$Z!s2$!sZ%Z!sZ,ZQ3Z!vK=Q3_Q4`!|nL!#5E$=!u{0Q4_!x}'_O2OB!u~0Q4a!sC'aO2O<O6O6O6!#F=%O4S4fQ4eg01M4S4g!#3-%h!w6$O!}d&iQ4g!w|+!s?&!yU0j!sG$!wB2k!sQ'!wK$lQ4g!|T&m!s?'!{O$n!sb%!#620o!sI'!|}$p!tN'A!tN3!#7q%q!tN0!y+&r!sQ'!y5$s!tN$U!sg-!|F+tQ4g!#67%u!sD'FO2S4v!ti0!s}&w!sI'AO2S4x!sb$7O1S4y!s?'GO2S4zg01MYS4{Q1YQ1]O2S4|!#uB$Q1YO2S4}!sU&1]!#u5$1OQ1^O2!#Ci$S4~!s/&50!sN'YO2S51g01NAS52g01N]S53!t,%f1O3pB0000i232HapB0123S54Q51Q52!si'^O2S55!t$%pB1!sI$6g01OAS57Q1JQ1RQ15O1S58O2S59!s^'JO2S5:!s4&58O!sw+sQ1J!s7$S5;O2S5<!t&+!u2$=Q57fG!$$Z%`Q1OfG!sb,oO2S5>!sp+fI!s9$!ux'!s+%Q!v^&RQ18O1S5?O2S5@Q!v[+5?!v[,XQ1Y!s7$S5A!vf+5B!s/'C!v%&!vQ%5?!vQ,!vK'D!vK0!sk,!vH'E!t\&2AO2S5F!tT,2A!tT+2B!tI,G!s/'H!tI02A!tI5I!tI02BO2S5J!tL1Kf1Q40g01P2S5Lg01PXS5M!y0'O2Q4}eS5NO1S5OQ5Gf4Q!s3%PQ5Bf9!s3&QQ4~Q!#B5,Q9S5Rg01QYS5Sg01RES5Tg01S1S5U!sI%SZS5VQ1rQ3[Q3^O1S5WO2S5XQ!sG$Q!sB&]O2S5Y!s4'\O2S5ZO3S5[O3g01TCS5\O2g01ToS5]Q5SO1!s?$UOS5^!s5$g01UoS5_!sz$!s+3g01VMS5`Q1rO1f3g01VkS5aQ1rf3O2S5bO4f3Q!sF&!s2%!sc%!sX'Q!sS%2O2S5cO4O4f1!sU,g01WIS5d!s5$g01WgS5eg01XKS5f!s;'Y6S5gg01YUS5hQ5hg01Z5S5ig01ZUS5jQ!sQ&Q5gQ!sG$Q!sB$[9S5k!u8%[dS5l!s1%\GS5m!wK$2Q1SO1S5nO2S5og01\jS5p!sA$RQ3!sA$qO2S5r!vM$]MS5sg01^4S5t!uW$!sl%!u{$uQ!s_&lO2S5vO3S5w!uS$^WS5xO7g01_7S5yQ5hO1Q5e!u$7Q!u?9Q!u:$Q!u5$Q!t7,!}x$zO3S5{Q5s!s<'!#W_`3TO1!s$KS5|O2S5}O4Q5xO7Q!uR`!u3%bO2S5~!uD$o!s}nOO2S60g01_YS61!w}'iO2!t22g01`@S62!t7U60!u'$!wh13}O2S63O3S64!t8+!sl@4Q6!tS$dS65!u6-YO2S66Q19O3S67!sq&O7O8!s$%g01aG!s},iO2S6!s;$if0f2!#4e$b[S69g01c;S6:O2Q1EQ!s6%[f0f2O2Q6:O3dg01dG!vQ%f1O3O4S6;i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9S6<Q!#BI'1`Q1Qf1Q!|~$6=Q1df0!|Z$!#I}&f1!#:g$5|!s8&bf3O2S6>!#8I$f5O2!#\J'Q1Qf4!wE&!#:A%6?Q5A!#:~2!s+2127!s+$8!s+$9S6@f0Q1J!#gF$Pp+02bp+02kp+033p+03;O7i2:7__arith!uv$:i2;8__sat104!s8$;i2<!s8'0!s8$<i2=7!s8$98!s7$=i2>!s7&7!s7$>!s='?!s=&9!s7$?!se'@!sw'1!s8$@i2A!s8'2!s8$Ai2B!s8'3!s8$B!t['C5cstr!sw%Ci2D!s5$!tV%Di2E!s5$!tT%Ei2F!s5$6!s5$Fi2G!s5$5!s5$Gi2H!s5$!u]%Hi2I!s5$!t=%Ii2J!s5$!t^%Ji2K!s5$!u#%Ki2L!s5$!v/%Li2M4cstr!s4$Mi2N5Hres!sC%Ni2O4HbN!s4%Oi2P5HfkE!s5%Pi2Q4HbZ!s4%Qi2R5Hbd!sC&Ri2S4Hfk!s4%Si2T4Hlv!s4%Ti2U7heq_us!{-%U!yT,3~!yJ%3~!yJ&e!|?%1rQ1eQ19!#[U$!sM$O2Q3~O3Q2mQ2nQ2yQ1EQ5^Q2nO1S6Af1Q2jO3Q2oQ2pQ!#yk&Q1JQ1VO4S6B!#xB$6C!zA%fq!}M$AQ5]!sh&D!#y1$6EQ6EQ3mQ6AQ6D!sH$^Q2np-0f0Q52g0300S6Fi2V1ln10112V0002!s%$!s#$i2W1e!}+$Wg030MS6GQ2jf0O6Q6Fg030iS6HQ6Cf0O2i2X2H!vC%Xi2Y1H!s^$Yf0O!~2%YQ2nQ6A!uK2!#_k%Q!#|3-1O3O1S6IQ!#|--1O3S6JO4!uq&K!vY+!s@%L!uy'RQ2nf3f2O3!vb%!s=/4f3!s=&g031HS6M!v8$A!v8+Q6Af0f5f0i2Z1p!v1212Z12V!v+%!sw&5f4!sw$!v0$!t8$f4Q3xO3Q!t%%!uh%!t%%2nf0f7f1!s|E6f5!s|%1!s|%2nf6Q2q!v&+Q1IQ3rO4S6N!uW%2nf7Q6NO3f0!s5&8!s5$g0333S6O!tV$NQ2n!tr&9!tr$S6PQ!vf/;O3Q!yi$12X!s+$Y!#58&012Z!sa&8!sa$f0Q6PQ6OQ6AQ3x!xDH!t_$O1!xB/!s9%!x@'QQ6L!tN4012VQ6Q!|6,!tL$1i2[2H!#8k$[i2\2H!yy%\f:f0O!#3|$[!s8$Xf9!s8+X!zO/2!s00!sd&0f2!#I[%12\!sf%!sZ%!tW%i2]1x!s1$]f3f2f1f0O4n2002!x>%0102014112]!s7&00Q6A!vX&0!zN%!}k'!uR&2jO1f0Q4!sO$2jO2!ta'Q6Cg049oS6RQ2?Q!#ff'3!#ff$6SeQ6SQ!#fa$47Q4@f8!#cp-4CQ4EfH!#bI-4JQ4Nfl!#`I%!#_B$!#\]$!#Za$fQ4eQ4hQ!#V704jQ4kQ4lQ4mQ4nQ4oQ!#U/04qQ4rQ!#TW,4tQ4uQ4vQ4wQ4xQ4yQ4zQ4|Q50Q54Q56Q59Q!#Pq$I!#Pq-IO2Q!#Pf-K!#Pf65FQ5HQ5IQ5KQ!#MF$6!#M9$6T!#M9%!#Km%Q!#Kf%!#J`%1O2S6UQ!#JK%!#DAXu!#GS+2G!#D1'S6V!#E@+!sfK!#H;$2FO1O1S6WO2S6X!#B|&8Q68Q6;!xs$!#;h$!#;}$6!yG$!$3Y$`f0!tR$S6YQ1`f1Q6W!#RT/7f0Q2?p+02QO!#<6$:!s+$A!s+$=!s+$>!s2-!#>^%!s+$@!sP-C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#;r'3WQ2?O1S6ZQ3UO3Q6RQ3!{j$!#FN$[!{r,4!{r&\eQ6\!{r09!{r5I!{r5m!{r~!{rRJ!{r/J!{r2L!{rHQ!{k+!s%+5RQ5Sg04;GS6]Q5ZQ5T!#UW&Z!#UL&[Q5WO1S6^O2S6_O3Q5\O2O2!|X'O3!|Z,!#U=8Q5bf4!#Tu,!s22!sO/!#U/%4!}M&4O2S6`O4S6af4Q!#U94S6b!}jC!}5/!~4W!#O9$6O2S6c!}W$!#TO$oQ5vO3S6d!~E+e!t6a~Q5sQ6c!su+f!su`60Q!#QF+!$c'$gO1S6!s'$h!#4K,i!#4KGg03Z1S6j!tx$uQ66O3S6k!u$$!#4F+!s$%!#4L@!s+$8!s+$9i2^4__x4!s4$^Q!zU/!#4e$3Q1df2!#XG$6!s'$!#h1$b!y-%n!#N_%!wb$!#|T$Rf4!~c$!#5F0!#NOC!s+$^!#NR-!#5t%Rp+02o!#NU,!#L=$!#6'~!#6'u6[O1S6pQ3U!#Cx$QS6qp+02hO1Q1?g034GS6r!$>%,+02j!se$FQ!$qD8p+03:p+039p+038p!$qM'Q1Kp+037p+036p+035p+034!v`+2p+031p!$q'Up+030!wU'2np+02mp+02lp+02kQ!$q8,S6sp+02ip+02eO6Q!$s{-g035VS6t!uY%!u}%iO1O2Q!s[&O5Q3m!$&R'1:!sd0Q!s_%lf2!v}&!v>+f0!v;1<!yE$!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2_2sp!}0$_f0!$,]%7O2S6uf6!vR2!ul&kf1!ul3Q6u!um1!uh&!u[$!um3!uh>!u4$!umZ!y/=!um3jO5g04<3p,1gp!$4^,kp,4Hsz0!#>u+8!#>u%veQ6v!#>u/=!#>u4M!#>u4q!#>u~!#>uPN!#>u-N!#>u1P!#>uMp-0Q!#Ge5!#G[D!#c|Y61Q5u!#:E'wg03ZTS6x!s[7f3O6O7S6y!#:j'6w!#:#Bi2`4__p!#O}$`!uS&1!$n5%f0O2S6z!{W%!s7$1O2S6{!#963`f0Q2C!#8{%^O!#]8$!#8l~!#8lig036`S6|!~C'AF!$=m&p,5Hnobsp,2Stg01dfS6}!#T?$O1g04=OS6~Q!$wABQ2?O6S7!~^$EQ!sg,!$>p$1@!$?4<!sR,Q!t6G6[O6S71f1!t36g04>\S72p,1gf5f2f1Q2<f0O6i2a2c!#Us$ai2b2s!s2%bi2c2po!s2$cf0O:i2d2c!y8%di2e2s!s2%ei2f2pi!s2$fS73!#;z'lf!#5v2!#6V$8O2!#8l~!#8lmQ1Fg02=LS74Q1:Q6}!%1z&5O1O1S75O1!{j%S76Q76Q!sM%1:!s/~!s/>1!$_m$Ff?g0381S77g039;S78!$_z&4@6S79O2S7!$Aa%Q1QfH!#l/$7;!w]/!%2+$Q1K!sN+!$%n&!#ts';!$%z$7<O1S7=!#tY%7>O2S7?O2S7@!sa&2!s4$A!%2D-f4!s}=!su$BO1S7C!sz$2S7DO2S7E!xT,!sc:Z!#v/%2S7FO2S7G!um'3:ES7HO2S7I!sa+g03;NS7JQ7DQ44O2Q7HO2O2S7K!yK,!t6,7JQ7F!sN1L!%4k%!#]o&Op+03>!w0+AFS7MO2S7Np+03=Q5yQ1:O1S7Of>g03=?S7PQ24O1O7O3Q1Mg02b9S7QQ24f>Q7;g03>S!{t,!{NS2raO<S7RO4Q1MQ3@!s}$!$\~$7;!s;%!t:'1Jg02cGS7Sg01m^g01nk!#3f41gO4S7TO1S7Up,3nxtg02M6Q!s9%Vg02OT!s\;Wg022O!sD;X!#d'35^Q1rO1g02`l!s\;YO3O1S7ZQ1OQ2?p,3inpp,4outpg01hj!s^;[p,3howp,5startp,3eofp,4pastg02S<!s_;\g02TJ!sD;]p,3rstp,4skipg02X6!sQ;^g023Z!sD;_g02d!vh6!$m5%1gO5S7`g02eb!si7!u@$d0O5S7a!s2%1OHS7bO4S7c!xd/7?g02h@p,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S7dO4S7e!zh$3?fS7fQ5R!#p|0dfHQ1lO2fHO4Q5]Q2pO1S7gO3p,2mEf>!{N&3A2S7!$|Y%!s=&3F!tc$O2S7iO2S7j!$P_$!s$%i2g3t6'pB012gO2i2h3t5!s5%hO2i2i3t4!s5%iO2i2j3t3!s5%jO2i2k3a7!s5%kO2i2l3a!sq&lO2i2m3a!sq&mO2i2n3a!sq&nO2i2o3a!sq&oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!sD&rO2i2s3t!sD&sO2i2t3t0!s5%tO2i2u2m!s4%uO2i2v3ms!s5%v!#HO$+02if0Q1F!#<-79!#<-2=!#<3,!#<-2:!#<3A!#<-Y3!#<3;!#<-+f0O3Q3m!u75:!u73>!u<-!u73;!u<B!u7Z4!u<<!u7,Q1Fg03B>S7kQ24Q1FQ74Q!#>$~!#>$TQ77Q78Q!#=f-K!#=f%l!#=f87@Q!#<{3!#<K/7GQ7IQ!#;N/!#;38AQ!#:{$@Q7Of>Q!#:n0!#3o+lQ!#9}8l!#9}%!#4E$e!s+$!#3[6K!#3[$KO4Q!#3S0!#3,0!~~'!~w'!~p'!~i'!~b'!~['!~T'!~M'!~F'!~?'!~8'!~1'!~&'!}{'!}u'S7m!}q%S7nf0O3i2w2ms!s9$wg04BV!#Js+Q1JQ!#<+&Q7VQ7WQ7XQ7ZQ2?Q!#:7?Q7\Q!#9Y1Q7^Q7_Q7`Q!#87'!#7j@p+02ep,3HA8p+02a!%PC$:!wS$!#<,/p,2ni!#]|&!}[Cp!}X~!}X<!$v[%5HartEp+02Mf7fl!#WV+:!#WV$7oeS7pQ7o!#WY/?O4S7q!#W\2OO4S7r!#W_2sO4S7s!#Wb~!#WbN!#WE$S7t!#We%P!#We1R!#We5S7u!#o_A!#xO3!#n8$c!#mn/7v!#xZf!$Bj-!%SV%2S7w!#mQ$7x!#X+&7!#W_+7y!#j`HS7z!#37&`f0Q1df1!$:3+f1Q6lO2S7!#WW48S7|f0fV!{l%+035!#W[~!#W[pp+0!s'%]!$j7%g03DX!#Wi-!%$5+!|9%O5p,5Hheadp,3HzsQ!|+%!{t%!{d%!{T~!{TO7tQ!zwA!#_^k6w!zyD61Q!$Cl$66Q11Q2@O1O3!$Cc'S7}!zm,}!zmCS7!}-%MQ6zQ1Nf0Q2B!ze%MQ6{Q1Nf1!s8&!zj/S80!$$0'`O!$$0~!$$0of^p$1Df1!$2p$!$26'wQ1@!#jp6mf3O2!#BD~!#BDnI!#BD$81!#BD~p+03?!#BD%>!#BD?81!#BD881!#BDII!#BD$I!#BD~!#BD]!s-$vf0O5g03FSS82!yU4nf4!yU~!yUrJ!yU&3!yU~!yU$@!yU&?!yUA3!yU:3!yUJJ!yU%J!yU~!yUf1f0O!y,%F!s%$MQ7nf0O1!#4<6o!$Q`$!x0$0O2S84f2O5!sq&wO2!sm1m!si630f6O2Q84f3!s_,!#lYG!#m@&73f!%<L%!t4%!{?~!{?kM!{?&5!{?~!{?$C!{?&B!{?A5!{?:5!{?JM!{?%M!{?~!{?_!z572f8!z5%5O!$Yc%!yO~!yOX@!yO6N!yO&6!yO~!yO$D!yO&C!yOA6!yO:6!yOJN!yO%N!yO~!yOs3f9!#5I'1O2S87f6O5!#4`R!%IG$!z1~!z1XB!z16P!z1&8!z1~!z1$F!z1&E!z1A8!z1:8!z1JP!z1%P!z1~!z1`!y&~!y&XC!y&6Q!y&&9!y&~!y&$G!y&&F!y&A9!y&:9!y&JQ!y&%Q!y&~!y&]!#4367f=!#43'5O2S8:f:!#43T;!%I<,!z/~!z/RE!z/6S!z/&;!z/~!z/$I!z/&H!z/A;!z/:;!z/JS!z/%S!z/~!z/W!xq~!xqPF!xq6T!xq&<!xq~!xq$J!xq&IQ7Of?!xq9?Q8<!xq2?!xq&<!xq&!sN&1JQ7b!s917?Q7dO4S8=!y6<T!y6%T!y60?!tP&!#~U+?!#~U'?O2S8>!yR/!yT~!yT8!#4U6;fA!#4U'9O2S8?f>!#4UT?!#4U,!zY~!zYIH!zY6V!zY&@!zY~!zY$L!zY&KQ7OfA!zY9AQ8@!zY2A!zY&@!zF/A!zY5A!zY,A!zY<V!zY%V!zY0A!zY4A!zY+AO2S8B!zY~!zY>!yC~!yCGI!yC6W!yC&C!yC0>!yCuM!yC&LQ7OfB!yC9BQ8C!yC2B!yC&C!y0/B!yC5B!yC,D!yC<W!yC%W!yC0B!yC4B!yC+BO2S8E!yC~!yC<!#4n6?fE!#4n'=O2S8FfB!#4nTC!#4n~!#4n@!zH+K!zH6Y!zH&G!zH0@!zHuO!zH&NQ7OfD!zH9DQ8G!zH2D!zH&G!z5/D!zH5D!zH,H!zH<Y!zH%Y!zH0D!zH4D!zH+DO2S8I!zH~!zH6!y2~!y2>L!y26Z!y2&J!y20Af=!y2sP!y2&OQ7OfE!y29EQ8J!y22!%~5%8J!xw/E!y25E!y2,K!y2<Z!y2%Z!y20E!y24E!y2+EO2S8L!y2~!y24!#4L6CfI!#4L'AO2S8MfF!#4LTG!#4L~!#4L7!z7+N!z76\!z7&N!z70Cf?!z7sR!z7&QQ7OfG!z79GQ8N!z72G!z7&N!y|/G!z75G!z7,O!z7<\!z7%\!z70G!z74G!z7+GO2S8P!z7~!z7-!xy~!xy5O!xy6]!xy&Q!xy0Df@f<!xyqS!xy&RQ7OfH!xy9HQ8Q!xy2H!xy&Q!xf/H!xy5H!xy,R!xy<]!xy%]!xy0H!xy4H!xy+HO2S8S!xy~!xy+!#4&6GfM!#4&'EO2S8TfJ!#4&TK!#4&~!#4&-!y~+Q!y~6_!y~&U!y~0FfBf>!y~qU!y~&TQ7OfJ!y~9JQ8U!y~2!$~^$Q8U!yk/J!y~5J!y~,V!y~<_!y~%_!y~0J!y~4J!y~+JO2S8W!y~~p!#3q~!xh,R!xh6`!xh&X!xh0GfCf?!xh,;!xhfV!xh&UQ7OfK!xh9KQ8X!xh2K!xh&X!xU/K!xh5K!xh,Y!xh<`!xh%`!xh0K!xh4K!xh+KO2S8Z!xh~p!#3`6KfQ!#3`'IO2S8[fN!#3`TO!#3`~!ym/T!ym6b!ym&\!ym0IfEfA!ym,=!ymfX!ym&WQ7OfM!ym9MQ8\!ym2M!ym&\!yZ/M!ym5M!ym,]!ym<b!ym%b!ym0M!ym4M!ym+MO2S8^!ymy!xW~U!xW6c!xW&_!xW0JfFfB!xW,>f:!xWdY!xW&XQ7OfN!xW9NQ8_!xW2N!xW&_!xD/N!xW5N!xW,`!xW<c!xW%c!xW0N!xW4N!xW+NO2S8a!xWw!#3>6Of!%96&F!yy%bfR!#3>TS!#3>x!y\+W!y\6e!y\&c!y\0LfHfD!y\,@f<!y\d[!y\&ZQ7OfP!y\9PQ8c!y\2P!y\&c!yI/P!y\5P!y\,d!y\<e!y\%e!y\0P!y\4P!y\+PO2S8e!y\q!xFuX!xF6f!xF&f!xF0MfIfE!xF,!#8W$!xFa\!xF&[Q7OfQ!xF9QQ8f!xF2!'&0$Q8f!x3/Q!xF5Q!xF,g!xF<f!xF%f!xF0Q!xF4Q!xF+QO2S8h!xFo!~t7SfY!~t+!t@$ifV!~tUW!~tp!yK+Z!yK6h!yK&j!yK0OfKfG!yK,Cf?f;!yKb^!yK&]Q7OfS!yK9SQ8j!yK2S!yK&j!y8/S!yK5S!yK,k!yK<h!yK%h!yK0S!yK4S!yK+SO2S8l!yKi!x5l[!x56i!x5&m!x50PfLfH!x5,D!#7|%!x5__!x5&^Q7OfT!x59TQ8m!x52T!x5&m!wz/T!x55T!x5,n!x5<i!x5%i!x50T!x54T!x5+TO2S8o!x5g!~R7Wf]!~R+UO2S8pfZ!~RU[!~Rg!y:+]!y:6k!y:&q!y:0RfNfJ!y:,FfBf>f:!y:`a!y:&`Q7OfV!y:9VQ8q!y:2!$kw$Q8q!y#/V!y:5V!y:,r!y:<k!y:%k!y:0V!y:4V!y:+VO2S8s!y:a!w|c^!w|6l!w|&t!w|0SfOfK!w|,G!#7I'!w|]b!w|&aQ7OfW!w|9WQ8t!w|2W!w|&t!wi/W!w|5W!w|,u!w|<l!w|%l!w|0W!w|4W!w|+WO2S8v!w|_!~07[fa!~0+YO2S8wf^!~0U_!~0^!y%+`!y%6n!y%&x!y%0UfQfM!y%,IfE!#Cs%!y%]d!y%&cQ7OfY!y%9YQ8x!y%2Y!y%&x!xn/Y!y%5Y!y%,y!y%<n!y%%n!y%0Y!y%4Y!y%+!ww$z!y%Y!wkZa!wk6o!wk&{!wk0VfRfN!wk,J!#6n,!wk[e!wk&dQ7OfZ!wk9ZQ8{!wk2Z!wk&{!wX/Z!wk5Z!wk,|!wk<o!wk%o!wk0Z!wk4Z!wk+ZO2S8}!wkW!}f7_f!&2C&Ff]O2S8~fb!}fUc!}fU!xp+c!xp6q!xp%90!xp0XfTfP!xp,LfH!#Bv'!xp[g!xp&fQ7Of\!xp9\Q90!xp2\!xp%90!x]/\!xp5\!xp+91!xp<q!xp%q!xp0\!xp4\!xp+\O2S92!xpQ!wZQd!wZ6!&C^%9!$qY0YfUfQ!wZ,M!#6;-!wZZh!wZ&gQ7Of]!wZ9]Q9!$qY2]!wZ&3!wG/]!wZ5]!wZ,4!wZ<!&L>$fr!wZ0]!wZ4]!wZ+]O2S95!wZO!}D7cfi!}D+aO2S96ff!}DUg!}DL!x_+f!x_6t!x_&7!x_0[fWfS!x_,OfK!#Ay+!x_Zj!x_&iQ7Of_!x_9_Q97!x_2_!x_&7!xL/_!x_5_!x_,8!x_<t!x_%t!x_0_!x_4_!x_+_O2S99!x_I!wIHg!wI6u!wI&!%IX/f\fXfT!wI,P!#5`-!wIM4!wI/k!wI&jQ7Of`!wI9`Q9:!wI2!'br$Q9:!w6/`!wI5`!wI,;!wI<u!wI%u!wI0`!wI4`!wI+`O2S9<!wIG!|z7gfm!|z+eO2S9=fj!|zUk!|zC!xN+i!xN6w!xN&>!xN0^fZfV!xN,RfN!#@|+!xNM6!xN/m!xN&lQ7Ofb!xN9bQ9>!xN2!'hR$Q9>!x;/b!xN5b!xN,?!xN<w!xN%w!xN0b!xN4b!xN+bO2S9@!xNA!w8?j!w86x!w8&A!w80_f[fW!w8,S!#5,-!w8M7f3!w8,n!w8&mQ7Ofc!w89cQ9A!w82c!w8&A!v}/c!w85c!w8,B!w8<x!w8%x!w80c!w84c!w8+cO2S9C!w8?!|X7kfq!|X+iO2S9Dfn!|XUo!|X:!x=+l!x=6z!x=&E!x=0af]fY!x=,UfQ!#@#+!x=M9f5!x=+40!x=&oQ7Ofe!x=9eQ9E!x=2e!x=&E!x&/e!x=5e!x=,F!x=<z!x=%z!x=0e!x=4e!x=+eO2S9G!x=9!w#6m!w#6{!w#&H!w#0bf^fZ!w#,V!#4R-!w#M:f6f2!w#'1!w#%40Q7Off!w#9fQ9H!w#2f!w#&H!vl/f!w#5f!w#,I!w#<{!w#%{!w#0f!w#4f!w#+fO2S9J!w#7!|67ofu!|6+mO2S9Kfr!|6Us!|61!x++o!x+6}!x+&L!x+0df`f\!x+,XfT!#?&+!x+M<f8f4!x+'3!x+&2Q7Ofh!x+9hQ9L!x+2h!x+&L!wq/h!x+5h!x+,M!x+<}!x+%}!x+0h!x+4h!x++hO2S9N!x+1!vn,p!vn6~!vn&O!vn0efaf]!vn,Y!#3w-!vnM!#\^$1!vn%4!vn&3Q7Ofi!vn9iQ9O!vn2i!vn&O!v[/i!vn5i!vn,P!vn<~!vn%~!vn0i!vn4i!vn+iO2S9Q!vl1!{l443fy!{l+qO2S9Rfv!{lUw!{l/!sr$r!wv5p+01A!wy$!wv0gfcf_!wv,[fW!#>0+!wvM!#g[$3!wv%6!wv&5Q7Ofk!wv06OQ1F!tj9B!ye&S!tm0hfdf`!tm,\!}W/!tmM!#Xf%!tm%7!tm&6Q7Ofl!tm,!%A?&!y'$m!td&C!td&T!ys$S9U!yv,m!yv&T!yc/m!yv5m!yv,!$Ev;!t9%1lO2!s0$!y|0m!y|4m!y|+mO2S9!$E|,S9X!z#97f!u=$YQ87fz!yxU{O:S9Z!y{%!s+%i2x3m!&0t%x!uc,lQ9S!}>2l!vF&S!v3/l!vF5l!vF,[!vF?B!vF+B!vF0l!vF4l!vF+lO2S9\!#5229UQ9X!vL19Y!|P%!zb9D!|N5jfffb!z_,^fZ!#>@+!z_M!#f;%!z_%9!z_&8Q7Ofn!|N-2!x%$!wN'f0!vW&o!tl&E!tl$!wD2p!wD%!sH%F!u6%!w;-p!wN5p!wN,]!wN?F!wN+F!wN0p!wN4p!wN+pO2S9^!wL1!tv%q!tv/G!tv4q!tv5q!tv,_!tv?G!tv+G!tv0q!tv4q!tv+qO2S9`O!#7`=;!z?%2!yE?H!yE5nfjff!yE,b!yG/!yEM!#R^%!yE%=!yE&<Q7Ofr!yE0~!~HTp+01@!#9E,!wc%s!wc/I!wc4t!wc5t!wc,a!wc?J!wc+!%U50t!wc4t!wc+tO2S9b!yY/!tB%u!tU5u!tU,c!tU?K!tU+!%xY0u!tU4u!tU+uO2S9d!y8=?!|%%!y8@L!y85rfnfj!y8,f!y:/!y8M!#KF%!y8%!%|;%4@Q7Ofv!y8/p+01C!y;XD!y;-!w2%w!wE5x!wE,e!wE?N!wE+!%LA0x!wE4x!wE+xO2S9f!xr3y!t@,g!t@?O!t@+O!t@0y!t@4y!t@+yO2S9h!x];C!{'%!x]@P!x]5vfrfn!x],j!x_/!x]M!#Q#%!x]%E!x]&DQ7Ofz!x]3G!x]XH!x]4{!w0,i!w0?R!w0+R!w00|!w04|!w0+|O2S9j!xH+!t$:S!t$+!%>O0}!t$4}!t$+}O2S9k!x09G!z?%!x0@T!x05zfvfr!x0,n!x2/!x0M!#>q%!x0%!%B,%4HQ7Of~!x03K!x0XL!x0/!vp:U!vp+U!vp/p+01@!vs3p+01!%4\'!s3%2S9l!wy&!sM0B!sM/BO2S9!$:_64K!y;%!wF@X!wF5~fzfv!wF,r!wH/!wFM!#<r%!wF%!%2b%4LQ7Op+01C!wI3O!wIXP!wI/!v@0D!v@/EO2S9!$IM64N!wa%!v@@[!v@4!w<$f}fy!vC,ufqfmfi!#T\%!vCL!#T|%!vC%!%$Q%4O!vC&F!vC3RO5g03GdS9o!u@'!%~x/+01G!zF9!$xo$S9!u1$!$xu,lo!&0h,3nf6f2g03I6S9qQ!sS&Q7gQ2xQ31!#@A%!&[p$`!t#&!$su$S9rf0O2Q1Nf0!s<$O2O2g03JHS9s!sV%!sd$f1O2S9t!%|$$1pO2O2S9uQ3qg03JbS9vf1O1!s5%L7S9wQ2xf1O2!s8%MFS9xQ31f1!t&$NWS9y!s5&!#:S%!&2r&p+01^!&2u$9zeS9{Q9z!&2u-p+01cO4S9|!&2x1p+023O4S9}!&2{1p+02WO4S9~!&2~~!&2~Mp+024!&3%$:!'X\%!s9$!&3+0p+026!&3/6:1!&{hL!&{]+6_!'R?0^O2S:2Q5ZO3S:3!&{c%!s[3!&|7'6^O1S:4O2S:5!sB'X!sc&6!sc+!&|F&!&|H:!&{k%2!&{{4b!&{g&!sU-!&|%$!&|k6O4!&f:wdQ5sQ7w!'JwG7wQ61!'Mj+!'Mlb!'LU'rO3Q5sQ!&}5'!s}goQ5z!s}%!'Pii!'P^$!&i[':7!&~1l;Q1hO1S:8!&~%+:9!&j=+!xEV!&:q$!xE+S::!xHH!vH'!&~_+!&~aN!s+$!&~Y0!#6x$6l!&kc%f1f!#H|%`Q!'N\$3!#75$:;O!'N_&4!'N_,!'NU'7O2S:<!su%f5f6!st%6!sL$O!&~z>!'#$C+02:!$rv%fL!#?j&4Tp+04\p+04dO!'LR$!&5#~!&5#iQ9ueO3i2y2H!'?~$y!s+$]g03OoS:=!#;\,O3O8O<g03Q@S:>!#?L+p+01GO3p+03E!+:J0p+01H!+:O&!#?U/!%3t%:?O2S:@!#?V$,!&@?$2dQ6OQ1rQ:?!x|+!w1%0!x^$f0!+$E$:A!#s/%1!#;Y/]!#;Y$:BeQ:B!#;V2b!&x'3p+022!&x-3p+02V!&x1~!&x1Op+023!&x4,!#=W$!#;J35!'81W!&GS>bO4S:C!&GN_7wg03RfS:D!#4g,!&GM$:E!#6bI!&Gd,!#5-\!#81$7wQ63O3S:F!#:[G:FQ5sQ!tw+!#59$!#53L!#5&,!+0/$f2O3Q7{!#4B%2Q1Qf3!{p&!'p-%:Gf4!#4M5!#4;1!{j$p+029!|$%Kp+04WO!tW%!#3|~!#3|j!'Ws$:@!#Ii$[O6g03SMS:H!#IP29!~3%!#IC%S:I!sG2!#H~%fO4Q!+6S1!'Wf$:JO3S:K!#4=,1rg03T`S:LQ:K!#3Z$Mg008aS:MQ1MQ!#I0'!#[l$1Q:LQ:J!#:'$MQ:M!#J8/!%2E$S:N!'2O$Nf!uF$!#g%$1Q52O2f0!sZ+!wr%3O2S:OQ1N!'NF$!t2/4O2g03RKS:P!t73!%#6$S:Q!&7j$Nf5!#IV$!t7'!#5Z/c!#5Z%ReS:SQ:R!#5]2hO4S:T!#5`58O4S:U!#5c5\O4S:V!#5f~!#5fQ9!#J5%W!#5i+9!#5i4;!#J57X!#5l-g03UnS:Yp+02<!#6c$:!$$N$rQ1o!+sy$:ZO1S:[!w#+2=Q1QQ3RQ1og03VOS:\!s<&!t<$!tK&!s5%S:]O2O3!tJ%g03VlS:^!sE'Q40Q5Lg03WSO2S:_!'zp&!s^$`eS:a!#Y6$!uJ%:!'~o%:]!t7'6Gg03X9S:bp+02>!s_&ceQ:cQ:YQ!'}9&:d!uJ,58!uJ$O!yE&Q1J!uB&58Q:\!sY'O2Q5;!u-,S:eQ:^!sC%Q!tu+58O2eO3S:fQ1MQ5<Q1NQ5;!sf&S:gQ6GQ:b!tT,heS:iQ:hf0Q52Q51f8f0f1O2i2z1!+$G$zS:jQ51Q5JpB1!s5$kQ5QQ5Gf3!sY&?!sY%!sT'l!sT$5!sT'mf@!'T{$:n!#OL21!#OU9!#Nx':4O1S:!v_$p!sB&:5Q5ZO!#OZ:!#OG/!'{o'\!#:z$q!s]-!#OTB!'Lv07!&];,:rf7!#P$77!'Lm%7O2S:sO4!s\1tO4!#PJ+!s^26`O4S:u!s~,!sx25O2S:vO4S:w!#Py0!sN,!s69!s+%!sj$6O2S:x!tb/!s2/!s$%!#?<C!s=8g03YMS:y!#>DUzQ:DQ60!#=a&6S:z!'YmK:D!#>~%!'LO%z!&a&+6hO1O2O3!s8&2@O2S:{!&YD+8!#PP`!tJ%!#Ap'!s%%!zh$|!'+H%:!#QaJ!vT:!#UXWc!#UXS:!#P6,6!v2`:{!x80S:~!#S\`!'Tc$w!vdJ!'S}D!'S8,!w9n5w!#YkTu!w9-!#TK+!#TOVi2{4__x5!s4${i2|4__x!sT%|i2}4__x!s\%!+?i,!s%/:ZQ6F!#9B%;0!#G5&!#<4'f7O2S;1f5O2S;!#9l'!#G\'6!#;L&f4!&_7$Nf3f7!#;H$F!sR07Q1OO3Q1`f6Q1df4!#Al$;3!#MQ%b!t7%4!#Ux%9O2S;5!#BF'f7!sU&6f8!t4%8!t42!s+P!#V?7!s+${!s+$|!s+$}f0Q!#>}$!'iB&f!#>~%!s6'!'Vp%[!s:$f<fUfWp+04_p+04gp+04kp+053O!#I\$!#It-@i2~2z!'~\$~!s+$!#J--~!#E:12!$59$fT!ur%T!s9$!#E7$ei302H!y@$30i312H3!s2$!'n#$[!s+$\!s+$X!s+$Y!t5-!#K=~!#K=R6GO4i322_HpB0132i333Hxq!s3$!$V7$2n2001!'q/$12!s/&Q:L!#n08!%Z~$S;7!s3$!#Kk&;8f1O2e!s|%i342!t0&4g03[8S;9Q:IQ:KO2ef7O6f3f2O>!+yS2!#Y0%Q!#Xk-O7p+03>!#YZ4I!#YW$7g!te&^!te&:f8f4g03iRS;;!'zC%!$ZK/!uA%!+zx7f2!s{$!v3$7!&t2&p+01a!t'&<O2O2i352lo!uT$5O2i362tp!s4$6O2i371O!s3$7Q2jQ;;!tGI!#[v&!tH/:N!#I<$!t5%!t/%!v6$!s|$!ssF!#xB$!sv+;7!sv,!#PP$:PQ2k!#Nb&Q;:O2p+02eQ!#pe$!#pR$!#p?$!#p+~!#p+M:0Q!#oF=7zQ7|f0p+02!'%F%+04X!&xX~!&xXp!#DT&O:!,6L+!xF,!{a7O7g04CgS;=Q24Q;8!sH+J!'Gy6[O1S;>!'Hp%;?O2S;@Q5Rg04E@S;Ag04FMQ!+nF&!s%~!s%k:oO1S;B!uE%CO1!s$~!s$2S;Dp,2jz!#LW$;AO1O3S;Ep,3Hzzf9f5Q:PQ!+j_';@Q45Q36Q;D!+Ic$;FO1S;GO2S;H!}M$Q1`!#6X$;@!#Q=$!#X%0_!#X%$;IeQ;Ig0420S;J!t-&;HQ:NO2S;K!sk&`!sk$S;LO2!tQ01QQ5?!+B:$;MO2S;N!s_&OQ;!+m9$GZS;PQ;KQ;LQ!s<$Q48!#3o&`Q1rf!+&[$]!s4%Q1rg04HBS;QQ1`!#9>$O1i381ypB013!#B%$]S;RQ;HQ;NQ4:Q!#AZ41Q!t#0!s19Q!sS&40!tC&!tN,ICQ1Q!tK%S;SO4O2i391m!tP$9i3:1n!s1$:S;TQ;@!wQ$0Q1r!vB$Q;GQ;Mg04IgS;U!+\80!+\2$!t]82}!+b''f0O!#TF&]S;VQ;FQ;M!+]2J;DQ5?!sq&5?O2Q3\Q1O!s7&!wn%WOBO<OBS;XQ:NQ:N!sC&:NO2O<Q;QQ;LO1O6!#^%2d!#l`74!#l`7X!#l`~!#l`S5!#l`15!#]u47!#l`M!'cG&!s%$!#XR2XQ:!#WU4S;Y!#WVF!+SE1!s2+2!s2-!'67-;Z!'67`!+PY1VO2S;[O3S;\!'{f0;]!#O}e!'7%+;^!#P$ew!sH'g03_OS;_!uv\!u|1;?O2O3S;`!s?'!s<$!|X$60O3O3S;a!uE0Q!'jF95O6S;b!'}BV!s+$`!y|01`Q1Qf0!wj&cf2O2S;dQ6mQ!'}0'3O2S;e!#7C+1Qf4!uD$Q;MO2Q1df5!#EE%fO2f7O!'}IR`f0!#8Z$2;Q;!&OX$!#y[$;!#}^%<p+04Yp+04]p+04e!'}V~!'}VjO!wQ%!#L=$g03^;S;gQ;8!#<L$g04JLS;hQ;E!#=6$iO3eO:!$Gf$!#AG$;@Q;EO4g04K]S;j!#Aa'K!#LT2:Np+01!%zc&Q:Pg04MBS;k!$?+&Q7Zg04NLS;lg04OZS;!#^D$!+B@&!']N%Q7YO3Q5R!s}$OQ5]!~k%3S;nO3O1O4!sU21EQ6}!,FX+!s=&O2S;oO1g04P!s@&!'[s2Q2hQ;o!+F#+!s_&f1f0O4O2O3Q!u1,!#s,%f2O1Q;lQ!u/$f1Q!t`+!ym$i3;2bspB113;!yg$Zp,5Hpathp,4HmsgO4f:f6g03][S;pQ2pQ3vQ2pQ;g!vj3;<p+01a!vj'3tQ1dQ3oQ3tO2S;q!+Cz%2!sZ$!,I,%Q3u!so6:Qp!$=1$!so%!,,Z'!vn$rQ1d!,-M+!s9$sQ;rO2S;t!#YN&f!}Z+!,-{/!t0+!vM%S;uO3S;v!#Q1$!#Aw&!,-s,Q;uO!#YO%;v!,-q+;w!#Cx-f!}{$1!~Z%xO2S;y!#PV%!%i:$S;z!#Cz'f!$1_%!#Cy1f!#Cy%{eQ;{!#=v2k!#=v7;!#=v7_!#=v~!#=vS<!#=v1<!#=v4>!#=vB!#te$?!#te%!#tO,@!#_A'!#\K%@!#tJ0!s5%S;|!#rB+Q!#tE$@!sZ$!#s~/;|!#s~$;|!#s~+Q!#sy$A!sn&}eQ;}Q:dQ:eQ:fQ:gQ!#rH,:jQ!#q~0:lQ:mQ:n!#?}$!#9&0!s%-!#p~4!#@45!$-77!#@636`!#p0/;~f7Q:t!+l_,:w!#o@5:xO4S<0!#no^Q!#m|J:E!#m|<;!#m|21UO2S<1!#m|M!#hAV7wQ5s!t@&7<O2S<2!#>}A9O6S<3!$B'h!uq+gO1O2S<4Q;[!$B;$<2!#krI!t5@<1!#m]0<5!sua2!'U#+:E!'To$<6!twg!$D4$!uk+S<!$D4f<!+lE&S<!yR,!#Ef]u!uq&7wQ5uO3O3S<9!u,$6!yIB:O6S<:!$D'-!#n^V!s+${!s+$|!s+$}!#Ef$i3<4__p!#`y$<!#3s>!#nT'3Q1QQ;1f6!#5q,!$6n%f4O!'9@$!#:y$6Q1VO2!'AK'rf!$&9$S<;Q1`f7Q1df6Q1lO2O2S<<!s[$bf8O2S<=!#F}%:O2S<>!#;s+!sZ$!#n3&1df9!se&f?!$EGE!#n:U!#GJ$pB113<!#GP'LfX!#>,,!s3$1`fW!#=x%!#9F%!+Ov$!#9D%L!#nh/!sj%WfXf<fVp+02Mp+04bp+04jp+04np+056O!#G_$!#nm/!s+$!#ng6!v?+QQ1dfPfQ!v?&p+02E!vB&!u4&E!sC%epB2130p!#nd~!#nd~!#Do6zp+01!&'z&S<?f2Q;xO3eQ;gQ<?!#Bv+!#CN'2f1O4S<@O3S<A!#DG-Q<@O3Q<AO2S<BO3ei3=3Hx!#]C$=p!#]I,!#oz,12Z010121!s%%!sF$zQ3yp+01bO6O7g04QCS<Cp+01KO1p,7MALLOCAQ2j!+av-p!#m[$fO3S<DeQ<D!#CZ2f!#CZ76!#CZ7Z!#CZ~!#CZS7!#CZ17!#CZ49!#ZRT!'`hU!+W9C6!$G:C!'a=E5sQ5r!$#J+!#7^H!#Uz&6YQ1MQ6{!$A0$!+AN&!~#%f2Q5qO!$FE<!+AL-4>p+04F!#Rs%!+AQ~!+AQk4RbS<EQ33Q38!$aW$<F!|,0b!|,&GeQ<GQ;J!sQ&;C!ys%4HQ1RQ7BO1S<HO2!,Cc9!,Lj$MQ;CQ<!,Ls&<HO2S<IO<Q43Q<F!ss&44O2S<J!snB!,D/&O<!#3]$KQ<JQ!$D5$!$Cz$!$Cg~!$CgM:WQ!$C%0!'jHd!{oGpQ1!,U^%<L!#B:'M!#IsH!si/!wi%N!#IP+!+kSH!tH%O!'r;$<HO!'jL/f0Q4HfKO!'jF~!'jFnX!#]y&!s+$YO4g04THS<Pp,!-6fG!,~'=!$v4%!$v++p,6cpc_ofQ3KO1!,n?-!s7$Q3\Q6ZQ3!$By$Q2jQ70Q7gQ:J!$vp-!s1'!+vd$5RQ2n!+{u-f0Q2?O4!$Pa$<QQ2ji3>1rn10113>00021012Z00S<RpB013>S<S!uW&2StQ76!%U?&!s%8EQ1:f7Q7A!,Cd,!s+Di3?2a0!t<$?!sP<!tQ37g!sQ;S<T!vs0!sZ-!#`l%!v+'M!#`m$!sQ'f4Q2!-&K%f0O2S<UO3S<V!sN&1:f1!$a0$!#`>&0!#Ou$WO3S<X!#9/'!sD2Y!s?'Q!s?-Q!-Bo$!-Bi'aO1S<ZO2S<[O2S<\Q1Mg04UdS<]Q24f2!sa2!%3$$4Q5^Q75O1S<^Q<^!tu'rQ45Q34Q75!#xK$S<_Q2?O3S<`g04VnS<aQ24f3!sz'1O!#_K$<b!$,^%;O2!,g|+!#Fn&!sT-!+Ik$<cQ!,gM+!sD-O2S<d!#v}%2Q:JO3S<!&NE'S<f!#<:$012ZO2i3@3a!+<%$3@!s;$u!,J2+3>S<gOHQ3mQ1r!|%1Q1r!zD@!s%e=Q1>Q76!z4-1rg04X;S<h!}u$O1Q!-Z|,!+T0$YFf6fWfPfVO4S<iQ!-2$\f3f6f5f7Q2jfWfUf4O@S<!+hu$:fP!|m$S<k!wl,!#e}&!,4;$6!--c$4ZWS<lQ24f=!#HN$g04[`S<m!t1%9!s;%!#7E&i3A1B!#H,%]00012013A13:i3B3pat!wY$B!#Ig%n!#Pe&!$^=$fZO2!#4]3!x^%o!zR&1s!sQ&[O2!#Eq%OO3S<pQ1Cf=O1Q1Af8O1Q1Bf9O1Q!$k\%f;f!zx$qQ!-&}%f<f@f`f=O5S<!#r5$!s{$aO2g04]1S<!v^&=!tL%t!,ct00!sC%>O2O2Q3\O2Q4UO2S<uQ1`Q6Zg040_S<v!sL%!{K$wO2S<!-U_%!|f&2pQ!-34%f@O2S<yO2S<zO1!sE$!$S=%1S<{!ta$^@S<|O2S<}!%-M&fAf@!v2$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!-_1$?O5S<~!%0cIfD!#5x31@Q74Q!{D,!{N-M!u2+0Q1?Q52!}[%!%UF$g04_PS=0!#o3$!{T0!{g_1O9S=1!#<6&!#7K-lfkfjfi!vW$!vG7JfIfKfH!#;`%<SQ<gf4f3f0ORg04`cS=2!t1&!yS&kO2fHfKg04b5S=3f0O1O6S=4!#4V%vf1O!$H$$!,?<$~O1S=5!yc+0O2S=6!s5+FO2O3S=7!$Ee'Q!yf'FO2S=8Q6ZO2!s:+!sc$9O!%a_'rQ!-]/%!s@%:!s5+!s}&;!sO&<^g03oQS=<!sT-=Q!s5'!sT&>Q1M!{g$!zs0!sR$?O2S=@!|%'!sC,!ts$AO2!{0+2O2S=Bg04c3S=C!x8'!$he$=AQ=?Q2j!#?Z/3Q<QQ2j!#?75=DO6!#8W&O2O2i3C3Σ!#8L$CO2i3D3cf!s5%Di3E2!+MM$3E!#8[$f@O:S=E!#\jO!s+Vi3F2cfpB113Fi3G3PMc!s3$Gi3H2Σ!s2$H!s+$5i3I1!#w7$Ii3J1!sN%J!s+$9i3K2f!s8%Ki3L1F!s1$Li3M2t6!s2$Mi3N2t5!s2$Ni3O2t4!s2$Oi3P2t3!s2$Pi3Q3s11!s3$Qi3R3s10!s3$Ri3S2s9!s2$Si3T2s8!s2$Ti3U2s7!s2$Ui3V2s!t<%Vi3W2s!t<%Wi3X2s!t<%Xi3Y2s!t<%YpB112bi3Z2a!sh%Zi3[2a!sh%[i3\2a!sh%\i3]2a!sh%]i3^2a!sh%^i3_2a2!s2$_i3`2a!u1%!#`f$?!t-$ei3a2s!u<%ai3b2t!sV%bi3c2t!sV%ci3d2t!sJ%d!s+$6i3e2gp!s2$e!sn$_i3f2ra!s8$f!}_$1f0Q7Mp,5HcpcmO6!#>4T!s%P!#>a6Q!#>\:Q<iQ<jQ<kQ<nQ<oQ!#;>:<qQ<rQ<tQ<uQ<xQ!#9,{Q7M!#9-,=FQ!|h~!|h&!wp$!{n%G!s+$!|U&!s+$I!s+$!|K&!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!{H&!s2$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!zv0!s2$!z-%!sh%!~=%!z^&!s+$!zX&!s2$fg04dJS=G!%FcL!#=%jQ!#<|8!#<=7!%F|2!&gn%=HO2S=I!%G&+!%Fy&!%FhI!$UU/!&fz%!#=#5Q!#<z1Q=I!$50+1SQ!#<|&!#<y5=5Q=6Q31O3S=J!#<\3p,!-M^$=KQ6ZO2S=LQ=9O2S=M!#<Y+=:Q1vO3S=N!#<D'Q!#<3+!sh+OO3S=P!#<9%!#;z%!#Cp+2S=QO2S=RQ!#;d22x!#;d%!#;>0S=S!#M~%C!s-&D!#;,-!%LX%Zf0!w`3!&~s%=TO2S=U!%Kd0Jp+01Fp!%lK$!%Kj&}fy!%Kn+!%KjLaf]fYfUp+04Xp+04Wp+01N!$Qk-lo!%Mj-Vp!%Ix$!u,$g04e]S=!s:$N!u8$KQ=UQ:PQ2!%Jj$!xT$7:O2S=Wg04g1S=XO3Q3qQ1N!,Zw&KO2S=Y!y$'UO2S=!x2$[Q3q!$zq,sQ=Y!,w0%!$xU%`Q<[Q=Y!w,%\O2!%6=%79Q1r!tO%f0Q=X!$4O%1S=]g04hBQ=WQ3{Q79Q!%#J$!#b$~!#b$`@Q5CQ5DQ5E!#b455PQ5BQ!,u6$!%4z3!$+x$!#b<'!,j}]!,oH7;!s/-;!s5-!s;'7!$Tx3S=^!s95_O2S=`!#c:&=a!t_A=`Q61Q!,kR,!#c#:!~}'OQ!t0%bQ1NQ=_!,b7%f!,_N$:S=c!s/$!sg%!#bU$!#bsLB!sb-!%3H~!%3H5!uS'79O2Q1NQ79!uP&S=deO2O6Q9sQ=[Q=\!{w&1J!s+$Nf0!,dz/!#3n$d!#3n%!#ZS%!|9%!s_&=T!s_%Q1Jf0!sB'S=f!|G~!|Gi!%>:B!$P/,!$O<D!$NND!$Myp!#kxC61Q!%=]'!$-6TS=g!v#-!$LD&;eQ1Nf4Q1Qf5!y$&hO!$K{MS=if0!$&d'?!$Kk%@!$Kf'ap+04iO!,oK$!%=?~!%=?j=ZQ3{Q=T!#8s~!#8s~!#8s46<Q!,v\-p+02Bp+04Sp!%N}'p+04l!wk0!#5t~!#5t~Q=!$x\$Q=T!,sW+O6Q=YQ3{Q1J!xE~!xE~!xE7!#yNt;\!+dV21\O1O3S=j!$>UI!#4{,!#?a]!%\,'=k!#5jF!-'+1!+f;A=l!#:z%;cQ1^O2Q6{!yS+!%FR'!-$N8!se$m!%X`&4h!|D%!$tQ-!|D~!|D{5:!#>#$!#?2'n!|?$O3O4O5Q:P!$}~5NQ2jQ=U!$}~-Q3>!$pG$2lQ3=p+02f!s4$zQ3<p+02b!s4$|Q3;p+02^Q:P!-pl%+02Zp+02Y!$v?'!-WH$:Q7AO2g04iWS=o!#of<Q<l!$[l%R!#oO$Q!#o_%p,2Σ!#ob0!#o]6pB013B!#Jb'!#A0%!$|D%1df0!#oW7!#AH&p!#AH~!#AH~!#AH'!s%%!%m$::q!%l8$=qO3S=r!$R$W!$QT&5Q:vO4f5!$kD0!$RK&5!%Ae0!$k8fvQ:E!%iS%!$NY$ZO2S=s!#4yI!%Yz,!sH:!%iSD!%hn,!$1^]!$Km&=s!$SE'!$1[O!$OH$F!v+$!#Dl1!$K~ZS=!$Bv&!s%,!$j,$lf2O2f3O2Q7{!s:$bf2O2Q:<Q1`f4Q1df5!$JL&`f5Q1d!$K^$3}!$jL$O!$JTD!$JH=S=u!#@v%!-vM0!}z4p+02?!#AD'W!#F+1p,5HlenEO!#7{$!#F4~!#F4lp+01aO6!#4v0!#Y8%f0!#|z,=v!#4l&wQ:Y!sP$!$_s-Q=e!$_q-!s5$!$_o&!s3,!$_j,!s;'Q:`!#Bd+1s!#Pu%!'V|%=x!$_^$=y!#B|%y!$E+/g04j8S=zQ!sN&Q1N!%W2%2S=!#=6$!s7%!s}'!'R[%=!$`o$S=}!$,y$=}!sZ$!s}/_S=~Q!sN&Q:Z!u[&:\!so&g!so%>!v@-!sb+kES>1Q!sA'!sb+1sQ=H!s:%=H!v#,\!s<+!sJ%!t-%!'Hx%>!$%D&r!$d1$1j!w<1p+01k!$d111k!w@,!s5/!$d-0!s=&!wD2p+01l!v:%>!%Do$Q>3!w90Q=z!sK,Q!w'1p+01m!sd&4!vx%>4!vx0Q=~!sK,!vu/p+01n!vj3Q>1!s>-!vg-p+01o!s<$!s0$!vk-!s@,!sP+2!wj'rf5!%\6$Q!-U+%!vD%:`eS>5O1S>!#[P+!&->'!sK&S>7f=Q!sL%8!sL,!%F|&!sL+9!$F\-2!-2^%>:eQ>!%//3!#<&$6]!#;y$g04kkS>;!s1%l!}=$3|!%lp&><Q!,~m$!#<L$2!%$]&YQ!sX$Q><Q!%Y?$O3O3!sz+!%Yo+!sL,2!sl+5Y!sZ+Q5TQ=qQ5\O2S>=!v3$!-#x@6`!%%+-S>>!#=X':v!%%R-O!$gs~!$gsB<O2O3Q7w!$gcd!#JnH5z!#bH+!#=UB!ula!uf%:E!%qY$>?!uz=4O2S>@O3!$c2$!u}K!tK@7w!$gu/!#?9K!$hR/>A!#?/a>BQ!|^2!$c^0!%S4$5O2f2!$ce2!,nC%!%n{%!~b%!sc'Q=h!sd,6!#?x$!%Sl14!#;U$>CQ>C!#?UY>Df0f5f<p+025f4f;f:f2fAp+04K!&%H/!$J5$Xi3g2H!v6$3gi3h2!-Mi$3hi3i2q!s2%ii3j2H8!s2$ji3k2H7!s2$ki3l2H6!s2$l!sh%p!$ag+>i3m1q!s1$mp!$ax?S>E!#>k+p+04Rg03kJS>F!#rC+p+04TO3g03l^S>G!s?1SO3f!#?L1!&\J%p+01O!%Ti$!'?J%!/@:,!%s~%!#DU$!#75%S>HQ1pO2Q=v!#6t$IO!#hX+:P!s|,!'so%=T!s}4Q=TO2S>!/<A,!#@^&1pO2S>K!#=J,T!#:5+S>LO2S>MO2S>NO2fIQ:PQ1xQ>Np+045Q:PQ>JQ>M!#OE~!#OE~!#OE'!#[h2!&$ka!$pJ'7wO3S>O!$p?0!#3HG!s[%>?O!$V,H!#3?-S>P!#30,!y_%f1O2S>QQ6lO!$oL&!%'B$>RQ:GO2!}~;S>S!%P<$?Q1y!%P?'P!$_{~!$_{p!zb$KQ>L!zb~!zb~!zb'!z_3!,Ptb{Q!%g[0!#<uL64!&@['!sf+!,Q0I>T!zS,>H!#:3$`Q1QQ3~Q1o!#:Z$!zG5S>Uf0Q1p!#QC$+04Y!%WU~!%WUpQ>E!#`='!#Q2+!/R;/+01N!#a\$loO5e!#_G1f0Q<s!$0P/>V!#8J+!{8~!{8~!{8[::!zfI64!z[0S>W!z^KX!z^+!#60&YQ1`Q3~!#6%$Z!z[7[f0Q>V!#Xx%6HceilE!z_~!z_s!zT,!yd%!$nR%6Q4S!%Z#$>\!$U,$>!%Wz$QQ4V!#Vo$>^!/-q,>_!$m{8>\Q>^!/9jQY!%U<%;W!/9U1ZO<S>`!{WU!{C%!{]7!#gl~!#gl;1!#go6!&Ts5S>a!%:cK6!#gU,!s2-S>bf6!#h57!s<':x!#gz0f6!&Ub%!#h'a!#tR%!&$/,7BO1S>!/d|$>!&SdnuQ>d!#:/1!s}`!%7X-!u7&TO2S>eQ5v!#Pd'S>!$-1C!%76D!%6a,!u_I60!#<h3O8O8S>g!%5sbQ!zc5!#PI$5O2S>h!#Db'6!#==$!#he$;3O2S>i!sC$bf6O2S>j!$~-%8O2S>!/N`%f5Q1OO2f6!#i,`!s+$|S>lf0Q4B!$'--?!#3&+Vf?fF!#hw1O!v2%!%Tj~!%TjmOQ1rQ3!~v$1`f0Q=K!#>/~!#>/~!#>/%!%<L;!%I>4=rO3S>m!#5_3nQ!%bOE!#5Z9!#5W2!#5M&!#5}/o!sX3!-a#'!#6l8:v!t35!#a<L!%0h:2!#6f`7=O2S>p!#5Z&!%B798O6O7Q!%H\j!#_m,66!/2C&UO2S>qO3S>rQ!s-%sQ>p!%HsQ!-c]D!$>4D!#yPa!#8X%u!#ThPq!$0l0>tO!%F?n`pB!%F1@MQ1MQ>hf6!#xy$!#My&n!s7$!#ne$f4Q:;O2S>!/J|$b!#83$vQ>kQ1`f8!%F8$`Q3U!#7YG!#7_I!s+$!%E&+4\Q3e!/ds$Q1J!/dt$!#7w,=KfE!$<1'!#yk/4HcrE!&4C5!#H0~!#H0^6Zp+01_!#H0-!#Go%FQ<{O2S>wQ<!/7h&!s<$1R!#oo'x!sA%!%y[<;RQ>wQ>x!%y1_;TQ4F!s%$KQ<{!tN'Q!%x?M;V!%/p'!sd'!%wK%!uB,yO<S>zOBQ<|Q<|!%9o&|O2S>{O<!#:ub!#:D$!#:{S!#:u_!w87rQ!#:L@!#HN%!%\C&:v!&L10!%uu2!#9u6!%\o$!&Lu2!t,8!t3&s!%]|/>|!#tc-S>}!#Ifk!&JRK!#;19<3!#9kF<LQ:}!$3y-7CO2S>~!#G:&!tLD!#I2f!$3{b!#L&'~!#L&;!sfH!$\0+!|u%?0O3S?1!#XQ0?2O!%Y;u!{h<!#JX$6O2S?3Q1Mf8!#52&4f7!%Xg$O2Q>iQ>jQ;5!#JB&f9!#JA$!s6&6!uJ/4!%x1A!#:#T!%X1%!/x}$!/g=,1J!/b$,!#:-,<|Q4Ff=fG!#:-5lv!#:-~!#:-k!#K%&f7Oh!$p+6!$p?~!$p?J!+Md$O2S?5!$p<hV!$p<L?5!$p<,V!$p<'S?!$p?0!$n0@!'}0%3!vY~!vY4>!vO$7!vOiT!vO55f4!vO97!vO-T!$se42!$se$!$sW$!$s2$!$r|$!$r_$!$rD>!%/&-4!%/&:!%/#0!wZ%!%6qH1f3!{U8!-kx$7f!-kx+!uA$!&gk$b!s+$cf2O:f0!xA|!{_~7f6!x6$!{7-4!wii6!wiI!vI/1!vIL!%:V]2O9S?8!#3~El!#3~'9!wEiW!wE58f7!|U02!|U'9!|U-W!|U55!$}<-!%:x&1O2S?:Q31!%}#'=L!%:g'!sC$;O!%:g5!s@$<Q1v!s]&!$}=$<!sC-=Q=O!sC%!%:J3!sF$>O2S??Q=QO2!y27?>!y237!y2G!}mK7!}m>;!}mA!0pd%!z=&3!z=~!z=+4O9S?@!z=Fn!z=+A!z=iY!z=5:f9!z=04!z='A!z=-Y!z=57!z=74O2S?B!z=:!sC$C!z=7!s@$D!z=:!sC$E!z==!sF$FO2S?G!z==F!z=3:!z=H!uW45O2S?H!uW:!sC$I!uW7!s@$J!uW:!sC$K!uW=!sF$LO2S?M!uW=L!uW3;!uWE!|lK;!|l>?!|lA!0yn%!vb07O2S?N!vb:8O2S?O!vb7!s@$P!vb:!sC$Q!vb=!sF$RO2S?S!vb=R!vb3>!vbF!u849O2S?T!u87!s@$U!u8:!sC$V!u8=!sF$WO2S?X!u8=W!u83?!u8C!xrK?!xr>C!xrA!0~~%!vC0;O2S?Y!vC7<O2S?Z!vC:!sC$[!vC=!sF$\O2S?]!vC=\!vC3B!vCD!tt4=O2S?^!tt:!sC$_!tt=!sF$`O2S?a!tt=`!tt3C!ttA!x7KC!x7>G!x7A!1'S%!v#0?O2S?b!v#:@O2S?c!v#/<z!uh<<y!uh3F!uhB!t>4AO2S?d!w?=!sF$eO2S?f!w?=e!tU3G!tU?!w=KG!w=>K!w=A!1/-%!u`0CO2S?g!u`=DO2S?hO2S?i!u`=h!u`3J!u`@!t67EO2S?jO2S?k!t6=j!t63K!t6=!vnKK!vn>O!vnA!12:$!uA4GO2O2S?l!u><!sO'HO2S?m!uJ3N!uJ>!-Xz%fI!#E4~!#E4&JO9S?n!#E4D2!+1^&S?o!#E4ho!#E44PfO!#E4/J!#E4&o!#E4,o!#E44MfE!-U~1!vLzKO9S?p!vLFE!vL+q!vLh20!vL5QfP!vL0K!vL'q!&\9,0!vL-S?r!vO&!-Y:,fJ!y}084fNO5S?!-0[&!-Y02?!,mV'fK!s_3OO5S?!->k&!-Y0I1fP!}R>T!}RAO!-Yc,!x]wMO9S?u!x]FG!x]+v!x]i2!x]5SfR!x]0M!x]'v!x]-2!x]-!wo+M!wo3QO5S?w!#;Z%!vVvNO9S?x!vVF!+7t&S?y!vVi3!vV5TfSf1!vV-!%QJ&?y!vV-3Q=3f1!vV2N!vV17fRO5S?z!{?KT!{?>X!{?A!0j2$!wawPO9S?{!waFJ!wa+|!wai5!wa5VfUf3!wa-P!wa'|!wa-5Q=3f3!wa'!v1vQO9S?}!v1FK!v1+~!v1i6!v15WfVf4!v1-Q!v1'~!v1-6Q=3f4O1!/c0+fR!zj1:fVO5S@0!zjKX!zj>\!zjA!,L@-!wbtSO9S@!#rRE2!-i>$!+'i-!w__8!w_5YfXf6!w_-T!%Sn42!-dB$!tU&!wq%9Q=3f7!wq0U!#C^0EQ1Ff8O2fYO5S@!-Lg~!-LgF!s/0=Q1=!s/$>Q1>Q!-[U'!#R>%!-7q7p+02b!|6'@3!+3Z,Af@!,or&!1at&!,ua&!%cPL6f5f4f3OOf2g04m5S@4Q7:O1S@5f1Q7Of0!+]b21Cf1!#pn$!zE^hp,1cfmf0!#I;/n!#I;:Q!uo$!1;e0!'871fm!zt$f0Q@3Q7gO7!/MB$aGS@6Q24Q:J!sF&O4!&:BCoQ<UO3S@!1V:':f?Q<WO3S@8Q1MQ!&9g$<\!s+$]Q24f1!up&!&942!&9+'<`Q!&8b$!&9^'!&8b&@9!#u|%;O2Q!&7m,@:O2S@;!#D+%!,rJ/!s8$uO2i3n3fc!%~A$nO2i3o2F!s4%!,q}%3M!s-&N!s-&O!s-&P!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&?!s-&!&:n&c!s-&d!#5vJ\!#5v=`!#5v@[O:f2Q!~-~!~-mM!~-9d!~-+<!~-~Q!}y~RTfj!}y$o!}y2p!}y=<!}yDop+02Of0Q@<!}y'Q!}t/O!}tHq!}t&=Q!|LA!zo$!,nv%!|?~!|?<Q!z~~!z~jN!z~9e!z~+>!z~-B!z~~!z~vk!z~$p!z~2q!z~=>!z~Dpp+02Pf0Q@>!z~8P!z~Hr!z~&?!z~~!z~e!#87J`!#87=d!#87@!1eX$!|-~!|-dP!|-9g!|-+@!|--D!|-~!|-vm!|-$r!|-2s!|-=@!|-Drp+02Rf0Q@@!|-8R!|-Ht!|-&A!|-~!|-_!zm~!zmbQ!zm9h!zm+B!zm-EfA!zm~!zmtn!zm$s!zm2t!zm=B!zmDsp+02Sf0Q@B!zm8S!zmHu!zm&C!zm~!zm]!#7mJd!#7m=h!#7m@c!#7m~!#7m>!{uCS!{u9j!{u+D!{u-!-Dh,!{u~!{ulp!{u$u!{u2v!{u=D!{uDup+02Uf0Q@D!{u8U!{uHw!{u&E!{u~!{uW!z\~!z\YT!z\9!$SR'@F!z\-!,=a$!z\~!z\qq!z\$v!z\2w!z\=F!z\Dvp+02Vf0Q@F!z\8V!z\Hx!z\&G!z\~!z\U!#7KJh!#7K=l!#7K@g!#7K~!#7K5!{dCV!{d9m!{d+H!{d-!-Hd,!{d~!{dls!{d$x!{d2y!{d=H!{dDxp+02Xf0Q@H!{d8X!{dHz!{d&I!{d~!{dO!zK~!zKPW!zK9!$OF'@J!zK-!,E+$!zK%?!zK~!zKjt!zK$y!zK2z!zK=J!zKDyp+02Yf0Q@J!zK8Y!zKH{!zK&K!wN':f@!#kK%LQ@:!zN+!z`~!z`C!#7>Jl!#7>=p!#7>@k!#7>~!#7>+!{hCY!{h830!{h+M!{h-!-Lu,fA!{h~!{hjv!{h${!{h2|!{h=M!{hD{p+02[f0Q@M!{h8[!{hH}!{h&N!{h,B!{h&O!{h~!{hI!zO~!zOGZ!zO91!zO+P!zO-!,Ko$!zO%B!/<>$!zO~!zOdw!zO$|!zO2}!zO=P!zOD|p+02\f0Q@P!zO8\!zOH~!zO&Q!zO,C!zO&R!zO~!zOG!#71Jp!#71=t!#71@o!#71~!{WD\!{W93!{W+S!{W-!-QC,!,~f%!{W~!{Wey!{W$~!{W1p+01@!{Z=S!{ZD~p+02^f0Q@S!{Z8^!{ZGp+01A!{]&T!{],E!{]&U!{]~!{]A!zD~!zD>]!zD94!zD+V!zD-QfMfI!zD&!-82$!zD~!zDez!yQ$+01@!zG5A!zG=V!zGC!sy$p+02_f0Q@V!zJ8_!zJKB!zJ&W!zJ,F!zJ&X!zJ~!zJ?!#6yJt!#6y=x!#6y@s!#6yv!{RC_!{R96!{R+Y!{R-!-U{,!-:}'!{R~!{Rc|!{R'B!{R5!$hx;Q!uh$!{RDBp+02af0Q@Y!{R8a!{RKD!{R&Z!{R,H!{R&[!{R~!{R9!z9~!z95`!z997!z9+\!z9-TfPfL!z9&!-=m&!z9~!z9c}!z9'C!z95D!z9=\!z9GCp+02bf0Q@\!z98b!z9KE!z9&]!z9,I!z9&^!z9~!z97!#6]Jx!#6]=|!#6]@w!#6]m!{ACb!{A99!{A+_!{A-!-Za,!-Z^,!{A~!{A`!#>#$!{D&E!{D5!$ug;Q!uk$!{DDEp+02df0Q@_!{D8d!{DKG!{D&`!{D,K!{D&a!{D~!{D1!z'~!z'+c!z'9:!z'+b!z'-WfSfO!z'&!-QZ+!z'~!z'dA!z''F!z'5!${=;Q!uk$!z'DFp+02ef0Q@b!z'8e!z'KH!z'&c!z',L!z'&d!z'~!z'/!#6AJ|!#6A<!w5$!#6D@{!#6Dd!{6Ce!{69<!{6+e!{6-!-_P,!-_M/!{6~!{6bC!{6'H!{65I!{6=e!{6GHp+02gf0Q@e!{68g!{6KJ!{6&f!{6,N!{6&g!{6~!{6%!yr~f!yr9=!yr+h!yr-!,wa$!yr%!-Vk,!yr~!yrcD!yr'I!yr5!%/_;Q!uk$!yrDIp+02hf0Q@h!yr8h!yrKK!yr&i!yr,O!yr&j!yr~013[!#5zIp+01A!#5}@E!#5}?p!-0K$!#6$Y!{'Ch!{'9?!{'+k!{'-!-dE,!-dB0!{'~!{'aF!{''K!{'5L!{'=k!{'GKp+02jf0Q@k!{'8j!{'KM!{'&l!{',Q!{'&m!{'|!yaui!ya9@!ya+n!ya-]fYfU!ya&Q!#<\/!ya~!ya`G!ya'L!ya5M!ya=n!yaGLp+02kf0Q@n!ya8k!yaKN!ya&o!ya,R!ya&p!yaz!#5^ME!#5^@I!#5^CD!#5^R!zrCk!zr9B!zr+!%:[,!-i:-!-i70!zr~!zraI!zr'N!zr5O!zr=q!zrGNp+02mf0Q@q!zr8m!zrKP!zr&r!zr,T!zr&s!zrt!yPll!yP9C!yP+t!yP-`f\fX!yP&T!-yEZ!yP~!yP5J!yP'O!yP5P!yP=t!yPGOp+02nf0Q@t!yP8n!yPKQ!yP&u!yP,U!yP&v!yPr!#5<MI!#5<@M!#5<CH!#5<I!zaCn!za9!%Hh'@w!za-!-n/,!-n+0!-{XP!za~!za3L!za'Q!za5R!za=w!zaG!$<[$f0Q@w!za730!zaKS!za&x!za,W!za&y!zal!y?co!y?9F!y?+z!y?-cf_f[!y?&W!-}_\!y?~!y?3M!y?'R!y?5S!y?=z!y?GRp+031f0Q@z!y?81!y?KT!y?&{!y?,X!y?&|!y?j!#4rMM!#4r@Q!#4rCL!#4r@!zPCq!zP9!%MD'@}!zP-!-r|,!-ry0!/#rR!zP~!zP1O!zP'T!zP5U!zP=}!zPGTp+033f0Q@}!zP83!zPKV!zP&~!zP,Z!zP%A0!zPd!y-Z!-t183!-at%2SA1!y--ffbf^!y-&Z!/%y^!y-~!y-1P!y-'U!y-5V!y-<!uk$!y-DUp+034f0QA1!y-84!y-KW!y-%A!%rE':f[!y-&3!y-b!#4PMQ!#4P@U!#4PCP!#4P7!z?Ct!z?9!%Rw'A4!z?-!-y^,!-y[0!/+4T!z?~!z?/R!z?'W!z?5X!z?=4!z?GWp+036f0QA4!z?86!z?KY!z?&5!z?,]!z?&6!z?\!xuQu!xu9!-k@&SA!&D5,!-X`$!xu&]!/-;`!xu~!xu/S!xu'X!xu5Y!xu=7!xuGXp+037f0QA7!xu87!xuKZ!xu&8!xu,^!xu&9!xuZ!#4-MU!#4-@Y!#4-CT!#4--!z-Cw!z-9!%Ye&SA:!z--kfgfc!z-&_!/0Kc!z-~!z-+U!z-'Z!z-5[!z-=:!z-GZp+039f0QA:!z-89!z-K\!z-&;!z-,`!z-&<!z-T!xdHx!xd9O!xd+=!xd-lfhfd!xd&`!/4Bc!xd~!xd+V!xd'[!xd5\!xd==!xdG[p+03:f0QA=!xd8:!xdK]!xd&>!xd,a!xd&?!xdR!#3dMY!#3d@]!#3dCX!#3d$!yu@z!yu9Q!yu+!%G3-!/,:,!/,70!/3XW!yu~!yu+X!yu']!yu5^!yu=@!yuG]p+03<f0QA!%G?73<!yuK_!yu&A!yu,c!yu&B!yuL!xS?{!xS9R!xS+C!xS-ofkfg!xS&c!#920!xSM!#oy%OOf3!xS~!xS&Y!xS'^!xS5_!xS=C!xSG^p+03=f0QAC!xS8=!xSK`!xS&D!xS,d!xS&E!xSJ!#3BM]!#3B@a!#3BC!3eV$!yd8}!yd9!/$O&SA!%;&-qfmfi!yd&e!+SI&!$c'%!ydL!#~U%OOf5!yd~!yd&[!yd'`!yd5a!yd=F!ydG`p+03?f0QA!%;673?!ydKb!yd&G!yd,f!yd&H!ydD!xB6~!xB9U!xB+!+^0,!/8W-!/8T0!/>hWf6Q@5f2!xB;2!xBg\!xB'a!xB5b!xB=I!xBGap+03@f0QAI!xB8@!xBKc!xB&J!xB,g!xB&K!xBB!~xNa!~xAe!~xD`!~x$!yS-p+01A!yV9W!yV+L!yV-tfpfl!yV&h!/]~$!#F$&!yVM!#|'%OOf8Q@5f4!yV;4!yVg^!yV'c!yV5d!yV=L!yVGcp+03Bf0QAL!yV8B!yVKe!yV&!+fH':fi!yV&N!yV<!x40B!x49!/51&SAO!x4-ufqfm!x4&i!#8&0!x4M!#ki%OOf9Q@5f5Q7Of1!x465!x4g_!x4'df1!x43e!x4=O!x4Gdp+03Cf1QAO!x48Cf1!x4If!x4&P!x4,j!x4&QQ!,840!x2+!~\Me!~\Ai!~\D!4J^$!yH+D!yH9!19d$!&3N-fwfsfo!yE&k!/`k$!#E1&!yEM!#y\%OOf;Q@5f7Q7Of3!yE0!/`V<3!/9v&SAR!tf-xftf!&5<%!#SE$!#4=+!tfM!#fO%OOf<Q@5f8Q7Of4!tf,SASQ1F!&5K&!~S$!&5N43\!tn+T!&5Q+3G!&Eb'!/<f'+01d!&B31p+01hO5SA!+U-$Cf;!|?ge!|?'j!&rL,!|?&k!|?<!uJ/^!uJ+!$}HGjp+03If7QA!$}H73If7!|TIl!|T&!$}H,p!|T&XQ!&2'78!v7&!&2'D!,E}'!&2'&AY!#Hp%!&2'0!}a5SAZ!}dPk!}dAo!}dDjO:SA[!&??$i3p3HC'pB113pi3q4Haft!s4$qi3r3m!2o#$3r!ze/b!ze&AR!zP-FQ=3QAS!zQ3c!&=#4!}>,AT!}%-yfufq!}%&m!#920!}%M!#j[%OOf=Q@5f9Q7Of5!~i-2p+01g!&v/%Cf:!{vgd!{v'if6!{v3j!{vH]!{v+!$vYGip+03Hf6QA!$vY73Hf6!{vIk!{v&!$vY,o!{v&^!{v97!{vL8!{v4_!{vJ!#?e%!#4\$AZQA[f0Q!,1u&!wsch!ws'mf:!ws3n!wsHa!ws+`!wsGmp+03Lf:QA`!ws8Lf:!wsI!&?p%Aa!ws,s!ws&b!ws9;!wsL<!ws4c!wsJ!wXei!wX'n!&z},!wX&o!wXH!&G:'Ad!wXGnp+03Mf;QAd!wX8Mf;!wXH20!wX&e!wX,t!wX&f!wX9<!wXL=!wX4g!wXH!#9>Mo!#9>?23!#9>CnO:f0!xlbk!xl&20f=!xl221!xlHd!#E++!xiC21p+03Pf>!sg0!&:a&!x{8Pf>!x{I3!x{&h!x{,w!x{&i!x{9?!x{L@!x{4j!x{I!u}:2p+03Qf?!u}0f!u}?Qf?!u}I4!u}&!4bh+fx!u}&l!u}9@!u}LA!u}4m!u}F!{xM23!{xA7!{xC22O:f0!w984p+03SfA!w90h!w9?TfB!w9I7!w9&n!w9,{!w9&o!w99C!w9LD!w94p!w9G!uA2UfC!uAI8!uA&q!uA,|!uA&r!uA9D!uALE!uA4s!uAD!yRN7!yRA;!yRD!'@M$!vU/WfE!vUI;!vU&t!vU+p!%Sx$!vX$u!vX9G!vXLH!vX4v!vXE!u,F<!u,&w!u,0A!u,&x!u,9H!u,LI!u,4y!u,B!x]N;!x]A?!x]D:!#31$!v;<>!v;&z!v;0!%`2%A{!v;9J!v;LK!v;4|!v;<!tn8?!,qs+1O2O3SA}!tx0D!#5@$!t5-!sL%!$Ij$!,qp-!,o+$B!+W4$NQ<cQ<[!tC%!uK%!ty/!uKAL!sP'2!uK&B1!uK-!,ps;2!,s$&!,pp42!tj%!y8'!,pp$!v8-!yGM?!yGAC!yGD!'<k%!wN3A!wN,3!w$$B3Q6O!tN/!sF+4O2SB4!sA/!'0&<p+02=O2SB5Q2jQ<RO6!#Co`2>!#Co&C!'#|,Q6Af!#ClG47!#Cl8!z-,J!z-17!z-&B6!z-4!sA$SB7!s?'Q!s?-!,vk$B8!zA2!sI3!zA=R!sP'8!zA'9!zAG8!zA=8!t}%:!zA8SB;!zDPE!zD=!0ak$!zA@!0/k'i3s5Henv!,b&$si3t3LK!,b'$ti3u3ri!-s9$u!yxB<O2SB<Q2j!-%p54Q!-%p'!z;d=!z;'BfO!t965!t9,!z306!z3CI!z316!z3'=!z34!sA$SB>!z346!xh'!z01P!sF2!z0=!zZ/!z0%?!z0=B8!yx6!{w&@!#5;:1MQB6QB;!y~i!#4>+;O2!z1G!#mp%!w7$L!w719!w7'A!w74:!uK%B!w74:!w79T!sF2!w7=U!sP';!w7'C!~AG;!#3d'D!wJ6;!t}%E!wJ8!uS4!sT&!'6[$NQBD!uC2U!tC2!uC=V!sP'<!uC'G!uCG<!#4^<<!tj%H!u@6!yWNI!yWG?!yWF!$uI%!v\/=!tp%I!y14>!y19X!sF2!vl=Y!sP'?!vl'J!vlG?!y1+K!vo6?!t}%L!vo7!xn&K!u$2Y!t$2!u$=Z!sP'@!u$'M!u$G@!xn=@!t}%N!t}4!xlNM!xlGC!xlFL!xl+!u1+A!xS9\!sF'B!vQC]!sP'C!vQ'O!vQGC!vQ=C!vQ%P!vQ5!tm+]!sm2!tm=^!sP'D!tm'Q!tmGD!tm=D!tm%R!tm2!x>NQ!x>GG!x>F!$e1$!v1%_!tn'E!v1Ca!sP'G!v1'S!v1GG!v1=!4q/$BT!v13!tP;b!s_'H!tP'U!tPGH!tP=H!tP%V!tP0!wYNU!wYGK!wYF!$\\$!ul8d!t{'J!ul'W!ul-!sY8e!sY'K!sY'X!sY'!vE=L!vE=!4l]$BY!vE[Y!vEGO!vEFX!'<y,!uj2g!t{'M!uj'Z!#8%%EQ!-DN-1O2O1SB[Q2?O3!sb&h!sb'NO1f1O4SB\!vF=P!vF=P!vF%]!vF[]!vFGS!vFF\!0lK1!uv-3!uv%^!uv/k!u7'QO1f4O4SB_!uv=S!uv=S!uv%`!uv16OQ1:!#EI0!sO&a!s?$!$$v'2\!$$v>!#Jr-!$F{'B!%i#,p+023p+01op!,?0$KQ7@!0C3$cp+01_p!$\g%1Wp+01Sp!%:J%1K!$%QKp+01Gp+01Cf~fzOOfvQ@5frQ!0eJ2p+02`O5!$'v,2]!$3]44V!u=+cO2SBd!$+6&4AQ=3!up,Bc!u[14p+02!uN$!$C1&!tg$!/zq$p+01\p!$l7%1Tp+01Pp+01L!u[PHp+01Dp+01@f{OOfwQ@5fsQ7Ofo!u^-1!'c#Kp+02c!{DGY!{DFbO:SB!--Z$q!$0B&v2e!-MX$v!yg/[!ygK!0TQ4p!#rA%1np!,F`$KQ7@QBap+01bp!$V}%1Zp+01Vp!%30%1Np+01J!w0P!$Cd$f}fyOOfuQ@5fqQ7Ofm!ye3_!ye1\!ye&Bb!$2]+4@!yM1!|&C!}J1T!}J%fp!|>~!|>:1O6Q1M!-Lo&!|<%!{gP!u@1!+v'$Bgp!{{~!{{>SB!1%j%3FQ24QBhO2!,8L$QB!1'5%BdO4O2QBef0!uk/_!uk0!z]/X!z]86!zb,!u}7W!u}%ip+01!xD$!zu=!u}PJp!zu-OOfyQ@5fuQ7Ofq!xB0!uz-!uN;Y!#5W'j!uQ17!zo,!uQ7!5Jw$Bkp+0!$<^$!zo=!uQPKp!zo-OOfzQ@5fvQ!0p211SBl!xB,!0zI%!}E&jO2!xJ$!uqD!$HV&SBm!uq18!{H,!uq7Y!uq%np+01hp!{H@!uqPLp!{H1OOf{Q@5fwQ7Ofs!ut1o!ut,o!ut0mO2O4!#8aMg!#8aF]!#8aE!5]y$!w8A\!|S8:!|X,!w57[!w5%pp!$G%%!|X>!w5P!#8x$p!|X+OOf}Q@5fyQ7Ofu!|V0!w2'!uN;!$@G'Bq!uQ1;!|X,!uQ7!-=a$B!,ZM$p!|X@!uQP!#8r$p!|X+OOf~Q@5fzQ!0sP11!yR0q!yR$!5Or$!#Aa4!$Kt$SBsO2SBtO2Q1r!v5B_!x]8=p+029p!/Z@$!v25^!v2%up!$>s%1ip+01ep!$b'%1]p+01Yp+01U!v2PQp+01Mp!%ur%1EOOSBvp+01AQ@5f|Q7Ofx!v84f0O!4R[$1f0QBs!{&$O6!um6Bt!u[1<!#3N+!u[7]!u[%wp+01lp!#3N?!u[P!#<A$p!#3N'O!xx$@Q@5f{Q7Ofw!xj5Bs!xb&:Q@5!#J+1g!#CCJ`!xX8>!~<,!u{7_!u{%xp!#Ci'p!~<;!u{P!#D6,p+01!0qS$1Bf0f}Q7Ofy!#C^2kO5i3w1bpB013wf:Q7:g04nCSByQ7!,`H/4!/j\%BzeSB{QB!0fn$!+'>1!vW$!~l%|!+'A$!5OG$B|O1SB}Q>xO2SB~!,8V8B|QB!/g:&B}O2SC0Q=Q!+o^%!5E<G!5Om$K!+ne3>yOBSC1O!zX$OO4SC2QB~!/3A14eO4SC3!/3D455O4SC!/3G55YO4SC5!,&|f!ve434O2SC6O2SC7O1SC!+e5$OQ45Q!s7%9O2SC:!+ob2g!#Sn%QO2SC;O1SC<!s_-!#n2$C=!,+/G{Q1YQ<ZO2SC>!5>t+<ZO!,mi$OQ<[O!+f-%SC?!s/'@!5>t/<Z!5>t3CA!5>t/<[O2SCB!+fX,3SCC!/5{:5:!,Vw%`!/5{$5:!/5{35!/Rz$O!+gq/!-2&Lf<!0CK$CDQC?Q=ci3x!5,#&!,[x$xpB!-,tbi3y!sz'!,]X$y!t$%i3z6cstr11!s6$zi3{!s6%!,]0${!sd$!+go~!+go,i3|3LV!tG%|!s9$UQ=deQ!~Y%!|N%!|;%!|$%!{mgC8Q!{84C<Q!znI57Q=_!4e5$=bQ5!5MH&1s!s='SCEO2SC!06L/QC>QC@QCAQ!z2>;!z22;!z25=!z28!/Yc/!tl+!-SU+Y!,_#$CGO1SCH!s<&=_!,eD&YQ:\!u3,IO2QCE!,x}1_!sL$_Q4}eSC!2fZ%CFQ1NQCE!5H0&!0Lw$!sn+KeQC!/[C%5!/Yx$!,v8-5B!,v815B!,g6&!u`%!s5%SCL!,v;2!s@$!/[C1CL!#33$C!4r`&!/[C'5C!sn&MeQCM!/[C:51f;!0N2/CNQ:kQCD!0NT-B!sH1OQ:mfC!}{&PQ4~f6!sO&G!sO1QQ51QCBpB1!s5$RfH!s[&SQC?!/\FA!,sU'!,sL+5O3Q5Z!,sq-!0NV$;BO2Q:pO3Q!,sM2SCT!,#'=!0N=$!+}W'CUf7!,#K?!s6'4Q:sO4!+~m52Q:vO4SCV!,:T;!sy,<0O4SCW!0M\<!,tr~1rQ5o!0Le>1;Q5nO!$?5%Q!0L_O!,#zZ!-@l$!,eu&O7SCX!+~YC!uy:!0PNU66!0PN2CY!vgI=`!vg366!,N0,2!vg+SCZ!,uiS!s=9=a!,%k_!,,;$6!,j$3=kO8SC[!teE!0NQD!,>tf!0N#,!,w_+SC\!,&^~!,&^/!,x&'2Q!0K|+SC]!,&j%Nf1!#8O%SC^QCG!0Lq+C_!#9`4f8!,w~$SC`!#7|'!#<4$>h!s]'a!s>&<;Q<<Q<=Q<>Q<;!#;8-!s+/SCb!sA;!,'FUCF!#:+%Q!#:P$CI!#:,%!s6&!,ON+5QQCEf?fAfBfKp+07gp+07op+083p+08;!/\&/!wg%!#Bu$!/\&$!#C/$@!s8-!#Ce-~!vY&CEQ1OO3!/[o$kp!,y@8!/\%d!-KT,!#DR%zp!#D8~!#D87p!#D1-!#@H%sQ79!#@\$!u}$O3!$x@/2f!#SB8!#Vr&7:!#Vr42p!4uZ$!#Yy%6Z!t6$`Q1dQ=!0p8$!-sn&+02hO2SC!$n]%21p+02[Q3U!#WH&!s\'Q3U!s]1gO2SCdO2fZ!$Dza!$sH&2mfz!$Dz5`Q!$Dz8a!$Dz8!tA'!sy%nf{!sy6a!sy,SCe!s|0b!s|57Q1MQ2l!s+$!5Dh$n!5Ex&v!#TY-j!#CK$0120QC!1y@%!6GK9!s[,iO2SCf!sS,!6GG5!+m4&!sU&O!#V#,CfO2Q36Q!6Fj'C!$Vf/!$3YOo!#f>Fe!#f>En!$Z#%!wM,30f}!wM6c!xH:d!wJ]mO2SCg!wM+!tB5d!xi/h!wkJlO2SCi!wkLl!wk2!xR$j!wn1!2l01!uUJn!yy-!uR5e!uR/k!uR?Cg!uCLm!uC2!~U$l!uC1k!z1Y33!z1Gi!z1E3!,3#$!v_E31O2SCm!vb>h!vb/n!y6I30O2SCo!vqK30!vq2o!}{3n!y14!uJ?2!y'@i!uG/p!y'@m!u8L1!u82!},$q!u;1p!y%X7!y%Gm!y%F!$ll$!vW5C6!vK>k!vK,!vH@6!vHL4!vH'C7!v=0!tJ5l!tJ-!xk1!z=C5O2SCr!taL5!x'2r!z=2!ti5m!ti5!xAN;!xAGq!xAF!,%h$!v,D7!uV$!v&I8!v&1!sl-!1%q$!v6Ap!v66!tFI9!tF<9!tFFq!tF3!wTN?!wTGu!wTF>!wT+!ubB;!ub<<!ubFt!ub3!4[,%pp!#?B%Bp+01P!s`6u!#5P-s!#?H-5!$bf4fAO8!$@v,!5@}$2SCt!19C3Cs!~{$!sR%CtQ!/Ru%pO1SCuf1!sV4!tg5x!#3l-SCv!$DFN3F!x-G|!x-FEO:SCw!#PS$!$DI$CuQ7g!u6Fv!u61xO3!sdOw!sd1yO3Q3m!sd&Cu!vj%!5mk&Q6Fn1!5ma5!u<$WQ6GQCvf!5mW$Q6HQCw!/1L$!5ev2!5mG$pQCuQ1`Q;s!#E&$!$P5&Ctf1!u9+5RQ2pf!5la$!uBE~!uB/!sj24f3!sjG!#|E$!sm16MQCu!s%&!v-$QCu!5ma$!v+2!5l^3pf!5m\$!tEHA!tE/f!5n4%Cuf4!sq%!0uy,JQ3sO4SCzQ3yO3SC{!ts+!vt%!ts%2p!5nSHpf!5nS$!tsHB!ts0!5o'&pf6!1D#,!#Pz$+01BO1!$Kd+!s7'2?O2O4!wd%2pf7!s_7C!s_3C!s_-!|+%2pf8!sa7D!sa3D!tB/6O!vh/!sL-E!s]3E!s]+Q2p!wP&9QC{O3SC|!#3u+!vSHG!yg1SC}Q!6X&-2!1j'%!#9/O!$X-Fp+01L!#4&ETO:i3}6Hpi_lopB113}i3~4HHB!$uW$!6@H%!sW$Z!v&&8!v&$f0QC|Q6O!|+${!z@$!v8PH!}h3!0S<5!w[-I!wl3I!xK-!vbUV!vbJM!vbFUO:!vX%!vP'012VQ!xX1!uI7H!uI3H!uI5g04oVSC~!#K?@Q!#K?+SD0!w69I!#<s,D1O3!sr'nf!sW:J!sW$SD2!sZ&3!sZ,!tN3S!tN,f1!5ED&pB112]SD4!u<%oSD5!u<AR!#MU,!t</!tp<K!yY/!s|;TO2SD6!tm;f0O3i405lemm!xG$40g050`SD7Q2nQD0QD1O3fLO2QD4f0Q6Ng051BSD8Q1E!sH$2Q6N!6'[%!5|}$jO3Q9s!sE&6N!sE23xO3Q40!s4%O2!{c$2i416Hlive2pB2141!u?&6B!u?/PO2O3Q!xy&!$[K6!v1$!yY&SD9!$[Q4!sG&O!%1j'SD:!$^L%p!tA%f0!/{o$D;!t-:M!$\V;!sD&!t',!xx5<O2Q!xs&!u6;L!t-@L!t-/!u0+!t{<N!ss@N!t{?f0!yH%40QD7!t3$!vH%ffO2QD<f0QCzg051\SD=O!0IP&D9!0D_+Cz!$jT$!~a-CzO3!wP5!$9C-5L!$9C$D>eSD?QD>!$9C/D6O2SD@!#Hu@!wM$!{~-2SDAO2SDBO!$9k&D@O1SDCQ1QQ!6b+$DAO1SDDO2SDEO2SDF!$9~8D@QDC!$9~%DCO2QDBQDE!6b%QLQDAQDD!sm'DO2OBO<fGO4SDGQDF!$<+93UO2O2SDH!$<+-DHO1SDI!$<+$D!0<Y9DHQDI!t='IO2SDK!$<+%!$;?%3=O4SDLQDJ!$;?15SO4SDM!$;?5cO4SDN!$;?46!u=$O!$2PSg!x;?X!x;1PO1SDQQ!$:['D!$iU$DR!$<-Ic!vg%SO1SDT!sm-!$f{$DU!$<$9p!225%DVO1SDW!s_-V!s_%X!$4;F!$3]Fi!$/h$DYQ!$3`'i!$3`4k!$3`5SDZ!0fH45l!$2'4m!$2'2m!$2'0!/$#%D[O!$2'2m!$2'4D[O2SD\Q1NQD[!$2-3!/#w$SD]eQD]!0fKV!$1]'D!$1]/D^QCRfE!$1Q$D_QC?!}3,1!1mX:!-|k$b!$-eD!0]KV!-k<$!1k^'SD`!-'LF:EQ!-yk$!->5,O7SD!$&K+Da!$#\T!v&0!#7B$>Q!-N:%Q1Qf2f3O2f0!#XC$!sE%Rf!1KW&Qf3f4O2f1!yv0!#}q7f0Q3rQ1JQ2?!#8#+2<O1f`!1lg/!#|~T!#:l42!%HZ'!2E2$!6yU$!sD/O!0ZB'!#}EF!$BwN42!$BO$!#@,$!s+$!#}I~!#}I@i434Hbd!uT$4!-ad$!0FR%i443Dpi!s?$4!#>O6J!va?1J!va%g053CSDb!-xh$56p+01e!#]E%!5K|%DcQ7Rp+04!/}q$!-xg%!#=W$!sG%!09F&0O2SDeO2!~}$eQ1QQDdQ45Q;hQ7RO1SDfO1SDgO2SDh!z-$+06]p!%^],3Yp+058p+01g!#^x/!4{I%DiO2SDjQ7g!$sv$!-Rd&Di!{e$`f!/e0%!0xV$!|,$1SDk!#?\/M!#?\%leSDmQDl!#<s%DH!#?QDN!#:<0nO2SD!$DD%DI!#?I,nO1SDpO2SDqO2SDr!#=C>DKQDoQDq!#?ATnQDp!#>&&p!#?A%HO4SDsQDr!#?A:V!#;X$t!#?A/tO1SDu!#?A%v!t|:tQDu!t='uO2SDw!#?A1>O4SDxQDv!#?A2TO4SDy!#?A5dO4SDz!#?A5!u=${!#?ApY!x'1|O1SD!$R/&45QD|!#=q$~!#?AId!vg$E0O1SE!6qP,E!0J^$E2!#?A=BO2SE3O1SE4!s_-!-:`$E5!$TFGgQ!|Z$E!$/O$OQ!|c$E7!#?ZG!#?4$SE!$VL%!s9$!#?Z$D\!#?H/E9!-hx;5Q!$GF/!-qZT!$Bb9>W!-W4:4O6SE:!$>J,!-qdJ!s+$`SE;!$<4,!//^+3}!#;C$f2O2Q!-qo6!$9u$SE<!%>~%eQ19fVO2SE=Q1Q!#4M$62!#4M$E>!wO$O2QE=!s=$fU!/%7/!tx%!->4R!#:6'5!#:6$3pB214!u`$!#:<~!#:<Fp!#:4,!$jP%DjO2p+05KO6Q6GO;i463HyqpB0146i472!s2&7g054YSE!25z+QDd!/DM+!#8o%B012]!#:7+O3eO7!19?+eQD!3z\$g055fSE@!%jO$!{M$1!3+/%!#gl$p+01PQD=Q!#Pw$!#N<$!#Lv$!#Lc$!#LP$!#L=TDQQ!#KT7DTQ!#J}3DWQ!#JXfDYQ!#Ir1!}P4!}J7!/h[-!$LUA!-]b/!0atG!#og$!0a`%1JO1SE!z{%!{_BSE!{D%!$A3E!{R~!{RU6OQ2}!1XaA!s%~!s%~Q3[Q;D!0+R2!s$~!s$HSECQ2!#=D$Q!-N9$f0O1O2Q3!%wc&:SED!~<&!-^w'!sO$QECO1SEEO2SEFQ1WO2SEGQ1`Q7?!s4&H!-^u@EFQ7?!-^ub1J!t\$!#9x$JO2SEIQEEQ7>!-^{QECQ7>!sn&7>O2O<OBQ1WQ1W!t''!uI$JO<SEK!#5>~!#5>~!#5>~!#5>+!-Xg07>O2SELO3SEMQ5sQ;\!#5WM!#?2$!si%NQ;c!#5c&Q!#5\J!#40$!#5\~!#5\o!-y{'1`QEF!};$SEPeQ;hQ7bO1g057=SEQ!5ph8!6+L4!5pxfOHO6p+03oO<!#>_+!3CK+!#>Z'!#Pk%7?Q7d!#>Z+QQD=Q!#Ou$!#MU$!#L7$!#K|$!#Ki$!#KVTD}Q!#Jm7E1Q!#J>3E4Q!#IqH!#IXF!/cS%!#IU'j!#b14l!#b15!#?:~Q5sQEM!#?:OQEN!|VT!zp%!#?4~!#?4{g058OSESg058oSETO1!#;8+7?!#;88U!zr&!#;8'!sO$QESQ1RQ1jO1SEVO1SEWO1SEXO2SEY!#8o%!7Ju&7?g05:@SE[Q1OQEVO2SE\O2SE]!sO&^!#;cAYQE]!#;cb7?!u/$!#:s$?O2QEXQE\!#;`RW!sZ&1r!s],ES!sL/!se$Q!ua$!0A>']g05:]QEVQE!7Q=&EVO2O<!#<H,!#<=$_!~y~!~ygg05;J!x4,`Q3!&;E$N!s:,a!#^E$QE\QEV!%c/&1`QE!/BI%Eb!sG,1O!$@I$SEc!s5$r!#4%Gl!#4%1l!#4%4n!#4%S!/$R/!#VjT!#lO9!#W%9E!2g\D:D!#>s%!vt%d!-sV+!/0hVEdQ5s!/fw,;b!-tI0!#@SDEMQ7w!#mn$!#@E'!#XkNpB!/+X3!yR$!6OS%rf1!yE-Ebf!%nR%!#H2$Qf1!#A0%e!#n3$Qf1!1k8$Ef!#mi;!1Ii,!t/$<!z,$QEaf<Q1Jf=!#mg-!$il$2!#P7-!#Y#%SEg!s/$!$jSAi483z!78+$48i493H!s3&9p!#B0~!#B0[!#7n-E!7DC$!#8E$SEh!#BB$dO1SEig05;l!6CtKEj!#AW$l!#AW-!#A?%!#AW-9p+01h!1ki$!#AW+RQD=!#je/N!#je$EkeSElQEk!#je&t!#jeDO!#e`/EmO2SEn!#je%u!#je+EmO1SEoO2SEpO2SEq!#hg>DwQEnQEp!#jeSEmQEo!#8G&o!#je%IO4SErQEq!#je:W!#5p$s!#je-EsO1SEt!#je$Eu!t|9EsQEt!t='tO2!#jb1?O4SEvQEu!#jb2UO4SEw!#jb5eO4SEx!#jb5!u:$y!#jbpZ!x$1zO1SE!02u$!#i:$z!#i:$|!#jbIe!vd%}O1SE~!sm-}!sm$F0!#jb=CO2SF1O1SF2!s_,F!|9$SF3!#GodE8Q!#iuBQ!#G7c;`!#G7P1Qf0Q;?O2SF4!#GARF!sy%!#GA~!#GAv!#3b$!#F^$;H!#Ej$F6!s4$N!s4&7!#Ex@!24_$;X!#CR-F8Q!~=%!|z%!|g%!|T%!|AUE{Q!{X8E~Q!{%4F2Q!z\~!z\k!2'2$!#XPRQF4Q;MO2SF9!#XQUF!sG%!#XQ~!#XQ{;H!#=5$F;e!v%&;@Q;i!#=L&F<ep+03_!#<g-h!2%:+5=>SF=p+05:p+01i!&ZT%_p+01Sg05>cSF>O6Q!1]o$iO1Q:P!%{<$p+01j!$'Z,PO1frO4!&/>$!sC6Q!%|1'rO2O1SF?O4fm!$%z%2!yI$!sa+k!sa-Q!&#v$!x^$1fyQF?fnO6O4!2$[%!tT9p+06!&cB/3]p+05<!t'&!3&/15!5lS%F@O2SFAQ7gQ5]g05@ISFB!&tg$Y!tw&F@Q1rQ:A!t]%SFC!#?~/Q!#?~$FDeQFD!#=U:!%5&$FE!#@:DR!#;8/FFO2SFG!#>1'FEO1SFH!#@B+FFO1SFIO2SFJO2SFK!#>D8FEQF!1X`&FHO2QFGQFJ!#@JSFFQF!$C5&FI!#@J%LO4QFK!up;Z!up%L!#@G-FLO1SFM!#@G$FN!u%:LQFM!t:'M!#@G3BO4QFN!#@D2X!1dw65h!1dw66L!1dwU!#@;?]!x%1OO!$',,FOO1O2!#@5Ih!vR%P!sg0P!sg%!#@/;!y@$Q!sY0Q!sY%!#`rhn!#So1n!#So360!#`rW1!/~CtuQ:D!/DS,FR!$'KSSFS!{x'EQ1rf0f1O3SFT!$'97SFUf!3,6%65fSO!0``4!#9w5!s+$!#AT~!#ATv!$&Q$FA!$&Q$OO6Q1rQ:LQ5]QFBO1f0!0{m$!6Hu']SFVO<!&s_6!#7C4!sj&O7Q!7;?&+03Y!%iGI5R!%iG6!6[2$lp+02h!%iG5p+01RO1!&3B%p+02\p+02Xp+02Tp+02Pp+02Lp+02H!%iGN2Dp!0tr%!%mm%OOp+024Q7:p+020!3T7%!3zr,O2SFW!v4$fb!%?|/3YQ6t!uz06q!sN$!~9$!sZ&O5Q!7,NC!$e;4_!$e;IV!$e;EZ!tq6^O1!ww?S!ww8!v]$mp+02i!ww:S!ww'ap+02]p+02Yp!6Wm&Qp!1|l%2I!wwPEp+02Ap!%uC'!ww%5!ww&1!ww&!&3#/!uO$!'\$&7!+RaI!s/y!&BP%!6B'+!vR$g05ASSFXO2SFY!wA0!181%FZ!wD/!5r//!sT%6[O2SF[!,-m&!+KR$Q7E!ss+Q1J!#bq$F\O2SF]!w21!sM,7JQF\!7%1/F^!wK1!4R{/2!3j8%2AQ!6$5>FZ!3|21!6$5%FZ!&Mi%!sN&1JQ7S!#xi?!ys+cO1!#xqp!tW%!3pc:JQ7?O!2$l%F_!z=$!6{%%!3bV%!s8+7iO2!s$/!}1$!59_c!s-&!6LsS!~=$g05BcSF`f!6y[,!~H8!&>#73!}z$np!7LF$!~H8T!~H'bp+02^p!0rI&Vp!7Om&!y;$!&>:O2Fp!/kB%!%{3%!z/%6!~H&2!~H&!&;p,!6yx,!uT8U!uT83p!6zk&k!uT:U!uT'cp+02!xk$[p!0gs%2Sp+02!th$!&>7O2Gp+02Cp!0>O%2;!uT%7!uT&3!uT&!&<%,!uM$!6z8~!6z8f!#4m1!0f:%Fa!#4m;!#4b6!#4L3!#41@H!#41%D!#41@a!#419a!#41[f!#41~fQ!#3m$@!#3m3@!#3m~!#3mSSF!#?C$vSFc!$rK&2wg05D9!#@v+!vt$!6{Q~!6{QA8?!6{Q'8;p+03\!~n$!%`c$!6{T5!~Y/!7Z`'0p!7<IW!#3q8p!#3UD!t31!s|-!#3F7p!&DF0fl!#Xa%1vQ!#_l%df0Q!9Ee,!wo$1SFdp+07g!/<R&!v;$O2p+03LO6f;f9ff!#Y;/U!#Y;%eeSFfQFe!#VL:]!#>{$g!#Y>DV!#T;0hO2SFi!#W$+gO1SFj!#Y>,hO1SFkO2SFlO2SFm!#W;9gQFj!#W;&jO2QFiQFl!#Y>ThQFk!sm'k!#Y>%PO4SFnQFm!us;^!us%o!#YA/oO1SFp!#YA%!#t`9FoQF!$_`&Fp!#YA3FO4SFrQFq!#YD2\O4SFs!#YG5lO4SFt!#YJ5!u:$u!#YMpa!x81vO1SFw!#X4,v!#q:$x!#YSI!2J|$FyO1SFz!sm-y!sm%{!#YY=JO2SF|O1SF!$_n,F!$_n$F~!#Y_i6!0x8$SG!3v~+62!#Yb44!$va6G1!#YeA!3-d+69!%n;&8W!#WW~!#WW~!#WWD!%pU'7!7$n%f8f7Q!#3i$!|z%!{_%!{L%!{9%!z~UFwQ!z=8FzQ!yf4F}Q!yAgG0Q!x[E~Q!6~2+8BO!2:j-!#],~!#],~!#],8!x?~!x?~!x?S!%|D5!3Xo>!0~a'[!%Bb%!1<'@!&/m%!1<0@6`!1<0$c!s,%!sD2!s613Q:vO4O!1<=kuQ<!u,$sQ>e!&&F2!$k{:w!&0%Y!&'sB61Q<1!#zL'!$lo87O6!0Dxg>e!4&Z'!0T%-6gO2SG2!0T%-!t;fG2!4&pT!4%<D!757H!1OL'!2cb0!&,k]!&,_7!$XK$f4!$pR%!1N=$6o!0DA+f5Q5qO2Q!3Q{'Qf!32y%5|O2Q>k!sW%!4$j$1^!#<t2!s+>!&+pB!2TT'!&+J,6!#V3,29O1f`p!&\'%8Bp+08Jp+08Sp+08cO!#7X$!#n7~!#n7~!#n7?!'>G0!#Y7'Q1N!s91!wW&efhp$1Jf1!#i&'!78F5+03[!#j}8_!t&%!#Xa~!#Xao!1jk%G3!#Xa~!6t0%2!7%d@G!71}9G3!#Xa[d!#Xa~!#Xa&>!#Xa3>!#eP~!#ePYf0O5!/_s&p+03\!z~9`!z~~!z~w!1Ht%G4!z~~2!6v+%2!7';@G4!z~:4!z~\e!z~~!z~+?!z~4?!z~~!z~\1f!7;E2Fcf!7;E-+03]!{;9a!{;$!7;J?Fb!sn/^!sn9b!sn'!7;YS1p+03c!#{~IZ!#{~A!7<E~!7<Ek!}^2!26u%G5!}^~2!6sh%2!7$d@G!7<D9G5!}^\h!}^~!}^+B!}^4B!}^~!}^U!|O/`!|O9d!|O'!7=s~!7=sg!z}2!1X[%G6!z}~2K!z}&G!z}A!7=r9G6!z}\i!z}~!z}+C!z}4C!z}~!z}aa!z}9e!z}%!7??M1p+03g!#8FI^!#8FB!7@'~!7@'d!|A2!5}\%G7!|A~2!4kN%2I!|AA7!|A:7!|A\k!|A~!|A+E!|A4E!|A~!|AV!zI~!zIXC!zI9!6$%%G8!zI~2N!zI&J!zIA!7GM9G8!zI\l!zI~!zI+F!zI4F!zI~!zIS!#7b-e!#7b8!8Zw$!7BnN1p+03k!#7bIb!#7bB!7CZ~!7CZd!|?2!6'?%G9!|?~2!4xm%2L!|?A!7Jb9G9!|?\n!|?~!|?+H!|?4H!|?~!|?M!z8~!z8PF!z89!6,d%G:!z8~2Q!z8&MQ!7Dx>G!5q62!7Dx%G!5q6/?!z8Oo!z8x!7F-'!z8%I!7Eg0!s8+!7E]~!7E]M+03i!#7I8m!#7I$!7EbM1p+03o!#7IIf!#7IB!7FN~!7FN[!|-16!/'&$SG;!|-~2!6}N%2OQ!7FM>G!7Ss2!7FM%G!8Si/A!|-N21!|-yA!|-0K!7G<0!s8+!7G2~!7G2~!7G2i!z#+E!5{f0>!yrqT!yr&PQ!7F|>E!5{b2!7F|%E!5{b/B!yrO2!yryD!yr0L!7Gk0!s8+!7Ga~!7GaE+03m!#6r74!%;y$!7GfN1p+043!#6rIj!#6rB!7HR~!7HRR!#6i1!9TJ%G!7]o0@!{uq!7$O%2RQ!7HQ>G!7]k2D!#6i%!7]k/D!{uO4!{uyH!{u0N!7I@0!s8+!7I6~!7I6~!7I6X!yn2!2h<%G=!yn0!7I9-!ynfW!yn&SQ!7I5>G=!yn2E!yn&=!yn/E!ynO5!ynyK!yn0O!7I|0!s8+!7Ir~!7Ir=+041!#6]85!#6]$!7IwM1p+047!#6]In!#6]B!7Jc~!7JcI!{d2!+\E$SG!#?K0!7Jf-!{df!7']%2UQ!7Jb>G!#?K2!7Jb%G!#?K/G!{dO7!{dyO!{d0Q!7KQ0!s8+!7KG~!7KG~!7KGG!y]28!y]&?!y]0!7KJ-!y]fZ!y]&VQ!7KF>G?!y]2!7KF%G?!y]/H!y]O8!y]yR!y]0R!7L50!s8+!7L'~!7L'5+045!#6;89!#6;$!7L0M1p+04;!#6;H22!#6;B!7Lt~!7Lt@!{S2!/&Q$SG!7tv0!7Lw-!{Sf!7-k%2XQ!7Ls>G!7tr2!7Ls%G!7tr/J!{SO:!{SyV!{S0T!7Mb0!s8+!7MX~!7MX~!7MX6!yL2;!yL&!6MS0!7M[-F[!7M[3!yLS]!yL&YQ!7MW>G!6MO2K!yL&!6MO/K!yLO;!yLyY!yL0U!7NF0!s8+!7N<~!7N<,+049!#5q8=!#5q$!7NAM1p+04?!#5qI6!#5qB!7O,~!7O,7!{B2!/&7$SGB!{B0!7O0-F[!7O03!{BS!71y%2[Q!7O+>GB!{B2!7O+%GB!{B/M!{BO=!{By]!{B0W!7Os0!s8+!7Oi~!7Oi~!y;5>!y;&!8'X0!7Ol-F[!7Ol3!y;S`!y;&\Q!7Oh>G!8'T2!2Zw%G!8'T/N!y;O>!y;y`!y;0X!7PW0!s8+!7PM~!#5O$=!#5O8A!#5O$!7PRM1p+04C!#5OI:!#5OB!7Q>~!7Q>-!{12!/%o$SGD!{10!7QA-F[!7QA3!{1S!75/%2^Q!7Q=>GD!{12!7Q=%GD!{1/P!{1O@!{1yd!{10Z!7R+0!s8+!7Qz~!7Qzp!y&2!6S2$SG!6d|0!7Q}-F[!7Q}3!y&Sc!y&&_Q!7Qy>G!6dx2!7Qy%G!6dx/Q!y&OA!y&yg!y&0[!7Rh0!s8+!7R^y+04A!#5,8E!#5,$!7RcM1p+04G!#5,I>!#5,B!7SO~!zx5!6WZ%GF!zx0!7SR-F[!7SR3!zxS!78=%2aQ!7SN>GF!zx2!3kR%GF!zx/S!zxOC!zxyk!zx0]!7T=0!s8+!7T3~!7T3_!xq2!1Lo$SG!8@20!7T6-F[!7T63!xqSf!xq&bQ!7T2>G!8@-2!1|^%G!8@-/T!xqOD!xqyn!xq0^!7Ty0!s8+!7Toq+04E!#4c8I!#4c$!7TtM1p+04K!#4cIB!#4cB!7U`x!zg2!/%/$SG!6vQ0!7Uc-F[!7Uc3!zgS!7;K%2dQ!7U_>G!6vM2!2#7%GH!zg/V!zgOF!zgyr!zg0`!7VN0!s8+!7VD~!7VDN!x`2!1Q5$SGI!x`0!7VG-F[!7VG3!x`Si!x`&eQ!7VC>GI!x`2!2$R%GI!x`/W!x`OG!x`yu!x`0a!7W20!s8+!7W$i+04I!#4A8M!#4A$!7W,M1p+04O!#4AIF!#4AB!7Wqo!zV2!9Ak%G!8Ny0!7Wt-F[!7Wt3!zVS!7>Y%2gQ!7Wp>G!8Nu2!2$k%G!8Nu/Y!zVOI!zVyy!zV0c!7X_0!s8+!7XU~!7XU=!xO2!9@e%GK!xO0!7XX-F[!7XX3!xOSl!xO&hQ!7XT>GK!xO2!7XT%GK!xO/Z!xOOJ!xOy|!xO0d!7YC0!s8+!7Y9a+04M!#3w8!&3p$!7Y>N1p+04S!#3wIJ!#3wB!7Z&f!zE2!'DZ%G!73M0!7Z,-F[!7Z,3!zES!7Ag%2jQ!7Z%>G!73I2!7Z%%G!73I/\!zEOL!zEx!7[7'!zE%f!7Zp0!s8+!7Zf~!7Zf+!x>2!'H`%GM!x>0!7Zi-F[!7Zi3!x>So!x>&kQ!7Ze>GM!x>2]!x>&M!x>/]!x>OM!x>y4!x>0g!7[T0!s8+!7[JY+04Q!#3U8!%J9$!7[ON1p+04W!#3UIN!#3UB!7\;]!z42!/$#$SGN!z40!7\>-F[!/c~3!z4R3!7Du%2mQ!7\:>G!8`z2!7\:%G!8`z/_!z4OO!z4y8!z40i!7]%0!s8+!7\ww!x,2!9Cd%GO!x,0!7\z-F[!/b[3!x,F!7\v/2!x,&nQ!7\v>G!7A-2!3yZ%G!7A-/`!x,OP!x,y;!x,0j!7]e0!s8+!7][Q+04U!#338Y!#33$!7]`M1p+04[!#33IR!#33B!7^LT!y{2!&F9$SGP!y{0!7^O-F[!/au3!y{F!7^K/!7H'%30Q!7^K>GP!y{2!7^K%GP!y{/b!y{OR!y{y?!y{0l!7_:0!s8+!7_0f!wt2!9BJ%G!8k}0!7_3-F[!/`R3!wtF!7_//5!wt&1Q!7_/>G!8ky2c!wt&!8ky/c!wtOS!wtyB!wt0m!7_v0!s8+!7_lI+04!&M+84!&M+$!7_qN!~i$!&LxI2!&LxB!7`]L!yj2!&?&$SGR!yj0!7``-F[!/_l3!yjF!7`\-3!7L~%33Q!7`\>GR!yj2!7`\%GR!yj/e!yjOU!yjyF!yj0o!7aK0!s8+!7aAU!wc2!9@M%G!7Qg0!7aD-F[!/^I3!wcF!7a@-38!wc&4Q!7a@>G!7N22!7a@%G!7N2/f!wcOV!wcyI!wc/30!7b/0!s8+!7a}A+04!%\984!%\9$!7b&N!~G$!%[AI2!%[AC!7bnB!yY2!,\:$SGT!yY0!7bq-F[!/]c3!yYF!7bm-3:!yY&6Q!7bm>GT!yY2!,^^%G!7X,/h!yYOX!yYyM!yY02!7c\0!s8+!7cRD!wR2!9=m%G!8{U0!7cU-F[!/\@3!wRF!7cQ-3;!wR&7Q!7cQ>G!8{Q2!7cQ%G!8{Q/i!wROY!wRyP!wR03!7d@0!s8+!7d69+04!%Tx84!%Tx$!7d;N!}}$!%TxI2!%TxC!7e#<!yK2!7<[4!7e#/F[!/[Z3!yHF!7d{-3!7U4%39Q!7d{?!tf2!98]%GV!ti0!7d{-F[!/W_3!tiF!7dw-3>!ti&:Q!7dwD6!7#N%GW!{A$SGX!{D,!7dw%GW!{D/m!{DO]!{Dy!$]z/37!7e`0!s8+!7eV/GY!{G1!%L]84iO1O2SGZ!7eeO!{J$!%L`I2!%L`C{O:SG!/%'%!s+%i4:3ms!+G#$:!wP,lQGV!#4>1!,k-%GV!wx/l!wxO\!wxy[!wx06!7g:0!s8+!7g04GXQGY!w~1G!4>L$!|o:^!~W5!7g0-F[!/ZV3!|lF!7g+-!:5s'<Q!7g+7!x%'f!7g+16!,eB$!ww2p!ww%!sH%!,`2%!x%-p!x%O`!x%y!$Y5/3:!7gm0!s8+!7gcD6a!uU4q!uUOa!uUy_!uU0;!7hL0!s8+!7hB5+04!%H_84!%H_$!zc>b!zc5!7hN-F[!/Pd3!zcF!7hJ-!:-n'@Q!7hJ\1p+04!%JDI2!%JDBp!7i6C6c!y64t!y6O!&3{x!7jD'!y6%>!7iw0!s8+!7im<!u4J!&-1x!7j{'!u4%?!7jV0!s8+!7jL3+04!%A/851!{BCf!{B5!7jX-F[!7jX3!{BF!7jT-3!&lX%3DQ!7jT_1p+05!%BoI2j!{EF!7k@:!xpJg!xpy!%_E/3B!7l%0!s8+!7kw-9!$V'/3C!7kB0!s8+!7k81+05!%7s855!yICj!yI5!7kD-F[!7kD3!yIF!7k@-!9so'HQ!7k@_!yI$!%9[I2n!yIF!7l+-!7kt'!w=%F!7kO0!s8+!7kE/!sQ%G!7jx0!s8+!7jn/+05!%,F859!wfCn!wf5!7jz-F[!7jz3!wfF!7jv-!9dd'LQ!7jv_!wf$!%/-I32!wfF!7kb1!w5%Ip!7k=2+03Jp!7k=%!7k00+03Kp!7k0%!7j{,+05!${$85=!wSB72!wS5!7k/-F[!7k/3!wSF!7k'-3!%Vi%3P!7k'c!wV$!$|kI36!wVF!7ko4+03M!#6{$3Q!7kb,+05<!w#9@!w#C5!w#4p!7kn1F[!7kn3!w&F!7kj-3!%K-%3S!7kj=Q:HQF_!'3J1!#Ag%!-1r27!,6x&!-2?$!<XK25EJSG\!w+%1O3O3SG]!xQ$p!80V$r!6}V4!t7;!1IF'G^!t:7Q!t5%7!t5%!4Ts&!7In1!s{48!s{+_!u;&1Q:L!t&:8O1O3f1O2Q:LQF_f!7Iy-!7Im'!t14!1<-'G`!t1E;!t1$4O2g05Fi!sK:<!sK$5Q1JQ3sf0g05H=SGa!sA$QCzQD=O3O6!7+q,J!7Jx'Q3s!tQ'!7KN-J!7_%+7?!sG&!6UA07=!&|g$GbeSGcQGb!&yr95EO2SGdO2SGe!&|jC3>!&wX/GfO2SGgO!&zQ&GeO1SGh!&|j+GfO1SGiO2SGjO2SGk!&zd8GeQGh!&zd%GhO2QGgQGj!&|jSGfQGi!sm'i!&|j$p+029O4SGlQGk!uy;FO2SGmO2SGn!&|p-GnO1SGo!&|p$Gp!u2:nQG!'qk&GoO2SGq!&|s04nO4SGrQGp!&|s17DO4SG!&|s57TO4SG!&|s588O4SG!&|sp3I!xA1vO1SG!&|s,G!&|s$G!&|sI5T!|I%yO1SG!&|s,G!&|s$G!&|s=3!s_$|O1SG!&|s,G!&|s$G!&|sj7Z!&|s$H!&|s+7Z!&|s37\!&|s6H1!+tV47!7Og$!+tV-7^Q!+tV07^!+sf&!t'%!s5%SH2!+tV2!s@$!+tV1H2O2SH3Q1NQH2!sn'!+tV&7_!sq&4eQH4!+tV\D^QCRQ!+t>-!4PzU!7B?O!7o8H!++r+7SH5!7F',!t;w!+=k'O7SH6O6!&n_H!#4I&MQ>Y!#:T$;c!wj%!7AE'MQ1`!4ar%H7!5=\$Ee!sJ0!s++!&m^'f0ffQ1Jf`!''I5!+t?N!#9&-\!#9&$\!#9&'!6O@p!+?z~!+?z_GO4!#>@%6O2ei4;2Hn!sH$;pB0133!s+$!$;X$!7?Z7!sL-4Q;9QF_QG]O2ef6O6Q7fQ!#AY-O3p+08c!,Rz%5Cp+03Qp+01H!#A#+QG^!#D]$,!3'=%Cf0f3f2O<!,pM2!sf$!sa<O7!'^~/!sU&!tB1^Q7g!'W;$!t$2Dp+01I!#A`+QG_!t$?D!s''3R!s_&!1ZE%!#IVLE!#IVI<!#IVEV!,oI35Fp+01K!uG&:O1QG`!uG?G!s''3Up!/6E+!#D2%!%OA$O!/W,%!84l/!w#'Vp+01MQF_!x4+T!'A9+Fdp+09N!'@t,5C!'dH$3O6f<f8Q9!#iI$?Q7g!#<,-CO2SH8!,Z[,!s8%!'79$!#3n%!~'%!+h-'!~'%QD8Q9uQ3qQ!84C'Q9wQGdf1O2SH:!s6$x!t#/EO2SH;f1O2Q9yQ!s0%O2SH<O2SH=!sx&!sr%H=Q9sQH:QH<!7Cl+7!7Dj+!,@F%;u!uA/GO2SH!&<R%1`f1!7P='Q;!%^?%!|`$!/CL&ZQ1J!7Dq-!,C[&!'Xa+f0O4QGm!#;c+J!5M++1Q!v2&!t$/Q1V!5lg%!,B3$Gd!sb/1O!4}w&W!sY$+01e!#Gh/>!#Gh$H?eQH?!#Dj%Gn!#GKD?!#B0/H@O2SHA!#E+$Go!#GC+H@O1SHBO2SH!xR$D!#E7>GqQHAQHC!#G;SH@QH!<yn&HB!#G;+:O4QH!'z40H>O2SHE!#G%-HEO1SHF!#G%$HG!tp9HEQH!<ye&HFO2SHH!#G%1oO4QHG!#F~2E!'w967U!'w9689!'w9q3J!wk1I!'uu-H!%'?$!#FoHUO2SHJO2SHK!sj0K!sj%!#Fl;!tE$L!sY0L!sY%!#Ffh[!'w<07[!#Fc4]!'w<~!'w<0H!#CA+H5!#B7ZEN!#Gk$MQ!#A}'f!u60!#At-UQ1JfT!'F?~!'F?~!'F?D!'</%3O3O3i4<3Hy0pB014<i4=2!s2&=Q:=QH8Q!#96%!82T$!-u;,!#?E$MO3Q!7Ni$!#c=$!5|^$!+24$p+01_f=f9!7,_+;H!+le$HMQ!+n9$;@O2SHNO2SHOQ52Q!#Vm$;JQHO!sY'N!sY&PQHNO2Q;PQHMQHNQ!s7$!+;;JJQ1JQEI!7E9$HNO1O6Q!#U-$!#Se$!#SR$!#S?$!#S+TGwQ!#RC7GzQ!#Ql3G}Q!#QGfH0QH1!+;B_!,C7V!+;Y$!4Z@,!+U$?M!+Cd/!+<0F!xa%F9!#@0$`QENQF!8/n&!+<4L!s+$!+<1~!+<1x!6sv&F_!+<#%!7>-0!|d&O4Q;jp+03Xp+01O!}-%1_f>f:Q!7:X1F_Q3tQ!7:2?F_Q;rQ!79J5!78M-;y!,A3'7?!,>S$!#ah2D!#@~%QeQHQ!#^j:L!#DS$R!#A=DE!#<P0SO2SHT!#?@+RO1SHU!#AE,SO1SHVO2SHWO2SH!=6P9HRQHU!#?S&UO2SHYQHTQHW!#APTSQH!+dV&HV!#AP+@O4QHX!uv;M!uv%Z!#A\/ZO1SH[!#A\%\!u/:ZQH[!t='[!'_Q255O4QH\!#AY2K!#AY7[!#AY7?!#AYrP!x/1]!#@:/]!#AYM[!vR%^!sg0^!#AVA9O2SH_!sY0_!#AVna!#AV1a!#AV4c!#AVB!#a8$d!#a84e!#a82e!#a80!s5%SH`!#a83e!#a85`O2Q1NQH`!#a53!>2A$SHaeQHa!#a5g!'M-/!#9p2!5C&D!#_g9;b!75#]:E!79e'!4m9+Hb!#`aC!8Cu1!'Qd+!tYW!76A$!8Ff,!u-HEL!u-4c!5E0P!s+$!'Qd1Mf3!,RD'f2!75P$0O2QH!5i5$!sA+1Q1df!,Ww%!,X5-Q7>!,X6G!7T`$fa!#Dk$2Q1Jfafb!,X2kfXQ1dfWfX!|#%!#:<+!s7$!#bz~!#bz~!#bzU;gQF_!73H-F_Q<AQ<BO3!7zX$!72fU7@!4zR$Cp+01OO1g05I_!#IW%Yp!1F=$!$8`&3?!/|#$b!#?l$?f;!7PE-!sN1Q!+T#&!$Pq%O1SHd!x,0!sV1!#?O6?!#?O%eeQH!'ww&H!+QxD3@!#:/0fO2SH!#yt%HF!#?0,fO1SHhO2SHiO2SHj!#W]>HHQHgQHi!#>}TfQH!#zS&Hh!#>}+;O4QHj!#>}:!+:B$Hk!#>}/kO1SHl!#>}%!'yV9HkQHl!t='lO2SHn!#?$10O4QHm!#?$2F!#?$7V!#?$7:!#?$rK!ww1o!#=d/o!#?$MVO2SHpO2SHq!sj0q!#?'A4O2SHr!sY0r!#?'n\!#?'1\!#?'$H3!#>qA_!#>q4`!#>q2`!#>q0!s5%SHs!#>q3`!#>q5sO2SHtQ1NQHs!#>t3!#A1$SHueQHu!#y'n!s%5!'nE2!8H],!8G~7Q!4xU=!s+$6`f8!-xV,Hv!s5/!8GP1:!sC0SHw!s5/!-xCA8!s65aQ1rf8O2SHx!se$!tG/3!sq6:s!sI0!s22!t+2:x!'oxK!#|m9!-yBI6c!-yB5CZO3Q!7WkO!7QV`!-vp&7!/{a$Hy!#A]$!#B=+Hb!'nsa!,-Z$Hy!'nhI!7Vpa!-|z':!$-,$Hz!'qK+6c!'q@l~Q5sQHz!srg!'tZ$!8f74!xG:D`Q!#F9$O!4{\oi4>4__x!sL$4>Q!#3M:!-x+'4!#5|'f8!4{B$!#5c'!#Fu+f7!#Fn11V!#Fn&!sm&3f8O3Q!7Us$8Q;!4|1&bf9!'q}$!sr+7!t5$9!sr+9!#Gb$!62-H!$'_7!'r?9!-x1,4>!8Dv&7!6#N%2?!#8S%!6#x%!#yh%7oQ!,U-$!#;6'RO!&vD$!#B_&oO1f?p!+Wj%3Np+0:Ep+0:Mp+0:Qp+0:YO!#GY$!#ICb!tC-e!#DT03HO2!$G1$!#DQ6eO1!#Id~!#Id~!#Id^!#G{1HdO3eO9!+t4+!#Hl6O4p+08T!$$O&L!s''3Zp+01Qp!+t727!&:3%H{O2SH|!+t7$!+d|$4!$$9%H{Q!+s{07@!#Hj%}eQH}!#Hj&k!#HjDA!#Cq0~O2SI!#g#%Hl!#Hj,~O1SI1O2SI2O2SI3!#Fl>HnQI0QI2!#HjT~QI!5;T&I1!#Hj+<O4QI3!#Hj:IO!ta$4!#Hj-I4O1SI5!#Hj$I6!t|9I4QI5!t='5O2SI7!#Hj11O4QI!85#27G!#Hj7W!#Hj7;!#HjrL!ww0I8!#GK-I8!#HjM!,8O$I9!sg09!#HgA!vD$:!sY0:!#Hgn]!#Hg1]!#`l4_!#`lB!#qC4FSQ!+qG+7d!+qG~!+qG~!+qGMH|O2p+07>O6Q!+q#3!#43;!+q#'!7bW,!$6V$AO1Q!=<b,p+07A!#3x$I;eQI;!}R&I4!#3xDB!{#1<O2SI=!xb%I5!#3x+I<O1SI>O2SI?O2SI@!}z?I7QI=QI?!#3xSI<QI!,h[&I>!#3x+=O4QI@!#3x:JO2SIAO2SIB!#3{/BO1SIC!#3{%!$269IBQI!-G}&IC!#mf32O4QI!7fM27H!#3x7X!#3x7<!#3xr!-J}0IE!~\0E!#3xMX!#3x$F!sg0F!#3xA6O2SIG!sY0G!#3xn^!#3x1^!#Ua%t!#3fL!+9J2!/M3+!=BI0!/M3$!=B6%!#Sg/g05K6!s-&_!sl$YO2Q5X!/Mc&!8ts;!=AQf!+=9<!+@V96!+@VF!/E4q!+Bu\6k!#ljG!=@x$!7kR1!#ME]!+?P3!7ks'5O2Q>uQ>vQ!9@i%NQ1OQ3Rf5!/WB$IH!#5d%H!7l08!#KkN!+>~%!+>{+7eQ2?p+09fp+09np+0:Cp+0:Gp+0:OO!#;X$!#;^~!#;^~!#;^><EQ!7m807B!#:_%IeQII!5}d&[!>/k$IJ!7m@'1Q!7mC%!5Mx%IKQ!7mH<IJQIK!,fu%!#9y'3[!#9s&r!,Lo$!ss+!#m0$g05LH!7m;'O<!7n,%<IO<Q!7m9$!#9~9KO2SILO2SIM!#<fDD!#7m0NO2SIO!#:Z+MO1SIP!#<n,NO1SIQO2SIRO2SIS!ug:MQIP!#:m&PO2SITQIOQIR!#<yTNQIQ!sp'Q!#<y+?O4SIUQIS!#LD&R!#<b'HU!#<Z%V!$,K>HY!#<R14O4SIWQIV!#<U2JO4SIX!#<X5ZO4SIY!#<[5>O4SIZ!#<^pO!wo1[O1SI\!#;E,!0%D$I]!#<dIZO2SI^O2SI_O1SI`!sp-!/v}$Ia!#<m=8O2SIbO1SIc!s_-b!s_%d!#<sj!#jC%Ie!#<v+`!#Ip4b!#Ip5SIf!,PT`!#b69!7s|I!5\+$!7sqO<O!#3\$f1!#3[-g!7sw9SO!+`3~!+`3~!+`3B!7tO1!~9$~Q;CO2e!#5C&n!#KD+O2!sA%O4Q!7tq~!7tq?pQ3!/|@%!#M'+71!/0K6!u,,!%8N-!s1+Q!7u9;6[O4SIh!sg&C!sg$!s2%BO1!0xg4pB013>!uz&2!7u<KF[O3!%%&$!s+J!7u6=Q!7tcM!7tA$<!1Ux,1!7sf26[!0bn%SI!1>'$]Q!7sN2!vB%jQ1!0\P01E!|l$_Q6[O3SIkQ!7rv-SIl!0Rk<1!tF&SIm!-sA$!7rf+SIn!xK:F!#HX$O2!s$,!sY$!3#b&!7ru5!7rr~!7rrR!7[7?!/[]\!7r^'!vC%lO1!7re&!z;&P!z;$SIo!7\>M1`Q6pQ<wO2SIpQ<}Q!7mEJ1!7mEm!5]3N!7lYN!yt84@!#3AF!#3-&4B!#3-+4A!#3-<!}^^!}C%!}'%!|Y+!|&;4EO1O3SIqO3SIr!|0Of!5h?'!7o'3!7nX-=8Q6pO2!7Xh$Is!sE$;!s+$>!s+$B!1&K3!7l`$!tl%?!vm23!vm3@!vm-?!vm7O!5d|5!s-&!5iX0!%QG'!s+~B!7b|~!7b|~!7b|X!y+$!7jP~!7jPf!#6?kk!#6?,!#62O!#6#$=F!#6#~!#6#~!#6#J?!#6#OA!~8-@!#6#~!#6#ID!#6#$t!#?-P!#5|C!#5iS>!#5iB?!vW->!#5i~!#5i~!#5i~!#5i~!#5iBQ!7qbG1p+05O!~E~!~E=!%Lp2!=`'%IuO2SI!5Dz6!%L\D!#tw&Tp!5l1/!#Hz8H!#3'N3J!#N4,I!#3'~!#3'H3M!#K0Tf!6'?:I!5Gm,!5o$6!7tU3!%+f+N!/et&1!7t^/!s@%!#Bn+Q!#NI'!81|+!se1!7t^2!sC/!7tX+!#]]2NO2SIwO!81W/!#5&3Iw!#5&'3G!#5&A!y+&!sS+!#5&\!|b8!%4N4F!%4NE`f0!|;3!'7;%IxO2SIy!%V30!0ZK,!%V9'p!0oF,!224$fk!%V?H!22S%p+03ep+03ap!6-c$!|x%O!yN'5J!%XG8NO!,\n$1`Q!7vF$T!uA$KQIy!7vF2FYO2SIzQ!7vA,!7v6'IyO2SI{O2SI|Q!7uc,FXQ=]g05LlQIzQ3{QFX!#l=/C!#l=%}eSI~QI}Q!#g[$!#fg$!#fT$!#fA$!#f-TI\Q!#eE7I`Q!#dk3IcQ!#dFfIeQIf!7^zM!0So$!#co2!$K-%!#ct'!6XE]!7v<7!7u|&!7ui5J0O2SJ!,:q&SJ2!t4AJ1!7uiS!t0%3Q1NQJ0!7ui1pB!0VbPSJ!t3%!#de9!0VY&pB!,4t~!,4tY!v'$FXO2Q1NQFX!7^5&J5e!7vA&!|W$!%?L&!7vA=7!'><%J6!#9],!7vA&IxQ=fQ!|i~!|i~!|i7!#mK?=gQ!7re-7g!7dP$7h!$Gq'Ip+0:Q!7mx5!#{w~!#{w~!#{w2I{Q3{QIxQ!#6L~!#6L~!#6Lc!7sm47jp+0:;p+0:Dp+0:Lp+0:T!xs/!0c_fp!#3x~!#3xkIx!#3x$Ix!7tE8!yM~!yM~!yMf=lQ!7pb+:P!y9%!$D_,!y9~!y9~!y9N!7q#=+05O!#DI$!#HF$CO1QIy!%Sv-Q1!0AG<ILO!07i;!st$!$%p+SJ7O3SJ8Q!06F;IAO3SJ9Q!01nG5JO2SJ:O3SJ;Q33QIB!$0?/J7!#;w$SJ<O2SJ=O2SJ>O2SJ?O2f8!7sL%J?p+02KQ:PQJ8QJ>p+02G!s4$9QJ=p+02C!s4$;QJ!$-w$p+02>O!7sL2F[O2Q!7sGHXf!7sG0+05Nf!7sGRIxQ=p!#>6~!#>6~!#>6StQ!7k8M7g!#8g&8?!#>W1!7k87!#>_~!#>_~!#>_:p+07A!7kh'IxQ!7kG$Ix!$u=0QJ6!$u;-!s5$!$u9&!s3,!$u4,!s;'!7kG77!3]r$SJ!9Lo%J!?</%JA!$2=/Q=zQ!sI&Q!7k767!'V?%J!0qA%J!$=E%JC!7g=2Q!sI&!7k247!'QI%JD!$I{%!7gF-Q!s<'!7k,-Iu!s:%Iu!ue,\!s<+1!7k,+7!'Jt%JE!sA+!$y9$J!vz1p+07K!$y92K!v~,!s5/!$y61K!w&7p+07!0sm$SJF!vw&F!vw3!sK,!7k,47M!sd&!-Uz%JG!7k,5!sK&!7k,17N!ve6!s>-!7k,07!7jE$!s0$!vk-!s@,!sP,P!s6+>6Q>7Q>8Q!7j-07S!#V;$JHeQJHQ>BQ!7^G,7U!7^G/9k!7^G6!|-$!/dv$h!s+$i!s+$j!s+$!0ca:!~\$!7]vCJI!|y,p+03SQ>F!#Yu8g05NASJJO3Q>G!sI9QF`!7^,,Ix!vC$!&Rl%p!3=<$!7^,-`Q1d!#`T-KO2!-&{-Q!7]w;!'f&%Ix!so:JO2SJK!sr/SJL!sP'zQIxO2SJ!%t2'Q!#3Z'1pO2SJN!|`-x!yK,SJOO2SJPO2SJQO2fOQ:PQJLQJQ!%k%2UQJKp+05:O6!sJ$MQJP!#;&~!#;&~!#;&R>PQ!7[q%7g!7[q,:8!/Y`lp!#:J~!#:JV:PQJNQJO!xR~!xR~!xRVTQ!7Z&+7gp+0:A!$i'~!$i'~!$i'EJI!#GK'!#?|+!7ZZ&+05J!#K:$I!{S%!7ZZ+!#5V%!7ZZ-!#5;$!#^:1>V!sN%QJ6!/;='1!yb~!yb~!ybVXQ!7Y1+7g!7Y18!yf~!yf~!yf;!x{-JO2g05O!>@?'Σ!yg'56O4O6!#G,0=5Q31!s+$!90M+f0O!90C,!yR$V!yR&;JQ>]Q>_Q>`!y^~!y^~!y^O1r!s%3!7Y+4!%:|/2!%<V=6!76W$!7YC:JR!%=>,!7YP=:vO4SJSf!7YAv2Q:!2D`$JT!%7kg!%;L&JTO!7459!7VZe!7Ta47gQ4!7Ta+DfL!#iy2!t9%!~e~!~e~!~e:!%k^'J:p+05B!#RB'!7UC,!$%7,!#9#-!#8c~!#8c~!#8cP!9xBNpQ>m!$t23SJU!~Z8!1B?3:v!7A{,!7UA6;~!7B=8!~Y%|!1As<O!7US~!7US8!%E-+<3O7Q<:!~rctQ1rQHzQ>q!%ag1!#3qe>!t~$!7U`~!7U`8!?8}-!u3V!7U`$!%Fk4!7U30!1>YmB!9tFB1MQ1MQ?3f7!9t&,df5Q3U!%E6$SJV!#RE%3nf8!9t>%!7BS$<>Q1`f9f:!s]%3U!7B=M!$@Y%!%DpL!7UJ;Q=K!7UM07g!#5V-nO2f!?79'!#uz$!#d9/!7U^$!#8@$!#D]~!#D]~!#D]>6pp!%5B%!#C]'!#W\%P!7V6$JW!7V6-IP!$l$,JX!7V6EJWQJX!/aZbIP!s%$T!7V6-!7U;,>{O<!#:V~!#:V~!#:VN!}Z:rQ!#:09!#Da08QHw!:|I;8Q:s!%ZD7!s6%Hx!%\70!#:k5!%]-$!#;?$!sT2!s}7!#F2r;>O2SJY!#8;J!1Tt9:!#9TF<LQJYO!7Up,>cO2SJZ!$7g+!#:`_!;=G,>~Q?0!%Y?K!7Vof!#:`a!u,+JZ!#I`:!7U|0!#:kj4>!#:q%!|4>1`!;M/%Q1Mf!@1[$QQ44!%YM'2Q1`f2Q?!7i5%6Q;fO2Q!:vn';!#5\&f:f;!7im-f7!#5k+f8!#;&|4>!#;0$!7VM@Q4F!#;1-|Q!9]Y2!#;=%O2O1fBfMfQ!#;;5lv!#;;~!#;;~!#;;?!7WC'=!7WC~!7WCQ!$Lc1!4<Z'J[!$Uu_Wp!3h+$!$Uu?K!#L?$\!$UxKM!$PH,L!$Ux<SJ]!$U{~!$U{/P!$U{TSJ^!$U~;J[!$U~,\!7Z?+J!3JY%!$V%@QO2O3SJ!#z7'!$V+/Q!$V+-SJ!3Gk'!$V/2!sk&b!sF&!$V23!sF&!@`j$!$V5;QO2SJd!$V50SJe!$V83Jd!$V8+J!$V8B!yG&f!sV,!$d?]!&gg$3!|r~!|r4JEO2SJg!|h`Up+01Z!|hBI!$__@!v`Ap!$_M~!$_M4N!xC%h!$_PQ5!7`@9Jg!|P-Z!7`@;!|M7O!$_P;O!$_PFO!$_P>O!$_PDOO2SJi!$_PAJi!|>,H!xG24!|>3I!#6-,H!|;K!$_%6HO2f4f3Q2<f2O6!7aQzFYQ!#9mpJ\QJ]QJ^f7!7aM%!#6E,!7aM%!#6'$!#5d$!#5J$!#50$!#4YQ6Q!#4DN!vS/!7a[L!7`t8!#=W1!4M<'Jj!vh`Xp+01]!#3mAL!$lNON!zL-M!#4#~!#4#IQ!$lNU8!7cg9Jj!#3|,]!7cgA?:!#3|-R!#3|;R!#3|&!7co0?<!#3|-R!#3|0?!#3|/R!#3|,??!#3|7RO2SJk!#3|BkQ?>!#<s+!xV07!xV3L!xV-K!{sC!#3t6LO2f8f7Q2<f6O6f!7cXV!7bq8!|:2!4OH'Jl!|:`!84l$!#3|+h!{yLP!#;B$m!s5&O!{|~!{|KS!{|V:!7eN9Jl!{|-_!7eNA?B!{|/U!{|<U!{|+!7eV/?D!{|/U!{|2E!{|/U!{|/GQ36QHK!{e@HJQ?F!#4t+!xB0:!xB3O!{e-N!{eD!uu,H!uu/V!uu<V!uu+!7et/?J!uu/V!uu2K!uu/V!uu/M!uu$q!uuApQ?L!uT,!uu0;Q!z|A!uc,!~H7PO2f<f;Q2<f:!~H%!v&%N!v&/X!v&<Y!v&+!7e</?P!v&/Y!v&2Q!v&/Y!v&/S!#5w7YO2SJn!#5wBnQ?R!u~&R!vA2>!y83S!y8-R!vSB!um7Z!um+!7eq/?U!um/Z!um2V!um/Z!um/XQ36QI_!$}w@^Q?W!u5,!uV0?!uV3T!uV-S!uV?!y%7TO2f@f?Q2<f>!y%%!uu3\!uu+!7eK/?Z!uu/]!uu2[!uu/]!uu/]!xd8]O2SJo!xdCoQ?\!u_&V!v42B!v43W!v4-V!v4@!uI,^!uI/^!uI2_!uI/^!uI/a!uI8^O2SJp!uICpQ?`!u$,!uI0C!uI3X!uI-W!uI=!xU7XO2fDfCQ2<fB!~X'1rQ?b!uh/`!uh2c!uh/a!uh-<z!uh8aO2SJq!uhCqQ<y!u;&Z!uh2F!uh3[!uh-Z!uh>!u&,d!u&/b!wl/f!u&8bO2SJr!u&CrQ?e!ta,!u&0G!u&3\!u&-[!u&;!wj7\O2fHfGQ2<fF!wj'<^Q?g!uI/d!uI/i!uI8eO2SJs!uICsQ?!u$'^!uI2J!uI3_!uI-^!uI<!tc&k!tc8fO2SJt!tcCtQ?j!tB,!tc0K!tc3`!tc-_!tc9!w+7`O2fLfKQ2<fJ!w+$33Q?l!u&8!'pg$!u#?!sS-iO2Q?!#=2&b!u32N!u33c!u3-b!u3:!7fyT!7f:8!#HU1!7=W'Ju!#HU^60p!7Tv/!#F]8d!#QiOf!v4-e!#Hk~!#HkIi!#HkU!7i,:Ju!#Hk+!7Wm$!7i,^!7hF8!xX2!7;1'J!%Dk_61p!7WE/!vJ9e!xXPg!xX-f!xX~!xXKjO1O3SJw!x[R!7k<:J!7e]-6!7k<-J!<Dj$!7k<$!7jw;JxQ!7jZ,!#4t5eO2fQfPQ2<fO!#8z$!yI%!yF<u!yFF!78I'Jy!yF`3p!7Y+/!w89g!yFPi!yF-h!yF~!yFKl!~xV!7kz:J!7hJ-8!7kz-!7k]C!7jv8!xE2!75y'Jz!xE`4p!<A}'!xE=h!xEPj!xE-i!xE~!xEKm!~e%{!xHR!7ml:Jz!xH-9!7ml-?z!~47iO2fUfTQ2<fS!~4%!xg<{!xgF!72k'J|!xg`6p+02;!#_W+w!xNLl!xN-k!xN~!xNKo!}mV!7nV:J!7nV-;!7nVG!7mo8!w|2!703'J}!w|`7p+02<!}eBk!}ePm!x=-l!x=~!x=J40!x=V!7pb:J}!x=-<!7pb+@0!}`7mO2fYfXQ2<fWO6!$7G$!7oY;@!$2%F!7,4&!xb`9p!4%/$!}`'{!xILo!xI-n!xI~!xIK2!xIV!7qLE7!+;J&!x[-?!7qL+!7q$~!7q$|!y`18!5wX'J!7z8,!7exA!%^5E6f!5[\,4QFYO1SK0!5$T}!7pw;!zy14!&7e,4!&7e7Q!v#$!4N&;+06N!7q8$Sf0QJ~!4F[1!z^9BO1O3p!7M_=!7q7$!7q&-!&6h-!&t4&!&6h+K!,HQ$!&6h,IkQ!7pn-SK2!|CCC!|C=!s82!5x}U!s-$!}5'!7Va]!s-$!7q&+!#6[441O2f]f\Q2<f[O6!7p>~!7p>v!}D2!8@y'K3!}D{!}<~!7p:=!}<2E!}<-D!}<8!uw$!}<?P!7pS$Uf0QK3!}<2Itp!7Ne=@=!|{9!|c%K2Q!&5v8!{{~!{{ZQ!{N~!{Nj!-c_88!5|9'K4!{N-B!{N~!{Nr!7pb:!{N2F!{N-E!{N94!{NBQ!7p{$Vf0QK!5a62Iqp!7OW=@?!{NB!#8oAF!#8o~!#8op!#8g65O2faf`Q2<f_!#R~$!|6~!|6cP!|69!8IT'K!8|E,!7pnA!|6~!|6U!7pj:!|62!%~u,4!%~u7Q!uw$!|6?S!7q'$Xf0QK5!#BtGG!#Bt&!7PB:@A!|Oa!uL$SK6!|R~!|Rh!{}~!{}b!-fb88!6$]'K!5mE-!7q~@!{}~!{}U!7qz:!{}2!$OJ,4!$OJ7QK7!{}BT!7r;$Yf0QK!5mN2K6p!7Q[=@C!{daI!#95~!#95h!#9,69O2fefdQ2<fc!#9,~!#9,>!{}CS!{}9!8S?'K8!{}-!7r-@!{}~!{}U!7r&:!{}2K!{}-!$T@7Q!uw$!{}?V!7rC$[f0QK8!#8|GJ!#8|&!7R1:@E!|>a!$d/$K9!|A~!|A`!{l~!{lY!-ie88!$oM'K!5x&-!7s>@!{l~!{lU!7s::!{l2!$T9,4!$T97QK:!{lBW!7sS$\f0QK!5x32K9p!7S5=@G!{SaL!#8k~!#8k`!#8c6=O2fifhQ2<fg!#8c~!#8c5!{lCV!{l9!8]+&SK;!{l-!7sF@!{l~!{lU!7sB:!{l2!$bW,4!$bW7Q!uw$!{l?Y!7s[$^f0QK;!#8ZGM!#8Z&!7S`:@I!|,a!$pF$K<!|0~!|0X!{[~!{[P!-lh88!$a''K!6'g-!7tV@!{[~!{[U!7tR:!{[2!$\u,4!$\u7QK=!{[BZ!7tk$_f0QK!6'p2K<p!7TX=!7tV$@L!{B[O!#8I~!#8IX!#8A6AO2fmflQ2<fk!#8A~!#8A+!{[CY!{[9!>#m&SK!8Vb-!7tI@!{[~!{[U!7tE:!{[2Q!{[-P!{[9>!{[B\!7t^$af0QK>!#88GP!#88&!7Tz:!7tb$@O!{t[!uL$SK?!{w~!{wP!{J~!{JG!-ok88!65q'K!65q-!7uD@!{J~!{JU!7u@:!{J2R!{J-Q!{J9@!{JB]!7uY$bf0QK!65z2K?p!7Ur=!7uD$@R!{1[R!#8#~!#8#P!#7w6EO2fqfpQ2<fo!#7w~!{JD\!{J9!1RI&SK!9^C,!7u7A!{J~!{JU!7u3=!{M2!$m[,4!$m[7Q!uz$!{M?_!7uL$df0QKA!#7qGS!#7q&!7V<:!7uM$@U!{f[!uL$SKB!{i~!{iH!{<~!{<>!-rq88!6:@'K!6@~-!7v/@!{<~!{<U!7v'@!{?2U!{?-T!{?9C!{?B`p!7vD&ef0QK!6A82KBp!7W:=!7v+$@X!{%[U!#7i~!#7iH!#7a6IO2fuftQ2<fs!#7av!{BC_!{B9!4s+'KD!{B-!7uw@!{B~!{BU!7us@!{B2!${&,4!${&7Q!u}$!{B?bp!7v4&gf0QKD!#7^GV!#7^&!7W_:!7v5$@[!{[[!uO$SKE!{^~!{^@!{1~!{15!-v-88!6>s'K!6Jg-!7vo@!{1~!{1U!7vk@!{12!%$j,4!%$j7QKF!{1B!t:%p!7X]%K!6Jy2KEp!7X]=!7vl$@^!zp[X!#7M~!#7M@!#7E6MO2fyfxQ2<fw!#7Em!{1Cb!{19!4ti'KG!{1-!7v_@!{1~!{1Tp!7v[C!{42Z!{4-Y!{49G!{4Bep!7vt&jf0QKG!#7?GY!#7?&!7Y#:!7vu$@a!{M[!uO$SKH!{P~!{P8!z{~!z{+!-yF88!4ys'K!6US-!7wW@!z{~!z{X!7wS@!z{2!%63,4!%637QKI!z{Bfp!7wl&kf0QK!6Uh2KHp!7Z$=!7wT$@d!zb[[!#71~!#718!#7%6QO2f}f|Q2<f{!#7%d!z{Ce!z{9!6Gs'K!8fe-!7wD@!z{~!z{X!7w@@!z{2]!z{-\!z{9J!z{Bhp!7wY&mf0QKJ!#6xG\!#6x&!7ZJ:!7wZ$@g!{<[!uO$SKK!{?~!{?0!zj~!-|a88!5&z'K!6^d-!7x<@!zj~!zjX!7x8@!zj2^!zj-]!zj9L!zjBip!7xQ&nf0QK!6^y2KKp!7[K=!7x9$@j!zQ[^!#6g~!#6g0!#6_6U!'Lu$Bp!4'1$<p+01@!#6h[!zsCh!zs9!5/`&SK!8m\-!7x+@!zs~!zsX!7x$@!zs2!%G],4!%G]7QKM!zsBkp!54c%30f0QKM!#6_G_!#6_%!7[v;!7xB$@m!{4[!uO$SKN!{7~!{7$!zYu!/$,88!51a&SK!6h~-!7x|@!zY~!zYX!7xx@!zY2a!zY-`!zY9O!zYBlp!'[0%31f0QK!6i;2KNp!7\w=!7xy$@p!z@[a!#6N~!#6N$!#6F6Y!#6F$Fp+01!Cw}&D!#6FR!zbCk!zb9!6R$'K!8uJ-!7xl@!zb~!zbX!7xh@!zb2!%Tg,4!%Tg7QKP!zbBnp!5;<%33f0QKP!#6=Gb!#6=&!7]J:!7y&$@s!z{[!uO$SKQ!z~{!zHl!/'Q88c!zH+!6o}-!7yd@!zH~!zHX!7y`@!zH2d!zH-c!zH9R!zHBop!5KI%34f0QKR!#6+2Qp!7^K=!7ya$@v!z/[d!#6+|!#5|6]!#5|$J!~P$!#5|%H!#5|I!zQCn!zQ9!%Yv'K!8{f-!7yT@!zQ~!zQX!7yP@!zQ2!%`N,4!%`N7QK!8|%?+071p!7yi&6f0QKS!#5sGe!#5s&!7^v:!7yj$@y!zj[!uO$SKT!zms!z7c!/-u88!-`J&SK!<lv,!7zLA!z7F7!z7~!z74!7zH@!z72!%b,,4!%b,7QKU!z7B!-Nl$p!7_w%KU!#5b2Tp!7_w=!7zI$@|!yv[g!#5bt!#5Z6a!#5Z$N!v~$!#5Z%L!#5Z@!z@Cq!z@9!%\b'K!9&s-!7z<@!z@F9!z@~!z@4!7z8@!z@2!%c#,4!%c#7QKV!z@B!'J/%!7`1%KV!#5QGh!#5Q&!7`J:!7zR$A0!zY[!uO$SKW!z\k!y~Z!/2>88i!y~+X!y~-!7{4@!y~F!7{0-!y~~!y~%!7{0@!y~2!%d`,4!%d`7Q!v$$!y~?5p!7{I&:f0QKX!#5@2Wp!7aK=!7{1$A3!ye[j!#5@l!#586eO!#7n'1Q!#58%P!#587!z/Ct!z/9!%`+'K!90P-!7z|@!z/F!7zx-!z/~!z/%!7zx@!z/2!%fA,4!%fA7QKY!z/B7p!7{9&<f0QKY!#5/Gk!#5/&<!zH;5!s+$6!zH[!uO$SKZ!zKc!ymQu!ym9!;7T'K!&YH,!7{tA!ymF!7{p-!ym~!ym%!7{p@!ym2!%gq,4!%gq7Q!v$$!ym?8p!7|1&=f0QK[!#4v2Zp!7bw=!7{q$A9!yT[m!#4vd!#4n6i!#4n$Vp+01U!#4n%T!#4n-!yvCw!yv9!9fm'K!96|-!7{d@!yvF!7{`-!yv~!yv%!7{`@!yv2!%iF,4!%iF7QK\!yvB:p!7{y&?f0QK\!#4eGn!#4e&!7cJ:!7{z$A<!z7[!uO$SK]!z:[!y\Hx!y\9o!y\+^!y\-!7|\@!y\F!7|X-!y\~!y\%!7|X@!y\150!y\-o!y\9^!y\B;p!7|q&@f0QK^!#4T2]p!7dK=!7|Y$A?!yCZ50!#4T\!#4L6m!#4L$Z!#7x$!#4L$X!#4L$!ye@z!ye89!9cw'K!9;~-!7|L@!yeF!7|H-!ye~!ye%!7|H@!ye22!ye,51!ye9_!yeB=p!7|a&Bf0QK_!#4CF51!#4C&!7ds:!7|b$AB!y~[!uO$SK`!z%S!yK?{!yK9!//^&SK!ByY,!7}DA!yKF!7}@-!yK~!yK%!7}@@!yK23!yK-2!yK9a!yKB>p!7}Y&Cf0QKa!#422`!sA&!y29D!s+$E!y2[3!#42T!#4&55!+XC%^!{f$!#4&%\!#4&$!yT7}!yT9!9`{'K!9At-!7}4@!yTF!7}0-!yT~!yT%!7}0@!yT25!yT-4!yT9b!yTB@p!7}I&Ef0QKb!#3yG4!#3y&E!ym;G!s+$H!ym[!uO$SKc!ypK!y:6~!y:9!/8G&SKd!y:-!7~+@!y:F!7~$-K0!7~$~!7~$C!y:26!y:-5!y:9d!y:B!z;%p+03Ff0QK!7Vf2Kc!sA&!xy9J!s+$K!xy[6!#3hL!#3`65!#3`$b!|N%!#3`$`O6f!7}t;!yF2!/;P'K!9F@-!7}t@!yFF!7}p-K0f!7}p~!7}pB!yF28!yF-7!yF9e!yFBCp!7~1&Hf0QKe!#3ZG7!#3Z&H!y_;M!s+$N!y_[!uO$SKf!ybC!y+0!2HN89!/@Y'Kg!y+-!7~l@!y+F!7~h-K0!7~h~!7~hC!y+29!y+-8!y+9g!y+BDp!8#%&If1QKg!#3L2f!sA&!xk9P!s+$Q!xk3!&>pI!u6%!xhA!#3D69!#3D$f!v2%!#3D$d!#?~$E!7~\1!y82!/E`&!y5-!7~\@!y5F!7~X-K0f!7~XA!t_2!/&5&SKh!tb-!7~X@!tbF!7~T-K0!7~T4KiQ!7~TC9!9U}'K!'6y,3M!7~T+!7~1~!7~12!{`2!,1+,5!,1+7!u@0>!u@+k!{uBJp!7~J&Of7QKk!#5{G>!#4r$l!s]&!|99W!s+$!%,j3!&?B$!7~A/6[!/kO%!&??0!7~&/!|gB?!|gCSKm!|j9?!|j%l!w<%!|j%jO6SKn!&MH$i4?3HC4pB114?pB113qi4@3ms4pB014@!7}Z6Kh!yV-LQ=3QKiO!7}ZKFYQK!'BH,!7}ZA!|'F!7}V-K0!7}V~!7}VJ!{C2>!{C-=!{CD!9Yh'Ko!{CBIp!7}o&Nf6QKo!{CH=!#>@&N!7~09!7}p$A^!{@97!{@G_!{@7Kl!#8hA!#4&+KmQKnf!7}W~!7}W-!wt2!,Pq,5A!wtD!@s5&SKp!wtBMp!7}p&Rf:QKp!wtHA!wt'R!7~19!7}q$!7}d-!wt/;!wtGc!#46L!v:$SKq!x8?!wue!7}t@!wu2!&Q1,5B!wuD!&TG'Kr!wuBNp!7~5&Sf;QKr!#B#2q!sA&!w\9e!s+$f!w\9<!w\Gg!w\M!&Q&A!#8e6!/BJ$!7#{$o!#8e%nO6!7}1~21!x%3!&Kv,5D!x%D!@s_,!w~?Qp!7}J&V!7}J09!&GE&!}/HE!}/'V!7}c9!7}K$!7}>-!xQ/?!xQGj!xQMF!}/%s!xT>!v%5Rp!7}N&W!7}N09F!v%9Ks!sS&!uh9k!s+$l!uh9@!uhGm!uhMG!{;?!{97G!{9%4p+023!D:j%2O6!7|J1+07T!sM'3Y!7|J09H!y8OI!y8'Z!7|c9!7|K$!7|>-!vN/C!vNGp!vNMJ!y8%t!vQ<!xT,!AjW%!7|N8!7|6$!7|%-!u+/D!u+Gs!u+MK!xT=!xR7K!xR%8p+027!xR&!'X?$!wp?L!wp']!7{c9!7{K$!7{;-!uj/G!ujGv!ujMN!uj?!tj5w!s+$x!tj9H!tjGy!tjM!%t5;!wT7O!wT%!wL$;!wT&:!}$%!u4+z!s+${!u49J!u4G|!u4M!'b~5!tM$}!s+$~Q1MQ!7y%'Im!7y%>!t[:!7xjL6[O!5j|%!7xW,!u+9!%gH3!w27!DI'%@p!7|5$!w2$!'OT$!7wb3!7wUA!'@~'7]O2QB5!tT&V!&tMA5!%RH,5!'NL9!#>{`!7x=>!tZ2!%Kq,5W!#>xCW!#>x8Q!7x6$!7w{96[O2SKu!7w{>!y;;!7wdK!y;-:!y;B!%LK1SKv!y>9YO2SKwf3p+02!DO8&D!&{e&i4A5Henv!#UE$Ai4B3LK2!s3$Bi4C4routpB014C!yM?\O2QB<!tf&UO!wc'!-'e-4!v:%!sI+!7w5~!7w5&!t@-V!y5$!xq/V!xq;=!s+$!7va8!-'$'!xn,P!sF2!xn8!7vJ=Ku!x^&@!x^BW!~s4!zo%Kv!xd'Kw!xg+f8!~|%!x_-f0Q!7u7$!7t|9!uR6T!sF2!uR8!7teK!|N%x!ue&E!ueB!%D_1!u/$!'AE$NQKx!7tX>!tw;!7tAK!};-H!ttB\!tt/!}47]O2!w[,<!w[%!$oP%2!$oP$!7sH9!wU6X!sF2!u\8!7s1K!wU%y!u_&L!u_B_!u_0!wM&y!7s7>!to;M!toG@!wM1N!tlB`!tl,!wK7a!wK/!@Yk$2!$eA%2!$eA%!7r:2!wE6!7r:/!uT;O!uTGC!uT1P!uTBc!uT-!t\+]!ss2!t\8!7qjK!t\-R!t\B!$xq'!w07e!w0/D!w0%!$[9%2!$[9$!u4%!7q+/!u4;!7pmK!u4-T!u4B!$lC'!t?7!7p\K!t?-V!t?Bh!t?%!vK7i!vK/H!vK%!$Pn%2!$Pn$!to3!7o_:IkQ!7oHJ!u1-Y!u1Bl!u1=m!u1/L!u1%!$ES%2X!'<&,!tm,!7nK/B[Q6[O3Q!7m}B!t{-]!t{A60!t{<61!t{/P!t{%!$:L%2\!t{-!tj&^!tj&!7lqA!tj-`!tjB!$<\%Q6OQ1:Q!7ldM!#yB0:!$5[+!'O[,p!7ld^!#p[Dp!7cH4K0!7l`[:!:oS'K{O2SK|!#s<&4G!7O7+FYQK{!uW14p!7l`Y!uWI!7c_4K0!7l\8!yu67!yu/V!v$%c!yu&bO6SK!6F'$q!#vP$i4D!4el%4D!xs/[!xsK4!$$p3p!7kp_!v@I!7kl1K0!7klPK!'S;,4F!xY1!{2CQ!7kYJ!{3l!7kU?!z\GQ!7kBJ!z]pSK~!$3q$!7a=$K~O!7^x&K~!wC$QK|O4O2QK}!7k>;!z'28!z'8!7k>4!7k'J!ufI!7k#4K0!7k#J!u72!:lu'L!4Ng0!7k#5!7jlJ!u:I!7jh4K0!7jh6L1!wl+L1!wl%!|A%L0!7jh;!uZ2!0SD'L!wn2!7jh4!7jUJ!uZI!7jQ7K0!7jQ6L3!u],3!u]02O2O4!#6V6;!#6V-Z!#3e$g!#6V%fO6!7ie4!v52<!zz8!7ie4!7iRJ!v2I!#6V$p!7iN0K0!7iNG!u72!$'~'L4!u:1!7iN4!7i;J!u:I!#6P$p!7i70K0!7i7AL4!7i7>:!2W`%L5O2SL6O!7i76!uv2?!x/8!7i74!7h|J!usIQp!7hx3L7p+01AQK0!7hxGL5!z=$!7hx4FYQL6!uD1<p!7hx2!7heJ!uDI!7ha:K0!7ha;L5!7ha'K0!#F%1g!#@4J@!x&8!7ha4!7hNJ!udI!7hJUpB!7hE%FYQBy!-5o1:!/eM%L8eSL9QL8!-vF%B|!+,268!<la$L:!+,5+SL;O2Q1`QB}Q1QQ45QL:O1SL<!,%|,L=O2SL>!-w,8!7h`$C0QL;QL=!-xgJL:QL<!-x^%L<!+-n+!7h]/!-xq$OO4SL?QL>!-{o98!/eU$L!6XZD6!/FN0LAO2SL!6XZ+L@O1SL!6XZ,LAO1SLDO2SLEO2SL!6XZ9L@QL!/7[&LCO2QLBQL!6XZTLAQL!6XZ&LD!-{i'5<O4SLGQL!6X]:!3=,$SL!6X]/LHO1SL!6X]%L!6X]9LHQL!5<N&LIO!/9d181O4SLKQL!6XZ2:GO4SLL!-|84:WO4SLM!-|84;;O4SLN!-|8o6!/Fj$SLO!,yI$LPO2SLQO1SLRQ1!-zk&LQ!{$%S!-{>'fOO2SLTO1SLU!sN-!85r$LV!-|fH8!/:L$LWO1SLX!sm-!81H$LY!,0R1!si63:!si%ZO1SL[!si-Z!si%\Q!-}@,67O2SL]O1SL^!sQ-!7xu$L_!-}@i:!/i8%1!-}=%:_!-}=3:a!,n,/!s+%Q!-<NHi4E!6=8$!sT$4E!s+$5p!,8~~!,8~S!s2%2UQJ5eQ!#6O$!#4&$!}8%!{u%!{b%!{O%!{<ULRQLSQLUQ!z'8LXQ!yT4L[QL\QL^Q!xXI57QJ0!/>c$J3!7lT/!s=&SL`O2SLa!x20!y6G`!y62!/'M4:!/'M6!/p:1!tl+!7l>'J0Q!7l>-!tu+bO2QL!0/u0!sC%Q!7l7&LaQ1NQL`!7l70!sg+ceQLc!,wB$:!G;@%!,wB,:g!,wB1:g!u4&!uC&!s5%SLdO!,wE1!s@$!/qU1LdO2SLe!t^$d!sn'!/qU&:h!sq&feQLf!/qU:!7l%3COQ:mQ!7ki,CQQCRQ!7kE@!7jQ?!,N8%}!,N8:!,Na':uf7Q!7j#2!,:{%!=jD4CWO!/oN~!/oN&!7ij>!7>3$!7i`O!7ho[!7h%JJ1!7h%<!+QQ$!7gtfJ2!s_+!7f{/!7e@~!7e@1C]QC^Q!7de'J0Q!7dT,J3Q!7dH'!7cyoLa!}n%;!-,h%Lb!}o%!s6'!,^f+;6QL`!7cy,=Lp+0=Tp+0=Xp+0=`!7cygL`!7cy~!7cy<!#<:~!#<:e!v;%1sQFX!7d?T!#R9&FY!7d?D!-Wm$!+aA18H!0;P%!7d<7:;!7d<'!sY-GO2!7dH$CdO2Q!6f}&4Rfz!#PL%!2xU%Lg!6fz$3RQ1:!#8Y&!sG$!BK>%LhQ!6fp0Lh!6\{$LiO2!u6$;!%L/&8Op!50h%4Tf|!#Qb/!-a\%LjO2SLkQ7gf1fj!,c{%LjQ!6f@0:!-^j%LleSLmQLl!#JV92k!#EW$n!#P87K!sC%o!#P8-p!#J}+nO1SLq!#P@&oO1SL!=v;-LsO2SLt!#K=9nQLq!#K=&qO2QLpQLs!#PHKoQL!@|M%QLr!#PH?SO4SLuQLt!#MP:!0Qn$Lv!#PHD!0Qn0LwO2SLx!v,,vO1SLy!#PH,wO1SLzO2SL{O2SL|!v$:vQLy!uB'yO2SL}QLxQL{!#PKTwQLz!sp'z!#PK+@O4SL~QL|!uy;!0Qq$M0!#PK-M0O1SM1!#PK$M!/R'9M0QM!/qE&M1O2SM3!#PN15O4SM4QM2!#PN2KO4SM5!#PN5[O4SM6!#PN5?O4SM7!#PNp!0R$0M8O1SM9!#Ms+M!,r}$M:!#PH+SO2SM;O1SM!8>/,M!8>/$M=!#PHI\!w7%>O1SM?!sm->!sm%@!#PHE>!si%AO1SMB!si-!F^2$MC!#PH/;O2SMDO1SME!sQ-!8zJ$MF!#JnFE6Q!6jYH:!#Fu$SMGQ!#JA'd!#JA4f!#JA5SMH!,z?AE;Q!6h30YO2SMIQ!6h3&:!%dR$!6h0&MI!s:$fX!6h0nF!#Qv$!#<V$Fp!#<h~!#<hi!#in$kO2p+0:A!6hB%pB0146!s+$7Q!6h0-Lh!1#$+!#:?%B0!6h0$4Rfz!6h,,fzQLg!1md$Gap+06B!1EJ&!-U#%Cz!$,A9B!$,A%E@!sG:CO!$Wa$!#;L$!1]XK6!3+0rSMJ!1H'%ff0Q!#<8$!#9D$!#6O$!#51$!#4v$!#4c$!#4PTM9QM:QM<Q!#3E7M?Q!~n4MBQMCQMEQ!}rI!}lG!0]h$SMK!}l,c!}l5e!}l8LQ!6hpM!|:~!|:f!6i&$ECQED!x\&;JQEGQEHQEK!xh~!xh~!xh=MKQMLQ!6_>M!x&~!x&_!-+:'!6_E%MJO1Q!6_@A!#38{!-O$$L!6/-&!#4m$MJ!6Dl$!#5C8D!#5C&Uf}!6_[-fgf!B-u/:!0q>%MMeSMNQMM!#CV%!8#g$Lv!#Hu,M!/k~+CjO1SMPQ1QQLy!#Hm,MQO2SMR!#C_8CjQM!/k{&MPO2QMOQMQ!#HmKvQLyQL}!#He=TO4SMSQM!AzU$3QM0!#HNDF!#C30TO2SM!G&e%M1!#HF+MTO1SMVO2SMWO2SMX!#F:>M3QMUQM!0s'TMTQM!0s'&M!0s'+5AO4SMYQM!0s-:8N!#C?$!0s-/MZO1SM!0s-%M!0s-9MZQM!0s-&M[O2SM]!#H;16O4SM^QM!0s42:LO4SM_!#H;5\O4SM`!#H;5@O4SMa!#H;pQ!x-1bO1SM!/mJ,M!/mJ$Md!#H;+!xQ$eO1SMf!sN-e!sN%g!#H;I!5Z_$MhO1SMi!sm-h!sm%j!#H;E?!si%kO1SMl!si-k!si%m!#H;/<O2SMnO1SMo!sQ-n!sQ%p!#7]eGQMHQ!6fEM!#<a~!#<ak!6Tu$QEUQ!#51$;JQEZQE^QE_Q!#3/$!|d%!{F%!{3%!zx%!zeUMcQMdQMfQ!yZ8MiQ!y'4MlQMmQMoQ!x/IE`Q!6aHN!#nU&!#BY'f!#BY4h!#pb6!6ZzH!w;$8!s+$!6Zl$!#=^~!#=^gheQEiQ!6Z+&I!#<;'}!6Z%-!#<;8!%-?&4Vf~!6Z?-fhf!0n&/:E!#<;%qeSMrQM!6Wm&!8:_$M0!#<;-s!#<;+lO1SMtQ1QQM!/wD-MuO2SM!7C]9ClQM!6Wv&MtO2QMsQMu!#9hJ!#:F'!#<;<UO4SMwQMv!#<;&Z!#<;D!7sN,SMxO2SMyO2SM!AC/$QM[!#<>,yO1SM{O2SM|O2SM}!#:=>M]QMzQM|!#<>TyQM{!vC'{!#<>+BO4SM~QM}!#<>:OO2O2SN!#]S/N0O1SN!#]S%N!#]S9N0QN!#]S&N1O2SN!#]S27O4SN4QN!#]S3MO4SN!#]S6]O4SN!#]S6AO4SN!#]Sq!6HF0N8O1SN!#]S,N!#]S$N!#]S,UO2SN;O1SN!#]S,N!#]S$N!#]SJ!5m&$N>O1SN!#]S,N!#]S$N!#]SF@!si%AO1SN!#]S,N!#]S$N!#]S0=O2SNDO1SN!#]S,N!#]S$N!#R_k!10G%N!#]M,e!#7+$Le!#RM/NHQ!6[nM!#<j~!#<jd!#5O$;JQF6QF7QF8Q!#3M$!}#%!{a%!{N%!{;%!{$UN9QN:QN<Q!yu8N?Q!yF4NBQNCQNEQ!xJgNGQNHQ!6Y-M!#;a~!#;afF;eQ!6Xz%8!#;]'~!1D''F=p!@K^&!#;g:F!#;g%38fi!}M$!7wM%3yO3!#`V%Hf1QF>!1+}$O3i4G3H!G]4$4GpB0122!6Y`'@O1g05Ph!t::GO1O3SNIp!@MH%1A!#T$,!9a%$p+05jfj!7{#&!8/w6!sP$!$he'!sa,O2O4SNJQNJ!#bP'NJg05R<SNKQ2n!st$n!1`w+2sQ1QQ2sQ2uO2!$L8%0SNLQ2jO4!7|3%pQNJO2!sv-Q!sq+NLQMxO4O3e!sC-IO3!1`j/:G!#?=$NMeQNM!#:R92o!#5V$NQ36QN!#?Q-N!#Tf+NNO1SNPQ1QQN!#?Q-NQO2SN!#Tf9NNQN!#Tf&NPO2QNOQN!#TfK!#;X$N!#?Q>WO4QNR!#<z:P!uN%S!#?eD!1~[0NTO2SNU!ur,SO1SNV!#?j+NTO1SNWO2SNXO2SNY!uu:SQN!#TC&NVO2QNUQNX!#?rSNTQN!7Cr&NW!#?r+DO4QNY!us;Q!us%!#U//NZO1SN!#U/%N!#U/9NZQN!#U/&N[O2SN!#U/29O4QN!#U+3O!0ZR6:_!0ZR6;C!0ZRq6T!x/1!1HQ/N!1HQ&!#?]%!w~$!1H@/N!1H@%!#?WG`!vw%`!sg0!5\]$!#?QDB!sc%a!sc0a!tn0p+06?O2SNb!sK0!5Tb$!#?Eig!#OH1g!#OH4i!$A+B!-q#:!1dcT!6\L,::!1dcOFTQH7!$6j4f0Q!?C?$!vo+QO2O1p+06M!-y<q!#B0~!#B0c!#=-$:!0wU+!#;71p+05jO4!6n\/B!$|^&gO1fJ!6nY-!s@/!v{+fJO2O1SNcO4fE!$1v%6[Q!6nV-!%S&'h!6nS/QQNcfF!6nS0!tK3p+0;]!$3S&!uE$5p+04Z!s}&!0y?1:!/?j%NdO2SNeQ!0y?,p!ti&Nd!0y?1:I!#;h%feQNf!#S|&qQ36QNZ!#;Q-!2=U+CqO1SNhQ1QQN[!#;Q-iO2SN!1Bd9CqQN!1A}&NhO2QNgQN!1BlK!#7:$N]!#;Q=YO4QN!1Bn:8R!#3~$!0{gD6!1@Z0NlO2SNm!#98+kO1SNn!#;Q,lO1SNoO2SNpO2SN!6</9NkQNn!uu'nO2QNmQN!71qTNlQN!2?+&No!#;Q+FO4QN!71q:8SO2SNrO2SN!71t/NsO1SN!71t%N!71t9NsQN!#X|&Nt!$\?3;O4QN!71q2:Q!#;Q7a!#;Q7E!#;Qr!6C>0Nv!#9</v!#;Q0YO2SNw!sH0w!#;QMb!yl%x!sg0x!#;QID!sc%y!sc0y!#;Q3AO2SNz!sK0z!#;Qni!#;Q1!86K4:k!#;QT!0|p/;0fV!#9m~!#9m~!#9mV!$1Z%N!&sJ$:G!0}&8!#7v9!0}&,8rd_!sX,!6o]%8Vp+0:!y1$d!#8K/!+r@&Q7gQ7Xp+06Rp,4Hrokp,1gQ40Q6}Q28O1Q2iO2p,5HmodeO3O:p,6rd_eof!t,$Q7XO2!tK3+08Wp!-sw%4\p+01E!tK0K!tK0frf0!s}137!s}$g05RXp+033!/L\437!#@0$Lfkp+05ofNp!FNF%!$zt$!$pq'2!s'$!6_m+!$|L,p!$r6Dp!&tf$!6Qu%9!tj%JJQF`p+05kfJ!6sC-3!$t%JL!$t%7!tw-!$t%%!sZ$!#={&kO!6`O%!u8B!$t9K!u]3!$t9$NQFYp!%67$!s6$!2[a237f<O6f:fefCp+0;d!z,0!wu$8!B3v&4]!sh$!zi%7g!sU98X!sU'6f!sZ%!sU9!sZ,!sU&:7!sZ%!sU,8^p+04kO;p+03<O;f2O;f0f!4Mt'f3Q:P!%A&<l!%A&/!:-u/lO1O2!%A:A!+nH%Q1M!t1<!#Gz$!8PV=6!8RS/!8SE$N{g02m7g02nI!tF'!FjC3!H8Y97O1SN|O2fHQ:PQN{QN|p+05ip,5HdisjO4O4g05T7SN}!u%&1!0yj'!tn$NQ3oQ<[!tc,SN~!#[-2!GT2/!%]8-kQ6[O4SO!HVq$O1Q1QQO!GTN0!sB$2O4Q6AQCupB112V!GWw+Cuf0Q7!Apx36IQ1QQ6IQ6JO2O!-cm$1O3n1!8hp1z!8hp&Vi4H3mapp?100014HSO2!w}-1Q:PQ!68?-!||%!%S;0k!%S;-f]fYO4Q!vT%!v0BLO!uu%3!uu$3!uu0!sB$2O4QO2Q2j!tW5!tp'!tZ1!s<&!y^%<[!}O$6>p+06:O4p,4HrngO6O6f{!/F5&0!#Cf-Q=5Q1EQ=5f0Q31!/q+%Vp!+{9$!8x0+3!%#i&!/;f&!-63+!sl$1!7-+'Q1v!sl&1p+08C!6_o-!sl&c!sl%!>qH+!sl'<^Q1EQ<^f0Q=O!tZ/?!sP-!sl'_O6!#KV/!8X1%O4eSO5QO4!#KY&7!$Wz7!2\5$O6!#Kp,!2L4$`QC9Q!$Wr$O6O1SO8!#Kp,O9O2SO:!#Kp97QC9!#Fp%C!sO$;QO7QO9!#H|JO6QO8!sg&O8!$Wu?\O4SO<QO:!#I1:!8W~$O=!#K~D!8BH0O>O2SO?!#Ib'O=O1SO@!#K~+O>O1SOAO2SOBO2SO!H?Z8QO=QO!BVs&O@O2QO?QOB!#K~SO>QO!H@?&OA!#K~+IO4SODQOC!uv;!8B[$O!2EC/OEO1SO!2EC%O!2EC9OEQO!2EC&OF!#K~3>O4SOHQO!2EC2:TO4SOI!#L+5dO4SOJ!#L/5HO4SOK!#L2p!8BX0OLO1SOM!#Ix+O!:Hj$ON!#L8+\O2SOOO1SOP!sN-O!sN%Q!#L>I!7WD$ORO1SOS!sm-R!sm%T!#LDE!%3U$OUO1SOV!si-!:7E$OW!#LJ/DO2SOXO1SOY!sQ-!:2F$OZ!#LPj!@\4%O!%&p%!s9$!#LS4!7kj6SO\!/S&z!/Qz$!$wI&SO]!/R^9!s]&!s6'>o!@W{0!/3Tc!@jz%}!/Eh'!@'oh!6Vf%u!s}+!?cEK!/2-r!ttIr!us2!/1`hQ!y55!/Dh%df1!/D|$6!/Dh'!@'Y%df5Q3V!@'Yj!/RV/9:O!$v?/3!sB-3ZO2Q=Kfbp+06Cp+0=Qp+0=Up+0=]!/V1q!#Tk~!#Tkd!#?\$!1=u$!#?\%5!H:R$O^!#?@/F!%,h$O_!1=s:!#?0$O;QO^QO_!#;{K!:&m']Q1Y!#:a%1Y!#;{$Q!#>l$!#;z$!#:_$!#:L$!#:9$!#9~TOMQONQOPQ!#8s7OSQ!#8D3OVQOWQOYQ!#7HfO[Q!#6blJRf2Q!#6HE!/Bdf!%'x%jO2SO`!/@J+7w!/@JN!/AIKO`!/AI~!/AIB!ttK7wQ66!@}8k!#6A;1`f5QI!#nN$f1!/@H$!#6A,f5Q!?oJ$Y!#=e2!#6A[!/?359:O2O2O1!#6N04FQFMfSfU!#6?~!#6?~!#6?_!$5,&g05TX!#YF02xQN!&6=-33O2Q2jQL!'yD&O0!#Yj-p+06GffO:Oei4I4Hrd!%DO$Ii4J4Hrd!uk$4Ji4K3F!H7x$4Ki4L3Bo!s3%Li4M3Bi!s3%Mi4N3PM!s3%Ni4O3ZQ!s3%Oi4P3ZP!s3%Pi4Q3G!C;8$4Qi4R5HinA1!s5$Ri4S3FR!sB%Si4T3CR!tR%!u}$4?i4U4STK!sG%UpB014Ui4V3MI!&gh$V!2<|&1110!s#$!2y+/2Yi4W4ART!sT%W!sTA3!8[V$?p+01ffIfgfhO8i4X3D!GWO$4Xi4Y3Hb!s3%Yi4Z3H!C7X$4Z!2z\11!tV5[3bs!sS%[!sS7!0Dk$!sS%!tu+0!uK;\3Hw!ss%\!ss+!ux<]4Hpo1!sT$]!sTE^4Hpo!%tC$^!sTE_3E!%tp%_!sSC!sL$A!s+$Bp+02B!%z7%f@O8!un1!sh?2c!sL7!v\%i4`5Hre!;lP$4`i4a3Hk!xi%a!uAEb4Hfr!sT%b!uBI!z;Ec4Hfc!sz%c!szH?p!zG%!+bf$f|f{!v;3!t;=d2m!t9%d!vA=!sR'e3!tf'e!sSEf2F!sR%f!sREg2!CL;$4g!sREh2!CLu$4h!sREi2!Gz[$4i!sREj2!HJ|$4j!sREk2f7!sR$k!sREl2f!uR%l!sREm2f!uR%m!sREn2f!uR%n!sREo2f!uR%o!sREp2f!{q%p!sREq2f!#3%$q!sRC!sL$D!sxEr2!HOX$4r!sREs2!HP:$4s!sREt2x!s2$4t!sRA!|Z'i4u5Hpos!&KC$u!s['!#6[:!sFC!sl$@!tI?212W!%ts53cO2fOfNQ2<fMO6e!so$Bi4v3LV!vG%v!s|+!#8G;w3VS!sS%w!tQ7!sS1x3SP!sS%x!sSC!sL$T!syEy4FR!tO&y!sTEz2HC!sR$z!vt+!sR<{3Σ!t#%{!xrE|3c!|A&|i4}3s!GXk$4!/`L$CO=i4~3MC!#?1$~!s+%i503F!HQN$50i513Bi!s3%1i523PM!s3%2i533ZQ!s3%3i544ART!s4%4i554Hfr!}5$55i566Henv3a!s6$6!x&?212zi574MU3'!sr$7i583HA!sq%8i593MI!s3%9i5:3WM!s3%:!s{2!#?=45;3MU!sS%;!sSE<3ZP!sS%<!w&2!sS6=3GH!sS%=!x+2!sS6>4STK!sT%>!t%E?3FR!sS%?!sSCfs!1'l'Y!tUE@2w!sR$5@!s~7!yZ05A2w5!sR$A!sREB2w!z,$5B!sREC2w!uR%C!sRED2d7!sR$D!sREE2d!uR%E!sREF2d!uR%F!sREG2d!uR%G!sREH2d!uR%H!sREI2d!~-$5I!sREJ2d1!sR$J!sREK2w!s~%K!sREL2w!s~%L!sREM2w!s2$5M!sREN2m!u~%N!sRC!zr+!#9E>:!sl2!#9E3i5O4HA3x!tB$Oi5P2c!tN%POCi5Q3H!#5B$5Qi5R3F!H_U$5Ri5S3Bi!s3%Si5T3PM!s3%Ti5U3ZQ!s3%Ui5V3ZP!s3%Vi5W3GH!s3%Wi5X3F!#NP$5Xi5Y4Dpi!#4o$Yi5Z4IN!#O-$5ZpB013}!s+$~!HTe,!HS}%!HTe=X!s0,!s@'f9f!9\?&!v<$32!t+,!$$3%!HT`MCuQ!9d,$0QCy!9s/O!;UHG{!19CD3!3x~'!u8%QCxO!HU|%CuQCyO!HU|'pB213~i5[4Hb!|J&[i5\4Hc!#CN$5!#OS+!#>_:5]4Hcl!sT%!#OSCpB0141!z`+!sL:i5^4Ht!B~w$5!#OyD5_6Henv!u}%5_!t+?2!sV$`3CR!y]%`!uw$pi5a4STK!z5%!sm%ai5b3MI!tR%b!u$Ec4ART!sT%c!sTA!#UK$3p!#UK/!v7$4i5d3Hbi!sl$di5e3Hl!s3%e!wM2!#:#5f3bs!sS%f!sS7!#3$Ni5g3Hw!ss%g!wEEh4Hpi!#5K$h!sTEi4Hpi!#5M$i!sTEj3E!;8$$5j!yrG3s!s+$t!#UD]!#Q$=i5k5Hre!E$Q$5ki5l3Hk!xb%l!uAEm4Hfr!sT%m!uBI!z4En4Hf!H4Z$5n!szH!ClO$!#UDW5o2m!t9%!#OoD5p3!tf'!#OpD5q2F!sR%!#OpCi5r2v!#?z$!#OJD5s2v!#?z$!#OJD5t2v!#?z$t!sREu2v!#;R$u!sREv2e!#BN$v!sREw2e!uR%w!sREx2e!uR%x!sREy2e!uR%y!sREz2e!uR%z!sRE{2e!w~%!#MVD5|2e!|E%|!sRCpB013!vLF}2v!tL%}!sRE~2v!tL%~!sRD602v!s2$60!sRA!|Z+!#U;k3!{:@212W!1fSJN!#?0<fR!4OK@MO:!3#j$ti613LV!vV$61!th7!u6/i623VS!sS%2!sSE33SP!sS%3!sSCpB015`!syE44FR!tO&4!szG!#UyE653Σ!sy%5!yOE63!#Al%66i673s!H/W$6!~]$3uO=i682MCpB2168!s+%i693PM1!s3$9i6:3ZQ!s3%:i6;3F!I$D$6;i6<6Henv1a!s6$<i6=4ART!sD%=i6>3HA!tt%>i6?3MI!s3%?i6@3WM!s3%!#QU+!#?$:6A3MU!sS%A!sSEB3Z!x/&B!sSEC3G!Hva$6C!w:2!sS6D4STK!sT%!#QZ7!sT1E3FR!sS%E!sSC!#U/O6F2u!sR$6!#R/D6G2u5!sR$!#R/D6H2u4!sR$!#R/D6I2u3!sR$!#R/D6J2b!z$$6!#R/D6K2b!uR%!#R/D6L2b!uR%!#R/D6M2b!uR%!#R/D6N2b!uR%!#R/Ci6O2b!|g%O!sREP2b!x~%P!sREQ2u!s~%Q!sRER2u!s~%R!sRES2u!s2$6S!sRET2m!s~%T!sRC!zr+!|v:!s+$x!sl?212Wi6U4HA!I#o$6U!sZ$dOCO7i6V3HAppB216V!s+%i6W3mo!s^$6Wi6X3Mw2!s3$Xi6Y2Mw!s2$Yi6Z3INA!s3$Zi6[4ESP!#4I$[i6\3ESP!s3$\i6]3!I4d%6]i6^5HAlo'!s5$^i6_4Hout!s4$_i6`4Hc!#5T%`i6a4Hl!#=V$6a!s+$`!v%2!#7`/2!vu$b3_H!wJ%bpB0132i6c4Hcr!s:%!#uq+!#=EA0!t/:!sz'd4Hfk!ti%!#uZ7!sZ/i6e3H!'go$6ei6f3H!4dh$6f!t\Ci6g3H!#y[$6g!sSEh3H!#Kj$6h!tbEi2MI!w/$ii6j3_!I/=$6ji6k3_!#7[%k!tAC!w-%!t:?!sL'3!#>ZEl3ST!wm%l!u5Em4HbdE!sT$mi6n4Hcf!s4%n!vFEo4Hcl!sT%o!sTEp!:68$!sV%p!u=Eq4Htp!sT%q!sTEr6HenvE!un%r!unEs3Lcw!sS$si6t5Lcsep!s5$t!u@Eu6Labove!sV$u!sVEv5Lmono!sU$!#s8D6w6Ltrans!sV$w!sVEx5Lrefl!sU$x!sUEy4Lloc!sT$y!sTEz4Lpo!v8%z!sTE{5Lpush!sU${!w{E|4Lown!sT$|!sTE}5Lperm!sU$}!sUE~5Ls!xC'~!sUD704LstkpB0170!sTE13Lmi!sS$1!z&D724Hgo!t%%2i734Hw!#dP$73!vpD743Ez!v@$74!sSE55Hwant!sU$5!u;E64Ea!<@t$76!u<E73LRT!sS$7i783LOW!s3$8!teE95USP16!sU$9!sUE:4USPH!sT$:!u;E;4LO9!t&%;!sTE<3LOS!sS$!#vN'!#L+;7=3HA!{2$7=!t$E>3HA!s3$7>!vjE?2HA!sR$?i7@3Hf!}E$7@i7A3H!HId$7Ai7B3Hfd!s3$BpB013F!s+$G!s+$K!s+$L!s+$M!s+$N!s+$!DJS$P!s+$!#lS$[!s+$\!s+$]!s+$^!s+$_!s+$!0q|$!#=z$!tT$3do").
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
