(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzKeepB GzReadKitB WalkB KitB PGzgetcB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzgetcOkB () := KReplay.lz_vm "#$`_I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS8ShapeAlg4TSetI4ELinuxProcessSemantics?!s<23Run6config00!tVe1B8RT_iface4ASTAI!uu+4Init5Logic2eq00!toK>Riscv!sE+=machine_state!u%r8entry_stC!y2@7Z_to_bv!uS:x!tdr3rtsI!zH=Z00!tW29Datatypes6option00C!w4:5!v|$7Prelude5bvmap!zqG1!ur83and!usg3Lib6MState2MS!svi5Frame3mkR!~4>Z!}Bg1A6Shadow3SHBC56Stdlib6ZArith6BinInt1Z3add!sC<6shiftr!tx@!#3a,!xd:2!uBe6Common8PropExec7seg_rom!xRjImageA5bsegsC:!sydGzB:PGzgetcOkB4Head5GGC_H!yYjRzCPS2rz!~=p<af_sp0_range!y$<2le!#5ApSEGTOP_A!s|p9STACK_WIN!s}p6rt_sp!#6Tp:U!tz%TOP!s~q!x=&win!x;<7div_modC!#6C7not!~W@1!#3Z<mul!sC=div!#3w<modulo!sF<=mod_pos_boun!#4f<2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#?K:1!#;_;:comparison00!wn=!sL%e!#6h;4list02I4!sg&9micr!ty$:ZM!s1';!s|%!yo$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK!#9t<3nat!sEC1!u|N2!sRN1!wpB!y#=!sF%!wd76VarMap1t!wV8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x+8!t|37!sJF4K!uHL1!zw>5PExpr!zyF3Op2!y9?!us$!t8F2!sIE3!sIE5!v@F5!uJI3!sMI!t@G6!yQ<8B!sJ&!sH6!}F-CZ!sT$Checker_sou!z-?bool!#Sn-!sF81!t@A=!t@0!sR6!|v&4f!{a5!#8z$5False!#M^3!#9?%or!#LBq<unsigned_lit!t~6;ZifyClasses7rew_iff!#>i2Peano2ltC!vY;6length!wA=prod!#PI=3nat!#R#q9rt_frames!#BPpFRAMES_MAX!#@n<of_na!w3C5mkre!#Ax34Znat5Nat2Z6inj_!#@r4!sH-9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!u3;>pow_pos!sNC3pow!{%84True!#@v=:pow!t'&!#4fD4!sIE7!tq=sub!#YS@;bv_!|-'!y=p@af_client_const!zCq=!t%r!#WY+5munchK!}~A1!t@pwmono!sxi3Mem7mem_inv!tro3stk!svi4Step8rw_cellsI!triCells4cell00K!syt5!#5><to_nat!#YBx9ggc_sav!}Or>e_stack_malloc!{P<!#Nr-2K!#5><!{rj9LiaTuning9zify_done!#BFC!#M4%5!sOK7!vhp8af!#<O$!s|p7a!#52$!s{qrt_live!x683a!#K+$!#Bl91!#7`wstatic!u[qin!u[$!#A|pin_f!xTu@!s}+_shadow!#7Tn7outsid!u$q3ART!tsjRzCPS<cps_realiz!#Exq6ret_s!|Oq8rt_after!}Mtpre!#@Oi3Mem5wr_a!#3Bqfs_siz!ydg!#qa&4sha!#:tp6rt_vsh!~Yqrt_credit!#g`78eq_ind_!y%f3GzB<GzContractsB4T!#mBr8RT_STACK!y2qcall_o!#DJe1B6D_defs;ASTA_unpac!#EIi!#U^%!~u$pc!x:86!x:%!#PS'5Lists4List2In!vQp?!#>t&s!#t2%!t'o<!t',hi!w[hZA_kit<!#?{%_low'!s~g5D_kit>agree_of_!#N4%!#CM3!#^o23!tKm8!tK&n!sym=!uF+!#7|h1B6Zh!wF0!#P9h1B6I_lkit;wr_at_rw_CB!t}n9!s}%sub!#MQ;?!$&R$_div_pow2!#Z^Bdiv!#Z^1!w|lA!#QD&_!x,%n!#BkjCells:!t%%size!#^NA9and_morph!#9f8iff_refl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#`RDapp!#y/+!xS$8PeanoNat3Nat!$0H/!sF67add_0_r!#`t8Z2Nat2i!#{J<3max!u>?@!#bi$_!#TX$_eq!sp<8max_spec!#fc;3app!~3o!z6,pp!#W]t!#TGfGzB8!#W=%B6ggc_hd!s|w!#C?h6I_lift9asta_evt'!}}i4Exec3evt!upr=ggc_pcs_facts!#?};sy!$7ej!#A=$;!#A=$_even!uHr:g!s-$_wfr!$'k<!#8?$s!sG<Bdiv_lt_upper!$-<%!}&h!#@W$ART!#?V'!s~ow!#h`,!#YA;!#_-82ex!#Y[h!#3^%8shad_ad!vVo;!uV'nil!tyn>new!#XT$apart!#=jl;!#=a$tran!#m5oB!#7Z'!t%$por!#u<B;!#yI%_rev!sQB8or!#>>$!#G/E!#nAo=disjoint_f!$D\k!t$%Fstk!vI,_!t6'!t1o;wmono!xY&!|n75proj2!#5Bq<!#5B&pro!$$>i3Tac>!yv+mer!#P'f!#>T+;!s~%byt!#\_n3le8!w<87iff_sym!#}T=7inj_iff!wai4KitB!#B2+CB0!xar=!xa-16!xbm!#KF+split!#NIg!t&';mk_CB!t,%!wm,!#X,$7ListDef6firstn!sE;5skipn!zHjRzCPS3cps".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma gc_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** [pot_keep f (fst r)] at a return: the handle as it was, or a read handle back in read mode. *)
Local Ltac gc_pot :=
  cbn [fst snd];
  first [ exact (pot_keep_refl _)
        | (apply gc_pot_rd; first [ assumption | congruence
                                  | (cbn [pr_upd set_pos set_xnext set_have set_x set_past set_seek g_mode]; congruence) ]) ].

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** B twin (1.4 port): the head's [again] word.  1.4's [GzRel.gz_head] holds it in pad0's bytes [8,12) as
    [CB 4]; PGzgetcB's walks take it as the word cell [C4 (wz ag)].  Bytes-equal recasts, as GzBS/PGzrewindB's
    rwk_recast / rwk_cb_c4 do. *)
Lemma ggc_recast : forall (m : mem) A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma ggc_c4_of_cb4 : forall (m : mem) A pre post (w : word),
  rw_cells bsegs m A (pre ++ CB 4 (le4 w) :: post) -> rw_cells bsegs m A (pre ++ C4 w :: post).
Proof.
  intros m A pre post w H. pose proof H as [[Hwf _] _]. apply (ggc_recast m A _ _ H).
  - apply cells_wf_app in Hwf as [Hp [_ Hq]]. apply cells_wf_app. split; [exact Hp| split; [exact I| exact Hq]].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. reflexivity.
Qed.

Lemma ggc_again_bytes : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g p L. do 16 (destruct p as [|? p]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

Lemma ggc_head14 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (m : mem) A have nxt pos mode fd path size want inp
    outp direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells bsegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how); C4 (wz (g_again g));
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)].
Proof.
  intros until pad1. intros H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  unfold gz_head in H.
  change (rw_cells bsegs m A
    ([C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
      C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
      C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how)]
     ++ CB 4 (firstn 4 (skipn 8 (pad0_14 g p))) ::
     [C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
      C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)]))
    in H.
  rewrite (ggc_again_bytes g p L) in H.
  exact (ggc_c4_of_cb4 m A _ _ (wz (g_again g)) H).
Qed.

Lemma ggc_cb4_of_c4 : forall (m : mem) A pre post (w : word) (B : list byte), B = le4 w ->
  rw_cells bsegs m A (pre ++ C4 w :: post) -> rw_cells bsegs m A (pre ++ CB 4 B :: post).
Proof.
  intros m A pre post w B EB H. pose proof H as [[Hwf _] _]. apply (ggc_recast m A _ _ H).
  - apply cells_wf_app in Hwf as [Hp [_ Hq]]. apply cells_wf_app. split; [exact Hp| split; [|exact Hq]].
    subst B. reflexivity.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. subst B. reflexivity.
Qed.

(** The walks' head (again as a word cell) back as gz_head over pad0_14. *)
Lemma ggc_head14_back : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (m : mem) A have nxt pos mode fd path size want
    inp outp direct how start eof past level strategy reset skip seek err msg p pad1 ag,
  (16 <= length p)%nat -> g_again g = ag ->
  rw_cells bsegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how); C4 (wz ag);
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)] ->
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                              reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros until ag. intros L Hag H. subst ag. unfold gz_head.
  change (rw_cells bsegs m A
    ([C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos);
      C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
      C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p))); C4 (wz how)]
     ++ CB 4 (firstn 4 (skipn 8 (pad0_14 g p))) ::
     [C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
      C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)])).
  apply (ggc_cb4_of_c4 m A _ _ (wz (g_again g))); [exact (ggc_again_bytes g p L)| exact H].
Qed.

(** B twin (1.4 port): 1.4's entry test, both halves ([Gz.GzRead.read_blocked]: no stall, nothing buffered). *)
Lemma ggc_not_reading14 : forall {ptr DS IS : Type} (g : gzst ptr DS IS), not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros ptr DS IS g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H Hh].
    apply andb_true_iff in H. destruct H as [H Ha].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H1 H2].
    apply Z.eqb_neq in H1, H2. apply Z.eqb_eq in Ha, Hh. unfold Z_OK, Z_BUF_ERROR in H1, H2.
    repeat split; assumption.
Qed.

(** B twin: gzgetc's __asan_stack_malloc_0 call takes B/RT_iface's [stack_malloc_contract] by name.  In
    the both world (G's v11f) it already has the form the ASan text's stand-in pair stated (ret_st returns with the
    caller's fcsr), so no stand-in pair is needed here. *)

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv bsegs m.
Hypothesis STK0 : stk bsegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

Definition ggc_saved : list cell := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 8] holding [f]) and the saved registers at [usp - 80], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GGC_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ wmono bsegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk bsegs m3 lo sp1
  /\ (exists j0 jg, rw_cells bsegs m3 sp1 [CB 8 j0; C8 (wz f)]
                   /\ rw_cells bsegs m3 (sp1 + 16) [CB (Z.to_nat (usp + -80 - (sp1 + 16))) jg])
  /\ rw_cells bsegs m3 (usp + -80) ggc_saved
  /\ rw_cells bsegs m3 f (ggc_hd B STR) /\ rw_cells bsegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma ggc_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (MS (mkR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                                   (wz (-13)) a4' a5' a6' a7' (wz f) a0 s4 (wz f) (wz SHB)
                                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz D) fc None m3 (seg_rom bsegs))) cf
       /\ GGC_H Σ1 sp1 f m3).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzgetcOkB ()) [] "#:2>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Lg002;g003NS1;g004CS1<p,2RTp,2Σp,3PMcg005US1=g005oS1>g0076S1?p,2rag008LS1@Q19p,3uspO2S1Ap,2gpp,2tpf@f?f>p,2s0p,2s1f=f<f;f:f9f8f7f6p,2s2p,2s3p,2s4p,2s5p,2s!s?$7p,2s8p,2s9p,3s10!s+$1f5f4f3f2p,1Fp,2fcp,1Bp,1mOSO2f0O5Q!uC$92S1Bg009LS1C!uK$O1Q!s0-Bg00:]S1DQ1DQ1BQ!s/,:g00;;Q10Q11Q15!w;%EO1pB1!wt$FQ1F!sO%!s%$!s/~g00;]Q!y,$<IS1G!x|$!xt&HO1Q1:O2S1IQ1Ig00<nS1JQ!x/&f?!x+%Q1=Q!wz$=IS1Kg00>YS1LQ!wx'RA1O2S1M!s7%f>O2S1N!x,-!wq$Q1AQ1N!sI%g00?iS1O!tU%2S1P!sr+STRO2S1Q!s7'1BO2S1R!s5%Q1OQ!u6&G!u9+SO1S1T!sn%U!y#%f5!tY&=O2S1VfO!y-$Q1V!tM+@GO2S1W!s6+AVS1Xg00B3S1Yf=g00BSS1Z!t6/[O2Q1ZQ!|e4!s%@G!s%O!t7&\O1S1]!s2%^O1!s$3S1_!s;5!sI3`O1S1aO2O2S1b!{h:!{f$f1OOf0!w4+DO2S1c!{w$g00C1S1dQ1:O1S1ef<g00CSS1fg00DmS1gO1O7O2f@O5g00F@S1hf?f>f=f<O4S1iO2i202F'pB0120O2i213t6!s5%1O2i223t5!s5%2O2i233t4!s5%3O2i243t3!s5%4O2i253a7!s5%5O2i263a!sq&6O2i273a!sq&7O2i283a!sq&8O2i293t2!s5%9O2i2:3t1!s5%:O2i2;3t0!s5%;O2i2<2m3!s4$<O2i2=1f!s3$=O2i2>3sp1!s5$>O2i2?3Σ!s5%?O2g00G\S1jQ1gf1f4O3!~G%i2@2c'pB112@g00Hk!#5p&AF!#5u%1mp,3HA0O5Q1Jg00JES1kQ!zL$JaS1lg00L7S1m!t1$MNS1n!#6[+O2S1oO2Q1kQ1og00NbS1pO2!sQ$P:!t9@k!{3U2Q1`!z9CO1S1qQ1o!tQ$QRS1r!#7y$!t<$7O1S1sO2S1tg00R3S1uQ1=Q1DQ1sg00RLS1vO3S1wO1S1x!sA%!se'Xg00RjS1y!sR%SGS1z!sB'!sy${!tA$SdS1|!s>0}O2!wS'S1~g00TDS20!sI/21g00TkS22Q1v!s9&3Q1J!vC$vQ1}O2S24Q22Q1}!sE$O2!sv&25g00UGS26!sv07!sR$sQ1vO2S28Q1J!s7'}!ws&}!sB$!sn,9g00UnS2:!sn0;Q1w!v?'{Q1v!u>+2<g00VTS2=!sV0>!sV-}!#<9%!sY+?!sj$D!tJ$DQ!w^06O1S2@O2S2AQ!wY+2@!t@$S2BO1S2C!wT2Q1y!sH$!wJ'!se%DO2Q!wE+!s9%E!wE-2FQ!w@+!sD%G!v7$v!s4&H!w;,2EO2S2IQ22Q2E!sE$O2S2J!so'KQ!w9+!sa%L!sP$@!w9&M!w9&2@!so$Q1kQ2E!w92NQ!w4+!si%OQ2B!ur'D!w40PQ!w/+!sQ%Q!sQ-E!w/3R!se$D!t@$Df5g00W:S2Sg00WTS2Tg00X:S2U!um'O2Q2HeS2VO1S2W!ux+f0O2S2XQ22f0!uv+Yf=Q2SQ2TQ!sf%!zK%S2ZQ23eS2[O1S2\!si,8O2S2]Q22f8!sQ+^!#@2&!s%&g00X[S2_g00Y;S2`g00YgS2ag00ZSS2b!sI%[<S2c!s1&eS2d!sb$!#=V'2eg00\FS2f!sI%\oS2gQ!s%1g00]NS2hO1O1S2iO1S2jO1S2kO1S2lO1S2mO2S2nO3S2oQ!tF$Q!sv$Q2jO2S2p!s:'c!s+$e!sC'iO2S2qO3S2r!s9'hO2S2sO3S2tO3O3Q2a!sv1gQ2mO1S2uO2S2v!s~:kO2S2wO3S2x!sH'pQ!t7%yO3O3g00]mS2z!t%4h!v1%{Q!tQ%|g00^YS2}O2S2~!x]%_Q2`!td-!ue+w!t8-rO3!u32!tx+!t_/{O3S30!sP%~!#8H%_ES31Q2`O1!tw&_eS32!s7$g00`ES33Q1DQ!s+$g00`cS34Q1Df4O2S35f2g00aAS36Q1DO1O4S37f1!sT%Q!sO%5O2S38f3Q!sJ-9O4S3:g00a_S3;!s=$g00b=S3<g00baS3=!s;'cLS3>g00ckS3?Q3?g00dKS3@Q3<Q!sL&Q3>Q!sB$Q3@g00dkS3A!sB:eOS3B!sB:f3S3C!u\%f^S3!}M%@O2S3Eg00gAS3FQ!s<%1vO2S3GO4g00ghS3HO7O6S3IQ1dQ3?O1Q!t29Q!t,'hHS3J!so$!#CO%2S3KQ3Fg00hkS3L!sL%iNS3M!vf$EQ!sU&HO2S3NO3!s6'2!se+OO3O4Q!tX$8!tU,!vA;j1S3P!tq9!u0>Q3Gg00jUS3Q!tO'3O2S3R!tH&S3S!sfBRg00k<S3T!vg'sO2S3U!u0'7S3V!u3B!s=<A!uEVUQ3FQ3G!tM'6S3W!x1HQ!wt$Q!wo$Q!wj&U!v1'!|#$XO3Q3RO3S3Y!w]K!t@BO!tz0S3Z!su'g00kcS3[!szVR!sz2\!sVHE!wu+O8!s$%g00lG!s_,!|B$]g00liS3^f0f2Q2Sg00m[S3_g00n;S3`O2S3aQ1=Q!s9%[f0f2O2Q3`O3dg00oG!vk$vf1O3S3bO4S3ci2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x!#HC$Di2E4__x2!s4$Ei2F4__x!#I2$Fi2G4__x4!s4$Gi2H4__x5!s4$HQ!#;H0Q2Bg00ofS3d!#=Y%3e!#=s$f3!#@x'f5O2f2!#@Z+!#<S+!}b$fQ22f1!#<S&3gQ1wQ!su,h!su&5!su&1sf6O2f!|x$i!sx,!sJ$4!#BT$3jg010CS3kQ3j!sA+2@O3S3l!#@S&!s+812D!s+$E!s+$F!s+$G!s+$Hf0f4f;!#@>$f3f:f9f1f@p,5USP16O9i2I7__arith!w6$Ii2J2H0!s2$Ji2K2H5!s2$Ki2L2r!s>%Li2M2q!s2%Mi2N2H8!s2$Ni2O2H7!s2$Oi2P2H6!s2$P!sh'Q2H4!s2$Qi2R1r!s1$Ri2S1q!s1$Si2T2H3!s2$Ti2U2H2!s2$Ui2V2H1!s2$V!th'W1H!s1$WQ3k!#G#'!vg&m!s7,!v]%nO2g010]S3o!v%%g0127S3!s-$^S3qg0136g013VS3rQ1Dg0146S3sO2S3tg014US3u!#NC/3vO2S3wg015lS3xO2Q22g017DS3yQ3wO1S3zQ3yQ3x!#8%${g017dS3|Q3s!}=$qQ3y!sZ%8IQ3wQ3zQ2S!s@$zO2Q3x!sc'!s<'!sq'O<p,5FRMAXO4S3}Q!t$$8kS3~!sU%!#Gs$!tH,40Q3~!t`%4!sD+zO2S42g019PS43!#Fg-44!sJ%!#Fa%2S45!#Hn&@O2Q2I!z:/S46g01:AS47!#Pj&!#Wx$48!s6$8O1S49O2S4:!#Il%48O2S4;!sy&!sB%<!sB%g01:iS4=Q48!s?&>!#I1'4?!s/'@!sa'!so$Ag01;FS4Bg01;bS4C!sc%f1O3pB0000i2X2Ha!~c$XS4DQ4AQ4B!si'>O2S4E!|U-XS4Ff1!#H>/48O2O2Q4;eS4GO1S4HQ4?!#3O,!#C_$z!#CV6|O3S4IO3Q2}O2Q!#B~'Q!#Bw%Q!#Br,!#BD%3O2S4Jf2!#BD,4Kf1!s5/LQ!#BI%!#9wX!u-%qO2S4MQ3QQ3X!#9-&4N!#:y^g01<FS4O!t3$X!t6'!#VmU2!yL$O1S4P!#V_,4Q!s/'R!#Vy14SO1S4TO2S4UO3S4V!uL$O!uL+W!#=G`!#>[$RQ3EO3S4X!t'$!uR_!s%74SO1!s$SS4YO2S4Z!u^+[!u^g!s+%O!uY:\O1S4\!tL%]O1S4^O1S4_O2S4`O3!s[,4RO1S4aO2S4bO3S4c!vT$!#E6'4d!ty,!#F=9!#EXCQ3Tg01<iS4e!{=,!~q%fQ19O3S4g!#Ef+4h!#@r&Q3]Q3cpB212A!s+$B!s+$C!#?D$!#?<$!#?4$Q!#>m+kQ1qf2O2S4iQ1kg01=LS4jf3Q!z5%k!sB%l!sO$Xf2!#6F%mQ4Y!#[A%XQ1Xf4Q4_O2Q!v6%nf3O2!#?7+4O2S4oQ22f4Q4>!#WY+!#>+Ff0Q1op,2l!#:y%f9p,3LOWp,4USPH!s3$UO!#=+$Ii2Y7__sat1!#=I$Yi2Z!s7&!sH%Z!s='[!s=&9!s7$[i2\5cst!#>@%\i2]4cst!#=Y$]i2^6FRMAX!sD%^Q1JQ45Q22!#9O%!uI%eO2!#=-$g01=iS4pQ19Q1AO!sL&O3g01>S!#cH=g01@1p,1mO1Q3}Q3{Q!#;:&40Q41Q42Q44Q46Q!#7D;!#VP'qQ2sO3O3S4q!#7D:!#6hD!#60`Q!#4Y%!{~'!}vmRQ!}F$!}3%r!#5f1s!#M2I!#5;p!#of:2Q!#oA+S4tO1!s$[S4uO2!#3n1v!~R]!~H$Q4kf1!}y/2!}y,!}v%kQ4uf3!}d:!}^93usp!}d$f8!}^'!}W$!#GQ$I!};-\!|k%!|a'kQ4u!s_$O2S4weQ4w!tz$FQ32Q1EO1S4xQ!s%%!#G7&f4Q4j!#f=&!x82SO1S4yO1S4z!v]%{O1S4|O2S4}O3!sf5!#85$~O3O2S5!#L#%Q1|f5Q1sO2!#HF$51g01ALS52Q2_Q3r!vj%O2S53g01B^S54!s9%f!#fG%O4Q31Q53O1S55O3p,1mf5O3S56g01C>S57Q1g!s<$6O3S58g01DPS59Q1gf7O2S5:g01EbS5;Q1gf8!vu%9O4S5<g01G2S5=Q1gf9f:Q2_g01HFS5>g01IYS5?Q2gQ2uO1S5@f8O2S5AQ2_Q5>Q5?Q5@f7!~s%5>!#_9$O4S5BQ!sv%:Q1Xf;!#85$5C!s\+g01JlS5DQ4jQ1X!w>'O!w>1HO1S5EO1S5F!w>$5GO1S5HO2S5IQ5CO2O1!tI24S5J!tG&;Q5Ig01KLS5KO4S5LQ1;Q!$&X4!wd$>Q1?Q1MQ!#},/WfVfU!#},-!#H7$5!#}^%!y<1!}^2G!s;1!sM+TO!}UE2S5N!t1-!#^+$5OfQfPfOfNfMp,2s2fT!$'S+Q1W!$'Q>LfKfJfI!$'Q'g01LlS5PQ2hO1f=!$'X&S5QQ3of?!#8};3fB!{#&kQ1vfB!s0'!#]j$5R!s4'|fD!#re/!s+%!#9e%4:Q4@Q4DQ4FQ2AQ!#oY0!#Jk$g01N!xS$SQ2HeO3S5TQ2Jg01NnS5Ug01OJS5V!#NF-5WeS5XQ5WQ1rfI!t^&YQ!#uz&fJ!#VW'Q1zfJ!tl&Q1|!s2&S5Z!#q=,5[Q20!s@$Q5SQ23eS5\O3S5]!#q5+5ZO2Q22Q5Z!#Wz&5^Q5UQ5VfK!sx&_eS5`Q5_f0Q4BQ4Af8f0f1O2i2_1!#Mz$_Q4AQ4!#5H$_f9Q4GO1!#MF/!#=19g01PdS5a!s1%QMS5!#=>$!v$$cQ2nO3S5d!#=T%!sM$Q5c!#kb$5e!s7-sO3S5f!#j:$}O2S5g!#kA3!#lc'vO3!#kU3!sC+pO3S5h!sw&i!sw%z!tN1!s2$1ZQ4PO1O2!sQ&j!tr4f!s/$!u?$k!t@+!uB6!#md$lO2S5lO3S5m!sH4wO3S5nQ5e!#m>$!u\+O2S5o!u^&!s/,g!#@b+!sR&!#Q-1!#lQ,8f3!#Q>/6O2S5pf6!#Q/,5qO4O4!#Q3C!s=:I!#eh[!#jT'G!#6;%rO2O3Q3X!#jILQ!#e,\!#R/%K!#K$&|O2S5!xW$t!#C=&!slO4`O3S5u!#K`+5v!#Dq`!#Tr$N!#A%&5w!sua!tv%NQ4UO3S5x!#Di05y!#Ey`X!#hv05z!#FpfKQ3EO3Q3QQ!#Rj+5{!u|a!#Qf$K!su+|!su+!#PW+!#E1R!#hc$!#h[$i2`4__x6!s4$`Q!#5r4!#h[6!}I$}f4!#7{-~!#Cq+1Q!#QH$|O2S60!#CH'!s='_O2S61O3O2S6!#;%$q!sx$63Q1kQ4jf7!#R'$64f4!#Ne&f7!#C]$6!#a7$Xf7!#a9$!#R507!#G:,8O2S66!#R5+7O2Q22f7!#R2D!#GdC!#iJ-!s+$`f0Q2DQ1o!$&m'!#D,$Pf9fKfU!#H&&!#i^$!#Rj0=!#H9$i2a!#RB$3!#hc$ai2b!s7&!#hR$bi2c2z!#j6$c!uL,L!uL%L!#R5&!sF$Q!s+$T!s+$U!s+$!#hx%!s+$W!sv%!t5'd!t5&!#jy$di2e!s7&!#I{$!sx%!#Iu1!tL'?!tL%?!#S[2Q!#SV%@Q19f?O2O2f?O3g01R6!#SY5f?f@!#S]$!#AQ=C!#AQ-CO2Q!#AF-E!#AF<!#A:45SO3Q2JQ5U!#@_%H!#?8$67!#@_+I!#@_/I!#@_,!#A4%68!{b-69Q20!s@$!t'%!#@U'68!#@U$6!$-~&!#@R%!#AL$Q!#?oB!#>A&!$-m'6O1O2S6:Q5lO3S6;!#=+3pO3S6<!s=4{O3Q5fO3S6=O3S6>!#?x&6?!t@&6?!#=7-!#g;8!s+%!#<r$f4Q5pO4!#gC-f1Q39O4S6@!#=-~!#7b+!#=-64yO2S6AO3S6BQ3N!#=+~1!#|/&!#h5'5sO3S6C!#<yH!sa14`O3S6D!#<y+6E!#<yf!#V|'6F!#<yfR!#<y$6G!#:106H!#<&`N!#<y06I!#\klK!#\k,6J!#my06K!z,I!ue&!#?`'6L!#<c3!$#w$3aQ3bO4S6MpB!#<rP!#<jD4Q1XQ5}f5!#~@,!#<]'2Q4jf4!#<]%N!#<]'!s='_O2S6O!#<]$P!#\;+5!#<I'8Q1vO3Q66!#<m%6!#<m%Qf7!#;nK!#;hI!#;e0LQ1of6fGfQ!#;h23LOUO<!vZ$!#\t$!#:qM!#:O6:Q1ug01SLS6Rg01TaS6S!#|0/6TQ3vfA!#:W$f0O2O4O1f;f1g01V6S6UQ1u!#7~$fB!sK&1O2S6V!#8/%!#S5%O2O2S6WO1S6XQ4BQ6W!sh%QS6Y!se&C!se&!sP$!#RE%6ZQ!$Lf$S6[Q3kg01VkS6\Q6ZO1!s6%XFS6]Q6TQ!sY$!s9$Y[S6^Q3v!s9$g01[2S6_!s6'!s$%!#<>=F!#<>-F!#<>1H!#<><!#:I;q!#yZ$6`!#9Q%a!#9H+S6b!#i@M!$8UWR!}[2c!#6~DT!~k/dO7S6e!#4$fX!#I{4!s},!uQ9!t|I!su+O7S6fO8S6g!#sJY!zF$0!{#%hQ22f1!zL%iO2S6j!#H/%3!#H/-!sX$!#h6$22f3!s<$!~z4!#h23!#f,&!{V$8O2fIf!#F|&O5!~;-!}o=6[eO3O1i2f1R!u=$fQ6XeQ5UO4g01\PS6kQ2_Q53Q!#fM'B!#fM'55O3Q6VO2eO!$6b$X!s+$_f8O:g01]dS6l!~c,!#Ex%_5S6mQ1g!#cQC@Q19fAO2S6n!#c[,ZfYfXQ1AQ6nQ5MQ5NQ5OfTfSfRfQfP!#b8$W!#b8KOfNfMfL!#b8'Q!#b3&@OSO2O4Q1;Q1BQ!$fY8!x\-!$d=%1!u>'>!sE$!$fA$Jg01`NS6o!uL,FO2S6p!uL,!uF$p!u3%\!u3K!sr&!yo$q!u4$!z1$D!t@%abS6r!td%3!#JL%6pO2S6s!#8i$Ef0O6!sQ%c8S6tQ6TQ3vQ6s!s@$!$\Y$1dMS6uQ1gf0f2Q4jg01e]S6v!vA$Q1ZQ15O1S6wO2S6xO4Q!sR&g01g2S6yf2O1Q1zQ!sW'!sO%zO4O2S6{!#6?$i2g2m!$_C$gO2i2h2ms!s4$hf2!tT$Q1=Q32Q3tO1S6|Q!$6V%f1!$M=$3t!zV&3sf0Q2hO4Q3vO3S6}!#JD%!sc$53O1S6~Q!#:1%!sc$6T!sH+1DQ!$^r%!#r_$o!s@+4xg01hBS70!sE,!s2&!#:v&71!sn-g01iVS72!sT,4jQ!s5&!sW&!#j1,73!sa%22!$T}&74!ta-|f0Q49!#p}%!sK$Xf0!vk'O2!#:o%O2S75!#:,&O2S76!}B&=O2i2i3Σ!v|%iO2i2j1c!s3$jfKf3p,3SM0!}50MQ!|z~!|z3f@!$$V&FDOp,3MSTQ6Y!wy$sQ2hQ2hO3!#Bb%!s7&i!#BY$!s4&!$SQ%3O2Q2S!s;%O2O3g01jmS77Q1:!$l+&1kKO2!s6$=Q1:!$iD&!#of6!s5/!s;2!s/$4{!#ofG78O3i2k2tp!w5$kQ2SQ1:Q78O2!vx$p,3TPAO6!$=2&p,4CREDf0f8Q77Q1DfA!#3`%!#uC$A!}j%0O!y6%kQ4jQ1oQ1mO2S79!#xv&7:!#Rw&X!s9$g01lcO2S7;f0!#9Z&!y[%2@O2S7<!yY$!z,/2@!z,&!ye'i2l1z!u:$lQ6U!t\&!w~%fA!t\%!tD+7;fAO2S7=!t8,A!sx&pO2S7>!t8,A!t8,S7?O2S7!t_$AO2f7Q6UQ7:Q7A!#F1$!s5$=Q7@!#BI=!$Pc%7!$=A%fD!#BL1F!#BL5S7C!#Wg/5TQ2JQ!#q:$5YQ5[Q5]Q5^Q5`Q5_!#=q,!#B|96;Q6=O3S7D!#B|$7E!sH&7E!#UO7!#Ts~!#Ts$!#j{,6B!#j`0S7F!#T]|!#jJJ!sS%!#j<+!t`C!#ida!#iV%!#T`'7G!t?D!#i%`!$0Z%!#Tt'7H!x#J!$1M'b!#Fd$!#HC'!#hZd!s+$!#Rf6!#h'-2Q!#gy,2Q!#go$Q!#gb$64f!s3$!#gK%Q1Xf5!$:H,7If7!#Lb%Xf6!#gM$!#RAs!#g',fM!#49$6fHfR!#RA>!#5l,!td%L!#fIU!#Ge57=eQ6UQ7>Q7!$#];7BQ!#3r[!#zm2wQ4q!#z;/j!#4-+!#cX-6:Q2pO3!#y4'!#y0&7J!#4E&J!#bnQ3Q35O4f4!#bn04!y:$O2S7!{N$!#5$@!#3|D!#uwD!}KE!#rn,4[!|=[!wK0!#[k'2!#qW+4!$7{$!#[r41Q4jf2!#[r$7L!#qQ0!$8`$S7M!|`$3!#Oo&4!#<~%NQ4YO2S7OQ7O!|5S!#[D0fMf6fH!#ov1O8!{r/fL!#Q5+!{ph>eQ1r!#=p&!$x]&fB!$xY-fB!sD$!#lV$!s2'!va+20!s:&Q!$x6-1|fC!v>&P!#Zj$7P!s`&!s^'6!sH&Q!$w}-1|f!$,$%7Q!#4A$7Q!$x//Q2:!sH&!$wR+1zfE!#@%+!sN'=!s;'!sN,|fF!s9$fF!$`++z!s:&!sG&G!s3+67Q!#o#+O2Q23Q5^!u3,!#nj%!$~E/|!$0T&7R!u3&R!u34!sH%!$}h,zfL!s9&!u30L!sN3|fM!s9$fM!u3/M!#pA+|fN!s3'f5Q2[O1!ti$!$yb%!#B&$S7Sf=Q2V!sB&!$y;%!xM'!#Ab7!$0c35lO3S7T!s='!$H>-!$0i'{O3S7UO!$uB2n!#5W&h!s[-!sR$VO!$uB+!#^`,7W!#5;+:!#BZZ!$mA_NO3Q!$qj/S7X!#?HC!$RQ]!$k|-!t6D!#ECl!#s8+!$ow&!ug+!tTD!$oG'Q3\O8S7Y!#@{^Q!zD2!$k+'3!$k++!$k{1S7ZQ1JQ!$kt&!{4&!#8N'5!#m;%!#8G/jQ3j!sd'[!#7WL!#@f$!$k7$fR!$k3+fLO!$SK$I!#6{,K!s+$L!s+$!#oc$N!s+$O!s+$P!sJ-!#7k$R!s+$S!s+$!#7w;O4!s$%!#[d&nO2f1O6g01n9!#`D,@!#Uj$loO5eO^f2Q1;!#^TgQ!#^O-GO2S7\!#^O0!s6$s2f]!#^OK!#^E2Q!#^@27\O2S7]!#Dc$F!#^@%Q!#^;'7]!s;$5Q!#]4&!y_$g!s-&hS7^f2O5Q!#YY-!s-$i!s-&jf0!uy&!v8R7^f3!t#8Q!%>-$2fNO3f0!w-eIO2S7_!w-2_!w-%_!w-n_O2S7`!w-%H!w-5`!s;$!w-;f5!v&2!ud82!udEJO2S7a!ud2a!ud%`!ude!|H'7aO2S7b!ud%I!ud5b!s;$!ud<6!#cn'!#cf,2O2Q!#cK,!#cC,2!#cC;2O!#cC1!#c2&!s@$!#c//!#bs&!s@%3O3Q!#a{-!w@'!z<&6fR!z<%!wF04!wFELO2S7c!wF2c!wF%b!wFe6!wF'cO2S7d!wF%K!wF5d!s;$!wF<8!wF74!wF<4!wF<4!wF<4!wF<4!wF9!w//5!w/EMO2S7e!w/2e!w/%cp!#mfP3O2!w6:7!w6'eO2S7f!$#I%!w65f!s;$!vs$!#mT&3Q!#m7-Q6yf3O1Q!#lz$!w[89!w[75!#lc41!#lc+!ws75!ws<5!ws<5!ws<5!ws'!#k{'1!wq&!t%%|f1!#kx31!#kx5!xV/!|p$:fV!|p%!xa&7!xaEOO2S7g!xa2g!xa%e!xaR5!xa<9!xa'gO2S7h!xa%N!xa5h!s;$!xa05!xa45!xaA;!xa78!xa54!xaA8!xa<8!xa<8!xa<8!xa44O2S7i!xd04!xd44!xdB!u]39!u]55!u]A9!u]<9!u]<9!u]<9!u]45!{@25!uZ45!uZ>!{>&>fZ!{>%!uc0;!uc57!ucA<!uc<<!uc<<!uc<<!uc48O2S7j!uf08!uf48!uf@!u%3=!u%<=!u%<=!u%<=!u%49O2S7k!u%09!u%49!u%<!wg&Bf^!wg+!u2,?!u2<@!u2<@!u2<@!u24<!yr2<!u/4<!u/>!tb3A!tb<A!tb<A!tb4=!tb2=!tb4=!tb:!vi&Ffb!vi'!tk-C!tk<D!tk<D!tk4@!tk2@!tk4@!tk<!tF3E!tF<E!tF4A!tF2A!tF4A!tF8!v1&Jff!v1'!tO-G!tO<H!tO4D!tO2D!tO4D!tO:!t&3I!t&4E!t&2E!t&4E!t&6!uQ&Nfj!x\-!t3'K!t34H!t32H!t34H!t38!sf'I!sf2I!sf4I!sf4!tq&Rfn!tq$!so%K!so2L!so4L!so6!sW-M!sW4M!sW2!tF&Vfr!{o/|fO!s`4P!s`2g01oNS7!$8;$fU!#A4DmO2S7m!#A41mp,2s2p+01D!#A7QS!#A7;W!#A7&!t@$!#XW$fl!#A74n!s;$!#A7/S!#A73S!#A7@YfMO6!ui$>!s%$J!ux?nO2S7o!ux2o!ux+E!uxRT!ux<X!ux'oO2S7!$J7%m!ux5p!s;$!ux0T!ux4T!ux:S7q!u{&0O1!#G,'V!$=m-!$57$rfZO5!vP'O2!vL07q!s`+W!#YO&rf[!sV,!z_&[fw!z_%!w&%!w#:pO2S7s!w#2s!w#+G!w#RV!w#<Z!w#'sO2S7t!w#%o!w#5t!s;$!w#0V!w#4V!w#:!v8+Y!v8,]O!#Ck&!uy:qO2S7u!uy2u!uy+H!uyRW!uy,2!uy1[!uy'uO2S7v!uy%p!uy5v!s;$!uy0W!uy4W!uyCZ!ym01O2S7wf^O5!y5&_f{!y5%!v4:!wm$x!v42x!v4+J!v4RY!v4,4!v41]!v4'xO2S7y!v4%r!v45y!s;$!v40Y!v44Y!v4<!u]:tO2S7z!u]2z!u]+K!u]RZ!u],5!u]1^!u]'zO2S7{!u]%s!u]5{!s;$!u]0Z!u]4Z!u]8!xi+^!xi05O2S7|fb!xi+cp+01@!#lJ&f0!v56vO2S7}!v52}!v5+M!v5R\!v5,7!v51`!v5'}O2S7~!v5%u!v55~!s;$!v50\!v54\!v52!uL3wO2S80!uL1!s6$!uL%N!uLR]!uL'1f8!uL1a!uL&80O2S81!uL%vf1!uL281!s;$!uL-1f]!uL/1Q6yf]!uL0!xS+b!xS09O2S82ff!xS+gp+01D!xS-!v#/yO2S83!v#23!v#+P!v#R_!v#'3f:!v#1d!v#&!sN%zO2O2S84!v-%yf4!v-34!s;$!v--4f`!v-/4Q6yf`!v-2!t<,e!t<0{!t<%5!t<%zf5!t<35!s;$!t<-5fa!t</5Q6yfa!t<-!wB+f!wB0=O2S86fj!wB+kp+01H!wB/!to&g!to0}!}q$!tl$|f7!tl&!#DL%hf8!#H/$!%=0$8O2S87!s6$7Q1gf}!sE$!%=:-!t$0~!v:$4!v>+!ui'!sJ-!~b%2O2f~!#be&!ul%9fe!u{/9Q6yfe!u{7j!u{0AO2S88fn!u{+op+01L!u{'!v%,!uW&jf:!uW/;!tx%!%@+$+01Af;!uW+;!uW4p+01B!uZ1!sm%<O2S89!sp0Bf<!sp+<!sp8C!sp'!vJ?D!ws$+01Cf=!vM/=fi!vM/=Q6yfi!vM7n!vM0EO2fr!vJ+s!}+$!vJ4!uJ%>!v92Ef?!uG+?!uG8F!uG/!s^+Ff@!s^+@!s^8G!s^%!u}?H!u}'GfA!u}/Afm!u}/AQ6yfm!u}7r!u}0IO2fv!u}+wp+01T!u}5!u8'HfB!u8+C!u88JO2S8:!u;CK!u;'JfD!u;/Dfp!u;/DQ6yfp!u;0!sz=LO2S8;!s}%KfE!s}/Efq!s}/EQ6yfq!s}+!v8+v!v80MO2fz!v8+{p+01X!#3X-!tU:N!uQ'MfG!tR/Hft!tR/HQ6yft!tR-!sN'Ifu!sN/IQ6yfu!sN&!tx+z!tx0QO2f~!tx'p+01@p+01\!t{/!sr$Kfw!t%/LQ6yfx!t%3}!t%0T!uB%BO5Q1!&Hr~!&Hr&!s/@I!s%$!tf$dQ1KQ1L!#<?'p+01dO2S8<!$[^,>f=f<Q1AQ8<Q8:!&M@-f5!#<Y&2:!#<YJ!&DV-g020eQ1MO1S8=p,2fcQ1ef]Q1fQ!&D=%!%we$0O2i2m2t!%5l$mO2i2n2t!%we$nO2i2o2t!%x%$oO2i2p2t!s^%pO2i2q2a7!s4$qO2i2r2a!sl%rO2i2s2a!sl%sO2i2t2a!sl%tO2i2u2a!sl%uO2i2v2a!#Et$vO2i2w2a!%yk$wO2i2x2t!sB%xO2i2y2t!sB%yO2i2z2t0!s4$z!yn,Dp+01`O3fJ!x@j!xvdf!xv6fO2S8>!xv8>Q8;!xv:<!xvWQ!xl-_!xl7!xf'!x`'!xZ'!xT'!xN'!xH'!xB'!x<'!x6'!x0'!x&'!w|'!wv'!wS~!wSMg!wS6gO2S8?!wS-?!wS+?!sL,MO2!w]:=!w]c`!w]~!w]B!|G,H!#4N$3f0!w<j!wi[i!wi6iO2S8@!wi-A!wi+@!sL,O!wi<?!wicb!wi~!wi<!wL~!wLDj!wL6jO2S8!&`{-Bf>!wL&A!sL,P!wL<@!wLcc!wL~!wL:!|/,Lp+01h!|/~!|/7!wX-l!wX6lO2S8B!wX-Df@!wX&B!sL,R!wX<B!wXce!wX~!wX4!w;~!w;;m!w;6mO2S8C!w;-EfAf=!w;$C!sL,S!w;<C!w;cf!w;~!w;2!{e,P!z-%!{e~!{e,!wG-o!wG6oO2S8D!wG-GfCf?!wG$D!sL,U!wG<E!wGch!wG~!wG+!w&~!w&2p!w&520O2S8E!w&-HfDf@!w&$E!w&,VO2f<!w&8F!w&ci!w&~!w&&!{C,T!ui%!{C~!w6/r!w662O2S8F!w6-JfFfB!w6$F!w6,XO2f>!w68H!w6ck!w6~2!vq~!vq%s!vq63O2S8G!vq-KfGfC!vq$G!vq,YO2f?f;!vq6I!vqcl!vq}!zy,Xp+024!zyw!v}-u!v}65O2S8H!v}-MfIfE!v}$H!v},[O2fAf=!v}6K!v}cn!v}w!v`{v!v`66O2S8I!v`-NfJfF!v`$I!v`,\O2fB!~T$!v`3L!v`co!v`u!zW,\p+028!zWn!vl-x!vl68O2S8J!vl-PfLfH!vl$J!vl,^O2!#GK$!vl4N!vlcq!vlo!vOry!vO69O2S8K!vO-QfMfI!vO$K!vO,_O2!#F_$f9!vO2O!vOcr!vOm!z5,`p+02<!z5e!v[-{!v[6;O2S8L!v[-SfOfK!v[$L!v[,aO2!#Es$f;!v[2Q!v[ct!v[g!v>i|!v>6<O2S8M!v>-TfPfL!v>$!#I@,bO2!#E/$!}F$!v>/R!v>cu!v>e!yk,dp+02@!yk\!vJ-~!vJ6>O2S8!&8=-VfRfN!vJ$NQ8<!#D9$f>f:!v@0T!v@cw!v@_!u{_p+01@!u~6?O2S8O!u~-WfSfO!u~$O!yJ,eO2!#CP$!|d&!v0,U!v0cx!v0]!yB,hp+02D!yBS!v<1B!v<6AO2S8P!v<-YfUfQ!v<$PQ8?!#B]$!#7O%!v2,W!v2cz!v2W!umZC!um6BO2S8Q!um-ZfVfR!um$Q!y',hO2!#At$!|7'!uw+X!uwc{!uwU!x{,lp+02H!x{J!v'1E!v'6DO2S8R!v'-\fXfT!v'$RQ8A!#A%$!#6N&!uy+Z!uyc}!uyO!u\QF!u\6EO2S8S!u\-]fY!&F}$8S!xa,kO2!#@@$!{\'!uf+[!ufL5!uf9~!ufM!xY+20p+02L!xYA!ur1H!ur6GO2S8T!ur-_f[fW!ur$TQ8C!#?M$!#5T&!uh+!%'_Kf7!uh8p+01A!ukG!uNHI!uN6HO2S8U!uN-`f\!%]h$8U!xB,nO2!#>g$!{+'!uX+^!uXL8f4!uX:B!uXE!x=,4p+02P!x=8!ud1K!ud6JO2S8V!ud-bf^fZ!ud$VQ8E!#=w$!#4]&!uZ+!%&#Kf:f6!uZ:D!uZ?!u=?L!u=6KO2S8W!u=-cf_f[!u=$W!sL,1O2!#=@$!zW'!uG+a!uGL;!zW$!uG7E!uG=!ws,8p+02T!ws/!uS1N!uS6MO2S8X!uS-efaf]!uS$XQ8G!#<M$!#3f&!uI+!$~BK!#<v$!uI8G!uI7!u+6O!u+6NO2S8Y!u+-ffbf^!u+$Y!sL,4O2!#;n$!y|'!u6+d!u6L!#EF$2!u66H!u65!wQ,<p+02X!wQ%!uB-Q!uB6PO2S8Z!uB-hfdf`!uB$ZQ8I!#:{$!~l'!u8+f!u8L!#Jt$4!u86J!u8/Q77Q1>!tn6QO2S8[!tn-ifefa!tn$[!sL,7O2!#:?$!yD'!tx+g!txL!#C<%OOf1!tx2K!tx,S8\!tv$!$:d$!w2%!$\p&p+02@!$;f,2Ap+02]O3i2{4Hc2!'QM${i2|3ms!|M%|!sp/;!$;Y-Q8\O!u7$?O5g0229S8]Q!&@80p+02R!$@=$D!$Ac$p!$Ta%!%j;$!t0$lfw!sN$p+02BO6!sN,L!sN$!sj%4Q!t'8S!t''!$?k&f0!s=$!~+$O!$8g$lft!s:'2CO6!sQ+!s;+R!tc$O5Q77Q6|!${p1p+02:Q2hO4S8^Q3vO3Q6|g022US8!sO4;!sO$f0O3i2}1l!tM$}!%p2&tQ8^Q8^O3Q!s_%!su'2S!s4%!&RW$u!w3+>O2S8`p+022O6!sZ,8`O3g022!%}?'AF!wK$!~i$!tS'p+01Df0O!%QY'!ud$!$LH%!%_A$!sP$!$m+'S8aQ4j!$vD&!sw$O2Q1m!$EB&3kQ1kQ8aQ4aO!%af$l!sx&O!%PL&8!&#\01f0O4S8b!${'&p!#Kc$!%s%%!tQ'>!tQ,!%;U$!&vc$f!ta$c!u}&O!%SK%i2~1n!za$~i301ppB1130O!$T''!u_+<!u_2!$z|,S8d!u_2@!u_7d!u_2<!u_4!uP1B!uP4?!tB/e!uS'!uJ%?!uJ,!uE%!u@,!}R,Ep+02aO3!$sX&!v'&!uO&8e!u=2C!u=7e!u=2?!u=BE!u=4B!u=/f!u=1B!u=?!wE-!${r,S8g!u-2D!u-7g!u-2@!u-BF!u-4C!tB/h!u-1C!u-;!wC,Ip+02e!#:>$kQ8f!u'2F!u'7h!u'2C!u'BI!u'4F!u'/i!u'1F!u'=J!sk0!$}7-!t_1D!t_BJ!t_4G!}U5!t\%G!t\9!v_,Mp+02i!v_$!v=&i!t\2F!t\BM!t\4J!t\;J!t\:!#9&$!w~-L!t@&!sx'!$}t%4jf0!%}3$8j!#De%lf5Q1op+028O6!sW,!%#5%79O2g024I!#7'0Mp+01]!t#%!#7'$Rf>O8!u;0!$~}/!&|oH!&|$>S8k!vs&!'nH~1GQ!'6b&!s$]S8!xf$I!xf$6R!#<t%!'+L%S8mQ1Dp-!x/%_!#98&1g025c!w+-!&X1&!sd/!#?6$1!&X@$!&#l%53!yk%f0Q6TO3S8nf!$O+$Wi311epB0131Q3t!#<G$f0!&3M$8o!sL'!sG%f0O>i322Hx!s6$2i331!s1%3!tp+!xL%!%l6%1!&=f$!$k-$O2O2S8p!zW,33g027;S8q!&<R1p!#F0$!&<U,p,1mp+02ef1p+0!v/%2!t=$!&G`,p+02h!tB-!&GW&O1Q4Bf2!tn$2Q8p!tq02!sU%!$fm$O2!ss0j!&?w'!ss/f0!sd,3!&G&>p+02n!%i~$8r!zS$v!s9$!&'e0p+030!&'h68s!&vq&!sp$V!|z$S8t!sp,VO2Q4<!sp/2X!sL&uO2S8v!sv1wp-!%Rd$D!%h#&!%v724!x5$O2S8xf2Q!%ukF!%e-C!%~?,!%dL+A!%gTMg028TS8y!sB7f4O6S8z!&HZG!&$X'8{O7O6!%emHi344__!'u'$34!v^,1k!yd%S8|Q1Jf3Q6iO2!'R0'!#6z,!%di,34!yP%+032f;!'7p&f;f7O!&ej$Ii35!&dJ$65pB2135i36!s7&6!s7$6i37!s7&7!s7$!'9~$!&QC1!{$-kf4!{$%4!{$/S8}!~Q$2W!|Q$!{G%!{e%!{3:8rQ!zM+8tQ8wQ1rp+02W!%5r%!'o{&49Q1vO3S8~O1S9!%6C%!zV%!%i'$49Q1z!zg,O2Q8u!%vC/!sB'Q5S!#Co$!{7%91eS92!$nW$8vQ22Q8u!sh'5UQ5Vp+02Y!sR&3eQ93!&$;5!u&$37!%r{%!'v?&+038!&ee-!s7&!&eh&!s5,S94!ty3!s@$Q5\!%>M%!}?$9!w9%Q94!sk'!to'39!sn&5eQ95!yd-!s%4!&6]1!&e@+vO3Q7DO!&e6%96!sP&96!&%FD5f2!'M\58O2S97f8!&%O,!&{P,!&%]$!&&-55!se&7O2S98O4S99!'if-O!&|'~!&|'B!#=d$4O1S9:O1O2S9;O3!&f,P6d!&5S_3GQ3T!t]'TO2S9<!#4+&9=!&+td!&6w@!&er$!tJ%SO2S9>!tJ+?!t$aOQ1DQ9>!&e}$9@!&cv/!vpD!&eMmX!&eM,9A!&9^/!#9ZXQ6cQ!#9X9:O6S9B!#9$$!s$1!&9z^i384__x7pB0138i394__x8!s4$9!#9b3!s%4!&{y6!}~$C!&f?/22f2!%ex$jQ3!&1W&3Q4jf5!&1W$9DO3!s=2_O2S9EO3O2S9FQ1kQ1qf9O2S9GQ!&f;$:!&f;$9H!%\~$!sc$:!#8C$9!&0j%Q1Xf:!&{p,9!#NT$1kf8f9O2f@!#;q6!s+M!&;nCpB1138!s+$9!#<g'22f!+&|%O2Q2Dp+02a!&<:&!'Ou+Dp+03;f6f@p!#Vr%36p+03@!&<L7!xe%I!#<`-3:fC!#<`$C!#<`-!&3i$!%{<@!%{09!&|#$!&{t$!#>-7!#=c/n20010!s#$211000!s'$i3:1o!sg$:Q5UO4Q!&]m3p+02h!#HA/f1O2!#J7$2!#IY$O6g0298S9Jf1!#H^'O3g02:KS9K!#a}+gp+02fp+01af2fC!yu$!#L'%;c!#Kp-!sY,if1f0Q53Q8nf0i3;2H!tI%;p!#K`+!#KS%!s:,!#HF>l!#={%!#GQ&l!#HC3!#Hi%O!&hS6!sj%T!#@k%!sj'T!#H=4!#Hc%9LO2S9M!sp0!#AW$U!sj%!#AA-V!#AA2V!#@W&9L!#AA3VQ49Q!#A/&9MQ22Q9L!#A/3!#Be$S9NeQ9N!#A/;5!#A/46!#A/26!#A/0!s5%S9O!#A/36!#A/5O!#A/%O!#A/3!#BR$S9PeQ9P!#4t&!#KJ77!'fA09Q!#?/C!':NbO!&|H$9!'VZ'!saO4`O3S9S!&3p'S9T!#9y'6c!#8sH!v-'!#7I&0Q4jf1Q4|O2!#7F'!s:'_O2!#7C$U!#KJ$2O2S9V!#5r4!&j;&p+039p+034O!'1^$I!#4V%8!#4M&!#4I$!#4CQ!&AF$!#4IBO;!#3F/8Q9Jf2!~{,O3g02=;S9Wp+01bp+02NQ1ZQ4zO1S9Xg02>R!s@2]O1S9Y!s6%9Xp+01F!~fAk!z7&Z!}},k!~i5m!#T-69[!~l0S!|r&\!sp,S!~o5!~N%!sp3]!{V78x!{A,!z0C!'^9-!yh@!yb$kf0f0!tR$12D!#rb$UO!'xa$I!w~G!vq;9ZQ!v3+9\Q!uMb!&U?&!'D\$9XO2S9^O3S9_!uf$!sE2Y!{_$!uyMQ1Xf0!s|&`!s3&!&s[&!v4~!v4$!#503!#4}$!v6JGQ3QQ9^!ubB!#6r&XO2f0!u;MS9aO9Q9a!%6w$!'^A$5=!#yY%cp+02OQ!'Zx+!w]$!#^u$!'YZ'S9bO4i3<4junk!~8$<O2!ss6dp+02PQ9b!#zw$3<!#j++X!#4?%f0!sX0fp+02R!sX$Q!~r%gQ6y!|w%1Q6wp+01J!~M@!#_/%!}X+30!#_R42!#>5BX!#>51X!~D5Z!~D6!xdg!{R%6wO2S9c!#Nt'd!xrB!sV%e!xuO!xm8h!w4&TO1!xr06w!xr5f!xD'!xj8i!sp&UO1Q!sQ,!xo,]p+039!xo4k!s]&W!s]&!&l{$!#[w+=Q48Q1[O!#p8&!#;`%!sF%Y!u~&g!$0,%l!++:%!sd'!sD%hO2Q1Y!s8%1[O2S9ig02?g!s8'!yuA5!yu25!yu57!yuC]!yu2]!yu5_!yu~D!v_%!#3cG1[!#3cPO3O6!#a?%9iQ9h!$2E%DQ9gQ1D!xV,n!#76$1aO2S9j!z&-@!#jo$!'fM+!x8%f1!wz&Y!wz&kf0O6!sv,mQ1XQ9k!sw$!st02!st1!ut$!#Ng&5!{9$22!#A`&O2O2S9lQ!'5_&p+036!#md'Q1pO2S9mO2S9nQ3kQ6\f1O1!s0$]Q6!&{4$3kQ6^Q3!&5n$6_!s0&!s$%!yoA9!yo29!yo5;!yo<g02@PS9op+02a!{N$!yt,aO2Q9e!so'!{q$c!sI$!so3!zZ$b!zZ2b!zZ5d!zZ7!#WC-!#cA'4I!+1B@!+0{$!'I2735O4S9p!&eE-!#b0D!'5uD!#_b,6g!&dFc6jQ7iQ7O!#X&%3f4O2S9qQ!+$#$!'4/6!#Wf=!#?v$d!#W,%9p+03>f8p!$y[$!&cF$7!}?;i3=!#m'%8!s7$=!}P5Q9neO3i3>2HypB013>i3?1!s1%?!}X$l!#yz+!{_&4!u$,3?g02AAS9r!}$%34p+01o!#5i$!}#-p+033O2S9s!s<3!}@13S9tp+02jQ!#V6,35!t$,!}`06!}`+!#~s$36Q3yg02B]S9u!t734!~a+9s!t@/O1O!}B&S9v!#KW$fQ!up$vf2f1Q3p!t?,7f1O2S9w!~X&!tB$7Q3yQ!+Yl3!s%&5@O1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1O1S9~O1S:0O2S:1O2S:2!#^U$!t532@O2S:3!tx$:4g02D4S:5Q9wQ:2!sS41D!#Xc%3Q2@O1S:6O2S:7O2g02D]S:8Q9wO1Q3|!}S'2!sY0!$,G&:8!s}$f0O2O!#uB$?!sI%S:9f1!+=;$!#xh%::Q:1Q:7g02E;S:;!{y0!s%&X!t3/!s1:X!t`'SQ1Dg02Ea!s7%g02FDQ1X!t\&4O2i3@1m!s]$@!}<$~S:<!ut$!vN&S!#Wr%7O2Q:0Q:6g02FhS:=!+D'%!s%%3yQ3y!t[:3s!+C~'f0O1!$-r$33S:>Q9~!'tE%1!&jm%:?O<S:@OBO<O6f0O4Q:4!#8&@;!#8&1;!#8&4=!#>s<!#7}$c!#7}1c!#7}4e!#7}<d!#7}1d!#7}4f!#7}7r!t#,!#x2+6w!#fm$:AO1S:B!#]o+f!#\;%6w!ta&f!ta&!t2+6wO2S:C!#]|3fQ6w!#x?+!sL%DeS:E!#\M-:!#e/$Q:C!s}'!#^>'g!sZ&FeQ:F!u,&h!#_`4i!#_`2i!#_0&!to%!s5%S:G!to4i!#_m-!t]&G!t]&G!#_u3j!sn&HeQ:H!#_u;H!#_u4I!#_u2I!#_u0!'`k%:I!#_u3I!#_u4:I!to&I!#_u3!'{<%:JeQ:J!}r0!#=T'6>!#yY$:K!s:&:K!#yY=7!#=b3!#yj&!&{x-!s2/!#x{/S:!'N4Z!'KaI!'M_':M!+8Kb!#x%-G!,,P$2S:!'s\':O!#x-N!#t<<{O7S:PO8O8S:Q!#@8a1JQ!'M^%Q7!$HI$7iQ6PQ1JQ!#@>%f5!~[3S:R!#@@E3!$-D&Fp+03Lf!#iW$p+03G!#@>&!#<E+KfE!#=^$!+r1&2S:SO2ei3A3H10pB213Ai3B2H9!s2$!uY%!#pCW!#b~:!#AR6i3C3Hy!tM%C!#8J%>!#;K$O8O7!#K,+!#@~%9tO4Q!#A@'5p+02!#@#+!#8r$T!#SF/4jQ5IQ:TO2O1p!#AB2S:Up!#A@36!t$/!#A@%Q:3!#A>-Q:3Q3yQ!#A7/!t9+3!t9'!#Me0!#A9+:V!#;%$fRQ1DQ:Vf3f1Q8]Q3sg02GMS:W!st,!uQ%!&z{$S:XO2O1S:YQ2hO2Q3s!#3v&!sK$9!sK&Zf!t3$[Q22!'+d$:Z!#<J'!z#%012~f0Q:Yg02GmS:\Q:YO!&%}%1kQ:X!#N8,XQ:XQ3y!sH%!#Mc$!$Ea$3y!uj-ZO2S:]O1S:^O1S:_!vW,!tj%:!tj&`!'U|+1XQ:`f0!tb-lf0Q:]g02HQS:aQ:]!#DF%!uA1:_O2S:bO2S:c!#CK$!sF0g02HoS:dQ1vQ:]!t+%O2S:eQ:5Q:[Q:c!sv2!#?|/Q!s_$!#f>$!#?l$fQ!uN%gO1S:hO2S:iO2Q:8Q:[!#Cb?:9f2f2!#CB%2O2Q:bQ:iQ!#C:^:<!uv$Z!#AH%:ZO2Q:_Q:hQ!#BMM:>Q:^Q:gQ:=!sQ$!s]'5D!#Bs/yQ:fg02ILS:jQ:]Q:]!tD']O2O<O<!#Bb-e!#Bb9g02J9S:kQ1v!{50=!&z|%S:l!#Tg$!$X?&Q!s7$!#@x$!x1&lO2S:mQ:lO!+PV+:lQ1v!sO,mQ1!'Im%!s[&!t:/>!t:&O2Q1D!#DC%?!#DC1?!#DC4A!#DCBg!#DC1g!#DC4i!#DC<h!#DC1h!#DC4j!#DC5p-0!$,q5!'eC2wQ2yO!+_rH!s+-4Jf5!#xJ,:nf5!#?/+!s@0o!'x&4!st/!$9[+!s6%8!sd/O4S:p!s71!#yZZP!#>~Z!#y6%!#oJ05HO2S:qO3S:r!sB'O!+^K$:sO3S:!'J9'!$3r97O6S:uO7!tg;!s]:8O6S:v!u,B!#A#&5E!#A#$w!'ul/!'03G!vLV:s!$:'+5FO2S:x!#}<G:xQ3T!vb&:sQ:w!$=R+!#D,m6!#dw+!sz+!#e\D!x5+S:y!$8Xb34i3D4__p!#8{$D!}T9!#55-4j!#eS$!z'%zQ1X!'1`%S:{O2O2!&ip%f6Q3j!#4a$JQ1kQ4m!$J$'Q1XQ4m!#D`$!#Dy$1k!t$,3!t$$Q7NO!#^>O!s+$HpB1134!s+$D!$ab$!#6F-!#T0&|O2S:}!#6~,f5Q:}O3f5f=p+02j!sS$!#Eo%6f:p+02NO:!vr$I!#D@4i3E!#^}%!#EM$Ei3F3z!$MY%Fi3G3H!s3&G!#Dk4!#Dd&!#@H$!#>e1!#>:%!#Uu@!#UR$S:~!#8[+=!#8[4?!#8[5S;!#8^0!#TW$S;1!#7{+e!#8a4g!#8a5S;!$%f&!#U^$S;3!sj,f!#8g4h!#8g5S;4!z0-!$1R<4J!#6nE!#31U!+mF%!'va';5!#P$F!#3%$4X!#780KQ:qO3S;6Q4XO3!#3B6:P!'u2]Q7<!#F]/7<!|K&2!}M%;7!#Nf%!}7'9V!yn$f3!w;0!|W2!#o/&f;p+03Bf8!$Um&p!#LyK!s>$>!s+%!#Lx=20Q:TQ:U!#Lv-6p+021Q5IQ5Kp!#L?37!sI-!u|+5I!#L?/5I!#L?%5KO1O1S;8!uw%S;!$FQ$3fSQ1DQ;9f4!#f-,Q5If1O2S;:!vm+!so%!#f&:!s%~!s%p9~O1!s$~!s$FS;;O1S;<O2S;=O2S;!$v-%!w111ZQ5GO1S;?O2S;!#G{$;AQ:5Q;:Q;>!sT3!#IW+;?O1S;BO2S;C!#L>$;:O!#L>A1f1Q::Q;=Q;C!#L7b5IQ5I!#Jq%5IO2S;DQ;<Q;B!#L:Q;;Q;?!sn&;?O2O<S;E!#Kb,;A!#8O::~Q!#7i';1Q;2Q;3Q;4!#cG%!#IU%!#e8-hQ!#e81h!#e80!s5%S;F!#cG3hQ6wQ!#d~0;F!#aV$;F!#d~3!#JU$S;GeQ;G!t]&j!#d~4!$Nk$!#d~,k!#d~0!s5%S;H!t]4k!#d~4;H!t]&H!#d~3l!sn&IeQ;I!#d~;J!#d~4KQ!#d~1K!#d~0!'U|%;J!#d~3K!#d~4;J!to&J!#d~3!'Uz$S;KeQ;K!zM0!$_o2nQ6=!$_d&;L!sE&;L!#e17:!+3Qw;6!$js0!#;kK;6!#Kn%!{K$!#;Z6!#c-e1kQ;7!#;c/;7!t?%2O2Q!#brH4!#br-N!#br$Xp+03I!#br4MfEO2Q:S!$FF%3!u'$!#bX~!#bX-pB!#bQA!#<?&O4Q1F!wV$2Q5>!#B6$!s-$1!+nl&3f2g02J[S;MQ5>f1f0!$-o$!sF'4f3f2O4!s4'!#Hx$3yQ9uf2O1O1O2f1O4!#?C&S;N!t%0f1!sa+3!#@6$!sa%!#8w$2f0O4O2!t8,Q!tS%2f!+pa$;!'ee%Q;O!s|,5f4f3!s|+5Q1Xf4!s|&!#c/%f2!t_,g02K8S;P!t[%f0O4f!$WQ-12!s-%0i3H3c!%;r$3Hi3I3cs!#zn$Ii3J1A!s1$J!s+$@S;Q!vs:;NpB113!#KT$I!s+$J!s+$@S;R!$'/$!$1'%!$#b1!+sR/S;S!sF36!sF1Tf3!&T8$!x]+!s}&;S!v7'!s;$!#e3'!#AU$;!,40$2Q;T!&Zi'!sR'4p!#cp$!tF18!tF1U!t+/4!#dM'!t+&U!t+'SO4!$<`+ip+03EO3f0!sa,6p+03<!t;3:!t;1V!t;/7!#_d'!#i12!sa$;!#h|4Q!sg$!+:P0!$\Y%!%A1+!%D433>O2S;!%Ls,p+01Wp+01Sp!%Hr$AQ;!%L|,d!&Z=%p+01Gp+01Cf~fzfvfr!%DF&3!%f8LnfjfffbOOf^!%DF028!%F@,2S;X!&X,+!uJ0!'%+0!uY$f1!u[6@O2S;Y!u[1Yp+01Up!%I3$AQ;YQ1PQ1QQ1RQ!s=%Af|fxft!ur,fO2S;Zp+03V!uY$Q;Z!sC%!$<N$;!%G\%Q1X!$<3%fQ!,vj$!sD$!&qw$!u}7pflfhfdOOf`Q!,ta%Q1ef0!%I</1JQ!,$O$!$b%,!y:&@!#?j%]!s6+2@O2O4!sT2!t`&X!s-%9X!sI6Q;\Q1XQ;\!#@v$!$b}$O3O3p+02:f0!tV&!&b'%!s8-9Q1gf0O2S;^!#4g+0Q;]!zw%g02LPS;_Q;ZO1!$>f0!sS+!te$g02M!-$O%!,|/%;`!#5Q'0Q;\g02O9S;aO!&tP'O!#nP&!'^}+;bO!~=$Hp+02lg02POS;c!%5I0!yZ';XQ;b!+7{%1>!|5<?O2S;d!yX1Xp!&5r%1P!yX$d!yA,e!|5%Lp!&PI&Dp+01@f{fwf!'+I'3!%l@LofkfgfcOOf_!|829!y<,!wT$8]!u70!{\E!{8$1Mp+01Ip+01E!{b-!tx+V!txL!{3/!tx1:!tx,Q1>g02QdS;eQ1g!}~MCO2S;f!uH1\!wQ,!uH$f!}~3!wA,!wf,iO2S;gp+03Y!~%&gQ!}v5i!}v/h!}v<s!we%OOfc!}vX!$0t$S;i!s6+!}v<!sI&2i!}v;h!}v$h!}v7=!}v4!s8+!}l2i!#9e%;_Q;g!}g@iQ!}V1hQ!}Q;S;j!}T'kf0O3i3K3ms!#P'$Kg02S3!~U&RA1p,1Dp,1Ep,2E2!s9$2!~n%p,3PCS!%P+$!%MN',1BO2Q22p,1B!$Qp&ZQ5FO1S;lO2S;mO2O2S;n!yr'DQ1|!t7%!,H&$;o!$6e$;p!s~1!-2,$!,Cv$RA1Q;mO2S;qO2S;r!sr42!sr&s!sr&t!so12!so,2!so&uO2S;vO2S;!xl$xO2S;y!#V6%nQ;yQ!|'RDO2S;z!|'1]!~R,!|'$z!|'3!~L,!|',jO2S;{p+03!%pi$Q;{!|'6j!|'/|!|'<t!~p%OOfd!|'X!$ZC%;}Q:|!{y8j!{y&j!{y;|!{y$|!{y7>!{y4>!{y:}!{y-{!{y@j!{y2|Q!#:L@!x86BO2S;~!x81[p!#Bw'!x8$~!wv,hO2S<0p!%Y>%!#Bz4!#7l'!%x{Lr!#Bz$OOfb!#7l1<!x#/f0!zi&1JQ;pQ;x!zrSHO2S<1!u`1a!zw,Q1AQ<1!zr3!#:E/!u},nO2S<!u^$!%p\$Q<2!zu6n!zu-<3!zu<x!zw%OOfh!zu:S<4!zxAH!zx%<5!s6+!#7};n!{&&n!{&:<3Q1XQ<3!{&7B!{&4B!{&9<5!{&,<2!{&@n!{&1<3!{&2S<6!{,FFO2S<7!xK1_!{2,!xK$7!x-,lO2S<8p!#KA'!{26!{0+!+\jKfv!{2%OOff!{02@!{03!{#$1JQ;rQ;w!{0SLO2S<9!uc1e!{5,!uc$9!{03!#BT2!su,!w'$:p+03!'tn$Q<:!{3532!{3/;!{3<|!{5%OOS<<fl!#7,WL!{3&=!s6+!{3;32!sI&2!{3;;!{3$;!{33S<>p+02F!{64F!{6:=!{6-:!{6/S<?!{9332!{92;!#7=TJO2S<@!xQ1c!{;,!xQ$!&p~+30!#Iz$W!{8>!{6+!%{bLz!{8%OOfj!{62D!{63!{,$1JQ;tQ;v!{6SPO2S<A!uc1ip!{;+!uc$A!{63Qp!{;1!su,6O2S<Bp+03!%u7$Q<B!{666!{6/C!{6;p!#Kg+OOfp!{6XP!{6&!s6,!{6<6!sI&6!{6;C!{6$C!{65Ep+02J!{64J!{6:D!{6-B!{61F!{646!{62C!{6UNO2S<G!xQ1gp!{;+!xQ$!&[Q+34O2S<Hp!#?r0p!{>6!{<+!%||L!#\2%OOfn!{<2H!{<3tQ;vg02TPQ1:Q8=Q1Mg02Tl!#Hr%!$+o?T!$>I1T!$+l4V!$>I<47Q48Q;lO2S<IQ!,x;';l!#oS$1vQ;m!#g='<!-C#&<K!,wC%!,wk$;l!,wk+!w_$XS<L!,we/;mO2S<!%:@+!sI$N!,T</43!#K9-<O!uH&!#K-&4A!sq'sO2S<P!$,R/<Q!se'!#Ll%<R!se-1!se0oO2S<S!se1T!$/i$3B!{U$!vj,BO2S<U!$/i1!#I4&<VO!$AO53C!$AO03CO2S<W!$/i13E!$/i5f5Q4GO1S<XQ4?f8!,T?$<JQ1!%/L@!#rzl!$:<%!+`4'<Y!sVBRQ3TQ!,r5$4fQ11Q5F!#BY%!#rz14h!#rzBQ1DQ1JQ74!$+?$;!%r-+!+D=%!,En1!%0S$!xM$fEO!-,S$Ii3L!$72$7!s7$3Li3M!s7&!$TO$M!#qT>3E!sJ%i3N!s[&1!s7$N!sr'O!s=&3!s7$Oi3P!s7&4!s7$!#s'$!#rA/f9!#E_$=Q1:Q1MQ8=!#]d%!s4$1:!#:_RUO2S<Z!#540np+01jp+01fQ1AQ<Z!#:_2Vp+01Rp+01Np!&/o$!su';O2S<[p+03k!#:_%[!#:_5;!#:_-\!#:_>Fp+01Bf}fyOOS<]fu!#:eWU!|n&^!s6+!#:e;;!sI&;!#:e:\Q1XQ<!#fy7O!#:b3O!#:b9^!#:b,[!#K&>3;!#:_1\!#:_TSO2S<_!xQ1lp!&Ps%1d!xQ$_!sU,9O2S<`p!&^D%!#ao-p!&}X&!#f/%!#:_&i!#:_Jp!#bF/OOfsf0!#:d-M!x?/i3Q1bpB013Qg02VE!#^7F+03R!%DV+8!uj1kp!#=P0p!#=:@!uT'h!uT,!uQB!#rC-fcp+02Lp+03OfVfQ!#_z$p+02\p+02X!#<q;7!#`$%!%w=$5rO1S<aO1S<bO1S<cO2S<d!#<E+<c!#<E'!#`b$!sH%e!#<P+f!s/'g!#<P/<c!#<P4h!#<P/!sk,!#<M&i!#:/%W!$,t$<j!#:2+WO2S<k!#>e2Y!$DS6<l!#>h%<IQ<KQ<LQ<NQ<OQ<QQ<RQ!#<$'!#fm%<mQ<W!#;v2E!}4%!s~2n!tm&!+#{$S<o!tm,D!$Da33F!$Da6<pQ<XQ<Jf:!#<#%qQ<f!#;uY!#;-?!$So0!t~%rO3S<s!,9p/S<t!$O0H!s^&!#<#,<b!#G:$!+w8'!#;uE22!$NJ$!t^%v!+i6$<w!s>&!+AC$S<x!y13D!#4Y$Hp!$[:$!s|$I!#:_+!#;jHp!#;_,!s+$Op!#;I9!t]%!~?$!t`&y!t`$ep+03L!#FZ@U!zy&z!y2,U!#F]4W!zv8{!zvHA!zv&|!t0,A!$Lc3!{D&!t03}!tt&B!uN&~Q<U!zv3D!zv7=!${b%!|D'=1!$==-3!$?l$yQ6wQ<V!$9c'!#EL%=2!$9c+S=3!$9f%D!$=6&S=!,,{&1vQ=!#kg$Q=2!u6&S=5!$9l+!}M%S=6eS=7Q=6!tb&!|x%S=8!$=B-3GQ!$=B03G!$=B/!s5&S=9!tl/:!tl&G!$=E&S=;!tl-9!tl&!+<$$O2S=<!tl,!$=]$S==eS=>Q==!-iI$!#IW'=?!%xD,!,N`$O1S=@!u$&!sP%!u%&8Q1z!sb-O2Q;o!tu/A!,^>$!sF%Q5SQ4;eS=BO3S=CQ1JQ<SQ22Q;o!sd&S=D!tu&!t^/EeS=FQ=E!tv'!#L6%=GQ!tc02!tc42!tc+s!tc/H!tc'2Q48Q!t\%I!t\$P!t\$s!t\+J!t\-!tD'KeS=LQ=K!$@|;!%c#$S=M!$A#/mQ!$A#1m!$A#0!s5%S=N!tx/O!xT&m!$A&&S=P!xT-N!xT&!+o;$O2S=Q!xT,!&,v%=ReS=SQ=R!,zL'H!,HO$pB012_S=TQ4AQ<MpB1!s5$UfI!#8@$=VQ<J!$]L8!s%%!,ah76:!,wG$=W!+}V&!,aJ'eQ6=O!+}K+S=X!si&=XQ!%{%C!$gd/7!s6&9!$gd1!%{M15pf7!$hX,7!sQ0!t-+5!%z|Q!#Oc[!$dO'S=Y!$fo:9O6S=Z!$f0x!tT%9;!tT+[Q9B!$eKg6A!sz+\!%&BN!sH:!,4~C!,w%D!,t[,<Y!%x'lpB013!%ws$!%RX$D!|/?!+@z'6O2S=]!,2`$JQ=]f9O2Q=]Q!%w-'!,2z%4jf8Q4TO2f6O2Q66!se&!,3/L!#?n'!$HO4!s+$!%vE4!$fQ+;qQ;u!#Jb'RA1p!#F6$!-<[-p+043fRfWp+03=p+03np+04!-<q0@p!#A,+M!#@g+2c!$$m%+03oO2ei3R3H1!#A<$Ri3S3H1!#AO$Si3T3H1!#UO$Ti3U3H1!#Um$Ui3V3H1!#W#$Vi3W3H1!#VF$!$IQ$!$JA~B!#C#<!#Bs5!u\$RO2!${C:Q<zQ!#A}C<|Q<}Q<~Q=0Q=1Q=3Q=4Q=5Q!#?9$=8Q=:Q=;Q=<Q!#=]$=?Q=AQ=CQ=DQ!#;w$=GQ=HQ=IQ=JQ!#:S:=MQ=OQ=PQ=QQ!#8w,=TQ=UQ=V!#^d%!#Ip5!%qwD!%p@,;5!%p@O9UQ1kQ:{f!$e+7!%oi,!#DU$n!%oi&!wg-!z3'1!%,=&o!$nc$=^!%p-/3R!s+$S!s+$!y,$3!y,$3!y,$!yo~!yoU!u@+R!u@&_!u@+!y}<dQ<gQ<hQ<iQ<jQ!#Q$C<mQ<nQ<oQ!#Of&Q!#O_]!-YC-!#crD!#N^O1kQ7<!#NT$=`!#cK$!#NI5!#4g%!%Sk$2S=!,7E$!#NO~!-TZ'<e!~[~!~[~!~[4!#;#?!s%-!,4y:!-=#$9{O2S=bO!->i'!s<%zO2S=c!s:'!/',&7TQ2tO3S=dO3S=e!#D`$!,C_3!->119|O2S=f!t0,!#Ee&!tD-!sY3xO2S=gO3S=h!s\3!-?K-n!#FI+!,De$S=i!s,%jO!,Ds/=k!#FP&k!#FPJ!#FV/;!&Aq%:O2S=l!%G}$!sG%!s=$9O2S=mf;!#Fq=97!sE/!&C69!&Bo$!tN>;O2S=nO4!t91O!&C@~!tU$!-&=<1G!-M8$2O3S=o!-&?Q!s=:!/%[U<r!%0&06S=p!#5:L!uR1<r!-+i&!{l$qO3S=rQ9<!uPO!#I|8!#J}<=O6!#Jz[=[!s|;>O6S=s!#Jha<sQ3QQ9@!$is&!sr_9<!wm0!srC<Y!sHC!-/;D!&Gga!&GY%K!u$J!&GYD!-,:J!w=%!,Y@7!#MKu9i3X4__x!$~u$Xi3Y5__x1!$NT$Yi3Z!s5$!$g>$Z!#M}K!s%-!--50!&F~$;!%5Q$!$sM'8~!/,7+=t!sV&!#\''9!sV$!-;j,!#O,+:O2S=u!+p_&=uf?!$#s%X!+{o&4jf9!&G+$=!%4q+;!+gG$=]!&7n+8!&GV%!&7n-!s:'!&7n%!#P$%=!#P$'>!#P$$;!s~+>!s~%1!&H#&=!&H#,>!th+!+t1$f=!#PRQ!#Ppl!&H7$X!s+$Y!s+$Z!#Q06Q2!%}g%3!&ZJ$!#Q@-!#pS'!#c>$w!-F,3!#J#'Yf9fB!#QW%1Ap!&;%&!#Qa5!&H}/!,E%$!#J\?!&7e$S=x!#Qv&!sM$!#J[~!#J[s<y!#QL~!#QL~!#QL6!~qE!#Ei:=gO3Q=d!#E+GyO2S=y!#D:+mQ!#D&$!#C{,z!#C{&z!#cMQ4!#C;+6!#CZ>8f9!#CZ,9!#cM88!#CZ99Q=m!s\3O!&_j~!&_j2=o!-\TQ!#@cR;!#@cw<!s|G!#cu~!#cuO!,f{D!-Yt,v!#=v|!#=n$!#=PP!&]J69O2!-ZB-Q1JQ7jf:!#<h$7j!,4X$!&]R,4!-D+%!#<?-!s:'!#<?&!&]?$9Hf7O2Q!&]$-9!#<#,:!#<^%uf9!#;x]!#;fZ!#;Z4!#eg6!#;B5f9!#el=!#;1/D!xG$!#;194u!#:|~!#:|~!u2'RO2ef^fDfUfNp+02=OhQ8=f0!-~W%Wi3[3PF!%,]$[i3\4PF!&]b%\!&#~$!%-:'1012!s/$0!$25$Wi3]3PF!#Es$]!sSE^4PF!'%v%^!sT+1!sT;_3PFB!sS$_!sS?212W!sF$!+TH$!'&\$KO8f\!-zb-+02i!%$ARAO2S={!$860Zp!$@1'Q1AQ={!$@M2Bf}fyfu!sl+2gO2S=!$+h$!$@D$=|!$dB5g!$@D,=}!$\5;qfmfifeOOfa!$@;W!$,W%=~!s6+!$d?;g!$d?%g!$@;9=}Q1XQ=}!$@;6;!$@;3;!$@;8=~!$@;+=|O!$d?>g!$@;0=}!$@;Af0O5S>0Q!,30%p+02j!xpJ!$lgE!xc1!$=3%Q<0p!$lR'Q<0!xV6h!xV->1!xV<!$lk-!xVW!$P%$S>!$4{&B!xV=h!xV&h!xV:>1Q1XQ>1!xV7<!xV4<!xV9>2!$Ek,0!xV@h!xV1>1!xVC!~Z$!x?$!,2;&;k!,2y-p+02k!'Q>'f2!,2r;;j!sY/l!sY,3!,2u33p+03!'dy%!,2x3!#3X<EO2S>3!ys1^!#3]+Q1AQ>3!ys3!$Km+!#3[+kO2S>4p+03!'gq$Q>4!z'6k!z'/5!z'<u!#3]$OOfe!z'X!$7A%>!$`4&E!z'=!'?p&k!z';5!z'$5!z'7?!z'4?!z':6!z',>4!z'@k!z'25!z'<!y1/n!y1,5!,5n6!xo%2!xo,!$q9E!xb1!$p~+Q<8p!$p|'Q<8!xU6l!xU/7!xU<!$q=-!xUW!%S@$S>8!s6+!xU<l!xU&l!xU;7!xU$7!xU7@!xU4@!xU:8!#3Z,8!xU@l!xU27!xUHo!xU'w!,k>$!~X$7p+03!'k<%!xa44Q<4O3Q!$wA-!sL65!~x6IO2S>!$tj1b!~},!~x$!$tj3J!~}/!~{,oO2S>:p+03!,q]$Q>!$tg52o!yL/!$tg<y!~}%OOfi!yLXI!yL&<!s6+!yL<o!yL&o!yL;;!yL$;!yL7C!yL4C!yL:<!~{-:!yL@o!yL2!$t^:!yJ-33!yJ'|f:!yJ+;p+03!+}h'f0!x|07!x|6KO2S>=!x|1dp!$Y+'!x|$=!x|3!%@82!su,1O2S>>p+03!'oV$Q>>!$^w51!y#/?!y#<{fwfsfoOOfk!y#XK!y#&@!s6+!$^n;!&Ny&1!y#;?!y#$?!y#7E!y#4E!y#:@!y#->!y#?31!y#2?!y#4!xE,8Q1KQ!$~&21!vC6!$|a&1!t}2!s8,9Q1gf!x2$A!t_,1Q<=Q!$|S0!&;v$!tr/1!$|S4!zk/!,mQ&82f>!zk+?p+03!,&C-!uF%:!#:l,!$t_D!zX1!$tL2Q<Hp!$tJ'Q<H!zK64!zK,!zH<!$t`-!w'-3!w'0!'pI93OO2S>B!u?1h!|v,!|q$B!u?3P!|v2!su,5O2S>Cp+03!,p_$Q>C!uL65!|q/D!$hj>!%K-%OOfo!uR/4!uR,!#EO%52Q!${'&5O3S>E!y[0!s;$!y[,!tt$F!yH,5Q<DQ!$zx05p!$zx25!$zx2S>G!y^1;!#;o+B!y^+!v'$\O3S>H!#[Q-i3`3ms3pB013`!#3->O!#3-%!&%G&O!#3-<!%7E&5!#3-:DQ1XQ>D!#3-6If4!}/2!s8,!vR$4O2S>J!v?,4Q>I!#38,C!#38:4!t`%!vg-4Q>D!}D4JQ>EQ>G!vm71!%R#9QO2S>K!zy1!$p`$p+01b!zy$K!zy3!$p`,p!+4D$!su'7O2S>Lp+03!'x]$Q>L!zy67!}GEp!#XM+OOfq!zv/6!}J-2!y;$!y+'f0!xp<R!wv$Q=_!xc8!#E]&8!xc:!u0+8!}'/M!xx$M!xx7Lf7!xx2M!,Dm&!,Dc%!x4$!tF'S!tl%!#EY+`!xx;8p!%co$!xx,8!tl,9!tl,!y20!tW0Nf9!zQ/9O2S>!%i',9!ta&T!ta2!xQ+:O!%>k;!sF%!tk/!xc-:!tk8!zj/?!zj3!$vF2:!xh0F!~}+Gp+03`!#9],!uc+Pf;!w<&9!tu,!#Dm&W!uY;=!uY=<!sF$!uY/<!uY,=!uY:!w2'=O2S>!%l9,!%<+&X!tW2;W!tM;=p+03>!tM/=!tM,>!tM6!v~/C!~jBYO2S>P!~j022p!$|V'!~j$P!~j3!#cK,!~t$Q;dp+03o!~]%;d!~]6?!~]I!#KX/OOfy!xy/>!xy0J!xy+Kp+03d!xy/!w@$?O!%l]+f!#D\&[!w=2=!%O0;@p+03A!w=/@!uE,A!w=8!sa'A!t;&\!xR3~!t;;Ap+03B!t;/A!t;,B!t;4!xP/G!xPB]O2S>Q!xP16!xU,!xP$Q!xP3^!xU2Q;f!$+?$!xP%f!xP6C!xPIN!xU2OOf}!xS/!+?i-2fN!xS+Op+03h!xS/!vE$C!w1&^!w13z!w1;Dp+03E!w1/!#8:,E!w16!s_'Ep+03F!s_/E!s_,F!s_2!wh/K!whBaO2S>R!wh1:!wm,!wh$R!wh3b!wm2!su,GO2S>Sp+047!#<~%S!wu6G!wuI!#>52OO!w|$!wx/F!wx0R!wx+Sp+03l!wx4Gp+03H!ve/H!td,I!ve>N!veBdO2S>T!ve1=p+029p+025!ve$T!ve3!%N^,p+01YQ<@p+04!,J/$Q<@!vX6J!vXI!%G42!vX%E!vX/I!vX0U!+7,$1!$6s&!#RG&U!s9$!-]j+!%cf'!'{S$5rO1O1S>VO1S>WO2S>XO!#VY&lQ6UQ!$nX$>U!$nX$>UQ>XO2g02W_!t4'!$z5@h!$nt$>YQ!$y''h!$z54j!$z56>Z!&GZ-!%H@&>[!sp,P!$yu4!#C=$!sp3\!t\&Q!$8C$>]!sj,Q!%%w4S!$z#6>^Q1!$Y'V!$Ec-S!$XYF74Q3f!$$H-!#UU$!{w$7O!%#j-!&-xG!we;>YQ!w#+>[Q>\Q>]Q>^Q!'9scTQ!'@_'!'9k;:Df0!u?SS>_O4g02X@!z8+>XQ>_Q:De!%3:@!{?%`!%2z+>W!%2z'>X!xV'S>a!s/'b!%2o/>W!%2o3>c!%2o/>XO2S>!'cn+!sI$e!z2&j!%JS1j!{e5l!%JS<!{b%!#KS%!sj+R!{_5T!{_6!tP&!{6%!sd,!'R'4!$AD&>fO2S>g!sj0<XQ>a!{bZ!%1ZI!-fD%MQ1DQ9c!%1c/>V!$<m$!$b&M<!'0H&y!y:%O2S>hO!%1M5Vp!#Y2$!zH-!$avK!$a^4!zS$>hO2eO5O4!#8=%KQ1[O2S>ifb!&p@'1vQ>i!#6N%i!tn$O2!#7b/!%^j$!#7_%1k!u?%f0O2S>jp+03M!%rj$+03!#P_$j!xi&!#7^'!%$F$!sm&!%/U-!sV$!&El,3!#QB%!%$C&!s5'O!&BA0!s=%Q:!t_+!yM'N!#7:%k!uE&k!zC0Q!&3~$!sK%Q22!',f%2Q!$N@$6w!sl&!#Yc&l!zc%>!&kw$!sl,:!sK,Q:A!uD%!u6&!#8c$Q1!-rf-!s>-!sT,!t7$Q!s<$!s0$!$:$+z!s@,!sP,R!s6,!vj$!|Q&!%1]-T!vj&!%1]'T!%1]0!s5%S>m!vm4!'h<%91Q1JQ>g!vX$!'1L0!vX&!'gy%22!+&L%!vX'49!t2&!'hc%>n!vX&n!vX7!sK%Q8~!vX0!+'V&!vX3W!sT3!t7$!'S0$p!#es-!sn&!'SJ&DQ=w!vN+4!+%G$!%/W-4!0ZQ+!s`%45!%/W/!s5&S>o!vN3!s@&Q!0y@/!sY$!'i&%>pO2S>q!vf$p!#6I/!vf%!sN&!-yo1p+04!'h{%>r!v^&r!v^6!sK&!-yu-p+04!++W$!v^4!s>+w!v^/4!'Il$!s0$!v^1!s@&!sP,:!s6+!/mF%GQ2KQ2LQ2NQ2OQ2PQ2QQ!0up0Q2WQ2YQ2\Q2^fE!0Sm0!zP%91e!&EY$!v\$f@!yk$!-H'%O2fM!sZ0!~p&:D!sZ0!&OZ$fH!sE'!#?=:`Q>bQ>cQ>eQ4H!#90%!s%2!$O-2!0ql7!$OI-!/n4'5O1O2!0-^$>sQ!-{t&O!0,[9!#3\$t!0,Y$>u!sz'v!sQ0>t!/nj$>vQ!-|@$!$Op'!tv<>s!s/&7U!t&&w!tS1!t:5!-}]'!0sy'>v!u>$!u8,!tB%!$Q$P6!$P<+!$Q$>4J!sE/!+1lG6Q5q!sQ%!sC/5!sn=!$Q:[!$k8KO!$k85:wO3Q9;!$QEd!#FUCQQ!&u#O!#G&'!$R%E!s=:!$o6U9c!$o62>x!v|[9c!0q[$>yQ:x!w#O!t5@!$r\&!+6n%>z!tE$!0Nkg9;!us0S>!0-n,!xcV>y!&YtY>yQ9c!vO,7!$TDhQ!#6F4!$ic66!/<]1!#7f'5O2S>|Q22f5!#80'A!$jW+>}!sr&!$k/&6wf3O2S>~f7!su/!sJ$6f3O!$TD&6!&9f$?0!#F'/5O2S?1f6!#9'$6Q1XQ?!$Bc%!#Kj1!s+8!$SvCf0fJfP!#H3$43Q1[O2fI!s2$fQfOf7fVp!#~4%3SO;!#IW,6!#IW2!&[-4!/,a-!$Rm%Si3a2r!%9^$ai3b2q!s2%bi3c3H!0[;$3ci3d3H!0[7$3d!s+$!$Sw/i3e2r!%:=$ei3f2q!s2%f!s+$!$T7@!//7q!#Kc%L!#Kc$?2fc!#Kc+yQ6wQ?2O2S?!$DV%!#K3&L!x4$3!x4+g02X!+jk03Qp+02afL!#vQ8!'Nz%?!&Wo&g!%4e$?5!#va7M!sL&MQ9XO2S?6!#vd=M!#_<+S?7!tv$!$=5$S?8!#vg%S?9O3S?:O3!+p+'V!#N4&!'\s$kQ8j!+LK%!#M^$!+X`%!+^E+3Q!#G&$=O6fDf@g02ZDS?;Q?4Q?5Q?:!+_l,3QO2S?<!+nV,!s8%=!-4b$1!'@@0!&l|%?>!'^>2h!vA&!+hN$!'i#'!+ZV$O2Q9mO2S?@!'hu4!tW,SO!+m+$?A!'i+&u!sB/S?B!sE%CQ6_Q!s3'DO2S?EO2S?FO2S?G!#CuG!%<i$!#Gy$?H!#Vn+!+Wm44!+Wm7?I!#XC/V!v3&J!sp,VO2S?K!#XI2!#ud$!ss3L!%ej'49O2S?MQ<k!#XE+=w!sV3N!#OQ%!#vZ%!#S=-Y!#S=2!'t0%?O!#OT'!s8'P!#OT3Y!&r-4?!/Ho%?P!#71&!%TT'Z!sn&QeQ?Q!t`&[!#Q34\!#Q32\!#Q30!s5%S?R!t]4\!&r-4?RO2S?S!t`$R!sn'!t`+!'tt$S?TeQ?T!%X3:4;!#OW4<!#OW2<!#OW0!s5%S?U!#OW3<!&r14?!#hP%?U!sk'!to'4!'0e%?VeQ?V!%W|'B!%W|/?WQ4AQ>dpB1!s5$XfC!%W|$?Y!#Kj81!#Kp6=y!#JY&k!#IN3p!0iq&?ZO!%:?8!%9x+c!$t-'=WQ6<!#Ix/S?[Q!%Y@1!%:+42nO3!%Y4%!%Y2$?\!s[&!s/,[!#Jj-!#JnA5!'q7/!'BNM97!%Y=1!+U0~!+U0G:wO3!$tOg!tIA!tC%!#FL$5O2S?]Q9cO3!#DaY?]Q3E!#Da,!u%C!+UqD!+@zV?]Q!/heL!sS&!/hen!/h8f!0Q[D!/h,,6f!$v8|Q!#3Z:!$uu09C!$un21kQ1Xf6Q6w!+wT%!'?N%f!'\a$O2!$v%18Q!+TK,8Q!+TA$!sl$qf8O2S?^Q1kQ=!/-g%!sL$9!%30,f!'Zh$!0Q518!$vA2JQ1kf9!s2$22f:!'{<>!s+G!$vOOf0!+T5$3hp+04B!/iN/J!#AB$9fIp+03Lp+04=p+04G!$v'2!0Q`-!xG%!$v27!#B=+!'0B$fF!ua&!'#[~!'#['!#mx=?@eO!$EO$!$uC$3Q?;p+03MQ?6Q?9Q?<Q!#E32p+03N!#E$2N!#Gu%_!#I9%[\S?`Q?@Q?GQ?`!#Dt&?FQ?`Q?AQ?EQ6YQ?CQ?Dg02\6S?!#;t'BQ3s!'aM%!,780!&~5$!#E>-UO2O3S?b!y^&1!06},j!%|/$6v!'aj$S?!+-3&O2O2i3g1!+>x$!$jP&=p+03OQ?a!tK;p+03P!tN3T!tN%d!v6,P!|i,!0s^$!#mK$!tT+e!tT-!tO%Q2hQ6U!t<6OQ2hO4Q?BO3S?f!t1,O!'/C+!t1+O!,-#,?g!#Ro++01E!#H2F?HQ!#GL'?JQ?LQ?MQ?N!#wK+1!%_~V!'n[<!#:`E9_!#8Q'S?h!#YiB!'q|IOQ!%Eb$!#Y?1!%ahM!'op,9`!#EL$!'H+'Q4jQ<x!#W54!%b/,!$BV$Zf;O!%b$4!}sT!#dN$!#Bf&!}{2Q?7Q?8Q55!}y7!#RA+N!#RA-i!'Gu/?!'=[%?!'Tu$!~,B?`!~,%Q!~$8!}Z'Q6yf1O!}_-6yQ?c!'lD-!}I?!|x'!+C+$3PO!+V}$?k!wE%6yQ?e!sr1!|l&!|N'!s_&OO1!#QF$l!x8%6yQ?g!s_%!|A%!#To%X!sV,Q1zQ49!v/&m!#ph%JQ!tI&!'lq$!u,$l!,4T&!v}$O!v}&!w>'9j!#<j-Q9!#|R$S?n!sf-!}f~!}fX!#F0F!&5o&!y^%oO3S?p!#F3Zp!}U1S?q!~\+?q!}cS!w:%!#60'!w/%S?r!{n+f1!u'&s!w`0?s!}~+S?t!~%9!xR&Z!#^-%u!~4i!#T$%!$$#$ff!#_%$!zh'!zQ0!to'eQ6y!#8W'49O2O1g02\PS?v!s:'!ykS!#X2$!#Xy$Q!#Xi/!#}N%6!#Xi3!#YU%!$QC$S?wQ<k!s],?O!#Xf2x!t2&!,2N%?yQ!#Z,'XO2S?z!$2j2!+RQ6S?{!#Ws%!#Xw&|!#YX/Z!#YX2!#XV&}!#Wy'!s8'~!#GU+S@!#W|&Z!&6S'@!#zR+Q?~!#V3%~!u}&S@!#X#,!$NL$S@3eS@4Q@3!to&!#Y1%@5!#Yg/]!#Yg2]!#Yg0!#Xt%@6!tl/7!tl&]!&6S'@8!tl,@6O2S@9Q22Q@6!st&S@:!to,^!sz&;eS@<Q@;!#Ys;!#Y@%@=!#Yv/=!#Yv2=!#Yv0!#Y-%@>!u%/?!#Yy%=!&3$'@@!u%->!vo%@>!sq&S@A!#Z#+!s;%S@BeS@CQ@B!#Z&'C!#Z&/@DQ?XfD!#Yv$@EQ>a!'sm<!#|j35l!s8'w!1qP>7TQ!1qB/!#XZ+S@F!%kFK5Q38O4f5Q:o!s,$!sD%!'t[$!#X4&S@G!#Xt4!s+$7K!sN/!sZ1H!'tDQ!s=9!#|%J:N!%N=,r!#{vg:u!#8wAR!#{L/S@I!#{O[!#zaJ!u\/!#za':xO!/|JR<!#<KU!#~_$!+8%&!#Z]C!,2R,SO8S@J!teE>!#X#C!+9F-\O8S@K!#Wz&S@L!'t%`!}W6!#ys65!#ys3f6!#C?%!#i]$!#y\6!#zP24oQ9eQ>|!#:Q/?0Q=]Q?!#V]i34S@Mf0!#:T/!#Gj%@NO2!#80%!+Cj%@O!s6+!sH%P!sX+!sF%Q!s3%@Nf<f>f?fBp+03Ip+03M!0lg-!%Kt%!#?/$!$VG$!$;d&!+G^&vO3!#Ve~!#Ve7!te%!$OZI!#FX?43!#HG'@RQ4<!#?r-!s@,SO2S@T!#>Z/@UQ?yQ?{Q1r!sN,V!#>^'Q49!#>\+?mO2Q@S!#:Q-WQ20!s^%!#>@%XQ1JQ@TQ22Q@S!#>8'Y!#:G$!t0,ZeS@[Q@Z!#>6'6!#rV2]!#?|2]!sa&\!#>6,!s8%]!#pw3]!#rV4@]!#<,%]!{w'!#>&,!sn%^eQ@^!t`&_!#rV4`!#?m2`!#?m0!s5%S@_!t]4`!#rV4@_O2S@`!t`$_!#rV3a!sq&aeQ@a!#?a;?!#rV4@!#?^2@!#?^0!s5%S@b!#rV3@!#rV4@b!vQ&b!#rV3!+5L$S@ceQ@c!#?R'F!#?R0dQ?XfG!#?R%e!#?R2!#?L'5i!#?'+5lQ2w!#>x7f!#>xK3Q4J!#ot0!s20!#>m9!sU:S@g!&Jrg!%c`95O6S@hQ@IO7S@i!#=;~!&%h+!#=;0=q!#=;~!#=;0<r!#=;2!#<l/@KO8S@j!#lxT!#;k2Jf3!#Z?$!#;A1!#4|-f4!2$Y1!#63$4o!#;B/7i!0;?'!#;3J34S@kf0Q@TQ?mp+03lQ@SfAfB!$n?$P!0Kh&p!#:6:@S!$7=$@l!#:/$!%`v~!%`vI!#_936!#_=<g02]d!#_6,O3!#AA%<!/Dk&p+03QfLO3Q!,aJ3Q?>Q??!$3Z7NQ?!%'V4Q?iQ?j!%&n1bfMfsfEQ1Dft!,?x%_;!$5C,,2Σp+03Tp+02d!w[$Q!,AM&!,bX$Yp!&fx%3!tI$@!$0QLo!#5o%m!#TX+o!$0Q4!2/J&!#<y0n!#=i&wQ?x!#=,%!#]C-!s%%!1%<,!#4q-9p!#~y1!+1xF!%pBD!17ZD!16wa!15g%!,at3!157+!#GcR!vL0!&+\$!#w<+1O!&'J&2!&+K$@o!05%$kQ7I!s0'!14`$T!&-&$!~\Q!'ut&[!,K6,!,pb$3?p!$sf$!&Se,!~i/!#^H[kQ79!&J['f0O?Q1J!,Ks/P!'x8-!{U%!#op+@!,j[&!sX'!#g^,!s]+6yQ@p!#g[%!v`$!t/1Q!#aL-!s7$!t//q!t/9Q!#hg$!#hd'@q!t/'!t,/!sw&l!#C%%r!+Um-!s?%2@O2S@s!sa5p+03R!sV3R!#w%$@t!t98!#c3%R!#l^,@u!+W0/@u!tX&v!sg&4!/R#$2f0!tG0S!+Bg-!s7$!v1,!v-9TO1f5!sZ%5!#c2+T!s]-!v='!#jZ$6yQ=xO!+7O$!sp1V!1jO%22f7!+Y-%!/By$l!#nr$!sL%UO1Q?mO2S@wQ!#d2$U!#d2I43p!$a]'S@x!#5@'44!#5@$>q!#5-0y!#d^/!#Ib%!#5u'\O2S@z!#dk2!#Hb$!#dk7]!sg2]!$p_4_!sd7!tM%!#`g&{!sg,^!$pb$@`!u,1|!#J%'!#Kc3`!#Kc2`!#?Q&!#J%&!y;%}!#J%5!#K`4}!#H5%}!#K`3!,+V$S@~eQ@~!t]&b!#K`4c!#K`2c!#K`0!s5%SA0!t]4c!#K`4A!#u5$QA0!#K]3!+tP$SA1eQA1!#K];B!#K]4C!#K]2C!#K]0!s5%SA2!#K]3C!#K]4!'d>%QA2!#K]3!0{j%A3eQA3!#K]$@DQ?XQ!#cq:!#bo@!#bi'!#bb%!#bM/@Hf5Q:p!#ay~!#ay5!&K61<aO2SA4!$_/;!#\kbQ!#ZJ3o!zQ%A5O!#ZJ&o!zO%!s3'!}S%|!s@,!s0%A5!#ZA-Op+03S!#ZAI!$tH$SA6!#ZD~!#ZDt@xQ!#5Q'!#4h$!#5Q%!#5D/!vT$!#5D7@RQ@UQ@{Q@|Q@VQ@WQ@XQ@YQ!#Y/-b!#4J4c!#4J2c!#4J0!s5%SA7!~k6!#4J3A!#9>$QA7!#4J3d!sn&8eQA8!t]&e!#4J4f!#4J2f!#4J0!+R%%A9!t]4f!#4J5!$vQ%A9!#4J3g!sn&:eQA:!#4J;E!#4J4F!#4J2F!#4J0!s5%SA;!#4J3F!#4J5;!to&;!#4J3G!sn&<eQA<!#4J%dQ?XQ!#Xi4!#X;4!#48%!#4&'g!&>`+!#XD'!s6%4J!#WV0!#4NF!#Vx~!#Vx<A4!#Vx;!#U[XQ!#S~/42!#S~/V!#S~=!#Sp~!#Spc!#Cd2UO!$er,@!$$l$1!%,Z/!$#x%!#DG-9j!0Ps$2f8!$'e%!#DA-Y!s\%1[O2SA=fm!tC/1XQA=!#G1$A>!1n}+1XQA>!~r&O2O1f{f8!20t$!-64,!tA'!$`$%!sD2!~&%f!1=0&!#HY1p+04!$c6$!$F7+!s<'!$Gr&!#If4Y!sS23Y!%ZC$!#Ic=Y!#Ic,A?!sf/QA?!uX-!#I`/!u:':O2!-9R-!tp&4!u-%!~j%f;!s<+!u-,SA@!u13Z!sV23Z!u1-SAA!u43?u!u&&B!s_/QAB!u&-SAC!u,$SADO2SAE!#eW56aQ6bO!2C&N!#`w@X!#T}8!sr;!,lE[!1iYJ!sS%!1iK,A!#Wx,!,~|O@hQ:M!,~a&!#c#`k!-T\$Q62Q1Jf5!#Pl$4!'Z&$!,{z9!#bH7!#Bz%!yu$!$ry$f<O!,1c&<!s<$f1p+04!&Aj&IQA@eQ6UQAAQA!t]'!$:cU!-&UR!$:7E<s!wj+O6!wiC?h!-=2J!w9'!$E%+<v!w-0Q!$E2,1Xf1!}++!-=?=!$E:&[f7O!,q#&AA!vw%CQ4B!vws?qO6SA!$YY+AG!usP?r!ud,?t!uNB!#5m%[!#8]%Hf!,sZ+AC!1^3$O4SAIO4i3h1K!{E$h!->`&:!#7s&6UQA@Q!#3x11!'>g4!%2L'rQ2|!$dB+A!1<q&A!1<q?7!#cnI8!$'GCA!#cnDK!#3>Y!$CaH9cO3SA!-G11!#s<96O6!-3q+!#OEV!$,+46i!$]++1Q!1qv,1Q!1ql$Q1kQ4n!0d`'k!+WB$6w!&U3$!#>9$!-1d>!$+E;!-1-&<!#4v'!#;m$!&Ru,!#4y0!#dj0QA@eQAI!,hL%h!-/D/1!-/D-pB213:i3i2N!$~?$i!s+'013ii3j2N!&Ov$j!&Ov>212_!-/~4!#=H%!$K/%AL!s6+2@O2SAM!#o77P!sL&P!#bq$AN!${k=P!#@3-OQ1XQA!%G`%AP!#od,SAQf!-1G4Q9Jfs!#p#%O3g02`USARft!-1U&cfNQ!s6-3h!s;%rfqO6f0!sf%!sC$fN!se$akSASQ1gQAQp+02d!%e9$!,f`/p!%[2%!'y}+ATf]fGfCg02cJSAUQ!-_h03jQ3y!,YX$AVO2SAWQALO2SAXQ1kQAM!sI$O2SAYO2SAZ!sd,AW!v>$O2SA[!s6$N!sQ+\O2SA]!sQ/QAOO2SA^!s4$P!sO+_O2SA`!#A`%!w%$bO2SAc!sa-L!t]&dQ!tP%e!sB/!tP+fQ!tC%g!s`1!tC$hQ!t6%i!t6&!tH$kO2Q:5QAZQAbQAeQAkg02d5SAlQAXQAYQ!t?$!+p|+1kQ!+oH-k!s=&:8Q8|!,Zr1Am!ug$L!+q7a!vC$!xN&!,Yz&jO2QAVQ6w!+q:Q5@Q6w!+q:%6wO2O<OBSAn!v|%!s>&ALO2O<Q:8QA!,DY$:5QA]QAaQAgQAjQAlQA[QA\Q!w3$!v8>!uv+An!wf$!|U%!u:+P!t5+\!t5+`Q4BQ!wg$!t5$^QA_Q!w~$!t5IQAOQAO!u>'O!t/+_!t/%8Q4BO1O6O6O6!#\-GmQ!#xa7?|Q@0Q@1Q@2Q!$Lk$@5Q@7Q@8Q@:Q!$K4:@=Q@?Q@@Q@AQ!$IX,?WQ?XQ?Y!#W%$!&}1J1!&qG=fO3SA!$Ii&=bQ!'7[K}O2O!'7X4fO3Q!'6Z/SApO2SAq!#?12!%It-48O2SArQ=cO3SAs!tr1!%Jp'!2|I&O2Q=yO3SAt!u+'h!sz0ArQ5kO3SA!%IQ&!2:Q2!s2$1ZQ4\!ss$2wO3Q6>O3SAvO!%I\0SAw!#@g&!s/+q!$~'2SAx!#hdE!'8^0<O2f<!#[>-!%I}1=l!sE/f6Q97O!&sz?=n!sW07Q=m!#\;$SAy!$~Z~1!26J'!$~Z1xO3Q9!vs$z!$3qb!%K=_>zO!3>e&4\O2SA{O3SA|O!$NSa!$5UE!'ZM'Q=sO7SA}!#`D~1!%J6:!%%n$]O2SA~!#n6%SB0!uuM!t@@KQ3FQA~!#V<J!#H$EOQ<r!%'b$!,8J%!u6%\O2SB1!-WJ$B2!t>gA{!%KI0B3!u5a!+2C$!#Y?~!#Y?$!2WH'5s!#ea'!s^P4`!%-|M!t#@!-]'$B1!va+4!su`B!2tl$X!xLg9>!xL25!sua!-\~$!$Vs4P!xLl!#PZ$AK!xAH!,B5%R!x6,!tXQ!#Q_9?O6SB6!}^J9^!%6B%!tTs@O6SB7!tTH!s+%KQ?oO3!%7{+!t_,g02d]!sm7O5SB8O7!%UJ0!s$3!%3fj!s+$!'&x$Y!s+$Zi3k5__x1!#OZ$!%&U$!'';%i3l4__p!$BB$l!#CkP!1Zs0!''U$<!'ha$SB!%iD+!$\>'!''|&49!sM$9O2SB:!sM+!#u|&f;!'?|$SB;!$\D+!t0'6w!sa$=O2SB<!sa,!sJ$6f<!%4i'!$k<$Q4jf;!$<w$B=O!%5:&=!$G#$B>!%6'14jf<!'BG5<!'BG2?O2SB?Q!$=`$@!t,&@f!t/,!3ek%B!+F+$XQ1Xf?!%64,!148%!#R=&f=!#TY$BBQB!2ue&Xf!,bz$SBCf=O2!sW'f!#YQ&>Q9X!u}%!sA+K!t;/1aO!+#T$!sI&!#n[&!#Yx=!s+Y!$_uA!'CeGkp!'/7,!s+$l!#i0-!+&}%B!#X>,!+uT$SBE!&5D%Q1kQBD!s@$!#|O$@!%yP&DQ@OQ@NQ@PQ@Q!'/w3QBE!s[$!t5$f9!$,Y$p!'D>%1Qp!$`|'p+04>p+04H!'087!%Y{$!%9+9!#Wm,4!#s8$SBFQBF!xY'!s>%2@!%rc$?!xA,!uL$Fp+03e!sR-3e!xj$!sR8!v@,e!#[X,BG!se'QBG!tO$!sc,!y/'!%:b~!%:bEO4QAceg02eASBH!#\$$!#[:$9uQA!3%#$3eO:!&=0%!#\@%ATO4Q!#\Z$!#_W7!$28%B!&Ya&k!|b&J!#_W7Q!sL&Q!#_W$BK!#_W=Q!v}/L!vx$!+be%BM!#_W-BNp+02efPQBJ!#^?,!,t^&BJO2SBOO1SBPp+03g!#^R/BQfdfHfDQ77Q3sQBP!%0Q%!yg'Q@s!,vO'SBRQ@!%zJ%@sQ@sO2SBS!y40!+C0$!sI&t!sI&T!sI1Q@u!sG&v!sG&U!#3D/012~!$#3%BO!v0$!t]0f0O2SBV!tX%!tM2V!tM'!tB2V!tB%!t75l!$D[L!%[z$SBW!tX$v!#u%$!$Ru3!-Tc6SBX!$6B/!-OI%BYQ?!$6E,?}!s\3Z!$Cv%!'Pw%B!&>y,YO2SB\!%%q2!%ZH$!sm3]!$50%!%%8%B^!$6j/[Q!$6j1!%$f%B_O!$56&!s8'`!$jU,Ba!$59%[!$jW'B!%7b&1vQB`!#5z$B!$E+&SBc!$5?+!$9;$SBdeSBeQBd!to&!%%;%Bf!$6|/^Q!$6|1^!$6|0!$G4%Bg!tl/h!tl&^!%%q'Bi!tl-gO2SBj!to$!$6s$O2SBk!to,!$iE$SBleSBmQBl!$73;!%%;%Bn!$76/>Q!$761>!$760!%$x%B!+9R-Bp!$79%>!%%q'Bq!u%-o!vo&!$Z<$O2SBr!$7?+!$je$SBseSBtQBs!#_?<!#BUJ!#[F,!#Yc~!#Yc$OQ3FQ!#YJ~!#YJ1!#U9$!#X~+SBu!tAC!#X8~!#X8$!tc$!#Wl,SB!/0,`!'n}$!#Wo'SBw!#WrfK!#Wr'!#WY'SBx!t$C!#W/h!/@g'B!'Q8C!+'q,!ta;!#U/g!-<<'B!%[aC!#T]a!#P+/N!/2v,B{!$4]9!#QnO!#S%B!#TL$!-@,'!#RvS!#R[IKQ9^O3SB|!t<a!#T49AO6SB}!w-NX!#T4+SB~!tb3!#St~!#StBp!#Sk3!s+$li3m4__p!s:%m!#8ES!2A9,!#Sc64Q!#SR+SC0Q!#SD-6Q!#S3+SC1!s<&7f<O3SC!#Q$&7!#S9$B=O2SC3QB>Q7k!#R}19!#R}59!#R}+!#Rs$B@f>O2SC4Q!#R_-@!2Ki,C5!'p$&!#R1&BCQBCO!#R'3f?!#HZ$C6!sE1L!s~/!#RJ'SC7!sM'!#RN~!#RNv!s+$m!#RT&!#O{%!-$y%C8!#JL%C!+P9$C!&a&,!,@8$SC:!#Rg,C9p!#|s%!s3$!ss+!#Cs$Q2!#B{&!$,e%C;!#S1'!#CJ$!,lR%C;!s6+6!$Yj+!sC&!/:R+QC:!s>$!#S\%+04D!#SO-Bp!&f'%3Jp+03Np+04?p+04I!#SO7!#P%$!#SOA!uH&!,Ub$SC<!v='<O2SC!z|$>!sI+!uk&1kQC<!sH$!#KB-C>p+03fO!#Sc,!,V<$!sP6!w:,!,XI-C!'w~'QC!#U2$!sa'!#S_~!#S_M!vV0BJQBOO2SC@QBI!u/%BJQBJ!ub2@p!&cC%1kQBK!sF6QBL!sD&M!sD'!ue+Q3yQBPO1Q:aQBO!#O%FBWQ!#NC'BYQBZQB[QB]QB^QBaQBbQBcQ!#KQ$BfQBhQBiQBkQ!#Ir:BnQBpQBqQBrQ!#H>8!#6M&!$AtT!35UbR!/83$CA!#k;G!sa24`O3SCB!#;%'SCC!#?6':y!$C7O3!2S//0!/HV$C!%s1+!s='_O2SC!%s;+!-7D&1!-,w$CF!$Jr%!#5s4f0!~g$!~r,?O!+G\@vQC=!#\s~!#\sH2O6Q:WQBP!-QN$:\!{0$O6QBHQBNQBJ!#]#%BQ!#]#2P!|W$Q!#\}:@rQ@s!#\c7RQ@t!#\V4@uQ@v!#\6-CGp+02ffQ!,ri$fdfIfEQ!$;,-;=Q@rO2SCHQ!#[I$5IO2SC!s'$J!sM/!tD$O2SCK!sO$t!sO&LO2SCM!sv1uO2SCN!sM$v!sM&OO2SCP!$9Z$CQO2SC!sr$S!s_-@!tW&TQ!tL%!ts/@!tL+VQ!tA%W!s`1!tA$XQ!t6%Y!t6&ZO2SC[!$:j$CJQCRQCUQC[QAlQCHQCIQ!t:$!$6D@;=Q;@!-+\h!-+Q%?Q;EOBSC\!xM$r!$7?%@r!$7?&CI!$8H&CMQCQQCWQCZ!u&$KQCLQ!ux$!u&GC\!vS$!yD%!$9W'R!t5+L!t5+PQ4BQ!vT$!t5$NQCOQ!vk$!t5I!z5$u!u>'u!t/+O!$9WX!#`%$!%3R$!~C%!s6$!#_~43!#_~5!#_{/!%aO$QB\!#_x+B_!$|m7!%b?$!t<+3!yP$]Q4<Q?!,8;/!#]l%!'0D%!#_Z-\!#_Z2!#^O%C^!#A:'!s8'!%Gp4\!$oI4C_!#BR$C!$~s&!#]`+!%J?%C`eQC`!t`&!#^p$!#_K/_!#_K2_!#_K0!#^O%Ca!t]4_!$oI4Ca!t]&a!sk'!t]+!%J?%CbeQCb!#_<;>!$oI4?!#_92?!#_90!#^@%Cc!$oI3?!$oI4C!,&;%Cc!$oI3!%J<%CdeQCd!#_,d!$?I1!$?;-!$=g%vQ!4V[$O3QApO2SCe!$>T2!$>;'!$=s4AuQ!$=6+!$=4$Cf!sf&!s/,e!&<9;!#`i~!#`i$R!#`iQ!#_pf!#^wD!#^JD!#]jf!#]=D!#B=,!#]=[!#\h~!#^%${!$,X/!#\Oy!-Y7$:r!#\Oz!#\A$!t-^!#[~A!#[e$!t-/!#[e~!#[eZp!#[]a1!#[]-!#[G$C1QC2Q!#Zk49Q!+r^$!#Zk-!s:'!#Zk,!#Za'C5!2>n&!$,Z/2@O2!$-&$!#J/$g!#P7+!#Z`$C6Q!s;0L!s;$7!s;'!#ZD~!#ZD~Q!#F'$!#Uh'!'yF$SCh!#Y|,!#Fi$!07o%;!'Hu%4E!#Y|,A6!#Yo1!-Fh$QA6!s6+!#Yo,k!#Yo4h!s>$!s}$!${:&!#Yo+Cp!,AV%3Kp!%5$%4@p+04J!#YoZ!u;+A!#YL,!s8'!xy$5IO!#V$/!uz%g!sP-3!+/\$!sP6!vl,!+1i-Ci!sc'QC!%k'$!sa'!$-7~!$-7PCSeQBHQCG!-V{+!$'p$;_p,2s8!/R#'!s6%7!s626!s625!s624!s623!s622!s621!s620!s61raO!'J_-!s$4SCj!#R;%!uK,;8!#RJ-!#Q:%O4SCkg02f[!$0N;m!#F_%l!s6+!#`@$m!#Ri7S!sL&S!#fr%n!$0N=S!y:/o!y5$!%>8%Cp!#S>/qp+02gfR!%RN$+03mp+01KfJfF!#L2L2!#L212!#L244!#L2B!$'h$QC]!#L2+C^!#L27[!#L21[O2SCrQ4<Q@9!sU0<X!$_=A!#F''?Z!-vD$!$uu2!2}X'l!$\`81!$\`%pO!+o>0>tQ2qO3Q>uO!#F_-!$vJB!$[R,5pO!,4pz!$VI'X!$H-%!$Kj':v!$NeD!#E3Ey!#DGd!#z^F!&zXg!3@P%!$Op~!$yZ'!/t>'3R!}3%!+fo$!$N?'!&=h+Q=Z!#CkS!tR@!t9&!$QDH!#EE$!$On\9B!#EEF!t-/!#EE6!#E7c!#Dk0!#Db>JQ1kQ>~f2!,7U%!#CF$3!#3n$6Q!-v~$!&Zk'!%bN+9!#=9-!$M'$jf7f6O2O2SCt!#y'$!#>J$!#ww+Q1kQCt!00g$!s\$!'nG$!s\%!#D6%>!#=j%1Xf9!$K2,6!#DDV!#CrH!$J<8,2loQ4jp!+Qy$!%>D&!#9\'^!#C^%!%:i%Cv!#A&-!/:&$!%,g&!&zf$^!#\'+Cu!uL&O2!,:7'QCu!sL$!t>,fAp!'ah%3Bp+04=!%eV/?!y$$!%eVa!x-,!ue-3m!u/&SCwO2SCxQC!'Fa%Cm!v#-!x>+xp!'N[%1kQCn!sH8QC!5?K%Cp!sF,!#ru+BHQCq!#F7%w!#?5%;Q1!#=1/O4p+045f_Q?a!3'FA!s//!+8T$!13>I!s/b!0wN$!5Lk9!'`K,!5LI;!'`5+!5KM+Vp+04!-Ur$Q1VQ1WQ!5H^H!'_X+!-9q-2foO5Q1!3/7&!0{{&!&%0&!$GE&3!s-&4!s-&!+HY&!+<R&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&!3/V&!-xB%2!+/V$!&Ua/!wy~!wyMp!'}g$!w|jS!w|mnO5Q1h!tm$!5M7&!x1~!x1@p+03n!x%1!wx~!wxGf!'jC@4<O2SCy!x,7Cy!x,>R!x,mm!x,+f!t_$!x0~!x0>p+03T!x$$!ww~!wwGe!wwB;O2SCz!ww8z!ww8>Rp+04!1R\$Q>RQ!5Z7&!#=E+a!#O{+!+:z;!x9Hl!x9+e!ty$!t'$!x<~!x<4fS!x1$!x$~!x$>d!x$B:O2SC{!x$8{!|y9!'tx&`O2SC|p+04!2Tr$QC|!x56`!x5]!29]-2fk!x5+d!u-$!t'$f_!x5~!x5&p+02G!x0~!x#:c!x#B9O2SC}!'y?0R!x&+}!x&A_O2SC~p+04!5dW%C~!x&6_!x&]^!x&0j!x&+c!u1$!t'$f^!x&}p+02C!wzy!wq6b!wqB8O2SD0!wq1Qp+02M!wt%D0!wtA^O2SD1p+04!1hk$QD1!wt,Cv!wbS!2I3-2fi!wb+b!tz$!t?$f]!wbup+02?!wZp!wQ6a!wQB7O2SD2!wQ1Pp!-+V%2H!wT$2!#:P8Qp+04!2h\$Q>Q!|=6]!|=]\!wY0h!wY+a!u&$!t'$f\!wYmp+01o!wQg!wH6`!wHB6O2SD!+lL02Op+02K!#6g$1AQD!+lL227!{y3\O2SD4p+04!1uT$QD4!wX6\!wX][!wX0g!wX+`!u:$!t'$f[!wXep+01k!wP^!wG6_!wGB5O2SD5!wG1Np+02Jp+02F!wG$5!wG3!+7K$!wJ1[O2SD6p+04!1}Z$QD6!wJ0AH!w@XZ!w@0f!w@+_!u3$!tG$fZ!w@]p+01g!w8U!w/6^!w/B4O2SD!+o:0!164$Ip+02E!w/$!+o:225p+021p+01m!w2/ZO2SD8p!#x@$!w2$8!w2,AB!w&SY!w&0e!w&+^!u-$!t?$fY!w&Up+01c!vzL!vq6]!vqB3O2SD!+lo0!#7`%p!-[_$AQD!+lo2!1Za$0p!-Aj'Q>Pp!$Vr$2s4Q>P!vg-?!vgSX!vg0d!vg+]p!,J8+X!vgMp+01_!v_C!vV6\!vVB2O2SD:!vV1!#6n$p+02C!vV$:!vV33p!/z@%!-BV%!zL,XO2SD;p!%/$$!zL$;!#6|5X!#6|D!yG$!vx9W!vx0c!vx+\!uF$!t-$fW!vxEp+01[!vp:!vg6[!vgB1O2SD<!vg1!#66$p+02B!vg$<!vg3!+KJ$p!-NQ,!vg'WO2SD!'Dv&!vg$=!vg6W!vgI!+GS$!vj7V!vj0b!vj+[!uI$!t1$fV!vj=p+01W!vb1!vY6Z!vYB0O2SD>!vY1!#5`$p+02A!vY$>!vY3!#5`$p!-ej'!vY,VO2SD?p+04!2DR$QD?!~#->!vG?!+G0,!vJ5U!vJ0a!vJ+Z!u:$!tH$fU!vJ5p+01!#U>$!v96Y!+IKAoO2SD!-k70!#5$%p!-qv$AQD@!v93!#5$,p+01dQ<!tq$!2K\$Q<Z!y_6U!y_I!-PD2!vA3T!vA0`!vA+!t2$o!t7$fT!vA,p+01OQ6U!v0/X!v0BnO2SD!-k\0!#4Z%p+02?!v0$!-k\3!#4Z,p+01c!su,TO2SDBp!$\u$!yC$B!v=6T!$,^,D!-k\?!-Q02!+Le$O!vC/S!vC0_!vC+Xp!,GN%3TfSO4SDDf9!v;$!3Z0-!sO$!$'i$!'I{1TQ!3Z6>!s^'6TO3SDE!sF&1!1M9-!sF$1oO3SD!+|N&!3Oq+!sF'71O3SDG!sf,!4RQ&!sF'3O3SDHQ!3+t+!s@$fSO3SD!{d$!+]4$SO2SD!+m,$7Q!5CR%!sJ$KQ!#ss%=!$2N%nQ!5EO+!s6&!5ED$DL!u<-|p!'lh'!%G<$D!43#&!$0+$!xV$N!sW,>!0%|$SD!0Rq%!$3[%!+;9%DPQ7!s-$Q!t\'kQDPQ!1N/&8l!sy&O2SDR!u;$;!+UI$!#u:&nO4SDS!t%$!0bO&!s/,!+YH&Up+040!$6t%!0[K$1O2SD!078&;_QD?O!$7,0!+V3&U!#z=%!4OG%DU!sm-!%>5&DUO2!0d<2O4O2i3n2jgpB013nO2i3o2j!$[0$oSDVO2SDW!tr,S!$7l'DX!s<-!vJ%;`O4SDY!sT/D!+uB$SDZQ9JQ8m!xG,[O2SD\O2SD]O2SD^O2SD_O2SD`O2SD!|h$bO2SDcO2SDdO2SDeO2SDfO2SDgO2SDhO2SDiO2SDjO2SDkO2SDl!&NW$LQ6UQDEQD!w_$H!s4$FQDkp!-L\$UQDGQDjp!/I`$UQDHQDip+03<!s4$IQDhf6!s1$JQDgfC!s1$KQDfg02h>SDm!z`&p+02hfSQ!s7/3!s<%p!#m#%2UO6fGO!st%LQDep!''~$UQDMQDdp!'vi$UQDNQDcp+038!s4$OQDbp+034!s4$QQDa!$9mL3!$9m13!$9m->oO!$9c<!$]n%Cr!$9c+@\O!$9c6!'?y$Q@zQ4<QBj!$9V4!#sI%!$p<U!$01>!,rj$!1$O+U!$2y'SDn!$4S'Dn!&6CPkQ<vQ!1$1$!}z$!s8$xQ@!vI/!$nb,!&io%_p+01GO!'I,fDQe!xV$RQD`fz!s1$SQD_f0!s1$WQD^Q?aQ4xQDVp+03l!s4&!#3B-Tp!-8N$!&${0mO2SDo!#3E+<!/P;/SDp!#3H,TQ=^!#3;5=^!#3;8!#35$p!$~#$U!~f/n!tT3lO2SDq!#4s,!-}a0Dr!tT-!$CT&n!#4v%s!#4v6sO!0DQ%j!td1g02iV!tY1;MQ5>!sj&Dq!tD/tQ!tG&!vb9Do!sS/u!vE-!to%o!$I&%Du!%wS%Dp!v5%1!%\C%!tU0DtO4SDv!u[4!sj&t!sj'rO4SDwO2!t`1!u;%DuQ!ww%!t2&;P!t+,!s`$!yD$vQDwf3f?QDwe!%vp$!&S4%6UQDXQD]f1!s1$YQD\f;!s1$ZQD[f:f!&S]%!s$CQDDe!sLEO2i3p4STK!-FV$pi3q4SAV!s4%qi3r4GAP!s4%ri3s4SLa!s4%si3t4AG0!s4%ti3u4AG2!s4%ui3v4ART!s4%vi3w3Hf!+4Y$wi3x3Hsh!s3$xi3y4Hc!6OI$3yi3z4SHF!%bJ$zi3{4HDR!s4%{!,^6D|4SLb!sT%|!sTE}3MI!sS%}!sSE~3WM!sS%~!sSD403MU!sS$40!sS'1!sS:f;!,_f+!sR20!sR3!s+$<!tM2!sL$133!sx,!sl'0!sl=3`!sl?2131i413Hc!u;%1i423cf!s3%2Q1;Q>!1mJ%!,<#$J!$]&&pB112@eO8i433SLb!sW$3i443SLa!s3$4!&:y1!tl-i453SL2pB2145pB2!vh$64SAV!s:%6i474GAP!s4%7!sN%i484STKL!s4$8i493SHF!s3$9i4:2E!z=$4:!tJ$9i4;3js8!s3$;!tW7!uw1<3HDR!sS$<i4=2jh!s2$=!s_E>4AG!-O~$4>i4?4AG01!s4$?i4@3AC!t|%@i4A2AC!s2$Ai4B3FP!s?%Bi4C4FR1'!s4$Ci4D3FRA!tK$Di4E3_H!x8$4E!vj=!xX,4C!xX7!sL/i4F2_H!sR$F!sR?!wW%G3IN!w#%Gi4H3PR!u^%Hi4I3ST!s3%I!t#${p+01Rf0flO7!t8'J2!,jL$4J!{+Ci4K2w!{~$4K!sREL2w5!sR$L!sREM2w4!sR$M!sREN2w!{\%N!sREO2e!u^$4O!sREP2e!uR%P!sREQ2e!uR%Q!sRER2e!uR%R!sRES2e!uR%S!sRET2e!w~%T!sREU2e1!sR$U!sREV2w!s~%V!sREW2w!s~%W!sREX2w!s2$4X!sRB{i4Y3WS!tS%Yi4Z3W!z`&Z!s`+!|l?H!sLHIi4[3WM!t#%[!sY2!#965\3MI!sS%!,sND4]4ART!sT%!,sOC!v+7!st1^3R!v+&!,sn'!#:,:i4_2m!sR%_!wYC!sr+!vE>2|!sl?!#6Y$`3FUT!tA$`i4a3F6!{U%a!wMCi4b3F!6f]$4b!sSEc3CR!z'%c!sSEd3VS!sS%d!sSEe3SP!sS%e!wSEf3LV!sS%f!sSEg4FR!tV&g!sTEh3Hc!x&%h!xVC!s+$=!xPC!s+$?!sLCi4i3cf!tG%iO8i4j4ART!#;d$ji4k3EUB!s3$ki4l3Hcf!sP$li4m2!s2&mi4n4SA!v6&ni4o4GA!vq&oi4p3SL!s3%pi4q3ST!s3%qi4r3MI!s3%ri4s3WM!s3%si4t3MU!s3%ti4u4SP!&Qp$4ui4v3HSP!s3$!1'S$ni4w2jx!s8$w!s8$oi4x2m!se%!s>$2>Q1DQ1FQ!5}R'50Q51Q56Q58Q5:Q5<Q5BQ5JQ!5x:$5Q!#B&&fI!#B#-4m!$XgC!s+;13n!sh$w!s2$o!s2$xpB112>Q3kQ3mQ3!2R+%f:f;O3f4Q3mg02j1!/nEH!-+\',2r!4Tg,!5wf&!6}7'HfGfFfEfDfCfB!2M?&!6}7Q@!6sS$!6}7-mp!/6t$,4STK!5^'=!'@K&sO2SDxQ45Q5RQ24!vK/SD!'%W&!#XSZ!60KKRQ3QQ!1Z\'!#XER!$_1$0!&+R,1O2SDzQ1kf1Q7L!#XN8!wr03LOUO3SD{p!#XU'!5OR>!+:$$Q4}O2ef3!w+;DxQDy!/:},^O1SD|O2!,-n+!s4$!/:j-D|O2SD!%v-'SD~!#S+%!,-v-D|!,-v2!,-s/D!%vm-!sC$4Q46f2!/Lz$D~!x:7!-gJr!,+X-1^!#W}$!xJHQ1DQ!-gO&!u?2DQ!-g>-2d!wk4!s8%e!ww6!-fl'D}O2eSE0f0f4p,3MI0Ob!/J^6!#iK,1=!,vu%!5Hb+Q!6-m-4{O1SE1O2SE2O2SE!$7Q,!5>,$Q1AQE3!5>}+!~X+!~R$f!31FLCfBfAf@!5Hy41O!5g9%!,XB44!6u;&!+_S%E4p,1m!,g=0!s7-!,g2%;!#Qv$!{K$E2!#[{'1QE!,S'2Q1vO2SE5O1SE6!#lb/0O2QCjO3O3SE7O!,`u+E8O2i4y1jpB014y!#_i$4!3Xh&hQ!74`%Q!74M/!#6<~!#6<,!74M%SE9O3Q!5Nb<!02+'!ty7MfL!xB%!ty&JfI!t}/!tyX!xf$f?!ty6f0O3SE:pB013KSE;O4SE<!u';!{EE!z|0OfNfM!z|3!uC+!u?$f!35bL!wq+!z|9E!$Fv%!y$5SE=O4f=f<Q!06i/!uR-E;QE=!06i+E:!04[&!wf7!5HQ%!wf+K!wh1!wfX!}P3!ya/>!#3fO!wG0QfP!2}^$!wG/!t~+!wG%!36=L!z?+!wGU?O2!0Ik%6i4z1E!sF$z!z3%O8f;!6<F:!uiUPfO!3'I$!ui/!wg+!ui%!44PK!#3#&!uiUf0O5!-=:'!z$/!#I<$!4Fb=!u]IRfQfP!u]3!6=;%f!/Ve$f!386L!zy+!u]MSE@!u`+1!x&7!-:2$SEA!v1'O!-:50E@!s\:3O5SEB!#7u+!-:8$fAO3SECf!-:84!vOITfS!3$L$!vO/!~%$fKfJ!vO%!38&L!ye+!vOM!ud:5O5SE!4U:&!uJ=3!uJ7UfTfS!uJ3!uL+!uJ%!376L!~t+!uJbwf6O5SEE!-3`&fEO3SEFf0!uV?5!uV7!6Gd'!uV/!6FAk!uVH!u$=6!u$7XfWfV!u$3R!u&'!u$%!0H&L!z[+!u$K!wV8!-1i/!#Re+SEGf0!uQ98!uQ7!5]`'!uQ/!5g\t!uQ5!to69!to7[fZfY!to3U!tq'!to%!09^L!y{+!to32!#GR,!#G3%2!#G322O3SEHQ!$7<'2O2SE!$7L$;!s6$!#G@32QE2Q!#Fe-!uv'!xA7!-/?0!5?j+SEJf0!vG0;!vG7]f\!3#3$!vG/!|z$fTfS!vG%!34%L!{D&!vG54!vG54!vG3!s7&!-$W%!v:$4!v:44!v:5!uX,<!uX7^f]f\!uX3X!uZ'!uX%!33sL!{I+!uX35!uX55!uX35O3SEK!u[$F!u[,5!u[45!#M1+!#Lv'DT!#Lo'L!ut,!y$86!--a-f!,Q{'SEMf!-5A&>!vH7`f_!3$T$!vH/!~I$fWfV!vH%!34SL!||&!vH57!vH$!-4c%!tT5af`f_!tT3[!tV'!tT%!33OL!{/+!tT38OS!#>|%!ww,9O3SEN!wz1!s:$O!wz$N!wz,9!wz49!wz6!#Qr$5!#Qr,P!x%'SEQ!#;y;!-#h,fUO3SER!#_0-i4{3m!0i|$4{!u618!z/38O3SESQ!-+M+!4I~-!u3-8!u3<4!u3-T!z6/JQENQEQ!#Hx7=!xI:cfb!3'A$!xI/]f\!xM%!xI%!09ZL!}z&!xI5:OS!-'N%!vX'!-18$!vD&;!vD3<O3SEUQ!-'U+!4Iy-!vD-<!vD7A!v=+VO!-&x-!t++=O3SEW!yW$O!t+,=!t+4=!wJ<9!wJ-XO4!~V;!w=<gfffe!w=3!|u$f^!~/%2f!05[L!wt+!w=3>!w=$!-%j,fYO3SEY!wI,!v2+?!wI&9Q1gf@O2SEZ!v9,@!v94@!v9<<!v9-[O!-%Z+!t#$AO2SE\!t#,A!t#4A!t#<=!t#-]O4!w8Rkfjfi!w83efd!{h%!w8%h!w8L!wo+!w83B!w8$!-$O,f]O3SE^!w8,!u~$C!v3&!u{$D!u{4D!u{<@!u{-_O4!sm/E!sm4E!sm<A!sm-`!,|_,!vhGofnfm!vh3ifh!{;%!vh%l!vhL!wG+!vh3F!vh$!-#?,faO3SEa!vh,!ul$G!ul4H!ul<D!ul-b!ulRrfqfp!ul3l!ym%!yO%2fo!ulL!vI$fd!ul5I!ul$UO5Q;QQ;Rf0fKQE2!$AQ%!$C0%!$Ct/E6!$CG,Ec!uf0G!&ig/Ed!up%eQ5K!6,Q&!vP%!t1$Ee!v`+KQ1XQE!1#h%QEe!$C=%5KO!-/A/L!th;!tU2H!tU1f!tU%g!t=+L!t=1g!t=-!xj&Yfg!0{^+fN!tFJJ!$G]/!$VE-O!t@0!sqFK!u91h!st$!tu-AU!yP$DQ5I!t%&:0O2SEiO3SEj!sB32@O2SEkO3!&3@,!#q#%!&3E-!s9+Q!'JD$!s7$f1f0O3!'JM1El!&6;+EiQEk!&71bE2!tv$SQ1DQE2O2Q:0Q2@Q!1|C$!#ufA!#yI&!#t2>!%|>?!'sv-!%^|&!+v;$!#q=$mO3SEn!1Yl$Eo!%]k'!#s}B!wK%:z!#yF'!st%!6sf$O3!#t2$!28y'!2JT,!#xx<O4QEj!&qh%EiQ1!2;G%fRf0!y-$!tK$lf1!1Gn$6QCkg02kMSEq!sL$!zA$!z5&!z/2N!z/1rf3!13z&!s]%!zr1!s`+9uQEcO1g02lfSEs!s3$O2QE!+kw$4!x$~!uy$nQ3FQ!&HO'SEt!w\KEpQCDO3SEu!wMW!sk'2!$db$!wV%4}!wV$!#v02!t$+!#v/&vp,1mfUO3!ws&HQE2!2?b$!#vk3E2!sb0!s_$TO3feQE2fUQ;MQ1Eg02n>QE5O1Q31!7,_$EwO3fQQEw!wEf!%eJ8Et!w_H!&LM+Q3]Q!6U{<!tS$kQEu!wd-EO!71N$!wcVrQE2!&:v0!s7$!&:t+!sF'SExO2Q1|!s6,y!&:s/!sn+!,yH-Ey!$&B$Ey!%sk/Q26!sU,!,y6,!sU$1k!sU$!,y%0!tt,!,xQ&Ex!,xu0!sH6yQE!tp,Ex!s:&1DQ1tQ1~Q21Q25Q27Q29Q2;Q2<Q2>Q!7sN0f5Q2ZO1SEzQ!5sw$!s3${Q!7m}3Q!5r?O!5q0E!7b4[!5s'J!&iP&EmO3Q3FQ!7a,6!5oh-!6]MT!vA4ZQ3g!5on'Q1Xf5QE1O2Q!7[k,!5o&Z!&+t%!5o-+t!5o-~!5o--f0!3kR%2!#?O%!6Cf$!$a`'EkO2SE|O1SE}O3SE!-+1'v!1uA%E|O2SF0!#?W$!'a&%=Q3sO1Q3y!#?O'3s!2#C$oL!sf&3y!,bx$!'/+$!6E0%!#?g$g02oi!$@@$!#68$!#?r'F1Q2hQ1v!#>|%1vO2QE}QF0!1yBEQ:jQE|QE|!#?a&|!1y=$!#67:!1y'$E|O!1xn0!s7$!u9%F0QE|!1xc,E|!$-P$F!sG-1!1xf&F0Q1D!#74-!%s;/!%~]'>w!%}f1SF!,ZB87K!,Z02!+h$'F!1u#~!1u#EX!1dm$F5!&rU2!}b%E!#>n&HO7Q8z!%xS<@hQ3\O!'PJ/!tXC!,y,,!%x6L!/KL73!1pC0C!'<P$Xf1!~R%2@O2SF6O2!3Ll&Jf!2pz+!xc+!|9'!$;z$!~k7!/ID,!yM'f3!ym$!~q+4!6\;/!$9e%i4|3z!6|&$4|i4}3H!s3&}!sF$!#Dx3~!21U$Q2hQ3s!#Cs%WQEk!#Ce'f0QEw!$lz0!v@$~g030LfVQEk!#?II!{82!&-o%pQ6`O!1~Q;!7O#f!7\,D!7Wt-!y`CQQ!#Iu'!%~tR!u{,4iQ!7Vj&!%~6%!$DU'!$u{%1v!sB+!yn+O2!#9;Ff!7VJ2q!%z`/6!yJ-!$D|>Q1vQEk!/`}=!xL/!0l^/!7e3&!$CV|EoQ3QQ!7[d+!$CFH1kQF6Q!7h_+!$CG6a!v64!$CG<1kQEk!sv$eO4QE}!/P6+f3faf;!0:&$4!7uZ$Wi4~3FR!sz$4~!s+$n!s?%pB0!s2$014~!$U1<i503FR1pB215!$f[&514Hc!8@a$51!s+$0!sm$q!$U+11!$Ux64r!sLHs!sLHt!sLCf?!$pEP4y!$WfF4x!sLC!t:+!$`}>{!sl?2131i523Hc!w%%2i533cf!s3%3O8i541W!w]$4i553A!$W2$55!3Vs$ng031d!$TT~!$TT~!$TT5!#7z4!$T1~Q3QQ!3/++!$T1N!$Sp'MO!$Sp5Q!$S[R~!$S[$!$NcM!$6m;!$Nl5^O1SF7O2SF8O2SF!%Rz,!$Fn+F9!#g%+!$Fnt2!$Nl=~!#Wc0F:p!$-_,!$-Q$!$-G5F8!#d$'2QF8!#[u,~f1O2QE7O3SF;!$NC,F<!$4&03n!$64+!xJ$hQ!$Lr,!$JpN!wR<!w10!$Cm'!w1/!$Cmt!w1%!ucESF!$K%EF!$K%6!$IUA!v+I!$D<'!v+/!$D<t!v+M>!$If+!sA$!$IaZ!uuI!$LU'!uu/!$LUt!uuK!$Ir:F>!$IrK!unISfR!4Jg$!un/M!$@w+2s2f!5T]K!#4U+!unUSF?!uq+1Q!$Ii;F?Q!$IO,!$IC@!uxI!$G$'!ux/!$G$t!uxEQ!$I:=!uA44!uA7VfU!4J0$!uA/P!$A_+2s2!$=3$!uAH!~Y+!uAWEQ!$H}:!uA46!uA7!$G+'!uA/!$G+t!uAF!u9G7!u97YfX!4I4$!u9/S!$@{+2s2f!1hIL!zN+!u9SQ!$Hs4!u649!u67!$G3'!u6/!$G3z!u67!u$?:!u$7\f[!4H8$!u$/V!$?9+2s2!$8~$!u$H!z&+!u$33!#As,!#AT%3!$8k23!$4Y-3!$/i-3!#Af33QF8Q!#AQ-!v%3Q!$Hc'!u~4<!u~7!$F:'!u~/!$F:~!u~+!$F:%!$F+;!ul-5!ul=!u^6=!u^7_f^!4I+$!u^/Y!$=x+2!77/N!{?,!u^36!u^56!s7&8!xS,6!xS/6!ue46!#G;22!#G;%!$Nn5EM!$NB1?!ut7!$Fp'!ut/!$Fpw!ut3!$D_%!$DQ;!um-8!um34!um6!u_,@!u_7bfa!4J9$!u_/!$?6%!#40$!6Y,M!{l,!u_39!u_5!/Jz%!$I?;!u_-9!u_35O2QEL!u_/!$N478!$EH2!v#%B!v#7dfcfb!v#3^!$G1&!v#%!4S~L!$N_'!v#3;!$N$3!tT0efdfc!tT3_!tV'!tT%!6VVK!zm,!tT3<!$N$-!wV&=O3SF@!wY$!$GA:!wY-=!wY39O2QEP!wY,SFAO!$Md:JO5Q!$E[&!s+'!$MQ,!t_&<!y7&!$I}:!t\-<!t\38O2QET!y71JQF@QFA!$>4B!wV0!$Hv'!wV/!$Hv~!$Hj-!v$+?!#;H2@!v9&!$Hq4!v3-@!v33<O2QEV!v3,!sz1A!sz&!$Hl4!sz-A!sz3=O2QEX!sz'!vzP!$H`'!vz/!$H`~!$HT-!um+C!#?3-DO!$He4!ut-D!ut3@O2QE[!ut,!sn'EO!$Hf4!sn-E!sn3AO2QE]!sn%!vbP!$HZ'!vb/!$HZ~!$HN-!ua$G!ua/H!ua4H!ua3DO2QE_!ua'!s_'I!s_4I!s_3EO2QE!+Kt$!v@Osfrfq!v@3m!$I0&!v@%p!v@L!vw+!v@3J!v@$V!$Kt'Wfe!#z,&!$Kq'K!u[4L!u[3HO2QEb!u[Tvfuft!u[3!y4&!xn%2!28L$!u[H!$LB'!u[3M!u[$Y!$Kc,O!u73!$GO0FB!$@7%!$L-?EdO3!#{Z,3Q5KO3SFC!$Kk0!t9$FBO!$I:/F8!$I:%FB!$H]%FC!$Kk0P!tp3L!tp1D!sw+P!sw1D!2F\&!u7Ff!u76!$L'']fk!$L',R!t^3!$Cp/!t[+S!t[0!sV/O!sV0!trMh!tr9!$L$'!t>%!$&R$E!s4&:0O2SFFO3SFG!sM&FEQFE!$L$IEl!sU%!$2+%FEO2SFHQFFQFE!$KhbF!#F|$!t#%8!$Kh~!$Kh4!$Kb7!#n3$IO3SFJ!$Kb$FKQ3FQFK!$KhQ!$Ke&!sw%!1{v$SFMQFM!$Kk[FG!$G;%FFQ!$Kk'Vf0!yOHr!yO8!u+$lf1QFE!3`8+fUQFE!s{G!{7+5@fM!$TU0!zc7!#3u&W!t,,!t#FO!t#=SFNQ5K!6<n&!u2%!t'$FN!}9+W!{k$E!~n'N!$XT9X!tbPP!tb?O!tJ+X!tJ1O!$Xa4efs!#3\,Z!tSPR!tS=!tP+[!tP0!t%LS!t%>!$X~<FE!#3q%PO3SFQ!sB3!{h%R!#3|L!$X['FPQFR!#3qcE!s%$H!$XS~!$XS>FK!-m{-!$X7PFM!$X,`FQ!#3@&PQ!#3@'^!$X,9!sD%]!&5R&Q!$X5$^!y]$!yQ&!yK8V!yK1SFS!s5'!$XE,^!{I5!#;]+uQFSO1QEs!s-$!su1O4g033AQ1gf_QF8!sd+9~f[!sq/3sQ5@!s/,31Q3s!t_'Tf<Q!7dq$9~O2!'H{'!sv$!|&6g034]QFTf[!tY3!yM~!wl$J!$U?/SFU!yEKFLQCEO3SFV!y@W!sk'8Q4~!$Yx+~!yI$2Q!$YZ%b!$YZ'QQF8!$YZ9F8!$YZ4aO3frQF8fbg0363SFWQ1EQ5@f^O3Q!s3'g036R!s>,O3QEs!z,9Z!w[21!$Z6{!wrG!+$='FU!$Z6I!ww,DO3QF!2%Y$!$Z6WF8!$Z61F!4X5/!sF'SFXO2Q1|!s6,Y!$Z60!sn'!$Z6-FY!$Z6$FY!$Z63!sU+!$Z6,F!-tu%FY!$Z63F!/Sa2FX!$Z61!sH5YQF8!sH+FX!s:&1!$Z6MQEzQ7SQ!$Z$~!$Z$~!$Z$8FI!$Z$<!t2;!t#@!,#L$!7M]&!sr,\!'HW-!$ZvxF7O!$Zv/3l!-6mS!$[#@p+01B!$[&~!$[&1!58b$!$[&,9~!$[&+!#MS$ZO1SF[O3SF\!v%&2@!$[&%FZO2SF]!$[&AF1!3oV%:?QF[QF]!$Z4IFZQF!3Ui&FZ!$Z4FF!884$!~@'!to'!#8y']QFZ!$Z7,FZQ!3St,F]!$Z4,]Q!$Z4=!$Yq,!$YJr!4mLC!,&%,!$Y?4!|y%E!#>~$!-vi+!$Z_WF!4@~$!1@V'@h!$YiME!$Yisf!$XT&0!$Ym1!}I$!$R}$SF`!xL/`!xL$f!$Yi-2@!$YiG!t8%3!x~$QF^!$Yi@pB214|p!$Y[<F\!$Y[%9~!$Y[+dQFE!#>`'f0!#>w;\!#>w2O!$Z&5f4QF[!$Q6,4fnfD!$Q60p!$Q/+op!$Q58o!$NX>!$Q-+!s21!$Q+'~!sdK!$Qd~!$QdiC!$Qdri563jg!s3$56!$R9~!$R9R!t`$2p!$R'%!wo$!yj$!$Qw$!&/@,!4`E-573MID!sS$7i583LOS!s3$8i592CC!s2$9i5:4EUSP!s4$:!s+$5i5;3SP!yX%;i5<4SP0R!s4$<i5=2Hk!tI$=i5>2Hc!s2$>!uC$ji5?1T!s7$?g0370Q!8?P@!%k%5>f=!5VA$!$SL%!67u/f4p,!$SLU!33<%!#i''!:#3-O!8?LH!'XD~!'XD~!'XD8!$QA%!'N<g@O!'XA~!'XAJ!s-%4mO3!4iD$m!s+$n!s+$o!s+$!88[$!707$r!s+$!8@y$t!s+$u!s+$v!s+$wi5@2a!~c%!%i`$!&3G$y!s+$zo").
Qed.

End Head.

(** The tail: from the body's end (0xa1fc0), the release's first half, the frame's release in the runtime
    ([af_frame_release]: its flag byte), the second half, to gzgetc's return, at the runtime with the frame popped. *)
Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

Lemma ggc_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  rw_cells bsegs m4 f [CB 8 jh] -> rw_cells bsegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells bsegs m4 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  cps bsegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s2 s4 (wz f) s6
                                         (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz E) fc None m4 (seg_rom bsegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 cs8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom bsegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
Proof.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep1 B RA1 D E E2 RA2 STR f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js PCS F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells bsegs m5 (usp + -80) [C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep2 B RA1 D E E2 RA2 STR f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s2 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             PCS F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans bsegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** The contract: gzgetc's walk between head and tail, by its model path. *)
(** B twin: on both, gzgetc_ is a 4-byte stub, B 0x8b550 = `j 0x8b1ac`: one step to
    gzgetc's entry, the registers unchanged. *)
Lemma gzgetc_wstub : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8b16c m)) (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8b510 m).
Proof. intros. unfold entry_st. zstep. apply evt_done. reflexivity. Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpcr : pc_of FGz_read = GZ_RD_A.
Hypothesis Hs0 : 0 <= stack_of FGz_read.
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
Hypothesis SM0 : stack_malloc_contract RT 0.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hcr0 : 0 <= cr_of FGz_read.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
(** errno's cell at every env (GzB/GzErrno14B). *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rdok := (GzReadContracts.rd_ok rd_eof).

(** The finish: from the body's end, the tail, then the contract's post. The env comes back by [law_A_keep] from
    the entry ([Σ], [m]) and the current point ([Σ2], [m4]): the fake frame is fresh at [Σ], the flag byte is
    outside the client's memory at [Σ2]. *)
Lemma ggc_finish : forall (B RA1 D E E2 RA2 STR cr : Z) (lv : nat)
    (f0 : option G) (file : Z) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (sp1 fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s2' s4' s6' s8' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv bsegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  stk bsegs m4 lo (bv_unsigned sp + -80) ->
  rw_cells bsegs m4 (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m4 fA [CB 8 jh] -> rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps bsegs (fp_of addr (owned (fst r))) m4 m' -> wmono bsegs m4 m' ->
     rapi f0 1 file r s' m' v /\ rdok (fst r) s' /\ pot_keep f0 (fst r)) ->
  frm0 fc' ->
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s2'
                                         s4' (wz fA) s6' (wz (fA ≫ 3 + 2147450880)) s8' s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz E) fc' None m4 (seg_rom bsegs))) cf4 ->
  implMA bsegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                    c s m lo ERRNO_IV [] (fun r => owned (fst r))
                                    (fun r s'' m' a0' => rapi f0 1 file r s'' m' a0' /\ rdok (fst r) s'' /\ pot_keep f0 (fst r)
                                                         /\ errno_cellA m') r s'' ms'
                                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof.
  intros until cf4. intros PCS FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4 STK4 SAV4 HD4
    SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv bsegs m6 /\ wmono bsegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells bsegs m6 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  - eapply cps_conseq.
    + exact (ggc_tail RT AF B RA1 D E E2 RA2 STR PCS Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s2' s4' s6' s8' s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps bsegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk bsegs m6 lo usp).
    { apply (stk_merge bsegs m6 lo (usp + -80) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        destruct (HR m6 KEEP WM6) as (R1 & R2 & R3). split; [exact R1| split; [exact R2| split; [exact R3|]]].
        (* 1.4: errno's cell at m6, from law_errno_cellA at Henv6 (tp = TP_A) *)
        destruct (law_errno_cellA _ _ _ _ _ _ _ Henv6 (proj1 (proj2 Henv4))) as ([e0 Er0] & _). exists e0.
        assert (ETP0 : bv_unsigned tp = TP_A)
          by (rewrite (proj1 (proj2 Henv4)); apply unsigned_lit; unfold TP_A; clear; lia).
        rewrite ETP0 in Er0. exact Er0.
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The instance laws the paths use besides [law_A_keep]: 8-aligned owned blocks (ASan's allocator gives 16), the
    owned blocks below the stack ([GzEnvLaws.law_heap_below]), the stream relations framed at [bsegs] (as GzR.PRead
    takes them at [psegs]), and gz_read's contract on an empty [out] ([GzReadContractsB.gz_read0_stmtA]). *)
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
Hypothesis READ0 :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT nstep
    fk_of cr_of lv_of.
Lemma AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Proof using AF. exact (af_frames_wr RT AF). Qed.

Theorem gzgetc_genA : forall (fn : gz_fn) (B RA1 D E E2 RA2 STR : Z), ggc_pcs B RA1 D E E2 RA2 STR ->
  (pc_of fn = B \/ (pc_of fn = 0x8b510 /\ B = 0x8b16c)) ->
  112 + RT_STACK <= stack_of fn -> 112 + stack_of FGz_read <= stack_of fn ->
  (fk_of FGz_read + 1 <= fk_of fn)%nat -> cr_of FGz_read + 1 <= cr_of fn -> (lv_of FGz_read <= lv_of fn)%nat ->
  gzgetc_at_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    rd_eof RT nstep fk_of cr_of lv_of fn.
Proof.
  intros fn B RA1 D E E2 RA2 STR PCS Hpc Hstk1 Hstk2 Hfk Hcr Hlv.
  pose proof (ggc_pcs_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2).
  unfold gzgetc_at_stmtA, gz_contract_A, call_contract_A. intros f file Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk' Hcr' Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Hrok & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  (* 1.4: errno's cell at any env at tp, and below lo (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  assert (ELO : TP_A + -160 <= lo).
  { destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as (_ & _ & Hlo0 & _). rewrite ETP0 in Hlo0. exact Hlo0. }
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOU : lo + 112 + RT_STACK <= usp) by lia.
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by lia.
  assert (CRED : 1 <= rt_credit RT Σ) by lia.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  (* B twin: gzgetc_'s stub (B 0x8b550: j 0x8b1ac), one step to gzgetc's entry first *)
  eapply cps_seq with (Q := ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
                                                       a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc B m))).
  { destruct Hpc as [Hpc | [Hpc HB]]; rewrite Hpc.
    - intros T c0 Hc0 Hk. exact (Hk c0 Hc0).
    - subst B. apply (asta_evt' RT AF Σ (pin PMc mo0)); [exact (pin_mat_stable PMc mo0 Hms)|].
      intros ms <-. exact (gzgetc_wstub ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m). }
  eapply cps_conseq;
    [exact (ggc_head RT AF B RA1 D E E2 RA2 STR PCS SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3 & (j0 & jg & SL3 & GAP3)
                  & SAV3 & HD3 & SH3 & AG03).
  (* the client's chunks and frames at Σ1: the same chunks, one more frame *)
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  (* the fake frame is fresh at Σ *)
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* the frame from sp1, writable, and the stack to usp *)
  assert (STK3' : stk bsegs m3 lo (usp + -80)).
  { apply (stk_merge bsegs m3 lo sp1 (usp + -80)); [exact STK3| | destruct HSP; subst sp1; lia].
    apply (stk_merge bsegs m3 sp1 (sp1 + 16) (usp + -80)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells bsegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells bsegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 16 + (usp + -80 - (sp1 + 16))) with (usp + -80) in S by lia. exact S. }
  assert (STK3u : stk bsegs m3 lo usp).
  { apply (stk_merge bsegs m3 lo (usp + -80) usp); [exact STK3'| | lia].
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV3) as S. unfold ggc_saved in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  destruct (HlawA Σ Σ c s m (owned f) sp tp lo s m m3 (owned f) sp Henv HART (Z.le_refl _) Henv HART
              (fun a H _ _ => AG03 a H) WM3 MI3 STK3u) as [Henv3 Hfr3].
  (* the fake frame's first word and its shadow, as 8-byte blocks *)
  assert (HD3' : rw_cells bsegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz STR); C8 (wz B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz STR); C8 (wz B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells bsegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { apply (rw_cells_merge bsegs m3 _ [] ggc_sh []) in SH3. exact SH3. }
  assert (CR1' : rt_credit RT Σ - cr_of fn <= rt_credit RT Σ1) by lia.
  assert (LV1' : (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of fn)%nat) by (rewrite LV1; lia).
  assert (GSAV3 : rw_cells bsegs m3 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    by exact SAV3.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgetc. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (gzgetc_wnull B RA1 D E E2 RA2 STR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                             (wz (-13)) a4' a5' a6' a7' (wz fA) s4 (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                             s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3 PCS). }
    intros c4 HA4.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) None 0 (None, -1) s s c Σ Σ1 PMc mo0 m m3 sp1 fA lo).
    - exact PCS.
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - exact CR1'.
    - exact LV1'.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    - exact STK3'.
    - exact GSAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _. split; [| split; [intros g' Eg; discriminate Eg| exact (pot_keep_refl _)]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps bsegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (api_er (Some g) Hapi) as Her.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) sp tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  unfold gzgetc. cbv beta iota. destruct (not_reading g) eqn:Enr.
  - (* not reading, or a fatal error: -1 *)
    rewrite gret_mret.
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
    unfold in_int in Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (gzgetc_wnotread RT AF);
        [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | (eapply ggc_head14; exact Hhead)
        | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia) | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia)
        | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia) | (pose proof Hgok as Hgx; gz_ok_parts Hgx; unfold in_int in *; lia)
        | exact (ggc_not_reading14 g Enr) | exact MI3 ]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & a3x & s4x & s8x & ->) & HA4). clear HA4x.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 sp1
              fA lo).
    + exact PCS.
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + exact CR1'.
    + exact LV1'.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    + exact STK3'.
    + exact GSAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' _. split; [| split; [exact Hrok| gc_pot]].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + exact HA4.
  - destruct (pi_reading g Enr) as [Hm Herr0].
    (* B twin (1.4 port): read_unstall is ret, a read handle at the API having again = 0 (as in
       projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAS/PGzreadA.v) *)
    assert (Hag0 : g_again g = 0).
    { pose proof (proj2 (proj2 (Hapi g eq_refl)) Hm) as Her'.
      repeat (match type of Her' with _ /\ _ => destruct Her' as [_ Her'] end). exact Her'. }
    assert (HRU : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hag0; reflexivity).
    rewrite HRU, gbind_mbind, gret_mret.
    assert (Hml : forall (k : G -> M St (option G * Z)), mbind (mret g) k = k g) by (intros k; reflexivity).
    rewrite Hml. cbv beta.
    destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hob8).
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                        Ok23 & _).
    unfold in_int in Ok1, Ok3, Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
    + (* nothing pending: gz_read(state, f + 32, 1), which reads nothing *)
      replace (negb (x_have (g_x g) =? 0)) with false by (rewrite Hh0; reflexivity). cbv iota.
      rewrite gbind_mbind.
      rewrite Hm, Hh0 in Hhead.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (gzgetc_wtoread RT AF);
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact F0 | ul
          | (pose proof Hhead as HH14; apply ggc_head14 in HH14; rewrite Hag0 in HH14; exact HH14)
          | (destruct (pi_unblocked g Herr0) as [HE|[HE|HE]]; [exact HE| exfalso; exact (HE Hag0)| exfalso; exact (HE Hh0)]) | exact MI3 ]. }
      intros c5 HA5. rewrite <- Hpcr in HA5.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
      assert (Henv5 : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz sp1) tp lo).
      { split; [| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]].
        apply (Lpush c s m3 m3 (owned (Some g)) sp (wz sp1) tp lo Henv3); [rewrite ESP1; destruct HSP; subst sp1; ul| | |].
        - apply munch_refl.
        - apply wmono_refl.
        - exact MI3. }
      (* 1.4 B: gz_read0's room (GzReadContractsB, B only), from gzgetc's gz_room f 1 *)
      assert (Hroom0 : gz_room (Some g) 0) by (intros g' Eg; pose proof (Hroom g' Eg) as R1; lia).
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
      * (* gz_read0_stmtA asks 0 <= Bf < 2 ^ 63 (the fake frame's byte) and, B only, gz_room (Some g) 0 *)
        exact (READ0 g (addr (g_self g)) (fA + 32) 1 ltac:(lia) Hh0
                 ltac:(first [ul | (destruct HSP; subst sp1; ul)]) Hroom0).
      * exact Henv5.
      * cbv beta. split; [| split; [reflexivity| split; [reflexivity| exact (ECA _ _ _ _ _ _ Henv3)]]].
        split; [split; [exact Hf3| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok].
      * constructor.
      * rewrite ESP1. destruct HSP; subst sp1; lia.
      * rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PMc mo0 Hfd).
      * exact (pin_mat_stable PMc mo0 Hms).
      * exact ART3.
      * unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
        split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
      * rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia.
      * rewrite FRS1. cbn [length]. lia.
      * lia.
      * rewrite LV1. lia.
      * exact HA5.
      * intros [g1 got] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
        destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4 &
                           -> & Hfc2 & Henv4 & Hfr4 & Hk4 & Hres).
        destruct Hres as (Ee0 & Egot & (Hgf4 & Her1 & Hrok1) & Hm1 & Hused & Hfd1 & Hp1 & _). cbn [fst snd] in *. subst got e0.
        cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
        cbv beta iota. rewrite gret_mret.
        replace (ret_pc (wz RA2)) with (wz RA2) in HC'
          by (symmetry; apply ret_pc_even; [lia | exact PF2e]).
        (* gz_read's return carries no model predicate: re-pin there *)
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                  (asta_pin RT Σ2 _ _ cf' HC')).
        { intros ms <-. exact (gzgetc_wafter B RA1 D E E2 RA2 STR (wz RA2) (wz sp1) gp tp v0 v1 v2 (wz usp) (wz sp1) e1 e2 e3 e4 e5 e6 e7
                                 (wz fA) (wz (addr (g_self g))) (wz (fA + 32)) (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                                 (wz (addr (g_self g) ≫ 3 + 2147450880)) s9 s10 s11 v3 v4 v5 v6 F2 fc2 m4 PCS). }
        intros c6 HA6x.
        destruct (ASTA_unpack RT Σ2 _ _ c6 HA6x) as (ms6 & <- & HA6). clear HA6x.
        (* the frame from sp1 is gzgetc's own: gz_read left it (law_frame_above) *)
        assert (AGF : forall a0 cs, rw_cells bsegs m3 a0 cs -> sp1 <= a0 -> rw_cells bsegs m4 a0 cs).
        { intros a0' cs Hc Ha. apply (rw_cells_agree_nw bsegs m3 m4 _ _ Hc). intros y1 Hy1.
          apply (Labove c s s' m3 m4 (wz sp1) ERRNO_IV y1 Hfr4); [rewrite ESP1; lia|].
          unfold ERRNO_IV. cbn [outside]. split; [destruct HSP; subst sp1; lia| exact I]. }
        pose proof (AGF _ _ SL3 ltac:(lia)) as SL4. pose proof (AGF _ _ GAP3 ltac:(lia)) as GAP4.
        pose proof (AGF _ _ GSAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
        assert (STKF4 : stk bsegs m4 sp1 (usp + -80)).
        { apply (stk_merge bsegs m4 sp1 (sp1 + 16) (usp + -80)); [| | destruct HSP; subst sp1; lia].
          - pose proof (stk_of_rw_cells bsegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
          - pose proof (stk_of_rw_cells bsegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 16 + (usp + -80 - (sp1 + 16))) with (usp + -80) in S by lia. exact S. }
        assert (STK4' : stk bsegs m4 lo (usp + -80)) by (apply (stk_merge bsegs m4 lo sp1 (usp + -80)); [exact STK4| exact STKF4| destruct HSP; subst sp1; lia]).
        assert (STK4s : stk bsegs m4 sp1 usp).
        { apply (stk_merge bsegs m4 sp1 (usp + -80) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
          pose proof (stk_of_rw_cells bsegs _ _ _ SAV4) as S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -80 + Z.of_nat 80) with usp in S by lia. exact S. }
        pose proof Henv4 as (Henv4a & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
        pose proof (Lpop c s' m4 (owned (Some g1)) sp (wz sp1) tp lo s m (owned (Some g)) Henv4a Henv0
                      ltac:(rewrite ESP1; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1; exact STK4s)) as Henv6.
        assert (INF2 : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; left; reflexivity).
        destruct (AFW Σ2 m4 fA 0 ART4 INF2) as [Wf Ws]. change (fs_size 0) with 64 in Wf, Ws.
        change (64 - 8) with 56 in Wf. change (64 / 8) with 8 in Ws.
        unfold shad, SHB in Ws. replace (fA / 8) with (fA ≫ 3) in Ws by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        destruct (wr_at_rw_CB m4 fA 8 (wr_at_sub m4 fA 56 fA 8 Wf ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh4 & HD4).
        destruct (wr_at_rw_CB m4 (fA ≫ 3 + 2147450880) 8 Ws ltac:(lia))
          as (js4 & SH4).
        change (Z.to_nat 8) with 8%nat in HD4, SH4.
        eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g1, -1) s s' c Σ Σ2
                  (fun _ => True) (cfg_model cf') m m4 sp1 fA lo) with (v := wz (-1)).
        -- exact PCS.
        -- exact fdfs_only_true.
        -- exact mat_stable_true.
        -- exact Henv.
        -- exact HART.
        -- exact Hcall.
        -- exact LOU.
        -- rewrite FRS2. exact FRS1.
        -- rewrite SP2. exact SP1.
        -- rewrite VS2. exact VS1.
        -- lia.
        -- rewrite LV1 in LV2. lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_eq _ _ _ _ LV1) LK2).
        -- exact F0.
        -- exact F64.
        -- exact FLO.
        -- exact FPL.
        -- exact FRESH.
        -- exact ART4.
        -- exact MI4.
        -- split; [exact Henv6| split; [exact Htp4| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
        -- exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I))
                    (Lmono c s s' m3 m4 sp (wz sp1) ERRNO_IV ERRNO_IV Hfr4 ltac:(rewrite ESP1; destruct HSP; subst sp1; lia)
                       (fun x H => H))).
        -- exact STK4'.
        -- exact SAV4.
        -- exact HD4.
        -- exact SH4.
        -- intros m' K' _. cbn [fst snd]. split; [| split; [exact Hrok1| gc_pot]].
           unfold res_api, res_file. cbn [fst snd].
           destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
           split; [split; [rewrite gzw_wz; reflexivity|
                           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m4 m' _ g1
                                    Hgf4 (fun Ha => False_ind _ (Ha Eain1)) K')]|].
           split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1| split; [lia| lia]]].
        -- exact Hfc2.
        -- exact HA6.
    + (* a byte pending in out: returned at once *)
      replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
      cbv iota zeta. rewrite gret_mret.
      specialize (Hhv Hh).
      assert (Hol : out_live g) by (split; [clear - Hhv Ok1 Ok2 Hh; lia| left; exact Hm]).
      pose proof Hfields as (_ & Fout & Fnxt & _).
      destruct (Fout Hol) as (po & Eout & Eoutp).
      pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
      pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
      pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out. cbv iota in Hlo_out.
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
      assert (Dpo : addr (g_self g) + GZ_STATE_SIZE <= addr po \/ addr po + zlen (b_data (g_out g)) <= addr (g_self g)).
      { pose proof Hdisj as Dj.
        change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                              :: fp_of addr (gz_owned dblocks iblocks g))) in Dj.
        destruct Dj as [Dj _]. rewrite Forall_forall in Dj. pose proof (Dj _ Hpo) as Dj'. cbn [fst snd] in Dj'. clear - Dj'; lia. }
      assert (INP : In (addr po, zlen (b_data (g_out g))) (rt_live RT Σ1)).
      { rewrite LV1. rewrite Forall_forall in Hlive.
        exact (Hlive (po, zlen (b_data (g_out g))) (or_intror (in_owned_out dblocks iblocks g po (proj1 Hol) Eout))). }
      assert (Hxn : 0 <= x_next (g_x g) < zlen (b_data (g_out g))) by (clear - Hlo_out Hhv Ok1 Ok2 Hh; lia).
      destruct (pr_u8arr_splitA m3 outp (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Hob
                  ltac:(unfold gz_bytes; rewrite length_map; unfold zlen in Hxn; lia)) as [_ Hrest].
      rewrite (pg_skipn_cons (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) ltac:(unfold zlen in Hxn; lia)) in Hrest.
      destruct (pr_u8arr_splitA m3 (outp + x_next (g_x g)) _ 1 Hrest ltac:(cbn [length]; lia)) as [Hc _].
      change (Z.to_nat 1) with 1%nat in Hc. cbn [firstn] in Hc.
      pose proof (pg_cb1A _ _ _ Hc) as Hb1. rewrite <- Enxt in Hb1.
      pose proof (Hroom g eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
      assert (Hpos1 : x_pos (g_x g) + 1 <= POS_MAX).
      { unfold POS_MAX. destruct (g_seek g =? 0); lia. }
      assert (Hc8 : 0 <= lget (b_data (g_out g)) (x_next (g_x g)) < 256)
        by exact (pg_nth_byte (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) (proj1 Hob8)).
      rewrite Hm in Hhead.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (gzgetc_wfast RT AF) with (nxt := nxt) (P := addr po) (N := zlen (b_data (g_out g)));
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact LOW1 | exact INA | exact INP | (clear - Enxt Eoutp Hxn; lia)
          | (pose proof Hhead as HH14; apply ggc_head14 in HH14; rewrite Hag0 in HH14; exact HH14)
          | (destruct (Z.eq_dec (g_err g) 0) as [E0|E0]; [left; exact E0|];
             destruct (Z.eq_dec (g_err g) (-5)) as [E5|E5]; [right; left; exact E5|];
             right; right; split; [exact E0| split; [exact E5|]];
             clear - Ok18; lia)
          | (clear - Ok1 Hh; lia) | exact Hb1 | (clear - Dpo Enxt Eoutp Hxn; unfold GZ_STATE_SIZE in *; lia) | (clear - Ok3 Hpos1; unfold POS_MAX in *; lia) | exact MI3 ]. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & s8x & m4 & -> & GH4 & MU4 & WM4 & MI4) & HA4). clear HA4x.
      pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
      unfold GZ_STATE_SIZE in HAlo.
      assert (ART4 : ART RT Σ1 m4).
      { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW1 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
        split; [exact INA| lia]. }
      assert (Hgf4 : gzh s m4 (addr (g_self g)) (Some (pr_upd g 1))).
      { rewrite <- Hm in GH4.
        (* B twin (1.4 port): the walk's head back as gz_head (again = 0) *)
        assert (Lp0 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
        eapply (ggc_head14_back g) in GH4; [| exact Lp0 | exact Hag0].
        exact (pr_rel_hdA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 s m3 m4 g (pr_upd g 1) (addr (g_self g)) nxt (nxt + 1) inp outp start skip ni no ti to how eof past past
                 rst ao pad0 pad1 p1 p2 eq_refl (pr_upd_ok g 1 Hgok Her Hm ltac:(lia) Hpos1) Hnz Hhi Eain Hzs Hfields
                 Hmem Hz Hdisj Hrng MU4 WM4 GH4
                 (pr_upd_fields addr g 1 inp outp nxt start skip ni no how eof past rst ao Hfields Hm ltac:(lia))
                 Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
      assert (STK4u : stk bsegs m4 lo usp).
      { eapply stk_transport_disjoint; [exact STK3u| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      assert (AGR4 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g))) (bv_unsigned a) -> m4 a = m a).
      { intros a Hac _ Ho. cbn [outside fp_of map owned gz_allocs fst snd] in Ho. destruct Ho as [Ho _].
        rewrite (MU4 a ltac:(cbn [outside]; split; [unfold GZ_STATE_SIZE in Ho; clear - Ho; lia| exact I])). exact (AG03 a Hac). }
      destruct (HlawA Σ Σ c s m (owned (Some g)) sp tp lo s m m4 (owned (Some g)) sp Henv HART (Z.le_refl _) Henv HART
                  AGR4 (wmono_trans bsegs _ _ _ WM3 WM4) MI4 STK4u) as [Henv4 Hfr4].
      assert (Henv4' : env_A addr env cl_live cl_frames RT Σ1 c s m4 (owned (Some (pr_upd g 1))) sp tp lo).
      { split; [exact Henv4| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
      pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
      pose proof (af_fshadow_apart RT AF Σ1 m3 fA 0 ART3 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
      rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      unfold shad, SHB in FSA. rewrite <- E3 in FSA.
      pose proof (FRA _ _ INA) as DA1. pose proof (FSA _ _ INA) as DA2.
      assert (HD4 : rw_cells bsegs m4 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact HD3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA1; lia. }
      assert (SH4 : rw_cells bsegs m4 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact SH3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA2; lia. }
      assert (SAV4 : rw_cells bsegs m4 (usp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact GSAV3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        lia. }
      assert (STK4' : stk bsegs m4 lo (usp + -80)).
      { eapply stk_transport_disjoint; [exact STK3'| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g))
                (Some (pr_upd g 1), lget (b_data (g_out g)) (x_next (g_x g))) s s c Σ Σ1
                PMc mo0 m m4 sp1 fA lo) with (v := wz (bv_unsigned (Z_to_bv 8 (lget (b_data (g_out g)) (x_next (g_x g)))))) .
      * exact PCS.
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * exact CR1'.
      * exact LV1'.
      * exact (live_keep_eq _ _ _ _ LV1).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * exact FRESH.
      * exact ART4.
      * exact MI4.
      * exact Henv4'.
      * exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)).
      * exact STK4'.
      * exact SAV4.
      * exact HD4.
      * exact SH4.
      * intros m' K' _. cbn [fst snd]. split.
        -- unfold res_api, res_file. cbn [fst snd].
           split; [split; [rewrite gzw_wz; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                           apply Z.mod_small; exact Hc8|]|].
           { exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m4 m' _ (pr_upd g 1) Hgf4
                      (fun Ha => False_ind _ (Ha Eain)) K'). }
           split; [lia|]. split; [|exact (pf_api_read (pr_upd g 1) (pr_upd_er g 1 Her Hm ltac:(lia)) Hm)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [reflexivity|]. split; [reflexivity|]. unfold gz_used.
           cbn [pr_upd set_xnext set_pos set_have set_x g_x g_seek g_skip x_pos x_have x_next]. destruct (g_seek g =? 0); lia.
        -- split; [exact (pr_rd_same rd_eof g (pr_upd g 1) s Hrok eq_refl eq_refl)| gc_pot].
      * exact Hfc.
      * exact HA4.
Qed.

(** gzgetc (0xa1dd8) and gzgetc_ (0xa20d0): the instance's pc table, stack budgets and fake-stack resources. *)
Hypothesis Hpc0 : pc_of FGzgetc = 0x8b16c.
Hypothesis Hpc1 : pc_of FGzgetc_ = 0x8b510.
Hypothesis Hstk0 : 112 + RT_STACK <= stack_of FGzgetc /\ 112 + stack_of FGz_read <= stack_of FGzgetc.
Hypothesis Hstk1 : 112 + RT_STACK <= stack_of FGzgetc_ /\ 112 + stack_of FGz_read <= stack_of FGzgetc_.
Hypothesis Hres0 : (fk_of FGz_read + 1 <= fk_of FGzgetc)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc
                   /\ (lv_of FGz_read <= lv_of FGzgetc)%nat.
Hypothesis Hres1 : (fk_of FGz_read + 1 <= fk_of FGzgetc_)%nat /\ cr_of FGz_read + 1 <= cr_of FGzgetc_
                   /\ (lv_of FGz_read <= lv_of FGzgetc_)%nat.

Theorem gzgetc_okA : gzgetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                       rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  apply (gzgetc_genA FGzgetc 0x8b16c 0x8b1d0 0x8b268 0x8b3d0 0x8b40c 0x8b3b0 0x1af8e);
    [repeat split | left; exact Hpc0 | exact (proj1 Hstk0) | exact (proj2 Hstk0) | exact (proj1 Hres0)
    | exact (proj1 (proj2 Hres0)) | exact (proj2 (proj2 Hres0))].
Qed.

Theorem gzgetc__okA : gzgetc__stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                        rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  apply (gzgetc_genA FGzgetc_ 0x8b16c 0x8b1d0 0x8b268 0x8b3d0 0x8b40c 0x8b3b0 0x1af8e);
    [repeat split | right; split; [exact Hpc1| reflexivity] | exact (proj1 Hstk1) | exact (proj2 Hstk1) | exact (proj1 Hres1)
    | exact (proj1 (proj2 Hres1)) | exact (proj2 (proj2 Hres1))].
Qed.

End Main.
