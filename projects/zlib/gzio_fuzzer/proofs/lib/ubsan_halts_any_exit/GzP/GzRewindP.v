(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzLibP GzOpenKit GzOpenP GzKeep GzClearP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14 GzOpenKit14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzRewindP () := KReplay.lz_vm "#$7mI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sF%5stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3!ty25Peano2le!tP/!u;23nat!t+/!sE71C!sE;6length!tF3Logic2eq00!s`,5Lists7ListDef6firstnC!wpb5GzRel7pad0_14K!wpA1C46Stdlib9micromega;ZifyClasses7rew_iffC5!sM&6ZArith6BinInt1Z2le!x8>Z!wk?1Z!tMD5mkrelI!wP@!zK-!t060!u0<6of_nat!sF34Znat5Nat2Z6inj_!uV/!x821I!u45:ZM!u?,!sw$!x1$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!~;=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!sF<6option02!uQF3!v|<8B!sJ&C!yM@CZ!sT$Checker_sou!wY?bool!#4y=!sF%1!t@A=!t@0C!zI<4find!#3WA!#7;G1!}K<3eqbC!#:Ih6g_mode!stj7GZ_READ!#8E;3app!t:`3Lib3Mem3le4C!#<-?7Z_to_bv!vGmjunk!#:5:5skipn!vekg_agai!sud;GzContracts5gz_ok!#<^73and00!vFkx_hav!ygk3g_x!#<D=t!|1=pow!uHmnex!t9>mul!y{msize!t9=o!|Mb!y'27POS_MAX!u5j5x_pos!too6in_int!tnj4g_fd!wqmwa!thl8g_direc!svk5g_h!{gl7g_star!tjneof!wMmpast!u`mleve!~,k:g_strategy!tomreset!#3vmkip!stneek!y=nrr!ssks_!#<>e!u^-trm!stks_nou!x@ls_aoutC!#=~7no!#6Hkzle!vmlb_data!thkg_i!#Uti8out_li!#@[k5g_outI!#Dp96Forall!#XH-!#Gc2sn!#:\mpathC:!st^3GzP9GzRewindP8!s0'6rw_res!z@88eq_ind_!~5k4Z_OK!#\28or!#_g>prod00!#`}i5gzbuf!#Ghk4LOOK!tij6gzstrm!#RZ3!#Io,!#`2,7!#\?%?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#FO<;le_preorder!wt<:comparison!#Ts=!sL/2!t?<>pow_pos_nonneg!yR84True!#^R=:pow!sf&!sJ<7!t\%e!#]g?!#XxF5!#ZxD2!t3@3!sgE!t2F6!sIE7!#\OH5!sMI!#]E6!#am:2!syD5Psatz!u<8!sO8!sxL4!v6>3Pol!#^n-!#eO53!u\N!#aiF7!{785False00K!#<Qjzst01!#Ddnl!#J-j7set_err!uaj3gzx!u`l5g_msgK!#8$p!tkls_src!ssj3s_z!sqc!#U]/api_ok!#hIC1I!sHC0!#?~77f_equal!zCopo!#A:86!#A:$!v=psrc_ok!sypwr_api!sype!sy$!#xA9x!#Bmk6gz_src!#5Ek!sv'!|xk8GZ_WRITE!v{o8fresh_ok!#ar<ad!#J\kin_of!#7Yj;Z_MEM_ERROR!z-pout!{|f!#;;&GZIP!srj<Z_DATA!uii!vd,BUF!sy%!$-El_z!#>tn_z01!stp3!#6`79False!#6csmsg!#9z4!#P|+1!t;o7gz_step!szsused!#o/=a!#p{<3sub!s`>inK!#Ma<!#zh<8min_spec!sH>ax!sH$!#F|E!#KkE!#L|E4".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzRewind.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law psegs addr zri iblocks.
Hypothesis Hlseek : lseek_cspec gops cstack_of addr env frame.
Hypothesis Hfree : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_lseek : 16 + cstack_of CLseek <= stack_of FGzrewind.
Hypothesis Hstk_free : 16 + cstack_of CFree <= stack_of FGzrewind.

Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM psegs c s (fun a s' ms' => implM psegs (k a) s' Q ms') ms -> implM psegs (gbind gops c k) s Q ms.
Proof.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma implM_evt : forall {A : Type} (c : M St A) s Q ms, evt psegs (fun ms' => implM psegs c s Q ms') ms ->
  implM psegs c s Q ms.
Proof. intros A c s Q ms H. unfold implM in *. apply impl_from_evt. exact H. Qed.

Lemma rw_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono psegs m m1 -> keeps psegs (fp_of addr O) m m1.
Proof.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps psegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

Lemma rw_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells psegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells psegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree psegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

Lemma rw_tail2_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail2_K addr dblocks iblocks g').
Proof.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

(** Keeping what a handle owns keeps its [tail2_K]; stated for a variable handle so the kernel never
    unfolds a concrete one. *)
Lemma rw_own_keeps : forall (g' : G) m m', keeps psegs (fp_of addr (owned (Some g'))) m m' ->
  keeps psegs (tail2_K addr dblocks iblocks g') m m'.
Proof.
  intros g' m m' H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [left; reflexivity| intros iv Hiv; right; exact Hiv].
Qed.

Lemma rw_own_keeps2 : forall (g g' : G) m m', g_self g' = g_self g ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
  keeps psegs (fp_of addr (owned (Some g))) m m' -> keeps psegs (tail2_K addr dblocks iblocks g') m m'.
Proof.
  intros g g' m m' Es Hinc H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [rewrite Es; left; reflexivity| intros iv Hiv; right; apply Hinc; exact Hiv].
Qed.

(** The state block's first 184 bytes (1.4: the 136-byte head and the z_stream's public part) lie in what the
    handle owns. *)
Lemma rw_own_sub : forall (g g' : G) lo sp, g_self g' = g_self g ->
  sub_fp [(addr (g_self g), addr (g_self g) + 184)] ((lo, sp) :: fp_of addr (owned (Some g'))).
Proof.
  intros g g' lo sp Es x [_ Hx]. unfold GzContracts.owned, gz_allocs, fp_of in Hx. cbn [map outside fst snd] in Hx.
  rewrite Es in Hx. destruct Hx as [Hx _]. cbn [outside]. split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Local Notation res_api := (res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The epilogue at 0x17450: ra and s0 back, the frame popped, the return. *)
Lemma rw_exit : forall (R : option G * Z -> St -> mem -> word -> Prop) (r : option G * Z) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  env c st1 m1 (owned (fst r)) (wz (bv_unsigned sp + -16)) tp lo -> frame c s st1 m m1 sp [] ->
  rw_cells psegs m1 (bv_unsigned sp + -16) [C8 s0o; C8 rao] ->
  R r st1 m1 a0 ->
  frm0 fc -> lo + 16 <= bv_unsigned sp ->
  evt psegs (gz_post psegs env frame rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r => owned (fst r)) R r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1765c) fc None m1 (seg_rom psegs)).
Proof.
  intros R r O0 rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 a0 a1 a2
         a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Henv1 Hfr1 FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
  replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv1.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs16; lia| rewrite Hs16; exact Ksfr]|].
  split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
Qed.

(** Stores inside the head and the z_stream's public part keep what the result must keep. *)
Lemma rw_k176 : forall (g g' : G) mA mB, g_self g' = g_self g ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 184)] mA mB -> wmono psegs mA mB ->
  keeps psegs (tail2_K addr dblocks iblocks g') mA mB.
Proof.
  intros g g' mA mB Es' Hinc Hdisj MUh WMh. apply (disj_all_keeps psegs _ _ mA mB MUh WMh). unfold disj_all, tail2_K.
  constructor.
  - cbn. rewrite Es'. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE in Hd. split; [lia| exact I].
Qed.

(** The handle gz_reset leaves of a reading handle [g]: [X] is g with x.have, past, eof, how, junk (-1), again and
    skip (with the ghost seek) reset and no message; then error, position and avail_in cleared. *)
Definition rw_res (X : G) : G := set_ain 0 (set_pos 0 (set_err Z_OK X)).

(** 1.4's gz_reset on a reading handle, before its gz_error ([GzOps.gz_reset]'s g3). *)
Definition rw_X (g : G) : G :=
  set_skip14 0 (set_again 0 (set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g)))))).

(** gz_reset's result when it frees the old message. *)
Definition rw_gS (g : G) : G := rw_res (set_msg None (rw_X g)).

(** pad0 after gz_reset's read stores: the outer runs kept, junk -1 and again 0 in the middle ones. *)
Definition rw_pad0 (pad0 : list byte) : list byte :=
  firstn 4 pad0 ++ le4 (wz (-1)) ++ le4 (wz 0) ++ firstn 4 (skipn 12 pad0).

(** A 4-byte run as one word cell (so a 4-byte store hits a cell of its width). *)
Lemma rw_cb4_c4 : forall m A cs k bs, nth_error cs k = Some (CB 4 bs) -> rw_cells psegs m A cs ->
  rw_cells psegs m A (list_repl cs k [C4 (le_bytes_to_word bs)]).
Proof.
  intros m A cs k bs Hk H. pose proof H as [[Hwf _] _].
  pose proof (cells_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  apply (rw_cells_repl m A cs k (CB 4 bs)); [exact Hk| cbn; tauto| | exact H].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. apply le4_le_bytes_to_word. exact L.
Qed.

Lemma rw_firstn4 : forall (g : G) pad0, (16 <= length pad0)%nat -> firstn 4 (pad0_14 g pad0) = firstn 4 pad0.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#$OAp%1p%2p%3p'2g0000p,3ptrp,2DSp,2ISO3g001>S10g001^g002AS11g002_S12Q!s%$g003DS13O1O1S14O1S15!s2%6O1S17g003iS18g004CS19Q!s%Og004bS1:!sw%;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1Ig005AS1JQ16f0O2O2S1KQ10Q16Q1Kg005aS1LQ!u0$6;S1M!s?$=g006ZS1N!vC3f4f1O5O3Q!sO'f1O3O3i201LpB1120f1Q18Q1IQ!tA$g007hS1OQ!v>%PO2O2g008HS1Q!sN':!s9%oS1Rg009KS1S!w3$5O1S1TO1S1Ug009iS1VO2S1Wg00:GS1Xg00:lS1Yg00;KS1ZQ!w=$;iS1[Q!sq$<IS1\!t1$Ug00<kS1]Q1ZQ1UO2S1^Q1:Q1VQ!s:&VO2O<f0O4Q1Wp-0Q1Og00=ES1_O1!vM$_O1g00>1S1`Q1Z!s3%OS1a!s3+mS1bg00?QS1c!s;'@<S1dg00@[S1eQ1eg00A;S1fg00A[S1gQ!sQ&Q1dQ!sG$Q!sB$B?S1hQ1Zg00BjS1i!u+,jg00CMS1kQ!s<&VO2O4g00D4S1lO7g00DTS1mQ1e!tO$E6!t17f2O6S1nO8g00EZ!sH,fO2S1og00F<f0f2Q1]g00FnS1pg00GNS1qO2Q1LQ!s6%nf0f2O2Q1qO3dg00HZ!t`%!y%$4S1ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__p1pB0124!wK$Wf1pB1000!yr$4f0!tL$7!z<+Q!z`65Q1P!za0Q1PO3O3f1O2i257__arith!tB$5i262L0!s2$6!tF$!|#%7!{&2I9S1sQ16f1f0O3S1tO!uo$!sS%!sP,Q!sK%3!sK%u!sK%!u#D9!s]&4f1O3S1v!u32vO3O3!|j7!s]&2!uV$S1w!t=%!|e+9Q1:O1O2Q1RQ1UQ1SQ13O1O2S1xQ1XQ1Y!wt$8Q!|<$Q!|7'Q1^!sa'!sY'!|1'!sg'!|6'x!|6%Q!|1/Q!|+&Q!|#&Q1b!z?7Q!{a9Q!{\$Q1jQ!{G,!tD+4Q1lO7Q!{B&Q1nO8Q1oQ1r!yu%!yi%!y`%!yX-x!yXV:!vx&5!vx&y!wX2y!ye'!yZ%!yTA!sr&6Q1tO3S1z!yP@8Q1uO3S1{!yQJ>!s^&9!y=$S1|!tx2|!yRB7Q1wO3S1}!yR2;!yM02Q!#;7&~O2S20!yUC;Q1~!yK'~!yF+20!yF~!yF,~!yA[20!yAV?!vg&:!y+$S2!#;c0Q21!yAV;Q1zO3S22!yA@=Q1{O3S23!yAJC!s^&>!y+$S24!tx24!yAB<Q1}O3S25!yA2<!yA-g00IYS26!yF'27O2S28!yFC<Q27!yF&27!yF,8!yF~!yF+!t?$!yFY8!yFVD!vl&?!y1$S29!wL29!yFV@Q22O3S2:!yF@BQ23O3S2;!yFJH!s^&C!y1$S2<!tx2<!yFBAQ25O3S2=!yF2=!#3a/4O1S2>O2S2?!y<C=Q2>!y<'>!y<,?!y<~!y<,>!y<\?!y<VI!vb&D!y#$S2@!wB2@!y<VEQ2:O3S2A!y<@GQ2;O3S2B!y<JM!s^&H!y#$S2C!tx2C!y<BFQ2=O3S2D!y<2>!y</26!#9z,2EO1S2FO2S2G!yIC>Q2F!yI'F!yI,G!yI~!yI,F!yI\G!yIVN!vo&I!y4$S2H!wO2H!yIVJQ2AO3S2I!yI@LQ2BO3S2J!yIJR!s^&M!y4$S2K!tx2K!yIBKQ2DO3S2L!yI2?!#@B1!#9},MO1S2NO2S2O!yIC?Q2N!yI'N!yI,O!yI~!yI,N!yI\O!yIVS!vo&N!y4$S2!#ML12P!yIVOQ2IO3S2Q!yI@QQ2JO3S2R!yIJW!s^&R!y4$S2S!tx2S!yIBPQ2LO3S2T!yI2@!#3l1!yI-UO1S2VO2S2W!yIC@Q2!#VE&2!#VE+2W!yI~!yI,V!yI\!#SbVX!vo&S!y4$S2X!wO2X!yIVTQ2QO3S2Y!yI@VQ2RO3S2Z!yIJ\!s^&W!y4$S2[!tx2[!yIBUQ2TO3S2\!yI2A!#3l/5O1S2]O2S2^!y<CAQ2]!y<']!y<,^!y<~!y<,]!y<\^!y<V]!vb&X!y#$S2_!wB2_!y<VYQ2YO3S2`!y<@[Q2ZO3S2a!y<Ja!s^&\!y#$S2b!tx2b!y<BZQ2\O3S2c!y<2B!#@M24!#3\$dO2S2e!yACBQ2d!yA'd!yA,e!yA~!yA,d!yA\e!yAVb!vg&]!y+$S2f!wG2f!yAV^Q2`O3S2g!yA@`Q2aO3S2h!yAJf!s^&a!y+$S2i!tx2i!yAB_Q2cO3S2j!yA2C!#@E2E!yA%kO2S2l!yACCQ2k!yA'k!yA,l!yA~!yA,k!yA\l!yAVg!vg&b!y+$S2m!wG2m!yAVcQ2gO3S2n!yA@eQ2hO3S2o!yAJk!s^&f!y+$S2p!tx2p!yABdQ2jO3S2q!yA2D!#@=2!yA&rO2S2s!yACDQ2r!yA'r!yA,s!yA~!yA,r!yA\s!yAVl!vg&g!y+$S2t!wG2t!yAVhQ2nO3S2u!yA@jQ2oO3S2v!yAJp!s^&k!y+$S2w!tx2w!yABiQ2qO3S2x!yA2E!#3\2M!yA%yO2S2z!yACEQ2y!yA'y!yA,z!yA~!yA,y!yA\z!yAVq!vg&l!y+$S2{!wG2{!yAVmQ2uO3S2|!yA@oQ2vO3S2}!yAJu!s^&p!y+$S2~!tx2~!yABnQ2xO3S30!yA2F!#3\2!yA%31O2S32!yACFQ3!#s#&3!#rz+32!yA~!yA+3!#ru[32!yAVv!vg&q!y+$S33!wG133!yAVrQ2|O3S34!yA@tQ2}O3S35!yAJz!s^&u!y+$S36!tx26!yABsQ30O3S37!yA2G!#3\2U!yA%8O2S39!yACGQ38!yA'8!yA,9!yA~!yA,8!yA\9!yAV{!vg&v!y+$S3:!wG2:!yAVwQ34O3S3;!yA@yQ35O!#rrIp+01@!s^&z!y+$S3!#lU13!#lUBxQ37!t>'!y>+H!#3Y2!y>&=O2S3>!y>CHQ3=!y>'=!y>,>!y>~!y>,=!y>\>!y>Up+01A!vg&{!y+$S3?!wG2?!yAV|Q3;!w[%g00J>g00J[!tJ7CO4g00KiO2Q1p!s%$!u$0g00M8S3@!s4$!u<+sQ16!yP1!#3s&!s-%!#@a+!s-%!#MO+!s-%!#Z8+!s-%!#g6+!s-%!#t#+!s-%!$$r,!s-$4f3O!s$BS3AO3S3BQ!u2&pQ17f0g00MUS3Cg00N^S3DQ11!$='$Q1TO1!z`%Eg00OD!vJ7EO4O2O1!v;/PRS3F!wn'AO3O3n010!s#$20001!tM&3CQ3DQ!t%$Q0!t%GQ!s|&E!s|&!s$'Q3BO3f0!|&$7!wX2f~!s-&y!s-&t!s-&o!s-&j!s-&e!s-&`!s-&[!s-&V!s-&Q!s-&L!s-&G!s-&B!s-&!t>'8!s-&3f2O3!s$D2S3GQ3Gi271bn0112701020101i283b1!{>%8!|AI!y0'}!s-&x!s-&s!s-&n!s-&i!s-&d!s-&_!s-&Z!s-&U!s-&P!s-&K!s-&F!s-&!}Q'<!s-&7!s-&2!$@C$!s$?S3!#q713HO3O3e!}o%i294pad0!s4$9i2:3b14!s3$:f1f0O2i2;1ln10112;!vG%2112712;f0O!$;#$!sc+<3b1!#46$<!sc%!s^J=3b12!s3$=!s^P>3b1!s9%>!s^P?3b1!s3%?!s^P@2b9!s2$@!s]PA2b8!s2$A!s]PB2b7!s2$B!s]PC2b!#7;$C!s]PD2b5!s2$D!s]PE2b!yE%E!s]PF2b!y?%F!s]PG2b!y>%G!s]PH2b!s8%H!s]PI2b!s2%I!s]N!s+$7!t6PJ1g!s1$Jo").
Qed.

Lemma rw_run4 : forall (g : G) pad0, (16 <= length pad0)%nat ->
  firstn 4 (skipn 12 (pad0_14 g pad0)) = firstn 4 (skipn 12 pad0).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#$Wmp%1p%2p%3p'2g0000p,3ptrp,2DSp,2ISO3g001>S10g001^g002AS11g002_S12Q!s%$g003DS13O1O1S14O1S15!s2%6O1S17g003iS18g004CS19Q!s%Og004bS1:!sw%;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1Ig005AS1JQ16f0O2O2S1KQ10Q16Q1Kg005aS1LQ!u0$6;S1M!s?$=g00PRS1N!s4$Eg006ZS1O!vQ3f4f1O5O3O3Q!s_'Q!sZ'f1O3O3O3i201LpB1120f1Q18Q1IQ!t\$g007hS1PQ!vY%QO2O2g008HS1R!sN':!s9%oS1Sg009KS1T!wN$5O1S1UO1S1Vg009iS1WO2S1Xg00:GS1Yg00:lS1Zg00;KS1[Q!wX$;iS1\Q!sq$<IS1]!t1$Vg00<kS1^Q1[Q1VO2S1_Q1:Q1WQ!s:&WO2O<f0O4Q1Xp-0Q1Pg00=ES1`O1!vh$`O1g00>1S1aQ1[!s3%OS1b!s3+mS1cg00?QS1d!s;'@<S1eg00@[S1fQ1fg00A;S1gg00A[S1hQ!sQ&Q1eQ!sG$Q!sB$B?S1iQ1[g00BjS1j!u+,kg00CMS1lQ!s<&WO2O4g00D4S1mO7g00DTS1nQ1f!tO$E6!t17f2O6S1oO8g00EZ!sH,gO2S1pg00F<f0f2Q!|/$FnS1qg00GNS1rO2Q1LQ!s6%nf0f2O2Q1rO3dg00HZ!t`%!y'$4S1si214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__p1pB0124!wK$Xf1pB1000!yr$4f0!tL$7!zG5Q!zv65Q1Q!zw;Q1Q!zx%f1O2i257__arith!tX$5i262L0!s2$6!t\$!|X%7!{@2I9S1tQ16f1f0O3S1uO!v,$!sS%!sP,Q!sK%3!sK%v!sK%!u=M9!sf&4f1O3S1w!uI=w!uI%!}>7!sj&2!un$S1x!tS%!}9+9Q1:O1O2Q1SQ1VQ1TQ13O1O2S1yQ1YQ1!xH%8Q!|h$Q!|c'Q1_!sa'!sY'!|]'!sg'!|b'y!|b%Q!|]/Q!|X&Q!|S&Q1c!zk7Q!|59Q!|0$Q1kQ!{s,!tD+4Q1mO7Q!{n&Q1oO8Q1pQ1s!zI%!z=%!z4%!z+-y!z+_:!w%&5!w%&z!wn=z!z9,!z-%!z$A!t#&6Q1uO3S1{!y|@8Q1vO3S1|!y}S>!sg&9!y^$S1}!u6=}!y~D7Q1xO3S1~!y~2;!yy02!wu%1S20O2S21!z%C;Q20!yw&20!yr+21!yr~!yr+!t?$!ymX21!ym_?!vp&:!yM$S22!w]<22!ymX;Q1{O3S23!ym@=Q1|O3S24!ymSC!sg&>!yM$S25!u6=5!ymD<Q1~O3S26!ym2<!ym-g00IYS27!yr+8O2S29!yrC<Q28!yr'8!yr,9!yr~!yr,8!yr\9!yr_D!vu&?!yR$S2:!wb=:!yrX@Q23O3S2;!yr@BQ24O3S2<!yrSH!sg&C!yR$S2=!u6==!yrDAQ26O3S2>!yr2=!#4a/4O1S2?O2S2@!yhC=Q2?!yh'?!yh,@!yh~!yh,?!yh\@!yh_I!vk&D!yH$S2A!wX=A!yhXEQ2;O3S2B!yh@GQ2<O3S2C!yhSM!sg&H!yH$S2D!u6=D!yhDFQ2>O3S2E!yh2>!yh/27!#;N-FO1S2GO2S2H!yuC>Q2G!yu'G!yu,H!yu~!yu,G!yu\H!yu_N!vx&I!yU$S2I!we=I!yuXJQ2BO3S2J!yu@LQ2CO3S2K!yuSR!sg&M!yU$S2L!u6=L!yuDKQ2EO3S2M!yu2?!#BB1!#;Q,NO1S2OO2S2P!yuC?Q2O!yu'O!yu,P!yu~!yu,O!yu\P!yu_S!vx&N!yU$S2!#PL<2Q!yuXOQ2JO3S2R!yu@QQ2KO3S2S!yuSW!sg&R!yU$S2T!u6=T!yuDPQ2MO3S2U!yu2@!#4l1!yu-VO1S2WO2S2X!yuC@Q2!#Yq&2!#Yq+2X!yu~!yu,W!yu\!#W6_X!vx&S!yU$S2Y!we=Y!yuXTQ2RO3S2Z!yu@VQ2SO3S2[!yuS\!sg&W!yU$S2\!u6=\!yuDUQ2UO3S2]!yu2A!#4l/5O1S2^O2S2_!yhCAQ2^!yh'^!yh,_!yh~!yh,^!yh\_!yh_]!vk&X!yH$S2`!wX=`!yhXYQ2ZO3S2a!yh@[Q2[O3S2b!yhSa!sg&\!yH$S2c!u6=c!yhDZQ2]O3S2d!yh2B!#BM24!#4\$eO2S2f!ymCBQ2e!ym'e!ym,f!ym~!ym,e!ym\f!ym_b!vp&]!yM$S2g!w]=g!ymX^Q2aO3S2h!ym@`Q2bO3S2i!ymSf!sg&a!yM$S2j!u6=j!ymD_Q2dO3S2k!ym2C!#BE2F!ym%lO2S2m!ymCCQ2l!ym'l!ym,m!ym~!ym,l!ym\m!ym_g!vp&b!yM$S2n!w]=n!ymXcQ2hO3S2o!ym@eQ2iO3S2p!ymSk!sg&f!yM$S2q!u6=q!ymDdQ2kO3S2r!ym2D!#B=2!ym&sO2S2t!ymCDQ2s!ym's!ym,t!ym~!ym,s!ym\t!ym_l!vp&g!yM$S2u!w]=u!ymXhQ2oO3S2v!ym@jQ2pO3S2w!ymSp!sg&k!yM$S2x!u6=x!ymDiQ2rO3S2y!ym2E!#4\2N!ym%zO2S2{!ymCEQ2z!ym'z!ym,{!ym~!ym,z!ym\{!ym_q!vp&l!yM$S2|!w]=|!ymXmQ2vO3S2}!ym@oQ2wO3S2~!ymSu!sg&p!yM$S30!u6<30!ymDnQ2yO3S31!ym2F!#4\2!ym%32O2S33!ymCFQ32!ym&32!ym+33!ym~!ym+!t?$!ymX33!ym_v!vp&q!yM$S34!w]=4!ymXrQ2}O3S35!ym@tQ2~O3S36!ymSz!sg&u!yM$S37!u6=7!ymDsQ31O3S38!ym2G!#4\2V!ym%9O2S3:!ymCGQ39!ym'9!ym,:!ym~!ym,9!ym\:!ym_{!vp&v!yM$S3;!w]=;!ymXwQ35O3S3<!ym@yQ36O3!yjRp+01@!sg&z!yM$S3!#r%<3!#r%DxQ38!tT'!yj+H!#4Y2!yj&>O2S3?!yjCHQ3>!yj'>!yj,?!yj~!yj,>!yj\?!yj^p+01A!vp&{!yM$S3@!w]=@!ymX|Q3<!wq%g00J>g00J[!tW7CO4g00KiO2Q1q!s%$!u>9g00M8S3A!s4$!sC+tQ16!y|1!#4s&!s-%!#Ba+!s-%!#PO+!s-%!#^8+!s-%!#l6+!s-%!#z#+!s-%!$/r,!s-$4f!v:$!s$?S3BO3Q!u/&qQ17f0g00MUS3Cg00N^S3DQ11!$E6$Q1UO1!z|%Eg00OD!vP7EO4O2O1!vA4=Q3BO3O3n010!s#$20001!tH&3CQ3DQ!s|$Q0!s|OE!s|&S3F!uJ,Q3FO3f!$1%$!z28!v;$~!s-&y!s-&t!s-&o!s-&j!s-&e!s-&`!s-&[!s-&V!s-&Q!s-&L!s-&G!s-&B!s-&!xv&f8!s-&3f2O3!s$F2S3GQ3Gi271bn0112701020101i283b1!{O%8!|hR!yA'}!s-&x!s-&s!s-&n!s-&i!s-&d!s-&_!s-&Z!s-&U!s-&P!s-&K!s-&F!s-&!}x'<!s-&7!s-&2!$HI&!s$=S3H!~M=H!sJ%e!~>%i294pad0!s4$9i2:3b14!s3$:f1f0O2i2;1ln10112;!v]%2112712;f0O!$C8$!sc+<3b1!#4s$<!sc%!s^J=3b12!s3$=!s^P>3b1!s9%>!s^P?3b1!s3%?!s^P@2b9!s2$@!s]PA2b8!s2$A!s]PB2b7!s2$B!s]PC2b!#7b$C!s]PD2b5!s2$D!s]PE2b!yE%E!s]PF2b!y?%F!s]PG2b!y>%G!s]PH2b!s8%H!s]PI2b!s2%I!s]N!s+$7!t6PJ1g!s1$Jo").
Qed.

(** The head after gz_reset's read stores, as [gz_head] lays it for a reading result [g'] with junk -1 and again 0
    ([rw_pad0]); the word cells at 68 / 76 are those runs. *)
Lemma rw_head14 : forall m A (g g' : G) have nxt pos mode fd path size want inp outp direct how start eof past
                          level strategy rst skip seek err msg pad0 pad1,
  (16 <= length pad0)%nat -> g_mode g' = GZ_READ -> g_junk g' = -1 -> g_again g' = 0 ->
  rw_cells psegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd);
     C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); C4 (wz (-1)); C4 (wz how);
     C4 (wz 0); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy); C4 (wz rst); CB 4 pad1;
     C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz msg)] ->
  rw_cells psegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        rst skip seek err msg (pad0_14 g' (rw_pad0 pad0)) pad1).
Proof.
  intros m A g g' have nxt pos mode fd path size want inp outp direct how start eof past level strategy rst skip seek
         err msg pad0 pad1 L Hm Hj Ha H.
  rewrite (rw_firstn4 g pad0 L), (rw_run4 g pad0 L) in H.
  apply (go_c4_cb _ _ _ 12 (wz (-1))) in H; [| reflexivity]. cbn [list_repl app] in H.
  apply (go_c4_cb _ _ _ 14 (wz 0)) in H; [| reflexivity]. cbn [list_repl app] in H.
  assert (LA : length (firstn 4 pad0) = 4%nat) by (rewrite length_firstn; lia).
  assert (LD : length (firstn 4 (skipn 12 pad0)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (pad0_14_4444 g' (firstn 4 pad0) (le4 (wz (-1))) (le4 (wz 0)) (firstn 4 (skipn 12 pad0)) LA eq_refl
              eq_refl LD) as (E1 & E2 & E3 & E4).
  unfold gz_head, rw_pad0. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl, Hj, Ha. exact H.
Qed.

Section RwX.
Variables (g X : G).
Hypotheses (Es : g_self X = g_self g) (Ehv : x_have (g_x X) = 0) (Enx : x_next (g_x X) = x_next (g_x g))
  (Emd : g_mode X = g_mode g) (Efd : g_fd X = g_fd g) (Ep : g_path X = g_path g) (Esz : g_size X = g_size g)
  (Ew : g_want X = g_want g) (Ein : g_in X = g_in g) (Eout : g_out X = g_out g) (Edr : g_direct X = g_direct g)
  (Ehow : g_how X = LOOK) (Est : g_start X = g_start g) (Eeof : g_eof X = 0) (Epast : g_past X = 0)
  (Elv : g_level X = g_level g) (Estr : g_strategy X = g_strategy g) (Ers : g_reset X = g_reset g)
  (Esk : g_skip X = 0) (Esk2 : g_seek X = 0) (Estrm : g_strm X = g_strm g) (Emsg : g_msg X = None)
  (Ejk : g_junk X = -1) (Eag : g_again X = 0) (Er : g_mode g = GZ_READ).

Lemma rw_ok : gz_ok g -> gz_ok (rw_res X).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#&Tfp%1p%2p%3p%4p%5p%6p%7p'2g00R?S10p,3ptrp,2DSp,2ISp,1gO4S11f0Q!s'&g00SQS12Q12g008oS13g009iS14g00SlS15g00U:S16!st;7O1S18O2g00VES19Q18g00VaS1:g009KS1;g002_S1<g003DS1=O1O1S1>Q!s@$IYS1?Q!s%,!sD$!sH%@O1S1AO2S1BO2O2S1CQ!ty$Q13Q!to$W>S1DQ!tQ%EO2S1F!sA$Eg00XLS1GQ1>g00XiS1H!u5;IO2S1JO2S1KO2S1L!t0+g00Z7S1Mg00ZTS1NO1g00[hS1O!t?&PO!tW%PQ1N!tm%Q!ve%]5S1Rg00J[S1S!tF;TO1S1U!t9$Rg00^HS1V!sR;WO1S1X!ur/Q!u-%YQ19Q1IQ1BO2S1ZO2S1[!sM-;Q1<!s%'!w;&\O1S1]O1S1^g00_TS1_!tD;`O2S1a!so$`!sr1!s%5?Q!ws%b!x''!s$/S1cO2S1dO2S1e!uh+`bS1f!tJ;gO1S1h!sR+b2S1i!sR;jO1S1k!y02c?S1l!sX;mO2S1n!vZ$mQ1:Q!zI$Q1bO1S1oO2S1pO2S1qO2S1r!tR+dNS1s!sx;tO1S1u!sR+e[S1v!sR;wO1S1x!sR+fiS1y!sR;zO1S1{!sR+h8S1|!sR;}O1S1~!sR+iJS2!~a;21O1S22!vR2jYS23!sX;4O2Q19Q24Q1p!{T$25!{T%5aS26g00;KS27g00kgS28!sl9g00FnS29Q!sO$J>S2:!sw$!t&$4!wJ$=O1n010!s#$20000O3S2;!uK+m5S2<!tq;=O1S2>!uK2nBS2?!sR,g00oOS2@!sj;AO3S2B!ub&B!y3-!{N%]O1S2CO1S2DO1S2EO2S2F!v,%G!tG110]S2H!t/,Q!t%%IO2S2JQ13Q2IQ1JO2S2KO2S2!#3~'!sg,1kS2M!sg4NO2S2O!tm$NQ2FO2S2PO2S2Qg0139S2RQ26Q27Q1Tg00KiS2SO3S2TO1S2U!tE$N!tE&VpB1000S2WO2S2XQ12Q!sc,IQ14O3O1S2Y!s9%g013RS2Z!s1%4^S2[!va%g015lS2\!vo;]O2O2Q1GQ!xe$Q2:Q1TQ2SO2S2^!x`'Q1>!xc1S2_!#58$2`O3!tv'a!z-$17!ys:!u1&!tq$Q!tl-8GS2b!tl;c!tl2^!x]'!zF4S2d!ta&eO3S2f!td'g!td%9TS2h!si$7!x2$9Q14f0!y^$f0!#6</2D!#5p'2O2i201cpB0120S2ig01:5S2j!u3'01>S2kQ27O1g01:RS2!#5&:2mO3S2nO3S2o!tO&!v$&nO2Q!zg%p!|R%Q0S2q!sm;rO1S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<Q!#@C4g01;`p,1XO1O4S3=f0Q1CQ3<!u[$LQ3;Q!s:%!s1$12Q1QQ3:!s:&!s1$12Q1UQ39!s:&!s1$12Q1XQ38!s:&!s1$12Q1[Q37!s:&!s1$12Q1eQ36!s:&!s1$12Q1hQ35!s:&!s1$12Q1kQ34!s:&!s1$12Q1rQ33!s:&!s1$12Q1uQ32!s:&!s1$12Q1xQ31!s:&!s1$12Q1{Q30!s:&!s1$12Q1~Q2~!s:&!s1$12Q22Q2}!s:%!s1%12Q25Q2|!s:&!s1$12Q2;Q2{!s:&!s1$12Q2>Q2z!s:&!s1$12Q2GQ2y!s:&!s1$12Q2LQ2x!s:&!s1$12Q2XQ2w!s:&!s1$12Q2aQ2v!s:&!s1$12Q2gQ2u!s:&!s1$12Q2oQ2t!s:&!s1$12Q2pQ2s!s:&pQ2sg01=;S3>!|_$4!|e'!#5t%f!y|$?!|k&BO2S3@O2S3A!sK/Q1DQ!#F57XO4S3BO1S3C!#CI$3CQ1G!~X$H!sU;DO2S3E!#34$!t1+MQ1NO1!#:^%!tA%!#D8$3F!sI$RQ!#D-7!sw$GO1!sJ'V!sJ;HO1S3I!uJ03D!#::$3DQ!#G;%3J!sG-^Q!#CV7!st$K!uc&KQ1c!s`%L!tP'f!sZ;MO1S3N!sM'i!sM;OO1S3P!wC1l!sS;Q!u8&Q!#?0&3R!t/'s!sZ;SO1S3T!sM'v!sM;UO1S3V!sM'y!sM;WO1S3X!sM'|!sM;YO1S3Z!sM&!#B&7!sM$[O1S3\!us0!#A}7!sS$]!us&]!us+^Q12!#:Z&8!s];_!#<,+3]!#AgC3`!u'%g01=YS3a!z%&!wa+4O2S3b!#:C$!#?&$3cO2S3d!u;1!#@L/@!ti;eO3S3fO2S3g!yu$fQ!|6%S3h!su'!sx+!#@]-!s_%i!v-&iQ!#A~%3j!#?m+3GQ2SO3S3kO1!t&$i!t&$S3l!#<l$!}C%!sU,D!#@D&3m!#>L7Q!#@57!u<$n!tK%o!#@8/!tN%2S3p!#@8;!}G$!#@2&!uc&3mg01>eS3qQ3k!tj'M!tj$S3rO2O2!tl:b!tl;s!tl%t!tl,3p!#@8;!ta4!#@#%iQ!#??&Q!#?:%Q2!}[<uO3S3vO!#:Q$!#?2&3v!#?2%!{w$q!sb;wO1S3x!u%%yO2!s$KS3zO2O2i211zpB0121Q!#8M%E!#8M+!zu+!#8D${O2S3|!sB'?Q13f0!z>&Q!su%!sp1T!sp&!sZ+!#V0&!zs+}!sE$!#7f%f0!|I%!#7'$!#6h$!#64$!#5k$!#5J$!#4n$!#4M$!#4+$!#3c$!#3B$!~y%!~E%!}O'Q!}J'!}%%!|8+!{c-f0!{b&~O1Q!{W1!{D+!zm1f1!zl%40!zlRQ3qQ3~Q!zY0!z&/40!z&J!x\OO!wb4W!wb0!wO0!#Xv%!wU+!wO~!wO,U!w=-S4!sL%!w@2_!uv0S4!#5E&!vr%2T!vr$S43!vu3d!s^24!vY]g01??!~51O2S45Q2mQ45!t[$!vn;!v:%!vj~12Q!vV%!v7%44Q!#4<>f0O3S46!#3z146!#3z&!#3Y$!s$Qi221p!vJ$2!y}'I!~a<1GQ1>f!x\$7O!#Cp%!vO6AQ!vOy12Q!#<1'!tO,1!zK'!#;F$!tr%!xQ$8O2!#;M6f0!#9`$49O1S4:!zo2f1!~_44:Q!z`6!sO3!#Pe$2p!wM&S4;O2!s$O!~J1`!wK1!vk%!w14!#cS/^!w`%<!#82$1cO2S4=!wk&!wM{1JO!ub$!#\C&!wP0J!wF,S4?Q12Q!#X{&Q3oQ!#W`+!sb&2Y!w,$S4@!w0,2e!sK+4;O2S4AO2!s$M!~b0_S4B!|^%O1Q2]Q!s4-!w-KeQ!vjs!vW%!v;2!#A+0!y~$2S4C!vP/!u~Qi231g!v'$3Q3>!up/2c!u~~!u~[a!s2$!xt'4C!xt3!s$O!ul,27Q1g!|dO!#kP%!#<B'!u`{!xi%!#;U$49O2O2Q!#^|&Q!#3K^g01@nS4D!ujU!#mn%!up+!uj~2T!xU&1g!#Kb$!uu/S4E!ux&S4F!uY'S4G!s,%HO2S4IO2S4JO2S4KO2S4LO2S4M!v8CQ1m!v3\Q4D!uQ%1!#Gv$9f0Q1pO2S4NO2S4OQ!tMG4!tMf!#q/%!wk$4L!tB7!tD~Q14!s7&!tO&K!tO9!tQ3z!tQx!t\4J!t\;!t^3}!t^~12Q!#tH&!td%I!td=!tf221!tf~!tf,~!tl/H!tl?!ya~!ya-!tn8!#w+$4OQ!#[L'!#[3,!#CR$!#[2>Q!#35$!uS~!uSe1!#Te-pO2S4PO2S4QQ!ui'f0!#r|,!#x^AS4R!ulSg01B:!#WM+O2S4SQ2AQ4SQ!xR~!xR5!ug,Q14Q4RO3S4!#cZ&!#EZ3!#_j4!#M6$U!#fD$4U!#Es%!sU'!#_J6!sX%V!#_I$4V!#_I%!#FA%!sO01O3!#FO/Q!#:/+!s$E!#?k0!|J~!|J:!vv$!vh:!#|G$!#z}%!#BX$E!s2$!#L=&!~~%!u[E!s$3!yt%g01CJS4W!ud01!#m4'!#~|-@O1S4XO1S4YO2S4ZO1S4[!{R$S4\!x'&4ZO2S4]O2S4^!sp1BO1S4_Q1TO2S4`!|[$T!#^B$4aO2S4b!sU,4_Q1WO2S4c!sM$W!sM&dO2S4!w6%!wB/!sY+gO2S4f!sY$g!sY&!s9$h!sM1!t~$iQ3{O2S4j!s?$!wt$!s2%!s8&!sT+zO2S4k!s{$z!s{&lO2S4m!sM1}O2S4!$0_$}!sM&oO2S4p!sM021O2S4qQ19Q21!sM&rO2S4sQ!xu2!tU%!xpJ4jO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4!u>$!ui$|O2S4!t~$~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2Q4WQ3bQ3{g01Ce!|C$3g01DS!s1+EHO3Q14O4S5<g00<kS5=g01EmS5>g01FSO2S5?O4Q4WQ1LQ5;!s/$FQ1Kg01G9S5@!z=$oO2S5A!#6~&>O2S5B!z-&1oO2Q4P!#Ee%5C!s/'D!sF'!sT$Eg01GaS5Fg01H=S5!#v%$of1O3pB0000i242Ha!{x$4S5HQ5EQ5F!si'p!#3\&pB1!sF$IQ!tg%2EO2S5JQ!t\+!#[+$c!tS'K!s/'L!sw&!tG%2E!tG,!tA'M!tA02F!tA3N!tA&!}1$5O!tA,4Y!#5s$!}2&!t@'!v0+Q!tI04Y!tI5R!sH&4]!tA1S!tA&1AO2S5T!tA,1AO2Q3{!t0'U!s/'V!t901A!t95W!vw1B!u\3Xf1Q5=Q!y3$Ha!x-'O2Q5BeS5YO1S5ZQ5Uf4Q!s3%[Q5Pf7!s3&\Q5Kf:!s3&]Q5Cp-0!$6f$7hS5^g00=ES5_O1Q2kQ5_O1g01IBS5`Q27f!{g$ag00>OS5b!$--%0>mS5cg00?QS5d!s;'@<S5eg00@[S5fQ5fg00A;S5gg01I`S5hQ!sQ&Q5eQ!sG$Q5gg00A[S5i!sB:B?S5j!tz%BjS5k!#9}$O2S5lg00CMS5mg01JDS5n!sA$=O2S5oO4g00D4S5pO7S5qg00E6S5r!t27f3O6S5sO7g00DTS5tQ5fO1Q5qO8g00EZ!sZ,gO2S5ug00F<f0f2Q5=Q29g00GNS5v!#_J%!s6$nf0f!wa$vO3dg00HZ!u+%f1O3O4S5wi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yB$8i294__p!s4%9S5x!x;%Q12Q3?f1!#?%$!t;$!yY/8!s+$9S5yf0Q1KQ1Ep+01[O3i2:7__arith!t<$:i2;7__sat10!s7$;i2<6!s7$8!s6$<i2=!s6%6!s6$=i2>!s6%4!s6$>i2?!s6%3!s6$?!s<'@!s<%5!s6$@!sb'A!s<%7!s6$A!t0'B!s<%9!s6$B!tV%Q5AQ5DQ5HQ5IQ5JQ5LQ5MQ5NQ5OQ5QQ5RQ5SQ5TQ5VQ5WQ5XQ!{x$Q!{q$Q!{j$Q!{c-Q27Q5^Q!{\2JgS5z!sA$!{b$2O2S5{f!{W$1S5|!#kI$4Q!{n&Q5c!yi7Q!{P9Q!z?:4O6S5}Q!{i9Q!{d$Q5oQ!{O$KE!s4$!{m%>O2S5~Q!{`&!$I>%2O3O4Q!{_$60O7Q!{7'60O8Q5uQ5w!z4%!z$%!yw%!yo'C4__x!#A4$C!yu&61!vM,12f2!#ex$48O2!z#$f1!#i+%!#An%!z-2C!z4&62f0Q1FQ1I!z7+!yC%:!xI%!xe%!y%%!yE%!yQ/!yG/!y=/!y3/!#;p$4^Q5:!s/$\Q4]!yG1!y;/!yS/!yG8K!yG$P!yG%!y>3Q!xw&!xu,!x%>g01KhS63!s1%LKS64!x1$~g002AS65Q4XO1O3S66O2Q5mQ5l!x-&!wt;Q4\f0!v\q!vH~!vHMQ5lQ5mQ66!uvD]!uvs!yT&bQ59!s/$`Q4a!#3uq!v84a!#3LZ!va?!y~$Q!yy'Q65Q1@!yt%7O2S68!yw$o!#3#'9Q5s!#3&-9!#3&B!~t':!#9k+13Q4_f0O2!#9r&4_!#9r96;f0Q4aQ1Tp+01SO3!x3q!ww~!wwas!#8&Bg01LnS6<Q67!wa+=!w^/=!w^K>!w^+f1Q3@O2Q19f1!#D~2!wW+?f0Q4`!wW{!|d&eQ58!s/$cQ4d!wkkQ6:Q!yf%dQ1Wp+01O!yf~!yf`Q6>Q!w0%c!ty{!#P6%[Q57!s/$YQ1Z!u5l5xQ!#Dd$ZQ1Ip+01K!w0~!w0i1Y!ty{!w0&eQ56!s/$aQ1d!#8x~!#8x{!#Dr%^!#?[%!#8b+@!#8b1@!#4&H!#8_+4<!#KL'^!#8X8f0Q1dQ1`p+01G!#8U~!#8U~!#8Ut!wO$!w]%cO2!wW+A!wT/A!wTRf1Q!$/p$3f1!s}$!wT9a!wT{!#8R%hQ55!s/$fQ4g!#8RtgQ1gp+01C!#8R~!#8Rhf!ty{!w0&jQ5!s/%iQ3{!#8Rl!#IN^!#EM%!#LFDi!#LFt?O4S6BQ4WQ1rQ53!s/$nQ1q!#;dtqQ1mfz!#4|~!#4|~!#4|u6<!#KO0bO1!#WB,C!#5+-C!#5+UN!#F['p!#5+:n!wYx!|w,2Q!yq%4jQ51!s2'mQ50!s/$kQ4l!#5AtlQ1zfn!#5>~!#5>hk!tvx!wB&pQ4~!s/$nQ4o!w&uoQ1}fj!w&~!w&jn!tvx!w&&sQ4}!s/$qQ4r!w&urQ21ff!w&~!w&jq!tvx!w&&QQ4|Q!#xz$4PQ5<Q!#xA&4TQ4{Q5=Q27Q4R!#yG$4jQ4z!#3l%3dQ4y!s`&3c!s`/2LQ4x!s/$JQ2K!#;,s2KQ2IfR!w~~!w~b1Q62f0Q2JQ1I!ty%!#h8w2XQ4w!s/$QQ2W!s/$OQ2P!#=Em!s%eQ!#k}$!#>56!#oJ$!#CK$f!s6+!s+5`Q27f3O2f3!sT'O4f2!s2-3!s29O4S6D!#p5p5O6S6E!s[R6O6S6F!s[R7O6S6G!s[R8O6S6H!s[R9O6S6I!s[R:O6S6J!s[R;O6S6K!s[R<O6S6L!s[R=O6S6M!s[R>O6S6N!s[R?O6S6O!s[R@O6S6P!s[RAO6S6Q!s[RBO6S6R!s[RCO6S6S!s[RDO6S6T!s[REO6S6U!s[RFO6S6V!s[RGO6S6W!s[RHO6S6X!s[<!s=Qq!t4;IO6S6YO7!sF;JO6S6Z!sF=KO6S6[O7!s$K!#La'!#5i:!#Mj?!#~#$?Q1\O1O2g01MUS6\!s>,2CO1O2S6]!#M|'^Q!$-O-!#M|GCi2D4__x3!s4$D!#N8$i2E4__p!#~Z$Ei2F4__p!sH%Fi2G4__p4!s4$Gi2H4__p5!s4$Hi2I4__p6!s4$Ii2J4__p!t<%Ji2K4__p!tD%Ki2L4__p9!s4$Li2M5__p1!$56$Mi2N!s5$!$-s$Ni2O!s5$!t]%Oi2P!s5$!t^%Pi2Q!s5$!t_%Qi2R!s5$!t`%Ri2S!s5$!ta%Si2T!s5$!tb%Ti2U!s5$!tc%Ui2V!s5$!td%Vi2W5__p2!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Z!#=VU!s%5!#=h+12f3Q12f4Q12f5Q12f6Q12f!s?$8Q12f9Q12f:Q12f;Q12f<Q12f=Q12f>Q12f?Q12f@Q12fAQ12fBQ12fCQ12fDQ12fEQ12fF!$B>&2Q3?fGO2fHO2f!$Tw?!s$1!$N~%2f3O3S6_!$3]%!$+U-!$+[6D!#Tm$!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!$DF;!$EN+r!$>c$2r!%62%!s$'S6`Q2WQ2PQ2LQ!%I7%!sX%=!sX&=!%6d&6aQ2;Q25Q4sQ4pQ!$G#%!$F|$w!$?j%w!sS+b!sD-t!sD&t!sD+c!$M7&!sG%j!sG&j!sG+dQ4hQ1eQ1[Q4eQ4!st+[Q!%Vs,4Z!sS%eQ1LQ1CQ2SQ1TQ2Np+01dp,2ErOL!#G|p!#G_~!#G_m!#FS[!#F8<!#Eu<!#EZ<!#E?<!#D|<!#Da<!#DF<!#D'<!#Ch<!#CM<!#C2<!#Bo<!#BT<!#B9<!#Av<!#A[<!#A@<!#@}<!#@b<!#@Gj6Y!#e<R2D!#e</fO7Q6ZO7Q!#@3n!#?<,6f!#?<J!s+$!#?4%!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#<~~!#<~~2Q12fG!$q2$!$`A$!#=,S6_Q19f2!$Ri0!#<y~!#<yh!#<>%O!#<>%!#;{46bQ!#;E$!#;&4!#:g~!#:g1O4Q2U!#qlq27g00I9Q5_g01N<g01Nh!$D>$OQS6g!sF%4Cg004bS6h!#J;%P:!sJ%Pc!s-%QD!$IX%Q!sY$Q6hO2O3O3g01QbO2!#;2&O3!#[m2!#[s/2!s6'a!#[N-!#[\$!#\4:{!#[y/!s2F!$M9Cg01RN!#5o8!#MXE!%mk$<!%rn+2Q6\Q!#MM,iO6!#5[Ci!sH,}!#5[O9!#3?,!$oH$f1!wL$S!}E&!s=&1f2O3f4!}Y@!~e$V!{=%f=!{7%5!{7q!$\V$!#c|%aQ4vf=Q4WQ4EQ4uf9!s<$oQ4tf5!s1$pQ4jf1Q6BO4!s$SQ!$m/~!$m/r!t%$!#6kD!s$3eQ3wp,3EagO6Q3ep,5EstrmO6Q3_p,4Esk2O6Q3]p,3EskO6Q3[p,3ErsO6Q3Y!sH$trO6Q3Wp,3ElvO6Q3Up,5EpastO6Q3Sp,4EeofO6Q3Q!sl$!s=$Op,4EhowO6Q3Mp,3Ed!sl$sp,4Eou!sI$np,3EinO6Q3Kp,2E!sR$D!si$zO6Q3up,2EpO6Q3Hp,3EfdO6Q3Gp,3Em!s1$Cp,3EnxO6Q15Q3BO1p,3EhvO!%c\$!$\D%Q15!%^v5g01SOS6j!s>6T]S6k!s>3Q!sQ5Q!sL5g01U!sa53ap,1XO5S6lO4g01W:!tb9Q6lO4S6mO1Q1DQ!s-%4O3!%_\5!sP$!%_P5!s>%!%Re4!sV&H!s>:_!sn:\!s>:b!sn:f!s>8g00ODS6n!s[:i!t3:q!sV:!uS;s!s>:v!s>:y!s>:|!t^:0!s>:3!s>:8!s>:<!vC:1XGS6o!s[:@!s>8OKS6pO4!ya8!s>$S!s>:V!s>9!yO7p!yO:p!yO:p!yO:p!yO:p!yO:pO4Q!yJ7p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:!v>$o!s>8g01YT!s:,g01Zd!sI-!yc7pO4S6qO!%'k3Q!s;$!%co/6qO3g01\1!s:2O7OKS6rO4S6sO1S6!#[o%6!#[o&!#7:0DQ!sL%u!#[G$6u!%nq;Q!sz%vO2S6wO!%np8O!st&x!st&x!%nx%!#<Y%!{n7!s{$y!#=M+V!sI8!sF&!u,'6v!uK&v!uK5!%nj6!t5&z!te&z!%ni%!tB'f!sV:{!te,i!teG!{F7!so$|!t}&|!%ke%!s|'s!s|?!%nP6!sF2y!sFB|!sFA!{~7!uL5!|47!uL$}!uL&}!uL-!%NJ%8!sY8!%75+6}!%9xC!tq&<!tqH!&0Y,!|f8!t~$~O3S7!&%s$Q7!#SJ&!sn1!}%0!sV$!$QF%71Q!{\1!sY+M!sY42!t1&2!%5p'!%ma&6y!%eT$73O1!s|$2!s|$!#IX$!v_&!sR+vQ!%n5%7!&,[8!#8,7rO4!tt%!%n-,!tD%2S75!%f@<6v!%Z_374Q3qQ73!t^'{Q!%K1+!t]8b!t]F75!%fs<!tR3!%mwN!t9%3S7!%`w276!%ms?!yd&O2!s$SeQ3=!s&$i2[6HagainpB012[i2\5Hple!s5%\f1f0O2n20!ub'12!s/&i2]1!#^6$]i2^5Hpath!s5$^!sZ=!sU'_7Hout!t3'_!sW+1!sW;`6Hin!sV'`!sVEa5Haout!s5$a!sU'1!sU<b5Hn!sU'b!t+Ec4H!vN'c!sTEd4Herr!s4$d!sTEe5Hseek!s5$e!sUEf5Hski!%fK$f!sUEg6Hrese!u`%g!sVEh6Hstra!sV%h!sVEi6Hlevel!s6$i!sVEj5Hpas!t,%j!sUEk4Heof!s4$k!sTEl6Hstar!t+%l!sVEm4Hhow!s4$m!sTEn7Hdirec!t,%n!sWEo5Hwan!sU%o!sUEp5Hsize!s5$p!sUEq3Hfd!s3$q!sSEr5Hmod!t&%r!sUEs4Hpos!s4$s!sTEt5Hnex!u^%t!sUEu5Hhav!tZ%u!sU?2!sU$v3Hg'!s3$vi2w2H!%ci$wo").
Qed.

Lemma rw_api : api_ok (Some g) -> api_ok (Some (rw_res X)).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#'Gjp%1p%2p%3p%4p%5p'2g01]<S10p,3ptrp,2DSp,2ISg01^OS11g000!sC4O3S12p,1gO2S13O4Q12g005aS14g01_1S15Q12O1S16Q11!sD$1;`S17p,1XO1O2S18!s?%f0O2O3g01_SQ16Q12!s+$5!s/$2f0f0g01SOS19!tn6T]S1:!s>6`!uC609iS1;g01Uk!sX6=YS1<!tj$5S1=O5S1>O4g00U:S1?!sV3Q!sC&J[S1@!sC;^HS1A!sC:1:RS1B!s`;XiS1C!sC;_TS1D!s};5lS1E!sC;8GS1F!s};`bS1G!sC;ODS1H!sC;b2S1I!sC;Q0S1J!sC;c?S1K!sC;dNS1L!sC;e[S1M!sC;fiS1N!sC;h8S1O!sC;iJS1P!sC;jYS1Q!sC;kgS1R!sC;m5S1S!w\;XGS1T!sC;YTS1U!s=,g01ZdS1V!s8/0oOS1W!sg8S1XO3Q!{Z$0]S1Y!sE/X!}%$1kS1Z!s=5\1S1[!s=2O7OKi201oi211gn10112000021012101i221epB0122Q!~9+1O2f0O6Q14!~,$!~[&f1O3!s93!~a%a?S1\!s>/!#3]$SQS1]g01a[S1^!ua3f0O4Q!sE$bnS1_!sE7g01dAS1`!sB7O2O2i232g'!u3$3f4p,1gg00<kS1aQ16Q13O2O2Q1]Q!tK5p,1gO4S1b!sE$_!sE;cQ!tK5!sB'dO2S1e!t/&bQ1e!t89!v1+!ud$!t:6!sG0`!sD>O2O2S1ff0!t=-cQ1dQ!s:%cQ1dg01=;S!u}$;KS1hQ1;Q1h!w+%39S1i!x,$!s=%;O3S1jO1S1kg01eTS1l!sA$hQ14g01enS1mQ!zr/Q!zm5!ti$4S1nO3S1og01g>S1pf0O1O3i243off!wd$4O2S1qpB1000S1r!u1$!tW%@!sy;sg01hNS1tO3S1u!u9%i^S1v!v@5!#9X3Q!#9S4!sLK=O4S1wg01W:S1xf1g00W>S1yQ!#9D4!tx'zO1S1{!vo&|Q1sQ!#964!sR'}Q!#956!tC$~Q!#934!s]&20Q!#924!sB'1Q!#916=O4S22Q!#9/6!sA$3Q!#9,4!sx'4Q!#9+4!sB'5Q!#9'4!sB'6Q!#9&6!t=$7Q!#9$6!sA$8Q!#8~4!sx'9Q!#8}6!s]$:Q!#8{6!sA$;Q!#8y6!sA$<Q!#8w6!sA$=Q!#8u6!sA$>Q!#8s6!sA$?Q1<Q!#8W4!u7'@Q1nOKS2AO4Q!y2&!xq8!sG$20Q!x<9!se%F!s\:4Q25Q!wC9!s_%K!s_:!v|8!sY%N!s>:O!s>:P!s>:Q!s>:R!s>:<Q2@Q!#<%-Q1oQ1;Q!#;K0nO3Q!#;F0!s8$[!s82S2BO7S2COKS2D!#6}%!#5X&20!}g%2EO1S2FQ1kg008oS2Gg01k3S2Hg01kPS2!#AY5!#3v[wQ1xf3Q!#33&2J!y#'~!xj&22Q23!x@,27Q28Q29Q2:Q2;Q2<Q2=Q2>Q!z4%!ys+KO4Q!sr,!ys6K!ys@K!ys:K!ysCK!ys:K!ys=K!ys:K!ys:K!ys:K!ys:K!ys:K!ys+2CO!s3$;O2Q20O2!#:3$!s+%!y8$q!#:<,<g01l^S2LO3S2M!s<$5g01?!#8Z%g001>S2NQ1hO1O2S2OO1S2PQ2@g00DTS2QQ!s9%RO3!#;C%2S!#:i$n1S2!#Dm4!ze+k!ze'!z=t2!z=,U!z=iVO4Q!sr,!z=6V!z=@V!z=:V!z=CV!z=:V!z==V!z=:V!z=:V!z=:V!z=:V!z=:V!z=6!y$&g01>eS2WQ2E!#4I+21O3O2S2XO2!s$,!zb'!zY%sg00KiS2YO3S2ZQ1]Q2W!sg'6g01@nS2[O3S2\!{6,!s?$oDS2]O3S2^!s?-!t`%S2_Q2F!t<%S2`!s{14g01QDS2ag003DS2bO1O3Q2WQ2_!sI-09KS2cQ!sD%!sn%d!t6$j!st19!t?$!s4,!sZ+S2eO2S2f!#7T-f1!tm&gO1S2h!s\'HQ1{f2O2g00XLS2iQ2cg002_S2j!ss%1S2k!~C$S2l!w6'!tU$X!t+$]g00VES2mQ1;Q21O2Q2mQ21g00VaQ2k!tb$jg00IYS2nQ!s%&!s~&o!s,%pO1S2qO2S2r!uc%s!t-$GQ1;Q1}O2S2t!un01<Q1<O3S2u!vX$M!s@/g020PS2v!v5+!s9$1dS2wO3S2x!t/%yO2S2z!s{$EQ14g0237!z%,O2S2{Q2Bg024E!s=1|O3S2}!#45&~!sh$FQ1l!sG$!#3$%4Q!sd'5S!sd,f0O3S30O3i251ipB0125O2S31!ss&32!ss$!#50%9TS33Q!#Jh%!v&&f0!v{$f0!vr%!s%:!vy$!s$22O2i261c!tD$6S34g014^S35!|s%!#3@7DO4O2O3!z/15Q2a!yy&!s9,1;!|v$36!sR$x!s+$eQ2^!|{'S37!wR'J!t68!sh&!s$?!sp%!u?%71z!u?$7Q1g!s|$!#Jv9gO4S38O1S39!ve&!#MK%u!s+$!#LrnwQ1xQ1;!|q'3:!#8cg3;O4Q!sr,!#8c4!sG$!#8c;!sD$!xI6!s\%!#8c=!s_%K!s_:!#8c7!sY%N!s>:O!s>:P!s>:Q!s>:R!s>:!#8c'S3<O4!}K'kQ2GQ2H!#>=tQ1;f3!xX&=!xXi>O4Q!sr,!xX6>!xX@>!xX:>!xXC>!xX:>!xX=>!xX:>!xX:>!xX:>!xX:>!xX:>O!#ETP2S!s+$!#DN4!y:'!#DN|Q1;f2!y7&?!y7i@O4Q!sr,!y76@!y7@@!y7:@!y7C@!y7:@!y7=@!y7:@!y7:@!y7:@!y7:@!y7:@O!#DN;Q!#D37!#Cx%!#C%$!#B?-f!y51H!x;%2Q!#A76!#@;%!#@0$!#?9$~Q1]Q!#=f,Q!#=a$34Q!#<`>3<!#<`+!#<:$!#;~>!{'%!#;~M!#;y0!#ah6gO4S3A!#;q04Q1hf0Q1tO3S3BQ!#;~yQ3!#FH$S3Cf1!|;fDO4Q!sq+!|:6D!|:@D!|::D!|:CD!|::D!|:=D!|::D!|::D!|::D!|::D!|::D!|:0S3EO!#;}~Q1wQ3Cf3!xIfF!xI%3!xI;F!xI@F!xI:F!xICF!xI:F!xI=F!xI:F!xI:F!xI:F!xI:F!xI:FO!#;nj!y'&!#;nz3Cf2!y$fG!y$%2!y$;G!y$@G!y$:G!y$CG!y$:G!y$=G!y$:G!y$:G!y$:G!y$:G!y$:GO!#;_Q!#8E&2Y!#Og%!#;iD!#7i%2S3H!#;m,S3IQ!#;puE!#;pOEO!#;p^!#t46gO4S3J!#;p4Q3A!#;q%KQ!#;qt3CQ3Af1!|>cL!|>$!sq&!|>6L!|>@L!|>:L!|>CL!|>:L!|>=L!|>:L!|>:L!|>:L!|>:L!|>:L!|>0S3MO!#;c~!#;c$Q3Af3!xIcN!xI+3!xI8N!xI@N!xI:N!xICN!xI:N!xI=N!xI:N!xI:N!xI:N!xI:N!xI:NO!#;cj!y'&!#;c|Q3Af2!y$cO!y$+2!y$8O!y$@O!y$:O!y$CO!y$:O!y$=O!y$:O!y$:O!y$:O!y$:O!y$:OO!#;cVQ3AQ2YO3S3PQ!#;g=!#;E5GQ1;f1!$4`$!#;L`M!#;LOMO!#;L^!$/{6gO4S3Q!#;L/!#;>|Q3JQ1~f1!{q]R!{q'!sq$!{r6RO4!t-%!{q7R!{q:R!{qCR!{q:R!{q=R!{q:R!{q:R!{q:R!{q:R!{q:R!{q0S3SO!#;>$h!#;>~!xI+3!xI]T!xICTO4!t-%!xI7T!xI:T!xICT!xI:T!xI=T!xI:T!xI:T!xI:T!xI:T!xI:TO!#;>5f3!#;=T!y&&!#;=~!y#'2!y#]U!y#CUO4!t-%!y#7U!y#:U!y#CU!y#:U!y#=U!y#:U!y#:U!y#:U!y#:U!y#:UO!#;==WQ2g!#Ok%1!$%}&3V!#8v4Q!#;D%WQ!$%W$!$%D$2_Q2h!sM%Q1!#PE?3HQ2iQ2kf2O2!#e0-3VQ!#;w0Q3JO2S3WQ!#;{+gQ!#|v&!s5$hQ!#|8&Q!#<5QS!#<5OSO!#<5^!$Dn6gO4S3X!#<5~!#<53Q3Qf!|i[Y!|iC!sG$Qf!|i9Y!|i:Y!|iCY!|i:Y!|i=Y!|i:Y!|i:Y!|i:Y!|i:Y!|i:Y!|i0S3ZO!$A+03Q!#ic%[O1S3\!#<K~!#<K&Q3Qf3!x_Z]!x_C!sG$Qf3!x_8]!x_:]!x_C]!x_:]!x_=]!x_:]!x_:]!x_:]!x_:]!x_:]O!#Pc63Q!#<LT!yA'!#<L~!#<L$Q3Qf2!y$Z^!y$C!sG$Qf2!y$8^!y$:^!y$C^!y$:^!y$=^!y$:^!y$:^!y$:^!y$:^!y$:^O!#<L?3[!~i+f!#<L%_!#954!#<L;3\!sM%Q!#<LH!zH$S3`O3S3a!t%%S3bQ1]Q3_!sW$]Q2m!#QL&2mf1Q!$<6$!sH$!#<a,3[!#<a'S3c!s8$\!#<d'S3!tW$!#<gNZ!#<gOZO!#<g^!$Y]6gO4S3e!#<g~!#<g6Q3X!},%f1!}+Qf!}+C!sG$!t-$!},7f!},:f!#RT$!}+<f!}+:f!}+=f!}+:f!}+:f!}+:f!}+:f!}+:f!}+0S3gO4!zd&!#<Q~!#<Q+!xI,3!xIQh!xICh!xI@h!xI:h!#RT$!xI<h!xI:h!xI=h!xI:h!xI:h!xI:h!xI:h!xI:hO!#<Qj!y'&!#<Q~!#<Q+!y$,2!y$Qi!y$Ci!y$@i!y$:i!#RU$!y$<i!y$:i!y$=i!y$:i!y$:i!y$:i!y$:i!y$:iO!#<QJQ3X!#<R$j!#8x4!#<R9g!#<R0W!#Rk+!$L,&S3k!#S-2!$Sw+S3l!$tA%!#g2-!#<a$!s8$!#<a&Q3X!$RO$3X!#<c%S3mQ!#<f2!#<Z$!#<NSg!#<NOgO!#<N]2[!#<5~!#<5?Q3eQ25f1!|hKn!|hCn!|h@n!|h:!s\$!tX&!v}7n!|h:n!|h=n!|h:n!|h:n!|h:n!|h:n!|h:n!|h0S3oO!#<5~!#<5=!vo&3!xIKp!xICp!xI@p!xI:p!xI+3!xI8p!xI:p!xI=p!xI:p!xI:p!xI:p!xI:p!xI:pO!#<5j!y'&!#<5~!#<55!wN&2!y$Kq!y$Cq!y$@q!y$:q!y$+2!y$8q!y$:q!y$=q!y$:q!y$:q!y$:q!y$:q!y$:qO!#<5<!#;w@!#;>'[!#9Z$!s6+]!s6-Q3e!#^'%rQ3\O2S3sO!#<D1!vh$!$aL'2WQ3r!s?-!$i</3tQ!#<C=!#<$lo!#<$2!$bt'!u[%2!u[$O!#~P0!xw7oO!#Qk^;!#<C~!#<CEQ2[!|w%f1!|vBu!|vCu!|v@u!|v:u!|v'Q2[!v~8u!|w:uO4f1!|v8u!|v:u!|v:u!|v:u!|v:u!|v:u!|v0S3vO!#<C~!#<CC!xI,3!xIBw!xICw!xI@w!xI:w!xICw!xI:wO4f3!xI8w!xI:w!xI:w!xI:w!xI:w!xI:wO!#<Cj!y'&!#<C~!#<C;!y$,2!y$Bx!y$Cx!y$@x!y$:x!y$Cx!y$:xO4f2!y$8x!y$:x!y$:x!y$:x!y$:x!y$:xO!#<C_!wQ$[O3S3yQ!#<7'2[Q2]O3S3zQ3sO2S3{O2S3|Q1]Q!#;]-3lQ!#;]{v!#;]8!#;Z'!#=B&Q3z!#;bEvO!#;bYg01B:!sp,O2S3}!%FU8gO4S3~Q3}Q!|d&!%GC+Q!%G>1f2O3S40Q!%Fw&!%Fp'4!$#=,!#<q~!#<qAQ1;!}M;f1OKS42!}LB!sG%!}L;!sD$!xb6!s\%!}L>!s_%K!s>:;!}M7!sA%N!s>:O!s>:P!s>:Q!s>:R!s>:!#4w$!%@'/!xu/1O3!%@92!s:%Z!s73[!s71O7OKS43O!#=m~!#=mL!yE?3OKS44!yEC4!yE@4!yE:4!yEC4!yE:4!yE=4!yE:4!yE:4!yE:4!yE:4!yE:4!yEF3!yE63!yE33!yE33O3S45O7!#>l@41Q!#>l>!z&'!#>l~!#>lD!z#?2OKS46!z#C6!z#@6!z#:6!z#C6!z#:6!z#=6!z#:6!z#:6!z#:6!z#:6!z#:6!z#940!yq42!yq32!yq32O3S47!yq,!#?]E!#?'42W!s/$!#=Q$;!%=m,48O2S49Q!#?ID[Q!%9~$47Q2|!$=2/\!%:M645Q30!#<d%5!#>{+!#@-O43!#@-848Q3zO2S4:!s}%S4;!#?}<!|d%!#?}R1Q1gQ2PQ2RQ2!vr$!#?S@Q3~O3S4<!#?T5=!tr'>Q!#?W~!#?W\f1Q3~OKS4?!~7C?!~7@?!~7:?!~7C?!~7:?!~7=?!~7:?!~7:?!~7:?!~7:?!~7:!s>$<f1!~62<!~63!x~$!%X[0!s8%[!s82S4@O7S4AOKS4BO!#?Q~!#?Qdf3!y?&C!y?CC!y?@C!y?:C!y?CC!y?:C!y?=C!y?:C!y?:C!y?:C!y?:C!y?:!s>$<f3Q4A!#>RA=Q1]Q!%Wl$2Pf2Q!%W<,4DQ!#>h9!yA&!#>h~!#>h\f2!y>&E!y>CE!y>@E!y>:E!y>CE!y>:E!y>=E!y>:E!y>:E!y>:E!y>:E!y>:!s>$<f2!y>-!#=wW!#=YP@!#=Y,S4FQ!#=\<@!#=\5S4G!tA$!z\$!#=_HB!#=_2!#=H?BO!#=HU0!$$H&!#n8$!t&$]Q!#<d~!#<d;f1!#GtER!|3&H!|3CH!|3@H!|3:!s\$!tX&!w&7H!|2:H!|2=H!|2:H!|2:H!|2:H!|2:H!|2:!s>$!vP$!#;n$IO!#;n~!#;n@f3!xINJ!xICJ!xI@J!xI:!s\$!tX&!xI7J!xI:J!xI=J!xI:J!xI:J!xI:J!xI:J!xI:J!xI0O!#;nKQ2R!#;o/!~>$!#;o6!yB&!#;o~!#;o8f2!y?NL!y?CL!y?@!%0Q9!s\%!tX&!y?7!%0P9!s>%!y?9!%0P94!%0P94!%0P94!%0P94!%0P94L!y?6!#;o{!#;X$!#;+%!yq$!#;+HI!%ch/3kQ2g!$%P$!#;4?IO!#;4U7g01CJS4M!#;$~!#;$<!#<T'!{JMN!{JCN!{J@!%3R9!s\%!t^0!w&7!%3W9!s>%!{P9!%3W94!%3W94!%3W94!%3W94!%3W94N!{P0S4OO!#;4F4OO4S4P!#6>B!#6#<!t5&!#6#'!sr%!|q9S4Q!#6w&R!|w~!|w=O!%ma6!xp'!$H_'4S!sA21;O3S4TO2S4UQ!}MCO!}M0S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!vM'cO2Q1kp-0g007hS4dg00=ES4eO1Q2NQ4eO1g00>1S4fQ1h!s3%OS4g!s3+mS4hg00?QS4i!s;'@<S4jg00@[S4kQ4kg00A;S4lg01RNQ!sN&Q4jQ!sD$Q4lg00A[S4m!sB:B?S4nQ1hg00BjS4o!v@$;O2S4pg01MUS4qQ4pO4g00D4S4rO7O6Q2QQ4k!t]$E6!s~7f2O6S4sO8g00EZ!sH,lO2S4tg00F<f0f2Q1ag00FnS4ug00GNS4vO2Q14Q!s6%nf0f2O2Q4vO3dg00HZ!tk%f1O3O4S4wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1pB012;S4xp-0Q1jg01S2S4y!w}%f1!|[+!sK$zf0Q4=f1O2i2<7__arith!sv$<i2=1E!ss$=Q4MQ4RQ4cQ3Kg026aQ4QQ1\!{E$A!s+$B!#7p$f0Q2Yp,2Er!&Hi%hQ2YQ1tO3p-0Q4dQ!y4/Q!y/&Q!y&&Q4h!w47Q!xK9Q!xF$Q!xA%2cQ!%|-+n!%x<&n!%xH,o!%xH51O1S4{O2Q4q!sn1j!sh-n!s/1p!sn;|O2O4Q4rO7!yV'Q4sO8Q4tQ4w!x1%!w}%!wt%!wl%!wi$!#4R${Q4|O3!wf1f0Q4yf1O2!wX%!s+$=!#;|%=Q3Pf1!w2%1!#3D/!&A57gO4S4}!$@^0Q4}!$'=$4~Q!$@I$S50!#5R,4!|G%nBS51!#3U,!#a4$;O3S5!$@z0!&A\7gO4S5!sV%!sM&53!#k{,54O2S55!t>$i!tA+SlS56Q38O1S57!#4i$1!yf'HQ39Q57O2Q3`!#G\'58!#7B9!tj+S!tj;9Q1<!$Bz$!tm&9Q2L!s73!&%i+59Q2wO3S5:!#6L%5;!#8M1g027!%gi:5<!#8hJ!sW'=O2O3S5>!uD1H!sU;?!&#k35?!#8J%Q1]Q5:!s+$4Q4~O!$/+B!sy%!#9/'S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5L!tN&0Q5LQ4bf0!s1&!z+%5K!s:%!s1%1]Q52Q5J!sN&!s1$1]Q55Q5I!s:&!s1$1]Q58Q5H!s:&!s1$!xt%5G!sv&!s1$!y&%5F!s:&!s1$!y8%5E!s:&!s1$1]Q5;Q5D!sv&!s1$!xI%5C!s:%!s1%!xW%5B!s:&!s1$1]Q5<Q5A!sb&!s1$1]Q5>Q5@!s:&!s1%MQ3|Q4ag028SS5MQ3yQ3{Q1a!{B$[O2O3!sJ$tQ4`f]Q4MQ1jQ4_!sG&1;O2S5NQ4MQ49Q4^Q5!sF%8Q5N!s_&bQ4]Q1kg01G9Q2kQ2qO2S5O!$_y%2kO2S5P!%3?%2q!$`/$1;Q2r!#^Q'5!#AH&5R!sN'!s\$Sg01GaS5Tg01H=!t&%f!#r~$000i2>2HapB012>S5UQ5SQ5T!sf'r!#CK,!sF$Vf1Q1ag01Emg01Ha!t4'O2Q5PeO1S5WQ5QQ4xQ4zf0Q3af4!#5\&i2?7__sat15!s7$?i2@!s7&4!s7$@!s=%!#:Y+3jQ4\fM!s1$mQ4[fI!s1$WQ4ZfEQ4MQ2zQ4YQ5MQ2uQ2y!w2'<!wS'4FQ4Xf!#;L$GQ4Wf9!s1$KQ4VQ2MQ1a!#Tt$O2i2A2_H!tG$A!$7r$?_S5X!|g%O1Q5=Q!s4-!~g7!&i%$!yx$!#C]C!#L}rf0!#L|W5!%5KB!sG%!#L|:5YO4!tH4!ud65!%5;9!s>%!#Lf75!%5;95!%5;95!%5;95!%5;95!%5;95YO!#U85!#RZ&0121Q4MQ!#7y$!xU~!xU:Q5=!xVYZ!xVCZ!xV@ZO4!tI5!xW7Z!xW:Z!xW=Z!xW:Z!xW:Z!xW:Z!xW:Z!xW:Z!xW7S5[O2S5\O2f!xW$4UQ5\Q5MQ4SQ4T!#89&!#=<%!#3i&;Q5!$r3&1;!sD$n!&?X-S5]O3S5^Q5OQ5RQ5UQ5VQ5WQ5Q!#H#{p!#G=+5]!#F[Z5^!#FP4:!#7r-B!#7a%0!s7$Bi2C6!s7$!sp%C!s<%!#7q&;ep,3EagO4O!$=:8!&]k$p,4EoutO6Q4Ve!sR%!s$5i2D3_H5!t%$Di2E3R1!#rz$Ef1f0O2n20110000!&nD$!s#$i2F1!#8,$Fi2G3_H4!s3$G!sX=!sS'H3R1!#NX$H!sSEI3R1!s3%I!sSEJ3_H!u/%J!sSEK2R8!s2$K!sREL2R7!s2$L!sREM2R6!s2$M!sREN3_H!#5]$N!sSEO3_H!vV%O!sSEP3_H!s3%P!sSEQ2R!tT%Q!sRC!s+$A!y+?R1a!zg$R!sQ%!z[$25p,3EjkO6Q2@p,4EmsgO6Q1np,5EstrmO6Q29p,4EeofO6Q26p,4EhowO6Q24p,3EdrO6Q21p,2E!s;$0p,3EszO6Q1}p,3EfdO6Q1sp,3Em!s1${p,3EnxO6Q56Q1zO1p,3EhvO6Q!#Mt,Q!#O2/!&x-6!#9f]1x!tI$!'$e5=O4S5_O1Q1yQ!s-%;O3!&6%5!sP$!%yO5!s>&!&nA6!sA&D!s>9!#fe$!'#h6!s\$H!s>:I!st:!#;q$L!sD:!#<-4S!t-:T!s>:W!s>8OKS5`O4!vx7!s>%@!s>:A!s>:B!s>:C!s>:D!s>:E!s>:F!s>:G!s>:H!s>:I!s>:J!s>:K!s>:L!s>:M!s>:N!s>:O!s>:P!s>:Q!s>:R!s>:S!s>:T!s>:!$Nz:!y_75`O4S5aO!$O;3Q!s;%Z!s84[!s82O7OKS5bO4S5cO3S5d!#@~%eO1S5f!$DC?5cO3!$D@45g!#lD+!#A3%!{06!t?$hQ1t!#]R%v!sI8!#5;/!{/7!sm$i!u%&jO1S5kQ5f!#nF<!sW%lQ5dO2Q5i!#nF45g!u--S!sf:mQ2LO3S5nQ!#~+$!x97bO4!#~A-5oQ!#o@8!u]'5f!#7r&l!#o@-2WQ5!$LH&5i!}k8!ta$pO3O2S5qO!#w:3!sc'h!&4L+!#b4<!st&r!#b315r!#b3$5s!v<-G!sc:t!wU&uQ5k!tW%!tC05t!$|+05u!s?-!$|+-!v4$eQ!#bl@!tB&v!#bk/v!#bk-w!%:8%!#;r'!#:k7!sm%xO1S5y!#b{31yQ5xO1Q5yO2!%Pq%5i!%f@05!&qw$!%;,&5p!#Y|$5p!%Pj,!&ew%A!tK8!vD3m!#cI'5n!s=0!#c>-m!#c>%z!w-,!yD%2{!~H2!~:${!$R915k!$;[65{!$R99!{&%!#uYG!uH%!z,3H!w=:|!#cg4|!#cg-z!s+$wQ5s!#cgC!|^&!$$>MeQ1fei2S3Her!uj$S!#EE10!#DB%!#Dq@!sL6212Rf3f0O!#Gn$Ff0O1!s<$!sb%=!s+$3Q!'G24Q18O4!':}$>o").
Qed.

Lemma rw_step : gz_ok g -> gz_step (Some g) (Some (rw_res X)) 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#$}fp%1p%2p%3p%4p%5p'2g00R?p,3ptrp,2DSp,2ISp,1gO4S10f0Q!s'&g00SQS11Q11g008oS12g009iS13g00SlS14g00U:S15!st;6O1S17O2g00VES18Q17g00VaS19g009KS1:g002_S1;g003DS1<O1O1S1=Q!s@$IYS1>Q!s%,!sD$!sH%?O1S1@O2S1AO2O2S1BQ!ty$Q12Q!to$W>S1CQ!tQ%DO2!s>$Dg00XLS1EQ1=g00XiS1F!u2;GO2S1H!t&%I!t&+g00Z7g00ZTS1JO1g00[hS1K!t6&L!t6&LQ1J!s`%M!v\%]5S1Ng00J[S1O!t@;PO1S1Q!t6$Ng00^HS1R!sR;SO1S1T!ui/Q1GO2Q18Q1GQ!v2'U!sG-:Q1;!s%'!w+&VO1S1W!u<$_TS1X!t;;Y!uM&Y!sl1!s%5>Q!w^%Z!wn'!s$0!ta$[!uV+`bS1\!tA9O1S1]!sO+b2S1^!sO=_!xg2c?S1`!uA;a!vB&aQ19Q!y}$Q1ZO1S1bO2S1c!tr%d!tI+dNS1e!tI=f!sO+e[S1g!sO=h!sO+fiS1i!sO=j!sO+h8S1k!sO=l!sO+iJS1m!sO=n!v=2jYS1o!v=;p!v=&pQ!v&'q!{#%5aS1rg00;KS1sg00kgS1t!sl;ug00FnS1vQ!sR$J>S1w!sz$3O!zh%:!zA$n010!s#$20000O3S1x!uK+m5S1y!uK=z!uK2nB!sL,g00oOS1{!tl;|O3S1}!u_&}!xv-!{&%W!|&%~O1S20O2S2!zw%22!tA110]S23!t+,Q!s~$24!|9%24Q!#3B%25!s^'!sa,1kS26!sa47!ta%27Q!tA%g0139S28Q1rQ1sQ1Pg00KiS29O3O!sr$27!t3$pB100!tx$:Q11Q!sW,GQ13!sR%r!wO$13RS2;!s1%4^S2<!v@%g015lS2=!w4:2O2Q1EQ!x;$Q1wQ1PQ29O2S2>!x6'Q1=!x91Q1GO2O3!tg%S2?!yY$178!t09!t}&!th$Q!tc-8GS2@!tcG2>!x0'!yk4!tX2A!tX%9T!uB$s!wZ$8Q13f0!wB$f0!#570~!#4i-i201cpB0120g01:!#;:%g001>S2BQ1sO1g01:RS2C!u':3S2DO3S2E!tF&!uh&DO2Q!z$%F!{b%Q0S2G!{b<2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`g028!#3o3g01^OS2ag0000!sC3O3S2b!u0$2S2cQ2aQ2bg01;`S2dp,1XO1O2S2eQ13O6S2ff0Q1BQ2`!v>$IQ2_Q!s:%!s1$11Q1MQ2^!s:&!s1$11Q1QQ2]!s:&!s1$11Q1TQ2\!s:&!s1$11Q1UQ2[!s:&!s1$11Q1[Q2Z!s:&!s1$11Q1]Q2Y!s:&!s1$11Q1_Q2X!s:&!s1$11Q1dQ2W!s:&!s1$11Q1fQ2V!s:&!s1$11Q1hQ2U!s:&!s1$11Q1jQ2T!s:&!s1$11Q1lQ2S!s:&!s1$11Q1nQ2R!s:&!s1$11Q1qQ2Q!s:&!s1$11Q1xQ2P!s:&!s1$11Q1zQ2O!s:&!s1$11Q22Q2N!s:%!s1%11Q25Q2M!s:&!s1$11Q2:Q2L!s:&!s1$11Q2?Q2K!s:&!s1$11Q2AQ2J!s:&!s1$11Q2EQ2I!s:&!s1$11Q2FQ2H!s:&FQ2Hg01CJS2gQ1rg01_1S2hQ2bO1S2iQ2eg00DTS2j!s9&kO3S2lQ1rQ2iQ2cQ!s7%m!~1%Q2bQ2b!sC-aQ2bf!yl$nO3S2o!sA'eQ!s7%p!v:$!#5v$!#Bg3f2O4!s=73O4O3!s_-R!s_9R!s_>2g02:AS2q!sa7g01k3S2rg02;US2sQ13Q!sP63O4O2Q13!#5T$2g02<2S2tg02<OS2uQ13Q1KQ!#H\4!s_$1O2!#5y&O2!sN:2!sN%!s$%!w#%!s+%i212g'pB1121i221g!s1$2Q2lg01a?S2v!w''iQ!x:$p-0f0g01GaS2wg01S2S2xi231on1011230002!#7O%i241epB0124g02<lQ2kf0O6Q2xg026aQ2mf0O2i251HpB2125i261E!sW$6!xn&2oQ2pg01_SS2y!tS$b!tY+Q2bf0f0p,1g!tJ012200!tE%!yP,3O2f1O6!yL$bp,1gf3O3!s4-4O3Q2v!s4&!z8$!yd>5!yd90O4S2z!ygB5!yg9!sb${!yj'!y;75O4Q2rQ!y[<!sh$|!y^/Q2tQ!yT?0!#9m$}!yWF5!yW/i272g!w$%7Q!w];g01SOS2~!sq3g01T]S30!s>6`!s;4!#B4$Uk!sS6=Yp,1XO5S31O5S3!}^$!u-4Q3!~W9!s>&R!s>9!#=~4!sV&F!s>:X!sn:=!s>:@!sn:\!s>8g00ODS33!s[:^!t3:G!sV:`!s>:e!s>:g!s>:i!s>:k!s>:m!s>:o!s>:t!s>:y!vC:1XGS34!sC;YTS35!s=,g01ZdS3!#Hz/{!sb8S37O3!}%$!#J2-!s;$!#Ia/37O3g01\1S38!s=2O7OK!#4P31!#4P&e!#4P%4O2f2!#4P&Q!#A}&f4!#4U&!s9,5!#4Z&!s9+!#4_/2zQ1P!#44-2{Q1S!#3a+|!#3M>!#HU&Q13O2S39!#3O2LO2S3:!#36+S3;Q2}!~x,83g0'!uQ$8g01=;S3<!#LR$!#Hd&rQ1sf0!tp2!}@6!#3@4Q!#3;4!sLJ31O4S3=g01W:S3>Q1!#326!vh$4S3?O1Q1CQ!s-%3O3S3@f0!#327!s|$A!#357!sA$B!#387!sA$C!#3;7!sA$D!#3>7!sA$E!#3A7!sA$F!#3D7!sA$GQ!#3B6!sA$H!#3E7!sA$I!#3H7!sA$J!#3K7!sA$K!#3N7!sA$L!#3Q7!sA$M!#3T7!sA$N!#3W7!sA$O!#3Z7!sA$P!#3]7!sA$QQ!#X,7!xi$R!#3d7!s]$SQ!#3b6!sA$T!#3A7!sA$UOKS3VO4Q!yZ<V!#9f9V!#9f9V!#9f9V!#9f9V!#9f9V!#9f9!t{$3!sV:^!t-:G!sV:`!s>:e!s>:g!s>:i!s>:k!s>:m!s>:o!uf:!xf9!sA$4!s>:!#9B,Q!#9=CVO4S3W!#9=6W!#9=3WO3Q!#980W!#98$S3XO4!#7o/rQ13!#Z]+3R!#_m+!u_6XO4!#Y8/1O2!#8V,rQ1L!#[P,u!#8M%Y!st$p!#`^12!#8m'Z!#8m$3;!s6&[!#8U&91zpB0129Q!#8N%3!#8N-Q1PQ1PO3S3\!#8Ry=Q3@Q1PQ3AQ3BQ3CQ3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3Qf0Q3SQ3TQ!}s%]!}s$!u#$!}t6]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]!}t:]O4f0!}s8]!}s:]!}sT]O4S3^!}s7^!}s4^!}s4^!}s'_!}s?f0!}r@_!}r6!}2$!}#'!|z&2gQ!|`~!|`[Q13!|a0`!|a@`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:`!|a:!s>$3!|b8`!|b:`!|bT`O4S3a!|b7a!|b4a!|b4a!|b'b!|b&S3c!#;Z813!|f@b!|f5S3d!|i/S3eg00<kS3f!#:V$O2Q3Y!t/$vQ11Q!tG+3d!#<<7!~7$!#<0<!t6+f0g02=HQ!#My'gg01>eS3!#yV$8!s?,i!~;&3:!#rc$!#tl$!$$%$!s4$!sD+LO!t0$S3j!s5$sg02=jS3k!tq-3O2S3lO2Q!t6/!s7$!#PH%s!s7'S3mQ3l!t>-3l!t>0m!t\&O2!s2$sg01G9S3nQ1=Q1bO2S3o!u='=O2S3p!#v2$!sB$!s?'c!#bz&S3q!s/'r!sN'!s\$sQ2wg01H=S3t!t$%f1O3pB0000i2:2HapB012:S3uQ!sS$!sd'c!#c},!sF$vQ!tj%20O2S3wQ!t_+20!t_+21!t_,x!s/'y!t#&!tO%20!tO,!tI'z!tI0!sk,!tI'{!tI&!#t@%?O1O1S3|O2S3}!tV,3|!v7,9Q1=!s7$S3~!ta+4!#fA%S41!ta03|!ta442!ta0!sk,!ta&43!ta'@O2S44!tT,1@!tT,A!tI,5!s/'6!tI01@!tI57!wO1A!tI38f1Q3fg01Emg01Ha!x['O2Q3peS49O1S4:Q45f4Q!s3%;Q40f7!s3&<Q3xf:!s3&=Q3q!}]$!s%,g00I9S4>g00=ES4?g01N<S4@g01NhS4A!zi%OQS4B!sT%4CS4CQ!s%$g004bS4D!wg$4EO1S4FO2S4GQ!s^$Q!sY$Q4EO2!s1'DO2S4HO3O3g01QbS4IO2S4JQ4>Q4?Q4@Q!t?'P:S4K!s1&c!s-%QD!#YI&4L!sv'CQ4FO1S4MO2S4NO3Q4HO3S4OQ!t#%P!t#2Q!sz$Q!sf0DO1O2!s`&!s]&Q!s]4GQ4O!sE&!sB'Qg007hS4RQ4?O1O3!s$'Q2B!s8$g01JgS4S!sf$S!u9%IBS4TQ1s!#]b$g00>1S4UQ1sO1O4S4Vf1Q!sW-Q!sA&f5!s<1!sh$5O2S4Wf5!sK'O4!s2/O4f3!s4/g00>OS4X!#}C%0>mS4Yg00?QS4Z!s;'@<S4[g00@[S4\Q4\g00A;S4]g02>LS4^Q!sQ&Q4[Q!sG$Q4]g01I`S4_!sB90A[S4`!sB:B?S4a!yj%BjS4b!zN$3O2S4cg01LnS4dg02?0S4e!v\%JDS4!#9\$>!$62&V!$$4&S4gQ4cO3S4h!ud$D4S4iO7Q!tL9Q!tG$Q!st,!yn&jg01MUS4kQ4hO4Q4iO7O7Q!uT9!t%Bhg00CMS4lQ4c!sq&!sXBjQ4k!sS,S4m!tK$2jQ4\O1Q4Y!sb9!w\8!u%YcQ4dQ4g!t|I!vY%VO2S4n!u/2o!vR[gQ!vMN!tD%!t|'O7S4p!vMF!uJF<O2!t%$!s4%!$>2%2!uT+q!t2,!uZ:q!utYe!wK'cO3!v#$e!y,'cO3!v2Gg02?S!v:'!|]%!#hT&!sx&!vy'!s$$8S4rO8O8g00EZ!s|,]O2S4sg00F<f0f2Q3fQ1vg00GNS4t!#@^%!s6$nf0f2O2Q4tO3dg00HZ!tA$3f1O3O4S4ui2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!#lf$>i2?4__x!#Nx$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x5!s4$BQ!#:}0!#C?/2rf4!#3i%v!#Bx&f2Q4v!#C=,4v!#C=,f2!#iX$4w!#<^$!sr,f5!sJ+4!sJ&x!sj'f5!si/4f5O!tA$y!s|,!#|J$!#l[&3f4!#RU23O2Q2r!so&O!#my%f6!#y}-3O!$$;,S4z!$$D-pB112>!s+$?!s+$@!s+$A!s+$Bf0Q1Lf?f=Q1SQ!$GO7XO4S4{f>f@p,3EfdO8i2C7__arith!wt$Ci2D7__sat12!s7$Di2E!s7&0!s7$Ei2F6!s7$8!s6$Fi2G!s6%6!s6$Gi2H!s6%5!s6$H!s<'I!s<%7!s6$I!sb'J!s<%9!s6$J!t0'K!tA&1!s7$K!tX'L2z4!s2$Li2M2H!s2%Mi2N2z3!s2$Ni2O2H!s2%O!#Kn5!#H}$!#KE+eQ3gQ!#JF&Q!#JA/pO2S4|!#JA1!s7$!#JA-4|O2S4}Q4|!z&/|!zL&~!sR&4}!#JD+4}!t9$oQ3rQ3uQ3vQ3wQ3yQ3zQ3{Q3}Q41Q42Q43Q44Q46Q47Q48Q4:Q45Q4;Q40Q4<Q3xQ4=Q3qp-0p-0!|&31s!#@[&!#B`'!#Ah'Q!s/4!#Az4G!#BO&50!#AQ/!sP+NQ50!#Am2!s~=!#Bq'M!{H$!#BP3JQ!#BK3!#BU4!#A[&!#B&3!#B0/6!#B&/6O2f6!#As/6!s\1W!sE/!sQ2!#BF/Q!#BA%!#=E~!#=E0!#8s$gQ!#AP/;!s/'<!$PS/3S51!#?rM!sS+!#=f;g00E6S52!sB7f8O6Q!#@Sv!t=:9O6Q!#?a$!#>F/rO8O8Q4sQ4u!~L$;!s+$<!s+$=!#9a$!#9Y$!#9Q$!#9I$!#9A$i2P4__x6!s4$Pi2Q4__p!#:=$Qi2R4__p!#:=$R!|m<!#9t2f5O2S5!#9V-5!#WJ&f6Q!#9]-f8Q4xO2Q4yO2Q!#8+N!s+$P!s+$Q!s+$Rf0Q3iQ4~Q1p!#8G,!#8-/!v4%C!#6>$!#6[$!#6w$!s+$G!s+$H!s2-I!sD-J!sV-K!sh-L!s+$M!s+$N!s+$!#6h6!#5I$!#6h,i2S1bn0112S0102010!#8'$SQ3eeO4Q3Rp,4Esk2O6Q!$[X7XO4p,3EmdO6!#<R'!$4Q6!#fi_!$%Z9!#zu$54!$%Y$!s-%3O3!$5x71O4!#gSWt!sq:!#gh+55O!tk85!$<F8!s>&R!s>9!#h:5!sV%F!s>:X!sn:=!s>:@!sn:\!s>9!#h:5!sV%^!t-:G!sV:`!s>:e!s>:g!s>:i!s>:k!s>:m!s>:o!s>:t!s>:y!v>:4!s>:!#hON55O4S56!#hO5!s;$!#hO/!s8$!#hO/56!#hO%57O4!$48D!sL%!#rY0!$A[6!sO$O1S58!#i7,t!su:!#iL<57!#s4:!#}@$58!#H$$O2e!#3F@!$T7&!uYF!sR/!u_-q!sO?!$8j&3;!v,:!sR,!$Di+ef6f0O!#:Q$5f0O!#6:$5f5!s<7i2T2E!#:a$Ti2U2E!#:{$U!s+$8!s+$7O4Q2fei2V6Hagain!s<$Vi2W5Hple!s5%Wf1f0O2n20!vu'1!$Ki&!tA%i2X5Hpath!s5$X!sUEY7Hout!t-'Y!sW+1!sW;Z6Hin!sV'Z!sVE[5Haout!s5$[!sU'1!sU<\5Hn!sU'\!t+E]4H!vI']!sTE^4Herr!s4$^!sTE_5Hseek!s5$_!sUE`5Hskip!s5$`!sUEa6Hrese!u`%a!sVEb6Hstra!sV%b!sVEc6Hlevel!s6$c!sVEd5Hpas!t,%d!sUEe4Heof!s4$e!sTEf6Hstar!t+%f!sVEg4Hhow!s4$g!sTEh7Hdirec!t,%h!sWEi5Hwan!sU%i!sUEj5Hsiz!$UV$j!sUEk3Hfd!s3$k!sSEl5Hmod!t&%l!sUEm4Hpos!s4$m!sTEn5Hnex!u^%n!sUEo5Hhav!tZ%o!sU?!#5%$p3Hg'!s3$pi2q2Hg!s_$qo").
Qed.

Lemma rw_fields : forall inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (rw_res X) inp outp nxt (g_start g) 0 ni no 0 0 0 rst ao.
Proof.
  intros inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live, rw_res, set_ain, set_pos, set_strm, set_x.
  cbn [set_err g_x x_have x_next x_pos g_mode g_size g_in g_out g_direct g_start g_how g_eof g_past g_reset g_seek
       g_skip g_strm s_ain s_src s_nout s_aout].
  rewrite ?Ehv, ?Enx, ?Emd, ?Esz, ?Ein, ?Eout, ?Edr, ?Est, ?Ehow, ?Eeof, ?Epast, ?Esk, ?Esk2, ?Estrm.
  split; [exact F1|]. split; [exact F2|]. split; [intros _ H; exfalso; exact (H Er eq_refl)|].
  split; [intros _; unfold LOOK; repeat split; reflexivity|].
  (* 1.4: the writing conjunct (reset, past) is refuted by the mode; skip is the model's, 0 *)
  split; [intros E; exfalso; exact (E Er)|]. split; [reflexivity|].
  split; [intros E; exfalso; exact (E eq_refl)|].
  split; [intros (_ & E & _); exfalso; rewrite Er in E; unfold GZ_READ, GZ_WRITE in E; lia|].
  intros E. exfalso. rewrite Er in E. unfold GZ_READ, GZ_WRITE in E. lia.
Qed.

End RwX.

(** A successful gzrewind leaves x.pos and the pending seek at 0 (gzseek64 calls gzrewind and needs it). *)
Definition rw_shape (r : option G * Z) : Prop :=
  snd r <> -1 -> forall g', fst r = Some g' -> x_pos (g_x g') = 0 /\ g_seek g' = 0.

(** [GzContracts.gzrewind_stmt] with [rw_shape] in the post. *)
Definition gzrewind_x_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract psegs gzio_pc stack_of dblocks iblocks env frame FGzrewind f (gzrewind gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0)
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ rw_shape r).

Lemma rw_shape_fail : forall r, snd r = -1 -> rw_shape r.
Proof. intros r E N. exfalso. exact (N E). Qed.

Theorem gzrewind_x_ok : gzrewind_x_stmt.
Proof.
  unfold gzrewind_x_stmt, gz_contract, call_contract. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  unfold gzio_pc, gzrewind.
  destruct f as [g|].
  2: { (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file. rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| intros g E; discriminate E]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  unfold gz_head in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs. subst file.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. br K.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  { (* not reading: -1 *)
    zstep. apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb (g_mode g =? GZ_READ)) with true
      by (symmetry; apply negb_true_iff, Z.eqb_neq; unfold GZ_READ; intros E; apply K2; rewrite E; reflexivity).
    cbn [orb]. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  assert (Er0 : g_mode g = GZ_READ) by (apply mod64_int_eq_l in K2; [exact K2| lia| lia]).
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  2: zstep; zstep; brf K4.
  2: { (* a fatal error: -1 *)
    zstep. apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) with true.
    2: { symmetry. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; intros E; [apply K3| apply K4];
         rewrite E; reflexivity. }
    rewrite orb_true_r. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  (* 0x173bc: no fatal error; lseek(fd, start, SEEK_SET) in a 16-byte frame *)
  all: assert (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
         by (first [left; apply (mod64_inj (g_err g) Z_OK); [lia| unfold Z_OK; lia| assumption]
                   | right; apply (mod64_inj (g_err g) Z_BUF_ERROR); [lia| unfold Z_BUF_ERROR; lia| assumption]]).
  all: clear K3; try clear K4.
  all: pose proof Hfields as Hfields0; destruct Hfields as (_ & _ & _ & Hf4 & _).
  all: destruct (Hf4 Er0) as (Est & Ehow & Eeof & Epast); clear Hf4; subst start.
  all: pose proof (Hcstk CLseek) as HcL; pose proof (Hcstk CFree) as HcF.
  all: assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  all: assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0)
         by (rewrite Hs16; replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia;
             rewrite Z.mod_add by lia; exact Hsp).
  all: pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss; unfold GzContracts.owned, gz_allocs, fp_of in Hss;
       cbn [map] in Hss; apply Forall_cons_iff in Hss; destruct Hss as [HsA _]; cbn [fst snd] in HsA;
       unfold GZ_STATE_SIZE in HsA.
  all: pose proof (keep_intro _ Hf0) as Kf0; clear Hf0.
  all: pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU; pose proof (wmono_refl psegs m) as WM.
  all: carve_frame 16%nat Hst.
  all: zstep; zstep; zstep; zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; zstep.
  all: lazymatch goal with Hm : mem_inv psegs ?m1, MU : munch _ ?m0 ?m1, WM : wmono psegs ?m0 ?m1 |- _ =>
         pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hs16; lia)
                       ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                       WM Hm) as Henv1;
         pose proof (Lloc c s m m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr1;
         pose proof (rw_stk_keeps c s m m1 (owned (Some g)) sp tp lo Henv MU WM) as Kt1;
         clear MU WM; rename m1 into m1'
       end.
  all: apply evt_done; ileave.
  all: apply implM_gbind; unfold gzrewind_st.
  all: replace (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) with false
         by (rewrite Er0; destruct Herr2 as [E|E]; rewrite E; reflexivity).
  all: cbv iota.
  all: apply implM_gbind; eapply implM_mono;
       [ eapply (Hlseek (owned (Some g)) (g_fd g) (g_start g) SEEK_SET ltac:(unfold in_int; lia)
                   ltac:(unfold SEEK_SET; lia) ltac:(lia));
         [ exact Henv1
         | split; [rewrite gzw_wz; reflexivity|]; split; [rewrite gzw_wz; reflexivity| reflexivity]
         | rewrite Hs16; lia| exact Hsp16| exact Hfc ]
       | ].
  all: intros r st2 ms2 Hpost.
  all: destruct Hpost as (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & F2 & fc2 & m2 &
                          Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
  all: subst ms2.
  all: replace (ret_pc (wz 95700)) with (wz 95700) by (apply bv_eq; vm_compute; reflexivity).
  all: zh_drop_all_tac.
  (* back from lseek: the frame, the handle's cells, the frame and keeps since the entry *)
  all: pose proof (rw_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs16; lia)) as FR2; clear FR.
  all: assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
         by (left; reflexivity).
  all: lazymatch type of Hhead with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead) as Hhead2 end.
  all: lazymatch type of Hzs with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hzs) as Hzs2 end.
  all: clear Hhead Hzs.
  all: assert (Hfr12 : frame c s st2 m m2 sp [])
         by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))).
  all: assert (Kt12 : keeps psegs (fp_of addr (owned (Some g))) m m2) by (eapply keeps_trans; [exact Kt1| exact Hkp2]).
  all: unfold keep in Kf0.
  all: pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s st2 m m2 _ g Kf0
                     (proj1 (Hapi g eq_refl)) Kt12) as Hf2.
  all: pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
  all: clear Hfr1 Hfr2 Kt1 Hkp2.
  all: cbv beta; destruct r as [o|e]; cbv iota in HR2 |- *.
  2, 4: (* lseek failed: -1, the handle unchanged *)
    subst b0; apply implM_gret; apply evt_done; cbv beta iota; apply implM_gret;
    zstep; zstep; zstep; first [if_lit | idtac];
    eapply (rw_exit _ (Some g, -1)); [exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| lia];
    split; [| apply rw_shape_fail; reflexivity];
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|]; split; [cbn; lia|];
    split; [apply gz_step_same; lia| exact Hapi].
  (* lseek gave the start back: gz_reset *)
  all: destruct HR2 as [-> Ho].
  all: pose proof Er0 as Er7; unfold GZ_READ in Er7.
  all: unfold head_cells, msg_addr in Hhead2.
  all: destruct (g_msg g) as [[p bs]|] eqn:Em; cbv iota in Hhead2.
  (* 1.4: pad0's junk and again runs as word cells, for gz_reset's 4-byte stores *)
  all: eapply (rw_cb4_c4 _ _ _ 12) in Hhead2; [| reflexivity].
  all: eapply (rw_cb4_c4 _ _ _ 14) in Hhead2; [| reflexivity].
  all: cbn [list_repl app] in Hhead2.
  2, 4: (* no message *)
    apply implM_gbind; unfold gz_reset; cbv zeta;
    replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true by (cbn; rewrite Er0; reflexivity); cbv iota;
    apply implM_gbind; unfold gz_error;
    (match goal with |- context [g_msg ?x] => replace (g_msg x) with (g_msg g) by reflexivity end);
    rewrite Em; cbv iota;
    apply implM_gbind; apply implM_gret; apply evt_done; cbv beta zeta; cbv iota;
    apply implM_gret; apply evt_done; cbv beta;
    apply implM_gret; apply evt_done; cbv beta;
    apply implM_gret; apply evt_done; cbv beta iota;
    apply implM_gret;
    pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m2) as MU3;
    pose proof (wmono_refl psegs m2) as WM3;
    zstep; zstep; zstep; br K5;
    zstep; zstep; rewrite sx32_wz by lia; zs0; zstep; zstep; zs0; zstep; br K6;
    zstep; zs0; zs0; zs0; zstep; zs0; zs0; zstep; first [if_lit | idtac]; zstep;
    zstep; zs0; zs0; zs0;
    (lazymatch goal with Hm : mem_inv psegs ?m3, MU : munch _ ?mA ?m3, WM : wmono psegs ?mA ?m3 |- _ =>
       destruct (Lown c st2 mA m3 (owned (Some g)) (wz (bv_unsigned sp + -16)) tp lo Henv2
                   ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                         unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                         destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                   WM Hm) as [Henv3 Hfr3];
       pose proof (rw_k176 g (rw_res (rw_X g)) mA m3 eq_refl (fun iv H => H) Hdisj MU WM) as Kt3;
       rename m3 into m3'
     end);
    eapply (rw_exit _ (Some (rw_res (rw_X g)), 0));
      [exact Henv| exact Henv3| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr12 (Lmono _ _ _ _ _ sp _ [] [] Hfr3
                                         ltac:(rewrite Hs16; lia) (fun x H => H)))
      | exact FR2| | exact Hfc2| lia];
    split; [| intros _ g0 E; injection E as <-; split; reflexivity];
    split; [split; [rewrite gzw_wz; reflexivity|]|];
    [ split;
      [ split; [reflexivity|];
        eapply (gz_rel_move2 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m3' g _ nxt inp outp
                  (g_start g) 0 ni no ti to 0 0 0 rst ao (rw_pad0 pad0) pad1 p1 p2 Hmem Hz Hdisj Hrng);
          [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| right; reflexivity
          | eapply keeps_trans; [| exact Kt3];
            apply (ce_keeps_cover _ _ _ _ Kt12); apply rw_tail2_cover;
            [left; reflexivity| intros iv Hiv; right; exact Hiv]
          | unfold head_cells, msg_addr;
            cbn [rw_res rw_X set_ain set_pos set_strm set_x set_err set_skip14 set_skip set_seek set_again set_junk
                 set_how set_past set_eof set_have g_msg]; rewrite Em;
            eapply (rw_head14 _ _ g); [exact L16| exact Er0| reflexivity| reflexivity| exact Hhead2]
          | exact Hzs2
          | eapply (rw_fields g (rw_X g)); first [exact Hfields0 | exact Er0 | reflexivity] ]
      | intros g0 E; injection E as <-; split;
        [apply (rw_ok g); first [exact Hgok | exact Em | exact Er0 | reflexivity]| split; [exact Hnz| exact Hhi]] ]
    | split; [cbn; lia|]; cbn [fst]; split;
      [eapply rw_step; first [reflexivity | exact Em | exact Er0 | exact Hgok]
      | apply (rw_api g); first [exact Hapi | exact Em | exact Er0 | reflexivity]] ].
  (* an old message: the stores up to it, then free(msg) *)
  all: assert (Hp : 0 < addr p /\ addr p + (zlen bs + 1) < 2 ^ 63)
         by (rewrite Forall_forall in Hrng; apply (Hrng (addr p, addr p + (zlen bs + 1)));
             exact (in_allocs_fp addr dblocks iblocks g (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))).
  all: assert (Hzb : 0 <= zlen bs) by (unfold zlen; lia).
  all: pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m2) as MU3.
  all: pose proof (wmono_refl psegs m2) as WM3.
  all: apply implM_evt.
  all: zstep; zstep; zstep; br K5.
  all: zstep; zstep; rewrite sx32_wz by lia; zs0; zstep; zstep; zs0; zstep; br K6.
  all: zstep; zs0; zs0; zs0; zstep; zs0; zs0; zstep; br K7.
  all: zstep; rewrite sx32_wz by lia; zstep; zstep; brf K8.
  1, 3: exfalso; assert (Ee : g_err g = Z_MEM_ERROR)
          by (apply (mod64_inj (g_err g) Z_MEM_ERROR); [lia| unfold Z_MEM_ERROR; lia| exact K8]);
        destruct Herr2 as [E|E]; rewrite E in Ee; unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR in Ee; lia.
  all: zstep.
  (* at free: env and keeps for the stores so far *)
  all: assert (Hinc2 : incl (fp_of addr (gz_owned dblocks iblocks (rw_gS g))) (fp_of addr (gz_owned dblocks iblocks g)))
         by (unfold gz_owned, z_allocs, rw_gS, rw_res;
             cbn [rw_X set_ain set_pos set_strm set_x set_err set_msg set_skip14 set_skip set_seek set_again set_junk
                  set_how set_past set_eof set_have g_size g_in g_out g_path g_msg g_strm s_z];
             rewrite Em; intros iv Hiv; unfold fp_of in Hiv |- *; rewrite ?map_app in Hiv |- *;
             cbn [map app] in Hiv |- *; apply in_app_or in Hiv; apply in_or_app;
             destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right];
             destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv]).
  all: lazymatch goal with Hm : mem_inv psegs ?m2a, MU : munch _ ?mA ?m2a, WM : wmono psegs ?mA ?m2a |- _ =>
         destruct (Lown c st2 mA m2a (owned (Some g)) (wz (bv_unsigned sp + -16)) tp lo Henv2
                     ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                           unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                           destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                     WM Hm) as [Henv2a Hfr2a];
         pose proof (rw_k176 g (rw_gS g) mA m2a eq_refl Hinc2 Hdisj MU WM) as Kt3a;
         clear MU WM; rename m2a into m2a'
       end.
  all: assert (EOg : owned (Some g) =
                     ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                      ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g)
         by (unfold GzContracts.owned, gz_allocs, gz_owned; rewrite Em; cbn [app]; f_equal; rewrite <- app_assoc;
             reflexivity).
  all: assert (EO2 : ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                      ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g
                     = owned (Some (rw_gS g)))
         by (transitivity ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                             ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                             :: z_allocs dblocks iblocks g);
             [cbn [app]; f_equal; rewrite <- app_assoc; reflexivity| reflexivity]).
  all: rewrite EOg in Henv2a.
  all: apply evt_done.
  all: apply implM_gbind; unfold gz_reset; cbv zeta;
       replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true by (cbn; rewrite Er0; reflexivity); cbv iota;
       apply implM_gbind; unfold gz_error;
       (match goal with |- context [g_msg ?x] => replace (g_msg x) with (g_msg g) by reflexivity end);
       rewrite Em; cbv iota;
       apply implM_gbind; apply implM_gbind;
       (match goal with |- context [negb (?e =? Z_MEM_ERROR)] =>
          replace (negb (e =? Z_MEM_ERROR)) with true by (cbn; destruct Herr2 as [E|E]; rewrite E; reflexivity) end);
       cbv iota.
  all: eapply implM_mono;
       [ eapply (Hfree ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                           ++ buf_allocs (g_out g)) ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                   (z_allocs dblocks iblocks g) p (zlen bs + 1));
         [exact Henv2a| reflexivity| rewrite Hs16; lia| exact Hsp16| exact Hfc2]
       | ].
  all: intros [] st3 ms3 Hpost.
  all: destruct Hpost as (x0 & x1 & x2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & x3 & x4 & x5 & x6 & F3 & fc3 & m3 &
                          Ems3 & Hfc3 & Henv3 & Hfr3 & Hkp3 & _).
  all: subst ms3.
  all: replace (ret_pc (wz 95812)) with (wz 95812) by (apply bv_eq; vm_compute; reflexivity).
  all: zh_drop_all_tac.
  (* back from free: the frame, the cells, env for what the result owns *)
  all: pose proof (rw_fr_carry _ _ _ _ _ _ _ _ Hfr3 FR2 ltac:(rewrite Hs16; lia)) as FR3; clear FR2.
  all: rewrite EO2 in Henv3, Hkp3.
  all: assert (HinA3 : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some (rw_gS g)))))
         by (rewrite <- EO2; left; reflexivity).
  all: lazymatch type of Hhead2 with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp3 HinA3 ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead2) as Hhead3 end.
  all: lazymatch type of Hzs2 with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp3 HinA3 ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hzs2) as Hzs3 end.
  all: clear Hhead2 Hzs2.
  all: pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
  all: pose proof (rw_own_keeps (rw_gS g) _ _ Hkp3) as Kt3b.
  all: cbv beta; apply implM_gret; apply evt_done; cbv beta zeta; cbv iota;
       apply implM_gret; apply evt_done; cbv beta;
       apply implM_gret; apply evt_done; cbv beta;
       apply implM_gret; apply evt_done; cbv beta iota;
       apply implM_gret.
  all: pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m3) as MU4.
  all: pose proof (wmono_refl psegs m3) as WM4.
  all: zstep; zs0; zstep; zs0; zs0; zs0.
  all: lazymatch goal with Hm : mem_inv psegs ?m4, MU : munch _ ?mA ?m4, WM : wmono psegs ?mA ?m4 |- _ =>
         destruct (Lown c st3 mA m4 (owned (Some (rw_gS g))) (wz (bv_unsigned sp + -16)) tp lo Henv3
                     (munch_weaken _ _ _ _ (rw_own_sub g (rw_gS g) _ _ eq_refl) MU)
                     WM Hm) as [Henv4 Hfr4];
         pose proof (rw_k176 g (rw_gS g) mA m4 eq_refl Hinc2 Hdisj MU WM) as Kt3c;
         rename m4 into m4'
       end.
  all: assert (Kt : keeps psegs (tail2_K addr dblocks iblocks (rw_gS g)) m m4')
         by (eapply keeps_trans;
             [ exact (rw_own_keeps2 g (rw_gS g) _ _ eq_refl Hinc2 Kt12)
             | eapply keeps_trans; [exact Kt3a| eapply keeps_trans; [exact Kt3b| exact Kt3c]] ]).
  all: eapply (rw_exit _ (Some (rw_gS g), 0));
       [ exact Henv| exact Henv4
       | exact (Ltrans _ _ _ _ _ _ _ _ _
                  (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ Hfr12
                        (Lmono _ _ _ _ _ sp _ [] [] Hfr2a ltac:(rewrite Hs16; lia) (fun x H => H)))
                     (Lmono _ _ _ _ _ sp _ [] [] Hfr3 ltac:(rewrite Hs16; lia) (fun x H => H)))
                  (Lmono _ _ _ _ _ sp _ [] [] Hfr4 ltac:(rewrite Hs16; lia) (fun x H => H)))
       | exact FR3| | exact Hfc3| lia].
  all: split; [| intros _ g0 E; injection E as <-; split; reflexivity].
  all: split; [split; [rewrite gzw_wz; reflexivity|]|];
       [ split;
         [ split; [reflexivity|];
           eapply (gz_rel_move2 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m4' g _ nxt inp outp
                     (g_start g) 0 ni no ti to 0 0 0 rst ao (rw_pad0 pad0) pad1 p1 p2 Hmem Hz Hdisj Hrng);
             [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
             | reflexivity| reflexivity| left; reflexivity| exact Kt
             | unfold head_cells, msg_addr;
               cbn [rw_gS rw_res rw_X set_ain set_pos set_strm set_x set_err set_msg set_skip14 set_skip set_seek
                    set_again set_junk set_how set_past set_eof set_have g_msg];
               eapply (rw_head14 _ _ g); [exact L16| exact Er0| reflexivity| reflexivity| exact Hhead3]
             | exact Hzs3
             | eapply (rw_fields g (set_msg None (rw_X g))); first [exact Hfields0 | exact Er0 | reflexivity] ]
         | intros g0 E; injection E as <-; split;
           [apply (rw_ok g); first [exact Hgok | exact Er0 | reflexivity]| split; [exact Hnz| exact Hhi]] ]
       | split; [cbn; lia|]; cbn [fst]; split;
         [eapply rw_step; first [reflexivity | exact Er0 | exact Hgok]
         | apply (rw_api g); first [exact Hapi | exact Er0 | reflexivity]] ].
Qed.

Lemma gz_post_mono : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) (R R' : A -> St -> mem -> word -> Prop)
    (r : A) (s' : St) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Theorem gzrewind_ok :
  gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  intros f file Hroom Hapi. pose proof (gzrewind_x_ok f file Hroom Hapi) as H.
  unfold gz_contract, call_contract in *. intros.
  eapply implM_mono; [eapply H; eassumption|].
  intros r s' ms' Hp. eapply gz_post_mono; [| exact Hp]. intros r' s'' m' a0' [Hq _]. exact Hq.
Qed.

End GzRewind.
