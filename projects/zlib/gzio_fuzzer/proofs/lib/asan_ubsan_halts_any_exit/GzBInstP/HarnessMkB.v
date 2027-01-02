(* SPDX-License-Identifier: MIT *)
(** * GzBInstP.HarnessMkB — the harness's sealed mkstemp at the ASan instance (the musl bridges)

    GzAH/HarnessPreP's [mkstemp_stmtA] (__wrap_mkstemp on the template in the harness's fake frame) at the ASan
    instance (GzBInst/GzEnvB's genvA and gframeA, GzBInst/GzObsB's gnstepA, GzInst/GzSt's gzops), from the strlen,
    memset and strrchr interceptor contracts and lps's openat:
    - [mk_seal]: seal_open's frame, strlen(t), the six 'X's, memset(t + 5, '0', 6), strrchr(t, '/'), and the tail
      call of open (GzBH/MuslSealB's stretches between the interceptor calls);
    - [mk_walk]: musl's open to its openat trap (MuslSealB's openC_walkA), in both configurations;
    - [mk_trap]: [mk_walk], then the forced-only trap, GzBH/MuslBridgeB's trap_openF, taken as the hypothesis [TRAPF]
      so that this file builds in the equivalence stage too (GzBInstP/HarnessMkFO discharges it);
    - [gA_mkstemp_stmtA]: the model's open (g_sys_open's node, its answer, the ghost's new fd) over the two, then open's
      return (MuslSealB's openC_walkB_ok / _err) to the statement's post. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface C3_MuslStr D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB IcptGz I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessProP HarnessTplP HarnessPreP.
(* ImplMANode is image-free: it stays at its A home (one-home rule); this is the one line to change if it moves *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAH Require Import ImplMANode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import MuslSealB TrapK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessMkB () := KReplay.lz_vm "#%,+C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rtsI4ELinuxProcessSemantics?!s<25State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!u7:5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf23nat00!w7K3Run6config00!xep9fdfs_only!s}e3Lib5RzCPS:mat_stable!zcqART!tvi3Mem7mem_inv!sxi6ImageA5bsegs!vkjFrame3stkC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!wEp6rt_sp!z?rSTACK_WIN!s}p8SEGTOP_A!s|fA6Shadow4shad!ttp:U!ut%TOP!x4=ad!tCq8RT_!tE$!#7<=Z02!#4i15Logic2eq00!ty<6modulo!s~@1C4!sd&5Lists4List2In!#6$;4prod!#99-!sF81!zSqrt_frames!s}p7fs_size!#4ql8bytes_at!sye2Gz5GzRel8gz_!s}$!sze4GzBH;HarnessTplP7HW_TPL0!}Ln3acc!xkrng_clas!xkq4ASTA!#>/J>Riscv!sE+=machine_state!#>Aq8entry_stC!#CO?7Z_to_bv!y+rProP:HW_MKSTEMP!uPp?af!}}&_align!#5%73and!vpg!#A4+3cps!#6<9x!x&i7D!#=#%e_open!u3jFrame5wmonoC:!sxc8GzBInstP:!xW&MkB3MkA3AC!#;2<2ltC!#GX;app!u_fGzH;Gzio!td&9GZIO_NAME!#9W<list!#KG-!sF81!zx{range!ye9or!~ir7rt_liv!#I'p<!uB,hi!t$e7!yo&6GzEnvB;!#<B%_pos!#?A'9micromega9SatDivModCZ_mod_nonneg!s,&I!sW5:ZM!s1';!z\%!tt$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!z<=3nat!sEC1!u2N!#RQ<!{N%!u~76VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#5@=!ur$1!sF<!#Xc&2!t3E!tVF4!uHI5!x8<8B!v^&!sH6!{e-CZ!sT$Checker_soundK!#Lk:!|,>bool!#Kn>!sF$1!tZA=!tZ0C!{w<4find!#>5h6MState<unsigned_lit!#O$?3!#=U;>pow_pos!#6\%!#R1<pow!#:p74True!#Po=:pow!#7a'!w-::comparison!sp>7!sL%e!}^F5!ziE7!#Ga@;bv_!v}'!#B8|Ain_fframe_aclient!#>Zp!s{'!x#73no!t<h5D_kit8agree_on!yX=div!xJ=div_mod!sd=mul!sC<=mod!{'$bound!sMAneg!sM25!y5$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#5MC!#>R%5!sOK7!{KF3!sJF7!#77H!#:KE5!~\85False!#<J7!uN84!t7>3Pol01!|{}<acc_tpl_keep!{y86eq_!#7Kg!tQ77TPL_PRE!#T;i9MuslSealB3XS6!u%y;tpl0_piec!#\Hf!t07<!#^K&_mi!}o=6of_na!#Pv<6length!xB88!xB%_r!w>t9msA_entr!#q>i4Exec3evt!txuMS_RA_LE!#kwqe_strl!#Wsqmunch!vpjStep8rw_cellsI!ttiCells4cell00K!syt5!syu1!yft8MS_ENTRY!xgjRzCPS7cps_seq!szo:cps_con!s}h1B6I_lift9asta_evt'!tzfGzA6ImplMA;cps_of_ea!{fg1B6D_defs;ASTA_unpack!~]q!#[k&!#N873a!#SZ$!#NS6or!#_bq=!#Ff$_stati!#mqp7in!#_Ft9!#In'!s}p@!#Jm+shadowK!#Np<1!#7[n7outside!#CC|=ACP_munch_low!vTp!#cs,wr!v4i3Mem5wr!#x3g!#3}$kit;!sw$_rw_CB!s}hZh_kit9!s}%sub!#B^<to_n!uBg!#:9+8cell!#{Lh!s{,:!s{%!#}Fl!tz0wf!s{o;!s{%!#}Li!s~,7cell_wf!$':69app_nil!#G3f!#UO&>!#I8'agree!#^>5;ZifyClasses;rew_iff_rev!sQB5mkrel!#IJ8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#~lJ<MemImageType7Segment!#zrj3Mem!#Mp+app!#7>|5TPL1!#nkN3!#=4pcall_o!#@gp;checked_src!vX}9!vX$_len!t2}8!t2%nz!#_><op!#XZ,7!{2&9MorphismsNReflexive_partial_app_m!sF&!sa?:respectfu!}|-7Program6Basics4flip!sD=impl!t1?Mtrans_co_eq_inv_impl!tk>?Relation!s6&CPreOrder_Tran!$Ix$!vI<;le_preorder!tc?Fr!vQ,roper_proxy!sY?I!sY,!sc0!s\7!u:3B!u:+!wq+!t9?@!tl3!sS?J!sS,eq_dom!tm,!tgE<eq!ta-!#fW<ax!#6|>@!#[B$_!#?i$_eq!#7,A7!#9X%!sMB:!y@,!#9;Beq!sv$!u7;8max_spec!#eeE6!#e>D6!wV?Bsubr!w+&!x,4!#N;-!u#?AP!zT%instance_!#|G+;setoid_ring>Algebra_syntax8equality!sS86Ncring;eq_not!xt%5!u>+!#t7%6PosDef3Pos3ad!#`}<7pos_sub!te9!t8%_initial4Zops!}D@!vQ/!#4@7!|15!sY1f!sS@5flip2!~;@iff_flip!#4L$!t'-!vi?>!u\$plus_comp!v&G2Z!~'@?eq!#4?0!#R0pcpt_pos!#tpp6ret_!szr8rt_after!s|p:rt_pres_ex!#CKh!#}{%2MS!#J=i!$VX$mkR!tnp!wh$p!#Yje6Common8PropExec7seg_rom!#ro}ACP_of!w}$0!#M$lA!#h?&!#M$$_nw!#9XA9and!#:%%!w`o;!w`%_even!$-a;!$&Y-2!tMi9LiaTuning9zify_don!#T=e!x378rw_CB_of!#Ht}ACP_tran!$Ryj!#jd,msA_scan!t$t!#rN%CPY!#67pe_memset!#N+xd!#86g!$Uz&7acc_sub!#hP;2!$8?9x01!#<4+!#Y3$7ListDef6repeat!#Nn}ACP_weak!t1};!#5K,!{9zeal!t$t:!{9%RCHR!|=uE_STR!t%i!w=75SEAL!$'%y!#_e+join3!t3y<seal6_!{d&!t1yname!$,B'!{d|6NAME1!$3'}:!t/%_le!$:h<4lan!$>S}9!tQ&nz!#=feGzB6IcptGz9e_strrch!#G^g:C3_!}7$tr<memrchr_resA!$Ab}!t5'name_null!#5Uxtail!w?i5WalkB!$#T$mono!s|f!#I~';wmono!#@h$".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Memory facts                                                              *)
(* ------------------------------------------------------------------------- *)

(** Client memory at a stack pointer is client memory at a lower one. *)
Lemma aclient_sp_le : forall live frames sp sp' a, sp' <= sp -> aclient live frames sp a -> aclient live frames sp' a.
Proof. intros live frames sp sp' a H [H1|H1]; [left; lia | right; exact H1]. Qed.

(** An address's shadow, once the address is fixed. *)
Lemma acc_keep_shad : forall (m m' : mem) a n, acc bsegs m a n ->
  (forall i, 0 <= i < n -> m' (wa (shad (a + i))) = m (wa (shad (a + i)))) -> acc bsegs m' a n.
Proof.
  intros m m' a n H E i Hi. destruct (H i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. cbn [length] in Hx.
  assert (Ex : x = wa (shad (a + i))).
  { rewrite <- (wa_unsigned_idA x). f_equal. lia. }
  subst x. exact (E i Hi).
Qed.

(** A writable run of bytes as one cell. *)
Lemma rw_CB_of : forall (m : mem) a bs, bytes_at bsegs m a bs -> wr_at bsegs m a (Z.of_nat (length bs)) ->
  rw_cells bsegs m a [CB (length bs) bs].
Proof.
  intros m a bs B W. split; [split; [split; [reflexivity | exact I] |] |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

(** Three pieces of a byte run. *)
Lemma bytes_at_mid : forall (m : mem) a l1 l2 l3, bytes_at bsegs m a (l1 ++ l2 ++ l3) ->
  bytes_at bsegs m a l1 /\ bytes_at bsegs m (a + Z.of_nat (length l1)) l2
  /\ bytes_at bsegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3.
Proof.
  intros m a l1 l2 l3 H. apply bytes_at_app in H as [H1 H23]. apply bytes_at_app in H23 as [H2 H3].
  exact (conj H1 (conj H2 H3)).
Qed.

Lemma bytes_at_join3 : forall (m : mem) a l1 l2 l3, bytes_at bsegs m a l1 ->
  bytes_at bsegs m (a + Z.of_nat (length l1)) l2 ->
  bytes_at bsegs m (a + Z.of_nat (length l1) + Z.of_nat (length l2)) l3 -> bytes_at bsegs m a (l1 ++ l2 ++ l3).
Proof.
  intros m a l1 l2 l3 H1 H2 H3. apply bytes_at_app. split; [exact H1|]. apply bytes_at_app. split; [exact H2 | exact H3].
Qed.

(** The template's pieces: "gzio.", the six 'X's that become "000000", the NUL. *)
Definition TPL_PRE : list Z := [103; 122; 105; 111; 46].
Definition SEAL6 : list Z := [48; 48; 48; 48; 48; 48].

Lemma tpl0_pieces : gz_bytes HW_TPL0 = gz_bytes TPL_PRE ++ XS6 ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

Lemma name0_pieces : gz_bytes (GZIO_NAME ++ [0]) = gz_bytes TPL_PRE ++ gz_bytes SEAL6 ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

(** The seal's bytes are memset's: six '0's. *)
Lemma seal6_repeat : gz_bytes SEAL6 = repeat (Z_to_bv 8 48) (Z.to_nat 6).
Proof. reflexivity. Qed.

(** A fake frame's size is a multiple of 64. *)
Lemma fs_size_mod64 : forall k, fs_size k mod 64 = 0.
Proof.
  intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

(** errno's return word. *)
Lemma errno_ret_wz : forall e, errno_ret e = wz (- e).
Proof. intros e. unfold errno_ret. reflexivity. Qed.

Lemma pc_bdeec : (Z_to_bv 64 0xc272c + Z_to_bv 64 4)%bv = Z_to_bv 64 0xc2730.
Proof. apply lit_add_lit. Qed.

(** openat's answer, decoded (as in projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzInst/GzBridgesF.v, on the ASan side). *)
Lemma dec_open_g_Some' : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  dec_rz fd_ok rsp = Some v
  /\ (v < 0 \/ (v = bv_unsigned (alloc_fd fds) /\ ok = true /\ fd_lookup fds (alloc_fd fds) = None)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H. destruct (dec_rz fd_ok rsp) as [v'|]; [|discriminate].
  destruct (v' <? 0) eqn:Hn; cbv iota in H.
  - injection H as <-. split; [reflexivity| left; apply Z.ltb_lt; exact Hn].
  - destruct ok; cbn [andb] in H; [|discriminate].
    destruct (Z.eqb_spec v' (bv_unsigned (alloc_fd fds))) as [Ev|_]; cbn [andb] in H; [|discriminate].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate|]. injection H as <-.
    split; [reflexivity| right; split; [exact Ev| split; reflexivity]].
Qed.

Lemma dec_rz_fd_cases : forall r v, dec_rz fd_ok (mkEffect r [] []) = Some v ->
  (exists e, v = - e /\ r = errno_ret e /\ 1 <= e <= 4095) \/ (v = bv_unsigned r /\ 3 <= v <= 4096).
Proof.
  intros r v H. unfold dec_rz in H. change (mkEffect r [] []) with (mkEffectU r [] [] [] [] []) in H.
  cbv beta iota in H. destruct (errno_of r) as [e|] eqn:E.
  - injection H as <-. left. exists e. destruct (errno_of_Some r e E) as [-> He].
    split; [reflexivity|]. split; [reflexivity | exact He].
  - destruct (fd_ok (bv_unsigned r)) eqn:Fo; [| discriminate]. injection H as <-. right. split; [reflexivity|].
    unfold fd_ok in Fo. apply andb_prop in Fo as [F1 F2]. apply Z.leb_le in F1. apply Z.leb_le in F2. lia.
Qed.

(** The instance's implMA steps (node relation gnstepA, observation obsF). *)
Lemma getA : forall {B} (k : GSt -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMA bsegs node gnstepA obsF (k s) s Q c -> implMA bsegs node gnstepA obsF (mbind mget k) s Q c.
Proof. intros B k s Q c H. exact H. Qed.

Lemma updA : forall (f : GSt -> GSt) s (Q : unit -> GSt -> config -> Prop) c,
  Q tt (f s) c -> implMA bsegs node gnstepA obsF (mupd f) s Q c.
Proof. intros f s Q c H. eapply implMA_upd. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma unrA : forall {A} s (Q : A -> GSt -> config -> Prop) c, implMA bsegs node gnstepA obsF munr s Q c.
Proof. intros A s Q c. apply implMA_unr. Qed.

Lemma retF : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) c,
  Q a s c -> implMA bsegs node gnstepA obsF (mret a) s Q c.
Proof. intros A a s Q c H. eapply implMA_ret. all: first [intros ?; split; reflexivity | exact H]. Qed.

Lemma bindA : forall {A B} (x : @M GSt A) (f : A -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c,
  implMA bsegs node gnstepA obsF x s (fun a s' c' => implMA bsegs node gnstepA obsF (f a) s' Q c') c ->
  implMA bsegs node gnstepA obsF (mbind x f) s Q c.
Proof. intros A B x f s Q c H. eapply implMA_bindK. all: first [exact gA_nstep_obs | exact H]. Qed.

Lemma sysA : forall {B} (n : node) (dec : resp -> option Z) (k : Z -> @M GSt B) s (Q : B -> GSt -> config -> Prop) c
    (P' : config -> Prop),
  cps bsegs (eq c) P' ->
  (forall c', P' c' -> exists rsp mo1, gnstepA n (cfg_model c) rsp mo1 [] /\ obsF mo1 (cfg_model c')
                       /\ forall a, dec rsp = Some a -> implMA bsegs node gnstepA obsF (k a) s Q c') ->
  implMA bsegs node gnstepA obsF (mbind (msys n dec) k) s Q c.
Proof.
  intros B n dec k s Q c P' H1 H2. eapply implMA_sys_bind_u.
  all: first [exact obsF_sym' | exact obsF_trans' | exact gA_nstep_obs | (intros ?; split; reflexivity) | exact H1
             | exact H2].
Qed.

(** The stack budget of mkstemp's statement: seal_open's 32 bytes and the interceptors' runtime stack, open's 96
    and __syscall_ret's 16. *)
Definition MK_STK : Z := RT_STACK + 128.

Section MkA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** Memory that keeps the client's bytes at [Σ] and [sp] outside [P]. *)
Definition ACP (Σ : rts RT) (sp : Z) (P : Z -> Prop) (m m' : mem) : Prop :=
  forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) sp (bv_unsigned a) -> ~ P (bv_unsigned a) -> m' a = m a.

Lemma ACP_trans : forall Σ sp P1 P2 m1 m2 m3, ACP Σ sp P1 m1 m2 -> ACP Σ sp P2 m2 m3 ->
  ACP Σ sp (fun x => P1 x \/ P2 x) m1 m3.
Proof. intros Σ sp P1 P2 m1 m2 m3 H1 H2 a Ha Hn. rewrite (H2 a Ha ltac:(tauto)). exact (H1 a Ha ltac:(tauto)). Qed.

Lemma ACP_weak : forall Σ sp P P' m m', ACP Σ sp P m m' -> (forall x, P x -> P' x) -> ACP Σ sp P' m m'.
Proof. intros Σ sp P P' m m' H HP a Ha Hn. apply H; [exact Ha | intros Hp; exact (Hn (HP _ Hp))]. Qed.



(** The lib's cells (client statics) across [ACP], when [P] misses them (ENV_LIB (a'): genvA's [LIB_A]). *)
Lemma ACP_lib : forall Σ sp P m m', ACP Σ sp P m m' -> L_libA.LIB_A m ->
  (forall x, in_ranges D_libiface.LIB_FP x -> ~ P x) -> L_libA.LIB_A m'.
Proof.
  intros Σ sp P m m' H LB HP. apply (L_libA.LIB_A_loc m m' LB). intros a Ha.
  apply H; [right; left; exact (lib_staticA _ Ha) | exact (HP _ Ha)].
Qed.

(** A lib cell is not errno's. *)
Lemma lib_not_errno : forall x, in_ranges D_libiface.LIB_FP x -> ~ (D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4).
Proof.
  intros x Hx H1. pose proof (lib_errno_out _ Hx) as LE. unfold ERRNO_IV in LE. cbn [outside] in LE.
  unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A in LE. lia.
Qed.

(** An interceptor's post ([rt_pres_ex] at its sp) as [ACP] at the caller's. *)
Lemma ACP_of_pres : forall Σ sp sp' d n m m', rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp' d n m m' -> sp' <= sp ->
  ACP Σ sp (fun x => d <= x < d + n) m m'.
Proof. intros Σ sp sp' d n m m' H Hs a Ha Hn. exact (H a (aclient_sp_le _ _ _ _ _ Hs Ha) Hn). Qed.

Lemma ACP_of_pres0 : forall Σ sp sp' m m', rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp' 0 0 m m' -> sp' <= sp ->
  ACP Σ sp (fun _ => False) m m'.
Proof. intros Σ sp sp' m m' H Hs a Ha _. apply H; [exact (aclient_sp_le _ _ _ _ _ Hs Ha) | lia]. Qed.

(** Client memory below [sp] lies below the stack's low bound. *)
Lemma aclient_low : forall (Σ : rts RT) (m : mem) usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> a < usp -> a < lo.
Proof.
  intros Σ m usp lo a HA L1 L2 L3 [H|[H|[H|[H|H]]]] Hlt.
  - lia.
  - pose proof (client_static_range a H). unfold SEGTOP_A in L2. lia.
  - destruct H as (p & n & Hin & Ha). destruct (af_live_range RT AF Σ m p n HA Hin) as (_ & E & _). lia.
  - destruct H as (f & k & Hin & Ha). destruct (af_frames_range RT AF Σ m f k HA Hin) as (_ & E & _). lia.
  - destruct H as (f & k & Hin & Ha). destruct (af_frames_range RT AF Σ m f k HA Hin) as (F0 & E & _).
    pose proof (af_sp0_range RT AF Σ m HA) as SP.
    pose proof (shad_mono (f + fs_size k) USTACK_TOP ltac:(unfold STACK_WIN in *; lia)). lia.
Qed.

(** A write in the stack below [sp] keeps the client's bytes at [sp]. *)
Lemma ACP_munch_low : forall (Σ : rts RT) (m m' : mem) usp lo L H, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo <= L -> H <= usp -> munch [(L, H)] m m' ->
  ACP Σ usp (fun _ => False) m m'.
Proof.
  intros Σ m m' usp lo L H HA L1 L2 L3 HL HH MU a Ha _. apply MU. cbn [outside]. split; [| exact I].
  intros [H1 H2]. pose proof (aclient_low Σ m usp lo _ HA L1 L2 L3 Ha ltac:(lia)). lia.
Qed.

(** The shadow of a byte of a fake frame is client memory. *)
Lemma shad_fframe : forall (Σ : rts RT) sp f k x, In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 -> f <= x < f + fs_size k ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp (shad x).
Proof.
  intros Σ sp f k x Hin Hf Hx. right; right; right; right. exists f, k. split; [exact Hin|].
  pose proof (fs_size_mod64 k) as M. unfold shad. Z.div_mod_to_equations. lia.
Qed.

(** A byte of a fake frame, below its last 8 bytes, is client memory. *)
Lemma in_fframe_aclient : forall (Σ : rts RT) sp f k x, In (f, k) (rt_frames RT Σ) -> f <= x < f + fs_size k - 8 ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) sp x.
Proof. intros Σ sp f k x Hin Hx. right; right; right; left. exists f, k. split; [exact Hin | exact Hx]. Qed.

(** The template's addressability across a change that keeps the client's bytes outside it: its shadow is client
    memory (the fake frame's), and the shadow lies apart from the frame. *)
Lemma acc_tpl_keep : forall (Σ : rts RT) (m m' : mem) sp P f k T n, acc bsegs m T n -> ACP Σ sp P m m' ->
  In (f, k) (rt_frames RT Σ) -> f mod 64 = 0 -> f <= T -> T + n <= f + fs_size k -> 0 <= n ->
  (forall i, 0 <= i < n -> ~ P (shad (T + i))) -> 0 <= T -> T + n < 2 ^ 47 -> acc bsegs m' T n.
Proof.
  intros Σ m m' sp P f k T n H K Hin Hf H1 H2 Hn HP T0 T1.
  apply (acc_keep_shad m m' T n H). intros i Hi. assert (Sr : 0 <= shad (T + i) < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  apply K; rewrite wa_unsigned by lia; [| exact (HP i Hi)].
  exact (shad_fframe Σ sp f k (T + i) Hin Hf ltac:(lia)).
Qed.

(** The interceptor contracts seal_open calls. *)
Hypothesis SLC : strlen_icontract RT.
Hypothesis MSC : memset_icontract RT e_memset.
Hypothesis SRC : strrchr_icontract RT.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The template's first 11 bytes, and the name's. *)
Definition TPL11 : list byte := gz_bytes [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88].
Definition NAME11 : list byte := gz_bytes GZIO_NAME.

Lemma TPL11_len : length TPL11 = 11%nat. Proof. reflexivity. Qed.
Lemma NAME11_len : length NAME11 = 11%nat. Proof. reflexivity. Qed.

Lemma TPL11_nz : ~ In (Z_to_bv 8 0) TPL11.
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

Lemma NAME11_nz : ~ In (Z_to_bv 8 0) NAME11.
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

Lemma NAME_noslash : ~ In (Z_to_bv 8 47) (NAME11 ++ [Z_to_bv 8 0]).
Proof. vm_compute. intros H. repeat (destruct H as [H|H]; [inversion H|]). exact H. Qed.

(** strrchr(t, '/') on "gzio.000000" is NULL. *)
Lemma memrchr_name_null : forall P0 r, C3_MuslStr.memrchr_resA P0 (NAME11 ++ [Z_to_bv 8 0]) (Z_to_bv 8 47) r -> r = Z_to_bv 64 0.
Proof.
  intros P0 r [[-> _] | (k & _ & _ & Hk & _)]; [reflexivity|].
  exfalso. apply NAME_noslash. exact (nth_error_In _ _ Hk).
Qed.

(** From __wrap_mkstemp's entry to musl's open: seal_open's frame, strlen(t) = 11, the six 'X's, memset(t + 5,
    '0', 6), strrchr(t, '/') = NULL, and the tail call of open(t, 577, 384) with the caller's ra, s0, s1. *)
Lemma mk_seal : forall (Σ : rts RT) (PM : Model -> Prop)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp T fT : Z) (kT : nat) (cf : config),
  fdfs_only PM -> mat_stable PM -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> shad USTACK_TOP <= lo ->
  lo + RT_STACK + 128 <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  In (fT, kT) (rt_frames RT Σ) -> fT <= T -> T + 16 <= fT + fs_size kT - 8 -> T mod 8 = 0 ->
  bytes_at bsegs m T (gz_bytes HW_TPL0) -> acc bsegs m T 12 -> rng_class RT Σ T 12 ->
  ASTA RT Σ PM (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                         s11 t3 t4 t5 t6 F fc HW_MKSTEMP m)) cf ->
  cps bsegs (eq cf) (ASTA RT Σ PM (fun ms => exists (m4 : mem) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                                                  (F' : bvmap 5 word),
      ms = entry_st ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz T) (wz 577) (wz 384) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3' t4' t5' t6' F' fc D_iface.e_open m4
      /\ ART RT Σ m4 /\ mem_inv bsegs m4 /\ wmono bsegs m m4 /\ stk bsegs m4 lo usp
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m4
      /\ bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])))).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessMkB ()) [] "#Dd~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5p'6g0000p,2RTO1g001Ap-0pB1000g0027S1!s-$ZS11g0038S12Q!s%1g003]S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg004BQ!tn$4nS1;!te$!t]&<O1Q1:O2S1=Q10Q11Q17O1!s;$g005S!s;'!u$$>O1S1?O1!uu%S1@g0065S1AQ!s%'g006SS1Bg0072S1Cg007gfV!vX$9>fW!s/$:US1D!vp$fYf8O3g00;fS1Eg00=8S1Ff9O2S1Gg00>KS1HQ1Ff:f9f8O4g00?[S1Ig00@7S1Jg00@TS1K!ss%\O2g00AhS1LO2f:O2Q!sP$C?S1Mf;!s5'DUS1Ng00EeS1OO1f<!s?'G=S1PQ1Pf=g00GZS1Q!sv$I0S1R!vQ$!wm$SO1S1TO2!s^&!sV$Q1RQ!x=%UO2Q1O!s^%NS1V!v1%IhS1Wf>Q1U!s@$JHS1X!um$JfS1Yg00K=S1Z!v`$BO2S1[g00K]S1\!s9%f=f<!ur$L=S1]!ub%bO2O3Q1If>f?!tW+@!t0$Q1JQ1Pf?g00MTS1^f>O1O2!tr$!x4$_O2O2Q!tj$Q1WfAQ1_O2Q!t`&NiS1`Q1FfEfBg00P<S1ag00QPS1bO1!tT$RkS1cQ1FfFfCQ!v9&2Q1;!yj+dO1S1eO1S1f!sW$T:S1g!u,%hfDQ!s<&UQS1h!s<%ifhQ1Vg00VcS1ig00WjS1jfgg00Y@S1kQ19fFO2fffefdfcfbfaf`Q!s>%EO2f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIg00YffHOSO2fBO5g00[!zK%p,2AFfjfIfEfDf@f7O8g00\aS1l!vL,E!uh$!xx$m!vT&!wC$MfE!vu%!sR-FQ!sJ3F!xn$]<S1nQ1F!sP$CfEO2Q!v$'lfkQ!ux$^LS1oQ1@!s%$o!~%'!s/~!s/-=!s%$!u?%if>Q1jfy!w4&XO2fxfwf<f;f:fsfr!s>&WO2!s0%!v=$;!#5X1!s8$4O1S1pO1S1qO1!s$-2S1r!sb-!s_2!y]$sO1S1t!sX/uf9f8f7f6f5fjfifhfg!y404f3f2f1f0f[g00^fS1vf=OSO3!uN$!#4'%{f=!s7&EQ1Ff=O2S1wQ1lg00`9S1xQ1FfZ!sJ+H!sJ$fYfXO4!sK%aKS1yf{fX!x^$l!};&X!u=$<O1S1zO2f0!xa$biS1{f0!sF,;!sI&|O1S1}O2O2O2i201xpB0120!tF$5Q!}A%=fWQ!}<$cES1~!#3Y$cbg00e>S20!tK$Xg00e^S21Q1AO1O3O3O1S22O4!t$%!t-'12F'!t/$1O2i223t6!s5%!sC$33t5!s5%3O2i243t4!s5%4O2i253t3!s5%5O2i263a7!s5%6O2i273a!sq&7O2i283a!sq&8O2i293a!sq&9O2i2:3a!sq&:O2i2;3t2!s5%;O2i2<3t1!s5%<O2i2=3t0!s5%=O2i2>2m4!s4$>O2i2?2ms!s4$?O4O3f0!}2,H!}24I!wO$f>!~J-ofNfJ!~N$<O8!x0${Q1XfJ!}~&!x=$JQ1^fI!z4$23Q1JQ!#9d&oO2Q1L!~S&g00g[S24Q1IQ23!{/7!s%/S!{g/S25!s/'6O1S27!#7u%MfJ!t'%!#<I$YQ!#8p%AO2S28Q!#8k%Af1f0O4S29g00h5S2:!tl%qO2O3Q!t_%1PfMQ1^fLO1O2f2!#8}'2f!uL$;fMO2O2!#=k$i2@1npB112@i2A1p!s1$A!yV%!v@,K!v@/KQ1^fJ!v@%<!v@/p!v@/!tZ&2<Q!uX-K!uX128Q29Q!u9'r!u91NQ1^fM!t5%=!u<'2;fN!u3,!u-%!u%,Q!#6e-!xD$!#6e%qfpQ1iQ!#6`~!#6`R~!#6H%]O2f}f|!#6`%xfw!s>&\O2Q1rQ!#5P/ofnfmflfk!#5Z,!#5P+`Q!#5K5p+01A!#5&'w!s+$xQ1Ff_!#5?2^f]O4!s7$y!s[%]!#5=/]Q!#55&Q!#50&]Q!#4x&!#4s%_!#4s/\Q!#4?2!#49&!#42&!#4'&!#3|&!#3u&!#3n&!#3g&!#3`&!#3Y&!#3R&!#3K&!#3D&!#3=&!#37&!#310!{0$M!{0+2=!zz/s!zz7=!zz/N!zz?u!zz1QQ1^fP!zz%>!zz-Q!zz?!w0'OQ1^fN!sc%?!tr/t!tr7?!tr/O!tr?v!tr1RQ1^fQ!t5%@!tr-R!tr;!|l0NO2S2A!|o+uft!|o~!|oWp+01C!|Z&aO2p+01B!{>%!|x%|f{!sD&`!|x6sfrfqfp!}$0!|x,d!|x;E!|x7c!|x3bfa!|x/Efa!|x0a!|x$S2B!|{0a!|{$S2C!|~-c!|~0`!|~~!|~WIQ2>!z}/v!z}7@!z}/R!z}?y!z}1UQ1^fT!z}%D!z}-U!z}=l!sd,SQ1^fRO1O2!tN/S!tN?z!tN1VQ1^fU!#<P-2;fV!tK9!|H0RO!#:6+yfx!|E~!|E[G!|#&e!|E%F!zc%!|E$!|P$p+01@!sJ&d!|K6wfvfuft!|S0!|K,h!|K;I!|K7g!|K3ffe!|K/Ife!|K0e!#:E4e!#:E2g!|E0d!|E~!|EV!{~&D!zV/U!zV?}!zV1YQ1^fX!zV2Y!zV9g00iJ!wF%,2AFf|f[fWfVfRfIO8!sy,WQ1^fV!#VS'2!s%F;!s%'!s2/!s%D!#VN$2EO1S2F!s2%G!s,%H!#Gh-O1S2I!s71!s$7S2J!v`&!u'J!u45!s%I!#IG&!s$]S2KfWO2O2g00jdfWO1!u-$mQ1^fWO1!s>$lAS2LfZ!#Z\%IQ1XfZ!s0'!s;$S2M!s4'Wf\!s9$!xc-000Q2Lf\!#[y%!sf$\!sf,UO2S2N!sf,^!s9$!sf5[!#M~%!sf$[O2S2O!s['mO2S2P!si,]!s9$!si21A!s%020g00m2S2Qg00m^S2Rg00nJS2S!#RU$o3S2T!s1&\S2UQ!s%'g010;S2V!v\%WO1S2XO1S2YO2S2ZQ!sf$Q!sa$Q2WO2S2[!s:1UQ!sb$2S2\!s9'VO2S2]O3S2^O3S2_O3g010ZS2`O2Q21Q2QO1!s:$1FS2a!s5$g011fS2b!sf$b!tv$12DS2cQ1AO1f2!s;,bS2dQ1Af4O2S2ef5Q!sJ&O4S2fO4f1!sQ%!s='f3!s6'!s\$5O2S2g!s\1hO4O4g013@S2i!s<$g013^S2jg014BS2k!s;'4mS2lg015LS2mQ2mg015lS2ng016LS2oQ!sQ&Q2lQ!sG$Q!sB$70S2p!u5%7[S2q!wy$!xS$rg018>S2sg018eS2t!sA$|O2S2u!tb$9HS2vO7g019hS2wQ2mO1Q2j!t77Q!tN9Q!tI':JS2x!v$$!t4%2!#Y?$2yO2S2zQ2uO3S2{Q!tZ$:mS2|!sR-!#3Y%2S2}Q!u6&!~i:26!}G3~O1S30O2S31O3S32O4Q2vO7Q!uD^!tR'XO2S33g01;PS34Q2z!t&h!vC/3O2S35!t>'UO2S36O3S37Q2sQ!vA&{!sE'_O2S38O3!tTg32!t0$!wq+!wE%39!t&4!sk@!tu$!s[+S3:O8!s$'g01<7!sb,nO2S3;g01<YS3<f0f2g01=KS3=g01=eS3>g01>ES3?O2S3@Q1VQ!s9%ef0f2O2Q3?O3dg01?Q!wa%f!x\$AO4S3Bi2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1pB012Ei2F4__x!#=s$Fi2G4__x3!s4$Gi2H4__x!#]o$Hi2I4__x5!s4$IQ!#5x11IQ1mf4O2S3C!#<~%4!~n$3DQ1Jf3Q!zc%EO2!#R@%!sB$F!sQ&3!xl&G!#m;%6f7O2S3H!xd&I!#7q%Jf6!sn&Jf5!s:&Pf5!sc&Kf6!#7l0!s+812E!s+$F!s+$G!s+$H!s+$If0Q1^f\O1f]!#J+&p+01CO2f`f^f4f;f?fMfUO:i2J7__arith!vs$Ji2K7__sat17!s7$Ki2L!s7&8!s7$Li2M!s7&9!s7$!#;K$PfZ!u4$f\O2S3LeQ3Lg01@0Q1Pf\g01AJS3MQ17O1S3NO2S3O!#:|%_O2Q2OQ!#<:-]!#<:9]!#<:-]O2Q!#</-_!#</5g01AhS3P!#45&!#@~$3Q!#6U$3R!x0%Q3QO2S3SQ2P!s7%g01BPS3TQ!sP+U!s~'S3V!s/'W!tJ&!sd%!s[$mS3Yg01CIS3Z!sc%f1O3pB0000i2N2Ha!z2$NS3[Q3XQ3Y!si'U!#D\/NS3\Q2Lf^!#>:-^O2S3]Q!#>/-`!#>/5f2Q!}B$CmS3^g01DSS3_!tu'O2S3`Q3SeS3aO1S3bQ3V!{`,20Q2QQ2RQ2_Q!#<r0S3cQ!#<p%Q!#<k,!#<'-dQ1Af3O2S3d!#<L$!s7$!t@$eO4Q!#;x%!#7l^!#G0U!s5%sO1!s$GS3fO2S3g!#6O,dO2S3h!#5m'i!#7Q`!#8[$!uCP!s%F2~!uQE!s$3S3jO2S3k!uP+l!#;Qf!s+%!#>8&27O2S3mO3!ui'TO2S3nO3S3oQ2sQ35!#;Fg!wu%}!u@+p!su'g01E4S3q!szV3!sz$!uE$!#=k'!#4c$rO3S3s!u/+!sl@sQ34g01EXS3t!{,,!#34$uQ19O3S3v!sq&O7!#<^&Q3;Q3B!#;H$!#;<$!#;3$!#;'$!#:{$!#:s$Q!#:Q-3f!#n6,1!#9>%wQ3j!s;'!#:;$!#RB$!wP$x!sW'3f!#;4$y!#U'&XQ1Pf4!uh&z!#;-$3zQ3!#6]3!#:/@f0fafdfcfGfUfVfXO!#9G$J!#9'$!#9S$!#9H$!s8%i2O!#9N$20!s7$Oi2P!s7&1!s7$P!to,3O!te&O!te&eO!$&P%g01F;S3{Q19!#{;%3!#e{$3OO3!vK$lQ1If]!#jw2!sl$O2S3|g01FeS3}p+01Cf_f]f\f1fO!#77%_O2Q3]!#:M/`!#:M9`!#:M-`!#:M1b!#OV9_!#8B-_O2!#8?/a!#OHB!#7i+!#N:1YO1S3~O2S40!sB'[Q2]O3O3!#8:%!s`:3~O1S41O2S42Q2^!sU+!#8i&O3S43!#8k13ef!#8v84Q2eO4f3!#Mm+!#8iD!}xW!#KU+dO!u1$4!#F_/!}oB9Q34!~]&44Q36O3S4!#4[&!#JSbr!#4]/!#5Q`3Q34!#6E+S46!su`45!#Kr,!#5R'}O3Q38O3S47!u&h!t3$44!sr3!#7MW5!#K|048!xFG!u>+!#6q+!#6sN!#J`$Q!}&/!#3W$3f!z#$9Q1{f1Q3GO!#75&mf3!#JI'2O2S4:!#7L%6!#7L$4;!#JI%3!#J$$!$8L%If4f7O!#tT%f5f6O2S4<Q1{f6!sV&5!sF%!sV$!#JMZf0fbQ1^f`O1f5faf4f8fCfQfRO!#IR$Ji2Q!#7&$33!s7$Qi2R!s7&4!s7$Ri2S!s7&5!s7$SO7i2T2H!$07$T!s+$0!wF$|g01HQS4=!#dy&!#KZ%Q!$;z%!#Ki&_f1O4!u--0!#ks&!$C`+!#r$+f0f2f1O5S4>!wV'Ifc!wS%?Q1If1Q1Pfd!#6l%S4@!wy,4!#8R'f3O2O2g01IfS4Af7f1O1!$A|&!tQ%S4BQ1:!wT'Q3{Q19f0O2S4!u7${Q4Cf4O2O2f7f1f;!sG&!tT$DQ2Lfh!#Og$4E!#8$%hO2!#9:/j!#9:5S4FQ2Lfj!y>&G!sa&j!#9@1l!#9@5S4HQ2Lfi!#L,$4I!sa&i!#9F1k!sF&J!sd3K!{H1!#9O3!#9<+Z!#9<>42!#9E0XO2S4L!sX$S4M!#9B5!#K+8!#9:/5Q3dO4!#`y&Q2h!#`4-!#`g-!s+%f!sE/!#`_/4NO4S4O!#9v~Q15!#9v$P!#9vT!si%qO2S4Q!#9sh4Q!tT$!#7onP!#:gl!ug&eO2S4R!#7z'S!uhaR!#K0/S4T!#9hB!#9;H3!#9;f!#\m9lQ!#9;%!#3V$!#3v%w!s0%2f5O2Q3FQ1If6f4O2S4U!sY$!#8h%3K!#8Z\!#\%&f9f:fk!#4p%5O2S4Vflf4f7f8fMf\O:!#8h$!#8]$!#8R$!#8G%2f2Q4DQ4EQ4FQ4GQ4HQ4IQ!#3S-!~I&!#D^63dO4S4W!}EZ!w~I!#BW'O7S4X!xz+4X!#N6YlQ1If0!#85$Y!w{%2!w{%!s@$!s4$S4ZQ1{f2!#9Z$!wI;f0f9Q4Vf:f4O4!w#=O3!#<D-g01J?S4[!tZ,5!#:q+!yT$!sN%f8f7O3S4\ei2U2HP!s<$Ui2V2Hb!s2$V!s+$Ni2W1!s7%Wi2X1!#]C$Xi2Y1K!s1$Yi2Z1!sd%Zi2[2mB!s2$[i2\2mA!s2$\!#=B5!#=0'4?Q4@Q4BQ4\!zU:W!s+$X!s8-Z!s+$[!s+$\!u_+Q1X!#<l$]!#O&%f!#=t$^!#|3+_Q1^f^!$,H$!#z6%2Kf_O2Q4!sk'2BQ1Pg01KRS4_Q1Pfa!#Rr$_O2!#zbV!#{jG4`O2S4a!#>s%aQ!$2~$O1f7!u-&`Q1^f_!u-+g01KoS4bQ1Pfb!#Dy$_O2S4c!u=$!#`L$_Q1XO3S4dO1S4e!s<'Pfc!#3$$f!u\%LPS4gQ1_Q4_Q4f!#E?'W!s3,O3!#>>&hg01LmS4i!sC'S4j!#d[%!s4%k!#V',WQ1Pfd!#31$l!sF&m!uW&m!#@f/S4ng01MTS4oQ!sQ+p!t#$!u:$2S4q!t#$!s7%!t#$e!#Fy$r!sT&s!x9%4s!sV$!t#,tg01N;S4uQ!sQ+vQ4d!v'&!xM%ff7O2S4w!xP&X!uf,xg01NaS4yQ!sD&S4z!sd,!tW%gf8O2S4{!sd%4{!sd,|!vq$!s?%S4}!sY,hf9!ww+~!tV$bfh!#BR$50!x/-m!x/%51O1S5!#Wo%fiQ1PQ4gQ1mQ4_!#CQ%!ww$!s2+!tP+53Q4i!#Ct&54!wp'!s4$5!wp/fj!s<&6!wf%56!#VP/S57Q4o!sK+8!so$!tk$2S59!w`'mQ4!|_&4J!wL15:Q4u!#E+&5;Q51!wF+fl!#X#%!w<,5<Q4y!s>&S5=!sT,1Wfm!s<$fm!sS,>Q4_!s=&S5?!sM&n!s6&@!v{&p!w3%5AQ!{n'fq!ve'_Q4_fq!{^,!s2+!t2,BQ4i!s=&S5CQ!{L1f!yn&5D!vZ&D!{B15EQ4o!sK+FQ!{11fs!s?&G!vY%5G!vY2HQ4u!sK+I!zy/ft!zo45JQ4y!s>&S5K!zi/fu!s<$fu!sS,LQ4_!s=&S5M!sM&v!s6&N!vY&x!#K,$5O!zV-U!zV&PO1S5Q!vo&y!vo'UQ4_fy!#KD%Q1W!s2+!tH,RQ4i!s=&S5S!zV'!s4$T!vz0z!s<&U!vz&U!#LC/S5VQ4o!sK+W!so$U!zV&X!w,'UQ1Wf{!sJ&Y!w,&Y!w,2ZQ4u!sK+[Q5P!w,,|!#`>%!w,-\Q4y!s>&S5]!sT,1Wf}!s<$f}!sS,^Q4_!s=&S5_!sM&~!s6&`Q1Af5Q3=Q3^Q!#qH$!vW&5TeS5aO1S5bQ1lQ!#:q'!#Qg$5cf=!s\1!z~%4keS5dO1S5e!#;Y+8!v\$f8!sK&S5ffE!sc1!#3J$55eO1S5g!s`,@!s`%@!sH&S5hfMQ!t-%i!sL,HO2S5jQ1{fH!t1+kp-0!s%%!uh$!#PEL!s8%L!s/%g01OGS5l!s1%P0S5m!si$RQ2EO1O2S5nQ2[O3!s]&!sO$Q5nQ2\O3!s4'!sX%_O2!#QI%O3O3S5o!#QT,!#Pw&!#PuE6!#Eg$5p!#Px+!s+%dQ1Af6O2S5qf6!#P],5r!s5/!#Q?4!s+%g!sZ1sf6!#dA$6!#dAdg01PYS5t!sB7f8O6S5u!#P-C34Q38!#P|Lj!tV:Q=S5v!#OoU8g01QaS5wQ3!$/D&O6S5x!tW,!#S|?!#c<&4PO3Q5w!s7%g01RHS5y!t/%Q39O3Q4Q!$0L'O8S5z!u_C!#sL\!#S$+!w_:9O6S5{!$3Rg4RQ44O3S5|!#y_+2JO!$5`g!$48-5|Q!$4,,S5}!t$+!xc:!v]:!v0::O6S5~!xYH9!u\&4`O2O3S60!#l$+!$6L+}O2S61O3S62!#Td+6!#Tfbi2]4__x6!s4$]i2^4__p!$3Q$^i2_4__p!#N<$_i2`4__p!#Nx$`!#6+>1lf6Q1{f5!#83'dg01RkS6!#9Z&64!#IT+2f6O2!#@k'f3O2S65f7!#<m+!#7^+6O2S66!#Ec$!$30$!sb$!$H>'Pf4!#:E$67Q!$3j$lf=Q1{Q1Pf6!v|$S68!s^$!$NY'Q!tb'!s+D!#Vk=!s+$]!s+$^!s+$_!s+$`!$W4$1Pp+01DQ1z!u^$fK!tX&!u=${fTQ1f!u6&XfJO2fJfTQ1^p+01BO1!#wd$K!sh$f1fPfSfQfrO>!#Sb$i2a2H!#y]$ai2b2H!#i2$bi2c3H1!s?%ci2d3H1!s@%di2e2r2!s2$ei2f2q!s2%fi2g3H!$51%gi2h3H!$5O%hi2i3H16!s3$i!sk'j3H1!#U6$ji2k2r!#zx$ki2l2q!s2%li2m3H1!#k5$mi2n3H1!t:%ni2o3H1!sM%o!tr'p2H!#kr$pi2q2r!u2%qi2r2q!s2%ri2s2H!tp%si2t2H!to%ti2u2H!tn%u!s+$bi2v2H!tm%vi2w1r!s1$wi2x1q!s1$xi2y2H!tj%yi2z2H!ti%zi2{2H!th%{!s+$ai2|1H!s1$|i2}2F!|F%}f0!$MB$2Kf`O2Q4cQ4hQ4jQ4nQ4pQ4tQ4vQ4xQ4zQ4|Q!#Mb$!#MQ$50Q53Q54Q57Q58Q5:Q5;Q5<Q5=Q5>Q!#J0$!#I~$5AQ5BQ5CQ5EQ5FQ5HQ5IQ5JQ5KQ5LQ!#G#$!#Fu$5OQ5RQ5SQ5VQ5WQ5ZQ5[Q5\Q5]Q5^Q!#CJ$5`!s+$bQ5cQ5eQ5fQ5gQ5hQ5iQ!#A2=!#A/9g01SHS6:!s1%T1Q1AQ3M!$BU&6;Q2ZO3S6<Q!#@E@!#i+x!#:P%Q!#:PA7O6!#9CD!#<B[!#@3CPQ34!#8%&fO2S6=!#j<h!#;v%KO2!u|$R!#;|I!#gy,!#;DP!#@YH!u_&zO2S6>O3S6?Q2sQ60!wj+{!#:kf!#:U$!#:M$!#:EB!#9J&4O!#h[$!#:105!#:1$65f6!#:#/f8!#:w%f!#P;$!~_$5O2Q!#i6$!#:4%!#89$68!%6|%!#9Yk!#9S3{Q69!#9V+}!tb'1XfT!#9S$J!#SK$JfT!#9?7sO=!vv$!#e{$a!#6<$!s+$c!s+$d!s+$e!s+$!$KU$g!s+$!$GK$i!sJ-j!s+$k!s+$l!s+$m!s+$n!s+$o!sz-!$L3$!#7-$!#7?$s!s+$!$L<$!#7h%!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#7F%!s+$|!#7;+n21110000102!s/$!s'$!#d[+!#by$zO2Q1N!s3$f1O2O1S6!#PI$Q6@!sI&!#>_%O1S6Aei2~2Hi!t4$~i301!s1$3!yl$4^Q6A!x1,30!#}z8Ffbf0fdf1O5S6B!s_&4Af3!tV&d!tV%O!#}G/30S6Cg01TRp+01Hfff3fdf2fbfafcQ1ffOf1fTfIfSQ2Lfc!#XY$6D!xr&c!#}31e!#[//!s+%S6EQ2Lfe!#An%!$N~$Xfe!#}31g!#Wn/!sa'GQ2Lfd!#]R$6H!sa&d!#}31f!#`%/!sa'!#s7,!#p[2!#pKD!#IYK!#H-+}O3S6J!#Ig/6K!#NNQ6=O3S6LQ2sQ6J!#N6'!$@8Y1P!#Xk%S6M!$/0%1!#k}'O2S6!wD%Pf1!#8n%O!#4H$!#q5AQ1^feO1fffgfV!#q9<Q6DQ6EQ6FQ6GQ6HQ6I!#u&4!#Tw$!wR,!#<bD!#:b'!v2;!y+'fO2f0!tj;f0!tl6!vV%!$N>4!#X5%!s632!#w9+2!#WO,6P!#W>F!u`C34Q2u!y\+Q!#=E`uQ!$I{8!w4E!#~N+6R!#;zJ!z>'{Q1Xf1O!#|{%1!#9,'!z8$S!#:5:f0!yn$HfW!ypD3PQ3Q!%?$&;Q1|O1O1S6TO1S6!{[$VQ3S!x}&6!#d\%1XQ!$Vk$!sH%W!#ct'6!#vH%S6Y!$V-%!$VV$6U!$VV+!uV$NS6Z!$VP/!sk,!u8$NS6[Q2L!#4}%!uj&g!#5B1i!#5B5Q2L!#4w%!s[&f!#5<1h!#5<5f3Q3aO1S6\Q6XQ!#?g2A!$3+<!#b4-_!#a7$!$W026]!#a375r!{V/!{},ef3Q2gO4O4S6^!$W+`!$fn,2EO2S6_!$-r&5O2S6`O3S6a!#7%+39Q3!u#$b!zl+c!#Za`gQ2sQ6_!su+d!#[Xk6a!#8o0e!#]de!v:&<O2S6fQ36O!}r%!$Vr'6g!u5ao!v+$f!su+h!su`6bQ!$VF/6i!#4@H6LQ34Q!$U7$3uQ11Q6T!zf%j!#;o'!#ITg!%=s$!s%2IQ!$hc$1Q30!#<'$k!s;$ff!zQ$!#C~&2!~T%3IO2S6mQ1IQ4;Q3jO2S6n!sI%!#[o$!$Ut'f7O2S6o!sr$J!s3%p!#\='!#=+$q!#3i0!s+A!#\1C!#=V$hO1fifkfl!$i'-OO2fjfGfOfYf]f^faO<!#7%$i31!$EO%6pB2131!#7:4!s>%i32!sO&7!s7$!#6r$Pfc!#\o$6WO2eOC!w+$U!s+$Y!s+$Zi332m'pB0133!#FZ26BQ6CQ!%Y]$3!sp%4!uk4ZpB1133g01V9S6rQ2aQ1?O1S6sQ1aQ1bO1Q6s!%/>%dfaf0O4i341l!tA$4fMQ1~Q1?Q1ag01VUS6tO1!s9%g01X3S6uQ20!sG$kQ1>!#vL$6vQ21!t4&wO3S6xO3O3S6yg01YHS6zO6!t?&cf`Q6yO4g01ZjfdfaQ1aQ!t1$6uQ6xf0O6Q1l!tl,!sE'!%2'%!s=%Q1Pfag01\MS6{g01\mS6|!u&%!sS%2O1S6}O2S6~Q6uO4!s_-Q6~Q6{Q!sV%6u!sQ$70O2Q6x!%2=$!t6,efb!tM7eQ1PfbQ!t-$71!t-/eQ1PQ71Q!sv-!%7z/`O2S7!%7}'p+01Hp!%6G$!%8'~!%8'WU!%7_%sO2S73p+01!t~$S!%8-+Op+01N!sM&rO2S74!%812p!%8e'p+01Dp+01Cp!%B@'p+01@f~f}f|!%8F,v!%8F:W!%8F6u!%8F2tfs!%8F-WfsQ1!#QB,s!%8F4s!%8F2u!%8F/r!%Ae~!%AeU!te$gfd!zX7hQ1Pfe!zX&5!zX/h!zX$5!zX1!s]'iQ1Pff!s]&6!s]/i!s]$6!s],!{50dO2S77!{5/Lp+01K!{5~!{5[Y!zf&w!%@:$X!y2%!{2+Sp+01R!sJ&vO2S78!{27Jp+01Ip!}n+p!{F@!{;-z!{;;[!{;7y!{;3xfw!{;/[fw!{;0w!{;5w!{;3y!{;0v!{;~!{;\kQ1Pfh!zE$!zB/l!#>g%i!s@%!zI+g01]MS79Q6sQ6y!#:q+nfkf0O4p!#:l$9!#;:+!#9{+mfj!s='!sn%kflfmfkp+01Np+01Mp!{3+!xfUp!#5-,{fzfyfx!%Fj7cfaQ2Lfk!#\5$7!$`/$Xfk!#\51m!#\567;Q2Lfm!#Wx$7<!sa&m!#Mq1o!#\567=Q2L!$;^'!s^$l!#Mt-5@!sW1!#C|%!$MZ=!#UG+7>!#L[f!#[G&3mO3S7?Q3n!#I<%!$eK'7@!#\:Q!${F+7O1S7AO2S7B!s|2!#GOHS7C!#G-+!zX%0!#FA,1O2S7!#Yo$Pf1Q7A!%H/$!#Ej4S7Ef0fpfqfcO!#up$!#U46!sn%m!sn%lO2eQ7:Q7;Q7<Q7=Q3RQ3WQ3[Q!%'?$!$?}%7!#b4&n!#S;1p!#aQ67GQ!%&o'!xR4dQ1A!uI%H!#sACl!#YCI5Q34Q!$yy+!w;BS7!#\{$IQ6M!#J[$7JQ!$ic$!%-<0ES7Kf0fsfeO2!vm-Sp!#Hm9p!#Hb&fl!sq$!vx'!#Y@'2GO1S7LO2S7M!#Y3+7L!#Y31!sH%N!tZ'S7O!s/'P!#Y3/7L!#Y337Q!#Y3/!sk,!#Y3%7RQ2L!}{&!xA&o!~@2q!#Y367FQ7GQ6\Q7OQ1!#XUB!$vq'41O1S7SO2S7T!#yv,!$wSE7SO1S7UO2S7V!#YS?^O3S7WO3O3S7X!$wz67Y!z:+!#Y-D!#X#D!#WRD!#Vra6_!#aP07Z!t?D!#V~C!#VQD!%,D+!sj<!#VF+!$]P:6!}]H!#V`,2GO1O3S7[!}p'!#Vb/!#Vfu6kQ6lQ6mQ1If7f3O2S7\!#5g%7!#VY%!~n$]!#70+7!#70,8O2S7^Q!#W?$!s3$_!sO$Jf8Q30O2f9O2S7`Q1!%tl&!sJ$a!$FH$7N!|d3!s+J!#VrIpO1fqfsft!#Vr-WO2frfOfWfafbfefffhfi!$3B&p!#Vk?!#4|&!uB'k!#D:$k!u?&efdOYg01_FS7bQ1F!#Hp26sQ6s!#G\+2Q1j!#G3$g01`US7cO2S7d!&&m&Pfo!%0u$7!%a1%Pp!#Ov'p!#At'!#Gt%nO2S7f!sa'XO2S7gQ7fQ7g!#B-ig01b0S7hf1!#H-%g01cFS7iQ20Q!%{X,Q1Jfo!#<7$oO4Q21Q28O1S7jO3fqf1!#H@%xQ1F!s5-EQ1F!#;G$k!t$%dXS7l!s;$Q7eQ20g01elS7mg01g?S7nQ7Uf0O2S7oQ20Q!s>$hRS7pp+01JO1!s;%Q!s6%K!s62QO1Q21Q7m!&'1%3O3O4!#I{%1fpQ7e!#I&-i354junkpB013!#Hh%33O2i363ms!#\/$6!#Lm%!#TU&l!wv%!#F]A!sS&k!%fV-p!#FgZg01ieS7qfn!we%i!yz%!tg&PQ7fp!yS6p!tj1!t`&m!t`%!#HSgQ7qfpOSS7rf0O3S7sQ6r!tf,Q!t@&o!{G>p!tr+!u;&!#J@jQ7qfqOSQ1iQ!}dL!}T/s!}T&t!u3%!#ZW$p+01Rp+01Qp!w>%4Q7g!s+%p!#L[tQ!}F-Q!}A8s!}A%sO4Q!}9$u!}91!s5+!}/$Q!}&+t!|@'o!|I0N!|Y2O!s62U!|i@tQ7t!|i/!|a3!|Z%S7uf0O!$Gw$?!#U/$O!$HW$!$/6$?!ww$s!wzYr!wz&v!wz%!wu3!uJ$!zR&qO2S7w!x+$w!x+&!#Q\n!x%Er!x%%r!x%'t!x%1t!x%:v!x%9M!wq2!x93T!x%@sQ7v!x%Gx!#HL$!#=<'?g01k?S7y!#]e+jO2S7z!#]e-!wG%!x9Sq!x9&{!x9%!x43p!#76,pO2S7|!x9$|!x9&!#Vjk!x6Eq!x6%q!x6's!x61s!x6:{!x69L!w~2!xF3S!x6@rQ7{!x6G}O4S7~!wkE1!#bR~!#bRH_!xS&}!xv%^p+01]!#bR+Yp+01X!sJ&|O2S80!#bR6!#9qAp!yD1!#bR+p+01A!#bU:a!#bU5p!ya$!#bX1~f}!#bX-af!$sm$!#bX&}!#bX4}!#bX1!s}'!#b[+|!#b[~!#b[OS81g01lSS82!~e$!yk5VQ1iQ7rO2S83O4Q7zQ7~Q7~g01mjS84!%{[+!s[-83Q7}fhf0O8Q1C!#3c%kf0O3Q6rQ1Cfl!s=$!t;,Up+01T!#AN/SQ7wp!#3C:p!#H2+7|p!#c'sQ7qfsOS!xF$5i372c0pB0137fY!#;:237!uA2!#jg%7xf0O5S85f!#X:$|i382c!#Ej$!%kd$o?S86Q1FQ7~Q81Q1CQ85g020XS87!st+!sy%Q7u!tF%!|z$i!s%$l!#7;Rt!#7;$88!}C%Up!#AO5Q73Q7g!s+%p!#g+w!#7:Dt!#7:$t!#7:&v!#7:0v!#7:888!#7:8!#A=2P!s62V!#7:?uQ88!#7:>S89!s1$6!$YT$!{79f0O2S8:f2O!}w'?O2!x8089!sb/V!sg$Q8:f3!sX,!#s}/!tH$;!sZ6!#8Q~!#8QXc!z?%!y+$O2S8<p+01bp+01a!#8W+]p+01\!sP,AO2!#8W6!#I=7p!#8k:!#8W0E!#8W:e!#8W9D!#8W1p!{C+!#8]-e!s8$!#8`-!s7&!#8c1!s<&!#8f3D!#8f-p+01A!#tF~!#tFU!#3p$!#3mMv!#3m%=!#3m$Wp!z\+p!#4~+!#>1$uO2S8>Q7gQ!s+$p!#=}Np!#4%P!#3}Dv!#3}$v!#3}&x!#3}0x!#3}9=!#3}8Q!#3m1R!s62X!#3}?wQ8=!#3}>!~X/!#}_$Q8:f5O5!$$b%!wu=3!wu3w!wu&?!#~U-p!wz1Q78Q7g!s+%p!#BoSp!wpO!wnEw!wn%w!wn'y!wn1y!wn:?!wn9R!#Hq6!s6-Y!wn@xQ8?!wnK!#Fk&!wM$1O2S8@f6O5!#7~/7O2S8A!s\/Z!sa$!#7~~!#7~Yg!#7T+F!yQ%fp+01e!#7{+ap+01`!sM,EO2S8B!#7~6!z38p!#8::!#7~0I!#7~:i!#7~9H!#7~5!zb%!#7~-i!s8$!#7~2F!#7~7F!#7~5H!#7~2E!#7~~!#7~U!#3%<5!#3%2y!#3%%C!xV%!zQ%p!w~1!#7x%xO2S8DQ7gQ!s+$p!#=AIp!#3=^!#39Dy!#39$y!#39&{!#390{!#399C!#398TO!#_?5!s6-[!#39?zQ8C!#39@!w`=6!w`3z!w`&E!w`%[p!we6!w`&yO2S8F!w`$F!w`&!#B$Kp!we]!wcEz!wc%z!wc'|!wc1|!wc:E!wc9U!#IU6!s6-\!wc@{Q8E!wc=!#7>-!#F0&!|@%O2S8Gf:!#7t1;O2S8H!s\/!#XO$!#7t~!#7tYk!#7M+J!yb%!s=$i!#7t+ep+01d!sM,IO2S8I!#7t6\p!zI;p!#805!#7t0M!#7t:m!#7t9L!#7t5!zn%!#7t-m!s8$!#7t2J!#7t7J!#7t5L!#7t2I!#7t~!#7tQ!#fQ$f0!#3:88!#3:2|!#3:%!xV&!{/%p!wy1!#3:%{O2S8KQ7gQ!s+$p!#=2Dp!#3Dl!#3@D|!#3@$|!#3@&~!#3@0~!#3@9J!#3@8W!#Hp6!s6-^!#3@?}Q8J!#3@6!wX69!wX3}!wX&L!#dT-p!w]1Q80!wN$0!wN&!#A_Fp!wShQ7hf2!wN@}!wN%}!wN&p+01@f2!wQ-!s81EQ1F!$s>$!w['2Q8L!w[9X!#H]6!s6-_!w[>2f~Q8L!w[5!#77-!#Ez&!w_%O2S8Mf>!#7m1?O2S8N!s\/!#We$!#7m~!#7mYo!#7F+N!yc%np+01m!#7m+ip+01h!sM,MO2S8O!#7m6`!v~$p!zO;p!#8%0!#7m0Q!#7m921!#7m9P!#7m5!z~%!#7m,21!s8$!#7m2N!#7m7N!#7m5P!#7m2M!#7m~!#7mZ!#32-;!#321p+01@!#35%P!xP%!wn8!#7g%~O2S8QQ7gQ!s+$p!#N&Sp!#3I]Q7hf4!#3?>p!#85$A!u>%@!#3E,Bf4!#3E1!s8,EQ1Ff4!#3E-4Q8P!#3E8Z!#Hi6!s6-a!#3E=4p+01AQ8P!y7/!w`,<!w`6!&D[%8R!uH%!#3c$p!we1!}1,@O2S8S!wc$S!wc&!#AbAp!whmQ7hf5!wcCA!wc+A!wc-Cf5!wc2!s8,!wc$5!wc/5Q8R!w:'nQ7Uf1!$G,$!wZ<\!s62b!wj>5p+01BQ8R!wj,!#7N-!#F2&!ww$=O2S8TfB!#8+1CO2S8U!s\/!#Wn$!#8+~!#8+X23!yR,!yx%2!s'$1!#8++mp+01l!sM,QO2S8V!#8+6dp+01cp!#:k'p!#8@?!#8+0U!#8+:5!#8+9T!#8+5!{3%!#8+-!tf$R!#8+2R!#8+7R!#8+5T!#8+2Q!#Hs~!#Hs[!xA+!#3D2CQ3!$GY$!w`;Q8<Q7g!s+%p!#MzNp!#3>bQ7hf7!x_$79!#}8$!u33D!#5Q%W!u6%!yu8!zV,!}'$X!uC$X!uC&!#PDPp!uH^Q7hf8!$>Z$!#5R=E!#5R'E!#5R,Gf9O3S8Y!{E0!s;$!s8$G!#5N+!v7'E!v7&Z!#5[/5!#5[1_!#5K1`!s62f!#5[=!#eZ$Q8Z!{R'S8[!#5^0!#C{%8@fF!#5T1GO2S8\!sR/!#UN$!#5T~!#5TY7!yU,V!#5T$6!#3z$!#5T&21p+020!sM,UO!#y<7hp+01!z2$!#88$p!#5e?!#5Q0Y!#5Q:9!#5Q9X!#5Q5!{8%!#5Q-!uL%!#5Q2V!#5Q7V!#5Q5X!#5Q2U!#5Q~!#5QQS8]!$U8-i393ms1pB0139!}8?D!}8+D!}8-Ff8!#?d1!s8,EQ!s3$2S8^!}?,8Q8W!}204!}22^!#Pb6!s6-e!}2>8p!~A$8W!#?g-lQ8YQ8[!}86!{8$!#6<5F!#8I,!zS8Q8BQ7g!s+%p!#NQIp!#66gQ7hf:OSO2fFO5Q!x9'f0!w}<G!w}+G!w}-If;!w}2Jf<!w}/<O2S8_!w},<!v9&H!#6>%`!x208!x22b!wz2c!s62i!x2><!u^%8`!x2'!tu0K!~71!tk%=!tk&I!tk&a!tk09!tk2!t[3d!s62j!tk>!~+$JQ8a!tk%!yj/!#Cs&!yj:J!yj-!#7{$p!#5S0Q8I!yj$I!yj&!#D7Fp!y~hQ7hf>!yj$J!#:-1KO2S8b!u\/!#Wg$!#:-~!#:-Y;!#9_+Z!#:-$:!#8W$!#:-'5p+024!sM,Y!#:-8lp+01kp!wm;p!~m1!#:-0]!#:-:=!#:-9\!#:-5!xD%!#:--!s=$Z!#:-2Z!#:-7Z!#:-5\!#:-2Y!#HY~!#HY[!v3'Mf?!#49-@!#Qv-@!u]&L!~I&c!~I0<!~I2f!~92g!s62m!~I>@!tY$Q8c!~I'!t^'A!t^/A!t^&M!t^&d!t^0=!t^2!tN3h!s62n!t^>Ap+01NQ8dO4!#4#/!#BF'!#4#9N!#4#,!}t%p!{L1Q8OQ7g!s+%p!#BeIp!#4;gQ7hfBOSO2fN!#4#1OO2S8e!u\/!#Sb$!#4#~!#4#Y?!#3X+^!#4#$>!~P%!#4#'9p+028!sM,]!#4#7!}a%op!wm;p!#4;0!#4#0a!#4#:A!#4#9`!#4#5!xD%!#4#-!z2$^!#4#2^!#4#7^!#4#5`!#4#2]!#4#~!#4#[!~5$C!~5/D!uK&P!~5&f!~50@!~52j!}}2k!s6121!~5>Dp!{p$8fO!#ds/E!tO&Q!tO&g!tO0A!tO2!t?21l!tO22!tO>Ep+01RQ8gO4!|~/!#;t&!#3\9R!#3\+!}Q&!{%2Q8VQ7g!s+%p!#<;Ip!#3pgQ7hfFOSO2fR!#3\1SO2S8h!u\/!#Qj$!#3\~!#3\YC!#35+b!w+%B!~,%!#3\'=p+02<!sM,a!#3\84p+023!wm<p!#3p0!#3\0e!#3\:E!#3\9d!#3\5!xD%!#3\-!z0$b!#3\2b!#3\7b!#3\5d!#3\2a!#3\~!#3\Z!}~%G!u>&S!|>$!}{0C!}{2m!#>K6!}{-4!}{>Hp!#g/$!t:$T!}R%!~,08p!#ZR$!~,:U!~,-!yM8!y~,TO2S8i!~:$i!~:&!#:IAp!~ImQ7hfI!~:$UO5g021o!uX%!$c7%!#ZX$XfJ!#R[%VQ7AO2S8!t`$OQ2Lp!vE%!'[P'p!#]-%!%E5,p!$<T$!%E83!sd&W!%9s,!s6$O2S8k!%9y-!t|$!%l18!tb%!%E>+!s6$O2S8l!%?}-!u`%1!'[JE!%9t%7W!&MnG!%tI+e!'Y/8g!&LcG!'Atah!%j\/!%hJe!'S'5!%8tZ!%Ga@!%me$5!%me$8mQ!'2`8!si?!s[&!%nV&7BO3S8n!%ho3!&tpiIQ3f!$b:$o!'&E$5O2S8p!#6q$Q1Pf4!%8k,3O2Q!%hw%Jf4!%8^$6!zf&Jf5!s7$!'RN$7A!zW3!s+8!%8F=!#f;%p!#=S&!$5j%!%8G+2=O2f}p!#m?&Mp!#WW&P!&uL<!tx%!sk/9O!'v6$Q8jO2eQ1:Q4AQ!'-t/2:O!'-t-!s5%J!~E%!#3@$qQ4CO4O1f@f1g023ES8r!&1B,!sR$X!sR&sQ4!&bq%4D!s>$O2O2S8tO1S8uQ3YQ8t!sk%`S8v!sh0Y!sh$!&x9%!s[$w!so%8wQ1O!sm%xQ24g024:S8yQ8wO1!s6%5US8z!uI/<O2Q!se$!sE$6jS8{!uY/<O2S8|!sH$g028AS8}Q!s6&!s$%!#4U%X!#5|1XO2S8~!#6#2Z!#6#<Z!#6#1ZO2!#5|2\!#5|<Y!#5|1YO2!#5y2[!#5yB2!%Hl1Z!'A-6S90!&\t>ef4!%zm,!%zy7!#6>%4Q3dO4O4S91!'-Iw!#4+&!%TT3S92!#5}A9!'?G/!#6#D!%zpa!%Iz$6`!tn+3!#7@Cl!%HlB!uZJ!%zt'94!'NIV!#6M$!y[0!}]'f0!$AM$1!#Ev$1f0O2S95O2Q8oQ!#6S$3G!%HN$96!s\,4!s\%5!s\%5!sG&7!#6>?!#687!#62$!#AK$!#3/%6O2S98p+01]!$55%p!#mH&OO8!#5~;8xeO3O1i3:2HrpB013:Q8ueg029_S99O4g02:;Q!#md18s!~d%!#mZ$Q4DO2e!#Fv%N!s+$Xf:O:!#w&0JO3g02;Op!#ed%1Y!&CF$!#@p%8q!s3+!#_&$!u5+K!#Ab+_O2S9:Q8l!#4%2X!%a<69;!#4m+UO2S9<Q8~!#3}2Z!%a;69=!#Cg+mO2S9>Q8k!#3y2Y!%[v69!&u[$!%[s4!%a2D!%`DJ!'7L$!#>h,!&6%M7D!'At%Jf2!#=R2!&5o,p!#<v&!yy$N!%_h?!x,'O2eQ9:Q9;Q9<Q9=Q9>Q!v'%!v$4H!&<tI5!%V</!%^GA9!'D2$If0f0!uK$!s;$A!uB&O1!u8;f?O>!#QA%:!x`&AQ6!%\x&!ze%O5g02=7S9B!#K#0;f!zW%p+01Uf1p+01HO8Q1lg02>QS9CQ1F!sI&Q1J!&^E%UO1!zk%4Q!sG&Q!#q1$VO1Q4_!sL4O2Q1l!sQ&M!tp&!sr'V!sr3M!sr&W!sr/!sL-!#XO-ZO!#g`/!#VA&!#XL~!#XLWJ!#P}+i!#QK$Ip+02H!#XL+Dp!#Xs0hO!#XL7;!xS'!#e[%p+027p!#[?'p!#RH0!#XL0l!#XL:L!#XL9k!#XL5!#Rj$!#XL-!y3$i!#9Q,P!s7&!#XL5i!#XL5k!#XL2h!$nI~!$nIT!zT%Op!#6,$!zu'X!zu3P!zu&Z!zu/Y!sL+g02?aS9DfQ!v%&\!&4^$9!+aN$4O1S9Fg02A8S9GfQp!#D>$!t<'Z!sn&Q9EQ9Ff1!#8%%!+1R$S9H!#E-+\!#US4^!#9O7I!sj&!+1V$S9J!sj,^!#FX4`!#9Y7!#:u&!+1W$S9L!sj,]!#F^4_!#9c7M!#9c[48!#9cN!&Q0'6=O3!%rnP9!$U&$AQ4Y!'Tg'2!&\`%!#9q4S9O!|~%!#[K+P!#9t=9HQ9IQ9JQ9KQ9LQ!v-+1!&T6V!&SHP6L!%v4%9FO2S9PO!'mv-9!&T`&}!&Ba$3S9Q!vUP!s+$GS9R!uG,!&SI&Q6O!tB$!vg&Jf3!za&S9S!vq7!#Df$S9Tf0!{w&^!&q?$_!w-+O!&Lo=!w%5!&Sae9P!#=kA!{b&9F!&Sa+S9U!tm5S9VO9Q9VO5Q!$ec'!#eB$R!#31%]!&>N$!#eB&g02BMS9WQ9FO1S9Xf0!#Of$!#dw$S9Y!&%Q%!$f]/!sx%S!#u2+fO2Q!sQ,!#<D/_O2S9Z!#<G-!#kr$!#<G~!#<GYO!#;x+n!#<G$Np+02M!#<G+!#<W$!sM,m!#<G8@p+02?p!#{4'p+02<p!#<`:!#<G/21!#<G:Q!#<G820!#<G5!#n}$!#<G-Q!s8$Q!#<G1n!#<G7n!#<G4!t4$!#<G/m!#<G~!#<GT!zT+!#lV&`!zT,!#EW$BmS9[Q1FfV!sH&a!#;{%\!#n7+9!&Y,$!{f-]!#=&'VQ9\Q6{g02DBS9^Q9]O1O1S9_!#Du1cO2S9`!{W/!wm$E!{W~!{W[S!{0+22O2S9ap+02R!z'%!{Z+Mp+02L!sP,1!{Z9!#EJ$p!~>+p!{n@!{Z15!{Z;U!{Z:4!{Z5!#E|%!{Z/U!s8$!{Z222!{Z722!{Z$S9b!{]14!{]221!#D~~!#D~U!{8$X!{8&c!#8&0Q9Xf3!{51c!{t'EYS9d!sP04!sP1eO1S9f!uq&Y!t/&d!t/$g02FnS9gQ!sK%h!|1+Z!sM&e!&Q&%{Q9^!t205!t2/!|M%i!|M2gO2S9j!|M/Jp+02I!|M~!|M[W!{{,6O2S9kp+02V!zv%!|M+Qp+02P!sP,5!|M9Hp+02Gp!#34'p!|a@!|M19!|M;Y!|M:8!|M6!#O_$!|M/Y!s8$!|M36!|M86!#9%58!|J35!$#p~!$#pZ!{l26!z`1S9l!|>%HFS9!sJ'7O2O1S9n!sb$!sR&1S9o!ub&]!{l&h!#9x%g!t/08!t/3p!|M+^!#R7+!|M99O2S9q!|P3r!|P2kO2S9s!|P/!#@U$!|P~!|P[[!{~,:O2S9tp+02Z!zy%!|P+Up+02T!sP,9!|P9Lp+02Kp!#37'p!|d@!|P1=!|P;]!|P:<!|P6!#Cc$!|P/]!s8$!|P3:!|P8:!|P6<!|P39!|P~!|PY!|V,mQ9qO1S9uQ!{p+`!{7&k!{p8;!{p3v!{p+a!s_&l!{p;<!#9?4wO4Q6rQ6s!&at$f=Q6wO3S9xQ!&Nj'c!#F_+fO2S9y!&Nx,1f=g02IZ!sa$O2S9!&N~+b!s]&m!s]$f=O4g02J8S9{!x|&1fc!s}&!&OL$frp+01@!sA&Q!#do,fG!sO&!tV&!&aQ'!&P-&2O1S9|O2S9}!#X^%n!#Z6%~!#X^+n!#Z6320!#Z66:!#y#%2!'#r%:1!sj+20O2S:!#Z9222!#Z96:3!tY&o!#Z9$:4!tY,o!#Z9321!#Z96:5Q9@Q!#hN%22!#hN<g02KQS:6!#Kk-6{Q!+e;,Q7U!'m}%:7O1S:8O1S:9O2S::!xN,!ue$!,GT$Q9yQ:;O2g02L<S:<!#VA&IQ1A!%n/%!'HX$AQ1Ag02LaS:=!'u0$0O2O1i3;1y!y<$;!sS%S:>Q::Q9yg02M?S:?!#W;+!s%,P!t+0!s19P!sS&3=!tH%MeS:@!tV+NHS:AQ1P!#vM%:BO4O2i3<1m!t[$<!sl$@S:Cp!$?R&n!sp%!y9':9Q1fg02NlS:DQ!%eP%!#Y2${Q6{!td;B!sl%Q6{f0O!#3a&0S:EQ:8Q1f!sD&1fO2O<S:FOBQ:;Q:;!s>&:;O2O<Q9~Q:0Q:1Q:3Q:4Q:5Q!#o`]!'0d$!+'Z+!#o`@:!'0Y$IQ!'0S$fO2S:HQ6MO!#ol&:I!zDDO!{I$9}!uE$!+wr+!{X$!#S52oQ9|!#73$Q63!%tp&Q4AQ63O1eS:Ji3=2_H!w{$=!vk%O9O7!#4B&!#3@/O4Q2ag02OQS:KO1Q1!x}$!%AK+`!#:V$!#59%1f0!$@5$!s@$5!sB%O4!s3&Q1Pf3!#3h'f2O2O1O2f1O4O2S:L!}O%!s|/f1!sb%4f3!#_3$!sb+!'9s$2f0!#q5$!t:&!tT&2f1O3!&rw&S:MQ:LQ1`f6!tR%!sI$3f2!sI,g02PP!#<n+O5f0n20010!s#$12!s-%0i3>3bs!z<$3>i3?3b!$pW%?!vb$X!{k%i3@4segs!s4$@S:NQ2aQ!vY4:MpB113>!s+$?!xu$X!s2$<!s+$@S:Of0Q1Ffe!#6+%!&t-$2QgS:PQ6xO3S:Qf@Q8r!w|&!sN&:QO!&qC-!s;%!#7z':Q!vU&@O4f1f2O4O!'Q?$|!sZ&d!#6S%~!sT$PQ!&u?$6vf?!$EV%79!#3R$!#6U$3NO2S:!%+d'HQ1Fffp+023f0!xt&!$7L2UO!$7L$!sL$O2!#?n/3Q1Q!#?n&!s=$6MQ1OO!,S[,!#9,$Q1XO3O2S:S!{L%i3A1z!w6$A!v/$H!v/+2Q:R!tW:T!tW-2O2S:T!tZ02!tZ$Q:RO2S:!'GS+Q:R!tQ&OO2S:V!ti+!s?,XO3S:WO2S:XO2S:YO2fLQ8rQ:TQ:Yp+01g!s4$UQ:X!#;S+_O2S:ZQ:!#<532!#<57[!s`&!#;d$S:\!#;F'!uB%]!#<524!#<57^!sm&!#;g$S:_!sm,1O2S:`!#<823!#<87!,6V$!$&0~7?!#l&/3r!#oKR:!$Q7$!$&>%Q1Pf1!$AD%Pf2!$L|&!uK'!#oS+:c!#[V%p!#y{%1h!#oS=:Ue!xI$VQ:WQ:ZQ:[Q:\Q:^Q:_Q!vC%!#9f>!$6&C!#oZE3s!'1i4!&b@C:d!v7$!#uy$P!v:%3NO!'-=&j!v81S:e!v2,1gO2!v,=VeQ4b!|#+!'zh&!|o+!#3D$fQ!'zv,Q:f!zg&!|a$!s3'!#IR&Q4i!s;'Q!'zh0!#3H'!s{%!';w$S:hO2Q1{Q:h!{e0Q4oQ!sI&Q!'zf0!sm&!+_+%:!'<I$S:!+_u%:j!'zt/Q4uQ!sI&!'zo-!sj&5!sj&k!~u,!s]'yQ!s<'!'zx,!s]&6!s]&!+J=$Q:l!s],_Q!s<'!sW/7!sW&m!sA+4b!so%1mO2Q!+-V&!sQ%!+-Y,!s7&!+-\&!s5,S:n!w80!s@,Q!+-T0p!$i^$!sY$o!w/&o!#3#/Q4o!sK,Q!+-I-!sd%9!sd&p!v~&p!v~3!sK,!+-S-p!#QT$m!vu3!s>-!+-S,p!$x}$!t7$q!s3$!vq-!sC,!sS,<!s6+!vh%>!$$'$!+-Y&p!$lt$!+-\+!s7&_!vh-!s5'!ve2!s=%!+-_1p+02@!#8P%r!ve&r!#8D/!ve&!sK%!+-_1p!#ti$!sd$!+6c%:s!ve7!'}:%!+-_,p+02B!s<%!ve4B!sT2!t7%C!t7&t!s3$!ve2!sC%!sS,D!s6+!ve%F!~e1p+02G!~Z/!s7&U!ve-G!~^5!s=,!~`2p!#u_$!}f$u!ve&u!~U3!sK,!~W2p!#fP$!sd$v!ve&v!ve7I!~N4p!$4p$U!ve7J!~E4p+02K!t7&w!s3$!ve2K!~A-p!#oO$!s6&!'j'3fMQ5aO1S:xQ1lQ!++P'!ui$S:y!sj$!s%-20Q2Qg02SGS:z!$M<%6:!s+$;Q40O3S:{!++N1Q2[!sI,2\O3S:|!$bj$Q!si+!&oQ'!sr,LO3S:}!si,2\!s[&2RQ2^Q2`O2S:~!xW$!$][A!&|S&5Q2h!+U_$!s8%d!+V=34NO!'S0D!s=9!+%kW6Q!+%f1;0!#=@H6`!+%['Q!+%V%6!,2%+2yO1S;1O2S;2O3Q2z!#@x-!$MnB!$Mc86R!$2`C34Q36!$P?K!s=:!uwK!$0m%`Q3r!++_,!v&,4PO3Q35!uoN!t=Az!wp0!$5lK!s[/S;3!$`<`S;4Q!}E25P!'k0'S;5!#3#$f!+#@'Uf5!$`5$!~}+!#5B&!$QJ'!#6&&!sc'Q3z!sd,6!sd3!t,$5Q!,l$$!s3$4!#Kr$;6!sI%!s+8!$`e=S;7f0f6fK!#id$RfJf;f1fPp+02C!+hW&!s+$!'ko~!'ko~12|O4!s$%Q!+z9-:RO2S;!&M`%DO6g02T3S;9!#Pj+feQ;8p+022O5S;:eQ;:Q79Q1BQ:7Q1Bg02UHS;;!sW+Vf!&6P%Q:gO2S;<p!$F%&!'r6${!&K$$R!'zQ&;=O7!yo$!#UX$!+B~$PQ6{Q:7O1S;>!sR/?O2S;@!yV$cQ1Ffg!s~%;?O4S;AQ!-#&%p!#xy&!s@'B!#;@'!+TK&p+021Q!sv%Cp!#To$S;DQ1I!v=1fO2S;!&-T$2!tP$FO2Q;!ty$;AQ;Bp+01BfgQ!#hU-KQ!'my$!s:-!'n$$!v$$!'n'&!#]c&!'+u+30O4p+01]!#jV%=Q8vQ;DQ;FQ:6Q!tk%!u0'1PQ1}!v8/GO2S;H!u@&Q!#e_<:>Q;CQ;HQ!#e0^:!vQ$1!tY%!#dE&21O2Q;?Q;G!t&bQ;>Q1}Q!#e,M:E!zK$}!#dm&}O2O<S;I!v?'!s-+!sF&!vU,JOBS;KOBp!$-c&3!uF,3O2O<!#VU+_O2Q:`!#W{23!#W{5!sZ&!,B$$Q!#W-'3!$H<325!#C\/!sd02!#I1$:]!#W_24!#W_5!vB&!#W\T3:!#TBO5!#;8&1!'<5,!vi&L!#AM$!'<4T;!$G0'IQ6M!'j1'Pf1Q;G!';z;;N!#Tj$7p!#To&J!#Wv<O4O3O4!#aq&PO2S;Og02VaS;PO6Q!#4m,UffQ;E!x}+1!#4:%;OO1S;Q!uf,O7p,3SL!{o$!$,m$Q7dQ!#5D$Sp!$7Q'p+02!}i$OQ9aQ7g!s+%p!#|<Np!$7]Ip!$V/:!#5|&:Pf!sn$4!#o:'m!{S$:Q9aO2f2g02XE!#8&-Q1{!#7V&!,Dy%RQ12Q;1O1S;RO1S;SO2S;TO!#o,$@S;UQ:6Q1{Q;>Q;TO2S;VQ1{Q1}!s4&W!#4G,!~&1{!s=&:=Q95O!#hZ$!#rp&;X!~p&;IQ;TQ;T!}}&;T!~E%Y!|@,_O2S;Z!|C$M!|C3!#bZ4;[!'=y%!u>%\!'=q+;S!#N5$1X!t4$!sV'!%Vs%S;^!'=f/;Sf!'=f2;_!'=f/!sk,!z|$NS;`!u'&!,&b%;a!#3-+6!#3-48!#3-5S;b!sj&5!#Ui$;c!sj,5!#y1-:n!s`3dQ6\Q;]Q!$M5_61!'8f2;RO1O3S;e!$MHB;Wf!'y{,31S;f!}k5p!'4},O4Q;VeQ;OQ!}g$!zc0IQ1Wg02YhS;g!#a+$p+023!#vb'!#4S-h!$YV&!#q5'CO2S;iO1S;j!{-'Q!$3T'BO2O1S;kg02ZES;l!zd%!'e[$13;Q1Ig02[@S;m!s=%!#Ee$O1g02[g!+4p'g02\ES;nO4S;oO4S;p!s_%\c!#5L$g02]]!s1+^SS;qO3O3S;rQ1WQ!uK1;>!uG1sO1S;!+_m%;ug02_8S;v!ss+_kS;w!s4+`!#iU$IQ!t/'xQ;uO4Q;jQ6{Q9XO1S;yg02aVS;z!#<l$!zn$@Q;m!#<{&VQ1BO!#]%%O1O4S;{Q;w!sS1{g02bC!sX-!v1%c:!sZ&O3S;|Q6{Q;iQ9Xf0O7S;}O;i3B5lemma!~]$Bf8Q4b!uu02!uu$S;~!ux-<0!xA'!+n7';t!#]j-Q!v=&O2Q;u!#eW0!s@&!#]\1!tA04!w82O1S<!t>%S<2!#3'$<!#o?0Q4oQ!sI&!#]w1!t#05!t#6!#?3$S<4!#;I$<4!#e{3!sI&!+mn/!s|/6!s|6!+O3$!#f51!s<'!+my-!so/7!so66!sY%<6!#fG-!s<'!si58!si4!sP+!#_,$!#d{&!#fV,9Q!#fV1!#da$O2Q:p!#^{39!#fI:!#dh$S<7!wg&7!#fI6:!#fI4:q!w?%:q!#^n6;!#f<7<!#f<9<!#f<7=!s<$!s0$!#^k1=!#f91>!#f91@!{K1p!#d6$!#f90A!{O':s!vK4A!{Q7p!#dN'S<!+f9$Q<8!{43!sK,!{60:t!vK&t!vK7C!zf4p!#dw,!vK3D!zK4p!$TE$_!vK%E!vK2E!z2-p!#eg$!yp0!#dG&!#ew,IQ!#ew1I!#Vs&:v!vK4!#dI&!#em3!#d4$S<!+UX$Q<9!#=//!vK&!#dY&!#em,:!,/e$Q:w!vK7K!#e21!to%!#d]&!vK3L!sT2!th%M!s<$!s0$!vK2!s@%!sP,N!s6+!+Pb9Q:6Q1IfIQ;yO2S<:!s3$g02ciS<;Q!$cq%S<<O2S<=!#Pz?fIfI!#C4$fIO2S<>Q;yQ<<!#OBQ9X!sZ'A!s],9W!sL/!se$Q!tl$!$|A$0120g02dFQ9!s%$!#Da$9FO2O<O<S<?O<S<@g02e3S<A!z8+fJ!#4q/S!#9g$<B!#9g-CO1S<D!w',!sa;1}O2S<E!#5W-!s['S<Fg02eZS<G!sf,I!sf0R!tI&H!tI/IO1S<JO3!s[=!vc/}O1S<KO2S<L!sk/MO1S<NO3g02fDS<OQ4dQ4dQ3=p-0Q4dO2Q1V!s1%Q4dO3eO3S<P!xU-V!#D?$!t8/!s9+Q!#I:$!tj%!$5Y$!#IC0<Q!y&$<>Q<JQ<N!xD'!s%';g!xu:!s?$!$:e&!$<v%Q:AQ;gf0O1O!$Gt&0S<RQ<IQ<M!#W'b<HQ<L!#XteR!w^%!#VT'RO2Q;>Q<KQ;IO!yn+!s-+;JOBO<O<O6fKO4Q<FQ<!,#1+!xZ0T!#<M5!+ea&LO2f!xg$S!ze,!sj91}!sj2!sY,S<TQ<G!s_,<D!t/,KO2fJO2S<UO3!t%9SQ!z9%V!z9/WO1S<XQ!s\$<OQ4eQ4e!z7'e!z7,eQ4e!z7&Y!z7H<QQ<DQ<X!yeO<RQ<CQ<W!y?dBQ<V!y?fS!vT%!y?+S!y?GQ<UQ<U!{~&<UO2S<Z!yS$PO4Q<Tg02fj!#7X+[Q24!#:2&!s:'\!xL'<Q9FO!$9~+9FQ1XO2S<]!sG,!$9c$O2S<^!s5$A!+|hD!#vZ'!#w7'6<!s8'!#vU&:|!+{v,!#w4,!+}B7[!sM'!#vsL!%F#&6Q5r!,N7,!+{B$!#vx/!s?&pf6!sa42e!#j]%!#_8@g02gLS<_!#u+N!+bPB39Q5w!$y~+S<`O7!%GqW9!,O+$!#ri'<a!+`M$!#u}Z!+{^Ig02h!y8$!'w{-44Q61O3Q;L!z3$!#v:28Q4Q!#v:S!tt`Q44!tT6;2O3S<b!+G]&!|A$c!#zgd!+yUB!#zg%!,%@M!st?<c!#xQ0<!%LU+4!'k{i!s+$!+f?/S<e!~}@4!+yd%!#>i$Q9FO3S<f!#4-$<]f7!~=$!+fZ'!#9Q&f4!#:Q4!#:4'6!#gT$!#;:'!sd'f5!sJ,8O2S<g!+gC2;Q1{!%,s'!s[&7!#yX$4<!sM%!s+>!#yQ=!s+$!+yW5S<hf!$X$$XfNO2S<i!v$+1XO3S<jQ<\fAfOf@p+02Wf1fNf2f3f!&V'$2E!+y?'3C3z!,cb$3Ci3D3H!s3&Di3E3H!--a$3E!s+%!%/b%!#zd~!#zd~12|O2!#a;';ZQ;[Q6VQ6YQ6ZQ6[Q;aQ;bQ;cQ!#cg$!+Ti7!'yN~!'yNY!'xy~!'xy~!'xy72sQ!+PH+!'xfoS<k!x>6!'xi'7\Q7]Q7^Q7_Q!'wr$7aQ1If8Q6WO!#jZ1!s+J!~6DS<l!%9`&27O1p!#q/&:p!#[v$!$Sj+]!#TJ$9p!%MZ&^p!%s,&ip!%sK&mp!%2>%20!'x:Wp!$RS$!$^K$2!+P#$O2eQ8vQ1!$L?%!#dx+Q!#6D-!#j-+BO2S<mO1S<!%5~%!#bk%!$%M$;<!$U}'!#kK3PQ;hQ;j!%vJ%!#jk';kg02hSS<o!wx%!#j\'!va$0S<pQ;m!sA/00!#IO+!#jw5iBS<qO4S<rO4S<s!#iP$i[S<t!sn213;g02jF!#?h$k!-%r$X!#Go+!y[,f1f0!s0+2Q1Rg02k[!$fZ%<u!tE$l<S<v!s9%i3F2y'n0113;0003001013F!s'$!sm-<v!,_@$Q3MQ<uO1!sW9i3G2x!ss$20!sB,G!s'$p!#S@/wQ4gQ1!#Vd$!v++l]S<xO9O2S<yQ;pO4S<zQ2vg02mFS<{!v-2Q<y!sb-n!$]X$!s6%O2S<|Q<rQ;pQ!s^$!w<-!#M~+|Q<qQ;og02nfp-0Q<q!#=w%;n!uc%!u%/g02oHO4O8O8S<}!y7$s!y7$!s1'yO2Q!#pc&!#mU%!tr%!x7'!tG,yO4S<~Q1Pg030>!x92!v96Q<xg030iO:S=0Q;sg031PS=!xe$;sO2Q;jQ;yQ;}O;p!$W|&5Q!sF$!z}&O=p!#nE&!$oX&Q<0!#^R$=!|$/!|f%9b!#RG,=3Q<<O2S=4!sN'!$0`?=2Q=4!#Q>c0Q=3!$0Ic~Q9b!#R'e!#3'$!#R'+2!#R'$1}!#R'<!#aQ%<?O!$$4'24!sh,4O2O<Q<[Q!#Q2&!#{C%!#}p$Q!#{@'4!$v~46!#iH/!#3h%!#>j,!#Ez;1!+lX<40Q!+9u$!,NWT4Q5q!%pa:!sO05!+Al%7O2S=5!-3=R!#Q:Q{Q!#Pe><aQ5~!#KNc!,IN%!-Y#-4O2S=6Q6fO3S=!,x#J!,vSD!,II,!sj;T!uA`=7!&%<U!#R^-62Q;LO3!,O5$!sq/!#Aeji3H4__x7pB013!s@%!#N^%S=8!{Y@4Q1lf7Q!#NK,8!#M,$IQ3HQ1J!&&/$O!$/H%!-1;$IQ!-UH'8!,gZ'O2S=9Q1If9f!#6&&J!sE%!s['!#?z&f6!#O=1f7!+<f$!#C0jpB1!u|$!#NF+S=:f0Q;6Q<\!#CH%6!#CH$7Q1L!#CA-\!#@`$:f4p+028!&X;$Up!&'O&g!#CO'oO?!#C;+!#C/5!x'$3DO4!#L3+O3f0fLfSf1Oe!%87&h!$E[0UQ1!&9r,!$8p~!$8p[Q7hfgOS!%cE$32<S=;!u:3!u12!tt,!tVQ!$G~%;QO2S=!sv$6p!#8S$XQ1XfgQ1@Q3Y!$6I$S==OJO3Q!+'_-tO2S=>Q!tn-Wp+02V!&=m+:iO2S=!tF$!sF$!%M^,3O2S=@!u-&!vcQQ!t{%!$?S$!t{&hQ==OJS=!']~-!t]'!%=e~!%=eX!'La+2CO2S=!ub$cp+02b!%=e+!|U$!'29+2BO!%=e7!%>4$p!{/;p!%@e'p+02L!%=e0F!%=e:f!%=e9E!%=e5!wy%!%=e-f!s8$Q1!%=e0C!%=e7C!%=e5E!%=e2B!+$i~!+$iP=CQ!+$d2!y~+!#3a,!{[/p!w]1Q!{]$Q!{c+!%BnPp!#3f]Q7hfh!#3a$Q=>Q=AQ=Af0!+&'+u!+&',v!+#h0!%EC%!uZ0!~B&!$0R%!u{%p!zP1Q9kQ7g!s+%p!zM6p!uq|Q7hfk!+&L&pB0137f!%8p$!+&F3!#4o,Xp+02W!uS-!+H;$!%H%34O2!uH&!txQ!#4i%!wU$6!#4i%iQ==f0OKS=D!#Ir%!tj%8O8Q!+'R$=AQ=C!tx$DQ!+'M+!%Q-$X!#550lg033SS=E!&Mr128!%#t%S=!t{$!u_&!uG+7!uG+!wPQ!uG&;f0f1OD!tN%4gS=G!tt+!&3-%Q=FO2S=!sz$9fl!,#7%g036=S=I!&>y-[O!&AD/[O2Q=H!vJ&lf0O7Q3Y!~c,!+9{&2!%84$!+-K=lQ!v459!v4+!um$!vp'!v4'8!v4+!zcQ!v4&<!v4+Q!v/-\!v/'JO2S=!t#$:fm!,&@&!v&1\!v&1\O2Q=K!v&&m!v&8S=L!v,&!++k0!}w'!++a?=L!sX/[!s]$!++a8!++W/!sP'!#<W~!#<WX!'QK+2G!~$%!x<$f!#<T+bp+02a!sM,F!#<T8!y0%p!#5>:p!#810!#<T0J!#<T:j!#<T9I!#<T5!z0%!#<T-!uW$G!#<T2G!#<T7G!#<T5I!#<T2F!++T~!++Td!}v7;!}v+Mp!zF,9t!}l&!#9[P!}l&>!}l8^!}l'MO2S=Np!~=$o!}l9^!}l1^O2Q=N!}l&o!}l8!|[/]p+02\!+&Z9!u{7<!u{+O!sa$p!%[w0;!#4s'!#<gP!v,&?f0f2!v,4_!v,'OO2S=!tU$=fp!v,9_!v,1_O2Q=P!v,&p!v,D!#G,%!+$g/!+$]/2_!sM$!#4+~!#4+Y!'MK+2K!#4+$kp!~U$!#4+'fp+02e!sM,J!#4+8!y%%p!{H+p!#4@?!#4+0N!#4+:n!#4+9M!#4+5!yF%!#4+-n!s8$!#4+2K!#4+7K!#4+5M!#4+2J!+$Z~!+$Z^!}%7>!}%+Qp!#Ni5=!}%+!#NC7p!}3;!}%&Af0f4!}%4a!}%'QO2S=Rp!}R$r!}%9a!}%1aO2Q=R!}%&r!}%:!ug@?!ug+Sp!}%-!ug'>!ug+!#Q1<p!ul6!ug&Bf0f5!ug4b!ug'SO2S=!s9$@fs!ug9b!ug1bO2Q=T!ug&s!ug6!#3F-!#>A%!'|[/!'|Q/!#TI%!#3h~!#3hX3!'K_+2O!#3h$op!~9$!#3h'jp+02i!sM,N!#3h8ap+02`p!xI+p!#3|?!#3h0R!#3h932!#3h9Q!#3h5!yI%!#3h,3!uE$O!#3h2O!#3h7O!#3h5Q!#3h2N!'|N~!'|N^!}#7A!}#+Up!wf+!x5,@!}#+!#[<Fp!}1+!}#&Df0f7!}#4d!}#'UO2S=Vp!}P$u!}#9d!}#1dO2Q=V!}#&u!}#0!uV9B!uV+Wp!#HU5A!uV+!t,$!u[L!uV&Ef1f8!uV4e!uV'WO2S=Xp+02Cfvf1!uV7e!uV1eO2Q=X!uV&vf1!uV+!#3,-!#=d%!'x=/!'x3/!#KD%!#3O~!#3OY!'E$+2SO2p+033!}x%!#3O'np+02m!sM,R!#3O8ep+02dp!#63'p!#3c?!#3O0V!#3O:6!#3O9U!#3O5!yF%!#3O-6!s8$!#3O2S!#3O1<E!#3E0U!#3E2R!#3E~!#3EZ!|g5D!%[}&!wN+Q=!'U8%!#QmBp!|d1!|Z&Gf3f:!|Z4h!%6Z/!tI%!'bu$!~4%Yp+02Ffyf4!|l7h!|l1hO2Q=Y!|l&yf4!|l-!tC0i!tC6F!tC-Z!t~%zf5!tC7i!tC1iO2Q=Z!tC&zf5!tC&!}e/!#<'%!'r@/!'r6/!#IG%!~/~!~/[!'C0+2!'j]$37!|X%!~/'3!s;$!'/y+2V!~/9i!wg$p!#4k'p!~C@!~/1Z!~/;:!~/:Y!~/6!#LR$!~//:!s8$!~/3W!#>X7W!#>X5Y!~93V!~9~!~9]!{^,k!{^6H!{^+p+02If|f7!,e:%!#OI+l!'cL&!'cB$!w,$f}!s;%!w#$8p+02J!t+6I!t++O!'PG'!|\1m!|\1m!&~x&!sm0!'[v&O2!|v&~f9!|v6!#9R&!{$$AO2S=[!'ml,!'mb/!#F_%!}$~!}$[!'@T+2[!}$%;!{Q%!}$+6p+035!sM,Z!}$9m!x%$p!#3d'p!}<@!}$1^!}$;>!}$:]!}$6!#Ij$!}$/>!s8$!}$3[!}$8[!}$6]!}$3Z!&6_~!&6_`!#Xq/:!v;&EQ1Ff;O2S=\!v]/1A!'hQ$!vZ$;p+02M!{l6L!|[6!'he$!sn+B!'i/$!sn$<p+02N!sn6M!sn0!}I431!}I0!s5$!sk5N!}I2p+01Cf=!}L5!#8o'!{L$EO2S=]!'e2,!'e$/!#D\%!}L~!}L[@!|},!%$N$3?!{u%!}L+!s'$9!sM,^!}L831p+03!{3$!#40$p!}`@!}L1b!}L;B!}L:a!}L6!#Gg$!}L/B!s8$!}L3_!}L8_!}L6a!}L3^!}L~!}Lc!}8$>O2S=^!|H0E!'e>$!vF$?p+02Q!{[6P!|H4!sf+Ff@!sf+@p!$xn$!sf4Q!sf-!}-55!}-15!}-8R!}-6GfA!}-6!#8u&!{-$IO2S=_!'b9,!'b//!#C[%!}-~!}-[D!|_,c!}-%C!{W%!}-+>p+03=!sM,b!}-9!s'$4p!#3j'p!}B@!}-1f!}-;F!}-:e!}-6!#Ff$!}-/!sQ$c!}-3c!}-8c!}-6e!}-3b!}-~!}-c!|6'HfB!|6+Cp+02U!{K6T!|6@8!|618!|68U!|66JfD!|6+!s{39!s{19!s{8V!s{6KfE!s{$!|]/!#8Z&!{1$MO2S=`!'_f,!'_\/!#Cd%!}1~!}1[!&pF+2g!}1%G!{Z%!}1+Bp+03A!sM,f!}199!wl$p!#3m'p!}E@!}11j!}1;J!}1:i!}16!#Fo$!}1/J!s8$!}13g!}18g!}16i!}13f!#Oa~!#Oa[!{H0;!{H1;!{H8X!{H6MfG!{H4=p!#Kq$!yH$PO2S=afUO5!zy~!zy9!{3;!tf$`g037US=bg038eS=c!#]{2j!#]{+!y%$3If>f=f!#NA,iO2Q7gQ=!{Z$!{=1<p!}t+p!{LE!&I%'Of0g03:5S=dQ7dO1S=ep+02mQ2wQ1:O1S=ffYg03;IS=gQ1FO1O7O3!yd'i3I2t6pB013IO2i3J2t!$?=$JO2i3K2t!%m>$KO2i3L2t!s^$3LO2i3M2a!$V6$MO2i3N2a!sl%NO2i3O2a!sl%OO2i3P2a!sl%PO2i3Q2a!sl%QO2i3R2a!z$$3RO2i3S2a!%=a$SO2i3T2t!sB%TO2i3U2t!sB%UO2i3V2t0!s4$V!&d&/WO2S=!#5e/!#G}$!#5e~!#5eY!&vQ,kO2S=ip+03K!yP$!#5h+Fp+03E!sP,j!#5h8!|L%p!yVJ!#5h0n!#5h:N!#5h9m!#5h5!#K3$!#5h-N!s8$!#5h2k!#5h7k!#5h5m!#5h2j!$&g~!$&gRF!y1j!yg_!yd$bQ=bQ!#474l!#47,Lp+03K!#47%=i!#4,:>!y_P!#4,-Q!#3x$oQ=ff[Q!#3k5p!#3e%p!#3_%p!#3Y%p!#3S%p!#3M%p!#3G%p!#3A%p!#3;%p!#35%p!#3/%p!#3%%p!~{&p!~u&!wX~!wXMc!wX9m!wX-M!w]$f?!#8i0l!#8i<?!wgP!wb530Q=ff\!wb~!wbB!#7K/[O2S=!&}y-!#NB%!#7K~!#7KY!&}O,oO2S=kp+03Op+03N!#7K+!#>$$!sP,nO2S=l!#7N6Ap+03@p!x@J!#7N/32!#7N:R!#7N831!#7N4!#QS%!#7N-R!}q%!#7N1o!#7N7o!#7N4!t4$!#7N/n!$;7~!$;7U:!ya~!ya?!y^$e!~k9o!~k-!yd&A!#7E$l!~a;!yQY!~a-2Q=ff^!~a~!~a<!wG~!wGDf!wG830!wG-!s7$OfBf>f<Q=k!wG;B!wLP!wG63Q=ff_!wG~!wG:!#6z%!'Gk/!#T%%!#6p~!#6pY!$bl+33!wf%Sp+03R!#6m+Np+03M!sM,2O2S=m!#6m6Ep+03Dp!#9W'p!x0@!#6m06!#6m:V!#6m95!#6m5!#Ni$!#6m-V!s8$!#6m133!#6m633!#6m55!#6m132!#6m~!#6m~!#6mb!~C-h!~C92!~C-Rp+03QfDf@!#BQ,31!#BQ<!yMLp+03;!~M65Q=ffa!~M~!~M4!w@~!w@;i!w@93!w@-!}u&EfAf=Q=m!w6;!}bY!w6-6Q=ffb!w6~!w62!#6U&!'Ni-!#Tn%!#6U~!#6UY!$ll+37O2S=np+03Wp+03V!#6X+!|3%!sP,6!#Vl8Ip+03Hp!#9<'p!x,@!#6U0:!#6U:Z!#6U99!#6U5!#LZ$!#6U-Z!s8$!#6U27!#6U77!#6U59!#6U26!#6U~!#6U~!#6UY!~2-k!~295!~2-Up+03TfGfCf!+YX+34!#6L<!y?Gp!$%;+!~<58Q=ffd!~<~!~<+!w/~!w/2l!w/96!w/-V!w4$fHfDf!$+`+35!w/+<!w/3H!w4P!w/69Q=ffe!w/~!w/&!#6=&!#U^/!#Lz$!#6=~!#6=Y!,{v+3;O2S=op+03[p+03Z!#6=+!ws%!sP,:O2S=p!#6@6!#[G$p!#9#'p!#6T?!#6@0>!#6@:^!#6@9=!#6@5!#@D$!#6@-^!s8$!#6@2;!#6@7;!#6@5=!#6@2:!#6@~!#6@~!#6@P!~--n!~-98!~--Xp+03WfJfFfBQ=n!}|&>!}|3!y#Bp!~-1!}|6;Q=ffg!}|~2!vl~!vl%o!vl99!vl-Y!vq$fKfGf!+-++38!#5t'?f;!vv1K!v{P!vv6<Q=ffh!vv}!#5l&!'Yu-!#Gh%!#5l~!#5lY!$f7+3!-$a$3_p+03^!#5i+Zp+03Y!sM,>O2S=q!#5i6Qp!#Z%'p!#U;'p!#5}:!#5i0B!#5i:b!#5i9A!#5i5!#;X$!#5i-b!s8$!#5i2?!#5i7?!#5i5A!#5i2>!#5i~!#5i~!#5iG!}r-q!}r9;!}r-!#<'%MfIfEQ=p!}h&Af=!#;pf!}h->Q=ffj!}hw!v[{r!v[9<!v[-\!v`$fNfJfFQ=o!v[&Bf>f:!v[/N!v`P!v[6?Q=ffk!v[u!#rm/oO2S=r!#5G-!#QN$!#5G~!#5GYd!#4x+CO2S=sp+03cp+03!%QW+!#B$$!%%l+3!%QW8!#MZ%p!#8-'p!#5[?!#5G0!%QW:3!%QW93!%QW5!#;0%!#5G-f!s8$!#5G2!%QW73!%QW53!%QW23B!#5G~!#5G~!#5G>!}a-t!}a9>!}a-!x|%fPfLf!$@O+3=!#@2'Df@f<!y-/!#;JKp+03G!}k6AQ=ffm!}ko!vTru!vT9?!vT-!#?-%QfMfIQ=q!vJ&E!#8n%!#>sa!vJ-BQ=ffn!vJm!#5//sO2S=t!#5/-!#;;$!#5/~!#5/Y!%J/+3GO2S=up+03gp+03!%J2+!#AF$!%$[+3FO2S=v!#526!#Hg$p!#7q'p!#5F?!#520!%J5:3!%J593!%J55!|'&!#52-!u]$!%J523!%J573!%J553!%J523F!#52~!#52~!#525!}S-w!}S9A!}S-ap+03`fSfOfK!x|,@!#5%'GfCf?f;!x},!#;#Fp!$@L+!}]5DQ=ffp!}]g!vCix!vC9B!vC-!|;%fTfPf!$C0+3A!vC+H!#8H'!vC&T!vHP!vC6EQ=ffq!vCe!#4r/wO2S=w!#4r-!#7A$!#4r~!#4rY!%Ju+!uR$+03kp+03!%Ju+!#@n$!%Ju+3JO2S=x!#4o6]p!#H4'p!#Q}'p!#5':!#4o0!%Jx:3!%Jx93!%Jx5!xT&!#4o-n!s8$!#4o2!%Jx73!%Jx53!%Jx23J!#4o~!#4o~!#4o+!}I-z!}I9!%2U,3dp+03cfVfRfNQ=s!}?&JfF!#MP%!xj&!#:LAp!}I1!}?6GQ=ffs!}?_!v$`{!v$9E!v$-!tu$dfWfSf!+Q'+3D!#4K'K!#7j,!v2$W!v7P!v26HQ=fft!v2]!#4C/{O2S=y!#4C-!#NB$!#4C~!#4CX4!%KP+3OO2S=zp+03op!~l$!#4F'jp+03!%KS+3!%KS8!#<f%p!#7&'p!#4W?!#4C0!%KS:4!%KS93!%KS5!xQ&!#4C,4!yd$!%KS23!%KS73!%KS53!%KS23N!#4C~!#4C~!}8/}!}89G!}8-!#H&%YfUfQQ=v!}-&MfI!#LS'!#Go]!}--JQ=ffv!}-W!uoW~!uo9H!uo-h!ut$fZfVfRQ=u!uo&N!#7,-p!#<`D!ut2!uo6KQ=ffw!uoU!#3o-p!-8H%={!#3r-!x%%!#3r~!#3rY!%Ks+3SO2S=|p+043!~C%!#3r'np+03!%Kv+3RO2S=}!#3u6!#8s$p!#6\'p!#41?!#3u0!%Ky:4!%Ky93!%Ky5!xT&!#3u-!y1$!%Ky23S!#3u7S!#3u5!%L'23R!#3u~!#3uv!|{,p+01A!|~9!,t=,!#9R%f\fXf!$GA,I!#>%'PfL!#KR+p!#FtN!w'$!}06MQ=ffy!}0O!ukQB!uk9K!uk-!#Io%]fYfUQ=x!ua&Q!#6^-p!#I\T5!ua4NQ=ffz!uaM!#3c2DO2S=!/=u-!u0&!#3c~!#3cY!%MO+3!%MO$47!~-%!#3`&4!s;$!%MO+3VO2S>!/={63ip!#8W'p!#NU'p!#3t:!#3`0!%MR:4!%MR93!%MR5!xN&!#3`-:!s8$!#3`2!%MR73!%MR53!%MR23V!#3`~!#3`m!|j1D!|j9M!|j-mp+03lf_f[f!&5?+3L!#3W'SfO!#J^+p!#F'Ip!$D|+7!|t4PQ=ff|!|tG!uZHE!uZ9!,vI,!#;k%f`f\f!$Fw,M!uZ+T!#65-p!#HdN!u_$f8f4!uZ2QQ=ff}!uZE!#3H2HO2S>!&4?-!#J{%!#3H~!#3HY!$S>,[O2S>2p+04;!}q%!#3K'6p+04!%Or+3!%Or8!zC&p!#6/'p!#3\?!#3H0!%Or:4!%Or93!%Or5!xK&!#3H->!s8$!#3H2!%Or73!%Or53!%Or23Z!#3H~!#3Hd!|c1G!|c9P!|c,4!u\$ofbf^fZQ=z!|Y&VfR!#It+p!#E>Dp!|c1f:f6!|Y2SQ=fp+01@!|\?!uB?H!uB9Q!uB-1!uG$fcf_f!&2q+3P!#3#'W!#5]-p!#GiI!uQ,f;f7f3!uL0T!uL&A!uL=!~z3LO2S>!%}i-!#J'%!~z~!~z[!$Kc,_O2S>4p+04?!}K%!~z+!s'$!%QH+3!%QH8!wb&p!#5a'p!#36?!~z1!%QH:4!%QH93!%QH5!xK&!~z/B!s8$!~z3!%QH$S>5!~}3!%QK$S>6!#3$0!%QN23^!#3$~!#3$[!|[1J!|[9S!|[-!#QY%efaf]Q=}!|Q&YfU!#I$+p!#QFT=f9f5!|Q0V!|Q&C!|Q7!u16K!u19T!u1-!zf$3fffbf^Q=|!u1&Z!#5+-p!#F`D!u62!#h[%2!u1-W!u1&D!u15!~T3PO2S>!0E=-!#Hw%!~T~!~T[!%Rk+3!%Rk$4C!|z%!~Q+>p+04!%Rk+3bO2S>!0EC645!wU,p!#KS'p!~h;!~T1!%Rn:4!%Rn93!%Rn5!xH&!~T/!sQ$!%Rn23!%Rn$S>9!~T3!%Rq53!%Rq23b!~Q~!~QW!|=-M!|=9V!|=-!#Cd$fhfdf!$Ir,U!#;}'\fX!#H&+p!#P3Np+03_!#|?%4!|G-Y!|G&F!|G/!-dH%!t}8W!t}-!#R@%ifefaQ>0!ts&]!#4I-p!#R,T!#f]%OOf1!ts&Z!ts&G!ts,S>!%SI$!}|,!#GP$Q8:p+01TO5!~V3UO2S>!&V=-4<!s]$!~V~!~V[!%4Z+3hO2S>!tw$Hp+04G!~Y,!~i%!sP,g!#>+8!#>S$p+048!wy,p!~o;!~V1k!~V;K!~V:j!~V6!xl%!~V/K!s8$!~V3h!~V&=!~V3h!#>+%>!~Y1j!~Y3g!~Y~!~YSi3W4Hc2'pB113Wi3X3m!+p9%X!z@/!#C8&VQ1iQ>:!|d$1SO5Q6rQ1A!%T]43!%T]$S>?O2O!'l=$H!wA%1I!|7$!,%g'AfsQ>?p+02kO6!sL,Hp!~R$>?!,&k$!t28Y!t2&@!t2'!%VU/4=O!%VU-4=O2f0!%V:'2Op+01J!+Bm$3AfpQ>@!%Ar$6!sm2<!sm1<O2Q>@!sn,N!uJ$O7g03<cS>A!t9$!~j%!tt%Z!tt$!tA,f!+;;%3Y!'2k03Y!'2k33[!'2k6!sd%[!+<_0!#T8$B!+0Z13]!+<b;3Z!'wZ%!sg'Z!,&_33\!+<l9!,mO[s!,mO/S>C!+iYA>!'dP$I!+|p$!x\%Ef!,m]+>!,oy$3^!+|o=7!~'&!w['!,m[/!xu'5g03>JS>G!z=%2P!#De$!#U;&!tH%H!,2X+7Up+02LO!-=r/45O!-=b/46!s62<O!-=r3S>Ip!+#D$:!#3k/\!tB&JQ!24a+Q1PQ>JQ!,431!tY%M!tY2!tI37!s62=!tY5O1O1O2S>KO2O2f3f1Q!--~+!tb$]!tb&LQ4DO2S>M!te$D!+vR$>!sA$OQ24Q8yQ4DO1S>P!s4$!--v-4@O2!-0N$24Q!--q/4@O2S>Q!sC%8}Q!s1&!s$%Q<AQ1lQ!t@,PQ>LQ!,1D1!s%S:8O1!s$IS>RO1S>SO2S>TO2S>!}0$!t^4!,w]$O2S>Vg03?fS>WQ>MQ>U!sO3!'?k,7AO1S>XO2S>YO2Q:=Q>MO1!+>y=;XQ4DQ4D!'je%!wP%ZQ>TQ>Y!'B/b>LQ>L!t#&>LO2Q>SQ>X!'{GQ>RQ7!'uS&!v0$<S>[OBO<O6f0O4S>\Q>V!#42%!2aq$S>]!#45+]O2S>^!#5_2_!#5_5S>_!sm&!2b'$S>`!sm,_!+?>33a!+?>6>a!sj&!2`L$S>b!sj,^O2S>c!#5k2!2`U6S>d!w90!-3t,!-3-x!#6H%!-2{'>e!'k\C!1`:+sQ7B!'g<+!-3-e!-2Yf>eQ!-2+^S>f!{[1lQ1IQ>E!+_\,PQ>E!}Z+!-2-%!-1{'3zf5O2Q!-1jVS>g!#9|$!#J5$Q98p+03bf4p!$e$&Qp+03T!-1c<i3Y3Hx0pB213YQ>OeO3Q!|5%>]Q>_Q>`Q>aQ>bQ!y}%!#<m=!1RsP!+h0H!yL&3Q33!yL-O6!wiA!wK&!1v^'!&o7%!wD&!1Pz,12Ef0Q98!#=Y&S>h!v@5!v9%!#Xx%!2Kl&!26I,Q>J!#H\+!#:`$!sK%!#=c+O3eO7!,er$!#=s$>HQ>I!#E5%:Q=eQ1:!#Fq-@p+04?!#Fq%!#Pp1>L!#Pf$=p+04<fofkf!/pi+3\!#Re'c!#v\$!#gj$p!#cOIp!$8d+!#v{%OOf7!yy%`!#Po%M!#Rd,2p+01Y!'1;$2Wf4Q7dg03@OS>iQ7c!#D]+_O2Q>B!#6X2]!#E9<!2qw%>^!#6H2!2qs6!0k[/!zi$f2Q3`O1S>jQ3V!+N<C!1_%\!2kj;!35v42!2n%,2!1Ct%O1S>kO1S>l!#>/-m!#>B4nO2S>o!#6p'p!tjA>o!0l^0!+P-$<f0f2Q3@Q3AO4S>q!|L5!#BP&XQ!t?%rQ1{Q>n!2dg%f!1KU-!0lRB2L!s_$QO2Q>rQ3X!x2+!s='S>sO2S>t!xj6\!#Kc1!-&`43^!yP=!-&]$Q>c!yP3`!#KV<!-&M$!z+$P!z+3!#KL44b!uR+!2/g'3Q!'t=$>uO1S>v!s<&>nQ!'vN$3QQ4_!uq,wO2Q>!+Di0!sC%Q3=Q3^g03AhO2S>x!#V#$>t!wO$s!2w@%Q99g03BNS>y!tW,!$dF&!+I_13bQ!+I_03b!uI&!uX&!s5%S>z!+Bz2!s@$Q!tQ'!y,&zO2S>{!t\$z!sn'99Q>yp!#bZ$m!tY+!,61&!+DH+3gQ!+DH03!1Y%&!tY&!,6@%>|!tY4!sZ$!tY2|!#Ka$>|!sk'!tV+!,6x$!tV&!2YE$!+IE-3!2;u'!+IE%3i!'zn'W!s5,S>}!tV4iQ1_!tV3}!tV&}!sk'!tV+!2ZH$!'V=;1!+1q3!,%D+2O3Q2]!+1[-7VQ7T!+1E5S>~!'_1E8!s6'dQ1Af8O2!'^a0!sF,!s+$=5f8!'_[,8!+1J%!2-f75q!sR3!s2/!sI$3ef8!-a1%O4S?0!,&QZ!+,uJR!+,u+!+,g'12!22}&?1!+,l,S?2!']tC!t\:!,+/U2r!,+/1!'^LIu!+0>22r!+1l$!+00/S?!#G1D!+03_!1Zo&O7S?4!vU~!vU33u!,/^2?5!vXI>o!+3p3u!,+Z+S?!,->'!+5IZ>!-fo`!1]<%u!'dK26RO8S?!teF!1_AD<!-Y``?1!,/09!srV!1`W$!1vn4!,/O+S?!'fR1!#@46!#NE:!s+$!+5|,3Hi3Z4__x8!s4$Z!s@$^!#75>!+4u'3Q1PQ<gf4!#8P+S?9Q51!#J['!sO/4gQ1mf8!-iE$!sV,:Q1lf:Q1{f2!35i&?;Q>u!,19+?<!#>f4f9O2f4O2S?!+]O+!#Ax$6!,0C%S?>!tR'{Q!21i$!t\&:!#?j$??Q??!'gt$:!sB+9!+X-,!s+5S?@!sA;!s++!'gaM3!2Z&$^f0Q>t!#<S%!2Ts$!s3&!2O_%?AQ>w!#<d%!s9'B!s6&!2UK%?Cp!#Ks'Q>sf3f9f;f<f@p!$t:&Rp!$7/&\OB!#Ey,!+5s-!+5g@!1v2=!#Fc8O3O6!#Nn-!$3'$!#Nn9J!#Nn$!#vG$fnfjffQ>!#Nd&bf^!$'p+p!#N_Np+03e!$]F&OOf6Q7dp+03_!#Ne%L!#Ne2XO5Q!-Vk14@p!-^T%!$:m+1Bp+03M!3|4$9C!#Qi%!sJ%!-Ln'3!-Ln&!,t\&!#P#$1N!sM$!-N/,!sO-O2!sx0!sQ$\!sx,[!sx6N!sx&\!sx/!sO-!#SX'O!#gM%!/8G$!#ho+41Q6uO!-1J-?DO4!-PR&p!-aN%3^!tU,]!tU6Q!tU&_!tU/^!sO+g03Chp!/h3$!su$!3lU%?EQ6uQ!,uw&3d!sI%!s<$p!&MW%!&Ng$!s@&!'sY$63Q63O2S?!#53$0S?Gg03EGS?Hp+04Ep!#Hi$!,4b-!#mm/!st$2Wp!/@R%2;f7O9Q?EQ1PQ?EQ70O2S?!-Pz%3a!|s&!-Pz+3aO2S?K!#N/2c!#N/5S?L!sm&c!#I0$?M!sm,c!#d34e!#d36?N!sj&!#KO%?O!sj,b!#ru4d!#d06?PQ1!-aIb6?!#:5&!#ru@!3P\%If0!,pi%!xX$R!#ru'?S!#X|$e!#ru<!+/M+?EQ6{!1=\$?TO2S?U!yX,!vo$V!#Rf%!sQ$1RQ1dO1S?WO2S?XQ!sD$!+/V??UQ?X!#k`b?EQ?E!#js%?EO2Q?TQ?W!#k`Q41Q?W!sk'WO2O<OBQ?VQ?V!s;'VO2O<Q?JQ?LQ?MQ?NQ?OQ!xHa!+##%?!#ZE%!vV%YO3S?Z!,vJMQ!v{&PQ?R!sj&[!,vH,!x]DO4Q1IQ?I!uY$!3o9/!{]&!yX$\!$'X-Q?\!}_$O2O2Q?F!~u+Q63f0!,v_,f0O1S?]Q?]!,sC,2!s-$1!,/K'aQ4AQ?FO1eS?^pB!,w#19G!#30&3`!#5\+_!#53%S?_!xn$Wf1!wa91!-[n~!-[n2>O3S?!-xC'?a!,:VI?b!tx&!-[t0z!#3N/!,:O+?!,kG$!$6<,UO!-njA3`!|$$e!vB<1!-\&~!{4%!-[SX?!#sC,!-[S'!2/y$!zU$e!{X$Q!-[L??ff!+Hj%3cO1!vT+!$P@$!-[L=1IQ?!-HD%3`Q?_O2!va9!,5S_!#My$?Y!yL+g!,5C;!#9^$!~@%h!#ct&S?i!u16?heO9!'t&%=i3[3WF!$4$$!+FK%!,}b/!s/&!sa$|!#@B+M!$&M'1zO2Q?DO4g03Fk!#@Y'3NO2S?jp!$Jm%!$E^%fpfl!$@K$!$@8+p!$P{Np+03g!$p}0a!#BK$!#rP7!{#,!/-k3!36W5!#\z2!#\n%!1\j'd!/=s%O!+<EC!#xID!+T}E!+T[N46!#xOZ!vE0!/:i&!,GE%3xf4O2Q3y!#Nl%4!#x3T!#q5%p!$CI&c!wy'!#x0,Up+03W!/&r=!+Qn&3]O2e!xX&7MQ7PQ7QQ7R!#D>+UO2Q?K!#CB2c!#j[<`!$731!x~$PQ>{!sR0!1X%:!20t,!+[m~!+[mN!+[Kf!2+DP!1TO+!+?zi!w/7!+Z^&6nQ6oQ!2',$6q!1]Y0!s+A!#UXC!#8V'b!#8V$!zh$ep!#l}$!+>#'4H!$oG$dp!&'O&Ip!%/q&!z'$!$>S%<!{3,!+Z8D{!$87'1fO2!uL$ef0OR!1Ca&VQ1iQ!1S%+3HES?kO2S?!%H@%Q?jO2S?m!#6g2!#|I+]O2S?nQ7g!$CO/!4F{$O!4XB-tO1S?oO2S?p!t&'WO2S?q!s_3}!s_1>k!#ho$r!#7{ig03I`S?sp+01NOSO2!#WA+!u^6!uQ0}O2S?t!#9[jOOf8!#WD%a!#WD%N!$Ri/1i!#Y28!#>Z&!$Rl$S?u!#WZ&4?frfnfjQ>4Q7gQ?t!$^<$!#YA&p!$YsD!u'2!$lk&OOf:!ty&c!ty&P!$Ro,?vf0O3S?w!1Q0%!t~8a!t~+xp+04A!u'$fsfof!0c|+3`O2S?y!u3&g!$'4-p!$\,I!u8,!$lR&OOf;!u3&d!u3&Q!u3,Q!1QR+!{s'!{c+!#KR&!#?Y$zO2S?{p!$gZ%4Aftfpf!%QP,a!$,;$!{B&EO2Q?pQ!{E2a!{E'?r!yW%p!$^YN!uR$!$z|0eQ!{0%R!+7_%!$0^$!1O;;?w!uc6!wW6!wJ%!z,1!~0&!uK5`!uK-!wrb!%#}$d!uK&QOSO2S?|f!1L`1!+Gz-p!/+{$S?}!#bY-!$WH&!u\/!|5;!uA%>5!uR2>6!uH%!|Ib!%=1$c!uH&P!uH%~O4S@0!u#7!$[W~!$[WW!&i]+3oO2S@!uw$!xP$!&i]+4Jp!$\%0nO!$[W7A!wH,p!#6g'p!#g+'p!$[z0!$[W/4!&iZ:4!&iZ94!&iZ5!x#&!$[W-R!s8$Q1!#V}0!&iZ$S@!$~\3!&i]54!&i]23!&i]~!&i]PS@3!+HJ3!|&1?vO2S@4O4Q?}Q@0Q@0Q!1J'1!sV'@4Q?~p!$[0%!1J-+p+01]!+G++p!/'<$!+G/-4!sl$E!#:j>c!#6a$@5!$n%/ufqfmQ>8!#8]%i!$t5$!$fa$p!$mnT!$t^%OOf=!#8]%f!#8]%S!#m'-!+F|,5f!1JDA4D!t}$Q?|f0O5S@6!#\q&!sS$!+Ee+@0Q@3Q1CQ@!,a3$AQ?z!z2'!$^^&Sp+03d!-N,:4FO!-LT'3dO!-N,/3d!-N,+!-M`&!tO$!-M[+!#]d'cQ?z!t0:E!t0-cO2S@7!t30c!-M^$?!|#$8!sA+!u@$UO!-M^%@!$b0$AQ1W!s?,XO3S@:O2S@;O2S@<O2f9Q8rQ@7Q@<p+03X!s4$8Q@;!#X65:bQ!-I3%!#r<$gp+0!$Dg$!#O:9@8e!sv$9Q@:!sv7dQ!-Fw%!sv%XO!-Fw<@9eQ4b!u@+!-Fw'@5!$6s-!s5$!$6q&!s3,!$9}-!s;&!-Fj73d!{d&=!#iU$@>O2Q1{Q@>!#Pl/Q4oQ!sI&!-Fj73e!sm&?!sm&@!#Q5$@@!,Tb2Q!sI&!-Fj43f!sj&A!x%,!s]'yQ!s<'!-Fj33g!s]&B!sG%@B!s],_Q!s<'!sW/h!sW$!s>+!$9K$g!$<V4h!$<V2h!$<V0!s5'!$9H1!s=%!,_A43!3Na%@CO2S@D!w+$C!#pJ/!,XR$!sN&!-Fg43!3NY%@E!v{&E!,X_5!sK&!,^{+?A!,XU3!#}o%!,_G13!3NK%@F!s3$!vd-!sC,!sS,!3NK%@G!va,o!$=-340!$=-140!$=-/!s5+!va1!s=&!,_W44!#iy%@H!zd&H!#uZ/!v^%4!,gg7p!#=]$!sd$!4B#%@I!v^6!sK&!,_d14!,gb%!vh34!,gz2!t7%!+w?$!s0$!ve1!s@&!sP,!,h/&!vb&47!~K1p!%M8$!$BB/48!~O,!s5/!vb28!~S7p!$q-$!}Y$J!vb&J!~H3!sK,!-F]44:!sd&K!vb&K!vb7:!~A4p!$yi$U!vb7;!~84p!%C]$!,_{$4<!vb2<!~1-p!%+6$!s6&!,_{4:xQ:yQ;4Q!-9]/4C!-9],44!-9]~!-9]~!-9]A?!1pI$35O6Q!-9M+4Ep!$%'${p+03cO5S@LeQ@Lp!'Pm%1SQ?GQ!$$h$!~h$cQ!$$h=ep!'y%%1Sp+02<f8O9!x`$^Q!#u0-30O4!-9-$!#?T'bQ1fO4!$-}3Gp!0C:%!%%R+!#r-$T!$-}1!sJ%!#uv+a!$+T5T!$+T%b!$+T-a!$-}:U!ud&J!#^p+!sx4U!sx&c!sx/b!$,N-K6S@M!w3+Ip+!1FX'Q@AO2S@N!#;y'!#I^$OQ?WO6!$/#-W!sE&!tW'd!tW6X!tW&f!tW/e!sO,!-=g'?WO2S@!4;E$!wG'!$yC&!/\/$S@QQ?WO4S@R!-=],4MQ!s>+!#sq'!sl$!$_p/?WO2O2S@T!/{k04NO2S@U!$qH-!s8$V!$|g5k!#Z;&@!ty$XQ!,<Y&3j!tn&Yf1O2S@Z!4+H-30S@[!v-,YQ>=!t|&\O2Q@PQ8rQ@RQ@Sg03LO!uo'!ul&f!uR%f6!#jO%!$P-%@!$mP,iO2S@!$mP3k!#9g/!s+%S@!$mP&!-_v$S@!$mP,kO2S@a!#l&2m!#6r/!sm'!-,k%!#=~'!-,k+3jO2S@d!$0I+@F!sc3eQ?QQ!$-i&m!$-i=@]Q@_Q@`Q@bQ@cQ@eQ!$'V]!#{/$6L!$'=N?[Q:H!u5$!$'2'!t~>O9g03MbQ1!,A:%!s/-l!4pn3p+04OO!18t&!$#?$!w_&!y_$fO2S@g!#J[%@f!|'&hQ:BO2O2O2i3\1!27q$\!#R#%A!$yS$!tL0B!s%$!tL$1[!/uD&Bf1!#MV$]!tX5!tA%@h!,+T%1Q1^!-0-&!#A5$!#MK&\O2i3]1f!s3$]S@!zC$j!,bY&!#~H$!#MN/MO!0-,%1mO2Q@QO!$3c&!}r%2S@k!sX$OQ1RQ2yO1!t;%!su&27!sY+@kQ1M!sC%S@lO2Q8vQ@jQ@lg03N<S@mQ1AQ@!#F_%@m!u{;!|H$!u~$@V!wL'!|o%@Y!tj,Y!$$Q$!v+$!}5&!v/;p+03gQ8r!t66!#iH$!w91MO2S@n!tH/h!uY0!t@'h!#60%g!tC0p+03Z!|/9!s%%!$+`T!$4|E39!4DV$@oQ2sQ!4AbK!$1%,!$U[9?a!tMG?`Q?Y!,6G$!4@n1!#uEL!v@,1IQ3w!{N&0!37A,Q4Z!}J&2!/'G$!}G%p!y',p!y'-f2!,5L$!w^'!#5@,!#uK4!#u9'k!#u9$!#dA+!yT$]O5!#3b;!#Ag$3!/'K$!-O^$rQ@[Q@!y}$@TQ3}p+04NQ@!#8b$!yg&Zp+03[!#7T+_O2Q@d!#8z+?CO!#},6!-q-&!#7{&l!$B/4n!#8g5!#9S+!~B$a!#8T,G!sP2!wM,AQ4!,B/9e!,Au13dO!4M^w3!,=20!zIB}Q34!$22+!$W=brQ2sQ=6!|XK!4Lk`!}n%!4Lk1=6!4Lk&@q!~/l!$<IK?`!3CC$@r!wDH@rQ34Q!tw+O!4LLm6S!$X}$!#DV$Q3CQ!4L2$67!~H&3!$X<$!#3'$8p!#3'%5Q!,@j'z!3,i%@sO!#Qg$s!s`&5!3uI$!#3&8!$%aI!#3B'lO1!%lq$!%qZ%4p!&bi&Op!$7T%3^!#P7/!#3P0!-_/$~!#L[$!$Ba%Yp!#\G$!#I>&f!#Hm%!#F%$!/yX&!$o6%S@t!~x,hO2S@u!#ES2!4I^7@v!#46+UO2S@wQ@d!#3]2!4I]7@x!#F|+mO2S@yQ@!$v,,?B!sV3zQ?bQ!$B&&!#sz+\!#d>>tQ@vQ@wQ@xQ@yQ@zQ?dQ!$?D,j!#7Y$k!sx+[!$?D=!ss6!$=`5O9O4!#7u&p!$=WH!#No,!#Q6$!#No&=O2Q>9Q?WO6p,3MSCp!%P`'!#}@+@?O2S@{!#Sb&4Dfwfsf!1SN+3dO2S@|!#zs2d!#;I%}O2S@~!#zy5d!#rN%SA0Q?r!$#r$p!%QBDp!#nC0!%mF0h!#Q{$@}Q?!%|T$>Q?oO2SA!wM$fp!%XB'Q3=Q1:Q@~O!,W1$:Q?p!s1,qO!0I%%3d!z{%A!#:u,d!$}s4f!zx7A3!,n@/!{s+UO2SA4Q@u!{+3j!{+7A5!s`&!#f@$SA6!tX,g!$:V$@D!sX17!,oH~!,oH~!,oH~!,oHd!#>LE!$Z1+!$<1@!3co$!,orx!xe6!,oo=!z>&Pf8!}e%A8!#CH$A!,p&~!#5u'i!#5u$jp!#5u&m!#Oc-!+sJ$!#6;$Hp!&Lw&!#Es$p!%le&_p!$E1&b!,p#S!#E;$}!#MU%}!,o{'A2QA3Q;\Q;^Q;_Q;`QA4QA5QA6Q!|k%!-]vE!#Kz:g!#VoAYQ34Q!-]}'!#Vq<Q1lQ?hQ1{Q?W!-c6$2SA9!%4`-!uyDA9!#wR$!0X~$Ff2Oc!%dL&!#|t+!#8\%1!$1d,!#8Z5!#8M$!#85'!#7xn!$1T%U!,I`&;!ti3!t`2!tZ%!tEUQ@~p!#S|&f!#98$!#d@%@!$,W%0Q@Og03NVQ1?QA1Q9WQ?WO1O3SA:!#=$%3!,VU35O2SA;!u,/I!u2$!u,$Np!$'I,!#<=&eO2SA!1Qw%!%etG!u?,!#=H&OO2SA!%e=+gQ@O!uE&V!uE/!#z6&!~X%>Q!u=/SA?!xu/!u'&!$5Z~!$5ZXV!vW+4!w1$@p+04Up+04T!$5Z+Pp+04!&_Y+44O!$5Z7Gp!wU+p!$,W'p!$?;'p!$5x0!$5Z08!$5Z:X!$5Z97!$5Z5!xR%!$5Z-X!s8$!#K3%1!$+^%4!3sS$SAA!$5Z145!$5Z57!$5Z144!$5Z~!$5ZPAB!$5Z4!z%'!#3x-!|7-fxftfpQ!|0$QA=!#E/5e!$A&,\fXf!s|$!|WQ!&?O+!|S$!#42%V!#42%A;QA?QA?f!,Vl,6!,Vl,!$482Lp+04K!uH0!t~/i!#m7%!us,f{fwfsQ><!$A:,=!$A:2>!uX%_f[fWp!$=:5!ugA!&6$+p+03l!uX&Y!,Vb16f!,VbA!$?E&!#JL+B!u?%!|Z%!#5++fO2!#5%%!%s|Kp+!&fG'QA>!#>K$jp+03hQA>!#4~%W!#4~4!+HM$!#4{,f0OKSAC!$8N9A?QABQ1CQAC!,W5,4K!uS$!#5G0lQ=E!x'3!+D&&SADp!$BL5i!um+!$A~7p!u|;!vl'Q!um%m!,I<64!+f\&ADO2SAEp!#Ac%1Z!,/K74MO2Q@nQAE!#j\$!sP'7!#:}+Q!vT$!~r,!,W5Q?lQ@W!v[/!u|'j!u|+=!v%P!u|'Y!u|%n!u|8!#cD&lp+01[!uq-@UQ@VQ@X!#kW$!sD'!ue-Y!ue6SA!#H$$!,Vp2!}{'!,Vp?A!#4w/M!s]$!,VpE!sP'!#<L~!#<LXZ!#;z+9!~6%Yp+04X!#<I+!u6$!,op+48!#<I8!y$%p!#58'p!#<]?!#<I0<!#<I:\!#<I9;!#<I5!z$%!#<I-\!s8$!#<I29!#_x$!#<F19!#<F5;!#<F28!&3'~!&3'U!,Vp6!#4l1!+@,&SA!wS$!zF'!}n'l!}n+!$O{Fp!&;;,!t2-l!#@;%!$dr$40!}{8P!#4y&GO2SAIp!#c0%1]!#4y8PO!%~e/PO2QAIQAH!~F&]!~F0AH!~F6!}5/!$S9$!,WJ>!vU2n!vU+!{9$Np+04!+-Y,m!vU+!$SWKp!$:{$!wa0!vU%!'/{$41!,W_64!+mt&AJO2SALp!#L<%1^!vU9Q!vU1QO2QALQAK!vU&^!vU1K!vUB!#G|%!,Wr<4Q!sM$!#5-~!#5-Y!,OS+4=!v~%]p+04\!#5-+Xp+04!&_P+!&,o$!#5-4!yQ%p!|J+p!#5B?!#5-0@!#5-:`!#5-9?!#5-5!yn%!#5--`!s8$!#5-2=!#5-7=!#5-5?!#5-2<!#5-~!#5-U!}Q?4!+=y&SA!wW$!zb&@1!}G&!#O07p!}Q;!#?f&!#Hk%3!,Wp64S!}:'MO2SA!xz$1p+01`!}:9S!}:1SO2QANQ@2!}:&`!#@102!}:8!ux@1!ux+!z[$!}:'!{/'0!#4K'!#R9<p!v/6!w+2!#4K$!2;g$44!,X@64T!v7'OO2SA!tV$2p+01a!v79T!v71TO2QAQQAP!v7&a!#4K0P!v74!#4#-!w_&!,XS<!#Uy%!#4I~!#4IYb!wq,!1s'$4ap!~r$!#4I'\p+04!&^>+4@!#4I8Sp!$dr%!xq&p!#4]?!#4I0D!#4I:d!#4I9C!#4I5!yq%!#4I-d!s8$!#4I2A!#4I7A!#4I5C!#4I2@!#4I~!#4IQ!#iv$f0!}O<!+;e&SA!w\$!wf%!x5,2!}O+!#\lFp!}Y+!t20!%=|$SA!,RU$46!,Xh64!$E<&ARO2SA!s9$4p+01c!}O9V!}O1VO2QATQAS!}O&c!}O1S!}O-!u~94!u~+!};%p!#J`03!u~+!#_qKp+!&WU'!w2+!u~%!2/-$47!,Y864W!u~'UO2SAWp!#Q-%1d!,Y;74W!u~1WO2QAWQAV!u~&df1!u~+1QAV!u~+!#3}-!#?=%!,YK<!#Mw%!#4G~!#4GYf!wi,!/bU$4ep!~p$!#4G'`p+04_!sM,D!#4G8!w/$Vp!#7''p!#4[?!#4G0H!#4G:h!#4G9G!#4G5!yn%!#4G-h!s8$!#4G2E!#4G7E!#4G5G!#4G2D!#4G~!#4GZ!}A5!+9k,!wX&QA!-<x%!#TRBp!}>1!s}&A!#:R%9!,Y]64Z!$R=44!00%$!~n%!|+$8p!1pZ$!}97Z!}91ZO2QAX!uB+!~Q%!#[3&gf4!}F+4QA!#[3+!tc2[!tc68!tc-Zp!#Nd%1h!,Z$74!-7I0!s5$AZ!uT+!tc%[!tc&hf5!tc+5QA[!tc&!~_/!#=u%!,ZE<!#Kr%!#3%~!#3%Yj!~Z,I!xv%ip!}R$!#3%'dp+04!39g+4H!#3%8[p+04!w?$!#5e$p!#3=?!#3%0L!#3%:l!#3%9K!#3%5!#N}$!#3%-l!s8$!#3%2I!xN&\!#3+2I!#3+5K!#3+2H!#3+~!#3+[!|%,]!|%6:!|%+p!#J:%1j!,ZK44^!,ZK5p+01k!,ZN14<!t26!+,H&!$bd$O!,;n44_!}&1_!,3L64!+&Z&O2!s~+!wt%]!}D&lf!0SX+9QA]!}D6!#:r%!,Za<!#Hm%!}D~!}D[n!|u,M!wt%mp!{m$!}D+hp+04!&AB+4L!}D9_p+04^p!#4$'p!}X@!}D1P!}D:50!}D:O!}D6!#Kx$!}D-5!t&$M!}D3M!#=G7M!}A6O!}A3L!}A~!}AY!#Jn+!#[`-!,Za%!,ZW1n!,ZW14?!{u6>!|d6!,ZW1o!,ZW14@!sn6?!sn0!}R5c!}R1c!}R8@!}R3!+<O$SA^!}R%20f=!}R+=QA^!}R6!#9C%!,Zg<!#Ex%!}R~!}RZ52!}',!#x1$51!{{%!}R+lp+04!%Ge+!#ii$!}R5cp+0!${b$!#46$p!}f@!}R1T!}R;4!}R:S!}R6!#I'$!}R/4!s8$!}R3Q!}R8Q!}R6S!}R3P!}R~!}Rb!,Z]022!,Z]14C!{a6B!|N4!sf+3!,Z]14D!sf6C!sf-!}45g!}41g!}48D!}43!+8<$SA_!}4&4fA!}4+AQA_!}46!#93%!,Zm<!#D'%!}4~!}4[6!|e,!%%{$55!{]%!}4'!#9V$!$QZ+!#b{$!}45gp+04fp!#3p'p!}H@!}41X!}4;8!}4:W!}46!#G6$!}4/8!s8$!}43U!}48U!}46W!}43T!#;`~!#;`a!|F'5!,Zm14G!{[6F!|F@j!|F1j!|F8G!|F3!3K5$SA`!|F&7fD!|F+DQA`!|F+!t=3k!t=1k!t=8H!t=3!+4g$SAa!t=&8fE!t=+EQAa!t=$!}9/!#9<%!,[?<!#DB%!}[~!}[[:!}4,!$1v$59!|+%!}[+4p+05!2wY+4X!}[9k!x>$p!#4?'p!}o@!}[1\!}[;<!}[:[!}[6!#GM$!}[/<!s8$!}[3Y!}[8Y!}[6[!}[3X!#PX~!#PX[!{X0!-&A04!-&A74!-&A,A\!{K&:fG!{K+H!sN+1!$=;&!{3/op+04nQ!,[L~!,[L[!%R}%!#_h1\!#_h+!y+$5;!,[B14[!%bZ-!s[%!'WE$O2f!+vp24np!~1+p!{aE!{R'!'<h$dQ?lO1SAbp!#RQ$ffY!'l}N!s-$!,&6[!s-&!,NU,!s-$!,ZF&!,Z</!#GR%!#4b~!#4bY>!w},]O2SAcp+05=!#36$!#4e'8p+05!2vj+4\!#4e8o!x>P!#4e0!7:]:5@!#4e9_!#4e5!#J`$!#4e-@!s8$!#4e2!%ro$SAd!#4h2]!#4h5_!#4h2!7:x~!7:xS!,Z?~!,Z?W!#341^!#34,>!yr$!#34%Ac!#3&+Ad!~x6!#FP%p!yjJ!~x0!~p%aQ!,ZG~!,ZG~!,ZGw!w`2_!w`-?!we$!,ZG14^!#7n4^!#7n:!#58%!wyK!wt6bQ!,ZY~!,ZYK!,ZO/!#M|%!#7^~!#7^Y!'Kw+4aO2SAep+05A!#6/$!#7^'!#=5$!sP,`O2SAf!#7a553p+052!x6K!#7a0!7AF:5D!#7a9c!#7a5!}g%!#7a-D!s8$!#7a2!&S~%Ag!#7a2a!#7a5c!#7a2`!'oQ~!'oQd!yd~!yd1!ya$e!~v9a!~v-!yg&!,ZR$Af!~l3`!~l<!yfY!~l-dQ!,Zd~!,Zd~!,Zdf!wY2b!wY-B!w^$!,Zd%Ae!#<3,g!wO74!wTP!wO6eQ!,Zl~!,ZlP!#SV%!#75~!#75Y!$fv+4!4eS$5Ep+05D!#72+@p+05!,Ds+4dO2SAh!#7267p+056p!#9t'!x0A!#720!7H,:5H!#729g!#725!#N%$!#72-H!xx%!#721e!#UT7e!#7/5g!#7/2d!#7/~!#7/~!#7/b!~K-h!~K9d!~K-Dp+05C!,Zl14c!#Bv4c!#70;!y_Lp+04m!~_6gQ!,Z~~!,Z~~!,Z~U!wR2e!wR-!~/&!,Z~$Ah!wH3d!wH<!~-Y!wH-hQ!,[8~!,[8H!#Uj%!#6y~!#6yY!$q++4iO2SAip+05Ip+05!2Hx+!|W&!sP,!2Hx85;p+05!sW$!#9`$p!x,@!#6y0!2Hx:5!2Hx94!2Hx5!#M9%!#6y-L!s8$!#6y2!%ko%Aj!#6|2!2H{54!2H{24h!#6|~!#6|~!#6|Y!~G-k!~G9g!~G-Gp+05F!,[;14f!#6s4f!~Q<!yTGp!$%y+!~Q5jQ!,[M~!,[M~!,[MD!wA2h!wA-H!wF$!,[M14g!wA5g!wA'!,[_2!}tM!wF$!wA6kQ!,[_~!,[_@!#N/%!#6d~!#6dYN!wU,mO2SAkp+05Mp+05L!#6d+!x,%!sP,lO2SA!-2?6!#\_%p!#9N'p!#6{?!#6g/50!#6g:P!#6g9o!#6g5!#@}$!#6g-!yn$m!#6g2!$tC&m!#6g2m!#6g5o!#6g2l!#6g~!#6g~!#6gP!~C-n!~C9!-OW,5Jp+05I!,[b%Ai!#Qx,jO2!,[j3!y2Cp!~91!~/6mQ!,[j~!,[j~!,[j3!vt2k!vt-K!vy$!,[j14j!#694j!#69&!,[|2!}AH!w5,!w06nQ!,[|~!,[|8!#Hf%!#61~!#61Y!$i`+51!wj%Qp+05P!#6-+Lp+05!,9Q+50O2SAn!#6-6Cp!#[A'p!#VK'p!#6B:!#6-04!#6-:T!#6-853!#6-4!#;u%!#6--!#zv$!#6-151!#Uj651!#6'4!t4$!#6'-50!#6'~!#6'~!#6'G!~+-q!~+9!-Lh,!#<H&!,[|$Al!}z3l!}z'!,\62!#<GY!}z,50Q!,\6~!,\6~!vm2n!vm-N!vr$!,\6%Ak!#9i,mO2!,\>3!|mC!vh2!vc61Q!,\>~Q!,\4/!#RJ%!#5W~!#5WY!%Vh+55O2SAop+05Up+05!%Vh+5!~~$!%Vh+5!%Vh8!#NS%p!#8>'p!#5k?!#5W0!%Vh:5!%Vh95!%Vh5!#;@%!#5W-X!s8$!#5W2!%Vh&p!#5Z2!%Vh55!%Vh254!#5Z~!#5Z~!#5Z>!}b-t!}b85!-K,,!y#&!,\714o!#@W4o!#5[&!,\I2!#;oLp+059!}v63Q!,\I~!,\Im!vf21!vf-!#?S%!,\I$A!'$c250!v\'!,\[2!#?RY!v\-4Q!,\[w!,\Q/!#;h%!#5L~!#5LY!%Oh+59O2SAqp+05Yp+05!%Ok+!#As$!%+1+58O2SAr!#5O6!#IN$p!#86'p!#5c?!#5O0!%On:5!%On95!%On5!|3&!#5O-\!s8$!#5O2!%On$SAs!#5O2!%Oq55!%Oq258!#5O~!#5O~!#5O5!}^-w!}^9!-In,5Sp+05R!,\T152!#5F35!'KV&!,\f3!#;YGp!$Bv+!}h56Q!,\f~!,\f\!vU24!vU-!|P%!,\f153!vU53!vU'!,\x2!#?5Lp+05=!vU67Q!,\xo!,\n/!#7f%!#57~!#57Y!%Oq+5=!wR%]p+05!%Oq+!#AP$!%Oq+5<O2SAt!#546Op!#Hl'p!#Ro'p!#5H:!#540!%Ot:5!%Ot95!%Ot5!xJ&!#54-`!s8$!#542!%Ot75!%Ot55!%Ot25<!#51~!#51~!#51+!}Q-z!}Q9!%5n,5Vp+05U!,\n%Ao!#N+,pO2!,\v3!#:qBp!}G1!}=69Q!,\v~!,\vK!v027!v0-W!v5$!,\v156!#4[46!#4[&!,]02!#><Gp!$<a+!vD5:Q!,]0g!,\~/!#O4%!#4S~!#4SY!%O{+5AO2SAup+05ap!~|$!#4V'\p+05!%O~+5!%O~8!#=8%p!#7:'p!#4g?!#4S0!%O~:5!%O~95!%O~5!xG&!#4S-d!s8$!#4S2!6x&%Av!#4V2!%P%55!%P%25@!#4V~!#4V~!}C/}!}C9!-G4,!#HZ&!,]%$Ar!}938!}9'!,];2!#HYY!}9-<Q!,];~!,];:!v%2:!v%-Z!v-$!,];%Aq!#7P,sO2!,]C3!#=5B!u|2!uw6=Q!,]C_!,]6/!x6&!#4&~!#4&Y!%O^+5EO2SAwp+05ep!~S$!#4&'`p+05!%Oa+5DO2SA!,wJ6!#93%p!#6l'p!#4A?!#4,0!%Od:5!%Od95!%Od5!xG&!#4,-h!s8$!#4,2!%Od$SAy!#4,2!%Og55!%Og25D!#4,~!#4,v!|y,p!,]9,!||2!-Ed,!#9e%!,]915;!#>D4;!#41&!,]K2!#GQLp+05E!}86?Q!,]K~!,]K+!u}2=!u}-!#JL%!,]K$At!us3<!us'!,]]2!#JKR5!us4@Q!,]]W!,]P/!u5&!#3}~!#3}Y!%PZ+5I!w0%ip!~H$!#3z'dp+05!%PZ+5HO2SAz!#3z6[p!#8l'p!#O7'p!#46:!#3z0!%P]:5!%P]95!%P]5!xA&!#3z-l!s8$!#3z2I!#NV7!%PZ55!%PZ25H!#3w~!#3wm!|o1D!|o9!-DC,5_p+05^!,]P15>!#3n4>!|y'!,]b2!#FgGp!$GN+7!|y4BQ!,]bw!ul2@!ul-!#<?$!,]b15?!ul5?!ul'!,]t2!#IZLp+05I!,]t/!ul%CQ!,]tO!,]g/!#Kd%!#3_~!#3_Y!%Ru+5MO2SA{p+05mp!~0$!#3b'hp+05g!sP,!%Rx8!zZ&p!#6F'p!#3s?!#3_0!%Rx:6!%Rx95!%Rx5!x>&!#3_,6!t&$!%Rx25!%Rx$SA|!#3b2!%R{55!%R{25L!#3b~!#3bd!|k1G!|k9!-C+,5!{D$a!,]j%Au!#JG,vO2!,]r3!#EzBp!|a1!,]r/!|W%E!,]rj!uJ2!5-N,5c!uO$!,]r15B!#374B!#37&!,^+2!#H_Gp!$1E+!,^+-!u^%F!,^+K!,]w/!#Jl%!#32~!#32X6!%TU+5QO2SA}p+061!}[%!#32'lp+05!%TX+5PO2SA~!#356!wj%p!#5t'p!#3I?!#350!%T[:6!%T[95!%T[5!xA&!#35-4!s8$!#352!%T[$SB0!#352!%T^55!%T^25P!#35~!#35[!|`1J!|`9!-Ae,!#RB&!,]w$Ax!|V3D!|V'!,^12!#RAR!,^1-!|V%H!,^1Y!uC2!5%&,5f!uH$!,^1%Aw!#5I,yO2!,^93!#GIB!u>2!,^9/!u9%I!,^9C!,^+/!#IS%!~a~!~a[!%V&+5!%V&$65!}+%!~^'!#<`$!%V&+5!%V&85gp!wM+p!#L+'p!~o;!~[1!%V&:6!%V&95!%V&5!x8&!~[/8!s8$!~[3!%V&$SB1!~[3!%V,$SB!~^2!%V025T!~^~!~^W!|8-M!|89!-@9,!#D%%!,^+15G!#<74G!~_'!,^>2!#PyLp+05Q!,^>/!|L%K!,^>C!u72I!u7-!#S-%!,^>$Az!u,3H!u,'!,^P2!#S,R!,^P-!u,%L!,^P5B!+4[$!~H,!#H9$!,^P3!,^C/5n!sP$!~m~!~m[!%8N+5!5,j$6!~b$!5,j+!~}&!sM,!5,j8!#>t%p+05jp!w{+p!#3-:!~m1!5,j:6!5,j95!5,j5!x\&!~m/!s=$!5,j25!5,j75!5,j55!5,j25!5,j~!5,jRi3^4Hc4!,^:$^i3_3ms!&lO$_!z7/!#CS&VQ1iQB3!xQ$!,^:>5!%WX$SB!u]$!vZ$H!w;%1Ip+05L!,^:/B4p+04]!,^:25KQB4!,^:<5!-@s$SB!1]r%!,^:15oO!%YP-5oO2!wm+!-a_$SB6!%YB$3<p!,^G1B5p+04^!,^G25n!sz1nO2QB5!ui+1zO!&Q#%3;p!,^Q'O5SB7!tP$!up$!y_3L!tZ&8f0O2SB9!ye'QB8!'F>%O2SB:!wy$!'N&$lQ!sL,!sh&!z30SB;!uK,g03PX!tL/!sY&3NO2Q!uw2!,_}&5K!'D`$1!':q%5K!'<K35M!'<K5!sd&M!'Q$05MO2SB<!'<F15O!'Q';5L!'xE%!sg'L!+l-35N!'zb/!sd&!'b1@!,_P$!+~H<Q!,_0%5P!'aN>Q1AQB:!u`,_O2SB=QB<!v?3O!'?d6B>!s`&!ut%SB?!u\,OO2SB@!vE3Q!'?e6B!1p[%!u}&!sj,N!vH5P!vH:!+eHW!'<sV!'<F$!,TV+BB!'=KA9Q34Q?Z!sV+C!'Q|,!tO:!szI!86M-!'=dG!vF&!}e%?R!,SO+?[!#3z$!s?%ef!}Z$DQ1{!'\W$!$cQ&SBE!w?-!'<p'f0!#;3$Qf4O!'L4;!tP$!+E_$0O8!#j>%!}{&!~?/O5Q!,f1&3=p!,f1+5!5<W%BF!,dV14>O!,dV/5!5<Z15!5<Z15!5<Z5SBGp!5$B$!,f1/5!-Df$SBH!,f11BH!,f174?!tY2!tI3i!s62oO!,f1:BIO2!,f175O!tb&J!,a_$BKQ>!s6$LQ24Q!,ev562!,ev:6!xA$M!,ev'!s1&!s$%!,ev%BKQ!,cm'BJQ>SO2SB!t>$O!yG%!sG2!,d_'BPQ>WQBKQBO!sk4XO2SBQ!,dJ$BK!,dJH>ZQBNQBQ!+w]bBJQBJ!+v[%BJ!,d?'!,cV/BRQBP!#50+_O2SBSQB@!#5j2Q!#5j7T!s`&!#5A$SBU!#4~+Q!'c335S!#5g7!,d|%!#5D%SBW!sj,PO2SBX!#5m2R!#5m5SBYQ>fQ!,]b%!#IG%!,]b$5Tf4p!$fL&Cp+05F!+dS<p!,][$BLeO3Q!v:%BSQBTQBUQBVQBWQBY!2$RM7TQ!7;95!,H<=5q!4r&2g!,G\3=5f7!sJ-!94O~!94O$!'c&$h!3Fx$!5$[/!8Jki6`!,H2&pO2O3SB!+}3$2!'d7I!#96@!7o0$`!srh!7o,,BZQ!9Xfj!2$:-=6Q3mO3!7Ll+h!u{m!'iWK!srA2!sr9!8NNQ~QBC!89E0O!2R6e!2&\0!}`?!#9^$3zf1!2%Y+3HQ!9Xz$IQ3f!s;$=9!'U4-f?Q!8^0$PQ!7?u$!#JT$!#9<%!898K!s+/!'U2Cp!2&+3f!8Kw+5!-mJ$SB[Q9!2xc%98!+/6'5!-Ci$SB\!#:J%!'U|$5QO1p!#ZK&Tp!#^F$!'U|'67O2!#67%S!#67$0!#6<'Bp!$15&Ip+05JO@!#6FA4!#MG0!65M$SB]!5,[,Q1PQB]!vd+O1e!#e,%!,jF6BH!#Te+!#>u$!sK%!#Ax+!,jF3BFQBG!,jF'A!#A-$!#R}'62p+06!0{L%!#\x2BJO2SB!vQ$op+05n!,jI15!v{$_!#\~+B]O2SB`!,jW3!#p+Gp!$F:+!,jW'SBa!,jZ%5R!,jZF?lQ>iQ?kQB=QB>QB?QBA!,iQ/BWQBYQ!,iJ~!,iJ9!,i>,!,hl5BbO2SBc!#JV'd!t4ABc!,hl5!,h]@!t0%eQ1{QBb!,h]V!vp%2L!se$QO2QBe!,hc/!s=&SBfO2SBg!~E/!#@o+UO2QBX!#AN2R!#SV<O!#P4$B@!#A;2Q!#P&64b!tl+!,gg'B!,f=&!,gg$!tu+hO2QBf!+Th0!sC$!,b|'Bg!vL$f!,gZ+Q>y!t/+4bp!#4-$!+Q}15TQ!+Q}05T!ty&!u0&!s5%SBi!+Ja2!s@$!,dJ1Bi!#3-$B!8z1'!,dJ&5U!tI%!tV%!5&%$!+L6-5YQ!+L605!5F-&!tV&!s5%SBj!tV4Y!,gR4Bj!tV&!'mj&!tV,!58R%!tV%!9|p%!+QJ,5[Q!+QJ05!-:u&!tV&!s5%SBk!tV4[!,gR4BkO2SBl!tY$!+>Z&!tY,!,o]$!,WF>!,fi,!,dtD!,c`D!,afD!,`u[!,`/JBcQ5wQ!,_ndB!'q2+!,^u/!,\>p!s+$!,\6E?9Q?:Q?;Q!,[#'BbQ!,Zn,BeQ!,Zb'!,Yo{Bg!zp&!9\9%!s3%!,u@%Bh!z~&!s6&!s3%!sP%p!#;&'QBf!,Yf'?p!$q$&Dp!$2{&N!,Yf~!,Yf=!$-r%!#>69!'H$$!#qj%!,Yf%A{!$#I,|O2!,Yn3!#=vLp+05W!,Yn/?lp+05Q!,Yn=g03R>QB!t7$Np!#?x2!#?Zlf7p!#DI%1MOP!,/a:SXSBmO2SBnQ!#AV5!#AI$B!$XL%!8DW$Bo!tnpg03U4SBp!tv%!,-W%Baf7!vi&!#Ad6!,,;3!#yi1!-p#&SBq!y8,fqfmfiQA~!#yl2P!#yl&!+q_,fMp!$5'T!$Rb%OOf9!u3&!-p2&O!#yl-!7WW$Bs!,,M/!u82!19;&SBt!#FZ+!+~>%A}!#E~,0O2!,/U3!$'GB!u32!,/U/!u-%U!,/U4Q!,,H4Bn!u&0!-j`,63!u+$!,/N15RO2SBu!yi$uQBo!,/O1!$,SG!u2,!$Lv0VQ!yY%Q!,,$HBs!uC6!w2<A}QBo!w'i!$<F$U!t|&!,&7$Bv!,+YB[O2SB!%#[-64!w+$!u51!{S;A~QBo!{Bi!$Z~$T!u5&O!u5%xO4SBy!tl7!$%Z~!$%ZW!15b+5`!zh%@p+06?!$%Z+;p+06!&Z?+5_O!$%Z6!y<&p!$5z'p!#9\'p!$%x5!$%Z0c!$%Z:C!$%Z9b!$%Z5!w|%!$%Z-C!s8$Q1!#TX0`!$%Z7`!$%Z5b!$%Z2_!$%Z~!$%ZOSBz!'ud3!{i1BrO2SB{O4QBwQByQBy!,+@2!sV'B{QBxp+05K!,+@3\!,+@0]!'t[067p!$;{$!#?P7!2]G$!t3&!,;k15S!$6a-B[O2!,Tc0p!$<,Np+05]!$X]&OOf<!#7Z%!-w8&R!#?Z-!'t_,4f!,+EA!$2=&Bvf0O5SB|!'ru9ByQBzQ1CQB|QB!v2%!uZ$Q1AQ24Q?F!#[%&[!z43!/L0+SB}O2SB~!t/$0Q1AQB}!s2%SC!zK$Up+01Q!+md$!t-'?GQ!sC,3C!sH6!+n-<!sZ$4H!s_'!'oy$iO9f6!$#5%~!u20!#_\&1zO2SC1!-N<-!s?&}O2SC!#ae$!ue&!8gv%{f2Q!$?-$SC3f0!,f1/!t'/!/Bi%4!sZ%4!s<,!vA&f0!s[6!&dv%!9M^$f6!s<,!s[+n!+F%&!,g=-C4QC4!,g=>f0O1QC!,gr/!sU01!sU1!wq%!#{X&!wD'!x$/O5Q!8=1$!8P[&Q!8PV+Q1ag03VOSC5O1Q!8P:$!4mj'p!+rE%5T!4mb+g03Wkp!,2'%5S!st,aQ!si&!,vX'5V!sN5p!&[8&e!sG,!#5}+C!$D;,C!#5i,SC6!#t1%!z|+6!xc$7!#Zp%S!#UE$C8Q!#u='S!$0r4U!#vm6C9!sj&!9K7$SC:!sj,U!#vm4W!#vm6C!5\'%!#Y}&C<!sj,T!$,Y4V!#vj6C=!4m[,5W!,tUE!v#&{!:'$$C>O2SC?!~=,!uC$!,19%B[Q!s1$!,tD?C?QB[!2{Bd!#xv$!3NG+!wP$C>Q1z!,tJQ3~Q1z!#|X%1zO2O<SCAOBQC@QC@!s>&C@O2SCBO<QC8QC9QC:QC;QC<QC!sE$!+oxZ!$0r%!,t7O?R!,t+2!x4?O4!{W$7!u8$!4kK/!||$!#7R/T!{T$!#560!#5\'!#56&C!$&O%!sj%Vf!s;$!$0Q'!z5%!y:%EO2SCF!ss%!sH3!#6c$G!sy%HQ>WQCDQCF!sN5!w{-zO1SCIO2SCJ!$&q$CD!$&qAf2f!3%R%!tu%KQCEQCJ!z:fV!tm%!z:+V!z:%CIQCA!$'#%1O4QCH!}g&!6'6$SC!5SW+5W!#3?4Y!#3?7M!sj&!#cz%CN!sj,YO2SCO!#3B2[!#3B7!$+W&!9`=%CQ!sm,X!#3B4Z!#3B7R!3JH2!#nE3!$%K36P!+gi/!s22!,m</!s6'7H!sM/O4O4SCS!$%SY!99Q94O6SCT!#}pA!$$d$6O2SCU!-b++2u!,z$$CV!#o$+!#c<A!#qCVCVQ2sQCU!$'4'!u?95O6SCW!#}`-!sN96O6SCX!#}<O!97M@lf!$<B&!:wB%lQBDf4O2f6!#cF?!95x263Q1{f7!~P&!/Pc&!#3e%[f7O2!#[|$[f4f5!:Bx/!#zR5!tz$|Q4AQCCO1SCYe!s8$!#z+%O9O7!#@1%A:!#?d0!#>Q$!5-F&x!#?M&g03YPO6!#?Q2Q1PQB[!+{z$CZQ6xp!'Ip&!#?U-C6f0QCZQ1PQCZ!3C?'Q6xO2O1SC[O2SC\!#9Fp!+lE$!$Bb'!#9FFf0Q?[!#9EK!-4&+!uI%2!:jL%1SC]O2SC^Q!#>I&!sI%!3<Y+C_!#>YF^QC_!$;@bCZQCZ!#=N&ZO2QC]!3:_'!#>XP!uT&!3;E-<SC`!#>Z'!#>Ot!+qH%Z!33z$!-3kW[!3JL-!#>gS\!#>g1!x6$1!{Q&a!#>p-QCaQC[!#>n%!#>U,!sA$G!sX&b!#<g$c!#=l&QCbQ!y@%dO2SCe!#>\%!sF0!u5+!#>\$fQ>WQCcQCe!sN3!w}-!sY&1SCgO2SCh!#>_%c!#>_FCKQCdQCh!z6dbQCb!z6'b!z6%CgQC`!#>O-fQCLQCMQCNQCPQCQQ!#<BD!#;B[!z$FCV!,'V'!#9a+CT!#:q[CW!#:tA!#<711!-}c6!#:FpQ1IQ?[f!;%,'lf4QBE!#:FWI!#:D+zO2SCi!$92$!#:]$!zT$i!,,n%!{%,!#:\T!#:T5O8Q22g03[3O6!#:T+!#RQ%22!,FY468!#S['!$kb'!$`'$E!,FY1!#M\%!+yn&5R!,D-5S!,D-$5S!,D-,!sO-!}{%!,GS/5T!sx,S!,GS<5T!sx/!sO-!$jd$A!$jd-!$hi%!#h0~!#h0Y!&LD+5f!#aI$!wI$!;5/+6Ap+06!&Ql+5eO!#h078p!#bQ'p!#`''p!#pj'p!#hN0!#h00i!#h0:I!#h09h!#h05!$kt$!#h0-I!s8$!|X,!{g%f!#h07f!#h05h!#h02e!$vM~!$vMT!zP+!#O8%!zt+U!zt6W!zt&!6-H-5!6-n-Dp!,MD$!#`1&fO2SCjQ9F!,'k%!#N+$!t3,W!,'k&!sK$!,'k&!#On%SCkQCOQ2MQBl!#NE0l!sN&!#OO$SCm!#O1+[!#\94!/G/6SCn!sj&!#OO$SCo!sj,!/G545!/G56SCpQ9NQ!5{d%!#sF,M!$^\<QCkQClQCmQCnQCoQCpQ9RQ!5xV+5[!$Eu$\!sx+L!,'j=!ss6!5w66CqO9QCqO!5w62p!6+0$P!u}&!5v?0O2!sT6Z!#8O+!5vm=:O!'[a-6?p+06!1v<~!1v<Y6!%|J,!3:&$6Kp+06!1v9+!#4v%!sM,!1v986=p+06<p!#vI'p+069p!#5#:!#4f0!1v9:6!1v995!1v95!#v{%!#4f-!}^$k!#4f2!1v975!1v955!1v925!1v9~!1v9S0!zT0\!u>&]!zT,Q1l!5nV$p!#u'$!sF$!5~c$SCrQ!5vQ+!sF%CrQ!5vB3>!{+1Cp+06!-'>~!-'>Y6!+H\+5oO2SCsp+06O!yX%!{/+Jp+06!+gp+5nO2SC!&$D6!#=A%p!}n+p!{F@!{206!-'A:6!-'A96!-'A5!#=s%!{2/R!s8$!{23!1mu75!-'>2SCu!t7'!{50!1mx~!1mxU!zj+!,wF%5!5~y&!/nK%!5u\&p!6#<$!sI$!5~z$Q!5uR+p!6#7$!sC$b!sC&!5u12B!{<1Gp+06!1fA~!1fAY6!%gk+6!%'=$6S!y_%!{9+Np+06!+^f+62O2SC!0t866Ep+06Dp!}{+p!{M@!{91!1fA:6!1fA96!1fA5!#FB%!{9/V!s8$!{926!1fA76!1fA56!1fA26!1fA~!1fAR!#AU$f0Q9l!zz$n!5kT'p!5}V$!z`$!5}7%!5t&+p!5}L$!#Gq&!sC$!5s^2F!z}1!#=F$!z}~!z}[!%`4+6!$FE$6W!yK%!z}+Rp+06!1^f+6!1^f86Ip+06Hp!}a+p!{6@!zz1!1^f:6!1^f96!1^f5!#@Q%!zz/Z!s8$!zz3!1^f76!1^f56!1^f266!zz~!zzY!{$,u!zz0g!z]&!5|E&v!zz/h!sC&!5|%%!5rk,!5r^,p+01j!#BV+f!vQ$!5r^,Q!5rR+p!5|u$!sQ$j!sQ%=O4Q:NQ!5a`%p!6|~%5l!5ac&3\VSCw!5ac$Cxf?!5ac'!sQ-CxO4!s;-!t/&l!#kg+Cx!5ai%?O4fHf1!5ai2p!6RT%5k!$-Z%CwQ2!5al&>!,`o$!5al-5!&f;$SCy!yJ'!%;4&lp+05o!-:h:6QO!-9^'!%:t$!#><0!-:hE!ui$nQCy!t0:P!t0-nO2SCz!t30n!-:h$CyO2SC{!sA+QC!:S/$!-:h$C|!~Z$AQ1W!s?,XO3SC}O2SC~O2SD0O2fRQ8rQCzQD0p+05c!s4${QC~!#Q>%!/0~%D!5uu+5l!#{h4n!#{h6D!,P-%5!5sz%D3!sj,nO2SD4!#Rq160!#Rq6D!,OC%5!-35%D!,OC+5!s6$7!#Rt2o!#Rt6D8!-<x,!#ZN$!v~$d!#Rt>{e!v-$|QC}QD1QD2QD3QD5QD6QD8!-<x,!sv$5cO!-<x<C|eQ4b!wP+!5\q05!&io$SD9Q!-=,-D9!$dL+!s3,!$gC-!s;&!-=,75!929%D!-0}%D;O2Q1{QD;!w+0Q4oQ!sI&!-=,76!/u<%D!-0A$SD=O2Q1IQD=!-=,3!sI&!-=,46!5kg%D>!zF,!s]'yQ!s<'!-=,36!5`$%D!->,%D?!s],_Q!s<'!sW/!5_\%D!<@v&!-5i%62!$j136!/=:+!$_&$63!$j1/!s5&SDA!$g%2!s@&!-=346!58%$SDB!w/&B!zF0!-5l$!sK&!-=046!5+u%DC!v~&C!-5l5!sK&!4u[16!5_H%!-5l2!s>'!-=:06!5_C%DD!s3$!vq-!sC,!sS,8!s6+!vh%:!$bU%!$jk+6;Q!$jk06;!~l&!si&!s5'!ve2!s=%!-=746<!#3y%!;X0%DE!#3c/!ve&!sK%!-=746=!sd&F!ve&F!ve7!sK%!-=716!5_E%!ve4>!sT2!t7%!5_%$SDG!s3$!ve2!5_F%!sS+@!s6+!ve%B!~e1p+06CQ!$p&06C!~\,!s5/!ve2C!~`7p+06D!}f&!-@v%DH!~U3!sK,!-=:46E!sd&!-@v%DI!ve7E!~N4p!#Nv$U!ve7F!~E4p!#kl$!t7$J!s3$!ve2G!~A-p+06H!s6+!-==J6N!-==,6?!5Ot~!5Ot~!5OtGCyO2SDK!#>v$@!-=H/6P!#B4$DK!#<l$5SDLeQDL!4Jd/!5A~+6Rp!67;$!s~$D:O2SDMp!#XT&nQ!5O\0!5O9,p!4M]%5n!5Nz$DN!-8],!#Y$$!s@'O!yc+!5O<,5m!5O<$D!#:`$O2SDQQ!5O<1D9O2SD!8-9$!#>@$S!5O<'DNQDOp!&[k%1mQCu!$iO$?O4p+05Y!,}z+vQDQQDSQ:6Q!t1%!tN+GO2SDT!tN&!$/?@DPQDT!$?^e!vQ$m!$?^+m!5NJ'!5LL%!$],$o!sH,o!5LL+5!9b6$QD7!#Bu2o!#Bu5!sZ&!9W2-!ua'!#Bl11!#37/!sd0!9]6$QD4!#BY160!#BY5Q;MQ!5Ie%!#v0$1p+05FO!5IeHCwO2SDUg03^7SDV!5Ie/6Qp+01lQDR!vA+mQ!5Ih$DUO1SDW!#~1,7p,3SRCp!#RC+BnQ!{<%!#bu$p!7+>&Lp+01HQCtQ7gQCtQBop+01@!,Q#$fofkp!#boT!-rj'p!#EO%!|5'Cwf!$cQ$>!$qK$DXp!|v'!$bP$!,p~%Ct!,q1%Ag03_!3yH&BoO2Q1RQ2H!$$e%2g03`!5[%,!5IJ$;VQ;WQ!5H9&!#H}%SDY!x0$M!x03!#IA5Z!,fh/!sl$6!6'y%D[!y\+62!y\5!6'v7D\!sj&!6'v%D!-Ak+61!#u=-DA!s`3^Q!5ECIDUQ!yE$!5EC3!4{n-5o!5E>6D!/@w&Q<nO!#T4$!5E+,AO2O1SD`Q!5E#6Q;p!s+$r!t75!5D&1DaO1SDb!wQ&cQ!5C}&Q;xQDcO4Q<nQ;yQ!5CP2{Q!5BZ$<m!5BZ&DdO;pB013Bf7!5BQ15n!5-E$De!tG/!-#j'!4~x'Db!#CJ-Q!td&O2QDc!#K71!s@%!5BQ=60!5?a4Dg!u\&!6%<%Dh!y{0Q4oQ!sI&!5BQ=61!t#6!-HC%D!6%N%D!6%N4!sI&!5BQ:62!s|6!%1<$!#Km2k!so2!tm23!so6!/]t%D!6%r/!s<'!si54!5BQA!#J['!#L6,5!#L62!#JA$O2QDC!#D[35!#L%:!#JH$SDm!wg&m!#L%66!#L%4DD!w?&D!#DN67!#Kt78!#Kt98!#Kt7!5DT$!s0$!#DK19!#Kq1:!#Kq1<!{K1p!#In$!#Kq0=!{O+F!vK4=!{Q7p!#J-'SDn!vK&n!{43!sK,!{60D!;11%DG!vK7?!zf4p!#JW,!vK3@!zK4p!$uk$!%1a$6A!vK2A!z2-p!#KG$!yp0!#J#&!#KW,E!#KW2!#Ie$O2QDI!vK4!#J%&!#KM3!#Il$SD!60f%D!9zh0!vK&!#J9&!#KM,D!:sb%DJ!vK7G!#K@7H!#K@9H!#K@7!5DT$!s0$!vK2I!#K=1J!#K==!5BQ'<:Q<=Q<@Q!5?v;6O!#74%p!#74-qO1SDr!tP,!sa;1!4|f1!sX'SDsQ!5?n;6N!tA&t!tA/uO1SDv!5?n;6N!58K$Dw!s[/xO1SDyO3Q!5?4I!5>i+DvQDy!58&QDuQDx!$I1bDtQDw!#Hmd!#wz$N!#HK'6N!5>CODs!5>C:6P!#8?4!5>2A6P!$t_$Dz!s\:SD{!5>5/DrQ!5=|;6O!xW&|!xW/}O1SD~!5=|%!5=WKDrQD~!xSSqQD}!xSdpQD|!xSfO!v/%!xS+O!5=WM!5=L,D{!4jD/<eQ<hf0Q<iQ!5,&06S!5,&16A!-0j/C!s+$D!s+$!5+m~!5+m~!5+m6!#He&DYQDZ!-=S/D[QD\QD]QD^!-<K%<kQ!4}x+63O1p!$$D&6p!#?E$!#pB+!+dm$65p!%^D&Zp!%&`&ep!&3}&ip!%1D&l!4}xZ!&,K$I!#H'$!4}x;5nQD!$P@/!#tv'!#J]$!t{%0!#;%$!#O1$DM!#rO'!4}r5D_!#KR$!#M7$!zz$@QD`Q<oQ<pQ<sQ1IQ<tQ<zQ2vQ!4x<$Da!sY$!s1&!4x<<<~Q1PQ=0QDa!4w$$QDaO2!#KE%DdO;p!#p?&1!4wH'61!4wH,7!$au+Df!4wH$E0!uV-!v611}O2SE!6+r-E2!4wU$E3!s['!#Yk?E0QE!4vhcDfQE2!skdeQE1!#[Een!v8%!#Z{'n!4wUR6!w5%!#4k+0!4wU8!#U4%Q!#Ss'0!#wr36!6ZF6!}R0=8Q!4l&262!}R%3!4l&06X!zp%6f!}k$4!&&F%p!&BG&cp!}Y'k!4l&M!#3H%O3f0p!7||&^f1Og!$0a&h!#bO/6!9a3&!%AR$!#[8~!#[8=g03a^SE4p+01m!-/I%1C!$1&,lg03c5SE5p!wm$CxQDXf0!-<{/6!s'$S!%H<+D>!v~%Qp!$Ag/!xD$7gp!$8hIp!u4+!#`2$!wr$!3Jr,oQ==f1O!''`%2wO2i3`2c!-mw$`!-<y'2A!uG2Q!uB%1!uB9Up+06T!uB-!2M=$!$3G31!uB+!$;1Kp+06;!uB%!tP$3!uB+20!uB4SE!3H'$`SE!&TZ-!$=-%!$7&~!$7&Y!&Nn+6?O2SE8p+06_p+06!2Pk+!$4{$!2Pk+6>O!$7,7!yO%p!{w/6!|-$Lp!$9}'p!$7U'!$7,0!2Ph:6!2Ph96!2Ph5!x-&!$7,-b!s8$Q1!$7,0!2Ph76!2Ph56!2Ph26!2Ph~!2PhPSE9!%F:4!y~'!%SQ3D<!{w%!we+!8Wk$Mp+01IQCsQ7gQCs!#4Y%Af|!-=J$flp!~POp+069!%EY+p!|<$!#4T$n!#4T%2AQE7QE7f!-<w,O!-<w,P!%Dj1Vp+06U!uG7@O2SE!tA$!uk%p!8M1&!#7&$QCv!uJ$v!uJ&D!#7&/p!$FpTk!#7&&p+066!uM%21!-<l1O!%G39!#4y62!#4y+SE!-K6-!uk'BnQ!uW/!uH%!u0V!{0$6p!#a$$!#4j&1!#4j3!t}$`f0!6D}/!%Ho-E7QE9Q1CQE6!uE1!u3~!u3>2!u3,!$F}/2O2!yX7!#6y~!#6yW!'0V+6BO2SE!|W$bp+06!9ls+6]p+06!2o{+6!9ls86!~[-p!#70D!#6y0!9ls:6!9ls96!9ls5!x:&!#6y-e!s8$!#6y2!9ls76!9ls56!9ls26A!&p2~!&p2X!~%'4!#?|8Xp+06W!%cV16!2}v,!#@F&!xM+4!#@-'!$L8Fp!|?+!x8%8p!#jv$!|5'3Q==f4O!=A5%!ty%5!ty&1!ty1Yp+06X!ty3!'Z3,!|V+!ty'5!ty+!$N8Kp+06?f1p!#FU&7!ty,4Q==f5O!1rW/!%QE$!~$,!#?m&!~$~!~$Y!&1g+6FO2SE!zm$fp!|Q$!~$+ap!#BM0EO2SE>!~'7!yM%p!w:+p!~?@!~'1!9fx:6!9fx96!9fx5!x:&!~'/i!s8$!~'3!9fx76!9fx56!9fx26!9fx~!9fxU!|&%7!|&&3!|&1\p+06[!|&3!'Uh,!|L'!xJ+!4}N'!#Ft3p!|9@!#R8$<p!#t-$!|&'7Q==f8OK!&9X$f5!zK$!{},^p+06!9^~1lQ=E!u#3!'Gi&SE?p!#9P5<O2SE!,t8%!#I7Gp!uA+f!u{$@!-DU66`!#]#%E?O2SE!~f$>p!5'8$!,r856`O!&ds-!s5$EA!v%,;!4Zx,SEB!x4%!-RR,:!&:I%wf0Q7gg03d!|8$!&~l$!%}w1!uw'!vVC!4u5'E!wk$!x|&!vV+!4u5'!vNMp!{g$!s[%?!vT8!4u5&ECO2SE!y8$=!,Bw$!vT8_!vT1_O2QED!vT,:!5-4>9O5!-Y<,!yd@!yO0!yBZ!s[&!yC'!x27!-W^E!wi2!4ou'EE!u:/!wi'!4ou'!#QTL!u#$!s[&A!wi8!4ou&EEO2SE!xB$?p!50C$!wi7!4ox0!s5$EF!wi,<!5/s8E!&2F$!-X%2!#TP%Q8:f;!-X%;EG!sX/`!s]$Q8:f<!:5V9<!#<\0!sW&!#<\~!#<\X!2<B+6!$]+$6lp+06k!#<Y+!w|$!'_'+6K!#G[8!y=%p!~2+p!#?J'p!#<t5!#<V0O!#<V:o!#<V9N!#<V5!z=%!#<V-o!s8$!#<V2L!#<V7L!#<V5N!#<V2K!#G[~!#G[U!-X06!~'2!'NR&SE!}<$!zF&E!:06%!#LOGp!$}d+!#c@%!}y8c!}y'HO2SE!~W$Ap!50P$!}y7!,pt0!s5$EI!}y,>!5+yB!#OC%Q8:f>!-W\9!v%2!4q;'E!uD$!#Dq2!4q;'!#OaLp+06J!#d1&!-WG66!4q;&EJO2SE!sW$Bp!50V$!v37!4q>0!s5$EK!v3,?!v3Dcp+06bQ8@f?O!%590@!sO1d!sT$!#4?~!#4?X7!2<y+6!-Mt$7!}B$o!#4?+kp+06!'_E+6O!#4?8!y6%p!{[+p!#4S?!#4?0S!#4?973!#4?9R!#4?5!yS%!#4?,73!s8$!#4?2P!#4?1Dz!#450R!#452O!#45~!#45U!}+@!'OJ&SE!|B$!z_&E!/'g%!#NNBp!}+1!s[&F!-W/66f!|z'LO2SE!sW$Dp!50O$!|z7f!|z1fO2QEM!|z,A!50#G!uc2!,tF&SE!u'$!|s'!zh'C!#3i'!#QBFp!ur+!s[&G!-Ve66g!um'NO2SE!s\$Ep!50U$!um7!,v^0!s5$EO!um,B!50,@!#>L&8GfC!#3g1D!#3g0h!tj%!#3g~!#3gX!2==+6T!#3g$4!~8%!#3g'op+06!'_M+6S!#3g8!#W:$p!xV+p!#3{?!#3g0W!#3g:7!#3g9V!#3g5!yV%!#3g-7!s8$!#3g2T!#A$7T!#A$5V!#3q2S!%1[~!%1[Z!}4;!'P>&SE!s5$!wf%QE!:Nw%!#[PQ!s[&I!-V@66!4zY&EPO2SE!s\$Gp!50X$!}&7!4zJ0!s5$EQ!}&,D!5006!uR2!,w`&SE!tw$!}=&E=!tu&!#H37p!uW;!s[&J!-Ul66j!uR'RO2SE!sa$Hp!50T$!uR7!,yn0!s5$ES!uR,E!50+8!#=[&8MfG!#3N1H!sO1!#KU$!#3N~!#3NY9!#3#+!$/r$78!}w%!#3N&73p+07!'_i+6W!#3N8jp!#aJ&!#62$p!#3b?!#3N0[!#3N:;!#3N9Z!#3N5!yS%!#3N-;!s8$!#3N2X!#3N7X!#3N5Z!#3N2W!#3N~!#3NZ!|t5!'Q=,!wX&!x+,H!#=S'!#R:Ap!},1!s[&L!-Uh66m!'GT46!,y:+SE!sK$Kp+02H!-Uh76m!}51mO2QET!}5,H!50M;6n!tI6K!tI-!u>$Lp+02I!-UN76!'H10!s5$EU!tI,I!50S6!#<J&8TfK!~V2L!sO0!#Il%!~V~!~V[!2=n+6!&J,$7<!}#%!~V+7p+07!'_^+6[!~V9n!ww$p!#5:'p!~j@!~V1_!~V;?!~V:^!~V6!#Lw$!~V/?!s8$!~V3\!~V8\!~V6^!~V3[!~V~!~V]!{k+70!{k6!4}/+p!#HP%2K!-U8471!-U882L!-U816O!t26!4}N+!v<%!|l472!|l0!s5$!sm5O!sm+!}-,M!50c6!#:&&=[fO!}-2P!sO1!#G3$!}-~!}-[!&Zt+6!&Zt$7@!{W%!}-+;p+07!&Zt+!#l7$!}-47!sb$1p!#3j'p!}B@!}-1!&Zt:7!&Zt96!&Zt5!#J>%!}-/C!s8$!}-3!&Zt76!&Zt56!&Zt26_!%Kg~!%Kg`!#YD/!-T}72O!-T}16!4}\56Q!|Q6!-T}02P!-T}16S!sn6R!sn0!}?56!}?16!}?8S!}?6Q!50V6!#8k&=]fS!}?2T!sO1!#D|$!}?~!}?[!%mt+6d!}?%D!{h%!}?+?p+07!-2j+!#fj$!}?56p+07!s0$!#3{$p!}S@!}?1g!}?;G!}?:f!}?6!#H/$!}?/G!s8$!}?3d!}?8d!}?6f!}?3c!}?~!}?b!-Tj1S!-Tj16!0Gs56U!|;4!sf+T!-Tj16W!sf6!4}Q+!w<%!|y1!9F90!s5$!si5W!|y6U!50I6!#8^&=_fW!|y2X!sO1!#CG$!|y~!|y[!%of+6h!|y%H!{J%!|y+Cp+07!-+,+6!2P~87!sR$9p!#3]'p!}5@!|y1!2P~:7!2P~96!2P~5!#FR%!|y/K!s8$!|y3h!|y8h!|y6!2Px26g!#;:~!#;:a!|3'V!-TW16!-~Q56Y!|3@!2OP0!s5$!si5Z!|36X!50F<7>!s{1>!s{8[!s{6Y!50F4!#8M&=`f[!}-2\!}-1!#CG$!}-~!}-[!%q[,!;_4$7L!{W%!}-+Gp+07!,}~+6k!}-9>!wi$p!#3j'p!}B@!}-1o!}-;O!}-:n!}-6!#FR$!}-/O!s8$!}-3l!}-8l!}-6n!}-3k!#OJ~!#OJ[!{E0@!{E1@!{E8]!{E6[!50C47Bp+07AQ=af^O!-Sk~!-Sk]!#]m1!4jW,!xm$7N!-Sk16n!&zZ$7gf!,n|27Ap!}`+p!{8E!{%'OO!-SY$BnO1SEVp!#Q4$!-SY~!-SYR!<BB/!#FA%!#49~!#49Y!$jN+70O2SEWp+07Pp!~e$!#4<'Kp+07!,{A+6o!#4<8!zx%p!x>J!#4</73!#4<:S!#4<872!#4<4!#IO%!#4<-S!s8$!#4<170!#4<670!#4<4!t4$!#4</o!$%S~!$%SR!-SV~!-SVW!~w17!,J@,7Qp+07P!~w&EW!~m;!#EG$p!y_J!~m0!~e%4Q!-SN~!-SN~!-SNw!wX2!4kD,7R!w]$!-SN171!#7Q<D!wgP!wb65Q!-S<~!-S<K!<JN/!#La%!#7A~!#7AY!$_f+74O2SEXp+07!#5j%!#7A'!#<^$!sP,3O2SEY!#7D6Fp+07Ep!x6J!#7D07!#7D:W!#7D96!#7D5!#Or$!#7D-W!s8$!#7D24!#7D74!#7D56!#7D173!$g]~!$g]X!ya~!ya=!y^$e!~a9!,LF,!yd'!-S9$EY!~W;!yQY!~W-7Q!-S#~!-S#~!-S#f!wG2!$m&,7U!wL$!-S#%EX!wG;G!wLP!wG68Q!-Rw~!-RwC!#TM$h!#TM0!#RR$!#6w~!#6wY!%-|+78!wm%Xp+07!<ZJ+!#E,$!,|a+77O2SEZ!#6t6Jp+07Ip!#9^'p!x7@!#6t0;!#6t:[!#6t9:!#6t5!u=&!#6t,[!s8$!#6t28!#6t78!#6t5:!#6t27!#6t~!#6t~!#6tb!~J-h!~J9!,NV,!#;4$V!-R~176!#BN<!yMLp+07@!~T6:Q!-Rl~!-Rl~!-RlU!w@2!4lO,!}u'!-Rl$EZ!w6;!}bY!w6-;Q!-RZ~!-RZ;!#6\$l!#6\0!#Tr$!#6\~!#6\Y!$kr+7<O2SE[p+07\p+07[!#6_+!|:%!sP,;!#Vp8Np+07Mp!#9C'p!x4@!#6\0?!#6\:_!#6\9>!#6\5!#L^$!#6\-_!s8$!#6\2<!#6\7<!#6\5>!#6\2;!#6\~!#6\~!#6\Y!~9-k!~99!,Pc,7Zp+07Y!-R^179!#6S<!y?Gp!$#[+!~C5=Q!-RL~!-RL~!-RLD!w/2!4m1,!#>t$Z!-RL17:!w/+!-R:2!}MM!w4$!w/6>Q!-R:~!-R:3!#6D$p!#6D0!#M7$!#6D~!#6DY!4[8+7@O2SE\p+07`p+07_!#6D+!wz%!sP,?O2SE]!#6G6!#[R$p!#9-'p!#6[?!#6G0C!#6G:c!#6G9B!#6G5!#@R$!#6G-c!s8$!#6G2@!#6G7@!#6G5B!#6G2?!#6G~!#6G~!#6GP!~5-n!~59!,R~,7]p+07\!-R>%E[!~'&!-R62!y#Cp!~51!~'6@Q!-R6~!-R6~!-R63!vl2!4mn,7^!vq$!-R617=!#5{'!-Q|2!||H!v{,!vv6AQ!-Q|~!-Q|'=>!#5l-!#Gv$!#5l~!#5lY!4\5+7D!wX%dp+07c!#5i+_p+07!-#;+7CO2SE^!#5i6!v}$!#Z>$p!#UI'p!#5}:!#5i0G!#5i:g!#5i9F!#5i5!#;_$!#5i-g!s8$!#5i2D!#5i7D!#5i5F!#5i2C!#5i~!#5i~!#5iG!}r-q!}r9!,U%,!#<'&!-Q|$E]!}h&!-Qj2!#;pY!}h-CQ!-Qj~!-Qj~!v[2!4n<,7a!v`$!-Qj%E\!v[&!-Qb2!|SC!v`2!v[6DQ!5-z~!5-z%x!#D20!#QR$!#5D~!#5DY!4]3+7HO2SE_p+07hp+07g!#5G+cp+07!-$/+7G!#SP8!#M^$p!#8''p!#5X?!#5D0K!#5D:k!#5D9J!#5D5!#;,$!#5D-k!s8$!#5D2H!#5D7H!#5D5J!#5D2G!#5D~!#5D~!#5D>!}^-t!}^9!,W,,!x|&!-Qf17B!#@/'!-QT2!#;GLp+07L!}h6FQ!-QT~!-QTm!vT2!4nb,!#?'&!-QT$E^!vJ&!-QB2!#>pY!vJ-GQ!5-w}|!#5+0!#;5$!#5+~!#5+Y!%I%+7LO2SE!tw$lp+07!%I++!#A@$!%I++7KO2SEa!#5/6!#Ha$p!#7n'p!#5C?!#5/0!%I/:7!%I/97!%I/5!|$&!#5/-o!s8$!#5/2!%I/77!%I/57!%I/27K!#5/~!#5/~!#5/5!}P-w!}P9!,Y-,7fp+07e!-QF17E!#4~'!-Q42!#:|Gp!$@Q+!}Z5IQ!-Q4~!-Q4\!vC2!4o=,!|;&!-Q417F!vC+!-Pz2!#>FL!vH$!vC6JQ!5-ttp+!<bu%!#4r+!#7>$!#4r~!#4rX8!%I\+7!%I\$8!}o$!%I\+!#@k$!%I\+7OO2SEb!#4o6bp!#H-'p!#Qw'p!#5':!#4o0!%I_:8!%I_97!%I_5!xT&!#4o,83!s8$!#4o2P!#4o7P!#4o5!%Ii27O!#4o~!#4o~!#4o+!}I-z!}I9!%14,7ip+07h!-Q+%E_!}?&!-P|2!#:LBp!}I1!}?6LQ!-P|~!-P|K!v$2!4oq,7!#L8$!-P|17I!#4K'!-Pj2!#=]G!v7,!v26MQ!5-tlp!<_=$!#4C-!#N?$!#4C~!#4CY!%J8+7TO2SEcp+084!~l%!#4F'op+07n!sP,!%J;8!#<f%p!#7&'p!#4W?!#4C0!%J;:8!%J;97!%J;5!xQ&!#4C-7!s8$!#4C2!%J;77!%J;57!%J;27S!#4C~!#4C~!}8/}!}89L!}8-!#H&%!-Pq$Ea!}-&!-P_2!#GoY!}--OQ!-P_~!-P_:!uo2!4pC,7m!ut$!-P_%E`!uo&!-PW2!#<`B!ut2!uo6PQ!5-thI!#3o0!w~%!#3o~!#3oY!%JY+7XO2SEdp+088!~@%!#3o&83p+08!%J\+7WO2SEe!#3r6!#8p$p!#6Y'p!#4-?!#3r0!%J_:8!%J_97!%J_5!xQ&!#3r-;!s8$!#3r2!%J_77!%J_57!%J_27W!#3r~!#3rv!|x,p!-P^,!|{2O!|{-!#9O$!-P^17N!#=~'!-PL2!#FqL!w'$!},6RQ!-PL~!-PL+!uk2!4pl,!#Il&!-PL$Eb!ua&!-P:2!#IYR5!ua4SQ!5-q`M!#3`/!u,&!#3`~!#3`Y!%Kc+7!%Kc$8<!~'%!#3]'7p+08!%Kc+7[O2SE!01|67np!#8Q'p!#NO'p!#3q:!#3]0!%Kf:8!%Kf97!%Kf5!xK&!#3]-?!s8$!#3]2!%Kf77!%Kf57!%Kf27[!#3]~!#3]m!|g1D!|g9!;o#,8!s'$1!-PD17Q!#3T'!-P22!#E}Gp!$Dw+7!|q4UQ!-P2w!uZ2!,,V,!#;h%!-P217R!uZ+!-Ox2!#H^L!u_$!-Ox/!uZ%VQ!5-nXQ!#3E0!#Jr$!#3E~!#3EY!%Mz+7`O2SEgp+08@!}n%!#3H';p+08!%M}+7!%M}8!z@&p!#6+'p!#3Y?!#3E0!%M}:8!%M}97!%M}5!xH&!#3E-C!s8$!#3E2!%M}77!%M}57!%M}27_!#3E~!#3Ed!|`1G!|`9!;p6,8!x#$4!-P#%Ec!|V&!-Ow2!#E8Bp!|`1!-Ow/!|V%X!-Owj!uB2!4ql,86!uG$!-Ow17U!~|+!-Oe2!#GcG!uQ,!-Oe/!uL%Y!-OeL!+LU-!#Ip%!~m~!~m[!%OP+7dO2SEhp+08D!}>%!~m+?p+08!%OS+7cO2SEi!~p76!yy,p!#7e'p!#3+:!~p1!%OV:8!%OV97!%OV5!xA&!~p/G!s8$!~p3!%OV77!%OV57!%OV27c!~p~!~p]!|K1J!|K9X!|K-!#QC%!-Ob$Ee!|A&!-OP2!#Q0R!-OP-!|A%[!-OPY!u12Y!u1-9!u6$!-OP%Ed!u1&!-OH2!#FMB!u62!-OH/!u1%\!-OHC!#>='!%QN0!#Ha%!~N~!~N[!%P}+7hO2SE!s;$H!|t%!~N+Cp+08!%Q$+7gO2SEk!~N7:!wU,p!#K@'p!~b;!~N1!%Q':8!%Q'97!%Q'5!xH&!~N/K!s8$!~N3!%Q'77!%Q'57!%Q'27g!~N~!~NW!|:-M!|:9[!|:-!#CQ$!-OR17Z!#;j'!-O@2!#OuLp+07d!-O@/!|D%^!-O@C!t}2!0s#,!#R&&!-O@$Ef!ts&!-O-2!#QoR!-O--!ts%_!-O-5E!&XH$!}|,!#G=$!-O-%]O5!~S3^!~S1A!sZ$!~S~!~S[!%4J,mO2SEmp+08Mp+08!01B+!~c&!sP,lO2SE!/z:6!#>M%p+08=!wy,p!~l;!~S08!01B:8!01B97!01B5!xl&!~S/!y^$!01B27!01B%E!:yP27!01B$SEp!~Y,SEq!t='!~\0!01H~!01HRi3a4Hc6!-OG$ai3b3ms!'4n$!1CY-!#C5'VQ1iQE!>8:%\!-OG<7!4{O%ErO2O!'XG$H!wD%1I!|:$!-OG/Erp+070O!-OG17^QEr!-OG<7!3zY%Es!t2'!%Tm/8BO!%Tm-8BO!5-[-3]p!-O:1Esp+071!-O:28A!sm1AO2QEs!sn,\!uJ$O7Q>!}b$B!uT$!to&!0oE$!t<,!-MW&7^!'Al07^!'Al37!@Gj9!sA&!'vi-!#S{$t!'p617b!'vl;7!@Gy-p!#T:%!'vv07!@H#7>D!-Ls&7c!5+}D!v&+!3<L0!w?&!-Em,^p!-Em+7!3kL$SEu!-D:16QO!-D:/8:O!-D&/8;!s62AO!-Em4Evp!8~-$!-Em/7!0h=$SEw!-Em1Ew!-Em76R!tY2!tI3<!s62BO!-Em:ExO!-Em87!3jC%Ey!-Em$Ez!-Em$E{!-Em98EO!-Em98EO2SE|!-Em'!s1&!s$%!,&m%EzQ!-07'Ey!-Em$E}O2SE~O2!sG6!-Em'F0Q>WQEzQE~!sk4XO2SF1!,&A$Ez!-EmKE}QF!'LsbQEyQEy!,&C%Ey!-Em8F2QF!{y'!'v5%F!+DA+7bO2SF!'zm27d!}N6SF!+DA%7!@B5$SF!+DA+7dO2SF7!}T3f!'zd6F8!sm&!4hq$SF9!sm,cO2SF:!}]3e!}]6SF;!-E},!#@>%!-6l$7gf4p!$Zg&!#V|$!-E}CE{eO3Q!vJ%F3QF5QF6QF8QF9QF;Q!4z$WEw!#<++!{h%!sK%!~k,!-6`3EuQEv!-6`'EV!}y$!#:>+Ep+08D!#:>%!#D@1Ey!#D6$B!~t$!-6]17a!#F5'!,us2!#VnGp!$'p+!-6O+F<!-6O%7e!-6O:b!-6O,BnQ>iQBm!#8,+!zI$=QEt!z<3b!z<8>!{',UO2QF!+L62!zU&!#7t1!-7Y-!x;&!-7Y~!-7Y5!AYl4!-7q,!4yc-!-7r3F?O2SF@!-7r&FA!tMAF@!-7rS!t0%BQ1{QF?!-7rVF=Q!w_$!se$QO2QFB!-7r/!s=&SFCO2SFD!#==5!4Qe%FEQF:!x@3!4Q[7FF!xw,mO2SFG!xz$P!xz3!#395HQ4b!tx+!-7~'F!:}d&!-7~$!u%+IO2QF!'~L0!sC%!-3P'FD!vX$C!-7~0!t/'4bp!#5Z$!+#c17gQ!+#c07!2|/$O!+EJ%!s5&SFJ!'x~2!s@$!-4v1F!3[T%FJ!sk'!-4s&7!3cV%!tV%!;,H&!'zI+7lQ!'zI07!3-'&!tV&!s5%SFK!tV4l!-7~4FK!tV&K!sk'!tV+!;,q%!tV%!+;}%!+#F,7!4eG&!+#F&7!'~Y&!tV&!+67%FL!tV4n!-7~4F!>mw%FL!sk'!tV+!+=/$!-7{~!-7{~!-7{XF@!-7{hFA!-7{~!-7{dF?!-7{-FB!-7{~!-7{%FD!zm%8!+7~&!s3$!+Bj$QFI!z{%!s6'!s3%!sP%!#<V+QFC!-7{/!$X%$!{[$!{o$a!-7{~!-7{=!#o0%!#?Q9!?1{$!#ZU%!-7{%Eg!#?G%!-7s2!#?BLp+07j!-7s/B!sI$d!-7s:aO5g03!#Vm$bp!#h_&ap!#e`'p!#AB+p!#Yl'!#A9jf7p!#`\%1Mp+06!-U:$7W!#:<%!4fL%FM!#F\+a!#R_4!4fI7FNQFEQFFQFGQFHQ7CQ7E!#Fe,gp+07!3zi>1!#Mu&c!=<|&7bO2eQFMQ!t%+!?%10p!#;y'QF!+fW27!?cX6!?%&%7IQ7K!ti%ip!$5H$!td-!#>{B1{!ti$!>~}$f1f}OZ!>a3,!#_s&0!#_s%DQEi!xI,!4A_$p!#_7'!#Fj+!8F]+!4Ad-!#v[Lp+07l!$>M0fQ1vp!4C?%3!#Z]+Np!#op'O!#]V%36Q=bQF<f7!z{&e!-<,F!#fV1!1,o,!#yI&!-3U$Ei!|s&!-;p2!#y6R!-;p-!tv%g!-;p5FOf0O3SFP!-;p/!t{2!1'@,!#Kg%!-7a%Eh!t{&!-;e2!#oTB!u$2!-;e/!t{%h!-;e?!yR6HQEkp!#zr%8F!'fp'!#3$%!yR,fO2SFQ!yU&!-,5-!#qbL!u4$!$5r0j!yU&R!yU1Rp!#k9'!yU,SFR!-<+DFP!ub>GQFQ!u]$p+08E!'w/'!#k+'!ub'eO2SFS!ub&!->F-!u]M!wk$!$;20i!ub&Q!ub1Qp!#mp'!ub/T!-<g3!'lX2!wy&!|=&FOO2SFUO4!#mb+dO2!sU7!v76FQFSp!zd2p!#nl+E!1=z&!zjf!$]f$h!v&&P!v&1!|E$!#WW$!v&/VO4!u?:!#o{~!#o{T!$MX+83O2SFWp+08!vw$!,6N+8!vZ$!&Cq+82O2SFX!#o{6!wT%p!#=J0p!w]+p!#pA0!#o{0!,6N:8!,6N98!,6N5!xA&!#o{-V!s8$Q1!#o{/8!,6N78!,6N2SFY!t7'!#ou-8!,6Q~!,6QP!-=-2!z$'FUQF!#y~$!-=-3e!-=-0f!'tj08Jp!$%W$!#:p<!11l,!#7&/QFQ!#8s%!-<~2!#6oYOOf<!#8s%j!-<~b!#x$&FTf0O5g03gW!sA+I!sF$QF!+$y~!+$yY8!%hI+85O2SFZp+08Up+08!0g4+8!w&$!$o[+84O2SF[!}W7!wv%p!}aJ!}W1!0g7:8!0g798!0g75!xi&!}W/X!s8$!}W35!}W8!0g42SF\!t7'!}W0!0g7~!0g7Nf1f!'PM$!#:`5IQ!$3>/ufqfmp!$3>+!$31'!4Kv-!$31R!$[e'p!$31%p+01SOSSF]!#:c-Sp!$2c,SF^!u5%!>iA&!u/'1Q!s\$F^!|2~!|2P@!vh&!$R3+87O2SF_p+08Wp+08!,B4+8Rp+08!&JC+86O2SF`!|27!~m%p!|<J!|21!,B7:8!,B798!,B75!xI&!|2/!~T$!,B728!,B778!,B72SFa!t7'!|20!,B:~!,B:Hf!=|2&3!x7&!%68,jO2SFbp!#:/'!+/$'!#pG'!sP'i!#P1'!#Ub'p!$0_Dp!|B1!$LP0m!|8&U!x7$!={o&p+08!%4e,kO2SFcp!$;s%8J!+3C$p!yH+QF!%0T&!#;S'p!$2LI!tk,!3IW/7n!tf&V!={:%!}v'Wp!#RJ'O4SFd!}W~!}WP?!vT&!'qg+8;!#>v$[p!{z$!}T+Vp+08!&DV+8:O2SF!$q{6!$6p%p!w=+p!}h@!}T1!7u3:8!7u398!7u35!x&&!}T/^!s8$!}T3!7u378!7u358!7u328!7u3~!7u3J!#O,$!#Q[$!y~'Vp!#^w'O4Q@m!y{~!y{L!yy&[QFep!#6$&Yp!>+Q&Dp!<@9%!#Aj%!yx,9O2SF!$l>&s!#b6$f!~,$!ysLp+08C!#St0=!}X&eOS!tg8!{X,!t^&F!$mi6!tQS!{K0!<Id:8!<Id98!<Id5!#4J%!{K/]!s8$!{K3!<Id78!<Id58!<Id28!<Id~!<IdFp+01W!{'$!zz~!zzHZQFfp!zu&8Xp!>6j&Cf~p+08!x&$!0{;+88O2SFg!yL&r!#kx$fbp!yGOp+08B!#Xi0<!zw&d!zw+!td1!zw,!t^&!tQ+!zw0!tQR!zw0!tQ-!zz4\!s?%!s=%E!#4=%!4i:&!{/';!sK/!#4b&dp!#<T'!{5/\!s8$!{53!3Ml78!0|y5!t:'!{8&!t7+!0}#~!0}#>fy!{0~!{00!{#7YQFgp!#O1&Wp!>J~&Bf}p!#\='QF_!yG&qfm!$QQ$p!yBOp+08A!#jF0;!yG&c!zr+!tW6!zu'!tT3!zu0!tTR!zu0!tT-!zu4[!s?%!zu1c!zu2:!sK/!zu'cp!#DF'!zu/[!s8$!zu3!&La78!&La5!t:'!zu-!t7$!&Lg~!&Lg6fu!zm~!zd;XQ!#P$-p!>R_&Af|p!#P-+!#Oy'!5IC'p!#OyT!#tZ/:!y6&b!zd+!tW<:!tW7!#QRo!tW&!#QU4!s?%!zg1b!zg29!sK/!zg'bp!#Qh>!#Q2%!s_%!z4-!s\$!#Q8~!#Q8-fq!z+y!y{7WQF!yH$!#L?$p!+Yz,p+08Qp+08PQF!&YX&!#EL%f!x}$!xELp+08?!$%+09!xJ&a!y{+!tWQ!y{0!tWR!y{0!tW-!y{4Y!s?%!y{1a!y{28!sK/!y{'!y\$!#Rz$!y{/Y!s8$!#5d2!<qz78!<qz5!t:'!zV-!t7$!<r$~012:fe!zNp!zE7VQ!#gP-p!#D|$fzp!#gS+!#gF'!#Do%f^p!#gFT!$2:/8!xi&`!zB+!tTP!#htm!tT&!z?4X!s?%!z?1`!z?27!sK/!z?'!|Y$!#i2;!#hT%!s_%!yd-!s\$!#hZzfa!y\g!yS7UQF[p!#I`'p!#CP$f!ug$Op+08NQFW!w}&!#CP%f]p!wxOp+08=!$nL+p!#c<$!w}$_!yS+!tTR!yS+!tTR!yS0!tT-!yS4W!s?%!yS1_!yS26!sK/!yS'_p!#`^'!yS/W!s8$!#4l2!&y'78!&y'5!t:'!z--!t7$!&y1rf]!y~^!yu7TQ!$#M-p!+q1&p!$#P+!$#C'!5d~'p!xBOp+08<!$w8+p!$#C%p+01^!yu+!tTT!$$qi!tT&!yu4V!s?%!yu1^!yu25!sK/!yu'^p!$%/>!$$Q%!s_%!yB-!s\$!$$WjfY!y:U!y17SQFXp!#G&'p!+tk&p!#fv'!#XU+1O2SF!$1\&!+tU-!wcMp+08;!%:>+p!#yW$!wh$]!y>+!taE!tT45!tTV!y>0!tT-!y>4U!s?%!y>1]!y>24!sK/!y>']p!#xl'!y>/U!s8$!#452!=>F782!#455!t:&!yq-!t7$!=>IbfU!yiL!y`7RQFhp!#Fg'f~fzfvp!#e0'!y],0O2SF!%<4&!#A?%fZp!x&Op+08:!%5M+p!#7U$!x/$\!y]+!t^B!tQh!yZ0!tQ-!yZ4T!s?%!yZ1\!yZ23!sK/!yZ'\p!$#C'!yZ/!s|$!1z428!1z478!1z45!t:'!yZ-!t7$!1z:ZfQ!yRC!yI7QQFip!#Eq'f}fyfup!#cZ'!#xG+oO2SFj!wv&!5Ox'p!wqOp+089!%0[/83!wv&[!yI+!t^B!tQj!yI-!tQ-!yI4S!s?%!yI1[!yI22!sK/!yI'[p!$7?'!yI/S!s8$!yI3!3wW%Fk!yL3!'KZ$SFl!yO1!t@&!yO-[!wi$!yORfM!yG:!y>7PQF!s-$!#E\$!,2T$p!$;@,!y>'nO2SF!97`&!,2>-!wfMp+088!%8h/82!wk&Z!y>+!t^B!tQl!y>+!tQ-!y>4R!s?%!y>1Z!y>21!sK/!y>'Zp!$Ge'!y>/R!x>%!y>17!-ZA77!5^Y5!t:'!y8-Z!$&%$!y8IfI!y01!y#7OQFmp!#Df'!,6+$p!$>V+E!wG'!,Ee-!wBMp+087f!4L5-81!wG&Y!xr+!tQ~!tQ2!xr&!tQ-!xr4Q!s?%!xr1Y!xr20!sK/!xr'Yp!$MT'!xr/Q!$-{%!xr1!=`,$SFn!xu3!,R?%Fo!xx1!t@&!xx-!t=$!=`9BfE!xp$!xg7NQ!%=\/zfvfrp!#_#'Q!%=O'!$XC'p!w7Op+086!%Mc/80!w<&X!xg+!tQ~!tQ40!tQ2!xg4P!s?%!xg1X!xg1!xM$!sK+!xg'Xp+!%?8=!%>T%!s_%!x--!s\$!%>Z:f!-No$!wu-MQEnp!#BR'fyfufqp!#\]'QFc!vJ&!$_7'p!vEOp+085!%Te0o!vJ&WOSSFpQFp!vP4O!sE%3SFq!vS0WO2SFr!vV0n!sQ+sQ1lQFd!vE,O!u~%!|-2!'n%77!'n%+SFt!|'%SFu!t/-5SFv!w%,Wp+07!'n8$SFwO2SFxO2SFyO2SF!}4${!-/:%iQFpO2Q8rQFqQF{p+01L!s4$rQFzp+01H!s4$sQFyg03hmSF|!uO-3j!t;$Q!s;05\!s@$!s;16a!s@'6Qp+05IO6p+03W!s,$1DO6!t5$dQFxf0!s1$vQFw!/dI$!vF-24QFt!6T=$F!/cr%Q!u|/!/cP$!sW'FuQ!%=%0!u&/!+Gj$<!/c@$F}!5C++Eo!/TR+!%Fc$!/aw+Fn!/b~+!#4V$SF~f0QF~!,Du&f0O1!/bR/Fk!/b}+!#A=$!/b>8!/b8>!u`%O8!6Wb+j!xS0p!:o;%7=!wZ-!uq-!$cI$!-Zx%7k!-Zx+22O2O1SG0O2SG!/&K%7!@vK%G!%An,k!$o\4!@vQ7G!=Mk%!$~m%SG!=Mk+7m!-4P37!@vZ7G!%9Y&!5cX%G!%9Y,l!%CF4n!%+T6G7!/_z,7o!/_zH7kQ:9O2SG8!s6+!u;%!Aq3'!s;&fO2SG:Q!s>$!,eF?G8QG:!,cld!$vU$k!,c&'!wU$:9Q1fQ:FOBQG9QG9!%>A%G9O2O<QG2QG3QG4QG5QG6QG7Q:GQ!=JA%!v-?O!ww$G1!sn$!/]t/7l!#4A4G!6Rq&:JpB!6Q~0!-GM&!s$Ci3c4ST!Cba$3cf4!$Zm+f!52V%1!{p%10!52V,!$ji+O8i3d3Hc!%LM$di3e2!s2&eO8i3f3W7'pB213fi3g2W!A>E$g!s+$ai3h3FR4!s3$hi3i3AC!s3%ii3j5PRES!s5%ji3k3ST!s3%!5Po$ap+01Nf0fl!-H]%|i3l2F!%OP$l!u1'01!u1,!;i\$!sR'm2w!%Q3$m!sREn2w!$^-$n!sREo2w!tR%o!sREp2w3!sR$p!sREq2d!vt%q!sREr2d!uR%r!sREs2d!uR%s!sREt2d!uR%t!sREu2d!uR%u!sREv2d2!sR$v!sREw2d!:'v$w!sREx2w!s~%x!sREy2w!s~%y!sREz2w!s2$3z!sRA3!<[U$!,sr$j!|]G3ki3{3WM!w,%{!t,+!sY:i3|3MI!sS%|!sSE}4ART!sT%}!u07!sT/!sFCi3~3RS!y}%~!uQ+1!uQ=2>!vwC!v?Hb!sl=i401epB2140i413Hc6!s3$!xE$41i422MR!s2$2!t~H!ywE432c!ux$43O4O6i442C!tB%4i453CS3!s3$5i465CALL!s5%6i472B!s2%7i483BJ!s3%8i493_H!t+$49!s+$!6}?$=i4:3LJ!|^$4:!xVC!sF]i4;3S!t5&;i4<3sj!s3%<!sZ7!v%'2140!tu'=3WF!sY%=!tU?2!v\$>3BN!up%>i4?4AC!B'?$4?i4@3Hc5!sn$@i4A2!s2&A!w+%B3W5'!sP$Bi4C2W5!s2$!,ve$^i4D3FR!so%Di4E3AC!s3%Ei4F5PRE!w[&Fi4G3ST!s3%!;{5$^!#9I44H2!uF&H!x|EI2v!x|%I!sREJ2v!uJ%J!sREK2v!}k$4K!sREL2v!t~%L!sREM3c!CzE$4M!sSEN3c!Czc$4N!sSEO3c!C{%$4O!sSEP3c!#?d$4P!sSEQ3c!C{e$4Q!sSER3c!C|'$4R!sSES3c!C|I$4S!sSET2v2!sR$T!sREU2v!#41$U!sREV2v!s2$4V!sRA3^i4W5SEAL!x\%W!s+$F!s['!#6@>4Gi4X3WM!s_%X!t6+!#9+:4Y3MI!sS%Y!sSEZ4ART!sT%Z!u97!sT/!sFCi4[3RS!{a%!5Q;'!#7Y:i4\2m!tG%\!w-C!vEG3_!sl?!#9Z$]3Hc!tm%]i4^2!s2&^!#4T$_2!#FJ$4_i4`3CD2!s3$`i4a4ACC!s4%ai4b5CALL!s5%bi4c3Hc!u<%ci4d2!s2&d!sy%e3W3!#5O$ei4f2W!#4k$fi4g3XS!si%!#H#$Wi4h3FR!s9%hi4i3A!t@&ii4!#H#$!s5%ji4k3ST!s3%!#H#$W!#5\5l2!6l;$4!#H#D4m2u!#5\$!#H#D4n2u!#5\$!#H#D4o2u!v~%!#H#D4p2u!vW%!#H#D4q2b!u^$4!#H#D4r2b!uR%!#H#D4s2b!uR%!#H#D4t2b!uR%!#H#D4u2b!uR%!#H#D4v2b!w~%!#H#D4w2b!#4U$!#A-Ex2u!s~%!#H#D4y2u!s~%!#H#D4z2u!s2$4!#H#BWp!#H#'4!#H#G4ki4{3WM!u,%!#H#D4|3MI!sS%!#H#D4}4ART!sT%!#H#d4~3RS!ss%!#H#Ci502m!sR$50!v}C!vEG3X!sl?2140i513Hc!tA%1i522!s2&2O4O6i532!#3o$53i543CS1!s3$4i555CALL!s5%5i562B!s2%6i574TP!s@&7i583BJ!s3%8!uz$9!t,$!#G/&593LJ!yf$59!w^C!sF]i5:3S!t5&:i5;3sj!s3%;!sZ7!v=/!tu'<3WF!sY%<!tU?2!x2$=3AC!ui%=i5>4ART!s4%>i5?4H!#?}%5?i5@3ST!s|%@i5A3FR!s3%A!xICi5B3MI!sS%B!z?D5C3WM!sS%C!sSED3MU!sS%D!{aD?!#\K5!t#<E3jk!t#%E!{ACi5F2m!sR%F!{mh9!{mEG3Hc!tA%Gi5H2!s2&H!{m%I3W1'!x2$Ii5J2W!x>%Ji5K3TPL!s3$Ki5L4NUL!tE$5Li5M3XS!s3%M!w<EN4PRE!sT%N!sT?212X!t='O4ACCK!s4$Oi5P3SH!sA%Pi5Q3AGT!s3$Qi5R2K!s2%Ri5S4EU3!~0%Si5T3TLO!s3$Ti5U3FSP!s3$!/hp$}p!}e+3=!}2Ci5V2FR!u6$V!udEW2FP!sR$W!ubB|i5X2FS!sR$Xi5Y2FA!s2$Y!};EZ2H!sR%Zi5[3RNG!s3$[i5\4ACC!w1%\!s+$Ki5]2T8!s2$]i5^3F!#8J$5^i5_3F!}X&_i5`3INF!s3$`i5a3U1!{b$5ai5b2UT!s2$bi5c3LOU!s3$ci5d3SHL!s3$di5e3LO!uB%ei5f3LOW!s3$fi5g4STK!tb%gi5h3MI!s3%hi5i4ART!s4%ii5j3MS!t8%ji5k3FDO!s3$!#Cq$`i5l2k!sE%li5m2f!s2%mi5n1!s1%ni5o3usp!s3$oi5p2lo!s2$!s8$3<i5q2fc!s8$qi5r1!ue%!?,y$I!s+$!#hg$K!s+$Li5s3s1!v?%si5t3s1!ty%ti5u2s!#8:$ui5v2s!v~%vi5w2s7!s2$wi5x2!&8A$5xi5y2s5!s2$yi5z2!1`z$5zi5{2s3!s2${i5|2!8@N$5!~5%M!s+$N!s+$!v#$3!ym$3Q!s+$!zM$3Si5}2!>22$5}i5~2s!tp%!5z:$!v4$3!wu$3Vi602t!v#$60i612g!s2%1i622ra!s2$2i632P!tF$63i642Σ!s2$4o").
Qed.

(* ------------------------------------------------------------------------- *)
(* musl's open and its openat trap                                           *)
(* ------------------------------------------------------------------------- *)

(** open's flags at the trap: O_WRONLY|O_CREAT|O_TRUNC with O_LARGEFILE. *)
Definition OPEN_FL : Z := 33345.

Lemma nretA_svc : forall R F pc x8 fc rv m ro r,
  nretA (MSsvc R F pc x8 fc rv m ro) (mkEffect r [] []) = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4)%bv fc None m ro.
Proof. reflexivity. Qed.

(** open's machine state at its openat trap ([mk_walk]'s end). *)
Definition mk_svc (ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (usp T : Z) (m5 : mem) : machine_state :=
  MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
             (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs).

(** From open(t, 577, 384)'s entry to its openat trap (MuslSealB's openC_walkA), in every configuration: the trap's
    node is the write-create open of the sealed name, safe, and the frame, the client's bytes and the name kept. *)
Lemma mk_walk : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv bsegs m4 -> stk bsegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps bsegs (eq c) (fun c1 => exists (m5 : mem) (junk : list byte),
      ASTA RT Σ (pin PMc mo0)
        (eq (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)) c1
      /\ at_node bsegs (NOpenF (bytes_of GZIO_NAME) OPEN_FL)
           (mk_svc ra gp tp t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc usp T m5)
      /\ nsafe (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until c. intros MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA.
  pose proof (af_got_lib RT AF Σ m4 ART4) as (_ & GOT).
  pose proof (openC_walkA usp T ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
                lo g STK4 LOS ltac:(ul) ltac:(ul) GOT SSP4 MI4) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) _ _ (pin_mat_stable PMc mo0 MST) W1') |
                      intros c0 <-; exact HA |].
  intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m5 & junk & -> & MU5 & WM5 & MI5 & FR5 & ST5) & Hc1'). clear Hc1.
  assert (ART5 : ART RT Σ m5).
  { apply (af_frame RT AF Σ m4 m5 (usp - 96) ART4); [ul| |exact WM5].
    intros a Ha. apply MU5. cbn [outside]. split; [| exact I]. intros Hr. apply Ha. left. ul. }
  assert (AC5 : ACP Σ usp (fun _ => False) m4 m5)
    by exact (ACP_munch_low Σ m4 m5 usp lo (usp - 96) usp ART4 LOW LOS SHL ltac:(ul) ltac:(lia) MU5).
  assert (BN5 : bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
  { apply (bytes_at_agree bsegs m4 m5 _ _ BN4). intros x Hx.
    change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
    apply MU5. cbn [outside]. split; [| exact I]. ul. }
  exists m5, junk. split; [exact Hc1'|]. split.
  { unfold at_node, mk_svc. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact NAME11_nz|]. split; [reflexivity|].
    change (areg (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                            (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) 11) with (wz T).
    rewrite unsigned_lit by ul.
    split; [exact BN5 | change (Z.of_nat (length (bytes_of GZIO_NAME))) with 11; ul]. }
  split.
  { cbn [nsafe]. unfold OPEN_FL. split; [lia|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
    split; [vm_compute; lia|]. split; vm_compute; reflexivity. }
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** The forced-only trap (GzBH/MuslBridgeB's [trap_openF]): a hypothesis here, so that this file builds in both
    configurations (GzBInstP/HarnessMkFO gives it; the equivalence row's walk is in projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/GzBInstP/HarnessMkW.v). *)
Hypothesis TRAPF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF p fl) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').

(** From open(t, 577, 384)'s entry through its openat trap: every answer lps keeps is a gnstepA step of the
    write-create node from the pinned model [mo0], and the run goes on after the trap. *)
Lemma mk_trap : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m4 : mem) (lo usp T : Z) (g : word) (c : config),
  mat_stable PMc -> ART RT Σ m4 -> mem_inv bsegs m4 -> stk bsegs m4 lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo + 128 <= usp -> usp + 16 <= USTACK_TOP -> 0 <= T -> T + 12 <= lo ->
  ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g] -> bytes_at bsegs m4 T (gz_bytes (GZIO_NAME ++ [0])) ->
  ASTA RT Σ (pin PMc mo0) (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz T) (wz 577) (wz 384) a3 a4 a5 a6 a7 s2 s3 s4
                                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc D_iface.e_open m4)) c ->
  cps bsegs (eq c) (fun c' => exists (m5 : mem) (junk : list byte) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1 t2 (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) eff)) c'
      /\ ACP Σ usp (fun _ => False) m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3; C8 a4; C8 a5;
                                         C8 a6; C8 a7]
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0]))).
Proof.
  intros until c. intros MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA.
  eapply cps_seq; [exact (mk_walk Σ PMc mo0 ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                            t5 t6 F fc m4 lo usp T g c MST ART4 MI4 STK4 LOW LOS SHL LOU UT T0 TLO SSP4 BN4 HA)|].
  apply cps_ex. intros m5. apply cps_ex. intros junk.
  intros TT c1 (Hc1 & Hat & Hsafe & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5) Hk.
  apply (TRAPF Σ PMc mo0 _ c1 (bytes_of GZIO_NAME) OPEN_FL Hc1 Hat Hsafe TT c1 eq_refl).
  intros c' (eff & mo1 & Hst & Ho & HA'). apply Hk.
  exists m5, junk, eff, mo1. split; [exact Hst|]. split; [exact Ho|]. split; [exact HA'|].
  split; [exact AC5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
  split; [exact ST5 | exact BN5].
Qed.

(** A write of the stack below [sp] and of one more range keeps the client's bytes outside that range. *)
Lemma ACP_munch2 : forall (Σ : rts RT) (m m' : mem) usp lo L H E1 E2, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  SEGTOP_A <= lo -> shad USTACK_TOP <= lo -> lo <= L -> H <= usp -> munch [(L, H); (E1, E2)] m m' ->
  ACP Σ usp (fun x => E1 <= x < E2) m m'.
Proof.
  intros Σ m m' usp lo L H E1 E2 HA L1 L2 L3 HL HH MU a Ha Hn. cbv beta in Hn. apply MU. cbn [outside].
  split; [| split; [exact Hn | exact I]].
  intros [H1 H2]. pose proof (aclient_low Σ m usp lo _ HA L1 L2 L3 Ha ltac:(lia)). lia.
Qed.

(** A model [ret] over an evt stretch from a pinned config (WalkB's [implMA_ret_evt] at the instance). *)
Lemma retA : forall {A} (a : A) (s : GSt) (Q : A -> GSt -> config -> Prop) (Σ : rts RT) PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') -> implMA bsegs node gnstepA obsF (mret a) s Q c.
Proof.
  intros A a s Q Σ PMc mo0 Pm Pm' c H1 H2 H3 H4. eapply implMA_ret_evt.
  all: first [exact AF | exact gA_nstep_obs | exact H1 | exact H2 | exact H3 | exact H4].
Qed.

(* ------------------------------------------------------------------------- *)
(* The statement                                                             *)
(* ------------------------------------------------------------------------- *)

Section Inst.
Context {CE__ : Ceiling} {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
(* 1.4: the model's i_inflate is monadic (Gz/GzOps' gi_inflate), as in GzInst/GzSt. *)
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** GzAH/HarnessPreP's [mkstemp_stmtA] at the ASan instance. *)
Theorem gA_mkstemp_stmtA : mkstemp_stmtA GOPS gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepA MK_STK.
Proof.
  intros T fT kT ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
    lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  match goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  destruct HP as (E0 & CLI & INF & FT1 & FT2 & T8 & TPL & (ve & ENO) & (g & SSP)). subst a0.
  pose proof HE as (Henv & HTP & HLV & HCL & HCF & HBD).
  pose proof Henv as (ST & LOSP & LOI & SPU & MI & GF & OW & CL & CF & ND & HD & SH & W & N & PS & CO & FO & LB).
  pose proof (Forall_inv HBS) as HB. cbv beta iota in HB. destruct (HB ltac:(lia)) as (ACC0 & RNG). clear HBS HB.
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof CALL as (STK0 & LOW & LRT & UTOP & U16).
  unfold MK_STK in Hlo.
  assert (INFS : In (fT, kT) (rt_frames RT Σ)) by exact (HCF _ INF).
  pose proof (af_frames_range RT AF Σ m fT kT ART0 INFS) as (FP & FR & _ & _).
  pose proof (af_frames_align RT AF Σ m fT kT ART0 INFS) as (FA & FS).
  pose proof (fs_size_pos kT) as FSP.
  assert (TLO : T + 16 <= lo) by (unfold STACK_WIN in *; lia).
  assert (TSEG : SEGTOP_A <= T) by lia.
  rewrite Esp in HA.
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  set (mo0 := cfg_model cf) in *.
  (* errno and the stack guard: client statics, apart from the template *)
  assert (CSE : forall x, D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4 -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply D_clx.client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. lia. }
  assert (CSS : forall x, D_iface.SSP_GUARD <= x < D_iface.SSP_GUARD + 8 ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) usp x).
  { intros x Hx. right; left. apply D_clx.client_static_intro. unfold D_iface.SSP_GUARD in Hx. lia. }
  assert (ESEG : D_defs.ERRNO_A + 4 <= SEGTOP_A /\ D_iface.SSP_GUARD + 8 <= SEGTOP_A)
    by (unfold D_defs.ERRNO_A, D_defs.TP_A, D_iface.SSP_GUARD, SEGTOP_A; lia).
  (* the machine, to the openat trap and through it *)
  assert (MK : cps bsegs (eq cf) (fun c' => exists (m5 : mem) (junk : list byte)
        (t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF (bytes_of GZIO_NAME) OPEN_FL) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True)
           (eq (nretA (MSsvc (mkR (wz 0xb8568) (wz (usp + -96)) gp tp (wz T) t1' t2' (wz 577) (wz D_iface.SSP_GUARD)
                                 (wz (-100)) (wz T) (wz 33345) (wz 384) (wz 0) (wz 0) (wz 0) (wz 56)
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             F' (wz 0xc272c) (wz 56) fc None m5 (seg_rom bsegs)) eff)) c'
      /\ ACP Σ usp (fun x => T + 5 <= x < T + 11) m m5 /\ wmono bsegs m m5 /\ mem_inv bsegs m5 /\ ART RT Σ m5
      /\ rw_cells bsegs m5 (usp + -96) [CB 16 junk; C8 g; C8 s1; C8 s0; C8 ra; C8 (wz 384); C8 a3'; C8 a4'; C8 a5';
                                         C8 a6'; C8 a7']
      /\ stk bsegs m5 lo (usp + -96) /\ bytes_at bsegs m5 T (gz_bytes (GZIO_NAME ++ [0])))).
  { eapply cps_seq.
    { exact (mk_seal Σ (pin PMc mo0) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m lo usp T fT kT cf (pin_fdfs_only PMc mo0 FDO) (pin_mat_stable PMc mo0 MST) ART0 MI STK0 LOW
               LOI SH ltac:(ul) UTOP U16 INFS FT1 FT2 T8 TPL ACC0 RNG HAp). }
    apply cps_of_each. intros c4 Hc4.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m4 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                                                & t6' & F' & -> & ART4 & MI4 & WM4 & ST4 & AC4 & BN4) & Hc4').
    clear Hc4.
    assert (SSP4 : ro_cells bsegs m4 D_iface.SSP_GUARD [C8 g]).
    { apply (ro_cells_agree bsegs m m4 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply AC4; [apply CSS; lia | cbv beta; lia]. }
    eapply cps_conseq; [exact (mk_trap Σ PMc mo0 ra gp tp t0' t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3' t4' t5' t6' F' fc m4 lo usp T g c4 MST ART4 MI4 ST4 LOW LOI SH ltac:(ul)
                                UTOP ltac:(lia) ltac:(lia) SSP4 BN4 Hc4') | intros c0 <-; reflexivity |].
    intros c' (m5 & junk & eff & mo1 & Hst & Ho & HA5 & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
    exists m5, junk, t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', eff, mo1.
    split; [exact Hst|]. split; [exact Ho|]. split; [exact HA5|].
    split; [apply (ACP_weak Σ usp _ _ m m5 (ACP_trans Σ usp _ _ m m4 m5 AC4 AC5)); intros x [H|H];
            [exact H | destruct H]|].
    split; [exact (wmono_trans _ _ _ _ WM4 WM5)|]. split; [exact MI5|]. split; [exact ART5|]. split; [exact FR5|].
    split; [exact ST5 | exact BN5]. }
  (* the post, from the return of open to the harness *)
  assert (POST : forall (s' : GSt) (rr : Z + Z) (m' : mem) (c3 : config) (a0' : word) (Pfp : Z -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
      gfd_ok s' -> gs_p s' = gs_p s -> ghost_keep s s' ->
      ACP Σ usp Pfp m m' -> (forall x, Pfp x -> (T <= x < T + 12) \/ (D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4)) ->
      wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo usp -> ART RT Σ m' ->
      a0' = gzw (match rr with inl fd => fd | inr _ => -1 end) ->
      (match rr with inl fd => 3 <= fd <= 4096 | inr _ => True end) ->
      bytes_at bsegs m' T (gz_bytes (GZIO_NAME ++ [0])) -> (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) ->
      ASTA RT Σ (fun _ => True)
        (eq (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'
                     t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))) c3 ->
      QQ rr s' c3).
  { intros s' rr m' c3 a0' Pfp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' GF' Ep GK ACm HPf WM' MI' ST'
      ART' A0 RR BN' EN' HA3.
    unfold QQ. exists Σ. split.
    - eapply asta_mono; [exact HA3|]. intros ms <-. split.
      + exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m'.
        split; [reflexivity|]. split; [exact FRM|]. split.
        { split; [| exact (conj HTP (conj HLV (conj HCL (conj HCF HBD))))].
          apply (genvA_state_p c s s' m' [] sp tp lo); [| exact GF' | exact Ep].
          split; [exact ST'|]. split; [exact LOSP|]. split; [exact LOI|]. split; [exact SPU|]. split; [exact MI'|].
          split; [exact GF|]. split; [exact OW|]. split; [exact CL|]. split; [exact CF|]. split; [exact ND|].
          split; [exact HD|]. split; [exact SH|]. split; [exact W|]. split; [exact N|]. split; [exact PS|].
          split; [exact CO|]. split; [exact FO|].
          (* the lib's cells: below the template, apart from errno *)
          apply (ACP_lib Σ usp Pfp m m' ACm LB). intros x Hx Hp. pose proof (lib_rangeA _ Hx) as R.
          destruct (HPf _ Hp) as [H1|H1]; [lia | exact (lib_not_errno x Hx H1)]. }
        split.
        { split; [| split; [rewrite Ep; reflexivity | split; [rewrite Ep; reflexivity | exact GK]]].
          intros x Hx Hk Ho. split; [| apply WM'].
          destruct (Z_lt_le_dec x USTACK_TOP) as [Hu|Hu].
          - apply ACm; rewrite wa_unsigned by lia.
            + exact (keptA_aclient RT Σ c _ x HCL HCF Hk Hu).
            + intros Hp. unfold ERRNO_IV in Ho. cbn [outside fst snd] in Ho. destruct Ho as (Ho1 & Ho2 & _).
              destruct (HPf _ Hp) as [H1|H1]; [exact (Ho1 H1)|].
              apply Ho2. unfold D_defs.ERRNO_A, D_defs.TP_A in H1. unfold TP_A. lia.
          - rewrite (mem_inv_none_above m' (wa x) MI'), (mem_inv_none_above m (wa x) MI); [reflexivity | |];
              rewrite wa_unsigned by lia; exact Hu. }
        split; [apply keeps_nil|].
        split; [exact A0|]. split; [exact RR|]. split; [exact BN' | exact EN'].
      + cbn [ms_mem]. split; [exact ART'|]. split; [exact MI'| exact ST'].
    - split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  (* the model: open *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply bindA. unfold g_sys_open. apply getA. cbv beta zeta.
  destruct (open_guard s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)) eqn:G; [apply unrA|].
  change (Z.lor MKSTEMP_FLAGS O_LARGEFILE) with OPEN_FL in *.
  change (open_node (bytes_of GZIO_NAME) OPEN_FL) with (NOpenF (bytes_of GZIO_NAME) OPEN_FL).
  apply (sysA _ _ _ s _ cf _ MK).
  intros c' (m5 & junk & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & eff & mo1 & Hst & Ho & HA5
             & AC5 & WM5 & MI5 & ART5 & FR5 & ST5 & BN5).
  exists (strip eff), mo1. split; [exact Hst|]. split; [exact Ho|].
  intros v Hd.
  (* the answer *)
  pose proof Hst as (_ & (Hn & _) & _). cbn [nstep] in Hn.
  destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hn) as (_ & (r & Er) & _ & _).
  assert (Ens : forall ms, nretA ms eff = nretA ms (mkEffect r [] [])).
  { intros ms. change (nret ms eff = nret ms (mkEffect r [] [])). transitivity (nret ms (strip eff));
      [symmetry; apply nret_strip | rewrite Er; reflexivity]. }
  rewrite Ens, nretA_svc, mkR_set_a0, pc_bdeec in HA5.
  rewrite Er in Hd. destruct (dec_open_g_Some' _ _ _ _ Hd) as [Hd' Hv].
  pose proof (asta_pin RT Σ _ _ c' HA5) as HA5p.
  assert (SSP5 : ro_cells bsegs m5 D_iface.SSP_GUARD [C8 g]).
  { apply (ro_cells_agree bsegs m m5 _ _ SSP). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSS; lia | cbv beta; lia]. }
  assert (ENO5 : rw_cells bsegs m5 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m5 _ _ ENO). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AC5; [apply CSE; lia | cbv beta; lia]. }
  assert (EUT : bv_unsigned tp = TP_A) by (rewrite HTP; apply unsigned_lit; unfold TP_A; lia).
  destruct (dec_rz_fd_cases r v Hd') as [(e & -> & -> & He) | (Ev & Hv3)].
  - (* openat failed: open returns -1 with errno set *)
    replace (0 <=? - e) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite errno_ret_wz in HA5p.
    eapply (retA (- e) s _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_err usp T e ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g ve junk ST5 LOI ltac:(ul) ltac:(ul) He FR5 SSP5
                             ltac:(rewrite EUT; unfold D_defs.ERRNO_A, D_defs.TP_A in ENO5; unfold TP_A; exact ENO5)
                             ltac:(rewrite EUT; unfold TP_A; lia) ltac:(rewrite EUT; unfold TP_A; lia) MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply bindA. apply retF. apply retF.
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m6 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4
                                                         & u5 & u6 & F6 & ->) & MU6 & WM6 & MI6 & ER6 & ST6)) & Hc3').
    rewrite EUT in MU6, ER6.
    assert (ART6 : ART RT Σ m6).
    { apply (af_frame RT AF Σ m5 m6 (usp - 112) ART5); [ul| |exact WM6].
      intros a Ha. apply MU6. cbn [outside]. split; [intros Hr; apply Ha; left; ul|].
      split; [| exact I]. intros Hr. apply Ha. right; left. apply D_clx.client_static_intro. unfold TP_A in Hr. lia. }
    assert (AC6 : ACP Σ usp (fun x => TP_A + -164 <= x < TP_A + -164 + 4) m5 m6)
      by exact (ACP_munch2 Σ m5 m6 usp lo (usp + -112) (usp + -96) _ _ ART5 LOW LOI SH ltac:(ul) ltac:(lia) MU6).
    rewrite <- Esp in Hc3'.
    apply (POST s (inr (- - e)) m6 c3 (wz (-1)) (fun x => (T + 5 <= x < T + 11) \/ (TP_A + -164 <= x < TP_A + -164 + 4))
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6 GF eq_refl (ghost_keep_refl s)
             (ACP_trans Σ usp _ _ m m5 m6 AC5 AC6)).
    + intros x [H|H]; [left; lia | right; unfold D_defs.ERRNO_A, D_defs.TP_A; unfold TP_A in H; lia].
    + exact (wmono_trans _ _ _ _ WM5 WM6).
    + exact MI6.
    + exact ST6.
    + exact ART6.
    + symmetry. apply gzw_wz.
    + exact I.
    + apply (bytes_at_agree bsegs m5 m6 _ _ BN5). intros x Hx.
      change (Z.of_nat (length (gz_bytes (GZIO_NAME ++ [0])))) with 12 in Hx.
      apply MU6. cbn [outside]. split; [ul|]. split; [| exact I]. unfold TP_A, SEGTOP_A in *. lia.
    + exists (wz e). unfold D_defs.ERRNO_A, D_defs.TP_A. unfold TP_A in ER6. exact ER6.
    + exact (asta_true RT _ _ _ _ Hc3').
  - (* openat succeeded: the fd *)
    destruct Hv as [Hv | (Ea & OK & Free)]; [lia|].
    replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
    assert (Er' : r = wz v) by (rewrite Ev; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Er' in HA5p.
    apply bindA. apply updA. cbv beta.
    set (s' := open_ghost (bytes_of GZIO_NAME) OPEN_FL v s).
    eapply (retA v s' _ Σ (fun _ => True) (cfg_model c') _ _ c' mat_stable_true HA5p).
    { intros ms <-. exact (openC_walkB_ok usp T v ra gp tp t1' t2' s0 s1 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3' t4' t5' t6' F' fc m5 lo g junk ST5 LOI ltac:(ul) ltac:(ul) ltac:(lia) FR5 SSP5
                             MI5). }
    intros c3 Hc3. cbv beta.
    replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
    apply bindA. apply retF. apply retF.
    replace (sys_failed v) with false
      by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6
                                                     & F6 & ->) & ST6) & Hc3').
    rewrite <- Esp in Hc3'.
    assert (GK : ghost_keep s s').
    { unfold s'. rewrite Ea. exact (ghost_keep_open _ _ s G OK Free). }
    apply (POST s' (inl v) m5 c3 (wz v) (fun x => T + 5 <= x < T + 11) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F6
             (gfd_ok_keep s s' GK GF) eq_refl GK AC5).
    + intros x H. left. lia.
    + exact WM5.
    + exact MI5.
    + exact ST6.
    + exact ART5.
    + symmetry. apply gzw_wz.
    + lia.
    + exact BN5.
    + exists ve. exact ENO5.
    + exact (asta_true RT _ _ _ _ Hc3').
Qed.

End Inst.

End MkA.
